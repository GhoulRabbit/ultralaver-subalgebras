import Domination

/-!
# A single dominating name for all conditions

First obtain one bound for every stem. The nth coordinate of the
resulting name is the maximum of those bounds indexed by stems having
code at most n. The bound works eventually below a direct refinement
of every condition, with the threshold fixed by its stem.
-/

namespace Stems

open Set

variable {U : System} {D : Set (Region U)}

theorem FunctionName.decide (g : FunctionName D) (n : ℕ) (p : Cond U) :
    ∃ q : Cond U, q ≤ p ∧ ∃ k, q ∈ g.cut n k := by
  have hp : p ∈ reg (⋃ k, g.cut n k) := by rw [g.total]; exact mem_univ _
  obtain ⟨q, hq, i⟩ := hp p le_rfl
  exact ⟨q, i, mem_iUnion.mp hq⟩

def jointly (g : Node → FunctionName D) (A : Set Node) (n k : ℕ) : Region U :=
  {p | ∀ s ∈ A, p ∈ (g s).cut n k}

theorem jointly_member (h : RegularSub U D) (g : Node → FunctionName D)
    {A : Set Node} (ha : A.Finite) (n k) : jointly g A n k ∈ D := by
  induction A, ha using Set.Finite.induction_on with
  | empty =>
    have j : jointly g ∅ n k = negative (∅ : Region U) :=
      Set.ext (fun _ => ⟨fun _ _ _ a => a, fun _ _ a => a.elim⟩)
    rw [j]
    exact h.neg h.empty
  | @insert s A _ _ ih =>
    have e : jointly g (insert s A) n k = (g s).cut n k ∩ jointly g A n k := by
      ext p
      refine ⟨fun hp => ⟨hp s (mem_insert _ _), fun _ j => hp _ (mem_insert_of_mem _ j)⟩, ?_⟩
      rintro ⟨i, j⟩ t ht
      rcases mem_insert_iff.mp ht with rfl | hy
      · exact i
      · exact j _ hy
    rw [e]
    exact h.meet ((g s).member n k) ih

theorem jointly_decide (h : RegularSub U D) (g : Node → FunctionName D)
    {A : Set Node} (ha : A.Finite) (n : ℕ) (p : Cond U) :
    ∃ q : Cond U, q ≤ p ∧ ∃ k, q ∈ jointly g A n k := by
  induction A, ha using Set.Finite.induction_on generalizing p with
  | empty => exact ⟨p, le_rfl, 0, fun _ i => i.elim⟩
  | @insert s A _ _ ih =>
    obtain ⟨q, i, k, hq⟩ := (g s).decide n p
    obtain ⟨r, j, l, hr⟩ := ih q
    refine ⟨r, j.trans i, max k l, ?_⟩
    intro t ht
    rcases mem_insert_iff.mp ht with rfl | hy
    · exact (g t).increasing n (le_max_left k l)
        (regular_lower (h.regular ((g t).member n k)) j hq)
    · exact (g t).increasing n (le_max_right k l) (hr _ hy)

def diagonalName (h : RegularSub U D) (g : Node → FunctionName D) : FunctionName D where
  cut n k := jointly g {s | rankStem s ≤ n} n k
  member n k := jointly_member h g (finitely_numbered n) n k
  increasing n := fun _ _ l _ hp s hs => (g s).increasing n l (hp s hs)
  total n := by
    apply eq_univ_of_forall
    intro _ q _
    obtain ⟨r, j, k, hr⟩ := jointly_decide h g (finitely_numbered n) n q
    exact ⟨r, mem_iUnion.mpr ⟨k, hr⟩, j⟩

theorem bound_per_stem (hu : ∀ s, Free (U s)) (hp : ∀ s, PPoint (U s))
    (h : RegularSub U D) (ha : Atomless D) (f : FunctionName (RO U)) (r : Node) :
    ∃ g : FunctionName D, ∀ p : Cond U, AtStem U p.val r →
      ∃ q : Cond U, q ≤ p ∧ AtStem U q.val r ∧
        ∀ n k, ∀ t : Cond U, t ≤ q → t ∈ g.cut n k → t ∈ f.cut n k := by
  have ho : Opened U univ := (show Cl U univ from (algebra_complete U).top).1
  let a : Cond U := ⟨_, full_condition ho (mem_univ r)⟩
  obtain ⟨b, _, hb, g, k⟩ := direct_domination hu hp h ha f a r (full_stem ho (mem_univ r))
  refine ⟨g, ?_⟩
  intro p hr
  obtain ⟨q, i, hq, j⟩ := refine_stem hu p r hr (trace_cl hu b).1
    ⟨hb.1, hb.2.2 _ hb.1 List.suffix_rfl⟩
  exact ⟨q, i, hq, fun n l t m => k n l t (m.trans (trace_reflect j))⟩

/-- The two bounds of Proposition 4.1 use the same direct refinement.
The injection is fixed before the ambient name. Both the global name
and the entire family of stemwise bounds precede the input tree. -/
theorem simultaneous_domination (hu : ∀ s, Free (U s)) (hp : ∀ s, PPoint (U s))
    (h : RegularSub U D) (ha : Atomless D) :
    ∃ e : Node → ℕ, Function.Injective e ∧ e = rankStem ∧
      ∀ f : FunctionName (RO U), ∃ g : FunctionName D, ∃ a : Node → FunctionName D,
      ∀ p : Cond U, ∀ r, AtStem U p.val r →
      ∃ q : Cond U, q ≤ p ∧ AtStem U q.val r ∧
        (∀ n k, ∀ t : Cond U, t ≤ q → t ∈ (a r).cut n k → t ∈ f.cut n k) ∧
        ∀ n ≥ e r, ∀ k, ∀ t : Cond U, t ≤ q → t ∈ g.cut n k → t ∈ f.cut n k := by
  refine ⟨rankStem, rank_injective, rfl, ?_⟩
  intro f
  choose a ha' using bound_per_stem hu hp h ha f
  refine ⟨diagonalName h a, a, ?_⟩
  intro p r hr
  obtain ⟨q, i, hq, k⟩ := ha' r p hr
  exact ⟨q, i, hq, k, fun n hn j t l u => k n j t l (u r hn)⟩

/-- The dominating subalgebra name is chosen before the input
condition. The threshold depends only on the stem of the latter. -/
theorem uniform_domination (hu : ∀ s, Free (U s)) (hp : ∀ s, PPoint (U s))
    (h : RegularSub U D) (ha : Atomless D) (f : FunctionName (RO U)) :
    ∃ g : FunctionName D, ∀ p : Cond U, ∀ r, AtStem U p.val r →
      ∃ q : Cond U, q ≤ p ∧ AtStem U q.val r ∧
        ∀ n ≥ rankStem r, ∀ k, ∀ t : Cond U, t ≤ q → t ∈ g.cut n k → t ∈ f.cut n k := by
  obtain ⟨_, _, rfl, a⟩ := simultaneous_domination hu hp h ha
  obtain ⟨g, _, hg⟩ := a f
  refine ⟨g, ?_⟩
  intro p r hr
  obtain ⟨q, i, hq, _, k⟩ := hg p r hr
  exact ⟨q, i, hq, k⟩

end Stems

#print axioms Stems.FunctionName.decide
#print axioms Stems.jointly_member
#print axioms Stems.jointly_decide
#print axioms Stems.bound_per_stem
#print axioms Stems.simultaneous_domination
#print axioms Stems.uniform_domination
