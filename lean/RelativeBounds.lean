import AtomProduct
import Evaluate

/-!
# Direct bounds before choosing an atomless component

For a possibly atomic subalgebra D, one D-name works simultaneously
on the entire complement of the sum of its atoms. Its value on the
atomic part is fixed at zero.
-/

namespace Stems
open Set

variable {U : System} {D : Set (Region U)} {X Y A : Region U}
  {G : Region U}

/-- Boolean implication. -/
def onPart (A X : Region U) := negative (A ∩ negative X)

theorem onPart_extends (X A : Region U) (hx : X ∈ RO U) : X ⊆ onPart A X :=
  fun _ h _ i k => k.2 _ le_rfl (regular_lower hx i h)

theorem onPart_agrees (ha : A ∈ RO U) (hx : X ∈ RO U) :
    A ∩ onPart A X = A ∩ X := by
  unfold onPart
  rw [← meet_neg_local ha (negative X), ro_double_neg hx]

theorem onPart_mono (i : X ⊆ Y) (A : Region U) : onPart A X ⊆ onPart A Y :=
  fun _ h q j k => h q j ⟨k.1, fun r l b => k.2 r l (i b)⟩

def toPart (d : RegularSub U D) (g : FunctionName (atomProduct (RO U) D)) :
    FunctionName D where
  cut n k := onPart (diffuse D) (g.cut n k)
  member n k := d.neg (((atomProduct_sub (ro_regular U) d).neg (g.member n k)).2)
  increasing n := fun _ _ i => onPart_mono (g.increasing n i) _
  total n := by
    refine Set.Subset.antisymm (subset_univ _) ?_
    have h : (⋃ k, g.cut n k) ⊆ ⋃ k, onPart (diffuse D) (g.cut n k) :=
      iUnion_mono fun k => onPart_extends _ _ (g.member n k).1
    exact (g.total n).ge.trans (reg_mono h)

theorem toPart_agrees (d : RegularSub U D) (g : FunctionName (atomProduct (RO U) D))
    (n k : ℕ) : diffuse D ∩ (toPart d g).cut n k = diffuse D ∩ g.cut n k :=
  onPart_agrees (d.regular (diffuse_member d)) (g.member n k).1

theorem toPart_atomic (d : RegularSub U D) (g : FunctionName (atomProduct (RO U) D))
    (n : ℕ) : negative (diffuse D) ⊆ (toPart d g).cut n 0 :=
  fun _ h q i k => h q i k.1

theorem toPart_reads (d : RegularSub U D) (g : FunctionName (atomProduct (RO U) D))
    (i : CompatibleBase G) (h : (G ∩ diffuse D).Nonempty) {y : ℕ → ℕ}
    (hy : Reads G g y) : Reads G (toPart d g) y := by
  obtain ⟨p, ip, hp⟩ := h
  intro n k
  rw [hy n k]
  constructor
  · rintro ⟨q, iq, hq⟩
    exact ⟨q, iq, onPart_extends _ _ (g.member n k).1 hq⟩
  · rintro ⟨q, iq, hq⟩
    obtain ⟨t, it, j, l⟩ := i p ip q iq
    have ht : t ∈ diffuse D ∩ (toPart d g).cut n k :=
      ⟨diffuse_lower D j hp, regular_lower (d.regular ((toPart d g).member n k)) l hq⟩
    rw [toPart_agrees] at ht
    exact ⟨t, it, ht.2⟩

theorem simultaneous_local_bounds (hu : ∀ s, Free (U s)) (hp : ∀ s, PPoint (U s))
    (d : RegularSub U D) (f : FunctionName (RO U)) :
    ∃ g : FunctionName D, ∃ a : Node → FunctionName D,
      (∀ n, negative (diffuse D) ⊆ g.cut n 0) ∧
      ∀ p : Cond U, ∀ r, AtStem U p.val r →
      ∃ q : Cond U, q ≤ p ∧ AtStem U q.val r ∧
        (∀ n k, ∀ t : Cond U, t ≤ q → t ∈ diffuse D → t ∈ (a r).cut n k → t ∈ f.cut n k) ∧
        ∀ n ≥ rankStem r, ∀ k, ∀ t : Cond U, t ≤ q → t ∈ diffuse D →
          t ∈ g.cut n k → t ∈ f.cut n k := by
  obtain ⟨_, _, rfl, h⟩ := simultaneous_domination hu hp (atomProduct_sub (ro_regular U) d)
    (atomProduct_splits d d.regular (ambient_splits hu))
  obtain ⟨g, a, hg⟩ := h f
  refine ⟨toPart d g, fun s => toPart d (a s), toPart_atomic d g, ?_⟩
  intro p r hr
  obtain ⟨q, j, hq, ha, k⟩ := hg p r hr
  refine ⟨q, j, hq, ?_, ?_⟩
  · intro n b t l ht hb
    exact ha n b t l ((toPart_agrees d (a r) n b).le ⟨ht, hb⟩).2
  · intro n i b t l ht hb
    exact k n i b t l ((toPart_agrees d g n b).le ⟨ht, hb⟩).2

theorem relative_reading (hu : ∀ s, Free (U s)) (hp : ∀ s, PPoint (U s))
    (d : RegularSub U D) (f : FunctionName (RO U)) :
    ∃ g : FunctionName D, ∃ A : ℕ → Region U, (∀ n, DenseBelow (A n)) ∧
      ∀ G : Region U, CompatibleBase G → (G ∩ diffuse D).Nonempty →
        (∀ n, (G ∩ A n).Nonempty) →
        ∃ x y : ℕ → ℕ, Reads G f x ∧ Reads G g y ∧ ∃ m, ∀ n ≥ m, x n ≤ y n := by
  obtain ⟨g, A, ha, h⟩ := eventual_reading hu hp (atomProduct_sub (ro_regular U) d)
    (atomProduct_splits d d.regular (ambient_splits hu)) f
  refine ⟨toPart d g, A, ha, ?_⟩
  intro B i j hb
  obtain ⟨x, y, hx, hy, k⟩ := h B i hb
  exact ⟨x, y, hx, toPart_reads d g i j hy, k⟩

end Stems

#print axioms Stems.onPart_extends
#print axioms Stems.onPart_agrees
#print axioms Stems.onPart_mono
#print axioms Stems.toPart_agrees
#print axioms Stems.toPart_atomic
#print axioms Stems.toPart_reads
#print axioms Stems.simultaneous_local_bounds
#print axioms Stems.relative_reading
