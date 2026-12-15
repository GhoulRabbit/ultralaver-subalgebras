import BoundedNames

/-!
# Coordinatewise domination on a direct refinement

A name for a function is given by the Boolean values of all its upper
cuts. The new name has all its cuts in the given atomless complete
subalgebra. The condition witnessing domination can be chosen below
any prescribed tree without changing the stem. No inequality is lost
on an exceptional finite set of coordinates.
-/

namespace Stems

open Set

structure FunctionName {U : System} (D : Set (Region U)) where
  cut : ℕ → ℕ → Region U
  member : ∀ n k, cut n k ∈ D
  increasing : ∀ n, Monotone (cut n)
  total : ∀ n, reg (⋃ k, cut n k) = univ

variable {U : System} {D : Set (Region U)}

theorem lift_row (hu : ∀ s, Free (U s)) (b : ℕ → Set Node) (hc : ∀ k, Cl U (b k)) :
    liftSet U (close U (⋃ k, b k)) = reg (⋃ k, liftSet U (b k)) := by
  have h : ∀ X ∈ range b, Cl U X := by rintro _ ⟨k, rfl⟩; exact hc k
  have j := lift_join hu h
  rw [sUnion_range, ← range_comp, sUnion_range] at j
  exact j

theorem FunctionName.cuts (hu : ∀ s, Free (U s)) (f : FunctionName (RO U)) :
    ∃ B : Cuts U, ∀ n k, liftSet U (B.b n k) = f.cut n k := by
  choose b h using fun n k => lift_onto hu (f.member n k)
  refine ⟨⟨b, fun n k => (h n k).1, ?_, ?_⟩, fun n k => (h n k).2⟩
  · intro n k l i
    apply lift_reflect hu (h n k).1.1
    rw [(h n k).2, (h n l).2]
    exact f.increasing n i
  · intro n
    apply Set.Subset.antisymm (subset_univ _)
    apply lift_reflect hu (show Cl U univ from (algebra_complete U).top).1
    rw [lift_row hu _ (fun k => (h n k).1)]
    have e : (fun k => liftSet U (b n k)) = f.cut n := funext (fun k => (h n k).2)
    rw [e, f.total]
    exact subset_univ _

def Cuts.asName (hu : ∀ s, Free (U s)) (B : Cuts U)
    (h : ∀ n k, B.b n k ∈ pullback U D) : FunctionName D where
  cut n k := liftSet U (B.b n k)
  member n k := (h n k).2
  increasing n := fun _ _ i => lift_mono (B.mono n i)
  total n := by
    rw [← lift_row hu _ (B.cl n), B.total]
    exact eq_univ_of_forall (fun _ => subset_univ _)

theorem refine_stem (hu : ∀ s, Free (U s)) (p : Cond U) (r : Node) (hr : AtStem U p.val r)
    {X} (ho : Opened U X) (hx : r ∈ X) :
    ∃ q : Cond U, q ≤ p ∧ AtStem U q.val r ∧ trace q ⊆ X := by
  have h := ho.inter (trace_cl hu p).1
  have k : r ∈ X ∩ trace p := ⟨hx, hr.1, hr.2.2 r hr.1 List.suffix_rfl⟩
  let q : Cond U := ⟨_, full_condition h k⟩
  have j : AtStem U q.val r := full_stem h k
  have i : trace q ⊆ X ∩ trace p := by
    intro t ht
    obtain ⟨s, g, l⟩ := ht.1
    exact (g.between l (trace_beyond hu j ht)).mem k
  exact ⟨q, trace_reflect (i.trans inter_subset_right), j, i.trans inter_subset_left⟩

/-- Boolean version of the domination assertion in Theorem 1.1(2).
Below q, every upper bound on g(n) is an upper bound on f(n). -/
theorem direct_domination (hu : ∀ s, Free (U s)) (hp : ∀ s, PPoint (U s))
    (h : RegularSub U D) (ha : Atomless D) (f : FunctionName (RO U))
    (p : Cond U) (r : Node) (hr : AtStem U p.val r) :
    ∃ q : Cond U, q ≤ p ∧ AtStem U q.val r ∧ ∃ g : FunctionName D,
      ∀ n k, ∀ t : Cond U, t ≤ q → t ∈ g.cut n k → t ∈ f.cut n k := by
  obtain ⟨P⟩ := presentation (pullback_complete hu h) (pullback_splits hu h ha) hp
  obtain ⟨B, hb⟩ := f.cuts hu
  obtain ⟨T, ht⟩ := patch P hp B r
  obtain ⟨q, i, hq, j⟩ := refine_stem hu p r hr T.opened
    (show r ∈ T.area from ht ▸ T.root)
  refine ⟨q, i, hq, T.boundingName.asName hu T.bound_mem, ?_⟩
  intro n k t l hk
  rw [← hb]
  exact fun _ he => T.bound_controls n k ⟨j (trace_mono l he), hk he⟩

end Stems

#print axioms Stems.lift_row
#print axioms Stems.FunctionName.cuts
#print axioms Stems.refine_stem
#print axioms Stems.direct_domination
