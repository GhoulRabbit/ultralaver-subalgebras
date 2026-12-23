import NoSection

/-!
# Strict factors of arbitrary atomless complete subalgebras

Transport the local obstruction using only the inclusion order. After
projection back to the smaller algebra, even an ambient condition cannot
give a local inverse.
-/

namespace Stems
open Set

variable {U V : System} {D F : Set (Region U)} {G : Set (Region V)}
  (d : RegularSub U D) (g : RegularSub V G) (e : D ≃o G)

include d g in
theorem transfer_cap (X Y : D) :
    (e ⟨_, d.meet X.property Y.property⟩).val = (e X).val ∩ (e Y).val := by
  let A : D := ⟨_, d.meet X.property Y.property⟩
  let B : G := ⟨_, g.meet (e X).property (e Y).property⟩
  refine Set.Subset.antisymm ?_ ?_
  · exact subset_inter (e.monotone (show A ≤ X from inter_subset_left))
      (e.monotone (show A ≤ Y from inter_subset_right))
  · change B ≤ e A
    apply e.symm_apply_le.mp
    exact subset_inter (e.symm_apply_le.mpr (show B ≤ e X from inter_subset_left))
      (e.symm_apply_le.mpr (show B ≤ e Y from inter_subset_right))

include d g in
theorem reflect_recovery (A : D) (h : Recovery G (move e F) (e A).val) :
    Recovery D F A.val := by
  intro X hx
  let x : D := ⟨_, hx⟩
  obtain ⟨_, _, ⟨Y, hy, rfl⟩, j⟩ := h (e x).property
  rw [← transfer_cap d g e A x, ← transfer_cap d g e A Y] at j
  exact ⟨d.regular hx, Y.val, hy, congrArg Subtype.val (e.injective (Subtype.ext j))⟩

include d g e in
theorem transport_factors (h : HasStrictFactors D) : HasStrictFactors G := by
  intro A ha hn
  let a : G := ⟨A, ha⟩
  obtain ⟨B, hb, hne, i, C, j, hc, hs, k⟩ := h _ (e.symm a).property
    ((map_ne g d e.symm a).mpr hn)
  let b : D := ⟨B, hb⟩
  refine ⟨_, (e b).property, (map_ne d g e b).mpr hne, e.le_symm_apply.mp (show b ≤ e.symm a from i),
    _, move_subset e, move_regular d g e j hc, move_atomless d g e j hs, ?_⟩
  intro R hr rn hi hr'
  let r : G := ⟨R, hr⟩
  apply k _ (e.symm r).property ((map_ne g d e.symm r).mpr rn)
    (e.symm_apply_le.mpr (show r ≤ e b from hi))
  apply reflect_recovery d g e
  rw [e.apply_symm_apply]
  exact hr'

theorem finite_factors (hu : ∀ s, Free (U s)) (hp : ∀ s, PPoint (U s))
    (h : FiniteCover U) (c : RegularSub U D) (hs : Atomless D) :
    HasStrictFactors D := by
  obtain ⟨W, hw, k, ⟨f⟩⟩ := complete_subalgebra hu hp c hs
  exact transport_factors (ro_regular W) c f.symm
    (finite_strict hw (finite_descends hu hp h hw k))

theorem strict_in_ambient (h : HasStrictFactors D) (c : RegularSub U D)
    {A : Region U} (ha : A ∈ D) (hn : A.Nonempty) :
    ∃ B ∈ D, B.Nonempty ∧ B ⊆ A ∧ ∃ C ⊆ D, RegularSub U C ∧ Atomless C ∧
      ∀ R ∈ RO U, R.Nonempty → R ⊆ B → ¬ Recovery D C R := by
  obtain ⟨B, hb, n, i, C, j, hc, hs, k⟩ := h _ ha hn
  refine ⟨B, hb, n, i, C, j, hc, hs, ?_⟩
  intro R hr nm l t
  exact k _ (cover_mem c R) (nm.mono (subset_cover hr D)) (cover_le c hb l)
    (Recovery.project c hr j t)

end Stems

#print axioms Stems.transfer_cap
#print axioms Stems.reflect_recovery
#print axioms Stems.transport_factors
#print axioms Stems.finite_factors
#print axioms Stems.strict_in_ambient
