import ReadValues

/-!
# Transferring dense tests along a complete representation
-/

namespace Stems
open Set

variable {U V : System} {D : Set (Region U)} {G : Region U}
variable (d : RegularSub U D) (e : D ≃o RO V)

def pulled (e : D ≃o RO V) (A : RO V) : Region U := (e.symm A).val
def pulledFamily (e : D ≃o RO V) (S : Set (RO V)) : Region U := ⋃₀ (pulled e '' S)

include d in
theorem pulled_dense (S : Set (RO V)) (h : ∀ p : Cond V, ∃ A ∈ S, ∃ q ∈ A.val, q ≤ p) :
    DenseBelow (pulledFamily e S) := by
  have i : pulled e '' S ⊆ D := by
    rintro _ ⟨A, _, rfl⟩
    exact (e.symm A).property
  let X : D := ⟨_, d.join i⟩
  have j (A : RO V) (ha : A ∈ S) : A ≤ e X := by
    apply e.symm_apply_le.mp
    exact (ro_join (i.trans d.regular)).2.1 _ ⟨A, ha, rfl⟩
  have m : (univ : Region V) ⊆ (e X).val := by
    intro p _
    apply (show reg (e X).val = _ from (e X).property).le
    intro q _
    obtain ⟨A, ha, r, hr, le⟩ := h q
    exact ⟨r, j A ha hr, le⟩
  let Z : D := ⟨_, d.neg d.empty⟩
  have k : Z ≤ X := e.le_iff_le.mp ((subset_univ _).trans m)
  intro p
  have hp : p ∈ X.val := k (show p ∈ negative (∅ : Region U) from fun _ _ q => q.elim)
  exact hp p le_rfl

theorem pulled_hit {S : Set (RO V)} :
    Hits G (pulledFamily e S) ↔ ∃ A ∈ S, Hits G (pulled e A) := by
  constructor
  · rintro ⟨p, hp, _, ⟨A, ha, rfl⟩, k⟩
    exact ⟨A, ha, p, hp, k⟩
  · rintro ⟨A, ha, p, hp, k⟩
    exact ⟨p, hp, _, ⟨A, ha, rfl⟩, k⟩

theorem pulled_mono {A B : RO V} (h : A.val ⊆ B.val) :
    pulled e A ⊆ pulled e B := e.symm.monotone h

include d in
theorem pulled_overlap (hg : CompatibleBase G) {A B : RO V}
    (ha : Hits G (pulled e A)) (hb : Hits G (pulled e B)) : (A.val ∩ B.val).Nonempty := by
  by_contra hs
  have k := map_disjoint (ro_regular V) d e.symm A B (not_nonempty_iff_eq_empty.mp hs)
  obtain ⟨p, _, hp⟩ := Hits.both hg (regular_lower (d.regular (e.symm A).property))
    (regular_lower (d.regular (e.symm B).property)) ha hb
  exact not_nonempty_empty ((show ((e.symm A).val ∩ (e.symm B).val).Nonempty from ⟨p, hp⟩).mono k.le)

def treeEvent (hv : ∀ t, Free (V t)) (p : Cond V) : RO V :=
  ⟨_, lift_regular hv (trace_cl hv p)⟩

def chosen (e : D ≃o RO V) (hv : ∀ t, Free (V t)) (G : Region U) : Region V :=
  {p | Hits G (pulled e (treeEvent hv p))}

include d in
theorem pull_tree_test (hv : ∀ t, Free (V t)) {S : Region V} (hs : DenseBelow S) :
    ∃ T : Region U, DenseBelow T ∧ ∀ G, Hits G T → Hits (chosen e hv G) S := by
  refine ⟨_, pulled_dense d e (treeEvent hv '' S) ?_, ?_⟩
  · intro p
    obtain ⟨q, hq, i⟩ := hs p
    exact ⟨_, ⟨q, hq, rfl⟩, q, Subset.refl _, i⟩
  · intro G h
    obtain ⟨_, ⟨q, hq, rfl⟩, k⟩ := (pulled_hit e).mp h
    exact ⟨q, k, hq⟩

end Stems

#print axioms Stems.pulled_dense
#print axioms Stems.pulled_hit
#print axioms Stems.pulled_mono
#print axioms Stems.pulled_overlap
#print axioms Stems.pull_tree_test
