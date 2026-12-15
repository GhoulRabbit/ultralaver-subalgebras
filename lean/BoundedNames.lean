import CompactCuts

/-!
# A dominating name in the subalgebra

On a patch T define the nth cut at k to be the complement of the least
subalgebra element covering the part of T where the source cut fails.
Each such cut gives the desired bound on T. The density of controlling
histories and their subalgebra markers shows that the cuts exhaust the
unit in every row.
-/

namespace Stems.Patch

open Set

variable {U : System} {C : Family} {B : Cuts U} {P : Presentation U C}
variable (T : Patch P B)

def errorRegion (n k : ℕ) := T.area ∩ (B.b n k)ᶜ

def bound (n k : ℕ) := (proj U C (T.errorRegion n k))ᶜ

theorem error_open (n k) : Opened U (T.errorRegion n k) :=
  T.opened.inter (B.cl n k).2

theorem bound_mem (n k) : T.bound n k ∈ C := P.sub.neg (P.sub.proj_mem _)

theorem bound_controls (n k) : T.area ∩ T.bound n k ⊆ B.b n k := by
  rintro s ⟨hs, hk⟩
  by_contra hn
  exact hk ((T.error_open n k).le_proj C ⟨hs, hn⟩)

theorem bound_mono (n) : Monotone (T.bound n) := by
  intro k l h
  apply compl_subset_compl.mpr
  exact P.sub.proj_sub (P.sub.proj_mem _) ((inter_subset_inter (Subset.refl T.area)
    (compl_subset_compl.mpr (B.mono n h))).trans ((T.error_open n k).le_proj C))

theorem bound_total (n) : close U (⋃ k, T.bound n k) = univ := by
  let X := close U (⋃ k, T.bound n k)
  have hx : X ∈ C := by
    unfold X
    rw [← sUnion_range]
    apply P.sub.join
    rintro _ ⟨k, rfl⟩
    exact T.bound_mem n k
  have j (k) : T.bound n k ⊆ X := (subset_iUnion (T.bound n) k).trans le_close
  have i : T.area ⊆ X := by
    intro s hs
    by_contra h'
    have ho : Opened U (T.area ∩ Xᶜ) := T.opened.inter (P.sub.cl hx).2
    obtain ⟨t, ⟨ht, hn⟩, k, hk⟩ := T.controls_dense n ho inter_subset_left ⟨s, hs, h'⟩
    let Z := P.code (P.a T.r) (T.read t)
    have inc : T.errorRegion n k ⊆ Zᶜ := by
      rintro w ⟨hw, he⟩ hm
      exact he (hk w hw ((P.tree_decode (mem_univ _) (T.sub hw) _).mp hm))
    have hZ := P.sub.proj_sub (P.sub.neg (P.code_mem _ _)) inc
    have m : t ∈ Z := (P.good_at (mem_univ _) (T.sub ht)).2.1
    exact hn (j k (fun h => hZ h m))
  have k : proj U C (T.errorRegion n 0) ⊆ X := P.sub.proj_sub hx
    (inter_subset_left.trans i)
  apply eq_univ_of_forall
  intro s
  by_cases h : s ∈ proj U C (T.errorRegion n 0)
  · exact k h
  · exact j 0 h

def boundingName : Cuts U where
  b := T.bound
  cl := fun n k => P.sub.cl (T.bound_mem n k)
  mono := T.bound_mono
  total := T.bound_total

end Stems.Patch

#print axioms Stems.Patch.error_open
#print axioms Stems.Patch.bound_mem
#print axioms Stems.Patch.bound_controls
#print axioms Stems.Patch.bound_mono
#print axioms Stems.Patch.bound_total
