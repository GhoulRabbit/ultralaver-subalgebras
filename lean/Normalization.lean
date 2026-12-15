import LevelClassification

/-!
# Normalizing the labels of a tree

One may choose a different permutation at every input stem. During
decoding, the already recovered input prefix determines which inverse
permutation to apply next. This works even when the labels at a fixed
level are all different.
-/

namespace Stems

open Set

variable {U V : System}

def branchCode (p : Node → ℕ ≃ ℕ) : Node → Node
  | [] => []
  | i :: s => p s i :: branchCode p s

def branchDecode (p : Node → ℕ ≃ ℕ) : Node → Node
  | [] => []
  | j :: t => (p (branchDecode p t)).symm j :: branchDecode p t

theorem decode_code (p : Node → ℕ ≃ ℕ) (s) :
    branchDecode p (branchCode p s) = s := by
  induction s with
  | nil => rfl
  | cons i s ih => rw [branchCode, branchDecode, ih, Equiv.symm_apply_apply]

theorem code_decode (p : Node → ℕ ≃ ℕ) (s) :
    branchCode p (branchDecode p s) = s := by
  induction s with
  | nil => rfl
  | cons i s ih => rw [branchDecode, branchCode, ih, Equiv.apply_symm_apply]

theorem code_cl (p : Node → ℕ ≃ ℕ)
    (h : ∀ s, (U s).map (p s) = V (branchCode p s)) {X} (hx : Cl V X) :
    Cl U (branchCode p ⁻¹' X) := by
  apply cl_iff.mpr
  intro s
  have k := cl_iff.mp hx (branchCode p s)
  rw [← h, Ultrafilter.mem_map] at k
  exact k

theorem decode_cl (p : Node → ℕ ≃ ℕ)
    (h : ∀ s, (U s).map (p s) = V (branchCode p s)) {Y} (hy : Cl U Y) :
    Cl V (branchDecode p ⁻¹' Y) := by
  apply cl_iff.mpr
  intro t
  have k := cl_iff.mp hy (branchDecode p t)
  have e := h (branchDecode p t)
  rw [code_decode] at e
  have l : (p (branchDecode p t)).symm ∘ p (branchDecode p t) = id :=
    funext fun i => Equiv.symm_apply_apply _ _
  have r : (V t).map (p (branchDecode p t)).symm = U (branchDecode p t) := by
    rw [← e, Ultrafilter.map_map, l, Ultrafilter.map_id]
  rw [← r, Ultrafilter.mem_map] at k
  exact k

def nodeRecode (p : Node → ℕ ≃ ℕ)
    (h : ∀ s, (U s).map (p s) = V (branchCode p s)) : Algebra V ≃o Algebra U where
  toFun X := ⟨_, code_cl p h X.property⟩
  invFun Y := ⟨_, decode_cl p h Y.property⟩
  left_inv := by
    intro X
    apply Subtype.ext
    ext t
    change branchCode p (branchDecode p t) ∈ X.val ↔ _
    rw [code_decode]
  right_inv := by
    intro Y
    apply Subtype.ext
    ext s
    change branchDecode p (branchCode p s) ∈ Y.val ↔ _
    rw [decode_code]
  map_rel_iff' := by
    intro X Y
    constructor
    · intro i t ht
      have k : branchDecode p t ∈ branchCode p ⁻¹' X.val := by
        rw [mem_preimage, code_decode]
        exact ht
      have r : branchCode p (branchDecode p t) ∈ Y.val := i k
      rwa [code_decode] at r
    · exact fun i => preimage_mono i

theorem normalize (hu : ∀ s, Free (U s)) (hv : ∀ s, Free (V s))
    (p : Node → ℕ ≃ ℕ) (h : ∀ s, (U s).map (p s) = V (branchCode p s)) :
    Nonempty (RO U ≃o RO V) := by
  obtain ⟨f⟩ := completion_iso hu
  obtain ⟨g⟩ := completion_iso hv
  exact ⟨f.symm.trans ((nodeRecode p h).symm.trans g)⟩

end Stems

#print axioms Stems.decode_code
#print axioms Stems.code_decode
#print axioms Stems.code_cl
#print axioms Stems.decode_cl
#print axioms Stems.normalize
