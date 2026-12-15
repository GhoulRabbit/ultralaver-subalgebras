import FixedPoints
import Tails

/-!
# Classification of level systems

Mutual RK reductions give coordinate permutations. Applying them along
the matched tails, and deleting the two finite prefixes, yields the
required isomorphism. With necessity from matched chains this completes
the two classifications.
-/

namespace Stems

open Set

variable {L M : Levels}

def permute (p : ℕ → ℕ ≃ ℕ) : Node → Node
  | [] => []
  | i :: s => p s.length i :: permute p s

theorem permute_length (p : ℕ → ℕ ≃ ℕ) (s) : (permute p s).length = s.length := by
  induction s with
  | nil => rfl
  | cons i s ih => rw [permute, List.length_cons, ih]; rfl

theorem permute_inverse (p : ℕ → ℕ ≃ ℕ) (s) :
    permute (fun n => (p n).symm) (permute p s) = s := by
  induction s with
  | nil => rfl
  | cons i s ih => rw [permute, permute, permute_length, Equiv.symm_apply_apply, ih]

theorem permute_cl (p : ℕ → ℕ ≃ ℕ) (h : ∀ n, (L n).map (p n) = M n)
    {X} (hx : Cl (level M) X) :
    Cl (level L) (permute p ⁻¹' X) := by
  apply cl_iff.mpr
  intro s
  have k := cl_iff.mp hx (permute p s)
  rw [level, permute_length, ← h, Ultrafilter.mem_map] at k
  exact k

theorem inverse_law (p : ℕ → ℕ ≃ ℕ) (h : ∀ n, (L n).map (p n) = M n) (n) :
    (M n).map (p n).symm = L n := by
  have e : (p n).symm ∘ p n = id := funext fun i => (p n).symm_apply_apply i
  rw [← h n, Ultrafilter.map_map, e, Ultrafilter.map_id]

def recode (p : ℕ → ℕ ≃ ℕ) (h : ∀ n, (L n).map (p n) = M n) : LA M ≃o LA L where
  toFun X := ⟨_, permute_cl p h X.property⟩
  invFun Y := ⟨_, permute_cl (fun n => (p n).symm) (inverse_law p h) Y.property⟩
  left_inv := by
    intro X
    apply Subtype.ext
    ext s
    have e : permute p (permute (fun n => (p n).symm) s) = s :=
      permute_inverse (fun n => (p n).symm) s
    change permute p (permute (fun n => (p n).symm) s) ∈ X.val ↔ _
    rw [e]
  right_inv := by
    intro Y
    apply Subtype.ext
    ext s
    change permute (fun n => (p n).symm) (permute p s) ∈ Y.val ↔ _
    rw [permute_inverse]
  map_rel_iff' := by
    intro X Y
    constructor
    · intro i s hs
      have e : permute p (permute (fun n => (p n).symm) s) = s :=
        permute_inverse (fun n => (p n).symm) s
      have h' : permute (fun n => (p n).symm) s ∈ permute p ⁻¹' X.val := by
        rw [mem_preimage, e]
        exact hs
      have k : permute p (permute (fun n => (p n).symm) s) ∈ Y.val := i h'
      rwa [e] at k
    · exact fun i => preimage_mono i

theorem tail_sufficient (hu : ∀ n, Free (L n)) (hv : ∀ n, Free (M n))
    (h : TailMatch L M) : Nonempty (RO (level L) ≃o RO (level M)) := by
  classical
  obtain ⟨a, b, k⟩ := h
  choose p hp using fun n => mutual_permutation (k n).1 (k n).2
  have e : LA (shift M b) ≃o LA (shift L a) := recode p hp
  obtain ⟨g⟩ := drop_many L a
  obtain ⟨j⟩ := drop_many M b
  obtain ⟨f⟩ := completion_iso (U := level L) (fun s => hu s.length)
  obtain ⟨q⟩ := completion_iso (U := level M) (fun s => hv s.length)
  exact ⟨f.symm.trans (g.trans (e.symm.trans (j.symm.trans q)))⟩

/-- Theorem 1.2(2). -/
theorem level_isomorphisms (hu : ∀ n, Free (L n)) (hv : ∀ n, Free (M n))
    (hp : ∀ n, WeakP (L n)) (hq : ∀ n, WeakP (M n)) :
    Nonempty (RO (level L) ≃o RO (level M)) ↔ TailMatch L M :=
  ⟨fun ⟨e⟩ => tail_necessary hu hv hp hq e, tail_sufficient hu hv⟩

/-- Theorem 1.2(1) with its original hypotheses. -/
theorem ppoint_level_embeddings (hu : ∀ n, Free (L n)) (hv : ∀ n, Free (M n))
    (hp : ∀ n, PPoint (L n)) (hq : ∀ n, PPoint (M n)) :
    CompletelyEmbeds (level L) (level M) ↔ Subsequence L M :=
  level_embeddings hu hv hp (fun n => (hq n).weak)

end Stems

#print axioms Stems.permute_length
#print axioms Stems.permute_inverse
#print axioms Stems.permute_cl
#print axioms Stems.inverse_law
#print axioms Stems.tail_sufficient
#print axioms Stems.level_isomorphisms
#print axioms Stems.ppoint_level_embeddings
