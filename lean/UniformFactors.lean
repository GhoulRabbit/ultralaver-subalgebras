import Selective
import Threshold

/-!
# The distinction between isomorphism and equality

For a free selective ultrafilter, every atomless complete subalgebra
of the constant system is isomorphic to the whole, yet each such
subalgebra has a proper atomless complete subalgebra of its own.
-/

namespace Stems

open Set

variable {W : Ultrafilter ℕ}

theorem Selective.ppoint (hs : Selective W) : PPoint W := by
  classical
  intro u hu
  let B := {x | ∃ n, x ∉ u n}
  by_cases hb : B ∈ W
  · let f (x : ℕ) := if e : ∃ n, x ∉ u n then Nat.find e else 0
    have hf (x : ℕ) (hx : x ∈ B) : x ∉ u (f x) := by
      have e : ∃ n, x ∉ u n := hx
      dsimp only [f]
      rw [dif_pos e]
      exact Nat.find_spec e
    obtain ⟨A, ha, k⟩ := hs f
    rcases k with ⟨c, hc⟩ | hi
    · obtain ⟨x, ⟨hx, hy⟩, hz⟩ := large_exists (large_inter (large_inter ha hb) (hu c))
      rw [← hc x hx] at hz
      exact False.elim (hf x hy hz)
    · refine ⟨A ∩ B, large_inter ha hb, ?_⟩
      intro n
      have k : f '' ((A ∩ B) \ u n) ⊆ Iic n := by
        rintro _ ⟨x, ⟨_, hm⟩, rfl⟩
        have e : ∃ m, x ∉ u m := ⟨n, hm⟩
        change f x ≤ n
        dsimp only [f]
        rw [dif_pos e]
        exact Nat.find_min' e hm
      have bounded : (Iic n).Finite := by
        have r : Iic n ⊆ ↑(Finset.range (n + 1)) := by
          intro i hi
          exact Finset.mem_range.mpr (Nat.lt_succ_of_le hi)
        exact (Finset.finite_toSet _).subset r
      exact (bounded.subset k).of_finite_image (hi.mono (fun _ h => h.1.1))
  · refine ⟨Bᶜ, large_compl hb, ?_⟩
    intro n
    exact finite_empty.subset (fun _ h => False.elim (h.1 ⟨n, h.2⟩))

theorem uniform_no_simple (hw : Free W) (hp : PPoint W) :
    ¬ContainsSimple (uniformSystem W) := by
  intro h
  obtain ⟨j, hj⟩ := (simple_threshold (L := fun _ => W) (fun _ => hw)
    (fun _ => hp)).mpr h 0
  exact hj 0 (Nat.le_refl _) (Near.refl W)

theorem selective_factors (hw : Free W) (hs : Selective W)
    (D : Set (Region (uniformSystem W))) (hd : RegularSub (uniformSystem W) D)
    (ha : Atomless D) :
    Nonempty (D ≃o RO (uniformSystem W)) ∧
      ∃ F : Set (Region (uniformSystem W)), F ⊂ D ∧ RegularSub (uniformSystem W) F ∧
        Atomless F ∧ Nonempty (F ≃o D) := by
  classical
  have q := (uniform_selectivity hw hs.ppoint).mpr hs
  obtain ⟨e⟩ := q D hd ha
  refine ⟨⟨e⟩, ?_⟩
  by_contra k
  apply uniform_no_simple hw hs.ppoint
  refine ⟨D, hd, ha, ?_⟩
  intro F i hf hfa
  apply Set.Subset.antisymm i
  by_contra j
  obtain ⟨g⟩ := q F hf hfa
  exact k ⟨F, ⟨i, j⟩, hf, hfa, ⟨g.trans e.symm⟩⟩

end Stems

#print axioms Stems.Selective.ppoint
#print axioms Stems.uniform_no_simple
#print axioms Stems.selective_factors
