import Fronts

/-!
# Finite arrival sets

At each active stem use the P-point property to restrict the successor
map to a finite-to-one map. Discard the transitions to states numbered
below that stem. Only finitely many stems can now contribute an edge
arriving at any one state. Inactive stems keep the same state.
-/

namespace Stems

open Set

theorem finitely_numbered (m : ℕ) : {t | rankStem t ≤ m}.Finite := by
  let A := {t | rankStem t ≤ m}
  have i : rankStem '' A ⊆ ↑(Finset.range (m + 1)) := by
    rintro _ ⟨t, ht, rfl⟩
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le ht)
  exact ((Finset.finite_toSet _).subset i).of_finite_image rank_injective.injOn

namespace Presentation

variable {U : System} {C : Family} (P : Presentation U C)

def arrivals (E : Choices) (c : Node) : Set Node :=
  {t | ∃ s i, i ∈ E s ∧ t = i :: s ∧ P.a t = c ∧ P.a s ≠ c}

theorem arrival_at (hp : ∀ s, PPoint (U s)) (s : Node) :
    ∃ A ∈ U s, (∀ i ∈ A, P.a (i :: s) ≠ P.a s → rankStem s ≤ rankStem (P.a (i :: s))) ∧
      ∀ c, P.a s ≠ c → {i ∈ A | P.a (i :: s) = c}.Finite := by
  by_cases h : Active U P.a s
  · let f (i : ℕ) := P.a (i :: s)
    have h' : {i | rankStem s ≤ rankStem (f i)} ∈ U s := by
      have q : {c | rankStem c ≤ rankStem s} ∉ dist U P.a s :=
        fun k => h.infinite k (finitely_numbered _)
      exact large_mono (Ultrafilter.mem_map.mp (large_compl q))
        fun _ j => Nat.le_of_not_ge j
    have he (c : Node) : (f ⁻¹' {c})ᶜ ∈ U s :=
      large_compl (fun k => h c (Ultrafilter.mem_map.mpr k))
    obtain ⟨A, ha, hf⟩ := (hp s).countable _ he
    refine ⟨_, large_inter ha h', fun _ hi _ => hi.2, ?_⟩
    intro c _
    exact (hf c).subset (fun _ j => ⟨j.1.1, fun k => k j.2⟩)
  · refine ⟨_, stationary P.sub P.rep h, fun _ i h' => (h' i).elim, ?_⟩
    intro c k
    exact finite_empty.subset (fun _ j => (k (j.1.symm.trans j.2)).elim)

theorem finite_arrivals (hp : ∀ s, PPoint (U s)) :
    ∃ E, LargeChoices U E ∧ ∀ c, (P.arrivals E c).Finite := by
  choose E he using P.arrival_at hp
  refine ⟨E, fun s => (he s).1, ?_⟩
  intro c
  let A (s : Node) := {i ∈ E s | P.a (i :: s) = c ∧ P.a s ≠ c}
  have h (s) : (A s).Finite := by
    by_cases k : P.a s = c
    · exact finite_empty.subset (fun _ j => (j.2.2 k).elim)
    · exact ((he s).2.2 c k).subset (fun _ j => ⟨j.1, j.2.1⟩)
  have h' := (finitely_numbered (rankStem c)).biUnion
    (t := fun s => (fun i => i :: s) '' A s) (fun s _ => (h s).image _)
  refine h'.subset ?_
  rintro _ ⟨s, i, hi, rfl, rfl, k⟩
  exact mem_iUnion.mpr ⟨s, mem_iUnion.mpr ⟨(he s).2.1 i hi (Ne.symm k), i, ⟨hi, rfl, k⟩, rfl⟩⟩

end Presentation

end Stems

#print axioms Stems.finitely_numbered
#print axioms Stems.Presentation.arrival_at
#print axioms Stems.Presentation.finite_arrivals
