import Arrival

/-!
# Names for functions in terms of upper bounds

The clopen cut at n,k is the truth value of the assertion that the nth
coordinate is at most k. A row is increasing and its clopen join is top.
For every row choose a bar of deciding stems and fuse all the choices.
Beyond depth n preserve every bound already obtained in that row.
-/

namespace Stems

open Set

structure Cuts (U : System) where
  b : ℕ → ℕ → Set Node
  cl : ∀ n k, Cl U (b n k)
  mono : ∀ n, Monotone (b n)
  total : ∀ n, close U (⋃ k, b n k) = univ

namespace Cuts

variable {U : System} (B : Cuts U)

def decided (n : ℕ) : Set Node := ⋃ k, B.b n k

def stays (n : ℕ) (s : Node) : Set ℕ := {i | ∀ k, s ∈ B.b n k → i :: s ∈ B.b n k}

theorem stays_large (n : ℕ) (s : Node) : B.stays n s ∈ U s := by
  classical
  by_cases h : ∃ k, s ∈ B.b n k
  · refine large_mono ((B.cl n (Nat.find h)).1 s (Nat.find_spec h)) ?_
    intro i hi k hk
    exact B.mono n (Nat.find_min' h hk) hi
  · exact large_mono (large_all _) (fun _ _ k hk => (h ⟨k, hk⟩).elim)

theorem diagonal {W : Ultrafilter ℕ} (A : ℕ → Set ℕ) (h : ∀ n, A n ∈ W) (m : ℕ) :
    {i | ∀ n ≤ m, i ∈ A n} ∈ W := by
  induction m with
  | zero =>
    refine large_mono (h 0) ?_
    intro i hi n hn
    rwa [Nat.eq_zero_of_le_zero hn]
  | succ m ih =>
    refine large_mono (large_inter ih (h (m+1))) ?_
    intro i hi n hn
    rcases Nat.eq_or_lt_of_le hn with rfl | k
    · exact hi.2
    · exact hi.1 n (Nat.le_of_lt_succ k)

structure Reading {U : System} (B : Cuts U) where
  E : Choices
  large : LargeChoices U E
  stable : ∀ s, ∀ i ∈ E s, ∀ n ≤ s.length, i ∈ B.stays n s
  bar : ∀ n, ∀ F ⊆ (B.decided n)ᶜ, (∀ s ∈ F, n ≤ s.length) → Continues E F → F = ∅

theorem reading : Nonempty B.Reading := by
  choose A h using fun n => simultaneous_bar (B.total n)
  let E (s : Node) := {i | ∀ n ≤ s.length, i ∈ A n s ∩ B.stays n s}
  refine ⟨⟨E, ?_, ?_, ?_⟩⟩
  · intro s
    exact diagonal (fun n => A n s ∩ B.stays n s)
      (fun n => large_inter ((h n).1 s) (B.stays_large n s)) _
  · intro s i hi n hn
    exact (hi n hn).2
  · intro n F hf hl he
    have k : Continues (A n) F := by
      intro s hs
      obtain ⟨i, hi, j⟩ := he s hs
      exact ⟨i, (hi n (hl s hs)).1, j⟩
    exact not_nonempty_iff_eq_empty.mp (fun ⟨r, hr⟩ => (h n).2 r F hf k hr)

theorem finite_bound (n : ℕ) {F : Set Node} (h : F.Finite) (i : F ⊆ B.decided n) :
    ∃ k, F ⊆ B.b n k := by
  induction F, h using Set.Finite.induction_on with
  | empty => exact ⟨0, empty_subset _⟩
  | @insert s F _ _ ih =>
    obtain ⟨l, hl⟩ := mem_iUnion.mp (i (mem_insert _ _))
    obtain ⟨k, hk⟩ := ih ((subset_insert _ _).trans i)
    exact ⟨max k l, insert_subset (B.mono n (le_max_right k l) hl)
      (hk.trans (B.mono n (le_max_left k l)))⟩

end Cuts

end Stems

#print axioms Stems.Cuts.stays_large
#print axioms Stems.Cuts.diagonal
#print axioms Stems.Cuts.reading
#print axioms Stems.Cuts.finite_bound
