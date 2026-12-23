import PulledTests

/-!
# Recovering an infinite sequence from its set of prefixes

Nodes are stored with the newest digit first.
-/

namespace Stems
open Set

def seg (f : ℕ → ℕ) : ℕ → Node
  | 0 => []
  | n+1 => f n :: seg f n

theorem seg_length (f : ℕ → ℕ) (n : ℕ) : (seg f n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [seg, List.length_cons, ih]

def PathBits (z : Set Node) : Prop :=
  (∀ n, ∃ s ∈ z, s.length = n) ∧ ∀ s ∈ z, ∀ t ∈ z, s <:+ t ∨ t <:+ s

theorem seg_unique {f g : ℕ → ℕ} (h : range (seg f) = range (seg g)) : f = g := by
  funext n
  obtain ⟨m, k⟩ := h.le (mem_range_self (f := seg f) (n+1))
  have a := congrArg List.length k
  rw [seg_length, seg_length] at a
  subst m
  exact (List.cons.inj k).1.symm

theorem path_iff {z : Set Node} (h : PathBits z) : ∃! f : ℕ → ℕ, z = range (seg f) := by
  choose a ha k using h.1
  have step (n) : ∃ i, a (n+1) = i :: a n := by
    have i : a n <:+ a (n+1) := by
      rcases h.2 _ (ha n) _ (ha (n+1)) with j | j
      · exact j
      · have u := j.length_le
        rw [k, k] at u
        exact (Nat.not_succ_le_self n u).elim
    obtain ⟨l, j⟩ := i
    have u : l.length + n = n + 1 := by
      calc
        _ = (l ++ a n).length := by rw [List.length_append, k]
        _ = _ := by rw [j, k]
    cases l with
    | nil => simp at u
    | cons b l =>
      cases l with
      | nil => exact ⟨b, j.symm⟩
      | cons c l => simp only [List.length_cons] at u; omega
  choose f hf using step
  have e (n) : a n = seg f n := by
    induction n with
    | zero => exact List.length_eq_zero_iff.mp (k 0)
    | succ n ih => rw [hf, ih, seg]
  have eq : z = range (seg f) := by
    refine Set.Subset.antisymm ?_ (range_subset_iff.mpr (fun n => (e n) ▸ ha n))
    intro s hs
    refine ⟨s.length, (e s.length).symm.trans ?_⟩
    rcases h.2 s hs _ (ha s.length) with j | j
    · exact (j.eq_of_length (k _).symm).symm
    · exact j.eq_of_length (k _)
  exact ⟨f, eq, fun _ i => seg_unique (i.symm.trans eq)⟩

theorem suffix_at (s : Node) (n : ℕ) (h : n ≤ s.length) :
    ∃ t : Node, t <:+ s ∧ t.length = n := by
  induction s with
  | nil => exact ⟨[], List.suffix_rfl, (Nat.eq_zero_of_le_zero h).symm⟩
  | cons i s ih =>
    rcases Nat.eq_or_lt_of_le h with e | e
    · exact ⟨_, List.suffix_rfl, e.symm⟩
    obtain ⟨t, ht, k⟩ := ih (Nat.le_of_lt_succ e)
    exact ⟨t, ht.trans (List.suffix_cons _ _), k⟩

end Stems

#print axioms Stems.seg_length
#print axioms Stems.seg_unique
#print axioms Stems.path_iff
#print axioms Stems.suffix_at
