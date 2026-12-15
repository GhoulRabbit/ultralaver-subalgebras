import UniformFactors

/-!
# Fronts for dense open sets

A front is used through its bar property. A choice of large successor
sets bars a set of undecided stems if that set contains no starting
point of a path continuing forever along the chosen successors. The
argument quantifies over sets of possible continuations, so no ordinal
ranks or names for infinite paths are needed.
-/

namespace Stems

open Set

variable {U : System} {X : Set Node}

abbrev Choices := Node → Set ℕ

def LargeChoices (U : System) (E : Choices) := ∀ s, E s ∈ U s

def Continues (E : Choices) (F : Set Node) : Prop :=
  ∀ s ∈ F, ∃ i ∈ E s, i :: s ∈ F

def Bars (E : Choices) (X : Set Node) (r : Node) : Prop :=
  ∀ F : Set Node, F ⊆ Xᶜ → Continues E F → r ∉ F

def Reach (U : System) (X : Set Node) : Set Node :=
  {s | ∃ E, LargeChoices U E ∧ Bars E X s}

theorem reach_successors (s : Node) (h : {i | i :: s ∈ Reach U X} ∈ U s) :
    s ∈ Reach U X := by
  classical
  let A := {i | i :: s ∈ Reach U X}
  have ex (i : ℕ) : ∃ E, LargeChoices U E ∧ (i ∈ A → Bars E X (i :: s)) := by
    by_cases k : i ∈ A
    · obtain ⟨E, he, j⟩ := (show i :: s ∈ Reach U X from k)
      exact ⟨E, he, fun _ => j⟩
    · exact ⟨fun _ => univ, fun _ => large_all _, fun j => (k j).elim⟩
  choose E he using ex
  let D (t : Node) := if t = s then A else E (first s t) t
  have hd : LargeChoices U D := by
    intro t
    unfold D
    split
    · subst t
      exact h
    · exact (he _).1 _
  refine ⟨D, hd, ?_⟩
  intro F hf k hs
  obtain ⟨i, hi, h'⟩ := k s hs
  rw [show D s = A from if_pos rfl] at hi
  let G := {t ∈ F | i :: s <:+ t}
  have hg : Continues (E i) G := by
    rintro t ⟨ht, j⟩
    obtain ⟨a, ha, hm⟩ := k t ht
    have hn : t ≠ s := by
      rintro rfl
      exact Nat.not_succ_le_self t.length j.length_le
    rw [show D t = E (first s t) t from if_neg hn, first_eq j] at ha
    exact ⟨a, ha, hm, j.trans (List.suffix_cons _ _)⟩
  exact (he i).2 hi G (fun _ j => hf j.1) hg ⟨h', List.suffix_rfl⟩

theorem reach_dense (h : close U X = univ) (s : Node) : s ∈ Reach U X := by
  have ho : Opened U (Reach U X)ᶜ := by
    intro t ht
    exact large_compl (fun k => ht (reach_successors t k))
  by_contra k
  apply ho.avoid _ s k
  · rw [h]
    exact mem_univ _
  · intro t ht hm
    exact ht ⟨fun _ => univ, fun _ => large_all _, fun _ i _ e => i e hm⟩

/-- Keep the restrictions selected at every prefix, evaluated at s. -/
def along (E : Node → Choices) (s : Node) : Node → Set ℕ
  | [] => E [] s
  | i :: t => E (i :: t) s ∩ along E s t

theorem along_large {E : Node → Choices} (h : ∀ r, LargeChoices U (E r))
    (s t : Node) : along E s t ∈ U s := by
  induction t with
  | nil => exact h _ _
  | cons i t ih => exact large_inter (h _ _) ih

theorem along_sub (E : Node → Choices) (s : Node) {r t : Node} (h : r <:+ t) :
    along E s t ⊆ E r s := by
  induction t with
  | nil =>
    rw [h.eq_of_length_le (Nat.zero_le _)]
    exact Subset.refl _
  | cons i t ih =>
    rcases List.suffix_cons_iff.mp h with rfl | k
    · exact inter_subset_left
    · exact inter_subset_right.trans (ih k)

theorem simultaneous_bar (h : close U X = univ) :
    ∃ E, LargeChoices U E ∧ ∀ r, Bars E X r := by
  have ex (r) : ∃ E, LargeChoices U E ∧ Bars E X r := reach_dense h r
  choose E he using ex
  refine ⟨fun s => along E s s, fun s => along_large (fun r => (he r).1) _ _, ?_⟩
  intro r F hf k hr
  let G := {s ∈ F | r <:+ s}
  have hg : Continues (E r) G := by
    rintro t ⟨ht, j⟩
    obtain ⟨a, ha, hm⟩ := k t ht
    exact ⟨a, along_sub E t j ha, hm, j.trans (List.suffix_cons _ _)⟩
  exact (he r).2 G (fun _ j => hf j.1) hg ⟨hr, List.suffix_rfl⟩

end Stems

#print axioms Stems.reach_successors
#print axioms Stems.reach_dense
#print axioms Stems.along_large
#print axioms Stems.along_sub
#print axioms Stems.simultaneous_bar
