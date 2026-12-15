import Regular

/-!
# Weak P-points and neighborhoods of a stem

The weak P-point condition separates W from the other nonprincipal
members of an arbitrary countable list. Repetitions of W are harmless.
-/

namespace Stems

open Set

variable {U : System} {W : Ultrafilter ℕ} {Z : Ultrafilter Node} {s t r : Node}

def WeakP (W : Ultrafilter ℕ) : Prop :=
  ∀ Q : ℕ → Ultrafilter ℕ, ∃ A ∈ W, ∀ n, Free (Q n) → A ∈ Q n → Q n = W

theorem Free.tail (hw : Free W) (n : ℕ) : {i | n ≤ i} ∈ W := by
  have hn : {i | i < n} ∉ W := fun k => hw.infinite k (finite_lt_nat n)
  exact large_mono (large_compl hn) fun i he => Nat.le_of_not_lt (show ¬i < n from he)

theorem PPoint.weak (hp : PPoint W) : WeakP W := by
  classical
  intro Q
  have ex (n) : ∃ A ∈ W, A ∈ Q n → Q n = W := by
    by_cases k : Q n = W
    · exact ⟨_, large_all _, fun _ => k⟩
    · by_contra hn
      apply k
      apply Ultrafilter.eq_of_le
      intro A ha
      by_contra he
      exact hn ⟨A, ha, fun hq => (he hq).elim⟩
  choose u hu using ex
  obtain ⟨A, ha, hf⟩ := hp u (fun n => (hu n).1)
  refine ⟨A, ha, ?_⟩
  intro n hq k
  apply (hu n).2
  by_contra hn
  exact hq.infinite (large_inter k (large_compl hn)) (hf n)

def cone (s : Node) : Set Node := {t | s <:+ t}

theorem cone_cl (hu : ∀ s, Free (U s)) (r : Node) : Cl U (cone r) := by
  apply cl_iff.mpr
  intro s
  constructor
  · intro k
    exact large_mono (large_all _) fun i _ =>
      (show r <:+ s from k).trans (List.suffix_cons i s)
  · intro k
    by_contra hn
    have e (i : ℕ) (hi : r <:+ i :: s) : r = i :: s :=
      (List.suffix_cons_iff.mp hi).resolve_right hn
    obtain ⟨j, hj⟩ := large_exists k
    exact hu s j (large_mono k fun i hi =>
      mem_singleton_iff.mpr (List.cons.inj ((e i hi).symm.trans (e j hj))).1)

theorem separate_stems (hu : ∀ s, Free (U s))
    (he : ∀ X ∈ Algebra U, (r ∈ X ↔ s ∈ X)) : r = s := by
  have i : r <:+ s := (he _ (cone_cl hu r)).mp List.suffix_rfl
  have j : s <:+ r := (he _ (cone_cl hu s)).mpr List.suffix_rfl
  exact i.eq_of_length_le j.length_le

theorem child_unique {i j : ℕ} (hi : i :: s <:+ t) (hj : j :: s <:+ t) : i = j := by
  rcases List.suffix_or_suffix_of_suffix hi hj with h | h
  · exact (List.cons.inj (h.eq_of_length rfl)).1
  · exact (List.cons.inj (h.eq_of_length rfl)).1.symm

open Classical in
noncomputable def first (s t : Node) : ℕ :=
  if h : ∃ i, i :: s <:+ t then h.choose else 0

theorem first_eq {i : ℕ} (h : i :: s <:+ t) : first s t = i := by
  have e : ∃ j, j :: s <:+ t := ⟨i, h⟩
  unfold first
  rw [dif_pos e]
  exact child_unique e.choose_spec h

theorem first_below (h : s <:+ t) (k : t ≠ s) : first s t :: s <:+ t := by
  obtain ⟨u, rfl⟩ := h
  induction u using List.reverseRecOn with
  | nil => exact (k rfl).elim
  | append_singleton u i _ =>
    have he : i :: s <:+ (u ++ [i]) ++ s := by
      rw [List.append_assoc]
      exact List.suffix_append _ _
    rw [first_eq he]
    exact he

/-- A non-stem restriction to the clopen algebra. -/
def Away (U : System) (Z : Ultrafilter Node) : Prop :=
  ∀ t : Node, ∃ X ∈ Algebra U, t ∈ X ∧ X ∉ Z

theorem Away.free (h : Away U Z) : Free Z := by
  intro t ht
  obtain ⟨X, _, hx, hn⟩ := h t
  exact hn ((large_singleton ht).mpr hx)

theorem stem_of_not_away (h : ¬ Away U Z) : ∃ t, Tends (Algebra U) Z t := by
  classical
  unfold Away at h
  obtain ⟨t, ht⟩ := not_forall.mp h
  have k (X) (hx : X ∈ Algebra U) (he : t ∈ X) : X ∈ Z := by
    by_contra hn
    exact ht ⟨X, hx, he, hn⟩
  refine ⟨t, fun X hx => ⟨?_, k X hx⟩⟩
  intro he
  by_contra hn
  exact Ultrafilter.compl_mem_iff_not_mem.mp (k _ ((algebra_complete U).neg hx) hn) he

end Stems

#print axioms Stems.Free.tail
#print axioms Stems.PPoint.weak
#print axioms Stems.cone_cl
#print axioms Stems.separate_stems
#print axioms Stems.child_unique
#print axioms Stems.first_eq
#print axioms Stems.first_below
#print axioms Stems.Away.free
#print axioms Stems.stem_of_not_away
