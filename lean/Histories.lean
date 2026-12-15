import Markers

/-!
# Histories of changes

The marker for a finite history is the intersection of its transition
markers. At a stem satisfying its own marker, every marker it satisfies is
exactly that of a prefix of its history. This is the decoding step.
-/

namespace Stems

open Set

abbrev Word := List Node

/-- The state at the end of a history, with initial state b. -/
def lastAt (b : Node) : Word → Node
  | [] => b
  | c :: v => lastAt c v

theorem lastAt_append (b : Node) (v w : Word) :
    lastAt b (v ++ w) = lastAt (lastAt b v) w := by
  induction v generalizing b with
  | nil => rfl
  | cons c v ih => exact ih c

theorem lastAt_step (b : Node) (v : Word) (c : Node) : lastAt b (v ++ [c]) = c := by
  rw [lastAt_append]
  rfl

theorem one_step {α : Type} {v w : List α} {c : α}
    (h : v <+: w ++ [c]) : v <+: w ∨ v = w ++ [c] := by
  induction w generalizing v with
  | nil =>
    rcases List.prefix_cons_iff.mp h with e | ⟨t, rfl, ht⟩
    · exact Or.inl (List.prefix_nil.mpr e)
    · rw [List.prefix_nil.mp ht]
      exact Or.inr rfl
  | cons a w ih =>
    cases v with
    | nil => exact Or.inl List.nil_prefix
    | cons b v =>
      obtain ⟨rfl, hp⟩ := List.cons_prefix_cons.mp h
      exact (ih hp).imp (List.prefix_cons_inj _).mpr (congrArg (List.cons _))

/-- Grow a rooted tree by keeping just the descendants satisfying Q at
every step after the root. -/
inductive Grow (r : Node) (Q : Set Node) : Node → Prop
  | root : Grow r Q r
  | step {s : Node} {i : ℕ} : Grow r Q s → i :: s ∈ Q → Grow r Q (i :: s)

theorem Grow.mem {r s : Node} {Q : Set Node} (h : Grow r Q s) (hr : r ∈ Q) : s ∈ Q := by
  cases h with
  | root => exact hr
  | step _ he => exact he

theorem Grow.length {r s : Node} {Q : Set Node} (h : Grow r Q s) : r.length ≤ s.length := by
  induction h with
  | root => exact le_rfl
  | step _ _ ih => exact Nat.le_succ_of_le ih

variable {U : System} {C : Family}

namespace Presentation

variable (P : Presentation U C)

/-- A transition list is read forwards, unlike a stem. -/
def code (b : Node) : Word → Set Node
  | [] => univ
  | c :: w => P.d b c ∩ code c w

theorem code_mem (b : Node) (v : Word) : P.code b v ∈ C := by
  induction v generalizing b with
  | nil => exact P.sub.top
  | cons c v ih => exact P.sub.meet (P.members b c) (ih c)

theorem code_append (b : Node) (v w : Word) :
    P.code b (v ++ w) = P.code b v ∩ P.code (lastAt b v) w := by
  induction v generalizing b with
  | nil => simp only [List.nil_append, code, lastAt, univ_inter]
  | cons c v ih => rw [List.cons_append, code, ih, code, lastAt, inter_assoc]

theorem code_step (b : Node) (v : Word) (c : Node) :
    P.code b (v ++ [c]) = P.code b v ∩ P.d (lastAt b v) c := by
  rw [P.code_append, code, code, inter_univ]

theorem code_sub (b : Node) {v w : Word} (h : v <+: w) : P.code b w ⊆ P.code b v := by
  obtain ⟨t, rfl⟩ := h
  rw [P.code_append]
  exact inter_subset_left

theorem decode (b : Node) {v w : Word} (hw : lastAt b w ∈ P.code b w) :
    lastAt b w ∈ P.code b v ↔ v <+: w := by
  refine ⟨?_, fun hv => P.code_sub b hv hw⟩
  induction v generalizing b w with
  | nil => exact fun _ => List.nil_prefix
  | cons c v ih =>
    intro h
    cases w with
    | nil => exact (P.drop b c h.1).elim
    | cons e w =>
      have eq : c = e := P.apart h.1 hw.1
      subst e
      exact (List.prefix_cons_inj c).mpr (ih c hw.2 h.2)

/-- Start at depth n. Consecutive repetitions are erased. -/
def hist (n : ℕ) : Node → Word
  | [] => []
  | i :: s => if s.length < n then []
      else if P.a (i :: s) = P.a s then hist n s else hist n s ++ [P.a (i :: s)]

theorem hist_root (r : Node) : P.hist r.length r = [] := by
  cases r with
  | nil => rfl
  | cons i r => rw [hist, if_pos (show r.length < (i :: r).length from Nat.lt_succ_self _)]

theorem hist_step {n : ℕ} {s : Node} (hs : n ≤ s.length) (i : ℕ) :
    P.hist n (i :: s) = if P.a (i :: s) = P.a s then P.hist n s
      else P.hist n s ++ [P.a (i :: s)] := by
  rw [hist, if_neg (not_lt_of_ge hs)]

/-- Suppress changes along exceptional edges of stationary stems. -/
def legal (r t : Node) : Prop :=
  t = r ∨ ∀ i s, t = i :: s → P.a t ≠ P.a s → Active U P.a s

def good (r : Node) (X : Set Node) : Set Node :=
  {s ∈ X | s ∈ P.code (P.a r) (P.hist r.length s) ∧ P.legal r s}

def tree (r : Node) (X : Set Node) : Set Node := {s | Grow r (P.good r X) s}

variable {r s : Node} {X : Set Node}

theorem root_mem (r : Node) (X : Set Node) : r ∈ P.tree r X := Grow.root

theorem good_at (hr : r ∈ X) (hs : s ∈ P.tree r X) : s ∈ P.good r X := by
  apply Grow.mem hs
  exact ⟨hr, by rw [P.hist_root, code]; exact mem_univ _, Or.inl rfl⟩

theorem tree_sub (hr : r ∈ X) : P.tree r X ⊆ X := fun _ ht => (P.good_at hr ht).1

theorem state_hist (hs : s ∈ P.tree r X) : lastAt (P.a r) (P.hist r.length s) = P.a s := by
  change Grow _ _ _ at hs
  induction hs with
  | root => rw [P.hist_root, lastAt]
  | @step s i hg _ ih =>
    rw [P.hist_step hg.length i]
    split
    · exact ih.trans (by symm; assumption)
    · exact lastAt_step _ _ _

theorem tree_decode (hr : r ∈ X) (hs : s ∈ P.tree r X) (v : Word) :
    s ∈ P.code (P.a r) v ↔ v <+: P.hist r.length s := by
  have hw := (P.good_at hr hs).2.1
  have hk := P.rep.same (s := s) (P.code_mem (P.a r) (P.hist r.length s))
  have he := P.state_hist hs
  rw [← P.rep.same (s := s) (P.code_mem (P.a r) v), ← he]
  exact P.decode _ (by rw [he]; exact hk.mpr hw)

theorem transition_large (s : Node) :
    {i : ℕ | P.a (i :: s) = P.a s ∨ Active U P.a s ∧ P.a (i :: s) ∈ P.d (P.a s) (P.a (i :: s))} ∈ U s := by
  by_cases k : Active U P.a s
  · have hw := (P.marks (mem_range_self s)).large
    rw [← P.active k] at hw
    exact large_mono (Ultrafilter.mem_map.mp hw) fun _ he => Or.inr ⟨k, he⟩
  · exact large_mono (stationary P.sub P.rep k) fun _ he => Or.inl he

theorem tree_open (hx : X ∈ C) (hr : r ∈ X) : Opened U (P.tree r X) := by
  intro s hs
  obtain ⟨hxs, hcs, _⟩ := P.good_at hr hs
  have h₁ := (P.sub.cl hx).1 s hxs
  have h₂ := (P.sub.cl (P.code_mem (P.a r) (P.hist r.length s))).1 s hcs
  refine large_mono (large_inter (large_inter h₁ h₂) (P.transition_large s)) ?_
  rintro i ⟨⟨hi, hc⟩, ht⟩
  have hl : P.legal r (i :: s) := by
    right
    intro j t e k
    obtain ⟨rfl, rfl⟩ := List.cons.inj e
    exact (ht.resolve_left k).1
  refine Grow.step hs ⟨hi, ?_, hl⟩
  rw [P.hist_step (Grow.length hs) i]
  split
  · exact hc
  · rename_i k
    rw [P.code_step, P.state_hist hs]
    exact ⟨hc, (P.rep.same (P.members _ _)).mp (ht.resolve_left k).2⟩

end Presentation

end Stems

#print axioms Stems.lastAt_append
#print axioms Stems.lastAt_step
#print axioms Stems.one_step
#print axioms Stems.Grow.mem
#print axioms Stems.Grow.length
#print axioms Stems.Presentation.code_mem
#print axioms Stems.Presentation.code_append
#print axioms Stems.Presentation.code_step
#print axioms Stems.Presentation.code_sub
#print axioms Stems.Presentation.decode
#print axioms Stems.Presentation.hist_root
#print axioms Stems.Presentation.hist_step
#print axioms Stems.Presentation.root_mem
#print axioms Stems.Presentation.good_at
#print axioms Stems.Presentation.tree_sub
#print axioms Stems.Presentation.state_hist
#print axioms Stems.Presentation.tree_decode
#print axioms Stems.Presentation.transition_large
#print axioms Stems.Presentation.tree_open
