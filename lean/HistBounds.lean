import Patches

/-!
# Bounds along a growing chain of histories

A history controls the nth coordinate if a single integer bounds that
coordinate at every stem whose history extends it. For a sufficiently
long history, it suffices for each first arrival to decide the coordinate.
There are only finitely many arrivals and all later stems keep each bound.
-/

namespace Stems.Patch

open Set

variable {U : System} {C : Family} {B : Cuts U} {P : Presentation U C}
variable (T : Patch P B) {Y : Set Node} {v : Word}

def Controls (n : ℕ) (v : Word) :=
  ∃ k, ∀ s ∈ T.area, v <+: T.read s → s ∈ B.b n k

theorem bad_arrival (n : ℕ) (hv : v ≠ []) (hl : n ≤ v.length) (h : ¬T.Controls n v) :
    ∃ s ∈ T.seen v, s ∉ B.decided n := by
  by_contra k
  have i : T.seen v ⊆ B.decided n := by
    intro s hs
    by_contra j
    exact k ⟨s, hs, j⟩
  obtain ⟨m, hm⟩ := B.finite_bound n (T.seen_finite v) i
  apply h
  refine ⟨m, ?_⟩
  intro t ht he
  obtain ⟨s, hs, j⟩ := T.first_seen ht hv he
  exact T.inherits hs.1 ht j (hl.trans (T.seen_length hs)) (hm hs)

theorem ladder (hy : Opened U Y) (i : Y ⊆ T.area) (hne : Y.Nonempty) :
    ∃ v : ℕ → Word, (∀ m, v m ∈ T.read '' Y) ∧ (∀ m, m < (v m).length) ∧
      ∀ j m : ℕ, j ≤ m → v j <+: v m := by
  classical
  have h := P.open_image hy (i.trans T.sub)
  let D : Set Word := T.read '' Y
  have k (w : D) : ∃ c, w.val ++ [c] ∈ D := large_exists (h w.val w.property)
  choose c hc using k
  let step (w : D) : D := ⟨w.val ++ [c w], hc w⟩
  obtain ⟨s, hs⟩ := hne
  let a : D := ⟨T.read s, mem_image_of_mem _ hs⟩
  let x (n : ℕ) : D := Nat.rec (motive := fun _ => D) a (fun _ w => step w) n
  let v (n) := (x (n+1)).val
  have ev (n) : v (n + 1) = v n ++ [c (x (n+1))] := rfl
  refine ⟨v, fun m => (x (m+1)).property, ?_, ?_⟩
  · intro m
    induction m with
    | zero =>
      change 0 < (a.val ++ [c a]).length
      rw [List.length_append]
      exact Nat.succ_pos _
    | succ m ih =>
      rw [ev, List.length_append]
      exact Nat.succ_lt_succ ih
  · intro j m hl
    induction hl with
    | refl => exact List.prefix_rfl
    | step _ ih =>
      rw [ev]
      exact ih.trans (List.prefix_append _ _)

theorem bad_chain (n : ℕ) (hy : Opened U Y) (i : Y ⊆ T.area) (hne : Y.Nonempty)
    (k : ∀ s ∈ Y, ¬T.Controls n (T.read s)) :
    ∃ x : ℕ → Node, (∀ m, x m ∈ T.area) ∧ (∀ m, x m ∉ B.decided n) ∧
      (∀ m, m < (T.read (x m)).length) ∧
      ∀ j m : ℕ, j ≤ m → T.read (x j) <+: T.read (x m) := by
  obtain ⟨v, hv, hl, he⟩ := T.ladder hy i hne
  have ex (m : ℕ) : ∃ s ∈ T.seen (v (n+m)), s ∉ B.decided n := by
    have l := hl (n+m)
    refine T.bad_arrival n ?_ (by omega) ?_
    · intro e
      rw [e] at l
      exact Nat.not_lt_zero _ l
    · obtain ⟨s, hs, j⟩ := hv (n+m)
      rw [← j]
      exact k s hs
  choose x hx using ex
  have q (m) := (hx m).1.2.1
  refine ⟨x, fun m => (hx m).1.1, fun m => (hx m).2, ?_, ?_⟩
  · intro m
    rw [q]
    exact lt_of_le_of_lt (Nat.le_add_left _ _) (hl _)
  · intro j m h
    rw [q, q]
    exact he _ _ (Nat.add_le_add_left h _)

end Stems.Patch

#print axioms Stems.Patch.bad_arrival
#print axioms Stems.Patch.ladder
#print axioms Stems.Patch.bad_chain
