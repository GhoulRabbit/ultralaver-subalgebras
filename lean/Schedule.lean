import RigidGenerics

/-!
# Reading a branch on a schedule

A strictly increasing schedule gives a continuous open surjection on
the stem spaces. Only the source level system is required in this
construction. The target labels may depend on the entire output prefix.
-/

namespace Stems

open Set

abbrev Levels := ℕ → Ultrafilter ℕ

def level (L : Levels) : System := fun s => L s.length

def Scheduled (L : Levels) (V : System) : Prop :=
  ∃ c : Node → ℕ, (∀ t i, c t < c (i :: t)) ∧ ∀ t, RK (V t) (L (c t))

structure OpenMap (U V : System) where
  f : Node → Node
  onto : Function.Surjective f
  pull : ∀ {X}, Opened V X → Opened U (f ⁻¹' X)
  push : ∀ {X}, Opened U X → Opened V (f '' X)

variable {U V : System} {L : Levels} {W Z : Ultrafilter ℕ}

theorem map_agree {f g : ℕ → ℕ} {A : Set ℕ} (ha : A ∈ W) (he : ∀ i ∈ A, f i = g i) :
    W.map f = W.map g := by
  apply Ultrafilter.ext
  intro B
  rw [Ultrafilter.mem_map, Ultrafilter.mem_map]
  constructor
  · intro h
    refine large_mono (large_inter ha h) ?_
    rintro i ⟨hi, hj⟩
    rw [mem_preimage, ← he i hi]
    exact hj
  · intro h
    refine large_mono (large_inter ha h) ?_
    rintro i ⟨hi, hj⟩
    rw [mem_preimage, he i hi]
    exact hj

theorem RK.surjection (h : RK Z W) : ∃ f : ℕ → ℕ, W.map f = Z ∧ Function.Surjective f := by
  classical
  obtain ⟨f, rfl⟩ := h
  let A : Set ℕ := {i | i % 2 = 0}
  have ex : ∃ B ∈ W, ∀ n : ℕ, ∃ i : ℕ, i ∉ B ∧ i / 2 = n := by
    by_cases k : A ∈ W
    · refine ⟨A, k, fun n => ⟨2*n + 1, ?_, ?_⟩⟩
      · change (2*n + 1) % 2 ≠ 0
        omega
      · omega
    · refine ⟨Aᶜ, large_compl k, fun n => ⟨2*n, ?_, ?_⟩⟩
      · intro hn
        exact hn (show 2*n % 2 = 0 by omega)
      · omega
  obtain ⟨B, hb, hi⟩ := ex
  let g i := if i ∈ B then f i else i / 2
  refine ⟨g, map_agree hb (fun i k => if_pos k), ?_⟩
  intro n
  obtain ⟨i, hn, k⟩ := hi n
  exact ⟨i, by rw [show g i = i / 2 from if_neg hn, k]⟩

structure Reader (L : Levels) (V : System) where
  c : Node → ℕ
  inc : ∀ t i, c t < c (i :: t)
  f : Node → ℕ → ℕ
  law : ∀ t, (L (c t)).map (f t) = V t
  onto : ∀ t, Function.Surjective (f t)

theorem Scheduled.reader (h : Scheduled L V) : Nonempty (Reader L V) := by
  classical
  obtain ⟨c, hc, k⟩ := h
  choose f hf using fun t => (k t).surjection
  exact ⟨⟨c, hc, f, fun t => (hf t).1, fun t => (hf t).2⟩⟩

namespace Reader

variable (R : Reader L V)

def read : Node → Node
  | [] => []
  | i :: s => if s.length = R.c (read s) then R.f (read s) i :: read s else read s

theorem before (s) : s.length ≤ R.c (R.read s) := by
  induction s with
  | nil => exact Nat.zero_le _
  | cons i s ih =>
    rw [read, List.length_cons]
    split
    · rename_i e
      rw [e]
      exact R.inc _ _
    · rename_i e
      exact lt_of_le_of_ne ih e

theorem move {s} (he : s.length = R.c (R.read s)) (i) :
    R.read (i :: s) = R.f (R.read s) i :: R.read s := by rw [read, if_pos he]

theorem wait_at {X : Set Node} (ho : Opened (level L) X) {s : Node} (hs : s ∈ X) :
    ∃ t ∈ X, R.read t = R.read s ∧ t.length = R.c (R.read s) := by
  have step (n : ℕ) (h₁ : s.length ≤ n) (h₂ : n ≤ R.c (R.read s)) :
      ∃ t ∈ X, R.read t = R.read s ∧ t.length = n := by
    induction n, h₁ using Nat.le_induction with
    | base => exact ⟨s, hs, rfl, rfl⟩
    | succ n _ ih =>
      obtain ⟨t, ht, e, k⟩ := ih (Nat.le_of_succ_le h₂)
      obtain ⟨i, hi⟩ := large_exists (ho t ht)
      refine ⟨i :: t, hi, ?_, by rw [List.length_cons, k]⟩
      rw [read, e, k, if_neg (Nat.ne_of_lt h₂)]
  exact step _ (R.before s) le_rfl

theorem onto_read : Function.Surjective R.read := by
  intro v
  induction v with
  | nil => exact ⟨[], rfl⟩
  | cons j t ih =>
    obtain ⟨s, rfl⟩ := ih
    obtain ⟨q, _, e, k⟩ := R.wait_at ((algebra_complete (level L)).cl
      (algebra_complete (level L)).top).1 (mem_univ s)
    obtain ⟨i, hi⟩ := R.onto (R.read s) j
    exact ⟨i :: q, by rw [read, e, if_pos k, hi]⟩

theorem pull_open {X} (ho : Opened V X) : Opened (level L) (R.read ⁻¹' X) := by
  intro s hs
  by_cases h : s.length = R.c (R.read s)
  · have k := ho (R.read s) hs
    rw [← R.law, ← h] at k
    refine large_mono (Ultrafilter.mem_map.mp k) ?_
    intro i hi
    rw [mem_setOf_eq, mem_preimage, R.move h i]
    exact hi
  · refine large_mono (large_all _) ?_
    intro i _
    rw [mem_setOf_eq, mem_preimage, read, if_neg h]
    exact hs

theorem push_open {X} (ho : Opened (level L) X) : Opened V (R.read '' X) := by
  rintro _ ⟨s, hs, rfl⟩
  obtain ⟨q, hq, e, k⟩ := R.wait_at ho hs
  rw [← R.law, ← k]
  refine Ultrafilter.mem_map.mpr (large_mono (ho q hq) ?_)
  intro i hi
  exact ⟨i :: q, hi, by rw [read, e, if_pos k]⟩

include R in
theorem as_map : Nonempty (OpenMap (level L) V) :=
  ⟨⟨R.read, R.onto_read, fun h => R.pull_open h, fun h => R.push_open h⟩⟩

end Reader

end Stems

#print axioms Stems.map_agree
#print axioms Stems.RK.surjection
#print axioms Stems.Scheduled.reader
#print axioms Stems.Reader.before
#print axioms Stems.Reader.move
#print axioms Stems.Reader.wait_at
#print axioms Stems.Reader.onto_read
#print axioms Stems.Reader.pull_open
#print axioms Stems.Reader.push_open
#print axioms Stems.Reader.as_map
