import UniformLoss

/-!
# A sequence of uniformly strict factors of a real name
-/

namespace Stems
open Set

variable {U : System} {x y z : RealCode U}

theorem StrictStep.trans (hu : ∀ s, Free (U s)) (i : StrictStep x y) (j : StrictStep y z) :
    StrictStep x z := by
  have d := generated_sub hu x
  have f := generated_sub hu y
  refine ⟨fun s => carried_le d i.1 (j.1 s), j.2.1.trans i.2.1, ?_⟩
  intro R hr n k h
  have l : Recovery (generated z) (generated y) R :=
    (carried_le f j.1).trans (readable_includes f R)
  exact i.2.2 R hr n k ((canRead_iff hu hr).mpr (((canRead_iff hu hr).mp h).trans l))

theorem descending_names (hu : ∀ s, Free (U s)) (hp : ∀ s, PPoint (U s))
    (u : FiniteCover U) (x : RealCode U) :
    ∃ v : ℕ → RealCode U, v 0 = x ∧ (∀ n, newRegion (v n) = newRegion x) ∧
      ∀ i j : ℕ, i < j → StrictStep (v i) (v j) := by
  choose f h using strict_step hu hp u
  let v : ℕ → RealCode U := Nat.rec x (fun _ y => f y)
  have w (n) : StrictStep (v n) (v (n+1)) := h (v n)
  refine ⟨v, rfl, ?_, ?_⟩
  · intro n
    induction n with
    | zero => rfl
    | succ n ih => exact (w n).2.1.trans ih
  · intro i j r
    induction j with
    | zero => exact (Nat.not_lt_zero _ r).elim
    | succ n ih =>
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ r) with a | a
      · subst i; exact w n
      · exact StrictStep.trans hu (ih a) (w n)

theorem StrictStep.read (hu : ∀ s, Free (U s)) (h : StrictStep x y) :
    CanRead y x univ :=
  (canRead_iff hu (ro_full _)).mpr
    ((carried_le (generated_sub hu x) h.1).trans (readable_includes (generated_sub hu x) _))

theorem StrictStep.evaluate (hu : ∀ s, Free (U s)) (h : StrictStep x y)
    (P : Set (Node → Query)) (hp : P.Countable) (Z : Set (Set Node)) (hz : Z.Countable) :
    ∃ Q : Node → Query, ∃ T, GoodTests T ∧
    ∀ G, CompatibleBase G → Hits G (newRegion x) → Passes G T →
      bits y G ∉ Z ∧ computes Q (bits y G) (bits x G) ∧
        ∀ R ∈ P, ¬computes R (bits x G) (bits y G) := by
  letI : Countable P := hp.to_subtype
  letI : Countable Z := hz.to_subtype
  have r := new_regular hu x
  obtain ⟨Q, C, hc, c⟩ := (reading_iff_tests (ro_full _)).mp (h.read hu)
  have a := (no_decoder_iff hu r).mp h.2.2
  choose A ha l using fun R : P => a R.val
  have j : ForcesNew y (newRegion x) := (new_iff hu r).mpr h.2.1.ge
  have b := (new_iff_tests hu r).mp j
  choose B hb m using fun z : Z => b z.val
  refine ⟨Q, _, hc.union ((test_family ha).union (test_family hb)), ?_⟩
  intro G g i t
  have v := t.sub subset_union_right
  refine ⟨?_, c G g (i.mono (subset_univ _)) (t.sub subset_union_left), ?_⟩
  · intro k
    let z : Z := ⟨bits y G, k⟩
    exact m z G g i (v.sub ((subset_iUnion B z).trans subset_union_right)) rfl
  · intro R k
    let q : P := ⟨R, k⟩
    exact l q G g i (v.sub ((subset_iUnion A q).trans subset_union_left))

end Stems

#print axioms Stems.StrictStep.trans
#print axioms Stems.descending_names
#print axioms Stems.StrictStep.read
#print axioms Stems.StrictStep.evaluate
