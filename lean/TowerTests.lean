import DescendingDegrees

/-!
# Simultaneous evaluation of a descending tower

The forward readers are fixed before the countable lists of old reals
and possible reverse readers are specified. Every condition in the
new region extends to a directed family meeting all the tests at once.
-/

namespace Stems
open Set

variable {U : System}

abbrev PairIndex := {p : ℕ × ℕ // p.1 < p.2}

def RealizesTower (v : ℕ → RealCode U) (Q : PairIndex → Node → Query)
    (P : Set (Node → Query)) (Z : Set (Set Node)) (G : Region U) : Prop :=
  (∀ n, bits (v n) G ∉ Z) ∧ Function.Injective (fun n => bits (v n) G) ∧
  ∀ a : PairIndex, computes (Q a) (bits (v a.val.2) G) (bits (v a.val.1) G) ∧
    ∀ R ∈ P, ¬computes R (bits (v a.val.1) G) (bits (v a.val.2) G)

theorem tower_tests (hu : ∀ s, Free (U s)) (v : ℕ → RealCode U)
    (d : ∀ i j : ℕ, i < j → StrictStep (v i) (v j)) :
    ∃ Q : PairIndex → Node → Query,
    ∀ P : Set (Node → Query), P.Countable → ∀ Z : Set (Set Node), Z.Countable →
    ∃ T, GoodTests T ∧ ∀ G, CompatibleBase G → Hits G (newRegion (v 0)) → Passes G T →
      RealizesTower v Q P Z G := by
  have pair (a : PairIndex) := d _ _ a.property
  have eq (n : ℕ) : newRegion (v n) = newRegion (v 0) := by
    cases n with
    | zero => rfl
    | succ n => exact (d _ _ (Nat.zero_lt_succ n)).2.1
  choose Q S hs q using fun a : PairIndex =>
    (reading_iff_tests (ro_full _)).mp ((pair a).read hu)
  refine ⟨Q, ?_⟩
  intro P hp Z hz
  let W := insert Query.bit P
  letI : Countable W := (hp.insert Query.bit).to_subtype
  letI : Countable Z := hz.to_subtype
  have avoid (a : PairIndex) (R : W) :=
    (no_decoder_iff hu (new_regular hu _)).mp (pair a).2.2 R.val
  choose A ha ar using fun i : PairIndex × W => avoid i.1 i.2
  have fresh (n : ℕ) : ForcesNew (v n) (newRegion (v 0)) :=
    (new_iff hu (new_regular hu _)).mpr (eq n).ge
  choose B hb bz using fun i : ℕ × Z =>
    (new_iff_tests hu (new_regular hu _)).mp (fresh i.1) i.2.val
  refine ⟨_, (test_family hs).union ((test_family ha).union (test_family hb)), ?_⟩
  intro G g u t
  have r := t.sub subset_union_right
  have back (a : PairIndex) (R : Node → Query) (hr : R ∈ W) :
      ¬computes R (bits (v a.val.1) G) (bits (v a.val.2) G) := by
    have hits : Hits G (newRegion (v a.val.1)) := by rwa [eq]
    let i : PairIndex × W := (a, ⟨R, hr⟩)
    exact ar i G g hits (r.sub ((subset_iUnion A i).trans subset_union_left))
  have ne (i j : ℕ) (lt : i < j) (h : bits (v i) G = bits (v j) G) : False := by
    apply back ⟨(i, j), lt⟩ Query.bit (mem_insert _ _)
    intro s
    change s ∈ bits (v i) G ↔ s ∈ bits (v j) G
    rw [h]
  refine ⟨?_, ?_, ?_⟩
  · intro n k
    let i : ℕ × Z := (n, ⟨bits (v n) G, k⟩)
    exact bz i G g u (r.sub ((subset_iUnion B i).trans subset_union_right)) rfl
  · intro i j h
    rcases lt_trichotomy i j with h'|h'|h'
    · exact (ne _ _ h' h).elim
    · exact h'
    · exact (ne _ _ h' h.symm).elim
  · intro a
    exact ⟨q a G g (u.mono (subset_univ _))
      (t.sub ((subset_iUnion S a).trans subset_union_left)),
      fun R h => back a R (mem_insert_of_mem _ h)⟩

theorem evaluated_tower (hu : ∀ s, Free (U s)) (hp : ∀ s, PPoint (U s))
    (u : FiniteCover U) (x : RealCode U) :
    ∃ v : ℕ → RealCode U, v 0 = x ∧ (∀ i j : ℕ, i < j → StrictStep (v i) (v j)) ∧
    ∃ Q : PairIndex → Node → Query,
    ∀ P : Set (Node → Query), P.Countable → ∀ Z : Set (Set Node), Z.Countable →
    ∃ T, GoodTests T ∧
      (∀ G, CompatibleBase G → Hits G (newRegion x) → Passes G T →
        RealizesTower v Q P Z G) ∧
      ∀ p ∈ newRegion x, ∃ G, p ∈ G ∧ CompatibleBase G ∧ Passes G T ∧
        RealizesTower v Q P Z G := by
  obtain ⟨v, h, _, d⟩ := descending_names hu hp u x
  obtain ⟨Q, r⟩ := tower_tests hu v d
  rw [h] at r
  refine ⟨v, h, d, Q, ?_⟩
  intro P hP Z hZ
  obtain ⟨T, k, j⟩ := r P hP Z hZ
  refine ⟨T, k, j, ?_⟩
  intro p m
  obtain ⟨G, i, g, t⟩ := witness_tests k p
  exact ⟨G, i, g, t, j G g ⟨p, i, m⟩ t⟩

end Stems

#print axioms Stems.tower_tests
#print axioms Stems.evaluated_tower
