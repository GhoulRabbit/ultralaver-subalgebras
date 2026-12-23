import ReadingEquivalence

/-!
# Excluding all local inverse readings

For each proposed inverse a single disagreement test, followed by
the tests for evaluating its bits, suffices on the whole region.
-/

namespace Stems
open Set

variable {U : System} {x y : RealCode U} {A B C : Region U}

def disagreement (B C : Region U) : Region U := (B ∩ negative C) ∪ (C ∩ negative B)

theorem agree_of_avoid (ha : A ∈ RO U) (hb : B ∈ RO U) (hc : C ∈ RO U)
    (h : ∀ p ∈ A, p ∉ disagreement B C) : A ∩ B = A ∩ C := by
  refine Set.Subset.antisymm ?_ ?_
  · intro p hp
    exact ⟨hp.1, (ro_double_neg hc).le fun q i k => h q (regular_lower ha i hp.1)
      (Or.inl ⟨regular_lower hb i hp.2, k⟩)⟩
  · intro p hp
    exact ⟨hp.1, (ro_double_neg hb).le fun q i k => h q (regular_lower ha i hp.1)
      (Or.inr ⟨regular_lower hc i hp.2, k⟩)⟩

def mismatch (x y : RealCode U) (Q : Node → Query) : Region U :=
  {p | ∃ s, p ∈ disagreement (x s).val ((Q s).event y)}

def NoDecoder (x y : RealCode U) (A : Region U) : Prop :=
  ∀ B ∈ RO U, B.Nonempty → B ⊆ A → ¬ CanRead x y B

theorem mismatch_dense (hu : ∀ s, Free (U s)) (ha : A ∈ RO U)
    (h : NoDecoder x y A) (Q : Node → Query) :
    DenseBelow (negative A ∪ mismatch x y Q) := by
  intro p
  by_cases k : p ∈ negative A
  · exact ⟨p, Or.inl k, le_rfl⟩
  have i : ∃ q ∈ A, q ≤ p := by
    by_contra hn
    exact k fun q j hq => hn ⟨q, hq, j⟩
  obtain ⟨q, hq, j⟩ := i
  by_contra hn
  let B := liftSet U (trace q)
  have hb : B ∈ RO U := lift_regular hu (trace_cl hu q)
  refine h B hb ⟨q, Subset.refl _⟩ (fun _ ht => regular_lower ha (trace_reflect ht) hq)
    ⟨Q, ?_⟩
  intro s
  apply agree_of_avoid hb (x s).property
    (event_regular y (show (Q s).event y ∈ generated y from ⟨Q s, rfl⟩))
  exact fun t ht l => hn ⟨t, Or.inr ⟨s, l⟩, (trace_reflect ht).trans j⟩

theorem no_decoder_iff (hu : ∀ s, Free (U s)) (ha : A ∈ RO U) :
    NoDecoder x y A ↔ ∀ Q : Node → Query, ∃ T, GoodTests T ∧
      ∀ G, CompatibleBase G → Hits G A → Passes G T → ¬ computes Q (bits x G) (bits y G) := by
  constructor
  · intro h Q
    choose T ht k using fun s => (Q s).truth y
    let Z := negative A ∪ mismatch x y Q
    have z : GoodTests {Z} :=
      ⟨countable_singleton _, fun _ i =>
        (mem_singleton_iff.mp i).symm ▸ mismatch_dense hu ha h Q⟩
    refine ⟨_, z.union (test_family ht), ?_⟩
    intro G g l t w
    obtain ⟨p, hp, i | ⟨s, j⟩⟩ := t Z (Or.inl (mem_singleton _))
    · exact Hits.no_neg g (regular_lower ha) l ⟨p, hp, i⟩
    have r := (w s).trans (k s G g (t.sub ((subset_iUnion T s).trans subset_union_right)))
    rcases j with ⟨v, u⟩ | ⟨v, u⟩
    · exact Hits.no_neg g ((Q s).lower y) (r.mp ⟨p, hp, v⟩) ⟨p, hp, u⟩
    · exact Hits.no_neg g (regular_lower (x s).property) (r.mpr ⟨p, hp, v⟩) ⟨p, hp, u⟩
  · intro h R hr n i j
    obtain ⟨Q, S, hs, k⟩ := (reading_iff_tests hr).mp j
    obtain ⟨T, ht, l⟩ := h Q
    obtain ⟨p, hp⟩ := n
    obtain ⟨G, hg, g, t⟩ := witness_tests (hs.union ht) p
    exact l G g ⟨p, hg, i hp⟩ (t.sub subset_union_right)
      (k G g ⟨p, hg, hp⟩ (t.sub subset_union_left))

end Stems

#print axioms Stems.agree_of_avoid
#print axioms Stems.mismatch_dense
#print axioms Stems.no_decoder_iff
