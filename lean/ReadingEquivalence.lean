import ReadValues

/-!
# Exactness of the countable-test semantics

Every disagreement in Boolean values persists on some directed
family meeting any preassigned countable collection of dense tests.
-/

namespace Stems
open Set

variable {U : System} {x y : RealCode U} {A B C : Region U} {T : Set (Region U)}

theorem tests_reflect (ha : A ∈ RO U) (hb : B ∈ RO U) (hc : C ∈ RO U)
    (h : GoodTests T) (k : ∀ G, CompatibleBase G → Hits G A → Passes G T →
      Hits G B → Hits G C) : A ∩ B ⊆ A ∩ C := by
  intro p hp
  refine ⟨hp.1, (ro_double_neg hc).le ?_⟩
  intro q i j
  obtain ⟨G, hq, g, t⟩ := witness_tests h q
  have a : Hits G A := ⟨q, hq, regular_lower ha i hp.1⟩
  have b : Hits G B := ⟨q, hq, regular_lower hb i hp.2⟩
  exact Hits.no_neg g (regular_lower hc) (k G g a t b) ⟨q, hq, j⟩

def computes (Q : Node → Query) (z w : Set Node) : Prop := ∀ s, s ∈ z ↔ (Q s).holds w

theorem reading_iff_tests (ha : A ∈ RO U) :
    CanRead x y A ↔ ∃ Q : Node → Query, ∃ S, GoodTests S ∧
      ∀ G, CompatibleBase G → Hits G A → Passes G S → computes Q (bits x G) (bits y G) := by
  refine ⟨reading_truth ha, ?_⟩
  rintro ⟨Q, S, hs, k⟩
  refine ⟨Q, ?_⟩
  intro s
  obtain ⟨R, hr, l⟩ := (Q s).truth y
  have hx := (x s).property
  have hy := event_regular y (show (Q s).event y ∈ generated y from ⟨Q s, rfl⟩)
  have e (G) (g : CompatibleBase G) (h : Hits G A) (i : Passes G (S ∪ R)) :
      Hits G (x s).val ↔ Hits G ((Q s).event y) :=
    (k G g h (i.sub subset_union_left) s).trans (l G g (i.sub subset_union_right))
  exact Set.Subset.antisymm
    (tests_reflect ha hx hy (hs.union hr) fun G g h i => (e G g h i).mp)
    (tests_reflect ha hy hx (hs.union hr) fun G g h i => (e G g h i).mpr)

theorem fixed_value {z : Set Node} (hx : FixedReal x B z)
    {G : Region U} (g : CompatibleBase G) (j : Hits G B) : bits x G = z := by
  ext s
  refine ⟨?_, fun i => j.mono ((hx s).1 i)⟩
  intro k
  by_contra h
  exact Hits.no_neg g (regular_lower (x s).property) k (j.mono ((hx s).2 h))

theorem new_iff_tests (hu : ∀ s, Free (U s)) (ha : A ∈ RO U) :
    ForcesNew x A ↔ ∀ z : Set Node, ∃ S, GoodTests S ∧
      ∀ G, CompatibleBase G → Hits G A → Passes G S → bits x G ≠ z := by
  constructor
  · intro h z
    obtain ⟨R, r, k⟩ := ground_test hu x z
    refine ⟨{R}, ⟨countable_singleton _, ?_⟩, ?_⟩
    · intro X i
      rwa [mem_singleton_iff.mp i]
    · intro G g i j
      exact k G g (i.mono ((new_iff hu ha).mp h)) (j _ (mem_singleton R))
  · intro h Y _ n i z k
    obtain ⟨S, hs, l⟩ := h z
    obtain ⟨p, hp⟩ := n
    obtain ⟨G, w, g, t⟩ := witness_tests hs p
    exact l G g ⟨p, w, i hp⟩ t (fixed_value k g ⟨p, w, hp⟩)

end Stems

#print axioms Stems.tests_reflect
#print axioms Stems.reading_iff_tests
#print axioms Stems.fixed_value
#print axioms Stems.new_iff_tests
