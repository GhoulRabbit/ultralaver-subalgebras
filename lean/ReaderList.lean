import OptimalDrop

/-!
# A countable list of forward readers for the entire Boolean value

The list works on its join. No choice of a single reader on that
join is made. Any prescribed countable collection of competing
readers may simultaneously be tested on its complement.
-/

namespace Stems
open Set

variable {U : System} {x y : RealCode U}

theorem reader_list (hu : ∀ s, Free (U s)) (x y : RealCode U) :
    ∃ Q : ℕ → Node → Query, ∃ T, GoodTests T ∧
    ∀ G, CompatibleBase G → Hits G (readRegion x y) → Passes G T →
      ∃ n, computes (Q n) (bits x G) (bits y G) := by
  have ne : (readingPieces x y).Nonempty :=
    ⟨∅, ro_empty U, Query.bit, fun _ => by rw [empty_inter, empty_inter]⟩
  have d : readingPieces x y ⊆ RO U := fun _ z => z.1
  obtain ⟨f, hf, e⟩ := countable_subjoin hu d ne
  choose Q T h k using fun n => (reading_iff_tests (hf n).1).mp (hf n).2
  refine ⟨Q, _, (decision_tests (⋃ n, f n)).union (test_family h), ?_⟩
  intro G g r t
  have l : Lower (⋃ n, f n) := by
    rw [← sUnion_range]
    apply union_lower
    rintro _ ⟨n, rfl⟩
    exact (hf n).1
  change Hits G (reg (⋃₀ readingPieces x y)) at r
  rw [e] at r
  obtain ⟨n, m⟩ := (hits_union G f).mp
    ((hits_reg g l (t _ (Or.inl (mem_singleton _)))).mp r)
  exact ⟨n, k n G g m (t.sub ((subset_iUnion T n).trans subset_union_right))⟩

theorem reader_tests (hu : ∀ s, Free (U s)) (x y : RealCode U) :
    ∃ Q : ℕ → Node → Query, ∀ P : Set (Node → Query), P.Countable →
    ∃ T, GoodTests T ∧ ∀ G, CompatibleBase G → Passes G T →
      (Hits G (readRegion x y) ↔ ∃ n, computes (Q n) (bits x G) (bits y G)) ∧
      (∀ R ∈ P, computes R (bits x G) (bits y G) → Hits G (readRegion x y)) := by
  obtain ⟨Q, T, h, k⟩ := reader_list hu x y
  refine ⟨Q, ?_⟩
  intro P hp
  let S := P ∪ range Q
  letI : Countable S := (hp.union (countable_range Q)).to_subtype
  have r := read_regular x y
  have m := (ro_neg r).1
  have v := (no_decoder_iff (x := x) (y := y) hu m).mp
    ((unread_event_iff m).mp (Subset.refl _))
  choose B hb b using fun R : S => v R.val
  refine ⟨_, h.union ((decision_tests (readRegion x y)).union (test_family hb)), ?_⟩
  intro G g t
  have j := t.sub subset_union_right
  have a (R : Node → Query) (w : R ∈ S) (c : computes R (bits x G) (bits y G)) :
      Hits G (readRegion x y) := by
    by_contra z
    let z' : S := ⟨R, w⟩
    exact b z' G g ((hits_neg g (regular_lower r)
      (j _ (Or.inl (mem_singleton _)))).mpr z)
      (j.sub ((subset_iUnion B z').trans subset_union_right)) c
  refine ⟨⟨fun l => k G g l (t.sub subset_union_left), ?_⟩, fun R hR => a R (Or.inl hR)⟩
  rintro ⟨n, w⟩
  exact a _ (Or.inr (mem_range_self n)) w

def minimumValue (U : System) := reg (⋃₀ range (@minRegion U))

theorem min_le_value (hu : ∀ s, Free (U s)) (x : RealCode U) :
    minRegion x ⊆ minimumValue U := by
  have i : range (@minRegion U) ⊆ RO U := by
    rintro _ ⟨z, rfl⟩
    exact min_regular hu z
  exact (ro_join i).2.1 _ (mem_range_self x)

theorem minimum_value_threshold {L : Levels} (hu : ∀ n, Free (L n))
    (hp : ∀ n, PPoint (L n)) :
    (ManyClasses L ↔ minimumValue (level L) = univ) ∧
    (¬ManyClasses L ↔ minimumValue (level L) = ∅) := by
  have e : ∀ s, Free (level L s) := fun s => hu s.length
  have a (h : ManyClasses L) : minimumValue (level L) = univ := by
    obtain ⟨z, hz⟩ := (minimal_real_threshold hu hp).2.1.mp h
    exact Set.Subset.antisymm (subset_univ _) (((minimal_event_iff e (ro_full _)).mp hz).trans
      (min_le_value e z))
  have b (h : ¬ManyClasses L) : minimumValue (level L) = ∅ := by
    apply not_nonempty_iff_eq_empty.mp
    rintro ⟨p, w⟩
    obtain ⟨q, ⟨_, ⟨z, rfl⟩, i⟩, _⟩ := w p le_rfl
    exact h ((minimal_real_threshold hu hp).2.2.mpr ⟨z, _, min_regular e z, ⟨q, i⟩,
      (minimal_event_iff e (min_regular e z)).mpr (Subset.refl _)⟩)
  have ne : (univ : Region (level L)) ≠ ∅ := (ro_top_ne _).ne_empty
  exact ⟨⟨a, fun h => Classical.byContradiction fun w => ne (h.symm.trans (b w))⟩,
    ⟨b, fun h w => ne ((a w).symm.trans h)⟩⟩

end Stems

#print axioms Stems.reader_list
#print axioms Stems.reader_tests
#print axioms Stems.min_le_value
#print axioms Stems.minimum_value_threshold
