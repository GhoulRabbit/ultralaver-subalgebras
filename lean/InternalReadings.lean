import DegreeEvents

/-!
# Readability computed inside a complete subalgebra

If the two names belong to D, their relative readability is decided
in D. In particular the nonexistence of a reverse reading does not
depend on allowing arbitrary ambient conditions as witnesses.
-/

namespace Stems
open Set

variable {U : System} {x y z : RealCode U} {A B : Region U} {D : Set (Region U)}

def applyReader (Q : Node → Query) (x : RealCode U) : RealCode U :=
  fun s => ⟨(Q s).event x, event_regular x ⟨Q s, rfl⟩⟩

theorem apply_carried (Q : Node → Query) (x : RealCode U) :
    Carried (applyReader Q x) (generated x) := fun s => ⟨Q s, rfl⟩

theorem CanRead.compose (hu : ∀ s, Free (U s)) (ha : A ∈ RO U)
    (h : CanRead x y A) (k : CanRead y z A) : CanRead x z A :=
  (canRead_iff hu ha).mpr (((canRead_iff hu ha).mp h).trans ((canRead_iff hu ha).mp k))

theorem CanRead.extend (d : RegularSub U D) (ha : A ∈ RO U)
    (i : Carried x D) (j : Carried y D) (h : CanRead x y A) :
    CanRead x y (coverOf D A) := by
  obtain ⟨Q, q⟩ := h
  refine ⟨Q, fun s => ?_⟩
  have l : (Q s).event y ∈ D := carried_le d j ⟨Q s, rfl⟩
  exact Set.Subset.antisymm (cover_compare d ha (i s) l (q s).le)
    (cover_compare d ha l (i s) (q s).ge)

theorem read_mem (d : RegularSub U D) (i : Carried x D) (j : Carried y D) :
    readRegion x y ∈ D := by
  let S := readingPieces x y ∩ D
  have k : S ⊆ D := inter_subset_right
  have v : readRegion x y = reg (⋃₀ S) := by
    refine Set.Subset.antisymm ?_ (reg_mono (sUnion_mono (show S ⊆ _ from inter_subset_left)))
    apply (ro_join (show readingPieces x y ⊆ RO U from fun _ r => r.1)).2.2 _ (reg_regular _)
    intro B hb
    have u := cover_mem d B
    exact (subset_cover hb.1 D).trans ((ro_join (k.trans d.regular)).2.1 _
      ⟨⟨d.regular u, hb.2.extend d hb.1 i j⟩, u⟩)
  rw [v]
  exact d.join k

theorem below_mem (hu : ∀ s, Free (U s)) (d : RegularSub U D)
    (i : Carried x D) (j : Carried y D) : belowRegion y x ∈ D :=
  d.meet (d.meet (carried_le d j (diffuse_member (generated_sub hu y))) (read_mem d j i))
    (d.neg (read_mem d i j))

theorem read_new (hu : ∀ s, Free (U s)) (x y : RealCode U) :
    newRegion y ∩ readRegion y x ⊆ newRegion x := by
  have d := generated_sub hu x
  have f := generated_sub hu y
  intro p hp
  apply (ro_double_neg (new_regular hu x)).le
  intro q j k
  obtain ⟨B, hb, ⟨t, ht⟩, b, u⟩ := local_reader
    (ro_meet (ro_meet (new_regular hu y) (read_regular y x)) (ro_neg (new_regular hu x)).1)
    ⟨q, regular_lower (ro_meet (new_regular hu y) (read_regular y x)) j hp, k⟩
    (inter_subset_left.trans inter_subset_right)
  exact (b ht).2 t le_rfl (Recovery.diffuse_le f d hb
    ((canRead_iff hu hb).mp u) ⟨ht, (b ht).1.1⟩)

theorem drop_le_new (hu : ∀ s, Free (U s)) (x : RealCode U) :
    dropRegion x ⊆ newRegion x := by
  have i : range (fun y => belowRegion y x) ⊆ RO U := by
    rintro _ ⟨z, rfl⟩
    exact below_regular _ _ hu
  apply (ro_join i).2.2 _ (new_regular hu x)
  rintro _ ⟨z, rfl⟩
  exact inter_subset_left.trans (read_new hu x z)

theorem below_iff_strict (ha : A ∈ RO U) (h : CanRead y x A) :
    A ⊆ belowRegion y x ↔ StrictAt x y A := by
  constructor
  · intro s
    exact ⟨s.trans (inter_subset_left.trans inter_subset_left), h,
      (unread_event_iff ha).mp (s.trans inter_subset_right)⟩
  · rintro ⟨i, _, j⟩
    exact subset_inter (subset_inter i (h.le_event ha)) ((unread_event_iff ha).mpr j)

theorem replace_by_reader (hu : ∀ s, Free (U s)) (ha : A ∈ RO U) (h : StrictAt x y A) :
    ∃ z : RealCode U, Carried z (generated x) ∧ StrictAt x z A := by
  obtain ⟨i, ⟨Q, k⟩, a⟩ := h
  refine ⟨applyReader Q x, apply_carried Q x, new_of_equal hu ha k i, ⟨Q, fun _ => rfl⟩, ?_⟩
  have rev : CanRead (applyReader Q x) y A := ⟨Query.bit, fun s => (k s).symm⟩
  exact fun B hb n j r => a B hb n j (r.compose hu hb (rev.restrict j))

end Stems

#print axioms Stems.apply_carried
#print axioms Stems.CanRead.compose
#print axioms Stems.CanRead.extend
#print axioms Stems.read_mem
#print axioms Stems.below_mem
#print axioms Stems.read_new
#print axioms Stems.drop_le_new
#print axioms Stems.below_iff_strict
#print axioms Stems.replace_by_reader
