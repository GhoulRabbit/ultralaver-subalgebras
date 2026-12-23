import TowerTests

/-!
# Boolean values of relative readability and minimality

A single reader need not work on a join. The Boolean value of
readability takes a join over all ground readers. We keep this
distinction even for joins of just two pieces.
-/

namespace Stems
open Set

variable {U : System} {A B : Region U} {x y : RealCode U}

def readingPieces (x y : RealCode U) : Set (Region U) :=
  {A | A ∈ RO U ∧ CanRead x y A}

def readRegion (x y : RealCode U) := reg (⋃₀ readingPieces x y)

theorem read_regular (x y : RealCode U) : readRegion x y ∈ RO U :=
  reg_regular _

theorem CanRead.restrict (h : CanRead x y A) (i : B ⊆ A) : CanRead x y B := by
  obtain ⟨Q, q⟩ := h
  refine ⟨Q, fun s => ?_⟩
  have k := congrArg (fun R => B ∩ R) (q s)
  simpa only [← inter_assoc, inter_eq_left.mpr i] using k

theorem CanRead.le_event (h : CanRead x y A) (ha : A ∈ RO U) :
    A ⊆ readRegion x y :=
  (ro_join (show readingPieces x y ⊆ RO U from fun _ i => i.1)).2.1 A ⟨ha, h⟩

theorem local_reader (ha : A ∈ RO U) (n : A.Nonempty) (k : A ⊆ readRegion x y) :
    ∃ B ∈ RO U, B.Nonempty ∧ B ⊆ A ∧ CanRead x y B := by
  obtain ⟨R, hr, m⟩ := piece_overlap (S := readingPieces x y) k ha n
  exact ⟨_, ro_meet ha hr.1, m, inter_subset_left, hr.2.restrict inter_subset_right⟩

theorem read_event_iff (ha : A ∈ RO U) :
    A ⊆ readRegion x y ↔ ∀ B ∈ RO U, B.Nonempty → B ⊆ A →
      ∃ R ∈ RO U, R.Nonempty ∧ R ⊆ B ∧ CanRead x y R := by
  constructor
  · exact fun h _ hb n i => local_reader hb n (i.trans h)
  intro h p hp
  refine (ro_double_neg (read_regular x y)).le ?_
  intro q j neg
  obtain ⟨R, hr, ⟨t, ht⟩, r, u⟩ :=
    h _ (ro_meet ha (ro_neg (read_regular x y)).1)
      ⟨q, regular_lower ha j hp, neg⟩ inter_subset_left
  exact (r ht).2 _ le_rfl (u.le_event hr ht)

theorem unread_event_iff (ha : A ∈ RO U) :
    A ⊆ negative (readRegion x y) ↔ NoDecoder x y A := by
  refine ⟨?_, ?_⟩
  · rintro h B hb ⟨p, hp⟩ i k
    exact h (i hp) _ le_rfl (k.le_event hb hp)
  intro h p hp q j i
  obtain ⟨R, hr, nr, l, r⟩ := local_reader (ro_meet ha (read_regular x y))
    ⟨q, regular_lower ha j hp, i⟩ inter_subset_right
  exact h R hr nr (l.trans inter_subset_left) r

def belowRegion (y x : RealCode U) : Region U :=
  (newRegion y ∩ readRegion y x) ∩ negative (readRegion x y)

theorem below_regular (y x : RealCode U) (hu : ∀ s, Free (U s)) :
    belowRegion y x ∈ RO U :=
  ro_meet (ro_meet (new_regular hu y) (read_regular y x)) (ro_neg (read_regular x y)).1

def dropRegion (x : RealCode U) := reg (⋃₀ range (fun y => belowRegion y x))

def minRegion (x : RealCode U) := newRegion x ∩ negative (dropRegion x)

theorem min_regular (hu : ∀ s, Free (U s)) (x : RealCode U) :
    minRegion x ∈ RO U :=
  ro_meet (new_regular hu x) (ro_neg (reg_regular _)).1

theorem below_le_drop (hu : ∀ s, Free (U s)) (x y : RealCode U) :
    belowRegion y x ⊆ dropRegion x := by
  have i : range (fun y => belowRegion y x) ⊆ RO U := by
    rintro _ ⟨z, rfl⟩
    exact below_regular _ _ hu
  exact (ro_join i).2.1 _ (mem_range_self y)

theorem minimal_event_iff (hu : ∀ s, Free (U s)) (ha : A ∈ RO U) :
    ForcesMinimal x A ↔ A ⊆ minRegion x := by
  constructor
  · rintro ⟨k, h⟩ p hp
    refine ⟨(new_iff hu ha).mp k hp, ?_⟩
    intro q j m
    obtain ⟨s, ⟨_, ⟨y, rfl⟩, l⟩, i⟩ := m q le_rfl
    have a := ro_meet ha (below_regular y x hu)
    obtain ⟨B, hb, n, b, u⟩ := local_reader (x := y) (y := x) a
      ⟨s, regular_lower ha (i.trans j) hp, l⟩ (fun _ r => r.2.1.2)
    obtain ⟨R, hr, ⟨t, ht⟩, v, r⟩ := h y B hb n (b.trans inter_subset_left)
      ((new_iff hu hb).mpr (fun _ w => (b w).2.1.1)) u
    exact (b (v ht)).2.2 _ le_rfl (r.le_event hr ht)
  intro h
  refine ⟨(new_iff hu ha).mpr (h.trans inter_subset_left), ?_⟩
  intro y B hb n i f k
  by_contra hn
  have no : NoDecoder x y B := fun R hr m j r => hn ⟨R, hr, m, j, r⟩
  obtain ⟨p, hp⟩ := n
  exact (h (i hp)).2 p le_rfl (below_le_drop hu x y
    ⟨⟨(new_iff hu hb).mp f hp, k.le_event hb hp⟩, (unread_event_iff hb).mpr no hp⟩)

end Stems

#print axioms Stems.read_regular
#print axioms Stems.CanRead.restrict
#print axioms Stems.CanRead.le_event
#print axioms Stems.local_reader
#print axioms Stems.read_event_iff
#print axioms Stems.unread_event_iff
#print axioms Stems.below_regular
#print axioms Stems.min_regular
#print axioms Stems.below_le_drop
#print axioms Stems.minimal_event_iff
