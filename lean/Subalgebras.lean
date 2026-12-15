import Simplicity

/-!
# Simplicity as an invariant of the abstract order

All subalgebras use the ambient Boolean complement and ambient arbitrary
joins. A proper atomless complete subalgebra of one side of an order
isomorphism transports to one on the other side.
-/

namespace Stems

open Set

variable {U V : System} {D F : Set (Region U)} {G : Set (Region V)}

def Simple {U : System} (D : Set (Region U)) : Prop :=
  ∀ F : Set (Region U), F ⊆ D → RegularSub U F → Atomless F → F = D

def ContainsSimple (U : System) : Prop :=
  ∃ D : Set (Region U), RegularSub U D ∧ Atomless D ∧ Simple D

theorem ro_regular (U : System) : RegularSub U (RO U) where
  regular := Subset.refl _
  neg h := (ro_neg h).1
  join _ := reg_regular _

theorem lift_full (hu : ∀ s, Free (U s)) : liftSet U '' Algebra U = RO U := by
  refine Set.Subset.antisymm (sub_regular hu (algebra_complete U)).regular ?_
  exact fun _ k => lift_onto hu k

theorem simple_trace_iff (hu : ∀ s, Free (U s)) : SimpleTrace U ↔ Simple (RO U) := by
  constructor
  · intro h F _ hf hs
    have k := h _ (pullback_complete hu hf) (pullback_splits hu hf hs)
    refine Set.Subset.antisymm hf.regular ?_
    intro A ha
    obtain ⟨X, hx, rfl⟩ := lift_onto hu ha
    have j : X ∈ pullback U F := by rw [k]; exact hx
    exact j.2
  · intro h C hc hs
    have k := sub_regular hu hc
    have e := h _ k.regular k (sub_atomless hu hc hs)
    refine Set.Subset.antisymm (fun _ h => hc.cl h) ?_
    intro X hx
    have i : liftSet U X ∈ liftSet U '' C := by rw [e]; exact lift_regular hu hx
    obtain ⟨Y, hy, he⟩ := i
    have j : X = Y := Set.Subset.antisymm
      (lift_reflect hu (show Cl U X from hx).1 he.ge) (lift_reflect hu (hc.cl hy).1 he.le)
    rwa [j]

theorem distinct_simple (hu : ∀ s, Free (U s)) (hp : ∀ s, PPoint (U s))
    (hd : DistinctLabels U) : Simple (RO U) :=
  (simple_trace_iff hu).mp (simple_trace hu hp hd)

variable (d : RegularSub U D) (g : RegularSub V G) (e : D ≃o G)

def move (e : D ≃o G) (F : Set (Region U)) : Set (Region V) :=
  {B | ∃ A : D, A.val ∈ F ∧ (e A).val = B}

theorem move_subset : move e F ⊆ G := by
  rintro _ ⟨A, _, rfl⟩
  exact (e A).property

include d g in
theorem zero_map : (e ⟨∅, d.empty⟩).val = ∅ := by
  have k : e ⟨∅, d.empty⟩ ≤ ⟨∅, g.empty⟩ := e.le_symm_apply.mp (empty_subset _)
  exact Set.Subset.antisymm k (empty_subset _)

include d g in
theorem map_ne (A : D) : (e A).val.Nonempty ↔ A.val.Nonempty := by
  constructor
  · intro h
    by_contra hn
    have eq : A = ⟨∅, d.empty⟩ := Subtype.ext (not_nonempty_iff_eq_empty.mp hn)
    rw [eq, zero_map d g e] at h
    exact not_nonempty_empty h
  · intro h
    by_contra hn
    have eq : e A = ⟨∅, g.empty⟩ := Subtype.ext (not_nonempty_iff_eq_empty.mp hn)
    have k : e A = e ⟨∅, d.empty⟩ := Subtype.ext (by rw [zero_map d g e, eq])
    rw [e.injective k] at h
    exact not_nonempty_empty h

include d g in
theorem map_disjoint (A B : D) (k : A.val ∩ B.val = ∅) : (e A).val ∩ (e B).val = ∅ := by
  let Z : G := ⟨_, g.meet (e A).property (e B).property⟩
  have i : e.symm Z ≤ A := e.symm_apply_le.mpr (show Z ≤ e A from inter_subset_left)
  have j : e.symm Z ≤ B := e.symm_apply_le.mpr (show Z ≤ e B from inter_subset_right)
  have m : (e.symm Z).val ⊆ A.val ∩ B.val := fun _ ht => ⟨i ht, j ht⟩
  rw [k] at m
  have eq : e.symm Z = ⟨∅, d.empty⟩ := Subtype.ext (Set.Subset.antisymm m (empty_subset _))
  have q := zero_map d g e
  rw [← eq, e.apply_symm_apply] at q
  exact q

include d g in
theorem map_negative (A : D) :
    (e ⟨_, d.neg A.property⟩).val = negative (e A).val := by
  let B : G := ⟨_, g.neg (e A).property⟩
  have ha := ro_neg (d.regular A.property)
  have hb := ro_neg (g.regular (e A).property)
  apply Set.Subset.antisymm
  · exact hb.2.2 _ (g.regular (e _).property) (map_disjoint d g e A _ ha.2.1)
  · change B ≤ e ⟨_, d.neg A.property⟩
    apply e.symm_apply_le.mp
    have k := map_disjoint g d e.symm (e A) B hb.2.1
    rw [e.symm_apply_apply] at k
    exact ha.2.2 _ (d.regular (e.symm B).property) k

include d g in
theorem move_regular (i : F ⊆ D) (h : RegularSub U F) : RegularSub V (move e F) where
  regular := (move_subset e).trans g.regular
  neg := by
    rintro _ ⟨A, ha, rfl⟩
    exact ⟨_, h.neg ha, map_negative d g e A⟩
  join {B} k := by
    let K : Set (Region U) := {A | ∃ a : D, a.val ∈ F ∧ (e a).val ∈ B ∧ a.val = A}
    have kf : K ⊆ F := by rintro _ ⟨a, ha, _, rfl⟩; exact ha
    have bg : B ⊆ G := k.trans (move_subset e)
    let X : D := ⟨_, i (h.join kf)⟩
    let Y : G := ⟨_, g.join bg⟩
    have hx := ro_join (kf.trans h.regular)
    have hy := ro_join (bg.trans g.regular)
    refine ⟨X, h.join kf, Set.Subset.antisymm ?_ ?_⟩
    · change e X ≤ Y
      apply e.le_symm_apply.mp
      refine hx.2.2 _ (d.regular (e.symm Y).property) ?_
      rintro _ ⟨a, _, hy', rfl⟩
      exact e.le_symm_apply.mpr (show e a ≤ Y from hy.2.1 _ hy')
    · exact hy.2.2 _ (g.regular (e X).property) (by
        intro b hb
        obtain ⟨a, ha, rfl⟩ := k hb
        exact e.monotone (show a ≤ X from hx.2.1 _ ⟨a, ha, hb, rfl⟩))

include d g in
theorem move_atomless (i : F ⊆ D) (hs : Atomless F) : Atomless (move e F) := by
  rintro _ ⟨A, ha, rfl⟩ hn
  obtain ⟨B, hb, hk, j⟩ := hs _ ha ((map_ne d g e A).mp hn)
  let b : D := ⟨B, i hb⟩
  exact ⟨_, ⟨b, hb, rfl⟩, (map_ne d g e b).mpr hk, e.lt_iff_lt.mpr (show b < A from j)⟩

include d g e in
theorem simple_of_iso (hs : Simple G) : Simple D := by
  intro F i h hn
  have eq := hs _ (move_subset e) (move_regular d g e i h) (move_atomless d g e i hn)
  apply Set.Subset.antisymm i
  intro A ha
  let a : D := ⟨A, ha⟩
  have k : (e a).val ∈ move e F := by rw [eq]; exact (e a).property
  obtain ⟨b, hb, he⟩ := k
  have he' : b = a := e.injective (Subtype.ext he)
  rw [he'] at hb
  exact hb

end Stems

#print axioms Stems.ro_regular
#print axioms Stems.lift_full
#print axioms Stems.simple_trace_iff
#print axioms Stems.distinct_simple
#print axioms Stems.move_subset
#print axioms Stems.zero_map
#print axioms Stems.map_ne
#print axioms Stems.map_disjoint
#print axioms Stems.map_negative
#print axioms Stems.move_regular
#print axioms Stems.move_atomless
#print axioms Stems.simple_of_iso
