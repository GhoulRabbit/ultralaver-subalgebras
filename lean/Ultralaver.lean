import Histories

/-!
# Ultralaver forcing

A condition is an actual downward closed tree, including ancestors of
the stem. Its order is inclusion. The trace discards exactly the strict
ancestors of the stem. This identifies conditions with a dense set of
nonempty clopens and reflects inclusion.
-/

namespace Stems

open Set

def AtStem (U : System) (T : Set Node) (r : Node) : Prop :=
  r ∈ T ∧ (∀ t ∈ T, t <:+ r ∨ r <:+ t) ∧
    ∀ t ∈ T, r <:+ t → {i : ℕ | i :: t ∈ T} ∈ U t

def Tree (U : System) (T : Set Node) : Prop :=
  (∀ t ∈ T, ∀ s, s <:+ t → s ∈ T) ∧ ∃ r, AtStem U T r

abbrev Cond (U : System) := {T : Set Node // Tree U T}

def trace {U : System} (p : Cond U) : Set Node :=
  {s ∈ p.val | {i : ℕ | i :: s ∈ p.val} ∈ U s}

variable {U : System} {p q : Cond U} {r s t : Node} {X : Set Node}

theorem trace_beyond (hu : ∀ s, Free (U s)) (hr : AtStem U p.val r) (hs : s ∈ trace p) :
    r <:+ s := by
  by_contra k
  have hj (i) (hi : i :: s ∈ p.val) : i :: s <:+ r := by
    rcases hr.2.1 _ hi with h | h
    · exact h
    · rcases List.suffix_cons_iff.mp h with rfl | h
      · exact List.suffix_rfl
      · exact (k h).elim
  obtain ⟨j, h'⟩ := large_exists hs.2
  apply hu s j
  refine large_mono hs.2 ?_
  intro i hi
  have e : i :: s = j :: s := by
    rcases List.suffix_or_suffix_of_suffix (hj i hi) (hj j h') with e | e
    · exact e.eq_of_length rfl
    · exact (e.eq_of_length rfl).symm
  exact mem_singleton_iff.mpr (List.cons.inj e).1

theorem trace_iff (hu : ∀ s, Free (U s)) (hr : AtStem U p.val r) :
    s ∈ trace p ↔ s ∈ p.val ∧ r <:+ s :=
  ⟨fun h => ⟨h.1, trace_beyond hu hr h⟩, fun h => ⟨h.1, hr.2.2 _ h.1 h.2⟩⟩

theorem trace_nonempty (p : Cond U) : (trace p).Nonempty := by
  obtain ⟨r, hr⟩ := p.property.2
  exact ⟨r, hr.1, hr.2.2 _ hr.1 List.suffix_rfl⟩

theorem trace_mono (k : p ≤ q) : trace p ⊆ trace q :=
  fun _ h => ⟨k h.1, large_mono h.2 fun _ hi => k hi⟩

theorem trace_reflect (k : trace p ⊆ trace q) : p ≤ q := by
  obtain ⟨r, hr⟩ := p.property.2
  intro t ht
  rcases hr.2.1 t ht with h | h
  · exact q.property.1 r (k ⟨hr.1, hr.2.2 _ hr.1 List.suffix_rfl⟩).1 t h
  · exact (k ⟨ht, hr.2.2 _ ht h⟩).1

theorem trace_cl (hu : ∀ s, Free (U s)) (p : Cond U) : Cl U (trace p) := by
  obtain ⟨r, hr⟩ := p.property.2
  apply cl_iff.mpr
  intro s
  constructor
  · intro hs
    have h := trace_beyond hu hr hs
    exact large_mono hs.2 fun i hi => ⟨hi, hr.2.2 _ hi (h.trans (List.suffix_cons i _))⟩
  · intro hs
    obtain ⟨i, hi⟩ := large_exists hs
    exact ⟨p.property.1 _ hi.1 s (List.suffix_cons i s), large_mono hs fun _ h => h.1⟩

theorem Grow.beyond (h : Grow r X s) : r <:+ s := by
  induction h with
  | root => exact List.suffix_rfl
  | @step s i _ _ ih => exact ih.trans (List.suffix_cons i s)

theorem Grow.between (h : Grow r X s) (k : t <:+ s) (j : r <:+ t) : Grow r X t := by
  induction h with
  | root => rw [k.eq_of_length_le j.length_le]; exact .root
  | step h e ih =>
    rcases List.suffix_cons_iff.mp k with rfl | k
    · exact .step h e
    · exact ih k

def fullTree (r : Node) (X : Set Node) : Set Node := {s | ∃ t, Grow r X t ∧ s <:+ t}

theorem full_stem (ho : Opened U X) (hr : r ∈ X) : AtStem U (fullTree r X) r := by
  refine ⟨⟨r, .root, List.suffix_rfl⟩, ?_, ?_⟩
  · rintro s ⟨t, h, k⟩
    exact List.suffix_or_suffix_of_suffix k h.beyond
  · rintro s ⟨t, h, k⟩ j
    have g := h.between k j
    exact large_mono (ho s (g.mem hr)) fun i hi => ⟨i :: s, .step g hi, List.suffix_rfl⟩

theorem full_condition (ho : Opened U X) (hr : r ∈ X) : Tree U (fullTree r X) := by
  refine ⟨?_, r, full_stem ho hr⟩
  rintro s ⟨t, h, k⟩ u j
  exact ⟨t, h, j.trans k⟩

theorem trace_basis (hu : ∀ s, Free (U s)) (ho : Opened U X) (hr : r ∈ X) :
    ∃ p : Cond U, r ∈ trace p ∧ trace p ⊆ X := by
  let p : Cond U := ⟨_, full_condition ho hr⟩
  have h : AtStem U p.val r := full_stem ho hr
  refine ⟨p, ⟨h.1, h.2.2 _ h.1 List.suffix_rfl⟩, ?_⟩
  intro t ht
  obtain ⟨s, g, k⟩ := ht.1
  exact (g.between k (trace_beyond hu h ht)).mem hr

theorem overlap (hu : ∀ s, Free (U s)) :
    (trace p ∩ trace q).Nonempty ↔ ∃ r : Cond U, r ≤ p ∧ r ≤ q := by
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨r, _, i⟩ := trace_basis hu ((trace_cl hu p).1.inter (trace_cl hu q).1) hs
    exact ⟨r, trace_reflect (i.trans inter_subset_left), trace_reflect (i.trans inter_subset_right)⟩
  · rintro ⟨r, i, j⟩
    obtain ⟨s, hs⟩ := trace_nonempty r
    exact ⟨s, trace_mono i hs, trace_mono j hs⟩

end Stems

#print axioms Stems.trace_beyond
#print axioms Stems.trace_iff
#print axioms Stems.trace_nonempty
#print axioms Stems.trace_mono
#print axioms Stems.trace_reflect
#print axioms Stems.trace_cl
#print axioms Stems.Grow.beyond
#print axioms Stems.Grow.between
#print axioms Stems.full_stem
#print axioms Stems.full_condition
#print axioms Stems.trace_basis
#print axioms Stems.overlap
