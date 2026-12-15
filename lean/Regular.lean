import Ultralaver

/-!
# The regular-open completion of the poset

For downward closed A, a condition belongs to the regularization when A
is dense below it. On the trace space this is precisely containment in
the closure of the union of traces in A.
-/

namespace Stems

open Set

abbrev Region (U : System) := Set (Cond U)

def Lower {U : System} (A : Region U) : Prop := ∀ ⦃p q⦄, q ≤ p → p ∈ A → q ∈ A

def reg {U : System} (A : Region U) : Region U :=
  {p | ∀ q : Cond U, q ≤ p → ∃ r ∈ A, r ≤ q}

def negative {U : System} (A : Region U) : Region U :=
  {p | ∀ q : Cond U, q ≤ p → q ∉ A}

def RO (U : System) : Set (Region U) := {A | reg A = A}

def footprint {U : System} (A : Region U) : Set Node := ⋃₀ (trace '' A)

def liftSet (U : System) (X : Set Node) : Region U := {p | trace p ⊆ X}

variable {U : System} {p q : Cond U} {A B : Region U} {X Y : Set Node}

theorem reg_lower (A : Region U) : Lower (reg A) :=
  fun _ _ h k t j => k t (le_trans j h)

theorem regular_lower (h : A ∈ RO U) : Lower A :=
  (show reg A = A from h) ▸ reg_lower A

theorem reg_le (h : Lower A) : A ⊆ reg A :=
  fun _ k q j => ⟨q, h j k, le_rfl⟩

theorem reg_mono (h : A ⊆ B) : reg A ⊆ reg B := by
  intro p hp q hq
  obtain ⟨r, hr, i⟩ := hp q hq
  exact ⟨r, h hr, i⟩

theorem reg_regular (A : Region U) : reg A ∈ RO U := by
  refine Set.Subset.antisymm ?_ (reg_le (reg_lower A))
  intro p hp q hq
  obtain ⟨r, hr, i⟩ := hp q hq
  obtain ⟨s, hs, j⟩ := hr r le_rfl
  exact ⟨s, hs, le_trans j i⟩

theorem ro_join {F : Set (Region U)} (hf : F ⊆ RO U) :
    reg (⋃₀ F) ∈ RO U ∧ (∀ A ∈ F, A ⊆ reg (⋃₀ F)) ∧
      ∀ B ∈ RO U, (∀ A ∈ F, A ⊆ B) → reg (⋃₀ F) ⊆ B := by
  refine ⟨reg_regular _, ?_, ?_⟩
  · intro A ha
    exact (reg_le (regular_lower (hf ha))).trans (reg_mono (subset_sUnion_of_mem ha))
  · intro B hb k
    exact (reg_mono (sUnion_subset k)).trans (show reg B ⊆ B from (show reg B = B from hb).le)

theorem negative_lower (A : Region U) : Lower (negative A) :=
  fun _ _ i k q j => k q (le_trans j i)

theorem ro_neg (h : A ∈ RO U) :
    negative A ∈ RO U ∧ A ∩ negative A = ∅ ∧
      ∀ B ∈ RO U, A ∩ B = ∅ → B ⊆ negative A := by
  refine ⟨?_, ?_, ?_⟩
  · refine Set.Subset.antisymm ?_ (reg_le (negative_lower A))
    intro p hp q hq k
    obtain ⟨r, hr, i⟩ := hp q hq
    exact hr _ le_rfl (regular_lower h i k)
  · exact not_nonempty_iff_eq_empty.mp (fun ⟨_, k⟩ => k.2 _ le_rfl k.1)
  · intro B hb he p hp q hq k
    have hn : q ∈ A ∩ B := ⟨k, regular_lower hb hq hp⟩
    rw [he] at hn
    exact hn

theorem ro_meet (ha : A ∈ RO U) (hb : B ∈ RO U) : A ∩ B ∈ RO U := by
  have h : Lower (A ∩ B) := fun _ _ i k =>
    ⟨regular_lower ha i k.1, regular_lower hb i k.2⟩
  refine Set.Subset.antisymm ?_ (reg_le h)
  intro p hp
  exact ⟨(show reg A = A from ha).le (reg_mono inter_subset_left hp),
    (show reg B = B from hb).le (reg_mono inter_subset_right hp)⟩

theorem ro_empty (U : System) : (∅ : Region U) ∈ RO U := by
  refine Set.Subset.antisymm ?_ (empty_subset _)
  intro p hp
  obtain ⟨q, h, _⟩ := hp p le_rfl
  exact h.elim

theorem ro_full (U : System) : (univ : Region U) ∈ RO U :=
  Set.Subset.antisymm (subset_univ _) (reg_le fun _ _ _ _ => mem_univ _)

theorem ro_double_neg (ha : A ∈ RO U) : negative (negative A) = A := by
  have e : negative (negative A) = reg A := by
    ext p
    constructor
    · intro h q i
      by_contra k
      exact h q i (fun r j hr => k ⟨r, hr, j⟩)
    · intro h q i k
      obtain ⟨r, hr, j⟩ := h q i
      exact k r j hr
  exact e.trans ha

theorem ro_neg_join (A : Region U) : reg (A ∪ negative A) = univ := by
  refine Set.Subset.antisymm (subset_univ _) ?_
  intro p _ q _
  by_cases k : ∃ r ∈ A, r ≤ q
  · obtain ⟨r, hr, i⟩ := k
    exact ⟨r, Or.inl hr, i⟩
  · exact ⟨q, Or.inr (fun r i hr => k ⟨r, hr, i⟩), le_rfl⟩

theorem de_morgan (ha : A ∈ RO U) (hb : B ∈ RO U) :
    negative (reg (negative A ∪ negative B)) = A ∩ B := by
  have h : Lower (negative A ∪ negative B) := by
    intro p q i k
    exact k.imp (fun j => negative_lower A i j) (fun j => negative_lower B i j)
  have e : negative (reg (negative A ∪ negative B)) =
      negative (negative A) ∩ negative (negative B) := by
    apply Set.Subset.antisymm
    · intro p hp
      exact ⟨fun q i k => hp q i (reg_le h (Or.inl k)),
        fun q i k => hp q i (reg_le h (Or.inr k))⟩
    · intro p hp q i k
      obtain ⟨r, hr, j⟩ := k q le_rfl
      exact hr.elim (hp.1 r (le_trans j i)) (hp.2 r (le_trans j i))
  rw [e, ro_double_neg ha, ro_double_neg hb]

theorem footprint_open (hu : ∀ s, Free (U s)) (A : Region U) :
    Opened U (footprint A) := by
  apply Opened.sUnion
  rintro _ ⟨p, _, rfl⟩
  exact (trace_cl hu p).1

theorem trace_footprint (hp : p ∈ A) : trace p ⊆ footprint A :=
  subset_sUnion_of_mem ⟨p, hp, rfl⟩

theorem footprint_lift (hu : ∀ s, Free (U s)) (hx : Opened U X) :
    footprint (liftSet U X) = X := by
  apply Set.Subset.antisymm
  · apply sUnion_subset
    rintro _ ⟨p, hp, rfl⟩
    exact hp
  · intro s hs
    obtain ⟨p, hp, i⟩ := trace_basis hu hx hs
    exact trace_footprint (A := liftSet U X) i hp

theorem lift_mono (k : X ⊆ Y) : liftSet U X ⊆ liftSet U Y :=
  fun _ h => Set.Subset.trans h k

theorem lift_reflect (hu : ∀ s, Free (U s)) (hx : Opened U X)
    (k : liftSet U X ⊆ liftSet U Y) : X ⊆ Y := by
  intro s hs
  obtain ⟨p, hp, i⟩ := trace_basis hu hx hs
  exact k i hp

theorem lower_lift (U : System) (X : Set Node) : Lower (liftSet U X) :=
  fun _ _ i k => (trace_mono i).trans k

theorem reg_eq_lift (hu : ∀ s, Free (U s)) (h : Lower A) :
    reg A = liftSet U (close U (footprint A)) := by
  ext p
  constructor
  · intro hp t ht k
    obtain ⟨q, _, i⟩ := trace_basis hu ((trace_cl hu p).1.inter inside_open) ⟨ht, k⟩
    obtain ⟨r, hr, j⟩ := hp q (trace_reflect (i.trans inter_subset_left))
    obtain ⟨s, hs⟩ := trace_nonempty r
    exact inside_sub (i (trace_mono j hs)).2 (trace_footprint hr hs)
  · intro hp q hq
    have hn : (trace q ∩ footprint A).Nonempty := by
      by_contra k
      obtain ⟨s, hs⟩ := trace_nonempty q
      exact (trace_cl hu q).1.avoid (fun t ht hk => k ⟨t, ht, hk⟩) s hs (hp (trace_mono hq hs))
    obtain ⟨s, hs, he⟩ := hn
    obtain ⟨_, ⟨r, hr, rfl⟩, ht⟩ := mem_sUnion.mp he
    obtain ⟨t, i, j⟩ := (overlap hu (p := q) (q := r)).mp ⟨s, hs, ht⟩
    exact ⟨t, h j hr, i⟩

theorem lift_regular (hu : ∀ s, Free (U s)) (hx : Cl U X) : liftSet U X ∈ RO U := by
  change reg _ = _
  rw [reg_eq_lift hu (lower_lift _ _), footprint_lift hu hx.1,
    Set.Subset.antisymm (hx.close_sub (Set.Subset.refl _)) le_close]

theorem lift_onto (hu : ∀ s, Free (U s)) (h : A ∈ RO U) :
    ∃ X, Cl U X ∧ liftSet U X = A :=
  ⟨_, (footprint_open hu A).closure,
    (reg_eq_lift hu (regular_lower h)).symm.trans (show reg A = A from h)⟩

theorem lift_meet (U : System) (X Y : Set Node) :
    liftSet U (X ∩ Y) = liftSet U X ∩ liftSet U Y := by
  ext p
  exact ⟨fun k => ⟨fun _ ht => (k ht).1, fun _ ht => (k ht).2⟩,
    fun k _ ht => ⟨k.1 ht, k.2 ht⟩⟩

theorem lift_neg (hu : ∀ s, Free (U s)) (hx : Opened U X) :
    liftSet U Xᶜ = negative (liftSet U X) := by
  ext p
  constructor
  · intro k q hq i
    obtain ⟨s, hs⟩ := trace_nonempty q
    exact k (trace_mono hq hs) (i hs)
  · intro k t ht he
    obtain ⟨q, _, i⟩ := trace_basis hu ((trace_cl hu p).1.inter hx) ⟨ht, he⟩
    exact k q (trace_reflect (i.trans inter_subset_left)) (i.trans inter_subset_right)

theorem lift_join (hu : ∀ s, Free (U s)) {F : Family} (hf : ∀ X ∈ F, Cl U X) :
    liftSet U (close U (⋃₀ F)) = reg (⋃₀ (liftSet U '' F)) := by
  have h : Lower (⋃₀ (liftSet U '' F)) := by
    intro p q i k
    obtain ⟨_, ⟨X, hx, rfl⟩, ht⟩ := mem_sUnion.mp k
    exact mem_sUnion.mpr ⟨_, ⟨X, hx, rfl⟩, lower_lift _ _ i ht⟩
  have e : footprint (⋃₀ (liftSet U '' F)) = ⋃₀ F := by
    ext t
    constructor
    · intro k
      obtain ⟨_, ⟨p, hi, rfl⟩, ht⟩ := mem_sUnion.mp k
      obtain ⟨_, ⟨X, hx, rfl⟩, hp⟩ := mem_sUnion.mp hi
      exact mem_sUnion.mpr ⟨X, hx, hp ht⟩
    · intro k
      obtain ⟨X, hx, ht⟩ := mem_sUnion.mp k
      obtain ⟨p, hp, i⟩ := trace_basis hu (hf X hx).1 ht
      exact trace_footprint (p := p) (A := ⋃₀ (liftSet U '' F))
        (mem_sUnion.mpr ⟨_, ⟨X, hx, rfl⟩, i⟩) hp
  rw [reg_eq_lift hu h, e]

end Stems

#print axioms Stems.reg_lower
#print axioms Stems.regular_lower
#print axioms Stems.reg_le
#print axioms Stems.reg_mono
#print axioms Stems.reg_regular
#print axioms Stems.ro_join
#print axioms Stems.negative_lower
#print axioms Stems.ro_neg
#print axioms Stems.ro_meet
#print axioms Stems.ro_empty
#print axioms Stems.ro_full
#print axioms Stems.ro_double_neg
#print axioms Stems.ro_neg_join
#print axioms Stems.de_morgan
#print axioms Stems.footprint_open
#print axioms Stems.trace_footprint
#print axioms Stems.footprint_lift
#print axioms Stems.lift_mono
#print axioms Stems.lift_reflect
#print axioms Stems.lower_lift
#print axioms Stems.reg_eq_lift
#print axioms Stems.lift_regular
#print axioms Stems.lift_onto
#print axioms Stems.lift_meet
#print axioms Stems.lift_neg
#print axioms Stems.lift_join
