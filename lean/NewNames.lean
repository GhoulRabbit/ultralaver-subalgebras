import DegreeContrast

/-!
# Ground-model alternatives and local readings

We eliminate the auxiliary algebras from the statement. Being new on A
means that no nonzero part of A fixes all bits to one ground real. When
asking for the reverse computation of a name we allow different codes
on different conditions. In the positive case a single sequence of
codes suffices before passing to refinements.
-/

namespace Stems
open Set

variable {U : System} {L : Levels} {A B : Region U} {x y : RealCode U}

def FixedReal (x : RealCode U) (A : Region U) (z : Set Node) : Prop :=
  ∀ t, (t ∈ z → A ⊆ (x t).val) ∧ (t ∉ z → A ⊆ negative (x t).val)

def ForcesNew (x : RealCode U) (A : Region U) : Prop :=
  ∀ B ∈ RO U, B.Nonempty → B ⊆ A → ∀ z, ¬FixedReal x B z

def ForcesMinimal (x : RealCode U) (A : Region U) : Prop :=
  ForcesNew x A ∧ ∀ y : RealCode U, ∀ B ∈ RO U, B.Nonempty → B ⊆ A →
    ForcesNew y B → CanRead y x B → ∃ R ∈ RO U, R.Nonempty ∧ R ⊆ B ∧ CanRead x y R

theorem atom_fixes (hu : ∀ s, Free (U s)) (a : A ∈ atomsOf (generated x)) :
    ∃ z, FixedReal x A z := by
  refine ⟨{s | A ⊆ (x s).val}, fun s => ⟨fun j => j, ?_⟩⟩
  intro h
  exact (atom_decides (generated_sub hu x) a (carried_self x s)).resolve_left h

theorem fixed_decides {z : Set Node} (ha : A ∈ RO U) (h : FixedReal x A z) (q : Query) :
    A ⊆ q.event x ∨ A ⊆ negative (q.event x) := by
  classical
  induction q with
  | no =>
    right
    exact fun _ _ _ _ hn => hn.elim
  | bit s =>
    by_cases i : s ∈ z
    · exact Or.inl ((h s).1 i)
    · exact Or.inr ((h s).2 i)
  | neg q ih =>
    rcases ih with i | i
    · right
      rw [Query.event, ro_double_neg (event_regular x (show q.event x ∈ generated x from ⟨_, rfl⟩))]
      exact i
    · exact Or.inl i
  | any q ih =>
    rw [Query.event]
    by_cases k : ∃ n, A ⊆ (q n).event x
    · obtain ⟨n, i⟩ := k
      exact Or.inl ((reg_le (regular_lower ha)).trans
        (reg_mono (i.trans (subset_iUnion (fun n => (q n).event x) n))))
    · right
      intro p hp r hr j
      obtain ⟨t, ht, l⟩ := j r le_rfl
      obtain ⟨n, hn⟩ := mem_iUnion.mp ht
      exact ((ih n).resolve_left (fun i => k ⟨n, i⟩)) hp t (l.trans hr) hn

theorem new_iff (hu : ∀ s, Free (U s)) (ha : A ∈ RO U) :
    ForcesNew x A ↔ A ⊆ newRegion x := by
  have d := generated_sub hu x
  constructor
  · intro h p hp q i k
    obtain ⟨r, ⟨Y, hy, hr⟩, j⟩ := k q le_rfl
    obtain ⟨z, hz⟩ := atom_fixes hu hy
    apply h _ (ro_meet ha (d.regular hy.1)) ⟨r, regular_lower ha (j.trans i) hp, hr⟩
      inter_subset_left z
    exact fun t => ⟨fun l => inter_subset_right.trans ((hz t).1 l),
      fun l => inter_subset_right.trans ((hz t).2 l)⟩
  · intro i B hb n j z h
    have k : coverOf (generated x) B ∈ atomsOf (generated x) := by
      apply atom_of_decisions d hb n
      rintro _ ⟨q, rfl⟩
      exact fixed_decides hb h q
    obtain ⟨p, hp⟩ := n
    exact diffuse_excludes d k (i (j hp)) (subset_cover hb _ hp)

theorem strong_forces (hu : ∀ s, Free (U s)) (ha : A ∈ RO U) (h : MinimalAt x A) :
    ForcesMinimal x A := by
  refine ⟨(new_iff hu ha).mpr h.1, ?_⟩
  intro y R hr n i j k
  exact ⟨R, hr, n, Subset.refl _, h.2 y R hr i ((new_iff hu hr).mp j) k⟩

theorem strict_borel_factor (hu : ∀ s, Free (U s)) (hp : ∀ s, PPoint (U s))
    (h : FiniteCover U) (ha : A ∈ RO U) (n : A.Nonempty) (i : ForcesNew x A) :
    ∃ B ∈ RO U, B.Nonempty ∧ B ⊆ A ∧ ∃ y : RealCode U, ForcesNew y B ∧ CanRead y x B ∧
      ∀ R ∈ RO U, R.Nonempty → R ⊆ B → ¬CanRead x y R := by
  obtain ⟨B, hb, nb, j, y, k, t, l⟩ :=
    finite_strict_read hu hp h ha n ((new_iff hu ha).mp i)
  exact ⟨B, hb, nb, j, y, (new_iff hu hb).mpr k, t, l⟩

theorem no_minimal_condition (hu : ∀ s, Free (U s)) (hp : ∀ s, PPoint (U s))
    (h : FiniteCover U) (ha : A ∈ RO U) (n : A.Nonempty) : ¬ ForcesMinimal x A := by
  intro m
  obtain ⟨B, hb, nb, i, y, k, j, l⟩ := strict_borel_factor hu hp h ha n m.1
  obtain ⟨R, hr, nr, u, v⟩ := m.2 y B hb nb i k j
  exact l R hr nr u v

theorem minimal_real_threshold (hu : ∀ n, Free (L n)) (hp : ∀ n, PPoint (L n)) :
    (ManyClasses L ↔ ContainsSimple (level L)) ∧
    (ManyClasses L ↔ ∃ x : RealCode (level L), ForcesMinimal x univ) ∧
    (ManyClasses L ↔ ∃ x : RealCode (level L), ∃ B ∈ RO (level L),
      B.Nonempty ∧ ForcesMinimal x B) := by
  have p : ManyClasses L → ∃ x : RealCode (level L), ForcesMinimal x univ := by
    intro h
    obtain ⟨z, hz⟩ := many_minimal hu hp h
    exact ⟨z, strong_forces (fun t => hu t.length) (ro_full _) hz⟩
  have g : (∃ x : RealCode (level L), ∃ B ∈ RO (level L),
      B.Nonempty ∧ ForcesMinimal x B) → ManyClasses L := by
    rintro ⟨z, B, hb, nb, hz⟩
    by_contra h
    exact no_minimal_condition (fun t => hu t.length) (fun t => hp t.length)
      (not_many_cover hu h) hb nb hz
  refine ⟨simple_threshold hu hp, ⟨p, ?_⟩, ⟨?_, g⟩⟩
  · rintro ⟨z, hz⟩
    exact g ⟨z, _, ro_full _, ro_top_ne _, hz⟩
  · intro h
    obtain ⟨z, hz⟩ := p h
    exact ⟨z, _, ro_full _, ro_top_ne _, hz⟩

end Stems

#print axioms Stems.atom_fixes
#print axioms Stems.fixed_decides
#print axioms Stems.new_iff
#print axioms Stems.strong_forces
#print axioms Stems.strict_borel_factor
#print axioms Stems.no_minimal_condition
#print axioms Stems.minimal_real_threshold
