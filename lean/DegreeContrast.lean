import RelativeRigidity
import PrefixNames
import TransferFactors

/-!
# The degree dichotomy, uniformly in names for reals

On a condition forcing x to be new, minimality asks that every
locally readable new real y in turn read x. Here a reading
is an actual sequence of countable ground-model expressions.
The negative result rules out recovery on every nonzero refinement.
-/

namespace Stems
open Set

variable {U : System} {L : Levels} {A : Region U} {x y : RealCode U}

def newRegion (x : RealCode U) : Region U := diffuse (generated x)

theorem new_regular (hu : ∀ s, Free (U s)) (x : RealCode U) : newRegion x ∈ RO U :=
  event_regular x (diffuse_member (generated_sub hu x))

def MinimalAt (x : RealCode U) (A : Region U) :=
  A ⊆ newRegion x ∧
    ∀ y : RealCode U, ∀ B ∈ RO U, B ⊆ A → B ⊆ newRegion y → CanRead y x B → CanRead x y B

def StrictAt (x y : RealCode U) (A : Region U) :=
  A ⊆ newRegion y ∧ CanRead y x A ∧
    ∀ B ∈ RO U, B.Nonempty → B ⊆ A → ¬ CanRead x y B

theorem simple_name_minimal (hu : ∀ s, Free (U s)) (a : Atomless (generated x))
    (s : Simple (generated x)) : MinimalAt x univ := by
  refine ⟨(diffuse_all a).ge, ?_⟩
  intro y B hb _ i h
  have k := reversible_reading (generated_sub hu x) (generated_sub hu y) a s hb
    ((canRead_iff hu hb).mp h)
  exact (canRead_iff hu hb).mpr (k.restrict (subset_inter (Subset.refl _) i))

theorem many_minimal (hu : ∀ n, Free (L n)) (hp : ∀ n, PPoint (L n)) (h : ManyClasses L) :
    ∃ x : RealCode (level L), MinimalAt x univ := by
  obtain ⟨C, c, a, s⟩ := (simple_threshold hu hp).mp h
  obtain ⟨z, hz⟩ := real_generator (fun t => hu t.length) (fun t => hp t.length) c a
  refine ⟨z, simple_name_minimal (fun t => hu t.length) ?_ ?_⟩
  · rwa [hz]
  · rwa [hz]

theorem finite_strict_read (hu : ∀ s, Free (U s)) (hp : ∀ s, PPoint (U s))
    (h : FiniteCover U) (ha : A ∈ RO U) (n : A.Nonempty) (i : A ⊆ newRegion x) :
    ∃ B ∈ RO U, B.Nonempty ∧ B ⊆ A ∧ ∃ y : RealCode U, StrictAt x y B := by
  have d := generated_sub hu x
  obtain ⟨C, c, hc, j, k, _⟩ := global_presentation hu hp d
  have p : Recovery C (generated x) (newRegion x) := by
    intro X hx
    exact ⟨c.regular hx, _, k X hx, by unfold newRegion; rw [← inter_assoc, inter_self]⟩
  obtain ⟨B, hb, m, l, F, v, f, nf, hstrict⟩ :=
    strict_in_ambient (finite_factors hu hp h c hc) c (cover_mem c A)
      (n.mono (subset_cover ha C))
  obtain ⟨y, ey⟩ := real_generator hu hp f nf
  have z := ro_meet ha (c.regular hb)
  refine ⟨_, z, cover_hits c hb m l ha, inter_subset_left, y, ?_, ?_, ?_⟩
  · rw [newRegion, ey, diffuse_all nf]
    exact subset_univ _
  · apply (canRead_iff hu z).mpr
    rw [ey]
    exact v.trans (p.restrict (inter_subset_left.trans i))
  · intro R hr nr j' hy
    have g := (canRead_iff hu hr).mp hy
    rw [ey] at g
    exact hstrict R hr nr (j'.trans inter_subset_right)
      ((p.restrict (j'.trans (inter_subset_left.trans i))).trans g)

theorem finite_no_minimal (hu : ∀ s, Free (U s)) (hp : ∀ s, PPoint (U s))
    (h : FiniteCover U) (ha : A ∈ RO U) (n : A.Nonempty) :
    ¬ MinimalAt x A := by
  intro m
  obtain ⟨B, hb, nb, i, y, k, j, l⟩ := finite_strict_read hu hp h ha n m.1
  exact l B hb nb (Subset.refl _) (m.2 y B hb i k j)

theorem ro_top_ne (U : System) : (univ : Region U).Nonempty := by
  have h : Opened U univ := (show Cl U univ from (algebra_complete U).top).1
  exact ⟨⟨_, full_condition h (mem_univ [])⟩, mem_univ _⟩

theorem degree_threshold (hu : ∀ n, Free (L n)) (hp : ∀ n, PPoint (L n)) :
    ManyClasses L ↔ ∃ x : RealCode (level L), ∃ B ∈ RO (level L), B.Nonempty ∧ MinimalAt x B := by
  constructor
  · intro h
    obtain ⟨z, hz⟩ := many_minimal hu hp h
    exact ⟨z, _, ro_full _, ro_top_ne _, hz⟩
  · rintro ⟨z, B, hb, nb, j⟩
    by_contra h
    exact finite_no_minimal (fun s => hu s.length) (fun s => hp s.length)
      (not_many_cover hu h) hb nb j

end Stems

#print axioms Stems.new_regular
#print axioms Stems.simple_name_minimal
#print axioms Stems.many_minimal
#print axioms Stems.finite_strict_read
#print axioms Stems.finite_no_minimal
#print axioms Stems.ro_top_ne
#print axioms Stems.degree_threshold
