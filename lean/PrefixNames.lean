import ReadingCodes

/-!
# A real generating any atomless complete subalgebra

Cone membership records the finite prefixes of the branch. We first
check that the cones generate all clopens even though they need not
be a base for the topology on stems. Then we transport their values
through an arbitrary complete representation.
-/

namespace Stems
open Set

variable {U V : System} {D : Set (Region U)} {C : Family}

theorem trace_from_cones (hu : ∀ s, Free (U s)) (c : CompleteSub U C)
    (k : ∀ s, cone s ∈ C) (p : Cond U) : trace p ∈ C := by
  obtain ⟨r, hr⟩ := p.property.2
  have i : trace p ⊆ cone r := fun _ h => trace_beyond hu hr h
  have l : proj U C (trace p) ⊆ trace p := by
    intro s hs
    apply (trace_iff hu hr).mpr
    refine ⟨?_, c.proj_sub (k r) i hs⟩
    by_contra hn
    have j : trace p ⊆ (cone s)ᶜ :=
      fun t ht h => hn (p.property.1 t ht.1 s h)
    exact c.proj_sub (c.neg (k s)) j hs List.suffix_rfl
  rw [← Set.Subset.antisymm l ((trace_cl hu p).1.le_proj C)]
  exact c.proj_mem _

theorem cones_span (hu : ∀ s, Free (U s)) (c : CompleteSub U C)
    (k : ∀ s, cone s ∈ C) : C = Algebra U := by
  refine Set.Subset.antisymm (fun _ h => c.cl h) ?_
  intro X hx
  have h : Cl U X := hx
  let T := {Y ∈ C | Y ⊆ X}
  have j : ⋃₀ T = X := by
    refine Set.Subset.antisymm (sUnion_subset fun _ hy => hy.2) ?_
    intro s hs
    obtain ⟨p, hp, i⟩ := trace_basis hu h.1 hs
    exact ⟨trace p, ⟨trace_from_cones hu c k p, i⟩, hp⟩
  have e := c.join (show T ⊆ C from fun _ hy => hy.1)
  rwa [j, Set.Subset.antisymm (h.close_sub (Subset.refl _)) le_close] at e

def prefixEvent (hu : ∀ s, Free (U s)) (s : Node) : RO U :=
  ⟨_, lift_regular hu (cone_cl hu s)⟩

theorem prefixes_span (hu : ∀ s, Free (U s)) (d : RegularSub U D)
    (k : ∀ s, (prefixEvent hu s).val ∈ D) : D = RO U := by
  have h := cones_span hu (pullback_complete hu d) (fun s => ⟨cone_cl hu s, k s⟩)
  refine Set.Subset.antisymm d.regular ?_
  intro A ha
  obtain ⟨X, hx, rfl⟩ := lift_onto hu ha
  have j : X ∈ pullback U D := by rw [h]; exact hx
  exact j.2

noncomputable def branchName (d : RegularSub U D) (hv : ∀ t, Free (V t)) (e : D ≃o RO V) :
    RealCode U :=
  fun s => ⟨_, d.regular (e.symm (prefixEvent hv s)).property⟩

theorem branch_generates (hu : ∀ s, Free (U s)) (d : RegularSub U D)
    (hv : ∀ t, Free (V t)) (e : D ≃o RO V) : generated (branchName d hv e) = D := by
  let x := branchName d hv e
  have i : generated x ⊆ D :=
    carried_le d (show Carried x D from fun s => (e.symm (prefixEvent hv s)).property)
  have h := move_regular d (ro_regular V) e i (generated_sub hu x)
  have k (s) : (prefixEvent hv s).val ∈ move e (generated x) :=
    ⟨_, carried_self x s, congrArg Subtype.val (e.apply_symm_apply (prefixEvent hv s))⟩
  have eq := prefixes_span hv h k
  refine Set.Subset.antisymm i ?_
  intro A ha
  let a : D := ⟨A, ha⟩
  have j : (e a).val ∈ move e (generated x) := by rw [eq]; exact (e a).property
  obtain ⟨b, hb, l⟩ := j
  have he : b = a := e.injective (Subtype.ext l)
  rw [he] at hb
  exact hb

theorem real_generator (hu : ∀ s, Free (U s)) (hp : ∀ s, PPoint (U s))
    (d : RegularSub U D) (h : Atomless D) : ∃ x : RealCode U, generated x = D := by
  obtain ⟨W, hw, _, ⟨e⟩⟩ := sources_increasing hu hp d h
  exact ⟨_, branch_generates hu d hw e⟩

theorem relative_generator (hu : ∀ s, Free (U s)) (hp : ∀ s, PPoint (U s))
    (d : RegularSub U D) :
    ∃ C : Set (Region U), ∃ c : RegularSub U C, Atomless C ∧ D ⊆ C ∧
      ∃ V : System, ∃ hv : ∀ t, Free (V t), SourceClock U V ∧
      ∃ e : C ≃o RO V, generated (branchName c hv e) = C ∧
        Recovery C D (diffuse D) ∧ Recovery D C (diffuse D) := by
  obtain ⟨C, c, hc, i, j, W, hw, k, ⟨e⟩⟩ := global_presentation hu hp d
  refine ⟨C, c, hc, i, W, hw, k, e, branch_generates hu c hw e, ?_,
    i.trans (readable_includes c _)⟩
  intro X hx
  exact ⟨c.regular hx, _, j X hx, by rw [← inter_assoc, inter_self]⟩

end Stems

#print axioms Stems.trace_from_cones
#print axioms Stems.cones_span
#print axioms Stems.prefixes_span
#print axioms Stems.branch_generates
#print axioms Stems.real_generator
#print axioms Stems.relative_generator
