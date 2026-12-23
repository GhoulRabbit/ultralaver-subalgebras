import BranchFilter
import RelativeBounds

/-!
# Intermediate filters: a generator and a uniform bound

One target system works on the whole diffuse part, including for an
algebra that also has atoms. The branch name has all bits in the
original algebra. The countable tests that follow a choice of events
are quantified after the representation, not before it.
-/

namespace Stems
open Set

variable {U V : System} {A : Region U} {D : Set (Region U)} {G : Region U}

def restrictCode (ha : A ∈ RO U) (x : RealCode U) : RealCode U :=
  fun s => ⟨_, ro_meet ha (x s).property⟩

theorem restrictCode_bits (ha : A ∈ RO U) (x : RealCode U)
    (g : CompatibleBase G) (i : Hits G A) : bits (restrictCode ha x) G = bits x G := by
  ext s
  exact ⟨fun h => Hits.mono h inter_subset_right,
    fun h => Hits.both g (regular_lower ha) (regular_lower (x s).property) i h⟩

theorem restrictCode_recovers (hu : ∀ s, Free (U s)) (ha : A ∈ RO U) (x : RealCode U) :
    Recovery (generated x) (generated (restrictCode ha x)) A := by
  apply (canRead_iff hu ha).mp
  refine ⟨Query.bit, ?_⟩
  intro s
  change A ∩ (x s).val = A ∩ (A ∩ (x s).val)
  rw [← inter_assoc, inter_self]

def PresentsOver (D : Set (Region U)) (V : System) (x : RealCode U) (E : D → RO V) : Prop :=
  Carried x D ∧ ForcesNew x (diffuse D) ∧ Recovery D (generated x) (diffuse D) ∧
  ∀ H : Set D, H.Countable → ∀ S : Set (Region V), GoodTests S →
    ∃ T, GoodTests T ∧ ∀ G, CompatibleBase G → Hits G (diffuse D) → Passes G T →
      ∃ f : ℕ → ℕ, bits x G = range (seg f) ∧ (∀ X ∈ S, readBranch X f) ∧
        ∀ b ∈ H, Hits G b.val ↔ readBranch (E b).val f

theorem intermediate_branch (hu : ∀ s, Free (U s)) (hp : ∀ s, PPoint (U s))
    (d : RegularSub U D) :
    ∃ V : System, (∀ t, Free (V t)) ∧ SourceClock U V ∧
      ∃ x : RealCode U, ∃ E : D → RO V, PresentsOver D V x E := by
  obtain ⟨C, c, _, i, j, W, hw, hc, ⟨e⟩⟩ := global_presentation hu hp d
  let z := branchName c hw e
  have hz : generated z = C := branch_generates hu c hw e
  have ha := d.regular (diffuse_member d)
  let x := restrictCode ha z
  let E : D → RO W := fun b => e ⟨b.val, i b.property⟩
  have h : Recovery D (generated x) (diffuse D) := by
    have k : D ⊆ generated z := i.trans hz.ge
    exact k.trans (restrictCode_recovers hu ha z)
  refine ⟨W, hw, hc, x, E, ?_, ?_, h, ?_⟩
  · intro t
    exact j _ (hz.le (carried_self z t))
  · apply (new_iff hu ha).mpr
    exact fun _ k => Recovery.diffuse_le d (generated_sub hu x) ha h ⟨k, k⟩
  · intro H hh S hs
    obtain ⟨T, ht, k⟩ := projected_filter c hw e (E '' H) (hh.image E) hs
    refine ⟨T, ht, ?_⟩
    intro G g a l
    obtain ⟨f, hf, r, v⟩ := k G g l
    refine ⟨f, (restrictCode_bits ha z g a).trans hf, r, ?_⟩
    intro b hb
    have m := v (E b) (mem_image_of_mem E hb)
    have t : pulled e (E b) = b.val := congrArg Subtype.val
      (e.symm_apply_apply (⟨b.val, i b.property⟩ : C))
    rwa [t] at m

end Stems

#print axioms Stems.restrictCode_bits
#print axioms Stems.restrictCode_recovers
#print axioms Stems.intermediate_branch
