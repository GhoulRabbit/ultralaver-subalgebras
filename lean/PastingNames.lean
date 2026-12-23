import AntichainCover

/-!
# Pasting real names over disjoint pieces of a complete subalgebra
-/

namespace Stems
open Set

variable {U : System} {x z : RealCode U} {A : Region U} {D S : Set (Region U)}

def mixture (S : Set (Region U)) (y : S → RealCode U) : RealCode U :=
  fun s => ⟨_, reg_regular (⋃ B : S, B.val ∩ (y B s).val)⟩

theorem local_carry (d : RegularSub U D) (ha : A ∈ D)
    (h : Recovery (generated x) D A) (s : Node) : A ∩ (x s).val ∈ D := by
  obtain ⟨_, X, hx, j⟩ := h (carried_self x s)
  rw [j]
  exact d.meet ha hx

theorem mixture_carried (d : RegularSub U D) (i : S ⊆ D) {y : S → RealCode U}
    (h : ∀ B : S, Recovery (generated (y B)) D B.val) : Carried (mixture S y) D := by
  intro s
  change reg (⋃ B : S, B.val ∩ (y B s).val) ∈ D
  rw [iUnion]
  apply d.join
  rintro _ ⟨B, rfl⟩
  exact local_carry d (i B.property) (h B) s

theorem mixture_agrees (i : S ⊆ RO U) (sep : SeparatedPieces S) (y : S → RealCode U)
    (B : S) (s : Node) : B.val ∩ (mixture S y s).val = B.val ∩ (y B s).val := by
  have hb := i B.property
  refine Set.Subset.antisymm ?_ ?_
  · intro p hp
    refine ⟨hp.1, (show reg (y B s).val = _ from (y B s).property).le ?_⟩
    intro q j
    obtain ⟨r, hr, k⟩ := hp.2 q j
    obtain ⟨C, hc, l⟩ := mem_iUnion.mp hr
    have e : C = B := Subtype.ext (sep _ C.property _ B.property
      ⟨r, hc, regular_lower hb (k.trans j) hp.1⟩)
    subst C
    exact ⟨r, l, k⟩
  · intro p hp
    refine ⟨hp.1, ?_⟩
    intro q j
    exact ⟨q, mem_iUnion.mpr ⟨B, regular_lower hb j hp.1,
      regular_lower (y B s).property j hp.2⟩, le_rfl⟩

theorem equal_names_recover (hu : ∀ s, Free (U s)) (ha : A ∈ RO U)
    (i : ∀ s, A ∩ (x s).val = A ∩ (z s).val) : Recovery (generated x) (generated z) A :=
  (canRead_iff hu ha).mp ⟨Query.bit, i⟩

theorem Carried.new_le (hu : ∀ s, Free (U s)) (d : RegularSub U D)
    (h : Carried x D) : newRegion x ⊆ diffuse D := by
  have i : Recovery (generated x) D univ := (carried_le d h).trans (readable_includes d _)
  exact fun _ k => Recovery.diffuse_le (generated_sub hu x) d (ro_full _) i ⟨mem_univ _, k⟩

theorem new_of_equal (hu : ∀ s, Free (U s)) (ha : A ∈ RO U)
    (i : ∀ s, A ∩ (x s).val = A ∩ (z s).val) (j : A ⊆ newRegion x) :
    A ⊆ newRegion z :=
  fun _ k => Recovery.diffuse_le (generated_sub hu x) (generated_sub hu z) ha
    (equal_names_recover hu ha i) ⟨k, j k⟩

end Stems

#print axioms Stems.local_carry
#print axioms Stems.mixture_carried
#print axioms Stems.mixture_agrees
#print axioms Stems.equal_names_recover
#print axioms Stems.Carried.new_le
#print axioms Stems.new_of_equal
