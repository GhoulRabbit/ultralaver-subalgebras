import InternalReadings

/-!
# The region where a new real can be lowered

A reader may work only after strengthening an ambient condition.
Extending the code and then taking the support of strictness, rather
than the original condition, supplies pieces in the generated algebra.
-/

namespace Stems
open Set

variable {U : System} {x y : RealCode U} {A : Region U}

def dropPieces (x : RealCode U) : Set (Region U) :=
  {A | A ∈ generated x ∧ ∃ z, Carried z (generated x) ∧ A ⊆ belowRegion z x}

theorem piece_le_drop (hu : ∀ s, Free (U s)) (x : RealCode U) (h : A ∈ dropPieces x) :
    A ⊆ dropRegion x := by
  obtain ⟨_, z, _, i⟩ := h
  exact i.trans (below_le_drop hu _ _)

theorem drop_refine (hu : ∀ s, Free (U s)) (ha : A ∈ RO U)
    (n : A.Nonempty) (v : A ⊆ dropRegion x) :
    ∃ B ∈ dropPieces x, (A ∩ B).Nonempty := by
  obtain ⟨_, ⟨y, rfl⟩, m⟩ := piece_overlap (S := range (fun z => belowRegion z x)) v ha n
  have k := ro_meet ha (below_regular y x hu)
  obtain ⟨C, hc, nc, j, i⟩ := local_reader (x := y) (y := x) k m
    (fun _ h => h.2.1.2)
  obtain ⟨z, l, f⟩ := replace_by_reader hu hc
    ((below_iff_strict hc i).mp (j.trans inter_subset_right))
  exact ⟨_, ⟨below_mem hu (generated_sub hu x) (carried_self x) l, z, l, Subset.refl _⟩,
    nc.mono (subset_inter (j.trans inter_subset_left) ((below_iff_strict hc f.2.1).mpr f))⟩

theorem drop_cover (hu : ∀ s, Free (U s)) (x : RealCode U) :
    ∃ S ⊆ dropPieces x, SeparatedPieces S ∧ reg (⋃₀ S) = dropRegion x := by
  obtain ⟨S, h, k, m⟩ := maximal_pieces (dropPieces x)
  have i : S ⊆ RO U := fun _ a => event_regular x (h a).1
  refine ⟨S, h, k, Set.Subset.antisymm
    ((ro_join i).2.2 _ (reg_regular _) fun _ a => piece_le_drop hu x (h a)) ?_⟩
  intro p hp
  apply (ro_double_neg (reg_regular (⋃₀ S))).le
  intro q j a
  have hr : dropRegion x ∈ RO U := reg_regular _
  obtain ⟨B, hb, n⟩ := drop_refine hu
    (ro_meet hr (ro_neg (reg_regular (⋃₀ S))).1) ⟨q, regular_lower hr j hp, a⟩ inter_subset_left
  have b := generated_sub hu x
  have g := b.meet hb.1 (b.neg (b.join (show S ⊆ generated x from fun _ l => (h l).1)))
  obtain ⟨z, f, r⟩ := hb.2
  have w : B ∩ negative (reg (⋃₀ S)) ∈ dropPieces x :=
    ⟨g, z, f, inter_subset_left.trans r⟩
  obtain ⟨R, hr', t, ht, ht'⟩ := m _ w (n.mono
    (subset_inter inter_subset_right (inter_subset_left.trans inter_subset_right)))
  exact ht.2 t le_rfl ((ro_join i).2.1 _ hr' ht')

theorem drop_member (hu : ∀ s, Free (U s)) (x : RealCode U) :
    dropRegion x ∈ generated x := by
  obtain ⟨S, h, _, e⟩ := drop_cover hu x
  rw [← e]
  exact (generated_sub hu x).join (fun _ i => (h i).1)

theorem min_member (hu : ∀ s, Free (U s)) (x : RealCode U) :
    minRegion x ∈ generated x :=
  (generated_sub hu x).meet (diffuse_member (generated_sub hu x))
    ((generated_sub hu x).neg (drop_member hu x))

end Stems

#print axioms Stems.piece_le_drop
#print axioms Stems.drop_refine
#print axioms Stems.drop_cover
#print axioms Stems.drop_member
#print axioms Stems.min_member
