import AtomProduct

/-!
# Recovery on a Boolean interval

An event can be recovered from D on A when it agrees there with a
D-event. This is a complete subalgebra in its own right. In checking
recovery between subalgebras of C, the test region A can equivalently
be replaced by its least C-cover.
-/

namespace Stems
open Set

variable {U : System} {C D : Set (Region U)} {A B X Y : Region U}

def readable (D : Set (Region U)) (A : Region U) : Set (Region U) :=
  {X | X ∈ RO U ∧ ∃ Y ∈ D, A ∩ X = A ∩ Y}

def Recovery (C D : Set (Region U)) (A : Region U) : Prop :=
  C ⊆ readable D A

theorem readable_regular (d : RegularSub U D) (ha : A ∈ RO U) :
    RegularSub U (readable D A) where
  regular := fun _ h => h.1
  neg {X} h := by
    obtain ⟨hx, Y, hy, k⟩ := h
    refine ⟨(ro_neg hx).1, _, d.neg hy, ?_⟩
    rw [meet_neg_local ha X, k, ← meet_neg_local ha Y]
  join {F} h := by
    let K := {Y ∈ D | ∃ X ∈ F, A ∩ X = A ∩ Y}
    have e : (fun X => A ∩ X) '' F = (fun Y => A ∩ Y) '' K := by
      ext Z
      constructor
      · rintro ⟨X, hx, rfl⟩
        obtain ⟨Y, hy, j⟩ := (h hx).2
        exact ⟨Y, ⟨hy, X, hx, j⟩, j.symm⟩
      · rintro ⟨Y, ⟨_, X, hx, j⟩, rfl⟩
        exact ⟨X, hx, j⟩
    refine ⟨reg_regular _, _, d.join (show K ⊆ D from fun _ k => k.1), ?_⟩
    rw [meet_join_local ha, e, meet_join_local ha K]

theorem readable_includes (d : RegularSub U D) (A : Region U) : D ⊆ readable D A :=
  fun _ h => ⟨d.regular h, _, h, rfl⟩

theorem restrict_equal (i : B ⊆ A) (j : A ∩ X = A ∩ Y) : B ∩ X = B ∩ Y := by
  ext p
  exact ⟨fun h => ⟨h.1, (j.le ⟨i h.1, h.2⟩).2⟩, fun h => ⟨h.1, (j.ge ⟨i h.1, h.2⟩).2⟩⟩

theorem Recovery.restrict (h : Recovery C D A) (i : B ⊆ A) : Recovery C D B := by
  intro Z hz
  obtain ⟨k, Y, hy, e⟩ := h hz
  exact ⟨k, Y, hy, restrict_equal i e⟩

theorem Recovery.trans {F : Set (Region U)} (h : Recovery C D A) (i : Recovery D F A) :
    Recovery C F A := by
  intro Z hz
  obtain ⟨k, Y, hy, e⟩ := h hz
  obtain ⟨_, W, hw, q⟩ := i hy
  exact ⟨k, W, hw, e.trans q⟩

theorem simple_recovers (hc : Atomless C) (hs : Simple C) (c : RegularSub U C)
    (d : RegularSub U D) (i : D ⊆ C) : Recovery C D (diffuse D) := by
  intro X hx
  exact ⟨c.regular hx, _, local_rigidity hc hs c d i _ hx,
    by rw [← inter_assoc, inter_self]⟩

def coverOf (C : Set (Region U)) (A : Region U) : Region U :=
  negative (reg (⋃₀ {X ∈ C | A ∩ X = ∅}))

theorem cover_mem (c : RegularSub U C) (A : Region U) : coverOf C A ∈ C :=
  c.neg (c.join (fun _ hx => hx.1))

theorem subset_cover (ha : A ∈ RO U) (C : Set (Region U)) : A ⊆ coverOf C A := by
  intro p hp q i k
  obtain ⟨r, ⟨X, ⟨_, j⟩, hr⟩, l⟩ := k q le_rfl
  exact not_nonempty_empty ((show (A ∩ X).Nonempty from
    ⟨r, regular_lower ha (l.trans i) hp, hr⟩).mono j.le)

theorem cover_le (c : RegularSub U C) (hx : X ∈ C) (i : A ⊆ X) :
    coverOf C A ⊆ X := by
  have j : A ∩ negative X = ∅ :=
    Set.Subset.antisymm ((inter_subset_inter i (Subset.refl _)).trans
      (ro_neg (c.regular hx)).2.1.le) (empty_subset _)
  have k : negative X ⊆ reg (⋃₀ {Y ∈ C | A ∩ Y = ∅}) :=
    (reg_le (negative_lower X)).trans (reg_mono (subset_sUnion_of_mem ⟨c.neg hx, j⟩))
  intro p hp
  exact (ro_double_neg (c.regular hx)).le (show p ∈ negative (negative X)
    from fun q l hq => hp q l (k hq))

theorem cover_compare (c : RegularSub U C) (ha : A ∈ RO U) (hx : X ∈ C) (hy : Y ∈ C)
    (i : A ∩ X ⊆ A ∩ Y) : coverOf C A ∩ X ⊆ coverOf C A ∩ Y := by
  have j : A ⊆ negative (X ∩ negative Y) := by
    intro p hp q k hq
    exact hq.2 _ le_rfl (i ⟨regular_lower ha k hp, hq.1⟩).2
  have l := cover_le c (c.neg (c.meet hx (c.neg hy))) j
  intro p hp
  exact ⟨hp.1, (ro_double_neg (c.regular hy)).le (show p ∈ negative (negative Y) from
    fun q k hq => l hp.1 q k ⟨regular_lower (c.regular hx) k hp.2, hq⟩)⟩

theorem Recovery.project (c : RegularSub U C) (ha : A ∈ RO U) (i : D ⊆ C)
    (h : Recovery C D A) : Recovery C D (coverOf C A) := by
  intro X hx
  obtain ⟨k, Y, hy, e⟩ := h hx
  exact ⟨k, Y, hy, Set.Subset.antisymm (cover_compare c ha hx (i hy) e.le)
    (cover_compare c ha (i hy) hx e.ge)⟩

end Stems

#print axioms Stems.readable_regular
#print axioms Stems.readable_includes
#print axioms Stems.restrict_equal
#print axioms Stems.Recovery.restrict
#print axioms Stems.Recovery.trans
#print axioms Stems.simple_recovers
#print axioms Stems.cover_mem
#print axioms Stems.subset_cover
#print axioms Stems.cover_le
#print axioms Stems.cover_compare
#print axioms Stems.Recovery.project
