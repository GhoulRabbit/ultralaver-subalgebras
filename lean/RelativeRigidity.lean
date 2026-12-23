import LocalRecovery

/-!
# Local comparison with an arbitrary subalgebra

On the region of a proposed reading, a new output requires a new input.
For a simple source algebra every such reading is reversible on the
part where the output is new. The two algebras need not be nested.
-/

namespace Stems
open Set

variable {U : System} {C D : Set (Region U)} {A B : Region U}

theorem atom_of_decisions (c : RegularSub U C) (ha : A ∈ RO U) (ne : A.Nonempty)
    (h : ∀ X ∈ C, A ⊆ X ∨ A ⊆ negative X) : coverOf C A ∈ atomsOf C := by
  refine ⟨cover_mem c A, ne.mono (subset_cover ha C), ?_⟩
  rintro ⟨X, hx, ⟨p, hp⟩, j, k⟩
  rcases h X hx with i | i
  · exact k (cover_le c hx i)
  · exact cover_le c (c.neg hx) i (j hp) _ le_rfl hp

theorem recover_atom (c : RegularSub U C) (d : RegularSub U D) (ha : A ∈ RO U)
    (hb : B ∈ atomsOf D) (n : (A ∩ B).Nonempty) (h : Recovery C D A) :
    coverOf C (A ∩ B) ∈ atomsOf C := by
  refine atom_of_decisions c (ro_meet ha (d.regular hb.1)) n ?_
  intro X hx
  obtain ⟨_, Y, hy, e⟩ := h hx
  rcases atom_decides d hb hy with j | j
  · exact Or.inl fun _ k => (e.ge ⟨k.1, j k.2⟩).2
  · right
    intro p hp q i hq
    exact j hp.2 q i (e.le ⟨regular_lower ha i hp.1, hq⟩).2

theorem Recovery.diffuse_le (c : RegularSub U C) (d : RegularSub U D) (ha : A ∈ RO U)
    (h : Recovery C D A) : A ∩ diffuse C ⊆ diffuse D := by
  intro p hp q i k
  obtain ⟨r, ⟨X, hx, hr⟩, j⟩ := k q le_rfl
  have z : r ∈ A ∩ X := ⟨regular_lower ha (j.trans i) hp.1, hr⟩
  have e := recover_atom c d ha hx ⟨r, z⟩ h
  exact diffuse_excludes c e (diffuse_lower C (j.trans i) hp.2)
    (subset_cover (ro_meet ha (d.regular hx.1)) C z)

theorem inter_sub (c : RegularSub U C) (d : RegularSub U D) : RegularSub U (C ∩ D) where
  regular := fun _ h => c.regular h.1
  neg h := ⟨c.neg h.1, d.neg h.2⟩
  join h := ⟨c.join (h.trans inter_subset_left), d.join (h.trans inter_subset_right)⟩

theorem local_factor (c : RegularSub U C) (d : RegularSub U D)
    (ha : A ∈ RO U) (h : Recovery D C A) :
    ∃ F ⊆ C, RegularSub U F ∧ Recovery D F A ∧ Recovery F D A := by
  refine ⟨C ∩ readable D A, inter_subset_left, inter_sub c (readable_regular d ha), ?_,
    inter_subset_right⟩
  intro X hx
  obtain ⟨k, Y, hy, e⟩ := h hx
  exact ⟨k, Y, ⟨hy, c.regular hy, X, hx, e.symm⟩, e⟩

theorem reversible_reading (c : RegularSub U C) (d : RegularSub U D)
    (hc : Atomless C) (hs : Simple C) (ha : A ∈ RO U) (h : Recovery D C A) :
    Recovery C D (A ∩ diffuse D) := by
  obtain ⟨F, i, f, h₁, h₂⟩ := local_factor c d ha h
  exact ((simple_recovers hc hs c f i).restrict (Recovery.diffuse_le d f ha h₁)).trans
    (h₂.restrict inter_subset_left)

theorem cover_hits (c : RegularSub U C) (hb : B ∈ C) (n : B.Nonempty)
    (i : B ⊆ coverOf C A) (ha : A ∈ RO U) : (A ∩ B).Nonempty := by
  by_contra j
  have z : A ⊆ negative B := fun _ hp q e hq => j ⟨q, regular_lower ha e hp, hq⟩
  obtain ⟨p, hp⟩ := n
  exact cover_le c (c.neg hb) z (i hp) _ le_rfl hp

end Stems

#print axioms Stems.atom_of_decisions
#print axioms Stems.recover_atom
#print axioms Stems.Recovery.diffuse_le
#print axioms Stems.inter_sub
#print axioms Stems.local_factor
#print axioms Stems.reversible_reading
#print axioms Stems.cover_hits
