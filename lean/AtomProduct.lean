import Subalgebras

/-!
# The atomless part of an arbitrary complete subalgebra

We use the original forcing throughout. On the part where the smaller
algebra chooses an atom, we keep the entire larger algebra. On the
remaining part we keep exactly the smaller algebra. No condition, choice
of a stem or enumeration of a subtree enters this construction.
-/

namespace Stems
open Set

variable {U : System} {C D : Set (Region U)} {A X : Region U}

/-- The nonzero elements without nonzero proper subelements. -/
def atomsOf (D : Set (Region U)) : Set (Region U) :=
  {X | X ∈ D ∧ X.Nonempty ∧ ¬ ∃ Y ∈ D, Y.Nonempty ∧ Y ⊂ X}

/-- Boolean complement of the supremum of all atoms. -/
def diffuse (D : Set (Region U)) : Region U := negative (reg (⋃₀ atomsOf D))

theorem diffuse_member (d : RegularSub U D) : diffuse D ∈ D :=
  d.neg (d.join (fun _ hx => hx.1))

theorem diffuse_lower (D : Set (Region U)) : Lower (diffuse D) :=
  negative_lower _

theorem diffuse_excludes (d : RegularSub U D) (a : X ∈ atomsOf D)
    {p : Cond U} (hp : p ∈ diffuse D) : p ∉ X :=
  fun h => hp _ le_rfl (reg_mono (subset_sUnion_of_mem a) (reg_le (regular_lower
    (d.regular a.1)) h))

theorem split_diffuse (d : RegularSub U D) (hx : X ∈ D) (i : X ⊆ diffuse D)
    (hn : X.Nonempty) : ∃ Y ∈ D, Y.Nonempty ∧ Y ⊂ X := by
  by_contra h
  obtain ⟨p, hp⟩ := hn
  exact diffuse_excludes d (show X ∈ atomsOf D from ⟨hx, ⟨p, hp⟩, h⟩) (i hp) hp

theorem diffuse_all (h : Atomless D) : diffuse D = univ := by
  have j : atomsOf D = ∅ := not_nonempty_iff_eq_empty.mp (by
    rintro ⟨X, hx⟩
    exact hx.2.2 (h X hx.1 hx.2.1))
  unfold diffuse
  rw [j, sUnion_empty, show reg (∅ : Region U) = ∅ from ro_empty _]
  exact eq_univ_of_forall (fun _ _ _ j => j.elim)

/-- An atom decides every member of the algebra. -/
theorem atom_decides (d : RegularSub U D) (a : A ∈ atomsOf D) (hx : X ∈ D) :
    A ⊆ X ∨ A ⊆ negative X := by
  by_cases h : (A ∩ X).Nonempty
  · left
    by_contra k
    exact a.2.2 ⟨A ∩ X, d.meet a.1 hx, h, inter_subset_left,
      fun j => k (j.trans inter_subset_right)⟩
  · exact Or.inr fun _ hp q i hq => h ⟨q, regular_lower (d.regular a.1) i hp, hq⟩

theorem meet_neg_local (ha : A ∈ RO U) (X : Region U) :
    A ∩ negative X = A ∩ negative (A ∩ X) := by
  ext p
  constructor
  · exact fun h => ⟨h.1, fun q i hq => h.2 q i hq.2⟩
  · exact fun h => ⟨h.1, fun q i hq => h.2 q i ⟨regular_lower ha i h.1, hq⟩⟩

theorem meet_join_local (ha : A ∈ RO U) (F : Set (Region U)) :
    A ∩ reg (⋃₀ F) = reg (⋃₀ ((fun X => A ∩ X) '' F)) := by
  refine Set.Subset.antisymm ?_ ?_
  · intro p hp q hq
    obtain ⟨r, ⟨Y, hY, hr⟩, i⟩ := hp.2 q hq
    exact ⟨r, ⟨A ∩ Y, ⟨Y, hY, rfl⟩, regular_lower ha (i.trans hq) hp.1, hr⟩, i⟩
  · have l : ⋃₀ ((fun X => A ∩ X) '' F) ⊆ A ∩ ⋃₀ F := by
      rintro _ ⟨_, ⟨Y, hY, rfl⟩, hy, hz⟩
      exact ⟨hy, Y, hY, hz⟩
    intro p hp
    have j := reg_mono l hp
    exact ⟨(show reg A = A from ha).le (reg_mono inter_subset_left j),
      reg_mono inter_subset_right j⟩

/-- Ambient on atoms, and unchanged on the rest. -/
def atomProduct (C D : Set (Region U)) : Set (Region U) :=
  {X | X ∈ C ∧ diffuse D ∩ X ∈ D}

theorem atomProduct_includes (d : RegularSub U D) (i : D ⊆ C) :
    D ⊆ atomProduct C D :=
  fun _ hx => ⟨i hx, d.meet (diffuse_member d) hx⟩

theorem atomProduct_sub (c : RegularSub U C) (d : RegularSub U D) :
    RegularSub U (atomProduct C D) where
  regular := fun _ hx => c.regular hx.1
  neg {X} hx := by
    refine ⟨c.neg hx.1, ?_⟩
    rw [meet_neg_local (d.regular (diffuse_member d)) X]
    exact d.meet (diffuse_member d) (d.neg hx.2)
  join {F} h := by
    refine ⟨c.join (fun _ hx => (h hx).1), ?_⟩
    rw [meet_join_local (d.regular (diffuse_member d)) F]
    apply d.join
    rintro _ ⟨Y, hY, rfl⟩
    exact (h hY).2

theorem atomProduct_splits (d : RegularSub U D) (i : D ⊆ C) (hc : Atomless C) :
    Atomless (atomProduct C D) := by
  intro Y hy hn
  by_cases h : (diffuse D ∩ Y).Nonempty
  · obtain ⟨Z, hz, ne, l, k⟩ := split_diffuse d hy.2 inter_subset_left h
    exact ⟨Z, atomProduct_includes d i hz, ne, l.trans inter_subset_right,
      fun j => k (inter_subset_right.trans j)⟩
  · obtain ⟨Z, hz, ne, l⟩ := hc _ hy.1 hn
    have e : diffuse D ∩ Z = ∅ := not_nonempty_iff_eq_empty.mp
      (fun h' => h (h'.mono (inter_subset_inter (Subset.refl _) l.1)))
    exact ⟨Z, ⟨hz, by rw [e]; exact d.empty⟩, ne, l⟩

theorem ambient_splits (hu : ∀ s, Free (U s)) : Atomless (RO U) :=
  (ro_regular U).atomless hu (OrderIso.refl _)

theorem global_presentation (hu : ∀ s, Free (U s)) (hp : ∀ s, PPoint (U s))
    (d : RegularSub U D) :
    ∃ C : Set (Region U), RegularSub U C ∧ Atomless C ∧ D ⊆ C ∧
      (∀ X ∈ C, diffuse D ∩ X ∈ D) ∧
      ∃ V : System, (∀ s, Free (V s)) ∧ SourceClock U V ∧ Nonempty (C ≃o RO V) := by
  have h := atomProduct_sub (ro_regular U) d
  have k := atomProduct_splits d d.regular (ambient_splits hu)
  exact ⟨_, h, k, atomProduct_includes d d.regular, fun _ hx => hx.2,
    sources_increasing hu hp h k⟩

theorem local_rigidity (hc : Atomless C) (hs : Simple C)
    (c : RegularSub U C) (d : RegularSub U D) (i : D ⊆ C) :
    ∀ X ∈ C, diffuse D ∩ X ∈ D := by
  have e := hs _ (fun _ hx => hx.1) (atomProduct_sub c d) (atomProduct_splits d i hc)
  intro X hx
  exact (show X ∈ atomProduct C D by rwa [e]).2

end Stems

#print axioms Stems.diffuse_member
#print axioms Stems.diffuse_lower
#print axioms Stems.diffuse_excludes
#print axioms Stems.split_diffuse
#print axioms Stems.diffuse_all
#print axioms Stems.atom_decides
#print axioms Stems.meet_neg_local
#print axioms Stems.meet_join_local
#print axioms Stems.atomProduct_includes
#print axioms Stems.atomProduct_sub
#print axioms Stems.atomProduct_splits
#print axioms Stems.ambient_splits
#print axioms Stems.global_presentation
#print axioms Stems.local_rigidity
