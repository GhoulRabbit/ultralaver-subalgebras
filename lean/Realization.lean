import Schedule

/-!
# Realizing an open surjection as a complete embedding

Openness of the map gives the difficult inclusion for inverse images of
closures. Hence clopen pullbacks form a complete subalgebra. The proof
keeps track of the ambient joins before returning to regular opens.
-/

namespace Stems

open Set

variable {U V : System} {C : Family} {X Y : Set Node}

theorem algebra_splits (hu : ∀ s, Free (U s)) : Splits (Algebra U) := by
  rintro X hx ⟨r, hr⟩
  have ho := (show Cl U X from hx).1
  obtain ⟨i, hi⟩ := large_exists (ho r hr)
  let p : Cond U := ⟨_, full_condition ho (r := i :: r) hi⟩
  have hs : AtStem U p.val (i :: r) := full_stem ho hi
  refine ⟨trace p, trace_cl hu p, trace_nonempty p, ?_, ?_⟩
  · intro t ht
    obtain ⟨s, h, k⟩ := ht.1
    exact (h.between k (trace_beyond hu hs ht)).mem hi
  · intro k
    exact Nat.not_succ_le_self r.length (trace_beyond hu hs (k hr)).length_le

namespace OpenMap

variable (F : OpenMap U V)

theorem reflect (h : F.f ⁻¹' X ⊆ F.f ⁻¹' Y) : X ⊆ Y := by
  intro t ht
  obtain ⟨s, rfl⟩ := F.onto t
  exact h (show s ∈ F.f ⁻¹' X from ht)

theorem pull_cl (h : Cl V X) : Cl U (F.f ⁻¹' X) :=
  ⟨F.pull h.1, F.pull h.2⟩

theorem pull_close (h : Opened V X) :
    F.f ⁻¹' close V X = close U (F.f ⁻¹' X) := by
  apply Set.Subset.antisymm
  · intro s hs hn
    have k : F.f '' inside U (F.f ⁻¹' X)ᶜ ⊆ Xᶜ := by
      rintro _ ⟨t, ht, rfl⟩
      exact (show t ∈ (F.f ⁻¹' X)ᶜ from inside_sub ht)
    exact hs ((F.push inside_open).le_inside k ⟨s, hn, rfl⟩)
  · exact (F.pull_cl h.closure).close_sub (preimage_mono le_close)

def sub : Family := {A | ∃ X, Cl V X ∧ F.f ⁻¹' X = A}

theorem sub_complete : CompleteSub U F.sub where
  cl := by
    rintro _ ⟨X, hx, rfl⟩
    exact F.pull_cl hx
  meet := by
    rintro _ _ ⟨X, hx, rfl⟩ ⟨Y, hy, rfl⟩
    exact ⟨_, hx.inter hy, rfl⟩
  neg := by
    rintro _ ⟨X, hx, rfl⟩
    exact ⟨_, hx.compl, rfl⟩
  join {B} h := by
    let M : Family := {X | Cl V X ∧ F.f ⁻¹' X ∈ B}
    have ho : Opened V (⋃₀ M) := Opened.sUnion fun _ k => k.1.1
    have e : F.f ⁻¹' (⋃₀ M) = ⋃₀ B := by
      ext s
      constructor
      · intro k
        obtain ⟨X, hx, ht⟩ := mem_sUnion.mp k
        exact mem_sUnion.mpr ⟨_, hx.2, ht⟩
      · intro k
        obtain ⟨Y, hy, ht⟩ := mem_sUnion.mp k
        obtain ⟨X, hx, rfl⟩ := h hy
        exact mem_sUnion.mpr ⟨X, ⟨hx, hy⟩, ht⟩
    exact ⟨_, ho.closure, by rw [F.pull_close ho, e]⟩

theorem sub_splits (hv : ∀ s, Free (V s)) : Splits F.sub := by
  rintro _ ⟨X, hx, rfl⟩ ⟨s, hs⟩
  obtain ⟨Y, hy, ⟨t, ht⟩, i⟩ := algebra_splits hv X hx ⟨F.f s, hs⟩
  obtain ⟨r, rfl⟩ := F.onto t
  exact ⟨_, ⟨Y, hy, rfl⟩, ⟨r, ht⟩, preimage_mono i.1, fun k => i.2 (F.reflect k)⟩

theorem sub_iso : Nonempty (Algebra V ≃o F.sub) := by
  let f (X : Algebra V) : F.sub := ⟨F.f ⁻¹' X.val, X.val, X.property, rfl⟩
  have k (X Y : Algebra V) : f X ≤ f Y ↔ X ≤ Y := ⟨F.reflect, preimage_mono⟩
  have inj : Function.Injective f := by
    intro X Y e
    exact le_antisymm ((k _ _).mp (le_of_eq e)) ((k _ _).mp (le_of_eq e.symm))
  have onto : Function.Surjective f := by
    rintro ⟨_, X, hx, rfl⟩
    exact ⟨⟨X, hx⟩, rfl⟩
  exact ⟨⟨Equiv.ofBijective f ⟨inj, onto⟩, fun {X Y} => k X Y⟩⟩

end OpenMap

theorem sub_regular (hu : ∀ s, Free (U s)) (h : CompleteSub U C) :
    RegularSub U (liftSet U '' C) where
  regular := by
    rintro _ ⟨X, hx, rfl⟩
    exact lift_regular hu (h.cl hx)
  neg := by
    rintro _ ⟨X, hx, rfl⟩
    exact ⟨_, h.neg hx, lift_neg hu (h.cl hx).1⟩
  join {B} k := by
    let M : Family := {X ∈ C | liftSet U X ∈ B}
    have i : M ⊆ C := fun _ j => j.1
    have e : liftSet U '' M = B := by
      ext A
      constructor
      · rintro ⟨X, hx, rfl⟩
        exact hx.2
      · intro ha
        obtain ⟨X, hx, rfl⟩ := k ha
        exact ⟨_, ⟨hx, ha⟩, rfl⟩
    refine ⟨_, h.join i, ?_⟩
    rw [lift_join hu (fun _ j => h.cl (i j)), e]

theorem sub_atomless (hu : ∀ s, Free (U s)) (h : CompleteSub U C) (hs : Splits C) :
    Atomless (liftSet U '' C) := by
  rintro _ ⟨X, hx, rfl⟩ ⟨p, hp⟩
  obtain ⟨Y, hy, ⟨t, ht⟩, i⟩ := hs X hx ((trace_nonempty p).mono hp)
  obtain ⟨q, _, j⟩ := trace_basis hu (h.cl hy).1 ht
  exact ⟨_, ⟨Y, hy, rfl⟩, ⟨q, j⟩, lift_mono i.1, fun k => i.2 (lift_reflect hu (h.cl hx).1 k)⟩

def Embeds (U V : System) : Prop :=
  ∃ D : Set (Region U), RegularSub U D ∧ Atomless D ∧ Nonempty (D ≃o RO V)

theorem OpenMap.embeds (hu : ∀ s, Free (U s)) (hv : ∀ s, Free (V s))
    (F : OpenMap U V) : Embeds U V := by
  have h := F.sub_complete
  obtain ⟨e⟩ := lift_iso (C := F.sub) (D := liftSet U '' F.sub) hu
    (fun _ k => h.cl k) (fun X k => ⟨X, k, rfl⟩) (fun _ k => k)
  obtain ⟨g⟩ := F.sub_iso
  obtain ⟨f⟩ := completion_iso hv
  exact ⟨_, sub_regular hu h, sub_atomless hu h (F.sub_splits hv),
    ⟨e.symm.trans (g.symm.trans f)⟩⟩

end Stems

#print axioms Stems.algebra_splits
#print axioms Stems.OpenMap.reflect
#print axioms Stems.OpenMap.pull_cl
#print axioms Stems.OpenMap.pull_close
#print axioms Stems.OpenMap.sub_complete
#print axioms Stems.OpenMap.sub_splits
#print axioms Stems.OpenMap.sub_iso
#print axioms Stems.sub_regular
#print axioms Stems.sub_atomless
#print axioms Stems.OpenMap.embeds
