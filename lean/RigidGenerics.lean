import Representation
import Regular

/-!
# Complete subalgebras of ultralaver completions

The final theorem quantifies over the original systems and atomless
complete subalgebras of their regular-open completions. There is no
assumption about a preexisting presentation of the subalgebra.
-/

namespace Stems

open Set

/-- A subalgebra of regular opens containing the arbitrary joins computed
in the ambient algebra. This includes the empty join. -/
structure RegularSub (U : System) (D : Set (Region U)) : Prop where
  regular : D ⊆ RO U
  neg : ∀ {A}, A ∈ D → negative A ∈ D
  join : ∀ {F : Set (Region U)}, F ⊆ D → reg (⋃₀ F) ∈ D

def Atomless {U : System} (D : Set (Region U)) : Prop :=
  ∀ A ∈ D, A.Nonempty → ∃ B ∈ D, B.Nonempty ∧ B ⊂ A

def pullback (U : System) (D : Set (Region U)) : Family :=
  {X | Cl U X ∧ liftSet U X ∈ D}

variable {U : System} {D : Set (Region U)} {C : Family} {X : Set Node}

theorem RegularSub.meet (h : RegularSub U D) {A B : Region U}
    (ha : A ∈ D) (hb : B ∈ D) : A ∩ B ∈ D := by
  have hi : {negative A, negative B} ⊆ D := by
    intro X hx
    rcases mem_insert_iff.mp hx with rfl | k
    · exact h.neg ha
    · rw [mem_singleton_iff.mp k]
      exact h.neg hb
  have h' := h.neg (h.join hi)
  rwa [sUnion_pair, de_morgan (h.regular ha) (h.regular hb)] at h'

theorem lift_iso (hu : ∀ s, Free (U s))
    (hc : ∀ X ∈ C, Cl U X) (hd : ∀ X ∈ C, liftSet U X ∈ D)
    (hs : ∀ A ∈ D, ∃ X ∈ C, liftSet U X = A) : Nonempty (C ≃o D) := by
  let f (X : C) : D := ⟨liftSet U X.val, hd _ X.property⟩
  have k (X Y : C) : f X ≤ f Y ↔ X ≤ Y :=
    ⟨fun i => lift_reflect hu (hc _ X.property).1 i, fun i => lift_mono i⟩
  have inj : Function.Injective f := by
    intro X Y e
    exact le_antisymm ((k _ _).mp (le_of_eq e)) ((k _ _).mp (le_of_eq e.symm))
  have onto : Function.Surjective f := by
    intro A
    obtain ⟨X, hx, e⟩ := hs _ A.property
    exact ⟨⟨X, hx⟩, Subtype.ext e⟩
  exact ⟨⟨Equiv.ofBijective f ⟨inj, onto⟩, fun {X Y} => k X Y⟩⟩

theorem completion_iso (hu : ∀ s, Free (U s)) : Nonempty (Algebra U ≃o RO U) :=
  lift_iso hu (fun _ h => h) (fun _ h => lift_regular hu h) (fun _ h => lift_onto hu h)

theorem pullback_iso (hu : ∀ s, Free (U s)) (h : RegularSub U D) :
    Nonempty (pullback U D ≃o D) := by
  refine lift_iso hu (fun _ k => k.1) (fun _ k => k.2) ?_
  intro A ha
  obtain ⟨X, hx, e⟩ := lift_onto hu (h.regular ha)
  exact ⟨X, ⟨hx, by rwa [e]⟩, e⟩

theorem pullback_complete (hu : ∀ s, Free (U s)) (h : RegularSub U D) :
    CompleteSub U (pullback U D) where
  cl k := k.1
  meet k j := ⟨k.1.inter j.1, by rw [lift_meet]; exact h.meet k.2 j.2⟩
  neg k := ⟨k.1.compl, by rw [lift_neg hu k.1.1]; exact h.neg k.2⟩
  join {F} i := by
    have hc : ∀ X ∈ F, Cl U X := fun _ k => (i k).1
    refine ⟨(Opened.sUnion (fun X k => (hc X k).1)).closure, ?_⟩
    rw [lift_join hu hc]
    apply h.join
    rintro _ ⟨X, hx, rfl⟩
    exact (i hx).2

theorem pullback_splits (hu : ∀ s, Free (U s)) (h : RegularSub U D) (hs : Atomless D) :
    Splits (pullback U D) := by
  rintro X ⟨hx, ha⟩ ⟨s, he⟩
  obtain ⟨p, _, i⟩ := trace_basis hu hx.1 he
  obtain ⟨B, hb, ⟨q, hq⟩, k⟩ := hs _ ha ⟨p, i⟩
  obtain ⟨Y, hy, rfl⟩ := lift_onto hu (h.regular hb)
  exact ⟨Y, ⟨hy, hb⟩, (trace_nonempty q).mono hq, lift_reflect hu hy.1 k.1,
    fun j => k.2 (lift_mono j)⟩

/-- Theorem 1.1(1). The isomorphism is an order isomorphism between the
complete Boolean algebras. It therefore preserves complements, arbitrary
meets and arbitrary joins. -/
theorem complete_subalgebra (hu : ∀ s, Free (U s)) (hp : ∀ s, PPoint (U s))
    (h : RegularSub U D) (hs : Atomless D) :
    ∃ V : System, (∀ s, Free (V s)) ∧ (∀ s, ∃ t, RK (V s) (U t)) ∧
      Nonempty (D ≃o RO V) := by
  obtain ⟨V, hv, hr, ⟨e⟩⟩ :=
    representation hu hp (pullback_complete hu h) (pullback_splits hu h hs)
  obtain ⟨f⟩ := pullback_iso hu h
  obtain ⟨g⟩ := completion_iso hv
  exact ⟨V, hv, hr, ⟨f.symm.trans (e.trans g)⟩⟩

end Stems

#print axioms Stems.RegularSub.meet
#print axioms Stems.lift_iso
#print axioms Stems.completion_iso
#print axioms Stems.pullback_iso
#print axioms Stems.pullback_complete
#print axioms Stems.pullback_splits
#print axioms Stems.complete_subalgebra
