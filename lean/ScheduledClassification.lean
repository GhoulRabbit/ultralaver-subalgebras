import Realization

/-!
# Which algebras occur inside a level system?

An arbitrary source system admits a stronger form of the representation
theorem. The depths of the source witnesses can be made strictly
increasing on every edge. For a level system the depth alone determines
the label. This gives the necessary schedule directly.
-/

namespace Stems

variable {U V : System} {L : Levels} {D : Set (Region U)}

theorem sources_increasing (hu : ∀ s, Free (U s)) (hp : ∀ s, PPoint (U s))
    (h : RegularSub U D) (hs : Atomless D) :
    ∃ V : System, (∀ s, Free (V s)) ∧ SourceClock U V ∧ Nonempty (D ≃o RO V) := by
  obtain ⟨V, hv, hr, ⟨e⟩⟩ :=
    clock_representation hu hp (pullback_complete hu h) (pullback_splits hu h hs)
  obtain ⟨f⟩ := pullback_iso hu h
  obtain ⟨g⟩ := completion_iso hv
  exact ⟨V, hv, hr, ⟨f.symm.trans (e.trans g)⟩⟩

theorem scheduled_necessary (hu : ∀ n, Free (L n)) (hp : ∀ n, PPoint (L n))
    {D : Set (Region (level L))} (h : RegularSub (level L) D) (hs : Atomless D) :
    ∃ V : System, (∀ s, Free (V s)) ∧ Scheduled L V ∧ Nonempty (D ≃o RO V) := by
  obtain ⟨V, hv, ⟨f, hf, hi⟩, e⟩ := sources_increasing (fun s => hu s.length)
    (fun s => hp s.length) h hs
  exact ⟨V, hv, ⟨fun s => (f s).length, hi, hf⟩, e⟩

theorem scheduled_sufficient (hu : ∀ n, Free (L n)) (hv : ∀ t, Free (V t))
    (hs : Scheduled L V) : Embeds (level L) V := by
  obtain ⟨R⟩ := hs.reader
  obtain ⟨F⟩ := R.as_map
  exact F.embeds (fun s => hu s.length) hv

/-- Theorem 6.2 for an arbitrary candidate order T. In particular the
left side starts with an abstract atomless complete subalgebra and no
choice of a tree representation for it. -/
theorem scheduled_classification (hu : ∀ n, Free (L n)) (hp : ∀ n, PPoint (L n))
    (T : Type*) [LE T] :
    (∃ D : Set (Region (level L)), RegularSub (level L) D ∧ Atomless D ∧ Nonempty (D ≃o T)) ↔
    (∃ V : System, (∀ s, Free (V s)) ∧ Scheduled L V ∧ Nonempty (RO V ≃o T)) := by
  constructor
  · rintro ⟨D, h, hs, ⟨f⟩⟩
    obtain ⟨V, hv, hk, ⟨g⟩⟩ := scheduled_necessary hu hp h hs
    exact ⟨V, hv, hk, ⟨g.symm.trans f⟩⟩
  · rintro ⟨V, hv, hk, ⟨f⟩⟩
    obtain ⟨D, h, hs, ⟨g⟩⟩ := scheduled_sufficient hu hv hk
    exact ⟨D, h, hs, ⟨g.trans f⟩⟩

end Stems

#print axioms Stems.sources_increasing
#print axioms Stems.scheduled_necessary
#print axioms Stems.scheduled_sufficient
#print axioms Stems.scheduled_classification
