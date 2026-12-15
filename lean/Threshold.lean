import Visits

/-!
# The algebraic threshold for simple subalgebras

A finite cover by near-coherence classes rules out simplicity for every
system of free labels. For P-points the representation theorem transfers
this obstruction to all atomless complete subalgebras. A level system
meeting infinitely many classes admits an embedding of a simple system.
-/

namespace Stems

open Set

variable {U : System} {L : Levels} {W : Ultrafilter ℕ} {H : Set Node}

theorem common_on_stems (hw : Free W) (h : ∀ s ∈ H, Near W (U s)) :
    ∃ Q : Ultrafilter ℕ, Free Q ∧ ∀ s ∈ H, RK Q (U s) := by
  classical
  obtain ⟨e, he⟩ := (countable_univ (α := Node)).exists_eq_range ⟨[], mem_univ _⟩
  let Z (n : ℕ) := if e n ∈ H then U (e n) else W
  have k (n) : Near W (Z n) := by
    unfold Z
    split
    · exact h _ ‹_›
    · exact Near.refl _
  obtain ⟨Q, hq, f⟩ := common_image hw Z k
  refine ⟨Q, hq, ?_⟩
  intro s hs
  have j : s ∈ range e := he ▸ mem_univ _
  obtain ⟨n, rfl⟩ := j
  obtain ⟨g, _, k⟩ := f n
  rw [show Z n = U (e n) from if_pos hs] at k
  exact ⟨g, k⟩

def FiniteCover (U : System) : Prop :=
  ∃ L : Levels, (∀ n, Free (L n)) ∧ ∃ k, ∀ s, ∃ i ≤ k, Near (L i) (U s)

theorem finite_not_simple (hu : ∀ s, Free (U s)) (h : FiniteCover U) : ¬Simple (RO U) := by
  classical
  obtain ⟨L, hl, k, he⟩ := h
  choose c hc using he
  have ho : Opened U univ := (show Cl U univ from (algebra_complete U).top).1
  obtain ⟨n, _, X, _, hx, ⟨r, hr⟩, hd⟩ := dense_color c k ho ⟨[], mem_univ _⟩
    (fun s _ => (hc s).1)
  obtain ⟨p, hp, i⟩ := trace_basis hu hx hr
  let H := {s | c s = n}
  have hj (s) (hs : s ∈ H) : Near (L n) (U s) := by
    rw [← show c s = n from hs]
    exact (hc s).2
  obtain ⟨W, hw, hf⟩ := common_on_stems (hl n) hj
  have hv : Visits U (trace p) H := fun A j => hd A (j.trans i)
  exact fun hs => proper_factor hu hw (trace_cl hu p) ⟨r, hp⟩ hv hf ((simple_trace_iff hu).mpr hs)

theorem finite_inherited (hu : ∀ s, Free (U s)) (hp : ∀ s, PPoint (U s))
    (h : FiniteCover U) : ¬ContainsSimple U := by
  rintro ⟨D, hd, hn, hs⟩
  obtain ⟨V, hv, k, ⟨e⟩⟩ := complete_subalgebra hu hp hd hn
  obtain ⟨L, hl, m, hi⟩ := h
  have h' : FiniteCover V := by
    refine ⟨L, hl, m, ?_⟩
    intro s
    obtain ⟨t, ht⟩ := k s
    obtain ⟨i, h₁, h₂⟩ := hi t
    exact ⟨i, h₁, Near.via (hu t) h₂.symm (image_near (hp t) (hv s) ht)⟩
  exact finite_not_simple hv h' (simple_of_iso (ro_regular V) hd e.symm hs)

theorem not_many_cover (hu : ∀ n, Free (L n)) (h : ¬ManyClasses L) :
    FiniteCover (level L) := by
  unfold ManyClasses at h
  obtain ⟨m, k⟩ := not_forall.mp h
  refine ⟨L, hu, m, ?_⟩
  intro s
  by_contra hn
  exact k ⟨s.length, fun i j e => hn ⟨i, j, e⟩⟩

/-- The equivalence between (a) and (b) of Theorem 1.1(3). -/
theorem simple_threshold (hu : ∀ n, Free (L n)) (hp : ∀ n, PPoint (L n)) :
    ManyClasses L ↔ ContainsSimple (level L) := by
  refine ⟨contains_of_many hu hp, ?_⟩
  intro h
  by_contra hn
  exact finite_inherited (fun s => hu s.length) (fun s => hp s.length) (not_many_cover hu hn) h

end Stems

#print axioms Stems.common_on_stems
#print axioms Stems.finite_not_simple
#print axioms Stems.finite_inherited
#print axioms Stems.not_many_cover
#print axioms Stems.simple_threshold
