import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Data.Set.Countable
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Countable.Basic

/-!
# The clopen algebra of a system of ultrafilters

We write stems in reverse order, so the child with digit i is i :: s.
Every subset containing almost all children of each of its elements is
open. This definition gives direct access to arbitrary clopen joins.
-/

namespace Stems

open Set

abbrev Node := List ℕ
abbrev System := Node → Ultrafilter ℕ
abbrev Family := Set (Set Node)

variable {α β : Type} {W : Ultrafilter α} {A B : Set α}

def Free (W : Ultrafilter α) : Prop := ∀ a : α, {a} ∉ W

def PPoint (W : Ultrafilter α) : Prop :=
  ∀ u : ℕ → Set α, (∀ n, u n ∈ W) → ∃ A ∈ W, ∀ n, (A \ u n).Finite

def RK (V : Ultrafilter β) (W : Ultrafilter α) : Prop :=
  ∃ f : α → β, W.map f = V

theorem large_mono (h : A ∈ W) (i : A ⊆ B) : B ∈ W :=
  Filter.mem_of_superset (f := (W : Filter α)) h i

theorem large_inter (h : A ∈ W) (k : B ∈ W) : A ∩ B ∈ W :=
  Filter.inter_mem (f := (W : Filter α)) h k

theorem large_all (W : Ultrafilter α) : (univ : Set α) ∈ W :=
  Filter.univ_mem (f := (W : Filter α))

theorem large_exists (h : A ∈ W) : A.Nonempty :=
  Filter.nonempty_of_mem (f := (W : Filter α)) h

theorem large_compl (h : A ∉ W) : Aᶜ ∈ W := Ultrafilter.compl_mem_iff_not_mem.mpr h

theorem large_image (f : α → β) (h : A ∈ W) : f '' A ∈ W.map f :=
  Ultrafilter.mem_map.mpr (large_mono h (subset_preimage_image f _))

theorem large_singleton {a : α} (h : {a} ∈ W) : A ∈ W ↔ a ∈ A := by
  constructor
  · intro k
    obtain ⟨x, hx, hx'⟩ := large_exists (large_inter h k)
    exact mem_singleton_iff.mp hx ▸ hx'
  · intro k
    exact large_mono h (singleton_subset_iff.mpr k)

theorem Free.infinite (hw : Free W) (ha : A ∈ W) : A.Infinite := by
  intro hf
  induction A, hf using Set.Finite.induction_on with
  | empty => exact not_nonempty_empty (large_exists ha)
  | @insert a s _ _ ih =>
    refine ih (large_mono (large_inter ha (large_compl (hw a))) ?_)
    rintro x ⟨h, k⟩
    exact (mem_insert_iff.mp h).resolve_left (fun e => k (mem_singleton_iff.mpr e))

theorem PPoint.map (hw : PPoint W) (f : α → β) : PPoint (W.map f) := by
  intro u hu
  obtain ⟨D, hd, hfd⟩ := hw (fun n => f ⁻¹' u n) (fun n => Ultrafilter.mem_map.mp (hu n))
  refine ⟨_, large_image f hd, fun n => ((hfd n).image f).subset ?_⟩
  rintro _ ⟨⟨x, hx, rfl⟩, k⟩
  exact ⟨x, ⟨hx, k⟩, rfl⟩

theorem PPoint.countable (hw : PPoint W) [Countable β] (u : β → Set α) (hu : ∀ b, u b ∈ W) :
    ∃ D ∈ W, ∀ b, (D \ u b).Finite := by
  classical
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat β
  let v (n : ℕ) : Set α := if h : ∃ b, f b = n then u h.choose else univ
  have hv (n : ℕ) : v n ∈ W := by
    unfold v
    split
    · exact hu _
    · exact large_all _
  obtain ⟨D, hd, k⟩ := hw v hv
  refine ⟨D, hd, fun b => ?_⟩
  have h : ∃ b', f b' = f b := ⟨b, rfl⟩
  simpa only [v, dif_pos h, hf h.choose_spec] using k (f b)

variable {U : System} {X Y : Set Node}

def Opened (U : System) (X : Set Node) : Prop :=
  ∀ s ∈ X, {i : ℕ | i :: s ∈ X} ∈ U s

def Cl (U : System) (X : Set Node) : Prop := Opened U X ∧ Opened U Xᶜ

def Algebra (U : System) : Family := {X | Cl U X}

theorem cl_iff : Cl U X ↔ ∀ s, s ∈ X ↔ {i : ℕ | i :: s ∈ X} ∈ U s := by
  constructor
  · intro h s
    refine ⟨h.1 s, fun hs => ?_⟩
    by_contra k
    exact Ultrafilter.compl_mem_iff_not_mem.mp (h.2 s k) hs
  · intro h
    exact ⟨fun s => (h s).mp, fun s k => large_compl (mt (h s).mpr k)⟩

theorem Opened.inter (h : Opened U X) (k : Opened U Y) : Opened U (X ∩ Y) :=
  fun s hs => large_inter (h s hs.1) (k s hs.2)

theorem Opened.sUnion {F : Family} (h : ∀ Z ∈ F, Opened U Z) : Opened U (⋃₀ F) := by
  intro s hs
  obtain ⟨Z, hz, k⟩ := mem_sUnion.mp hs
  exact large_mono (h Z hz s k) fun _ hi => mem_sUnion.mpr ⟨_, hz, hi⟩

theorem Cl.compl (h : Cl U X) : Cl U Xᶜ := ⟨h.2, by rw [compl_compl]; exact h.1⟩

theorem Cl.inter (h : Cl U X) (k : Cl U Y) : Cl U (X ∩ Y) := by
  refine ⟨h.1.inter k.1, ?_⟩
  intro s hs
  by_cases hx : s ∈ X
  · exact large_mono (k.2 s (fun hy => hs ⟨hx, hy⟩)) fun _ hi h' => hi h'.2
  · exact large_mono (h.2 s hx) fun _ hi h' => hi h'.1

def inside (U : System) (X : Set Node) : Set Node := ⋃₀ {Y | Opened U Y ∧ Y ⊆ X}

def close (U : System) (X : Set Node) : Set Node := (inside U Xᶜ)ᶜ

theorem inside_open : Opened U (inside U X) := Opened.sUnion fun _ h => h.1

theorem inside_sub : inside U X ⊆ X := by
  intro _ h
  obtain ⟨_, ⟨_, i⟩, k⟩ := mem_sUnion.mp h
  exact i k

theorem Opened.le_inside (h : Opened U X) (i : X ⊆ Y) : X ⊆ inside U Y :=
  fun _ k => mem_sUnion.mpr ⟨_, ⟨h, i⟩, k⟩

theorem le_close : X ⊆ close U X := fun _ k hi => inside_sub hi k

theorem Opened.avoid (h : Opened U Y) (k : ∀ s ∈ Y, s ∉ X) :
    ∀ s ∈ Y, s ∉ close U X := fun _ hy hx => hx (h.le_inside (fun _ => k _) hy)

theorem Cl.close_sub (h : Cl U Y) (i : X ⊆ Y) : close U X ⊆ Y := by
  intro s hs
  by_contra k
  exact hs (h.2.le_inside (compl_subset_compl.mpr i) k)

theorem Opened.closure (h : Opened U X) : Cl U (close U X) := by
  refine Cl.compl ?_
  refine ⟨inside_open, ?_⟩
  intro s hs
  by_contra hh
  have hl : {i : ℕ | i :: s ∈ inside U Xᶜ} ∈ U s := by
    by_contra k
    exact hh (large_compl k)
  have hn : s ∉ X := by
    intro k
    obtain ⟨_, hi, hk⟩ := large_exists (large_inter hl (h s k))
    exact inside_sub hi hk
  have ho : Opened U (insert s (inside U Xᶜ)) := by
    intro t ht
    rcases mem_insert_iff.mp ht with rfl | ht
    · exact large_mono hl fun _ hi => mem_insert_of_mem _ hi
    · exact large_mono (inside_open t ht) fun _ hi => mem_insert_of_mem _ hi
  exact hs (ho.le_inside (insert_subset hn inside_sub) (mem_insert _ _))

structure CompleteSub (U : System) (C : Family) : Prop where
  cl : ∀ {X}, X ∈ C → Cl U X
  meet : ∀ {X Y}, X ∈ C → Y ∈ C → X ∩ Y ∈ C
  neg : ∀ {X}, X ∈ C → Xᶜ ∈ C
  join : ∀ {F : Family}, F ⊆ C → close U (⋃₀ F) ∈ C

def Splits (C : Family) : Prop :=
  ∀ X ∈ C, X.Nonempty → ∃ Y ∈ C, Y.Nonempty ∧ Y ⊂ X

variable {C : Family}

theorem algebra_complete (U : System) : CompleteSub U (Algebra U) where
  cl h := h
  meet h k := Cl.inter h k
  neg h := Cl.compl h
  join i := (Opened.sUnion (fun _ h => (show Cl U _ from i h).1)).closure

theorem CompleteSub.bot (h : CompleteSub U C) : ∅ ∈ C := by
  have hh := h.join (empty_subset C)
  rw [sUnion_empty] at hh
  have h0 : close U ∅ = ∅ := by
    apply Subset.antisymm _ (empty_subset _)
    intro s hs
    have ho : Opened U (∅ : Set Node)ᶜ := fun t _ => large_mono (large_all (U t)) fun _ _ h => h
    exact hs (ho.le_inside (Subset.refl _) (show s ∈ (∅ : Set Node)ᶜ from id))
  rwa [h0] at hh

theorem CompleteSub.top (h : CompleteSub U C) : univ ∈ C := by
  simpa using h.neg h.bot

def proj (U : System) (C : Family) (X : Set Node) : Set Node :=
  (close U (⋃₀ {Y | Y ∈ C ∧ Y ⊆ Xᶜ}))ᶜ

theorem CompleteSub.proj_mem (h : CompleteSub U C) (X : Set Node) : proj U C X ∈ C :=
  h.neg (h.join fun _ k => k.1)

theorem Opened.le_proj (h : Opened U X) (C : Family) : X ⊆ proj U C X := by
  intro s hs
  apply h.avoid _ s hs
  intro t ht k
  obtain ⟨_, ⟨_, i⟩, he⟩ := mem_sUnion.mp k
  exact i he ht

theorem CompleteSub.proj_sub (h : CompleteSub U C) (k : Y ∈ C) (i : X ⊆ Y) :
    proj U C X ⊆ Y := by
  intro s hs
  by_contra q
  exact hs (le_close (mem_sUnion.mpr ⟨_, ⟨h.neg k, compl_subset_compl.mpr i⟩, q⟩))

end Stems

#print axioms Stems.large_mono
#print axioms Stems.large_inter
#print axioms Stems.large_all
#print axioms Stems.large_exists
#print axioms Stems.large_compl
#print axioms Stems.large_image
#print axioms Stems.large_singleton
#print axioms Stems.Free.infinite
#print axioms Stems.PPoint.map
#print axioms Stems.PPoint.countable
#print axioms Stems.cl_iff
#print axioms Stems.Opened.inter
#print axioms Stems.Opened.sUnion
#print axioms Stems.Cl.compl
#print axioms Stems.Cl.inter
#print axioms Stems.inside_open
#print axioms Stems.inside_sub
#print axioms Stems.Opened.le_inside
#print axioms Stems.le_close
#print axioms Stems.Opened.avoid
#print axioms Stems.Cl.close_sub
#print axioms Stems.Opened.closure
#print axioms Stems.algebra_complete
#print axioms Stems.CompleteSub.bot
#print axioms Stems.CompleteSub.top
#print axioms Stems.CompleteSub.proj_mem
#print axioms Stems.Opened.le_proj
#print axioms Stems.CompleteSub.proj_sub
