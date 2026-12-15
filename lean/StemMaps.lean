import Separation

/-!
# Stem points under an order isomorphism

An order isomorphism of clopen algebras acts on ultrafilter traces.
Countable separation produces a neighborhood of every target node on
which all source stem points map to actual target stem points.
-/

namespace Stems

open Set

variable {U V : System}

def cap {U : System} (X Y : Algebra U) : Algebra U :=
  ⟨X.val ∩ Y.val, (algebra_complete U).meet X.property Y.property⟩

def dual {U : System} (X : Algebra U) : Algebra U :=
  ⟨X.valᶜ, (algebra_complete U).neg X.property⟩

def emptyCl (U : System) : Algebra U := ⟨∅, (algebra_complete U).bot⟩
def wholeCl (U : System) : Algebra U := ⟨univ, (algebra_complete U).top⟩

def Matched (e : Algebra V ≃o Algebra U) (s t : Node) : Prop :=
  ∀ X : Algebra V, s ∈ (e X).val ↔ t ∈ X.val

variable {e : Algebra V ≃o Algebra U} {s t r v : Node}

theorem Matched.symm (h : Matched e s t) : Matched e.symm t s := by
  intro X
  have k := h (e.symm X)
  rw [e.apply_symm_apply] at k
  exact k.symm

theorem Matched.unique (hv : ∀ t, Free (V t)) (h : Matched e s t) (k : Matched e s v) :
    t = v :=
  separate_stems hv fun X hx => (h ⟨X, hx⟩).symm.trans (k ⟨X, hx⟩)

theorem Matched.injective (hu : ∀ s, Free (U s)) (h : Matched e s t) (k : Matched e r t) :
    s = r :=
  Matched.unique hu h.symm k.symm

theorem map_empty (e : Algebra V ≃o Algebra U) : e (emptyCl V) = emptyCl U :=
  le_antisymm (e.le_symm_apply.mp (empty_subset _)) (empty_subset _)

theorem map_whole (e : Algebra V ≃o Algebra U) : e (wholeCl V) = wholeCl U :=
  le_antisymm (subset_univ _) (e.symm_apply_le.mp (subset_univ _))

theorem map_cap (e : Algebra V ≃o Algebra U) (X Y : Algebra V) :
    e (cap X Y) = cap (e X) (e Y) := by
  apply le_antisymm
  · have k : e (cap X Y) ≤ e X := e.monotone (show cap X Y ≤ X from inter_subset_left)
    have j : e (cap X Y) ≤ e Y := e.monotone (show cap X Y ≤ Y from inter_subset_right)
    exact fun _ h => ⟨k h, j h⟩
  · apply e.symm_apply_le.mp
    exact fun _ h => ⟨e.symm_apply_le.mpr (show cap (e X) (e Y) ≤ e X from inter_subset_left) h,
      e.symm_apply_le.mpr (show cap (e X) (e Y) ≤ e Y from inter_subset_right) h⟩

theorem dual_sub (e : Algebra V ≃o Algebra U) (X : Algebra V) :
    e (dual X) ≤ dual (e X) := by
  have k : cap X (dual X) = emptyCl V := Subtype.ext (inter_compl_self X.val)
  have eq := congrArg e k
  rw [map_cap, map_empty] at eq
  intro s hs h
  have hn : s ∈ (cap (e X) (e (dual X))).val := ⟨h, hs⟩
  rw [eq] at hn
  exact hn

theorem map_dual (e : Algebra V ≃o Algebra U) (X : Algebra V) :
    e (dual X) = dual (e X) := by
  refine le_antisymm (dual_sub e X) (e.symm_apply_le.mp ?_)
  have k := dual_sub e.symm (e X)
  rwa [e.symm_apply_apply] at k

def neighborhood (e : Algebra V ≃o Algebra U) (s : Node) : Filter Node where
  sets := {B | ∃ X : Algebra V, s ∈ (e X).val ∧ X.val ⊆ B}
  univ_sets := ⟨wholeCl V, by rw [map_whole]; exact mem_univ _, subset_univ _⟩
  sets_of_superset := by
    rintro x y ⟨X, h, i⟩ j
    exact ⟨X, h, i.trans j⟩
  inter_sets := by
    rintro x y ⟨X, h, i⟩ ⟨Y, k, j⟩
    exact ⟨cap X Y, by rw [map_cap]; exact ⟨h, k⟩, inter_subset_inter i j⟩

theorem neighborhood_ne (e : Algebra V ≃o Algebra U) (s : Node) :
    (neighborhood e s).NeBot := by
  apply Filter.neBot_iff.mpr
  intro eq
  have k : ∅ ∈ neighborhood e s := by rw [eq]; exact Filter.mem_bot
  obtain ⟨X, hx, i⟩ := k
  have h : e X ≤ e (emptyCl V) := e.monotone i
  rw [map_empty] at h
  exact h hx

theorem extend (e : Algebra V ≃o Algebra U) (s : Node) :
    ∃ W : Ultrafilter Node, ∀ X : Algebra V, s ∈ (e X).val ↔ X.val ∈ W := by
  haveI := neighborhood_ne e s
  let W := Ultrafilter.of (neighborhood e s)
  have k (X : Algebra V) (h : s ∈ (e X).val) : X.val ∈ W :=
    Ultrafilter.of_le (neighborhood e s) (show X.val ∈ neighborhood e s from
      ⟨X, h, Subset.refl _⟩)
  refine ⟨W, fun X => ⟨k X, ?_⟩⟩
  intro h
  by_contra hn
  have hk := k (dual X) (by rw [map_dual]; exact hn)
  exact Ultrafilter.compl_mem_iff_not_mem.mp hk h

theorem good_domain (e : Algebra V ≃o Algebra U) (hv : ∀ s, Free (V s))
    (hw : ∀ s, WeakP (V s)) (t : Node) :
    ∃ Y : Algebra V, t ∈ Y.val ∧ ∀ s ∈ (e Y).val, ∃ v, Matched e s v := by
  classical
  choose F hf using extend e
  obtain ⟨Y, hy, ht, k⟩ := countable_separation hv hw F t
  refine ⟨⟨Y, hy⟩, ht, ?_⟩
  intro s hs
  obtain ⟨v, he⟩ := k s ((hf s ⟨Y, hy⟩).mp hs)
  exact ⟨v, fun X => (hf s X).trans (he X.val X.property)⟩

theorem some_match (e : Algebra V ≃o Algebra U) (hv : ∀ s, Free (V s))
    (hw : ∀ s, WeakP (V s)) : ∃ s t, Matched e s t := by
  obtain ⟨Y, hy, k⟩ := good_domain e hv hw []
  have h : (e Y).val.Nonempty := by
    by_contra hn
    have eq : e Y = emptyCl U := Subtype.ext (not_nonempty_iff_eq_empty.mp hn)
    rw [← map_empty e] at eq
    rw [e.injective eq] at hy
    exact hy
  obtain ⟨s, hs⟩ := h
  exact ⟨s, k s hs⟩

end Stems

#print axioms Stems.Matched.symm
#print axioms Stems.Matched.unique
#print axioms Stems.Matched.injective
#print axioms Stems.map_empty
#print axioms Stems.map_whole
#print axioms Stems.map_cap
#print axioms Stems.dual_sub
#print axioms Stems.map_dual
#print axioms Stems.neighborhood_ne
#print axioms Stems.extend
#print axioms Stems.good_domain
#print axioms Stems.some_match
