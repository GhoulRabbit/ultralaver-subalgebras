import Distinct

/-!
# A countable dense domain of stem pairs for a complete subalgebra

Suppose the subalgebra admits a presentation by another system. The
inverse image of a clopen is a clopen of the source. At enough points
this inverse image is evaluation at an actual target stem, by the
countable separation theorem. The paired source stems meet every
nonempty open set.
-/

namespace Stems

open Set

structure Projection (U V : System) (C : Family) where
  sub : CompleteSub U C
  e : Algebra V ≃o C

namespace Projection

variable {U V : System} {C : Family} (P : Projection U V C)

def pair (s t : Node) : Prop := ∀ X : Algebra V, s ∈ (P.e X).val ↔ t ∈ X.val

theorem unique (hv : ∀ t, Free (V t)) {s t v} (h : P.pair s t) (k : P.pair s v) : t = v :=
  separate_stems hv fun X hx => (h ⟨X, hx⟩).symm.trans (k ⟨X, hx⟩)

theorem inj (hc : Separates C) {s r t} (h : P.pair s t) (k : P.pair r t) : s = r := by
  apply hc s r
  intro X hx
  obtain ⟨Y, he⟩ := P.e.surjective ⟨X, hx⟩
  have f : (P.e Y).val = X := congrArg Subtype.val he
  rw [← f]
  exact (h Y).trans (k Y).symm

theorem empty : (P.e (emptyCl V)).val = ∅ := by
  have k : P.e (emptyCl V) ≤ ⟨∅, P.sub.bot⟩ := P.e.le_symm_apply.mp (empty_subset _)
  exact Set.Subset.antisymm k (empty_subset _)

theorem whole : (P.e (wholeCl V)).val = univ := by
  have k : (⟨univ, P.sub.top⟩ : C) ≤ P.e (wholeCl V) := P.e.symm_apply_le.mp (subset_univ _)
  exact Set.Subset.antisymm (subset_univ _) k

theorem inter (X Y : Algebra V) :
    (P.e (cap X Y)).val = (P.e X).val ∩ (P.e Y).val := by
  let B : C := ⟨_, P.sub.meet (P.e X).property (P.e Y).property⟩
  apply Set.Subset.antisymm
  · have k : P.e (cap X Y) ≤ P.e X := P.e.monotone (show cap X Y ≤ X from inter_subset_left)
    have j : P.e (cap X Y) ≤ P.e Y := P.e.monotone (show cap X Y ≤ Y from inter_subset_right)
    exact fun _ h => ⟨k h, j h⟩
  · change B ≤ P.e (cap X Y)
    apply P.e.symm_apply_le.mp
    exact fun _ h => ⟨P.e.symm_apply_le.mpr (show B ≤ P.e X from inter_subset_left) h,
      P.e.symm_apply_le.mpr (show B ≤ P.e Y from inter_subset_right) h⟩

def neighborhoods (s : Node) : Filter Node where
  sets := {B | ∃ X : Algebra V, s ∈ (P.e X).val ∧ X.val ⊆ B}
  univ_sets := ⟨wholeCl V, by rw [P.whole]; exact mem_univ _, subset_univ _⟩
  sets_of_superset := by
    rintro x y ⟨X, h, i⟩ j
    exact ⟨X, h, i.trans j⟩
  inter_sets := by
    rintro x y ⟨X, h, i⟩ ⟨Y, k, j⟩
    exact ⟨cap X Y, by rw [P.inter]; exact ⟨h, k⟩, inter_subset_inter i j⟩

theorem proper (s : Node) : (P.neighborhoods s).NeBot := by
  apply Filter.neBot_iff.mpr
  intro e
  have k : ∅ ∈ P.neighborhoods s := by rw [e]; exact Filter.mem_bot
  obtain ⟨X, hx, i⟩ := k
  have h : s ∈ (P.e (emptyCl V)).val := P.e.monotone (show X ≤ emptyCl V from i) hx
  rw [P.empty] at h
  exact h

theorem extend (s : Node) :
    ∃ W : Ultrafilter Node, ∀ X : Algebra V, s ∈ (P.e X).val ↔ X.val ∈ W := by
  haveI := P.proper s
  let W := Ultrafilter.of (P.neighborhoods s)
  have k (X : Algebra V) (h : s ∈ (P.e X).val) : X.val ∈ W :=
    Ultrafilter.of_le (P.neighborhoods s) (show X.val ∈ P.neighborhoods s from
      ⟨X, h, Subset.refl _⟩)
  refine ⟨W, fun X => ⟨k X, ?_⟩⟩
  intro h
  by_contra hn
  let N : C := ⟨_, P.sub.neg (P.e X).property⟩
  let Y := P.e.symm N
  have e : P.e Y = N := P.e.apply_symm_apply N
  have hY := k Y (by rw [e]; exact hn)
  have i : P.e (cap X Y) ≤ P.e (emptyCl V) := by
    change (P.e (cap X Y)).val ⊆ (P.e (emptyCl V)).val
    rw [P.inter, P.empty, e]
    exact fun _ ht => (ht.2 ht.1).elim
  obtain ⟨t, ht⟩ := large_exists (large_inter h hY)
  exact P.e.le_iff_le.mp i (show t ∈ (cap X Y).val from ht)

theorem patch (hv : ∀ t, Free (V t)) (hq : ∀ t, WeakP (V t)) (t : Node) :
    ∃ Y : Algebra V, t ∈ Y.val ∧ ∀ s ∈ (P.e Y).val, ∃ v, P.pair s v := by
  classical
  choose F hf using P.extend
  obtain ⟨Y, hy, ht, k⟩ := countable_separation hv hq F t
  refine ⟨⟨Y, hy⟩, ht, ?_⟩
  intro s hs
  obtain ⟨v, he⟩ := k s ((hf s ⟨Y, hy⟩).mp hs)
  exact ⟨v, fun X => (hf s X).trans (he X.val X.property)⟩

theorem dense (hv : ∀ t, Free (V t)) (hq : ∀ t, WeakP (V t))
    {A : Set Node} (ho : Opened U A) (ha : A.Nonempty) :
    ∃ s ∈ A, ∃ t, P.pair s t := by
  let B : C := ⟨_, P.sub.proj_mem A⟩
  let X := P.e.symm B
  have he : P.e X = B := P.e.apply_symm_apply _
  have hx : X.val.Nonempty := by
    by_contra hn
    have e : X = emptyCl V := Subtype.ext (not_nonempty_iff_eq_empty.mp hn)
    rw [e] at he
    obtain ⟨s, hs⟩ := ha
    have k : s ∈ B.val := ho.le_proj C hs
    rw [← he, P.empty] at k
    exact k
  obtain ⟨t, ht⟩ := hx
  obtain ⟨Y, hy, k⟩ := P.patch hv hq t
  by_contra hn
  have i : A ⊆ (P.e Y).valᶜ := fun s hs hj => hn ⟨s, hs, k s hj⟩
  have j : B.val ⊆ (P.e Y).valᶜ := P.sub.proj_sub (P.sub.neg (P.e Y).property) i
  have le : P.e (cap X Y) ≤ P.e (emptyCl V) := by
    change (P.e (cap X Y)).val ⊆ (P.e (emptyCl V)).val
    rw [P.inter, he, P.empty]
    exact fun _ hk => (j hk.1 hk.2).elim
  exact P.e.le_iff_le.mp le (show t ∈ (cap X Y).val from ⟨ht, hy⟩)

end Projection

end Stems

#print axioms Stems.Projection.unique
#print axioms Stems.Projection.inj
#print axioms Stems.Projection.empty
#print axioms Stems.Projection.whole
#print axioms Stems.Projection.inter
#print axioms Stems.Projection.proper
#print axioms Stems.Projection.extend
#print axioms Stems.Projection.patch
#print axioms Stems.Projection.dense
