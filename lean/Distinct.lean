import LevelClassification

/-!
# States for pairwise unrelated labels

A common nonprincipal RK image of two labels is forbidden. Two active
nodes then have different states. A stationary node would have two
incomparable descendants active at its own state.
-/

namespace Stems

open Set

def Shared (W Z : Ultrafilter ℕ) : Prop :=
  ∃ Q : Ultrafilter ℕ, Free Q ∧ RK Q W ∧ RK Q Z

def DistinctLabels (U : System) : Prop :=
  ∀ s t, Shared (U s) (U t) → s = t

def Separates (C : Family) : Prop :=
  ∀ s t : Node, (∀ X ∈ C, s ∈ X ↔ t ∈ X) → s = t

variable {U V : System} {C : Family} {s t : Node}

theorem Free.inj_map {α β : Type} {W : Ultrafilter α} (h : Free W) {f : α → β}
    (k : Function.Injective f) : Free (W.map f) := by
  intro b hb
  have he := Ultrafilter.mem_map.mp hb
  obtain ⟨a, ha⟩ := large_exists he
  apply h a
  refine large_mono he ?_
  intro t ht
  exact mem_singleton_iff.mpr (k ((show f t = b from ht).trans (show f a = b from ha).symm))

theorem Presentation.unique_active (P : Presentation U C) (hd : DistinctLabels U)
    (hs : Active U P.a s) (ht : Active U P.a t) (he : P.a s = P.a t) : s = t := by
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat Node
  let W := (P.w (P.a s)).map f
  apply hd
  refine ⟨W, (P.free (mem_range_self s)).inj_map hf, ?_, ?_⟩
  · refine ⟨f ∘ (fun i : ℕ => P.a (i :: s)), ?_⟩
    unfold W
    rw [← P.active hs, dist, Ultrafilter.map_map]
  · refine ⟨f ∘ (fun i : ℕ => P.a (i :: t)), ?_⟩
    unfold W
    rw [he, ← P.active ht, dist, Ultrafilter.map_map]

theorem Presentation.every_active (P : Presentation U C) (hu : ∀ s, Free (U s))
    (hd : DistinctLabels U) (s : Node) : Active U P.a s := by
  by_contra k
  have hs := stationary P.sub P.rep k
  have ex (i : ℕ) (hi : P.a (i :: s) = P.a s) :
      ∃ t : Node, i :: s <:+ t ∧ P.a t = P.a s ∧ Active U P.a t := by
    obtain ⟨t, h, he, ht⟩ := active_in_open P.sub P.split P.rep (cone_cl hu (i :: s)).1
      (s := i :: s) List.suffix_rfl
    exact ⟨t, h, he.trans hi, ht⟩
  obtain ⟨i, hi⟩ := large_exists hs
  obtain ⟨j, hj, ne⟩ := large_exists (large_inter hs (large_compl (hu s i)))
  obtain ⟨r, hr, er, kr⟩ := ex i hi
  obtain ⟨t, ht, et, kt⟩ := ex j hj
  obtain rfl := P.unique_active hd kr kt (er.trans et.symm)
  exact ne (mem_singleton_iff.mpr (child_unique ht hr))

theorem sub_separates (hu : ∀ s, Free (U s)) (hp : ∀ s, PPoint (U s))
    (hd : DistinctLabels U) (h : CompleteSub U C) (hs : Splits C) : Separates C := by
  obtain ⟨P⟩ := presentation h hs hp
  intro s t k
  refine P.unique_active hd (P.every_active hu hd s) (P.every_active hu hd t) ?_
  by_contra hn
  obtain ⟨X, hx, i, j⟩ := P.rep.apart (mem_range_self s) (mem_range_self t) hn
  exact j ((P.rep.same hx).mpr ((k _ hx).mp ((P.rep.same hx).mp i)))

theorem represents_id (hv : ∀ t, Free (V t)) : Represents (Algebra V) id := by
  refine ⟨fun _ => Iff.rfl, ?_⟩
  intro s t _ _ hn
  by_contra k
  apply hn
  apply separate_stems hv
  intro X hx
  constructor
  · intro hs
    by_contra ht
    exact k ⟨X, hx, hs, ht⟩
  · intro ht
    by_contra hs
    exact k ⟨_, (algebra_complete V).neg hx, hs, fun h => h ht⟩

end Stems

#print axioms Stems.Free.inj_map
#print axioms Stems.Presentation.unique_active
#print axioms Stems.Presentation.every_active
#print axioms Stems.sub_separates
#print axioms Stems.represents_id
