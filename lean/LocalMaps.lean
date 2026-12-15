import CommonImage

/-!
# A local open map with a collision yields a proper subalgebra

We restrict the inverse-image requirement to a nonempty clopen patch.
The complement of the patch is unrestricted. Distinct target points
in every nonempty open image guarantee splitting. A collision inside
the patch witnesses properness.
-/

namespace Stems

open Set

structure LocalMap (U V : System) (T : Set Node) where
  cl : Cl U T
  f : Node → Node
  pull : ∀ {X}, Opened V X → Opened U (T ∩ f ⁻¹' X)
  push : ∀ {A}, A ⊆ T → Opened U A → Opened V (f '' A)

namespace LocalMap

variable {U V W : System} {T : Set Node} (F : LocalMap U V T)

def thenMap (G : OpenMap V W) : LocalMap U W T where
  cl := F.cl
  f := G.f ∘ F.f
  pull h := F.pull (G.pull h)
  push i h := by simpa only [image_image] using G.push (F.push i h)

def agree (X Y : Set Node) : Prop := ∀ s ∈ T, s ∈ X ↔ F.f s ∈ Y

def carrier : Family := {X | Cl U X ∧ ∃ Y, Cl V Y ∧ F.agree X Y}

theorem agree_close {X Y : Set Node} (h : F.agree X Y) :
    F.agree (close U X) (close V Y) := by
  intro s hs
  constructor
  · intro k hn
    have ho := F.pull (inside_open (U := V) (X := Yᶜ))
    refine ho.avoid ?_ s ⟨hs, hn⟩ k
    rintro t ⟨ht, he⟩ hj
    have hm : F.f t ∈ inside V Yᶜ := he
    exact inside_sub hm ((h _ ht).mp hj)
  · intro k hn
    have ho := F.push inter_subset_left (F.cl.1.inter (inside_open (U := U) (X := Xᶜ)))
    refine ho.avoid ?_ _ ⟨s, ⟨hs, hn⟩, rfl⟩ k
    rintro _ ⟨t, ⟨ht, he⟩, rfl⟩ hj
    exact inside_sub he ((h _ ht).mpr hj)

theorem complete : CompleteSub U F.carrier where
  cl k := k.1
  meet := by
    rintro X Y ⟨hx, A, ha, i⟩ ⟨hy, B, hb, j⟩
    exact ⟨hx.inter hy, _, ha.inter hb, fun s hs => and_congr (i s hs) (j s hs)⟩
  neg := by
    rintro X ⟨hx, Y, hy, k⟩
    exact ⟨hx.compl, _, hy.compl, fun s hs => not_congr (k s hs)⟩
  join {B} i := by
    let M : Family := {Y | Cl V Y ∧ ∃ X ∈ B, F.agree X Y}
    have hx : Opened U (⋃₀ B) := Opened.sUnion fun _ k => (i k).1.1
    have hy : Opened V (⋃₀ M) := Opened.sUnion fun _ k => k.1.1
    refine ⟨hx.closure, _, hy.closure, F.agree_close ?_⟩
    intro s hs
    constructor
    · intro k
      obtain ⟨X, h, ht⟩ := mem_sUnion.mp k
      obtain ⟨Y, he, j⟩ := (i h).2
      exact mem_sUnion.mpr ⟨Y, ⟨he, X, h, j⟩, (j s hs).mp ht⟩
    · intro k
      obtain ⟨_, ⟨_, X, h, j⟩, ht⟩ := mem_sUnion.mp k
      exact mem_sUnion.mpr ⟨X, h, (j s hs).mpr ht⟩

theorem lift {Y : Set Node} (hy : Cl V Y) :
    close U (T ∩ F.f ⁻¹' Y) ∈ F.carrier ∧ F.agree (close U (T ∩ F.f ⁻¹' Y)) Y := by
  have i : F.agree (T ∩ F.f ⁻¹' Y) Y := fun _ k => ⟨fun h => h.2, fun h => ⟨k, h⟩⟩
  have j := F.agree_close i
  rw [Set.Subset.antisymm (hy.close_sub (Subset.refl _)) le_close] at j
  exact ⟨⟨(F.pull hy.1).closure, Y, hy, j⟩, j⟩

theorem splits (hu : ∀ s, Free (U s)) (hv : ∀ s, Free (V s)) : Splits F.carrier := by
  intro X hx hn
  by_cases h : (X ∩ T).Nonempty
  · have ho := F.push inter_subset_right (hx.1.1.inter F.cl.1)
    obtain ⟨s, hs, ht⟩ := h
    have k := ho (F.f s) ⟨s, ⟨hs, ht⟩, rfl⟩
    obtain ⟨i, t, ⟨htx, htt⟩, e⟩ := large_exists k
    let Y := cone (i :: F.f s)
    obtain ⟨hm, hj⟩ := F.lift (Y := Y) (cone_cl hv _)
    have hw : F.f t ∈ Y := by rw [e]; exact List.suffix_rfl
    refine ⟨_, F.complete.meet hx hm, ⟨t, htx, (hj _ htt).mpr hw⟩, inter_subset_left, ?_⟩
    intro h'
    have he : i :: F.f s <:+ F.f s := (hj _ ht).mp (h' hs).2
    exact Nat.not_succ_le_self _ he.length_le
  · obtain ⟨Y, hy, hk, i⟩ := algebra_splits hu X hx.1 hn
    refine ⟨Y, ⟨hy, ∅, (algebra_complete V).bot, ?_⟩, hk, i⟩
    intro s hs
    exact ⟨fun k => (h ⟨s, i.1 k, hs⟩).elim, fun k => k.elim⟩

theorem not_simple (hu : ∀ s, Free (U s)) (hv : ∀ s, Free (V s))
    {s t : Node} (hs : s ∈ T) (ht : t ∈ T) (hn : s ≠ t) (e : F.f s = F.f t) :
    ¬SimpleTrace U := by
  intro h
  have k := h _ F.complete (F.splits hu hv)
  apply hn
  apply separate_stems hu
  intro X hx
  rw [← k] at hx
  obtain ⟨Y, _, j⟩ := hx.2
  rw [j _ hs, j _ ht, e]

end LocalMap

end Stems

#print axioms Stems.LocalMap.agree_close
#print axioms Stems.LocalMap.complete
#print axioms Stems.LocalMap.lift
#print axioms Stems.LocalMap.splits
#print axioms Stems.LocalMap.not_simple
