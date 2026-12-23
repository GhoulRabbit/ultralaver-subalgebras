import Threshold
import LocalRecovery

/-!
# An even-coordinate factor with no local inverse

A proper subalgebra alone need not produce a proper extension. On
the patch furnished below the factor fails to recover the larger
algebra on *every* nonzero region, including regions not in the factor.
Such patches can be found inside any prescribed nonempty regular open.
-/

namespace Stems
open Set

variable {U V : System} {D : Set (Region U)} {T H : Set Node} {W : Ultrafilter ℕ}

/-- There is a nowhere locally reversible factor on a subregion of
each nonempty event. The factor is allowed to depend on the event. -/
def HasStrictFactors (D : Set (Region U)) : Prop :=
  ∀ A ∈ D, A.Nonempty → ∃ B ∈ D, B.Nonempty ∧ B ⊆ A ∧
    ∃ C ⊆ D, RegularSub U C ∧ Atomless C ∧
      ∀ R ∈ D, R.Nonempty → R ⊆ B → ¬ Recovery D C R

theorem collision_forbids_recovery (hu : ∀ s, Free (U s)) (F : LocalMap U V T)
    {A : Set Node} (ha : Cl U A) {s t : Node} (hs : s ∈ A) (ht : t ∈ A) (i : A ⊆ T)
    (hn : s ≠ t) (e : F.f s = F.f t) :
    ¬ Recovery (RO U) (liftSet U '' F.carrier) (liftSet U A) := by
  intro h
  apply hn
  apply separate_stems hu
  intro X hx
  obtain ⟨_, _, ⟨Y, hy, rfl⟩, k⟩ := h (lift_regular hu (show Cl U X from hx))
  rw [← lift_meet, ← lift_meet] at k
  have j : A ∩ X = A ∩ Y :=
    Set.Subset.antisymm (lift_reflect hu (ha.1.inter (show Cl U X from hx).1) k.le)
      (lift_reflect hu (ha.1.inter hy.1.1) k.ge)
  obtain ⟨Z, _, hz⟩ := hy.2
  calc
    s ∈ X ↔ s ∈ A ∩ X := ⟨fun h' => ⟨hs, h'⟩, And.right⟩
    _ ↔ s ∈ A ∩ Y := by rw [j]
    _ ↔ t ∈ A ∩ Y := by
      rw [mem_inter_iff, mem_inter_iff, hz _ (i hs), hz _ (i ht), e]
      exact ⟨fun k' => ⟨ht, k'.2⟩, fun k' => ⟨hs, k'.2⟩⟩
    _ ↔ t ∈ A ∩ X := by rw [j]
    _ ↔ t ∈ X := ⟨And.right, fun h' => ⟨ht, h'⟩⟩

theorem strict_on_patch (hu : ∀ s, Free (U s)) (hw : Free W)
    (F : LocalMap U (constant W) T) :
    ∃ C ⊆ RO U, RegularSub U C ∧ Atomless C ∧
      ∀ R ∈ RO U, R.Nonempty → R ⊆ liftSet U T → ¬ Recovery (RO U) C R := by
  let P := F.thenMap (evenMap W)
  have d := sub_regular hu P.complete
  refine ⟨_, d.regular, d, sub_atomless hu P.complete (P.splits hu (fun _ => hw)), ?_⟩
  intro R hr hn i
  obtain ⟨X, hx, rfl⟩ := lift_onto hu hr
  obtain ⟨p, hp⟩ := hn
  have z := (trace_nonempty p).mono (show trace p ⊆ X from hp)
  have j := lift_reflect hu hx.1 i
  obtain ⟨_, ⟨s, hs, rfl⟩, _, ⟨t, ht, rfl⟩, k, l⟩ :=
    collision (F.push j hx.1) (z.image F.f)
  exact collision_forbids_recovery hu P hx hs ht j (fun eq => k (congrArg F.f eq)) l

theorem finite_strict (hu : ∀ s, Free (U s)) (h : FiniteCover U) :
    HasStrictFactors (RO U) := by
  classical
  obtain ⟨L, hl, k, he⟩ := h
  choose c hc using he
  intro A ha hn
  obtain ⟨T, ht, rfl⟩ := lift_onto hu ha
  obtain ⟨q, hq⟩ := hn
  have nt := (trace_nonempty q).mono (show trace q ⊆ T from hq)
  obtain ⟨n, _, X, j, hx, ⟨r, hr⟩, hd⟩ :=
    dense_color c k ht.1 nt (fun s _ => (hc s).1)
  obtain ⟨p, _, i⟩ := trace_basis hu hx hr
  let K := {s | c s = n}
  have hj (s) (hs : s ∈ K) : Near (L n) (U s) := by
    rw [← show c s = n from hs]
    exact (hc s).2
  obtain ⟨W, hw, hf⟩ := common_on_stems (hl n) hj
  have hv : Visits U (trace p) K := fun B e => hd B (e.trans i)
  obtain ⟨F⟩ := visit_map (trace_cl hu p) hv hf
  exact ⟨_, lift_regular hu (trace_cl hu p), ⟨p, Subset.refl _⟩, lift_mono (i.trans j),
    strict_on_patch hu hw F⟩

theorem finite_descends (hu : ∀ s, Free (U s)) (hp : ∀ s, PPoint (U s))
    (h : FiniteCover U) (hv : ∀ s, Free (V s)) (k : ∀ s, ∃ t, RK (V s) (U t)) :
    FiniteCover V := by
  obtain ⟨L, hl, m, hi⟩ := h
  refine ⟨L, hl, m, ?_⟩
  intro s
  obtain ⟨t, ht⟩ := k s
  obtain ⟨i, h₁, h₂⟩ := hi t
  exact ⟨i, h₁, Near.via (hu t) h₂.symm (image_near (hp t) (hv s) ht)⟩

end Stems

#print axioms Stems.collision_forbids_recovery
#print axioms Stems.strict_on_patch
#print axioms Stems.finite_strict
#print axioms Stems.finite_descends
