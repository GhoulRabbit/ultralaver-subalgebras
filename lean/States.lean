import Stems

/-!
# States seen by a complete subalgebra

Choose one representative of each equivalence class of stems with identical
membership in the subalgebra. A free distribution of successor states is
called active. An atomless subalgebra forces activity in every open set,
even after fixing a prescribed starting state.
-/

namespace Stems

open Set

variable {U : System} {C : Family} {a : Node → Node} {X Y : Set Node}

structure Represents (C : Family) (a : Node → Node) : Prop where
  same : ∀ {s X}, X ∈ C → (a s ∈ X ↔ s ∈ X)
  apart : ∀ {b c}, b ∈ range a → c ∈ range a → b ≠ c → ∃ X ∈ C, b ∈ X ∧ c ∉ X

theorem CompleteSub.representatives (h : CompleteSub U C) : ∃ a, Represents C a := by
  classical
  let f (s : Node) : Family := {X | X ∈ C ∧ s ∈ X}
  let p (X : Family) := if h : X ∈ range f then h.choose else []
  let a := p ∘ f
  have he (s : Node) : f (a s) = f s := by
    have k : f s ∈ range f := mem_range_self s
    simp only [a, Function.comp_apply, p, dif_pos k, k.choose_spec]
  have same {s : Node} {X : Set Node} (hx : X ∈ C) : a s ∈ X ↔ s ∈ X := by
    have k : X ∈ f (a s) ↔ X ∈ f s := by rw [he]
    exact ⟨fun hs => (k.mp ⟨hx, hs⟩).2, fun hs => (k.mpr ⟨hx, hs⟩).2⟩
  refine ⟨a, @same, ?_⟩
  rintro _ _ ⟨s, rfl⟩ ⟨t, rfl⟩ hn
  by_contra k
  have imp (X : Set Node) (hx : X ∈ C) (hs : s ∈ X) : t ∈ X := by
    by_contra ht
    exact k ⟨X, hx, (same hx).mpr hs, mt (same hx).mp ht⟩
  apply hn
  apply congrArg p
  ext X
  constructor
  · rintro ⟨hx, hs⟩
    exact ⟨hx, imp _ hx hs⟩
  · rintro ⟨hx, ht⟩
    refine ⟨hx, ?_⟩
    by_contra hs
    exact imp _ (h.neg hx) hs ht

theorem CompleteSub.no_constant (h : CompleteSub U C) (hs : Splits C)
    (ha : Represents C a) (ho : Opened U X) (hx : X.Nonempty) {b : Node}
    (hk : ∀ t ∈ X, a t = b) : False := by
  obtain ⟨Y, hy, ⟨y, hyy⟩, hyx⟩ := hs _ (h.proj_mem X) (hx.mono (ho.le_proj C))
  by_cases hb : b ∈ Y
  · apply hyx.2
    apply h.proj_sub hy
    intro t ht
    exact (ha.same hy).mp (by rw [hk t ht]; exact hb)
  · have i : X ⊆ Yᶜ := by
      intro t ht k
      have e := (ha.same hy).mpr k
      rw [hk t ht] at e
      exact hb e
    exact h.proj_sub (h.neg hy) i (hyx.1 hyy) hyy

def dist (U : System) (a : Node → Node) (s : Node) : Ultrafilter Node :=
  (U s).map (fun i => a (i :: s))

def Active (U : System) (a : Node → Node) (s : Node) : Prop := Free (dist U a s)

def Tends (C : Family) (W : Ultrafilter Node) (b : Node) : Prop :=
  ∀ X ∈ C, X ∈ W ↔ b ∈ X

variable {s t b : Node}

theorem dist_support (U : System) (a : Node → Node) (s : Node) : range a ∈ dist U a s :=
  Ultrafilter.mem_map.mpr (large_mono (large_all _) fun i _ => ⟨i :: s, rfl⟩)

theorem dist_tends (h : CompleteSub U C) (ha : Represents C a) (s : Node) :
    Tends C (dist U a s) (a s) := by
  intro X hx
  have e : (fun i : ℕ => a (i :: s)) ⁻¹' X = {i : ℕ | i :: s ∈ X} :=
    Set.ext fun _ => ha.same hx
  rw [dist, Ultrafilter.mem_map, e, ← cl_iff.mp (h.cl hx) s, ha.same hx]

theorem stationary (h : CompleteSub U C) (ha : Represents C a) (hn : ¬ Active U a s) :
    {i : ℕ | a (i :: s) = a s} ∈ U s := by
  unfold Active Free at hn
  obtain ⟨c, hc⟩ := not_forall.mp hn
  have hd : {c} ∈ dist U a s := not_not.mp hc
  have hr := (large_singleton hd).mp (dist_support U a s)
  have e : c = a s := by
    by_contra he
    obtain ⟨X, hx, hcx, hsx⟩ := ha.apart hr (mem_range_self s) he
    exact hsx ((dist_tends h ha s X hx).mp ((large_singleton hd).mpr hcx))
  rw [← e]
  exact Ultrafilter.mem_map.mp hd

theorem active_in_open (h : CompleteSub U C) (hs : Splits C) (ha : Represents C a)
    (ho : Opened U X) (hx : s ∈ X) : ∃ t ∈ X, a t = a s ∧ Active U a t := by
  by_contra k
  let Y := {t ∈ X | a t = a s}
  have hy : Opened U Y := by
    intro t ht
    have hn : ¬ Active U a t := fun ht' => k ⟨t, ht.1, ht.2, ht'⟩
    refine large_mono (large_inter (ho t ht.1) (stationary h ha hn)) ?_
    rintro i ⟨hi, he⟩
    exact ⟨hi, Eq.trans he ht.2⟩
  exact h.no_constant hs ha hy ⟨s, hx, rfl⟩ (b := a s) (fun _ ht => ht.2)

theorem active_at (h : CompleteSub U C) (hs : Splits C) (ha : Represents C a)
    (hb : b ∈ range a) : ∃ t, a t = b ∧ Active U a t := by
  obtain ⟨s, rfl⟩ := hb
  obtain ⟨t, _, k⟩ := active_in_open h hs ha (h.cl h.top).1 (mem_univ s)
  exact ⟨t, k⟩

end Stems

#print axioms Stems.CompleteSub.representatives
#print axioms Stems.CompleteSub.no_constant
#print axioms Stems.dist_support
#print axioms Stems.dist_tends
#print axioms Stems.stationary
#print axioms Stems.active_in_open
#print axioms Stems.active_at
