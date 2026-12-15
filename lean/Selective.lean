import Normalization

/-!
# Constant systems and selectivity

Selectivity is tested on all functions from the natural numbers to
themselves. An inverse on a large set suffices to reverse an RK map.
In the opposite direction the fixed-point lemma produces the large
set without an a priori injectivity assumption.
-/

namespace Stems

open Set Function

variable {W Z : Ultrafilter ℕ} {V : System}

def Selective (W : Ultrafilter ℕ) : Prop :=
  ∀ f : ℕ → ℕ, ∃ A ∈ W, (∃ c, ∀ i ∈ A, f i = c) ∨ InjOn f A

theorem selective_iff_reverse :
    Selective W ↔ ∀ Z : Ultrafilter ℕ, Free Z → RK Z W → RK W Z := by
  constructor
  · rintro hs Z hz ⟨f, rfl⟩
    obtain ⟨A, ha, k⟩ := hs f
    rcases k with ⟨c, hc⟩ | hi
    · exact False.elim (hz c (Ultrafilter.mem_map.mpr (large_mono ha fun i h => hc i h)))
    · refine ⟨invFunOn f A, ?_⟩
      rw [Ultrafilter.map_map]
      have e : W.map (invFunOn f A ∘ f) = W.map id :=
        map_agree ha (fun _ h => hi.leftInvOn_invFunOn h)
      rw [e, Ultrafilter.map_id]
  · intro k f
    by_cases h : Free (W.map f)
    · obtain ⟨g, hg⟩ := k (W.map f) h ⟨f, rfl⟩
      rw [Ultrafilter.map_map] at hg
      refine ⟨_, fixed_large hg, Or.inr ?_⟩
      intro x hx y hy he
      exact (show g (f x) = x from hx).symm.trans ((congrArg g he).trans hy)
    · unfold Free at h
      obtain ⟨c, hc⟩ := not_forall.mp h
      exact ⟨_, Ultrafilter.mem_map.mp (not_not.mp hc), Or.inl ⟨c, fun _ hi => hi⟩⟩

abbrev uniformSystem (W : Ultrafilter ℕ) : System := level (fun _ => W)

theorem uniform_schedule : Scheduled (fun _ => W) V ↔ ∀ t, RK (V t) W := by
  exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨List.length, fun t _ => Nat.lt_succ_self t.length, h⟩⟩

/-- The first assertion of Corollary 6.3. -/
theorem uniform_classification (hw : Free W) (hp : PPoint W) (T : Type*) [LE T] :
    (∃ D : Set (Region (uniformSystem W)), RegularSub (uniformSystem W) D ∧
       Atomless D ∧ Nonempty (D ≃o T)) ↔
    (∃ U : System, (∀ s, Free (U s)) ∧ (∀ s, RK (U s) W) ∧ Nonempty (RO U ≃o T)) := by
  simpa only [uniform_schedule] using
    scheduled_classification (L := fun _ => W) (fun _ => hw) (fun _ => hp) T

theorem selective_normalization (hw : Free W) (hs : Selective W)
    (hv : ∀ s, Free (V s)) (hr : ∀ s, RK (V s) W) :
    Nonempty (RO V ≃o RO (uniformSystem W)) := by
  choose p hp using fun s => mutual_permutation
    (selective_iff_reverse.mp hs _ (hv s) (hr s)) (hr s)
  exact normalize hv (fun _ => hw) p hp

/-- The second assertion of Corollary 6.3. -/
theorem uniform_selectivity (hw : Free W) (hp : PPoint W) :
    (∀ D : Set (Region (uniformSystem W)), RegularSub (uniformSystem W) D →
       Atomless D → Nonempty (D ≃o RO (uniformSystem W))) ↔ Selective W := by
  constructor
  · intro hall
    apply selective_iff_reverse.mpr
    intro Z hz hr
    obtain ⟨f, rfl⟩ := hr
    have sch : Scheduled (fun _ => W) (uniformSystem (W.map f)) :=
      uniform_schedule.mpr (fun _ => ⟨f, rfl⟩)
    obtain ⟨D, hd, ha, ⟨e⟩⟩ := scheduled_sufficient (fun _ => hw) (fun _ => hz) sch
    obtain ⟨g⟩ := hall D hd ha
    obtain ⟨a, b, k⟩ := (level_isomorphisms (L := fun _ => W.map f) (M := fun _ => W)
      (fun _ => hz) (fun _ => hw) (fun _ => (hp.map f).weak) (fun _ => hp.weak)).mp
      ⟨e.symm.trans g⟩
    exact (k 0).1
  · intro hs D hd ha
    obtain ⟨V, hv, k, ⟨e⟩⟩ := complete_subalgebra (fun _ => hw) (fun _ => hp) hd ha
    obtain ⟨g⟩ := selective_normalization hw hs hv (fun s => (k s).choose_spec)
    exact ⟨e.trans g⟩

end Stems

#print axioms Stems.selective_iff_reverse
#print axioms Stems.uniform_schedule
#print axioms Stems.uniform_classification
#print axioms Stems.selective_normalization
#print axioms Stems.uniform_selectivity
