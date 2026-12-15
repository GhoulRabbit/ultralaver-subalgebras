import Schedule

/-!
# The fixed-point lemma for ultrafilters on the natural numbers

Two parity arguments suffice. For a decreasing edge, count steps up to
the first nondecreasing edge. For the increasing part, extend the map
to a globally increasing-in-value map. Give each forward-orbit component
one anchor and use parity of distance to the anchor. No compactness or
graph coloring theorem is assumed.
-/

namespace Stems

open Set Function

variable {W : Ultrafilter ℕ} {f : ℕ → ℕ}

def stepsDown (f : ℕ → ℕ) (n : ℕ) : ℕ :=
  if h : f n < n then stepsDown f (f n) + 1 else 0
termination_by n

theorem stepsDown_diff (n : ℕ) (h : f n < n) : stepsDown f n % 2 ≠ stepsDown f (f n) % 2 := by
  have e : stepsDown f n = stepsDown f (f n) + 1 := by rw [stepsDown, dif_pos h]
  omega

def meets (g : ℕ → ℕ) (x y : ℕ) := ∃ n m : ℕ, g^[n] x = g^[m] y

theorem same_component (g : ℕ → ℕ) (x : ℕ) : meets g (g x) = meets g x := by
  funext y
  apply propext
  constructor
  · rintro ⟨n, m, e⟩
    exact ⟨n + 1, m, by rw [iterate_succ_apply, e]⟩
  · rintro ⟨n, m, e⟩
    exact ⟨n, m + 1, by
      rw [← iterate_succ_apply g n x, iterate_succ_apply' g n x, e, iterate_succ_apply']⟩

theorem upward_parity (g : ℕ → ℕ) (hg : ∀ x, x < g x) :
    ∃ c : ℕ → ℕ, ∀ x, c x % 2 ≠ c (g x) % 2 := by
  classical
  let pick (p : ℕ → Prop) := if h : ∃ x, p x then h.choose else 0
  let a (x) := pick (meets g x)
  have ha (x) : meets g x (a x) := by
    have h : ∃ y, meets g x y := ⟨x, 0, 0, rfl⟩
    simp only [a, pick, dif_pos h]
    exact h.choose_spec
  unfold meets at ha
  choose l r k using ha
  refine ⟨fun x => l x + r x, ?_⟩
  intro x
  have e : a (g x) = a x := congrArg pick (same_component g x)
  have hm : StrictMono (fun n : ℕ => g^[n] x) := by
    apply strictMono_nat_of_lt_succ
    intro n
    rw [iterate_succ_apply']
    exact hg _
  have eq : r (g x) + l x = r x + (l (g x) + 1) := by
    apply hm.injective
    change g^[r (g x) + l x] x = g^[r x + (l (g x) + 1)] x
    rw [iterate_add_apply, k, iterate_add_apply g (r x), iterate_succ_apply, k, e,
      ← iterate_add_apply, ← iterate_add_apply, Nat.add_comm]
  change (l x + r x) % 2 ≠ (l (g x) + r (g x)) % 2
  omega

theorem no_parity_flip (h : W.map f = W) (c : ℕ → ℕ) :
    {x | c x % 2 ≠ c (f x) % 2} ∉ W := by
  let A := {x | c x % 2 = 0}
  have inv {B : Set ℕ} (hb : B ∈ W) : f ⁻¹' B ∈ W :=
    Ultrafilter.mem_map.mp (by rw [h]; exact hb)
  intro k
  by_cases he : A ∈ W
  · obtain ⟨x, hk, hi, hj⟩ := large_exists (large_inter k (large_inter he (inv he)))
    exact hk ((show c x % 2 = 0 from hi).trans (show c (f x) % 2 = 0 from hj).symm)
  · have ho := large_compl he
    obtain ⟨x, hk, hi, hj⟩ := large_exists (large_inter k (large_inter ho (inv ho)))
    change c x % 2 ≠ 0 at hi
    change c (f x) % 2 ≠ 0 at hj
    apply hk
    omega

theorem fixed_large (h : W.map f = W) : {x | f x = x} ∈ W := by
  let g (x : ℕ) := if x < f x then f x else x + 1
  have hg (x) : x < g x := by
    unfold g
    split
    · assumption
    · exact Nat.lt_succ_self x
  obtain ⟨c, hc⟩ := upward_parity g hg
  have h₁ : {x | f x < x} ∉ W :=
    fun k => no_parity_flip h (stepsDown f) (large_mono k (fun x hx => stepsDown_diff x hx))
  have h₂ : {x | x < f x} ∉ W := by
    intro k
    apply no_parity_flip h c
    refine large_mono k ?_
    intro x hx
    have j := hc x
    rw [show g x = f x from if_pos hx] at j
    exact j
  exact large_mono (large_inter (large_compl h₁) (large_compl h₂))
    fun _ k => le_antisymm (Nat.le_of_not_lt k.2) (Nat.le_of_not_lt k.1)

theorem coinfinite_large (W : Ultrafilter ℕ) : ∃ A ∈ W, Aᶜ.Infinite := by
  let E := {i : ℕ | i % 2 = 0}
  by_cases h : E ∈ W
  · have hi : Injective (fun n : ℕ => 2*n + 1) := by intro i j k; change 2*i + 1 = 2*j + 1 at k; omega
    refine ⟨E, h, (infinite_range_of_injective hi).mono ?_⟩
    rintro _ ⟨n, rfl⟩
    change (2*n + 1) % 2 ≠ 0
    omega
  · have hi : Injective (fun n : ℕ => 2*n) := by intro i j k; change 2*i = 2*j at k; omega
    refine ⟨Eᶜ, large_compl h, (infinite_range_of_injective hi).mono ?_⟩
    rintro _ ⟨n, rfl⟩
    rw [compl_compl]
    change 2*n % 2 = 0
    omega

theorem permutation_extension {A : Set ℕ} (hi : InjOn f A) (ha : Aᶜ.Infinite)
    (hb : (f '' A)ᶜ.Infinite) : ∃ e : ℕ ≃ ℕ, ∀ n ∈ A, e n = f n := by
  classical
  haveI := ha.to_subtype
  haveI := hb.to_subtype
  obtain ⟨q⟩ := nonempty_equiv_of_countable (α := ↥(Aᶜ : Set ℕ)) (β := ↥((f '' A)ᶜ : Set ℕ))
  let a := Equiv.sumCompl (fun x => x ∈ A)
  let b := Equiv.sumCompl (fun y => y ∈ f '' A)
  let d := hi.bijOn_image.equiv f
  let e := a.symm.trans ((Equiv.sumCongr d q).trans b)
  refine ⟨e, ?_⟩
  intro x hx
  have h : a.symm x = Sum.inl ⟨x, hx⟩ := a.symm_apply_eq.mpr rfl
  change b ((Equiv.sumCongr d q) (a.symm x)) = f x
  rw [h]
  rfl

theorem mutual_permutation {Z : Ultrafilter ℕ} (h : RK Z W) (k : RK W Z) :
    ∃ e : ℕ ≃ ℕ, W.map e = Z := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨g, hg⟩ := k
  have e : W.map (g ∘ f) = W := by rw [← Ultrafilter.map_map, hf, hg]
  obtain ⟨A, ha, ha'⟩ := coinfinite_large W
  obtain ⟨B, hb, hb'⟩ := coinfinite_large Z
  have h' : f ⁻¹' B ∈ W := Ultrafilter.mem_map.mp (by rw [hf]; exact hb)
  let D := ({x | (g ∘ f) x = x} ∩ A) ∩ (f ⁻¹' B)
  have hd : D ∈ W := large_inter (large_inter (fixed_large e) ha) h'
  have hi : InjOn f D := by
    intro x hx y hy he
    exact (show g (f x) = x from hx.1.1).symm.trans ((congrArg g he).trans hy.1.1)
  have hj : D ⊆ A := fun _ q => q.1.2
  have hm : f '' D ⊆ B := by rintro _ ⟨x, hx, rfl⟩; exact hx.2
  obtain ⟨p, hp⟩ := permutation_extension hi (ha'.mono (compl_subset_compl.mpr hj))
    (hb'.mono (compl_subset_compl.mpr hm))
  exact ⟨p, (map_agree hd hp).trans hf⟩

end Stems

#print axioms Stems.stepsDown_diff
#print axioms Stems.same_component
#print axioms Stems.upward_parity
#print axioms Stems.no_parity_flip
#print axioms Stems.fixed_large
#print axioms Stems.coinfinite_large
#print axioms Stems.permutation_extension
#print axioms Stems.mutual_permutation
