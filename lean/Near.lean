import Subalgebras

/-!
# Infinite families of near-coherence classes

Near coherence is defined with finite-to-one maps on the whole of ℕ.
For P-points a common free RK image suffices. Infinitely many classes
means that no finite initial segment of the list meets every class.
-/

namespace Stems

open Set Function

def FiniteFibers (f : ℕ → ℕ) : Prop := ∀ i, (f ⁻¹' {i}).Finite

def Near (W Z : Ultrafilter ℕ) : Prop :=
  ∃ f g : ℕ → ℕ, FiniteFibers f ∧ FiniteFibers g ∧ W.map f = Z.map g

def ManyClasses (L : Levels) : Prop :=
  ∀ n : ℕ, ∃ j, ∀ i ≤ n, ¬Near (L i) (L j)

variable {W Z : Ultrafilter ℕ} {f g : ℕ → ℕ} {L : Levels}

theorem FiniteFibers.comp (hg : FiniteFibers g) (hf : FiniteFibers f) :
    FiniteFibers (g ∘ f) := by
  intro n
  have h := (hg n).biUnion (t := fun i => f ⁻¹' {i}) (fun i _ => hf i)
  refine h.subset ?_
  intro x hx
  exact mem_iUnion.mpr ⟨f x, mem_iUnion.mpr ⟨hx, rfl⟩⟩

theorem FiniteFibers.push (hf : FiniteFibers f) (hw : Free W) : Free (W.map f) :=
  fun n k => hw.infinite (Ultrafilter.mem_map.mp k) (hf n)

theorem Near.refl (W : Ultrafilter ℕ) : Near W W :=
  ⟨id, id, fun i => finite_singleton i, fun i => finite_singleton i, rfl⟩

theorem Near.symm (h : Near W Z) : Near Z W := by
  obtain ⟨f, g, hf, hg, e⟩ := h
  exact ⟨g, f, hg, hf, e.symm⟩

theorem finite_witness (hp : PPoint W) (hz : Free Z) (h : RK Z W) :
    ∃ f, FiniteFibers f ∧ W.map f = Z := by
  classical
  obtain ⟨f, rfl⟩ := h
  have he (n : ℕ) : (f ⁻¹' {n})ᶜ ∈ W := large_compl
    (fun k => hz n (Ultrafilter.mem_map.mpr k))
  obtain ⟨A, ha, hf⟩ := hp _ he
  let g (i) := if i ∈ A then f i else i
  refine ⟨g, ?_, map_agree ha fun i hi => if_pos hi⟩
  intro n
  refine ((hf n).union (finite_singleton n)).subset ?_
  intro x hx
  change g x = n at hx
  unfold g at hx
  split at hx
  · rename_i k
    exact Or.inl ⟨k, fun hn => hn hx⟩
  · exact Or.inr hx

theorem shared_near (hw : PPoint W) (hz : PPoint Z) (h : Shared W Z) : Near W Z := by
  obtain ⟨Q, hq, i, j⟩ := h
  obtain ⟨f, hf, e⟩ := finite_witness hw hq i
  obtain ⟨g, hg, k⟩ := finite_witness hz hq j
  exact ⟨f, g, hf, hg, e.trans k.symm⟩

theorem image_near (hw : PPoint W) (hz : Free Z) (h : RK Z W) : Near W Z := by
  obtain ⟨f, hf, e⟩ := finite_witness hw hz h
  exact ⟨f, id, hf, fun i => finite_singleton i, e.trans (Ultrafilter.map_id Z).symm⟩

def rankStem : Node → ℕ
  | [] => 0
  | i :: s => Nat.pair i (rankStem s) + 1

theorem rank_edge (s i) : rankStem s < rankStem (i :: s) :=
  Nat.lt_succ_of_le (Nat.right_le_pair _ _)

theorem rank_injective : Injective rankStem := by
  intro s
  induction s with
  | nil =>
    rintro (_ | ⟨j, t⟩) h
    · rfl
    · simp [rankStem] at h
  | cons i s ih =>
    rintro (_ | ⟨j, t⟩) h
    · simp [rankStem] at h
    · rw [rankStem, rankStem] at h
      obtain ⟨rfl, k⟩ := Nat.pair_eq_pair.mp (Nat.succ.inj h)
      rw [ih k]

theorem fresh_levels (h : ManyClasses L) :
    ∃ a : ℕ → ℕ, StrictMono a ∧ ∀ m n, Near (L (a m)) (L (a n)) → m = n := by
  classical
  choose f hf using h
  let a n := f^[n] 0
  have ha : StrictMono a := by
    apply strictMono_nat_of_lt_succ
    intro n
    have e : a (n + 1) = f (a n) := iterate_succ_apply' _ _ _
    rw [e]
    by_contra k
    exact hf (a n) _ (Nat.le_of_not_lt k) (Near.refl _)
  have no {m n} (hm : m < n) : ¬ Near (L (a m)) (L (a n)) := by
    cases n with
    | zero => exact (Nat.not_lt_zero _ hm).elim
    | succ n =>
      have e : a (n + 1) = f (a n) := iterate_succ_apply' _ _ _
      rw [e]
      exact hf _ _ (ha.monotone (Nat.le_of_lt_succ hm))
  refine ⟨a, ha, ?_⟩
  intro m n k
  rcases lt_trichotomy m n with j | j | j
  · exact (no j k).elim
  · exact j
  · exact (no j k.symm).elim

theorem contains_of_many (hu : ∀ n, Free (L n)) (hp : ∀ n, PPoint (L n))
    (h : ManyClasses L) : ContainsSimple (level L) := by
  obtain ⟨a, ha, k⟩ := fresh_levels h
  let c s := a (rankStem s)
  let V : System := fun s => L (c s)
  have hs : Scheduled L V := ⟨c, fun s i => ha (rank_edge s i), fun _ => ⟨id, Ultrafilter.map_id _⟩⟩
  have hv : ∀ s, Free (V s) := fun _ => hu _
  have hq : ∀ s, PPoint (V s) := fun _ => hp _
  have hd : DistinctLabels V := by
    intro s t hj
    exact rank_injective (k _ _ (shared_near (hq s) (hq t) hj))
  obtain ⟨D, hD, hn, ⟨e⟩⟩ := scheduled_sufficient hu hv hs
  exact ⟨D, hD, hn, simple_of_iso hD (ro_regular V) e (distinct_simple hv hq hd)⟩

end Stems

#print axioms Stems.FiniteFibers.comp
#print axioms Stems.FiniteFibers.push
#print axioms Stems.Near.refl
#print axioms Stems.Near.symm
#print axioms Stems.finite_witness
#print axioms Stems.shared_near
#print axioms Stems.image_near
#print axioms Stems.rank_edge
#print axioms Stems.rank_injective
#print axioms Stems.fresh_levels
#print axioms Stems.contains_of_many
