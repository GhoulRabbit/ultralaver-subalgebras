import Near

/-!
# A simultaneous common finite-to-one image

Arrange finite intervals so the first k maps cannot identify an element
of the kth initial segment with a point beyond the next one. On intervals
of one parity, the interval number thus factors eventually through each
map. The partial factors extend to finite-to-one maps on all of ℕ.
-/

namespace Stems

open Set Function

variable {W X Y : Ultrafilter ℕ} {f : ℕ → ℕ → ℕ}

theorem finite_bound (hf : ∀ n, FiniteFibers (f n)) (k l : ℕ) :
    ∃ m, l < m ∧ ∀ n ≤ k, ∀ i < l, ∀ j, f n i = f n j → j < m := by
  let S (n : ℕ) := ⋃ i ∈ {i | i < l}, f n ⁻¹' {f n i}
  have hs (n) : (S n).Finite :=
    (finite_lt_nat l).biUnion (t := fun i => f n ⁻¹' {f n i}) (fun i _ => hf n _)
  obtain ⟨b, hb⟩ := ((finite_lt_nat (k + 1)).biUnion (t := S) (fun n _ => hs n)).bddAbove
  refine ⟨max b l + 1, Nat.lt_succ_of_le (le_max_right _ _), ?_⟩
  intro n hn i hi j he
  refine Nat.lt_succ_of_le (le_trans (hb ?_) (le_max_left _ _))
  exact mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨Nat.lt_succ_of_le hn,
    mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hi, he.symm⟩⟩⟩⟩

structure Blocks (f : ℕ → ℕ → ℕ) where
  a : ℕ → ℕ
  inc : StrictMono a
  bound : ∀ k, ∀ n ≤ k, ∀ i < a k, ∀ j, f n i = f n j → j < a (k + 1)

theorem blocks (hf : ∀ n, FiniteFibers (f n)) : Nonempty (Blocks f) := by
  classical
  choose q hq using finite_bound hf
  let a (k : ℕ) : ℕ := Nat.rec (motive := fun _ => ℕ) 0 q k
  exact ⟨⟨a, strictMono_nat_of_lt_succ (fun k => (hq k (a k)).1), fun k => (hq k (a k)).2⟩⟩

namespace Blocks

variable (D : Blocks f)

theorem high (i) : ∃ k, i < D.a (k + 1) :=
  ⟨i, D.inc.id_le _⟩

noncomputable def number (i : ℕ) := Nat.find (D.high i)

theorem lt_end (i) : i < D.a (D.number i + 1) := Nat.find_spec (D.high i)

theorem id_bound {i k} (h : i < D.a (k + 1)) : D.number i ≤ k :=
  Nat.find_min' (D.high i) h

theorem finite : FiniteFibers D.number := by
  intro k
  refine (finite_lt_nat (D.a (k + 1))).subset ?_
  intro i hi
  exact (show D.number i = k from hi) ▸ D.lt_end i

theorem adjacent {n i j} (h : D.a n ≤ i) (k : f n i = f n j) :
    D.number j ≤ D.number i + 1 := by
  have hn := D.inc.lt_iff_lt.mp (lt_of_le_of_lt h (D.lt_end i))
  exact D.id_bound (D.bound _ _ (Nat.le_of_lt hn) i (D.lt_end i) j k)

theorem parity (W : Ultrafilter ℕ) :
    ∃ A ∈ W, ∀ i ∈ A, ∀ j ∈ A, D.number i % 2 = D.number j % 2 := by
  let E := {i | D.number i % 2 = 0}
  by_cases h : E ∈ W
  · exact ⟨E, h, fun _ hi _ hj => (show _ = (0 : ℕ) from hi).trans (show _ = (0 : ℕ) from hj).symm⟩
  · refine ⟨Eᶜ, large_compl h, ?_⟩
    intro i hi j hj
    change D.number i % 2 ≠ 0 at hi
    change D.number j % 2 ≠ 0 at hj
    omega

theorem constant_on_fibers (hw : Free W) (n : ℕ) :
    ∃ B ∈ W, ∀ i ∈ B, ∀ j ∈ B, f n i = f n j → D.number i = D.number j := by
  obtain ⟨A, ha, k⟩ := D.parity W
  refine ⟨_, large_inter ha (hw.tail (D.a n)), ?_⟩
  rintro i ⟨hi, h₁⟩ j ⟨hj, h₂⟩ e
  have p := k i hi j hj
  have h := D.adjacent h₁ e
  have h' := D.adjacent h₂ e.symm
  omega

theorem factor (hw : Free W) (n : ℕ) :
    ∃ r, FiniteFibers r ∧ W.map D.number = (W.map (f n)).map r := by
  classical
  obtain ⟨B, hb, k⟩ := D.constant_on_fibers hw n
  let r (y) := if h : y ∈ f n '' B then D.number h.choose else y
  refine ⟨r, ?_, ?_⟩
  · intro i
    refine (((D.finite i).image (f n)).union (finite_singleton i)).subset ?_
    intro y hy
    change r y = i at hy
    unfold r at hy
    split at hy
    · rename_i h
      exact Or.inl ⟨h.choose, hy, h.choose_spec.2⟩
    · exact Or.inr hy
  · rw [Ultrafilter.map_map]
    apply map_agree hb
    intro i hi
    have h : f n i ∈ f n '' B := ⟨i, hi, rfl⟩
    change D.number i = r (f n i)
    unfold r
    rw [dif_pos h]
    exact k i hi h.choose h.choose_spec.1 h.choose_spec.2.symm

end Blocks

theorem common_image (hw : Free W) (Z : ℕ → Ultrafilter ℕ) (h : ∀ n, Near W (Z n)) :
    ∃ Q : Ultrafilter ℕ, Free Q ∧ ∀ n, ∃ r, FiniteFibers r ∧ (Z n).map r = Q := by
  classical
  choose f g k using h
  obtain ⟨D⟩ := blocks (fun n => (k n).1)
  refine ⟨_, D.finite.push hw, ?_⟩
  intro n
  obtain ⟨r, hr, e⟩ := D.factor hw n
  rw [(k n).2.2, Ultrafilter.map_map] at e
  exact ⟨_, hr.comp (k n).2.1, e.symm⟩

theorem Near.via (hw : Free W) (hx : Near W X) (hy : Near W Y) : Near X Y := by
  let Z (n : ℕ) := if n = 0 then X else Y
  have k (n) : Near W (Z n) := by unfold Z; split; exact hx; exact hy
  obtain ⟨Q, _, h⟩ := common_image hw Z k
  obtain ⟨f, hf, e⟩ := h 0
  obtain ⟨g, hg, j⟩ := h 1
  exact ⟨f, g, hf, hg, e.trans j.symm⟩

end Stems

#print axioms Stems.finite_bound
#print axioms Stems.blocks
#print axioms Stems.Blocks.high
#print axioms Stems.Blocks.lt_end
#print axioms Stems.Blocks.id_bound
#print axioms Stems.Blocks.finite
#print axioms Stems.Blocks.adjacent
#print axioms Stems.Blocks.parity
#print axioms Stems.Blocks.constant_on_fibers
#print axioms Stems.Blocks.factor
#print axioms Stems.common_image
#print axioms Stems.Near.via
