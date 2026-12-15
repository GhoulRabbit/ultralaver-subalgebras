import Barriers

/-!
# Separating stem points from countable families of non-stem points

This is the form of countable separation needed in the isomorphism
argument. Each point is presented by an ultrafilter on nodes, tested
only on clopen traces. No separation theorem is assumed.
-/

namespace Stems

open Set

variable {U : System} {Z : ℕ → Ultrafilter Node}

namespace Barriers

variable (P : Barriers U Z) {r v : Node} {n : ℕ}

theorem shallow (hn : Away U (Z n)) (h : P.tree r ∈ Z n) (hv : v ∈ P.tree r)
    (k : cone v ∈ Z n) : v.length < n := by
  by_contra hk
  have hj := Nat.le_of_not_lt hk
  apply P.misses v n hn
  refine large_mono (large_inter h k) ?_
  rintro t ⟨ht, hc⟩
  by_cases he : t = v
  · exact he.symm ▸ P.contains v n
  · have hi := first_below hc he
    exact P.inherited hv ht hi (le_trans hj (le_max_left _ _))
      ((P.edge hv ht hi).2 n hj (P.contains v n))

theorem advance (hu : ∀ s, Free (U s)) (hn : Away U (Z n)) (h : P.tree r ∈ Z n)
    (hv : v ∈ P.tree r) (k : cone v ∈ Z n) :
    ∃ i : ℕ, i :: v ∈ P.tree r ∧ cone (i :: v) ∈ Z n := by
  let Q := (Z n).map (first v)
  have hm : (P.tree r ∩ cone v) ∩ {v}ᶜ ∈ Z n :=
    large_inter (large_inter h k) (large_compl (hn.free v))
  have hA : P.allowed v ∈ Q := by
    apply Ultrafilter.mem_map.mpr
    refine large_mono hm ?_
    rintro t ⟨⟨ht, hc⟩, he⟩
    exact (P.edge hv ht (first_below hc he)).1
  have hf : ¬Free Q := by
    intro hf
    have eq : Q = U v := P.unique v n hf hA
    have hj : {i | n ≤ i} ∩ {i | i :: v ∈ P.B v n} ∈ Q := by
      rw [eq]
      exact large_inter ((hu v).tail n) ((P.cl v n).1 _ (P.contains v n))
    apply P.misses v n hn
    refine large_mono (large_inter hm (Ultrafilter.mem_map.mp hj)) ?_
    rintro t ⟨⟨⟨ht, hc⟩, he⟩, hi, hb⟩
    exact P.inherited hv ht (first_below hc he) (le_trans hi (le_max_right _ _)) hb
  obtain ⟨i, hi⟩ := not_forall.mp hf
  have hs : {i} ∈ Q := not_not.mp hi
  have hw : P.tree r ∩ cone (i :: v) ∈ Z n := by
    refine large_mono (large_inter hm (Ultrafilter.mem_map.mp hs)) ?_
    rintro t ⟨⟨⟨ht, hc⟩, he⟩, hj⟩
    have e : first v t = i := hj
    exact ⟨ht, e ▸ first_below hc he⟩
  obtain ⟨t, ht, hc⟩ := large_exists hw
  exact ⟨i, Grow.between ht hc ((Grow.beyond hv).trans (List.suffix_cons i v)),
    large_mono hw inter_subset_right⟩

theorem avoids (hu : ∀ s, Free (U s)) (hn : Away U (Z n)) (r : Node) :
    P.tree r ∉ Z n := by
  intro h
  have extend (m) : ∃ v ∈ P.tree r, cone v ∈ Z n ∧ m ≤ v.length := by
    induction m with
    | zero => exact ⟨r, Grow.root, large_mono h (fun _ ht => Grow.beyond ht), Nat.zero_le _⟩
    | succ m ih =>
      obtain ⟨v, hv, k, j⟩ := ih
      obtain ⟨i, hi, hk⟩ := P.advance hu hn h hv k
      exact ⟨i :: v, hi, hk, Nat.succ_le_succ j⟩
  obtain ⟨v, hv, k, j⟩ := extend n
  exact Nat.not_lt_of_ge j (P.shallow hn h hv k)

end Barriers

/-- The stem form of countable separation for weak P-point labels. -/
theorem countable_separation (hu : ∀ s, Free (U s)) (hw : ∀ s, WeakP (U s))
    {α : Type} [Countable α] [Nonempty α] (F : α → Ultrafilter Node) (r : Node) :
    ∃ X ∈ Algebra U, r ∈ X ∧ ∀ a, X ∈ F a → ∃ t, Tends (Algebra U) (F a) t := by
  obtain ⟨a⟩ := ‹Nonempty α›
  obtain ⟨e, he⟩ := (countable_univ (α := α)).exists_eq_range ⟨a, mem_univ _⟩
  obtain ⟨P⟩ := barriers hw (F ∘ e)
  obtain ⟨p, hp, i⟩ := trace_basis hu (P.tree_open r) (r := r) Grow.root
  refine ⟨trace p, trace_cl hu p, hp, ?_⟩
  intro b hb
  have h : b ∈ range e := he ▸ mem_univ _
  obtain ⟨n, rfl⟩ := h
  exact stem_of_not_away (fun hn => P.avoids hu (n := n) hn r (large_mono hb i))

end Stems

#print axioms Stems.Barriers.shallow
#print axioms Stems.Barriers.advance
#print axioms Stems.Barriers.avoids
#print axioms Stems.countable_separation
