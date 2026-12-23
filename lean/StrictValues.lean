import DiagonalCuts

/-!
# Simultaneous values of the strict diagonal bound
-/

namespace Stems
open Set

variable {U : System} {D : Set (Region U)}

def numericalTests (g : FunctionName D) (n : ℕ) : Region U := ⋃ k, g.cut n k

theorem numerical_dense (g : FunctionName D) (n : ℕ) : DenseBelow (numericalTests g n) := by
  intro p
  obtain ⟨q, h, k, i⟩ := g.decide n p
  exact ⟨q, mem_iUnion.mpr ⟨k, i⟩, h⟩

def strictCertificate (F : ℕ → FunctionName (RO U)) (g : FunctionName D) : Region U :=
  {q | ∃ m : ℕ, ∀ n ≥ m, ∀ i ≤ n, ∀ k, ∀ t : Cond U, t ≤ q → t ∈ diffuse D →
          t ∈ g.cut n k → ∃ l < k, t ∈ (F i).cut n l}

theorem strict_values (hu : ∀ s, Free (U s)) (hp : ∀ s, PPoint (U s))
    (d : RegularSub U D) (F : ℕ → FunctionName (RO U)) :
    ∃ g : FunctionName D, ∃ T, GoodTests T ∧
    ∀ G, CompatibleBase G → Hits G (diffuse D) → Passes G T →
      ∃ u : ℕ → ℕ → ℕ, ∃ v : ℕ → ℕ, (∀ i, Reads G (F i) (u i)) ∧ Reads G g v ∧
        ∃ m, ∀ n ≥ m, ∀ i ≤ n, u i n < v n := by
  obtain ⟨g, h⟩ := strict_diagonal hu hp d F
  have j : DenseBelow (strictCertificate F g) := by
    intro p
    obtain ⟨s, z⟩ := p.property.2
    obtain ⟨q, l, _, a⟩ := h p s z
    exact ⟨q, ⟨rankStem s, a⟩, l⟩
  have b : GoodTests {strictCertificate F g} :=
    ⟨countable_singleton _, fun _ i => (mem_singleton_iff.mp i).symm ▸ j⟩
  have l := test_family (fun i => test_range (numerical_dense (F i)))
  refine ⟨g, _, b.union (l.union (test_range (numerical_dense g))), ?_⟩
  rintro G w ⟨a, ha, da⟩ t
  have z := t.sub subset_union_right
  have ex (i : ℕ) := (F i).read (G := G) (fun n =>
    z _ (Or.inl (mem_iUnion.mpr ⟨i, mem_range_self n⟩)))
  choose u a' using fun i => (ex i).exists
  obtain ⟨v, hv, _⟩ := g.read (G := G) (fun n => z _ (Or.inr (mem_range_self n)))
  obtain ⟨p, ip, m, hm⟩ := t _ (Or.inl (mem_singleton _))
  obtain ⟨q, iq, k, r⟩ := w p ip a ha
  refine ⟨u, v, a', hv, m, ?_⟩
  intro n hn i hi
  obtain ⟨s, is', hs⟩ := (hv n (v n)).mp le_rfl
  obtain ⟨y, iy, e, f⟩ := w q iq s is'
  obtain ⟨o, ho, yo⟩ := hm n hn i hi _ y (e.trans k)
    (diffuse_lower D (e.trans r) da) (regular_lower (d.regular (g.member _ _)) f hs)
  exact lt_of_le_of_lt ((a' i n o).mpr ⟨y, iy, yo⟩) ho

end Stems

#print axioms Stems.numerical_dense
#print axioms Stems.strict_values
