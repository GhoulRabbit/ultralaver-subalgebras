import UniformBounds

/-!
# Evaluating the cuts on a directed set of conditions

The relevant dense sets are produced explicitly. On any directed set
meeting them, each name determines exactly one numerical function,
and the function read from the subalgebra name eventually dominates
the one read from the ambient name. The argument needs no generic
filter meeting every dense set of the formal universe.
-/

namespace Stems

open Set

variable {U : System} {D : Set (Region U)} {G : Region U}

def DenseBelow (A : Region U) := ∀ p : Cond U, ∃ q ∈ A, q ≤ p

def CompatibleBase (G : Region U) := ∀ p ∈ G, ∀ q ∈ G, ∃ r ∈ G, r ≤ p ∧ r ≤ q

def Reads (G : Region U) (f : FunctionName D) (x : ℕ → ℕ) :=
  ∀ n k, x n ≤ k ↔ ∃ p ∈ G, p ∈ f.cut n k

theorem Reads.unique {x y : ℕ → ℕ} {f : FunctionName D}
    (hx : Reads G f x) (hy : Reads G f y) : x = y := by
  funext n
  exact le_antisymm ((hx n _).mpr ((hy n _).mp le_rfl)) ((hy n _).mpr ((hx n _).mp le_rfl))

theorem FunctionName.read (f : FunctionName D)
    (h : ∀ n, (G ∩ (⋃ k, f.cut n k)).Nonempty) : ∃! x, Reads G f x := by
  classical
  have a (n) : ∃ k, ∃ p ∈ G, p ∈ f.cut n k := by
    obtain ⟨p, hp, i⟩ := h n
    obtain ⟨k, j⟩ := mem_iUnion.mp i
    exact ⟨k, p, hp, j⟩
  let x n := Nat.find (a n)
  have hx : Reads G f x := by
    intro n k
    refine ⟨?_, Nat.find_min' (a n)⟩
    intro i
    obtain ⟨p, hp, j⟩ := Nat.find_spec (a n)
    exact ⟨p, hp, f.increasing n i j⟩
  exact ⟨x, hx, fun _ hy => hy.unique hx⟩

def certificate (f : FunctionName (RO U)) (g : FunctionName D) : Region U :=
  {q | ∃ m : ℕ, ∀ n ≥ m, ∀ k, ∀ t : Cond U, t ≤ q → t ∈ g.cut n k → t ∈ f.cut n k}

def testRow (f : FunctionName (RO U)) (g : FunctionName D) (n : ℕ) : Region U :=
  certificate f g ∩ (⋃ k, f.cut n k) ∩ (⋃ k, g.cut n k)

theorem tests_dense (f : FunctionName (RO U)) (g : FunctionName D)
    (hd : DenseBelow (certificate f g)) (n) : DenseBelow (testRow f g n) := by
  intro p
  obtain ⟨q, ⟨m, hm⟩, i⟩ := hd p
  obtain ⟨t, j, k, ht⟩ := f.decide n q
  obtain ⟨r, l, a, hr⟩ := g.decide n t
  refine ⟨r, ⟨⟨⟨m, ?_⟩, mem_iUnion.mpr ⟨k, regular_lower (f.member n k) l ht⟩⟩,
    mem_iUnion.mpr ⟨a, hr⟩⟩, (l.trans j).trans i⟩
  exact fun b hb c z hz => hm b hb c z (hz.trans (l.trans j))

theorem eventual_reading (hu : ∀ s, Free (U s)) (hp : ∀ s, PPoint (U s))
    (h : RegularSub U D) (ha : Atomless D) (f : FunctionName (RO U)) :
    ∃ g : FunctionName D, ∃ A : ℕ → Region U, (∀ n, DenseBelow (A n)) ∧
      ∀ G : Region U, CompatibleBase G → (∀ n, (G ∩ A n).Nonempty) →
        ∃ x y : ℕ → ℕ, Reads G f x ∧ Reads G g y ∧ ∃ m, ∀ n ≥ m, x n ≤ y n := by
  obtain ⟨g, hg⟩ := uniform_domination hu hp h ha f
  have d : DenseBelow (certificate f g) := by
    intro p
    obtain ⟨s, hs⟩ := p.property.2
    obtain ⟨q, i, _, k⟩ := hg p s hs
    exact ⟨q, ⟨rankStem s, k⟩, i⟩
  refine ⟨g, testRow f g, tests_dense f g d, ?_⟩
  intro G i hh
  obtain ⟨x, hx, _⟩ := f.read (G := G) (fun n => (hh n).mono (fun _ k => ⟨k.1, k.2.1.2⟩))
  obtain ⟨y, hy, _⟩ := g.read (G := G) (fun n => (hh n).mono (fun _ k => ⟨k.1, k.2.2⟩))
  obtain ⟨p, hp', ⟨⟨m, hm⟩, _⟩, _⟩ := hh 0
  refine ⟨x, y, hx, hy, m, ?_⟩
  intro n hn
  obtain ⟨q, hq, k⟩ := (hy n (y n)).mp le_rfl
  obtain ⟨t, ht, j, l⟩ := i p hp' q hq
  exact (hx n _).mpr ⟨t, ht, hm n hn _ t j (regular_lower (h.regular (g.member n _)) l k)⟩

end Stems

#print axioms Stems.Reads.unique
#print axioms Stems.FunctionName.read
#print axioms Stems.tests_dense
#print axioms Stems.eventual_reading
