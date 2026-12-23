import IntermediateNames

/-!
# Reading a dominating function from the projected branch itself
-/

namespace Stems
open Set

variable {U V : System} {D : Set (Region U)} {x : RealCode U} {E : D → RO V}

def CutReading (Q : ℕ → ℕ → Query) (z : Set Node) (v : ℕ → ℕ) : Prop :=
  ∀ n k, v n ≤ k ↔ (Q n k).holds z

theorem CutReading.unique {Q : ℕ → ℕ → Query} {z : Set Node} {v w : ℕ → ℕ}
    (h : CutReading Q z v) (k : CutReading Q z w) : v = w := by
  funext n
  exact le_antisymm ((h n _).mpr ((k n _).mp le_rfl)) ((k n _).mpr ((h n _).mp le_rfl))

theorem read_cuts (d : RegularSub U D) (h : Recovery D (generated x) (diffuse D))
    (g : FunctionName D) :
    ∃ Q : ℕ → ℕ → Query, ∃ T, GoodTests T ∧
      ∀ G, CompatibleBase G → Hits G (diffuse D) → Passes G T →
        ∀ y, Reads G g y → CutReading Q (bits x G) y := by
  have k (n j : ℕ) :
      ∃ q : Query, diffuse D ∩ g.cut n j = diffuse D ∩ q.event x := by
    obtain ⟨_, _, ⟨q, rfl⟩, e⟩ := h (g.member n j)
    exact ⟨q, e⟩
  choose Q hQ using k
  choose T ht l using (fun n j => (Q n j).truth x)
  refine ⟨Q, _, test_family (fun n => test_family (ht n)), ?_⟩
  intro G i a w y hy n j
  have b := (subset_iUnion (T n) j).trans (subset_iUnion (fun m => ⋃ r, T m r) n)
  rw [hy n j, l n j G i (w.sub b)]
  exact hits_same i (d.regular (diffuse_member d)) a (regular_lower (d.regular (g.member n j)))
    ((Q n j).lower x) (hQ n j)

def BranchBound (D : Set (Region U)) (V : System) (x : RealCode U) : Prop :=
  ∀ F : FunctionName (RO U), ∃ g : FunctionName D, ∃ Q : ℕ → ℕ → Query,
    ∀ S : Set (Region V), GoodTests S → ∃ T, GoodTests T ∧
    ∀ G, CompatibleBase G → Hits G (diffuse D) → Passes G T →
    ∃ f u v : ℕ → ℕ, bits x G = range (seg f) ∧ (∀ X ∈ S, readBranch X f) ∧
      Reads G F u ∧ Reads G g v ∧ CutReading Q (range (seg f)) v ∧
      ∃ m, ∀ n ≥ m, u n ≤ v n

theorem PresentsOver.dominates (hu : ∀ s, Free (U s)) (hp : ∀ s, PPoint (U s))
    (d : RegularSub U D) (h : PresentsOver D V x E) : BranchBound D V x := by
  intro F
  obtain ⟨g, A, ha, a⟩ := relative_reading hu hp d F
  obtain ⟨Q, B, hb, b⟩ := read_cuts d h.2.2.1 g
  refine ⟨g, Q, ?_⟩
  intro S hs
  obtain ⟨C, hc, c⟩ := h.2.2.2 ∅ countable_empty S hs
  refine ⟨_, ((test_range ha).union hb).union hc, ?_⟩
  intro G i j k
  obtain ⟨f, hf, r, _⟩ := c G i j (k.sub subset_union_right)
  obtain ⟨u, v, m, l, w⟩ := a G i j (fun n => k _ (Or.inl (Or.inl (mem_range_self n))))
  exact ⟨f, u, v, hf, r, m, l, hf ▸ b G i j
    (k.sub (subset_union_right.trans subset_union_left)) v l, w⟩

theorem intermediate_representation (hu : ∀ s, Free (U s)) (hp : ∀ s, PPoint (U s))
    (d : RegularSub U D) :
    ∃ V : System, (∀ t, Free (V t)) ∧ SourceClock U V ∧
      ∃ x : RealCode U, ∃ E : D → RO V, PresentsOver D V x E ∧ BranchBound D V x := by
  obtain ⟨W, hw, j, z, B, h⟩ := intermediate_branch hu hp d
  exact ⟨W, hw, j, z, B, h, h.dominates hu hp d⟩

end Stems

#print axioms Stems.CutReading.unique
#print axioms Stems.read_cuts
#print axioms Stems.PresentsOver.dominates
#print axioms Stems.intermediate_representation
