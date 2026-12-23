import StrictValues

/-!
# One projected branch reads the filter and a strict diagonal bound

The system and the branch name precede the sequence to be dominated.
The projected name precedes the sets of ground parameters and dense
sets whose interpretation is to be checked.
-/

namespace Stems
open Set

variable {U : System} {D : Set (Region U)}

theorem projected_diagonal (hu : ∀ s, Free (U s)) (hp : ∀ s, PPoint (U s))
    (d : RegularSub U D) :
    ∃ V : System, (∀ t, Free (V t)) ∧ SourceClock U V ∧
      ∃ x : RealCode U, ∃ E : D → RO V, PresentsOver D V x E ∧
      ∀ F : ℕ → FunctionName (RO U), ∃ g : FunctionName D, ∃ Q : ℕ → ℕ → Query,
      ∀ Z : Set (Set D), Z.Countable → ∀ H : Set D, H.Countable →
      ∀ S : Set (Region V), GoodTests S → ∃ T, GoodTests T ∧
      ∀ G, CompatibleBase G → Passes G T →
        (∃ A ∈ atomsOf D, projectionOf D G = atomFilter D A) ∨
        (Hits G (diffuse D) ∧ projectionOf D G ∉ Z ∧
          ∃ f : ℕ → ℕ, bits x G = range (seg f) ∧ (∀ X ∈ S, readBranch X f) ∧
            (∀ b ∈ H, b ∈ projectionOf D G ↔ readBranch (E b).val f) ∧
            ∃ u : ℕ → ℕ → ℕ, ∃ v : ℕ → ℕ, (∀ i, Reads G (F i) (u i)) ∧ Reads G g v ∧
              CutReading Q (range (seg f)) v ∧ ∃ m, ∀ n ≥ m, ∀ i ≤ n, u i n < v n) := by
  obtain ⟨W, hw, l, z, e, _, h, a⟩ := projection_dichotomy hu hp d
  refine ⟨W, hw, l, z, e, h, ?_⟩
  intro F
  obtain ⟨g, A, ha, b⟩ := strict_values hu hp d F
  obtain ⟨Q, B, hb, q⟩ := read_cuts d h.2.2.1 g
  refine ⟨g, Q, ?_⟩
  intro Z hz H hh S hs
  obtain ⟨C, hc, c⟩ := a Z hz H hh S hs
  refine ⟨_, hc.union (ha.union hb), ?_⟩
  intro G j t
  rcases c G j (t.sub subset_union_left) with atom | ⟨i, k, f, l', r, s⟩
  · exact Or.inl atom
  have y := t.sub subset_union_right
  obtain ⟨u, v, ui, gv, m⟩ := b G j i (y.sub subset_union_left)
  exact Or.inr ⟨i, k, f, l', r, s, u, v, ui, gv,
    l' ▸ q G j i (y.sub subset_union_right) v gv, m⟩

end Stems

#print axioms Stems.projected_diagonal
