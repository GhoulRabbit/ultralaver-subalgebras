import BranchBounds
import NoDecoder

/-!
# The alternative on the atomic part

Membership of a ground event in the projected filter is tested via
directed families. One dense test gives the alternative. A countable
list of proposed ground filters can be excluded simultaneously on
the diffuse part.
-/

namespace Stems
open Set

variable {U V : System} {D : Set (Region U)} {x : RealCode U} {E : D → RO V}
variable {G A : Region U}

def projectionOf (D : Set (Region U)) (G : Region U) : Set D :=
  {b | Hits G b.val}

def atomFilter (D : Set (Region U)) (A : Region U) : Set D := {b | A ⊆ b.val}

theorem atom_projection (d : RegularSub U D) (a : A ∈ atomsOf D) (i : CompatibleBase G)
    (h : Hits G A) : projectionOf D G = atomFilter D A := by
  ext b
  refine ⟨fun j => ?_, fun k => h.mono k⟩
  exact (atom_decides d a b.property).resolve_right
    (fun t => Hits.no_neg i (regular_lower (d.regular b.property)) j (h.mono t))

theorem projection_choice (d : RegularSub U D) :
    ∃ X : Region U, DenseBelow X ∧ ∀ G, CompatibleBase G → Hits G X →
      Hits G (diffuse D) ∨ ∃ A ∈ atomsOf D, projectionOf D G = atomFilter D A := by
  refine ⟨decision (⋃₀ atomsOf D), decision_dense _, ?_⟩
  rintro G g ⟨p, hp, ⟨B, hb, k⟩ | k⟩
  · exact Or.inr ⟨B, hb, atom_projection d hb g ⟨p, hp, k⟩⟩
  · refine Or.inl ⟨p, hp, ?_⟩
    intro q i hq
    obtain ⟨t, ht, j⟩ := hq q le_rfl
    exact k _ (j.trans i) ht

def nameFrom (k : Carried x D) (F : Set D) : Set Node :=
  {s | (⟨(x s).val, k s⟩ : D) ∈ F}

theorem PresentsOver.avoids (hu : ∀ s, Free (U s)) (d : RegularSub U D)
    (h : PresentsOver D V x E) (Z : Set (Set D)) (hz : Z.Countable) :
    ∃ T, GoodTests T ∧ ∀ G, CompatibleBase G → Hits G (diffuse D) → Passes G T →
      projectionOf D G ∉ Z := by
  letI : Countable Z := hz.to_subtype
  have k := (new_iff_tests hu (d.regular (diffuse_member d))).mp h.2.1
  choose T ht l using fun F : Z => k (nameFrom h.1 F.val)
  refine ⟨_, test_family ht, ?_⟩
  intro G i j t r
  let F : Z := ⟨projectionOf D G, r⟩
  exact l F G i j (t.sub (subset_iUnion T F)) rfl

theorem projection_dichotomy (hu : ∀ s, Free (U s)) (hp : ∀ s, PPoint (U s))
    (d : RegularSub U D) :
    ∃ V : System, (∀ t, Free (V t)) ∧ SourceClock U V ∧
      ∃ x : RealCode U, ∃ E : D → RO V, BranchBound D V x ∧ PresentsOver D V x E ∧
      ∀ Z : Set (Set D), Z.Countable → ∀ H : Set D, H.Countable →
      ∀ S : Set (Region V), GoodTests S → ∃ T, GoodTests T ∧
      ∀ G, CompatibleBase G → Passes G T →
        (∃ A ∈ atomsOf D, projectionOf D G = atomFilter D A) ∨
        (Hits G (diffuse D) ∧ projectionOf D G ∉ Z ∧
          ∃ f : ℕ → ℕ, bits x G = range (seg f) ∧ (∀ X ∈ S, readBranch X f) ∧
            ∀ b ∈ H, b ∈ projectionOf D G ↔ readBranch (E b).val f) := by
  obtain ⟨W, hw, l, z, e, h, k⟩ := intermediate_representation hu hp d
  refine ⟨W, hw, l, z, e, k, h, ?_⟩
  intro Z hz H hh S hs
  obtain ⟨X, hx, a⟩ := projection_choice d
  obtain ⟨B, hb, b⟩ := h.avoids hu d Z hz
  obtain ⟨C, hc, c⟩ := h.2.2.2 H hh S hs
  have ix : GoodTests {X} :=
    ⟨countable_singleton _, fun _ i => (mem_singleton_iff.mp i).symm ▸ hx⟩
  refine ⟨_, ix.union (hb.union hc), ?_⟩
  intro G g t
  rcases a G g (t X (Or.inl (mem_singleton _))) with i | j
  · exact Or.inr ⟨i, b G g i (t.sub (subset_union_left.trans subset_union_right)),
      c G g i (t.sub (subset_union_right.trans subset_union_right))⟩
  · exact Or.inl j

end Stems

#print axioms Stems.atom_projection
#print axioms Stems.projection_choice
#print axioms Stems.PresentsOver.avoids
#print axioms Stems.projection_dichotomy
