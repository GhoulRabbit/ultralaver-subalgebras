import DenseFamilies
import NewNames

/-!
# Reading countable expressions and separating ground reals
-/

namespace Stems
open Set

variable {U : System} {G A : Region U} {x y : RealCode U}

def bits (x : RealCode U) (G : Region U) : Set Node := {s | Hits G (x s).val}

theorem Query.lower (x : RealCode U) (q : Query) : Lower (q.event x) :=
  regular_lower (event_regular x (show q.event x ∈ generated x from ⟨q, rfl⟩))

theorem hits_union {I : Type} (G : Region U) (f : I → Region U) :
    Hits G (⋃ n, f n) ↔ ∃ n, Hits G (f n) := by
  constructor
  · rintro ⟨p, hp, k⟩
    obtain ⟨n, hn⟩ := mem_iUnion.mp k
    exact ⟨n, p, hp, hn⟩
  · rintro ⟨n, p, hp, k⟩
    exact ⟨p, hp, mem_iUnion.mpr ⟨n, k⟩⟩

theorem Query.truth (x : RealCode U) (q : Query) :
    ∃ T : Set (Region U), GoodTests T ∧
      ∀ G, CompatibleBase G → Passes G T → (q.holds (bits x G) ↔ Hits G (q.event x)) := by
  induction q with
  | no =>
    refine ⟨∅, ⟨countable_empty, fun _ k => k.elim⟩, ?_⟩
    intro G _ _
    exact ⟨fun k => k.elim, fun ⟨_, _, j⟩ => j.elim⟩
  | bit s => exact ⟨∅, ⟨countable_empty, fun _ k => k.elim⟩, fun _ _ _ => Iff.rfl⟩
  | neg q ih =>
    obtain ⟨T, ht, k⟩ := ih
    refine ⟨_, ht.union (decision_tests (q.event x)), ?_⟩
    intro G i j
    rw [Query.holds, Query.event, k G i (j.sub subset_union_left)]
    exact (hits_neg i (q.lower x) (j _ (Or.inr (mem_singleton _)))).symm
  | any q ih =>
    choose T ht k using ih
    let X := ⋃ n, (q n).event x
    have l : Lower X := by
      intro p r i hp
      obtain ⟨n, hn⟩ := mem_iUnion.mp hp
      exact mem_iUnion.mpr ⟨n, (q n).lower x i hn⟩
    refine ⟨_, (test_family ht).union (decision_tests X), ?_⟩
    intro G i j
    rw [Query.holds, Query.event, hits_reg i l (j _ (Or.inr (mem_singleton _))), hits_union]
    exact exists_congr fun n => k n G i (j.sub ((subset_iUnion T n).trans subset_union_left))

theorem hits_same (i : CompatibleBase G) (ha : A ∈ RO U) (h : Hits G A)
    {B C : Region U} (lb : Lower B) (lc : Lower C) (e : A ∩ B = A ∩ C) :
    Hits G B ↔ Hits G C := by
  constructor
  · intro j
    exact (Hits.both i (regular_lower ha) lb h j).mono (e.le.trans inter_subset_right)
  · intro j
    exact (Hits.both i (regular_lower ha) lc h j).mono (e.ge.trans inter_subset_right)

theorem reading_truth (ha : A ∈ RO U) (h : CanRead x y A) :
    ∃ Q : Node → Query, ∃ T : Set (Region U), GoodTests T ∧
      ∀ G, CompatibleBase G → Hits G A → Passes G T →
        ∀ s, s ∈ bits x G ↔ (Q s).holds (bits y G) := by
  obtain ⟨Q, e⟩ := h
  choose T ht k using (fun s => (Q s).truth y)
  refine ⟨Q, _, test_family ht, ?_⟩
  intro G i j w s
  rw [k s G i (w.sub (subset_iUnion T s))]
  exact hits_same i ha j (regular_lower (x s).property) ((Q s).lower y) (e s)

def differsAt (x : RealCode U) (z : Set Node) : Region U :=
  {p | ∃ t, (t ∈ z ∧ p ∈ negative (x t).val) ∨ (t ∉ z ∧ p ∈ (x t).val)}

theorem eventually_differs (hu : ∀ s, Free (U s)) (x : RealCode U) (z : Set Node) :
    DenseBelow (negative (newRegion x) ∪ differsAt x z) := by
  intro p
  by_cases h : ∃ q ∈ differsAt x z, q ≤ p
  · obtain ⟨q, k, l⟩ := h
    exact ⟨q, Or.inr k, l⟩
  · refine ⟨p, Or.inl ?_, le_rfl⟩
    intro q i hq
    let B := liftSet U (trace q)
    have j : q ∈ B := Subset.refl _
    have k : B ⊆ newRegion x := fun _ hr => diffuse_lower _ (trace_reflect hr) hq
    have hb := lift_regular hu (trace_cl hu q)
    apply (new_iff hu hb).mpr k B hb ⟨q, j⟩ (Subset.refl _) z
    intro t
    constructor
    · intro ht r hr
      apply (ro_double_neg (x t).property).le
      intro v l hv
      exact h ⟨v, ⟨t, Or.inl ⟨ht, hv⟩⟩, (l.trans (trace_reflect hr)).trans i⟩
    · intro ht r hr v l hv
      exact h ⟨v, ⟨t, Or.inr ⟨ht, hv⟩⟩, (l.trans (trace_reflect hr)).trans i⟩

theorem ground_test (hu : ∀ s, Free (U s)) (x : RealCode U) (z : Set Node) :
    ∃ T, DenseBelow T ∧ ∀ G, CompatibleBase G → Hits G (newRegion x) → Hits G T →
      bits x G ≠ z := by
  refine ⟨_, eventually_differs hu x z, ?_⟩
  rintro G i h ⟨p, hp, j | ⟨t, ⟨l, k⟩ | ⟨l, k⟩⟩⟩ e
  · exact Hits.no_neg i (diffuse_lower _) h ⟨p, hp, j⟩
  · exact Hits.no_neg i (regular_lower (x t).property)
      (show t ∈ bits x G from e.ge l) ⟨p, hp, k⟩
  · exact l (e.le (show t ∈ bits x G from ⟨p, hp, k⟩))

end Stems

#print axioms Stems.Query.lower
#print axioms Stems.hits_union
#print axioms Stems.Query.truth
#print axioms Stems.hits_same
#print axioms Stems.reading_truth
#print axioms Stems.eventually_differs
#print axioms Stems.ground_test
