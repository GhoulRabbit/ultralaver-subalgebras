import LocalRecovery

/-!
# Countable Boolean expressions in one real

We code a real as a subset of the set of finite sequences. This fixed
countable alphabet also codes the graph of any branch by its prefixes.
The countable operations below suffice for *arbitrary* Boolean joins.
For each stem in the footprint of the union we choose just one event
and one condition witnessing this.
-/

namespace Stems
open Set

variable {U : System} {D F : Set (Region U)} {A : Region U}

/-- Boolean name for a subset of the countable set of nodes. -/
abbrev RealCode (U : System) := Node → RO U

inductive Query where
  | no
  | bit (s : Node)
  | neg (q : Query)
  | any (q : ℕ → Query)

def Query.holds (x : Set Node) : Query → Prop
  | .no => False
  | .bit s => s ∈ x
  | .neg q => ¬q.holds x
  | .any q => ∃ n, (q n).holds x

def Query.event (x : RealCode U) : Query → Region U
  | .no => ∅
  | .bit s => (x s).val
  | .neg q => negative (q.event x)
  | .any q => reg (⋃ n, (q n).event x)

def generated (x : RealCode U) := range (Query.event x)

def Carried (x : RealCode U) (D : Set (Region U)) := ∀ s, (x s).val ∈ D

theorem carried_self (x : RealCode U) : Carried x (generated x) :=
  fun s => ⟨.bit s, rfl⟩

theorem carried_le {x : RealCode U} (d : RegularSub U D) (h : Carried x D) :
    generated x ⊆ D := by
  rintro _ ⟨q, rfl⟩
  induction q with
  | no => exact d.empty
  | bit s => exact h s
  | neg _ ih => exact d.neg ih
  | any q ih =>
    rw [Query.event, ← sUnion_range]
    apply d.join
    rintro _ ⟨n, rfl⟩
    exact ih n

theorem event_regular (x : RealCode U) : generated x ⊆ RO U :=
  carried_le (ro_regular U) (fun s => (x s).property)

theorem union_lower (h : F ⊆ RO U) : Lower (⋃₀ F) := by
  rintro _ _ i ⟨X, hx, k⟩
  exact ⟨X, hx, regular_lower (h hx) i k⟩

theorem countable_subjoin (hu : ∀ s, Free (U s)) (h : F ⊆ RO U) (ne : F.Nonempty) :
    ∃ f : ℕ → Region U, (∀ n, f n ∈ F) ∧ reg (⋃₀ F) = reg (⋃ n, f n) := by
  classical
  obtain ⟨a, ha⟩ := ne
  have ex (s : Node) : ∃ X ∈ F, s ∈ footprint (⋃₀ F) → s ∈ footprint X := by
    by_cases hs : s ∈ footprint (⋃₀ F)
    · obtain ⟨_, ⟨p, ⟨X, hx, hp⟩, rfl⟩, ht⟩ := hs
      exact ⟨X, hx, fun _ => trace_footprint hp ht⟩
    · exact ⟨a, ha, fun j => (hs j).elim⟩
  choose g hg k using ex
  obtain ⟨e, he⟩ := (countable_univ (α := Node)).exists_eq_range ⟨[], mem_univ _⟩
  let f (n : ℕ) := g (e n)
  have j : range f ⊆ F := by rintro _ ⟨n, rfl⟩; exact hg _
  refine ⟨f, fun _ => hg _, ?_⟩
  rw [← sUnion_range]
  have eq : footprint (⋃₀ F) = footprint (⋃₀ range f) := by
    apply Set.Subset.antisymm
    · intro s hs
      have m : s ∈ range e := he ▸ mem_univ _
      obtain ⟨n, rfl⟩ := m
      obtain ⟨_, ⟨p, hp, rfl⟩, ht⟩ := k _ hs
      exact ⟨_, ⟨p, ⟨f n, mem_range_self n, hp⟩, rfl⟩, ht⟩
    · rintro _ ⟨_, ⟨p, ⟨X, hx, hp⟩, rfl⟩, ht⟩
      exact ⟨_, ⟨p, ⟨X, j hx, hp⟩, rfl⟩, ht⟩
  rw [reg_eq_lift hu (union_lower h), reg_eq_lift hu (union_lower (j.trans h)), eq]

theorem generated_sub (hu : ∀ s, Free (U s)) (x : RealCode U) :
    RegularSub U (generated x) where
  regular := event_regular x
  neg := by rintro _ ⟨q, rfl⟩; exact ⟨q.neg, rfl⟩
  join {Z} i := by
    by_cases h : Z.Nonempty
    · obtain ⟨f, hf, e⟩ := countable_subjoin hu (i.trans (event_regular x)) h
      choose q hq using (show ∀ n, ∃ q : Query, q.event x = f n from fun n => i (hf n))
      refine ⟨.any q, ?_⟩
      rw [Query.event, e, funext hq]
    · rw [not_nonempty_iff_eq_empty.mp h, sUnion_empty, show reg (∅ : Region U) = ∅ from ro_empty _]
      exact ⟨.no, rfl⟩

/-- One ground code for every coordinate of the output real. -/
def CanRead (x y : RealCode U) (A : Region U) : Prop :=
  ∃ Q : Node → Query, ∀ s, A ∩ (x s).val = A ∩ (Q s).event y

theorem canRead_iff {x y : RealCode U} (hu : ∀ s, Free (U s)) (ha : A ∈ RO U) :
    CanRead x y A ↔ Recovery (generated x) (generated y) A := by
  constructor
  · rintro ⟨q, h⟩
    exact carried_le (readable_regular (generated_sub hu y) ha)
      (show Carried x _ from fun s => ⟨(x s).property, _, ⟨q s, rfl⟩, h s⟩)
  · intro h
    have ex (s : Node) : ∃ q : Query, A ∩ (x s).val = A ∩ q.event y := by
      obtain ⟨_, _, ⟨q, rfl⟩, k⟩ := h (carried_self x s)
      exact ⟨q, k⟩
    exact Classical.axiomOfChoice ex

end Stems

#print axioms Stems.carried_self
#print axioms Stems.carried_le
#print axioms Stems.event_regular
#print axioms Stems.union_lower
#print axioms Stems.countable_subjoin
#print axioms Stems.generated_sub
#print axioms Stems.canRead_iff
