import Evaluate
import ReadingCodes

/-!
# Evaluation on directed families

All uses of genericity below are relative to indicated countable
families of dense sets. Such requirements have witnesses through every
condition. No filter generic over the entire formal universe is assumed.
-/

namespace Stems
open Set

variable {U : System} {G A B : Region U}

def Hits (G A : Region U) := (G ∩ A).Nonempty
def GoodTests (T : Set (Region U)) := T.Countable ∧ ∀ X ∈ T, DenseBelow X
def Passes (G : Region U) (T : Set (Region U)) := ∀ X ∈ T, Hits G X

theorem GoodTests.union {S T : Set (Region U)} (hs : GoodTests S) (ht : GoodTests T) :
    GoodTests (S ∪ T) :=
  ⟨hs.1.union ht.1, fun X h => h.elim (hs.2 X) (ht.2 X)⟩

theorem Passes.sub {S T : Set (Region U)} (h : Passes G T) (i : S ⊆ T) :
    Passes G S := fun X k => h X (i k)

theorem test_family {I : Type} [Countable I] {T : I → Set (Region U)}
    (h : ∀ i, GoodTests (T i)) : GoodTests (⋃ i, T i) := by
  refine ⟨countable_iUnion (fun i => (h i).1), ?_⟩
  intro D k
  obtain ⟨i, hi⟩ := mem_iUnion.mp k
  exact (h i).2 D hi

theorem test_range {I : Type} [Countable I] {f : I → Region U} (h : ∀ i, DenseBelow (f i)) :
    GoodTests (range f) := by
  refine ⟨countable_range f, ?_⟩
  rintro _ ⟨i, rfl⟩
  exact h i

theorem witness_tests {T : Set (Region U)} (h : GoodTests T) (p : Cond U) :
    ∃ G : Region U, p ∈ G ∧ CompatibleBase G ∧ Passes G T := by
  classical
  have he : (insert (univ : Region U) T).Countable := h.1.insert _
  obtain ⟨f, hf⟩ := he.exists_eq_range (insert_nonempty _ _)
  have hd (n) : DenseBelow (f n) := by
    have j : f n ∈ insert (univ : Region U) T := by rw [hf]; exact mem_range_self _
    rcases mem_insert_iff.mp j with j | j
    · rw [j]
      exact fun q => ⟨q, mem_univ _, le_rfl⟩
    · exact h.2 _ j
  choose next hn hle using (show ∀ n, ∀ p : Cond U, ∃ q ∈ f n, q ≤ p from hd)
  let a : ℕ → Cond U := Nat.rec p (fun n q => next n q)
  have mono : Antitone a := antitone_nat_of_succ_le (fun n => hle n (a n))
  refine ⟨range a, ⟨0, rfl⟩, ?_, ?_⟩
  · rintro _ ⟨n, rfl⟩ _ ⟨m, rfl⟩
    exact ⟨_, mem_range_self (max n m), mono (le_max_left _ _), mono (le_max_right _ _)⟩
  · intro D k
    have j : D ∈ range f := by rw [← hf]; exact mem_insert_of_mem _ k
    obtain ⟨n, rfl⟩ := j
    exact ⟨a (n+1), ⟨n+1, rfl⟩, hn n (a n)⟩

theorem Hits.mono (h : Hits G A) (i : A ⊆ B) : Hits G B :=
  (show (G ∩ A).Nonempty from h).mono (inter_subset_inter (Subset.refl _) i)

theorem Hits.both (h : CompatibleBase G) (la : Lower A) (lb : Lower B)
    (ha : Hits G A) (hb : Hits G B) : Hits G (A ∩ B) := by
  obtain ⟨p, hp, k⟩ := ha
  obtain ⟨q, hq, j⟩ := hb
  obtain ⟨r, hr, i, l⟩ := h p hp q hq
  exact ⟨r, hr, la i k, lb l j⟩

def decision (A : Region U) := A ∪ negative A

theorem decision_dense (A : Region U) : DenseBelow (decision A) := by
  intro p
  by_cases k : ∃ q ∈ A, q ≤ p
  · obtain ⟨q, hq, i⟩ := k
    exact ⟨q, Or.inl hq, i⟩
  · exact ⟨p, Or.inr (fun q i hq => k ⟨q, hq, i⟩), le_rfl⟩

theorem decision_tests (A : Region U) : GoodTests {decision A} :=
  ⟨countable_singleton _, fun _ k => (mem_singleton_iff.mp k).symm ▸ decision_dense A⟩

theorem Hits.no_neg (h : CompatibleBase G) (l : Lower A) (ha : Hits G A) :
    ¬ Hits G (negative A) := by
  intro j
  obtain ⟨_, _, hp, k⟩ := Hits.both h l (negative_lower A) ha j
  exact k _ le_rfl hp

theorem hits_neg (h : CompatibleBase G) (l : Lower A) (k : Hits G (decision A)) :
    Hits G (negative A) ↔ ¬ Hits G A := by
  refine ⟨fun j i => Hits.no_neg h l i j, ?_⟩
  intro i
  obtain ⟨p, hp, e | e⟩ := k
  · exact (i ⟨p, hp, e⟩).elim
  · exact ⟨p, hp, e⟩

theorem hits_reg (h : CompatibleBase G) (l : Lower A) (k : Hits G (decision A)) :
    Hits G (reg A) ↔ Hits G A := by
  refine ⟨?_, fun j => j.mono (reg_le l)⟩
  intro j
  by_contra i
  have t := (hits_neg h l k).mpr i
  obtain ⟨p, _, hp, hx⟩ := Hits.both h (reg_lower A) (negative_lower A) j t
  obtain ⟨q, hq, k⟩ := hp p le_rfl
  exact hx q k hq

end Stems

#print axioms Stems.GoodTests.union
#print axioms Stems.Passes.sub
#print axioms Stems.test_family
#print axioms Stems.test_range
#print axioms Stems.witness_tests
#print axioms Stems.Hits.mono
#print axioms Stems.Hits.both
#print axioms Stems.decision_dense
#print axioms Stems.decision_tests
#print axioms Stems.Hits.no_neg
#print axioms Stems.hits_neg
#print axioms Stems.hits_reg
