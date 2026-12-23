import ProjectedNames

/-!
# One projected strict bound for a sequence of ambient functions

At coordinate n it suffices to bound rows 0 through n. The coordinate
threshold for the local estimate is the rank of the original stem, the
same for all rows. All cuts of the strict bound are in the subalgebra.
-/

namespace Stems
open Set

variable {U : System} {D : Set (Region U)} {G : Region U}

def initialRows (n : ℕ) : Set Node :=
  (fun i => List.replicate i (0 : ℕ)) '' Set.Iic n

theorem initialRows_finite (n) : (initialRows n).Finite :=
  by
    have h : Set.Iic n ⊆ (↑(Finset.range (n+1)) : Set ℕ) := fun _ i =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le i)
    exact ((Finset.finite_toSet _).subset h).image _

def initialMax (d : RegularSub U D) (F : ℕ → FunctionName D) : FunctionName D where
  cut n k := jointly (fun s => F s.length) (initialRows n) n k
  member n k := jointly_member d _ (initialRows_finite n) n k
  increasing n := fun _ _ j _ h s hs => (F s.length).increasing n j (h s hs)
  total n := by
    apply eq_univ_of_forall
    intro _ q _
    obtain ⟨r, j, k, hr⟩ := jointly_decide d (fun s => F s.length) (initialRows_finite n) n q
    exact ⟨r, mem_iUnion.mpr ⟨k, hr⟩, j⟩

theorem cut_initialMax (d : RegularSub U D) (F : ℕ → FunctionName D)
    {i n : ℕ} (j : i ≤ n) (k : ℕ) : (initialMax d F).cut n k ⊆ (F i).cut n k := by
  intro t ht
  simpa only [List.length_replicate] using ht (List.replicate i 0) ⟨i, j, rfl⟩

def plusOne (d : RegularSub U D) (f : FunctionName D) : FunctionName D where
  cut n k := match k with
    | 0 => ∅
    | l+1 => f.cut n l
  member n k := by cases k with
    | zero => exact d.empty
    | succ l => exact f.member n l
  increasing n := by
    intro i j h
    cases i with
    | zero => exact empty_subset _
    | succ a =>
      cases j with
      | zero => exact (Nat.not_succ_le_zero _ h).elim
      | succ b => exact f.increasing n (Nat.le_of_succ_le_succ h)
  total n := by
    apply eq_univ_of_forall
    intro _ q _
    obtain ⟨r, j, l, hr⟩ := f.decide n q
    exact ⟨r, mem_iUnion.mpr ⟨l+1, hr⟩, j⟩

theorem Reads.plus_one (d : RegularSub U D) {f : FunctionName D} {x : ℕ → ℕ}
    (h : Reads G f x) : Reads G (plusOne d f) (fun n => x n + 1) := by
  intro n k
  cases k with
  | zero =>
    constructor
    · exact fun j => (Nat.not_succ_le_zero _ j).elim
    · rintro ⟨_, _, j⟩
      exact j.elim
  | succ l => exact Nat.succ_le_succ_iff.trans (h n l)

theorem strict_diagonal (hu : ∀ s, Free (U s)) (hp : ∀ s, PPoint (U s))
    (d : RegularSub U D) (F : ℕ → FunctionName (RO U)) :
    ∃ g : FunctionName D, ∀ p : Cond U, ∀ r, AtStem U p.val r →
      ∃ q : Cond U, q ≤ p ∧ AtStem U q.val r ∧
        ∀ n ≥ rankStem r, ∀ i ≤ n, ∀ k, ∀ t : Cond U, t ≤ q → t ∈ diffuse D →
          t ∈ g.cut n k → ∃ l < k, t ∈ (F i).cut n l := by
  obtain ⟨g, _, _, h⟩ := simultaneous_local_bounds hu hp d (initialMax (ro_regular U) F)
  refine ⟨plusOne d g, ?_⟩
  intro p r a
  obtain ⟨q, j, b, _, z⟩ := h p r a
  refine ⟨q, j, b, ?_⟩
  intro n l i m k t u v w
  cases k with
  | zero => exact w.elim
  | succ k => exact ⟨k, Nat.lt_succ_self k, cut_initialMax (ro_regular U) F m k
      (z n l k t u v w)⟩

end Stems

#print axioms Stems.initialRows_finite
#print axioms Stems.cut_initialMax
#print axioms Stems.Reads.plus_one
#print axioms Stems.strict_diagonal
