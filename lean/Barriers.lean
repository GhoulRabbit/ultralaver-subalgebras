import WeakPoints

/-!
# A simultaneous separating tree

At a node v, choose clopens B(v,n) containing v but missed by the nth
non-stem ultrafilter. A child i retains all these restrictions up through
the depth of v. It also keeps, up through i, all restrictions it happens
to satisfy. The latter rule deals with a nonprincipal first-digit law.
Each finite path has only finitely many inherited restrictions.
-/

namespace Stems

open Set

variable {U : System} {Z : ℕ → Ultrafilter Node}

structure Barriers (U : System) (Z : ℕ → Ultrafilter Node) where
  B : Node → ℕ → Set Node
  cl : ∀ v n, Cl U (B v n)
  contains : ∀ v n, v ∈ B v n
  misses : ∀ v n, Away U (Z n) → B v n ∉ Z n
  allowed : Node → Set ℕ
  large : ∀ v, allowed v ∈ U v
  unique : ∀ v n, Free ((Z n).map (first v)) → allowed v ∈ (Z n).map (first v) →
    (Z n).map (first v) = U v

theorem barriers (hw : ∀ s, WeakP (U s)) (Z : ℕ → Ultrafilter Node) :
    Nonempty (Barriers U Z) := by
  classical
  have ex (v : Node) (n : ℕ) :
      ∃ X ∈ Algebra U, v ∈ X ∧ (Away U (Z n) → X ∉ Z n) := by
    by_cases k : Away U (Z n)
    · obtain ⟨X, hx, h, j⟩ := k v
      exact ⟨X, hx, h, fun _ => j⟩
    · exact ⟨_, (algebra_complete U).top, mem_univ _, fun j => (k j).elim⟩
  choose B h using ex
  choose A k using fun v => hw v (fun n => (Z n).map (first v))
  exact ⟨⟨B, fun v n => (h v n).1, fun v n => (h v n).2.1, fun v n => (h v n).2.2,
    A, fun v => (k v).1, fun v => (k v).2⟩⟩

namespace Barriers

variable (P : Barriers U Z)

/-- A finite intersection, written as a bounded universal quantifier. -/
def protect (v t : Node) (m : ℕ) : Set Node :=
  {w | ∀ n ≤ m, t ∈ P.B v n → w ∈ P.B v n}

theorem protects (v t m) : t ∈ P.protect v t m := fun _ _ k => k

theorem protect_cl (v t m) : Cl U (P.protect v t m) := by
  induction m with
  | zero =>
    by_cases k : t ∈ P.B v 0
    · have e : P.protect v t 0 = P.B v 0 := by
        ext w
        refine ⟨fun h => h 0 le_rfl k, ?_⟩
        intro h n hn _
        rwa [Nat.eq_zero_of_le_zero hn]
      rw [e]
      exact P.cl _ _
    · have e : P.protect v t 0 = univ := by
        ext w
        refine ⟨fun _ => mem_univ _, ?_⟩
        intro _ n hn h
        rw [Nat.eq_zero_of_le_zero hn] at h
        exact (k h).elim
      rw [e]
      exact (algebra_complete U).top
  | succ m ih =>
    by_cases k : t ∈ P.B v (m + 1)
    · have e : P.protect v t (m + 1) = P.protect v t m ∩ P.B v (m + 1) := by
        ext w
        refine ⟨fun h => ⟨fun n hn => h n (Nat.le_succ_of_le hn), h _ le_rfl k⟩, ?_⟩
        intro h n hn h'
        rcases Nat.eq_or_lt_of_le hn with rfl | hl
        · exact h.2
        · exact h.1 _ (Nat.le_of_lt_succ hl) h'
      rw [e]
      exact ih.inter (P.cl _ _)
    · have e : P.protect v t (m + 1) = P.protect v t m := by
        ext w
        refine ⟨fun h n hn => h n (Nat.le_succ_of_le hn), ?_⟩
        intro h n hn h'
        rcases Nat.eq_or_lt_of_le hn with rfl | hl
        · exact (k h').elim
        · exact h _ (Nat.le_of_lt_succ hl) h'
      rwa [e]

def keep (r : Node) : Node → Set Node
  | [] => univ
  | i :: v => if r.length ≤ v.length then
      keep r v ∩ P.protect v (i :: v) (max v.length i) else univ

theorem keep_cl (r t) : Cl U (P.keep r t) := by
  induction t with
  | nil => exact (algebra_complete U).top
  | cons i v ih =>
    rw [keep]
    split
    · exact ih.inter (P.protect_cl _ _ _)
    · exact (algebra_complete U).top

theorem keep_root (r) : r ∈ P.keep r r := by
  cases r with
  | nil => exact mem_univ _
  | cons i v =>
    rw [keep, if_neg (show ¬ (i :: v).length ≤ v.length from Nat.not_succ_le_self _)]
    exact mem_univ _

theorem keep_sub (r : Node) {s t : Node} (h : s <:+ t) : P.keep r t ⊆ P.keep r s := by
  induction t with
  | nil =>
    have e : s = [] := h.eq_of_length_le (Nat.zero_le _)
    rw [e]
  | cons i t ih =>
    rcases List.suffix_cons_iff.mp h with rfl | k
    · exact Subset.refl _
    · have i' : P.keep r (i :: t) ⊆ P.keep r t := by
        rw [keep]
        split
        · exact inter_subset_left
        · rename_i hn
          cases t with
          | nil => exact Subset.refl _
          | cons j v =>
            rw [keep, if_neg (show ¬r.length ≤ v.length from fun h' => hn (Nat.le_succ_of_le h'))]
      exact i'.trans (ih k)

def test (r : Node) : Set Node := {w | ∀ i v, w = i :: v →
    i ∈ P.allowed v ∧ w ∈ P.keep r v ∧ w ∈ P.protect v v v.length}

def tree (r : Node) : Set Node := {t | Grow r (P.test r) t}

variable {r v t : Node} {i n : ℕ}

theorem kept (h : t ∈ P.tree r) : t ∈ P.keep r t := by
  change Grow _ _ _ at h
  cases h with
  | root => exact P.keep_root _
  | @step v i hg ht =>
    rw [keep, if_pos hg.length]
    exact ⟨(ht i v rfl).2.1, P.protects _ _ _⟩

theorem tree_open (r) : Opened U (P.tree r) := by
  intro v hv
  have h₁ := (P.keep_cl r v).1 v (P.kept hv)
  have h₂ := (P.protect_cl v v v.length).1 v (P.protects _ _ _)
  refine large_mono (large_inter (P.large v) (large_inter h₁ h₂)) ?_
  intro i hi
  apply Grow.step hv
  intro j t eq
  obtain ⟨rfl, rfl⟩ := List.cons.inj eq
  exact hi

theorem edge (hv : v ∈ P.tree r) (ht : t ∈ P.tree r) (hi : i :: v <:+ t) :
    i ∈ P.allowed v ∧ i :: v ∈ P.protect v v v.length := by
  have hg : Grow r (P.test r) (i :: v) := Grow.between ht hi
    ((Grow.beyond hv).trans (List.suffix_cons i v))
  have hn : i :: v ≠ r := by
    intro he
    have k := Grow.length hv
    rw [← he] at k
    exact Nat.not_succ_le_self v.length k
  have hk : i :: v ∈ P.test r := by
    cases hg with
    | root => exact (hn rfl).elim
    | step _ h => exact h
  exact ⟨(hk i v rfl).1, (hk i v rfl).2.2⟩

theorem inherited (hv : v ∈ P.tree r) (ht : t ∈ P.tree r) (hi : i :: v <:+ t)
    (hn : n ≤ max v.length i) (h : i :: v ∈ P.B v n) : t ∈ P.B v n := by
  have k := P.keep_sub r hi (P.kept ht)
  rw [keep, if_pos (Grow.length hv)] at k
  exact k.2 n hn h

end Barriers

end Stems

#print axioms Stems.barriers
#print axioms Stems.Barriers.protects
#print axioms Stems.Barriers.protect_cl
#print axioms Stems.Barriers.keep_cl
#print axioms Stems.Barriers.keep_root
#print axioms Stems.Barriers.keep_sub
#print axioms Stems.Barriers.kept
#print axioms Stems.Barriers.tree_open
#print axioms Stems.Barriers.edge
#print axioms Stems.Barriers.inherited
