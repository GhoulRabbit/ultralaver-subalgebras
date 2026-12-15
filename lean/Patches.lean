import Cuts

/-!
# A direct refinement which reads a name and records state changes

The restrictions from the markers, finite arrival sets and the reading
fronts all hold on the same open patch. A nonempty initial segment of a
history has a first occurrence among the ancestors of the current stem.
The last state bounds this finite set of first occurrences.
-/

namespace Stems

open Set

variable {U : System} {C : Family} {B : Cuts U} {P : Presentation U C}

structure Patch (P : Presentation U C) (B : Cuts U) where
  r : Node
  R : B.Reading
  E : Choices
  finite : ∀ c, (P.arrivals E c).Finite
  Z : Set Node
  opened : Opened U {s | Grow r Z s}
  sub : {s | Grow r Z s} ⊆ P.tree r univ
  edge : ∀ i s, i :: s ∈ Z → i ∈ E s ∧ i ∈ R.E s

theorem patch (P : Presentation U C) (hp : ∀ s, PPoint (U s)) (B : Cuts U) (r : Node) :
    ∃ T : Patch P B, T.r = r := by
  obtain ⟨E, hE, he⟩ := P.finite_arrivals hp
  obtain ⟨R⟩ := B.reading
  let Z := {t ∈ P.tree r univ | ∀ i s, t = i :: s → i ∈ E s ∧ i ∈ R.E s}
  have hs : {s | Grow r Z s} ⊆ P.tree r univ := by
    intro s k
    change Grow r Z s at k
    cases k with
    | root => exact P.root_mem _ _
    | step _ h => exact h.1
  refine ⟨⟨r, R, E, he, Z, ?_, hs, fun i s h => h.2 i s rfl⟩, rfl⟩
  intro s k
  have hu := P.tree_open P.sub.top (mem_univ r) s (hs k)
  refine large_mono (large_inter hu (large_inter (hE s) (R.large s))) ?_
  rintro i ⟨hi, h⟩
  refine Grow.step k ⟨hi, ?_⟩
  intro j t e
  obtain ⟨rfl, rfl⟩ := List.cons.inj e
  exact h

theorem Presentation.hist_length (P : Presentation U C) (n : ℕ) (s : Node) :
    (P.hist n s).length ≤ s.length := by
  induction s with
  | nil => exact le_rfl
  | cons i s ih =>
    rw [Presentation.hist, List.length_cons]
    split
    · exact Nat.zero_le _
    split
    · exact Nat.le_succ_of_le ih
    · rw [List.length_append]
      exact Nat.succ_le_succ ih

namespace Patch

variable (T : Patch P B) {s t : Node} {v : Word} {n k : ℕ}

def area : Set Node := {s | Grow T.r T.Z s}

def read (s : Node) := P.hist T.r.length s

theorem root : T.r ∈ T.area := Grow.root

theorem inherits (hs : s ∈ T.area) (ht : t ∈ T.area) (i : s <:+ t)
    (hn : n ≤ s.length) (h : s ∈ B.b n k) : t ∈ B.b n k := by
  change Grow _ _ _ at ht
  induction ht with
  | root =>
    rw [← i.eq_of_length_le (Grow.length hs)]
    exact h
  | @step t j _ hj ih =>
    rcases List.suffix_cons_iff.mp i with rfl | i
    · exact h
    · exact T.R.stable t j (T.edge _ _ hj).2 n (hn.trans i.length_le) k (ih i)

def seen (v : Word) : Set Node :=
  {s ∈ T.area | T.read s = v ∧ s ∈ P.arrivals T.E (lastAt (P.a T.r) v)}

theorem seen_finite (v) : (T.seen v).Finite := (T.finite _).subset (fun _ j => j.2.2)

theorem first_seen (ht : t ∈ T.area) (hv : v ≠ []) (h : v <+: T.read t) :
    ∃ s ∈ T.seen v, s <:+ t := by
  unfold read at h
  change Grow _ _ _ at ht
  induction ht with
  | root =>
    rw [P.hist_root] at h
    exact (hv (List.prefix_nil.mp h)).elim
  | @step s i hs hi ih =>
    have sub (k : v <+: P.hist T.r.length s) : ∃ t ∈ T.seen v, t <:+ i :: s := by
      obtain ⟨t, ht, j⟩ := ih k
      exact ⟨t, ht, j.trans (List.suffix_cons i s)⟩
    rw [P.hist_step hs.length] at h
    split at h
    · exact sub h
    · rename_i hne
      rcases one_step h with hj | rfl
      · exact sub hj
      · refine ⟨_, ⟨Grow.step hs hi, ?_, ?_⟩, List.suffix_rfl⟩
        · unfold read
          rw [P.hist_step hs.length, if_neg hne]
        · rw [lastAt_step]
          exact ⟨s, i, (T.edge _ _ hi).1, rfl, rfl, Ne.symm hne⟩

theorem seen_length (hs : s ∈ T.seen v) : v.length ≤ s.length :=
  hs.2.1 ▸ P.hist_length T.r.length s

end Patch

end Stems

#print axioms Stems.patch
#print axioms Stems.Presentation.hist_length
#print axioms Stems.Patch.root
#print axioms Stems.Patch.inherits
#print axioms Stems.Patch.seen_finite
#print axioms Stems.Patch.first_seen
#print axioms Stems.Patch.seen_length
