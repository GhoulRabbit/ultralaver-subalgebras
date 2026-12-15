import HistBounds

/-!
# Compactness of finite arrival sets

Suppose a growing chain of histories always admits an undecided arrival.
Call a stem frequent if it lies below infinitely many chosen arrivals.
For any prescribed larger depth, the finitely many first arrivals at a
sufficiently long history cover the tail. A frequent stem therefore has
a longer frequent extension and hence a frequent child. This contradicts
the bar in the construction of the reading patch.
-/

namespace Stems.Patch

open Set

variable {U : System} {C : Family} {B : Cuts U} {P : Presentation U C}
variable (T : Patch P B) {Y : Set Node} {s : Node}

def over (x : ℕ → Node) (s : Node) : Set ℕ := {m | s <:+ x m}

theorem frequent_extension (x : ℕ → Node) (hx : ∀ m, x m ∈ T.area)
    (hl : ∀ m, m < (T.read (x m)).length)
    (he : ∀ j m : ℕ, j ≤ m → T.read (x j) <+: T.read (x m))
    (h : (over x s).Infinite) (j : ℕ) (hj : s.length ≤ j) :
    ∃ t ∈ T.area, s <:+ t ∧ j < t.length ∧ (over x t).Infinite := by
  let A := {t ∈ T.seen (T.read (x j)) | s <:+ t}
  have fin : A.Finite := (T.seen_finite _).subset (fun _ k => k.1)
  have more (t) (ht : t ∈ A) : j < t.length :=
    lt_of_lt_of_le (hl j) (T.seen_length ht.1)
  by_contra k
  have thin (t) (ht : t ∈ A) : (over x t).Finite :=
    not_not.mp (fun hi => k ⟨t, ht.1.1, ht.2, more t ht, hi⟩)
  have f := ((Finset.range j).finite_toSet).union (fin.biUnion thin)
  apply h
  refine f.subset ?_
  intro m hm
  by_cases l : m < j
  · exact Or.inl (Finset.mem_range.mpr l)
  have hn : T.read (x j) ≠ [] := by
    intro e
    have u := hl j
    rw [e] at u
    exact Nat.not_lt_zero _ u
  obtain ⟨t, ht, i⟩ := T.first_seen (hx m) hn (he j m (Nat.le_of_not_lt l))
  have e : s <:+ t := by
    rcases List.suffix_or_suffix_of_suffix hm i with a | b
    · exact a
    · have u := (hl j).trans_le (T.seen_length ht)
      exact (Nat.not_le_of_gt (lt_of_le_of_lt hj u) b.length_le).elim
  exact Or.inr (mem_iUnion.mpr ⟨t, mem_iUnion.mpr ⟨⟨ht, e⟩, i⟩⟩)

theorem grow_test {r t : Node} {Z : Set Node} (h : Grow r Z t) (k : t ≠ r) :
    t ∈ Z := by
  cases h with
  | root => exact (k rfl).elim
  | step _ i => exact i

theorem controls_dense (n : ℕ) (hy : Opened U Y) (i : Y ⊆ T.area) (hne : Y.Nonempty) :
    ∃ s ∈ Y, T.Controls n (T.read s) := by
  by_contra k
  obtain ⟨x, hx, hb, hl, he⟩ := T.bad_chain n hy i hne (fun s hs hd => k ⟨s, hs, hd⟩)
  let F := {s ∈ T.area | n ≤ s.length ∧ (over x s).Infinite}
  have hF : F ⊆ (B.decided n)ᶜ := by
    rintro s ⟨hs, hn, hf⟩ h'
    obtain ⟨m, j⟩ := hf.nonempty
    obtain ⟨a, ha⟩ := mem_iUnion.mp h'
    exact hb m (mem_iUnion.mpr ⟨a, T.inherits hs (hx m) j hn ha⟩)
  have hk : Continues T.R.E F := by
    rintro s ⟨hs, hn, hf⟩
    obtain ⟨t, ht, j, l, h'⟩ := T.frequent_extension x hx hl he hf s.length le_rfl
    have hn' : t ≠ s := fun e => Nat.ne_of_gt l (congrArg List.length e)
    let a := first s t
    have v : a :: s <:+ t := first_below j hn'
    have g : Grow T.r T.Z (a :: s) := Grow.between ht v
      ((Grow.beyond hs).trans (List.suffix_cons a s))
    have ne : a :: s ≠ T.r := by
      intro e
      have j' := Grow.length hs
      rw [← e] at j'
      exact Nat.not_succ_le_self _ j'
    have z : a :: s ∈ T.Z := grow_test g ne
    exact ⟨a, (T.edge _ _ z).2, g, Nat.le_succ_of_le hn, h'.mono (fun _ h => v.trans h)⟩
  have eq := T.R.bar n F hF (fun _ h => h.2.1) hk
  have hr : (over x T.r).Infinite :=
    infinite_univ.mono (fun m _ => Grow.beyond (hx m))
  obtain ⟨t, ht, _, l, h'⟩ :=
    T.frequent_extension x hx hl he hr (max T.r.length n) (le_max_left _ _)
  have ht' : t ∈ F := ⟨ht, le_trans (le_max_right _ _) l.le, h'⟩
  rw [eq] at ht'
  exact ht'

end Stems.Patch

#print axioms Stems.Patch.frequent_extension
#print axioms Stems.Patch.grow_test
#print axioms Stems.Patch.controls_dense
