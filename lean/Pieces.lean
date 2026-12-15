import Renumber

/-!
# Local representations and a disjoint countable cover

The support of a local representation is the least member of C containing
the restricted tree. Testing intersections against the selected states
reflects order on that support. At step n of the cover we take care of
the nth nonroot stem and leave a nonempty clopen remainder. The root is
already determined by its children.
-/

namespace Stems

open Set

structure Piece (U : System) (C : Family) where
  carrier : Set Node
  mem : carrier ∈ C
  V : System
  f : Node → Node
  free : ∀ s, Free (V s)
  src : Node → Node
  image : ∀ s, RK (V s) (U (src s))
  positive : ∀ s, 0 < (src s).length
  strict : ∀ s i, (src s).length < (src (i :: s)).length
  inside : ∀ s, f s ∈ carrier
  pull : ∀ {Y}, Y ∈ C → Cl V (f ⁻¹' Y)
  onto : ∀ {Y}, Cl V Y → ∃ Z ∈ C, f ⁻¹' Z = Y
  dense : ∀ {Z}, Z ∈ C → (carrier ∩ Z).Nonempty → ∃ s, f s ∈ Z

variable {U : System} {C : Family} {r : Node} {X Y : Set Node}

theorem Presentation.local_piece (P : Presentation U C) (hx : X ∈ C) (hr : r ∈ X)
    (hpos : 0 < r.length) :
    ∃ p : Piece U C, r ∈ p.carrier ∧ p.carrier ⊆ X := by
  obtain ⟨E⟩ := P.numbering hx hr
  obtain ⟨g, hk, hl, hj⟩ := P.source_clock E hx hr
  have ht := P.tree_open hx hr
  let S := proj U C (P.tree r X)
  have hs : S ∈ C := P.sub.proj_mem _
  have i : P.tree r X ⊆ S := ht.le_proj C
  have hf (s) : P.state E s ∈ S := by
    obtain ⟨t, h, e⟩ := E.mem s
    unfold state
    rw [← e, P.state_hist h, P.rep.same hs]
    exact i h
  have hd (Z) (hz : Z ∈ C) (hk : (S ∩ Z).Nonempty) : ∃ s, P.state E s ∈ Z := by
    by_contra hn
    have hj : P.tree r X ⊆ Zᶜ := by
      intro t h k
      obtain ⟨s, e⟩ := E.onto (v := P.hist r.length t) ⟨t, h, rfl⟩
      refine hn ⟨s, ?_⟩
      unfold state
      rwa [e, P.state_hist h, P.rep.same hz]
    obtain ⟨x, h₁, h₂⟩ := hk
    exact P.sub.proj_sub (P.sub.neg hz) hj h₁ h₂
  exact ⟨⟨S, hs, P.labels E, P.state E, P.labels_free E hx hr, g, hk,
    fun s => lt_of_lt_of_le hpos (hl s), hj, hf, fun hy => P.state_pull E hx hr hy, fun hy => P.state_surjective E hx hr hy,
    fun {Z} => hd Z⟩, i (P.root_mem _ _), P.sub.proj_sub hx (P.tree_sub hr)⟩

theorem proper_part (h : CompleteSub U C) (hs : Splits C) (hx : X ∈ C) (hr : r ∈ X) :
    ∃ Y ∈ C, r ∈ Y ∧ Y ⊂ X := by
  obtain ⟨Y, hy, ⟨t, ht⟩, hi⟩ := hs X hx ⟨_, hr⟩
  by_cases k : r ∈ Y
  · exact ⟨Y, hy, k, hi⟩
  · refine ⟨_, h.meet hx (h.neg hy), ⟨hr, k⟩, inter_subset_left, ?_⟩
    intro q
    exact (q (hi.1 ht)).2 ht

def Part (C : Family) := {X : Set Node // X ∈ C ∧ X.Nonempty}

theorem Presentation.next_piece (P : Presentation U C) (A : Part C) (t : Node) :
    ∃ p : Piece U C, p.carrier ⊂ A.val ∧ (t ∈ A.val → 0 < t.length → t ∈ p.carrier) := by
  obtain ⟨r, hr, hpos, k⟩ : ∃ r ∈ A.val, 0 < r.length ∧ (t ∈ A.val → 0 < t.length → r = t) := by
    by_cases q : t ∈ A.val ∧ 0 < t.length
    · exact ⟨t, q.1, q.2, fun _ _ => rfl⟩
    · obtain ⟨r, hr⟩ := A.property.2
      obtain ⟨i, hi⟩ := large_exists ((P.sub.cl A.property.1).1 r hr)
      exact ⟨i :: r, hi, Nat.succ_pos _, fun z m => (q ⟨z, m⟩).elim⟩
  obtain ⟨Y, hy, hry, hi⟩ := proper_part P.sub P.split A.property.1 hr
  obtain ⟨p, hp, j⟩ := P.local_piece hy hry hpos
  exact ⟨p, ⟨j.trans hi.1, fun h => hi.2 (h.trans j)⟩, fun ht hm => k ht hm ▸ hp⟩

structure Cover (U : System) (C : Family) where
  piece : ℕ → Piece U C
  apart : ∀ {m n t}, t ∈ (piece m).carrier → t ∈ (piece n).carrier → m = n
  covers : ∀ t : Node, 0 < t.length → ∃ n, t ∈ (piece n).carrier

theorem Presentation.cover (P : Presentation U C) : Nonempty (Cover U C) := by
  classical
  obtain ⟨e, he⟩ := (countable_univ (α := Node)).exists_eq_range ⟨[], mem_univ _⟩
  choose choosePiece h using P.next_piece
  let start : Part C := ⟨univ, P.sub.top, ⟨[], mem_univ _⟩⟩
  have hex (A : Part C) (n : ℕ) : (A.val ∩ (choosePiece A (e n)).carrierᶜ).Nonempty := by
    obtain ⟨t, ht, k⟩ := exists_of_ssubset (h A (e n)).1
    exact ⟨t, ht, k⟩
  let step (n : ℕ) (A : Part C) : Part C :=
    ⟨_, P.sub.meet A.property.1 (P.sub.neg (choosePiece A (e n)).mem), hex A n⟩
  let R (n : ℕ) : Part C := Nat.rec (motive := fun _ => Part C) start step n
  let p (n : ℕ) := choosePiece (R n) (e n)
  have eq (n) : (R (n + 1)).val = (R n).val ∩ (p n).carrierᶜ := rfl
  have sub (n) : (p n).carrier ⊆ (R n).val := (h (R n) (e n)).1.1
  have mono {m n : ℕ} (k : m ≤ n) : (R n).val ⊆ (R m).val := by
    induction k with
    | refl => exact Subset.refl _
    | @step n _ ih =>
      rw [eq]
      exact inter_subset_left.trans ih
  have dis {m n : ℕ} {t : Node} (k : m < n) (hm : t ∈ (p m).carrier)
      (hn : t ∈ (p n).carrier) : False := by
    have ht := mono (show m + 1 ≤ n from k) (sub n hn)
    rw [eq] at ht
    exact ht.2 hm
  refine ⟨⟨p, ?_, ?_⟩⟩
  · intro m n t hm hn
    rcases lt_trichotomy m n with k | k | k
    · exact (dis k hm hn).elim
    · exact k
    · exact (dis k hn hm).elim
  · intro t hm
    by_contra k
    have hr (n) : t ∈ (R n).val := by
      induction n with
      | zero => exact mem_univ _
      | succ n ih =>
        rw [eq]
        exact ⟨ih, fun h => k ⟨n, h⟩⟩
    have ht : t ∈ range e := he ▸ mem_univ _
    obtain ⟨n, rfl⟩ := ht
    exact k ⟨n, (h _ _).2 (hr n) hm⟩

end Stems

#print axioms Stems.Presentation.local_piece
#print axioms Stems.proper_part
#print axioms Stems.Presentation.next_piece
#print axioms Stems.Presentation.cover
