import TraceRecovery

/-!
# Recovery of the projected generic filter

A single ground event only needs one dense test: the branch lies on a
tree deciding that event. Two ultralaver conditions sharing a branch
are compatible, by intersecting their traces past the two stems.
-/

namespace Stems
open Set

variable {U V : System} {D : Set (Region U)} {G : Region U}
variable (d : RegularSub U D) (hv : ∀ t, Free (V t)) (e : D ≃o RO V)

include hv in
theorem long_on_tree {f : ℕ → ℕ} {p : Cond V} (h : crosses p f)
    {r : Node} (k : AtStem V p.val r) (n : ℕ) (i : r.length ≤ n) :
    seg f n ∈ trace p := by
  apply (trace_iff hv k).mpr
  refine ⟨h n, ?_⟩
  rcases k.2.1 _ (h n) with l | l
  · rw [l.eq_of_length_le (by rw [seg_length]; exact i)]
  · exact l

include hv in
theorem crosses_overlap {f : ℕ → ℕ} {p q : Cond V} (hp : crosses p f)
    (hq : crosses q f) : ∃ r : Cond V, r ≤ p ∧ r ≤ q := by
  obtain ⟨s, hs⟩ := p.property.2
  obtain ⟨t, ht⟩ := q.property.2
  let n := max s.length t.length
  exact (overlap hv).mp ⟨seg f n, long_on_tree hv hp hs _ (le_max_left _ _),
    long_on_tree hv hq ht _ (le_max_right _ _)⟩

def readBranch (B : Region V) (f : ℕ → ℕ) := ∃ q ∈ B, crosses q f

theorem chosen_le {p : Cond V} (h : p ∈ chosen e hv G) {A : RO V} (hp : p ∈ A.val) :
    Hits G (pulled e A) := by
  have k : (treeEvent hv p).val ⊆ A.val := fun _ i => regular_lower A.property (trace_reflect i) hp
  exact Hits.mono h (pulled_mono e k)

theorem branch_decides (g : CompatibleBase G) (A : RO V)
    {f : ℕ → ℕ} (i : bits (branchName d hv e) G = range (seg f))
    (k : Hits (chosen e hv G) (decision A.val)) :
    Hits G (pulled e A) ↔ readBranch A.val f := by
  obtain ⟨p, hp, l⟩ := k
  have a : crosses p f := fun n => through_chosen d hv e g p hp (i.ge (mem_range_self n))
  rcases l with m | m
  · exact iff_of_true (chosen_le hv e hp m) ⟨p, m, a⟩
  · refine iff_of_false ?_ ?_
    · let B : RO V := ⟨_, (ro_neg A.property).1⟩
      have j : Hits G (pulled e B) := chosen_le hv e hp m
      intro h
      exact not_nonempty_empty ((pulled_overlap d e g h j).mono (ro_neg A.property).2.1.le)
    · rintro ⟨q, hq, b⟩
      obtain ⟨r, hr, hr'⟩ := crosses_overlap hv a b
      exact m r hr (regular_lower A.property hr' hq)

theorem projected_filter (H : Set (RO V)) (hh : H.Countable)
    {S : Set (Region V)} (hs : GoodTests S) :
    ∃ T, GoodTests T ∧ ∀ G, CompatibleBase G → Passes G T →
      ∃ f : ℕ → ℕ, bits (branchName d hv e) G = range (seg f) ∧
        (∀ X ∈ S, readBranch X f) ∧
        ∀ A ∈ H, Hits G (pulled e A) ↔ readBranch A.val f := by
  letI : Countable H := hh.to_subtype
  obtain ⟨A, ha, l⟩ := branch_generic d hv e hs
  choose a ha' k using fun X : H => pull_tree_test d e hv (decision_dense X.val.val)
  refine ⟨_, ha.union (test_range ha'), ?_⟩
  intro G g w
  obtain ⟨f, i, j⟩ := l G g (w.sub subset_union_left)
  refine ⟨f, i, j, ?_⟩
  intro X hx
  exact branch_decides d hv e g X i (k ⟨X, hx⟩ G (w _ (Or.inr (mem_range_self _))))

end Stems

#print axioms Stems.long_on_tree
#print axioms Stems.crosses_overlap
#print axioms Stems.chosen_le
#print axioms Stems.branch_decides
#print axioms Stems.projected_filter
