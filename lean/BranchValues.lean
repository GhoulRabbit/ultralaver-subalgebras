import BranchDigits

/-!
# The branch extracted from an arbitrary complete representation
-/

namespace Stems
open Set

variable {U V : System} {D : Set (Region U)} {G : Region U}
variable (d : RegularSub U D) (hv : ∀ t, Free (V t)) (e : D ≃o RO V)

include hv in
theorem long_trace (p : Cond V) (n : ℕ) :
    ∃ s ∈ trace p, n ≤ s.length := by
  induction n with
  | zero =>
    obtain ⟨s, h⟩ := trace_nonempty p
    exact ⟨s, h, Nat.zero_le _⟩
  | succ n ih =>
    obtain ⟨s, h, k⟩ := ih
    obtain ⟨j, hj⟩ := large_exists ((trace_cl hv p).1 _ h)
    exact ⟨j :: s, hj, Nat.succ_le_succ k⟩

def atLevel (hv : ∀ t, Free (V t)) (n : ℕ) : Set (RO V) :=
  prefixEvent hv '' {t | t.length = n}

include d in
theorem level_test (n : ℕ) : DenseBelow (pulledFamily e (atLevel hv n)) := by
  apply pulled_dense d
  intro p
  obtain ⟨s, hs, k⟩ := long_trace hv p n
  obtain ⟨t, i, j⟩ := suffix_at s n k
  have a : s ∈ trace p ∩ cone t := ⟨hs, i⟩
  obtain ⟨q, _, h⟩ := trace_basis hv ((trace_cl hv p).1.inter (cone_cl hv t).1) a
  exact ⟨_, ⟨t, j, rfl⟩, q, h.trans inter_subset_right, trace_reflect (h.trans inter_subset_left)⟩

theorem bits_comparable (g : CompatibleBase G)
    (s : Node) (hs : s ∈ bits (branchName d hv e) G)
    (t : Node) (ht : t ∈ bits (branchName d hv e) G) : s <:+ t ∨ t <:+ s := by
  obtain ⟨p, hp, hq⟩ := pulled_overlap d e g (A := prefixEvent hv s)
    (B := prefixEvent hv t) hs ht
  obtain ⟨u, hu⟩ := trace_nonempty p
  exact List.suffix_or_suffix_of_suffix (hp hu) (hq hu)

theorem branch_tests : ∃ T, GoodTests T ∧ ∀ G, CompatibleBase G → Passes G T →
    ∃! f : ℕ → ℕ, bits (branchName d hv e) G = range (seg f) := by
  refine ⟨_, test_range (level_test d hv e), ?_⟩
  intro G g k
  refine path_iff ⟨?_, bits_comparable d hv e g⟩
  intro n
  obtain ⟨_, ⟨s, hs, rfl⟩, j⟩ := (pulled_hit e).mp (k _ (mem_range_self n))
  exact ⟨s, j, hs⟩

theorem through_chosen (g : CompatibleBase G) (p : Cond V) (h : p ∈ chosen e hv G) :
    bits (branchName d hv e) G ⊆ p.val := by
  intro s hs
  obtain ⟨q, i, j⟩ := pulled_overlap d e g (A := treeEvent hv p)
    (B := prefixEvent hv s) h hs
  obtain ⟨u, hu⟩ := trace_nonempty q
  exact p.property.1 u (i hu).1 s (j hu)

def crosses (p : Cond V) (f : ℕ → ℕ) : Prop := ∀ n, seg f n ∈ p.val

theorem branch_generic {S : Set (Region V)} (h : GoodTests S) :
    ∃ T, GoodTests T ∧ ∀ G, CompatibleBase G → Passes G T →
      ∃ f : ℕ → ℕ, bits (branchName d hv e) G = range (seg f) ∧
        ∀ X ∈ S, ∃ p ∈ X, crosses p f := by
  letI : Countable S := h.1.to_subtype
  choose A ha k using fun X : S => pull_tree_test d e hv (h.2 _ X.property)
  obtain ⟨B, hb, l⟩ := branch_tests d hv e
  refine ⟨_, hb.union (test_range ha), ?_⟩
  intro G g i
  obtain ⟨f, j, _⟩ := l G g (i.sub subset_union_left)
  refine ⟨f, j, ?_⟩
  intro X hx
  obtain ⟨p, hp, hp'⟩ := k ⟨X, hx⟩ G (i _ (Or.inr (mem_range_self _)))
  exact ⟨p, hp', fun n => through_chosen d hv e g p hp (j.ge (mem_range_self n))⟩

end Stems

#print axioms Stems.long_trace
#print axioms Stems.level_test
#print axioms Stems.bits_comparable
#print axioms Stems.branch_tests
#print axioms Stems.through_chosen
#print axioms Stems.branch_generic
