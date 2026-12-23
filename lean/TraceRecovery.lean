import BranchValues

/-!
# Deciding a tree condition by the projected branch

For each ground-model condition p the test is a single dense set:
either enter the image of p, or select a prefix outside the tree of p.
-/

namespace Stems
open Set

variable {U V : System} {D : Set (Region U)} {G : Region U}
variable (d : RegularSub U D) (hv : ∀ t, Free (V t)) (e : D ≃o RO V)

theorem trace_inside_tree {p q : Cond V} (h : trace q ⊆ p.val) : q ≤ p := by
  obtain ⟨r, hr⟩ := q.property.2
  intro t ht
  rcases hr.2.1 _ ht with k | k
  · exact p.property.1 _ (h ⟨hr.1, hr.2.2 _ hr.1 List.suffix_rfl⟩) t k
  · exact h ⟨ht, hr.2.2 _ ht k⟩

def checkTree (hv : ∀ t, Free (V t)) (p : Cond V) : Set (RO V) :=
  insert (treeEvent hv p) (prefixEvent hv '' p.valᶜ)

include d in
theorem check_dense (p : Cond V) : DenseBelow (pulledFamily e (checkTree hv p)) := by
  apply pulled_dense d
  intro q
  by_cases h : trace q ⊆ p.val
  · exact ⟨_, mem_insert _ _, q, trace_mono (trace_inside_tree h), le_rfl⟩
  obtain ⟨s, hs, hn⟩ := not_subset.mp h
  have j : s ∈ trace q ∩ cone s := ⟨hs, List.suffix_rfl⟩
  obtain ⟨r, _, l⟩ := trace_basis hv ((trace_cl hv q).1.inter (cone_cl hv s).1) j
  exact ⟨_, mem_insert_of_mem _ ⟨s, hn, rfl⟩, r,
    l.trans inter_subset_right, trace_reflect (l.trans inter_subset_left)⟩

theorem check_iff (p : Cond V) (g : CompatibleBase G)
    (k : Hits G (pulledFamily e (checkTree hv p))) :
    p ∈ chosen e hv G ↔ bits (branchName d hv e) G ⊆ p.val := by
  refine ⟨through_chosen d hv e g p, ?_⟩
  intro h
  obtain ⟨B, hb, j⟩ := (pulled_hit e).mp k
  rcases mem_insert_iff.mp hb with rfl | ⟨s, hs, rfl⟩
  · exact j
  · exact (hs (h j)).elim

theorem recover_trees (P : Set (Cond V)) (hp : P.Countable)
    {S : Set (Region V)} (hs : GoodTests S) :
    ∃ T, GoodTests T ∧ ∀ G, CompatibleBase G → Passes G T →
      ∃ f : ℕ → ℕ, bits (branchName d hv e) G = range (seg f) ∧
        (∀ X ∈ S, ∃ p ∈ X, crosses p f) ∧
        ∀ p ∈ P, p ∈ chosen e hv G ↔ crosses p f := by
  letI : Countable P := hp.to_subtype
  obtain ⟨A, ha, l⟩ := branch_generic d hv e hs
  have h := test_range (fun p : P => check_dense d hv e p.val)
  refine ⟨_, ha.union h, ?_⟩
  intro G g k
  obtain ⟨f, i, j⟩ := l G g (k.sub subset_union_left)
  refine ⟨f, i, j, ?_⟩
  intro p hq
  rw [check_iff d hv e p g (k _ (Or.inr (mem_range_self (⟨p, hq⟩ : P)))), i]
  exact range_subset_iff

end Stems

#print axioms Stems.trace_inside_tree
#print axioms Stems.check_dense
#print axioms Stems.check_iff
#print axioms Stems.recover_trees
