import NoDecoder
import Mathlib.Order.Zorn

/-!
# A disjoint cover chosen inside a complete subalgebra
-/

namespace Stems
open Set

variable {U : System} {A : Region U} {D S : Set (Region U)}

def SeparatedPieces (S : Set (Region U)) : Prop :=
  ∀ X ∈ S, ∀ Y ∈ S, (X ∩ Y).Nonempty → X = Y

theorem maximal_pieces (J : Set (Region U)) :
    ∃ S ⊆ J, SeparatedPieces S ∧
      ∀ B ∈ J, B.Nonempty → ∃ C ∈ S, (B ∩ C).Nonempty := by
  let K := {S : Set (Region U) | S ⊆ J ∧ SeparatedPieces S}
  have h : ∀ c ⊆ K, IsChain (· ⊆ ·) c → ∃ W ∈ K, ∀ s ∈ c, s ⊆ W := by
    intro c hc j
    refine ⟨⋃₀ c, ⟨sUnion_subset (fun _ k => (hc k).1), ?_⟩,
      fun _ i => subset_sUnion_of_mem i⟩
    rintro X ⟨B, hb, k⟩ Y ⟨C, hi, l⟩ m
    by_cases a : B = C
    · subst C
      exact (hc hb).2 X k Y l m
    rcases j hb hi a with r | r
    · exact (hc hi).2 X (r k) Y l m
    · exact (hc hb).2 X k Y (r l) m
  obtain ⟨P, hp, i⟩ := zorn_subset K h
  refine ⟨P, hp.1, hp.2, ?_⟩
  intro B hb n
  by_contra l
  have k : insert B P ∈ K := by
    refine ⟨insert_subset hb hp.1, ?_⟩
    intro X xI Y yI m
    rcases mem_insert_iff.mp xI with rfl | hx <;> rcases mem_insert_iff.mp yI with rfl | hy
    · rfl
    · exact (l ⟨_, hy, m⟩).elim
    · exact (l ⟨_, hx, m.mono (inter_comm _ _).le⟩).elim
    · exact hp.2 X hx Y hy m
  have u : insert B P ⊆ P := i k (subset_insert _ _)
  exact l ⟨B, u (mem_insert _ _), n.mono (inter_self _).ge⟩

theorem dense_pieces (d : RegularSub U D) (ha : A ∈ D) (J : Set (Region U))
    (i : J ⊆ D) (k : ∀ X ∈ J, X ⊆ A)
    (h : ∀ B ∈ D, B.Nonempty → B ⊆ A → ∃ C ∈ J, C.Nonempty ∧ C ⊆ B) :
    ∃ S ⊆ J, SeparatedPieces S ∧ reg (⋃₀ S) = A := by
  obtain ⟨P, hp, e, w⟩ := maximal_pieces J
  have p := hp.trans i
  refine ⟨P, hp, e, Set.Subset.antisymm
    ((ro_join (p.trans d.regular)).2.2 _ (d.regular ha) fun _ t => k _ (hp t)) ?_⟩
  intro t ht
  apply (ro_double_neg (reg_regular (⋃₀ P))).le
  intro q j a
  obtain ⟨C, hc, n, u⟩ := h _ (d.meet ha (d.neg (d.join p)))
    ⟨q, regular_lower (d.regular ha) j ht, a⟩ inter_subset_left
  obtain ⟨X, hx, s, hs, r⟩ := w C hc n
  exact (u hs).2 s le_rfl ((ro_join (p.trans d.regular)).2.1 X hx r)

theorem piece_overlap (h : A ⊆ reg (⋃₀ S)) (ha : A ∈ RO U) (n : A.Nonempty) :
    ∃ B ∈ S, (A ∩ B).Nonempty := by
  obtain ⟨p, hp⟩ := n
  obtain ⟨q, ⟨B, hb, hq⟩, l⟩ := h hp p le_rfl
  exact ⟨B, hb, q, regular_lower ha l hp, hq⟩

end Stems

#print axioms Stems.maximal_pieces
#print axioms Stems.dense_pieces
#print axioms Stems.piece_overlap
