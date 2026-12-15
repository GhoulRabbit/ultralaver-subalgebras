import ScheduledClassification
import Successors

/-!
# Necessary level comparisons

For complete embeddings, first present the image with a schedule. An
isomorphism to the given target then supplies matching chains. Reading
the source clock along that chain furnishes the increasing subsequence.
-/

namespace Stems

open Set

def CompletelyEmbeds (U V : System) : Prop :=
  ∃ D : Set (Region U), RegularSub U D ∧ Nonempty (D ≃o RO V)

def Subsequence (L M : Levels) : Prop :=
  ∃ b : ℕ, ∃ j : ℕ → ℕ, StrictMono j ∧ ∀ n, RK (M (b + n)) (L (j n))

def TailMatch (L M : Levels) : Prop :=
  ∃ a b : ℕ, ∀ n, RK (M (b + n)) (L (a + n)) ∧ RK (L (a + n)) (M (b + n))

variable {U V : System} {L M : Levels} {D : Set (Region U)}

theorem RegularSub.empty (h : RegularSub U D) : ∅ ∈ D := by
  have k := h.join (empty_subset D)
  rwa [sUnion_empty, show reg (∅ : Region U) = ∅ from ro_empty _] at k

theorem RegularSub.atomless (h : RegularSub U D) (hv : ∀ t, Free (V t))
    (e : D ≃o RO V) : Atomless D := by
  obtain ⟨a⟩ := completion_iso hv
  let f := e.trans a.symm
  let z : D := ⟨_, h.empty⟩
  have eq : f z = emptyCl V := by
    exact le_antisymm (f.le_symm_apply.mp (empty_subset _)) (empty_subset _)
  intro X hx hn
  let x : D := ⟨X, hx⟩
  have ne : (f x).val.Nonempty := by
    by_contra k
    have e₁ : f x = f z := by rw [eq]; exact Subtype.ext (not_nonempty_iff_eq_empty.mp k)
    have e₂ : X = ∅ := congrArg Subtype.val (f.injective e₁)
    exact not_nonempty_iff_eq_empty.mpr e₂ hn
  obtain ⟨Y, hy, hny, i⟩ := algebra_splits hv _ (f x).property ne
  let y := f.symm ⟨Y, hy⟩
  have lt : y < x := by
    apply f.lt_iff_lt.mp
    rw [show f y = ⟨Y, hy⟩ from f.apply_symm_apply _]
    exact i
  refine ⟨y.val, y.property, ?_, lt⟩
  by_contra k
  have ey : y = z := Subtype.ext (not_nonempty_iff_eq_empty.mp k)
  have e₁ : (⟨Y, hy⟩ : Algebra V) = emptyCl V :=
    (f.apply_symm_apply _).symm.trans ((congrArg f ey).trans eq)
  exact not_nonempty_iff_eq_empty.mpr (congrArg Subtype.val e₁) hny

theorem RK.trans {X Y Z : Ultrafilter ℕ} (h : RK X Y) (k : RK Y Z) : RK X Z := by
  obtain ⟨f, rfl⟩ := h
  obtain ⟨g, rfl⟩ := k
  exact ⟨f ∘ g, (Ultrafilter.map_map Z g f).symm⟩

theorem RK.point {X Y : Ultrafilter ℕ} (h : RK X Y) (hp : PPoint Y) : PPoint X := by
  obtain ⟨f, rfl⟩ := h
  exact hp.map f

theorem iso_chains (hu : ∀ s, Free (U s)) (hv : ∀ s, Free (V s))
    (hp : ∀ s, WeakP (U s)) (hq : ∀ s, WeakP (V s)) (e : RO U ≃o RO V) :
    ∃ x y : ℕ → Node, Chain x ∧ Chain y ∧
      ∀ n, RK (V (y n)) (U (x n)) ∧ RK (U (x n)) (V (y n)) := by
  obtain ⟨f⟩ := completion_iso hu
  obtain ⟨g⟩ := completion_iso hv
  exact match_chains (g.trans (e.symm.trans f.symm)) hu hv hp hq

theorem tail_necessary (hu : ∀ n, Free (L n)) (hv : ∀ n, Free (M n))
    (hp : ∀ n, WeakP (L n)) (hq : ∀ n, WeakP (M n))
    (e : RO (level L) ≃o RO (level M)) : TailMatch L M := by
  obtain ⟨x, y, hx, hy, k⟩ := iso_chains (fun s => hu s.length) (fun s => hv s.length)
    (fun s => hp s.length) (fun s => hq s.length) e
  exact ⟨(x 0).length, (y 0).length, fun n => by rw [← hx.length, ← hy.length]; exact k n⟩

theorem subsequence_necessary (hu : ∀ n, Free (L n)) (hv : ∀ n, Free (M n))
    (hp : ∀ n, PPoint (L n)) (hq : ∀ n, WeakP (M n))
    (he : CompletelyEmbeds (level L) (level M)) : Subsequence L M := by
  obtain ⟨A, ha, ⟨e⟩⟩ := he
  have hs := ha.atomless (V := level M) (fun s => hv s.length) e
  obtain ⟨W, hw, ⟨c, hc, k⟩, ⟨f⟩⟩ := scheduled_necessary hu hp ha hs
  have pk (s) : WeakP (W s) := ((k s).point (hp _)).weak
  obtain ⟨x, y, hx, hy, h⟩ := iso_chains hw (V := level M) (fun s => hv s.length)
    pk (fun s => hq s.length) (f.symm.trans e)
  refine ⟨(y 0).length, fun n => c (x n), strictMono_nat_of_lt_succ ?_, ?_⟩
  · intro n
    obtain ⟨i, hi⟩ := hx n
    rw [hi]
    exact hc _ _
  · intro n
    rw [← hy.length]
    exact (h n).1.trans (k _)

end Stems

#print axioms Stems.RegularSub.empty
#print axioms Stems.RegularSub.atomless
#print axioms Stems.RK.trans
#print axioms Stems.RK.point
#print axioms Stems.iso_chains
#print axioms Stems.tail_necessary
#print axioms Stems.subsequence_necessary
