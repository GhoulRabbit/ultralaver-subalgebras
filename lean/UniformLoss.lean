import PastingNames

/-!
# One strict factor on the entire diffuse region

The supports are chosen in D. Choosing them in the ambient completion
would let the choice itself carry information not present in D.
-/

namespace Stems
open Set

variable {U : System} {D : Set (Region U)} {A B : Region U} {x : RealCode U}

def losesOn (D : Set (Region U)) (B : Region U) (z : RealCode U) : Prop :=
  B ⊆ newRegion z ∧ Recovery (generated z) D B ∧
    ∀ R ∈ RO U, R.Nonempty → R ⊆ B → ¬Recovery D (generated z) R

def lossPieces (D : Set (Region U)) : Set (Region U) :=
  {B | B ∈ D ∧ B ⊆ diffuse D ∧ ∃ z, losesOn D B z}

theorem loss_dense (hu : ∀ s, Free (U s)) (hp : ∀ s, PPoint (U s))
    (u : FiniteCover U) (d : RegularSub U D)
    (ha : A ∈ D) (hn : A.Nonempty) (i : A ⊆ diffuse D) :
    ∃ B ∈ lossPieces D, B.Nonempty ∧ B ⊆ A := by
  obtain ⟨C, c, a, j, k, _⟩ := global_presentation hu hp d
  have l : Recovery C D (diffuse D) := by
    intro X hx
    exact ⟨c.regular hx, _, k X hx, by rw [← inter_assoc, inter_self]⟩
  obtain ⟨B, hb, n, m, F, w, f, t, q⟩ :=
    strict_in_ambient (finite_factors hu hp u c a) c (j ha) hn
  obtain ⟨y, hy⟩ := real_generator hu hp f t
  have e := m.trans i
  have h : B ∈ D := (inter_eq_right.mpr e) ▸ k B hb
  refine ⟨B, ⟨h, e, y, ?_, ?_, ?_⟩, n, m⟩
  · rw [newRegion, hy, diffuse_all t]
    exact subset_univ _
  · rw [hy]
    exact w.trans (l.restrict e)
  · intro R hr nr r v
    rw [hy] at v
    exact q R hr nr r ((l.restrict (r.trans e)).trans v)

theorem uniform_loss (hu : ∀ s, Free (U s)) (hp : ∀ s, PPoint (U s))
    (u : FiniteCover U) (d : RegularSub U D) :
    ∃ z : RealCode U, Carried z D ∧ newRegion z = diffuse D ∧
      ∀ R ∈ RO U, R.Nonempty → R ⊆ diffuse D → ¬Recovery D (generated z) R := by
  obtain ⟨S, h, k, eq⟩ := dense_pieces d (diffuse_member d) (lossPieces D)
    (fun _ i => i.1) (fun _ i => i.2.1) (fun _ i => loss_dense hu hp u d i)
  have i : S ⊆ D := fun _ m => (h m).1
  have j := i.trans d.regular
  choose y hy using (fun B : S => (h B.property).2.2)
  let z := mixture S y
  have r := mixture_carried d i (y := y) (fun B => (hy B).2.1)
  have l := mixture_agrees j k y
  refine ⟨z, r, Set.Subset.antisymm (r.new_le hu d) ?_, ?_⟩
  · rw [← eq]
    apply (ro_join j).2.2 _ (new_regular hu z)
    intro B hb
    let b : S := ⟨B, hb⟩
    exact new_of_equal hu (j hb) (fun s => (l b s).symm) (hy b).1
  · intro R hr nr t v
    obtain ⟨B, hb, n⟩ := piece_overlap (t.trans eq.ge) hr nr
    let b : S := ⟨B, hb⟩
    have f : Recovery (generated z) (generated (y b)) B :=
      equal_names_recover hu (j hb) (l b)
    exact (hy b).2.2 _ (ro_meet hr (j hb)) n inter_subset_right
      ((v.restrict inter_subset_left).trans (f.restrict inter_subset_right))

def StrictStep (x y : RealCode U) : Prop :=
  Carried y (generated x) ∧ newRegion y = newRegion x ∧ NoDecoder x y (newRegion x)

theorem strict_step (hu : ∀ s, Free (U s)) (hp : ∀ s, PPoint (U s))
    (u : FiniteCover U) (x : RealCode U) : ∃ y : RealCode U, StrictStep x y := by
  obtain ⟨z, h, k, l⟩ := uniform_loss hu hp u (generated_sub hu x)
  exact ⟨z, h, k, fun R hr nr i t => l R hr nr i ((canRead_iff hu hr).mp t)⟩

end Stems

#print axioms Stems.loss_dense
#print axioms Stems.uniform_loss
#print axioms Stems.strict_step
