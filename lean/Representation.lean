import Pieces

/-!
# The representation theorem for the clopen algebras

Attach one copy of each local system below a fresh root. The value at
that root is determined by its children. The inverse map takes a clopen
join of disjointly supported local representatives.
-/

namespace Stems

open Set

def rooted {α : Type} (a : α) (b : ℕ → Node → α) (s : Node) : α :=
  match s.reverse with
  | [] => a
  | i :: t => b i t.reverse

theorem rooted_branch {α : Type} (a : α) (b : ℕ → Node → α) (i : ℕ) (s : Node) :
    rooted a b (s ++ [i]) = b i s := by simp [rooted]

theorem rooted_root {α : Type} (a : α) (b : ℕ → Node → α) : rooted a b [] = a := rfl

variable {U : System} {C : Family} {X Y : Set Node}

def SourceClock (U V : System) : Prop :=
  ∃ f : Node → Node, (∀ s, RK (V s) (U (f s))) ∧
    ∀ s i, (f s).length < (f (i :: s)).length

namespace Cover

variable (D : Cover U C)

def total : System := rooted (U []) (fun i => (D.piece i).V)

theorem total_root : D.total [] = U [] := rfl

theorem total_branch (s i) : D.total (s ++ [i]) = (D.piece i).V s :=
  rooted_branch _ _ i s

theorem total_free (hu : ∀ s, Free (U s)) (s : Node) : Free (D.total s) := by
  induction s using List.reverseRecOn with
  | nil => exact hu []
  | append_singleton s i _ => rw [D.total_branch]; exact (D.piece i).free s

theorem total_rk (s : Node) : ∃ t, RK (D.total s) (U t) := by
  induction s using List.reverseRecOn with
  | nil => exact ⟨[], id, Ultrafilter.map_id _⟩
  | append_singleton s i _ => rw [D.total_branch]; exact ⟨_, (D.piece i).image s⟩

theorem total_sources : SourceClock U D.total := by
  let f := rooted [] (fun i => (D.piece i).src)
  have he (s i) : f (s ++ [i]) = (D.piece i).src s := rooted_branch _ _ i s
  refine ⟨f, ?_, ?_⟩
  · intro t
    induction t using List.reverseRecOn with
    | nil => exact ⟨id, Ultrafilter.map_id _⟩
    | append_singleton s i _ =>
      rw [D.total_branch, he]
      exact (D.piece i).image s
  · intro t
    induction t using List.reverseRecOn with
    | nil =>
      intro i
      change 0 < (f ([] ++ [i])).length
      rw [he]
      exact (D.piece i).positive []
    | append_singleton s i _ =>
      intro j
      change (f (s ++ [i])).length < (f ((j :: s) ++ [i])).length
      rw [he, he]
      exact (D.piece i).strict s j

def output (X : Set Node) : Set Node :=
  {s | rooted ({i | (D.piece i).f [] ∈ X} ∈ U []) (fun i t => (D.piece i).f t ∈ X) s}

theorem at_branch (X : Set Node) (s i) :
    s ++ [i] ∈ D.output X ↔ (D.piece i).f s ∈ X := by
  simp only [output, mem_setOf_eq, rooted_branch]

theorem at_root (X : Set Node) :
    [] ∈ D.output X ↔ {i : ℕ | [i] ∈ D.output X} ∈ U [] := by
  have e : {i : ℕ | [i] ∈ D.output X} = {i | (D.piece i).f [] ∈ X} :=
    Set.ext fun i => D.at_branch X [] i
  rw [e]
  rfl

theorem output_cl (hx : X ∈ C) : Cl D.total (D.output X) := by
  apply cl_iff.mpr
  intro t
  induction t using List.reverseRecOn with
  | nil => exact D.at_root _
  | append_singleton s i _ =>
    have he : {j : ℕ | j :: (s ++ [i]) ∈ D.output X} =
        {j | (D.piece i).f (j :: s) ∈ X} := Set.ext fun j => D.at_branch X (j :: s) i
    rw [D.at_branch, he, D.total_branch]
    exact cl_iff.mp ((D.piece i).pull hx) s

theorem output_mono (k : X ⊆ Y) : D.output X ⊆ D.output Y := by
  intro t
  induction t using List.reverseRecOn with
  | nil =>
    rw [D.at_root X, D.at_root Y]
    intro h
    exact large_mono h fun i hi => (D.at_branch Y [] i).mpr (k ((D.at_branch X [] i).mp hi))
  | append_singleton s i _ =>
    rw [D.at_branch, D.at_branch]
    exact fun h => k h

theorem reflect (h : CompleteSub U C) (hx : X ∈ C) (hy : Y ∈ C) (k : D.output X ⊆ D.output Y) :
    X ⊆ Y := by
  intro t ht
  by_contra hn
  obtain ⟨j, hj⟩ := large_exists ((h.cl (h.meet hx (h.neg hy))).1 t ⟨ht, hn⟩)
  obtain ⟨i, hi⟩ := D.covers (j :: t) (Nat.succ_pos _)
  obtain ⟨s, hs₁, hs₂⟩ := (D.piece i).dense (h.meet hx (h.neg hy)) ⟨j :: t, hi, hj⟩
  exact hs₂ ((D.at_branch Y s i).mp (k ((D.at_branch X s i).mpr hs₁)))

theorem branch_cl (hy : Cl D.total Y) (i : ℕ) : Cl (D.piece i).V {s | s ++ [i] ∈ Y} := by
  apply cl_iff.mpr
  intro s
  have e := cl_iff.mp hy (s ++ [i])
  rw [D.total_branch] at e
  exact e

theorem assemble (h : CompleteSub U C) (hy : Cl D.total Y) :
    ∃ X ∈ C, D.output X = Y := by
  classical
  choose B hb using fun i => (D.piece i).onto (D.branch_cl hy i)
  let A (i : ℕ) := (D.piece i).carrier ∩ B i
  let X := close U (⋃₀ range A)
  have hx : X ∈ C := by
    apply h.join
    rintro _ ⟨i, rfl⟩
    exact h.meet (D.piece i).mem (hb i).1
  have he (s i) : s ++ [i] ∈ D.output X ↔ s ++ [i] ∈ Y := by
    rw [D.at_branch]
    have hbi : (D.piece i).f s ∈ B i ↔ s ++ [i] ∈ Y := by
      change s ∈ (D.piece i).f ⁻¹' B i ↔ _
      rw [(hb i).2]
      rfl
    have hc := (D.piece i).inside s
    constructor
    · intro k
      apply hbi.mp
      by_contra hn
      have ho := (h.cl (h.meet (D.piece i).mem (h.neg (hb i).1))).1
      refine ho.avoid ?_ _ ⟨hc, hn⟩ k
      rintro t ⟨ht, ht'⟩ hq
      obtain ⟨_, ⟨j, rfl⟩, hj⟩ := mem_sUnion.mp hq
      obtain rfl := D.apart ht hj.1
      exact ht' hj.2
    · intro k
      exact le_close (mem_sUnion.mpr ⟨_, mem_range_self i, hc, hbi.mpr k⟩)
  refine ⟨_, hx, Set.ext fun t => ?_⟩
  induction t using List.reverseRecOn with
  | nil =>
    have eq : {i : ℕ | [i] ∈ D.output X} = {i | [i] ∈ Y} := Set.ext fun i => he [] i
    rw [D.at_root, eq]
    exact (cl_iff.mp hy []).symm
  | append_singleton s i _ => exact he s i

/-- The order determines all Boolean and complete-lattice operations. -/
theorem iso (h : CompleteSub U C) : Nonempty (C ≃o Algebra D.total) := by
  let f (X : C) : Algebra D.total := ⟨D.output X.val, D.output_cl X.property⟩
  have iff_le (X Y : C) : f X ≤ f Y ↔ X ≤ Y :=
    ⟨fun k => D.reflect h X.property Y.property k, fun k => D.output_mono k⟩
  have inj : Function.Injective f := by
    intro X Y he
    exact le_antisymm ((iff_le _ _).mp (le_of_eq he)) ((iff_le _ _).mp (le_of_eq he.symm))
  have onto : Function.Surjective f := by
    intro Y
    obtain ⟨X, hx, k⟩ := D.assemble h (Y := Y.val) Y.property
    exact ⟨⟨X, hx⟩, Subtype.ext k⟩
  exact ⟨⟨Equiv.ofBijective f ⟨inj, onto⟩, fun {X Y} => iff_le X Y⟩⟩

end Cover

/-- Theorem 1.1(1), in the clopen presentation of the completion. -/
theorem representation (hu : ∀ s, Free (U s)) (hp : ∀ s, PPoint (U s))
    (h : CompleteSub U C) (hs : Splits C) :
    ∃ V : System, (∀ s, Free (V s)) ∧ (∀ s, ∃ t, RK (V s) (U t)) ∧
      Nonempty (C ≃o Algebra V) := by
  obtain ⟨P⟩ := presentation h hs hp
  obtain ⟨D⟩ := P.cover
  exact ⟨D.total, D.total_free hu, D.total_rk, D.iso h⟩

theorem clock_representation (hu : ∀ s, Free (U s)) (hp : ∀ s, PPoint (U s))
    (h : CompleteSub U C) (hs : Splits C) :
    ∃ V : System, (∀ s, Free (V s)) ∧ SourceClock U V ∧ Nonempty (C ≃o Algebra V) := by
  obtain ⟨P⟩ := presentation h hs hp
  obtain ⟨D⟩ := P.cover
  exact ⟨D.total, D.total_free hu, D.total_sources, D.iso h⟩

end Stems

#print axioms Stems.rooted_branch
#print axioms Stems.rooted_root
#print axioms Stems.Cover.total_root
#print axioms Stems.Cover.total_branch
#print axioms Stems.Cover.total_free
#print axioms Stems.Cover.total_rk
#print axioms Stems.Cover.total_sources
#print axioms Stems.Cover.at_branch
#print axioms Stems.Cover.at_root
#print axioms Stems.Cover.output_cl
#print axioms Stems.Cover.output_mono
#print axioms Stems.Cover.reflect
#print axioms Stems.Cover.branch_cl
#print axioms Stems.Cover.assemble
#print axioms Stems.Cover.iso
#print axioms Stems.representation
#print axioms Stems.clock_representation
