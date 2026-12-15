import Histories

/-!
# The tree of changes

The map erasing stationary transitions is continuous and open on the
restricted tree. Given a history realized in any open part of that tree,
there must be an active occurrence in the same open part. Otherwise an
open set of stems has just one state.
-/

namespace Stems.Presentation

open Set

variable {U : System} {C : Family} (P : Presentation U C)
variable {r s : Node} {X Y : Set Node} {A B : Set Word} {v w : Word}

def HOpen (r : Node) (A : Set Word) : Prop :=
  ∀ v ∈ A, {c | v ++ [c] ∈ A} ∈ P.w (lastAt (P.a r) v)

def forest (r : Node) (X : Set Node) : Set Word := P.hist r.length '' P.tree r X

theorem start (r : Node) (X : Set Node) : [] ∈ P.forest r X :=
  ⟨r, P.root_mem _ _, P.hist_root r⟩

theorem realized (hv : v ∈ P.forest r X) : lastAt (P.a r) v ∈ range P.a := by
  obtain ⟨s, hs, rfl⟩ := hv
  exact ⟨s, (P.state_hist hs).symm⟩

theorem initial (hw : w ∈ P.forest r X) (hv : v <+: w) : v ∈ P.forest r X := by
  obtain ⟨s, hs, rfl⟩ := hw
  change Grow _ _ _ at hs
  induction hs with
  | root =>
    rw [P.hist_root] at hv
    rw [List.prefix_nil.mp hv]
    exact P.start r X
  | @step s i hg hi ih =>
    have h : i :: s ∈ P.tree r X := Grow.step hg hi
    rw [P.hist_step hg.length i] at hv
    split at hv
    · exact ih hv
    · rename_i k
      rcases one_step hv with he | he
      · exact ih he
      · exact ⟨i :: s, h, by rw [P.hist_step hg.length i, if_neg k, he]⟩

theorem active_hist (ho : Opened U Y) (hy : Y ⊆ P.tree r X) (hv : v ∈ P.hist r.length '' Y) :
    ∃ t ∈ Y, P.hist r.length t = v ∧ Active U P.a t := by
  obtain ⟨s, hs, rfl⟩ := hv
  by_contra k
  let Z := {t ∈ Y | P.hist r.length t = P.hist r.length s}
  have hz : Opened U Z := by
    intro t ht
    have hn : ¬ Active U P.a t := fun hk => k ⟨t, ht.1, ht.2, hk⟩
    refine large_mono (large_inter (ho _ ht.1) (stationary P.sub P.rep hn)) ?_
    rintro i ⟨hi, he⟩
    exact ⟨hi, by rw [P.hist_step (Grow.length (hy ht.1)) i, if_pos (show P.a (i :: t) = P.a t from he), ht.2]⟩
  refine P.sub.no_constant P.split P.rep hz ⟨s, hs, rfl⟩
    (b := lastAt (P.a r) (P.hist r.length s)) ?_
  intro t ht
  rw [← ht.2, P.state_hist (hy ht.1)]

theorem open_image (ho : Opened U Y) (hy : Y ⊆ P.tree r X) :
    P.HOpen r (P.hist r.length '' Y) := by
  intro v hv
  obtain ⟨s, hs, rfl, k⟩ := P.active_hist ho hy hv
  rw [P.state_hist (hy hs), ← P.active k]
  have hn : {i : ℕ | P.a (i :: s) ≠ P.a s} ∈ U s :=
    Ultrafilter.mem_map.mp (large_compl (k (P.a s)))
  apply Ultrafilter.mem_map.mpr
  refine large_mono (large_inter (ho s hs) hn) ?_
  rintro i ⟨hi, he⟩
  exact ⟨i :: s, hi, by rw [P.hist_step (Grow.length (hy hs)) i, if_neg he]⟩

theorem forest_open (hx : X ∈ C) (hr : r ∈ X) : P.HOpen r (P.forest r X) :=
  P.open_image (P.tree_open hx hr) (Subset.refl _)

theorem open_pull (hx : X ∈ C) (hr : r ∈ X) (ha : P.HOpen r A) :
    Opened U (P.tree r X ∩ P.hist r.length ⁻¹' A) := by
  intro s hs
  obtain ⟨ht, hA⟩ := hs
  have ho := P.tree_open hx hr s ht
  by_cases k : Active U P.a s
  · have h := ha _ hA
    rw [P.state_hist ht, ← P.active k] at h
    refine large_mono (large_inter ho (Ultrafilter.mem_map.mp h)) ?_
    rintro i ⟨hi, he⟩
    refine ⟨hi, ?_⟩
    change P.hist r.length (i :: s) ∈ A
    rw [P.hist_step (Grow.length ht) i]
    split
    · exact hA
    · exact he
  · refine large_mono (large_inter ho (stationary P.sub P.rep k)) ?_
    rintro i ⟨hi, he⟩
    refine ⟨hi, ?_⟩
    change P.hist r.length (i :: s) ∈ A
    rw [P.hist_step (Grow.length ht) i, if_pos (show P.a (i :: s) = P.a s from he)]
    exact hA

/-- The part of A reached from v without ever leaving A. -/
def run (A : Set Word) (v : Word) : Set Word :=
  {w | v <+: w ∧ ∀ y, v <+: y → y <+: w → y ∈ A}

theorem run_starts (hv : v ∈ A) : v ∈ run A v := by
  refine ⟨List.prefix_rfl, ?_⟩
  intro y hy hy'
  rwa [hy'.eq_of_length_le hy.length_le]

theorem run_open (ha : P.HOpen r A) (v : Word) : P.HOpen r (run A v) := by
  intro w hw
  refine large_mono (ha w (hw.2 w hw.1 List.prefix_rfl)) ?_
  intro c hc
  refine ⟨hw.1.trans (List.prefix_append _ _), ?_⟩
  intro y hy hy'
  rcases one_step hy' with hm | rfl
  · exact hw.2 y hy hm
  · exact hc

/-- Projecting a run to C still excludes each realized history outside A.
Two separators suffice, the code of v or the complement of the excluded
history's code, according as that history does or does not extend v. -/
theorem project_run (hr : r ∈ X) (hs : s ∈ P.tree r X)
    (hk : P.hist r.length s ∉ A) (v : Word) :
    s ∉ proj U C (P.tree r X ∩ P.hist r.length ⁻¹' run A v) := by
  by_cases hv : v <+: P.hist r.length s
  · intro k
    have i : (P.tree r X ∩ P.hist r.length ⁻¹' run A v) ⊆
        (P.code (P.a r) (P.hist r.length s))ᶜ := by
      rintro t ⟨ht, he⟩ hm
      exact hk (he.2 _ hv ((P.tree_decode hr ht _).mp hm))
    exact P.sub.proj_sub (P.sub.neg (P.code_mem _ _)) i k (P.good_at hr hs).2.1
  · intro k
    have i : (P.tree r X ∩ P.hist r.length ⁻¹' run A v) ⊆ P.code (P.a r) v := by
      rintro t ⟨ht, he⟩
      exact (P.tree_decode hr ht v).mpr he.1
    exact hv ((P.tree_decode hr hs v).mp (P.sub.proj_sub (P.code_mem _ _) i k))

theorem recover (hx : X ∈ C) (hr : r ∈ X) (ha : P.HOpen r A)
    (hb : P.HOpen r (P.forest r X \ A)) :
    ∃ Y ∈ C, ∀ s ∈ P.tree r X, s ∈ Y ↔ P.hist r.length s ∈ A := by
  let Q (v : Word) := proj U C (P.tree r X ∩ P.hist r.length ⁻¹' run A v)
  have hq : range Q ⊆ C := by
    rintro _ ⟨v, rfl⟩
    exact P.sub.proj_mem _
  refine ⟨_, P.sub.join hq, ?_⟩
  intro s hs
  constructor
  · intro k
    by_contra hn
    refine (P.open_pull hx hr hb).avoid ?_ s ⟨hs, ⟨⟨s, hs, rfl⟩, hn⟩⟩ k
    rintro t ⟨ht, h'⟩ hi
    obtain ⟨_, ⟨v, rfl⟩, hm⟩ := mem_sUnion.mp hi
    exact P.project_run hr ht h'.2 v hm
  · intro k
    have i := (P.open_pull hx hr (P.run_open ha (P.hist r.length s))).le_proj C
    exact le_close (mem_sUnion.mpr ⟨_, mem_range_self _, i ⟨hs, run_starts k⟩⟩)

end Stems.Presentation

#print axioms Stems.Presentation.start
#print axioms Stems.Presentation.realized
#print axioms Stems.Presentation.initial
#print axioms Stems.Presentation.active_hist
#print axioms Stems.Presentation.open_image
#print axioms Stems.Presentation.forest_open
#print axioms Stems.Presentation.open_pull
#print axioms Stems.Presentation.run_starts
#print axioms Stems.Presentation.run_open
#print axioms Stems.Presentation.project_run
#print axioms Stems.Presentation.recover
