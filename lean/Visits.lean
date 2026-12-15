import LocalMaps

/-!
# Reading the visits to a dense color

On a clopen patch where one color is dense, keep just the digits produced
at that color and apply the maps to a fixed common image. The resulting
map is open on the patch. Keeping every other output creates a collision
in every nonempty open image.
-/

namespace Stems

open Set

def Visits (U : System) (T H : Set Node) : Prop :=
  ∀ A ⊆ T, Opened U A → A.Nonempty → (A ∩ H).Nonempty

def constant (W : Ultrafilter ℕ) : System := fun _ => W

variable {U : System} {T H : Set Node} {W : Ultrafilter ℕ}

theorem dense_color (c : Node → ℕ) (k : ℕ) (ho : Opened U T) (ht : T.Nonempty)
    (hc : ∀ s ∈ T, c s ≤ k) :
    ∃ n ≤ k, ∃ X : Set Node, X ⊆ T ∧ Opened U X ∧ X.Nonempty ∧
      Visits U X {s | c s = n} := by
  induction k generalizing T with
  | zero =>
    refine ⟨0, le_rfl, T, Subset.refl _, ho, ht, ?_⟩
    rintro A i _ ⟨s, hs⟩
    exact ⟨s, hs, Nat.eq_zero_of_le_zero (hc s (i hs))⟩
  | succ k ih =>
    by_cases h : Visits U T {s | c s = k + 1}
    · exact ⟨_, le_rfl, T, Subset.refl _, ho, ht, h⟩
    · unfold Visits at h
      obtain ⟨A, hn⟩ := not_forall.mp h
      obtain ⟨i, hn⟩ := not_forall.mp hn
      obtain ⟨ha, hn⟩ := not_forall.mp hn
      obtain ⟨he, hn⟩ := not_forall.mp hn
      have h' (s) (hs : s ∈ A) : c s ≤ k := by
        have j : c s ≠ k + 1 := fun q => hn ⟨s, hs, q⟩
        exact Nat.le_of_lt_succ (lt_of_le_of_ne (hc _ (i hs)) j)
      obtain ⟨n, j, X, x, m⟩ := ih ha he h'
      exact ⟨n, Nat.le_succ_of_le j, X, x.trans i, m⟩

open Classical in
noncomputable def selectAt (H : Set Node) (f : Node → ℕ → ℕ) : Node → Node
  | [] => []
  | i :: s => if s ∈ H then f s i :: selectAt H f s else selectAt H f s

theorem visit_map (ht : Cl U T) (hd : Visits U T H) (hr : ∀ s ∈ H, RK W (U s)) :
    Nonempty (LocalMap U (constant W) T) := by
  classical
  have ex (s) : ∃ f : ℕ → ℕ, s ∈ H → (U s).map f = W := by
    by_cases k : s ∈ H
    · obtain ⟨f, he⟩ := hr _ k
      exact ⟨f, fun _ => he⟩
    · exact ⟨id, fun h => (k h).elim⟩
  choose f hf using ex
  let g := selectAt H f
  refine ⟨⟨ht, g, ?_, ?_⟩⟩
  · intro X ho
    apply ht.1.inter
    intro s hs
    by_cases k : s ∈ H
    · have hw : {i : ℕ | i :: g s ∈ X} ∈ W := ho _ hs
      rw [← hf s k] at hw
      refine large_mono (Ultrafilter.mem_map.mp hw) ?_
      intro i hi
      change selectAt H f (i :: s) ∈ X
      rw [selectAt, if_pos k]
      exact hi
    · refine large_mono (large_all _) ?_
      intro i _
      change selectAt H f (i :: s) ∈ X
      rw [selectAt, if_neg k]
      exact hs
  · intro A i ho v hv
    let B := {s ∈ A | g s = v}
    have hb : B.Nonempty := hv
    have k : (B ∩ H).Nonempty := by
      by_contra hn
      refine hn (hd B (fun _ h => i h.1) ?_ hb)
      intro s hs
      have ns : s ∉ H := fun h => hn ⟨s, hs, h⟩
      refine large_mono (ho s hs.1) ?_
      intro j hj
      exact ⟨hj, by unfold g; rw [selectAt, if_neg ns]; exact hs.2⟩
    obtain ⟨s, ⟨hs, e⟩, h⟩ := k
    change {j : ℕ | j :: v ∈ g '' A} ∈ W
    rw [← hf s h]
    refine Ultrafilter.mem_map.mpr (large_mono (ho _ hs) ?_)
    intro j hj
    exact ⟨j :: s, hj, by
      change selectAt H f (j :: s) = f s j :: v
      rw [selectAt, if_pos h, show selectAt H f s = v from e]⟩

def evenReader (W : Ultrafilter ℕ) : Reader (fun _ => W) (constant W) where
  c t := 2 * t.length
  inc := by intro t i; rw [List.length_cons]; omega
  f _ := id
  law _ := Ultrafilter.map_id _
  onto _ := Function.surjective_id

def evenMap (W : Ultrafilter ℕ) : OpenMap (constant W) (constant W) where
  f := (evenReader W).read
  onto := (evenReader W).onto_read
  pull h := (evenReader W).pull_open h
  push h := (evenReader W).push_open h

theorem collision {Y : Set Node} (ho : Opened (constant W) Y) (hy : Y.Nonempty) :
    ∃ u ∈ Y, ∃ v ∈ Y, u ≠ v ∧ (evenMap W).f u = (evenMap W).f v := by
  have odd : ∃ s ∈ Y, s.length % 2 = 1 := by
    obtain ⟨s, hs⟩ := hy
    by_cases k : s.length % 2 = 1
    · exact ⟨s, hs, k⟩
    · obtain ⟨i, hi⟩ := large_exists (ho s hs)
      exact ⟨i :: s, hi, by rw [List.length_cons]; omega⟩
  obtain ⟨s, hs, k⟩ := odd
  obtain ⟨i, hi⟩ := large_exists (ho s hs)
  have j : s.length ≠ (evenReader W).c ((evenReader W).read s) := by
    change s.length ≠ 2 * ((evenReader W).read s).length
    omega
  refine ⟨i :: s, hi, s, hs, fun eq => Nat.ne_of_gt (Nat.lt_succ_self s.length)
    (congrArg List.length eq), ?_⟩
  change (evenReader W).read (i :: s) = (evenReader W).read s
  rw [Reader.read, if_neg j]

theorem proper_factor (hu : ∀ s, Free (U s)) (hw : Free W) (ht : Cl U T) (he : T.Nonempty)
    (hd : Visits U T H) (hr : ∀ s ∈ H, RK W (U s)) : ¬ SimpleTrace U := by
  obtain ⟨F⟩ := visit_map ht hd hr
  have ho := F.push (Subset.refl _) ht.1
  obtain ⟨_, ⟨s, hs, rfl⟩, _, ⟨t, ht, rfl⟩, hn, k⟩ := collision ho (he.image _)
  exact (F.thenMap (evenMap W)).not_simple hu (fun _ => hw) hs ht
    (fun eq => hn (congrArg _ eq)) k

end Stems

#print axioms Stems.dense_color
#print axioms Stems.visit_map
#print axioms Stems.collision
#print axioms Stems.proper_factor
