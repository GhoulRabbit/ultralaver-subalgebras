import ChangeTree

/-!
# Renumbering the realized successors

Only the realized children of a history are numbered. That set is large
in the corresponding free distribution. Choosing a bijection with the
natural numbers there preserves freeness and gives the required RK map.
-/

namespace Stems

open Set

def kids (G : Set Word) (v : Word) : Set Node := {c | v ++ [c] ∈ G}

structure Numbering (G : Set Word) where
  start : [] ∈ G
  initial : ∀ {v w}, w ∈ G → v <+: w → v ∈ G
  digit : Word → ℕ → Node
  idx : Word → Node → ℕ
  child : ∀ {v}, v ∈ G → ∀ i, digit v i ∈ kids G v
  left : ∀ {v}, v ∈ G → ∀ i, idx v (digit v i) = i
  right : ∀ {v c}, v ∈ G → c ∈ kids G v → digit v (idx v c) = c

variable {G : Set Word} {v : Word} {U : System} {C : Family}

theorem Presentation.numbering (P : Presentation U C) {r : Node} {X : Set Node}
    (hx : X ∈ C) (hr : r ∈ X) : Nonempty (Numbering (P.forest r X)) := by
  classical
  let H := P.forest r X
  have ex (v : Word) : ∃ (d : ℕ → Node) (f : Node → ℕ), v ∈ H →
      (∀ i, d i ∈ kids H v) ∧ (∀ i, f (d i) = i) ∧ ∀ c ∈ kids H v, d (f c) = c := by
    by_cases k : v ∈ H
    · have hi : (kids H v).Infinite := (P.free (P.realized k)).infinite (P.forest_open hx hr v k)
      haveI := hi.to_subtype
      obtain ⟨e⟩ := nonempty_equiv_of_countable (α := ℕ) (β := kids H v)
      let f (c : Node) := if hc : c ∈ kids H v then e.symm ⟨c, hc⟩ else 0
      refine ⟨fun i => e i, f, fun _ => ⟨fun i => (e i).2, ?_, ?_⟩⟩
      · intro i
        simp only [f, dif_pos (e i).2, Subtype.coe_eta, Equiv.symm_apply_apply]
      · intro c hc
        simp only [f, dif_pos hc, Equiv.apply_symm_apply]
    · exact ⟨fun _ => [], fun _ => 0, fun h => (k h).elim⟩
  choose d f h using ex
  exact ⟨⟨P.start _ _, fun hv hw => P.initial hv hw, d, f,
    fun {v} k => (h v k).1, fun {v} k => (h v k).2.1, fun {v c} k => (h v k).2.2 c⟩⟩

namespace Numbering

variable (E : Numbering G)

/-- Unfold a sequence of indices to a history. -/
def unfoldAt : Node → Word
  | [] => []
  | i :: s => unfoldAt s ++ [E.digit (unfoldAt s) i]

theorem mem (s : Node) : E.unfoldAt s ∈ G := by
  induction s with
  | nil => exact E.start
  | cons i s ih => exact E.child ih i

theorem inj : Function.Injective E.unfoldAt := by
  intro s
  induction s with
  | nil =>
    rintro (_ | ⟨i, t⟩) h
    · rfl
    · simp [unfoldAt] at h
  | cons i s ih =>
    rintro (_ | ⟨j, t⟩) h
    · simp [unfoldAt] at h
    · rw [unfoldAt, unfoldAt] at h
      obtain ⟨e, k⟩ := List.append_inj' h rfl
      obtain rfl := ih e
      have k' : E.digit (E.unfoldAt s) i = E.digit (E.unfoldAt s) j := List.singleton_inj.mp k
      have e' := congrArg (E.idx (E.unfoldAt s)) k'
      rw [E.left (E.mem s), E.left (E.mem s)] at e'
      rw [e']

theorem onto (hv : v ∈ G) : ∃ s, E.unfoldAt s = v := by
  induction v using List.reverseRecOn with
  | nil => exact ⟨[], rfl⟩
  | append_singleton v c ih =>
    have k := E.initial hv (List.prefix_append v [c])
    obtain ⟨s, rfl⟩ := ih k
    exact ⟨E.idx (E.unfoldAt s) c :: s, by rw [unfoldAt, E.right k hv]⟩

theorem image_iff {Y : Set Node} {s : Node} :
    E.unfoldAt s ∈ E.unfoldAt '' Y ↔ s ∈ Y := by
  constructor
  · rintro ⟨t, ht, eq⟩
    exact E.inj eq ▸ ht
  · exact fun k => ⟨s, k, rfl⟩

theorem image_neg (Y : Set Node) : E.unfoldAt '' Yᶜ = G \ E.unfoldAt '' Y := by
  ext v
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨E.mem _, mt E.image_iff.mp hs⟩
  · rintro ⟨k, h⟩
    obtain ⟨s, rfl⟩ := E.onto k
    exact E.image_iff.mpr (mt E.image_iff.mpr h)

theorem map_free {W : Ultrafilter Node} (hv : v ∈ G) (hk : kids G v ∈ W)
    (hf : Free W) : Free (W.map (E.idx v)) := by
  intro i h
  apply hf (E.digit v i)
  refine large_mono (large_inter hk (Ultrafilter.mem_map.mp h)) ?_
  rintro c ⟨hc, he⟩
  change E.idx v c = i at he
  exact mem_singleton_iff.mpr (by rw [← he, E.right hv hc])

theorem map_test {W : Ultrafilter Node} {X : Set Node} {I : Set ℕ}
    (hv : v ∈ G) (hk : kids G v ∈ W)
    (ht : ∀ i, i ∈ I ↔ E.digit v i ∈ X) :
    I ∈ W.map (E.idx v) ↔ X ∈ W := by
  have k (c) (hc : c ∈ kids G v) : E.idx v c ∈ I ↔ c ∈ X := by
    rw [ht, E.right hv hc]
  rw [Ultrafilter.mem_map]
  exact ⟨fun h => large_mono (large_inter hk h) fun c he => (k c he.1).mp he.2,
    fun h => large_mono (large_inter hk h) fun c he => (k c he.1).mpr he.2⟩

end Numbering

namespace Presentation

variable (P : Presentation U C) {r : Node} {X : Set Node}
variable (E : Numbering (P.forest r X))

def state (E : Numbering (P.forest r X)) (s : Node) := lastAt (P.a r) (E.unfoldAt s)

def labels (E : Numbering (P.forest r X)) : System :=
  fun s => (P.w (P.state E s)).map (E.idx (E.unfoldAt s))

theorem state_mem (s) : P.state E s ∈ range P.a := P.realized (E.mem s)

theorem labels_image (s) : ∃ t, RK (P.labels E s) (U t) := by
  obtain ⟨t, _, ht⟩ := P.image (P.state_mem E s)
  refine ⟨t, (E.idx (E.unfoldAt s)) ∘ (fun i => P.a (i :: t)), ?_⟩
  unfold labels
  rw [← ht, dist, Ultrafilter.map_map]

theorem labels_free (hx : X ∈ C) (hr : r ∈ X) (s) : Free (P.labels E s) :=
  E.map_free (E.mem s) (P.forest_open hx hr _ (E.mem s)) (P.free (P.state_mem E s))

theorem labels_test (hx : X ∈ C) (hr : r ∈ X) (s) {Y : Set Node} {I : Set ℕ}
    (ht : ∀ i, i ∈ I ↔ E.digit (E.unfoldAt s) i ∈ Y) :
    I ∈ P.labels E s ↔ Y ∈ P.w (P.state E s) :=
  E.map_test (E.mem s) (P.forest_open hx hr _ (E.mem s)) ht

theorem state_pull (hx : X ∈ C) (hr : r ∈ X) {Y} (hy : Y ∈ C) :
    Cl (P.labels E) (P.state E ⁻¹' Y) := by
  apply cl_iff.mpr
  intro s
  rw [mem_preimage, ← P.tends (P.state_mem E s) Y hy]
  refine (P.labels_test E hx hr s ?_).symm
  intro i
  change lastAt (P.a r) (E.unfoldAt (i :: s)) ∈ Y ↔ _
  rw [Numbering.unfoldAt, lastAt_step]

theorem image_open (hx : X ∈ C) (hr : r ∈ X) {Y : Set Node}
    (ho : Opened (P.labels E) Y) : P.HOpen r (E.unfoldAt '' Y) := by
  rintro _ ⟨s, hs, rfl⟩
  refine (P.labels_test E hx hr s (I := {i | i :: s ∈ Y}) ?_).mp (ho s hs)
  intro i
  exact (E.image_iff (s := i :: s) (Y := Y)).symm

theorem state_surjective (hx : X ∈ C) (hr : r ∈ X) {Y : Set Node}
    (hy : Cl (P.labels E) Y) :
    ∃ Z ∈ C, P.state E ⁻¹' Z = Y := by
  have ha := P.image_open E hx hr hy.1
  have hb := P.image_open E hx hr hy.2
  rw [E.image_neg] at hb
  obtain ⟨Z, hz, k⟩ := P.recover hx hr ha hb
  refine ⟨_, hz, Set.ext fun t => ?_⟩
  obtain ⟨s, hs, he⟩ := E.mem t
  change lastAt (P.a r) (E.unfoldAt t) ∈ Z ↔ t ∈ Y
  rw [← he, P.state_hist hs, P.rep.same hz, k _ hs, he, E.image_iff]

/-- The last change had an active predecessor of strictly smaller depth. -/
theorem preceding {t : Node} {v : Word} {c : Node} (ht : t ∈ P.tree r X)
    (he : P.hist r.length t = v ++ [c]) :
    ∃ u ∈ P.tree r X, P.hist r.length u = v ∧ Active U P.a u ∧ u.length < t.length := by
  change Grow _ _ _ at ht
  induction ht with
  | root => simp [P.hist_root] at he
  | @step s i h k ih =>
    rw [P.hist_step h.length i] at he
    split at he
    · obtain ⟨u, hu, e, ha, jl⟩ := ih he
      exact ⟨u, hu, e, ha, Nat.lt_succ_of_lt jl⟩
    · rename_i hn
      have hr : i :: s ≠ r := by
        intro h'
        have j := h.length
        rw [← h'] at j
        exact Nat.not_succ_le_self _ j
      have ha := (k.2.2.resolve_left hr) i s rfl hn
      exact ⟨s, h, (List.append_inj' he rfl).1, ha, Nat.lt_succ_self _⟩

theorem earliest (hx : X ∈ C) (hr : r ∈ X) (s : Node) :
    ∃ t ∈ P.tree r X, P.hist r.length t = E.unfoldAt s ∧ Active U P.a t ∧
      ∀ u ∈ P.tree r X, P.hist r.length u = E.unfoldAt s → Active U P.a u → t.length ≤ u.length := by
  classical
  let Q (n : ℕ) := ∃ u ∈ P.tree r X, P.hist r.length u = E.unfoldAt s ∧
    Active U P.a u ∧ u.length = n
  have hq : ∃ n, Q n := by
    obtain ⟨t, ht, he, ha⟩ := P.active_hist (P.tree_open hx hr) (Subset.refl _) (E.mem s)
    exact ⟨_, t, ht, he, ha, rfl⟩
  obtain ⟨t, ht, he, ha, hl⟩ := Nat.find_spec hq
  refine ⟨t, ht, he, ha, ?_⟩
  intro u hu e k
  rw [hl]
  exact Nat.find_min' hq ⟨u, hu, e, k, rfl⟩

/-- Each clock is realized by an actual active stem of the original
system. The minimal active depth increases on every output edge. -/
theorem source_clock (hx : X ∈ C) (hr : r ∈ X) :
    ∃ f : Node → Node, (∀ s, RK (P.labels E s) (U (f s))) ∧
      (∀ s, r.length ≤ (f s).length) ∧
      (∀ s i, (f s).length < (f (i :: s)).length) := by
  classical
  choose f h using P.earliest E hx hr
  refine ⟨f, ?_, fun s => Grow.length (h s).1, ?_⟩
  · intro s
    obtain ⟨ht, he, ha, _⟩ := h s
    have e : P.state E s = P.a (f s) := by
      unfold state
      rw [← he, P.state_hist ht]
    refine ⟨E.idx (E.unfoldAt s) ∘ (fun i => P.a (i :: f s)), ?_⟩
    unfold labels
    rw [e, ← P.active ha, dist, Ultrafilter.map_map]
  · intro s i
    obtain ⟨u, hu, he, ha, j⟩ := P.preceding (v := E.unfoldAt s)
      (c := E.digit (E.unfoldAt s) i) (h (i :: s)).1 (h (i :: s)).2.1
    exact lt_of_le_of_lt ((h s).2.2.2 u hu he ha) j

end Presentation

end Stems

#print axioms Stems.Presentation.numbering
#print axioms Stems.Numbering.mem
#print axioms Stems.Numbering.inj
#print axioms Stems.Numbering.onto
#print axioms Stems.Numbering.image_iff
#print axioms Stems.Numbering.image_neg
#print axioms Stems.Numbering.map_free
#print axioms Stems.Numbering.map_test
#print axioms Stems.Presentation.state_mem
#print axioms Stems.Presentation.labels_image
#print axioms Stems.Presentation.labels_free
#print axioms Stems.Presentation.labels_test
#print axioms Stems.Presentation.state_pull
#print axioms Stems.Presentation.image_open
#print axioms Stems.Presentation.state_surjective
#print axioms Stems.Presentation.preceding
#print axioms Stems.Presentation.earliest
#print axioms Stems.Presentation.source_clock
