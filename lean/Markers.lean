import States

/-!
# Separating a large set of states and uniqueness of a P-point limit

The common marker construction is applied to two ultrafilters at once.
Their distinction by an arbitrary subset of the state space then pulls
back to a distinction by one clopen member of the subalgebra.
-/

namespace Stems

open Set

variable {U : System} {C : Family} {a : Node → Node}
variable {M F : Set Node} {b c : Node} {W Z : Ultrafilter Node}

structure Marks (C : Family) (b : Node) (W : Ultrafilter Node) (d : Node → Set Node) : Prop where
  mem : ∀ c, d c ∈ C
  miss : ∀ c, b ∉ d c
  unique : ∀ {c e t}, t ∈ d c → t ∈ d e → c = e
  large : {c | c ∈ d c} ∈ W

theorem finite_neighborhood (h : CompleteSub U C) {p : Node → Set Node → Prop}
    (hf : F.Finite) (hex : ∀ e ∈ F, ∃ X ∈ C, c ∈ X ∧ p e X)
    (hdown : ∀ e X Y, Y ⊆ X → p e X → p e Y) :
    ∃ X ∈ C, c ∈ X ∧ ∀ e ∈ F, p e X := by
  induction F, hf using Set.Finite.induction_on with
  | empty => exact ⟨_, h.top, mem_univ _, fun _ h => h.elim⟩
  | @insert e F _ _ ih =>
    obtain ⟨X, hx, hc, he⟩ := hex e (mem_insert _ _)
    obtain ⟨Y, hy, hc', he'⟩ := ih fun _ hi => hex _ (mem_insert_of_mem _ hi)
    refine ⟨_, h.meet hx hy, ⟨hc, hc'⟩, ?_⟩
    intro t ht
    rcases mem_insert_iff.mp ht with rfl | ht
    · exact hdown _ _ _ inter_subset_left he
    · exact hdown _ _ _ inter_subset_right (he' _ ht)

theorem thin (hw : Free W) (hp : PPoint W)
    (hd : range a ∈ W) (ht : Tends C W b) {u : Node → Set Node}
    (hu : ∀ c, u c ∈ C ∧ b ∉ u c) :
    ∃ M ∈ W, M ⊆ range a ∧ b ∉ M ∧ ∀ c, (M ∩ u c).Finite := by
  have hn (c : Node) : (u c)ᶜ ∈ W :=
    large_compl (mt (ht _ (hu c).1).mp (hu c).2)
  obtain ⟨L, hl, hf⟩ := hp.countable _ hn
  refine ⟨_, large_inter (large_inter hl hd) (large_compl (hw b)),
    fun _ k => k.1.2, fun k => k.2 rfl, ?_⟩
  intro c
  apply (hf c).subset
  rintro _ ⟨⟨⟨k, _⟩, _⟩, j⟩
  exact ⟨k, fun hj => hj j⟩

theorem isolate (h : CompleteSub U C) (ha : Represents C a) (hm : M ⊆ range a)
    {u : Node → Set Node} (hu : ∀ c, u c ∈ C ∧ b ∉ u c)
    (hc : ∀ c ∈ M, c ∈ u c) (hf : ∀ c, (M ∩ u c).Finite) (c : Node) :
    ∃ X ∈ C, b ∉ X ∧ (c ∈ M → c ∈ X) ∧ ∀ e ∈ M, e ∈ X → c = e := by
  by_cases k : c ∈ M
  · have ex : ∀ e ∈ (M ∩ u c) \ {c}, ∃ X ∈ C, c ∈ X ∧ e ∉ X := by
      intro e he
      exact ha.apart (hm k) (hm he.1.1) fun eq => he.2 (mem_singleton_iff.mpr eq.symm)
    obtain ⟨X, hx, hcx, hsep⟩ := finite_neighborhood h (p := fun e X => e ∉ X)
      ((hf c).diff (t := {c})) ex (fun _ _ _ i he hy => he (i hy))
    refine ⟨_, h.meet hx (hu c).1, fun j => (hu c).2 j.2, fun _ => ⟨hcx, hc c k⟩, ?_⟩
    intro e he hm'
    by_contra hn
    exact hsep e ⟨⟨he, hm'.2⟩, fun eq => hn (mem_singleton_iff.mp eq).symm⟩ hm'.1
  · exact ⟨_, h.bot, fun h => h, fun he => (k he).elim, fun _ _ he => he.elim⟩

theorem disjointify (h : CompleteSub U C) {u : Node → Set Node}
    (hu : ∀ c, u c ∈ C ∧ b ∉ u c ∧ (c ∈ M → c ∈ u c) ∧ ∀ e ∈ M, e ∈ u c → c = e) :
    ∃ d : Node → Set Node, (∀ c, d c ∈ C) ∧ (∀ c, b ∉ d c) ∧
      (∀ {c e t}, t ∈ d c → t ∈ d e → c = e) ∧ ∀ c ∈ M, c ∈ d c := by
  classical
  obtain ⟨f, hi⟩ := Countable.exists_injective_nat Node
  have ex (c : Node) :
      ∃ X ∈ C, X ⊆ u c ∧ (c ∈ M → c ∈ X) ∧ ∀ e, f e < f c → X ⊆ (u e)ᶜ := by
    by_cases k : c ∈ M
    · have hf : {e | f e < f c}.Finite := (finite_lt_nat (f c)).preimage hi.injOn
      have hex (e) (he : e ∈ {e | f e < f c}) :
          ∃ X ∈ C, c ∈ X ∧ X ⊆ (u e)ᶜ := by
        refine ⟨_, h.neg (hu e).1, ?_, Subset.refl _⟩
        intro h'
        have eq := (hu e).2.2.2 c k h'
        exact (ne_of_lt (show f e < f c from he)) (congrArg f eq)
      obtain ⟨X, hx, hcx, hsep⟩ := finite_neighborhood h (p := fun e X => X ⊆ (u e)ᶜ)
        hf hex (fun _ _ _ i j => i.trans j)
      exact ⟨_, h.meet hx (hu c).1, inter_subset_right, fun _ => ⟨hcx, (hu c).2.2.1 k⟩,
        fun e he => inter_subset_left.trans (hsep e he)⟩
    · exact ⟨_, h.bot, empty_subset _, fun he => (k he).elim, fun _ _ => empty_subset _⟩
  choose d hd using ex
  refine ⟨d, fun c => (hd c).1, fun c k => (hu c).2.1 ((hd c).2.1 k), ?_,
    fun c => (hd c).2.2.1⟩
  intro c e t hc he
  rcases lt_trichotomy (f c) (f e) with k | k | k
  · exact ((hd e).2.2.2 c k he ((hd c).2.1 hc)).elim
  · exact hi k
  · exact ((hd c).2.2.2 e k hc ((hd e).2.1 he)).elim

theorem common_markers (h : CompleteSub U C) (ha : Represents C a) (hb : b ∈ range a)
    (hw : Free W) (hp : PPoint W) (hd : range a ∈ W) (ht : Tends C W b)
    (hz : Free Z) (hq : PPoint Z) (he : range a ∈ Z) (hs : Tends C Z b) :
    ∃ d, Marks C b W d ∧ Marks C b Z d := by
  classical
  have ex (c) : ∃ X ∈ C, b ∉ X ∧ (c ∈ range a → c ≠ b → c ∈ X) := by
    by_cases k : c ∈ range a ∧ c ≠ b
    · obtain ⟨X, hx, hc, hn⟩ := ha.apart k.1 hb k.2
      exact ⟨_, hx, hn, fun _ _ => hc⟩
    · exact ⟨_, h.bot, fun h => h, fun hc hn => (k ⟨hc, hn⟩).elim⟩
  choose u hu using ex
  have hk (c) : u c ∈ C ∧ b ∉ u c := ⟨(hu c).1, (hu c).2.1⟩
  obtain ⟨M, hm, im, bm, fm⟩ := thin hw hp hd ht hk
  obtain ⟨N, hn, jn, bn, gn⟩ := thin hz hq he hs hk
  have hi : M ∪ N ⊆ range a := union_subset im jn
  have hc (c) (k : c ∈ M ∪ N) : c ∈ u c :=
    (hu c).2.2 (hi k) (by rintro rfl; exact k.elim bm bn)
  have hf (c) : ((M ∪ N) ∩ u c).Finite := by rw [union_inter_distrib_right]; exact (fm c).union (gn c)
  choose X hx using isolate h ha hi hk hc hf
  obtain ⟨d, dc, db, di, dm⟩ := disjointify h hx
  exact ⟨d, ⟨dc, db, @di, large_mono hm fun c k => dm c (Or.inl k)⟩,
    ⟨dc, db, @di, large_mono hn fun c k => dm c (Or.inr k)⟩⟩

theorem marker_recovery (h : CompleteSub U C) {d : Node → Set Node}
    (hd : Marks C b W d) (X : Set Node) :
    ∃ Y ∈ C, ∀ c, c ∈ d c → (c ∈ X ↔ c ∈ Y) := by
  refine ⟨_, h.join (F := d '' X) (by rintro _ ⟨c, _, rfl⟩; exact hd.mem c), ?_⟩
  intro c hc
  constructor
  · intro k
    exact le_close (mem_sUnion.mpr ⟨_, ⟨c, k, rfl⟩, hc⟩)
  · intro k
    by_contra hn
    refine (h.cl (hd.mem c)).1.avoid ?_ c hc k
    intro _ htc he
    obtain ⟨_, ⟨e, he, rfl⟩, hte⟩ := mem_sUnion.mp he
    exact hn (hd.unique hte htc ▸ he)

theorem unique_limit (h : CompleteSub U C) (ha : Represents C a) (hb : b ∈ range a)
    (hw : Free W) (hp : PPoint W) (hd : range a ∈ W) (ht : Tends C W b)
    (hz : Free Z) (hq : PPoint Z) (he : range a ∈ Z) (hs : Tends C Z b) :
    W = Z := by
  obtain ⟨d, dw, dz⟩ := common_markers h ha hb hw hp hd ht hz hq he hs
  apply Ultrafilter.ext
  intro X
  obtain ⟨Y, hy, k⟩ := marker_recovery h dw X
  have leq (Q : Ultrafilter Node) (hQ : Marks C b Q d) : X ∈ Q ↔ Y ∈ Q :=
    ⟨fun hX => large_mono (large_inter hX hQ.large) fun c hc => (k c hc.2).mp hc.1,
      fun hY => large_mono (large_inter hY hQ.large) fun c hc => (k c hc.2).mpr hc.1⟩
  rw [leq W dw, leq Z dz, ht _ hy, hs _ hy]


/-- A coherent choice of distributions and markers at the realized states. -/
structure Presentation (U : System) (C : Family) where
  sub : CompleteSub U C
  split : Splits C
  a : Node → Node
  rep : Represents C a
  w : Node → Ultrafilter Node
  d : Node → Node → Set Node
  free : ∀ {b}, b ∈ range a → Free (w b)
  point : ∀ {b}, b ∈ range a → PPoint (w b)
  image : ∀ {b}, b ∈ range a → ∃ s, a s = b ∧ dist U a s = w b
  active : ∀ {s}, Active U a s → dist U a s = w (a s)
  marks : ∀ {b}, b ∈ range a → Marks C b (w b) (d b)
  members : ∀ b c, d b c ∈ C
  drop : ∀ b c, b ∉ d b c
  apart : ∀ {b c e t}, t ∈ d b c → t ∈ d b e → c = e

theorem presentation (h : CompleteSub U C) (hs : Splits C) (hp : ∀ s, PPoint (U s)) :
    Nonempty (Presentation U C) := by
  classical
  obtain ⟨a, ha⟩ := h.representatives
  have ex (b : Node) : ∃ s, b ∈ range a → a s = b ∧ Active U a s := by
    by_cases k : b ∈ range a
    · obtain ⟨s, e⟩ := active_at h hs ha k
      exact ⟨s, fun _ => e⟩
    · exact ⟨[], fun k' => (k k').elim⟩
  choose src he using ex
  let w (b : Node) := dist U a (src b)
  have fw (b) (hb : b ∈ range a) : Free (w b) := (he b hb).2
  have pp (b) : PPoint (w b) := (hp (src b)).map _
  have rw' (b) : range a ∈ w b := dist_support _ _ _
  have tw (b) (hb : b ∈ range a) : Tends C (w b) b := by
    have k := dist_tends h ha (src b)
    rwa [(he b hb).1] at k
  have exd (b) : ∃ d : Node → Set Node, (b ∈ range a → Marks C b (w b) d) ∧
        (∀ c, d c ∈ C) ∧ (∀ c, b ∉ d c) ∧ ∀ {c e t}, t ∈ d c → t ∈ d e → c = e := by
    by_cases hb : b ∈ range a
    · obtain ⟨d, hd, _⟩ := common_markers h ha hb (fw b hb) (pp b) (rw' b) (tw b hb)
        (fw b hb) (pp b) (rw' b) (tw b hb)
      exact ⟨d, fun _ => hd, hd.mem, hd.miss, @hd.unique⟩
    · exact ⟨fun _ => ∅, fun k => (hb k).elim, fun _ => h.bot, fun _ h => h,
        fun h _ => h.elim⟩
  choose d hd using exd
  refine ⟨⟨h, hs, a, ha, w, d, fun {b} => fw b, fun {b} _ => pp b, ?_, ?_, fun {b} => (hd b).1,
    fun b => (hd b).2.1, fun b => (hd b).2.2.1,
    fun {b c e t} => @(hd b).2.2.2 c e t⟩⟩
  · intro b hb
    exact ⟨src b, (he b hb).1, rfl⟩
  · intro s k
    exact unique_limit h ha (mem_range_self s) k ((hp s).map _) (dist_support U a s)
      (dist_tends h ha s) (fw _ (mem_range_self s)) (pp _) (rw' _) (tw _ (mem_range_self s))

theorem Presentation.tends (P : Presentation U C) {b} (hb : b ∈ range P.a) :
    Tends C (P.w b) b := by
  obtain ⟨s, rfl, e⟩ := P.image hb
  rw [← e]
  exact dist_tends P.sub P.rep s

end Stems

#print axioms Stems.finite_neighborhood
#print axioms Stems.thin
#print axioms Stems.isolate
#print axioms Stems.disjointify
#print axioms Stems.common_markers
#print axioms Stems.marker_recovery
#print axioms Stems.unique_limit
#print axioms Stems.presentation
#print axioms Stems.Presentation.tends
