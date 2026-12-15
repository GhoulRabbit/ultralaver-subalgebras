import Projections

/-!
# Simplicity without generic extensions

For a separating complete subalgebra the stem pairing is one-to-one on
its dense domain. At each matched point, the unique P-point law forces
the image of every source neighborhood to contain almost all immediate
successors. Thus a clopen and its complement have disjoint open images.
Taking the closure of the first image recovers the original clopen.
-/

namespace Stems

open Set

variable {U V : System} {C : Family} {s t : Node}

namespace Projection

variable (P : Projection U V C)

theorem live (hv : ∀ t, Free (V t)) (hq : ∀ t, WeakP (V t)) (h : P.pair s t) :
    {i : ℕ | ∃ v, P.pair (i :: s) v} ∈ U s := by
  obtain ⟨Y, hy, k⟩ := P.patch hv hq t
  exact large_mono ((P.sub.cl (P.e Y).property).1 s ((h Y).mpr hy)) fun _ hi => k _ hi

theorem child_law (hu : ∀ s, Free (U s)) (hv : ∀ t, Free (V t))
    (hp : ∀ s, PPoint (U s)) (hq : ∀ t, PPoint (V t)) (hc : Separates C) (h : P.pair s t) :
    ∃ f : ℕ → Node, (U s).map f = dist V id t ∧
      {i : ℕ | P.pair (i :: s) (f i)} ∈ U s := by
  classical
  let f (i : ℕ) := if k : ∃ v, P.pair (i :: s) v then k.choose else []
  have k : {i : ℕ | P.pair (i :: s) (f i)} ∈ U s := by
    refine large_mono (P.live hv (fun t => (hq t).weak) h) ?_
    intro i hi
    change ∃ v, P.pair (i :: s) v at hi
    change P.pair (i :: s) (f i)
    rw [show f i = hi.choose by simp only [f, dif_pos hi]]
    exact hi.choose_spec
  have hf : Free ((U s).map f) := by
    intro v he
    have hj := large_inter k (Ultrafilter.mem_map.mp he)
    have m (i : ℕ) (hi : i ∈ {i | P.pair (i :: s) (f i)} ∩ (f ⁻¹' {v})) :
        P.pair (i :: s) v := (show f i = v from hi.2) ▸ hi.1
    obtain ⟨i, hi⟩ := large_exists hj
    exact hu s i (large_mono hj fun j hk =>
      mem_singleton_iff.mpr (List.cons.inj (P.inj hc (m j hk) (m i hi))).1)
  have ht : Tends (Algebra V) ((U s).map f) t := by
    intro X hx
    let Y : Algebra V := ⟨X, hx⟩
    have hm := cl_iff.mp (P.sub.cl (P.e Y).property) s
    rw [Ultrafilter.mem_map]
    constructor
    · intro he
      exact (h Y).mp (hm.mpr (large_mono (large_inter k he) fun i hi =>
        (hi.1 Y).mpr hi.2))
    · intro he
      exact large_mono (large_inter k (hm.mp ((h Y).mpr he))) fun i hi => (hi.1 Y).mp hi.2
  have ha := represents_id hv
  have hb : t ∈ range (id : Node → Node) := ⟨t, rfl⟩
  have hd : range (id : Node → Node) ∈ (U s).map f :=
    large_mono (large_all _) fun x _ => ⟨x, rfl⟩
  have hs : Free (dist V id t) := (hv t).inj_map
    (f := fun i => i :: t) (fun _ _ e => (List.cons.inj e).1)
  exact ⟨f, unique_limit (algebra_complete V) ha hb hf ((hp s).map f) hd ht hs
    ((hq t).map _) (dist_support V id t) (dist_tends (algebra_complete V) ha t), k⟩

def img (A : Set Node) : Set Node := {t | ∃ s ∈ A, P.pair s t}

theorem img_open (hu : ∀ s, Free (U s)) (hv : ∀ t, Free (V t))
    (hp : ∀ s, PPoint (U s)) (hq : ∀ t, PPoint (V t)) (hc : Separates C)
    {A : Set Node} (ho : Opened U A) : Opened V (P.img A) := by
  rintro t ⟨s, hs, h⟩
  obtain ⟨f, e, k⟩ := P.child_law hu hv hp hq hc h
  have hw : P.img A ∈ (U s).map f := by
    exact Ultrafilter.mem_map.mpr (large_mono (large_inter (ho s hs) k) fun i hi =>
      ⟨i :: s, hi.1, hi.2⟩)
  rw [e] at hw
  exact Ultrafilter.mem_map.mp hw

include P in
theorem recover_all (hu : ∀ s, Free (U s)) (hv : ∀ t, Free (V t))
    (hp : ∀ s, PPoint (U s)) (hq : ∀ t, PPoint (V t)) (hc : Separates C) :
    C = Algebra U := by
  refine Set.Subset.antisymm (fun _ k => P.sub.cl k) ?_
  intro X hx
  have x : Cl U X := hx
  have hi := P.img_open hu hv hp hq hc x.1
  have hj := P.img_open hu hv hp hq hc x.2
  let Y : Algebra V := ⟨_, hi.closure⟩
  have hy := P.sub.cl (P.e Y).property
  have no (t) (k : t ∈ P.img Xᶜ) : t ∉ Y.val := by
    apply hj.avoid _ t k
    rintro v ⟨s, hs, h⟩ ⟨r, hr, h'⟩
    exact hs ((P.inj hc h' h) ▸ hr)
  have hw (t) : WeakP (V t) := (hq t).weak
  have e : X = (P.e Y).val := by
    apply Set.Subset.antisymm
    · intro s hs
      by_contra hn
      obtain ⟨r, ⟨hr, hn'⟩, t, h⟩ := P.dense hv hw (x.1.inter hy.2) ⟨s, hs, hn⟩
      exact hn' ((h Y).mpr (le_close (show t ∈ P.img X from ⟨r, hr, h⟩)))
    · intro s hs
      by_contra hn
      obtain ⟨r, ⟨hr, hn'⟩, t, h⟩ := P.dense hv hw (hy.1.inter x.2) ⟨s, hs, hn⟩
      exact no t ⟨r, hn', h⟩ ((h Y).mp hr)
  rw [e]
  exact (P.e Y).property

end Projection

def SimpleTrace (U : System) : Prop :=
  ∀ C : Family, CompleteSub U C → Splits C → C = Algebra U

theorem simple_trace (hu : ∀ s, Free (U s)) (hp : ∀ s, PPoint (U s))
    (hd : DistinctLabels U) : SimpleTrace U := by
  intro C h hs
  obtain ⟨V, hv, hr, ⟨e⟩⟩ := representation hu hp h hs
  let P : Projection U V C := ⟨h, e.symm⟩
  have hq (t) : PPoint (V t) := by
    obtain ⟨s, k⟩ := hr t
    exact k.point (hp s)
  exact P.recover_all hu hv hp hq (sub_separates hu hp hd h hs)

end Stems

#print axioms Stems.Projection.live
#print axioms Stems.Projection.child_law
#print axioms Stems.Projection.img_open
#print axioms Stems.Projection.recover_all
#print axioms Stems.simple_trace
