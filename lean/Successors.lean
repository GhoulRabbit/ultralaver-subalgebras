import StemMaps

/-!
# Matching immediate successors

The inverse map strictly increases lengths along a suitably restricted
target tree. A child of the source root therefore cannot jump more than
one level on that tree. The resulting immediate-successor map witnesses
the RK reduction by testing first-digit neighborhoods.
-/

namespace Stems

open Set

variable {U V : System} {e : Algebra V ≃o Algebra U} {s t : Node}

theorem Matched.longer (h : Matched e s t) (hu : ∀ r, Free (U r)) (hv : ∀ r, Free (V r))
    (hw : ∀ r, WeakP (V r)) :
    {i : ℕ | ∃ v, Matched e (i :: s) v ∧ t <:+ v ∧ t.length < v.length} ∈ U s := by
  obtain ⟨Y, hy, k⟩ := good_domain e hv hw t
  let B : Algebra V := ⟨cone t, cone_cl hv t⟩
  have hc (X : Algebra V) (hx : t ∈ X.val) :
      {i : ℕ | i :: s ∈ (e X).val} ∈ U s :=
    (show Cl U (e X).val from (e X).property).1 s ((h X).mpr hx)
  refine large_mono (large_inter (hc Y hy) (hc B List.suffix_rfl)) ?_
  rintro i ⟨hi, hj⟩
  obtain ⟨v, m⟩ := k _ hi
  have j : t <:+ v := (m B).mp hj
  refine ⟨v, m, j, ?_⟩
  by_contra hn
  obtain rfl := j.eq_of_length_le (Nat.le_of_not_lt hn)
  have he := m.injective hu h
  exact Nat.ne_of_gt (Nat.lt_succ_self s.length) (congrArg List.length he)

theorem Matched.immediate (h : Matched e s t) (hu : ∀ r, Free (U r)) (hv : ∀ r, Free (V r))
    (hp : ∀ r, WeakP (U r)) (hq : ∀ r, WeakP (V r)) :
    {i : ℕ | ∃ j : ℕ, Matched e (i :: s) (j :: t)} ∈ U s := by
  let Y := {v : Node | ∃ r : Node, Matched e r v ∧ v.length + s.length ≤ r.length + t.length}
  have ho : Opened V Y := by
    rintro v ⟨r, m, k⟩
    refine large_mono (m.symm.longer hv hu hp) ?_
    rintro j ⟨q, hq', _, ht⟩
    refine ⟨q, hq'.symm, ?_⟩
    rw [List.length_cons]
    omega
  have ht : t ∈ Y := ⟨s, h, Nat.le_of_eq (Nat.add_comm _ _)⟩
  obtain ⟨p, hpt, i⟩ := trace_basis hv ho ht
  let B : Algebra V := ⟨trace p, trace_cl hv p⟩
  have hm := (show Cl U (e B).val from (e B).property).1 s ((h B).mpr hpt)
  refine large_mono (large_inter hm (h.longer hu hv hq)) ?_
  rintro a ⟨ha, v, m, k, hv'⟩
  obtain ⟨r, m', j⟩ := i ((m B).mp ha)
  obtain rfl := m'.injective hu m
  have he : v ≠ t := fun e => (Nat.ne_of_gt hv') (congrArg List.length e)
  have hl : v.length ≤ (first t v :: t).length := by
    rw [List.length_cons]
    rw [List.length_cons] at j
    omega
  exact ⟨first t v, by rw [(first_below k he).eq_of_length_le hl]; exact m⟩

def fan (v : Node) (A : Set ℕ) := {w | w = v ∨ ∃ i ∈ A, i :: v <:+ w}

theorem fan_open {A : Set ℕ} (k : A ∈ V t) : Opened V (fan t A) := by
  intro v hv
  rcases hv with rfl | ⟨i, hi, h⟩
  · exact large_mono k fun j hj => Or.inr ⟨j, hj, List.suffix_rfl⟩
  · exact large_mono (large_all _) fun j _ =>
      Or.inr ⟨i, hi, h.trans (List.suffix_cons j v)⟩

theorem fan_child {i : ℕ} {A} (h : i :: t ∈ fan t A) : i ∈ A := by
  rcases h with he | ⟨j, hj, k⟩
  · exact (Nat.ne_of_gt (Nat.lt_succ_self t.length) (congrArg List.length he)).elim
  · rwa [child_unique (List.suffix_rfl (l := i :: t)) k]

theorem Matched.reduction (h : Matched e s t) (hv : ∀ r, Free (V r))
    (k : {i : ℕ | ∃ j : ℕ, Matched e (i :: s) (j :: t)} ∈ U s) : RK (V t) (U s) := by
  classical
  let f (i : ℕ) := if m : ∃ j, Matched e (i :: s) (j :: t) then m.choose else 0
  refine ⟨f, Ultrafilter.eq_of_le ?_⟩
  intro A ha
  have ht : t ∈ fan t A := Or.inl rfl
  obtain ⟨p, hp, j⟩ := trace_basis hv (fan_open (show A ∈ V t from ha)) ht
  let B : Algebra V := ⟨trace p, trace_cl hv p⟩
  have hm := (show Cl U (e B).val from (e B).property).1 s ((h B).mpr hp)
  apply Ultrafilter.mem_map.mpr
  refine large_mono (large_inter k hm) ?_
  rintro i ⟨hi, he⟩
  change ∃ j, Matched e (i :: s) (j :: t) at hi
  change f i ∈ A
  rw [show f i = hi.choose by simp only [f, dif_pos hi]]
  exact fan_child (j ((hi.choose_spec B).mp he))

theorem Matched.next (h : Matched e s t) (hu : ∀ r, Free (U r)) (hv : ∀ r, Free (V r))
    (hp : ∀ r, WeakP (U r)) (hq : ∀ r, WeakP (V r)) :
    RK (V t) (U s) ∧ RK (U s) (V t) ∧ ∃ i j, Matched e (i :: s) (j :: t) := by
  have k := h.immediate hu hv hp hq
  exact ⟨h.reduction hv k, h.symm.reduction hu (h.symm.immediate hv hu hq hp), large_exists k⟩

def Chain (f : ℕ → Node) := ∀ n, ∃ i, f (n + 1) = i :: f n

theorem Chain.length {f : ℕ → Node} (k : Chain f) (n : ℕ) :
    (f n).length = (f 0).length + n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨i, e⟩ := k n
    rw [e, List.length_cons, ih, Nat.add_assoc]

theorem match_chains (e : Algebra V ≃o Algebra U) (hu : ∀ r, Free (U r))
    (hv : ∀ r, Free (V r)) (hp : ∀ r, WeakP (U r)) (hq : ∀ r, WeakP (V r)) :
    ∃ x y : ℕ → Node, Chain x ∧ Chain y ∧
      ∀ n, RK (V (y n)) (U (x n)) ∧ RK (U (x n)) (V (y n)) := by
  classical
  let Pair := {z : Node × Node // Matched e z.1 z.2}
  obtain ⟨s, t, h⟩ := some_match e hv hq
  let start : Pair := ⟨(s, t), h⟩
  choose i j k using fun z : Pair => (z.property.next hu hv hp hq).2.2
  let step (z : Pair) : Pair := ⟨(i z :: z.val.1, j z :: z.val.2), k z⟩
  let seq (n) : Pair := Nat.rec (motive := fun _ => Pair) start (fun _ z => step z) n
  refine ⟨fun n => (seq n).val.1, fun n => (seq n).val.2, fun n => ⟨i (seq n), rfl⟩,
    fun n => ⟨j (seq n), rfl⟩, ?_⟩
  intro n
  have E := (seq n).property.next hu hv hp hq
  exact ⟨E.1, E.2.1⟩

end Stems

#print axioms Stems.Matched.longer
#print axioms Stems.Matched.immediate
#print axioms Stems.fan_open
#print axioms Stems.fan_child
#print axioms Stems.Matched.reduction
#print axioms Stems.Matched.next
#print axioms Stems.Chain.length
#print axioms Stems.match_chains
