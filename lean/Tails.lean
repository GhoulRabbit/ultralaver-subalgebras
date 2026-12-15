import LevelNecessity

/-!
# Dropping finitely many levels

The first level expresses a clopen algebra as a countable direct power
of the next algebra. Two successive powers collapse to one by a pairing
of the indices. This proves invariance under deleting any finite prefix
of a level sequence without restrictions on the labels.
-/

namespace Stems

open Set

def following (L : Levels) : Levels := fun n => L (n + 1)
def shift (L : Levels) (b : ℕ) : Levels := fun n => L (b + n)
abbrev LA (L : Levels) := Algebra (level L)

variable {L M : Levels}

def sectionAt (X : LA L) (i : ℕ) : LA (following L) := by
  refine ⟨{s | s ++ [i] ∈ X.val}, cl_iff.mpr ?_⟩
  intro s
  have h := cl_iff.mp (show Cl (level L) X.val from X.property) (s ++ [i])
  simp only [level, List.length_append, List.length_cons, List.length_nil] at h
  exact h

def topJoin (L : Levels) (F : ℕ → LA (following L)) : Set Node :=
  {s | rooted ({i | [] ∈ (F i).val} ∈ L 0) (fun i t => t ∈ (F i).val) s}

theorem top_branch (L : Levels) (F : ℕ → LA (following L)) (s : Node) (i : ℕ) :
    s ++ [i] ∈ topJoin L F ↔ s ∈ (F i).val := by
  simp only [topJoin, mem_setOf_eq, rooted_branch]

theorem top_cl (L : Levels) (F : ℕ → LA (following L)) : Cl (level L) (topJoin L F) := by
  apply cl_iff.mpr
  intro t
  induction t using List.reverseRecOn with
  | nil =>
    have eq : {i : ℕ | [i] ∈ topJoin L F} = {i | [] ∈ (F i).val} :=
      Set.ext fun i => top_branch L F [] i
    rw [eq]
    rfl
  | append_singleton s i _ =>
    have eq : {j : ℕ | j :: (s ++ [i]) ∈ topJoin L F} =
        {j | j :: s ∈ (F i).val} := Set.ext fun j => top_branch L F (j :: s) i
    rw [top_branch, eq]
    simp only [level, List.length_append, List.length_cons, List.length_nil]
    exact cl_iff.mp (show Cl (level (following L)) (F i).val from (F i).property) s

theorem section_le (X Y : LA L) : sectionAt X ≤ sectionAt Y ↔ X ≤ Y := by
  refine ⟨?_, fun h i _ k => h k⟩
  intro h t ht
  induction t using List.reverseRecOn with
  | nil =>
    have k := (show Cl (level L) X.val from X.property).1 [] ht
    apply (cl_iff.mp (show Cl (level L) Y.val from Y.property) []).mpr
    exact large_mono k fun i hi => h i (show [] ∈ (sectionAt X i).val from hi)
  | append_singleton s i _ => exact h i (show s ∈ (sectionAt X i).val from ht)

theorem sections (L : Levels) : Nonempty (LA L ≃o (ℕ → LA (following L))) := by
  have inj : Function.Injective (sectionAt (L := L)) := by
    intro X Y e
    exact le_antisymm ((section_le _ _).mp (le_of_eq e)) ((section_le _ _).mp (le_of_eq e.symm))
  have onto : Function.Surjective (sectionAt (L := L)) := by
    intro F
    refine ⟨⟨_, top_cl L F⟩, funext fun i => Subtype.ext (Set.ext fun s => top_branch L F s i)⟩
  exact ⟨⟨Equiv.ofBijective _ ⟨inj, onto⟩, fun {X Y} => section_le X Y⟩⟩

def powers {A B : Type} [LE A] [LE B] (e : A ≃o B) : (ℕ → A) ≃o (ℕ → B) where
  toEquiv := Equiv.arrowCongr (Equiv.refl _) e.toEquiv
  map_rel_iff' := by
    intro X Y
    exact ⟨fun h i => e.le_iff_le.mp (h i), fun h i => e.le_iff_le.mpr (h i)⟩

theorem flatten (A : Type) [LE A] : Nonempty ((ℕ → ℕ → A) ≃o (ℕ → A)) := by
  obtain ⟨u⟩ := nonempty_equiv_of_countable (α := ℕ) (β := ℕ × ℕ)
  let e := (Equiv.curry ℕ ℕ A).symm.trans (Equiv.arrowCongr u.symm (Equiv.refl A))
  refine ⟨⟨e, ?_⟩⟩
  intro X Y
  change (∀ i, X (u i).1 (u i).2 ≤ Y (u i).1 (u i).2) ↔ _
  constructor
  · intro h i j
    have k := h (u.symm (i, j))
    rw [u.apply_symm_apply] at k
    exact k
  · exact fun h i => h _ _

theorem drop_one (L : Levels) : Nonempty (LA L ≃o LA (following L)) := by
  obtain ⟨e⟩ := sections L
  obtain ⟨f⟩ := sections (following L)
  obtain ⟨g⟩ := flatten (LA (following (following L)))
  exact ⟨e.trans ((powers f).trans (g.trans f.symm))⟩

theorem drop_many (L : Levels) (b : ℕ) : Nonempty (LA L ≃o LA (shift L b)) := by
  induction b with
  | zero =>
    have e : shift L 0 = L := funext fun n => by simp [shift]
    rw [e]
    exact ⟨OrderIso.refl _⟩
  | succ b ih =>
    have e : shift L (b + 1) = following (shift L b) := by
      funext n
      unfold shift following
      congr 1
      omega
    obtain ⟨f⟩ := ih
    obtain ⟨g⟩ := drop_one (shift L b)
    rw [e]
    exact ⟨f.trans g⟩

theorem subsequence_sufficient (hu : ∀ n, Free (L n)) (hv : ∀ n, Free (M n))
    (h : Subsequence L M) : CompletelyEmbeds (level L) (level M) := by
  obtain ⟨b, j, hj, hk⟩ := h
  have h' : Scheduled L (level (shift M b)) :=
    ⟨fun t => j t.length, fun t _ => hj (Nat.lt_succ_self t.length), fun t => hk t.length⟩
  have hf : ∀ s, Free (level (shift M b) s) := fun _ => hv _
  obtain ⟨D, hd, _, ⟨e⟩⟩ := scheduled_sufficient hu hf h'
  obtain ⟨f⟩ := completion_iso hf
  obtain ⟨g⟩ := drop_many M b
  obtain ⟨q⟩ := completion_iso (U := level M) (fun s => hv s.length)
  exact ⟨D, hd, ⟨e.trans (f.symm.trans (g.symm.trans q))⟩⟩

/-- Theorem 1.2(1), with only the weak P-point condition on the target. -/
theorem level_embeddings (hu : ∀ n, Free (L n)) (hv : ∀ n, Free (M n))
    (hp : ∀ n, PPoint (L n)) (hq : ∀ n, WeakP (M n)) :
    CompletelyEmbeds (level L) (level M) ↔ Subsequence L M :=
  ⟨subsequence_necessary hu hv hp hq, subsequence_sufficient hu hv⟩

end Stems

#print axioms Stems.top_branch
#print axioms Stems.top_cl
#print axioms Stems.section_le
#print axioms Stems.sections
#print axioms Stems.flatten
#print axioms Stems.drop_one
#print axioms Stems.drop_many
#print axioms Stems.subsequence_sufficient
#print axioms Stems.level_embeddings
