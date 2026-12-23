# Complete subalgebras of ultralaver forcing

[Stems.sources_increasing](ScheduledClassification.lean) proves Theorem 1.1(1) of the [paper](../paper.pdf), version 3.0. Given a system U of nonprincipal P-points and an atomless complete subalgebra D of the regular-open completion of the ultralaver poset for U, it constructs a system V of nonprincipal ultrafilters and an order isomorphism D ≃o RO(V). For each node s it chooses a node ρ(s) and a map from ℕ to ℕ pushing U(ρ(s)) forward to V(s). The lengths of the witnesses strictly increase along every output branch. [Stems.complete_subalgebra](RigidGenerics.lean) gives the original presentation without the extra depth constraint.

[Stems.scheduled_classification](ScheduledClassification.lean) proves Theorem 6.2 in both directions. For any candidate ordered set T, being order isomorphic to an atomless complete subalgebra of a given level completion is equivalent to being order isomorphic to the completion of some system with a strictly increasing RK schedule in the source levels. The target system may depend on the entire output prefix.

[Stems.level_embeddings](Tails.lean) and [Stems.level_isomorphisms](LevelClassification.lean) prove the two parts of Theorem 1.2. The embedding proof needs P-points in the source level system L and only weak P-points in the target level system M. It also gives [Stems.ppoint_level_embeddings](LevelClassification.lean) when both systems have P-point labels.

[Stems.simple_threshold](Threshold.lean) proves the algebraic equivalence (a) ↔ (b) of Theorem 1.1(3). A level system of nonprincipal P-points contains a simple atomless complete subalgebra exactly when its labels meet infinitely many near-coherence classes.

[Stems.uniform_classification](Selective.lean) and [Stems.uniform_selectivity](Selective.lean) prove Corollary 6.3. For a constant free P-point W, the possible presentations are those with each label below W in the Rudin–Keisler order. All atomless complete subalgebras are isomorphic to the whole precisely when W is selective.

[Stems.simultaneous_domination](UniformBounds.lean) proves the Boolean form of Proposition 4.1. One injection e from stems to ℕ is fixed before the ambient name f. We obtain a single subalgebra name g and a family of names a(r) in that subalgebra. Every tree with stem r has a refinement with the same stem on which a(r) bounds f at all coordinates and g bounds f from coordinate e(r) onwards. [Stems.eventual_reading](Evaluate.lean) gives the corresponding dense tests for the domination assertion in Theorem 1.1(2).

## Statement and conventions

* In [Ultralaver](Ultralaver.lean) a condition is a downward closed set of finite sequences with a stem comparable to every node. Each node at or beyond the stem has a large set of children. Smaller conditions are stronger. A stem is stored in reverse order, so the child with digit i is i :: s.
* In [Regular](Regular.lean) the regularization of a downward closed set A consists of the conditions below which A is dense. Its fixed points are the regular opens. The Boolean complement consists of the conditions with no refinement in A. The join of any family is the regularization of its union. The file checks these operations, including the empty and full regions, binary meets, the greatest disjoint region, double negation and the join with the complement.
* [RegularSub](RigidGenerics.lean) requires a family of regular opens closed under Boolean complement and ambient arbitrary joins, including the empty join. Closure under binary intersections is derived. [Atomless](RigidGenerics.lean) requires a nonempty proper subelement of every nonempty member. The conclusion uses the inclusion orders on the actual two families. An order isomorphism preserves arbitrary joins and meets by their universal properties, and preserves Boolean complements by uniqueness.
* In [Stems](Stems.lean) freeness excludes every singleton. The P-point condition takes a sequence of large sets and supplies a large pseudointersection modulo finite sets. The two assumptions are stated separately. RK uses the map operation on mathlib ultrafilters. The existence of nonprincipal P-points is not asserted.

## Algebraic proof

The proof works inside the ground model throughout. A clopen trace records the stems at which membership of a Boolean value can be decided positively without lengthening the stem. The trace of a condition consists exactly of its nodes from the stem onwards. [Ultralaver](Ultralaver.lean) proves density and order reflection. [Regular](Regular.lean) and [RigidGenerics](RigidGenerics.lean) identify this clopen presentation with the regular-open completion and transport the given subalgebra.

The difficulty is that a single state of the subalgebra may occur at many stems. [States](States.lean) finds an active occurrence even inside a prescribed open set. [Markers](Markers.lean) constructs disjoint clopens for two candidate successor laws at once. Recovery of arbitrary subsets on a large set then forces equality of those laws. This gives the distribution and marker statements of Section 3 in precisely the setting needed here.

[Histories](Histories.lean) records only changes of state. On the restricted tree, a stem satisfies the code of a history precisely when that history is an initial segment of its own. [ChangeTree](ChangeTree.lean) passes from finite histories to arbitrary clopen values. For each history v in the desired set A, follow all paths from v up to the first exit from A, excluding the exit. Project the resulting open preimage to the subalgebra. An outside history y fails the code of v if it does not extend v. If y extends v, no history in this run extends y, so the complement of the code of y separates the entire run from y. The join of the projections therefore recovers A. This replaces the generic-filter argument with an explicit proof on traces.

[Renumber](Renumber.lean) numbers the realized children and verifies freeness, the RK witnesses and surjectivity on clopens. [Pieces](Pieces.lean) constructs countably many disjoint local supports covering all nonroot stems. The closure of their union contains the root as well. [Representation](Representation.lean) glues their systems beneath a new root and proves the order isomorphism globally.

## The schedule

The forward argument gives a strengthening in [Stems.sources_increasing](ScheduledClassification.lean). Even when the source labels vary from node to node, one can choose an RK witness stem for each output node in such a way that the source depths increase strictly along output edges. No nesting of the chosen witness stems is asserted.

To obtain this extra information, suppress the exceptional changes at inactive stems. For each history choose an active occurrence at the least possible depth. Before an active occurrence of a one-letter extension of the history, the last change had an active predecessor realizing the shorter history. The least possible predecessor depth is therefore strictly smaller. Starting the local pieces at positive depths leaves depth zero for the new root. In a level system only the depths matter, giving the desired schedule.

In the reverse direction [Schedule](Schedule.lean) makes the digit maps surjective by altering them on a small set. At an input stem the reader either skips or appends a digit. Every open neighborhood contains a continuation at which the next scheduled digit is due. Hence the reader sends open sets to open sets. [Realization](Realization.lean) shows that the clopen pullback along this continuous open surjection preserves arbitrary joins and realizes the embedding. This direction uses no P-point assumption.

## Level comparisons

[CompletelyEmbeds](LevelNecessity.lean) takes L first and M second. It asks for an arbitrary complete subalgebra of the completion for L that is order isomorphic to the completion for M. Atomlessness of the image follows from this assumption. The subsequence test asks for b and a strictly increasing function j on the natural numbers with M(b+n) an RK image of L(j(n)) for every n. The isomorphism test asks for offsets a and b with mutual RK reductions between L(a+n) and M(b+n) for every n.

* [WeakPoints](WeakPoints.lean), [Barriers](Barriers.lean) and [Separation](Separation.lean) prove the stem form of the countable separation principle for weak P-points. At each stem the weak P-point property handles every nonprincipal first-digit law except the label itself. A finite list of inherited clopen restrictions handles equality. A putative non-stem point surviving the construction would have to choose a single child at every step while remaining below a fixed depth.
* [StemMaps](StemMaps.lean) and [Successors](Successors.lean) use these neighborhoods to follow an isomorphism on pairs of matching stems. Strict growth for the inverse map bounds the length of a forward jump by one. First-digit neighborhoods then give mutual RK reductions on paired chains.
* [LevelNecessity](LevelNecessity.lean) applies the chain argument directly to an isomorphism. For an embedding, first apply Theorem 6.2 to its image, obtaining a scheduled presentation W. Every label of W is a free RK image of a P-point. An isomorphism between the completions for W and M gives matched chains. The schedule along the W-chain is the required increasing subsequence in L.
* [Tails](Tails.lean) deletes finite prefixes by identifying a first-level split with a countable product and reindexing a double product. [FixedPoints](FixedPoints.lean) proves that an ultrafilter-preserving map on ℕ fixes a large set, using parity on descending edges and forward orbits. Mutual RK reductions therefore extend on large sets to a permutation. [LevelClassification](LevelClassification.lean) applies the permutations coordinatewise on the two tails.

## The algebraic threshold

Here simplicity means that every atomless complete subalgebra is the entire algebra. [Subalgebras](Subalgebras.lean) checks invariance of this condition under order isomorphisms, including transport of ambient joins and complements. [Near](Near.lean) defines near coherence by two finite-to-one maps on ℕ with equal pushforwards. Infinitely many classes means that no finite initial segment of the level list meets every class.

For sufficiency, select input levels from fresh classes in an order placing each parent before its children. Their labels have no pair with a common free RK image. In such a system [Distinct](Distinct.lean) shows that an atomless complete subalgebra separates stems. [Projections](Projections.lean) pairs a dense set of stems with those of a presentation of the subalgebra. In [Simplicity](Simplicity.lean) the uniqueness of a P-point limit forces this partial pairing to have open images. The two halves of a clopen partition have disjoint open images, so taking a closure recovers each original clopen in the subalgebra. This proves simplicity directly, and the schedule realizes the desired embedding.

For necessity, [CommonImage](CommonImage.lean) constructs a simultaneous finite-to-one image for each class in a countable list. [Visits](Visits.lean) finds a nonempty clopen patch on which visits to one class are dense. Reading just those digits into their common image gives an open map. Reading every other output then identifies two points of the patch. [LocalMaps](LocalMaps.lean) turns the resulting local map into a proper atomless complete subalgebra while leaving the complement of the patch unrestricted. [Threshold](Threshold.lean) applies this obstruction to the presentation supplied by Theorem 1.1(1).

## Constant systems

In [Normalization](Normalization.lean), a permutation at each input stem recodes its children. To determine the inverse permutation at an output stem one first decodes its prefix. The induced maps on clopens are inverse order isomorphisms even when the permutation depends on the entire input prefix.

[Selective](Selective.lean) defines selectivity by testing whether every function from ℕ to ℕ is constant or injective on a large set. This is equivalent to reversibility of every RK map with free image. In one direction an inverse on a large set suffices. In the other direction the fixed-point lemma applied to the composite gives a large set of injectivity. For a selective label, nodewise recoding now identifies every presentation with the constant system. Conversely, if every atomless complete subalgebra is isomorphic to the whole, apply that assertion to the constant system of an arbitrary free RK image. The tail comparison gives the reverse RK reduction.

[UniformFactors](UniformFactors.lean) checks an instructive boundary case. For a free selective label, every atomless complete subalgebra D has a **proper** atomless complete subalgebra F, with both F and D isomorphic to the whole. The argument derives the P-point property from selectivity and applies the threshold to a single near-coherence class.

## Domination by subalgebra names

A [FunctionName](Domination.lean) in D consists of the Boolean truth values of the upper cuts f(n) ≤ k, all in D. For each n the cuts increase with k and their ambient join is the unit. These are precisely the usual upper-cut codes for total functions from ℕ to ℕ. To force f(n) ≤ g(n) below q it suffices to check, for every k and every stronger tree t, that t in the kth cut for g(n) implies t in the corresponding cut for f(n).

* [Fronts](Fronts.lean) builds a barrier for each dense open set. [Cuts](Cuts.lean) combines the barriers so that after depth n every already attained bound on the nth coordinate is preserved and every path eventually attains some such bound.
* [Arrival](Arrival.lean) restricts each active transition map to a finite-to-one map, then discards changes to states with code below the code of the current stem. This leaves only finitely many possible incoming edges for each change of state, even when its source stem is unknown.
* [Patches](Patches.lean) combines these restrictions with the markers for a history. [HistBounds](HistBounds.lean) reduces uniform control of a coordinate to control at the finitely many first occurrences of a history. [CompactCuts](CompactCuts.lean) proves density of controlling histories. An infinite chain avoiding control yields a sequence of undecided arrivals. Any stem lying below infinitely many of them has a child with the same property, contradicting the barrier.
* [BoundedNames](BoundedNames.lean) constructs the new cuts. On a patch T take the complement of the projection of the part of T where a source bound fails. The markers of controlling histories show that each row has join one. [Domination](Domination.lean) transfers the result to the regular-open completion, giving a bound for every coordinate below a direct refinement with the prescribed stem.
* [UniformBounds](UniformBounds.lean) first chooses one bound per stem. At n take the maximum over the finitely many stems of code at most n. The one resulting name works for every original condition, from the code of its stem onwards. [Evaluate](Evaluate.lean) produces countably many dense tests. On any directed set of trees meeting all of them, each name has a unique reading and the subalgebra reading eventually dominates the ambient reading.

## Projection to a complete subalgebra

Let D be a complete subalgebra. An atom of D determines its whole projected filter. The complementary Boolean value d is where the projection can add information. [AtomProduct](AtomProduct.lean) constructs a complete subalgebra which agrees with D on d and uses every ambient event outside d. It is atomless and has the same source forcing. This allows the use of the increasing-depth representation before the input functions are known.

[ProjectedNames](ProjectedNames.lean) codes a single projected branch by the set of its initial segments. It constructs tests on the target tree which recover each event in D on the diffuse part. [DiagonalCuts](DiagonalCuts.lean) takes the maximum of the first n + 1 rows of a sequence at coordinate n. The theorem `strict_diagonal` uses one name in D. Below every tree of stem r a refinement of unchanged stem forces the bound strictly above the first n + 1 entries at n whenever n ≥ rankStem(r), on d.

[Stems.projected_diagonal](ProjectedDiagonal.lean) combines the branch and bound in Proposition 4.2. Given a countable set of ground filters Z, countably many events H and a countable family S of dense open tests in the target forcing, it produces countably many dense open tests in the source. A compatible directed family meeting these tests projects either to an atom filter or to a filter outside Z. In the second case the same branch passes S, decides the events in H and reads the bound by Borel tests on its initial segments. The upper cuts of all input names have unique values on this family.

## Real names and descent

A real name is a family of regular open values indexed by a countable set. [DegreeEvents](DegreeEvents.lean) defines the Boolean events for being new, being readable from another real by a ground Borel code and being of strictly smaller new degree. The join of the last event over all possible smaller reals gives the region of strict descent. The complement of that region within the new part is the region of minimality.

[Stems.optimal_drop](OptimalDrop.lean) finds one name readable from the input whose newness region is exactly the region of strict descent, and proves the exclusion of every reverse reading on every nonempty subregion. This is Proposition 7.3 for ultralaver completions. Freeness suffices for this step. The key point is to choose the pieces of the new name in the complete subalgebra generated by the input. Decisions made using unrelated coordinates of the ambient filter could destroy readability.

[Stems.minimum_value_threshold](ReaderList.lean) proves that the Boolean value of the existence of a minimal real is one or zero according as the level labels meet infinitely or finitely many near-coherence classes. It uses [minimal_real_threshold](NewNames.lean) and the conversion between local tests of minimality and Boolean values.

For a system of P-points covered by finitely many near-coherence classes, [DescendingDegrees](DescendingDegrees.lean) fixes a sequence of names starting with the input. Each later name has the same newness region as the first, is readable from every earlier name and admits no reverse reading on any nonzero part of that region. [Stems.evaluated_tower](TowerTests.lean) verifies Theorem 7.4 on names and supplies tests for simultaneous evaluation. The sequence and all forward readings precede the choice of any countable family of proposed reverse readings and any countable family of old reals. Below each condition in the newness region there is a directed family passing the tests, and every such family witnesses all the listed exclusions at once.

## Scope

The formal arguments for Theorems 1.1 and 1.2 operate on the regular open algebra, Boolean names and directed families. The text invokes the intermediate model theorem to pass from arbitrary intermediate models of ZFC to complete subalgebras. It also explains the interpretation of codes over transitive ground models. The countable tests above quantify over the lists supplied to them. The assertions about the full set-theoretic universe, the extension of Proposition 7.3 to arbitrary complete algebras with the countable chain condition and the full description of individual interval isomorphisms in Theorem 5.4 are proved in the text.

## Reproduction

Use Lean 4.19.0, the mathlib revision in [lakefile.toml](lakefile.toml) and Python 3.10 or later. From this directory run

```sh
lake update
lake exe cache get
lake env python verify.py --jobs 1 --report rerun.txt
```

The [combined entry point](UltralaverChecks.lean) imports all 80 source modules through its dependencies. The verifier compiles all 81 local modules in an empty object directory, treats warnings as errors and audits all 803 named declarations, including 575 proofs, using `#print axioms`. It allows `propext`, `Classical.choice` and `Quot.sound`. The [recorded run](verification.txt) lists the SHA-256 digest of each Lean source and the actual dependencies of each named proof.
