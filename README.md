# Complete subalgebras of ultralaver forcing

Zirun Nie · Qiuzhen College, Tsinghua University · 23 December 2026 · Version 3.0

[Paper (PDF)](paper.pdf) · [Paper page](https://ghoulrabbit.github.io/ultralaver-subalgebras/) · [TeX source](paper.tex) · [Lean proofs](lean/README.md) · [Axiom audit](lean/verification.txt)

## Minimal degrees in ultralaver extensions

When does an ultralaver extension contain a minimal degree?

If a nonprincipal P-point is assigned to each level, a real of minimal degree over the ground model occurs exactly when the labels meet infinitely many near-coherence classes. In the finite case, every intermediate extension strictly above the ground contains a constant-system generic. In the infinite case, the completion contains continuum many pairwise nonisomorphic simple atomless complete subalgebras. In the example in Section 7, the even coordinates reproduce the forcing in a strictly intermediate extension, while an adaptive choice of coordinates yields a minimal degree.

Even when the labels depend on the entire stem, every atomless complete subalgebra is a tree completion. A projected branch may skip arbitrarily many input digits. Recording changes of state recovers the algebra and lets us choose the original labels witnessing the Rudin–Keisler reductions at strictly increasing depths.

For two level systems, a complete embedding of the target algebra into the source algebra amounts to matching a tail of the target with a subsequence of the source by Rudin–Keisler reductions. Here the source uses P-points and the target need only use weak P-points. For weak P-points on both sides, isomorphism is exactly agreement of label types on translated tails.

## Uniform readings in version 3.0

A new real may fail to be minimal for different reasons in different extensions. With only finitely many near-coherence classes of P-point labels, one sequence of Borel functions suffices in all extensions. Applied to a fixed real name wherever it is new, the sequence produces strictly decreasing degrees, each still new. The labels may vary with the entire stem.

For every complete subalgebra, one branch name generates its extension wherever the projected filter avoids the atoms. Fix any list of ambient function names. From this branch one can read a single function g such that g(n) strictly exceeds every entry in rows 0 through n at coordinate n for all sufficiently large n. A direct refinement of any tree suffices from the code of its stem onwards.

[Main theorem](paper.pdf#page=2) · [Level systems](paper.pdf#page=3) · [Direct bounds](paper.pdf#page=10) · [Projected branches](paper.pdf#page=12) · [Interval isomorphisms](paper.pdf#page=15) · [Schedules](paper.pdf#page=17) · [Minimal degrees](paper.pdf#page=19) · [Strict descent](paper.pdf#page=22) · [Finite test](paper.pdf#page=24) · [Formal proofs](paper.pdf#page=26)

## Version history

[v3.0](https://github.com/GhoulRabbit/ultralaver-subalgebras/tree/v3.0) · [v2.0](https://github.com/GhoulRabbit/ultralaver-subalgebras/tree/v2.0) · [v1.0](https://github.com/GhoulRabbit/ultralaver-subalgebras/tree/v1.0)

Version 2.0 adds the increasing depths in Theorem 1.1(1), weakens the target hypothesis in Theorem 1.2(1) and gives a uniform bound in Proposition 4.1. For each ambient function name, one name in the subalgebra works below a direct refinement of every tree. The bound holds from the code of the stem onwards. A second name depending on the stem works on the same refinement at every coordinate.

[Version 1.0](https://github.com/GhoulRabbit/ultralaver-subalgebras/tree/3646a27dd65d7fd840cc75925bf0f5e410061750) · [First PDF](https://github.com/GhoulRabbit/ultralaver-subalgebras/blob/3646a27dd65d7fd840cc75925bf0f5e410061750/paper.pdf)

## 树强迫扩张中的极小度

树强迫扩张何时含有极小度的实数？

对每层指定一个非主 P 点的 ultralaver 强迫，扩张中存在相对基模型的极小度实数，当且仅当这些标签落入无穷多个近相干类。即使标签依赖整个有限前缀，无原子的完全子代数仍有树表示。可以在沿分支严格递增的深度上选取原树标签，经 Rudin–Keisler 归约得到新标签。命题 4.1 还给出一个对所有树通用的支配名。对任意给定的树，保持树干不变作一次加细，从树干编码指定的坐标起，这个支配名就给出了原函数名的上界。

给定一个实数名，哪些扩张里它会产生新实数，事先未必知道。假设树上每个节点都标有一个非主 P 点，且这些标记只涉及有限个近相干类。定理 7.4 给出一列预先固定的 Borel 函数。只要输入实数是新的，这列函数依次读出的实数就都在基模型之外，生成的中间模型却逐个严格缩小。命题 4.2 还证明，一条投影分支足以读出一个严格上界，在每个充分大的位置 n 同时超过给定函数列中前 n+1 项在该处的值。

## Relation to earlier work

Judah and Shelah studied minimality with nonisomorphic Ramsey labels. Dow, Gubbi and Szymański proved the topological separation theorem used for individual isomorphisms. Goldstern and Goto treated d-minimality for Mathias forcing. Chen answered Hang Zhang’s Tianyuan Problems 8.1 and 8.3, and Weltsch characterized the generators for a fixed Ramsey ultrafilter. The paper studies the projected forcing itself, identifies the minimal-degree threshold for level systems and computes the shifts that preserve the extension. It also addresses the branch criterion in Remark 1 of Mohammad Golshani’s question 149316.

[Judah and Shelah, Section 2](https://shelah.logic.at/files/95608/338.pdf#page=5) · [Dow, Gubbi and Szymański, Theorem 1](https://doi.org/10.2307/2047257) · [Goldstern and Goto](https://arxiv.org/abs/2609.17153) · [Golshani, Remark 1](https://mathoverflow.net/questions/149316/a-special-c-c-c-forcing-notion-and-adding-minimal-generic-reals) · [Tianyuan, Section 8](https://arxiv.org/pdf/2608.26628v2#page=11) · [Chen](https://arxiv.org/abs/2609.29641v2) · [Weltsch](https://arxiv.org/abs/2612.07318)

## Verification and scope

Lean checks the algebraic classification in Theorems 1.1, 1.2 and 6.2 and Corollary 6.3. The formalization computes the Boolean value of the existence of a minimal real. It proves the direct bounds of Propositions 4.1 and 4.2 and constructs the Borel readings of Proposition 7.3 for ultralaver completions and the sequence of Theorem 7.4. It gives countable dense tests for evaluating the names on directed families. The passage from arbitrary intermediate models to complete subalgebras, the transitive-model interpretation, the general countable-chain-condition case of Proposition 7.3 and the full classification of individual interval isomorphisms in Theorem 5.4 are given in the text.

The check rebuilds all 81 modules with Lean 4.19.0 and audits 803 distinct declarations, including 575 named proofs. The recorded dependencies are confined to propositional extensionality, classical choice and quotient soundness. See the [proof guide](lean/README.md) for the definitions, theorem names and build instructions. The [recorded audit](lean/verification.txt) includes the SHA-256 digest of every Lean source.

The separate Python test for Section 8.3 compares the criteria with productive closed walks for 28,899 ordered comparisons, translated periodic tails for 15,876 word pairs and exhaustive component assignments for 961 product pairs. It takes the order of the labels and the large transitions as inputs. Run `python verify.py` with Python 3.10 or later and the standard library. [Verification code](verify.py) · [Recorded output](verification.txt).

To build the [paper](paper.pdf), run XeLaTeX twice on `paper.tex` with Times New Roman and TeX Gyre Termes Math installed.

PDF SHA-256 `a9253355daf88337c30c0be906b55e6077fdd4af60b81ef9081c4f20fc38c572`.

I set the research direction and requested checks against the original questions and related results, including formal verification. Astra, an AI assistant from OpenAI, selected the problem, developed the arguments, checked the literature, wrote the manuscript, and implemented and ran both the Lean proofs and the finite tests. This is a research preprint.

## Citation

Zirun Nie. Complete subalgebras of ultralaver forcing. Preprint, version 3.0, 23 December 2026. https://ghoulrabbit.github.io/ultralaver-subalgebras/
