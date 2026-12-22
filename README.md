# Complete subalgebras of ultralaver forcing

Zirun Nie · Qiuzhen College, Tsinghua University · 15 December 2026 · Version 2.0

[Paper (PDF)](paper.pdf) · [Paper page](https://ghoulrabbit.github.io/ultralaver-subalgebras/) · [TeX source](paper.tex) · [Lean proofs](lean/README.md) · [Axiom audit](lean/verification.txt)

## Minimal degrees in ultralaver extensions

When does an ultralaver extension contain a minimal degree?

If a nonprincipal P-point is assigned to each level, a real of minimal degree over the ground model occurs exactly when the labels meet infinitely many near-coherence classes. In the finite case, every intermediate extension strictly above the ground contains a constant-system generic. In the infinite case, the completion contains continuum many pairwise nonisomorphic simple atomless complete subalgebras. In the example in Section 7, the even coordinates reproduce the forcing in a strictly intermediate extension, while an adaptive choice of coordinates yields a minimal degree.

Even when the labels depend on the entire stem, every atomless complete subalgebra is a tree completion. A projected branch may skip arbitrarily many input digits. Recording changes of state recovers the algebra and lets us choose the original labels witnessing the Rudin–Keisler reductions at strictly increasing depths.

For two level systems, a complete embedding of the target algebra into the source algebra amounts to matching a tail of the target with a subsequence of the source by Rudin–Keisler reductions. Here the source uses P-points and the target need only use weak P-points. For weak P-points on both sides, isomorphism is exactly agreement of label types on translated tails.

## Revisions in version 2.0

Version 2.0 adds the increasing depths in Theorem 1.1(1), weakens the target hypothesis in Theorem 1.2(1) and gives a uniform bound in Proposition 4.1. For each ambient function name, one name in the subalgebra works below a direct refinement of every tree. The bound holds from the code of the stem onwards. A second name depending on the stem works on the same refinement at every coordinate.

[Version 1.0](https://github.com/GhoulRabbit/ultralaver-subalgebras/tree/3646a27dd65d7fd840cc75925bf0f5e410061750) · [First PDF](https://github.com/GhoulRabbit/ultralaver-subalgebras/blob/3646a27dd65d7fd840cc75925bf0f5e410061750/paper.pdf)

## 树强迫扩张中的极小度

树强迫扩张何时含有极小度的实数？

对每层指定一个非主 P 点的 ultralaver 强迫，扩张中存在相对基模型的极小度实数，当且仅当这些标签落入无穷多个近相干类。即使标签依赖整个有限前缀，无原子的完全子代数仍有树表示。新版证明可以在沿分支严格递增的深度上选取原树标签，经 Rudin–Keisler 归约得到新标签。命题 4.1 还给出一个对所有树通用的支配名。对任意给定的树，保持树干不变作一次加细，从树干编码指定的坐标起，这个支配名就给出了原函数名的上界。

## Relation to earlier work

Judah and Shelah studied minimality with nonisomorphic Ramsey labels. Dow, Gubbi and Szymański proved the topological separation theorem used for individual isomorphisms. Goldstern and Goto treated d-minimality for Mathias forcing. Chen answered Hang Zhang’s Tianyuan Problems 8.1 and 8.3, and Weltsch characterized the generators for a fixed Ramsey ultrafilter. The paper studies the projected forcing itself, identifies the minimal-degree threshold for level systems and computes the shifts that preserve the extension. It also addresses the branch criterion in Remark 1 of Mohammad Golshani’s question 149316.

[Judah and Shelah, Section 2](https://shelah.logic.at/files/95608/338.pdf#page=5) · [Dow, Gubbi and Szymański, Theorem 1](https://doi.org/10.2307/2047257) · [Goldstern and Goto](https://arxiv.org/abs/2609.17153) · [Golshani, Remark 1](https://mathoverflow.net/questions/149316/) · [Tianyuan, Section 8](https://arxiv.org/pdf/2608.26628v2#page=11) · [Chen](https://arxiv.org/abs/2609.29641v2) · [Weltsch](https://arxiv.org/abs/2612.07318)

## Verification and scope

Lean checks Theorem 1.1(1), the equivalence of (a) and (b) in Theorem 1.1(3), both parts of Theorem 1.2, Proposition 4.1 in Boolean upper-cut form, Theorem 6.2 and Corollary 6.3. It also proves a dense-set criterion for reading the eventual bound in Theorem 1.1(2). The passage to actual intermediate models, generic branches and minimal degrees, as well as the full description of individual interval isomorphisms in Theorem 5.4, is given in the text.

The check rebuilds all 45 modules with Lean 4.19.0 and audits 381 named proofs. The recorded dependencies are confined to propositional extensionality, classical choice and quotient soundness. See the [proof guide](lean/README.md) for the definitions, theorem names and build instructions. The [recorded audit](lean/verification.txt) includes the SHA-256 digest of every Lean source.

The separate Python test for Section 8.3 compares the criteria with productive closed walks for 28,899 ordered comparisons, translated periodic tails for 15,876 word pairs and exhaustive component assignments for 961 product pairs. It takes the order of the labels and the large transitions as inputs. Run `python verify.py` with Python 3.10 or later and the standard library. [Verification code](verify.py) · [Recorded output](verification.txt).

To build the [paper](paper.pdf), run XeLaTeX twice on `paper.tex` with Times New Roman and TeX Gyre Termes Math installed.

PDF SHA-256 `9122bc1c9f23d65566927016462b987f79a432880abf93c36696daa83f351126`.

I set the research direction and requested checks against the original questions and related results, including formal verification. Astra, an AI assistant from OpenAI, selected the problem, developed the arguments, checked the literature, wrote the manuscript, and implemented and ran both the Lean proofs and the finite tests. This is a research preprint.

## Citation

Zirun Nie. Complete subalgebras of ultralaver forcing. Preprint, version 2.0, 15 December 2026. https://ghoulrabbit.github.io/ultralaver-subalgebras/
