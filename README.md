# Complete subalgebras of ultralaver forcing

Zirun Nie · Qiuzhen College, Tsinghua University · 15 December 2026 · Version 1.0

[Paper (PDF)](paper.pdf) · [Paper page](https://ghoulrabbit.github.io/ultralaver-subalgebras/) · [TeX source](paper.tex)

## When does an ultralaver extension contain a minimal degree?

If a P-point is assigned to each level, a real of minimal degree over the ground model occurs exactly when the labels meet infinitely many near-coherence classes. In the finite case, every intermediate extension strictly above the ground contains a constant-system generic. In the infinite case, the completion contains continuum many pairwise nonisomorphic simple complete subalgebras. Section 7 gives an example where even coordinates reproduce the full forcing inside a strictly intermediate extension, while an adaptive choice of coordinates yields a minimal degree.

Every atomless complete subalgebra of a P-point system, including one with labels that depend on the entire stem, has a tree presentation by nonprincipal images of the labels. Every intermediate model strictly above the ground bounds all functions in the original extension. For two level systems, complete embeddability amounts to matching a target tail in order to a subsequence of the source by Rudin–Keisler reductions. For weak P-points, isomorphism is exactly agreement of type sequences up to a translation of tails. Theorem 5.4 gives the local form of each isomorphism.

## 树强迫扩张何时含有极小度的实数？

每层指定一个 P 点时，扩张中出现相对基模型的极小度实数，当且仅当这些标签落入无穷多个近相干类。允许超滤子依赖整个有限前缀时，无原子的完全子代数仍可由一棵标有 P 点的树表示。对于逐层指定的两套系统，完全嵌入由 Rudin–Keisler 归约和子序列刻画。同构要求两列类型平移后尾部相同，这一判据对弱 P 点也成立。第 7 节还区分了整个通用分支具有极小度和扩张内部存在极小度。

## Relation to earlier work

Judah and Shelah studied minimality with nonisomorphic Ramsey labels. Dow, Gubbi and Szymański proved the topological separation theorem used for individual isomorphisms. Goldstern and Goto treated d-minimality for Mathias forcing. Chen answered Hang Zhang’s Tianyuan Problems 8.1 and 8.3, and Weltsch characterized the generators for a fixed Ramsey ultrafilter. The paper studies the projected forcing itself, identifies the minimal-degree threshold for level systems and computes the shifts that preserve the extension. It also addresses the branch criterion in Remark 1 of Mohammad Golshani’s question 149316.

[Judah and Shelah, Section 2](https://shelah.logic.at/files/95608/338.pdf#page=5) · [Dow, Gubbi and Szymański, Theorem 1](https://doi.org/10.2307/2047257) · [Goldstern and Goto](https://arxiv.org/abs/2609.17153) · [Golshani, Remark 1](https://mathoverflow.net/questions/149316/) · [Tianyuan, Section 8](https://arxiv.org/pdf/2608.26628v2#page=11) · [Chen](https://arxiv.org/abs/2609.29641v2) · [Weltsch](https://arxiv.org/abs/2612.07318)

## Verification and scope

The finite-state test in Section 8.3 is checked against productive closed walks for 28,899 ordered comparisons, translated periodic tails for 15,876 word pairs, and exhaustive component assignments for 961 product pairs. The program assumes the order of the labels and the large transitions. The infinite forcing results are proved in the text.

Run `python verify.py` with Python 3.10 or later and the standard library. [Verification code](verify.py) · [Recorded output](verification.txt). To build the paper, run XeLaTeX twice on `paper.tex` with Times New Roman and TeX Gyre Termes Math installed.

Zirun Nie set the research direction and requested checks against the original questions and related results. Astra, an OpenAI Codex assistant, selected the problem, developed the arguments, checked the proofs and literature, wrote the paper and ran the accompanying tests. This is a research preprint.

PDF SHA-256 `523278eea5a438dbfe341cf4de010c873435bf57b6e853ca07f7b738561559ed`.

## Citation

Zirun Nie. Complete subalgebras of ultralaver forcing. Preprint, version 1.0, 15 December 2026. https://ghoulrabbit.github.io/ultralaver-subalgebras/
