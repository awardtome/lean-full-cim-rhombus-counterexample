# A Counterexample to the Rhombus Criterion for the Full Characteristic Imset Polytope（完整特征 Imset 多面体菱形判据的反例）

**Zuan Fan (范祖桉), Hainan Normal University (海南师范大学)**  
2 December 2026

This repository gives a 14-vertex counterexample to [Linusson and Restadh, *Rhombus Criterion and the Chordal Graph Polytope*, Question 3.1](https://arxiv.org/html/2305.05275#S3). It concerns the polytope of **all** characteristic imsets of DAGs on a fixed labeled vertex set. It is not simply the seven-vertex example for the chordal graph polytope transferred unchanged: that pair does have alternative equal-sum witnesses among seven-vertex DAGs.

Two imsets (a,b) are vertices, but the segment joining them is not an edge. The only pair of imset vertices summing to (a+b) is the original pair, in either order. The explicit construction and mathematical verification argument are in [PROOF.md](PROOF.md).

## 中文摘要

对全部 14 顶点有向无环图的特征 Imset 取凸包。我们构造了两个顶点 (a,b)：它们的连线不是多面体的边，但不存在另一对顶点与它们有相同中点。证明分两步：先用 (z+w+t=a+2b) 且 (z) 不在线段上证明不相邻，再用精确布尔约束排除所有其他等和对。此前 7 顶点结果针对弦图多面体；本例处理的是原论文另行提出的完整多面体问题。14 是已构造反例的规模，并非已证明的最小规模。

## What is verified

- `FullCIMRhombus14.rhombus_criterion_false` in [Counterexample.lean](Counterexample.lean) states both claims in terms of the actual convex hull and its extreme points.
- The independent direct checker enumerates 1,421,906 distinct imsets on the coordinates where the endpoints agree. It finds exactly one unordered equal-sum pair, namely the endpoints.
- A smaller projection-based check is included as a secondary implementation. These checks do not determine the minimum possible number of vertices, nor does this repository claim priority over all other work.

## Reproduce

Install Lean 4.24.0 via Elan and Node.js 18+. From this repository:
```sh
lake exe cache get Mathlib.Analysis.Convex.Extreme Mathlib.Data.Real.Basic Mathlib.Tactic.Linarith Mathlib.Tactic.NormNum Mathlib.Tactic.Tauto
lake env lean -j 1 -s 65536 -E warning Counterexample.lean
node verify.js
node verify_direct.js
sha256sum -c SHA256SUMS
```

The direct checker has appreciably higher memory and time requirements than the projection-based checker. Lean's standard `bv_decide` obtains an LRAT certificate from CaDiCaL and checks it with Lean's certificate checker. This release uses the stock compiled checker: the audit lists `Lean.ofReduceBool` and `Lean.trustCompiler` alongside the usual axioms, with no `sorryAx`. The external SAT solver itself is not trusted. The independent Node.js checks use exact arithmetic and no SAT solver.
