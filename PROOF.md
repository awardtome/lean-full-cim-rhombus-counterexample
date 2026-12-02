# Mathematical proof / 数学证明

Let (V={0,ldots,13}). For a DAG (G) on (V), define the characteristic imset by
[
c_G(S)=mathbf 1!left[exists vin S,; Ssetminus{v}subseteq operatorname{pa}_G(v)ight]
qquad (|S|ge 2).
]
Coordinates for smaller sets are padded with zero, which does not affect the polytope or its edges. Write (P=operatorname{conv}{c_G:G	ext{ is a DAG on }V}).

## Five explicit DAGs

Parent masks use bit (2^u) for vertex (u); column (v) is the parent set of (v). The labels below refer to DAGs, and (a,b,z,w,t) denote their imsets.

```
A 4230, 4640, 34, 10258, 3074,  256,  1,    0, 0, 0, 0, 64, 0, 128
B    0,  576,  8,     1, 1028,  265, 20, 8193, 0, 0, 0, 88, 3,   8
Z 4230, 4640, 34,     4, 1028,  256, 20, 8192, 0, 0, 0, 88, 0,   8
W    8,  576,  8, 10258, 3074,  265,  0, 8193, 0, 0, 0, 64, 3,   0
T   64,  576,  0,     1, 1028,  265, 20, 8193, 0, 0, 0, 88, 3,   8
```

The ranks in the Lean file increase along every arrow. For each row (G), list the masks (2^v+q) where (q) runs over the nonzero submasks of the parent mask of (v). These are exactly the positive coordinates. Comparing the five lists proves
[
z+w+t=a+2b.
]
Every binary vector generating (P) is an extreme point: a convex representation of a 0 or 1 on any coordinate forces all its positive-weight terms to agree on that coordinate. Moreover (z
otin[a,b]), because (a,b,z), restricted to the two coordinates ({0,1}) and ({0,6}), give ((1,1),(0,0),(1,0)), respectively. Since ((a+2b)/3in[a,b]) and equals ((z+w+t)/3) with a positive contribution from (z
otin[a,b]), the segment ([a,b]) is not a face and hence not an edge.

## Why there is no alternative equal-sum pair

Consider any DAGs (G,H) with (c_G+c_H=a+b). Any coordinate where (a) and (b) agree is forced in both imsets. Where they differ the two imsets must use opposite bits. In particular we can order the pair to make (c_G({0,1})=1). We must then show (c_G=a) on the 57 coordinates where (a,b) differ. This also forces (c_H=b).

The Lean certificate encodes each potential directed arrow by a Boolean variable, and a positive coordinate by a disjunction of the incoming stars on that subset. It constrains absent skeleton edges, the equal-sum bits in the 70-coordinate union of supports, and each minimal impossible incoming star whose vertex subset has zero in both endpoints. It forbids 25 explicit directed cycles in the two DAGs, each independently forbidden by strict topological ranks. The certificate proves that the conjunction of these constraints and the specified ({0,1}) bit implies all the 57 target bits. The constraints need not characterize all DAG pairs: every possible equal-sum DAG pair satisfies them, and that implication suffices. No numerical tolerance is involved.

The separate exhaustive checker gives an alternative. For a remaining set (R), choose a last vertex (v) in a topological order and a possible parent set (Qsubseteq Rsetminus{v}). On subsets of (R) containing (v), the only ones with positive coordinate are ({v}cup U) with (arnothing
e Usubseteq Q). All other subsets inherit their coordinate from the recursively constructed imset on (Rsetminus{v}). Prune against the binary coordinates on which (a,b) agree and deduplicate the resulting imsets. Every DAG is considered by this recursion, and every recursively constructed graph is acyclic because each added vertex is a sink. The 1,421,906 surviving distinct imsets can be encoded on the 70-coordinate support: for each code (x), its only possible partner code is (xmathbin{mathrm{xor}}(amathbin{mathrm{xor}}b)). Only the endpoint pair survives.

Thus ([a,b]) is not an edge but has no rhombus witness. This supplies a negative answer to Question 3.1. It is an upper bound of 14 on the minimum counterexample size, not a sharpness result.
