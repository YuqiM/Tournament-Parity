# Why fifteen forces five

A **tournament** has exactly one directed edge between each pair of distinct
vertices and no loops. Write TT(k) for k distinct vertices ordered so every
earlier vertex beats every later vertex. Let f(n) be the greatest k for which
every tournament on n vertices contains TT(k).

**Theorem.** We have f(15) = 5. Thus the proposed formula
f(n) = ⌊log₂ n⌋ + 1 fails. For every k ≥ 5, a tournament on
2^(k−1) − 1 vertices necessarily contains TT(k).

The 1964 paper explicitly asks whether f(15) = 4. Reid and Parker disproved
the conjecture in 1970 and also proved the stronger forcing result at fourteen.
Below is a direct counting proof for fifteen together with a finite witness.

## 1. A hypothetical counterexample

Suppose that a tournament on fifteen vertices has no TT(5). The vertices
a vertex beats are its successors. The vertices beating it are its predecessors.
In either neighborhood TT(4) is impossible, since adjoining the vertex as
source or sink would give TT(5).

A tournament avoiding TT(k+1) has fewer than 2^k vertices. This follows by
induction from the empty tournament at k = 0. In a nonempty tournament,
split at a vertex. The two neighborhoods avoid TT(k), so by induction they
have at most 2^(k−1) − 1 vertices each.

Consequently every vertex of our hypothetical tournament has exactly seven
successors and seven predecessors. In each of these two neighborhoods every
vertex has three successors and three predecessors by the same bound. For
any edge a → b, the common successors of a and b are precisely the successors
of b inside the successor neighborhood of a. Thus each pair has exactly three
common successors and, dually, three common predecessors. Each such triple is
cyclic, since otherwise the pair and triple in the appropriate order give TT(5).

## 2. Two counts of triangles

There are 455 triples. A transitive triple has a unique source, and any source
together with any two of its successors gives such a triple. This leaves

    455 − 15 × 21 = 140

cyclic triples. For each cyclic triple C let d be the number of vertices beaten
by all three and e the number beating all three. The three successor sets
have size seven, pairwise intersections of size three and triple intersection
of size d. Their union contains C because C is cyclic. The complement is
precisely the common predecessor set. Inclusion–exclusion gives

    e = 15 − (3 × 7 − 3 × 3 + d) = 3 − d.

Count pairs (C, P) with P an unordered pair of common successors of C. Each
pair P has exactly three common predecessors, themselves a cyclic triple.
So each of the 105 choices of P occurs exactly once. Reverse all arrows
to obtain the second equality.

    Σ choose(d, 2) = 105          Σ choose(e, 2) = 105

## 3. The parity obstruction

| (d,e) | choose(d,2) + choose(e,2) | Contribution above one |
| --- | ---: | ---: |
| (0,3) | 3 | 2 |
| (1,2) | 1 | 0 |
| (2,1) | 1 | 0 |
| (3,0) | 3 | 2 |

Let D count triangles with d = 3 and E count those with e = 3. Summing the table
gives 210 = 140 + 2(D + E), so D + E = 35.

But D = E. Count ordered pairs (A,B) of triples with all nine arrows from A
to B. Each triple is cyclic, since either triple together with two vertices of the
other would otherwise give TT(5). A triangle with d = 3 determines exactly
one such B, namely its three common successors. Conversely a triangle with
e = 3 determines exactly one A. Thus the same ordered pairs are counted once
by D and once by E. This forces twice an integer to equal 35, a contradiction.
Every tournament of order fifteen therefore contains TT(5).

## 4. Sharpness and propagation

On vertices 0 through 14 direct i → j precisely when j − i modulo 19 is in

    {1, 4, 5, 6, 7, 9, 11, 16, 17}.

These are the nonzero squares modulo 19. They contain exactly one of each
opposite pair, so this is a tournament. For a vertex subset S, define t(∅) = true.
For nonempty S set t(S) to true exactly when some v in S beats every other
vertex of S and t(S minus v) is true. The recurrence is exact by deleting or
prepending the source. Evaluating it in increasing subset-mask order gives

| Subset size | 0 | 1 | 2 | 3 | 4 | 5 | 6 through 15 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Transitive subsets | 1 | 15 | 105 | 322 | 366 | 90 | 0 |

[The Python check](independent.py) implements the recurrence on all 32,768
subsets. Separately, [the Lean kernel](Witness.lean) checks the absence of
every ordered transitive sextuple directly. Thus f(15) ≤ 5, proving equality.

Finally if N vertices force TT(k), then 2N vertices force TT(k+1), since
one neighborhood of any vertex has at least N members. At greater orders
restrict to a subset of the needed size. Consequently 15 × 2^r vertices
force TT(5+r) for r ≥ 0. Since 2^(4+r) − 1 ≥ 15 × 2^r, this disproves the
proposed witness at every k = 5+r. The original logarithm prediction at
fifteen was four.

## Sources and scope

- P. Erdős and L. Moser, [On the representation of directed graphs as unions of orderings](https://www.renyi.hu/~p_erdos/1964-22.pdf#page=3), 1964, pp. 125–132. See p. 127 after Theorem 1.
- K. B. Reid and E. T. Parker, [Disproof of a conjecture of Erdös and Moser on tournaments](https://doi.org/10.1016/S0021-9800%2870%2980061-8), Journal of Combinatorial Theory 9 (1970), 225–238. See the abstract and Theorem 4.
- [Project roles and prior submissions](Attribution.md). OpenAI ChatGPT developed and checked this proof at Yuqi Meng’s direction. No claim of priority or new historical solution is made.
