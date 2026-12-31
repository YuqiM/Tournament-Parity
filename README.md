# Why fifteen forces five

**A Lean 4 proof of the Erdős–Moser disproof, with the exact value at fifteen.**

Every fifteen-vertex tournament has a transitive five-vertex subtournament.
A particular fifteen-vertex tournament has no transitive six-vertex subtournament.
Thus the largest size every tournament of order fifteen guarantees is **five**.

The [two-page proof](Fifteen-Forces-Five.pdf) and its [text version](Proof.md) use a parity argument on cyclic triples to get the
lower bound. The Lean kernel checks a concrete quadratic-residue construction for
the upper bound. The lower bound uses no enumeration of tournaments.

## What question does this answer?

Erdős and Moser [asked on p. 127, immediately after Theorem 1](https://www.renyi.hu/~p_erdos/1964-22.pdf#page=3)
whether the guaranteed size is always the floor of the binary logarithm plus one.
They specifically asked about four at fifteen. Our two-sided proof answers that
question and refutes the universal formula. It also refutes the equivalent universal
existence conjecture in the [1970 paper](https://doi.org/10.1016/S0021-9800%2870%2980061-8).
It does not evaluate the entire extremal function, establish the sharper fourteen-vertex
threshold, or claim a new historical solution. See [origins and roles](Attribution.md).

## Formal statements

The public targets are propositions with explicit quantifiers. A tournament has one
edge between any two distinct vertices. Its asymmetry forbids loops. A transitive
subtournament is an injection of a finite ordinal taking every increasing pair to
a directed edge. This is the usual ordered characterization because a transitive
tournament is a strict total order. No additional structure on the ambient vertices
is assumed.

| Lean declaration in namespace Order15 | Meaning |
| --- | --- |
| [historical_disproof](Main15.lean) | The universal existence assertion for all positive k is false. |
| [log_formula_false](Main15.lean) | The proposed equality fails as a universal statement on positive orders. |
| [exact_fifteen](Order15.lean) | Five is the largest guaranteed size at fifteen. |
| [all_large](Main15.lean) | For every k ≥ 5, every tournament on 2^(k−1) − 1 vertices contains a transitive k-set. |
| [force_family](Main15.lean) | For r ≥ 0, every order at least 15 × 2^r forces size 5 + r. |
| [Tournament.contains_iff](Main15.lean) | The injection formulation agrees with failure of list avoidance. |
| [Witness.tight](Witness.lean) | A concrete fifteen-vertex tournament avoids transitive sextuples. |

[Core15](Core15.lean) proves the neighborhood bounds. [Counting](Counting.lean)
counts cyclic triples, [Local15](Local15.lean) counts their common neighbors,
and [Incidence](Incidence.lean) double-counts directed pairs of sets.
[Main15](Main15.lean) combines these facts. [Order15](Order15.lean) uses
the [explicit witness](Witness.lean) to establish the exact maximum.

## Reproduction

Use Git, Python 3.10 or newer and elan. From a clean checkout at the selected
commit, run the following commands. The mathlib cache step is optional if all
dependencies will be compiled locally.

```sh
lean --version
lake exe cache get
lake build
lake env lean -DwarningAsError=true Audit.lean
python3 verify.py
```

[lean-toolchain](lean-toolchain) pins Lean 4.34.1.
[lake-manifest.json](lake-manifest.json) pins mathlib and eight additional
packages. The mathlib revision is d13f23b723b8a846827a245b89c10fc7d3f11612.
Keep the committed manifest. Updating it changes the inputs.

[verify.py](verify.py) checks all package revisions, compiles the seven proof
modules into an empty temporary directory with warnings as errors and audits
the eleven targets in [Audit.lean](Audit.lean). It then runs an independent Python
consistency check. No Python output is an input to any Lean theorem.
[Verification.txt](Verification.txt) records the source hashes and actual axiom
lists. The only reported axioms are propext, Classical.choice and Quot.sound.
The witness uses kernel reduction. The local check used preloaded dependencies at
the specified revisions. It did not test a fresh external download or obtain an
independent human review.

## Prize context

This work addresses the historical conjecture associated with
[JSP-001021](https://github.com/TheJustinSunPrize/awards/blob/main/problems/catalog-1001-1022.md#JSP-001021).
The formal interpretation requires maintainer review. No priority, award,
eligibility determination or independent verification is claimed.
