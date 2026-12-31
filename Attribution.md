# Origins and roles

The historical disproof is due to K. B. Reid and E. T. Parker (1970).
Their published result includes the stronger statement at fourteen vertices.
The original question is due to P. Erdős and L. Moser (1964). Full references
and locations are in [the proof](Proof.md).

Yuqi Meng (GitHub YuqiM) directed the project and requested a complete formal
proof and verification for prize consideration. OpenAI ChatGPT, including Codex
agents, developed the counting argument in this project, generated the Lean
formalization and documentation, and executed the checks. No assertion of
independent human mathematical review, personal hand-coding, or original
historical solver credit is made for Yuqi Meng.

Earlier public contributions exist. In particular,
[PR 1196](https://github.com/TheJustinSunPrize/awards/pull/1196)
describes a different formal proof via the stronger order-fourteen result.
[PR 710](https://github.com/TheJustinSunPrize/awards/pull/710) and
[PR 1246](https://github.com/TheJustinSunPrize/awards/pull/1246) also concern
this problem. [All related PRs](https://github.com/TheJustinSunPrize/awards/pulls?q=is%3Apr+%22JSP-001021%22)
should be considered in any priority review. The public descriptions were
consulted to check scope and overlap. This proof uses its own Lean definitions
and direct counting argument. It imports mathlib and no third-party solution
repository. We make no claim that the parity method is new to the literature.

The public catalog uses a broad heading. Here the historical question means
the conjecture stated on p. 127 of the original article, including its explicit
fifteen-vertex test. Determining every extremal value would be a different
and substantially larger task.
