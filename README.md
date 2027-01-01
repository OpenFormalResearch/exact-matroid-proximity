# Strong proximity for exact optimization over valuated matroids

**OpenFormalResearch** · Unsigned research draft · 1 January 2027

[Read the paper (PDF)](paper.pdf) · [TeX source](paper/main.tex) · [Formal scope](FORMAL_SCOPE.md) · [Reproduce the checks](REPRODUCING.md)

> **AI disclosure.** ChatGPT and Codex agents carried out the mathematical exploration, proof development, writing, Lean formalization and automated checks. The human organizer set the goals and coordinated the work. The draft awaits independent human review. [Contributions and limitations](AI_DISCLOSURE.md)

## The result

Intersect a matroid basis polytope with $m$ equations with integer coefficients of absolute value at most $\Delta$. Specify **any optimal vertex** of this slice for a real linear cost. If the target is attainable by a basis, there is a minimum-cost basis at that target within $\ell_1$ distance $(1+m\Delta)^{O(m)}$ of the specified vertex. The bound is independent of the rank, the ground-set size and the cost magnitudes.

This addresses the [optimization question on page 4](https://arxiv.org/pdf/2404.03747v2#page=4) of Eisenbrand, Rohwedder and Węgrzycki under the [vertex convention of their Theorem 2](https://arxiv.org/pdf/2404.03747v2#page=3). An arbitrary relaxed optimum need not work. With zero costs and weights the centre of the rank-$r$ hypersimplex on $2r$ elements is at distance $r$ from every basis.

The key step combines exchanges that individually preserve or decrease cost. The exchanges can overlap. A short mixture has integral expected counts and admits a single realization of no greater cost. The paper also treats a change of target, valuated matroids and finite M-convex domains. For valuations the specified vertex is a vertex of the set of **optimal marginals**.

## What to check first

1. Compare Theorem 1 with [the exact optimization endpoint](lean/X09Polytope.lean) and the original question.
2. Inspect how Lemma 2 certifies each capacity and how Proposition 5 bounds the total probability assigned to a mixture.
3. Check Theorem 6 and Corollaries 7–9 against [the statement map](FORMAL_SCOPE.md). The inequality reduction and algorithmic complexity analysis in Section 6 rely on paper proofs.

## Reproduction

Read [the prerequisites](REPRODUCING.md) before running code. From a clean checkout, check the source inventory with `sh lean/verify.sh --check-inputs`. With the matching Lean toolchain and prebuilt libraries, `sh lean/verify.sh` builds the project in a fresh directory, checks axiom use and replays the declarations. Run `sh build-paper.sh` separately with the cached TeX bundle.

The reference run covers 141 project modules and 1,011 declarations, with zero omissions in replay. Inspect [the theorem types](lean/expected/endpoints.txt), [axiom report](lean/expected/axioms.tsv) and [replay report](lean/expected/replay.tsv). These checks concern the encoded propositions. Assessing the correspondence with the paper and the scope of prior work requires separate review.

## Feedback and reuse

Corrections, independent checks and pointers to earlier work are welcome through this repository's **Issues** tab. For a mathematical objection, include the theorem, the step in question and a proposed counterexample or reference when possible. For a reproduction problem, include the tool versions and a short redacted error message. Keep personal details, credentials and private logs out of public issues.

OpenFormalResearch identifies the project. This unsigned draft has not undergone human peer review. The literature review may be incomplete. See [rights and third-party notices](RIGHTS.md) before reuse.
