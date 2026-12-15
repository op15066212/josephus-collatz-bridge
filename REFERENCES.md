# Sources and verification scope

This repository studies a particular Josephus-index observation of Collatz walks. It does not claim that the classical ingredients, rotation identities or theorems listed here are new. The bibliography is selective, not an exhaustive priority search.

## Mathematical context

- A. M. Odlyzko and H. S. Wilf, *Functional iteration and the Josephus problem* (1991). See [OW.lean](OW.lean) and [JOW.lean](JOW.lean) for the recurrence and the zero-based winner convention.
- C. Böhm and G. Sontacchi (1978), on the cycle equation for the Collatz problem. [CollatzIterate.lean](CollatzIterate.lean) develops an integer iterate formula and credits the related [SamuelSchlesinger formalization](https://github.com/SamuelSchlesinger/collatz-conjecture). The Lean core development here uses its own proofs.
- Related minimal-counterexample approach: [EuclidProofs/collatz-lean4](https://github.com/EuclidProofs/collatz-lean4). The small [local module](LeastCounterexample.lean) only supplies the elementary facts used by the merge arguments. No external convergence result is imported from that project.
- For the 3/2 recurrence and accelerated-map background cited in the source comments, see [OEIS A061419](https://oeis.org/A061419), [arXiv:2609.19007](https://arxiv.org/abs/2609.19007), [arXiv:2502.00948](https://arxiv.org/abs/2502.00948) and [arXiv:2605.13886](https://arxiv.org/abs/2605.13886). These contextual references are not additional Lean assumptions.
- Classical context: M. Morse and G. A. Hedlund, *Symbolic Dynamics II: Sturmian Trajectories* (1940). Finite profile complexity alone does not imply a global Sturmian word.
- For comparison, T. Tao, [Almost all orbits of the Collatz map attain almost bounded values](https://arxiv.org/abs/1909.03562). The quantifiers here differ from logarithmic-density results.

## Conditional inputs

[OpenAI mathematics, family 382](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/382.md) motivates the period-field and logarithm interfaces. This release does not import or certify those upstream results. See [PeriodBridge.lean](PeriodBridge.lean), and the explicit hypotheses of reset_sharp_via_field, height_of_sharp and height_of_log_gap in [OrbitMass.lean](OrbitMass.lean). The finite-convergence input to avoiding_complexity_46407 is also separate.

## Reading this snapshot

The [audit](Audit.lean) is the curated entry point. The imported files include supporting lemmas, examples and historical mathematical notes in Chinese. The Lean declarations, including every premise and quantifier, take precedence over informal notes. No private research history or external proof library is required. [Mathlib](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679) is obtained separately via Lake.
