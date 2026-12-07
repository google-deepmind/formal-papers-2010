# A Separation of NP and coNP in Multiparty Communication Complexity

> This formalization is of the published version of the paper (DOI `10.4086/toc.2010.v006a010`) — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then, e.g. in a subsequent revision or extended publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A Separation of NP and coNP in Multiparty Communication Complexity*
- **Author(s)**: Dmitry Gavinsky Alexander A. Sherstov
- **Copyright**: Copyright © Dmitry Gavinsky Alexander A. Sherstov (retained under CC BY 3.0).
- **Source**: `toc-v006a010`; DOI: https://doi.org/10.4086/toc.2010.v006a010; Theory of Computing
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes Dmitry Gavinsky and Alexander A. Sherstov, *"A Separation of NP and coNP
in Multiparty Communication Complexity"*, Theory of Computing 6 (2010), 227–245
(`doi:10.4086/toc.2010.v006a010`), in Lean 4 (`v4.36.0`). All definitions, intermediate lemmas,
probabilistic and explicit separations, and multiparty disjointness bounds are proved in full under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero megatheorems.

Following the paper's sign convention (`Cslib.BitString.signVal`), `Bool.false` represents `+1`
and `Bool.true` represents `-1`, so Boolean negation `!F x` represents `-F(x)` and
`orFun m z = Cslib.threshold m 1 z` equals `false` (`+1`) iff `z = 0^m`.

## Modules

| Module | Contents |
| :--- | :--- |
| `Papers/toc-v006a010/Defs.lean` | Core definitions, sign-valued approximate degree, NOF nondeterministic and Merlin–Arthur models, complexity classes (`BPPcc`, `NPcc`, `coNPcc`, `MAcc`), and Proposition 2.1. |
| `Papers/toc-v006a010/Discrepancy.lean` | BNS–Chung–Tetali–Raz discrepancy bound (Theorem 3.1), Yao's minimax and generalized discrepancy method for randomized protocols (Theorems 3.2–3.4), Klauck's amplification (Theorem 4.3), and the generalized discrepancy method for nondeterministic and Merlin–Arthur protocols (Theorem 4.1, Corollary 4.2). |
| `Papers/toc-v006a010/DualAndPattern.lean` | Approximate-degree LP duality via Farkas' lemma (Fact 3.5), dual polynomial for `OR_m` (Theorem 5.1), Fourier-cancellation and `L¹`-expectation lemmas, and two-party pattern matrix bounds (Theorems 3.6–3.7). |
| `Papers/toc-v006a010/MultipartyPattern.lean` | Claims 5.3–5.4, union-size tail bounds for independent uniform `m`-subsets, and the David–Pitassi expected multiparty discrepancy bound (Theorem 5.2). |
| `Papers/toc-v006a010/NonExplicitSeparation.lean` | Player-reindexing invariance, class-separation bridge, nondeterministic upper bound for `F_α`, and the probabilistic separation (Theorem 5.5). |
| `Papers/toc-v006a010/SmallBiasGenerator.lean` | Explicit computable `r`-wise small-bias generator via Vandermonde parities over `GF(2^q)` and the AGHP powering construction (`Cslib.BitString.poweringWord`), block-disjoint coordinate embedding, `N(-explicitSepFn) ≤ ⌈log₂ n⌉ + 2`, and block-disjoint collision tail bounds. |
| `Papers/toc-v006a010/ExplicitDiscrepancy.lean` | Derandomized multiparty discrepancy bound (`explicitSep_discrepancy_le`) for the explicit construction. |
| `Papers/toc-v006a010/ExplicitSeparation.lean` | Explicit computable separation for `2 ≤ k ≤ (1 - ε) log₂ n` (Theorem 1.1) and unconditional non-degenerate joint non-vacuity witness. |
| `Papers/toc-v006a010/Disjointness.lean` | Pattern tensor discrepancy (Theorem 6.1), pattern tensor `N(-F)` and `MA(-F)` bounds (Theorem 6.2), multiparty disjointness embedding, and separation by disjointness for `2 ≤ k ≤ (1 / 2) log₂ log₂ n`. |
| `Papers/toc-v006a010.lean` | Root umbrella module re-exporting all nine submodules. |

## Paper-to-Lean Mapping

| Paper result | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Proposition 2.1 | `proposition_2_1`, `sum_pmf_comp_le_two_pow_sub_card` | `Defs.lean` |
| Theorem 3.1 (BNS–Chung–Tetali–Raz) | `theorem_3_1` | `Discrepancy.lean` |
| Theorem 3.2 (Yao's minimax) | `theorem_3_2`, `theorem_3_2_distributional_le_randomized` | `Discrepancy.lean` |
| Theorem 3.3 (Generalized discrepancy, 2-party) | `theorem_3_3`, `theorem_3_3_mul` | `Discrepancy.lean` |
| Theorem 3.4 (Generalized discrepancy, `k`-party) | `theorem_3_4`, `theorem_3_4_mul` | `Discrepancy.lean` |
| Fact 3.5 (Dual characterization of `deg_ε`) | `fact_3_5` | `DualAndPattern.lean` |
| Theorem 3.6 (Pattern matrix discrepancy) | `theorem_3_6` | `DualAndPattern.lean` |
| Theorem 3.7 (Pattern matrix method) | `theorem_3_7` | `DualAndPattern.lean` |
| Theorem 4.1 (Generalized discrepancy for `N` and `MA`) | `theorem_4_1_nondet`, `theorem_4_1_ma` | `Discrepancy.lean` |
| Corollary 4.2 (Bounds for `-F`) | `corollary_4_2_nondet`, `corollary_4_2_ma` | `Discrepancy.lean` |
| Theorem 4.3 (Klauck amplification) | `theorem_4_3`, `theorem_4_3_div` | `Discrepancy.lean` |
| Theorem 5.1 (Dual polynomial for `OR_m`) | `theorem_5_1` | `DualAndPattern.lean` |
| Theorem 5.2 (David–Pitassi discrepancy) | `theorem_5_2` | `MultipartyPattern.lean` |
| Claim 5.3 | `claim_5_3`, `claim_5_3_general` | `MultipartyPattern.lean` |
| Claim 5.4 | `claim_5_4` | `MultipartyPattern.lean` |
| Theorem 5.5 (Probabilistic separation) | `theorem_5_5`, `theorem_5_5_classes` | `NonExplicitSeparation.lean` |
| Theorem 1.1 (Explicit separation) | `theorem_1_1`, `theorem_1_1_classes`, `explicitSepFn`, `explicitSepFamily` | `ExplicitSeparation.lean`, `SmallBiasGenerator.lean` |
| Theorem 6.1 (Pattern tensor discrepancy) | `theorem_6_1` | `Disjointness.lean` |
| Theorem 6.2 (Pattern tensor `N(-F)` and `MA(-F)`) | `theorem_6_2` | `Disjointness.lean` |
| Section 6 (Disjointness separation, `k = Θ(log log n)`) | `multipartyDisj`, `nondetComplexity_multipartyDisj_le`, `patternTensorOR_subfunction_disj`, `disjointness_separation_loglog` | `Disjointness.lean` |

## Upstream Reuse

The formalization directly reuses upstream `CslibFrontier` and `Mathlib` carriers and theorems,
including:

- `Cslib.Communication.NOF.{Protocol, PublicCoin, cylinderIntersection, discrepancy}` and
  two-party `Cslib.Communication.{Protocol, PublicCoin, discrepancy}`;
- `Cslib.QueryComplexity.{approxDegree, card_le_six_mul_approxDegree_threshold_one_right_sq}`
  (Nisan–Szegedy bound for `OR_m`) and `Cslib.BitString.{signVal, threshold, chi, fourierCoeff, lowDegree}`;
- `Cslib.Foundations.LinearAlgebra.Matrix.Farkas` (`Matrix.not_exists_mulVec_le_iff`);
- `Cslib.BinaryField.{fieldTable, equivBits}` and `Cslib.BitString.{powerWord, poweringWord, isSmallBias_powering, IsSmallBias.isKWiseSmallBias_map_dotProduct, IsKWiseSmallBias.dist_map_restrict_le}` for the explicit computable derandomization of Theorem 1.1.

## Conventions

- In Theorem 6.1 (`Disjointness.lean`), the hypothesis uses the exact factor
  `N ≥ 4 e m^2 k 2^(2^k) / d` (with `k = k_total - 1` index players) and bounds `disc_P(H)`,
  matching Theorem 6.2 and the cited formulation in Sherstov (2008).
- Explicit constants in Theorems 3.7, 4.1, 4.3, 5.5, 1.1, and 6.2 are proved constructively with
  concrete rational factors (e.g., `1 / 86` in Theorem 3.7, `1 / 600` in Theorems 5.5 and 1.1,
  and `1 / 6` and `1 / 320` in Theorem 6.2).
