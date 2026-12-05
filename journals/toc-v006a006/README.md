# Rounds vs. Queries Tradeoff in Noisy Computation

Lean 4 (`v4.36.0`) formalization of Navin Goyal and Michael Saks, *"Rounds vs. Queries Tradeoff
in Noisy Computation"*, Theory of Computing 6(6), 2010.

## Source & Attribution

- **Title**: *Rounds vs. Queries Tradeoff in Noisy Computation*
- **Author(s)**: Navin Goyal and Michael Saks
- **Copyright**: Copyright © Navin Goyal and Michael Saks (retained under CC BY 3.0).
- **Source**: `toc-v006a006`; DOI: https://doi.org/10.4086/toc.2010.v006a006; Theory of Computing
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live inside `namespace Papers.toc_v006a006` and are re-exported from
`Papers/toc_v006a006.lean`:

| Module | Contents |
| --- | --- |
| `IteratedLog.lean` | Real-base `tower`, `iteratedLog`, `logStar`, threshold `exp (1 / exp 1) < b`, Galois connection, base-change and squaring bounds (Proposition 2.2) |
| `NoiseModels.lean` | Bernoulli noise (`Cslib.Probability.PMF.coin`), random / static / clairvoyant adversaries, upward-closed stochastic domination (Lemma 2.1), clairvoyant majority error bound |
| `Models.lean` | Deterministic and randomized parallel noisy decision trees (`ParallelDecisionTree`, `RandomizedPDT`), sequential/parallel composition (`bindTree`, `prodTree`), `OR_n`, `WHP_n`, `MAX_n` |
| `FastOr.lean` | Parallel majority filter `majorityFilterRound` and `FASTOR` algorithm (`fastOrTree`, `fastOrBoolTree`, Theorem 3.1) |
| `WhpReduction.lean` | Which Half Problem average error (`detWhpErr`, `randWhpErr`, `whpErr`), Yao's lemma, `OR_n`-to-`WHP_n` reduction (Lemma 4.2), tree restriction and Chebyshev helpers |
| `RoundElimination.lean` | Single-round elimination for `WHP_n` via augmented round-1 queries and likelihood-ratio concentration (Lemma 4.4) |
| `LowerBound.lean` | Iterated round elimination (Lemma 4.5, Corollary 4.6), `WHP_n` lower bound (Theorem 4.3), and `OR_n` rounds-vs-queries lower bound (Theorem 1.1 and special cases) |
| `ComparisonDet.lean` | Deterministic noisy `MAX_n` via `TRIVMAX` and Valiant-style two-stage schedule (`theorem_1_2_det_max_upper_bound`, Theorem 1.2) |
| `ComparisonRandLower.lean` | Noisy comparison-to-Boolean simulation (`qPert`, `simCompRandTree`) and `Ω(log_{1/ε}^*(n))` lower bound for randomized `MAX_n` (`theorem_1_3_rand_max_lower_bound`) |
| `Apxm.lean` | Approximate threshold filter `APXM(S, u)` built from `FASTOR` with clairvoyant retention and size guarantees (`apxmTree`, `exists_apxm_params`) |
| `PairwiseHash.lean` | 2-universal prime hash (`hashSet`), `O(log n)`-bit decoder (`decodeFourZMod`), and 1-round parallel von Neumann extractor (`vnExtractTree`) |
| `ComparisonRand.lean` | Derandomized noisy Reischuk algorithm (`theorem_1_3_rand_max_upper_bound`, `theorem_1_3_rand_max_tradeoff`), deterministic random-noise `MAX_n` (`corollary_1_4_det_max_random_noise`), and non-vacuity witnesses |

## Paper Results Map

| Paper Result | Lean Declaration (`Papers.toc_v006a006.*`) |
| --- | --- |
| Theorem 1.1 (general `OR_n` tradeoff) | `theorem_1_1_or_lower_bound` |
| Theorem 1.1 (1-round specialization) | `theorem_1_1_one_round` |
| Theorem 1.1 (linear-query specialization) | `theorem_1_1_linear_queries` |
| Theorem 1.2 (deterministic `MAX_n`) | `theorem_1_2_det_max_upper_bound` |
| Theorem 1.3 (randomized `MAX_n`, upper) | `theorem_1_3_rand_max_upper_bound` |
| Theorem 1.3 (randomized `MAX_n`, lower) | `theorem_1_3_rand_max_lower_bound` |
| Theorem 1.3 (randomized `MAX_n`, full) | `theorem_1_3_rand_max_tradeoff` |
| Corollary 1.4 (deterministic random-noise `MAX_n`) | `corollary_1_4_det_max_random_noise` |
| Lemma 2.1 (stochastic domination, repaired) | `lemma_2_1_repaired` (counterexample: `lemma_2_1_counterexample`) |
| Proposition 2.2 (iterated-log base change, repaired) | `proposition_2_2_repaired` (counterexamples: `proposition_2_2_counterexample_small_base`, `proposition_2_2_counterexample_factor`) |
| Theorem 3.1 (`FASTOR` under clairvoyant noise) | `theorem_3_1_fast_or`, `fastOrBoolTree_computes_or` |
| Lemma 4.2 (`OR_n` to `WHP_n` reduction) | `lemma_4_2_or_to_whp` |
| Theorem 4.3 (`WHP_n` lower bound) | `theorem_4_3_whp_lower_bound` |
| Lemma 4.4 (single-round elimination) | `lemma_4_4_round_elimination` |
| Lemma 4.5 (iterated round elimination) | `lemma_4_5_multi_round_elimination` |
| Corollary 4.6 (constant-error regime) | `corollary_4_6` |

## Formalization Notes

1. **Lemma 2.1 (Section 2.1, Lemma 2.1)**: The source states
   that for a non-increasing (downward-closed) event `E`, the probability under a clairvoyant
   adversary with error parameter at most `p` is bounded above by the probability under `i.i.d.`
   `Bernoulli(p)` noise. The inequality holds in the opposite direction for downward-closed events
   and holds as stated for non-decreasing (upward-closed) events. We prove a concrete counterexample
   for the literal downward-closed wording in `Papers.toc_v006a006.lemma_2_1_counterexample` and
   prove the repaired upward-closed statement in `Papers.toc_v006a006.lemma_2_1_repaired`. In
   addition, the proof of Theorem 3.1 (Section 3, Theorem 3.1) invokes Lemma 2.1 on a stopping-time event
   across adaptive rounds; our formal proof of `theorem_3_1_fast_or` avoids that step by applying
   round-by-round clairvoyant tree composition (`ParallelDecisionTree.clairvoyant_bindTree_le`)
   together with `clairvoyant_majority_error_le` directly.

2. **Proposition 2.2 (Section 2.2, Proposition 2.2)**: For `1 < a < b`, `x ≥ 1`, and
   `1 ≤ k ≤ log_a^*(x) - T` (where `T` is a constant depending only on `a` and `b`), the source
   states `log_a^(k)(x) ≤ (log_a b) log_b^(k)(x)` and `log_a^(k)(x^2) ≤ 2 log_a^(k)(x)`. Two
   edge cases affect the literal statement: first, for `1 < a ≤ exp(1 / e)` (such as `a = √2`),
   the real-base tower `tower a r 1` stays bounded above by `e`, so `{r | x ≤ tower a r 1}` is
   empty for `x > e` (`Papers.toc_v006a006.proposition_2_2_counterexample_small_base`); second,
   even above `exp(1 / e)`, the literal factor `log_a b` fails at `k = 2` for every `1 < a < b`
   (`Papers.toc_v006a006.proposition_2_2_counterexample_factor`). We prove the sharp repaired
   statement `Papers.toc_v006a006.proposition_2_2_repaired`, which requires only `1 < a < b` and
   `exp(1 / e) < b` with `k + T ≤ logStar b x` (not `exp(1 / e) < a`) and establishes the
   bound with factor `2 * log_a b`, and we use `logStar_sq_ge` in the lower-bound derivation of
   Theorem 1.3.

3. **Theorem 4.3 / Theorem 1.1 constant (Section 4.2, Theorem 4.3; Section 1, Theorem 1.1)**:
   The source states the constant `1 / 100` in Theorem 1.1 and Theorem 4.3 while
   substituting `1 / 160` in the recurrence calculation. Using the tightened recurrence parameter
   `u_j = 2^{j + 2} * 20 * Q / n_j`, we prove the claimed `1 / 100` constant directly in
   `theorem_4_3_whp_lower_bound` and `theorem_1_1_or_lower_bound`.

4. **Section 5.2 asymptotic display (Section 5.2)**: The exact perturbation probabilities
   `(q_{00}, q_{01}, q_{10}, q_{11})` in Section 5.2 are formalized verbatim in `qPert` and
   verified algebraically in `one_query_sim_law`; the subsequent asymptotic summary in Section 5.2
   interchanges `q_{01}` and `q_{10}` relative to the exact formulas, and is not needed for the
   exact proof of `theorem_1_3_rand_max_lower_bound`.
