# Stock Loan with Automatic Termination Clause, Cap and Margin

Lean 4 formalization of:

> **Shuqing Jiang, Zongxia Liang, Weiming Wu**,
> *Stock loan with Automatic termination clause, cap and margin*,
> `arXiv:1005.1357v2` (2010), https://arxiv.org/abs/1005.1357.

## Scope & Summary

This formalization covers all definitions, foundational stochastic-calculus and optimal-stopping
machinery, and sound mathematical results of `arXiv:1005.1357v2` (`Revision_to_CMA.tex`),
including Sections 2–4, Appendix Lemma 9.1, Sections 6–7, and the valid capped-margin optimality
regimes of Section 5, entirely under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero `sorry`s.

During formal verification, several claims in the compiled source (`arXiv:1005.1357v2`) were found
to be false as literally stated:

- **Repairable discrepancies (Sections 3–4)**: counterexamples and sharp repaired theorems are
  proved for Theorem 3.1, Lemma 4.1 (at the critical discriminant `μ² = 2λ`), Propositions 4.1–4.2
  (at the boundary `a = q`), and Proposition 4.3 (disjunction typo), with all downstream results of
  Sections 3–4 (Corollary 4.1 and Theorem 4.1) proved in full.
- **Refuted key results (Section 5 & Section 6)**: literal Theorem 5.1 (equations (5.3)–(5.4)),
  literal Theorem 5.2 (eq. (5.7) and the `L > b` stopping-time claim), and the Section 6 prose claim
  that `S₀ ≥ b ∧ L` forces `c = 0` are formally refuted under standard Lean axioms retaining all
  standing and local paper hypotheses; see [Refuted Key Results](#refuted-key-results) and
  [Formalization Notes](#formalization-notes) below. In addition, the sharp sound optimality
  theorems for `cappedValueHigh` (eq. (5.6), `L ≥ b`, `r ≤ γ`) and `cappedValueLow` (eq. (5.7),
  `L < b`, `r ≤ γ` under the sharp margin non-domination condition `k * a * (L / a)^λ₂ ≤ L - q`)
  are proved directly under standard Lean axioms.

## Source & Attribution

- **Title:** Stock loan with Automatic termination clause, cap and margin
- **Authors:** Shuqing Jiang, Zongxia Liang, Weiming Wu
- **Original copyright:** Copyright (c) 2010 the author(s)
- **Source identifier:** `arXiv:1005.1357v2` (https://arxiv.org/abs/1005.1357)
- **Source license:** Creative Commons Attribution 3.0 Unported (CC BY 3.0),
  https://creativecommons.org/licenses/by/3.0/
  (legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Warranty disclaimer:** As provided in Section 5 of CC BY 3.0, the original work and this
  adaptation are provided as-is without warranties of any kind.
- **Adaptation notice:** This directory contains an AI-generated Lean 4 formalization adapting the
  mathematical definitions, statements, and proofs of the source paper into machine-checked Lean 4
  code (including formal disproofs and sharp repairs documented below).
- **Non-endorsement:** The original authors have not endorsed and are not affiliated with this
  formalization.

## Refuted Key Results

Each refutation below is a public, zero-`sorry` Lean 4 theorem proved solely under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) on a genuine filtered Brownian motion
(`gluedWienerProcess` on `stdWienerInfinitePi`) retaining all standing and local hypotheses of the
source paper (`arXiv:1005.1357v2`). Joint inhabitation of the Section 5 standing hypotheses is
separately witnessed by `Papers.arxiv_1005_1357.nonvacuity_section_5_standing_witness`.

- **Theorem 5.1, Part (1) (eq. (5.3), `Revision_to_CMA.tex:1069-1096`, `arXiv:1005.1357v2`)** — refuted by `Papers.arxiv_1005_1357.thm_5_1_part1_regularity_inconsistent` (any function satisfying `g(x) = min x L - q` for `x ≥ b` with `b < L` fails to be differentiable at `L`, contradicting `C¹[(0, ∞) \ {a, b ∧ L}]`) and `Papers.arxiv_1005_1357.thm_5_1_part1_disproof` (even on `C¹[(0, ∞) \ {a, b, L}] ∩ C²[(0, ∞) \ {a, b, L}]`, `cappedValueHighAlt` with `r = 1/2 < γ = 5/2`, `δ = 1`, `σ = 2`, `a = 4`, `q = 15`, `k = 1/2`, `b < L = 400`, `x = 1600` satisfies every equation of (5.3) yet gives `385 < 770 ≤ cappedMarginStockLoanValue`, and `τ_b ∧ τ_L = 0` is strictly suboptimal).
- **Theorem 5.1, Part (2) (eq. (5.4), `Revision_to_CMA.tex:1097-1116`, `arXiv:1005.1357v2`)** — refuted by `Papers.arxiv_1005_1357.thm_5_1_part2_disproof` with zero relaxation (`b ∧ L = L`): `cappedValueLowAlt` satisfies `ContinuousOn (Ioi 0)`, `ContDiffOn ℝ 1` and `ContDiffOn ℝ 2` on `Ioi 0 \ {a, min b L}`, and every equation of (5.4) for `r = 1/2 < γ = 5/2`, `δ = 1`, `σ = 2`, `a = 4`, `q = 15`, `k = 1/2`, `L = 16 ≤ b`, `x = 64`, yet `cappedValueLowAlt ... 64 = 1 < 2 ≤ cappedMarginStockLoanValue ... 64`, and `τ_L = 0` is strictly suboptimal.
- **Theorem 5.2 (eqs. (5.6)–(5.7), `Revision_to_CMA.tex:1181-1188`, `arXiv:1005.1357v2`)** — refuted by `Papers.arxiv_1005_1357.thm_5_2_low_cap_disproof` (for `L = 16 < b`, `k = 1/2 ≤ h(q/a)`, `x = 16`, eq. (5.7) gives `L - q = 1 < 4 = k * a * (L / a)^λ₂ = ∫ payoff(⊤) ≤ cappedMarginStockLoanValue`) and `Papers.arxiv_1005_1357.thm_5_2_high_cap_stopping_time_disproof` (for `L = 400 > b`, `x = 1600`, the claimed optimal stopping time `τ_b ∧ τ_L = 0` gives `385 < 770 = cappedValueHigh = cappedMarginStockLoanValue`).
- **Section 6 high-price service fee claim (`Revision_to_CMA.tex:1236-1240`, `arXiv:1005.1357v2`)** — refuted by `Papers.arxiv_1005_1357.sec_6_high_price_fee_zero_disproof`: in the case `S₀ ≥ b ∧ L`, `min S₀ L - q = S₀ - q + c` implies `c = L - S₀ < 0 ≠ 0` whenever `S₀ > L` (contrary to the prose claim that `c` must be zero).

Downstream results omitted as depending on refuted Theorems 5.1 and 5.2: literal unconditional verification under (5.3)–(5.4) for `x > L`, unconstrained `L < b` valuation without `k * a * (L / a)^λ₂ ≤ L - q`, and the Section 6 `c = 0` fee claim for `S₀ > L`.

## Formalization Notes

1. **Theorem 3.1 (`Revision_to_CMA.tex:383-404`, `arXiv:1005.1357v2`) — missing
   growth bound (repairable)**:
   As literally stated, Theorem 3.1 omits a linear growth bound such as `f(x) ≤ x` (proved for the
   value function in Proposition 3.1). Without it, the spurious quadratic
   function `f(x) = 4(x² - x) · 1_{x > 1}` satisfies every hypothesis of Theorem 3.1 on
   `r = 1, γ = 2, δ = 0, σ = 1, q = 2, a = 1, b = 3` while strictly exceeding `stockLoanValue`
   at `x = 2` (`Papers.arxiv_1005_1357.thm_3_1_variational_counterexample`). Adding the sharp
   growth bound `f(x) ≤ x` yields the repaired verification theorem
   `Papers.arxiv_1005_1357.thm_3_1_verification_repaired`, from which Corollary 4.1
   (`cor_4_1_expectform`) and Theorem 4.1 (`thm_4_1_mainresult`) follow unconditionally.

2. **Lemma 4.1 (`Revision_to_CMA.tex:751-765`, `arXiv:1005.1357v2`) — critical
   discriminant `μ² = 2λ` (repairable)**:
   When `μ² - 2λ = 0`, the denominator `exp(√(μ² - 2λ) (b₀ - a₀)) - exp(-√(μ² - 2λ) (b₀ - a₀))`
   vanishes (`0 / 0`), so the literal hyperbolic ratio evaluates to `0` whereas the true Laplace
   transform is positive (`Papers.arxiv_1005_1357.lemma_4_1_critical_counterexample`). The
   strictly positive discriminant case (`μ² - 2λ > 0`) is proved in
   `Papers.arxiv_1005_1357.lemma_4_1_upperHit_laplace`, and the limiting critical formula
   `exp(μ (b₀ - x₀)) * (x₀ - a₀) / (b₀ - a₀)` is proved in
   `Papers.arxiv_1005_1357.lemma_4_1_critical`.

3. **Propositions 4.1–4.2 (`Revision_to_CMA.tex:880-941`, `arXiv:1005.1357v2`) — boundary case `a = q` (repairable)**:
   Under the standing inequality `0 < a ≤ q`, when `a = q` we have `q / a = 1` and
   `smoothFitPoly ... y > 0` for all `y > 1`, so no root `y* > q / a` exists
   (`Papers.arxiv_1005_1357.prop_4_1_eq_a_q_counterexample`). Under the sharp strict inequality
   `0 < a < q`, existence and uniqueness of `y* > q / a` (and `b = a * y* > q`) are proved in
   `Papers.arxiv_1005_1357.prop_4_1_4_2_existsUnique_barrier` and
   `Papers.arxiv_1005_1357.prop_4_1_4_2_existsUnique_barrier_b`.

4. **Proposition 4.3 (`Revision_to_CMA.tex:967-980`, `arXiv:1005.1357v2`) —
   conjunction typo (repairable)**:
   The source states "Assume that `δ > 0, γ - r + δ ≥ 0` **and** `δ = 0, γ - r > σ² / 2`", which
   is vacuous (`Papers.arxiv_1005_1357.prop_4_3_conjunction_false`). Replacing the conjunction
   with the intended disjunction `(0 < δ ∧ 0 ≤ γ - r + δ) ∨ (δ = 0 ∧ σ² / 2 < γ - r)` yields the
   zero-termination limits `Papers.arxiv_1005_1357.prop_4_3_limit_barrier` and
   `Papers.arxiv_1005_1357.prop_4_3_limit_value`.

5. **Theorems 5.1 & 5.2 (`Revision_to_CMA.tex:1069-1188`, `arXiv:1005.1357v2`) — refuted literal claims and valid
   regimes**:
   As detailed in [Refuted Key Results](#refuted-key-results), literal Theorems 5.1 and 5.2 fail
   for `r < γ` at `x > L` (where waiting for `S̃_t` to fall to `L` beats immediate exercise, and
   `min x L - q` in (5.3) is non-differentiable at `L`, contradicting `C¹[(0, ∞) \ {a, b ∧ L}]`
   as proved in `Papers.arxiv_1005_1357.thm_5_1_part1_regularity_inconsistent`, and contradicts
   (5.6); see `Papers.arxiv_1005_1357.thm_5_1_part1_disproof` and
   `Papers.arxiv_1005_1357.thm_5_1_part2_disproof`) and for `L < b` when `k * a * (L / a)^λ₂ > L - q`
   (where never exercising and collecting the margin beats stopping at `L`; see
   `Papers.arxiv_1005_1357.thm_5_2_low_cap_disproof` and
   `Papers.arxiv_1005_1357.thm_5_2_high_cap_stopping_time_disproof`). Conversely, for `r ≤ γ` (so
   `λ₂ ≥ 0`), `cappedValueHigh` (eq. (5.6)) is proved optimal with optimal stopping
   time `bandExerciseTime x r γ δ σ b L W` when `L ≥ b`
   (`Papers.arxiv_1005_1357.cappedValueHigh_eq_stockLoanValue`), and `cappedValueLow`
   (eq. (5.7)) is proved optimal with optimal stopping time
   `bandExerciseTime x r γ δ σ L L W` when `L < b` under the sharp margin non-domination condition
   `k * a * (L / a)^λ₂ ≤ L - q`
   (`Papers.arxiv_1005_1357.cappedValueLow_eq_stockLoanValue_of_margin_cond`).

6. **Section 6 high-price service fee claim (`Revision_to_CMA.tex:1236-1240`, `arXiv:1005.1357v2`) — refuted literal claim**:
   In the case `S₀ ≥ b ∧ L`, the source prose claims that `min S₀ L - q = S₀ - q + c` forces
   `c = 0`. While true for `b ≤ S₀ ≤ L`, whenever `S₀ > L` the identity gives `c = L - S₀ < 0`
   (`c ≠ 0`), as formally proved in `Papers.arxiv_1005_1357.sec_6_high_price_fee_zero_disproof`.
   The valid fair-fee characterizations in both the uncapped and capped-margin regimes are proved
   in `Papers.arxiv_1005_1357.sec_6_fair_fee_no_cap_regimes` and
   `Papers.arxiv_1005_1357.sec_6_fair_fee_capped_value_determine`.

7. **Section 7 numerical plots (`Revision_to_CMA.tex:1274-1366`, `arXiv:1005.1357v2`)**:
   Examples 1–6 consist of numerical plots illustrating the dependence of `b(a)`, `f_a(x)`, and
   `q - c` on parameters around `r = 0.05, γ = 0.07, σ = 0.15, δ = 0.01, q = 100`. In
   `Papers/arxiv_1005_1357/FairValues.lean`, we formally verify the parameter validity and margin
   bound for these benchmarks (`sec_7_benchmark_params_valid`, `sec_7_example_5_6_margin_bound`)
   and prove the underlying analytical monotonicity properties (`stockLoanValue_anti_in_a`,
   `initialCash_monotoneOn_continuation`).

## Modules & Statement Map

### Paper Modules (`Papers/arxiv_1005_1357/`)

| Module | Source Sections / Equations | Key Declarations (`Papers.arxiv_1005_1357.*`) |
| --- | --- | --- |
| `Defs.lean` | §2–5 (eqs. (2.1)–(2.2), (4.11), (5.1), (5.6)–(5.7)) | `stockPrice`, `discountedStockPrice`, `lowerTerminationTime`, `upperExerciseTime`, `bandExerciseTime`, `stockLoanValue`, `cappedMarginStockLoanValue`, `explicitValue`, `cappedValueHigh`, `cappedValueLow`, `stockLoanOperator` |
| `BasicBounds.lean` | §3 Prop. 3.1, eqs. (3.16)–(3.18), (5.5) | `prop_3_1_stockLoanValue_bounds`, `stockLoanOperator_explicitContinuation`, `deriv_explicitContinuation_at_b_eq_one_iff`, `explicitValue_contDiffOn_C1_at_b` |
| `SmoothFitBarrier.lean` | Appendix Lemma 9.1, §4 Props. 4.1–4.2 | `lemma_6_1_smoothFitPolyScaled_convexOn`, `prop_4_1_eq_a_q_counterexample`, `prop_4_1_4_2_existsUnique_barrier`, `optimalBarrier`, `optimalBarrier_spec` |
| `ExplicitValueBounds.lean` | §3–4 analytic properties of `explicitValue` | `explicitValue_bounds`, `explicitValue_monotone`, `explicitValue_convexOn`, `explicitValue_stockLoanOperator_le`, `explicitValue_deriv_bddOn_Icc` |
| `VariationalSolution.lean` | §3 Thm. 3.1 (eq. (3.3)), Remark 3.4, §4 Cor. 4.1 | `thm_3_1_variational_counterexample`, `thm_3_1_verification_step1`, `thm_3_1_verification_repaired`, `cor_4_1_expectform`, `remark_3_4_dynamic_value_identity` |
| `ProbabilisticSolution.lean` | §4 Lemma 4.1, Prop. 4.3, Thm. 4.1, Remark 3.1 | `lemma_4_1_upperHit_laplace`, `lemma_4_1_critical`, `lemma_4_1_critical_counterexample`, `prop_4_3_conjunction_false`, `prop_4_3_limit_barrier`, `prop_4_3_limit_value`, `thm_4_1_mainresult`, `remark_3_1_stockLoanValue_properties` |
| `CappedBarrier.lean` | §5 (eq. (5.5)) & continuation analysis | `existsUnique_capped_barrier`, `cappedOptimalBarrier`, `cappedOptimalBarrier_spec`, `cappedContinuation_kink_le_of_margin_cond`, `sub_lt_cappedContinuation_of_smoothFit_nonpos` |
| `CappedPayoffExit.lean` | §5 (eq. (5.1)) domination & exit expectations | `integral_cappedMarginPayoff_le`, `bddAbove_cappedMarginStockLoanValue_set`, `integral_cappedMarginPayoff_upperExerciseTime`, `integral_cappedMarginPayoff_downwardExerciseTime`, `integral_cappedMarginPayoff_top` |
| `CapAndMargin.lean` | §5 Thms. 5.1–5.2 (eqs. (5.6)–(5.7)) | `cappedValueHigh_eq_stockLoanValue`, `cappedValueLow_eq_stockLoanValue_of_margin_cond`, `thm_5_1_part1_regularity_inconsistent`, `thm_5_1_part1_disproof`, `thm_5_1_part2_disproof`, `thm_5_2_low_cap_disproof`, `thm_5_2_high_cap_stopping_time_disproof` |
| `FairValues.lean` | §6 (eq. (6.1)), §7 (Examples 1–6), joint non-vacuity witnesses | `sec_6_fair_fee_no_cap_regimes`, `sec_6_fair_fee_capped_value_determine`, `sec_6_high_price_fee_zero_disproof`, `sec_7_benchmark_params_valid`, `sec_7_example_5_6_margin_bound`, `stockLoanValue_anti_in_a`, `initialCash_monotoneOn_continuation`, `nonvacuity_sections_2_to_4_witness`, `nonvacuity_section_5_standing_witness`, `nonvacuity_section_5_low_cap_sharp_witness` |

### Reusable Library Modules (`PaperLib/`)

* `PaperLib.Probability.StochasticCalculus.ItoFormula.DiscountedIto`: Discounted Itô formula
  and stopped expectation bounds for geometric Brownian motion.
* `PaperLib.Probability.OptimalStopping.DriftedBrownianExit`: Two-sided, one-sided, and
  critical-discriminant exit Laplace transforms for drifted Brownian motion.
* `PaperLib.Probability.OptimalStopping.ConcaveMollification`: Compactly supported polynomial
  mollifiers preserving Black–Scholes superharmonicity across finite concave kink sets.
* `PaperLib.Probability.OptimalStopping.DiscountedVerification`: General discounted
  optimal-stopping verification theorem for piecewise `C²` functions with concave kinks.
