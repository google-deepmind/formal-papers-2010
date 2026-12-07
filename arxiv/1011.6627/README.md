# Combining Independent, Arbitrarily Weighted P-Values

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All references below are to the compiled LaTeX source `Stat_corr_arXiv.tex` (`arXiv:1011.6627v1`, submitted 2010-11-30).

### 1. Section 4, Line 338: Parenthetical Evaluation of $H(x, 0)$

- **Source location**: Section 4, Eq. (20), line 338 (`Stat_corr_arXiv.tex`).
- **Note**: Eq. (17) (line 318) defines $H(x, n) \equiv e^{-x} \sum_{k=0}^n x^k / k!$, so $H(x, 0) = e^{-x}$. At line 338, the parenthetical remark states $H(x, 0) = 1\ \forall x$, which holds only at $x = 0$ and is false for every $x \ne 0$. Using the true identity $H(x, 0) = e^{-x}$ at $x = r_l t = (- \ln \tau_G) / w_l$ gives $H(r_l t, 0) = e^{-t / w_l} = \tau_G^{1/w_l}$, which is the exact factor appearing in the displayed Eq. (20) on line 340.
- **Counterexample and formalization**:
  - Counterexample: `Papers.arxiv_1011_6627.erlangSurvivalH_zero_ne_one_of_ne_zero` in [`NumericalExamples.lean`](Papers/arxiv_1011_6627/NumericalExamples.lean) proves `erlangSurvivalH x 0 ≠ 1` for every `x ≠ 0`.
  - Repaired evaluation: `Papers.arxiv_1011_6627.erlangSurvivalH_zero_mul_rpow_eq` in [`NumericalExamples.lean`](Papers/arxiv_1011_6627/NumericalExamples.lean) proves `erlangSurvivalH ((1 / w) * (-Real.log τ)) 0 = τ ^ (1 / w)` for all `0 < τ`, and `Papers.arxiv_1011_6627.groupedUnifiedCDF_good_eq` together with `Papers.arxiv_1011_6627.measureReal_groupedStat_good_eq` in [`Reductions.lean`](Papers/arxiv_1011_6627/Reductions.lean) establish the displayed Good reduction Eq. (20).

### 2. Section 4 & Section 5, Eqs. (13), (14), and (26): Total Multiplicity Guard for Fourier Integrals

- **Source location**: Section 4, Eqs. (13)–(14) (lines 254–258), and Section 5, Eq. (26) (lines 489–498) (`Stat_corr_arXiv.tex`).
- **Note**: In the Fourier-inversion integral representations of $f(\tau)$ and $\tilde f(\tau)$ in Eqs. (13), (14), and (26), the rational integrand $\prod_{k=1}^m (q + i r_k)^{-n_k}$ (and its shifted counterpart $\prod_{k=1}^m \prod_{j=1}^{n_k} (q + i(r_k + \eta_{k;j}))^{-1}$) decays as $O(|q|^{-M})$ where $M = \sum_{k=1}^m n_k$. This integrand is Lebesgue $L^1(\mathbb{R})$-integrable (and yields a globally continuous hypoexponential density on $\mathbb{R}$) whenever $M \ge 2$, whereas for the single-variable case $M = 1$ the integrand decays only as $1/|q|$ and the exponential density has a jump discontinuity at $t = 0$.
- **Formalization**:
  - Fourier-integral theorems: `Papers.arxiv_1011_6627.ofReal_groupedPDF_eq_fourier_integral` and `Papers.arxiv_1011_6627.ofReal_groupedTildePDF_eq_fourier_integral` in [`DensityFourier.lean`](Papers/arxiv_1011_6627/DensityFourier.lean), together with `Papers.arxiv_1011_6627.ofReal_clusteredFlatPDF_eq_fourier_integral` and `Papers.arxiv_1011_6627.ofReal_clusteredTildePDF_eq_fourier_integral` in [`ClusteredSeries.lean`](Papers/arxiv_1011_6627/ClusteredSeries.lean), include the explicit total-multiplicity guard `2 ≤ ∑ k, n k`.
  - Single-variable coverage: All downstream exact PDF/CDF identities and convergent perturbation series in [`PartialFractions.lean`](Papers/arxiv_1011_6627/PartialFractions.lean), [`ClusteredSeries.lean`](Papers/arxiv_1011_6627/ClusteredSeries.lean), [`ControlledExpansion.lean`](Papers/arxiv_1011_6627/ControlledExpansion.lean), and [`ExpansionFourthOrder.lean`](Papers/arxiv_1011_6627/ExpansionFourthOrder.lean) handle the $M = 1$ case directly without requiring $M \ge 2$.

### 3. Section 5, Eqs. (27), (29)–(32) & Section 6, Line 705: Convergence Radius for the Perturbation Expansion

- **Source location**: Section 5, Eqs. (27), (29), (30), (31), and (32) (lines 509–580), and Section 6, line 705 (`Stat_corr_arXiv.tex`).
- **Note**: Expanding $(1 + i\eta_{k;j} / (q + i r_k))^{-1} = \exp(-\ln(1 + i\eta_{k;j} / (q + i r_k)))$ in Eq. (27) requires the strict convergence condition $|\eta_{k;j}| < |q + i r_k|$, which holds uniformly along the real Fourier axis $q \in \mathbb{R}$ if and only if $|\eta_{k;j}| < r_k$ for every cluster $k$ and member $j$. This condition is strictly stronger than positivity of the shifted inverse weights $r_k + \eta_{k;j} > 0$: for example, the three positive inverse weights $\{0.1, 0.1, 4.3\}$ have average center $r = 1.5$ and centered deviations $\{-1.4, -1.4, +2.8\}$ summing to $0$, yet $|\eta_3| = 2.8 > 1.5 = r$ lies outside the disk of convergence. This qualifies the informal remark at line 705 regarding arbitrarily large clustering radii $\eta$, while preserving the paper's intended nearly-degenerate regime.
- **Formalization**:
  - Fourier-pole identities: `Papers.arxiv_1011_6627.prod_inv_add_I_mul_eq_exp_tsum_clusterMomentY`, `Papers.arxiv_1011_6627.prod_prod_inv_add_I_mul_eq_exp_tsum_clusterMomentY`, and `Papers.arxiv_1011_6627.prod_prod_inv_add_I_mul_eq_exp_tsum_add_two` in [`PoleExpansion.lean`](Papers/arxiv_1011_6627/PoleExpansion.lean) include the explicit radius hypothesis `‖(η k j : ℂ)‖ < ‖q + I * r k‖` (and `|η j| < r` in the real-$q$ specialization).
  - Convergent series and truncation bounds: `Papers.arxiv_1011_6627.hasSum_clusteredTildePDF_groupedTildePDF` in [`ClusteredSeries.lean`](Papers/arxiv_1011_6627/ClusteredSeries.lean), `Papers.arxiv_1011_6627.hasSum_clusteredTildeCDF_groupedTildeCDF`, `Papers.arxiv_1011_6627.hasSum_measureReal_goodStat_clusteredFlatWeights_eq_groupedTildeCDF`, and `Papers.arxiv_1011_6627.tendsto_partialDegBall_groupedTildeCDF_atTop` in [`ControlledExpansion.lean`](Papers/arxiv_1011_6627/ControlledExpansion.lean), and `Papers.arxiv_1011_6627.hierarchicalCluster_hasSum_measureReal_goodStat` in [`ExpansionFourthOrder.lean`](Papers/arxiv_1011_6627/ExpansionFourthOrder.lean) include `|η k j| < r k`; the quantitative truncation and $O(\delta^{D+1})$ / $O(\delta^5)$ bounds (`norm_sub_partialDegBall_groupedTildeCDF_le`, `norm_sub_partialDegBall_measureReal_goodStat_le`, `sub_partialDegBall_isBigO`, `norm_sub_groupedTildeCDFFourthOrder_le`, `norm_sub_measureReal_goodStat_fourthOrder_le`, `sub_groupedTildeCDFFourthOrder_isBigO`, `hierarchicalCluster_norm_sub_fourthOrder_le`) include `|η k j| ≤ δ ≤ δ₀ < r k`.

### 4. Section 6, Example (b), Line 655: Sign of the Third-Order Expansion Term

- **Source location**: Section 6, Example (b), line 655 (`Stat_corr_arXiv.tex`).
- **Note**: For the five input P-values $\{0.008000257, 0.008579261, 0.0008911761, 0.006967988, 0.004973110\}$ and weights $\{0.54531152, 0.54532057, 0.54531221, 0.54531399, 0.54531776\}$, the single-cluster normalized inverse weights $r_j = 5 w_j^{-1} / \sum_{i=1}^5 w_i^{-1}$ have average $r_1 = 1$ and deviations $\eta_{1;j} = r_j - 1$. Because the largest weight $w_2 = 0.54532057$ yields the smallest inverse weight $r_2$, the dominant deviation $\eta_{1;2} < 0$ is negative, making $(-\eta_{1;2})^3 > 0$ and the third-order cluster moment $Y_{1;3} = \sum_{j=1}^5 (-\eta_{1;j})^3 / 3$ strictly positive ($\approx +1.06769 \times 10^{-21}$ after multiplying by $(\prod_{j=1}^5 r_j) \tilde F(\tau_{\mathrm{norm}}; 8) > 0$). Line 655 prints this third-order contribution with a minus sign (`-1.066323 \times 10^{-21}`).
- **Counterexample and formalization**:
  - Counterexample & sign proof: `Papers.arxiv_1011_6627.clusterMomentY_three_exampleBDeviations_pos` and `Papers.arxiv_1011_6627.exampleB_thirdOrderTerm_pos` in [`NumericalExamples.lean`](Papers/arxiv_1011_6627/NumericalExamples.lean) prove directly from the exact rational inputs that $Y_{1;3} > 0$ and that the third-order term in `groupedTildeCDFFourthOrder` (Eq. (32)) is strictly positive for every threshold $\tau \in (0, 1)$.
  - Amended bound: `Papers.arxiv_1011_6627.exampleB_fourthOrder_error_bound` in [`NumericalExamples.lean`](Papers/arxiv_1011_6627/NumericalExamples.lean) proves that the fourth-order expansion approximates the exact combined P-value within $10^{-19}$.

### 5. Section 6, Example (c), Lines 679–680: Intermediate Summands of Eq. (21)

- **Source location**: Section 6, Example (c), lines 677–682 (`Stat_corr_arXiv.tex`).
- **Note**: For five distinct inverse weights $r_1, \dots, r_5$ ($w_k = 1 / r_k$) with $m = 5$ and $n_k = 1$ for every $k \in \{1, \dots, 5\}$, the $k$-th outer summand of $\left(\prod_{l=1}^5 r_l\right) \tilde F(\tau_G; 1, 1, 1, 1, 1)$ in Eq. (21) simplifies algebraically to
  $$\left(\prod_{l=1}^5 r_l\right) \frac{1}{r_k} H(r_k t, 0) \prod_{j \ne k} \frac{1}{r_j - r_k} = \left(\prod_{j \ne k} \frac{r_j}{r_j - r_k}\right) \tau_G^{1/w_k} = \Lambda_k \tau_G^{1/w_k},$$
  which is term-by-term identical to the $k$-th summand of Good's formula Eq. (6) displayed on lines 673–674 (`2.187324 \times 10^{-6}`, `-5.946040 \times 10^{-7}`, `2.131226 \times 10^{-13}`, `-8.011644 \times 10^{-14}`, `7.639290 \times 10^{-15}`). Lines 679–680 display different intermediate summands (`1.725699 \times 10^{-6}`, `-3.049251 \times 10^{-7}`, `1.311524 \times 10^{-13}`, `-6.162803 \times 10^{-14}`) before arriving at the same total `1.59272 \times 10^{-6}`.
- **Counterexample and formalization**:
  - Exact term-by-term identity: `Papers.arxiv_1011_6627.groupedUnifiedCDF_summand_ones_eq_goodPrefactor_mul` and `Papers.arxiv_1011_6627.exampleC_good_eq_groupedUnifiedCDF_summand` in [`NumericalExamples.lean`](Papers/arxiv_1011_6627/NumericalExamples.lean) prove that for every $k$, the $k$-th summand of Eq. (21) with $n \equiv 1$ is identically equal to the $k$-th summand of Good's formula Eq. (6).

## Source & Attribution

- **Title**: *Combining independent, arbitrarily weighted P-values: a new solution to an old problem using a novel expansion with controllable accuracy*
- **Author(s)**: Gelio Alves, Yi-Kuo Yu
- **Copyright**: Dedicated to the public domain under Creative Commons Public Domain Dedication and Certification.
- **Source**: https://arxiv.org/abs/1011.6627v1 (`arXiv:1011.6627v1`, submitted 2010-11-30); arXiv math.ST (2010)
- **Source Paper License**: Creative Commons Public Domain Dedication and Certification (https://creativecommons.org/licenses/publicdomain/)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (see https://creativecommons.org/licenses/publicdomain/).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete, `sorry`-free Lean 4 formalization of `arXiv:1011.6627v1` (`Stat_corr_arXiv.tex`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on canonical `Mathlib` and `TauCeti` probability, measure-theoretic, and analytic carriers.

The formalization covers all mathematical definitions, exact closed-form CDF and density formulas, Fourier representations, limiting reductions, degenerate-weight continuity results, the inverse-weight normalization and hierarchical clustering protocol, the convergent multi-index perturbation series with quantitative arbitrary-order truncation error bounds, the explicit fourth-order expansion, and the worked examples of Sections 2–6 (Section 1 is historical introduction and Section 7 discusses open directions).

## Module Map

- [`Papers/arxiv_1011_6627.lean`](Papers/arxiv_1011_6627/): Top-level export module re-exporting all 15 leaf modules below.
- [`Basic.lean`](Papers/arxiv_1011_6627/Basic.lean): Pushforward of the uniform distribution on `(0, 1]` under `-c * log x` to the exponential distribution, the Erlang survival sum $H(x, n) = e^{-x}\sum_{k=0}^n x^k / k!$ (Eq. (17)), its derivative, tail gamma integrals, and the Gamma CDF bridge.
- [`FisherGood.lean`](Papers/arxiv_1011_6627/FisherGood.lean): Fisher's and Good's thresholds and statistics (Eqs. (1)–(4)), Good's prefactor $\Lambda_l$ (Eq. (7)), and closed-form combined P-value formulas (Eqs. (5)–(6)).
- [`GroupedStat.lean`](Papers/arxiv_1011_6627/GroupedStat.lean): Grouped product thresholds and statistics (Eqs. (8)–(9)), Heaviside unit-cube integral representation (Eq. (10)), and the hypoexponential CDF bridge.
- [`PartialFractions.lean`](Papers/arxiv_1011_6627/PartialFractions.lean): Combinatorial `piAntidiag` identities, partial-fraction coefficients `groupedAlpha`, normalized and unnormalized densities and unified CDFs (Eqs. (15), (16), and (21)), and exact combined P-value theorems.
- [`DensityFourier.lean`](Papers/arxiv_1011_6627/DensityFourier.lean): Differentiation and integration between `groupedTildePDF` and `groupedTildeCDF` (Eqs. (11)–(12)), global continuity of hypoexponential densities for $\ge 2$ variables, and Fourier-inversion integral formulas (Eqs. (13)–(14)).
- [`Reductions.lean`](Papers/arxiv_1011_6627/Reductions.lean): Specializations of the unified CDF and combined P-value formula to Fisher's method (Eqs. (18)–(19)) and Good's method (Eq. (20)), weight-scale invariance, the $0^+$ CDF limit $F(0^+) = 0$, and the explicit 4-cluster expansion (Eq. (33)).
- [`ClusterMoments.lean`](Papers/arxiv_1011_6627/ClusterMoments.lean): Inverse-weight normalization $\sum_{j=1}^M r_j = M$ (Eq. (25)), cluster centers and within-cluster deviations $\eta_{k;j}$, cluster deviation moments $Y_{k;g}$ (Eq. (28)), uniform magnitude bounds, and odd-order vanishing under reflection symmetry.
- [`Clustering.lean`](Papers/arxiv_1011_6627/Clustering.lean): Formalization of the hierarchical inverse-weight clustering protocol (`initialInvWeightClusters`, `hierarchicalClusterStep`, `hierarchicalCluster`), proving permutation preservation, positivity, inter-cluster separation $> \eta$, center injectivity, and zero-radius collapse.
- [`ClusteringExamples.lean`](Papers/arxiv_1011_6627/ClusteringExamples.lean): Rational-to-real naturality of hierarchical clustering, step-by-step verification of the $M = 8$ clustering example at $\eta = 0.005$ and $\eta = 0.05$, and cluster construction and odd-moment vanishing for the symmetric 5-weight example.
- [`DegenerateLimit.lean`](Papers/arxiv_1011_6627/DegenerateLimit.lean): Two-variable Good-to-Fisher $O(\varepsilon)$ asymptotic transition (Eqs. (22)–(24)) and general $L$-variable weak continuity of combined P-values as weights converge to equality.
- [`PoleExpansion.lean`](Papers/arxiv_1011_6627/PoleExpansion.lean): Single- and multi-cluster complex Fourier-pole generating identities (Eqs. (27), (29), and (30)), cluster symmetric expansion coefficients `clusterSymCoeff`, generating series, binomial bounds, and Newton–Girard recurrences through order 4.
- [`ClusteredSeries.lean`](Papers/arxiv_1011_6627/ClusteredSeries.lean): Unclustered Fourier-integral density representation (Eq. (26)) and unconditionally convergent multi-index density expansion for `clusteredTildePDF` (Eq. (31)).
- [`ControlledExpansion.lean`](Papers/arxiv_1011_6627/ControlledExpansion.lean): Term-by-term dominated integration yielding the convergent combined P-value series, quantitative arbitrary-order truncation error bounds, $O(\delta^{D+1})$ remainder asymptotics, precision convergence as $D \to \infty$, and exact recovery at $\eta = 0$.
- [`ExpansionFourthOrder.lean`](Papers/arxiv_1011_6627/ExpansionFourthOrder.lean): Explicit evaluation of multi-index terms through total degree $4$, defining `groupedTildePDFFourthOrder` (Eq. (31)) and `groupedTildeCDFFourthOrder` (Eq. (32)), fifth-order quantitative and $O(\delta^5)$ remainder bounds, zero-skewness simplification, and the end-to-end normalization, clustering, and fourth-order error bound theorem.
- [`NumericalExamples.lean`](Papers/arxiv_1011_6627/NumericalExamples.lean): Worked numerical examples from Section 6 (Examples (b) and (c), Eq. (34)) together with formal verification of the remarks documented in `## Formalization Notes`.
