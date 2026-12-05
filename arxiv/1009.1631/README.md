# Point Mass Insertion on the Real Line and Non-Exponential Perturbation of the Recursion Coefficients

Lean 4 formalization of:

* **Authors**: Manwah Lilian Wong
* **Title**: *Point mass insertion on the real line and non-exponential perturbation of the recursion coefficients*
* **arXiv**: `arXiv:1009.1631v1` (https://arxiv.org/abs/1009.1631)

## Formalization Notes

This document records minor algebraic sign, typographical, and third-order constant discrepancies identified while formalizing Manwah Lilian Wong, *"Point mass insertion on the real line and non-exponential perturbation of the recursion coefficients"*, `arXiv:1009.1631v1` (`article_1_.tex`), together with their adjusted formulations and counterexample theorems proved under standard Lean axioms in `namespace Papers.arxiv_1009_1631`. None of these discrepancies affect the validity of the main theorem (Theorem 1.1, TeX label `addx0`): the leading `n^{-3/2}` perturbation constants `C_{x₀} = -x₀² / 8` and `D_{x₀} = -x₀ / 2` remain strictly nonzero for every `x₀ ∈ ℝ \ [-2, 2]`.

---

### 1. Third-Order `O(m^{-3/2})` Constants in Lemma 4.1 (TeX label `lemma1`, `article_1_.tex:323, 492, 610`)

* **Source location**: `article_1_.tex`, lines 318–332 (TeX label `lemma1`, Equations (4.13)–(4.14)), lines 477–493 (even third-order limit `L_3`), and lines 603–612 (odd third-order limit `L_3'`).
* **Statement in `arXiv:1009.1631v1`**:
  In Lemma 4.1, for `\tau_m = \tau_\infty - 1 / \sqrt{m}` (`\tau_\infty \in (-1, 0)`), the perturbation `\Delta_n(1)` of the Verblunsky coefficients is stated to satisfy
  \[
    \Delta_n(1) = -\tau_\infty + \frac{1}{\sqrt{m}} + 0 + \left(1 + \frac{1}{2\tau_\infty}\right)\frac{1}{m^{3/2}} + o\!\left(\frac{1}{m^{3/2}}\right)
  \]
  for both `n = 2m` and `n = 2m + 1`.
* **Analysis and adjusted formulation**:
  1. For even indices `n = 2m`, setting `U_m = B_{2m} / \varphi_{2m}(1)^2 + 1 / \tau_m` (where `B_{2m} = (1 - \beta)\beta^{-1} + K_{2m}(1, 1)`), the exact recurrence gives `m^{3/2} U_m \to (1 - \tau_\infty) / (4 \tau_\infty^3)` (`tendsto_errU_bootstrap`). Since `\Delta_{2m}(1) + \tau_m = \Delta_{2m}(1)\,\tau_m\,U_m` (`deltaOne_even_add_tau_eq_mul_errU`) and `\Delta_{2m}(1) \to -\tau_\infty`, the sharp even third-order limit is
     \[
       L_{3,\mathrm{even}} = \lim_{m \to \infty} m^{3/2}\!\left(\Delta_{2m}(1) + \tau_\infty - \frac{1}{\sqrt{m}}\right) = (-\tau_\infty)\,\tau_\infty\,\frac{1 - \tau_\infty}{4\tau_\infty^3} = \frac{\tau_\infty - 1}{4\tau_\infty}.
     \]
     At `\tau_\infty = -1/2`, the paper's constant `1 + 1 / (2 \tau_\infty)` equals `0`, whereas the true limit is `3 / 4 \neq 0`.
  2. For odd indices `n = 2m + 1`, by the exact algebraic identity (`deltaOne_odd_add_tau_eq`)
     \[
       \Delta_{2m+1}(1) + \tau_m = \frac{\Delta_{2m}(1) + \tau_m}{1 + \Delta_{2m}(1)},
     \]
     dividing `L_{3,\mathrm{even}}` by `\lim_{m \to \infty} (1 + \Delta_{2m}(1)) = 1 - \tau_\infty` yields the sharp odd third-order limit
     \[
       L_{3,\mathrm{odd}} = \lim_{m \to \infty} m^{3/2}\!\left(\Delta_{2m+1}(1) + \tau_\infty - \frac{1}{\sqrt{m}}\right) = \frac{(\tau_\infty - 1)/(4\tau_\infty)}{1 - \tau_\infty} = -\frac{1}{4\tau_\infty}.
     \]
     At `\tau_\infty = -1/2`, this limit equals `1 / 2 \neq 0`.
* **Lean 4 counterexample & amended theorems**:
  * Counterexample: `Papers.arxiv_1009_1631.exists_counterexample_lemma1_third_order` (in `Papers/arxiv_1009_1631/AsymptoticLemma.lean`).
  * Repaired third-order limits: `Papers.arxiv_1009_1631.tendsto_rpow_mul_deltaOne_even_third_order` and `Papers.arxiv_1009_1631.tendsto_rpow_mul_deltaOne_odd_third_order` (in `Papers/arxiv_1009_1631/AsymptoticLemma.lean`).

---

### 2. Leading `n^{-3/2}` Constants in Section 4 (`article_1_.tex:633, 647, 652`)

* **Source location**: `article_1_.tex`, lines 631–653 (Equations (4.70), (4.73), and (4.74)).
* **Statement in `arXiv:1009.1631v1`**:
  Substituting Lemma 4.1 into Geronimus' formulas (2.3)–(2.4), Section 4 writes
  \[
    b_{n+1}(d\tilde{\gamma}_y) = -\frac{1}{2n^{3/2}} + o\!\left(\frac{1}{n^{3/2}}\right), \qquad
    a_{n+1}(d\tilde{\gamma}_y)^2 - a_{n+1}(d\gamma_y)^2 = \frac{1}{2(1+\tau_\infty)}\frac{1}{n^{3/2}} + o\!\left(\frac{1}{n^{3/2}}\right).
  \]
* **Analysis and adjusted formulation**:
  1. For `b_{n+1}(d\tilde{\gamma}_y) = (\tilde{\alpha}_{2n} - \tilde{\alpha}_{2n-2}) - \tilde{\alpha}_{2n-1}(\tilde{\alpha}_{2n} + \tilde{\alpha}_{2n-2})`: the first difference satisfies
     \[
       n^{3/2}(\tilde{\alpha}_{2n} - \tilde{\alpha}_{2n-2}) = n^{3/2}\!\left(\frac{1}{\sqrt{n}} - \frac{1}{\sqrt{n-1}}\right) + o(1) \to -\frac{1}{2},
     \]
     while the second term contributes `-n^{3/2}\tilde{\alpha}_{2n-1}(\tilde{\alpha}_{2n} + \tilde{\alpha}_{2n-2}) \to -(-1 / (4\tau_\infty))(-2\tau_\infty) = -1/2`. Combining both terms gives
     \[
       \lim_{n \to \infty} n^{3/2}\,b_{n+1}(d\tilde{\gamma}_y) = -\frac{1}{2} - \frac{1}{2} = -1 \neq -\frac{1}{2}.
     \]
  2. For `a_{n+1}(d\tilde{\gamma}_y)^2 - a_{n+1}(d\gamma_y)^2`: writing `e_n = \Delta_{2n}(1) + \tau_n` and `o_n = \Delta_{2n+1}(1) + \tau_n`, expanding `(1 - o_{n-1})(1 - \Delta_{2n}(1)^2)(1 + o_n) - (1 - \tau_{n-1})(1 + \tau_n)` yields
     \[
       n^{3/2}\!\left(a_{n+1}(d\tilde{\gamma}_y)^2 - a_{n+1}(d\gamma_y)^2\right) \to \left(-\frac{1}{2}\right)(1 + \tau_\infty) + \frac{\tau_\infty - 1}{4\tau_\infty}(2\tau_\infty) + 0 = -1 \neq \frac{1}{2(1 + \tau_\infty)}.
     \]
  3. Rescaling by `2 / y` (where `y = 4 / |x_0|`), we obtain
     \[
       n^{3/2}\!\left(a_{n+1}(d\tilde{\gamma})^2 - a_{n+1}(d\gamma_0)^2\right) \to -\frac{4}{y^2} = -\frac{x_0^2}{4}, \qquad
       C_{x_0} = -\frac{2}{y^2} = -\frac{x_0^2}{8} \neq 0, \qquad
       D_{x_0} = -\frac{x_0}{2} \neq 0
     \]
     for all `|x_0| > 2` (with `D_{x_0} = -2 / y = -x_0 / 2` for `x_0 > 2`, and `D_{x_0} = +2 / y = -x_0 / 2` for `x_0 < -2` by reflection symmetry), establishing Equations (3.4)–(3.5) and Theorem 1.1 (TeX label `addx0`).
* **Lean 4 counterexample & amended theorems**:
  * Counterexample: `Papers.arxiv_1009_1631.exists_counterexample_section4_constants` (in `Papers/arxiv_1009_1631/MainResults.lean`).
  * Repaired limits: `Papers.arxiv_1009_1631.tendsto_rpow_three_halves_mul_geronimusRecB_perturbed`, `Papers.arxiv_1009_1631.tendsto_rpow_three_halves_mul_geronimusRecASq_perturbed_sub`, `Papers.arxiv_1009_1631.tendsto_scaled_recursion_perturbation` (in `Papers/arxiv_1009_1631/MainResults.lean`), and `Papers.arxiv_1009_1631.theorem_1_1_existential_non_exponential_perturbation` (in `Papers/arxiv_1009_1631/MeasureExistence.lean`).

---

### 3. Sign of the Second Term in `a_{n+1}(d\gamma_y)^2 - a_n(d\gamma_y)^2` (`article_1_.tex:303`)

* **Source location**: `article_1_.tex`, lines 302–304 (Equation (4.9)).
* **Statement in `arXiv:1009.1631v1`**:
  From `a_{n+1}(d\gamma_y)^2 = (1 - \tau_{n-1})(1 + \tau_n)`, the difference is written as
  \[
    a_{n+1}(d\gamma_y)^2 - a_n(d\gamma_y)^2 = (1 - \tau_{n-1})(\tau_n - \tau_{n-1}) + (1 + \tau_{n-1})(\tau_{n-1} - \tau_{n-2}).
  \]
* **Analysis and adjusted formulation**:
  Expanding `(1 - \tau_{n-1})(1 + \tau_n) - (1 - \tau_{n-2})(1 + \tau_{n-1})` gives
  \[
    a_{n+1}(d\gamma_y)^2 - a_n(d\gamma_y)^2 = (1 - \tau_{n-1})(\tau_n - \tau_{n-1}) - (1 + \tau_{n-1})(\tau_{n-1} - \tau_{n-2}).
  \]
  Because `\tau_k = \tau_\infty - 1 / \sqrt{k}` is strictly increasing (`\tau_k - \tau_{k-1} \sim \frac{1}{2} k^{-3/2} > 0`) and `(1 - \tau_{n-1}) - (1 + \tau_{n-1}) = -2\tau_{n-1} \to -2\tau_\infty > 0` (since `\tau_\infty \in (-1, 0)`), the difference satisfies
  \[
    \lim_{n \to \infty} n^{3/2}\!\left(a_{n+1}(d\gamma_y)^2 - a_n(d\gamma_y)^2\right) = -\tau_\infty > 0,
  \]
  so `a_n(d\gamma_y)` is still strictly increasing for all sufficiently large `n`, as required for Equation (3.1).
* **Lean 4 counterexample & amended theorems**:
  * Counterexample: `Papers.arxiv_1009_1631.exists_counterexample_recASq_sub_sign` (in `Papers/arxiv_1009_1631/SupportAndSymmetry.lean`).
  * Exact identity: `Papers.arxiv_1009_1631.geronimusRecASq_sub_of_twoPeriodic` (in `Papers/arxiv_1009_1631/SzegoMapping.lean`).
  * Eventual strict monotonicity and properties (3.1)–(3.2): `Papers.arxiv_1009_1631.unperturbed_recursion_properties` (in `Papers/arxiv_1009_1631/MainResults.lean`).

---

### 4. Exponent Placement in Theorem 2.1 (`article_1_.tex:143`, TeX label `an`)

* **Source location**: `article_1_.tex`, line 143 (Equation (2.5), TeX label `an`, in Theorem 2.1, TeX label `directgeronimus`).
* **Statement in `arXiv:1009.1631v1`**:
  Equation (2.5) is printed as
  \[
    a_{n+1}^2 = (1 - \alpha_{2n-1})(1 - \alpha_{2n})^2 (1 + \alpha_{2n+1}).
  \]
* **Analysis and adjusted formulation**:
  The middle factor is `(1 - \alpha_{2n}^2)` rather than `(1 - \alpha_{2n})^2`, matching the paper's own later restatements at `article_1_.tex:293` (Equation (4.8), TeX label `eqn100`) and `article_1_.tex:639`.
* **Lean 4 formalization**:
  * `Papers.arxiv_1009_1631.geronimusRecASq` and `Papers.arxiv_1009_1631.oprlRecA_sq_szegoMap_eq_geronimusRecASq` (in `Papers/arxiv_1009_1631/SzegoMapping.lean`).

---

### 5. Monic vs. Normalized Polynomial in Theorem 2.2 (`article_1_.tex:160`, TeX label `geronimus`)

* **Source location**: `article_1_.tex`, line 160 (Equation (2.8), TeX label `geronimus`, in Theorem 2.2).
* **Statement in `arXiv:1009.1631v1`**:
  Equation (2.8) is printed as
  \[
    \Phi_n(z, d\nu) = \Phi_n(z) - \frac{\varphi_n(\zeta)\,K_{n-1}(z, \zeta)}{(1 - \beta)\beta^{-1} + K_{n-1}(\zeta, \zeta)}.
  \]
* **Analysis and adjusted formulation**:
  For `\Phi_n(z, d\nu)` to be orthogonal to `1, z, \dots, z^{n-1}` in `L^2(d\nu)` whenever `\|\Phi_n\|_{d\mu} \ne 1` (and for `K_{n-1}` to be well-defined, requiring `n \ge 1`), the numerator factor evaluated at `\zeta` must be the monic orthogonal polynomial `\Phi_n(\zeta)` rather than the normalized polynomial `\varphi_n(\zeta)`.
* **Lean 4 formalization**:
  * `Papers.arxiv_1009_1631.opucPhi_circlePointMassMeasure_eq` and `Papers.arxiv_1009_1631.eval_opucPhi_circlePointMassMeasure` (in `Papers/arxiv_1009_1631/PointMassFormula.lean`).

## Source & Attribution

* **Original Title**: *Point mass insertion on the real line and non-exponential perturbation of the recursion coefficients*
* **Original Author / Creator**: Manwah Lilian Wong (Attribution party: Manwah Lilian Wong)
* **Copyright Notice**: Copyright © 2010 Manwah Lilian Wong
* **Source Identifier & URL**: `arXiv:1009.1631v1`, https://arxiv.org/abs/1009.1631
* **Source License**: Creative Commons Attribution 3.0 Unported (`CC BY 3.0`)
  * Deed URL: https://creativecommons.org/licenses/by/3.0/
  * Legal Code URL: https://creativecommons.org/licenses/by/3.0/legalcode
* **Disclaimer of Warranties**: The original work is provided on an "AS IS" basis, without warranties or conditions of any kind, as set forth in Section 5 of the Creative Commons Attribution 3.0 Unported Legal Code (https://creativecommons.org/licenses/by/3.0/legalcode).
* **Adaptation & Modification Notice**: This directory and `Papers/arxiv-1009.1631.lean` constitute an adapted work (an AI-generated Lean 4 formalization and accompanying documentation derived from the `arXiv:1009.1631v1` LaTeX preprint). Mathematical definitions, lemmas, theorems, and proofs were translated into Lean 4 and minor algebraic sign and third-order asymptotic constant expressions in Section 4 were repaired as documented in `## Formalization Notes`.
* **Non-Endorsement Notice**: Nothing in this adaptation constitutes or implies permission to assert or imply that the original author(s) or licensor(s) are connected with, sponsor, or endorse this formalization.

## Overview and Scope

Every mathematical definition, construction, intermediate lemma, proposition, theorem, and proof argument in the compiled source `article_1_.tex` (`arXiv:1009.1631v1`) is formalized in Lean 4 inside `namespace Papers.arxiv_1009_1631` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

The paper investigates how the Jacobi three-term recursion coefficients `a_n(dγ)` and `b_n(dγ)` of orthogonal polynomials on the real line (OPRL) change when a Dirac point mass `δ_{x₀}` is inserted outside `[-2, 2]` into a purely absolutely continuous probability measure `dγ₀` supported on `[-2, 2]`:

\[
  d\tilde{\gamma} = (1 - \beta)\,d\gamma_0 + \beta\,\delta_{x_0}, \qquad x_0 \in \mathbb{R} \setminus [-2, 2], \quad \beta \in (0, 1).
\]

Whereas inserting a point mass outside `[-2, 2]` into the free Chebyshev measure produces an exponentially decaying perturbation of the recursion coefficients, Wong constructs via Bernstein–Szegő / Verblunsky measure realization, the Szegő mapping, Geronimus' relations, and a two-periodic Verblunsky coefficient model `0, τ_0, 0, τ_1, ...` with `τ_k = τ_∞ - 1 / √k` (`τ_∞ = -√(1 - (y / 2)²)`, `y = 4 / |x₀|`) a purely absolutely continuous probability measure `dγ₀` supported on `[-2, 2]` with no point masses (`γ₀ ≪ volume`, `γ₀ ([-2, 2]ᶜ) = 0`, `a_n(dγ₀) ↗ 1`, `b_n(dγ₀) = 0`, and `∑_n |a_n(dγ₀) - 1|² = ∞`) for which the recursion coefficient perturbations decay at the algebraic rate `O(n^{-3/2})`:

\[
  a_{n+1}(d\tilde{\gamma}) - a_{n+1}(d\gamma_0) = \frac{C_{x_0}}{n^{3/2}} + o\!\left(\frac{1}{n^{3/2}}\right), \qquad
  b_{n+1}(d\tilde{\gamma}) - b_{n+1}(d\gamma_0) = \frac{D_{x_0}}{n^{3/2}} + o\!\left(\frac{1}{n^{3/2}}\right),
\]

with explicit nonzero constants `C_{x₀} = -x₀² / 8 ≠ 0` and `D_{x₀} = -x₀ / 2 ≠ 0` (covering both `x₀ > 2` and `x₀ < -2`), and therefore cannot decay exponentially.

As documented in `## Formalization Notes`, in the third-order `O(m^{-3/2})` expansion of Lemma 4.1 (TeX label `lemma1`, `article_1_.tex:323, 492, 610`), the coefficient of `1 / m^{3/2}` in `Δ_{2m}(1) = -τ_∞ + 1 / √m + ...` is `(τ_∞ - 1) / (4 τ_∞)` and in `Δ_{2m+1}(1)` is `-1 / (4 τ_∞)` (rather than `1 + 1 / (2 τ_∞)`). Consequently, the leading `n^{-3/2}` coefficients in Section 4 (`article_1_.tex:633, 647, 652`) for `b_{n+1}(dγ̃_y)` and `a_{n+1}(dγ̃_y)² - a_{n+1}(dγ_y)²` are both `-1`, yielding the sharp nonzero constants `C_{x₀} = -2 / y² = -x₀² / 8 ≠ 0` and `D_{x₀} = -x₀ / 2 ≠ 0` in Equations (3.4)–(3.5) and preserving Theorem 1.1 (TeX label `addx0`).

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_1009_1631/Defs.lean` | Simon/Wong Verblunsky convention (`simonVerblunsky`, `simonVerblunskyShift`), normalized OPUC polynomials (`opucNormPoly`, `opucNormPolyStar`), normalized Szegő recursion (Equation (1.4)), product evaluation formula at `z = 1` for real and two-periodic Verblunsky coefficients (Equations (4.10)–(4.11)), OPRL inner product (`realPolyInner`), monic OPRL specification (`IsMonicOPRL`), orthonormal OPRL (`oprlNormPoly`), Jacobi recursion coefficients (`oprlRecA`, `oprlRecB`), point-mass insertion on `Circle` and `ℝ` (`circlePointMassMeasure`, `realPointMassMeasure`), and linear measure scaling (`realScaleMeasure`, `rescaledMonicPoly`, Equations (4.1)–(4.3)). |
| `Papers/arxiv_1009_1631/SzegoMapping.lean` | Szegő projection `szegoProj`, forward Szegő map `szegoMap`, inverse Szegő arcs and pushforward measure `invSzegoMap` (Equations (2.1)–(2.2)), scaled density transformation (Equations (4.4)–(4.5)), Chebyshev polynomials `chebyshevC` on `[-2, 2]` with `C_n(z + z⁻¹) = z^n + z^{-n}`, Szegő OPRL lift `szegoOPRL` (`IsSzegoOPRL`), Geronimus' theorem expressing `a_{n+1}(Sz(dμ))²` and `b_{n+1}(Sz(dμ))` in terms of `α_k(dμ)` (Theorem 2.1, Equations (2.3)–(2.4)), and specialization to two-periodic Verblunsky sequences (`α_{2k} = 0`, `α_{2k+1} = τ_k`, Equations (2.5) and (4.7)–(4.9)). |
| `Papers/arxiv_1009_1631/PointMassFormula.lean` | Christoffel–Darboux kernel `opucCDKernel`, diagonal `opucCDKernelDiag`, polynomial representation `opucCDKernelPoly`, reproducing property, and Christoffel–Darboux identity (Equation (2.8)), Geronimus' formula for monic OPUC after inserting a point mass at `z₀ ∈ ∂𝔻` (Theorem 2.2, Equation (2.9)), Wong's formula for the Verblunsky coefficient perturbation `Δ_n(z₀)` (`pointMassDelta`, `simonVerblunsky_circlePointMassMeasure`, Equations (2.11)–(2.12)), and Simon's representation (`simonVerblunsky_circlePointMassMeasure_simonFormula`, Equation (2.10)). |
| `Papers/arxiv_1009_1631/AsymptoticLemma.lean` | Stolz–Cesàro theorem (Theorem 4.1, `tendsto_stolz_cesaro_div`), real two-periodic specializations `vpOne`, `knOne`, `lemma1A`, `lemma1B`, and `deltaOne`, first-, second-, and third-order asymptotic expansions of `Δ_{2m}(1)` and `Δ_{2m+1}(1)` up to `O(m^{-3/2})` (Lemma 4.1, Equations (4.13)–(4.55)), and counterexample `exists_counterexample_lemma1_third_order` for the third-order constant. |
| `Papers/arxiv_1009_1631/MainResults.lean` | Normalized three-term recurrence (Equation (1.5), `oprlNormPoly_three_term_recursion`), measure-level bridge (`opucCDKernelDiag_one_eq_knOne`, `pointMassDelta_one_eq_coe_deltaOne`, `simonVerblunsky_circlePointMassMeasure_one_twoPeriodic`), measure diagram identities (`szegoMap_circlePointMassMeasure_one`, `szegoMap_circlePointMassMeasure_neg_one`, `map_neg_circlePointMassMeasure_one`, `realScaleMeasure_realPointMassMeasure_two`, `realScaleMeasure_realPointMassMeasure_neg_two`), choice of `τ_∞` and `τ_k` (`tauInfty`, `modelTau`), unperturbed properties (Equations (3.1)–(3.2), `unperturbed_recursion_properties`), perturbed recursion asymptotics (`tendsto_rpow_three_halves_mul_geronimusRecB_perturbed`, `tendsto_rpow_three_halves_mul_geronimusRecASq_perturbed_sub`, `tendsto_scaled_recursion_perturbation`, Equations (3.4)–(3.5) and (4.70), (4.73), (4.74)), counterexample `exists_counterexample_section4_constants`, Theorem 1.1 (`main_theorem_non_exponential_perturbation`, `main_theorem_measure_non_exponential_perturbation`), and measure-level non-vacuity witness `exists_measure_carrier_nonvacuity_witness`. |
| `Papers/arxiv_1009_1631/BernsteinSzego.lean` | Real-coefficient algebraic Szegő recursion (`algPhi`, `algPhiStar`, `algNormSq`), Bernstein–Szegő measures (`bernsteinSzegoDensity`, `bernsteinSzegoMeasure`) with orthogonality, normalization, and moment stabilization, and Verblunsky's existence theorem (`exists_measure_of_real_verblunsky`) retaining a weak-limit cluster filter preserving conjugate and antipodal invariance. |
| `Papers/arxiv_1009_1631/SupportAndSymmetry.lean` | Three-term recurrence for any `IsMonicOPRL` (`isMonicOPRL_three_term_recursion`, `oprlNormPoly_three_term_recursion_of_isMonicOPRL`), support on `[-2, 2]` and endpoint non-atomicity at `±2` (`measure_compl_Icc_two_eq_zero_of_recA_le_one`, `measure_singleton_two_eq_zero_of_recA_le_one`, `measure_singleton_neg_two_eq_zero_of_recA_le_one`), reflection symmetry for Case 2 `x₀ < -2` (`reflectedMonicPoly`, `isMonicOPRL_map_neg`, `oprlRecA_map_neg`, `oprlRecB_map_neg`), global cutoff choice ensuring `a_n(dγ₀) ≤ 1` (`exists_cutoff_modelTau_recA_le_one`), and counterexample `exists_counterexample_recASq_sub_sign` to the sign slip at `article_1_.tex:303`. |
| `Papers/arxiv_1009_1631/MeasureExistence.lean` | Monic OPRL verification for Szegő-mapped and rescaled measures (`isMonicOPRL_szegoOPRL`, `isMonicOPRL_realScaleMeasure`), uniform Bernstein–Szegő density bounds via an elliptic two-step Lyapunov form (`exists_uniform_bound_bernsteinSzegoDensity_twoPeriodic`), pure absolute continuity (`szegoMap_absolutelyContinuous_volume`, `realScaleMeasure_absolutelyContinuous_volume`), and the full existential measure-level Theorem 1.1 (`theorem_1_1_existential_non_exponential_perturbation`) for all `x₀ ∈ ℝ \ [-2, 2]` and `0 < β < 1`. |
| `Papers/arxiv_1009_1631.lean` | Top-level umbrella exporting all eight modules of `Papers.arxiv_1009_1631`. |

## Declaration Map (7-Column Fidelity Table)

| Source label (file:line) | Lean declaration(s) | Hypotheses: source vs Lean | Conclusion: source vs Lean | Definitions used | Fidelity rules checked | Verdict |
|:--- |:--- |:--- |:--- |:--- |:--- |:--- |
| Section 1.2, Szegő recursion (`article_1_.tex:84-93`, Eq. (1.4), TeX label `normrec1`) | `Papers.arxiv_1009_1631.simonVerblunsky`, `Papers.arxiv_1009_1631.opucPhi_succ_eq_sub_star_simonVerblunsky`, `Papers.arxiv_1009_1631.opucPhiStar_succ_eq_sub_simonVerblunsky`, `Papers.arxiv_1009_1631.opucNormPoly`, `Papers.arxiv_1009_1631.opucNormPolyStar`, `Papers.arxiv_1009_1631.opucNormPoly_succ_eq`, `Papers.arxiv_1009_1631.opucNormPolyStar_succ_eq` | Finite Borel measure `μ : Measure Circle` (`[IsFiniteMeasure μ]`) with infinite support `hsupp : μ.support.Infinite` and index `n : ℕ`; all typeclasses inferable on `#check @decl` and bare `#check (decl)`. | Monic Szegő recursion `Φ_{n+1}(z) = z Φ_n(z) - conj(α_n) Φ_n^*(z)` and normalized Szegő recursion `φ_{n+1}(z) = ρ_n^{-1} (z φ_n(z) - conj(α_n) φ_n^*(z))` and `φ_{n+1}^*(z) = ρ_n^{-1} (φ_n^*(z) - α_n z φ_n(z))`. | Canonical `Polynomial.opucPhi`, `Polynomial.opucPhiStar`, `Polynomial.verblunskyAlpha`, `Polynomial.opucRho`, and `Polynomial.opucNormSq` from `PaperLib.Analysis.OrthogonalPolynomials.UnitCircle`. | Verified non-degenerate probability measure witness on `Circle`, positive `opucNorm` guard via `opucNorm_pos hsupp n`, and exact Simon/Wong conjugate index shift `α_n = -conj(Φ_{n+1}(0))`. | `FAITHFUL` |
| Section 1.3, Three-term recurrence on `ℝ` (`article_1_.tex:95-100`, Eq. (1.5)) | `Papers.arxiv_1009_1631.realPolyInner`, `Papers.arxiv_1009_1631.IsMonicOPRL`, `Papers.arxiv_1009_1631.oprlRecA`, `Papers.arxiv_1009_1631.oprlRecB`, `Papers.arxiv_1009_1631.oprlNormPoly`, `Papers.arxiv_1009_1631.oprlNormPoly_three_term_recursion`, `Papers.arxiv_1009_1631.isMonicOPRL_three_term_recursion`, `Papers.arxiv_1009_1631.oprlNormPoly_three_term_recursion_of_isMonicOPRL` | Real Borel measure `γ : Measure ℝ`, monic orthogonal polynomial sequence `P : ℕ → ℝ[X]` satisfying `hP : IsMonicOPRL γ P`, and index `n : ℕ`. | Monic and normalized three-term recurrence `X * p_n = C(a_{n+1}) * p_{n+1} + C(b_{n+1}) * p_n + C(a_n) * p_{n-1}` for `p_n = oprlNormPoly γ P n` derived directly from `IsMonicOPRL γ P`. | Canonical `MeasureTheory.Measure ℝ` and `Polynomial ℝ` (`ℝ[X]`) carriers from `Mathlib`. | Verified strict positivity `0 < oprlNormSq γ P n` (`hP.normSq_pos`), guard at `n = 0`, and measure-level witness via `isMonicOPRL_szegoOPRL`. | `FAITHFUL` |
| Theorem 1.1 (`article_1_.tex:102-107`, TeX label `addx0`, and Section 3 Eqs. (3.1)–(3.5)) | `Papers.arxiv_1009_1631.theorem_1_1_existential_non_exponential_perturbation`, `Papers.arxiv_1009_1631.main_theorem_non_exponential_perturbation`, `Papers.arxiv_1009_1631.main_theorem_measure_non_exponential_perturbation`, `Papers.arxiv_1009_1631.not_exponential_decay_of_tendsto_rpow_three_halves` | Point mass location `x₀ ∈ ℝ \ [-2, 2]` (`hx₀ : 2 < \lvert x₀\rvert`, covering both Case 1 `x₀ > 2` and Case 2 `x₀ < -2`) and weight `β ∈ (0, 1)` (`hβ : 0 < β ∧ β < 1`). | Existence of a purely absolutely continuous probability measure `γ₀ : Measure ℝ` (`γ₀ ≪ volume`, `γ₀ ([-2, 2]ᶜ) = 0`, `∀ x, γ₀ {x} = 0`) and monic OPRL families `P₀`, `PPert` for `γ₀` and `dγ̃ = (1 - β) dγ₀ + β δ_{x₀}` with `a_n(dγ₀) ↗ 1`, `b_n(dγ₀) = 0`, `∑_n \lvert a_n(dγ₀) - 1\rvert^2 = ∞`, `n^{3/2}(a_{n+1}(dγ̃) - a_{n+1}(dγ₀)) → -x₀² / 8 ≠ 0`, `n^{3/2}(b_{n+1}(dγ̃) - b_{n+1}(dγ₀)) → -x₀ / 2 ≠ 0`, and non-exponential decay for every `r ∈ (0, 1)`. | Canonical `MeasureTheory.Measure ℝ`, `MeasureTheory.Measure.AbsolutelyContinuous`, `Polynomial ℝ`, `Filter.Tendsto`, and `Summable` carriers. | End-to-end unconditional existence proved via Bernstein–Szegő / Verblunsky realization, Lyapunov uniform density bounds, and reflection symmetry without extra measure assumptions. | `FAITHFUL` |
| Section 2.1, Szegő mapping (`article_1_.tex:125-134`, Eqs. (2.1)–(2.2)) | `Papers.arxiv_1009_1631.szegoProj`, `Papers.arxiv_1009_1631.szegoMap`, `Papers.arxiv_1009_1631.integral_szegoMap`, `Papers.arxiv_1009_1631.invSzegoMap`, `Papers.arxiv_1009_1631.isConjInvariant_invSzegoMap`, `Papers.arxiv_1009_1631.integral_invSzegoMap`, `Papers.arxiv_1009_1631.chebyshevC`, `Papers.arxiv_1009_1631.coe_eval_chebyshevC_szegoProj` | Measures `μ : Measure Circle` and `γ : Measure ℝ` with integrable test functions `f : ℝ → ℝ` and `g : Circle → ℝ`. | Forward Szegő projection `2 cos θ = z + z⁻¹` pushing `μ` to `[-2, 2]`, conjugate-invariant inverse Szegő map `Sz⁻¹(γ)` on `Circle`, integral identities (2.1)–(2.2), and Chebyshev polynomial identity `C_n(2 cos θ) = z^n + z^{-n}`. | Canonical `Circle`, `MeasureTheory.Measure.map`, and `Real.arccos` carriers from `Mathlib`. | Verified measurability and continuity of `szegoProj`, `invSzegoArcUpper`, and `invSzegoArcLower`, and conjugate symmetry `IsConjInvariant (invSzegoMap γ)`. | `FAITHFUL` |
| Theorem 2.1 (`article_1_.tex:137-155`, TeX label `directgeronimus`, Eqs. (2.3)–(2.5), TeX labels `an`, `bn`) | `Papers.arxiv_1009_1631.szegoOPRL`, `Papers.arxiv_1009_1631.IsSzegoOPRL`, `Papers.arxiv_1009_1631.isSzegoOPRL_szegoOPRL`, `Papers.arxiv_1009_1631.isMonicOPRL_szegoOPRL`, `Papers.arxiv_1009_1631.geronimusRecASq`, `Papers.arxiv_1009_1631.geronimusRecB`, `Papers.arxiv_1009_1631.oprlRecA_sq_szegoMap_eq_geronimusRecASq`, `Papers.arxiv_1009_1631.oprlRecB_szegoMap_eq_geronimusRecB`, `Papers.arxiv_1009_1631.geronimusRecB_eq_zero_of_even_zero`, `Papers.arxiv_1009_1631.even_eq_zero_of_geronimusRecB_eq_zero` | Probability measure `μ : Measure Circle` (`[IsProbabilityMeasure μ]`) with `hsupp : μ.support.Infinite`, conjugate invariance `hconj : IsConjInvariant μ`, real Verblunsky coefficients `hα : ∀ k, simonVerblunsky μ k = (α k : ℂ)`, and Szegő OPRL family `hP : IsSzegoOPRL μ P`. | Geronimus formulas `a_{n+1}(Sz(dμ))² = (1 - α_{2n-1})(1 - α_{2n}²)(1 + α_{2n+1})` (with `(1 + α_0)(1 + α_1)` at `n = 0`), `b_{n+1}(Sz(dμ)) = α_{2n}(1 - α_{2n-1}) - α_{2n-2}(1 + α_{2n-1})`, `IsMonicOPRL (szegoMap μ) (szegoOPRL μ)`, and equivalence `b_{n+1} = 0 ∀ n ↔ α_{2k} = 0 ∀ k` when `\lvert α_k\rvert < 1`. | Canonical `MeasureTheory.Measure Circle`, `MeasureTheory.Measure ℝ`, `Polynomial.opucPhi`, and `Polynomial.opucPhiStar`. | Proved directly from the Szegő polynomial lift `(2 cos θ ∘ Φ) = P_n(x)` under standard Lean axioms, and instantiated on Haar measure and Verblunsky-realized measures. Repairs `(1 - α_{2n})^2` typo to `(1 - α_{2n}^2)` (see `## Formalization Notes` §4). | `SOURCE_ERRATA_REPAIRED (with note in ## Formalization Notes)` |
| Theorem 2.2 (`article_1_.tex:166-171`, TeX label `geronimus`) & Section 2.2 Verblunsky perturbation formulas (`article_1_.tex:161-185`, Eqs. (2.7)–(2.12), TeX labels `dnudef`, `simonformula`, `addpoint`, `deltandef`) | `Papers.arxiv_1009_1631.opucCDKernel`, `Papers.arxiv_1009_1631.opucCDKernelDiag`, `Papers.arxiv_1009_1631.one_sub_mul_opucCDKernel`, `Papers.arxiv_1009_1631.opucPhi_circlePointMassMeasure_eq`, `Papers.arxiv_1009_1631.pointMassDelta`, `Papers.arxiv_1009_1631.simonVerblunsky_circlePointMassMeasure`, `Papers.arxiv_1009_1631.simonVerblunsky_circlePointMassMeasure_simonFormula` | Probability measure `μ : Measure Circle` with infinite support `hsupp : μ.support.Infinite`, weight `0 < β < 1`, point `z₀ : Circle`, and degree `n : ℕ` (`1 ≤ n`). | Christoffel–Darboux identity (2.8), Geronimus' monic polynomial perturbation formula `Φ_n(z, dν) = Φ_n(z, dμ) - (β Φ_n(z₀, dμ) / (1 - β + β K_{n-1}(z₀, z₀))) K_{n-1}(z, z₀)`, Wong's formula `α_n(dν) = α_n(dμ) + ρ_n(dμ) φ_{n+1}(z₀) conj(φ_n(z₀)) / ((1 - β)β⁻¹ + K_n(z₀, z₀))`, and Simon's formula (2.10). | Canonical `MeasureTheory.circlePolyInner`, `Polynomial.opucPhi`, and `MeasureTheory.Measure.dirac`. | Verified infinite support of `circlePointMassMeasure μ β z₀`, positivity of the denominator `(1 - β) + β K_{n-1}(z₀, z₀) > 0`, and exact agreement of Wong's and Simon's formulas. Repairs `φ_n(ζ)` typo to `Φ_n(ζ)` with `1 ≤ n` (see `## Formalization Notes` §5). | `SOURCE_ERRATA_REPAIRED (with note in ## Formalization Notes)` |
| Section 3.2 & Section 4.1, Measure diagram, scaling, existence, support & pure absolute continuity (`article_1_.tex:199-286`, Eqs. (3.7), (4.1)–(4.5), (4.56), TeX label `scaling`) | `Papers.arxiv_1009_1631.realScaleMeasure`, `Papers.arxiv_1009_1631.rescaledMonicPoly`, `Papers.arxiv_1009_1631.oprlRecA_realScaleMeasure`, `Papers.arxiv_1009_1631.oprlRecB_realScaleMeasure`, `Papers.arxiv_1009_1631.isMonicOPRL_realScaleMeasure`, `Papers.arxiv_1009_1631.exists_measure_of_real_verblunsky`, `Papers.arxiv_1009_1631.measure_compl_Icc_two_eq_zero_of_recA_le_one`, `Papers.arxiv_1009_1631.measure_singleton_two_eq_zero_of_recA_le_one`, `Papers.arxiv_1009_1631.measure_singleton_neg_two_eq_zero_of_recA_le_one`, `Papers.arxiv_1009_1631.szegoMap_absolutelyContinuous_volume`, `Papers.arxiv_1009_1631.realScaleMeasure_absolutelyContinuous_volume`, `Papers.arxiv_1009_1631.reflectedMonicPoly`, `Papers.arxiv_1009_1631.isMonicOPRL_map_neg` | Real measure `γ : Measure ℝ`, circle measure `μ : Measure Circle`, scaling parameter `y > 0` (`y = 4 / \lvert x₀\rvert ∈ (0, 2)` for `\lvert x₀\rvert > 2`), real Verblunsky sequence `\lvert α_k\rvert < 1`, and point-mass weight `0 < β < 1`. | Scaling laws `a_n(dγ_y) = (y / 2) a_n(dγ₀)` and `b_n(dγ_y) = (y / 2) b_n(dγ₀)`, Verblunsky measure realization `dμ_y` with conjugate & antipodal invariance, support of `dγ₀` on `[-2, 2]` with zero mass at `±2`, pure absolute continuity `γ₀ ≪ volume`, Szegő point-mass commutation, rotation/reflection symmetry for Case 2 (`x₀ < -2`), and inverse scaling to `(1 - β)dγ₀ + β δ_{x₀}`. | Canonical `MeasureTheory.Measure.map`, `MeasureTheory.Measure.AbsolutelyContinuous`, `BoundedContinuousFunction`, `Real.arcsin`, and `Polynomial.comp` carriers. | Verified both Case 1 (`x₀ > 2`) and Case 2 (`x₀ < -2`) of Section 3.2, Prokhorov weak compactness on `Circle`, uniform Lyapunov density bounds on `[-y + ε, y - ε]`, and `θ_y = arcsin(√(1 - (y / 2)²)) ∈ (0, π / 2)`. | `FAITHFUL` |
| Section 4.1, Unperturbed recursion properties (`article_1_.tex:194-198, 289-321`, Eqs. (3.1)–(3.2), (4.7)–(4.11), TeX labels `eqn2`, `e10`) | `Papers.arxiv_1009_1631.geronimusRecASq_zero_of_twoPeriodic`, `Papers.arxiv_1009_1631.geronimusRecASq_succ_of_twoPeriodic`, `Papers.arxiv_1009_1631.geronimusRecASq_sub_of_twoPeriodic`, `Papers.arxiv_1009_1631.exists_counterexample_recASq_sub_sign`, `Papers.arxiv_1009_1631.tauInfty`, `Papers.arxiv_1009_1631.tauInfty_bounds_and_sq`, `Papers.arxiv_1009_1631.modelTau`, `Papers.arxiv_1009_1631.abs_modelTau_lt_one`, `Papers.arxiv_1009_1631.exists_cutoff_modelTau_recA_le_one`, `Papers.arxiv_1009_1631.unperturbed_recursion_properties` | Sequence `τ : ℕ → ℝ` with `hτ : ∀ j, \lvert τ j\rvert < 1`, scaling parameter `0 < y < 2`, and `hτ_eq : ∀ m ≥ m₀, τ m = tauInfty y - 1 / √m`. | In `a_{n+1}(dγ_y)² - a_n(dγ_y)² = (1 - τ_{n-1})(τ_n - τ_{n-1}) - (1 + τ_{n-1})(τ_{n-1} - τ_{n-2})`, the difference satisfies `n^{3/2}(a_{n+1}(dγ_y)² - a_n(dγ_y)²) → -τ_∞ > 0`, so `a_n(dγ₀) ↗ 1`, `b_n(dγ₀) = 0`, and `∑_n \lvert a_n(dγ₀) - 1\rvert^2 = ∞`. | Canonical `Filter.Tendsto` and `Summable` carriers. | Repaired the sign of the second term in `article_1_.tex:303` (`-(1 + τ_{n-1})(τ_{n-1} - τ_{n-2})`) with counterexample `exists_counterexample_recASq_sub_sign`, and verified divergence of `∑_n \lvert a_n(dγ₀) - 1\rvert^2` by p-series comparison with `1 / n`. | `SOURCE_ERRATA_REPAIRED (with counterexample in ## Formalization Notes)` |
| Lemma 4.1 (`article_1_.tex:318-332, 338-614`, TeX label `lemma1`, Eqs. (4.13)–(4.55)) | `Papers.arxiv_1009_1631.tendsto_deltaOne_even`, `Papers.arxiv_1009_1631.tendsto_rpow_mul_deltaOne_even_third_order`, `Papers.arxiv_1009_1631.tendsto_mul_deltaOne_even_second_order`, `Papers.arxiv_1009_1631.tendsto_sqrt_mul_deltaOne_even_add`, `Papers.arxiv_1009_1631.tendsto_deltaOne_odd`, `Papers.arxiv_1009_1631.tendsto_rpow_mul_deltaOne_odd_third_order`, `Papers.arxiv_1009_1631.tendsto_mul_deltaOne_odd_second_order`, `Papers.arxiv_1009_1631.tendsto_sqrt_mul_deltaOne_odd_add`, `Papers.arxiv_1009_1631.simonVerblunsky_circlePointMassMeasure_one_twoPeriodic`, `Papers.arxiv_1009_1631.exists_counterexample_lemma1_third_order` | Sequence `τ : ℕ → ℝ` with `\lvert τ_j\rvert < 1`, limit `-1 < τ_∞ < 0`, `τ_m = τ_∞ - 1 / √m` for `m ≥ m₀`, and `0 < β < 1`. | Third-order asymptotic expansions `m^{3/2}(Δ_{2m}(1) + τ_∞ - 1 / √m) → (τ_∞ - 1)/(4 τ_∞)` and `m^{3/2}(Δ_{2m+1}(1) + τ_∞ - 1 / √m) → -1/(4 τ_∞)`, together with all first- and second-order consequences and a counterexample at `τ_∞ = -1/2` to the literal third-order constant `1 + 1/(2 τ_∞)`. | Canonical `Filter.Tendsto` and `Real.rpow` carriers. | Verified exact algebraic cancellation of the `m^{-1/2}` and `m^{-1}` terms and proved the sharp `m^{-3/2}` constants `(τ_∞ - 1)/(4 τ_∞)` and `-1/(4 τ_∞)` along with `exists_counterexample_lemma1_third_order`. | `SOURCE_ERRATA_REPAIRED (with counterexample in ## Formalization Notes)` |
| Theorem 4.1 (`article_1_.tex:360-365`, TeX label `cstheorem`) | `Papers.arxiv_1009_1631.tendsto_stolz_cesaro_div`, `Papers.arxiv_1009_1631.tendsto_stolz_cesaro_div_eventually` | Sequences `a b : ℕ → ℝ` with `b` strictly increasing (or eventually strictly increasing), `b_n → ∞`, and `(a_{n+1} - a_n)/(b_{n+1} - b_n) → l`. | Quotient convergence `a_n / b_n → l` as `n → ∞`. | Canonical `Filter.tendsto_stolz_cesaro_atTop` from `PaperLib.Analysis.SpecificLimits.StolzCesaro`. | Verified both global and eventual strict monotonicity versions used in Lemma 4.1 (`K_{2m}(1, 1) / φ_{2m}(1)²`). | `FAITHFUL` |
| Section 4, Perturbed recursion coefficient asymptotics (`article_1_.tex:616-653`, Eqs. (4.70), (4.73), (4.74), and (3.4)–(3.5)) | `Papers.arxiv_1009_1631.tendsto_rpow_three_halves_mul_perturbedVerblunsky_even_sub`, `Papers.arxiv_1009_1631.tendsto_rpow_three_halves_mul_geronimusRecB_perturbed`, `Papers.arxiv_1009_1631.tendsto_rpow_three_halves_mul_geronimusRecASq_perturbed_sub`, `Papers.arxiv_1009_1631.tendsto_scaled_recursion_perturbation`, `Papers.arxiv_1009_1631.exists_counterexample_section4_constants` | Sequence `τ : ℕ → ℝ` with `\lvert τ_j\rvert < 1`, `0 < β < 1`, `0 < y < 2`, and `τ_m = tauInfty y - 1 / √m` for `m ≥ m₀`. | Asymptotic limits `n^{3/2} b_{n+1}(dγ̃_y) → -1`, `n^{3/2}(a_{n+1}(dγ̃_y)² - a_{n+1}(dγ_y)²) → -1`, `n^{3/2}(a_{n+1}(dγ̃)² - a_{n+1}(dγ₀)²) → -4 / y²`, `n^{3/2}(a_{n+1}(dγ̃) - a_{n+1}(dγ₀)) → -2 / y² ≠ 0`, and `n^{3/2}(b_{n+1}(dγ̃) - b_{n+1}(dγ₀)) → -2 / y ≠ 0`, plus counterexample `exists_counterexample_section4_constants` to the literal intermediate constants `-1/2` and `1/(2(1 + τ_∞))`. | Canonical `Filter.Tendsto` and `Real.rpow` carriers. | Verified cancellation of the `1`, `n^{-1/2}`, and `n^{-1}` terms in both `b_{n+1}(dγ̃_y)` and `a_{n+1}(dγ̃_y)² - a_{n+1}(dγ_y)²`, and proved non-vanishing of the resulting constants `C_{x₀} = -x₀² / 8` and `D_{x₀} = -x₀ / 2`. | `SOURCE_ERRATA_REPAIRED (with counterexample in ## Formalization Notes)` |
