# A New Generating Function of ($q$-) Bernstein Type Polynomials and their Interpolation Function

Lean 4 formalization of Yilmaz Simsek and Mehmet Acikgoz, *A New Generating Function of (q-) Bernstein Type Polynomials and their Interpolation Function* (`arXiv:1001.3400v1`, DOI: `10.1155/2010/769095`), contained in `namespace Papers.arxiv_1001_3400` and verified **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

> **Important Scope Notice (Refuted Key Result)**: Section 4, Theorem 3 (`main.tex:552-558` in `arXiv:1001.3400v1`) is **irreparably false as printed**. It is formally disproved under all standing and local paper hypotheses in `Papers.arxiv_1001_3400.thm3_hermite_disproof` (with joint-satisfiability non-vacuity witness `Papers.arxiv_1001_3400.thm3_standing_hypotheses_nonempty`), while repaired finite-sum Hermite–Bernstein identities are proved in [Identities.lean](Papers/arxiv_1001_3400/Identities.lean). All sound definitions, theorems, corollaries, and proofs from Sections 2, 3, 4 (Theorem 2 and Corollary 2), 5, and 6 are formally verified without external axioms.

## Source & Attribution

- **Title**: *A New Generating Function of (q-) Bernstein Type Polynomials and their Interpolation Function*
- **Author(s)**: Yilmaz Simsek, Mehmet Acikgoz
- **Copyright**: Copyright © 2010 Yilmaz Simsek, Mehmet Acikgoz (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1001.3400 (`arXiv:1001.3400v1`); DOI: https://doi.org/10.1155/2010/769095; Abstract and Applied Analysis 2010
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

- **Section 4, Theorem 3** (`main.tex:552-558`, `arXiv:1001.3400v1`): disproved by `Papers.arxiv_1001_3400.thm3_hermite_disproof`, `Papers.arxiv_1001_3400.erratum_thm3_hermite_counterexample`, and `Papers.arxiv_1001_3400.erratum_thm3_hermite_classical_counterexample` ([ErrataCounterexamples.lean](Papers/arxiv_1001_3400/ErrataCounterexamples.lean); standing-hypothesis joint-satisfiability witness `Papers.arxiv_1001_3400.thm3_standing_hypotheses_nonempty`).

**Printed claim**: For positive integers $n$ with $k \le n$,
$$H_n(1-y) = \frac{k!}{y^k} \sum_{n=0}^{\infty} Y_{n+k}(k; y; q) \frac{2^n}{(n+k)!}.$$

**Diagnosis**: Under all standing and local hypotheses ($n > 0$, $k \le n$, $0 < q < 1$, $|q| < 1$, $y \in [0, 1]$, $0 < y < 1$), the summation dummy index $n$ shadows the free index $n$ in $H_n(1-y)$; as shown in `hasSum_qBernsteinType_two_pow_at_one`, the infinite series evaluates to $([y]_q / y)^k \exp(2[1-y]_q)$ (independent of $n$), which exceeds $H_1(1/2) = 1$ at $y = 1/2$ for both $q = 1/2$ and $q = 1$. The proof (`main.tex:560-588`) also places $t^{2n-j}$ outside the inner $j$-sum in Eq. (4.2), equates $e^{2(1-y)t}$ with $([y]_q/y)^k e^{2[1-y]_q t}$, and matches coefficients of $t^n$ directly.

**Downstream impact**: Neither Section 5 nor Section 6 depends on Section 4, Theorem 3, so no downstream numbered theorem or corollary was omitted. Repaired finite-sum identities connecting Hermite and ($q$-) Bernstein type polynomials are proved in [Identities.lean](Papers/arxiv_1001_3400/Identities.lean) (`sum_physicistsHermite_eq_qBernsteinType`, `physicistsHermite_qBracket_one_sub_eq_sum_qBernsteinType`, and `physicistsHermite_one_sub_eq_sum_classicalBernstein`).

## Module Map

- [Papers/arxiv_1001_3400.lean](Papers/arxiv_1001_3400/): public entrypoint exporting all five submodules.
- [Basic.lean](Papers/arxiv_1001_3400/Basic.lean) (Sections 2 & 3):
  - Classical Bernstein basis `classicalBernstein` (on `bernsteinPolynomial`, Eq. (2.2)), operator `classicalBernsteinOp` (on `bernsteinApproximation`, Eq. (2.1)), recurrence, derivative Eq. (2.3), and uniform convergence on $[0, 1]$.
  - ($q$-) Bernstein type basis `qBernsteinType` (on `Real.qBracket`), generating function `qBernsteinGenFun` (Eq. (3.2) and Eq. (3.4)), double-series identity `qBernsteinGenFun_eq_tsum` (Eq. (3.1)), Section 3 Theorem 1 / Eq. (3.3) (`qBernsteinType_eq_tsum`, `qBernsteinType_eq_tsum_nested`), umbral recurrence Eq. (3.5) (`qBernsteinGenFun_mul_exp_neg`, `sum_choose_neg_qBracket_pow_mul_qBernsteinType`), $q$-bracket identities (`qBracket_add_paper`, `qBracket_neg_paper`, `qBracket_one_sub_eq_one_sub_mul`), Section 3 Corollary 1 (`qBernsteinType_add_eq_sum`), classical limits $q \to 1$, generating-function and basis derivatives at $q = 1$, and operator `qBernsteinTypeOp`.
- [Identities.lean](Papers/arxiv_1001_3400/Identities.lean) (Section 2 Hermite & Section 4):
  - Formal exponential generating series `qBernsteinPowerSeries` and its factorization into `PowerSeries.stirlingSecondPow` and `PowerSeries.higherOrderBernoulliPoly`.
  - Section 4, Theorem 2 (`qBernsteinType_eq_sum_higherOrderBernoulli_mul_stirlingSecond`), Eq. (4.1) (`sum_higherOrderBernoulli_mul_stirlingSecond_div_factorial_eq_zero_of_lt`), and Corollary 2 (`qBracket_pow_mul_sum_range_higherOrderBernoulli_stirlingSecond_eq_zero`).
  - Physicists' Hermite polynomials (`physicistsHermite`, `aeval_physicistsHermite_eq_sum_range_div`), real and complex exponential generating series Eq. (2.6) (`hasSum_physicistsHermite_div_factorial`, `hasSum_physicistsHermite_div_factorial_complex`), and Cauchy-type circle integral (`circleIntegral_physicistsHermite`).
  - Cauchy-product identity Eq. (4.2) (`hasSum_sum_choose_physicistsHermite_eq_exp`), exact evaluation of the Theorem 3 series (`hasSum_qBernsteinType_two_pow_at_one`), and repaired finite-sum Hermite–Bernstein relations.
- [Interpolation.lean](Papers/arxiv_1001_3400/Interpolation.lean) (Section 5):
  - Interpolation functions `qBernsteinInterp` ($S_q(z, k; x)$) and `classicalBernsteinInterp` ($S(z, k; x)$).
  - Mellin transform representation (`hasMellin_qBernsteinGenFun_neg`, `qBernsteinInterp_eq_mellin_div_gamma`).
  - Double-series identity `qBernsteinInterp_eq_tsum` (Definition 1, Eq. (5.1)) and corrected $z = -n$ specialization `qBernsteinInterp_neg_nat_eq_tsum`.
  - Classical limit $q \to 1$ (`tendsto_qBernsteinInterp_one`), pole blowup as $x \to 1^-$ (`tendsto_norm_classicalBernsteinInterp_one_left`), $m$-th $z$-derivatives Eq. (5.2) (`iteratedDeriv_classicalBernsteinInterp_ne_one`, `iteratedDeriv_classicalBernsteinInterp`), Section 5 Theorem 4 (`qBernsteinInterp_neg_nat`), Remark 3 (`tendsto_qBernsteinInterp_neg_nat_one`), and Corollary 3 (`iteratedDeriv_classicalBernsteinInterp_neg_nat`).
- [Applications.lean](Papers/arxiv_1001_3400/Applications.lean) (Sections 2, 3, and 6):
  - Complex Bernstein operator `classicalBernsteinOpComplex` and uniform convergence on $C([0, 1], \mathbb{C})$, boundary recurrence `classicalBernstein_succ_zero`, Beta density identification (`mul_classicalBernstein_eq_betaPDFReal`, `intervalIntegral_mul_classicalBernstein_eq_one`), and binomial distribution bridges (`ProbabilityTheory.binomial` expectation, variance, and $\mathbb{B}_n f(x) = E[f(y_n(x)/n)]$).
  - Classical $q = 1$ generating series (`hasSum_classicalBernstein_div_factorial`) and node localization `[j]_q / [n]_q ∈ [0, 1]` (`qBracket_div_qBracket_mem_Icc`).
  - Phillips $q$-Bernstein basis `phillipsQBernsteinBasis` and operator `phillipsQBernstein` (on `QAnalogue.qBinom` and `Real.qBracket`), partition of unity, linear precision, and Oruc–Tuncer convex approximation inequalities (`le_phillipsQBernstein_of_convexOn`, `phillipsQBernstein_antitone`).
- [ErrataCounterexamples.lean](Papers/arxiv_1001_3400/ErrataCounterexamples.lean) and [Formalization Notes](#formalization-notes):
  - Disproof `thm3_hermite_disproof`, non-vacuity theorem `thm3_standing_hypotheses_nonempty`, and concrete counterexamples for all compiled source discrepancies in `arXiv:1001.3400v1`.
  - Section 6 of the paper closes with four open research questions (lines 722–735), which pose directions for future work rather than theorem statements.

## Verification

Verified on frozen repository state under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
- `lake build`
- `lake exe runLinter --no-build`
- `lake exe module-system Papers.arxiv_1001_3400`
- `lake exe axioms --module Papers.arxiv_1001_3400`

## Formalization Notes

All references below are to the compiled LaTeX source `main.tex` (`arXiv:1001.3400v1`), using compiled section, theorem, definition, corollary, remark, and equation numbers. Discrepancies are documented alongside concrete Lean 4 counterexamples in [ErrataCounterexamples.lean](Papers/arxiv_1001_3400/ErrataCounterexamples.lean) and repaired statements in [Basic.lean](Papers/arxiv_1001_3400/Basic.lean), [Identities.lean](Papers/arxiv_1001_3400/Identities.lean), [Interpolation.lean](Papers/arxiv_1001_3400/Interpolation.lean), and [Applications.lean](Papers/arxiv_1001_3400/Applications.lean).

### Refuted Key Result

### 1. Section 4, Theorem 3 (`main.tex:552-588`) — Irreparably False Printed Identity

The theorem printed at lines 552–558 asserts that for positive integers $n$ with $k \le n$,
$$H_n(1-y) = \frac{k!}{y^k} \sum_{n=0}^{\infty} Y_{n+k}(k; y; q) \frac{2^n}{(n+k)!}.$$

- **Source issues**:
  1. The summation index $n$ on the right-hand side shadows the free degree $n$ of $H_n(1-y)$, making the right-hand side independent of $n$.
  2. Evaluating the series over summation index $m \ge 0$ (`hasSum_qBernsteinType_two_pow_at_one` in [Identities.lean](Papers/arxiv_1001_3400/Identities.lean)) yields $([y]_q / y)^k \exp(2[1-y]_q)$ whenever $[y]_q \ne 0$. At $n = 1, k = 1, y = 1/2$, $H_1(1/2) = 1$, whereas the right-hand side equals $2 [1/2]_{1/2} \exp(2 [1/2]_{1/2}) > 1$ for $q = 1/2$ and equals $e \ne 1$ at $q = 1$.
  3. In the accompanying proof, Eq. (4.2) (line 573) writes $t^{2n-j}/n!$ outside the inner sum over $j$ although $t^{2n-j}$ depends on $j$; line 582 equates $e^{2(1-y)t}$ with $\frac{k!}{y^k} \sum_{n=0}^{\infty} 2^n Y_{n+k}(k; y; q) \frac{t^n}{(n+k)!} = \frac{[y]_q^k}{y^k} e^{2[1-y]_q t}$; and line 586 equates coefficients of $t^n$ directly while the left-hand series carries $t^{2n-j}$ rather than $t^n$.
- **Formal disproof and non-vacuity**:
  - `Papers.arxiv_1001_3400.thm3_hermite_disproof`: formal disproof of the universally quantified printed identity under all standing and local hypotheses ($n > 0$, $k \le n$, $0 < q < 1$, $|q| < 1$, $y \in [0, 1]$, $0 < y < 1$).
  - `Papers.arxiv_1001_3400.thm3_standing_hypotheses_nonempty`: joint inhabitation of all standing and local hypotheses above.
  - `Papers.arxiv_1001_3400.erratum_thm3_hermite_counterexample` ($q = 1/2$) and `Papers.arxiv_1001_3400.erratum_thm3_hermite_classical_counterexample` ($q = 1$).
- **Repaired statements in [Identities.lean](Papers/arxiv_1001_3400/Identities.lean)**:
  - `hasSum_sum_choose_physicistsHermite_eq_exp`: Eq. (4.2) with $t^{2n-j}$ placed inside the inner sum.
  - `hasSum_qBernsteinType_two_pow_div_factorial`: the exact generating series $\frac{k!}{[y]_q^k} \sum_{n=0}^{\infty} 2^n Y_{n+k}(k; y; q) \frac{t^n}{(n+k)!} = \exp(2[1-y]_q t)$.
  - `sum_physicistsHermite_eq_qBernsteinType`: coefficient extraction equating $\sum_{r=0}^{\lfloor n/2 \rfloor} \frac{n!}{r!(n-2r)!} H_{n-2r}([1-y]_q)$ with $\frac{n! k! 2^n}{(n+k)! [y]_q^k} Y_{n+k}(k; y; q)$.
  - `physicistsHermite_qBracket_one_sub_eq_sum_qBernsteinType` and `physicistsHermite_one_sub_eq_sum_classicalBernstein`: explicit finite-sum representations of $H_n([1-y]_q)$ and $H_n(1-y)$ in terms of $Y_{n-2r+k}(k; y; q)$ and $B_{k, n-2r+k}(y)$.

### Statement and Notational Discrepancies

### 2. Section 2 (`main.tex:222`) — Typo in Binomial Expectation $E\{y_n(x)\} = nt$

Line 222 prints $E\{y_n(x)\} = nt$ where the parameter of the binomial $b(n, x)$ distribution is $x$, so the expectation is $nx$.
- **Counterexample**: `erratum_binomial_mean_nt_counterexample` ($n = 1, x = 1/2, t = 0$, giving $1/2 \ne 0$).
- **Repaired theorems**: `binomial_expectation` and `integral_binomial_id` in [Applications.lean](Papers/arxiv_1001_3400/Applications.lean).

### 3. Section 2, Eq. (2.4) (`main.tex:237`) — Variable Mismatch in Higher-Order Bernoulli Generating Function

Equation (2.4) (line 237) prints $F^{(v)}(z, t) = e^{tx} \left(\frac{t}{e^t - 1}\right)^v = \sum_{n=0}^{\infty} \mathcal{B}_n^{(v)}(z) \frac{t^n}{n!}$, using $x$ in the exponential prefactor rather than $z$.
- **Counterexample**: `erratum_higherOrderBernoulli_var_counterexample` ($v = 1, z = 1, x = 0$, comparing the coefficient of $t^1$).
- **Canonical identity**: `PowerSeries.higherOrderBernoulliPoly_eq_pow_mul_rescale_exp` uses a consistent variable parameter.

### 4. Section 2 (`main.tex:249`) — Lower Summation Index and Variable Notation at $v = 1$

Line 249 prints $F(t) = \frac{t e^{tx}}{e^t - 1} = \sum_{n=1}^{\infty} B_n \frac{t^n}{n!}$, omitting the $n = 0$ constant term $1$ and mixing the $x$-dependent prefactor $e^{tx}$ with the Bernoulli numbers $B_n$ (rather than $B_n(x)$ or $x = 0$ with lower index $n = 0$).
- **Counterexample**: `erratum_bernoulli_missing_zero_counterexample` ($x = 0$, showing constant term $B_0(0) = 1 \ne 0$).

### 5. Section 3, Theorem 1, Eq. (3.3) (`main.tex:361`) — Inner Binomial Index $\binom{n-k}{k}$

In Theorem 1 (Eq. (3.3), line 361), the inner sum over $j = 0, \dots, n-k$ prints $\binom{n-k}{k}$ rather than $\binom{n-k}{j}$ arising from $(1 - q^{1-x})^{n-k} = \sum_{j=0}^{n-k} \binom{n-k}{j} (-1)^j q^{j(1-x)}$.
- **Counterexample**: `erratum_thm1_inner_choose_counterexample` ($n = 3, k = 2, q = 1/2, x = 1/2$).
- **Repaired theorems**: `qBernsteinType_eq_tsum` and `qBernsteinType_eq_tsum_nested` in [Basic.lean](Papers/arxiv_1001_3400/Basic.lean).

### 6. Section 3 (`main.tex:404`) — Exponent Sign in $[-u]_q = -q^u [u]_q$

Line 404 prints $[-u]_q = -q^u [u]_q$, whereas $\frac{1 - q^{-u}}{1 - q} = -q^{-u} \frac{1 - q^u}{1 - q} = -q^{-u} [u]_q$. (The corollary immediately following uses $[1-x]_q = 1 - q^{1-x}[x]_q$, which holds directly from $[u+v]_q = [u]_q + q^u[v]_q$.)
- **Counterexample**: `erratum_qBracket_neg_counterexample` ($q = 1/2, u = 1$, where $[-1]_{1/2} = -2 \ne -1/2$).
- **Repaired theorem**: `qBracket_neg_paper` in [Basic.lean](Papers/arxiv_1001_3400/Basic.lean).

### 7. Section 3, Corollary 1 and Remark 1 (`main.tex:416, 428`) — Omitted Binomial Coefficient $\binom{n}{j}$

Lines 416 and 428 expand $[1-x]_q^n = (1 - q^{1-x}[x]_q)^n$ inside $Y_{n+k}(k; x; q)$ without the factor $\binom{n}{j}$ inside the sum over $j = 0, \dots, n$.
- **Counterexample**: `erratum_cor1_missing_choose_counterexample` ($n = 2, k = 1, q = 1/2, x = 1/2$).
- **Repaired theorem**: `qBernsteinType_add_eq_sum` in [Basic.lean](Papers/arxiv_1001_3400/Basic.lean).

### 8. Section 5, Substitution of $z = -n$ into Eq. (5.1) (`main.tex:640`) — Prefactor $(1-q)^{-n}$

Substituting $z = -n$ into $(1 - q)^{z-k}$ from Section 5, Definition 1 (Eq. (5.1), line 607) gives $(1 - q)^{-(n+k)}$, whereas the unnumbered display at line 640 omits $-k$ and prints $(1 - q)^{-n}$.
- **Counterexample**: `erratum_interp_neg_nat_prefactor_counterexample` ($n = 1, k = 1, q = 1/2, x = 1/2$).
- **Repaired theorem**: `qBernsteinInterp_neg_nat_eq_tsum` in [Interpolation.lean](Papers/arxiv_1001_3400/Interpolation.lean).

### 9. Section 5, Remark 3 (`main.tex:661`) — Omitted Binomial Factor $\binom{n+k}{k}$

Line 661 writes $S(-n, k; x) = \frac{(-1)^k n!}{(n+k)!} x^k (1-x)^n$, omitting $\binom{n+k}{k} = \frac{(n+k)!}{n! k!}$ while line 662 correctly writes $\frac{(-1)^k n!}{(n+k)!} B_{k, n+k}(x)$.
- **Counterexample**: `erratum_remark3_missing_choose_counterexample` ($n = 1, k = 1, x = 1/2$).
- **Repaired theorem**: `classicalBernsteinInterp_neg_nat` in [Interpolation.lean](Papers/arxiv_1001_3400/Interpolation.lean).

### Domain, Normalization, and Convention Adjustments

### 10. Section 5, Mellin Transform Normalization and Convergence Domains (`main.tex:597-612`, Definition 1, Eq. (5.1))

- **Mellin normalization ($\Gamma(s) \to \Gamma(z)$) and convergence domain**: Line 599 prints $S_q(z, k; x) = \frac{1}{\Gamma(s)} \int_0^{\infty} t^{z-k-1} F_{k,q}(-t, x)\, dt$, writing $\Gamma(s)$ for the complex variable $z$ and stating only $z \in \mathbb{C}$, $x \ne 1$. In [Interpolation.lean](Papers/arxiv_1001_3400/Interpolation.lean), `hasMellin_qBernsteinGenFun_neg` and `qBernsteinInterp_eq_mellin_div_gamma` normalize $\Gamma(s)$ to $\Gamma(z)$ and make explicit the analytic convergence domain $0 < q$, $x < 1$, and $0 < \mathrm{Re}(z)$ (ensuring $[1-x]_q > 0$ and convergence of the Mellin integral).
- **Double-series convergence domain**: In Definition 1, Eq. (5.1) (line 607), the paper states $z \in \mathbb{C}$, $x \ne 1$ (under the standing assumption $|q| < 1$). In [Interpolation.lean](Papers/arxiv_1001_3400/Interpolation.lean), `qBernsteinInterp_eq_tsum` makes explicit the real-parameter convergence domain $0 < q < 1$ and $x < 1$, ensuring $0 < q^{1-x} < 1$ for convergence of the binomial series in $q^{l(1-x)}$ and $q > 0$ for real $\log q$.

### 11. Section 6, Tacit $1 \le n$ Condition for Phillips $q$-Bernstein Nodes (`main.tex:715-717`)

Line 716 states the one-sided convex approximation bound $\beta_n f \ge f$ "for all $n$" (for convex $f$ on $[0, 1]$ and $0 < q \le 1$). In [Applications.lean](Papers/arxiv_1001_3400/Applications.lean), `le_phillipsQBernstein_of_convexOn` (as well as the linear-precision identity `sum_qBracket_div_mul_phillipsQBernsteinBasis`) makes explicit the tacit requirement $1 \le n$ needed so that the sampling nodes $[r]_q / [n]_q \in [0, 1]$ have nonzero denominator $[n]_q > 0$ (and `phillipsQBernstein_antitone` requires $2 \le n$, matching the source's $n > 1$).

### 12. Section 4 Heading (`main.tex:122, 486`) — Stirling Numbers of the Second Kind

The table of contents (line 122) and Section 4 heading (line 486) write "first kind Stirling numbers", whereas the body and formulas of Section 4 (Theorem 2, Eq. (4.1), Corollary 2) treat the second kind Stirling numbers $S(n, k)$ formalized via `Nat.stirlingSecond` in [Identities.lean](Papers/arxiv_1001_3400/Identities.lean).
