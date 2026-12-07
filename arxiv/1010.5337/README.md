# On Kaluza's Sign Criterion for Reciprocal Power Series (`arXiv:1010.5337`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Árpád Baricz, Jetro Vesti, and Matti Vuorinen, *On Kaluza's sign criterion for reciprocal power series* (`arXiv:1010.5337`, *Annales Universitatis Mariae Curie-Skłodowska. Sectio A. Mathematica* 65(2) (2011), 1–16).

## Formalization Notes

The following discrepancies were identified in `main.tex` (`arXiv:1010.5337`, Á. Baricz, J. Vesti, and M. Vuorinen, *On Kaluza's sign criterion for reciprocal power series*). Each entry cites the exact location in the compiled source, provides a compiling Lean 4 counterexample on genuine power series satisfying all standing assumptions, and records the amended statement formalized in `Papers/arxiv_1010_5337/`.

---

### 1. Section 2, Example 2.10 (`main.tex` L464–489): Displayed series for $[f_4(x)]^{1/2}$ vs. $1/[f_4(x)]^{1/2}$

- **Source text**: At `main.tex` L483–485, the displayed equation writes
  $$\frac{1}{[f_4(x)]^{1/2}} = 1 + \frac{77}{160} x + \frac{18391}{51200} x^2 + \frac{4727893}{8192000} x^3 + \frac{190367203}{209715200} x^4 + \cdots$$
  to illustrate that $[f_4(x)]^{1/2}$ does not have log-convex coefficients ($a_3^2 > a_2 a_4$). In addition, L467 and L471 denote the Maclaurin coefficients of $[f(x)]^\alpha$ by $\{a_n^\alpha\}_{n \ge 0}$, which if read literally as termwise powers $(a_n)^\alpha$ would remain log-convex for every $\alpha > 0$.
- **Discrepancy & counterexample**: The right-hand side of L483–485 is the Maclaurin expansion of $[f_4(x)]^{1/2}$ rather than $1/[f_4(x)]^{1/2}$; the degree-$1$ coefficient of $1/[f_4(x)]^{1/2}$ is $-77/160 \neq 77/160$ (`Papers.arxiv_1010_5337.example_f4_inv_sqrt_erratum_witness` in `SignExamples.lean`). Termwise positive powers $(a_n)^\alpha$ preserve log-convexity unconditionally (`Papers.arxiv_1010_5337.isLogConvexSeq_rpow_termwise`).
- **Repair formalized**: `Papers.arxiv_1010_5337.example_f4_sqrt_not_logConvex` proves the exact coefficients through degree $4$ of $[f_4(x)]^{1/2}$ (`rpowSeries seriesF4 (1 / 2)`), verifies $a_2 a_4 < a_3^2$, and concludes that its coefficient sequence is not log-convex.

---

### 2. Section 3, Remark after Theorem 3.5 (`main.tex` L682–706): Necessity of strict monotonicity for $\{q_n\}$

- **Source text**: In the remark at `main.tex` L682–706 discussing the second part of Theorem 3.5 (Jurkat's Theorem 5), the paper states that setting $q_0 = 1$, $q_n = 0$ ($n \ge 1$) leads to a contradiction with $\{p_n\}_{n \ge 0}$ being decreasing, and concludes that the second part of Theorem 3.5 requires assuming $\{q_n\}_{n \ge 0}$ is strictly decreasing.
- **Discrepancy & counterexample**: When $q_0 = 1$ and $q_n = 0$ ($n \ge 1$), the reversed inequality $\overline{\Delta} q_n \le (q_0 / p_0) \overline{\Delta} p_n$ reduces to $p_1 \ge 0$ (for $n = 1$) and $p_n \ge p_{n-1}$ (for $n \ge 2$), which is compatible with $\{p_n\}$ decreasing whenever $p_0 \ge p_1 = p_2 = \cdots \ge 0$. In particular, $p = (2, 1, 1, \dots)$ and $q = (1, 0, 0, \dots)$ satisfy all hypotheses of the second part of Theorem 3.5 with $\{q_n\}$ not strictly decreasing, and yield $k_1 = -1/4 < 0$ and $k_n \le 0$ for all $n \ge 1$ (`Papers.arxiv_1010_5337.jurkat_quotient_nonpos_not_strictAnti_witness` in `HypergeometricKaluza.lean`).
- **Formalization**: The second part of Theorem 3.5 holds as stated without `StrictAnti q` and is proved in full generality as `Papers.arxiv_1010_5337.jurkat_quotient_nonpos`.

---

### 3. Section 4, Theorem 4.2 (`main.tex` L736–749) and Theorem 4.5 (`main.tex` L811–822): Reversed condition (2)

- **Source text**: Condition (2) of Theorem 4.2 (L743–744) states that $q(x) = {}_2F_1(a_1, b_1; c_1; x) / {}_2F_1(a_2, b_2; c_2; x)$ is increasing on $(0, 1)$ when $a_1 + b_1 \ge a_2 + b_2$, $c_2 \ge c_1$, and $a_2 \le a_1 \le b_1 \le b_2$. Line L747–748 then states: *"Moreover, if the above inequalities are reversed, then the function $x \mapsto q(x)$ is decreasing on $(0, 1)$."* Theorem 4.5 (L811–822) invokes the same reversal (L818–820) to conclude $q_n \le 0$ for all $n \ge 1$.
- **Discrepancy & counterexample**: Reversing every inequality symbol in condition (2) literally gives $a_1 + b_1 \le a_2 + b_2$, $c_2 \le c_1$, and $a_2 \ge a_1 \ge b_1 \ge b_2$, which still places $(a_1, b_1)$ inside $[b_2, a_2]$ rather than placing $(a_2, b_2)$ inside $[a_1, b_1]$. For $(a_1, b_1, c_1) = (3, 2, 6)$ and $(a_2, b_2, c_2) = (4, 1, 6)$, all positivity hypotheses, all literally reversed inequalities of condition (2), and the extra log-convexity hypotheses $2 a_2 b_2 (c_2 + 1) \le (a_2 + 1)(b_2 + 1) c_2$ and $c_2 \ge a_2 + b_2 - 1$ hold, yet:
  - $x \mapsto {}_2F_1(3, 2; 6; x) / {}_2F_1(4, 1; 6; x)$ is strictly increasing on $(0, 1)$, hence not decreasing (`Papers.arxiv_1010_5337.hypergeom_quot_antitoneOn_cond2_erratum_counterexample` in `HypergeometricQuotients.lean`);
  - the degree-$1$ coefficient of the formal quotient is $q_1 = 1/3 > 0$, contradicting $q_n \le 0$ for all $n \ge 1$ (`Papers.arxiv_1010_5337.hypergeom_quot_coeff_nonpos_cond2_erratum_counterexample`).
- **Repair formalized**: Swapping parameter indices $1 \leftrightarrow 2$ in condition (2) yields $a_1 + b_1 \le a_2 + b_2$, $c_2 \le c_1$, and $a_1 \le a_2 \le b_2 \le b_1$, under which both decreasingness on $(0, 1)$ (`Papers.arxiv_1010_5337.hypergeom_quot_antitoneOn`) and $q_n \le 0$ for all $n \ge 1$ (`Papers.arxiv_1010_5337.hypergeom_quot_coeff_nonpos`) hold.

---

### 4. Section 4, Theorem 4.6 (`main.tex` L845–854): Omitted positivity $b_n > 0$ and open endpoint $x_0 \in (0, r)$

- **Source text**: Theorem 4.6 (`main.tex` L845–854) states that if $f(x) = \sum_{n \ge 0} a_n x^n$ and $g(x) = \sum_{n \ge 0} b_n x^n$ have radius of convergence $r > 0$ and $\{a_n / b_n\}_{n \ge 0}$ is unimodal with peak $n_0$ (printed with typographical omissions `a_k b_k` for `a_k / b_k` and `n_0 ∈ {0, 1, ..., n}` for `n_0 ∈ ℕ`), then there exists $x_0 \in (0, r)$ such that $x \mapsto f(x)/g(x)$ is increasing on $(0, x_0)$ and decreasing on $(x_0, r)$.
- **Discrepancies & counterexamples**:
  1. **Omitted positivity $b_n > 0$**: Without requiring $b_n > 0$ for all $n \ge 0$, taking $a = (1, -2, 1, 1, \dots)$ and $b = (1, -1, 1, 1, \dots)$ gives exact radius of convergence $r = 1$ for both $f$ and $g$, $b_n \neq 0$ for all $n$, $g(x) > 0$ for all $x \in (0, 1)$, and unimodal ratio sequence $a_n/b_n = (1, 2, 1, 1, \dots)$ peaking at $n_0 = 1$, yet $f(x)/g(x) = 1 - x(1-x)/(1 - 2x + 2x^2)$ has a strict valley on $(0, 1)$ and admits no $x_0 \in [0, 1]$ with $f/g$ increasing on $(0, x_0)$ and decreasing on $(x_0, 1)$ (`Papers.arxiv_1010_5337.unimodal_powerSeries_quot_neg_b_counterexample` in `UnimodalQuotients.lean`).
  2. **Open-interval peak $x_0 \in (0, r)$**: Even when $a_n > 0$ and $b_n > 0$ for all $n \ge 0$, both series have exact radius of convergence $r = 1$, and $\{a_n/b_n\}$ is strictly unimodal with interior peak $n_0 = 1$, taking $b_n = 1$, $a_0 = 1/4$, $a_1 = 5/4$, and $a_n = 1 + 1/(16 \cdot 2^n)$ ($n \ge 2$) produces a quotient $f(x)/g(x)$ that is strictly increasing on all of $(0, 1)$, so no open-interval point $x_0 \in (0, 1)$ makes $f/g$ decreasing on $(x_0, 1)$ (`Papers.arxiv_1010_5337.unimodal_powerSeries_quot_open_endpoint_counterexample`).
- **Repair formalized**: Restoring the positivity hypothesis `∀ n : ℕ, 0 < b n` and relaxing the peak location to `x₀ ∈ Set.Icc 0 r` yields the true theorem, proved in `Papers.arxiv_1010_5337.unimodal_powerSeries_quot_exists_peak` (with a genuine interior-peak witness `Papers.arxiv_1010_5337.unimodal_powerSeries_quot_interior_peak_witness` at $x_0 = 3/4 \in (0, 1)$).

---

### 5. Section 2, Unimodality remark after Proposition 2.3 (`main.tex` L373–380): Positivity, monotone increasing sequences, and $k = 0$

- **Source text**: In the informal prose remark at `main.tex` L373–380, the paper recalls that log-concave sequences are unimodal, defining a sequence $\{a_n\}_{n \ge 0}$ to be log-concave when $a_n^2 \ge a_{n-1} a_{n+1}$ ($n \ge 1$) without stating positivity, and defining $\{a_n\}_{n \ge 0}$ to be unimodal when there exists an index $k > 0$ such that $a_0 \le a_1 \le \dots \le a_k$ and $a_k \ge a_{k+1} \ge \dots$.
- **Discrepancies & edge-case witnesses**:
  1. **Omitted positivity**: Without positivity, the non-negative log-concave sequence $(1, 0, 0, 1, 1, \dots)$ satisfies $a_n^2 \ge a_{n-1} a_{n+1}$ for all $n \ge 1$, yet drops from $a_0 = 1$ to $a_1 = 0$ and rises back to $a_3 = 1$, so it is neither monotone nor unimodal.
  2. **Unboundedly increasing sequences**: Positive log-concave sequences such as $a_n = 2^n$ are monotone increasing with no finite peak $k$ satisfying $a_k \ge a_{k+1} \ge \dots$.
  3. **Index $k = 0$ for strictly decreasing sequences**: Positive log-concave sequences such as $a_n = 2^{-n}$ satisfy $a_0 > a_1$, so no positive index $k > 0$ satisfies $a_0 \le \dots \le a_k$; unimodality holds at $k = 0$.
- **Formalization**: `Papers.arxiv_1010_5337.logConcave_unimodal` in `SignProperties.lean` restores the positivity hypothesis `∀ n : ℕ, 0 < a n`, includes the `Monotone a` branch, and allows `k = 0` in `∃ k : ℕ, MonotoneOn a (Set.Iic k) ∧ AntitoneOn a (Set.Ici k)`, with all three edge cases verified in `Papers.arxiv_1010_5337.logConcave_unimodal_edge_cases`.

## Source & Attribution

- **Title**: *On Kaluza's sign criterion for reciprocal power series*
- **Author(s)**: Árpád Baricz, Jetro Vesti, Matti Vuorinen
- **Copyright**: Copyright © 2010 Árpád Baricz, Jetro Vesti, Matti Vuorinen (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1010.5337 (`arXiv:1010.5337v3`); DOI: https://doi.org/10.2478/v10062-011-0009-2; Annales Universitatis Mariae Curie-Sklodowska. Sectio A. Mathematica 65(2) (2011) 1-16
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, propositions, theorems, and mathematical examples across Sections 1–4 of `main.tex` (`arXiv:1010.5337`) are formalized inside `namespace Papers.arxiv_1010_5337` and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero additional axioms.

- Formalized on canonical shared carriers from `Mathlib` and `PaperLib`: `PowerSeries ℝ`, `PowerSeries.inv`, `PowerSeries.derivative`, `PowerSeries.binomialSeries`, `PowerSeries.subst`, `PowerSeries.hadamardMul`, `ordinaryHypergeometric` (`₂F₁`), `ordinaryHypergeometricCoefficient`, `Combinatorics.IsLogConvexSeq`, `Real.kaluzaRenewalCoeff`, and `PaperLib.Analysis.Calculus.MonotoneRatio.BiernackiKrzyz`.
- Five discrepancies and domain adjustments in the source text are documented in `## Formalization Notes`, together with compiling counterexamples/edge-case witnesses and proved adjusted formulations.
- Informal numerical experiments mentioned in prose (Mathematica evaluation of the first 20 terms of $[f_1(x)]^\alpha, [f_2(x)]^\alpha, [f_3(x)]^\alpha$ at $\alpha = 0.05k + 0.05$ in Section 2) and open questions cited from external literature (Section 4) are non-theorem remarks outside the scope of formal proof.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_1010_5337/Basic.lean` | `HasKaluzaSignProperty`, `hypergeomSeries`, `rpowSeries`, Proposition 1.2, Theorem 1.3, analytic reciprocal-series consequence |
| `Papers/arxiv_1010_5337/PowerMeanSharpness.lean` | `powerMean`, geometric-mean bound, monotonicity, $t \to 0^+$ limit, Theorem 1.5 ($t \ge 1/100$) and arbitrary-$t > 0$ sharpness |
| `Papers/arxiv_1010_5337/SignProperties.lean` | Example 2.1 ($\cosh$, $\cos$, $\sinh(x)/x$, $\sin(x)/x$ through degree $10$), Proposition 2.2, Proposition 2.3, log-concave unimodality, Davenport–Pólya convolutions, Theorem 2.11 |
| `Papers/arxiv_1010_5337/SignExamples.lean` | Benchmark series $f_1$–$f_5$, Examples 2.4–2.10, termwise integration vs. differentiation, products/quotients/powers counterexamples, $f_4^{1/2}$ formalization note witnesses, tail log-convexity ($f_5$) |
| `Papers/arxiv_1010_5337/HypergeometricKaluza.lean` | Theorems 3.1 and 3.3, Example 3.4 (${}_2F_1(3, 3; 6; x)$), Jurkat's Theorem 3.5 (both parts + remark witness), Proposition 3.7, Theorem 3.8 (non-negative reciprocal hypergeometric coefficients) |
| `Papers/arxiv_1010_5337/HypergeometricQuotients.lean` | Biernacki–Krzyż Theorem 4.1, Theorem 4.2 (both directions + condition (2) counterexample), Jurkat's Theorem 4.4, Theorem 4.5 (hypergeometric quotient coefficient signs + counterexample and joint witnesses) |
| `Papers/arxiv_1010_5337/UnimodalQuotients.lean` | Repaired Theorem 4.6 (`unimodal_powerSeries_quot_exists_peak`), interior-peak witness, and counterexamples for missing $b_n > 0$ and open-interval $x_0 \in (0, r)$ |

## Source Correspondence

| Source Item (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_1010_5337`) |
|:--- |:--- |
| Quotient recurrence (L116) & Proposition 1.2 (L121–125) | `coeff_div_recurrence`, `coeff_inv_recurrence`, `coeff_inv_eq_of_eq_le` |
| Theorem 1.3 (L150–161) & analytic remark (L173–176) | `kaluza_sign_criterion`, `kaluza_inv_tsum_and_antitoneOn` |
| Power-mean properties (L183–190) | `powerMean`, `sqrt_mul_le_powerMean`, `powerMean_mono`, `tendsto_powerMean_zero` |
| Theorem 1.5 (L198–206) & $t > 0$ remark (L229–234) | `kaluza_powerMean_sharpness`, `kaluza_powerMean_sharpness_forall_pos` |
| Example 2.1 (L258–295) | `coeff_coshSeries_inv_le_ten`, `coeff_cosSeries_inv_le_ten`, `coeff_sinhDivXSeries_inv_le_ten`, `coeff_sinDivXSeries_inv_le_ten` |
| Proposition 2.2 (L300–308) | `evenSeries_inv_alt_sign` |
| Proposition 2.3 (L336–345) & remark (L373–380) | `logConvex_classification`, `logConcave_unimodal`, `logConcave_unimodal_edge_cases` |
| Examples 2.4–2.6 (L384–408) | `example_f1_logConvex_strictMono`, `example_f2_logConvex_strictAnti`, `tsum_seriesF2_eq_neg_log_div`, `example_f3_logConvex_strictAnti`, `example_f4_logConvex_valley` |
| Integration remark (L412–419) & Example 2.7 (L427–437) | `hasKaluzaSignProperty_termwise_integral`, `example_f2_deriv_not_kaluza`, `example_f2_integral_kaluza` |
| Examples 2.8–2.9 (L447–462) | `example_f1_mul_f2_not_kaluza`, `example_f2_div_f1_not_kaluza`, `example_f1_cube_not_kaluza`, `example_f2_rpow_not_kaluza` |
| Example 2.10 (L464–489) & $f_5$ remark (L491–498) | `example_f4_sqrt_not_logConvex`, `example_f4_inv_sqrt_erratum_witness`, `isLogConvexSeq_rpow_termwise`, `example_f5_tail_logConvex_not_kaluza` |
| Theorem 2.11 (L507–525) | `isLogConvexSeq_binomialConvSeq`, `isLogConvexSeq_davenportPolyaSeq`, `kaluza_closure_operations` |
| Theorem 3.1 (L562–567) & Theorem 3.3 (L596–599) | `hypergeom_logConvex_and_kaluza`, `hypergeom_coeff_inv_two`, `hypergeom_not_kaluza` |
| Example 3.4 (${}_2F_1(3, 3; 6; x)$, L615–621) | `example_hypergeom_3_3_6` |
| Theorem 3.5 (L627–638) & remark (L682–706) | `jurkat_quotient_nonneg`, `jurkat_quotient_nonpos`, `jurkat_quotient_nonpos_not_strictAnti_witness` |
| Proposition 3.7 (L650–656) & Theorem 3.8 (L661–667) | `inv_coeff_nonneg_of_pos_zero_antitone`, `hypergeom_inv_coeff_nonneg`, `hypergeom_inv_coeff_nonneg_witness` |
| Theorem 4.1 (L721–727) | `biernacki_krzyz_monotoneOn`, `biernacki_krzyz_antitoneOn` |
| Theorem 4.2 (L736–749) | `hypergeom_quot_monotoneOn`, `hypergeom_quot_antitoneOn`, `hypergeom_quot_antitoneOn_cond2_erratum_counterexample` |
| Theorem 4.4 (L793–801) | `jurkat_logConvex_quotient_nonneg`, `jurkat_logConvex_quotient_nonpos` |
| Theorem 4.5 (L811–822) | `hypergeom_quot_coeff_nonneg`, `hypergeom_quot_coeff_nonpos`, `hypergeom_quot_coeff_nonpos_cond2_erratum_counterexample`, `hypergeom_quot_coeff_witness` |
| Theorem 4.6 (L845–854) | `unimodal_powerSeries_quot_exists_peak`, `unimodal_powerSeries_quot_interior_peak_witness`, `unimodal_powerSeries_quot_neg_b_counterexample`, `unimodal_powerSeries_quot_open_endpoint_counterexample` |
