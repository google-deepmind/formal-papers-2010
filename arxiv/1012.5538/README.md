# Formalization of `arXiv:1012.5538v1` — *Generating functions for the Bernstein polynomials: A unified approach to deriving identities for the Bernstein basis functions*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Paper**: Yilmaz Simsek, *Generating functions for the Bernstein polynomials: A unified approach to deriving identities for the Bernstein basis functions* ([arXiv:1012.5538](https://arxiv.org/abs/1012.5538), staged `2010-12-21` source, `arXiv:1012.5538v1`)
- **Root module**: `Papers/arxiv_1012_5538.lean` (`Papers.arxiv_1012_5538`)
- **Axioms**: standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry` or custom axioms.

## Formalization Notes

The notes below record statement discrepancies identified while formalizing Yilmaz Simsek,
*Generating functions for the Bernstein polynomials: A unified approach to deriving identities for
the Bernstein basis functions* (`arXiv:1012.5538v1`, 2010-12-21,
`main.tex`). Every item below concerns compiled LaTeX before
`\end{document}`, satisfies the paper's standing hypotheses, includes a compiling Lean
counterexample, and pairs it with the sharp repaired declaration.

### 1. Superfluous $1/b^m$ Factor in the Negative Binomial Identity (Eq. (2.1))

1. **Source location**: `main.tex`, Section 2.1, line 200 (Eq. (2.1)):
   $$\frac{1}{b^m(1 - \frac{a}{b})^m} = \frac{1}{b^m}\sum_{j=0}^{\infty} \binom{j+m-1}{j} a^j b^{-m-j}.$$
2. **Mathematical explanation**: Since $\sum_{j=0}^{\infty} \binom{j+m-1}{j} a^j b^{-m-j} = b^{-m}(1 - a/b)^{-m} = \frac{1}{b^m(1 - a/b)^m}$ for $0 \le a < b$ and $m \ge 1$, the extra factor $1/b^m$ in front of the sum scales the right-hand side by $b^{-m}$, so the identity fails whenever $b \ne 1$. At $a = 0$, $b = 2$, $m = 1$, the left-hand side equals $1/2$ while the right-hand side equals $1/4$.
3. **Compiling counterexample (`Papers/arxiv_1012_5538/Defs.lean`)**: `Papers.arxiv_1012_5538.exists_negBinomial_typo_ne`.
4. **Sharp amended theorem (`Papers/arxiv_1012_5538/Defs.lean`)**: `Papers.arxiv_1012_5538.hasSum_negBinomial_div_pow`.

### 2. Variable Typo in Remark 5 on Exponential Generating Function for $B_k^n(x)$

1. **Source location**: `main.tex`, Section 2.1, Remark 5, lines 374–375:
   $$\sum_{k=0}^n B_k^n(x) e^{ky} = \left((1 - x) + t e^y\right)^n.$$
2. **Mathematical explanation**: The right-hand side contains $t$ in place of $x$ (which should be $((1 - x) + x e^y)^n$). At $n = 1$, $x = 1$, $y = 0$, $t = 0$, the left-hand side equals $1$ while the right-hand side equals $0$.
3. **Compiling counterexample (`Papers/arxiv_1012_5538/Defs.lean`)**: `Papers.arxiv_1012_5538.exists_bernsteinPolynomial_mul_exp_typo_ne`.
4. **Sharp amended theorem (`Papers/arxiv_1012_5538/Defs.lean`)**: `Papers.arxiv_1012_5538.sum_bernsteinPolynomial_mul_exp`.

### 3. Corner Values at $x = a$ and $x = b$ When $m \ne n$ (Eqs. (2.9)–(2.10))

1. **Source locations**: `main.tex`, Section 2.1, lines 419–434 (Eqs. (2.9)–(2.10)):
   $$\mathbb{Y}_k^n(a; a, b, m) = \begin{cases} 0 & k \ne 0, \\ 1 & k = 0, \end{cases} \qquad \mathbb{Y}_k^n(b; a, b, m) = \begin{cases} 0 & k \ne n, \\ 1 & k = n. \end{cases}$$
2. **Mathematical explanation**: By Theorem 1 (Eq. (2.3)), $\mathbb{Y}_0^n(a; a, b, m) = (b - a)^{n - m}$ and $\mathbb{Y}_n^n(b; a, b, m) = (b - a)^{n - m}$. These equal $1$ in general only when $m = n$ (or $b - a = 1$). At $a = 0$, $b = 2$, $n = 2$, $m = 1$, we have $\mathbb{Y}_0^2(0; 0, 2, 1) = \mathbb{Y}_2^2(2; 0, 2, 1) = 2 \ne 1$.
3. **Compiling counterexamples (`Papers/arxiv_1012_5538/Defs.lean`)**:
   `Papers.arxiv_1012_5538.exists_simsekBernstein_left_ne_one` and
   `Papers.arxiv_1012_5538.exists_simsekBernstein_right_ne_one`.
4. **Sharp amended theorems (`Papers/arxiv_1012_5538/Defs.lean`)**:
   `Papers.arxiv_1012_5538.simsekBernstein_left`, `Papers.arxiv_1012_5538.simsekBernstein_right`,
   `Papers.arxiv_1012_5538.simsekBernstein_left_eq_ite`, and `Papers.arxiv_1012_5538.simsekBernstein_right_eq_ite`.

### 4. Affine Subdivision on General Intervals $[a, b]$ (Eq. (2.13) and Theorem 3)

1. **Source locations**: `main.tex`, Section 2.2, lines 573–584 (Eq. (2.13) and Theorem 3):
   $$f_{\mathbb{Y}, j}(xy, t; a, b, n) = f_{\mathbb{Y}, j}\!\left(x, t\frac{y-a}{b-a}; a, b, n\right) e^{t\frac{b-y}{b-a}},$$
   $$\mathbb{Y}_j^n(xy; a, b, n) = \sum_{k=j}^n \mathbb{Y}_j^k(x; a, b, k)\,\mathbb{Y}_k^n(y; a, b, n - k).$$
2. **Mathematical explanation**: Passing from $[0, 1]$ to $[a, b]$ requires evaluating at the affine combination $z = a + \frac{(x-a)(y-a)}{b-a}$ (so that $\frac{z-a}{b-a} = \frac{x-a}{b-a}\frac{y-a}{b-a}$), using the exponential multiplier $e^{t(b-y)}$ rather than $e^{t\frac{b-y}{b-a}}$, and keeping the second basis parameter at $n$ rather than $n - k$ in the subdivision sum $\sum_{k=j}^n \mathbb{Y}_j^k(x; a, b, k)\,\mathbb{Y}_k^n(y; a, b, n)$. For $a = 0, b = 2, x = 1, y = 1$, both source formulas fail ($j = 1, n = 1, t = 1$ in Eq. (2.13) gives $e/2 \ne e/4$; $j = 0, n = 1$ in Theorem 3 gives $1/2 \ne 1$).
3. **Compiling counterexamples (`Papers/arxiv_1012_5538/FunctionalEquations.lean`)**:
   `Papers.arxiv_1012_5538.exists_subdivision_genFun_ne` and
   `Papers.arxiv_1012_5538.exists_subdivision_theorem3_ne`.
4. **Sharp amended theorems (`Papers/arxiv_1012_5538/FunctionalEquations.lean`)**:
   `Papers.arxiv_1012_5538.simsekGenFun_affineSubdiv` and `Papers.arxiv_1012_5538.simsekBernstein_affineSubdiv`
   (together with the $[0, 1]$ special case `Papers.arxiv_1012_5538.bernsteinPolynomial_eval_mul`).

### 5. Binomial Coefficient $\binom{n}{j}$ vs $\binom{l}{j}$ in Remark 10 on Higher Derivatives

1. **Source location**: `main.tex`, Section 2.3, Remark 10, lines 706–712:
   $$\frac{d^l B_k^n(x)}{dx^l} = \frac{n!}{(n-l)!}\sum_{j=0}^l (-1)^{l-j} \binom{n}{j} B_{k-j}^{n-l}(x).$$
2. **Mathematical explanation**: In converting the multinomial coefficient $\binom{n}{n-l,\,l-j,\,j} l!$ to $\frac{n!}{(n-l)!}\binom{l}{j}$, the binomial coefficient is $\binom{l}{j}$, not $\binom{n}{j}$. At $n = 2$, $k = 1$, $l = 1$, $x = 0$, the true derivative is $2$ whereas the formula with $\binom{n}{j}$ evaluates to $4$.
3. **Compiling counterexample (`Papers/arxiv_1012_5538/DerivativesAndRecurrence.lean`)**:
   `Papers.arxiv_1012_5538.exists_iteratedDeriv_bernsteinPolynomial_typo_ne`.
4. **Sharp amended theorem (`Papers/arxiv_1012_5538/DerivativesAndRecurrence.lean`)**:
   `Papers.arxiv_1012_5538.iteratedDeriv_bernsteinPolynomial_choose`.

### 6. Power Multiplication and Division Functional Equations & Polynomial Division Hypotheses (Section 2.5, Eqs. (2.21)–(2.22))

1. **Source locations**: `main.tex`, Section 2.5, lines 860–861,
   lines 911–912, and lines 926–935 (Eqs. (2.21)–(2.22)).
2. **Mathematical explanation**:
   - Line 860 writes $f_{\mathbb{Y}, k}(x, t; a, b, n)$ on both sides instead of $f_{\mathbb{Y}, k+d}(x, t; a, b, n+d)$ on the right-hand side (with $t \ne 0$). At $a = 0, b = 1, x = 1/2, k = 0, n = 1, d = 1, t = 1$, the two sides differ by a factor of $1/2$.
   - Line 911 contains a typographical $(k - f)!$ in place of $(k - j)!$.
   - The polynomial division formulas Eq. (2.21) and Eq. (2.22) (lines 927 and 932) truncate the Bernstein sum to $k \ge j$ and $k \le n - j$ respectively, which requires the omitted hypotheses $c_k^n = 0$ for $k < j$ (in Eq. (2.21)) and $c_k^n = 0$ for $n - j < k \le n$ (in Eq. (2.22)), together with $j \le n$ and $x \ne a$ (respectively $x \ne b$).
3. **Compiling counterexamples (`Papers/arxiv_1012_5538/FunctionalEquations.lean`)**:
   `Papers.arxiv_1012_5538.exists_mul_pow_genFun_typo_ne`,
   `Papers.arxiv_1012_5538.exists_simsekPoly_div_ne_of_coeff_ne_zero`, and
   `Papers.arxiv_1012_5538.exists_simsekPoly_div_right_ne_of_coeff_ne_zero`.
4. **Sharp amended theorems (`Papers/arxiv_1012_5538/FunctionalEquations.lean`)**:
   `Papers.arxiv_1012_5538.pow_mul_simsekGenFun`, `Papers.arxiv_1012_5538.simsekGenFun_div_pow_sub`,
   `Papers.arxiv_1012_5538.simsekPoly_div_pow_sub`, and `Papers.arxiv_1012_5538.simsekPoly_div_pow_sub_right`.

### 7. Upper Summation Limit in Degree Elevation for $\mathcal{P}(x, a, b)$ (Eq. (2.23))

1. **Source location**: `main.tex`, Section 2.6, lines 955–957 (Eq. (2.23)):
   $$\mathcal{P}(x, a, b) = \sum_{k=0}^n \left(\frac{k}{n+1}c_{k-1}^n + \frac{n+1-k}{n+1}c_k^n\right)\mathbb{Y}_k^{n+1}(x; a, b, n+1).$$
2. **Mathematical explanation**: Elevating a degree-$n$ Bernstein polynomial to degree $n + 1$ involves all $n + 2$ basis functions $k = 0, \dots, n + 1$; stopping the sum at $k = n$ drops the $k = n + 1$ term $c_n^n \mathbb{Y}_{n+1}^{n+1}(x; a, b, n+1)$. At $a = 0, b = 1, n = 1, x = 1, c_0^1 = 0, c_1^1 = 1$, the left-hand side is $1$ while the truncated sum is $0$.
3. **Compiling counterexample (`Papers/arxiv_1012_5538/FunctionalEquations.lean`)**:
   `Papers.arxiv_1012_5538.exists_simsekPoly_degree_elevation_sum_range_ne`.
4. **Sharp amended theorem (`Papers/arxiv_1012_5538/FunctionalEquations.lean`)**:
   `Papers.arxiv_1012_5538.simsekPoly_degree_elevation`.

### 8. Generating Function and Weight in Section 3 Example 1 and Scaling in Example 2

1. **Source locations**: `main.tex`, Section 3, Example 1
   (lines 1071–1088) and Example 2 (lines 1090–1111).
2. **Mathematical explanation**:
   - **Example 1**: Uses $f_i(x, n; a, b) = \mathbb{Y}_i^n(x; a, b, n)$ (misprinted with exponents $k, n-k$), pairs it with the exponential degree generating function (Eq. (2.2)) rather than the polynomial generating function $A_t(x) = \left(\frac{b-x}{b-a} + t\frac{x-a}{b-a}\right)^n$ of Eq. (2.5), and chooses the weight $w_r(x) = \mathbb{Y}_r^n(x; a, b, n)$ rather than the Abel–Li / Jetter–Stöckler weight $w_r(x) = \frac{(n-r)!}{n!\,r!}(x - a)^r(b - x)^r$. At $a = 0, b = 1, n = 1, x = 1/2$, both the generating identity ($e \ne e^{1/2}$) and the pointwise orthogonality relation ($5/8 \ne 1/2$ for $i = j = 0$) fail under the stated weight.
   - **Example 2**: For $A_t(x) = \exp\!\left((t - 1)n\frac{x-a}{b-a}\right)$, differentiating $k$ times in $x$ brings down $\left(\frac{n(t-1)}{b-a}\right)^k$, so $\sum_{k=0}^\infty w_k \mathcal{D}^k A_t \mathcal{D}^k A_z = A_{tz}$ requires $w_k(x) = \frac{(x-a)^k (b-a)^k}{n^k k!} = \frac{(b-a)^{2k}\left(\frac{x-a}{b-a}\right)^k}{n^k k!}$, omitting $(b-a)^{2k}$ in the paper's expression $\frac{\left(\frac{x-a}{b-a}\right)^k}{n^k k!}$. Additionally, line 1108 prints $\mathcal{D}^k f_i \mathcal{D}^k f_i$ instead of $\mathcal{D}^k f_i \mathcal{D}^k f_j$. At $a = 0, b = 2, n = 1, x = 1, i = j = 0$, the unscaled weight sums to $e^{-7/8}$ instead of $f_0(1, 1; 0, 2) = e^{-1/2}$.
3. **Compiling counterexamples (`Papers/arxiv_1012_5538/PoissonAndAbelLi.lean`)**:
   `Papers.arxiv_1012_5538.exists_example1_simsekWeight_ne`,
   `Papers.arxiv_1012_5538.exists_example1_genFun_ne`, and
   `Papers.arxiv_1012_5538.exists_example2_unscaledWeight_ne`.
4. **Sharp amended theorems (`Papers/arxiv_1012_5538/PoissonAndAbelLi.lean`)**:
   `Papers.arxiv_1012_5538.abelLiWeightBernstein`, `Papers.arxiv_1012_5538.simsekBernstein_generating_abelLi_eq`,
   `Papers.arxiv_1012_5538.abelLi_pointwise_orthogonality_simsekBernstein`,
   `Papers.arxiv_1012_5538.abelLi_pointwise_orthogonality_simsekBernstein_of_le`,
   `Papers.arxiv_1012_5538.abelLiWeightSzasz`, `Papers.arxiv_1012_5538.szaszMirakjanGenFun_abelLi_eq`,
   `Papers.arxiv_1012_5538.abelLi_pointwise_orthogonality_szaszMirakjan`, and
   `Papers.arxiv_1012_5538.abelLi_pointwise_orthogonality_szaszMirakjan_zero_one`.

## Source & Attribution

- **Title**: *Generating functions for the Bernstein polynomials: A unified approach to deriving identities for the Bernstein basis functions*
- **Author(s)**: Yilmaz Simsek
- **Source**: [https://arxiv.org/abs/1012.5538](https://arxiv.org/abs/1012.5538) (staged version: `arXiv:1012.5538v1`, 2010-12-21)
- **Copyright**: Copyright © 2010 Yilmaz Simsek (retained by the original author under CC BY 3.0).
- **Source Paper License**: [Creative Commons Attribution 3.0 Unported (CC BY 3.0)](https://creativecommons.org/licenses/by/3.0/) ([legal code](https://creativecommons.org/licenses/by/3.0/legalcode))
- **Disclaimer of Warranties and Limitation of Liability**: The original preprint is provided under CC BY 3.0 subject to its disclaimer of warranties and limitation of liability (Sections 5–6 of [CC BY 3.0](https://creativecommons.org/licenses/by/3.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_1012_5538.lean` and `Papers/arxiv_1012_5538/**/*.lean`) and accompanying `README.md` are a modified, adapted work generated autonomously by AI from the source preprint: informal definitions, equations, and theorems were translated into Lean 4 declarations with machine-checked proofs (and statement discrepancies recorded in `## Formalization Notes`). Original paper source files are not redistributed here. Nothing in this formalization implies endorsement by, or affiliation with, the original author or copyright holder.

## Canonical Carriers

Built directly on `Mathlib` (`bernsteinPolynomial`, `Ring.choose`, `Nat.multinomial`, `FormalMultilinearSeries`, `HasFPowerSeriesAt`, `iteratedDeriv`, `ProbabilityTheory.binomial`, `ProbabilityTheory.poissonMeasure`, `ProbabilityTheory.tendsto_choose_mul_pow_of_tendsto_mul_atTop`) and `PaperLib.Analysis.Polynomial.Bernstein` (`Polynomial.bernsteinInt`, `Polynomial.intervalBernstein`).

## Module Architecture

| Module | Scope |
|:--- |:--- |
| `Papers/arxiv_1012_5538.lean` | Umbrella module re-exporting all sections of the formalization. |
| `Papers/arxiv_1012_5538/Defs.lean` | Definition 1 series `simsekGenFun`, Taylor-coefficient definition `simsekBernstein`, closed forms (Theorem 1, Eq. (2.2)), negative binomial repair (Eq. (2.1)), univariate/bivariate generating identities (Eqs. (2.5)–(2.6)), `PaperLib` bridges, nonnegativity, symmetry, corner values, alternating sum, and `simsekPoly`. |
| `Papers/arxiv_1012_5538/FunctionalEquations.lean` | Multiplicative convolution (`simsekGenFun_mul_simsekGenFun`, Theorem 2), affine subdivision repair (Eq. (2.13), Theorem 3) and `[0, 1]` subdivision (Eq. (2.14)), multiplication and division by powers (Eqs. (2.16)–(2.22)), and degree elevation (Eq. (2.23)). |
| `Papers/arxiv_1012_5538/DerivativesAndRecurrence.lean` | Higher-order spatial derivatives of `simsekGenFun` (Theorem 4) and `simsekBernstein` (Theorem 5), binomial derivative remark (Remark 10), first derivatives (Corollary 1), higher-order `t`-derivatives (Theorem 6), degree-splitting convolution (Theorem 7), and two-term recurrence relations (Corollary 2, Eq. (2.15)). |
| `Papers/arxiv_1012_5538/PoissonAndAbelLi.lean` | Binomial PMF bridge (Eq. (3.1)), first moment and variance, Poisson limit (Eq. (3.2)), finite-support and analytic Abel–Li pointwise orthogonality (Proposition 1), and sharp pointwise orthogonality for generalized Bernstein (Example 1) and Szasz–Mirakjan (Example 2) basis functions. |

## Source-to-Lean Correspondence

| Source item (`main.tex`) | Module | Lean declaration(s) |
|:--- |:--- |:--- |
| Sec. 1, Def. 1 (Eq. (1.1), lines 125–146): series $f_{\mathbb{Y}, k}(x, t; a, b, m)$ and $\mathbb{Y}_k^n(x; a, b, m)$ | `Defs.lean` | `Papers.arxiv_1012_5538.simsekGenFun`, `Papers.arxiv_1012_5538.simsekGenFun_natCast_eq_tsum`, `Papers.arxiv_1012_5538.simsekBernstein`, `Papers.arxiv_1012_5538.hasSum_simsekGenFun` |
| Sec. 2.1 (Eq. (2.1), line 200): negative binomial expansion | `Defs.lean` | `Papers.arxiv_1012_5538.exists_negBinomial_typo_ne`, `Papers.arxiv_1012_5538.hasSum_negBinomial_div_pow` |
| Sec. 2.1 (Eq. (2.2), line 221 & Remark 1, lines 226–239): closed-form generating function | `Defs.lean` | `Papers.arxiv_1012_5538.simsekGenFun_eq_closedForm`, `Papers.arxiv_1012_5538.simsekGenFun_eq_closedForm_of_mem_Icc`, `Papers.arxiv_1012_5538.simsekGenFun_zero_one` |
| Sec. 2.1, Theorem 1 (Eq. (2.3)) & Remarks 2–4 (Eq. (2.4), lines 250–329): closed form and interval Bernstein bridges | `Defs.lean` | `Papers.arxiv_1012_5538.simsekBernstein_eq`, `Papers.arxiv_1012_5538.simsekBernstein_eq_of_lt`, `Papers.arxiv_1012_5538.simsekBernstein_eq_eval`, `Papers.arxiv_1012_5538.simsekBernstein_eq_zpow_mul_bernsteinInt`, `Papers.arxiv_1012_5538.simsekBernstein_eq_intervalBernstein`, `Papers.arxiv_1012_5538.simsekBernstein_zero_one_eq_bernsteinPolynomial` |
| Sec. 2.1 (Eq. (2.5), Remark 5 / Eq. (2.6), lines 331–400): polynomial, exponential, and bivariate generating functions | `Defs.lean` | `Papers.arxiv_1012_5538.hasSum_sum_simsekBernstein_mul_pow`, `Papers.arxiv_1012_5538.sum_simsekBernstein_mul_pow`, `Papers.arxiv_1012_5538.sum_bernsteinPolynomial_mul_pow`, `Papers.arxiv_1012_5538.sum_bernsteinPolynomial_mul_exp`, `Papers.arxiv_1012_5538.exists_bernsteinPolynomial_mul_exp_typo_ne`, `Papers.arxiv_1012_5538.bivariateBernstein`, `Papers.arxiv_1012_5538.sum_bivariateBernstein_mul_pow`, `Papers.arxiv_1012_5538.sum_bivariateBernstein_mul_exp` |
| Sec. 2.1 (Eqs. (2.7)–(2.11), Remark 6, Eq. (2.12), Remark 7, lines 405–484): nonnegativity, symmetry, corner values, alternating sum, $\mathcal{P}(x, a, b, m)$ | `Defs.lean` | `Papers.arxiv_1012_5538.simsekBernstein_nonneg`, `Papers.arxiv_1012_5538.simsekBernstein_symm`, `Papers.arxiv_1012_5538.simsekBernstein_int_symm`, `Papers.arxiv_1012_5538.exists_simsekBernstein_left_ne_one`, `Papers.arxiv_1012_5538.exists_simsekBernstein_right_ne_one`, `Papers.arxiv_1012_5538.simsekBernstein_left`, `Papers.arxiv_1012_5538.simsekBernstein_right`, `Papers.arxiv_1012_5538.simsekBernstein_left_eq_ite`, `Papers.arxiv_1012_5538.simsekBernstein_right_eq_ite`, `Papers.arxiv_1012_5538.sum_neg_one_pow_mul_simsekBernstein`, `Papers.arxiv_1012_5538.simsekPoly`, `Papers.arxiv_1012_5538.simsekPoly_zero_one` |
| Sec. 2.1, functional eq. & Theorem 2 (lines 488–558): multiplicative convolution | `FunctionalEquations.lean` | `Papers.arxiv_1012_5538.simsekGenFun_mul_simsekGenFun`, `Papers.arxiv_1012_5538.simsekBernstein_add_eq_sum`, `Papers.arxiv_1012_5538.bernsteinPolynomial_add_eq_sum` |
| Sec. 2.2 (Eq. (2.13), Theorem 3, Remarks 8–9 / Eq. (2.14), lines 573–631): subdivision | `FunctionalEquations.lean` | `Papers.arxiv_1012_5538.exists_subdivision_genFun_ne`, `Papers.arxiv_1012_5538.exists_subdivision_theorem3_ne`, `Papers.arxiv_1012_5538.simsekGenFun_affineSubdiv`, `Papers.arxiv_1012_5538.simsekBernstein_affineSubdiv`, `Papers.arxiv_1012_5538.bernsteinPolynomial_eval_mul`, `Papers.arxiv_1012_5538.bernsteinPolynomial_eval_one_sub_mul_add`, `Papers.arxiv_1012_5538.bernsteinPolynomial_eval_convex_comb` |
| Sec. 2.3, Theorems 4–5, Remark 10, Corollary 1, Remarks 11–12 (lines 633–747): spatial derivatives | `DerivativesAndRecurrence.lean` | `Papers.arxiv_1012_5538.iteratedDeriv_x_simsekGenFun`, `Papers.arxiv_1012_5538.iteratedDeriv_simsekBernstein_eval`, `Papers.arxiv_1012_5538.iteratedDeriv_simsekBernstein`, `Papers.arxiv_1012_5538.iteratedDeriv_bernsteinPolynomial_multinomial`, `Papers.arxiv_1012_5538.exists_iteratedDeriv_bernsteinPolynomial_typo_ne`, `Papers.arxiv_1012_5538.iteratedDeriv_bernsteinPolynomial_choose`, `Papers.arxiv_1012_5538.deriv_simsekBernstein_eval`, `Papers.arxiv_1012_5538.deriv_simsekBernstein`, `Papers.arxiv_1012_5538.deriv_intervalBernstein`, `Papers.arxiv_1012_5538.deriv_eval_bernsteinPolynomial` |
| Sec. 2.4, Theorems 6–7, Remark 13, Corollary 2 (Eq. (2.15)), Remarks 14–15 (lines 748–840): $t$-derivatives and recurrences | `DerivativesAndRecurrence.lean` | `Papers.arxiv_1012_5538.iteratedDeriv_t_simsekGenFun`, `Papers.arxiv_1012_5538.simsekBernstein_eq_sum_recur_eval`, `Papers.arxiv_1012_5538.simsekBernstein_eq_sum_recur`, `Papers.arxiv_1012_5538.eval_bernsteinPolynomial_eq_sum_recur`, `Papers.arxiv_1012_5538.simsekBernstein_recurrence`, `Papers.arxiv_1012_5538.simsekGenFun_recurrence_pde`, `Papers.arxiv_1012_5538.eval_bernsteinPolynomial_recurrence` |
| Sec. 2.5 (Eqs. (2.16)–(2.22), Remark 16, lines 841–936): power multiplication and division | `FunctionalEquations.lean` | `Papers.arxiv_1012_5538.exists_mul_pow_genFun_typo_ne`, `Papers.arxiv_1012_5538.pow_mul_simsekGenFun`, `Papers.arxiv_1012_5538.pow_div_sub_mul_simsekBernstein`, `Papers.arxiv_1012_5538.div_sub_mul_simsekBernstein`, `Papers.arxiv_1012_5538.X_mul_eval_bernsteinPolynomial`, `Papers.arxiv_1012_5538.pow_sub_div_mul_simsekBernstein`, `Papers.arxiv_1012_5538.sub_div_mul_simsekBernstein`, `Papers.arxiv_1012_5538.pow_div_sub_mul_simsekPoly`, `Papers.arxiv_1012_5538.pow_sub_div_mul_simsekPoly`, `Papers.arxiv_1012_5538.simsekGenFun_div_pow_sub`, `Papers.arxiv_1012_5538.simsekBernstein_div_pow_sub`, `Papers.arxiv_1012_5538.simsekBernstein_div_pow_sub_right`, `Papers.arxiv_1012_5538.exists_simsekPoly_div_ne_of_coeff_ne_zero`, `Papers.arxiv_1012_5538.exists_simsekPoly_div_right_ne_of_coeff_ne_zero`, `Papers.arxiv_1012_5538.simsekPoly_div_pow_sub`, `Papers.arxiv_1012_5538.simsekPoly_div_pow_sub_right` |
| Sec. 2.6 (Eq. (2.23), Remark 17, lines 937–968): degree elevation | `FunctionalEquations.lean` | `Papers.arxiv_1012_5538.simsekBernstein_degree_elevation`, `Papers.arxiv_1012_5538.exists_simsekPoly_degree_elevation_sum_range_ne`, `Papers.arxiv_1012_5538.simsekPoly_degree_elevation` |
| Sec. 3 (Eq. (3.1), Remark 18, Eq. (3.2), lines 985–1036): binomial PMF, mean, variance, Poisson limit | `PoissonAndAbelLi.lean` | `Papers.arxiv_1012_5538.simsekBernstein_eq_binomial_real_singleton`, `Papers.arxiv_1012_5538.sum_simsekBernstein_eq_one`, `Papers.arxiv_1012_5538.sum_mul_simsekBernstein`, `Papers.arxiv_1012_5538.variance_simsekBernstein`, `Papers.arxiv_1012_5538.tendsto_simsekBernstein_poisson`, `Papers.arxiv_1012_5538.tendsto_simsekBernstein_poissonMeasure` |
| Sec. 3, Proposition 1 (lines 1041–1058): Abel–Li pointwise orthogonality | `PoissonAndAbelLi.lean` | `Papers.arxiv_1012_5538.abelLi_orthogonality_of_finite`, `Papers.arxiv_1012_5538.abelLi_orthogonality_of_analytic` |
| Sec. 3, Example 1 (lines 1071–1088): Bernstein pointwise orthogonality | `PoissonAndAbelLi.lean` | `Papers.arxiv_1012_5538.exists_example1_simsekWeight_ne`, `Papers.arxiv_1012_5538.exists_example1_genFun_ne`, `Papers.arxiv_1012_5538.abelLiWeightBernstein`, `Papers.arxiv_1012_5538.simsekBernstein_generating_abelLi_eq`, `Papers.arxiv_1012_5538.abelLi_pointwise_orthogonality_simsekBernstein`, `Papers.arxiv_1012_5538.abelLi_pointwise_orthogonality_simsekBernstein_of_le` |
| Sec. 3, Example 2 & Remark 19 (lines 1090–1117): generalized Szasz–Mirakjan basis functions | `PoissonAndAbelLi.lean` | `Papers.arxiv_1012_5538.szaszMirakjanBasis`, `Papers.arxiv_1012_5538.szaszMirakjanGenFun`, `Papers.arxiv_1012_5538.hasSum_szaszMirakjanGenFun`, `Papers.arxiv_1012_5538.exists_example2_unscaledWeight_ne`, `Papers.arxiv_1012_5538.abelLiWeightSzasz`, `Papers.arxiv_1012_5538.szaszMirakjanGenFun_abelLi_eq`, `Papers.arxiv_1012_5538.abelLi_pointwise_orthogonality_szaszMirakjan`, `Papers.arxiv_1012_5538.abelLi_pointwise_orthogonality_szaszMirakjan_zero_one` |
