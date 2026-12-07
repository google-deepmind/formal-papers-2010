# Construction a New Generating Function of Bernstein Type Polynomials

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yilmaz Simsek, *Construction a new generating function of Bernstein type
polynomials* (`arXiv:1010.3711v1`).

## Formalization Notes

The notes below record typographical and boundary discrepancies encountered while formalizing Yilmaz
Simsek, *Construction a new generating function of Bernstein type polynomials* (`arXiv:1010.3711v1`,
compiled source `main.tex`). Each statement discrepancy is
accompanied by a compiling Lean 4 counterexample satisfying the source assumptions and by the
amended theorem proved in this formalization.

---

### 1. Section 2 Corollary 1 (`main.tex:197–212`, `arXiv:1010.3711v1`): Missing $(1 - x)^{bs}$ factor and index shift

**Printed statement (`main.tex:197–212`).** For nonnegative integers $b, n, s$ with $n \ge bs$,
$$\binom{n}{bs}\mathfrak{S}_{n-bs}(bs; x) = \binom{n+bs}{n}\mathfrak{S}_n(bs; x).$$

**Discrepancy.** The two sides differ in degree in $(1 - x)$ and do not agree numerically. Taking
$b = s = 1$, $n = 2 \ge bs$, and $x = 1/2 \in [0, 1]$ gives
$$\binom{2}{1}\mathfrak{S}_1(1, 1/2) = 2 \cdot \frac{1}{2} = 1 \neq \frac{3}{2} = 3 \cdot \frac{1}{2} = \binom{3}{2}\mathfrak{S}_2(1, 1/2).$$

- **Compiling counterexample**: `Papers.arxiv_1010_3711.corollary_printed_counterexample` in
  `Papers/arxiv_1010_3711/GeneratingFunction.lean`.
- **Amended statements**: From Theorem 1, shifting $n$ by $bs$ introduces a factor $(1 - x)^{bs}$:
  - Forward shift (`simsekPoly_binomial_shift_add`, all $b, n, s \in \mathbb{N}$):
    $$\binom{n}{bs}\mathfrak{S}_{n+bs}(bs, x) = \binom{n+bs}{n}(1 - x)^{bs}\mathfrak{S}_n(bs, x).$$
  - Backward shift (`simsekPoly_binomial_shift_sub`, $n \ge bs$):
    $$\binom{n}{bs}(1 - x)^{bs}\mathfrak{S}_{n-bs}(bs, x) = \binom{n-bs}{bs}\mathfrak{S}_n(bs, x).$$

---

### 2. Notational dependence on $(b, s)$ and Section 3 Theorem 2, Eq. (3.1) (`main.tex:250–257`, `arXiv:1010.3711v1`)

**Printed statement (`main.tex:250–257`).** For $x \in [0, 1]$ and nonnegative integers $b, n, s$
with $n \ge bs$,
$$\frac{d}{dx}\mathfrak{S}_n(bs, x) = n\bigl(\mathfrak{S}_{n-1}(bs - 1, x) - \mathfrak{S}_n(bs, x)\bigr).$$

**Discrepancies.**
1. *Individual dependence on $(b, s)$*: Because $\mathfrak{S}_n(bs, x) = 2^{b(1-s)} \binom{n}{bs}
   x^{bs}(1 - x)^{n - bs}$, the prefactor $2^{b(1-s)}$ depends on the pair $(b, s)$ rather than on
   the product $bs$ alone; for example, $(b, s) = (2, 3)$ and $(3, 2)$ both have $bs = 6$ yet yield
   $\mathfrak{S}_6(2 \cdot 3, 1) = 2^{-4} \neq 2^{-3} = \mathfrak{S}_6(3 \cdot 2, 1)$
   (`simsekPoly_depends_on_pair_not_product`). In the paper's generating-function derivations of
   Theorems 2 and 3, the notation $\mathfrak{S}_{n-1}(bs - 1, x)$ shifts the Bernstein index
   $k = bs \mapsto k - 1$ while keeping the scaling factor $2^{b(1-s)}$ fixed; in Lean this is made
   explicit via `simsekPolyShift (n - 1) b s ((b : ℤ) * (s : ℤ) - 1) x`.
2. *Degree index on the second term*: In the displayed theorem statement (`main.tex:255`, Eq. (3.1)),
   the second term is printed as $\mathfrak{S}_n(bs, x)$ rather than $\mathfrak{S}_{n-1}(bs, x)$,
   whereas the paper's own proof (`main.tex:272`) and Remark 3 (`main.tex:295`) both use subscript
   $n - 1$. At $b = s = 1$, $n = 2$, $x = 1$, the derivative of $\mathfrak{S}_2(1, x) = 2x(1-x)$ is
   $-2$, while the printed right-hand side evaluates to $2(B_1(0, 1) - B_2(1, 1)) = 0$.

- **Compiling counterexamples**: `Papers.arxiv_1010_3711.theorem2_printed_counterexample` and
  `Papers.arxiv_1010_3711.simsekPoly_depends_on_pair_not_product` in
  `Papers/arxiv_1010_3711/Relations.lean`.
- **Formalized statement**: `hasDerivAt_simsekPoly` and `deriv_simsekPoly` in
  `Papers/arxiv_1010_3711/Relations.lean`:
  $$\frac{d}{dx}\mathfrak{S}_n(bs, x) = n\bigl(\mathfrak{S}_{n-1}^{(b,s)}(bs - 1, x) - \mathfrak{S}_{n-1}(bs, x)\bigr).$$

---

### 3. Section 3 Theorem 3, Eq. (3.2) (`main.tex:279–286`, `arXiv:1010.3711v1`): Fixed-scale index shift and $n = 0$ boundary

**Printed statement (`main.tex:279–286`).** For $x \in [0, 1]$ and nonnegative integers $b, n, s$
with $n \ge bs$,
$$\mathfrak{S}_n(bs, x) = x\mathfrak{S}_{n-1}(bs - 1, x) + (1 - x)\mathfrak{S}_{n-1}(bs, x).$$

**Discrepancies.**
1. *Fixed scaling factor on $\mathfrak{S}_{n-1}(bs - 1, x)$*: On the standing Section 2 domain
   $b, s \in \mathbb{Z}^+$ (`main.tex:147`), differentiating $\mathcal{F}(t, b, s : x)$ with respect
   to $t$ preserves the scaling factor $2^{b(1-s)}$ in $\mathfrak{S}_{n-1}(bs - 1, x)$. Reading
   $\mathfrak{S}_{n-1}(bs - 1, x)$ instead as an unshifted polynomial $\mathfrak{S}_1(1 \cdot 1, x)$
   at $b = 1$, $s = 2$, $n = 2 \ge bs$, $x = 1/2 \in [0, 1]$ drops $2^{1(1-2)} = 1/2$ and gives
   $\frac{1}{2} \cdot \frac{1}{2} + \frac{1}{2} \cdot 0 = \frac{1}{4} \neq
   \frac{1}{8} = \mathfrak{S}_2(2, 1/2)$.
2. *Boundary case $n = 0$ under $b, n, s \in \mathbb{N}$*: Under $b, s \in \mathbb{Z}^+$, the
   inequality $n \ge bs$ automatically implies $n \ge 1$ (`simsekPoly_recurrence_pos`). Relaxing
   $b, n, s$ to nonnegative integers as in the header of Theorem 3 admits $b = s = n = 0$, where
   under the canonical integer-degree zero-extension $\mathfrak{S}_{-1} = 0$ (`simsekPolyInt`) the
   left-hand side equals $\mathfrak{S}_0(0, x) = 1$ while the right-hand side vanishes ($1 \neq 0$)
   for every $x \in \mathbb{R}$.

- **Compiling counterexamples**: `Papers.arxiv_1010_3711.theorem3_unshifted_counterexample` and
  `Papers.arxiv_1010_3711.theorem3_zero_counterexample` in
  `Papers/arxiv_1010_3711/Relations.lean`.
- **Amended statements**: `simsekPoly_recurrence` (for $n \ge 1$) and `simsekPoly_recurrence_pos`
  (for $b \ge 1$, $s \ge 1$, $n \ge bs$) in `Papers/arxiv_1010_3711/Relations.lean`.

---

### 4. Section 3 Theorem 4, second part (`main.tex:317–326`, `arXiv:1010.3711v1`): Lower summation limit $j = bs + 1$

**Printed statement (`main.tex:317–326`).** For $n > bs$,
$$\sum_{j = bs + 1}^{n} \binom{n}{j} (-1)^{n-j} (1 - x)^{n-j} \mathfrak{S}_j(bs, x) = 0.$$

**Discrepancy.** Starting the sum at $j = bs + 1$ omits the nonvanishing $j = bs$ term from the
Cauchy product of $e^{-(1-x)t}$ and $\mathcal{F}(t, b, s : x)$. At $b = s = 1$, $n = 2 > 1$, and
$x = 1/2 \in [0, 1]$, the sum from $j = 2$ to $2$ equals $\mathfrak{S}_2(1, 1/2) = 1/2 \neq 0$.

- **Compiling counterexample**: `Papers.arxiv_1010_3711.theorem4_printed_counterexample` in
  `Papers/arxiv_1010_3711/Relations.lean`.
- **Formalized statement**: `sum_choose_alternating_simsekPoly_eq_zero` in
  `Papers/arxiv_1010_3711/Relations.lean` sums from $j = bs$ to $n$ (equivalently $j = 0$ to $n$,
  since $\mathfrak{S}_j(bs, x) = 0$ for $j < bs$).

---

### 5. Section 3 Contour Integral Formula (`main.tex:373–380`, `arXiv:1010.3711v1`): Variable names and extra $1/\Gamma(k+1)$ factor

**Printed display (`main.tex:376–377`).**
$$\mathfrak{S}_n(bs, x) = \frac{\Gamma(m+1)}{\Gamma(k+1)} \frac{1}{2\pi i} \int_{\mathcal{C}} \mathcal{F}(t, b, s : x)\frac{dz}{z^{m+1}}.$$

**Discrepancy.** The display mixes indices ($m$ for $n$) and integration variable ($t$ for $z$), and
includes an extraneous denominator $\Gamma(k+1)$ with $k = bs$. Because $\mathcal{F}(z, b, s : x)$
already contains $1/(bs)!$ in its definition, Cauchy's integral formula yields coefficient
$\Gamma(n + 1) = n!$ without dividing by $\Gamma(bs + 1)$. At $b = 1$, $s = 2$, $n = 2$ ($k = bs =
2$) and $x = 1$, $\mathfrak{S}_2(2, 1) = 1/2$, while dividing by $\Gamma(3) = 2$ gives $1/4$.

- **Compiling counterexample**: `Papers.arxiv_1010_3711.contour_printed_counterexample` in
  `Papers/arxiv_1010_3711/Relations.lean`.
- **Formalized statement**: `simsekPoly_eq_circleIntegral` in `Papers/arxiv_1010_3711/Relations.lean`:
  $$\mathfrak{S}_n(bs, x) = \Gamma(n + 1)\,\frac{1}{2\pi i} \oint_{|z| = R} \frac{\mathcal{F}(z, b, s : x)}{z^{n+1}}\,dz \qquad (R > 0).$$

---

### 6. Minor Editorial Notes (`arXiv:1010.3711v1`, Non-Blocking)

- **Unused parameter $y$**: Theorem 1 (`main.tex:169`) introduces $y \in [0, 1]$ and Section 5
  (`main.tex:534`) writes $\mathbb{B}_n(x, y)$, although $y$ does not appear in either formula.
- **Theorem 5 proof display (`main.tex:359, 367`)**: The statement of Theorem 5 (`main.tex:332–354`)
  holds verbatim (`simsekPoly_eq_sum_stirlingSecond_higherOrderBernoulli`), while the intermediate
  proof line `main.tex:359` prints an extra $(-1)^{bs}$ beside $(e^t - 1)^{bs}$ (instead of
  $(1 - e^t)^{bs}$) and `main.tex:367` prints $S(n, k)$ for $S(n, bs)$.
- **Section 4 Theorem 6 (`main.tex:417–433`)**: The Gamma-ratio formula
  Eq. (4.1) has removable singularities at $z = -n$ ($n \in \mathbb{N}$), and its proof
  (`main.tex:425–433`) explicitly evaluates $\mathfrak{B}(-n, bs; x)$ by taking the limit
  $z \to -n$ via the residues of $\Gamma$. In `Papers/arxiv_1010_3711/Interpolation.lean`, both the
  residue limit `tendsto_simsekInterpGamma_neg_nat` (for $x \neq 1$) and the exact evaluation of the
  entire analytic continuation `simsekInterp_neg_nat` (for all $x \in \mathbb{R}$, including
  $x \in [0, 1]$) are proved.
- **Section 5 cubic weights (`main.tex:474`)**: The prose writes $m_1 = 3t(1 - x)^2$,
  $m_2 = 3t^2(1 - x)$ with $t$ in place of $x$; `cubicBezierWeight_zero`–`cubicBezierWeight_three`
  formalize the intended cubic Bernstein weights in $x$.

## Source & Attribution

- **Title**: *Construction a new generating function of Bernstein type polynomials*
- **Author(s)**: Yilmaz Simsek
- **Copyright**: Copyright © 2010 Yilmaz Simsek (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1010.3711 (`arXiv:1010.3711v1`); DOI: https://doi.org/10.1016/j.amc.2011.01.074; Applied Mathematics and Computation 218 (2011) 1072-1076
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

All definitions, propositions, theorems, corollaries, and remarks across Sections 2–5 of
`arXiv:1010.3711v1` (`main.tex`) are formalized and proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside
`namespace Papers.arxiv_1010_3711`.

Where printed statements in `arXiv:1010.3711v1` contain typographical or boundary discrepancies
(Section 2 Corollary 1, the second term of Theorem 2 / Eq. (3.1), the $n = 0$ boundary and
fixed-scale shift of Theorem 3 / Eq. (3.2), the lower summation limit in the second part of
Theorem 4, and the extra factorial factor in the Section 3 contour integral formula), both
compiling counterexamples and proofs of the amended statements are included; see
`## Formalization Notes`.

## Module Structure

| Module | Paper Section | Main Contents |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_1010_3711/Defs.lean) | §§2, 4, 5 | Generating function $\mathcal{F}(t, b, s : x)$, formal series, $\mathfrak{S}_n(bs, x)$, index-shifted $\mathfrak{S}_n^{(b,s)}(k, x)$, integer-degree zero-extension $\mathfrak{S}_m^{(b,s)}(k, x)$, normalized basis $\mathfrak{g}_n$, operator $\mathbb{S}_n$, interpolation function $\mathfrak{B}(z, bs; x)$ and its entire continuation, Bézier curve definitions |
| [`GeneratingFunction.lean`](Papers/arxiv_1010_3711/GeneratingFunction.lean) | §2 | Explicit formula (Theorem 1), complex EGF series (Eq. (2.1)), $s = 1$ reduction to `bernsteinPolynomial` / `bernstein`, amended Corollary 1 and counterexample, partition of unity for $\mathfrak{g}_n$, operator $\mathbb{S}_n$ (Eq. (2.2)) agreement with `bernsteinApproximation`, and $\mathbb{S}_n(\mathrm{id})(x) = x$ |
| [`Relations.lean`](Papers/arxiv_1010_3711/Relations.lean) | §3 | Partial derivatives of $\mathcal{F}$ with respect to $x$ and $t$, derivative identity (Theorem 2, Eq. (3.1), repaired), recurrence relation (Theorem 3, Eq. (3.2)), classical $s = 1$ reductions (Remark 3), umbral alternating binomial sums (Theorem 4, repaired), Stirling / higher-order Bernoulli identity (Theorem 5), and Cauchy contour integral representation (repaired) |
| [`Interpolation.lean`](Papers/arxiv_1010_3711/Interpolation.lean) | §4 | Mellin transform convergence and evaluation of $\frac{1}{\Gamma(z)} \int_0^{\infty} t^{z-1} \mathcal{F}(-t, b, s : x)\,dt$, agreement with the Gamma-ratio formula (Definition 1, Eq. (4.1)), Beta-function expression and divergence as $x \to 1^-$ (Remark 4), Gamma residue at $-n$, and negative-integer interpolation $\mathfrak{B}(-n, bs; x) = \mathfrak{S}_n(bs, x)$ (Theorem 6) |
| [`Bezier.lean`](Papers/arxiv_1010_3711/Bezier.lean) | §5 | Four-point center of mass (`Finset.centerMass`), cubic Bézier blending weights, degree-$n$ Bézier curve (Eq. (5.1)), unified Bézier curve $\mathbb{B}_n$, endpoint interpolation, convex-hull membership on $[0, 1]$, and non-degenerate numerical sanity checks |

## Key Mathematical Results

All public declarations live in `namespace Papers.arxiv_1010_3711`:

- **Section 2 (`GeneratingFunction.lean`)**:
  - `hasSum_generatingFun`: $\sum_{n=0}^{\infty} \mathfrak{S}_n(bs, x) \frac{t^n}{n!} = \mathcal{F}(t, b, s : x)$ (Eq. (2.1)).
  - `simsekPoly_eq_zero_of_lt`, `simsekPoly_explicit`, `simsekPoly_explicit_pos`: vanishing for $n < bs$ and closed form $\mathfrak{S}_n(bs, x) = \binom{n}{bs}\frac{x^{bs}(1 - x)^{n - bs}}{2^{b(s-1)}}$ for $n \ge bs$ (Theorem 1).
  - `simsekPoly_s_one`, `simsekPoly_s_one_eq_bernstein`, `hasSum_generatingFun_s_one`: $s = 1$ recovery of classical Bernstein polynomials (Remarks 1).
  - `simsekPoly_binomial_shift_add`, `simsekPoly_binomial_shift_sub`, `corollary_printed_counterexample`: repaired forward/backward binomial-shift identities and counterexample to the printed Corollary 1.
  - `sum_simsekNormalizedBasis`, `simsekBernsteinOperator_eq_bernsteinApproximation`, `simsekBernsteinOperator_id`: partition of unity, identification with `bernsteinApproximation` (Eq. (2.2)), and $\mathbb{S}_n(\mathrm{id})(x) = x$.
- **Section 3 (`Relations.lean`)**:
  - `hasDerivAt_simsekPoly`, `deriv_simsekPoly`, `theorem2_printed_counterexample`, `simsekPoly_depends_on_pair_not_product`: derivative relation (Theorem 2, Eq. (3.1), repaired) and counterexamples.
  - `simsekPoly_recurrence`, `simsekPoly_recurrence_pos`, `theorem3_zero_counterexample`, `theorem3_unshifted_counterexample`: recurrence relation (Theorem 3, Eq. (3.2)) and boundary/notation counterexamples.
  - `bernstein_recurrence_of_s_one`, `bernstein_deriv_of_s_one`: classical Bernstein specializations (Remark 3).
  - `sum_choose_alternating_simsekPoly_eq`, `sum_choose_alternating_simsekPoly_eq_zero`, `theorem4_printed_counterexample`: alternating binomial identities (Theorem 4) and counterexample to the printed lower summation limit $j = bs + 1$.
  - `simsekPoly_eq_sum_stirlingSecond_higherOrderBernoulli`: expansion in terms of `Nat.stirlingSecond` and `higherOrderBernoulliFun` (Theorem 5).
  - `simsekPoly_eq_circleIntegral`, `contour_printed_counterexample`: Cauchy contour integral representation via `circleIntegral` and counterexample to the extraneous $1/\Gamma(bs+1)$ factor.
- **Section 4 (`Interpolation.lean`)**:
  - `mellinConvergent_generatingFun_neg`, `mellin_generatingFun_neg_eq_simsekInterpGamma`: convergence and exact evaluation of the Mellin transform defining $\mathfrak{B}(z, bs; x)$ for $\mathrm{Re}(z) > 0$, $x < 1$.
  - `simsekInterp_eq_simsekInterpGamma`, `differentiable_simsekInterp`: agreement with Definition 1 (Eq. (4.1)) and entire continuation in $z$.
  - `simsekInterpGamma_eq_betaIntegral`, `tendsto_norm_simsekInterpGamma_atTop_one`: Euler Beta-integral form and divergence as $x \to 1^-$ (Remark 4).
  - `tendsto_add_nat_mul_Gamma_neg_nat`, `tendsto_simsekInterpGamma_neg_nat`, `simsekInterp_neg_nat`, `simsekInterp_neg_nat_s_one`: Gamma residue formula and negative-integer interpolation $\mathfrak{B}(-n, bs; x) = \mathfrak{S}_n(bs, x)$ (Theorem 6).
- **Section 5 (`Bezier.lean`)**:
  - `centerMass_univ_fin4_eq_of_sum_eq_one`, `cubicBezierWeight_zero`–`cubicBezierWeight_three`, `sum_cubicBezierWeight`, `centerMass_cubicBezierWeight`: four-point center-of-mass (`Finset.centerMass`) interpretation of cubic Bézier curves.
  - `unifiedBezierCurve_eq_bezierCurve`, `cubicBezier_eq_unifiedBezierCurve`, `unifiedBezierCurve_zero`, `unifiedBezierCurve_one`, `unifiedBezierCurve_mem_convexHull`: degree-$n$ (Eq. (5.1)) and unified Bézier curves, endpoint interpolation, and convex-hull membership.
