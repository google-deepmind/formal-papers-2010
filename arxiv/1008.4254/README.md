# Norm Inequalities for Vector Functions (`arXiv:1008.4254v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Barkat A. Bhayo, Vladimir Božin, David Kalaj, and Matti Vuorinen, *Norm inequalities for vector functions* (`arXiv:1008.4254v3`). All public declarations live in `namespace Papers.arxiv_1008_4254`.

## Formalization Notes

All citations below refer to the compiled LaTeX source `main.tex` of Barkat A. Bhayo, Vladimir Božin, David Kalaj, and Matti Vuorinen, *Norm inequalities for vector functions*, `arXiv:1008.4254v3` (2010-08-25).

### 1. Domain of $t$ in Section 2, Lemma 2.6(1) (lines 329–333, `arXiv:1008.4254v3`)

- **Compiled statement (`arXiv:1008.4254v3`)**: Lemma 2.6(1) states that for a fixed $t > 0$, the function
  $$f(K) = \frac{K - \log(1 / t)}{t^{2 / K} (K + \log(1 / t))}$$
  is monotone increasing in $K > 1$.
- **Note**: The derivative calculation on line 345 obtains
  $$f'(K) = \frac{2 t^{-2 / K} (\log(1 / t))^3}{K^2 (K + \log(1 / t))^2}$$
  and concludes $f'(K) > 0$, which holds when $\log(1 / t) > 0$, i.e., $t \in (0, 1)$ (the regime used throughout Section 2, in particular at $t_0 = \frac{e - 1}{e + 1} \in (0, 1)$). For $t > 1$, $(\log(1 / t))^3 < 0$; in particular, at $t = e > 0$, the denominator $e^{2 / K} (K + \log(1 / e)) = e^{2 / K} (K - 1)$ is strictly positive for every $K \in (1, \infty)$, and $f(4) = \frac{5}{3 e^{1 / 2}} < \frac{3}{e} = f(2)$, so $f$ is not monotone increasing on $(1, \infty)$.
- **Counterexample in Lean**: `Papers.arxiv_1008_4254.logShiftQuotient_exp_one_denom_pos`, `Papers.arxiv_1008_4254.logShiftQuotient_exp_one_four_lt_two`, and `Papers.arxiv_1008_4254.not_monotoneOn_logShiftQuotient_exp_one` (`Papers/arxiv_1008_4254/HyperbolicDistortion.lean`).
- **Amended statements**: Strict monotonicity on $(1, \infty)$ holds for all $t \in (0, 1)$ (`Papers.arxiv_1008_4254.strictMonoOn_logShiftQuotient`), non-strict monotonicity holds for all $t \in (0, 1]$ (`Papers.arxiv_1008_4254.monotoneOn_logShiftQuotient`), and at $t = t_0$ the image of $(1, \infty)$ is $(m_1, 1)$ (`Papers.arxiv_1008_4254.image_logShiftQuotient_tanhHalf_Ioi`).

### 2. Scalar Factor Condition in Section 4, Definition 4.1(2) (lines 613–622, `arXiv:1008.4254v3`)

- **Compiled statement (`arXiv:1008.4254v3`)**: While the Abstract (lines 78–80) defines radial functions using a continuous scalar factor $g : (0, \infty) \to (0, \infty)$ with $x \mapsto g(\lvert x \rvert) x$, Section 4, Definition 4.1 requires $g : (0, \infty) \to (0, \infty)$ itself to be a homeomorphism and lists $\mathcal{A}_{a,b}$ for all $a, b > 0$ as Example (2).
- **Note**: On any nontrivial real normed space ($n \ge 1$), the identity $f(x) = g(\lvert x \rvert) x$ on $\mathbb{R}^n \setminus \{0\}$ uniquely forces $g(t) = t^{a - 1}$ for $0 < t \le 1$ and $g(t) = t^{b - 1}$ for $t > 1$. Although the radial norm profile $t \mapsto t g(t)$ is a strictly increasing homeomorphism of $(0, \infty)$ onto $(0, \infty)$ — so $\mathcal{A}_{a,b}$ extends to a genuine homeomorphism of $\overline{\mathbb{R}}^n$ with continuous positive factor $g$ for all $a, b > 0$ — the scalar factor $g$ itself is a homeomorphism of $(0, \infty)$ onto $(0, \infty)$ if and only if $(a - 1)(b - 1) > 0$. When $(a - 1)(b - 1) < 0$ (for example $(a, b) = (1 / 2, 2)$, the flagship parameters $(p, 1 / p)$ at $p = 1 / 2$), $g(1 / 4) = 2 = g(2)$ is non-injective and $g((0, \infty)) = [1, \infty) \neq (0, \infty)$; when $a = 1$ or $b = 1$, $g$ is constant on $(0, 1]$ or $[1, \infty)$.
- **Counterexample in Lean**: `Papers.arxiv_1008_4254.not_isStrictRadialHomeomorph_onePointRadialTwoExpHomeomorph_half_two` on `EuclideanSpace ℝ (Fin 2)` (`Papers/arxiv_1008_4254/RadialQuotient.lean`).
- **Amended statements**: `Papers.arxiv_1008_4254.isRadialHomeomorph_onePointRadialTwoExpHomeomorph` establishes the continuous-factor radial homeomorphism property on `OnePoint E` for all $a, b > 0$, and `Papers.arxiv_1008_4254.isStrictRadialHomeomorph_onePointRadialTwoExpHomeomorph_iff` proves the exact equivalence `IsStrictRadialHomeomorph ↔ 0 < (a - 1) * (b - 1)` on any nontrivial proper real normed space.

### 3. Column Labels in Section 5.2 Sample Tables 1, 2, and 5 (lines 974–1028 and 1114–1135, `arXiv:1008.4254v3`)

- **Compiled statement (`arXiv:1008.4254v3`)**: Section 5.2 establishes by numerical examples in $\mathbb{C}$ that at $p = 0.5$ each of the four upper bounds $K, D, B, M$ can be strictly smaller than the minimum of the other three (Tables 1–4), and that at $p = -0.6$ on $\mathbb{R}^n \setminus \mathbb{B}^n$ each of $M$, Eq. (4.9), and $D$ can be strictly smaller than the minimum of the other two (Tables 5–7).
- **Note**: All seven qualitative mutual non-dominance assertions of Section 5.2 hold at the stated parameters $p = 0.5$ and $p = -0.6$. In the printed Mathematica sample tables, however:
  - In Table 1 (claiming $K < \min\{B, D, M\}$ at $p = 0.5$), the numerical columns labeled `D` and `K` are transposed: at row 1 ($x_1 = -2 - 2.65i$, $y_1 = 2.65 - 2.65i$), $D \approx 2.6591 < B \approx 3.0496 < M \approx 3.6030 < K \approx 143.4290$.
  - In Table 2 (claiming $D < \min\{B, K, M\}$ at $p = 0.5$), the numerical columns labeled `B` and `D` are transposed: at row 1 ($x_1 = 0.80 - 0.50i$, $y_1 = -1.80 + 1.45i$), $B \approx 2.5495 < M \approx 3.2066 < D \approx 3.6968 < K \approx 45.3884$.
  - In Table 5 (claiming $M < \min\{\text{(4.9)}, D\}$ at $p = -0.6$ on $\mathbb{C} \setminus \mathbb{B}^2$, where Eq. (4.9) is the first bound in Corollary 4.8), row 2 has $\lvert y_2 \rvert = \lvert -0.70 - 0.60i \rvert = \sqrt{0.85} < 1$, and at row 1 ($x_1 = 2.25 + 2.45i$, $y_1 = -0.01 + 2.95i$) the $p < 0$ branch of Theorem 1.2 gives $M \approx 0.9453 > \text{(4.9)} \approx 0.5547 > D \approx 0.5013$.
- **Counterexamples in Lean**: `Papers.arxiv_1008_4254.not_kalajRadialBound_lt_min_at_sample_pair_one`, `Papers.arxiv_1008_4254.not_dragomirBound_lt_min_at_sample_pair_two`, and `Papers.arxiv_1008_4254.not_maligrandaBound_lt_min_at_ext_sample_pair_one` (`Papers/arxiv_1008_4254/BoundComparisons.lean`).
- **Amended witnesses**: All seven strict optimality claims at $p = 1 / 2$ and $p = -3 / 5$ are proved unconditionally on genuine complex points (and lifted to $\mathbb{R}^n$ for all $n \ge 2$) in `Papers.arxiv_1008_4254.exists_kalajRadialBound_lt_min_complex`, `Papers.arxiv_1008_4254.exists_dragomirBound_lt_min_complex`, `Papers.arxiv_1008_4254.exists_bystromBound_lt_min_complex`, `Papers.arxiv_1008_4254.exists_maligrandaBound_lt_min_complex`, `Papers.arxiv_1008_4254.exists_maligrandaBound_lt_min_ext_complex`, `Papers.arxiv_1008_4254.exists_inversionHolderBound_lt_min_ext_complex`, and `Papers.arxiv_1008_4254.exists_dragomirBound_lt_min_ext_complex` (`Papers/arxiv_1008_4254/BoundComparisons.lean`).

## Source & Attribution

- **Title**: *Norm inequalities for vector functions*
- **Authors**: Barkat A. Bhayo, Vladimir Božin, David Kalaj, and Matti Vuorinen
- **Copyright**: Copyright © 2010 Barkat A. Bhayo, Vladimir Božin, David Kalaj, and Matti Vuorinen, retained under the Creative Commons Attribution 3.0 Unported License.
- **Source**: https://arxiv.org/abs/1008.4254 (`arXiv:1008.4254v3`, submitted 2010-08-25; staged LaTeX source `main.tex`).
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (`CC BY 3.0`), https://creativecommons.org/licenses/by/3.0/ (full legal code: https://creativecommons.org/licenses/by/3.0/legalcode).
- **Disclaimer of Warranties**: The original paper is provided without warranties of any kind, as set forth in Sections 5 and 6 of the CC BY 3.0 legal code (https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv-1008.4254.lean` and `Papers/arxiv-1008.4254/*.lean`) and companion documentation (`README.md`) are an AI-generated formalization adapted from `arXiv:1008.4254v3`, translating the paper's definitions, statements, and proofs into machine-checked Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All compiled definitions, lemmas, corollaries, theorems, remarks, and bound-comparison results in `main.tex` (up to `\end{document}` on line 1371) are formalized with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero custom or external axioms:

1. **$p$-Angular Distance and Classical Norm Bounds (Section 1)**:
   - Maligranda's $p$-angular distance $\alpha_p(x, y) = \lVert \lVert x \rVert^{p-1} x - \lVert y \rVert^{p-1} y \rVert$ (Eq. (1.1)), its metric structure on $E \setminus \{0\}$ for $p \neq 0$, and the inner-product chordal angle identity $\alpha_0(x, y) = 2 \sin(\omega / 2)$.
   - Maligranda's piecewise upper bound (Theorem 1.2), Dragomir's piecewise refinement (Theorem 1.3) on arbitrary real normed spaces, and Byström's $(0, 1)$-Hölder inequality $\alpha_p(x, y) \le 2^{1-p} \lVert x - y \rVert^p$ with antipodal equality at $x = -y$ on real inner product spaces (Theorem 1.4).
   - Two-exponent radial power homeomorphisms $\mathcal{A}_{a,b}$ (Eq. (1.5), `Papers.arxiv_1008_4254.radialTwoExp`), global $a$-Hölder continuity on the closed unit ball for $a \in (0, 1)$, and exact radial-ray distortion supremum $C(a, b) = \frac{2}{3^a - 1}$ with $\lim_{a \to 1} C(a, b) = 1$ (Theorem 1.6) and majorization of $\alpha_p$ by $\mathcal{A}_{p, 1/p}$ (Theorem 1.7, Eqs. (1.8)–(1.9)).
2. **Special Functions and Hyperbolic Distortion (Section 2)**:
   - Legendre's complete elliptic integral $\mathcal{K}(r)$, the decreasing Grötzsch homeomorphism $\mu : (0, 1) \simeq_t (0, \infty)$ (Eq. (2.2)), and the Hersch–Pfluger distortion function $\varphi_K(r) = \mu^{-1}(\mu(r) / K)$ (`TauCeti.Real.legendreK`).
   - Monotonicity and image theorems for elementary logarithmic, power, and inverse-hyperbolic quotients (Lemmas 2.3, 2.5, 2.6, 2.7, 2.9, 2.16 and Corollaries 2.4, 2.11).
   - Curvature-$(-1)$ Poincaré ball distortion $\rho(0, \mathcal{A}_{1/K, K}(z)) \le K \max\{\rho(0, z), \rho(0, z)^{1/K}\}$ (Theorem 2.13, Eq. (2.14)), $K^{9/10}$ sharpness at $\lVert z \rVert = t_0 = \frac{e - 1}{e + 1}$ (Remark 2.15), and the sharp $c_3(K)$ bound for $p_K(r) = 1 / \cosh(\mathrm{arcosh}(1 / r) / K)$ with $\lim_{K \to 1} c_3(K) = 1$ (Theorem 2.18).
3. **Distance-Ratio Metric Quasiinvariance (Section 3)**:
   - Frontier-distance identification with `Papers.arxiv_1008_4254.boundaryDist` on open proper subsets of real normed spaces, logarithmic punctured-ball distortion (Lemma 3.1, Eq. (3.2)), and quasiinvariance of $j_D$ on $D = E \setminus \{0\}$ under $\mathcal{A}_{1/K, K}$ (Corollary 3.3).
4. **Radial Homeomorphisms on $\overline{\mathbb{R}}^n$, Sphere Inversions, and Exterior Power Bounds (Section 4)**:
   - Radial homeomorphisms on the one-point compactification `OnePoint E` (Definition 4.1, Remark 4.2), unit-sphere and general sphere inversions (`EuclideanGeometry.inversion`), sharp $[1, 3]$ radial-ray comparison for inversion (Lemma 4.3 / Eq. (4.4) and Lemma 4.5), exterior power bounds and spherical-inversion corollaries (Lemmas 4.6, 4.7 and Corollary 4.8 / Eqs. (4.9)–(4.11)), trigonometric/power auxiliary inequalities (Lemma 4.12 and Lemma 4.13 / Eq. (4.14)), and the complete proof of Theorem 1.6.
5. **Majorization and Mutual Non-Dominance of Upper Bounds (Section 5)**:
   - Complete proof of Theorem 1.7 and all seven mutual non-dominance theorems comparing $M, D, B, K$ at $p = 1 / 2$ on $\mathbb{C} \setminus \{0\}$ (and $\mathbb{R}^n \setminus \{0\}$, $n \ge 2$) and comparing $M$, Eq. (4.9), and $D$ at $p = -3 / 5$ on $\mathbb{C} \setminus \mathbb{B}^2$ (and $\mathbb{R}^n \setminus \mathbb{B}^2$, $n \ge 2$).

## Module Mapping

| Paper Section | Source Lines (`main.tex`) | Lean Module(s) |
|:--- |:--- |:--- |
| Section 1 (Eq. (1.1), Theorems 1.2–1.4) | Lines 94–153 | `Papers.arxiv_1008_4254.AngularDistance`, `Papers.arxiv_1008_4254.DistanceRatio` |
| Definitions of $t_0$, $\mathcal{A}_{a,b}$, $Q$, $C$, $d_s$, $j_s$, $\rho$, Remark 4.2 | Lines 156–183, 471–479, 582–587, 626–642 | `Papers.arxiv_1008_4254.Defs` |
| Section 2 (Eq. (2.2), Lemma 2.3, Corollary 2.4) | Lines 233–301 | `Papers.arxiv_1008_4254.Preliminaries` |
| Section 2 (Lemmas 2.5–2.16, Corollary 2.11, Theorems 2.13 & 2.18, Remark 2.15) | Lines 304–548 | `Papers.arxiv_1008_4254.HyperbolicDistortion` |
| Section 3 (Lemma 3.1, Corollary 3.3) & Section 4 (Lemmas 4.6–4.7, Corollary 4.8) | Lines 552–600, 689–766 | `Papers.arxiv_1008_4254.DistanceRatio` |
| Section 4 (Def. 4.1, Lemmas 4.3, 4.5, 4.12, 4.13) & Theorem 1.6 | Lines 174–182, 612–683, 771–895 | `Papers.arxiv_1008_4254.RadialQuotient` |
| Section 5 (Theorem 1.7, Tables 1–7 bound comparisons) | Lines 194–211, 898–1213 | `Papers.arxiv_1008_4254.BoundComparisons`, `Papers.arxiv_1008_4254.MainTheorem` |

See `## Formalization Notes` above for notes on three minor statement and sample-table discrepancies.
