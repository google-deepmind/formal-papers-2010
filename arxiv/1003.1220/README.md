# Timelike Bertrand Curves in Semi-Euclidean Space

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Soley Ersoy and Murat Tosun, *Timelike Bertrand Curves in Semi-Euclidean Space*, `arXiv:1003.1220v1`.

## Source & Attribution

- **Title**: *Timelike Bertrand Curves in Semi-Euclidean Space*
- **Author(s)**: Soley Ersoy, Murat Tosun
- **Copyright**: Copyright © 2010 Soley Ersoy, Murat Tosun (retained under CC BY 3.0).
- **Source**: [https://arxiv.org/abs/1003.1220](https://arxiv.org/abs/1003.1220) (`arXiv:1003.1220v1`, submitted 5 March 2010; published in *International Journal of Mathematics and Statistics* 14 (2013), no. 2, 78–89)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (`CC BY 3.0`) — [https://creativecommons.org/licenses/by/3.0/](https://creativecommons.org/licenses/by/3.0/) (legal code: [https://creativecommons.org/licenses/by/3.0/legalcode](https://creativecommons.org/licenses/by/3.0/legalcode))
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see [https://creativecommons.org/licenses/by/3.0/legalcode](https://creativecommons.org/licenses/by/3.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_1003_1220.lean` and `Papers/arxiv_1003_1220/*.lean`) together with `README.md` are an AI-generated mathematical formalization adapted from the source preprint `arXiv:1003.1220v1`, including formal refinements of two statement discrepancies documented in `## Formalization Notes`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

The notes below record two statement discrepancies encountered while formalizing Soley Ersoy and Murat Tosun, *Timelike Bertrand Curves in Semi-Euclidean Space*, `arXiv:1003.1220v1` ([https://arxiv.org/abs/1003.1220](https://arxiv.org/abs/1003.1220)). In each case, the Lean 4 modules include both compiling global $C^\infty$ counterexamples on genuine carriers satisfying all standing assumptions of the paper and the corresponding sharp characterization theorems.

---

### 1. Theorem 3.2 — Causal-Norm Inequality and Non-Vanishing First Mate Curvature in $\mathbb{E}_1^3$

- **Source location (`arXiv:1003.1220v1`)**: `main.tex`, Section 3, Theorem 3.2, lines 172–178 (cited from Balgetir, Bektaş, and Ergüt, *Hadronic J.* 27 (2004), 229–236):
  > *"In $\mathbb{E}_1^3$, a $C^\infty$-special timelike Frenet curve with first and second curvatures $k_1$ and $k_2$ is a timelike Bertrand curve if and only if there exist a linear relation $a k_1 + b k_2 = 1$ for all $s \in L$, where $a, b$ are nonzero constant real numbers."*

- **Mathematical analysis**:
  In three-dimensional Minkowski space $\mathbb{E}_1^3$ with metric signature $(-1, +1, +1)$ and Frenet equations $\mathbf{t}' = k_1 \mathbf{n}_1$, $\mathbf{n}_1' = k_1 \mathbf{t} + k_2 \mathbf{n}_2$, $\mathbf{n}_2' = -k_2 \mathbf{n}_1$, any candidate Bertrand mate $\bar{\mathbf{c}}(\varphi(s)) = \mathbf{c}(s) + \alpha \mathbf{n}_1(s)$ along $a k_1(s) + b k_2(s) = 1$ (with constant normal offset $\alpha = -a \ne 0$) has $s$-derivative
  $$\frac{d}{ds}\bar{\mathbf{c}}(\varphi(s)) = (1 - a k_1(s))\,\mathbf{t}(s) - a k_2(s)\,\mathbf{n}_2(s) = k_2(s)\bigl(b\,\mathbf{t}(s) - a\,\mathbf{n}_2(s)\bigr).$$
  Because $g(\mathbf{t}, \mathbf{t}) = -1$ and $g(\mathbf{n}_2, \mathbf{n}_2) = +1$, the squared semi-Euclidean causal norm of this velocity vector is
  $$g\!\left(\frac{d}{ds}\bar{\mathbf{c}}(\varphi(s)),\, \frac{d}{ds}\bar{\mathbf{c}}(\varphi(s))\right) = -(b^2 - a^2)\,k_2(s)^2.$$
  Furthermore, when $|a| < |b|$, unit-speed normalization (with constant sign $\varepsilon = \mathrm{sgn}(k_2) \in \{\pm 1\}$ on the connected domain $L$ so that $\varphi'(s) = \varepsilon \sqrt{b^2 - a^2}\,k_2(s) > 0$) yields the exact mate curvatures
  $$\bar{k}_1(\varphi(s)) = \frac{b k_1(s) + a k_2(s)}{(b^2 - a^2)\,k_2(s)}, \qquad \bar{k}_2(\varphi(s)) = \frac{\varepsilon}{(b^2 - a^2)\,k_2(s)},$$
  so $\bar{k}_2(\varphi(s))$ is inversely proportional to $|k_2(s)|$ (and hence nowhere vanishing whenever $k_2(s) \ne 0$), while $\bar{k}_1(\varphi(s))$ vanishes precisely where $b k_1(s) + a k_2(s) = 0$. Consequently, for the reverse implication ($\Leftarrow$) to yield a $C^\infty$-special *timelike* Frenet mate $\bar{C}$ with nowhere-vanishing curvatures on $L$, two additional conditions on $(a, b)$ are both necessary and sufficient:
  1. $|a| < |b|$ (otherwise $-(b^2 - a^2) k_2(s)^2 \ge 0$, so every constant-offset candidate mate along $\mathbf{n}_1$ is lightlike when $|a| = |b|$ or spacelike when $|b| < |a|$, corresponding to a hyperbolic boost angle between timelike tangents $\mathbf{t}$ and $\bar{\mathbf{t}}$ satisfying $|\tanh \theta_0| = |a/b| < 1$); and
  2. $b k_1(s) + a k_2(s) \ne 0$ for all $s \in L$ (otherwise the first curvature $\bar{k}_1(\varphi(s_0))$ of the timelike offset curve vanishes at $s_0$, violating the standing non-vanishing curvature requirement of a $C^\infty$-special Frenet curve).

- **Verified Lean 4 counterexamples (`Papers/arxiv_1003_1220/BertrandImpossibility.lean`)**:
  - `Papers.arxiv_1003_1220.counterexample_bertrand31_spacelike_offset`: constructs a global $C^\infty$-special timelike Frenet curve on $\mathbb{R}$ in $\mathbb{E}_1^3$ with $k_1(s) = 2 + \sin s > 0$ and $k_2(s) = -3 - 2\sin s < 0$ satisfying $2 k_1(s) + 1 \cdot k_2(s) = 1$ ($a = 2 \ne 0$, $b = 1 \ne 0$, $|b| < |a|$), and proves `¬ IsTimelikeBertrandCurve31 C`.
  - `Papers.arxiv_1003_1220.counterexample_bertrand31_inflection`: constructs a global $C^\infty$-special timelike Frenet curve on $\mathbb{R}$ in $\mathbb{E}_1^3$ with $k_1(s) = -\frac{1}{3} + \frac{1}{6}\sin s < 0$ and $k_2(s) = \frac{1 - k_1(s)}{2} > 0$ satisfying $1 \cdot k_1(s) + 2 k_2(s) = 1$ ($a = 1 \ne 0$, $b = 2 \ne 0$, $|a| < |b|$), where $b k_1(0) + a k_2(0) = 2(-\frac{1}{3}) + 1(\frac{2}{3}) = 0$, and proves `¬ IsTimelikeBertrandCurve31 C`.

- **Sharp characterization (`Papers/arxiv_1003_1220/BertrandImpossibility.lean`)**:
  - `Papers.arxiv_1003_1220.exists_linear_relation_of_isTimelikeBertrandCurve31` (necessity) and `Papers.arxiv_1003_1220.isTimelikeBertrandCurve31_iff` (equivalence): proves that `IsTimelikeBertrandCurve31 C` holds if and only if there exist $a, b \in \mathbb{R}$ with $a \ne 0$, $|a| < |b|$, $\forall s \in C.\mathrm{domain},\; a k_1(s) + b k_2(s) = 1$, and $\forall s \in C.\mathrm{domain},\; b k_1(s) + a k_2(s) \ne 0$.

---

### 2. Theorem 4.1 — Parallel-Offset Branch in Necessity and Hyperbolic Range Bounds $|\gamma| > 1$, $|\delta| > 1$ in Sufficiency

- **Source location (`arXiv:1003.1220v1`)**: `main.tex`, Section 4, Definition 4.1 (lines 316–342) and Theorem 4.1 (statement at lines 347–362; necessity step at lines 495–506; sufficiency steps at lines 738–739 and 793–794):
  > *"Let $C$ be a $C^\infty$-special timelike Frenet curve with non-zero curvatures $k_1$, $k_2$, and $k_3$ in $\mathbb{E}_2^4$. Then $C$ is a timelike $(1,3)$-Bertrand curve if and only if there exist the constant real numbers $\alpha, \beta, \gamma, \delta$ satisfying*
  > *i.) $\alpha k_2(s) - \beta k_3(s) \ne 0$,*
  > *ii.) $\gamma(\alpha k_2(s) - \beta k_3(s)) - \alpha k_1(s) = 1$,*
  > *iii.) $\delta k_3(s) = -\gamma k_1(s) + k_2(s)$,*
  > *iv.) $(\gamma^2 + 1) k_1(s) k_2(s) - \gamma(k_1^2(s) + k_2^2(s) - k_3^2(s)) \ne 0$*
  > *for all $s \in L$."*

- **Mathematical analysis**:
  Two subtle boundary phenomena arise between Definition 4.1 and the proof of Theorem 4.1:
  1. **Parallel-offset branch in necessity (`main.tex` lines 495–506)**:
     Writing $\bar{\mathbf{t}}(\varphi(s)) = \cosh \tau_0\,\mathbf{t}(s) + \sinh \tau_0\,\mathbf{n}_2(s)$ in the orthogonal complement $\mathrm{span}\{\mathbf{t}, \mathbf{n}_2\}$ of $\mathrm{span}\{\mathbf{n}_1, \mathbf{n}_3\}$, lines 495–506 consider $\sinh \tau_0 = 0$: differentiating $\bar{\mathbf{t}}(\varphi(s)) = \pm \mathbf{t}(s)$ gives $\bar{\mathbf{n}}_1(\varphi(s)) = \pm \mathbf{n}_1(s)$, and the text concludes *"According to Theorem 3.3, this is a contradiction. Thus, only the case of $\sinh \tau_0 \ne 0$ must be considered."*
     However, Theorem 3.3 assumes that the offset $\bar{\mathbf{c}}(\varphi(s)) - \mathbf{c}(s)$ lies in the $1$-normal line $\mathbb{R}\mathbf{n}_1(s)$ ($\beta = 0$). In Definition 4.1, the offset is $\alpha \mathbf{n}_1(s) + \beta \mathbf{n}_3(s)$ in the $(1,3)$-normal plane: when $\alpha \ne 0$, $\beta \ne 0$, $\alpha k_2(s) - \beta k_3(s) = 0$, and $1 + \alpha k_1(s) \ne 0$ on $L$, the offset curve $\bar{\mathbf{c}}(\varphi(s)) = \mathbf{c}(s) + \alpha \mathbf{n}_1(s) + \beta \mathbf{n}_3(s)$ has velocity $(1 + \alpha k_1(s))\mathbf{t}(s)$, Frenet frame $(\varepsilon \mathbf{t}, \mathbf{n}_1, \varepsilon \mathbf{n}_2, \mathbf{n}_3)$ (with $\varepsilon = \mathrm{sgn}(1 + \alpha k_1) \in \{\pm 1\}$), nowhere-vanishing curvatures $\bar{k}_i = k_i / (1 + \alpha k_1)$, and identical affine $(1,3)$-normal planes $\mathbf{c}(s) + \mathrm{span}\{\mathbf{n}_1(s), \mathbf{n}_3(s)\} = \bar{\mathbf{c}}(\varphi(s)) + \mathrm{span}\{\bar{\mathbf{n}}_1(\varphi(s)), \bar{\mathbf{n}}_3(\varphi(s))\}$, while violating relation `i.)` ($\alpha k_2 - \beta k_3 = 0$) for the parallel-offset constants $(\alpha, \beta)$. Moreover, a general parallel-offset curve with non-constant $k_1$ can still satisfy `i.)` and `ii.)` in isolation for other constants (for instance, $k_1(s) = 3 + \sin s$, $k_2(s) = k_3(s) = 1$ with $\alpha' = 0$, $\beta' = -\frac{1}{2}$, $\gamma' = 2$), yet fails the joint system `ii.)`+`iii.)` (since `iii.)` forces $\gamma' = 0$ when $k_2, k_3$ are constant, reducing `ii.)` to $-\alpha' k_1(s) = 1$); when $k_2$ and $k_3$ are proportional to $k_1$, it fails `ii.)` alone.
  2. **Hyperbolic cotangent bounds $|\gamma| > 1$ and $|\delta| > 1$ in sufficiency (`main.tex` lines 738–739 and 793–794)**:
     In necessity (when $\sinh \tau_0 \ne 0$ and $\sinh \eta_0 \ne 0$), the proof defines $\gamma = \coth \tau_0$ and $\delta = \coth \eta_0$, which automatically satisfy $|\gamma| > 1$ and $|\delta| > 1$. In sufficiency, lines 738–739 and 793–794 explicitly invoke $\gamma \in (-\infty, -1) \cup (1, \infty)$ and $\delta \in (-\infty, -1) \cup (1, \infty)$ in order to form $\sqrt{\gamma^2 - 1}$ in Equations (4.18)–(4.19) and $\sqrt{\delta^2 - 1}$ for $\bar{k}_1(\varphi(s))$ in Equation (4.20), even though the theorem statement (lines 351–352) quantifies over arbitrary real constants $\alpha, \beta, \gamma, \delta \in \mathbb{R}$. When $|\gamma| \le 1$, the candidate mate velocity $(\alpha k_2 - \beta k_3)(\gamma \mathbf{t} + \mathbf{n}_2)$ has squared causal norm $(1 - \gamma^2)(\alpha k_2 - \beta k_3)^2 \ge 0$ (spacelike or lightlike rather than timelike); when $|\gamma| > 1$ but $|\delta| \le 1$, the $s$-derivative $\frac{d}{ds}\bar{\mathbf{t}}(\varphi(s))$ in $\mathrm{span}\{\mathbf{n}_1, \mathbf{n}_3\}$ has squared causal norm $(1 - \delta^2) k_3^2 / (\gamma^2 - 1) \ge 0$, so $\bar{\mathbf{n}}_1$ cannot have the required timelike signature $-1$ of $\mathbb{E}_2^4$.

- **Verified Lean 4 counterexamples (`Papers/arxiv_1003_1220/OneThreeBertrand.lean`)**:
  - `Papers.arxiv_1003_1220.counterexample_oneThreeBertrand_necessity`: constructs a global $C^\infty$-special timelike Frenet curve on $\mathbb{R}$ in $\mathbb{E}_2^4$ with $k_1(s) = 3 + \sin s$, $k_2(s) = 2(3 + \sin s)$, $k_3(s) = 3(3 + \sin s)$, proves `IsOneThreeBertrandCurve C` (via parallel offset $\alpha = 3, \beta = 2$), and proves `¬ ∃ α β γ δ : ℝ, OneThreeCurvatureRelations C α β γ δ`.
  - `Papers.arxiv_1003_1220.counterexample_oneThreeBertrand_sufficiency_gamma`: constructs a global $C^\infty$-special timelike Frenet curve on $\mathbb{R}$ in $\mathbb{E}_2^4$ with $k_1(s) = 3 + \sin s$, $k_2(s) = 2 + \frac{13}{2} k_1(s)$, $k_3(s) = 1 + 3 k_1(s)$ satisfying `OneThreeCurvatureRelations C 4 6 (1 / 2) 2` (with $1 < |\delta| = 2$ and $|\gamma| = \frac{1}{2} < 1$), and proves `¬ IsOneThreeBertrandCurve C`.
  - `Papers.arxiv_1003_1220.counterexample_oneThreeBertrand_sufficiency_delta`: constructs a global $C^\infty$-special timelike Frenet curve on $\mathbb{R}$ in $\mathbb{E}_2^4$ with $k_1(s) = 3 + \sin s$, $k_2(s) = \frac{1}{2} + \frac{7}{2} k_1(s)$, $k_3(s) = 1 + 3 k_1(s)$ satisfying `OneThreeCurvatureRelations C (-1) (-1) 2 (1 / 2)` (with $1 < |\gamma| = 2$ and $|\delta| = \frac{1}{2} < 1$), and proves `¬ IsOneThreeBertrandCurve C`.

- **Sharp characterizations (`Papers/arxiv_1003_1220/OneThreeBertrand.lean`)**:
  - `Papers.arxiv_1003_1220.isNonParallelOneThreeBertrandCurve_iff`: under non-parallel tangents (`IsNonParallelOneThreeBertrandCurve C`, i.e., $\bar{\mathbf{t}}(\varphi(s)) \notin \mathbb{R}\mathbf{t}(s)$), $C$ is a timelike $(1,3)$-Bertrand curve if and only if there exist $\alpha, \beta, \gamma, \delta \in \mathbb{R}$ with $1 < |\gamma|$, $1 < |\delta|$, and `OneThreeCurvatureRelations C α β γ δ` (`i.)`–`iv.)`).
  - `Papers.arxiv_1003_1220.isOneThreeBertrandCurve_iff`: without restricting tangent parallelism (`IsOneThreeBertrandCurve C`), $C$ is a timelike $(1,3)$-Bertrand curve if and only if either (a) there exist $\alpha \ne 0$ and $\beta \ne 0$ with $\alpha k_2(s) - \beta k_3(s) = 0$ and $1 + \alpha k_1(s) \ne 0$ on $L$ (parallel-offset branch), or (b) there exist $\alpha, \beta, \gamma, \delta \in \mathbb{R}$ with $1 < |\gamma|$, $1 < |\delta|$, and `OneThreeCurvatureRelations C α β γ δ` (non-parallel hyperbolic branch).

## Mathematical Scope

All definitions, intermediate lemmas, theorems, closed-form examples, and sharpness counterexamples in `arXiv:1003.1220v1` are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero imported megatheorems and zero open-conjecture or conditional hypotheses.

Two statement discrepancies in `arXiv:1003.1220v1` — concerning the omitted causal-norm and non-inflection conditions in the cited characterization of timelike Bertrand curves in $\mathbb{E}_1^3$ (Theorem 3.2) and the overlooked parallel-offset branch and hyperbolic coth range bounds $|\gamma| > 1$, $|\delta| > 1$ in the characterization of timelike $(1,3)$-Bertrand curves in $\mathbb{E}_2^4$ (Theorem 4.1) — are resolved with global $C^\infty$ counterexamples and sharp equivalences; see `## Formalization Notes` for full mathematical details.

## Section-to-Module Mapping

| Paper Section (`arXiv:1003.1220v1`) | Lean 4 Module | Key Contents |
|:--- |:--- |:--- |
| §2 Preliminaries (Section 2, Equation (2.1)) | `Papers/arxiv_1003_1220/Preliminaries.lean` | Semi-Euclidean inner product $g = -dx_1^2 - dx_2^2 + dx_3^2 + dx_4^2$ and general signature $\mathbb{E}_\nu^m$, causal vector/curve classification (`causal_trichotomy`), tridiagonal Frenet system (`frenetMatrix`, `frenetDerivVec_e42_*`), $C^\infty$-special Frenet curve bundles (`SpecialFrenetCurve`, `SpecialTimelikePlanarCurve`, `SpecialTimelikeFrenetCurve31`, `SpecialTimelikeFrenetCurve42`), smooth inverse arc-length reparametrization (`smooth_reparam_inverse`), global $C^\infty$ Frenet ODE existence (`specialFrenetCurveOfCurvatures`), and the explicit closed-form helix `timelikeHelix42` in $\mathbb{E}_2^4$. |
| §3 Timelike Bertrand Curves in $\mathbb{E}_2^4$ (Section 3, Theorems 3.1–3.3, Definition 3.1, Result 3.1) | `Papers/arxiv_1003_1220/BertrandImpossibility.lean` | Affine `1`-normal lines (`oneNormalLine`), Bertrand mate predicates (`IsBertrandMateWith`, `IsBertrandCurve`, `IsTimelikeBertrandCurve42`), universal Bertrand existence in $\mathbb{E}_1^2$ (`isTimelikePlanarBertrandCurve`), sharp equivalence in $\mathbb{E}_1^3$ (`isTimelikeBertrandCurve31_iff`) with sharpness counterexamples, and impossibility of Bertrand curves in $\mathbb{E}_\nu^{n+1}$ for $n \ge 3$ (`not_isBertrandCurve_of_three_le`) and in $\mathbb{E}_2^4$ (`not_isTimelikeBertrandCurve42`). |
| §4 Timelike $(1,3)$-Bertrand Curves in $\mathbb{E}_2^4$ (Section 4, Definition 4.1, Equation (4.1), Theorem 4.1) | `Papers/arxiv_1003_1220/OneThreeBertrand.lean` | Affine Frenet $(1,3)$-normal planes (`oneThreeNormalPlane`), timelike $(1,3)$-Bertrand predicates (`IsOneThreeBertrandCurve`, `IsNonParallelOneThreeBertrandCurve`), constancy of offset coefficients (`constant_offsets_of_isOneThreeBertrandMateWith`), sharp non-parallel equivalence (`isNonParallelOneThreeBertrandCurve_iff`), complete two-branch equivalence (`isOneThreeBertrandCurve_iff`), intended-domain witnesses (`timelikeHelix42_isOneThreeBertrand_and_not_bertrand`, `exists_nonconstant_nonParallelOneThreeBertrandCurve`), and necessity/sufficiency counterexamples. |
| Umbrella export | `Papers/arxiv_1003_1220.lean` | Public re-export of `Preliminaries`, `BertrandImpossibility`, and `OneThreeBertrand`. |

## Summary of Main Formalized Results

1. **Semi-Euclidean Frenet calculus and global $C^\infty$ existence (`Preliminaries.lean`)**:
   - `Papers.arxiv_1003_1220.frenetDerivVec_e42_zero`..`three`: verifies the exact moving Frenet frame differential equations (Equation (2.1)) in $\mathbb{E}_2^4$ with causal signature $(-1, -1, +1, +1)$.
   - `Papers.arxiv_1003_1220.specialFrenetCurveOfCurvatures`: constructs a global $C^\infty$-special Frenet curve on $\mathbb{R}$ in $\mathbb{E}_\nu^{n+1}$ realizing any prescribed $C^\infty$ nowhere-vanishing curvature functions $k_1, \dots, k_n$ via Dyson-series integration of the metric-skew Frenet system.
2. **Classical timelike Bertrand curves and higher-dimensional obstruction (`BertrandImpossibility.lean`)**:
   - `Papers.arxiv_1003_1220.isTimelikePlanarBertrandCurve` (Theorem 3.1): every $C^\infty$-special timelike planar curve in $\mathbb{E}_1^2$ admits a distinct timelike Bertrand mate via parallel normal offset.
   - `Papers.arxiv_1003_1220.isTimelikeBertrandCurve31_iff` (Theorem 3.2): a $C^\infty$-special timelike Frenet curve in $\mathbb{E}_1^3$ is a timelike Bertrand curve if and only if there exist constants $a \ne 0$ and $b$ with $|a| < |b|$, $a k_1(s) + b k_2(s) = 1$, and $b k_1(s) + a k_2(s) \ne 0$ for all $s \in L$.
   - `Papers.arxiv_1003_1220.not_isTimelikeBertrandCurve42` (Theorem 3.3) and `Papers.arxiv_1003_1220.not_isBertrandCurve_of_three_le` (Result 3.1): no $C^\infty$-special Frenet curve in $\mathbb{E}_2^4$ — or more generally in $\mathbb{E}_\nu^{n+1}$ for any $n \ge 3$ and any index $\nu$ — admits a Bertrand mate.
3. **Timelike $(1,3)$-Bertrand curves in $\mathbb{E}_2^4$ (`OneThreeBertrand.lean`)**:
   - `Papers.arxiv_1003_1220.constant_offsets_of_isOneThreeBertrandMateWith` (Equation (4.1)): for any timelike $(1,3)$-Bertrand mate pair, the normal offset functions $\alpha(s), \beta(s)$ along $\mathbf{n}_1(s), \mathbf{n}_3(s)$ are constant on the connected domain $L$.
   - `Papers.arxiv_1003_1220.isNonParallelOneThreeBertrandCurve_iff` and `Papers.arxiv_1003_1220.isOneThreeBertrandCurve_iff` (Theorem 4.1): establishes both the sharp characterization of non-parallel timelike $(1,3)$-Bertrand curves (via $1 < |\gamma|$, $1 < |\delta|$, and relations `i.)`–`iv.)`) and the complete two-branch characterization of general timelike $(1,3)$-Bertrand curves (disjoining the parallel-offset branch $\alpha \ne 0$, $\beta \ne 0$, $\alpha k_2 - \beta k_3 = 0$, $1 + \alpha k_1 \ne 0$ with the non-parallel hyperbolic branch).
   - `Papers.arxiv_1003_1220.timelikeHelix42_isOneThreeBertrand_and_not_bertrand` and `Papers.arxiv_1003_1220.exists_nonconstant_nonParallelOneThreeBertrandCurve`: exhibits both an explicit closed-form trigonometric helix ($k_1 = 4$, $k_2 = \frac{35}{16}$, $k_3 = \frac{27}{16}$) and a non-constant-curvature global $C^\infty$ curve in $\mathbb{E}_2^4$ that are genuine non-parallel timelike $(1,3)$-Bertrand curves while admitting no classical Bertrand mate.
