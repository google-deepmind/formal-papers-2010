# Sphere-Foliated Minimal and Constant Mean Curvature Hypersurfaces in Product Spaces (`arXiv:1002.3897v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Keomkyo Seo, *Sphere-foliated minimal and constant mean curvature hypersurfaces in product spaces* (`arXiv:1002.3897v1`, 2010), on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.

## Scope

- Every compiled definition, lemma, equation, remark, and main theorem of `arXiv:1002.3897v1` (Sections 1–3) is formalized and proved unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external axioms or `sorry`.
- Instead of invoking the Aleksandrov reflection principle to align moving sphere centers onto a fixed vertical 2-plane prior to computing the mean curvature equation, the formalization computes the normalized divergence directly for arbitrary smooth moving centers `(c(t), k(t), r(t))` on `TauCeti.UpperHalfSpace E × ℝ` and extracts `r r' - k k' = 0` and `c' = 0` simultaneously via rational circle parametrization and complex-root evaluation.
- Equation `(3.2)` (Section 3 of `arXiv:1002.3897v1`) contains sign and coefficient typos in the cubic polynomial inside `[...]^2`; the repaired identity is proved in `MainTheorems.lean`, a genuine-carrier counterexample on a spacelike rotational CMC hypersurface is proved in `LorentzianWitness.lean`, and the details are recorded in [Formalization Notes](#formalization-notes). Theorem 3.1 itself holds as stated.

## Module Map

| Module | Contents |
| --- | --- |
| [`Papers/arxiv-1002.3897.lean`](Papers/arxiv_1002_3897/) | Umbrella re-export of all paper modules |
| [`Defs.lean`](Papers/arxiv_1002_3897/Defs.lean) | Horizontal hyperplanes, horizontal sphere foliations (`IsHorizontallySphereFoliated`), rotational symmetry (`IsRotationallySymmetric`), Lemma 2.2 (`lemma_center`), smooth local recovery of `(c, k, r)`, and Riemannian level-set mean curvature equation `(1.1)` |
| [`LorentzianDefs.lean`](Papers/arxiv_1002_3897/LorentzianDefs.lean) | Lorentzian product metric `ds² - dt²` (`lorentzProductMetric`), spacelike hypersurfaces (`IsSpacelikeHypersurface`), unit timelike normals (`IsUnitTimelikeNormalAt`), intrinsic Lorentzian mean curvature (`lorentzianMeanCurvature`), equation `(3.1)`, automatic timelikeness of level-set gradients, and normal sign invariance |
| [`ProductDivergence.lean`](Papers/arxiv_1002_3897/ProductDivergence.lean) | Unified moving-center coordinate gradient, squared-norm, and normalized divergence identities (`sphereDivergencePoly`) for both Riemannian (`ε = +1`, extending equation `(2.2)`) and Lorentzian (`ε = -1`, repairing equation `(3.2)`) metrics |
| [`PolynomialRigidity.lean`](Papers/arxiv_1002_3897/PolynomialRigidity.lean) | Complex-root extraction `r r' - k k' = 0 ∧ c' = 0` on positive-radius spheres (`eq_zero_of_meanCurvature_poly_on_sphere`), hyperbolic center height derivative (`(3.3)`–`(3.4)`), and local-to-global constancy on preconnected manifolds |
| [`MainTheorems.lean`](Papers/arxiv_1002_3897/MainTheorems.lean) | Theorem 2.1 (`riemannian_sphere_foliated_isRotationallySymmetric`), Section 2 Remark (`no_nonrotational_minimal_sphere_foliated` and `n = 2` algebraic sharpness), repaired zero-center equation `(3.2)`, and Theorem 3.1 (`lorentzian_sphere_foliated_isRotationallySymmetric`) |
| [`RiemannianWitness.lean`](Papers/arxiv_1002_3897/RiemannianWitness.lean) | Unit-speed vertical hyperbolic cylinder in `ℍ² × ℝ` (`H = -5/6 ≠ 0`) verifying joint non-vacuity of Theorem 2.1 |
| [`LorentzianWitness.lean`](Papers/arxiv_1002_3897/LorentzianWitness.lean) | Explicit spacelike rotational CMC hypersurface in `ℍ² ×₁ ℝ` (`H = -3/8 ≠ 0`) verifying joint non-vacuity of Theorem 3.1 and disproving printed equation `(3.2)` |

Supporting paper-independent hyperbolic sphere geometry (`hyperbolicDist`, `hyperbolicSphere`, `euclideanUpperSphere`, Stahl's Euclidean–hyperbolic sphere dictionary, smooth parameter recovery, and point-stabilizer transitivity on hyperbolic spheres) lives in `PaperLib/Geometry/Hyperbolic/MetricSphere.lean` and `PaperLib/Geometry/Hyperbolic/SphereIsotropy.lean`.

## Key Results

| Paper Reference (`arXiv:1002.3897v1`) | Lean Declaration (`Papers.arxiv_1002_3897.*`) |
| --- | --- |
| Equation `(1.1)` | `mul_riemannianMeanCurvature_eq_neg_divergence` |
| Theorem 2.1 | `riemannian_sphere_foliated_isRotationallySymmetric` |
| Lemma 2.2 | `lemma_center` |
| Equation `(2.2)` | `riemannian_normalized_divergence_sphereLevelFunction_zero_center` |
| Section 2 Remark (`n ≥ 3` minimal nonexistence) | `no_nonrotational_minimal_sphere_foliated` |
| Equation `(3.1)` | `mul_lorentzianMeanCurvature_eq_neg_divVec` |
| Equation `(3.2)` (repaired) | `lorentzian_normalized_divergence_sphereLevelFunction_zero_center` |
| Equation `(3.2)` counterexample | `printedLorentzianEq32_false_on_lorentzianCMCHypersurface` |
| Equations `(3.3)`–`(3.4)` (`dK/dt = 0`) | `hasDerivAt_hyperbolicCenterHeight` |
| Theorem 3.1 (Lorentzian classification) | `lorentzian_sphere_foliated_isRotationallySymmetric` |

## Source & Attribution

- **Title**: *Sphere-foliated minimal and constant mean curvature hypersurfaces in product spaces*
- **Author(s)**: Keomkyo Seo
- **Copyright**: Copyright © 2010 Keomkyo Seo (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1002.3897 (`arXiv:1002.3897v1`); arXiv math.DG (2010)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

This section records statement discrepancies and local typos identified during formalization of Keomkyo Seo, *Sphere-foliated minimal and constant mean curvature hypersurfaces in product spaces* (`arXiv:1002.3897v1`).

### 1. Sign and Coefficient Typos in Equation `(3.2)`

- **Location**: `arXiv:1002.3897v1`, Section 3, equation `(3.2)`.
- **Printed statement**: For a zero-center spacelike sphere-foliated hypersurface $M = \{f = 0\}$ in the Lorentzian product $\mathbb{H}^n \times_1 \mathbb{R}$ with $f(x_1, \dots, x_n, t) = \sum_{i=1}^{n-1} x_i^2 + (x_n - k(t))^2 - r(t)^2$ and mean curvature $H$, equation `(3.2)` prints:
  $$n^2 H^2 \{-x_n^2 r^2 + (k' x_n + r r' - k k')^2\}^3 = \bigl[\{2 r r' k' - (n - 2) k k'^2 - (n - 1) k r^2 + r^2 k''\} x_n^3 + \{(k'^2 + r'^2 - r r'' + k k'') r^2 - 2(n - 1) k k' r r' + 2(n - 2) k'^2 k^2\} x_n^2 - k(n - 2)(r r' - k k')^2 x_n\bigr]^2.$$
- **Why it is false**: Under the Lorentzian metric $ds^2 = x_n^{-2} \sum_{i=1}^n dx_i^2 - dt^2$, the normalized divergence identity $S_L^3 \mathrm{div}_L(\nabla^L f / |\nabla^L f|)$ with $S_L = \sqrt{-x_n^2 r^2 + (k' x_n + r r' - k k')^2}$ is
  $$S_L^3 \mathrm{div}_L\!\left(\frac{\nabla^L f}{|\nabla^L f|}\right) = \{2 r r' k' + (n - 2) k k'^2 - (n - 1) k r^2 - r^2 k''\} x_n^3 + \{(k'^2 + r'^2 - r r'' + k k'') r^2 + 2(n - 3) k k' r r' - 2(n - 2) k'^2 k^2\} x_n^2 + k(n - 2)(r r' - k k')^2 x_n.$$
  Comparing with the printed right-hand side inside $[\cdots]^2$:
  1. In the $x_n^3$ coefficient, $-(n - 2) k k'^2 + r^2 k''$ has the opposite sign from the true $+(n - 2) k k'^2 - r^2 k''$.
  2. In the $x_n^2$ coefficient, $-2(n - 1) k k' r r' + 2(n - 2) k'^2 k^2$ differs from the true $+2(n - 3) k k' r r' - 2(n - 2) k'^2 k^2$.
  3. In the $x_n$ coefficient, $-k(n - 2)(r r' - k k')^2$ has the opposite sign from $+k(n - 2)(r r' - k k')^2$ relative to the $2 r r' k'$ and $-(n - 1) k r^2$ terms, altering cross-terms upon squaring.
- **Formalized counterexample**: `Papers.arxiv_1002_3897.printedLorentzianEq32_false_on_lorentzianCMCHypersurface` in `Papers/arxiv-1002.3897/LorentzianWitness.lean` evaluates both sides on the explicit spacelike rotational CMC hypersurface `lorentzianCMCHypersurface` in $\mathbb{H}^2 \times_1 \mathbb{R}$ ($n = 2$, $c = 0$, $H = -3/8 \neq 0$, $k(t) = \cosh R(t)$, $r(t) = \sinh R(t)$ with $t'(R) = (3\cosh R + 5)/(5\cosh R + 3) \in (0, 1)$). At $p_0 = (0, 0)$ ($R = 1$, $x_n = \cosh 1$), every standing and local assumption of Section 3 holds, $S_L^3 \mathrm{div}_L(Z) = \tfrac{3}{4} S_L^3 > 0$, while the printed polynomial equals $\tfrac{3}{4} S_L^3 + 2 r^2 k'' x_n^3 > \tfrac{3}{4} S_L^3 > 0$ (since $k'' > 0$), so their squares are strictly unequal.
- **Repaired statement and impact**: The exact identity is proved in `Papers.arxiv_1002_3897.lorentzian_normalized_divergence_sphereLevelFunction_zero_center` (`Papers/arxiv-1002.3897/MainTheorems.lean`) and, for general moving centers $c(t)$, in `Papers.arxiv_1002_3897.lorentzian_normalized_divergence_sphereLevelFunction` (`Papers/arxiv-1002.3897/ProductDivergence.lean`). **Theorem 3.1 remains true**: the $x_n^0$ term $n^2 H^2 (r r' - k k')^6 = 0$ (when $H \neq 0$) and the $x_n^2$ term $k^2 (n - 2)^2 (r r' - k k')^4 = 0$ (when $H = 0, n \geq 3$) are unaffected by these typos.
