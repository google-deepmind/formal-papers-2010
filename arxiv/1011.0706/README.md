# Uniform Model of Geometric Spaces (`arXiv:1011.0706v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

A complete Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) of Alexandru Popa's *Uniform Model of Geometric Spaces* (`arXiv:1011.0706v1`),
unifying all $3^n$ $n$-dimensional Cayley–Klein geometric spaces parameterized by characteristic
tuples $k = (k_1, \dots, k_n) \in \{-1, 0, 1\}^n$.

## Formalization Notes

The following minor notational and typographical discrepancies between the printed equations in
`main.tex` (`arXiv:1011.0706v1`) and the underlying Cayley–Klein
identities are documented and resolved in the Lean 4 formalization:

1. **Missing $p = 0$ factor in plane dot and cross products (`main.tex` lines 133 and 151,
   Equations (8) and (9))**:
   - *Printed statement*: Equation (8) indexes the product over $p = 1, \dots, m$ as
     $\prod_{p=1}^m K_{i_p} / K_p$, and Equation (9) indexes $\prod_{p=1}^m K_{i_p} K_{j_p} / K_p^2$,
     omitting the $p = 0$ factor $K_{i_0} / K_0 = K_{i_0}$ (respectively $K_{i_0} K_{j_0} / K_0^2$).
   - *Formalized statement*: `planeWeight`, `planeDot`, `planeCrossWeight`, and `planeCrossSq` in
     `Papers/arxiv_1011_0706/PlaneFrames.lean` include the $p = 0$ factor (`p : Fin (m + 1)`), so
     that `planeDot k X X = 1` holds for all plane frames (`IsPlaneFrame.planeDot_self_eq_one` in
     `PlaneInvariance.lean`), `planeDot` and `planeCrossSq` are invariant under all generalized
     orthogonal transformations (`IsGeneralizedOrthogonal.planeDot_mul`,
     `IsGeneralizedOrthogonal.planeCrossSq_mul`), and $m = 0$ specializes identically to `vecDot`
     and `vecCrossSq`.
   - *Counterexample*: For a boosted line frame in the hyperbolic plane $k = (-1, 1)$, the printed
     $p = 1 \dots m$ product fails self-normalization and transformation invariance
     (`printedPlaneDot_firstCols_hyperbolicBoost1_ne_one`,
     `printedPlaneDot_hyperbolicBoost1_mul_ne`, and
     `printedPlaneCrossSq_hyperbolicBoost1_mul_ne` in `PlaneCalculus.lean`).

2. **Transposed figure and cone arguments in the volume identity (`main.tex` line 172,
   Equation (12))**:
   - *Printed statement*: Equation (12) is printed as
     $V_{\mathbb{R}}(F) = \frac{1}{n+1} V_{\mathbb{B}}(C_F)$, whereas lines 174–176 define
     $F \subset \mathbb{B}^n$ as the $n$-dimensional figure in the unit ball and
     $C_F \subset \mathbb{R}^{n+1}$ as the $(n+1)$-dimensional radial cone with vertex at the
     origin and base $F$.
   - *Formalized statement*: `volume_coneOver_eq_inv_add_one_mul_nativeVolume` and
     `volumeReal_coneOver_eq` in `Papers/arxiv_1011_0706/ConeVolume.lean` prove
     $V_{\mathbb{R}}(C_F) = \frac{1}{n+1} V_{\mathbb{B}}(F)$.
   - *Counterexample*: Because $F \subset \mathbb{B}^n$ lies in an $n$-dimensional hypersurface
     inside $\mathbb{R}^{n+1}$, its $(n+1)$-dimensional Lebesgue measure vanishes
     (`volume_affineLift_image_eq_zero` in `ConeVolume.lean`), whereas `coneOver F` has positive
     $(n+1)$-dimensional measure $\frac{1}{n+1} V_{\mathbb{B}}(F)$ (verified on concrete patches in
     `volume_coneOver_affineLift_unitSquareFin2`,
     `volume_coneOver_hyperbolicPatch_unitIntervalFin1`, and
     `volume_coneOver_sphericalPatch_unitIntervalFin1`).

3. **Opposite side label in Cosine Law II for angle $\gamma$ (`main.tex` line 195,
   Equation (19))**:
   - *Printed statement*: Equation (19) is printed as
     $C_2(\gamma) = C_2(\alpha) C_2(\beta') + k_2 S_2(\alpha) S_2(\beta') C_1(a)$, with $C_1(a)$
     instead of $C_1(c)$ in the final term.
   - *Formalized statement*: `IsCKTriangle.cos_law_II_gamma` in
     `Papers/arxiv_1011_0706/Triangles.lean` proves
     $C_2(\gamma) = C_2(\alpha) C_2(\beta') + k_2 S_2(\alpha) S_2(\beta') C_1(c)$.
   - *Counterexample*: For a right spherical triangle in the elliptic plane $k = (1, 1)$ with
     $a = \pi/6$, $b = \pi/4$, and $\gamma = \pi/2$, $C_2(\gamma) = 0$ matches the formula with
     $C_1(c)$ and differs from the printed expression with $C_1(a)$
     (`printedCosLawII_gamma_false_in_elliptic` in `Triangles.lean`).

4. **Angle sine index in Tangent Cosine Law I (`main.tex` lines 199, 201, and 203,
   Equations (20)–(22))**:
   - *Printed statement*: The final numerator terms of Equations (20)–(22) are printed with
     $S_1^2(\alpha)$, $S_1^2(\beta')$, and $S_1^2(\gamma)$ instead of
     $S_2^2(\alpha)$, $S_2^2(\beta')$, and $S_2^2(\gamma)$.
   - *Formalized statement*: `IsCKTriangle.tan_cos_law_I_a`, `IsCKTriangle.tan_cos_law_I_b`, and
     `IsCKTriangle.tan_cos_law_I_c` in `Papers/arxiv_1011_0706/Triangles.lean` prove the identities
     with $S_2^2(\alpha)$, $S_2^2(\beta')$, and $S_2^2(\gamma)$.
   - *Counterexample*: In the hyperbolic plane $k = (-1, 1)$ with $b = c = 1$ and $\alpha = 1$,
     $\sinh^2 1 \ne \sin^2 1$, so the printed RHS with $S_1^2(\alpha)$ disagrees with the repaired
     RHS with $S_2^2(\alpha)$ (`printedTanCosLawI_a_false_in_hyperbolic` in `Triangles.lean`).

## Source & Attribution

- **Title**: *Uniform Model of Geometric Spaces*
- **Author(s)**: Alexandru Popa
- **Copyright**: Copyright © 2010 Alexandru Popa (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1011.0706 (`arXiv:1011.0706v1`); Acta Universitatis Apulensis, Mathematics - Informatics, special issue, Aeternitas Publishing House, Alba Iulia, 2009, ISSN 1582-5329
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate identities, main theorems, concrete benchmarks across all 9
2-dimensional Cayley–Klein geometries, and counterexamples to minor printed typos are proved in
Lean 4 (`v4.36.0`) under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`)
with zero `sorry`s and zero additional axioms. All project declarations live inside the namespace
`Papers.arxiv_1011_0706`.

## Formalization Structure

- `Papers/arxiv_1011_0706.lean`: top-level umbrella module exporting all eight sub-modules.
- `Papers/arxiv_1011_0706/Trig.lean`: power-series generalized trigonometric functions
  $C(k, x)$, $S(k, x)$, and $T(k, x) = S(k, x)/C(k, x)$ (Section 1, Eqs. (5)–(7)), convergence,
  agreement with `TauCeti.curvatureCosine` and `TauCeti.curvatureSine`, specializations at
  $k \in \{1, 0, -1\}$, generalized Pythagorean identity, and addition/subtraction formulas.
- `Papers/arxiv_1011_0706/Space.lean`: cumulative products $K_i$ and relative interval products
  $\kappa(a, b)$ encoding Footnote 1's symbolic cancellation of zero characteristics, point dot
  product $x \odot y$ and cross product $x \otimes y$ (Section 1, Eqs. (1)–(3)), the projective
  unit ball $\mathbb{B}^n \subset \mathbb{PR}^n$, the generalized orthogonal group (Eq. (4)), and
  invariance of point dot and cross products.
- `Papers/arxiv_1011_0706/ConeVolume.lean`: native Cayley–Klein hypersurface density and volume in
  $\mathbb{B}^n$, generalized orthogonal invariance, pseudo-Riemannian Gram and affine Lebesgue
  specializations, the radial cone volume identity
  $V_{\mathbb{R}}(C_F) = \frac{1}{n+1} V_{\mathbb{B}}(F)$ (Section 2, Eq. (12)), and concrete
  1D and 2D volume benchmarks.
- `Papers/arxiv_1011_0706/PlaneFrames.lean`: subspace embeddings $\mathbb{B}^m \hookrightarrow
  \mathbb{B}^n$, $m$-plane frames (`IsPlaneFrame`), completion to generalized orthogonal
  matrices, Plücker minors, repaired plane dot and cross products (Section 1, Eqs. (8)–(9)), the
  unconditional plane Lagrange identity, and specializations to $m = 0$ and $(n = 2, m = 1)$.
- `Papers/arxiv_1011_0706/PlaneInvariance.lean`: left-invariance of `planeDot` under all
  generalized orthogonal transformations and self-normalization `planeDot k X X = 1` for plane
  frames.
- `Papers/arxiv_1011_0706/PlaneCalculus.lean`: left-invariance of `planeCrossSq` and `planeCross`
  (including parabolic $k_{m+1} = 0$ cases), right-frame invariance, distance and angle realization
  $X \odot Y = C_{m+1}(\varphi)$ and $X \otimes Y = S_{m+1}(\varphi)$ (Section 2, Eqs. (10)–(11)),
  and counterexamples to omitting $p = 0$ in printed Eqs. (8)–(9).
- `Papers/arxiv_1011_0706/Triangles.lean`: normalized oriented line frames in $\mathbb{B}^2$,
  non-degenerate triangles (`IsCKTriangle`), generalized orthogonal invariance, the universal Law of
  Sines (Section 2, Eq. (13)), Cosine Laws I and II (Eqs. (14)–(19)), Tangent Cosine Laws I and II
  (Eqs. (20)–(25)), and counterexamples to printed index typos in Eqs. (19) and (20)–(22).
- `Papers/arxiv_1011_0706/RightTriangles.lean`: right triangles (`IsCKRightTriangle`) for
  $(k_1, 1)$, all 10 unified right-triangle laws across elliptic, Euclidean, and hyperbolic planes
  (Section 2, Eqs. (26)–(35)), and unconditional non-degenerate triangle existence across all 9
  2-dimensional Cayley–Klein spaces $k = (k_1, k_2) \in \{-1, 0, 1\}^2$.
- `## Formalization Notes`: statement discrepancies and formalization notes for Equations
  (8)–(9), (12), (19), and (20)–(22).
