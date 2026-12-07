# Generators for the Euclidean Picard Modular Groups (`arXiv:1006.3331v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Tiehong Zhao, *Generators for the Euclidean Picard Modular Groups* (`arXiv:1006.3331v2`). Every definition, lemma, proposition, and theorem in the preprint is formalized and proved in Lean under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) without external axiomatized pillars or unproven hypotheses.

## Source & Attribution

- **Title**: *Generators for the Euclidean Picard Modular Groups*
- **Author**: Tiehong Zhao
- **Source**: https://arxiv.org/abs/1006.3331 (formalized version: `arXiv:1006.3331v2`, submitted 16 June 2010)
- **Source Paper License**: Creative Commons Public Domain Certification (`https://creativecommons.org/licenses/publicdomain/`)
- **Disclaimer of Warranties**: The original preprint is dedicated to the public domain without warranties of any kind under the Creative Commons Public Domain Certification (`https://creativecommons.org/licenses/publicdomain/`).
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_1006_3331/`, `Papers/arxiv_1006_3331.lean`, and the companion documentation `README.md` (`## Formalization Notes`) constitute an AI-generated formalization adapted from `arXiv:1006.3331v2`. No endorsement by or affiliation with the original author is implied.

## Mathematical Overview

Let $\mathcal{K} = \mathbb{Q}(i\sqrt{d})$ be an imaginary quadratic number field for a positive squarefree integer $d$, and let $\mathcal{O}_d$ be its ring of algebraic integers ($\mathbb{Z}[i\sqrt{d}]$ when $d \equiv 1, 2 \pmod 4$, and $\mathbb{Z}[\omega_d]$ with $\omega_d = (1 + i\sqrt{d})/2$ when $d \equiv 3 \pmod 4$). Among all imaginary quadratic fields, $\mathcal{O}_d$ is norm-Euclidean precisely for $d \in \{1, 2, 3, 7, 11\}$. Whereas the Gauss–Picard ($d = 1$) and Eisenstein–Picard ($d = 3$) modular groups admit nontrivial roots of unity in $\mathcal{O}_d^\times$, the remaining three Euclidean cases $d \in \{2, 7, 11\}$ have unit group $\mathcal{O}_d^\times = \{\pm 1\}$.

For $d \in \{2, 7, 11\}$, the Picard modular group $\Gamma_d = \mathrm{PU}(2, 1; \mathcal{O}_d)$ acts holomorphically and isometrically on the complex hyperbolic plane $\mathbf{H}^2_{\mathbb{C}}$ with a single cusp $q_\infty$. This formalization establishes:

1. **Exact sequence and presentations of the cusp stabilizer $(\Gamma_d)_\infty$ (Section 3)**:
   - Every element of $(\Gamma_d)_\infty$ is a Heisenberg isometry (`picardStabInf_le_isomHeis`), fitting into the short exact sequence
     $$0 \longrightarrow 2\sqrt{d}\,\mathbb{Z} \longrightarrow (\Gamma_d)_\infty \xrightarrow{\;\Pi_*\;} \Delta_d \longrightarrow 1,$$
     where $\ker \Pi_* \cong \mathbb{Z}$ (`kerPicardPiStarEquiv`), $[\mathrm{Isom}(\mathcal{O}_d) : \Delta_d] = 2$ when $d \equiv 2 \pmod 4$ (`picardStabInf_exact_seq_mod_four_eq_two`), and $\Delta_d = \mathrm{Isom}(\mathcal{O}_d)$ when $d \equiv 3 \pmod 4$ (`picardStabInf_exact_seq_mod_four_eq_three`).
   - Explicit four-element generating sets $\{R_1^{(d)}, R_2^{(d)}, R_3^{(d)}, T^{(d)}\}$, fundamental triangular prisms $\mathbf{\Sigma}_2, \mathbf{\Sigma}_7, \mathbf{\Sigma}_{11} \subset \mathfrak{R}$, and group isomorphisms `PresentedGroup stabRels2 ≃* picardStabInf 2`, `PresentedGroup stabRels7 ≃* picardStabInf 7`, and `PresentedGroup stabRels11 ≃* picardStabInf 11` (`presentedStab2MulEquiv`, `presentedStab7MulEquiv`, `presentedStab11MulEquiv`).
2. **Spinal-sphere coverings of the fundamental prisms (Section 5)**:
   - Affine convexity of open and closed Cygan balls (`openCyganBall_affinely_convex`, `closedCyganBall_affinely_convex`), cone-polygons and star-convexity (`conePolygon`, `starConvex_conePolygon`), and exact rational tetrahedral-subdivision certificates (`PaperLib.Convex.verticalPrismSet_subset_iUnion_of_checkPrismTrees` + `checkCyganBallGrid`) proving that $\mathbf{\Sigma}_2$, $\mathbf{\Sigma}_7$, and $\mathbf{\Sigma}_{11}$ are covered by the interiors of $6$, $7$, and $10$ explicit spinal spheres (`prismSigma2_subset_spinalCover2`, `prismSigma7_subset_spinalCover7`, `prismSigma11_subset_spinalCover11`).
3. **Five-generator theorems for $\mathrm{PU}(2, 1; \mathcal{O}_d)$ (Section 4)**:
   - Combining the cusp-stabilizer generators, fundamental-prism orbit translations, spinal-sphere coverings, and integer norm-descent on $|g|^2 \in \mathbb{N}$ (`picardModularGroup_eq_closure_of_spinal_cover`), adjoining the complex hyperbolic inversion $I_0$ to $\{R_1^{(d)}, R_2^{(d)}, R_3^{(d)}, T^{(d)}\}$ generates the full Euclidean Picard modular group $\mathrm{PU}(2, 1; \mathcal{O}_d)$ for $d = 2, 7, 11$ (`picardModularGroup_two_eq_closure`, `picardModularGroup_seven_eq_closure`, `picardModularGroup_eleven_eq_closure`).

## Section-to-Module Mapping

| Paper Section (`arXiv:1006.3331v2`) | Mathematical Content | Lean Module(s) | Key Declarations |
| :--- | :--- | :--- | :--- |
| §2.1–2.3 (Section 2, Eqs. (2.1)–(2.6)) | $\mathbb{C}^{2,1}$, $\mathbf{H}^2_{\mathbb{C}}$, Siegel domain, Heisenberg group, Cygan metric, $\mathrm{U}(2,1)$, $\mathrm{PU}(2,1)$, $\mathrm{Isom}(\mathfrak{R})$, $\Pi_*$, $I_0$, isometric & spinal spheres | `PaperLib.Geometry.Hyperbolic.ComplexHyperbolic.Basic`, `PaperLib.Geometry.Hyperbolic.ComplexHyperbolic.Isometries`, `PaperLib.Geometry.Hyperbolic.ComplexHyperbolic.Spheres` | `Plane`, `Boundary`, `Heisenberg`, `cyganDist`, `U21`, `PU21`, `IsomHeisenberg`, `piStar`, `I0`, `isometricSphere`, `mem_isometricSphere_I0_iff`, `mem_isometricSphere_horoPlane_coords_iff`, `spinalSphere`, `openSpinalInterior` |
| §3.1 (Prop. 3.1) | Ring of integers $\mathcal{O}_d$, $\mathrm{PU}(2,1;\mathcal{O}_d)$, cusp stabilizer $(\Gamma_d)_\infty$, kernel & image of $\Pi_*$ | `PaperLib.Geometry.Hyperbolic.ComplexHyperbolic.PicardModular`, `Papers.arxiv_1006_3331.Presentations` | `picardStabInf_le_isomHeis`, `ker_picardPiStar_iff`, `kerPicardPiStarEquiv`, `picardStabInf_exact_seq_mod_four_eq_two`, `picardStabInf_exact_seq_mod_four_eq_three` |
| §3.2 (Props. 3.2, 3.3, 3.4) | Planar triangles, stabilizer generators $R_1^{(d)}, R_2^{(d)}, R_3^{(d)}, T^{(d)}$, prisms $\mathbf{\Sigma}_d$, group presentations of $(\Gamma_d)_\infty$ | `Papers.arxiv_1006_3331.Defs`, `Papers.arxiv_1006_3331.Stabilizers`, `Papers.arxiv_1006_3331.Presentations` | `prismSigma2`, `prismSigma7`, `prismSigma11`, `exists_picardStabInf_smul_mem_prismSigma2`, `picardStabInf_two_eq_closure`, `picardStabInf_seven_eq_closure`, `picardStabInf_eleven_eq_closure`, `presentedStab2MulEquiv`, `presentedStab7MulEquiv`, `presentedStab11MulEquiv` |
| §4 (Prop. 4.1, Lemma 4.2, Thms. 4.3–4.5, Remark) | Largest isometric spheres, affine convexity of Cygan balls, 5-generator theorems for $\mathrm{PU}(2,1;\mathcal{O}_d)$ ($d = 2, 7, 11$) | `PaperLib.Geometry.Hyperbolic.ComplexHyperbolic.Spheres`, `PaperLib.Geometry.Hyperbolic.ComplexHyperbolic.PicardModular`, `Papers.arxiv_1006_3331.Generators` | `largest_isometricSphere_iff_smul_I0`, `largest_isometricSphere_nonvacuity_I0`, `largest_isometricSphere_nonmaximal_qMap2`, `openCyganBall_affinely_convex`, `closedCyganBall_affinely_convex`, `picardModularGroup_two_eq_closure`, `picardModularGroup_seven_eq_closure`, `picardModularGroup_eleven_eq_closure`, `heisGenerators_mem_picardStabInf_of_mod_four_eq_three` |
| §5.1 (Eqs. (5.1)–(5.3), Prop. 5.1) | Exteriority of vertices of $\mathbf{\Sigma}_2$ to $\mathcal{S}_0$, sphere $\mathcal{S}_1$, edge interval, 6-sphere covering of $\mathbf{\Sigma}_2$ | `PaperLib.Geometry.Convex.TetrahedralCover`, `Papers.arxiv_1006_3331.SpinalCover2` | `spinalS0`, `spinalS1`, `edge_v1_mem_openS0_inter_openS1_iff`, `prismSigma2_subset_spinalCover2` |
| §5.2 (Eqs. (5.4)–(5.5), Prop. 5.2) | Map $Q = I_0 R_2^{(7)} I_0$, spheres $\mathcal{S}_2, \mathcal{S}_3$, 7-sphere covering of $\mathbf{\Sigma}_7$ | `Papers.arxiv_1006_3331.SpinalCover7` | `qMap7`, `spinalS2Seven`, `spinalS3Seven`, `prismSigma7_subset_spinalCover7` |
| §5.3 (Def. 5.3, Prop. 5.4) | Cone-polygons $\mathbb{D}_v(X)$, star-convex unions, 10-sphere covering of $\mathbf{\Sigma}_{11}$ | `Papers.arxiv_1006_3331.SpinalCover11` | `conePolygon`, `starConvex_conePolygon`, `starConvex_iUnion_of_common_mem`, `prismSigma11_subset_spinalCover11` |

## Formalization Notes

All numbered propositions, lemmas, and main theorems of `arXiv:1006.3331v2` hold as stated. While formalizing Sections 2.1, 3.2, 5.2, and 5.3, we recorded four minor typographical discrepancies in auxiliary prose descriptions and displayed coordinate formulas, together with compiling Lean witnesses and sharp repaired formulas:

1. **Omitted $1/2$ exponent in displayed Cygan metric formulas (`generators-version.tex:160-167`, `arXiv:1006.3331v2`, §2.1)**: Lines 160–167 display $\rho_0$ and $\tilde{\rho}_0$ without the outer square root (giving the squared Cygan gauge consistent with line 257 writing $= r^2$, line 582 assigning radius $\sqrt{2}$ to $= 2$, and line 748 assigning radius $2^{1/4}$ to $= \sqrt{2}$); without the square root, $\rho_0$ fails the triangle inequality along $(0, 0), (1, 0), (2, 0)$ ($1 + 1 < 4$). `PaperLib.ComplexHyperbolic.cyganSqDist` and `PaperLib.ComplexHyperbolic.siegelCyganSqDist` formalize the squared gauge, `PaperLib.ComplexHyperbolic.cyganDist` defines $d_{\mathrm{Cyg}} = \sqrt{\rho_0}$ (`PaperLib.ComplexHyperbolic.cyganDist_triangle`), and `Papers.arxiv_1006_3331.cyganSqDist_not_triangle` (`SpinalCover2.lean`) verifies the failure of the triangle inequality for the unsquared gauge.
2. **Fixed point of $r_2^{(2)}$ in prose (`generators-version.tex:340-343`, `arXiv:1006.3331v2`, §3.2)**: Line 340 defines $r_2^{(2)}(\zeta) = -\zeta + 2$, whereas line 343 states that it fixes $1/2$. Its fixed point is $1$ (matching Figure 3.1(a) on line 362 and the Figure 3.2 caption on line 411). `Papers.arxiv_1006_3331.r2Planar2_smul_inv_two_ne` and `Papers.arxiv_1006_3331.r2Planar2_smul_one` (`Defs.lean`) verify $r_2^{(2)}(1/2) \ne 1/2$ and $r_2^{(2)}(1) = 1$.
3. **Matrix signs and center assignment for $Q = I_0 R_2^{(7)} I_0$ (`generators-version.tex:740-752`, `arXiv:1006.3331v2`, §5.2)**:
   - Lines 740–744 display `[[1, 0, 0], [1, 1, 0], [\bar{\omega}_7, 1, 1]]` without minus signs on rows $1$ and $2$; `Papers.arxiv_1006_3331.unsignedQMap7Matrix_not_unitary` (`SpinalCover7.lean`) proves this matrix fails to preserve $J_{2,1}$, whereas `qMap7Mat_mat` verifies the exact product $I_0 R_2^{(7)} I_0 = \begin{bmatrix} 1 & 0 & 0 \\ -1 & -1 & 0 \\ -\bar{\omega}_7 & -1 & 1 \end{bmatrix}$.
   - Lines 746–748 assign $\mathcal{B}_2, \mathcal{B}_3$ to $Q, Q^{-1}$ with swapped centers, whereas the numbered Eqs. (5.4) and (5.5) match $\mathcal{S}_2 = \mathrm{spinalSphere}(Q^{-1})$ (center $(\omega_7/2, -\sqrt{7}/2)$) and $\mathcal{S}_3 = \mathrm{spinalSphere}(Q)$ (center $(\bar{\omega}_7/2, \sqrt{7}/2)$). `Papers.arxiv_1006_3331.v4Minus7_not_mem_swapped_spinalCover7` proves that swapping $Q^{-1}$ and $Q$ leaves $v_4^- \in \mathbf{\Sigma}_7$ uncovered, while `mem_spinalS2Seven_iff`, `mem_spinalS3Seven_iff`, and `prismSigma7_subset_spinalCover7` prove Eqs. (5.4), (5.5), and Proposition 5.2.
4. **Displayed coordinate expansions of translated spinal spheres $\mathcal{S}_0$ (`generators-version.tex:756-757` and `864-872`, `arXiv:1006.3331v2`, §§5.2–5.3)**:
   - Every $(\Gamma_d)_\infty$-translate of $\mathcal{S}_0$ (Eq. (5.1), line 644) has squared Cygan radius $r^2 = 2$ on the right-hand side rather than $r^4 = 4$ as printed on lines 756–757 and 864–872; additionally, line 864 for $T^{(11)}(\mathcal{S}_0)$ includes an extraneous $+2i\,\mathrm{Im}\,\zeta$ term, and lines 868–869 for $R_3^{(11)}(\mathcal{S}_0)$ and $(R_3^{(11)})^{-1}(\mathcal{S}_0)$ write $-2i\,\mathrm{Im}(\bar{\omega}_{11}\zeta)$ instead of $+2i\,\mathrm{Im}(\bar{\omega}_{11}\zeta)$.
   - `Papers.arxiv_1006_3331.origin_not_on_rhs_four_r2Heis7_S0`, `mem_r2Heis7_smul_spinalSphere_I0_iff`, and `mem_r2Heis7_inv_smul_spinalSphere_I0_iff` (`SpinalCover7.lean`), together with `tHeis11_spinalSphere_counterexample`, `r3Heis11_spinalSphere_counterexample`, `r3Heis11_inv_spinalSphere_counterexample`, `mem_tHeis11_smul_spinalSphere_iff`, `mem_r3Heis11_smul_spinalSphere_iff`, and `mem_r3Heis11_inv_smul_spinalSphere_iff` (`SpinalCover11.lean`), exhibit explicit witnesses and prove the exact coordinate characterizations alongside Proposition 5.4 (`prismSigma11_subset_spinalCover11`).

## Verification

Build, lint, and verify module-system hygiene from the repository root with:

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system Papers.arxiv_1006_3331
```
