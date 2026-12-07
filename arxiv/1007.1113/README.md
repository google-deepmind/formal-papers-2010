# Group Analysis for Generalized Reaction-Diffusion-Convection Equation (`arXiv:1007.1113v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mehdi Nadjafikhah and Saeed Dodangeh, *"Group analysis for generalized
reaction-diffusion convection equation"*, `arXiv:1007.1113v1` (*Applied Sciences*, Vol. 20, 2018,
pp. 139–147), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record mathematical discrepancies between printed formulas in Mehdi Nadjafikhah and
Saeed Dodangeh, *"Group analysis for generalized reaction-diffusion convection equation"*,
`arXiv:1007.1113v1` (`EG.tex`), and the verified identities, together with the compiling
counterexamples, repairs, and exhaustive necessity/uniqueness results formalized in
`Papers/arxiv_1007_1113/`.

### 1. Section 2, Flow Expansion, Table 1 & Determining System (`DeterminingEquations.lean`)

1. **One-parameter group expansion Eq. (2.2) (`EG.tex` lines 81–83)**: formalized both at first
   order (`oneParamGroupTaylor1`, `o(ε)` remainder) and at second order (`oneParamGroupTaylor2`,
   `O(ε²)` remainder under `C²` flows).
2. **Table 1 (`u_x u_t` row, `EG.tex` line 129)**: `EG.tex` prints the coefficient
   `\xi_u - f_x \eta_u - 2 f_u \eta_x - f \eta_{xu} - h \eta_u`, missing a factor of `2` on
   `f \eta_{xu}` (the true negated pre-substitution coefficient is
   `\xi_u - f_x \eta_u - 2 f_u \eta_x - 2 f \eta_{xu} - h \eta_u`; counterexample in
   `Papers.arxiv_1007_1113.table1_erratum_uxut`).
3. **Table 1 (`u_x^2 u_t` row, `EG.tex` line 133)**: `EG.tex` prints `2 f_u \eta_u - f \eta_{uu}`,
   with the opposite sign on `f \eta_{uu}` (the true pre-substitution coefficient is
   `2 f_u \eta_u + f \eta_{uu}`; counterexample in `Papers.arxiv_1007_1113.table1_erratum_ux2ut`).
4. **Table 1 (`u_x u_{xt}` row, `EG.tex` line 135)**: `EG.tex` lists `2 f \eta_x` under
   `u_x u_{xt}` and omits `u_{xt}`. Before substituting `u_t`, `2 f \eta_x` is the coefficient of
   `u_{xt}`, while `u_x u_{xt}` carries `2 f \eta_u` (counterexample in
   `Papers.arxiv_1007_1113.table1_erratum_uxt_uxuxt`).
5. **Table 1 (`u_{xx} u_x^2` row, `EG.tex` line 138)**: `EG.tex` includes a `u_{xx} u_x^2` row
   with coefficient `2 f \eta_u`; no `u_{xx} u_x^2` monomial occurs before substituting `u_t`
   (counterexample in `Papers.arxiv_1007_1113.table1_erratum_uxxux2`).
6. **Determining system Eq. (2.6) (`EG.tex` lines 143–147)**: imposing `\varphi_u - \eta_t = 0`
   directly from the pre-substitution `u_t` row yields a sufficient determining system
   (`IsRestrictedGrdcDeterminingAt`, proved sufficient in `grdcRestrictedDetermining_sufficient`)
   that is not necessary once `u_t` is eliminated on shell (for the 1D heat equation `f = 1`,
   `h = k = 0`, both `u \partial_u` and `x \partial_x + 2 t \partial_t` are symmetries with
   `\varphi_u \neq \eta_t`; see `grdcRestrictedDetermining_not_necessary` and the full
   necessary-and-sufficient system `grdcFullDetermining_iff`).

### 2. Section 3, Special-Case Symmetry Classifications (`SpecialCases.lean`, `SpecialCasesClassification*.lean`)

1. **Case A generators & exhaustive classification (`EG.tex` lines 154–160)**:
   - For `f(x, u) = x / u`, `h(x, u) = -2 / u`, `k(x, u) = a u + b`, the printed generator
     `X_1 = e^{a t} \partial_t + a e^{a t} \partial_u` omits the factor `u` in the `\partial_u`
     component (`not_isSymmetry_caseAX1_paper`); the corrected generator is
     `X_1 = e^{a t} \partial_t + a u e^{a t} \partial_u` (`isSymmetry_caseAX1_repaired`), while
     when `a = 0` the `t`-linear branch gives `t \partial_t + u \partial_u` (`isSymmetry_caseAX1_a0`).
   - The printed third generator `X_3 = \sqrt{x} \partial_x` is not a symmetry
     (`not_isSymmetry_caseAX3_paper`); its scaling counterpart `x \partial_x - u \partial_u` is a
     symmetry when `b = 0` (`isSymmetry_caseAX3_repaired`) and fails when `b \neq 0`
     (`not_isSymmetry_caseAX3_repaired_of_b_ne_zero`).
   - Full exhaustiveness and linear independence across all `(a = 0 / a \neq 0) \times (b = 0 / b \neq 0)`
     branches on `{x > 0, u > 0}`, `{x > 0, u < 0}`, and `{x > 0}` (`a \neq 0`) are proved in
     `SpecialCasesClassification.lean` (`isSymmetry_caseA_pos_iff_of_*`,
     `isSymmetry_caseA_neg_iff_of_*`, `isSymmetry_caseA_posX_iff_of_ne_zero`,
     `caseA_comb_unique_on`, `caseA_comb_a0_unique_on`).
2. **Case B exhaustive classification (`EG.tex` lines 161–165)**:
   - Exhaustive classification and basis uniqueness for `f = a x^4 u`, `h = b x / u`, `k = x u`
     (`a \neq 0`) are proved on `{u > 0}`, `{u < 0}`, and globally on `\mathbb{R}^3`
     (`isSymmetry_caseB_pos_iff`, `isSymmetry_caseB_neg_iff`, `isSymmetry_caseB_iff`,
     `caseB_comb_unique`).
3. **Case C generator, reaction sign & exhaustive classification (`EG.tex` lines 167–173)**:
   - For `f(x, u) = a x \exp(-u / b)`, `h(x, u) = x u`, and printed `k(x, u) = c - b u`
     (`b \neq 0`), `X_1 = -(1/b) x \exp(b t) \partial_x + \exp(b t) \partial_u` fails the
     determining system (`not_isSymmetry_caseCX1_paper`), and the global symmetry algebra collapses
     to the 1D translation algebra `\mathrm{span}\{\partial_t\}` (`isSymmetry_caseC_paper_iff`).
   - Replacing `k` by `k(x, u) = c + b u` restores `X_1` (`isSymmetry_caseCX1_repaired`) and yields
     the exact 2D span `\mathrm{span}\{X_1, \partial_t\}` globally (`isSymmetry_caseC_repaired_iff`,
     `caseC_comb_unique`). (Line 169 also prints `\xi = -(c_2 / c) x \exp(b t)` before writing
     `-1/b` in line 172.)
4. **Case D missed symmetries & exhaustive classification (`EG.tex` lines 174–177)**:
   - In addition to `X_1 = \partial_t` (`isSymmetry_caseDX1`) and `X_2 = x \partial_x`
     (`isSymmetry_caseDX2`), Case D (`f(x, u) = a x^2 u`, `h(x, u) = x u`, `k(x, u) = u`, `a \neq 0`)
     admits a third genuine Lie point symmetry `X_3 = e^{-t} \partial_t + u e^{-t} \partial_u`
     (`isSymmetry_caseDX3`), excluded by Eq. (2.6) because `\varphi_u = e^{-t} \neq -e^{-t} = \eta_t`
     (`not_isRestrictedGrdcDeterminingAt_caseDX3`).
   - Globally on `\mathbb{R}^3`, every `C^2` symmetry of Case D belongs to the exact 3D span
     `\mathrm{span}\{X_1, X_2, X_3\}` (`isSymmetry_caseD_iff`, `caseD_comb3_unique`).
   - On the half-space `{x > 0}` when `a \neq -1`, the algebra remains 3D
     (`isSymmetry_caseD_pos_iff_of_ne_neg_one`), whereas for `a = -1` on `{x > 0}` a fourth
     symmetry `X_4 = x \ln x\,\partial_x + 2 u\,\partial_u` (`isSymmetry_caseDX4`,
     `not_isRestrictedGrdcDeterminingAt_caseDX4`) enlarges the half-space symmetry algebra to 4D
     (`isSymmetry_caseD_pos_iff_of_neg_one`, `caseD_comb4_unique_pos`), failing `C^2` regularity at
     `x = 0`.

### 3. Section 4, Differential Invariants & Reduced Equations (`DifferentialInvariants.lean`)

1. **Case B & Case C characteristic ratios (`EG.tex` lines 192 & 196)**: line 192 writes
   `u / x = w / r` for `r = x t`, `w = x u` (whereas `w / r = (x u) / (x t) = u / t`, see
   `caseB_X1_characteristic_ratios`), and line 196 prints
   `\frac{b\,dx}{x\exp(b t)} = \frac{dt}{0} = \frac{du}{\exp(b t)}` (omitting the minus sign from
   `X_1 = -\frac{1}{b} x e^{bt}\partial_x + e^{bt}\partial_u`), while integrating to the true
   invariants `r = t` and `w = u + b \ln x` (`caseC_X1_invariantPair`).
2. **Table 2, Case A `X_1` invariant (`EG.tex` line 204)**: `EG.tex` lists `w = u - a t` (which is
   invariant under the misprinted `X_1 = e^{at}\partial_t + a e^{at}\partial_u`, see
   `caseA_X1_paper_invariantPair`), whereas the repaired generator
   `X_1 = e^{at}\partial_t + a u e^{at}\partial_u` admits `w = u e^{-a t}`
   (`caseA_X1_repaired_invariantPair`; `not_isInvariant_caseAX1_repaired_sub`).
3. **Table 2, Case A `X_3` invariant (`EG.tex` line 206)**: `EG.tex` lists `w = u` for the
   misprinted generator `X_3 = \sqrt{x} \partial_x` (`caseA_X3_paper_invariantPair`), whereas the
   repaired scaling generator `X_3 = x \partial_x - u \partial_u` (valid when `b = 0`) admits
   `w = x u` (`caseA_X3_repaired_invariantPair`).
4. **Case B `X_1`-reduced equation (`EG.tex` lines 227–234)**: for `u(x, t) = w(x t) / x`, the
   true reduced equation for `(f(x,u) u_x)_x + (b x / u) u_x + x u = u_t` is
   `w_r = a r^2 w w_{rr} + a r^2 w_r^2 - a w^2 + b (r w_r - w) / w + w`
   (`caseB_X1_reduced_eq`), whereas line 233 prints a mismatched polynomial expression without
   dividing by `w` (`not_caseB_X1_reduced_paper`).
5. **Case C `X_1`-reduced equation (`EG.tex` lines 236–243)**: for `u(x, t) = w(t) - b \ln x`,
   `u_x = -b / x` and `u_{xx} = b / x^2` (lines 238–239 omit the factor `b`), and under the
   repaired reaction `k(x, u) = c + b u` the PDE reduces to `w_r = c - a b e^{-w / b}`
   (`caseC_X1_reduced_eq_repaired`), rather than `w_r = c + a b - 2 a` printed in line 242
   (`not_caseC_X1_reduced_paper`).

### 4. Section 5, KPP Symmetry Classification, Theorem 5.1 & Quadrature (`KppApplication.lean`)

1. **KPP Case I linear reaction & generator (`EG.tex` lines 268–280)**: the printed reaction
   `f(u) = \frac{1}{2} \gamma \kappa \alpha u / \exp(\alpha \beta) + s` and generator `X` fail the
   KPP symmetry condition (`not_isSymmetry_kppCaseIPaper`); the corrected reaction is
   `f(u) = -\alpha b u + s` with `\xi = (\gamma \kappa / (\alpha b)) e^{\alpha t} + c_2`
   (`isSymmetry_kppCaseIRepaired`).
2. **KPP Case II non-affine hypothesis (`EG.tex` lines 282–289)**: excluding the Case I affine
   form does not alone force symmetries to be translations (for example, `f(u) = c u^3` admits a
   scaling symmetry `isSymmetry_kpp_cubic_scaling` and constant `f(u) = s` admits a Galilean boost
   `isSymmetry_kpp_const_galilean`); translation-only rigidity holds under linear independence of
   `1`, `f'(u)`, and `3 f(u) - u f'(u)` (`isTranslationOnly_kpp_of_nonAffine`), including the
   logistic reaction `f(u) = u(1 - u)` (`isTranslationOnly_kpp_logistic`).
3. **Theorem 5.1 (`EG.tex` lines 295–299, unlabeled `thm` environment)**: existence of solutions to
   Eq. (5.1) invariant under spatial and temporal translations is formalized via
   `isSymmetry_kpp_transT`, `isSymmetry_kpp_transX`, `isInvariant_and_kpp_iff_reducedTransT`, and
   `isInvariant_and_kpp_iff_reducedTransX`.
4. **KPP `Y = \partial_x` quadrature sign (`EG.tex` line 329)**: for `w_r + f(w) / b = 0`,
   separating variables gives `r + \int^{w(r)} (b / f(c_1))\,dc_1 + c_2 = 0` with a plus sign
   before the integral (`quadrature_of_kppReducedTransX`), whereas line 329 prints a minus sign
   (`not_kppReducedTransX_of_paperSign`).

## Correspondence Table

| `EG.tex` item | Source lines | Lean 4 declaration(s) | Module |
| :--- | :--- | :--- | :--- |
| Section 1, Eq. (1.1) (`G-RDC` PDE) | L53–55 | `grdcEq`, `grdcEq_jet2Ext2D_eq` | `DeterminingEquations.lean` |
| Section 2, Eq. (2.2) (group expansion) | L81–83 | `oneParamGroupTaylor1`, `oneParamGroupTaylor2` | `DeterminingEquations.lean` |
| Section 2, Eq. (2.3) (infinitesimal criterion) | L93–94 | `grdcSymmetryCriterion`, `grdcSymmetryCriterion_solution` | `DeterminingEquations.lean` |
| Section 2, Eq. (2.4) (second prolongation) | L98–109 | `prolongationCoeff_characteristic` | `DeterminingEquations.lean` |
| Section 2, Eq. (2.5) (expanded invariance) | L116–117 | `prolong2Action_grdcEq_eq`, `prolong2Action_grdcEq_eq_zero_iff` | `DeterminingEquations.lean` |
| Section 2, Table 1 (13 monomials & errata) | L122–140 | `prolong2Action_grdcEq_table1`, `table1_erratum_*` | `DeterminingEquations.lean` |
| Section 2, Eq. (2.6) (determining PDEs) | L143–147 | `isRestrictedGrdcDeterminingAt_iff_paper`, `grdcRestrictedDetermining_sufficient`, `grdcFullDetermining_iff`, `grdcRestrictedDetermining_not_necessary` | `DeterminingEquations.lean` |
| Section 3, Case A generators & counterexamples | L154–159 | `isSymmetry_caseAX1_repaired`, `isSymmetry_caseAX1_a0`, `isSymmetry_caseAX2`, `isSymmetry_caseAX3_repaired`, `not_isSymmetry_caseAX1_paper`, `not_isSymmetry_caseAX3_paper`, `not_isSymmetry_caseAX3_repaired_of_b_ne_zero` | `SpecialCases.lean` |
| Section 3, Case A exhaustive classification | L154–159 | `isSymmetry_caseA_pos_iff_of_*`, `isSymmetry_caseA_neg_iff_of_*`, `isSymmetry_caseA_posX_iff_of_ne_zero`, `caseA_comb_unique_on`, `caseA_comb_a0_unique_on` | `SpecialCasesClassification.lean` |
| Section 3, Case B generators & classification | L161–165 | `isSymmetry_caseBX1`, `isSymmetry_caseBX2`, `isSymmetry_caseB_comb` / `isSymmetry_caseB_pos_iff`, `isSymmetry_caseB_neg_iff`, `isSymmetry_caseB_iff`, `caseB_comb_unique` | `SpecialCases.lean`, `SpecialCasesClassificationB.lean` |
| Section 3, Case C generators, repair & classification | L167–173 | `isSymmetry_caseCX1_repaired`, `isSymmetry_caseCX2_paper`, `isSymmetry_caseCX2_repaired`, `not_isSymmetry_caseCX1_paper` / `isSymmetry_caseC_repaired_iff`, `isSymmetry_caseC_paper_iff`, `caseC_comb_unique` | `SpecialCases.lean`, `SpecialCasesClassificationCD.lean` |
| Section 3, Case D generators, `X₃`, `X₄` & classification | L174–177 | `isSymmetry_caseDX1`, `isSymmetry_caseDX2`, `isSymmetry_caseDX3`, `isSymmetry_caseDX4`, `not_isRestrictedGrdcDeterminingAt_caseDX3`, `not_isRestrictedGrdcDeterminingAt_caseDX4` / `isSymmetry_caseD_pos_iff_of_*`, `isSymmetry_caseD_iff`, `caseD_comb3_unique`, `caseD_comb4_unique_pos` | `SpecialCases.lean`, `SpecialCasesClassificationCD.lean` |
| Section 4, Case B & C characteristic ratios | L189–198 | `caseB_X1_characteristic_ratios`, `caseC_X1_characteristic_ratios` | `DifferentialInvariants.lean` |
| Section 4, Table 2 (all 9 invariant pairs) | L200–217 | `caseA_X1_paper_invariantPair`, `caseA_X1_repaired_invariantPair`, `not_isInvariant_caseAX1_repaired_sub`, `caseA_X2_invariantPair`, `caseA_X3_*_invariantPair`, `caseB_*_invariantPair`, `caseC_*_invariantPair`, `caseD_*_invariantPair` | `DifferentialInvariants.lean` |
| Section 4, Case B `X₁`-reduction | L227–234 | `isInvariantSurfaceOn_caseBAnsatz`, `caseBAnsatz_derivs`, `caseB_X1_reduced_eq`, `not_caseB_X1_reduced_paper` | `DifferentialInvariants.lean` |
| Section 4, Case C `X₁`-reduction | L236–243 | `isInvariantSurfaceOn_caseCAnsatz`, `caseCAnsatz_derivs`, `caseC_X1_reduced_eq_repaired`, `caseC_X1_reduced_eq_paper`, `not_caseC_X1_reduced_paper` | `DifferentialInvariants.lean` |
| Section 5, Eq. (5.1)–(5.2) (KPP PDE & G-RDC bridge) | L252–263 | `kppEq`, `kppEq_jet2Ext2D_eq`, `prolong2Action_kppEq`, `kppEq_eq_mul_grdcDelta`, `isSecondOrderPdeSymmetryOn_kppEq_iff_grdc` | `KppApplication.lean` |
| Section 5.1, Case I (repair & counterexample) | L268–280 | `not_isSymmetry_kppCaseIPaper`, `isSymmetry_kppCaseIRepaired`, `isSymmetry_kppCaseIRepaired_spec` | `KppApplication.lean` |
| Section 5.1, Case II (rigidity & counterexamples) | L282–293 | `kppDetermining_of_isSymmetry`, `isTranslationOnly_kpp_of_nonAffine`, `eq_trans_comb_of_isSymmetry_kpp_of_nonAffine`, `isTranslationOnly_kpp_logistic`, `isSymmetry_kpp_cubic_scaling`, `isSymmetry_kpp_const_galilean` | `KppApplication.lean` |
| Section 5.1, Theorem 5.1 (translation-invariant solutions) | L295–299 | `isSymmetry_kpp_transT`, `isSymmetry_kpp_transX`, `isInvariant_and_kpp_iff_reducedTransT`, `isInvariant_and_kpp_iff_reducedTransX` | `KppApplication.lean` |
| Section 5.2, Eq. (5.5)–(5.6) (`∂_t` reduction & quadrature) | L306–319 | `kppReducedTransT_of_firstOrder`, `quadrature_of_firstOrder_transT`, `kppReducedTransT_of_quadrature` | `KppApplication.lean` |
| Section 5.2, Eq. (5.7) (`∂_x` reduction & quadrature) | L321–331 | `quadrature_of_kppReducedTransX`, `quadrature_of_kppReducedTransX_eq_zero`, `kppReducedTransX_of_quadrature`, `not_kppReducedTransX_of_paperSign` | `KppApplication.lean` |

## Source & Attribution

- **Title**: *Group analysis for generalized reaction-diffusion convection equation*
- **Author(s)**: Mehdi Nadjafikhah, Saeed Dodangeh
- **Copyright**: Copyright © 2010 Mehdi Nadjafikhah, Saeed Dodangeh (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1007.1113v1 (`arXiv:1007.1113v1`); Applied Sciences, Vol. 20, 2018, pp. 139–147
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Summary

Every definition, determining equation, special-case symmetry classification, differential
invariant, similarity reduction, and KPP application in `EG.tex` is
formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
on canonical `Mathlib` and `PaperLib` jet/vector-field carriers. Where printed formulas in `EG.tex`
contain typographical sign, coefficient, or missing-factor errors, the formalization proves both
explicit counterexamples to the printed formulas and the repaired mathematical statements (see
`## Formalization Notes`).

## Module Map

- [`DeterminingEquations.lean`](Papers/arxiv_1007_1113/DeterminingEquations.lean) (Sections 1–2): the G-RDC equation `u_t = (f(x, u) u_x)_x + h(x, u) u_x + k(x, u)`, `o(ε)` and `O(ε²)` group flow expansions, infinitesimal criterion `X^{(2)} Δ = 0` on `{Δ = 0}`, characteristic prolongation formulas, pre-substitution monomial expansion (Table 1 and four counterexamples), and the determining PDE system (sufficiency of `φ_u = η_t` and necessity/sufficiency of the full system for `f ≠ 0`).
- [`SpecialCasesHelpers.lean`](Papers/arxiv_1007_1113/SpecialCasesHelpers.lean) (Section 3 helpers): calculus, partial-constancy, linear-independence, and ODE lemmas supporting the Section 3 classification proofs.
- [`SpecialCases.lean`](Papers/arxiv_1007_1113/SpecialCases.lean) (Section 3 generators): Lie point symmetry generators and linear combinations for Cases A, B, C, and D, including counterexamples and repairs for printed generator typos in Cases A and C, plus `caseAX1A0`, `caseDX3`, and `caseDX4`.
- [`SpecialCasesClassification.lean`](Papers/arxiv_1007_1113/SpecialCasesClassification.lean) (Section 3 Case A classification): exhaustive half-domain and `{x > 0}` symmetry classifications and coefficient uniqueness across all `(a, b)` branches of Case A.
- [`SpecialCasesClassificationB.lean`](Papers/arxiv_1007_1113/SpecialCasesClassificationB.lean) (Section 3 Case B classification): exhaustive half-domain (`{u > 0}`, `{u < 0}`) and global `ℝ × ℝ × ℝ` symmetry classifications and basis uniqueness for Case B.
- [`SpecialCasesClassificationCD.lean`](Papers/arxiv_1007_1113/SpecialCasesClassificationCD.lean) (Section 3 Cases C & D classification): exhaustive global `ℝ × ℝ × ℝ` classifications and uniqueness for Case C (repaired 2D and paper-sign 1D) and Case D (global 3D, `{x > 0}` `a ≠ -1` 3D, and `{x > 0}` `a = -1` 4D).
- [`DifferentialInvariants.lean`](Papers/arxiv_1007_1113/DifferentialInvariants.lean) (Section 4): characteristic differential equations for zero-order invariants, invariant pairs `(r, w)` with gradient independence across all nine entries of Table 2, and invariant similarity reductions for Cases B (`X₁`) and C (`X₁`).
- [`KppApplication.lean`](Papers/arxiv_1007_1113/KppApplication.lean) (Section 5): specialization of the G-RDC determining system to the KPP equation `b u_t - u_{xx} + γ u u_x + f(u) = 0`, Case I and Case II symmetry classification (including translation-only rigidity for non-affine `f` and logistic reaction `f(u) = u(1 - u)`), `Theorem 5.1`, and similarity reductions with quadrature formulas for `∂_t` and `∂_x`.
