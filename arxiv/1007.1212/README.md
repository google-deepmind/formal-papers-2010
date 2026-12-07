# Group Analysis via Weak Symmetries For Benjamin-Bona-Mahony Equation

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the symmetry group analysis, similarity reductions, and exact solutions of the Benjamin-Bona-Mahony (BBM) equation developed by Mehdi Nadjafikhah, Fatemeh Ahangari, and Saeed Dodangeh.

## Formalization Notes

The notes below record statement discrepancies identified while formalizing Mehdi Nadjafikhah, Fatemeh Ahangari, and Saeed Dodangeh, *Group Analysis via Weak Symmetries For Benjamin-Bona-Mahony Equation* (`arXiv:1007.1212v1`, compiled source `Ma-0901.tex`). Every discrepancy is demonstrated by a compiling Lean counterexample on canonical carriers in `Papers.arxiv_1007_1212` and accompanied by a proved adjusted formulation.

---

### 1. Sign of the `w_{rrr}` term in the parabolic weak-symmetry substitution (Section 3.3, `Ma-0901.tex`, lines 173–177)

- **Printed statement**: Substituting the differential invariants $r = x - t^2$ and $w = u - 4t^2$ (i.e., $u(x, t) = w(x - t^2) + 4t^2$) into the BBM equation $u_t + u_x + u u_x - u_{xxt} = 0$ yields
  $$w w_r + w_r + (8 - 2 w_{rrr} - 2 w_r) t + 4 w_r t^2 = 0,$$
  giving $w_{rrr} + w_r = 4$ from the coefficient of $t$.
- **Note**: Since $u_{xx}(x, t) = w''(x - t^2)$ and $\partial_t(x - t^2) = -2t$, we have $u_{xxt} = -2t w'''(r)$, so $-u_{xxt} = +2t w'''(r)$. Thus the coefficient of $t$ is $8 + 2 w_{rrr} - 2 w_r$ rather than $8 - 2 w_{rrr} - 2 w_r$, and equating it to zero gives $w_{rrr} - w_r = -4$. The qualitative conclusion that the reduced system is incompatible remains true (`Papers.arxiv_1007_1212.parabolicWeakGroup_ansatz_incompatible`).
- **Counterexample and formalization**:
  - Counterexample: `Papers.arxiv_1007_1212.parabolicWeakGroup_printed_sign_counterexample` evaluates `bbmResidual` for $w(r) = r^3 / 6$ at $(x, t) = (1, 1)$ to `10`, whereas the printed polynomial evaluates to `6 ≠ 10`.
  - Adjusted formulation: `Papers.arxiv_1007_1212.bbmResidual_parabolicWeakGroup_ansatz`.

---

### 2. Completeness of the non-classical determining system for `\eta = 1` (Section 4.1, `Ma-0901.tex`, lines 248–261)

- **Printed statement**: Under the normalization $\eta = 1$, equating coefficients in eq. (4.6) is stated to yield the complete determining equations $\xi_x = \xi_t = \xi_u = 0$ and $\varphi = 0$, so that $\xi = c_1, \varphi = 0$ and the non-classical symmetries in the case $\eta = 1$ are spanned by $\sigma_1 = u_x + u_t$, $\sigma_2 = u_x$, and $\sigma_3 = u_t$.
- **Note**: While $\sigma_1, \sigma_2, \sigma_3$ are indeed non-classical symmetries (`isNonclassicalBBMSymmetryOn_bbmSigma1`, `isNonclassicalBBMSymmetryOn_bbmSigma2`, `isNonclassicalBBMSymmetryOn_bbmSigma3`), the scaling-type vector field $X_{\mathrm{scale}} = \partial_t - \frac{u + 1}{t} \partial_u$ has $\eta = 1$ and $\varphi(x, t, u) = -(u + 1)/t \neq 0$, and satisfies the non-classical symmetry condition on $\{p \in \mathbb{R}^2 \mid t \neq 0\}$.
- **Counterexample and formalization**:
  - Counterexample: `Papers.arxiv_1007_1212.bbmScalingEtaOne_phi_ne_zero` and `Papers.arxiv_1007_1212.isNonclassicalBBMSymmetryOn_bbmScalingEtaOne`.

---

### 3. Sign in the traveling-wave ODE for `\sigma_1 = u_x + u_t` (Section 4.1, Case I, Item 1, `Ma-0901.tex`, lines 266–268)

- **Printed statement**: Substituting $u = F(x - t)$ into the BBM equation yields $F F' - F''' = 0$.
- **Note**: For $u(x, t) = F(x - t)$, we have $u_t = -F'$, $u_x = F'$, $u u_x = F F'$, and $-u_{xxt} = +F'''$, so $u_t + u_x + u u_x - u_{xxt} = F''' + F F'$.
- **Counterexample and formalization**:
  - Counterexample: `Papers.arxiv_1007_1212.bbmSigma1FalseProfile_satisfies_paperODE` and `Papers.arxiv_1007_1212.bbmSigma1FalseProfile_not_isBBMSolution` show that $F_{\mathrm{paper}}(r) = 1 - 3\,\mathrm{sech}^2(r/2)$ solves $F F' - F''' = 0$ everywhere yet fails to solve the BBM equation.
  - Adjusted formulation: `Papers.arxiv_1007_1212.isBBMSolution_sub_travelingWave_iff` proves equivalence with $F''' + F F' = 0$, and `Papers.arxiv_1007_1212.bbmSolitonSubTravel_isBBMSolution` exhibits the solitary-wave solution $u(x, t) = -1 + 3\,\mathrm{sech}^2((x - t)/2)$.

---

### 4. Spatially constant solutions for `\sigma_2 = u_x` (Section 4.1, Case I, Item 2, `Ma-0901.tex`, lines 269–271)

- **Printed statement**: Substituting $\sigma_2(u) = u_x = 0$ gives $u = F(t)$ for an arbitrary $F$, and from eq. (1.1) the paper concludes $u = 0$.
- **Note**: Substituting $u(x, t) = F(t)$ into the BBM equation yields $F'(t) = 0$, whose general solution is any constant $u(x, t) = c$ ($c \in \mathbb{R}$), not solely $u = 0$.
- **Counterexample and formalization**:
  - Counterexample: `Papers.arxiv_1007_1212.one_isBBMSolution_sigma2_nonzero` proves that $u(x, t) = 1$ satisfies $\sigma_2(u) = 0$ and is a global BBM solution with $u \neq 0$.
  - Adjusted formulation: `Papers.arxiv_1007_1212.isBBMSolution_timeOnly_iff`.

---

### 5. Spurious `F'''` term for stationary profiles `\sigma_3 = u_t` (Section 4.1, Case I, Item 3, `Ma-0901.tex`, lines 272–275)

- **Printed statement**: Substituting $\sigma_3(u) = u_t = 0$ gives $u = F(x)$, and from eq. (1.1) $F$ is stated to satisfy $F' + F F' + F''' = 0$.
- **Note**: Because $u(x, t) = F(x)$ is independent of $t$, the mixed derivative $u_{xxt}$ vanishes identically, so substituting into the BBM equation yields $F'(x) + F(x) F'(x) = 0$ (which holds for every constant $F$, and only for constants).
- **Counterexample and formalization**:
  - Counterexample: `Papers.arxiv_1007_1212.bbmSigma3FalseProfile_satisfies_paperODE` and `Papers.arxiv_1007_1212.bbmSigma3FalseProfile_not_isBBMSolution` show that $F_3(x) = -2 + 3\,\mathrm{sech}^2(x/2)$ satisfies $F' + F F' + F''' = 0$ everywhere yet fails to solve the BBM equation.
  - Adjusted formulation: `Papers.arxiv_1007_1212.isBBMSolution_spaceOnly_iff`.

---

### 6. Case II (`\eta = 0, \xi = 1`) rational ansatz `u(x, t) = x / (c - 2t) + F(t)` (Section 4.1, `Ma-0901.tex`, lines 285–289)

- **Printed statement**: Assuming $\varphi = \varphi(x, t)$ in Case II ($\eta = 0, \xi = 1$, $u_x = \varphi$), the paper writes $\varphi = 1/(c - 2x)$ (line 287) and deduces that $u(x, t) = x/(c - 2t) + F(t)$, where $F$ is an arbitrary function, is a solution of the BBM equation (lines 288–289).
- **Note**: Substituting $u(x, t) = x/(c - 2t) + F(t)$ into the BBM equation yields
  $$\frac{3x}{(c - 2t)^2} + F'(t) + \frac{F(t) + 1}{c - 2t} = 0,$$
  which cannot vanish on any nonempty open set because the $x$-dependent term $3x/(c - 2t)^2$ does not cancel. Instead, substituting $u_x = \varphi(t)$ directly into the BBM equation gives $\varphi'(t) + \varphi(t)^2 = 0$, i.e., $\varphi(t) = 1/(t + c)$ and $u(x, t) = x/(t + c) + F(t)$, which satisfies the BBM equation if and only if $F'(t) + (F(t) + 1)/(t + c) = 0$, i.e., $F(t) = k/(t + c) - 1$.
- **Counterexample and formalization**:
  - Counterexample: `Papers.arxiv_1007_1212.bbmResidual_caseTwo_paperFormula` and `Papers.arxiv_1007_1212.not_isBBMSolutionOn_caseTwo_paperFormula` prove that for every $c \in \mathbb{R}$, every $C^3$ function $F$, and every nonempty open subset $\Omega \subseteq \{c - 2t \neq 0\}$, $u(x, t) = x/(c - 2t) + F(t)$ is not a BBM solution on $\Omega$.
  - Adjusted formulation: `Papers.arxiv_1007_1212.bbmResidual_caseTwo_sharpAnsatz` and `Papers.arxiv_1007_1212.bbmLinearShiftSolution_isBBMSolutionOn` establish the two-parameter rational solution family $u(x, t) = (x + k)/(t + c) - 1$ on $\{t + c \neq 0\}$.

---

### 7. Section 4.2 generator notation and weak-symmetry reductions `X_2 + X_3` and `X_3` (`Ma-0901.tex`, lines 302, 331–335, 344–346)

- **Printed statements**:
  1. *(Line 302)*: The theorem statement writes $X = \xi(x,t,u)\partial_x + \eta(x,t,u)\partial_t + \eta(x,t,u)\partial_u$ (repeating $\eta$ on $\partial_u$ instead of $\varphi$), although eq. (4.9) immediately specifies $\varphi = -\frac{2}{3} c_1 u + c_3$.
  2. *(Lines 331–335, Example `X_2 + X_3 = t\partial_x + \partial_t + \partial_u`)*: From $dx/t = dt = du$, the paper writes invariants $r = t^2 - 2x$ and $w = u/t$ and states the reduced equation $(2 w_r - 2 w w_r - w_{rrr}) t^2 = 2 w_r t + 4 w_{rr} + w$.
  3. *(Lines 344–346, Example `X_3 = t\partial_x + \partial_u`)*: Substituting $r = t$ and $w = u - x/t$ into eq. (1.1), the paper writes $r w_r + w - 1 = 0$, $w = r/(r + c)$, and $u = (t x + x^2 + c x)/(t(x + c))$.
- **Discrepancies**:
  1. Along the flow $\Phi_\lambda(x, t, u) = (x + \lambda t + \lambda^2/2, t + \lambda, u + \lambda)$ of $X_2 + X_3$, the invariant dependent coordinate is $w = u - t$, whereas $u/t$ is not invariant. Substituting $u(x, t) = t w(t^2 - 2x)$ into the BBM equation gives $(2 w_r - 2 w w_r - 8 w_{rrr}) t^2 - 2 w_r t - 4 w_{rr} + w = 0$, while substituting the true invariant ansatz $u(x, t) = t + w(t^2 - 2x)$ gives $-8 w'''(r) t + (1 - 2(1 + w(r)) w'(r)) = 0$, which has no $C^3$ solution on any nonempty open set.
  2. Substituting $u(x, t) = x/t + w(t)$ into the BBM equation yields $(t w'(t) + w(t) + 1)/t = 0$, so the reduced ODE is $r w_r + w + 1 = 0$ (with $+1$, not $-1$). Its general solution is $w(t) = -1 + c/t$, giving $u(x, t) = (x + c)/t - 1$, whereas $u(x, t) = (t x + x^2 + c x)/(t(x + c))$ does not satisfy the BBM equation.
- **Counterexample and formalization**:
  - Counterexamples: `Papers.arxiv_1007_1212.not_invariant_paper_w_flowX2AddX3` (proving both that `u / t` fails invariance under `flowX2AddX3` and that `u(x, t) = t w(t^2 - 2x)` fails `IsGroupInvariantOn groupX2AddX3` whenever `w` is not identically `1`), `Papers.arxiv_1007_1212.paper_X2AddX3_ode_counterexample` (proving that for the $C^3$ profile $w(r) = 1 - r^3/6$ at $(x, t) = (1/2, 1)$, the printed ODE holds while `bbmResidual` equals `9 ≠ 0`), and `Papers.arxiv_1007_1212.paper_X3_solution_counterexample`.
  - Adjusted formulations: `Papers.arxiv_1007_1212.classicalKdVSymmetry_classification`, `Papers.arxiv_1007_1212.bbmResidual_paperAnsatz_X2AddX3`, `Papers.arxiv_1007_1212.bbmResidual_invariantAnsatz_X2AddX3`, `Papers.arxiv_1007_1212.no_bbmSolution_invariantAnsatz_X2AddX3`, `Papers.arxiv_1007_1212.bbmResidual_invariantAnsatz_X3`, `Papers.arxiv_1007_1212.sharp_X3_reduced_ode_solution`, and `Papers.arxiv_1007_1212.isBBMSolutionOn_rational_X3`.

---

### 8. Section 5 third solution transformation and shifted rational formula (`Ma-0901.tex`, lines 380, 389–395)

- **Printed statements**:
  1. *(Line 380)*: If $u = f(x, t)$ solves the BBM equation, the third transformed function is printed as
     $$u = e^{(u + 1)\varepsilon} f(x - \alpha\varepsilon, e^{-\varepsilon t} t).$$
  2. *(Lines 389–395)*: Starting from $u = (t x + x^2 + c x)/(t(x + c))$, applying the translation $(x, t) \mapsto (x - \alpha\varepsilon, t - \varepsilon)$ is stated to yield a BBM solution
     $$u = \frac{(t - \varepsilon)(x - \alpha\varepsilon) + (x - \alpha\varepsilon)^2 + c(x - \alpha\varepsilon)}{(t - \varepsilon)(x - \alpha\varepsilon + c)}.$$
- **Discrepancies**:
  1. In the scaling symmetry of the BBM equation $u_t + u_x + u u_x - u_{xxt} = 0$ (generated by $t\partial_t - (u + 1)\partial_u$), time scales by $t \mapsto e^{-\varepsilon} t$ (with constant exponent $-\varepsilon$, not $-\varepsilon t$) while $u + 1$ scales by $u + 1 \mapsto e^{-\varepsilon}(u + 1)$, giving the explicit transformation $u(x, t) = e^{-\varepsilon} f(x - \alpha\varepsilon, e^{-\varepsilon} t) + e^{-\varepsilon} - 1$. For every $\varepsilon > 0$ (including arbitrarily small $\varepsilon \ll 1$) and every $\alpha \in \mathbb{R}$, taking the constant BBM solution $f \equiv 1/\varepsilon$ reduces the printed implicit equation $u = e^{(u+1)\varepsilon} f(x - \alpha\varepsilon, e^{-\varepsilon t} t)$ to $u = e^{(u+1)\varepsilon}/\varepsilon \ge u + 1 + 1/\varepsilon > u$, which has no real solution anywhere on $\mathbb{R}^2$.
  2. Applying the oblique shift $(x, t) \mapsto (x - \alpha\varepsilon, t - \varepsilon)$ to the corrected rational family $(x + c)/t - 1$ produces the exact rational BBM solution $u(x, t) = (x - \alpha\varepsilon + c)/(t - \varepsilon) - 1$ on $\{t \neq \varepsilon\}$, whereas the printed shifted rational formula fails the BBM equation.
- **Counterexample and formalization**:
  - Counterexamples: `Papers.arxiv_1007_1212.printed_third_transform_counterexample` and `Papers.arxiv_1007_1212.printed_rational_example_counterexample`.
  - Adjusted formulations: `Papers.arxiv_1007_1212.isBBMSolution_scalingShiftRepair` and `Papers.arxiv_1007_1212.isBBMSolutionOn_rational_repair`.

## Source & Attribution

- **Title**: *Group Analysis via Weak Symmetries For Benjamin-Bona-Mahony Equation*
- **Author(s)**: Mehdi Nadjafikhah, Fatemeh Ahangari, Saeed Dodangeh
- **Copyright**: Copyright © 2010 Mehdi Nadjafikhah, Fatemeh Ahangari, Saeed Dodangeh (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1007.1212v1 (`arXiv:1007.1212v1`); International Journal of Mathematical and Computational Sciences, vol. 6, 2012, 10-15
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

All theorems in `Papers.arxiv_1007_1212` are proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) over `Mathlib` and `TauCeti`.

This formalization covers all mathematical definitions, classifications, similarity reductions, solitary-wave and rational solutions, and symmetry transformations in `Ma-0901.tex` (compiled lines 1–445 ending at `\end{document}`; Sections 1, 3, 4.1, 4.2, and 5 contain all mathematical statements in the paper, while Section 2, Section 4.3, and the Conclusions consist purely of historical background and qualitative discussion). Where printed equations in the preprint contain sign, coefficient, or implicit-formula discrepancies, the exact printed expressions are formalized with compiling counterexamples alongside sharp amended theorems (documented in `## Formalization Notes`).

## Module Structure

| Module | Paper Section | Mathematical Content |
|:--- |:--- |:--- |
| [`Basic.lean`](Papers/arxiv_1007_1212/Basic.lean) | Sections 1 & 4.1 | Partial derivative operators on `ℝ × ℝ → ℝ`, BBM and KdV-type PDE residuals and `C³` solution predicates (`IsBBMSolution`, `IsKdVTypeSolution`), exact `sech²` solitary-wave solutions (`bbmSoliton`, `kdvTypeSoliton`), `PointVectorField`, Lie characteristic, invariant surface condition, and recursive third-order jet prolongations (`prolongBBM`, `prolongKdVType`). |
| [`WeakSymmetry.lean`](Papers/arxiv_1007_1212/WeakSymmetry.lean) | Sections 3 & 5 | One-parameter point transformation groups (`OneParamPointGroup`), Olver–Rosenau strong vs. weak symmetry predicates (`IsStrongBBMSymmetry`, `IsWeakBBMSymmetry`), translation group (`shiftGroup`), scaling weak group (`scalingWeakGroup`), parabolic incompatible group (`parabolicWeakGroup`), and Section 5 solution transformations and rational solution families. |
| [`NonclassicalBBM.lean`](Papers/arxiv_1007_1212/NonclassicalBBM.lean) | Section 4.1 | Governing BBM prolongation equivalence (`prolongBBM_eq_zero_iff`), non-classical symmetry predicate (`IsNonclassicalBBMSymmetryOn`), Case I (`η = 1`) constant-coefficient generators (`bbmSigma1`, `bbmSigma2`, `bbmSigma3`), the genuinely non-classical scaling symmetry `bbmScalingEtaOne`, group-invariant ODE reductions (Items 1–3), and Case II (`η = 0`) rational solution classification (`bbmLinearShiftSolution`). |
| [`KdVSymmetries.lean`](Papers/arxiv_1007_1212/KdVSymmetries.lean) | Section 4.2 | Four-parameter classical symmetry generator `kdvSymmetry c₁ c₂ c₃ c₄` and basis `kdvX1`–`kdvX4` of the KdV-type equation (1.2), `ℝ`-linear independence, all six Lie bracket commutator relations (`lieBracket`), sufficiency (`prolongKdVType_kdvSymmetry`), and complete necessity for arbitrary `C³` point vector fields (`classicalKdVSymmetry_classification`). |
| [`KdVWeakReductions.lean`](Papers/arxiv_1007_1212/KdVWeakReductions.lean) | Section 4.2 | Weak symmetry reductions of the BBM equation using the KdV generators `X₂ + X₃` (`groupX2AddX3`, `flowX2AddX3`, `bbmResidual_paperAnsatz_X2AddX3`, `no_bbmSolution_invariantAnsatz_X2AddX3`) and `X₃` (`flowX3`, `bbmResidual_invariantAnsatz_X3`, `isBBMSolutionOn_rational_X3`). |

## Summary of Formalized Results

1. **Strong and Weak Symmetry Groups (Section 3)**:
   - Formalizes `OneParamPointGroup`, graph transformations (`IsGraphTransformOf`), solution preservation (`PreservesBBMSolutions`), similarity reduction (`AdmitsBBMSimilarityReduction`), and the two Section 3 definitions: strong symmetry group (`IsStrongBBMSymmetry`, `Ma-0901.tex:126–138`) and weak symmetry group (`IsWeakBBMSymmetry`, `Ma-0901.tex:140–143`).
   - Proves that `(x, t, u) ↦ (x + λ, t + λ, u)` (`shiftGroup`, Section 3.1, `Ma-0901.tex:156–161`) reduces the BBM equation (1.1) (`Ma-0901.tex:47–49`) to `w''' + w w' = 0` and is a strong symmetry (`isStrongBBMSymmetry_shiftGroup`).
   - Proves that `(x, t, u) ↦ (e^λ x, t, e^λ u)` (`scalingWeakGroup`, Section 3.2, `Ma-0901.tex:162–168`) reduces the BBM equation to `x (w² + w') + w = 0` (admitting `w = 0`), fails to preserve `bbmSoliton` (`bbmResidual_scalingWeakGroup_soliton_ne_zero`), and is therefore a weak symmetry (`isWeakBBMSymmetry_scalingWeakGroup`).
   - Proves that `(x, t, u) ↦ (x + 2 λ t + λ², t + λ, u + 8 λ t + 4 λ²)` (`parabolicWeakGroup`, Section 3.3, `Ma-0901.tex:169–178`) yields the overdetermined polynomial residual `w w' + w' + (8 + 2 w''' - 2 w') t + 4 w' t² = 0` (`bbmResidual_parabolicWeakGroup_ansatz`), which has no `C³` solution on any nonempty open domain (`parabolicWeakGroup_ansatz_incompatible`).
2. **Non-Classical Symmetries of BBM (Section 4.1)**:
   - Proves equivalence between vanishing of the third-order BBM prolongation and the governing compatibility equation (4.6) `φ^t = φ^{xxt} - (u + 1) φ^x - φ u_x` (`prolongBBM_eq_zero_iff`, `Ma-0901.tex:204–238`).
   - Formalizes the Section 4.1 Proposition (`Ma-0901.tex:256–261`) and eq. (4.7) verifying that `bbmSigma1` (`isNonclassicalBBMSymmetryOn_bbmSigma1`), `bbmSigma2` (`isNonclassicalBBMSymmetryOn_bbmSigma2`), and `bbmSigma3` (`isNonclassicalBBMSymmetryOn_bbmSigma3`) are non-classical symmetries, and establishes that `bbmScalingEtaOne` (`∂_t - ((u + 1)/t) ∂_u`) is an additional non-classical symmetry on `{t ≠ 0}` with `η = 1` and `φ ≠ 0` (`isNonclassicalBBMSymmetryOn_bbmScalingEtaOne`, `Ma-0901.tex:248–261`).
   - Establishes the exact reduced ODEs and solution classifications for `u = F(x - t)` (`isBBMSolution_sub_travelingWave_iff`, `Ma-0901.tex:266–268`, with solitary-wave profile `-1 + 3 sech²((x - t)/2)`), `u = F(t)` (`isBBMSolution_timeOnly_iff`, `Ma-0901.tex:269–271`), `u = F(x)` (`isBBMSolution_spaceOnly_iff`, `Ma-0901.tex:272–275`), and the Case II (`η = 0`) two-parameter rational family `u(x, t) = (x + k)/(t + c) - 1` (`bbmLinearShiftSolution_isBBMSolutionOn`, `Ma-0901.tex:276–289`).
3. **Classical Symmetries of the KdV-Type Equation and BBM Weak Reductions (Section 4.2)**:
   - Formalizes the Section 4.2 Theorem (`Ma-0901.tex:301–309`, eq. (4.9)) for the KdV-type equation (1.2) (`Ma-0901.tex:52–54`), proving both sufficiency (`prolongKdVType_kdvSymmetry`, `kdvSymmetry_isClassicalSymmetry`) and complete necessity (`classicalKdVSymmetry_classification`) of the 4-dimensional Lie algebra spanned by `kdvX1`–`kdvX4`.
   - Formalizes the Section 4.2 Corollary (`Ma-0901.tex:313–320`, eq. (4.10)) via spanning (`kdvSymmetry_eq_linearComb`), `ℝ`-linear independence (`kdvGenerators_linearIndependent_family`), and all six Lie bracket relations (`lieBracket_kdvX1_kdvX2`–`lieBracket_kdvX3_kdvX4`).
   - Analyzes the weak symmetry reductions generated by `X₂ + X₃` (`Ma-0901.tex:328–336`: `not_invariant_paper_w_flowX2AddX3`, `paper_X2AddX3_ode_counterexample`, `no_bbmSolution_invariantAnsatz_X2AddX3`) and `X₃` (`Ma-0901.tex:338–346`: `isBBMSolutionOn_invariantAnsatz_X3_iff`, `isBBMSolutionOn_rational_X3`).
4. **Solution Transformations (Section 5)**:
   - Formalizes the Section 5 Theorem (`Ma-0901.tex:375–382`) and examples (`Ma-0901.tex:384–396`), proving global BBM solution invariance under spatial translation `f(x - ε, t)` (`isBBMSolution_spatialShift`), oblique translation `f(x - α ε, t - ε)` (`isBBMSolution_galileanShift`), and the time-rescaled affine transformation `e^{-ε} f(x - α ε, e^{-ε} t) + e^{-ε} - 1` (`isBBMSolution_scalingShiftRepair`, alongside `printed_third_transform_counterexample`), together with the shifted rational BBM solution family `u(x, t) = (x - α ε + c)/(t - ε) - 1` on `{t ≠ ε}` (`isBBMSolutionOn_rational_repair`).
