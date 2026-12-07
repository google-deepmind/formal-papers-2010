# The General Solutions of Linear ODE and Riccati Equation by Integral Series (`arXiv:1006.4804v4`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yimin Yan's preprint on variable-coefficient linear ordinary differential
equations and rectangular matrix Riccati equations solved via Peano–Baker (time-ordered Dyson)
integral series $\mathcal{E}(X)$ and $\mathcal{F}(X)$.

## Formalization Notes

The notes below record the compiled-source statement discrepancies identified during the Lean 4
formalization of Yimin Yan, *The General Solutions of Linear ODE and Riccati Equation by Integral
Series* (`arXiv:1006.4804v4`, compiled LaTeX source `LODE-dan.tex`,
dated `2011-08-15`). Every counterexample below satisfies all standing boundedness and
integrability hypotheses of the preprint on concrete matrix spaces and is machine-checked in
[`Errata.lean`](Papers/arxiv_1006_4804/Errata.lean) under namespace `Papers.arxiv_1006_4804`.

### 1. Missing Local-Invertibility Hypotheses and Swapped Dual Initial Block in Theorem 2.2

- **Source location**: `LODE-dan.tex`, Section 2, Theorem 2.2 (Eqs. (6)–(10));
  Section 4.1, Eqs. (36)–(40) (especially Eq. (40), line 578).
- **Statement discrepancy (finite-time blow-up)**: Theorem 2.2 states that for
  arbitrary bounded integrable coefficients $A, B, P, Q$ on $[0, b]$ and arbitrary initial value
  $W(0) = W_0$, the matrix Riccati equation $W' + W P W + W B - A W - Q = 0$ (Eq. (6)) has global
  solution $W = W_1 W_2^{-1} = U_2^{-1} U_1$ (Eqs. (7) and (9)) on $[0, b]$. In the proof
  (Section 4.1, Eq. (32), line 528), $W_2$ is inverted via $W_2 = \mathcal{E}(P W + B)$ assuming
  $W$ already exists on $[0, b]$. Without an invertibility hypothesis on the Radon denominator
  $W_2(x)$ (equivalently $U_2(x)$) throughout $[0, b]$, global solutions on $[0, b]$ need not exist
  because finite-time blow-up can occur whenever $\det W_2(x) = 0$.
- **Lean counterexamples** (`Papers.arxiv_1006_4804.Matrix.erratum_th_Riccati_blowup` in
  [`Errata.lean`](Papers/arxiv_1006_4804/Errata.lean)):
  1. On `[0, 2]` with $1 \times 1$ constant coefficients $A = B = Q = 0$, $P = 1$, and $W_0 = -1$,
     $W_2(1) = 0$ and $U_2(1)$ is non-invertible, so no Carathéodory solution exists on `[0, 2]`
     (in fact, $W(x) = -(1 - x)^{-1}$ blows up as $x \to 1^-$).
  2. On `[0, 2]` with $1 \times 1$ constant coefficients $A = B = 0$, $P = 1$, $Q = -1$, and
     $W_0 = 0$, $W_2(\pi / 2) = \cos(\pi / 2) = 0$ and no Carathéodory solution exists on `[0, 2]`
     ($W(x) = -\tan x$ blows up at $x = \pi / 2 \in (0, 2)$).
- **Statement discrepancy (dual initial row block `[I, W|_{x=0}]`)**: Eq. (10) states
  $[U_1, U_2] = [I, W|_{x=0}] \cdot \mathcal{F}(\begin{smallmatrix}-B & P\\ Q & -A\end{smallmatrix})$,
  and Eq. (40) (line 578) similarly writes the constant swapped row block $[I, W|_{x=0}]$ on the
  right-hand side of the differential equation
  $\frac{d}{dx}[U_1, U_2] = [I, W|_{x=0}] \cdot \bigl(\begin{smallmatrix}-B & P\\ Q & -A\end{smallmatrix}\bigr)$
  in place of $[U_1, U_2]$. For rectangular $n \times m$ matrices with $n \neq m$, $[I, W_0]$ has
  incompatible column-block dimensions against the $(m + n) \times (m + n)$ matrix
  $\mathcal{F}(\begin{smallmatrix}-B & P\\ Q & -A\end{smallmatrix})$. Even when $n = m = 1$, taking
  $A = B = P = Q = 0$ and $W_0 = 2 \cdot I_1$ yields $U_1 = I_1$, $U_2 = 2 \cdot I_1$, and
  $U_2^{-1} U_1 = \tfrac{1}{2} I_1 \neq W_0$ at $x = 0$ and throughout `[0, 1]`. The dimensionally
  and initially consistent row block is $[W_0, I_n]$, giving $U_1(0) = W_0$, $U_2(0) = I_n$, and
  $U_2(0)^{-1} U_1(0) = W_0$.
- **Lean counterexamples**: `Papers.arxiv_1006_4804.Matrix.erratum_th_Riccati_dual_initial_block`
  and `Papers.arxiv_1006_4804.Matrix.erratum_th_Riccati_dual_rectangular` in
  [`Errata.lean`](Papers/arxiv_1006_4804/Errata.lean).
- **Amended statements**: `Papers.arxiv_1006_4804.Matrix.th_Riccati_local` (unconditional local
  existence on `[0, δ]` for some `δ ∈ (0, b]`),
  `Papers.arxiv_1006_4804.Matrix.th_Riccati_radon_iff` (full iff characterization on `[0, x₀]`
  under `∀ x ∈ [0, x₀], IsUnit (W₂ x)`), and
  `Papers.arxiv_1006_4804.Matrix.th_Riccati_classical` in [`Riccati.lean`](Papers/arxiv_1006_4804/Riccati.lean).

### 2. Non-Existence of Particular Solutions and Non-Invertible Denominators in Theorem 4.1

- **Source location**: `LODE-dan.tex`, Section 4.2, Theorem 4.1 (Eqs. (48)–(50)) and
  proof Eq. (61) (lines 762–766).
- **Note**:
  1. Theorem 4.1 assumes that the zero-initial-value Riccati problem ($Y(0) = 0$) admits
     a solution $Y$ on all of $[0, b]$ under the standing bounded-integrable hypotheses of
     Theorem 2.2. As shown by $n = m = 1$, $A = B = 0$, $P = 1$, $Q = -1$ on
     $[0, 2]$, $Y(x) = -\tan x$ blows up at $x = \pi / 2 \in (0, 2)$ even while other initial data
     such as $W_0 = 1$ remain smooth on `[0, 2]`
     (`Papers.arxiv_1006_4804.Matrix.tanBlowup_smoothGlobal_witness`).
  2. Even when $Y$ exists globally on $[0, b]$ (e.g., $Y \equiv 0$ when $Q = 0$), the Möbius
     denominator $M(x) = I_m + (\int_0^x R(t)\,dt) W_0$ can become singular at some interior point
     without vanishing identically on $[0, b]$, contradicting the claim in the proof of Theorem 4.1
     (Eq. (61), lines 762–766) that non-invertibility of $I_m + (\int_0^x R(t)\,dt) W_0$ would
     imply $I_m + (\int_0^x R(t)\,dt) W_0 \equiv 0$.
- **Lean counterexamples** (`Papers.arxiv_1006_4804.Matrix.erratum_r_ps_Y_nonexistence` and
  `Papers.arxiv_1006_4804.Matrix.erratum_r_ps_singular_nonzero` in
  [`Errata.lean`](Papers/arxiv_1006_4804/Errata.lean)):
  1. For $1 \times 1$ constant coefficients $A = B = 0$, $P = 1$, $Q = -1$, no Carathéodory
     solution $Y$ with $Y(0) = 0$ exists on `[0, 2]`.
  2. For $1 \times 1$ constant coefficients $A = B = Q = 0$, $P = 1$, $W_0 = -1$ (so $Y \equiv 0$,
     $R \equiv 1$), $M(x) = (1 - x) I_1$ satisfies $M(0) = I_1 \neq 0$ yet $M(1) = 0$, and no
     Carathéodory solution $W$ with $W(0) = -1$ exists on `[0, 2]`. Similarly, for the rectangular
     $1 \times 2$ system $A = B = Q = 0$, $P = [[1], [0]]$, $W_0 = [[-1, 1]]$, $\det M(0) = 1 \neq 0$
     yet $\det M(1) = 0$.
- **Formalized statement**: `Papers.arxiv_1006_4804.Matrix.th_r_ps_mobius_iff` in
  [`Riccati.lean`](Papers/arxiv_1006_4804/Riccati.lean), assuming existence of $Y$ on $[0, x_0]$ and characterizing
  existence of $W$ on $[0, x_0]$ by pointwise invertibility of $I_m + (\int_0^x R(t)\,dt) W_0$
  (equivalently $I_n + W_0 \int_0^x R(t)\,dt$) on $[0, x_0]$.

### 3. Omitted Integral and Initial Determinant in Proof Eqs. (15)–(16)

- **Source location**: `LODE-dan.tex`, Section 3.1, proof of Theorem 3.1(2),
  Eqs. (15)–(16) (lines 315–322).
- **Note**: As a general form of Abel's identity, Eqs. (15)–(16) state that
  $\frac{d}{dx} W = B W$ implies $\det W = e^{\mathrm{tr}\,B}$, omitting both the integral
  $\int_0^x$ in the exponent and the initial determinant factor $\det W(0)$.
- **Lean counterexamples** (`Papers.arxiv_1006_4804.Matrix.erratum_able_omits_integral_and_initial`
  in [`Errata.lean`](Papers/arxiv_1006_4804/Errata.lean)): for $n = 1$ and $B = I_1$:
  1. $W_1(x) = e^x I_1$ satisfies $W_1'(x) = B W_1(x)$ and $W_1(0) = I_1$, yet
     $\det W_1(2) = e^2 \neq e^1 = e^{\mathrm{tr}\,B}$.
  2. $W_2(x) = 2 e^x I_1$ satisfies $W_2'(x) = B W_2(x)$, yet
     $\det W_2(1) = 2 e^1 \neq e^1 = e^{\mathrm{tr}\,B}$ and
     $\det W_2(0) = 2 \neq e^1$.
- **Amended statements**: `Papers.arxiv_1006_4804.Matrix.abel_formula_det` and
  `Papers.arxiv_1006_4804.Matrix.abel_formula_det_caratheodory` in
  [`IntegralSeries.lean`](Papers/arxiv_1006_4804/IntegralSeries.lean) prove $\det W(x) = e^{\int_0^x \mathrm{tr}\,B(t)\,dt} \det W(0)$.

### Minor Typographical and Convention Notes

- **Typographical duplications**: In Section 4.2 (`LODE-dan.tex`, Eqs. (49), (59), (60), (61), and
  (62)), `\int_0^x R(t)(t) dt` appears in place of `\int_0^x R(t) dt`; in the proof of Theorem 4.1
  (before Eq. (60), line 756), `U|_{x=0} = Y|_{x=0} = W|_{x=0}` appears in place of
  `U|_{x=0} = W|_{x=0} - Y|_{x=0} = W|_{x=0}` (since $Y|_{x=0} = 0$).
- **Routine conventions**: In Section 1 (Eqs. (1)–(3)), the companion matrix
  equivalence requires $n \ge 1$ and nondegenerate interval $b > 0$; in Section 4.2 (remark after
  Eq. (62), line 780), the zero-forcing equivalence $Y \equiv 0 \iff Q = 0$ for bounded integrable
  $Q$ holds Lebesgue-almost everywhere on $[0, x_0]$ (and pointwise when $x_0 > 0$ and $Q$ is
  continuous).

## Source & Attribution

- **Title**: *The General Solutions of Linear ODE and Riccati Equation by Integral Series* (listed in
  the arXiv source metadata as *The General Solutions of Linear ODE and Riccati Equation*)
- **Author**: Yimin Yan
- **Copyright**: Copyright © 2011 Yimin Yan (no explicit copyright line appears in `LODE-dan.tex`;
  copyright is retained by the author under the CC BY 3.0 license below)
- **Source**: <https://arxiv.org/abs/1006.4804> (`arXiv:1006.4804v4`, staged preprint
  `LODE-dan.tex`, dated `2011-08-15`; no external DOI or journal
  reference supplied)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0),
  <https://creativecommons.org/licenses/by/3.0/> (legalcode:
  <https://creativecommons.org/licenses/by/3.0/legalcode>)
- **Disclaimer of Warranties**: Both the source preprint and this adapted formalization are provided
  as-is without warranties, as set forth in Sections 5–6 of the CC BY 3.0 legalcode
  (<https://creativecommons.org/licenses/by/3.0/legalcode>).
- **Modifications / Adaptation Notice**: The Lean 4 formalization files
  (`Papers/arxiv_1006_4804.lean`, `Papers/arxiv_1006_4804/*.lean`) and companion notes
  (`README.md`) are an AI-generated adaptation translating the mathematical definitions,
  statements, and proofs of the preprint into Lean 4, including explicit denominator-invertibility
  hypotheses, dual initial-row dimension repairs, and machine-checked counterexamples documented in
  `## Formalization Notes`. No endorsement by or affiliation with the original author is implied.

## Scope

- **Mathematical generality**: All main results are proved both in the Carathéodory setting
  (bounded Bochner-integrable matrix/operator paths on compact intervals `[0, b]`, matching the
  paper's standing bounded-integrable hypothesis) and in the classical $C^1$ setting
  (`ContinuousOn` coefficients and pointwise `HasDerivWithinAt` / `iteratedDerivWithin`).
- **Coverage & amended statements**: Every formal mathematical statement in the compiled preprint
  (Eqs. (1)–(4), Theorem 2.1, Theorem 2.2, Theorem 3.1, Theorem 3.2, and Theorem 4.1) is
  formalized. The passing mention of Bessel and Legendre equations in Section 1 item 2 appears as
  historical motivation for special-function theory rather than a formal theorem of the paper. Three
  compiled-source statement discrepancies are documented and disproved on genuine matrix types in
  `## Formalization Notes` and [`Errata.lean`](Papers/arxiv_1006_4804/Errata.lean), with amended statements formalized in
  [`IntegralSeries.lean`](Papers/arxiv_1006_4804/IntegralSeries.lean) and [`Riccati.lean`](Papers/arxiv_1006_4804/Riccati.lean).

## Module Overview

- [`Defs.lean`](Papers/arxiv_1006_4804/Defs.lean): companion matrix `Papers.arxiv_1006_4804.ODE.companionMatrix`, forcing
  column `ODE.companionForcing`, derivative jet `ODE.companionVector`, regularity transfer, and exact
  classical and Carathéodory equivalences (`0 < n`, `0 < b`) between $n$-th order scalar linear ODEs
  (Eq. (1)) and $n \times n$ matrix systems (Eq. (2)), with an explicit `u'' + u = 0` (`Real.cos`)
  witness.
- [`IntegralSeries.lean`](Papers/arxiv_1006_4804/IntegralSeries.lean): Section 1.1 series expansions (Eq. (4)), commutative
  exponential identity, entrywise bounded-integrable characterization, and Section 3.1 Theorem 3.1
  (uniform convergence, five-part Liouville–Jacobi determinant chain Eq. (12), two-sided reciprocal
  identities Eqs. (13) and (22), and repaired Abel determinant formulas cf. Eqs. (15)–(16)), plus a
  non-commuting `2 × 2` witness.
- [`LinearODE.lean`](Papers/arxiv_1006_4804/LinearODE.lean): Section 1 constant-coefficient matrix exponential formula,
  Theorem 2.1 (Eq. (5)) for general matrix systems and $n$-th order scalar ODEs, Theorem 3.2
  (Eqs. (24)–(25)) for two-sided matrix Sylvester equations $U' = A U + U B + P$, and an explicit
  forced `u'' + u = 1` witness.
- [`Riccati.lean`](Papers/arxiv_1006_4804/Riccati.lean): amended Theorem 2.2 (Eqs. (6)–(10), (36)–(40); dual Radon block
  linearizations, local Carathéodory existence on `[0, δ]`, full invertibility equivalence on
  `[0, x₀]`, algebraic compatibility, determinant link, and $C^1$ regularity), amended Theorem 4.1
  (Eqs. (48)–(50), (62); Möbius superposition around $Y$ with $Y(0) = 0$ and zero-forcing dichotomy),
  and nondegenerate `1 × 2` rectangular and trigonometric witnesses.
- [`Errata.lean`](Papers/arxiv_1006_4804/Errata.lean): formal counterexamples on genuine matrix types witnessing the three
  compiled-source discrepancies and verifying the amended formulas on those counterexamples.

Reusable Peano–Baker series, variation-of-parameters, Sylvester, nilpotent-block, and rectangular
matrix Riccati machinery lives in:

- `PaperLib.Analysis.ODE.PeanoBaker.Caratheodory`
- `PaperLib.Analysis.ODE.PeanoBaker.LinearSystem`
- `PaperLib.Analysis.ODE.PeanoBaker.MatrixRiccati`
- `PaperLib.Analysis.ODE.PeanoBaker.RiccatiMobius`

## Paper-to-Lean Correspondence

| Compiled source (`LODE-dan.tex`) | Mathematical content | Lean declarations (`Papers.arxiv_1006_4804.*`) |
|:--- |:--- |:--- |
| Section 1 (Eqs. (1)–(3)) | Companion reduction of $n$-th order scalar ODE | `ODE.companionMatrix`, `ODE.isClassicalScalarODESolOn_iff_companion`, `ODE.isScalarLinearODESolOn_iff_companion` |
| Section 1 (item 1, unnumbered display) | Constant-coefficient exponential solution | `Matrix.constCoeff_matrixODE_caratheodory_iff`, `Matrix.constCoeff_matrixODE_classical` |
| Section 1.1 (Eq. (4)) | Integral series $\mathcal{E}$, $\mathcal{F}$, commuting case, entrywise test | `PeanoBaker.dysonSeriesLeft_series_expansion`, `PeanoBaker.dysonSeries_commute_exp`, `PeanoBaker.matrix_isBoundedIntegrableOn_iff_entrywise` |
| Section 2 & 3.2 (Theorem 2.1, Eq. (5)) | Inhomogeneous matrix & $n$-th order scalar ODE solution | `Matrix.th_ODE_caratheodory_iff`, `Matrix.th_ODE_classical`, `ODE.th_ODE_scalar_caratheodory_iff`, `ODE.th_ODE_scalar_classical_iff` |
| Section 2 & 4.1 (Theorem 2.2, Eqs. (6)–(10), (36)–(40)) | Matrix Riccati dual Radon linearization (repaired) | `Matrix.th_Riccati_local`, `Matrix.th_Riccati_radon_iff`, `Matrix.th_Riccati_classical` |
| Section 3.1 (Theorem 3.1, Eqs. (11)–(13), (15)–(16), (22)) | Convergence, determinant chain, reversibility | `PeanoBaker.th_property_convergent`, `Matrix.th_property_det`, `PeanoBaker.th_property_reversible`, `Matrix.abel_formula_det` |
| Section 3.2 (Theorem 3.2, Eqs. (24)–(25)) | Two-sided matrix ODE $U' = A U + U B + P$ | `Matrix.general_ODE_caratheodory_iff`, `Matrix.general_ODE_classical` |
| Section 4.2 (Theorem 4.1, Eqs. (48)–(50), (61)–(62)) | Particular-solution Möbius formula & zero dichotomy (repaired) | `Matrix.th_r_ps_mobius_iff`, `Matrix.th_r_ps_zero_dichotomy` |
