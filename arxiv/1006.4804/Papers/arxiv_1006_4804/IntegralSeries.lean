module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yimin Yan, "The General Solutions of Linear ODE and Riccati Equation by Integral Series",
arXiv:1006.4804v4 (staged 2011-08-15), https://arxiv.org/abs/1006.4804v4. Original paper
copyright (c) 2011 Yimin Yan, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Analysis.ODE.PeanoBaker.Caratheodory

import PaperLib.Analysis.ODE.Caratheodory
import PaperLib.Analysis.ODE.Wronskian

/-!
# Integral Series $\mathcal{E}(X)$ and $\mathcal{F}(X)$ and Their Fundamental Properties

This module formalizes Section 1.1 (Eq. (4)) and Section 3.1 (Theorem 3.1, Eqs. (11)–(13),
(15)–(16), (22)) of Yimin Yan, *The General Solutions of Linear ODE and Riccati Equation by
Integral Series* (`arXiv:1006.4804v4`), directly in terms of the left and right time-ordered Dyson
series `PeanoBaker.dysonSeriesLeft` ($\mathcal{E}$) and `TauCeti.dysonSeries` ($\mathcal{F}$):

1. **Series expansions, low-order iterated integrals, and commutative exponential (Eq. (4))**:
   - `PeanoBaker.dysonSeriesLeft_series_expansion` and `PeanoBaker.dysonSeries_series_expansion`:
     infinite series representations, initial values at `0`, and explicit `k = 0, 1, 2, 3` iterated
     integral identities.
   - `PeanoBaker.dysonSeries_commute_exp` and `Matrix.dysonSeries_commute_exp_matrix`:
     identification of $\mathcal{E}[X(x)]$ and $\mathcal{F}[X(x)]$ with $\exp(\int_0^x X(t)\,dt)$
     when $X(t)$ commutes with $\int_0^t X(s)\,ds$.
   - `PeanoBaker.matrix_isBoundedIntegrableOn_iff_entrywise`: entrywise characterization of
     bounded integrable matrix paths on `[0, b]`.
2. **Differential and Volterra integral equations (Eq. (11))**:
   - `PeanoBaker.integralSeries_diffEq_volterra_and_ae` and
     `PeanoBaker.integralSeries_hasDerivWithinAt_of_continuousOn`: Volterra integral equations,
     absolute continuity, a.e. `HasDerivAt`, and pointwise `HasDerivWithinAt` under `ContinuousOn`.
3. **Theorem 3.1**:
   - `PeanoBaker.th_property_convergent`: factorial bounds, `Summable`, uniform convergence of
     partial sums (`TendstoUniformlyOn`), and `ContinuousOn` on `[0, b]`.
   - `Matrix.th_property_det` (Eq. (12)): full 5-part determinant identity chain linking
     $\det \mathcal{E}(A)$, $\det \mathcal{F}(A)$, $\det \exp(\int_0^x A)$,
     $\exp(\int_0^x \mathrm{tr}\,A)$, and $\exp(\mathrm{tr} \int_0^x A)$, together with the
     repaired general Abel formulas `Matrix.abel_formula_det` and
     `Matrix.abel_formula_det_caratheodory` (cf. Eqs. (15)–(16)).
   - `PeanoBaker.th_property_reversible` (Eqs. (13) and (22)): all four reciprocal identities and
     unit status on `[0, b]`.
4. **Concrete `2 × 2` witness**:
   - `Matrix.nonCommutingUpper_th_property_witness`: verification of Eq. (12) and Eqs. (13)/(22)
     on the non-constant, non-commuting path `Matrix.nonCommutingUpperPath` on `[0, 1]`.

## Main declarations

* `Papers.arxiv_1006_4804.PeanoBaker.dysonSeriesLeft_series_expansion`,
  `Papers.arxiv_1006_4804.PeanoBaker.dysonSeries_series_expansion`,
  `Papers.arxiv_1006_4804.PeanoBaker.dysonSeries_commute_exp`,
  `Papers.arxiv_1006_4804.PeanoBaker.matrix_isBoundedIntegrableOn_iff_entrywise`.
* `Papers.arxiv_1006_4804.PeanoBaker.integralSeries_diffEq_volterra_and_ae`,
  `Papers.arxiv_1006_4804.PeanoBaker.integralSeries_hasDerivWithinAt_of_continuousOn`.
* `Papers.arxiv_1006_4804.PeanoBaker.th_property_convergent`,
  `Papers.arxiv_1006_4804.PeanoBaker.th_property_reversible`.
* `Papers.arxiv_1006_4804.Matrix.dysonSeries_commute_exp_matrix`,
  `Papers.arxiv_1006_4804.Matrix.th_property_det`,
  `Papers.arxiv_1006_4804.Matrix.abel_formula_det`,
  `Papers.arxiv_1006_4804.Matrix.abel_formula_det_caratheodory`,
  `Papers.arxiv_1006_4804.Matrix.nonCommutingUpper_th_property_witness`.

## Source correspondence

* `LODE-dan.tex`:
  - Section 1.1 (Eq. (4) and following unnumbered display):
    `PeanoBaker.dysonSeriesLeft_series_expansion`, `PeanoBaker.dysonSeries_series_expansion`,
    `PeanoBaker.dysonSeries_commute_exp`,
    `PeanoBaker.matrix_isBoundedIntegrableOn_iff_entrywise`.
  - Section 3.1 (Eq. (11), Theorem 3.1, Eq. (12), Eqs. (13) and (22), Eqs. (15)–(16)):
    `PeanoBaker.integralSeries_diffEq_volterra_and_ae`,
    `PeanoBaker.integralSeries_hasDerivWithinAt_of_continuousOn`,
    `PeanoBaker.th_property_convergent`, `Matrix.th_property_det`, `Matrix.abel_formula_det`,
    `Matrix.abel_formula_det_caratheodory`, `PeanoBaker.th_property_reversible`.

## Formalization notes

* In the proof of Theorem 3.1(2) (`LODE-dan.tex`, Eqs. (15)–(16), lines 315–322), the statement of
  Abel's formula omits the integral over $[0, x]$ in the exponent and the initial determinant factor
  $\det W(0)$, writing $\det W = e^{\mathrm{tr} B}$ instead of
  $\det W(x) = e^{\int_0^x \mathrm{tr} B(t)\,dt} \det W(0)$. `Matrix.abel_formula_det` and
  `Matrix.abel_formula_det_caratheodory` formalize the corrected identity.
-/

public section

namespace Papers.arxiv_1006_4804

open Filter MeasureTheory Set
open scoped Interval Matrix Matrix.Norms.Operator Nat Topology

noncomputable section

namespace PeanoBaker

open _root_.PeanoBaker _root_.TauCeti

/-! ### 1. Series expansions, low-order terms, and commutative exponential (Eq. (4)) -/

section SeriesExpansion

variable {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]

/-- **Left integral series expansion (Eq. (4) for $\mathcal{E}$)**:
`PeanoBaker.dysonSeriesLeft X x` is the infinite sum of `PeanoBaker.dysonTermLeft X k x`,
evaluates to `1` at `0`, and its `k = 0, 1, 2, 3` terms expand into the explicit nested interval
integrals in Eq. (4). -/
theorem dysonSeriesLeft_series_expansion (X : ℝ → B) (x : ℝ) :
    dysonSeriesLeft X x = ∑' k : ℕ, dysonTermLeft X k x ∧
      dysonSeriesLeft X 0 = 1 ∧
      dysonTermLeft X 0 x = 1 ∧
      dysonTermLeft X 1 x = ∫ t in (0 : ℝ)..x, X t ∧
      dysonTermLeft X 2 x = ∫ t in (0 : ℝ)..x, X t * ∫ s in (0 : ℝ)..t, X s ∧
      dysonTermLeft X 3 x =
        ∫ t in (0 : ℝ)..x, X t * ∫ s in (0 : ℝ)..t, X s * ∫ ξ in (0 : ℝ)..s, X ξ := by
  have h1 : ∀ y : ℝ, dysonTermLeft X 1 y = ∫ t in (0 : ℝ)..y, X t := fun y ↦ by
    rw [dysonTermLeft_succ]
    simp only [dysonTermLeft_zero, mul_one]
  have h2 : ∀ y : ℝ, dysonTermLeft X 2 y = ∫ t in (0 : ℝ)..y, X t * ∫ s in (0 : ℝ)..t, X s :=
    fun y ↦ by
      rw [dysonTermLeft_succ]
      simp_rw [h1]
  have h3 : dysonTermLeft X 3 x =
      ∫ t in (0 : ℝ)..x, X t * ∫ s in (0 : ℝ)..t, X s * ∫ ξ in (0 : ℝ)..s, X ξ := by
    rw [dysonTermLeft_succ]
    simp_rw [h2]
  exact ⟨dysonSeriesLeft_eq_tsum_dysonTermLeft X x, dysonSeriesLeft_zero X,
    dysonTermLeft_zero X x, h1 x, h2 x, h3⟩

/-- **Right integral series expansion (Eq. (4) for $\mathcal{F}$)**:
`TauCeti.dysonSeries X x` is the infinite sum of `TauCeti.dysonTerm X k x`, evaluates to `1` at
`0`, and its `k = 0, 1, 2, 3` terms expand into the explicit nested interval integrals in
Eq. (4). -/
theorem dysonSeries_series_expansion (X : ℝ → B) (x : ℝ) :
    dysonSeries X x = ∑' k : ℕ, dysonTerm X k x ∧
      dysonSeries X 0 = 1 ∧
      dysonTerm X 0 x = 1 ∧
      dysonTerm X 1 x = ∫ t in (0 : ℝ)..x, X t ∧
      dysonTerm X 2 x = ∫ t in (0 : ℝ)..x, (∫ s in (0 : ℝ)..t, X s) * X t ∧
      dysonTerm X 3 x =
        ∫ t in (0 : ℝ)..x, (∫ s in (0 : ℝ)..t, (∫ ξ in (0 : ℝ)..s, X ξ) * X s) * X t := by
  have h1 : ∀ y : ℝ, dysonTerm X 1 y = ∫ t in (0 : ℝ)..y, X t := fun y ↦ by
    rw [dysonTerm_succ]
    simp only [dysonTerm_zero, one_mul]
  have h2 : ∀ y : ℝ, dysonTerm X 2 y = ∫ t in (0 : ℝ)..y, (∫ s in (0 : ℝ)..t, X s) * X t :=
    fun y ↦ by
      rw [dysonTerm_succ]
      simp_rw [h1]
  have h3 : dysonTerm X 3 x =
      ∫ t in (0 : ℝ)..x, (∫ s in (0 : ℝ)..t, (∫ ξ in (0 : ℝ)..s, X ξ) * X s) * X t := by
    rw [dysonTerm_succ]
    simp_rw [h2]
  exact ⟨dysonSeries_eq_tsum_dysonTerm X x, dysonSeries_zero X,
    dysonTerm_zero X x, h1 x, h2 x, h3⟩

/-- **Commutative exponential identity (lines 162–165)**: if `X : ℝ → B` is bounded and integrable
on `[0, b]` and `X t` commutes with `∫ s in 0..t, X s` for all `t ∈ [0, b]`, then
`dysonSeriesLeft X x = NormedSpace.exp (∫ t in 0..x, X t) = dysonSeries X x` for every
`x ∈ [0, b]`. -/
theorem dysonSeries_commute_exp [CompleteSpace B] {X : ℝ → B} {b x : ℝ}
    (hX : IsBoundedIntegrableOn X 0 b)
    (hcomm : ∀ t ∈ Icc 0 b, Commute (X t) (∫ s in (0 : ℝ)..t, X s)) (hx : x ∈ Icc 0 b) :
    dysonSeriesLeft X x = NormedSpace.exp (∫ t in (0 : ℝ)..x, X t) ∧
      NormedSpace.exp (∫ t in (0 : ℝ)..x, X t) = dysonSeries X x :=
  ⟨dysonSeriesLeft_eq_exp_integral_of_commute hX hcomm hx,
    (dysonSeries_eq_exp_integral_of_commute hX hcomm hx).symm⟩

/-- **Entrywise bounded-integrability of matrices (lines 167–168)**: an $m \times n$ matrix path `A`
is bounded and integrable on `[0, b]` if and only if `0 ≤ b` and every entry `t ↦ A t i j` is
Bochner integrable and uniformly bounded on `[0, b]`. -/
theorem matrix_isBoundedIntegrableOn_iff_entrywise {m n 𝕜 : Type*} [Fintype m] [Fintype n]
    [RCLike 𝕜] {A : ℝ → Matrix m n 𝕜} {b : ℝ} :
    IsBoundedIntegrableOn A 0 b ↔
      0 ≤ b ∧ ∀ i j, IntegrableOn (fun t ↦ A t i j) (Icc 0 b) volume ∧
        ∃ C : ℝ, ∀ t ∈ Icc 0 b, ‖A t i j‖ ≤ C := by
  rw [isBoundedIntegrableOn_matrix_iff_entrywise]
  refine ⟨fun ⟨hb, hentry⟩ ↦ ⟨hb, fun i j ↦ (hentry i j).2⟩,
    fun ⟨hb, hentry⟩ ↦ ⟨hb, fun i j ↦ ⟨hb, hentry i j⟩⟩⟩

end SeriesExpansion

/-! ### 2. Differential and Volterra equations (Eq. (11)) -/

section DiffEqAndVolterra

variable {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]

/-- **Volterra integral equations, absolute continuity, and a.e. differential equations
(Eq. (11))**: for a bounded integrable path `X : ℝ → B` on `[0, b]`, both `dysonSeriesLeft X` and
`dysonSeries X` satisfy their Volterra integral equations on `[0, b]`, are absolutely continuous on
`[0, b]`, and satisfy `Γ' x = X x * Γ x` and `Γ' x = Γ x * X x` for a.e. `x ∈ [0, b]`. -/
theorem integralSeries_diffEq_volterra_and_ae {X : ℝ → B} {b : ℝ}
    (hX : IsBoundedIntegrableOn X 0 b) :
    (∀ x ∈ Icc 0 b,
      dysonSeriesLeft X x = 1 + ∫ t in (0 : ℝ)..x, X t * dysonSeriesLeft X t ∧
      dysonSeries X x = 1 + ∫ t in (0 : ℝ)..x, dysonSeries X t * X t) ∧
      AbsolutelyContinuousOnInterval (dysonSeriesLeft X) 0 b ∧
      AbsolutelyContinuousOnInterval (dysonSeries X) 0 b ∧
      (∀ᵐ x ∂volume.restrict (Icc 0 b),
        HasDerivAt (dysonSeriesLeft X) (X x * dysonSeriesLeft X x) x) ∧
      (∀ᵐ x ∂volume.restrict (Icc 0 b), HasDerivAt (dysonSeries X) (dysonSeries X x * X x) x) :=
  ⟨fun _ hx ↦ ⟨dysonSeriesLeft_eq_one_add_integral_of_isBoundedIntegrableOn hX hx,
      dysonSeries_eq_one_add_integral_of_isBoundedIntegrableOn hX hx⟩,
    absolutelyContinuousOnInterval_dysonSeriesLeft hX,
    absolutelyContinuousOnInterval_dysonSeries hX,
    ae_hasDerivAt_dysonSeriesLeft_of_isBoundedIntegrableOn hX,
    ae_hasDerivAt_dysonSeries_of_isBoundedIntegrableOn hX⟩

/-- **Pointwise `HasDerivWithinAt` differential equations under continuity on `[0, b]`**: if `X` is
continuous on `[0, b]`, then `dysonSeriesLeft X` and `dysonSeries X` satisfy
`HasDerivWithinAt (dysonSeriesLeft X) (X x * dysonSeriesLeft X x) (Icc 0 b) x` and
`HasDerivWithinAt (dysonSeries X) (dysonSeries X x * X x) (Icc 0 b) x` at every `x ∈ [0, b]`. -/
theorem integralSeries_hasDerivWithinAt_of_continuousOn {X : ℝ → B} {b : ℝ}
    (hX : ContinuousOn X (Icc 0 b)) :
    ∀ x ∈ Icc 0 b,
      HasDerivWithinAt (dysonSeriesLeft X) (X x * dysonSeriesLeft X x) (Icc 0 b) x ∧
      HasDerivWithinAt (dysonSeries X) (dysonSeries X x * X x) (Icc 0 b) x :=
  fun _ hx ↦ ⟨hasDerivWithinAt_dysonSeriesLeft_of_continuousOn hX hx,
    hasDerivWithinAt_dysonSeries_of_continuousOn hX hx⟩

end DiffEqAndVolterra

/-! ### 3. Theorem 3.1 Parts 1 & 3 (Convergence and Reversibility) -/

section PropertyConvergenceAndReversibility

variable {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]

/-- **Theorem 3.1, Part 1 (Convergence)**: for a bounded integrable path
`X : ℝ → B` on `[0, b]`, `dysonSeriesLeft X` and `dysonSeries X` enjoy factorial norm bounds,
pointwise summability at every `x ∈ [0, b]`, uniform convergence of partial sums on `[0, b]`, and
continuity on `[0, b]`. -/
theorem th_property_convergent {X : ℝ → B} {b : ℝ} (hX : IsBoundedIntegrableOn X 0 b) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, ∀ x ∈ Icc 0 b,
      ‖dysonTermLeft X k x‖ ≤ ‖(1 : B)‖ * (C * x) ^ k / k ! ∧
      ‖dysonTerm X k x‖ ≤ ‖(1 : B)‖ * (C * x) ^ k / k !) ∧
      (∀ x ∈ Icc 0 b, Summable (fun k ↦ dysonTermLeft X k x) ∧ Summable (fun k ↦ dysonTerm X k x)) ∧
      TendstoUniformlyOn (fun N x ↦ ∑ k ∈ Finset.range N, dysonTermLeft X k x)
        (dysonSeriesLeft X) atTop (Icc 0 b) ∧
      TendstoUniformlyOn (fun N x ↦ ∑ k ∈ Finset.range N, dysonTerm X k x)
        (dysonSeries X) atTop (Icc 0 b) ∧
      ContinuousOn (dysonSeriesLeft X) (Icc 0 b) ∧
      ContinuousOn (dysonSeries X) (Icc 0 b) := by
  obtain ⟨C, hC0, hC⟩ := hX.exists_nonneg_bound
  exact ⟨⟨C, hC0, fun k x hx ↦ ⟨norm_dysonTermLeft_le_Icc hC k hx, norm_dysonTerm_le_Icc hC k hx⟩⟩,
    fun x hx ↦ ⟨summable_dysonTermLeft_of_isBoundedIntegrableOn hX hx,
      summable_dysonTerm_of_isBoundedIntegrableOn hX hx⟩,
    tendstoUniformlyOn_dysonSeriesLeft_of_isBoundedIntegrableOn hX,
    tendstoUniformlyOn_dysonSeries_of_isBoundedIntegrableOn hX,
    continuousOn_dysonSeriesLeft_of_isBoundedIntegrableOn hX,
    continuousOn_dysonSeries_of_isBoundedIntegrableOn hX⟩

/-- **Theorem 3.1, Part 3 (Reversibility & Eqs. (13) and (22))**: for a bounded
integrable path `X : ℝ → B` on `[0, b]` and every `x ∈ [0, b]`, both `dysonSeriesLeft X x` and
`dysonSeries X x` are units in `B` satisfying all four reciprocal identities with `-X`. -/
theorem th_property_reversible {X : ℝ → B} {b x : ℝ} (hX : IsBoundedIntegrableOn X 0 b)
    (hx : x ∈ Icc 0 b) :
    dysonSeries X x * dysonSeriesLeft (-X) x = 1 ∧
      dysonSeriesLeft (-X) x * dysonSeries X x = 1 ∧
      dysonSeries (-X) x * dysonSeriesLeft X x = 1 ∧
      dysonSeriesLeft X x * dysonSeries (-X) x = 1 ∧
      IsUnit (dysonSeriesLeft X x) ∧
      IsUnit (dysonSeries X x) :=
  ⟨dysonSeries_mul_dysonSeriesLeft_neg_of_isBoundedIntegrableOn hX hx,
    dysonSeriesLeft_neg_mul_dysonSeries_of_isBoundedIntegrableOn hX hx,
    dysonSeries_neg_mul_dysonSeriesLeft_of_isBoundedIntegrableOn hX hx,
    dysonSeriesLeft_mul_dysonSeries_neg_of_isBoundedIntegrableOn hX hx,
    isUnit_dysonSeriesLeft_of_isBoundedIntegrableOn hX hx,
    isUnit_dysonSeries_of_isBoundedIntegrableOn hX hx⟩

end PropertyConvergenceAndReversibility

end PeanoBaker

/-! ### 4. Matrix specializations, Eq. (12), and Abel's formula -/

namespace Matrix

open _root_.Matrix

section MatrixProperty

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]

/-- **Matrix commutative exponential identity (Section 1.1, display after Eq. (4))**: for a bounded
integrable matrix path `X : ℝ → Matrix n n 𝕜` on `[0, b]` such that `X t` commutes with
`∫ s in 0..t, X s` on `[0, b]`, `dysonSeriesLeft X x = exp (∫ t in 0..x, X t) = dysonSeries X x`
for every `x ∈ [0, b]`. -/
theorem dysonSeries_commute_exp_matrix {X : ℝ → Matrix n n 𝕜} {b x : ℝ}
    (hX : _root_.PeanoBaker.IsBoundedIntegrableOn X 0 b)
    (hcomm : ∀ t ∈ Icc 0 b, Commute (X t) (∫ s in (0 : ℝ)..t, X s)) (hx : x ∈ Icc 0 b) :
    TauCeti.dysonSeriesLeft X x = NormedSpace.exp (∫ t in (0 : ℝ)..x, X t) ∧
      NormedSpace.exp (∫ t in (0 : ℝ)..x, X t) = TauCeti.dysonSeries X x :=
  PeanoBaker.dysonSeries_commute_exp hX hcomm hx

/-- **Theorem 3.1, Part 2 (Determinant chain, Eq. (12))**: for any
bounded integrable path `A : ℝ → Matrix n n 𝕜` on `[0, b]` and every `x ∈ [0, b]`,
`det ℰ(A)(x) = det ℱ(A)(x) = det exp(∫₀ˣ A) = exp(∫₀ˣ tr A) = exp(tr ∫₀ˣ A)`. -/
theorem th_property_det {A : ℝ → Matrix n n 𝕜} {b x : ℝ}
    (hA : _root_.PeanoBaker.IsBoundedIntegrableOn A 0 b) (hx : x ∈ Icc 0 b) :
    (TauCeti.dysonSeriesLeft A x).det = (TauCeti.dysonSeries A x).det ∧
      (TauCeti.dysonSeries A x).det = (NormedSpace.exp (∫ t in (0 : ℝ)..x, A t)).det ∧
      (NormedSpace.exp (∫ t in (0 : ℝ)..x, A t)).det =
        NormedSpace.exp (∫ t in (0 : ℝ)..x, (A t).trace) ∧
      NormedSpace.exp (∫ t in (0 : ℝ)..x, (A t).trace) =
        NormedSpace.exp ((∫ t in (0 : ℝ)..x, A t).trace) := by
  have h1 := det_dysonSeriesLeft_of_isBoundedIntegrableOn hA hx
  have h2 := det_dysonSeries_of_isBoundedIntegrableOn hA hx
  have h3 := det_exp_integral_eq hA hx
  have h4 := trace_intervalIntegral hA (left_mem_Icc.mpr hA.le) hx
  refine ⟨h1.trans h2.symm, h2.trans h3.symm, h3, ?_⟩
  rw [h4]

/-- **Repaired Abel's formula (classical `ContinuousOn` case on `ℝ`, cf. Eqs. (15)–(16))**: if
`B : ℝ → Matrix n n ℝ` is continuous on `[0, b]` (`0 ≤ b`) and `W : ℝ → Matrix n n ℝ` satisfies
`HasDerivWithinAt W (B t * W t) (Icc 0 b) t` for all `t ∈ [0, b]`, then for every `x ∈ [0, b]`,
`(W x).det = Real.exp (∫ t in (0 : ℝ)..x, (B t).trace) * (W 0).det`. -/
theorem abel_formula_det {B W : ℝ → Matrix n n ℝ} {b x : ℝ} (hb : 0 ≤ b)
    (hB : ContinuousOn B (Icc 0 b))
    (hW : ∀ t ∈ Icc 0 b, HasDerivWithinAt W (B t * W t) (Icc 0 b) t) (hx : x ∈ Icc 0 b) :
    (W x).det = Real.exp (∫ t in (0 : ℝ)..x, (B t).trace) * (W 0).det :=
  _root_.Matrix.det_eq_exp_integral_trace_mul (convex_Icc 0 b).ordConnected hB hW
    (left_mem_Icc.mpr hb) hx

/-- **Repaired Abel's formula (Carathéodory `IsBoundedIntegrableOn` case over `RCLike 𝕜`, cf.
Eqs. (15)–(16))**: if `B : ℝ → Matrix n n 𝕜` is bounded and integrable on `[0, b]` and
`W : ℝ → Matrix n n 𝕜` is continuous on `[0, b]` solving `W t = W 0 + ∫ s in 0..t, B s * W s` on
`[0, b]`, then `(W x).det = NormedSpace.exp (∫ t in 0..x, (B t).trace) * (W 0).det` for every
`x ∈ [0, b]`. -/
theorem abel_formula_det_caratheodory {B W : ℝ → Matrix n n 𝕜} {b x : ℝ}
    (hB : _root_.PeanoBaker.IsBoundedIntegrableOn B 0 b) (hW_cont : ContinuousOn W (Icc 0 b))
    (hW_int : ∀ t ∈ Icc 0 b, W t = W 0 + ∫ s in (0 : ℝ)..t, B s * W s) (hx : x ∈ Icc 0 b) :
    (W x).det = NormedSpace.exp (∫ t in (0 : ℝ)..x, (B t).trace) * (W 0).det := by
  have hsol_cont :
      ContinuousOn (fun t ↦ TauCeti.dysonSeriesLeft B t * W 0) (Icc 0 b) :=
    (_root_.PeanoBaker.continuousOn_dysonSeriesLeft_of_isBoundedIntegrableOn hB).mul
      continuousOn_const
  have hsol_int : ∀ t ∈ Icc 0 b,
      TauCeti.dysonSeriesLeft B t * W 0 =
        TauCeti.dysonSeriesLeft B 0 * W 0 +
          ∫ s in (0 : ℝ)..t, B s * (TauCeti.dysonSeriesLeft B s * W 0) := by
    intro t ht
    have hE := _root_.PeanoBaker.dysonSeriesLeft_eq_one_add_integral_of_isBoundedIntegrableOn hB ht
    have hmul_int :
        _root_.PeanoBaker.IsBoundedIntegrableOn
          (fun s ↦ B s * TauCeti.dysonSeriesLeft B s) 0 b :=
      hB.mul (_root_.PeanoBaker.isBoundedIntegrableOn_of_continuousOn hB.le
        (_root_.PeanoBaker.continuousOn_dysonSeriesLeft_of_isBoundedIntegrableOn hB))
    let mulR : Matrix n n 𝕜 →L[ℝ] Matrix n n 𝕜 :=
      { toFun := fun M ↦ M * W 0
        map_add' := fun M₁ M₂ ↦ _root_.Matrix.add_mul M₁ M₂ (W 0)
        map_smul' := fun r M ↦ _root_.Matrix.smul_mul r M (W 0)
        cont := continuous_id.matrix_mul continuous_const }
    have hcomm := (mulR.intervalIntegral_comp_comm
      (hmul_int.intervalIntegrable_of_mem (left_mem_Icc.mpr hB.le) ht)).symm
    have hR_apply : ∀ M : Matrix n n 𝕜, mulR M = M * W 0 := fun _ ↦ rfl
    calc TauCeti.dysonSeriesLeft B t * W 0
      _ = (1 + ∫ s in (0 : ℝ)..t, B s * TauCeti.dysonSeriesLeft B s) * W 0 := by rw [hE]
      _ = TauCeti.dysonSeriesLeft B 0 * W 0 +
            mulR (∫ s in (0 : ℝ)..t, B s * TauCeti.dysonSeriesLeft B s) := by
          rw [_root_.Matrix.add_mul, _root_.Matrix.one_mul, TauCeti.dysonSeriesLeft_zero,
            _root_.Matrix.one_mul]
          rfl
      _ = TauCeti.dysonSeriesLeft B 0 * W 0 +
            ∫ s in (0 : ℝ)..t, mulR (B s * TauCeti.dysonSeriesLeft B s) :=
          congrArg (TauCeti.dysonSeriesLeft B 0 * W 0 + ·) hcomm
      _ = TauCeti.dysonSeriesLeft B 0 * W 0 +
            ∫ s in (0 : ℝ)..t, B s * (TauCeti.dysonSeriesLeft B s * W 0) := by
          simp only [hR_apply, _root_.Matrix.mul_assoc]
  have hW_eq := _root_.PeanoBaker.eqOn_of_hasDeriv_mul_left_of_isBoundedIntegrableOn hB hW_cont
    hsol_cont (by simp) hW_int hsol_int hx
  rw [hW_eq, _root_.Matrix.det_mul, det_dysonSeriesLeft_of_isBoundedIntegrableOn hB hx]

end MatrixProperty

/-! ### 5. Concrete non-constant non-commuting `2 × 2` witness -/

section Witness

/-- Concrete `2 × 2` non-constant, non-commuting witness verifying Theorem 3.1
Parts 2 (Eq. (12)) and 3 (Eqs. (13) and (22)) on `[0, 1]` using `Matrix.nonCommutingUpperPath`:
`nonCommutingUpperPath` is non-constant and non-commuting (`dysonSeriesLeft A 1 ≠ exp (∫₀¹ A)`),
every term of the 5-part determinant chain evaluates to `Real.exp 1 ≠ 1`, and all four reciprocal
identities hold on `[0, 1]`. -/
theorem nonCommutingUpper_th_property_witness :
    nonCommutingUpperPath 1 ≠ nonCommutingUpperPath 0 ∧
      TauCeti.dysonSeriesLeft nonCommutingUpperPath 1 ≠
        NormedSpace.exp (∫ t in (0 : ℝ)..1, nonCommutingUpperPath t) ∧
      (TauCeti.dysonSeriesLeft nonCommutingUpperPath 1).det = Real.exp 1 ∧
      (TauCeti.dysonSeries nonCommutingUpperPath 1).det = Real.exp 1 ∧
      (NormedSpace.exp (∫ t in (0 : ℝ)..1, nonCommutingUpperPath t)).det = Real.exp 1 ∧
      Real.exp (∫ t in (0 : ℝ)..1, (nonCommutingUpperPath t).trace) = Real.exp 1 ∧
      Real.exp ((∫ t in (0 : ℝ)..1, nonCommutingUpperPath t).trace) = Real.exp 1 ∧
      ∀ x ∈ Icc (0 : ℝ) 1,
        TauCeti.dysonSeries nonCommutingUpperPath x *
            TauCeti.dysonSeriesLeft (-nonCommutingUpperPath) x = 1 ∧
          TauCeti.dysonSeriesLeft (-nonCommutingUpperPath) x *
            TauCeti.dysonSeries nonCommutingUpperPath x = 1 ∧
          TauCeti.dysonSeries (-nonCommutingUpperPath) x *
            TauCeti.dysonSeriesLeft nonCommutingUpperPath x = 1 ∧
          TauCeti.dysonSeriesLeft nonCommutingUpperPath x *
            TauCeti.dysonSeries (-nonCommutingUpperPath) x = 1 := by
  obtain ⟨hcont, hne_exp⟩ := dysonSeriesLeft_nonCommutingUpperPath_ne_exp_integral
  have hbp : _root_.PeanoBaker.IsBoundedIntegrableOn nonCommutingUpperPath 0 1 :=
    _root_.PeanoBaker.isBoundedIntegrableOn_of_continuousOn zero_le_one hcont.continuousOn
  have hne_path : nonCommutingUpperPath 1 ≠ nonCommutingUpperPath 0 := by
    intro h
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) h
    simp [nonCommutingUpperPath_apply] at h01
  have htr : (∫ t in (0 : ℝ)..1, (nonCommutingUpperPath t).trace) = 1 := by
    have hfun : (fun t : ℝ ↦ (nonCommutingUpperPath t).trace) = fun _ ↦ (1 : ℝ) := by
      ext t
      simp [_root_.Matrix.trace, nonCommutingUpperPath_apply]
    rw [hfun, intervalIntegral.integral_const]
    norm_num
  have ht1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  obtain ⟨hd1, hd2, hd3, hd4⟩ := th_property_det hbp ht1
  have h5 : Real.exp (∫ t in (0 : ℝ)..1, (nonCommutingUpperPath t).trace) = Real.exp 1 := by
    rw [htr]
  have h4' : NormedSpace.exp (∫ t in (0 : ℝ)..1, (nonCommutingUpperPath t).trace) = Real.exp 1 := by
    rw [← Real.exp_eq_exp_ℝ, h5]
  have h3' : (NormedSpace.exp (∫ t in (0 : ℝ)..1, nonCommutingUpperPath t)).det = Real.exp 1 :=
    hd3.trans h4'
  have h2' : (TauCeti.dysonSeries nonCommutingUpperPath 1).det = Real.exp 1 := hd2.trans h3'
  have h1' : (TauCeti.dysonSeriesLeft nonCommutingUpperPath 1).det = Real.exp 1 :=
    hd1.trans h2'
  have h6 : Real.exp ((∫ t in (0 : ℝ)..1, nonCommutingUpperPath t).trace) = Real.exp 1 := by
    have htr_int := trace_intervalIntegral hbp (left_mem_Icc.mpr zero_le_one) ht1
    rw [htr_int, htr]
  refine ⟨hne_path, hne_exp, h1', h2', h3', h5, h6, fun x hx ↦ ?_⟩
  obtain ⟨r1, r2, r3, r4, _⟩ := PeanoBaker.th_property_reversible hbp hx
  exact ⟨r1, r2, r3, r4⟩

end Witness

end Matrix

end

end Papers.arxiv_1006_4804

end
