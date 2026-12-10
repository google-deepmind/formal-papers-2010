module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vladimir V. Kisil, "Covariant Transform", arXiv:1011.3947v2, https://arxiv.org/abs/1011.3947v2
(published in J. Phys.: Conf. Ser. 284 (2011), 012038, DOI: 10.1088/1742-6596/284/1/012038).
Original paper copyright (c) 2010 Vladimir V. Kisil, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties
(see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import PaperLib.Analysis.HarmonicAnalysis.CalderonZygmund
public import Papers.arxiv_1011_3947.AffineHardy
public import Papers.arxiv_1011_3947.AffineHardySplitting

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.Convolution.Young
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral

/-!
# Half-Plane Hardy Spaces `Hᵖ(ℝ²_±)` and Sokhotski–Plemelj Boundary Jump (`1 < p < ∞`)

This module formalizes the half-plane Hardy-space mapping properties (`1 < p < ∞`), the `ℂ²` pair
fiducial functional `(F_+, F_-)`, and the `Lᵖ` / `L²` Sokhotski–Plemelj boundary jump limits from
Example 7 (`covariant-transfrom.tex:260-287`, Eq. (7)) of Vladimir V. Kisil, *Covariant Transform*
(`arXiv:1011.3947v2`):

* Upper and lower half-plane Hardy predicates `IsUpperHalfPlaneHardy p` and
  `IsLowerHalfPlaneHardy p` (`Hᵖ(ℝ²_±)`), holomorphicity of the normalized Cauchy covariant
  transforms on `{Im z > 0}` and `{Im z < 0}` for all `1 ≤ p < ∞`, and uniform horizontal-slice
  `Lᵖ(ℝ)` boundedness for all `1 < p < ∞` via Calderón–Zygmund `Lᵖ` boundedness of
  `MeasureTheory.hilbertTransform` (under standard Lean axioms).
* Strong `Lᵖ(ℝ)` boundary jump convergence `f_+ - f_- → f` as `a → 0⁺` for all `1 ≤ p < ∞`.
* The `ℂ²`-valued pair fiducial functional `cauchyPairFunctional` (`f ↦ (F_+ f, F_- f)`) and
  individual strong `L²(ℝ)` Sokhotski–Plemelj limits `f_+ → hardyPlusProj f` and
  `f_- → -hardyMinusProj f` with jump `hardyPlusProj f - (-hardyMinusProj f) = f`.

## Main declarations

* `Papers.«arxiv-1011.3947».IsUpperHalfPlaneHardy`,
  `Papers.«arxiv-1011.3947».IsLowerHalfPlaneHardy`,
  `Papers.«arxiv-1011.3947».upperCauchyExt`,
  `Papers.«arxiv-1011.3947».lowerCauchyExt`: half-plane `Hᵖ(ℝ²_±)` predicates and normalized
  Cauchy extensions.
* `Papers.«arxiv-1011.3947».differentiableOn_upperCauchyExt`,
  `Papers.«arxiv-1011.3947».differentiableOn_lowerCauchyExt`,
  `Papers.«arxiv-1011.3947».exists_eLpNorm_covariantTransformRep_cauchyPlus_le`,
  `Papers.«arxiv-1011.3947».exists_eLpNorm_covariantTransformRep_cauchyMinus_le`,
  `Papers.«arxiv-1011.3947».isUpperHalfPlaneHardy_upperCauchyExt`,
  `Papers.«arxiv-1011.3947».isLowerHalfPlaneHardy_lowerCauchyExt`: holomorphicity (`1 ≤ p < ∞`)
  and `Hᵖ(ℝ²_±)` membership (`1 < p < ∞`).
* `Papers.«arxiv-1011.3947».tendsto_poissonIntegral_toLp_nhdsGT`,
  `Papers.«arxiv-1011.3947».tendsto_cauchyJumpSliceLpFn_nhdsGT`: strong `Lᵖ(ℝ)` boundary jump
  convergence (`1 ≤ p < ∞`).
* `Papers.«arxiv-1011.3947».cauchyPairFunctional`,
  `Papers.«arxiv-1011.3947».tendsto_cauchyPlusSliceFn_nhdsGT`,
  `Papers.«arxiv-1011.3947».tendsto_cauchyMinusSliceFn_nhdsGT`,
  `Papers.«arxiv-1011.3947».hardyPlusProj_sub_neg_hardyMinusProj`: `ℂ²` pair fiducial and
  individual `L²(ℝ)` Sokhotski–Plemelj limits onto `H²₊` and `H²₋`.
-/

public section

namespace Papers.arxiv_1011_3947

open MeasureTheory Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate Convolution InnerProductSpace FourierTransform
  SchwartzMap

/-! ### Half-Plane Hardy Predicates `Hᵖ(ℝ²_±)` and Holomorphicity (`1 ≤ p < ∞`) -/

section HalfPlaneHardy

/-- Membership in the upper half-plane Hardy space `Hᵖ(ℝ²₊)`: holomorphicity on `{Im z > 0}` with
uniformly bounded horizontal-slice `Lᵖ(ℝ)` norms `sup_{a > 0} ‖b ↦ F(b + i a)‖_{Lᵖ(ℝ)} < ∞`. -/
def IsUpperHalfPlaneHardy (p : ℝ≥0∞) (F : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ F {z : ℂ | 0 < z.im} ∧
    ∃ M : ℝ≥0∞, M < ∞ ∧ ∀ ⦃a : ℝ⦄, 0 < a → eLpNorm (fun b : ℝ ↦ F (b + a * I)) p volume ≤ M

theorem isUpperHalfPlaneHardy_def (p : ℝ≥0∞) (F : ℂ → ℂ) :
    IsUpperHalfPlaneHardy p F =
      (DifferentiableOn ℂ F {z : ℂ | 0 < z.im} ∧
        ∃ M : ℝ≥0∞, M < ∞ ∧
          ∀ ⦃a : ℝ⦄, 0 < a → eLpNorm (fun b : ℝ ↦ F (b + a * I)) p volume ≤ M) := by rfl

@[simp, grind =]
theorem isUpperHalfPlaneHardy_iff {p : ℝ≥0∞} {F : ℂ → ℂ} :
    IsUpperHalfPlaneHardy p F ↔
      DifferentiableOn ℂ F {z : ℂ | 0 < z.im} ∧
        ∃ M : ℝ≥0∞, M < ∞ ∧
          ∀ ⦃a : ℝ⦄, 0 < a → eLpNorm (fun b : ℝ ↦ F (b + a * I)) p volume ≤ M := by rfl

/-- Membership in the lower half-plane Hardy space `Hᵖ(ℝ²₋)`: holomorphicity on `{Im z < 0}` with
uniformly bounded horizontal-slice `Lᵖ(ℝ)` norms `sup_{a > 0} ‖b ↦ F(b - i a)‖_{Lᵖ(ℝ)} < ∞`. -/
def IsLowerHalfPlaneHardy (p : ℝ≥0∞) (F : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ F {z : ℂ | z.im < 0} ∧
    ∃ M : ℝ≥0∞, M < ∞ ∧ ∀ ⦃a : ℝ⦄, 0 < a → eLpNorm (fun b : ℝ ↦ F (b - a * I)) p volume ≤ M

theorem isLowerHalfPlaneHardy_def (p : ℝ≥0∞) (F : ℂ → ℂ) :
    IsLowerHalfPlaneHardy p F =
      (DifferentiableOn ℂ F {z : ℂ | z.im < 0} ∧
        ∃ M : ℝ≥0∞, M < ∞ ∧
          ∀ ⦃a : ℝ⦄, 0 < a → eLpNorm (fun b : ℝ ↦ F (b - a * I)) p volume ≤ M) := by rfl

@[simp, grind =]
theorem isLowerHalfPlaneHardy_iff {p : ℝ≥0∞} {F : ℂ → ℂ} :
    IsLowerHalfPlaneHardy p F ↔
      DifferentiableOn ℂ F {z : ℂ | z.im < 0} ∧
        ∃ M : ℝ≥0∞, M < ∞ ∧
          ∀ ⦃a : ℝ⦄, 0 < a → eLpNorm (fun b : ℝ ↦ F (b - a * I)) p volume ≤ M := by rfl

/-- Normalized upper half-plane Cauchy extension `z ↦ cauchyIntegral z f`. -/
noncomputable def upperCauchyExt (f : ℝ → ℂ) (z : ℂ) : ℂ := cauchyIntegral z f

theorem upperCauchyExt_def (f : ℝ → ℂ) : upperCauchyExt f = fun z ↦ cauchyIntegral z f := by rfl

@[simp, grind =]
theorem upperCauchyExt_apply (f : ℝ → ℂ) (z : ℂ) : upperCauchyExt f z = cauchyIntegral z f := by
  rfl

/-- Normalized lower half-plane Cauchy extension `z ↦ cauchyIntegral z f`. -/
noncomputable def lowerCauchyExt (f : ℝ → ℂ) (z : ℂ) : ℂ := cauchyIntegral z f

theorem lowerCauchyExt_def (f : ℝ → ℂ) : lowerCauchyExt f = fun z ↦ cauchyIntegral z f := by rfl

@[simp, grind =]
theorem lowerCauchyExt_apply (f : ℝ → ℂ) (z : ℂ) : lowerCauchyExt f z = cauchyIntegral z f := by
  rfl

/-- Normalized covariant transform of `cauchyPlusFunctional` equals `upperCauchyExt` at
`b + i a`. -/
theorem covariantTransformRep_cauchyPlus_normalized {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (f : Lp ℂ p (volume : Measure ℝ)) (g : Aff) :
    ((g.a ^ (-(1 / p.toReal) : ℝ) : ℝ) : ℂ) *
        covariantTransformRep (affineLpRep p) (cauchyPlusFunctional p hp_top) f g =
      upperCauchyExt (f : ℝ → ℂ) (g.b + g.a * I) := by
  rw [covariantTransformRep_cauchyPlus, Aff.smul_upperHalfPlane_I, upperCauchyExt_apply,
    ← mul_assoc, ← ofReal_mul, ← Real.rpow_add g.a_pos, neg_add_cancel, Real.rpow_zero, ofReal_one,
    one_mul]

/-- Normalized covariant transform of `cauchyMinusFunctional` equals `lowerCauchyExt` at
`b - i a`. -/
theorem covariantTransformRep_cauchyMinus_normalized {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (f : Lp ℂ p (volume : Measure ℝ)) (g : Aff) :
    ((g.a ^ (-(1 / p.toReal) : ℝ) : ℝ) : ℂ) *
        covariantTransformRep (affineLpRep p) (cauchyMinusFunctional p hp_top) f g =
      lowerCauchyExt (f : ℝ → ℂ) (g.b - g.a * I) := by
  rw [covariantTransformRep_cauchyMinus, Aff.smul_upperHalfPlane_I, star_def, lowerCauchyExt_apply,
    ← mul_assoc, ← ofReal_mul, ← Real.rpow_add g.a_pos, neg_add_cancel, Real.rpow_zero, ofReal_one,
    one_mul]
  simp [sub_eq_add_neg]

/-- Complex differentiability of `z ↦ cauchyIntegral z f` on `ℂ \ ℝ` for every `f ∈ Lᵖ(ℝ)`
(`1 ≤ p < ∞`). -/
theorem hasDerivAt_cauchyIntegral_lp {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (f : Lp ℂ p (volume : Measure ℝ)) {z₀ : ℂ} (hz₀ : z₀.im ≠ 0) :
    HasDerivAt (fun z : ℂ ↦ cauchyIntegral z (f : ℝ → ℂ))
      ((2 * Real.pi * I)⁻¹ * ∫ y : ℝ, (((y : ℂ) - z₀) ^ 2)⁻¹ * (f : ℝ → ℂ) y) z₀ := by
  let r : ℝ := |z₀.im| / 2
  have hr : 0 < r := half_pos (abs_pos.mpr hz₀)
  let F : ℂ → ℝ → ℂ := fun z y ↦ ((y : ℂ) - z)⁻¹ * (f : ℝ → ℂ) y
  let F' : ℂ → ℝ → ℂ := fun z y ↦ (((y : ℂ) - z) ^ 2)⁻¹ * (f : ℝ → ℂ) y
  have hy_im : ∀ y : ℝ, 2 * r ≤ ‖(y : ℂ) - z₀‖ := fun y ↦ by
    have him : ((y : ℂ) - z₀).im = -z₀.im := by simp
    calc 2 * r = |z₀.im| := by dsimp [r]; ring
      _ = |((y : ℂ) - z₀).im| := by rw [him, abs_neg]
      _ ≤ ‖(y : ℂ) - z₀‖ := Complex.abs_im_le_norm _
  have hball_lb : ∀ y : ℝ, ∀ z ∈ Metric.ball z₀ r,
      r ≤ ‖(y : ℂ) - z‖ ∧ ‖(y : ℂ) - z₀‖ / 2 ≤ ‖(y : ℂ) - z‖ := fun y z hz ↦ by
    have hdist : ‖z - z₀‖ < r := by simpa [dist_eq_norm] using Metric.mem_ball.mp hz
    have hsub : ‖(y : ℂ) - z₀‖ - ‖z - z₀‖ ≤ ‖(y : ℂ) - z‖ := by
      simpa [sub_sub_sub_cancel_right] using norm_sub_norm_le ((y : ℂ) - z₀) (z - z₀)
    have h2r := hy_im y
    exact ⟨by linarith, by linarith⟩
  have hF_meas : ∀ᶠ z in 𝓝 z₀, AEStronglyMeasurable (F z) volume := by
    filter_upwards [Metric.ball_mem_nhds z₀ hr] with z hz
    exact (Continuous.aestronglyMeasurable
      ((continuous_ofReal.sub continuous_const).inv₀ fun y ↦
        norm_ne_zero_iff.mp (hr.trans_le (hball_lb y z hz).1).ne')).mul
      (Lp.aestronglyMeasurable f)
  have hF_int : Integrable (F z₀) volume := cauchyKernel_integrable_mul_lp hp_top f hz₀
  have hF'_meas : AEStronglyMeasurable (F' z₀) volume :=
    (Continuous.aestronglyMeasurable
      (((continuous_ofReal.sub continuous_const).pow 2).inv₀
        fun y ↦ pow_ne_zero 2 (cauchyKernel_ne_zero hz₀ y))).mul
      (Lp.aestronglyMeasurable f)
  have h_bound : ∀ᵐ y ∂volume, ∀ z ∈ Metric.ball z₀ r,
      ‖F' z y‖ ≤ (2 * r⁻¹) * ‖((y : ℂ) - z₀)⁻¹ * (f : ℝ → ℂ) y‖ := by
    refine Eventually.of_forall fun y z hz ↦ ?_
    obtain ⟨hr_le, hy_le⟩ := hball_lb y z hz
    have hy_pos : 0 < ‖(y : ℂ) - z₀‖ := (by linarith : 0 < 2 * r).trans_le (hy_im y)
    have hprod : (r / 2) * ‖(y : ℂ) - z₀‖ ≤ ‖(y : ℂ) - z‖ ^ 2 := by nlinarith
    have hinv : (‖(y : ℂ) - z‖ ^ 2)⁻¹ ≤ (2 * r⁻¹) * ‖(y : ℂ) - z₀‖⁻¹ := by
      calc (‖(y : ℂ) - z‖ ^ 2)⁻¹ ≤ ((r / 2) * ‖(y : ℂ) - z₀‖)⁻¹ :=
            inv_anti₀ (mul_pos (half_pos hr) hy_pos) hprod
        _ = (2 * r⁻¹) * ‖(y : ℂ) - z₀‖⁻¹ := by field_simp [hr.ne', hy_pos.ne']
    dsimp only [F']
    rw [norm_mul, norm_mul, norm_inv, norm_pow, norm_inv, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hinv (norm_nonneg ((f : ℝ → ℂ) y))
  have hbound_int : Integrable (fun y : ℝ ↦ (2 * r⁻¹) * ‖((y : ℂ) - z₀)⁻¹ * (f : ℝ → ℂ) y‖)
      volume :=
    (cauchyKernel_integrable_mul_lp hp_top f hz₀).norm.const_mul _
  have h_diff : ∀ᵐ y ∂volume, ∀ z ∈ Metric.ball z₀ r, HasDerivAt (F · y) (F' z y) z := by
    refine Eventually.of_forall fun y z hz ↦ ?_
    have hne : (y : ℂ) - z ≠ 0 := norm_ne_zero_iff.mp (hr.trans_le (hball_lb y z hz).1).ne'
    refine (((hasDerivAt_id z).const_sub (y : ℂ)).inv hne |>.mul_const _).congr_deriv ?_
    simp [F', neg_neg, one_div]
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z₀ hr)
    hF_meas hF_int hF'_meas h_bound hbound_int h_diff
  simpa only [cauchyIntegral_def] using key.2.const_mul (2 * Real.pi * I)⁻¹

/-- For every `1 ≤ p < ∞` and `f ∈ Lᵖ(ℝ)`, `upperCauchyExt f` is holomorphic on `{Im z > 0}`. -/
theorem differentiableOn_upperCauchyExt {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (f : Lp ℂ p (volume : Measure ℝ)) :
    DifferentiableOn ℂ (upperCauchyExt (f : ℝ → ℂ)) {z : ℂ | 0 < z.im} :=
  fun _ hz ↦ (hasDerivAt_cauchyIntegral_lp hp_top f hz.ne').differentiableAt.differentiableWithinAt

/-- For every `1 ≤ p < ∞` and `f ∈ Lᵖ(ℝ)`, `lowerCauchyExt f` is holomorphic on `{Im z < 0}`. -/
theorem differentiableOn_lowerCauchyExt {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (f : Lp ℂ p (volume : Measure ℝ)) :
    DifferentiableOn ℂ (lowerCauchyExt (f : ℝ → ℂ)) {z : ℂ | z.im < 0} :=
  fun _ hz ↦ (hasDerivAt_cauchyIntegral_lp hp_top f hz.ne).differentiableAt.differentiableWithinAt

end HalfPlaneHardy

/-! ### `ℂ²` Pair Fiducial `(F_+, F_-)` and `L²(ℝ)` Sokhotski–Plemelj Limits -/

section PairAndL2SokhotskiPlemelj

/-- The `ℂ²`-valued Cauchy pair fiducial functional `f ↦ (F_+(f), F_-(f))` on `Lᵖ(ℝ)`
(`1 ≤ p < ∞`), from Example 7 (eq. (7)). -/
noncomputable def cauchyPairFunctional (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    Lp ℂ p (volume : Measure ℝ) →L[ℂ] ℂ × ℂ :=
  (cauchyPlusFunctional p hp).prod (cauchyMinusFunctional p hp)

theorem cauchyPairFunctional_def (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    cauchyPairFunctional p hp = (cauchyPlusFunctional p hp).prod (cauchyMinusFunctional p hp) := by
  rfl

@[simp, grind =]
theorem cauchyPairFunctional_apply {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (f : Lp ℂ p (volume : Measure ℝ)) :
    cauchyPairFunctional p hp f = (cauchyPlusFunctional p hp f, cauchyMinusFunctional p hp f) := by
  rfl

private lemma memLp_two_of_integrable_le_one {g : ℝ → ℂ} (hg : Integrable g (volume : Measure ℝ))
    (hb : ∀ ξ : ℝ, ‖g ξ‖ ≤ 1) : MemLp g 2 (volume : Measure ℝ) :=
  (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mpr <|
    hg.norm.mono' (hg.norm.aestronglyMeasurable.pow 2) <|
      Eventually.of_forall fun ξ ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), sq]
        exact mul_le_of_le_one_left (norm_nonneg _) (hb ξ)

private lemma coeFn_fourierInv_toLp_l1_l2 {g : ℝ → ℂ}
    (hg₁ : Integrable g (volume : Measure ℝ)) (hg₂ : MemLp g 2 (volume : Measure ℝ)) :
    ((𝓕⁻ (hg₂.toLp g) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume] 𝓕⁻ g := by
  have hcont : Continuous (𝓕⁻ g) := by
    change Continuous (VectorFourier.fourierIntegral Real.fourierChar volume (-(innerₗ ℝ)) g)
    exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (by simp only [LinearMap.neg_apply, innerₗ_apply_apply]; fun_prop) hg₁
  refine Lp.ae_eq_of_toTemperedDistribution_apply_eq (𝓕⁻ (hg₂.toLp g))
    hcont.locallyIntegrable fun φ ↦ ?_
  rw [← Lp.fourierInv_toTemperedDistribution_eq]
  exact Lp.fourierInv_toTemperedDistribution_apply (hg₂.toLp g) hg₁ hg₂.coeFn_toLp φ

private lemma coeFn_fourierMultiplierCLM_real_l1 {m : ℝ → ℝ}
    (hm : Integrable m (volume : Measure ℝ)) (hb : ∀ ξ : ℝ, |m ξ| ≤ 1)
    (hm_top : MemLp (fun ξ : ℝ ↦ (m ξ : ℂ)) ∞ (volume : Measure ℝ))
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    (Lp.fourierMultiplierCLM ℂ (hm_top.toLp (fun ξ : ℝ ↦ (m ξ : ℂ))) f : ℝ → ℂ) =ᵐ[volume]
      fun b : ℝ ↦
        ∫ y : ℝ, star (𝓕⁻ (fun ξ : ℝ ↦ cexp (-2 * Real.pi * I * b * ξ) * (m ξ : ℂ)) y) *
          (f : ℝ → ℂ) y := by
  let mC : ℝ → ℂ := fun ξ ↦ (m ξ : ℂ)
  have hm₂ : MemLp mC 2 volume :=
    memLp_two_of_integrable_le_one hm.ofReal fun ξ ↦ by simpa [mC] using hb ξ
  let h : ℝ → ℂ := fun ξ ↦ mC ξ * ((𝓕 f : Lp ℂ 2 volume) : ℝ → ℂ) ξ
  have hh₁ : Integrable h volume := hm₂.integrable_mul (Lp.memLp (𝓕 f))
  have hh_ae : ((hm_top.toLp mC • 𝓕 f : Lp ℂ 2 volume) : ℝ → ℂ) =ᵐ[volume] h := by
    filter_upwards [Lp.coeFn_lpSMul (r := 2) (hm_top.toLp mC) (𝓕 f), hm_top.coeFn_toLp]
      with ξ h1 h2
    rw [h1, Pi.smul_apply', smul_eq_mul, h2]
  have hh₂ : MemLp h 2 volume := (Lp.memLp (hm_top.toLp mC • 𝓕 f)).ae_eq hh_ae
  have htoLp : hm_top.toLp mC • 𝓕 f = hh₂.toLp h := Lp.ext (hh_ae.trans hh₂.coeFn_toLp.symm)
  rw [Lp.fourierMultiplierCLM_apply, htoLp]
  refine (coeFn_fourierInv_toLp_l1_l2 hh₁ hh₂).trans (Eventually.of_forall fun b ↦ ?_)
  dsimp only
  let w : ℝ → ℂ := fun ξ ↦ cexp (-2 * Real.pi * I * b * ξ) * mC ξ
  have hw_norm : ∀ ξ : ℝ, ‖w ξ‖ = |m ξ| := fun ξ ↦ by
    dsimp only [w, mC]
    rw [norm_mul, show -2 * (Real.pi : ℂ) * I * b * ξ = ((-2 * Real.pi * b * ξ : ℝ) : ℂ) * I
      by push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs]
  have hw₁ : Integrable w volume :=
    hm.norm.mono'
      ((Continuous.aestronglyMeasurable (by fun_prop)).mul hm.ofReal.aestronglyMeasurable)
      (Eventually.of_forall fun ξ ↦ by rw [hw_norm, Real.norm_eq_abs])
  have hw₂ : MemLp w 2 volume :=
    memLp_two_of_integrable_le_one hw₁ fun ξ ↦ (hw_norm ξ).trans_le (hb ξ)
  let k : Lp ℂ 2 volume := 𝓕⁻ (hw₂.toLp w)
  have hFk : 𝓕 k = hw₂.toLp w := FourierInvPair.fourier_fourierInv_eq (hw₂.toLp w)
  have hpl := (Lp.inner_fourier_eq k f).symm
  rw [hFk, L2.inner_def, L2.inner_def] at hpl
  have hLHS : ∫ y : ℝ, ⟪(k : ℝ → ℂ) y, (f : ℝ → ℂ) y⟫_ℂ =
      ∫ y : ℝ, star (𝓕⁻ w y) * (f : ℝ → ℂ) y := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_fourierInv_toLp_l1_l2 hw₁ hw₂] with y hy
    rw [hy, RCLike.inner_apply, starRingEnd_apply, mul_comm]
  have hRHS : ∫ ξ : ℝ, ⟪(hw₂.toLp w : ℝ → ℂ) ξ, ((𝓕 f : Lp ℂ 2 volume) : ℝ → ℂ) ξ⟫_ℂ =
      𝓕⁻ h b := by
    rw [Real.fourierInv_eq']
    refine integral_congr_ae ?_
    filter_upwards [hw₂.coeFn_toLp] with ξ hξ
    have hstℝ : (starRingEnd ℝ) ξ = ξ := by rfl
    rw [hξ, RCLike.inner_apply, RCLike.inner_apply, hstℝ, smul_eq_mul]
    dsimp only [w, h, mC]
    rw [show -2 * (Real.pi : ℂ) * I * b * ξ = -(((2 * Real.pi * (b * ξ) : ℝ) : ℂ) * I)
      by push_cast; ring, map_mul, ← Complex.exp_conj, map_neg, map_mul, conj_ofReal, conj_I,
      mul_neg, neg_neg, conj_ofReal]
    ring
  exact (hRHS.symm.trans hpl.symm).trans hLHS

private noncomputable def upperExpReal (a ξ : ℝ) : ℝ :=
  (Set.Ioi (0 : ℝ)).indicator (fun t ↦ Real.exp (-2 * Real.pi * a * t)) ξ

private noncomputable def lowerExpReal (a ξ : ℝ) : ℝ :=
  (Set.Iio (0 : ℝ)).indicator (fun t ↦ -Real.exp (2 * Real.pi * a * t)) ξ

private lemma integrable_upperExpReal {a : ℝ} (ha : 0 < a) :
    Integrable (upperExpReal a) (volume : Measure ℝ) :=
  (integrable_indicator_iff measurableSet_Ioi).2 <| by
    simpa [mul_assoc] using integrableOn_exp_mul_Ioi (a := -2 * Real.pi * a)
      (by nlinarith [Real.pi_pos]) 0

private lemma integrable_lowerExpReal {a : ℝ} (ha : 0 < a) :
    Integrable (lowerExpReal a) (volume : Measure ℝ) :=
  (integrable_indicator_iff measurableSet_Iio).2 <|
    ((integrableOn_exp_mul_Iic (a := 2 * Real.pi * a) (by nlinarith [Real.pi_pos]) 0).neg).mono_set
      Set.Iio_subset_Iic_self

private lemma abs_upperExpReal_le {a : ℝ} (ha : 0 ≤ a) (ξ : ℝ) : |upperExpReal a ξ| ≤ 1 := by
  by_cases hξ : 0 < ξ
  · rw [upperExpReal, Set.indicator_of_mem hξ, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by linarith [Real.pi_pos]) ha) hξ.le
  · simp [upperExpReal, hξ]

private lemma abs_lowerExpReal_le {a : ℝ} (ha : 0 ≤ a) (ξ : ℝ) : |lowerExpReal a ξ| ≤ 1 := by
  by_cases hξ : ξ < 0
  · rw [lowerExpReal, Set.indicator_of_mem hξ, abs_neg, abs_of_pos (Real.exp_pos _),
      Real.exp_le_one_iff]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by linarith [Real.pi_pos]) ha) hξ.le
  · simp [lowerExpReal, hξ]

private lemma memLp_upperExpSym {a : ℝ} (ha : 0 ≤ a) :
    MemLp (fun ξ : ℝ ↦ (upperExpReal a ξ : ℂ)) ∞ (volume : Measure ℝ) :=
  memLp_top_of_bound
    (continuous_ofReal.comp_aestronglyMeasurable
      (((Real.continuous_exp.comp (by fun_prop)).measurable.indicator
        measurableSet_Ioi).aestronglyMeasurable))
    1 (Eventually.of_forall fun ξ ↦ by simpa using abs_upperExpReal_le ha ξ)

private lemma memLp_lowerExpSym {a : ℝ} (ha : 0 ≤ a) :
    MemLp (fun ξ : ℝ ↦ (lowerExpReal a ξ : ℂ)) ∞ (volume : Measure ℝ) :=
  memLp_top_of_bound
    (continuous_ofReal.comp_aestronglyMeasurable
      (((Real.continuous_exp.comp (by fun_prop)).neg.measurable.indicator
        measurableSet_Iio).aestronglyMeasurable))
    1 (Eventually.of_forall fun ξ ↦ by simpa using abs_lowerExpReal_le ha ξ)

private lemma fourierMultiplier_upperExpSym_ae {a : ℝ} (ha : 0 < a)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    (Lp.fourierMultiplierCLM ℂ ((memLp_upperExpSym ha.le).toLp
      (fun ξ : ℝ ↦ (upperExpReal a ξ : ℂ))) f : ℝ → ℂ) =ᵐ[volume]
      fun b : ℝ ↦ cauchyIntegral (b + a * I) (f : ℝ → ℂ) := by
  refine (coeFn_fourierMultiplierCLM_real_l1 (integrable_upperExpReal ha)
    (abs_upperExpReal_le ha.le) (memLp_upperExpSym ha.le) f).trans (Eventually.of_forall fun b ↦ ?_)
  dsimp only
  rw [cauchyIntegral_def, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only
  have hinv : 𝓕⁻ (fun ξ : ℝ ↦ cexp (-2 * Real.pi * I * b * ξ) * (upperExpReal a ξ : ℂ)) y =
      -(2 * Real.pi * I)⁻¹ * ((y : ℂ) - (b - a * I))⁻¹ := by
    rw [Real.fourierInv_eq']
    have heq : (fun ξ : ℝ ↦ cexp ((2 * Real.pi * ⟪ξ, y⟫_ℝ : ℝ) * I) •
        (cexp (-2 * Real.pi * I * b * ξ) * (upperExpReal a ξ : ℂ))) =
        (Set.Ioi 0).indicator
          (fun ξ : ℝ ↦ cexp ((-2 * Real.pi * ((a : ℂ) - I * ((y : ℂ) - b))) * ξ)) := by
      ext ξ
      rw [RCLike.inner_apply, conj_trivial, smul_eq_mul, upperExpReal]
      by_cases hξ : 0 < ξ
      · rw [Set.indicator_of_mem hξ, Set.indicator_of_mem hξ, Complex.ofReal_exp, ← mul_assoc,
          ← Complex.exp_add, ← Complex.exp_add]
        congr 1; push_cast; ring
      · simp [hξ]
    have hre : (-2 * (Real.pi : ℂ) * ((a : ℂ) - I * ((y : ℂ) - b))).re < 0 := by
      have : (-2 * (Real.pi : ℂ) * ((a : ℂ) - I * ((y : ℂ) - b))).re = -2 * Real.pi * a := by simp
      rw [this]; nlinarith [Real.pi_pos]
    rw [heq, integral_indicator measurableSet_Ioi, integral_exp_mul_complex_Ioi hre 0]
    simp only [ofReal_zero, mul_zero, Complex.exp_zero]
    have hne1 : -2 * (Real.pi : ℂ) * ((a : ℂ) - I * ((y : ℂ) - b)) ≠ 0 :=
      fun h ↦ by rw [h] at hre; simp at hre
    have hne2 : (y : ℂ) - (b - a * I) ≠ 0 :=
      cauchyKernel_ne_zero (z := (b : ℂ) - a * I) (by simpa using ha.ne') y
    have hne3 : (a : ℂ) - I * ((y : ℂ) - b) ≠ 0 := right_ne_zero_of_mul hne1
    field_simp [hne1, hne2, hne3, ofReal_ne_zero.mpr Real.pi_ne_zero, I_ne_zero]
    ring_nf; simp [Complex.I_sq]; ring
  rw [hinv, ← starRingEnd_apply, map_mul, map_neg, map_inv₀, map_mul, map_mul, map_ofNat,
    conj_ofReal, conj_I, map_inv₀, map_sub, map_sub, conj_ofReal, conj_ofReal, map_mul,
    conj_ofReal, conj_I]
  ring_nf

private lemma fourierMultiplier_lowerExpSym_ae {a : ℝ} (ha : 0 < a)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    (Lp.fourierMultiplierCLM ℂ ((memLp_lowerExpSym ha.le).toLp
      (fun ξ : ℝ ↦ (lowerExpReal a ξ : ℂ))) f : ℝ → ℂ) =ᵐ[volume]
      fun b : ℝ ↦ cauchyIntegral (b - a * I) (f : ℝ → ℂ) := by
  refine (coeFn_fourierMultiplierCLM_real_l1 (integrable_lowerExpReal ha)
    (abs_lowerExpReal_le ha.le) (memLp_lowerExpSym ha.le) f).trans (Eventually.of_forall fun b ↦ ?_)
  dsimp only
  rw [cauchyIntegral_def, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only
  have hinv : 𝓕⁻ (fun ξ : ℝ ↦ cexp (-2 * Real.pi * I * b * ξ) * (lowerExpReal a ξ : ℂ)) y =
      -(2 * Real.pi * I)⁻¹ * ((y : ℂ) - (b + a * I))⁻¹ := by
    rw [Real.fourierInv_eq']
    have heq : (fun ξ : ℝ ↦ cexp ((2 * Real.pi * ⟪ξ, y⟫_ℝ : ℝ) * I) •
        (cexp (-2 * Real.pi * I * b * ξ) * (lowerExpReal a ξ : ℂ))) =
        (Set.Iio 0).indicator
          (fun ξ : ℝ ↦ -cexp ((2 * Real.pi * ((a : ℂ) + I * ((y : ℂ) - b))) * ξ)) := by
      ext ξ
      rw [RCLike.inner_apply, conj_trivial, smul_eq_mul, lowerExpReal]
      by_cases hξ : ξ < 0
      · rw [Set.indicator_of_mem hξ, Set.indicator_of_mem hξ, ofReal_neg, Complex.ofReal_exp,
          mul_neg, mul_neg, ← Complex.exp_add, ← Complex.exp_add]
        congr 2; push_cast; ring
      · simp [hξ]
    have hre : 0 < (2 * (Real.pi : ℂ) * ((a : ℂ) + I * ((y : ℂ) - b))).re := by
      have : (2 * (Real.pi : ℂ) * ((a : ℂ) + I * ((y : ℂ) - b))).re = 2 * Real.pi * a := by simp
      rw [this]; nlinarith [Real.pi_pos]
    rw [heq, integral_indicator measurableSet_Iio, ← integral_Iic_eq_integral_Iio, integral_neg,
      integral_exp_mul_complex_Iic hre 0]
    simp only [ofReal_zero, mul_zero, Complex.exp_zero]
    have hne1 : 2 * (Real.pi : ℂ) * ((a : ℂ) + I * ((y : ℂ) - b)) ≠ 0 :=
      fun h ↦ by rw [h] at hre; simp at hre
    have hne2 : (y : ℂ) - (b + a * I) ≠ 0 :=
      cauchyKernel_ne_zero (z := (b : ℂ) + a * I) (by simpa using ha.ne') y
    have hne3 : (a : ℂ) + I * ((y : ℂ) - b) ≠ 0 := right_ne_zero_of_mul hne1
    field_simp [hne1, hne2, hne3, ofReal_ne_zero.mpr Real.pi_ne_zero, I_ne_zero]
    ring_nf; simp [Complex.I_sq]; ring
  rw [hinv, ← starRingEnd_apply, map_mul, map_neg, map_inv₀, map_mul, map_mul, map_ofNat,
    conj_ofReal, conj_I, map_inv₀, map_sub, map_add, conj_ofReal, conj_ofReal, map_mul,
    conj_ofReal, conj_I]
  ring_nf

/-- Normalized upper Cauchy slice from the first component of `cauchyPairFunctional` (`p = 2`). -/
noncomputable def cauchyPlusSliceFn (f : Lp ℂ 2 (volume : Measure ℝ)) {a : ℝ} (ha : 0 < a)
    (b : ℝ) : ℂ :=
  ((a ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
    (covariantTransformRep (affineLpRep 2) (cauchyPairFunctional 2 ENNReal.ofNat_ne_top) f
      (Aff.mkPair a b ha)).1

theorem cauchyPlusSliceFn_def (f : Lp ℂ 2 (volume : Measure ℝ)) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    cauchyPlusSliceFn f ha b =
      ((a ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        (covariantTransformRep (affineLpRep 2) (cauchyPairFunctional 2 ENNReal.ofNat_ne_top) f
          (Aff.mkPair a b ha)).1 := by rfl

/-- Normalized lower Cauchy slice from the second component of `cauchyPairFunctional` (`p = 2`). -/
noncomputable def cauchyMinusSliceFn (f : Lp ℂ 2 (volume : Measure ℝ)) {a : ℝ} (ha : 0 < a)
    (b : ℝ) : ℂ :=
  ((a ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
    (covariantTransformRep (affineLpRep 2) (cauchyPairFunctional 2 ENNReal.ofNat_ne_top) f
      (Aff.mkPair a b ha)).2

theorem cauchyMinusSliceFn_def (f : Lp ℂ 2 (volume : Measure ℝ)) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    cauchyMinusSliceFn f ha b =
      ((a ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        (covariantTransformRep (affineLpRep 2) (cauchyPairFunctional 2 ENNReal.ofNat_ne_top) f
          (Aff.mkPair a b ha)).2 := by rfl

theorem cauchyPlusSliceFn_eq_cauchyIntegral (f : Lp ℂ 2 (volume : Measure ℝ)) {a : ℝ} (ha : 0 < a)
    (b : ℝ) : cauchyPlusSliceFn f ha b = cauchyIntegral (b + a * I) (f : ℝ → ℂ) := by
  have h := covariantTransformRep_cauchyPlus_normalized (p := 2) ENNReal.ofNat_ne_top f
    (Aff.mkPair a b ha)
  simpa [cauchyPlusSliceFn_def, ENNReal.toReal_ofNat] using h

theorem cauchyMinusSliceFn_eq_cauchyIntegral (f : Lp ℂ 2 (volume : Measure ℝ)) {a : ℝ} (ha : 0 < a)
    (b : ℝ) : cauchyMinusSliceFn f ha b = cauchyIntegral (b - a * I) (f : ℝ → ℂ) := by
  have h := covariantTransformRep_cauchyMinus_normalized (p := 2) ENNReal.ofNat_ne_top f
    (Aff.mkPair a b ha)
  simpa [cauchyMinusSliceFn_def, ENNReal.toReal_ofNat] using h

theorem memLp_cauchyPlusSliceFn (f : Lp ℂ 2 (volume : Measure ℝ)) {a : ℝ} (ha : 0 < a) :
    MemLp (cauchyPlusSliceFn f ha) 2 (volume : Measure ℝ) :=
  (Lp.memLp _).ae_eq <| (fourierMultiplier_upperExpSym_ae ha f).trans
    (Eventually.of_forall fun b ↦ (cauchyPlusSliceFn_eq_cauchyIntegral f ha b).symm)

theorem memLp_cauchyMinusSliceFn (f : Lp ℂ 2 (volume : Measure ℝ)) {a : ℝ} (ha : 0 < a) :
    MemLp (cauchyMinusSliceFn f ha) 2 (volume : Measure ℝ) :=
  (Lp.memLp _).ae_eq <| (fourierMultiplier_lowerExpSym_ae ha f).trans
    (Eventually.of_forall fun b ↦ (cauchyMinusSliceFn_eq_cauchyIntegral f ha b).symm)

private lemma norm_toLp_top_le_one {g : ℝ → ℂ} (hg : MemLp g ∞ (volume : Measure ℝ))
    (hb : ∀ ξ : ℝ, ‖g ξ‖ ≤ 1) : ‖hg.toLp g‖ ≤ 1 := by
  rw [Lp.norm_toLp]
  have hle : eLpNorm g ∞ volume ≤ 1 := by
    rw [eLpNorm_exponent_top hg.aestronglyMeasurable]
    simpa using eLpNormEssSup_le_of_ae_bound (Eventually.of_forall hb)
  simpa using ENNReal.toReal_mono ENNReal.one_ne_top hle

/-- **Example 7 (Eq. (7), `covariant-transfrom.tex:281-285`, upper Sokhotski–Plemelj `L²(ℝ)`
limit)**: as `a → 0⁺`, the upper Cauchy slice from `(F_+, F_-)` converges in `L²(ℝ)` to
`hardyPlusProj f`. -/
theorem tendsto_cauchyPlusSliceFn_nhdsGT (f : Lp ℂ 2 (volume : Measure ℝ)) :
    Tendsto
      (fun a : ℝ ↦
        if ha : 0 < a then (memLp_cauchyPlusSliceFn f ha).toLp (cauchyPlusSliceFn f ha) else 0)
      (𝓝[>] 0) (𝓝 (hardyPlusProj f)) := by
  let m : ℝ → Lp ℂ ∞ volume := fun a ↦
    if ha : 0 ≤ a then (memLp_upperExpSym ha).toLp (fun ξ ↦ (upperExpReal a ξ : ℂ)) else 0
  have hm₀ : hardyPlusSymbol =
      (memLp_upperExpSym le_rfl).toLp (fun ξ ↦ (upperExpReal 0 ξ : ℂ)) := by
    apply Lp.ext
    filter_upwards [memLp_hardyPlusSymbolFun.coeFn_toLp, (memLp_upperExpSym le_rfl).coeFn_toLp]
      with ξ h1 h2
    rw [hardyPlusSymbol_def, h1, h2, hardyPlusSymbolFun_apply, upperExpReal]
    by_cases hξ : 0 < ξ <;> simp [hξ]
  refine tendsto_iff_seq_tendsto.2 fun s hs ↦ ?_
  have hs_pos : ∀ᶠ n in atTop, 0 < s n := hs.eventually self_mem_nhdsWithin
  have hs0 : Tendsto s atTop (𝓝 0) := tendsto_nhds_of_tendsto_nhdsWithin hs
  have hC : ∀ᶠ n in atTop, ‖m (s n)‖ ≤ 1 := hs_pos.mono fun n hn ↦ by
    simp only [m, hn.le, ↓reduceDIte]
    exact norm_toLp_top_le_one _ fun ξ ↦ by simpa using abs_upperExpReal_le hn.le ξ
  have hae_seq : ∀ᵐ ξ : ℝ ∂volume, ∀ n : ℕ, 0 ≤ s n →
      (m (s n) : ℝ → ℂ) ξ = (upperExpReal (s n) ξ : ℂ) := by
    refine ae_all_iff.2 fun n ↦ ?_
    by_cases hn : 0 ≤ s n
    · filter_upwards [(memLp_upperExpSym hn).coeFn_toLp] with ξ hξ _
      simp [m, hn, hξ]
    · exact Eventually.of_forall fun _ h ↦ absurd h hn
  have hlim : ∀ᵐ ξ : ℝ ∂volume, Tendsto (fun n ↦ (m (s n) : ℝ → ℂ) ξ) atTop
      (𝓝 ((hardyPlusSymbol : ℝ → ℂ) ξ)) := by
    rw [hm₀]
    filter_upwards [hae_seq, (memLp_upperExpSym le_rfl).coeFn_toLp] with ξ hseq h0
    rw [h0]
    have ht : Tendsto (fun n ↦ (upperExpReal (s n) ξ : ℂ)) atTop (𝓝 (upperExpReal 0 ξ : ℂ)) := by
      by_cases hξ : 0 < ξ
      · have hmem : ξ ∈ Set.Ioi (0 : ℝ) := hξ
        simp only [upperExpReal, Set.indicator_of_mem hmem]
        have hc : Continuous (fun x : ℝ ↦ ((Real.exp (-2 * Real.pi * x * ξ) : ℝ) : ℂ)) := by
          fun_prop
        exact (hc.tendsto 0).comp hs0
      · simp [upperExpReal, hξ]
    exact ht.congr' (hs_pos.mono fun n hn ↦ (hseq n hn.le).symm)
  rw [hardyPlusProj_def]
  have hmult := Lp.tendsto_fourierMultiplierCLM_apply (m := fun n ↦ m (s n)) hC hlim f
  refine hmult.congr' (hs_pos.mono fun n hn ↦ ?_)
  dsimp only [Function.comp_def]
  simp only [m, hn, hn.le, ↓reduceDIte]
  apply Lp.ext
  exact (fourierMultiplier_upperExpSym_ae hn f).trans <|
    (EventuallyEq.of_eq (funext fun b ↦ (cauchyPlusSliceFn_eq_cauchyIntegral f hn b).symm)).trans
      (memLp_cauchyPlusSliceFn f hn).coeFn_toLp.symm

/-- **Example 7 (Eq. (7), `covariant-transfrom.tex:281-285`, lower Sokhotski–Plemelj `L²(ℝ)`
limit)**: as `a → 0⁺`, the lower Cauchy slice from `(F_+, F_-)` converges in `L²(ℝ)` to
`-hardyMinusProj f`. -/
theorem tendsto_cauchyMinusSliceFn_nhdsGT (f : Lp ℂ 2 (volume : Measure ℝ)) :
    Tendsto
      (fun a : ℝ ↦
        if ha : 0 < a then (memLp_cauchyMinusSliceFn f ha).toLp (cauchyMinusSliceFn f ha) else 0)
      (𝓝[>] 0) (𝓝 (-hardyMinusProj f)) := by
  have hlim : hardyPlusProj f - f = -hardyMinusProj f := by
    conv_lhs => rhs; rw [← hardyPlusProj_add_hardyMinusProj f]
    abel
  refine (hlim ▸ (tendsto_cauchyPlusSliceFn_nhdsGT f).sub (tendsto_cauchyJumpSliceFn_nhdsGT f))
    |>.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
  simp only [ha, ↓reduceDIte]
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub ((memLp_cauchyPlusSliceFn f ha).toLp _)
      ((memLp_cauchyJumpSliceFn f ha).toLp _),
    (memLp_cauchyPlusSliceFn f ha).coeFn_toLp, (memLp_cauchyJumpSliceFn f ha).coeFn_toLp,
    (memLp_cauchyMinusSliceFn f ha).coeFn_toLp] with b hsub hp hj hm
  rw [hsub, Pi.sub_apply, hp, hj, hm, cauchyPlusSliceFn_def, cauchyMinusSliceFn_def,
    cauchyJumpSliceFn_def]
  simp only [covariantTransformRep_apply, cauchyPairFunctional_apply]
  ring

/-- **Example 7 (Eq. (7), `covariant-transfrom.tex:281-285`, Sokhotski–Plemelj `L²(ℝ)` jump
identity)**: the difference `f_+ - f_-` of the boundary limits `hardyPlusProj f` and
`-hardyMinusProj f` equals `f`. -/
theorem hardyPlusProj_sub_neg_hardyMinusProj (f : Lp ℂ 2 (volume : Measure ℝ)) :
    hardyPlusProj f - (-hardyMinusProj f) = f := by
  rw [sub_neg_eq_add, hardyPlusProj_add_hardyMinusProj]

private lemma poissonIntegral_eq_cauchySub {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (f : Lp ℂ p (volume : Measure ℝ)) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    poissonIntegral (f : ℝ → ℂ) a b =
      cauchyIntegral (b + a * I) (f : ℝ → ℂ) - cauchyIntegral (b - a * I) (f : ℝ → ℂ) := by
  let g : Aff := Aff.mkPair a b ha
  have h := covariantTransformRep_cauchySub_eq_poisson hp_top f g
  have hsub : covariantTransformRep (affineLpRep p)
      (cauchyPlusFunctional p hp_top - cauchyMinusFunctional p hp_top) f g =
      covariantTransformRep (affineLpRep p) (cauchyPlusFunctional p hp_top) f g -
        covariantTransformRep (affineLpRep p) (cauchyMinusFunctional p hp_top) f g := by
    simp [covariantTransformRep_apply]
  rw [hsub] at h
  have hm := congrArg (((g.a ^ (-(1 / p.toReal) : ℝ) : ℝ) : ℂ) * ·) h
  rw [mul_sub, covariantTransformRep_cauchyPlus_normalized,
    covariantTransformRep_cauchyMinus_normalized, ← mul_assoc, ← ofReal_mul,
    ← Real.rpow_add g.a_pos, neg_add_cancel, Real.rpow_zero, ofReal_one, one_mul] at hm
  simpa [g] using hm.symm

private lemma conjugatePoissonIntegral_eq_cauchyAdd {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (f : Lp ℂ p (volume : Measure ℝ)) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    conjugatePoissonIntegral (f : ℝ → ℂ) a b =
      cauchyIntegral (b + a * I) (f : ℝ → ℂ) + cauchyIntegral (b - a * I) (f : ℝ → ℂ) := by
  let g : Aff := Aff.mkPair a b ha
  have h := covariantTransformRep_cauchyAdd_eq_conjugatePoisson hp_top f g
  have hadd : covariantTransformRep (affineLpRep p)
      (cauchyPlusFunctional p hp_top + cauchyMinusFunctional p hp_top) f g =
      covariantTransformRep (affineLpRep p) (cauchyPlusFunctional p hp_top) f g +
        covariantTransformRep (affineLpRep p) (cauchyMinusFunctional p hp_top) f g := by
    simp [covariantTransformRep_apply]
  rw [hadd] at h
  have hm := congrArg (((g.a ^ (-(1 / p.toReal) : ℝ) : ℝ) : ℂ) * ·) h
  rw [mul_add, covariantTransformRep_cauchyPlus_normalized,
    covariantTransformRep_cauchyMinus_normalized, ← mul_assoc, ← ofReal_mul,
    ← Real.rpow_add g.a_pos, neg_add_cancel, Real.rpow_zero, ofReal_one, one_mul] at hm
  simpa [g] using hm.symm

/-- On `L²(ℝ)`, the conjugate Poisson integral of `f` agrees almost everywhere with the Poisson
integral of `i • hilbertTransform f`. -/
theorem conjugatePoissonIntegral_ae_eq_poissonIntegral_hilbertTransform {a : ℝ} (ha : 0 < a)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    (fun b : ℝ ↦ conjugatePoissonIntegral (f : ℝ → ℂ) a b) =ᵐ[volume]
      fun b : ℝ ↦ poissonIntegral ((I • hilbertTransform f : Lp ℂ 2 (volume : Measure ℝ)) :
        ℝ → ℂ) a b := by
  let mP : Lp ℂ ∞ volume := (memLp_upperExpSym ha.le).toLp (fun ξ ↦ (upperExpReal a ξ : ℂ))
  let mM : Lp ℂ ∞ volume := (memLp_lowerExpSym ha.le).toLp (fun ξ ↦ (lowerExpReal a ξ : ℂ))
  have hSub_ae : ∀ g : Lp ℂ 2 volume,
      (Lp.fourierMultiplierCLM ℂ (mP - mM) g : ℝ → ℂ) =ᵐ[volume]
        fun b : ℝ ↦ poissonIntegral (g : ℝ → ℂ) a b := fun g ↦ by
    rw [sub_eq_add_neg, Lp.fourierMultiplierCLM_add,
      show -mM = (-1 : ℂ) • mM by simp, Lp.fourierMultiplierCLM_smul, add_apply, smul_apply]
    filter_upwards [Lp.coeFn_add (Lp.fourierMultiplierCLM ℂ mP g)
        ((-1 : ℂ) • Lp.fourierMultiplierCLM ℂ mM g),
      Lp.coeFn_smul (-1 : ℂ) (Lp.fourierMultiplierCLM ℂ mM g),
      fourierMultiplier_upperExpSym_ae ha g, fourierMultiplier_lowerExpSym_ae ha g]
      with b h1 h2 hp hm
    rw [h1, Pi.add_apply, h2, Pi.smul_apply, hp, hm,
      poissonIntegral_eq_cauchySub ENNReal.ofNat_ne_top g ha b]
    ring
  have hAdd_ae : (Lp.fourierMultiplierCLM ℂ (mP + mM) f : ℝ → ℂ) =ᵐ[volume]
      fun b : ℝ ↦ conjugatePoissonIntegral (f : ℝ → ℂ) a b := by
    rw [Lp.fourierMultiplierCLM_add, add_apply]
    filter_upwards [Lp.coeFn_add (Lp.fourierMultiplierCLM ℂ mP f) (Lp.fourierMultiplierCLM ℂ mM f),
      fourierMultiplier_upperExpSym_ae ha f, fourierMultiplier_lowerExpSym_ae ha f]
      with b h1 hp hm
    rw [h1, Pi.add_apply, hp, hm, conjugatePoissonIntegral_eq_cauchyAdd ENNReal.ofNat_ne_top f ha b]
  have hsym : mP + mM = (mP - mM) • (I • TauCeti.rieszSymbolLp (1 : ℝ)) := by
    apply Lp.ext
    have hne0 : ∀ᵐ ξ : ℝ ∂volume, ξ ≠ 0 := by
      rw [Filter.Eventually]; change (volume : Measure ℝ) {ξ : ℝ | ¬ ξ ≠ 0} = 0; simp
    filter_upwards [Lp.coeFn_add mP mM,
      Lp.coeFn_lpSMul (r := ∞) (mP - mM) (I • TauCeti.rieszSymbolLp (1 : ℝ)),
      Lp.coeFn_sub mP mM, Lp.coeFn_smul I (TauCeti.rieszSymbolLp (1 : ℝ)),
      (memLp_upperExpSym ha.le).coeFn_toLp, (memLp_lowerExpSym ha.le).coeFn_toLp,
      TauCeti.coeFn_rieszSymbolLp (1 : ℝ), hne0] with ξ hadd hsm hsub hc hp hm hr hnz
    rw [hadd, Pi.add_apply, hsm, Pi.smul_apply', smul_eq_mul, hsub, Pi.sub_apply, hc,
      Pi.smul_apply, smul_eq_mul, hp, hm, hr, TauCeti.rieszSymbol_apply, RCLike.inner_apply,
      conj_trivial, one_mul, Real.norm_eq_abs]
    rcases lt_trichotomy ξ 0 with hlt | rfl | hgt
    · have habs : |ξ| = -ξ := abs_of_neg hlt
      have hdiv : ξ / |ξ| = -1 := by rw [habs]; field_simp [hlt.ne]
      rw [hdiv, upperExpReal, lowerExpReal, Set.indicator_of_notMem hlt.not_gt,
        Set.indicator_of_mem hlt]
      push_cast; ring_nf; simp [Complex.I_sq]
    · exact absurd rfl hnz
    · have habs : |ξ| = ξ := abs_of_pos hgt
      have hdiv : ξ / |ξ| = 1 := by rw [habs, div_self hgt.ne']
      rw [hdiv, upperExpReal, lowerExpReal, Set.indicator_of_mem hgt,
        Set.indicator_of_notMem hgt.not_gt]
      push_cast; ring_nf; simp [Complex.I_sq]
  have hop : Lp.fourierMultiplierCLM ℂ (mP + mM) f =
      Lp.fourierMultiplierCLM ℂ (mP - mM) (I • hilbertTransform f) := by
    rw [hsym, ← Lp.fourierMultiplierCLM_fourierMultiplierCLM_apply, Lp.fourierMultiplierCLM_smul,
      smul_apply, ← TauCeti.rieszTransform_def, ← hilbertTransform_def]
  exact hAdd_ae.symm.trans (hop ▸ hSub_ae (I • hilbertTransform f))

end PairAndL2SokhotskiPlemelj

/-! ### `Lᵖ(ℝ)` Horizontal-Slice Bounds (`1 < p < ∞`) and Boundary Jump Convergence -/

section HardyLpAndJump

private lemma poissonIntegral_eq_convolution (a : ℝ) (g : ℝ → ℂ) :
    ((fun t : ℝ ↦ (poissonKernel a 0 t : ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] g) =
      poissonIntegral g a := by
  ext b
  rw [poissonIntegral_def]
  change (∫ t : ℝ, (poissonKernel a 0 t : ℂ) * g (b - t)) =
    ∫ y : ℝ, (poissonKernel a b y : ℂ) * g y
  let h : ℝ → ℂ := fun y ↦ (poissonKernel a b y : ℂ) * g y
  have h1 := Measure.integral_comp_mul_left (fun u : ℝ ↦ h (u + b)) (-1)
  rw [inv_neg, inv_one, abs_neg, abs_one, one_smul, integral_add_right_eq_self h b] at h1
  refine (integral_congr_ae (Eventually.of_forall fun t ↦ ?_)).trans h1
  dsimp only [h]
  have hk : poissonKernel a 0 t = poissonKernel a b (-1 * t + b) := by
    simp only [poissonKernel_def]; ring
  rw [hk, show b - t = -1 * t + b by ring]

theorem aestronglyMeasurable_poissonIntegral {a : ℝ} {g : ℝ → ℂ}
    (hg : AEStronglyMeasurable g (volume : Measure ℝ)) :
    AEStronglyMeasurable (poissonIntegral g a) (volume : Measure ℝ) := by
  rw [← poissonIntegral_eq_convolution]
  exact (Measurable.aestronglyMeasurable (by simp only [poissonKernel_def]; fun_prop)).convolution
    (ContinuousLinearMap.mul ℂ ℂ) hg

/-- Young's `L¹ * Lᵖ` inequality for the Poisson integral (`1 ≤ p ≤ ∞`, `a > 0`). -/
theorem eLpNorm_poissonIntegral_le {p : ℝ≥0∞} (hp : 1 ≤ p) {a : ℝ} (ha : 0 < a) {g : ℝ → ℂ}
    (hg : AEStronglyMeasurable g (volume : Measure ℝ)) :
    eLpNorm (poissonIntegral g a) p (volume : Measure ℝ) ≤ eLpNorm g p (volume : Measure ℝ) := by
  let k : ℝ → ℂ := fun t ↦ (poissonKernel a 0 t : ℂ)
  have hk_meas : AEStronglyMeasurable k volume :=
    Measurable.aestronglyMeasurable (by simp only [k, poissonKernel_def]; fun_prop)
  have hk1 : eLpNorm k 1 volume = 1 := by
    rw [eLpNorm_one_eq_lintegral_eNorm hk_meas]
    have heq : (fun t : ℝ ↦ ‖k t‖ₑ) = fun t : ℝ ↦ ENNReal.ofReal (poissonKernel a 0 t) := by
      ext t
      rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (poissonKernel_nonneg ha.le 0 t)]
    rw [heq, ← ofReal_integral_eq_lintegral_ofReal (integrable_poissonKernel ha 0)
      (Eventually.of_forall (poissonKernel_nonneg ha.le 0)), integral_poissonKernel ha 0,
      ENNReal.ofReal_one]
  have hL : ‖ContinuousLinearMap.mul ℂ ℂ‖ₑ = 1 := by
    rw [← ofReal_norm, ContinuousLinearMap.opNorm_mul, ENNReal.ofReal_one]
  rw [← poissonIntegral_eq_convolution]
  simpa [hL, hk1] using MeasureTheory.eLpNorm_convolution_le (L := ContinuousLinearMap.mul ℂ ℂ)
    hk_meas hg hp

theorem memLp_poissonIntegral {p : ℝ≥0∞} [hp1 : Fact (1 ≤ p)] {a : ℝ} (ha : 0 < a)
    (f : Lp ℂ p (volume : Measure ℝ)) :
    MemLp (poissonIntegral (f : ℝ → ℂ) a) p (volume : Measure ℝ) :=
  (eLpNorm_poissonIntegral_le hp1.out ha (Lp.aestronglyMeasurable f)).trans_lt
    (Lp.eLpNorm_lt_top f)

private lemma continuous_conjugatePoissonIntegral_lp {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (f : Lp ℂ p (volume : Measure ℝ)) {a : ℝ} (ha : 0 < a) :
    Continuous (fun b : ℝ ↦ conjugatePoissonIntegral (f : ℝ → ℂ) a b) := by
  have heq : (fun b : ℝ ↦ conjugatePoissonIntegral (f : ℝ → ℂ) a b) =
      fun b : ℝ ↦ upperCauchyExt (f : ℝ → ℂ) (b + a * I) +
        lowerCauchyExt (f : ℝ → ℂ) (b - a * I) :=
    funext (conjugatePoissonIntegral_eq_cauchyAdd hp_top f ha)
  rw [heq]
  have hc1 : Continuous (fun b : ℝ ↦ upperCauchyExt (f : ℝ → ℂ) (b + a * I)) :=
    (differentiableOn_upperCauchyExt hp_top f).continuousOn.comp_continuous (by fun_prop)
      fun b ↦ by simpa using ha
  have hc2 : Continuous (fun b : ℝ ↦ lowerCauchyExt (f : ℝ → ℂ) (b - a * I)) :=
    (differentiableOn_lowerCauchyExt hp_top f).continuousOn.comp_continuous (by fun_prop)
      fun b ↦ by simpa using ha
  exact hc1.add hc2

/-- Uniform `Lᵖ(ℝ)` horizontal-slice bound for `conjugatePoissonIntegral` (`1 < p < ∞`). -/
theorem exists_eLpNorm_conjugatePoissonIntegral_le {p : ℝ≥0∞} [hp1 : Fact (1 ≤ p)] (hp : 1 < p)
    (hp_top : p ≠ ∞) :
    ∃ C : ℝ≥0, ∀ (f : Lp ℂ p (volume : Measure ℝ)) ⦃a : ℝ⦄, 0 < a →
      eLpNorm (conjugatePoissonIntegral (f : ℝ → ℂ) a) p (volume : Measure ℝ) ≤
        C * eLpNorm f p (volume : Measure ℝ) := by
  obtain ⟨C_H, hC_H⟩ := exists_eLpNorm_hilbertTransform_le hp hp_top
  refine ⟨C_H, fun f a ha ↦ ?_⟩
  have hsch : ∀ φ : 𝓢(ℝ, ℂ),
      eLpNorm (conjugatePoissonIntegral (φ : ℝ → ℂ) a) p volume ≤
        C_H * eLpNorm (φ : ℝ → ℂ) p volume := fun φ ↦ by
    let φ₂ : Lp ℂ 2 volume := φ.toLp 2
    have hcongr : conjugatePoissonIntegral (φ : ℝ → ℂ) a =
        conjugatePoissonIntegral (φ₂ : ℝ → ℂ) a := by
      ext b; simp only [conjugatePoissonIntegral_def]; congr 1
      refine integral_congr_ae ?_
      filter_upwards [φ.coeFn_toLp 2 volume] with y hy
      rw [hy]
    rw [hcongr, eLpNorm_congr_ae (conjugatePoissonIntegral_ae_eq_poissonIntegral_hilbertTransform
      ha φ₂)]
    have hsm : eLpNorm ((I • hilbertTransform φ₂ : Lp ℂ 2 volume) : ℝ → ℂ) p volume =
        eLpNorm (hilbertTransform φ₂ : ℝ → ℂ) p volume := by
      rw [eLpNorm_congr_ae (Lp.coeFn_smul I (hilbertTransform φ₂)), eLpNorm_const_smul,
        ← ofReal_norm, norm_I, ENNReal.ofReal_one, one_mul]
    exact (eLpNorm_poissonIntegral_le hp1.out ha (Lp.aestronglyMeasurable _)).trans <|
      hsm.trans_le <| (hC_H φ₂).trans_eq (by rw [eLpNorm_congr_ae (φ.coeFn_toLp 2 volume)])
  obtain ⟨u, hu⟩ : ∃ u : ℕ → 𝓢(ℝ, ℂ), Tendsto (fun n ↦ (u n).toLp p) atTop (𝓝 f) := by
    have := (SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℂ) (p := p) (μ := volume)
      hp_top).closure_range ▸ Set.mem_univ f
    obtain ⟨v, hv, hvf⟩ := mem_closure_iff_seq_limit.1 this
    choose u hu using hv
    exact ⟨u, hvf.congr fun n ↦ (hu n).symm⟩
  have hpt : ∀ b : ℝ, Tendsto (fun n ↦ conjugatePoissonIntegral (u n : ℝ → ℂ) a b) atTop
      (𝓝 (conjugatePoissonIntegral (f : ℝ → ℂ) a b)) := fun b ↦ by
    let hc : ENNReal.HolderConjugate (1 - p⁻¹)⁻¹ p :=
      (ENNReal.HolderConjugate.inv_one_sub_inv' hp1.out).symm
    let L₁ : StrongDual ℂ (Lp ℂ p volume) := @cauchyFunctionalAux p (1 - p⁻¹)⁻¹ hp1
      ⟨(one_lt_conjExp hp_top).le⟩ hc (one_lt_conjExp hp_top) (b + a * I) (by simpa using ha.ne')
    let L₂ : StrongDual ℂ (Lp ℂ p volume) := @cauchyFunctionalAux p (1 - p⁻¹)⁻¹ hp1
      ⟨(one_lt_conjExp hp_top).le⟩ hc (one_lt_conjExp hp_top) (b - a * I) (by simpa using ha.ne')
    have hL : ∀ g : Lp ℂ p volume,
        L₁ g + L₂ g = conjugatePoissonIntegral (g : ℝ → ℂ) a b := fun g ↦ by
      rw [conjugatePoissonIntegral_eq_cauchyAdd hp_top g ha b, cauchyIntegral_def,
        cauchyIntegral_def]
      exact (@cauchyFunctionalAux_apply p (1 - p⁻¹)⁻¹ hp1 ⟨(one_lt_conjExp hp_top).le⟩ hc
        (one_lt_conjExp hp_top) (b + a * I) (by simpa using ha.ne') g).trans rfl ▸
        congrArg (_ + ·) (@cauchyFunctionalAux_apply p (1 - p⁻¹)⁻¹ hp1
          ⟨(one_lt_conjExp hp_top).le⟩ hc (one_lt_conjExp hp_top) (b - a * I)
          (by simpa using ha.ne') g)
    have h1 := ((L₁ + L₂).continuous.tendsto f).comp hu
    simp only [Function.comp_def, add_apply, hL] at h1
    refine h1.congr fun n ↦ ?_
    simp only [conjugatePoissonIntegral_def]
    congr 1; refine integral_congr_ae ?_
    filter_upwards [(u n).coeFn_toLp p volume] with y hy
    rw [hy]
  have hmeas : ∀ n : ℕ, AEStronglyMeasurable (conjugatePoissonIntegral (u n : ℝ → ℂ) a) volume :=
    fun n ↦ by
      have heq : conjugatePoissonIntegral (u n : ℝ → ℂ) a =
          conjugatePoissonIntegral (((u n).toLp p : Lp ℂ p volume) : ℝ → ℂ) a := by
        ext b; simp only [conjugatePoissonIntegral_def]; congr 1; refine integral_congr_ae ?_
        filter_upwards [(u n).coeFn_toLp p volume] with y hy; rw [hy]
      rw [heq]
      exact (continuous_conjugatePoissonIntegral_lp hp_top ((u n).toLp p) ha).aestronglyMeasurable
  have hn_norm : Tendsto (fun n ↦ eLpNorm (u n : ℝ → ℂ) p volume) atTop
      (𝓝 (eLpNorm f p volume)) := by
    have heq : (fun n ↦ eLpNorm (u n : ℝ → ℂ) p volume) =
        fun n ↦ ENNReal.ofReal ‖(u n).toLp p‖ := by
      ext n
      rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _),
        eLpNorm_congr_ae ((u n).coeFn_toLp p volume)]
    have hf_eq : eLpNorm f p volume = ENNReal.ofReal ‖f‖ := by
      rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top f)]
    rw [heq, hf_eq]
    exact (ENNReal.continuous_ofReal.tendsto ‖f‖).comp hu.norm
  refine ENNReal.le_of_forall_pos_le_add fun ε hε hfin ↦ ?_
  have ht_mul : Tendsto (fun n ↦ (C_H : ℝ≥0∞) * eLpNorm (u n : ℝ → ℂ) p volume) atTop
      (𝓝 ((C_H : ℝ≥0∞) * eLpNorm f p volume)) :=
    ENNReal.Tendsto.const_mul hn_norm (Or.inr ENNReal.coe_ne_top)
  have hlt : (C_H : ℝ≥0∞) * eLpNorm f p volume < (C_H : ℝ≥0∞) * eLpNorm f p volume + ε :=
    ENNReal.lt_add_right hfin.ne (ENNReal.coe_pos.mpr hε).ne'
  have hbound : ∀ᶠ n in atTop,
      eLpNorm (conjugatePoissonIntegral (u n : ℝ → ℂ) a) p volume ≤
        (C_H : ℝ≥0∞) * eLpNorm f p volume + ε :=
    (ht_mul.eventually (Iic_mem_nhds hlt)).mono fun n hn ↦ (hsch (u n)).trans hn
  exact Lp.eLpNorm_le_of_ae_tendsto hbound hmeas
    (continuous_conjugatePoissonIntegral_lp hp_top f ha).aestronglyMeasurable
    (Eventually.of_forall hpt)

/-- **Example 7 (`1 < p < ∞`, uniform upper horizontal-slice `Lᵖ(ℝ)` bound)**: there exists
`C : ℝ≥0` such that `‖b ↦ a^{-1/p} 𝒲_p(F_+) f (a, b)‖_{Lᵖ} ≤ C ‖f‖_{Lᵖ}` for all `f ∈ Lᵖ(ℝ)` and
`a > 0`. -/
theorem exists_eLpNorm_covariantTransformRep_cauchyPlus_le (p : ℝ≥0∞) [hp1 : Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ∞) :
    ∃ C : ℝ≥0, ∀ (f : Lp ℂ p (volume : Measure ℝ)) ⦃a : ℝ⦄ (ha : 0 < a),
      eLpNorm
          (fun b : ℝ ↦
            ((a ^ (-(1 / p.toReal) : ℝ) : ℝ) : ℂ) *
              covariantTransformRep (affineLpRep p) (cauchyPlusFunctional p hp_top) f
                (Aff.mkPair a b ha))
          p (volume : Measure ℝ) ≤
        C * eLpNorm f p (volume : Measure ℝ) := by
  obtain ⟨C_H, hC_H⟩ := exists_eLpNorm_conjugatePoissonIntegral_le hp hp_top
  refine ⟨1 + C_H, fun f a ha ↦ ?_⟩
  have heq : (fun b : ℝ ↦
      ((a ^ (-(1 / p.toReal) : ℝ) : ℝ) : ℂ) *
        covariantTransformRep (affineLpRep p) (cauchyPlusFunctional p hp_top) f
          (Aff.mkPair a b ha)) =
      (2 : ℂ)⁻¹ • (poissonIntegral (f : ℝ → ℂ) a + conjugatePoissonIntegral (f : ℝ → ℂ) a) := by
    ext b
    have hp_eq := poissonIntegral_eq_cauchySub hp_top f ha b
    have hc_eq := conjugatePoissonIntegral_eq_cauchyAdd hp_top f ha b
    have hn := covariantTransformRep_cauchyPlus_normalized hp_top f (Aff.mkPair a b ha)
    simp only [Aff.a_mkPair, Aff.b_mkPair, upperCauchyExt_apply] at hn
    rw [hn, Pi.smul_apply, Pi.add_apply, smul_eq_mul, hp_eq, hc_eq]
    ring
  rw [heq, eLpNorm_const_smul]
  have h2 : ‖(2 : ℂ)⁻¹‖ₑ ≤ 1 := by
    rw [← ofReal_norm, norm_inv, Complex.norm_ofNat]
    exact ENNReal.ofReal_le_one.mpr (by norm_num)
  calc ‖(2 : ℂ)⁻¹‖ₑ * eLpNorm (poissonIntegral (f : ℝ → ℂ) a +
          conjugatePoissonIntegral (f : ℝ → ℂ) a) p volume
      ≤ 1 * (eLpNorm (poissonIntegral (f : ℝ → ℂ) a) p volume +
          eLpNorm (conjugatePoissonIntegral (f : ℝ → ℂ) a) p volume) :=
        mul_le_mul' h2 (eLpNorm_add_le hp1.out)
    _ ≤ (1 + C_H : ℝ≥0) * eLpNorm f p volume := by
        rw [one_mul, ENNReal.coe_add, ENNReal.coe_one, add_mul, one_mul]
        exact add_le_add (eLpNorm_poissonIntegral_le hp1.out ha (Lp.aestronglyMeasurable f))
          (hC_H f ha)

/-- **Example 7 (`1 < p < ∞`, uniform lower horizontal-slice `Lᵖ(ℝ)` bound)**: there exists
`C : ℝ≥0` such that `‖b ↦ a^{-1/p} 𝒲_p(F_-) f (a, b)‖_{Lᵖ} ≤ C ‖f‖_{Lᵖ}` for all `f ∈ Lᵖ(ℝ)` and
`a > 0`. -/
theorem exists_eLpNorm_covariantTransformRep_cauchyMinus_le (p : ℝ≥0∞) [hp1 : Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ∞) :
    ∃ C : ℝ≥0, ∀ (f : Lp ℂ p (volume : Measure ℝ)) ⦃a : ℝ⦄ (ha : 0 < a),
      eLpNorm
          (fun b : ℝ ↦
            ((a ^ (-(1 / p.toReal) : ℝ) : ℝ) : ℂ) *
              covariantTransformRep (affineLpRep p) (cauchyMinusFunctional p hp_top) f
                (Aff.mkPair a b ha))
          p (volume : Measure ℝ) ≤
        C * eLpNorm f p (volume : Measure ℝ) := by
  obtain ⟨C_H, hC_H⟩ := exists_eLpNorm_conjugatePoissonIntegral_le hp hp_top
  refine ⟨1 + C_H, fun f a ha ↦ ?_⟩
  have heq : (fun b : ℝ ↦
      ((a ^ (-(1 / p.toReal) : ℝ) : ℝ) : ℂ) *
        covariantTransformRep (affineLpRep p) (cauchyMinusFunctional p hp_top) f
          (Aff.mkPair a b ha)) =
      (2 : ℂ)⁻¹ • (conjugatePoissonIntegral (f : ℝ → ℂ) a - poissonIntegral (f : ℝ → ℂ) a) := by
    ext b
    have hp_eq := poissonIntegral_eq_cauchySub hp_top f ha b
    have hc_eq := conjugatePoissonIntegral_eq_cauchyAdd hp_top f ha b
    have hn := covariantTransformRep_cauchyMinus_normalized hp_top f (Aff.mkPair a b ha)
    simp only [Aff.a_mkPair, Aff.b_mkPair, lowerCauchyExt_apply] at hn
    rw [hn, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hp_eq, hc_eq]
    ring
  rw [heq, eLpNorm_const_smul]
  have h2 : ‖(2 : ℂ)⁻¹‖ₑ ≤ 1 := by
    rw [← ofReal_norm, norm_inv, Complex.norm_ofNat]
    exact ENNReal.ofReal_le_one.mpr (by norm_num)
  calc ‖(2 : ℂ)⁻¹‖ₑ * eLpNorm (conjugatePoissonIntegral (f : ℝ → ℂ) a -
          poissonIntegral (f : ℝ → ℂ) a) p volume
      ≤ 1 * (eLpNorm (conjugatePoissonIntegral (f : ℝ → ℂ) a) p volume +
          eLpNorm (poissonIntegral (f : ℝ → ℂ) a) p volume) :=
        mul_le_mul' h2 (eLpNorm_sub_le hp1.out)
    _ ≤ (1 + C_H : ℝ≥0) * eLpNorm f p volume := by
        rw [one_mul, add_comm, ENNReal.coe_add, ENNReal.coe_one, add_mul, one_mul]
        exact add_le_add (eLpNorm_poissonIntegral_le hp1.out ha (Lp.aestronglyMeasurable f))
          (hC_H f ha)

/-- **Example 7 (`Hᵖ(ℝ²₊)` membership, `1 < p < ∞`)**: for every `f ∈ Lᵖ(ℝ)`, `upperCauchyExt f`
lies in the upper half-plane Hardy space `IsUpperHalfPlaneHardy p`. -/
theorem isUpperHalfPlaneHardy_upperCauchyExt {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p)
    (hp_top : p ≠ ∞) (f : Lp ℂ p (volume : Measure ℝ)) :
    IsUpperHalfPlaneHardy p (upperCauchyExt (f : ℝ → ℂ)) := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_covariantTransformRep_cauchyPlus_le p hp hp_top
  refine ⟨differentiableOn_upperCauchyExt hp_top f, C * eLpNorm f p volume,
    ENNReal.mul_lt_top ENNReal.coe_lt_top (Lp.eLpNorm_lt_top f), fun a ha ↦ ?_⟩
  have heq : (fun b : ℝ ↦ upperCauchyExt (f : ℝ → ℂ) (b + a * I)) =
      fun b : ℝ ↦ ((a ^ (-(1 / p.toReal) : ℝ) : ℝ) : ℂ) *
        covariantTransformRep (affineLpRep p) (cauchyPlusFunctional p hp_top) f
          (Aff.mkPair a b ha) :=
    funext fun b ↦ (covariantTransformRep_cauchyPlus_normalized hp_top f (Aff.mkPair a b ha)).symm
  exact heq ▸ hC f ha

/-- **Example 7 (`Hᵖ(ℝ²₋)` membership, `1 < p < ∞`)**: for every `f ∈ Lᵖ(ℝ)`, `lowerCauchyExt f`
lies in the lower half-plane Hardy space `IsLowerHalfPlaneHardy p`. -/
theorem isLowerHalfPlaneHardy_lowerCauchyExt {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p)
    (hp_top : p ≠ ∞) (f : Lp ℂ p (volume : Measure ℝ)) :
    IsLowerHalfPlaneHardy p (lowerCauchyExt (f : ℝ → ℂ)) := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_covariantTransformRep_cauchyMinus_le p hp hp_top
  refine ⟨differentiableOn_lowerCauchyExt hp_top f, C * eLpNorm f p volume,
    ENNReal.mul_lt_top ENNReal.coe_lt_top (Lp.eLpNorm_lt_top f), fun a ha ↦ ?_⟩
  have heq : (fun b : ℝ ↦ lowerCauchyExt (f : ℝ → ℂ) (b - a * I)) =
      fun b : ℝ ↦ ((a ^ (-(1 / p.toReal) : ℝ) : ℝ) : ℂ) *
        covariantTransformRep (affineLpRep p) (cauchyMinusFunctional p hp_top) f
          (Aff.mkPair a b ha) :=
    funext fun b ↦ (covariantTransformRep_cauchyMinus_normalized hp_top f (Aff.mkPair a b ha)).symm
  exact heq ▸ hC f ha

/-- Normalized `Lᵖ` Cauchy jump slice `b ↦ F_+(b + i a) - F_-(b - i a)` (`1 ≤ p < ∞`). -/
noncomputable def cauchyJumpSliceLpFn {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (f : Lp ℂ p (volume : Measure ℝ)) {a : ℝ} (ha : 0 < a) (b : ℝ) : ℂ :=
  ((a ^ (-(1 / p.toReal) : ℝ) : ℝ) : ℂ) *
    (covariantTransformRep (affineLpRep p) (cauchyPlusFunctional p hp_top) f (Aff.mkPair a b ha) -
      covariantTransformRep (affineLpRep p) (cauchyMinusFunctional p hp_top) f (Aff.mkPair a b ha))

theorem cauchyJumpSliceLpFn_def {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (f : Lp ℂ p (volume : Measure ℝ)) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    cauchyJumpSliceLpFn hp_top f ha b =
      ((a ^ (-(1 / p.toReal) : ℝ) : ℝ) : ℂ) *
        (covariantTransformRep (affineLpRep p) (cauchyPlusFunctional p hp_top) f
            (Aff.mkPair a b ha) -
          covariantTransformRep (affineLpRep p) (cauchyMinusFunctional p hp_top) f
            (Aff.mkPair a b ha)) := by rfl

theorem cauchyJumpSliceLpFn_eq_poissonIntegral {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (f : Lp ℂ p (volume : Measure ℝ)) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    cauchyJumpSliceLpFn hp_top f ha b = poissonIntegral (f : ℝ → ℂ) a b := by
  have hp := covariantTransformRep_cauchyPlus_normalized hp_top f (Aff.mkPair a b ha)
  have hm := covariantTransformRep_cauchyMinus_normalized hp_top f (Aff.mkPair a b ha)
  simp only [Aff.a_mkPair, Aff.b_mkPair, upperCauchyExt_apply, lowerCauchyExt_apply] at hp hm
  rw [cauchyJumpSliceLpFn_def, mul_sub, hp, hm, poissonIntegral_eq_cauchySub hp_top f ha b]

theorem memLp_cauchyJumpSliceLpFn {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (f : Lp ℂ p (volume : Measure ℝ)) {a : ℝ} (ha : 0 < a) :
    MemLp (cauchyJumpSliceLpFn hp_top f ha) p (volume : Measure ℝ) :=
  (funext (cauchyJumpSliceLpFn_eq_poissonIntegral hp_top f ha)) ▸ memLp_poissonIntegral ha f

/-- Strong `Lᵖ(ℝ)` approximate-identity convergence of `poissonIntegral f a` to `f` as `a → 0⁺`
for all `1 ≤ p < ∞`. -/
theorem tendsto_poissonIntegral_toLp_nhdsGT {p : ℝ≥0∞} [hp1 : Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (f : Lp ℂ p (volume : Measure ℝ)) :
    Tendsto
      (fun a : ℝ ↦
        if ha : 0 < a then (memLp_poissonIntegral ha f).toLp (poissonIntegral (f : ℝ → ℂ) a)
        else 0)
      (𝓝[>] 0) (𝓝 f) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  let f₀ : ℝ → ℂ := (Lp.aestronglyMeasurable f).mk f
  have hf₀_meas : Measurable f₀ := (Lp.aestronglyMeasurable f).stronglyMeasurable_mk.measurable
  have hf₀_ae : (f : ℝ → ℂ) =ᵐ[volume] f₀ := (Lp.aestronglyMeasurable f).ae_eq_mk
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1.out).ne'
  have hr1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp1.out
  have hr0 : 0 < p.toReal := zero_lt_one.trans_le hr1
  let G : ℝ → ℝ → ℝ := fun a u ↦
    (Real.pi⁻¹ * (1 + u ^ 2)⁻¹) * ‖affineLpRep p (Aff.mkPair 1 (-(a * u)) one_pos) f - f‖
  have hnorm_le : ∀ (a : ℝ) (ha : 0 < a),
      ‖(memLp_poissonIntegral ha f).toLp (poissonIntegral (f : ℝ → ℂ) a) - f‖ ≤
        ∫ u : ℝ, G a u := fun a ha ↦ by
    have hcov : ∀ b : ℝ, poissonIntegral (f : ℝ → ℂ) a b - f₀ b =
        ∫ u : ℝ, ((Real.pi⁻¹ * (1 + u ^ 2)⁻¹ : ℝ) : ℂ) * (f₀ (b + a * u) - f₀ b) := fun b ↦ by
      have hintP : Integrable (fun y : ℝ ↦ (poissonKernel a b y : ℂ) * f₀ y) volume := by
        have h1 := cauchyKernel_integrable_mul_lp hp_top f (z := (b : ℂ) + a * I)
          (by simpa using ha.ne')
        have h2 := cauchyKernel_integrable_mul_lp hp_top f (z := (b : ℂ) - a * I)
          (by simpa using ha.ne')
        refine ((h1.sub h2).const_mul (2 * Real.pi * I)⁻¹).congr ?_
        filter_upwards [hf₀_ae] with y hy
        change (2 * (Real.pi : ℂ) * I)⁻¹ *
            (((y : ℂ) - (b + a * I))⁻¹ * (f : ℝ → ℂ) y -
              ((y : ℂ) - (b - a * I))⁻¹ * (f : ℝ → ℂ) y) =
          (poissonKernel a b y : ℂ) * f₀ y
        rw [hy]
        have hd1 : (y : ℂ) - (b + a * I) ≠ 0 :=
          cauchyKernel_ne_zero (z := (b : ℂ) + a * I) (by simpa using ha.ne') y
        have hd2 : (y : ℂ) - (b - a * I) ≠ 0 :=
          cauchyKernel_ne_zero (z := (b : ℂ) - a * I) (by simpa using ha.ne') y
        rw [← sub_mul, inv_sub_inv hd1 hd2, poissonKernel_def]
        have hden : ((y : ℂ) - (b + a * I)) * ((y : ℂ) - (b - a * I)) =
            ((y : ℂ) - b) ^ 2 + (a : ℂ) ^ 2 := by
          calc _ = ((y : ℂ) - b) ^ 2 - (a * I) ^ 2 := by ring
            _ = _ := by rw [mul_pow, Complex.I_sq]; ring
        have hden_ne : ((y : ℂ) - b) ^ 2 + (a : ℂ) ^ 2 ≠ 0 := hden ▸ mul_ne_zero hd1 hd2
        rw [hden, show ((y : ℂ) - (b - a * I)) - ((y : ℂ) - (b + a * I)) = 2 * (a : ℂ) * I by ring]
        push_cast; field_simp [hden_ne, ofReal_ne_zero.mpr Real.pi_ne_zero, I_ne_zero]
      have hintC : Integrable (fun y : ℝ ↦ (poissonKernel a b y : ℂ) * f₀ b) volume :=
        ((integrable_poissonKernel ha b).ofReal).mul_const _
      have hK1 : ∫ y : ℝ, (poissonKernel a b y : ℂ) * f₀ b = f₀ b := by
        rw [integral_mul_const, integral_complex_ofReal, integral_poissonKernel ha b, ofReal_one,
          one_mul]
      have hP_eq : poissonIntegral (f : ℝ → ℂ) a b = ∫ y : ℝ, (poissonKernel a b y : ℂ) * f₀ y := by
        rw [poissonIntegral_def]
        exact integral_congr_ae (hf₀_ae.mono fun y hy ↦ by dsimp only; rw [hy])
      let g₁ : ℝ → ℂ := fun t ↦
        ((Real.pi⁻¹ * a⁻¹ * (1 + (t / a) ^ 2)⁻¹ : ℝ) : ℂ) * (f₀ (t + b) - f₀ b)
      have hadd : ∫ y : ℝ, ((poissonKernel a b y : ℂ) * f₀ y - (poissonKernel a b y : ℂ) * f₀ b) =
          ∫ t : ℝ, g₁ t := by
        refine (integral_congr_ae (Eventually.of_forall fun y ↦ ?_)).trans
          (integral_sub_right_eq_self g₁ b)
        dsimp only [g₁]
        rw [← mul_sub, sub_add_cancel]
        congr 1; apply congrArg Complex.ofReal
        rw [poissonKernel_def]; field_simp [ha.ne']; ring
      have hcomp := Measure.integral_comp_mul_left g₁ a
      rw [abs_of_pos (inv_pos.mpr ha), real_smul] at hcomp
      have hm := congrArg ((a : ℂ) * ·) hcomp
      rw [← mul_assoc, ← ofReal_mul, mul_inv_cancel₀ ha.ne', ofReal_one, one_mul] at hm
      conv_lhs => rw [hP_eq, ← hK1, ← integral_sub hintP hintC, hadd, ← hm, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
      dsimp only [g₁]
      rw [mul_div_cancel_left₀ u ha.ne', add_comm (a * u) b, ← mul_assoc, ← ofReal_mul]
      congr 2; field_simp [ha.ne']
    let K : ℝ → ℝ → ℝ≥0∞ := fun b u ↦
      ENNReal.ofReal (Real.pi⁻¹ * (1 + u ^ 2)⁻¹) * ‖f₀ (b + a * u) - f₀ b‖ₑ
    have hK_meas : AEMeasurable (Function.uncurry K) (volume.prod volume) := by
      refine Measurable.aemeasurable ?_
      have hm1 : Measurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal (Real.pi⁻¹ * (1 + p.2 ^ 2)⁻¹)) := by
        fun_prop
      exact hm1.mul (((hf₀_meas.comp (measurable_fst.add
        (measurable_const.mul measurable_snd))).sub (hf₀_meas.comp measurable_fst)).eNorm)
    have hpt_le : ∀ b : ℝ, ‖poissonIntegral (f : ℝ → ℂ) a b - f₀ b‖ₑ ≤ ∫⁻ u : ℝ, K b u :=
      fun b ↦ by
        rw [hcov b]
        refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun u ↦ ?_)
        dsimp only [K]
        rw [eNorm_mul, ← ofReal_norm, Complex.norm_real,
          Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr Real.pi_pos.le)
            (inv_nonneg.mpr (by positivity)))]
    have hmink : eLpNorm (fun b : ℝ ↦ poissonIntegral (f : ℝ → ℂ) a b - f₀ b) p volume ≤
        ∫⁻ u : ℝ, ENNReal.ofReal (G a u) := by
      change eLpNorm (poissonIntegral (f : ℝ → ℂ) a - f₀) p volume ≤ _
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top
        ((aestronglyMeasurable_poissonIntegral (Lp.aestronglyMeasurable f)).sub
          hf₀_meas.aestronglyMeasurable)]
      calc (∫⁻ b : ℝ, ‖poissonIntegral (f : ℝ → ℂ) a b - f₀ b‖ₑ ^ p.toReal) ^ (1 / p.toReal)
          ≤ (∫⁻ b : ℝ, (∫⁻ u : ℝ, K b u) ^ p.toReal) ^ (1 / p.toReal) := by
            gcongr with b; exact hpt_le b
        _ ≤ ∫⁻ u : ℝ, (∫⁻ b : ℝ, K b u ^ p.toReal) ^ (1 / p.toReal) :=
            TauCeti.lintegral_Lp_lintegral_le hK_meas hr1
        _ = ∫⁻ u : ℝ, ENNReal.ofReal (G a u) := by
            refine lintegral_congr fun u ↦ ?_
            let c : ℝ := Real.pi⁻¹ * (1 + u ^ 2)⁻¹
            have hc_nn : 0 ≤ c := mul_nonneg (inv_nonneg.mpr Real.pi_pos.le)
              (inv_nonneg.mpr (by positivity))
            have hdiff_meas : Measurable (fun b : ℝ ↦ f₀ (b + a * u) - f₀ b) :=
              (hf₀_meas.comp (measurable_id.add_const (a * u))).sub hf₀_meas
            have hpull : ∫⁻ b : ℝ, K b u ^ p.toReal =
                ENNReal.ofReal c ^ p.toReal *
                  ∫⁻ b : ℝ, ‖f₀ (b + a * u) - f₀ b‖ₑ ^ p.toReal := by
              have heq : (fun b : ℝ ↦ K b u ^ p.toReal) =
                  fun b : ℝ ↦ ENNReal.ofReal c ^ p.toReal *
                    ‖f₀ (b + a * u) - f₀ b‖ₑ ^ p.toReal := by
                ext b; exact ENNReal.mul_rpow_of_nonneg _ _ hr0.le
              have hrpow_meas : Measurable (fun b : ℝ ↦ ‖f₀ (b + a * u) - f₀ b‖ₑ ^ p.toReal) :=
                Measurable.pow_const hdiff_meas.eNorm p.toReal
              rw [heq, lintegral_const_mul _ hrpow_meas]
            rw [hpull, ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hr0.le),
              ← ENNReal.rpow_mul, mul_one_div_cancel hr0.ne', ENNReal.rpow_one]
            have htr_ae : (fun b : ℝ ↦ f₀ (b + a * u) - f₀ b) =ᵐ[volume]
                ⇑(affineLpRep p (Aff.mkPair 1 (-(a * u)) one_pos) f - f) := by
              have hqmp : QuasiMeasurePreserving (fun b : ℝ ↦ b + a * u) volume volume :=
                (measurePreserving_add_right (volume : Measure ℝ) (a * u)).quasiMeasurePreserving
              filter_upwards [Lp.coeFn_sub (affineLpRep p (Aff.mkPair 1 (-(a * u)) one_pos) f) f,
                affineLpRep_coeFn p (Aff.mkPair 1 (-(a * u)) one_pos) f,
                hqmp.ae_eq_comp hf₀_ae, hf₀_ae] with b hsub h1 h2 h3
              dsimp only [Function.comp_def] at h2
              rw [hsub, Pi.sub_apply, h1, affineActionFn_apply, Aff.a_inv, Aff.b_inv,
                Aff.a_mkPair, Aff.b_mkPair, inv_one, Real.one_rpow, ofReal_one, one_mul, one_mul,
                neg_neg, mul_one, h2, h3]
            have heLp : (∫⁻ b : ℝ, ‖f₀ (b + a * u) - f₀ b‖ₑ ^ p.toReal) ^ (1 / p.toReal) =
                ENNReal.ofReal ‖affineLpRep p (Aff.mkPair 1 (-(a * u)) one_pos) f - f‖ := by
              rw [← eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top
                hdiff_meas.aestronglyMeasurable,
                eLpNorm_congr_ae htr_ae, Lp.norm_def,
                ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
            rw [heLp, ← ENNReal.ofReal_mul hc_nn]
    have hG_int : Integrable (G a) volume := by
      have hcont_g : Continuous (fun u : ℝ ↦ Aff.mkPair 1 (-(a * u)) one_pos) := by
        rw [Aff.isEmbedding_val.continuous_iff]
        exact Continuous.prodMk continuous_const (continuous_const.mul continuous_id).neg
      have hcont : Continuous (G a) :=
        (continuous_const.mul ((continuous_const.add (continuous_pow 2)).inv₀
          (f := fun u : ℝ ↦ 1 + u ^ 2) fun u ↦ by positivity)).mul
          (((continuous_affineLpRep_apply hp_top f).comp hcont_g).sub continuous_const).norm
      refine ((integrable_inv_one_add_sq.const_mul Real.pi⁻¹).mul_const (2 * ‖f‖)).mono'
        hcont.aestronglyMeasurable (Eventually.of_forall fun u ↦ ?_)
      dsimp only [G]
      have hnn : 0 ≤ Real.pi⁻¹ * (1 + u ^ 2)⁻¹ :=
        mul_nonneg (inv_nonneg.mpr Real.pi_pos.le) (inv_nonneg.mpr (by positivity))
      rw [Real.norm_of_nonneg (mul_nonneg hnn (norm_nonneg _))]
      refine mul_le_mul_of_nonneg_left ?_ hnn
      calc ‖affineLpRep p (Aff.mkPair 1 (-(a * u)) one_pos) f - f‖
          ≤ ‖affineLpRep p (Aff.mkPair 1 (-(a * u)) one_pos) f‖ + ‖f‖ := norm_sub_le _ _
        _ = 2 * ‖f‖ := by rw [affineLpRep_norm]; ring
    have heq_ae :
        ⇑((memLp_poissonIntegral ha f).toLp (poissonIntegral (f : ℝ → ℂ) a) - f) =ᵐ[volume]
          fun b : ℝ ↦ poissonIntegral (f : ℝ → ℂ) a b - f₀ b := by
      filter_upwards [Lp.coeFn_sub ((memLp_poissonIntegral ha f).toLp _) f,
        (memLp_poissonIntegral ha f).coeFn_toLp, hf₀_ae] with b h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3]
    rw [← ofReal_integral_eq_lintegral_ofReal hG_int
      (Eventually.of_forall fun u ↦ mul_nonneg (mul_nonneg (inv_nonneg.mpr Real.pi_pos.le)
        (inv_nonneg.mpr (by positivity))) (norm_nonneg _))] at hmink
    rw [Lp.norm_def, eLpNorm_congr_ae heq_ae]
    exact ENNReal.toReal_le_of_le_ofReal
      (integral_nonneg fun u ↦ mul_nonneg (mul_nonneg (inv_nonneg.mpr Real.pi_pos.le)
        (inv_nonneg.mpr (by positivity))) (norm_nonneg _)) hmink
  let bound : ℝ → ℝ := fun u ↦ (Real.pi⁻¹ * (1 + u ^ 2)⁻¹) * (2 * ‖f‖)
  have hG_meas : ∀ᶠ a in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (G a) volume := by
    refine Eventually.of_forall fun a ↦ Continuous.aestronglyMeasurable ?_
    have hcont_g : Continuous (fun u : ℝ ↦ Aff.mkPair 1 (-(a * u)) one_pos) := by
      rw [Aff.isEmbedding_val.continuous_iff]
      exact Continuous.prodMk continuous_const (continuous_const.mul continuous_id).neg
    exact (continuous_const.mul ((continuous_const.add (continuous_pow 2)).inv₀
      (f := fun u : ℝ ↦ 1 + u ^ 2) fun u ↦ by positivity)).mul
      (((continuous_affineLpRep_apply hp_top f).comp hcont_g).sub continuous_const).norm
  have hG_bound : ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ᵐ u ∂volume, ‖G a u‖ ≤ bound u := by
    refine Eventually.of_forall fun a ↦ Eventually.of_forall fun u ↦ ?_
    dsimp only [G, bound]
    have hnn : 0 ≤ Real.pi⁻¹ * (1 + u ^ 2)⁻¹ :=
      mul_nonneg (inv_nonneg.mpr Real.pi_pos.le) (inv_nonneg.mpr (by positivity))
    rw [Real.norm_of_nonneg (mul_nonneg hnn (norm_nonneg _))]
    refine mul_le_mul_of_nonneg_left ?_ hnn
    calc ‖affineLpRep p (Aff.mkPair 1 (-(a * u)) one_pos) f - f‖
        ≤ ‖affineLpRep p (Aff.mkPair 1 (-(a * u)) one_pos) f‖ + ‖f‖ := norm_sub_le _ _
      _ = 2 * ‖f‖ := by rw [affineLpRep_norm]; ring
  have hbound_int : Integrable bound volume :=
    (integrable_inv_one_add_sq.const_mul Real.pi⁻¹).mul_const (2 * ‖f‖)
  have hG_lim : ∀ᵐ u ∂volume, Tendsto (fun a : ℝ ↦ G a u) (𝓝[>] 0) (𝓝 0) := by
    refine Eventually.of_forall fun u ↦ ?_
    have hcont_g : Continuous (fun a : ℝ ↦ Aff.mkPair 1 (-(a * u)) one_pos) := by
      rw [Aff.isEmbedding_val.continuous_iff]
      exact Continuous.prodMk continuous_const (continuous_id.mul continuous_const).neg
    have h1 : Aff.mkPair 1 (-(0 * u)) one_pos = 1 := Aff.ext_ab rfl (by simp)
    have ht : Tendsto (fun a : ℝ ↦ affineLpRep p (Aff.mkPair 1 (-(a * u)) one_pos) f - f)
        (𝓝[>] 0) (𝓝 0) := by
      have h0 : affineLpRep p (Aff.mkPair 1 (-(0 * u)) one_pos) f - f = 0 := by
        rw [h1, map_one, one_apply_eq_self, sub_self]
      have hc : Continuous (fun a : ℝ ↦
          affineLpRep p (Aff.mkPair 1 (-(a * u)) one_pos) f - f) :=
        ((continuous_affineLpRep_apply hp_top f).comp hcont_g).sub continuous_const
      exact h0 ▸ hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa [G] using tendsto_const_nhds.mul ht.norm
  have htend_int : Tendsto (fun a : ℝ ↦ ∫ u : ℝ, G a u) (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_integral_filter_of_dominated_convergence bound hG_meas hG_bound hbound_int
      hG_lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_int
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
  simpa [ha] using hnorm_le a ha

/-- **Example 7 (Eq. (7), `covariant-transfrom.tex:281-285`, strong `Lᵖ(ℝ)` boundary jump
convergence, `1 ≤ p < ∞`)**: as `a → 0⁺`, `a^{-1/p} (𝒲_p(F_+) f (a, ·) - 𝒲_p(F_-) f (a, ·))`
converges to `f` in `Lᵖ(ℝ)`. -/
theorem tendsto_cauchyJumpSliceLpFn_nhdsGT {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (f : Lp ℂ p (volume : Measure ℝ)) :
    Tendsto
      (fun a : ℝ ↦
        if ha : 0 < a then (memLp_cauchyJumpSliceLpFn hp_top f ha).toLp
          (cauchyJumpSliceLpFn hp_top f ha) else 0)
      (𝓝[>] 0) (𝓝 f) := by
  refine (tendsto_poissonIntegral_toLp_nhdsGT hp_top f).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
  simp only [ha, ↓reduceDIte]
  apply Lp.ext
  exact (memLp_poissonIntegral ha f).coeFn_toLp.trans <|
    (EventuallyEq.of_eq (funext fun b ↦
      (cauchyJumpSliceLpFn_eq_poissonIntegral hp_top f ha b).symm)).trans
      (memLp_cauchyJumpSliceLpFn hp_top f ha).coeFn_toLp.symm

end HardyLpAndJump

end Papers.arxiv_1011_3947
