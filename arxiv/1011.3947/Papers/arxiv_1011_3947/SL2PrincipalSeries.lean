module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vladimir V. Kisil, "Covariant Transform", arXiv:1011.3947v2, https://arxiv.org/abs/1011.3947v2
(published in J. Phys.: Conf. Ser. 284 (2011), 012038, DOI: 10.1088/1742-6596/284/1/012038).
Original paper copyright (c) 2010 Vladimir V. Kisil, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties
(see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Mathlib.Basic.Real.Sign
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_1011_3947.AffineHardy
public import Papers.arxiv_1011_3947.Core
public import Papers.arxiv_1011_3947.SL2Geometry

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# `SL(2, ℝ)` Principal Series and Weight-1 Representation on `L²(ℝ)`

This module formalizes the unitary Möbius principal-series representations of `SL(2, ℝ)` on
`L²(ℝ)` from Example 8 (Eq. (8), `covariant-transfrom.tex:291-326`), their non-square-integrability
over `SL(2, ℝ)` with respect to the Iwasawa Haar measure `a⁻² da db dθ` (Introduction & Example 8),
and the weight-1 representation with `SO(2)`-covariant Cauchy functionals `F_±` and exact reduction
to the `Aff` Cauchy covariant transform from Example 21 (`covariant-transfrom.tex:555-579`) of
Vladimir V. Kisil's paper *"Covariant Transform"* (`arXiv:1011.3947v2`).

## Main declarations

* `sl2RealDenom`, `sl2RealMoebius`, `sl2PrincipalSeriesFactor`, `sl2PrincipalSeriesAction`,
  `sl2PrincipalSeriesRep`, `sl2PrincipalSeriesRep_inner`: unitary Möbius principal-series
  representations of `SL(2, ℝ)` on `L²(ℝ)`.
* `sl2WeightOneAction`, `sl2WeightOneRep`, `sl2WeightOneRep_inner`: weight-1 representation on
  `L²(ℝ)` (`odd = true, ν = 0`).
* `sl2CauchyPlusFunctional`, `sl2CauchyMinusFunctional`,
  `sl2CauchyPlusFunctional_eq_cauchyPlusFunctional`,
  `sl2CauchyMinusFunctional_eq_cauchyMinusFunctional`, `sl2CauchyPlusFunctional_so2`,
  `sl2CauchyMinusFunctional_so2`, `so2CharPlus`, `so2CharMinus`,
  `isInducedFiducialChar_sl2CauchyPlus`, `isInducedFiducialChar_sl2CauchyMinus`:
  unification with Example 7's `cauchyPlusFunctional 2` / `cauchyMinusFunctional 2` and
  `SO(2)`-covariance of the Cauchy functionals `F_±`.
* `covariantTransformRep_sl2CauchyPlus_factors`,
  `covariantTransformRep_sl2CauchyMinus_factors`, `sl2WeightOneRep_upperTriangular_inv_ae`,
  `sl2WeightOneRep_affToSL2`, `covariantTransformRep_sl2CauchyPlus_affToSL2`,
  `covariantTransformRep_sl2CauchyMinus_affToSL2`,
  `covariantTransformRep_sl2CauchyPlus_eq_affine`,
  `covariantTransformRep_sl2CauchyMinus_eq_affine`:
  factorization of the weight-1 covariant transforms through `SL(2, ℝ) ⧸ SO2Subgroup ≃ Aff` and
  exact identity with Example 7's `Aff` Cauchy covariant transform.
* `sl2PrincipalIndicatorVec`, `lintegral_sl2PrincipalSeriesRep_inner_sq_eq_top`,
  `affHaar_lintegral_sl2PrincipalSeriesRep_inner_sq_eq_top`, `sl2HardyCauchyVec`,
  `sl2WeightOneRep_so2Mat_hardyCauchyVec`,
  `lintegral_sl2WeightOneRep_hardyCauchyVec_inner_sq_eq_top`,
  `affHaar_lintegral_sl2WeightOneRep_hardyCauchyVec_inner_sq_eq_top`:
  divergence of the `SL(2, ℝ)` Iwasawa Haar matrix-coefficient `L²` integral for every
  principal-series representation `sl2PrincipalSeriesRep odd ν` and for the mock discrete series
  weight-1 representation `sl2WeightOneRep` on the Hardy-space Cauchy vector `(x + i)⁻¹`.
-/

public section

noncomputable section

open MeasureTheory Filter Set Complex
open scoped MatrixGroups InnerProductSpace ENNReal

namespace Papers.arxiv_1011_3947

/-- Real Möbius denominator `sl2RealDenom g x = g 1 0 * x + g 1 1`. -/
def sl2RealDenom (g : SL(2, ℝ)) (x : ℝ) : ℝ := g 1 0 * x + g 1 1

/-- Real Möbius map `sl2RealMoebius g x = (g 0 0 * x + g 0 1) / (g 1 0 * x + g 1 1)`. -/
def sl2RealMoebius (g : SL(2, ℝ)) (x : ℝ) : ℝ := (g 0 0 * x + g 0 1) / (g 1 0 * x + g 1 1)

@[simp, grind =]
theorem sl2RealDenom_apply (g : SL(2, ℝ)) (x : ℝ) :
    sl2RealDenom g x = g 1 0 * x + g 1 1 := by rfl

@[fun_prop]
theorem continuous_sl2RealDenom (g : SL(2, ℝ)) : Continuous (sl2RealDenom g) := by
  have h : sl2RealDenom g = fun x : ℝ ↦ g 1 0 * x + g 1 1 := funext (sl2RealDenom_apply g)
  rw [h]
  fun_prop

@[simp, grind =]
theorem sl2RealMoebius_apply (g : SL(2, ℝ)) (x : ℝ) :
    sl2RealMoebius g x = (g 0 0 * x + g 0 1) / (g 1 0 * x + g 1 1) := by rfl

theorem sl2RealDenom_one (x : ℝ) : sl2RealDenom 1 x = 1 := by simp

theorem sl2RealMoebius_one (x : ℝ) : sl2RealMoebius 1 x = x := by simp

/-- Cocycle identity for the real `SL(2, ℝ)` Möbius denominator. -/
theorem sl2RealDenom_mul (g h : SL(2, ℝ)) {x : ℝ} (hx : sl2RealDenom h x ≠ 0) :
    sl2RealDenom (g * h) x = sl2RealDenom g (sl2RealMoebius h x) * sl2RealDenom h x := by
  simp only [sl2RealDenom_apply, sl2RealMoebius_apply, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.mul_apply, Fin.sum_univ_two]
  have hx' : (h : Matrix (Fin 2) (Fin 2) ℝ) 1 0 * x + h 1 1 ≠ 0 := hx
  field_simp [hx']
  ring

/-- Action law for the real `SL(2, ℝ)` Möbius transformation on `ℝ`. -/
theorem sl2RealMoebius_mul (g h : SL(2, ℝ)) {x : ℝ} (hx : sl2RealDenom h x ≠ 0) :
    sl2RealMoebius (g * h) x = sl2RealMoebius g (sl2RealMoebius h x) := by
  simp only [sl2RealMoebius_apply, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply,
    Fin.sum_univ_two]
  have hx' : (h : Matrix (Fin 2) (Fin 2) ℝ) 1 0 * x + h 1 1 ≠ 0 := hx
  field_simp [hx']
  ring

theorem volume_sl2RealDenom_eq_zero (g : SL(2, ℝ)) :
    volume {x : ℝ | sl2RealDenom g x = 0} = 0 := by
  by_cases hc : g 1 0 = 0
  · have hd : g 1 1 ≠ 0 := by
      have hdet := g.det_coe
      rw [Matrix.det_fin_two, hc, mul_zero, sub_zero] at hdet
      exact right_ne_zero_of_mul_eq_one hdet
    have hempty : {x : ℝ | sl2RealDenom g x = 0} = ∅ := by ext x; simp [hc, hd]
    rw [hempty, measure_empty]
  · have hsing : {x : ℝ | sl2RealDenom g x = 0} = {-g 1 1 / g 1 0} := by
      ext x
      simp only [Set.mem_ofPred_eq, sl2RealDenom_apply, Set.mem_singleton_iff]
      exact ⟨fun hx ↦ by field_simp [hc]; linarith, fun hx ↦ by rw [hx]; field_simp [hc]; ring⟩
    rw [hsing, measure_singleton]

private lemma sl2RealMoebius_bijOn (g : SL(2, ℝ)) :
    Set.BijOn (sl2RealMoebius g) {x : ℝ | sl2RealDenom g x ≠ 0}
      {y : ℝ | sl2RealDenom g⁻¹ y ≠ 0} := by
  have hinv_den : ∀ (h : SL(2, ℝ)) (x : ℝ), sl2RealDenom h x ≠ 0 →
      sl2RealDenom h⁻¹ (sl2RealMoebius h x) = (sl2RealDenom h x)⁻¹ := fun h x hx ↦ by
    have hmul := sl2RealDenom_mul h⁻¹ h hx
    rw [inv_mul_cancel, sl2RealDenom_one] at hmul
    field_simp [hx]; linarith [hmul]
  refine ⟨fun x hx ↦ ?_, fun x₁ hx₁ x₂ hx₂ heq ↦ ?_, fun y hy ↦ ⟨sl2RealMoebius g⁻¹ y, ?_, ?_⟩⟩
  · rw [Set.mem_ofPred_eq, hinv_den g x hx]
    exact inv_ne_zero hx
  · have h1 : sl2RealMoebius g⁻¹ (sl2RealMoebius g x₁) = x₁ := by
      rw [← sl2RealMoebius_mul g⁻¹ g hx₁, inv_mul_cancel, sl2RealMoebius_one]
    have h2 : sl2RealMoebius g⁻¹ (sl2RealMoebius g x₂) = x₂ := by
      rw [← sl2RealMoebius_mul g⁻¹ g hx₂, inv_mul_cancel, sl2RealMoebius_one]
    rw [← h1, ← h2, heq]
  · rw [Set.mem_ofPred_eq]
    have h := hinv_den g⁻¹ y hy
    rw [inv_inv] at h
    rw [h]
    exact inv_ne_zero hy
  · rw [← sl2RealMoebius_mul g g⁻¹ hy, mul_inv_cancel, sl2RealMoebius_one]

private lemma hasDerivAt_sl2RealMoebius (g : SL(2, ℝ)) {x : ℝ} (hx : sl2RealDenom g x ≠ 0) :
    HasDerivAt (sl2RealMoebius g) ((sl2RealDenom g x ^ 2)⁻¹) x := by
  have hnum : HasDerivAt (fun t : ℝ ↦ g 0 0 * t + g 0 1) (g 0 0) x := by
    simpa using ((hasDerivAt_id x).const_mul (g 0 0)).add_const (g 0 1)
  have hden : HasDerivAt (fun t : ℝ ↦ g 1 0 * t + g 1 1) (g 1 0) x := by
    simpa using ((hasDerivAt_id x).const_mul (g 1 0)).add_const (g 1 1)
  convert hnum.div hden hx using 1
  · funext t; rfl
  · have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
      have h := g.det_coe; rwa [Matrix.det_fin_two] at h
    have hnum_eq : g 0 0 * (g 1 0 * x + g 1 1) - (g 0 0 * x + g 0 1) * g 1 0 = 1 := by
      linear_combination hdet
    rw [hnum_eq, sl2RealDenom_apply, one_div]

private lemma measurableSet_sl2RealDenom_ne_zero (g : SL(2, ℝ)) :
    MeasurableSet {x : ℝ | sl2RealDenom g x ≠ 0} :=
  (isOpen_ne.preimage (by fun_prop)).measurableSet

private lemma compl_sl2RealDenom_ne_zero_null (g : SL(2, ℝ)) :
    volume ({x : ℝ | sl2RealDenom g x ≠ 0})ᶜ = 0 := by
  have h_eq : ({x : ℝ | sl2RealDenom g x ≠ 0})ᶜ = {x : ℝ | sl2RealDenom g x = 0} := by
    ext x; simp
  rw [h_eq]
  exact volume_sl2RealDenom_eq_zero g

private lemma sl2RealDenom_ne_zero_ae_univ (g : SL(2, ℝ)) :
    ({x : ℝ | sl2RealDenom g x ≠ 0} : Set ℝ) =ᵐ[volume] Set.univ := by
  rw [ae_eq_set]
  exact ⟨by simp, by rw [← Set.compl_eq_univ_sdiff]; exact compl_sl2RealDenom_ne_zero_null g⟩

private lemma lintegral_sl2RealMoebius_deriv (g : SL(2, ℝ)) (h : ℝ → ℝ≥0∞) :
    ∫⁻ x : ℝ, ENNReal.ofReal ((sl2RealDenom g x ^ 2)⁻¹) * h (sl2RealMoebius g x) =
      ∫⁻ y : ℝ, h y := by
  let S : Set ℝ := {x : ℝ | sl2RealDenom g x ≠ 0}
  have hS : MeasurableSet S := measurableSet_sl2RealDenom_ne_zero g
  have hbij := sl2RealMoebius_bijOn g
  have hchg := lintegral_image_eq_lintegral_abs_deriv_mul hS
    (fun x hx ↦ (hasDerivAt_sl2RealMoebius g hx).hasDerivWithinAt) hbij.injOn h
  rw [hbij.image_eq] at hchg
  have hLHS : (∫⁻ x : ℝ, ENNReal.ofReal ((sl2RealDenom g x ^ 2)⁻¹) * h (sl2RealMoebius g x)) =
      ∫⁻ x in S, ENNReal.ofReal |(sl2RealDenom g x ^ 2)⁻¹| * h (sl2RealMoebius g x) := by
    rw [← setLIntegral_univ, setLIntegral_congr (sl2RealDenom_ne_zero_ae_univ g).symm]
    exact setLIntegral_congr_fun hS fun x _ ↦ by rw [abs_of_nonneg (inv_nonneg.mpr (sq_nonneg _))]
  have hRHS : (∫⁻ y in {y : ℝ | sl2RealDenom g⁻¹ y ≠ 0}, h y) = ∫⁻ y : ℝ, h y := by
    rw [setLIntegral_congr (sl2RealDenom_ne_zero_ae_univ g⁻¹), setLIntegral_univ]
  rw [hLHS, ← hchg, hRHS]

/-- Change of variables for the real `SL(2, ℝ)` Möbius transformation on `ℝ`. -/
theorem integral_sl2RealMoebius_deriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : SL(2, ℝ)) (h : ℝ → F) :
    ∫ x : ℝ, ((sl2RealDenom g x ^ 2)⁻¹ : ℝ) • h (sl2RealMoebius g x) = ∫ y : ℝ, h y := by
  let S : Set ℝ := {x : ℝ | sl2RealDenom g x ≠ 0}
  have hS : MeasurableSet S := measurableSet_sl2RealDenom_ne_zero g
  have hbij := sl2RealMoebius_bijOn g
  have hchg := integral_image_eq_integral_abs_deriv_smul hS
    (fun x hx ↦ (hasDerivAt_sl2RealMoebius g hx).hasDerivWithinAt) hbij.injOn h
  rw [hbij.image_eq] at hchg
  have hLHS : (∫ x : ℝ, ((sl2RealDenom g x ^ 2)⁻¹ : ℝ) • h (sl2RealMoebius g x)) =
      ∫ x in S, |(sl2RealDenom g x ^ 2)⁻¹| • h (sl2RealMoebius g x) := by
    rw [← setIntegral_univ, ← setIntegral_congr_set (sl2RealDenom_ne_zero_ae_univ g)]
    exact setIntegral_congr_fun hS fun x _ ↦ by rw [abs_of_nonneg (inv_nonneg.mpr (sq_nonneg _))]
  have hRHS : (∫ y in {y : ℝ | sl2RealDenom g⁻¹ y ≠ 0}, h y) = ∫ y : ℝ, h y := by
    rw [setIntegral_congr_set (sl2RealDenom_ne_zero_ae_univ g⁻¹), setIntegral_univ]
  rw [hLHS, ← hchg, hRHS]

theorem quasiMeasurePreserving_sl2RealMoebius (g : SL(2, ℝ)) :
    QuasiMeasurePreserving (sl2RealMoebius g) volume volume := by
  have hmeas : Measurable (sl2RealMoebius g) := Measurable.div (by fun_prop) (by fun_prop)
  refine ⟨hmeas.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ ?_⟩
  let S : Set ℝ := {x : ℝ | sl2RealDenom g x ≠ 0}
  have hSc : volume Sᶜ = 0 := compl_sl2RealDenom_ne_zero_null g
  let E := (sl2RealMoebius g) ⁻¹' s ∩ S
  have hpre : (sl2RealMoebius g) ⁻¹' s =ᵐ[volume] E := by
    rw [ae_eq_set]
    refine ⟨measure_mono_null (fun x hx ↦ fun hSmem ↦ hx.2 ⟨hx.1, hSmem⟩) hSc,
      measure_mono_null (fun x hx ↦ ?_) hSc⟩
    simp only [E, Set.mem_sdiff, Set.mem_inter_iff] at hx
    exact False.elim (hx.2 hx.1.1)
  rw [Measure.map_apply hmeas hs, measure_congr hpre]
  have hE : MeasurableSet E := (hmeas hs).inter (measurableSet_sl2RealDenom_ne_zero g)
  have himg_eq :
      ∫⁻ x in E, ENNReal.ofReal |(sl2RealDenom g x ^ 2)⁻¹| = volume (sl2RealMoebius g '' E) := by
    simpa using (lintegral_image_eq_lintegral_abs_deriv_mul hE
      (fun x hx ↦ (hasDerivAt_sl2RealMoebius g hx.2).hasDerivWithinAt)
      ((sl2RealMoebius_bijOn g).injOn.mono Set.inter_subset_right) 1).symm
  have hzero : ∫⁻ x in E, ENNReal.ofReal |(sl2RealDenom g x ^ 2)⁻¹| = 0 :=
    himg_eq.trans (measure_mono_null (by rintro _ ⟨x, hx, rfl⟩; exact hx.1) h0)
  have hae : ∀ᵐ x ∂(volume.restrict E), ENNReal.ofReal |(sl2RealDenom g x ^ 2)⁻¹| = 0 :=
    (lintegral_eq_zero_iff (by fun_prop)).mp hzero
  have hsub : Set.univ ⊆ {x : ℝ | ENNReal.ofReal |(sl2RealDenom g x ^ 2)⁻¹| ≠ 0} ∪ Sᶜ := fun x _ ↦
    if hx : x ∈ S then
      Or.inl (ENNReal.ofReal_pos.mpr (abs_pos.mpr (inv_ne_zero (pow_ne_zero 2 hx)))).ne'
    else Or.inr hx
  have hE_univ : (volume.restrict E) Set.univ = 0 :=
    measure_mono_null hsub (measure_union_null (ae_iff.mp hae)
      (nonpos_iff_eq_zero.mp ((Measure.restrict_le_self Sᶜ).trans_eq hSc)))
  rwa [Measure.restrict_apply_univ] at hE_univ

/-- Principal-series cocycle factor `sgn(c x + d)^ε * |c x + d|⁻¹ * exp(i ν log |c x + d|)`
on `ℝ` (`odd = true` includes `sgn(c x + d)`). -/
def sl2PrincipalSeriesFactor (odd : Bool) (ν : ℝ) (g : SL(2, ℝ)) (x : ℝ) : ℂ :=
  let t := sl2RealDenom g x
  (if odd then (Real.sign t : ℂ) else 1) * ((|t|⁻¹ : ℝ) : ℂ) *
    Complex.exp (Complex.I * (ν : ℂ) * (Real.log |t| : ℂ))

theorem sl2PrincipalSeriesFactor_def (odd : Bool) (ν : ℝ) (g : SL(2, ℝ)) (x : ℝ) :
    sl2PrincipalSeriesFactor odd ν g x =
      (if odd then (Real.sign (sl2RealDenom g x) : ℂ) else 1) *
        ((|sl2RealDenom g x|⁻¹ : ℝ) : ℂ) *
        Complex.exp (Complex.I * (ν : ℂ) * (Real.log |sl2RealDenom g x| : ℂ)) := by rfl

@[simp, grind =]
theorem sl2PrincipalSeriesFactor_one (odd : Bool) (ν : ℝ) (x : ℝ) :
    sl2PrincipalSeriesFactor odd ν 1 x = 1 := by
  simp [sl2PrincipalSeriesFactor_def]

/-- Pointwise Möbius principal-series action of `SL(2, ℝ)` on functions `ℝ → ℂ`. -/
def sl2PrincipalSeriesAction (odd : Bool) (ν : ℝ) (g : SL(2, ℝ)) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  sl2PrincipalSeriesFactor odd ν g⁻¹ x * f (sl2RealMoebius g⁻¹ x)

theorem sl2PrincipalSeriesAction_def (odd : Bool) (ν : ℝ) (g : SL(2, ℝ)) (f : ℝ → ℂ) (x : ℝ) :
    sl2PrincipalSeriesAction odd ν g f x =
      sl2PrincipalSeriesFactor odd ν g⁻¹ x * f (sl2RealMoebius g⁻¹ x) := by rfl

@[simp, grind =]
theorem sl2PrincipalSeriesAction_apply (odd : Bool) (ν : ℝ) (g : SL(2, ℝ)) (f : ℝ → ℂ)
    (x : ℝ) :
    sl2PrincipalSeriesAction odd ν g f x =
      sl2PrincipalSeriesFactor odd ν g⁻¹ x * f (sl2RealMoebius g⁻¹ x) := by rfl

@[simp]
theorem sl2PrincipalSeriesAction_one (odd : Bool) (ν : ℝ) (f : ℝ → ℂ) :
    sl2PrincipalSeriesAction odd ν 1 f = f := by
  ext x; simp

private lemma real_sign_mul (a b : ℝ) : Real.sign (a * b) = Real.sign a * Real.sign b := by
  rcases lt_trichotomy a 0 with ha | rfl | ha <;> rcases lt_trichotomy b 0 with hb | rfl | hb <;>
    simp [*, Real.sign_of_neg, Real.sign_of_pos, mul_pos_of_neg_of_neg, mul_neg_of_neg_of_pos,
      mul_neg_of_pos_of_neg]

private lemma real_measurable_sign : Measurable Real.sign := by
  have hsign : Real.sign = fun r : ℝ ↦ if r < 0 then (-1 : ℝ) else if 0 < r then 1 else 0 := by
    ext r
    rcases lt_trichotomy r 0 with hn | rfl | hp <;>
      simp [*, Real.sign_of_neg, Real.sign_of_pos, lt_asymm]
  rw [hsign]
  exact Measurable.ite measurableSet_Iio measurable_const
    (Measurable.ite measurableSet_Ioi measurable_const measurable_const)

private lemma sl2PrincipalSeriesFactor_cocycle (odd : Bool) (ν : ℝ) (g h : SL(2, ℝ)) {x : ℝ}
    (hx : sl2RealDenom h x ≠ 0) (hy : sl2RealDenom g (sl2RealMoebius h x) ≠ 0) :
    sl2PrincipalSeriesFactor odd ν (g * h) x =
      sl2PrincipalSeriesFactor odd ν g (sl2RealMoebius h x) *
        sl2PrincipalSeriesFactor odd ν h x := by
  rw [sl2PrincipalSeriesFactor_def, sl2PrincipalSeriesFactor_def, sl2PrincipalSeriesFactor_def,
    sl2RealDenom_mul g h hx]
  set u := sl2RealDenom g (sl2RealMoebius h x)
  set v := sl2RealDenom h x
  have hsgn : (if odd then (Real.sign (u * v) : ℂ) else 1) =
      (if odd then (Real.sign u : ℂ) else 1) * (if odd then (Real.sign v : ℂ) else 1) := by
    cases odd <;> simp [real_sign_mul]
  rw [hsgn, abs_mul, Real.log_mul (abs_ne_zero.mpr hy) (abs_ne_zero.mpr hx), mul_inv,
    Complex.ofReal_mul, Complex.ofReal_add, mul_add, Complex.exp_add]
  ring

theorem sl2PrincipalSeriesAction_mul_ae (odd : Bool) (ν : ℝ) (g₁ g₂ : SL(2, ℝ)) (f : ℝ → ℂ) :
    sl2PrincipalSeriesAction odd ν (g₁ * g₂) f =ᵐ[volume]
      sl2PrincipalSeriesAction odd ν g₁ (sl2PrincipalSeriesAction odd ν g₂ f) := by
  have hzero : volume ({x : ℝ | sl2RealDenom g₁⁻¹ x = 0} ∪
      (sl2RealMoebius g₁⁻¹) ⁻¹' {y : ℝ | sl2RealDenom g₂⁻¹ y = 0}) = 0 :=
    measure_union_null (volume_sl2RealDenom_eq_zero g₁⁻¹)
      ((quasiMeasurePreserving_sl2RealMoebius g₁⁻¹).preimage_null
        (volume_sl2RealDenom_eq_zero g₂⁻¹))
  filter_upwards [compl_mem_ae_iff.mpr hzero] with x hx
  simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, Set.mem_preimage, not_or] at hx
  rw [sl2PrincipalSeriesAction_apply, sl2PrincipalSeriesAction_apply,
    sl2PrincipalSeriesAction_apply, mul_inv_rev,
    sl2PrincipalSeriesFactor_cocycle odd ν g₂⁻¹ g₁⁻¹ hx.1 hx.2,
    sl2RealMoebius_mul g₂⁻¹ g₁⁻¹ hx.1]
  ring

theorem measurable_sl2PrincipalSeriesFactor (odd : Bool) (ν : ℝ) (g : SL(2, ℝ)) :
    Measurable (sl2PrincipalSeriesFactor odd ν g) := by
  rw [funext (sl2PrincipalSeriesFactor_def odd ν g)]
  have hden : Measurable (sl2RealDenom g) := by fun_prop
  have hsgn : Measurable (fun x : ℝ ↦ if odd then (Real.sign (sl2RealDenom g x) : ℂ) else 1) := by
    cases odd
    · exact measurable_const
    · simp only [↓reduceIte]
      exact Complex.continuous_ofReal.measurable.comp (real_measurable_sign.comp hden)
  have habs : Measurable (fun x : ℝ ↦ |sl2RealDenom g x|) := continuous_abs.measurable.comp hden
  refine (hsgn.mul (Complex.continuous_ofReal.measurable.comp habs.inv)).mul ?_
  exact Complex.continuous_exp.measurable.comp
    (measurable_const.mul
      (Complex.continuous_ofReal.measurable.comp (Real.measurable_log.comp habs)))

private lemma norm_sl2PrincipalSeriesFactor (odd : Bool) (ν : ℝ) (g : SL(2, ℝ)) {x : ℝ}
    (hx : sl2RealDenom g x ≠ 0) :
    ‖sl2PrincipalSeriesFactor odd ν g x‖ = |sl2RealDenom g x|⁻¹ := by
  rw [sl2PrincipalSeriesFactor_def, norm_mul, norm_mul]
  have hsgn_norm : ‖if odd then (Real.sign (sl2RealDenom g x) : ℂ) else 1‖ = 1 := by
    cases odd
    · simp
    · simp only [↓reduceIte]
      rcases lt_or_gt_of_ne hx with hlt | hgt
      · rw [Real.sign_of_neg hlt]; simp
      · rw [Real.sign_of_pos hgt]; simp
  have hexp_norm :
      ‖Complex.exp (Complex.I * (ν : ℂ) * (Real.log |sl2RealDenom g x| : ℂ))‖ = 1 := by
    rw [show Complex.I * (ν : ℂ) * (Real.log |sl2RealDenom g x| : ℂ) =
      ((ν * Real.log |sl2RealDenom g x| : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  rw [hsgn_norm, hexp_norm, one_mul, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (abs_nonneg _))]

theorem eLpNorm_sl2PrincipalSeriesAction (odd : Bool) (ν : ℝ) (g : SL(2, ℝ))
    {f : ℝ → ℂ} (hf : AEStronglyMeasurable f volume) :
    eLpNorm (sl2PrincipalSeriesAction odd ν g f) 2 volume = eLpNorm f 2 volume := by
  have hmeas_act : AEStronglyMeasurable (sl2PrincipalSeriesAction odd ν g f) volume :=
    (measurable_sl2PrincipalSeriesFactor odd ν g⁻¹).aestronglyMeasurable.mul
      (hf.comp_quasiMeasurePreserving (quasiMeasurePreserving_sl2RealMoebius g⁻¹))
  have hlint : (∫⁻ x : ℝ, ‖sl2PrincipalSeriesAction odd ν g f x‖ₑ ^ (2 : ℝ) ∂volume) =
      ∫⁻ x : ℝ, ‖f x‖ₑ ^ (2 : ℝ) ∂volume := by
    simp only [ENNReal.rpow_two]
    have hae : (fun x : ℝ ↦ ‖sl2PrincipalSeriesAction odd ν g f x‖ₑ ^ 2) =ᵐ[volume]
        fun x ↦ ENNReal.ofReal ((sl2RealDenom g⁻¹ x ^ 2)⁻¹) *
          ‖f (sl2RealMoebius g⁻¹ x)‖ₑ ^ 2 := by
      filter_upwards [compl_mem_ae_iff.mpr (volume_sl2RealDenom_eq_zero g⁻¹)] with x hx
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq] at hx
      rw [sl2PrincipalSeriesAction_apply, eNorm_mul, mul_pow, ← ofReal_norm,
        norm_sl2PrincipalSeriesFactor odd ν g⁻¹ hx,
        ← ENNReal.ofReal_pow (inv_nonneg.mpr (abs_nonneg _)), inv_pow, sq_abs]
    rw [lintegral_congr_ae hae, lintegral_sl2RealMoebius_deriv g⁻¹ (fun y : ℝ ↦ ‖f y‖ₑ ^ 2)]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hmeas_act,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hf]
  simp only [ENNReal.toReal_ofNat]
  rw [hlint]

theorem memLp_sl2PrincipalSeriesAction (odd : Bool) (ν : ℝ) (g : SL(2, ℝ))
    (f : MeasureTheory.Lp ℂ 2 (volume : Measure ℝ)) :
    MemLp (sl2PrincipalSeriesAction odd ν g f) 2 volume := by
  rw [memLp_iff, eLpNorm_sl2PrincipalSeriesAction odd ν g (Lp.aestronglyMeasurable f)]
  exact Lp.eLpNorm_lt_top f

/-- Linear isometry on `L²(ℝ)` induced by `sl2PrincipalSeriesAction odd ν g`. -/
def sl2PrincipalSeriesLinearIsometry (odd : Bool) (ν : ℝ) (g : SL(2, ℝ)) :
    MeasureTheory.Lp ℂ 2 (volume : Measure ℝ) →ₗᵢ[ℂ]
      MeasureTheory.Lp ℂ 2 (volume : Measure ℝ) where
  toFun f := MemLp.toLp (sl2PrincipalSeriesAction odd ν g f)
    (memLp_sl2PrincipalSeriesAction odd ν g f)
  map_add' f₁ f₂ := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (memLp_sl2PrincipalSeriesAction odd ν g (f₁ + f₂)),
      MemLp.coeFn_toLp (memLp_sl2PrincipalSeriesAction odd ν g f₁),
      MemLp.coeFn_toLp (memLp_sl2PrincipalSeriesAction odd ν g f₂),
      Lp.coeFn_add (MemLp.toLp _ (memLp_sl2PrincipalSeriesAction odd ν g f₁))
        (MemLp.toLp _ (memLp_sl2PrincipalSeriesAction odd ν g f₂)),
      (quasiMeasurePreserving_sl2RealMoebius g⁻¹).ae_eq_comp (Lp.coeFn_add f₁ f₂)] with
      x hx hx₁ hx₂ hadd_lp hadd
    dsimp only [Function.comp_apply] at hadd
    rw [hx, hadd_lp, Pi.add_apply, hx₁, hx₂, sl2PrincipalSeriesAction_apply,
      sl2PrincipalSeriesAction_apply, sl2PrincipalSeriesAction_apply, hadd, Pi.add_apply, mul_add]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (memLp_sl2PrincipalSeriesAction odd ν g (c • f)),
      MemLp.coeFn_toLp (memLp_sl2PrincipalSeriesAction odd ν g f),
      Lp.coeFn_smul c (MemLp.toLp _ (memLp_sl2PrincipalSeriesAction odd ν g f)),
      (quasiMeasurePreserving_sl2RealMoebius g⁻¹).ae_eq_comp (Lp.coeFn_smul c f)] with
      x hx hx₁ hsmul_lp hsmul
    dsimp only [Function.comp_apply] at hsmul
    rw [hx, RingHom.id_apply, hsmul_lp, Pi.smul_apply, hx₁, sl2PrincipalSeriesAction_apply,
      sl2PrincipalSeriesAction_apply, hsmul, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    ring
  norm_map' f := by
    change ‖MemLp.toLp _ (memLp_sl2PrincipalSeriesAction odd ν g f)‖ = ‖f‖
    rw [Lp.norm_toLp, Lp.norm_def,
      eLpNorm_sl2PrincipalSeriesAction odd ν g (Lp.aestronglyMeasurable f)]

theorem sl2PrincipalSeriesLinearIsometry_ae (odd : Bool) (ν : ℝ) (g : SL(2, ℝ))
    (f : MeasureTheory.Lp ℂ 2 (volume : Measure ℝ)) :
    (sl2PrincipalSeriesLinearIsometry odd ν g f : ℝ → ℂ) =ᵐ[volume]
      sl2PrincipalSeriesAction odd ν g f :=
  MemLp.coeFn_toLp (memLp_sl2PrincipalSeriesAction odd ν g f)

/-- **Example 8 (Eq. (8), `covariant-transfrom.tex:291-326`)**: unitary Möbius principal-series
representation of `SL(2, ℝ)` on `L²(ℝ)`. -/
def sl2PrincipalSeriesRep (odd : Bool) (ν : ℝ) :
    Representation ℂ SL(2, ℝ) (MeasureTheory.Lp ℂ 2 (volume : Measure ℝ)) where
  toFun g := (sl2PrincipalSeriesLinearIsometry odd ν g).toLinearMap
  map_one' := by
    ext1 f; apply Lp.ext
    filter_upwards [sl2PrincipalSeriesLinearIsometry_ae odd ν 1 f] with x hx
    change (sl2PrincipalSeriesLinearIsometry odd ν 1 f : ℝ → ℂ) x = f x
    rw [hx, sl2PrincipalSeriesAction_one]
  map_mul' g₁ g₂ := by
    ext1 f; apply Lp.ext
    filter_upwards [sl2PrincipalSeriesLinearIsometry_ae odd ν (g₁ * g₂) f,
      sl2PrincipalSeriesLinearIsometry_ae odd ν g₁ (sl2PrincipalSeriesLinearIsometry odd ν g₂ f),
      (quasiMeasurePreserving_sl2RealMoebius g₁⁻¹).ae_eq_comp
        (sl2PrincipalSeriesLinearIsometry_ae odd ν g₂ f),
      sl2PrincipalSeriesAction_mul_ae odd ν g₁ g₂ f] with x hx12 hx1 hx2 hmul
    dsimp only [Function.comp_apply] at hx2
    change (sl2PrincipalSeriesLinearIsometry odd ν (g₁ * g₂) f : ℝ → ℂ) x =
      (sl2PrincipalSeriesLinearIsometry odd ν g₁
        (sl2PrincipalSeriesLinearIsometry odd ν g₂ f) : ℝ → ℂ) x
    rw [hx12, hx1, hmul]
    nth_rw 2 [sl2PrincipalSeriesAction_apply]
    rw [hx2]
    rfl

@[simp, grind =]
theorem sl2PrincipalSeriesRep_apply (odd : Bool) (ν : ℝ) (g : SL(2, ℝ))
    (f : MeasureTheory.Lp ℂ 2 (volume : Measure ℝ)) :
    sl2PrincipalSeriesRep odd ν g f = sl2PrincipalSeriesLinearIsometry odd ν g f := by rfl

theorem sl2PrincipalSeriesRep_ae (odd : Bool) (ν : ℝ) (g : SL(2, ℝ))
    (f : MeasureTheory.Lp ℂ 2 (volume : Measure ℝ)) :
    (sl2PrincipalSeriesRep odd ν g f : ℝ → ℂ) =ᵐ[volume]
      sl2PrincipalSeriesAction odd ν g f :=
  sl2PrincipalSeriesLinearIsometry_ae odd ν g f

theorem sl2PrincipalSeriesRep_norm (odd : Bool) (ν : ℝ) (g : SL(2, ℝ))
    (f : MeasureTheory.Lp ℂ 2 (volume : Measure ℝ)) :
    ‖sl2PrincipalSeriesRep odd ν g f‖ = ‖f‖ :=
  (sl2PrincipalSeriesLinearIsometry odd ν g).norm_map f

/-- Unitarity of the Möbius principal-series representation on `L²(ℝ)`. -/
theorem sl2PrincipalSeriesRep_inner (odd : Bool) (ν : ℝ) (g : SL(2, ℝ))
    (f₁ f₂ : MeasureTheory.Lp ℂ 2 (volume : Measure ℝ)) :
    ⟪sl2PrincipalSeriesRep odd ν g f₁, sl2PrincipalSeriesRep odd ν g f₂⟫_ℂ = ⟪f₁, f₂⟫_ℂ :=
  (sl2PrincipalSeriesLinearIsometry odd ν g).inner_map_map f₁ f₂

/-- Weight-1 Möbius action `(c x + d)⁻¹ f((a x + b)/(c x + d))` (`g⁻¹ = matrix (a, b; c, d)`)
on functions `ℝ → ℂ`. -/
def sl2WeightOneAction (g : SL(2, ℝ)) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  ((sl2RealDenom g⁻¹ x : ℂ))⁻¹ * f (sl2RealMoebius g⁻¹ x)

theorem sl2WeightOneAction_eq_principalSeries (g : SL(2, ℝ)) (f : ℝ → ℂ) :
    sl2WeightOneAction g f = sl2PrincipalSeriesAction true 0 g f := by
  ext x
  rw [sl2WeightOneAction, sl2PrincipalSeriesAction_apply, sl2PrincipalSeriesFactor_def]
  simp only [↓reduceIte, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one]
  by_cases hx : sl2RealDenom g⁻¹ x = 0
  · rw [hx]; simp
  · have hsign : Real.sign (sl2RealDenom g⁻¹ x) * |sl2RealDenom g⁻¹ x|⁻¹ =
        (sl2RealDenom g⁻¹ x)⁻¹ := by
      rcases lt_or_gt_of_ne hx with hlt | hgt
      · rw [Real.sign_of_neg hlt, abs_of_neg hlt, inv_neg, neg_one_mul, neg_neg]
      · rw [Real.sign_of_pos hgt, abs_of_pos hgt, one_mul]
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, hsign, Complex.ofReal_inv]

/-- **Example 21 (`covariant-transfrom.tex:555-579`)** & **Example 8 (Eq. (8),
`covariant-transfrom.tex:291-326`)**: unitary weight-1 representation of `SL(2, ℝ)` on `L²(ℝ)`. -/
abbrev sl2WeightOneRep :
    Representation ℂ SL(2, ℝ) (MeasureTheory.Lp ℂ 2 (volume : Measure ℝ)) :=
  sl2PrincipalSeriesRep true 0

theorem sl2WeightOneRep_ae (g : SL(2, ℝ)) (f : MeasureTheory.Lp ℂ 2 (volume : Measure ℝ)) :
    (sl2WeightOneRep g f : ℝ → ℂ) =ᵐ[volume] sl2WeightOneAction g f := by
  simpa [sl2WeightOneAction_eq_principalSeries] using sl2PrincipalSeriesRep_ae true 0 g f

theorem sl2WeightOneRep_inner (g : SL(2, ℝ))
    (f₁ f₂ : MeasureTheory.Lp ℂ 2 (volume : Measure ℝ)) :
    ⟪sl2WeightOneRep g f₁, sl2WeightOneRep g f₂⟫_ℂ = ⟪f₁, f₂⟫_ℂ :=
  sl2PrincipalSeriesRep_inner true 0 g f₁ f₂

/-- Cauchy upper functional `F_+(f) = (2π i)⁻¹ ∫_ℝ f(x) / (x - i) dx` on `L²(ℝ)`, unified with
`cauchyPlusFunctional` at `p = 2`. -/
def sl2CauchyPlusFunctional : StrongDual ℂ (MeasureTheory.Lp ℂ 2 (volume : Measure ℝ)) :=
  cauchyPlusFunctional 2 (by norm_num)

/-- Cauchy lower functional `F_-(f) = (2π i)⁻¹ ∫_ℝ f(x) / (x + i) dx` on `L²(ℝ)`, unified with
`cauchyMinusFunctional` at `p = 2`. -/
def sl2CauchyMinusFunctional : StrongDual ℂ (MeasureTheory.Lp ℂ 2 (volume : Measure ℝ)) :=
  cauchyMinusFunctional 2 (by norm_num)

@[simp, grind =]
theorem sl2CauchyPlusFunctional_eq_cauchyPlusFunctional :
    sl2CauchyPlusFunctional = cauchyPlusFunctional 2 (by norm_num) := by rfl

@[simp, grind =]
theorem sl2CauchyMinusFunctional_eq_cauchyMinusFunctional :
    sl2CauchyMinusFunctional = cauchyMinusFunctional 2 (by norm_num) := by rfl

theorem sl2CauchyPlusFunctional_apply (f : MeasureTheory.Lp ℂ 2 (volume : Measure ℝ)) :
    sl2CauchyPlusFunctional f =
      (2 * Real.pi * Complex.I)⁻¹ * ∫ x : ℝ, f x / ((x : ℂ) - Complex.I) := by
  rw [sl2CauchyPlusFunctional_eq_cauchyPlusFunctional, cauchyPlusFunctional_apply]
  congr 1
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)

theorem sl2CauchyMinusFunctional_apply (f : MeasureTheory.Lp ℂ 2 (volume : Measure ℝ)) :
    sl2CauchyMinusFunctional f =
      (2 * Real.pi * Complex.I)⁻¹ * ∫ x : ℝ, f x / ((x : ℂ) + Complex.I) := by
  rw [sl2CauchyMinusFunctional_eq_cauchyMinusFunctional, cauchyMinusFunctional_apply]
  congr 1
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)

private lemma sl2RealMoebius_so2Mat_inv_add_I (t x : ℝ)
    (hden : sl2RealDenom (so2Mat t)⁻¹ x ≠ 0) :
    (sl2RealMoebius (so2Mat t)⁻¹ x : ℂ) + Complex.I =
      Complex.exp ((t : ℂ) * Complex.I) * ((x : ℂ) + Complex.I) /
        (sl2RealDenom (so2Mat t)⁻¹ x : ℂ) := by
  have hu : (sl2RealDenom (so2Mat t)⁻¹ x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hden
  simp only [sl2RealMoebius_apply, sl2RealDenom_apply, so2Mat_inv, so2Mat_00, so2Mat_01,
    so2Mat_10, so2Mat_11, Real.cos_neg, Real.sin_neg, neg_neg, Complex.ofReal_div,
    Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_cos, Complex.ofReal_sin,
    Complex.exp_mul_I]
  have hden' : Complex.sin (t : ℂ) * (x : ℂ) + Complex.cos (t : ℂ) ≠ 0 := by
    simpa [sl2RealDenom_apply, so2Mat_inv, Complex.ofReal_cos, Complex.ofReal_sin] using hu
  apply eq_div_of_mul_eq hden'
  rw [add_mul, div_mul_cancel₀ _ hden']
  ring_nf
  simp [Complex.I_sq]

private lemma sl2RealMoebius_so2Mat_inv_sub_I (t x : ℝ)
    (hden : sl2RealDenom (so2Mat t)⁻¹ x ≠ 0) :
    (sl2RealMoebius (so2Mat t)⁻¹ x : ℂ) - Complex.I =
      Complex.exp (-(t : ℂ) * Complex.I) * ((x : ℂ) - Complex.I) /
        (sl2RealDenom (so2Mat t)⁻¹ x : ℂ) := by
  have h := congrArg star (sl2RealMoebius_so2Mat_inv_add_I t x hden)
  simp only [RCLike.star_def, map_div₀, map_mul, map_add, Complex.conj_ofReal, Complex.conj_I,
    ← Complex.exp_conj] at h
  simpa [sub_eq_add_neg, neg_mul, mul_neg] using h

/-- `SO(2)`-covariance of `F_+`: `F_+ (ρ(so2Mat t) f) = e^{-i t} * F_+ f`. -/
theorem sl2CauchyPlusFunctional_so2 (t : ℝ) (f : MeasureTheory.Lp ℂ 2 (volume : Measure ℝ)) :
    sl2CauchyPlusFunctional (sl2WeightOneRep (so2Mat t) f) =
      Complex.exp (-(t : ℂ) * Complex.I) * sl2CauchyPlusFunctional f := by
  rw [sl2CauchyPlusFunctional_apply, sl2CauchyPlusFunctional_apply]
  have hae :
      (fun x : ℝ ↦ (sl2WeightOneRep (so2Mat t) f : ℝ → ℂ) x / ((x : ℂ) - Complex.I)) =ᵐ[volume]
      fun x : ℝ ↦ Complex.exp (-(t : ℂ) * Complex.I) *
        (((sl2RealDenom (so2Mat t)⁻¹ x ^ 2)⁻¹ : ℝ) •
          (f (sl2RealMoebius (so2Mat t)⁻¹ x) /
            ((sl2RealMoebius (so2Mat t)⁻¹ x : ℂ) - Complex.I))) := by
    filter_upwards [sl2WeightOneRep_ae (so2Mat t) f,
      compl_mem_ae_iff.mpr (volume_sl2RealDenom_eq_zero (so2Mat t)⁻¹)] with x hx hden
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq] at hden
    have hxI : (x : ℂ) - Complex.I ≠ 0 := cauchyKernel_ne_zero (z := Complex.I) (by simp) x
    have hu : (sl2RealDenom (so2Mat t)⁻¹ x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hden
    rw [hx, sl2WeightOneAction, div_eq_mul_inv, real_smul, sl2RealMoebius_so2Mat_inv_sub_I t x hden]
    push_cast
    field_simp [hu, hxI, Complex.exp_ne_zero]
  rw [integral_congr_ae hae, integral_const_mul,
    integral_sl2RealMoebius_deriv (so2Mat t)⁻¹
      (fun y : ℝ ↦ (f : ℝ → ℂ) y / ((y : ℂ) - Complex.I))]
  ring

/-- `SO(2)`-covariance of `F_-`: `F_- (ρ(so2Mat t) f) = e^{i t} * F_- f`. -/
theorem sl2CauchyMinusFunctional_so2 (t : ℝ) (f : MeasureTheory.Lp ℂ 2 (volume : Measure ℝ)) :
    sl2CauchyMinusFunctional (sl2WeightOneRep (so2Mat t) f) =
      Complex.exp ((t : ℂ) * Complex.I) * sl2CauchyMinusFunctional f := by
  rw [sl2CauchyMinusFunctional_apply, sl2CauchyMinusFunctional_apply]
  have hae :
      (fun x : ℝ ↦ (sl2WeightOneRep (so2Mat t) f : ℝ → ℂ) x / ((x : ℂ) + Complex.I)) =ᵐ[volume]
      fun x : ℝ ↦ Complex.exp ((t : ℂ) * Complex.I) *
        (((sl2RealDenom (so2Mat t)⁻¹ x ^ 2)⁻¹ : ℝ) •
          (f (sl2RealMoebius (so2Mat t)⁻¹ x) /
            ((sl2RealMoebius (so2Mat t)⁻¹ x : ℂ) + Complex.I))) := by
    filter_upwards [sl2WeightOneRep_ae (so2Mat t) f,
      compl_mem_ae_iff.mpr (volume_sl2RealDenom_eq_zero (so2Mat t)⁻¹)] with x hx hden
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq] at hden
    have hxI : (x : ℂ) + Complex.I ≠ 0 := by
      simpa [sub_neg_eq_add] using cauchyKernel_ne_zero (z := -Complex.I) (by simp) x
    have hu : (sl2RealDenom (so2Mat t)⁻¹ x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hden
    rw [hx, sl2WeightOneAction, div_eq_mul_inv, real_smul, sl2RealMoebius_so2Mat_inv_add_I t x hden]
    push_cast
    field_simp [hu, hxI, Complex.exp_ne_zero]
  rw [integral_congr_ae hae, integral_const_mul,
    integral_sl2RealMoebius_deriv (so2Mat t)⁻¹
      (fun y : ℝ ↦ (f : ℝ → ℂ) y / ((y : ℂ) + Complex.I))]
  ring

/-- Character `χ_+(so2Mat t) = e^{-i t}` on `SO2Subgroup`. -/
def so2CharPlus : SO2Subgroup →* ℂ where
  toFun h := (so2SubgroupEquivCircle h : ℂ)⁻¹
  map_one' := by rw [map_one, Circle.coe_one, inv_one]
  map_mul' h₁ h₂ := by rw [map_mul, Circle.coe_mul, mul_inv, mul_comm]

/-- Character `χ_-(so2Mat t) = e^{i t}` on `SO2Subgroup`. -/
def so2CharMinus : SO2Subgroup →* ℂ where
  toFun h := (so2SubgroupEquivCircle h : ℂ)
  map_one' := by simp
  map_mul' h₁ h₂ := by simp

@[simp]
theorem so2CharPlus_so2Mat (t : ℝ) :
    so2CharPlus ⟨so2Mat t, so2Mat_mem_SO2Subgroup t⟩ = Complex.exp (-(t : ℂ) * Complex.I) := by
  simp only [so2CharPlus, MonoidHom.coe_mk, OneHom.coe_mk, so2SubgroupEquivCircle_so2Mat,
    Circle.coe_exp, ← Complex.exp_neg]
  congr 1; ring

@[simp]
theorem so2CharMinus_so2Mat (t : ℝ) :
    so2CharMinus ⟨so2Mat t, so2Mat_mem_SO2Subgroup t⟩ = Complex.exp ((t : ℂ) * Complex.I) := by
  simp only [so2CharMinus, MonoidHom.coe_mk, OneHom.coe_mk, so2SubgroupEquivCircle_so2Mat,
    Circle.coe_exp]

theorem isInducedFiducialChar_sl2CauchyPlus :
    IsInducedFiducialChar (repToPermHom sl2WeightOneRep) so2CharPlus sl2CauchyPlusFunctional := by
  intro h f
  rcases mem_SO2Subgroup_iff_exists.mp h.2 with ⟨t, ht⟩
  rw [show h = ⟨so2Mat t, so2Mat_mem_SO2Subgroup t⟩ from Subtype.ext ht]
  simpa [repToPermHom_apply, so2CharPlus_so2Mat] using sl2CauchyPlusFunctional_so2 t f

theorem isInducedFiducialChar_sl2CauchyMinus :
    IsInducedFiducialChar (repToPermHom sl2WeightOneRep) so2CharMinus
      sl2CauchyMinusFunctional := by
  intro h f
  rcases mem_SO2Subgroup_iff_exists.mp h.2 with ⟨t, ht⟩
  rw [show h = ⟨so2Mat t, so2Mat_mem_SO2Subgroup t⟩ from Subtype.ext ht]
  simpa [repToPermHom_apply, so2CharMinus_so2Mat] using sl2CauchyMinusFunctional_so2 t f

/-- Factorization of the weight-1 covariant transform with `F_+` through the `ax + b` Iwasawa
representative `sl2UpperTriangular a b ha` (`a = (g • I).im, b = (g • I).re`). -/
theorem covariantTransformRep_sl2CauchyPlus_factors
    (f : MeasureTheory.Lp ℂ 2 (volume : Measure ℝ)) (g : SL(2, ℝ)) :
    let z := g • UpperHalfPlane.I
    let k : SO2Subgroup := ⟨(sl2UpperTriangular z.im z.re z.im_pos)⁻¹ * g, by
      rw [mem_SO2Subgroup_iff_smul_I, mul_smul, ← toSL2R_eq_sl2UpperTriangular, inv_smul_eq_iff,
        UpperHalfPlane.toSL2R_smul_I]⟩
    covariantTransformRep sl2WeightOneRep sl2CauchyPlusFunctional f g =
      so2CharPlus k⁻¹ *
        covariantTransformRep sl2WeightOneRep sl2CauchyPlusFunctional f
          (sl2UpperTriangular z.im z.re z.im_pos) := by
  intro z k
  have hdecomp : g = sl2UpperTriangular z.im z.re z.im_pos * (k : SL(2, ℝ)) := by
    simp only [k, mul_inv_cancel_left]
  rw [covariantTransformRep_apply, covariantTransformRep_apply]
  conv_lhs => rw [hdecomp, mul_inv_rev, map_mul]
  simpa [repToPermHom_apply, inv_inv] using
    isInducedFiducialChar_sl2CauchyPlus k⁻¹
      (sl2WeightOneRep (sl2UpperTriangular z.im z.re z.im_pos)⁻¹ f)

/-- Factorization of the weight-1 covariant transform with `F_-` through the `ax + b` Iwasawa
representative `sl2UpperTriangular a b ha`. -/
theorem covariantTransformRep_sl2CauchyMinus_factors
    (f : MeasureTheory.Lp ℂ 2 (volume : Measure ℝ)) (g : SL(2, ℝ)) :
    let z := g • UpperHalfPlane.I
    let k : SO2Subgroup := ⟨(sl2UpperTriangular z.im z.re z.im_pos)⁻¹ * g, by
      rw [mem_SO2Subgroup_iff_smul_I, mul_smul, ← toSL2R_eq_sl2UpperTriangular, inv_smul_eq_iff,
        UpperHalfPlane.toSL2R_smul_I]⟩
    covariantTransformRep sl2WeightOneRep sl2CauchyMinusFunctional f g =
      so2CharMinus k⁻¹ *
        covariantTransformRep sl2WeightOneRep sl2CauchyMinusFunctional f
          (sl2UpperTriangular z.im z.re z.im_pos) := by
  intro z k
  have hdecomp : g = sl2UpperTriangular z.im z.re z.im_pos * (k : SL(2, ℝ)) := by
    simp only [k, mul_inv_cancel_left]
  rw [covariantTransformRep_apply, covariantTransformRep_apply]
  conv_lhs => rw [hdecomp, mul_inv_rev, map_mul]
  simpa [repToPermHom_apply, inv_inv] using
    isInducedFiducialChar_sl2CauchyMinus k⁻¹
      (sl2WeightOneRep (sl2UpperTriangular z.im z.re z.im_pos)⁻¹ f)

theorem sl2RealMoebius_upperTriangular (a b : ℝ) (ha : 0 < a) (x : ℝ) :
    sl2RealMoebius (sl2UpperTriangular a b ha) x = a * x + b := by
  rw [sl2RealMoebius_apply]
  simp only [sl2UpperTriangular_00, sl2UpperTriangular_01, sl2UpperTriangular_10,
    sl2UpperTriangular_11, zero_mul, zero_add]
  rw [div_inv_eq_mul, add_mul, div_mul_cancel₀ _ (Real.sqrt_ne_zero'.mpr ha),
    mul_right_comm, Real.mul_self_sqrt ha.le]

/-- On the `ax + b` representative `(a, b)`, `sl2WeightOneRep (sl2UpperTriangular a b ha)⁻¹` acts
by `x ↦ √a * f(a * x + b)`. -/
theorem sl2WeightOneRep_upperTriangular_inv_ae (a b : ℝ) (ha : 0 < a)
    (f : MeasureTheory.Lp ℂ 2 (volume : Measure ℝ)) :
    (sl2WeightOneRep (sl2UpperTriangular a b ha)⁻¹ f : ℝ → ℂ) =ᵐ[volume]
      fun x : ℝ ↦ (Real.sqrt a : ℂ) * f (a * x + b) := by
  filter_upwards [sl2WeightOneRep_ae (sl2UpperTriangular a b ha)⁻¹ f] with x hx
  rw [hx, sl2WeightOneAction, inv_inv, sl2RealMoebius_upperTriangular a b ha x, sl2RealDenom_apply]
  simp

/-- On upper-triangular `ax + b` matrices `sl2UpperTriangular q.a q.b q.a_pos`, the inverse
weight-1 `SL(2, ℝ)` action coincides in `L²(ℝ)` with `affineLpRep 2 q⁻¹`. -/
theorem sl2WeightOneRep_upperTriangular_inv_eq_affineLpRep
    (f : MeasureTheory.Lp ℂ 2 (volume : Measure ℝ)) (q : Aff) :
    sl2WeightOneRep (sl2UpperTriangular q.a q.b q.a_pos)⁻¹ f = affineLpRep 2 q⁻¹ f := by
  apply Lp.ext
  filter_upwards [sl2WeightOneRep_upperTriangular_inv_ae q.a q.b q.a_pos f,
    affineLpRep_coeFn 2 q⁻¹ f] with x hx₁ hx₂
  rw [hx₁, hx₂, affineActionFn_apply, inv_inv]
  simp [Real.sqrt_eq_rpow]

/-- Restricting `sl2WeightOneRep` along `affToSL2 : Aff →* SL(2, ℝ)` recovers `affineLpRep 2`. -/
theorem sl2WeightOneRep_affToSL2 (q : Aff)
    (f : MeasureTheory.Lp ℂ 2 (volume : Measure ℝ)) :
    sl2WeightOneRep (affToSL2 q) f = affineLpRep 2 q f := by
  have h := sl2WeightOneRep_upperTriangular_inv_eq_affineLpRep f q⁻¹
  rwa [← affToSL2_apply, ← map_inv, inv_inv] at h

/-- Restricting the weight-1 `SL(2, ℝ)` covariant transform with `sl2CauchyPlusFunctional` to
`sl2UpperTriangular q.a q.b q.a_pos` yields the `Aff` Cauchy covariant transform on `L²(ℝ)`. -/
theorem covariantTransformRep_sl2CauchyPlus_affToSL2
    (f : MeasureTheory.Lp ℂ 2 (volume : Measure ℝ)) (q : Aff) :
    covariantTransformRep sl2WeightOneRep sl2CauchyPlusFunctional f
      (sl2UpperTriangular q.a q.b q.a_pos) =
      covariantTransformRep (affineLpRep 2) (cauchyPlusFunctional 2 (by norm_num)) f q := by
  rw [covariantTransformRep_apply, covariantTransformRep_apply,
    sl2WeightOneRep_upperTriangular_inv_eq_affineLpRep,
    sl2CauchyPlusFunctional_eq_cauchyPlusFunctional]

/-- Restricting the weight-1 `SL(2, ℝ)` covariant transform with `sl2CauchyMinusFunctional` to
`sl2UpperTriangular q.a q.b q.a_pos` yields the lower `Aff` Cauchy covariant transform. -/
theorem covariantTransformRep_sl2CauchyMinus_affToSL2
    (f : MeasureTheory.Lp ℂ 2 (volume : Measure ℝ)) (q : Aff) :
    covariantTransformRep sl2WeightOneRep sl2CauchyMinusFunctional f
      (sl2UpperTriangular q.a q.b q.a_pos) =
      covariantTransformRep (affineLpRep 2) (cauchyMinusFunctional 2 (by norm_num)) f q := by
  rw [covariantTransformRep_apply, covariantTransformRep_apply,
    sl2WeightOneRep_upperTriangular_inv_eq_affineLpRep,
    sl2CauchyMinusFunctional_eq_cauchyMinusFunctional]

/-- For every `g : SL(2, ℝ)`, the weight-1 covariant transform with `sl2CauchyPlusFunctional`
equals the `SO(2)` character factor times the `Aff` Cauchy covariant transform at the coset
`sl2ModSO2EquivAff (QuotientGroup.mk g)`. -/
theorem covariantTransformRep_sl2CauchyPlus_eq_affine
    (f : MeasureTheory.Lp ℂ 2 (volume : Measure ℝ)) (g : SL(2, ℝ)) :
    let z := g • UpperHalfPlane.I
    let k : SO2Subgroup := ⟨(sl2UpperTriangular z.im z.re z.im_pos)⁻¹ * g, by
      rw [mem_SO2Subgroup_iff_smul_I, mul_smul, ← toSL2R_eq_sl2UpperTriangular, inv_smul_eq_iff,
        UpperHalfPlane.toSL2R_smul_I]⟩
    covariantTransformRep sl2WeightOneRep sl2CauchyPlusFunctional f g =
      so2CharPlus k⁻¹ *
        covariantTransformRep (affineLpRep 2) (cauchyPlusFunctional 2 (by norm_num)) f
          (sl2ModSO2EquivAff (QuotientGroup.mk g)) := by
  intro z k
  rw [covariantTransformRep_sl2CauchyPlus_factors f g]
  congr 1
  simpa [sl2ModSO2EquivAff_apply_mk] using
    covariantTransformRep_sl2CauchyPlus_affToSL2 f (Aff.mkPair z.im z.re z.im_pos)

/-- For every `g : SL(2, ℝ)`, the weight-1 covariant transform with `sl2CauchyMinusFunctional`
equals the `SO(2)` character factor times the lower `Aff` Cauchy covariant transform at the coset
`sl2ModSO2EquivAff (QuotientGroup.mk g)`. -/
theorem covariantTransformRep_sl2CauchyMinus_eq_affine
    (f : MeasureTheory.Lp ℂ 2 (volume : Measure ℝ)) (g : SL(2, ℝ)) :
    let z := g • UpperHalfPlane.I
    let k : SO2Subgroup := ⟨(sl2UpperTriangular z.im z.re z.im_pos)⁻¹ * g, by
      rw [mem_SO2Subgroup_iff_smul_I, mul_smul, ← toSL2R_eq_sl2UpperTriangular, inv_smul_eq_iff,
        UpperHalfPlane.toSL2R_smul_I]⟩
    covariantTransformRep sl2WeightOneRep sl2CauchyMinusFunctional f g =
      so2CharMinus k⁻¹ *
        covariantTransformRep (affineLpRep 2) (cauchyMinusFunctional 2 (by norm_num)) f
          (sl2ModSO2EquivAff (QuotientGroup.mk g)) := by
  intro z k
  rw [covariantTransformRep_sl2CauchyMinus_factors f g]
  congr 1
  simpa [sl2ModSO2EquivAff_apply_mk] using
    covariantTransformRep_sl2CauchyMinus_affToSL2 f (Aff.mkPair z.im z.re z.im_pos)

/-! ### Non-Square-Integrability over `SL(2, ℝ)` in Iwasawa Haar Coordinates -/

section NonSquareIntegrable

private lemma lintegral_Ioi_eq_top_of_inv_le {δ c : ℝ} (hδ : 0 < δ) (hc : 0 < c)
    {F : ℝ → ℝ≥0∞} (hF : ∀ a ∈ Set.Ioc 0 δ, ENNReal.ofReal (c * a⁻¹) ≤ F a) :
    ∫⁻ a in Set.Ioi (0 : ℝ), F a = ∞ := by
  by_contra hlt_top
  have hfin : (∫⁻ a in Set.Ioc (0 : ℝ) δ, ENNReal.ofReal (c * a⁻¹)) < ∞ :=
    (setLIntegral_mono' measurableSet_Ioc hF).trans_lt
      ((lintegral_mono_set Set.Ioc_subset_Ioi_self).trans_lt (lt_top_iff_ne_top.mpr hlt_top))
  have hint_c : IntegrableOn (fun a : ℝ ↦ c * a⁻¹) (Set.Ioc 0 δ) volume := by
    refine ⟨(measurable_const.mul measurable_inv).aestronglyMeasurable,
      hasFiniteIntegral_iff_eNorm.mpr (lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioc
        fun a ha ↦ ?_) hfin)⟩
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (mul_nonneg hc.le (inv_nonneg.mpr ha.1.le))]
  have hint_inv : IntegrableOn (fun a : ℝ ↦ a⁻¹) (Set.Ioc 0 δ) volume := by
    change Integrable (fun a : ℝ ↦ a⁻¹) (volume.restrict (Set.Ioc 0 δ))
    simpa [hc.ne'] using hint_c.const_mul c⁻¹
  rcases intervalIntegrable_inv_iff.mp
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hδ.le).2 hint_inv) with h0 | hnot
  · exact hδ.ne h0
  · exact hnot Set.left_mem_uIcc

private lemma iwasawa_lintegrals_eq_top_of_sqrt_ge {a₀ b₁ b₂ θ₁ θ₂ d : ℝ}
    (ha₀ : 0 < a₀) (hb : b₁ < b₂) (hθ : θ₁ < θ₂)
    (hθ_sub : Set.Ioc θ₁ θ₂ ⊆ Set.Ioc (-Real.pi) Real.pi) (hd : 0 < d) (H : SL(2, ℝ) → ℂ)
    (hH : ∀ (a : ℝ) (ha : 0 < a), a ≤ a₀ → ∀ b ∈ Set.Icc b₁ b₂, ∀ θ ∈ Set.Ioc θ₁ θ₂,
      d * Real.sqrt a ≤ ‖H (sl2Iwasawa a b θ ha)‖) :
    (∫⁻ a in Set.Ioi (0 : ℝ), ∫⁻ b : ℝ, ∫⁻ θ in Set.Ioc (-Real.pi) Real.pi,
      (if ha : 0 < a then ‖H (sl2Iwasawa a b θ ha)‖ₑ ^ 2 * ENNReal.ofReal (a⁻¹ ^ 2)
        else 0)) = ∞ ∧
    (∫⁻ q : Aff, ∫⁻ θ in Set.Ioc (-Real.pi) Real.pi,
      ‖H (sl2Iwasawa q.a q.b θ q.a_pos)‖ₑ ^ 2 ∂volume ∂affHaar) = ∞ := by
  let c : ℝ := d ^ 2
  have hc : 0 < c := sq_pos_of_pos hd
  have hsq_ge : ∀ (a : ℝ) (ha : 0 < a), a ≤ a₀ → ∀ b ∈ Set.Icc b₁ b₂, ∀ θ ∈ Set.Ioc θ₁ θ₂,
      ENNReal.ofReal (c * a) ≤ ‖H (sl2Iwasawa a b θ ha)‖ₑ ^ 2 := fun a ha ha_le b hb_m θ hθ_m ↦ by
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    have hge := hH a ha ha_le b hb_m θ hθ_m
    have hsq : (d * Real.sqrt a) ^ 2 = c * a := by rw [mul_pow, Real.sq_sqrt ha.le]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [mul_nonneg hd.le (Real.sqrt_nonneg a)])
  have hc_vol : 0 < c * ((b₂ - b₁) * (θ₂ - θ₁)) :=
    mul_pos hc (mul_pos (sub_pos.mpr hb) (sub_pos.mpr hθ))
  refine ⟨lintegral_Ioi_eq_top_of_inv_le ha₀ hc_vol fun a ha ↦ ?_, ?_⟩
  · have ha_pos : 0 < a := ha.1
    have hinner : ∀ b ∈ Set.Icc b₁ b₂, ENNReal.ofReal (c * a⁻¹ * (θ₂ - θ₁)) ≤
        ∫⁻ θ in Set.Ioc (-Real.pi) Real.pi,
          (if ha' : 0 < a then ‖H (sl2Iwasawa a b θ ha')‖ₑ ^ 2 * ENNReal.ofReal (a⁻¹ ^ 2)
            else 0) := fun b hb_m ↦ by
      calc ENNReal.ofReal (c * a⁻¹ * (θ₂ - θ₁))
          = ∫⁻ _ in Set.Ioc θ₁ θ₂, ENNReal.ofReal (c * a⁻¹) := by
            rw [setLIntegral_const, Real.volume_Ioc,
              ENNReal.ofReal_mul (mul_nonneg hc.le (inv_nonneg.mpr ha_pos.le))]
        _ ≤ ∫⁻ θ in Set.Ioc (-Real.pi) Real.pi,
              (if ha' : 0 < a then ‖H (sl2Iwasawa a b θ ha')‖ₑ ^ 2 * ENNReal.ofReal (a⁻¹ ^ 2)
                else 0) := by
            refine (setLIntegral_mono' measurableSet_Ioc fun θ hθ_m ↦ ?_).trans
              (lintegral_mono_set hθ_sub)
            simp only [ha_pos, ↓reduceDIte]
            have h1 : ENNReal.ofReal (c * a) * ENNReal.ofReal (a⁻¹ ^ 2) ≤
                ‖H (sl2Iwasawa a b θ ha_pos)‖ₑ ^ 2 * ENNReal.ofReal (a⁻¹ ^ 2) :=
              mul_le_mul_of_nonneg_right (hsq_ge a ha_pos ha.2 b hb_m θ hθ_m) (by positivity)
            rw [← ENNReal.ofReal_mul (mul_nonneg hc.le ha_pos.le)] at h1
            exact (ENNReal.ofReal_le_ofReal (by field_simp [ha_pos.ne']; rfl)).trans h1
    calc ENNReal.ofReal (c * ((b₂ - b₁) * (θ₂ - θ₁)) * a⁻¹)
        = ∫⁻ _ in Set.Icc b₁ b₂, ENNReal.ofReal (c * a⁻¹ * (θ₂ - θ₁)) := by
          rw [setLIntegral_const, Real.volume_Icc,
            ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hc.le (inv_nonneg.mpr ha_pos.le))
              (sub_pos.mpr hθ).le)]
          congr 1; ring
      _ ≤ ∫⁻ b : ℝ, ∫⁻ θ in Set.Ioc (-Real.pi) Real.pi,
            (if ha' : 0 < a then ‖H (sl2Iwasawa a b θ ha')‖ₑ ^ 2 * ENNReal.ofReal (a⁻¹ ^ 2)
              else 0) := by
          conv_rhs => rw [← setLIntegral_univ]
          exact (setLIntegral_mono' measurableSet_Icc hinner).trans
            (lintegral_mono_set (Set.subset_univ _))
  · let S : Set Aff := {q : Aff | q.a ≤ a₀ ∧ q.b ∈ Set.Icc b₁ b₂}
    let Φ : Aff → ℝ≥0∞ := Set.indicator S (fun q ↦ ENNReal.ofReal (c * (θ₂ - θ₁) * q.a))
    have hΦ_meas : Measurable Φ :=
      (ENNReal.measurable_ofReal.comp (measurable_const.mul Aff.measurable_a)).indicator
        ((measurableSet_le Aff.measurable_a measurable_const).inter
          (Aff.measurable_b measurableSet_Icc))
    refine top_unique (le_trans ?_ (lintegral_mono (f := Φ) (g := fun q : Aff ↦
      ∫⁻ θ in Set.Ioc (-Real.pi) Real.pi, ‖H (sl2Iwasawa q.a q.b θ q.a_pos)‖ₑ ^ 2) fun q ↦ ?_))
    · rw [affHaar_lintegral_eq_prod hΦ_meas]
      refine (lintegral_Ioi_eq_top_of_inv_le ha₀ hc_vol fun a ha ↦ ?_).ge
      have ha_pos : 0 < a := ha.1
      calc ENNReal.ofReal (c * ((b₂ - b₁) * (θ₂ - θ₁)) * a⁻¹)
          = ∫⁻ _ in Set.Icc b₁ b₂, ENNReal.ofReal ((a ^ 2)⁻¹ * (c * (θ₂ - θ₁) * a)) := by
            rw [setLIntegral_const, Real.volume_Icc,
              ← ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr (sq_nonneg a))
                (mul_nonneg (mul_nonneg hc.le (sub_pos.mpr hθ).le) ha_pos.le))]
            congr 1; field_simp [ha_pos.ne']
        _ ≤ ∫⁻ b : ℝ, ENNReal.ofReal (a ^ 2)⁻¹ * (if ha' : 0 < a then Φ ⟨(a, b), ha'⟩ else 0) := by
            conv_rhs => rw [← setLIntegral_univ]
            refine (setLIntegral_mono' measurableSet_Icc fun b hb_m ↦ ?_).trans
              (lintegral_mono_set (Set.subset_univ _))
            have hmem : (⟨(a, b), ha_pos⟩ : Aff) ∈ S := ⟨ha.2, hb_m⟩
            simp [ha_pos, Φ, Set.indicator_of_mem hmem,
              ENNReal.ofReal_mul (inv_nonneg.mpr (sq_nonneg a))]
    · by_cases hq : q ∈ S
      · simp only [Φ, Set.indicator_of_mem hq]
        calc ENNReal.ofReal (c * (θ₂ - θ₁) * q.a)
            = ∫⁻ _ in Set.Ioc θ₁ θ₂, ENNReal.ofReal (c * q.a) := by
              rw [setLIntegral_const, Real.volume_Ioc,
                ← ENNReal.ofReal_mul (mul_nonneg hc.le q.a_pos.le)]
              congr 1; ring
          _ ≤ ∫⁻ θ in Set.Ioc (-Real.pi) Real.pi, ‖H (sl2Iwasawa q.a q.b θ q.a_pos)‖ₑ ^ 2 :=
              (setLIntegral_mono' measurableSet_Ioc fun θ hθ_m ↦
                hsq_ge q.a q.a_pos hq.1 q.b hq.2 θ hθ_m).trans (lintegral_mono_set hθ_sub)
      · simp [Φ, Set.indicator_of_notMem hq]

/-- Unit-norm indicator test vector `1_{[0, 1]} ∈ L²(ℝ)` witnessing non-square-integrability of
every `SL(2, ℝ)` principal-series representation. -/
def sl2PrincipalIndicatorVec : MeasureTheory.Lp ℂ 2 (volume : Measure ℝ) :=
  MemLp.toLp (Set.indicator (Set.Icc (0 : ℝ) 1) 1)
    (memLp_indicator_const 2 measurableSet_Icc.nullMeasurableSet (1 : ℂ)
      (Or.inr measure_Icc_lt_top.ne))

theorem sl2PrincipalIndicatorVec_ae :
    (sl2PrincipalIndicatorVec : ℝ → ℂ) =ᵐ[volume] Set.indicator (Set.Icc (0 : ℝ) 1) 1 :=
  MemLp.coeFn_toLp _

theorem sl2PrincipalIndicatorVec_ne_zero : sl2PrincipalIndicatorVec ≠ 0 := by
  intro h0
  have hae : Set.indicator (Set.Icc (0 : ℝ) 1) (1 : ℝ → ℂ) =ᵐ[volume] (0 : ℝ → ℂ) :=
    sl2PrincipalIndicatorVec_ae.symm.trans (by rw [h0]; exact Lp.coeFn_zero ℂ 2 volume)
  have hvol0 : volume (Set.Icc (0 : ℝ) 1) = 0 :=
    measure_mono_null (fun x hx ↦ by rw [Set.mem_ofPred_eq, Set.indicator_of_mem hx]; simp)
      (ae_iff.mp hae)
  rw [Real.volume_Icc] at hvol0
  norm_num at hvol0

private lemma sl2PrincipalSeriesRep_upperTriangular_inv_ae (odd : Bool) (ν a b : ℝ) (ha : 0 < a)
    (f : MeasureTheory.Lp ℂ 2 (volume : Measure ℝ)) :
    (sl2PrincipalSeriesRep odd ν (sl2UpperTriangular a b ha)⁻¹ f : ℝ → ℂ) =ᵐ[volume]
      fun x : ℝ ↦ (Real.sqrt a : ℂ) *
        Complex.exp (Complex.I * (ν : ℂ) * (Real.log (Real.sqrt a)⁻¹ : ℂ)) * f (a * x + b) := by
  filter_upwards [sl2PrincipalSeriesRep_ae odd ν (sl2UpperTriangular a b ha)⁻¹ f] with x hx
  rw [hx, sl2PrincipalSeriesAction_apply, inv_inv, sl2RealMoebius_upperTriangular a b ha x,
    sl2PrincipalSeriesFactor_def, sl2RealDenom_apply]
  simp only [sl2UpperTriangular_10, sl2UpperTriangular_11, zero_mul, zero_add]
  have hinv_pos : 0 < (Real.sqrt a)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr ha)
  have hsgn : (if odd then (Real.sign (Real.sqrt a)⁻¹ : ℂ) else 1) = 1 := by
    cases odd <;> simp [Real.sign_of_pos hinv_pos]
  rw [hsgn, abs_of_pos hinv_pos, inv_inv, one_mul]

private lemma cos_sin_small_angle {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1 / 10) :
    4 / 5 ≤ Real.cos θ ∧ Real.cos θ ≤ 1 ∧ 0 < Real.sin θ ∧ Real.sin θ ≤ θ := by
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith)
  have hsin_le : Real.sin θ ≤ θ := Real.sin_le hθ0.le
  have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  exact ⟨by nlinarith [Real.cos_sq' θ], Real.cos_le_one θ, hsin_pos, hsin_le⟩

private lemma sl2PrincipalAction_so2_indicator_eq_zero_of_notMem (odd : Bool) (ν : ℝ)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1 / 10) {x : ℝ} (hx : x ∉ Set.Icc (0 : ℝ) 2) :
    sl2PrincipalSeriesAction odd ν (so2Mat θ) (Set.indicator (Set.Icc (0 : ℝ) 1) 1) x = 0 := by
  obtain ⟨hcos_ge, hcos_le, hsin_pos, hsin_le⟩ := cos_sin_small_angle hθ0 hθ1
  rw [sl2PrincipalSeriesAction_apply, so2Mat_inv]
  set d := sl2RealDenom (so2Mat (-θ)) x
  have hd_eq : d = Real.sin θ * x + Real.cos θ := by
    simp [d, sl2RealDenom_apply, Real.sin_neg, Real.cos_neg]
  by_cases hd0 : d = 0
  · rw [sl2PrincipalSeriesFactor_def]
    change ((if odd then (Real.sign d : ℂ) else 1) * ((|d|⁻¹ : ℝ) : ℂ) *
      Complex.exp (Complex.I * (ν : ℂ) * (Real.log |d| : ℂ))) * _ = 0
    rw [hd0]; simp
  · refine mul_eq_zero_of_right _ (Set.indicator_of_notMem ?_ _)
    rintro ⟨hy0, hy1⟩
    have hy_eq : sl2RealMoebius (so2Mat (-θ)) x = (Real.cos θ * x - Real.sin θ) / d := by
      simp [sl2RealMoebius_apply, d, sl2RealDenom_apply, Real.sin_neg, Real.cos_neg,
        sub_eq_add_neg]
    rw [hy_eq] at hy0 hy1
    rcases lt_or_gt_of_ne hd0 with hd_neg | hd_pos
    · have hmul := (div_le_one_of_neg hd_neg).mp hy1
      rw [hd_eq] at hmul hd_neg; nlinarith
    · have hnum0 : 0 ≤ Real.cos θ * x - Real.sin θ := by
        have := mul_nonneg hy0 hd_pos.le
        rwa [div_mul_cancel₀ _ hd_pos.ne'] at this
      have hnum1 := (div_le_one hd_pos).mp hy1
      rw [hd_eq] at hnum1; exact hx ⟨by nlinarith, by nlinarith⟩

private lemma sl2PrincipalAction_so2_indicator_re_bounds (odd : Bool) (ν : ℝ)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1 / 10) (hθν : θ ≤ 1 / (4 * (|ν| + 1))) :
    (∀ x : ℝ, 0 ≤ (sl2PrincipalSeriesAction odd ν (so2Mat θ)
      (Set.indicator (Set.Icc (0 : ℝ) 1) 1) x).re) ∧
    (∀ x ∈ Set.Icc (1 / 2 : ℝ) 1, (1 / 4 : ℝ) ≤ (sl2PrincipalSeriesAction odd ν (so2Mat θ)
      (Set.indicator (Set.Icc (0 : ℝ) 1) 1) x).re) := by
  obtain ⟨hcos_ge, hcos_le, hsin_pos, hsin_le⟩ := cos_sin_small_angle hθ0 hθ1
  have h_on_Icc : ∀ x ∈ Set.Icc (0 : ℝ) 2,
      sl2PrincipalSeriesFactor odd ν (so2Mat (-θ)) x =
        (((Real.sin θ * x + Real.cos θ)⁻¹ : ℝ) : ℂ) *
          Complex.exp (((ν * Real.log (Real.sin θ * x + Real.cos θ) : ℝ) : ℂ) * Complex.I) ∧
      (1 / 4 : ℝ) ≤ ((Real.sin θ * x + Real.cos θ)⁻¹ : ℝ) *
        Real.cos (ν * Real.log (Real.sin θ * x + Real.cos θ)) := fun x ⟨hx0, hx2⟩ ↦ by
    set d := Real.sin θ * x + Real.cos θ
    have hd_ge : Real.cos θ ≤ d := by dsimp [d]; nlinarith
    have hd_pos : 0 < d := by linarith
    have hd_le2 : d ≤ 2 := by dsimp [d]; nlinarith
    have hfact : sl2PrincipalSeriesFactor odd ν (so2Mat (-θ)) x =
        ((d⁻¹ : ℝ) : ℂ) * Complex.exp (((ν * Real.log d : ℝ) : ℂ) * Complex.I) := by
      have hd_eq : sl2RealDenom (so2Mat (-θ)) x = d := by
        simp [d, sl2RealDenom_apply, Real.sin_neg, Real.cos_neg]
      rw [sl2PrincipalSeriesFactor_def, hd_eq, abs_of_pos hd_pos]
      have hsgn : (if odd then (Real.sign d : ℂ) else 1) = 1 := by
        cases odd <;> simp [Real.sign_of_pos hd_pos]
      rw [hsgn, one_mul]; congr 2; push_cast; ring
    have hlog_up : Real.log d ≤ 2 * θ :=
      (Real.log_le_log hd_pos ((by dsimp [d]; nlinarith : d ≤ 2 * θ + 1).trans
        (Real.add_one_le_exp (2 * θ)))).trans_eq (Real.log_exp (2 * θ))
    have hlog_low : -(2 * θ) ≤ Real.log d := by
      have hcos1 : 1 - θ ≤ Real.cos θ := by nlinarith [Real.cos_sq' θ, Real.sin_le hθ0.le]
      have hexp_le : Real.exp (-(2 * θ)) ≤ 1 - θ := by
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by linarith)]
        exact ((inv_le_iff_one_le_mul₀' (by linarith)).mpr (by nlinarith :
          1 ≤ (1 - θ) * (2 * θ + 1))).trans (Real.add_one_le_exp (2 * θ))
      exact (Real.log_exp (-(2 * θ))).symm.trans_le
        (Real.log_le_log (Real.exp_pos _) (hexp_le.trans (hcos1.trans hd_ge)))
    have habs_ang : |ν * Real.log d| ≤ 1 / 2 := by
      rw [abs_mul]
      have h1 := mul_le_mul_of_nonneg_left (abs_le.mpr ⟨hlog_low, hlog_up⟩) (abs_nonneg ν)
      have h2 := (le_div_iff₀' (by positivity : (0 : ℝ) < 4 * (|ν| + 1))).mp hθν
      nlinarith [abs_nonneg ν]
    have hcos_ang : 1 / 2 ≤ Real.cos (ν * Real.log d) := by
      set φ := ν * Real.log d
      have hφ := abs_le.mp habs_ang
      have hcos_pos : 0 < Real.cos φ :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
      have hsin_abs : |Real.sin φ| ≤ 1 / 2 := Real.abs_sin_le_abs.trans habs_ang
      have hsin_sq : Real.sin φ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
        rw [← sq_abs (Real.sin φ)]; nlinarith [abs_nonneg (Real.sin φ)]
      nlinarith [Real.cos_sq' φ]
    exact ⟨hfact, by nlinarith [one_div (2 : ℝ) ▸ inv_anti₀ hd_pos hd_le2]⟩
  refine ⟨fun x ↦ ?_, fun x hx ↦ ?_⟩
  · by_cases hx2 : x ∈ Set.Icc (0 : ℝ) 2
    · obtain ⟨hfact, hprod⟩ := h_on_Icc x hx2
      rw [sl2PrincipalSeriesAction_apply, so2Mat_inv, hfact]
      by_cases hy : sl2RealMoebius (so2Mat (-θ)) x ∈ Set.Icc (0 : ℝ) 1
      · rw [Set.indicator_of_mem hy, Pi.one_apply, mul_one, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re]
        linarith
      · rw [Set.indicator_of_notMem hy, mul_zero, Complex.zero_re]
    · rw [sl2PrincipalAction_so2_indicator_eq_zero_of_notMem odd ν hθ0 hθ1 hx2, Complex.zero_re]
  · obtain ⟨hfact, hprod⟩ := h_on_Icc x ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hy : sl2RealMoebius (so2Mat (-θ)) x ∈ Set.Icc (0 : ℝ) 1 := by
      simp only [sl2RealMoebius_apply, so2Mat_00, so2Mat_01, so2Mat_10, so2Mat_11, Real.sin_neg,
        Real.cos_neg, neg_neg, ← sub_eq_add_neg]
      have hd_pos : 0 < Real.sin θ * x + Real.cos θ := by nlinarith [hx.1]
      exact ⟨div_nonneg (by nlinarith [hx.1]) hd_pos.le,
        (div_le_one hd_pos).mpr (by nlinarith [hx.2])⟩
    rw [sl2PrincipalSeriesAction_apply, so2Mat_inv, hfact, Set.indicator_of_mem hy, Pi.one_apply,
      mul_one, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.exp_ofReal_mul_I_re]
    exact hprod

/-- Explicit lower bound `√a / 8` on the matrix coefficient of `sl2PrincipalIndicatorVec` under
`sl2PrincipalSeriesRep odd ν` near `a → 0⁺`. -/
theorem norm_inner_sl2PrincipalSeriesRep_indicatorVec_ge (odd : Bool) (ν : ℝ)
    {a b θ : ℝ} (ha : 0 < a) (ha_le : a ≤ 1 / 8) (hb : b ∈ Set.Icc (1 / 4 : ℝ) (1 / 2))
    (hθ : θ ∈ Set.Ioc 0 (min (1 / 10) (1 / (4 * (|ν| + 1))))) :
    Real.sqrt a / 8 ≤
      ‖⟪sl2PrincipalIndicatorVec,
        sl2PrincipalSeriesRep odd ν (sl2Iwasawa a b θ ha) sl2PrincipalIndicatorVec⟫_ℂ‖ := by
  have hθ0 : 0 < θ := hθ.1
  have hθ1 : θ ≤ 1 / 10 := hθ.2.trans (min_le_left _ _)
  have hθν : θ ≤ 1 / (4 * (|ν| + 1)) := hθ.2.trans (min_le_right _ _)
  let ind : ℝ → ℂ := Set.indicator (Set.Icc (0 : ℝ) 1) 1
  let Φ : ℝ → ℂ := sl2PrincipalSeriesAction odd ν (so2Mat θ) ind
  let c : ℂ := Complex.exp (Complex.I * (ν : ℂ) * (Real.log (Real.sqrt a)⁻¹ : ℂ))
  have hc_norm : ‖c‖ = 1 := by
    rw [show c = Complex.exp (((ν * Real.log (Real.sqrt a)⁻¹ : ℝ) : ℂ) * Complex.I) by
      dsimp [c]; congr 1; push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have hunit : ⟪sl2PrincipalIndicatorVec,
      sl2PrincipalSeriesRep odd ν (sl2Iwasawa a b θ ha) sl2PrincipalIndicatorVec⟫_ℂ =
      ⟪sl2PrincipalSeriesRep odd ν (sl2UpperTriangular a b ha)⁻¹ sl2PrincipalIndicatorVec,
        sl2PrincipalSeriesRep odd ν (so2Mat θ) sl2PrincipalIndicatorVec⟫_ℂ := by
    have hu := sl2PrincipalSeriesRep_inner odd ν (sl2UpperTriangular a b ha)⁻¹
      sl2PrincipalIndicatorVec
      (sl2PrincipalSeriesRep odd ν (sl2Iwasawa a b θ ha) sl2PrincipalIndicatorVec)
    rw [sl2Iwasawa_apply, ← mul_apply_eq_comp, ← map_mul, inv_mul_cancel_left] at hu
    rw [sl2Iwasawa_apply]
    exact hu.symm
  have hae_left : (sl2PrincipalSeriesRep odd ν (sl2UpperTriangular a b ha)⁻¹
      sl2PrincipalIndicatorVec : ℝ → ℂ) =ᵐ[volume]
      fun x : ℝ ↦ (Real.sqrt a : ℂ) * c * ind (a * x + b) := by
    have hqmp : QuasiMeasurePreserving (fun x : ℝ ↦ a * x + b) volume volume := by
      have heq : sl2RealMoebius (sl2UpperTriangular a b ha) = fun x : ℝ ↦ a * x + b :=
        funext (sl2RealMoebius_upperTriangular a b ha)
      exact heq ▸ quasiMeasurePreserving_sl2RealMoebius (sl2UpperTriangular a b ha)
    filter_upwards [sl2PrincipalSeriesRep_upperTriangular_inv_ae odd ν a b ha
        sl2PrincipalIndicatorVec,
      hqmp.ae_eq_comp sl2PrincipalIndicatorVec_ae] with x hx₁ hx₂
    exact hx₁.trans (by dsimp [Function.comp_apply] at hx₂; rw [hx₂])
  have hae_right :
      (sl2PrincipalSeriesRep odd ν (so2Mat θ) sl2PrincipalIndicatorVec : ℝ → ℂ) =ᵐ[volume] Φ := by
    filter_upwards [sl2PrincipalSeriesRep_ae odd ν (so2Mat θ) sl2PrincipalIndicatorVec,
      (quasiMeasurePreserving_sl2RealMoebius (so2Mat θ)⁻¹).ae_eq_comp
        sl2PrincipalIndicatorVec_ae] with x hx₁ hx₂
    dsimp only [Function.comp_apply] at hx₂
    rw [hx₁, sl2PrincipalSeriesAction_apply, hx₂]
    rfl
  have hint_Φ : Integrable Φ volume := by
    refine ((integrable_indicator_iff (s := Set.Icc (0 : ℝ) 2) measurableSet_Icc).mpr
      (integrableOn_Lp_of_measure_ne_top (s := Set.Icc (0 : ℝ) 2)
        (sl2PrincipalSeriesRep odd ν (so2Mat θ) sl2PrincipalIndicatorVec)
        fact_one_le_two_ennreal.elim measure_Icc_lt_top.ne)).congr ?_
    filter_upwards [hae_right] with x hx
    by_cases hx2 : x ∈ Set.Icc (0 : ℝ) 2
    · rw [Set.indicator_of_mem hx2, hx]
    · rw [Set.indicator_of_notMem hx2]
      exact (sl2PrincipalAction_so2_indicator_eq_zero_of_notMem odd ν hθ0 hθ1 hx2).symm
  have hinner_eq :
      ⟪sl2PrincipalSeriesRep odd ν (sl2UpperTriangular a b ha)⁻¹ sl2PrincipalIndicatorVec,
        sl2PrincipalSeriesRep odd ν (so2Mat θ) sl2PrincipalIndicatorVec⟫_ℂ =
      (Real.sqrt a : ℂ) * star c * ∫ x : ℝ, Φ x := by
    rw [L2.inner_def, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hae_left, hae_right] with x hx₁ hx₂
    rw [hx₁, hx₂, RCLike.inner_apply']
    by_cases hx_mem : x ∈ Set.Icc (0 : ℝ) 2
    · have hab : a * x + b ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by nlinarith [hx_mem.1, hb.1], by nlinarith [hx_mem.2, hb.2]⟩
      simp only [ind, Set.indicator_of_mem hab, Pi.one_apply, mul_one, RCLike.star_def, map_mul,
        Complex.conj_ofReal]
    · rw [show Φ x = 0 from
        sl2PrincipalAction_so2_indicator_eq_zero_of_notMem odd ν hθ0 hθ1 hx_mem,
        mul_zero, mul_zero]
  rw [hunit, hinner_eq, norm_mul, norm_mul, norm_star, hc_norm, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg a)]
  obtain ⟨hre_nn, hre_ge⟩ := sl2PrincipalAction_so2_indicator_re_bounds odd ν hθ0 hθ1 hθν
  let low : ℝ → ℝ := Set.indicator (Set.Icc (1 / 2 : ℝ) 1) (fun _ ↦ (1 / 4 : ℝ))
  have hlow_int : Integrable low volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const measure_Icc_lt_top.ne)
  have hmono : ∫ x : ℝ, low x ≤ ∫ x : ℝ, (Φ x).re := integral_mono hlow_int hint_Φ.re fun x ↦ by
    by_cases hx_m : x ∈ Set.Icc (1 / 2 : ℝ) 1
    · change Set.indicator _ _ x ≤ (Φ x).re
      rw [Set.indicator_of_mem hx_m]
      exact hre_ge x hx_m
    · change Set.indicator _ _ x ≤ (Φ x).re
      rw [Set.indicator_of_notMem hx_m]
      exact hre_nn x
  have hlow_val : ∫ x : ℝ, low x = 1 / 8 := by
    rw [integral_indicator measurableSet_Icc, setIntegral_const, Real.volume_real_Icc]; norm_num
  have hnorm_ge : (1 / 8 : ℝ) ≤ ‖∫ x : ℝ, Φ x‖ := by
    have hre_eq : (∫ x : ℝ, Φ x).re = ∫ x : ℝ, (Φ x).re := (integral_re hint_Φ).symm
    have hre : (1 / 8 : ℝ) ≤ (∫ x : ℝ, Φ x).re := by linarith
    exact hre.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  have := mul_le_mul_of_nonneg_left hnorm_ge (Real.sqrt_nonneg a)
  linarith

private lemma principalSeries_iwasawa_eq_top (odd : Bool) (ν : ℝ) :
    (∫⁻ a in Set.Ioi (0 : ℝ), ∫⁻ b : ℝ, ∫⁻ θ in Set.Ioc (-Real.pi) Real.pi,
      (if ha : 0 < a then
        ‖⟪sl2PrincipalIndicatorVec,
          sl2PrincipalSeriesRep odd ν (sl2Iwasawa a b θ ha) sl2PrincipalIndicatorVec⟫_ℂ‖ₑ ^ 2 *
          ENNReal.ofReal (a⁻¹ ^ 2)
      else 0)) = ∞ ∧
    (∫⁻ q : Aff, ∫⁻ θ in Set.Ioc (-Real.pi) Real.pi,
      ‖⟪sl2PrincipalIndicatorVec,
        sl2PrincipalSeriesRep odd ν (sl2Iwasawa q.a q.b θ q.a_pos)
          sl2PrincipalIndicatorVec⟫_ℂ‖ₑ ^ 2 ∂volume ∂affHaar) = ∞ := by
  let θ₀ : ℝ := min (1 / 10) (1 / (4 * (|ν| + 1)))
  have hθ_sub : Set.Ioc 0 θ₀ ⊆ Set.Ioc (-Real.pi) Real.pi := fun θ hθ ↦ by
    have hle : θ ≤ 1 / 10 := hθ.2.trans (min_le_left _ _)
    exact ⟨by linarith [hθ.1, Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
  refine iwasawa_lintegrals_eq_top_of_sqrt_ge (a₀ := 1 / 8) (b₁ := 1 / 4) (b₂ := 1 / 2)
    (θ₁ := 0) (θ₂ := θ₀) (d := 1 / 8) (by norm_num) (by norm_num)
    (lt_min (by norm_num) (by positivity)) hθ_sub (by norm_num)
    (fun g ↦ ⟪sl2PrincipalIndicatorVec,
      sl2PrincipalSeriesRep odd ν g sl2PrincipalIndicatorVec⟫_ℂ)
    fun a ha ha_le b hb θ hθ ↦ ?_
  simpa [div_eq_inv_mul] using
    norm_inner_sl2PrincipalSeriesRep_indicatorVec_ge odd ν ha ha_le hb hθ

/-- Non-square-integrability of every `SL(2, ℝ)` principal-series representation
`sl2PrincipalSeriesRep odd ν` with respect to the Iwasawa Haar measure `a⁻² da db dθ`. -/
theorem lintegral_sl2PrincipalSeriesRep_inner_sq_eq_top (odd : Bool) (ν : ℝ) :
    (∫⁻ a in Set.Ioi (0 : ℝ), ∫⁻ b : ℝ, ∫⁻ θ in Set.Ioc (-Real.pi) Real.pi,
      (if ha : 0 < a then
        ‖⟪sl2PrincipalIndicatorVec,
          sl2PrincipalSeriesRep odd ν (sl2Iwasawa a b θ ha) sl2PrincipalIndicatorVec⟫_ℂ‖ₑ ^ 2 *
          ENNReal.ofReal (a⁻¹ ^ 2)
      else 0)) = ∞ :=
  (principalSeries_iwasawa_eq_top odd ν).1

/-- `affHaar` formulation of non-square-integrability of `sl2PrincipalSeriesRep odd ν` over
`Aff × (-π, π]` for every `odd : Bool` and `ν : ℝ`. -/
theorem affHaar_lintegral_sl2PrincipalSeriesRep_inner_sq_eq_top (odd : Bool) (ν : ℝ) :
    (∫⁻ q : Aff, ∫⁻ θ in Set.Ioc (-Real.pi) Real.pi,
      ‖⟪sl2PrincipalIndicatorVec,
        sl2PrincipalSeriesRep odd ν (sl2Iwasawa q.a q.b θ q.a_pos)
          sl2PrincipalIndicatorVec⟫_ℂ‖ₑ ^ 2 ∂volume ∂affHaar) = ∞ :=
  (principalSeries_iwasawa_eq_top odd ν).2

/-- Canonical Hardy-space Cauchy vector `x ↦ (x + i)⁻¹ ∈ L²(ℝ)`, an `SO(2)` lowest-weight vector
of the mock discrete series `sl2WeightOneRep`. -/
def sl2HardyCauchyVec : MeasureTheory.Lp ℂ 2 (volume : Measure ℝ) :=
  (memLp_cauchyKernel (by norm_num : (1 : ℝ≥0∞) < 2) (z := -Complex.I) (by simp)).toLp
    (cauchyKernel (-Complex.I))

theorem sl2HardyCauchyVec_ae :
    (sl2HardyCauchyVec : ℝ → ℂ) =ᵐ[volume] fun x : ℝ ↦ ((x : ℂ) + Complex.I)⁻¹ := by
  filter_upwards [(memLp_cauchyKernel (by norm_num : (1 : ℝ≥0∞) < 2)
    (z := -Complex.I) (by simp)).coeFn_toLp] with x hx
  rw [sl2HardyCauchyVec]
  simpa [cauchyKernel_apply, sub_neg_eq_add] using hx

theorem sl2HardyCauchyVec_ne_zero : sl2HardyCauchyVec ≠ 0 := by
  intro h0
  have hae : (fun x : ℝ ↦ ((x : ℂ) + Complex.I)⁻¹) =ᵐ[volume] (0 : ℝ → ℂ) :=
    sl2HardyCauchyVec_ae.symm.trans (by rw [h0]; exact Lp.coeFn_zero ℂ 2 volume)
  have hvol0 : volume (Set.univ : Set ℝ) = 0 :=
    measure_mono_null (fun x _ ↦ inv_ne_zero (by
      simpa [sub_neg_eq_add] using cauchyKernel_ne_zero (z := -Complex.I) (by simp) x))
      (ae_iff.mp hae)
  simp at hvol0

/-- `sl2HardyCauchyVec` is an `SO(2)`-eigenvector of `sl2WeightOneRep` of weight `-1`. -/
theorem sl2WeightOneRep_so2Mat_hardyCauchyVec (θ : ℝ) :
    sl2WeightOneRep (so2Mat θ) sl2HardyCauchyVec =
      Complex.exp (-(θ : ℂ) * Complex.I) • sl2HardyCauchyVec := by
  apply Lp.ext
  filter_upwards [sl2WeightOneRep_ae (so2Mat θ) sl2HardyCauchyVec,
    (quasiMeasurePreserving_sl2RealMoebius (so2Mat θ)⁻¹).ae_eq_comp sl2HardyCauchyVec_ae,
    Lp.coeFn_smul (Complex.exp (-(θ : ℂ) * Complex.I)) sl2HardyCauchyVec, sl2HardyCauchyVec_ae,
    compl_mem_ae_iff.mpr (volume_sl2RealDenom_eq_zero (so2Mat θ)⁻¹)] with x hx₁ hx₂ hx₃ hx₄ hden
  dsimp only [Function.comp_apply] at hx₂
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq] at hden
  have hu : (sl2RealDenom (so2Mat θ)⁻¹ x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hden
  have hxI : (x : ℂ) + Complex.I ≠ 0 := by
    simpa [sub_neg_eq_add] using cauchyKernel_ne_zero (z := -Complex.I) (by simp) x
  rw [hx₁, sl2WeightOneAction, hx₂, hx₃, Pi.smul_apply, hx₄, smul_eq_mul,
    sl2RealMoebius_so2Mat_inv_add_I θ x hden,
    show Complex.exp (-(θ : ℂ) * Complex.I) = (Complex.exp ((θ : ℂ) * Complex.I))⁻¹ by
      rw [← Complex.exp_neg]; congr 1; ring]
  field_simp [hu, hxI, Complex.exp_ne_zero]

/-- Explicit lower bound `(π / 3) * √a` on the `sl2WeightOneRep` matrix coefficient of
`sl2HardyCauchyVec` (`(x + i)⁻¹`) for `a ∈ (0, 1]`, `b ∈ [0, 1]`, and all `θ ∈ ℝ`. -/
theorem norm_inner_sl2WeightOneRep_hardyCauchyVec_ge {a b : ℝ} (θ : ℝ) (ha : 0 < a)
    (ha_le : a ≤ 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    Real.pi / 3 * Real.sqrt a ≤
      ‖⟪sl2HardyCauchyVec, sl2WeightOneRep (sl2Iwasawa a b θ ha) sl2HardyCauchyVec⟫_ℂ‖ := by
  let q : Aff := Aff.mkPair a b ha
  have hpi_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hso2 : ‖⟪sl2HardyCauchyVec, sl2WeightOneRep (sl2Iwasawa a b θ ha) sl2HardyCauchyVec⟫_ℂ‖ =
      ‖⟪sl2HardyCauchyVec, sl2WeightOneRep (sl2UpperTriangular a b ha)⁻¹ sl2HardyCauchyVec⟫_ℂ‖ := by
    rw [sl2Iwasawa_apply, map_mul, mul_apply_eq_comp,
      sl2WeightOneRep_so2Mat_hardyCauchyVec, map_smul, inner_smul_right, norm_mul,
      show -(θ : ℂ) * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul]
    have hunit := sl2WeightOneRep_inner (sl2UpperTriangular a b ha)⁻¹ sl2HardyCauchyVec
      (sl2WeightOneRep (sl2UpperTriangular a b ha) sl2HardyCauchyVec)
    rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self] at hunit
    rw [← hunit, norm_inner_symm]
  have hval : ⟪sl2HardyCauchyVec,
      sl2WeightOneRep (sl2UpperTriangular a b ha)⁻¹ sl2HardyCauchyVec⟫_ℂ =
      (Real.sqrt a : ℂ) *
        ∫ y : ℝ, ((y : ℂ) - (b + a * Complex.I))⁻¹ * ((y : ℂ) + Complex.I)⁻¹ := by
    have hpair : ∀ h : MeasureTheory.Lp ℂ 2 (volume : Measure ℝ),
        ⟪sl2HardyCauchyVec, h⟫_ℂ =
          (2 * Real.pi * Complex.I) * cauchyPlusFunctional 2 (by norm_num) h := fun h ↦ by
      rw [L2.inner_def, cauchyPlusFunctional_apply, ← mul_assoc, mul_inv_cancel₀ hpi_ne, one_mul]
      refine integral_congr_ae ?_
      filter_upwards [sl2HardyCauchyVec_ae] with x hx
      rw [RCLike.inner_apply', hx, map_inv₀, map_add, Complex.conj_ofReal, Complex.conj_I]; ring
    rw [hpair]
    change (2 * Real.pi * Complex.I) * cauchyPlusFunctional 2 (by norm_num)
      (sl2WeightOneRep (sl2UpperTriangular q.a q.b q.a_pos)⁻¹ sl2HardyCauchyVec) = _
    rw [sl2WeightOneRep_upperTriangular_inv_eq_affineLpRep sl2HardyCauchyVec q,
      ← covariantTransformRep_apply (affineLpRep 2) (cauchyPlusFunctional 2 (by norm_num))
        sl2HardyCauchyVec q,
      covariantTransformRep_cauchyPlus (by norm_num) _ q,
      cauchyIntegral_def, Aff.smul_upperHalfPlane_I]
    have hq_sqrt : ((q.a ^ (1 / (2 : ℝ≥0∞).toReal) : ℝ) : ℂ) = (Real.sqrt a : ℂ) := by
      simp [q, Real.sqrt_eq_rpow]
    have hae_int : (∫ y : ℝ, ((y : ℂ) - (q.b + q.a * Complex.I))⁻¹ *
        (sl2HardyCauchyVec : ℝ → ℂ) y) =
        ∫ y : ℝ, ((y : ℂ) - (b + a * Complex.I))⁻¹ * ((y : ℂ) + Complex.I)⁻¹ :=
      integral_congr_ae (by filter_upwards [sl2HardyCauchyVec_ae] with y hy; simp [q, hy])
    rw [hq_sqrt, hae_int]; field_simp [hpi_ne]
  rw [hso2, hval, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg a)]
  set z : ℂ := (b : ℂ) + (a : ℂ) * Complex.I
  have hz_im : z.im ≠ 0 := by simp [z, ha.ne']
  have hint_prod : Integrable (fun y : ℝ ↦ ((y : ℂ) - z)⁻¹ * ((y : ℂ) + Complex.I)⁻¹) volume :=
    (cauchyKernel_integrable_mul_lp (p := 2) (by norm_num) sl2HardyCauchyVec (z := z) hz_im).congr
      (by filter_upwards [sl2HardyCauchyVec_ae] with y hy; rw [hy])
  have hpfrac : ∀ y : ℝ, (z + Complex.I) * (((y : ℂ) - z)⁻¹ * ((y : ℂ) + Complex.I)⁻¹) =
      ((y : ℂ) - z)⁻¹ - ((y : ℂ) + Complex.I)⁻¹ := fun y ↦ by
    have hyz : (y : ℂ) - z ≠ 0 := cauchyKernel_ne_zero hz_im y
    have hyI : (y : ℂ) + Complex.I ≠ 0 := by
      simpa [sub_neg_eq_add] using cauchyKernel_ne_zero (z := -Complex.I) (by simp) y
    field_simp [hyz, hyI]; ring
  let W : ℂ := ∫ y : ℝ, (((y : ℂ) - z)⁻¹ - ((y : ℂ) + Complex.I)⁻¹)
  have hW_eq : W = (z + Complex.I) * ∫ y : ℝ, ((y : ℂ) - z)⁻¹ * ((y : ℂ) + Complex.I)⁻¹ := by
    dsimp only [W]; simp_rw [← hpfrac]; exact integral_const_mul (z + Complex.I) _
  have hint_diff : Integrable (fun y : ℝ ↦ ((y : ℂ) - z)⁻¹ - ((y : ℂ) + Complex.I)⁻¹) volume := by
    simp_rw [← hpfrac]; exact hint_prod.const_mul (z + Complex.I)
  have hW_im_ge : Real.pi ≤ W.im := by
    have hW_im : W.im = ∫ y : ℝ, (((y : ℂ) - z)⁻¹ - ((y : ℂ) + Complex.I)⁻¹).im :=
      (integral_im hint_diff).symm
    rw [hW_im, ← integral_univ_inv_one_add_sq]
    refine integral_mono integrable_inv_one_add_sq hint_diff.im fun y ↦ ?_
    have h2 : Complex.normSq ((y : ℂ) + Complex.I) = 1 + y ^ 2 := by
      rw [Complex.normSq_apply]; simp; ring
    have hzim : z.im = a := by simp [z]
    simp only [Complex.sub_im, Complex.inv_im, Complex.ofReal_im, Complex.add_im, Complex.I_im,
      hzim, h2, zero_sub, zero_add, neg_neg]
    have hpos : 0 ≤ a / Complex.normSq ((y : ℂ) - z) := div_nonneg ha.le (Complex.normSq_nonneg _)
    linarith [show -1 / (1 + y ^ 2) = -(1 + y ^ 2)⁻¹ by ring]
  have hW_norm : Real.pi ≤ ‖W‖ :=
    hW_im_ge.trans ((le_abs_self _).trans (Complex.abs_im_le_norm W))
  have hzI_norm : ‖z + Complex.I‖ ≤ 3 := by
    rw [show z + Complex.I = (b : ℂ) + ((a + 1 : ℝ) : ℂ) * Complex.I by dsimp [z]; push_cast; ring]
    refine (norm_add_le _ _).trans ?_
    simp only [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, mul_one,
      abs_of_nonneg hb.1, abs_of_nonneg (by linarith : (0 : ℝ) ≤ a + 1)]
    linarith [hb.2]
  have hprod_norm : Real.pi / 3 ≤
      ‖∫ y : ℝ, ((y : ℂ) - (b + a * Complex.I))⁻¹ * ((y : ℂ) + Complex.I)⁻¹‖ := by
    rw [hW_eq, norm_mul] at hW_norm
    have hle3 := hW_norm.trans (mul_le_mul_of_nonneg_right hzI_norm (norm_nonneg _))
    dsimp [z] at hle3; linarith
  have := mul_le_mul_of_nonneg_left hprod_norm (Real.sqrt_nonneg a)
  linarith

private lemma hardyCauchyVec_iwasawa_eq_top :
    (∫⁻ a in Set.Ioi (0 : ℝ), ∫⁻ b : ℝ, ∫⁻ θ in Set.Ioc (-Real.pi) Real.pi,
      (if ha : 0 < a then
        ‖⟪sl2HardyCauchyVec, sl2WeightOneRep (sl2Iwasawa a b θ ha) sl2HardyCauchyVec⟫_ℂ‖ₑ ^ 2 *
          ENNReal.ofReal (a⁻¹ ^ 2)
      else 0)) = ∞ ∧
    (∫⁻ q : Aff, ∫⁻ θ in Set.Ioc (-Real.pi) Real.pi,
      ‖⟪sl2HardyCauchyVec,
        sl2WeightOneRep (sl2Iwasawa q.a q.b θ q.a_pos) sl2HardyCauchyVec⟫_ℂ‖ₑ ^ 2
        ∂volume ∂affHaar) = ∞ :=
  iwasawa_lintegrals_eq_top_of_sqrt_ge (a₀ := 1) (b₁ := 0) (b₂ := 1) (θ₁ := -Real.pi)
    (θ₂ := Real.pi) (d := Real.pi / 3) zero_lt_one zero_lt_one (by linarith [Real.pi_pos])
    Subset.rfl (div_pos Real.pi_pos (by norm_num))
    (fun g ↦ ⟪sl2HardyCauchyVec, sl2WeightOneRep g sl2HardyCauchyVec⟫_ℂ)
    fun a ha ha_le b hb θ _ ↦ norm_inner_sl2WeightOneRep_hardyCauchyVec_ge θ ha ha_le hb

/-- Non-square-integrability of `sl2WeightOneRep` on the canonical Hardy Cauchy vector
`sl2HardyCauchyVec` (`(x + i)⁻¹`) with respect to the Iwasawa Haar measure `a⁻² da db dθ`. -/
theorem lintegral_sl2WeightOneRep_hardyCauchyVec_inner_sq_eq_top :
    (∫⁻ a in Set.Ioi (0 : ℝ), ∫⁻ b : ℝ, ∫⁻ θ in Set.Ioc (-Real.pi) Real.pi,
      (if ha : 0 < a then
        ‖⟪sl2HardyCauchyVec, sl2WeightOneRep (sl2Iwasawa a b θ ha) sl2HardyCauchyVec⟫_ℂ‖ₑ ^ 2 *
          ENNReal.ofReal (a⁻¹ ^ 2)
      else 0)) = ∞ :=
  hardyCauchyVec_iwasawa_eq_top.1

/-- `affHaar` formulation of non-square-integrability of `sl2WeightOneRep` on the Hardy Cauchy
vector `sl2HardyCauchyVec` (`(x + i)⁻¹`). -/
theorem affHaar_lintegral_sl2WeightOneRep_hardyCauchyVec_inner_sq_eq_top :
    (∫⁻ q : Aff, ∫⁻ θ in Set.Ioc (-Real.pi) Real.pi,
      ‖⟪sl2HardyCauchyVec,
        sl2WeightOneRep (sl2Iwasawa q.a q.b θ q.a_pos) sl2HardyCauchyVec⟫_ℂ‖ₑ ^ 2
        ∂volume ∂affHaar) = ∞ :=
  hardyCauchyVec_iwasawa_eq_top.2

end NonSquareIntegrable

end Papers.arxiv_1011_3947
