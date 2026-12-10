module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vladimir V. Kisil, "Covariant Transform", arXiv:1011.3947v2, https://arxiv.org/abs/1011.3947v2
(published in J. Phys.: Conf. Ser. 284 (2011), 012038, DOI: 10.1088/1742-6596/284/1/012038).
Original paper copyright (c) 2010 Vladimir V. Kisil, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties
(see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Papers.arxiv_1011_3947.AffineHardySplitting
public import Papers.arxiv_1011_3947.OperatorExamples

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp

/-!
# Non-Admissibility, Cauchy–Riemann PDE on `UpperHalfPlane`, and Affine Hardy Pairing

This module formalizes the remaining affine-group applications from Vladimir V. Kisil,
*Covariant Transform* (`arXiv:1011.3947v2`):

* Non-admissibility of the Cauchy mother wavelets `(x ± i)⁻¹`, `(2π i (x + i))⁻¹`, and the
  Gaussian `e^{-x²}` (and `(√π)⁻¹ e^{-x²}`) in `L²(ℝ)` (Example 7,
  `covariant-transfrom.tex:265-270`, `288-289`, and Example 31, `covariant-transfrom.tex:896-898`),
  together with the explicit Fourier-support identification `cauchyMinusWavelet ∈ H²₊` and
  `cauchyPlusWavelet ∈ H²₋`.
* Example 25 (Part 2, `covariant-transfrom.tex:643-648`): the Cauchy–Riemann equation
  `(L_A - i L_N)(a⁻¹ 𝒲₁(F_+) f) = 0` on `UpperHalfPlane` (and the raw `p = 1` eigenvalue law
  `(L_A - i L_N)(𝒲₁(F_+) f) = 𝒲₁(F_+) f`, plus the lower half-plane companion for `F_-`).
* Example 31 (Eq. (15), `covariant-transfrom.tex:865-900`): the `Aff` Hardy boundary pairing
  `lim_{a→0⁺} ∫_ℝ f₁(a, b) star(f₂(a, b)) db`, its left-translation invariance, exact
  `a₀`-dilation scaling, full `Aff`-invariance under `a^{-1/2}` normalization (equivalently
  `affWeightedHardyPairing`), genuine single-mother-wavelet Hardy resolutions of the identity for
  the non-admissible Gaussian `e^{-x²}` on all of `L²(ℝ)` and the single Cauchy wavelet
  `(2π i (x + i))⁻¹` on `H²₊(ℝ)`, and weak-inverse covariant transform reconstruction.

## Main declarations

* `IsAffAdmissible`, `cauchyMinusWavelet`, `cauchyPlusWavelet`, `cauchyMotherWavelet`,
  `gaussianWavelet`, `normalizedGaussianWavelet`, `not_isAffAdmissible_*`,
  `cauchyMinusWavelet_mem_hardyPlusSubspace`, `cauchyPlusWavelet_mem_hardyMinusSubspace`.
* `hasDerivAt_cauchyIntegral`, `cauchyRiemann_covariantTransformRep_cauchyPlus_one`,
  `eigenEquation_covariantTransformRep_cauchyPlus_one`,
  `cauchyRiemann_covariantTransformRep_cauchyMinus_one`: Cauchy–Riemann PDE on `UpperHalfPlane`.
* `affHardySliceFn`, `HasAffHardyPairing`, `affHardyPairing`, `affWeightedHardyPairing`,
  `affHardyL2Domain`, `isLeftInvariantPairing_affWeightedHardyPairing`,
  `hasAffHardyPairing_gaussianMotherWavelet`, `gaussianMotherWavelet_hardyResolution`,
  `hasAffHardyPairing_cauchyMotherWavelet`, `hasAffHardyPairing_cauchyMotherWavelet_hardyPlus`,
  `HasAffHardyWeakInverse`, `affHardyWeakInverse`, `affHardyWeakInverse_intertwines`,
  `affHardyWeakInverse_normalizedGaussianWavelet`, `affHardyWeakInverse_cauchyMotherWavelet`.
-/

public section

namespace Papers.arxiv_1011_3947

open MeasureTheory Complex Filter Topology
open scoped ENNReal ComplexConjugate InnerProductSpace FourierTransform SchwartzMap

/-! ### Non-Admissibility of `(x ± i)⁻¹` and `exp(-x²)` -/

section NonAdmissibility

/-- The affine wavelet admissibility condition on `L²(ℝ)`:
`∫_ℝ |𝓕 ψ ξ|² / |ξ| dξ < ∞` (formalized as Lebesgue integrability of `ξ ↦ ‖𝓕 ψ ξ‖² / |ξ|`). -/
def IsAffAdmissible (ψ : Lp ℂ 2 (volume : Measure ℝ)) : Prop :=
  Integrable (fun ξ : ℝ ↦ ‖((𝓕 ψ : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ‖ ^ 2 / |ξ|)
    (volume : Measure ℝ)

theorem isAffAdmissible_def (ψ : Lp ℂ 2 (volume : Measure ℝ)) :
    IsAffAdmissible ψ ↔
      Integrable (fun ξ : ℝ ↦ ‖((𝓕 ψ : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ‖ ^ 2 / |ξ|)
        (volume : Measure ℝ) :=
  Iff.rfl

private lemma coeFn_fourierInv_toLp_of_integrable {g : ℝ → ℂ}
    (hg : Integrable g (volume : Measure ℝ)) (hg₂ : MemLp g 2 (volume : Measure ℝ)) :
    ((𝓕⁻ (hg₂.toLp g) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume] 𝓕⁻ g := by
  have hcont : Continuous (𝓕⁻ g) := by
    change Continuous (VectorFourier.fourierIntegral Real.fourierChar volume (-(innerₗ ℝ)) g)
    exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (by simp only [LinearMap.neg_apply, innerₗ_apply_apply]; fun_prop) hg
  refine Lp.ae_eq_of_toTemperedDistribution_apply_eq _ hcont.locallyIntegrable fun φ ↦ ?_
  rw [← Lp.fourierInv_toTemperedDistribution_eq]
  exact Lp.fourierInv_toTemperedDistribution_apply (hg₂.toLp g) hg hg₂.coeFn_toLp φ

private lemma coeFn_fourier_toLp_of_integrable {g : ℝ → ℂ}
    (hg : Integrable g (volume : Measure ℝ)) (hg₂ : MemLp g 2 (volume : Measure ℝ)) :
    ((𝓕 (hg₂.toLp g) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume] 𝓕 g := by
  have hcont : Continuous (𝓕 g) := by
    change Continuous (VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ ℝ) g)
    exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (by simp only [innerₗ_apply_apply]; fun_prop) hg
  refine Lp.ae_eq_of_toTemperedDistribution_apply_eq _ hcont.locallyIntegrable fun φ ↦ ?_
  rw [← Lp.fourier_toTemperedDistribution_eq]
  exact Lp.fourier_toTemperedDistribution_apply (hg₂.toLp g) hg hg₂.coeFn_toLp φ

private lemma not_integrable_const_mul_inv_Ioc {c : ℝ} (hc : 0 < c)
    {F : ℝ → ℝ} (hF : ∀ ξ ∈ Set.Ioc (0 : ℝ) 1, c * ξ⁻¹ ≤ F ξ)
    (hInt : Integrable F (volume : Measure ℝ)) : False := by
  have hIoc : IntegrableOn (fun ξ : ℝ ↦ c * ξ⁻¹) (Set.Ioc 0 1) volume := by
    refine hInt.integrableOn.mono' ((measurable_const.mul measurable_inv).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with ξ hξ
    rw [Real.norm_of_nonneg (mul_nonneg hc.le (inv_nonneg.mpr hξ.1.le))]; exact hF ξ hξ
  have hinv : IntegrableOn (fun ξ : ℝ ↦ ξ⁻¹) (Set.Ioc 0 1) volume := by
    change Integrable (fun ξ : ℝ ↦ ξ⁻¹) (volume.restrict (Set.Ioc 0 1))
    simpa [hc.ne'] using hIoc.const_mul c⁻¹
  have hint := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 hinv
  rw [intervalIntegrable_inv_iff] at hint
  exact hint.elim zero_ne_one (fun hnot ↦ hnot Set.left_mem_uIcc)

/-- The Cauchy mother wavelet `cauchyMinusWavelet(x) = (x + i)⁻¹` in `L²(ℝ)`. -/
noncomputable def cauchyMinusWavelet : Lp ℂ 2 (volume : Measure ℝ) :=
  (memLp_cauchyKernel (by norm_num : (1 : ℝ≥0∞) < 2) (z := -I) (by simp)).toLp (cauchyKernel (-I))

theorem cauchyMinusWavelet_def :
    cauchyMinusWavelet =
      (memLp_cauchyKernel (by norm_num : (1 : ℝ≥0∞) < 2) (z := -I) (by simp)).toLp
        (cauchyKernel (-I)) := by rfl

/-- The Cauchy mother wavelet `cauchyPlusWavelet(x) = (x - i)⁻¹` in `L²(ℝ)`. -/
noncomputable def cauchyPlusWavelet : Lp ℂ 2 (volume : Measure ℝ) :=
  (memLp_cauchyKernel (by norm_num : (1 : ℝ≥0∞) < 2) (z := I) (by simp)).toLp (cauchyKernel I)

theorem cauchyPlusWavelet_def :
    cauchyPlusWavelet =
      (memLp_cauchyKernel (by norm_num : (1 : ℝ≥0∞) < 2) (z := I) (by simp)).toLp
        (cauchyKernel I) := by rfl

private lemma memLp_two_of_integrable_norm_sq {g : ℝ → ℂ}
    (hgm : AEStronglyMeasurable g (volume : Measure ℝ))
    (h1 : Integrable (fun x : ℝ ↦ ‖g x‖ ^ (2 : ℝ)) (volume : Measure ℝ)) :
    MemLp g 2 (volume : Measure ℝ) := by
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top hgm,
    ENNReal.toReal_ofNat]
  refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) (ne_of_lt ?_)
  have heq : (fun x : ℝ ↦ ‖g x‖ₑ ^ (2 : ℝ)) = fun x : ℝ ↦ ENNReal.ofReal (‖g x‖ ^ (2 : ℝ)) := by
    ext x; rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
  rw [heq, ← ofReal_integral_eq_lintegral_ofReal h1
    (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
  exact ENNReal.ofReal_lt_top

theorem memLp_gaussianFun :
    MemLp (fun x : ℝ ↦ cexp (-(x : ℂ) ^ 2)) 2 (volume : Measure ℝ) := by
  refine memLp_two_of_integrable_norm_sq (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  have heq : (fun x : ℝ ↦ ‖cexp (-(x : ℂ) ^ 2)‖ ^ (2 : ℝ)) = fun x ↦ Real.exp (-2 * x ^ 2) := by
    ext x
    rw [Complex.norm_exp, show (-(x : ℂ) ^ 2).re = -x ^ 2 by simp [sq], ← Real.rpow_natCast,
      ← Real.exp_mul]; norm_num; ring_nf
  rw [heq]
  simpa [neg_mul] using integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 2)

/-- The Gaussian mother wavelet `gaussianWavelet(x) = exp(-x²)` in `L²(ℝ)`. -/
noncomputable def gaussianWavelet : Lp ℂ 2 (volume : Measure ℝ) :=
  memLp_gaussianFun.toLp (fun x : ℝ ↦ cexp (-(x : ℂ) ^ 2))

theorem gaussianWavelet_def :
    gaussianWavelet = memLp_gaussianFun.toLp (fun x : ℝ ↦ cexp (-(x : ℂ) ^ 2)) := by rfl

/-- Frequency profile of `(x + i)⁻¹`: `-2π i e^{-2π ξ}` on `(0, ∞)`. -/
noncomputable def cauchyMinusSpec (ξ : ℝ) : ℂ :=
  (Set.Ioi (0 : ℝ)).indicator (fun t : ℝ ↦ (-2 * Real.pi * I) * cexp (-2 * Real.pi * t)) ξ

@[simp, grind =]
theorem cauchyMinusSpec_apply (ξ : ℝ) :
    cauchyMinusSpec ξ =
      (Set.Ioi (0 : ℝ)).indicator (fun t : ℝ ↦ (-2 * Real.pi * I) * cexp (-2 * Real.pi * t)) ξ :=
  by rfl

/-- Frequency profile of `(x - i)⁻¹`: `2π i e^{2π ξ}` on `(-∞, 0)`. -/
noncomputable def cauchyPlusSpec (ξ : ℝ) : ℂ :=
  (Set.Iio (0 : ℝ)).indicator (fun t : ℝ ↦ (2 * Real.pi * I) * cexp (2 * Real.pi * t)) ξ

private lemma cauchyPlusSpec_eq_neg (ξ : ℝ) : cauchyPlusSpec ξ = -cauchyMinusSpec (-ξ) := by
  rw [cauchyPlusSpec, cauchyMinusSpec]
  by_cases hξ : ξ < 0
  · rw [Set.indicator_of_mem hξ, Set.indicator_of_mem (neg_pos.mpr hξ)]; push_cast; ring_nf
  · rw [Set.indicator_of_notMem hξ, Set.indicator_of_notMem (mt neg_pos.mp hξ), neg_zero]

private lemma integrable_cauchyMinusSpec : Integrable cauchyMinusSpec (volume : Measure ℝ) :=
  (integrable_indicator_iff measurableSet_Ioi).2 <|
    (integrableOn_exp_mul_complex_Ioi (a := (-2 * Real.pi : ℂ))
      (by simpa using mul_pos two_pos Real.pi_pos) 0).const_mul _

private lemma memLp_cauchyMinusSpec : MemLp cauchyMinusSpec 2 (volume : Measure ℝ) := by
  refine memLp_two_of_integrable_norm_sq integrable_cauchyMinusSpec.aestronglyMeasurable ?_
  have heq : (fun ξ : ℝ ↦ ‖cauchyMinusSpec ξ‖ ^ (2 : ℝ)) =
      (Set.Ioi (0 : ℝ)).indicator
        (fun ξ : ℝ ↦ (2 * Real.pi) ^ 2 * Real.exp (-4 * Real.pi * ξ)) := by
    ext ξ; by_cases hξ : 0 < ξ
    · rw [cauchyMinusSpec, Set.indicator_of_mem hξ, Set.indicator_of_mem hξ, norm_mul,
        show ‖(-2 * (Real.pi : ℂ) * I)‖ = 2 * Real.pi by simp [abs_of_pos Real.pi_pos],
        Complex.norm_exp, show (-2 * (Real.pi : ℂ) * ξ).re = -2 * Real.pi * ξ by simp,
        Real.rpow_two, mul_pow, ← Real.exp_nat_mul]; congr 2; ring
    · simp [cauchyMinusSpec, hξ]
  rw [heq]
  exact (integrable_indicator_iff measurableSet_Ioi).2 <|
    (integrableOn_exp_mul_Ioi (a := -4 * Real.pi) (by linarith [Real.pi_pos]) 0).const_mul _

private lemma integrable_cauchyPlusSpec : Integrable cauchyPlusSpec (volume : Measure ℝ) :=
  integrable_cauchyMinusSpec.comp_neg.neg.congr
    (Eventually.of_forall fun ξ ↦ (cauchyPlusSpec_eq_neg ξ).symm)

private lemma memLp_cauchyPlusSpec : MemLp cauchyPlusSpec 2 (volume : Measure ℝ) :=
  ((memLp_cauchyMinusSpec.comp_measurePreserving
    (Measure.measurePreserving_neg volume)).neg).ae_eq
    (Eventually.of_forall fun ξ ↦ (cauchyPlusSpec_eq_neg ξ).symm)

private lemma fourierInv_cauchyMinusSpec (x : ℝ) :
    𝓕⁻ cauchyMinusSpec x = cauchyKernel (-I) x := by
  rw [Real.fourierInv_eq']
  have heq : (fun ξ : ℝ ↦ cexp ((2 * Real.pi * ⟪ξ, x⟫_ℝ : ℝ) * I) • cauchyMinusSpec ξ) =
      (Set.Ioi 0).indicator
        (fun ξ : ℝ ↦ (-2 * Real.pi * I) * cexp ((-2 * Real.pi * (1 - I * x)) * ξ)) := by
    ext ξ; rw [RCLike.inner_apply, conj_trivial, smul_eq_mul, cauchyMinusSpec]
    by_cases hξ : 0 < ξ
    · rw [Set.indicator_of_mem hξ, Set.indicator_of_mem hξ, ← mul_left_comm, ← Complex.exp_add]
      congr 2; push_cast; ring
    · simp [hξ]
  have ha : ((-2 * Real.pi * (1 - I * (x : ℂ)) : ℂ)).re < 0 := by
    rw [show (-2 * (Real.pi : ℂ) * (1 - I * (x : ℂ))).re = -2 * Real.pi by simp]
    linarith [Real.pi_pos]
  rw [heq, integral_indicator measurableSet_Ioi, integral_const_mul,
    integral_exp_mul_complex_Ioi ha 0, show (-2 * (Real.pi : ℂ) * (1 - I * (x : ℂ))) *
      ((0 : ℝ) : ℂ) = 0 by simp, Complex.exp_zero, cauchyKernel_apply, sub_neg_eq_add]
  have hne : (x : ℂ) + I ≠ 0 := by
    simpa [sub_neg_eq_add] using cauchyKernel_ne_zero (z := -I) (by simp) x
  have ha0 : (-2 * (Real.pi : ℂ) * (1 - I * (x : ℂ))) ≠ 0 := fun h ↦ by rw [h] at ha; simp at ha
  field_simp [ha0, hne, right_ne_zero_of_mul ha0, ofReal_ne_zero.mpr Real.pi_ne_zero, I_ne_zero]
  ring_nf; simp [Complex.I_sq]; ring

private lemma fourierInv_cauchyPlusSpec (x : ℝ) :
    𝓕⁻ cauchyPlusSpec x = cauchyKernel I x := by
  rw [Real.fourierInv_eq', ← integral_neg_eq_self (μ := (volume : Measure ℝ))
    (fun ξ : ℝ ↦ cexp ((2 * Real.pi * ⟪ξ, x⟫_ℝ : ℝ) * I) • cauchyPlusSpec ξ)]
  have heq : (fun ξ : ℝ ↦ cexp ((2 * Real.pi * ⟪-ξ, x⟫_ℝ : ℝ) * I) • cauchyPlusSpec (-ξ)) =
      fun ξ : ℝ ↦ -(cexp ((2 * Real.pi * ⟪ξ, -x⟫_ℝ : ℝ) * I) • cauchyMinusSpec ξ) := by
    ext ξ; rw [cauchyPlusSpec_eq_neg, neg_neg, RCLike.inner_apply, RCLike.inner_apply,
      conj_trivial, conj_trivial, smul_eq_mul, smul_eq_mul]; ring_nf
  rw [heq, integral_neg, ← Real.fourierInv_eq', fourierInv_cauchyMinusSpec, cauchyKernel_apply,
    cauchyKernel_apply, ofReal_neg, sub_neg_eq_add]
  have hne : (x : ℂ) - I ≠ 0 := cauchyKernel_ne_zero (by simp) x
  field_simp [hne, show -(x : ℂ) + I ≠ 0 from fun h ↦ hne (by linear_combination -h)]; ring

/-- Explicit `L²` Fourier transform of `cauchyMinusWavelet` (`(x + i)⁻¹`):
supported on `(0, ∞)` where it equals `-2π i e^{-2π ξ}`. -/
theorem fourier_cauchyMinusWavelet :
    ((𝓕 cauchyMinusWavelet : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume]
      cauchyMinusSpec := by
  have heq : 𝓕⁻ (memLp_cauchyMinusSpec.toLp cauchyMinusSpec) = cauchyMinusWavelet := by
    apply Lp.ext
    filter_upwards [coeFn_fourierInv_toLp_of_integrable integrable_cauchyMinusSpec
        memLp_cauchyMinusSpec, (memLp_cauchyKernel (by norm_num : (1 : ℝ≥0∞) < 2) (z := -I)
        (by simp)).coeFn_toLp] with x hx₁ hx₂
    rw [hx₁, fourierInv_cauchyMinusSpec, ← hx₂, cauchyMinusWavelet]
  exact (by rw [← heq, FourierInvPair.fourier_fourierInv_eq] :
    𝓕 cauchyMinusWavelet = memLp_cauchyMinusSpec.toLp cauchyMinusSpec) ▸
      memLp_cauchyMinusSpec.coeFn_toLp

/-- Explicit `L²` Fourier transform of `cauchyPlusWavelet` (`(x - i)⁻¹`):
supported on `(-∞, 0)` where it equals `2π i e^{2π ξ}`. -/
theorem fourier_cauchyPlusWavelet :
    ((𝓕 cauchyPlusWavelet : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume] cauchyPlusSpec := by
  have heq : 𝓕⁻ (memLp_cauchyPlusSpec.toLp cauchyPlusSpec) = cauchyPlusWavelet := by
    apply Lp.ext
    filter_upwards [coeFn_fourierInv_toLp_of_integrable integrable_cauchyPlusSpec
        memLp_cauchyPlusSpec, (memLp_cauchyKernel (by norm_num : (1 : ℝ≥0∞) < 2) (z := I)
        (by simp)).coeFn_toLp] with x hx₁ hx₂
    rw [hx₁, fourierInv_cauchyPlusSpec, ← hx₂, cauchyPlusWavelet]
  exact (by rw [← heq, FourierInvPair.fourier_fourierInv_eq] :
    𝓕 cauchyPlusWavelet = memLp_cauchyPlusSpec.toLp cauchyPlusSpec) ▸
      memLp_cauchyPlusSpec.coeFn_toLp

/-- `cauchyMinusWavelet` (`(x + i)⁻¹`) belongs to the positive Hardy subspace `H²₊`. -/
theorem cauchyMinusWavelet_mem_hardyPlusSubspace : cauchyMinusWavelet ∈ hardyPlusSubspace := by
  rw [mem_hardyPlusSubspace_iff]; apply (Lp.fourierTransformₗᵢ ℝ ℂ).injective
  change 𝓕 (hardyPlusProj cauchyMinusWavelet) = 𝓕 cauchyMinusWavelet
  rw [hardyPlusProj_def, Lp.fourier_fourierMultiplierCLM]; apply Lp.ext
  filter_upwards [Lp.coeFn_lpSMul (r := 2) hardyPlusSymbol (𝓕 cauchyMinusWavelet),
    memLp_hardyPlusSymbolFun.coeFn_toLp, fourier_cauchyMinusWavelet] with ξ h1 h2 h3
  rw [h1, Pi.smul_apply', smul_eq_mul, hardyPlusSymbol_def, h2, h3, hardyPlusSymbolFun_apply,
    cauchyMinusSpec]; by_cases hξ : 0 < ξ <;> simp [hξ]

/-- `cauchyPlusWavelet` (`(x - i)⁻¹`) belongs to the negative Hardy subspace `H²₋`. -/
theorem cauchyPlusWavelet_mem_hardyMinusSubspace : cauchyPlusWavelet ∈ hardyMinusSubspace := by
  rw [mem_hardyMinusSubspace_iff]; apply (Lp.fourierTransformₗᵢ ℝ ℂ).injective
  change 𝓕 (hardyMinusProj cauchyPlusWavelet) = 𝓕 cauchyPlusWavelet
  rw [hardyMinusProj_def, Lp.fourier_fourierMultiplierCLM]; apply Lp.ext
  filter_upwards [Lp.coeFn_lpSMul (r := 2) hardyMinusSymbol (𝓕 cauchyPlusWavelet),
    memLp_hardyMinusSymbolFun.coeFn_toLp, fourier_cauchyPlusWavelet] with ξ h1 h2 h3
  rw [h1, Pi.smul_apply', smul_eq_mul, hardyMinusSymbol_def, h2, h3, hardyMinusSymbolFun_apply,
    cauchyPlusSpec]; by_cases hξ : ξ < 0 <;> simp [hξ]

/-- **Example 7 & Example 31**: `(x + i)⁻¹` fails the `L²` affine admissibility condition. -/
theorem not_isAffAdmissible_cauchyMinusWavelet : ¬ IsAffAdmissible cauchyMinusWavelet := by
  intro hAdm; rw [isAffAdmissible_def] at hAdm
  have hcongr : Integrable (fun ξ : ℝ ↦ ‖cauchyMinusSpec ξ‖ ^ 2 / |ξ|) volume :=
    hAdm.congr (fourier_cauchyMinusWavelet.mono fun ξ hξ ↦ by dsimp only; rw [hξ])
  refine not_integrable_const_mul_inv_Ioc (c := (2 * Real.pi * Real.exp (-2 * Real.pi)) ^ 2)
    (by positivity) (fun ξ hξ ↦ ?_) hcongr
  rw [cauchyMinusSpec, Set.indicator_of_mem hξ.1, abs_of_pos hξ.1, norm_mul, div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr hξ.1.le)
  have h1 : ‖(-2 * (Real.pi : ℂ) * I)‖ = 2 * Real.pi := by simp [abs_of_pos Real.pi_pos]
  have h2 : Real.exp (-2 * Real.pi) ≤ ‖cexp (-2 * (Real.pi : ℂ) * ξ)‖ := by
    rw [Complex.norm_exp, show (-2 * (Real.pi : ℂ) * ξ).re = -2 * Real.pi * ξ by simp,
      Real.exp_le_exp]
    nlinarith [Real.pi_pos, hξ.2]
  rw [h1]; gcongr

/-- **Example 7**: `(x - i)⁻¹` fails the `L²` affine admissibility condition. -/
theorem not_isAffAdmissible_cauchyPlusWavelet : ¬ IsAffAdmissible cauchyPlusWavelet := by
  intro hAdm
  refine not_isAffAdmissible_cauchyMinusWavelet (isAffAdmissible_def _ |>.mpr ?_)
  refine ((isAffAdmissible_def _ |>.mp hAdm).comp_neg).congr ?_
  filter_upwards [(Measure.measurePreserving_neg
    (volume : Measure ℝ)).quasiMeasurePreserving.ae_eq_comp fourier_cauchyPlusWavelet,
    fourier_cauchyMinusWavelet] with ξ h₁ h₂
  dsimp only [Function.comp_def] at h₁ ⊢
  rw [h₁, cauchyPlusSpec_eq_neg, neg_neg, norm_neg, abs_neg, h₂]

/-- Explicit `L²` Fourier transform of `gaussianWavelet` (`exp(-x²)`):
`𝓕 (exp(-x²)) ξ = π^{1/2} exp(-π² ξ²)` almost everywhere. -/
theorem fourier_gaussianWavelet :
    ((𝓕 gaussianWavelet : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume]
      fun ξ : ℝ ↦ ((Real.pi ^ (1 / 2 : ℝ) : ℝ) : ℂ) * cexp (-Real.pi ^ 2 * ξ ^ 2) := by
  have hg1 : Integrable (fun x : ℝ ↦ cexp (-(x : ℂ) ^ 2)) (volume : Measure ℝ) := by
    simpa [neg_mul] using integrable_cexp_quadratic (b := (1 : ℂ)) (by simp) 0 0
  change ((𝓕 (memLp_gaussianFun.toLp (fun x : ℝ ↦ cexp (-(x : ℂ) ^ 2))) :
    Lp ℂ 2 volume) : ℝ → ℂ) =ᵐ[volume] _
  refine (coeFn_fourier_toLp_of_integrable hg1 memLp_gaussianFun).trans
    (Eventually.of_forall fun ξ ↦ ?_)
  have hpi : (fun x : ℝ ↦ cexp (-(Real.pi : ℂ) * (Real.pi : ℂ)⁻¹ * x ^ 2)) =
      fun x : ℝ ↦ cexp (-(x : ℂ) ^ 2) := by
    ext x; congr 1; field_simp [ofReal_ne_zero.mpr Real.pi_ne_zero]
  have hf := congrFun (fourier_gaussian_pi (by simp [Real.pi_pos] : 0 < ((Real.pi : ℂ)⁻¹).re)) ξ
  rw [hpi] at hf; rw [hf]
  have hcpow : 1 / ((Real.pi : ℂ)⁻¹) ^ (1 / 2 : ℂ) = ((Real.pi ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
    have hpi : (0 : ℝ) < Real.pi⁻¹ := inv_pos.mpr Real.pi_pos
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_inv,
      ← Complex.ofReal_cpow hpi.le, one_div, ← Complex.ofReal_inv,
      ← Real.inv_rpow hpi.le, inv_inv]
  rw [hcpow]; congr 2; field_simp [ofReal_ne_zero.mpr Real.pi_ne_zero]

/-- **Example 7 & Example 31**: the Gaussian `e^{-x²}` fails the `L²` affine admissibility
condition. -/
theorem not_isAffAdmissible_gaussianWavelet : ¬ IsAffAdmissible gaussianWavelet := by
  intro hAdm; rw [isAffAdmissible_def] at hAdm
  have hcongr : Integrable
      (fun ξ : ℝ ↦ ‖((Real.pi ^ (1 / 2 : ℝ) : ℝ) : ℂ) * cexp (-Real.pi ^ 2 * ξ ^ 2)‖ ^ 2 / |ξ|)
      volume := hAdm.congr (fourier_gaussianWavelet.mono fun ξ hξ ↦ by dsimp only; rw [hξ])
  refine not_integrable_const_mul_inv_Ioc
    (c := Real.pi * Real.exp (-2 * Real.pi ^ 2)) (by positivity) (fun ξ hξ ↦ ?_) hcongr
  rw [abs_of_pos hξ.1, norm_mul, div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr hξ.1.le)
  have h1 : ‖((Real.pi ^ (1 / 2 : ℝ) : ℝ) : ℂ)‖ = Real.pi ^ (1 / 2 : ℝ) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg Real.pi_pos.le _)]
  have h2 : Real.exp (-Real.pi ^ 2) ≤ ‖cexp (-Real.pi ^ 2 * (ξ : ℂ) ^ 2)‖ := by
    have hre : (-((Real.pi : ℂ) ^ 2) * (ξ : ℂ) ^ 2).re = -(Real.pi ^ 2 * ξ ^ 2) := by
      rw [neg_mul, ← ofReal_pow, ← ofReal_pow, ← ofReal_mul, ← ofReal_neg, ofReal_re]
    rw [Complex.norm_exp, hre, Real.exp_le_exp]
    have hsq : ξ ^ 2 ≤ 1 := by nlinarith [hξ.1, hξ.2]
    nlinarith [Real.pi_pos]
  have hpow : (Real.pi ^ (1 / 2 : ℝ) * Real.exp (-Real.pi ^ 2)) ^ 2 =
      Real.pi * Real.exp (-2 * Real.pi ^ 2) := by
    rw [mul_pow, ← Real.rpow_natCast (Real.pi ^ (1 / 2 : ℝ)) 2,
      ← Real.rpow_mul Real.pi_pos.le, ← Real.exp_nat_mul]; norm_num
  rw [h1, ← hpow]; gcongr

theorem gaussianWavelet_ne_zero : gaussianWavelet ≠ 0 := by
  intro h0
  have hae : (gaussianWavelet : ℝ → ℂ) =ᵐ[volume] 0 := h0 ▸ Lp.coeFn_zero ℂ 2 volume
  have hne : ∀ᵐ x : ℝ ∂volume, cexp (-(x : ℂ) ^ 2) = 0 := by
    filter_upwards [hae, memLp_gaussianFun.coeFn_toLp] with x h1 h2 using h2.symm.trans h1
  have hnot : ∃ x : ℝ, cexp (-(x : ℂ) ^ 2) = 0 := by
    by_contra hnone; push Not at hnone
    have hvol : (volume : Measure ℝ) Set.univ = 0 :=
      (Set.eq_univ_of_forall (s := {x : ℝ | ¬ cexp (-(x : ℂ) ^ 2) = 0}) hnone) ▸ ae_iff.mp hne
    have hle : (volume : Measure ℝ) (Set.Ioo 0 1) ≤ (volume : Measure ℝ) Set.univ :=
      measure_mono (Set.subset_univ _)
    rw [hvol, Real.volume_Ioo] at hle; norm_num at hle
  exact Complex.exp_ne_zero _ hnot.choose_spec

/-- Scalar multiples of an affine-admissible wavelet in `L²(ℝ)` remain affine-admissible. -/
theorem IsAffAdmissible.smul {ψ : Lp ℂ 2 (volume : Measure ℝ)} (hψ : IsAffAdmissible ψ) (c : ℂ) :
    IsAffAdmissible (c • ψ) := by
  rw [isAffAdmissible_def] at hψ ⊢
  have hf : 𝓕 (c • ψ) = c • 𝓕 ψ :=
    (FourierTransform.fourierCLM ℂ (Lp ℂ 2 (volume : Measure ℝ))).map_smul c ψ
  refine (hψ.const_mul (‖c‖ ^ 2)).congr ?_
  filter_upwards [Lp.coeFn_smul c (𝓕 ψ)] with ξ hξ
  rw [show ((𝓕 (c • ψ) : Lp ℂ 2 volume) : ℝ → ℂ) ξ = ((c • 𝓕 ψ : Lp ℂ 2 volume) : ℝ → ℂ) ξ by
    rw [hf], hξ, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, mul_div_assoc]

/-- Nonzero scalar multiples of a non-admissible vector in `L²(ℝ)` remain non-admissible. -/
theorem not_isAffAdmissible_smul {ψ : Lp ℂ 2 (volume : Measure ℝ)} (hψ : ¬ IsAffAdmissible ψ)
    {c : ℂ} (hc : c ≠ 0) : ¬ IsAffAdmissible (c • ψ) := fun h ↦
  hψ (by simpa [inv_smul_smul₀ hc] using h.smul c⁻¹)

/-- `cauchyMinusWavelet` (`(x + i)⁻¹`) is nonzero in `L²(ℝ)`. -/
theorem cauchyMinusWavelet_ne_zero : cauchyMinusWavelet ≠ 0 := by
  intro h0; refine not_isAffAdmissible_cauchyMinusWavelet ?_
  have hF0 : 𝓕 (0 : Lp ℂ 2 (volume : Measure ℝ)) = 0 :=
    (FourierTransform.fourierCLM ℂ (Lp ℂ 2 (volume : Measure ℝ))).map_zero
  rw [h0, isAffAdmissible_def, hF0]
  refine (integrable_zero ℝ ℝ volume).congr ?_
  filter_upwards [Lp.coeFn_zero ℂ 2 volume] with ξ hξ
  change (0 : ℝ) = ‖((0 : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ‖ ^ 2 / |ξ|
  rw [hξ]; simp

/-- The normalized Gaussian mother wavelet `normalizedGaussianWavelet(x) = π^{-1/2} exp(-x²)`
in `L²(ℝ)`, normalized so its `Aff` Hardy boundary pairing reproduces `⟪·, ·⟫_ℂ` with constant
`1`. -/
noncomputable def normalizedGaussianWavelet : Lp ℂ 2 (volume : Measure ℝ) :=
  ((Real.sqrt Real.pi)⁻¹ : ℝ) • gaussianWavelet

theorem normalizedGaussianWavelet_def :
    normalizedGaussianWavelet = ((Real.sqrt Real.pi)⁻¹ : ℝ) • gaussianWavelet := by rfl

/-- `normalizedGaussianWavelet` is nonzero in `L²(ℝ)`. -/
theorem normalizedGaussianWavelet_ne_zero : normalizedGaussianWavelet ≠ 0 := by
  rw [normalizedGaussianWavelet_def]
  exact smul_ne_zero (inv_ne_zero (Real.sqrt_ne_zero'.mpr Real.pi_pos)) gaussianWavelet_ne_zero

/-- `normalizedGaussianWavelet` fails the `L²` affine wavelet admissibility condition. -/
theorem not_isAffAdmissible_normalizedGaussianWavelet :
    ¬ IsAffAdmissible normalizedGaussianWavelet := by
  rw [normalizedGaussianWavelet_def, ← algebraMap_smul ℂ]
  exact not_isAffAdmissible_smul not_isAffAdmissible_gaussianWavelet
    (ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_ne_zero'.mpr Real.pi_pos)))

/-- The Cauchy mother wavelet `cauchyMotherWavelet(x) = (2π i (x + i))⁻¹` in `L²(ℝ)`. -/
noncomputable def cauchyMotherWavelet : Lp ℂ 2 (volume : Measure ℝ) :=
  ((2 * Real.pi * I)⁻¹ : ℂ) • cauchyMinusWavelet

theorem cauchyMotherWavelet_def :
    cauchyMotherWavelet = ((2 * Real.pi * I)⁻¹ : ℂ) • cauchyMinusWavelet := by rfl

/-- `cauchyMotherWavelet` is nonzero in `L²(ℝ)`. -/
theorem cauchyMotherWavelet_ne_zero : cauchyMotherWavelet ≠ 0 :=
  cauchyMotherWavelet_def ▸ smul_ne_zero
    (inv_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero))
      I_ne_zero)) cauchyMinusWavelet_ne_zero

/-- `cauchyMotherWavelet` (`(2π i (x + i))⁻¹`) belongs to the positive Hardy subspace `H²₊`. -/
theorem cauchyMotherWavelet_mem_hardyPlusSubspace : cauchyMotherWavelet ∈ hardyPlusSubspace :=
  cauchyMotherWavelet_def ▸ hardyPlusSubspace.smul_mem _ cauchyMinusWavelet_mem_hardyPlusSubspace

/-- The Cauchy mother wavelet `(2π i (x + i))⁻¹` fails the `L²` affine admissibility condition. -/
theorem not_isAffAdmissible_cauchyMotherWavelet : ¬ IsAffAdmissible cauchyMotherWavelet :=
  cauchyMotherWavelet_def ▸ not_isAffAdmissible_smul not_isAffAdmissible_cauchyMinusWavelet
    (inv_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero))
      I_ne_zero))

end NonAdmissibility

/-! ### Example 25 (Part 2): Cauchy–Riemann PDE on `UpperHalfPlane` for `F_+` -/

section CauchyRiemann

/-- Complex differentiability of `z ↦ cauchyIntegral z f` on `ℂ \ ℝ` for every `f ∈ L¹(ℝ)`. -/
theorem hasDerivAt_cauchyIntegral {f : Lp ℂ 1 (volume : Measure ℝ)} {z₀ : ℂ} (hz₀ : z₀.im ≠ 0) :
    HasDerivAt (fun z : ℂ ↦ cauchyIntegral z (f : ℝ → ℂ))
      ((2 * Real.pi * I)⁻¹ * ∫ y : ℝ, (((y : ℂ) - z₀) ^ 2)⁻¹ * (f : ℝ → ℂ) y) z₀ := by
  let r : ℝ := |z₀.im| / 2
  have hr : 0 < r := half_pos (abs_pos.mpr hz₀)
  let F : ℂ → ℝ → ℂ := fun z y ↦ ((y : ℂ) - z)⁻¹ * (f : ℝ → ℂ) y
  let F' : ℂ → ℝ → ℂ := fun z y ↦ (((y : ℂ) - z) ^ 2)⁻¹ * (f : ℝ → ℂ) y
  have him_ge : ∀ z ∈ Metric.ball z₀ r, r ≤ |z.im| := fun z hz ↦ by
    have hdist : |z₀.im - z.im| < r :=
      (by simpa [Complex.sub_im] using Complex.abs_im_le_norm (z₀ - z) :
        |z₀.im - z.im| ≤ ‖z₀ - z‖).trans_lt
        (by simpa [dist_eq_norm, norm_sub_rev] using Metric.mem_ball.mp hz)
    have h2 : |z₀.im| - |z.im| ≤ |z₀.im - z.im| := abs_sub_abs_le_abs_sub _ _
    dsimp only [r] at h2 hdist ⊢; linarith
  have hF_meas : ∀ᶠ z in 𝓝 z₀, AEStronglyMeasurable (F z) volume := by
    filter_upwards [Metric.ball_mem_nhds z₀ hr] with z hz
    have hzne : z.im ≠ 0 := fun h ↦ hr.ne' (le_antisymm (by simpa [h] using him_ge z hz) hr.le)
    exact (Continuous.aestronglyMeasurable
      ((continuous_ofReal.sub continuous_const).inv₀ (cauchyKernel_ne_zero hzne))).mul
      (Lp.aestronglyMeasurable f)
  have hF'_meas : AEStronglyMeasurable (F' z₀) volume :=
    (Continuous.aestronglyMeasurable (((continuous_ofReal.sub continuous_const).pow 2).inv₀
      fun y ↦ pow_ne_zero 2 (cauchyKernel_ne_zero hz₀ y))).mul (Lp.aestronglyMeasurable f)
  have h_bound : ∀ᵐ y ∂volume, ∀ z ∈ Metric.ball z₀ r, ‖F' z y‖ ≤ r⁻¹ ^ 2 * ‖(f : ℝ → ℂ) y‖ :=
    Eventually.of_forall fun y z hz ↦ by
      have him : r ≤ ‖(y : ℂ) - z‖ := (him_ge z hz).trans ((abs_neg z.im).symm.trans_le
        ((by simp : ((y : ℂ) - z).im = -z.im) ▸ Complex.abs_im_le_norm _))
      dsimp only [F']; rw [norm_mul, norm_inv, norm_pow]
      exact mul_le_mul_of_nonneg_right ((inv_anti₀ (pow_pos hr 2)
        (pow_le_pow_left₀ hr.le him 2)).trans_eq (inv_pow r 2).symm) (norm_nonneg _)
  have h_diff : ∀ᵐ y ∂volume, ∀ z ∈ Metric.ball z₀ r, HasDerivAt (F · y) (F' z y) z :=
    Eventually.of_forall fun y z hz ↦ by
      have hzne : z.im ≠ 0 := fun h ↦ hr.ne' (le_antisymm (by simpa [h] using him_ge z hz) hr.le)
      exact ((((hasDerivAt_id z).const_sub (y : ℂ)).inv
        (cauchyKernel_ne_zero hzne y)).mul_const ((f : ℝ → ℂ) y)).congr_deriv
        (by simp [F', neg_neg, one_div])
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z₀ hr)
    hF_meas (cauchyKernel_integrable_mul_lp ENNReal.one_ne_top f hz₀) hF'_meas h_bound
    ((L1.integrable_coeFn f).norm.const_mul _) h_diff
  simpa only [cauchyIntegral_def] using key.2.const_mul (2 * Real.pi * I)⁻¹

private lemma cauchyRiemann_halfPlane_aux (f : Lp ℂ 1 (volume : Measure ℝ)) (g : Aff)
    (s : ℝ) (hs : s ^ 2 = 1) :
    let Φ : Aff → ℂ := fun h ↦ cauchyIntegral (h.b + s * h.a * I) (f : ℝ → ℂ)
    leftInvariantDerivA Φ g - s * I * leftInvariantDerivN Φ g = 0 := by
  intro Φ
  have hs0 : s ≠ 0 := by intro h; rw [h] at hs; norm_num at hs
  have hz : ((g.b : ℂ) + s * g.a * I).im ≠ 0 := by simp [mul_ne_zero hs0 g.a_ne_zero]
  have hF_real := ((hasDerivAt_cauchyIntegral (f := f) hz).hasFDerivAt).restrictScalars ℝ
  let D : ℂ :=
    (2 * Real.pi * I)⁻¹ * ∫ y : ℝ, (((y : ℂ) - (g.b + s * g.a * I)) ^ 2)⁻¹ * (f : ℝ → ℂ) y
  let Φ₀ : ℝ × ℝ → ℂ := fun p ↦ cauchyIntegral (p.2 + s * p.1 * I) (f : ℝ → ℂ)
  rw [show Φ = fun h : Aff ↦ Φ₀ h.val by ext h; rfl]
  have ha : HasDerivAt (fun a' : ℝ ↦ Φ₀ (a', g.b)) ((s : ℂ) * I * D) g.a := by
    have hline : HasDerivAt (fun a' : ℝ ↦ (g.b : ℂ) + (s : ℂ) * (a' : ℂ) * I) (s * I) g.a := by
      have h1 : HasDerivAt (fun a' : ℝ ↦ (s : ℂ) * (a' : ℂ)) (s : ℂ) g.a := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := g.a)).const_mul (s : ℂ)
      simpa [mul_assoc] using (h1.mul_const I).const_add (g.b : ℂ)
    simpa [Φ₀, D, Function.comp_def, mul_comm, mul_left_comm, mul_assoc] using
      hF_real.comp_hasDerivAt g.a hline
  have hb : HasDerivAt (fun b' : ℝ ↦ Φ₀ (g.a, b')) D g.b := by
    have hline : HasDerivAt (fun b' : ℝ ↦ (b' : ℂ) + (s : ℂ) * (g.a : ℂ) * I) 1 g.b := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := g.b)).add_const ((s : ℂ) * (g.a : ℂ) * I)
    simpa [Φ₀, D, Function.comp_def] using hF_real.comp_hasDerivAt g.b hline
  rw [leftInvariantDerivA_coord ha.differentiableAt,
    leftInvariantDerivN_coord hb.differentiableAt, ha.deriv, hb.deriv]
  ring

/-- For every `f ∈ L¹(ℝ)`, the normalized covariant transform `a⁻¹ 𝒲₁(F_+) f` satisfies
`(L_A - i L_N)(a⁻¹ 𝒲₁(F_+) f) = 0`, the Cauchy–Riemann PDE on `UpperHalfPlane`. -/
theorem cauchyRiemann_covariantTransformRep_cauchyPlus_one
    (f : Lp ℂ 1 (volume : Measure ℝ)) (g : Aff) :
    let Ψ : Aff → ℂ := fun h ↦
      (h.a : ℂ)⁻¹ *
        covariantTransformRep (affineLpRep 1) (cauchyPlusFunctional 1 ENNReal.one_ne_top) f h
    leftInvariantDerivA Ψ g - I * leftInvariantDerivN Ψ g = 0 := by
  intro Ψ
  have hΨ_eq : Ψ = fun h : Aff ↦ cauchyIntegral (h.b + (1 : ℝ) * h.a * I) (f : ℝ → ℂ) := by
    ext h; dsimp only [Ψ]
    rw [covariantTransformRep_cauchyPlus, ENNReal.toReal_one, div_one, Real.rpow_one, ← mul_assoc,
      inv_mul_cancel₀ (ofReal_ne_zero.mpr h.a_ne_zero), one_mul, Aff.smul_upperHalfPlane_I]
    simp
  rw [hΨ_eq]
  simpa using cauchyRiemann_halfPlane_aux f g 1 (by norm_num)

/-- Before dividing out `a = a^{1/1}`, `𝒲₁(F_+) f` satisfies
`(L_A - i L_N)(𝒲₁(F_+) f) = 𝒲₁(F_+) f`. -/
theorem eigenEquation_covariantTransformRep_cauchyPlus_one
    (f : Lp ℂ 1 (volume : Measure ℝ)) (g : Aff) :
    let W : Aff → ℂ :=
      covariantTransformRep (affineLpRep 1) (cauchyPlusFunctional 1 ENNReal.one_ne_top) f
    leftInvariantDerivA W g - I * leftInvariantDerivN W g = W g := by
  intro W
  let Φ₀ : ℝ × ℝ → ℂ := fun p ↦ cauchyIntegral (p.2 + p.1 * I) (f : ℝ → ℂ)
  let Φ : ℝ × ℝ → ℂ := fun p ↦ (p.1 : ℂ) * Φ₀ p
  have hW_eq : W = fun h : Aff ↦ Φ h.val := by
    ext h; dsimp only [W, Φ, Φ₀]
    rw [covariantTransformRep_cauchyPlus, ENNReal.toReal_one, div_one, Real.rpow_one,
      Aff.smul_upperHalfPlane_I]; rfl
  rw [hW_eq]
  change leftInvariantDerivA (fun h ↦ Φ h.val) g - I * leftInvariantDerivN (fun h ↦ Φ h.val) g =
    Φ g.val
  have hz : ((g.b : ℂ) + g.a * I).im ≠ 0 := by simpa using g.a_ne_zero
  have hF_real := ((hasDerivAt_cauchyIntegral (f := f) hz).hasFDerivAt).restrictScalars ℝ
  let D : ℂ := (2 * Real.pi * I)⁻¹ * ∫ y : ℝ, (((y : ℂ) - (g.b + g.a * I)) ^ 2)⁻¹ * (f : ℝ → ℂ) y
  have ha₀ : HasDerivAt (fun a' : ℝ ↦ Φ₀ (a', g.b)) (I * D) g.a := by
    have hline : HasDerivAt (fun a' : ℝ ↦ (g.b : ℂ) + (a' : ℂ) * I) I g.a := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := g.a)).mul_const I).const_add (g.b : ℂ)
    simpa [Φ₀, D, Function.comp_def, mul_comm] using hF_real.comp_hasDerivAt g.a hline
  have hb₀ : HasDerivAt (fun b' : ℝ ↦ Φ₀ (g.a, b')) D g.b := by
    have hline : HasDerivAt (fun b' : ℝ ↦ (b' : ℂ) + (g.a : ℂ) * I) 1 g.b := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := g.b)).add_const ((g.a : ℂ) * I)
    simpa [Φ₀, D, Function.comp_def] using hF_real.comp_hasDerivAt g.b hline
  have ha : HasDerivAt (fun a' : ℝ ↦ Φ (a', g.b)) (1 * Φ₀ (g.a, g.b) + (g.a : ℂ) * (I * D)) g.a :=
    (Complex.ofRealCLM.hasDerivAt (x := g.a)).mul ha₀
  have hb : HasDerivAt (fun b' : ℝ ↦ Φ (g.a, b')) ((g.a : ℂ) * D) g.b := hb₀.const_mul (g.a : ℂ)
  rw [leftInvariantDerivA_coord ha.differentiableAt,
    leftInvariantDerivN_coord hb.differentiableAt, ha.deriv, hb.deriv]
  have hval : g.val = (g.a, g.b) := Prod.ext (Aff.a_def g).symm (Aff.b_def g).symm
  rw [hval]; dsimp only [Φ]; ring

/-- Companion Cauchy–Riemann PDE in the lower half-plane for `F_-`:
`(L_A + i L_N)(a⁻¹ 𝒲₁(F_-) f) = 0`. -/
theorem cauchyRiemann_covariantTransformRep_cauchyMinus_one
    (f : Lp ℂ 1 (volume : Measure ℝ)) (g : Aff) :
    let Ψ : Aff → ℂ := fun h ↦
      (h.a : ℂ)⁻¹ *
        covariantTransformRep (affineLpRep 1) (cauchyMinusFunctional 1 ENNReal.one_ne_top) f h
    leftInvariantDerivA Ψ g + I * leftInvariantDerivN Ψ g = 0 := by
  intro Ψ
  have hΨ_eq : Ψ = fun h : Aff ↦ cauchyIntegral (h.b + (-1 : ℝ) * h.a * I) (f : ℝ → ℂ) := by
    ext h; dsimp only [Ψ]
    rw [covariantTransformRep_cauchyMinus, ENNReal.toReal_one, div_one, Real.rpow_one,
      ← mul_assoc, inv_mul_cancel₀ (ofReal_ne_zero.mpr h.a_ne_zero), one_mul,
      Aff.smul_upperHalfPlane_I, star_def]
    simp only [map_add, map_mul, conj_ofReal, conj_I, ofReal_neg, ofReal_one]; ring_nf
  rw [hΨ_eq]
  simpa [sub_eq_add_neg, neg_mul] using cauchyRiemann_halfPlane_aux f g (-1) (by norm_num)

end CauchyRiemann

/-! ### Example 31: Affine Hardy Boundary Pairing, Scaling, and Resolution Witness -/

section HardyPairing

/-- The horizontal `a`-slice of the unweighted `Aff` Hardy pairing
`∫_ℝ f₁(a, b) star(f₂(a, b)) db` for `a > 0` (extended by `0` for `a ≤ 0`). -/
noncomputable def affHardySliceFn (f₁ f₂ : Aff → ℂ) (a : ℝ) : ℂ :=
  if ha : 0 < a then ∫ b : ℝ, f₁ (Aff.mkPair a b ha) * star (f₂ (Aff.mkPair a b ha)) else 0

theorem affHardySliceFn_def (f₁ f₂ : Aff → ℂ) (a : ℝ) :
    affHardySliceFn f₁ f₂ a =
      if ha : 0 < a then ∫ b : ℝ, f₁ (Aff.mkPair a b ha) * star (f₂ (Aff.mkPair a b ha)) else 0 :=
  by rfl

@[simp, grind =]
theorem affHardySliceFn_pos (f₁ f₂ : Aff → ℂ) {a : ℝ} (ha : 0 < a) :
    affHardySliceFn f₁ f₂ a =
      ∫ b : ℝ, f₁ (Aff.mkPair a b ha) * star (f₂ (Aff.mkPair a b ha)) := by
  rw [affHardySliceFn_def]; split_ifs; rfl

/-- Predicate asserting that the `Aff` Hardy boundary pairing (Example 31, Eq. (15),
`covariant-transfrom.tex:865-900`) `lim_{a→0⁺} ∫_ℝ f₁(a, b) star(f₂(a, b)) db` has eventually
Bochner-integrable horizontal `b`-slices and converges to `L`. -/
def HasAffHardyPairing (f₁ f₂ : Aff → ℂ) (L : ℂ) : Prop :=
  (∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ ha : 0 < a,
    Integrable (fun b : ℝ ↦ f₁ (Aff.mkPair a b ha) * star (f₂ (Aff.mkPair a b ha)))
      (volume : Measure ℝ)) ∧
  Tendsto (affHardySliceFn f₁ f₂) (𝓝[>] 0) (𝓝 L)

theorem hasAffHardyPairing_def (f₁ f₂ : Aff → ℂ) (L : ℂ) :
    HasAffHardyPairing f₁ f₂ L ↔
      (∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ ha : 0 < a,
        Integrable (fun b : ℝ ↦ f₁ (Aff.mkPair a b ha) * star (f₂ (Aff.mkPair a b ha)))
          (volume : Measure ℝ)) ∧
      Tendsto (affHardySliceFn f₁ f₂) (𝓝[>] 0) (𝓝 L) := Iff.rfl

/-- The unweighted `Aff` Hardy boundary pairing (Example 31, Eq. (15),
`covariant-transfrom.tex:865-900`) `lim_{a→0⁺} ∫_ℝ f₁(a, b) star(f₂(a, b)) db`. When
`HasAffHardyPairing f₁ f₂ L` holds, `affHardyPairing f₁ f₂ = L`. -/
noncomputable def affHardyPairing (f₁ f₂ : Aff → ℂ) : ℂ :=
  limUnder (𝓝[>] (0 : ℝ)) (affHardySliceFn f₁ f₂)

theorem HasAffHardyPairing.affHardyPairing_eq {f₁ f₂ : Aff → ℂ} {L : ℂ}
    (h : HasAffHardyPairing f₁ f₂ L) : affHardyPairing f₁ f₂ = L := h.2.limUnder_eq

theorem HasAffHardyPairing.unique {f₁ f₂ : Aff → ℂ} {L₁ L₂ : ℂ}
    (h₁ : HasAffHardyPairing f₁ f₂ L₁) (h₂ : HasAffHardyPairing f₁ f₂ L₂) : L₁ = L₂ :=
  tendsto_nhds_unique h₁.2 h₂.2

private lemma hasAffHardyPairing_of_tendsto_L2 {f₁ f₂ : Aff → ℂ}
    {g₁ g₂ : Lp ℂ 2 (volume : Measure ℝ)} {u₁ u₂ : ℝ → Lp ℂ 2 (volume : Measure ℝ)}
    (hae₁ : ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ ha : 0 < a,
      (u₁ a : ℝ → ℂ) =ᵐ[volume] fun b : ℝ ↦ f₁ (Aff.mkPair a b ha))
    (hae₂ : ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ ha : 0 < a,
      (u₂ a : ℝ → ℂ) =ᵐ[volume] fun b : ℝ ↦ f₂ (Aff.mkPair a b ha))
    (hlim₁ : Tendsto u₁ (𝓝[>] 0) (𝓝 g₁)) (hlim₂ : Tendsto u₂ (𝓝[>] 0) (𝓝 g₂)) :
    HasAffHardyPairing f₁ f₂ ⟪g₂, g₁⟫_ℂ := by
  refine ⟨?_, (hlim₂.inner hlim₁).congr' ?_⟩
  · filter_upwards [hae₁, hae₂] with a h1 h2 ha
    refine ((Lp.memLp (u₁ a)).integrable_mul (Lp.memLp (u₂ a)).star).congr ?_
    filter_upwards [h1 ha, h2 ha] with b hb1 hb2
    simp only [Pi.mul_apply, Pi.star_apply, hb1, hb2]
  · filter_upwards [self_mem_nhdsWithin, hae₁, hae₂] with a (ha : 0 < a) h1 h2
    rw [affHardySliceFn_pos _ _ ha, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [h1 ha, h2 ha] with b hb1 hb2
    rw [hb1, hb2, RCLike.inner_apply, Complex.star_def, mul_comm]

private lemma tendsto_div_nhdsGT_zero {a₀ : ℝ} (ha₀ : 0 < a₀) :
    Tendsto (fun a : ℝ ↦ a / a₀) (𝓝[>] 0) (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨by
    simpa [zero_div] using ((continuousAt_id (x := (0 : ℝ))).div_const a₀).tendsto.mono_left
      nhdsWithin_le_nhds,
    eventually_nhdsWithin_of_forall fun a ha ↦ div_pos ha ha₀⟩

private lemma star_ofReal_eq (r : ℝ) : star (r : ℂ) = (r : ℂ) := Complex.conj_ofReal r

private lemma affHardy_integrand_normalized_eq (g₀ : Aff) (T₁ T₂ : Aff → ℂ) {a : ℝ} (ha : 0 < a)
    (b : ℝ) :
    (((g₀.a ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * leftRegularAction g₀ T₁ (Aff.mkPair a b ha)) *
      star (((g₀.a ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * leftRegularAction g₀ T₂ (Aff.mkPair a b ha)) =
    ((g₀.a⁻¹ : ℝ) : ℂ) *
      (T₁ (Aff.mkPair (a / g₀.a) (g₀.a⁻¹ * (b - g₀.b)) (div_pos ha g₀.a_pos)) *
        star (T₂ (Aff.mkPair (a / g₀.a) (g₀.a⁻¹ * (b - g₀.b)) (div_pos ha g₀.a_pos)))) := by
  have hc : ((g₀.a ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
      star ((g₀.a ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) = ((g₀.a⁻¹ : ℝ) : ℂ) := by
    rw [star_ofReal_eq, ← ofReal_mul, ← Real.rpow_add g₀.a_pos, ← Real.rpow_neg_one g₀.a]
    congr 2; norm_num
  have hmul : g₀⁻¹ * Aff.mkPair a b ha =
      Aff.mkPair (a / g₀.a) (g₀.a⁻¹ * (b - g₀.b)) (div_pos ha g₀.a_pos) :=
    Aff.ext_ab (by simp [div_eq_inv_mul]) (by simp; ring)
  rw [leftRegularAction_apply, leftRegularAction_apply, hmul, star_mul]
  linear_combination (T₁ (Aff.mkPair (a / g₀.a) (g₀.a⁻¹ * (b - g₀.b)) (div_pos ha g₀.a_pos)) *
    star (T₂ (Aff.mkPair (a / g₀.a) (g₀.a⁻¹ * (b - g₀.b)) (div_pos ha g₀.a_pos)))) * hc

/-- When a covariant transform on `L²(ℝ)` is normalized by `a^{-1/2}`, the `a₀⁻¹` factor from
`|a₀^{-1/2}|²` cancels the `a₀` Jacobian of `db`, making the unweighted `Aff` Hardy pairing
invariant under the full affine group `Aff`. -/
theorem affHardySliceFn_normalized_invariant (g₀ : Aff) (T₁ T₂ : Aff → ℂ) (a : ℝ) :
    affHardySliceFn (fun h ↦ ((g₀.a ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * leftRegularAction g₀ T₁ h)
      (fun h ↦ ((g₀.a ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * leftRegularAction g₀ T₂ h) a =
      affHardySliceFn T₁ T₂ (a / g₀.a) := by
  by_cases ha : 0 < a
  · have ha' : 0 < a / g₀.a := div_pos ha g₀.a_pos
    rw [affHardySliceFn_pos _ _ ha, affHardySliceFn_pos _ _ ha']
    simp_rw [affHardy_integrand_normalized_eq g₀ T₁ T₂ ha]
    rw [integral_const_mul, integral_sub_right_eq_self (μ := (volume : Measure ℝ))
      (fun t : ℝ ↦ T₁ (Aff.mkPair (a / g₀.a) (g₀.a⁻¹ * t) ha') *
        star (T₂ (Aff.mkPair (a / g₀.a) (g₀.a⁻¹ * t) ha'))) g₀.b]
    have hcomp := Measure.integral_comp_mul_left
      (fun u : ℝ ↦ T₁ (Aff.mkPair (a / g₀.a) u ha') * star (T₂ (Aff.mkPair (a / g₀.a) u ha')))
      g₀.a⁻¹
    rw [inv_inv, abs_of_pos g₀.a_pos, real_smul] at hcomp
    rw [hcomp, ← mul_assoc, ← ofReal_mul, inv_mul_cancel₀ g₀.a_ne_zero, ofReal_one, one_mul]
  · have ha' : ¬ 0 < a / g₀.a := fun h ↦
      ha (by linarith [div_nonpos_of_nonpos_of_nonneg (le_of_not_gt ha) g₀.a_pos.le])
    simp [affHardySliceFn_def, ha, ha']

private lemma hasAffHardyPairing_normalized_invariant (g₀ : Aff) {T₁ T₂ : Aff → ℂ} {L : ℂ}
    (h : HasAffHardyPairing T₁ T₂ L) :
    HasAffHardyPairing
      (fun h ↦ ((g₀.a ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * leftRegularAction g₀ T₁ h)
      (fun h ↦ ((g₀.a ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * leftRegularAction g₀ T₂ h) L := by
  refine ⟨?_, by simpa only [Function.comp_def, ← affHardySliceFn_normalized_invariant g₀ T₁ T₂]
      using h.2.comp (tendsto_div_nhdsGT_zero g₀.a_pos)⟩
  filter_upwards [(tendsto_div_nhdsGT_zero g₀.a_pos).eventually h.1] with a hint ha
  simp_rw [affHardy_integrand_normalized_eq g₀ T₁ T₂ ha]
  exact (((hint (div_pos ha g₀.a_pos)).comp_mul_left' (inv_ne_zero g₀.a_ne_zero)).comp_sub_right
    g₀.b).const_mul ((g₀.a⁻¹ : ℝ) : ℂ)

/-- Every `a`-slice of `affHardySliceFn` is strictly invariant under left translation
`leftRegularAction (Aff.mkPair 1 b₀ one_pos)`. -/
theorem affHardySliceFn_leftTranslate (b₀ : ℝ) (f₁ f₂ : Aff → ℂ) (a : ℝ) :
    affHardySliceFn (leftRegularAction (Aff.mkPair 1 b₀ one_pos) f₁)
      (leftRegularAction (Aff.mkPair 1 b₀ one_pos) f₂) a = affHardySliceFn f₁ f₂ a := by
  simpa only [Aff.a_mkPair, Real.one_rpow, ofReal_one, one_mul, div_one] using
    affHardySliceFn_normalized_invariant (Aff.mkPair 1 b₀ one_pos) f₁ f₂ a

/-- `HasAffHardyPairing` is strictly invariant under left translation `(1, b₀)`. -/
theorem hasAffHardyPairing_leftTranslate (b₀ : ℝ) {f₁ f₂ : Aff → ℂ} {L : ℂ}
    (h : HasAffHardyPairing f₁ f₂ L) :
    HasAffHardyPairing (leftRegularAction (Aff.mkPair 1 b₀ one_pos) f₁)
      (leftRegularAction (Aff.mkPair 1 b₀ one_pos) f₂) L := by
  simpa only [Aff.a_mkPair, Real.one_rpow, ofReal_one, one_mul] using
    hasAffHardyPairing_normalized_invariant (Aff.mkPair 1 b₀ one_pos) h

private lemma affHardy_dilate_integrand_eq {a₀ : ℝ} (ha₀ : 0 < a₀) (f₁ f₂ : Aff → ℂ)
    {a : ℝ} (ha : 0 < a) (b : ℝ) :
    leftRegularAction (Aff.mkPair a₀ 0 ha₀) f₁ (Aff.mkPair a b ha) *
      star (leftRegularAction (Aff.mkPair a₀ 0 ha₀) f₂ (Aff.mkPair a b ha)) =
    (a₀ : ℂ) * ((((Aff.mkPair a₀ 0 ha₀).a ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        leftRegularAction (Aff.mkPair a₀ 0 ha₀) f₁ (Aff.mkPair a b ha) *
      star ((((Aff.mkPair a₀ 0 ha₀).a ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        leftRegularAction (Aff.mkPair a₀ 0 ha₀) f₂ (Aff.mkPair a b ha))) := by
  have hr : (a₀ : ℂ) * (((a₀ ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ((a₀ ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) = 1 := by
    rw [← ofReal_mul, ← ofReal_mul, ← Real.rpow_add ha₀]
    rw [show a₀ * a₀ ^ (-(1 / 2 : ℝ) + -(1 / 2 : ℝ)) = 1 by
      conv_lhs => lhs; rw [← Real.rpow_one a₀]
      rw [← Real.rpow_add ha₀]; norm_num, ofReal_one]
  rw [Aff.a_mkPair, star_mul, star_ofReal_eq]
  linear_combination (leftRegularAction (Aff.mkPair a₀ 0 ha₀) f₁ (Aff.mkPair a b ha) *
    star (leftRegularAction (Aff.mkPair a₀ 0 ha₀) f₂ (Aff.mkPair a b ha))) * hr.symm

/-- Exact `a₀`-dilation scaling of each `a`-slice under `leftRegularAction (Aff.mkPair a₀ 0 ha₀)`:
the unweighted `db` integral scales by `a₀`. -/
theorem affHardySliceFn_leftDilate {a₀ : ℝ} (ha₀ : 0 < a₀) (f₁ f₂ : Aff → ℂ) (a : ℝ) :
    affHardySliceFn (leftRegularAction (Aff.mkPair a₀ 0 ha₀) f₁)
      (leftRegularAction (Aff.mkPair a₀ 0 ha₀) f₂) a =
      (a₀ : ℂ) * affHardySliceFn f₁ f₂ (a / a₀) := by
  have h := affHardySliceFn_normalized_invariant (Aff.mkPair a₀ 0 ha₀) f₁ f₂ a
  rw [Aff.a_mkPair] at h; rw [← h]
  by_cases ha : 0 < a
  · rw [affHardySliceFn_pos _ _ ha, affHardySliceFn_pos _ _ ha, ← integral_const_mul]
    congr 1; ext b; exact affHardy_dilate_integrand_eq ha₀ f₁ f₂ ha b
  · simp [affHardySliceFn_def, ha]

/-- Under left dilation `(a₀, 0)`, the unweighted Hardy boundary pairing scales by `a₀`
(`HasAffHardyPairing (Λ(a₀, 0) f₁) (Λ(a₀, 0) f₂) (a₀ * L)`). -/
theorem hasAffHardyPairing_leftDilate {a₀ : ℝ} (ha₀ : 0 < a₀) {f₁ f₂ : Aff → ℂ} {L : ℂ}
    (h : HasAffHardyPairing f₁ f₂ L) :
    HasAffHardyPairing (leftRegularAction (Aff.mkPair a₀ 0 ha₀) f₁)
      (leftRegularAction (Aff.mkPair a₀ 0 ha₀) f₂) ((a₀ : ℂ) * L) :=
  ⟨(hasAffHardyPairing_normalized_invariant (Aff.mkPair a₀ 0 ha₀) h).1.mono fun _ hint ha ↦ by
      simp_rw [affHardy_dilate_integrand_eq ha₀ f₁ f₂ ha]; exact (hint ha).const_mul (a₀ : ℂ),
   by simpa only [Function.comp_def, ← affHardySliceFn_leftDilate ha₀] using
      (tendsto_const_nhds (x := (a₀ : ℂ))).mul (h.2.comp (tendsto_div_nhdsGT_zero ha₀))⟩

/-- For every `f₁, f₂ ∈ L²(ℝ)`, the Hardy boundary pairing of their Poisson integrals
`a^{-1/2} 𝒲₂(F_+ - F_-) fᵢ` equals the `L²` inner pairing `⟪f₂, f₁⟫_ℂ`. -/
theorem hasAffHardyPairing_poissonIntegral (f₁ f₂ : Lp ℂ 2 (volume : Measure ℝ)) :
    HasAffHardyPairing
      (fun g : Aff ↦ poissonIntegral (f₁ : ℝ → ℂ) g.a g.b)
      (fun g : Aff ↦ poissonIntegral (f₂ : ℝ → ℂ) g.a g.b) ⟪f₂, f₁⟫_ℂ :=
  hasAffHardyPairing_of_tendsto_L2
    (eventually_nhdsWithin_of_forall fun _ _ ha ↦ poissonOp_coeFn ha f₁)
    (eventually_nhdsWithin_of_forall fun _ _ ha ↦ poissonOp_coeFn ha f₂)
    (tendsto_poissonOp_nhdsGT f₁) (tendsto_poissonOp_nhdsGT f₂)

/-- The `a^{-1/2}`-normalized Cauchy jump transforms `a^{-1/2} 𝒲₂(F_+ - F_-) fᵢ` satisfy
`HasAffHardyPairing` with limit `⟪f₂, f₁⟫_ℂ`. -/
theorem hasAffHardyPairing_cauchySub (f₁ f₂ : Lp ℂ 2 (volume : Measure ℝ)) :
    let W : Lp ℂ 2 (volume : Measure ℝ) → Aff → ℂ := fun f g ↦
      ((g.a ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        covariantTransformRep (affineLpRep 2)
          (cauchyPlusFunctional 2 ENNReal.ofNat_ne_top -
            cauchyMinusFunctional 2 ENNReal.ofNat_ne_top) f g
    HasAffHardyPairing (W f₁) (W f₂) ⟪f₂, f₁⟫_ℂ := by
  intro W
  have hW_eq : ∀ f : Lp ℂ 2 (volume : Measure ℝ), W f =
      fun g : Aff ↦ poissonIntegral (f : ℝ → ℂ) g.a g.b := fun f ↦ by
    ext g; dsimp only [W]
    rw [covariantTransformRep_cauchySub_eq_poisson, ENNReal.toReal_ofNat, ← mul_assoc,
      ← ofReal_mul, ← Real.rpow_add g.a_pos]; norm_num
  simpa only [hW_eq] using hasAffHardyPairing_poissonIntegral f₁ f₂

/-- Nonzero Hardy-pairing dilation witness: `gaussianWavelet` (`e^{-x²}`) is nonzero in `L²(ℝ)`
and fails `IsAffAdmissible`, while the normalized Cauchy-jump covariant transform evaluated at
`gaussianWavelet` has finite, nonzero `Aff` Hardy boundary pairing `‖gaussianWavelet‖² ≠ 0`. -/
theorem gaussianWavelet_nonAdmissible_hardyResolution_witness :
    gaussianWavelet ≠ 0 ∧ ¬ IsAffAdmissible gaussianWavelet ∧
      let Wg : Aff → ℂ := fun g ↦
        ((g.a ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          covariantTransformRep (affineLpRep 2)
            (cauchyPlusFunctional 2 ENNReal.ofNat_ne_top -
              cauchyMinusFunctional 2 ENNReal.ofNat_ne_top) gaussianWavelet g
      HasAffHardyPairing Wg Wg ((‖gaussianWavelet‖ ^ 2 : ℝ) : ℂ) ∧
        ((‖gaussianWavelet‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
  refine ⟨gaussianWavelet_ne_zero, not_isAffAdmissible_gaussianWavelet, ?_, ?_⟩
  · simpa [inner_self_eq_norm_sq_to_K] using hasAffHardyPairing_cauchySub
      gaussianWavelet gaussianWavelet
  · exact ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr gaussianWavelet_ne_zero))

/-- In `L²(ℝ)`, `cauchyPlusFunctional` is proportional to pairing with `cauchyMinusWavelet`:
`F_+(f) = (2π i)⁻¹ ⟪(t + i)⁻¹, f⟫_ℂ`. -/
theorem cauchyPlusFunctional_eq_inner_cauchyMinusWavelet (f : Lp ℂ 2 (volume : Measure ℝ)) :
    cauchyPlusFunctional 2 ENNReal.ofNat_ne_top f =
      (2 * Real.pi * I)⁻¹ * ⟪cauchyMinusWavelet, f⟫_ℂ := by
  rw [cauchyPlusFunctional_apply, L2.inner_def]; congr 1
  refine integral_congr_ae ?_
  filter_upwards [(memLp_cauchyKernel (by norm_num : (1 : ℝ≥0∞) < 2) (z := -I)
    (by simp)).coeFn_toLp] with x hx
  rw [cauchyMinusWavelet_def, hx, cauchyKernel_apply, sub_neg_eq_add, RCLike.inner_apply, map_inv₀,
    map_add, conj_ofReal, conj_I, ← sub_eq_add_neg, mul_comm]

/-- In `L²(ℝ)`, `cauchyMinusFunctional` is proportional to pairing with `cauchyPlusWavelet`:
`F_-(f) = (2π i)⁻¹ ⟪(t - i)⁻¹, f⟫_ℂ`. -/
theorem cauchyMinusFunctional_eq_inner_cauchyPlusWavelet (f : Lp ℂ 2 (volume : Measure ℝ)) :
    cauchyMinusFunctional 2 ENNReal.ofNat_ne_top f =
      (2 * Real.pi * I)⁻¹ * ⟪cauchyPlusWavelet, f⟫_ℂ := by
  rw [cauchyMinusFunctional_apply, L2.inner_def]; congr 1
  refine integral_congr_ae ?_
  filter_upwards [(memLp_cauchyKernel (by norm_num : (1 : ℝ≥0∞) < 2) (z := I)
    (by simp)).coeFn_toLp] with x hx
  rw [cauchyPlusWavelet_def, hx, cauchyKernel_apply, RCLike.inner_apply, map_inv₀, map_sub,
    conj_ofReal, conj_I, sub_neg_eq_add, mul_comm]

/-- `cauchyPlusFunctional` vanishes identically on the negative Hardy subspace `H²₋`. -/
theorem cauchyPlusFunctional_hardyMinusProj (f : Lp ℂ 2 (volume : Measure ℝ)) :
    cauchyPlusFunctional 2 ENNReal.ofNat_ne_top (hardyMinusProj f) = 0 := by
  rw [cauchyPlusFunctional_eq_inner_cauchyMinusWavelet,
    ← (mem_hardyPlusSubspace_iff _).mp cauchyMinusWavelet_mem_hardyPlusSubspace,
    inner_hardyPlusProj_hardyMinusProj, mul_zero]

/-- `cauchyMinusFunctional` vanishes identically on the positive Hardy subspace `H²₊`. -/
theorem cauchyMinusFunctional_hardyPlusProj (f : Lp ℂ 2 (volume : Measure ℝ)) :
    cauchyMinusFunctional 2 ENNReal.ofNat_ne_top (hardyPlusProj f) = 0 := by
  rw [cauchyMinusFunctional_eq_inner_cauchyPlusWavelet,
    ← (mem_hardyMinusSubspace_iff _).mp cauchyPlusWavelet_mem_hardyMinusSubspace,
    inner_eq_zero_symm.mpr (inner_hardyPlusProj_hardyMinusProj f cauchyPlusWavelet), mul_zero]

/-- `cauchyPlusFunctional` factors through `P₊` on `L²(ℝ)` (`F₊ (P₊ f) = F₊ f`). -/
theorem cauchyPlusFunctional_hardyPlusProj (f : Lp ℂ 2 (volume : Measure ℝ)) :
    cauchyPlusFunctional 2 ENNReal.ofNat_ne_top (hardyPlusProj f) =
      cauchyPlusFunctional 2 ENNReal.ofNat_ne_top f := by
  conv_rhs => rw [← hardyPlusProj_add_hardyMinusProj f]
  rw [map_add, cauchyPlusFunctional_hardyMinusProj, add_zero]

/-- `cauchyMinusFunctional` factors through `P₋` on `L²(ℝ)` (`F₋ (P₋ f) = F₋ f`). -/
theorem cauchyMinusFunctional_hardyMinusProj (f : Lp ℂ 2 (volume : Measure ℝ)) :
    cauchyMinusFunctional 2 ENNReal.ofNat_ne_top (hardyMinusProj f) =
      cauchyMinusFunctional 2 ENNReal.ofNat_ne_top f := by
  conv_rhs => rw [← hardyPlusProj_add_hardyMinusProj f]
  rw [map_add, cauchyMinusFunctional_hardyPlusProj, zero_add]

theorem covariantTransformRep_cauchyPlus_hardyPlusProj (f : Lp ℂ 2 (volume : Measure ℝ))
    (g : Aff) :
    covariantTransformRep (affineLpRep 2) (cauchyPlusFunctional 2 ENNReal.ofNat_ne_top)
        (hardyPlusProj f) g =
      covariantTransformRep (affineLpRep 2)
        (cauchyPlusFunctional 2 ENNReal.ofNat_ne_top) f g := by
  simp only [covariantTransformRep_apply, affineLpRep_comm_hardyPlusProj,
    cauchyPlusFunctional_hardyPlusProj]

theorem covariantTransformRep_cauchyMinus_hardyMinusProj (f : Lp ℂ 2 (volume : Measure ℝ))
    (g : Aff) :
    covariantTransformRep (affineLpRep 2) (cauchyMinusFunctional 2 ENNReal.ofNat_ne_top)
        (hardyMinusProj f) g =
      covariantTransformRep (affineLpRep 2)
        (cauchyMinusFunctional 2 ENNReal.ofNat_ne_top) f g := by
  simp only [covariantTransformRep_apply, affineLpRep_comm_hardyMinusProj,
    cauchyMinusFunctional_hardyMinusProj]

/-- Unitarity of the `L²(ℝ)` affine representation `affineLpRep 2`. -/
theorem isUnitaryRep_affineLpRep : IsUnitaryRep (affineLpRep 2) := affineLpRep_inner

private noncomputable abbrev normAffSlice (F : Aff → ℂ) (g : Aff) : ℂ :=
  ((g.a ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * F g

private lemma complex_inner_eq (z w : ℂ) : ⟪z, w⟫_ℂ = star z * w := by
  rw [RCLike.inner_apply, Complex.star_def, mul_comm]

private lemma mul_star_self_eq_norm_sq (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma hasAffHardyPairing_of_integrand_const_mul {f₁ f₂ g₁ g₂ : Aff → ℂ} {c L : ℂ}
    (hint : ∀ {a : ℝ} (ha : 0 < a) (b : ℝ),
      f₁ (Aff.mkPair a b ha) * star (f₂ (Aff.mkPair a b ha)) =
        c * (g₁ (Aff.mkPair a b ha) * star (g₂ (Aff.mkPair a b ha))))
    (h : HasAffHardyPairing g₁ g₂ L) : HasAffHardyPairing f₁ f₂ (c * L) := by
  refine ⟨h.1.mono fun _ hI ha ↦ by simp_rw [hint ha]; exact (hI ha).const_mul c, ?_⟩
  have hslice (a : ℝ) : affHardySliceFn f₁ f₂ a = c * affHardySliceFn g₁ g₂ a := by
    by_cases ha : 0 < a
    · rw [affHardySliceFn_pos _ _ ha, affHardySliceFn_pos _ _ ha, ← integral_const_mul]
      congr 1; ext b; exact hint ha b
    · simp [affHardySliceFn_def, ha]
  simpa only [funext hslice] using h.2.const_mul c

/-- Conjugation duality between `waveletFiducialLeft ψ` (`f ↦ ⟪ψ, f⟫_ℂ`) and `waveletFiducial ψ`
(`f ↦ ⟪f, ψ⟫_ℂ`) under `HasAffHardyPairing`. -/
theorem hasAffHardyPairing_waveletFiducialLeft_iff (ψ f₁ f₂ : Lp ℂ 2 (volume : Measure ℝ))
    (L : ℂ) :
    HasAffHardyPairing
      (fun g ↦ ((g.a ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        covariantTransformRep (affineLpRep 2) (waveletFiducialLeft ψ) f₁ g)
      (fun g ↦ ((g.a ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        covariantTransformRep (affineLpRep 2) (waveletFiducialLeft ψ) f₂ g) L ↔
    HasAffHardyPairing
      (fun g ↦ ((g.a ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        covariantTransformRep (affineLpRep 2) (waveletFiducial ψ) f₂ g)
      (fun g ↦ ((g.a ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        covariantTransformRep (affineLpRep 2) (waveletFiducial ψ) f₁ g) L := by
  have hint {a : ℝ} (ha : 0 < a) (b : ℝ) :
      normAffSlice (covariantTransformRep (affineLpRep 2) (waveletFiducialLeft ψ) f₁)
          (Aff.mkPair a b ha) *
        star (normAffSlice (covariantTransformRep (affineLpRep 2) (waveletFiducialLeft ψ) f₂)
          (Aff.mkPair a b ha)) =
      normAffSlice (covariantTransformRep (affineLpRep 2) (waveletFiducial ψ) f₂)
          (Aff.mkPair a b ha) *
        star (normAffSlice (covariantTransformRep (affineLpRep 2) (waveletFiducial ψ) f₁)
          (Aff.mkPair a b ha)) := by
    have hst (f : Lp ℂ 2 (volume : Measure ℝ)) :
        covariantTransformRep (affineLpRep 2) (waveletFiducialLeft ψ) f (Aff.mkPair a b ha) =
          star (covariantTransformRep (affineLpRep 2) (waveletFiducial ψ) f
            (Aff.mkPair a b ha)) := by
      rw [covariantTransformRep_waveletFiducialLeft isUnitaryRep_affineLpRep,
        covariantTransformRep_waveletFiducial isUnitaryRep_affineLpRep,
        Complex.star_def, inner_conj_symm]
    dsimp only [normAffSlice]; rw [hst f₁, hst f₂, star_mul, star_star, star_mul, star_ofReal_eq]
    ring
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa only [one_mul] using
      hasAffHardyPairing_of_integrand_const_mul (c := 1) (fun ha b ↦ by rw [one_mul, hint ha b]) h
  · simpa only [one_mul] using
      hasAffHardyPairing_of_integrand_const_mul (c := 1) (fun ha b ↦ by rw [one_mul, ← hint ha b]) h

private lemma hasAffHardyPairing_waveletFiducial_smul {ψ f₁ f₂ : Lp ℂ 2 (volume : Measure ℝ)}
    {L : ℂ} (c : ℂ)
    (h : HasAffHardyPairing (normAffSlice (covariantTransformRep (affineLpRep 2)
        (waveletFiducial ψ) f₁))
      (normAffSlice (covariantTransformRep (affineLpRep 2) (waveletFiducial ψ) f₂)) L) :
    HasAffHardyPairing (normAffSlice (covariantTransformRep (affineLpRep 2)
        (waveletFiducial (c • ψ)) f₁))
      (normAffSlice (covariantTransformRep (affineLpRep 2) (waveletFiducial (c • ψ)) f₂))
      (((‖c‖ ^ 2 : ℝ) : ℂ) * L) :=
  hasAffHardyPairing_of_integrand_const_mul (fun ha b ↦ by
    dsimp only [normAffSlice]
    simp only [covariantTransformRep_apply, waveletFiducial_apply, inner_smul_right, star_mul]
    linear_combination ((((Aff.mkPair _ b ha).a ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
      ⟪affineLpRep 2 (Aff.mkPair _ b ha)⁻¹ f₁, ψ⟫_ℂ *
      (star ⟪affineLpRep 2 (Aff.mkPair _ b ha)⁻¹ f₂, ψ⟫_ℂ *
        star ((((Aff.mkPair _ b ha).a ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)))) *
      mul_star_self_eq_norm_sq c) h

private noncomputable def gaussSpec (ξ : ℝ) : ℂ :=
  ((Real.pi ^ (1 / 2 : ℝ) : ℝ) : ℂ) * cexp (-Real.pi ^ 2 * ξ ^ 2)

private lemma norm_gaussSpec (ξ : ℝ) :
    ‖gaussSpec ξ‖ = Real.pi ^ (1 / 2 : ℝ) * Real.exp (-Real.pi ^ 2 * ξ ^ 2) := by
  rw [gaussSpec, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg Real.pi_pos.le _), Complex.norm_exp]
  have hre : (-((Real.pi : ℂ) ^ 2) * (ξ : ℂ) ^ 2).re = -Real.pi ^ 2 * ξ ^ 2 := by
    rw [neg_mul, ← ofReal_pow, ← ofReal_pow, ← ofReal_mul, ← ofReal_neg, ofReal_re, neg_mul]
  rw [hre]

private lemma norm_gaussSpec_le (ξ : ℝ) : ‖gaussSpec ξ‖ ≤ Real.pi ^ (1 / 2 : ℝ) := by
  rw [norm_gaussSpec]
  exact mul_le_of_le_one_right (Real.rpow_nonneg Real.pi_pos.le _)
    (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (Real.pi * ξ)]))

private noncomputable def gaussFreqProd (f : Lp ℂ 2 (volume : Measure ℝ)) (a ξ : ℝ) : ℂ :=
  star (((𝓕 f : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ) * gaussSpec (a * ξ)

private lemma quasiMeasurePreserving_mul_pos {a : ℝ} (ha : 0 < a) :
    QuasiMeasurePreserving (fun ξ : ℝ ↦ a * ξ) (volume : Measure ℝ) (volume : Measure ℝ) := by
  refine ⟨(measurable_const_mul a).aemeasurable, ?_⟩
  have hmap : Measure.map (fun ξ : ℝ ↦ a * ξ) (volume : Measure ℝ) =
      ENNReal.ofReal |a|⁻¹ • (volume : Measure ℝ) := by
    simpa [smul_eq_mul] using Measure.map_addHaar_smul (volume : Measure ℝ) ha.ne'
  rw [hmap]; exact Measure.smul_absolutelyContinuous

private lemma integrable_gaussFreqProd (f : Lp ℂ 2 (volume : Measure ℝ)) {a : ℝ} (ha : 0 < a) :
    Integrable (gaussFreqProd f a) (volume : Measure ℝ) := by
  let c : ℂ := ((a⁻¹ ^ (1 / 2 : ℝ) : ℝ) : ℂ)
  let w' := c • affineLpRep 2 (Aff.mkPair a⁻¹ 0 (inv_pos.mpr ha)) (𝓕 gaussianWavelet)
  have hw_ae : (w' : ℝ → ℂ) =ᵐ[volume] fun ξ : ℝ ↦ gaussSpec (a * ξ) := by
    filter_upwards [Lp.coeFn_smul c
        (affineLpRep 2 (Aff.mkPair a⁻¹ 0 (inv_pos.mpr ha)) (𝓕 gaussianWavelet)),
      affineLpRep_coeFn 2 (Aff.mkPair a⁻¹ 0 (inv_pos.mpr ha)) (𝓕 gaussianWavelet),
      (quasiMeasurePreserving_mul_pos ha).ae_eq_comp fourier_gaussianWavelet] with ξ h1 h2 h3
    dsimp only [Function.comp_def] at h3
    rw [h1, Pi.smul_apply, smul_eq_mul, h2, affineActionFn_apply, Aff.a_inv, Aff.b_inv,
      Aff.a_mkPair, Aff.b_mkPair, ENNReal.toReal_ofNat, inv_inv, neg_zero, zero_mul, add_zero,
      one_div]
    simp only [c, one_div]
    rw [← mul_assoc, ← ofReal_mul, ← Real.mul_rpow (inv_nonneg.mpr ha.le) ha.le,
      inv_mul_cancel₀ ha.ne', Real.one_rpow, ofReal_one, one_mul, h3, gaussSpec]
  exact (Lp.memLp (𝓕 f)).star.integrable_mul ((Lp.memLp w').ae_eq hw_ae)

private lemma memLp_gaussFreqProd (f : Lp ℂ 2 (volume : Measure ℝ)) (a : ℝ) :
    MemLp (gaussFreqProd f a) 2 (volume : Measure ℝ) := by
  have hcont : Continuous fun ξ : ℝ ↦ gaussSpec (a * ξ) := by unfold gaussSpec; fun_prop
  refine (Lp.memLp (𝓕 f)).star.of_le_mul (c := Real.pi ^ (1 / 2 : ℝ))
    ((Lp.aestronglyMeasurable (𝓕 f)).star.mul hcont.aestronglyMeasurable)
    (Eventually.of_forall fun ξ ↦ ?_)
  rw [gaussFreqProd, norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (norm_gaussSpec_le (a * ξ)) (norm_nonneg _)

private lemma normalized_gaussianWavelet_slice_eq_fourier (f : Lp ℂ 2 (volume : Measure ℝ))
    {a : ℝ} (ha : 0 < a) (b : ℝ) :
    normAffSlice (covariantTransformRep (affineLpRep 2) (waveletFiducial gaussianWavelet) f)
      (Aff.mkPair a b ha) = 𝓕 (gaussFreqProd f a) b := by
  dsimp only [normAffSlice]
  rw [Aff.a_mkPair, covariantTransformRep_waveletFiducial isUnitaryRep_affineLpRep,
    ← Lp.inner_fourier_eq, L2.inner_def, Real.fourier_eq', ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [fourier_affineLpRep (Aff.mkPair a b ha) gaussianWavelet,
    (quasiMeasurePreserving_mul_pos ha).ae_eq_comp fourier_gaussianWavelet] with ξ h1 h2
  dsimp only [Function.comp_def] at h2
  rw [h1, Aff.a_mkPair, Aff.b_mkPair, h2, complex_inner_eq, RCLike.inner_apply, conj_trivial,
    smul_eq_mul, gaussFreqProd, gaussSpec]
  have hexp : cexp (-2 * ↑Real.pi * I * ↑b * ↑ξ) = cexp (↑(-2 * Real.pi * (b * ξ)) * I) := by
    congr 1; push_cast; ring
  have hgs : cexp (-↑Real.pi ^ 2 * ↑(a * ξ) ^ 2) = cexp (-↑Real.pi ^ 2 * (↑a * ↑ξ) ^ 2) := by
    push_cast; rfl
  have hpow : ((a ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ((a ^ (1 / 2 : ℝ) : ℝ) : ℂ) = 1 := by
    rw [← ofReal_mul, ← Real.rpow_add ha, neg_add_cancel, Real.rpow_zero, ofReal_one]
  rw [hexp, hgs]
  linear_combination (cexp (↑(-2 * Real.pi * (b * ξ)) * I) *
    (star (((𝓕 f : Lp ℂ 2 volume) : ℝ → ℂ) ξ) *
      (((Real.pi ^ (1 / 2 : ℝ) : ℝ) : ℂ) * cexp (-↑Real.pi ^ 2 * (↑a * ↑ξ) ^ 2)))) * hpow

private lemma affHardySliceFn_gaussianMotherWavelet_pos
    (f₁ f₂ : Lp ℂ 2 (volume : Measure ℝ)) {a : ℝ} (ha : 0 < a) :
    affHardySliceFn (normAffSlice (covariantTransformRep (affineLpRep 2)
        (waveletFiducial gaussianWavelet) f₁))
      (normAffSlice (covariantTransformRep (affineLpRep 2) (waveletFiducial gaussianWavelet) f₂))
      a =
    ∫ ξ : ℝ, ⟪((𝓕 f₁ : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ,
        ((𝓕 f₂ : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ⟫_ℂ *
      ((Real.pi * Real.exp (-2 * Real.pi ^ 2 * (a * ξ) ^ 2) : ℝ) : ℂ) := by
  let u₁ := (memLp_gaussFreqProd f₁ a).toLp (gaussFreqProd f₁ a)
  let u₂ := (memLp_gaussFreqProd f₂ a).toLp (gaussFreqProd f₂ a)
  have h1 : affHardySliceFn (normAffSlice (covariantTransformRep (affineLpRep 2)
        (waveletFiducial gaussianWavelet) f₁))
      (normAffSlice (covariantTransformRep (affineLpRep 2) (waveletFiducial gaussianWavelet) f₂))
      a = ⟪𝓕 u₂, 𝓕 u₁⟫_ℂ := by
    rw [affHardySliceFn_pos _ _ ha, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_fourier_toLp_of_integrable (integrable_gaussFreqProd f₁ ha)
        (memLp_gaussFreqProd f₁ a),
      coeFn_fourier_toLp_of_integrable (integrable_gaussFreqProd f₂ ha)
        (memLp_gaussFreqProd f₂ a)] with b hb₁ hb₂
    rw [normalized_gaussianWavelet_slice_eq_fourier f₁ ha b,
      normalized_gaussianWavelet_slice_eq_fourier f₂ ha b, complex_inner_eq]
    change 𝓕 (gaussFreqProd f₁ a) b * star (𝓕 (gaussFreqProd f₂ a) b) =
      star (((𝓕 u₂ : Lp ℂ 2 volume) : ℝ → ℂ) b) * ((𝓕 u₁ : Lp ℂ 2 volume) : ℝ → ℂ) b
    rw [hb₁, hb₂, mul_comm]
  rw [h1, Lp.inner_fourier_eq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_gaussFreqProd f₁ a).coeFn_toLp,
    (memLp_gaussFreqProd f₂ a).coeFn_toLp] with ξ hξ₁ hξ₂
  change ⟪(u₂ : ℝ → ℂ) ξ, (u₁ : ℝ → ℂ) ξ⟫_ℂ = _
  rw [hξ₁, hξ₂, complex_inner_eq, complex_inner_eq, gaussFreqProd, gaussFreqProd,
    star_mul, star_star]
  have hgs : gaussSpec (a * ξ) * star (gaussSpec (a * ξ)) =
      ((Real.pi * Real.exp (-2 * Real.pi ^ 2 * (a * ξ) ^ 2) : ℝ) : ℂ) := by
    rw [mul_star_self_eq_norm_sq, norm_gaussSpec]; congr 1
    rw [mul_pow, ← Real.rpow_natCast (Real.pi ^ (1 / 2 : ℝ)) 2,
      ← Real.rpow_mul Real.pi_pos.le, ← Real.exp_nat_mul]; norm_num; ring_nf
  linear_combination (star (((𝓕 f₁ : Lp ℂ 2 volume) : ℝ → ℂ) ξ) *
    ((𝓕 f₂ : Lp ℂ 2 volume) : ℝ → ℂ) ξ) * hgs

/-- Genuine Gaussian mother-wavelet Hardy resolution of the identity on all of `L²(ℝ)`:
taking `gaussianWavelet` (`x ↦ e^{-x²}`) as the mother wavelet, the `a^{-1/2}`-normalized
covariant transforms satisfy `HasAffHardyPairing` with limit `π * ⟪f₁, f₂⟫_ℂ` for all
`f₁, f₂ ∈ L²(ℝ)`. -/
theorem hasAffHardyPairing_gaussianMotherWavelet (f₁ f₂ : Lp ℂ 2 (volume : Measure ℝ)) :
    let G_norm : Lp ℂ 2 (volume : Measure ℝ) → Aff → ℂ := fun f g ↦
      ((g.a ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        covariantTransformRep (affineLpRep 2) (waveletFiducial gaussianWavelet) f g
    HasAffHardyPairing (G_norm f₁) (G_norm f₂) ((Real.pi : ℂ) * ⟪f₁, f₂⟫_ℂ) := by
  intro G_norm; refine ⟨eventually_nhdsWithin_of_forall fun a _ ha ↦ ?_, ?_⟩
  · refine ((Lp.memLp (𝓕 ((memLp_gaussFreqProd f₁ a).toLp _))).integrable_mul
        (Lp.memLp (𝓕 ((memLp_gaussFreqProd f₂ a).toLp _))).star).congr ?_
    filter_upwards [coeFn_fourier_toLp_of_integrable (integrable_gaussFreqProd f₁ ha)
        (memLp_gaussFreqProd f₁ a),
      coeFn_fourier_toLp_of_integrable (integrable_gaussFreqProd f₂ ha)
        (memLp_gaussFreqProd f₂ a)] with b hb₁ hb₂
    simp only [Pi.mul_apply, Pi.star_apply, hb₁, hb₂,
      ← normalized_gaussianWavelet_slice_eq_fourier f₁ ha b,
      ← normalized_gaussianWavelet_slice_eq_fourier f₂ ha b]; rfl
  · let F (a ξ : ℝ) : ℂ := ⟪((𝓕 f₁ : Lp ℂ 2 volume) : ℝ → ℂ) ξ,
      ((𝓕 f₂ : Lp ℂ 2 volume) : ℝ → ℂ) ξ⟫_ℂ *
      ((Real.pi * Real.exp (-2 * Real.pi ^ 2 * (a * ξ) ^ 2) : ℝ) : ℂ)
    let F₀ (ξ : ℝ) : ℂ := ⟪((𝓕 f₁ : Lp ℂ 2 volume) : ℝ → ℂ) ξ,
      ((𝓕 f₂ : Lp ℂ 2 volume) : ℝ → ℂ) ξ⟫_ℂ * (Real.pi : ℂ)
    let bound (ξ : ℝ) : ℝ := Real.pi * (‖((𝓕 f₁ : Lp ℂ 2 volume) : ℝ → ℂ) ξ‖ *
      ‖((𝓕 f₂ : Lp ℂ 2 volume) : ℝ → ℂ) ξ‖)
    have hdom := tendsto_integral_filter_of_dominated_convergence (l := 𝓝[>] (0 : ℝ))
      (F := F) (f := F₀) bound
      (Eventually.of_forall fun a ↦ AEStronglyMeasurable.mul (by
        simp_rw [complex_inner_eq]
        exact (Lp.aestronglyMeasurable (𝓕 f₁)).star.mul (Lp.aestronglyMeasurable (𝓕 f₂)))
        (by fun_prop : Continuous fun ξ : ℝ ↦
          ((Real.pi * Real.exp (-2 * Real.pi ^ 2 * (a * ξ) ^ 2) : ℝ) : ℂ)).aestronglyMeasurable)
      (Eventually.of_forall fun a ↦ Eventually.of_forall fun ξ ↦ by
        dsimp only [F, bound]
        rw [norm_mul, complex_inner_eq, norm_mul, norm_star, Complex.norm_real,
          Real.norm_of_nonneg (mul_nonneg Real.pi_pos.le (Real.exp_nonneg _)),
          mul_comm _ (Real.pi * _), mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (Real.pi * (a * ξ))]))) Real.pi_pos.le)
      (((Lp.memLp (𝓕 f₁)).norm.integrable_mul (Lp.memLp (𝓕 f₂)).norm).const_mul Real.pi)
      (Eventually.of_forall fun ξ ↦ ((show F 0 ξ = F₀ ξ by simp [F, F₀]) ▸
        (by fun_prop : Continuous fun a : ℝ ↦ F a ξ).continuousAt.tendsto).mono_left
        nhdsWithin_le_nhds)
    rw [show ∫ ξ : ℝ, F₀ ξ = (Real.pi : ℂ) * ⟪f₁, f₂⟫_ℂ by
      dsimp only [F₀]; simp_rw [mul_comm _ (Real.pi : ℂ)]
      rw [integral_const_mul, ← L2.inner_def, Lp.inner_fourier_eq]] at hdom
    exact hdom.congr' (eventually_nhdsWithin_of_forall fun a ha ↦
      (affHardySliceFn_gaussianMotherWavelet_pos f₁ f₂ ha).symm)

/-- `ℂ`-linear mother-wavelet companion (`waveletFiducialLeft gaussianWavelet`) of
`hasAffHardyPairing_gaussianMotherWavelet`, converging to `π * ⟪f₂, f₁⟫_ℂ`. -/
theorem hasAffHardyPairing_gaussianMotherWaveletLeft (f₁ f₂ : Lp ℂ 2 (volume : Measure ℝ)) :
    let G_norm : Lp ℂ 2 (volume : Measure ℝ) → Aff → ℂ := fun f g ↦
      ((g.a ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        covariantTransformRep (affineLpRep 2) (waveletFiducialLeft gaussianWavelet) f g
    HasAffHardyPairing (G_norm f₁) (G_norm f₂) ((Real.pi : ℂ) * ⟪f₂, f₁⟫_ℂ) :=
  (hasAffHardyPairing_waveletFiducialLeft_iff gaussianWavelet f₁ f₂ _).mpr
    (hasAffHardyPairing_gaussianMotherWavelet f₂ f₁)

/-- Exact unit-constant `Aff` Hardy resolution of the identity on all of `L²(ℝ)` for the
non-admissible normalized Gaussian mother wavelet `normalizedGaussianWavelet`
(`π^{-1/2} e^{-x²}`). -/
theorem hasAffHardyPairing_normalizedGaussianWavelet (f₁ f₂ : Lp ℂ 2 (volume : Measure ℝ)) :
    let G_norm : Lp ℂ 2 (volume : Measure ℝ) → Aff → ℂ := fun f g ↦
      ((g.a ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        covariantTransformRep (affineLpRep 2) (waveletFiducial normalizedGaussianWavelet) f g
    HasAffHardyPairing (G_norm f₁) (G_norm f₂) ⟪f₁, f₂⟫_ℂ := by
  intro G_norm
  have hc : normalizedGaussianWavelet = (((Real.sqrt Real.pi)⁻¹ : ℝ) : ℂ) • gaussianWavelet := by
    rw [normalizedGaussianWavelet_def, ← algebraMap_smul ℂ]; rfl
  have h := hasAffHardyPairing_waveletFiducial_smul (((Real.sqrt Real.pi)⁻¹ : ℝ) : ℂ)
    (hasAffHardyPairing_gaussianMotherWavelet f₁ f₂)
  have hnorm : ((‖(((Real.sqrt Real.pi)⁻¹ : ℝ) : ℂ)‖ ^ 2 : ℝ) : ℂ) *
      ((Real.pi : ℂ) * ⟪f₁, f₂⟫_ℂ) = ⟪f₁, f₂⟫_ℂ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow,
      Real.sq_sqrt Real.pi_pos.le, ← mul_assoc, ← ofReal_mul, inv_mul_cancel₀ Real.pi_ne_zero,
      ofReal_one, one_mul]
  rwa [← hc, hnorm] at h

/-- `ℂ`-linear mother-wavelet companion (`waveletFiducialLeft normalizedGaussianWavelet`) yielding
`⟪f₂, f₁⟫_ℂ` on all of `L²(ℝ)`. -/
theorem hasAffHardyPairing_normalizedGaussianWaveletLeft (f₁ f₂ : Lp ℂ 2 (volume : Measure ℝ)) :
    let G_norm : Lp ℂ 2 (volume : Measure ℝ) → Aff → ℂ := fun f g ↦
      ((g.a ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        covariantTransformRep (affineLpRep 2)
          (waveletFiducialLeft normalizedGaussianWavelet) f g
    HasAffHardyPairing (G_norm f₁) (G_norm f₂) ⟪f₂, f₁⟫_ℂ :=
  (hasAffHardyPairing_waveletFiducialLeft_iff normalizedGaussianWavelet f₁ f₂ _).mpr
    (hasAffHardyPairing_normalizedGaussianWavelet f₂ f₁)

/-- For the single Cauchy mother wavelet `cauchyMotherWavelet = (2π i)⁻¹ • cauchyMinusWavelet`,
the `ℂ`-linear wavelet transform equals `- 𝒲₂(F_+)`. -/
theorem covariantTransformRep_waveletFiducialLeft_cauchyMotherWavelet
    (f : Lp ℂ 2 (volume : Measure ℝ)) (g : Aff) :
    covariantTransformRep (affineLpRep 2) (waveletFiducialLeft cauchyMotherWavelet) f g =
      -covariantTransformRep (affineLpRep 2)
        (cauchyPlusFunctional 2 ENNReal.ofNat_ne_top) f g := by
  rw [covariantTransformRep_apply, covariantTransformRep_apply, waveletFiducialLeft_apply,
    cauchyMotherWavelet_def, inner_smul_left, cauchyPlusFunctional_eq_inner_cauchyMinusWavelet]
  have hst : (starRingEnd ℂ) ((2 * (Real.pi : ℂ) * I)⁻¹) = -((2 * (Real.pi : ℂ) * I)⁻¹) := by
    rw [map_inv₀, map_mul, map_mul, map_ofNat, conj_ofReal, conj_I, mul_neg, inv_neg]
  rw [hst, neg_mul]

/-- Single Cauchy mother-wavelet (`w₀(x) = (2π i (x + i))⁻¹`) Hardy pairing on `L²(ℝ)`: for all
`f₁, f₂ ∈ L²(ℝ)`, the `a^{-1/2}`-normalized covariant transforms satisfy `HasAffHardyPairing`
with limit `⟪hardyPlusProj f₂, hardyPlusProj f₁⟫_ℂ`. -/
theorem hasAffHardyPairing_cauchyMotherWavelet (f₁ f₂ : Lp ℂ 2 (volume : Measure ℝ)) :
    let C_norm : Lp ℂ 2 (volume : Measure ℝ) → Aff → ℂ := fun f g ↦
      ((g.a ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        covariantTransformRep (affineLpRep 2) (waveletFiducialLeft cauchyMotherWavelet) f g
    HasAffHardyPairing (C_norm f₁) (C_norm f₂) ⟪hardyPlusProj f₂, hardyPlusProj f₁⟫_ℂ := by
  intro C_norm
  let Fdiff : StrongDual ℂ (Lp ℂ 2 (volume : Measure ℝ)) :=
    cauchyPlusFunctional 2 ENNReal.ofNat_ne_top - cauchyMinusFunctional 2 ENNReal.ofNat_ne_top
  have hC (f : Lp ℂ 2 (volume : Measure ℝ)) (g : Aff) : C_norm f g =
      -normAffSlice (covariantTransformRep (affineLpRep 2) Fdiff (hardyPlusProj f)) g := by
    dsimp only [C_norm, normAffSlice]
    have hsub : covariantTransformRep (affineLpRep 2) Fdiff (hardyPlusProj f) g =
        covariantTransformRep (affineLpRep 2)
          (cauchyPlusFunctional 2 ENNReal.ofNat_ne_top) f g := by
      simp only [covariantTransformRep_apply, Fdiff, sub_apply,
        affineLpRep_comm_hardyPlusProj, cauchyPlusFunctional_hardyPlusProj,
        cauchyMinusFunctional_hardyPlusProj, sub_zero]
    rw [covariantTransformRep_waveletFiducialLeft_cauchyMotherWavelet, ← hsub, mul_neg]
  simpa only [one_mul] using hasAffHardyPairing_of_integrand_const_mul (c := 1)
    (fun ha b ↦ by rw [one_mul, hC f₁ _, hC f₂ _, star_neg, neg_mul_neg])
    (hasAffHardyPairing_cauchySub (hardyPlusProj f₁) (hardyPlusProj f₂))

/-- Single Cauchy mother-wavelet (`w₀(x) = (2π i (x + i))⁻¹`) Hardy resolution of the identity on
`H²₊(ℝ)` (Example 31, Eq. (15), `covariant-transfrom.tex:865-900`): for all
`f₁, f₂ ∈ hardyPlusSubspace`, the `a^{-1/2}`-normalized covariant transforms satisfy
`HasAffHardyPairing` with limit `⟪f₂, f₁⟫_ℂ`. -/
theorem hasAffHardyPairing_cauchyMotherWavelet_hardyPlus
    {f₁ f₂ : Lp ℂ 2 (volume : Measure ℝ)}
    (hf₁ : f₁ ∈ hardyPlusSubspace) (hf₂ : f₂ ∈ hardyPlusSubspace) :
    let C_norm : Lp ℂ 2 (volume : Measure ℝ) → Aff → ℂ := fun f g ↦
      ((g.a ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        covariantTransformRep (affineLpRep 2) (waveletFiducialLeft cauchyMotherWavelet) f g
    HasAffHardyPairing (C_norm f₁) (C_norm f₂) ⟪f₂, f₁⟫_ℂ := by
  simpa only [(mem_hardyPlusSubspace_iff f₁).mp hf₁, (mem_hardyPlusSubspace_iff f₂).mp hf₂] using
    hasAffHardyPairing_cauchyMotherWavelet f₁ f₂

/-- Unnormalized `(x + i)⁻¹` (`cauchyMinusWavelet`) companion of
`hasAffHardyPairing_cauchyMotherWavelet_hardyPlus` on `H²₊(ℝ)`, yielding `(4 π²) * ⟪f₂, f₁⟫_ℂ`. -/
theorem hasAffHardyPairing_cauchyMinusWavelet_hardyPlus
    {f₁ f₂ : Lp ℂ 2 (volume : Measure ℝ)}
    (hf₁ : f₁ ∈ hardyPlusSubspace) (hf₂ : f₂ ∈ hardyPlusSubspace) :
    let C_raw : Lp ℂ 2 (volume : Measure ℝ) → Aff → ℂ := fun f g ↦
      ((g.a ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        covariantTransformRep (affineLpRep 2) (waveletFiducialLeft cauchyMinusWavelet) f g
    HasAffHardyPairing (C_raw f₁) (C_raw f₂) (((4 * Real.pi ^ 2 : ℝ) : ℂ) * ⟪f₂, f₁⟫_ℂ) := by
  rw [hasAffHardyPairing_waveletFiducialLeft_iff]
  have hsmul := hasAffHardyPairing_waveletFiducial_smul (2 * (Real.pi : ℂ) * I)
    ((hasAffHardyPairing_waveletFiducialLeft_iff cauchyMotherWavelet f₁ f₂ _).mp
      (hasAffHardyPairing_cauchyMotherWavelet_hardyPlus hf₁ hf₂))
  have hc : (2 * (Real.pi : ℂ) * I) • cauchyMotherWavelet = cauchyMinusWavelet := by
    rw [cauchyMotherWavelet_def, smul_smul, mul_inv_cancel₀
      (mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero),
      one_smul]
  have hnorm : ‖(2 * (Real.pi : ℂ) * I : ℂ)‖ ^ 2 = 4 * Real.pi ^ 2 := by
    simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, norm_I, mul_one]; ring
  rwa [hc, hnorm] at hsmul

/-- The `a⁻¹`-weighted `Aff` Hardy boundary pairing (Example 31, Eq. (15),
`covariant-transfrom.tex:865-900`) `lim_{a → 0⁺} a⁻¹ ∫_ℝ F₁(a, b) star(F₂(a, b)) db`, expressed
via `a^{-1/2}` slice normalization so it is strictly invariant under left translation and dilation.
-/
noncomputable def affWeightedHardyPairing (F₁ F₂ : Aff → ℂ) : ℂ :=
  affHardyPairing (fun g ↦ ((g.a ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * F₁ g)
    (fun g ↦ ((g.a ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * F₂ g)

theorem affWeightedHardyPairing_def (F₁ F₂ : Aff → ℂ) :
    affWeightedHardyPairing F₁ F₂ =
      affHardyPairing (fun g ↦ ((g.a ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * F₁ g)
        (fun g ↦ ((g.a ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * F₂ g) := by rfl

theorem HasAffHardyPairing.affWeightedHardyPairing_eq {F₁ F₂ : Aff → ℂ} {L : ℂ}
    (h : HasAffHardyPairing (fun g ↦ ((g.a ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * F₁ g)
      (fun g ↦ ((g.a ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * F₂ g) L) :
    affWeightedHardyPairing F₁ F₂ = L := h.affHardyPairing_eq

private lemma normAffSlice_leftRegularAction (g₀ : Aff) (F : Aff → ℂ) :
    normAffSlice (leftRegularAction g₀ F) =
      fun h ↦ ((g₀.a ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * leftRegularAction g₀ (normAffSlice F) h := by
  ext h; dsimp only [normAffSlice]; rw [leftRegularAction_apply, leftRegularAction_apply]
  dsimp only [normAffSlice]
  have hmul : h.a = g₀.a * (g₀⁻¹ * h).a := by simp [← mul_assoc, mul_inv_cancel₀ g₀.a_ne_zero]
  rw [show h.a ^ (-(1 / 2 : ℝ)) = g₀.a ^ (-(1 / 2 : ℝ)) * (g₀⁻¹ * h).a ^ (-(1 / 2 : ℝ)) by
    conv_lhs => rw [hmul]; exact Real.mul_rpow g₀.a_pos.le (g₀⁻¹ * h).a_pos.le,
    ofReal_mul, mul_assoc]

private lemma hasAffHardyPairing_normAffSlice_leftRegular (g₀ : Aff) {F₁ F₂ : Aff → ℂ} {L : ℂ}
    (h : HasAffHardyPairing (normAffSlice F₁) (normAffSlice F₂) L) :
    HasAffHardyPairing (normAffSlice (leftRegularAction g₀ F₁))
      (normAffSlice (leftRegularAction g₀ F₂)) L := by
  rw [normAffSlice_leftRegularAction, normAffSlice_leftRegularAction]
  exact hasAffHardyPairing_normalized_invariant g₀ h

/-- Left-invariant space of functions `F : Aff → ℂ` whose `a^{-1/2}`-normalized horizontal slices
eventually represent `L²(ℝ)` elements converging in `L²(ℝ)` as `a → 0⁺`. -/
def affHardyL2Domain : Set (Aff → ℂ) :=
  { F : Aff → ℂ | ∃ (f : Lp ℂ 2 (volume : Measure ℝ)) (u : ℝ → Lp ℂ 2 (volume : Measure ℝ)),
    (∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ ha : 0 < a,
      (u a : ℝ → ℂ) =ᵐ[volume] fun b : ℝ ↦
        ((a ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * F (Aff.mkPair a b ha)) ∧
    Tendsto u (𝓝[>] 0) (𝓝 f) }

/-- Every `L²(ℝ)` Cauchy-jump covariant transform belongs to `affHardyL2Domain`. -/
theorem covariantTransformRep_cauchySub_mem_affHardyL2Domain (f : Lp ℂ 2 (volume : Measure ℝ)) :
    covariantTransformRep (affineLpRep 2)
      (cauchyPlusFunctional 2 ENNReal.ofNat_ne_top - cauchyMinusFunctional 2 ENNReal.ofNat_ne_top)
      f ∈ affHardyL2Domain :=
  ⟨f, fun a ↦ poissonOp a f, eventually_nhdsWithin_of_forall fun _ _ ha ↦
    (poissonOp_coeFn ha f).mono fun b hb ↦ by
      dsimp only at hb ⊢
      rw [hb, covariantTransformRep_cauchySub_eq_poisson, ENNReal.toReal_ofNat, Aff.a_mkPair,
        Aff.b_mkPair, ← mul_assoc, ← ofReal_mul, ← Real.rpow_add ha]; norm_num,
    tendsto_poissonOp_nhdsGT f⟩

/-- Full `Aff`-left-invariance of `affWeightedHardyPairing` on the genuine `L²`-slice convergent
domain `affHardyL2Domain × affHardyL2Domain`. -/
theorem isLeftInvariantPairing_affWeightedHardyPairing :
    IsLeftInvariantPairing affHardyL2Domain affHardyL2Domain affWeightedHardyPairing := by
  have hinv : IsLeftInvariantSubset affHardyL2Domain := by
    rintro g₀ F ⟨f, u, hae, hlim⟩
    refine ⟨affineLpRep 2 g₀ f, fun a ↦ affineLpRep 2 g₀ (u (a / g₀.a)), ?_,
      ((affineLpCLM 2 g₀).continuous.tendsto f).comp (hlim.comp (tendsto_div_nhdsGT_zero g₀.a_pos))⟩
    filter_upwards [(tendsto_div_nhdsGT_zero g₀.a_pos).eventually hae] with a hu ha
    have ha' : 0 < a / g₀.a := div_pos ha g₀.a_pos
    have hqmp : QuasiMeasurePreserving (fun b : ℝ ↦ g₀⁻¹.a * b + g₀⁻¹.b) volume volume :=
      ⟨((measurable_const_mul _).add measurable_const).aemeasurable,
        by rw [map_affine_real_volume g₀]; exact Measure.smul_absolutelyContinuous⟩
    filter_upwards [affineLpRep_coeFn 2 g₀ (u (a / g₀.a)), hqmp.ae_eq_comp (hu ha')] with b hb1 hb2
    dsimp only [Function.comp_def] at hb2
    rw [hb1, affineActionFn_apply, hb2, Aff.a_inv, Aff.b_inv, ENNReal.toReal_ofNat, one_div,
      leftRegularAction_apply,
      show g₀⁻¹ * Aff.mkPair a b ha = Aff.mkPair (a / g₀.a) (g₀.a⁻¹ * b + -g₀.b * g₀.a⁻¹) ha' from
        Aff.ext_ab (by simp [div_eq_inv_mul]) (by simp),
      ← mul_assoc, ← ofReal_mul, Real.inv_rpow g₀.a_pos.le, ← Real.rpow_neg g₀.a_pos.le,
      ← Real.mul_rpow g₀.a_pos.le ha'.le, mul_div_cancel₀ _ g₀.a_ne_zero]
  refine ⟨hinv, hinv, fun g₀ F₁ ⟨_, _, hae₁, hlim₁⟩ F₂ ⟨_, _, hae₂, hlim₂⟩ ↦ ?_⟩
  have hpair : HasAffHardyPairing (normAffSlice F₁) (normAffSlice F₂) _ :=
    hasAffHardyPairing_of_tendsto_L2 hae₁ hae₂ hlim₁ hlim₂
  rw [(hasAffHardyPairing_normAffSlice_leftRegular g₀ hpair).affWeightedHardyPairing_eq,
    hpair.affWeightedHardyPairing_eq]

/-- Weak-sense inverse covariant transform relation for the `Aff` Hardy boundary pairing
(Example 31, Eq. (15), `covariant-transfrom.tex:865-900`) and mother wavelet `v₀ ∈ L²(ℝ)`,
requiring genuine eventual `b`-slice integrability and convergence `HasAffHardyPairing`. -/
def HasAffHardyWeakInverse (v₀ : Lp ℂ 2 (volume : Measure ℝ)) (F : Aff → ℂ)
    (w : Lp ℂ 2 (volume : Measure ℝ)) : Prop :=
  ∀ u : Lp ℂ 2 (volume : Measure ℝ),
    HasAffHardyPairing (fun h : Aff ↦ ((h.a ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * F h)
      (fun h : Aff ↦ ((h.a ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ⟪affineLpRep 2 h v₀, u⟫_ℂ) ⟪u, w⟫_ℂ

theorem hasAffHardyWeakInverse_def (v₀ : Lp ℂ 2 (volume : Measure ℝ)) (F : Aff → ℂ)
    (w : Lp ℂ 2 (volume : Measure ℝ)) :
    HasAffHardyWeakInverse v₀ F w ↔ ∀ u : Lp ℂ 2 (volume : Measure ℝ),
      HasAffHardyPairing (fun h : Aff ↦ ((h.a ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * F h)
        (fun h : Aff ↦ ((h.a ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ⟪affineLpRep 2 h v₀, u⟫_ℂ) ⟪u, w⟫_ℂ :=
  Iff.rfl

theorem HasAffHardyWeakInverse.unique {v₀ : Lp ℂ 2 (volume : Measure ℝ)} {F : Aff → ℂ}
    {w₁ w₂ : Lp ℂ 2 (volume : Measure ℝ)} (h₁ : HasAffHardyWeakInverse v₀ F w₁)
    (h₂ : HasAffHardyWeakInverse v₀ F w₂) : w₁ = w₂ :=
  ext_inner_left ℂ fun u ↦ (h₁ u).unique (h₂ u)

/-- Domain of functions `F : Aff → ℂ` admitting a Riesz weak-inverse vector in `L²(ℝ)` under
`HasAffHardyPairing` with mother wavelet `v₀`. -/
def affHardyReconstructibleSet (v₀ : Lp ℂ 2 (volume : Measure ℝ)) : Set (Aff → ℂ) :=
  {F | ∃ w, HasAffHardyWeakInverse v₀ F w}

/-- The `Aff` Hardy weak-inverse covariant transform `ℳ_{v₀} : (Aff → ℂ) → L²(ℝ)` characterized by
`HasAffHardyPairing (normAffSlice F) (normAffSlice (h ↦ ⟪ρ h v₀, u⟫_ℂ)) ⟪u, ℳ_{v₀} F⟫_ℂ` on
`affHardyReconstructibleSet v₀` (and `0` outside). -/
noncomputable def affHardyWeakInverse (v₀ : Lp ℂ 2 (volume : Measure ℝ)) (F : Aff → ℂ) :
    Lp ℂ 2 (volume : Measure ℝ) := by
  classical exact if h : F ∈ affHardyReconstructibleSet v₀ then h.choose else 0

theorem HasAffHardyWeakInverse.affHardyWeakInverse_eq {v₀ : Lp ℂ 2 (volume : Measure ℝ)}
    {F : Aff → ℂ} {w : Lp ℂ 2 (volume : Measure ℝ)} (hw : HasAffHardyWeakInverse v₀ F w) :
    affHardyWeakInverse v₀ F = w := by
  classical
  have hmem : F ∈ affHardyReconstructibleSet v₀ := ⟨w, hw⟩
  exact (show HasAffHardyWeakInverse v₀ F (affHardyWeakInverse v₀ F) by
    simpa [affHardyWeakInverse, hmem] using hmem.choose_spec).unique hw

private lemma hasAffHardyWeakInverse_leftRegular {v₀ : Lp ℂ 2 (volume : Measure ℝ)} {F : Aff → ℂ}
    {w : Lp ℂ 2 (volume : Measure ℝ)} (g : Aff) (hw : HasAffHardyWeakInverse v₀ F w) :
    HasAffHardyWeakInverse v₀ (leftRegularAction g F) (affineLpRep 2 g w) := fun u ↦ by
  have horb (h : Aff) : ⟪affineLpRep 2 h v₀, u⟫_ℂ =
      leftRegularAction g (fun h' : Aff ↦ ⟪affineLpRep 2 h' v₀, affineLpRep 2 g⁻¹ u⟫_ℂ) h := by
    rw [leftRegularAction_apply]
    rw [show affineLpRep 2 (g⁻¹ * h) v₀ = affineLpRep 2 g⁻¹ (affineLpRep 2 h v₀) by simp,
      affineLpRep_inner]
  rw [← isUnitaryRep_affineLpRep.inner_inv_left g u w]
  simpa only [horb] using hasAffHardyPairing_normAffSlice_leftRegular g (hw (affineLpRep 2 g⁻¹ u))

/-- Left-invariance of `affHardyReconstructibleSet v₀` under `leftRegularAction`. -/
theorem isLeftInvariantSubset_affHardyReconstructibleSet (v₀ : Lp ℂ 2 (volume : Measure ℝ)) :
    IsLeftInvariantSubset (affHardyReconstructibleSet v₀) :=
  fun g _ ⟨w, hw⟩ ↦ ⟨affineLpRep 2 g w, hasAffHardyWeakInverse_leftRegular g hw⟩

/-- Weak-inverse covariant transform intertwining for `affHardyWeakInverse`:
`ℳ_{v₀}(Λ(g) F) = ρ₂(g)(ℳ_{v₀} F)` for all `g : Aff` and `F ∈ affHardyReconstructibleSet v₀`. -/
theorem affHardyWeakInverse_intertwines (v₀ : Lp ℂ 2 (volume : Measure ℝ)) (g : Aff)
    {F : Aff → ℂ} (hF : F ∈ affHardyReconstructibleSet v₀) :
    affHardyWeakInverse v₀ (leftRegularAction g F) =
      affineLpRep 2 g (affHardyWeakInverse v₀ F) := by
  rcases hF with ⟨w, hw⟩
  rw [(hasAffHardyWeakInverse_leftRegular g hw).affHardyWeakInverse_eq, hw.affHardyWeakInverse_eq]

private lemma affHardyWeakInverse_waveletFiducialLeft_eq (v₀ f w : Lp ℂ 2 (volume : Measure ℝ))
    (hp : ∀ u : Lp ℂ 2 (volume : Measure ℝ),
      HasAffHardyPairing (normAffSlice (covariantTransformRep (affineLpRep 2)
          (waveletFiducialLeft v₀) f))
        (normAffSlice (covariantTransformRep (affineLpRep 2) (waveletFiducialLeft v₀) u))
        ⟪u, w⟫_ℂ) :
    affHardyWeakInverse v₀
      (covariantTransformRep (affineLpRep 2) (waveletFiducialLeft v₀) f) = w := by
  refine HasAffHardyWeakInverse.affHardyWeakInverse_eq fun u ↦ ?_
  have horb (h : Aff) : ⟪affineLpRep 2 h v₀, u⟫_ℂ =
      covariantTransformRep (affineLpRep 2) (waveletFiducialLeft v₀) u h :=
    (covariantTransformRep_waveletFiducialLeft isUnitaryRep_affineLpRep v₀ u h).symm
  simpa only [horb] using hp u

/-- Weak-inverse reconstruction for the unnormalized Gaussian mother wavelet `gaussianWavelet`
(`e^{-x²}`): `affHardyWeakInverse` recovers `π • f` for every `f ∈ L²(ℝ)`. -/
theorem affHardyWeakInverse_gaussianWavelet (f : Lp ℂ 2 (volume : Measure ℝ)) :
    affHardyWeakInverse gaussianWavelet
      (covariantTransformRep (affineLpRep 2) (waveletFiducialLeft gaussianWavelet) f) =
      (Real.pi : ℂ) • f :=
  affHardyWeakInverse_waveletFiducialLeft_eq gaussianWavelet f ((Real.pi : ℂ) • f) fun u ↦ by
    simpa only [inner_smul_right] using hasAffHardyPairing_gaussianMotherWaveletLeft f u

/-- Exact weak-inverse reconstruction of the identity on all of `L²(ℝ)` from the non-admissible
normalized Gaussian mother wavelet `normalizedGaussianWavelet` (`π^{-1/2} e^{-x²}`). -/
theorem affHardyWeakInverse_normalizedGaussianWavelet (f : Lp ℂ 2 (volume : Measure ℝ)) :
    affHardyWeakInverse normalizedGaussianWavelet
      (covariantTransformRep (affineLpRep 2) (waveletFiducialLeft normalizedGaussianWavelet) f) =
      f :=
  affHardyWeakInverse_waveletFiducialLeft_eq normalizedGaussianWavelet f f
    (hasAffHardyPairing_normalizedGaussianWaveletLeft f)

/-- Complete single-mother-wavelet Hardy resolution of the identity on `L²(ℝ)` for the
non-admissible Gaussian mother wavelet `normalizedGaussianWavelet` (`π^{-1/2} e^{-x²}`). -/
theorem gaussianMotherWavelet_hardyResolution :
    normalizedGaussianWavelet ≠ 0 ∧ ¬ IsAffAdmissible normalizedGaussianWavelet ∧
      (∀ f₁ f₂ : Lp ℂ 2 (volume : Measure ℝ),
        HasAffHardyPairing
          (fun g ↦ ((g.a ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
            covariantTransformRep (affineLpRep 2)
              (waveletFiducial normalizedGaussianWavelet) f₁ g)
          (fun g ↦ ((g.a ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
            covariantTransformRep (affineLpRep 2)
              (waveletFiducial normalizedGaussianWavelet) f₂ g)
          ⟪f₁, f₂⟫_ℂ) ∧
      (∀ f : Lp ℂ 2 (volume : Measure ℝ),
        affHardyWeakInverse normalizedGaussianWavelet
          (covariantTransformRep (affineLpRep 2)
            (waveletFiducialLeft normalizedGaussianWavelet) f) = f) :=
  ⟨normalizedGaussianWavelet_ne_zero, not_isAffAdmissible_normalizedGaussianWavelet,
    hasAffHardyPairing_normalizedGaussianWavelet, affHardyWeakInverse_normalizedGaussianWavelet⟩

/-- Weak-inverse covariant transform for the single non-admissible Cauchy mother wavelet
`cauchyMotherWavelet` (`(2π i (x + i))⁻¹`): recovers `hardyPlusProj f` for `f ∈ L²(ℝ)`. -/
theorem affHardyWeakInverse_cauchyMotherWavelet (f : Lp ℂ 2 (volume : Measure ℝ)) :
    affHardyWeakInverse cauchyMotherWavelet
      (covariantTransformRep (affineLpRep 2) (waveletFiducialLeft cauchyMotherWavelet) f) =
      hardyPlusProj f :=
  affHardyWeakInverse_waveletFiducialLeft_eq cauchyMotherWavelet f (hardyPlusProj f) fun u ↦ by
    have hadj := ContinuousLinearMap.adjoint_inner_left hardyPlusProj (hardyPlusProj f) u
    rw [hardyPlusProj_adjoint, hardyPlusProj_idemp] at hadj
    simpa only [← hadj] using hasAffHardyPairing_cauchyMotherWavelet f u

/-- Exact weak-inverse reconstruction of the identity on `H²₊(ℝ)` from the single non-admissible
Cauchy mother wavelet `cauchyMotherWavelet` (`(2π i (x + i))⁻¹`). -/
theorem affHardyWeakInverse_cauchyMotherWavelet_hardyPlus {f : Lp ℂ 2 (volume : Measure ℝ)}
    (hf : f ∈ hardyPlusSubspace) :
    affHardyWeakInverse cauchyMotherWavelet
      (covariantTransformRep (affineLpRep 2) (waveletFiducialLeft cauchyMotherWavelet) f) =
      f := by
  rw [affHardyWeakInverse_cauchyMotherWavelet, (mem_hardyPlusSubspace_iff f).mp hf]

end HardyPairing

end Papers.arxiv_1011_3947
