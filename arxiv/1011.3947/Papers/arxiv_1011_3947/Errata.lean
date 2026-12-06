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
public import Papers.arxiv_1011_3947.Core
public import Papers.arxiv_1011_3947.AffineGroup
public import Papers.arxiv_1011_3947.AffineOperators
public import Papers.arxiv_1011_3947.AffineHardy
public import Papers.arxiv_1011_3947.AffineHardyLp
public import Papers.arxiv_1011_3947.AffinePDEAndPairing
public import Papers.arxiv_1011_3947.ContractionModel
public import Papers.arxiv_1011_3947.HomogeneousPairings
public import Papers.arxiv_1011_3947.SL2DiscreteSeries
public import Papers.arxiv_1011_3947.LieAndSL2

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import TauCeti.Analysis.Fourier.LpSpace

/-!
# Verified Counterexamples & Disambiguations for Source Preprint Discrepancies

This module records machine-checked Lean 4 witnesses for typographical and mathematical
discrepancies in the compiled TeX source `covariant-transfrom.tex`
(`arXiv:1011.3947v2`), corresponding 1-to-1 with the entries in `Papers/arxiv-1011.3947/README.md`
(`## Formalization Notes`).

## Main declarations

* `errata_ex7_cauchy_dummyVar`: dummy integration variable `t` vs free variable `x` in
  Eq. (6) (`covariant-transfrom.tex`, line 258).
* `errata_ex7_poisson_add_vs_sub`: sign discrepancy `F_+ + F_-` vs `f_+ - f_-` between Poisson
  and jump formulas (`covariant-transfrom.tex`, lines 275 vs 283).
* `errata_ex7_cauchy_p_eq_one`: `L¹(ℝ)` endpoint failure of `H¹(ℝ²_±)` slice-norm boundedness in
  Example 7 (`covariant-transfrom.tex`, lines 260–264).
* `errata_ex8_bergman_nonholomorphic`: non-holomorphic elements in `L²(ℍ, dx dy)` requiring
  holomorphic Bergman projection in Example 8 (`covariant-transfrom.tex`, line 318).
* `errata_ex11_littlewoodPaley_p_one_inf`: `p = 1` and `p = ∞` endpoint failure of Hilbert-type
  multiplier boundedness in Example 11 (`covariant-transfrom.tex`, lines 345–356).
* `errata_ex18_unnormalized_disc_det`, `errata_ex18_characteristic_resolvent_needed`: missing
  `(1 - |z|²)^{-1/2}` normalization and `(1 - z T^*)⁻¹` resolvent factor in Example 18
  (`covariant-transfrom.tex`, lines 474–485).
* `errata_ex20_cor26_conjugation_slot`: inner-product linearity-slot mismatch between Example 20
  (`line 531`, linear in 2nd slot) and Corollary 26 (`lines 658–665`, conjugate-linear in 2nd slot,
  plus `w` vs `w₀`).
* `errata_prop23_unprimed_shift`: unprimed `g⁻¹` vs primed `g'⁻¹` in Proposition 23
  (`covariant-transfrom.tex`, line 600).
* `errata_cor24_linear_vs_conjugated`: unconjugated `a_j` for `ℂ`-linear fiducials vs `\bar{a}_j`
  for conjugate-linear wavelets in Corollary 24 (`covariant-transfrom.tex`, line 623).
* `errata_ex25_subgroup_typo_and_pde`: `(0, t) ∉ Aff` vs `(1, t)` subgroup typo (`line 632`) and
  `p = 1` prefactor eigenvalue `(L_A - i L_N)(𝒲₁(F_+) f) = 𝒲₁(F_+) f ≠ 0` vs `a⁻¹ 𝒲₁(F_+) f`
  (`line 645`) in Example 25.
* `errata_ex31_hardyPairing_not_dilate_invariant`,
  `errata_ex32_sl2HardyPairing_not_dilate_invariant`: left-dilation scaling factor `a_0 ≠ 1`
  for unweighted boundary Hardy pairings (`covariant-transfrom.tex`, lines 870–875, 911–915).
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Complex
open scoped MatrixGroups InnerProductSpace ENNReal Manifold

namespace Papers.arxiv_1011_3947

/-! ### 1. Example 7 (Eq. (6), line 258): Integration Variable `t` vs Free Variable `x` -/

/-- In `covariant-transfrom.tex` line 258 (Eq. (6)), the integrand denominator is
printed as `x \mp i` (free variable `x`) instead of the dummy integration variable `t \mp i`.
For `f(t) = e^{-t^2}` at `x = 0`, the true Cauchy functional `(2π i)⁻¹ ∫ f(t)/(t - i) dt` differs
from `(2π i)⁻¹ ∫ f(t)/(0 - i) dt`. -/
theorem errata_ex7_cauchy_dummyVar :
    let f : ℝ → ℂ := fun t ↦ Complex.exp (-(t : ℂ) ^ 2)
    (2 * Real.pi * Complex.I)⁻¹ * ∫ t : ℝ, ((t : ℂ) - Complex.I)⁻¹ * f t ≠
      (2 * Real.pi * Complex.I)⁻¹ * ∫ t : ℝ, (((0 : ℂ) - Complex.I)⁻¹ * f t) := by
  intro f heq
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero]
  have hint_eq : (∫ t : ℝ, ((t : ℂ) - Complex.I)⁻¹ * f t) =
      ∫ t : ℝ, (((0 : ℂ) - Complex.I)⁻¹ * f t) :=
    mul_left_cancel₀ (inv_ne_zero hpi) heq
  have hgauss : Integrable (fun t : ℝ ↦ Real.exp (-t ^ 2)) volume := by
    simpa only [neg_one_mul] using integrable_exp_neg_mul_sq one_pos
  have h_int1 : Integrable (fun t : ℝ ↦ ((t : ℂ) - Complex.I)⁻¹ * f t) volume := by
    refine hgauss.mono' ?_ ?_
    · have hc : Continuous (fun t : ℝ ↦ ((t : ℂ) - Complex.I)⁻¹ * f t) := by
        refine Continuous.mul ?_ (by unfold f; fun_prop)
        refine Continuous.inv₀ (by fun_prop) fun t ↦ ?_
        intro h0
        have him := congrArg Complex.im h0
        simp at him
      exact hc.aestronglyMeasurable
    · refine Eventually.of_forall fun t ↦ ?_
      rw [norm_mul]
      have hinv : ‖((t : ℂ) - Complex.I)⁻¹‖ ≤ 1 := by
        rw [norm_inv]
        have hge1 : 1 ≤ ‖(t : ℂ) - Complex.I‖ := by
          have him : |((t : ℂ) - Complex.I).im| ≤ ‖(t : ℂ) - Complex.I‖ :=
            Complex.abs_im_le_norm _
          simpa using him
        exact inv_le_one_of_one_le₀ hge1
      have hfnorm : ‖f t‖ = Real.exp (-t ^ 2) := by
        dsimp [f]
        rw [Complex.norm_exp]
        congr 1
        norm_cast
      rw [hfnorm]
      exact mul_le_of_le_one_left (Real.exp_pos _).le hinv
  have h_int2 : Integrable (fun t : ℝ ↦ (((0 : ℂ) - Complex.I)⁻¹ * f t)) volume := by
    refine (hgauss.const_mul ‖((0 : ℂ) - Complex.I)⁻¹‖).mono' ?_ ?_
    · exact (continuous_const.mul (by unfold f; fun_prop)).aestronglyMeasurable
    · refine Eventually.of_forall fun t ↦ ?_
      rw [norm_mul]
      have hfnorm : ‖f t‖ = Real.exp (-t ^ 2) := by
        dsimp [f]; rw [Complex.norm_exp]; congr 1; norm_cast
      rw [hfnorm]
  have him_eq := congrArg Complex.im hint_eq
  have him1 : (∫ t : ℝ, ((t : ℂ) - Complex.I)⁻¹ * f t).im =
      ∫ t : ℝ, (1 / (t ^ 2 + 1)) * Real.exp (-t ^ 2) := by
    change RCLike.im (∫ t : ℝ, ((t : ℂ) - Complex.I)⁻¹ * f t) = _
    rw [← integral_im h_int1]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    dsimp only
    have hfr : f t = (Real.exp (-t ^ 2) : ℂ) := by
      dsimp [f]; push_cast; rfl
    rw [hfr]
    change (((t : ℂ) - Complex.I)⁻¹ * (Real.exp (-t ^ 2) : ℂ)).im = _
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add,
      Complex.inv_im]
    simp [Complex.normSq_apply]
    ring
  have him2 : (∫ t : ℝ, (((0 : ℂ) - Complex.I)⁻¹ * f t)).im =
      ∫ t : ℝ, Real.exp (-t ^ 2) := by
    change RCLike.im (∫ t : ℝ, (((0 : ℂ) - Complex.I)⁻¹ * f t)) = _
    rw [← integral_im h_int2]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    dsimp only
    have hfr : f t = (Real.exp (-t ^ 2) : ℂ) := by
      dsimp [f]; push_cast; rfl
    rw [hfr]
    change (((0 : ℂ) - Complex.I)⁻¹ * (Real.exp (-t ^ 2) : ℂ)).im = _
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    simp
  rw [him1, him2] at him_eq
  have hint_im1 : Integrable (fun t : ℝ ↦ (1 / (t ^ 2 + 1)) * Real.exp (-t ^ 2)) volume := by
    have h1 := h_int1.im
    have heq_fn : (fun t : ℝ ↦ RCLike.im (((t : ℂ) - Complex.I)⁻¹ * f t)) =
        fun t : ℝ ↦ (1 / (t ^ 2 + 1)) * Real.exp (-t ^ 2) := by
      ext t
      have hfr : f t = (Real.exp (-t ^ 2) : ℂ) := by
        dsimp [f]; push_cast; rfl
      rw [hfr]
      change (((t : ℂ) - Complex.I)⁻¹ * (Real.exp (-t ^ 2) : ℂ)).im = _
      rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add,
        Complex.inv_im]
      simp [Complex.normSq_apply]
      ring
    rwa [heq_fn] at h1
  have hint_diff : Integrable (fun t : ℝ ↦
      Real.exp (-t ^ 2) - (1 / (t ^ 2 + 1)) * Real.exp (-t ^ 2)) volume :=
    hgauss.sub hint_im1
  have hpos : 0 < ∫ t : ℝ, (Real.exp (-t ^ 2) - (1 / (t ^ 2 + 1)) * Real.exp (-t ^ 2)) := by
    rw [integral_pos_iff_support_of_nonneg (fun t ↦ ?_) hint_diff]
    · have hsub : Set.Ioo (1 : ℝ) 2 ⊆ Function.support (fun t : ℝ ↦
          Real.exp (-t ^ 2) - (1 / (t ^ 2 + 1)) * Real.exp (-t ^ 2)) := by
        intro t ht
        rw [Function.mem_support]
        have ht2 : 1 < t ^ 2 + 1 := by nlinarith [ht.1]
        have hlt1 : 1 / (t ^ 2 + 1) < 1 := by rw [div_lt_one (by positivity)]; linarith
        have hexp : 0 < Real.exp (-t ^ 2) := Real.exp_pos _
        nlinarith
      exact lt_of_lt_of_le (by simp) (measure_mono hsub)
    · have hle1 : 1 / (t ^ 2 + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; nlinarith [sq_nonneg t]
      have hnonneg : 0 ≤ (1 - 1 / (t ^ 2 + 1)) * Real.exp (-t ^ 2) :=
        mul_nonneg (sub_nonneg.mpr hle1) (Real.exp_pos _).le
      have heq_sub : Real.exp (-t ^ 2) - 1 / (t ^ 2 + 1) * Real.exp (-t ^ 2) =
          (1 - 1 / (t ^ 2 + 1)) * Real.exp (-t ^ 2) := by ring
      rw [heq_sub]
      exact hnonneg
  rw [integral_sub hgauss hint_im1] at hpos
  linarith

/-! ### 2. Example 7 (lines 275 vs 283): `F_+ + F_-` vs `F_+ - F_-` for the Poisson Integral -/

/-- In `covariant-transfrom.tex` line 275, `F : f ↦ F_+ f + F_- f` is stated to yield the
Poisson integral, whereas line 283 (Eq. (7)) writes `f(z) = f_+(z) - f_-(z)`.
In fact, `F_+ + F_-` yields the conjugate Poisson integral (which vanishes on `gaussianWavelet`
at `(a, b) = (1, 0)`), whereas `F_+ - F_-` yields the positive Poisson integral. -/
theorem errata_ex7_poisson_add_vs_sub :
    covariantTransformRep (affineLpRep 2)
        (cauchyPlusFunctional 2 (by norm_num) + cauchyMinusFunctional 2 (by norm_num))
        gaussianWavelet (Aff.mkPair 1 0 one_pos) = 0 ∧
      poissonIntegral (gaussianWavelet : ℝ → ℂ) 1 0 ≠ 0 := by
  have hgauss : Integrable (fun t : ℝ ↦ Real.exp (-t ^ 2)) volume := by
    simpa only [neg_one_mul] using integrable_exp_neg_mul_sq one_pos
  refine ⟨?_, ?_⟩
  · rw [covariantTransformRep_cauchyAdd_eq_conjugatePoisson (p := 2) (by norm_num)
      gaussianWavelet (Aff.mkPair 1 0 one_pos)]
    simp only [Aff.a_mkPair, Aff.b_mkPair, one_pow, Real.one_rpow, Complex.ofReal_one, one_mul,
      conjugatePoissonIntegral_def, sub_zero]
    suffices hint0 : (∫ y : ℝ, (((y : ℂ) / (((y ^ 2 + 1 : ℝ) : ℂ))) *
        (gaussianWavelet : ℝ → ℂ) y)) = 0 by
      rw [hint0, mul_zero]
    have hae : (fun y : ℝ ↦ (((y : ℂ) / (((y ^ 2 + 1 : ℝ) : ℂ))) *
        (gaussianWavelet : ℝ → ℂ) y)) =ᵐ[volume]
        fun y : ℝ ↦ ((y / (y ^ 2 + 1)) * Real.exp (-y ^ 2) : ℝ) := by
      filter_upwards [memLp_gaussianFun.coeFn_toLp] with y hy
      change (y : ℂ) / (((y ^ 2 + 1 : ℝ) : ℂ)) *
        (memLp_gaussianFun.toLp (fun x : ℝ ↦ Complex.exp (-(x : ℂ) ^ 2)) : ℝ → ℂ) y = _
      rw [hy]
      have hcexp : Complex.exp (-(y : ℂ) ^ 2) = (Real.exp (-y ^ 2) : ℂ) := by
        push_cast; rfl
      rw [hcexp]
      push_cast
      ring
    rw [integral_congr_ae hae, integral_complex_ofReal]
    have hodd : ∫ y : ℝ, (y / (y ^ 2 + 1)) * Real.exp (-y ^ 2) = 0 := by
      have hneg := integral_neg_eq_self
        (fun y : ℝ ↦ (y / (y ^ 2 + 1)) * Real.exp (-y ^ 2)) volume
      have hfn : (fun y : ℝ ↦ ((-y) / ((-y) ^ 2 + 1)) * Real.exp (-(-y) ^ 2)) =
          fun y : ℝ ↦ -((y / (y ^ 2 + 1)) * Real.exp (-y ^ 2)) := by
        ext y; simp only [neg_sq]; ring
      rw [hfn, integral_neg] at hneg
      linarith
    rw [hodd, Complex.ofReal_zero]
  · rw [poissonIntegral_def]
    have hae : (fun y : ℝ ↦ (poissonKernel 1 0 y : ℂ) * (gaussianWavelet : ℝ → ℂ) y) =ᵐ[volume]
        fun y : ℝ ↦ ((poissonKernel 1 0 y * Real.exp (-y ^ 2) : ℝ) : ℂ) := by
      filter_upwards [memLp_gaussianFun.coeFn_toLp] with y hy
      change (poissonKernel 1 0 y : ℂ) *
        (memLp_gaussianFun.toLp (fun x : ℝ ↦ Complex.exp (-(x : ℂ) ^ 2)) : ℝ → ℂ) y = _
      rw [hy]
      have hcexp : Complex.exp (-(y : ℂ) ^ 2) = (Real.exp (-y ^ 2) : ℂ) := by
        push_cast; rfl
      rw [hcexp, Complex.ofReal_mul]
    rw [integral_congr_ae hae, integral_complex_ofReal]
    intro h0
    have hre0 : ∫ y : ℝ, poissonKernel 1 0 y * Real.exp (-y ^ 2) = 0 :=
      Complex.ofReal_eq_zero.mp h0
    have hint : Integrable (fun y : ℝ ↦ poissonKernel 1 0 y * Real.exp (-y ^ 2)) volume := by
      refine hgauss.mono' ?_ ?_
      · exact Measurable.aestronglyMeasurable (by simp only [poissonKernel_def]; fun_prop)
      · refine Eventually.of_forall fun y ↦ ?_
        have hnn : 0 ≤ poissonKernel 1 0 y * Real.exp (-y ^ 2) :=
          mul_nonneg (poissonKernel_nonneg zero_le_one 0 y) (Real.exp_pos _).le
        rw [Real.norm_of_nonneg hnn]
        have hk1 : poissonKernel 1 0 y ≤ 1 := by
          rw [poissonKernel_def, sub_zero, one_pow, one_div]
          have hpi1 : 1 ≤ Real.pi := by linarith [Real.two_le_pi]
          have hden1 : 1 ≤ y ^ 2 + 1 := by nlinarith [sq_nonneg y]
          calc Real.pi⁻¹ * (y ^ 2 + 1)⁻¹ ≤ 1 * 1 :=
                mul_le_mul (inv_le_one_of_one_le₀ hpi1) (inv_le_one_of_one_le₀ hden1)
                  (by positivity) zero_le_one
            _ = 1 := mul_one 1
        exact mul_le_of_le_one_left (Real.exp_pos _).le hk1
    have hpos : 0 < ∫ y : ℝ, poissonKernel 1 0 y * Real.exp (-y ^ 2) := by
      rw [integral_pos_iff_support_of_nonneg
        (fun y ↦ mul_nonneg (poissonKernel_nonneg zero_le_one 0 y) (Real.exp_pos _).le) hint]
      have hsub : Set.Ioo (0 : ℝ) 1 ⊆ Function.support
          (fun y : ℝ ↦ poissonKernel 1 0 y * Real.exp (-y ^ 2)) := by
        intro y _
        rw [Function.mem_support]
        have hkpos : 0 < poissonKernel 1 0 y := by
          rw [poissonKernel_def]; positivity
        exact (mul_pos hkpos (Real.exp_pos _)).ne'
      exact lt_of_lt_of_le (by simp) (measure_mono hsub)
    linarith

/-! ### 3. Example 8 (line 318): Non-Holomorphic Elements in `L²(ℍ, dx dy)` -/

/-- In `covariant-transfrom.tex` line 318 (Example 8), the index `n` is a typo for `k`
(`f_k \in B_n(\mathbb{R}^2_\pm)`), and the ambient space `L²(\mathbb{R}^2_+)` (`BergmanSpace 2`)
strictly contains non-holomorphic elements (`holomorphicBergmanSubspace 2 ≠ ⊤`), witnessed by the
anti-holomorphic function `z ↦ star ((z + i)⁻²)`. -/
theorem errata_ex8_bergman_nonholomorphic :
    holomorphicBergmanSubspace 2 ≠ ⊤ := by
  intro htop
  let w2 := sl2LowestWeight 2 le_rfl
  let conjW2 : BergmanSpace 2 :=
    (Lp.memLp w2).star.toLp (star (w2 : UpperHalfPlane → ℂ))
  have hmem : conjW2 ∈ holomorphicBergmanSubspace 2 := by
    rw [htop]; exact Submodule.mem_top
  rcases hmem with ⟨h, hdiff, hae⟩
  have hae2 : (fun z : UpperHalfPlane ↦ star (((z : ℂ) + Complex.I)⁻¹ ^ 2)) =ᵐ[bergmanMeasure 2]
      fun z : UpperHalfPlane ↦ h (z : ℂ) := by
    filter_upwards [(Lp.memLp w2).star.coeFn_toLp, sl2LowestWeight_ae 2 le_rfl, hae] with z h1 h2 h3
    rw [← h3, h1, Pi.star_apply, h2]
    rfl
  have hcont_lhs : Continuous (fun z : UpperHalfPlane ↦ star (((z : ℂ) + Complex.I)⁻¹ ^ 2)) := by
    refine continuous_star.comp (Continuous.pow ?_ 2)
    refine Continuous.inv₀ (UpperHalfPlane.continuous_coe.add continuous_const) fun z ↦ ?_
    intro h0
    have him := congrArg Complex.im h0
    simp at him
    linarith [z.im_pos]
  have hcont_rhs : Continuous (fun z : UpperHalfPlane ↦ h (z : ℂ)) :=
    hdiff.continuousOn.comp_continuous UpperHalfPlane.continuous_coe fun z ↦ z.2
  have hvol_open : ∀ {U : Set UpperHalfPlane}, IsOpen U → U.Nonempty → 0 < bergmanMeasure 2 U := by
    intro U hU hne
    have hV_open : IsOpen (UpperHalfPlane.coe '' U) :=
      UpperHalfPlane.isOpenEmbedding_coe.isOpenMap U hU
    have hV_sub : UpperHalfPlane.coe '' U ⊆ UpperHalfPlane.upperHalfPlaneSet := by
      rintro _ ⟨w, _, rfl⟩; exact w.2
    have hpre : UpperHalfPlane.coe ⁻¹' (UpperHalfPlane.coe '' U) = U :=
      Set.preimage_image_eq U UpperHalfPlane.coe_injective
    rw [← hpre, measurePreserving_coe_bergmanMeasure_two.measure_preimage
      hV_open.nullMeasurableSet, Measure.restrict_apply hV_open.measurableSet,
      Set.inter_eq_left.mpr hV_sub]
    exact hV_open.measure_pos volume (hne.image _)
  have heq_all : ∀ z : UpperHalfPlane,
      star (((z : ℂ) + Complex.I)⁻¹ ^ 2) = h (z : ℂ) := by
    intro z
    by_contra hne
    let U : Set UpperHalfPlane :=
      {w : UpperHalfPlane | star (((w : ℂ) + Complex.I)⁻¹ ^ 2) ≠ h (w : ℂ)}
    have hU_open : IsOpen U := isOpen_ne_fun hcont_lhs hcont_rhs
    have hU_pos : 0 < bergmanMeasure 2 U := hvol_open hU_open ⟨z, hne⟩
    have hU_null : bergmanMeasure 2 U = 0 := ae_iff.mp hae2
    exact hU_pos.ne' hU_null
  have h1 : HasDerivAt (fun t : ℝ ↦ h (Complex.I + (t : ℂ))) (Complex.I / 4) 0 := by
    have hfun : (fun t : ℝ ↦ h (Complex.I + (t : ℂ))) =
        fun t : ℝ ↦ (((t : ℂ) - 2 * Complex.I)⁻¹) ^ 2 := by
      ext t
      let z : UpperHalfPlane := ⟨Complex.I + (t : ℂ), by simp⟩
      have hz := heq_all z
      dsimp only [z] at hz
      rw [← hz, star_pow, star_inv₀]
      congr 1
      have hc : star ((Complex.I + (t : ℂ)) + Complex.I) = (t : ℂ) - 2 * Complex.I := by
        simp only [map_add, Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
        ring
      rw [hc]
    rw [hfun]
    have hd0 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) - 2 * Complex.I) 1 0 := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).sub_const (2 * Complex.I)
    have hne0 : ((0 : ℝ) : ℂ) - 2 * Complex.I ≠ 0 := by
      intro h0; have him := congrArg Complex.im h0; simp at him
    refine ((hd0.inv hne0).pow 2).congr_deriv ?_
    dsimp only [Complex.ofReal_zero, zero_sub]
    have hinv2 : (-2 * Complex.I : ℂ)⁻¹ = Complex.I / 2 := by
      apply inv_eq_of_mul_eq_one_right
      calc (-2 * Complex.I) * (Complex.I / 2) = -(Complex.I ^ 2) := by ring
        _ = -(-1) := by rw [Complex.I_sq]
        _ = 1 := by ring
    norm_num [hinv2, Complex.I_sq]
    field_simp
    rw [Complex.I_sq]
    ring
  have h2 : HasDerivAt (fun t : ℝ ↦ h (Complex.I + (t : ℂ) * Complex.I)) (1 / 4 : ℂ) 0 := by
    have hev : (fun t : ℝ ↦ h (Complex.I + (t : ℂ) * Complex.I)) =ᶠ[nhds (0 : ℝ)]
        fun t : ℝ ↦ -(((t : ℂ) + 2)⁻¹) ^ 2 := by
      filter_upwards [Ioo_mem_nhds (by norm_num : (-1 / 2 : ℝ) < 0)
        (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
      have him_pos : 0 < (Complex.I + (t : ℂ) * Complex.I).im := by
        simp; linarith [ht.1]
      let z : UpperHalfPlane := ⟨Complex.I + (t : ℂ) * Complex.I, him_pos⟩
      have hz := heq_all z
      dsimp only [z] at hz
      rw [← hz, star_pow, star_inv₀]
      have hc : (Complex.I + (t : ℂ) * Complex.I) + Complex.I = ((t : ℂ) + 2) * Complex.I := by
        ring
      have hconj : (starRingEnd ℂ) ((t : ℂ) + 2) = (t : ℂ) + 2 := by
        rw [map_add, Complex.conj_ofReal, map_ofNat]
      rw [hc, star_mul, Complex.star_def, Complex.conj_I, mul_inv, mul_pow, inv_pow,
        neg_sq, Complex.I_sq, inv_neg, inv_one, hconj]
      ring
    have hd0 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) + 2) 1 0 := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).add_const (2 : ℂ)
    have hne0 : ((0 : ℝ) : ℂ) + 2 ≠ 0 := by norm_num
    have hd1 := ((hd0.inv hne0).pow 2).neg
    refine hd1.congr_of_eventuallyEq hev |>.congr_deriv ?_
    simp only [Complex.ofReal_zero, zero_add]
    norm_num
  have hdiff_I : DifferentiableAt ℂ h Complex.I :=
    hdiff.differentiableAt (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds (by simp))
  have hc1 : HasDerivAt (fun t : ℝ ↦ h (Complex.I + (t : ℂ))) (deriv h Complex.I * 1) 0 := by
    have hg : HasDerivAt (fun t : ℝ ↦ Complex.I + (t : ℂ)) 1 0 := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_add Complex.I
    have hdiff0 : DifferentiableAt ℂ h (Complex.I + ((0 : ℝ) : ℂ)) := by simpa using hdiff_I
    have hcomp := hdiff0.hasDerivAt.comp (0 : ℝ) hg
    have hder0 : deriv h (Complex.I + ((0 : ℝ) : ℂ)) * 1 = deriv h Complex.I * 1 := by simp
    rwa [hder0] at hcomp
  have hc2 : HasDerivAt (fun t : ℝ ↦ h (Complex.I + (t : ℂ) * Complex.I))
      (deriv h Complex.I * Complex.I) 0 := by
    have hg : HasDerivAt (fun t : ℝ ↦ Complex.I + (t : ℂ) * Complex.I) Complex.I 0 := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const Complex.I).const_add
        Complex.I
    have hdiff0 : DifferentiableAt ℂ h (Complex.I + ((0 : ℝ) : ℂ) * Complex.I) := by
      simpa using hdiff_I
    have hcomp := hdiff0.hasDerivAt.comp (0 : ℝ) hg
    have hder0 : deriv h (Complex.I + ((0 : ℝ) : ℂ) * Complex.I) * Complex.I =
        deriv h Complex.I * Complex.I := by simp
    rwa [hder0] at hcomp
  have hd_eq1 : deriv h Complex.I = Complex.I / 4 := by
    have h := hc1.unique h1
    simpa using h
  have hd_eq2 : deriv h Complex.I * Complex.I = 1 / 4 := hc2.unique h2
  rw [hd_eq1] at hd_eq2
  have hcontra : (-1 / 4 : ℂ) = 1 / 4 := by
    calc (-1 / 4 : ℂ) = (Complex.I ^ 2) / 4 := by rw [Complex.I_sq]
      _ = (Complex.I / 4) * Complex.I := by ring
      _ = 1 / 4 := hd_eq2
  norm_num at hcontra

/-! ### 4. Example 18 (lines 474–485): Disc Factor Normalization & Characteristic Function -/

/-- In `covariant-transfrom.tex` lines 483–485, the second matrix factor `[[1, -z], [-z̄, 1]]`
omits the normalization factor `(1 - |z|²)^{-1/2}`: its determinant is `1 - ‖z‖² ≠ 1` whenever
`z ≠ 0`, so it lies outside `SU(1, 1)`. -/
theorem errata_ex18_unnormalized_disc_det (z : ℂ) (hz : z ≠ 0) :
    (Matrix.of ![![(1 : ℂ), -z], ![-star z, 1]]).det ≠ 1 := by
  rw [Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    one_mul, neg_mul, mul_neg, neg_neg]
  intro h1
  have hz0 : z * star z = 0 := by linear_combination -h1
  rw [Complex.star_def, Complex.mul_conj'] at hz0
  have hnorm0 : ‖z‖ ^ 2 = 0 := by exact_mod_cast hz0
  rw [sq_eq_zero_iff, norm_eq_zero] at hnorm0
  exact hz hnorm0

/-- In `covariant-transfrom.tex` line 474,
`[\mathcal{W} T](g) = F(g \cdot T) = -e^{i\phi}\,\Theta_T(z)\,D_T`
with `F = D_{T^*}`: neither `D_{T^*} (g \cdot T)` nor `D_{(g \cdot T)^*}` equals
`-e^{i\phi} \Theta_T(z) D_T` without the right-resolvent factor `(1 - z T^*)⁻¹` (which cancels the
denominator of `\Theta_T(z)`). Witnessed on `H = ℂ` with `T = (1 / 2) • 1`, `φ = 0`, `z = i / 4`. -/
theorem errata_ex18_characteristic_resolvent_needed :
    let T : ℂ →L[ℂ] ℂ := (1 / 2 : ℂ) • (1 : ℂ →L[ℂ] ℂ)
    let z : ℂ := (1 / 4 : ℂ) * Complex.I
    let hz : ‖z‖ < 1 := by simp [z]; norm_num
    let g : SU11 := su11RotDisc 0 z hz
    defectOp T.adjoint * su11Moebius g T ≠
        -(Complex.exp ((0 : ℝ) * Complex.I) • (charFn T z * defectOp T)) ∧
      defectOp (su11Moebius g T).adjoint ≠
        -(Complex.exp ((0 : ℝ) * Complex.I) • (charFn T z * defectOp T)) := by
  intro T z hz g
  have hT_norm : ‖T‖ ≤ 1 := by
    rw [norm_smul]
    calc ‖(1 / 2 : ℂ)‖ * ‖(1 : ℂ →L[ℂ] ℂ)‖ ≤ ‖(1 / 2 : ℂ)‖ * 1 :=
          mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (norm_nonneg _)
      _ ≤ 1 := by norm_num
  have hT_adj : T.adjoint = T := by
    have h12 : (starRingEnd ℂ) (1 / 2 : ℂ) = 1 / 2 := by
      rw [map_div₀, map_one, map_ofNat]
    dsimp [T]
    rw [map_smulₛₗ, ContinuousLinearMap.adjoint_one, h12]
  have hz_star : star z = -(1 / 4 : ℂ) * Complex.I := by
    dsimp [z]
    rw [map_mul, map_div₀, map_one, map_ofNat, Complex.conj_I]
    ring
  have h8mI : (8 - Complex.I : ℂ) ≠ 0 := by
    intro h0; have him := congrArg Complex.im h0; simp at him
  have h8pI : (8 + Complex.I : ℂ) ≠ 0 := by
    intro h0; have him := congrArg Complex.im h0; simp at him
  have hres : Ring.inverse (1 - z • T) = ((8 : ℂ) / (8 - Complex.I)) • (1 : ℂ →L[ℂ] ℂ) := by
    have hmul : (1 - z • T) * (((8 : ℂ) / (8 - Complex.I)) • (1 : ℂ →L[ℂ] ℂ)) = 1 := by
      refine ContinuousLinearMap.ext fun x ↦ ?_
      simp only [mul_apply_eq_comp, sub_apply, one_apply_eq_self, smul_apply, smul_eq_mul, T, z]
      field_simp
      ring
    have hmul' : (((8 : ℂ) / (8 - Complex.I)) • (1 : ℂ →L[ℂ] ℂ)) * (1 - z • T) = 1 := by
      refine ContinuousLinearMap.ext fun x ↦ ?_
      simp only [mul_apply_eq_comp, sub_apply, one_apply_eq_self, smul_apply, smul_eq_mul, T, z]
      field_simp
      ring
    have hu : IsUnit (1 - z • T) :=
      ⟨⟨1 - z • T, ((8 : ℂ) / (8 - Complex.I)) • 1, hmul, hmul'⟩, rfl⟩
    calc Ring.inverse (1 - z • T)
        = Ring.inverse (1 - z • T) *
            ((1 - z • T) * (((8 : ℂ) / (8 - Complex.I)) • (1 : ℂ →L[ℂ] ℂ))) := by
            rw [hmul, mul_one]
      _ = (Ring.inverse (1 - z • T) * (1 - z • T)) *
            (((8 : ℂ) / (8 - Complex.I)) • (1 : ℂ →L[ℂ] ℂ)) := by
            rw [mul_assoc]
      _ = 1 * (((8 : ℂ) / (8 - Complex.I)) • (1 : ℂ →L[ℂ] ℂ)) := by
            rw [Ring.inverse_mul_cancel _ hu]
      _ = ((8 : ℂ) / (8 - Complex.I)) • (1 : ℂ →L[ℂ] ℂ) := one_mul _
  have hres_star : Ring.inverse (1 - star z • T) =
      ((8 : ℂ) / (8 + Complex.I)) • (1 : ℂ →L[ℂ] ℂ) := by
    have hmul : (1 - star z • T) * (((8 : ℂ) / (8 + Complex.I)) • (1 : ℂ →L[ℂ] ℂ)) = 1 := by
      refine ContinuousLinearMap.ext fun x ↦ ?_
      simp only [mul_apply_eq_comp, sub_apply, one_apply_eq_self, smul_apply, smul_eq_mul,
        T, hz_star]
      field_simp
      ring
    have hmul' : (((8 : ℂ) / (8 + Complex.I)) • (1 : ℂ →L[ℂ] ℂ)) * (1 - star z • T) = 1 := by
      refine ContinuousLinearMap.ext fun x ↦ ?_
      simp only [mul_apply_eq_comp, sub_apply, one_apply_eq_self, smul_apply, smul_eq_mul,
        T, hz_star]
      field_simp
      ring
    have hu : IsUnit (1 - star z • T) :=
      ⟨⟨1 - star z • T, ((8 : ℂ) / (8 + Complex.I)) • 1, hmul, hmul'⟩, rfl⟩
    calc Ring.inverse (1 - star z • T)
        = Ring.inverse (1 - star z • T) *
            ((1 - star z • T) * (((8 : ℂ) / (8 + Complex.I)) • (1 : ℂ →L[ℂ] ℂ))) := by
            rw [hmul, mul_one]
      _ = (Ring.inverse (1 - star z • T) * (1 - star z • T)) *
            (((8 : ℂ) / (8 + Complex.I)) • (1 : ℂ →L[ℂ] ℂ)) := by
            rw [mul_assoc]
      _ = 1 * (((8 : ℂ) / (8 + Complex.I)) • (1 : ℂ →L[ℂ] ℂ)) := by
            rw [Ring.inverse_mul_cancel _ hu]
      _ = ((8 : ℂ) / (8 + Complex.I)) • (1 : ℂ →L[ℂ] ℂ) := one_mul _
  have hmoeb : su11Moebius g T =
      ((2 * (2 - Complex.I)) / (8 + Complex.I)) • (1 : ℂ →L[ℂ] ℂ) := by
    rw [su11Moebius_su11RotDisc, hres_star]
    refine ContinuousLinearMap.ext fun x ↦ ?_
    simp only [smul_apply, mul_apply_eq_comp, sub_apply, one_apply_eq_self, smul_eq_mul, T, z,
      Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul]
    field_simp
    ring
  have hchar_id := (charFn_mul_defectOp (0 : ℝ) hz hT_norm).2
  have hchar_rhs : -(Complex.exp ((0 : ℝ) * Complex.I) • (charFn T z * defectOp T)) =
      ((2 * (2 - Complex.I)) / (8 - Complex.I)) • defectOp T := by
    rw [← hchar_id, hmoeb, hT_adj, hres, hz_star]
    refine ContinuousLinearMap.ext fun x ↦ ?_
    simp only [mul_apply_eq_comp, smul_apply, sub_apply, one_apply_eq_self, smul_eq_mul, T]
    have hx : ((8 : ℂ) / (8 - Complex.I)) *
        ((2 * (2 - Complex.I) / (8 + Complex.I)) *
          (x - -(1 / 4 : ℂ) * Complex.I * ((1 / 2 : ℂ) * x))) =
        ((2 * (2 - Complex.I)) / (8 - Complex.I)) • x := by
      rw [smul_eq_mul]
      field_simp
      ring
    rw [hx, (defectOp ((1 / 2 : ℂ) • (1 : ℂ →L[ℂ] ℂ))).map_smul, smul_eq_mul]
  have hD_sq : defectOp T * defectOp T = (3 / 4 : ℂ) • (1 : ℂ →L[ℂ] ℂ) := by
    rw [defectOp_sq hT_norm, hT_adj]
    refine ContinuousLinearMap.ext fun x ↦ ?_
    simp only [sub_apply, one_apply_eq_self, mul_apply_eq_comp, smul_apply, smul_eq_mul, T]
    ring
  have hD_ne : defectOp T ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hD_sq
    have happ := congrArg (fun S : ℂ →L[ℂ] ℂ ↦ S 1) hD_sq
    simp only [zero_apply, smul_apply, one_apply_eq_self, smul_eq_mul, mul_one] at happ
    norm_num at happ
  rw [hchar_rhs]
  refine ⟨?_, ?_⟩
  · rw [hmoeb, hT_adj]
    intro heq
    have hsub : (((2 * (2 - Complex.I)) / (8 + Complex.I) -
        (2 * (2 - Complex.I)) / (8 - Complex.I)) • defectOp T) = 0 := by
      refine ContinuousLinearMap.ext fun x ↦ ?_
      have hx := congrArg (fun S : ℂ →L[ℂ] ℂ ↦ S x) heq
      simp only [mul_apply_eq_comp, smul_apply, one_apply_eq_self, zero_apply,
        smul_eq_mul] at hx ⊢
      rw [← smul_eq_mul ((2 * (2 - Complex.I)) / (8 + Complex.I)),
        (defectOp T).map_smul, smul_eq_mul] at hx
      linear_combination hx
    have hcoeff : (2 * (2 - Complex.I)) / (8 + Complex.I) -
        (2 * (2 - Complex.I)) / (8 - Complex.I) ≠ 0 := by
      intro h0
      have h1 : 2 * (2 - Complex.I) * (8 - Complex.I) -
          2 * (2 - Complex.I) * (8 + Complex.I) = 0 := by
        have hmul := congrArg (fun w : ℂ ↦ w * (8 + Complex.I) * (8 - Complex.I)) h0
        field_simp at hmul
        linear_combination hmul
      have him := congrArg Complex.im h1
      simp at him
      norm_num at him
    exact hD_ne ((smul_eq_zero.mp hsub).resolve_left hcoeff)
  · intro heq
    have happ := congrArg (fun S : ℂ →L[ℂ] ℂ ↦ S 1) heq
    have hB_norm : ‖su11Moebius g T‖ ≤ 1 := by
      rw [hmoeb, norm_smul]
      have hbn : ‖(2 * (2 - Complex.I)) / (8 + Complex.I)‖ ≤ 1 := by
        rw [norm_div]
        have hn1 : ‖(2 * (2 - Complex.I) : ℂ)‖ ≤ 6 := by
          rw [norm_mul, Complex.norm_ofNat]
          have h2i : ‖(2 - Complex.I : ℂ)‖ ≤ 3 := by
            calc ‖(2 - Complex.I : ℂ)‖ ≤ ‖(2 : ℂ)‖ + ‖Complex.I‖ := norm_sub_le _ _
              _ = 3 := by norm_num
          nlinarith [norm_nonneg (2 - Complex.I : ℂ)]
        have hn2 : 6 ≤ ‖(8 + Complex.I : ℂ)‖ := by
          calc (6 : ℝ) ≤ |(8 + Complex.I : ℂ).re| := by simp; norm_num
            _ ≤ ‖(8 + Complex.I : ℂ)‖ := Complex.abs_re_le_norm _
        rw [div_le_one (by linarith)]
        linarith
      calc ‖(2 * (2 - Complex.I)) / (8 + Complex.I)‖ * ‖(1 : ℂ →L[ℂ] ℂ)‖
          ≤ 1 * 1 := mul_le_mul hbn ContinuousLinearMap.norm_id_le (norm_nonneg _) zero_le_one
        _ = 1 := mul_one 1
    have hD_rhs_ne : (((2 * (2 - Complex.I)) / (8 - Complex.I)) • defectOp T) 1 ≠ 0 := by
      simp only [smul_apply, smul_eq_mul]
      refine mul_ne_zero ?_ ?_
      · intro h0
        have h1 : 2 * (2 - Complex.I) = 0 := (div_eq_zero_iff.mp h0).resolve_right h8mI
        have him := congrArg Complex.im h1
        simp at him
      · intro hD1
        have h1 : (defectOp T * defectOp T) 1 = 0 := by
          simp [mul_apply_eq_comp, hD1]
        rw [hD_sq] at h1
        simp at h1
    have hD_lhs_im : (defectOp (su11Moebius g T).adjoint 1).im = 0 := by
      have hsa : (defectOp (su11Moebius g T).adjoint).adjoint =
          defectOp (su11Moebius g T).adjoint := defectOp_adjoint_eq _
      have hinner : ⟪(1 : ℂ), defectOp (su11Moebius g T).adjoint 1⟫_ℂ =
          ⟪defectOp (su11Moebius g T).adjoint 1, (1 : ℂ)⟫_ℂ := by
        simpa [hsa] using ContinuousLinearMap.adjoint_inner_right
          (defectOp (su11Moebius g T).adjoint) (1 : ℂ) (1 : ℂ)
      have hstar1 : starRingEnd ℂ 1 = 1 := map_one _
      rw [RCLike.inner_apply, RCLike.inner_apply, hstar1, one_mul, mul_one] at hinner
      have him := congrArg Complex.im hinner
      simp only [Complex.conj_im] at him
      linarith
    have hD_rhs_im : ((((2 * (2 - Complex.I)) / (8 - Complex.I)) • defectOp T) 1).im ≠ 0 := by
      have hsa : (defectOp T).adjoint = defectOp T := defectOp_adjoint_eq T
      have hinner : ⟪(1 : ℂ), defectOp T 1⟫_ℂ = ⟪defectOp T 1, (1 : ℂ)⟫_ℂ := by
        simpa [hsa] using ContinuousLinearMap.adjoint_inner_right (defectOp T) (1 : ℂ) (1 : ℂ)
      have hstar1 : starRingEnd ℂ 1 = 1 := map_one _
      rw [RCLike.inner_apply, RCLike.inner_apply, hstar1, one_mul, mul_one] at hinner
      have him_T : (defectOp T 1).im = 0 := by
        have him := congrArg Complex.im hinner
        simp only [Complex.conj_im] at him
        linarith
      have hre_T : (defectOp T 1).re ≠ 0 := by
        intro hre0
        apply hD_rhs_ne
        simp only [smul_apply, smul_eq_mul, mul_eq_zero]
        right
        exact Complex.ext hre0 him_T
      simp only [smul_apply, smul_eq_mul, Complex.mul_im, him_T, mul_zero, zero_add]
      refine mul_ne_zero ?_ hre_T
      have hc : ((2 * (2 - Complex.I)) / (8 - Complex.I)).im = -12 / 65 := by
        rw [Complex.div_im]
        simp [Complex.normSq_apply]
        norm_num
      rw [hc]
      norm_num
    rw [happ] at hD_lhs_im
    exact hD_rhs_im hD_lhs_im

/-! ### 5. Proposition 23 (line 600): Unprimed `g⁻¹` vs Primed `g'⁻¹` -/

/-- In `covariant-transfrom.tex` line 600, the shifted fiducial operator is printed as
`F' = F \circ \rho(g^{-1})` (unprimed `g^{-1}`) instead of `F \circ \rho(g'^{-1})`.
For `s3UnitaryRep` at `g = 1` and `g' = Equiv.swap 0 1`, the right shift by `g'` does not equal
`covariantTransformRep ... (operatorAction ... g F) v g`. -/
theorem errata_prop23_unprimed_shift :
    let F : EuclideanSpace ℂ (Fin 3) → ℂ := fun v ↦ v.ofLp 0
    let v : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 1 1
    let g : Equiv.Perm (Fin 3) := 1
    let g' : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    rightRegularAction g' (covariantTransformRep s3UnitaryRep F v) g ≠
      covariantTransformRep s3UnitaryRep
        (operatorAction (repToPermHom s3UnitaryRep) g F) v g := by
  intro F v g g'
  simp [rightRegularAction_apply, covariantTransformRep_apply, F, v, g, g',
    EuclideanSpace.single]

/-! ### 6. Corollary 24 (line 623): Linear vs Conjugate-Linear Fiducial Coefficients -/

attribute [local instance] finrank_real_complex_fact'

/-- In `covariant-transfrom.tex` line 623 (Corollary 24),
`D = \sum_j \bar{a}_j \mathcal{L}_{X_j}` has conjugated coefficients `\bar{a}_j`, which arise when
the annihilation condition is stated on the mother wavelet `w` of a pairing `v ↦ ⟪w, v⟫_ℂ`
conjugate-linear in `w` (as in Example 25, lines 641–646, where `dρ^A + i dρ^N` annihilates
`(x + i)⁻¹` and conjugates to `L_A - i L_N`), whereas for `ℂ`-linear fiducial operators
`F : V →ₗ[ℂ] U` with `∑ a_j • dρ_B^{X_j} F = 0` the coefficients are unconjugated `a_j`.
Witnessed on `ℂˣ` with `F = id : ℂ → ℂ` and `a₁ = 1, a₂ = i`. -/
theorem errata_cor24_linear_vs_conjugated :
    let ρ : Representation ℂ ℂˣ ℂ :=
      { toFun z := (z : ℂ) • (1 : ℂ →ₗ[ℂ] ℂ)
        map_one' := by ext1; simp
        map_mul' z₁ z₂ := by ext1; simp [mul_comm] }
    leftInvariantLieDeriv 𝓘(ℝ, ℂ) (G := ℂˣ) (1 : ℂ)
        (covariantTransformRep ρ (id : ℂ → ℂ) 1) 1 +
      Complex.I * leftInvariantLieDeriv 𝓘(ℝ, ℂ) (G := ℂˣ) Complex.I
        (covariantTransformRep ρ (id : ℂ → ℂ) 1) 1 = 0 ∧
    leftInvariantLieDeriv 𝓘(ℝ, ℂ) (G := ℂˣ) (1 : ℂ)
        (covariantTransformRep ρ (id : ℂ → ℂ) 1) 1 +
      star Complex.I * leftInvariantLieDeriv 𝓘(ℝ, ℂ) (G := ℂˣ) Complex.I
        (covariantTransformRep ρ (id : ℂ → ℂ) 1) 1 ≠ 0 := by
  intro ρ
  have h0 := cauchy_riemann_units_complex_witness 1 1
  refine ⟨h0, ?_⟩
  let X₁ : GroupLieAlgebra 𝓘(ℝ, ℂ) ℂˣ := (1 : ℂ)
  have hX₁ : leftInvariantLieDeriv 𝓘(ℝ, ℂ) (G := ℂˣ) X₁
      (covariantTransformRep ρ (id : ℂ → ℂ) 1) 1 = -1 := by
    have hder : HasDerivAt (fun t : ℝ ↦ (lieOneParamCurve (G := ℂˣ) 𝓘(ℝ, ℂ) X₁ t : ℂ)) 1 0 := by
      have hd := hasDerivAt_extChartAt_mulInvariantIntegralCurve_zero (I := 𝓘(ℝ, ℂ)) (G := ℂˣ)
        X₁
      have hfn : ((extChartAt 𝓘(ℝ, ℂ) (1 : ℂˣ)) ∘
          mulInvariantIntegralCurve (I := 𝓘(ℝ, ℂ)) (G := ℂˣ) X₁ 1) =
          fun t : ℝ ↦ (lieOneParamCurve (G := ℂˣ) 𝓘(ℝ, ℂ) X₁ t : ℂ) := by
        ext t; rfl
      rwa [hfn] at hd
    have hinv := hder.inv (by simp)
    have heq : (fun t : ℝ ↦ covariantTransformRep ρ (id : ℂ → ℂ) 1
        ((1 : ℂˣ) * lieOneParamCurve (G := ℂˣ) 𝓘(ℝ, ℂ) X₁ t)) =
        fun t : ℝ ↦ (lieOneParamCurve (G := ℂˣ) 𝓘(ℝ, ℂ) X₁ t : ℂ)⁻¹ := by
      ext t
      simp [ρ, covariantTransformRep_apply]
    rw [leftInvariantLieDeriv_def, heq]
    convert hinv.deriv using 1
    simp
  intro hconj
  rw [Complex.star_def, Complex.conj_I] at hconj
  have hI : Complex.I * leftInvariantLieDeriv 𝓘(ℝ, ℂ) (G := ℂˣ) Complex.I
      (covariantTransformRep ρ (id : ℂ → ℂ) 1) 1 = 1 := by
    linear_combination h0 - hX₁
  have hsub : leftInvariantLieDeriv 𝓘(ℝ, ℂ) (G := ℂˣ) (1 : ℂ)
      (covariantTransformRep ρ (id : ℂ → ℂ) 1) 1 +
      -Complex.I * leftInvariantLieDeriv 𝓘(ℝ, ℂ) (G := ℂˣ) Complex.I
      (covariantTransformRep ρ (id : ℂ → ℂ) 1) 1 = -2 := by
    linear_combination hX₁ - hI
  rw [hsub] at hconj
  norm_num at hconj

/-! ### 7. Example 20 (line 531) vs Corollary 26 (lines 658–665): Inner-Product Slot Convention -/

/-- In `covariant-transfrom.tex`, Example 20 (line 531) pulls a scalar out of the second slot of
`⟨·, ·⟩` without conjugation (`⟨v, ρ(g) (χ(h) v₀)⟩ = χ(h) ⟨v, ρ(g) v₀⟩`), treating the second
slot as `ℂ`-linear, whereas Corollary 26 (lines 658–665) treats the second slot as conjugate-linear
(so `∫ a(g) ρ(g) w = 0` yields `∫ star (a(g)) (R(g) F) = 0` for `F(g) = ⟨f, ρ(g) w₀⟩`, also
writing `w` in line 658 vs `w₀` in line 663). On `Multiplicative (ZMod 4)` under Mathlib's
inner product `⟪x, y⟫_ℂ` (conjugate-linear in slot 1, linear in slot 2):
- `F_lin(g) = ⟪ρ(g) w₀, f⟫_ℂ` (`ℂ`-linear in `f`, conjugate-linear in `w₀`, matching Corollary 26's
  mother-wavelet convention) is annihilated by `∑ star (a g) R(g)` while `∑ a g R(g)` is nonzero
  (`= 2`);
- `F_conj(g) = ⟪f, ρ(g) w₀⟫_ℂ` (conjugate-linear in `f`, `ℂ`-linear in `w₀`, matching Example 20
  line 531's unconjugated second-slot linearity) is annihilated by `∑ a g R(g)` while
  `∑ star (a g) R(g)` is nonzero (`= 2`).
Additionally, for orthogonal `w ≠ w₀` in `ℂ²` with `∑ a(g) ρ₂(g) w = 0`, neither
`∑ star (a g) R(g)` nor `∑ a g R(g)` annihilates `F_diff(g) = ⟪w₀, ρ₂(g) w₀⟫_ℂ`. -/
theorem errata_ex20_cor26_conjugation_slot :
    let G := Multiplicative (ZMod 4)
    let ρ : Representation ℂ G ℂ :=
      { toFun g := (Complex.I ^ (ZMod.val (Multiplicative.toAdd g))) • (1 : ℂ →ₗ[ℂ] ℂ)
        map_one' := by ext1; simp
        map_mul' g₁ g₂ := by
          refine LinearMap.ext fun x ↦ ?_
          have hI4 : (Complex.I : ℂ) ^ 4 = 1 := by
            calc (Complex.I : ℂ) ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
              _ = (-1) ^ 2 := by rw [Complex.I_sq]
              _ = 1 := by norm_num
          have hmod : ∀ n : ℕ, (Complex.I : ℂ) ^ (n % 4) = Complex.I ^ n := by
            intro n
            conv_rhs => rw [← Nat.mod_add_div n 4, pow_add, pow_mul, hI4, one_pow, mul_one]
          change (Complex.I ^ (ZMod.val (Multiplicative.toAdd (g₁ * g₂)))) • x =
            (Complex.I ^ (ZMod.val (Multiplicative.toAdd g₁))) •
              ((Complex.I ^ (ZMod.val (Multiplicative.toAdd g₂))) • x)
          rw [toAdd_mul, ZMod.val_add, hmod, pow_add, mul_smul] }
    let a : G → ℂ := fun g ↦
      if Multiplicative.toAdd g = 0 then 1
      else if Multiplicative.toAdd g = 1 then Complex.I
      else 0
    let F_conj : G → ℂ := fun g ↦ ⟪(1 : ℂ), ρ g (1 : ℂ)⟫_ℂ
    let F_lin : G → ℂ := fun g ↦ ⟪ρ g (1 : ℂ), (1 : ℂ)⟫_ℂ
    let w : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 (1 : ℂ)
    let w₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 (1 : ℂ)
    let ρ₂ : Representation ℂ G (EuclideanSpace ℂ (Fin 2)) :=
      { toFun g :=
          { toFun x := WithLp.toLp 2 fun i : Fin 2 ↦
              if i = 0 then (Complex.I ^ (ZMod.val (Multiplicative.toAdd g))) * x.ofLp 0
              else x.ofLp 1
            map_add' x y := by
              ext i; fin_cases i <;> simp [mul_add]
            map_smul' c x := by
              ext i; fin_cases i <;> simp [smul_eq_mul]; ring }
        map_one' := by
          ext x i; fin_cases i <;> simp
        map_mul' g₁ g₂ := by
          ext x i
          have hI4 : (Complex.I : ℂ) ^ 4 = 1 := by
            calc (Complex.I : ℂ) ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
              _ = (-1) ^ 2 := by rw [Complex.I_sq]
              _ = 1 := by norm_num
          have hmod : ∀ n : ℕ, (Complex.I : ℂ) ^ (n % 4) = Complex.I ^ n := by
            intro n
            conv_rhs => rw [← Nat.mod_add_div n 4, pow_add, pow_mul, hI4, one_pow, mul_one]
          fin_cases i
          · change (Complex.I ^ (ZMod.val (Multiplicative.toAdd (g₁ * g₂)))) * x.ofLp 0 =
              (Complex.I ^ (ZMod.val (Multiplicative.toAdd g₁))) *
                ((Complex.I ^ (ZMod.val (Multiplicative.toAdd g₂))) * x.ofLp 0)
            rw [toAdd_mul, ZMod.val_add, hmod, pow_add, mul_assoc]
          · rfl }
    let F_diff : G → ℂ := fun g ↦ ⟪w₀, ρ₂ g w₀⟫_ℂ
    (∑ g : G, a g • ρ g (1 : ℂ)) = 0 ∧
      (∑ g : G, star (a g) * rightRegularAction g F_lin 1) = 0 ∧
      (∑ g : G, a g * rightRegularAction g F_lin 1) ≠ 0 ∧
      (∑ g : G, a g * rightRegularAction g F_conj 1) = 0 ∧
      (∑ g : G, star (a g) * rightRegularAction g F_conj 1) ≠ 0 ∧
      (w ≠ w₀ ∧ (∑ g : G, a g • ρ₂ g w) = 0 ∧
        (∑ g : G, star (a g) * rightRegularAction g F_diff 1) ≠ 0 ∧
        (∑ g : G, a g * rightRegularAction g F_diff 1) ≠ 0) := by
  intro G ρ a F_conj F_lin w w₀ ρ₂ F_diff
  have hF_conj : ∀ g : G, F_conj g = (Complex.I : ℂ) ^ (ZMod.val (Multiplicative.toAdd g)) := by
    intro g; dsimp [F_conj, ρ]; simp
  have hF_lin : ∀ g : G,
      F_lin g = star ((Complex.I : ℂ) ^ (ZMod.val (Multiplicative.toAdd g))) := by
    intro g; dsimp [F_lin, ρ]; simp
  have hsum_zmod : ∀ f : Multiplicative (ZMod 4) → ℂ,
      (∑ g : Multiplicative (ZMod 4), f g) =
        f (Multiplicative.ofAdd 0) + f (Multiplicative.ofAdd 1) +
          f (Multiplicative.ofAdd 2) + f (Multiplicative.ofAdd 3) := by
    intro f
    rw [Fintype.sum_equiv (Multiplicative.toAdd) _
      (fun k : ZMod 4 ↦ f (Multiplicative.ofAdd k)) (fun g ↦ by simp)]
    change ∑ x : Fin 4, f (Multiplicative.ofAdd (x : ZMod 4)) = _
    rw [Fin.sum_univ_four]; rfl
  have hsum_zmod2 : ∀ f : Multiplicative (ZMod 4) → EuclideanSpace ℂ (Fin 2),
      (∑ g : Multiplicative (ZMod 4), f g) =
        f (Multiplicative.ofAdd 0) + f (Multiplicative.ofAdd 1) +
          f (Multiplicative.ofAdd 2) + f (Multiplicative.ofAdd 3) := by
    intro f
    rw [Fintype.sum_equiv (Multiplicative.toAdd) _
      (fun k : ZMod 4 ↦ f (Multiplicative.ofAdd k)) (fun g ↦ by simp)]
    change ∑ x : Fin 4, f (Multiplicative.ofAdd (x : ZMod 4)) = _
    rw [Fin.sum_univ_four]; rfl
  have hv0 : ZMod.val (0 : ZMod 4) = 0 := by decide
  have hv1 : ZMod.val (1 : ZMod 4) = 1 := by decide
  have ha0 : a (Multiplicative.ofAdd 0) = 1 := rfl
  have ha1 : a (Multiplicative.ofAdd 1) = Complex.I := by
    change (if (1 : ZMod 4) = 0 then 1 else if (1 : ZMod 4) = 1 then Complex.I else 0) = Complex.I
    have h10 : (1 : ZMod 4) ≠ 0 := by decide
    simp [h10]
  have ha2 : a (Multiplicative.ofAdd 2) = 0 := by
    change (if (2 : ZMod 4) = 0 then 1 else if (2 : ZMod 4) = 1 then Complex.I else 0) = 0
    have h20 : (2 : ZMod 4) ≠ 0 := by decide
    have h21 : (2 : ZMod 4) ≠ 1 := by decide
    simp [h20, h21]
  have ha3 : a (Multiplicative.ofAdd 3) = 0 := by
    change (if (3 : ZMod 4) = 0 then 1 else if (3 : ZMod 4) = 1 then Complex.I else 0) = 0
    have h30 : (3 : ZMod 4) ≠ 0 := by decide
    have h31 : (3 : ZMod 4) ≠ 1 := by decide
    simp [h30, h31]
  have hr0 : ρ (Multiplicative.ofAdd 0) (1 : ℂ) = 1 := by
    change (Complex.I ^ (ZMod.val (0 : ZMod 4))) • (1 : ℂ) = 1; rw [hv0, pow_zero, one_smul]
  have hr1 : ρ (Multiplicative.ofAdd 1) (1 : ℂ) = Complex.I := by
    change (Complex.I ^ (ZMod.val (1 : ZMod 4))) • (1 : ℂ) = Complex.I
    rw [hv1, pow_one, smul_eq_mul, mul_one]
  have hFl0 : F_lin (Multiplicative.ofAdd 0) = 1 := by
    rw [hF_lin]; change star ((Complex.I : ℂ) ^ (ZMod.val (0 : ZMod 4))) = 1
    rw [hv0, pow_zero, star_one]
  have hFl1 : F_lin (Multiplicative.ofAdd 1) = -Complex.I := by
    rw [hF_lin]; change star ((Complex.I : ℂ) ^ (ZMod.val (1 : ZMod 4))) = -Complex.I
    rw [hv1, pow_one, Complex.star_def, Complex.conj_I]
  have hFc0 : F_conj (Multiplicative.ofAdd 0) = 1 := by
    rw [hF_conj]; change (Complex.I : ℂ) ^ (ZMod.val (0 : ZMod 4)) = 1; rw [hv0, pow_zero]
  have hFc1 : F_conj (Multiplicative.ofAdd 1) = Complex.I := by
    rw [hF_conj]; change (Complex.I : ℂ) ^ (ZMod.val (1 : ZMod 4)) = Complex.I; rw [hv1, pow_one]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hsum_zmod, ha0, ha1, ha2, ha3, hr0, hr1]
    simp only [smul_eq_mul, one_mul, zero_mul, add_zero]
    calc (1 : ℂ) + Complex.I * Complex.I = 1 + Complex.I ^ 2 := by ring
      _ = 1 + (-1) := by rw [Complex.I_sq]
      _ = 0 := by ring
  · rw [hsum_zmod]; simp only [rightRegularAction_apply, one_mul]
    rw [ha0, ha1, ha2, ha3, hFl0, hFl1]
    simp only [star_one, star_zero, zero_mul, add_zero, one_mul, Complex.star_def, Complex.conj_I]
    calc (1 : ℂ) + (-Complex.I) * -Complex.I = 1 + Complex.I ^ 2 := by ring
      _ = 1 + (-1) := by rw [Complex.I_sq]
      _ = 0 := by ring
  · rw [hsum_zmod]; simp only [rightRegularAction_apply, one_mul]
    rw [ha0, ha1, ha2, ha3, hFl0, hFl1]
    simp only [zero_mul, add_zero, one_mul]
    have hval : (1 : ℂ) + Complex.I * -Complex.I = 2 := by
      calc (1 : ℂ) + Complex.I * -Complex.I = 1 - Complex.I ^ 2 := by ring
        _ = 1 - (-1) := by rw [Complex.I_sq]
        _ = 2 := by norm_num
    rw [hval]; norm_num
  · rw [hsum_zmod]; simp only [rightRegularAction_apply, one_mul]
    rw [ha0, ha1, ha2, ha3, hFc0, hFc1]
    simp only [zero_mul, add_zero, one_mul]
    calc (1 : ℂ) + Complex.I * Complex.I = 1 + Complex.I ^ 2 := by ring
      _ = 1 + (-1) := by rw [Complex.I_sq]
      _ = 0 := by ring
  · rw [hsum_zmod]; simp only [rightRegularAction_apply, one_mul]
    rw [ha0, ha1, ha2, ha3, hFc0, hFc1]
    simp only [star_one, star_zero, zero_mul, add_zero, one_mul, Complex.star_def, Complex.conj_I]
    have hval : (1 : ℂ) + (-Complex.I) * Complex.I = 2 := by
      calc (1 : ℂ) + (-Complex.I) * Complex.I = 1 - Complex.I ^ 2 := by ring
        _ = 1 - (-1) := by rw [Complex.I_sq]
        _ = 2 := by norm_num
    rw [hval]; norm_num
  · intro heq
    have h0 := congrArg (fun x : EuclideanSpace ℂ (Fin 2) ↦ x.ofLp 0) heq
    simp [w, w₀] at h0
  · have hr₂w : ∀ g : G, ρ₂ g w = (Complex.I ^ (ZMod.val (Multiplicative.toAdd g))) • w := by
      intro g; ext i; fin_cases i <;> simp [ρ₂, w, smul_eq_mul]
    simp_rw [hr₂w, smul_smul]
    rw [hsum_zmod2, ha0, ha1, ha2, ha3]
    have hm0 : Multiplicative.toAdd (Multiplicative.ofAdd (0 : ZMod 4)) = 0 := rfl
    have hm1 : Multiplicative.toAdd (Multiplicative.ofAdd (1 : ZMod 4)) = 1 := rfl
    rw [hm0, hm1, hv0, hv1, pow_zero, pow_one, mul_one, zero_mul, zero_mul, zero_smul, add_zero,
      add_zero, ← add_smul, show (1 : ℂ) + Complex.I * Complex.I = 0 by
        calc (1 : ℂ) + Complex.I * Complex.I = 1 + Complex.I ^ 2 := by ring
          _ = 1 + (-1) := by rw [Complex.I_sq]
          _ = 0 := by ring, zero_smul]
  · have hFd : ∀ g : G, F_diff g = 1 := fun g ↦ by
      have hfix : ρ₂ g w₀ = w₀ := by ext i; fin_cases i <;> simp [ρ₂, w₀]
      simp [F_diff, hfix, w₀]
    rw [hsum_zmod]; simp only [rightRegularAction_apply, one_mul, hFd, mul_one, ha0, ha1, ha2, ha3]
    simp only [star_one, star_zero, add_zero, Complex.star_def, Complex.conj_I]
    intro h0; simpa using congrArg Complex.im h0
  · have hFd : ∀ g : G, F_diff g = 1 := fun g ↦ by
      have hfix : ρ₂ g w₀ = w₀ := by ext i; fin_cases i <;> simp [ρ₂, w₀]
      simp [F_diff, hfix, w₀]
    rw [hsum_zmod]; simp only [rightRegularAction_apply, one_mul, hFd, mul_one, ha0, ha1, ha2, ha3]
    simp only [add_zero]; intro h0; simpa using congrArg Complex.im h0

/-! ### 8. Examples 31 & 32 (lines 870–875, 911–915): Dilation Non-Invariance of Hardy Pairings -/

/-- In `covariant-transfrom.tex` lines 870–875, the unweighted Hardy pairing
`\lim_{a \to 0} \int_{-\infty}^\infty f_1(a,b)\,\overline{f_2(a,b)}\,db` on `Aff` is invariant
under left translations `(1, b_0)`, but under left dilation `(a_0, 0)` (`a_0 > 0`) it scales by
`a_0 ≠ 1`. Witnessed on `f_1 = f_2 = a^{-1/2} \mathcal{W}(F_+ - F_-)(\text{gaussianWavelet})`. -/
theorem errata_ex31_hardyPairing_not_dilate_invariant :
    let f : Aff → ℂ := fun g ↦
      ((g.a ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        covariantTransformRep (affineLpRep 2)
          (cauchyPlusFunctional 2 (by norm_num) - cauchyMinusFunctional 2 (by norm_num))
          gaussianWavelet g
    ∃ L : ℂ, L ≠ 0 ∧
      HasAffHardyPairing f f L ∧
      HasAffHardyPairing (leftRegularAction (Aff.mkPair 2 0 two_pos) f)
        (leftRegularAction (Aff.mkPair 2 0 two_pos) f) (2 * L) ∧
      (2 : ℂ) * L ≠ L := by
  intro f
  have hbase := gaussianWavelet_nonAdmissible_hardyResolution_witness.2.2.1
  refine ⟨((‖gaussianWavelet‖ ^ 2 : ℝ) : ℂ), ?_, hbase, ?_, ?_⟩
  · exact Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr gaussianWavelet_ne_zero))
  · exact hasAffHardyPairing_leftDilate (a₀ := 2) two_pos hbase
  · intro h2
    have hL0 : ((‖gaussianWavelet‖ ^ 2 : ℝ) : ℂ) = 0 := by linear_combination h2
    exact Complex.ofReal_ne_zero.mpr
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr gaussianWavelet_ne_zero)) hL0

/-- In `covariant-transfrom.tex` lines 911–915, the unweighted Hardy pairing
`\lim_{a \to 0} \int f_1(a,b,\theta)\,\overline{f_2(a,b,\theta)}\,db\,d\theta` on `SL(2, ℝ)` is
invariant under left translations and right `SO(2)` rotations, but under left upper-triangular
dilation `(a_0, 0)` (`a_0 > 0`) it scales by `a_0 ≠ 1`. -/
theorem errata_ex32_sl2HardyPairing_not_dilate_invariant :
    let f : SL(2, ℝ) → ℂ := fun g ↦ (((g • UpperHalfPlane.I).re : ℂ) + Complex.I)⁻¹
    sl2HardyPairing (leftRegularAction (sl2UpperTriangular 2 0 two_pos) f)
      (leftRegularAction (sl2UpperTriangular 2 0 two_pos) f) ≠
    sl2HardyPairing f f := by
  intro f
  rcases sl2HardyPairing_dilation_witness two_pos with ⟨h1, h2⟩
  rw [h1, h2]
  intro heq
  push_cast at heq
  have hpi2 : (Real.pi : ℂ) ^ 2 = 0 := by linear_combination heq / 2
  have hpi_r : Real.pi ^ 2 = 0 := Complex.ofReal_eq_zero.mp (by exact_mod_cast hpi2)
  nlinarith [Real.pi_pos]

/-! ### 9. Example 7 (`p = 1` Endpoint, lines 260–264): Failure of `H¹(ℝ²_±)` Slice Bound -/

private lemma errata_poissonFun_integrable :
    Integrable (fun t : ℝ ↦ ((Real.pi * (t ^ 2 + 1) : ℝ) : ℂ)⁻¹) (volume : Measure ℝ) := by
  refine ((integrable_inv_one_add_sq.const_mul Real.pi⁻¹).mono' ?_ ?_)
  · refine Continuous.aestronglyMeasurable (Continuous.inv₀ (by fun_prop) fun t ↦ ?_)
    exact Complex.ofReal_ne_zero.mpr (by positivity : (0 : ℝ) < Real.pi * (t ^ 2 + 1)).ne'
  · filter_upwards with t
    have hpos : 0 ≤ Real.pi * (t ^ 2 + 1) := by positivity
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hpos]
    have heq : (Real.pi * (t ^ 2 + 1))⁻¹ = Real.pi⁻¹ * (1 + t ^ 2)⁻¹ := by
      field_simp [Real.pi_ne_zero]; ring
    rw [heq]

/-- For `p = 1`, the Cauchy extension `upperCauchyExt f` of `f(t) = (π (t² + 1))⁻¹ ∈ L¹(ℝ)` does
NOT belong to `H¹(ℝ²₊)` (`IsUpperHalfPlaneHardy 1`), because its horizontal slice at `a = 1`
equals `(2π i (b + 2 i))⁻¹` and has infinite `L¹(ℝ)` norm (`eLpNorm ... 1 volume = ∞`). -/
theorem errata_ex7_cauchy_p_eq_one :
    let fFun : ℝ → ℂ := fun t ↦ ((Real.pi * (t ^ 2 + 1) : ℝ) : ℂ)⁻¹
    ∃ hf : MemLp fFun 1 (volume : Measure ℝ),
      ¬ IsUpperHalfPlaneHardy 1 (upperCauchyExt ((hf.toLp fFun : Lp ℂ 1 volume) : ℝ → ℂ)) ∧
      eLpNorm
        (fun b : ℝ ↦
          (((1 : ℝ) ^ (-(1 / (1 : ℝ≥0∞).toReal) : ℝ) : ℝ) : ℂ) *
            covariantTransformRep (affineLpRep 1)
              (cauchyPlusFunctional 1 ENNReal.one_ne_top)
              (hf.toLp fFun) (Aff.mkPair 1 b one_pos))
        1 volume = ∞ := by
  intro fFun
  have hf_int : Integrable fFun volume := errata_poissonFun_integrable
  have hf_mem : MemLp fFun 1 (volume : Measure ℝ) := memLp_one_iff_integrable.mpr hf_int
  let f : Lp ℂ 1 (volume : Measure ℝ) := hf_mem.toLp fFun
  have hf2 : MemLp fFun 2 volume := by
    have h1 : fFun = fun y : ℝ ↦ (poissonKernel 1 0 y : ℂ) := by
      ext y; dsimp only [fFun, poissonKernel_def]; push_cast; field_simp [Real.pi_ne_zero]; ring
    rw [h1]
    exact ContinuousLinearMap.comp_memLp' Complex.ofRealCLM (memLp_poissonKernel one_pos 0)
  have hdecomp : hf2.toLp fFun =
      ((-(2 * Real.pi * Complex.I)⁻¹ : ℂ)) • cauchyMinusWavelet +
        ((2 * Real.pi * Complex.I)⁻¹ : ℂ) • cauchyPlusWavelet := by
    apply Lp.ext
    filter_upwards [hf2.coeFn_toLp,
      Lp.coeFn_add (((-(2 * Real.pi * Complex.I)⁻¹ : ℂ)) • cauchyMinusWavelet)
        (((2 * Real.pi * Complex.I)⁻¹ : ℂ) • cauchyPlusWavelet),
      Lp.coeFn_smul ((-(2 * Real.pi * Complex.I)⁻¹ : ℂ)) cauchyMinusWavelet,
      Lp.coeFn_smul (((2 * Real.pi * Complex.I)⁻¹ : ℂ)) cauchyPlusWavelet,
      (memLp_cauchyKernel (by norm_num : (1 : ℝ≥0∞) < 2) (z := -Complex.I) (by simp)).coeFn_toLp,
      (memLp_cauchyKernel (by norm_num : (1 : ℝ≥0∞) < 2) (z := Complex.I) (by simp)).coeFn_toLp]
      with y hy hadd hsm1 hsm2 hm hp
    rw [hy, hadd, Pi.add_apply, hsm1, hsm2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      cauchyMinusWavelet_def, cauchyPlusWavelet_def, hm, hp, cauchyKernel_apply, cauchyKernel_apply,
      sub_neg_eq_add]
    dsimp only [fFun]
    have hy2 : (y : ℂ) - Complex.I ≠ 0 := fun h ↦ by simpa using congrArg Complex.im h
    have hy3 : (y : ℂ) + Complex.I ≠ 0 := fun h ↦ by simpa using congrArg Complex.im h
    have hy4 : (1 : ℂ) + (y : ℂ) ^ 2 ≠ 0 := fun h ↦ by
      have hre := congrArg Complex.re h
      simp [sq] at hre
      nlinarith [sq_nonneg y]
    have hy5 : (y : ℂ) ^ 2 + 1 ≠ 0 := by rw [add_comm]; exact hy4
    push_cast
    field_simp [Real.pi_ne_zero, Complex.I_ne_zero, hy2, hy3, hy4, hy5]
    ring_nf; rw [Complex.I_pow_three]; ring
  have hval : ∀ b : ℝ, cauchyIntegral ((b : ℂ) + (1 : ℝ) * Complex.I) (f : ℝ → ℂ) =
      -(2 * Real.pi * Complex.I * ((b : ℂ) + 2 * Complex.I))⁻¹ := by
    intro b
    have hce : cauchyIntegral ((b : ℂ) + (1 : ℝ) * Complex.I) (f : ℝ → ℂ) =
        cauchyPlusFunctional 2 ENNReal.ofNat_ne_top
          (affineLpRep 2 (Aff.mkPair 1 b one_pos)⁻¹ (hf2.toLp fFun)) := by
      have hc := covariantTransformRep_cauchyPlus (p := 2) ENNReal.ofNat_ne_top (hf2.toLp fFun)
        (Aff.mkPair 1 b one_pos)
      rw [covariantTransformRep_apply, Aff.a_mkPair, Real.one_rpow, Complex.ofReal_one, one_mul,
        Aff.smul_upperHalfPlane_I, Aff.a_mkPair, Aff.b_mkPair] at hc
      rw [hc]
      rw [cauchyIntegral_def, cauchyIntegral_def]
      refine congrArg ((2 * Real.pi * Complex.I)⁻¹ * ·) (integral_congr_ae ?_)
      filter_upwards [hf_mem.coeFn_toLp, hf2.coeFn_toLp] with y h1 h2; rw [h1, h2]
    rw [hce, hdecomp, map_add, map_smul, map_smul, map_add, map_smul, map_smul]
    have hvan : cauchyPlusFunctional 2 ENNReal.ofNat_ne_top
        (affineLpRep 2 (Aff.mkPair 1 b one_pos)⁻¹ cauchyPlusWavelet) = 0 := by
      have hmem : affineLpRep 2 (Aff.mkPair 1 b one_pos)⁻¹ cauchyPlusWavelet ∈
          hardyMinusSubspace :=
        hardyMinusSubspace_invariant (Aff.mkPair 1 b one_pos)⁻¹
          cauchyPlusWavelet_mem_hardyMinusSubspace
      rw [← (mem_hardyMinusSubspace_iff _).mp hmem, cauchyPlusFunctional_hardyMinusProj]
    rw [hvan, smul_zero, add_zero, smul_eq_mul, cauchyPlusFunctional_eq_inner_cauchyMinusWavelet]
    have hplanch : ⟪cauchyMinusWavelet,
        affineLpRep 2 (Aff.mkPair 1 b one_pos)⁻¹ cauchyMinusWavelet⟫_ℂ =
        ⟪(FourierTransform.fourier cauchyMinusWavelet : Lp ℂ 2 volume),
          (FourierTransform.fourier
            (affineLpRep 2 (Aff.mkPair 1 b one_pos)⁻¹ cauchyMinusWavelet) : Lp ℂ 2 volume)⟫_ℂ :=
      ((Lp.fourierTransformₗᵢ ℝ ℂ).inner_map_map _ _).symm
    rw [hplanch, L2.inner_def]
    have hint_spec : (∫ ξ : ℝ, ⟪(FourierTransform.fourier cauchyMinusWavelet : Lp ℂ 2 volume) ξ,
        (FourierTransform.fourier
          (affineLpRep 2 (Aff.mkPair 1 b one_pos)⁻¹ cauchyMinusWavelet) : Lp ℂ 2 volume) ξ⟫_ℂ) =
        ∫ ξ in Set.Ioi (0 : ℝ),
          (4 * Real.pi ^ 2 : ℂ) * Complex.exp ((-2 * Real.pi * (2 - Complex.I * (b : ℂ))) * ξ) := by
      have hae := fourier_affineLpRep (Aff.mkPair 1 b one_pos)⁻¹ cauchyMinusWavelet
      have hspec2 : ((FourierTransform.fourier
          (affineLpRep 2 (Aff.mkPair 1 b one_pos)⁻¹ cauchyMinusWavelet) :
          Lp ℂ 2 volume) : ℝ → ℂ) =ᵐ[volume]
          fun ξ : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * b * ξ) * cauchyMinusSpec ξ := by
        filter_upwards [hae, fourier_cauchyMinusWavelet] with ξ h1 h2
        rw [h1]
        have ha_inv : (Aff.mkPair 1 b one_pos)⁻¹.a = 1 := by simp
        have hb_inv : (Aff.mkPair 1 b one_pos)⁻¹.b = -b := by simp
        rw [ha_inv, hb_inv, Real.one_rpow, Complex.ofReal_one, one_mul, one_mul, h2]
        congr 2; push_cast; ring
      rw [← integral_indicator measurableSet_Ioi]
      refine integral_congr_ae ?_
      filter_upwards [fourier_cauchyMinusWavelet, hspec2] with ξ h1 h2
      rw [h1, h2, RCLike.inner_apply]
      by_cases hξ : 0 < ξ
      · rw [Set.indicator_of_mem hξ, cauchyMinusSpec_apply, Set.indicator_of_mem hξ]
        simp only [map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
          ← Complex.exp_conj]
        have hexp : Complex.exp (2 * Real.pi * Complex.I * (b : ℂ) * (ξ : ℂ)) *
            (Complex.exp (-2 * Real.pi * (ξ : ℂ)) * Complex.exp (-2 * Real.pi * (ξ : ℂ))) =
            Complex.exp ((-2 * Real.pi * (2 - Complex.I * (b : ℂ))) * (ξ : ℂ)) := by
          rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
        calc (Complex.exp (2 * Real.pi * Complex.I * (b : ℂ) * (ξ : ℂ)) *
              ((-2 * (Real.pi : ℂ) * Complex.I) * Complex.exp (-2 * Real.pi * (ξ : ℂ)))) *
            ((-2 * (Real.pi : ℂ) * -Complex.I) * Complex.exp (-2 * Real.pi * (ξ : ℂ)))
            = ((-2 * (Real.pi : ℂ) * Complex.I) * (-2 * (Real.pi : ℂ) * -Complex.I)) *
                (Complex.exp (2 * Real.pi * Complex.I * (b : ℂ) * (ξ : ℂ)) *
                  (Complex.exp (-2 * Real.pi * (ξ : ℂ)) *
                    Complex.exp (-2 * Real.pi * (ξ : ℂ)))) := by
              ring
          _ = (4 * (Real.pi : ℂ) ^ 2) *
                Complex.exp ((-2 * Real.pi * (2 - Complex.I * (b : ℂ))) * (ξ : ℂ)) := by
              rw [hexp]; congr 1; ring_nf; simp [Complex.I_sq]
      · simp [cauchyMinusSpec_apply, hξ]
    rw [hint_spec, integral_const_mul]
    have hre : (-2 * (Real.pi : ℂ) * (2 - Complex.I * (b : ℂ))).re < 0 := by
      have : (-2 * (Real.pi : ℂ) * (2 - Complex.I * (b : ℂ))).re = -4 * Real.pi := by simp; ring
      rw [this]; linarith [Real.pi_pos]
    rw [integral_exp_mul_complex_Ioi hre 0]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    have hne1 : -2 * (Real.pi : ℂ) * (2 - Complex.I * (b : ℂ)) ≠ 0 :=
      fun h ↦ by rw [h] at hre; simp at hre
    have hb2 : (b : ℂ) + 2 * Complex.I ≠ 0 :=
      fun h ↦ by have := congrArg Complex.im h; simp at this
    have hne2 : 2 - Complex.I * (b : ℂ) ≠ 0 := right_ne_zero_of_mul hne1
    field_simp [hne1, hb2, hne2, Complex.ofReal_ne_zero.mpr Real.pi_ne_zero, Complex.I_ne_zero]
    ring_nf; simp [Complex.I_sq]
  have heLp_top : eLpNorm
      (fun b : ℝ ↦ -(2 * Real.pi * Complex.I * ((b : ℂ) + 2 * Complex.I))⁻¹) 1 volume = ∞ := by
    by_contra hfin
    have haesm : AEStronglyMeasurable
        (fun b : ℝ ↦ -(2 * Real.pi * Complex.I * ((b : ℂ) + 2 * Complex.I))⁻¹) volume :=
      Continuous.aestronglyMeasurable
        (Continuous.neg (Continuous.inv₀ (by fun_prop) fun b ↦ mul_ne_zero
          (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
            Complex.I_ne_zero)
          (fun h ↦ by have := congrArg Complex.im h; simp at this)))
    have hint : Integrable
        (fun b : ℝ ↦ -(2 * Real.pi * Complex.I * ((b : ℂ) + 2 * Complex.I))⁻¹) volume := by
      refine ⟨haesm, ?_⟩
      rw [hasFiniteIntegral_def, ← eLpNorm_one_eq_lintegral_eNorm]
      · exact lt_top_iff_ne_top.mpr hfin
      · exact haesm
    have hint_real : IntegrableOn (fun b : ℝ ↦ b⁻¹) (Set.Ici (2 : ℝ)) volume := by
      refine ((hint.norm.const_mul (2 * Real.pi * Real.sqrt 2)).integrableOn).mono'
        (Measurable.aestronglyMeasurable (by fun_prop)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ici] with b (hb : (2 : ℝ) ≤ b)
      have hb0 : 0 < b := lt_of_lt_of_le two_pos hb
      rw [Real.norm_of_nonneg (inv_nonneg.mpr hb0.le)]
      have hden_pos : 0 < ‖(b : ℂ) + 2 * Complex.I‖ := norm_pos_iff.mpr fun h ↦ by
        have := congrArg Complex.im h; simp at this
      have hden_le : ‖(b : ℂ) + 2 * Complex.I‖ ≤ Real.sqrt 2 * b := by
        have hsq : ‖(b : ℂ) + 2 * Complex.I‖ ^ 2 ≤ (Real.sqrt 2 * b) ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          simp [mul_pow, Real.sq_sqrt zero_le_two]
          nlinarith [sq_nonneg b]
        nlinarith [norm_nonneg ((b : ℂ) + 2 * Complex.I),
          mul_nonneg (Real.sqrt_nonneg 2) hb0.le]
      have hinv_ge : (2 * Real.pi * Real.sqrt 2 * b)⁻¹ ≤
          ‖-(2 * Real.pi * Complex.I * ((b : ℂ) + 2 * Complex.I))⁻¹‖ := by
        rw [norm_neg, norm_inv, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat,
          Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
        refine inv_anti₀ (mul_pos (mul_pos two_pos Real.pi_pos) hden_pos) ?_
        calc 2 * Real.pi * ‖(b : ℂ) + 2 * Complex.I‖
            ≤ 2 * Real.pi * (Real.sqrt 2 * b) := mul_le_mul_of_nonneg_left hden_le (by positivity)
          _ = 2 * Real.pi * Real.sqrt 2 * b := by ring
      calc b⁻¹ = (2 * Real.pi * Real.sqrt 2) * (2 * Real.pi * Real.sqrt 2 * b)⁻¹ := by
            field_simp [Real.pi_ne_zero, (Real.sqrt_pos.mpr zero_lt_two).ne', hb0.ne']
        _ ≤ (2 * Real.pi * Real.sqrt 2) *
              ‖-(2 * Real.pi * Complex.I * ((b : ℂ) + 2 * Complex.I))⁻¹‖ :=
            mul_le_mul_of_nonneg_left hinv_ge (by positivity)
    exact (not_integrableOn_Ioi_inv (a := 2)) (hint_real.mono_set Set.Ioi_subset_Ici_self)
  have hslice_eq : (fun b : ℝ ↦
      (((1 : ℝ) ^ (-(1 / (1 : ℝ≥0∞).toReal) : ℝ) : ℝ) : ℂ) *
        covariantTransformRep (affineLpRep 1)
          (cauchyPlusFunctional 1 ENNReal.one_ne_top) f (Aff.mkPair 1 b one_pos)) =
      fun b : ℝ ↦ -(2 * Real.pi * Complex.I * ((b : ℂ) + 2 * Complex.I))⁻¹ := by
    ext b
    have hnorm1 := covariantTransformRep_cauchyPlus_normalized ENNReal.one_ne_top f
      (Aff.mkPair 1 b one_pos)
    rw [Aff.a_mkPair, Aff.b_mkPair, upperCauchyExt_apply] at hnorm1
    exact hnorm1.trans (hval b)
  refine ⟨hf_mem, fun hH ↦ ?_, by rw [hslice_eq]; exact heLp_top⟩
  rw [isUpperHalfPlaneHardy_iff] at hH
  rcases hH.2 with ⟨M, hM_lt, hM_le⟩
  have hle := hM_le one_pos
  have hu : (fun b : ℝ ↦ upperCauchyExt (f : ℝ → ℂ) ((b : ℂ) + (1 : ℝ) * Complex.I)) =
      fun b : ℝ ↦ -(2 * Real.pi * Complex.I * ((b : ℂ) + 2 * Complex.I))⁻¹ := by
    ext b; rw [upperCauchyExt_apply, hval b]
  rw [hu, heLp_top] at hle
  exact not_lt_of_ge hle hM_lt

/-! ### 10. Example 11 (`p = 1, ∞`, lines 345–356): Unboundedness of Littlewood–Paley Projector -/

/-- For `p = 1` and `p = ∞`, the Littlewood–Paley band-pass projector `littlewoodPaleyProj`
(`χ_{[-2, -1] ∪ [1, 2]}` Fourier multiplier) fails strong `L¹(ℝ)` and `L^∞(ℝ)` boundedness
on `L¹(ℝ) ∩ L²(ℝ)` and `L^∞(ℝ) ∩ L²(ℝ)` respectively:
1. At `p = 1`: `gaussianWavelet ∈ L¹(ℝ) ∩ L²(ℝ)`, yet `littlewoodPaleyProj gaussianWavelet ∉ L¹(ℝ)`
   because its Fourier transform jumps discontinuously from `0` on `(0, 1)` to
   `√π * exp(-π² ξ²)` on `(1, 2)` at `ξ = 1`, contradicting continuity of `𝓕 g` for `g ∈ L¹(ℝ)`.
2. At `p = ∞`: if `‖littlewoodPaleyProj f‖_∞ ≤ C ‖f‖_∞` held for all `f ∈ L²(ℝ)`, then
   self-adjointness `littlewoodPaleyProj_adjoint` and `L¹`–`L^∞` Hölder pairing against smooth
   bump functions would imply `‖littlewoodPaleyProj gaussianWavelet‖₁ ≤ C ‖gaussianWavelet‖₁ < ∞`,
   contradicting `eLpNorm (littlewoodPaleyProj gaussianWavelet) 1 volume = ∞`. -/
theorem errata_ex11_littlewoodPaley_p_one_inf :
    (¬ ∃ C : NNReal, ∀ f : Lp ℂ 2 (volume : Measure ℝ),
      eLpNorm (littlewoodPaleyProj f) 1 volume ≤ C * eLpNorm f 1 volume) ∧
    (¬ ∃ C : NNReal, ∀ f : Lp ℂ 2 (volume : Measure ℝ),
      eLpNorm (littlewoodPaleyProj f) ∞ volume ≤ C * eLpNorm f ∞ volume) := by
  have hgauss_int : Integrable (fun x : ℝ ↦ Complex.exp (-(x : ℂ) ^ 2)) (volume : Measure ℝ) := by
    have hr : Integrable (fun x : ℝ ↦ Real.exp (-x ^ 2)) (volume : Measure ℝ) := by
      simpa only [neg_one_mul] using integrable_exp_neg_mul_sq one_pos
    refine hr.mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards with x
    rw [Complex.norm_exp, show (-(x : ℂ) ^ 2).re = -x ^ 2 by simp [sq]]
  have hgauss_one_lt : eLpNorm (gaussianWavelet : ℝ → ℂ) 1 (volume : Measure ℝ) < ∞ := by
    have hae : (gaussianWavelet : ℝ → ℂ) =ᵐ[volume] fun x : ℝ ↦ Complex.exp (-(x : ℂ) ^ 2) := by
      rw [gaussianWavelet_def]; exact memLp_gaussianFun.coeFn_toLp
    rw [eLpNorm_congr_ae hae]
    exact (memLp_one_iff_integrable.mpr hgauss_int).eLpNorm_lt_top
  have hlp_not_one : eLpNorm (littlewoodPaleyProj gaussianWavelet : ℝ → ℂ) 1
      (volume : Measure ℝ) = ∞ := by
    by_contra hne_top
    let g : ℝ → ℂ := littlewoodPaleyProj gaussianWavelet
    have hg_mem : MeasureTheory.MemLp g 1 (volume : Measure ℝ) := by
      rw [MeasureTheory.memLp_iff]; exact lt_top_iff_ne_top.mpr hne_top
    have hg_int : Integrable g (volume : Measure ℝ) := memLp_one_iff_integrable.mp hg_mem
    have hcont : Continuous (FourierTransform.fourier g) := hg_int.continuous_fourier
    have hg_ae : ((FourierTransform.fourier (littlewoodPaleyProj gaussianWavelet) :
        Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume] FourierTransform.fourier g := by
      have hg_toLp : (Lp.memLp (littlewoodPaleyProj gaussianWavelet)).toLp g =
          littlewoodPaleyProj gaussianWavelet := Lp.ext (Lp.memLp _).coeFn_toLp
      exact hg_toLp ▸ hg_int.coeFn_fourier_toLp (Lp.memLp (littlewoodPaleyProj gaussianWavelet))
    let G : ℝ → ℂ := fun ξ : ℝ ↦ ((Real.pi ^ (1 / 2 : ℝ) : ℝ) : ℂ) * cexp (-Real.pi ^ 2 * ξ ^ 2)
    have hG_cont : Continuous G := by dsimp only [G]; fun_prop
    have hae_fourier : FourierTransform.fourier g =ᵐ[volume]
        fun ξ : ℝ ↦ littlewoodPaleySymbolFun ξ * G ξ := by
      have hfm : FourierTransform.fourier (littlewoodPaleyProj gaussianWavelet) =
          (littlewoodPaleySymbol • FourierTransform.fourier gaussianWavelet :
            Lp ℂ 2 (volume : Measure ℝ)) := by
        rw [littlewoodPaleyProj_def, Lp.fourier_fourierMultiplierCLM]
      filter_upwards [hg_ae,
        Lp.coeFn_lpSMul (r := 2) littlewoodPaleySymbol (FourierTransform.fourier gaussianWavelet),
        memLp_littlewoodPaleySymbolFun.coeFn_toLp, fourier_gaussianWavelet] with ξ h1 h2 h3 h4
      have hfm_ξ := congrArg (fun u : Lp ℂ 2 volume ↦ (u : ℝ → ℂ) ξ) hfm
      rw [← h1, hfm_ξ, h2, Pi.smul_apply', smul_eq_mul, littlewoodPaleySymbol_def, h3, h4]
    have hzero_Ioo : Set.EqOn (FourierTransform.fourier g) (fun _ ↦ 0) (Set.Ioo (0 : ℝ) 1) := by
      refine Measure.eqOn_open_of_ae_eq (μ := (volume : Measure ℝ)) ?_
        isOpen_Ioo hcont.continuousOn continuousOn_const
      filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hae_fourier]
        with ξ hξ hfg
      have hnot : ξ ∉ littlewoodPaleyBand := by
        simp only [mem_littlewoodPaleyBand, not_or, not_and, not_le]
        exact ⟨fun _ ↦ by linarith [hξ.1], fun h1 ↦ (hξ.2.not_ge h1).elim⟩
      rw [littlewoodPaleySymbolFun_apply, Set.indicator_of_notMem hnot, zero_mul] at hfg
      exact hfg
    have hG_Ioo : Set.EqOn (FourierTransform.fourier g) G (Set.Ioo (1 : ℝ) 2) := by
      refine Measure.eqOn_open_of_ae_eq (μ := (volume : Measure ℝ)) ?_
        isOpen_Ioo hcont.continuousOn hG_cont.continuousOn
      filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hae_fourier]
        with ξ hξ hfg
      have hmem : ξ ∈ littlewoodPaleyBand := Or.inr ⟨hξ.1.le, hξ.2.le⟩
      rw [littlewoodPaleySymbolFun_apply, Set.indicator_of_mem hmem, one_mul] at hfg
      exact hfg
    have hlim_left :
        Tendsto (FourierTransform.fourier g) (nhdsWithin 1 (Set.Iio 1)) (nhds (0 : ℂ)) := by
      have hsub : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (1 : ℝ) (Set.Iio 1) :=
        Ioo_mem_nhdsLT zero_lt_one
      exact tendsto_const_nhds.congr' (eventually_of_mem hsub fun ξ hξ ↦ (hzero_Ioo hξ).symm)
    have hlim_right :
        Tendsto (FourierTransform.fourier g) (nhdsWithin 1 (Set.Ioi 1)) (nhds (G 1)) := by
      have hsub : Set.Ioo (1 : ℝ) 2 ∈ nhdsWithin (1 : ℝ) (Set.Ioi 1) :=
        Ioo_mem_nhdsGT one_lt_two
      exact (hG_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
        (eventually_of_mem hsub fun ξ hξ ↦ (hG_Ioo hξ).symm)
    have h_at1_0 : FourierTransform.fourier g 1 = 0 :=
      tendsto_nhds_unique (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hlim_left
    have h_at1_G : FourierTransform.fourier g 1 = G 1 :=
      tendsto_nhds_unique (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hlim_right
    have hG1_ne : G 1 ≠ 0 := by
      dsimp only [G]
      exact mul_ne_zero
        (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos Real.pi_pos _).ne')
        (Complex.exp_ne_zero _)
    exact hG1_ne (h_at1_G.symm.trans h_at1_0)
  have hp1 : ¬ ∃ C : NNReal, ∀ f : Lp ℂ 2 (volume : Measure ℝ),
      eLpNorm (littlewoodPaleyProj f) 1 volume ≤ C * eLpNorm f 1 volume := by
    rintro ⟨C, hC⟩
    have hle := hC gaussianWavelet
    rw [hlp_not_one] at hle
    have hfin : (C : ℝ≥0∞) * eLpNorm (gaussianWavelet : ℝ → ℂ) 1 volume < ∞ :=
      ENNReal.mul_lt_top ENNReal.coe_lt_top hgauss_one_lt
    exact not_lt_of_ge hle hfin
  refine ⟨hp1, ?_⟩
  rintro ⟨C, hC⟩
  let u : ℝ → ℂ := littlewoodPaleyProj gaussianWavelet
  have hu_meas : Measurable u :=
    (Lp.stronglyMeasurable (littlewoodPaleyProj gaussianWavelet)).measurable
  have hbound_N : ∀ n : ℕ,
      ∫⁻ x in Set.Icc (-(n : ℝ)) n, ‖u x‖ₑ ∂volume ≤
        (C : ℝ≥0∞) * eLpNorm (gaussianWavelet : ℝ → ℂ) 1 volume := by
    intro n
    let gFun : ℝ → ℂ := fun x ↦ if u x = 0 then 0 else u x / ‖u x‖
    let vFun : ℝ → ℂ := (Set.Icc (-(n : ℝ)) n).indicator gFun
    have hg_meas : Measurable gFun := by
      refine Measurable.ite (hu_meas (MeasurableSet.singleton 0)) measurable_const ?_
      exact Measurable.div hu_meas
        (Complex.continuous_ofReal.measurable.comp (continuous_norm.measurable.comp hu_meas))
    have hv_str : StronglyMeasurable vFun :=
      (hg_meas.indicator measurableSet_Icc).stronglyMeasurable
    have hv_bound : ∀ x : ℝ, ‖vFun x‖ ≤ 1 := fun x ↦ by
      dsimp only [vFun]
      by_cases hx : x ∈ Set.Icc (-(n : ℝ)) n
      · rw [Set.indicator_of_mem hx]; dsimp only [gFun]; split_ifs with h0
        · simp
        · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
            div_self (norm_ne_zero_iff.mpr h0)]
      · rw [Set.indicator_of_notMem hx, norm_zero]; exact zero_le_one
    have hv_mem2 : MeasureTheory.MemLp vFun 2 (volume : Measure ℝ) := by
      have : IsFiniteMeasure (volume.restrict (Set.Icc (-(n : ℝ)) n)) :=
        ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
      have hmem_res : MeasureTheory.MemLp vFun 2 (volume.restrict (Set.Icc (-(n : ℝ)) n)) :=
        MeasureTheory.MemLp.of_bound hv_str.aestronglyMeasurable 1 (Eventually.of_forall hv_bound)
      have heLp_eq : eLpNorm vFun 2 volume =
          eLpNorm vFun 2 (volume.restrict (Set.Icc (-(n : ℝ)) n)) := by
        rw [← eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Icc.nullMeasurableSet]
        congr 1; ext x; dsimp only [vFun]; by_cases hx : x ∈ Set.Icc (-(n : ℝ)) n <;> simp [hx]
      rw [MeasureTheory.memLp_iff, heLp_eq]; exact hmem_res.eLpNorm_lt_top
    let v : Lp ℂ 2 (volume : Measure ℝ) := hv_mem2.toLp vFun
    have hv_top_le : eLpNorm (v : ℝ → ℂ) ∞ (volume : Measure ℝ) ≤ 1 := by
      rw [eLpNorm_congr_ae hv_mem2.coeFn_toLp, eLpNorm_exponent_top hv_str.aestronglyMeasurable]
      simpa only [ENNReal.ofReal_one] using
        (eLpNormEssSup_le_of_ae_bound (Eventually.of_forall hv_bound) :
          eLpNormEssSup vFun volume ≤ ENNReal.ofReal 1)
    have hCv : eLpNorm (littlewoodPaleyProj v : ℝ → ℂ) ∞ (volume : Measure ℝ) ≤ C := by
      calc eLpNorm (littlewoodPaleyProj v : ℝ → ℂ) ∞ volume
          ≤ C * eLpNorm (v : ℝ → ℂ) ∞ volume := hC v
        _ ≤ C * 1 := by gcongr
        _ = C := mul_one _
    have hinner_eq : ∫ x in Set.Icc (-(n : ℝ)) n, (‖u x‖ : ℂ) =
        ⟪littlewoodPaleyProj v, gaussianWavelet⟫_ℂ := by
      have h1 : ⟪littlewoodPaleyProj v, gaussianWavelet⟫_ℂ =
          ⟪v, littlewoodPaleyProj gaussianWavelet⟫_ℂ := by
        rw [← ContinuousLinearMap.adjoint_inner_right, littlewoodPaleyProj_adjoint]
      rw [h1, L2.inner_def]
      have hae : (fun x : ℝ ↦ ⟪(v : ℝ → ℂ) x, u x⟫_ℂ) =ᵐ[volume]
          (Set.Icc (-(n : ℝ)) n).indicator (fun x ↦ (‖u x‖ : ℂ)) := by
        filter_upwards [hv_mem2.coeFn_toLp] with x hx
        rw [hx, RCLike.inner_apply, mul_comm]
        change starRingEnd ℂ ((Set.Icc (-(n : ℝ)) n).indicator gFun x) * u x = _
        by_cases hxI : x ∈ Set.Icc (-(n : ℝ)) n
        · rw [Set.indicator_of_mem hxI, Set.indicator_of_mem hxI]
          dsimp only [gFun]
          split_ifs with h0
          · simp [h0]
          · rw [map_div₀, Complex.conj_ofReal, div_mul_eq_mul_div, Complex.conj_mul',
              ← Complex.ofReal_pow, sq, Complex.ofReal_mul, mul_div_assoc,
              div_self (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0)), mul_one]
        · rw [Set.indicator_of_notMem hxI, Set.indicator_of_notMem hxI, map_zero, zero_mul]
      rw [integral_congr_ae hae, integral_indicator measurableSet_Icc]
    have hg_norm_int : Integrable (fun x : ℝ ↦ ‖(gaussianWavelet : ℝ → ℂ) x‖) volume := by
      refine hgauss_int.norm.congr ?_
      have hae : (gaussianWavelet : ℝ → ℂ) =ᵐ[volume] fun x : ℝ ↦ Complex.exp (-(x : ℂ) ^ 2) := by
        rw [gaussianWavelet_def]; exact memLp_gaussianFun.coeFn_toLp
      filter_upwards [hae] with x hx; rw [hx]
    have hpv_ae : ∀ᵐ x ∂volume, ‖(littlewoodPaleyProj v : ℝ → ℂ) x‖ ≤ C := by
      filter_upwards [ae_le_eLpNormEssSup (f := (littlewoodPaleyProj v : ℝ → ℂ)) (μ := volume)]
        with x hx
      have hle' : ‖(littlewoodPaleyProj v : ℝ → ℂ) x‖ₑ ≤ C :=
        hx.trans ((eLpNorm_exponent_top (Lp.aestronglyMeasurable (littlewoodPaleyProj v))).symm ▸
          hCv)
      rwa [eNorm_le_coe] at hle'
    have hnorm_le : ‖⟪littlewoodPaleyProj v, gaussianWavelet⟫_ℂ‖ ≤
        C * (∫ x : ℝ, ‖(gaussianWavelet : ℝ → ℂ) x‖) := by
      have hint_pv : Integrable (fun x : ℝ ↦ ‖(littlewoodPaleyProj v : ℝ → ℂ) x‖ *
          ‖(gaussianWavelet : ℝ → ℂ) x‖) volume := by
        refine (hg_norm_int.const_mul (C : ℝ)).mono'
          ((Lp.aestronglyMeasurable _).norm.mul (Lp.aestronglyMeasurable _).norm) ?_
        filter_upwards [hpv_ae] with x hnx
        rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
        exact mul_le_mul_of_nonneg_right hnx (norm_nonneg _)
      have hlin : ‖⟪littlewoodPaleyProj v, gaussianWavelet⟫_ℂ‖ ≤
          ∫ x : ℝ, ‖(littlewoodPaleyProj v : ℝ → ℂ) x‖ * ‖(gaussianWavelet : ℝ → ℂ) x‖ := by
        rw [L2.inner_def]
        refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae ?_)
        filter_upwards with x; rw [RCLike.inner_apply, norm_mul, RCLike.norm_conj, mul_comm]
      refine hlin.trans ((integral_mono_ae hint_pv (hg_norm_int.const_mul (C : ℝ)) ?_).trans_eq
        (integral_const_mul _ _))
      filter_upwards [hpv_ae] with x hnx
      exact mul_le_mul_of_nonneg_right hnx (norm_nonneg _)
    have hnorm_in : ‖(∫ x in Set.Icc (-(n : ℝ)) n, (‖u x‖ : ℂ))‖ =
        ∫ x in Set.Icc (-(n : ℝ)) n, ‖u x‖ := by
      have heq : (∫ x in Set.Icc (-(n : ℝ)) n, (‖u x‖ : ℂ)) =
          ((∫ x in Set.Icc (-(n : ℝ)) n, ‖u x‖ : ℝ) : ℂ) := integral_ofReal
      rw [heq, Complex.norm_real, Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Icc
        fun _ _ ↦ norm_nonneg _)]
    have hu_intOn : IntegrableOn (fun x : ℝ ↦ ‖u x‖) (Set.Icc (-(n : ℝ)) n) volume := by
      have : IsFiniteMeasure (volume.restrict (Set.Icc (-(n : ℝ)) n)) :=
        ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
      exact ((Lp.memLp (littlewoodPaleyProj gaussianWavelet)).mono_measure
        Measure.restrict_le_self).integrable one_le_two |>.norm
    have h_enorm_eq : ∫⁻ x in Set.Icc (-(n : ℝ)) n, ‖u x‖ₑ ∂volume =
        ENNReal.ofReal (∫ x in Set.Icc (-(n : ℝ)) n, ‖u x‖) := by
      have heq : (fun x : ℝ ↦ ‖u x‖ₑ) = fun x : ℝ ↦ ENNReal.ofReal ‖u x‖ := by
        ext x; exact (ofReal_norm (u x)).symm
      rw [heq]
      exact (ofReal_integral_eq_lintegral_ofReal hu_intOn
        (Eventually.of_forall fun _ ↦ norm_nonneg _)).symm
    have hg_enorm_eq : eLpNorm (gaussianWavelet : ℝ → ℂ) 1 volume =
        ENNReal.ofReal (∫ x : ℝ, ‖(gaussianWavelet : ℝ → ℂ) x‖) := by
      rw [eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _)]
      have heq : (fun x : ℝ ↦ ‖(gaussianWavelet : ℝ → ℂ) x‖ₑ) =
          fun x : ℝ ↦ ENNReal.ofReal ‖(gaussianWavelet : ℝ → ℂ) x‖ := by
        ext x; exact (ofReal_norm ((gaussianWavelet : ℝ → ℂ) x)).symm
      rw [heq]
      exact (ofReal_integral_eq_lintegral_ofReal hg_norm_int
        (Eventually.of_forall fun _ ↦ norm_nonneg _)).symm
    rw [h_enorm_eq, hg_enorm_eq, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (NNReal.coe_nonneg C)]
    exact ENNReal.ofReal_le_ofReal (by
      calc ∫ x in Set.Icc (-(n : ℝ)) n, ‖u x‖
          = ‖⟪littlewoodPaleyProj v, gaussianWavelet⟫_ℂ‖ := by rw [← hnorm_in, hinner_eq]
        _ ≤ C * ∫ x : ℝ, ‖(gaussianWavelet : ℝ → ℂ) x‖ := hnorm_le)
  have hdir : Directed (· ⊆ ·) (fun n : ℕ ↦ Set.Icc (-(n : ℝ)) n) := fun i j ↦
    ⟨max i j, Set.Icc_subset_Icc (neg_le_neg (Nat.cast_le.mpr (le_max_left _ _)))
      (Nat.cast_le.mpr (le_max_left _ _)),
      Set.Icc_subset_Icc (neg_le_neg (Nat.cast_le.mpr (le_max_right _ _)))
        (Nat.cast_le.mpr (le_max_right _ _))⟩
  have huniv : (⋃ n : ℕ, Set.Icc (-(n : ℝ)) n) = Set.univ := by
    ext x; simp only [Set.mem_iUnion, Set.mem_Icc, Set.mem_univ, iff_true]
    obtain ⟨n, hn⟩ := exists_nat_ge |x|
    exact ⟨n, by linarith [abs_le.mp hn], by linarith [abs_le.mp hn]⟩
  have hle_total :
      eLpNorm u 1 volume ≤ (C : ℝ≥0∞) * eLpNorm (gaussianWavelet : ℝ → ℂ) 1 volume := by
    rw [eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _), ← setLIntegral_univ, ← huniv,
      setLIntegral_iUnion_of_directed _ hdir]
    exact iSup_le hbound_N
  rw [show u = (littlewoodPaleyProj gaussianWavelet : ℝ → ℂ) from rfl, hlp_not_one] at hle_total
  exact not_lt_of_ge hle_total (ENNReal.mul_lt_top ENNReal.coe_lt_top hgauss_one_lt)

/-! ### 11. Example 25 (`lines 632 & 645`): Subgroup Typo `(0, t)` and `p = 1` Prefactor PDE -/

/-- In `covariant-transfrom.tex` Example 25 (line 632), the translation one-parameter subgroup of
`Aff` is printed as `(0, t)`, which fails `a > 0` (`¬ (0 : ℝ) < 0`) so `(0, t) ∉ Aff`; the true
translation subgroup is `(1, t)` (`affSubgroupN`). Moreover, at `p = 1` (`line 645`), the raw
covariant transform `W = 𝒲₁(F_+) f` carries an `a¹` prefactor and satisfies the eigenvalue equation
`(L_A - i L_N) W = W` (non-zero on `f(t) = (π (t² + 1))⁻¹`), whereas `a⁻¹ W` satisfies
`(L_A - i L_N)(a⁻¹ W) = 0`. -/
theorem errata_ex25_subgroup_typo_and_pde :
    ¬ (0 : ℝ) < 0 ∧
    (∀ t : ℝ, (affSubgroupN (Multiplicative.ofAdd t)).val = (1, t)) ∧
    (∀ f : Lp ℂ 1 (volume : Measure ℝ), ∀ g : Aff,
      leftInvariantDerivA
          (covariantTransformRep (affineLpRep 1) (cauchyPlusFunctional 1 ENNReal.one_ne_top) f) g -
        Complex.I * leftInvariantDerivN
          (covariantTransformRep (affineLpRep 1) (cauchyPlusFunctional 1 ENNReal.one_ne_top) f) g =
        covariantTransformRep (affineLpRep 1) (cauchyPlusFunctional 1 ENNReal.one_ne_top) f g) ∧
    ∃ (f : Lp ℂ 1 (volume : Measure ℝ)) (g : Aff),
      leftInvariantDerivA
          (covariantTransformRep (affineLpRep 1) (cauchyPlusFunctional 1 ENNReal.one_ne_top) f) g -
        Complex.I * leftInvariantDerivN
          (covariantTransformRep (affineLpRep 1) (cauchyPlusFunctional 1 ENNReal.one_ne_top) f) g ≠
        0 := by
  refine ⟨lt_irrefl 0, fun t ↦ Prod.ext rfl rfl, fun f g ↦
    eigenEquation_covariantTransformRep_cauchyPlus_one f g, ?_⟩
  let fFun : ℝ → ℂ := fun t ↦ ((Real.pi * (t ^ 2 + 1) : ℝ) : ℂ)⁻¹
  have hf_int : Integrable fFun volume := errata_poissonFun_integrable
  have hf_mem : MemLp fFun 1 (volume : Measure ℝ) := memLp_one_iff_integrable.mpr hf_int
  let f : Lp ℂ 1 (volume : Measure ℝ) := hf_mem.toLp fFun
  refine ⟨f, Aff.mkPair 1 0 one_pos, ?_⟩
  rw [eigenEquation_covariantTransformRep_cauchyPlus_one f (Aff.mkPair 1 0 one_pos),
    covariantTransformRep_cauchyPlus, ENNReal.toReal_one, div_one, Aff.a_mkPair, Real.one_rpow,
    Complex.ofReal_one, one_mul, Aff.smul_upperHalfPlane_I, Aff.a_mkPair, Aff.b_mkPair,
    Complex.ofReal_zero, zero_add, Complex.ofReal_one, one_mul, cauchyIntegral_def]
  intro h0
  have hpi : (2 * Real.pi * Complex.I : ℂ)⁻¹ ≠ 0 :=
    inv_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero)
  have hint0 : (∫ y : ℝ, ((y : ℂ) - Complex.I)⁻¹ * (f : ℝ → ℂ) y) = 0 :=
    (mul_eq_zero.mp h0).resolve_left hpi
  have hae : (fun y : ℝ ↦ ((y : ℂ) - Complex.I)⁻¹ * (f : ℝ → ℂ) y) =ᵐ[volume]
      fun y : ℝ ↦ ((y : ℂ) - Complex.I)⁻¹ * fFun y := by
    filter_upwards [hf_mem.coeFn_toLp] with y hy; rw [hy]
  rw [integral_congr_ae hae] at hint0
  have him0 := congrArg Complex.im hint0
  have hint_c : Integrable (fun y : ℝ ↦ ((y : ℂ) - Complex.I)⁻¹ * fFun y) volume := by
    refine hf_int.norm.mono' (Continuous.aestronglyMeasurable (Continuous.mul
      (Continuous.inv₀ (by fun_prop) fun y h ↦ by simpa using congrArg Complex.im h)
      (Continuous.inv₀ (by fun_prop) fun y ↦ Complex.ofReal_ne_zero.mpr
        (by positivity : (0 : ℝ) < Real.pi * (y ^ 2 + 1)).ne'))) ?_
    filter_upwards with y; rw [norm_mul, norm_inv]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (inv_le_one_of_one_le₀ (by simpa using Complex.abs_im_le_norm ((y : ℂ) - Complex.I)))
  change RCLike.im (∫ y : ℝ, ((y : ℂ) - Complex.I)⁻¹ * fFun y) = 0 at him0
  rw [← integral_im hint_c] at him0
  have him_eq : (fun y : ℝ ↦ RCLike.im (((y : ℂ) - Complex.I)⁻¹ * fFun y)) =
      fun y : ℝ ↦ Real.pi⁻¹ * (y ^ 2 + 1)⁻¹ ^ 2 := by
    ext y; dsimp only [fFun]
    change (((y : ℂ) - Complex.I)⁻¹ * ((Real.pi * (y ^ 2 + 1) : ℝ) : ℂ)⁻¹).im = _
    rw [Complex.inv_def ((y : ℂ) - Complex.I), ← Complex.ofReal_inv,
      show Complex.normSq ((y : ℂ) - Complex.I) = y ^ 2 + 1 by rw [Complex.normSq_apply]; simp [sq]]
    simp only [map_sub, Complex.conj_ofReal, Complex.conj_I, sub_neg_eq_add, Complex.mul_im,
      Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_im, mul_zero, zero_add,
      one_mul]
    field_simp [Real.pi_ne_zero]
  rw [him_eq] at him0
  have hint_im : Integrable (fun y : ℝ ↦ Real.pi⁻¹ * (y ^ 2 + 1)⁻¹ ^ 2) volume :=
    (RCLike.imCLM.integrable_comp hint_c).congr (Eventually.of_forall (congrFun him_eq))
  have hpos : 0 < ∫ y : ℝ, Real.pi⁻¹ * (y ^ 2 + 1)⁻¹ ^ 2 := by
    rw [integral_pos_iff_support_of_nonneg (fun y ↦ by positivity) hint_im]
    exact lt_of_lt_of_le (by simp) (measure_mono fun y (_ : y ∈ Set.Ioo (0 : ℝ) 1) ↦ by
      rw [Function.mem_support]; positivity)
  linarith

end Papers.arxiv_1011_3947
