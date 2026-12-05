module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gelio Alves, Yi-Kuo Yu, "Combining
   independent, arbitrarily weighted P-values: a new solution to an old problem using a novel
   expansion with controllable accuracy", arXiv:1011.6627, https://arxiv.org/abs/1011.6627.
   Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1011_6627.PartialFractions
public import TauCeti.Probability.Distributions.Hypoexponential.PDF

import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Probability.Independence.CharacteristicFunction
import TauCeti.Probability.Distributions.Gamma.PDF
import TauCeti.Probability.Distributions.Hypoexponential.Positivity

/-!
# Grouped P-Value Density, Calculus Recovery, and Complex Fourier Representation

This module identifies `groupedPDF τ r n` with the Jacobian-transformed hypoexponential density on
`(0, 1)`, proves derivative and Lebesgue integral recovery identities connecting `groupedPDF`,
`groupedTildePDF`, `groupedUnifiedCDF`, and `groupedTildeCDF`, establishes global continuity of
`hypoexponentialPDFReal r` when at least two exponential variables are summed, and derives the
complex Fourier-inversion integral representations of `groupedPDF` and `groupedTildePDF`.

## Main declarations

* `groupedPDF_eq_inv_mul_hypoexponentialPDFReal`, `groupedPDF_pos`, `groupedTildePDF_pos`:
  identification of `groupedPDF` with `τ⁻¹ * hypoexponentialPDFReal` and strict positivity on
  `(0, 1)`.
* `hasDerivAt_groupedTildeCDF`, `hasDerivAt_groupedUnifiedCDF`,
  `integrableOn_groupedTildePDF_exp_neg_Ici`, `integrableOn_groupedPDF_exp_neg_Ici`,
  `setIntegral_groupedTildePDF_exp_neg_Ici`, `setIntegral_groupedPDF_exp_neg_Ici`,
  `integrableOn_groupedTildePDF_Ioc`, `integrableOn_groupedPDF_Ioc`,
  `setIntegral_groupedTildePDF_Ioc`, `setIntegral_groupedPDF_Ioc`: termwise differentiation and
  improper/interval integral recovery of the grouped CDFs.
* `continuous_hypoexponentialPDFReal_of_two_le_card`, `integrable_prod_one_div_add_I_mul`,
  `ofReal_hypoexponentialPDFReal_eq_fourier_integral`: global continuity, rational kernel
  integrability, and complex Fourier-inversion integral for hypoexponential densities with at least
  two summands.
* `ofReal_groupedPDF_eq_fourier_integral`, `ofReal_groupedTildePDF_eq_fourier_integral`: complex
  Fourier-integral representation of `groupedPDF` and `groupedTildePDF`.

## Source correspondence

Formalizes Eqs. (11), (12), (13), (14), and the integral recovery relation
`F(τ) = ∫_0^τ f(τ') dτ' = ∫_t^∞ f(e^{-t'}) e^{-t'} dt'` of Section 4 of Gelio Alves and
Yi-Kuo Yu (`arXiv:1011.6627v1`, `Stat_corr_arXiv.tex`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal FourierTransform Finset RealInnerProductSpace

namespace Papers.arxiv_1011_6627

/-! ### Section 1: Density, Derivative, and Integral Recovery -/

section DensityAndCalculus

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

private lemma prod_groupedAlpha_update (r : κ → ℝ) (n : κ → ℕ) (k : κ) (g : κ → ℕ) (gk : ℕ) :
    (∏ j ∈ Finset.univ.erase k, groupedAlpha r n (Function.update g k gk j) j k) =
      ∏ j ∈ Finset.univ.erase k, groupedAlpha r n (g j) j k :=
  Finset.prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.mem_erase.1 hj).1]

omit [DecidableEq κ] in
private lemma image_groupedInvWeights_eq_density {r : κ → ℝ} {n : κ → ℕ}
    (hn : ∀ k, 0 < n k) :
    (Finset.univ : Finset (Σ l : κ, Fin (n l))).image (groupedInvWeights n r) =
      Finset.univ.image r := by
  ext ρ
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Sigma.exists, groupedInvWeights_apply]
  exact ⟨fun ⟨l, _, h⟩ ↦ ⟨l, h⟩, fun ⟨l, h⟩ ↦ ⟨l, ⟨0, hn l⟩, h⟩⟩

omit [DecidableEq κ] in
private lemma card_filter_groupedInvWeights_eq_density {r : κ → ℝ}
    (hinj : Function.Injective r) (n : κ → ℕ) (k : κ) :
    #{idx : Σ l : κ, Fin (n l) | groupedInvWeights n r idx = r k} = n k := by
  have hbij : ({idx : Σ l : κ, Fin (n l) | groupedInvWeights n r idx = r k} : Finset _) =
      (Finset.univ : Finset (Fin (n k))).map ⟨Sigma.mk k, sigma_mk_injective⟩ := by
    ext ⟨l, j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, groupedInvWeights_apply, hinj.eq_iff,
      Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro rfl; exact ⟨j, rfl⟩
    · rintro ⟨a, h⟩; exact (Sigma.mk.inj_iff.1 h).1.symm
  rw [hbij, Finset.card_map, Finset.card_fin]

/-- On `τ ∈ (0, 1)`, `groupedPDF τ r n` equals `τ⁻¹` times the hypoexponential density
`hypoexponentialPDFReal (groupedInvWeights n r)` evaluated at `-log τ`. -/
theorem groupedPDF_eq_inv_mul_hypoexponentialPDFReal {r : κ → ℝ} {n : κ → ℕ} {τ : ℝ}
    (hn : ∀ k, 0 < n k) (hr : ∀ k, 0 < r k) (hinj : Function.Injective r) (hτ : τ ∈ Ioo 0 1) :
    groupedPDF τ r n =
      τ⁻¹ * TauCeti.Probability.hypoexponentialPDFReal (groupedInvWeights n r) (-Real.log τ) := by
  have ht : 0 < -Real.log τ := neg_pos.2 (Real.log_neg hτ.1 hτ.2)
  have hexp_inv : Real.exp (-Real.log τ) = τ⁻¹ := by rw [Real.exp_neg, Real.exp_log hτ.1]
  have hrpos : ∀ idx, 0 < groupedInvWeights n r idx := fun idx ↦ by
    rw [groupedInvWeights_apply]; exact hr idx.1
  rw [TauCeti.Probability.hypoexponentialPDFReal_of_pos hrpos ht,
    image_groupedInvWeights_eq_density hn, Finset.sum_image fun _ _ _ _ h ↦ hinj h,
    groupedPDF_def, groupedTildePDF_def, hexp_inv, mul_left_comm (∏ l, r l ^ n l)]
  congr 1; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [card_filter_groupedInvWeights_eq_density hinj n k,
    sum_piAntidiag_univ_sub_one_eq_sum_range (hn k), Finset.mul_sum]
  refine Finset.sum_nbij' (fun gk ↦ gk + 1) (fun m ↦ m - 1)
    (fun gk hgk ↦ ?_) (fun m hm ↦ ?_) (fun _ _ ↦ by omega) (fun m hm ↦ ?_) fun gk hgk ↦ ?_
  · simp only [Finset.mem_range] at hgk; simp only [Finset.mem_Icc]; omega
  · simp only [Finset.mem_Icc] at hm; simp only [Finset.mem_range]; omega
  · simp only [Finset.mem_Icc] at hm; omega
  · rw [Nat.add_sub_cancel,
      hypoexponentialCoeff_groupedInvWeights_eq hn hinj (Finset.mem_range.1 hgk)]
    simp_rw [Function.update_self, prod_groupedAlpha_update, ← Finset.mul_sum]
    ring

/-- Strict positivity of `groupedPDF τ r n` on `τ ∈ (0, 1)`. -/
theorem groupedPDF_pos [Nonempty κ] {r : κ → ℝ} {n : κ → ℕ} {τ : ℝ}
    (hn : ∀ k, 0 < n k) (hr : ∀ k, 0 < r k) (hinj : Function.Injective r) (hτ : τ ∈ Ioo 0 1) :
    0 < groupedPDF τ r n := by
  let k₀ : κ := Classical.arbitrary κ
  let _ : Nonempty (Σ l : κ, Fin (n l)) := ⟨⟨k₀, ⟨0, hn k₀⟩⟩⟩
  have hrpos : ∀ idx, 0 < groupedInvWeights n r idx := fun idx ↦ by
    rw [groupedInvWeights_apply]; exact hr idx.1
  rw [groupedPDF_eq_inv_mul_hypoexponentialPDFReal hn hr hinj hτ]
  exact mul_pos (inv_pos.2 hτ.1) (TauCeti.Probability.hypoexponentialPDFReal_pos
    hrpos (neg_pos.2 (Real.log_neg hτ.1 hτ.2)))

/-- Strict positivity of `groupedTildePDF τ r n` on `τ ∈ (0, 1)`. -/
theorem groupedTildePDF_pos [Nonempty κ] {r : κ → ℝ} {n : κ → ℕ} {τ : ℝ}
    (hn : ∀ k, 0 < n k) (hr : ∀ k, 0 < r k) (hinj : Function.Injective r) (hτ : τ ∈ Ioo 0 1) :
    0 < groupedTildePDF τ r n := by
  have hpdf := groupedPDF_pos hn hr hinj hτ
  rw [groupedPDF_def] at hpdf
  exact (mul_pos_iff_of_pos_left (Finset.prod_pos fun l _ ↦ pow_pos (hr l) (n l))).1 hpdf

/-- Differentiating `groupedTildeCDF τ' r n` at `τ ∈ (0, 1)` yields `groupedTildePDF τ r n`. -/
theorem hasDerivAt_groupedTildeCDF {r : κ → ℝ} {n : κ → ℕ} {τ : ℝ}
    (hn : ∀ k, 0 < n k) (hr : ∀ k, 0 < r k) (hτ : τ ∈ Ioo 0 1) :
    HasDerivAt (fun τ' ↦ groupedTildeCDF τ' r n) (groupedTildePDF τ r n) τ := by
  rw [funext fun τ' ↦ groupedTildeCDF_def τ' r n]
  have hderiv_sum : HasDerivAt
      (fun τ' ↦ ∑ k, ∑ gk ∈ Finset.range (n k),
        (1 / r k ^ (gk + 1)) * erlangSurvivalH (r k * (-Real.log τ')) gk *
          ∑ g ∈ (Finset.univ.erase k).piAntidiag (n k - 1 - gk),
            ∏ j ∈ Finset.univ.erase k, groupedAlpha r n (g j) j k)
      (∑ k, ∑ gk ∈ Finset.range (n k),
        Real.exp (-Real.log τ) * ((-Real.log τ) ^ gk / (gk.factorial : ℝ) *
          Real.exp (-(r k * (-Real.log τ)))) *
          ∑ g ∈ (Finset.univ.erase k).piAntidiag (n k - 1 - gk),
            ∏ j ∈ Finset.univ.erase k, groupedAlpha r n (g j) j k) τ := by
    refine HasDerivAt.fun_sum fun k _ ↦ HasDerivAt.fun_sum fun gk _ ↦ ?_
    have hin := ((Real.hasDerivAt_log hτ.1.ne').neg).const_mul (r k)
    have hout := (hasDerivAt_erlangSurvivalH (r k * (-Real.log τ)) gk).comp τ hin
    refine ((hout.const_mul (1 / r k ^ (gk + 1))).mul_const _).congr_deriv ?_
    have hexp_inv : τ⁻¹ = Real.exp (-Real.log τ) := by rw [Real.exp_neg, Real.exp_log hτ.1]
    have hrk_ne : r k ≠ 0 := (hr k).ne'
    rw [hexp_inv, mul_pow, pow_succ]; field_simp [hrk_ne]
  refine hderiv_sum.congr_deriv ?_
  rw [groupedTildePDF_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [sum_piAntidiag_univ_sub_one_eq_sum_range (hn k), Finset.mul_sum]
  refine Finset.sum_congr rfl fun gk _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  simp only [Function.update_self, prod_groupedAlpha_update]; ring

/-- Differentiating `groupedUnifiedCDF τ' r n` at `τ ∈ (0, 1)` yields `groupedPDF τ r n`. -/
theorem hasDerivAt_groupedUnifiedCDF {r : κ → ℝ} {n : κ → ℕ} {τ : ℝ}
    (hn : ∀ k, 0 < n k) (hr : ∀ k, 0 < r k) (hτ : τ ∈ Ioo 0 1) :
    HasDerivAt (fun τ' ↦ groupedUnifiedCDF τ' r n) (groupedPDF τ r n) τ := by
  rw [funext fun τ' ↦ groupedUnifiedCDF_eq_prod_mul_groupedTildeCDF τ' (fun k ↦ (hr k).ne') n,
    groupedPDF_def]
  exact (hasDerivAt_groupedTildeCDF hn hr hτ).const_mul (∏ l, r l ^ n l)

private lemma groupedTildePDF_exp_neg_mul_exp (t' : ℝ) (r : κ → ℝ) (n : κ → ℕ) :
    groupedTildePDF (Real.exp (-t')) r n * Real.exp (-t') =
      ∑ k, ∑ g ∈ (Finset.univ : Finset κ).piAntidiag (n k - 1),
        (∏ j ∈ Finset.univ.erase k, groupedAlpha r n (g j) j k) *
          (t' ^ (g k) / ((g k).factorial : ℝ) * Real.exp (-(r k * t'))) := by
  rw [groupedTildePDF_def, Real.log_exp, neg_neg, mul_right_comm, ← Real.exp_add,
    add_neg_cancel, Real.exp_zero, one_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- For positive group rates `r`, `t' ↦ groupedTildePDF (exp (-t')) r n * exp (-t')` is Lebesgue
integrable on every upper ray `[a, ∞)`. -/
theorem integrableOn_groupedTildePDF_exp_neg_Ici {r : κ → ℝ} (hr : ∀ k, 0 < r k) (n : κ → ℕ)
    (a : ℝ) :
    IntegrableOn (fun t' ↦ groupedTildePDF (Real.exp (-t')) r n * Real.exp (-t')) (Ici a) := by
  rw [funext fun t' ↦ groupedTildePDF_exp_neg_mul_exp t' r n]
  exact integrable_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun g _ ↦
    (integrableOn_pow_div_factorial_mul_exp_Ici (hr k) (g k) a).const_mul _

/-- For positive group rates `r`, `t' ↦ groupedPDF (exp (-t')) r n * exp (-t')` is Lebesgue
integrable on every upper ray `[a, ∞)`. -/
theorem integrableOn_groupedPDF_exp_neg_Ici {r : κ → ℝ} (hr : ∀ k, 0 < r k) (n : κ → ℕ)
    (a : ℝ) :
    IntegrableOn (fun t' ↦ groupedPDF (Real.exp (-t')) r n * Real.exp (-t')) (Ici a) := by
  have hfun : (fun t' ↦ groupedPDF (Real.exp (-t')) r n * Real.exp (-t')) =
      fun t' ↦ (∏ l, r l ^ n l) * (groupedTildePDF (Real.exp (-t')) r n * Real.exp (-t')) := by
    ext t'; rw [groupedPDF_def, mul_assoc]
  rw [hfun]
  exact (integrableOn_groupedTildePDF_exp_neg_Ici hr n a).const_mul _

/-- Tail integral recovery for `groupedTildeCDF` in logarithmic coordinates `t' = -log τ'`:
`∫ t' in Ici (-log τ), groupedTildePDF (exp (-t')) r n * exp (-t') = groupedTildeCDF τ r n`. -/
theorem setIntegral_groupedTildePDF_exp_neg_Ici {r : κ → ℝ} {n : κ → ℕ}
    (hn : ∀ k, 0 < n k) (hr : ∀ k, 0 < r k) (τ : ℝ) :
    ∫ t' in Ici (-Real.log τ), groupedTildePDF (Real.exp (-t')) r n * Real.exp (-t') =
      groupedTildeCDF τ r n := by
  rw [funext fun t' ↦ groupedTildePDF_exp_neg_mul_exp t' r n,
    integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun g _ ↦
      (integrableOn_pow_div_factorial_mul_exp_Ici (hr k) (g k) (-Real.log τ)).const_mul _,
    groupedTildeCDF_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_finsetSum _ fun g _ ↦
      (integrableOn_pow_div_factorial_mul_exp_Ici (hr k) (g k) (-Real.log τ)).const_mul _,
    sum_piAntidiag_univ_sub_one_eq_sum_range (hn k)]
  refine Finset.sum_congr rfl fun gk _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  simp only [Function.update_self, prod_groupedAlpha_update]
  rw [integral_const_mul, setIntegral_pow_div_factorial_mul_exp_Ici (hr k) gk (-Real.log τ)]
  ring

/-- Tail integral recovery for `groupedUnifiedCDF` in logarithmic coordinates `t' = -log τ'`:
`∫ t' in Ici (-log τ), groupedPDF (exp (-t')) r n * exp (-t') = groupedUnifiedCDF τ r n`. -/
theorem setIntegral_groupedPDF_exp_neg_Ici {r : κ → ℝ} {n : κ → ℕ}
    (hn : ∀ k, 0 < n k) (hr : ∀ k, 0 < r k) (τ : ℝ) :
    ∫ t' in Ici (-Real.log τ), groupedPDF (Real.exp (-t')) r n * Real.exp (-t') =
      groupedUnifiedCDF τ r n := by
  have hfun : (fun t' ↦ groupedPDF (Real.exp (-t')) r n * Real.exp (-t')) =
      fun t' ↦ (∏ l, r l ^ n l) * (groupedTildePDF (Real.exp (-t')) r n * Real.exp (-t')) := by
    ext t'; rw [groupedPDF_def, mul_assoc]
  rw [hfun, integral_const_mul, setIntegral_groupedTildePDF_exp_neg_Ici hn hr τ,
    groupedUnifiedCDF_eq_prod_mul_groupedTildeCDF τ (fun k ↦ (hr k).ne') n]

private lemma image_exp_neg_Ici {τ : ℝ} (hτ : 0 < τ) :
    (fun t' : ℝ ↦ Real.exp (-t')) '' Ici (-Real.log τ) = Ioc 0 τ := by
  ext y
  simp only [mem_image, mem_Ici, mem_Ioc]
  constructor
  · rintro ⟨t', ht', rfl⟩
    exact ⟨Real.exp_pos (-t'), (Real.le_log_iff_exp_le hτ).1 (by linarith)⟩
  · rintro ⟨hy0, hyτ⟩
    refine ⟨-Real.log y, ?_, by rw [neg_neg, Real.exp_log hy0]⟩
    linarith [Real.log_le_log hy0 hyτ]

/-- For positive group rates `r` and `τ ∈ (0, 1]`, `groupedTildePDF · r n` is Lebesgue integrable
on `(0, τ]`. -/
theorem integrableOn_groupedTildePDF_Ioc {r : κ → ℝ} {n : κ → ℕ} (hr : ∀ k, 0 < r k)
    {τ : ℝ} (hτ : τ ∈ Ioc 0 1) :
    IntegrableOn (fun τ' ↦ groupedTildePDF τ' r n) (Ioc 0 τ) := by
  rw [← image_exp_neg_Ici hτ.1,
    integrableOn_image_iff_integrableOn_abs_deriv_smul (f' := fun t' ↦ -Real.exp (-t'))
      measurableSet_Ici
      (fun t' _ ↦ (((hasDerivAt_neg t').exp).congr_deriv (by ring)).hasDerivWithinAt)
      (fun x _ y _ hxy ↦ neg_injective (Real.exp_injective hxy))]
  refine (integrableOn_groupedTildePDF_exp_neg_Ici hr n (-Real.log τ)).congr_fun (fun t' _ ↦ ?_)
    measurableSet_Ici
  simp [mul_comm]

/-- For positive group rates `r` and `τ ∈ (0, 1]`, `groupedPDF · r n` is Lebesgue integrable on
`(0, τ]`. -/
theorem integrableOn_groupedPDF_Ioc {r : κ → ℝ} {n : κ → ℕ} (hr : ∀ k, 0 < r k)
    {τ : ℝ} (hτ : τ ∈ Ioc 0 1) :
    IntegrableOn (fun τ' ↦ groupedPDF τ' r n) (Ioc 0 τ) := by
  rw [funext fun τ' ↦ groupedPDF_def τ' r n]
  exact (integrableOn_groupedTildePDF_Ioc hr hτ).const_mul _

/-- Integral recovery `∫ τ' in Ioc 0 τ, groupedTildePDF τ' r n = groupedTildeCDF τ r n` for
`τ ∈ (0, 1]`. -/
theorem setIntegral_groupedTildePDF_Ioc {r : κ → ℝ} {n : κ → ℕ}
    (hn : ∀ k, 0 < n k) (hr : ∀ k, 0 < r k) {τ : ℝ} (hτ : τ ∈ Ioc 0 1) :
    ∫ τ' in Ioc 0 τ, groupedTildePDF τ' r n = groupedTildeCDF τ r n := by
  rw [← image_exp_neg_Ici hτ.1,
    integral_image_eq_integral_abs_deriv_smul (f' := fun t' ↦ -Real.exp (-t')) measurableSet_Ici
      (fun t' _ ↦ (((hasDerivAt_neg t').exp).congr_deriv (by ring)).hasDerivWithinAt)
      (fun x _ y _ hxy ↦ neg_injective (Real.exp_injective hxy)),
    ← setIntegral_groupedTildePDF_exp_neg_Ici hn hr τ]
  exact setIntegral_congr_fun measurableSet_Ici fun t' _ ↦ by simp [mul_comm]

/-- Integral recovery `∫ τ' in Ioc 0 τ, groupedPDF τ' r n = groupedUnifiedCDF τ r n` for
`τ ∈ (0, 1]`. -/
theorem setIntegral_groupedPDF_Ioc {r : κ → ℝ} {n : κ → ℕ}
    (hn : ∀ k, 0 < n k) (hr : ∀ k, 0 < r k) {τ : ℝ} (hτ : τ ∈ Ioc 0 1) :
    ∫ τ' in Ioc 0 τ, groupedPDF τ' r n = groupedUnifiedCDF τ r n := by
  rw [funext fun τ' ↦ groupedPDF_def τ' r n, integral_const_mul,
    setIntegral_groupedTildePDF_Ioc hn hr hτ,
    groupedUnifiedCDF_eq_prod_mul_groupedTildeCDF τ (fun k ↦ (hr k).ne') n]

end DensityAndCalculus

/-! ### Section 2: Complex Fourier-Inversion Representation -/

section FourierRepresentation

section GeneralHypoexponentialFourier

variable {ι : Type*} [Fintype ι]

private lemma tendsto_div_add_atTop_zero (c : ℝ) :
    Tendsto (fun z : ℝ ↦ c / (z + c)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right atTop c tendsto_id)

private lemma tendsto_mul_div_add_atTop_one (c : ℝ) :
    Tendsto (fun z : ℝ ↦ z / (z + c)) atTop (𝓝 1) := by
  have hev : (fun z : ℝ ↦ z / (z + c)) =ᶠ[atTop] fun z : ℝ ↦ 1 - c / (z + c) := by
    filter_upwards [Ioi_mem_atTop (|c|)] with z hz
    have hzc : z + c ≠ 0 := by linarith [neg_abs_le c, hz.out]
    field_simp [hzc]; ring
  simpa using Tendsto.congr' hev.symm (tendsto_const_nhds.sub (tendsto_div_add_atTop_zero c))

private lemma sum_hypoexponentialCoeff_one_eq_zero (hcard : 2 ≤ Fintype.card ι) {r : ι → ℝ}
    (hr : ∀ i, 0 < r i) :
    ∑ ρ ∈ Finset.univ.image r, TauCeti.Probability.hypoexponentialCoeff r ρ 1 = 0 := by
  classical
  have _ : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨i₁, i₂, hi₁₂⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card ι)
  have hlhs : Tendsto (fun z : ℝ ↦ z * ∏ i, r i / (z + r i)) atTop (𝓝 0) := by
    have hsplit : (fun z : ℝ ↦ z * ∏ i, r i / (z + r i)) =
        fun z : ℝ ↦ (r i₁ * (z / (z + r i₁))) * ∏ j ∈ Finset.univ.erase i₁, r j / (z + r j) := by
      ext z
      rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ r i / (z + r i)) (Finset.mem_univ i₁)]
      ring
    rw [hsplit]
    have h1 := (tendsto_mul_div_add_atTop_one (r i₁)).const_mul (r i₁)
    have h2 : Tendsto (fun z : ℝ ↦ ∏ j ∈ Finset.univ.erase i₁, r j / (z + r j)) atTop
        (𝓝 (∏ _ ∈ Finset.univ.erase i₁, (0 : ℝ))) :=
      tendsto_finsetProd _ fun j _ ↦ tendsto_div_add_atTop_zero (r j)
    have herase_ne : #(Finset.univ.erase i₁) ≠ 0 :=
      (Finset.card_pos.2 ⟨i₂, Finset.mem_erase.2 ⟨hi₁₂.symm, Finset.mem_univ i₂⟩⟩).ne'
    rw [Finset.prod_const, zero_pow herase_ne] at h2
    simpa using h1.mul h2
  have hrhs : Tendsto
      (fun z : ℝ ↦ z * ∑ ρ ∈ Finset.univ.image r, ∑ k ∈ Finset.Icc 1 #{i | r i = ρ},
        TauCeti.Probability.hypoexponentialCoeff r ρ k / (z + ρ) ^ k) atTop
      (𝓝 (∑ ρ ∈ Finset.univ.image r, TauCeti.Probability.hypoexponentialCoeff r ρ 1)) := by
    have hrew : (fun z : ℝ ↦ z * ∑ ρ ∈ Finset.univ.image r, ∑ k ∈ Finset.Icc 1 #{i | r i = ρ},
        TauCeti.Probability.hypoexponentialCoeff r ρ k / (z + ρ) ^ k) =
      fun z : ℝ ↦ ∑ ρ ∈ Finset.univ.image r, ∑ k ∈ Finset.Icc 1 #{i | r i = ρ},
        TauCeti.Probability.hypoexponentialCoeff r ρ k * (z / (z + ρ) ^ k) := by
      ext z; simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hrew]
    have hlim_sum : Tendsto
        (fun z : ℝ ↦ ∑ ρ ∈ Finset.univ.image r, ∑ k ∈ Finset.Icc 1 #{i | r i = ρ},
          TauCeti.Probability.hypoexponentialCoeff r ρ k * (z / (z + ρ) ^ k)) atTop
        (𝓝 (∑ ρ ∈ Finset.univ.image r, ∑ k ∈ Finset.Icc 1 #{i | r i = ρ},
          TauCeti.Probability.hypoexponentialCoeff r ρ k * (if k = 1 then (1 : ℝ) else 0))) := by
      refine tendsto_finsetSum _ fun ρ _ ↦ tendsto_finsetSum _ fun k hk ↦ Tendsto.const_mul _ ?_
      rcases eq_or_ne k 1 with rfl | hk1
      · simpa using tendsto_mul_div_add_atTop_one ρ
      · have hk_sub : k - 1 ≠ 0 := by have := (Finset.mem_Icc.1 hk).1; omega
        have hpow : (fun z : ℝ ↦ z / (z + ρ) ^ k) =
            fun z : ℝ ↦ (z / (z + ρ)) * (1 / (z + ρ)) ^ (k - 1) := by
          ext z
          have hk_eq : k = 1 + (k - 1) := by have := (Finset.mem_Icc.1 hk).1; omega
          conv_lhs => rw [hk_eq, pow_add, pow_one]
          rw [one_div_pow, div_mul_eq_div_mul_one_div]
        rw [hpow, ite_eq_right hk1]
        have hinv0 : Tendsto (fun z : ℝ ↦ 1 / (z + ρ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right atTop ρ tendsto_id)
        have hp : Tendsto (fun z : ℝ ↦ (1 / (z + ρ)) ^ (k - 1)) atTop (𝓝 0) := by
          simpa [zero_pow hk_sub] using hinv0.pow (k - 1)
        simpa using (tendsto_mul_div_add_atTop_one ρ).mul hp
    convert hlim_sum using 2
    refine Finset.sum_congr rfl fun ρ hρ ↦ ?_
    obtain ⟨i₀, -, rfl⟩ := Finset.mem_image.1 hρ
    have hcard_pos : 1 ≤ #{i | r i = r i₀} := Finset.card_pos.2 ⟨i₀, by simp⟩
    simp [Finset.mem_Icc, hcard_pos]
  have hev : (fun z : ℝ ↦ z * ∏ i, r i / (z + r i)) =ᶠ[atTop]
      fun z : ℝ ↦ z * ∑ ρ ∈ Finset.univ.image r, ∑ k ∈ Finset.Icc 1 #{i | r i = ρ},
        TauCeti.Probability.hypoexponentialCoeff r ρ k / (z + ρ) ^ k := by
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with z hz
    have h := TauCeti.Probability.prod_div_add_eq_sum_hypoexponentialCoeff (K := ℝ) r (z := z)
      fun i ↦ (add_pos hz.out (hr i)).ne'
    simp only [Algebra.algebraMap_self, RingHom.id_apply] at h
    rw [h]
  exact (tendsto_nhds_unique (Tendsto.congr' hev hlhs) hrhs).symm

/-- When a hypoexponential law has at least two summands, its real density
`hypoexponentialPDFReal r` is globally continuous on all of `ℝ` (including at the origin, where it
vanishes from both sides). -/
theorem continuous_hypoexponentialPDFReal_of_two_le_card (hcard : 2 ≤ Fintype.card ι)
    (r : ι → ℝ) :
    Continuous (TauCeti.Probability.hypoexponentialPDFReal r) := by
  classical
  by_cases hr : ∀ i, 0 < r i
  · let g : ℝ → ℝ := fun x ↦ ∑ ρ ∈ Finset.univ.image r, ∑ k ∈ Finset.Icc 1 #{i | r i = ρ},
      TauCeti.Probability.hypoexponentialCoeff r ρ k * x ^ (k - 1) * Real.exp (-(ρ * x)) /
        ((k - 1).factorial : ℝ)
    have hg_cont : Continuous g := by fun_prop
    have hg0 : g 0 = 0 := by
      dsimp only [g]
      have h0 : (∑ ρ ∈ Finset.univ.image r, ∑ k ∈ Finset.Icc 1 #{i | r i = ρ},
          TauCeti.Probability.hypoexponentialCoeff r ρ k * (0 : ℝ) ^ (k - 1) *
            Real.exp (-(ρ * 0)) / ((k - 1).factorial : ℝ)) =
        ∑ ρ ∈ Finset.univ.image r, TauCeti.Probability.hypoexponentialCoeff r ρ 1 := by
        refine Finset.sum_congr rfl fun ρ hρ ↦ ?_
        obtain ⟨i₀, -, rfl⟩ := Finset.mem_image.1 hρ
        have hcard_pos : 1 ≤ #{i | r i = r i₀} := Finset.card_pos.2 ⟨i₀, by simp⟩
        rw [Finset.sum_eq_single 1]
        · simp
        · intro k hk hk1
          have hk_sub : k - 1 ≠ 0 := by have := (Finset.mem_Icc.1 hk).1; omega
          simp [zero_pow hk_sub]
        · intro h1; exact absurd (Finset.mem_Icc.2 ⟨le_rfl, hcard_pos⟩) h1
      rw [h0, sum_hypoexponentialCoeff_one_eq_zero hcard hr]
    have hIic : ContinuousOn (TauCeti.Probability.hypoexponentialPDFReal r) (Iic 0) :=
      continuousOn_const.congr fun x hx ↦ TauCeti.Probability.hypoexponentialPDFReal_of_nonpos r hx
    have hIci : ContinuousOn (TauCeti.Probability.hypoexponentialPDFReal r) (Ici 0) := by
      refine hg_cont.continuousOn.congr fun x hx ↦ ?_
      rcases hx.out.eq_or_lt with rfl | hx_pos
      · rw [TauCeti.Probability.hypoexponentialPDFReal_of_nonpos r le_rfl, hg0]
      · exact TauCeti.Probability.hypoexponentialPDFReal_of_pos hr hx_pos
    rw [← continuousOn_univ, ← Iic_union_Ici]
    exact hIic.union_of_isClosed hIci isClosed_Iic isClosed_Ici
  · rw [funext (TauCeti.Probability.hypoexponentialPDFReal_of_not_pos hr)]
    exact continuous_const

private lemma norm_add_I_mul_ge (q c : ℝ) :
    Real.sqrt (q ^ 2 + c ^ 2) ≤ ‖(q : ℂ) + Complex.I * (c : ℂ)‖ := by
  have h1 : (q : ℂ) + Complex.I * (c : ℂ) = ⟨q, c⟩ := by apply Complex.ext <;> simp
  rw [h1, Complex.norm_def, Complex.normSq_mk]
  exact le_of_eq (by ring_nf)

/-- For at least two positive rates `r`, the rational kernel
`q ↦ ∏ i, (1 / ((q : ℂ) + I * r i))` is Lebesgue integrable over `ℝ`. -/
theorem integrable_prod_one_div_add_I_mul (hcard : 2 ≤ Fintype.card ι) {r : ι → ℝ}
    (hr : ∀ i, 0 < r i) :
    Integrable (fun q : ℝ ↦ ∏ i, (1 / ((q : ℂ) + Complex.I * (r i : ℂ)))) := by
  classical
  obtain ⟨i₁, i₂, hi₁₂⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card ι)
  let s_rest : Finset ι := (Finset.univ.erase i₁).erase i₂
  let c : ℝ := min 1 (min (r i₁ ^ 2) (r i₂ ^ 2))
  have hc_pos : 0 < c := lt_min zero_lt_one (lt_min (sq_pos_of_pos (hr i₁)) (sq_pos_of_pos (hr i₂)))
  let C : ℝ := c⁻¹ * ∏ j ∈ s_rest, (r j)⁻¹
  have hcont : Continuous (fun q : ℝ ↦ ∏ i, (1 / ((q : ℂ) + Complex.I * (r i : ℂ)))) :=
    continuous_finsetProd _ fun i _ ↦ Continuous.div continuous_const (by fun_prop)
      fun q h0 ↦ (hr i).ne' (by simpa using congrArg Complex.im h0)
  refine Integrable.mono' (integrable_inv_one_add_sq.const_mul C) hcont.aestronglyMeasurable ?_
  filter_upwards [] with q
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₁),
    ← Finset.mul_prod_erase (Finset.univ.erase i₁) _
      (Finset.mem_erase.2 ⟨hi₁₂.symm, Finset.mem_univ i₂⟩),
    norm_mul, norm_mul, norm_prod]
  have hn1 : c * (1 + q ^ 2) ≤ ‖(q : ℂ) + Complex.I * (r i₁ : ℂ)‖ *
      ‖(q : ℂ) + Complex.I * (r i₂ : ℂ)‖ := by
    have hq1 : c * (1 + q ^ 2) ≤ q ^ 2 + r i₁ ^ 2 := by
      nlinarith [min_le_left 1 (min (r i₁ ^ 2) (r i₂ ^ 2)),
        (min_le_right 1 (min (r i₁ ^ 2) (r i₂ ^ 2))).trans (min_le_left _ _), sq_nonneg q]
    have hq2 : c * (1 + q ^ 2) ≤ q ^ 2 + r i₂ ^ 2 := by
      nlinarith [min_le_left 1 (min (r i₁ ^ 2) (r i₂ ^ 2)),
        (min_le_right 1 (min (r i₁ ^ 2) (r i₂ ^ 2))).trans (min_le_right _ _), sq_nonneg q]
    calc
      c * (1 + q ^ 2) = Real.sqrt (c * (1 + q ^ 2)) * Real.sqrt (c * (1 + q ^ 2)) :=
        (Real.mul_self_sqrt (mul_nonneg hc_pos.le (by positivity))).symm
      _ ≤ Real.sqrt (q ^ 2 + r i₁ ^ 2) * Real.sqrt (q ^ 2 + r i₂ ^ 2) :=
        mul_le_mul (Real.sqrt_le_sqrt hq1) (Real.sqrt_le_sqrt hq2) (Real.sqrt_nonneg _)
          (Real.sqrt_nonneg _)
      _ ≤ ‖(q : ℂ) + Complex.I * (r i₁ : ℂ)‖ * ‖(q : ℂ) + Complex.I * (r i₂ : ℂ)‖ :=
        mul_le_mul (norm_add_I_mul_ge q (r i₁)) (norm_add_I_mul_ge q (r i₂))
          (Real.sqrt_nonneg _) (norm_nonneg _)
  have h12 : ‖1 / ((q : ℂ) + Complex.I * (r i₁ : ℂ))‖ *
      ‖1 / ((q : ℂ) + Complex.I * (r i₂ : ℂ))‖ ≤ c⁻¹ * (1 + q ^ 2)⁻¹ := by
    rw [norm_div, norm_div, norm_one, div_mul_div_comm, one_mul, one_div, ← mul_inv]
    exact inv_anti₀ (mul_pos hc_pos (by positivity)) hn1
  have hrest : (∏ j ∈ s_rest, ‖1 / ((q : ℂ) + Complex.I * (r j : ℂ))‖) ≤
      ∏ j ∈ s_rest, (r j)⁻¹ := by
    refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j _ ↦ ?_
    rw [norm_div, norm_one, one_div]
    refine inv_anti₀ (hr j) ?_
    simpa [abs_of_pos (hr j)] using Complex.abs_im_le_norm ((q : ℂ) + Complex.I * (r j : ℂ))
  rw [← mul_assoc]
  calc
    (‖1 / ((q : ℂ) + Complex.I * (r i₁ : ℂ))‖ * ‖1 / ((q : ℂ) + Complex.I * (r i₂ : ℂ))‖) *
        ∏ j ∈ s_rest, ‖1 / ((q : ℂ) + Complex.I * (r j : ℂ))‖
      ≤ (c⁻¹ * (1 + q ^ 2)⁻¹) * (∏ j ∈ s_rest, (r j)⁻¹) :=
        mul_le_mul h12 hrest (Finset.prod_nonneg fun _ _ ↦ by positivity) (by positivity)
    _ = C * (1 + q ^ 2)⁻¹ := by dsimp only [C]; ring

/-- **Hypoexponential Fourier-inversion formula**: for at least two positive rates `r` and every
real `t`, the real density `hypoexponentialPDFReal r t` equals the complex Fourier integral
`(∏ i, r i) * I ^ (card ι) * ∫ q, (1 / (2 π)) * exp (-I * t * q) * ∏ i, (1 / (q + I * r i))`. -/
theorem ofReal_hypoexponentialPDFReal_eq_fourier_integral (hcard : 2 ≤ Fintype.card ι)
    {r : ι → ℝ} (hr : ∀ i, 0 < r i) (t : ℝ) :
    (TauCeti.Probability.hypoexponentialPDFReal r t : ℂ) =
      (∏ i, (r i : ℂ)) * Complex.I ^ (Fintype.card ι) *
        ∫ q : ℝ, (1 / (2 * Real.pi : ℂ)) * Complex.exp (-Complex.I * t * q) *
          ∏ i, (1 / ((q : ℂ) + Complex.I * (r i : ℂ))) := by
  classical
  have _ : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  let f : ℝ → ℂ := fun x ↦ (TauCeti.Probability.hypoexponentialPDFReal r x : ℂ)
  have hf_cont : Continuous f :=
    Complex.continuous_ofReal.comp (continuous_hypoexponentialPDFReal_of_two_le_card hcard r)
  have hf_int_real : Integrable (TauCeti.Probability.hypoexponentialPDFReal r) := by
    refine (integrable_congr (TauCeti.Probability.hypoexponentialPDFReal_ae_eq_sum_gammaPDFReal hr)
      |>.2 ?_)
    refine integrable_finsetSum _ fun ρ hρ ↦ integrable_finsetSum _ fun k hk ↦ ?_
    obtain ⟨i₀, -, rfl⟩ := Finset.mem_image.1 hρ
    exact (TauCeti.Probability.integrable_gammaPDFReal
      (Nat.cast_pos.2 (Nat.zero_lt_one.trans_le (Finset.mem_Icc.1 hk).1)) (hr i₀)).const_mul _
  have hf_int : Integrable f := hf_int_real.ofReal
  have hFf_eq : ∀ ξ : ℝ, 𝓕 f ξ =
      (∏ i, (r i : ℂ)) * Complex.I ^ (Fintype.card ι) *
        ∏ i, (1 / (((-2 * Real.pi * ξ : ℝ) : ℂ) + Complex.I * (r i : ℂ))) := by
    intro ξ
    rw [Real.fourier_eq']
    have hchar : charFun (TauCeti.Probability.hypoexponentialMeasure r) (-2 * Real.pi * ξ) =
        ∫ x : ℝ, Complex.exp (-2 * Real.pi * Complex.I * x * ξ) * f x := by
      rw [charFun_apply_real, TauCeti.Probability.hypoexponentialMeasure_eq_withDensity r,
        funext (TauCeti.Probability.hypoexponentialPDF_eq_ofReal r),
        integral_withDensity_eq_integral_toReal_smul
          (TauCeti.Probability.measurable_hypoexponentialPDFReal r).ennreal_ofReal
          (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (TauCeti.Probability.hypoexponentialPDFReal_nonneg r x),
        Complex.real_smul, mul_comm]
      congr 2; push_cast; ring
    have hrew : (∫ v : ℝ, Complex.exp (↑(-2 * Real.pi * inner ℝ v ξ) * Complex.I) • f v) =
        ∫ x : ℝ, Complex.exp (-2 * Real.pi * Complex.I * x * ξ) * f x := by
      refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
      dsimp only
      rw [smul_eq_mul, Real.inner_apply]; congr 2; push_cast; ring
    rw [hrew, ← hchar, TauCeti.Probability.charFun_hypoexponentialMeasure hr (-2 * Real.pi * ξ)]
    have hfac : ∀ i : ι, (r i : ℂ) / ((r i : ℂ) - Complex.I * ((-2 * Real.pi * ξ : ℝ) : ℂ)) =
        (r i : ℂ) * Complex.I * (1 / (((-2 * Real.pi * ξ : ℝ) : ℂ) + Complex.I * (r i : ℂ))) := by
      intro i
      have hden1 : (r i : ℂ) - Complex.I * ((-2 * Real.pi * ξ : ℝ) : ℂ) ≠ 0 := fun h0 ↦
        (hr i).ne' (by simpa using congrArg Complex.re h0)
      have hden2 : ((-2 * Real.pi * ξ : ℝ) : ℂ) + Complex.I * (r i : ℂ) ≠ 0 := fun h0 ↦
        (hr i).ne' (by simpa using congrArg Complex.im h0)
      rw [div_eq_iff hden1]
      exact (calc
        (r i : ℂ) * Complex.I * (1 / (((-2 * Real.pi * ξ : ℝ) : ℂ) + Complex.I * (r i : ℂ))) *
            ((r i : ℂ) - Complex.I * ((-2 * Real.pi * ξ : ℝ) : ℂ))
          = (r i : ℂ) * ((((-2 * Real.pi * ξ : ℝ) : ℂ) + Complex.I * (r i : ℂ)) *
              (1 / (((-2 * Real.pi * ξ : ℝ) : ℂ) + Complex.I * (r i : ℂ)))) := by
            ring_nf; rw [Complex.I_sq]; ring
        _ = (r i : ℂ) := by rw [mul_one_div_cancel hden2, mul_one]).symm
    simp_rw [hfac]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  have hπ_ne : (-2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
  have hFf_int : Integrable (𝓕 f) := by
    rw [funext hFf_eq]
    exact ((integrable_prod_one_div_add_I_mul hcard hr).comp_mul_left' hπ_ne).const_mul _
  have hinv := congrFun (hf_cont.fourierInv_fourier_eq hf_int hFf_int) t
  rw [Real.fourierInv_eq', funext hFf_eq] at hinv
  dsimp only [f] at hinv
  rw [← hinv]
  simp only [smul_eq_mul]
  have hpull : (∫ v : ℝ, Complex.exp (↑(2 * Real.pi * inner ℝ v t) * Complex.I) *
      ((∏ i, (r i : ℂ)) * Complex.I ^ Fintype.card ι *
        ∏ i, (1 / (((-2 * Real.pi * v : ℝ) : ℂ) + Complex.I * (r i : ℂ))))) =
    ((∏ i, (r i : ℂ)) * Complex.I ^ Fintype.card ι) *
      ∫ v : ℝ, Complex.exp (-Complex.I * ↑t * ((-2 * Real.pi * v : ℝ) : ℂ)) *
        ∏ i, (1 / (((-2 * Real.pi * v : ℝ) : ℂ) + Complex.I * (r i : ℂ))) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
    have hexp : Complex.exp (↑(2 * Real.pi * inner ℝ v t) * Complex.I) =
        Complex.exp (-Complex.I * ↑t * ((-2 * Real.pi * v : ℝ) : ℂ)) := by
      rw [Real.inner_apply]; congr 1; push_cast; ring
    dsimp only; rw [hexp]; ring
  rw [hpull]
  congr 1
  have hsub := Measure.integral_comp_mul_left
    (fun q : ℝ ↦ Complex.exp (-Complex.I * ↑t * ↑q) *
      ∏ i, (1 / ((q : ℂ) + Complex.I * (r i : ℂ)))) (-2 * Real.pi)
  rw [hsub, abs_inv, abs_mul, abs_neg, abs_two, abs_of_pos Real.pi_pos, Complex.real_smul,
    Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
  dsimp only; rw [one_div]; ring

end GeneralHypoexponentialFourier

section GroupedFourier

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- **Complex Fourier-integral formula for `groupedPDF`**: when the total multiplicity `∑ k, n k`
is at least `2`, all `n k` and `r k` are positive with `r` injective, and `τ ∈ (0, 1)`,
`(groupedPDF τ r n : ℂ)` equals `(∏ l, r l ^ n l) * I ^ (∑ k, n k)` times the Fourier integral of
`(1 / (2 π)) * exp (-I * (-log τ) * (q + I)) * ∏ k, (1 / (q + I * r k)) ^ n k`. -/
theorem ofReal_groupedPDF_eq_fourier_integral {r : κ → ℝ} {n : κ → ℕ} {τ : ℝ}
    (hcard : 2 ≤ ∑ k, n k) (hn : ∀ k, 0 < n k) (hr : ∀ k, 0 < r k)
    (hinj : Function.Injective r) (hτ : τ ∈ Ioo 0 1) :
    (groupedPDF τ r n : ℂ) =
      (∏ l, (r l : ℂ) ^ n l) * Complex.I ^ (∑ k, n k) *
        ∫ q : ℝ, (1 / (2 * Real.pi : ℂ)) *
          Complex.exp (-Complex.I * (-Real.log τ) * (q + Complex.I)) *
          ∏ k, (1 / ((q : ℂ) + Complex.I * (r k : ℂ))) ^ n k := by
  have _ : Nonempty κ := by
    by_contra hne; rw [not_nonempty_iff] at hne; simp at hcard
  have hcard_sigma : Fintype.card (Σ k : κ, Fin (n k)) = ∑ k, n k := by simp [Fintype.card_sigma]
  have h2 : 2 ≤ Fintype.card (Σ k : κ, Fin (n k)) := by omega
  have hrpos : ∀ idx, 0 < groupedInvWeights n r idx := fun idx ↦ by
    rw [groupedInvWeights_apply]; exact hr idx.1
  rw [groupedPDF_eq_inv_mul_hypoexponentialPDFReal hn hr hinj hτ, Complex.ofReal_mul,
    ofReal_hypoexponentialPDFReal_eq_fourier_integral h2 hrpos (-Real.log τ), hcard_sigma]
  have hprod_r : (∏ idx : Σ k : κ, Fin (n k), (groupedInvWeights n r idx : ℂ)) =
      ∏ l, (r l : ℂ) ^ n l := by
    rw [Fintype.prod_sigma]
    exact Finset.prod_congr rfl fun _ _ ↦ by simp [groupedInvWeights_apply]
  have htau_exp : ((τ⁻¹ : ℝ) : ℂ) = Complex.exp ((-Real.log τ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_exp, Real.exp_neg, Real.exp_log hτ.1]
  rw [hprod_r, htau_exp, mul_left_comm (Complex.exp _), ← mul_assoc,
    mul_assoc ((∏ l, (r l : ℂ) ^ n l) * Complex.I ^ (∑ k, n k)), ← integral_const_mul]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
  dsimp only
  have hprod_q : (∏ idx : Σ k : κ, Fin (n k),
      (1 / ((q : ℂ) + Complex.I * (groupedInvWeights n r idx : ℂ)))) =
      ∏ k, (1 / ((q : ℂ) + Complex.I * (r k : ℂ))) ^ n k := by
    rw [Fintype.prod_sigma]
    exact Finset.prod_congr rfl fun _ _ ↦ by simp [groupedInvWeights_apply]
  have hexp_q : Complex.exp ((-Real.log τ : ℝ) : ℂ) *
      Complex.exp (-Complex.I * ((-Real.log τ : ℝ) : ℂ) * (q : ℂ)) =
      Complex.exp (-Complex.I * -↑(Real.log τ) * ((q : ℂ) + Complex.I)) := by
    rw [← Complex.exp_add]
    congr 1; push_cast; ring_nf; rw [Complex.I_sq]; ring
  rw [hprod_q, ← hexp_q]; ring

/-- **Complex Fourier-integral formula for `groupedTildePDF`**: stripped of the prefactor
`∏ l, r l ^ n l`, `(groupedTildePDF τ r n : ℂ)` equals `I ^ (∑ k, n k)` times the complex Fourier
integral of `(1 / (2 π)) * exp (-I * (-log τ) * (q + I)) * ∏ k, (1 / (q + I * r k)) ^ n k`. -/
theorem ofReal_groupedTildePDF_eq_fourier_integral {r : κ → ℝ} {n : κ → ℕ} {τ : ℝ}
    (hcard : 2 ≤ ∑ k, n k) (hn : ∀ k, 0 < n k) (hr : ∀ k, 0 < r k)
    (hinj : Function.Injective r) (hτ : τ ∈ Ioo 0 1) :
    (groupedTildePDF τ r n : ℂ) =
      Complex.I ^ (∑ k, n k) *
        ∫ q : ℝ, (1 / (2 * Real.pi : ℂ)) *
          Complex.exp (-Complex.I * (-Real.log τ) * (q + Complex.I)) *
          ∏ k, (1 / ((q : ℂ) + Complex.I * (r k : ℂ))) ^ n k := by
  have hprod_ne : (∏ l, (r l : ℂ) ^ n l) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun l _ ↦ pow_ne_zero (n l) (Complex.ofReal_ne_zero.2 (hr l).ne')
  have hpdf := ofReal_groupedPDF_eq_fourier_integral hcard hn hr hinj hτ
  rw [groupedPDF_def, Complex.ofReal_mul, Complex.ofReal_prod] at hpdf
  have hcast : (∏ l, ((r l ^ n l : ℝ) : ℂ)) = ∏ l, (r l : ℂ) ^ n l :=
    Finset.prod_congr rfl fun l _ ↦ Complex.ofReal_pow (r l) (n l)
  rw [hcast, mul_assoc] at hpdf
  exact mul_left_cancel₀ hprod_ne hpdf

end GroupedFourier

end FourierRepresentation

end Papers.arxiv_1011_6627

end
