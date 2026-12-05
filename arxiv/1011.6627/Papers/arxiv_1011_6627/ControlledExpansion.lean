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

public import Papers.arxiv_1011_6627.ClusteredSeries
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.CDF
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Gamma.PDF
import TauCeti.Probability.Distributions.Hypoexponential.Cdf

/-!
# Controlled Expansion, Quantitative Remainder Bounds, and Precision Convergence

This module integrates the convergent density series from `ClusteredSeries` term-by-term over
`(0, τ]` to establish the unconditionally convergent cumulative-distribution and P-value series for
clustered weights, together with quantitative arbitrary-order truncation error bounds,
asymptotic `O(δ ^ (D + 1))` remainder estimates, convergence as `D → ∞`, and exact recovery at
zero within-cluster deviation `η = 0`.

## Main declarations

* `hasSum_clusteredTildeCDF_groupedTildeCDF`,
  `hasSum_measureReal_goodStat_clusteredFlatWeights_eq_groupedTildeCDF`,
  `measureReal_goodStat_clusteredFlatWeights_eq_tsum`: convergent cumulative-distribution and
  combined P-value series expansions obtained by dominated integration over `(0, τ]`.
* `norm_sub_partialDegBall_groupedTildeCDF_le`,
  `norm_sub_partialDegBall_measureReal_goodStat_le`, `sub_partialDegBall_isBigO`,
  `tendsto_partialDegBall_groupedTildeCDF_atTop`, `tsum_groupedTildeCDF_eq_of_forall_zero`:
  quantitative arbitrary-order truncation error bounds, `O(δ ^ (D + 1))` asymptotics,
  convergence as `D → ∞`, and zero-deviation recovery.

## Source correspondence

Anchored to `Stat_corr_arXiv.tex` (`arXiv:1011.6627`), Section 5,
lines 561–581:

* CDF series expansions and controllable truncation precision:
  `hasSum_clusteredTildeCDF_groupedTildeCDF`,
  `hasSum_measureReal_goodStat_clusteredFlatWeights_eq_groupedTildeCDF`,
  `norm_sub_partialDegBall_groupedTildeCDF_le`, `norm_sub_partialDegBall_measureReal_goodStat_le`,
  `sub_partialDegBall_isBigO`, and `tendsto_partialDegBall_groupedTildeCDF_atTop`.
* Exact `η = 0` recovery (lines 571–574): `tsum_groupedTildeCDF_eq_of_forall_zero`.
-/

@[expose] public section

noncomputable section

open Asymptotics Filter MeasureTheory ProbabilityTheory Set
open scoped Topology Finset

namespace Papers.arxiv_1011_6627

/-! ### Section 1: Convergent CDF and Combined P-Value Series -/

section ConvergentCDFSeries

private lemma integrable_hypoexponentialPDFReal_clusteredFlatRates {κ : Type*} [Fintype κ]
    {n : κ → ℕ} {r : κ → ℝ} {η : ∀ k, Fin (n k) → ℝ} (hpos : ∀ k j, 0 < r k + η k j) :
    Integrable (TauCeti.Probability.hypoexponentialPDFReal (clusteredFlatRates r η)) := by
  refine (integrable_congr (TauCeti.Probability.hypoexponentialPDFReal_ae_eq_sum_gammaPDFReal
    (fun idx : Σ k : κ, Fin (n k) ↦ hpos idx.1 idx.2))).2 ?_
  refine integrable_finsetSum _ fun ρ hρ ↦ integrable_finsetSum _ fun k hk ↦ ?_
  obtain ⟨idx₀, -, rfl⟩ := Finset.mem_image.1 hρ
  exact (TauCeti.Probability.integrable_gammaPDFReal
    (Nat.cast_pos.2 (Nat.zero_lt_one.trans_le (Finset.mem_Icc.1 hk).1))
    (hpos idx₀.1 idx₀.2)).const_mul _

private lemma setIntegral_clusteredFlatPDF_Ioc {κ : Type*} [Fintype κ] [Nonempty κ]
    {n : κ → ℕ} {r : κ → ℝ} {η : ∀ k, Fin (n k) → ℝ} {τ : ℝ}
    (hn : ∀ k, 0 < n k) (hpos : ∀ k j, 0 < r k + η k j) (hτ : τ ∈ Ioc 0 1) :
    ∫ τ' in Ioc 0 τ, clusteredFlatPDF τ' r η =
      1 - cdf (TauCeti.Probability.hypoexponentialMeasure (clusteredFlatRates r η))
        (-Real.log τ) := by
  let k₀ : κ := Classical.arbitrary κ
  let _ : Nonempty (Σ k : κ, Fin (n k)) := ⟨⟨k₀, ⟨0, hn k₀⟩⟩⟩
  have hrpos : ∀ idx, 0 < clusteredFlatRates r η idx := fun idx ↦ hpos idx.1 idx.2
  have himg : (fun t' : ℝ ↦ Real.exp (-t')) '' Ici (-Real.log τ) = Ioc 0 τ := by
    ext y
    simp only [mem_image, mem_Ici, mem_Ioc]
    constructor
    · rintro ⟨t', ht', rfl⟩
      exact ⟨Real.exp_pos (-t'), (Real.le_log_iff_exp_le hτ.1).1 (by linarith)⟩
    · rintro ⟨hy0, hyτ⟩
      exact ⟨-Real.log y, by linarith [Real.log_le_log hy0 hyτ], by rw [neg_neg, Real.exp_log hy0]⟩
  have hint_pdf : ∫ τ' in Ioc 0 τ, clusteredFlatPDF τ' r η =
      ∫ t' in Ici (-Real.log τ),
        TauCeti.Probability.hypoexponentialPDFReal (clusteredFlatRates r η) t' := by
    rw [← himg, integral_image_eq_integral_abs_deriv_smul (f' := fun t' ↦ -Real.exp (-t'))
      measurableSet_Ici
      (fun t' _ ↦ (((hasDerivAt_neg t').exp).congr_deriv (by ring)).hasDerivWithinAt)
      (fun x _ y _ hxy ↦ neg_injective (Real.exp_injective hxy))]
    refine setIntegral_congr_fun measurableSet_Ici fun t' _ ↦ ?_
    simp only [clusteredFlatPDF_def, Real.log_exp, neg_neg, abs_neg, abs_of_pos (Real.exp_pos _),
      smul_eq_mul]
    rw [mul_inv_cancel_left₀ (Real.exp_pos (-t')).ne']
  have hint_all := integrable_hypoexponentialPDFReal_clusteredFlatRates hpos
  have hsing : ∫ t' in Ici (-Real.log τ),
        TauCeti.Probability.hypoexponentialPDFReal (clusteredFlatRates r η) t' =
      ∫ t' in Ioi (-Real.log τ),
        TauCeti.Probability.hypoexponentialPDFReal (clusteredFlatRates r η) t' :=
    setIntegral_congr_set Ioi_ae_eq_Ici.symm
  have hcompl := integral_add_compl (s := Iic (-Real.log τ)) measurableSet_Iic hint_all
  rw [← TauCeti.Probability.cdf_hypoexponentialMeasure_eq_integral hrpos (-Real.log τ),
    compl_Iic, TauCeti.Probability.integral_hypoexponentialPDFReal_eq_one hrpos] at hcompl
  rw [hint_pdf, hsing]
  linarith

/-- **Convergent CDF series for clustered inverse weights**: for any nonempty cluster family with
positive cluster sizes `n`, positive injective cluster centers `r`, deviations `|η k j| < r k`,
and threshold `τ ∈ (0, 1]`, the normalized survival probability of
`hypoexponentialMeasure (clusteredFlatRates r η)` at `-log τ` equals the convergent series
`∑' d : κ → ℕ, (∏ k, clusterSymCoeff (η k) (d k)) * groupedTildeCDF τ r (fun k ↦ n k + d k)`. -/
theorem hasSum_clusteredTildeCDF_groupedTildeCDF {κ : Type*} [Fintype κ] [DecidableEq κ]
    [Nonempty κ] {n : κ → ℕ} {r : κ → ℝ} {η : ∀ k, Fin (n k) → ℝ} {τ : ℝ}
    (hn : ∀ k, 0 < n k) (hr : ∀ k, 0 < r k) (hinj : Function.Injective r)
    (hη : ∀ k j, |η k j| < r k) (hτ : τ ∈ Ioc 0 1) :
    HasSum (fun d : κ → ℕ ↦
        (∏ k, clusterSymCoeff (η k) (d k)) * groupedTildeCDF τ r (fun k ↦ n k + d k))
      ((1 - cdf (TauCeti.Probability.hypoexponentialMeasure (clusteredFlatRates r η))
          (-Real.log τ)) /
        ∏ k, ∏ j : Fin (n k), (r k + η k j)) := by
  have hpos : ∀ k j, 0 < r k + η k j := fun k j ↦ by
    linarith [neg_abs_le (η k j), hη k j]
  let μ : Measure ℝ := volume.restrict (Ioc 0 τ)
  let F : (κ → ℕ) → ℝ → ℝ := fun d τ' ↦
    (∏ k, clusterSymCoeff (η k) (d k)) * groupedTildePDF τ' r (fun k ↦ n k + d k)
  have hF_int : ∀ d : κ → ℕ, Integrable (F d) μ := fun d ↦
    (integrableOn_groupedTildePDF_Ioc hr hτ).const_mul _
  let δ : κ → ℝ := fun k ↦
    Finset.univ.sup' ⟨⟨0, hn k⟩, Finset.mem_univ _⟩ fun j ↦ |η k j|
  have hδ_lt : ∀ k, δ k < r k := fun k ↦ by
    obtain ⟨j₀, -, hj₀⟩ :=
      Finset.exists_mem_eq_sup' ⟨⟨0, hn k⟩, Finset.mem_univ _⟩ fun j ↦ |η k j|
    rw [show δ k = |η k j₀| from hj₀]; exact hη k j₀
  have hη_le : ∀ k j, |η k j| ≤ δ k := fun k j ↦
    Finset.le_sup' (fun j ↦ |η k j|) (Finset.mem_univ j)
  have hδ_nn : ∀ k, 0 ≤ δ k := fun k ↦ (abs_nonneg _).trans (hη_le k ⟨0, hn k⟩)
  have hsum_maj : Summable fun d : κ → ℕ ↦
      ∏ k, (Nat.choose (n k - 1 + d k) (d k) : ℝ) * (δ k / r k) ^ d k := by
    have hprod := hasSum_fintype_prod_of_summable_norm
      (a := fun k m ↦ (Nat.choose (n k - 1 + m) m : ℝ) * (δ k / r k) ^ m)
      (s := fun k ↦ (1 - δ k / r k)⁻¹ ^ n k)
      (fun k ↦ hasSum_choose_mul_pow_of_lt_one (hn k) (by
        rw [abs_of_nonneg (div_nonneg (hδ_nn k) (hr k).le)]
        exact (div_lt_one (hr k)).2 (hδ_lt k)))
      (fun k ↦ by
        refine ((hasSum_choose_mul_pow_of_lt_one (hn k) (by
          rw [abs_of_nonneg (div_nonneg (hδ_nn k) (hr k).le)]
          exact (div_lt_one (hr k)).2 (hδ_lt k))).summable).congr fun m ↦ ?_
        rw [Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _)
          (pow_nonneg (div_nonneg (hδ_nn k) (hr k).le) m))])
    exact hprod.1.summable
  have hIoo_ae : ∀ᵐ τ' ∂μ, τ' ∈ Ioo 0 τ := by
    rw [ae_restrict_iff' measurableSet_Ioc, ae_iff]
    exact measure_mono_null (fun x hx ↦ by
      simp only [Set.mem_ofPred_eq, not_imp, mem_Ioc, mem_Ioo, not_and, not_lt] at hx
      exact le_antisymm hx.1.2 (hx.2 hx.1.1)) (measure_singleton τ)
  have hF_norm_int : ∀ d : κ → ℕ,
      ∫ τ', ‖F d τ'‖ ∂μ =
        (∏ k, |clusterSymCoeff (η k) (d k)|) * groupedTildeCDF τ r (fun k ↦ n k + d k) := by
    intro d
    have hcongr : (fun τ' ↦ ‖F d τ'‖) =ᵐ[μ]
        fun τ' ↦ (∏ k, |clusterSymCoeff (η k) (d k)|) *
          groupedTildePDF τ' r (fun k ↦ n k + d k) := by
      filter_upwards [hIoo_ae] with τ' hτ'
      have hτ'_Ioo : τ' ∈ Ioo 0 1 := ⟨hτ'.1, hτ'.2.trans_le hτ.2⟩
      have hpdf_nn : 0 ≤ groupedTildePDF τ' r (fun k ↦ n k + d k) :=
        (groupedTildePDF_pos (fun k ↦ Nat.add_pos_left (hn k) (d k)) hr hinj hτ'_Ioo).le
      rw [Real.norm_eq_abs, abs_mul, Finset.abs_prod, abs_of_nonneg hpdf_nn]
    rw [integral_congr_ae hcongr, integral_const_mul,
      setIntegral_groupedTildePDF_Ioc (fun k ↦ Nat.add_pos_left (hn k) (d k)) hr hτ]
  have hF_sum_norm : Summable fun d : κ → ℕ ↦ ∫ τ', ‖F d τ'‖ ∂μ := by
    refine (hsum_maj.mul_left (∏ k, (r k ^ n k)⁻¹)).of_nonneg_of_le
      (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun d ↦ ?_
    rw [hF_norm_int d]
    have hcdf_le : groupedTildeCDF τ r (fun k ↦ n k + d k) ≤ ∏ k, (r k ^ (n k + d k))⁻¹ :=
      groupedTildeCDF_le_prod_inv (fun k ↦ Nat.add_pos_left (hn k) (d k)) hr hinj hτ
    have hprod_nn : 0 ≤ ∏ k, (Nat.choose (n k - 1 + d k) (d k) : ℝ) * (δ k) ^ d k :=
      Finset.prod_nonneg fun k _ ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (hδ_nn k) _)
    calc
      (∏ k, |clusterSymCoeff (η k) (d k)|) * groupedTildeCDF τ r (fun k ↦ n k + d k)
          ≤ (∏ k, (Nat.choose (n k - 1 + d k) (d k) : ℝ) * (δ k) ^ d k) *
              (∏ k, (r k ^ (n k + d k))⁻¹) := by
            refine mul_le_mul ?_ hcdf_le
              (groupedTildeCDF_nonneg (fun k ↦ Nat.add_pos_left (hn k) (d k)) hr hinj hτ)
              hprod_nn
            exact Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun k _ ↦
              abs_clusterSymCoeff_le (hn k) (hη_le k)
      _ = (∏ k, (r k ^ n k)⁻¹) *
            ∏ k, (Nat.choose (n k - 1 + d k) (d k) : ℝ) * (δ k / r k) ^ d k := by
            rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun k _ ↦ ?_
            rw [pow_add, mul_inv, div_pow]
            ring
  have hswap := hasSum_integral_of_summable_integral_norm hF_int hF_sum_norm
  have hLHS : ∀ d : κ → ℕ,
      (∏ k, clusterSymCoeff (η k) (d k)) * groupedTildeCDF τ r (fun k ↦ n k + d k) =
        ∫ τ', F d τ' ∂μ := by
    intro d
    dsimp only [F, μ]
    rw [integral_const_mul,
      setIntegral_groupedTildePDF_Ioc (fun k ↦ Nat.add_pos_left (hn k) (d k)) hr hτ]
  have hRHS_ae : (fun τ' ↦ ∑' d : κ → ℕ, F d τ') =ᵐ[μ] fun τ' ↦ clusteredTildePDF τ' r η := by
    filter_upwards [hIoo_ae] with τ' hτ'
    have hτ'_Ioo : τ' ∈ Ioo 0 1 := ⟨hτ'.1, hτ'.2.trans_le hτ.2⟩
    exact (hasSum_clusteredTildePDF_groupedTildePDF hn hr hinj hη hτ'_Ioo).tsum_eq
  have hRHS_int : (∫ τ', ∑' d : κ → ℕ, F d τ' ∂μ) =
      (1 - cdf (TauCeti.Probability.hypoexponentialMeasure (clusteredFlatRates r η))
          (-Real.log τ)) /
        ∏ k, ∏ j : Fin (n k), (r k + η k j) := by
    rw [integral_congr_ae hRHS_ae]
    dsimp only [μ]
    simp_rw [clusteredTildePDF_def, div_eq_mul_inv]
    rw [integral_mul_const, setIntegral_clusteredFlatPDF_Ioc hn hpos hτ]
  rw [hRHS_int] at hswap
  exact hswap.congr_fun hLHS

/-- **Main convergent combined P-value series**: for independent `(0, 1]`-uniform random variables
`X k j`, positive cluster sizes `n`, positive injective cluster centers `r`, and deviations
`|η k j| < r k`, the normalized combined P-value `P(goodStat (clusteredFlatWeights r η) X ≤ τ)`
equals the convergent series
`∑' d : κ → ℕ, (∏ k, clusterSymCoeff (η k) (d k)) * groupedTildeCDF τ r (fun k ↦ n k + d k)`. -/
theorem hasSum_measureReal_goodStat_clusteredFlatWeights_eq_groupedTildeCDF
    {κ Ω : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ] [MeasurableSpace Ω] {P : Measure Ω}
    {n : κ → ℕ} {X : ∀ k, Fin (n k) → Ω → ℝ} {r : κ → ℝ} {η : ∀ k, Fin (n k) → ℝ} {τ : ℝ}
    (hn : ∀ k, 0 < n k) (hr : ∀ k, 0 < r k) (hinj : Function.Injective r)
    (hη : ∀ k j, |η k j| < r k)
    (hindep : iIndepFun (fun idx : Σ k : κ, Fin (n k) ↦ X idx.1 idx.2) P)
    (hlaw : ∀ k j, HasLaw (X k j) (TauCeti.Probability.uniformMeasure 0 1) P)
    (hτ : τ ∈ Ioc 0 1) :
    HasSum (fun d : κ → ℕ ↦
        (∏ k, clusterSymCoeff (η k) (d k)) * groupedTildeCDF τ r (fun k ↦ n k + d k))
      (P.real {ω | goodStat (clusteredFlatWeights r η) (fun idx ↦ X idx.1 idx.2) ω ≤ τ} /
        ∏ k, ∏ j : Fin (n k), (r k + η k j)) := by
  let k₀ : κ := Classical.arbitrary κ
  let _ : Nonempty (Σ k : κ, Fin (n k)) := ⟨⟨k₀, ⟨0, hn k₀⟩⟩⟩
  have hw : ∀ idx : Σ k : κ, Fin (n k), 0 < clusteredFlatWeights r η idx := fun idx ↦ by
    rw [clusteredFlatWeights_apply, inv_pos]
    linarith [neg_abs_le (η idx.1 idx.2), hη idx.1 idx.2]
  have hr_eq : (fun idx : Σ k : κ, Fin (n k) ↦ (clusteredFlatWeights r η idx)⁻¹) =
      clusteredFlatRates r η := by
    ext idx
    simp [clusteredFlatWeights_apply, clusteredFlatRates_apply]
  have hprob := measureReal_goodStat_le_eq_one_sub_cdf hindep (fun idx ↦ hlaw idx.1 idx.2) hw hτ
  rw [hr_eq] at hprob
  rw [hprob]
  exact hasSum_clusteredTildeCDF_groupedTildeCDF hn hr hinj hη hτ

/-- Unnormalized convergent series representation of the combined P-value
`P(goodStat (clusteredFlatWeights r η) X ≤ τ)`. -/
theorem measureReal_goodStat_clusteredFlatWeights_eq_tsum
    {κ Ω : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ] [MeasurableSpace Ω] {P : Measure Ω}
    {n : κ → ℕ} {X : ∀ k, Fin (n k) → Ω → ℝ} {r : κ → ℝ} {η : ∀ k, Fin (n k) → ℝ} {τ : ℝ}
    (hn : ∀ k, 0 < n k) (hr : ∀ k, 0 < r k) (hinj : Function.Injective r)
    (hη : ∀ k j, |η k j| < r k)
    (hindep : iIndepFun (fun idx : Σ k : κ, Fin (n k) ↦ X idx.1 idx.2) P)
    (hlaw : ∀ k j, HasLaw (X k j) (TauCeti.Probability.uniformMeasure 0 1) P)
    (hτ : τ ∈ Ioc 0 1) :
    P.real {ω | goodStat (clusteredFlatWeights r η) (fun idx ↦ X idx.1 idx.2) ω ≤ τ} =
      (∏ k, ∏ j : Fin (n k), (r k + η k j)) *
        ∑' d : κ → ℕ,
          (∏ k, clusterSymCoeff (η k) (d k)) * groupedTildeCDF τ r (fun k ↦ n k + d k) := by
  have hpos : ∀ k j, 0 < r k + η k j := fun k j ↦ by
    linarith [neg_abs_le (η k j), hη k j]
  have hne : (∏ k, ∏ j : Fin (n k), (r k + η k j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun k _ ↦ Finset.prod_ne_zero_iff.2 fun j _ ↦ (hpos k j).ne'
  have htsum := (hasSum_measureReal_goodStat_clusteredFlatWeights_eq_groupedTildeCDF
    hn hr hinj hη hindep hlaw hτ).tsum_eq
  rw [htsum, mul_div_cancel₀ _ hne]

end ConvergentCDFSeries

/-! ### Section 2: Quantitative Truncation Error Bounds, `O(δ ^ (D + 1))`, and `η = 0` Recovery -/

section TruncationBounds

private lemma summable_maj_terms {κ : Type*} [Fintype κ] {n : κ → ℕ} {r : κ → ℝ} {δ₀ : ℝ}
    (hn : ∀ k, 0 < n k) (hδ₀ : 0 ≤ δ₀) (hrδ₀ : ∀ k, δ₀ < r k) :
    HasSum (fun d : κ → ℕ ↦
        (∏ k, (r k ^ n k)⁻¹) *
          ∏ k, (Nat.choose (n k - 1 + d k) (d k) : ℝ) * (δ₀ / r k) ^ d k)
      (∏ k, ((r k - δ₀) ^ n k)⁻¹) := by
  have hr : ∀ k, 0 < r k := fun k ↦ hδ₀.trans_lt (hrδ₀ k)
  have hprod := hasSum_fintype_prod_of_summable_norm
    (a := fun k m ↦ (Nat.choose (n k - 1 + m) m : ℝ) * (δ₀ / r k) ^ m)
    (s := fun k ↦ (1 - δ₀ / r k)⁻¹ ^ n k)
    (fun k ↦ hasSum_choose_mul_pow_of_lt_one (hn k) (by
      rw [abs_of_nonneg (div_nonneg hδ₀ (hr k).le)]
      exact (div_lt_one (hr k)).2 (hrδ₀ k)))
    (fun k ↦ by
      refine ((hasSum_choose_mul_pow_of_lt_one (hn k) (by
        rw [abs_of_nonneg (div_nonneg hδ₀ (hr k).le)]
        exact (div_lt_one (hr k)).2 (hrδ₀ k))).summable).congr fun m ↦ ?_
      rw [Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _)
        (pow_nonneg (div_nonneg hδ₀ (hr k).le) m))])
  have hmul := hprod.1.mul_left (∏ k, (r k ^ n k)⁻¹)
  have htarget : (∏ k, (r k ^ n k)⁻¹) * (∏ k, (1 - δ₀ / r k)⁻¹ ^ n k) =
      ∏ k, ((r k - δ₀) ^ n k)⁻¹ := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    have hrk : r k ≠ 0 := (hr k).ne'
    rw [inv_pow, ← mul_inv, ← mul_pow]
    congr 1
    field_simp [hrk]
  rwa [htarget] at hmul

/-- **Quantitative truncation error bound (normalized survival probability)**: if `0 < δ₀`, every
cluster center satisfies `δ₀ < r k`, and all within-cluster deviations satisfy `|η k j| ≤ δ ≤ δ₀`,
then truncating the normalized expansion at total degree `D` incurs error at most
`(δ / δ₀) ^ (D + 1) * ∏ k, ((r k - δ₀) ^ n k)⁻¹`. -/
theorem norm_sub_partialDegBall_groupedTildeCDF_le
    {κ : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ]
    {n : κ → ℕ} {r : κ → ℝ} {η : ∀ k, Fin (n k) → ℝ} {τ δ δ₀ : ℝ} (D : ℕ)
    (hn : ∀ k, 0 < n k) (hinj : Function.Injective r)
    (hδ₀ : 0 < δ₀) (hrδ₀ : ∀ k, δ₀ < r k) (hδ_nn : 0 ≤ δ) (hδ_le : δ ≤ δ₀)
    (hη : ∀ k j, |η k j| ≤ δ) (hτ : τ ∈ Ioc 0 1) :
    ‖((1 - cdf (TauCeti.Probability.hypoexponentialMeasure (clusteredFlatRates r η))
          (-Real.log τ)) /
        ∏ k, ∏ j : Fin (n k), (r k + η k j)) -
      ∑ d ∈ partialDegBall κ D,
        (∏ k, clusterSymCoeff (η k) (d k)) * groupedTildeCDF τ r (fun k ↦ n k + d k)‖ ≤
      (δ / δ₀) ^ (D + 1) * ∏ k, ((r k - δ₀) ^ n k)⁻¹ := by
  have hr : ∀ k, 0 < r k := fun k ↦ lt_trans hδ₀ (hrδ₀ k)
  have hη_lt : ∀ k j, |η k j| < r k := fun k j ↦
    (le_trans (hη k j) hδ_le).trans_lt (hrδ₀ k)
  let term : (κ → ℕ) → ℝ := fun d ↦
    (∏ k, clusterSymCoeff (η k) (d k)) * groupedTildeCDF τ r (fun k ↦ n k + d k)
  have hhasSum := hasSum_clusteredTildeCDF_groupedTildeCDF hn hr hinj hη_lt hτ
  let maj : (κ → ℕ) → ℝ := fun d ↦
    (∏ k, (r k ^ n k)⁻¹) *
      ∏ k, (Nat.choose (n k - 1 + d k) (d k) : ℝ) * (δ₀ / r k) ^ d k
  have hmaj_nn : ∀ d, 0 ≤ maj d := fun d ↦ mul_nonneg
    (Finset.prod_nonneg fun k _ ↦ inv_nonneg.2 (pow_nonneg (hr k).le _))
    (Finset.prod_nonneg fun k _ ↦ mul_nonneg (Nat.cast_nonneg _)
      (pow_nonneg (div_nonneg hδ₀.le (hr k).le) _))
  have hterm_le : ∀ d : κ → ℕ, ‖term d‖ ≤ (δ / δ₀) ^ (∑ k, d k) * maj d := by
    intro d
    dsimp only [term, maj]
    rw [Real.norm_eq_abs, abs_mul, Finset.abs_prod,
      abs_of_nonneg (groupedTildeCDF_nonneg (fun k ↦ Nat.add_pos_left (hn k) (d k)) hr hinj hτ)]
    have hcdf := groupedTildeCDF_le_prod_inv (fun k ↦ Nat.add_pos_left (hn k) (d k)) hr hinj hτ
    have hprod_nn : 0 ≤ ∏ k, (Nat.choose (n k - 1 + d k) (d k) : ℝ) * δ ^ d k :=
      Finset.prod_nonneg fun k _ ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hδ_nn _)
    calc
      (∏ k, |clusterSymCoeff (η k) (d k)|) * groupedTildeCDF τ r (fun k ↦ n k + d k)
          ≤ (∏ k, (Nat.choose (n k - 1 + d k) (d k) : ℝ) * δ ^ d k) *
              (∏ k, (r k ^ (n k + d k))⁻¹) := by
            refine mul_le_mul ?_ hcdf
              (groupedTildeCDF_nonneg (fun k ↦ Nat.add_pos_left (hn k) (d k)) hr hinj hτ)
              hprod_nn
            exact Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun k _ ↦
              abs_clusterSymCoeff_le (hn k) (hη k)
      _ = (δ / δ₀) ^ (∑ k, d k) * ((∏ k, (r k ^ n k)⁻¹) *
            ∏ k, (Nat.choose (n k - 1 + d k) (d k) : ℝ) * (δ₀ / r k) ^ d k) := by
            rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib,
              ← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun k _ ↦ ?_
            have hδ₀_ne : δ₀ ≠ 0 := hδ₀.ne'
            rw [pow_add, mul_inv, div_pow, div_pow]
            field_simp [hδ₀_ne]
  have hmaj_sum := (summable_maj_terms hn hδ₀.le hrδ₀).summable
  have hnorm_sum : Summable fun d : κ → ℕ ↦ ‖term d‖ := by
    refine hmaj_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun d ↦ ?_
    refine (hterm_le d).trans ?_
    have hpow_le : (δ / δ₀) ^ (∑ k, d k) ≤ 1 :=
      pow_le_one₀ (div_nonneg hδ_nn hδ₀.le) ((div_le_one hδ₀).2 hδ_le)
    exact mul_le_of_le_one_left (hmaj_nn d) hpow_le
  rw [← hhasSum.tsum_eq, ← hhasSum.summable.sum_add_tsum_compl (s := partialDegBall κ D),
    add_sub_cancel_left]
  refine (norm_tsum_le_tsum_norm (hnorm_sum.subtype _)).trans ?_
  have hsub_le : (∑' d : ↥((partialDegBall κ D : Finset (κ → ℕ)) : Set (κ → ℕ))ᶜ, ‖term d.1‖) ≤
      ∑' d : ↥((partialDegBall κ D : Finset (κ → ℕ)) : Set (κ → ℕ))ᶜ,
        (δ / δ₀) ^ (D + 1) * maj d.1 := by
    refine (hnorm_sum.subtype _).tsum_le_tsum (fun d ↦ ?_) ((hmaj_sum.subtype _).mul_left _)
    refine (hterm_le d.1).trans ?_
    have hd_not : d.1 ∉ partialDegBall κ D := d.2
    rw [mem_partialDegBall_iff, not_le] at hd_not
    have hpow : (δ / δ₀) ^ (∑ k, d.1 k) ≤ (δ / δ₀) ^ (D + 1) :=
      pow_le_pow_of_le_one (div_nonneg hδ_nn hδ₀.le) ((div_le_one hδ₀).2 hδ_le) hd_not
    exact mul_le_mul_of_nonneg_right hpow (hmaj_nn d.1)
  refine hsub_le.trans ?_
  rw [tsum_mul_left]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (div_nonneg hδ_nn hδ₀.le) (D + 1))
  calc
    (∑' d : ↥((partialDegBall κ D : Finset (κ → ℕ)) : Set (κ → ℕ))ᶜ, maj d.1)
        ≤ ∑' d : κ → ℕ, maj d := by
          have hsub := hmaj_sum.sum_add_tsum_compl (s := partialDegBall κ D)
          have hnn : 0 ≤ ∑ d ∈ partialDegBall κ D, maj d :=
            Finset.sum_nonneg fun d _ ↦ hmaj_nn d
          linarith
    _ = ∏ k, ((r k - δ₀) ^ n k)⁻¹ := (summable_maj_terms hn hδ₀.le hrδ₀).tsum_eq

/-- **Quantitative truncation error bound (combined P-value)**: for independent `(0, 1]`-uniforms
`X`, truncating the unnormalized expansion of `P(goodStat (clusteredFlatWeights r η) X ≤ τ)` at
total degree `D` incurs error at most `(δ / δ₀) ^ (D + 1) * ∏ k, ((r k + δ₀) / (r k - δ₀)) ^ n k`.
-/
theorem norm_sub_partialDegBall_measureReal_goodStat_le
    {κ Ω : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ] [MeasurableSpace Ω] {P : Measure Ω}
    {n : κ → ℕ} {X : ∀ k, Fin (n k) → Ω → ℝ} {r : κ → ℝ} {η : ∀ k, Fin (n k) → ℝ}
    {τ δ δ₀ : ℝ} (D : ℕ)
    (hn : ∀ k, 0 < n k) (hinj : Function.Injective r)
    (hδ₀ : 0 < δ₀) (hrδ₀ : ∀ k, δ₀ < r k) (hδ_nn : 0 ≤ δ) (hδ_le : δ ≤ δ₀)
    (hη : ∀ k j, |η k j| ≤ δ)
    (hindep : iIndepFun (fun idx : Σ k : κ, Fin (n k) ↦ X idx.1 idx.2) P)
    (hlaw : ∀ k j, HasLaw (X k j) (TauCeti.Probability.uniformMeasure 0 1) P)
    (hτ : τ ∈ Ioc 0 1) :
    ‖P.real {ω | goodStat (clusteredFlatWeights r η) (fun idx ↦ X idx.1 idx.2) ω ≤ τ} -
      (∏ k, ∏ j : Fin (n k), (r k + η k j)) *
        ∑ d ∈ partialDegBall κ D,
          (∏ k, clusterSymCoeff (η k) (d k)) * groupedTildeCDF τ r (fun k ↦ n k + d k)‖ ≤
      (δ / δ₀) ^ (D + 1) * ∏ k, ((r k + δ₀) / (r k - δ₀)) ^ n k := by
  let k₀ : κ := Classical.arbitrary κ
  let _ : Nonempty (Σ k : κ, Fin (n k)) := ⟨⟨k₀, ⟨0, hn k₀⟩⟩⟩
  have hr : ∀ k, 0 < r k := fun k ↦ lt_trans hδ₀ (hrδ₀ k)
  have hη_lt : ∀ k j, |η k j| < r k := fun k j ↦
    (le_trans (hη k j) hδ_le).trans_lt (hrδ₀ k)
  have hpos : ∀ k j, 0 < r k + η k j := fun k j ↦ by
    linarith [neg_abs_le (η k j), hη_lt k j]
  have hw : ∀ idx : Σ k : κ, Fin (n k), 0 < clusteredFlatWeights r η idx := fun idx ↦ by
    rw [clusteredFlatWeights_apply, inv_pos]
    exact hpos idx.1 idx.2
  have hr_eq : (fun idx : Σ k : κ, Fin (n k) ↦ (clusteredFlatWeights r η idx)⁻¹) =
      clusteredFlatRates r η := by
    ext idx; simp [clusteredFlatWeights_apply, clusteredFlatRates_apply]
  have hprob := measureReal_goodStat_le_eq_one_sub_cdf hindep (fun idx ↦ hlaw idx.1 idx.2) hw hτ
  rw [hr_eq] at hprob
  let prodR : ℝ := ∏ k, ∏ j : Fin (n k), (r k + η k j)
  have hprodR_pos : 0 < prodR :=
    Finset.prod_pos fun k _ ↦ Finset.prod_pos fun j _ ↦ hpos k j
  have hprodR_le : prodR ≤ ∏ k, (r k + δ₀) ^ n k := by
    refine Finset.prod_le_prod₀ (fun k _ ↦ Finset.prod_nonneg fun j _ ↦ (hpos k j).le) ?_
    intro k _
    calc
      (∏ j : Fin (n k), (r k + η k j)) ≤ ∏ _j : Fin (n k), (r k + δ₀) := by
        refine Finset.prod_le_prod₀ (fun j _ ↦ (hpos k j).le) fun j _ ↦ ?_
        linarith [(le_abs_self (η k j)).trans (hη k j)]
      _ = (r k + δ₀) ^ n k := by simp
  have hnorm_bound := norm_sub_partialDegBall_groupedTildeCDF_le D hn hinj hδ₀ hrδ₀ hδ_nn hδ_le
    hη hτ
  have hdiff : P.real {ω | goodStat (clusteredFlatWeights r η) (fun idx ↦ X idx.1 idx.2) ω ≤ τ} -
      prodR * ∑ d ∈ partialDegBall κ D,
        (∏ k, clusterSymCoeff (η k) (d k)) * groupedTildeCDF τ r (fun k ↦ n k + d k) =
      prodR * ((1 - cdf (TauCeti.Probability.hypoexponentialMeasure (clusteredFlatRates r η))
          (-Real.log τ)) / prodR -
        ∑ d ∈ partialDegBall κ D,
          (∏ k, clusterSymCoeff (η k) (d k)) * groupedTildeCDF τ r (fun k ↦ n k + d k)) := by
    rw [hprob, mul_sub, mul_div_cancel₀ _ hprodR_pos.ne']
  rw [hdiff, norm_mul, Real.norm_of_nonneg hprodR_pos.le]
  have hprod_pos1 : 0 ≤ ∏ k, (r k + δ₀) ^ n k :=
    Finset.prod_nonneg fun k _ ↦ pow_nonneg (add_pos (hr k) hδ₀).le _
  have hprod_pos2 : 0 ≤ ∏ k, ((r k - δ₀) ^ n k)⁻¹ :=
    Finset.prod_nonneg fun k _ ↦ inv_nonneg.2 (pow_nonneg (sub_pos.2 (hrδ₀ k)).le _)
  have hfac_nn : 0 ≤ (δ / δ₀) ^ (D + 1) * ∏ k, ((r k - δ₀) ^ n k)⁻¹ :=
    mul_nonneg (pow_nonneg (div_nonneg hδ_nn hδ₀.le) _) hprod_pos2
  calc
    prodR * ‖(1 - cdf (TauCeti.Probability.hypoexponentialMeasure (clusteredFlatRates r η))
          (-Real.log τ)) / prodR -
        ∑ d ∈ partialDegBall κ D,
          (∏ k, clusterSymCoeff (η k) (d k)) * groupedTildeCDF τ r (fun k ↦ n k + d k)‖
      ≤ (∏ k, (r k + δ₀) ^ n k) *
          ((δ / δ₀) ^ (D + 1) * ∏ k, ((r k - δ₀) ^ n k)⁻¹) :=
        mul_le_mul hprodR_le hnorm_bound (norm_nonneg _) hprod_pos1
    _ = (δ / δ₀) ^ (D + 1) * ∏ k, ((r k + δ₀) / (r k - δ₀)) ^ n k := by
        rw [mul_left_comm, ← Finset.prod_mul_distrib]
        congr 1
        refine Finset.prod_congr rfl fun k _ ↦ ?_
        rw [div_pow, inv_eq_one_div, mul_one_div]

/-- **Big-O remainder asymptotic**: for fixed `κ, n, r, D, δ₀, τ` with `∀ k, δ₀ < r k`, any family
of deviations parameterized by `δ ∈ [0, δ₀]` satisfying `|η δ k j| ≤ δ` has `D`-th order
normalized truncation remainder `O(δ ^ (D + 1))` as `δ → 0` inside `[0, δ₀]`. -/
theorem sub_partialDegBall_isBigO
    {κ : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ]
    {n : κ → ℕ} {r : κ → ℝ} (η : ℝ → ∀ k, Fin (n k) → ℝ) {τ δ₀ : ℝ} (D : ℕ)
    (hn : ∀ k, 0 < n k) (hinj : Function.Injective r)
    (hδ₀ : 0 < δ₀) (hrδ₀ : ∀ k, δ₀ < r k)
    (hη : ∀ δ ∈ Icc 0 δ₀, ∀ k j, |η δ k j| ≤ δ) (hτ : τ ∈ Ioc 0 1) :
    (fun δ : ℝ ↦
      ((1 - cdf (TauCeti.Probability.hypoexponentialMeasure (clusteredFlatRates r (η δ)))
            (-Real.log τ)) /
          ∏ k, ∏ j : Fin (n k), (r k + η δ k j)) -
        ∑ d ∈ partialDegBall κ D,
          (∏ k, clusterSymCoeff (η δ k) (d k)) * groupedTildeCDF τ r (fun k ↦ n k + d k))
      =O[𝓝[Icc 0 δ₀] 0] (fun δ : ℝ ↦ δ ^ (D + 1)) := by
  refine IsBigO.of_bound ((δ₀ ^ (D + 1))⁻¹ * ∏ k, ((r k - δ₀) ^ n k)⁻¹) ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  have hle := norm_sub_partialDegBall_groupedTildeCDF_le D hn hinj hδ₀ hrδ₀ hδ.1 hδ.2
    (hη δ hδ) hτ
  refine hle.trans ?_
  rw [div_pow, Real.norm_of_nonneg (pow_nonneg hδ.1 (D + 1))]
  exact le_of_eq (by ring)

/-- **Controllable precision (`D → ∞`)**: for any fixed deviations `η` with `|η k j| < r k`, the
degree-`D` partial sums over `partialDegBall κ D` converge to the normalized survival probability as
`D → ∞`. -/
theorem tendsto_partialDegBall_groupedTildeCDF_atTop
    {κ : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ]
    {n : κ → ℕ} {r : κ → ℝ} {η : ∀ k, Fin (n k) → ℝ} {τ : ℝ}
    (hn : ∀ k, 0 < n k) (hr : ∀ k, 0 < r k) (hinj : Function.Injective r)
    (hη : ∀ k j, |η k j| < r k) (hτ : τ ∈ Ioc 0 1) :
    Tendsto
      (fun D : ℕ ↦ ∑ d ∈ partialDegBall κ D,
        (∏ k, clusterSymCoeff (η k) (d k)) * groupedTildeCDF τ r (fun k ↦ n k + d k))
      atTop
      (𝓝 ((1 - cdf (TauCeti.Probability.hypoexponentialMeasure (clusteredFlatRates r η))
            (-Real.log τ)) /
          ∏ k, ∏ j : Fin (n k), (r k + η k j))) := by
  have hhasSum := hasSum_clusteredTildeCDF_groupedTildeCDF hn hr hinj hη hτ
  refine hhasSum.comp (tendsto_atTop_atTop.2 fun s ↦ ?_)
  refine ⟨s.sup fun d ↦ ∑ k, d k, fun D hD d hd ↦ ?_⟩
  rw [mem_partialDegBall_iff]
  exact (Finset.le_sup (f := fun d ↦ ∑ k, d k) hd).trans hD

/-- **Zero-deviation recovery**: when all within-cluster deviations vanish (`η = 0`), every
positive-degree term in the expansion vanishes and the series reduces to `groupedTildeCDF τ r n`.
-/
theorem tsum_groupedTildeCDF_eq_of_forall_zero
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    {n : κ → ℕ} {r : κ → ℝ} {η : ∀ k, Fin (n k) → ℝ} (τ : ℝ) (hη : ∀ k j, η k j = 0) :
    (∑' d : κ → ℕ,
        (∏ k, clusterSymCoeff (η k) (d k)) * groupedTildeCDF τ r (fun k ↦ n k + d k)) =
      groupedTildeCDF τ r n := by
  have hterm : ∀ d : κ → ℕ, d ≠ 0 →
      (∏ k, clusterSymCoeff (η k) (d k)) * groupedTildeCDF τ r (fun k ↦ n k + d k) = 0 := by
    intro d hd
    have hex : ∃ k, d k ≠ 0 := by
      by_contra h
      push Not at h
      exact hd (funext h)
    rcases hex with ⟨k, hk⟩
    have hcoeff : clusterSymCoeff (η k) (d k) = 0 :=
      clusterSymCoeff_eq_zero_of_forall_zero (hη k) (Nat.pos_of_ne_zero hk)
    rw [Finset.prod_eq_zero (Finset.mem_univ k) hcoeff, zero_mul]
  rw [tsum_eq_single (0 : κ → ℕ) hterm]
  simp

end TruncationBounds

end Papers.arxiv_1011_6627

end
