module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
W. Ross Morrow and Steven J. Skerlos, "Fixed-Point Approaches to Computing Bertrand-Nash
Equilibrium Prices Under Mixed-Logit Demand: A Technical Framework for Analysis and Efficient
Computational Methods", arXiv:1012.5836 (v1), https://arxiv.org/abs/1012.5836. Original paper
copyright (c) 2010 the authors, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties
(see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_1012_5836.AsymptoticCounterexamplesModel
public import Papers.arxiv_1012_5836.Model

import Papers.arxiv_1012_5836.JacobianNonsingularity
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Counterexample to Lemma `EventuallyPointsOutward` in arXiv:1012.5836v1

Asymptotic analysis of `Papers.arxiv_1012_5836.weakLPNonOutwardModel` (constructed in
`Papers/arxiv_1012_5836/AsymptoticCounterexamplesModel.lean`) demonstrating that normwise
`HasWeakLPBound (1 / 2)` together with `HasBoundedOmegaProducts 1029` and all standing
regularity/tail assumptions does not imply componentwise outward pointing
`p_k - c_k - ζ_k(p) > 0` for large `p_k`. The remaining LVA counterexample
(`lvaNonVanishingModel`) lives in `Papers/arxiv_1012_5836/LVACounterexample.lean`.

## Main declarations
- `Papers.arxiv_1012_5836.weakLPNonOutwardModel_hasBoundedOmegaProducts`
- `Papers.arxiv_1012_5836.weakLPNonOutwardModel_hasWeakLPBound`
- `Papers.arxiv_1012_5836.weakLPNonOutwardModel_not_eventuallyPointsOutward`

## Source correspondence
- `framework.tex` (lines 1039–1085, Lemma `EventuallyPointsOutward`)
  and `extendednummethods.tex` (lines 197–208, `BoundedAssumption2`).

## Formalization Notes
`weakLPNonOutwardModel` satisfies the compiled hypotheses `HasWeakLPBound (1 / 2)` and
`HasBoundedOmegaProducts 1029`, as well as `IsMixedLogitUtility`, `HasStrictlyNegUtilityDeriv`,
`HasLeibnizRuleCondition`, and `HasVanishingProfitsTail`, while failing componentwise outward
pointing (`p_0 - c_0 - ζ_0(p) < 0` at arbitrarily large `p_0`).
-/

public section

namespace Papers.arxiv_1012_5836

open Filter MeasureTheory Set
open scoped ENNReal Topology

section Counterexample5

private lemma fin2_cases (j : Fin 2) : j = 0 ∨ j = 1 := by fin_cases j <;> [left; right] <;> rfl

private lemma summable_ite_left {f : ℕ → ℝ} (hf : Summable f) (hf0 : ∀ k, 0 ≤ f k)
    (P : ℕ → Prop) [DecidablePred P] :
    Summable (fun k ↦ if P k then f k else 0) :=
  hf.of_nonneg_of_le (fun k ↦ by by_cases h : P k <;> simp [h, hf0 k])
    (fun k ↦ by by_cases h : P k <;> simp [h, hf0 k])

private lemma summable_ite_right {f : ℕ → ℝ} (hf : Summable f) (hf0 : ∀ k, 0 ≤ f k)
    (P : ℕ → Prop) [DecidablePred P] :
    Summable (fun k ↦ if P k then 0 else f k) :=
  hf.of_nonneg_of_le (fun k ↦ by by_cases h : P k <;> simp [h, hf0 k])
    (fun k ↦ by by_cases h : P k <;> simp [h, hf0 k])

private lemma x_mul_exp_neg_le_one (x : ℝ) : x * Real.exp (-x) ≤ 1 := by
  rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos x), one_mul]; linarith [Real.add_one_le_exp x]

private lemma tsum_split_zero {f : ℕ → ℝ} (hf : Summable f) :
    ∑' n : ℕ, f n = f 0 + ∑' k : ℕ, f (k + 1) := by
  have h := hf.hasSum; rw [← hasSum_nat_add_iff' 1] at h
  have heq : (∑' k : ℕ, f (k + 1)) = (∑' n : ℕ, f n) - f 0 := by simpa using h.tsum_eq
  linarith

private lemma nat_exp_bound_5 (n : ℕ) (hn : 5 ≤ n) : n + 38 + 14 * n ^ 2 ≤ 4 ^ (2 * n - 2) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have hpow : 4 ^ (2 * (m + 1) - 2) = 16 * 4 ^ (2 * m - 2) := by
      rw [show 2 * (m + 1) - 2 = (2 * m - 2) + 2 by omega, pow_add]; ring
    have hstep : m + 1 + 38 + 14 * (m + 1) ^ 2 ≤ 16 * (m + 38 + 14 * m ^ 2) := by nlinarith
    omega

private lemma weakLP_denom_zero {p : Fin 2 → ℝ} (hp1 : 0 < p 1) :
    weakLPNonOutwardModel.denom 0 p = 1 + Real.exp (-p 0) + 1 / (1 + p 1) ^ 2 := by
  rw [MixedLogitModel.denom_def, Fin.sum_univ_two, weakLP_ϑ, Real.exp_zero]
  have he0 : weakLPNonOutwardModel.expUtil 0 0 (p 0) = Real.exp (-p 0) := by
    rw [weakLPNonOutwardModel.expUtil_of_lt (by rw [weakLP_ς]; exact ENNReal.ofReal_lt_top),
      congrFun weakLP_w_eq_0_0 (p 0), weakLP_v_zero, add_zero]
  have he1 : weakLPNonOutwardModel.expUtil 1 0 (p 1) = 1 / (1 + p 1) ^ 2 := by
    rw [weakLPNonOutwardModel.expUtil_of_lt (by rw [weakLP_ς]; exact ENNReal.ofReal_lt_top),
      congrFun weakLP_w_eq_1_0 (p 1), weakLP_v_zero, add_zero,
      show -2 * Real.log (1 + p 1) = -Real.log ((1 + p 1) ^ 2) by
        rw [Real.log_pow]; ring, Real.exp_neg, Real.exp_log (sq_pos_of_pos (by linarith)), one_div]
  rw [he0, he1]; ring

private lemma weakLP_logitProb_zero_0 {p : Fin 2 → ℝ} (hp1 : 0 < p 1) :
    weakLPNonOutwardModel.logitProb 0 0 p =
      Real.exp (-p 0) / (1 + Real.exp (-p 0) + 1 / (1 + p 1) ^ 2) := by
  rw [MixedLogitModel.logitProb_def, weakLP_denom_zero hp1, weakLPNonOutwardModel.expUtil_of_lt
    (by rw [weakLP_ς]; exact ENNReal.ofReal_lt_top), congrFun weakLP_w_eq_0_0 (p 0),
    weakLP_v_zero, add_zero]

private lemma weakLP_logitProb_zero_1 {p : Fin 2 → ℝ} (hp1 : 0 < p 1) :
    weakLPNonOutwardModel.logitProb 1 0 p =
      (1 / (1 + p 1) ^ 2) / (1 + Real.exp (-p 0) + 1 / (1 + p 1) ^ 2) := by
  rw [MixedLogitModel.logitProb_def, weakLP_denom_zero hp1, weakLPNonOutwardModel.expUtil_of_lt
    (by rw [weakLP_ς]; exact ENNReal.ofReal_lt_top), congrFun weakLP_w_eq_1_0 (p 1),
    weakLP_v_zero, add_zero, show -2 * Real.log (1 + p 1) = -Real.log ((1 + p 1) ^ 2) by
      rw [Real.log_pow]; ring, Real.exp_neg, Real.exp_log (sq_pos_of_pos (by linarith)), one_div]

private lemma weakLP_expUtil_succ_0 {k : ℕ} (x : ℝ) :
    weakLPNonOutwardModel.expUtil 0 (k + 1) x =
      Real.exp (-weakLPAlpha (k + 1) * x) / weakLPR (k + 1) := by
  rw [weakLPNonOutwardModel.expUtil_of_lt (by rw [weakLP_ς]; exact ENNReal.ofReal_lt_top),
    congrFun (weakLP_w_eq_0_succ k) x, weakLP_v_0_succ k, Real.exp_add, Real.exp_neg,
    Real.exp_log (weakLPR_pos _), div_eq_mul_inv]

private lemma weakLP_expUtil_succ_1 {k : ℕ} (x : ℝ) :
    weakLPNonOutwardModel.expUtil 1 (k + 1) x = Real.exp (weakLPB (k + 1) - x) := by
  rw [weakLPNonOutwardModel.expUtil_of_lt (by rw [weakLP_ς]; exact ENNReal.ofReal_lt_top),
    congrFun (weakLP_w_eq_1_succ k) x, weakLP_v_1_succ k, sub_eq_add_neg, add_comm (-x)]

private lemma weakLP_denom_succ {k : ℕ} (p : Fin 2 → ℝ) :
    weakLPNonOutwardModel.denom (k + 1) p =
      1 + Real.exp (-weakLPAlpha (k + 1) * p 0) / weakLPR (k + 1) +
        Real.exp (weakLPB (k + 1) - p 1) := by
  rw [MixedLogitModel.denom_def, Fin.sum_univ_two, weakLP_ϑ, Real.exp_zero,
    weakLP_expUtil_succ_0, weakLP_expUtil_succ_1]
  ring

private lemma weakLP_logitProb_succ_0 {k : ℕ} (p : Fin 2 → ℝ) :
    weakLPNonOutwardModel.logitProb 0 (k + 1) p =
      (Real.exp (-weakLPAlpha (k + 1) * p 0) / weakLPR (k + 1)) /
        weakLPNonOutwardModel.denom (k + 1) p := by
  rw [MixedLogitModel.logitProb_def, weakLP_expUtil_succ_0]

private lemma weakLP_logitProb_succ_1 {k : ℕ} (p : Fin 2 → ℝ) :
    weakLPNonOutwardModel.logitProb 1 (k + 1) p =
      Real.exp (weakLPB (k + 1) - p 1) / weakLPNonOutwardModel.denom (k + 1) p := by
  rw [MixedLogitModel.logitProb_def, weakLP_expUtil_succ_1]

private lemma weakLP_choiceProb_eq (j : Fin 2) (p : Fin 2 → ℝ) :
    weakLPNonOutwardModel.choiceProb j p =
      ∑' n : ℕ, weakLPWgt n * weakLPNonOutwardModel.logitProb j n p := by
  rw [MixedLogitModel.choiceProb_def, weakLP_μ, integral_natMeasure (fun n ↦ (weakLPWgt_pos n).le)]

private lemma weakLP_lambdaDiag_eq (p : Fin 2 → ℝ) (j : Fin 2) :
    weakLPNonOutwardModel.lambdaDiag p j =
      ∑' n : ℕ, weakLPWgt n *
        (deriv (weakLPNonOutwardModel.w j n) (p j) * weakLPNonOutwardModel.logitProb j n p) := by
  rw [MixedLogitModel.lambdaDiag_apply, weakLP_μ,
    tsum_setIntegral_natMeasure (fun n ↦ (weakLPWgt_pos n).le)]
  exact tsum_congr fun n ↦ by
    rw [Set.indicator_of_mem (by simp [MixedLogitModel.mem_activeSet_iff, weakLP_ς,
      ENNReal.ofReal_lt_top])]

private lemma weakLP_lambdaDiag_neg {p : Fin 2 → ℝ} (hp : p ∈ weakLPNonOutwardModel.priceDomain)
    (j : Fin 2) : weakLPNonOutwardModel.lambdaDiag p j < 0 :=
  weakLPNonOutwardModel.lambdaDiag_neg_of_mem_priceDomain
    weakLPNonOutwardModel_isMixedLogitUtility weakLPNonOutwardModel_hasLeibnizRuleCondition
    weakLPNonOutwardModel_hasStrictlyNegUtilityDeriv hp j

private lemma weakLP_lambdaDiag_ne_zero {p : Fin 2 → ℝ} (hp : p ∈ weakLPNonOutwardModel.priceDomain)
    (j : Fin 2) : weakLPNonOutwardModel.lambdaDiag p j ≠ 0 := (weakLP_lambdaDiag_neg hp j).ne

private lemma weakLP_neg_w_deriv_nonneg {p : Fin 2 → ℝ}
    (hp : p ∈ weakLPNonOutwardModel.priceDomain) (k : Fin 2) (n : ℕ) :
    0 ≤ -deriv (weakLPNonOutwardModel.w k n) (p k) := by
  rw [weakLP_w_deriv k n ((weakLP_mem_priceDomain_iff.mp hp) k)]
  cases n with
  | zero =>
    rcases fin2_cases k with rfl | rfl
    · norm_num
    · simp only [↓reduceIte, Fin.reduceEq, neg_div, neg_neg]
      have hp1 := (weakLP_mem_priceDomain_iff.mp hp) 1; positivity
  | succ m =>
    rcases fin2_cases k with rfl | rfl
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, neg_neg]
      exact (weakLPAlpha_pos (m + 1)).le
    · norm_num

private lemma weakLP_summable_abs_lambda_terms {p : Fin 2 → ℝ}
    (hp : p ∈ weakLPNonOutwardModel.priceDomain) (k : Fin 2) :
    Summable (fun n : ℕ ↦ weakLPWgt n *
      ((-deriv (weakLPNonOutwardModel.w k n) (p k)) * weakLPNonOutwardModel.logitProb k n p)) := by
  have hpk : 0 < p k := (weakLP_mem_priceDomain_iff.mp hp) k
  refine (weakLPWgt_hasSum.summable.mul_left 2).of_nonneg_of_le
    (fun n ↦ mul_nonneg (weakLPWgt_pos n).le
      (mul_nonneg (weakLP_neg_w_deriv_nonneg hp k n)
        (weakLPNonOutwardModel.logitProb_nonneg k n p)))
    (fun n ↦ ?_)
  rw [mul_comm 2 (weakLPWgt n)]
  refine mul_le_mul_of_nonneg_left ?_ (weakLPWgt_pos n).le
  have hder : -deriv (weakLPNonOutwardModel.w k n) (p k) ≤ 2 := by
    rw [weakLP_w_deriv k n hpk]
    cases n with
    | zero =>
      rcases fin2_cases k with rfl | rfl
      · norm_num
      · simp only [↓reduceIte, Fin.reduceEq, neg_div, neg_neg]
        exact div_le_self (by norm_num) (by linarith)
    | succ m =>
      rcases fin2_cases k with rfl | rfl
      · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, neg_neg]
        rw [weakLPAlpha_apply]
        exact ((div_le_one (by positivity [weakLPR_pos (m + 1)])).mpr
          (by linarith [weakLPR_ge_one (m + 1)])).trans (by norm_num)
      · norm_num
  exact (mul_le_of_le_one_right (weakLP_neg_w_deriv_nonneg hp k n)
    (weakLPNonOutwardModel.logitProb_le_one k n p)).trans hder

private lemma weakLP_abs_lambdaDiag_eq {p : Fin 2 → ℝ}
    (hp : p ∈ weakLPNonOutwardModel.priceDomain) (j : Fin 2) :
    |weakLPNonOutwardModel.lambdaDiag p j| =
      ∑' n : ℕ, weakLPWgt n *
        ((-deriv (weakLPNonOutwardModel.w j n) (p j)) * weakLPNonOutwardModel.logitProb j n p) := by
  rw [abs_of_neg (weakLP_lambdaDiag_neg hp j), weakLP_lambdaDiag_eq p j, ← tsum_neg]
  exact tsum_congr fun n ↦ by ring

private lemma weakLP_gammaMat_diag (p : Fin 2 → ℝ) (k : Fin 2) :
    weakLPNonOutwardModel.gammaMat p k k =
      ∑' n : ℕ, weakLPWgt n *
        (weakLPNonOutwardModel.logitProb k n p ^ 2 *
          deriv (weakLPNonOutwardModel.w k n) (p k)) := by
  rw [MixedLogitModel.gammaMat_apply, weakLP_μ, tsum_setIntegral_natMeasure
    (fun n ↦ (weakLPWgt_pos n).le)]
  refine tsum_congr fun n ↦ ?_
  rw [Set.indicator_of_mem (by simp [MixedLogitModel.mem_activeSet_iff, weakLP_ς,
    ENNReal.ofReal_lt_top])]
  ring

private lemma weakLP_summable_neg_gamma_terms {p : Fin 2 → ℝ}
    (hp : p ∈ weakLPNonOutwardModel.priceDomain) (k : Fin 2) :
    Summable (fun n : ℕ ↦ weakLPWgt n *
      ((-deriv (weakLPNonOutwardModel.w k n) (p k)) *
        weakLPNonOutwardModel.logitProb k n p ^ 2)) := by
  refine (weakLP_summable_abs_lambda_terms hp k).of_nonneg_of_le
    (fun n ↦ mul_nonneg (weakLPWgt_pos n).le
      (mul_nonneg (weakLP_neg_w_deriv_nonneg hp k n) (sq_nonneg _)))
    fun n ↦ mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by
      rw [sq]; exact mul_le_of_le_one_right (weakLPNonOutwardModel.logitProb_nonneg k n p)
        (weakLPNonOutwardModel.logitProb_le_one k n p))
      (weakLP_neg_w_deriv_nonneg hp k n)) (weakLPWgt_pos n).le

private lemma weakLP_omegaMat_row0_mul_p0 {p : Fin 2 → ℝ}
    (hp : p ∈ weakLPNonOutwardModel.priceDomain) :
    |weakLPNonOutwardModel.omegaMat p 0 0 * p 0| ≤ 4 := by
  have hlam := weakLP_lambdaDiag_ne_zero hp
  rw [weakLPNonOutwardModel.omegaMat_apply_of_inv hlam 0 0]; simp only [↓reduceIte]
  have hp0 : 0 < p 0 := (weakLP_mem_priceDomain_iff.mp hp) 0
  have hp1 : 0 < p 1 := (weakLP_mem_priceDomain_iff.mp hp) 1
  have hlam_neg : weakLPNonOutwardModel.lambdaDiag p 0 < 0 := weakLP_lambdaDiag_neg hp 0
  have hgam_nonpos : weakLPNonOutwardModel.gammaMat p 0 0 ≤ 0 := by
    rw [weakLP_gammaMat_diag p 0, ← neg_nonneg, ← tsum_neg]
    refine tsum_nonneg fun n ↦ ?_
    rw [show -(weakLPWgt n * (weakLPNonOutwardModel.logitProb 0 n p ^ 2 *
        deriv (weakLPNonOutwardModel.w 0 n) (p 0))) =
        weakLPWgt n * (weakLPNonOutwardModel.logitProb 0 n p ^ 2 *
          (-deriv (weakLPNonOutwardModel.w 0 n) (p 0))) by ring]
    exact mul_nonneg (weakLPWgt_pos n).le
      (mul_nonneg (sq_nonneg _) (weakLP_neg_w_deriv_nonneg hp 0 n))
  rw [abs_mul, abs_mul, abs_inv, abs_of_neg hlam_neg, abs_of_nonpos hgam_nonpos, abs_of_pos hp0]
  have hterm_le : ∀ n : ℕ,
      weakLPWgt n * ((-deriv (weakLPNonOutwardModel.w 0 n) (p 0)) *
        weakLPNonOutwardModel.logitProb 0 n p ^ 2) * p 0 ≤
      4 * (weakLPWgt n * ((-deriv (weakLPNonOutwardModel.w 0 n) (p 0)) *
        weakLPNonOutwardModel.logitProb 0 n p)) := fun n ↦ by
    have hprob_p0 : weakLPNonOutwardModel.logitProb 0 n p * p 0 ≤ 4 := by
      cases n with
      | zero =>
        have hden : 1 ≤ weakLPNonOutwardModel.denom 0 p := by
          rw [weakLP_denom_zero hp1]
          linarith [Real.exp_pos (-p 0), show (0 : ℝ) ≤ 1 / (1 + p 1) ^ 2 by positivity]
        have hle : weakLPNonOutwardModel.logitProb 0 0 p ≤ Real.exp (-p 0) := by
          rw [weakLP_logitProb_zero_0 hp1]
          exact div_le_self (Real.exp_pos _).le (by rwa [← weakLP_denom_zero hp1])
        calc weakLPNonOutwardModel.logitProb 0 0 p * p 0
            ≤ p 0 * Real.exp (-p 0) := by linarith [mul_le_mul_of_nonneg_right hle hp0.le]
          _ ≤ 4 := (x_mul_exp_neg_le_one (p 0)).trans (by norm_num)
      | succ k =>
        have hden : 1 ≤ weakLPNonOutwardModel.denom (k + 1) p := by
          rw [weakLP_denom_succ]
          linarith [show (0 : ℝ) ≤ Real.exp (-weakLPAlpha (k + 1) * p 0) / weakLPR (k + 1) by
            positivity [weakLPR_pos (k + 1)], Real.exp_pos (weakLPB (k + 1) - p 1)]
        have hle : weakLPNonOutwardModel.logitProb 0 (k + 1) p ≤
            Real.exp (-weakLPAlpha (k + 1) * p 0) / weakLPR (k + 1) := by
          rw [weakLP_logitProb_succ_0]
          exact div_le_self (by positivity [weakLPR_pos (k + 1)]) hden
        have hxa := x_mul_exp_neg_le_one (weakLPAlpha (k + 1) * p 0)
        calc weakLPNonOutwardModel.logitProb 0 (k + 1) p * p 0
            ≤ (Real.exp (-weakLPAlpha (k + 1) * p 0) / weakLPR (k + 1)) * p 0 :=
              mul_le_mul_of_nonneg_right hle hp0.le
          _ = 4 * ((weakLPAlpha (k + 1) * p 0) * Real.exp (-(weakLPAlpha (k + 1) * p 0))) := by
              rw [weakLPAlpha_apply]; field_simp [(weakLPR_pos (k + 1)).ne']
          _ ≤ 4 := by linarith
    calc weakLPWgt n * ((-deriv (weakLPNonOutwardModel.w 0 n) (p 0)) *
            weakLPNonOutwardModel.logitProb 0 n p ^ 2) * p 0
        = (weakLPWgt n * ((-deriv (weakLPNonOutwardModel.w 0 n) (p 0)) *
            weakLPNonOutwardModel.logitProb 0 n p)) *
          (weakLPNonOutwardModel.logitProb 0 n p * p 0) := by ring
      _ ≤ 4 * (weakLPWgt n * ((-deriv (weakLPNonOutwardModel.w 0 n) (p 0)) *
            weakLPNonOutwardModel.logitProb 0 n p)) := by
          rw [mul_comm 4 _]
          exact mul_le_mul_of_nonneg_left hprob_p0 (mul_nonneg (weakLPWgt_pos n).le
            (mul_nonneg (weakLP_neg_w_deriv_nonneg hp 0 n)
              (weakLPNonOutwardModel.logitProb_nonneg 0 n p)))
  have hsum_le : (-weakLPNonOutwardModel.gammaMat p 0 0) * p 0 ≤
      4 * (-weakLPNonOutwardModel.lambdaDiag p 0) := by
    rw [weakLP_gammaMat_diag p 0, ← tsum_neg, ← tsum_mul_right,
      weakLP_lambdaDiag_eq p 0, ← tsum_neg, ← tsum_mul_left]
    have hts1 := (weakLP_summable_neg_gamma_terms hp 0).mul_right (p 0)
    have hts2 := (weakLP_summable_abs_lambda_terms hp 0).mul_left 4
    have heq1 : (fun n ↦ -(weakLPWgt n * (weakLPNonOutwardModel.logitProb 0 n p ^ 2 *
        deriv (weakLPNonOutwardModel.w 0 n) (p 0))) * p 0) =
        fun n ↦ weakLPWgt n * ((-deriv (weakLPNonOutwardModel.w 0 n) (p 0)) *
          weakLPNonOutwardModel.logitProb 0 n p ^ 2) * p 0 := by ext n; ring
    have heq2 : (fun n ↦ 4 * -(weakLPWgt n * (deriv (weakLPNonOutwardModel.w 0 n) (p 0) *
        weakLPNonOutwardModel.logitProb 0 n p))) =
        fun n ↦ 4 * (weakLPWgt n * ((-deriv (weakLPNonOutwardModel.w 0 n) (p 0)) *
          weakLPNonOutwardModel.logitProb 0 n p)) := by ext n; ring
    rw [heq1, heq2]; exact hts1.tsum_le_tsum hterm_le hts2
  rw [mul_assoc, inv_mul_le_iff₀ (neg_pos.mpr hlam_neg)]; linarith

private lemma weakLP_omegaMat_row1_mul_p1 {p : Fin 2 → ℝ}
    (hp : p ∈ weakLPNonOutwardModel.priceDomain) :
    |weakLPNonOutwardModel.omegaMat p 1 1 * p 1| ≤ 1029 := by
  have hlam := weakLP_lambdaDiag_ne_zero hp
  rw [weakLPNonOutwardModel.omegaMat_apply_of_inv hlam 1 1]; simp only [↓reduceIte]
  have hp0 : 0 < p 0 := (weakLP_mem_priceDomain_iff.mp hp) 0
  have hp1 : 0 < p 1 := (weakLP_mem_priceDomain_iff.mp hp) 1
  have hlam_neg : weakLPNonOutwardModel.lambdaDiag p 1 < 0 := weakLP_lambdaDiag_neg hp 1
  have hgam_nonpos : weakLPNonOutwardModel.gammaMat p 1 1 ≤ 0 := by
    rw [weakLP_gammaMat_diag p 1, ← neg_nonneg, ← tsum_neg]
    refine tsum_nonneg fun n ↦ ?_
    rw [show -(weakLPWgt n * (weakLPNonOutwardModel.logitProb 1 n p ^ 2 *
        deriv (weakLPNonOutwardModel.w 1 n) (p 1))) =
        weakLPWgt n * (weakLPNonOutwardModel.logitProb 1 n p ^ 2 *
          (-deriv (weakLPNonOutwardModel.w 1 n) (p 1))) by ring]
    exact mul_nonneg (weakLPWgt_pos n).le
      (mul_nonneg (sq_nonneg _) (weakLP_neg_w_deriv_nonneg hp 1 n))
  rw [abs_mul, abs_mul, abs_inv, abs_of_neg hlam_neg, abs_of_nonpos hgam_nonpos, abs_of_pos hp1,
    mul_assoc, inv_mul_le_iff₀ (neg_pos.mpr hlam_neg)]
  have hden0_le : weakLPNonOutwardModel.denom 0 p ≤ 3 := by
    rw [weakLP_denom_zero hp1]
    have h1 : Real.exp (-p 0) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have h2 : 1 / (1 + p 1) ^ 2 ≤ 1 := (div_le_one (sq_pos_of_pos (by linarith))).mpr (by nlinarith)
    linarith
  have hprob1_0_ge : 1 / (3 * (1 + p 1) ^ 2) ≤ weakLPNonOutwardModel.logitProb 1 0 p := by
    rw [weakLP_logitProb_zero_1 hp1, ← weakLP_denom_zero hp1]
    calc 1 / (3 * (1 + p 1) ^ 2) = (1 / (1 + p 1) ^ 2) / 3 := by rw [div_div, mul_comm 3 _]
      _ ≤ (1 / (1 + p 1) ^ 2) / weakLPNonOutwardModel.denom 0 p :=
          div_le_div_of_nonneg_left (by positivity) (weakLPNonOutwardModel.denom_pos 0 p) hden0_le
  have hlam0_ge : 1 / (2 * (1 + p 1) ^ 3) ≤
      weakLPWgt 0 * ((-deriv (weakLPNonOutwardModel.w 1 0) (p 1)) *
        weakLPNonOutwardModel.logitProb 1 0 p) := by
    rw [weakLP_w_deriv 1 0 hp1]; simp only [↓reduceIte, Fin.reduceEq, neg_div, neg_neg]
    calc 1 / (2 * (1 + p 1) ^ 3)
        = (3 / 4 : ℝ) * (2 / (1 + p 1) * (1 / (3 * (1 + p 1) ^ 2))) := by
          field_simp [(by linarith : 1 + p 1 ≠ 0)]; ring
      _ ≤ weakLPWgt 0 * (2 / (1 + p 1) * weakLPNonOutwardModel.logitProb 1 0 p) := by
          refine mul_le_mul weakLPWgt_zero_ge (mul_le_mul_of_nonneg_left hprob1_0_ge
            (by positivity)) (by positivity) (weakLPWgt_pos 0).le
  have hlam_ge_lam0 : weakLPWgt 0 * ((-deriv (weakLPNonOutwardModel.w 1 0) (p 1)) *
      weakLPNonOutwardModel.logitProb 1 0 p) ≤ -weakLPNonOutwardModel.lambdaDiag p 1 := by
    rw [weakLP_lambdaDiag_eq p 1, ← tsum_neg]
    have hsum : Summable (fun n ↦ -(weakLPWgt n * (deriv (weakLPNonOutwardModel.w 1 n) (p 1) *
        weakLPNonOutwardModel.logitProb 1 n p))) := by
      convert weakLP_summable_abs_lambda_terms hp 1 using 1; ext n; ring
    have h0 := hsum.le_tsum 0 fun n _ ↦ by
      have hnn := mul_nonneg (weakLPWgt_pos n).le (mul_nonneg (weakLP_neg_w_deriv_nonneg hp 1 n)
        (weakLPNonOutwardModel.logitProb_nonneg 1 n p))
      linarith
    simpa [mul_neg, neg_mul] using h0
  have hlam_ge : 1 / (2 * (1 + p 1) ^ 3) ≤ -weakLPNonOutwardModel.lambdaDiag p 1 :=
    hlam0_ge.trans hlam_ge_lam0
  have hT0 : weakLPWgt 0 * ((-deriv (weakLPNonOutwardModel.w 1 0) (p 1)) *
      weakLPNonOutwardModel.logitProb 1 0 p ^ 2) * p 1 ≤
      -weakLPNonOutwardModel.lambdaDiag p 1 := by
    have hprob0_le : weakLPNonOutwardModel.logitProb 1 0 p * p 1 ≤ 1 := by
      have hden1 : 1 ≤ weakLPNonOutwardModel.denom 0 p := by
        rw [weakLP_denom_zero hp1]
        linarith [Real.exp_pos (-p 0), show (0 : ℝ) ≤ 1 / (1 + p 1) ^ 2 by positivity]
      have hle : weakLPNonOutwardModel.logitProb 1 0 p ≤ 1 / (1 + p 1) ^ 2 := by
        rw [weakLP_logitProb_zero_1 hp1]
        exact div_le_self (by positivity) (by rwa [← weakLP_denom_zero hp1])
      calc weakLPNonOutwardModel.logitProb 1 0 p * p 1
          ≤ (1 / (1 + p 1) ^ 2) * p 1 := mul_le_mul_of_nonneg_right hle hp1.le
        _ ≤ 1 := by rw [one_div_mul_eq_div, div_le_one (sq_pos_of_pos (by linarith))]; nlinarith
    have hnn := mul_nonneg (weakLPWgt_pos 0).le (mul_nonneg (weakLP_neg_w_deriv_nonneg hp 1 0)
      (weakLPNonOutwardModel.logitProb_nonneg 1 0 p))
    calc weakLPWgt 0 * ((-deriv (weakLPNonOutwardModel.w 1 0) (p 1)) *
            weakLPNonOutwardModel.logitProb 1 0 p ^ 2) * p 1
        = (weakLPWgt 0 * ((-deriv (weakLPNonOutwardModel.w 1 0) (p 1)) *
            weakLPNonOutwardModel.logitProb 1 0 p)) *
          (weakLPNonOutwardModel.logitProb 1 0 p * p 1) := by ring
      _ ≤ weakLPWgt 0 * ((-deriv (weakLPNonOutwardModel.w 1 0) (p 1)) *
            weakLPNonOutwardModel.logitProb 1 0 p) := mul_le_of_le_one_right hnn hprob0_le
      _ ≤ -weakLPNonOutwardModel.lambdaDiag p 1 := hlam_ge_lam0
  have hTk_bound : ∀ k : ℕ,
      weakLPWgt (k + 1) * ((-deriv (weakLPNonOutwardModel.w 1 (k + 1)) (p 1)) *
        weakLPNonOutwardModel.logitProb 1 (k + 1) p ^ 2) * p 1 ≤
      (2056 / (1 + p 1) ^ 3) * (2 : ℝ)⁻¹ ^ (k + 3) := fun k ↦ by
    rw [weakLP_w_deriv 1 (k + 1) hp1]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, neg_neg, one_mul]
    by_cases hcase : p 1 ≤ 40 * weakLPR (k + 1)
    · have hpow4 : (1 + p 1) ^ 4 ≤ (1 + 40 * weakLPR (k + 1)) ^ 4 :=
        pow_le_pow_left₀ (by linarith) (by linarith) 4
      have hpow5 : (1 + 40 * weakLPR (k + 1)) ^ 5 =
          (1 + 40 * weakLPR (k + 1)) * (1 + 40 * weakLPR (k + 1)) ^ 4 := by ring
      have hprob1 : weakLPNonOutwardModel.logitProb 1 (k + 1) p ^ 2 ≤ 1 :=
        pow_le_one₀ (weakLPNonOutwardModel.logitProb_nonneg 1 (k + 1) p)
          (weakLPNonOutwardModel.logitProb_le_one 1 (k + 1) p)
      have hwgt_le : weakLPWgt (k + 1) * (40 * weakLPR (k + 1)) ≤
          (2 : ℝ)⁻¹ ^ (k + 3) / (1 + p 1) ^ 4 := by
        rw [weakLPWgt_succ, weakLPF_apply, hpow5]
        have hr_pos : 0 < 1 + 40 * weakLPR (k + 1) := by positivity [weakLPR_pos (k + 1)]
        have h2pos : (0 : ℝ) < (2 : ℝ) ^ (k + 3) := by positivity
        calc 1 / ((2 : ℝ) ^ (k + 3) *
                ((1 + 40 * weakLPR (k + 1)) * (1 + 40 * weakLPR (k + 1)) ^ 4)) *
              (40 * weakLPR (k + 1))
            ≤ 1 / ((2 : ℝ) ^ (k + 3) *
                ((1 + 40 * weakLPR (k + 1)) * (1 + 40 * weakLPR (k + 1)) ^ 4)) *
              (1 + 40 * weakLPR (k + 1)) :=
                mul_le_mul_of_nonneg_left (by linarith) (by positivity [weakLPR_pos (k + 1)])
          _ = (2 : ℝ)⁻¹ ^ (k + 3) / (1 + 40 * weakLPR (k + 1)) ^ 4 := by
                rw [inv_pow]; field_simp [h2pos.ne', hr_pos.ne']
          _ ≤ (2 : ℝ)⁻¹ ^ (k + 3) / (1 + p 1) ^ 4 :=
                div_le_div_of_nonneg_left (by positivity) (by positivity) hpow4
      have hpow34 : (1 + p 1) ^ 3 ≤ (1 + p 1) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
      calc weakLPWgt (k + 1) * weakLPNonOutwardModel.logitProb 1 (k + 1) p ^ 2 * p 1
          ≤ weakLPWgt (k + 1) * 1 * (40 * weakLPR (k + 1)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hprob1 (weakLPWgt_pos _).le)
              hcase hp1.le (by positivity [weakLPWgt_pos (k + 1)])
        _ = weakLPWgt (k + 1) * (40 * weakLPR (k + 1)) := by ring
        _ ≤ (2 : ℝ)⁻¹ ^ (k + 3) / (1 + p 1) ^ 4 := hwgt_le
        _ ≤ (2 : ℝ)⁻¹ ^ (k + 3) / (1 + p 1) ^ 3 :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hpow34
        _ = (1 / (1 + p 1) ^ 3) * (2 : ℝ)⁻¹ ^ (k + 3) := by ring
        _ ≤ (2056 / (1 + p 1) ^ 3) * (2 : ℝ)⁻¹ ^ (k + 3) := by gcongr; norm_num
    · have hlt : 40 * weakLPR (k + 1) < p 1 := not_le.mp hcase
      have hB : weakLPB (k + 1) - p 1 ≤ -(p 1) / 2 := by rw [weakLPB_apply]; linarith
      have hden : 1 ≤ weakLPNonOutwardModel.denom (k + 1) p := by
        rw [weakLP_denom_succ]
        linarith [show (0 : ℝ) ≤ Real.exp (-weakLPAlpha (k + 1) * p 0) / weakLPR (k + 1) by
          positivity [weakLPR_pos (k + 1)], Real.exp_pos (weakLPB (k + 1) - p 1)]
      have hprob1 : weakLPNonOutwardModel.logitProb 1 (k + 1) p ≤ Real.exp (-(p 1) / 2) := by
        rw [weakLP_logitProb_succ_1]
        exact (div_le_self (Real.exp_pos _).le hden).trans (Real.exp_le_exp.mpr hB)
      have hsq : weakLPNonOutwardModel.logitProb 1 (k + 1) p ^ 2 ≤ Real.exp (-(p 1)) := by
        calc weakLPNonOutwardModel.logitProb 1 (k + 1) p ^ 2
            ≤ (Real.exp (-(p 1) / 2)) ^ 2 :=
              pow_le_pow_left₀ (weakLPNonOutwardModel.logitProb_nonneg _ _ _) hprob1 2
          _ = Real.exp (-(p 1)) := by rw [← Real.exp_nat_mul]; congr 1; ring
      have h4 : Real.exp (-(p 1)) ≤ 256 / (p 1) ^ 4 := by
        have hfac : (Nat.factorial 4 : ℝ) = 24 := by norm_num
        have hexp4 := Real.pow_div_factorial_le_exp (x := p 1) hp1.le 4
        rw [hfac] at hexp4; rw [Real.exp_neg, inv_eq_one_div]
        calc (1 : ℝ) / Real.exp (p 1) ≤ 1 / ((p 1) ^ 4 / 24) :=
              div_le_div_of_nonneg_left zero_le_one (by positivity) hexp4
          _ = 24 / (p 1) ^ 4 := one_div_div _ _
          _ ≤ 256 / (p 1) ^ 4 := div_le_div_of_nonneg_right (by norm_num) (pow_nonneg hp1.le 4)
      have h13 : (1 + p 1) ^ 3 * (p 1 * Real.exp (-(p 1))) ≤ 2056 := by
        have hpoly : (1 + p 1) ^ 3 ≤ 8 + 8 * p 1 ^ 3 := by
          have : 0 ≤ (1 - p 1) ^ 2 * (1 + p 1) := mul_nonneg (sq_nonneg _) (by linarith)
          nlinarith [sq_nonneg (p 1)]
        have hp1e : p 1 * Real.exp (-(p 1)) ≤ 1 := x_mul_exp_neg_le_one (p 1)
        have hp4e : p 1 ^ 4 * Real.exp (-(p 1)) ≤ 256 := by
          calc p 1 ^ 4 * Real.exp (-(p 1)) ≤ p 1 ^ 4 * (256 / p 1 ^ 4) :=
                mul_le_mul_of_nonneg_left h4 (pow_nonneg hp1.le 4)
            _ = 256 := by field_simp [hp1.ne']
        calc (1 + p 1) ^ 3 * (p 1 * Real.exp (-(p 1)))
            ≤ (8 + 8 * p 1 ^ 3) * (p 1 * Real.exp (-(p 1))) :=
              mul_le_mul_of_nonneg_right hpoly (mul_nonneg hp1.le (Real.exp_pos _).le)
          _ = 8 * (p 1 * Real.exp (-(p 1))) + 8 * (p 1 ^ 4 * Real.exp (-(p 1))) := by ring
          _ ≤ 8 * 1 + 8 * 256 := by linarith
          _ = 2056 := by norm_num
      have hwgt_le : weakLPWgt (k + 1) ≤ (2 : ℝ)⁻¹ ^ (k + 3) := by
        rw [weakLPWgt_succ]; exact weakLPF_le_inv_two_pow (k + 1)
      have hprod_le : weakLPNonOutwardModel.logitProb 1 (k + 1) p ^ 2 * p 1 ≤
          2056 / (1 + p 1) ^ 3 := by
        rw [le_div_iff₀ (by positivity)]
        calc (weakLPNonOutwardModel.logitProb 1 (k + 1) p ^ 2 * p 1) * (1 + p 1) ^ 3
            ≤ (Real.exp (-(p 1)) * p 1) * (1 + p 1) ^ 3 :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsq hp1.le) (by positivity)
          _ = (1 + p 1) ^ 3 * (p 1 * Real.exp (-(p 1))) := by ring
          _ ≤ 2056 := h13
      calc weakLPWgt (k + 1) * weakLPNonOutwardModel.logitProb 1 (k + 1) p ^ 2 * p 1
          = weakLPWgt (k + 1) * (weakLPNonOutwardModel.logitProb 1 (k + 1) p ^ 2 * p 1) := by ring
        _ ≤ (2 : ℝ)⁻¹ ^ (k + 3) * (2056 / (1 + p 1) ^ 3) :=
            mul_le_mul hwgt_le hprod_le (mul_nonneg (sq_nonneg _) hp1.le) (by positivity)
        _ = (2056 / (1 + p 1) ^ 3) * (2 : ℝ)⁻¹ ^ (k + 3) := by ring
  have hts_gam : Summable (fun n ↦ weakLPWgt n * ((-deriv (weakLPNonOutwardModel.w 1 n) (p 1)) *
      weakLPNonOutwardModel.logitProb 1 n p ^ 2) * p 1) :=
    (weakLP_summable_neg_gamma_terms hp 1).mul_right (p 1)
  have hts_succ := (summable_nat_add_iff 1).mpr hts_gam
  have hts_geom : Summable (fun k : ℕ ↦ (2056 / (1 + p 1) ^ 3) * (2 : ℝ)⁻¹ ^ (k + 3)) :=
    hasSum_inv_two_pow_add_three.summable.mul_left _
  have hsucc_le :
      ∑' k : ℕ, weakLPWgt (k + 1) * ((-deriv (weakLPNonOutwardModel.w 1 (k + 1)) (p 1)) *
        weakLPNonOutwardModel.logitProb 1 (k + 1) p ^ 2) * p 1 ≤
      (2056 / (1 + p 1) ^ 3) * (1 / 4) := by
    calc ∑' k : ℕ, weakLPWgt (k + 1) * ((-deriv (weakLPNonOutwardModel.w 1 (k + 1)) (p 1)) *
            weakLPNonOutwardModel.logitProb 1 (k + 1) p ^ 2) * p 1
        ≤ ∑' k : ℕ, (2056 / (1 + p 1) ^ 3) * (2 : ℝ)⁻¹ ^ (k + 3) :=
          hts_succ.tsum_le_tsum hTk_bound hts_geom
      _ = (2056 / (1 + p 1) ^ 3) * (1 / 4) := by
          rw [tsum_mul_left, hasSum_inv_two_pow_add_three.tsum_eq]
  have htail_lam : (2056 / (1 + p 1) ^ 3) * (1 / 4) ≤
      1028 * (-weakLPNonOutwardModel.lambdaDiag p 1) := by
    calc (2056 / (1 + p 1) ^ 3) * (1 / 4)
        = 1028 * (1 / (2 * (1 + p 1) ^ 3)) := by field_simp [(by linarith : 1 + p 1 ≠ 0)]; ring
      _ ≤ 1028 * (-weakLPNonOutwardModel.lambdaDiag p 1) :=
          mul_le_mul_of_nonneg_left hlam_ge (by norm_num)
  have heq_gam : -weakLPNonOutwardModel.gammaMat p 1 1 * p 1 =
      ∑' n : ℕ, weakLPWgt n * ((-deriv (weakLPNonOutwardModel.w 1 n) (p 1)) *
        weakLPNonOutwardModel.logitProb 1 n p ^ 2) * p 1 := by
    rw [weakLP_gammaMat_diag p 1, ← tsum_neg, ← tsum_mul_right]
    refine tsum_congr fun n ↦ by ring
  rw [heq_gam, tsum_split_zero hts_gam]; linarith

/-- `weakLPNonOutwardModel` satisfies `HasBoundedOmegaProducts 1029`. -/
lemma weakLPNonOutwardModel_hasBoundedOmegaProducts :
    weakLPNonOutwardModel.HasBoundedOmegaProducts 1029 := by
  rw [MixedLogitModel.hasBoundedOmegaProducts_def]
  refine ⟨by norm_num, fun p hp ↦ ?_⟩
  rw [pi_norm_le_iff_of_nonneg (by norm_num)]
  intro k
  have hlam := weakLP_lambdaDiag_ne_zero hp
  have hcost : weakLPNonOutwardModel.cost = 0 := weakLP_cost
  have hrow :
      (Matrix.mulVec (weakLPNonOutwardModel.omegaMat p) (p - weakLPNonOutwardModel.cost)) k =
        weakLPNonOutwardModel.omegaMat p k k * p k := by
    rw [Matrix.mulVec, dotProduct]
    simp only [hcost, sub_zero]
    rw [Finset.sum_eq_single k (fun j _ hjk ↦ ?_) (fun hk ↦ absurd (Finset.mem_univ k) hk)]
    have hne : weakLPNonOutwardModel.firm j ≠ weakLPNonOutwardModel.firm k := by
      simpa [weakLP_firm] using hjk
    rw [weakLPNonOutwardModel.omegaMat_apply_of_ne hlam hne, zero_mul]
  rw [hrow, Real.norm_eq_abs]
  rcases fin2_cases k with rfl | rfl
  · exact (weakLP_omegaMat_row0_mul_p0 hp).trans (by norm_num)
  · exact weakLP_omegaMat_row1_mul_p1 hp

/-- `weakLPNonOutwardModel` satisfies the original normwise `HasWeakLPBound (1 / 2)`. -/
lemma weakLPNonOutwardModel_hasWeakLPBound :
    weakLPNonOutwardModel.HasWeakLPBound (1 / 2) := by
  rw [MixedLogitModel.hasWeakLPBound_def]
  refine ⟨weakLP_ςStar, by norm_num, by norm_num, fun ε hε ↦ ?_⟩
  refine ⟨max 2 (1 / ε), lt_of_lt_of_le zero_lt_two (le_max_left _ _), fun p hp hRp ↦ ?_⟩
  have hp0 : 0 < p 0 := (weakLP_mem_priceDomain_iff.mp hp) 0
  have hp1 : 0 < p 1 := (weakLP_mem_priceDomain_iff.mp hp) 1
  have hnorm2 : 2 ≤ ‖p‖ := (le_max_left _ _).trans hRp
  have hnorm_eps : 1 ≤ ε * ‖p‖ := by
    have h1 : 1 / ε ≤ ‖p‖ := (le_max_right _ _).trans hRp
    rw [div_le_iff₀ hε] at h1; linarith
  have hlam := weakLP_lambdaDiag_ne_zero hp
  rw [weakLPNonOutwardModel.inv_lambdaMat_eq_diagonal hlam,
    pi_norm_le_iff_of_nonneg (by positivity)]
  intro k
  rw [Matrix.mulVec_diagonal, MixedLogitModel.choiceProbVec_apply, Real.norm_eq_abs, abs_mul,
    abs_inv, abs_of_nonneg (weakLPNonOutwardModel.choiceProb_nonneg k p),
    inv_mul_le_iff₀ (abs_pos.mpr (hlam k)), mul_comm (|weakLPNonOutwardModel.lambdaDiag p k|)]
  have hsumm_P : Summable (fun n : ℕ ↦ weakLPWgt n * weakLPNonOutwardModel.logitProb k n p) :=
    weakLPWgt_hasSum.summable.of_nonneg_of_le
      (fun n ↦ mul_nonneg (weakLPWgt_pos n).le (weakLPNonOutwardModel.logitProb_nonneg k n p))
      (fun n ↦ mul_le_of_le_one_right (weakLPWgt_pos n).le
        (weakLPNonOutwardModel.logitProb_le_one k n p))
  rcases fin2_cases k with rfl | rfl
  · have hlam0_ge0 : weakLPWgt 0 * weakLPNonOutwardModel.logitProb 0 0 p ≤
        |weakLPNonOutwardModel.lambdaDiag p 0| := by
      rw [weakLP_abs_lambdaDiag_eq hp 0]
      have h0 := (weakLP_summable_abs_lambda_terms hp 0).le_tsum 0 fun n _ ↦
        mul_nonneg (weakLPWgt_pos n).le (mul_nonneg (weakLP_neg_w_deriv_nonneg hp 0 n)
          (weakLPNonOutwardModel.logitProb_nonneg 0 n p))
      rw [weakLP_w_deriv 0 0 hp0] at h0; simpa using h0
    have hP0_0 : weakLPWgt 0 * weakLPNonOutwardModel.logitProb 0 0 p ≤
        (1 / 2 * ‖p‖) * (weakLPWgt 0 * ((-deriv (weakLPNonOutwardModel.w 0 0) (p 0)) *
          weakLPNonOutwardModel.logitProb 0 0 p)) := by
      rw [weakLP_w_deriv 0 0 hp0]; simp only [↓reduceIte, neg_neg, one_mul]
      calc weakLPWgt 0 * weakLPNonOutwardModel.logitProb 0 0 p
          = 1 * (weakLPWgt 0 * weakLPNonOutwardModel.logitProb 0 0 p) := (one_mul _).symm
        _ ≤ (1 / 2 * ‖p‖) * (weakLPWgt 0 * weakLPNonOutwardModel.logitProb 0 0 p) :=
            mul_le_mul_of_nonneg_right (by linarith)
              (mul_nonneg (weakLPWgt_pos 0).le (weakLPNonOutwardModel.logitProb_nonneg 0 0 p))
    have hsplit : ∀ k : ℕ, weakLPWgt (k + 1) * weakLPNonOutwardModel.logitProb 0 (k + 1) p =
        (if 8 * weakLPR (k + 1) ≤ ‖p‖ then
          weakLPWgt (k + 1) * weakLPNonOutwardModel.logitProb 0 (k + 1) p else 0) +
        (if 8 * weakLPR (k + 1) ≤ ‖p‖ then 0 else
          weakLPWgt (k + 1) * weakLPNonOutwardModel.logitProb 0 (k + 1) p) := fun k ↦ by
      split_ifs <;> ring
    have hs_in : Summable (fun k : ℕ ↦ if 8 * weakLPR (k + 1) ≤ ‖p‖ then
        weakLPWgt (k + 1) * weakLPNonOutwardModel.logitProb 0 (k + 1) p else 0) :=
      summable_ite_left ((summable_nat_add_iff 1).mpr hsumm_P)
        (fun k ↦ mul_nonneg (weakLPWgt_pos _).le (weakLPNonOutwardModel.logitProb_nonneg _ _ _)) _
    have hs_out : Summable (fun k : ℕ ↦ if 8 * weakLPR (k + 1) ≤ ‖p‖ then 0 else
        weakLPWgt (k + 1) * weakLPNonOutwardModel.logitProb 0 (k + 1) p) :=
      summable_ite_right ((summable_nat_add_iff 1).mpr hsumm_P)
        (fun k ↦ mul_nonneg (weakLPWgt_pos _).le (weakLPNonOutwardModel.logitProb_nonneg _ _ _)) _
    have hin_le : (weakLPWgt 0 * weakLPNonOutwardModel.logitProb 0 0 p +
        ∑' k : ℕ, if 8 * weakLPR (k + 1) ≤ ‖p‖ then
          weakLPWgt (k + 1) * weakLPNonOutwardModel.logitProb 0 (k + 1) p else 0) ≤
        (1 / 2 * ‖p‖) * |weakLPNonOutwardModel.lambdaDiag p 0| := by
      have hlam_split : (1 / 2 * ‖p‖) * |weakLPNonOutwardModel.lambdaDiag p 0| =
          (1 / 2 * ‖p‖) * (weakLPWgt 0 * ((-deriv (weakLPNonOutwardModel.w 0 0) (p 0)) *
            weakLPNonOutwardModel.logitProb 0 0 p)) +
          ∑' k : ℕ, (1 / 2 * ‖p‖) * (weakLPWgt (k + 1) *
            ((-deriv (weakLPNonOutwardModel.w 0 (k + 1)) (p 0)) *
              weakLPNonOutwardModel.logitProb 0 (k + 1) p)) := by
        rw [weakLP_abs_lambdaDiag_eq hp 0, tsum_split_zero (weakLP_summable_abs_lambda_terms hp 0),
          mul_add, tsum_mul_left]
      rw [hlam_split]
      refine add_le_add hP0_0 (hs_in.tsum_le_tsum (fun k ↦ ?_)
        (((summable_nat_add_iff 1).mpr (weakLP_summable_abs_lambda_terms hp 0)).mul_left _))
      rw [weakLP_w_deriv 0 (k + 1) hp0]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, neg_neg]
      split_ifs with h8
      · have halpha_inv : 1 ≤ (1 / 2 * ‖p‖) * weakLPAlpha (k + 1) := by
          rw [weakLPAlpha_apply]
          calc 1 = (1 / 2 * (8 * weakLPR (k + 1))) * (1 / (4 * weakLPR (k + 1))) := by
                field_simp [(weakLPR_pos (k + 1)).ne']; ring
            _ ≤ (1 / 2 * ‖p‖) * (1 / (4 * weakLPR (k + 1))) :=
                mul_le_mul_of_nonneg_right (by linarith) (by positivity [weakLPR_pos (k + 1)])
        calc weakLPWgt (k + 1) * weakLPNonOutwardModel.logitProb 0 (k + 1) p
            ≤ ((1 / 2 * ‖p‖) * weakLPAlpha (k + 1)) *
              (weakLPWgt (k + 1) * weakLPNonOutwardModel.logitProb 0 (k + 1) p) :=
              le_mul_of_one_le_left (mul_nonneg (weakLPWgt_pos _).le
                (weakLPNonOutwardModel.logitProb_nonneg _ _ _)) halpha_inv
          _ = (1 / 2 * ‖p‖) * (weakLPWgt (k + 1) *
              (weakLPAlpha (k + 1) * weakLPNonOutwardModel.logitProb 0 (k + 1) p)) := by ring
      · positivity [weakLPWgt_pos (k + 1), weakLPAlpha_pos (k + 1),
          weakLPNonOutwardModel.logitProb_nonneg 0 (k + 1) p]
    have hout_le : (∑' k : ℕ, if 8 * weakLPR (k + 1) ≤ ‖p‖ then 0 else
        weakLPWgt (k + 1) * weakLPNonOutwardModel.logitProb 0 (k + 1) p) ≤
        (ε * ‖p‖) * |weakLPNonOutwardModel.lambdaDiag p 0| := by
      have hp0_le_norm : p 0 ≤ ‖p‖ := by
        simpa [Real.norm_eq_abs, abs_of_pos hp0] using norm_le_pi_norm p 0
      have hp1_le_norm : p 1 ≤ ‖p‖ := by
        simpa [Real.norm_eq_abs, abs_of_pos hp1] using norm_le_pi_norm p 1
      have hterm_out : ∀ k : ℕ,
          (if 8 * weakLPR (k + 1) ≤ ‖p‖ then 0 else
            weakLPWgt (k + 1) * weakLPNonOutwardModel.logitProb 0 (k + 1) p) ≤
          weakLPF (k + 1) * (4 * (weakLPWgt 0 * weakLPNonOutwardModel.logitProb 0 0 p)) :=
        fun k ↦ by
        split_ifs with h8
        · positivity [weakLPF_pos (k + 1), weakLPWgt_pos 0,
            weakLPNonOutwardModel.logitProb_nonneg 0 0 p]
        · have hlt : ‖p‖ < 8 * weakLPR (k + 1) := not_le.mp h8
          have hden0 : weakLPNonOutwardModel.denom 0 p ≤ 3 := by
            rw [weakLP_denom_zero hp1]
            have h1 : Real.exp (-p 0) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
            have h2 : 1 / (1 + p 1) ^ 2 ≤ 1 :=
              (div_le_one (sq_pos_of_pos (by linarith))).mpr (by nlinarith)
            linarith
          have hP00_ge : Real.exp (-p 0) / 3 ≤ weakLPNonOutwardModel.logitProb 0 0 p := by
            rw [weakLP_logitProb_zero_0 hp1, ← weakLP_denom_zero hp1]
            exact div_le_div_of_nonneg_left (Real.exp_pos _).le
              (weakLPNonOutwardModel.denom_pos 0 p) hden0
          have h4P00 : Real.exp (-8 * weakLPR (k + 1)) ≤
              4 * (weakLPWgt 0 * weakLPNonOutwardModel.logitProb 0 0 p) := by
            calc Real.exp (-8 * weakLPR (k + 1)) ≤ Real.exp (-p 0) :=
                  Real.exp_le_exp.mpr (by linarith)
              _ = 4 * ((3 / 4 : ℝ) * (Real.exp (-p 0) / 3)) := by ring
              _ ≤ 4 * (weakLPWgt 0 * weakLPNonOutwardModel.logitProb 0 0 p) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul weakLPWgt_zero_ge hP00_ge
                    (by positivity) (weakLPWgt_pos 0).le) (by norm_num)
          have hdenk :
              Real.exp (12 * weakLPR (k + 1)) ≤ weakLPNonOutwardModel.denom (k + 1) p := by
            rw [weakLP_denom_succ]
            have h12 : 12 * weakLPR (k + 1) ≤ weakLPB (k + 1) - p 1 := by
              rw [weakLPB_apply]; linarith
            calc Real.exp (12 * weakLPR (k + 1)) ≤ Real.exp (weakLPB (k + 1) - p 1) :=
                  Real.exp_le_exp.mpr h12
              _ ≤ 1 + Real.exp (-weakLPAlpha (k + 1) * p 0) / weakLPR (k + 1) +
                  Real.exp (weakLPB (k + 1) - p 1) :=
                  le_add_of_nonneg_left (by positivity [weakLPR_pos (k + 1)])
          have hnumk : Real.exp (-weakLPAlpha (k + 1) * p 0) / weakLPR (k + 1) ≤ 1 :=
            (div_le_one (weakLPR_pos (k + 1))).mpr ((Real.exp_le_one_iff.mpr
              (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (weakLPAlpha_pos _).le)
                hp0.le)).trans (weakLPR_ge_one (k + 1)))
          have hPk_le : weakLPNonOutwardModel.logitProb 0 (k + 1) p ≤
              Real.exp (-8 * weakLPR (k + 1)) := by
            rw [weakLP_logitProb_succ_0]
            calc (Real.exp (-weakLPAlpha (k + 1) * p 0) / weakLPR (k + 1)) /
                    weakLPNonOutwardModel.denom (k + 1) p
                ≤ 1 / Real.exp (12 * weakLPR (k + 1)) :=
                  div_le_div₀ zero_le_one hnumk (Real.exp_pos _) hdenk
              _ = Real.exp (-12 * weakLPR (k + 1)) := by rw [one_div, ← Real.exp_neg]; ring_nf
              _ ≤ Real.exp (-8 * weakLPR (k + 1)) :=
                  Real.exp_le_exp.mpr (by linarith [weakLPR_pos (k + 1)])
          rw [weakLPWgt_succ]
          exact mul_le_mul_of_nonneg_left (hPk_le.trans h4P00) (weakLPF_pos (k + 1)).le
      calc (∑' k : ℕ, if 8 * weakLPR (k + 1) ≤ ‖p‖ then 0 else
              weakLPWgt (k + 1) * weakLPNonOutwardModel.logitProb 0 (k + 1) p)
          ≤ ∑' k : ℕ, weakLPF (k + 1) *
              (4 * (weakLPWgt 0 * weakLPNonOutwardModel.logitProb 0 0 p)) :=
            hs_out.tsum_le_tsum hterm_out (summable_weakLPF_succ.mul_right _)
        _ = (∑' k : ℕ, weakLPF (k + 1)) *
              (4 * (weakLPWgt 0 * weakLPNonOutwardModel.logitProb 0 0 p)) := tsum_mul_right
        _ ≤ (1 / 4) * (4 * (weakLPWgt 0 * weakLPNonOutwardModel.logitProb 0 0 p)) :=
            mul_le_mul_of_nonneg_right tsum_weakLPF_succ_le (mul_nonneg (by norm_num)
              (mul_nonneg (weakLPWgt_pos 0).le (weakLPNonOutwardModel.logitProb_nonneg 0 0 p)))
        _ = weakLPWgt 0 * weakLPNonOutwardModel.logitProb 0 0 p := by ring
        _ ≤ |weakLPNonOutwardModel.lambdaDiag p 0| := hlam0_ge0
        _ ≤ (ε * ‖p‖) * |weakLPNonOutwardModel.lambdaDiag p 0| :=
            le_mul_of_one_le_left (abs_nonneg _) hnorm_eps
    rw [weakLP_choiceProb_eq 0 p, tsum_split_zero hsumm_P]
    have hsum_k : (∑' k : ℕ, weakLPWgt (k + 1) * weakLPNonOutwardModel.logitProb 0 (k + 1) p) =
        (∑' k : ℕ, if 8 * weakLPR (k + 1) ≤ ‖p‖ then
          weakLPWgt (k + 1) * weakLPNonOutwardModel.logitProb 0 (k + 1) p else 0) +
        (∑' k : ℕ, if 8 * weakLPR (k + 1) ≤ ‖p‖ then 0 else
          weakLPWgt (k + 1) * weakLPNonOutwardModel.logitProb 0 (k + 1) p) := by
      rw [← hs_in.tsum_add hs_out]; exact tsum_congr hsplit
    rw [hsum_k]; linarith
  · have hp1_le_norm : p 1 ≤ ‖p‖ := by
      simpa [Real.norm_eq_abs, abs_of_pos hp1] using norm_le_pi_norm p 1
    rw [weakLP_choiceProb_eq 1 p, weakLP_abs_lambdaDiag_eq hp 1, ← tsum_mul_left]
    refine hsumm_P.tsum_le_tsum (fun n ↦ ?_) ((weakLP_summable_abs_lambda_terms hp 1).mul_left _)
    rw [weakLP_w_deriv 1 n hp1]
    cases n with
    | zero =>
      simp only [↓reduceIte, Fin.reduceEq, neg_div, neg_neg]
      have hfactor : 1 ≤ (1 / 2 + ε) * ‖p‖ * (2 / (1 + p 1)) := by
        rw [mul_div_assoc', le_div_iff₀ (by linarith), one_mul]
        calc 1 + p 1 ≤ 1 + ‖p‖ := by linarith
          _ ≤ 2 * ε * ‖p‖ + ‖p‖ := by linarith
          _ = (1 / 2 + ε) * ‖p‖ * 2 := by ring
      calc weakLPWgt 0 * weakLPNonOutwardModel.logitProb 1 0 p
          ≤ ((1 / 2 + ε) * ‖p‖ * (2 / (1 + p 1))) *
            (weakLPWgt 0 * weakLPNonOutwardModel.logitProb 1 0 p) :=
            le_mul_of_one_le_left (mul_nonneg (weakLPWgt_pos 0).le
              (weakLPNonOutwardModel.logitProb_nonneg 1 0 p)) hfactor
        _ = (1 / 2 + ε) * ‖p‖ * (weakLPWgt 0 *
            (2 / (1 + p 1) * weakLPNonOutwardModel.logitProb 1 0 p)) := by ring
    | succ m =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, neg_neg, one_mul]
      exact le_mul_of_one_le_left (mul_nonneg (weakLPWgt_pos _).le
        (weakLPNonOutwardModel.logitProb_nonneg _ _ _)) (by nlinarith)

private lemma weakLP_ratio_le_tsum_ne {n : ℕ} (hn : 5 ≤ n) :
    let p : Fin 2 → ℝ := ![weakLPR n, 2 * weakLPB n]
    ∑' m : ℕ, (if m = n then 0 else weakLPWgt m *
        ((-deriv (weakLPNonOutwardModel.w 0 m) (p 0)) *
          weakLPNonOutwardModel.logitProb 0 m p)) ≤
      (1 / (4 * weakLPR n)) * (weakLPWgt n * weakLPNonOutwardModel.logitProb 0 n p) := by
  intro p
  have hp0 : p 0 = weakLPR n := rfl
  have hp1 : p 1 = 2 * weakLPB n := rfl
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  have hrpos : 0 < weakLPR (n' + 1) := weakLPR_pos (n' + 1)
  have hp_mem : p ∈ weakLPNonOutwardModel.priceDomain := by
    rw [weakLP_mem_priceDomain_iff]; intro j
    rcases fin2_cases j with rfl | rfl <;> [rw [hp0]; rw [hp1, weakLPB_apply]]
    · exact hrpos
    · positivity [hrpos]
  have hden_le : weakLPNonOutwardModel.denom (n' + 1) p ≤ 3 := by
    rw [weakLP_denom_succ, hp0, hp1]
    have h1 : Real.exp (-weakLPAlpha (n' + 1) * weakLPR (n' + 1)) / weakLPR (n' + 1) ≤ 1 :=
      (div_le_one hrpos).mpr ((Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (weakLPAlpha_pos _).le) hrpos.le)).trans (weakLPR_ge_one _))
    have h2 : Real.exp (weakLPB (n' + 1) - 2 * weakLPB (n' + 1)) ≤ 1 := by
      rw [Real.exp_le_one_iff, weakLPB_apply]; linarith
    linarith
  have hexp_14 : (3 / 4 : ℝ) ≤ Real.exp (-1 / 4) := by linarith [Real.add_one_le_exp (-1 / 4 : ℝ)]
  have hP0n_ge : 1 / (4 * weakLPR (n' + 1)) ≤ weakLPNonOutwardModel.logitProb 0 (n' + 1) p := by
    rw [weakLP_logitProb_succ_0, hp0]
    have hax : -weakLPAlpha (n' + 1) * weakLPR (n' + 1) = -1 / 4 := by
      rw [weakLPAlpha_apply]; field_simp [hrpos.ne']
    rw [hax]
    calc 1 / (4 * weakLPR (n' + 1)) = ((3 / 4 : ℝ) / weakLPR (n' + 1)) / 3 := by ring
      _ ≤ (Real.exp (-1 / 4) / weakLPR (n' + 1)) / weakLPNonOutwardModel.denom (n' + 1) p :=
          div_le_div₀ (by positivity) (div_le_div_of_nonneg_right hexp_14 hrpos.le)
            (weakLPNonOutwardModel.denom_pos (n' + 1) p) hden_le
  have hpow4_2n : (4 : ℝ) ^ (2 * (n' + 1) - 2) ≤ weakLPR (n' + 1) := by
    rw [weakLPR_apply]
    have hle : 2 * (n' + 1) - 2 ≤ (n' + 1) ^ 2 := by
      calc 2 * (n' + 1) - 2 ≤ 2 * (n' + 1) := Nat.sub_le _ _
        _ ≤ (n' + 1) * (n' + 1) := Nat.mul_le_mul_right _ (by omega)
        _ = (n' + 1) ^ 2 := (sq _).symm
    exact pow_le_pow_right₀ (by norm_num) hle
  have hterm_m_le : ∀ m : ℕ, m ≠ n' + 1 →
      weakLPNonOutwardModel.logitProb 0 m p ≤ Real.exp (-((4 : ℝ) ^ (2 * (n' + 1) - 2))) := by
    intro m hm
    rcases lt_trichotomy m (n' + 1) with hlt | heq | hgt
    · cases m with
      | zero =>
        have hden : 1 ≤ weakLPNonOutwardModel.denom 0 p := by
          rw [weakLP_denom_zero (by rw [hp1, weakLPB_apply]; positivity [hrpos])]
          linarith [Real.exp_pos (-p 0), show (0 : ℝ) ≤ 1 / (1 + p 1) ^ 2 by positivity]
        have hle : weakLPNonOutwardModel.logitProb 0 0 p ≤ Real.exp (-weakLPR (n' + 1)) := by
          rw [weakLP_logitProb_zero_0 (by rw [hp1, weakLPB_apply]; positivity [hrpos]),
            ← weakLP_denom_zero (by rw [hp1, weakLPB_apply]; positivity [hrpos]), hp0]
          exact div_le_self (Real.exp_pos _).le hden
        exact hle.trans (Real.exp_le_exp.mpr (by linarith [hpow4_2n]))
      | succ m' =>
        have hden : 1 ≤ weakLPNonOutwardModel.denom (m' + 1) p := by
          rw [weakLP_denom_succ]
          linarith [show (0 : ℝ) ≤ Real.exp (-weakLPAlpha (m' + 1) * p 0) / weakLPR (m' + 1) by
            positivity [weakLPR_pos (m' + 1)], Real.exp_pos (weakLPB (m' + 1) - p 1)]
        have hle : weakLPNonOutwardModel.logitProb 0 (m' + 1) p ≤
            Real.exp (-weakLPAlpha (m' + 1) * weakLPR (n' + 1)) := by
          rw [weakLP_logitProb_succ_0, hp0]
          exact (div_le_self (by positivity [weakLPR_pos (m' + 1)]) hden).trans
            (div_le_self (Real.exp_pos _).le (weakLPR_ge_one _))
        have hm_le : m' + 1 ≤ n' := by omega
        have hdiv_ge : (4 : ℝ) ^ (2 * (n' + 1) - 2) ≤ weakLPAlpha (m' + 1) * weakLPR (n' + 1) := by
          rw [weakLPAlpha_apply, weakLPR_apply, weakLPR_apply]
          have h4_le : (4 : ℝ) ^ ((m' + 1) ^ 2) ≤ (4 : ℝ) ^ (n' ^ 2) :=
            pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_left hm_le 2)
          have hexp_eq : (n' + 1) ^ 2 = n' ^ 2 + ((2 * (n' + 1) - 2) + 1) := by
            have : (n' + 1) ^ 2 = n' ^ 2 + 2 * n' + 1 := by ring
            omega
          rw [hexp_eq, pow_add, pow_add, pow_one]
          have h4pos : (0 : ℝ) < (4 : ℝ) ^ ((m' + 1) ^ 2) := by positivity
          calc (4 : ℝ) ^ (2 * (n' + 1) - 2)
              = (1 / (4 * (4 : ℝ) ^ (n' ^ 2))) *
                  ((4 : ℝ) ^ (n' ^ 2) * ((4 : ℝ) ^ (2 * (n' + 1) - 2) * 4)) := by
                field_simp [(by positivity : (4 : ℝ) ^ (n' ^ 2) ≠ 0)]
            _ ≤ (1 / (4 * (4 : ℝ) ^ ((m' + 1) ^ 2))) *
                  ((4 : ℝ) ^ (n' ^ 2) * ((4 : ℝ) ^ (2 * (n' + 1) - 2) * 4)) := by gcongr
        exact hle.trans (Real.exp_le_exp.mpr (by linarith))
    · exact absurd heq hm
    · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      have hden : Real.exp (10 * weakLPR (m' + 1)) ≤ weakLPNonOutwardModel.denom (m' + 1) p := by
        rw [weakLP_denom_succ, hp1]
        have hRm_ge : 4 * weakLPR (n' + 1) ≤ weakLPR (m' + 1) := by
          rw [weakLPR_apply, weakLPR_apply]
          have h1 : (n' + 1) ^ 2 + 1 ≤ (m' + 1) ^ 2 := by nlinarith
          calc 4 * (4 : ℝ) ^ (n' + 1) ^ 2 = (4 : ℝ) ^ ((n' + 1) ^ 2 + 1) := by rw [pow_succ']; ring
            _ ≤ (4 : ℝ) ^ (m' + 1) ^ 2 := pow_le_pow_right₀ (by norm_num) h1
        have h10 : 10 * weakLPR (m' + 1) ≤ weakLPB (m' + 1) - 2 * weakLPB (n' + 1) := by
          rw [weakLPB_apply, weakLPB_apply]; linarith
        calc Real.exp (10 * weakLPR (m' + 1))
            ≤ Real.exp (weakLPB (m' + 1) - 2 * weakLPB (n' + 1)) := Real.exp_le_exp.mpr h10
          _ ≤ 1 + Real.exp (-weakLPAlpha (m' + 1) * p 0) / weakLPR (m' + 1) +
              Real.exp (weakLPB (m' + 1) - 2 * weakLPB (n' + 1)) :=
              le_add_of_nonneg_left (by positivity [weakLPR_pos (m' + 1)])
      have hnum : Real.exp (-weakLPAlpha (m' + 1) * p 0) / weakLPR (m' + 1) ≤ 1 :=
        (div_le_one (weakLPR_pos (m' + 1))).mpr ((Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (weakLPAlpha_pos _).le)
            (by rw [hp0]; exact hrpos.le))).trans (weakLPR_ge_one _))
      have hRm_ge' : weakLPR (n' + 1) ≤ weakLPR (m' + 1) := by
        rw [weakLPR_apply, weakLPR_apply]
        exact pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_left hgt.le 2)
      calc weakLPNonOutwardModel.logitProb 0 (m' + 1) p
          = (Real.exp (-weakLPAlpha (m' + 1) * p 0) / weakLPR (m' + 1)) /
              weakLPNonOutwardModel.denom (m' + 1) p := weakLP_logitProb_succ_0 p
        _ ≤ 1 / Real.exp (10 * weakLPR (m' + 1)) :=
            div_le_div₀ zero_le_one hnum (Real.exp_pos _) hden
        _ = Real.exp (-10 * weakLPR (m' + 1)) := by rw [one_div, ← Real.exp_neg]; ring_nf
        _ ≤ Real.exp (-((4 : ℝ) ^ (2 * (n' + 1) - 2))) :=
            Real.exp_le_exp.mpr (by linarith [hpow4_2n, hRm_ge'])
  have hsum_wgt1 : ∑' m : ℕ, weakLPWgt m = 1 := weakLPWgt_hasSum.tsum_eq
  have hne_summ : Summable (fun m : ℕ ↦ if m = n' + 1 then 0 else weakLPWgt m *
      ((-deriv (weakLPNonOutwardModel.w 0 m) (p 0)) * weakLPNonOutwardModel.logitProb 0 m p)) :=
    summable_ite_right (weakLP_summable_abs_lambda_terms hp_mem 0)
      (fun m ↦ mul_nonneg (weakLPWgt_pos m).le (mul_nonneg (weakLP_neg_w_deriv_nonneg hp_mem 0 m)
        (weakLPNonOutwardModel.logitProb_nonneg 0 m p))) _
  have hsum_bound : ∑' m : ℕ, (if m = n' + 1 then 0 else weakLPWgt m *
        ((-deriv (weakLPNonOutwardModel.w 0 m) (p 0)) *
          weakLPNonOutwardModel.logitProb 0 m p)) ≤ Real.exp (-((4 : ℝ) ^ (2 * (n' + 1) - 2))) := by
    calc ∑' m : ℕ, (if m = n' + 1 then 0 else weakLPWgt m *
            ((-deriv (weakLPNonOutwardModel.w 0 m) (p 0)) *
              weakLPNonOutwardModel.logitProb 0 m p))
        ≤ ∑' m : ℕ, weakLPWgt m * Real.exp (-((4 : ℝ) ^ (2 * (n' + 1) - 2))) := by
          refine hne_summ.tsum_le_tsum (fun m ↦ ?_) (weakLPWgt_hasSum.summable.mul_right _)
          split_ifs with hm
          · exact mul_nonneg (weakLPWgt_pos m).le (Real.exp_pos _).le
          · have hwder : -deriv (weakLPNonOutwardModel.w 0 m) (p 0) ≤ 1 := by
              rw [weakLP_w_deriv 0 m (by rw [hp0]; exact hrpos)]
              cases m with
              | zero => norm_num
              | succ k =>
                simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, neg_neg]
                rw [weakLPAlpha_apply]
                exact (div_le_one (by positivity [weakLPR_pos (k + 1)])).mpr
                  (by linarith [weakLPR_ge_one (k + 1)])
            calc weakLPWgt m * ((-deriv (weakLPNonOutwardModel.w 0 m) (p 0)) *
                    weakLPNonOutwardModel.logitProb 0 m p)
                ≤ weakLPWgt m * (1 * Real.exp (-((4 : ℝ) ^ (2 * (n' + 1) - 2)))) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul hwder (hterm_m_le m hm)
                    (weakLPNonOutwardModel.logitProb_nonneg 0 m p) zero_le_one) (weakLPWgt_pos m).le
              _ = weakLPWgt m * Real.exp (-((4 : ℝ) ^ (2 * (n' + 1) - 2))) := by ring
      _ = (∑' m : ℕ, weakLPWgt m) * Real.exp (-((4 : ℝ) ^ (2 * (n' + 1) - 2))) := tsum_mul_right
      _ = Real.exp (-((4 : ℝ) ^ (2 * (n' + 1) - 2))) := by rw [hsum_wgt1, one_mul]
  have h2_pow_le_exp :
      (2 : ℝ) ^ (4 ^ (2 * (n' + 1) - 2)) ≤ Real.exp ((4 : ℝ) ^ (2 * (n' + 1) - 2)) := by
    calc (2 : ℝ) ^ (4 ^ (2 * (n' + 1) - 2))
        ≤ (Real.exp 1) ^ (4 ^ (2 * (n' + 1) - 2)) :=
          pow_le_pow_left₀ zero_le_two (by linarith [Real.add_one_le_exp (1 : ℝ)]) _
      _ = Real.exp ((4 : ℝ) ^ (2 * (n' + 1) - 2)) := by rw [← Real.exp_nat_mul]; push_cast; simp
  have hden_n_le : 16 * (weakLPR (n' + 1)) ^ 2 * (weakLPWgt (n' + 1))⁻¹ ≤
      (2 : ℝ) ^ (n' + 1 + 38 + 14 * (n' + 1) ^ 2) := by
    rw [weakLPWgt_succ, weakLPF_apply, one_div, inv_inv]
    have h41 : 1 + 40 * weakLPR (n' + 1) ≤ 41 * weakLPR (n' + 1) := by
      linarith [weakLPR_ge_one (n' + 1)]
    have hR7 : (weakLPR (n' + 1)) ^ 7 = (2 : ℝ) ^ (14 * (n' + 1) ^ 2) := by
      rw [weakLPR_apply, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul]; congr 1; ring
    have h41_27 : (16 : ℝ) * 41 ^ 5 ≤ 2 ^ 4 * 2 ^ 27 := by norm_num
    calc 16 * (weakLPR (n' + 1)) ^ 2 *
            ((2 : ℝ) ^ (n' + 1 + 2) * (1 + 40 * weakLPR (n' + 1)) ^ 5)
        ≤ 16 * (weakLPR (n' + 1)) ^ 2 *
            ((2 : ℝ) ^ (n' + 1 + 2) * (41 * weakLPR (n' + 1)) ^ 5) := by gcongr
      _ = 16 * 41 ^ 5 * (2 : ℝ) ^ (n' + 1 + 2) * (weakLPR (n' + 1)) ^ 7 := by ring
      _ ≤ (2 ^ 4 * 2 ^ 27) * (2 : ℝ) ^ (n' + 1 + 2) * (2 : ℝ) ^ (14 * (n' + 1) ^ 2) := by
          rw [hR7]; gcongr
      _ ≤ (2 : ℝ) ^ (n' + 1 + 38 + 14 * (n' + 1) ^ 2) := by
          rw [← pow_add, ← pow_add, ← pow_add]; exact pow_le_pow_right₀ one_le_two (by omega)
  have h16_le : 16 * (weakLPR (n' + 1)) ^ 2 * (weakLPWgt (n' + 1))⁻¹ ≤
      Real.exp ((4 : ℝ) ^ (2 * (n' + 1) - 2)) :=
    hden_n_le.trans ((pow_le_pow_right₀ one_le_two (nat_exp_bound_5 (n' + 1) hn)).trans
      h2_pow_le_exp)
  have hrec : Real.exp (-((4 : ℝ) ^ (2 * (n' + 1) - 2))) ≤
      weakLPWgt (n' + 1) / (16 * (weakLPR (n' + 1)) ^ 2) := by
    rw [Real.exp_neg, inv_eq_one_div,
      div_le_div_iff₀ (Real.exp_pos _) (by positivity [hrpos]), one_mul]
    calc 16 * (weakLPR (n' + 1)) ^ 2
        = (16 * (weakLPR (n' + 1)) ^ 2 * (weakLPWgt (n' + 1))⁻¹) * weakLPWgt (n' + 1) := by
          field_simp [(weakLPWgt_pos (n' + 1)).ne']
      _ ≤ Real.exp ((4 : ℝ) ^ (2 * (n' + 1) - 2)) * weakLPWgt (n' + 1) :=
          mul_le_mul_of_nonneg_right h16_le (weakLPWgt_pos (n' + 1)).le
      _ = weakLPWgt (n' + 1) * Real.exp ((4 : ℝ) ^ (2 * (n' + 1) - 2)) := by ring
  calc ∑' m : ℕ, (if m = n' + 1 then 0 else weakLPWgt m *
          ((-deriv (weakLPNonOutwardModel.w 0 m) (p 0)) *
            weakLPNonOutwardModel.logitProb 0 m p))
      ≤ Real.exp (-((4 : ℝ) ^ (2 * (n' + 1) - 2))) := hsum_bound
    _ ≤ weakLPWgt (n' + 1) / (16 * (weakLPR (n' + 1)) ^ 2) := hrec
    _ = (1 / (4 * weakLPR (n' + 1))) *
          (weakLPWgt (n' + 1) * (1 / (4 * weakLPR (n' + 1)))) := by ring
    _ ≤ (1 / (4 * weakLPR (n' + 1))) *
          (weakLPWgt (n' + 1) * weakLPNonOutwardModel.logitProb 0 (n' + 1) p) := by
        have hwgt_nn : 0 ≤ weakLPWgt (n' + 1) := (weakLPWgt_pos (n' + 1)).le; gcongr

/-- Negation of Lemma `EventuallyPointsOutward`: for every `qBar : ℝ`, there exists
`p ∈ weakLPNonOutwardModel.priceDomain` with `qBar ≤ p 0` and `residualZeta p 0 < 0`. -/
theorem weakLPNonOutwardModel_not_eventuallyPointsOutward :
    ∀ qBar : ℝ, ∃ p ∈ weakLPNonOutwardModel.priceDomain,
      qBar ≤ p 0 ∧ weakLPNonOutwardModel.residualZeta p 0 < 0 := by
  intro qBar
  obtain ⟨N, hN⟩ := exists_nat_gt qBar
  let n : ℕ := max N 5
  have hn5 : 5 ≤ n := le_max_right _ _
  have hNn : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_max_left N 5
  let p : Fin 2 → ℝ := ![weakLPR n, 2 * weakLPB n]
  have hp0 : p 0 = weakLPR n := rfl
  have hp1 : p 1 = 2 * weakLPB n := rfl
  have hp_mem : p ∈ weakLPNonOutwardModel.priceDomain := by
    rw [weakLP_mem_priceDomain_iff]; intro j
    rcases fin2_cases j with rfl | rfl <;> [rw [hp0]; rw [hp1, weakLPB_apply]]
    · exact weakLPR_pos n
    · positivity [weakLPR_pos n]
  have hr_ge : qBar ≤ weakLPR n := by
    have h4 : (n : ℝ) ≤ (4 : ℝ) ^ n :=
      (show (n : ℝ) ≤ (2 : ℝ) ^ n by exact_mod_cast Nat.lt_two_pow_self.le).trans
        (pow_le_pow_left₀ zero_le_two (by norm_num) n)
    have h4pow : (4 : ℝ) ^ n ≤ weakLPR n := by
      rw [weakLPR_apply]; exact pow_le_pow_right₀ (by norm_num) (Nat.le_self_pow two_ne_zero n)
    linarith
  refine ⟨p, hp_mem, by rw [hp0]; exact hr_ge, ?_⟩
  have hlam := weakLP_lambdaDiag_ne_zero hp_mem
  have hlam0_neg : weakLPNonOutwardModel.lambdaDiag p 0 < 0 := weakLP_lambdaDiag_neg hp_mem 0
  have hcost : weakLPNonOutwardModel.cost = 0 := weakLP_cost
  have hom_1 : weakLPNonOutwardModel.omegaMat p 0 1 = 0 :=
    weakLPNonOutwardModel.omegaMat_apply_of_ne hlam (by simp [weakLP_firm])
  rw [MixedLogitModel.residualZeta_apply, weakLPNonOutwardModel.zetaMap_apply_of_inv hlam 0,
    Fin.sum_univ_two, hcost, hom_1]
  simp only [Pi.zero_apply, sub_zero, zero_mul, add_zero]
  have hom_0_nn : 0 ≤ weakLPNonOutwardModel.omegaMat p 0 0 :=
    weakLPNonOutwardModel.omegaMat_nonneg weakLPNonOutwardModel_isMixedLogitUtility
      weakLPNonOutwardModel_hasLeibnizRuleCondition weakLPNonOutwardModel_hasStrictlyNegUtilityDeriv
      hp_mem 0 0
  have hterm_n_lt : weakLPWgt n * weakLPNonOutwardModel.logitProb 0 n p <
      weakLPNonOutwardModel.choiceProb 0 p := by
    rw [weakLP_choiceProb_eq 0 p]
    have hsumm_P : Summable (fun m : ℕ ↦ weakLPWgt m * weakLPNonOutwardModel.logitProb 0 m p) :=
      weakLPWgt_hasSum.summable.of_nonneg_of_le
        (fun m ↦ mul_nonneg (weakLPWgt_pos m).le (weakLPNonOutwardModel.logitProb_nonneg 0 m p))
        (fun m ↦ mul_le_of_le_one_right (weakLPWgt_pos m).le
          (weakLPNonOutwardModel.logitProb_le_one 0 m p))
    have h0_pos : 0 < weakLPWgt 0 * weakLPNonOutwardModel.logitProb 0 0 p :=
      mul_pos (weakLPWgt_pos 0) (weakLPNonOutwardModel.logitProb_pos_of_mem_activeSet
        (by simp [MixedLogitModel.mem_activeSet_iff, weakLP_ς, ENNReal.ofReal_lt_top]))
    have hfin := hsumm_P.sum_le_tsum {0, n} fun m _ ↦
      mul_nonneg (weakLPWgt_pos m).le (weakLPNonOutwardModel.logitProb_nonneg 0 m p)
    rw [Finset.sum_pair (by omega)] at hfin; linarith
  have hne : Summable (fun m : ℕ ↦ if m = n then 0 else weakLPWgt m *
      ((-deriv (weakLPNonOutwardModel.w 0 m) (p 0)) *
        weakLPNonOutwardModel.logitProb 0 m p)) :=
    summable_ite_right (weakLP_summable_abs_lambda_terms hp_mem 0)
      (fun m ↦ mul_nonneg (weakLPWgt_pos m).le (mul_nonneg (weakLP_neg_w_deriv_nonneg hp_mem 0 m)
        (weakLPNonOutwardModel.logitProb_nonneg 0 m p))) _
  have hsplit_lam : |weakLPNonOutwardModel.lambdaDiag p 0| =
      (1 / (4 * weakLPR n)) * (weakLPWgt n * weakLPNonOutwardModel.logitProb 0 n p) +
      ∑' m : ℕ, (if m = n then 0 else weakLPWgt m *
        ((-deriv (weakLPNonOutwardModel.w 0 m) (p 0)) *
          weakLPNonOutwardModel.logitProb 0 m p)) := by
    rw [weakLP_abs_lambdaDiag_eq hp_mem 0]
    have hsingle := summable_ite_left (weakLP_summable_abs_lambda_terms hp_mem 0)
      (fun m ↦ mul_nonneg (weakLPWgt_pos m).le (mul_nonneg (weakLP_neg_w_deriv_nonneg hp_mem 0 m)
        (weakLPNonOutwardModel.logitProb_nonneg 0 m p))) (fun m ↦ m = n)
    have hadd : (∑' m : ℕ, weakLPWgt m * ((-deriv (weakLPNonOutwardModel.w 0 m) (p 0)) *
        weakLPNonOutwardModel.logitProb 0 m p)) =
        (∑' m : ℕ, if m = n then weakLPWgt m * ((-deriv (weakLPNonOutwardModel.w 0 m) (p 0)) *
          weakLPNonOutwardModel.logitProb 0 m p) else 0) +
        (∑' m : ℕ, if m = n then 0 else weakLPWgt m *
          ((-deriv (weakLPNonOutwardModel.w 0 m) (p 0)) *
            weakLPNonOutwardModel.logitProb 0 m p)) := by
      rw [← hsingle.tsum_add hne]; exact tsum_congr fun m ↦ by split_ifs <;> ring
    rw [hadd, tsum_ite_eq, weakLP_w_deriv 0 n (by rw [hp0]; exact weakLPR_pos n)]
    simp only [show n ≠ 0 by omega, ↓reduceIte, neg_neg, weakLPAlpha_apply]; ring
  have hlam_bound : |weakLPNonOutwardModel.lambdaDiag p 0| ≤
      (1 / (2 * weakLPR n)) * (weakLPWgt n * weakLPNonOutwardModel.logitProb 0 n p) := by
    rw [hsplit_lam]
    have htail := weakLP_ratio_le_tsum_ne hn5
    calc (1 / (4 * weakLPR n)) * (weakLPWgt n * weakLPNonOutwardModel.logitProb 0 n p) +
          ∑' m : ℕ, (if m = n then 0 else weakLPWgt m *
            ((-deriv (weakLPNonOutwardModel.w 0 m) (p 0)) *
              weakLPNonOutwardModel.logitProb 0 m p))
        ≤ (1 / (4 * weakLPR n)) * (weakLPWgt n * weakLPNonOutwardModel.logitProb 0 n p) +
          (1 / (4 * weakLPR n)) * (weakLPWgt n * weakLPNonOutwardModel.logitProb 0 n p) :=
          add_le_add_right htail _
      _ = (1 / (2 * weakLPR n)) * (weakLPWgt n * weakLPNonOutwardModel.logitProb 0 n p) := by ring
  have hp0_mul_lam : p 0 * |weakLPNonOutwardModel.lambdaDiag p 0| <
      weakLPNonOutwardModel.choiceProb 0 p := by
    calc p 0 * |weakLPNonOutwardModel.lambdaDiag p 0|
        ≤ weakLPR n * ((1 / (2 * weakLPR n)) *
            (weakLPWgt n * weakLPNonOutwardModel.logitProb 0 n p)) := by
          rw [hp0]; exact mul_le_mul_of_nonneg_left hlam_bound (weakLPR_pos n).le
      _ = (1 / 2) * (weakLPWgt n * weakLPNonOutwardModel.logitProb 0 n p) := by
          field_simp [(weakLPR_pos n).ne']
      _ ≤ weakLPWgt n * weakLPNonOutwardModel.logitProb 0 n p := by
          linarith [mul_nonneg (weakLPWgt_pos n).le (weakLPNonOutwardModel.logitProb_nonneg 0 n p)]
      _ < weakLPNonOutwardModel.choiceProb 0 p := hterm_n_lt
  have hinv_lam : (weakLPNonOutwardModel.lambdaDiag p 0)⁻¹ *
      weakLPNonOutwardModel.choiceProb 0 p < -p 0 := by
    have hpos : 0 < -weakLPNonOutwardModel.lambdaDiag p 0 := neg_pos.mpr hlam0_neg
    rw [show (weakLPNonOutwardModel.lambdaDiag p 0)⁻¹ = -((-weakLPNonOutwardModel.lambdaDiag p 0)⁻¹)
      by rw [inv_neg, neg_neg], neg_mul, neg_lt_neg_iff, inv_mul_eq_div, lt_div_iff₀ hpos]
    rw [abs_of_neg hlam0_neg] at hp0_mul_lam; linarith
  have hom_prod_nn : 0 ≤ weakLPNonOutwardModel.omegaMat p 0 0 * p 0 :=
    mul_nonneg hom_0_nn (by rw [hp0]; exact (weakLPR_pos n).le)
  linarith

end Counterexample5

end Papers.arxiv_1012_5836
