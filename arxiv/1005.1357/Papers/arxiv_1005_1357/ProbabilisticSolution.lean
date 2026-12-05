module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuqing Jiang, Zongxia Liang, Weiming Wu,
   "Stock loan with Automatic termination clause, cap and margin", arXiv:1005.1357 (v2),
   https://arxiv.org/abs/1005.1357. Original paper copyright (c) 2010 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1005_1357.Defs
public import Papers.arxiv_1005_1357.BasicBounds
public import Papers.arxiv_1005_1357.SmoothFitBarrier
public import Mathlib.Analysis.Convex.Function
public import TauCeti.Probability.BrownianMotion.Filtered

public import PaperLib.Probability.FunctionalLimit.Donsker
public import PaperLib.Probability.FunctionalLimit.BrownianGluing

import Papers.arxiv_1005_1357.ExplicitValueBounds
import Papers.arxiv_1005_1357.VariationalSolution
import PaperLib.Probability.OptimalStopping.DriftedBrownianExit
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Probabilistic Solution, Zero-Termination Limit, and Main Valuation Theorem

Probabilistic exit Laplace transforms (`lemma_4_1_upperHit_laplace`, `lemma_4_1_critical`,
critical-discriminant counterexample `lemma_4_1_critical_counterexample`, and continuation
expectation identity `integral_stockLoanPayoff_upperExerciseTime_eq_explicitContinuation`),
zero-termination limits (`prop_4_3_conjunction_false`, `prop_4_3_limit_barrier`,
`prop_4_3_limit_value`), the main stock loan valuation theorem (`thm_4_1_mainresult`), and
regularity properties of the value function (`remark_3_1_stockLoanValue_properties`) for
Jiang–Liang–Wu (`arXiv:1005.1357v2`).

## Source correspondence (`Revision_to_CMA.tex`)

* `\label{twoexpet}`, `\label{expect2}`: `lemma_4_1_upperHit_laplace`, `lemma_4_1_critical`,
  `lemma_4_1_critical_counterexample`,
  `integral_stockLoanPayoff_upperExerciseTime_eq_explicitContinuation`.
* `\label{Prop4.3}`: `prop_4_3_conjunction_false`, `prop_4_3_limit_barrier`,
  `prop_4_3_limit_value`.
* `\label{mainresult}`: `thm_4_1_mainresult`.
* Section 3, Remark 3.1: `remark_3_1_stockLoanValue_properties`.
-/

public section
noncomputable section
namespace Papers.arxiv_1005_1357
open MeasureTheory ProbabilityTheory Set TauCeti.Probability Filter
open scoped NNReal Topology ENNReal

section Lemma41

private lemma isFilteredPreBrownianReal_zeroed {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) :
    let W₀ : ℝ≥0 → Ω → ℝ := fun t ω ↦ if W 0 ω = 0 then W t ω else 0
    IsFilteredPreBrownianReal ℱ W₀ P := by
  intro W₀
  have hS : MeasurableSet[ℱ 0] {ω | W 0 ω = 0} :=
    hW.adapted 0 (measurableSet_singleton 0)
  have hAd : Adapted ℱ W₀ := fun t ↦ by
    have heq : W₀ t = {ω | W 0 ω = 0}.indicator (W t) := by
      ext ω; simp only [W₀, indicator, mem_ofPred_eq]
    rw [heq]
    exact (hW.adapted t).indicator (ℱ.mono (bot_le : (0 : ℝ≥0) ≤ t) _ hS)
  exact hW.congr hAd fun t ↦ hW.eval_zero_ae_eq_zero.mono fun ω hω ↦ by simp [W₀, hω]

private lemma upperExerciseTime_eq_driftedUpperHitTime {Ω : Type*} (W : ℝ≥0 → Ω → ℝ)
    {r γ δ σ x b : ℝ} (hσ : 0 < σ) (hx : 0 < x) (hb : 0 < b) :
    upperExerciseTime x r γ δ σ b W =
      driftedUpperHitTime W (driftParam r γ δ σ) (Real.log x / σ) (Real.log b / σ) := by
  ext ω
  simp only [upperExerciseTime_apply, driftedUpperHitTime_apply, upperHitTime_def,
    hittingAfter_def]
  have hmem : ∀ t : ℝ≥0,
      discountedStockPrice x r γ δ σ W t ω ∈ Ici b ↔
        driftedProcess W (driftParam r γ δ σ) t ω ∈
          Ici (Real.log b / σ - Real.log x / σ) := fun t ↦ by
    rw [mem_Ici, mem_Ici, discountedStockPrice_eq_exp_drifted x r γ δ hσ.ne' W t ω,
      ← driftedProcess_apply, ← div_le_iff₀' hx]
    conv_lhs => rw [← Real.exp_log (div_pos hb hx)]
    rw [Real.exp_le_exp, Real.log_div hb.ne' hx.ne', ← div_le_iff₀' hσ]
    ring_nf
  classical
  refine if_congr (exists_congr fun j ↦ and_congr_right fun _ ↦ hmem j) ?_ rfl
  congr 2; ext j; exact and_congr_right fun _ ↦ hmem j

private lemma lowerTerminationTime_eq_driftedLowerHitTime {Ω : Type*} (W : ℝ≥0 → Ω → ℝ)
    {r γ δ σ x a : ℝ} (hσ : 0 < σ) (hx : 0 < x) (ha : 0 < a) :
    lowerTerminationTime x r γ δ σ a W =
      driftedLowerHitTime W (driftParam r γ δ σ) (Real.log x / σ) (Real.log a / σ) := by
  ext ω
  simp only [lowerTerminationTime_apply, driftedLowerHitTime_apply, lowerHitTime_def,
    hittingAfter_def]
  have hmem : ∀ t : ℝ≥0,
      discountedStockPrice x r γ δ σ W t ω ∈ Iic a ↔
        -driftedProcess W (driftParam r γ δ σ) t ω ∈
          Ici (Real.log x / σ - Real.log a / σ) := fun t ↦ by
    rw [mem_Iic, mem_Ici, discountedStockPrice_eq_exp_drifted x r γ δ hσ.ne' W t ω,
      ← driftedProcess_apply, ← le_div_iff₀' hx, ← Real.exp_log (div_pos ha hx),
      Real.exp_le_exp, Real.log_div ha.ne' hx.ne', ← le_div_iff₀' hσ, sub_div]
    constructor <;> intro h <;> linarith
  classical
  refine if_congr (exists_congr fun j ↦ and_congr_right fun _ ↦ hmem j) ?_ rfl
  congr 2; ext j; exact and_congr_right fun _ ↦ hmem j

private lemma integral_exp_upperExerciseTime_lt_lower_eq_drifted {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P)
    {r γ δ σ a x b : ℝ} (hσ : 0 < σ) (ha : 0 < a) (hx : 0 < x) (hb : 0 < b) :
    let W₀ : ℝ≥0 → Ω → ℝ := fun t ω ↦ if W 0 ω = 0 then W t ω else 0
    let μ := driftParam r γ δ σ
    let a₀ := Real.log a / σ; let x₀ := Real.log x / σ; let b₀ := Real.log b / σ
    ∫ ω in {ω | upperExerciseTime x r γ δ σ b W ω < lowerTerminationTime x r γ δ σ a W ω},
        Real.exp (-rTilde r γ * (((upperExerciseTime x r γ δ σ b W ω).untopD 0 : ℝ≥0) : ℝ))
        ∂P =
      ∫ ω in {ω | driftedUpperHitTime W₀ μ x₀ b₀ ω < driftedLowerHitTime W₀ μ x₀ a₀ ω},
        Real.exp (lambdaParam r γ * (((driftedUpperHitTime W₀ μ x₀ b₀ ω).untopD 0 : ℝ≥0) : ℝ))
        ∂P := by
  intro W₀ μ a₀ x₀ b₀
  have hW_ae : ∀ᵐ ω ∂P, ∀ t, W₀ t ω = W t ω :=
    hW.eval_zero_ae_eq_zero.mono fun ω hω t ↦ by simp [W₀, hω]
  have hup_ae : ∀ᵐ ω ∂P,
      upperExerciseTime x r γ δ σ b W ω = driftedUpperHitTime W₀ μ x₀ b₀ ω :=
    hW_ae.mono fun ω hω ↦ by
      rw [← upperExerciseTime_eq_driftedUpperHitTime W₀ hσ hx hb]
      have hS_eq : ∀ t, discountedStockPrice x r γ δ σ W t ω =
          discountedStockPrice x r γ δ σ W₀ t ω := fun t ↦ by
        simp only [discountedStockPrice_apply, geometricBrownianMotion_def, hω]
      simp only [upperExerciseTime_apply, hittingAfter_def]
      classical
      refine if_congr (exists_congr fun j ↦ by simp only [hS_eq]) ?_ rfl
      congr 2; ext j; simp only [hS_eq]
  have hlo_ae : ∀ᵐ ω ∂P,
      lowerTerminationTime x r γ δ σ a W ω = driftedLowerHitTime W₀ μ x₀ a₀ ω :=
    hW_ae.mono fun ω hω ↦ by
      rw [← lowerTerminationTime_eq_driftedLowerHitTime W₀ hσ hx ha]
      have hS_eq : ∀ t, discountedStockPrice x r γ δ σ W t ω =
          discountedStockPrice x r γ δ σ W₀ t ω := fun t ↦ by
        simp only [discountedStockPrice_apply, geometricBrownianMotion_def, hω]
      simp only [lowerTerminationTime_apply, hittingAfter_def]
      classical
      refine if_congr (exists_congr fun j ↦ by simp only [hS_eq]) ?_ rfl
      congr 2; ext j; simp only [hS_eq]
  have hset : ({ω | upperExerciseTime x r γ δ σ b W ω < lowerTerminationTime x r γ δ σ a W ω} :
      Set Ω) =ᵐ[P]
      {ω | driftedUpperHitTime W₀ μ x₀ b₀ ω < driftedLowerHitTime W₀ μ x₀ a₀ ω} :=
    (hup_ae.and hlo_ae).mono fun ω ⟨h1, h2⟩ ↦ by
      change (upperExerciseTime x r γ δ σ b W ω < lowerTerminationTime x r γ δ σ a W ω) ↔
        (driftedUpperHitTime W₀ μ x₀ b₀ ω < driftedLowerHitTime W₀ μ x₀ a₀ ω)
      rw [h1, h2]
  rw [Measure.restrict_congr_set hset]
  refine integral_congr_ae ?_
  filter_upwards [hup_ae.filter_mono ae_restrict_le] with ω hω
  rw [hω, rTilde_eq_neg_lambdaParam, neg_neg]

private lemma exp_drift_factor_eq {r γ δ σ a x b : ℝ}
    (ha : 0 < a) (hx : 0 < x) (hb : 0 < b) :
    let μ := driftParam r γ δ σ
    let d := Real.sqrt (discriminant r γ δ σ)
    let a₀ := Real.log a / σ; let x₀ := Real.log x / σ; let b₀ := Real.log b / σ
    Real.exp (μ * (b₀ - x₀)) *
        (Real.exp (d * (x₀ - a₀)) - Real.exp (-d * (x₀ - a₀))) /
      (Real.exp (d * (b₀ - a₀)) - Real.exp (-d * (b₀ - a₀))) =
      (1 / normConstC r γ δ σ a b) *
        (b ^ (μ / σ) * a ^ (-d / σ) * x ^ charExponentPos r γ δ σ -
          b ^ (μ / σ) * a ^ (d / σ) * x ^ charExponentNeg r γ δ σ) := by
  intro μ d a₀ x₀ b₀
  have hpow : ∀ {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (p : ℝ),
      Real.exp (p * (Real.log u / σ - Real.log v / σ)) = u ^ (p / σ) * v ^ (-p / σ) :=
    fun {u v} hu hv p ↦ by
      rw [show p * (Real.log u / σ - Real.log v / σ) =
          (p / σ) * Real.log u + (-p / σ) * Real.log v by ring,
        Real.exp_add, Real.rpow_def_of_pos hu, Real.rpow_def_of_pos hv,
        mul_comm (Real.log u), mul_comm (Real.log v)]
  have hpow_div : ∀ {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (p : ℝ),
      Real.exp (p * (Real.log u / σ - Real.log v / σ)) = (u / v) ^ (p / σ) :=
    fun {u v} hu hv p ↦ by
      rw [show p * (Real.log u / σ - Real.log v / σ) = Real.log (u / v) * (p / σ) by
          rw [Real.log_div hu.ne' hv.ne']; ring,
        ← Real.rpow_def_of_pos (div_pos hu hv)]
  have hx1 : x ^ (-μ / σ) * x ^ (d / σ) = x ^ charExponentPos r γ δ σ := by
    rw [← Real.rpow_add hx, charExponentPos_def]; congr 1; ring
  have hx2 : x ^ (-μ / σ) * x ^ (-d / σ) = x ^ charExponentNeg r γ δ σ := by
    rw [← Real.rpow_add hx, charExponentNeg_def]; congr 1; ring
  have hnorm : (b / a) ^ (d / σ) - (a / b) ^ (d / σ) = normConstC r γ δ σ a b :=
    (normConstC_def r γ δ σ a b).symm
  rw [hpow hb hx μ, hpow hx ha d, show Real.exp (-d * (x₀ - a₀)) =
      x ^ (-d / σ) * a ^ (d / σ) by simpa only [neg_neg] using hpow hx ha (-d),
    hpow_div hb ha d,
    show Real.exp (-d * (b₀ - a₀)) = (a / b) ^ (d / σ) by
      rw [hpow_div hb ha (-d), neg_div, Real.rpow_neg (div_nonneg hb.le ha.le),
        ← Real.inv_rpow (div_nonneg hb.le ha.le), inv_div],
    hnorm, one_div, ← div_eq_inv_mul]
  congr 1
  linear_combination (b ^ (μ / σ) * a ^ (-d / σ)) * hx1 - (b ^ (μ / σ) * a ^ (d / σ)) * hx2

/-- Two-sided upper-exit Laplace transform for the discounted stock price when `0 < Δ`. -/
theorem lemma_4_1_upperHit_laplace {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    {r γ δ σ a x b : ℝ} (hσ : 0 < σ) (hΔ : 0 < discriminant r γ δ σ)
    (ha : 0 < a) (hax : a < x) (hxb : x < b) :
    ∫ ω in {ω | upperExerciseTime x r γ δ σ b W ω < lowerTerminationTime x r γ δ σ a W ω},
        Real.exp (-rTilde r γ *
          (((upperExerciseTime x r γ δ σ b W ω).untopD 0 : ℝ≥0) : ℝ)) ∂P =
      (1 / normConstC r γ δ σ a b) *
        (b ^ (driftParam r γ δ σ / σ) * a ^ (-Real.sqrt (discriminant r γ δ σ) / σ) *
          x ^ charExponentPos r γ δ σ -
        b ^ (driftParam r γ δ σ / σ) * a ^ (Real.sqrt (discriminant r γ δ σ) / σ) *
          x ^ charExponentNeg r γ δ σ) := by
  have hx : 0 < x := ha.trans hax
  have hb : 0 < b := hx.trans hxb
  let W₀ : ℝ≥0 → Ω → ℝ := fun t ω ↦ if W 0 ω = 0 then W t ω else 0
  have hcont₀ : ∀ ω, Continuous (W₀ · ω) := fun ω ↦ by
    by_cases h : W 0 ω = 0 <;> simp [W₀, h, hcont ω, continuous_const]
  have h0₀ : ∀ ω, W₀ 0 ω = 0 := fun ω ↦ by simp only [W₀]; split_ifs with h <;> simp [h]
  rw [integral_exp_upperExerciseTime_lt_lower_eq_drifted hW hσ ha hx hb,
    integral_exp_mul_driftedUpperHitTime_lt_lower (isFilteredPreBrownianReal_zeroed hW) hcont₀
      h0₀ (discriminant_def r γ δ σ ▸ hΔ)
      (div_lt_div_of_pos_right (Real.log_lt_log ha hax) hσ)
      (div_lt_div_of_pos_right (Real.log_lt_log hx hxb) hσ), ← discriminant_def]
  exact exp_drift_factor_eq ha hx hb

/-- Critical two-sided upper-exit Laplace transform when `discriminant r γ δ σ = 0`. -/
theorem lemma_4_1_critical {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    {r γ δ σ a x b : ℝ} (hσ : 0 < σ) (hΔ : discriminant r γ δ σ = 0)
    (ha : 0 < a) (hax : a < x) (hxb : x < b) :
    ∫ ω in {ω | upperExerciseTime x r γ δ σ b W ω < lowerTerminationTime x r γ δ σ a W ω},
        Real.exp (-rTilde r γ *
          (((upperExerciseTime x r γ δ σ b W ω).untopD 0 : ℝ≥0) : ℝ)) ∂P =
      (b / x) ^ (driftParam r γ δ σ / σ) * (Real.log (x / a) / Real.log (b / a)) := by
  have hx : 0 < x := ha.trans hax
  have hb : 0 < b := hx.trans hxb
  let W₀ : ℝ≥0 → Ω → ℝ := fun t ω ↦ if W 0 ω = 0 then W t ω else 0
  have hcont₀ : ∀ ω, Continuous (W₀ · ω) := fun ω ↦ by
    by_cases h : W 0 ω = 0 <;> simp [W₀, h, hcont ω, continuous_const]
  have h0₀ : ∀ ω, W₀ 0 ω = 0 := fun ω ↦ by simp only [W₀]; split_ifs with h <;> simp [h]
  have hlam : lambdaParam r γ = driftParam r γ δ σ ^ 2 / 2 := by
    rw [discriminant_def] at hΔ; linarith
  rw [integral_exp_upperExerciseTime_lt_lower_eq_drifted hW hσ ha hx hb]
  simp_rw [hlam]
  rw [integral_exp_half_sq_driftedUpperHitTime_lt_lower (isFilteredPreBrownianReal_zeroed hW)
    hcont₀ h0₀ _ (div_lt_div_of_pos_right (Real.log_lt_log ha hax) hσ)
    (div_lt_div_of_pos_right (Real.log_lt_log hx hxb) hσ)]
  have hexp : Real.exp (driftParam r γ δ σ * (Real.log b / σ - Real.log x / σ)) =
      (b / x) ^ (driftParam r γ δ σ / σ) := by
    rw [show driftParam r γ δ σ * (Real.log b / σ - Real.log x / σ) =
        Real.log (b / x) * (driftParam r γ δ σ / σ) by rw [Real.log_div hb.ne' hx.ne']; ring,
      ← Real.rpow_def_of_pos (div_pos hb hx)]
  have hlog : (Real.log x / σ - Real.log a / σ) / (Real.log b / σ - Real.log a / σ) =
      Real.log (x / a) / Real.log (b / a) := by
    rw [Real.log_div hx.ne' ha.ne', Real.log_div hb.ne' ha.ne']; field_simp
  rw [hexp, hlog]

/-- Counterexample at `discriminant = 0` (`r = 1, γ = 3/2, δ = 0, σ = 1, a = 1, x = 2, b = 4`):
the true exit Laplace transform on `gluedWienerProcess` equals `1 / 4 > 0`, whereas the
`1 / normConstC` formula collapses to `0` by division by zero. -/
theorem lemma_4_1_critical_counterexample :
    let r : ℝ := 1; let γ : ℝ := 3 / 2; let δ : ℝ := 0; let σ : ℝ := 1
    let a : ℝ := 1; let x : ℝ := 2; let b : ℝ := 4
    let lhs := ∫ ω in {ω | upperExerciseTime x r γ δ σ b gluedWienerProcess ω <
        lowerTerminationTime x r γ δ σ a gluedWienerProcess ω},
      Real.exp (-rTilde r γ *
        (((upperExerciseTime x r γ δ σ b gluedWienerProcess ω).untopD 0 : ℝ≥0) : ℝ))
      ∂stdWienerInfinitePi
    let rhs := (1 / normConstC r γ δ σ a b) *
      (b ^ (driftParam r γ δ σ / σ) *
        a ^ (-Real.sqrt (discriminant r γ δ σ) / σ) * x ^ charExponentPos r γ δ σ -
      b ^ (driftParam r γ δ σ / σ) *
        a ^ (Real.sqrt (discriminant r γ δ σ) / σ) * x ^ charExponentNeg r γ δ σ)
    discriminant r γ δ σ = 0 ∧ lhs = 1 / 4 ∧ rhs = 0 ∧ lhs ≠ rhs := by
  intro r γ δ σ a x b lhs rhs
  have hΔ : discriminant r γ δ σ = 0 := by
    simp only [r, γ, δ, σ, discriminant_def, driftParam_def, lambdaParam_def]; norm_num
  have hW : IsFilteredPreBrownianReal
      (Filtration.natural gluedWienerProcess
        fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable)
      gluedWienerProcess stdWienerInfinitePi :=
    isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural
      fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
  have hlhs : lhs = 1 / 4 := by
    have hcrit := lemma_4_1_critical hW continuous_gluedWienerProcess (a := a) (x := x) (b := b)
      (by norm_num) hΔ (by norm_num) (by norm_num) (by norm_num)
    have hμ : driftParam r γ δ σ / σ = -1 := by
      simp only [r, γ, δ, σ, driftParam_def]; norm_num
    have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
    have hlog2 : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
    dsimp only [lhs]
    rw [hcrit, hμ]
    simp only [a, x, b, div_one]
    rw [show (4 / 2 : ℝ) = 2 by norm_num, Real.rpow_neg_one, hlog4]
    field_simp [hlog2]; norm_num
  have hrhs : rhs = 0 := by
    simp only [rhs, normConstC_def, hΔ, Real.sqrt_zero, zero_div, Real.rpow_zero, sub_self,
      div_zero, zero_mul]
  refine ⟨hΔ, hlhs, hrhs, ?_⟩
  rw [hlhs, hrhs]; norm_num

/-- For `0 < a < x < b`, `q ≤ b`, `0 < σ`, and `0 < discriminant`, the expected payoff of
`upperExerciseTime` equals `explicitContinuation r γ δ σ q a b x`. -/
theorem integral_stockLoanPayoff_upperExerciseTime_eq_explicitContinuation
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    {r γ δ σ q a x b : ℝ} (hσ : 0 < σ) (hΔ : 0 < discriminant r γ δ σ)
    (ha : 0 < a) (hax : a < x) (hxb : x < b) (hqb : q ≤ b) :
    ∫ ω, stockLoanPayoff r γ δ σ q a x W (upperExerciseTime x r γ δ σ b W) ω ∂P =
      explicitContinuation r γ δ σ q a b x := by
  have hx : 0 < x := ha.trans hax
  have hb : 0 < b := hx.trans hxb
  let τa := lowerTerminationTime x r γ δ σ a W
  let τb := upperExerciseTime x r γ δ σ b W
  let E : Set Ω := {ω | τb ω < τa ω}
  have hE_m : MeasurableSet E := measurableSet_lt
    (isStoppingTime_upperExerciseTime hW.adapted hcont x r γ δ σ b).measurable'
    (isStoppingTime_lowerTerminationTime hW.adapted hcont x r γ δ σ a).measurable'
  let g : Ω → ℝ := E.indicator fun ω ↦
    (b - q) * Real.exp (-rTilde r γ * (((τb ω).untopD 0 : ℝ≥0) : ℝ))
  have hae : stockLoanPayoff r γ δ σ q a x W τb =ᵐ[P] g := by
    filter_upwards [hW.eval_zero_ae_eq_zero] with ω h0
    by_cases hmem : ω ∈ E
    · have hlt : τb ω < τa ω := hmem
      have hW_eq : τb ω =
          driftedUpperHitTime W (driftParam r γ δ σ) (Real.log x / σ) (Real.log b / σ) ω := by
        simpa only [τb] using
          congrFun (upperExerciseTime_eq_driftedUpperHitTime W hσ hx hb) ω
      have hlt_top : driftedUpperHitTime W (driftParam r γ δ σ)
          (Real.log x / σ) (Real.log b / σ) ω < ⊤ :=
        hW_eq ▸ hlt.trans_le le_top
      have hspec := (driftedUpperHitTime_spec_of_lt_top (hcont ω) h0
        (div_le_div_of_nonneg_right (Real.log_le_log hx hxb.le) hσ.le) hlt_top).1
      rw [← hW_eq] at hspec
      have hS : discountedStockPrice x r γ δ σ W ((τb ω).untopD 0) ω = b := by
        rw [discountedStockPrice_eq_exp_drifted x r γ δ hσ.ne' W _ ω, ← driftedProcess_apply]
        have harg : σ * driftedProcess W (driftParam r γ δ σ) ((τb ω).untopD 0) ω =
            Real.log (b / x) := by
          rw [Real.log_div hb.ne' hx.ne']
          have h1 : σ * (Real.log x / σ +
              driftedProcess W (driftParam r γ δ σ) ((τb ω).untopD 0) ω) = Real.log b := by
            rw [hspec]; field_simp
          linarith [show σ * (Real.log x / σ) = Real.log x by field_simp]
        rw [harg, Real.exp_log (div_pos hb hx)]; field_simp
      dsimp only [g]
      rw [stockLoanPayoff_of_lt hlt, indicator_of_mem hmem, hS,
        max_eq_left (sub_nonneg.mpr hqb), mul_comm]
    · dsimp only [g]
      rw [stockLoanPayoff_of_le (not_lt.mp hmem), indicator_of_notMem hmem]
  rw [integral_congr_ae hae, integral_indicator hE_m, integral_const_mul,
    lemma_4_1_upperHit_laplace hW hcont hσ hΔ ha hax hxb, explicitContinuation_def]
  dsimp only; ring

end Lemma41

section Prop43

/-- Disproof of the literal conjunction typo in the zero-termination limit hypotheses:
`(0 < δ ∧ 0 ≤ γ - r + δ)` and `(δ = 0 ∧ σ ^ 2 / 2 < γ - r)` cannot hold simultaneously. -/
theorem prop_4_3_conjunction_false :
    ¬ ∃ δ r γ σ : ℝ, (0 < δ ∧ 0 ≤ γ - r + δ) ∧ (δ = 0 ∧ σ ^ 2 / 2 < γ - r) := by
  rintro ⟨δ, _, _, _, ⟨hδ_pos, _⟩, ⟨hδ_zero, _⟩⟩
  linarith

private lemma noTermBarrier_gt_q {r γ δ σ q : ℝ} (hq : 0 < q) (hσ : 0 < σ)
    (hreg : 0 < δ ∧ 0 ≤ γ - r + δ ∨ δ = 0 ∧ σ ^ 2 / 2 < γ - r) :
    q < noTermBarrier r γ δ σ q := by
  have hl1 : 1 < charExponentPos r γ δ σ := charExponentPos_gt_one hσ hreg
  rw [noTermBarrier_def, lt_div_iff₀ (sub_pos.mpr hl1)]; nlinarith

private lemma rpow_mul_smoothFitPoly_div_eq {r γ δ σ q a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hσ : 0 < σ) (hreg : 0 < δ ∧ 0 ≤ γ - r + δ ∨ δ = 0 ∧ σ ^ 2 / 2 < γ - r) :
    let l1 := charExponentPos r γ δ σ
    let l2 := charExponentNeg r γ δ σ
    a ^ (l1 + 1) * smoothFitPoly r γ δ σ q a (b / a) =
      (l1 - 1) * b ^ l1 * (b - noTermBarrier r γ δ σ q) +
        a ^ (l1 - l2) * b ^ l2 * ((1 - l2) * b + q * l2) := by
  intro l1 l2
  have hl1_sub : charExponentPos r γ δ σ - 1 ≠ 0 :=
    (sub_pos.mpr (charExponentPos_gt_one hσ hreg)).ne'
  rw [smoothFitPoly_def, noTermBarrier_def]; dsimp only
  have hdiv_pow : ∀ p : ℝ, a ^ (l1 + 1) * (b / a) ^ p = a ^ (l1 + 1 - p) * b ^ p := fun p ↦ by
    rw [Real.div_rpow hb.le ha.le, Real.rpow_sub ha]
    ring
  have hp1 : a ^ (l1 + 1) * (b / a) ^ (l1 + 1) = b ^ (l1 + 1) := by
    rw [hdiv_pow, sub_self, Real.rpow_zero, one_mul]
  have hp2 : a ^ (l1 + 1) * ((q / a) * l1 * (b / a) ^ l1) = q * l1 * b ^ l1 := by
    rw [show a ^ (l1 + 1) * ((q / a) * l1 * (b / a) ^ l1) =
        (q / a) * l1 * (a ^ (l1 + 1) * (b / a) ^ l1) by ring, hdiv_pow, add_sub_cancel_left,
      Real.rpow_one]
    field_simp [ha.ne']
  have hp3 : a ^ (l1 + 1) * (b / a) ^ (l2 + 1) = a ^ (l1 - l2) * b ^ (l2 + 1) := by
    rw [hdiv_pow]; congr 2; ring
  have hp4 : a ^ (l1 + 1) * ((q / a) * l2 * (b / a) ^ l2) =
      q * l2 * a ^ (l1 - l2) * b ^ l2 := by
    rw [show a ^ (l1 + 1) * ((q / a) * l2 * (b / a) ^ l2) =
        (q / a) * l2 * (a ^ (l1 + 1) * (b / a) ^ l2) by ring, hdiv_pow]
    have ha1 : a⁻¹ * a ^ (l1 + 1 - l2) = a ^ (l1 - l2) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add ha]; congr 1; ring
    calc (q / a) * l2 * (a ^ (l1 + 1 - l2) * b ^ l2)
        = q * l2 * (a⁻¹ * a ^ (l1 + 1 - l2)) * b ^ l2 := by ring
      _ = q * l2 * a ^ (l1 - l2) * b ^ l2 := by rw [ha1]
  have hb1 : b ^ (l1 + 1) = b ^ l1 * b := by rw [Real.rpow_add hb, Real.rpow_one]
  have hb2 : b ^ (l2 + 1) = b ^ l2 * b := by rw [Real.rpow_add hb, Real.rpow_one]
  have hLHS : a ^ (l1 + 1) * ((l1 - 1) * (b / a) ^ (l1 + 1) - (q / a) * l1 * (b / a) ^ l1 +
      (1 - l2) * (b / a) ^ (l2 + 1) + (q / a) * l2 * (b / a) ^ l2) =
      (l1 - 1) * b ^ (l1 + 1) - q * l1 * b ^ l1 + (1 - l2) * (a ^ (l1 - l2) * b ^ (l2 + 1)) +
        q * l2 * a ^ (l1 - l2) * b ^ l2 := by
    linear_combination (l1 - 1) * hp1 - hp2 + (1 - l2) * hp3 + hp4
  rw [hLHS, hb1, hb2]
  dsimp only [l1] at *
  field_simp [hl1_sub]
  ring

/-- Limit of the optimal exercise barrier `b(a) → noTermBarrier` as `a → 0⁺` under the
disjunction regime. -/
theorem prop_4_3_limit_barrier {r γ δ σ q : ℝ} (hq : 0 < q) (hσ : 0 < σ)
    (hreg : 0 < δ ∧ 0 ≤ γ - r + δ ∨ δ = 0 ∧ σ ^ 2 / 2 < γ - r) :
    Tendsto (optimalBarrier r γ δ σ q) (𝓝[>] 0) (𝓝 (noTermBarrier r γ δ σ q)) := by
  obtain ⟨hl1, hl2, _⟩ := standing_exponent_props hσ hreg
  have hb₀ : q < noTermBarrier r γ δ σ q := noTermBarrier_gt_q hq hσ hreg
  have hdiff : 0 < charExponentPos r γ δ σ - charExponentNeg r γ δ σ := by linarith
  have hlim_eval : ∀ b : ℝ, 0 < b →
      Tendsto (fun a ↦ a ^ (charExponentPos r γ δ σ + 1) * smoothFitPoly r γ δ σ q a (b / a))
        (𝓝[>] 0) (𝓝 ((charExponentPos r γ δ σ - 1) * b ^ charExponentPos r γ δ σ *
          (b - noTermBarrier r γ δ σ q))) := fun b hb_pos ↦ by
    have ha_pow : Tendsto (fun a : ℝ ↦ a ^ (charExponentPos r γ δ σ - charExponentNeg r γ δ σ))
        (𝓝[>] 0) (𝓝 0) :=
      ((Real.continuous_rpow_const hdiff.le).tendsto 0).mono_left nhdsWithin_le_nhds |>.trans
        (by rw [Real.zero_rpow hdiff.ne'])
    have hconst : Tendsto (fun a : ℝ ↦
        (charExponentPos r γ δ σ - 1) * b ^ charExponentPos r γ δ σ *
          (b - noTermBarrier r γ δ σ q) +
        a ^ (charExponentPos r γ δ σ - charExponentNeg r γ δ σ) *
          b ^ charExponentNeg r γ δ σ *
          ((1 - charExponentNeg r γ δ σ) * b + q * charExponentNeg r γ δ σ))
        (𝓝[>] 0) (𝓝 ((charExponentPos r γ δ σ - 1) * b ^ charExponentPos r γ δ σ *
          (b - noTermBarrier r γ δ σ q))) := by
      simpa using tendsto_const_nhds.add ((ha_pow.mul_const _).mul_const _)
    exact hconst.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun a ha ↦
      (rpow_mul_smoothFitPoly_div_eq ha hb_pos hσ hreg).symm)
  rw [tendsto_order]
  refine ⟨fun u hu ↦ ?_, fun v hv ↦ ?_⟩
  · let b₁ := max u ((q + noTermBarrier r γ δ σ q) / 2)
    have hb₁_gt_q : q < b₁ := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have hlim_neg : (charExponentPos r γ δ σ - 1) * b₁ ^ charExponentPos r γ δ σ *
        (b₁ - noTermBarrier r γ δ σ q) < 0 :=
      mul_neg_of_pos_of_neg (mul_pos (sub_pos.mpr hl1)
        (Real.rpow_pos_of_pos (hq.trans hb₁_gt_q) _)) (sub_neg.mpr (max_lt hu (by linarith)))
    filter_upwards [Ioo_mem_nhdsGT hq,
      (hlim_eval b₁ (hq.trans hb₁_gt_q)).eventually (Iio_mem_nhds hlim_neg)] with a ha hneg
    have hpoly_neg : smoothFitPoly r γ δ σ q a (b₁ / a) < 0 :=
      lt_of_not_ge fun hle ↦ (mul_nonneg (Real.rpow_pos_of_pos ha.1 _).le hle).not_gt hneg
    exact (le_max_left _ _).trans_lt
      ((lt_optimalBarrier_iff_smoothFitPoly_neg ha.1 ha.2 hσ hreg hb₁_gt_q.le).mpr hpoly_neg)
  · have hv_gt_q : q < v := hb₀.trans hv
    have hlim_pos : 0 < (charExponentPos r γ δ σ - 1) * v ^ charExponentPos r γ δ σ *
        (v - noTermBarrier r γ δ σ q) :=
      mul_pos (mul_pos (sub_pos.mpr hl1) (Real.rpow_pos_of_pos (hq.trans hv_gt_q) _))
        (sub_pos.mpr hv)
    filter_upwards [Ioo_mem_nhdsGT hq,
      (hlim_eval v (hq.trans hv_gt_q)).eventually (Ioi_mem_nhds hlim_pos)] with a ha hpos
    have hpoly_pos : 0 < smoothFitPoly r γ δ σ q a (v / a) :=
      (mul_pos_iff_of_pos_left (Real.rpow_pos_of_pos ha.1 _)).mp hpos
    exact (optimalBarrier_lt_iff_smoothFitPoly_pos ha.1 ha.2 hσ hreg hv_gt_q.le).mpr hpoly_pos

private lemma explicitContinuation_ratio_form {r γ δ σ q a b x : ℝ} (ha : 0 < a) (hab : a < b)
    (hx : 0 < x) (hσ : 0 < σ) (hΔ : 0 < discriminant r γ δ σ) :
    let l1 := charExponentPos r γ δ σ; let l2 := charExponentNeg r γ δ σ
    let d := Real.sqrt (discriminant r γ δ σ)
    explicitContinuation r γ δ σ q a b x =
      ((b - q) / (1 - (a / b) ^ (2 * d / σ))) *
        ((x / b) ^ l1 - (a / b) ^ (2 * d / σ) * (x / b) ^ l2) := by
  intro l1 l2 d
  have hb : 0 < b := ha.trans hab
  have hba_pos : 0 < (b / a) ^ (d / σ) := Real.rpow_pos_of_pos (div_pos hb ha) _
  have hc_pos : 0 < normConstC r γ δ σ a b := normConstC_pos ha hab hσ hΔ
  have hc_fac : normConstC r γ δ σ a b = (b / a) ^ (d / σ) * (1 - (a / b) ^ (2 * d / σ)) := by
    rw [normConstC_def, mul_sub, mul_one]
    congr 1
    rw [show (b / a) ^ (d / σ) = (a / b) ^ (-(d / σ)) by
        rw [Real.rpow_neg (div_nonneg ha.le hb.le), ← Real.inv_rpow (div_nonneg ha.le hb.le),
          inv_div],
      ← Real.rpow_add (div_pos ha hb)]
    congr 1; ring
  have hden_ne : 1 - (a / b) ^ (2 * d / σ) ≠ 0 := fun hz ↦ by
    rw [hc_fac, hz, mul_zero] at hc_pos; exact lt_irrefl 0 hc_pos
  have hfac1 : b ^ (driftParam r γ δ σ / σ) * a ^ (-d / σ) * x ^ l1 * (a / b) ^ (d / σ) =
      (x / b) ^ l1 := by
    rw [Real.div_rpow ha.le hb.le, Real.div_rpow hx.le hb.le,
      show a ^ (-d / σ) = a ^ (-(d / σ)) by rw [neg_div], Real.rpow_neg ha.le, div_eq_mul_inv]
    have ha_c : (a ^ (d / σ))⁻¹ * a ^ (d / σ) = 1 :=
      inv_mul_cancel₀ (Real.rpow_pos_of_pos ha _).ne'
    have hb_e : b ^ (driftParam r γ δ σ / σ) * (b ^ (d / σ))⁻¹ = (b ^ l1)⁻¹ := by
      rw [← Real.rpow_neg hb.le, ← Real.rpow_add hb, ← Real.rpow_neg hb.le]
      dsimp only [l1]; rw [charExponentPos_def]; congr 1; ring
    calc b ^ (driftParam r γ δ σ / σ) * (a ^ (d / σ))⁻¹ * x ^ l1 * (a ^ (d / σ) * (b ^ (d / σ))⁻¹)
        = (b ^ (driftParam r γ δ σ / σ) * (b ^ (d / σ))⁻¹) *
            ((a ^ (d / σ))⁻¹ * a ^ (d / σ)) * x ^ l1 := by ring
      _ = x ^ l1 * (b ^ l1)⁻¹ := by rw [ha_c, hb_e, mul_one, mul_comm]
  have hfac2 : b ^ (driftParam r γ δ σ / σ) * a ^ (d / σ) * x ^ l2 * (a / b) ^ (d / σ) =
      (a / b) ^ (2 * d / σ) * (x / b) ^ l2 := by
    rw [Real.div_rpow ha.le hb.le, Real.div_rpow ha.le hb.le, Real.div_rpow hx.le hb.le,
      div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
    have ha_s : a ^ (d / σ) * a ^ (d / σ) = a ^ (2 * d / σ) := by
      rw [← Real.rpow_add ha]; congr 1; ring
    have hb_s : b ^ (driftParam r γ δ σ / σ) * (b ^ (d / σ))⁻¹ =
        (b ^ (2 * d / σ))⁻¹ * (b ^ l2)⁻¹ := by
      rw [← Real.rpow_neg hb.le, ← Real.rpow_neg hb.le, ← Real.rpow_neg hb.le,
        ← Real.rpow_add hb, ← Real.rpow_add hb]
      dsimp only [l2]; rw [charExponentNeg_def]; congr 1; ring
    calc b ^ (driftParam r γ δ σ / σ) * a ^ (d / σ) * x ^ l2 * (a ^ (d / σ) * (b ^ (d / σ))⁻¹)
        = (b ^ (driftParam r γ δ σ / σ) * (b ^ (d / σ))⁻¹) *
            (a ^ (d / σ) * a ^ (d / σ)) * x ^ l2 := by ring
      _ = a ^ (2 * d / σ) * (b ^ (2 * d / σ))⁻¹ * (x ^ l2 * (b ^ l2)⁻¹) := by
          rw [ha_s, hb_s]; ring
  have hba_eq : ((b / a) ^ (d / σ))⁻¹ = (a / b) ^ (d / σ) := by
    rw [← Real.inv_rpow (div_nonneg hb.le ha.le), inv_div]
  rw [explicitContinuation_def, hc_fac]; dsimp only
  calc ((b - q) / ((b / a) ^ (d / σ) * (1 - (a / b) ^ (2 * d / σ)))) *
        (b ^ (driftParam r γ δ σ / σ) * a ^ (-d / σ) * x ^ l1 -
          b ^ (driftParam r γ δ σ / σ) * a ^ (d / σ) * x ^ l2)
      = ((b - q) / (1 - (a / b) ^ (2 * d / σ))) *
          ((b ^ (driftParam r γ δ σ / σ) * a ^ (-d / σ) * x ^ l1 * ((b / a) ^ (d / σ))⁻¹) -
           (b ^ (driftParam r γ δ σ / σ) * a ^ (d / σ) * x ^ l2 * ((b / a) ^ (d / σ))⁻¹)) := by
        field_simp [hba_pos.ne', hden_ne]
    _ = ((b - q) / (1 - (a / b) ^ (2 * d / σ))) *
          ((x / b) ^ l1 - (a / b) ^ (2 * d / σ) * (x / b) ^ l2) := by
        rw [hba_eq, hfac1, hfac2]

/-- Pointwise limit of the value function `f_a(x) → noTermValue x` as `a → 0⁺` for every
`x > 0` under the disjunction regime. -/
theorem prop_4_3_limit_value {r γ δ σ q x : ℝ} (hq : 0 < q) (hσ : 0 < σ)
    (hreg : 0 < δ ∧ 0 ≤ γ - r + δ ∨ δ = 0 ∧ σ ^ 2 / 2 < γ - r) (hx : 0 < x) :
    Tendsto (fun a ↦ explicitValue r γ δ σ q a (optimalBarrier r γ δ σ q a) x)
      (𝓝[>] 0) (𝓝 (noTermValue r γ δ σ q x)) := by
  let b := optimalBarrier r γ δ σ q
  let b₀ := noTermBarrier r γ δ σ q
  have hb_lim : Tendsto b (𝓝[>] 0) (𝓝 b₀) := prop_4_3_limit_barrier hq hσ hreg
  have hΔ : 0 < discriminant r γ δ σ := discriminant_pos hσ hreg
  have hb₀_pos : 0 < b₀ := hq.trans (noTermBarrier_gt_q hq hσ hreg)
  have h_ec_lim : Tendsto (fun a ↦ explicitContinuation r γ δ σ q a (b a) x) (𝓝[>] 0)
      (𝓝 ((b₀ - q) * (x / b₀) ^ charExponentPos r γ δ σ)) := by
    have h2d_pos : 0 < 2 * Real.sqrt (discriminant r γ δ σ) / σ :=
      div_pos (mul_pos two_pos (Real.sqrt_pos.mpr hΔ)) hσ
    have hquot : Tendsto (fun a ↦ a / b a) (𝓝[>] 0) (𝓝 0) := by
      have h := (tendsto_id.mono_left nhdsWithin_le_nhds).div hb_lim hb₀_pos.ne'
      rw [zero_div] at h
      exact h
    have hpow0 : Tendsto (fun a ↦ (a / b a) ^ (2 * Real.sqrt (discriminant r γ δ σ) / σ))
        (𝓝[>] 0) (𝓝 0) := by
      have h := ((Real.continuous_rpow_const h2d_pos.le).tendsto 0).comp hquot
      rw [Real.zero_rpow h2d_pos.ne'] at h
      exact h
    have hxb_lim : Tendsto (fun a ↦ x / b a) (𝓝[>] 0) (𝓝 (x / b₀)) :=
      tendsto_const_nhds.div hb_lim hb₀_pos.ne'
    have hxb_l1 : Tendsto (fun a ↦ (x / b a) ^ charExponentPos r γ δ σ) (𝓝[>] 0)
        (𝓝 ((x / b₀) ^ charExponentPos r γ δ σ)) :=
      ((Real.continuousAt_rpow_const _ _ (Or.inl (div_pos hx hb₀_pos).ne')).tendsto).comp hxb_lim
    have hxb_l2 : Tendsto (fun a ↦ (x / b a) ^ charExponentNeg r γ δ σ) (𝓝[>] 0)
        (𝓝 ((x / b₀) ^ charExponentNeg r γ δ σ)) :=
      ((Real.continuousAt_rpow_const _ _ (Or.inl (div_pos hx hb₀_pos).ne')).tendsto).comp hxb_lim
    have hmain : Tendsto (fun a ↦
        ((b a - q) / (1 - (a / b a) ^ (2 * Real.sqrt (discriminant r γ δ σ) / σ))) *
        ((x / b a) ^ charExponentPos r γ δ σ -
          (a / b a) ^ (2 * Real.sqrt (discriminant r γ δ σ) / σ) *
            (x / b a) ^ charExponentNeg r γ δ σ))
        (𝓝[>] 0) (𝓝 ((b₀ - q) * (x / b₀) ^ charExponentPos r γ δ σ)) := by
      have h1 := ((hb_lim.sub_const q).div ((tendsto_const_nhds (x := (1 : ℝ))).sub hpow0)
        (by norm_num : (1 : ℝ) - 0 ≠ 0)).mul (hxb_l1.sub (hpow0.mul hxb_l2))
      simpa using h1
    refine hmain.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hq] with a ha
    have hba_lt : a < b a := ha.2.trans (optimalBarrier_spec ha.1 ha.2 hσ hreg).1
    exact (explicitContinuation_ratio_form ha.1 hba_lt hx hσ hΔ).symm
  rcases lt_trichotomy x b₀ with hlt | rfl | hgt
  · rw [noTermValue_of_lt hlt]
    refine h_ec_lim.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (lt_min hq hx), hb_lim.eventually (Ioi_mem_nhds hlt)]
      with a ha hxb
    exact (explicitValue_of_mem_Ioo (ha.2.trans_le (min_le_right _ _)) hxb).symm
  · rw [noTermValue_of_ge le_rfl]
    have h_ec_b₀ : Tendsto (fun a ↦ explicitContinuation r γ δ σ q a (b a) b₀) (𝓝[>] 0)
        (𝓝 (b₀ - q)) := by
      simpa only [div_self hb₀_pos.ne', Real.one_rpow, mul_one] using h_ec_lim
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (tendsto_iff_norm_sub_tendsto_zero.mp h_ec_b₀)
    filter_upwards [Ioo_mem_nhdsGT (lt_min hq hb₀_pos)] with a ha
    have hax : a < b₀ := ha.2.trans_le (min_le_right _ _)
    by_cases hba : b a ≤ b₀
    · rw [explicitValue_of_ge hax hba, sub_self, norm_zero]; exact norm_nonneg _
    · rw [explicitValue_of_mem_Ioo hax (not_le.mp hba)]
  · rw [noTermValue_of_ge hgt.le]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (lt_min hq hx), hb_lim.eventually (Iio_mem_nhds hgt)]
      with a ha hbx
    exact (explicitValue_of_ge (ha.2.trans_le (min_le_right _ _)) hbx.le).symm

end Prop43

section MainResults

/-- Main valuation theorem (`\label{mainresult}`): in the standing regime (`0 < a < q`, `0 < σ`,
and `δ > 0, γ - r + δ ≥ 0` or `δ = 0, γ - r > σ^2 / 2`), letting `b = optimalBarrier r γ δ σ q a`,
for every initial stock price `x : ℝ`, the stock loan value equals `explicitValue r γ δ σ q a b x`,
is attained by the upper exercise stopping time `upperExerciseTime x r γ δ σ b W`, and
`upperExerciseTime x r γ δ σ b W` is an `ℱ`-stopping time. -/
theorem thm_4_1_mainresult
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) [IsProbabilityMeasure P]
    (hcont : ∀ ω, Continuous (W · ω))
    {r γ δ σ q a : ℝ} (ha : 0 < a) (haq : a < q) (hσ : 0 < σ)
    (hreg : (0 < δ ∧ 0 ≤ γ - r + δ) ∨ (δ = 0 ∧ σ ^ 2 / 2 < γ - r))
    (x : ℝ) :
    let b := optimalBarrier r γ δ σ q a
    stockLoanValue ℱ P W r γ δ σ q a x = explicitValue r γ δ σ q a b x ∧
      stockLoanValue ℱ P W r γ δ σ q a x =
        ∫ ω, stockLoanPayoff r γ δ σ q a x W (upperExerciseTime x r γ δ σ b W) ω ∂P ∧
      IsStoppingTime ℱ (upperExerciseTime x r γ δ σ b W) := by
  intro b
  obtain ⟨hqb, hfit⟩ := optimalBarrier_spec ha haq hσ hreg
  have hab : a < b := haq.trans hqb
  have hΔ : 0 < discriminant r γ δ σ := discriminant_pos hσ hreg
  have hf_cont : ContinuousOn (explicitValue r γ δ σ q a b) (Ioi 0) :=
    explicitValue_continuous_on_Ioi r γ δ q ha hab hσ hΔ
  have hf_le_a : ∀ y ≤ a, explicitValue r γ δ σ q a b y = 0 := fun y hy ↦
    explicitValue_of_le hy
  have hf_c1 : ContDiffOn ℝ 1 (explicitValue r γ δ σ q a b) (Ioi a) :=
    (explicitValue_contDiffOn_C1_at_b r γ δ q ha hab hσ hΔ hfit).mono fun y hy ↦
      ⟨ha.trans hy, hy.ne'⟩
  have hf_c2 : ContDiffOn ℝ 2 (explicitValue r γ δ σ q a b) (Ioi a \ {b}) :=
    (explicitValue_contDiffOn_off r γ δ σ q a b).mono fun y hy ↦
      ⟨ha.trans hy.1, fun hmem ↦ by
        rcases hmem with rfl | rfl
        · exact hy.1.ne' rfl
        · exact hy.2 rfl⟩
  have hf_bdd : ∀ ⦃l r' : ℝ⦄, a < l → l ≤ r' →
      ∃ B : ℝ, ∀ y ∈ Icc l r' \ ({b} : Set ℝ),
        |deriv (explicitValue r γ δ σ q a b) y| ≤ B ∧
          |deriv (deriv (explicitValue r γ δ σ q a b)) y| ≤ B :=
    fun _ _ hal _ ↦ explicitValue_deriv_bddOn_Icc ha hab hal
  have hf_growth : ∀ y ∈ Ici a, explicitValue r γ δ σ q a b y ≤ y := fun y hy ↦
    (explicitValue_bounds ha haq.le hab hqb hσ hreg hfit (ha.le.trans hy)).2
  have hf_sub : ∀ y ∈ Ici a, max (y - q) 0 ≤ explicitValue r γ δ σ q a b y := fun y hy ↦
    (explicitValue_bounds ha haq.le hab hqb hσ hreg hfit (ha.le.trans hy)).1
  have hf_op_le : ∀ y ∈ Ioi a \ {b},
      stockLoanOperator r γ δ σ (explicitValue r γ δ σ q a b) y ≤ 0 :=
    fun y hy ↦ explicitValue_stockLoanOperator_le ha hab (ha.trans haq) hqb.le hσ hreg hy
  have hf_op_eq : ∀ y ∈ Ioo a b,
      stockLoanOperator r γ δ σ (explicitValue r γ δ σ q a b) y = 0 :=
    fun y hy ↦ explicitValue_stockLoanOperator_of_mem_Ioo hσ.ne' hΔ.le hy (ha.trans hy.1)
  have hf_ge_b : ∀ y ∈ Ici b, explicitValue r γ δ σ q a b y = y - q := fun y hy ↦
    explicitValue_of_ge (hab.trans_le hy) hy
  obtain ⟨hval, hint, hst⟩ := thm_3_1_verification_repaired hW hcont ha hσ hreg hab hf_cont
    hf_le_a hf_c1 hf_c2 hf_bdd hf_growth hf_sub hf_op_le hf_op_eq hf_ge_b x
  exact ⟨hval.symm, hval.symm.trans hint, hst⟩

/-- Remark 3.1 (`Revision_to_CMA.tex` Section 3): in the standing regime (`0 < a < q`, `0 < σ`,
and `δ > 0, γ - r + δ ≥ 0` or `δ = 0, γ - r > σ^2 / 2`), the stock loan value function
`x ↦ stockLoanValue ℱ P W r γ δ σ q a x` is continuous on `(0, ∞)`, convex on `ℝ`, and
nondecreasing (`Monotone`) on `ℝ`. -/
theorem remark_3_1_stockLoanValue_properties
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) [IsProbabilityMeasure P]
    (hcont : ∀ ω, Continuous (W · ω))
    {r γ δ σ q a : ℝ} (ha : 0 < a) (haq : a < q) (hσ : 0 < σ)
    (hreg : (0 < δ ∧ 0 ≤ γ - r + δ) ∨ (δ = 0 ∧ σ ^ 2 / 2 < γ - r)) :
    ContinuousOn (fun x ↦ stockLoanValue ℱ P W r γ δ σ q a x) (Ioi 0) ∧
      ConvexOn ℝ univ (fun x ↦ stockLoanValue ℱ P W r γ δ σ q a x) ∧
      Monotone (fun x ↦ stockLoanValue ℱ P W r γ δ σ q a x) := by
  set b := optimalBarrier r γ δ σ q a
  obtain ⟨hqb, hfit⟩ := optimalBarrier_spec ha haq hσ hreg
  have hab : a < b := haq.trans hqb
  have hΔ : 0 < discriminant r γ δ σ := discriminant_pos hσ hreg
  have heq : (fun x ↦ stockLoanValue ℱ P W r γ δ σ q a x) = explicitValue r γ δ σ q a b := by
    ext x
    exact (thm_4_1_mainresult hW hcont ha haq hσ hreg x).1
  rw [heq]
  exact ⟨explicitValue_continuous_on_Ioi r γ δ q ha hab hσ hΔ,
    explicitValue_convexOn ha hab hqb hσ hreg hfit,
    explicitValue_monotone ha hab hqb hσ hreg hfit⟩

end MainResults

end Papers.arxiv_1005_1357
