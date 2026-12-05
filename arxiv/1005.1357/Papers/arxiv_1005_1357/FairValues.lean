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

public import Papers.arxiv_1005_1357.CappedBarrier
public import Papers.arxiv_1005_1357.Defs
public import Papers.arxiv_1005_1357.SmoothFitBarrier
public import Mathlib.Probability.BrownianMotion.Basic
public import TauCeti.Probability.BrownianMotion.Filtered

import Papers.arxiv_1005_1357.BasicBounds
import Papers.arxiv_1005_1357.ExplicitValueBounds
import Papers.arxiv_1005_1357.ProbabilisticSolution
import PaperLib.Probability.FunctionalLimit.Donsker
import PaperLib.Probability.OptimalStopping.BrownianOptionalSampling
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Probability.BrownianMotion.ExponentialMartingale
import TauCeti.Probability.Process.HittingTime

/-!
# Fair Parameter Values, Numerical Regimes, Monotonicity, and Joint Non-Vacuity (Sections 6–7)

Fair service fee characterizations (`\label{value_determine}`) in uncapped and capped-margin
settings, disproof of the unqualified high-price `c = 0` prose claim in Section 6, Section 7
benchmark checks and monotonicity properties (Examples 1–6), and unconditional joint-hypothesis
non-vacuity witnesses on `gluedWienerProcess` for Jiang–Liang–Wu (`arXiv:1005.1357v2`).

## Formalization notes

* Section 6 (`Revision_to_CMA.tex` lines 1236–1240) claims that for `S₀ ≥ b ∧ L`,
  `min S₀ L - q = S₀ - q + c` implies `c = 0`. While true for `b ≤ S₀ ≤ L`, whenever `L < S₀`
  it gives `c = L - S₀ < 0` (`sec_6_high_price_fee_zero_disproof`).
-/

public section
noncomputable section
namespace Papers.arxiv_1005_1357
open MeasureTheory ProbabilityTheory Set Filter TauCeti.Probability
open scoped NNReal Topology ENNReal

section Section6FairValues

/-- Fair service fee `c = f(x) - x + q` solving `f(x) = x - q + c`. -/
def fairServiceFee (f : ℝ → ℝ) (q x : ℝ) : ℝ := f x - x + q

theorem fairServiceFee_def (f : ℝ → ℝ) (q x : ℝ) :
    fairServiceFee f q x = f x - x + q := by rfl

@[simp] theorem fairServiceFee_apply (f : ℝ → ℝ) (q x : ℝ) :
    fairServiceFee f q x = f x - x + q := by rfl

theorem fairServiceFee_iff (f : ℝ → ℝ) (q x c : ℝ) :
    f x = x - q + c ↔ c = fairServiceFee f q x := by
  rw [fairServiceFee_apply]; constructor <;> intro h <;> linarith

private lemma ae_hit0_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hW : IsFilteredPreBrownianReal ℱ W P)
    (r γ δ σ : ℝ) {a x : ℝ} (hxa : x ≤ a) :
    ∀ᵐ ω ∂P, lowerTerminationTime x r γ δ σ a W ω = 0 := by
  filter_upwards [hW.toIsPreBrownianReal.ae_geometricBrownianMotion_zero x (r - γ - δ) σ]
    with ω hω
  rw [lowerTerminationTime_apply]
  refine le_antisymm (hittingAfter_le_of_mem le_rfl ?_) (le_hittingAfter (n := (0 : ℝ≥0)) ω)
  rw [mem_Iic, discountedStockPrice_apply, hω]; exact hxa

private lemma ae_hit0_ge {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hW : IsFilteredPreBrownianReal ℱ W P)
    (r γ δ σ : ℝ) {b x : ℝ} (hbx : b ≤ x) :
    ∀ᵐ ω ∂P, upperExerciseTime x r γ δ σ b W ω = 0 := by
  filter_upwards [hW.toIsPreBrownianReal.ae_geometricBrownianMotion_zero x (r - γ - δ) σ]
    with ω hω
  rw [upperExerciseTime_apply]
  refine le_antisymm (hittingAfter_le_of_mem le_rfl ?_) (le_hittingAfter (n := (0 : ℝ≥0)) ω)
  rw [mem_Ici, discountedStockPrice_apply, hω]; exact hbx

private lemma ec_hasDerivAt {r γ δ σ q a b x : ℝ} (hx : 0 < x) :
    let mu := driftParam r γ δ σ; let d := Real.sqrt (discriminant r γ δ σ)
    let C₁ := (b - q) / normConstC r γ δ σ a b * (b ^ (mu / σ) * a ^ (-d / σ))
    let C₂ := (b - q) / normConstC r γ δ σ a b * (b ^ (mu / σ) * a ^ (d / σ))
    HasDerivAt (explicitContinuation r γ δ σ q a b)
      (C₁ * charExponentPos r γ δ σ * x ^ (charExponentPos r γ δ σ - 1) -
        C₂ * charExponentNeg r γ δ σ * x ^ (charExponentNeg r γ δ σ - 1)) x := by
  intro mu d C₁ C₂
  have hfun : explicitContinuation r γ δ σ q a b = fun y ↦
      C₁ * y ^ charExponentPos r γ δ σ - C₂ * y ^ charExponentNeg r γ δ σ := by
    ext y; rw [explicitContinuation_def]; dsimp only [C₁, C₂, mu, d]; ring
  rw [hfun]
  have h1 := ((hasDerivAt_id' x).rpow_const (p := charExponentPos r γ δ σ)
    (Or.inl hx.ne')).const_mul C₁
  have h2 := ((hasDerivAt_id' x).rpow_const (p := charExponentNeg r γ δ σ)
    (Or.inl hx.ne')).const_mul C₂
  refine (h1.sub h2).congr_deriv ?_; ring

private lemma ec_deriv_lt_one {r γ δ σ q a b z : ℝ} (ha : 0 < a) (hab : a < b)
    (hqb : q < b) (hσ : 0 < σ) (hreg : 0 < δ ∧ 0 ≤ γ - r + δ ∨ δ = 0 ∧ σ ^ 2 / 2 < γ - r)
    (hfit : smoothFitPoly r γ δ σ q a (b / a) = 0) (haz : a < z) (hzb : z < b) :
    deriv (explicitContinuation r γ δ σ q a b) z < 1 := by
  have hΔ : 0 < discriminant r γ δ σ := discriminant_pos hσ hreg
  have hdb : deriv (explicitContinuation r γ δ σ q a b) b = 1 :=
    (deriv_explicitContinuation_at_b_eq_one_iff r γ δ q ha hab hσ hΔ).mpr hfit
  let mu := driftParam r γ δ σ; let d := Real.sqrt (discriminant r γ δ σ)
  let C₁ := (b - q) / normConstC r γ δ σ a b * (b ^ (mu / σ) * a ^ (-d / σ))
  let C₂ := (b - q) / normConstC r γ δ σ a b * (b ^ (mu / σ) * a ^ (d / σ))
  let g1 : ℝ → ℝ := fun y ↦ C₁ * charExponentPos r γ δ σ * y ^ (charExponentPos r γ δ σ - 1) -
    C₂ * charExponentNeg r γ δ σ * y ^ (charExponentNeg r γ δ σ - 1)
  have hg1_eq : ∀ {y : ℝ}, 0 < y → deriv (explicitContinuation r γ δ σ q a b) y = g1 y :=
    fun {y} hy ↦ (ec_hasDerivAt hy).deriv
  have hg1_hd : ∀ {y : ℝ}, 0 < y → HasDerivAt g1
      (C₁ * charExponentPos r γ δ σ * (charExponentPos r γ δ σ - 1) *
          y ^ (charExponentPos r γ δ σ - 2) -
        C₂ * charExponentNeg r γ δ σ * (charExponentNeg r γ δ σ - 1) *
          y ^ (charExponentNeg r γ δ σ - 2)) y := fun {y} hy ↦ by
    have h1 := ((hasDerivAt_id' y).rpow_const (p := charExponentPos r γ δ σ - 1)
      (Or.inl hy.ne')).const_mul (C₁ * charExponentPos r γ δ σ)
    have h2 := ((hasDerivAt_id' y).rpow_const (p := charExponentNeg r γ δ σ - 1)
      (Or.inl hy.ne')).const_mul (C₂ * charExponentNeg r γ δ σ)
    refine (h1.sub h2).congr_deriv ?_
    rw [show charExponentPos r γ δ σ - 1 - 1 = charExponentPos r γ δ σ - 2 by ring,
      show charExponentNeg r γ δ σ - 1 - 1 = charExponentNeg r γ δ σ - 2 by ring]; ring
  have hmono : StrictMonoOn g1 (Icc z b) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc z b)
      (fun y hy ↦ (hg1_hd (ha.trans (haz.trans_le hy.1))).continuousAt.continuousWithinAt)
      fun y hy ↦ ?_
    rw [interior_Icc] at hy
    have hev : deriv (explicitContinuation r γ δ σ q a b) =ᶠ[𝓝 y] g1 :=
      Filter.Eventually.mono (Ioi_mem_nhds (ha.trans (haz.trans hy.1))) fun _ hw ↦ hg1_eq hw
    rw [← hev.deriv_eq]; exact explicitContinuation_deriv2_pos ha hab hqb hσ hreg (haz.trans hy.1)
  have hlt := hmono (mem_Icc.mpr ⟨le_rfl, hzb.le⟩) (mem_Icc.mpr ⟨hzb.le, le_rfl⟩) hzb
  rw [← hg1_eq (ha.trans haz), ← hg1_eq (ha.trans hab), hdb] at hlt; exact hlt

private lemma sub_lt_ec {r γ δ σ q a b x : ℝ} (ha : 0 < a) (hab : a < b) (hqb : q < b)
    (hσ : 0 < σ) (hreg : 0 < δ ∧ 0 ≤ γ - r + δ ∨ δ = 0 ∧ σ ^ 2 / 2 < γ - r)
    (hfit : smoothFitPoly r γ δ σ q a (b / a) = 0) (hax : a < x) (hxb : x < b) :
    x - q < explicitContinuation r γ δ σ q a b x := by
  let φ : ℝ → ℝ := fun y ↦ explicitContinuation r γ δ σ q a b y - (y - q)
  have hφ_hd : ∀ y ∈ Icc x b,
      HasDerivAt φ (deriv (explicitContinuation r γ δ σ q a b) y - 1) y := fun y hy ↦
    (ec_hasDerivAt (ha.trans (hax.trans_le hy.1))).differentiableAt.hasDerivAt.sub
      ((hasDerivAt_id y).sub_const q)
  obtain ⟨c, ⟨hxc, hcb⟩, hc⟩ := exists_deriv_eq_slope φ hxb
    (fun y hy ↦ (hφ_hd y hy).continuousAt.continuousWithinAt)
    (fun y hy ↦ (hφ_hd y ⟨hy.1.le, hy.2.le⟩).differentiableAt.differentiableWithinAt)
  have hderiv_neg : deriv φ c < 0 := by
    rw [(hφ_hd c ⟨hxc.le, hcb.le⟩).deriv]
    linarith [ec_deriv_lt_one ha hab hqb hσ hreg hfit (hax.trans hxc) hcb]
  have hφb : φ b = 0 := by
    simp only [φ, explicitContinuation_at_b r γ δ q ha hab hσ (discriminant_pos hσ hreg), sub_self]
  rw [hc, hφb, zero_sub, div_neg_iff] at hderiv_neg
  rcases hderiv_neg with ⟨_, h⟩ | ⟨hneg, _⟩
  · exact absurd h (not_lt.mpr (sub_pos.mpr hxb).le)
  · dsimp only [φ] at hneg; linarith

/-- Section 6 (`\label{value_determine}` specialization to the uncapped stock loan): using
`thm_4_1_mainresult` with `b = optimalBarrier r γ δ σ q a`, characterizes all three regimes of
`stockLoanValue ℱ P W r γ δ σ q a S₀ = S₀ - q + c`. -/
theorem sec_6_fair_fee_no_cap_regimes
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) [IsProbabilityMeasure P]
    (hcont : ∀ ω, Continuous (W · ω))
    {r γ δ σ q a : ℝ} (ha : 0 < a) (haq : a < q) (hσ : 0 < σ)
    (hreg : (0 < δ ∧ 0 ≤ γ - r + δ) ∨ (δ = 0 ∧ σ ^ 2 / 2 < γ - r)) (S₀ c : ℝ) :
    let b := optimalBarrier r γ δ σ q a
    (S₀ ≤ a → (stockLoanValue ℱ P W r γ δ σ q a S₀ = S₀ - q + c ↔ c = q - S₀) ∧
      (∀ᵐ ω ∂P, lowerTerminationTime S₀ r γ δ σ a W ω = 0)) ∧
    (b ≤ S₀ → (stockLoanValue ℱ P W r γ δ σ q a S₀ = S₀ - q + c ↔ c = 0) ∧
      (∀ᵐ ω ∂P, upperExerciseTime S₀ r γ δ σ b W ω = 0)) ∧
    (a < S₀ → S₀ < b → (stockLoanValue ℱ P W r γ δ σ q a S₀ = S₀ - q + c ↔
        S₀ - q + c = explicitContinuation r γ δ σ q a b S₀) ∧
      (stockLoanValue ℱ P W r γ δ σ q a S₀ = S₀ - q + c → 0 < c)) := by
  intro b
  obtain ⟨hqb, hfit⟩ := optimalBarrier_spec ha haq hσ hreg
  have hval := (thm_4_1_mainresult hW hcont ha haq hσ hreg S₀).1
  refine ⟨fun hxa ↦ ⟨?_, ae_hit0_le hW r γ δ σ hxa⟩,
    fun hbx ↦ ⟨?_, ae_hit0_ge hW r γ δ σ hbx⟩, fun hax hxb ↦ ⟨?_, ?_⟩⟩
  · rw [hval, explicitValue_of_le hxa]; constructor <;> intro h <;> linarith
  · rw [hval, explicitValue_of_ge ((haq.trans hqb).trans_le hbx) hbx]
    constructor <;> intro h <;> linarith
  · rw [hval, explicitValue_of_mem_Ioo hax hxb]; exact eq_comm
  · intro h; rw [hval, explicitValue_of_mem_Ioo hax hxb] at h
    linarith [sub_lt_ec ha (haq.trans hqb) hqb hσ hreg hfit hax hxb]

/-- Section 6 (`\label{value_determine}`): algebraic characterization of `f(S₀) = S₀ - q + c`
for `cappedValueHigh` (`L ≥ b`) and `cappedValueLow` (`L < b`), with strict positivity `0 < c` in
the continuation region `a < S₀ < min b L`. -/
theorem sec_6_fair_fee_capped_value_determine
    {r γ δ σ q a k L : ℝ} (ha : 0 < a) (haq : a < q) (hσ : 0 < σ)
    (hreg : (0 < δ ∧ 0 ≤ γ - r + δ) ∨ (δ = 0 ∧ σ ^ 2 / 2 < γ - r))
    (hk0 : 0 ≤ k) (hk1 : k < 1) (hk_bound : k ≤ marginBoundFun r γ δ σ q a (q / a)) :
    let b := cappedOptimalBarrier r γ δ σ q a k
    (∀ S₀ c : ℝ, S₀ ≤ a →
      (cappedValueHigh r γ δ σ q a L b k S₀ = S₀ - q + c ↔ c = k * S₀ + q - S₀) ∧
      (cappedValueLow r γ δ σ q a L k S₀ = S₀ - q + c ↔ c = k * S₀ + q - S₀)) ∧
    (∀ S₀ c : ℝ, b ≤ S₀ → S₀ ≤ L →
      (cappedValueHigh r γ δ σ q a L b k S₀ = S₀ - q + c ↔ c = 0)) ∧
    (∀ S₀ c : ℝ, b ≤ L → a < S₀ → S₀ < min b L →
      (cappedValueHigh r γ δ σ q a L b k S₀ = S₀ - q + c ↔
        S₀ - q + c = cappedContinuation r γ δ σ q a (min b L) k S₀) ∧
      (cappedValueHigh r γ δ σ q a L b k S₀ = S₀ - q + c → 0 < c)) ∧
    (∀ S₀ c : ℝ, q < L → L < b → a < S₀ → S₀ < min b L →
      (cappedValueLow r γ δ σ q a L k S₀ = S₀ - q + c ↔
        S₀ - q + c = cappedContinuation r γ δ σ q a (min b L) k S₀) ∧
      (cappedValueLow r γ δ σ q a L k S₀ = S₀ - q + c → 0 < c)) := by
  intro b
  obtain ⟨hqb, hfit⟩ := cappedOptimalBarrier_spec ha haq hσ hreg hk0 hk1 hk_bound
  refine ⟨fun S₀ c hxa ↦ ⟨?_, ?_⟩, fun S₀ c hbx hxL ↦ ?_,
    fun S₀ c hbL hax hx_min ↦ ⟨?_, ?_⟩, fun S₀ c hqL hLb hax hx_min ↦ ⟨?_, ?_⟩⟩
  · rw [cappedValueHigh_of_le hxa]; constructor <;> intro h <;> linarith
  · rw [cappedValueLow_of_le hxa]; constructor <;> intro h <;> linarith
  · rw [cappedValueHigh_of_mem_Icc (haq.trans_le (hqb.le.trans hbx)) hbx hxL]
    constructor <;> intro h <;> linarith
  · rw [min_eq_left hbL] at hx_min ⊢; rw [cappedValueHigh_of_mem_Ioo hax hx_min]; exact eq_comm
  · intro h; rw [min_eq_left hbL] at hx_min; rw [cappedValueHigh_of_mem_Ioo hax hx_min] at h
    linarith [sub_lt_cappedContinuation_of_smoothFit_nonpos ha haq hqb hσ hreg hk0 hfit.le
      hax.le hx_min]
  · rw [min_eq_right hLb.le] at hx_min ⊢; rw [cappedValueLow_of_mem_Ioo hax hx_min]; exact eq_comm
  · intro h; rw [min_eq_right hLb.le] at hx_min; rw [cappedValueLow_of_mem_Ioo hax hx_min] at h
    have hfit_L : cappedSmoothFitPoly r γ δ σ q a k (L / a) ≤ 0 :=
      (cappedSmoothFitPoly_neg_of_lt_root ha haq hσ hreg hk0 hk1 hk_bound
        (div_lt_div_of_pos_right hqb ha) hfit (div_le_div_of_nonneg_right hqL.le ha.le)
        (div_lt_div_of_pos_right hLb ha)).le
    linarith [sub_lt_cappedContinuation_of_smoothFit_nonpos ha haq hqL hσ hreg hk0 hfit_L
      hax.le hx_min]

/-- Disproof of the Section 6 prose claim (`Revision_to_CMA.tex` lines 1236–1240) that for
`S₀ ≥ b ∧ L`, `min S₀ L - q = S₀ - q + c` implies `c = 0`: whenever `L < S₀`,
`min S₀ L - q = S₀ - q + c` gives `c = L - S₀ < 0` (so `c ≠ 0`). -/
theorem sec_6_high_price_fee_zero_disproof :
    (∀ {S₀ L q c : ℝ}, L < S₀ → min S₀ L - q = S₀ - q + c → c = L - S₀ ∧ c < 0 ∧ c ≠ 0) ∧
    ¬ (∀ (b L q S₀ c : ℝ), 0 < q → q < L → q < b → min b L ≤ S₀ →
      min S₀ L - q = S₀ - q + c → c = 0) := by
  refine ⟨fun {S₀ L q c} hLS h ↦ ?_, fun hclaim ↦ ?_⟩
  · rw [min_eq_right hLS.le] at h
    have hc : c = L - S₀ := by linarith
    have hneg : c < 0 := by linarith
    exact ⟨hc, hneg, hneg.ne⟩
  · have hc0 := hclaim 200 150 100 250 (-100) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    norm_num at hc0

end Section6FairValues

section Section7NumericalAndMonotonicity

/-- Benchmark parameters from Section 7 (Examples 1–6) satisfy all standing hypotheses. -/
theorem sec_7_benchmark_params_valid :
    let r : ℝ := 1 / 20; let γ : ℝ := 7 / 100; let σ : ℝ := 3 / 20
    let δ : ℝ := 1 / 100; let q : ℝ := 100
    0 < r ∧ r < γ ∧ (0 < δ ∧ 0 ≤ γ - r + δ) ∧ 0 < σ ∧ 0 < q ∧
      ∀ a ∈ ({1, 10, 40, 50, 60, 80} : Set ℝ), 0 < a ∧ a < q := by
  intro r γ σ δ q
  refine ⟨by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num,
    fun a ha ↦ ?_⟩
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

/-- Examples 5–6 benchmark margin bound: for `r = 1/20, γ = 7/100, σ = 3/20, δ = 1/100, q = 100,
a = 10, k = 1/2`, we have `0 ≤ k < 1` and `k ≤ marginBoundFun r γ δ σ q a (q / a)`. -/
theorem sec_7_example_5_6_margin_bound :
    let r : ℝ := 1 / 20; let γ : ℝ := 7 / 100; let σ : ℝ := 3 / 20
    let δ : ℝ := 1 / 100; let q : ℝ := 100; let a : ℝ := 10; let k : ℝ := 1 / 2
    0 ≤ k ∧ k < 1 ∧ k ≤ marginBoundFun r γ δ σ q a (q / a) := by
  intro r γ σ δ q a k
  refine ⟨by norm_num, by norm_num, ?_⟩
  have hreg : 0 < δ ∧ 0 ≤ γ - r + δ ∨ δ = 0 ∧ σ ^ 2 / 2 < γ - r :=
    Or.inl ⟨by norm_num, by norm_num⟩
  have hΔ : discriminant r γ δ σ = 57 / 1600 := by
    rw [discriminant_def, driftParam_def, lambdaParam_def]; norm_num
  have hsqrt_gt : 15 / 2 < Real.sqrt 57 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsqrt_lt : Real.sqrt 57 < 8 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hd : Real.sqrt (discriminant r γ δ σ) = Real.sqrt 57 / 40 := by
    rw [hΔ, show (57 : ℝ) / 1600 = 57 / 40 ^ 2 by norm_num,
      Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]
  have hμ : driftParam r γ δ σ = -(11 / 40) := by rw [driftParam_def]; norm_num
  have hl1_lt : charExponentPos r γ δ σ < 19 / 6 := by
    rw [charExponentPos_def, hμ, hd]; norm_num at *; linarith
  have hl2_lt : charExponentNeg r γ δ σ < 7 / 12 := by
    rw [charExponentNeg_def, hμ, hd]; norm_num at *; linarith
  have hl1_gt : 1 < charExponentPos r γ δ σ := charExponentPos_gt_one (by norm_num) hreg
  have hsum : charExponentPos r γ δ σ + charExponentNeg r γ δ σ - 1 = 8 / 3 := by
    rw [charExponentPos_add_charExponentNeg r γ δ (by norm_num)]; norm_num
  have hprod : charExponentPos r γ δ σ * (charExponentPos r γ δ σ - 1) < 247 / 36 := by
    have := zero_lt_one.trans hl1_gt; have := sub_nonneg.mpr hl1_gt.le; nlinarith
  have hfrac : 96 / 247 < (charExponentPos r γ δ σ + charExponentNeg r γ δ σ - 1) /
      (charExponentPos r γ δ σ * (charExponentPos r γ δ σ - 1)) := by
    rw [hsum, lt_div_iff₀ (mul_pos (zero_lt_one.trans hl1_gt) (sub_pos.mpr hl1_gt))]; linarith
  have hpow : (2 : ℝ) < (10 : ℝ) ^ (1 - charExponentNeg r γ δ σ) := by
    have h2 : (2 : ℝ) < (10 : ℝ) ^ ((1 : ℝ) / 3) := by
      have hp : (2 : ℝ) ^ (3 : ℝ) < ((10 : ℝ) ^ ((1 : ℝ) / 3)) ^ (3 : ℝ) := by
        rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel (by norm_num), Real.rpow_one]
        norm_num
      exact lt_of_not_ge fun hle ↦ hp.not_ge (Real.rpow_le_rpow (by positivity) hle (by norm_num))
    exact h2.trans_le (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
  rw [marginBoundFun_at_div (by norm_num) (by norm_num) (by norm_num) hreg,
    show q / a = 10 by norm_num]
  have hrpow : (10 : ℝ) ^ (-charExponentNeg r γ δ σ) * 10 =
      (10 : ℝ) ^ (1 - charExponentNeg r γ δ σ) := by
    conv_lhs => arg 2; rw [← Real.rpow_one (10 : ℝ)]
    rw [← Real.rpow_add (by norm_num), neg_add_eq_sub]
  rw [hrpow]; linarith [mul_lt_mul' hpow.le hfrac (by norm_num) (by positivity)]

private lemma measurable_eval_st {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} (hW : Adapted ℱ W)
    (hcont : ∀ ω, Continuous (W · ω)) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) :
    Measurable (fun ω ↦ W ((τ ω).untopD 0) ω) := by
  let u : Ω → ℝ≥0 := fun ω ↦ (τ ω).untopD 0
  have hum : Measurable (fun ω ↦ (u ω : ℝ)) :=
    NNReal.continuous_coe.measurable.comp (hτ.measurable'.untopD 0)
  let k : ℕ → Ω → ℕ := fun n ω ↦ Nat.floor ((2 : ℝ) ^ n * (u ω : ℝ))
  let approx : ℕ → Ω → ℝ := fun n ω ↦ W ((k n ω : ℝ≥0) / (2 : ℝ≥0) ^ n) ω
  have happrox_m : ∀ n, Measurable (approx n) := fun n s hs ↦ by
    have heq : approx n ⁻¹' s =
        ⋃ j : ℕ, (k n ⁻¹' {j}) ∩ (W ((j : ℝ≥0) / (2 : ℝ≥0) ^ n) ⁻¹' s) := by
      ext ω; simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_singleton_iff, approx]
      exact ⟨fun h ↦ ⟨k n ω, rfl, h⟩, fun ⟨j, hj, h⟩ ↦ hj ▸ h⟩
    rw [heq]
    exact MeasurableSet.iUnion fun j ↦
      ((Nat.floor_mono.measurable.comp (measurable_const.mul hum))
        (measurableSet_singleton j)).inter (((hW _).mono (ℱ.le _) le_rfl) hs)
  refine measurable_of_tendsto_metrizable happrox_m (tendsto_pi_nhds.mpr fun ω ↦
    (hcont ω).continuousAt.tendsto.comp ?_)
  rw [← NNReal.tendsto_coe]
  simp only [NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_ofNat]
  have hp : ∀ n : ℕ, (0 : ℝ) < (2 : ℝ) ^ n := fun n ↦ pow_pos two_pos n
  have hinv : Tendsto (fun n : ℕ ↦ (u ω : ℝ) - 1 / (2 : ℝ) ^ n) atTop (𝓝 ((u ω : ℝ) - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two))
  rw [sub_zero] at hinv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hinv tendsto_const_nhds (fun n ↦ ?_) fun n ↦ ?_
  · have h1 := Nat.lt_floor_add_one ((2 : ℝ) ^ n * (u ω : ℝ))
    rw [le_div_iff₀ (hp n), sub_mul, div_mul_cancel₀ (1 : ℝ) (hp n).ne']
    dsimp only [k]; linarith
  · rw [div_le_iff₀ (hp n)]; dsimp only [k]
    exact (Nat.floor_le (mul_nonneg (hp n).le (NNReal.coe_nonneg _))).trans_eq (mul_comm _ _)

private lemma integrable_payoff {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hW : IsFilteredPreBrownianReal ℱ W P)
    [IsProbabilityMeasure P] (hcont : ∀ ω, Continuous (W · ω)) (r γ σ a : ℝ) {δ q x : ℝ}
    (hq : 0 < q) (hδ : 0 ≤ δ) (hx : 0 ≤ x) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) :
    Integrable (stockLoanPayoff r γ δ σ q a x W τ) P := by
  let u : Ω → ℝ≥0 := fun ω ↦ (τ ω).untopD 0
  have hu_m : Measurable (fun ω ↦ (u ω : ℝ)) :=
    NNReal.continuous_coe.measurable.comp (hτ.measurable'.untopD 0)
  have hS_m : Measurable (fun ω ↦ discountedStockPrice x r γ δ σ W (u ω) ω) := by
    simp only [discountedStockPrice_apply, geometricBrownianMotion_def]
    exact measurable_const.mul (Real.continuous_exp.measurable.comp
      ((measurable_const.mul hu_m).add
        (measurable_const.mul (measurable_eval_st hW.adapted hcont hτ))))
  have hpay_m : Measurable (stockLoanPayoff r γ δ σ q a x W τ) := by
    simp only [stockLoanPayoff_def]
    exact Measurable.ite (measurableSet_lt hτ.measurable'
      (isStoppingTime_lowerTerminationTime hW.adapted hcont x r γ δ σ a).measurable')
      ((Real.continuous_exp.measurable.comp (measurable_const.mul hu_m)).mul
        ((hS_m.sub_const q).max measurable_const)) measurable_const
  let M : ℝ≥0 → Ω → ℝ := fun t ω ↦ x * exponentialMartingale σ W t ω
  have hMcont : ∀ ω, Continuous (M · ω) := fun ω ↦ by
    simp_rw [M, exponentialMartingale_def]; fun_prop
  have hint_n : ∀ n : ℕ,
      Integrable (stoppedValue M (fun ω ↦ min (τ ω) ((n : ℝ≥0) : WithTop ℝ≥0))) P ∧
      ∫ ω, stoppedValue M (fun ω ↦ min (τ ω) ((n : ℝ≥0) : WithTop ℝ≥0)) ω ∂P = x := fun n ↦ by
    obtain ⟨Z, hZ_int, hZ_dom⟩ :=
      exists_integrable_bound_exponentialMartingale hW hcont σ (n : ℝ≥0)
    have hopt := integral_stoppedValue_min_eq_of_dominated
      ((hW.martingale_exponentialMartingale σ).smul x) hMcont hτ (n : ℝ≥0) (hZ_int.const_mul x)
      (hZ_dom.mono fun ω hω t ht ↦ by
        rw [show (x • exponentialMartingale σ W) t ω = x * exponentialMartingale σ W t ω from rfl,
          abs_mul, abs_of_nonneg hx]
        exact mul_le_mul_of_nonneg_left (hω t ht) hx)
    refine ⟨hopt.1, hopt.2.trans ?_⟩
    simp_rw [Pi.smul_apply, smul_eq_mul, integral_const_mul,
      hW.toIsPreBrownianReal.integral_exponentialMartingale σ 0, mul_one]
  let f : ℕ → Ω → ℝ≥0∞ := fun n ω ↦
    ENNReal.ofReal (stoppedValue M (fun ω' ↦ min (τ ω') ((n : ℝ≥0) : WithTop ℝ≥0)) ω)
  have h_pt : ∀ ω, ENNReal.ofReal (stockLoanPayoff r γ δ σ q a x W τ ω) ≤
      liminf (fun n ↦ f n ω) atTop := fun ω ↦ by
    refine le_liminf_of_le (h := ?_)
    by_cases hlt : τ ω < lowerTerminationTime x r γ δ σ a W ω
    · obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hlt)
      obtain ⟨N, hN⟩ := exists_nat_ge t
      rw [Filter.eventually_atTop]
      refine ⟨N, fun n hn ↦ ENNReal.ofReal_le_ofReal ?_⟩
      have hmin : min (τ ω) ((n : ℝ≥0) : WithTop ℝ≥0) = (t : WithTop ℝ≥0) := by
        rw [← ht]; exact min_eq_left (WithTop.coe_le_coe.mpr (hN.trans (Nat.cast_le.mpr hn)))
      have hstop : stoppedValue M (fun ω' ↦ min (τ ω') ((n : ℝ≥0) : WithTop ℝ≥0)) ω =
          x * exponentialMartingale σ W ((τ ω).untopD 0) ω := by
        change M (min (τ ω) ((n : ℝ≥0) : WithTop ℝ≥0)).untopA ω = _
        rw [hmin, ← ht, WithTop.untopD_coe]; rfl
      rw [hstop]; exact stockLoanPayoff_le_exponentialMartingale hq hδ hx hlt
    · rw [stockLoanPayoff_of_le (not_lt.mp hlt)]; exact Eventually.of_forall fun _ ↦ by simp
  have h_int_f : ∀ n, ∫⁻ ω, f n ω ∂P = ENNReal.ofReal x := fun n ↦ by
    have hnn : 0 ≤ᵐ[P] stoppedValue M (fun ω' ↦ min (τ ω') ((n : ℝ≥0) : WithTop ℝ≥0)) :=
      Eventually.of_forall fun ω ↦ mul_nonneg hx (exponentialMartingale_pos σ W _ ω).le
    rw [← ofReal_integral_eq_lintegral_ofReal (hint_n n).1 hnn, (hint_n n).2]
  refine ⟨hpay_m.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, show (fun ω ↦ ‖stockLoanPayoff r γ δ σ q a x W τ ω‖ₑ) =
      fun ω ↦ ENNReal.ofReal (stockLoanPayoff r γ δ σ q a x W τ ω) from funext fun ω ↦ by
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (stockLoanPayoff_nonneg r γ δ σ q a x W τ ω)]]
  calc ∫⁻ ω, ENNReal.ofReal (stockLoanPayoff r γ δ σ q a x W τ ω) ∂P
      ≤ ∫⁻ ω, liminf (fun n ↦ f n ω) atTop ∂P := lintegral_mono h_pt
    _ ≤ liminf (fun n ↦ ∫⁻ ω, f n ω ∂P) atTop :=
        lintegral_liminf_le' fun n ↦ (hint_n n).1.aemeasurable.ennreal_ofReal
    _ = ENNReal.ofReal x := by simp_rw [h_int_f, liminf_const]
    _ < ⊤ := ENNReal.ofReal_lt_top

/-- Examples 1 & 3: monotonicity in `a`. For `0 < a₁ ≤ a₂ ≤ q` and `0 < x`, `τ_{a₂} ≤ τ_{a₁}`,
`stockLoanPayoff` is antitone in `a`, `stockLoanValue` and `fairServiceFee` are antitone in `a`,
and initial cash `x - f_a(x)` is monotone in `a`. -/
theorem stockLoanValue_anti_in_a
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) [IsProbabilityMeasure P]
    (hcont : ∀ ω, Continuous (W · ω))
    {r γ δ σ q a₁ a₂ x : ℝ} (ha₁ : 0 < a₁) (ha₁₂ : a₁ ≤ a₂) (ha₂q : a₂ ≤ q)
    (hδ : 0 ≤ δ) (hx : 0 < x) :
    (∀ ω, lowerTerminationTime x r γ δ σ a₂ W ω ≤ lowerTerminationTime x r γ δ σ a₁ W ω) ∧
    (∀ (τ : Ω → WithTop ℝ≥0) (ω : Ω),
      stockLoanPayoff r γ δ σ q a₂ x W τ ω ≤ stockLoanPayoff r γ δ σ q a₁ x W τ ω) ∧
    stockLoanValue ℱ P W r γ δ σ q a₂ x ≤ stockLoanValue ℱ P W r γ δ σ q a₁ x ∧
    fairServiceFee (stockLoanValue ℱ P W r γ δ σ q a₂) q x ≤
      fairServiceFee (stockLoanValue ℱ P W r γ δ σ q a₁) q x ∧
    x - stockLoanValue ℱ P W r γ δ σ q a₁ x ≤ x - stockLoanValue ℱ P W r γ δ σ q a₂ x := by
  have hτ : ∀ ω, lowerTerminationTime x r γ δ σ a₂ W ω ≤
      lowerTerminationTime x r γ δ σ a₁ W ω := fun ω ↦ by
    rw [lowerTerminationTime_apply, lowerTerminationTime_apply]
    exact hittingAfter_apply_anti _ 0 ω (Iic_subset_Iic.mpr ha₁₂)
  have hpay : ∀ (τ : Ω → WithTop ℝ≥0) (ω : Ω),
      stockLoanPayoff r γ δ σ q a₂ x W τ ω ≤ stockLoanPayoff r γ δ σ q a₁ x W τ ω := fun τ ω ↦ by
    by_cases hlt : τ ω < lowerTerminationTime x r γ δ σ a₂ W ω
    · rw [stockLoanPayoff_of_lt hlt, stockLoanPayoff_of_lt (hlt.trans_le (hτ ω))]
    · rw [stockLoanPayoff_of_le (not_lt.mp hlt)]
      exact stockLoanPayoff_nonneg r γ δ σ q a₁ x W τ ω
  have hq : 0 < q := (ha₁.trans_le ha₁₂).trans_le ha₂q
  have hval : stockLoanValue ℱ P W r γ δ σ q a₂ x ≤ stockLoanValue ℱ P W r γ δ σ q a₁ x := by
    rw [stockLoanValue_def, stockLoanValue_def]
    refine csSup_le ⟨∫ ω, stockLoanPayoff r γ δ σ q a₂ x W (fun _ ↦ ⊤) ω ∂P,
      ⟨fun _ ↦ ⊤, fun _ ↦ by simp, rfl⟩⟩ ?_
    rintro v ⟨τ, hτ_st, rfl⟩
    exact (integral_mono (integrable_payoff hW hcont r γ σ a₂ hq hδ hx.le hτ_st)
      (integrable_payoff hW hcont r γ σ a₁ hq hδ hx.le hτ_st) (hpay τ)).trans
      (le_csSup (bddAbove_stockLoanValue_set hW hcont r γ σ a₁ hq hδ hx.le) ⟨τ, hτ_st, rfl⟩)
  refine ⟨hτ, hpay, hval, ?_, by linarith⟩
  simp only [fairServiceFee_apply]; linarith

/-- Example 4: under the standing regime with `b = optimalBarrier r γ δ σ q a`, the initial cash
function `x ↦ x - explicitValue r γ δ σ q a b x` (equal to `q - c(x)`) is monotone on
`Icc a b`. -/
theorem initialCash_monotoneOn_continuation
    {r γ δ σ q a : ℝ} (ha : 0 < a) (haq : a < q) (hσ : 0 < σ)
    (hreg : (0 < δ ∧ 0 ≤ γ - r + δ) ∨ (δ = 0 ∧ σ ^ 2 / 2 < γ - r)) :
    let b := optimalBarrier r γ δ σ q a
    MonotoneOn (fun x ↦ x - explicitValue r γ δ σ q a b x) (Icc a b) := by
  intro b
  obtain ⟨hqb, hfit⟩ := optimalBarrier_spec ha haq hσ hreg
  have hab : a < b := haq.trans hqb
  have hΔ : 0 < discriminant r γ δ σ := discriminant_pos hσ hreg
  refine monotoneOn_of_deriv_nonneg (convex_Icc a b)
    (continuousOn_id.sub ((explicitValue_continuous_on_Ioi r γ δ q ha hab hσ hΔ).mono
      fun x hx ↦ ha.trans_le hx.1))
    (by
      rw [interior_Icc]
      exact differentiableOn_id.sub (((explicitValue_contDiffOn_C1_at_b r γ δ q ha hab hσ hΔ
        hfit).differentiableOn one_ne_zero).mono fun x hx ↦ ⟨ha.trans hx.1, hx.1.ne'⟩))
    fun x hx ↦ ?_
  rw [interior_Icc] at hx
  have hev : explicitValue r γ δ σ q a b =ᶠ[𝓝 x] explicitContinuation r γ δ σ q a b :=
    Filter.Eventually.mono (Ioo_mem_nhds hx.1 hx.2) fun _ hy ↦ explicitValue_of_mem_Ioo hy.1 hy.2
  have hd_ec : HasDerivAt (explicitValue r γ δ σ q a b)
      (deriv (explicitContinuation r γ δ σ q a b) x) x :=
    ((ec_hasDerivAt (ha.trans hx.1)).differentiableAt.hasDerivAt).congr_of_eventuallyEq hev
  have hsub := ((hasDerivAt_id x).sub hd_ec).deriv
  change 0 ≤ deriv (id - explicitValue r γ δ σ q a b) x
  rw [hsub]
  linarith [ec_deriv_lt_one ha hab hqb hσ hreg hfit hx.1 hx.2]

end Section7NumericalAndMonotonicity

section NonVacuityWitnesses

private lemma concrete_exponents_val :
    let r : ℝ := 1 / 2; let γ : ℝ := 5 / 2; let δ : ℝ := 1; let σ : ℝ := 2
    discriminant r γ δ σ = 9 / 4 ∧ charExponentPos r γ δ σ = 2 ∧
      charExponentNeg r γ δ σ = 1 / 2 := by
  intro r γ δ σ
  have hΔ : discriminant r γ δ σ = 9 / 4 := by
    rw [discriminant_def, driftParam_def, lambdaParam_def]; norm_num
  have hsqrt : Real.sqrt (discriminant r γ δ σ) = 3 / 2 := by
    rw [hΔ, show (9 : ℝ) / 4 = (3 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hμ : driftParam r γ δ σ = -(5 / 2) := by rw [driftParam_def]; norm_num
  exact ⟨hΔ, by rw [charExponentPos_def, hμ, hsqrt]; norm_num,
    by rw [charExponentNeg_def, hμ, hsqrt]; norm_num⟩

private lemma concrete_marginBound_gt_one :
    1 < marginBoundFun (1 / 2) (5 / 2) 1 2 15 4 (15 / 4) := by
  obtain ⟨_, hl1, hl2⟩ := concrete_exponents_val
  have hreg : (0 : ℝ) < 1 ∧ (0 : ℝ) ≤ 5 / 2 - 1 / 2 + 1 ∨
      (1 : ℝ) = 0 ∧ (2 : ℝ) ^ 2 / 2 < 5 / 2 - 1 / 2 := Or.inl ⟨by norm_num, by norm_num⟩
  rw [marginBoundFun_at_div (by norm_num) (by norm_num) (by norm_num) hreg, hl1, hl2]
  have hpow : 3 / 2 < ((15 : ℝ) / 4) ^ (1 - (1 : ℝ) / 2) := by
    rw [show 1 - (1 : ℝ) / 2 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
      Real.lt_sqrt (by norm_num)]; norm_num
  have hrpow : ((15 : ℝ) / 4) ^ (-(1 / 2 : ℝ)) * (15 / 4) =
      ((15 : ℝ) / 4) ^ (1 - (1 : ℝ) / 2) := by
    conv_lhs => arg 2; rw [← Real.rpow_one ((15 : ℝ) / 4)]
    rw [← Real.rpow_add (by norm_num), neg_add_eq_sub]
  rw [hrpow]; norm_num at hpow ⊢; linarith

private lemma concrete_cappedSmoothFitPoly_4_neg {k : ℝ} (hk : 0 ≤ k) :
    cappedSmoothFitPoly (1 / 2) (5 / 2) 1 2 15 4 k (16 / 4) < 0 := by
  obtain ⟨_, hl1, hl2⟩ := concrete_exponents_val
  rw [cappedSmoothFitPoly_def, smoothFitPoly_def, hl1, hl2]; dsimp only
  have hpow12 : ((16 : ℝ) / 4) ^ (1 / 2 : ℝ) = 2 := by
    rw [show (16 : ℝ) / 4 = 4 by norm_num, ← Real.sqrt_eq_rpow,
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hpow32 : ((16 : ℝ) / 4) ^ (1 / 2 + 1 : ℝ) = 8 := by
    rw [Real.rpow_add (by norm_num), hpow12, Real.rpow_one]; norm_num
  have hpow52 : ((16 : ℝ) / 4) ^ (2 + 1 / 2 : ℝ) = 32 := by
    rw [Real.rpow_add (by norm_num), hpow12]; norm_num
  rw [hpow32, hpow12, hpow52]; nlinarith

private lemma lt_cappedBarrier_of_neg {r γ δ σ q a k L : ℝ} (ha : 0 < a) (haq : a < q)
    (hqL : q ≤ L) (hσ : 0 < σ) (hreg : 0 < δ ∧ 0 ≤ γ - r + δ ∨ δ = 0 ∧ σ ^ 2 / 2 < γ - r)
    (hk0 : 0 ≤ k) (hk1 : k < 1) (hk_b : k ≤ marginBoundFun r γ δ σ q a (q / a))
    (hneg : cappedSmoothFitPoly r γ δ σ q a k (L / a) < 0) :
    L < cappedOptimalBarrier r γ δ σ q a k := by
  set b := cappedOptimalBarrier r γ δ σ q a k
  obtain ⟨hqb, hfit⟩ := cappedOptimalBarrier_spec ha haq hσ hreg hk0 hk1 hk_b
  have hconv := cappedSmoothFitPolyScaled_convexOn ha haq hσ hreg hk1 hk_b
  have hdiv_neg := cappedSmoothFitPolyScaled_at_div_neg ha haq hσ hreg hk0
  have hL_neg : cappedSmoothFitPolyScaled r γ δ σ q a k (L / a) < 0 := by
    rw [cappedSmoothFitPolyScaled_def]
    exact mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos (div_pos ((ha.trans haq).trans_le hqL) ha) _)
      hneg
  have hb0 : cappedSmoothFitPolyScaled r γ δ σ q a k (b / a) = 0 := by
    rw [cappedSmoothFitPolyScaled_def, hfit, mul_zero]
  by_contra hle; push Not at hle
  rcases eq_or_lt_of_le hle with rfl | hbl
  · exact hneg.ne hfit
  · have hq_b : q / a < b / a := div_lt_div_of_pos_right hqb ha
    have hb_L : b / a < L / a := div_lt_div_of_pos_right hbl ha
    have hne : L / a - q / a ≠ 0 := (sub_pos.mpr (hq_b.trans hb_L)).ne'
    let t₁ : ℝ := (L / a - b / a) / (L / a - q / a)
    let t₂ : ℝ := (b / a - q / a) / (L / a - q / a)
    have ht1 : 0 < t₁ := div_pos (sub_pos.mpr hb_L) (sub_pos.mpr (hq_b.trans hb_L))
    have ht2 : 0 < t₂ := div_pos (sub_pos.mpr hq_b) (sub_pos.mpr (hq_b.trans hb_L))
    have hineq := hconv.2 (mem_Ici.mpr le_rfl) (mem_Ici.mpr (div_le_div_of_nonneg_right hqL ha.le))
      ht1.le ht2.le (by dsimp [t₁, t₂]; rw [← add_div, sub_add_sub_cancel, div_self hne])
    rw [show t₁ • (q / a) + t₂ • (L / a) = b / a by
      simp only [smul_eq_mul, t₁, t₂, div_mul_eq_mul_div, ← add_div, div_eq_iff hne]; ring,
      hb0] at hineq
    simp only [smul_eq_mul] at hineq
    linarith [add_neg (mul_neg_of_pos_of_neg ht1 hdiv_neg) (mul_neg_of_pos_of_neg ht2 hL_neg)]

private lemma cappedBarrier_lt_of_pos {r γ δ σ q a k L : ℝ} (ha : 0 < a) (haq : a < q)
    (hqL : q ≤ L) (hσ : 0 < σ) (hreg : 0 < δ ∧ 0 ≤ γ - r + δ ∨ δ = 0 ∧ σ ^ 2 / 2 < γ - r)
    (hk0 : 0 ≤ k) (hk1 : k < 1) (hk_b : k ≤ marginBoundFun r γ δ σ q a (q / a))
    (hpos : 0 < cappedSmoothFitPoly r γ δ σ q a k (L / a)) :
    cappedOptimalBarrier r γ δ σ q a k < L := by
  obtain ⟨hqb, hfit⟩ := cappedOptimalBarrier_spec ha haq hσ hreg hk0 hk1 hk_b
  by_contra hle; push Not at hle
  rcases eq_or_lt_of_le hle with rfl | hLb
  · exact hpos.ne' hfit
  · linarith [cappedSmoothFitPoly_neg_of_lt_root ha haq hσ hreg hk0 hk1 hk_b
      (div_lt_div_of_pos_right hqb ha) hfit (div_le_div_of_nonneg_right hqL ha.le)
      (div_lt_div_of_pos_right hLb ha)]

private lemma glued_witness_setup :
    ∃ (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ℕ → C(unitInterval, ℝ)))),
      Nontrivial (ℕ → C(unitInterval, ℝ)) ∧
      IsBrownianReal gluedWienerProcess stdWienerInfinitePi ∧
      IsFilteredPreBrownianReal ℱ gluedWienerProcess stdWienerInfinitePi ∧
      (∀ ω, gluedWienerProcess 0 ω = 0 ∧ Continuous (gluedWienerProcess · ω)) := by
  have hm : ∀ t, StronglyMeasurable (gluedWienerProcess t) :=
    fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
  exact ⟨Filtration.natural gluedWienerProcess hm,
    ⟨⟨0, fun _ ↦ ContinuousMap.const unitInterval 1,
      fun h ↦ zero_ne_one (congrArg (fun g : ℕ → C(unitInterval, ℝ) ↦ g 0 0) h)⟩⟩,
    isBrownianReal_gluedWienerProcess,
    isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural hm,
    fun ω ↦ ⟨gluedWienerProcess_zero ω, continuous_gluedWienerProcess ω⟩⟩

/-- Unconditional joint-hypothesis non-vacuity witness for Sections 2–4 on `gluedWienerProcess`. -/
theorem nonvacuity_sections_2_to_4_witness :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ)
      (r γ δ σ q a b x : ℝ),
      Nontrivial Ω ∧ IsBrownianReal W P ∧ IsFilteredPreBrownianReal ℱ W P ∧
      (∀ ω, W 0 ω = 0 ∧ Continuous (W · ω)) ∧
      0 < r ∧ r < γ ∧ (0 < δ ∧ 0 ≤ γ - r + δ) ∧ 0 < σ ∧
      0 < a ∧ a < q ∧ q < b ∧ a < x ∧ x < b ∧
      b = optimalBarrier r γ δ σ q a ∧
      smoothFitPoly r γ δ σ q a (b / a) = 0 ∧
      0 < explicitValue r γ δ σ q a b x ∧
      explicitValue r γ δ σ q a b x = stockLoanValue ℱ P W r γ δ σ q a x := by
  obtain ⟨ℱ, hnt, hB, hW, hpath⟩ := glued_witness_setup
  let r : ℝ := 1 / 2; let γ : ℝ := 5 / 2; let δ : ℝ := 1; let σ : ℝ := 2
  let q : ℝ := 15; let a : ℝ := 4; let x : ℝ := 10; let b : ℝ := optimalBarrier r γ δ σ q a
  have hreg : 0 < δ ∧ 0 ≤ γ - r + δ ∨ δ = 0 ∧ σ ^ 2 / 2 < γ - r :=
    Or.inl ⟨by norm_num, by norm_num⟩
  obtain ⟨hqb, hfit⟩ := optimalBarrier_spec (r := r) (γ := γ) (δ := δ) (σ := σ) (q := q) (a := a)
    (by norm_num) (by norm_num) (by norm_num) hreg
  have hxb : x < b := lt_trans (by norm_num) hqb
  have hec_pos : 0 < explicitValue r γ δ σ q a b x := by
    rw [explicitValue_of_mem_Ioo (by norm_num) hxb]
    exact explicitContinuation_pos_of_gt (by norm_num) (by linarith) hqb (by norm_num) hreg
      (by norm_num)
  have hmain := (thm_4_1_mainresult hW continuous_gluedWienerProcess (r := r) (γ := γ) (δ := δ)
    (σ := σ) (q := q) (a := a) (by norm_num) (by norm_num) (by norm_num) hreg x).1
  exact ⟨ℕ → C(unitInterval, ℝ), inferInstance, stdWienerInfinitePi, inferInstance, ℱ,
    gluedWienerProcess, r, γ, δ, σ, q, a, b, x, hnt, hB, hW, hpath, by norm_num, by norm_num,
    ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num, by norm_num, hqb, by norm_num, hxb, rfl,
    hfit, hec_pos, hmain.symm⟩

/-- Unconditional joint-hypothesis non-vacuity witness for the Section 5 standing regime
(both `L_high > b` and `q < L_low < b`) on `gluedWienerProcess`. -/
theorem nonvacuity_section_5_standing_witness :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ)
      (r γ δ σ q a k b L_high L_low : ℝ),
      Nontrivial Ω ∧ IsBrownianReal W P ∧ IsFilteredPreBrownianReal ℱ W P ∧
      (∀ ω, W 0 ω = 0 ∧ Continuous (W · ω)) ∧
      0 < r ∧ r < γ ∧ (0 < δ ∧ 0 ≤ γ - r + δ) ∧ 0 < σ ∧
      0 < a ∧ a < q ∧ 0 < k ∧ k < 1 ∧ k ≤ marginBoundFun r γ δ σ q a (q / a) ∧
      b = cappedOptimalBarrier r γ δ σ q a k ∧ q < b ∧ b < L_high ∧
      q < L_low ∧ L_low < b := by
  obtain ⟨ℱ, hnt, hB, hW, hpath⟩ := glued_witness_setup
  let r : ℝ := 1 / 2; let γ : ℝ := 5 / 2; let δ : ℝ := 1; let σ : ℝ := 2
  let q : ℝ := 15; let a : ℝ := 4; let k : ℝ := 1 / 2
  let L_high : ℝ := 400; let L_low : ℝ := 16; let b : ℝ := cappedOptimalBarrier r γ δ σ q a k
  have hreg : 0 < δ ∧ 0 ≤ γ - r + δ ∨ δ = 0 ∧ σ ^ 2 / 2 < γ - r :=
    Or.inl ⟨by norm_num, by norm_num⟩
  have hk_b : k ≤ marginBoundFun r γ δ σ q a (q / a) := by
    have := concrete_marginBound_gt_one; norm_num at *; linarith
  obtain ⟨hqb, _⟩ := cappedOptimalBarrier_spec (r := r) (γ := γ) (δ := δ) (σ := σ) (q := q)
    (a := a) (k := k) (by norm_num) (by norm_num) (by norm_num) hreg (by norm_num)
      (by norm_num) hk_b
  obtain ⟨_, hl1, hl2⟩ := concrete_exponents_val
  have h100_pos : 0 < cappedSmoothFitPoly r γ δ σ q a k (L_high / a) := by
    rw [cappedSmoothFitPoly_def, smoothFitPoly_def, hl1, hl2]; dsimp only
    have h12 : ((L_high / a) : ℝ) ^ (1 / 2 : ℝ) = 10 := by
      rw [show L_high / a = 100 by norm_num, ← Real.sqrt_eq_rpow,
        show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h32 : ((L_high / a) : ℝ) ^ (1 / 2 + 1 : ℝ) = 1000 := by
      rw [Real.rpow_add (by norm_num), h12, Real.rpow_one]; norm_num
    have h52 : ((L_high / a) : ℝ) ^ (2 + 1 / 2 : ℝ) = 100000 := by
      rw [Real.rpow_add (by norm_num), h12]; norm_num
    rw [h32, h12, h52]; norm_num
  exact ⟨ℕ → C(unitInterval, ℝ), inferInstance, stdWienerInfinitePi, inferInstance, ℱ,
    gluedWienerProcess, r, γ, δ, σ, q, a, k, b, L_high, L_low, hnt, hB, hW, hpath, by norm_num,
    by norm_num, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, hk_b, rfl, hqb, cappedBarrier_lt_of_pos (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hreg (by norm_num) (by norm_num) hk_b h100_pos, by norm_num,
    lt_cappedBarrier_of_neg (by norm_num) (by norm_num) (by norm_num) (by norm_num) hreg
      (by norm_num) (by norm_num) hk_b (concrete_cappedSmoothFitPoly_4_neg (by norm_num))⟩

/-- Unconditional non-vacuity witness for the sharp `L < b` capped-margin regime, satisfying
both `k * a * (L / a) ^ charExponentNeg ≤ L - q` and `cappedSmoothFitPoly ... (L / a) < 0`. -/
theorem nonvacuity_section_5_low_cap_sharp_witness :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ)
      (r γ δ σ q a k b L : ℝ),
      Nontrivial Ω ∧ IsBrownianReal W P ∧ IsFilteredPreBrownianReal ℱ W P ∧
      (∀ ω, W 0 ω = 0 ∧ Continuous (W · ω)) ∧
      0 < r ∧ r < γ ∧ (0 < δ ∧ 0 ≤ γ - r + δ) ∧ 0 < σ ∧
      0 < a ∧ a < q ∧ 0 < k ∧ k < 1 ∧ k ≤ marginBoundFun r γ δ σ q a (q / a) ∧
      b = cappedOptimalBarrier r γ δ σ q a k ∧ q < L ∧ L < b ∧
      k * a * (L / a) ^ charExponentNeg r γ δ σ ≤ L - q ∧
      cappedSmoothFitPoly r γ δ σ q a k (L / a) < 0 := by
  obtain ⟨ℱ, hnt, hB, hW, hpath⟩ := glued_witness_setup
  let r : ℝ := 1 / 2; let γ : ℝ := 5 / 2; let δ : ℝ := 1; let σ : ℝ := 2
  let q : ℝ := 15; let a : ℝ := 4; let k : ℝ := 1 / 16; let L : ℝ := 16
  let b : ℝ := cappedOptimalBarrier r γ δ σ q a k
  have hreg : 0 < δ ∧ 0 ≤ γ - r + δ ∨ δ = 0 ∧ σ ^ 2 / 2 < γ - r :=
    Or.inl ⟨by norm_num, by norm_num⟩
  have hk_b : k ≤ marginBoundFun r γ δ σ q a (q / a) := by
    have := concrete_marginBound_gt_one; norm_num at *; linarith
  obtain ⟨_, _, hl2⟩ := concrete_exponents_val
  have h4_neg : cappedSmoothFitPoly r γ δ σ q a k (L / a) < 0 :=
    concrete_cappedSmoothFitPoly_4_neg (by norm_num)
  have hno_dom : k * a * (L / a) ^ charExponentNeg r γ δ σ ≤ L - q := by
    have h12 : ((L / a) : ℝ) ^ (1 / 2 : ℝ) = 2 := by
      rw [show L / a = 4 by norm_num, ← Real.sqrt_eq_rpow,
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hl2, h12]; norm_num
  exact ⟨ℕ → C(unitInterval, ℝ), inferInstance, stdWienerInfinitePi, inferInstance, ℱ,
    gluedWienerProcess, r, γ, δ, σ, q, a, k, b, L, hnt, hB, hW, hpath, by norm_num, by norm_num,
    ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    hk_b, rfl, by norm_num, lt_cappedBarrier_of_neg (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hreg (by norm_num) (by norm_num) hk_b h4_neg, hno_dom, h4_neg⟩

end NonVacuityWitnesses

end Papers.arxiv_1005_1357
