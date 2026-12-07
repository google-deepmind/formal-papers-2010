module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuqing Jiang, Zongxia Liang, Weiming Wu,
   "Stock loan with Automatic termination clause, cap and margin", arXiv:1005.1357 (v3),
   https://arxiv.org/abs/1005.1357. Original paper copyright (c) 2010 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Process.HittingTime
public import Mathlib.Probability.Process.Stopping
public import TauCeti.Probability.BrownianMotion.Geometric.Basic

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import TauCeti.Probability.Process.HittingTime

/-!
# Definitions for Stock Loans with Automatic Termination, Cap, and Margin

Parameters, Black–Scholes price processes, hitting times, payoffs, value functions,
smooth-fit polynomials, candidate value functions, and the stock loan variational operator from
Jiang–Liang–Wu (`arXiv:1005.1357v3`).

## Main declarations

* Parameters: `rTilde`, `lambdaParam`, `driftParam`, `discriminant`, `charExponentPos`,
  `charExponentNeg`, `normConstC`, `noTermBarrier`.
* Processes & hitting times: `stockPrice`, `discountedStockPrice`, `lowerTerminationTime`,
  `upperExerciseTime`, `downwardExerciseTime`, `bandExerciseTime`, `isStoppingTime_*`.
* Payoffs & values: `stockLoanPayoff`, `stockLoanValue`, `cappedMarginPayoff`,
  `cappedMarginStockLoanValue`, `stockLoanPayoff_nonneg`, `cappedMarginPayoff_nonneg`.
* Candidates & operator: `smoothFitPoly`, `smoothFitPolyScaled`, `marginBoundFun`,
  `cappedSmoothFitPoly`, `cappedSmoothFitPolyScaled`, `explicitContinuation`, `explicitValue`,
  `noTermValue`, `cappedContinuation`, `cappedValueHigh`, `cappedValueLow`, `cappedValueHighAlt`,
  `cappedValueLowAlt`, `stockLoanOperator`.

## Source correspondence (`Revision_to_CMA.tex`)

* `\label{E2.1}`–`\label{Prop4.3}`, `\label{solution_exist}`: parameters, processes, payoffs,
  operator, and explicit solutions. `\label{reward3}`–`\label{solution12}`: capped-margin defs.

## Formalization notes

* `\label{equivalent31}`/`\label{equivalent32}` give `x ∧ L - q` / `L - q` for `x ≥ L` (`γ ≤ r`;
  `cappedValueHighAlt`/`LowAlt`), while `\label{solution11}`/`\label{solution12}` give
  `(L - q)(x / L)^λ₂` (`cappedValueHigh`/`Low`, `bandExerciseTime` for `γ > r`).
-/

public section
noncomputable section
namespace Papers.arxiv_1005_1357
open MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped NNReal

section Parameters

/-- Effective discounted interest rate `r - γ` (`\tilde{r}` in the paper). -/
def rTilde (r γ : ℝ) : ℝ := r - γ
theorem rTilde_def (r γ : ℝ) : rTilde r γ = r - γ := by rfl
/-- Net loan spread `γ - r` (`λ` in the paper). -/
def lambdaParam (r γ : ℝ) : ℝ := γ - r
theorem lambdaParam_def (r γ : ℝ) : lambdaParam r γ = γ - r := by rfl
/-- `rTilde r γ` equals `-lambdaParam r γ`. -/
theorem rTilde_eq_neg_lambdaParam (r γ : ℝ) : rTilde r γ = -lambdaParam r γ := by
  rw [rTilde_def, lambdaParam_def]; ring
/-- `lambdaParam r γ` equals `-rTilde r γ`. -/
theorem lambdaParam_eq_neg_rTilde (r γ : ℝ) : lambdaParam r γ = -rTilde r γ := by
  rw [rTilde_def, lambdaParam_def]; ring
/-- Log-Brownian drift `μ = -(σ / 2 + (γ - r + δ) / σ)` of the discounted stock price. -/
def driftParam (r γ δ σ : ℝ) : ℝ := -(σ / 2 + (γ - r + δ) / σ)
theorem driftParam_def (r γ δ σ : ℝ) :
    driftParam r γ δ σ = -(σ / 2 + (γ - r + δ) / σ) := by rfl
/-- Characteristic discriminant `μ ^ 2 - 2 * λ` of the Black–Scholes ODE. -/
def discriminant (r γ δ σ : ℝ) : ℝ := driftParam r γ δ σ ^ 2 - 2 * lambdaParam r γ
theorem discriminant_def (r γ δ σ : ℝ) :
    discriminant r γ δ σ = driftParam r γ δ σ ^ 2 - 2 * lambdaParam r γ := by rfl
/-- Larger characteristic root `λ₁ = (-μ + √(μ ^ 2 - 2λ)) / σ`. -/
def charExponentPos (r γ δ σ : ℝ) : ℝ :=
  (-driftParam r γ δ σ + Real.sqrt (discriminant r γ δ σ)) / σ
theorem charExponentPos_def (r γ δ σ : ℝ) : charExponentPos r γ δ σ =
    (-driftParam r γ δ σ + Real.sqrt (discriminant r γ δ σ)) / σ := by rfl
/-- Smaller characteristic root `λ₂ = (-μ - √(μ ^ 2 - 2λ)) / σ`. -/
def charExponentNeg (r γ δ σ : ℝ) : ℝ :=
  (-driftParam r γ δ σ - Real.sqrt (discriminant r γ δ σ)) / σ
theorem charExponentNeg_def (r γ δ σ : ℝ) : charExponentNeg r γ δ σ =
    (-driftParam r γ δ σ - Real.sqrt (discriminant r γ δ σ)) / σ := by rfl
/-- Boundary normalization constant `C(a, b) = (b / a) ^ (√Δ / σ) - (a / b) ^ (√Δ / σ)`. -/
def normConstC (r γ δ σ a b : ℝ) : ℝ :=
  (b / a) ^ (Real.sqrt (discriminant r γ δ σ) / σ) -
    (a / b) ^ (Real.sqrt (discriminant r γ δ σ) / σ)
theorem normConstC_def (r γ δ σ a b : ℝ) : normConstC r γ δ σ a b =
    (b / a) ^ (Real.sqrt (discriminant r γ δ σ) / σ) -
      (a / b) ^ (Real.sqrt (discriminant r γ δ σ) / σ) := by rfl

end Parameters

section ProcessesAndHittingTimes

variable {Ω : Type*}

/-- Risk-neutral stock price process `S_t = geometricBrownianMotion x (r - δ) σ W t`. -/
def stockPrice (x r δ σ : ℝ) (W : ℝ≥0 → Ω → ℝ) : ℝ≥0 → Ω → ℝ :=
  geometricBrownianMotion x (r - δ) σ W
theorem stockPrice_def (x r δ σ : ℝ) (W : ℝ≥0 → Ω → ℝ) :
    stockPrice x r δ σ W = geometricBrownianMotion x (r - δ) σ W := by rfl
@[simp] theorem stockPrice_apply (x r δ σ : ℝ) (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    stockPrice x r δ σ W t ω = geometricBrownianMotion x (r - δ) σ W t ω := by rfl
/-- Discounted stock price process `S_tilde_t = geometricBrownianMotion x (r - γ - δ) σ W t`. -/
def discountedStockPrice (x r γ δ σ : ℝ) (W : ℝ≥0 → Ω → ℝ) : ℝ≥0 → Ω → ℝ :=
  geometricBrownianMotion x (r - γ - δ) σ W
theorem discountedStockPrice_def (x r γ δ σ : ℝ) (W : ℝ≥0 → Ω → ℝ) :
    discountedStockPrice x r γ δ σ W =
      geometricBrownianMotion x (r - γ - δ) σ W := by rfl
@[simp] theorem discountedStockPrice_apply (x r γ δ σ : ℝ) (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0)
    (ω : Ω) : discountedStockPrice x r γ δ σ W t ω =
      geometricBrownianMotion x (r - γ - δ) σ W t ω := by rfl

/-- The discounted stock price equals `exp (-γ * t) * stockPrice`. -/
theorem discountedStockPrice_eq_exp_mul_stockPrice (x r γ δ σ : ℝ) (W : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) : discountedStockPrice x r γ δ σ W t ω =
      Real.exp (-γ * (t : ℝ)) * stockPrice x r δ σ W t ω := by
  rw [discountedStockPrice_apply, stockPrice_apply, geometricBrownianMotion_def,
    geometricBrownianMotion_def, mul_left_comm, ← Real.exp_add]
  congr 2; ring
/-- For `σ ≠ 0`, `discountedStockPrice` equals `x * exp (σ * (W t ω + μ * t))`. -/
theorem discountedStockPrice_eq_exp_drifted (x r γ δ : ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : discountedStockPrice x r γ δ σ W t ω =
      x * Real.exp (σ * (W t ω + driftParam r γ δ σ * (t : ℝ))) := by
  rw [discountedStockPrice_apply, geometricBrownianMotion_def, driftParam_def]
  congr 2; field_simp; ring
/-- Positivity of `stockPrice` for `0 < x`. -/
theorem stockPrice_pos {x : ℝ} (hx : 0 < x) (r δ σ : ℝ) (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    0 < stockPrice x r δ σ W t ω := geometricBrownianMotion_pos hx (r - δ) σ W t ω
/-- Positivity of `discountedStockPrice` for `0 < x`. -/
theorem discountedStockPrice_pos {x : ℝ} (hx : 0 < x) (r γ δ σ : ℝ) (W : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) : 0 < discountedStockPrice x r γ δ σ W t ω :=
  geometricBrownianMotion_pos hx (r - γ - δ) σ W t ω
/-- Nonnegativity of `discountedStockPrice` for `0 ≤ x`. -/
theorem discountedStockPrice_nonneg {x : ℝ} (hx : 0 ≤ x) (r γ δ σ : ℝ) (W : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) : 0 ≤ discountedStockPrice x r γ δ σ W t ω := by
  rw [discountedStockPrice_apply, geometricBrownianMotion_def]
  exact mul_nonneg hx (Real.exp_pos _).le
/-- Path continuity of `stockPrice` when `W` has continuous sample paths. -/
theorem continuous_stockPrice (x r δ σ : ℝ) {W : ℝ≥0 → Ω → ℝ}
    (hcont : ∀ ω, Continuous (W · ω)) (ω : Ω) : Continuous (stockPrice x r δ σ W · ω) := by
  simp_rw [stockPrice_apply, geometricBrownianMotion_def]; fun_prop
/-- Path continuity of `discountedStockPrice` when `W` has continuous sample paths. -/
theorem continuous_discountedStockPrice (x r γ δ σ : ℝ) {W : ℝ≥0 → Ω → ℝ}
    (hcont : ∀ ω, Continuous (W · ω)) (ω : Ω) :
    Continuous (discountedStockPrice x r γ δ σ W · ω) := by
  simp_rw [discountedStockPrice_apply, geometricBrownianMotion_def]; fun_prop
/-- Adaptedness of `stockPrice` when `W` is adapted. -/
theorem stronglyAdapted_stockPrice {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} (hW : Adapted ℱ W) (x r δ σ : ℝ) :
    StronglyAdapted ℱ (stockPrice x r δ σ W) :=
  hW.stronglyAdapted_geometricBrownianMotion x (r - δ) σ
/-- Adaptedness of `discountedStockPrice` when `W` is adapted. -/
theorem stronglyAdapted_discountedStockPrice {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} (hW : Adapted ℱ W) (x r γ δ σ : ℝ) :
    StronglyAdapted ℱ (discountedStockPrice x r γ δ σ W) :=
  hW.stronglyAdapted_geometricBrownianMotion x (r - γ - δ) σ

/-- Automatic termination hitting time `τ_a = inf {t ≥ 0 : discountedStockPrice t ≤ a}`. -/
def lowerTerminationTime (x r γ δ σ a : ℝ) (W : ℝ≥0 → Ω → ℝ) : Ω → WithTop ℝ≥0 :=
  hittingAfter (discountedStockPrice x r γ δ σ W) (Iic a) 0
theorem lowerTerminationTime_def (x r γ δ σ a : ℝ) (W : ℝ≥0 → Ω → ℝ) :
    lowerTerminationTime x r γ δ σ a W =
      hittingAfter (discountedStockPrice x r γ δ σ W) (Iic a) 0 := by rfl
theorem lowerTerminationTime_apply (x r γ δ σ a : ℝ) (W : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    lowerTerminationTime x r γ δ σ a W ω =
      hittingAfter (discountedStockPrice x r γ δ σ W) (Iic a) 0 ω := by rfl
/-- Upper exercise hitting time `τ_b = inf {t ≥ 0 : discountedStockPrice t ≥ b}`. -/
def upperExerciseTime (x r γ δ σ b : ℝ) (W : ℝ≥0 → Ω → ℝ) : Ω → WithTop ℝ≥0 :=
  hittingAfter (discountedStockPrice x r γ δ σ W) (Ici b) 0
theorem upperExerciseTime_def (x r γ δ σ b : ℝ) (W : ℝ≥0 → Ω → ℝ) :
    upperExerciseTime x r γ δ σ b W =
      hittingAfter (discountedStockPrice x r γ δ σ W) (Ici b) 0 := by rfl
theorem upperExerciseTime_apply (x r γ δ σ b : ℝ) (W : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    upperExerciseTime x r γ δ σ b W ω =
      hittingAfter (discountedStockPrice x r γ δ σ W) (Ici b) 0 ω := by rfl
/-- Downward exercise hitting time `inf {t ≥ 0 : discountedStockPrice t ≤ L}`. -/
def downwardExerciseTime (x r γ δ σ L : ℝ) (W : ℝ≥0 → Ω → ℝ) : Ω → WithTop ℝ≥0 :=
  hittingAfter (discountedStockPrice x r γ δ σ W) (Iic L) 0
theorem downwardExerciseTime_def (x r γ δ σ L : ℝ) (W : ℝ≥0 → Ω → ℝ) :
    downwardExerciseTime x r γ δ σ L W =
      hittingAfter (discountedStockPrice x r γ δ σ W) (Iic L) 0 := by rfl
theorem downwardExerciseTime_apply (x r γ δ σ L : ℝ) (W : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    downwardExerciseTime x r γ δ σ L W ω =
      hittingAfter (discountedStockPrice x r γ δ σ W) (Iic L) 0 ω := by rfl
/-- Band exercise hitting time `inf {t ≥ 0 : discountedStockPrice t ∈ [b, L]}`. -/
def bandExerciseTime (x r γ δ σ b L : ℝ) (W : ℝ≥0 → Ω → ℝ) : Ω → WithTop ℝ≥0 :=
  hittingAfter (discountedStockPrice x r γ δ σ W) (Icc b L) 0
theorem bandExerciseTime_def (x r γ δ σ b L : ℝ) (W : ℝ≥0 → Ω → ℝ) :
    bandExerciseTime x r γ δ σ b L W =
      hittingAfter (discountedStockPrice x r γ δ σ W) (Icc b L) 0 := by rfl
theorem bandExerciseTime_apply (x r γ δ σ b L : ℝ) (W : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    bandExerciseTime x r γ δ σ b L W ω =
      hittingAfter (discountedStockPrice x r γ δ σ W) (Icc b L) 0 ω := by rfl

section StoppingTimes
variable {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
  (hW : Adapted ℱ W) (hcont : ∀ ω, Continuous (W · ω))
include hW hcont

private lemma isStoppingTime_hittingAfter_discounted (x r γ δ σ : ℝ) {s : Set ℝ}
    (hs : IsClosed s) :
    IsStoppingTime ℱ (hittingAfter (discountedStockPrice x r γ δ σ W) s 0) :=
  (stronglyAdapted_discountedStockPrice hW x r γ δ σ).adapted
    |>.isStoppingTime_hittingAfter_of_isClosed (continuous_discountedStockPrice x r γ δ σ hcont)
      hs 0
/-- `lowerTerminationTime` is a stopping time for an adapted path-continuous driver `W`. -/
theorem isStoppingTime_lowerTerminationTime (x r γ δ σ a : ℝ) :
    IsStoppingTime ℱ (lowerTerminationTime x r γ δ σ a W) :=
  isStoppingTime_hittingAfter_discounted hW hcont x r γ δ σ isClosed_Iic
/-- `upperExerciseTime` is a stopping time for an adapted path-continuous driver `W`. -/
theorem isStoppingTime_upperExerciseTime (x r γ δ σ b : ℝ) :
    IsStoppingTime ℱ (upperExerciseTime x r γ δ σ b W) :=
  isStoppingTime_hittingAfter_discounted hW hcont x r γ δ σ isClosed_Ici
/-- `downwardExerciseTime` is a stopping time for an adapted path-continuous driver `W`. -/
theorem isStoppingTime_downwardExerciseTime (x r γ δ σ L : ℝ) :
    IsStoppingTime ℱ (downwardExerciseTime x r γ δ σ L W) :=
  isStoppingTime_hittingAfter_discounted hW hcont x r γ δ σ isClosed_Iic
/-- `bandExerciseTime` is a stopping time for an adapted path-continuous driver `W`. -/
theorem isStoppingTime_bandExerciseTime (x r γ δ σ b L : ℝ) :
    IsStoppingTime ℱ (bandExerciseTime x r γ δ σ b L W) :=
  isStoppingTime_hittingAfter_discounted hW hcont x r γ δ σ isClosed_Icc

end StoppingTimes
end ProcessesAndHittingTimes

section PayoffsAndValues

variable {Ω : Type*}

/-- Discounted payoff `e ^ (-rTilde * τ) * max (S_tilde_τ - q) 0 * 1_{τ < τ_a}` of the stock
loan with automatic termination clause. -/
def stockLoanPayoff (r γ δ σ q a x : ℝ) (W : ℝ≥0 → Ω → ℝ) (τ : Ω → WithTop ℝ≥0)
    (ω : Ω) : ℝ :=
  if τ ω < lowerTerminationTime x r γ δ σ a W ω then
    Real.exp (-rTilde r γ * (((τ ω).untopD 0 : ℝ≥0) : ℝ)) *
      max (discountedStockPrice x r γ δ σ W ((τ ω).untopD 0) ω - q) 0 else 0
theorem stockLoanPayoff_def (r γ δ σ q a x : ℝ) (W : ℝ≥0 → Ω → ℝ) (τ : Ω → WithTop ℝ≥0) :
    stockLoanPayoff r γ δ σ q a x W τ = fun ω ↦ if τ ω < lowerTerminationTime x r γ δ σ a W ω
      then Real.exp (-rTilde r γ * (((τ ω).untopD 0 : ℝ≥0) : ℝ)) *
        max (discountedStockPrice x r γ δ σ W ((τ ω).untopD 0) ω - q) 0 else 0 := by rfl
theorem stockLoanPayoff_apply (r γ δ σ q a x : ℝ) (W : ℝ≥0 → Ω → ℝ) (τ : Ω → WithTop ℝ≥0)
    (ω : Ω) : stockLoanPayoff r γ δ σ q a x W τ ω =
      if τ ω < lowerTerminationTime x r γ δ σ a W ω then
        Real.exp (-rTilde r γ * (((τ ω).untopD 0 : ℝ≥0) : ℝ)) *
          max (discountedStockPrice x r γ δ σ W ((τ ω).untopD 0) ω - q) 0 else 0 := by rfl
@[simp] theorem stockLoanPayoff_of_le {r γ δ σ q a x : ℝ} {W : ℝ≥0 → Ω → ℝ}
    {τ : Ω → WithTop ℝ≥0} {ω : Ω} (h : lowerTerminationTime x r γ δ σ a W ω ≤ τ ω) :
    stockLoanPayoff r γ δ σ q a x W τ ω = 0 := by
  rw [stockLoanPayoff_apply, ite_eq_right_iff.mpr fun hlt ↦ (hlt.not_ge h).elim]
theorem stockLoanPayoff_of_lt {r γ δ σ q a x : ℝ} {W : ℝ≥0 → Ω → ℝ}
    {τ : Ω → WithTop ℝ≥0} {ω : Ω} (h : τ ω < lowerTerminationTime x r γ δ σ a W ω) :
    stockLoanPayoff r γ δ σ q a x W τ ω = Real.exp (-rTilde r γ * (((τ ω).untopD 0 : ℝ≥0) : ℝ)) *
      max (discountedStockPrice x r γ δ σ W ((τ ω).untopD 0) ω - q) 0 := by
  rw [stockLoanPayoff_apply, ite_eq_left_iff.mpr fun hn ↦ (hn h).elim]
/-- Nonnegativity of `stockLoanPayoff`. -/
theorem stockLoanPayoff_nonneg (r γ δ σ q a x : ℝ) (W : ℝ≥0 → Ω → ℝ)
    (τ : Ω → WithTop ℝ≥0) (ω : Ω) : 0 ≤ stockLoanPayoff r γ δ σ q a x W τ ω := by
  rw [stockLoanPayoff_apply]; split_ifs
  · exact mul_nonneg (Real.exp_pos _).le (le_max_right _ _)
  · exact le_rfl

/-- Fair value `sup_{τ ∈ T₀} E[stockLoanPayoff τ]` of the stock loan with automatic
termination clause. -/
def stockLoanValue {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (W : ℝ≥0 → Ω → ℝ) (r γ δ σ q a x : ℝ) : ℝ :=
  sSup {v : ℝ | ∃ τ : Ω → WithTop ℝ≥0,
    IsStoppingTime ℱ τ ∧ v = ∫ ω, stockLoanPayoff r γ δ σ q a x W τ ω ∂P}
theorem stockLoanValue_def {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (W : ℝ≥0 → Ω → ℝ) (r γ δ σ q a x : ℝ) : stockLoanValue ℱ P W r γ δ σ q a x =
      sSup {v : ℝ | ∃ τ : Ω → WithTop ℝ≥0,
        IsStoppingTime ℱ τ ∧ v = ∫ ω, stockLoanPayoff r γ δ σ q a x W τ ω ∂P} := by rfl

/-- Discounted payoff of the stock loan with automatic termination `a`, cap `L`, margin `k`. -/
def cappedMarginPayoff (r γ δ σ q a L k x : ℝ) (W : ℝ≥0 → Ω → ℝ) (τ : Ω → WithTop ℝ≥0)
    (ω : Ω) : ℝ :=
  let τa := lowerTerminationTime x r γ δ σ a W ω
  if τ ω < τa then Real.exp (-rTilde r γ * (((τ ω).untopD 0 : ℝ≥0) : ℝ)) *
      max (min (discountedStockPrice x r γ δ σ W ((τ ω).untopD 0) ω) L - q) 0
  else if τa < ⊤ then k * Real.exp (-rTilde r γ * ((τa.untopD 0 : ℝ≥0) : ℝ)) *
      discountedStockPrice x r γ δ σ W (τa.untopD 0) ω else 0
theorem cappedMarginPayoff_def (r γ δ σ q a L k x : ℝ) (W : ℝ≥0 → Ω → ℝ)
    (τ : Ω → WithTop ℝ≥0) : cappedMarginPayoff r γ δ σ q a L k x W τ = fun ω ↦
      let τa := lowerTerminationTime x r γ δ σ a W ω
      if τ ω < τa then Real.exp (-rTilde r γ * (((τ ω).untopD 0 : ℝ≥0) : ℝ)) *
          max (min (discountedStockPrice x r γ δ σ W ((τ ω).untopD 0) ω) L - q) 0
      else if τa < ⊤ then k * Real.exp (-rTilde r γ * ((τa.untopD 0 : ℝ≥0) : ℝ)) *
          discountedStockPrice x r γ δ σ W (τa.untopD 0) ω else 0 := by rfl
theorem cappedMarginPayoff_apply (r γ δ σ q a L k x : ℝ) (W : ℝ≥0 → Ω → ℝ)
    (τ : Ω → WithTop ℝ≥0) (ω : Ω) : cappedMarginPayoff r γ δ σ q a L k x W τ ω =
      let τa := lowerTerminationTime x r γ δ σ a W ω
      if τ ω < τa then Real.exp (-rTilde r γ * (((τ ω).untopD 0 : ℝ≥0) : ℝ)) *
          max (min (discountedStockPrice x r γ δ σ W ((τ ω).untopD 0) ω) L - q) 0
      else if τa < ⊤ then k * Real.exp (-rTilde r γ * ((τa.untopD 0 : ℝ≥0) : ℝ)) *
          discountedStockPrice x r γ δ σ W (τa.untopD 0) ω else 0 := by rfl
@[simp] theorem cappedMarginPayoff_of_top {r γ δ σ q a L k x : ℝ} {W : ℝ≥0 → Ω → ℝ}
    {τ : Ω → WithTop ℝ≥0} {ω : Ω} (h : lowerTerminationTime x r γ δ σ a W ω = ⊤)
    (hτ : τ ω = ⊤) : cappedMarginPayoff r γ δ σ q a L k x W τ ω = 0 := by
  rw [cappedMarginPayoff_apply, h, hτ]; simp
theorem cappedMarginPayoff_of_lt {r γ δ σ q a L k x : ℝ} {W : ℝ≥0 → Ω → ℝ}
    {τ : Ω → WithTop ℝ≥0} {ω : Ω} (h : τ ω < lowerTerminationTime x r γ δ σ a W ω) :
    cappedMarginPayoff r γ δ σ q a L k x W τ ω =
      Real.exp (-rTilde r γ * (((τ ω).untopD 0 : ℝ≥0) : ℝ)) *
        max (min (discountedStockPrice x r γ δ σ W ((τ ω).untopD 0) ω) L - q) 0 := by
  rw [cappedMarginPayoff_apply]; exact ite_eq_left_iff.mpr fun hn ↦ (hn h).elim
theorem cappedMarginPayoff_of_le_of_lt_top {r γ δ σ q a L k x : ℝ} {W : ℝ≥0 → Ω → ℝ}
    {τ : Ω → WithTop ℝ≥0} {ω : Ω} (hle : lowerTerminationTime x r γ δ σ a W ω ≤ τ ω)
    (htop : lowerTerminationTime x r γ δ σ a W ω < ⊤) :
    cappedMarginPayoff r γ δ σ q a L k x W τ ω =
      let τa := lowerTerminationTime x r γ δ σ a W ω
      k * Real.exp (-rTilde r γ * ((τa.untopD 0 : ℝ≥0) : ℝ)) *
        discountedStockPrice x r γ δ σ W (τa.untopD 0) ω := by
  rw [cappedMarginPayoff_apply]; dsimp only
  rw [ite_eq_right_iff.mpr fun hlt ↦ (hlt.not_ge hle).elim,
    ite_eq_left_iff.mpr fun hn ↦ (hn htop).elim]
/-- Nonnegativity of `cappedMarginPayoff` when `0 ≤ k` and `0 ≤ x`. -/
theorem cappedMarginPayoff_nonneg (r γ δ σ q a L : ℝ) {k x : ℝ} (hk : 0 ≤ k) (hx : 0 ≤ x)
    (W : ℝ≥0 → Ω → ℝ) (τ : Ω → WithTop ℝ≥0) (ω : Ω) :
    0 ≤ cappedMarginPayoff r γ δ σ q a L k x W τ ω := by
  rw [cappedMarginPayoff_apply]; dsimp only; split_ifs
  · exact mul_nonneg (Real.exp_pos _).le (le_max_right _ _)
  · exact mul_nonneg (mul_nonneg hk (Real.exp_pos _).le)
      (discountedStockPrice_nonneg hx r γ δ σ W _ ω)
  · exact le_rfl

/-- Fair value `sup_{τ ∈ T₀} E[cappedMarginPayoff τ]` of the stock loan with automatic
termination clause, cap, and margin. -/
def cappedMarginStockLoanValue {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (W : ℝ≥0 → Ω → ℝ) (r γ δ σ q a L k x : ℝ) : ℝ :=
  sSup {v : ℝ | ∃ τ : Ω → WithTop ℝ≥0,
    IsStoppingTime ℱ τ ∧ v = ∫ ω, cappedMarginPayoff r γ δ σ q a L k x W τ ω ∂P}
theorem cappedMarginStockLoanValue_def {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 mΩ)
    (P : Measure Ω) (W : ℝ≥0 → Ω → ℝ) (r γ δ σ q a L k x : ℝ) :
    cappedMarginStockLoanValue ℱ P W r γ δ σ q a L k x =
      sSup {v : ℝ | ∃ τ : Ω → WithTop ℝ≥0,
        IsStoppingTime ℱ τ ∧ v = ∫ ω, cappedMarginPayoff r γ δ σ q a L k x W τ ω ∂P} := by rfl

end PayoffsAndValues

section AnalyticFunctions

private lemma rpow_neg_mul_rpow {y : ℝ} (hy : 0 < y) (a b : ℝ) :
    y ^ (-a) * y ^ b = y ^ (b - a) := by rw [← Real.rpow_add hy, sub_eq_neg_add]

/-- Smooth-fit polynomial `g(y)` determining `y* = b / a` in eq. `sovle_b`. -/
def smoothFitPoly (r γ δ σ q a y : ℝ) : ℝ :=
  let l1 := charExponentPos r γ δ σ; let l2 := charExponentNeg r γ δ σ
  (l1 - 1) * y ^ (l1 + 1) - (q / a) * l1 * y ^ l1 +
    (1 - l2) * y ^ (l2 + 1) + (q / a) * l2 * y ^ l2
theorem smoothFitPoly_def (r γ δ σ q a y : ℝ) : smoothFitPoly r γ δ σ q a y =
    let l1 := charExponentPos r γ δ σ; let l2 := charExponentNeg r γ δ σ
    (l1 - 1) * y ^ (l1 + 1) - (q / a) * l1 * y ^ l1 +
      (1 - l2) * y ^ (l2 + 1) + (q / a) * l2 * y ^ l2 := by rfl
/-- Scaled smooth-fit function `\tilde{g}(y) = y ^ (-λ₂) * g(y)`. -/
def smoothFitPolyScaled (r γ δ σ q a y : ℝ) : ℝ :=
  y ^ (-charExponentNeg r γ δ σ) * smoothFitPoly r γ δ σ q a y
theorem smoothFitPolyScaled_def (r γ δ σ q a y : ℝ) : smoothFitPolyScaled r γ δ σ q a y =
    y ^ (-charExponentNeg r γ δ σ) * smoothFitPoly r γ δ σ q a y := by rfl
/-- Expanded form of `smoothFitPolyScaled` for `0 < y`. -/
theorem smoothFitPolyScaled_eq_of_pos (r γ δ σ q a : ℝ) {y : ℝ} (hy : 0 < y) :
    smoothFitPolyScaled r γ δ σ q a y =
      let l1 := charExponentPos r γ δ σ; let l2 := charExponentNeg r γ δ σ
      (l1 - 1) * y ^ (l1 + 1 - l2) - (q / a) * l1 * y ^ (l1 - l2) +
        (1 - l2) * y + (q / a) * l2 := by
  rw [smoothFitPolyScaled_def, smoothFitPoly_def]; dsimp only
  set l1 := charExponentPos r γ δ σ; set l2 := charExponentNeg r γ δ σ
  have h1 := rpow_neg_mul_rpow hy l2 (l1 + 1); have h2 := rpow_neg_mul_rpow hy l2 l1
  have h3 := rpow_neg_mul_rpow hy l2 (l2 + 1)
  rw [add_sub_cancel_left, Real.rpow_one] at h3
  have h4 := rpow_neg_mul_rpow hy l2 l2; rw [sub_self, Real.rpow_zero] at h4
  linear_combination (l1 - 1) * h1 - (q / a) * l1 * h2 + (1 - l2) * h3 + (q / a) * l2 * h4
/-- Margin bound function `h(y)` from Proposition 4.1 / Section 5 / Lemma 9.1 (`\label{AL}`). -/
def marginBoundFun (r γ δ σ q a y : ℝ) : ℝ :=
  let l1 := charExponentPos r γ δ σ; let l2 := charExponentNeg r γ δ σ
  (l1 + 1 - l2) / l1 * y ^ (1 - l2) - (q / a) * ((l1 - 1 - l2) / (l1 - 1)) * y ^ (-l2)
theorem marginBoundFun_def (r γ δ σ q a y : ℝ) : marginBoundFun r γ δ σ q a y =
    let l1 := charExponentPos r γ δ σ; let l2 := charExponentNeg r γ δ σ
    (l1 + 1 - l2) / l1 * y ^ (1 - l2) -
      (q / a) * ((l1 - 1 - l2) / (l1 - 1)) * y ^ (-l2) := by rfl
/-- Smooth-fit equation `g_k(y)` determining `y* = b / a` with margin `k` in eq. `sovle_b1`. -/
def cappedSmoothFitPoly (r γ δ σ q a k y : ℝ) : ℝ :=
  let l1 := charExponentPos r γ δ σ; let l2 := charExponentNeg r γ δ σ
  smoothFitPoly r γ δ σ q a y - k * (l1 - l2) * y ^ (l1 + l2)
theorem cappedSmoothFitPoly_def (r γ δ σ q a k y : ℝ) : cappedSmoothFitPoly r γ δ σ q a k y =
    let l1 := charExponentPos r γ δ σ; let l2 := charExponentNeg r γ δ σ
    smoothFitPoly r γ δ σ q a y - k * (l1 - l2) * y ^ (l1 + l2) := by rfl
/-- Scaled smooth-fit function `\tilde{g}_k(y) = y ^ (-λ₂) * g_k(y)` for the margin case. -/
def cappedSmoothFitPolyScaled (r γ δ σ q a k y : ℝ) : ℝ :=
  y ^ (-charExponentNeg r γ δ σ) * cappedSmoothFitPoly r γ δ σ q a k y
theorem cappedSmoothFitPolyScaled_def (r γ δ σ q a k y : ℝ) :
    cappedSmoothFitPolyScaled r γ δ σ q a k y =
      y ^ (-charExponentNeg r γ δ σ) * cappedSmoothFitPoly r γ δ σ q a k y := by rfl
/-- Expanded form of `cappedSmoothFitPolyScaled` for `0 < y`. -/
theorem cappedSmoothFitPolyScaled_eq_of_pos (r γ δ σ q a k : ℝ) {y : ℝ} (hy : 0 < y) :
    cappedSmoothFitPolyScaled r γ δ σ q a k y =
      let l1 := charExponentPos r γ δ σ; let l2 := charExponentNeg r γ δ σ
      (l1 - 1) * y ^ (l1 + 1 - l2) - (q / a) * l1 * y ^ (l1 - l2) +
        (1 - l2) * y + (q / a) * l2 - k * (l1 - l2) * y ^ l1 := by
  rw [cappedSmoothFitPolyScaled_def, cappedSmoothFitPoly_def]; dsimp only
  set l1 := charExponentPos r γ δ σ; set l2 := charExponentNeg r γ δ σ
  rw [mul_sub, ← smoothFitPolyScaled_def, smoothFitPolyScaled_eq_of_pos r γ δ σ q a hy]
  have h5 := rpow_neg_mul_rpow hy l2 (l1 + l2); rw [add_sub_cancel_right] at h5
  linear_combination -(k * (l1 - l2)) * h5

/-- Explicit continuation-region formula (`a < x < b`) in eq. `solution`. -/
def explicitContinuation (r γ δ σ q a b x : ℝ) : ℝ :=
  let mu := driftParam r γ δ σ; let d := Real.sqrt (discriminant r γ δ σ)
  ((b - q) / normConstC r γ δ σ a b) * (b ^ (mu / σ) * a ^ (-d / σ) *
    x ^ charExponentPos r γ δ σ - b ^ (mu / σ) * a ^ (d / σ) * x ^ charExponentNeg r γ δ σ)
theorem explicitContinuation_def (r γ δ σ q a b x : ℝ) : explicitContinuation r γ δ σ q a b x =
    let mu := driftParam r γ δ σ; let d := Real.sqrt (discriminant r γ δ σ)
    ((b - q) / normConstC r γ δ σ a b) * (b ^ (mu / σ) * a ^ (-d / σ) *
      x ^ charExponentPos r γ δ σ -
      b ^ (mu / σ) * a ^ (d / σ) * x ^ charExponentNeg r γ δ σ) := by rfl
/-- Explicit stock loan value function `f(x)` in eq. `solution`. -/
def explicitValue (r γ δ σ q a b x : ℝ) : ℝ :=
  if x ≤ a then 0 else if b ≤ x then x - q else explicitContinuation r γ δ σ q a b x
theorem explicitValue_def (r γ δ σ q a b x : ℝ) : explicitValue r γ δ σ q a b x =
    if x ≤ a then 0 else if b ≤ x then x - q else explicitContinuation r γ δ σ q a b x := by rfl
@[simp] theorem explicitValue_of_le {r γ δ σ q a b x : ℝ} (hxa : x ≤ a) :
    explicitValue r γ δ σ q a b x = 0 := by rw [explicitValue_def]; split_ifs; rfl
@[simp] theorem explicitValue_of_ge {r γ δ σ q a b x : ℝ} (hax : a < x) (hbx : b ≤ x) :
    explicitValue r γ δ σ q a b x = x - q := by rw [explicitValue_def]; split_ifs <;> linarith
theorem explicitValue_of_mem_Ioo {r γ δ σ q a b x : ℝ} (hax : a < x) (hxb : x < b) :
    explicitValue r γ δ σ q a b x = explicitContinuation r γ δ σ q a b x := by
  rw [explicitValue_def]; split_ifs <;> linarith
/-- Exercise barrier `b(0) = q * λ₁ / (λ₁ - 1)` without automatic termination (Prop. 4.3). -/
def noTermBarrier (r γ δ σ q : ℝ) : ℝ :=
  q * charExponentPos r γ δ σ / (charExponentPos r γ δ σ - 1)
theorem noTermBarrier_def (r γ δ σ q : ℝ) : noTermBarrier r γ δ σ q =
    q * charExponentPos r γ δ σ / (charExponentPos r γ δ σ - 1) := by rfl
/-- Stock loan value `f₀(x)` without automatic termination clause (Prop. 4.3). -/
def noTermValue (r γ δ σ q x : ℝ) : ℝ :=
  if noTermBarrier r γ δ σ q ≤ x then x - q
  else (noTermBarrier r γ δ σ q - q) * (x / noTermBarrier r γ δ σ q) ^ charExponentPos r γ δ σ
theorem noTermValue_def (r γ δ σ q x : ℝ) : noTermValue r γ δ σ q x =
    if noTermBarrier r γ δ σ q ≤ x then x - q else (noTermBarrier r γ δ σ q - q) *
      (x / noTermBarrier r γ δ σ q) ^ charExponentPos r γ δ σ := by rfl
@[simp] theorem noTermValue_of_ge {r γ δ σ q x : ℝ} (hx : noTermBarrier r γ δ σ q ≤ x) :
    noTermValue r γ δ σ q x = x - q := by rw [noTermValue_def]; split_ifs; rfl
theorem noTermValue_of_lt {r γ δ σ q x : ℝ} (hx : x < noTermBarrier r γ δ σ q) :
    noTermValue r γ δ σ q x = (noTermBarrier r γ δ σ q - q) *
      (x / noTermBarrier r γ δ σ q) ^ charExponentPos r γ δ σ := by
  rw [noTermValue_def]; split_ifs <;> linarith

/-- Continuation-region formula (`a < x < u`) with cap and margin (`solution11`/`solution12`). -/
def cappedContinuation (r γ δ σ q a u k x : ℝ) : ℝ :=
  let mu := driftParam r γ δ σ; let d := Real.sqrt (discriminant r γ δ σ)
  let c := normConstC r γ δ σ a u
  (k * a / c) * (a ^ (mu / σ) * u ^ (d / σ) * x ^ charExponentNeg r γ δ σ -
      a ^ (mu / σ) * u ^ (-d / σ) * x ^ charExponentPos r γ δ σ) +
    ((u - q) / c) * (u ^ (mu / σ) * a ^ (-d / σ) * x ^ charExponentPos r γ δ σ -
      u ^ (mu / σ) * a ^ (d / σ) * x ^ charExponentNeg r γ δ σ)
theorem cappedContinuation_def (r γ δ σ q a u k x : ℝ) : cappedContinuation r γ δ σ q a u k x =
    let mu := driftParam r γ δ σ; let d := Real.sqrt (discriminant r γ δ σ)
    let c := normConstC r γ δ σ a u
    (k * a / c) * (a ^ (mu / σ) * u ^ (d / σ) * x ^ charExponentNeg r γ δ σ -
        a ^ (mu / σ) * u ^ (-d / σ) * x ^ charExponentPos r γ δ σ) +
      ((u - q) / c) * (u ^ (mu / σ) * a ^ (-d / σ) * x ^ charExponentPos r γ δ σ -
        u ^ (mu / σ) * a ^ (d / σ) * x ^ charExponentNeg r γ δ σ) := by rfl
/-- Value function in eq. `solution11` (for `L ≥ b`). -/
def cappedValueHigh (r γ δ σ q a L b k x : ℝ) : ℝ :=
  if x ≤ a then k * x else if x < b then cappedContinuation r γ δ σ q a b k x
  else if x ≤ L then x - q else (L - q) * (x / L) ^ charExponentNeg r γ δ σ
theorem cappedValueHigh_def (r γ δ σ q a L b k x : ℝ) : cappedValueHigh r γ δ σ q a L b k x =
    if x ≤ a then k * x else if x < b then cappedContinuation r γ δ σ q a b k x
    else if x ≤ L then x - q else (L - q) * (x / L) ^ charExponentNeg r γ δ σ := by rfl
@[simp] theorem cappedValueHigh_of_le {r γ δ σ q a L b k x : ℝ} (hxa : x ≤ a) :
    cappedValueHigh r γ δ σ q a L b k x = k * x := by rw [cappedValueHigh_def]; split_ifs; rfl
theorem cappedValueHigh_of_mem_Ioo {r γ δ σ q a L b k x : ℝ} (hax : a < x) (hxb : x < b) :
    cappedValueHigh r γ δ σ q a L b k x = cappedContinuation r γ δ σ q a b k x := by
  rw [cappedValueHigh_def]; split_ifs <;> linarith
theorem cappedValueHigh_of_mem_Icc {r γ δ σ q a L b k x : ℝ} (hax : a < x) (hbx : b ≤ x)
    (hxL : x ≤ L) : cappedValueHigh r γ δ σ q a L b k x = x - q := by
  rw [cappedValueHigh_def]; split_ifs <;> linarith
theorem cappedValueHigh_of_gt {r γ δ σ q a L b k x : ℝ} (hax : a < x) (hbx : b ≤ x)
    (hLx : L < x) : cappedValueHigh r γ δ σ q a L b k x =
      (L - q) * (x / L) ^ charExponentNeg r γ δ σ := by
  rw [cappedValueHigh_def]; split_ifs <;> linarith
/-- Value function in eq. `solution12` (for `L < b`). -/
def cappedValueLow (r γ δ σ q a L k x : ℝ) : ℝ :=
  if x ≤ a then k * x else if x < L then cappedContinuation r γ δ σ q a L k x
  else (L - q) * (x / L) ^ charExponentNeg r γ δ σ
theorem cappedValueLow_def (r γ δ σ q a L k x : ℝ) : cappedValueLow r γ δ σ q a L k x =
    if x ≤ a then k * x else if x < L then cappedContinuation r γ δ σ q a L k x
    else (L - q) * (x / L) ^ charExponentNeg r γ δ σ := by rfl
@[simp] theorem cappedValueLow_of_le {r γ δ σ q a L k x : ℝ} (hxa : x ≤ a) :
    cappedValueLow r γ δ σ q a L k x = k * x := by rw [cappedValueLow_def]; split_ifs; rfl
theorem cappedValueLow_of_mem_Ioo {r γ δ σ q a L k x : ℝ} (hax : a < x) (hxL : x < L) :
    cappedValueLow r γ δ σ q a L k x = cappedContinuation r γ δ σ q a L k x := by
  rw [cappedValueLow_def]; split_ifs <;> linarith
theorem cappedValueLow_of_ge {r γ δ σ q a L k x : ℝ} (hax : a < x) (hLx : L ≤ x) :
    cappedValueLow r γ δ σ q a L k x = (L - q) * (x / L) ^ charExponentNeg r γ δ σ := by
  rw [cappedValueLow_def]; split_ifs <;> linarith
/-- Alternative `L > b` value function with `min x L - q` for `x ≥ b` (`equivalent31`). -/
def cappedValueHighAlt (r γ δ σ q a L b k x : ℝ) : ℝ :=
  if x ≤ a then k * x else if x < b then cappedContinuation r γ δ σ q a b k x else min x L - q
theorem cappedValueHighAlt_def (r γ δ σ q a L b k x : ℝ) :
    cappedValueHighAlt r γ δ σ q a L b k x = if x ≤ a then k * x
      else if x < b then cappedContinuation r γ δ σ q a b k x else min x L - q := by rfl
@[simp] theorem cappedValueHighAlt_of_le {r γ δ σ q a L b k x : ℝ} (hxa : x ≤ a) :
    cappedValueHighAlt r γ δ σ q a L b k x = k * x := by
  rw [cappedValueHighAlt_def]; split_ifs; rfl
theorem cappedValueHighAlt_of_mem_Ioo {r γ δ σ q a L b k x : ℝ} (hax : a < x) (hxb : x < b) :
    cappedValueHighAlt r γ δ σ q a L b k x = cappedContinuation r γ δ σ q a b k x := by
  rw [cappedValueHighAlt_def]; split_ifs <;> linarith
@[simp] theorem cappedValueHighAlt_of_ge {r γ δ σ q a L b k x : ℝ} (hax : a < x) (hbx : b ≤ x) :
    cappedValueHighAlt r γ δ σ q a L b k x = min x L - q := by
  rw [cappedValueHighAlt_def]; split_ifs <;> linarith
/-- Alternative `L ≤ b` value function with `L - q` for `x ≥ L` (`equivalent32`). -/
def cappedValueLowAlt (r γ δ σ q a L k x : ℝ) : ℝ :=
  if x ≤ a then k * x else if x < L then cappedContinuation r γ δ σ q a L k x else L - q
theorem cappedValueLowAlt_def (r γ δ σ q a L k x : ℝ) : cappedValueLowAlt r γ δ σ q a L k x =
    if x ≤ a then k * x else if x < L then cappedContinuation r γ δ σ q a L k x else L - q := by
  rfl
@[simp] theorem cappedValueLowAlt_of_le {r γ δ σ q a L k x : ℝ} (hxa : x ≤ a) :
    cappedValueLowAlt r γ δ σ q a L k x = k * x := by rw [cappedValueLowAlt_def]; split_ifs; rfl
theorem cappedValueLowAlt_of_mem_Ioo {r γ δ σ q a L k x : ℝ} (hax : a < x) (hxL : x < L) :
    cappedValueLowAlt r γ δ σ q a L k x = cappedContinuation r γ δ σ q a L k x := by
  rw [cappedValueLowAlt_def]; split_ifs <;> linarith
@[simp] theorem cappedValueLowAlt_of_ge {r γ δ σ q a L k x : ℝ} (hax : a < x) (hLx : L ≤ x) :
    cappedValueLowAlt r γ δ σ q a L k x = L - q := by
  rw [cappedValueLowAlt_def]; split_ifs <;> linarith

/-- Black–Scholes stock loan variational operator
`(1/2) * σ ^ 2 * x ^ 2 * f''(x) + (rTilde - δ) * x * f'(x) - rTilde * f(x)`. -/
def stockLoanOperator (r γ δ σ : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 / 2) * σ ^ 2 * x ^ 2 * deriv (deriv f) x + (rTilde r γ - δ) * x * deriv f x -
    rTilde r γ * f x
theorem stockLoanOperator_def (r γ δ σ : ℝ) (f : ℝ → ℝ) : stockLoanOperator r γ δ σ f =
    fun x ↦ (1 / 2) * σ ^ 2 * x ^ 2 * deriv (deriv f) x +
      (rTilde r γ - δ) * x * deriv f x - rTilde r γ * f x := by rfl
@[simp] theorem stockLoanOperator_apply (r γ δ σ : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    stockLoanOperator r γ δ σ f x = (1 / 2) * σ ^ 2 * x ^ 2 * deriv (deriv f) x +
      (rTilde r γ - δ) * x * deriv f x - rTilde r γ * f x := by rfl

end AnalyticFunctions

end Papers.arxiv_1005_1357
