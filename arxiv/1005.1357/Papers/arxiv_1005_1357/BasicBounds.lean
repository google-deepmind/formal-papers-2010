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

public import Papers.arxiv_1005_1357.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import TauCeti.Probability.BrownianMotion.ExponentialMartingale
public import TauCeti.Probability.BrownianMotion.Filtered

import PaperLib.Probability.OptimalStopping.BrownianOptionalSampling
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Probability.Martingale.Basic
import TauCeti.Probability.Process.HittingTime

/-!
# Parameter Identities, Proposition 3.1 Bounds, and Smooth-Fit ODE Analysis

Characteristic exponent identities (`\label{solve_lumda}`), Proposition 3.1 value bounds
(`max (x - q) 0 ≤ f(x) ≤ x`, `\label{inequality}`), ODE solutions for `stockLoanOperator`,
boundary values, smooth-fit equivalence (`\label{ysolution}`, `\label{sovle_b}`,
`\label{sovle_b1}`), and `C¹`/`C²` regularity of `explicitValue` for Jiang–Liang–Wu
(`arXiv:1005.1357v3`).
-/

public section
noncomputable section
namespace Papers.arxiv_1005_1357
open MeasureTheory ProbabilityTheory Set TauCeti.Probability Filter
open scoped NNReal Topology ENNReal

section ParameterIdentities

/-- Under the paper's parameter regime (`0 < δ ∧ 0 ≤ γ - r + δ` or `δ = 0 ∧ σ^2 / 2 < γ - r`),
the discounted log-Brownian drift `μ = driftParam r γ δ σ` is strictly negative. -/
theorem driftParam_neg {r γ δ σ : ℝ} (hσ : 0 < σ)
    (hreg : 0 < δ ∧ 0 ≤ γ - r + δ ∨ δ = 0 ∧ σ ^ 2 / 2 < γ - r) :
    driftParam r γ δ σ < 0 := by
  rw [driftParam_def]
  rcases hreg with ⟨_, h1⟩ | ⟨hδ, h2⟩
  · have h2 : 0 ≤ (γ - r + δ) / σ := div_nonneg h1 hσ.le
    linarith
  · have h3 : 0 < (γ - r + δ) / σ := div_pos (by linarith [sq_pos_of_pos hσ]) hσ
    linarith

/-- Algebraic completion-of-squares identity `Δ = (σ / 2 - (γ - r + δ) / σ) ^ 2 + 2 * δ`. -/
theorem discriminant_eq_sq_add_two_mul (r γ δ : ℝ) {σ : ℝ} (hσ : σ ≠ 0) :
    discriminant r γ δ σ = (σ / 2 - (γ - r + δ) / σ) ^ 2 + 2 * δ := by
  rw [discriminant_def, driftParam_def, lambdaParam_def]
  field_simp
  ring

/-- The characteristic discriminant `Δ = μ ^ 2 - 2 * λ` is strictly positive in the regime. -/
theorem discriminant_pos {r γ δ σ : ℝ} (hσ : 0 < σ)
    (hreg : 0 < δ ∧ 0 ≤ γ - r + δ ∨ δ = 0 ∧ σ ^ 2 / 2 < γ - r) :
    0 < discriminant r γ δ σ := by
  rw [discriminant_eq_sq_add_two_mul r γ δ hσ.ne']
  rcases hreg with ⟨hδ, _⟩ | ⟨rfl, hgr⟩
  · linarith [sq_nonneg (σ / 2 - (γ - r + δ) / σ)]
  · have hlt : σ / 2 - (γ - r + 0) / σ < 0 := by
      rw [add_zero, sub_lt_zero, div_lt_div_iff₀ (by positivity) hσ]
      nlinarith
    rw [mul_zero, add_zero]
    exact sq_pos_of_neg hlt

/-- The larger characteristic exponent `λ₁` strictly exceeds `1`. -/
theorem charExponentPos_gt_one {r γ δ σ : ℝ} (hσ : 0 < σ)
    (hreg : 0 < δ ∧ 0 ≤ γ - r + δ ∨ δ = 0 ∧ σ ^ 2 / 2 < γ - r) :
    1 < charExponentPos r γ δ σ := by
  rw [charExponentPos_def, lt_div_iff₀ hσ, one_mul, driftParam_def]
  have hΔ : discriminant r γ δ σ = (σ / 2 - (γ - r + δ) / σ) ^ 2 + 2 * δ :=
    discriminant_eq_sq_add_two_mul r γ δ hσ.ne'
  rcases hreg with ⟨hδ, _⟩ | ⟨rfl, hgr⟩
  · have hlt : (σ / 2 - (γ - r + δ) / σ) ^ 2 < discriminant r γ δ σ := by linarith
    have hs := Real.lt_sqrt_of_sq_lt hlt
    linarith
  · have hneg : σ / 2 - (γ - r + 0) / σ < 0 := by
      rw [add_zero, sub_lt_zero, div_lt_div_iff₀ (by positivity) hσ]
      nlinarith
    have hsqrt : 0 < Real.sqrt (discriminant r γ 0 σ) :=
      Real.sqrt_pos.mpr (discriminant_pos hσ (Or.inr ⟨rfl, hgr⟩))
    linarith

/-- For `0 < σ` and `0 < δ`, the smaller characteristic exponent satisfies `λ₂ < 1`. -/
theorem charExponentNeg_lt_one_of_pos (r γ : ℝ) {δ σ : ℝ} (hσ : 0 < σ) (hδ : 0 < δ) :
    charExponentNeg r γ δ σ < 1 := by
  rw [charExponentNeg_def, div_lt_iff₀ hσ, one_mul, driftParam_def]
  have hΔ : discriminant r γ δ σ = (σ / 2 - (γ - r + δ) / σ) ^ 2 + 2 * δ :=
    discriminant_eq_sq_add_two_mul r γ δ hσ.ne'
  have hlt : (-(σ / 2 - (γ - r + δ) / σ)) ^ 2 < discriminant r γ δ σ := by
    rw [neg_sq]; linarith
  have hs := Real.lt_sqrt_of_sq_lt hlt
  linarith

/-- In the paper's parameter regime, `charExponentNeg r γ δ σ ≤ 1`. -/
theorem charExponentNeg_le_one {r γ δ σ : ℝ} (hσ : 0 < σ)
    (hreg : 0 < δ ∧ 0 ≤ γ - r + δ ∨ δ = 0 ∧ σ ^ 2 / 2 < γ - r) :
    charExponentNeg r γ δ σ ≤ 1 := by
  rcases hreg with ⟨hδ, _⟩ | ⟨rfl, hgr⟩
  · exact (charExponentNeg_lt_one_of_pos r γ hσ hδ).le
  · rw [charExponentNeg_def, div_le_iff₀ hσ, one_mul, driftParam_def,
      discriminant_eq_sq_add_two_mul r γ 0 hσ.ne', mul_zero, add_zero, add_zero]
    have hneg : σ / 2 - (γ - r) / σ ≤ 0 := by
      rw [sub_nonpos, div_le_div_iff₀ (by positivity) hσ]
      nlinarith
    rw [Real.sqrt_sq_eq_abs, abs_of_nonpos hneg]
    linarith

/-- When `δ = 0` and `σ^2 / 2 < γ - r`, `charExponentPos r γ δ σ = 2 * (γ - r) / σ ^ 2`. -/
theorem charExponentPos_eq_of_delta_zero {r γ δ σ : ℝ} (hσ : 0 < σ) (hδ : δ = 0)
    (hgr : σ ^ 2 / 2 < γ - r) :
    charExponentPos r γ δ σ = 2 * (γ - r) / σ ^ 2 := by
  subst hδ
  rw [charExponentPos_def, driftParam_def, discriminant_eq_sq_add_two_mul r γ 0 hσ.ne',
    mul_zero, add_zero, add_zero]
  have hneg : σ / 2 - (γ - r) / σ ≤ 0 := by
    rw [sub_nonpos, div_le_div_iff₀ (by positivity) hσ]
    nlinarith
  rw [Real.sqrt_sq_eq_abs, abs_of_nonpos hneg]
  field_simp
  ring

/-- When `δ = 0` and `σ^2 / 2 < γ - r`, `charExponentNeg r γ δ σ = 1`. -/
theorem charExponentNeg_eq_one_of_delta_zero {r γ δ σ : ℝ} (hσ : 0 < σ) (hδ : δ = 0)
    (hgr : σ ^ 2 / 2 < γ - r) :
    charExponentNeg r γ δ σ = 1 := by
  subst hδ
  rw [charExponentNeg_def, driftParam_def, discriminant_eq_sq_add_two_mul r γ 0 hσ.ne',
    mul_zero, add_zero, add_zero]
  have hneg : σ / 2 - (γ - r) / σ ≤ 0 := by
    rw [sub_nonpos, div_le_div_iff₀ (by positivity) hσ]
    nlinarith
  rw [Real.sqrt_sq_eq_abs, abs_of_nonpos hneg]
  field_simp
  ring

/-- Vieta sum identity `λ₁ + λ₂ = 1 + 2 * (γ - r + δ) / σ ^ 2`. -/
theorem charExponentPos_add_charExponentNeg (r γ δ : ℝ) {σ : ℝ} (hσ : σ ≠ 0) :
    charExponentPos r γ δ σ + charExponentNeg r γ δ σ = 1 + 2 * (γ - r + δ) / σ ^ 2 := by
  rw [charExponentPos_def, charExponentNeg_def, driftParam_def]
  field_simp
  ring

private lemma sqrt_discriminant_sq {r γ δ σ : ℝ} (hΔ : 0 ≤ discriminant r γ δ σ) :
    Real.sqrt (discriminant r γ δ σ) ^ 2 = driftParam r γ δ σ ^ 2 - 2 * (γ - r) := by
  rw [Real.sq_sqrt hΔ, discriminant_def, lambdaParam_def]

private lemma sigma_mul_driftParam (r γ δ : ℝ) {σ : ℝ} (hσ : σ ≠ 0) :
    σ * driftParam r γ δ σ = -(σ ^ 2 / 2 + (γ - r + δ)) := by
  rw [driftParam_def]; field_simp

/-- Vieta product identity `λ₁ * λ₂ = 2 * λ / σ ^ 2` when `0 ≤ Δ`. -/
theorem charExponentPos_mul_charExponentNeg {r γ δ σ : ℝ} (hσ : σ ≠ 0)
    (hΔ : 0 ≤ discriminant r γ δ σ) :
    charExponentPos r γ δ σ * charExponentNeg r γ δ σ = 2 * lambdaParam r γ / σ ^ 2 := by
  set mu := driftParam r γ δ σ
  set d := Real.sqrt (discriminant r γ δ σ)
  have hsq : d ^ 2 = mu ^ 2 - 2 * (γ - r) := sqrt_discriminant_sq hΔ
  rw [charExponentPos_def, charExponentNeg_def, lambdaParam_def]
  change ((-mu + d) / σ) * ((-mu - d) / σ) = 2 * (γ - r) / σ ^ 2
  calc ((-mu + d) / σ) * ((-mu - d) / σ) = (mu ^ 2 - d ^ 2) / σ ^ 2 := by field_simp; ring
    _ = 2 * (γ - r) / σ ^ 2 := by rw [hsq]; ring

/-- Difference of characteristic exponents `λ₁ - λ₂ = 2 * √Δ / σ`. -/
theorem charExponentPos_sub_charExponentNeg (r γ δ : ℝ) {σ : ℝ} (hσ : σ ≠ 0) :
    charExponentPos r γ δ σ - charExponentNeg r γ δ σ =
      2 * Real.sqrt (discriminant r γ δ σ) / σ := by
  rw [charExponentPos_def, charExponentNeg_def]
  field_simp
  ring

/-- In the standing regime, `0 < λ₂ ↔ r < γ`. -/
theorem charExponentNeg_pos_iff {r γ δ σ : ℝ} (hσ : 0 < σ)
    (hreg : 0 < δ ∧ 0 ≤ γ - r + δ ∨ δ = 0 ∧ σ ^ 2 / 2 < γ - r) :
    0 < charExponentNeg r γ δ σ ↔ r < γ := by
  have h1 : 0 < charExponentPos r γ δ σ := zero_lt_one.trans (charExponentPos_gt_one hσ hreg)
  have hΔ : 0 ≤ discriminant r γ δ σ := (discriminant_pos hσ hreg).le
  have hmul := charExponentPos_mul_charExponentNeg hσ.ne' hΔ
  rw [lambdaParam_def] at hmul
  rw [← mul_pos_iff_of_pos_left h1, hmul, div_pos_iff_of_pos_right (sq_pos_of_pos hσ)]
  constructor <;> intro h <;> linarith

/-- In the standing regime, `λ₂ = 0 ↔ γ = r`. -/
theorem charExponentNeg_eq_zero_iff {r γ δ σ : ℝ} (hσ : 0 < σ)
    (hreg : 0 < δ ∧ 0 ≤ γ - r + δ ∨ δ = 0 ∧ σ ^ 2 / 2 < γ - r) :
    charExponentNeg r γ δ σ = 0 ↔ γ = r := by
  have h1 : charExponentPos r γ δ σ ≠ 0 := (zero_lt_one.trans (charExponentPos_gt_one hσ hreg)).ne'
  have hΔ : 0 ≤ discriminant r γ δ σ := (discriminant_pos hσ hreg).le
  have hmul := charExponentPos_mul_charExponentNeg hσ.ne' hΔ
  rw [lambdaParam_def] at hmul
  constructor
  · intro h
    have hz : 2 * (γ - r) / σ ^ 2 = 0 := by rw [← hmul, h, mul_zero]
    rw [div_eq_zero_iff, mul_eq_zero] at hz
    rcases hz with (h2 | hgr) | hσ0
    · norm_num at h2
    · linarith
    · exact absurd hσ0 (sq_pos_of_pos hσ).ne'
  · intro h
    have hz : charExponentPos r γ δ σ * charExponentNeg r γ δ σ = 0 := by
      rw [hmul, h, sub_self, mul_zero, zero_div]
    exact (mul_eq_zero.mp hz).resolve_left h1

/-- In the standing regime, `λ₂ < 0 ↔ γ < r`. -/
theorem charExponentNeg_neg_iff {r γ δ σ : ℝ} (hσ : 0 < σ)
    (hreg : 0 < δ ∧ 0 ≤ γ - r + δ ∨ δ = 0 ∧ σ ^ 2 / 2 < γ - r) :
    charExponentNeg r γ δ σ < 0 ↔ γ < r := by
  have h1 : 0 < charExponentPos r γ δ σ := zero_lt_one.trans (charExponentPos_gt_one hσ hreg)
  have hΔ : 0 ≤ discriminant r γ δ σ := (discriminant_pos hσ hreg).le
  have hmul := charExponentPos_mul_charExponentNeg hσ.ne' hΔ
  rw [lambdaParam_def] at hmul
  constructor
  · intro h
    have hneg : 2 * (γ - r) / σ ^ 2 < 0 := by
      rw [← hmul]
      exact mul_neg_of_pos_of_neg h1 h
    rw [div_neg_iff] at hneg
    rcases hneg with ⟨_, hσ2⟩ | ⟨h2, _⟩
    · exact absurd hσ2 (not_lt.mpr (sq_nonneg σ))
    · linarith
  · intro h
    have hneg : charExponentPos r γ δ σ * charExponentNeg r γ δ σ < 0 := by
      rw [hmul]
      exact div_neg_of_neg_of_pos (by linarith) (sq_pos_of_pos hσ)
    nlinarith

/-- Characteristic quadratic equation for `α = charExponentPos r γ δ σ`. -/
theorem charExponentPos_quadratic {r γ δ σ : ℝ} (hσ : σ ≠ 0)
    (hΔ : 0 ≤ discriminant r γ δ σ) :
    (1 / 2) * σ ^ 2 * charExponentPos r γ δ σ * (charExponentPos r γ δ σ - 1) +
      (rTilde r γ - δ) * charExponentPos r γ δ σ - rTilde r γ = 0 := by
  set mu := driftParam r γ δ σ
  set d := Real.sqrt (discriminant r γ δ σ)
  have hexp : (-mu + d) ^ 2 = 2 * mu ^ 2 - 2 * mu * d - 2 * (γ - r) := by
    linear_combination sqrt_discriminant_sq hΔ
  rw [charExponentPos_def, rTilde_def]
  change (1 / 2) * σ ^ 2 * ((-mu + d) / σ) * ((-mu + d) / σ - 1) +
      (r - γ - δ) * ((-mu + d) / σ) - (r - γ) = 0
  calc (1 / 2) * σ ^ 2 * ((-mu + d) / σ) * ((-mu + d) / σ - 1) +
        (r - γ - δ) * ((-mu + d) / σ) - (r - γ)
      = ((-mu + d) ^ 2 + (-(σ ^ 2) + 2 * (r - γ - δ)) * (-mu + d) / σ - 2 * (r - γ)) / 2 := by
          field_simp; ring
    _ = ((2 * mu ^ 2 - 2 * mu * d - 2 * (γ - r)) * σ +
          (-(σ ^ 2) + 2 * (r - γ - δ)) * (-mu + d) - 2 * (r - γ) * σ) / (2 * σ) := by
          rw [hexp]; field_simp
    _ = (2 * (mu - d) * (σ * mu + (σ ^ 2 / 2 + (γ - r + δ)))) / (2 * σ) := by ring
    _ = 0 := by rw [sigma_mul_driftParam r γ δ hσ]; ring

/-- Characteristic quadratic equation for `α = charExponentNeg r γ δ σ`. -/
theorem charExponentNeg_quadratic {r γ δ σ : ℝ} (hσ : σ ≠ 0)
    (hΔ : 0 ≤ discriminant r γ δ σ) :
    (1 / 2) * σ ^ 2 * charExponentNeg r γ δ σ * (charExponentNeg r γ δ σ - 1) +
      (rTilde r γ - δ) * charExponentNeg r γ δ σ - rTilde r γ = 0 := by
  set mu := driftParam r γ δ σ
  set d := Real.sqrt (discriminant r γ δ σ)
  have hexp : (-mu - d) ^ 2 = 2 * mu ^ 2 + 2 * mu * d - 2 * (γ - r) := by
    linear_combination sqrt_discriminant_sq hΔ
  rw [charExponentNeg_def, rTilde_def]
  change (1 / 2) * σ ^ 2 * ((-mu - d) / σ) * ((-mu - d) / σ - 1) +
      (r - γ - δ) * ((-mu - d) / σ) - (r - γ) = 0
  calc (1 / 2) * σ ^ 2 * ((-mu - d) / σ) * ((-mu - d) / σ - 1) +
        (r - γ - δ) * ((-mu - d) / σ) - (r - γ)
      = ((-mu - d) ^ 2 + (-(σ ^ 2) + 2 * (r - γ - δ)) * (-mu - d) / σ - 2 * (r - γ)) / 2 := by
          field_simp; ring
    _ = ((2 * mu ^ 2 + 2 * mu * d - 2 * (γ - r)) * σ +
          (-(σ ^ 2) + 2 * (r - γ - δ)) * (-mu - d) - 2 * (r - γ) * σ) / (2 * σ) := by
          rw [hexp]; field_simp
    _ = (2 * (mu + d) * (σ * mu + (σ ^ 2 / 2 + (γ - r + δ)))) / (2 * σ) := by ring
    _ = 0 := by rw [sigma_mul_driftParam r γ δ hσ]; ring

/-- Positivity of the normalization constant `normConstC r γ δ σ a b` for `0 < a < b`. -/
theorem normConstC_pos {r γ δ σ a b : ℝ} (ha : 0 < a) (hab : a < b) (hσ : 0 < σ)
    (hΔ : 0 < discriminant r γ δ σ) :
    0 < normConstC r γ δ σ a b := by
  rw [normConstC_def, sub_pos]
  have hb : 0 < b := ha.trans hab
  have h1 : a / b < 1 := (div_lt_one hb).mpr hab
  have h2 : 1 < b / a := (one_lt_div ha).mpr hab
  have hp : 0 < Real.sqrt (discriminant r γ δ σ) / σ := div_pos (Real.sqrt_pos.mpr hΔ) hσ
  exact Real.rpow_lt_rpow (div_nonneg ha.le hb.le) (h1.trans h2) hp

end ParameterIdentities

section Proposition31

private lemma isStoppingTime_top {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) : IsStoppingTime ℱ (fun _ ↦ (⊤ : WithTop ℝ≥0)) := fun t ↦ by
  simp

private lemma zero_le_withTop {u : WithTop ℝ≥0} : (0 : WithTop ℝ≥0) ≤ u := by
  cases u with
  | top => exact le_top
  | coe t => exact WithTop.coe_le_coe.mpr t.coe_nonneg

/-- Pathwise exponential-martingale domination of the stock-loan payoff on `{τ < τ_a}`. -/
theorem stockLoanPayoff_le_exponentialMartingale {Ω : Type*} {r γ δ σ q a x : ℝ}
    (hq : 0 < q) (hδ : 0 ≤ δ) (hx : 0 ≤ x) {W : ℝ≥0 → Ω → ℝ} {τ : Ω → WithTop ℝ≥0}
    {ω : Ω} (hlt : τ ω < lowerTerminationTime x r γ δ σ a W ω) :
    stockLoanPayoff r γ δ σ q a x W τ ω ≤
      x * exponentialMartingale σ W ((τ ω).untopD 0) ω := by
  rw [stockLoanPayoff_of_lt hlt]
  set t := (τ ω).untopD 0
  have hS_nn : 0 ≤ discountedStockPrice x r γ δ σ W t ω :=
    discountedStockPrice_nonneg hx r γ δ σ W t ω
  have hmax : max (discountedStockPrice x r γ δ σ W t ω - q) 0 ≤
      discountedStockPrice x r γ δ σ W t ω :=
    max_le (by linarith) hS_nn
  have hexp_eq : Real.exp (-(r - γ) * (t : ℝ)) * Real.exp ((r - γ - δ) * (t : ℝ)) =
      Real.exp (-δ * (t : ℝ)) := by
    rw [← Real.exp_add]; congr 1; ring
  calc Real.exp (-rTilde r γ * (t : ℝ)) * max (discountedStockPrice x r γ δ σ W t ω - q) 0
      ≤ Real.exp (-rTilde r γ * (t : ℝ)) * discountedStockPrice x r γ δ σ W t ω :=
        mul_le_mul_of_nonneg_left hmax (Real.exp_pos _).le
    _ = Real.exp (-(r - γ) * (t : ℝ)) *
          (x * Real.exp ((r - γ - δ) * (t : ℝ)) * exponentialMartingale σ W t ω) := by
        rw [rTilde_def, discountedStockPrice_apply,
          geometricBrownianMotion_eq_mul_exponentialMartingale]
    _ = x * (Real.exp (-(r - γ) * (t : ℝ)) * Real.exp ((r - γ - δ) * (t : ℝ))) *
          exponentialMartingale σ W t ω := by ring
    _ = x * Real.exp (-δ * (t : ℝ)) * exponentialMartingale σ W t ω := by rw [hexp_eq]
    _ ≤ x * 1 * exponentialMartingale σ W t ω := by
        have hexp : Real.exp (-δ * (t : ℝ)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [t.coe_nonneg])
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp hx)
          (exponentialMartingale_pos σ W t ω).le
    _ = x * exponentialMartingale σ W t ω := by rw [mul_one]

/-- Expected-payoff upper bound `E[stockLoanPayoff τ] ≤ x` for every stopping time `τ`. -/
theorem integral_stockLoanPayoff_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) [IsProbabilityMeasure P]
    (hcont : ∀ ω, Continuous (W · ω)) (r γ σ a : ℝ) {δ q x : ℝ}
    (hq : 0 < q) (hδ : 0 ≤ δ) (hx : 0 ≤ x) {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime ℱ τ) :
    ∫ ω, stockLoanPayoff r γ δ σ q a x W τ ω ∂P ≤ x := by
  by_cases hInt : Integrable (stockLoanPayoff r γ δ σ q a x W τ) P
  · let M : ℝ≥0 → Ω → ℝ := fun t ω ↦ x * exponentialMartingale σ W t ω
    have hM : Martingale M ℱ P := (hW.martingale_exponentialMartingale σ).smul x
    have hMcont : ∀ ω, Continuous (M · ω) := fun ω ↦ by
      simp_rw [M, exponentialMartingale_def]
      exact continuous_const.mul (Real.continuous_exp.comp
        (((continuous_const.mul (hcont ω)).sub
          ((continuous_const.mul NNReal.continuous_coe).div_const 2))))
    have hint_n : ∀ n : ℕ,
        Integrable (stoppedValue M (fun ω ↦ min (τ ω) ((n : ℝ≥0) : WithTop ℝ≥0))) P ∧
        ∫ ω, stoppedValue M (fun ω ↦ min (τ ω) ((n : ℝ≥0) : WithTop ℝ≥0)) ω ∂P =
          ∫ ω, M 0 ω ∂P := fun n ↦ by
      obtain ⟨Z, hZ_int, hZ_dom⟩ :=
        exists_integrable_bound_exponentialMartingale hW hcont σ (n : ℝ≥0)
      refine integral_stoppedValue_min_eq_of_dominated hM hMcont hτ (n : ℝ≥0)
        (hZ_int.const_mul x) (hZ_dom.mono fun ω hω t ht ↦ ?_)
      rw [show M t ω = x * exponentialMartingale σ W t ω from rfl, abs_mul, abs_of_nonneg hx]
      exact mul_le_mul_of_nonneg_left (hω t ht) hx
    have hM0 : ∫ ω, M 0 ω ∂P = x := by
      simp_rw [M, integral_const_mul, hW.toIsPreBrownianReal.integral_exponentialMartingale σ 0,
        mul_one]
    let f : ℕ → Ω → ℝ≥0∞ := fun n ω ↦
      ENNReal.ofReal (stoppedValue M (fun ω' ↦ min (τ ω') ((n : ℝ≥0) : WithTop ℝ≥0)) ω)
    have h_meas : ∀ n, AEMeasurable (f n) P := fun n ↦
      (hint_n n).1.aemeasurable.ennreal_ofReal
    have h_pt : ∀ ω,
        ENNReal.ofReal (stockLoanPayoff r γ δ σ q a x W τ ω) ≤
          liminf (fun n ↦ f n ω) atTop := fun ω ↦ by
      refine le_liminf_of_le (h := ?_)
      by_cases hlt : τ ω < lowerTerminationTime x r γ δ σ a W ω
      · have hne : τ ω ≠ ⊤ := ne_top_of_lt hlt
        obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hne
        obtain ⟨N, hN⟩ := exists_nat_ge t
        rw [Filter.eventually_atTop]
        refine ⟨N, fun n hn ↦ ENNReal.ofReal_le_ofReal ?_⟩
        have hmin : min (τ ω) ((n : ℝ≥0) : WithTop ℝ≥0) = (t : WithTop ℝ≥0) := by
          rw [← ht]
          exact min_eq_left (WithTop.coe_le_coe.mpr (hN.trans (Nat.cast_le.mpr hn)))
        have hstop : stoppedValue M (fun ω' ↦ min (τ ω') ((n : ℝ≥0) : WithTop ℝ≥0)) ω =
            x * exponentialMartingale σ W ((τ ω).untopD 0) ω := by
          change M (min (τ ω) ((n : ℝ≥0) : WithTop ℝ≥0)).untopA ω = _
          rw [hmin, ← ht, WithTop.untopD_coe]; rfl
        rw [hstop]
        exact stockLoanPayoff_le_exponentialMartingale hq hδ hx hlt
      · rw [stockLoanPayoff_of_le (not_lt.mp hlt)]
        exact Eventually.of_forall fun _ ↦ by simp
    have h_int_f : ∀ n, ∫⁻ ω, f n ω ∂P = ENNReal.ofReal x := fun n ↦ by
      have hnn : 0 ≤ᵐ[P] stoppedValue M (fun ω' ↦ min (τ ω') ((n : ℝ≥0) : WithTop ℝ≥0)) :=
        Eventually.of_forall fun ω ↦
          mul_nonneg hx (exponentialMartingale_pos σ W _ ω).le
      rw [← ofReal_integral_eq_lintegral_ofReal (hint_n n).1 hnn, (hint_n n).2, hM0]
    have h_le : ENNReal.ofReal (∫ ω, stockLoanPayoff r γ δ σ q a x W τ ω ∂P) ≤
        ENNReal.ofReal x := by
      have hnn : 0 ≤ᵐ[P] stockLoanPayoff r γ δ σ q a x W τ :=
        Eventually.of_forall (stockLoanPayoff_nonneg r γ δ σ q a x W τ)
      calc ENNReal.ofReal (∫ ω, stockLoanPayoff r γ δ σ q a x W τ ω ∂P)
          = ∫⁻ ω, ENNReal.ofReal (stockLoanPayoff r γ δ σ q a x W τ ω) ∂P :=
            ofReal_integral_eq_lintegral_ofReal hInt hnn
        _ ≤ ∫⁻ ω, liminf (fun n ↦ f n ω) atTop ∂P := lintegral_mono h_pt
        _ ≤ liminf (fun n ↦ ∫⁻ ω, f n ω ∂P) atTop := lintegral_liminf_le' h_meas
        _ = ENNReal.ofReal x := by simp_rw [h_int_f, liminf_const]
    exact (ENNReal.ofReal_le_ofReal_iff hx).mp h_le
  · rw [integral_undef hInt]
    exact hx

/-- The stopping-time expected payoff set defining `stockLoanValue` is bounded above by `x`. -/
theorem bddAbove_stockLoanValue_set {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) [IsProbabilityMeasure P]
    (hcont : ∀ ω, Continuous (W · ω)) (r γ σ a : ℝ) {δ q x : ℝ}
    (hq : 0 < q) (hδ : 0 ≤ δ) (hx : 0 ≤ x) :
    BddAbove {v : ℝ | ∃ τ : Ω → WithTop ℝ≥0,
      IsStoppingTime ℱ τ ∧ v = ∫ ω, stockLoanPayoff r γ δ σ q a x W τ ω ∂P} :=
  ⟨x, fun _ ⟨_, hτ, hv⟩ ↦ hv ▸ integral_stockLoanPayoff_le hW hcont r γ σ a hq hδ hx hτ⟩

/-- For `x ≤ a`, the stock loan is terminated immediately a.s., so `stockLoanValue = 0`. -/
theorem stockLoanValue_of_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (r γ δ σ q : ℝ) {a x : ℝ} (hxa : x ≤ a) :
    stockLoanValue ℱ P W r γ δ σ q a x = 0 := by
  rw [stockLoanValue_def]
  have hzero : ∀ τ : Ω → WithTop ℝ≥0,
      ∫ ω, stockLoanPayoff r γ δ σ q a x W τ ω ∂P = 0 := fun τ ↦ by
    have hae : stockLoanPayoff r γ δ σ q a x W τ =ᵐ[P] fun _ ↦ 0 := by
      filter_upwards [hW.toIsPreBrownianReal.ae_geometricBrownianMotion_zero x (r - γ - δ) σ]
        with ω hω
      have hhit : lowerTerminationTime x r γ δ σ a W ω ≤ 0 := by
        rw [lowerTerminationTime_apply]
        refine hittingAfter_le_of_mem le_rfl ?_
        rw [mem_Iic, discountedStockPrice_apply, hω]
        exact hxa
      exact stockLoanPayoff_of_le (hhit.trans zero_le_withTop)
    rw [integral_congr_ae hae, integral_zero]
  have hne : {v : ℝ | ∃ τ : Ω → WithTop ℝ≥0,
      IsStoppingTime ℱ τ ∧ v = ∫ ω, stockLoanPayoff r γ δ σ q a x W τ ω ∂P}.Nonempty :=
    ⟨0, ⟨fun _ ↦ ⊤, isStoppingTime_top ℱ, (hzero _).symm⟩⟩
  refine le_antisymm ?_ (le_csSup ⟨0, fun _ ⟨τ, _, hv⟩ ↦ (hv.trans (hzero τ)).le⟩
    ⟨fun _ ↦ ⊤, isStoppingTime_top ℱ, (hzero _).symm⟩)
  exact csSup_le hne fun _ ⟨τ, _, hv⟩ ↦ (hv.trans (hzero τ)).le

/-- Proposition 3.1 (`\label{inequality}`): `max (x - q) 0 ≤ f(x) ≤ x` for all `x ≥ 0`. -/
theorem prop_3_1_stockLoanValue_bounds {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) [IsProbabilityMeasure P]
    (hcont : ∀ ω, Continuous (W · ω)) (r γ σ : ℝ) {δ q a x : ℝ}
    (ha : 0 < a) (haq : a ≤ q) (hδ : 0 ≤ δ) (hx : 0 ≤ x) :
    max (x - q) 0 ≤ stockLoanValue ℱ P W r γ δ σ q a x ∧
      stockLoanValue ℱ P W r γ δ σ q a x ≤ x := by
  have hq : 0 < q := ha.trans_le haq
  have hbdd := bddAbove_stockLoanValue_set hW hcont r γ σ a hq hδ hx
  have hupper : stockLoanValue ℱ P W r γ δ σ q a x ≤ x := by
    rw [stockLoanValue_def]
    refine csSup_le ⟨∫ ω, stockLoanPayoff r γ δ σ q a x W (fun _ ↦ ⊤) ω ∂P,
      ⟨fun _ ↦ ⊤, isStoppingTime_top ℱ, rfl⟩⟩ ?_
    rintro _ ⟨τ, hτ, rfl⟩
    exact integral_stockLoanPayoff_le hW hcont r γ σ a hq hδ hx hτ
  refine ⟨?_, hupper⟩
  rcases le_or_gt x a with hxa | hax
  · rw [stockLoanValue_of_le hW r γ δ σ q hxa]
    exact max_le (by linarith) le_rfl
  · rw [stockLoanValue_def]
    have h0_val : ∫ ω, stockLoanPayoff r γ δ σ q a x W (fun _ ↦ ((0 : ℝ≥0) : WithTop ℝ≥0)) ω ∂P =
        max (x - q) 0 := by
      have hae : stockLoanPayoff r γ δ σ q a x W (fun _ ↦ ((0 : ℝ≥0) : WithTop ℝ≥0)) =ᵐ[P]
          fun _ ↦ max (x - q) 0 := by
        filter_upwards [hW.toIsPreBrownianReal.ae_geometricBrownianMotion_zero x (r - γ - δ) σ]
          with ω hω
        have hS0 : discountedStockPrice x r γ δ σ W 0 ω = x := by
          rw [discountedStockPrice_apply, hω]
        have hnot : ¬ (lowerTerminationTime x r γ δ σ a W ω ≤ ((0 : ℝ≥0) : WithTop ℝ≥0)) := by
          rw [lowerTerminationTime_apply, IsClosed.hittingAfter_le_iff isClosed_Iic
            (continuous_discountedStockPrice x r γ δ σ hcont ω)]
          rintro ⟨u, ⟨hu0, hu0'⟩, hua⟩
          have hu : u = 0 := le_antisymm hu0' hu0
          rw [hu, hS0] at hua
          exact absurd hua (not_le_of_gt hax)
        have hlt : ((0 : ℝ≥0) : WithTop ℝ≥0) <
            lowerTerminationTime x r γ δ σ a W ω := not_le.mp hnot
        rw [stockLoanPayoff_of_lt hlt, WithTop.untopD_coe, hS0]
        simp
      rw [integral_congr_ae hae, integral_const, smul_eq_mul, probReal_univ, one_mul]
    exact le_csSup hbdd ⟨fun _ ↦ ((0 : ℝ≥0) : WithTop ℝ≥0), isStoppingTime_const ℱ (0 : ℝ≥0),
      h0_val.symm⟩

end Proposition31

section ODEAndSmoothFit

private lemma rpow_pos_mul_sub {x a b : ℝ} (hx : 0 < x) :
    x ^ a * x ^ b = x ^ (a + b) := (Real.rpow_add hx a b).symm

private lemma rpow_one_mul {x : ℝ} (hx : 0 < x) (p : ℝ) : x * x ^ p = x ^ (p + 1) := by
  conv_lhs => arg 1; rw [← Real.rpow_one x]
  rw [rpow_pos_mul_sub hx, add_comm]

private lemma rpow_div_eq_mul_neg {a b p : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (b / a) ^ p = b ^ p * a ^ (-p) := by
  rw [Real.div_rpow hb.le ha.le, Real.rpow_neg ha.le, div_eq_mul_inv]

private lemma normConstC_eq_sub_rpow_div (r γ δ σ : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    normConstC r γ δ σ a b =
      (b / a) ^ (Real.sqrt (discriminant r γ δ σ) / σ) -
        (b / a) ^ (-(Real.sqrt (discriminant r γ δ σ) / σ)) := by
  rw [normConstC_def, ← inv_div b a, Real.inv_rpow (div_nonneg hb.le ha.le),
    ← Real.rpow_neg (div_nonneg hb.le ha.le)]

private lemma hasDerivAt_linear_rpow (C₁ C₂ α₁ α₂ : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ ↦ C₁ * y ^ α₁ + C₂ * y ^ α₂)
      (C₁ * α₁ * x ^ (α₁ - 1) + C₂ * α₂ * x ^ (α₂ - 1)) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ C₁ * y ^ α₁) (C₁ * (1 * α₁ * x ^ (α₁ - 1))) x :=
    ((hasDerivAt_id x).rpow_const (Or.inl hx.ne')).const_mul C₁
  have h2 : HasDerivAt (fun y : ℝ ↦ C₂ * y ^ α₂) (C₂ * (1 * α₂ * x ^ (α₂ - 1))) x :=
    ((hasDerivAt_id x).rpow_const (Or.inl hx.ne')).const_mul C₂
  convert h1.add h2 using 1
  ring

private lemma deriv_linear_rpow_eq (C₁ C₂ α₁ α₂ : ℝ) {x : ℝ} (hx : 0 < x) :
    deriv (fun y : ℝ ↦ C₁ * y ^ α₁ + C₂ * y ^ α₂) x =
      C₁ * α₁ * x ^ (α₁ - 1) + C₂ * α₂ * x ^ (α₂ - 1) :=
  (hasDerivAt_linear_rpow C₁ C₂ α₁ α₂ hx).deriv

private lemma stockLoanOperator_linear_rpow_of_eq (r γ δ σ C₁ C₂ α₁ α₂ : ℝ) {x : ℝ} (hx : 0 < x)
    (h1 : (1 / 2) * σ ^ 2 * α₁ * (α₁ - 1) + (rTilde r γ - δ) * α₁ - rTilde r γ = 0)
    (h2 : (1 / 2) * σ ^ 2 * α₂ * (α₂ - 1) + (rTilde r γ - δ) * α₂ - rTilde r γ = 0) :
    stockLoanOperator r γ δ σ (fun y ↦ C₁ * y ^ α₁ + C₂ * y ^ α₂) x = 0 := by
  rw [stockLoanOperator_apply]
  have hd1 : deriv (fun y : ℝ ↦ C₁ * y ^ α₁ + C₂ * y ^ α₂) x =
      C₁ * α₁ * x ^ (α₁ - 1) + C₂ * α₂ * x ^ (α₂ - 1) :=
    deriv_linear_rpow_eq C₁ C₂ α₁ α₂ hx
  have hev : deriv (fun y : ℝ ↦ C₁ * y ^ α₁ + C₂ * y ^ α₂) =ᶠ[𝓝 x]
      fun y : ℝ ↦ C₁ * α₁ * y ^ (α₁ - 1) + C₂ * α₂ * y ^ (α₂ - 1) := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact deriv_linear_rpow_eq C₁ C₂ α₁ α₂ hy
  have hd2 : deriv (deriv (fun y : ℝ ↦ C₁ * y ^ α₁ + C₂ * y ^ α₂)) x =
      C₁ * α₁ * (α₁ - 1) * x ^ (α₁ - 2) + C₂ * α₂ * (α₂ - 1) * x ^ (α₂ - 2) := by
    rw [hev.deriv_eq]
    have hd := deriv_linear_rpow_eq (C₁ * α₁) (C₂ * α₂) (α₁ - 1) (α₂ - 1) hx
    ring_nf at hd ⊢
    exact hd
  rw [hd1, hd2]
  have hx2_1 : x ^ 2 * x ^ (α₁ - 2) = x ^ α₁ := by
    rw [← Real.rpow_two x, rpow_pos_mul_sub hx]; congr 1; ring
  have hx2_2 : x ^ 2 * x ^ (α₂ - 2) = x ^ α₂ := by
    rw [← Real.rpow_two x, rpow_pos_mul_sub hx]; congr 1; ring
  have hx1_1 : x * x ^ (α₁ - 1) = x ^ α₁ := by rw [rpow_one_mul hx]; congr 1; ring
  have hx1_2 : x * x ^ (α₂ - 1) = x ^ α₂ := by rw [rpow_one_mul hx]; congr 1; ring
  linear_combination
    (1 / 2 * σ ^ 2 * C₁ * α₁ * (α₁ - 1)) * hx2_1 +
    (1 / 2 * σ ^ 2 * C₂ * α₂ * (α₂ - 1)) * hx2_2 +
    ((rTilde r γ - δ) * C₁ * α₁) * hx1_1 +
    ((rTilde r γ - δ) * C₂ * α₂) * hx1_2 +
    (C₁ * x ^ α₁) * h1 + (C₂ * x ^ α₂) * h2

/-- Any power `y ↦ y ^ α` with `α ∈ {λ₁, λ₂}` solves `stockLoanOperator f x = 0` on `0 < x`. -/
theorem stockLoanOperator_rpow (r γ δ : ℝ) {σ α x : ℝ} (hσ : σ ≠ 0)
    (hΔ : 0 ≤ discriminant r γ δ σ) (hx : 0 < x)
    (hα : α = charExponentPos r γ δ σ ∨ α = charExponentNeg r γ δ σ) :
    stockLoanOperator r γ δ σ (fun y ↦ y ^ α) x = 0 := by
  have hquad : (1 / 2) * σ ^ 2 * α * (α - 1) + (rTilde r γ - δ) * α - rTilde r γ = 0 := by
    rcases hα with rfl | rfl
    · exact charExponentPos_quadratic hσ hΔ
    · exact charExponentNeg_quadratic hσ hΔ
  have h := stockLoanOperator_linear_rpow_of_eq r γ δ σ 1 0 α α hx hquad hquad
  simpa using h

/-- Linear combinations `C₁ * y ^ λ₁ + C₂ * y ^ λ₂` solve `stockLoanOperator f x = 0`. -/
theorem stockLoanOperator_linear_rpow (r γ δ : ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    (hΔ : 0 ≤ discriminant r γ δ σ) (C₁ C₂ : ℝ) {x : ℝ} (hx : 0 < x) :
    stockLoanOperator r γ δ σ
      (fun y ↦ C₁ * y ^ charExponentPos r γ δ σ + C₂ * y ^ charExponentNeg r γ δ σ) x = 0 :=
  stockLoanOperator_linear_rpow_of_eq r γ δ σ C₁ C₂
    (charExponentPos r γ δ σ) (charExponentNeg r γ δ σ) hx
    (charExponentPos_quadratic hσ hΔ) (charExponentNeg_quadratic hσ hΔ)

/-- `explicitContinuation` solves `stockLoanOperator f x = 0` for `0 < x`. -/
theorem stockLoanOperator_explicitContinuation (r γ δ q a b : ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    (hΔ : 0 ≤ discriminant r γ δ σ) {x : ℝ} (hx : 0 < x) :
    stockLoanOperator r γ δ σ (explicitContinuation r γ δ σ q a b) x = 0 := by
  let mu := driftParam r γ δ σ
  let d := Real.sqrt (discriminant r γ δ σ)
  let c := normConstC r γ δ σ a b
  have hfun : explicitContinuation r γ δ σ q a b = fun y ↦
      ((b - q) / c * (b ^ (mu / σ) * a ^ (-d / σ))) * y ^ charExponentPos r γ δ σ +
        (-((b - q) / c * (b ^ (mu / σ) * a ^ (d / σ)))) * y ^ charExponentNeg r γ δ σ := by
    ext y; rw [explicitContinuation_def]; dsimp only [mu, d, c]; ring
  rw [hfun]
  exact stockLoanOperator_linear_rpow r γ δ hσ hΔ _ _ hx

/-- `cappedContinuation` solves `stockLoanOperator f x = 0` for `0 < x`. -/
theorem stockLoanOperator_cappedContinuation (r γ δ q a u k : ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    (hΔ : 0 ≤ discriminant r γ δ σ) {x : ℝ} (hx : 0 < x) :
    stockLoanOperator r γ δ σ (cappedContinuation r γ δ σ q a u k) x = 0 := by
  let mu := driftParam r γ δ σ
  let d := Real.sqrt (discriminant r γ δ σ)
  let c := normConstC r γ δ σ a u
  have hfun : cappedContinuation r γ δ σ q a u k = fun y ↦
      ((u - q) / c * (u ^ (mu / σ) * a ^ (-d / σ)) -
        (k * a / c) * (a ^ (mu / σ) * u ^ (-d / σ))) * y ^ charExponentPos r γ δ σ +
      ((k * a / c) * (a ^ (mu / σ) * u ^ (d / σ)) -
        (u - q) / c * (u ^ (mu / σ) * a ^ (d / σ))) * y ^ charExponentNeg r γ δ σ := by
    ext y; rw [cappedContinuation_def]; dsimp only [mu, d, c]; ring
  rw [hfun]
  exact stockLoanOperator_linear_rpow r γ δ hσ hΔ _ _ hx

/-- Action of `stockLoanOperator` on the exercise payoff `y ↦ y - q`. -/
theorem stockLoanOperator_affine_sub (r γ δ σ q x : ℝ) :
    stockLoanOperator r γ δ σ (fun y ↦ y - q) x = -(δ * x - rTilde r γ * q) := by
  rw [stockLoanOperator_apply]
  have hd1 : deriv (fun y : ℝ ↦ y - q) = fun _ ↦ (1 : ℝ) := by
    ext y; exact ((hasDerivAt_id y).sub_const q).deriv
  rw [hd1, deriv_const]
  ring

/-- On `q ≤ x` with `0 < q`, `stockLoanOperator (fun y ↦ y - q) x ≤ 0` in the standing regime. -/
theorem stockLoanOperator_affine_sub_nonpos {r γ δ σ q x : ℝ} (hq : 0 < q) (hqx : q ≤ x)
    (hσ : 0 < σ) (hreg : 0 < δ ∧ 0 ≤ γ - r + δ ∨ δ = 0 ∧ σ ^ 2 / 2 < γ - r) :
    stockLoanOperator r γ δ σ (fun y ↦ y - q) x ≤ 0 := by
  rw [stockLoanOperator_affine_sub, rTilde_def, neg_nonpos]
  rcases hreg with ⟨hδ, h1⟩ | ⟨hδ, h2⟩
  · have hdx : δ * q ≤ δ * x := mul_le_mul_of_nonneg_left hqx hδ.le
    nlinarith
  · rw [hδ, zero_mul, zero_sub]
    have : 0 < γ - r := by linarith [sq_pos_of_pos hσ]
    nlinarith

/-- Lower boundary condition `explicitContinuation ... a = 0` for `0 < a`. -/
theorem explicitContinuation_at_a (r γ δ σ q b : ℝ) {a : ℝ} (ha : 0 < a) :
    explicitContinuation r γ δ σ q a b a = 0 := by
  rw [explicitContinuation_def]
  dsimp only
  set mu := driftParam r γ δ σ
  set d := Real.sqrt (discriminant r γ δ σ)
  have h1 : a ^ (-d / σ) * a ^ charExponentPos r γ δ σ = a ^ (-mu / σ) := by
    rw [charExponentPos_def, rpow_pos_mul_sub ha]; congr 1; ring
  have h2 : a ^ (d / σ) * a ^ charExponentNeg r γ δ σ = a ^ (-mu / σ) := by
    rw [charExponentNeg_def, rpow_pos_mul_sub ha]; congr 1; ring
  rw [mul_assoc (b ^ (mu / σ)), h1, mul_assoc (b ^ (mu / σ)), h2, sub_self, mul_zero]

/-- Upper boundary condition `explicitContinuation ... b = b - q` for `0 < a < b`. -/
theorem explicitContinuation_at_b (r γ δ q : ℝ) {σ a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hσ : 0 < σ) (hΔ : 0 < discriminant r γ δ σ) :
    explicitContinuation r γ δ σ q a b b = b - q := by
  have hb : 0 < b := ha.trans hab
  have hc : normConstC r γ δ σ a b ≠ 0 := (normConstC_pos ha hab hσ hΔ).ne'
  rw [explicitContinuation_def]
  dsimp only
  set mu := driftParam r γ δ σ
  set d := Real.sqrt (discriminant r γ δ σ)
  have h1 : b ^ (mu / σ) * a ^ (-d / σ) * b ^ charExponentPos r γ δ σ = (b / a) ^ (d / σ) := by
    rw [mul_right_comm, charExponentPos_def, rpow_pos_mul_sub hb]
    have hexp : mu / σ + (-mu + d) / σ = d / σ := by ring
    rw [hexp, neg_div, ← rpow_div_eq_mul_neg ha hb]
  have h2 : b ^ (mu / σ) * a ^ (d / σ) * b ^ charExponentNeg r γ δ σ = (a / b) ^ (d / σ) := by
    rw [mul_right_comm, charExponentNeg_def, rpow_pos_mul_sub hb]
    have hexp : mu / σ + (-mu - d) / σ = -(d / σ) := by ring
    rw [hexp, mul_comm, ← neg_neg (d / σ), neg_neg, ← rpow_div_eq_mul_neg hb ha]
  rw [h1, h2, ← normConstC_def, div_mul_cancel₀ _ hc]

private lemma explicitContinuation_smoothFit_scaled_eq (r γ δ q : ℝ) {σ a b : ℝ}
    (ha : 0 < a) (hab : a < b) (hσ : 0 < σ) (hΔ : 0 < discriminant r γ δ σ) :
    (b / a) ^ ((charExponentPos r γ δ σ + charExponentNeg r γ δ σ) / 2) *
        (b * normConstC r γ δ σ a b * (deriv (explicitContinuation r γ δ σ q a b) b - 1)) =
      a * smoothFitPoly r γ δ σ q a (b / a) := by
  have hb : 0 < b := ha.trans hab
  have hc_pos : 0 < normConstC r γ δ σ a b := normConstC_pos ha hab hσ hΔ
  set l1 := charExponentPos r γ δ σ
  set l2 := charExponentNeg r γ δ σ
  set mu := driftParam r γ δ σ
  set d := Real.sqrt (discriminant r γ δ σ)
  set c := normConstC r γ δ σ a b
  set y := b / a
  have hy : 0 < y := div_pos hb ha
  have hd : deriv (explicitContinuation r γ δ σ q a b) b =
      ((b - q) / c) * (b ^ (mu / σ) * a ^ (-d / σ) * l1 * b ^ (l1 - 1) -
        b ^ (mu / σ) * a ^ (d / σ) * l2 * b ^ (l2 - 1)) := by
    let C₁ := (b - q) / c * (b ^ (mu / σ) * a ^ (-d / σ))
    let C₂ := -((b - q) / c * (b ^ (mu / σ) * a ^ (d / σ)))
    have hfun : explicitContinuation r γ δ σ q a b = fun x ↦ C₁ * x ^ l1 + C₂ * x ^ l2 := by
      ext x; rw [explicitContinuation_def]; dsimp only [C₁, C₂, mu, d, c, l1, l2]; ring
    rw [hfun, deriv_linear_rpow_eq C₁ C₂ l1 l2 hb]
    dsimp only [C₁, C₂]; ring
  have h1 : b ^ (mu / σ) * a ^ (-d / σ) * l1 * b ^ (l1 - 1) = b⁻¹ * l1 * y ^ (d / σ) := by
    have hb1 : b ^ (mu / σ) * b ^ (l1 - 1) = b⁻¹ * b ^ (d / σ) := by
      rw [rpow_pos_mul_sub hb, show mu / σ + (l1 - 1) = -1 + d / σ by
        simp only [l1, charExponentPos_def]; ring, ← rpow_pos_mul_sub hb, Real.rpow_neg_one]
    calc b ^ (mu / σ) * a ^ (-d / σ) * l1 * b ^ (l1 - 1)
        = (b ^ (mu / σ) * b ^ (l1 - 1)) * a ^ (-d / σ) * l1 := by ring
      _ = b⁻¹ * (b ^ (d / σ) * a ^ (-(d / σ))) * l1 := by rw [hb1, neg_div]; ring
      _ = b⁻¹ * l1 * y ^ (d / σ) := by rw [← rpow_div_eq_mul_neg ha hb]; ring
  have h2 : b ^ (mu / σ) * a ^ (d / σ) * l2 * b ^ (l2 - 1) = b⁻¹ * l2 * y ^ (-(d / σ)) := by
    have hb2 : b ^ (mu / σ) * b ^ (l2 - 1) = b⁻¹ * b ^ (-(d / σ)) := by
      rw [rpow_pos_mul_sub hb, show mu / σ + (l2 - 1) = -1 + -(d / σ) by
        simp only [l2, charExponentNeg_def]; ring, ← rpow_pos_mul_sub hb, Real.rpow_neg_one]
    have ha_neg : a ^ (d / σ) = a ^ (-(-(d / σ))) := by rw [neg_neg]
    calc b ^ (mu / σ) * a ^ (d / σ) * l2 * b ^ (l2 - 1)
        = (b ^ (mu / σ) * b ^ (l2 - 1)) * a ^ (d / σ) * l2 := by ring
      _ = b⁻¹ * (b ^ (-(d / σ)) * a ^ (-(-(d / σ)))) * l2 := by rw [hb2, ← ha_neg]; ring
      _ = b⁻¹ * l2 * y ^ (-(d / σ)) := by rw [← rpow_div_eq_mul_neg ha hb]; ring
  have hc_y : c = y ^ (d / σ) - y ^ (-(d / σ)) := normConstC_eq_sub_rpow_div r γ δ σ ha hb
  have hm1 : y ^ ((l1 + l2) / 2) * y ^ (d / σ) = y ^ l1 := by
    rw [rpow_pos_mul_sub hy]; congr 1
    simp only [l1, l2, charExponentPos_def, charExponentNeg_def, d]; ring
  have hm2 : y ^ ((l1 + l2) / 2) * y ^ (-(d / σ)) = y ^ l2 := by
    rw [rpow_pos_mul_sub hy]; congr 1
    simp only [l1, l2, charExponentPos_def, charExponentNeg_def, d]; ring
  rw [hd, h1, h2]
  have hbc : b * c * ((b - q) / c * (b⁻¹ * l1 * y ^ (d / σ) - b⁻¹ * l2 * y ^ (-(d / σ))) - 1) =
      (b - q) * (l1 * y ^ (d / σ) - l2 * y ^ (-(d / σ))) - b * c := by
    have hc0 : c ≠ 0 := hc_pos.ne'
    have hb0 : b ≠ 0 := hb.ne'
    field_simp
  rw [hbc, hc_y, smoothFitPoly_def]
  have hba : b = a * y := (mul_div_cancel₀ b ha.ne').symm
  dsimp only
  calc y ^ ((l1 + l2) / 2) *
        ((b - q) * (l1 * y ^ (d / σ) - l2 * y ^ (-(d / σ))) -
          b * (y ^ (d / σ) - y ^ (-(d / σ))))
      = (a * y - q) * (l1 * (y ^ ((l1 + l2) / 2) * y ^ (d / σ)) -
          l2 * (y ^ ((l1 + l2) / 2) * y ^ (-(d / σ)))) -
          a * y * (y ^ ((l1 + l2) / 2) * y ^ (d / σ) -
            y ^ ((l1 + l2) / 2) * y ^ (-(d / σ))) := by
        rw [hba]; ring
    _ = (a * y - q) * (l1 * y ^ l1 - l2 * y ^ l2) - a * y * (y ^ l1 - y ^ l2) := by
        rw [hm1, hm2]
    _ = a * ((l1 - 1) * (y * y ^ l1) - (q / a) * l1 * y ^ l1 +
          (1 - l2) * (y * y ^ l2) + (q / a) * l2 * y ^ l2) := by
        field_simp [ha.ne']; ring
    _ = a * ((l1 - 1) * y ^ (l1 + 1) - (q / a) * l1 * y ^ l1 +
          (1 - l2) * y ^ (l2 + 1) + (q / a) * l2 * y ^ l2) := by
        rw [rpow_one_mul hy l1, rpow_one_mul hy l2]

/-- Smooth-fit equivalence at `b`: `f'(b) = 1 ↔ smoothFitPoly ... (b / a) = 0`. -/
theorem deriv_explicitContinuation_at_b_eq_one_iff (r γ δ q : ℝ) {σ a b : ℝ}
    (ha : 0 < a) (hab : a < b) (hσ : 0 < σ) (hΔ : 0 < discriminant r γ δ σ) :
    deriv (explicitContinuation r γ δ σ q a b) b = 1 ↔
      smoothFitPoly r γ δ σ q a (b / a) = 0 := by
  have hb : 0 < b := ha.trans hab
  have hc_pos : 0 < normConstC r γ δ σ a b := normConstC_pos ha hab hσ hΔ
  have hm_pos : 0 < (b / a) ^ ((charExponentPos r γ δ σ + charExponentNeg r γ δ σ) / 2) :=
    Real.rpow_pos_of_pos (div_pos hb ha) _
  have hscaled := explicitContinuation_smoothFit_scaled_eq r γ δ q ha hab hσ hΔ
  constructor
  · intro hd
    have h0 : a * smoothFitPoly r γ δ σ q a (b / a) = 0 := by
      rw [← hscaled, hd, sub_self, mul_zero, mul_zero]
    exact (mul_eq_zero.mp h0).resolve_left ha.ne'
  · intro hp
    have h0 : (b / a) ^ ((charExponentPos r γ δ σ + charExponentNeg r γ δ σ) / 2) *
        (b * normConstC r γ δ σ a b * (deriv (explicitContinuation r γ δ σ q a b) b - 1)) = 0 := by
      rw [hscaled, hp, mul_zero]
    have h1 := (mul_eq_zero.mp h0).resolve_left hm_pos.ne'
    have h2 := (mul_eq_zero.mp h1).resolve_left (mul_pos hb hc_pos).ne'
    linarith

/-- Lower boundary value `cappedContinuation ... a = k * a` for `0 < a < u`. -/
theorem cappedContinuation_at_a (r γ δ q k : ℝ) {σ a u : ℝ} (ha : 0 < a) (hau : a < u)
    (hσ : 0 < σ) (hΔ : 0 < discriminant r γ δ σ) :
    cappedContinuation r γ δ σ q a u k a = k * a := by
  have hu : 0 < u := ha.trans hau
  have hc : normConstC r γ δ σ a u ≠ 0 := (normConstC_pos ha hau hσ hΔ).ne'
  have hexp_eq : cappedContinuation r γ δ σ q a u k a =
      (k * a / normConstC r γ δ σ a u) *
        (a ^ (driftParam r γ δ σ / σ) * u ^ (Real.sqrt (discriminant r γ δ σ) / σ) *
          a ^ charExponentNeg r γ δ σ -
        a ^ (driftParam r γ δ σ / σ) * u ^ (-Real.sqrt (discriminant r γ δ σ) / σ) *
          a ^ charExponentPos r γ δ σ) +
      explicitContinuation r γ δ σ q a u a := by
    rw [cappedContinuation_def, explicitContinuation_def]
  rw [hexp_eq, explicitContinuation_at_a r γ δ σ q u ha, add_zero]
  set mu := driftParam r γ δ σ
  set d := Real.sqrt (discriminant r γ δ σ)
  have h1 : a ^ (mu / σ) * u ^ (d / σ) * a ^ charExponentNeg r γ δ σ = (u / a) ^ (d / σ) := by
    rw [mul_right_comm, charExponentNeg_def, rpow_pos_mul_sub ha]
    have hexp : mu / σ + (-mu - d) / σ = -(d / σ) := by ring
    rw [hexp, mul_comm, ← neg_neg (d / σ), neg_neg, ← rpow_div_eq_mul_neg ha hu]
  have h2 : a ^ (mu / σ) * u ^ (-d / σ) * a ^ charExponentPos r γ δ σ = (a / u) ^ (d / σ) := by
    rw [mul_right_comm, charExponentPos_def, rpow_pos_mul_sub ha]
    have hexp : mu / σ + (-mu + d) / σ = d / σ := by ring
    rw [hexp, neg_div, ← rpow_div_eq_mul_neg hu ha]
  rw [h1, h2, ← normConstC_def, div_mul_cancel₀ _ hc]

/-- Upper boundary value `cappedContinuation ... u = u - q` for `0 < a < u`. -/
theorem cappedContinuation_at_u (r γ δ q k : ℝ) {σ a u : ℝ} (ha : 0 < a) (hau : a < u)
    (hσ : 0 < σ) (hΔ : 0 < discriminant r γ δ σ) :
    cappedContinuation r γ δ σ q a u k u = u - q := by
  have hu : 0 < u := ha.trans hau
  have hexp_eq : cappedContinuation r γ δ σ q a u k u =
      (k * a / normConstC r γ δ σ a u) *
        (a ^ (driftParam r γ δ σ / σ) * u ^ (Real.sqrt (discriminant r γ δ σ) / σ) *
          u ^ charExponentNeg r γ δ σ -
        a ^ (driftParam r γ δ σ / σ) * u ^ (-Real.sqrt (discriminant r γ δ σ) / σ) *
          u ^ charExponentPos r γ δ σ) +
      explicitContinuation r γ δ σ q a u u := by
    rw [cappedContinuation_def, explicitContinuation_def]
  rw [hexp_eq, explicitContinuation_at_b r γ δ q ha hau hσ hΔ]
  set mu := driftParam r γ δ σ
  set d := Real.sqrt (discriminant r γ δ σ)
  have h1 : u ^ (d / σ) * u ^ charExponentNeg r γ δ σ = u ^ (-mu / σ) := by
    rw [charExponentNeg_def, rpow_pos_mul_sub hu]; congr 1; ring
  have h2 : u ^ (-d / σ) * u ^ charExponentPos r γ δ σ = u ^ (-mu / σ) := by
    rw [charExponentPos_def, rpow_pos_mul_sub hu]; congr 1; ring
  rw [mul_assoc (a ^ (mu / σ)), h1, mul_assoc (a ^ (mu / σ)), h2, sub_self, mul_zero, zero_add]

/-- Smooth-fit equivalence at `b` with margin `k`:
`deriv (cappedContinuation ...) b = 1 ↔ cappedSmoothFitPoly ... (b / a) = 0`. -/
theorem deriv_cappedContinuation_at_b_eq_one_iff (r γ δ q k : ℝ) {σ a b : ℝ}
    (ha : 0 < a) (hab : a < b) (hσ : 0 < σ) (hΔ : 0 < discriminant r γ δ σ) :
    deriv (cappedContinuation r γ δ σ q a b k) b = 1 ↔
      cappedSmoothFitPoly r γ δ σ q a k (b / a) = 0 := by
  have hb : 0 < b := ha.trans hab
  have hc_pos : 0 < normConstC r γ δ σ a b := normConstC_pos ha hab hσ hΔ
  set l1 := charExponentPos r γ δ σ
  set l2 := charExponentNeg r γ δ σ
  set mu := driftParam r γ δ σ
  set d := Real.sqrt (discriminant r γ δ σ)
  set c := normConstC r γ δ σ a b
  set y := b / a
  have hy : 0 < y := div_pos hb ha
  let g1 : ℝ → ℝ := fun x ↦ (k * a / c) *
    (a ^ (mu / σ) * b ^ (d / σ) * x ^ l2 - a ^ (mu / σ) * b ^ (-d / σ) * x ^ l1)
  have hg1_lin : g1 = fun x ↦ (k * a / c * (a ^ (mu / σ) * b ^ (d / σ))) * x ^ l2 +
      (-(k * a / c * (a ^ (mu / σ) * b ^ (-d / σ)))) * x ^ l1 := by
    ext x; dsimp only [g1]; ring
  have hec_lin : explicitContinuation r γ δ σ q a b = fun x ↦
      ((b - q) / c * (b ^ (mu / σ) * a ^ (-d / σ))) * x ^ l1 +
        (-((b - q) / c * (b ^ (mu / σ) * a ^ (d / σ)))) * x ^ l2 := by
    ext x; rw [explicitContinuation_def]; dsimp only [mu, d, c, l1, l2]; ring
  have hsplit : cappedContinuation r γ δ σ q a b k =
      fun x ↦ g1 x + explicitContinuation r γ δ σ q a b x := by
    ext x; rw [cappedContinuation_def, explicitContinuation_def]
  have hd_sum : deriv (cappedContinuation r γ δ σ q a b k) b =
      deriv g1 b + deriv (explicitContinuation r γ δ σ q a b) b := by
    rw [hsplit]
    exact deriv_add (hg1_lin ▸ (hasDerivAt_linear_rpow _ _ l2 l1 hb).differentiableAt)
      (hec_lin ▸ (hasDerivAt_linear_rpow _ _ l1 l2 hb).differentiableAt)
  have hg1_simp : b * c * deriv g1 b = -k * a * (l1 - l2) * y ^ ((l1 + l2) / 2) := by
    have hb1 : b ^ (d / σ) * b ^ (l2 - 1) = b⁻¹ * b ^ (-mu / σ) := by
      rw [rpow_pos_mul_sub hb, show d / σ + (l2 - 1) = -1 + (-mu / σ) by
        simp only [l2, charExponentNeg_def]; ring, ← rpow_pos_mul_sub hb, Real.rpow_neg_one]
    have hb2 : b ^ (-d / σ) * b ^ (l1 - 1) = b⁻¹ * b ^ (-mu / σ) := by
      rw [rpow_pos_mul_sub hb, show -d / σ + (l1 - 1) = -1 + (-mu / σ) by
        simp only [l1, charExponentPos_def]; ring, ← rpow_pos_mul_sub hb, Real.rpow_neg_one]
    have hay : y ^ ((l1 + l2) / 2) = a ^ (mu / σ) * b ^ (-mu / σ) := by
      have hexp : (l1 + l2) / 2 = -(mu / σ) := by
        simp only [l1, l2, charExponentPos_def, charExponentNeg_def]; ring
      rw [hexp, show y = b / a from rfl, rpow_div_eq_mul_neg ha hb, neg_neg, mul_comm,
        show -mu / σ = -(mu / σ) by ring]
    rw [hg1_lin, deriv_linear_rpow_eq _ _ l2 l1 hb]
    have h1' : a ^ (mu / σ) * b ^ (d / σ) * l2 * b ^ (l2 - 1) =
        b⁻¹ * l2 * (a ^ (mu / σ) * b ^ (-mu / σ)) := by
      calc a ^ (mu / σ) * b ^ (d / σ) * l2 * b ^ (l2 - 1)
          = a ^ (mu / σ) * l2 * (b ^ (d / σ) * b ^ (l2 - 1)) := by ring
        _ = b⁻¹ * l2 * (a ^ (mu / σ) * b ^ (-mu / σ)) := by rw [hb1]; ring
    have h2' : a ^ (mu / σ) * b ^ (-d / σ) * l1 * b ^ (l1 - 1) =
        b⁻¹ * l1 * (a ^ (mu / σ) * b ^ (-mu / σ)) := by
      calc a ^ (mu / σ) * b ^ (-d / σ) * l1 * b ^ (l1 - 1)
          = a ^ (mu / σ) * l1 * (b ^ (-d / σ) * b ^ (l1 - 1)) := by ring
        _ = b⁻¹ * l1 * (a ^ (mu / σ) * b ^ (-mu / σ)) := by rw [hb2]; ring
    have hcomb : k * a / c * (a ^ (mu / σ) * b ^ (d / σ)) * l2 * b ^ (l2 - 1) +
        -(k * a / c * (a ^ (mu / σ) * b ^ (-d / σ))) * l1 * b ^ (l1 - 1) =
        k * a / c * (b⁻¹ * (l2 - l1) * (a ^ (mu / σ) * b ^ (-mu / σ))) := by
      calc k * a / c * (a ^ (mu / σ) * b ^ (d / σ)) * l2 * b ^ (l2 - 1) +
            -(k * a / c * (a ^ (mu / σ) * b ^ (-d / σ))) * l1 * b ^ (l1 - 1)
          = k * a / c * (a ^ (mu / σ) * b ^ (d / σ) * l2 * b ^ (l2 - 1) -
              a ^ (mu / σ) * b ^ (-d / σ) * l1 * b ^ (l1 - 1)) := by ring
        _ = k * a / c * (b⁻¹ * (l2 - l1) * (a ^ (mu / σ) * b ^ (-mu / σ))) := by
            rw [h1', h2']; ring
    rw [hcomb, ← hay]
    have hc0 : c ≠ 0 := hc_pos.ne'
    have hb0 : b ≠ 0 := hb.ne'
    field_simp
    ring
  have hm_pos : 0 < y ^ ((l1 + l2) / 2) := Real.rpow_pos_of_pos hy _
  have hm_sq : y ^ ((l1 + l2) / 2) * y ^ ((l1 + l2) / 2) = y ^ (l1 + l2) := by
    rw [rpow_pos_mul_sub hy]; congr 1; ring
  have hscaled_ec := explicitContinuation_smoothFit_scaled_eq r γ δ q ha hab hσ hΔ
  have hscaled : y ^ ((l1 + l2) / 2) *
      (b * c * (deriv (cappedContinuation r γ δ σ q a b k) b - 1)) =
      a * cappedSmoothFitPoly r γ δ σ q a k y := by
    rw [hd_sum, cappedSmoothFitPoly_def]
    dsimp only
    calc y ^ ((l1 + l2) / 2) *
          (b * c * (deriv g1 b + deriv (explicitContinuation r γ δ σ q a b) b - 1))
        = y ^ ((l1 + l2) / 2) * (b * c * deriv g1 b) +
            y ^ ((l1 + l2) / 2) * (b * c * (deriv (explicitContinuation r γ δ σ q a b) b - 1)) := by
          ring
      _ = -k * a * (l1 - l2) * (y ^ ((l1 + l2) / 2) * y ^ ((l1 + l2) / 2)) +
            a * smoothFitPoly r γ δ σ q a y := by
          rw [hg1_simp, hscaled_ec]; ring
      _ = a * (smoothFitPoly r γ δ σ q a y - k * (l1 - l2) * y ^ (l1 + l2)) := by
          rw [hm_sq]; ring
  constructor
  · intro hd
    have h0 : a * cappedSmoothFitPoly r γ δ σ q a k y = 0 := by
      rw [← hscaled, hd, sub_self, mul_zero, mul_zero]
    exact (mul_eq_zero.mp h0).resolve_left ha.ne'
  · intro hp
    have h0 : y ^ ((l1 + l2) / 2) *
        (b * c * (deriv (cappedContinuation r γ δ σ q a b k) b - 1)) = 0 := by
      rw [hscaled, hp, mul_zero]
    have h1' := (mul_eq_zero.mp h0).resolve_left hm_pos.ne'
    have h2' := (mul_eq_zero.mp h1').resolve_left (mul_pos hb hc_pos).ne'
    linarith

private lemma contDiffOn_explicitContinuation (r γ δ σ q a b : ℝ) (n : WithTop ℕ∞) :
    ContDiffOn ℝ n (explicitContinuation r γ δ σ q a b) (Ioi 0) := by
  let mu := driftParam r γ δ σ
  let d := Real.sqrt (discriminant r γ δ σ)
  let c := normConstC r γ δ σ a b
  let C₁ := (b - q) / c * (b ^ (mu / σ) * a ^ (-d / σ))
  let C₂ := (b - q) / c * (b ^ (mu / σ) * a ^ (d / σ))
  have hfun : explicitContinuation r γ δ σ q a b =
      fun x ↦ C₁ * x ^ charExponentPos r γ δ σ - C₂ * x ^ charExponentNeg r γ δ σ := by
    ext x; rw [explicitContinuation_def]; dsimp only [C₁, C₂, mu, d, c]; ring
  rw [hfun]
  refine (contDiffOn_const.mul ?_).sub (contDiffOn_const.mul ?_)
  · intro x hx; exact (contDiffAt_id.rpow_const_of_ne (ne_of_gt hx)).contDiffWithinAt
  · intro x hx; exact (contDiffAt_id.rpow_const_of_ne (ne_of_gt hx)).contDiffWithinAt

/-- Continuity of `explicitValue` on `(0, ∞)` when `0 < a < b`, `0 < σ`, `0 < Δ`. -/
theorem explicitValue_continuous_on_Ioi (r γ δ q : ℝ) {σ a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hσ : 0 < σ) (hΔ : 0 < discriminant r γ δ σ) :
    ContinuousOn (explicitValue r γ δ σ q a b) (Ioi 0) := by
  have h1 : ContinuousOn (explicitValue r γ δ σ q a b) (Iic a) :=
    continuousOn_const.congr fun x hx ↦ explicitValue_of_le hx
  have h2 : ContinuousOn (explicitValue r γ δ σ q a b) (Icc a b) := by
    have hec : ContinuousOn (explicitContinuation r γ δ σ q a b) (Icc a b) :=
      (contDiffOn_explicitContinuation r γ δ σ q a b 0).continuousOn.mono fun x hx ↦
        ha.trans_le hx.1
    refine hec.congr fun x hx ↦ ?_
    rcases eq_or_lt_of_le hx.1 with rfl | hax
    · rw [explicitValue_of_le le_rfl, explicitContinuation_at_a r γ δ σ q b ha]
    · rcases eq_or_lt_of_le hx.2 with rfl | hxb
      · rw [explicitValue_of_ge hax le_rfl, explicitContinuation_at_b r γ δ q ha hab hσ hΔ]
      · exact explicitValue_of_mem_Ioo hax hxb
  have h3 : ContinuousOn (explicitValue r γ δ σ q a b) (Ici b) :=
    ((continuous_id.sub continuous_const : Continuous fun y : ℝ ↦ y - q).continuousOn).congr
      fun x hx ↦ explicitValue_of_ge (hab.trans_le hx) hx
  have huniv : Iic a ∪ (Icc a b ∪ Ici b) = (univ : Set ℝ) := by
    rw [Icc_union_Ici_eq_Ici hab.le, Iic_union_Ici]
  have hcont : ContinuousOn (explicitValue r γ δ σ q a b) univ :=
    huniv ▸ h1.union_of_isClosed (h2.union_of_isClosed h3 isClosed_Icc isClosed_Ici)
      isClosed_Iic (isClosed_Icc.union isClosed_Ici)
  exact hcont.mono (subset_univ _)

/-- `explicitValue` is `C²` away from `{a, b}` on `(0, ∞)`. -/
theorem explicitValue_contDiffOn_off (r γ δ σ q a b : ℝ) :
    ContDiffOn ℝ 2 (explicitValue r γ δ σ q a b) (Ioi 0 \ {a, b}) := by
  refine contDiffOn_of_locally_contDiffOn fun x hx ↦ ?_
  have hxa : x ≠ a := fun h ↦ hx.2 (Or.inl h)
  have hxb : x ≠ b := fun h ↦ hx.2 (Or.inr h)
  rcases lt_or_gt_of_ne hxa with hlt_a | hgt_a
  · refine ⟨Iio a, isOpen_Iio, hlt_a, (contDiffOn_const (c := (0 : ℝ))).congr fun y hy ↦ ?_⟩
    exact explicitValue_of_le hy.2.le
  · rcases lt_or_gt_of_ne hxb with hlt_b | hgt_b
    · refine ⟨Ioo a b, isOpen_Ioo, ⟨hgt_a, hlt_b⟩, ?_⟩
      have hsub : (Ioi 0 \ {a, b}) ∩ Ioo a b ⊆ Ioi 0 := fun _ hy ↦ hy.1.1
      exact ((contDiffOn_explicitContinuation r γ δ σ q a b 2).mono hsub).congr fun y hy ↦
        explicitValue_of_mem_Ioo hy.2.1 hy.2.2
    · refine ⟨Ioi a ∩ Ioi b, isOpen_Ioi.inter isOpen_Ioi, ⟨hgt_a, hgt_b⟩, ?_⟩
      exact ((contDiff_id.sub contDiff_const).contDiffOn).congr fun y hy ↦
        explicitValue_of_ge hy.2.1 hy.2.2.le

/-- `explicitValue` has derivative `1` at `b` under the smooth-fit equation. -/
theorem hasDerivAt_explicitValue_at_b (r γ δ q : ℝ) {σ a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hσ : 0 < σ) (hΔ : 0 < discriminant r γ δ σ)
    (hfit : smoothFitPoly r γ δ σ q a (b / a) = 0) :
    HasDerivAt (explicitValue r γ δ σ q a b) 1 b := by
  have hb : 0 < b := ha.trans hab
  have hdiff_ec : DifferentiableAt ℝ (explicitContinuation r γ δ σ q a b) b :=
    ((contDiffOn_explicitContinuation r γ δ σ q a b 1).contDiffAt
      (Ioi_mem_nhds hb)).differentiableAt one_ne_zero
  have hd_ec : deriv (explicitContinuation r γ δ σ q a b) b = 1 :=
    (deriv_explicitContinuation_at_b_eq_one_iff r γ δ q ha hab hσ hΔ).mpr hfit
  have h_ec : HasDerivAt (explicitContinuation r γ δ σ q a b) 1 b := by
    rw [← hd_ec]; exact hdiff_ec.hasDerivAt
  have h_left : HasDerivWithinAt (explicitValue r γ δ σ q a b) 1 (Icc a b) b := by
    refine h_ec.hasDerivWithinAt.congr (fun x hx ↦ ?_) ?_
    · rcases eq_or_lt_of_le hx.1 with rfl | hax
      · rw [explicitValue_of_le le_rfl, explicitContinuation_at_a r γ δ σ q b ha]
      · rcases eq_or_lt_of_le hx.2 with rfl | hxb
        · rw [explicitValue_of_ge hax le_rfl, explicitContinuation_at_b r γ δ q ha hab hσ hΔ]
        · exact explicitValue_of_mem_Ioo hax hxb
    · rw [explicitValue_of_ge hab le_rfl, explicitContinuation_at_b r γ δ q ha hab hσ hΔ]
  have h_right : HasDerivWithinAt (explicitValue r γ δ σ q a b) 1 (Ici b) b := by
    refine ((hasDerivAt_id b).sub_const q).hasDerivWithinAt.congr (fun x hx ↦ ?_) ?_
    · exact explicitValue_of_ge (hab.trans_le hx) hx
    · exact explicitValue_of_ge hab le_rfl
  have h_union := h_left.union h_right
  rw [Icc_union_Ici_eq_Ici hab.le] at h_union
  exact h_union.hasDerivAt (Ici_mem_nhds hab)

/-- `explicitValue` is `C¹` across `b`, i.e., `ContDiffOn ℝ 1` on `(0, ∞) \ {a}`. -/
theorem explicitValue_contDiffOn_C1_at_b (r γ δ q : ℝ) {σ a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hσ : 0 < σ) (hΔ : 0 < discriminant r γ δ σ)
    (hfit : smoothFitPoly r γ δ σ q a (b / a) = 0) :
    ContDiffOn ℝ 1 (explicitValue r γ δ σ q a b) (Ioi 0 \ {a}) := by
  have hc_lt : ContDiffOn ℝ 1 (explicitValue r γ δ σ q a b) (Ioo 0 a) :=
    (contDiffOn_const (c := (0 : ℝ))).congr fun x hx ↦ explicitValue_of_le hx.2.le
  have hc_gt : ContDiffOn ℝ 1 (explicitValue r γ δ σ q a b) (Ioi a) := by
    rw [contDiffOn_one_iff_derivWithin isOpen_Ioi.uniqueDiffOn]
    have hdiff : DifferentiableOn ℝ (explicitValue r γ δ σ q a b) (Ioi a) := fun x hx ↦ by
      rcases lt_trichotomy x b with hxb | rfl | hbx
      · have hec : DifferentiableAt ℝ (explicitContinuation r γ δ σ q a b) x :=
          ((contDiffOn_explicitContinuation r γ δ σ q a b 1).contDiffAt
            (Ioi_mem_nhds (ha.trans hx))).differentiableAt one_ne_zero
        exact (hec.congr_of_eventuallyEq (by
          filter_upwards [Ioo_mem_nhds hx hxb] with y hy
          exact explicitValue_of_mem_Ioo hy.1 hy.2)).differentiableWithinAt
      · exact (hasDerivAt_explicitValue_at_b r γ δ q ha hab hσ hΔ
          hfit).differentiableAt.differentiableWithinAt
      · have haff : DifferentiableAt ℝ (fun y : ℝ ↦ y - q) x :=
          ((hasDerivAt_id x).sub_const q).differentiableAt
        exact (haff.congr_of_eventuallyEq (by
          filter_upwards [Ioi_mem_nhds hbx] with y hy
          exact explicitValue_of_ge (hab.trans hy) hy.le)).differentiableWithinAt
    refine ⟨hdiff, ?_⟩
    have hderiv_eq : ∀ x ∈ Ioi a, derivWithin (explicitValue r γ δ σ q a b) (Ioi a) x =
        if x ≤ b then deriv (explicitContinuation r γ δ σ q a b) x else 1 := fun x hx ↦ by
      rw [derivWithin_of_isOpen isOpen_Ioi hx]
      rcases lt_trichotomy x b with hxb | rfl | hbx
      · rw [ite_eq_left_iff.mpr fun hn ↦ (hn hxb.le).elim]
        exact (EventuallyEq.deriv_eq (by
          filter_upwards [Ioo_mem_nhds hx hxb] with y hy
          exact explicitValue_of_mem_Ioo hy.1 hy.2))
      · rw [ite_eq_left_iff.mpr fun hn ↦ (hn le_rfl).elim,
          (hasDerivAt_explicitValue_at_b r γ δ q ha hab hσ hΔ hfit).deriv,
          (deriv_explicitContinuation_at_b_eq_one_iff r γ δ q ha hab hσ hΔ).mpr hfit]
      · rw [ite_eq_right_iff.mpr fun hle ↦ (hbx.not_ge hle).elim]
        have hev : explicitValue r γ δ σ q a b =ᶠ[𝓝 x] fun y ↦ y - q := by
          filter_upwards [Ioi_mem_nhds hbx] with y hy
          exact explicitValue_of_ge (hab.trans hy) hy.le
        rw [hev.deriv_eq]
        exact ((hasDerivAt_id x).sub_const q).deriv
    have hd_cont_ec : ContinuousOn (deriv (explicitContinuation r γ δ σ q a b)) (Icc a b) := by
      have hc0 : ContDiffOn ℝ (0 : WithTop ℕ∞) (deriv (explicitContinuation r γ δ σ q a b))
          (Ioi 0) :=
        ((contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi).mp
          (contDiffOn_explicitContinuation r γ δ σ q a b
            (((0 : ℕ∞) : WithTop ℕ∞) + 1))).2.2
      exact (contDiffOn_zero.mp hc0).mono fun y hy ↦ ha.trans_le hy.1
    have hcont_left : ContinuousOn
        (fun x ↦ if x ≤ b then deriv (explicitContinuation r γ δ σ q a b) x else 1) (Icc a b) :=
      hd_cont_ec.congr fun x hx ↦ ite_eq_left_iff.mpr fun hn ↦ (hn hx.2).elim
    have hcont_right : ContinuousOn
        (fun x ↦ if x ≤ b then deriv (explicitContinuation r γ δ σ q a b) x else 1) (Ici b) :=
      continuousOn_const.congr fun x hx ↦ by
        rcases eq_or_lt_of_le hx with rfl | hbx
        · rw [ite_eq_left_iff.mpr fun hn ↦ (hn le_rfl).elim,
            (deriv_explicitContinuation_at_b_eq_one_iff r γ δ q ha hab hσ hΔ).mpr hfit]
        · rw [ite_eq_right_iff.mpr fun hle ↦ (hbx.not_ge hle).elim]
    have hcont_union := (hcont_left.union_of_isClosed hcont_right isClosed_Icc isClosed_Ici).mono
      (show Ioi a ⊆ Icc a b ∪ Ici b by rw [Icc_union_Ici_eq_Ici hab.le]; exact Ioi_subset_Ici_self)
    exact hcont_union.congr hderiv_eq
  have heq : Ioi 0 \ {a} = Ioo 0 a ∪ Ioi a := by
    ext x; simp only [Set.mem_sdiff, mem_Ioi, mem_union, mem_Ioo]
    constructor
    · rintro ⟨hx0, hxa⟩; exact (lt_or_gt_of_ne hxa).imp (fun h ↦ ⟨hx0, h⟩) id
    · rintro (⟨hx0, hxa⟩ | hax)
      · exact ⟨hx0, hxa.ne⟩
      · exact ⟨ha.trans hax, hax.ne'⟩
  rw [heq]
  exact hc_lt.union_of_isOpen hc_gt isOpen_Ioo isOpen_Ioi

end ODEAndSmoothFit

end Papers.arxiv_1005_1357
