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
public import Mathlib.Analysis.Convex.Function

import Papers.arxiv_1005_1357.BasicBounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Smooth-Fit Barrier Convexity, Existence, and Uniqueness

Convexity of the scaled smooth-fit polynomial `\tilde{g}(y)` on `[q / a, ∞)`, positivity and
nonnegativity of `marginBoundFun`, counterexample at `a = q`, and existence and uniqueness of the
endogenous exercise barrier `optimalBarrier` (`b = a * y* > q`) for Jiang–Liang–Wu
(`arXiv:1005.1357v3`).

## Source correspondence (`Revision_to_CMA.tex`)

* Appendix Lemma 9.1 (`\label{AL}`, `\label{Adx1}`): `marginBoundFun_nonneg`,
  `marginBoundFun_pos_of_gt`, `lemma_6_1_smoothFitPolyScaled_convexOn`.
* `\label{solution_exist}`, `\label{solution_exist2}`: `prop_4_1_eq_a_q_counterexample`,
  `prop_4_1_4_2_existsUnique_barrier`, `optimalBarrier`.
-/

public section
noncomputable section
namespace Papers.arxiv_1005_1357
open Set

section Lemma61

/-- Standing exponent bounds in the paper's parameter regime: `1 < λ₁`, `λ₂ ≤ 1`, and
`1 ≤ λ₁ + λ₂`. -/
theorem standing_exponent_props {r γ δ σ : ℝ} (hσ : 0 < σ)
    (hreg : 0 < δ ∧ 0 ≤ γ - r + δ ∨ δ = 0 ∧ σ ^ 2 / 2 < γ - r) :
    1 < charExponentPos r γ δ σ ∧ charExponentNeg r γ δ σ ≤ 1 ∧
      1 ≤ charExponentPos r γ δ σ + charExponentNeg r γ δ σ := by
  refine ⟨charExponentPos_gt_one hσ hreg, charExponentNeg_le_one hσ hreg, ?_⟩
  rw [charExponentPos_add_charExponentNeg r γ δ hσ.ne']
  have hnonneg : 0 ≤ γ - r + δ := by
    rcases hreg with ⟨_, h⟩ | ⟨rfl, h⟩
    · exact h
    · linarith [sq_pos_of_pos hσ]
  linarith [div_nonneg (mul_nonneg two_pos.le hnonneg) (sq_nonneg σ)]

private lemma marginBoundFun_eq_split {r γ δ σ q a y : ℝ} (hσ : 0 < σ)
    (hreg : 0 < δ ∧ 0 ≤ γ - r + δ ∨ δ = 0 ∧ σ ^ 2 / 2 < γ - r) (hy : 0 < y) :
    let l1 := charExponentPos r γ δ σ
    let l2 := charExponentNeg r γ δ σ
    marginBoundFun r γ δ σ q a y =
      y ^ (-l2) * (((l1 + 1 - l2) / l1) * (y - q / a) +
        (q / a) * ((l1 + l2 - 1) / (l1 * (l1 - 1)))) := by
  intro l1 l2
  obtain ⟨hl1, _, _⟩ := standing_exponent_props hσ hreg
  have h1 : l1 ≠ 0 := (zero_lt_one.trans hl1).ne'
  have h1' : l1 - 1 ≠ 0 := (sub_pos.mpr hl1).ne'
  rw [marginBoundFun_def]
  dsimp only
  have hy1 : y ^ (1 - l2) = y ^ (-l2) * y := by
    rw [sub_eq_neg_add, Real.rpow_add hy, Real.rpow_one]
  rw [hy1]
  field_simp; ring

/-- Explicit value of `marginBoundFun` at `y = q / a`. -/
theorem marginBoundFun_at_div {r γ δ σ q a : ℝ} (ha : 0 < a) (hq : 0 < q) (hσ : 0 < σ)
    (hreg : 0 < δ ∧ 0 ≤ γ - r + δ ∨ δ = 0 ∧ σ ^ 2 / 2 < γ - r) :
    let l1 := charExponentPos r γ δ σ
    let l2 := charExponentNeg r γ δ σ
    marginBoundFun r γ δ σ q a (q / a) =
      (q / a) ^ (-l2) * (q / a) * ((l1 + l2 - 1) / (l1 * (l1 - 1))) := by
  intro l1 l2
  rw [marginBoundFun_eq_split hσ hreg (div_pos hq ha), sub_self, mul_zero, zero_add, ← mul_assoc]

/-- Strict positivity of `marginBoundFun r γ δ σ q a y` for `q / a < y` in the standing regime. -/
theorem marginBoundFun_pos_of_gt {r γ δ σ q a y : ℝ} (ha : 0 < a) (haq : a ≤ q) (hσ : 0 < σ)
    (hreg : 0 < δ ∧ 0 ≤ γ - r + δ ∨ δ = 0 ∧ σ ^ 2 / 2 < γ - r) (hy : q / a < y) :
    0 < marginBoundFun r γ δ σ q a y := by
  obtain ⟨hl1, hl2, hsum⟩ := standing_exponent_props hσ hreg
  have hqa : 0 < q / a := div_pos (ha.trans_le haq) ha
  have hy_pos : 0 < y := hqa.trans hy
  rw [marginBoundFun_eq_split hσ hreg hy_pos]
  have ht1 : 0 < ((charExponentPos r γ δ σ + 1 - charExponentNeg r γ δ σ) /
      charExponentPos r γ δ σ) * (y - q / a) :=
    mul_pos (div_pos (by linarith) (zero_lt_one.trans hl1)) (sub_pos.mpr hy)
  have ht2 : 0 ≤ (q / a) * ((charExponentPos r γ δ σ + charExponentNeg r γ δ σ - 1) /
      (charExponentPos r γ δ σ * (charExponentPos r γ δ σ - 1))) :=
    mul_nonneg hqa.le (div_nonneg (sub_nonneg.mpr hsum)
      (mul_pos (zero_lt_one.trans hl1) (sub_pos.mpr hl1)).le)
  exact mul_pos (Real.rpow_pos_of_pos hy_pos _) (add_pos_of_pos_of_nonneg ht1 ht2)

/-- Nonnegativity of `marginBoundFun r γ δ σ q a y` for `q / a ≤ y` in the standing regime. -/
theorem marginBoundFun_nonneg {r γ δ σ q a y : ℝ} (ha : 0 < a) (haq : a ≤ q) (hσ : 0 < σ)
    (hreg : 0 < δ ∧ 0 ≤ γ - r + δ ∨ δ = 0 ∧ σ ^ 2 / 2 < γ - r) (hy : q / a ≤ y) :
    0 ≤ marginBoundFun r γ δ σ q a y := by
  rcases eq_or_lt_of_le hy with rfl | hlt
  · obtain ⟨hl1, _, hsum⟩ := standing_exponent_props hσ hreg
    have hqa : 0 < q / a := div_pos (ha.trans_le haq) ha
    rw [marginBoundFun_at_div ha (ha.trans_le haq) hσ hreg]
    exact mul_nonneg (mul_nonneg (Real.rpow_pos_of_pos hqa _).le hqa.le)
      (div_nonneg (sub_nonneg.mpr hsum) (mul_pos (zero_lt_one.trans hl1) (sub_pos.mpr hl1)).le)
  · exact (marginBoundFun_pos_of_gt ha haq hσ hreg hlt).le

private def smoothFitPolyScaledDeriv1 (r γ δ σ q a y : ℝ) : ℝ :=
  let l1 := charExponentPos r γ δ σ; let l2 := charExponentNeg r γ δ σ
  (l1 - 1) * (l1 + 1 - l2) * y ^ (l1 - l2) -
    (q / a) * l1 * (l1 - l2) * y ^ (l1 - l2 - 1) + (1 - l2)

private lemma smoothFitPolyScaledDeriv1_def (r γ δ σ q a y : ℝ) :
    smoothFitPolyScaledDeriv1 r γ δ σ q a y =
      let l1 := charExponentPos r γ δ σ; let l2 := charExponentNeg r γ δ σ
      (l1 - 1) * (l1 + 1 - l2) * y ^ (l1 - l2) -
        (q / a) * l1 * (l1 - l2) * y ^ (l1 - l2 - 1) + (1 - l2) := rfl

private lemma hasDerivAt_smoothFitPolyScaled (r γ δ σ q a : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (smoothFitPolyScaled r γ δ σ q a)
      (smoothFitPolyScaledDeriv1 r γ δ σ q a y) y := by
  set l1 := charExponentPos r γ δ σ; set l2 := charExponentNeg r γ δ σ
  have h1 : HasDerivAt (fun z : ℝ ↦ (l1 - 1) * z ^ (l1 + 1 - l2))
      ((l1 - 1) * (1 * (l1 + 1 - l2) * y ^ (l1 + 1 - l2 - 1))) y :=
    ((hasDerivAt_id y).rpow_const (Or.inl hy.ne')).const_mul (l1 - 1)
  have h2 : HasDerivAt (fun z : ℝ ↦ (q / a) * l1 * z ^ (l1 - l2))
      ((q / a) * l1 * (1 * (l1 - l2) * y ^ (l1 - l2 - 1))) y :=
    ((hasDerivAt_id y).rpow_const (Or.inl hy.ne')).const_mul ((q / a) * l1)
  have h3 := ((hasDerivAt_id y).const_mul (1 - l2)).add_const ((q / a) * l2)
  have hf : HasDerivAt (fun z : ℝ ↦ (l1 - 1) * z ^ (l1 + 1 - l2) -
      (q / a) * l1 * z ^ (l1 - l2) + (1 - l2) * z + (q / a) * l2)
      (smoothFitPolyScaledDeriv1 r γ δ σ q a y) y := by
    convert (h1.sub h2).add h3 using 1
    · ext z; simp only [Pi.add_apply, Pi.sub_apply, id_eq]; ring
    · rw [smoothFitPolyScaledDeriv1_def, show l1 + 1 - l2 - 1 = l1 - l2 by ring]; ring
  exact hf.congr_of_eventuallyEq (Filter.Eventually.mono (Ioi_mem_nhds hy) fun z hz ↦
    smoothFitPolyScaled_eq_of_pos r γ δ σ q a hz)

private lemma hasDerivAt_smoothFitPolyScaledDeriv1 {r γ δ σ q a : ℝ} (hσ : 0 < σ)
    (hreg : 0 < δ ∧ 0 ≤ γ - r + δ ∨ δ = 0 ∧ σ ^ 2 / 2 < γ - r) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (smoothFitPolyScaledDeriv1 r γ δ σ q a)
      ((charExponentPos r γ δ σ - charExponentNeg r γ δ σ) * charExponentPos r γ δ σ *
        (charExponentPos r γ δ σ - 1) * y ^ (charExponentPos r γ δ σ - 2) *
        marginBoundFun r γ δ σ q a y) y := by
  obtain ⟨hl1, _, _⟩ := standing_exponent_props hσ hreg
  have hl1_ne : charExponentPos r γ δ σ ≠ 0 := (zero_lt_one.trans hl1).ne'
  have hl1_sub_ne : charExponentPos r γ δ σ - 1 ≠ 0 := (sub_pos.mpr hl1).ne'
  set l1 := charExponentPos r γ δ σ; set l2 := charExponentNeg r γ δ σ
  have h1 := ((hasDerivAt_id y).rpow_const (p := l1 - l2) (Or.inl hy.ne')).const_mul
    ((l1 - 1) * (l1 + 1 - l2))
  have h2 := ((hasDerivAt_id y).rpow_const (p := l1 - l2 - 1) (Or.inl hy.ne')).const_mul
    ((q / a) * l1 * (l1 - l2))
  have hfun : smoothFitPolyScaledDeriv1 r γ δ σ q a = fun z ↦
      (l1 - 1) * (l1 + 1 - l2) * z ^ (l1 - l2) -
        (q / a) * l1 * (l1 - l2) * z ^ (l1 - l2 - 1) + (1 - l2) := by
    ext z; exact smoothFitPolyScaledDeriv1_def r γ δ σ q a z
  rw [hfun]
  convert (h1.sub h2).add_const (1 - l2) using 1
  · ext z; simp only [Pi.sub_apply, id_eq]
  · simp only [id_eq]
    rw [marginBoundFun_def]; dsimp only
    have hy1 : y ^ (l1 - 2) * y ^ (1 - l2) = y ^ (l1 - l2 - 1) := by
      rw [← Real.rpow_add hy]; congr 1; ring
    have hy2 : y ^ (l1 - 2) * y ^ (-l2) = y ^ (l1 - l2 - 1 - 1) := by
      rw [← Real.rpow_add hy]; congr 1; ring
    calc (l1 - l2) * l1 * (l1 - 1) * y ^ (l1 - 2) *
          ((l1 + 1 - l2) / l1 * y ^ (1 - l2) -
            (q / a) * ((l1 - 1 - l2) / (l1 - 1)) * y ^ (-l2))
        = (l1 - l2) * l1 * (l1 - 1) * ((l1 + 1 - l2) / l1) *
            (y ^ (l1 - 2) * y ^ (1 - l2)) -
          (l1 - l2) * l1 * (l1 - 1) * ((q / a) * ((l1 - 1 - l2) / (l1 - 1))) *
            (y ^ (l1 - 2) * y ^ (-l2)) := by ring
      _ = (l1 - l2) * l1 * (l1 - 1) * ((l1 + 1 - l2) / l1) * y ^ (l1 - l2 - 1) -
          (l1 - l2) * l1 * (l1 - 1) * ((q / a) * ((l1 - 1 - l2) / (l1 - 1))) *
            y ^ (l1 - l2 - 1 - 1) := by rw [hy1, hy2]
      _ = (l1 - 1) * (l1 + 1 - l2) * (1 * (l1 - l2) * y ^ (l1 - l2 - 1)) -
          (q / a) * l1 * (l1 - l2) * (1 * (l1 - l2 - 1) * y ^ (l1 - l2 - 1 - 1)) := by
          have hmul1 : l1 * ((l1 + 1 - l2) / l1) = l1 + 1 - l2 := mul_div_cancel₀ _ hl1_ne
          have hmul2 : (l1 - 1) * ((l1 - 1 - l2) / (l1 - 1)) = l1 - 1 - l2 :=
            mul_div_cancel₀ _ hl1_sub_ne
          calc (l1 - l2) * l1 * (l1 - 1) * ((l1 + 1 - l2) / l1) * y ^ (l1 - l2 - 1) -
                (l1 - l2) * l1 * (l1 - 1) * ((q / a) * ((l1 - 1 - l2) / (l1 - 1))) *
                  y ^ (l1 - l2 - 1 - 1)
              = (l1 - l2) * (l1 - 1) * (l1 * ((l1 + 1 - l2) / l1)) * y ^ (l1 - l2 - 1) -
                (l1 - l2) * l1 * (q / a) * ((l1 - 1) * ((l1 - 1 - l2) / (l1 - 1))) *
                  y ^ (l1 - l2 - 1 - 1) := by ring
            _ = (l1 - l2) * (l1 - 1) * (l1 + 1 - l2) * y ^ (l1 - l2 - 1) -
                (l1 - l2) * l1 * (q / a) * (l1 - 1 - l2) * y ^ (l1 - l2 - 1 - 1) := by
                rw [hmul1, hmul2]
            _ = (l1 - 1) * (l1 + 1 - l2) * (1 * (l1 - l2) * y ^ (l1 - l2 - 1)) -
                (q / a) * l1 * (l1 - l2) * (1 * (l1 - l2 - 1) * y ^ (l1 - l2 - 1 - 1)) := by ring

/-- Convexity of the scaled smooth-fit function on `[q / a, ∞)` in the standing regime. -/
theorem lemma_6_1_smoothFitPolyScaled_convexOn {r γ δ σ q a : ℝ} (ha : 0 < a) (haq : a ≤ q)
    (hσ : 0 < σ) (hreg : 0 < δ ∧ 0 ≤ γ - r + δ ∨ δ = 0 ∧ σ ^ 2 / 2 < γ - r) :
    ConvexOn ℝ (Ici (q / a)) (smoothFitPolyScaled r γ δ σ q a) := by
  obtain ⟨hl1, hl2, _⟩ := standing_exponent_props hσ hreg
  have hqa : 0 < q / a := div_pos (ha.trans_le haq) ha
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Ici (q / a))
    (fun y hy ↦ (hasDerivAt_smoothFitPolyScaled r γ δ σ q a
      (hqa.trans_le hy)).continuousAt.continuousWithinAt)
    (fun y hy ↦ by
      rw [interior_Ici] at hy
      exact (hasDerivAt_smoothFitPolyScaled r γ δ σ q a (hqa.trans hy)).hasDerivWithinAt)
    (fun y hy ↦ by
      rw [interior_Ici] at hy
      exact (hasDerivAt_smoothFitPolyScaledDeriv1 hσ hreg (hqa.trans hy)).hasDerivWithinAt)
    fun y hy ↦ ?_
  rw [interior_Ici] at hy
  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by linarith)
    (zero_lt_one.trans hl1).le) (sub_pos.mpr hl1).le)
    (Real.rpow_pos_of_pos (hqa.trans hy) _).le) (marginBoundFun_nonneg ha haq hσ hreg hy.le)

end Lemma61

section Props41And42

private lemma smoothFitPoly_eq_rpow_mul_scaled (r γ δ σ q a : ℝ) {y : ℝ} (hy : 0 < y) :
    smoothFitPoly r γ δ σ q a y =
      y ^ charExponentNeg r γ δ σ * smoothFitPolyScaled r γ δ σ q a y := by
  rw [smoothFitPolyScaled_def, ← mul_assoc, ← Real.rpow_add hy, add_neg_cancel, Real.rpow_zero,
    one_mul]

/-- Counterexample at `a = q`: when `0 < a` and `a = q`, `smoothFitPoly r γ δ σ q a y > 0`
for every `y > q / a = 1`, so no barrier root `y* > q / a` exists. -/
theorem prop_4_1_eq_a_q_counterexample {r γ δ σ q a : ℝ} (ha : 0 < a) (haq : a = q) (hσ : 0 < σ)
    (hreg : 0 < δ ∧ 0 ≤ γ - r + δ ∨ δ = 0 ∧ σ ^ 2 / 2 < γ - r) :
    ∀ y : ℝ, q / a < y → 0 < smoothFitPoly r γ δ σ q a y := by
  intro y hy
  have hqa1 : q / a = 1 := by rw [haq]; exact div_self (haq ▸ ha).ne'
  have hy1 : 1 < y := hqa1 ▸ hy
  have hy_pos : 0 < y := zero_lt_one.trans hy1
  obtain ⟨hl1, hl2, _⟩ := standing_exponent_props hσ hreg
  have h_scaled_1 : smoothFitPolyScaled r γ δ σ q a 1 = 0 := by
    rw [smoothFitPolyScaled_eq_of_pos r γ δ σ q a zero_lt_one, hqa1]
    simp only [Real.one_rpow, mul_one, one_mul]; ring
  have h_d1_1 : smoothFitPolyScaledDeriv1 r γ δ σ q a 1 = 0 := by
    rw [smoothFitPolyScaledDeriv1_def, hqa1]; dsimp only
    simp only [Real.one_rpow, mul_one, one_mul]; ring
  have hd1_pos : ∀ z : ℝ, 1 < z → 0 < smoothFitPolyScaledDeriv1 r γ δ σ q a z := fun z hz ↦ by
    obtain ⟨c, ⟨hc1, _⟩, hc⟩ := exists_deriv_eq_slope _ hz
      (fun w hw ↦ (hasDerivAt_smoothFitPolyScaledDeriv1 hσ hreg
        (zero_lt_one.trans_le hw.1)).continuousAt.continuousWithinAt)
      (fun w hw ↦ (hasDerivAt_smoothFitPolyScaledDeriv1 hσ hreg
        (zero_lt_one.trans hw.1)).differentiableAt.differentiableWithinAt)
    have hpos_d : 0 < deriv (smoothFitPolyScaledDeriv1 r γ δ σ q a) c := by
      rw [(hasDerivAt_smoothFitPolyScaledDeriv1 hσ hreg (zero_lt_one.trans hc1)).deriv]
      exact mul_pos (mul_pos (mul_pos (mul_pos (by linarith) (zero_lt_one.trans hl1))
        (sub_pos.mpr hl1)) (Real.rpow_pos_of_pos (zero_lt_one.trans hc1) _))
        (marginBoundFun_pos_of_gt ha haq.le hσ hreg (hqa1 ▸ hc1))
    rw [hc, h_d1_1, sub_zero, lt_div_iff₀ (sub_pos.mpr hz), zero_mul] at hpos_d
    exact hpos_d
  have hy_scaled_pos : 0 < smoothFitPolyScaled r γ δ σ q a y := by
    obtain ⟨c, ⟨hc1, _⟩, hc⟩ := exists_deriv_eq_slope _ hy1
      (fun w hw ↦ (hasDerivAt_smoothFitPolyScaled r γ δ σ q a
        (zero_lt_one.trans_le hw.1)).continuousAt.continuousWithinAt)
      (fun w hw ↦ (hasDerivAt_smoothFitPolyScaled r γ δ σ q a
        (zero_lt_one.trans hw.1)).differentiableAt.differentiableWithinAt)
    have hpos : 0 < deriv (smoothFitPolyScaled r γ δ σ q a) c := by
      rw [(hasDerivAt_smoothFitPolyScaled r γ δ σ q a (zero_lt_one.trans hc1)).deriv]
      exact hd1_pos c hc1
    rw [hc, h_scaled_1, sub_zero, lt_div_iff₀ (sub_pos.mpr hy1), zero_mul] at hpos
    exact hpos
  rw [smoothFitPoly_eq_rpow_mul_scaled r γ δ σ q a hy_pos]
  exact mul_pos (Real.rpow_pos_of_pos hy_pos _) hy_scaled_pos

/-- Negative value of `smoothFitPoly` at `y = q / a` when `0 < a < q`. -/
theorem smoothFitPoly_at_div_neg {r γ δ σ q a : ℝ} (ha : 0 < a) (haq : a < q) (hσ : 0 < σ)
    (hreg : 0 < δ ∧ 0 ≤ γ - r + δ ∨ δ = 0 ∧ σ ^ 2 / 2 < γ - r) :
    smoothFitPoly r γ δ σ q a (q / a) < 0 := by
  obtain ⟨hl1, hl2, _⟩ := standing_exponent_props hσ hreg
  have h1 : 1 < q / a := (one_lt_div ha).mpr haq
  have hqa : 0 < q / a := zero_lt_one.trans h1
  rw [smoothFitPoly_def]; dsimp only
  have hpow1 : (q / a) * (q / a) ^ charExponentPos r γ δ σ =
      (q / a) ^ (charExponentPos r γ δ σ + 1) := by
    conv_lhs => arg 1; rw [← Real.rpow_one (q / a)]
    rw [← Real.rpow_add hqa, add_comm]
  have hpow2 : (q / a) * (q / a) ^ charExponentNeg r γ δ σ =
      (q / a) ^ (charExponentNeg r γ δ σ + 1) := by
    conv_lhs => arg 1; rw [← Real.rpow_one (q / a)]
    rw [← Real.rpow_add hqa, add_comm]
  have hsim : (charExponentPos r γ δ σ - 1) * (q / a) ^ (charExponentPos r γ δ σ + 1) -
        (q / a) * charExponentPos r γ δ σ * (q / a) ^ charExponentPos r γ δ σ +
        (1 - charExponentNeg r γ δ σ) * (q / a) ^ (charExponentNeg r γ δ σ + 1) +
        (q / a) * charExponentNeg r γ δ σ * (q / a) ^ charExponentNeg r γ δ σ =
      (q / a) ^ (charExponentNeg r γ δ σ + 1) - (q / a) ^ (charExponentPos r γ δ σ + 1) := by
    linear_combination -charExponentPos r γ δ σ * hpow1 + charExponentNeg r γ δ σ * hpow2
  rw [hsim, sub_neg]
  exact Real.rpow_lt_rpow_of_exponent_lt h1 (by linarith)

private lemma smoothFitPolyScaled_at_div_neg {r γ δ σ q a : ℝ} (ha : 0 < a) (haq : a < q)
    (hσ : 0 < σ) (hreg : 0 < δ ∧ 0 ≤ γ - r + δ ∨ δ = 0 ∧ σ ^ 2 / 2 < γ - r) :
    smoothFitPolyScaled r γ δ σ q a (q / a) < 0 := by
  rw [smoothFitPolyScaled_def]
  exact mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos (div_pos (ha.trans haq) ha) _)
    (smoothFitPoly_at_div_neg ha haq hσ hreg)

private lemma exists_gt_smoothFitPolyScaled_pos {r γ δ σ q a : ℝ} (ha : 0 < a) (haq : a < q)
    (hσ : 0 < σ) (hreg : 0 < δ ∧ 0 ≤ γ - r + δ ∨ δ = 0 ∧ σ ^ 2 / 2 < γ - r) :
    ∃ Y : ℝ, q / a < Y ∧ 0 < smoothFitPolyScaled r γ δ σ q a Y := by
  obtain ⟨hl1, hl2, _⟩ := standing_exponent_props hσ hreg
  set l1 := charExponentPos r γ δ σ; set l2 := charExponentNeg r γ δ σ
  let M : ℝ := (q / a) * l1 + |(q / a) * l2| + 1
  let Y : ℝ := max (q / a + 1) (M / (l1 - 1))
  have hY_gt : q / a < Y := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hY1 : 1 < Y := ((one_lt_div ha).mpr haq).trans hY_gt
  have hM : M ≤ (l1 - 1) * Y := by
    have hle := le_max_right (q / a + 1) (M / (l1 - 1))
    rw [div_le_iff₀ (sub_pos.mpr hl1)] at hle; linarith
  have hterm1_pow : |(q / a) * l2| + 1 ≤ Y ^ (l1 - l2) * ((l1 - 1) * Y - (q / a) * l1) :=
    calc |(q / a) * l2| + 1 = 1 * (|(q / a) * l2| + 1) := (one_mul _).symm
      _ ≤ Y ^ (l1 - l2) * ((l1 - 1) * Y - (q / a) * l1) :=
          mul_le_mul (Real.one_le_rpow hY1.le (by linarith)) (by dsimp only [M] at hM; linarith)
            (by positivity) (Real.rpow_pos_of_pos (zero_lt_one.trans hY1) _).le
  have hterm2 : 0 ≤ (1 - l2) * Y := mul_nonneg (sub_nonneg.mpr hl2) (zero_lt_one.trans hY1).le
  refine ⟨Y, hY_gt, ?_⟩
  rw [smoothFitPolyScaled_eq_of_pos r γ δ σ q a (zero_lt_one.trans hY1)]
  dsimp only [l1, l2]
  have hy : Y ^ (l1 + 1 - l2) = Y ^ (l1 - l2) * Y := by
    rw [show l1 + 1 - l2 = (l1 - l2) + 1 by ring, Real.rpow_add (zero_lt_one.trans hY1),
      Real.rpow_one]
  linarith [neg_abs_le ((q / a) * l2), show (l1 - 1) * Y ^ (l1 + 1 - l2) -
      (q / a) * l1 * Y ^ (l1 - l2) = Y ^ (l1 - l2) * ((l1 - 1) * Y - (q / a) * l1) by
    rw [hy]; ring]

private lemma convexOn_lt_of_neg_zero {f : ℝ → ℝ} {d y₀ y : ℝ} (hconv : ConvexOn ℝ (Ici d) f)
    (hd : f d < 0) (hy₀ : d < y₀) (hroot : f y₀ = 0) (hdy : d ≤ y) (hyy₀ : y < y₀) :
    f y < 0 := by
  rcases eq_or_lt_of_le hdy with rfl | hlt
  · exact hd
  · have hne : y₀ - d ≠ 0 := (sub_pos.mpr hy₀).ne'
    have ht0 : 0 < (y - d) / (y₀ - d) := div_pos (sub_pos.mpr hlt) (sub_pos.mpr hy₀)
    have ht1 : 0 < (y₀ - y) / (y₀ - d) := div_pos (sub_pos.mpr hyy₀) (sub_pos.mpr hy₀)
    have hsum : (y₀ - y) / (y₀ - d) + (y - d) / (y₀ - d) = 1 := by
      rw [← add_div, sub_add_sub_cancel, div_self hne]
    have hpt : (y₀ - y) / (y₀ - d) * d + (y - d) / (y₀ - d) * y₀ = y := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hne]; ring
    have hineq := hconv.2 (mem_Ici.mpr le_rfl) (mem_Ici.mpr hy₀.le) ht1.le ht0.le hsum
    simp only [smul_eq_mul, hpt, hroot, mul_zero, add_zero] at hineq
    exact hineq.trans_lt (mul_neg_of_pos_of_neg ht1 hd)

private lemma convexOn_pos_of_neg_zero {f : ℝ → ℝ} {d y₀ y : ℝ} (hconv : ConvexOn ℝ (Ici d) f)
    (hd : f d < 0) (hy₀ : d < y₀) (hroot : f y₀ = 0) (hy₀y : y₀ < y) :
    0 < f y := by
  have hy_gt : d < y := hy₀.trans hy₀y
  have hne : y - d ≠ 0 := (sub_pos.mpr hy_gt).ne'
  have ht0 : 0 < (y₀ - d) / (y - d) := div_pos (sub_pos.mpr hy₀) (sub_pos.mpr hy_gt)
  have ht1 : 0 < (y - y₀) / (y - d) := div_pos (sub_pos.mpr hy₀y) (sub_pos.mpr hy_gt)
  have hsum : (y - y₀) / (y - d) + (y₀ - d) / (y - d) = 1 := by
    rw [← add_div, sub_add_sub_cancel, div_self hne]
  have hpt : (y - y₀) / (y - d) * d + (y₀ - d) / (y - d) * y = y₀ := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hne]; ring
  have hineq := hconv.2 (mem_Ici.mpr le_rfl) (mem_Ici.mpr hy_gt.le) ht1.le ht0.le hsum
  simp only [smul_eq_mul, hpt, hroot] at hineq
  exact (mul_pos_iff_of_pos_left ht0).mp (by linarith [mul_neg_of_pos_of_neg ht1 hd])

/-- Existence and uniqueness of the smooth-fit ratio `y* > q / a` when `0 < a < q` in the
standing regime (`δ > 0, γ - r + δ ≥ 0` or `δ = 0, γ - r > σ^2 / 2`). -/
theorem prop_4_1_4_2_existsUnique_barrier {r γ δ σ q a : ℝ} (ha : 0 < a) (haq : a < q)
    (hσ : 0 < σ) (hreg : 0 < δ ∧ 0 ≤ γ - r + δ ∨ δ = 0 ∧ σ ^ 2 / 2 < γ - r) :
    ∃! y : ℝ, q / a < y ∧ smoothFitPoly r γ δ σ q a y = 0 := by
  have hqa : 0 < q / a := div_pos (ha.trans haq) ha
  have h_neg := smoothFitPolyScaled_at_div_neg ha haq hσ hreg
  obtain ⟨Y, hY_gt, hY_pos⟩ := exists_gt_smoothFitPolyScaled_pos ha haq hσ hreg
  have hcont : ContinuousOn (smoothFitPolyScaled r γ δ σ q a) (Icc (q / a) Y) :=
    fun z hz ↦ (hasDerivAt_smoothFitPolyScaled r γ δ σ q a
      (hqa.trans_le hz.1)).continuousAt.continuousWithinAt
  obtain ⟨y, hy_mem, hy_zero⟩ := intermediate_value_Icc hY_gt.le hcont ⟨h_neg.le, hY_pos.le⟩
  have hy_gt : q / a < y := lt_of_le_of_ne hy_mem.1 fun h ↦ by rw [← h] at hy_zero; linarith
  have hconv := lemma_6_1_smoothFitPolyScaled_convexOn ha haq.le hσ hreg
  refine ⟨y, ⟨hy_gt, by
    rw [smoothFitPoly_eq_rpow_mul_scaled r γ δ σ q a (hqa.trans hy_gt), hy_zero, mul_zero]⟩,
    fun z ⟨hz_gt, hz_root⟩ ↦ ?_⟩
  have hz_scaled : smoothFitPolyScaled r γ δ σ q a z = 0 := by
    rw [smoothFitPolyScaled_def, hz_root, mul_zero]
  by_contra hne
  rcases lt_or_gt_of_ne hne with hzy | hyz
  · exact (convexOn_lt_of_neg_zero hconv h_neg hy_gt hy_zero hz_gt.le hzy).ne hz_scaled
  · exact (convexOn_pos_of_neg_zero hconv h_neg hy_gt hy_zero hyz).ne' hz_scaled

/-- Strictly below the unique root `y*` on `[q / a, y*)`, `smoothFitPoly` is negative. -/
theorem smoothFitPoly_neg_of_lt_root {r γ δ σ q a ystar y : ℝ} (ha : 0 < a) (haq : a < q)
    (hσ : 0 < σ) (hreg : 0 < δ ∧ 0 ≤ γ - r + δ ∨ δ = 0 ∧ σ ^ 2 / 2 < γ - r)
    (hystar : q / a < ystar) (hroot : smoothFitPoly r γ δ σ q a ystar = 0)
    (hy_ge : q / a ≤ y) (hy_lt : y < ystar) :
    smoothFitPoly r γ δ σ q a y < 0 := by
  have hy_pos : 0 < y := (div_pos (ha.trans haq) ha).trans_le hy_ge
  have hys_zero : smoothFitPolyScaled r γ δ σ q a ystar = 0 := by
    rw [smoothFitPolyScaled_def, hroot, mul_zero]
  rw [smoothFitPoly_eq_rpow_mul_scaled r γ δ σ q a hy_pos]
  exact mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos hy_pos _)
    (convexOn_lt_of_neg_zero (lemma_6_1_smoothFitPolyScaled_convexOn ha haq.le hσ hreg)
      (smoothFitPolyScaled_at_div_neg ha haq hσ hreg) hystar hys_zero hy_ge hy_lt)

/-- Strictly above the unique root `y*`, `smoothFitPoly` is positive. -/
theorem smoothFitPoly_pos_of_gt_root {r γ δ σ q a ystar y : ℝ} (ha : 0 < a) (haq : a < q)
    (hσ : 0 < σ) (hreg : 0 < δ ∧ 0 ≤ γ - r + δ ∨ δ = 0 ∧ σ ^ 2 / 2 < γ - r)
    (hystar : q / a < ystar) (hroot : smoothFitPoly r γ δ σ q a ystar = 0)
    (hy_gt : ystar < y) :
    0 < smoothFitPoly r γ δ σ q a y := by
  have hy_pos : 0 < y := (div_pos (ha.trans haq) ha).trans (hystar.trans hy_gt)
  have hys_zero : smoothFitPolyScaled r γ δ σ q a ystar = 0 := by
    rw [smoothFitPolyScaled_def, hroot, mul_zero]
  rw [smoothFitPoly_eq_rpow_mul_scaled r γ δ σ q a hy_pos]
  exact mul_pos (Real.rpow_pos_of_pos hy_pos _)
    (convexOn_pos_of_neg_zero (lemma_6_1_smoothFitPolyScaled_convexOn ha haq.le hσ hreg)
      (smoothFitPolyScaled_at_div_neg ha haq hσ hreg) hystar hys_zero hy_gt)

/-- Existence and uniqueness of the endogenous exercise barrier `b > q` solving
`smoothFitPoly r γ δ σ q a (b / a) = 0` when `0 < a < q`. -/
theorem prop_4_1_4_2_existsUnique_barrier_b {r γ δ σ q a : ℝ} (ha : 0 < a) (haq : a < q)
    (hσ : 0 < σ) (hreg : 0 < δ ∧ 0 ≤ γ - r + δ ∨ δ = 0 ∧ σ ^ 2 / 2 < γ - r) :
    ∃! b : ℝ, q < b ∧ smoothFitPoly r γ δ σ q a (b / a) = 0 := by
  obtain ⟨y, ⟨hy_gt, hy_root⟩, hy_uniq⟩ := prop_4_1_4_2_existsUnique_barrier ha haq hσ hreg
  refine ⟨a * y, ⟨(div_lt_iff₀' ha).mp hy_gt, by simpa [mul_div_cancel_left₀ _ ha.ne']⟩,
    fun b ⟨hb_gt, hb_root⟩ ↦ ?_⟩
  have hba : b / a = y := hy_uniq (b / a) ⟨(lt_div_iff₀ ha).mpr
    (by rw [div_mul_cancel₀ _ ha.ne']; exact hb_gt), hb_root⟩
  calc b = a * (b / a) := (mul_div_cancel₀ b ha.ne').symm
    _ = a * y := by rw [hba]

/-- Endogenous optimal exercise barrier `b = a * y* > q` solving `smoothFitPoly ... (b / a) = 0`
in the standing regime for `0 < a < q`, defaulting to `noTermBarrier r γ δ σ q` elsewhere. -/
def optimalBarrier (r γ δ σ q a : ℝ) : ℝ :=
  have : Decidable (∃ y : ℝ, q / a < y ∧ smoothFitPoly r γ δ σ q a y = 0) :=
    Classical.propDecidable _
  if h : ∃ y : ℝ, q / a < y ∧ smoothFitPoly r γ δ σ q a y = 0 then a * h.choose
  else noTermBarrier r γ δ σ q

theorem optimalBarrier_def (r γ δ σ q a : ℝ) : optimalBarrier r γ δ σ q a =
    have : Decidable (∃ y : ℝ, q / a < y ∧ smoothFitPoly r γ δ σ q a y = 0) :=
      Classical.propDecidable _
    if h : ∃ y : ℝ, q / a < y ∧ smoothFitPoly r γ δ σ q a y = 0 then a * h.choose
    else noTermBarrier r γ δ σ q := by rfl

/-- Specification of `optimalBarrier`: `q < optimalBarrier` and `smoothFitPoly` vanishes at
`optimalBarrier / a` when `0 < a < q`, `0 < σ`, and `hreg`. -/
theorem optimalBarrier_spec {r γ δ σ q a : ℝ} (ha : 0 < a) (haq : a < q) (hσ : 0 < σ)
    (hreg : 0 < δ ∧ 0 ≤ γ - r + δ ∨ δ = 0 ∧ σ ^ 2 / 2 < γ - r) :
    q < optimalBarrier r γ δ σ q a ∧
      smoothFitPoly r γ δ σ q a (optimalBarrier r γ δ σ q a / a) = 0 := by
  have : Decidable (∃ y : ℝ, q / a < y ∧ smoothFitPoly r γ δ σ q a y = 0) :=
    Classical.propDecidable _
  obtain ⟨y, ⟨hy_gt, hy_root⟩, _⟩ := prop_4_1_4_2_existsUnique_barrier ha haq hσ hreg
  have hex : ∃ z : ℝ, q / a < z ∧ smoothFitPoly r γ δ σ q a z = 0 := ⟨y, hy_gt, hy_root⟩
  rw [optimalBarrier_def, dite_eq_left hex]
  refine ⟨(div_lt_iff₀' ha).mp hex.choose_spec.1, ?_⟩
  rw [mul_div_cancel_left₀ _ ha.ne']
  exact hex.choose_spec.2

/-- Uniqueness characterization of `optimalBarrier`: any `b > q` solving the smooth-fit equation
equals `optimalBarrier r γ δ σ q a`. -/
theorem optimalBarrier_eq_of_root {r γ δ σ q a b : ℝ} (ha : 0 < a) (haq : a < q) (hσ : 0 < σ)
    (hreg : 0 < δ ∧ 0 ≤ γ - r + δ ∨ δ = 0 ∧ σ ^ 2 / 2 < γ - r) (hb : q < b)
    (hroot : smoothFitPoly r γ δ σ q a (b / a) = 0) :
    b = optimalBarrier r γ δ σ q a := by
  obtain ⟨_, _, hb₀_uniq⟩ := prop_4_1_4_2_existsUnique_barrier_b ha haq hσ hreg
  obtain ⟨hopt_gt, hopt_root⟩ := optimalBarrier_spec ha haq hσ hreg
  exact (hb₀_uniq b ⟨hb, hroot⟩).trans (hb₀_uniq _ ⟨hopt_gt, hopt_root⟩).symm

/-- For `q ≤ b`, `b < optimalBarrier` iff `smoothFitPoly ... (b / a) < 0`. -/
theorem lt_optimalBarrier_iff_smoothFitPoly_neg {r γ δ σ q a b : ℝ} (ha : 0 < a) (haq : a < q)
    (hσ : 0 < σ) (hreg : 0 < δ ∧ 0 ≤ γ - r + δ ∨ δ = 0 ∧ σ ^ 2 / 2 < γ - r) (hqb : q ≤ b) :
    b < optimalBarrier r γ δ σ q a ↔ smoothFitPoly r γ δ σ q a (b / a) < 0 := by
  obtain ⟨hopt_gt, hopt_root⟩ := optimalBarrier_spec ha haq hσ hreg
  have hopt_div : q / a < optimalBarrier r γ δ σ q a / a := div_lt_div_of_pos_right hopt_gt ha
  refine ⟨fun hlt ↦ smoothFitPoly_neg_of_lt_root ha haq hσ hreg hopt_div hopt_root
    (div_le_div_of_nonneg_right hqb ha.le) (div_lt_div_of_pos_right hlt ha), fun hneg ↦ ?_⟩
  rcases lt_trichotomy b (optimalBarrier r γ δ σ q a) with hlt | rfl | hgt
  · exact hlt
  · exact absurd hopt_root hneg.ne
  · linarith [smoothFitPoly_pos_of_gt_root ha haq hσ hreg hopt_div hopt_root
      (div_lt_div_of_pos_right hgt ha)]

/-- For `q ≤ b`, `optimalBarrier < b` iff `0 < smoothFitPoly ... (b / a)`. -/
theorem optimalBarrier_lt_iff_smoothFitPoly_pos {r γ δ σ q a b : ℝ} (ha : 0 < a) (haq : a < q)
    (hσ : 0 < σ) (hreg : 0 < δ ∧ 0 ≤ γ - r + δ ∨ δ = 0 ∧ σ ^ 2 / 2 < γ - r) (hqb : q ≤ b) :
    optimalBarrier r γ δ σ q a < b ↔ 0 < smoothFitPoly r γ δ σ q a (b / a) := by
  obtain ⟨hopt_gt, hopt_root⟩ := optimalBarrier_spec ha haq hσ hreg
  have hopt_div : q / a < optimalBarrier r γ δ σ q a / a := div_lt_div_of_pos_right hopt_gt ha
  refine ⟨fun hgt ↦ smoothFitPoly_pos_of_gt_root ha haq hσ hreg hopt_div hopt_root
    (div_lt_div_of_pos_right hgt ha), fun hpos ↦ ?_⟩
  rcases lt_trichotomy (optimalBarrier r γ δ σ q a) b with hlt | heq | hgt
  · exact hlt
  · rw [← heq] at hpos; exact absurd hopt_root hpos.ne'
  · linarith [smoothFitPoly_neg_of_lt_root ha haq hσ hreg hopt_div hopt_root
      (div_le_div_of_nonneg_right hqb ha.le) (div_lt_div_of_pos_right hgt ha)]

end Props41And42

end Papers.arxiv_1005_1357
