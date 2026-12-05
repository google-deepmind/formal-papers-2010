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

public import Papers.arxiv_1005_1357.SmoothFitBarrier
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Papers.arxiv_1005_1357.BasicBounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Analytical Bounds and Variational Inequalities for `explicitValue`

Positivity of first and second derivatives, convexity, payoff domination, linear growth,
variational operator nonpositivity, and compact-interval derivative bounds for
`explicitContinuation` and `explicitValue` in Jiang–Liang–Wu (`arXiv:1005.1357v2`).
-/

public section
noncomputable section
namespace Papers.arxiv_1005_1357
open Set Filter
open scoped Topology

section ExplicitValueBounds

private lemma explicitContinuation_linear_form {r γ δ σ q a b : ℝ} (ha : 0 < a) :
    let C₁ := (b - q) / normConstC r γ δ σ a b * (b ^ (driftParam r γ δ σ / σ) *
      a ^ (-Real.sqrt (discriminant r γ δ σ) / σ))
    explicitContinuation r γ δ σ q a b = fun x ↦
      C₁ * (x ^ charExponentPos r γ δ σ -
        a ^ (charExponentPos r γ δ σ - charExponentNeg r γ δ σ) *
          x ^ charExponentNeg r γ δ σ) := by
  intro C₁
  ext x; rw [explicitContinuation_def]; dsimp only [C₁]
  have ha_eq : a ^ (-Real.sqrt (discriminant r γ δ σ) / σ) *
      a ^ (charExponentPos r γ δ σ - charExponentNeg r γ δ σ) =
      a ^ (Real.sqrt (discriminant r γ δ σ) / σ) := by
    rw [← Real.rpow_add ha, charExponentPos_def, charExponentNeg_def]; congr 1; ring
  calc ((b - q) / normConstC r γ δ σ a b) *
        (b ^ (driftParam r γ δ σ / σ) * a ^ (-Real.sqrt (discriminant r γ δ σ) / σ) *
          x ^ charExponentPos r γ δ σ -
        b ^ (driftParam r γ δ σ / σ) * a ^ (Real.sqrt (discriminant r γ δ σ) / σ) *
          x ^ charExponentNeg r γ δ σ)
      = ((b - q) / normConstC r γ δ σ a b) *
          (b ^ (driftParam r γ δ σ / σ) * a ^ (-Real.sqrt (discriminant r γ δ σ) / σ) *
            x ^ charExponentPos r γ δ σ -
          b ^ (driftParam r γ δ σ / σ) *
            (a ^ (-Real.sqrt (discriminant r γ δ σ) / σ) *
              a ^ (charExponentPos r γ δ σ - charExponentNeg r γ δ σ)) *
            x ^ charExponentNeg r γ δ σ) := by rw [ha_eq]
    _ = C₁ * (x ^ charExponentPos r γ δ σ -
          a ^ (charExponentPos r γ δ σ - charExponentNeg r γ δ σ) *
            x ^ charExponentNeg r γ δ σ) := by ring

private lemma explicitContinuation_C1_pos {r γ δ σ q a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hqb : q < b) (hσ : 0 < σ) (hΔ : 0 < discriminant r γ δ σ) :
    0 < (b - q) / normConstC r γ δ σ a b * (b ^ (driftParam r γ δ σ / σ) *
      a ^ (-Real.sqrt (discriminant r γ δ σ) / σ)) :=
  mul_pos (div_pos (sub_pos.mpr hqb) (normConstC_pos ha hab hσ hΔ))
    (mul_pos (Real.rpow_pos_of_pos (ha.trans hab) _) (Real.rpow_pos_of_pos ha _))

private lemma hasDerivAt_explicitContinuation {r γ δ σ q a b x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    let C₁ := (b - q) / normConstC r γ δ σ a b * (b ^ (driftParam r γ δ σ / σ) *
      a ^ (-Real.sqrt (discriminant r γ δ σ) / σ))
    HasDerivAt (explicitContinuation r γ δ σ q a b)
      (C₁ * (charExponentPos r γ δ σ * x ^ (charExponentPos r γ δ σ - 1) -
        a ^ (charExponentPos r γ δ σ - charExponentNeg r γ δ σ) *
          charExponentNeg r γ δ σ * x ^ (charExponentNeg r γ δ σ - 1))) x := by
  intro C₁
  rw [explicitContinuation_linear_form ha]; dsimp only [C₁]
  have h1 := (hasDerivAt_id' x).rpow_const (p := charExponentPos r γ δ σ) (Or.inl hx.ne')
  have h2 :=
    ((hasDerivAt_id' x).rpow_const (p := charExponentNeg r γ δ σ) (Or.inl hx.ne')).const_mul
      (a ^ (charExponentPos r γ δ σ - charExponentNeg r γ δ σ))
  refine ((h1.sub h2).const_mul C₁).congr_deriv ?_
  ring

private lemma hasDerivAt_deriv_explicitContinuation {r γ δ σ q a b x : ℝ}
    (ha : 0 < a) (hx : 0 < x) :
    let C₁ := (b - q) / normConstC r γ δ σ a b * (b ^ (driftParam r γ δ σ / σ) *
      a ^ (-Real.sqrt (discriminant r γ δ σ) / σ))
    HasDerivAt (deriv (explicitContinuation r γ δ σ q a b))
      (C₁ * (charExponentPos r γ δ σ * (charExponentPos r γ δ σ - 1) *
          x ^ (charExponentPos r γ δ σ - 2) -
        a ^ (charExponentPos r γ δ σ - charExponentNeg r γ δ σ) *
          charExponentNeg r γ δ σ * (charExponentNeg r γ δ σ - 1) *
          x ^ (charExponentNeg r γ δ σ - 2))) x := by
  intro C₁
  have hev : deriv (explicitContinuation r γ δ σ q a b) =ᶠ[𝓝 x] fun z ↦
      C₁ * (charExponentPos r γ δ σ * z ^ (charExponentPos r γ δ σ - 1) -
        a ^ (charExponentPos r γ δ σ - charExponentNeg r γ δ σ) *
          charExponentNeg r γ δ σ * z ^ (charExponentNeg r γ δ σ - 1)) :=
    Filter.Eventually.mono (Ioi_mem_nhds hx) fun z hz ↦
      (hasDerivAt_explicitContinuation ha hz).deriv
  have h1 := ((hasDerivAt_id' x).rpow_const (p := charExponentPos r γ δ σ - 1)
    (Or.inl hx.ne')).const_mul (charExponentPos r γ δ σ)
  have h2 := ((hasDerivAt_id' x).rpow_const (p := charExponentNeg r γ δ σ - 1)
    (Or.inl hx.ne')).const_mul
    (a ^ (charExponentPos r γ δ σ - charExponentNeg r γ δ σ) * charExponentNeg r γ δ σ)
  refine (((h1.sub h2).const_mul C₁).congr_of_eventuallyEq hev).congr_deriv ?_
  ring

private lemma rpow_div_mul_cancel {a x p q : ℝ} (ha : 0 < a) (hx : 0 < x) :
    a ^ (p - q) * x ^ q * (x / a) ^ (p - q) = x ^ p := by
  rw [Real.div_rpow hx.le ha.le, div_eq_mul_inv]
  have ha_c : a ^ (p - q) * (a ^ (p - q))⁻¹ = 1 :=
    mul_inv_cancel₀ (Real.rpow_pos_of_pos ha _).ne'
  have hx_s : x ^ q * x ^ (p - q) = x ^ p := by rw [← Real.rpow_add hx]; congr 1; ring
  calc a ^ (p - q) * x ^ q * (x ^ (p - q) * (a ^ (p - q))⁻¹)
      = (a ^ (p - q) * (a ^ (p - q))⁻¹) * (x ^ q * x ^ (p - q)) := by ring
    _ = x ^ p := by rw [ha_c, hx_s, one_mul]

/-- Strictly positive first derivative of `explicitContinuation` on `[a, ∞)` when `a < b` and
`q < b`. -/
theorem explicitContinuation_deriv_pos {r γ δ σ q a b x : ℝ} (ha : 0 < a) (hab : a < b)
    (hqb : q < b) (hσ : 0 < σ) (hreg : 0 < δ ∧ 0 ≤ γ - r + δ ∨ δ = 0 ∧ σ ^ 2 / 2 < γ - r)
    (hax : a ≤ x) :
    0 < deriv (explicitContinuation r γ δ σ q a b) x := by
  obtain ⟨hl1, hl2, _⟩ := standing_exponent_props hσ hreg
  have hx : 0 < x := ha.trans_le hax
  have hC₁ := explicitContinuation_C1_pos ha hab hqb hσ (discriminant_pos hσ hreg)
  rw [(hasDerivAt_explicitContinuation ha hx).deriv]
  set l1 := charExponentPos r γ δ σ; set l2 := charExponentNeg r γ δ σ
  have hpow : a ^ (l1 - l2) * x ^ (l2 - 1) ≤ x ^ (l1 - 1) := by
    have hpow1 := Real.one_le_rpow ((one_le_div ha).mpr hax) (show 0 ≤ l1 - l2 by linarith)
    calc a ^ (l1 - l2) * x ^ (l2 - 1) = a ^ (l1 - l2) * x ^ (l2 - 1) * 1 := (mul_one _).symm
      _ ≤ a ^ (l1 - l2) * x ^ (l2 - 1) * (x / a) ^ (l1 - l2) :=
          mul_le_mul_of_nonneg_left hpow1
            (mul_nonneg (Real.rpow_pos_of_pos ha _).le (Real.rpow_pos_of_pos hx _).le)
      _ = x ^ (l1 - 1) := by
          simpa [sub_sub_sub_cancel_right] using
            rpow_div_mul_cancel ha hx (p := l1 - 1) (q := l2 - 1)
  have h1 : l1 * (a ^ (l1 - l2) * x ^ (l2 - 1)) ≤ l1 * x ^ (l1 - 1) :=
    mul_le_mul_of_nonneg_left hpow (zero_lt_one.trans hl1).le
  have h2 : l2 * (a ^ (l1 - l2) * x ^ (l2 - 1)) < l1 * (a ^ (l1 - l2) * x ^ (l2 - 1)) :=
    mul_lt_mul_of_pos_right (by linarith)
      (mul_pos (Real.rpow_pos_of_pos ha _) (Real.rpow_pos_of_pos hx _))
  exact mul_pos hC₁ (by linarith)

/-- Strictly positive second derivative of `explicitContinuation` on `(a, ∞)` when `a < b` and
`q < b`. -/
theorem explicitContinuation_deriv2_pos {r γ δ σ q a b x : ℝ} (ha : 0 < a) (hab : a < b)
    (hqb : q < b) (hσ : 0 < σ) (hreg : 0 < δ ∧ 0 ≤ γ - r + δ ∨ δ = 0 ∧ σ ^ 2 / 2 < γ - r)
    (hax : a < x) :
    0 < deriv (deriv (explicitContinuation r γ δ σ q a b)) x := by
  obtain ⟨hl1, hl2, hsum⟩ := standing_exponent_props hσ hreg
  have hx : 0 < x := ha.trans hax
  have hC₁ := explicitContinuation_C1_pos ha hab hqb hσ (discriminant_pos hσ hreg)
  rw [(hasDerivAt_deriv_explicitContinuation ha hx).deriv]
  set l1 := charExponentPos r γ δ σ; set l2 := charExponentNeg r γ δ σ
  have hpow : a ^ (l1 - l2) * x ^ (l2 - 2) < x ^ (l1 - 2) := by
    have hpow1 := Real.one_lt_rpow ((one_lt_div ha).mpr hax) (show 0 < l1 - l2 by linarith)
    calc a ^ (l1 - l2) * x ^ (l2 - 2) = a ^ (l1 - l2) * x ^ (l2 - 2) * 1 := (mul_one _).symm
      _ < a ^ (l1 - l2) * x ^ (l2 - 2) * (x / a) ^ (l1 - l2) :=
          mul_lt_mul_of_pos_left hpow1
            (mul_pos (Real.rpow_pos_of_pos ha _) (Real.rpow_pos_of_pos hx _))
      _ = x ^ (l1 - 2) := by
          simpa [sub_sub_sub_cancel_right] using
            rpow_div_mul_cancel ha hx (p := l1 - 2) (q := l2 - 2)
  have hcoef_le : l2 * (l2 - 1) ≤ l1 * (l1 - 1) := by
    rw [← sub_nonneg, show l1 * (l1 - 1) - l2 * (l2 - 1) = (l1 - l2) * (l1 + l2 - 1) by ring]
    exact mul_nonneg (by linarith) (by linarith)
  have h1 : l2 * (l2 - 1) * (a ^ (l1 - l2) * x ^ (l2 - 2)) ≤
      l1 * (l1 - 1) * (a ^ (l1 - l2) * x ^ (l2 - 2)) :=
    mul_le_mul_of_nonneg_right hcoef_le
      (mul_nonneg (Real.rpow_pos_of_pos ha _).le (Real.rpow_pos_of_pos hx _).le)
  have h2 := mul_lt_mul_of_pos_left hpow (mul_pos (zero_lt_one.trans hl1) (sub_pos.mpr hl1))
  exact mul_pos hC₁ (by linarith)

/-- Convexity of `explicitContinuation` on `Ici a` when `0 < a < b` and `q < b`. -/
theorem explicitContinuation_convexOn {r γ δ σ q a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hqb : q < b) (hσ : 0 < σ) (hreg : 0 < δ ∧ 0 ≤ γ - r + δ ∨ δ = 0 ∧ σ ^ 2 / 2 < γ - r) :
    ConvexOn ℝ (Ici a) (explicitContinuation r γ δ σ q a b) := by
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Ici a)
    (fun z hz ↦
      ((hasDerivAt_explicitContinuation ha (ha.trans_le hz)).continuousAt).continuousWithinAt)
    (f' := deriv (explicitContinuation r γ δ σ q a b))
    (f'' := deriv (deriv (explicitContinuation r γ δ σ q a b)))
    (fun z hz ↦ ?_) (fun z hz ↦ ?_) (fun z hz ↦ ?_)
  · rw [interior_Ici] at hz
    exact (hasDerivAt_explicitContinuation (r := r) (γ := γ) (δ := δ) (σ := σ) (q := q)
      (b := b) ha (ha.trans hz)).differentiableAt.hasDerivAt.hasDerivWithinAt
  · rw [interior_Ici] at hz
    exact (hasDerivAt_deriv_explicitContinuation (r := r) (γ := γ) (δ := δ) (σ := σ)
      (q := q) (b := b) ha (ha.trans hz)).differentiableAt.hasDerivAt.hasDerivWithinAt
  · rw [interior_Ici] at hz
    exact (explicitContinuation_deriv2_pos ha hab hqb hσ hreg hz).le

/-- Positivity of `explicitContinuation` on `Ioi a` when `0 < a < b` and `q < b`. -/
theorem explicitContinuation_pos_of_gt {r γ δ σ q a b x : ℝ} (ha : 0 < a) (hab : a < b)
    (hqb : q < b) (hσ : 0 < σ) (hreg : 0 < δ ∧ 0 ≤ γ - r + δ ∨ δ = 0 ∧ σ ^ 2 / 2 < γ - r)
    (hax : a < x) :
    0 < explicitContinuation r γ δ σ q a b x := by
  obtain ⟨c, ⟨hc_gt, _⟩, hc⟩ := exists_deriv_eq_slope _ hax
    (fun z hz ↦
      ((hasDerivAt_explicitContinuation ha (ha.trans_le hz.1)).continuousAt).continuousWithinAt)
    (fun z hz ↦
      (hasDerivAt_explicitContinuation ha (ha.trans hz.1)).differentiableAt.differentiableWithinAt)
  have hpos := explicitContinuation_deriv_pos ha hab hqb hσ hreg hc_gt.le
  rw [hc, explicitContinuation_at_a r γ δ σ q b ha, sub_zero,
    lt_div_iff₀ (sub_pos.mpr hax), zero_mul] at hpos
  exact hpos

/-- Upper domination `explicitContinuation r γ δ σ q a b x ≤ x` on `[a, b]`. -/
theorem explicitContinuation_le_self {r γ δ σ q a b x : ℝ} (ha : 0 < a) (hab : a < b)
    (hq : 0 ≤ q) (hqb : q < b) (hσ : 0 < σ)
    (hreg : 0 < δ ∧ 0 ≤ γ - r + δ ∨ δ = 0 ∧ σ ^ 2 / 2 < γ - r) (hx : x ∈ Icc a b) :
    explicitContinuation r γ δ σ q a b x ≤ x := by
  have hΔ : 0 < discriminant r γ δ σ := discriminant_pos hσ hreg
  have h1 : 0 ≤ (b - x) / (b - a) := div_nonneg (sub_nonneg.mpr hx.2) (sub_pos.mpr hab).le
  have h2 : 0 ≤ (x - a) / (b - a) := div_nonneg (sub_nonneg.mpr hx.1) (sub_pos.mpr hab).le
  have hsum : (b - x) / (b - a) + (x - a) / (b - a) = 1 := by
    field_simp [(sub_pos.mpr hab).ne']; ring
  have hpt : (b - x) / (b - a) * a + (x - a) / (b - a) * b = x := by
    field_simp [(sub_pos.mpr hab).ne']; ring
  have hineq := (explicitContinuation_convexOn ha hab hqb hσ hreg).2
    (mem_Ici.mpr le_rfl) (mem_Ici.mpr hab.le) h1 h2 hsum
  simp only [smul_eq_mul, hpt] at hineq
  rw [explicitContinuation_at_a r γ δ σ q b ha,
    explicitContinuation_at_b r γ δ q ha hab hσ hΔ] at hineq
  have hlin : (b - x) / (b - a) * 0 + (x - a) / (b - a) * (b - q) ≤
      (b - x) / (b - a) * a + (x - a) / (b - a) * b :=
    add_le_add (mul_le_mul_of_nonneg_left ha.le h1) (mul_le_mul_of_nonneg_left (by linarith) h2)
  linarith

/-- Payoff domination `x - q ≤ explicitContinuation r γ δ σ q a b x` on `[a, b]` under the
smooth-fit condition. -/
theorem explicitContinuation_ge_sub {r γ δ σ q a b x : ℝ} (ha : 0 < a) (hab : a < b)
    (hqb : q < b) (hσ : 0 < σ) (hreg : 0 < δ ∧ 0 ≤ γ - r + δ ∨ δ = 0 ∧ σ ^ 2 / 2 < γ - r)
    (hfit : smoothFitPoly r γ δ σ q a (b / a) = 0) (hx : x ∈ Icc a b) :
    x - q ≤ explicitContinuation r γ δ σ q a b x := by
  have hΔ : 0 < discriminant r γ δ σ := discriminant_pos hσ hreg
  have hdb : deriv (explicitContinuation r γ δ σ q a b) b = 1 :=
    (deriv_explicitContinuation_at_b_eq_one_iff r γ δ q ha hab hσ hΔ).mpr hfit
  rcases eq_or_lt_of_le hx.2 with rfl | hxb
  · rw [explicitContinuation_at_b r γ δ q ha hab hσ hΔ]
  · let φ : ℝ → ℝ := fun z ↦ explicitContinuation r γ δ σ q a b z - (z - q)
    have hderiv_lt : ∀ z ∈ Ioo x b, deriv φ z < 0 := fun z hz ↦ by
      have hz_pos : 0 < z := ha.trans (hx.1.trans_lt hz.1)
      have h1' : HasDerivAt (explicitContinuation r γ δ σ q a b)
          (deriv (explicitContinuation r γ δ σ q a b) z) z :=
        (hasDerivAt_explicitContinuation (r := r) (γ := γ) (δ := δ) (σ := σ) (q := q)
          (b := b) ha hz_pos).differentiableAt.hasDerivAt
      have hφ_d : deriv φ z = deriv (explicitContinuation r γ δ σ q a b) z - 1 :=
        (h1'.sub ((hasDerivAt_id z).sub_const q)).deriv
      obtain ⟨c, ⟨hzc, _⟩, hc⟩ := exists_deriv_eq_slope (deriv (explicitContinuation r γ δ σ q a b))
        hz.2
        (fun w hw ↦ (hasDerivAt_deriv_explicitContinuation ha
          (hz_pos.trans_le hw.1)).continuousAt.continuousWithinAt)
        (fun w hw ↦ (hasDerivAt_deriv_explicitContinuation ha
          (hz_pos.trans hw.1)).differentiableAt.differentiableWithinAt)
      have hc_pos := explicitContinuation_deriv2_pos ha hab hqb hσ hreg
        (hx.1.trans_lt (hz.1.trans hzc))
      rw [hc, hdb, lt_div_iff₀ (sub_pos.mpr hz.2), zero_mul] at hc_pos
      linarith
    obtain ⟨c, ⟨hxc, hcb⟩, hc⟩ := exists_deriv_eq_slope φ hxb
      (fun z hz ↦ ((hasDerivAt_explicitContinuation ha
        (ha.trans_le (hx.1.trans hz.1))).continuousAt.sub
        (continuousAt_id.sub continuousAt_const)).continuousWithinAt)
      (fun z hz ↦ ((hasDerivAt_explicitContinuation ha
        (ha.trans (hx.1.trans_lt hz.1))).differentiableAt.sub
        ((hasDerivAt_id z).sub_const q).differentiableAt).differentiableWithinAt)
    have hneg := hderiv_lt c ⟨hxc, hcb⟩
    have hφb : φ b = 0 := by
      simp only [φ, explicitContinuation_at_b r γ δ q ha hab hσ hΔ, sub_self]
    rw [hc, hφb, zero_sub, div_neg_iff] at hneg
    rcases hneg with ⟨_, h⟩ | ⟨hneg, _⟩
    · exact absurd h (not_lt.mpr (sub_pos.mpr hxb).le)
    · dsimp only [φ] at hneg; linarith

/-- Payoff and linear growth bounds `max (x - q) 0 ≤ explicitValue x ≤ x` for `0 ≤ x`. -/
theorem explicitValue_bounds {r γ δ σ q a b x : ℝ} (ha : 0 < a) (haq : a ≤ q) (hab : a < b)
    (hqb : q < b) (hσ : 0 < σ) (hreg : 0 < δ ∧ 0 ≤ γ - r + δ ∨ δ = 0 ∧ σ ^ 2 / 2 < γ - r)
    (hfit : smoothFitPoly r γ δ σ q a (b / a) = 0) (hx : 0 ≤ x) :
    max (x - q) 0 ≤ explicitValue r γ δ σ q a b x ∧ explicitValue r γ δ σ q a b x ≤ x := by
  have hq : 0 ≤ q := ha.le.trans haq
  rcases le_or_gt x a with hxa | hax
  · rw [explicitValue_of_le hxa]
    exact ⟨max_le (by linarith) le_rfl, hx⟩
  · rcases lt_or_ge x b with hxb | hbx
    · rw [explicitValue_of_mem_Ioo hax hxb]
      exact ⟨max_le (explicitContinuation_ge_sub ha hab hqb hσ hreg hfit ⟨hax.le, hxb.le⟩)
          (explicitContinuation_pos_of_gt ha hab hqb hσ hreg hax).le,
        explicitContinuation_le_self ha hab hq hqb hσ hreg ⟨hax.le, hxb.le⟩⟩
    · rw [explicitValue_of_ge hax hbx]
      exact ⟨(max_eq_left (by linarith)).le, by linarith⟩

private lemma deriv_explicitValue_eq {r γ δ σ q a b z : ℝ} (ha : 0 < a) (hab : a < b) (hσ : 0 < σ)
    (hΔ : 0 < discriminant r γ δ σ) (hfit : smoothFitPoly r γ δ σ q a (b / a) = 0)
    (hz : a < z) :
    deriv (explicitValue r γ δ σ q a b) z =
      if z ≤ b then deriv (explicitContinuation r γ δ σ q a b) z else 1 := by
  rcases lt_trichotomy z b with hzb | rfl | hbz
  · rw [ite_eq_left_iff.mpr fun hn ↦ (hn hzb.le).elim]
    have hev : explicitValue r γ δ σ q a b =ᶠ[𝓝 z] explicitContinuation r γ δ σ q a b :=
      Filter.Eventually.mono (Ioo_mem_nhds hz hzb) fun y hy ↦
        explicitValue_of_mem_Ioo hy.1 hy.2
    exact hev.deriv_eq
  · rw [ite_eq_left_iff.mpr fun hn ↦ (hn le_rfl).elim,
      (hasDerivAt_explicitValue_at_b r γ δ q ha hab hσ hΔ hfit).deriv,
      (deriv_explicitContinuation_at_b_eq_one_iff r γ δ q ha hab hσ hΔ).mpr hfit]
  · rw [ite_eq_right_iff.mpr fun hle ↦ (hbz.not_ge hle).elim]
    have hev : explicitValue r γ δ σ q a b =ᶠ[𝓝 z] fun y ↦ y - q :=
      Filter.Eventually.mono (Ioi_mem_nhds hbz) fun y hy ↦
        explicitValue_of_ge (hab.trans hy) hy.le
    rw [hev.deriv_eq]
    exact ((hasDerivAt_id' z).sub_const q).deriv

/-- Monotonicity of `explicitValue r γ δ σ q a b` on `ℝ`. -/
theorem explicitValue_monotone {r γ δ σ q a b : ℝ} (ha : 0 < a) (hab : a < b) (hqb : q < b)
    (hσ : 0 < σ) (hreg : 0 < δ ∧ 0 ≤ γ - r + δ ∨ δ = 0 ∧ σ ^ 2 / 2 < γ - r)
    (hfit : smoothFitPoly r γ δ σ q a (b / a) = 0) :
    Monotone (explicitValue r γ δ σ q a b) := by
  have hΔ : 0 < discriminant r γ δ σ := discriminant_pos hσ hreg
  have hmono : MonotoneOn (explicitValue r γ δ σ q a b) (Ici a) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici a)
      ((explicitValue_continuous_on_Ioi r γ δ q ha hab hσ hΔ).mono fun z hz ↦ ha.trans_le hz)
      ((explicitValue_contDiffOn_C1_at_b r γ δ q ha hab hσ hΔ hfit).differentiableOn
        one_ne_zero |>.mono fun z hz ↦ by
          rw [interior_Ici] at hz; exact ⟨ha.trans hz, hz.ne'⟩)
      fun z hz ↦ ?_
    rw [interior_Ici] at hz
    rw [deriv_explicitValue_eq ha hab hσ hΔ hfit hz]
    split_ifs
    · exact (explicitContinuation_deriv_pos ha hab hqb hσ hreg hz.le).le
    · exact zero_le_one
  intro x y hxy
  rcases le_or_gt y a with hya | hay
  · rw [explicitValue_of_le (hxy.trans hya), explicitValue_of_le hya]
  · rcases le_or_gt x a with hxa | hax
    · rw [explicitValue_of_le hxa]
      have ha0 : explicitValue r γ δ σ q a b a = 0 := explicitValue_of_le le_rfl
      exact ha0 ▸ hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hay.le) hay.le
    · exact hmono (mem_Ici.mpr hax.le) (mem_Ici.mpr hay.le) hxy

/-- Convexity of `explicitValue r γ δ σ q a b` on `ℝ`. -/
theorem explicitValue_convexOn {r γ δ σ q a b : ℝ} (ha : 0 < a) (hab : a < b) (hqb : q < b)
    (hσ : 0 < σ) (hreg : 0 < δ ∧ 0 ≤ γ - r + δ ∨ δ = 0 ∧ σ ^ 2 / 2 < γ - r)
    (hfit : smoothFitPoly r γ δ σ q a (b / a) = 0) :
    ConvexOn ℝ univ (explicitValue r γ δ σ q a b) := by
  have hΔ : 0 < discriminant r γ δ σ := discriminant_pos hσ hreg
  have hd_ec_mono : MonotoneOn (deriv (explicitContinuation r γ δ σ q a b)) (Ioi a) :=
    monotoneOn_of_deriv_nonneg (convex_Ioi a)
      (fun z hz ↦
        (hasDerivAt_deriv_explicitContinuation ha (ha.trans hz)).continuousAt.continuousWithinAt)
      (fun z hz ↦ by
        rw [interior_Ioi] at hz
        exact (hasDerivAt_deriv_explicitContinuation ha
          (ha.trans hz)).differentiableAt.differentiableWithinAt)
      fun z hz ↦ by
        rw [interior_Ioi] at hz
        exact (explicitContinuation_deriv2_pos ha hab hqb hσ hreg hz).le
  have hdb := (deriv_explicitContinuation_at_b_eq_one_iff r γ δ q ha hab hσ hΔ).mpr hfit
  have hconv_Ici : ConvexOn ℝ (Ici a) (explicitValue r γ δ σ q a b) := by
    refine MonotoneOn.convexOn_of_deriv (convex_Ici a)
      ((explicitValue_continuous_on_Ioi r γ δ q ha hab hσ hΔ).mono fun z hz ↦ ha.trans_le hz)
      ((explicitValue_contDiffOn_C1_at_b r γ δ q ha hab hσ hΔ hfit).differentiableOn
        one_ne_zero |>.mono fun z hz ↦ by
          rw [interior_Ici] at hz; exact ⟨ha.trans hz, hz.ne'⟩)
      fun x hx y hy hxy ↦ ?_
    rw [interior_Ici] at hx hy
    rw [deriv_explicitValue_eq ha hab hσ hΔ hfit hx, deriv_explicitValue_eq ha hab hσ hΔ hfit hy]
    split_ifs with hxb hyb
    · exact hd_ec_mono hx hy hxy
    · exact hdb ▸ hd_ec_mono hx hab hxb
    · linarith
    · exact le_rfl
  have hmono := explicitValue_monotone ha hab hqb hσ hreg hfit
  have hnonneg : ∀ y : ℝ, a ≤ y → 0 ≤ explicitValue r γ δ σ q a b y := fun y hy ↦
    (explicitValue_of_le (le_rfl : a ≤ a)) ▸ hmono hy
  refine ⟨convex_univ, fun x _ y _ s t hs ht hst ↦ ?_⟩
  rcases le_or_gt x a with hxa | hax <;> rcases le_or_gt y a with hya | hay
  · rw [explicitValue_of_le hxa, explicitValue_of_le hya,
      explicitValue_of_le (by simp only [smul_eq_mul]; nlinarith), smul_zero, smul_zero, add_zero]
  · rw [explicitValue_of_le hxa, smul_zero, zero_add]
    simp only [smul_eq_mul]
    rcases le_or_gt (s * x + t * y) a with hza | haz
    · rw [explicitValue_of_le hza]; exact mul_nonneg ht (hnonneg y hay.le)
    · have hne : y - a ≠ 0 := (sub_pos.mpr hay).ne'
      have hw1 : 0 ≤ (y - (s * x + t * y)) / (y - a) :=
        div_nonneg (by nlinarith) (sub_pos.mpr hay).le
      have hw2 : 0 ≤ ((s * x + t * y) - a) / (y - a) :=
        div_nonneg (sub_pos.mpr haz).le (sub_pos.mpr hay).le
      have hsum : (y - (s * x + t * y)) / (y - a) + ((s * x + t * y) - a) / (y - a) = 1 := by
        rw [← add_div, sub_add_sub_cancel, div_self hne]
      have hpt : (y - (s * x + t * y)) / (y - a) * a + ((s * x + t * y) - a) / (y - a) * y =
          s * x + t * y := by
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hne]; ring
      have hc := hconv_Ici.2 (mem_Ici.mpr le_rfl) (mem_Ici.mpr hay.le) hw1 hw2 hsum
      simp only [smul_eq_mul, hpt, explicitValue_of_le (le_rfl : a ≤ a), mul_zero, zero_add] at hc
      have hle_t : ((s * x + t * y) - a) / (y - a) ≤ t := by
        rw [div_le_iff₀ (sub_pos.mpr hay)]; nlinarith
      exact hc.trans (mul_le_mul_of_nonneg_right hle_t (hnonneg y hay.le))
  · rw [explicitValue_of_le hya, smul_zero, add_zero]
    simp only [smul_eq_mul]
    rcases le_or_gt (s * x + t * y) a with hza | haz
    · rw [explicitValue_of_le hza]; exact mul_nonneg hs (hnonneg x hax.le)
    · have hne : x - a ≠ 0 := (sub_pos.mpr hax).ne'
      have hw1 : 0 ≤ (x - (s * x + t * y)) / (x - a) :=
        div_nonneg (by nlinarith) (sub_pos.mpr hax).le
      have hw2 : 0 ≤ ((s * x + t * y) - a) / (x - a) :=
        div_nonneg (sub_pos.mpr haz).le (sub_pos.mpr hax).le
      have hsum : (x - (s * x + t * y)) / (x - a) + ((s * x + t * y) - a) / (x - a) = 1 := by
        rw [← add_div, sub_add_sub_cancel, div_self hne]
      have hpt : (x - (s * x + t * y)) / (x - a) * a + ((s * x + t * y) - a) / (x - a) * x =
          s * x + t * y := by
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hne]; ring
      have hc := hconv_Ici.2 (mem_Ici.mpr le_rfl) (mem_Ici.mpr hax.le) hw1 hw2 hsum
      simp only [smul_eq_mul, hpt, explicitValue_of_le (le_rfl : a ≤ a), mul_zero, zero_add] at hc
      have hle_s : ((s * x + t * y) - a) / (x - a) ≤ s := by
        rw [div_le_iff₀ (sub_pos.mpr hax)]; nlinarith
      exact hc.trans (mul_le_mul_of_nonneg_right hle_s (hnonneg x hax.le))
  · exact hconv_Ici.2 (mem_Ici.mpr hax.le) (mem_Ici.mpr hay.le) hs ht hst

private lemma stockLoanOperator_congr_nhds {r γ δ σ : ℝ} {f g : ℝ → ℝ} {x : ℝ}
    (h : f =ᶠ[𝓝 x] g) :
    stockLoanOperator r γ δ σ f x = stockLoanOperator r γ δ σ g x := by
  have hd : deriv f =ᶠ[𝓝 x] deriv g := by
    obtain ⟨U, hU_sub, hU_open, hxU⟩ := mem_nhds_iff.mp h
    exact Filter.eventually_of_mem (hU_open.mem_nhds hxU) fun y hy ↦
      Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (hU_open.mem_nhds hy) hU_sub)
  simp only [stockLoanOperator_apply, h.eq_of_nhds, h.deriv_eq, hd.deriv_eq]

/-- `stockLoanOperator (explicitValue ...) x = 0` on the open continuation interval `(a, b)`. -/
theorem explicitValue_stockLoanOperator_of_mem_Ioo {r γ δ σ q a b x : ℝ} (hσ : σ ≠ 0)
    (hΔ : 0 ≤ discriminant r γ δ σ) (hx : x ∈ Ioo a b) (hx_pos : 0 < x) :
    stockLoanOperator r γ δ σ (explicitValue r γ δ σ q a b) x = 0 := by
  rw [stockLoanOperator_congr_nhds (Filter.Eventually.mono (Ioo_mem_nhds hx.1 hx.2) fun y hy ↦
    explicitValue_of_mem_Ioo hy.1 hy.2)]
  exact stockLoanOperator_explicitContinuation r γ δ q a b hσ hΔ hx_pos

/-- `stockLoanOperator (explicitValue ...) x ≤ 0` on the exercise region `(b, ∞)`. -/
theorem explicitValue_stockLoanOperator_of_gt {r γ δ σ q a b x : ℝ} (hab : a < b) (hq : 0 < q)
    (hqb : q ≤ b) (hσ : 0 < σ) (hreg : 0 < δ ∧ 0 ≤ γ - r + δ ∨ δ = 0 ∧ σ ^ 2 / 2 < γ - r)
    (hbx : b < x) :
    stockLoanOperator r γ δ σ (explicitValue r γ δ σ q a b) x ≤ 0 := by
  rw [stockLoanOperator_congr_nhds (Filter.Eventually.mono (Ioi_mem_nhds hbx) fun y hy ↦
    explicitValue_of_ge (hab.trans hy) hy.le)]
  exact stockLoanOperator_affine_sub_nonpos hq (hqb.trans hbx.le) hσ hreg

/-- `stockLoanOperator (explicitValue ...) x ≤ 0` on `Ioi a \ {b}`. -/
theorem explicitValue_stockLoanOperator_le {r γ δ σ q a b x : ℝ} (ha : 0 < a) (hab : a < b)
    (hq : 0 < q) (hqb : q ≤ b) (hσ : 0 < σ)
    (hreg : 0 < δ ∧ 0 ≤ γ - r + δ ∨ δ = 0 ∧ σ ^ 2 / 2 < γ - r) (hx : x ∈ Ioi a \ {b}) :
    stockLoanOperator r γ δ σ (explicitValue r γ δ σ q a b) x ≤ 0 := by
  rcases lt_or_gt_of_ne hx.2 with hxb | hbx
  · exact (explicitValue_stockLoanOperator_of_mem_Ioo hσ.ne' (discriminant_pos hσ hreg).le
      ⟨hx.1, hxb⟩ (ha.trans hx.1)).le
  · exact explicitValue_stockLoanOperator_of_gt hab hq hqb hσ hreg hbx

/-- Uniform derivative and second-derivative bounds on compact subintervals `Icc l r' \ {b}`
with `a < l`. -/
theorem explicitValue_deriv_bddOn_Icc {r γ δ σ q a b l r' : ℝ} (ha : 0 < a) (hab : a < b)
    (hal : a < l) :
    ∃ B : ℝ, ∀ y ∈ Icc l r' \ ({b} : Set ℝ),
      |deriv (explicitValue r γ δ σ q a b) y| ≤ B ∧
        |deriv (deriv (explicitValue r γ δ σ q a b)) y| ≤ B := by
  set C₁ := (b - q) / normConstC r γ δ σ a b * (b ^ (driftParam r γ δ σ / σ) *
    a ^ (-Real.sqrt (discriminant r γ δ σ) / σ))
  set l1 := charExponentPos r γ δ σ; set l2 := charExponentNeg r γ δ σ
  let g1 : ℝ → ℝ := fun z ↦
    C₁ * (l1 * z ^ (l1 - 1) - a ^ (l1 - l2) * l2 * z ^ (l2 - 1))
  let g2 : ℝ → ℝ := fun z ↦
    C₁ * (l1 * (l1 - 1) * z ^ (l1 - 2) - a ^ (l1 - l2) * l2 * (l2 - 1) * z ^ (l2 - 2))
  have hg1_cont : ContinuousOn g1 (Icc l r') := fun z hz ↦ by
    have hz0 : z ≠ 0 := (ha.trans (hal.trans_le hz.1)).ne'
    exact ((continuousAt_const.mul ((continuousAt_const.mul (continuousAt_id.rpow_const
      (Or.inl hz0))).sub (continuousAt_const.mul (continuousAt_id.rpow_const
      (Or.inl hz0)))))).continuousWithinAt
  have hg2_cont : ContinuousOn g2 (Icc l r') := fun z hz ↦ by
    have hz0 : z ≠ 0 := (ha.trans (hal.trans_le hz.1)).ne'
    exact ((continuousAt_const.mul ((continuousAt_const.mul (continuousAt_id.rpow_const
      (Or.inl hz0))).sub (continuousAt_const.mul (continuousAt_id.rpow_const
      (Or.inl hz0)))))).continuousWithinAt
  obtain ⟨B1, hB1⟩ := isCompact_Icc.exists_bound_of_continuousOn hg1_cont
  obtain ⟨B2, hB2⟩ := isCompact_Icc.exists_bound_of_continuousOn hg2_cont
  refine ⟨max 1 (max B1 B2), fun y hy ↦ ?_⟩
  rcases lt_or_gt_of_ne hy.2 with hyb | hby
  · have hay : a < y := hal.trans_le hy.1.1
    have hev1 : explicitValue r γ δ σ q a b =ᶠ[𝓝 y] explicitContinuation r γ δ σ q a b :=
      Filter.Eventually.mono (Ioo_mem_nhds hay hyb) fun z hz ↦
        explicitValue_of_mem_Ioo hz.1 hz.2
    have hev2 : deriv (explicitValue r γ δ σ q a b) =ᶠ[𝓝 y]
        deriv (explicitContinuation r γ δ σ q a b) :=
      Filter.Eventually.mono (Ioo_mem_nhds hay hyb) fun z hz ↦
        have hloc : explicitValue r γ δ σ q a b =ᶠ[𝓝 z] explicitContinuation r γ δ σ q a b :=
          Filter.Eventually.mono (Ioo_mem_nhds hz.1 hz.2) fun w hw ↦
            explicitValue_of_mem_Ioo hw.1 hw.2
        hloc.deriv_eq
    rw [hev1.deriv_eq, hev2.deriv_eq, (hasDerivAt_explicitContinuation ha (ha.trans hay)).deriv,
      (hasDerivAt_deriv_explicitContinuation ha (ha.trans hay)).deriv]
    exact ⟨(Real.norm_eq_abs _ ▸ hB1 y hy.1).trans ((le_max_left _ _).trans (le_max_right _ _)),
      (Real.norm_eq_abs _ ▸ hB2 y hy.1).trans ((le_max_right _ _).trans (le_max_right _ _))⟩
  · have hev1 : explicitValue r γ δ σ q a b =ᶠ[𝓝 y] fun z ↦ z - q :=
      Filter.Eventually.mono (Ioi_mem_nhds hby) fun z hz ↦
        explicitValue_of_ge (hab.trans hz) hz.le
    have hev2 : deriv (explicitValue r γ δ σ q a b) =ᶠ[𝓝 y] fun _ ↦ (1 : ℝ) :=
      Filter.Eventually.mono (Ioi_mem_nhds hby) fun z hz ↦ by
        have hloc : explicitValue r γ δ σ q a b =ᶠ[𝓝 z] fun w ↦ w - q :=
          Filter.Eventually.mono (Ioi_mem_nhds hz) fun w hw ↦
            explicitValue_of_ge (hab.trans hw) hw.le
        rw [hloc.deriv_eq]
        exact ((hasDerivAt_id' z).sub_const q).deriv
    rw [hev1.deriv_eq, ((hasDerivAt_id' y).sub_const q).deriv, hev2.deriv_eq, deriv_const]
    norm_num

end ExplicitValueBounds

end Papers.arxiv_1005_1357
