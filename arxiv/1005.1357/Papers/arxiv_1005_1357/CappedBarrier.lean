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
# Capped-Margin Smooth-Fit Barrier and High-Cap Continuation Bounds (Section 5)

Analytic properties of the capped-margin smooth-fit polynomial `cappedSmoothFitPoly`
(`\label{sovle_b1}`), existence and uniqueness of `cappedOptimalBarrier`, and derivative /
domination bounds for `cappedContinuation` (`\label{solution11}`) for Jiang–Liang–Wu
(`arXiv:1005.1357v3`).
-/

public section
noncomputable section
namespace Papers.arxiv_1005_1357
open Set Filter

section CappedSmoothFitBarrier

private lemma standing_exponents {r γ δ σ : ℝ} (hσ : 0 < σ)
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

private lemma marginBoundFun_split {r γ δ σ q a y : ℝ} (hσ : 0 < σ)
    (hreg : 0 < δ ∧ 0 ≤ γ - r + δ ∨ δ = 0 ∧ σ ^ 2 / 2 < γ - r) (hy : 0 < y) :
    let l1 := charExponentPos r γ δ σ
    let l2 := charExponentNeg r γ δ σ
    marginBoundFun r γ δ σ q a y =
      y ^ (-l2) * (((l1 + 1 - l2) / l1) * (y - q / a) +
        (q / a) * ((l1 + l2 - 1) / (l1 * (l1 - 1)))) := by
  intro l1 l2
  obtain ⟨hl1, _, _⟩ := standing_exponents hσ hreg
  have h1 : l1 ≠ 0 := (zero_lt_one.trans hl1).ne'
  have h1' : l1 - 1 ≠ 0 := (sub_pos.mpr hl1).ne'
  rw [marginBoundFun_def]; dsimp only
  have hy1 : y ^ (1 - l2) = y ^ (-l2) * y := by
    rw [sub_eq_neg_add, Real.rpow_add hy, Real.rpow_one]
  rw [hy1]; field_simp; ring

private lemma marginBoundFun_ge_of_ge_div {r γ δ σ q a k y : ℝ} (ha : 0 < a) (haq : a < q)
    (hσ : 0 < σ) (hreg : 0 < δ ∧ 0 ≤ γ - r + δ ∨ δ = 0 ∧ σ ^ 2 / 2 < γ - r)
    (hk1 : k < 1) (hk_bound : k ≤ marginBoundFun r γ δ σ q a (q / a)) (hy : q / a ≤ y) :
    k ≤ marginBoundFun r γ δ σ q a y := by
  obtain ⟨hl1, hl2, hsum⟩ := standing_exponents hσ hreg
  set l1 := charExponentPos r γ δ σ; set l2 := charExponentNeg r γ δ σ
  have hqa1 : 1 < q / a := (one_lt_div ha).mpr haq
  have hqa : 0 < q / a := zero_lt_one.trans hqa1
  have hy_pos : 0 < y := hqa.trans_le hy
  have hy1 : 1 ≤ y := hqa1.le.trans hy
  by_cases hl2_le : l2 ≤ 0
  · refine hk_bound.trans ?_
    rw [marginBoundFun_split hσ hreg hqa, marginBoundFun_split hσ hreg hy_pos, sub_self, mul_zero,
      zero_add]
    have hpow : (q / a) ^ (-l2) ≤ y ^ (-l2) :=
      Real.rpow_le_rpow hqa.le hy (neg_nonneg.mpr hl2_le)
    have hlin : (q / a) * ((l1 + l2 - 1) / (l1 * (l1 - 1))) ≤
        ((l1 + 1 - l2) / l1) * (y - q / a) +
          (q / a) * ((l1 + l2 - 1) / (l1 * (l1 - 1))) := by
      have ht : 0 ≤ ((l1 + 1 - l2) / l1) * (y - q / a) :=
        mul_nonneg (div_nonneg (by linarith) (zero_lt_one.trans hl1).le) (sub_nonneg.mpr hy)
      linarith
    have hlin_nn : 0 ≤ (q / a) * ((l1 + l2 - 1) / (l1 * (l1 - 1))) :=
      mul_nonneg hqa.le (div_nonneg (sub_nonneg.mpr hsum)
        (mul_pos (zero_lt_one.trans hl1) (sub_pos.mpr hl1)).le)
    exact mul_le_mul hpow hlin hlin_nn (Real.rpow_pos_of_pos hy_pos _).le
  · push Not at hl2_le
    by_cases hnum : l1 - 1 - l2 < 0
    · refine hk1.le.trans ?_
      rw [marginBoundFun_def]; dsimp only [l1, l2]
      have ht1 : 1 ≤ ((l1 + 1 - l2) / l1) * y ^ (1 - l2) :=
        one_le_mul_of_one_le_of_one_le ((one_le_div (zero_lt_one.trans hl1)).mpr (by linarith))
          (Real.one_le_rpow hy1 (sub_nonneg.mpr hl2))
      have ht2 : (q / a) * ((l1 - 1 - l2) / (l1 - 1)) * y ^ (-l2) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hqa.le
          (div_nonpos_of_nonpos_of_nonneg hnum.le (sub_pos.mpr hl1).le))
          (Real.rpow_pos_of_pos hy_pos _).le
      linarith
    · push Not at hnum
      have hmono : MonotoneOn (marginBoundFun r γ δ σ q a) (Ioi 0) := by
        have hderiv : ∀ z ∈ Ioi 0, HasDerivAt (marginBoundFun r γ δ σ q a)
            (z ^ (-l2 - 1) * (((l1 + 1 - l2) * (1 - l2) / l1) * z +
              (q / a) * (l2 * (l1 - 1 - l2) / (l1 - 1)))) z := by
          intro z hz
          have hz' : z ≠ 0 := (mem_Ioi.mp hz).ne'
          have h1 := ((hasDerivAt_id z).rpow_const (p := 1 - l2) (Or.inl hz')).const_mul
            ((l1 + 1 - l2) / l1)
          have h2 := ((hasDerivAt_id z).rpow_const (p := -l2) (Or.inl hz')).const_mul
            ((q / a) * ((l1 - 1 - l2) / (l1 - 1)))
          have hd : HasDerivAt (marginBoundFun r γ δ σ q a)
              (((l1 + 1 - l2) / l1) * (1 * (1 - l2) * z ^ (1 - l2 - 1)) -
                ((q / a) * ((l1 - 1 - l2) / (l1 - 1))) * (1 * (-l2) * z ^ (-l2 - 1))) z := by
            convert h1.sub h2 using 1
            · ext w; rw [marginBoundFun_def]; rfl
            · simp only [id_eq]
          refine hd.congr_deriv ?_
          have hz1 : z ^ (1 - l2 - 1) = z ^ (-l2 - 1) * z := by
            conv_rhs => arg 2; rw [← Real.rpow_one z]
            rw [← Real.rpow_add (mem_Ioi.mp hz)]; congr 1; ring
          rw [hz1]
          ring
        refine monotoneOn_of_deriv_nonneg (convex_Ioi 0)
          (fun z hz ↦ (hderiv z hz).continuousAt.continuousWithinAt)
          (fun z hz ↦ (hderiv z (interior_subset hz)).differentiableAt.differentiableWithinAt)
          ?_
        intro z hz
        have hz0 : z ∈ Ioi 0 := interior_subset hz
        rw [(hderiv z hz0).deriv]
        refine mul_nonneg (Real.rpow_pos_of_pos hz0 _).le (add_nonneg ?_ ?_)
        · exact mul_nonneg (div_nonneg (mul_nonneg (by linarith) (sub_nonneg.mpr hl2))
            (zero_lt_one.trans hl1).le) (mem_Ioi.mp hz0).le
        · exact mul_nonneg hqa.le (div_nonneg (mul_nonneg hl2_le.le hnum) (sub_pos.mpr hl1).le)
      exact hk_bound.trans (hmono hqa hy_pos hy)

private def cappedScaledDeriv1 (r γ δ σ q a k y : ℝ) : ℝ :=
  let l1 := charExponentPos r γ δ σ; let l2 := charExponentNeg r γ δ σ
  (l1 - 1) * (l1 + 1 - l2) * y ^ (l1 - l2) -
    (q / a) * l1 * (l1 - l2) * y ^ (l1 - l2 - 1) + (1 - l2) -
    k * (l1 - l2) * l1 * y ^ (l1 - 1)

private lemma hasDerivAt_cappedSmoothFitPolyScaled (r γ δ σ q a k : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (cappedSmoothFitPolyScaled r γ δ σ q a k)
      (cappedScaledDeriv1 r γ δ σ q a k y) y := by
  set l1 := charExponentPos r γ δ σ; set l2 := charExponentNeg r γ δ σ
  have h1 := ((hasDerivAt_id y).rpow_const (p := l1 + 1 - l2) (Or.inl hy.ne')).const_mul (l1 - 1)
  have h2 := ((hasDerivAt_id y).rpow_const (p := l1 - l2) (Or.inl hy.ne')).const_mul ((q / a) * l1)
  have h3 := ((hasDerivAt_id y).const_mul (1 - l2)).add_const ((q / a) * l2)
  have h4 := ((hasDerivAt_id y).rpow_const (p := l1) (Or.inl hy.ne')).const_mul (k * (l1 - l2))
  have hf : HasDerivAt (fun z : ℝ ↦ (l1 - 1) * z ^ (l1 + 1 - l2) -
      (q / a) * l1 * z ^ (l1 - l2) + (1 - l2) * z + (q / a) * l2 -
      k * (l1 - l2) * z ^ l1) (cappedScaledDeriv1 r γ δ σ q a k y) y := by
    convert (((h1.sub h2).add h3).sub h4) using 1
    · ext z; simp only [Pi.sub_apply, Pi.add_apply, id_eq]; ring
    · dsimp only [cappedScaledDeriv1]; simp only [id_eq]
      rw [show l1 + 1 - l2 - 1 = l1 - l2 by ring]; ring
  exact hf.congr_of_eventuallyEq (eventually_of_mem (Ioi_mem_nhds hy) fun z hz ↦
    cappedSmoothFitPolyScaled_eq_of_pos r γ δ σ q a k hz)

private lemma hasDerivAt_cappedScaledDeriv1 {r γ δ σ q a k : ℝ} (hσ : 0 < σ)
    (hreg : 0 < δ ∧ 0 ≤ γ - r + δ ∨ δ = 0 ∧ σ ^ 2 / 2 < γ - r) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (cappedScaledDeriv1 r γ δ σ q a k)
      ((charExponentPos r γ δ σ - charExponentNeg r γ δ σ) * charExponentPos r γ δ σ *
        (charExponentPos r γ δ σ - 1) * y ^ (charExponentPos r γ δ σ - 2) *
        (marginBoundFun r γ δ σ q a y - k)) y := by
  obtain ⟨hl1, _, _⟩ := standing_exponents hσ hreg
  have hl1_ne : charExponentPos r γ δ σ ≠ 0 := (zero_lt_one.trans hl1).ne'
  have hl1_sub_ne : charExponentPos r γ δ σ - 1 ≠ 0 := (sub_pos.mpr hl1).ne'
  let l1 := charExponentPos r γ δ σ; let l2 := charExponentNeg r γ δ σ
  have h1 := ((hasDerivAt_id y).rpow_const (p := l1 - l2) (Or.inl hy.ne')).const_mul
    ((l1 - 1) * (l1 + 1 - l2))
  have h2 := ((hasDerivAt_id y).rpow_const (p := l1 - l2 - 1) (Or.inl hy.ne')).const_mul
    ((q / a) * l1 * (l1 - l2))
  have h4 := ((hasDerivAt_id y).rpow_const (p := l1 - 1) (Or.inl hy.ne')).const_mul
    (k * (l1 - l2) * l1)
  have hfun : cappedScaledDeriv1 r γ δ σ q a k = fun z ↦
      (l1 - 1) * (l1 + 1 - l2) * z ^ (l1 - l2) -
        (q / a) * l1 * (l1 - l2) * z ^ (l1 - l2 - 1) + (1 - l2) -
        k * (l1 - l2) * l1 * z ^ (l1 - 1) := rfl
  rw [hfun]
  refine (((h1.sub h2).add_const (1 - l2)).sub h4).congr_deriv ?_
  rw [marginBoundFun_def]; dsimp only [l1, l2]
  have hy1 : y ^ (charExponentPos r γ δ σ - 2) * y ^ (1 - charExponentNeg r γ δ σ) =
      y ^ (charExponentPos r γ δ σ - charExponentNeg r γ δ σ - 1) := by
    rw [← Real.rpow_add hy]; congr 1; ring
  have hy2 : y ^ (charExponentPos r γ δ σ - 2) * y ^ (-charExponentNeg r γ δ σ) =
      y ^ (charExponentPos r γ δ σ - charExponentNeg r γ δ σ - 1 - 1) := by
    rw [← Real.rpow_add hy]; congr 1; ring
  simp only [id_eq]
  rw [← hy1, ← hy2, show charExponentPos r γ δ σ - 1 - 1 = charExponentPos r γ δ σ - 2 by ring]
  field_simp; ring

/-- Convexity of `cappedSmoothFitPolyScaled` on `[q / a, ∞)` when `k < 1` and
`k ≤ marginBoundFun r γ δ σ q a (q / a)`. -/
theorem cappedSmoothFitPolyScaled_convexOn {r γ δ σ q a k : ℝ} (ha : 0 < a) (haq : a < q)
    (hσ : 0 < σ) (hreg : 0 < δ ∧ 0 ≤ γ - r + δ ∨ δ = 0 ∧ σ ^ 2 / 2 < γ - r)
    (hk1 : k < 1) (hk_bound : k ≤ marginBoundFun r γ δ σ q a (q / a)) :
    ConvexOn ℝ (Ici (q / a)) (cappedSmoothFitPolyScaled r γ δ σ q a k) := by
  obtain ⟨hl1, hl2, _⟩ := standing_exponents hσ hreg
  have hqa : 0 < q / a := div_pos (ha.trans haq) ha
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Ici (q / a))
    (fun y hy ↦ (hasDerivAt_cappedSmoothFitPolyScaled r γ δ σ q a k
      (hqa.trans_le hy)).continuousAt.continuousWithinAt)
    (fun y hy ↦ by
      rw [interior_Ici] at hy
      exact (hasDerivAt_cappedSmoothFitPolyScaled r γ δ σ q a k (hqa.trans hy)).hasDerivWithinAt)
    (fun y hy ↦ by
      rw [interior_Ici] at hy
      exact (hasDerivAt_cappedScaledDeriv1 hσ hreg (hqa.trans hy)).hasDerivWithinAt)
    fun y hy ↦ ?_
  rw [interior_Ici] at hy
  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by linarith)
    (zero_lt_one.trans hl1).le) (sub_pos.mpr hl1).le)
    (Real.rpow_pos_of_pos (hqa.trans hy) _).le)
    (sub_nonneg.mpr (marginBoundFun_ge_of_ge_div ha haq hσ hreg hk1 hk_bound hy.le))

/-- Negativity of `cappedSmoothFitPolyScaled` at `y = q / a`. -/
theorem cappedSmoothFitPolyScaled_at_div_neg {r γ δ σ q a k : ℝ} (ha : 0 < a) (haq : a < q)
    (hσ : 0 < σ) (hreg : 0 < δ ∧ 0 ≤ γ - r + δ ∨ δ = 0 ∧ σ ^ 2 / 2 < γ - r) (hk0 : 0 ≤ k) :
    cappedSmoothFitPolyScaled r γ δ σ q a k (q / a) < 0 := by
  obtain ⟨hl1, hl2, _⟩ := standing_exponents hσ hreg
  have h1 : 1 < q / a := (one_lt_div ha).mpr haq
  have hqa : 0 < q / a := zero_lt_one.trans h1
  rw [cappedSmoothFitPolyScaled_def, cappedSmoothFitPoly_def, smoothFitPoly_def]; dsimp only
  have hpow1 : (q / a) * (q / a) ^ charExponentPos r γ δ σ =
      (q / a) ^ (charExponentPos r γ δ σ + 1) := by
    conv_lhs => arg 1; rw [← Real.rpow_one (q / a)]
    rw [← Real.rpow_add hqa, add_comm]
  have hpow2 : (q / a) * (q / a) ^ charExponentNeg r γ δ σ =
      (q / a) ^ (charExponentNeg r γ δ σ + 1) := by
    conv_lhs => arg 1; rw [← Real.rpow_one (q / a)]
    rw [← Real.rpow_add hqa, add_comm]
  have hbase : smoothFitPoly r γ δ σ q a (q / a) < 0 := by
    rw [smoothFitPoly_def]; dsimp only
    have hsim : (charExponentPos r γ δ σ - 1) * (q / a) ^ (charExponentPos r γ δ σ + 1) -
          (q / a) * charExponentPos r γ δ σ * (q / a) ^ charExponentPos r γ δ σ +
          (1 - charExponentNeg r γ δ σ) * (q / a) ^ (charExponentNeg r γ δ σ + 1) +
          (q / a) * charExponentNeg r γ δ σ * (q / a) ^ charExponentNeg r γ δ σ =
        (q / a) ^ (charExponentNeg r γ δ σ + 1) - (q / a) ^ (charExponentPos r γ δ σ + 1) := by
      linear_combination -charExponentPos r γ δ σ * hpow1 + charExponentNeg r γ δ σ * hpow2
    rw [hsim, sub_neg]
    exact Real.rpow_lt_rpow_of_exponent_lt h1 (by linarith)
  have hkterm : 0 ≤ k * (charExponentPos r γ δ σ - charExponentNeg r γ δ σ) *
      (q / a) ^ (charExponentPos r γ δ σ + charExponentNeg r γ δ σ) :=
    mul_nonneg (mul_nonneg hk0 (by linarith)) (Real.rpow_pos_of_pos hqa _).le
  rw [← smoothFitPoly_def]
  exact mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos hqa _) (by linarith)

/-- Positivity of `cappedSmoothFitPolyScaled` for sufficiently large `Y > q / a`. -/
theorem exists_gt_cappedSmoothFitPolyScaled_pos {r γ δ σ q a k : ℝ} (ha : 0 < a) (haq : a < q)
    (hσ : 0 < σ) (hreg : 0 < δ ∧ 0 ≤ γ - r + δ ∨ δ = 0 ∧ σ ^ 2 / 2 < γ - r)
    (hk0 : 0 ≤ k) (hk1 : k < 1) :
    ∃ Y : ℝ, q / a < Y ∧ 0 < cappedSmoothFitPolyScaled r γ δ σ q a k Y := by
  obtain ⟨hl1, hl2, _⟩ := standing_exponents hσ hreg
  set l1 := charExponentPos r γ δ σ; set l2 := charExponentNeg r γ δ σ
  let c : ℝ := if l2 = 1 then (1 - k) * (l1 - 1) else (l1 - 1) / 2
  have hc_pos : 0 < c := by
    dsimp only [c]; split_ifs
    · exact mul_pos (sub_pos.mpr hk1) (sub_pos.mpr hl1)
    · exact half_pos (sub_pos.mpr hl1)
  let M : ℝ := (q / a) * l1 + |(q / a) * l2| + 1
  let B : ℝ := if l2 = 1 then 1 else (k * (l1 - l2) / c) ^ (1 / (1 - l2))
  let Y : ℝ := max (max (q / a + 1) (M / c)) (B + 1)
  have hY_gt : q / a < Y := lt_of_lt_of_le (by linarith) ((le_max_left _ _).trans (le_max_left _ _))
  have hY1 : 1 < Y := ((one_lt_div ha).mpr haq).trans hY_gt
  have hY_pos : 0 < Y := zero_lt_one.trans hY1
  have hM : M ≤ c * Y := by
    have hle := (le_max_right (q / a + 1) (M / c)).trans (le_max_left _ (B + 1))
    rw [div_le_iff₀ hc_pos] at hle; linarith
  have hlead : c * Y ^ (l1 + 1 - l2) ≤
      (l1 - 1) * Y ^ (l1 + 1 - l2) - k * (l1 - l2) * Y ^ l1 := by
    by_cases h21 : l2 = 1
    · have hc_eq : c = (1 - k) * (l1 - 1) := ite_eq_left_iff.mpr fun h ↦ absurd h21 h
      have hexp : l1 + 1 - l2 = l1 := by rw [h21]; ring
      rw [hc_eq, hexp, h21]; ring_nf; exact le_rfl
    · have hc_eq : c = (l1 - 1) / 2 := ite_eq_right_iff.mpr fun h ↦ absurd h h21
      have h12 : 0 < 1 - l2 := sub_pos.mpr (lt_of_le_of_ne hl2 h21)
      have hB_le : (k * (l1 - l2) / c) ^ (1 / (1 - l2)) ≤ Y := by
        have hB_eq : B = (k * (l1 - l2) / c) ^ (1 / (1 - l2)) :=
          ite_eq_right_iff.mpr fun h ↦ absurd h h21
        have hle := le_max_right (max (q / a + 1) (M / c)) (B + 1)
        dsimp only [Y]; linarith [hB_eq]
      have hpow : k * (l1 - l2) ≤ c * Y ^ (1 - l2) := by
        rw [← div_le_iff₀' hc_pos]
        have hr := Real.rpow_le_rpow (Real.rpow_nonneg (div_nonneg (mul_nonneg hk0 (by linarith))
          hc_pos.le) _) hB_le h12.le
        rw [← Real.rpow_mul (div_nonneg (mul_nonneg hk0 (by linarith)) hc_pos.le),
          one_div_mul_cancel h12.ne', Real.rpow_one] at hr
        exact hr
      have hsplit : Y ^ (l1 + 1 - l2) = Y ^ l1 * Y ^ (1 - l2) := by
        rw [← Real.rpow_add hY_pos]; congr 1; ring
      have hmul := mul_le_mul_of_nonneg_right hpow (Real.rpow_pos_of_pos hY_pos l1).le
      have hmid : c * Y ^ (l1 + 1 - l2) = (l1 - 1) * Y ^ (l1 + 1 - l2) -
          c * Y ^ (1 - l2) * Y ^ l1 := by
        rw [hc_eq, hsplit]; ring
      linarith
  have hy_split : Y ^ (l1 + 1 - l2) = Y ^ (l1 - l2) * Y := by
    rw [show l1 + 1 - l2 = (l1 - l2) + 1 by ring, Real.rpow_add hY_pos, Real.rpow_one]
  have hterm1 : |(q / a) * l2| + 1 ≤ c * Y ^ (l1 + 1 - l2) - (q / a) * l1 * Y ^ (l1 - l2) := by
    have hfac : c * Y ^ (l1 + 1 - l2) - (q / a) * l1 * Y ^ (l1 - l2) =
        Y ^ (l1 - l2) * (c * Y - (q / a) * l1) := by rw [hy_split]; ring
    rw [hfac]
    calc |(q / a) * l2| + 1 = 1 * (|(q / a) * l2| + 1) := (one_mul _).symm
      _ ≤ Y ^ (l1 - l2) * (c * Y - (q / a) * l1) :=
          mul_le_mul (Real.one_le_rpow hY1.le (by linarith)) (by dsimp only [M] at hM; linarith)
            (by positivity) (Real.rpow_pos_of_pos hY_pos _).le
  have hterm2 : 0 ≤ (1 - l2) * Y := mul_nonneg (sub_nonneg.mpr hl2) hY_pos.le
  refine ⟨Y, hY_gt, ?_⟩
  rw [cappedSmoothFitPolyScaled_eq_of_pos r γ δ σ q a k hY_pos]
  dsimp only [l1, l2]
  linarith [neg_abs_le ((q / a) * l2)]

private lemma capped_convexOn_lt_of_neg_zero {f : ℝ → ℝ} {d y₀ y : ℝ} (hconv : ConvexOn ℝ (Ici d) f)
    (hd : f d < 0) (hy₀ : d < y₀) (hroot : f y₀ = 0) (hdy : d ≤ y) (hyy₀ : y < y₀) : f y < 0 := by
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

private lemma capped_convexOn_pos_of_neg_zero {f : ℝ → ℝ} {d y₀ y : ℝ}
    (hconv : ConvexOn ℝ (Ici d) f)
    (hd : f d < 0) (hy₀ : d < y₀) (hroot : f y₀ = 0) (hy₀y : y₀ < y) : 0 < f y := by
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

/-- Existence and uniqueness of `y* > q / a` solving `cappedSmoothFitPoly ... y* = 0`
(`\label{sovle_b1}`). -/
theorem existsUnique_capped_barrier {r γ δ σ q a k : ℝ} (ha : 0 < a) (haq : a < q)
    (hσ : 0 < σ) (hreg : 0 < δ ∧ 0 ≤ γ - r + δ ∨ δ = 0 ∧ σ ^ 2 / 2 < γ - r)
    (hk0 : 0 ≤ k) (hk1 : k < 1) (hk_bound : k ≤ marginBoundFun r γ δ σ q a (q / a)) :
    ∃! y : ℝ, q / a < y ∧ cappedSmoothFitPoly r γ δ σ q a k y = 0 := by
  have hqa : 0 < q / a := div_pos (ha.trans haq) ha
  have h_neg := cappedSmoothFitPolyScaled_at_div_neg ha haq hσ hreg hk0
  obtain ⟨Y, hY_gt, hY_pos⟩ := exists_gt_cappedSmoothFitPolyScaled_pos ha haq hσ hreg hk0 hk1
  have hcont : ContinuousOn (cappedSmoothFitPolyScaled r γ δ σ q a k) (Icc (q / a) Y) :=
    fun z hz ↦ (hasDerivAt_cappedSmoothFitPolyScaled r γ δ σ q a k
      (hqa.trans_le hz.1)).continuousAt.continuousWithinAt
  obtain ⟨y, hy_mem, hy_zero⟩ := intermediate_value_Icc hY_gt.le hcont ⟨h_neg.le, hY_pos.le⟩
  have hy_gt : q / a < y := lt_of_le_of_ne hy_mem.1 fun h ↦ by rw [← h] at hy_zero; linarith
  have hconv := cappedSmoothFitPolyScaled_convexOn ha haq hσ hreg hk1 hk_bound
  have hpoly_of_scaled : ∀ {z : ℝ}, 0 < z →
      cappedSmoothFitPoly r γ δ σ q a k z =
        z ^ charExponentNeg r γ δ σ * cappedSmoothFitPolyScaled r γ δ σ q a k z := fun hz ↦ by
    rw [cappedSmoothFitPolyScaled_def, ← mul_assoc, ← Real.rpow_add hz, add_neg_cancel,
      Real.rpow_zero, one_mul]
  refine ⟨y, ⟨hy_gt, by rw [hpoly_of_scaled (hqa.trans hy_gt), hy_zero, mul_zero]⟩,
    fun z ⟨hz_gt, hz_root⟩ ↦ ?_⟩
  have hz_scaled : cappedSmoothFitPolyScaled r γ δ σ q a k z = 0 := by
    rw [cappedSmoothFitPolyScaled_def, hz_root, mul_zero]
  by_contra hne
  rcases lt_or_gt_of_ne hne with hzy | hyz
  · exact (capped_convexOn_lt_of_neg_zero hconv h_neg hy_gt hy_zero hz_gt.le hzy).ne hz_scaled
  · exact (capped_convexOn_pos_of_neg_zero hconv h_neg hy_gt hy_zero hyz).ne' hz_scaled

/-- Endogenous capped-margin exercise barrier `b = a * y* > q` solving eq. `sovle_b1`. -/
def cappedOptimalBarrier (r γ δ σ q a k : ℝ) : ℝ :=
  have : Decidable (∃ y : ℝ, q / a < y ∧ cappedSmoothFitPoly r γ δ σ q a k y = 0) :=
    Classical.propDecidable _
  if h : ∃ y : ℝ, q / a < y ∧ cappedSmoothFitPoly r γ δ σ q a k y = 0 then a * h.choose
  else noTermBarrier r γ δ σ q

theorem cappedOptimalBarrier_def (r γ δ σ q a k : ℝ) : cappedOptimalBarrier r γ δ σ q a k =
    have : Decidable (∃ y : ℝ, q / a < y ∧ cappedSmoothFitPoly r γ δ σ q a k y = 0) :=
      Classical.propDecidable _
    if h : ∃ y : ℝ, q / a < y ∧ cappedSmoothFitPoly r γ δ σ q a k y = 0 then a * h.choose
    else noTermBarrier r γ δ σ q := by rfl

/-- Specification of `cappedOptimalBarrier`: `q < b` and `cappedSmoothFitPoly ... (b / a) = 0`. -/
theorem cappedOptimalBarrier_spec {r γ δ σ q a k : ℝ} (ha : 0 < a) (haq : a < q)
    (hσ : 0 < σ) (hreg : 0 < δ ∧ 0 ≤ γ - r + δ ∨ δ = 0 ∧ σ ^ 2 / 2 < γ - r)
    (hk0 : 0 ≤ k) (hk1 : k < 1) (hk_bound : k ≤ marginBoundFun r γ δ σ q a (q / a)) :
    q < cappedOptimalBarrier r γ δ σ q a k ∧
      cappedSmoothFitPoly r γ δ σ q a k (cappedOptimalBarrier r γ δ σ q a k / a) = 0 := by
  have : Decidable (∃ y : ℝ, q / a < y ∧ cappedSmoothFitPoly r γ δ σ q a k y = 0) :=
    Classical.propDecidable _
  obtain ⟨y, ⟨hy_gt, hy_root⟩, _⟩ :=
    existsUnique_capped_barrier ha haq hσ hreg hk0 hk1 hk_bound
  have hex : ∃ z : ℝ, q / a < z ∧ cappedSmoothFitPoly r γ δ σ q a k z = 0 := ⟨y, hy_gt, hy_root⟩
  rw [cappedOptimalBarrier_def, dite_eq_left hex]
  refine ⟨(div_lt_iff₀' ha).mp hex.choose_spec.1, ?_⟩
  rw [mul_div_cancel_left₀ _ ha.ne']
  exact hex.choose_spec.2

/-- Negativity of `cappedSmoothFitPoly` strictly between `q / a` and the smooth-fit root. -/
theorem cappedSmoothFitPoly_neg_of_lt_root {r γ δ σ q a k ystar y : ℝ}
    (ha : 0 < a) (haq : a < q) (hσ : 0 < σ)
    (hreg : 0 < δ ∧ 0 ≤ γ - r + δ ∨ δ = 0 ∧ σ ^ 2 / 2 < γ - r)
    (hk0 : 0 ≤ k) (hk1 : k < 1) (hk_bound : k ≤ marginBoundFun r γ δ σ q a (q / a))
    (hystar : q / a < ystar) (hroot : cappedSmoothFitPoly r γ δ σ q a k ystar = 0)
    (hy_ge : q / a ≤ y) (hy_lt : y < ystar) :
    cappedSmoothFitPoly r γ δ σ q a k y < 0 := by
  have hy_pos : 0 < y := (div_pos (ha.trans haq) ha).trans_le hy_ge
  have hys_zero : cappedSmoothFitPolyScaled r γ δ σ q a k ystar = 0 := by
    rw [cappedSmoothFitPolyScaled_def, hroot, mul_zero]
  have hpoly : cappedSmoothFitPoly r γ δ σ q a k y =
      y ^ charExponentNeg r γ δ σ * cappedSmoothFitPolyScaled r γ δ σ q a k y := by
    rw [cappedSmoothFitPolyScaled_def, ← mul_assoc, ← Real.rpow_add hy_pos, add_neg_cancel,
      Real.rpow_zero, one_mul]
  rw [hpoly]
  exact mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos hy_pos _)
    (capped_convexOn_lt_of_neg_zero (cappedSmoothFitPolyScaled_convexOn ha haq hσ hreg hk1 hk_bound)
      (cappedSmoothFitPolyScaled_at_div_neg ha haq hσ hreg hk0) hystar hys_zero hy_ge hy_lt)

end CappedSmoothFitBarrier

section CappedValueHighOptimality

private lemma mul_rpow_sub_one_cap {u : ℝ} (hu : 0 < u) (e : ℝ) :
    u * u ^ (e - 1) = u ^ e := by
  calc u * u ^ (e - 1) = u ^ (1 : ℝ) * u ^ (e - 1) := by rw [Real.rpow_one]
    _ = u ^ e := by rw [← Real.rpow_add hu, add_sub_cancel]

private lemma deriv_linear_rpow_cap (C₁ C₂ α₁ α₂ : ℝ) {x : ℝ} (hx : 0 < x) :
    deriv (fun y : ℝ ↦ C₁ * y ^ α₁ + C₂ * y ^ α₂) x =
      C₁ * α₁ * x ^ (α₁ - 1) + C₂ * α₂ * x ^ (α₂ - 1) := by
  have h1 : HasDerivAt (fun y : ℝ ↦ C₁ * y ^ α₁) (C₁ * (1 * α₁ * x ^ (α₁ - 1))) x :=
    ((hasDerivAt_id x).rpow_const (Or.inl hx.ne')).const_mul C₁
  have h2 : HasDerivAt (fun y : ℝ ↦ C₂ * y ^ α₂) (C₂ * (1 * α₂ * x ^ (α₂ - 1))) x :=
    ((hasDerivAt_id x).rpow_const (Or.inl hx.ne')).const_mul C₂
  exact (by convert h1.add h2 using 1; ring :
    HasDerivAt (fun y : ℝ ↦ C₁ * y ^ α₁ + C₂ * y ^ α₂)
      (C₁ * α₁ * x ^ (α₁ - 1) + C₂ * α₂ * x ^ (α₂ - 1)) x).deriv

private lemma cappedContinuation_smoothFit_scaled_eq (r γ δ q k : ℝ) {σ a u : ℝ}
    (ha : 0 < a) (hau : a < u) (hσ : 0 < σ) (hΔ : 0 < discriminant r γ δ σ) :
    (u / a) ^ ((charExponentPos r γ δ σ + charExponentNeg r γ δ σ) / 2) *
        (u * normConstC r γ δ σ a u * (deriv (cappedContinuation r γ δ σ q a u k) u - 1)) =
      a * cappedSmoothFitPoly r γ δ σ q a k (u / a) := by
  have hu : 0 < u := ha.trans hau
  have hc_pos : 0 < normConstC r γ δ σ a u := normConstC_pos ha hau hσ hΔ
  set l1 := charExponentPos r γ δ σ; set l2 := charExponentNeg r γ δ σ
  set mu := driftParam r γ δ σ; set d := Real.sqrt (discriminant r γ δ σ)
  set c := normConstC r γ δ σ a u; set y := u / a
  have hy : 0 < y := div_pos hu ha
  let C₁ : ℝ := (u - q) / c * (u ^ (mu / σ) * a ^ (-d / σ)) -
    (k * a / c) * (a ^ (mu / σ) * u ^ (-d / σ))
  let C₂ : ℝ := (k * a / c) * (a ^ (mu / σ) * u ^ (d / σ)) -
    (u - q) / c * (u ^ (mu / σ) * a ^ (d / σ))
  have hfun : cappedContinuation r γ δ σ q a u k = fun z ↦ C₁ * z ^ l1 + C₂ * z ^ l2 := by
    ext z; rw [cappedContinuation_def]; dsimp only [C₁, C₂, mu, d, c, l1, l2]; ring
  have hd : deriv (cappedContinuation r γ δ σ q a u k) u =
      C₁ * l1 * u ^ (l1 - 1) + C₂ * l2 * u ^ (l2 - 1) := by
    rw [hfun]; exact deriv_linear_rpow_cap C₁ C₂ l1 l2 hu
  have rpow_div : ∀ {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (e : ℝ),
      (p₁ / p₂) ^ e = p₁ ^ e * p₂ ^ (-e) := fun {p₁ p₂} hp₁ hp₂ e ↦ by
    rw [Real.div_rpow hp₁.le hp₂.le, Real.rpow_neg hp₂.le, div_eq_mul_inv]
  have hu1 : u ^ (mu / σ) * a ^ (-d / σ) * (u * u ^ (l1 - 1)) = y ^ (d / σ) := by
    rw [mul_rpow_sub_one_cap hu l1, mul_assoc, mul_comm (a ^ (-d / σ)), ← mul_assoc,
      ← Real.rpow_add hu]
    have hexp : mu / σ + l1 = d / σ := by simp only [l1, charExponentPos_def]; ring
    rw [hexp, neg_div, ← rpow_div hu ha]
  have hu2 : u ^ (mu / σ) * a ^ (d / σ) * (u * u ^ (l2 - 1)) = y ^ (-(d / σ)) := by
    rw [mul_rpow_sub_one_cap hu l2, mul_assoc, mul_comm (a ^ (d / σ)), ← mul_assoc,
      ← Real.rpow_add hu]
    have hexp : mu / σ + l2 = -(d / σ) := by simp only [l2, charExponentNeg_def]; ring
    rw [hexp, rpow_div hu ha, neg_neg]
  have ha1 : a ^ (mu / σ) * u ^ (-d / σ) * (u * u ^ (l1 - 1)) = y ^ ((l1 + l2) / 2) := by
    rw [mul_rpow_sub_one_cap hu l1, mul_assoc, ← Real.rpow_add hu]
    have hexp : -d / σ + l1 = -mu / σ := by simp only [l1, charExponentPos_def]; ring
    have hexp2 : (l1 + l2) / 2 = -(mu / σ) := by
      simp only [l1, l2, charExponentPos_def, charExponentNeg_def]; ring
    rw [hexp, hexp2, rpow_div hu ha, neg_neg, mul_comm, show -mu / σ = -(mu / σ) by ring]
  have ha2 : a ^ (mu / σ) * u ^ (d / σ) * (u * u ^ (l2 - 1)) = y ^ ((l1 + l2) / 2) := by
    rw [mul_rpow_sub_one_cap hu l2, mul_assoc, ← Real.rpow_add hu]
    have hexp : d / σ + l2 = -mu / σ := by simp only [l2, charExponentNeg_def]; ring
    have hexp2 : (l1 + l2) / 2 = -(mu / σ) := by
      simp only [l1, l2, charExponentPos_def, charExponentNeg_def]; ring
    rw [hexp, hexp2, rpow_div hu ha, neg_neg, mul_comm, show -mu / σ = -(mu / σ) by ring]
  have hc_y : c = y ^ (d / σ) - y ^ (-(d / σ)) := by
    rw [show c = normConstC r γ δ σ a u from rfl, normConstC_def,
      ← inv_div u a, Real.inv_rpow (div_nonneg hu.le ha.le),
      ← Real.rpow_neg (div_nonneg hu.le ha.le)]
  have hmid : u * c * (deriv (cappedContinuation r γ δ σ q a u k) u - 1) =
      (u - q) * (l1 * y ^ (d / σ) - l2 * y ^ (-(d / σ))) - u * (y ^ (d / σ) - y ^ (-(d / σ))) -
        k * a * (l1 - l2) * y ^ ((l1 + l2) / 2) := by
    have hc0 : c ≠ 0 := hc_pos.ne'
    rw [hd]; dsimp only [C₁, C₂]
    calc u * c * (((u - q) / c * (u ^ (mu / σ) * a ^ (-d / σ)) -
            k * a / c * (a ^ (mu / σ) * u ^ (-d / σ))) * l1 * u ^ (l1 - 1) +
          (k * a / c * (a ^ (mu / σ) * u ^ (d / σ)) -
            (u - q) / c * (u ^ (mu / σ) * a ^ (d / σ))) * l2 * u ^ (l2 - 1) - 1)
        = (u - q) * (l1 * (u ^ (mu / σ) * a ^ (-d / σ) * (u * u ^ (l1 - 1))) -
            l2 * (u ^ (mu / σ) * a ^ (d / σ) * (u * u ^ (l2 - 1)))) - u * c +
            k * a * (l2 * (a ^ (mu / σ) * u ^ (d / σ) * (u * u ^ (l2 - 1))) -
              l1 * (a ^ (mu / σ) * u ^ (-d / σ) * (u * u ^ (l1 - 1)))) := by
          field_simp; ring
      _ = _ := by rw [hu1, hu2, ha1, ha2, hc_y]; ring
  have hm1 : y ^ ((l1 + l2) / 2) * y ^ (d / σ) = y ^ l1 := by
    rw [← Real.rpow_add hy]; congr 1
    simp only [l1, l2, charExponentPos_def, charExponentNeg_def, d]; ring
  have hm2 : y ^ ((l1 + l2) / 2) * y ^ (-(d / σ)) = y ^ l2 := by
    rw [← Real.rpow_add hy]; congr 1
    simp only [l1, l2, charExponentPos_def, charExponentNeg_def, d]; ring
  have hm3 : y ^ ((l1 + l2) / 2) * y ^ ((l1 + l2) / 2) = y ^ (l1 + l2) := by
    rw [← Real.rpow_add hy]; congr 1; ring
  have hy1 : y * y ^ l1 = y ^ (l1 + 1) := by
    calc y * y ^ l1 = y ^ (1 : ℝ) * y ^ l1 := by rw [Real.rpow_one]
      _ = y ^ (l1 + 1) := by rw [← Real.rpow_add hy, add_comm]
  have hy2 : y * y ^ l2 = y ^ (l2 + 1) := by
    calc y * y ^ l2 = y ^ (1 : ℝ) * y ^ l2 := by rw [Real.rpow_one]
      _ = y ^ (l2 + 1) := by rw [← Real.rpow_add hy, add_comm]
  rw [hmid, cappedSmoothFitPoly_def, smoothFitPoly_def]; dsimp only
  have hua : u = a * y := (mul_div_cancel₀ u ha.ne').symm
  calc y ^ ((l1 + l2) / 2) * ((u - q) * (l1 * y ^ (d / σ) - l2 * y ^ (-(d / σ))) -
          u * (y ^ (d / σ) - y ^ (-(d / σ))) - k * a * (l1 - l2) * y ^ ((l1 + l2) / 2))
      = (a * y - q) * (l1 * (y ^ ((l1 + l2) / 2) * y ^ (d / σ)) -
          l2 * (y ^ ((l1 + l2) / 2) * y ^ (-(d / σ)))) -
          a * y * (y ^ ((l1 + l2) / 2) * y ^ (d / σ) - y ^ ((l1 + l2) / 2) * y ^ (-(d / σ))) -
          k * a * (l1 - l2) * (y ^ ((l1 + l2) / 2) * y ^ ((l1 + l2) / 2)) := by
        rw [hua]; ring
    _ = (a * y - q) * (l1 * y ^ l1 - l2 * y ^ l2) - a * y * (y ^ l1 - y ^ l2) -
          k * a * (l1 - l2) * y ^ (l1 + l2) := by rw [hm1, hm2, hm3]
    _ = a * ((l1 - 1) * (y * y ^ l1) - (q / a) * l1 * y ^ l1 +
          (1 - l2) * (y * y ^ l2) + (q / a) * l2 * y ^ l2 -
          k * (l1 - l2) * y ^ (l1 + l2)) := by field_simp [ha.ne']; ring
    _ = a * ((l1 - 1) * y ^ (l1 + 1) - (q / a) * l1 * y ^ l1 +
          (1 - l2) * y ^ (l2 + 1) + (q / a) * l2 * y ^ l2 -
          k * (l1 - l2) * y ^ (l1 + l2)) := by rw [hy1, hy2]

/-- Smooth-fit upper-derivative bound: `cappedSmoothFitPoly ... (u / a) ≤ 0` implies
`deriv (cappedContinuation ... u k) u ≤ 1`. -/
theorem deriv_cappedContinuation_at_u_le_one (r γ δ q k : ℝ) {σ a u : ℝ}
    (ha : 0 < a) (hau : a < u) (hσ : 0 < σ) (hΔ : 0 < discriminant r γ δ σ)
    (hfit : cappedSmoothFitPoly r γ δ σ q a k (u / a) ≤ 0) :
    deriv (cappedContinuation r γ δ σ q a u k) u ≤ 1 := by
  have hu : 0 < u := ha.trans hau
  have hc_pos : 0 < normConstC r γ δ σ a u := normConstC_pos ha hau hσ hΔ
  have hm_pos : 0 < (u / a) ^ ((charExponentPos r γ δ σ + charExponentNeg r γ δ σ) / 2) :=
    Real.rpow_pos_of_pos (div_pos hu ha) _
  have hscaled := cappedContinuation_smoothFit_scaled_eq r γ δ q k ha hau hσ hΔ
  have hnp : (u / a) ^ ((charExponentPos r γ δ σ + charExponentNeg r γ δ σ) / 2) *
      (u * normConstC r γ δ σ a u * (deriv (cappedContinuation r γ δ σ q a u k) u - 1)) ≤ 0 := by
    rw [hscaled]; exact mul_nonpos_of_nonneg_of_nonpos ha.le hfit
  have hnp1 : u * normConstC r γ δ σ a u *
      (deriv (cappedContinuation r γ δ σ q a u k) u - 1) ≤ 0 :=
    nonpos_of_mul_nonpos_right hnp hm_pos
  have hnp2 : deriv (cappedContinuation r γ δ σ q a u k) u - 1 ≤ 0 :=
    nonpos_of_mul_nonpos_right hnp1 (mul_pos hu hc_pos)
  linarith

/-- Nonnegativity of `cappedContinuation` on `[a, u]` when `0 < a < u`, `q ≤ u`, and `0 ≤ k`. -/
theorem cappedContinuation_nonneg_of_mem_Icc {r γ δ σ q a u k y : ℝ}
    (ha : 0 < a) (hau : a < u) (hqu : q ≤ u) (hσ : 0 < σ) (hΔ : 0 < discriminant r γ δ σ)
    (hk0 : 0 ≤ k) (hay : a ≤ y) (hyu : y ≤ u) :
    0 ≤ cappedContinuation r γ δ σ q a u k y := by
  have hu : 0 < u := ha.trans hau
  have hy : 0 < y := ha.trans_le hay
  have hc : 0 < normConstC r γ δ σ a u := normConstC_pos ha hau hσ hΔ
  set mu := driftParam r γ δ σ; set d := Real.sqrt (discriminant r γ δ σ)
  set l1 := charExponentPos r γ δ σ; set l2 := charExponentNeg r γ δ σ
  have hdiff : l1 - l2 = 2 * d / σ := charExponentPos_sub_charExponentNeg r γ δ hσ.ne'
  have hd2 : 0 ≤ 2 * d / σ := div_nonneg (mul_nonneg two_pos.le (Real.sqrt_nonneg _)) hσ.le
  have ht1 : a ^ (mu / σ) * u ^ (-d / σ) * y ^ l1 ≤ a ^ (mu / σ) * u ^ (d / σ) * y ^ l2 := by
    rw [mul_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_pos_of_pos ha _).le
    have hpow : y ^ (l1 - l2) ≤ u ^ (2 * d / σ) := by
      rw [hdiff]; exact Real.rpow_le_rpow hy.le hyu hd2
    calc u ^ (-d / σ) * y ^ l1
        = u ^ (-d / σ) * y ^ l2 * y ^ (l1 - l2) := by
          rw [mul_assoc, ← Real.rpow_add hy, add_sub_cancel]
      _ ≤ u ^ (-d / σ) * y ^ l2 * u ^ (2 * d / σ) :=
          mul_le_mul_of_nonneg_left hpow
            (mul_nonneg (Real.rpow_pos_of_pos hu _).le (Real.rpow_pos_of_pos hy _).le)
      _ = (u ^ (-d / σ) * u ^ (2 * d / σ)) * y ^ l2 := by ring
      _ = u ^ (d / σ) * y ^ l2 := by
          rw [← Real.rpow_add hu]; congr 2; ring
  have ht2 : u ^ (mu / σ) * a ^ (d / σ) * y ^ l2 ≤ u ^ (mu / σ) * a ^ (-d / σ) * y ^ l1 := by
    rw [mul_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_pos_of_pos hu _).le
    have hpow : a ^ (2 * d / σ) ≤ y ^ (l1 - l2) := by
      rw [hdiff]; exact Real.rpow_le_rpow ha.le hay hd2
    calc a ^ (d / σ) * y ^ l2
        = (a ^ (-d / σ) * a ^ (2 * d / σ)) * y ^ l2 := by
          rw [← Real.rpow_add ha]; congr 2; ring
      _ ≤ (a ^ (-d / σ) * y ^ (l1 - l2)) * y ^ l2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow
            (Real.rpow_pos_of_pos ha _).le) (Real.rpow_pos_of_pos hy _).le
      _ = a ^ (-d / σ) * (y ^ (l1 - l2) * y ^ l2) := by ring
      _ = a ^ (-d / σ) * y ^ l1 := by rw [← Real.rpow_add hy, sub_add_cancel]
  rw [cappedContinuation_def]; dsimp only
  exact add_nonneg
    (mul_nonneg (div_nonneg (mul_nonneg hk0 ha.le) hc.le) (sub_nonneg.mpr ht1))
    (mul_nonneg (div_nonneg (sub_nonneg.mpr hqu) hc.le) (sub_nonneg.mpr ht2))

/-- Under `k * a * (u / a) ^ λ₂ ≤ u - q`, the left derivative of `cappedContinuation` at `u`
satisfies `λ₂ * (u - q) / u ≤ deriv (cappedContinuation ... u k) u`. -/
theorem cappedContinuation_kink_le_of_margin_cond {r γ δ σ q a u k : ℝ}
    (ha : 0 < a) (hau : a < u) (hσ : 0 < σ) (hΔ : 0 < discriminant r γ δ σ)
    (hno_dom : k * a * (u / a) ^ charExponentNeg r γ δ σ ≤ u - q) :
    charExponentNeg r γ δ σ * (u - q) / u ≤ deriv (cappedContinuation r γ δ σ q a u k) u := by
  have hu : 0 < u := ha.trans hau
  have hc_pos : 0 < normConstC r γ δ σ a u := normConstC_pos ha hau hσ hΔ
  set l1 := charExponentPos r γ δ σ; set l2 := charExponentNeg r γ δ σ
  set mu := driftParam r γ δ σ; set d := Real.sqrt (discriminant r γ δ σ)
  set c := normConstC r γ δ σ a u
  let C₁ : ℝ := (u - q) / c * (u ^ (mu / σ) * a ^ (-d / σ)) -
    (k * a / c) * (a ^ (mu / σ) * u ^ (-d / σ))
  let C₂ : ℝ := (k * a / c) * (a ^ (mu / σ) * u ^ (d / σ)) -
    (u - q) / c * (u ^ (mu / σ) * a ^ (d / σ))
  have hfun : cappedContinuation r γ δ σ q a u k = fun z ↦ C₁ * z ^ l1 + C₂ * z ^ l2 := by
    ext z; rw [cappedContinuation_def]; dsimp only [C₁, C₂, mu, d, c, l1, l2]; ring
  have hd : deriv (cappedContinuation r γ δ σ q a u k) u =
      C₁ * l1 * u ^ (l1 - 1) + C₂ * l2 * u ^ (l2 - 1) := by
    rw [hfun]; exact deriv_linear_rpow_cap C₁ C₂ l1 l2 hu
  have hu_val : C₁ * u ^ l1 + C₂ * u ^ l2 = u - q := by
    rw [← congrFun hfun u]; exact cappedContinuation_at_u r γ δ q k ha hau hσ hΔ
  have hu1 : u * u ^ (l1 - 1) = u ^ l1 := mul_rpow_sub_one_cap hu l1
  have hu2 : u * u ^ (l2 - 1) = u ^ l2 := mul_rpow_sub_one_cap hu l2
  have hdiff_eq : deriv (cappedContinuation r γ δ σ q a u k) u - l2 * (u - q) / u =
      C₁ * (l1 - l2) * u ^ (l1 - 1) := by
    rw [hd, ← hu_val]
    have hmul : u * (C₁ * l1 * u ^ (l1 - 1) + C₂ * l2 * u ^ (l2 - 1) -
        l2 * (C₁ * u ^ l1 + C₂ * u ^ l2) / u) = u * (C₁ * (l1 - l2) * u ^ (l1 - 1)) := by
      field_simp [hu.ne']
      linear_combination C₁ * l1 * hu1 + C₂ * l2 * hu2 - C₁ * (l1 - l2) * hu1
    exact mul_left_cancel₀ hu.ne' hmul
  have hC1 : 0 ≤ C₁ := by
    have hfac : u ^ (mu / σ) * a ^ (-d / σ) =
        (a ^ (mu / σ) * u ^ (-d / σ)) * (u / a) ^ (-l2) := by
      have hexp : -l2 = (mu + d) / σ := by simp only [l2, charExponentNeg_def]; ring
      have h_inv : (a ^ (mu / σ) * a ^ (d / σ))⁻¹ = a ^ (-mu / σ) * a ^ (-d / σ) := by
        rw [mul_inv, ← Real.rpow_neg ha.le, ← Real.rpow_neg ha.le, neg_div, neg_div]
      rw [hexp, Real.div_rpow hu.le ha.le, show (mu + d) / σ = mu / σ + d / σ by ring,
        Real.rpow_add hu, Real.rpow_add ha, div_eq_mul_inv (u ^ (mu / σ) * u ^ (d / σ)), h_inv]
      have h1 : u ^ (-d / σ) * u ^ (d / σ) = 1 := by
        rw [← Real.rpow_add hu, neg_div, neg_add_cancel, Real.rpow_zero]
      have h2 : a ^ (-mu / σ) * a ^ (mu / σ) = 1 := by
        rw [← Real.rpow_add ha, neg_div, neg_add_cancel, Real.rpow_zero]
      calc u ^ (mu / σ) * a ^ (-d / σ)
          = u ^ (mu / σ) * a ^ (-d / σ) * (a ^ (-mu / σ) * a ^ (mu / σ)) := by rw [h2, mul_one]
        _ = (a ^ (mu / σ) * (u ^ (-d / σ) * u ^ (d / σ))) * u ^ (mu / σ) *
              (a ^ (-mu / σ) * a ^ (-d / σ)) := by rw [h1, mul_one]; ring
        _ = a ^ (mu / σ) * u ^ (-d / σ) *
              (u ^ (mu / σ) * u ^ (d / σ) * (a ^ (-mu / σ) * a ^ (-d / σ))) := by ring
    have hC1_eq : C₁ = (a ^ (mu / σ) * u ^ (-d / σ) / c) *
        ((u - q) * (u / a) ^ (-l2) - k * a) := by
      dsimp only [C₁]; rw [hfac]; ring
    have hpow_pos : 0 < (u / a) ^ (-l2) := Real.rpow_pos_of_pos (div_pos hu ha) _
    have hineq : k * a ≤ (u - q) * (u / a) ^ (-l2) := by
      calc k * a = (k * a * (u / a) ^ l2) * (u / a) ^ (-l2) := by
            rw [mul_assoc, ← Real.rpow_add (div_pos hu ha), add_neg_cancel, Real.rpow_zero, mul_one]
        _ ≤ (u - q) * (u / a) ^ (-l2) := mul_le_mul_of_nonneg_right hno_dom hpow_pos.le
    rw [hC1_eq]
    exact mul_nonneg (div_nonneg (mul_nonneg (Real.rpow_pos_of_pos ha _).le
      (Real.rpow_pos_of_pos hu _).le) hc_pos.le) (sub_nonneg.mpr hineq)
  have hl_diff : 0 < l1 - l2 := by
    rw [show l1 - l2 = 2 * d / σ from charExponentPos_sub_charExponentNeg r γ δ hσ.ne']
    exact div_pos (mul_pos two_pos (Real.sqrt_pos.mpr hΔ)) hσ
  have hrhs : 0 ≤ C₁ * (l1 - l2) * u ^ (l1 - 1) :=
    mul_nonneg (mul_nonneg hC1 hl_diff.le) (Real.rpow_pos_of_pos hu _).le
  linarith [hdiff_eq]

private lemma sub_lt_linear_rpow_of_pos_C1 {a q u l1 l2 C₁ C₂ y : ℝ}
    (ha : 0 < a) (hau : a < u) (hl1 : 1 < l1)
    (hC1 : 0 < C₁)
    (hfa : a - q < C₁ * a ^ l1 + C₂ * a ^ l2)
    (hfu : C₁ * u ^ l1 + C₂ * u ^ l2 = u - q)
    (hdu : C₁ * l1 * u ^ (l1 - 1) + C₂ * l2 * u ^ (l2 - 1) ≤ 1)
    (hay : a ≤ y) (hyu : y < u) (hl12 : 0 < l1 - l2) :
    y - q < C₁ * y ^ l1 + C₂ * y ^ l2 := by
  let φ : ℝ → ℝ := fun z ↦ C₁ * z ^ l1 + C₂ * z ^ l2 - (z - q)
  let φ' : ℝ → ℝ := fun z ↦ C₁ * l1 * z ^ (l1 - 1) + C₂ * l2 * z ^ (l2 - 1) - 1
  let A : ℝ := C₁ * l1 * (l1 - 1)
  let B : ℝ := C₂ * l2 * (l2 - 1)
  let φ'' : ℝ → ℝ := fun z ↦ z ^ (l2 - 2) * (A * z ^ (l1 - l2) + B)
  have hA_pos : 0 < A := mul_pos (mul_pos hC1 (zero_lt_one.trans hl1)) (sub_pos.mpr hl1)
  have hφ_d1 : ∀ {z : ℝ}, 0 < z → HasDerivAt φ (φ' z) z := fun {z} hz ↦ by
    have h1 := ((hasDerivAt_id z).rpow_const (p := l1) (Or.inl hz.ne')).const_mul C₁
    have h2 := ((hasDerivAt_id z).rpow_const (p := l2) (Or.inl hz.ne')).const_mul C₂
    have h3 := (hasDerivAt_id z).sub_const q
    exact (((h1.add h2).sub h3).congr_deriv (by simp only [id_eq]; dsimp only [φ']; ring) :
      HasDerivAt (fun w ↦ C₁ * w ^ l1 + C₂ * w ^ l2 - (w - q)) (φ' z) z)
  have hφ_d2 : ∀ {z : ℝ}, 0 < z → HasDerivAt φ' (φ'' z) z := fun {z} hz ↦ by
    have h1 := ((hasDerivAt_id z).rpow_const (p := l1 - 1) (Or.inl hz.ne')).const_mul (C₁ * l1)
    have h2 := ((hasDerivAt_id z).rpow_const (p := l2 - 1) (Or.inl hz.ne')).const_mul (C₂ * l2)
    have hd : HasDerivAt (fun w ↦ C₁ * l1 * w ^ (l1 - 1) + C₂ * l2 * w ^ (l2 - 1) - 1)
        (φ'' z) z := by
      refine ((h1.add h2).sub_const 1).congr_deriv ?_
      dsimp only [φ'', A, B]
      have hpow : z ^ (l2 - 2) * z ^ (l1 - l2) = z ^ (l1 - 1 - 1) := by
        rw [← Real.rpow_add hz]; congr 1; ring
      have hpow' : z ^ (l2 - 2) * (C₁ * l1 * (l1 - 1) * z ^ (l1 - l2)) =
          C₁ * l1 * (l1 - 1) * z ^ (l1 - 1 - 1) := by
        rw [← hpow]; ring
      simp only [id_eq]
      rw [show l2 - 1 - 1 = l2 - 2 by ring, mul_add, hpow']
      ring
    exact hd
  have hφ_cont : ∀ {p r : ℝ}, 0 < p → ContinuousOn φ (Icc p r) := fun {p r} hp _ hz ↦
    (hφ_d1 (hp.trans_le hz.1)).continuousAt.continuousWithinAt
  have hφ'_cont : ∀ {p r : ℝ}, 0 < p → ContinuousOn φ' (Icc p r) := fun {p r} hp _ hz ↦
    (hφ_d2 (hp.trans_le hz.1)).continuousAt.continuousWithinAt
  have hconv_pos_case : ∀ {p : ℝ}, 0 < p → p < u →
      (∀ z ∈ Ioo p u, 0 < φ'' z) → ∀ z ∈ Ico p u, 0 < φ z := fun {p} hp hpu hpos z hz ↦ by
    have hmono : StrictMonoOn φ' (Icc p u) :=
      strictMonoOn_of_deriv_pos (convex_Icc p u) (hφ'_cont hp) fun w hw ↦ by
        rw [interior_Icc] at hw
        rw [(hφ_d2 (hp.trans hw.1)).deriv]; exact hpos w hw
    have hanti : StrictAntiOn φ (Icc p u) :=
      strictAntiOn_of_deriv_neg (convex_Icc p u) (hφ_cont hp) fun w hw ↦ by
        rw [interior_Icc] at hw
        rw [(hφ_d1 (hp.trans hw.1)).deriv]
        have hlt := hmono (mem_Icc.mpr ⟨hw.1.le, hw.2.le⟩) (mem_Icc.mpr ⟨hpu.le, le_rfl⟩) hw.2
        have hφu : φ' u ≤ 0 := by dsimp only [φ']; linarith
        exact hlt.trans_le hφu
    have hφu0 : φ u = 0 := by dsimp only [φ]; linarith
    rw [← hφu0]
    exact hanti (mem_Icc.mpr ⟨hz.1, hz.2.le⟩) (mem_Icc.mpr ⟨hpu.le, le_rfl⟩) hz.2
  have hconc_case : ∀ {p r : ℝ}, 0 < p → p < r → 0 < φ p → 0 ≤ φ r →
      (∀ z ∈ Ioo p r, φ'' z ≤ 0) → ∀ z ∈ Ico p r, 0 < φ z := fun {p r} hp hpr hfp hfr hneg z hz ↦ by
    have hconv : ConvexOn ℝ (Icc p r) (fun w ↦ -φ w) :=
      convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc p r)
        (hφ_cont hp).neg
        (fun w hw ↦ by
          rw [interior_Icc] at hw
          exact (hφ_d1 (hp.trans hw.1)).neg.hasDerivWithinAt)
        (fun w hw ↦ by
          rw [interior_Icc] at hw
          exact (hφ_d2 (hp.trans hw.1)).neg.hasDerivWithinAt)
        fun w hw ↦ by rw [interior_Icc] at hw; exact neg_nonneg.mpr (hneg w hw)
    have hne : r - p ≠ 0 := (sub_pos.mpr hpr).ne'
    let t₁ : ℝ := (r - z) / (r - p)
    let t₂ : ℝ := (z - p) / (r - p)
    have ht1 : 0 < t₁ := div_pos (sub_pos.mpr hz.2) (sub_pos.mpr hpr)
    have ht2 : 0 ≤ t₂ := div_nonneg (sub_nonneg.mpr hz.1) (sub_pos.mpr hpr).le
    have hsum : t₁ + t₂ = 1 := by dsimp [t₁, t₂]; rw [← add_div, sub_add_sub_cancel, div_self hne]
    have hpt : t₁ * p + t₂ * r = z := by
      dsimp [t₁, t₂]; rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hne]; ring
    have hineq := hconv.2 (mem_Icc.mpr ⟨le_rfl, hpr.le⟩) (mem_Icc.mpr ⟨hpr.le, le_rfl⟩)
      ht1.le ht2 hsum
    simp only [smul_eq_mul, hpt] at hineq
    have hpos_comb : 0 < t₁ * φ p + t₂ * φ r :=
      add_pos_of_pos_of_nonneg (mul_pos ht1 hfp) (mul_nonneg ht2 hfr)
    linarith
  have hfa_pos : 0 < φ a := by dsimp only [φ]; linarith
  have hfu0 : 0 ≤ φ u := by dsimp only [φ]; linarith
  suffices hpos : 0 < φ y by dsimp only [φ] at hpos; linarith
  by_cases h1 : 0 ≤ A * a ^ (l1 - l2) + B
  · refine hconv_pos_case ha hau (fun z hz ↦ ?_) y ⟨hay, hyu⟩
    have hpow : a ^ (l1 - l2) < z ^ (l1 - l2) :=
      Real.rpow_lt_rpow ha.le hz.1 hl12
    have hlin : 0 < A * z ^ (l1 - l2) + B := by nlinarith
    exact mul_pos (Real.rpow_pos_of_pos (ha.trans hz.1) _) hlin
  · push Not at h1
    by_cases h2 : A * u ^ (l1 - l2) + B ≤ 0
    · refine hconc_case ha hau hfa_pos hfu0 (fun z hz ↦ ?_) y ⟨hay, hyu⟩
      have hpow : z ^ (l1 - l2) < u ^ (l1 - l2) :=
        Real.rpow_lt_rpow (ha.trans hz.1).le hz.2 hl12
      have hlin : A * z ^ (l1 - l2) + B ≤ 0 := by nlinarith
      exact mul_nonpos_of_nonneg_of_nonpos (Real.rpow_pos_of_pos (ha.trans hz.1) _).le hlin
    · push Not at h2
      have hB_neg : B < 0 := by
        have := Real.rpow_pos_of_pos ha (l1 - l2); nlinarith
      have hratio_pos : 0 < -B / A := div_pos (neg_pos.mpr hB_neg) hA_pos
      let x₀ : ℝ := (-B / A) ^ (1 / (l1 - l2))
      have hx₀_pos : 0 < x₀ := Real.rpow_pos_of_pos hratio_pos _
      have hx₀_pow : x₀ ^ (l1 - l2) = -B / A := by
        dsimp only [x₀]
        rw [← Real.rpow_mul hratio_pos.le, one_div_mul_cancel hl12.ne', Real.rpow_one]
      have hax₀ : a < x₀ := by
        have hlt : a ^ (l1 - l2) < -B / A := by rw [lt_div_iff₀ hA_pos]; linarith
        calc a = (a ^ (l1 - l2)) ^ (1 / (l1 - l2)) := by
              rw [← Real.rpow_mul ha.le, mul_one_div_cancel hl12.ne', Real.rpow_one]
          _ < (-B / A) ^ (1 / (l1 - l2)) :=
              Real.rpow_lt_rpow (Real.rpow_pos_of_pos ha _).le hlt (one_div_pos.mpr hl12)
      have hx₀u : x₀ < u := by
        have hlt : -B / A < u ^ (l1 - l2) := by rw [div_lt_iff₀ hA_pos]; linarith
        calc x₀ = (-B / A) ^ (1 / (l1 - l2)) := rfl
          _ < (u ^ (l1 - l2)) ^ (1 / (l1 - l2)) :=
              Real.rpow_lt_rpow hratio_pos.le hlt (one_div_pos.mpr hl12)
          _ = u := by
              rw [← Real.rpow_mul (ha.trans hau).le, mul_one_div_cancel hl12.ne', Real.rpow_one]
      have hpos_right : ∀ z ∈ Ico x₀ u, 0 < φ z :=
        hconv_pos_case hx₀_pos hx₀u fun z hz ↦ by
          have hpow : x₀ ^ (l1 - l2) < z ^ (l1 - l2) :=
            Real.rpow_lt_rpow hx₀_pos.le hz.1 hl12
          have hAx₀ : A * x₀ ^ (l1 - l2) + B = 0 := by rw [hx₀_pow]; field_simp [hA_pos.ne']; ring
          have hlin : 0 < A * z ^ (l1 - l2) + B := by nlinarith
          exact mul_pos (Real.rpow_pos_of_pos (hx₀_pos.trans hz.1) _) hlin
      rcases lt_or_ge y x₀ with hyx₀ | hx₀y
      · exact hconc_case ha hax₀ hfa_pos (hpos_right x₀ ⟨le_rfl, hx₀u⟩).le (fun z hz ↦ by
          have hpow : z ^ (l1 - l2) < x₀ ^ (l1 - l2) :=
            Real.rpow_lt_rpow (ha.trans hz.1).le hz.2 hl12
          have hAx₀ : A * x₀ ^ (l1 - l2) + B = 0 := by rw [hx₀_pow]; field_simp [hA_pos.ne']; ring
          have hlin : A * z ^ (l1 - l2) + B ≤ 0 := by nlinarith
          exact mul_nonpos_of_nonneg_of_nonpos (Real.rpow_pos_of_pos (ha.trans hz.1) _).le hlin)
          y ⟨hay, hyx₀⟩
      · exact hpos_right y ⟨hx₀y, hyu⟩

/-- Payoff domination `y - q < cappedContinuation r γ δ σ q a u k y` on `[a, u)` whenever
`cappedSmoothFitPoly r γ δ σ q a k (u / a) ≤ 0`. -/
theorem sub_lt_cappedContinuation_of_smoothFit_nonpos
    {r γ δ σ q a u k y : ℝ} (ha : 0 < a) (haq : a < q) (hqu : q < u) (hσ : 0 < σ)
    (hreg : 0 < δ ∧ 0 ≤ γ - r + δ ∨ δ = 0 ∧ σ ^ 2 / 2 < γ - r) (hk0 : 0 ≤ k)
    (hfit : cappedSmoothFitPoly r γ δ σ q a k (u / a) ≤ 0) (hay : a ≤ y) (hyu : y < u) :
    y - q < cappedContinuation r γ δ σ q a u k y := by
  obtain ⟨hl1, hl2, _⟩ := standing_exponents hσ hreg
  have hΔ : 0 < discriminant r γ δ σ := discriminant_pos hσ hreg
  have hau : a < u := haq.trans hqu
  have hu : 0 < u := ha.trans hau
  have hy : 0 < y := ha.trans_le hay
  set l1 := charExponentPos r γ δ σ; set l2 := charExponentNeg r γ δ σ
  set mu := driftParam r γ δ σ; set d := Real.sqrt (discriminant r γ δ σ)
  set c := normConstC r γ δ σ a u
  have hc_pos : 0 < c := normConstC_pos ha hau hσ hΔ
  have hden_pos : 0 < (l1 - l2) * (u / a) ^ (l1 + l2) :=
    mul_pos (by linarith) (Real.rpow_pos_of_pos (div_pos hu ha) _)
  let k₀ : ℝ := max 0 (smoothFitPoly r γ δ σ q a (u / a) / ((l1 - l2) * (u / a) ^ (l1 + l2)))
  have hk₀_nn : 0 ≤ k₀ := le_max_left _ _
  have hk₀_le : k₀ ≤ k := by
    refine max_le hk0 ((div_le_iff₀ hden_pos).mpr ?_)
    have hfit' := hfit
    rw [cappedSmoothFitPoly_def] at hfit'; dsimp only at hfit'
    linarith
  have hcc_mono : cappedContinuation r γ δ σ q a u k₀ y ≤ cappedContinuation r γ δ σ q a u k y := by
    have hdiff : l1 - l2 = 2 * d / σ := charExponentPos_sub_charExponentNeg r γ δ hσ.ne'
    have hd2 : 0 ≤ 2 * d / σ := div_nonneg (mul_nonneg two_pos.le (Real.sqrt_nonneg _)) hσ.le
    have ht1 : a ^ (mu / σ) * u ^ (-d / σ) * y ^ l1 ≤ a ^ (mu / σ) * u ^ (d / σ) * y ^ l2 := by
      rw [mul_assoc, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_pos_of_pos ha _).le
      have hpow : y ^ (l1 - l2) ≤ u ^ (2 * d / σ) := by
        rw [hdiff]; exact Real.rpow_le_rpow hy.le hyu.le hd2
      calc u ^ (-d / σ) * y ^ l1
          = u ^ (-d / σ) * y ^ l2 * y ^ (l1 - l2) := by
            rw [mul_assoc, ← Real.rpow_add hy, add_sub_cancel]
        _ ≤ u ^ (-d / σ) * y ^ l2 * u ^ (2 * d / σ) :=
            mul_le_mul_of_nonneg_left hpow
              (mul_nonneg (Real.rpow_pos_of_pos hu _).le (Real.rpow_pos_of_pos hy _).le)
        _ = (u ^ (-d / σ) * u ^ (2 * d / σ)) * y ^ l2 := by ring
        _ = u ^ (d / σ) * y ^ l2 := by
            rw [← Real.rpow_add hu]; congr 2; ring
    have hcoef_nn : 0 ≤ ((k - k₀) * a / c) *
        (a ^ (mu / σ) * u ^ (d / σ) * y ^ l2 - a ^ (mu / σ) * u ^ (-d / σ) * y ^ l1) :=
      mul_nonneg (div_nonneg (mul_nonneg (sub_nonneg.mpr hk₀_le) ha.le) hc_pos.le)
        (sub_nonneg.mpr ht1)
    rw [cappedContinuation_def, cappedContinuation_def]
    have hsub : k * a / c - k₀ * a / c = (k - k₀) * a / c := by ring
    change k₀ * a / c * (a ^ (mu / σ) * u ^ (d / σ) * y ^ l2 -
        a ^ (mu / σ) * u ^ (-d / σ) * y ^ l1) +
      (u - q) / c * (u ^ (mu / σ) * a ^ (-d / σ) * y ^ l1 -
        u ^ (mu / σ) * a ^ (d / σ) * y ^ l2) ≤
      k * a / c * (a ^ (mu / σ) * u ^ (d / σ) * y ^ l2 -
        a ^ (mu / σ) * u ^ (-d / σ) * y ^ l1) +
      (u - q) / c * (u ^ (mu / σ) * a ^ (-d / σ) * y ^ l1 -
        u ^ (mu / σ) * a ^ (d / σ) * y ^ l2)
    nlinarith
  have hfit₀ : cappedSmoothFitPoly r γ δ σ q a k₀ (u / a) ≤ 0 := by
    rw [cappedSmoothFitPoly_def]; dsimp only
    rcases le_or_gt (smoothFitPoly r γ δ σ q a (u / a)) 0 with hs_le | hs_pos
    · have hk₀0 : k₀ = 0 := max_eq_left (div_nonpos_of_nonpos_of_nonneg hs_le hden_pos.le)
      rw [hk₀0]; linarith
    · have hk₀_eq : k₀ = smoothFitPoly r γ δ σ q a (u / a) / ((l1 - l2) * (u / a) ^ (l1 + l2)) :=
        max_eq_right (div_pos hs_pos hden_pos).le
      rw [hk₀_eq, mul_assoc, div_mul_cancel₀ _ hden_pos.ne', sub_self]
  let C₁ : ℝ := (u - q) / c * (u ^ (mu / σ) * a ^ (-d / σ)) -
    (k₀ * a / c) * (a ^ (mu / σ) * u ^ (-d / σ))
  let C₂ : ℝ := (k₀ * a / c) * (a ^ (mu / σ) * u ^ (d / σ)) -
    (u - q) / c * (u ^ (mu / σ) * a ^ (d / σ))
  have hfun : cappedContinuation r γ δ σ q a u k₀ = fun z ↦ C₁ * z ^ l1 + C₂ * z ^ l2 := by
    ext z; rw [cappedContinuation_def]; dsimp only [C₁, C₂, mu, d, c, l1, l2]; ring
  have hfa : a - q < C₁ * a ^ l1 + C₂ * a ^ l2 := by
    rw [← congrFun hfun a, cappedContinuation_at_a r γ δ q k₀ ha hau hσ hΔ]
    nlinarith
  have hfu : C₁ * u ^ l1 + C₂ * u ^ l2 = u - q := by
    rw [← congrFun hfun u]; exact cappedContinuation_at_u r γ δ q k₀ ha hau hσ hΔ
  have hdu : C₁ * l1 * u ^ (l1 - 1) + C₂ * l2 * u ^ (l2 - 1) ≤ 1 := by
    have hd_eq : deriv (cappedContinuation r γ δ σ q a u k₀) u =
        C₁ * l1 * u ^ (l1 - 1) + C₂ * l2 * u ^ (l2 - 1) := by
      rw [hfun]; exact deriv_linear_rpow_cap C₁ C₂ l1 l2 hu
    rw [← hd_eq]
    exact deriv_cappedContinuation_at_u_le_one r γ δ q k₀ ha hau hσ hΔ hfit₀
  have hC1_pos : 0 < C₁ := by
    rcases le_or_gt (smoothFitPoly r γ δ σ q a (u / a)) 0 with hs_le | hs_pos
    · have hk₀0 : k₀ = 0 := max_eq_left (div_nonpos_of_nonpos_of_nonneg hs_le hden_pos.le)
      dsimp only [C₁]
      rw [hk₀0, zero_mul, zero_div, zero_mul, sub_zero]
      exact mul_pos (div_pos (sub_pos.mpr hqu) hc_pos)
        (mul_pos (Real.rpow_pos_of_pos hu _) (Real.rpow_pos_of_pos ha _))
    · have hk₀_eq : k₀ = smoothFitPoly r γ δ σ q a (u / a) / ((l1 - l2) * (u / a) ^ (l1 + l2)) :=
        max_eq_right (div_pos hs_pos hden_pos).le
      have hfit_eq : cappedSmoothFitPoly r γ δ σ q a k₀ (u / a) = 0 := by
        rw [cappedSmoothFitPoly_def]; dsimp only
        rw [hk₀_eq, mul_assoc, div_mul_cancel₀ _ hden_pos.ne', sub_self]
      have hd1 : deriv (cappedContinuation r γ δ σ q a u k₀) u = 1 :=
        (deriv_cappedContinuation_at_b_eq_one_iff r γ δ q k₀ ha hau hσ hΔ).mpr hfit_eq
      have hd1' : C₁ * l1 * u ^ (l1 - 1) + C₂ * l2 * u ^ (l2 - 1) = 1 := by
        have hd_eq : deriv (cappedContinuation r γ δ σ q a u k₀) u =
            C₁ * l1 * u ^ (l1 - 1) + C₂ * l2 * u ^ (l2 - 1) := by
          rw [hfun]; exact deriv_linear_rpow_cap C₁ C₂ l1 l2 hu
        linarith
      have h1 : u ^ l1 = u * u ^ (l1 - 1) := (mul_rpow_sub_one_cap hu l1).symm
      have h2 : u ^ l2 = u * u ^ (l2 - 1) := (mul_rpow_sub_one_cap hu l2).symm
      have hC1_eq : C₁ * (l1 - l2) * u ^ l1 = (1 - l2) * u + l2 * q := by
        linear_combination u * hd1' - l2 * hfu + C₁ * l1 * h1 + C₂ * l2 * h2
      have hrhs_pos : 0 < (1 - l2) * u + l2 * q := by
        by_cases hl2_nn : 0 ≤ l2
        · nlinarith [mul_nonneg (sub_nonneg.mpr hl2) hu.le, mul_nonneg hl2_nn (ha.trans haq).le]
        · push Not at hl2_nn
          have : (1 - l2) * u + l2 * q = (1 - l2) * (u - q) + q := by ring
          nlinarith
      have hprod : 0 < C₁ * ((l1 - l2) * u ^ l1) := by linarith
      exact (mul_pos_iff_of_pos_right
        (mul_pos (by linarith) (Real.rpow_pos_of_pos hu _))).mp hprod
  have hlt := sub_lt_linear_rpow_of_pos_C1 ha hau hl1 hC1_pos hfa hfu hdu hay hyu (by linarith)
  have hval : C₁ * y ^ l1 + C₂ * y ^ l2 = cappedContinuation r γ δ σ q a u k₀ y :=
    (congrFun hfun y).symm
  linarith

end CappedValueHighOptimality

end Papers.arxiv_1005_1357
