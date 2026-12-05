module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pulkit Grover, Aaron B. Wagner, Anant
   Sahai, "Information embedding meets distributed control", arXiv:1003.0520 (v1),
   https://arxiv.org/abs/1003.0520, DOI: https://doi.org/10.1109/ITWKSPS.2010.5503206. Public
   domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1003_0520.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.IntermediateValue

/-!
# Analytical Properties of Information-Embedding and Witsenhausen Bounds

This module establishes the analytical properties of the converse lower bounds, prior
Grover–Sahai bound, and linear-plus-dirty-paper-coding achievable rate and distortion formulas
defined in `Papers.«arxiv-1003.0520».Defs`, formalized under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-1003.0520».corrLowerBound_le_corrUpperBound`,
  `Papers.«arxiv-1003.0520».bddAbove_lowerBoundTerm_image`,
  `Papers.«arxiv-1003.0520».lowerBoundTerm_le_lowerBoundAtCorr`,
  `Papers.«arxiv-1003.0520».lowerBoundAtCorr_nonneg`,
  `Papers.«arxiv-1003.0520».theorem1LowerBound_nonneg`,
  `Papers.«arxiv-1003.0520».witsenhausenLowerBound_nonneg`: nonemptiness of the correlation
  interval, boundedness of the inner objective over `γ > 0`, and nonnegativity of the bounds.
- `Papers.«arxiv-1003.0520».corrLowerBound_zero`,
  `Papers.«arxiv-1003.0520».theorem1LowerBound_zero`: specialization of the general converse
  lower bound at `R = 0` to the vector Witsenhausen lower bound.
- `Papers.«arxiv-1003.0520».groverSahaiLowerBound_le_witsenhausenLowerBound`,
  `Papers.«arxiv-1003.0520».groverSahaiLowerBound_lt_witsenhausenLowerBound_goldenRatio`:
  dominance over the earlier Grover–Sahai lower bound and strict separation at the golden-ratio
  variance `σ^2 = (√5 - 1) / 2` with `P = 1 / 4`.
- `Papers.«arxiv-1003.0520».dpcDistortion_one`,
  `Papers.«arxiv-1003.0520».dpcRate_one_eq_zeroDistortionRateAt`,
  `Papers.«arxiv-1003.0520».bddAbove_zeroDistortionRateAt`,
  `Papers.«arxiv-1003.0520».zeroDistortionCapacity_converse_bound`: exact zero-distortion
  achievability at `α = 1`, boundedness of the zero-distortion rate objective, and the converse
  upper bound `R ≤ zeroDistortionCapacity σ P` whenever the converse lower bound vanishes.
- `Papers.«arxiv-1003.0520».zeroDistortionCapacity_neg_ten_one_hundredth`,
  `Papers.«arxiv-1003.0520».witsenhausenLowerBound_tendsto_zero_power`: negativity of the
  zero-distortion capacity at `(σ, P) = (10, 1 / 100)` and convergence of the Witsenhausen
  lower bound to `σ^2 / (σ^2 + 1)` as `P → 0^+`.

## Source correspondence

In `InfoEmbeddingITTransFeb25.tex` (`arXiv:1003.0520v1`):
- Theorem 1 (Eq. (2), lines 134–142) and Corollary 1 (Eq. (3), lines 144–151): interval
  nonemptiness, well-definedness of `sup_{γ > 0}`, nonnegativity, and zero-rate specialization.
- Eq. (25) (lines 339–348) and Section 4 (lines 438–443): comparison with the Grover–Sahai bound
  and strict improvement along `σ^2 = (√5 - 1) / 2`.
- Section 3.2 (Eq. (28), lines 356–367) and Corollary 2 (Eqs. (29), (31), lines 370–431): `α = 1`
  zero-distortion rate formula and converse proof.
- Section 4 (lines 443–449 & 495–499): small-power regime `P → 0^+` and `σ = 10` behavior.
-/

public section

open Filter Set Topology

namespace Papers.arxiv_1003_0520

/-! ### Helper identities for correlation intervals and quadratic radicands -/

private lemma sum_sq_corr_eq {σ P s : ℝ} (hP : 0 ≤ P) :
    σ ^ 2 + P + 2 * s = (σ - Real.sqrt P) ^ 2 + 2 * (σ * Real.sqrt P + s) := by
  have hsq : Real.sqrt P ^ 2 = P := Real.sq_sqrt hP
  nlinarith

private lemma sum_sq_corr_nonneg {σ P s : ℝ} (hP : 0 ≤ P) (hlo : -σ * Real.sqrt P ≤ s) :
    0 ≤ σ ^ 2 + P + 2 * s := by
  rw [sum_sq_corr_eq hP]
  linarith [sq_nonneg (σ - Real.sqrt P)]

private lemma quad_radicand_nonneg {σ P s γ : ℝ} (hP : 0 ≤ P)
    (hlo : -σ * Real.sqrt P ≤ s) (hhi : s ≤ σ * Real.sqrt P) :
    0 ≤ (1 - γ) ^ 2 * σ ^ 2 + γ ^ 2 * P - 2 * γ * (1 - γ) * s := by
  have hsq : Real.sqrt P ^ 2 = P := Real.sq_sqrt hP
  rcases le_total 0 (γ * (1 - γ)) with hγ | hγ
  · have hmul : 2 * γ * (1 - γ) * s ≤ 2 * γ * (1 - γ) * (σ * Real.sqrt P) := by nlinarith
    have hpos : 0 ≤ ((1 - γ) * σ - γ * Real.sqrt P) ^ 2 := sq_nonneg _
    nlinarith
  · have hmul : 2 * γ * (1 - γ) * s ≤ 2 * γ * (1 - γ) * (-σ * Real.sqrt P) := by nlinarith
    have hpos : 0 ≤ ((1 - γ) * σ + γ * Real.sqrt P) ^ 2 := sq_nonneg _
    nlinarith

private lemma quad_radicand_at_opt {σ P s : ℝ} (hden : σ ^ 2 + P + 2 * s ≠ 0) :
    let γ := (σ ^ 2 + s) / (σ ^ 2 + P + 2 * s)
    (1 - γ) ^ 2 * σ ^ 2 + γ ^ 2 * P - 2 * γ * (1 - γ) * s =
      (P * σ ^ 2 - s ^ 2) / (σ ^ 2 + P + 2 * s) := by
  intro γ
  dsimp only [γ]
  set D := σ ^ 2 + P + 2 * s
  apply mul_right_cancel₀ (pow_ne_zero 2 hden)
  have h1 : ((σ ^ 2 + s) / D) * D = σ ^ 2 + s := div_mul_cancel₀ _ hden
  have h2 : (1 - (σ ^ 2 + s) / D) * D = P + s := by
    rw [sub_mul, one_mul, h1]
    dsimp only [D]
    ring
  have h3 : ((P * σ ^ 2 - s ^ 2) / D) * D ^ 2 = (P * σ ^ 2 - s ^ 2) * D := by
    rw [pow_two D, ← mul_assoc, div_mul_cancel₀ _ hden]
  calc ((1 - (σ ^ 2 + s) / D) ^ 2 * σ ^ 2 + ((σ ^ 2 + s) / D) ^ 2 * P -
          2 * ((σ ^ 2 + s) / D) * (1 - (σ ^ 2 + s) / D) * s) * D ^ 2
      = ((1 - (σ ^ 2 + s) / D) * D) ^ 2 * σ ^ 2 + (((σ ^ 2 + s) / D) * D) ^ 2 * P -
          2 * (((σ ^ 2 + s) / D) * D) * ((1 - (σ ^ 2 + s) / D) * D) * s := by ring
    _ = (P + s) ^ 2 * σ ^ 2 + (σ ^ 2 + s) ^ 2 * P - 2 * (σ ^ 2 + s) * (P + s) * s := by
          rw [h1, h2]
    _ = (P * σ ^ 2 - s ^ 2) * D := by dsimp only [D]; ring
    _ = ((P * σ ^ 2 - s ^ 2) / D) * D ^ 2 := h3.symm

/-! ### Interval nonemptiness, boundedness, and nonnegativity -/

/-- The correlation interval `[corrLowerBound σ P R, corrUpperBound σ P]` is nonempty under
the capacity condition `2 ^ (2 * R) - 1 ≤ P`. -/
theorem corrLowerBound_le_corrUpperBound {σ P R : ℝ} (hσ : 0 ≤ σ) (hP : 0 ≤ P)
    (hcap : (2 : ℝ) ^ (2 * R) - 1 ≤ P) :
    corrLowerBound σ P R ≤ corrUpperBound σ P := by
  rw [corrLowerBound_def, corrUpperBound_def, max_le_iff]
  have hσ2 : 0 ≤ σ ^ 2 := sq_nonneg σ
  rcases eq_or_lt_of_le hP with rfl | hP_pos
  · simp only [Real.sqrt_zero, mul_zero, le_refl, sub_zero, true_and]
    linarith
  · have hprod : 0 ≤ σ * Real.sqrt P := mul_nonneg hσ (Real.sqrt_pos.mpr hP_pos).le
    exact ⟨by linarith, by linarith⟩

/-- For any admissible correlation `σ_SU`, the inner lower-bound objective is bounded above
over `γ > 0`. -/
theorem bddAbove_lowerBoundTerm_image {σ P R σ_SU : ℝ} (hσ : 0 < σ) (hP : 0 ≤ P)
    (hlo : corrLowerBound σ P R ≤ σ_SU) (hhi : σ_SU ≤ corrUpperBound σ P) :
    BddAbove (lowerBoundTerm σ P R σ_SU '' Set.Ioi 0) := by
  refine ⟨(2 * (σ ^ 2 + σ_SU) / σ) ^ 2, ?_⟩
  rintro _ ⟨γ, hγ : 0 < γ, rfl⟩
  rw [lowerBoundTerm_def]
  have hlo' : -σ * Real.sqrt P ≤ σ_SU :=
    le_trans (by rw [corrLowerBound_def]; exact le_max_left _ _) hlo
  have hlo_rate : ((2 : ℝ) ^ (2 * R) - 1 - P - σ ^ 2) / 2 ≤ σ_SU :=
    le_trans (by rw [corrLowerBound_def]; exact le_max_right _ _) hlo
  have hhi' : σ_SU ≤ σ * Real.sqrt P := by simpa [corrUpperBound_def] using hhi
  have hrpow : 0 < (2 : ℝ) ^ (2 * R) := Real.rpow_pos_of_pos zero_lt_two _
  have hden_ge : (2 : ℝ) ^ (2 * R) ≤ 1 + σ ^ 2 + P + 2 * σ_SU := by linarith
  have hden_pos : 0 < 1 + σ ^ 2 + P + 2 * σ_SU := lt_of_lt_of_le hrpow hden_ge
  set A := Real.sqrt (σ ^ 2 * (2 : ℝ) ^ (2 * R) / (1 + σ ^ 2 + P + 2 * σ_SU))
  set Q := (1 - γ) ^ 2 * σ ^ 2 + γ ^ 2 * P - 2 * γ * (1 - γ) * σ_SU
  set B := Real.sqrt Q
  have hA_le_σ : A ≤ σ := by
    have hfrac : σ ^ 2 * (2 : ℝ) ^ (2 * R) / (1 + σ ^ 2 + P + 2 * σ_SU) ≤ σ ^ 2 := by
      rw [div_le_iff₀ hden_pos]
      nlinarith [sq_nonneg σ]
    calc A ≤ Real.sqrt (σ ^ 2) := Real.sqrt_le_sqrt hfrac
      _ = σ := Real.sqrt_sq hσ.le
  have hQ_nonneg : 0 ≤ Q := quad_radicand_nonneg hP hlo' hhi'
  have hB_nonneg : 0 ≤ B := Real.sqrt_nonneg Q
  rcases le_or_gt A B with hAB | hBA
  · have hmax : max 0 (A - B) = 0 := max_eq_left (sub_nonpos.mpr hAB)
    rw [hmax]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    positivity
  · have hmax : max 0 (A - B) = A - B := max_eq_right (sub_nonneg.mpr hBA.le)
    rw [hmax]
    have hB_lt_σ : B < σ := lt_of_lt_of_le hBA hA_le_σ
    have hB_sq : B ^ 2 = Q := Real.sq_sqrt hQ_nonneg
    have hdiff_nonneg : 0 ≤ σ ^ 2 - Q := by nlinarith
    have hsum_pos : 0 < σ + B := by linarith
    have hsum_ge : σ ≤ σ + B := by linarith
    have hσ_sub_B : σ - B = (σ ^ 2 - Q) / (σ + B) := by
      rw [eq_div_iff hsum_pos.ne']
      nlinarith
    have hsum_corr : 0 ≤ σ ^ 2 + σ_SU + P + σ_SU := by
      have := sum_sq_corr_nonneg hP hlo'
      linarith
    have hdiff_le : σ ^ 2 - Q ≤ 2 * γ * (σ ^ 2 + σ_SU) := by
      have hsqγ : 0 ≤ γ ^ 2 * (σ ^ 2 + P + 2 * σ_SU) :=
        mul_nonneg (sq_nonneg γ) (sum_sq_corr_nonneg hP hlo')
      have hid : σ ^ 2 - Q = 2 * γ * (σ ^ 2 + σ_SU) - γ ^ 2 * (σ ^ 2 + P + 2 * σ_SU) := by
        dsimp only [Q]
        ring
      linarith
    have hAB_le : A - B ≤ 2 * γ * (σ ^ 2 + σ_SU) / σ := by
      calc A - B ≤ σ - B := by linarith
        _ = (σ ^ 2 - Q) / (σ + B) := hσ_sub_B
        _ ≤ (σ ^ 2 - Q) / σ := div_le_div_of_nonneg_left hdiff_nonneg hσ hsum_ge
        _ ≤ 2 * γ * (σ ^ 2 + σ_SU) / σ := div_le_div_of_nonneg_right hdiff_le hσ.le
    have hsq_le : (A - B) ^ 2 ≤ (2 * γ * (σ ^ 2 + σ_SU) / σ) ^ 2 :=
      pow_le_pow_left₀ (sub_nonneg.mpr hBA.le) hAB_le 2
    have hγne : γ ≠ 0 := hγ.ne'
    calc (1 / γ ^ 2) * (A - B) ^ 2
        ≤ (1 / γ ^ 2) * (2 * γ * (σ ^ 2 + σ_SU) / σ) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq_le (by positivity)
      _ = (2 * (σ ^ 2 + σ_SU) / σ) ^ 2 := by
          field_simp [hγne]

/-- For every `γ > 0`, `lowerBoundTerm σ P R σ_SU γ` is at most `lowerBoundAtCorr σ P R σ_SU`. -/
theorem lowerBoundTerm_le_lowerBoundAtCorr {σ P R σ_SU γ : ℝ} (hσ : 0 < σ) (hP : 0 ≤ P)
    (hlo : corrLowerBound σ P R ≤ σ_SU) (hhi : σ_SU ≤ corrUpperBound σ P) (hγ : 0 < γ) :
    lowerBoundTerm σ P R σ_SU γ ≤ lowerBoundAtCorr σ P R σ_SU := by
  rw [lowerBoundAtCorr_def]
  exact le_csSup (bddAbove_lowerBoundTerm_image hσ hP hlo hhi) ⟨γ, hγ, rfl⟩

/-- `lowerBoundAtCorr` is always nonnegative. -/
theorem lowerBoundAtCorr_nonneg (σ P R σ_SU : ℝ) : 0 ≤ lowerBoundAtCorr σ P R σ_SU := by
  rw [lowerBoundAtCorr_def]
  by_cases hbdd : BddAbove (lowerBoundTerm σ P R σ_SU '' Set.Ioi 0)
  · exact le_trans (lowerBoundTerm_nonneg σ P R σ_SU 1)
      (le_csSup hbdd ⟨1, zero_lt_one, rfl⟩)
  · rw [Real.sSup_of_not_bddAbove hbdd]

/-- `theorem1LowerBound` is always nonnegative. -/
theorem theorem1LowerBound_nonneg (σ P R : ℝ) : 0 ≤ theorem1LowerBound σ P R := by
  rw [theorem1LowerBound_def]
  by_cases hne : (lowerBoundAtCorr σ P R '' Set.Icc (corrLowerBound σ P R)
      (corrUpperBound σ P)).Nonempty
  · refine le_csInf hne ?_
    rintro _ ⟨s, _, rfl⟩
    exact lowerBoundAtCorr_nonneg σ P R s
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty]

/-- `witsenhausenLowerBound` is always nonnegative. -/
theorem witsenhausenLowerBound_nonneg (σ P : ℝ) : 0 ≤ witsenhausenLowerBound σ P := by
  rw [witsenhausenLowerBound_def]
  by_cases hne : (lowerBoundAtCorr σ P 0 '' Set.Icc (-σ * Real.sqrt P) (σ * Real.sqrt P)).Nonempty
  · refine le_csInf hne ?_
    rintro _ ⟨s, _, rfl⟩
    exact lowerBoundAtCorr_nonneg σ P 0 s
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty]

/-! ### Zero-rate specialization -/

/-- At zero rate (`R = 0`), the correlation lower endpoint simplifies to `-σ * √P`. -/
theorem corrLowerBound_zero (σ : ℝ) {P : ℝ} (hP : 0 ≤ P) :
    corrLowerBound σ P 0 = -σ * Real.sqrt P := by
  rw [corrLowerBound_def, max_eq_left_iff]
  have hsq : Real.sqrt P ^ 2 = P := Real.sq_sqrt hP
  have hnonneg : 0 ≤ (σ - Real.sqrt P) ^ 2 := sq_nonneg _
  simp only [mul_zero, Real.rpow_zero, sub_self, zero_sub]
  linarith

/-- At zero rate (`R = 0`), the general converse lower bound coincides with the vector
Witsenhausen lower bound. -/
theorem theorem1LowerBound_zero (σ : ℝ) {P : ℝ} (hP : 0 ≤ P) :
    theorem1LowerBound σ P 0 = witsenhausenLowerBound σ P := by
  rw [theorem1LowerBound_def, witsenhausenLowerBound_def, corrLowerBound_zero σ hP,
    corrUpperBound_def]

/-! ### Comparison with the prior Grover–Sahai lower bound -/

/-- The converse lower bound dominates the earlier Grover–Sahai lower bound for all `σ > 0`
and `P ≥ 0`. -/
theorem groverSahaiLowerBound_le_witsenhausenLowerBound {σ P : ℝ} (hσ : 0 < σ) (hP : 0 ≤ P) :
    groverSahaiLowerBound σ P ≤ witsenhausenLowerBound σ P := by
  rw [witsenhausenLowerBound_def]
  have hprod : 0 ≤ σ * Real.sqrt P := mul_nonneg hσ.le (Real.sqrt_nonneg P)
  have hne : (lowerBoundAtCorr σ P 0 '' Set.Icc (-σ * Real.sqrt P) (σ * Real.sqrt P)).Nonempty :=
    ⟨lowerBoundAtCorr σ P 0 0, ⟨0, ⟨by linarith, hprod⟩, rfl⟩⟩
  refine le_csInf hne ?_
  rintro _ ⟨σ_SU, ⟨hlo, hhi⟩, rfl⟩
  have hlo' : corrLowerBound σ P 0 ≤ σ_SU := by
    rw [corrLowerBound_zero σ hP]
    exact hlo
  have hhi' : σ_SU ≤ corrUpperBound σ P := by
    rw [corrUpperBound_def]
    exact hhi
  have hstep1 : lowerBoundTerm σ P 0 σ_SU 1 ≤ lowerBoundAtCorr σ P 0 σ_SU :=
    lowerBoundTerm_le_lowerBoundAtCorr hσ hP hlo' hhi' zero_lt_one
  refine le_trans ?_ hstep1
  rw [groverSahaiLowerBound_def, lowerBoundTerm_def]
  have h1 : (1 : ℝ) / (1 : ℝ) ^ 2 = 1 := by norm_num
  have h2 : (2 : ℝ) ^ (2 * (0 : ℝ)) = 1 := by simp
  have h3 : (1 - (1 : ℝ)) ^ 2 * σ ^ 2 + (1 : ℝ) ^ 2 * P - 2 * 1 * (1 - 1) * σ_SU = P := by ring
  rw [h1, h2, mul_one, h3, one_mul]
  have hden_pos : 0 < 1 + σ ^ 2 + P + 2 * σ_SU := by
    have := sum_sq_corr_nonneg hP hlo
    linarith
  have hden_le : 1 + σ ^ 2 + P + 2 * σ_SU ≤ σ ^ 2 + P + 2 * σ * Real.sqrt P + 1 := by linarith
  have hdiv : σ ^ 2 / (σ ^ 2 + P + 2 * σ * Real.sqrt P + 1) ≤
      σ ^ 2 / (1 + σ ^ 2 + P + 2 * σ_SU) :=
    div_le_div_of_nonneg_left (sq_nonneg σ) hden_pos hden_le
  have hsqrt : Real.sqrt (σ ^ 2 / (σ ^ 2 + P + 2 * σ * Real.sqrt P + 1)) - Real.sqrt P ≤
      Real.sqrt (σ ^ 2 / (1 + σ ^ 2 + P + 2 * σ_SU)) - Real.sqrt P :=
    sub_le_sub_right (Real.sqrt_le_sqrt hdiv) _
  exact pow_le_pow_left₀ (le_max_left _ _) (max_le_max_left 0 hsqrt) 2

private lemma goldenRatio_witsenhausen_pos {σ : ℝ} (hσ2_gt : 3 / 5 < σ ^ 2)
    (hσ2_lt : σ ^ 2 < 5 / 8) (hσ_gt : 3 / 4 < σ) (hσ_lt : σ < 4 / 5) :
    0 < witsenhausenLowerBound σ (1 / 4) := by
  have hσ_pos : 0 < σ := by linarith
  have hsqrt_quarter : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [witsenhausenLowerBound_def, hsqrt_quarter]
  let c : ℝ := (1 / 40) ^ 2 * (1 / 400) ^ 2
  have hc_pos : 0 < c := by positivity
  have hne : (lowerBoundAtCorr σ (1 / 4) 0 '' Set.Icc (-σ * (1 / 2)) (σ * (1 / 2))).Nonempty :=
    ⟨lowerBoundAtCorr σ (1 / 4) 0 0, ⟨0, ⟨by linarith, by linarith⟩, rfl⟩⟩
  refine lt_of_lt_of_le hc_pos (le_csInf hne ?_)
  rintro _ ⟨s, ⟨hlo, hhi⟩, rfl⟩
  have hlo' : corrLowerBound σ (1 / 4) 0 ≤ s := by
    rw [corrLowerBound_zero σ (by norm_num), hsqrt_quarter]
    linarith
  have hhi' : s ≤ corrUpperBound σ (1 / 4) := by
    rw [corrUpperBound_def, hsqrt_quarter]
    linarith
  let D : ℝ := σ ^ 2 + 1 / 4 + 2 * s
  have hD_gt : (1 : ℝ) / 20 < D := by dsimp only [D]; linarith
  have hD_lt : D < 2 := by dsimp only [D]; linarith
  have hnum_gt : (1 : ℝ) / 5 < σ ^ 2 + s := by linarith
  have hnum_lt : σ ^ 2 + s < 2 := by linarith
  let γ : ℝ := (σ ^ 2 + s) / D
  have hγ_pos : 0 < γ := div_pos (by linarith) (by linarith)
  refine le_trans ?_ (lowerBoundTerm_le_lowerBoundAtCorr hσ_pos (by norm_num) hlo' hhi' hγ_pos)
  rw [lowerBoundTerm_def]
  simp only [mul_zero, Real.rpow_zero, mul_one]
  have hD_ne : D ≠ 0 := by linarith
  have h1D_eq : 1 + σ ^ 2 + 1 / 4 + 2 * s = 1 + D := by dsimp only [D]; ring
  have h1D_pos : 0 < 1 + D := by linarith
  have hR2_eq :
      (1 - γ) ^ 2 * σ ^ 2 + γ ^ 2 * (1 / 4) - 2 * γ * (1 - γ) * s =
        ((1 / 4) * σ ^ 2 - s ^ 2) / D := by
    simpa [γ, D] using (quad_radicand_at_opt (σ := σ) (P := 1 / 4) (s := s) hD_ne)
  rw [hR2_eq, h1D_eq]
  have hs_sq_le : s ^ 2 ≤ (σ / 2) ^ 2 := by
    have habs : |s| ≤ σ / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    calc s ^ 2 = |s| ^ 2 := (sq_abs s).symm
      _ ≤ (σ / 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg s) habs 2
  have hR2_nonneg : 0 ≤ ((1 / 4) * σ ^ 2 - s ^ 2) / D :=
    div_nonneg (by linarith) (by linarith)
  have hN_id : σ ^ 2 * D - ((1 / 4) * σ ^ 2 - s ^ 2) * (1 + D) =
      (1 / 16) * σ ^ 2 * (3 * σ ^ 2 - 1) + (s + (3 / 4) * σ ^ 2) ^ 2 + s ^ 2 * D := by
    dsimp only [D]
    ring
  have hN_gt : (3 : ℝ) / 100 < σ ^ 2 * D - ((1 / 4) * σ ^ 2 - s ^ 2) * (1 + D) := by
    have hp1 : (3 : ℝ) / 100 < (1 / 16) * σ ^ 2 * (3 * σ ^ 2 - 1) := by nlinarith
    have hp2 : 0 ≤ (s + (3 / 4) * σ ^ 2) ^ 2 := sq_nonneg _
    have hp3 : 0 ≤ s ^ 2 * D := mul_nonneg (sq_nonneg s) (by linarith)
    linarith
  have hdiff_eq :
      σ ^ 2 / (1 + D) - ((1 / 4) * σ ^ 2 - s ^ 2) / D =
        (σ ^ 2 * D - ((1 / 4) * σ ^ 2 - s ^ 2) * (1 + D)) / ((1 + D) * D) := by
    rw [div_sub_div _ _ h1D_pos.ne' hD_ne]
    ring
  have hprod_pos : 0 < (1 + D) * D := mul_pos h1D_pos (by linarith)
  have hprod_lt : (1 + D) * D < 6 := by nlinarith
  have hR_diff : (1 : ℝ) / 200 < σ ^ 2 / (1 + D) - ((1 / 4) * σ ^ 2 - s ^ 2) / D := by
    rw [hdiff_eq, lt_div_iff₀ hprod_pos]
    linarith
  have hR1_pos : 0 < σ ^ 2 / (1 + D) := div_pos (sq_pos_of_pos hσ_pos) h1D_pos
  have hR1_lt : σ ^ 2 / (1 + D) < 1 := by
    rw [div_lt_one h1D_pos]
    linarith
  have hR2_lt : ((1 / 4) * σ ^ 2 - s ^ 2) / D < 1 := by linarith
  have hs1_lt : Real.sqrt (σ ^ 2 / (1 + D)) < 1 :=
    (Real.sqrt_lt' zero_lt_one).mpr (by linarith)
  have hs2_lt : Real.sqrt (((1 / 4) * σ ^ 2 - s ^ 2) / D) < 1 :=
    (Real.sqrt_lt' zero_lt_one).mpr (by linarith)
  have hsum_pos :
      0 < Real.sqrt (σ ^ 2 / (1 + D)) + Real.sqrt (((1 / 4) * σ ^ 2 - s ^ 2) / D) := by
    linarith [Real.sqrt_pos.mpr hR1_pos, Real.sqrt_nonneg (((1 / 4) * σ ^ 2 - s ^ 2) / D)]
  have hsum_lt : Real.sqrt (σ ^ 2 / (1 + D)) + Real.sqrt (((1 / 4) * σ ^ 2 - s ^ 2) / D) < 2 := by
    linarith
  have hsqrt_diff :
      (1 : ℝ) / 400 <
        Real.sqrt (σ ^ 2 / (1 + D)) - Real.sqrt (((1 / 4) * σ ^ 2 - s ^ 2) / D) := by
    have hsq_diff :
        (Real.sqrt (σ ^ 2 / (1 + D)) - Real.sqrt (((1 / 4) * σ ^ 2 - s ^ 2) / D)) *
          (Real.sqrt (σ ^ 2 / (1 + D)) + Real.sqrt (((1 / 4) * σ ^ 2 - s ^ 2) / D)) =
        σ ^ 2 / (1 + D) - ((1 / 4) * σ ^ 2 - s ^ 2) / D := by
      have h1 := Real.sq_sqrt hR1_pos.le
      have h2 := Real.sq_sqrt hR2_nonneg
      linear_combination h1 - h2
    by_contra! hle
    have hmul_le :
        (Real.sqrt (σ ^ 2 / (1 + D)) - Real.sqrt (((1 / 4) * σ ^ 2 - s ^ 2) / D)) *
          (Real.sqrt (σ ^ 2 / (1 + D)) + Real.sqrt (((1 / 4) * σ ^ 2 - s ^ 2) / D)) ≤
        (1 / 400) * 2 := by
      rcases le_or_gt 0
          (Real.sqrt (σ ^ 2 / (1 + D)) -
            Real.sqrt (((1 / 4) * σ ^ 2 - s ^ 2) / D)) with hnn | hneg
      · exact mul_le_mul hle hsum_lt.le hsum_pos.le (by norm_num)
      · have : (Real.sqrt (σ ^ 2 / (1 + D)) - Real.sqrt (((1 / 4) * σ ^ 2 - s ^ 2) / D)) *
            (Real.sqrt (σ ^ 2 / (1 + D)) + Real.sqrt (((1 / 4) * σ ^ 2 - s ^ 2) / D)) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hneg.le hsum_pos.le
        linarith
    linarith
  have hmax_ge :
      (1 : ℝ) / 400 ≤
        max 0 (Real.sqrt (σ ^ 2 / (1 + D)) - Real.sqrt (((1 / 4) * σ ^ 2 - s ^ 2) / D)) :=
    le_trans hsqrt_diff.le (le_max_right _ _)
  have hinvγ : (1 : ℝ) / 40 ≤ 1 / γ := by
    have hinv_eq : 1 / γ = D / (σ ^ 2 + s) := one_div_div (σ ^ 2 + s) D
    rw [hinv_eq, le_div_iff₀ (by linarith)]
    linarith
  have hinvγ_sq : (1 / 40 : ℝ) ^ 2 ≤ 1 / γ ^ 2 := by
    rw [← one_div_pow]
    exact pow_le_pow_left₀ (by norm_num) hinvγ 2
  have hsq_ge :
      (1 / 400 : ℝ) ^ 2 ≤
        (max 0 (Real.sqrt (σ ^ 2 / (1 + D)) - Real.sqrt (((1 / 4) * σ ^ 2 - s ^ 2) / D))) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) hmax_ge 2
  exact mul_le_mul hinvγ_sq hsq_ge (by positivity) (by positivity)

/-- At the golden-ratio variance `σ^2 = (√5 - 1) / 2` and power `P = 1 / 4`, the earlier
Grover–Sahai lower bound vanishes while the improved Witsenhausen lower bound is strictly
positive. -/
theorem groverSahaiLowerBound_lt_witsenhausenLowerBound_goldenRatio :
    let σ := Real.sqrt ((Real.sqrt 5 - 1) / 2)
    groverSahaiLowerBound σ (1 / 4) = 0 ∧ 0 < witsenhausenLowerBound σ (1 / 4) := by
  intro σ
  have hsqrt5_gt : (11 : ℝ) / 5 < Real.sqrt 5 :=
    Real.lt_sqrt_of_sq_lt (by norm_num)
  have hsqrt5_lt : Real.sqrt 5 < 9 / 4 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hφ_gt : (3 : ℝ) / 5 < (Real.sqrt 5 - 1) / 2 := by linarith
  have hφ_lt : (Real.sqrt 5 - 1) / 2 < 5 / 8 := by linarith
  have hσ2 : σ ^ 2 = (Real.sqrt 5 - 1) / 2 := Real.sq_sqrt (by linarith)
  have hσ2_gt : (3 : ℝ) / 5 < σ ^ 2 := by linarith
  have hσ2_lt : σ ^ 2 < 5 / 8 := by linarith
  have hσ_gt : (3 : ℝ) / 4 < σ :=
    Real.lt_sqrt_of_sq_lt (by linarith)
  have hσ_lt : σ < 4 / 5 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by linarith)
  have hsqrt_quarter : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨?_, goldenRatio_witsenhausen_pos hσ2_gt hσ2_lt hσ_gt hσ_lt⟩
  rw [groverSahaiLowerBound_def, hsqrt_quarter]
  have hfrac : σ ^ 2 / (σ ^ 2 + 1 / 4 + 2 * σ * (1 / 2) + 1) ≤ (1 / 2) ^ 2 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hsqrt_le : Real.sqrt (σ ^ 2 / (σ ^ 2 + 1 / 4 + 2 * σ * (1 / 2) + 1)) ≤ 1 / 2 :=
    (Real.sqrt_le_left (by norm_num)).mpr hfrac
  rw [max_eq_left (sub_nonpos.mpr hsqrt_le)]
  norm_num

/-! ### Linear-plus-DPC zero-distortion identities and capacity converse -/

/-- At DPC parameter `α = 1`, the linear-plus-DPC distortion vanishes identically. -/
theorem dpcDistortion_one (σ P_lin P_dpc : ℝ) :
    dpcDistortion σ P_lin P_dpc 1 = 0 := by
  rw [dpcDistortion_def]
  simp

/-- At `α = 1` with power split `P_dpc = P - P_lin`, the linear-plus-DPC rate equals the
zero-distortion rate objective evaluated at correlation `-σ * √P_lin`. -/
theorem dpcRate_one_eq_zeroDistortionRateAt {σ P P_lin : ℝ} (hσ : 0 < σ)
    (hPlin0 : 0 ≤ P_lin) (hPlinP : P_lin < P) :
    dpcRate σ P_lin (P - P_lin) 1 = zeroDistortionRateAt σ P (-σ * Real.sqrt P_lin) := by
  rw [dpcRate_def, zeroDistortionRateAt_def, dpcDenom_def, scaledHostVar_def]
  congr 2
  have hσne : σ ≠ 0 := hσ.ne'
  have hsq : Real.sqrt P_lin ^ 2 = P_lin := Real.sq_sqrt hPlin0
  have hsc :
      σ ^ 2 * (1 - Real.sqrt P_lin / σ) ^ 2 = σ ^ 2 - 2 * σ * Real.sqrt P_lin + P_lin := by
    rw [one_sub_div hσne, div_pow, mul_div_cancel₀ _ (pow_ne_zero 2 hσne)]
    linear_combination hsq
  have hnum_rhs : P * σ ^ 2 - (-σ * Real.sqrt P_lin) ^ 2 = σ ^ 2 * (P - P_lin) := by
    linear_combination -σ ^ 2 * hsq
  rw [hsc, hnum_rhs]
  have hsc_nonneg : 0 ≤ σ ^ 2 - 2 * σ * Real.sqrt P_lin + P_lin := by
    rw [← hsc]
    positivity
  have hden1 :
      (P - P_lin) * (σ ^ 2 - 2 * σ * Real.sqrt P_lin + P_lin) * (1 - 1) ^ 2 +
        (P - P_lin) + 1 ^ 2 * (σ ^ 2 - 2 * σ * Real.sqrt P_lin + P_lin) ≠ 0 := by
    linarith
  have hcorr_pos : 0 < σ ^ 2 + P + 2 * (-σ * Real.sqrt P_lin) := by linarith
  have hden2 : σ ^ 2 * (σ ^ 2 + P + 2 * (-σ * Real.sqrt P_lin)) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hσne) hcorr_pos.ne'
  rw [div_eq_div_iff hden1 hden2]
  ring

private lemma zeroDistortion_denom_pos {σ P s : ℝ} (hP : 0 < P)
    (hs : s ∈ Set.Ioc (-σ * Real.sqrt P) 0) :
    0 < σ ^ 2 + P + 2 * s := by
  rw [sum_sq_corr_eq hP.le]
  have h1 : 0 ≤ (σ - Real.sqrt P) ^ 2 := sq_nonneg _
  have h2 : 0 < σ * Real.sqrt P + s := by linarith [hs.1]
  linarith

private lemma zeroDistortion_num_pos {σ P s : ℝ} (hσ : 0 < σ) (hP : 0 < P)
    (hs : s ∈ Set.Ioc (-σ * Real.sqrt P) 0) :
    0 < P * σ ^ 2 - s ^ 2 := by
  have hsq : Real.sqrt P ^ 2 = P := Real.sq_sqrt hP.le
  have hprod : 0 < σ * Real.sqrt P := mul_pos hσ (Real.sqrt_pos.mpr hP)
  have h1 : 0 < σ * Real.sqrt P + s := by linarith [hs.1]
  have h2 : 0 < σ * Real.sqrt P - s := by linarith [hs.2]
  have hid : P * σ ^ 2 - s ^ 2 = (σ * Real.sqrt P - s) * (σ * Real.sqrt P + s) := by
    linear_combination -σ ^ 2 * hsq
  rw [hid]
  exact mul_pos h2 h1

private lemma zeroDistortion_inner_pos {σ P s : ℝ} (hσ : 0 < σ) (hP : 0 < P)
    (hs : s ∈ Set.Ioc (-σ * Real.sqrt P) 0) :
    0 < (P * σ ^ 2 - s ^ 2) * (1 + σ ^ 2 + P + 2 * s) / (σ ^ 2 * (σ ^ 2 + P + 2 * s)) := by
  have hden := zeroDistortion_denom_pos hP hs
  have hnum := zeroDistortion_num_pos hσ hP hs
  exact div_pos (mul_pos hnum (by linarith)) (mul_pos (sq_pos_of_pos hσ) hden)

private lemma zeroDistortionRateAt_lt_iff {σ P s R : ℝ} (hσ : 0 < σ) (hP : 0 < P)
    (hs : s ∈ Set.Ioc (-σ * Real.sqrt P) 0) :
    zeroDistortionRateAt σ P s < R ↔
      (P * σ ^ 2 - s ^ 2) * (1 + σ ^ 2 + P + 2 * s) / (σ ^ 2 * (σ ^ 2 + P + 2 * s)) <
        (2 : ℝ) ^ (2 * R) := by
  rw [zeroDistortionRateAt_def]
  have hin := zeroDistortion_inner_pos hσ hP hs
  rw [← Real.logb_lt_iff_lt_rpow one_lt_two hin]
  constructor <;> intro h <;> linarith

private lemma zeroDistortionRateAt_le_iff {σ P s R : ℝ} (hσ : 0 < σ) (hP : 0 < P)
    (hs : s ∈ Set.Ioc (-σ * Real.sqrt P) 0) :
    zeroDistortionRateAt σ P s ≤ R ↔
      (P * σ ^ 2 - s ^ 2) * (1 + σ ^ 2 + P + 2 * s) / (σ ^ 2 * (σ ^ 2 + P + 2 * s)) ≤
        (2 : ℝ) ^ (2 * R) := by
  rw [zeroDistortionRateAt_def]
  have hin := zeroDistortion_inner_pos hσ hP hs
  rw [← Real.logb_le_iff_le_rpow one_lt_two hin]
  constructor <;> intro h <;> linarith

/-- The zero-distortion rate objective is bounded above on `(-σ * √P, 0]`. -/
theorem bddAbove_zeroDistortionRateAt {σ P : ℝ} (hσ : 0 < σ) (hP : 0 < P) :
    BddAbove (zeroDistortionRateAt σ P '' Set.Ioc (-σ * Real.sqrt P) 0) := by
  refine ⟨(1 / 2) * Real.logb 2 (P * (1 + σ ^ 2 + P) / σ ^ 2), ?_⟩
  rintro _ ⟨s, hs, rfl⟩
  rw [zeroDistortionRateAt_def]
  have hin := zeroDistortion_inner_pos hσ hP hs
  have hden := zeroDistortion_denom_pos hP hs
  have hquad : P * σ ^ 2 - s ^ 2 ≤ P * (σ ^ 2 + P + 2 * s) := by
    have : 0 ≤ (P + s) ^ 2 := sq_nonneg _
    linarith
  have h1s : 1 + σ ^ 2 + P + 2 * s ≤ 1 + σ ^ 2 + P := by linarith [hs.2]
  have hfrac :
      (P * σ ^ 2 - s ^ 2) * (1 + σ ^ 2 + P + 2 * s) / (σ ^ 2 * (σ ^ 2 + P + 2 * s)) ≤
        P * (1 + σ ^ 2 + P) / σ ^ 2 := by
    rw [div_le_div_iff₀ (mul_pos (sq_pos_of_pos hσ) hden) (sq_pos_of_pos hσ)]
    have hmul :
        (P * σ ^ 2 - s ^ 2) * (1 + σ ^ 2 + P + 2 * s) ≤
          (P * (σ ^ 2 + P + 2 * s)) * (1 + σ ^ 2 + P) :=
      mul_le_mul hquad h1s (by linarith) (mul_nonneg hP.le hden.le)
    nlinarith [sq_pos_of_pos hσ]
  have hlogb := Real.logb_le_logb_of_le one_lt_two hin hfrac
  linarith

private lemma zeroDistortionCapacity_nonneg_of_sq {σ : ℝ} (hσ : 0 < σ) :
    0 ≤ zeroDistortionCapacity σ (σ ^ 2) := by
  by_contra! hlt
  let c := zeroDistortionCapacity σ (σ ^ 2)
  set q := (2 : ℝ) ^ (2 * c)
  have hq_pos : 0 < q := Real.rpow_pos_of_pos zero_lt_two _
  have hq_lt : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hσ2_pos : 0 < σ ^ 2 := sq_pos_of_pos hσ
  set ε := min (σ ^ 2 / 2) ((1 - q) * σ ^ 2)
  have hε_pos : 0 < ε := lt_min (half_pos hσ2_pos) (mul_pos (by linarith) hσ2_pos)
  have hε_le1 : ε ≤ σ ^ 2 / 2 := min_le_left _ _
  have hε_le2 : ε ≤ (1 - q) * σ ^ 2 := min_le_right _ _
  have hε_lt : ε < σ ^ 2 := by linarith
  have hsqrt : Real.sqrt (σ ^ 2) = σ := Real.sqrt_sq hσ.le
  set s₀ := -σ ^ 2 + ε
  have hs₀ : s₀ ∈ Set.Ioc (-σ * Real.sqrt (σ ^ 2)) 0 := by
    rw [hsqrt]
    exact ⟨by dsimp only [s₀]; nlinarith, by dsimp only [s₀]; linarith⟩
  have hle_c : zeroDistortionRateAt σ (σ ^ 2) s₀ ≤ c := by
    dsimp only [c]
    rw [zeroDistortionCapacity_def]
    exact le_csSup (bddAbove_zeroDistortionRateAt hσ hσ2_pos) ⟨s₀, hs₀, rfl⟩
  have hle_q := (zeroDistortionRateAt_le_iff hσ hσ2_pos hs₀).mp hle_c
  have hsimp :
      (σ ^ 2 * σ ^ 2 - s₀ ^ 2) * (1 + σ ^ 2 + σ ^ 2 + 2 * s₀) /
        (σ ^ 2 * (σ ^ 2 + σ ^ 2 + 2 * s₀)) =
      (2 * σ ^ 2 - ε) * (1 + 2 * ε) / (2 * σ ^ 2) := by
    have hnum : σ ^ 2 * σ ^ 2 - s₀ ^ 2 = ε * (2 * σ ^ 2 - ε) := by dsimp only [s₀]; ring
    have hden : σ ^ 2 + σ ^ 2 + 2 * s₀ = 2 * ε := by dsimp only [s₀]; ring
    have h1s : 1 + σ ^ 2 + σ ^ 2 + 2 * s₀ = 1 + 2 * ε := by dsimp only [s₀]; ring
    rw [hnum, hden, h1s, div_eq_div_iff (mul_ne_zero hσ2_pos.ne' (by linarith)) (by linarith)]
    ring
  rw [hsimp, div_le_iff₀ (by linarith)] at hle_q
  have hprod_pos : 0 < (2 * σ ^ 2 - ε) * (2 * ε) := mul_pos (by linarith) (by linarith)
  have hid : (2 * σ ^ 2 - ε) * (1 + 2 * ε) = (2 * σ ^ 2 - ε) + (2 * σ ^ 2 - ε) * (2 * ε) := by
    ring
  linarith

/-- Whenever the converse lower bound `theorem1LowerBound σ P R` is nonpositive, the rate `R`
cannot exceed the zero-distortion capacity `zeroDistortionCapacity σ P`. -/
theorem zeroDistortionCapacity_converse_bound {σ P R : ℝ} (hσ : 0 < σ) (hP : 0 ≤ P)
    (hcap : (2 : ℝ) ^ (2 * R) - 1 ≤ P) (hzero : theorem1LowerBound σ P R ≤ 0) :
    R ≤ zeroDistortionCapacity σ P := by
  rcases eq_or_lt_of_le hP with rfl | hP_pos
  · have hrpow : (2 : ℝ) ^ (2 * R) ≤ (2 : ℝ) ^ (0 : ℝ) := by
      rw [Real.rpow_zero]
      linarith
    have h2R : 2 * R ≤ 0 := (Real.rpow_le_rpow_left_iff one_lt_two).mp hrpow
    have hcap0 : zeroDistortionCapacity σ 0 = 0 := by
      rw [zeroDistortionCapacity_def]
      simp
    rw [hcap0]
    linarith
  · by_contra! hlt
    have hrate_lt : ∀ s ∈ Set.Ioc (-σ * Real.sqrt P) 0, zeroDistortionRateAt σ P s < R := by
      intro s hs
      have hle : zeroDistortionRateAt σ P s ≤ zeroDistortionCapacity σ P := by
        rw [zeroDistortionCapacity_def]
        exact le_csSup (bddAbove_zeroDistortionRateAt hσ hP_pos) ⟨s, hs, rfl⟩
      exact lt_of_le_of_lt hle hlt
    set I : Set ℝ := Set.Icc (corrLowerBound σ P R) (corrUpperBound σ P)
    have hI_pos : ∀ s ∈ I, 0 < σ ^ 2 + s ∧ 0 < σ ^ 2 + P + 2 * s := by
      intro s hs
      have hlo_s : -σ * Real.sqrt P ≤ s :=
        le_trans (by rw [corrLowerBound_def]; exact le_max_left _ _) hs.1
      have hrate_s : ((2 : ℝ) ^ (2 * R) - 1 - P - σ ^ 2) / 2 ≤ s :=
        le_trans (by rw [corrLowerBound_def]; exact le_max_right _ _) hs.1
      rcases lt_trichotomy σ (Real.sqrt P) with hlt_sP | heq_sP | hgt_sP
      · have hsqrt_pos : 0 < Real.sqrt P := Real.sqrt_pos.mpr hP_pos
        have hs0_mem : -σ ^ 2 ∈ Set.Ioc (-σ * Real.sqrt P) 0 :=
          ⟨by nlinarith, by nlinarith [sq_pos_of_pos hσ]⟩
        have hlt_rpow :=
          (zeroDistortionRateAt_lt_iff hσ hP_pos hs0_mem).mp (hrate_lt (-σ ^ 2) hs0_mem)
        have hsqP : Real.sqrt P ^ 2 = P := Real.sq_sqrt hP_pos.le
        have hP_gt : σ ^ 2 < P := by nlinarith
        have hsimp :
            (P * σ ^ 2 - (-σ ^ 2) ^ 2) * (1 + σ ^ 2 + P + 2 * (-σ ^ 2)) /
              (σ ^ 2 * (σ ^ 2 + P + 2 * (-σ ^ 2))) = 1 + P - σ ^ 2 := by
          have hnum : P * σ ^ 2 - (-σ ^ 2) ^ 2 = σ ^ 2 * (P - σ ^ 2) := by ring
          have hden : σ ^ 2 + P + 2 * (-σ ^ 2) = P - σ ^ 2 := by ring
          rw [hnum, hden, div_eq_iff (mul_ne_zero (sq_pos_of_pos hσ).ne' (by linarith))]
          ring
        rw [hsimp] at hlt_rpow
        have hσ2_s : 0 < σ ^ 2 + s := by linarith
        exact ⟨hσ2_s, by linarith⟩
      · have hP_eq : P = σ ^ 2 := by
          rw [← Real.sq_sqrt hP_pos.le, ← heq_sP]
        have hcap_nonneg : 0 ≤ zeroDistortionCapacity σ P := by
          rw [hP_eq]
          exact zeroDistortionCapacity_nonneg_of_sq hσ
        have hR_pos : 0 < R := lt_of_le_of_lt hcap_nonneg hlt
        have hrpow_gt : (1 : ℝ) < (2 : ℝ) ^ (2 * R) := by
          rw [← Real.rpow_zero (2 : ℝ)]
          exact (Real.rpow_lt_rpow_left_iff one_lt_two).mpr (by linarith)
        have hσ2_s : 0 < σ ^ 2 + s := by linarith
        exact ⟨hσ2_s, by linarith⟩
      · have hσ2_s : 0 < σ ^ 2 + s := by nlinarith
        have hden : 0 < σ ^ 2 + P + 2 * s := by
          rw [sum_sq_corr_eq hP_pos.le]
          have h1 : 0 < (σ - Real.sqrt P) ^ 2 := sq_pos_of_pos (sub_pos.mpr hgt_sP)
          have h2 : 0 ≤ σ * Real.sqrt P + s := by linarith
          linarith
        exact ⟨hσ2_s, hden⟩
    set γStar : ℝ → ℝ := fun s ↦ (σ ^ 2 + s) / (σ ^ 2 + P + 2 * s)
    have hγStar_pos : ∀ s ∈ I, 0 < γStar s := fun s hs ↦
      div_pos (hI_pos s hs).1 (hI_pos s hs).2
    have hγStar_cont : ContinuousOn γStar I :=
      ContinuousOn.div (by fun_prop) (by fun_prop) (fun s hs ↦ (hI_pos s hs).2.ne')
    set φ : ℝ → ℝ := fun s ↦ lowerBoundTerm σ P R s (γStar s)
    have hφ_cont : ContinuousOn φ I := by
      change ContinuousOn (fun s ↦ (1 / γStar s ^ 2) *
          (max 0 (Real.sqrt (σ ^ 2 * (2 : ℝ) ^ (2 * R) / (1 + σ ^ 2 + P + 2 * s)) -
            Real.sqrt ((1 - γStar s) ^ 2 * σ ^ 2 + γStar s ^ 2 * P -
              2 * γStar s * (1 - γStar s) * s))) ^ 2) I
      have hc1 : ContinuousOn (fun s ↦ 1 / γStar s ^ 2) I :=
        ContinuousOn.div continuousOn_const (hγStar_cont.pow 2)
          (fun s hs ↦ pow_ne_zero 2 (hγStar_pos s hs).ne')
      have hc2 : ContinuousOn
          (fun s ↦ Real.sqrt (σ ^ 2 * (2 : ℝ) ^ (2 * R) / (1 + σ ^ 2 + P + 2 * s))) I :=
        Real.continuous_sqrt.comp_continuousOn
          (ContinuousOn.div continuousOn_const (by fun_prop)
            (fun s hs ↦ by linarith [(hI_pos s hs).2]))
      have hc3 : ContinuousOn
          (fun s ↦ Real.sqrt ((1 - γStar s) ^ 2 * σ ^ 2 + γStar s ^ 2 * P -
            2 * γStar s * (1 - γStar s) * s)) I :=
        Real.continuous_sqrt.comp_continuousOn
          ((((continuousOn_const.sub hγStar_cont).pow 2).mul continuousOn_const).add
            ((hγStar_cont.pow 2).mul continuousOn_const) |>.sub
            (((continuousOn_const.mul hγStar_cont).mul
              (continuousOn_const.sub hγStar_cont)).mul continuousOn_id))
      have hmax0 : Continuous (fun y : ℝ ↦ max (0 : ℝ) y) := continuous_const.max continuous_id
      exact hc1.mul ((hmax0.comp_continuousOn (hc2.sub hc3)).pow 2)
    have hI_ne : I.Nonempty :=
      Set.nonempty_Icc.mpr (corrLowerBound_le_corrUpperBound hσ.le hP_pos.le hcap)
    obtain ⟨s₀, hs₀, hs₀_min⟩ := isCompact_Icc.exists_isMinOn hI_ne hφ_cont
    have hφ_s₀_pos : 0 < φ s₀ := by
      dsimp only [φ]
      rw [lowerBoundTerm_def]
      set R1 := σ ^ 2 * (2 : ℝ) ^ (2 * R) / (1 + σ ^ 2 + P + 2 * s₀)
      set R2 := (1 - γStar s₀) ^ 2 * σ ^ 2 + γStar s₀ ^ 2 * P -
        2 * γStar s₀ * (1 - γStar s₀) * s₀
      have hD_pos : 0 < σ ^ 2 + P + 2 * s₀ := (hI_pos s₀ hs₀).2
      have h1D_pos : 0 < 1 + σ ^ 2 + P + 2 * s₀ := by linarith
      have hR1_pos : 0 < R1 :=
        div_pos (mul_pos (sq_pos_of_pos hσ) (Real.rpow_pos_of_pos zero_lt_two _)) h1D_pos
      have hR2_eq : R2 = (P * σ ^ 2 - s₀ ^ 2) / (σ ^ 2 + P + 2 * s₀) := by
        simpa [R2, γStar] using (quad_radicand_at_opt (σ := σ) (P := P) (s := s₀) hD_pos.ne')
      have hlo_s₀ : -σ * Real.sqrt P ≤ s₀ :=
        le_trans (by rw [corrLowerBound_def]; exact le_max_left _ _) hs₀.1
      have hhi_s₀ : s₀ ≤ σ * Real.sqrt P := by simpa [corrUpperBound_def] using hs₀.2
      have hR2_nonneg : 0 ≤ R2 := quad_radicand_nonneg hP_pos.le hlo_s₀ hhi_s₀
      have hR2_lt_R1 : R2 < R1 := by
        rw [hR2_eq]
        dsimp only [R1]
        have hsqP : Real.sqrt P ^ 2 = P := Real.sq_sqrt hP_pos.le
        have hquad_nonneg : 0 ≤ P * σ ^ 2 - s₀ ^ 2 := by
          have : s₀ ^ 2 ≤ (σ * Real.sqrt P) ^ 2 := by nlinarith
          nlinarith
        rcases eq_or_lt_of_le hquad_nonneg with hquad_zero | hquad_pos
        · rw [← hquad_zero, zero_div]
          exact hR1_pos
        · have hs₀_gt : -σ * Real.sqrt P < s₀ := by
            rcases eq_or_lt_of_le hlo_s₀ with heq | hlt'
            · exfalso
              rw [← heq] at hquad_pos
              nlinarith
            · exact hlt'
          have hs₀_lt : s₀ < σ * Real.sqrt P := by
            rcases eq_or_lt_of_le hhi_s₀ with heq | hlt'
            · exfalso
              rw [heq] at hquad_pos
              nlinarith
            · exact hlt'
          have h_inner_lt :
              (P * σ ^ 2 - s₀ ^ 2) * (1 + σ ^ 2 + P + 2 * s₀) /
                (σ ^ 2 * (σ ^ 2 + P + 2 * s₀)) < (2 : ℝ) ^ (2 * R) := by
            rcases le_or_gt s₀ 0 with hs₀_le | hs₀_pos
            · exact (zeroDistortionRateAt_lt_iff hσ hP_pos ⟨hs₀_gt, hs₀_le⟩).mp
                (hrate_lt s₀ ⟨hs₀_gt, hs₀_le⟩)
            · have hneg_mem : -s₀ ∈ Set.Ioc (-σ * Real.sqrt P) 0 :=
                ⟨by linarith, by linarith⟩
              have hneg_lt := (zeroDistortionRateAt_lt_iff hσ hP_pos hneg_mem).mp
                (hrate_lt (-s₀) hneg_mem)
              have hD_neg_pos : 0 < σ ^ 2 + P + 2 * (-s₀) :=
                zeroDistortion_denom_pos hP_pos hneg_mem
              have hfac_pos : 0 < (P * σ ^ 2 - s₀ ^ 2) / σ ^ 2 :=
                div_pos hquad_pos (sq_pos_of_pos hσ)
              have hquot_lt :
                  (1 + σ ^ 2 + P + 2 * s₀) / (σ ^ 2 + P + 2 * s₀) <
                    (1 + σ ^ 2 + P + 2 * (-s₀)) / (σ ^ 2 + P + 2 * (-s₀)) := by
                rw [div_lt_div_iff₀ hD_pos hD_neg_pos]
                linarith
              have hsq_eq : (-s₀) ^ 2 = s₀ ^ 2 := by ring
              have hprod1 :
                  (P * σ ^ 2 - s₀ ^ 2) * (1 + σ ^ 2 + P + 2 * s₀) /
                    (σ ^ 2 * (σ ^ 2 + P + 2 * s₀)) =
                  ((P * σ ^ 2 - s₀ ^ 2) / σ ^ 2) *
                    ((1 + σ ^ 2 + P + 2 * s₀) / (σ ^ 2 + P + 2 * s₀)) := by
                rw [div_mul_div_comm]
              have hprod2 :
                  (P * σ ^ 2 - (-s₀) ^ 2) * (1 + σ ^ 2 + P + 2 * (-s₀)) /
                    (σ ^ 2 * (σ ^ 2 + P + 2 * (-s₀))) =
                  ((P * σ ^ 2 - s₀ ^ 2) / σ ^ 2) *
                    ((1 + σ ^ 2 + P + 2 * (-s₀)) / (σ ^ 2 + P + 2 * (-s₀))) := by
                rw [hsq_eq, div_mul_div_comm]
              rw [hprod1]
              rw [hprod2] at hneg_lt
              exact lt_trans (mul_lt_mul_of_pos_left hquot_lt hfac_pos) hneg_lt
          rw [div_lt_iff₀ (mul_pos (sq_pos_of_pos hσ) hD_pos)] at h_inner_lt
          rw [div_lt_div_iff₀ hD_pos h1D_pos]
          linarith
      have hsqrt_lt : Real.sqrt R2 < Real.sqrt R1 := Real.sqrt_lt_sqrt hR2_nonneg hR2_lt_R1
      have hmax_pos : 0 < max 0 (Real.sqrt R1 - Real.sqrt R2) :=
        lt_of_lt_of_le (sub_pos.mpr hsqrt_lt) (le_max_right _ _)
      exact mul_pos (div_pos one_pos (sq_pos_of_pos (hγStar_pos s₀ hs₀))) (sq_pos_of_pos hmax_pos)
    have hlb_le : φ s₀ ≤ theorem1LowerBound σ P R := by
      rw [theorem1LowerBound_def]
      refine le_csInf (hI_ne.image _) ?_
      rintro _ ⟨s, hs, rfl⟩
      have hlo_s : corrLowerBound σ P R ≤ s := hs.1
      have hhi_s : s ≤ corrUpperBound σ P := hs.2
      exact le_trans (hs₀_min hs)
        (lowerBoundTerm_le_lowerBoundAtCorr hσ hP_pos.le hlo_s hhi_s (hγStar_pos s hs))
    linarith

/-! ### Small-power negative capacity and zero-power asymptotic limit -/

/-- At `σ = 10` and `P = 1 / 100`, the zero-distortion capacity is strictly negative. -/
theorem zeroDistortionCapacity_neg_ten_one_hundredth :
    zeroDistortionCapacity 10 (1 / 100) < 0 := by
  have hσ : (0 : ℝ) < 10 := by norm_num
  have hP : (0 : ℝ) < 1 / 100 := by norm_num
  have hsqrt : -10 * Real.sqrt (1 / 100 : ℝ) = -1 := by
    rw [show (1 / 100 : ℝ) = (1 / 10) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  rw [zeroDistortionCapacity_def, hsqrt]
  have hne : (zeroDistortionRateAt 10 (1 / 100) '' Set.Ioc (-1) 0).Nonempty :=
    ⟨zeroDistortionRateAt 10 (1 / 100) 0, ⟨0, ⟨by norm_num, le_rfl⟩, rfl⟩⟩
  refine lt_of_le_of_lt (csSup_le hne ?_) (show (-1 / 2 : ℝ) < 0 by norm_num)
  rintro _ ⟨s, hs, rfl⟩
  have hs' : s ∈ Set.Ioc (-10 * Real.sqrt (1 / 100 : ℝ)) 0 := by
    rw [hsqrt]
    exact hs
  rw [zeroDistortionRateAt_le_iff hσ hP hs']
  have hrpow : (2 : ℝ) ^ (2 * (-1 / 2 : ℝ)) = 1 / 2 := by
    have : 2 * (-1 / 2 : ℝ) = -1 := by norm_num
    rw [this, Real.rpow_neg_one]
    norm_num
  rw [hrpow, div_le_div_iff₀ (by linarith [hs.1]) (by norm_num)]
  have h1 : 0 ≤ 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
  have h2 : 1 - s ^ 2 ≤ 1 := by nlinarith [sq_nonneg s]
  have h3 : 1 + 10 ^ 2 + 1 / 100 + 2 * s ≤ 10101 / 100 := by linarith [hs.2]
  have h4 : 0 ≤ 1 + 10 ^ 2 + 1 / 100 + 2 * s := by linarith [hs.1]
  nlinarith [hs.1]

private noncomputable def zeroCorrUpper (σ P : ℝ) : ℝ :=
  (max 0
    (Real.sqrt (σ ^ 2 / (1 + σ ^ 2 + P)) -
      Real.sqrt (P * (1 - (Real.sqrt (σ ^ 2 / (1 + σ ^ 2 + P))) ^ 2 / σ ^ 2)))) ^ 2

private lemma zeroCorrUpper_def (σ P : ℝ) :
    zeroCorrUpper σ P =
      (max 0
        (Real.sqrt (σ ^ 2 / (1 + σ ^ 2 + P)) -
          Real.sqrt (P * (1 - (Real.sqrt (σ ^ 2 / (1 + σ ^ 2 + P))) ^ 2 / σ ^ 2)))) ^ 2 := rfl

private lemma continuousAt_groverSahaiLowerBound {σ : ℝ} (hσ : 0 < σ) :
    ContinuousAt (groverSahaiLowerBound σ) 0 := by
  have heq : groverSahaiLowerBound σ = fun P ↦
      (max 0 (Real.sqrt (σ ^ 2 / (σ ^ 2 + P + 2 * σ * Real.sqrt P + 1)) - Real.sqrt P)) ^ 2 := by
    ext P
    exact groverSahaiLowerBound_def σ P
  rw [heq]
  have hden_cont : Continuous (fun P : ℝ ↦ σ ^ 2 + P + 2 * σ * Real.sqrt P + 1) := by fun_prop
  have hden_ne : σ ^ 2 + (0 : ℝ) + 2 * σ * Real.sqrt 0 + 1 ≠ 0 := by
    simp only [add_zero, Real.sqrt_zero, mul_zero, ne_eq]
    positivity
  have hdiv_cont : ContinuousAt (fun P : ℝ ↦ σ ^ 2 / (σ ^ 2 + P + 2 * σ * Real.sqrt P + 1)) 0 :=
    ContinuousAt.div continuousAt_const hden_cont.continuousAt hden_ne
  have hmax0 : Continuous (fun y : ℝ ↦ max (0 : ℝ) y) := continuous_const.max continuous_id
  exact ((hmax0.continuousAt.comp
    ((Real.continuous_sqrt.continuousAt.comp hdiv_cont).sub
      Real.continuous_sqrt.continuousAt)).pow 2)

private lemma continuousAt_zeroCorrUpper {σ : ℝ} (hσ : 0 < σ) :
    ContinuousAt (zeroCorrUpper σ) 0 := by
  have heq : zeroCorrUpper σ = fun P ↦
      (max 0
        (Real.sqrt (σ ^ 2 / (1 + σ ^ 2 + P)) -
          Real.sqrt (P * (1 - (Real.sqrt (σ ^ 2 / (1 + σ ^ 2 + P))) ^ 2 / σ ^ 2)))) ^ 2 := by
    ext P
    exact zeroCorrUpper_def σ P
  rw [heq]
  have hden_cont : Continuous (fun P : ℝ ↦ 1 + σ ^ 2 + P) := by fun_prop
  have hden_ne : 1 + σ ^ 2 + (0 : ℝ) ≠ 0 := by positivity
  have hA_cont : ContinuousAt (fun P : ℝ ↦ Real.sqrt (σ ^ 2 / (1 + σ ^ 2 + P))) 0 :=
    Real.continuous_sqrt.continuousAt.comp
      (ContinuousAt.div continuousAt_const hden_cont.continuousAt hden_ne)
  have hB_cont : ContinuousAt
      (fun P : ℝ ↦ Real.sqrt (P * (1 - (Real.sqrt (σ ^ 2 / (1 + σ ^ 2 + P))) ^ 2 / σ ^ 2))) 0 :=
    Real.continuous_sqrt.continuousAt.comp
      (continuousAt_id.mul (continuousAt_const.sub ((hA_cont.pow 2).div_const (σ ^ 2))))
  have hmax0 : Continuous (fun y : ℝ ↦ max (0 : ℝ) y) := continuous_const.max continuous_id
  exact (hmax0.continuousAt.comp (hA_cont.sub hB_cont)).pow 2

private lemma witsenhausenLowerBound_le_zeroCorrUpper {σ P : ℝ} (hσ : 0 < σ) (hP : 0 ≤ P) :
    witsenhausenLowerBound σ P ≤ zeroCorrUpper σ P := by
  rw [witsenhausenLowerBound_def]
  have hbdd_below :
      BddBelow (lowerBoundAtCorr σ P 0 '' Set.Icc (-σ * Real.sqrt P) (σ * Real.sqrt P)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨s, _, rfl⟩
    exact lowerBoundAtCorr_nonneg σ P 0 s
  have hprod : 0 ≤ σ * Real.sqrt P := mul_nonneg hσ.le (Real.sqrt_nonneg P)
  have hmem : lowerBoundAtCorr σ P 0 0 ∈
      lowerBoundAtCorr σ P 0 '' Set.Icc (-σ * Real.sqrt P) (σ * Real.sqrt P) :=
    ⟨0, ⟨by linarith, hprod⟩, rfl⟩
  refine le_trans (csInf_le hbdd_below hmem) ?_
  rw [lowerBoundAtCorr_def]
  have hne : (lowerBoundTerm σ P 0 0 '' Set.Ioi 0).Nonempty :=
    ⟨lowerBoundTerm σ P 0 0 1, 1, zero_lt_one, rfl⟩
  refine csSup_le hne ?_
  rintro _ ⟨γ, hγ : 0 < γ, rfl⟩
  rw [lowerBoundTerm_def, zeroCorrUpper_def]
  simp only [mul_zero, Real.rpow_zero, mul_one, sub_zero, add_zero]
  set A := Real.sqrt (σ ^ 2 / (1 + σ ^ 2 + P))
  set B := Real.sqrt ((1 - γ) ^ 2 * σ ^ 2 + γ ^ 2 * P)
  have hden_pos : 0 < 1 + σ ^ 2 + P := by positivity
  have hA_sq : A ^ 2 = σ ^ 2 / (1 + σ ^ 2 + P) := Real.sq_sqrt (by positivity)
  have h1mA : 1 - A ^ 2 / σ ^ 2 = (σ ^ 2 + P) / (1 + σ ^ 2 + P) := by
    rw [hA_sq, div_div, one_sub_div (mul_ne_zero hden_pos.ne' (pow_ne_zero 2 hσ.ne')),
      div_eq_div_iff (mul_ne_zero hden_pos.ne' (pow_ne_zero 2 hσ.ne')) hden_pos.ne']
    ring
  have h1mA_nonneg : 0 ≤ 1 - A ^ 2 / σ ^ 2 := by
    rw [h1mA]
    positivity
  rcases le_or_gt (A - B) 0 with hAB | hAB
  · rw [max_eq_left hAB]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    positivity
  · rw [max_eq_right hAB.le]
    set u := γ⁻¹
    have hu_pos : 0 < u := inv_pos.mpr hγ
    have huB : u * B = Real.sqrt ((u - 1) ^ 2 * σ ^ 2 + P) := by
      have hid : u ^ 2 * ((1 - γ) ^ 2 * σ ^ 2 + γ ^ 2 * P) = (u - 1) ^ 2 * σ ^ 2 + P := by
        dsimp only [u]
        calc γ⁻¹ ^ 2 * ((1 - γ) ^ 2 * σ ^ 2 + γ ^ 2 * P)
            = (γ⁻¹ * (1 - γ)) ^ 2 * σ ^ 2 + (γ⁻¹ * γ) ^ 2 * P := by ring
          _ = (γ⁻¹ - 1) ^ 2 * σ ^ 2 + P := by
              rw [mul_sub, mul_one, inv_mul_cancel₀ hγ.ne', one_pow, one_mul]
      calc u * B = Real.sqrt (u ^ 2) * B := by rw [Real.sqrt_sq hu_pos.le]
        _ = Real.sqrt (u ^ 2 * ((1 - γ) ^ 2 * σ ^ 2 + γ ^ 2 * P)) :=
            (Real.sqrt_mul (sq_nonneg u) _).symm
        _ = Real.sqrt ((u - 1) ^ 2 * σ ^ 2 + P) := by rw [hid]
    have hcs_sq :
        ((u - 1) * A + Real.sqrt (P * (1 - A ^ 2 / σ ^ 2))) ^ 2 +
          ((u - 1) * σ * Real.sqrt (1 - A ^ 2 / σ ^ 2) - Real.sqrt P * A / σ) ^ 2 =
        (u - 1) ^ 2 * σ ^ 2 + P := by
      have hsq1 : Real.sqrt (P * (1 - A ^ 2 / σ ^ 2)) ^ 2 = P * (1 - A ^ 2 / σ ^ 2) :=
        Real.sq_sqrt (mul_nonneg hP h1mA_nonneg)
      have hsq2 : Real.sqrt (1 - A ^ 2 / σ ^ 2) ^ 2 = 1 - A ^ 2 / σ ^ 2 :=
        Real.sq_sqrt h1mA_nonneg
      have hsqP : Real.sqrt P ^ 2 = P := Real.sq_sqrt hP
      have hmul_sqrt :
          Real.sqrt (1 - A ^ 2 / σ ^ 2) * Real.sqrt P = Real.sqrt (P * (1 - A ^ 2 / σ ^ 2)) := by
        rw [mul_comm, ← Real.sqrt_mul hP]
      have hσne : σ ≠ 0 := hσ.ne'
      have hσ2_cancel : σ ^ 2 * (A ^ 2 / σ ^ 2) = A ^ 2 :=
        mul_div_cancel₀ _ (pow_ne_zero 2 hσne)
      have hσ_cancel : σ * (Real.sqrt P * A / σ) = Real.sqrt P * A :=
        mul_div_cancel₀ _ hσne
      calc ((u - 1) * A + Real.sqrt (P * (1 - A ^ 2 / σ ^ 2))) ^ 2 +
            ((u - 1) * σ * Real.sqrt (1 - A ^ 2 / σ ^ 2) - Real.sqrt P * A / σ) ^ 2
          = (u - 1) ^ 2 * A ^ 2 +
              2 * (u - 1) * A * Real.sqrt (P * (1 - A ^ 2 / σ ^ 2)) +
              Real.sqrt (P * (1 - A ^ 2 / σ ^ 2)) ^ 2 +
              (u - 1) ^ 2 * σ ^ 2 * Real.sqrt (1 - A ^ 2 / σ ^ 2) ^ 2 -
              2 * (u - 1) * Real.sqrt (1 - A ^ 2 / σ ^ 2) * (σ * (Real.sqrt P * A / σ)) +
              Real.sqrt P ^ 2 * (A ^ 2 / σ ^ 2) := by ring
        _ = (u - 1) ^ 2 * A ^ 2 +
              2 * (u - 1) * A * Real.sqrt (P * (1 - A ^ 2 / σ ^ 2)) +
              P * (1 - A ^ 2 / σ ^ 2) +
              (u - 1) ^ 2 * (σ ^ 2 - σ ^ 2 * (A ^ 2 / σ ^ 2)) -
              2 * (u - 1) * A * (Real.sqrt (1 - A ^ 2 / σ ^ 2) * Real.sqrt P) +
              P * (A ^ 2 / σ ^ 2) := by
            rw [hsq1, hsq2, hsqP, hσ_cancel]
            ring
        _ = (u - 1) ^ 2 * σ ^ 2 + P := by
            rw [hσ2_cancel, hmul_sqrt]
            ring
    have hcs : (u - 1) * A + Real.sqrt (P * (1 - A ^ 2 / σ ^ 2)) ≤ u * B := by
      rw [huB]
      refine Real.le_sqrt_of_sq_le ?_
      linarith [sq_nonneg ((u - 1) * σ * Real.sqrt (1 - A ^ 2 / σ ^ 2) - Real.sqrt P * A / σ)]
    have huAB : u * (A - B) ≤ max 0 (A - Real.sqrt (P * (1 - A ^ 2 / σ ^ 2))) :=
      le_trans (by linarith) (le_max_right _ _)
    have hsq_le : (u * (A - B)) ^ 2 ≤
        (max 0 (A - Real.sqrt (P * (1 - A ^ 2 / σ ^ 2)))) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hu_pos.le hAB.le) huAB 2
    have hrew : (1 / γ ^ 2) * (A - B) ^ 2 = (u * (A - B)) ^ 2 := by
      dsimp only [u]
      ring
    rw [hrew]
    exact hsq_le

/-- As the input power `P → 0^+`, the vector Witsenhausen lower bound converges to
`σ^2 / (σ^2 + 1)`. -/
theorem witsenhausenLowerBound_tendsto_zero_power {σ : ℝ} (hσ : 0 < σ) :
    Filter.Tendsto (fun P ↦ witsenhausenLowerBound σ P)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (σ ^ 2 / (σ ^ 2 + 1))) := by
  have hgs_val : groverSahaiLowerBound σ 0 = σ ^ 2 / (σ ^ 2 + 1) := by
    rw [groverSahaiLowerBound_def]
    simp only [add_zero, Real.sqrt_zero, mul_zero, sub_zero]
    rw [max_eq_right (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]
  have huc_val : zeroCorrUpper σ 0 = σ ^ 2 / (σ ^ 2 + 1) := by
    dsimp only [zeroCorrUpper]
    simp only [add_zero, zero_mul, Real.sqrt_zero, sub_zero]
    rw [max_eq_right (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity), add_comm 1 (σ ^ 2)]
  have hgs_tendsto :
      Filter.Tendsto (fun P ↦ groverSahaiLowerBound σ P)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (σ ^ 2 / (σ ^ 2 + 1))) := by
    rw [← hgs_val]
    exact (continuousAt_groverSahaiLowerBound hσ).tendsto.mono_left nhdsWithin_le_nhds
  have huc_tendsto :
      Filter.Tendsto (fun P ↦ zeroCorrUpper σ P)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (σ ^ 2 / (σ ^ 2 + 1))) := by
    rw [← huc_val]
    exact (continuousAt_zeroCorrUpper hσ).tendsto.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hgs_tendsto huc_tendsto ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with P hP
    exact groverSahaiLowerBound_le_witsenhausenLowerBound hσ (le_of_lt hP)
  · filter_upwards [self_mem_nhdsWithin] with P hP
    exact witsenhausenLowerBound_le_zeroCorrUpper hσ (le_of_lt hP)

end Papers.arxiv_1003_0520
