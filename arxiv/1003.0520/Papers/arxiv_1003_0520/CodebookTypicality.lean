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
public import Papers.arxiv_1003_0520.Diagonalization
public import Papers.arxiv_1003_0520.GaussianTypicality

import Papers.arxiv_1003_0520.Analysis
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Probability.Independence.Basic

/-!
# Linear-plus-DPC Codebook, Typicality Sets, and Likelihood-Ratio Bounds

This module defines the Linear-plus-Dirty-Paper-Coding (Linear+DPC) random codebook ensemble,
encoder/decoder typicality events, power-slack continuity, and finite-blocklength Gaussian
likelihood-ratio bounds used in Section 3 of Grover, Wagner, and Sahai (2010), formalized in
standard Lean axioms.

## Main declarations

- `Papers.«arxiv-1003.0520».CodebookSpace`, `Papers.«arxiv-1003.0520».codebookMeasure`: random
  DPC codebook space and i.i.d. Gaussian codebook measure.
- `Papers.«arxiv-1003.0520».dpcEnc`, `Papers.«arxiv-1003.0520».dpcDec`: Linear+DPC encoder and
  joint-typicality decoder, with measurability and per-message power bounds.
- `Papers.«arxiv-1003.0520».enc_typical_prob_bounds`,
  `Papers.«arxiv-1003.0520».dec_typical_prob_upper`,
  `Papers.«arxiv-1003.0520».channel_noise_good_prob`: finite-blocklength typicality probability
  and distortion bounds.

## Source correspondence

In `InfoEmbeddingITTransFeb25.tex` (`arXiv:1003.0520v1`):
- Section 3.2 (Eq. (28), lines 353–367): Linear+DPC encoder/decoder construction, covering and
  packing typicality probabilities, and MMSE estimation error bounds.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Set
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace Papers.arxiv_1003_0520

/-! ### Linear-plus-DPC parameters, normal equations, and power-slack continuity -/

section DPCAlgebra

/-- Linear host-scaling coefficient `√P_lin / σ`. -/
noncomputable def linScale (σ P_lin : ℝ) : ℝ :=
  Real.sqrt P_lin / σ

/-- Residual host standard deviation `σ (1 - √P_lin / σ)`. -/
noncomputable def tildeSigma (σ P_lin : ℝ) : ℝ :=
  σ * (1 - linScale σ P_lin)

/-- Equivalence `tildeSigma^2 = scaledHostVar`. -/
theorem tildeSigma_sq_eq (σ P_lin : ℝ) :
    tildeSigma σ P_lin ^ 2 = scaledHostVar σ P_lin := by
  dsimp only [tildeSigma, linScale]
  rw [scaledHostVar_def]
  ring

/-- Identity `(linScale * σ)^2 = P_lin`. -/
theorem linScale_sq_mul_sq {σ P_lin : ℝ} (hσ : 0 < σ) (hPlin : 0 ≤ P_lin) :
    (linScale σ P_lin * σ) ^ 2 = P_lin := by
  dsimp only [linScale]
  rw [div_mul_cancel₀ _ hσ.ne', Real.sq_sqrt hPlin]

/-- Residual host variance `σ_tilde^2` as `ℝ≥0`. -/
noncomputable def varS (σ P_lin : ℝ) : ℝ≥0 :=
  ⟨tildeSigma σ P_lin ^ 2, sq_nonneg _⟩

/-- Auxiliary DPC innovation variance `p` as `ℝ≥0`. -/
noncomputable def varU (p : ℝ) (hp : 0 ≤ p) : ℝ≥0 :=
  ⟨p, hp⟩

/-- Auxiliary random variable variance `p + α^2 σ_tilde^2`. -/
noncomputable def varV (σ P_lin p α : ℝ) (hp : 0 ≤ p) : ℝ≥0 :=
  ⟨p + α ^ 2 * tildeSigma σ P_lin ^ 2, by positivity⟩

/-- Channel output variance `σ_tilde^2 + p + 1`. -/
noncomputable def varY (σ P_lin p : ℝ) (hp : 0 ≤ p) : ℝ≥0 :=
  ⟨tildeSigma σ P_lin ^ 2 + p + 1, by positivity⟩

/-- Covariance `Cov(V, Y) = p + α σ_tilde^2`. -/
noncomputable def covVY (σ P_lin p α : ℝ) : ℝ :=
  p + α * tildeSigma σ P_lin ^ 2

/-- Explicit expansion of `dpcDenom` in terms of `tildeSigma`. -/
theorem dpcDenom_eq_explicit (σ P_lin p α : ℝ) :
    dpcDenom σ P_lin p α =
      p * tildeSigma σ P_lin ^ 2 * (1 - α) ^ 2 + p + α ^ 2 * tildeSigma σ P_lin ^ 2 := by
  rw [dpcDenom_def, tildeSigma_sq_eq]

/-- Nonnegativity of `dpcDenom` for `p ≥ 0`. -/
theorem dpcDenom_nonneg_of_nonneg {σ P_lin p : ℝ} (hp : 0 ≤ p) (α : ℝ) :
    0 ≤ dpcDenom σ P_lin p α := by
  rw [dpcDenom_eq_explicit]
  positivity

/-- Coercion of `varV` to `ℝ`. -/
theorem varV_coe (σ P_lin p α : ℝ) (hp : 0 ≤ p) :
    (varV σ P_lin p α hp : ℝ) = p + α ^ 2 * tildeSigma σ P_lin ^ 2 := rfl

/-- Strict positivity of `varV` for `p > 0`. -/
theorem varV_pos {σ P_lin p : ℝ} (hp : 0 < p) (α : ℝ) :
    0 < (varV σ P_lin p α hp.le : ℝ) := by
  rw [varV_coe]; positivity

/-- Strict positivity of `varY` for `p > 0`. -/
theorem varY_pos {σ P_lin p : ℝ} (hp : 0 < p) :
    0 < (varY σ P_lin p hp.le : ℝ) := by
  change 0 < tildeSigma σ P_lin ^ 2 + p + 1
  positivity

/-- Regression coefficient `Cov(V, Y) / Var(V)`. -/
noncomputable def rhoVY (σ P_lin p α : ℝ) (hp : 0 ≤ p) : ℝ :=
  covVY σ P_lin p α / (varV σ P_lin p α hp : ℝ)

/-- Conditional variance `Var(Y | V)` as `ℝ≥0`. -/
noncomputable def varPerp (σ P_lin p α : ℝ) (hp : 0 ≤ p) : ℝ≥0 :=
  ⟨dpcDenom σ P_lin p α / (varV σ P_lin p α hp : ℝ),
    div_nonneg (dpcDenom_nonneg_of_nonneg hp α) (varV σ P_lin p α hp).2⟩

/-- Regression coefficient `Cov(V, Y) / Var(Y)`. -/
noncomputable def rhoYV (σ P_lin p α : ℝ) (hp : 0 ≤ p) : ℝ :=
  covVY σ P_lin p α / (varY σ P_lin p hp : ℝ)

/-- Conditional variance `Var(V | Y)` as `ℝ≥0`. -/
noncomputable def varVgY (σ P_lin p α : ℝ) (hp : 0 ≤ p) : ℝ≥0 :=
  ⟨dpcDenom σ P_lin p α / (varY σ P_lin p hp : ℝ),
    div_nonneg (dpcDenom_nonneg_of_nonneg hp α) (varY σ P_lin p hp).2⟩

/-- Strict positivity of `varPerp` for `p > 0`. -/
theorem varPerp_pos {σ P_lin p : ℝ} (hp : 0 < p) (α : ℝ) :
    0 < (varPerp σ P_lin p α hp.le : ℝ) :=
  div_pos (dpcDenom_pos hp α) (varV_pos hp α)

/-- Strict positivity of `varVgY` for `p > 0`. -/
theorem varVgY_pos {σ P_lin p : ℝ} (hp : 0 < p) (α : ℝ) :
    0 < (varVgY σ P_lin p α hp.le : ℝ) :=
  div_pos (dpcDenom_pos hp α) (varY_pos hp)

/-- MMSE estimator coefficient on `V^m`. -/
noncomputable def estCoeffV (σ P_lin p α : ℝ) : ℝ :=
  covVY σ P_lin p α / dpcDenom σ P_lin p α

/-- MMSE estimator coefficient on `Y^m`. -/
noncomputable def estCoeffY (σ P_lin p α : ℝ) : ℝ :=
  p * tildeSigma σ P_lin ^ 2 * (1 - α) ^ 2 / dpcDenom σ P_lin p α

/-- Determinant identity `Var(V) Var(Y) - Cov(V, Y)^2 = dpcDenom`. -/
theorem det_cov_eq_dpcDenom {σ P_lin p : ℝ} (hp : 0 ≤ p) (α : ℝ) :
    (varV σ P_lin p α hp : ℝ) * (varY σ P_lin p hp : ℝ) - covVY σ P_lin p α ^ 2 =
      dpcDenom σ P_lin p α := by
  rw [dpcDenom_eq_explicit]
  change (p + α ^ 2 * tildeSigma σ P_lin ^ 2) * (tildeSigma σ P_lin ^ 2 + p + 1) -
    (p + α * tildeSigma σ P_lin ^ 2) ^ 2 = _
  ring

/-- Joint Gaussian quadratic form identity for `(V, Y)`. -/
theorem quad_form_joint_VY {m : ℕ} {σ P_lin p : ℝ} (hp : 0 < p) (α : ℝ)
    (v y : EuclideanSpace ℝ (Fin m)) :
    ‖y - rhoVY σ P_lin p α hp.le • v‖ ^ 2 / (varPerp σ P_lin p α hp.le : ℝ) +
        ‖v‖ ^ 2 / (varV σ P_lin p α hp.le : ℝ) =
      ‖v - rhoYV σ P_lin p α hp.le • y‖ ^ 2 / (varVgY σ P_lin p α hp.le : ℝ) +
        ‖y‖ ^ 2 / (varY σ P_lin p hp.le : ℝ) := by
  have hvV : (varV σ P_lin p α hp.le : ℝ) ≠ 0 := (varV_pos hp α).ne'
  have hvY : (varY σ P_lin p hp.le : ℝ) ≠ 0 := (varY_pos hp).ne'
  have hD : dpcDenom σ P_lin p α ≠ 0 := (dpcDenom_pos hp α).ne'
  have hdet := det_cov_eq_dpcDenom (σ := σ) (P_lin := P_lin) hp.le α
  have hnorm1 : ‖y - rhoVY σ P_lin p α hp.le • v‖ ^ 2 =
      ‖y‖ ^ 2 - 2 * rhoVY σ P_lin p α hp.le * ⟪v, y⟫ +
        rhoVY σ P_lin p α hp.le ^ 2 * ‖v‖ ^ 2 := by
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_comm]
    ring
  have hnorm2 : ‖v - rhoYV σ P_lin p α hp.le • y‖ ^ 2 =
      ‖v‖ ^ 2 - 2 * rhoYV σ P_lin p α hp.le * ⟪v, y⟫ +
        rhoYV σ P_lin p α hp.le ^ 2 * ‖y‖ ^ 2 := by
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  rw [hnorm1, hnorm2]
  change (‖y‖ ^ 2 - 2 * (covVY σ P_lin p α / (varV σ P_lin p α hp.le : ℝ)) * ⟪v, y⟫ +
      (covVY σ P_lin p α / (varV σ P_lin p α hp.le : ℝ)) ^ 2 * ‖v‖ ^ 2) /
      (dpcDenom σ P_lin p α / (varV σ P_lin p α hp.le : ℝ)) +
      ‖v‖ ^ 2 / (varV σ P_lin p α hp.le : ℝ) =
    (‖v‖ ^ 2 - 2 * (covVY σ P_lin p α / (varY σ P_lin p hp.le : ℝ)) * ⟪v, y⟫ +
      (covVY σ P_lin p α / (varY σ P_lin p hp.le : ℝ)) ^ 2 * ‖y‖ ^ 2) /
      (dpcDenom σ P_lin p α / (varY σ P_lin p hp.le : ℝ)) +
      ‖y‖ ^ 2 / (varY σ P_lin p hp.le : ℝ)
  field_simp [hvV, hvY, hD]
  rw [← hdet]
  ring

/-- Residual variance decomposition of `Y - ρ V`. -/
theorem varPerp_eq_comb {σ P_lin p : ℝ} (hσ : 0 < σ) (hp : 0 < p) (α : ℝ) :
    ((1 - rhoVY σ P_lin p α hp.le * α) * (1 - linScale σ P_lin)) ^ 2 * σ ^ 2 +
        (1 - rhoVY σ P_lin p α hp.le) ^ 2 * p + 1 =
      (varPerp σ P_lin p α hp.le : ℝ) := by
  have hvV : (varV σ P_lin p α hp.le : ℝ) ≠ 0 := (varV_pos hp α).ne'
  have hts : ((1 - rhoVY σ P_lin p α hp.le * α) * (1 - linScale σ P_lin)) ^ 2 * σ ^ 2 =
      (1 - rhoVY σ P_lin p α hp.le * α) ^ 2 * tildeSigma σ P_lin ^ 2 := by
    dsimp only [tildeSigma]; ring
  rw [hts]
  change (1 - (covVY σ P_lin p α / (varV σ P_lin p α hp.le : ℝ)) * α) ^ 2 *
      tildeSigma σ P_lin ^ 2 +
    (1 - covVY σ P_lin p α / (varV σ P_lin p α hp.le : ℝ)) ^ 2 * p + 1 =
    dpcDenom σ P_lin p α / (varV σ P_lin p α hp.le : ℝ)
  have _ := hσ
  field_simp [hvV]
  rw [dpcDenom_eq_explicit]
  change ((p + α ^ 2 * tildeSigma σ P_lin ^ 2) - (p + α * tildeSigma σ P_lin ^ 2) * α) ^ 2 *
        tildeSigma σ P_lin ^ 2 +
      ((p + α ^ 2 * tildeSigma σ P_lin ^ 2) - (p + α * tildeSigma σ P_lin ^ 2)) ^ 2 * p +
      (p + α ^ 2 * tildeSigma σ P_lin ^ 2) ^ 2 =
    (p + α ^ 2 * tildeSigma σ P_lin ^ 2) *
      (p * tildeSigma σ P_lin ^ 2 * (1 - α) ^ 2 + p + α ^ 2 * tildeSigma σ P_lin ^ 2)
  ring

/-- Linear decomposition of the MMSE reconstruction error `X - X_hat`. -/
theorem est_error_decomp {m : ℕ} (σ P_lin p α : ℝ) (s u z : EuclideanSpace ℝ (Fin m)) :
    let s_tilde := (1 - linScale σ P_lin) • s
    let v := α • s_tilde + u
    let y := s_tilde + u + z
    (s_tilde + u) - (estCoeffV σ P_lin p α • v + estCoeffY σ P_lin p α • y) =
      ((1 - α * estCoeffV σ P_lin p α - estCoeffY σ P_lin p α) * (1 - linScale σ P_lin)) • s +
        (1 - estCoeffV σ P_lin p α - estCoeffY σ P_lin p α) • u - estCoeffY σ P_lin p α • z := by
  dsimp only; module

/-- Variance decomposition of the Linear+DPC MMSE distortion. -/
theorem dpcDistortion_eq_comb {σ P_lin p : ℝ} (hp : 0 < p) (α : ℝ) :
    ((1 - α * estCoeffV σ P_lin p α - estCoeffY σ P_lin p α) * (1 - linScale σ P_lin)) ^ 2 *
        σ ^ 2 +
      (1 - estCoeffV σ P_lin p α - estCoeffY σ P_lin p α) ^ 2 * p +
      estCoeffY σ P_lin p α ^ 2 * 1 = dpcDistortion σ P_lin p α := by
  have hD : dpcDenom σ P_lin p α ≠ 0 := (dpcDenom_pos hp α).ne'
  have hts :
      ((1 - α * estCoeffV σ P_lin p α - estCoeffY σ P_lin p α) * (1 - linScale σ P_lin)) ^ 2 *
        σ ^ 2 =
      (1 - α * estCoeffV σ P_lin p α - estCoeffY σ P_lin p α) ^ 2 * tildeSigma σ P_lin ^ 2 := by
    dsimp only [tildeSigma]; ring
  rw [hts, dpcDistortion_def, ← tildeSigma_sq_eq]
  dsimp only [estCoeffV, estCoeffY, covVY]; field_simp [hD]; rw [dpcDenom_eq_explicit]; ring

/-- Exponential identity `2^{2 R_DPC} = p · Var(Y) / D_DPC`. -/
theorem dpcRate_rpow_eq {σ P_lin p : ℝ} (hp : 0 < p) (α : ℝ) :
    (2 : ℝ) ^ (2 * dpcRate σ P_lin p α) =
      p * (varY σ P_lin p hp.le : ℝ) / dpcDenom σ P_lin p α := by
  rw [dpcRate_def]
  have h2 : 2 * ((1 / 2) * Real.logb 2
      (p * (p + scaledHostVar σ P_lin + 1) / dpcDenom σ P_lin p α)) =
      Real.logb 2 (p * (p + scaledHostVar σ P_lin + 1) / dpcDenom σ P_lin p α) := by ring
  rw [h2]
  have hpos : 0 < p * (p + scaledHostVar σ P_lin + 1) / dpcDenom σ P_lin p α :=
    div_pos (mul_pos hp (by linarith [scaledHostVar_nonneg σ P_lin])) (dpcDenom_pos hp α)
  rw [Real.rpow_logb zero_lt_two one_lt_two.ne' hpos, ← tildeSigma_sq_eq σ P_lin]
  change p * (p + tildeSigma σ P_lin ^ 2 + 1) / dpcDenom σ P_lin p α =
    p * (tildeSigma σ P_lin ^ 2 + p + 1) / dpcDenom σ P_lin p α
  ring

/-- Continuity of `dpcRate` and `dpcDistortion` below `P_dpc`. -/
theorem exists_sub_dpc_power {σ P_lin P_dpc α R ε : ℝ}
    (hPdpc : 0 < P_dpc) (hR : R < dpcRate σ P_lin P_dpc α) (hε : 0 < ε) :
    ∃ p : ℝ, 0 < p ∧ p < P_dpc ∧ R < dpcRate σ P_lin p α ∧
      dpcDistortion σ P_lin p α < dpcDistortion σ P_lin P_dpc α + ε := by
  have hden_cont : Continuous (fun p : ℝ ↦ dpcDenom σ P_lin p α) := by
    have heq : (fun p : ℝ ↦ dpcDenom σ P_lin p α) = fun p : ℝ ↦
        p * scaledHostVar σ P_lin * (1 - α) ^ 2 + p + α ^ 2 * scaledHostVar σ P_lin := by
      ext p; exact dpcDenom_def σ P_lin p α
    rw [heq]; fun_prop
  have hden_pos := dpcDenom_pos (σ := σ) (P_lin := P_lin) hPdpc α
  have hnum_cont : Continuous (fun p : ℝ ↦ p * (p + scaledHostVar σ P_lin + 1)) := by fun_prop
  have hquot_cont : ContinuousAt
      (fun p : ℝ ↦ p * (p + scaledHostVar σ P_lin + 1) / dpcDenom σ P_lin p α) P_dpc :=
    hnum_cont.continuousAt.div hden_cont.continuousAt hden_pos.ne'
  have hquot_pos : 0 < P_dpc * (P_dpc + scaledHostVar σ P_lin + 1) / dpcDenom σ P_lin P_dpc α :=
    div_pos (mul_pos hPdpc (by linarith [scaledHostVar_nonneg σ P_lin])) hden_pos
  have hlog_cont : ContinuousAt (fun x : ℝ ↦ Real.logb 2 x)
      (P_dpc * (P_dpc + scaledHostVar σ P_lin + 1) / dpcDenom σ P_lin P_dpc α) := by
    have heq : (fun x : ℝ ↦ Real.logb 2 x) = fun x : ℝ ↦ Real.log x / Real.log 2 := by ext x; rfl
    rw [heq]; exact (Real.continuousAt_log hquot_pos.ne').div_const _
  have hrate_cont : ContinuousAt (fun p : ℝ ↦ dpcRate σ P_lin p α) P_dpc := by
    have heq : (fun p : ℝ ↦ dpcRate σ P_lin p α) = fun p : ℝ ↦
        (1 / 2) * Real.logb 2 (p * (p + scaledHostVar σ P_lin + 1) / dpcDenom σ P_lin p α) := by
      ext p; exact dpcRate_def σ P_lin p α
    rw [heq]; exact continuousAt_const.mul
      (ContinuousAt.comp (g := fun x : ℝ ↦ Real.logb 2 x) hlog_cont hquot_cont)
  have hdist_cont : ContinuousAt (fun p : ℝ ↦ dpcDistortion σ P_lin p α) P_dpc := by
    have heq : (fun p : ℝ ↦ dpcDistortion σ P_lin p α) = fun p : ℝ ↦
        p * scaledHostVar σ P_lin * (1 - α) ^ 2 / dpcDenom σ P_lin p α := by
      ext p; exact dpcDistortion_def σ P_lin p α
    rw [heq]
    exact (by fun_prop : Continuous fun p : ℝ ↦ p * scaledHostVar σ P_lin * (1 - α) ^ 2)
      |>.continuousAt.div hden_cont.continuousAt hden_pos.ne'
  have hev1 : ∀ᶠ p : ℝ in 𝓝 P_dpc, R < dpcRate σ P_lin p α :=
    hrate_cont.eventually (Ioi_mem_nhds hR)
  have hev2 : ∀ᶠ p : ℝ in 𝓝 P_dpc, dpcDistortion σ P_lin p α < dpcDistortion σ P_lin P_dpc α + ε :=
    hdist_cont.eventually (Iio_mem_nhds (by linarith))
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.eventually_nhds_iff.mp
    (hev1.and (hev2.and (Ioi_mem_nhds hPdpc)))
  let p := P_dpc - min (P_dpc / 2) (δ / 2)
  have hp_dist : dist p P_dpc < δ := by
    rw [Real.dist_eq]
    have hmin_pos : 0 < min (P_dpc / 2) (δ / 2) := lt_min (half_pos hPdpc) (half_pos hδ_pos)
    have hmin_le : min (P_dpc / 2) (δ / 2) ≤ δ / 2 := min_le_right _ _
    have habs : |p - P_dpc| = min (P_dpc / 2) (δ / 2) := by
      dsimp only [p]
      rw [show P_dpc - min (P_dpc / 2) (δ / 2) - P_dpc = -min (P_dpc / 2) (δ / 2) by ring,
        abs_neg, abs_of_pos hmin_pos]
    linarith
  have hp_lt : p < P_dpc := by
    dsimp only [p]; linarith [lt_min (half_pos hPdpc) (half_pos hδ_pos)]
  obtain ⟨hr1, hr2, hr3⟩ := hδ_ball hp_dist
  exact ⟨p, hr3, hp_lt, hr1, hr2⟩

end DPCAlgebra

/-! ### Typicality sets, random codebook encoder/decoder, and pointwise bounds -/

section DPCCodebookAndTypicality

/-- Random DPC codebook space `(Fin A → Fin L → ℝ^m)`. -/
abbrev CodebookSpace (m A L : ℕ) : Type := Fin A → Fin L → EuclideanSpace ℝ (Fin m)

/-- Product i.i.d. Gaussian codebook measure over `CodebookSpace m A L`. -/
noncomputable def codebookMeasure (m A L : ℕ) (v_V : ℝ≥0) : Measure (CodebookSpace m A L) :=
  Measure.pi fun _ : Fin A ↦ Measure.pi fun _ : Fin L ↦ iidGaussian m v_V

/-- Definitional unfolding of `codebookMeasure`. -/
theorem codebookMeasure_def (m A L : ℕ) (v_V : ℝ≥0) :
    codebookMeasure m A L v_V =
      Measure.pi fun _ : Fin A ↦ Measure.pi fun _ : Fin L ↦ iidGaussian m v_V := rfl

/-- `codebookMeasure` is a probability measure. -/
instance instIsProbabilityMeasureCodebookMeasure (m A L : ℕ) (v_V : ℝ≥0) :
    IsProbabilityMeasure (codebookMeasure m A L v_V) := by
  rw [codebookMeasure_def]; infer_instance

/-- Typicality event for the host vector `S^m`. -/
def IsGoodHost (m : ℕ) (σ δ : ℝ) (s : EuclideanSpace ℝ (Fin m)) : Prop :=
  |‖s‖ ^ 2 - (m : ℝ) * σ ^ 2| ≤ (m : ℝ) * δ

/-- Definitional equivalence for `IsGoodHost`. -/
theorem isGoodHost_iff (m : ℕ) (σ δ : ℝ) (s : EuclideanSpace ℝ (Fin m)) :
    IsGoodHost m σ δ s ↔ |‖s‖ ^ 2 - (m : ℝ) * σ ^ 2| ≤ (m : ℝ) * δ := Iff.rfl

/-- Joint typicality event for `(S^m, V^m)` at the DPC encoder. -/
noncomputable def IsEncTypical (m : ℕ) (σ P_lin p α δ : ℝ)
    (s v : EuclideanSpace ℝ (Fin m)) : Prop :=
  let u := v - α • ((1 - linScale σ P_lin) • s)
  |‖u‖ ^ 2 - (m : ℝ) * p| ≤ (m : ℝ) * δ ∧ |⟪s, u⟫| ≤ (m : ℝ) * δ

/-- Typicality event for the channel noise `Z^m` given `(S^m, V^m)`. -/
noncomputable def IsGoodChannelNoise (m : ℕ) (σ P_lin p α δ : ℝ) (hp : 0 ≤ p)
    (s v z : EuclideanSpace ℝ (Fin m)) : Prop :=
  let s_tilde := (1 - linScale σ P_lin) • s
  let u := v - α • s_tilde
  let ρ := rhoVY σ P_lin p α hp
  let a_err := (1 - α * estCoeffV σ P_lin p α - estCoeffY σ P_lin p α) * (1 - linScale σ P_lin)
  let b_err := 1 - estCoeffV σ P_lin p α - estCoeffY σ P_lin p α
  |‖z‖ ^ 2 - (m : ℝ) * 1| ≤ (m : ℝ) * δ ∧
  |⟪s_tilde + u, z⟫| ≤ (m : ℝ) * δ ∧
  |⟪(1 - ρ * α) • s_tilde + (1 - ρ) • u, z⟫| ≤ (m : ℝ) * δ ∧
  |⟪a_err • s + b_err • u, z⟫| ≤ (m : ℝ) * δ

/-- Typicality slack constant for `‖V‖^2`. -/
noncomputable def scaleKV (σ P_lin α : ℝ) : ℝ :=
  (α * (1 - linScale σ P_lin)) ^ 2 + 2 * |α * (1 - linScale σ P_lin)| + 1

/-- Typicality slack constant for `‖Y‖^2`. -/
noncomputable def scaleKY (σ P_lin : ℝ) : ℝ :=
  ((1 - linScale σ P_lin) ^ 2 + 2 * |1 - linScale σ P_lin| + 1) + 3

/-- Typicality slack constant for `‖Y - ρ V‖^2`. -/
noncomputable def scaleKPerp (σ P_lin p α : ℝ) (hp : 0 ≤ p) : ℝ :=
  let ρ := rhoVY σ P_lin p α hp
  let g1 := (1 - ρ * α) * (1 - linScale σ P_lin)
  let g2 := 1 - ρ
  (g1 ^ 2 + 2 * |g1 * g2| + g2 ^ 2) + 3

/-- Distortion slack constant for Linear+DPC typicality. -/
noncomputable def scaleKDist (σ P_lin p α : ℝ) : ℝ :=
  let a_err := (1 - α * estCoeffV σ P_lin p α - estCoeffY σ P_lin p α) * (1 - linScale σ P_lin)
  let b_err := 1 - estCoeffV σ P_lin p α - estCoeffY σ P_lin p α
  let c_Y := estCoeffY σ P_lin p α
  (a_err ^ 2 + 2 * |a_err * b_err| + b_err ^ 2) + 2 * |c_Y| + c_Y ^ 2 + 1

/-- Strict positivity of `scaleKV`. -/
theorem scaleKV_pos (σ P_lin α : ℝ) : 0 < scaleKV σ P_lin α := by dsimp only [scaleKV]; positivity

/-- Strict positivity of `scaleKY`. -/
theorem scaleKY_pos (σ P_lin : ℝ) : 0 < scaleKY σ P_lin := by dsimp only [scaleKY]; positivity

/-- Strict positivity of `scaleKPerp`. -/
theorem scaleKPerp_pos (σ P_lin p α : ℝ) (hp : 0 ≤ p) : 0 < scaleKPerp σ P_lin p α hp := by
  dsimp only [scaleKPerp]; positivity

/-- Strict positivity of `scaleKDist`. -/
theorem scaleKDist_pos (σ P_lin p α : ℝ) : 0 < scaleKDist σ P_lin p α := by
  dsimp only [scaleKDist]; positivity

/-- Typicality event for the received channel output `Y^m`. -/
noncomputable def IsGoodY (m : ℕ) (σ P_lin p δ : ℝ) (hp : 0 ≤ p)
    (y : EuclideanSpace ℝ (Fin m)) : Prop :=
  |‖y‖ ^ 2 - (m : ℝ) * (varY σ P_lin p hp : ℝ)| ≤ (m : ℝ) * (scaleKY σ P_lin * δ)

/-- Joint typicality event for `(Y^m, V^m)` at the DPC decoder. -/
noncomputable def IsDecTypical (m : ℕ) (σ P_lin p α δ : ℝ) (hp : 0 ≤ p)
    (y v : EuclideanSpace ℝ (Fin m)) : Prop :=
  |‖v‖ ^ 2 - (m : ℝ) * (varV σ P_lin p α hp : ℝ)| ≤ (m : ℝ) * (scaleKV σ P_lin α * δ) ∧
  |‖y - rhoVY σ P_lin p α hp • v‖ ^ 2 - (m : ℝ) * (varPerp σ P_lin p α hp : ℝ)| ≤
    (m : ℝ) * (scaleKPerp σ P_lin p α hp * δ)

noncomputable instance instDecidableIsGoodHost (m : ℕ) (σ δ : ℝ)
    (s : EuclideanSpace ℝ (Fin m)) : Decidable (IsGoodHost m σ δ s) := Classical.propDecidable _

noncomputable instance instDecidableIsEncTypical (m : ℕ) (σ P_lin p α δ : ℝ)
    (s v : EuclideanSpace ℝ (Fin m)) : Decidable (IsEncTypical m σ P_lin p α δ s v) :=
  Classical.propDecidable _

noncomputable instance instDecidableIsGoodY (m : ℕ) (σ P_lin p δ : ℝ) (hp : 0 ≤ p)
    (y : EuclideanSpace ℝ (Fin m)) : Decidable (IsGoodY m σ P_lin p δ hp y) :=
  Classical.propDecidable _

noncomputable instance instDecidableIsDecTypical (m : ℕ) (σ P_lin p α δ : ℝ) (hp : 0 ≤ p)
    (y v : EuclideanSpace ℝ (Fin m)) : Decidable (IsDecTypical m σ P_lin p α δ hp y v) :=
  Classical.propDecidable _

noncomputable instance instDecidableIsGoodChannelNoise (m : ℕ) (σ P_lin p α δ : ℝ)
    (hp : 0 ≤ p) (s v z : EuclideanSpace ℝ (Fin m)) :
    Decidable (IsGoodChannelNoise m σ P_lin p α δ hp s v z) := Classical.propDecidable _

/-- Linear+DPC random-coding encoder. -/
noncomputable def dpcEnc (m A L : ℕ) (σ P_lin p α δ : ℝ)
    (C : CodebookSpace m A L) : Encoder m A :=
  fun js ↦
    let idx := pickNat L (fun l ↦
      IsGoodHost m σ δ js.2 ∧ IsEncTypical m σ P_lin p α δ js.2 (C js.1 l))
    if h : idx < L then
      (1 - linScale σ P_lin) • js.2 +
        (C js.1 ⟨idx, h⟩ - α • ((1 - linScale σ P_lin) • js.2))
    else js.2

/-- Pointwise evaluation of `dpcEnc`. -/
theorem dpcEnc_apply (m A L : ℕ) (σ P_lin p α δ : ℝ)
    (C : CodebookSpace m A L) (js : Fin A × EuclideanSpace ℝ (Fin m)) :
    dpcEnc m A L σ P_lin p α δ C js =
      let idx := pickNat L (fun l ↦
        IsGoodHost m σ δ js.2 ∧ IsEncTypical m σ P_lin p α δ js.2 (C js.1 l))
      if h : idx < L then
        (1 - linScale σ P_lin) • js.2 +
          (C js.1 ⟨idx, h⟩ - α • ((1 - linScale σ P_lin) • js.2))
      else js.2 := rfl

/-- Linear+DPC joint-typicality decoder. -/
noncomputable def dpcDec (m A L : ℕ) [NeZero A] (σ P_lin p α δ : ℝ) (hp : 0 ≤ p)
    (C : CodebookSpace m A L) : Decoder m A :=
  fun y ↦
    let idx := pickNat (A * L) (fun k ↦
      let p_idx := finProdFinEquiv.symm k
      IsDecTypical m σ P_lin p α δ hp y (C p_idx.1 p_idx.2))
    if h : idx < A * L then
      let p_idx := finProdFinEquiv.symm ⟨idx, h⟩
      (p_idx.1, estCoeffV σ P_lin p α • C p_idx.1 p_idx.2 + estCoeffY σ P_lin p α • y)
    else
      (⟨0, NeZero.pos A⟩, estCoeffY σ P_lin p α • y)

/-- Pointwise evaluation of `dpcDec`. -/
theorem dpcDec_apply (m A L : ℕ) [NeZero A] (σ P_lin p α δ : ℝ) (hp : 0 ≤ p)
    (C : CodebookSpace m A L) (y : EuclideanSpace ℝ (Fin m)) :
    dpcDec m A L σ P_lin p α δ hp C y =
      let idx := pickNat (A * L) (fun k ↦
        let p_idx := finProdFinEquiv.symm k
        IsDecTypical m σ P_lin p α δ hp y (C p_idx.1 p_idx.2))
      if h : idx < A * L then
        let p_idx := finProdFinEquiv.symm ⟨idx, h⟩
        (p_idx.1, estCoeffV σ P_lin p α • C p_idx.1 p_idx.2 + estCoeffY σ P_lin p α • y)
      else
        (⟨0, NeZero.pos A⟩, estCoeffY σ P_lin p α • y) := rfl

/-- Measurability of the host typicality set. -/
theorem measurableSet_isGoodHost (m : ℕ) (σ δ : ℝ) :
    MeasurableSet {s : EuclideanSpace ℝ (Fin m) | IsGoodHost m σ δ s} :=
  measurableSet_le
    (continuous_abs.comp ((continuous_norm.pow 2).sub continuous_const)).measurable
    measurable_const

/-- Joint measurability of the encoder typicality set. -/
theorem measurableSet_isEncTypical_prod (m : ℕ) (σ P_lin p α δ : ℝ) :
    MeasurableSet {q : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) |
      IsEncTypical m σ P_lin p α δ q.1 q.2} := by
  have hu : Continuous (fun q : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦
      q.2 - α • ((1 - linScale σ P_lin) • q.1)) :=
    continuous_snd.sub
      ((continuous_const_smul α).comp ((continuous_const_smul (1 - linScale σ P_lin)).comp
        continuous_fst))
  have h1 : MeasurableSet {q : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) |
      |‖q.2 - α • ((1 - linScale σ P_lin) • q.1)‖ ^ 2 - (m : ℝ) * p| ≤ (m : ℝ) * δ} :=
    measurableSet_le (continuous_abs.comp ((hu.norm.pow 2).sub continuous_const)).measurable
      measurable_const
  have h2 : MeasurableSet {q : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) |
      |⟪q.1, q.2 - α • ((1 - linScale σ P_lin) • q.1)⟫| ≤ (m : ℝ) * δ} :=
    measurableSet_le (continuous_abs.comp (continuous_fst.inner hu)).measurable measurable_const
  exact h1.inter h2

/-- Measurability of the received-output typicality set. -/
theorem measurableSet_isGoodY (m : ℕ) (σ P_lin p δ : ℝ) (hp : 0 ≤ p) :
    MeasurableSet {y : EuclideanSpace ℝ (Fin m) | IsGoodY m σ P_lin p δ hp y} :=
  measurableSet_le
    (continuous_abs.comp ((continuous_norm.pow 2).sub continuous_const)).measurable
    measurable_const

/-- Joint measurability of the decoder typicality set. -/
theorem measurableSet_isDecTypical_prod (m : ℕ) (σ P_lin p α δ : ℝ) (hp : 0 ≤ p) :
    MeasurableSet {q : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) |
      IsDecTypical m σ P_lin p α δ hp q.1 q.2} := by
  have h1 : MeasurableSet {q : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) |
      |‖q.2‖ ^ 2 - (m : ℝ) * (varV σ P_lin p α hp : ℝ)| ≤
        (m : ℝ) * (scaleKV σ P_lin α * δ)} :=
    measurableSet_le
      (continuous_abs.comp ((continuous_snd.norm.pow 2).sub continuous_const)).measurable
      measurable_const
  have hdiff : Continuous (fun q : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦
      q.1 - rhoVY σ P_lin p α hp • q.2) :=
    continuous_fst.sub ((continuous_const_smul (rhoVY σ P_lin p α hp)).comp continuous_snd)
  have h2 : MeasurableSet {q : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) |
      |‖q.1 - rhoVY σ P_lin p α hp • q.2‖ ^ 2 - (m : ℝ) * (varPerp σ P_lin p α hp : ℝ)| ≤
        (m : ℝ) * (scaleKPerp σ P_lin p α hp * δ)} :=
    measurableSet_le (continuous_abs.comp ((hdiff.norm.pow 2).sub continuous_const)).measurable
      measurable_const
  exact h1.inter h2

/-- Joint measurability of the channel-noise typicality set in `(s, v, z)`. -/
theorem measurableSet_isGoodChannelNoise_prod (m : ℕ) (σ P_lin p α δ : ℝ) (hp : 0 ≤ p) :
    MeasurableSet
      {q : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) |
        IsGoodChannelNoise m σ P_lin p α δ hp q.1 q.2.1 q.2.2} := by
  let S := EuclideanSpace ℝ (Fin m)
  have hs : Continuous (fun q : S × S × S ↦ q.1) := continuous_fst
  have hv : Continuous (fun q : S × S × S ↦ q.2.1) := continuous_fst.comp continuous_snd
  have hz : Continuous (fun q : S × S × S ↦ q.2.2) := continuous_snd.comp continuous_snd
  have hst : Continuous (fun q : S × S × S ↦ (1 - linScale σ P_lin) • q.1) :=
    (continuous_const_smul _).comp hs
  have hu : Continuous (fun q : S × S × S ↦ q.2.1 - α • ((1 - linScale σ P_lin) • q.1)) :=
    hv.sub ((continuous_const_smul _).comp hst)
  have h1 : MeasurableSet {q : S × S × S | |‖q.2.2‖ ^ 2 - (m : ℝ) * 1| ≤ (m : ℝ) * δ} :=
    measurableSet_le (continuous_abs.comp ((hz.norm.pow 2).sub continuous_const)).measurable
      measurable_const
  have hinner : ∀ {w : S × S × S → S}, Continuous w →
      MeasurableSet {q : S × S × S | |⟪w q, q.2.2⟫| ≤ (m : ℝ) * δ} := fun hw ↦
    measurableSet_le (continuous_abs.comp (hw.inner hz)).measurable measurable_const
  exact h1.inter ((hinner (hst.add hu)).inter
    ((hinner (((continuous_const_smul _).comp hst).add ((continuous_const_smul _).comp hu))).inter
      (hinner (((continuous_const_smul _).comp hs).add ((continuous_const_smul _).comp hu)))))

/-- Measurability of the channel-noise typicality set. -/
theorem measurableSet_isGoodChannelNoise (m : ℕ) (σ P_lin p α δ : ℝ) (hp : 0 ≤ p)
    (s v : EuclideanSpace ℝ (Fin m)) :
    MeasurableSet {z : EuclideanSpace ℝ (Fin m) | IsGoodChannelNoise m σ P_lin p α δ hp s v z} :=
  (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    (measurableSet_isGoodChannelNoise_prod m σ P_lin p α δ hp)

/-- Joint measurability of codebook evaluation `(C, (i, s)) ↦ C i l`. -/
theorem measurable_codebook_eval (m A L : ℕ) (l : Fin L) :
    Measurable (fun q : CodebookSpace m A L × (Fin A × EuclideanSpace ℝ (Fin m)) ↦
      q.1 q.2.1 l) := by
  intro S hS
  have heq :
      (fun q : CodebookSpace m A L × (Fin A × EuclideanSpace ℝ (Fin m)) ↦ q.1 q.2.1 l) ⁻¹' S =
      ⋃ j : Fin A, ({q | q.2.1 = j} ∩ {q | q.1 j l ∈ S}) := by
    ext q
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨q.2.1, rfl, h⟩, fun ⟨j, hj, h⟩ ↦ hj ▸ h⟩
  rw [heq]
  refine MeasurableSet.iUnion fun j ↦ ?_
  have h1 : MeasurableSet
      {q : CodebookSpace m A L × (Fin A × EuclideanSpace ℝ (Fin m)) | q.2.1 = j} :=
    (measurable_fst.comp measurable_snd) (measurableSet_singleton j)
  have h2 : Measurable (fun q : CodebookSpace m A L × (Fin A × EuclideanSpace ℝ (Fin m)) ↦
      q.1 j l) :=
    (measurable_pi_apply l).comp ((measurable_pi_apply j).comp measurable_fst)
  exact h1.inter (h2 hS)

/-- Joint measurability of `dpcEnc` in `(C, (i, s))`. -/
theorem measurable_dpcEnc_joint (m A L : ℕ) (σ P_lin p α δ : ℝ) :
    Measurable (fun q : CodebookSpace m A L × (Fin A × EuclideanSpace ℝ (Fin m)) ↦
      dpcEnc m A L σ P_lin p α δ q.1 q.2) := by
  have hs : Measurable
      (fun q : CodebookSpace m A L × (Fin A × EuclideanSpace ℝ (Fin m)) ↦ q.2.2) :=
    measurable_snd.comp measurable_snd
  let P : (CodebookSpace m A L × (Fin A × EuclideanSpace ℝ (Fin m))) → Fin L → Prop :=
    fun q l ↦ IsGoodHost m σ δ q.2.2 ∧ IsEncTypical m σ P_lin p α δ q.2.2 (q.1 q.2.1 l)
  have hP : ∀ l : Fin L, MeasurableSet {q | P q l} := by
    intro l
    have hhost : MeasurableSet
        {q : CodebookSpace m A L × (Fin A × EuclideanSpace ℝ (Fin m)) |
          IsGoodHost m σ δ q.2.2} :=
      hs (measurableSet_isGoodHost m σ δ)
    have henc : MeasurableSet
        {q : CodebookSpace m A L × (Fin A × EuclideanSpace ℝ (Fin m)) |
          IsEncTypical m σ P_lin p α δ q.2.2 (q.1 q.2.1 l)} :=
      (hs.prodMk (measurable_codebook_eval m A L l))
        (measurableSet_isEncTypical_prod m σ P_lin p α δ)
    exact hhost.inter henc
  have hf : ∀ l : Fin L, Measurable
      (fun q : CodebookSpace m A L × (Fin A × EuclideanSpace ℝ (Fin m)) ↦
        (1 - linScale σ P_lin) • q.2.2 +
          (q.1 q.2.1 l - α • ((1 - linScale σ P_lin) • q.2.2))) := fun l ↦
    (hs.const_smul (1 - linScale σ P_lin)).add
      ((measurable_codebook_eval m A L l).sub
        ((hs.const_smul (1 - linScale σ P_lin)).const_smul α))
  exact measurable_pickNat_elim (n := L) (idx := fun q ↦ pickNat L (P q))
    (measurable_pickNat (P := P) hP) hf hs

/-- Measurability of `dpcEnc` for a fixed codebook `C`. -/
theorem measurable_dpcEnc (m A L : ℕ) (σ P_lin p α δ : ℝ) (C : CodebookSpace m A L) :
    Measurable (dpcEnc m A L σ P_lin p α δ C) := by
  have hC : Measurable (fun _ : Fin A × EuclideanSpace ℝ (Fin m) ↦ C) := measurable_const
  exact Measurable.comp
    (g := fun q : CodebookSpace m A L × (Fin A × EuclideanSpace ℝ (Fin m)) ↦
      dpcEnc m A L σ P_lin p α δ q.1 q.2)
    (f := fun x : Fin A × EuclideanSpace ℝ (Fin m) ↦ (C, x))
    (measurable_dpcEnc_joint m A L σ P_lin p α δ) (hC.prodMk measurable_id)

/-- Joint measurability of `dpcDec` in `(C, y)`. -/
theorem measurable_dpcDec_joint (m A L : ℕ) [NeZero A] (σ P_lin p α δ : ℝ) (hp : 0 ≤ p) :
    Measurable (fun q : CodebookSpace m A L × EuclideanSpace ℝ (Fin m) ↦
      dpcDec m A L σ P_lin p α δ hp q.1 q.2) := by
  have heval : ∀ k : Fin (A * L), Measurable
      (fun q : CodebookSpace m A L × EuclideanSpace ℝ (Fin m) ↦
        q.1 (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2) := fun k ↦
    (measurable_pi_apply (finProdFinEquiv.symm k).2).comp
      ((measurable_pi_apply (finProdFinEquiv.symm k).1).comp measurable_fst)
  let P : (CodebookSpace m A L × EuclideanSpace ℝ (Fin m)) → Fin (A * L) → Prop :=
    fun q k ↦
      let p_idx := finProdFinEquiv.symm k
      IsDecTypical m σ P_lin p α δ hp q.2 (q.1 p_idx.1 p_idx.2)
  have hP : ∀ k : Fin (A * L), MeasurableSet {q | P q k} := fun k ↦
    (measurable_snd.prodMk (heval k)) (measurableSet_isDecTypical_prod m σ P_lin p α δ hp)
  have hf : ∀ k : Fin (A * L), Measurable
      (fun q : CodebookSpace m A L × EuclideanSpace ℝ (Fin m) ↦
        ((finProdFinEquiv.symm k).1,
          estCoeffV σ P_lin p α • q.1 (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 +
            estCoeffY σ P_lin p α • q.2)) := fun k ↦
    measurable_const.prodMk
      (((heval k).const_smul (estCoeffV σ P_lin p α)).add
        (measurable_snd.const_smul (estCoeffY σ P_lin p α)))
  exact measurable_pickNat_elim (n := A * L) (idx := fun q ↦ pickNat (A * L) (P q))
    (measurable_pickNat (P := P) hP) hf
    (measurable_const.prodMk (measurable_snd.const_smul (estCoeffY σ P_lin p α)))

/-- Measurability of `dpcDec` for a fixed codebook `C`. -/
theorem measurable_dpcDec (m A L : ℕ) [NeZero A] (σ P_lin p α δ : ℝ) (hp : 0 ≤ p)
    (C : CodebookSpace m A L) :
    Measurable (dpcDec m A L σ P_lin p α δ hp C) := by
  have hC : Measurable (fun _ : EuclideanSpace ℝ (Fin m) ↦ C) := measurable_const
  exact Measurable.comp
    (g := fun q : CodebookSpace m A L × EuclideanSpace ℝ (Fin m) ↦
      dpcDec m A L σ P_lin p α δ hp q.1 q.2)
    (f := fun y : EuclideanSpace ℝ (Fin m) ↦ (C, y))
    (measurable_dpcDec_joint m A L σ P_lin p α δ hp) (hC.prodMk measurable_id)

/-- Typicality norm-squared bound for linear combinations `γ₁ s + γ₂ u`. -/
theorem norm_sq_comb_bound {m : ℕ} {σ p δ : ℝ} (hδ : 0 < δ)
    {s u : EuclideanSpace ℝ (Fin m)}
    (hs : |‖s‖ ^ 2 - (m : ℝ) * σ ^ 2| ≤ (m : ℝ) * δ)
    (hu : |‖u‖ ^ 2 - (m : ℝ) * p| ≤ (m : ℝ) * δ)
    (hsu : |⟪s, u⟫| ≤ (m : ℝ) * δ) (γ₁ γ₂ : ℝ) :
    |‖γ₁ • s + γ₂ • u‖ ^ 2 - (m : ℝ) * (γ₁ ^ 2 * σ ^ 2 + γ₂ ^ 2 * p)| ≤
      (m : ℝ) * ((γ₁ ^ 2 + 2 * |γ₁ * γ₂| + γ₂ ^ 2) * δ) := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h1 : -(m : ℝ) * δ ≤ ‖s‖ ^ 2 - (m : ℝ) * σ ^ 2 ∧
      ‖s‖ ^ 2 - (m : ℝ) * σ ^ 2 ≤ (m : ℝ) * δ := by
    simpa [neg_mul] using abs_le.mp hs
  have h2 : -(m : ℝ) * δ ≤ ‖u‖ ^ 2 - (m : ℝ) * p ∧
      ‖u‖ ^ 2 - (m : ℝ) * p ≤ (m : ℝ) * δ := by
    simpa [neg_mul] using abs_le.mp hu
  have hexp : ‖γ₁ • s + γ₂ • u‖ ^ 2 - (m : ℝ) * (γ₁ ^ 2 * σ ^ 2 + γ₂ ^ 2 * p) =
      γ₁ ^ 2 * (‖s‖ ^ 2 - (m : ℝ) * σ ^ 2) + 2 * (γ₁ * γ₂) * ⟪s, u⟫ +
        γ₂ ^ 2 * (‖u‖ ^ 2 - (m : ℝ) * p) := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, mul_pow, sq_abs, sq_abs, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real]
    ring
  rw [hexp]
  have habs_cross : |2 * (γ₁ * γ₂) * ⟪s, u⟫| ≤ 2 * |γ₁ * γ₂| * ((m : ℝ) * δ) := by
    rw [abs_mul, abs_mul, abs_of_pos two_pos]
    exact mul_le_mul_of_nonneg_left hsu (by positivity)
  have hcross_b := abs_le.mp habs_cross
  have hγ₁ : 0 ≤ γ₁ ^ 2 := sq_nonneg γ₁
  have hγ₂ : 0 ≤ γ₂ ^ 2 := sq_nonneg γ₂
  have _ := hδ
  refine abs_le.mpr ⟨?_, ?_⟩
  · nlinarith [h1.1, h2.1, hcross_b.1]
  · nlinarith [h1.2, h2.2, hcross_b.2]

/-- Pointwise quadratic bound on the Linear+DPC channel input `‖U^m‖^2`. -/
theorem dpcEnc_input_norm_sq_le {m A L : ℕ} {σ P_lin p α δ ΔP : ℝ}
    (hσ : 0 < σ) (hPlin : 0 ≤ P_lin) (hp : 0 ≤ p) (hδ : 0 < δ)
    (hslack : (linScale σ P_lin ^ 2 + 2 * |linScale σ P_lin| + 1) * δ ≤ ΔP)
    (C : CodebookSpace m A L) (i : Fin A) (s : EuclideanSpace ℝ (Fin m)) :
    ‖dpcEnc m A L σ P_lin p α δ C (i, s) - s‖ ^ 2 ≤ (m : ℝ) * (P_lin + p + ΔP) := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  dsimp only [dpcEnc]
  split_ifs with hlt
  · obtain ⟨hhost, henc⟩ := pickNat_lt_imp hlt
    dsimp only [IsEncTypical] at henc
    let u := C i ⟨_, hlt⟩ - α • ((1 - linScale σ P_lin) • s)
    have hdiff : (1 - linScale σ P_lin) • s + u - s = -linScale σ P_lin • s + u := by
      dsimp only [u]; module
    rw [hdiff]
    have h1 := (abs_le.mp hhost).2
    have h2 : ‖u‖ ^ 2 - (m : ℝ) * p ≤ (m : ℝ) * δ := (abs_le.mp henc.1).2
    have h3 : |⟪s, u⟫| ≤ (m : ℝ) * δ := henc.2
    have hcross : |2 * (-linScale σ P_lin) * ⟪s, u⟫| ≤ 2 * |linScale σ P_lin| * ((m : ℝ) * δ) := by
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos two_pos]
      exact mul_le_mul_of_nonneg_left h3 (by positivity)
    have hcb := (abs_le.mp hcross).2
    have hexp : ‖-linScale σ P_lin • s + u‖ ^ 2 =
        linScale σ P_lin ^ 2 * ‖s‖ ^ 2 + 2 * (-linScale σ P_lin) * ⟪s, u⟫ + ‖u‖ ^ 2 := by
      rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, abs_neg, mul_pow, sq_abs,
        inner_smul_left, RCLike.conj_to_real]
      ring
    rw [hexp]
    have hβ2 : linScale σ P_lin ^ 2 * σ ^ 2 = P_lin := by
      have := linScale_sq_mul_sq hσ hPlin
      linarith [show (linScale σ P_lin * σ) ^ 2 = linScale σ P_lin ^ 2 * σ ^ 2 by ring]
    have hmβ2 : (m : ℝ) * (linScale σ P_lin ^ 2 * σ ^ 2 + p) = (m : ℝ) * (P_lin + p) := by
      rw [hβ2]
    have h1_scaled : linScale σ P_lin ^ 2 * ‖s‖ ^ 2 ≤
        linScale σ P_lin ^ 2 * ((m : ℝ) * (σ ^ 2 + δ)) :=
      mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    have hmul_δ : (m : ℝ) * ((linScale σ P_lin ^ 2 + 2 * |linScale σ P_lin| + 1) * δ) ≤
        (m : ℝ) * ΔP := mul_le_mul_of_nonneg_left hslack hm
    linarith [h1_scaled, h2, hcb, hmβ2, hmul_δ,
      show linScale σ P_lin ^ 2 * ((m : ℝ) * (σ ^ 2 + δ)) + 2 * |linScale σ P_lin| * ((m : ℝ) * δ) +
          ((m : ℝ) * p + (m : ℝ) * δ) =
        (m : ℝ) * (linScale σ P_lin ^ 2 * σ ^ 2 + p) +
          (m : ℝ) * ((linScale σ P_lin ^ 2 + 2 * |linScale σ P_lin| + 1) * δ) by ring]
  · rw [sub_self, norm_zero, sq, mul_zero]
    have hΔP : 0 ≤ ΔP := le_trans (mul_nonneg (by positivity) hδ.le) hslack
    exact mul_nonneg hm (by positivity)

/-- Uniform per-message input power bound for `dpcEnc`. -/
theorem dpcEnc_msgAvgPowerENNReal_le {m A L : ℕ} {σ P_lin p α δ ΔP : ℝ}
    (hσ : 0 < σ) (hPlin : 0 ≤ P_lin) (hp : 0 ≤ p) (hδ : 0 < δ)
    (hslack : (linScale σ P_lin ^ 2 + 2 * |linScale σ P_lin| + 1) * δ ≤ ΔP)
    (C : CodebookSpace m A L) (i : Fin A) :
    msgAvgPowerENNReal m σ (dpcEnc m A L σ P_lin p α δ C) i ≤
      ENNReal.ofReal ((m : ℝ) * (P_lin + p + ΔP)) := by
  rw [msgAvgPowerENNReal_def]
  let _ : IsProbabilityMeasure (iidGaussian m ⟨σ ^ 2, sq_nonneg σ⟩) :=
    instIsProbabilityMeasureIidGaussian m _
  calc ∫⁻ s, ENNReal.ofReal (‖dpcEnc m A L σ P_lin p α δ C (i, s) - s‖ ^ 2)
        ∂(iidGaussian m ⟨σ ^ 2, sq_nonneg σ⟩)
      ≤ ∫⁻ _, ENNReal.ofReal ((m : ℝ) * (P_lin + p + ΔP))
          ∂(iidGaussian m ⟨σ ^ 2, sq_nonneg σ⟩) :=
        lintegral_mono fun s ↦ ENNReal.ofReal_le_ofReal
          (dpcEnc_input_norm_sq_le hσ hPlin hp hδ hslack C i s)
    _ = ENNReal.ofReal ((m : ℝ) * (P_lin + p + ΔP)) := by
        rw [lintegral_const, measure_univ, mul_one]

/-- Pointwise quadratic envelope on Linear+DPC reconstruction error. -/
theorem dpc_pointwise_mse_envelope {m A L : ℕ} [NeZero A] {σ P_lin p α δ_enc δ_Z : ℝ}
    (hp : 0 < p) (hδ_enc1 : δ_enc ≤ 1) (hδ_Z1 : δ_Z ≤ 1)
    (C : CodebookSpace m A L) (i : Fin A)
    (s z : EuclideanSpace ℝ (Fin m)) :
    let enc := dpcEnc m A L σ P_lin p α δ_enc C
    let dec := dpcDec m A L σ P_lin p α δ_Z hp.le C
    ‖enc (i, s) - (dec (enc (i, s) + z)).2‖ ^ 2 ≤
      (4 * (2 * (1 - linScale σ P_lin) ^ 2 + 1) * (1 + 2 * estCoeffY σ P_lin p α ^ 2)) *
          ‖s‖ ^ 2 +
        (8 * estCoeffY σ P_lin p α ^ 2) * ‖z‖ ^ 2 +
        (m : ℝ) * (8 * (p + 1) * (1 + 2 * estCoeffY σ P_lin p α ^ 2) +
          4 * estCoeffV σ P_lin p α ^ 2 *
            ((varV σ P_lin p α hp.le : ℝ) + scaleKV σ P_lin α)) := by
  intro enc dec
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hnorm_sum : ∀ x y : EuclideanSpace ℝ (Fin m), ‖x + y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
    intro x y
    have htri : ‖x + y‖ ≤ ‖x‖ + ‖y‖ := norm_add_le x y
    have hsq : ‖x + y‖ ^ 2 ≤ (‖x‖ + ‖y‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖x‖ - ‖y‖)]
  have hnorm_sub : ∀ x y : EuclideanSpace ℝ (Fin m), ‖x - y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
    intro x y
    simpa [sub_eq_add_neg] using hnorm_sum x (-y)
  have henc_le : ‖enc (i, s)‖ ^ 2 ≤
      (2 * (1 - linScale σ P_lin) ^ 2 + 1) * ‖s‖ ^ 2 + (m : ℝ) * (2 * (p + 1)) := by
    dsimp only [enc, dpcEnc]
    split_ifs with hlt
    · obtain ⟨_, henc⟩ := pickNat_lt_imp hlt
      have hu : ‖C i ⟨_, hlt⟩ - α • ((1 - linScale σ P_lin) • s)‖ ^ 2 ≤ (m : ℝ) * (p + 1) := by
        have h1 := (abs_le.mp henc.1).2
        nlinarith [mul_le_mul_of_nonneg_left hδ_enc1 hm]
      have hsmul : ‖(1 - linScale σ P_lin) • s‖ ^ 2 = (1 - linScale σ P_lin) ^ 2 * ‖s‖ ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      calc ‖(1 - linScale σ P_lin) • s + (C i ⟨_, hlt⟩ - α • ((1 - linScale σ P_lin) • s))‖ ^ 2
          ≤ 2 * ‖(1 - linScale σ P_lin) • s‖ ^ 2 +
              2 * ‖C i ⟨_, hlt⟩ - α • ((1 - linScale σ P_lin) • s)‖ ^ 2 := hnorm_sum _ _
        _ ≤ 2 * ((1 - linScale σ P_lin) ^ 2 * ‖s‖ ^ 2) + 2 * ((m : ℝ) * (p + 1)) := by
            rw [hsmul]; linarith
        _ ≤ (2 * (1 - linScale σ P_lin) ^ 2 + 1) * ‖s‖ ^ 2 + (m : ℝ) * (2 * (p + 1)) := by
            nlinarith [sq_nonneg ‖s‖]
    · nlinarith [sq_nonneg (1 - linScale σ P_lin), sq_nonneg ‖s‖,
        show (0 : ℝ) ≤ (m : ℝ) * (2 * (p + 1)) by positivity]
  set y := enc (i, s) + z
  have hy_le : ‖y‖ ^ 2 ≤ 2 * ‖enc (i, s)‖ ^ 2 + 2 * ‖z‖ ^ 2 := hnorm_sum _ _
  have hdec_le : ‖(dec y).2‖ ^ 2 ≤
      (m : ℝ) * (2 * estCoeffV σ P_lin p α ^ 2 *
          ((varV σ P_lin p α hp.le : ℝ) + scaleKV σ P_lin α)) +
        2 * estCoeffY σ P_lin p α ^ 2 * ‖y‖ ^ 2 := by
    dsimp only [dec, dpcDec]
    split_ifs with hlt
    · have htyp := (pickNat_lt_imp hlt).1
      have hv_le : ‖C (finProdFinEquiv.symm ⟨_, hlt⟩).1 (finProdFinEquiv.symm ⟨_, hlt⟩).2‖ ^ 2 ≤
          (m : ℝ) * ((varV σ P_lin p α hp.le : ℝ) + scaleKV σ P_lin α) := by
        have h1 := (abs_le.mp htyp).2
        have hKV := scaleKV_pos σ P_lin α
        nlinarith [mul_le_mul_of_nonneg_left hδ_Z1 (mul_nonneg hm hKV.le)]
      calc ‖estCoeffV σ P_lin p α • C _ _ + estCoeffY σ P_lin p α • y‖ ^ 2
          ≤ 2 * ‖estCoeffV σ P_lin p α • C _ _‖ ^ 2 + 2 * ‖estCoeffY σ P_lin p α • y‖ ^ 2 :=
            hnorm_sum _ _
        _ = 2 * (estCoeffV σ P_lin p α ^ 2 * ‖C _ _‖ ^ 2) +
              2 * (estCoeffY σ P_lin p α ^ 2 * ‖y‖ ^ 2) := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow,
              sq_abs, sq_abs]
        _ ≤ _ := by
            nlinarith [sq_nonneg (estCoeffV σ P_lin p α)]
    · rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      have h0 : 0 ≤ (m : ℝ) * (2 * estCoeffV σ P_lin p α ^ 2 *
          ((varV σ P_lin p α hp.le : ℝ) + scaleKV σ P_lin α)) := by
        have := (varV σ P_lin p α hp.le).2
        have := (scaleKV_pos σ P_lin α).le
        positivity
      nlinarith [sq_nonneg (estCoeffY σ P_lin p α), sq_nonneg ‖y‖]
  calc ‖enc (i, s) - (dec y).2‖ ^ 2
      ≤ 2 * ‖enc (i, s)‖ ^ 2 + 2 * ‖(dec y).2‖ ^ 2 := hnorm_sub _ _
    _ ≤ 2 * ‖enc (i, s)‖ ^ 2 +
          2 * ((m : ℝ) * (2 * estCoeffV σ P_lin p α ^ 2 *
            ((varV σ P_lin p α hp.le : ℝ) + scaleKV σ P_lin α)) +
            2 * estCoeffY σ P_lin p α ^ 2 * (2 * ‖enc (i, s)‖ ^ 2 + 2 * ‖z‖ ^ 2)) := by
        nlinarith [sq_nonneg (estCoeffY σ P_lin p α)]
    _ = (2 + 8 * estCoeffY σ P_lin p α ^ 2) * ‖enc (i, s)‖ ^ 2 +
          (8 * estCoeffY σ P_lin p α ^ 2) * ‖z‖ ^ 2 +
          (m : ℝ) * (4 * estCoeffV σ P_lin p α ^ 2 *
            ((varV σ P_lin p α hp.le : ℝ) + scaleKV σ P_lin α)) := by ring
    _ ≤ (2 + 8 * estCoeffY σ P_lin p α ^ 2) *
          ((2 * (1 - linScale σ P_lin) ^ 2 + 1) * ‖s‖ ^ 2 + (m : ℝ) * (2 * (p + 1))) +
          (8 * estCoeffY σ P_lin p α ^ 2) * ‖z‖ ^ 2 +
          (m : ℝ) * (4 * estCoeffV σ P_lin p α ^ 2 *
            ((varV σ P_lin p α hp.le : ℝ) + scaleKV σ P_lin α)) := by
        nlinarith [sq_nonneg (estCoeffY σ P_lin p α)]
    _ ≤ _ := by
        have h1 : 2 + 8 * estCoeffY σ P_lin p α ^ 2 ≤ 4 * (1 + 2 * estCoeffY σ P_lin p α ^ 2) := by
          linarith
        have h2 : 0 ≤ (2 * (1 - linScale σ P_lin) ^ 2 + 1) * ‖s‖ ^ 2 + (m : ℝ) * (2 * (p + 1)) := by
          positivity
        nlinarith

end DPCCodebookAndTypicality

/-! ### Random-coding typicality probabilities and codebook existence -/

section RandomCodingBounds

/-- Typicality norm-squared bound on `‖V^m‖^2`. -/
theorem enc_typical_norm_v_bound {m : ℕ} {σ P_lin p α δ : ℝ} (hp : 0 ≤ p) (hδ : 0 < δ)
    {s v : EuclideanSpace ℝ (Fin m)}
    (hs : IsGoodHost m σ δ s) (hv : IsEncTypical m σ P_lin p α δ s v) :
    |‖v‖ ^ 2 - (m : ℝ) * (varV σ P_lin p α hp : ℝ)| ≤
      (m : ℝ) * (scaleKV σ P_lin α * δ) := by
  let u := v - α • ((1 - linScale σ P_lin) • s)
  have hv_eq : (α * (1 - linScale σ P_lin)) • s + (1 : ℝ) • u = v := by
    dsimp only [u]; module
  have hcomb := norm_sq_comb_bound hδ hs hv.1 hv.2 (α * (1 - linScale σ P_lin)) 1
  rw [hv_eq] at hcomb
  have hvar : (α * (1 - linScale σ P_lin)) ^ 2 * σ ^ 2 + (1 : ℝ) ^ 2 * p =
      (varV σ P_lin p α hp : ℝ) := by
    change _ = p + α ^ 2 * tildeSigma σ P_lin ^ 2
    dsimp only [tildeSigma]; ring
  have hkv : ((α * (1 - linScale σ P_lin)) ^ 2 +
      2 * |α * (1 - linScale σ P_lin) * (1 : ℝ)| + (1 : ℝ) ^ 2) * δ =
      scaleKV σ P_lin α * δ := by
    dsimp only [scaleKV]; rw [mul_one, one_pow]
  rw [hvar, hkv] at hcomb
  exact hcomb

/-- Encoder likelihood-ratio slack constant. -/
noncomputable def scaleCEnc (σ P_lin p α : ℝ) (hp : 0 ≤ p) : ℝ :=
  1 / (2 * p) + scaleKV σ P_lin α / (2 * (varV σ P_lin p α hp : ℝ))

/-- Decoder likelihood-ratio slack constant. -/
noncomputable def scaleCDec (σ P_lin p α : ℝ) (hp : 0 ≤ p) : ℝ :=
  scaleKPerp σ P_lin p α hp / (2 * (varPerp σ P_lin p α hp : ℝ)) +
    scaleKY σ P_lin / (2 * (varY σ P_lin p hp : ℝ))

/-- Positivity of `scaleCEnc`. -/
theorem scaleCEnc_pos {σ P_lin p : ℝ} (hp : 0 < p) (α : ℝ) :
    0 < scaleCEnc σ P_lin p α hp.le := by
  dsimp only [scaleCEnc]
  have := varV_pos (σ := σ) (P_lin := P_lin) hp α
  have := scaleKV_pos σ P_lin α
  positivity

/-- Positivity of `scaleCDec`. -/
theorem scaleCDec_pos {σ P_lin p : ℝ} (hp : 0 < p) (α : ℝ) :
    0 < scaleCDec σ P_lin p α hp.le := by
  dsimp only [scaleCDec]
  have := varPerp_pos (σ := σ) (P_lin := P_lin) hp α
  have := varY_pos (σ := σ) (P_lin := P_lin) hp
  have := scaleKPerp_pos σ P_lin p α hp.le
  have := scaleKY_pos σ P_lin
  positivity

/-- Upper and lower probability bounds for encoder typicality. -/
theorem enc_typical_prob_bounds {m : ℕ} {σ P_lin p α δ : ℝ}
    (hσ : 0 < σ) (hp : 0 < p) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {s : EuclideanSpace ℝ (Fin m)} (hs : IsGoodHost m σ δ s) :
    let E_enc : Set (EuclideanSpace ℝ (Fin m)) := {v | IsEncTypical m σ P_lin p α δ s v}
    let μ_V := iidGaussian m (varV σ P_lin p α hp.le)
    let c_tail := min (δ ^ 2 / (4 * p * (p + δ))) (δ ^ 2 / (2 * p * (σ ^ 2 + 1)))
    μ_V.real E_enc ≤
      (p / (varV σ P_lin p α hp.le : ℝ)) ^ ((m : ℝ) / 2) *
        Real.exp ((m : ℝ) * (scaleCEnc σ P_lin p α hp.le * δ)) ∧
    (1 - 4 * Real.exp (-(m : ℝ) * c_tail)) *
        (p / (varV σ P_lin p α hp.le : ℝ)) ^ ((m : ℝ) / 2) *
        Real.exp (-(m : ℝ) * (scaleCEnc σ P_lin p α hp.le * δ)) ≤
      μ_V.real E_enc := by
  intro E_enc μ_V c_tail
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hvV_pos := varV_pos (σ := σ) (P_lin := P_lin) hp α
  let mean₁ : EuclideanSpace ℝ (Fin m) := α • ((1 - linScale σ P_lin) • s)
  let μ_cond := shiftedIidGaussian m mean₁ (varU p hp.le)
  have hE_meas : MeasurableSet E_enc :=
    (measurable_const.prodMk measurable_id) (measurableSet_isEncTypical_prod m σ P_lin p α δ)
  have hp_ne : p ≠ 0 := hp.ne'
  have hvV_ne : (varV σ P_lin p α hp.le : ℝ) ≠ 0 := hvV_pos.ne'
  have hquad_fwd : ∀ w ∈ E_enc,
      -‖w - mean₁‖ ^ 2 / (2 * (varU p hp.le : ℝ)) +
        ‖w - 0‖ ^ 2 / (2 * (varV σ P_lin p α hp.le : ℝ)) ≤
      (m : ℝ) * (scaleCEnc σ P_lin p α hp.le * δ) := by
    intro w hw
    have hu_lo : (m : ℝ) * (p - δ) ≤ ‖w - mean₁‖ ^ 2 := by
      have := (abs_le.mp hw.1).1; linarith
    have hv_hi :
        ‖w - 0‖ ^ 2 ≤ (m : ℝ) * ((varV σ P_lin p α hp.le : ℝ) + scaleKV σ P_lin α * δ) := by
      rw [sub_zero]; have := (abs_le.mp (enc_typical_norm_v_bound hp.le hδ hs hw)).2; linarith
    change -‖w - mean₁‖ ^ 2 / (2 * p) + ‖w - 0‖ ^ 2 / (2 * (varV σ P_lin p α hp.le : ℝ)) ≤ _
    have hid : -‖w - mean₁‖ ^ 2 / (2 * p) +
        ‖w - 0‖ ^ 2 / (2 * (varV σ P_lin p α hp.le : ℝ)) -
        (m : ℝ) * (scaleCEnc σ P_lin p α hp.le * δ) =
        ((m : ℝ) * (p - δ) - ‖w - mean₁‖ ^ 2) / (2 * p) +
        (‖w - 0‖ ^ 2 - (m : ℝ) * ((varV σ P_lin p α hp.le : ℝ) + scaleKV σ P_lin α * δ)) /
          (2 * (varV σ P_lin p α hp.le : ℝ)) := by
      dsimp only [scaleCEnc]; field_simp [hp_ne, hvV_ne]; ring
    linarith [div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hu_lo) (by positivity : 0 ≤ 2 * p),
      div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hv_hi)
        (by positivity : 0 ≤ 2 * (varV σ P_lin p α hp.le : ℝ))]
  have hquad_rev : ∀ w ∈ E_enc,
      -‖w - 0‖ ^ 2 / (2 * (varV σ P_lin p α hp.le : ℝ)) +
        ‖w - mean₁‖ ^ 2 / (2 * (varU p hp.le : ℝ)) ≤
      (m : ℝ) * (scaleCEnc σ P_lin p α hp.le * δ) := by
    intro w hw
    have hu_hi : ‖w - mean₁‖ ^ 2 ≤ (m : ℝ) * (p + δ) := by
      have := (abs_le.mp hw.1).2; linarith
    have hv_lo :
        (m : ℝ) * ((varV σ P_lin p α hp.le : ℝ) - scaleKV σ P_lin α * δ) ≤ ‖w - 0‖ ^ 2 := by
      rw [sub_zero]; have := (abs_le.mp (enc_typical_norm_v_bound hp.le hδ hs hw)).1; linarith
    change -‖w - 0‖ ^ 2 / (2 * (varV σ P_lin p α hp.le : ℝ)) + ‖w - mean₁‖ ^ 2 / (2 * p) ≤ _
    have hid : -‖w - 0‖ ^ 2 / (2 * (varV σ P_lin p α hp.le : ℝ)) +
        ‖w - mean₁‖ ^ 2 / (2 * p) - (m : ℝ) * (scaleCEnc σ P_lin p α hp.le * δ) =
        ((m : ℝ) * ((varV σ P_lin p α hp.le : ℝ) - scaleKV σ P_lin α * δ) - ‖w - 0‖ ^ 2) /
          (2 * (varV σ P_lin p α hp.le : ℝ)) +
        (‖w - mean₁‖ ^ 2 - (m : ℝ) * (p + δ)) / (2 * p) := by
      dsimp only [scaleCEnc]; field_simp [hp_ne, hvV_ne]; ring
    linarith [div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hv_lo)
        (by positivity : 0 ≤ 2 * (varV σ P_lin p α hp.le : ℝ)),
      div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hu_hi) (by positivity : 0 ≤ 2 * p)]
  have hrev := shiftedIidGaussian_real_le m 0 mean₁ (v₁ := varV σ P_lin p α hp.le)
    (v₂ := varU p hp.le) hvV_pos hp hE_meas hquad_rev
  rw [← iidGaussian_eq_shiftedIidGaussian_zero] at hrev
  let _ : IsProbabilityMeasure μ_cond :=
    isProbabilityMeasure_shiftedIidGaussian m mean₁ (varU p hp.le)
  have hupper : μ_V.real E_enc ≤
      (p / (varV σ P_lin p α hp.le : ℝ)) ^ ((m : ℝ) / 2) *
        Real.exp ((m : ℝ) * (scaleCEnc σ P_lin p α hp.le * δ)) := by
    calc μ_V.real E_enc
        ≤ (p / (varV σ P_lin p α hp.le : ℝ)) ^ ((m : ℝ) / 2) *
            Real.exp ((m : ℝ) * (scaleCEnc σ P_lin p α hp.le * δ)) * μ_cond.real E_enc := hrev
      _ ≤ (p / (varV σ P_lin p α hp.le : ℝ)) ^ ((m : ℝ) / 2) *
            Real.exp ((m : ℝ) * (scaleCEnc σ P_lin p α hp.le * δ)) * 1 :=
          mul_le_mul_of_nonneg_left measureReal_le_one (by positivity)
      _ = _ := mul_one _
  refine ⟨hupper, ?_⟩
  have hfwd := shiftedIidGaussian_real_le m mean₁ 0 (v₁ := varU p hp.le)
    (v₂ := varV σ P_lin p α hp.le) hp hvV_pos hE_meas hquad_fwd
  rw [← iidGaussian_eq_shiftedIidGaussian_zero] at hfwd
  have hcond_ge : 1 - 4 * Real.exp (-(m : ℝ) * c_tail) ≤ μ_cond.real E_enc := by
    let μ_U := iidGaussian m (varU p hp.le)
    let _ : IsProbabilityMeasure μ_U := instIsProbabilityMeasureIidGaussian m _
    have hmap : μ_cond = μ_U.map (fun u ↦ u + mean₁) :=
      (map_add_iidGaussian m mean₁ (varU p hp.le)).symm
    have hpre : (fun u : EuclideanSpace ℝ (Fin m) ↦ u + mean₁) ⁻¹' E_enc =
        {u | |‖u‖ ^ 2 - (m : ℝ) * p| ≤ (m : ℝ) * δ} ∩ {u | |⟪s, u⟫| ≤ (m : ℝ) * δ} := by
      ext u; simp [E_enc, IsEncTypical, mean₁]
    have hE_compl : MeasurableSet E_encᶜ := hE_meas.compl
    have hcomp_prob : μ_cond.real E_enc = 1 - μ_cond.real E_encᶜ := by
      rw [Measure.real, Measure.real, measure_compl hE_meas (measure_ne_top _ _), measure_univ,
        ENNReal.toReal_sub_of_le prob_le_one (by simp), ENNReal.toReal_one]
      ring
    rw [hcomp_prob]
    have hcompl_le : μ_cond.real E_encᶜ ≤ 4 * Real.exp (-(m : ℝ) * c_tail) := by
      rw [hmap, Measure.real, Measure.map_apply (by fun_prop) hE_compl, Set.preimage_compl, hpre]
      have hsub : ({u : EuclideanSpace ℝ (Fin m) | |‖u‖ ^ 2 - (m : ℝ) * p| ≤ (m : ℝ) * δ} ∩
          {u | |⟪s, u⟫| ≤ (m : ℝ) * δ})ᶜ ⊆
          {u | (m : ℝ) * δ ≤ |‖u‖ ^ 2 - (m : ℝ) * p|} ∪ {u | (m : ℝ) * δ ≤ |⟪s, u⟫|} := by
        intro u hu
        simp only [Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_ofPred_eq, not_and_or,
          not_le, Set.mem_union] at hu ⊢
        exact hu.imp le_of_lt le_of_lt
      have ht1 : μ_U.real {u | (m : ℝ) * δ ≤ |‖u‖ ^ 2 - (m : ℝ) * p|} ≤
          2 * Real.exp (-(m : ℝ) * (δ ^ 2 / (4 * p * (p + δ)))) :=
        iidGaussian_norm_sq_tail m hp hδ
      have hs_norm : ‖s‖ ^ 2 ≤ (m : ℝ) * (σ ^ 2 + 1) := by
        have := (abs_le.mp hs).2
        nlinarith [mul_le_mul_of_nonneg_left hδ1 hm]
      have ht2 : μ_U.real {u | (m : ℝ) * δ ≤ |⟪s, u⟫|} ≤
          2 * Real.exp (-(m : ℝ) * (δ ^ 2 / (2 * p * (σ ^ 2 + 1)))) :=
        iidGaussian_inner_tail m hp (by positivity) hδ s hs_norm
      have hunion := measureReal_mono (μ := μ_U) hsub
      have hadd := measureReal_union_le (μ := μ_U)
        {u : EuclideanSpace ℝ (Fin m) | (m : ℝ) * δ ≤ |‖u‖ ^ 2 - (m : ℝ) * p|}
        {u : EuclideanSpace ℝ (Fin m) | (m : ℝ) * δ ≤ |⟪s, u⟫|}
      have he1 : Real.exp (-(m : ℝ) * (δ ^ 2 / (4 * p * (p + δ)))) ≤
          Real.exp (-(m : ℝ) * c_tail) := by
        rw [neg_mul, neg_mul]
        exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (min_le_left _ _) hm))
      have he2 : Real.exp (-(m : ℝ) * (δ ^ 2 / (2 * p * (σ ^ 2 + 1)))) ≤
          Real.exp (-(m : ℝ) * c_tail) := by
        rw [neg_mul, neg_mul]
        exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (min_le_right _ _) hm))
      rw [← Measure.real]
      linarith
    linarith
  have hcancel : (p / (varV σ P_lin p α hp.le : ℝ)) ^ ((m : ℝ) / 2) *
      Real.exp (-(m : ℝ) * (scaleCEnc σ P_lin p α hp.le * δ)) *
      (((varV σ P_lin p α hp.le : ℝ) / p) ^ ((m : ℝ) / 2) *
        Real.exp ((m : ℝ) * (scaleCEnc σ P_lin p α hp.le * δ)) * μ_V.real E_enc) =
      μ_V.real E_enc := by
    have hrpow : (p / (varV σ P_lin p α hp.le : ℝ)) ^ ((m : ℝ) / 2) *
        ((varV σ P_lin p α hp.le : ℝ) / p) ^ ((m : ℝ) / 2) = 1 := by
      rw [← Real.mul_rpow (by positivity) (by positivity), div_mul_div_cancel₀ hvV_ne,
        div_self hp_ne, Real.one_rpow]
    have hexp : Real.exp (-(m : ℝ) * (scaleCEnc σ P_lin p α hp.le * δ)) *
        Real.exp ((m : ℝ) * (scaleCEnc σ P_lin p α hp.le * δ)) = 1 := by
      rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
    calc _ = ((p / (varV σ P_lin p α hp.le : ℝ)) ^ ((m : ℝ) / 2) *
            ((varV σ P_lin p α hp.le : ℝ) / p) ^ ((m : ℝ) / 2)) *
          (Real.exp (-(m : ℝ) * (scaleCEnc σ P_lin p α hp.le * δ)) *
            Real.exp ((m : ℝ) * (scaleCEnc σ P_lin p α hp.le * δ))) * μ_V.real E_enc := by ring
      _ = μ_V.real E_enc := by rw [hrpow, hexp, one_mul, one_mul]
  have hfwd' : μ_cond.real E_enc ≤
      ((varV σ P_lin p α hp.le : ℝ) / p) ^ ((m : ℝ) / 2) *
        Real.exp ((m : ℝ) * (scaleCEnc σ P_lin p α hp.le * δ)) * μ_V.real E_enc := hfwd
  have hmul := mul_le_mul_of_nonneg_left (hcond_ge.trans hfwd') (by positivity :
    0 ≤ (p / (varV σ P_lin p α hp.le : ℝ)) ^ ((m : ℝ) / 2) *
      Real.exp (-(m : ℝ) * (scaleCEnc σ P_lin p α hp.le * δ)))
  linarith [hcancel, show (1 - 4 * Real.exp (-(m : ℝ) * c_tail)) *
      (p / (varV σ P_lin p α hp.le : ℝ)) ^ ((m : ℝ) / 2) *
      Real.exp (-(m : ℝ) * (scaleCEnc σ P_lin p α hp.le * δ)) =
    (p / (varV σ P_lin p α hp.le : ℝ)) ^ ((m : ℝ) / 2) *
      Real.exp (-(m : ℝ) * (scaleCEnc σ P_lin p α hp.le * δ)) *
      (1 - 4 * Real.exp (-(m : ℝ) * c_tail)) by ring]

/-- Upper probability bound for decoder joint typicality. -/
theorem dec_typical_prob_upper {m : ℕ} {σ P_lin p α δ : ℝ}
    (hp : 0 < p) {y : EuclideanSpace ℝ (Fin m)}
    (hy : IsGoodY m σ P_lin p δ hp.le y) :
    (iidGaussian m (varV σ P_lin p α hp.le)).real
        {v | IsDecTypical m σ P_lin p α δ hp.le y v} ≤
      (dpcDenom σ P_lin p α /
          ((varV σ P_lin p α hp.le : ℝ) * (varY σ P_lin p hp.le : ℝ))) ^ ((m : ℝ) / 2) *
        Real.exp ((m : ℝ) * (scaleCDec σ P_lin p α hp.le * δ)) := by
  have hvV_pos := varV_pos (σ := σ) (P_lin := P_lin) hp α
  have hvY_pos := varY_pos (σ := σ) (P_lin := P_lin) hp
  have hvPerp_pos := varPerp_pos (σ := σ) (P_lin := P_lin) hp α
  have hvVgY_pos := varVgY_pos (σ := σ) (P_lin := P_lin) hp α
  let E_dec : Set (EuclideanSpace ℝ (Fin m)) := {v | IsDecTypical m σ P_lin p α δ hp.le y v}
  have hE_meas : MeasurableSet E_dec :=
    (measurable_const.prodMk measurable_id) (measurableSet_isDecTypical_prod m σ P_lin p α δ hp.le)
  let mean₂ : EuclideanSpace ℝ (Fin m) := rhoYV σ P_lin p α hp.le • y
  have hquad : ∀ v ∈ E_dec,
      -‖v - 0‖ ^ 2 / (2 * (varV σ P_lin p α hp.le : ℝ)) +
        ‖v - mean₂‖ ^ 2 / (2 * (varVgY σ P_lin p α hp.le : ℝ)) ≤
      (m : ℝ) * (scaleCDec σ P_lin p α hp.le * δ) := by
    intro v hv
    rw [sub_zero]
    have hq := quad_form_joint_VY (σ := σ) (P_lin := P_lin) hp α v y
    have hperp_hi : ‖y - rhoVY σ P_lin p α hp.le • v‖ ^ 2 ≤
        (m : ℝ) * ((varPerp σ P_lin p α hp.le : ℝ) + scaleKPerp σ P_lin p α hp.le * δ) := by
      have := (abs_le.mp hv.2).2; linarith
    have hy_lo : (m : ℝ) * ((varY σ P_lin p hp.le : ℝ) - scaleKY σ P_lin * δ) ≤ ‖y‖ ^ 2 := by
      have := (abs_le.mp hy).1; linarith
    have hp1 : (varPerp σ P_lin p α hp.le : ℝ) ≠ 0 := hvPerp_pos.ne'
    have hy1 : (varY σ P_lin p hp.le : ℝ) ≠ 0 := hvY_pos.ne'
    change -‖v‖ ^ 2 / (2 * (varV σ P_lin p α hp.le : ℝ)) +
        ‖v - rhoYV σ P_lin p α hp.le • y‖ ^ 2 / (2 * (varVgY σ P_lin p α hp.le : ℝ)) ≤ _
    have hid : -‖v‖ ^ 2 / (2 * (varV σ P_lin p α hp.le : ℝ)) +
        ‖v - rhoYV σ P_lin p α hp.le • y‖ ^ 2 / (2 * (varVgY σ P_lin p α hp.le : ℝ)) -
        (m : ℝ) * (scaleCDec σ P_lin p α hp.le * δ) =
        (-(‖v‖ ^ 2 / (varV σ P_lin p α hp.le : ℝ)) +
          ‖v - rhoYV σ P_lin p α hp.le • y‖ ^ 2 / (varVgY σ P_lin p α hp.le : ℝ) -
          (‖y - rhoVY σ P_lin p α hp.le • v‖ ^ 2 / (varPerp σ P_lin p α hp.le : ℝ) -
            ‖y‖ ^ 2 / (varY σ P_lin p hp.le : ℝ))) / 2 +
        (‖y - rhoVY σ P_lin p α hp.le • v‖ ^ 2 -
          (m : ℝ) * ((varPerp σ P_lin p α hp.le : ℝ) + scaleKPerp σ P_lin p α hp.le * δ)) /
          (2 * (varPerp σ P_lin p α hp.le : ℝ)) +
        ((m : ℝ) * ((varY σ P_lin p hp.le : ℝ) - scaleKY σ P_lin * δ) - ‖y‖ ^ 2) /
          (2 * (varY σ P_lin p hp.le : ℝ)) := by
      dsimp only [scaleCDec]; field_simp [hp1, hy1]; ring
    linarith [hq,
      div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hperp_hi)
        (by positivity : 0 ≤ 2 * (varPerp σ P_lin p α hp.le : ℝ)),
      div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hy_lo)
        (by positivity : 0 ≤ 2 * (varY σ P_lin p hp.le : ℝ))]
  have hle := shiftedIidGaussian_real_le m 0 mean₂ (v₁ := varV σ P_lin p α hp.le)
    (v₂ := varVgY σ P_lin p α hp.le) hvV_pos hvVgY_pos hE_meas hquad
  rw [← iidGaussian_eq_shiftedIidGaussian_zero] at hle
  let _ : IsProbabilityMeasure (shiftedIidGaussian m mean₂ (varVgY σ P_lin p α hp.le)) :=
    isProbabilityMeasure_shiftedIidGaussian m mean₂ _
  have hratio : (varVgY σ P_lin p α hp.le : ℝ) / (varV σ P_lin p α hp.le : ℝ) =
      dpcDenom σ P_lin p α /
        ((varV σ P_lin p α hp.le : ℝ) * (varY σ P_lin p hp.le : ℝ)) := by
    change (dpcDenom σ P_lin p α / (varY σ P_lin p hp.le : ℝ)) /
      (varV σ P_lin p α hp.le : ℝ) = _
    rw [div_div, mul_comm]
  rw [hratio] at hle
  have hD_nn := dpcDenom_nonneg_of_nonneg (σ := σ) (P_lin := P_lin) hp.le α
  exact hle.trans (mul_le_of_le_one_right (by positivity) measureReal_le_one)

/-- Channel noise typicality exponent. -/
noncomputable def scaleCZ (σ P_lin p α δ : ℝ) (hp : 0 ≤ p) : ℝ :=
  let ρ := rhoVY σ P_lin p α hp
  let a_err := (1 - α * estCoeffV σ P_lin p α - estCoeffY σ P_lin p α) * (1 - linScale σ P_lin)
  let b_err := 1 - estCoeffV σ P_lin p α - estCoeffY σ P_lin p α
  let B (γ₁ γ₂ : ℝ) := γ₁ ^ 2 * σ ^ 2 + γ₂ ^ 2 * p + (γ₁ ^ 2 + 2 * |γ₁ * γ₂| + γ₂ ^ 2) + 1
  min (δ ^ 2 / (4 * 1 * (1 + δ)))
    (min (δ ^ 2 / (2 * 1 * B (1 - linScale σ P_lin) 1))
      (min (δ ^ 2 / (2 * 1 * B ((1 - ρ * α) * (1 - linScale σ P_lin)) (1 - ρ)))
        (δ ^ 2 / (2 * 1 * B a_err b_err))))

/-- Positivity of `scaleCZ`. -/
theorem scaleCZ_pos {σ P_lin p : ℝ} (hp : 0 ≤ p) (α : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    0 < scaleCZ σ P_lin p α δ hp := by
  dsimp only [scaleCZ]
  have hB : ∀ γ₁ γ₂ : ℝ, 0 < γ₁ ^ 2 * σ ^ 2 + γ₂ ^ 2 * p + (γ₁ ^ 2 + 2 * |γ₁ * γ₂| + γ₂ ^ 2) + 1 :=
    fun γ₁ γ₂ ↦ by positivity
  refine lt_min (by positivity) (lt_min ?_ (lt_min ?_ ?_))
  · have := hB (1 - linScale σ P_lin) 1; positivity
  · have := hB ((1 - rhoVY σ P_lin p α hp * α) * (1 - linScale σ P_lin))
      (1 - rhoVY σ P_lin p α hp); positivity
  · have := hB ((1 - α * estCoeffV σ P_lin p α - estCoeffY σ P_lin p α) * (1 - linScale σ P_lin))
      (1 - estCoeffV σ P_lin p α - estCoeffY σ P_lin p α); positivity

/-- Upper bound `scaleCZ ≤ δ`. -/
theorem scaleCZ_le_delta {σ P_lin p : ℝ} (hp : 0 ≤ p) (α : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    scaleCZ σ P_lin p α δ hp ≤ δ := by
  dsimp only [scaleCZ]
  refine (min_le_left _ _).trans ?_
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-- Uniform norm-squared bound on linear combinations of typical `(s, v)`. -/
theorem comb_norm_sq_le_const {m : ℕ} {σ P_lin p α δ : ℝ} (hp : 0 ≤ p)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {s v : EuclideanSpace ℝ (Fin m)} (hs : IsGoodHost m σ δ s)
    (hv : IsEncTypical m σ P_lin p α δ s v) (γ₁ γ₂ : ℝ) :
    ‖γ₁ • s + γ₂ • (v - α • ((1 - linScale σ P_lin) • s))‖ ^ 2 ≤
      (m : ℝ) * (γ₁ ^ 2 * σ ^ 2 + γ₂ ^ 2 * p + (γ₁ ^ 2 + 2 * |γ₁ * γ₂| + γ₂ ^ 2) + 1) := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h1 := (abs_le.mp (norm_sq_comb_bound hδ hs hv.1 hv.2 γ₁ γ₂)).2
  have hnn : 0 ≤ γ₁ ^ 2 + 2 * |γ₁ * γ₂| + γ₂ ^ 2 := by positivity
  have hδ_le : (γ₁ ^ 2 + 2 * |γ₁ * γ₂| + γ₂ ^ 2) * δ ≤ (γ₁ ^ 2 + 2 * |γ₁ * γ₂| + γ₂ ^ 2) + 1 := by
    nlinarith [mul_le_of_le_one_right hnn hδ1]
  have _ := hp
  nlinarith [mul_le_mul_of_nonneg_left hδ_le hm]

/-- Typicality norm-squared bounds under additive noise `z`. -/
theorem norm_sq_add_noise_bound {m : ℕ} {δ μ_w K_w : ℝ}
    {w z : EuclideanSpace ℝ (Fin m)}
    (hw : |‖w‖ ^ 2 - (m : ℝ) * μ_w| ≤ (m : ℝ) * (K_w * δ))
    (hwz : |⟪w, z⟫| ≤ (m : ℝ) * δ)
    (hz : |‖z‖ ^ 2 - (m : ℝ) * 1| ≤ (m : ℝ) * δ) (c : ℝ) :
    |‖w + z‖ ^ 2 - (m : ℝ) * (μ_w + 1)| ≤ (m : ℝ) * ((K_w + 3) * δ) ∧
    ‖w - c • z‖ ^ 2 ≤ (m : ℝ) * (μ_w + c ^ 2) + (m : ℝ) * ((K_w + 2 * |c| + c ^ 2) * δ) := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hw_b := abs_le.mp hw
  have hz_b := abs_le.mp hz
  refine ⟨?_, ?_⟩
  · have hid : ‖w + z‖ ^ 2 - (m : ℝ) * (μ_w + 1) =
        (‖w‖ ^ 2 - (m : ℝ) * μ_w) + 2 * ⟪w, z⟫ + (‖z‖ ^ 2 - (m : ℝ) * 1) := by
      rw [norm_add_sq_real]; ring
    have hcr : |2 * ⟪w, z⟫| ≤ 2 * ((m : ℝ) * δ) := by
      rw [abs_mul, abs_of_pos two_pos]; exact mul_le_mul_of_nonneg_left hwz two_pos.le
    have hcr_b := abs_le.mp hcr
    rw [hid]
    refine abs_le.mpr ⟨by linarith [hw_b.1, hz_b.1, hcr_b.1], by linarith [hw_b.2, hz_b.2, hcr_b.2]⟩
  · have hid : ‖w - c • z‖ ^ 2 = ‖w‖ ^ 2 - 2 * c * ⟪w, z⟫ + c ^ 2 * ‖z‖ ^ 2 := by
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inner_smul_right]; ring
    have hcr : |-2 * c * ⟪w, z⟫| ≤ 2 * |c| * ((m : ℝ) * δ) := by
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos two_pos]
      exact mul_le_mul_of_nonneg_left hwz (by positivity)
    have hcr_b := (abs_le.mp hcr).2
    have hcz : c ^ 2 * ‖z‖ ^ 2 ≤ c ^ 2 * ((m : ℝ) * 1 + (m : ℝ) * δ) :=
      mul_le_mul_of_nonneg_left (by linarith [hz_b.2]) (sq_nonneg c)
    rw [hid]
    linarith [hw_b.2, hcr_b, hcz,
      show (m : ℝ) * μ_w + (m : ℝ) * (K_w * δ) + 2 * |c| * ((m : ℝ) * δ) +
          c ^ 2 * ((m : ℝ) * 1 + (m : ℝ) * δ) =
        (m : ℝ) * (μ_w + c ^ 2) + (m : ℝ) * ((K_w + 2 * |c| + c ^ 2) * δ) by ring]

/-- Joint Gaussian tail bound for four channel-noise typicality events. -/
theorem prob_noise_four_events {m : ℕ} {δ B₁ B₂ B₃ c_Z : ℝ}
    (hB₁ : 0 < B₁) (hB₂ : 0 < B₂) (hB₃ : 0 < B₃) (hδ : 0 < δ)
    (hc0 : c_Z ≤ δ ^ 2 / (4 * 1 * (1 + δ)))
    (hc1 : c_Z ≤ δ ^ 2 / (2 * 1 * B₁))
    (hc2 : c_Z ≤ δ ^ 2 / (2 * 1 * B₂))
    (hc3 : c_Z ≤ δ ^ 2 / (2 * 1 * B₃))
    (w₁ w₂ w₃ : EuclideanSpace ℝ (Fin m))
    (hw₁ : ‖w₁‖ ^ 2 ≤ (m : ℝ) * B₁)
    (hw₂ : ‖w₂‖ ^ 2 ≤ (m : ℝ) * B₂)
    (hw₃ : ‖w₃‖ ^ 2 ≤ (m : ℝ) * B₃) :
    (iidGaussian m 1).real
        {z | ¬ (|‖z‖ ^ 2 - (m : ℝ) * 1| ≤ (m : ℝ) * δ ∧
          |⟪w₁, z⟫| ≤ (m : ℝ) * δ ∧ |⟪w₂, z⟫| ≤ (m : ℝ) * δ ∧ |⟪w₃, z⟫| ≤ (m : ℝ) * δ)} ≤
      8 * Real.exp (-(m : ℝ) * c_Z) := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  let μ_Z := iidGaussian m 1
  let _ : IsProbabilityMeasure μ_Z := instIsProbabilityMeasureIidGaussian m 1
  let A₀ : Set (EuclideanSpace ℝ (Fin m)) := {z | (m : ℝ) * δ ≤ |‖z‖ ^ 2 - (m : ℝ) * 1|}
  let A₁ : Set (EuclideanSpace ℝ (Fin m)) := {z | (m : ℝ) * δ ≤ |⟪w₁, z⟫|}
  let A₂ : Set (EuclideanSpace ℝ (Fin m)) := {z | (m : ℝ) * δ ≤ |⟪w₂, z⟫|}
  let A₃ : Set (EuclideanSpace ℝ (Fin m)) := {z | (m : ℝ) * δ ≤ |⟪w₃, z⟫|}
  have hsub : {z | ¬ (|‖z‖ ^ 2 - (m : ℝ) * 1| ≤ (m : ℝ) * δ ∧
      |⟪w₁, z⟫| ≤ (m : ℝ) * δ ∧ |⟪w₂, z⟫| ≤ (m : ℝ) * δ ∧ |⟪w₃, z⟫| ≤ (m : ℝ) * δ)} ⊆
      (A₀ ∪ A₁) ∪ (A₂ ∪ A₃) := by
    intro z hz
    simp only [Set.mem_ofPred_eq, not_and_or, not_le, Set.mem_union, A₀, A₁, A₂, A₃] at hz ⊢
    rcases hz with h0 | h1 | h2 | h3
    · exact Or.inl (Or.inl h0.le)
    · exact Or.inl (Or.inr h1.le)
    · exact Or.inr (Or.inl h2.le)
    · exact Or.inr (Or.inr h3.le)
  have hexp_le : ∀ {a : ℝ}, c_Z ≤ a → Real.exp (-(m : ℝ) * a) ≤ Real.exp (-(m : ℝ) * c_Z) := by
    intro a ha; rw [neg_mul, neg_mul]
    exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left ha hm))
  have h0 : μ_Z.real A₀ ≤ 2 * Real.exp (-(m : ℝ) * c_Z) := by
    have ht := iidGaussian_norm_sq_tail (v := 1) m zero_lt_one hδ
    have he := hexp_le hc0
    change μ_Z.real A₀ ≤ _ at ht; linarith
  have h1 : μ_Z.real A₁ ≤ 2 * Real.exp (-(m : ℝ) * c_Z) := by
    have ht := iidGaussian_inner_tail (v := 1) m zero_lt_one hB₁ hδ w₁ hw₁
    have he := hexp_le hc1
    change μ_Z.real A₁ ≤ _ at ht; linarith
  have h2 : μ_Z.real A₂ ≤ 2 * Real.exp (-(m : ℝ) * c_Z) := by
    have ht := iidGaussian_inner_tail (v := 1) m zero_lt_one hB₂ hδ w₂ hw₂
    have he := hexp_le hc2
    change μ_Z.real A₂ ≤ _ at ht; linarith
  have h3 : μ_Z.real A₃ ≤ 2 * Real.exp (-(m : ℝ) * c_Z) := by
    have ht := iidGaussian_inner_tail (v := 1) m zero_lt_one hB₃ hδ w₃ hw₃
    have he := hexp_le hc3
    change μ_Z.real A₃ ≤ _ at ht; linarith
  have hunion := measureReal_mono (μ := μ_Z) hsub
  have hu1 := measureReal_union_le (μ := μ_Z) (A₀ ∪ A₁) (A₂ ∪ A₃)
  have hu2 := measureReal_union_le (μ := μ_Z) A₀ A₁
  have hu3 := measureReal_union_le (μ := μ_Z) A₂ A₃
  linarith

/-- Channel noise typicality probability and deterministic consequences. -/
theorem channel_noise_good_prob {m : ℕ} {σ P_lin p α δ_enc δ_Z : ℝ}
    (hσ : 0 < σ) (hp : 0 < p) (hδ_enc : 0 < δ_enc) (hδ_Z : 0 < δ_Z)
    (hδ_le : δ_enc ≤ δ_Z) (hδZ1 : δ_Z ≤ 1)
    {s v : EuclideanSpace ℝ (Fin m)} (hs : IsGoodHost m σ δ_enc s)
    (hv : IsEncTypical m σ P_lin p α δ_enc s v) :
    (iidGaussian m 1).real {z | ¬ IsGoodChannelNoise m σ P_lin p α δ_Z hp.le s v z} ≤
      8 * Real.exp (-(m : ℝ) * scaleCZ σ P_lin p α δ_Z hp.le) ∧
    ∀ z : EuclideanSpace ℝ (Fin m), IsGoodChannelNoise m σ P_lin p α δ_Z hp.le s v z →
      let y := (1 - linScale σ P_lin) • s + (v - α • ((1 - linScale σ P_lin) • s)) + z
      IsGoodY m σ P_lin p δ_Z hp.le y ∧
      IsDecTypical m σ P_lin p α δ_Z hp.le y v ∧
      ‖((1 - linScale σ P_lin) • s + (v - α • ((1 - linScale σ P_lin) • s))) -
          (estCoeffV σ P_lin p α • v + estCoeffY σ P_lin p α • y)‖ ^ 2 ≤
        (m : ℝ) * (dpcDistortion σ P_lin p α + scaleKDist σ P_lin p α * δ_Z) := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hδ_enc1 : δ_enc ≤ 1 := hδ_le.trans hδZ1
  let s_tilde := (1 - linScale σ P_lin) • s
  let u := v - α • s_tilde
  let ρ := rhoVY σ P_lin p α hp.le
  let a_err := (1 - α * estCoeffV σ P_lin p α - estCoeffY σ P_lin p α) * (1 - linScale σ P_lin)
  let b_err := 1 - estCoeffV σ P_lin p α - estCoeffY σ P_lin p α
  let w₁ := s_tilde + u
  let w₂ := (1 - ρ * α) • s_tilde + (1 - ρ) • u
  let w₃ := a_err • s + b_err • u
  have hw₁_eq : (1 - linScale σ P_lin) • s + (1 : ℝ) • u = w₁ := by
    dsimp only [w₁, s_tilde]; module
  have hw₂_eq : ((1 - ρ * α) * (1 - linScale σ P_lin)) • s + (1 - ρ) • u = w₂ := by
    dsimp only [w₂, s_tilde]; module
  refine ⟨?_, ?_⟩
  · let B (γ₁ γ₂ : ℝ) := γ₁ ^ 2 * σ ^ 2 + γ₂ ^ 2 * p + (γ₁ ^ 2 + 2 * |γ₁ * γ₂| + γ₂ ^ 2) + 1
    have hB_pos : ∀ γ₁ γ₂ : ℝ, 0 < B γ₁ γ₂ := fun γ₁ γ₂ ↦ by dsimp only [B]; positivity
    have hw₁_norm : ‖w₁‖ ^ 2 ≤ (m : ℝ) * B (1 - linScale σ P_lin) 1 := by
      rw [← hw₁_eq]
      exact comb_norm_sq_le_const hp.le hδ_enc hδ_enc1 hs hv (1 - linScale σ P_lin) 1
    have hw₂_norm :
        ‖w₂‖ ^ 2 ≤ (m : ℝ) * B ((1 - ρ * α) * (1 - linScale σ P_lin)) (1 - ρ) := by
      rw [← hw₂_eq]
      exact comb_norm_sq_le_const hp.le hδ_enc hδ_enc1 hs hv
        ((1 - ρ * α) * (1 - linScale σ P_lin)) (1 - ρ)
    have hset_eq : {z | ¬ IsGoodChannelNoise m σ P_lin p α δ_Z hp.le s v z} =
        {z | ¬ (|‖z‖ ^ 2 - (m : ℝ) * 1| ≤ (m : ℝ) * δ_Z ∧
          |⟪w₁, z⟫| ≤ (m : ℝ) * δ_Z ∧ |⟪w₂, z⟫| ≤ (m : ℝ) * δ_Z ∧ |⟪w₃, z⟫| ≤ (m : ℝ) * δ_Z)} :=
      rfl
    rw [hset_eq]
    exact prob_noise_four_events
      (hB_pos (1 - linScale σ P_lin) 1)
      (hB_pos ((1 - ρ * α) * (1 - linScale σ P_lin)) (1 - ρ))
      (hB_pos a_err b_err) hδ_Z
      (min_le_left _ _)
      ((min_le_right _ _).trans (min_le_left _ _))
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
      w₁ w₂ w₃ hw₁_norm hw₂_norm
      (comb_norm_sq_le_const hp.le hδ_enc hδ_enc1 hs hv a_err b_err)
  · intro z hz
    rcases hz with ⟨hz1, hz2, hz3, hz4⟩
    have hw₁_b : |‖w₁‖ ^ 2 - (m : ℝ) * ((1 - linScale σ P_lin) ^ 2 * σ ^ 2 + 1 ^ 2 * p)| ≤
        (m : ℝ) * (((1 - linScale σ P_lin) ^ 2 +
          2 * |(1 - linScale σ P_lin) * 1| + 1 ^ 2) * δ_Z) := by
      rw [← hw₁_eq]
      exact (norm_sq_comb_bound hδ_enc hs hv.1 hv.2 (1 - linScale σ P_lin) 1).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hδ_le (by positivity)) hm)
    have hy_good : IsGoodY m σ P_lin p δ_Z hp.le (w₁ + z) := by
      have h := (norm_sq_add_noise_bound hw₁_b hz2 hz1 1).1
      have hvar : (1 - linScale σ P_lin) ^ 2 * σ ^ 2 + 1 ^ 2 * p + 1 =
          (varY σ P_lin p hp.le : ℝ) := by
        change _ = tildeSigma σ P_lin ^ 2 + p + 1; dsimp only [tildeSigma]; ring
      have hky : ((1 - linScale σ P_lin) ^ 2 + 2 * |(1 - linScale σ P_lin) * 1| + 1 ^ 2 + 3) * δ_Z =
          scaleKY σ P_lin * δ_Z := by
        dsimp only [scaleKY]; rw [mul_one, one_pow]
      rwa [hvar, hky] at h
    have hy_dec : IsDecTypical m σ P_lin p α δ_Z hp.le (w₁ + z) v := by
      refine ⟨(enc_typical_norm_v_bound hp.le hδ_enc hs hv).trans
        (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hδ_le (scaleKV_pos σ P_lin α).le) hm), ?_⟩
      have hdiff : (w₁ + z) - ρ • v = w₂ + z := by
        have hv_d : v = α • s_tilde + u := by dsimp only [u]; module
        rw [hv_d]; dsimp only [w₁, w₂]; module
      rw [hdiff]
      have hw₂_b : |‖w₂‖ ^ 2 -
            (m : ℝ) * (((1 - ρ * α) * (1 - linScale σ P_lin)) ^ 2 * σ ^ 2 + (1 - ρ) ^ 2 * p)| ≤
          (m : ℝ) * ((((1 - ρ * α) * (1 - linScale σ P_lin)) ^ 2 +
            2 * |((1 - ρ * α) * (1 - linScale σ P_lin)) * (1 - ρ)| + (1 - ρ) ^ 2) * δ_Z) := by
        rw [← hw₂_eq]
        exact (norm_sq_comb_bound hδ_enc hs hv.1 hv.2
          ((1 - ρ * α) * (1 - linScale σ P_lin)) (1 - ρ)).trans
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hδ_le (by positivity)) hm)
      have h := (norm_sq_add_noise_bound hw₂_b hz3 hz1 1).1
      have hvar : ((1 - ρ * α) * (1 - linScale σ P_lin)) ^ 2 * σ ^ 2 + (1 - ρ) ^ 2 * p + 1 =
          (varPerp σ P_lin p α hp.le : ℝ) :=
        varPerp_eq_comb hσ hp α
      have hkp : (((1 - ρ * α) * (1 - linScale σ P_lin)) ^ 2 +
          2 * |((1 - ρ * α) * (1 - linScale σ P_lin)) * (1 - ρ)| + (1 - ρ) ^ 2 + 3) * δ_Z =
          scaleKPerp σ P_lin p α hp.le * δ_Z := rfl
      rwa [hvar, hkp] at h
    have hdist : ‖w₁ - (estCoeffV σ P_lin p α • v + estCoeffY σ P_lin p α • (w₁ + z))‖ ^ 2 ≤
        (m : ℝ) * (dpcDistortion σ P_lin p α + scaleKDist σ P_lin p α * δ_Z) := by
      have hv_d : v = α • s_tilde + u := by dsimp only [u]; module
      have herr_eq : w₁ - (estCoeffV σ P_lin p α • v + estCoeffY σ P_lin p α • (w₁ + z)) =
          w₃ - estCoeffY σ P_lin p α • z := by
        rw [hv_d]; dsimp only [w₁, w₃, s_tilde, a_err, b_err]
        exact est_error_decomp σ P_lin p α s u z
      rw [herr_eq]
      have hw₃_b := (norm_sq_comb_bound hδ_enc hs hv.1 hv.2 a_err b_err).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hδ_le (by positivity)) hm)
      have h := (norm_sq_add_noise_bound hw₃_b hz4 hz1 (estCoeffY σ P_lin p α)).2
      have hvar : a_err ^ 2 * σ ^ 2 + b_err ^ 2 * p + estCoeffY σ P_lin p α ^ 2 =
          dpcDistortion σ P_lin p α := by
        simpa [a_err, b_err] using dpcDistortion_eq_comb hp α
      have hkd : (a_err ^ 2 + 2 * |a_err * b_err| + b_err ^ 2 +
          2 * |estCoeffY σ P_lin p α| + estCoeffY σ P_lin p α ^ 2) * δ_Z ≤
          scaleKDist σ P_lin p α * δ_Z := by
        dsimp only [scaleKDist, a_err, b_err]
        linarith [hδ_Z.le]
      rw [hvar] at h
      linarith [mul_le_mul_of_nonneg_left hkd hm]
    exact ⟨hy_good, hy_dec, hdist⟩

end RandomCodingBounds


end Papers.arxiv_1003_0520
