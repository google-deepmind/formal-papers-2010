module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandre J. Chorin, Matthias Morzfeld,
   Xuemin Tu, "Implicit particle filters for data assimilation", arXiv:1005.4002 (v1),
   https://arxiv.org/abs/1005.4002. Original paper copyright (c) 2010 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1005_4002.Framework

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Section 5 Examples: Double-Well SDE, Rare-Event Linear Filtering, and Cubic Observations

This module formalizes all mathematical constructions, theorems, analytical benchmarks, and
formalization notes in Section 5 (*Examples*, lines 453–725) of Chorin, Morzfeld, and Tu
(`arXiv:1005.4002v1`) under standard Lean axioms:

1. **Double-well SDE potential & one-step target convexity (lines 460–511, Figs. 1–2)**:
   * `doubleWellPotential` (`V(x) = 2.5 (x² - 0.5)²`), its exact derivative
     `hasDerivAt_doubleWellPotential` / `deriv_doubleWellPotential`, nonnegativity and global minima
     `x = ±√(1 / 2)` (`doubleWellPotential_nonneg`, `doubleWellPotential_eq_zero_iff`), and the
     prose force sign/constant discrepancy (`neg_deriv_doubleWellPotential_ne_paper_claim`:
     `-V'(x) = -10 x (x² - 0.5) ≠ -10 x (x² - 1)` for all `x ≠ 0`).
   * One-step Euler–Maruyama target potential `doubleWellStepF`, strict convexity
     `strictConvexOn_doubleWellStepF` on `ℝ` for all `s_x > 0, s_b > 0`, exact completion of
     squares `min_doubleWellStepF` (`φ = (1 / 2) (μ - b)² / (s_x + s_b)`), and particle-independent
     Jacobian `√(s_x * s_b / (s_x + s_b))` (`isImplicitSampleMapScalar_doubleWellStepMap`).
2. **Linear rare-event Gaussian posterior, Table III means, and high-dimensional Bickel–Li–Bengtsson
   contrast (lines 532–637, Tables II–III)**:
   * `linearRareEventF`, `linearRareEventPostVar`, `linearRareEventPostMean`, and
     `linearRareEventPostPDF`, exact Gaussian normalization `integral_exp_neg_linearRareEventF`,
     exact posterior mean `integral_mul_linearRareEventPostPDF`, constant-weight Radon–Nikodym
     optimality (`rnDeriv_linearRareEventMap_eq_one`), and exact Table III means
     (`tableIII_exact_means`).
   * High-dimensional `m`-variable Gaussian importance-sampling second-to-first-moment ratio
     (`stdIS_highDim_secondMomentRatio`), exponential growth of relative weight variance in `m`
     even at `b = 0` (`stdIS_highDim_relVar_pos_and_tendsto_atTop`), and dimension-independent
     constant implicit weight (`implicitFilter_highDim_weight_const`).
3. **Strongly nonlinear cubic observation `h(x) = x³`, `$U$`-shaped threshold, Figure 3 chord
   substitute, and Table V `b = 0` symmetry (lines 639–723, Fig. 3, Tables IV–V)**:
   * `cubicObsF`, `cubicObsStdF`, `deriv_cubicObsStdF`, exact `$U$`-shapedness threshold
     `|b| ≤ 4 / (3 √3)` (`isUShapedScalar_cubicObsStdF_of_abs_le`), failure of `$U$`-shapedness
     for `4 / (3 √3) < |b|` and `|b| ≥ 0.77` (`not_isUShapedScalar_cubicObsStdF_of_gt_threshold`,
     `not_isUShapedScalar_cubicObsStdF_of_abs_ge`), piecewise-linear chord substitute
     `chordSubstituteF` (`isUShapedScalar_chordSubstituteF`, `chordSubstituteF_min_eq`,
     `isImplicitSampleMapScalar_chordSubstituteF`, `selfNormalized_chordSubstitute_eq`), and exact
     Table V `b = 0` posterior first moment `integral_mul_cubicObsStdPostPDF_zero`.

## Source correspondence

* `CMT10.tex` (`arXiv:1005.4002v1`), Section 5, Equation (10)
  (lines 453–725), Figures 1–3, and Tables I–V.

## Formalization Notes

* In `arXiv:1005.4002v1`, Section 5 (lines 465–466), for `V(x) = 2.5 (x² - 0.5)²`, the force
  `-∇V(x) = -V'(x)` equals `-10 x (x² - 0.5)` rather than `-10 x (x² - 1)` (which corresponds to
  `2.5 (x² - 1)²` with wells at `±1` instead of `±√(1 / 2)` as stated on line 469); see
  `neg_deriv_doubleWellPotential_ne_paper_claim`.
-/

public section

noncomputable section

open Function MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal RealInnerProductSpace Matrix Topology

namespace Papers.arxiv_1005_4002

/-! ### Part 1: Double-Well SDE Potential & One-Step Target Convexity -/

section DoubleWell

/-- Double-well potential `V(x) = (5 / 2) * (x² - 1 / 2)²` from Section 5 (line 465, Fig. 1). -/
def doubleWellPotential (x : ℝ) : ℝ := (5 / 2 : ℝ) * (x ^ 2 - 1 / 2) ^ 2

theorem doubleWellPotential_def :
    doubleWellPotential = fun x : ℝ ↦ (5 / 2 : ℝ) * (x ^ 2 - 1 / 2) ^ 2 := by rfl

@[simp, grind =]
theorem doubleWellPotential_apply (x : ℝ) :
    doubleWellPotential x = (5 / 2 : ℝ) * (x ^ 2 - 1 / 2) ^ 2 := by rfl

/-- Exact derivative `V'(x) = 10 * x * (x² - 1 / 2)` of the double-well potential. -/
theorem hasDerivAt_doubleWellPotential (x : ℝ) :
    HasDerivAt doubleWellPotential (10 * x * (x ^ 2 - 1 / 2)) x := by
  change HasDerivAt (fun y : ℝ ↦ (5 / 2 : ℝ) * (y ^ 2 - 1 / 2) ^ 2) _ x
  have h1 : HasDerivAt (fun y : ℝ ↦ y ^ 2 - 1 / 2) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x).sub_const (1 / 2 : ℝ)
  have h2 : HasDerivAt (fun y : ℝ ↦ (5 / 2 : ℝ) * (y ^ 2 - 1 / 2) ^ 2)
      ((5 / 2 : ℝ) * (2 * (x ^ 2 - 1 / 2) ^ 1 * (2 * x))) x :=
    (h1.pow 2).const_mul (5 / 2 : ℝ)
  convert h2 using 1; ring

/-- Derivative value `deriv doubleWellPotential x = 10 * x * (x ^ 2 - 1 / 2)`. -/
@[simp, grind =]
theorem deriv_doubleWellPotential (x : ℝ) :
    deriv doubleWellPotential x = 10 * x * (x ^ 2 - 1 / 2) :=
  (hasDerivAt_doubleWellPotential x).deriv

/-- The double-well potential `V(x)` is everywhere nonnegative. -/
theorem doubleWellPotential_nonneg (x : ℝ) : 0 ≤ doubleWellPotential x := by
  rw [doubleWellPotential_apply]; positivity

/-- The double-well potential attains its global minimum value `0` precisely at `x = ±√(1 / 2)`. -/
theorem doubleWellPotential_eq_zero_iff (x : ℝ) :
    doubleWellPotential x = 0 ↔ x = √(1 / 2) ∨ x = -√(1 / 2) := by
  rw [doubleWellPotential_apply, mul_eq_zero, sq_eq_zero_iff, sub_eq_zero]
  simp only [OfNat.ofNat_ne_zero, div_eq_zero_iff, or_self, false_or]
  have hSq : (1 / 2 : ℝ) = (√(1 / 2)) ^ 2 := (Real.sq_sqrt (by norm_num)).symm
  conv_lhs => rw [hSq]
  rw [sq_eq_sq_iff_eq_or_eq_neg]

/-- Section 5 formalization note (lines 465–466): for `V(x) = 2.5 (x² - 0.5)²`, the negative
gradient `-V'(x)` equals `-10 x (x² - 0.5)`, which differs from `-10 x (x² - 1)` for every `x ≠ 0`
(in particular at `x = 1`, where `-V'(1) = -5` while `-10 · 1 · (1² - 1) = 0`). -/
theorem neg_deriv_doubleWellPotential_ne_paper_claim :
    (∀ x : ℝ, x ≠ 0 →
      -deriv doubleWellPotential x = -10 * x * (x ^ 2 - 1 / 2) ∧
        -deriv doubleWellPotential x ≠ -10 * x * (x ^ 2 - 1)) ∧
      -deriv doubleWellPotential 1 = -5 ∧
      (-10 : ℝ) * 1 * (1 ^ 2 - 1) = 0 := by
  refine ⟨fun x hx ↦ ?_, by simp; norm_num, by norm_num⟩
  rw [deriv_doubleWellPotential]
  refine ⟨by ring, fun hEq ↦ hx ?_⟩
  have h5 : (5 : ℝ) * x = 0 := by linear_combination -hEq
  exact (mul_eq_zero.mp h5).resolve_left (by norm_num)

/-- One-step Euler–Maruyama scalar target potential
`F(X) = (X - μ)² / (2 s_x) + (X - b)² / (2 s_b)`, where `μ = xPrev + δ f(xPrev)` and `s_x = σ δ`. -/
def doubleWellStepF (μ s_x s_b b X : ℝ) : ℝ :=
  (X - μ) ^ 2 / (2 * s_x) + (X - b) ^ 2 / (2 * s_b)

theorem doubleWellStepF_def (μ s_x s_b b : ℝ) :
    doubleWellStepF μ s_x s_b b = fun X ↦ (X - μ) ^ 2 / (2 * s_x) + (X - b) ^ 2 / (2 * s_b) := by
  rfl

@[simp, grind =]
theorem doubleWellStepF_apply (μ s_x s_b b X : ℝ) :
    doubleWellStepF μ s_x s_b b X = (X - μ) ^ 2 / (2 * s_x) + (X - b) ^ 2 / (2 * s_b) := by rfl

private lemma sq_sub_convex_identity (c x y u v : ℝ) (huv : u + v = 1) :
    u * (x - c) ^ 2 + v * (y - c) ^ 2 - (u * x + v * y - c) ^ 2 = u * v * (x - y) ^ 2 := by
  have hu : u = 1 - v := by linarith
  subst hu; ring

/-- Regardless of the non-convexity of `V`, the one-step Euler–Maruyama target `doubleWellStepF` is
strictly convex on `ℝ` whenever `s_x > 0` and `s_b > 0`. -/
theorem strictConvexOn_doubleWellStepF {s_x s_b : ℝ} (hs_x : 0 < s_x) (hs_b : 0 < s_b)
    (μ b : ℝ) : StrictConvexOn ℝ Set.univ (doubleWellStepF μ s_x s_b b) := by
  refine ⟨convex_univ, fun x _ y _ hxy u v hu hv huv ↦ ?_⟩
  simp only [smul_eq_mul, doubleWellStepF_apply]
  have hDiff : 0 < u * v * (x - y) ^ 2 := by
    have : x - y ≠ 0 := sub_ne_zero.mpr hxy
    positivity
  have hSq1 : (u * x + v * y - μ) ^ 2 < u * (x - μ) ^ 2 + v * (y - μ) ^ 2 := by
    linarith [sq_sub_convex_identity μ x y u v huv]
  have hSq2 : (u * x + v * y - b) ^ 2 < u * (x - b) ^ 2 + v * (y - b) ^ 2 := by
    linarith [sq_sub_convex_identity b x y u v huv]
  have h1 : (u * x + v * y - μ) ^ 2 / (2 * s_x) <
      u * ((x - μ) ^ 2 / (2 * s_x)) + v * ((y - μ) ^ 2 / (2 * s_x)) := by
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
    exact div_lt_div_of_pos_right hSq1 (by positivity)
  have h2 : (u * x + v * y - b) ^ 2 / (2 * s_b) <
      u * ((x - b) ^ 2 / (2 * s_b)) + v * ((y - b) ^ 2 / (2 * s_b)) := by
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
    exact div_lt_div_of_pos_right hSq2 (by positivity)
  linarith

/-- Exact completion-of-squares identity for `doubleWellStepF` (line 497). -/
theorem doubleWellStepF_eq_completion {s_x s_b : ℝ} (hs_x : s_x ≠ 0) (hs_b : s_b ≠ 0)
    (hs_sum : s_x + s_b ≠ 0) (μ b X : ℝ) :
    doubleWellStepF μ s_x s_b b X =
      (1 / 2 : ℝ) * (μ - b) ^ 2 / (s_x + s_b) +
        (s_x + s_b) / (2 * s_x * s_b) * (X - (s_b * μ + s_x * b) / (s_x + s_b)) ^ 2 := by
  rw [doubleWellStepF_apply]
  field_simp [hs_x, hs_b, hs_sum]
  ring

/-- Global minimum `φ = (1 / 2) * (μ - b)² / (s_x + s_b)` of `doubleWellStepF` at
`X* = (s_b * μ + s_x * b) / (s_x + s_b)` (line 497). -/
theorem min_doubleWellStepF {s_x s_b : ℝ} (hs_x : 0 < s_x) (hs_b : 0 < s_b) (μ b : ℝ) :
    IsMinOn (doubleWellStepF μ s_x s_b b) Set.univ ((s_b * μ + s_x * b) / (s_x + s_b)) ∧
      doubleWellStepF μ s_x s_b b ((s_b * μ + s_x * b) / (s_x + s_b)) =
        (1 / 2 : ℝ) * (μ - b) ^ 2 / (s_x + s_b) ∧
      ∀ X : ℝ, (1 / 2 : ℝ) * (μ - b) ^ 2 / (s_x + s_b) ≤ doubleWellStepF μ s_x s_b b X := by
  have hSum : 0 < s_x + s_b := by linarith
  have hAt : doubleWellStepF μ s_x s_b b ((s_b * μ + s_x * b) / (s_x + s_b)) =
      (1 / 2 : ℝ) * (μ - b) ^ 2 / (s_x + s_b) := by
    rw [doubleWellStepF_eq_completion hs_x.ne' hs_b.ne' hSum.ne']; ring
  have hLb : ∀ X : ℝ, (1 / 2 : ℝ) * (μ - b) ^ 2 / (s_x + s_b) ≤ doubleWellStepF μ s_x s_b b X := by
    intro X
    rw [doubleWellStepF_eq_completion hs_x.ne' hs_b.ne' hSum.ne']
    have hNonneg : 0 ≤ (s_x + s_b) / (2 * s_x * s_b) *
        (X - (s_b * μ + s_x * b) / (s_x + s_b)) ^ 2 := by positivity
    linarith
  exact ⟨fun X _ ↦ hAt ▸ hLb X, hAt, hLb⟩

/-- Exact one-step implicit sampling map `X(ξ) = X* + √(s_x s_b / (s_x + s_b)) ξ` for
`doubleWellStepF`. -/
def doubleWellStepMap (μ s_x s_b b ξ : ℝ) : ℝ :=
  (s_b * μ + s_x * b) / (s_x + s_b) + √(s_x * s_b / (s_x + s_b)) * ξ

/-- Minimum-potential offset `φ = (1 / 2) * (μ - b)² / (s_x + s_b)` for `doubleWellStepF`. -/
def doubleWellStepPhi (μ s_x s_b b : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (μ - b) ^ 2 / (s_x + s_b)

/-- The Jacobian `|X'(ξ)|` of `doubleWellStepMap` equals `√(s_x s_b / (s_x + s_b))` identically,
independent of both the reference draw `ξ` and particle state `μ` (line 498). -/
theorem implicitJacobianScalar_doubleWellStepMap (μ s_x s_b b ξ : ℝ) :
    implicitJacobianScalar (doubleWellStepMap μ s_x s_b b) ξ = √(s_x * s_b / (s_x + s_b)) := by
  have hD : HasDerivAt (doubleWellStepMap μ s_x s_b b) (√(s_x * s_b / (s_x + s_b))) ξ := by
    have h1 : HasDerivAt (doubleWellStepMap μ s_x s_b b)
        (0 + √(s_x * s_b / (s_x + s_b)) * 1) ξ :=
      (hasDerivAt_const ξ ((s_b * μ + s_x * b) / (s_x + s_b))).add
        ((hasDerivAt_id ξ).const_mul (√(s_x * s_b / (s_x + s_b))))
    rw [zero_add, mul_one] at h1
    exact h1
  rw [implicitJacobianScalar_apply, hD.deriv, abs_of_nonneg (Real.sqrt_nonneg _)]

/-- `doubleWellStepMap` is a global scalar implicit sampling map on `Set.univ` for
`doubleWellStepF` with constant particle-independent offset `doubleWellStepPhi`. -/
theorem isImplicitSampleMapScalar_doubleWellStepMap {s_x s_b : ℝ} (hs_x : 0 < s_x) (hs_b : 0 < s_b)
    (μ b : ℝ) :
    IsImplicitSampleMapScalar (doubleWellStepF μ s_x s_b b) (fun _ ↦ doubleWellStepPhi μ s_x s_b b)
      (doubleWellStepMap μ s_x s_b b) Set.univ := by
  have hSum : 0 < s_x + s_b := by linarith
  have hVarPos : 0 < s_x * s_b / (s_x + s_b) := by positivity
  have hSqrtPos : 0 < √(s_x * s_b / (s_x + s_b)) := Real.sqrt_pos.mpr hVarPos
  refine IsImplicitSampleMapScalar.of_univ ?_ ?_ ?_
  · refine ⟨fun ξ₁ ξ₂ hEq ↦ ?_, fun x ↦ ?_⟩
    · simp only [doubleWellStepMap, add_right_inj] at hEq
      exact mul_left_cancel₀ hSqrtPos.ne' hEq
    · refine ⟨(x - (s_b * μ + s_x * b) / (s_x + s_b)) / √(s_x * s_b / (s_x + s_b)), ?_⟩
      simp only [doubleWellStepMap]; field_simp [hSqrtPos.ne']; ring
  · intro ξ
    exact (((hasDerivAt_id ξ).const_mul (√(s_x * s_b / (s_x + s_b)))).const_add
      ((s_b * μ + s_x * b) / (s_x + s_b))).differentiableAt
  · intro ξ
    rw [doubleWellStepF_eq_completion hs_x.ne' hs_b.ne' hSum.ne', doubleWellStepMap,
      doubleWellStepPhi]
    have hCenter : (s_b * μ + s_x * b) / (s_x + s_b) + √(s_x * s_b / (s_x + s_b)) * ξ -
        (s_b * μ + s_x * b) / (s_x + s_b) = √(s_x * s_b / (s_x + s_b)) * ξ := by ring
    rw [hCenter, mul_pow, Real.sq_sqrt hVarPos.le, add_sub_cancel_left]
    field_simp [hs_x.ne', hs_b.ne', hSum.ne']

end DoubleWell

/-! ### Part 2: Linear Rare-Event Gaussian Posterior, Table III & High-Dimensional Contrast -/

section LinearRareEvent

/-- Rare-event linear observation potential `F(x) = x² / (2 σ) + (x - b)² / (2 s)` (Equation (10)
with `h(x) = x`, lines 537–630). -/
def linearRareEventF (σ s b x : ℝ) : ℝ := x ^ 2 / (2 * σ) + (x - b) ^ 2 / (2 * s)

theorem linearRareEventF_def (σ s b : ℝ) :
    linearRareEventF σ s b = fun x ↦ x ^ 2 / (2 * σ) + (x - b) ^ 2 / (2 * s) := by rfl

@[simp, grind =]
theorem linearRareEventF_apply (σ s b x : ℝ) :
    linearRareEventF σ s b x = x ^ 2 / (2 * σ) + (x - b) ^ 2 / (2 * s) := by rfl

/-- Exact posterior variance `σ * s / (σ + s)` of the linear Gaussian model. -/
def linearRareEventPostVar (σ s : ℝ) : ℝ := σ * s / (σ + s)

theorem linearRareEventPostVar_def (σ s : ℝ) :
    linearRareEventPostVar σ s = σ * s / (σ + s) := by rfl

@[simp, grind =]
theorem linearRareEventPostVar_apply (σ s : ℝ) :
    linearRareEventPostVar σ s = σ * s / (σ + s) := by rfl

/-- Exact posterior mean `σ * b / (σ + s)` of the linear Gaussian model. -/
def linearRareEventPostMean (σ s b : ℝ) : ℝ := σ * b / (σ + s)

theorem linearRareEventPostMean_def (σ s b : ℝ) :
    linearRareEventPostMean σ s b = σ * b / (σ + s) := by rfl

@[simp, grind =]
theorem linearRareEventPostMean_apply (σ s b : ℝ) :
    linearRareEventPostMean σ s b = σ * b / (σ + s) := by rfl

/-- Normalized posterior probability density `exp(-F(x)) / ∫ y, exp(-F(y))` for the linear
rare-event model. -/
def linearRareEventPostPDF (σ s b x : ℝ) : ℝ :=
  Real.exp (-linearRareEventF σ s b x) / (∫ y, Real.exp (-linearRareEventF σ s b y))

theorem linearRareEventPostPDF_def (σ s b : ℝ) :
    linearRareEventPostPDF σ s b = fun x ↦
      Real.exp (-linearRareEventF σ s b x) / (∫ y, Real.exp (-linearRareEventF σ s b y)) := by
  rfl

@[simp, grind =]
theorem linearRareEventPostPDF_apply (σ s b x : ℝ) :
    linearRareEventPostPDF σ s b x =
      Real.exp (-linearRareEventF σ s b x) / (∫ y, Real.exp (-linearRareEventF σ s b y)) := by rfl

private lemma gaussian_general_integrals (m : ℝ) {v : ℝ} (hv : 0 < v) :
    Integrable (fun x : ℝ ↦ Real.exp (-(x - m) ^ 2 / (2 * v))) volume ∧
      Integrable (fun x : ℝ ↦ x * Real.exp (-(x - m) ^ 2 / (2 * v))) volume ∧
      (∫ x : ℝ, Real.exp (-(x - m) ^ 2 / (2 * v))) = √(2 * Real.pi * v) ∧
      (∫ x : ℝ, x * Real.exp (-(x - m) ^ 2 / (2 * v))) = m * √(2 * Real.pi * v) := by
  let vNN : ℝ≥0 := Real.toNNReal v
  have hvCoe : (vNN : ℝ) = v := Real.coe_toNNReal v hv.le
  have hvNe : vNN ≠ 0 := ne_of_gt (Real.toNNReal_pos.mpr hv)
  have hSqrtPos : 0 < √(2 * Real.pi * v) := by positivity
  have hPDFEq : ∀ x : ℝ, √(2 * Real.pi * v) * gaussianPDFReal m vNN x =
      Real.exp (-(x - m) ^ 2 / (2 * v)) := fun x ↦ by
    rw [gaussianPDFReal, hvCoe]
    rw [mul_inv_cancel_left₀ hSqrtPos.ne']
  have hInt1G : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (gaussianReal m vNN) := integrable_const 1
  rw [TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul hvNe]
    at hInt1G
  have hInt1 : Integrable (fun x : ℝ ↦ Real.exp (-(x - m) ^ 2 / (2 * v))) volume :=
    (hInt1G.const_mul √(2 * Real.pi * v)).congr (Eventually.of_forall fun x ↦ by
      dsimp only; rw [smul_eq_mul, mul_one, hPDFEq x])
  have hIntIdG : Integrable (fun x : ℝ ↦ x) (gaussianReal m vNN) :=
    (memLp_id_gaussianReal' (μ := m) (v := vNN) 1 (by simp)).integrable le_rfl
  rw [TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul hvNe]
    at hIntIdG
  have hIntId : Integrable (fun x : ℝ ↦ x * Real.exp (-(x - m) ^ 2 / (2 * v))) volume :=
    (hIntIdG.const_mul √(2 * Real.pi * v)).congr (Eventually.of_forall fun x ↦ by
      dsimp only; rw [smul_eq_mul, ← mul_assoc, hPDFEq x, mul_comm])
  have hVal1 : (∫ x : ℝ, Real.exp (-(x - m) ^ 2 / (2 * v))) = √(2 * Real.pi * v) := by
    have hProb : ∫ x : ℝ, gaussianPDFReal m vNN x = 1 := by
      have := integral_gaussianReal_eq_integral_smul (μ := m) (v := vNN) hvNe
        (f := fun _ : ℝ ↦ (1 : ℝ))
      simpa using this.symm
    simp_rw [← hPDFEq, integral_const_mul, hProb, mul_one]
  have hValId : (∫ x : ℝ, x * Real.exp (-(x - m) ^ 2 / (2 * v))) = m * √(2 * Real.pi * v) := by
    have hMean : ∫ x : ℝ, gaussianPDFReal m vNN x * x = m := by
      have := integral_gaussianReal_eq_integral_smul (μ := m) (v := vNN) hvNe
        (f := fun x : ℝ ↦ x)
      have hId : ∫ x : ℝ, x ∂gaussianReal m vNN = m := integral_id_gaussianReal
      rw [hId] at this; simpa [smul_eq_mul] using this.symm
    have hRw : (fun x : ℝ ↦ x * Real.exp (-(x - m) ^ 2 / (2 * v))) =
        fun x ↦ √(2 * Real.pi * v) * (gaussianPDFReal m vNN x * x) :=
      funext fun x ↦ by rw [← mul_assoc, hPDFEq x, mul_comm]
    rw [hRw, integral_const_mul, hMean, mul_comm]
  exact ⟨hInt1, hIntId, hVal1, hValId⟩

private lemma linearRareEventF_eq_completion {σ s : ℝ} (hσ : σ ≠ 0) (hs : s ≠ 0)
    (hSum : σ + s ≠ 0) (b x : ℝ) :
    linearRareEventF σ s b x =
      b ^ 2 / (2 * (σ + s)) +
        (x - linearRareEventPostMean σ s b) ^ 2 / (2 * linearRareEventPostVar σ s) := by
  rw [linearRareEventF_apply, linearRareEventPostMean_apply, linearRareEventPostVar_apply]
  field_simp [hσ, hs, hSum]; ring

/-- Exact integrability and Gaussian partition function for `exp(-linearRareEventF σ s b x)`. -/
theorem integral_exp_neg_linearRareEventF {σ s : ℝ} (hσ : 0 < σ) (hs : 0 < s) (b : ℝ) :
    Integrable (fun x ↦ Real.exp (-linearRareEventF σ s b x)) volume ∧
      ∫ x, Real.exp (-linearRareEventF σ s b x) =
        Real.exp (-b ^ 2 / (2 * (σ + s))) * √(2 * Real.pi * linearRareEventPostVar σ s) := by
  have hSum : 0 < σ + s := by linarith
  have hVarPos : 0 < linearRareEventPostVar σ s := by
    rw [linearRareEventPostVar_apply]; positivity
  obtain ⟨hInt, _, hVal, _⟩ := gaussian_general_integrals (linearRareEventPostMean σ s b) hVarPos
  have hFac : ∀ x : ℝ, Real.exp (-linearRareEventF σ s b x) =
      Real.exp (-b ^ 2 / (2 * (σ + s))) *
        Real.exp (-(x - linearRareEventPostMean σ s b) ^ 2 / (2 * linearRareEventPostVar σ s)) :=
    fun x ↦ by
      rw [linearRareEventF_eq_completion hσ.ne' hs.ne' hSum.ne', ← Real.exp_add]
      congr 1; ring
  refine ⟨(hInt.const_mul (Real.exp (-b ^ 2 / (2 * (σ + s))))).congr
    (Eventually.of_forall fun x ↦ (hFac x).symm), ?_⟩
  simp_rw [hFac, integral_const_mul, hVal]

/-- Exact posterior mean `∫ x, x * linearRareEventPostPDF σ s b x = σ * b / (σ + s)` for all
`σ > 0, s > 0, b : ℝ`. -/
theorem integral_mul_linearRareEventPostPDF {σ s : ℝ} (hσ : 0 < σ) (hs : 0 < s) (b : ℝ) :
    ∫ x, x * linearRareEventPostPDF σ s b x = σ * b / (σ + s) := by
  have hSum : 0 < σ + s := by linarith
  have hVarPos : 0 < linearRareEventPostVar σ s := by
    rw [linearRareEventPostVar_apply]; positivity
  obtain ⟨_, _, _, hValId⟩ := gaussian_general_integrals (linearRareEventPostMean σ s b) hVarPos
  obtain ⟨_, hZVal⟩ := integral_exp_neg_linearRareEventF hσ hs b
  have hFac : ∀ x : ℝ, x * Real.exp (-linearRareEventF σ s b x) =
      Real.exp (-b ^ 2 / (2 * (σ + s))) *
        (x * Real.exp (-(x - linearRareEventPostMean σ s b) ^ 2 /
          (2 * linearRareEventPostVar σ s))) := fun x ↦ by
    rw [linearRareEventF_eq_completion hσ.ne' hs.ne' hSum.ne', neg_add, Real.exp_add,
      ← neg_div, ← neg_div]
    ring
  have hNum : ∫ x, x * Real.exp (-linearRareEventF σ s b x) =
      Real.exp (-b ^ 2 / (2 * (σ + s))) *
        (linearRareEventPostMean σ s b * √(2 * Real.pi * linearRareEventPostVar σ s)) := by
    simp_rw [hFac, integral_const_mul, hValId]
  simp_rw [linearRareEventPostPDF_apply, ← mul_div_assoc]
  rw [integral_div, hNum, hZVal, linearRareEventPostMean_apply]
  have hcNe : Real.exp (-b ^ 2 / (2 * (σ + s))) * √(2 * Real.pi * linearRareEventPostVar σ s) ≠ 0 :=
    by positivity
  field_simp [hcNe]

/-- Constant-weight Radon–Nikodym optimality for the linear rare-event model: for every `b : ℝ`,
the implicit sampling map `doubleWellStepMap 0 σ s b` has constant weight and unit Radon–Nikodym
derivative with respect to `posteriorMeasureScalar (linearRareEventF σ s b)`, assigning exact mass
`1 / K` to every equiprobable posterior quantile interval (Table II). -/
theorem rnDeriv_linearRareEventMap_eq_one {σ s : ℝ} (hσ : 0 < σ) (hs : 0 < s) (b : ℝ) :
    let X := doubleWellStepMap 0 σ s b
    ((gaussianReal 0 1).map X).rnDeriv (posteriorMeasureScalar (linearRareEventF σ s b)) =ᵐ[
        posteriorMeasureScalar (linearRareEventF σ s b)] 1 ∧
      ∀ (K : ℕ) (S : Set ℝ), posteriorMeasureScalar (linearRareEventF σ s b) S = 1 / (K : ℝ≥0∞) →
        ((gaussianReal 0 1).map X) S = 1 / (K : ℝ≥0∞) := by
  dsimp only
  have hEqF : linearRareEventF σ s b = doubleWellStepF 0 σ s b := by
    ext x; simp [linearRareEventF_apply, doubleWellStepF_apply]
  rw [hEqF]
  have hMap := isImplicitSampleMapScalar_doubleWellStepMap hσ hs 0 b
  let c : ℝ := Real.exp (-doubleWellStepPhi 0 σ s b) * √(σ * s / (σ + s))
  have hcPos : 0 < c := by dsimp [c]; positivity
  have hc : ∀ ξ ∈ (Set.univ : Set ℝ),
      implicitWeightScalar (fun _ ↦ doubleWellStepPhi 0 σ s b) (doubleWellStepMap 0 σ s b) ξ = c :=
    fun ξ _ ↦ by
      rw [implicitWeightScalar_apply, implicitJacobianScalar_doubleWellStepMap 0 σ s b ξ]
  have hInt : Integrable (fun x ↦ Real.exp (-doubleWellStepF 0 σ s b x)) volume := by
    rw [← hEqF]; exact (integral_exp_neg_linearRareEventF hσ hs b).1
  exact rnDeriv_and_quantile_map_gaussianReal_posteriorMeasureScalar hMap hcPos hc hInt

/-- Exact Table III posterior means at `σ = s = 1 / 10` for `b ∈ {0, 1 / 2, 1, 3 / 2, 2}`
(lines 613–630). -/
theorem tableIII_exact_means :
    (∫ x, x * linearRareEventPostPDF (1 / 10) (1 / 10) 0 x) = 0 ∧
      (∫ x, x * linearRareEventPostPDF (1 / 10) (1 / 10) (1 / 2) x) = 1 / 4 ∧
      (∫ x, x * linearRareEventPostPDF (1 / 10) (1 / 10) 1 x) = 1 / 2 ∧
      (∫ x, x * linearRareEventPostPDF (1 / 10) (1 / 10) (3 / 2) x) = 3 / 4 ∧
      (∫ x, x * linearRareEventPostPDF (1 / 10) (1 / 10) 2 x) = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [integral_mul_linearRareEventPostPDF (by norm_num) (by norm_num)]; norm_num)

/-- High-dimensional standard importance-sampling weight `exp(-‖x - b‖² / (2 s))` on `ℝ^m`. -/
def stdISHighDimWeight {m : ℕ} (s : ℝ) (b x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  Real.exp (-‖x - b‖ ^ 2 / (2 * s))

theorem stdISHighDimWeight_def {m : ℕ} (s : ℝ) (b : EuclideanSpace ℝ (Fin m)) :
    stdISHighDimWeight s b = fun x ↦ Real.exp (-‖x - b‖ ^ 2 / (2 * s)) := by rfl

@[simp, grind =]
theorem stdISHighDimWeight_apply {m : ℕ} (s : ℝ) (b x : EuclideanSpace ℝ (Fin m)) :
    stdISHighDimWeight s b x = Real.exp (-‖x - b‖ ^ 2 / (2 * s)) := by rfl

private lemma scalar_prior_obs_moment {σ s : ℝ} (hσ : 0 < σ) (hs : 0 < s) (β : ℝ) :
    Integrable (fun t : ℝ ↦ Real.exp (-(√σ * t - β) ^ 2 / (2 * s))) (gaussianReal 0 1) ∧
      (∫ t : ℝ, Real.exp (-(√σ * t - β) ^ 2 / (2 * s)) ∂(gaussianReal 0 1)) =
        (s / (σ + s)) ^ ((1 : ℝ) / 2) * Real.exp (-β ^ 2 / (2 * (σ + s))) := by
  have hSum : 0 < σ + s := by linarith
  let v : ℝ := s / (σ + s)
  let μ : ℝ := √σ * β / (σ + s)
  have hvPos : 0 < v := by dsimp [v]; positivity
  obtain ⟨hIntG, _, hValG, _⟩ := gaussian_general_integrals μ hvPos
  have hComp : ∀ t : ℝ, t ^ 2 / 2 + (√σ * t - β) ^ 2 / (2 * s) =
      β ^ 2 / (2 * (σ + s)) + (t - μ) ^ 2 / (2 * v) := fun t ↦ by
    dsimp [v, μ]
    have hSqrtSq : √σ ^ 2 - σ = 0 := sub_eq_zero.mpr (Real.sq_sqrt hσ.le)
    have h1 : (t - √σ * β / (σ + s)) ^ 2 / (2 * (s / (σ + s))) =
        ((σ + s) * t - √σ * β) ^ 2 / (2 * s * (σ + s)) := by
      field_simp [hs.ne', hSum.ne']
    rw [h1, div_add_div _ _ (by positivity) (by positivity),
      div_add_div _ _ (by positivity) (by positivity),
      div_eq_div_iff (by positivity) (by positivity)]
    linear_combination 8 * s * (σ + s) * ((σ + s) * t ^ 2 - β ^ 2) * hSqrtSq
  let c : ℝ := (√(2 * Real.pi))⁻¹ * Real.exp (-β ^ 2 / (2 * (σ + s)))
  have hProdEq : ∀ t : ℝ, gaussianPDFReal 0 1 t * Real.exp (-(√σ * t - β) ^ 2 / (2 * s)) =
      c * Real.exp (-(t - μ) ^ 2 / (2 * v)) := fun t ↦ by
    rw [TauCeti.Probability.gaussianPDFReal_zero_one]
    dsimp [c]
    rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
    congr 2
    have hNeg := congrArg Neg.neg (hComp t)
    simpa only [neg_add, neg_div] using hNeg
  have hInt :
      Integrable (fun t : ℝ ↦ Real.exp (-(√σ * t - β) ^ 2 / (2 * s))) (gaussianReal 0 1) := by
    rw [TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul one_ne_zero]
    exact (hIntG.const_mul c).congr (Eventually.of_forall fun t ↦ by
      dsimp only; rw [smul_eq_mul, hProdEq t])
  refine ⟨hInt, ?_⟩
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have hRw : (fun t : ℝ ↦ gaussianPDFReal 0 1 t • Real.exp (-(√σ * t - β) ^ 2 / (2 * s))) =
      fun t ↦ c * Real.exp (-(t - μ) ^ 2 / (2 * v)) := funext fun t ↦ by
    rw [smul_eq_mul, hProdEq t]
  rw [hRw, integral_const_mul, hValG]
  dsimp [c, v]
  have hSqrtSplit : √(2 * Real.pi * (s / (σ + s))) = √(2 * Real.pi) * √(s / (σ + s)) :=
    Real.sqrt_mul (by positivity) _
  have hPiNe : √(2 * Real.pi) ≠ 0 := by positivity
  rw [hSqrtSplit, Real.sqrt_eq_rpow (s / (σ + s))]
  field_simp [hPiNe]

private lemma integral_stdISHighDimWeight_firstMoment {m : ℕ} {σ s : ℝ} (hσ : 0 < σ) (hs : 0 < s)
    (b : EuclideanSpace ℝ (Fin m)) :
    (∫ ξ, stdISHighDimWeight s b (√σ • ξ) ∂(stdRefMeasure m)) =
      (s / (σ + s)) ^ ((m : ℝ) / 2) * Real.exp (-‖b‖ ^ 2 / (2 * (σ + s))) := by
  have hSum : 0 < σ + s := by linarith
  have hLaw : stdRefMeasure m =
      (Measure.pi fun _ : Fin m ↦ (gaussianReal 0 1 : Measure ℝ)).map (WithLp.toLp 2) := by
    rw [stdRefMeasure_def, ← multivariateGaussian_zero_one,
      TauCeti.Probability.multivariateGaussian_one_eq_map_pi]
    rfl
  let f : Fin m → ℝ → ℝ := fun i t ↦ Real.exp (-(√σ * t - b i) ^ 2 / (2 * s))
  have hFac : ∀ x : Fin m → ℝ, stdISHighDimWeight s b (√σ • WithLp.toLp 2 x) =
      ∏ i : Fin m, f i (x i) := fun x ↦ by
    rw [stdISHighDimWeight_apply, EuclideanSpace.norm_sq_eq]
    have hSumCoord : (∑ i : Fin m, ‖(√σ • WithLp.toLp 2 x - b) i‖ ^ 2) =
        ∑ i : Fin m, (√σ * x i - b i) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs]; rfl
    rw [hSumCoord, neg_div, Finset.sum_div, ← Finset.sum_neg_distrib, Real.exp_sum]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    dsimp [f]; congr 1; ring
  have hMeas : AEMeasurable (WithLp.toLp 2 : (Fin m → ℝ) → EuclideanSpace ℝ (Fin m))
      (Measure.pi fun _ : Fin m ↦ (gaussianReal 0 1 : Measure ℝ)) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).measurable.aemeasurable
  have hCont : AEStronglyMeasurable (fun ξ : EuclideanSpace ℝ (Fin m) ↦
      stdISHighDimWeight s b (√σ • ξ))
      ((Measure.pi fun _ : Fin m ↦ (gaussianReal 0 1 : Measure ℝ)).map (WithLp.toLp 2)) :=
    Continuous.aestronglyMeasurable (by unfold stdISHighDimWeight; fun_prop)
  rw [hLaw, integral_map hMeas hCont]
  simp_rw [hFac]
  rw [MeasureTheory.integral_fintype_prod_eq_prod]
  simp_rw [f, (scalar_prior_obs_moment hσ hs _).2]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.exp_sum,
    EuclideanSpace.norm_sq_eq]
  congr 2
  · ring
  · simp_rw [Real.norm_eq_abs, sq_abs, neg_div, Finset.sum_div, Finset.sum_neg_distrib]

/-- Exact high-dimensional Bickel–Li–Bengtsson second-to-first-moment ratio for standard importance
sampling in `m` dimensions (`σ > 0, s > 0, b : EuclideanSpace ℝ (Fin m)`). -/
theorem stdIS_highDim_secondMomentRatio {m : ℕ} {σ s : ℝ} (hσ : 0 < σ) (hs : 0 < s)
    (b : EuclideanSpace ℝ (Fin m)) :
    (∫ ξ, (stdISHighDimWeight s b (√σ • ξ)) ^ 2 ∂(stdRefMeasure m)) /
        (∫ ξ, stdISHighDimWeight s b (√σ • ξ) ∂(stdRefMeasure m)) ^ 2 =
      ((σ + s) ^ 2 / (s * (2 * σ + s))) ^ ((m : ℝ) / 2) *
        Real.exp (σ * ‖b‖ ^ 2 / ((σ + s) * (2 * σ + s))) := by
  have hSum1 : 0 < σ + s := by linarith
  have hSum2 : 0 < 2 * σ + s := by linarith
  have hHalfS : 0 < s / 2 := by linarith
  have hSqEq : (fun ξ ↦ (stdISHighDimWeight s b (√σ • ξ)) ^ 2) =
      fun ξ ↦ stdISHighDimWeight (s / 2) b (√σ • ξ) := funext fun ξ ↦ by
    simp only [stdISHighDimWeight_apply, ← Real.exp_nat_mul]
    congr 1; push_cast; ring
  rw [hSqEq, integral_stdISHighDimWeight_firstMoment hσ hHalfS b,
    integral_stdISHighDimWeight_firstMoment hσ hs b]
  have hBaseEq : (s / 2) / (σ + s / 2) = s / (2 * σ + s) := by field_simp
  have hDenPow : ((s / (σ + s)) ^ ((m : ℝ) / 2)) ^ 2 = ((s / (σ + s)) ^ 2) ^ ((m : ℝ) / 2) := by
    rw [← Real.rpow_natCast ((s / (σ + s)) ^ ((m : ℝ) / 2)) 2,
      ← Real.rpow_mul (by positivity), ← Real.rpow_natCast (s / (σ + s)) 2,
      ← Real.rpow_mul (by positivity)]
    congr 1; ring
  have hPowRatio : (s / (2 * σ + s)) ^ ((m : ℝ) / 2) / ((s / (σ + s)) ^ ((m : ℝ) / 2)) ^ 2 =
      ((σ + s) ^ 2 / (s * (2 * σ + s))) ^ ((m : ℝ) / 2) := by
    rw [hDenPow, ← Real.div_rpow (by positivity) (by positivity)]
    congr 1; field_simp [hs.ne', hSum1.ne', hSum2.ne']
  have hExpRatio : Real.exp (-‖b‖ ^ 2 / (2 * (σ + s / 2))) /
      (Real.exp (-‖b‖ ^ 2 / (2 * (σ + s)))) ^ 2 =
      Real.exp (σ * ‖b‖ ^ 2 / ((σ + s) * (2 * σ + s))) := by
    rw [← Real.exp_nat_mul, ← Real.exp_sub]
    congr 1; push_cast; field_simp [hSum1.ne', hSum2.ne']; ring
  calc
    ((s / 2) / (σ + s / 2)) ^ ((m : ℝ) / 2) * Real.exp (-‖b‖ ^ 2 / (2 * (σ + s / 2))) /
        ((s / (σ + s)) ^ ((m : ℝ) / 2) * Real.exp (-‖b‖ ^ 2 / (2 * (σ + s)))) ^ 2 =
      ((s / (2 * σ + s)) ^ ((m : ℝ) / 2) / ((s / (σ + s)) ^ ((m : ℝ) / 2)) ^ 2) *
        (Real.exp (-‖b‖ ^ 2 / (2 * (σ + s / 2))) /
          (Real.exp (-‖b‖ ^ 2 / (2 * (σ + s)))) ^ 2) := by
      rw [hBaseEq]; ring
    _ = ((σ + s) ^ 2 / (s * (2 * σ + s))) ^ ((m : ℝ) / 2) *
          Real.exp (σ * ‖b‖ ^ 2 / ((σ + s) * (2 * σ + s))) := by
      rw [hPowRatio, hExpRatio]

/-- For every `σ > 0, s > 0`, the variance growth base `(σ + s)² / (s (2 σ + s))` is strictly
greater than `1`, so even at `b = 0` the relative importance-weight variance
`𝔼[W²] / (𝔼[W])² - 1` is strictly positive for all `m ≥ 1` and diverges exponentially to `+∞` as
`m → ∞` (Bickel–Li–Bengtsson curse of dimensionality, lines 631–637). -/
theorem stdIS_highDim_relVar_pos_and_tendsto_atTop {σ s : ℝ} (hσ : 0 < σ) (hs : 0 < s) :
    1 < (σ + s) ^ 2 / (s * (2 * σ + s)) ∧
      (∀ (m : ℕ), 1 ≤ m →
        0 < (∫ ξ, (stdISHighDimWeight s (0 : EuclideanSpace ℝ (Fin m)) (√σ • ξ)) ^ 2
              ∂(stdRefMeasure m)) /
            (∫ ξ, stdISHighDimWeight s (0 : EuclideanSpace ℝ (Fin m)) (√σ • ξ)
              ∂(stdRefMeasure m)) ^ 2 - 1) ∧
      Tendsto (fun m : ℕ ↦
        (∫ ξ, (stdISHighDimWeight s (0 : EuclideanSpace ℝ (Fin m)) (√σ • ξ)) ^ 2
            ∂(stdRefMeasure m)) /
          (∫ ξ, stdISHighDimWeight s (0 : EuclideanSpace ℝ (Fin m)) (√σ • ξ)
            ∂(stdRefMeasure m)) ^ 2 - 1) atTop atTop := by
  have hBaseGt : 1 < (σ + s) ^ 2 / (s * (2 * σ + s)) := by
    rw [one_lt_div (by positivity)]; nlinarith [sq_pos_of_pos hσ]
  have hAtZero : ∀ m : ℕ,
      (∫ ξ, (stdISHighDimWeight s (0 : EuclideanSpace ℝ (Fin m)) (√σ • ξ)) ^ 2
          ∂(stdRefMeasure m)) /
        (∫ ξ, stdISHighDimWeight s (0 : EuclideanSpace ℝ (Fin m)) (√σ • ξ)
          ∂(stdRefMeasure m)) ^ 2 - 1 =
      ((σ + s) ^ 2 / (s * (2 * σ + s))) ^ ((m : ℝ) / 2) - 1 := fun m ↦ by
    rw [stdIS_highDim_secondMomentRatio hσ hs]; simp
  refine ⟨hBaseGt, fun m hm ↦ ?_, ?_⟩
  · rw [hAtZero m]
    have hmPos : (0 : ℝ) < (m : ℝ) / 2 := by
      have : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
      linarith
    linarith [Real.one_lt_rpow hBaseGt hmPos]
  · simp_rw [hAtZero]
    have hExpTop : Tendsto (fun m : ℕ ↦ (m : ℝ) / 2) atTop atTop :=
      Tendsto.atTop_div_const (by norm_num) tendsto_natCast_atTop_atTop
    exact Filter.Tendsto.atTop_add
      ((tendsto_rpow_atTop_of_base_gt_one _ hBaseGt).comp hExpTop) tendsto_const_nhds

/-- Multidimensional linear Gaussian target potential `‖x‖² / (2 σ) + ‖x - b‖² / (2 s)` on `ℝ^m`. -/
def linearRareEventVecF {m : ℕ} (σ s : ℝ) (b x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ‖x‖ ^ 2 / (2 * σ) + ‖x - b‖ ^ 2 / (2 * s)

/-- Multidimensional implicit sampling map
`X(ξ) = (σ / (σ + s)) • b + √(σ s / (σ + s)) • ξ` on `ℝ^m`. -/
def linearRareEventVecMap {m : ℕ} (σ s : ℝ) (b ξ : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) :=
  (σ / (σ + s)) • b + √(σ * s / (σ + s)) • ξ

/-- Constant minimum-potential offset `‖b‖² / (2 (σ + s))` on `ℝ^m`. -/
def linearRareEventVecPhi {m : ℕ} (σ s : ℝ) (b : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ‖b‖ ^ 2 / (2 * (σ + s))

/-- In contrast to standard importance sampling, the implicit filter solves
`F(X(ξ)) - φ = ‖ξ‖² / 2` globally on `ℝ^m` with strictly positive constant weight
`exp(-‖b‖² / (2 (σ + s))) * √(σ s / (σ + s))^m` (zero variance in every dimension `m`,
lines 635–637). -/
theorem implicitFilter_highDim_weight_const {m : ℕ} {σ s : ℝ} (hσ : 0 < σ) (hs : 0 < s)
    (b : EuclideanSpace ℝ (Fin m)) :
    IsImplicitSampleMap (linearRareEventVecF σ s b) (fun _ ↦ linearRareEventVecPhi σ s b)
        (linearRareEventVecMap σ s b) Set.univ ∧
      ∀ ξ : EuclideanSpace ℝ (Fin m),
        implicitWeight (fun _ ↦ linearRareEventVecPhi σ s b) (linearRareEventVecMap σ s b) ξ =
          Real.exp (-‖b‖ ^ 2 / (2 * (σ + s))) * (√(σ * s / (σ + s))) ^ m := by
  have hSum : 0 < σ + s := by linarith
  have hVarPos : 0 < σ * s / (σ + s) := by positivity
  let a : ℝ := √(σ * s / (σ + s))
  have haPos : 0 < a := Real.sqrt_pos.mpr hVarPos
  have haSq : a ^ 2 = σ * s / (σ + s) := Real.sq_sqrt hVarPos.le
  let c : EuclideanSpace ℝ (Fin m) := (σ / (σ + s)) • b
  have hFDeriv : ∀ ξ : EuclideanSpace ℝ (Fin m),
      HasFDerivAt (linearRareEventVecMap σ s b)
        (a • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m))) ξ := fun ξ ↦ by
    have hId := (hasFDerivAt_const c ξ).add ((hasFDerivAt_id (𝕜 := ℝ) ξ).const_smul a)
    rw [zero_add] at hId
    exact hId
  have hDet : ∀ ξ : EuclideanSpace ℝ (Fin m),
      implicitJacobian (linearRareEventVecMap σ s b) ξ = a ^ m := fun ξ ↦ by
    rw [implicitJacobian_apply, (hFDeriv ξ).fderiv]
    change |((a • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m)) :
      EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) :
      EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)).det| = a ^ m
    rw [ContinuousLinearMap.toLinearMap_smul, ContinuousLinearMap.coe_id,
      LinearMap.det_smul, LinearMap.det_id, finrank_euclideanSpace_fin, mul_one,
      abs_of_nonneg (pow_nonneg haPos.le m)]
  refine ⟨IsImplicitSampleMap.of_univ ?_ (fun ξ ↦ (hFDeriv ξ).differentiableAt) ?_, fun ξ ↦ ?_⟩
  · refine ⟨fun ξ₁ ξ₂ hEq ↦ ?_, fun x ↦ ?_⟩
    · simp only [linearRareEventVecMap, add_right_inj] at hEq
      exact smul_right_injective _ haPos.ne' hEq
    · refine ⟨a⁻¹ • (x - (σ / (σ + s)) • b), ?_⟩
      rw [linearRareEventVecMap, smul_smul, mul_inv_cancel₀ haPos.ne', one_smul, add_sub_cancel]
  · intro ξ
    rw [linearRareEventVecF, linearRareEventVecMap, linearRareEventVecPhi,
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    simp_rw [Real.norm_eq_abs, sq_abs, Finset.sum_div]
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ((σ / (σ + s)) * b i + a * ξ i) ^ 2 / (2 * σ) +
      ((σ / (σ + s)) * b i + a * ξ i - b i) ^ 2 / (2 * s) -
      b i ^ 2 / (2 * (σ + s)) = (ξ i) ^ 2 / 2
    calc
      ((σ / (σ + s)) * b i + a * ξ i) ^ 2 / (2 * σ) +
          ((σ / (σ + s)) * b i + a * ξ i - b i) ^ 2 / (2 * s) - b i ^ 2 / (2 * (σ + s)) =
        a ^ 2 * ((σ + s) / (2 * σ * s)) * (ξ i) ^ 2 := by
        field_simp [hσ.ne', hs.ne', hSum.ne']; ring
      _ = (ξ i) ^ 2 / 2 := by rw [haSq]; field_simp [hσ.ne', hs.ne', hSum.ne']
  · rw [implicitWeight_apply, hDet ξ, linearRareEventVecPhi, neg_div]

end LinearRareEvent

/-! ### Part 3: Cubic Observation `h(x) = x³`, `$U$`-Shaped Threshold, Chord Substitute & Table V -/

section CubicObservation

/-- Cubic-observation target potential `F(x) = x² / (2 σ) + (x³ - b)² / (2 s)`
(lines 646–648). -/
def cubicObsF (σ s b x : ℝ) : ℝ := x ^ 2 / (2 * σ) + (x ^ 3 - b) ^ 2 / (2 * s)

theorem cubicObsF_def (σ s b : ℝ) :
    cubicObsF σ s b = fun x ↦ x ^ 2 / (2 * σ) + (x ^ 3 - b) ^ 2 / (2 * s) := by rfl

@[simp, grind =]
theorem cubicObsF_apply (σ s b x : ℝ) :
    cubicObsF σ s b x = x ^ 2 / (2 * σ) + (x ^ 3 - b) ^ 2 / (2 * s) := by rfl

/-- Standard parameter specialization `σ = s = 1 / 10` of the cubic-observation potential:
`F(x) = 5 x² + 5 (x³ - b)²` (line 647). -/
def cubicObsStdF (b x : ℝ) : ℝ := 5 * x ^ 2 + 5 * (x ^ 3 - b) ^ 2

theorem cubicObsStdF_def (b : ℝ) :
    cubicObsStdF b = fun x ↦ 5 * x ^ 2 + 5 * (x ^ 3 - b) ^ 2 := by rfl

@[simp, grind =]
theorem cubicObsStdF_apply (b x : ℝ) :
    cubicObsStdF b x = 5 * x ^ 2 + 5 * (x ^ 3 - b) ^ 2 := by rfl

/-- `cubicObsF (1 / 10) (1 / 10) b x` coincides identically with `cubicObsStdF b x`. -/
theorem cubicObsF_std_eq (b x : ℝ) :
    cubicObsF (1 / 10) (1 / 10) b x = cubicObsStdF b x := by
  rw [cubicObsF_apply, cubicObsStdF_apply]; ring

/-- Exact derivative `F'(x) = 10 * x * (1 + 3 * x * (x³ - b))` of `cubicObsStdF b`. -/
theorem hasDerivAt_cubicObsStdF (b x : ℝ) :
    HasDerivAt (cubicObsStdF b) (10 * x * (1 + 3 * x * (x ^ 3 - b))) x := by
  change HasDerivAt (fun y : ℝ ↦ 5 * y ^ 2 + 5 * (y ^ 3 - b) ^ 2) _ x
  have h1 : HasDerivAt (fun y : ℝ ↦ 5 * y ^ 2) (5 * (2 * x ^ 1)) x :=
    (hasDerivAt_pow 2 x).const_mul 5
  have h2 : HasDerivAt (fun y : ℝ ↦ y ^ 3 - b) (3 * x ^ 2) x := by
    simpa using (hasDerivAt_pow 3 x).sub_const b
  have h3 : HasDerivAt (fun y : ℝ ↦ 5 * (y ^ 3 - b) ^ 2)
      (5 * (2 * (x ^ 3 - b) ^ 1 * (3 * x ^ 2))) x :=
    (h2.pow 2).const_mul 5
  convert h1.add h3 using 1; ring

/-- Derivative value `deriv (cubicObsStdF b) x = 10 * x * (1 + 3 * x * (x³ - b))`. -/
@[simp, grind =]
theorem deriv_cubicObsStdF (b x : ℝ) :
    deriv (cubicObsStdF b) x = 10 * x * (1 + 3 * x * (x ^ 3 - b)) :=
  (hasDerivAt_cubicObsStdF b x).deriv

private lemma cubicObsStdF_factor_nonneg_of_abs_le {b : ℝ} (hb : |b| ≤ 4 / (3 * √3)) :
    (∀ x : ℝ, 0 ≤ 1 + 3 * x * (x ^ 3 - b)) ∧
      ∃ s₀ : ℝ, ∀ x : ℝ, x ≠ s₀ → 0 < 1 + 3 * x * (x ^ 3 - b) := by
  have hSqrt3Pos : 0 < √3 := by positivity
  have hSqrt3Sq : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  let r : ℝ := 1 / √3
  have hrPos : 0 < r := by dsimp [r]; positivity
  have hrSq : r ^ 2 = 1 / 3 := by dsimp [r]; rw [div_pow, one_pow, hSqrt3Sq]
  have hrFour : r ^ 4 = 1 / 9 := by
    calc r ^ 4 = (r ^ 2) ^ 2 := by ring
      _ = 1 / 9 := by rw [hrSq]; norm_num
  let s₀ : ℝ := if 0 ≤ b then r else -r
  have hs₀Sq : s₀ ^ 2 = 1 / 3 := by
    dsimp [s₀]; split_ifs <;> simp [hrSq]
  have hs₀Four : s₀ ^ 4 = 1 / 9 := by
    calc s₀ ^ 4 = (s₀ ^ 2) ^ 2 := by ring
      _ = 1 / 9 := by rw [hs₀Sq]; norm_num
  have hThreshEq : 4 / (3 * √3) = 4 * r ^ 3 := by
    dsimp [r]; field_simp [hSqrt3Pos.ne']; rw [hSqrt3Sq]
  let θ : ℝ := |b| / (4 / (3 * √3))
  have hθNonneg : 0 ≤ θ := div_nonneg (abs_nonneg b) (by positivity)
  have hθLe : θ ≤ 1 := (div_le_one (by positivity)).mpr hb
  have hbEq : b = θ * (4 * s₀ ^ 3) := by
    dsimp [θ, s₀]
    split_ifs with h0
    · rw [abs_of_nonneg h0, hThreshEq]
      have hrNe : 4 * r ^ 3 ≠ 0 := by positivity
      field_simp [hrNe]
    · push Not at h0
      rw [abs_of_neg h0, hThreshEq]
      have hrNe : 4 * r ^ 3 ≠ 0 := by positivity
      field_simp [hrNe]
  have hDecomp : ∀ x : ℝ, 1 + 3 * x * (x ^ 3 - b) =
      (1 - θ) * (3 * x ^ 4 + 1) + 3 * θ * (x - s₀) ^ 2 * ((x + s₀) ^ 2 + 2 * s₀ ^ 2) := fun x ↦ by
    rw [hbEq]
    calc
      1 + 3 * x * (x ^ 3 - θ * (4 * s₀ ^ 3)) =
        (1 - θ) * (3 * x ^ 4 + 1) +
          θ * (3 * (x - s₀) ^ 2 * ((x + s₀) ^ 2 + 2 * s₀ ^ 2) + (1 - 9 * s₀ ^ 4)) := by ring
      _ = (1 - θ) * (3 * x ^ 4 + 1) +
          3 * θ * (x - s₀) ^ 2 * ((x + s₀) ^ 2 + 2 * s₀ ^ 2) := by
        rw [hs₀Four]; ring
  refine ⟨fun x ↦ ?_, ⟨s₀, fun x hx ↦ ?_⟩⟩
  · rw [hDecomp x]
    have h1 : 0 ≤ (1 - θ) * (3 * x ^ 4 + 1) := mul_nonneg (by linarith) (by positivity)
    have h2 : 0 ≤ 3 * θ * (x - s₀) ^ 2 * ((x + s₀) ^ 2 + 2 * s₀ ^ 2) := by positivity
    linarith
  · rw [hDecomp x]
    rcases eq_or_lt_of_le hθLe with hθEq | hθLt
    · rw [hθEq]
      simp only [sub_self, zero_mul, zero_add, mul_one]
      have hSubNe : x - s₀ ≠ 0 := sub_ne_zero.mpr hx
      have hs₀SqPos : 0 < 2 * s₀ ^ 2 := by rw [hs₀Sq]; norm_num
      positivity
    · have h1 : 0 < (1 - θ) * (3 * x ^ 4 + 1) := mul_pos (by linarith) (by positivity)
      have h2 : 0 ≤ 3 * θ * (x - s₀) ^ 2 * ((x + s₀) ^ 2 + 2 * s₀ ^ 2) := by positivity
      linarith

private lemma tendsto_cubicObsStdF_atTop (b : ℝ) :
    Tendsto (cubicObsStdF b) atTop atTop := by
  have hBase : Tendsto (fun x : ℝ ↦ (5 : ℝ) * x ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num)).const_mul_atTop (by norm_num)
  refine tendsto_atTop_mono (fun x ↦ ?_) hBase
  rw [cubicObsStdF_apply]; linarith [sq_nonneg (x ^ 3 - b)]

private lemma tendsto_cubicObsStdF_atBot (b : ℝ) :
    Tendsto (cubicObsStdF b) atBot atTop := by
  have hComp : Tendsto (fun x : ℝ ↦ cubicObsStdF b (-x)) atTop atTop := by
    have hBase : Tendsto (fun x : ℝ ↦ (5 : ℝ) * x ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num)).const_mul_atTop (by norm_num)
    refine tendsto_atTop_mono (fun x ↦ ?_) hBase
    rw [cubicObsStdF_apply]; have hSq : (-x) ^ 2 = x ^ 2 := neg_sq x
    rw [hSq]; linarith [sq_nonneg ((-x) ^ 3 - b)]
  unfold cubicObsStdF
  simpa [Function.comp_def] using hComp.comp tendsto_neg_atBot_atTop

private lemma strictAntiOn_Iic_of_split {f : ℝ → ℝ} (s₀ : ℝ)
    (hL : StrictAntiOn f (Set.Iic s₀)) (hR : StrictAntiOn f (Set.Icc s₀ 0)) :
    StrictAntiOn f (Set.Iic 0) := by
  intro x hx y hy hxy
  rcases le_total y s₀ with hyLe | hs₀Le
  · exact hL (le_trans hxy.le hyLe) hyLe hxy
  · rcases le_total s₀ x with hs₀Lex | hxLe
    · exact hR ⟨hs₀Lex, hx⟩ ⟨hs₀Le, hy⟩ hxy
    · rcases eq_or_lt_of_le hxLe with rfl | hxLt
      · exact hR ⟨le_rfl, hx⟩ ⟨hs₀Le, hy⟩ hxy
      · rcases eq_or_lt_of_le hs₀Le with rfl | hyGt
        · exact hL hxLt.le le_rfl hxLt
        · exact lt_trans (hR ⟨le_rfl, le_trans hyGt.le hy⟩ ⟨hyGt.le, hy⟩ hyGt)
            (hL hxLt.le le_rfl hxLt)

private lemma strictMonoOn_Ici_of_split {f : ℝ → ℝ} (s₀ : ℝ)
    (hL : StrictMonoOn f (Set.Icc 0 s₀)) (hR : StrictMonoOn f (Set.Ici s₀)) :
    StrictMonoOn f (Set.Ici 0) := by
  intro x hx y hy hxy
  rcases le_total y s₀ with hyLe | hs₀Le
  · exact hL ⟨hx, le_trans hxy.le hyLe⟩ ⟨hy, hyLe⟩ hxy
  · rcases le_total s₀ x with hs₀Lex | hxLe
    · exact hR hs₀Lex (le_trans hs₀Lex hxy.le) hxy
    · rcases eq_or_lt_of_le hxLe with rfl | hxLt
      · exact hR le_rfl hs₀Le hxy
      · rcases eq_or_lt_of_le hs₀Le with rfl | hyGt
        · exact hL ⟨hx, hxLt.le⟩ ⟨hy, le_rfl⟩ hxLt
        · exact lt_trans (hL ⟨hx, hxLt.le⟩ ⟨le_trans hx hxLt.le, le_rfl⟩ hxLt)
            (hR le_rfl hyGt.le hyGt)

/-- Exact `$U$`-shapedness regime (line 648): for every `b : ℝ` with `|b| ≤ 4 / (3 √3)`, the
factor `1 + 3 x (x³ - b)` is everywhere nonnegative and vanishes at most at a single point, so
`cubicObsStdF b` is strictly `$U$`-shaped about `0`. -/
theorem isUShapedScalar_cubicObsStdF_of_abs_le {b : ℝ} (hb : |b| ≤ 4 / (3 * √3)) :
    IsUShapedScalar (cubicObsStdF b) 0 := by
  obtain ⟨_, s₀, hStrictPos⟩ := cubicObsStdF_factor_nonneg_of_abs_le hb
  have hDiff : Differentiable ℝ (cubicObsStdF b) :=
    fun x ↦ (hasDerivAt_cubicObsStdF b x).differentiableAt
  rw [isUShapedScalar_iff]
  refine ⟨hDiff.continuous, ?_, ?_, tendsto_cubicObsStdF_atBot b, tendsto_cubicObsStdF_atTop b⟩
  · by_cases hs₀Neg : s₀ < 0
    · refine strictAntiOn_Iic_of_split s₀ ?_ ?_
      · exact strictAntiOn_of_deriv_neg (convex_Iic s₀) hDiff.continuous.continuousOn
          fun t ht ↦ by
            have htLt : t < s₀ := by simpa [interior_Iic] using ht
            rw [deriv_cubicObsStdF]
            exact mul_neg_of_neg_of_pos
              (mul_neg_of_pos_of_neg (by norm_num) (lt_trans htLt hs₀Neg)) (hStrictPos t htLt.ne)
      · exact strictAntiOn_of_deriv_neg (convex_Icc s₀ 0) hDiff.continuous.continuousOn
          fun t ht ↦ by
            rw [interior_Icc] at ht
            rw [deriv_cubicObsStdF]
            exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) ht.2)
              (hStrictPos t ht.1.ne')
    · refine strictAntiOn_of_deriv_neg (convex_Iic 0) hDiff.continuous.continuousOn fun t ht ↦ ?_
      have htNeg : t < 0 := by simpa [interior_Iic] using ht
      rw [deriv_cubicObsStdF]
      exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) htNeg)
        (hStrictPos t (by linarith))
  · by_cases hs₀Pos : 0 < s₀
    · refine strictMonoOn_Ici_of_split s₀ ?_ ?_
      · exact strictMonoOn_of_deriv_pos (convex_Icc 0 s₀) hDiff.continuous.continuousOn
          fun t ht ↦ by
            rw [interior_Icc] at ht
            rw [deriv_cubicObsStdF]
            exact mul_pos (mul_pos (by norm_num) ht.1) (hStrictPos t ht.2.ne)
      · exact strictMonoOn_of_deriv_pos (convex_Ici s₀) hDiff.continuous.continuousOn
          fun t ht ↦ by
            have htGt : s₀ < t := by simpa [interior_Ici] using ht
            rw [deriv_cubicObsStdF]
            exact mul_pos (mul_pos (by norm_num) (lt_trans hs₀Pos htGt)) (hStrictPos t htGt.ne')
    · refine strictMonoOn_of_deriv_pos (convex_Ici 0) hDiff.continuous.continuousOn fun t ht ↦ ?_
      have htPos : 0 < t := by simpa [interior_Ici] using ht
      rw [deriv_cubicObsStdF]
      exact mul_pos (mul_pos (by norm_num) htPos) (hStrictPos t (by linarith))

private lemma exists_localMax_between_of_gt_threshold {b : ℝ} (hb : 4 / (3 * √3) < b) :
    ∃ x₁ x₂ x₃ : ℝ, x₁ < x₂ ∧ x₂ < x₃ ∧
      cubicObsStdF b x₁ < cubicObsStdF b x₂ ∧ cubicObsStdF b x₃ < cubicObsStdF b x₂ := by
  have hThreshPos : 0 < 4 / (3 * √3) := by positivity
  have hbPos : 0 < b := lt_trans hThreshPos hb
  let xM : ℝ := (b / 4) ^ ((1 : ℝ) / 3)
  have hxMPos : 0 < xM := Real.rpow_pos_of_pos (by positivity) _
  have hxMCube : xM ^ 3 = b / 4 := by
    dsimp [xM]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hProdGt : 4 / 9 < b * xM := by
    have hCubeGt : (4 / 9 : ℝ) ^ 3 < (b * xM) ^ 3 := by
      rw [mul_pow, hxMCube]
      have hPow4 : (4 / (3 * √3)) ^ 4 < b ^ 4 := pow_lt_pow_left₀ hb hThreshPos.le (by norm_num)
      have hSqrt3Sq : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have hVal4 : (4 / (3 * √3)) ^ 4 = 256 / 729 := by
        rw [div_pow, mul_pow, show (√3 : ℝ) ^ 4 = (√3 ^ 2) ^ 2 by ring, hSqrt3Sq]; norm_num
      linarith
    by_contra hLe; push Not at hLe
    exact not_lt_of_ge (pow_le_pow_left₀ (by positivity) hLe 3) hCubeGt
  let g : ℝ → ℝ := fun x ↦ 1 + 3 * x * (x ^ 3 - b)
  have hgCont : Continuous g := by dsimp [g]; fun_prop
  have hgAtZero : g 0 = 1 := by simp [g]
  have hgAtXM : g xM < 0 := by
    dsimp [g]; rw [hxMCube]; linarith
  have hDiffF : Differentiable ℝ (cubicObsStdF b) :=
    fun x ↦ (hasDerivAt_cubicObsStdF b x).differentiableAt
  have hEvZero : ∀ᶠ x in nhds (0 : ℝ), 0 < g x :=
    hgCont.continuousAt.eventually (Ioi_mem_nhds (by linarith))
  rw [Metric.eventually_nhds_iff] at hEvZero
  obtain ⟨δ₁, hδ₁Pos, hδ₁Ball⟩ := hEvZero
  let u₁ : ℝ := min (δ₁ / 2) (xM / 2)
  have hu₁Pos : 0 < u₁ := lt_min (by positivity) (by positivity)
  have hu₁LtXM : u₁ < xM := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hF0LtFu₁ : cubicObsStdF b 0 < cubicObsStdF b u₁ := by
    obtain ⟨c, hcMem, hcSlope⟩ := exists_deriv_eq_slope (cubicObsStdF b) hu₁Pos
      (hDiffF.continuous.continuousOn) (fun x _ ↦ hDiffF.differentiableAt.differentiableWithinAt)
    have hcPos : 0 < c := hcMem.1
    have hcDist : dist c 0 < δ₁ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hcPos]
      exact lt_of_lt_of_le hcMem.2 (le_trans (min_le_left _ _) (by linarith))
    have hDerivPos : 0 < deriv (cubicObsStdF b) c := by
      rw [deriv_cubicObsStdF]; exact mul_pos (mul_pos (by norm_num) hcPos) (hδ₁Ball hcDist)
    have hFracPos : 0 < (cubicObsStdF b u₁ - cubicObsStdF b 0) / (u₁ - 0) := hcSlope ▸ hDerivPos
    rw [sub_zero, div_pos_iff_of_pos_right hu₁Pos] at hFracPos
    linarith
  have hEvXM : ∀ᶠ x in nhds xM, g x < 0 := hgCont.continuousAt.eventually (Iio_mem_nhds hgAtXM)
  rw [Metric.eventually_nhds_iff] at hEvXM
  obtain ⟨δ₂, hδ₂Pos, hδ₂Ball⟩ := hEvXM
  let d₂ : ℝ := min (δ₂ / 2) (xM / 2)
  have hd₂Pos : 0 < d₂ := lt_min (by positivity) (by positivity)
  let u₂ : ℝ := xM - d₂
  have hu₂Pos : 0 < u₂ := by
    have : d₂ ≤ xM / 2 := min_le_right _ _
    dsimp [u₂]; linarith
  have hu₂LtXM : u₂ < xM := by dsimp [u₂]; linarith
  have hFXMLtFu₂ : cubicObsStdF b xM < cubicObsStdF b u₂ := by
    obtain ⟨c, hcMem, hcSlope⟩ := exists_deriv_eq_slope (cubicObsStdF b) hu₂LtXM
      (hDiffF.continuous.continuousOn) (fun x _ ↦ hDiffF.differentiableAt.differentiableWithinAt)
    have hcPos : 0 < c := lt_trans hu₂Pos hcMem.1
    have hcDist : dist c xM < δ₂ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hcMem.2), neg_sub]
      have : xM - c < d₂ := by dsimp [u₂] at hcMem; linarith [hcMem.1]
      exact lt_of_lt_of_le this (le_trans (min_le_left _ _) (by linarith))
    have hDerivNeg : deriv (cubicObsStdF b) c < 0 := by
      rw [deriv_cubicObsStdF]
      exact mul_neg_of_pos_of_neg (mul_pos (by norm_num) hcPos) (hδ₂Ball hcDist)
    have hFracNeg : (cubicObsStdF b xM - cubicObsStdF b u₂) / (xM - u₂) < 0 :=
      hcSlope ▸ hDerivNeg
    rw [div_neg_iff] at hFracNeg
    rcases hFracNeg with ⟨hNum, _⟩ | ⟨_, hDen⟩
    · linarith
    · linarith
  obtain ⟨p₂, hp₂Mem, hp₂Max⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr hxMPos.le) hDiffF.continuous.continuousOn
  have hp₂GtZero : 0 < p₂ := lt_of_le_of_ne hp₂Mem.1 fun hEq ↦ by
    have hLe : cubicObsStdF b u₁ ≤ cubicObsStdF b p₂ := hp₂Max ⟨hu₁Pos.le, hu₁LtXM.le⟩
    rw [← hEq] at hLe; linarith
  have hp₂LtXM : p₂ < xM := lt_of_le_of_ne hp₂Mem.2 fun hEq ↦ by
    have hLe : cubicObsStdF b u₂ ≤ cubicObsStdF b p₂ := hp₂Max ⟨hu₂Pos.le, hu₂LtXM.le⟩
    rw [hEq] at hLe; linarith
  exact ⟨0, p₂, xM, hp₂GtZero, hp₂LtXM,
    lt_of_lt_of_le hF0LtFu₁ (hp₂Max ⟨hu₁Pos.le, hu₁LtXM.le⟩),
    lt_of_lt_of_le hFXMLtFu₂ (hp₂Max ⟨hu₂Pos.le, hu₂LtXM.le⟩)⟩

/-- For every `b : ℝ` beyond the exact threshold `4 / (3 √3) < |b|`, `cubicObsStdF b` possesses a
strict interior local maximum between two lower points and is therefore not `$U$`-shaped about any
point `z : ℝ`. -/
theorem not_isUShapedScalar_cubicObsStdF_of_gt_threshold {b : ℝ} (hb : 4 / (3 * √3) < |b|) :
    ¬ ∃ z, IsUShapedScalar (cubicObsStdF b) z := by
  have hNonU : ∀ {F : ℝ → ℝ} {x₁ x₂ x₃ : ℝ},
      x₁ < x₂ → x₂ < x₃ → F x₁ < F x₂ → F x₃ < F x₂ → ¬ ∃ z, IsUShapedScalar F z := by
    intro F x₁ x₂ x₃ h12 h23 hF12 hF32 hU
    rcases hU with ⟨z, hU⟩
    rw [isUShapedScalar_iff] at hU
    rcases hU with ⟨_, hAnti, hMono, _, _⟩
    rcases le_total x₂ z with hx₂z | hzx₂
    · exact lt_asymm hF12 (hAnti (le_trans h12.le hx₂z) hx₂z h12)
    · exact lt_asymm hF32 (hMono hzx₂ (le_trans hzx₂ h23.le) h23)
  rcases le_total 0 b with hbNonneg | hbNeg
  · rw [abs_of_nonneg hbNonneg] at hb
    obtain ⟨x₁, x₂, x₃, h12, h23, hF12, hF32⟩ := exists_localMax_between_of_gt_threshold hb
    exact hNonU h12 h23 hF12 hF32
  · rw [abs_of_nonpos hbNeg] at hb
    obtain ⟨x₁, x₂, x₃, h12, h23, hF12, hF32⟩ := exists_localMax_between_of_gt_threshold hb
    have hSym : ∀ x : ℝ, cubicObsStdF (-b) x = cubicObsStdF b (-x) := fun x ↦ by
      simp only [cubicObsStdF_apply]
      have h1 : (-x) ^ 2 = x ^ 2 := neg_sq x
      have h2 : ((-x) ^ 3 - b) ^ 2 = (x ^ 3 - -b) ^ 2 := by
        have : (-x) ^ 3 - b = -(x ^ 3 - -b) := by ring
        rw [this, neg_sq]
      rw [h1, h2]
    rw [hSym, hSym] at hF12 hF32
    exact hNonU (neg_lt_neg h23) (neg_lt_neg h12) hF32 hF12

/-- Line 648 regime: for every `b : ℝ` with `|b| ≥ 77 / 100` (`0.77 > 4 / (3 √3) ≈ 0.7698`),
`cubicObsStdF b` fails to be `$U$`-shaped about any point `z : ℝ`. -/
theorem not_isUShapedScalar_cubicObsStdF_of_abs_ge {b : ℝ} (hb : (77 / 100 : ℝ) ≤ |b|) :
    ¬ ∃ z, IsUShapedScalar (cubicObsStdF b) z := by
  have hThreshLt : 4 / (3 * √3) < (77 / 100 : ℝ) := by
    have hSqLt : (4 / (3 * √3)) ^ 2 < (77 / 100 : ℝ) ^ 2 := by
      rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [show (0 : ℝ) ≤ 4 / (3 * √3) by positivity]
  exact not_isUShapedScalar_cubicObsStdF_of_gt_threshold (lt_of_lt_of_le hThreshLt hb)

/-- Figure 3 piecewise-linear chord substitute `F₀` (lines 651–655): agrees with `F` on `(-∞, xL]`
and `[xMin, ∞)`, and interpolates linearly between `(xL, F xL)` and `(xMin, F xMin)` on
`(xL, xMin)`. -/
def chordSubstituteF (F : ℝ → ℝ) (xL xMin x : ℝ) : ℝ :=
  if x ≤ xL then F x
  else if x < xMin then F xL + ((F xMin - F xL) / (xMin - xL)) * (x - xL)
  else F x

theorem chordSubstituteF_def (F : ℝ → ℝ) (xL xMin : ℝ) :
    chordSubstituteF F xL xMin = fun x ↦
      if x ≤ xL then F x
      else if x < xMin then F xL + ((F xMin - F xL) / (xMin - xL)) * (x - xL)
      else F x := by rfl

@[simp, grind =]
theorem chordSubstituteF_apply (F : ℝ → ℝ) (xL xMin x : ℝ) :
    chordSubstituteF F xL xMin x =
      if x ≤ xL then F x
      else if x < xMin then F xL + ((F xMin - F xL) / (xMin - xL)) * (x - xL)
      else F x := by rfl

/-- The minimum value of `chordSubstituteF F xL xMin` at `xMin` equals `F xMin` (line 655). -/
theorem chordSubstituteF_min_eq (F : ℝ → ℝ) (xL xMin : ℝ) :
    chordSubstituteF F xL xMin xMin = F xMin := by
  rw [chordSubstituteF_apply]
  by_cases h : xMin ≤ xL <;> simp [h]

/-- Outside `(xL, xMin)`, `chordSubstituteF F xL xMin` agrees identically with `F`. -/
theorem chordSubstituteF_eq_of_le_or_ge (F : ℝ → ℝ) {xL xMin x : ℝ}
    (hx : x ≤ xL ∨ xMin ≤ x) : chordSubstituteF F xL xMin x = F x := by
  rw [chordSubstituteF_apply]
  rcases hx with hLe | hGe
  · simp [hLe]
  · by_cases h1 : x ≤ xL
    · simp [h1]
    · simp [h1, not_lt.mpr hGe]

/-- Whenever `xL < xMin`, `F xMin < F xL`, `F` is continuous, strictly decreasing on `(-∞, xL]`,
strictly increasing on `[xMin, ∞)`, and coercive at `±∞`, the chord substitute
`chordSubstituteF F xL xMin` is strictly `$U$`-shaped about `xMin` (Fig. 3, line 659). -/
theorem isUShapedScalar_chordSubstituteF {F : ℝ → ℝ} {xL xMin : ℝ}
    (hLt : xL < xMin) (hDrop : F xMin < F xL) (hCont : Continuous F)
    (hAntiL : StrictAntiOn F (Set.Iic xL)) (hMonoR : StrictMonoOn F (Set.Ici xMin))
    (hBot : Tendsto F atBot atTop) (hTop : Tendsto F atTop atTop) :
    IsUShapedScalar (chordSubstituteF F xL xMin) xMin := by
  let slope : ℝ := (F xMin - F xL) / (xMin - xL)
  let chord : ℝ → ℝ := fun x ↦ F xL + slope * (x - xL)
  have hSlopeNeg : slope < 0 := div_neg_of_neg_of_pos (sub_neg.mpr hDrop) (sub_pos.mpr hLt)
  have hChordAtL : chord xL = F xL := by simp [chord]
  have hChordAtMin : chord xMin = F xMin := by
    dsimp [chord, slope]; field_simp [(sub_ne_zero.mpr hLt.ne')]; ring
  have hEqOnMid : EqOn (chordSubstituteF F xL xMin) chord (Set.Icc xL xMin) := by
    intro x hx
    rcases eq_or_lt_of_le hx.1 with rfl | hGtL
    · simp [chordSubstituteF_apply, hChordAtL]
    · rcases eq_or_lt_of_le hx.2 with rfl | hLtMin
      · rw [chordSubstituteF_min_eq, hChordAtMin]
      · simp [chordSubstituteF_apply, not_le.mpr hGtL, hLtMin, chord, slope]
  have hChordAnti : StrictAntiOn chord (Set.Icc xL xMin) := fun a _ b _ hab ↦ by
    dsimp [chord]; nlinarith
  have hMidAnti : StrictAntiOn (chordSubstituteF F xL xMin) (Set.Icc xL xMin) :=
    hChordAnti.congr hEqOnMid.symm
  have hContF₀ : Continuous (chordSubstituteF F xL xMin) := by
    have hUnion1 : (Set.Iic xL ∪ Set.Icc xL xMin) ∪ Set.Ici xMin = Set.univ := by
      ext x; simp only [mem_union, mem_Iic, mem_Icc, mem_Ici, mem_univ, iff_true]
      rcases le_total x xL with h1 | h1
      · exact Or.inl (Or.inl h1)
      · rcases le_total x xMin with h2 | h2
        · exact Or.inl (Or.inr ⟨h1, h2⟩)
        · exact Or.inr h2
    rw [← continuousOn_univ, ← hUnion1]
    refine ContinuousOn.union_of_isClosed
      (ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Iic isClosed_Icc)
      ?_ (isClosed_Iic.union isClosed_Icc) isClosed_Ici
    · exact hCont.continuousOn.congr fun x hx ↦ chordSubstituteF_eq_of_le_or_ge F (Or.inl hx)
    · exact (Continuous.continuousOn (by dsimp [chord]; fun_prop)).congr hEqOnMid
    · exact hCont.continuousOn.congr fun x hx ↦ chordSubstituteF_eq_of_le_or_ge F (Or.inr hx)
  rw [isUShapedScalar_iff]
  refine ⟨hContF₀, ?_, ?_, ?_, ?_⟩
  · intro a ha b hb hab
    rcases le_total b xL with hbLe | hxLb
    · rw [chordSubstituteF_eq_of_le_or_ge F (Or.inl (le_trans hab.le hbLe)),
        chordSubstituteF_eq_of_le_or_ge F (Or.inl hbLe)]
      exact hAntiL (le_trans hab.le hbLe) hbLe hab
    · rcases le_total xL a with hxLa | haLe
      · exact hMidAnti ⟨hxLa, ha⟩ ⟨hxLb, hb⟩ hab
      · rcases eq_or_lt_of_le haLe with rfl | haLt
        · exact hMidAnti ⟨le_rfl, ha⟩ ⟨hxLb, hb⟩ hab
        · rcases eq_or_lt_of_le hxLb with rfl | hxLbGt
          · rw [chordSubstituteF_eq_of_le_or_ge F (Or.inl le_rfl),
              chordSubstituteF_eq_of_le_or_ge F (Or.inl haLe)]
            exact hAntiL haLe le_rfl haLt
          · have h1 : chordSubstituteF F xL xMin xL < chordSubstituteF F xL xMin a := by
              rw [chordSubstituteF_eq_of_le_or_ge F (Or.inl le_rfl),
                chordSubstituteF_eq_of_le_or_ge F (Or.inl haLe)]
              exact hAntiL haLe le_rfl haLt
            have h2 : chordSubstituteF F xL xMin b < chordSubstituteF F xL xMin xL :=
              hMidAnti ⟨le_rfl, hLt.le⟩ ⟨hxLb, hb⟩ hxLbGt
            exact lt_trans h2 h1
  · intro a ha b hb hab
    rw [chordSubstituteF_eq_of_le_or_ge F (Or.inr ha),
      chordSubstituteF_eq_of_le_or_ge F (Or.inr hb)]
    exact hMonoR ha hb hab
  · refine hBot.congr' ?_
    filter_upwards [Iic_mem_atBot xL] with x hx
    exact (chordSubstituteF_eq_of_le_or_ge F (Or.inl hx)).symm
  · refine hTop.congr' ?_
    filter_upwards [Ici_mem_atTop xMin] with x hx
    exact (chordSubstituteF_eq_of_le_or_ge F (Or.inr hx)).symm

/-- Compensating a scalar implicit solver `X` for `chordSubstituteF F xL xMin` (with
`φ₀ = F xMin`) via `substitutePhi (F xMin) F (chordSubstituteF F xL xMin)` yields a genuine
`IsImplicitSampleMapScalar` for the non-convex potential `F` (lines 656–658). -/
theorem isImplicitSampleMapScalar_chordSubstituteF {F X : ℝ → ℝ} {xL xMin : ℝ} {U : Set ℝ}
    (hX₀ : IsImplicitSampleMapScalar (chordSubstituteF F xL xMin) (fun _ ↦ F xMin) X U) :
    IsImplicitSampleMapScalar F
      (fun ξ ↦ substitutePhi (F xMin) F (chordSubstituteF F xL xMin) (X ξ)) X U :=
  IsImplicitSampleMapScalar.of_substitute hX₀

/-- Exact self-normalized unbiasedness of implicit sampling with the Figure 3 chord substitute
`chordSubstituteF F xL xMin` paired with `substitutePhi (F xMin) F (chordSubstituteF F xL xMin)`
(line 658). -/
theorem selfNormalized_chordSubstitute_eq {F X : ℝ → ℝ} {xL xMin : ℝ} {U : Set ℝ}
    (hX₀ : IsImplicitSampleMapScalar (chordSubstituteF F xL xMin) (fun _ ↦ F xMin) X U)
    (hIntF : Integrable (fun x ↦ Real.exp (-F x)) volume) (ψ : ℝ → ℝ) :
    0 < ∫ ξ, implicitWeightScalar
          (fun ξ ↦ substitutePhi (F xMin) F (chordSubstituteF F xL xMin) (X ξ)) X ξ
          ∂(gaussianReal 0 1) ∧
      (∫ ξ, ψ (X ξ) * implicitWeightScalar
            (fun ξ ↦ substitutePhi (F xMin) F (chordSubstituteF F xL xMin) (X ξ)) X ξ
            ∂(gaussianReal 0 1)) /
          (∫ ξ, implicitWeightScalar
            (fun ξ ↦ substitutePhi (F xMin) F (chordSubstituteF F xL xMin) (X ξ)) X ξ
            ∂(gaussianReal 0 1)) =
        (∫ x, ψ x * Real.exp (-F x)) / (∫ x, Real.exp (-F x)) :=
  selfNormalized_implicitWeightScalar_eq (isImplicitSampleMapScalar_chordSubstituteF hX₀) hIntF ψ

/-- Integrability and positivity of the Boltzmann partition function `∫ x, exp(-cubicObsStdF b x)`
for every observation `b : ℝ`. -/
theorem integrable_and_pos_exp_neg_cubicObsStdF (b : ℝ) :
    Integrable (fun x : ℝ ↦ Real.exp (-cubicObsStdF b x)) volume ∧
      0 < ∫ x : ℝ, Real.exp (-cubicObsStdF b x) := by
  obtain ⟨hIntG, _, _, _⟩ := gaussian_general_integrals 0 (v := 1 / 10) (by norm_num)
  have hDom : ∀ x : ℝ, Real.exp (-cubicObsStdF b x) ≤
      Real.exp (-(x - 0) ^ 2 / (2 * (1 / 10))) := fun x ↦ by
    apply Real.exp_le_exp.mpr
    rw [cubicObsStdF_apply]
    have hEq : -(x - 0) ^ 2 / (2 * (1 / 10)) = -5 * x ^ 2 := by ring
    rw [hEq]; nlinarith [sq_nonneg (x ^ 3 - b)]
  have hInt : Integrable (fun x : ℝ ↦ Real.exp (-cubicObsStdF b x)) volume :=
    hIntG.mono' (Continuous.aestronglyMeasurable (by unfold cubicObsStdF; fun_prop))
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (Real.exp_nonneg _)]; exact hDom x)
  exact ⟨hInt, integral_exp_neg_scalar_pos hInt⟩

/-- Exact Table V `b = 0` posterior first moment `∫ x, x * exp(-cubicObsStdF 0 x) = 0` by oddness
of the integrand under `x ↦ -x` (line 710). -/
theorem integral_mul_cubicObsStdPostPDF_zero :
    ∫ x : ℝ, x * Real.exp (-cubicObsStdF 0 x) = 0 := by
  have hOdd : ∀ x : ℝ, (-x) * Real.exp (-cubicObsStdF 0 (-x)) =
      -(x * Real.exp (-cubicObsStdF 0 x)) := fun x ↦ by
    have hEven : cubicObsStdF 0 (-x) = cubicObsStdF 0 x := by
      simp only [cubicObsStdF_apply, sub_zero]
      have hSq : (-x) ^ 2 = x ^ 2 := neg_sq x
      have hSix : ((-x) ^ 3) ^ 2 = (x ^ 3) ^ 2 := by ring
      rw [hSq, hSix]
    rw [hEven, neg_mul]
  have hMeasF : AEStronglyMeasurable (fun x : ℝ ↦ x * Real.exp (-cubicObsStdF 0 x)) volume :=
    Continuous.aestronglyMeasurable (by unfold cubicObsStdF; fun_prop)
  have hNeg : (∫ x : ℝ, (-x) * Real.exp (-cubicObsStdF 0 (-x))) =
      ∫ x : ℝ, x * Real.exp (-cubicObsStdF 0 x) := by
    have hMap := integral_map (μ := (volume : Measure ℝ))
      (φ := fun x : ℝ ↦ -x) measurable_neg.aemeasurable
      (by rwa [Measure.map_neg_eq_self])
    rw [Measure.map_neg_eq_self] at hMap
    exact hMap.symm
  simp_rw [hOdd, integral_neg] at hNeg
  linarith

end CubicObservation

end Papers.arxiv_1005_4002
