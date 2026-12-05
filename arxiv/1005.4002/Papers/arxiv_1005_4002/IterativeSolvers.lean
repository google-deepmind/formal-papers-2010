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

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_1005_4002.Framework
public import TauCeti.Analysis.Matrix.Sqrt

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue

/-!
# Iterative and Closed-Form Solvers for Implicit Particle Filters

This module formalizes the nonlinear iterative solvers and linear-observation closed-form solvers
for the implicit-sampling algebraic equation `F(X) - φ = ‖ξ‖² / 2` under standard Lean axioms:
Algorithm (A) via pseudo-Gaussian local observation linearization, its fixed-point injectivity and
exact bijectivity characterization, and the affine/linear observation one-step exact solution with
Woodbury offset `φ` and particle-independent Jacobian in scalar and multivariate settings
(Algorithm (B) for `$U$`-shaped potentials is formalized in
`Papers.«arxiv-1005.4002».UShapedSolvers`).

## Main declarations

* `gaussianObsTargetF`, `linearizedObs`, `algoAVar`, `algoAMean`, `algoAPhi`, `algoAStep`,
  `algoAIter`, `algoAInvMap`: Algorithm (A) pseudo-Gaussian completion of squares
  (`pseudoGaussian_completion_of_squares`), limit solution property
  (`algoAIter_tendsto_solves_main`), unconditional fixed-point injectivity
  (`injOn_of_algoAStep_fixedPoint`), global bijectivity criterion
  (`bijective_of_algoAStep_fixedPoint_iff`), and smooth strictly convex cubic-observation
  non-surjectivity counterexample (`not_surjective_algoA_fixedPoint_stronglyConvex_cubic`).
* `algoAIter_affine_eq_step_zero`, `isImplicitSampleMapScalar_affine`,
  `implicitJacobianScalar_affine`: exact one-step scalar convergence, Woodbury `φ`, and
  particle-independent Jacobian for affine observations `h(x) = c + d * x`.
* `linearObsTargetVecF`, `linearPostPrecision`, `linearPostCov`, `linearPostMean`,
  `linearPostMinPhi`, `linearImplicitVecMap`: multivariate linear-observation completion of
  squares, Woodbury covariance and Kalman mean identities, global `IsImplicitSampleMap` on
  `Set.univ`, particle-independent Jacobian `(linearPostCov S_x S_b H).det ^ (1 / 2)`, and optimal
  constant-weight pushforward equivalence with `posteriorMeasure`.

## Source correspondence

* `CMT10.tex` (`arXiv:1005.4002v1`), Section 3, Algorithm (A) and
  Equation (6) (lines 261–315); and linear-observation special case and optimal sequential
  importance sampling (lines 317–329).

## Formalization Notes

* In `arXiv:1005.4002v1`, Section 3 (lines 279, 313–314), a fixed-point limit map `ξ ↦ X(ξ)` of
  Algorithm (A) is unconditionally injective (`injOn_of_algoAStep_fixedPoint`) because `algoAInvMap`
  is a left inverse, whereas surjectivity ("onto") requires bijectivity of `algoAInvMap`
  (`bijective_of_algoAStep_fixedPoint_iff`); for `m₀ = 0, v_x = 1, s = 1, b = 0`, and cubic
  observation `h(x) = (x - 4)³`, the potential `F(x) = x² / 2 + (x - 4)⁶ / 2` is smooth and
  strictly convex on `ℝ`, yet `algoAInvMap` is non-injective and no global fixed-point map is
  surjective onto `ℝ` (`not_surjective_algoA_fixedPoint_stronglyConvex_cubic`).
-/

public section

noncomputable section

open Function MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal RealInnerProductSpace Matrix MatrixOrder Topology

namespace Papers.arxiv_1005_4002

/-! ### Section 1: Algorithm (A) — Pseudo-Gaussian Linearization & Discrepancy Note 2 -/

section AlgorithmA

/-- One-dimensional Gaussian-prior / nonlinear-Gaussian-observation negative log-density potential
`F(x) = (x - m₀)² / (2 v_x) + (h(x) - b)² / (2 s)`. -/
def gaussianObsTargetF (m₀ v_x s b : ℝ) (h : ℝ → ℝ) (x : ℝ) : ℝ :=
  (x - m₀) ^ 2 / (2 * v_x) + (h x - b) ^ 2 / (2 * s)

theorem gaussianObsTargetF_def (m₀ v_x s b : ℝ) (h : ℝ → ℝ) :
    gaussianObsTargetF m₀ v_x s b h =
      fun x ↦ (x - m₀) ^ 2 / (2 * v_x) + (h x - b) ^ 2 / (2 * s) := by rfl

@[simp, grind =]
theorem gaussianObsTargetF_apply (m₀ v_x s b : ℝ) (h : ℝ → ℝ) (x : ℝ) :
    gaussianObsTargetF m₀ v_x s b h x =
      (x - m₀) ^ 2 / (2 * v_x) + (h x - b) ^ 2 / (2 * s) := by rfl

/-- First-order Taylor linearization `h(xCurr) + h'(xCurr) * (x - xCurr)` of a scalar observation
function `h` around iterate `xCurr`. -/
def linearizedObs (h : ℝ → ℝ) (xCurr x : ℝ) : ℝ :=
  h xCurr + deriv h xCurr * (x - xCurr)

theorem linearizedObs_def (h : ℝ → ℝ) (xCurr : ℝ) :
    linearizedObs h xCurr = fun x ↦ h xCurr + deriv h xCurr * (x - xCurr) := by rfl

@[simp, grind =]
theorem linearizedObs_apply (h : ℝ → ℝ) (xCurr x : ℝ) :
    linearizedObs h xCurr x = h xCurr + deriv h xCurr * (x - xCurr) := by rfl

/-- Evaluating the linearized observation at the expansion center `xCurr` recovers `h xCurr`. -/
theorem linearizedObs_self (h : ℝ → ℝ) (xCurr : ℝ) :
    linearizedObs h xCurr xCurr = h xCurr := by
  simp

/-- Pseudo-Gaussian local variance `v̄(xCurr) = v_x * s / (s + v_x * h'(xCurr)²)` in Algorithm (A).
-/
def algoAVar (v_x s : ℝ) (h : ℝ → ℝ) (xCurr : ℝ) : ℝ :=
  v_x * s / (s + v_x * (deriv h xCurr) ^ 2)

theorem algoAVar_def (v_x s : ℝ) (h : ℝ → ℝ) :
    algoAVar v_x s h = fun xCurr ↦ v_x * s / (s + v_x * (deriv h xCurr) ^ 2) := by rfl

@[simp, grind =]
theorem algoAVar_apply (v_x s : ℝ) (h : ℝ → ℝ) (xCurr : ℝ) :
    algoAVar v_x s h xCurr = v_x * s / (s + v_x * (deriv h xCurr) ^ 2) := by rfl

/-- For strictly positive variances `v_x > 0` and `s > 0`, the pseudo-Gaussian local variance
`algoAVar v_x s h xCurr` is strictly positive at every iterate `xCurr`. -/
theorem algoAVar_pos {v_x s : ℝ} (hv : 0 < v_x) (hs : 0 < s) (h : ℝ → ℝ) (xCurr : ℝ) :
    0 < algoAVar v_x s h xCurr := by
  rw [algoAVar_apply]
  positivity

/-- Pseudo-Gaussian local mean
`ā(xCurr) = v̄(xCurr) * (m₀ / v_x + h'(xCurr) * (b - (h(xCurr) - h'(xCurr) * xCurr)) / s)` in
Algorithm (A). -/
def algoAMean (m₀ v_x s b : ℝ) (h : ℝ → ℝ) (xCurr : ℝ) : ℝ :=
  algoAVar v_x s h xCurr *
    (m₀ / v_x + deriv h xCurr * (b - (h xCurr - deriv h xCurr * xCurr)) / s)

theorem algoAMean_def (m₀ v_x s b : ℝ) (h : ℝ → ℝ) :
    algoAMean m₀ v_x s b h = fun xCurr ↦
      algoAVar v_x s h xCurr *
        (m₀ / v_x + deriv h xCurr * (b - (h xCurr - deriv h xCurr * xCurr)) / s) := by rfl

@[simp, grind =]
theorem algoAMean_apply (m₀ v_x s b : ℝ) (h : ℝ → ℝ) (xCurr : ℝ) :
    algoAMean m₀ v_x s b h xCurr =
      algoAVar v_x s h xCurr *
        (m₀ / v_x + deriv h xCurr * (b - (h xCurr - deriv h xCurr * xCurr)) / s) := by rfl

/-- Pseudo-Gaussian completion-of-squares remainder
`φ(xCurr) = (h'(xCurr) * m₀ + (h(xCurr) - h'(xCurr) * xCurr) - b)² / (2 (s + v_x h'(xCurr)²))` in
Algorithm (A). -/
def algoAPhi (m₀ v_x s b : ℝ) (h : ℝ → ℝ) (xCurr : ℝ) : ℝ :=
  (deriv h xCurr * m₀ + (h xCurr - deriv h xCurr * xCurr) - b) ^ 2 /
    (2 * (s + v_x * (deriv h xCurr) ^ 2))

theorem algoAPhi_def (m₀ v_x s b : ℝ) (h : ℝ → ℝ) :
    algoAPhi m₀ v_x s b h = fun xCurr ↦
      (deriv h xCurr * m₀ + (h xCurr - deriv h xCurr * xCurr) - b) ^ 2 /
        (2 * (s + v_x * (deriv h xCurr) ^ 2)) := by rfl

@[simp, grind =]
theorem algoAPhi_apply (m₀ v_x s b : ℝ) (h : ℝ → ℝ) (xCurr : ℝ) :
    algoAPhi m₀ v_x s b h xCurr =
      (deriv h xCurr * m₀ + (h xCurr - deriv h xCurr * xCurr) - b) ^ 2 /
        (2 * (s + v_x * (deriv h xCurr) ^ 2)) := by rfl

/-- For nonnegative `v_x` and `s`, the remainder `algoAPhi` is everywhere nonnegative. -/
theorem algoAPhi_nonneg (m₀ : ℝ) {v_x s : ℝ} (hv : 0 ≤ v_x) (hs : 0 ≤ s) (b : ℝ) (h : ℝ → ℝ)
    (xCurr : ℝ) : 0 ≤ algoAPhi m₀ v_x s b h xCurr := by
  rw [algoAPhi_apply]
  positivity

/-- One-step update `ā(xCurr) + √(v̄(xCurr)) * ξ` of Algorithm (A) for reference draw `ξ`. -/
def algoAStep (m₀ v_x s b : ℝ) (h : ℝ → ℝ) (ξ xCurr : ℝ) : ℝ :=
  algoAMean m₀ v_x s b h xCurr + √(algoAVar v_x s h xCurr) * ξ

theorem algoAStep_def (m₀ v_x s b : ℝ) (h : ℝ → ℝ) (ξ : ℝ) :
    algoAStep m₀ v_x s b h ξ =
      fun xCurr ↦ algoAMean m₀ v_x s b h xCurr + √(algoAVar v_x s h xCurr) * ξ := by rfl

@[simp, grind =]
theorem algoAStep_apply (m₀ v_x s b : ℝ) (h : ℝ → ℝ) (ξ xCurr : ℝ) :
    algoAStep m₀ v_x s b h ξ xCurr =
      algoAMean m₀ v_x s b h xCurr + √(algoAVar v_x s h xCurr) * ξ := by rfl

/-- Full Algorithm (A) sequence `X^j` initialized at `X^0 = 0` with `X^{j+1} = algoAStep ... X^j`.
-/
def algoAIter (m₀ v_x s b : ℝ) (h : ℝ → ℝ) (ξ : ℝ) : ℕ → ℝ
  | 0 => 0
  | j + 1 => algoAStep m₀ v_x s b h ξ (algoAIter m₀ v_x s b h ξ j)

theorem algoAIter_def (m₀ v_x s b : ℝ) (h : ℝ → ℝ) (ξ : ℝ) :
    algoAIter m₀ v_x s b h ξ 0 = 0 ∧
      ∀ j, algoAIter m₀ v_x s b h ξ (j + 1) =
        algoAStep m₀ v_x s b h ξ (algoAIter m₀ v_x s b h ξ j) :=
  ⟨rfl, fun _ ↦ rfl⟩

@[simp, grind =]
theorem algoAIter_zero (m₀ v_x s b : ℝ) (h : ℝ → ℝ) (ξ : ℝ) :
    algoAIter m₀ v_x s b h ξ 0 = 0 := by rfl

@[simp, grind =]
theorem algoAIter_succ (m₀ v_x s b : ℝ) (h : ℝ → ℝ) (ξ : ℝ) (j : ℕ) :
    algoAIter m₀ v_x s b h ξ (j + 1) =
      algoAStep m₀ v_x s b h ξ (algoAIter m₀ v_x s b h ξ j) := by rfl

/-- Pseudo-Gaussian completion of the square in Algorithm (A): replacing `h` by its linearization
around `xCurr` converts the sum of two quadratic terms into a single quadratic centered at
`algoAMean` with variance `algoAVar > 0` plus remainder `algoAPhi`. -/
theorem pseudoGaussian_completion_of_squares (m₀ : ℝ) {v_x s : ℝ} (hv : 0 < v_x) (hs : 0 < s)
    (b : ℝ) (h : ℝ → ℝ) (xCurr x : ℝ) :
    0 < algoAVar v_x s h xCurr ∧
      (x - m₀) ^ 2 / (2 * v_x) + (linearizedObs h xCurr x - b) ^ 2 / (2 * s) =
        (x - algoAMean m₀ v_x s b h xCurr) ^ 2 / (2 * algoAVar v_x s h xCurr) +
          algoAPhi m₀ v_x s b h xCurr := by
  have hDenPos : 0 < s + v_x * (deriv h xCurr) ^ 2 := by positivity
  have hVarPos : 0 < algoAVar v_x s h xCurr := algoAVar_pos hv hs h xCurr
  refine ⟨hVarPos, ?_⟩
  rw [linearizedObs_apply, algoAMean_apply, algoAVar_apply, algoAPhi_apply]
  have hvNe : v_x ≠ 0 := hv.ne'
  have hsNe : s ≠ 0 := hs.ne'
  have hDenNe : s + v_x * (deriv h xCurr) ^ 2 ≠ 0 := hDenPos.ne'
  field_simp [hvNe, hsNe, hDenNe]
  ring

/-- Any fixed point `x = algoAStep m₀ v_x s b h ξ x` of Algorithm (A) solves the exact scalar
implicit-sampling equation `gaussianObsTargetF m₀ v_x s b h x - algoAPhi m₀ v_x s b h x = ξ² / 2`.
-/
theorem fixedPoint_algoAStep_solves_main {m₀ v_x s b : ℝ} (hv : 0 < v_x) (hs : 0 < s)
    {h : ℝ → ℝ} {ξ x : ℝ} (hFP : x = algoAStep m₀ v_x s b h ξ x) :
    gaussianObsTargetF m₀ v_x s b h x - algoAPhi m₀ v_x s b h x = ξ ^ 2 / 2 := by
  obtain ⟨hVarPos, hComp⟩ := pseudoGaussian_completion_of_squares m₀ hv hs b h x x
  rw [linearizedObs_self] at hComp
  have hSub : x - algoAMean m₀ v_x s b h x = √(algoAVar v_x s h x) * ξ := by
    have hStep := hFP
    rw [algoAStep_apply] at hStep
    linarith
  rw [gaussianObsTargetF_apply, hComp, hSub, mul_pow, Real.sq_sqrt hVarPos.le]
  have hVarNe : algoAVar v_x s h x ≠ 0 := hVarPos.ne'
  field_simp [hVarNe]
  ring

/-- Limit solution theorem for Algorithm (A): whenever the iterate sequence `algoAIter` converges
to `xStar` and both `h` and `deriv h` are continuous at `xStar`, the sequence of local offsets
`algoAPhi(X^j)` converges to `algoAPhi(xStar)` and `xStar` solves
`gaussianObsTargetF m₀ v_x s b h xStar - algoAPhi m₀ v_x s b h xStar = ξ² / 2`. -/
theorem algoAIter_tendsto_solves_main {m₀ v_x s b : ℝ} (hv : 0 < v_x) (hs : 0 < s)
    {h : ℝ → ℝ} {ξ xStar : ℝ}
    (hTendsto : Tendsto (algoAIter m₀ v_x s b h ξ) atTop (𝓝 xStar))
    (hCont : ContinuousAt h xStar) (hDerivCont : ContinuousAt (deriv h) xStar) :
    Tendsto (fun j ↦ algoAPhi m₀ v_x s b h (algoAIter m₀ v_x s b h ξ j)) atTop
        (𝓝 (algoAPhi m₀ v_x s b h xStar)) ∧
      gaussianObsTargetF m₀ v_x s b h xStar - algoAPhi m₀ v_x s b h xStar = ξ ^ 2 / 2 := by
  have hDenPos : 0 < s + v_x * (deriv h xStar) ^ 2 := by positivity
  have hDenCont : ContinuousAt (fun x ↦ s + v_x * (deriv h x) ^ 2) xStar :=
    continuousAt_const.add (continuousAt_const.mul (hDerivCont.pow 2))
  have hPhiCont : ContinuousAt (algoAPhi m₀ v_x s b h) xStar := by
    rw [algoAPhi_def]
    refine ContinuousAt.div ?_ (continuousAt_const.mul hDenCont)
      (mul_ne_zero two_ne_zero hDenPos.ne')
    exact (((hDerivCont.mul continuousAt_const).add
      (hCont.sub (hDerivCont.mul continuousAt_id))).sub continuousAt_const).pow 2
  have hVarCont : ContinuousAt (algoAVar v_x s h) xStar := by
    rw [algoAVar_def]
    exact continuousAt_const.div hDenCont hDenPos.ne'
  have hMeanCont : ContinuousAt (algoAMean m₀ v_x s b h) xStar := by
    rw [algoAMean_def]
    refine hVarCont.mul (continuousAt_const.add ?_)
    exact (hDerivCont.mul (continuousAt_const.sub
      (hCont.sub (hDerivCont.mul continuousAt_id)))).div_const s
  have hStepCont : ContinuousAt (algoAStep m₀ v_x s b h ξ) xStar := by
    rw [algoAStep_def]
    exact hMeanCont.add ((Real.continuous_sqrt.continuousAt.comp hVarCont).mul continuousAt_const)
  have hShift : Tendsto (fun j ↦ algoAIter m₀ v_x s b h ξ (j + 1)) atTop (𝓝 xStar) :=
    (tendsto_add_atTop_iff_nat 1).mpr hTendsto
  have hStepLim : Tendsto (fun j ↦ algoAStep m₀ v_x s b h ξ (algoAIter m₀ v_x s b h ξ j)) atTop
      (𝓝 (algoAStep m₀ v_x s b h ξ xStar)) := hStepCont.tendsto.comp hTendsto
  have hFP : xStar = algoAStep m₀ v_x s b h ξ xStar :=
    tendsto_nhds_unique hShift hStepLim
  exact ⟨hPhiCont.tendsto.comp hTendsto, fixedPoint_algoAStep_solves_main hv hs hFP⟩

/-- Explicit left-inverse map `(x - ā(x)) / √(v̄(x))` recovering the reference variable `ξ` from any
fixed point `x` of Algorithm (A). -/
def algoAInvMap (m₀ v_x s b : ℝ) (h : ℝ → ℝ) (x : ℝ) : ℝ :=
  (x - algoAMean m₀ v_x s b h x) / √(algoAVar v_x s h x)

theorem algoAInvMap_def (m₀ v_x s b : ℝ) (h : ℝ → ℝ) :
    algoAInvMap m₀ v_x s b h =
      fun x ↦ (x - algoAMean m₀ v_x s b h x) / √(algoAVar v_x s h x) := by rfl

@[simp, grind =]
theorem algoAInvMap_apply (m₀ v_x s b : ℝ) (h : ℝ → ℝ) (x : ℝ) :
    algoAInvMap m₀ v_x s b h x =
      (x - algoAMean m₀ v_x s b h x) / √(algoAVar v_x s h x) := by rfl

/-- Simplified gradient-scaled representation of `algoAInvMap`: for `v_x > 0` and `s > 0`,
`algoAInvMap m₀ v_x s b h x = ((x - m₀) / v_x + (h x - b) * deriv h x / s) * √(algoAVar ...)`. -/
theorem algoAInvMap_eq (m₀ : ℝ) {v_x s : ℝ} (hv : 0 < v_x) (hs : 0 < s) (b : ℝ) (h : ℝ → ℝ)
    (x : ℝ) :
    algoAInvMap m₀ v_x s b h x =
      ((x - m₀) / v_x + (h x - b) * deriv h x / s) * √(algoAVar v_x s h x) := by
  have hVarPos : 0 < algoAVar v_x s h x := algoAVar_pos hv hs h x
  have hSqrtPos : 0 < √(algoAVar v_x s h x) := Real.sqrt_pos.mpr hVarPos
  rw [algoAInvMap_apply, div_eq_iff hSqrtPos.ne', mul_assoc, ← sq, Real.sq_sqrt hVarPos.le,
    algoAMean_apply, algoAVar_apply]
  have hDenPos : 0 < s + v_x * (deriv h x) ^ 2 := by positivity
  field_simp [hv.ne', hs.ne', hDenPos.ne']
  ring

/-- Equivalence between the Algorithm (A) fixed-point equation `x = algoAStep m₀ v_x s b h ξ x` and
`algoAInvMap m₀ v_x s b h x = ξ`. -/
theorem eq_algoAStep_iff_algoAInvMap_eq {m₀ v_x s b : ℝ} (hv : 0 < v_x) (hs : 0 < s)
    (h : ℝ → ℝ) (ξ x : ℝ) :
    x = algoAStep m₀ v_x s b h ξ x ↔ algoAInvMap m₀ v_x s b h x = ξ := by
  have hSqrtPos : 0 < √(algoAVar v_x s h x) := Real.sqrt_pos.mpr (algoAVar_pos hv hs h x)
  rw [algoAStep_apply, algoAInvMap_apply, div_eq_iff hSqrtPos.ne', mul_comm ξ]
  constructor <;> intro hEq <;> linarith

/-- Unconditional injectivity of Algorithm (A) fixed-point maps: if `X` satisfies
`X ξ = algoAStep m₀ v_x s b h ξ (X ξ)` for all `ξ ∈ S`, then `algoAInvMap` is a left inverse of `X`
on `S` and `X` is injective on `S`. -/
theorem injOn_of_algoAStep_fixedPoint {m₀ v_x s b : ℝ} (hv : 0 < v_x) (hs : 0 < s)
    {h X : ℝ → ℝ} {S : Set ℝ}
    (hFP : ∀ ξ ∈ S, X ξ = algoAStep m₀ v_x s b h ξ (X ξ)) :
    (∀ ξ ∈ S, algoAInvMap m₀ v_x s b h (X ξ) = ξ) ∧ Set.InjOn X S := by
  have hLeft : ∀ ξ ∈ S, algoAInvMap m₀ v_x s b h (X ξ) = ξ := fun ξ hξ ↦
    (eq_algoAStep_iff_algoAInvMap_eq hv hs h ξ (X ξ)).mp (hFP ξ hξ)
  refine ⟨hLeft, fun ξ₁ hξ₁ ξ₂ hξ₂ hEq ↦ ?_⟩
  rw [← hLeft ξ₁ hξ₁, ← hLeft ξ₂ hξ₂, hEq]

/-- Exact global bijectivity criterion for Algorithm (A): a global fixed-point map `X : ℝ → ℝ`
satisfying `∀ ξ, X ξ = algoAStep m₀ v_x s b h ξ (X ξ)` is bijective if and only if
`algoAInvMap m₀ v_x s b h` is bijective. -/
theorem bijective_of_algoAStep_fixedPoint_iff {m₀ v_x s b : ℝ} (hv : 0 < v_x) (hs : 0 < s)
    {h X : ℝ → ℝ} (hFP : ∀ ξ : ℝ, X ξ = algoAStep m₀ v_x s b h ξ (X ξ)) :
    Function.Bijective X ↔ Function.Bijective (algoAInvMap m₀ v_x s b h) := by
  have hLeft : Function.LeftInverse (algoAInvMap m₀ v_x s b h) X := fun ξ ↦
    (eq_algoAStep_iff_algoAInvMap_eq hv hs h ξ (X ξ)).mp (hFP ξ)
  constructor
  · intro hBijX
    refine ⟨fun x₁ x₂ hEq ↦ ?_, hLeft.surjective⟩
    obtain ⟨ξ₁, rfl⟩ := hBijX.surjective x₁
    obtain ⟨ξ₂, rfl⟩ := hBijX.surjective x₂
    rw [hLeft ξ₁, hLeft ξ₂] at hEq
    rw [hEq]
  · intro hBijG
    refine ⟨hLeft.injective, fun x ↦ ⟨algoAInvMap m₀ v_x s b h x, ?_⟩⟩
    exact hBijG.injective (hLeft (algoAInvMap m₀ v_x s b h x))

private lemma hasDerivAt_cubic_shifted (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (y - 4) ^ 3) (3 * (x - 4) ^ 2) x := by
  have h := ((hasDerivAt_id x).sub_const (4 : ℝ)).pow 3
  simp only [id_eq, Nat.cast_ofNat, Nat.reduceSub, mul_one] at h
  exact h

/-- Smooth strictly convex counterexample to global surjectivity of Algorithm (A): for `m₀ = 0`,
`v_x = 1`, `s = 1`, `b = 0`, and cubic observation `h(x) = (x - 4)³`, the target potential
`F(x) = x² / 2 + (x - 4)⁶ / 2` is `C^∞` and strictly convex on `ℝ`, yet `algoAInvMap` attains the
value `4` at both `4` and a second point `x₂ ∈ (5, 6)`, so no global fixed-point map of
Algorithm (A) is surjective onto `ℝ`. -/
theorem not_surjective_algoA_fixedPoint_stronglyConvex_cubic :
    let h : ℝ → ℝ := fun x ↦ (x - 4) ^ 3
    ContDiff ℝ ⊤ h ∧
      StrictConvexOn ℝ Set.univ (gaussianObsTargetF 0 1 1 0 h) ∧
      algoAInvMap 0 1 1 0 h 4 = 4 ∧
      algoAInvMap 0 1 1 0 h 5 = 8 / √10 ∧ 8 / √10 < 4 ∧
      algoAInvMap 0 1 1 0 h 6 = 102 / √145 ∧ 4 < 102 / √145 ∧
      (∃ x₂ ∈ Set.Ioo (5 : ℝ) 6, x₂ ≠ 4 ∧
        algoAInvMap 0 1 1 0 h x₂ = algoAInvMap 0 1 1 0 h 4) ∧
      ∀ X : ℝ → ℝ, (∀ ξ : ℝ, X ξ = algoAStep 0 1 1 0 h ξ (X ξ)) →
        ¬ Function.Surjective X := by
  dsimp only
  let h : ℝ → ℝ := fun x ↦ (x - 4) ^ 3
  have hhDiff : ContDiff ℝ ⊤ h := by dsimp [h]; fun_prop
  have hDeriv : ∀ x : ℝ, deriv h x = 3 * (x - 4) ^ 2 := fun x ↦ (hasDerivAt_cubic_shifted x).deriv
  have hStrictConv : StrictConvexOn ℝ Set.univ (gaussianObsTargetF 0 1 1 0 h) := by
    have hFDeriv : ∀ x : ℝ,
        HasDerivAt (gaussianObsTargetF 0 1 1 0 h) (x + 3 * (x - 4) ^ 5) x := fun x ↦ by
      have hEq : gaussianObsTargetF 0 1 1 0 h = fun y : ℝ ↦ y ^ 2 / 2 + (y - 4) ^ 6 / 2 := by
        ext y; simp [gaussianObsTargetF_apply, h]; ring
      rw [hEq]
      have hd1 : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) x x := by
        have h1 := ((hasDerivAt_id x).pow 2).div_const 2
        simp only [Pi.pow_apply, id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one] at h1
        convert h1 using 1
        ring
      have hd2 : HasDerivAt (fun y : ℝ ↦ (y - 4) ^ 6 / 2) (3 * (x - 4) ^ 5) x := by
        have h2 := (((hasDerivAt_id x).sub_const (4 : ℝ)).pow 6).div_const 2
        simp only [Pi.pow_apply, id_eq, Nat.cast_ofNat, Nat.reduceSub, mul_one] at h2
        convert h2 using 1
        ring
      exact hd1.add hd2
    have hFCont : Continuous (gaussianObsTargetF 0 1 1 0 h) := by
      rw [gaussianObsTargetF_def]; dsimp [h]; fun_prop
    refine StrictMono.strictConvexOn_univ_of_deriv hFCont ?_
    have hDerivEq : deriv (gaussianObsTargetF 0 1 1 0 h) = fun x ↦ x + 3 * (x - 4) ^ 5 :=
      funext fun x ↦ (hFDeriv x).deriv
    rw [hDerivEq]
    refine strictMono_id.add_monotone ?_
    intro x y hxy
    have hOdd : Odd 5 := by decide
    have hPow : (x - 4) ^ 5 ≤ (y - 4) ^ 5 :=
      (hOdd.strictMono_pow.le_iff_le).mpr (sub_le_sub_right hxy 4)
    linarith
  have hInvForm : ∀ x : ℝ,
      algoAInvMap 0 1 1 0 h x = (x + 3 * (x - 4) ^ 5) / √(1 + 9 * (x - 4) ^ 4) := fun x ↦ by
    rw [algoAInvMap_eq 0 zero_lt_one zero_lt_one 0 h x, algoAVar_apply, hDeriv x]
    dsimp [h]
    rw [one_mul, Real.sqrt_div zero_le_one, Real.sqrt_one, mul_one_div]
    congr 1 <;> ring
  have hAt4 : algoAInvMap 0 1 1 0 h 4 = 4 := by
    rw [hInvForm 4]; norm_num
  have hAt5 : algoAInvMap 0 1 1 0 h 5 = 8 / √10 := by
    rw [hInvForm 5]; norm_num
  have hLt5 : (8 : ℝ) / √10 < 4 := by
    rw [div_lt_iff₀ (by positivity)]
    have hSq : (8 : ℝ) ^ 2 < (4 * √10) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; norm_num
    nlinarith [Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 10)]
  have hAt6 : algoAInvMap 0 1 1 0 h 6 = 102 / √145 := by
    rw [hInvForm 6]; norm_num
  have hGt6 : 4 < (102 : ℝ) / √145 := by
    rw [lt_div_iff₀ (by positivity)]
    have hSq : (4 * √145) ^ 2 < (102 : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; norm_num
    nlinarith [Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 145)]
  have hInvCont : Continuous (algoAInvMap 0 1 1 0 h) := by
    have hEq := funext hInvForm
    rw [hEq]
    refine Continuous.div (by fun_prop) (Real.continuous_sqrt.comp (by fun_prop)) fun x ↦ ?_
    exact (Real.sqrt_pos.mpr (by positivity)).ne'
  have hEx2 : ∃ x₂ ∈ Set.Ioo (5 : ℝ) 6, x₂ ≠ 4 ∧
      algoAInvMap 0 1 1 0 h x₂ = algoAInvMap 0 1 1 0 h 4 := by
    have hMemIcc : (4 : ℝ) ∈ Set.Icc (algoAInvMap 0 1 1 0 h 5) (algoAInvMap 0 1 1 0 h 6) := by
      rw [hAt5, hAt6]; exact ⟨hLt5.le, hGt6.le⟩
    obtain ⟨x₂, hx₂Icc, hx₂Val⟩ :=
      intermediate_value_Icc (by norm_num : (5 : ℝ) ≤ 6) hInvCont.continuousOn hMemIcc
    have hx₂Ne5 : x₂ ≠ 5 := fun hEq5 ↦ by
      rw [hEq5, hAt5] at hx₂Val; exact hLt5.ne hx₂Val
    have hx₂Ne6 : x₂ ≠ 6 := fun hEq6 ↦ by
      rw [hEq6, hAt6] at hx₂Val; exact hGt6.ne' hx₂Val
    have hx₂Ioo : x₂ ∈ Set.Ioo (5 : ℝ) 6 :=
      ⟨lt_of_le_of_ne hx₂Icc.1 hx₂Ne5.symm, lt_of_le_of_ne hx₂Icc.2 hx₂Ne6⟩
    exact ⟨x₂, hx₂Ioo, by linarith [hx₂Ioo.1], hx₂Val.trans hAt4.symm⟩
  refine ⟨hhDiff, hStrictConv, hAt4, hAt5, hLt5, hAt6, hGt6, hEx2, ?_⟩
  intro X hFP hSurj
  obtain ⟨x₂, _, hx₂Ne4, hx₂Eq4⟩ := hEx2
  have hLeft : ∀ ξ : ℝ, algoAInvMap 0 1 1 0 h (X ξ) = ξ := fun ξ ↦
    (eq_algoAStep_iff_algoAInvMap_eq zero_lt_one zero_lt_one h ξ (X ξ)).mp (hFP ξ)
  obtain ⟨ξ₁, hξ₁⟩ := hSurj x₂
  obtain ⟨ξ₂, hξ₂⟩ := hSurj 4
  have hξEq : ξ₁ = ξ₂ := by
    rw [← hLeft ξ₁, ← hLeft ξ₂, hξ₁, hξ₂, hx₂Eq4]
  exact hx₂Ne4 (hξ₁.symm.trans ((congrArg X hξEq).trans hξ₂))

end AlgorithmA

/-! ### Section 2: Affine/Linear Observations — 1-Step Convergence, Woodbury `φ` & Jacobian -/

section LinearObservation

private lemma deriv_affine_obs (c d x : ℝ) : deriv (fun y : ℝ ↦ c + d * y) x = d := by
  have hd : HasDerivAt (fun y : ℝ ↦ c + d * y) d x := by
    simpa using (hasDerivAt_id x).const_mul d |>.const_add c
  exact hd.deriv

/-- For an affine scalar observation `h(x) = c + d * x`, the Algorithm (A) local variance, mean,
offset `φ`, and step map are completely independent of the current iterate `xCurr`. -/
theorem algoAParams_affine_const (m₀ v_x s b c d ξ xCurr : ℝ) :
    algoAVar v_x s (fun x ↦ c + d * x) xCurr = v_x * s / (s + v_x * d ^ 2) ∧
      algoAPhi m₀ v_x s b (fun x ↦ c + d * x) xCurr =
        (c + d * m₀ - b) ^ 2 / (2 * (s + v_x * d ^ 2)) ∧
      algoAStep m₀ v_x s b (fun x ↦ c + d * x) ξ xCurr =
        algoAStep m₀ v_x s b (fun x ↦ c + d * x) ξ 0 := by
  have hdCurr := deriv_affine_obs c d xCurr
  have hd0 := deriv_affine_obs c d 0
  refine ⟨by simp [algoAVar_apply, hdCurr], ?_, ?_⟩
  · rw [algoAPhi_apply, hdCurr]; ring
  · simp only [algoAStep_apply, algoAMean_apply, algoAVar_apply, hdCurr, hd0]
    congr 1; congr 1; ring

/-- Exact one-step convergence of Algorithm (A) for any affine observation `h(x) = c + d * x`
(regardless of whether the prior mean `m₀` arises from a nonlinear SDE drift): for all `j ≥ 1`,
`algoAIter` equals the very first step from `X^0 = 0`. -/
theorem algoAIter_affine_eq_step_zero (m₀ v_x s b c d ξ : ℝ) {j : ℕ} (hj : 1 ≤ j) :
    algoAIter m₀ v_x s b (fun x ↦ c + d * x) ξ j =
      algoAStep m₀ v_x s b (fun x ↦ c + d * x) ξ 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hj)
  rw [algoAIter_succ]
  exact (algoAParams_affine_const m₀ v_x s b c d ξ _).2.2

/-- Scalar affine-observation implicit map: for `v_x > 0` and `s > 0`, the 1-step map
`ξ ↦ algoAStep m₀ v_x s b (fun x ↦ c + d * x) ξ 0` is a global `IsImplicitSampleMapScalar` on
`Set.univ` with constant Woodbury offset `(c + d * m₀ - b)² / (2 * (s + v_x * d²))`. -/
theorem isImplicitSampleMapScalar_affine (m₀ : ℝ) {v_x s : ℝ} (hv : 0 < v_x) (hs : 0 < s)
    (b c d : ℝ) :
    IsImplicitSampleMapScalar
      (gaussianObsTargetF m₀ v_x s b (fun x ↦ c + d * x))
      (fun _ ↦ (c + d * m₀ - b) ^ 2 / (2 * (s + v_x * d ^ 2)))
      (fun ξ ↦ algoAStep m₀ v_x s b (fun x ↦ c + d * x) ξ 0) Set.univ := by
  let h : ℝ → ℝ := fun x ↦ c + d * x
  let a : ℝ := algoAMean m₀ v_x s b h 0
  let r : ℝ := √(algoAVar v_x s h 0)
  have hrPos : 0 < r := Real.sqrt_pos.mpr (algoAVar_pos hv hs h 0)
  have hBij : Function.Bijective (fun ξ ↦ algoAStep m₀ v_x s b h ξ 0) := by
    refine ⟨fun ξ₁ ξ₂ hEq ↦ ?_, fun y ↦ ⟨(y - a) / r, ?_⟩⟩
    · simp only [algoAStep_apply] at hEq
      exact mul_left_cancel₀ hrPos.ne' (by linarith)
    · simp only [algoAStep_apply, a, r]
      rw [mul_div_cancel₀ _ hrPos.ne']; ring
  have hDiff : Differentiable ℝ (fun ξ ↦ algoAStep m₀ v_x s b h ξ 0) := by
    simp only [algoAStep_apply]; fun_prop
  refine IsImplicitSampleMapScalar.of_univ hBij hDiff (fun ξ ↦ ?_)
  have hFP : algoAStep m₀ v_x s b h ξ 0 =
      algoAStep m₀ v_x s b h ξ (algoAStep m₀ v_x s b h ξ 0) :=
    (algoAParams_affine_const m₀ v_x s b c d ξ (algoAStep m₀ v_x s b h ξ 0)).2.2.symm
  have hSol := fixedPoint_algoAStep_solves_main hv hs hFP
  rwa [(algoAParams_affine_const m₀ v_x s b c d ξ _).2.1] at hSol

/-- Particle-independent scalar Jacobian for affine observations `h(x) = c + d * x`:
`implicitJacobianScalar` equals `√(v_x * s / (s + v_x * d²))`, independent of `m₀`, `b`, `c`,
and `ξ`. -/
theorem implicitJacobianScalar_affine (m₀ v_x s b c d ξ : ℝ) :
    implicitJacobianScalar (fun η ↦ algoAStep m₀ v_x s b (fun x ↦ c + d * x) η 0) ξ =
      √(v_x * s / (s + v_x * d ^ 2)) := by
  let h : ℝ → ℝ := fun x ↦ c + d * x
  have hDeriv : HasDerivAt (fun η ↦ algoAStep m₀ v_x s b h η 0) √(algoAVar v_x s h 0) ξ := by
    simp only [algoAStep_apply]
    simpa using ((hasDerivAt_id ξ).const_mul √(algoAVar v_x s h 0)).const_add
      (algoAMean m₀ v_x s b h 0)
  rw [implicitJacobianScalar_apply, hDeriv.deriv, (algoAParams_affine_const m₀ v_x s b c d ξ 0).1,
    abs_of_nonneg (Real.sqrt_nonneg _)]

section MultivariateLinear

variable {m k : ℕ}

/-- Multivariate Gaussian-prior / affine-Gaussian-observation negative log-density potential
`F(x) = ⟪x - m₀, S_x⁻¹ (x - m₀)⟫ / 2 + ⟪h₀ + H x - b, S_b⁻¹ (h₀ + H x - b)⟫ / 2` on `ℝ^m`, where
`m₀` may arise from an arbitrary nonlinear SDE transition step. -/
def linearObsTargetVecF (m₀ : EuclideanSpace ℝ (Fin m))
    (S_x : Matrix (Fin m) (Fin m) ℝ) (S_b : Matrix (Fin k) (Fin k) ℝ)
    (H : Matrix (Fin k) (Fin m) ℝ) (h₀ b : EuclideanSpace ℝ (Fin k))
    (x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ⟪x - m₀, S_x⁻¹.toEuclideanLin (x - m₀)⟫ / 2 +
    ⟪h₀ + H.toEuclideanLin x - b, S_b⁻¹.toEuclideanLin (h₀ + H.toEuclideanLin x - b)⟫ / 2

theorem linearObsTargetVecF_def (m₀ : EuclideanSpace ℝ (Fin m))
    (S_x : Matrix (Fin m) (Fin m) ℝ) (S_b : Matrix (Fin k) (Fin k) ℝ)
    (H : Matrix (Fin k) (Fin m) ℝ) (h₀ b : EuclideanSpace ℝ (Fin k)) :
    linearObsTargetVecF m₀ S_x S_b H h₀ b = fun x ↦
      ⟪x - m₀, S_x⁻¹.toEuclideanLin (x - m₀)⟫ / 2 +
        ⟪h₀ + H.toEuclideanLin x - b, S_b⁻¹.toEuclideanLin (h₀ + H.toEuclideanLin x - b)⟫ / 2 := by
  rfl

@[simp, grind =]
theorem linearObsTargetVecF_apply (m₀ : EuclideanSpace ℝ (Fin m))
    (S_x : Matrix (Fin m) (Fin m) ℝ) (S_b : Matrix (Fin k) (Fin k) ℝ)
    (H : Matrix (Fin k) (Fin m) ℝ) (h₀ b : EuclideanSpace ℝ (Fin k))
    (x : EuclideanSpace ℝ (Fin m)) :
    linearObsTargetVecF m₀ S_x S_b H h₀ b x =
      ⟪x - m₀, S_x⁻¹.toEuclideanLin (x - m₀)⟫ / 2 +
        ⟪h₀ + H.toEuclideanLin x - b, S_b⁻¹.toEuclideanLin (h₀ + H.toEuclideanLin x - b)⟫ / 2 := by
  rfl

/-- Posterior precision matrix `S_x⁻¹ + Hᵀ * S_b⁻¹ * H` on `ℝ^m`. -/
def linearPostPrecision (S_x : Matrix (Fin m) (Fin m) ℝ) (S_b : Matrix (Fin k) (Fin k) ℝ)
    (H : Matrix (Fin k) (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  S_x⁻¹ + Hᵀ * S_b⁻¹ * H

theorem linearPostPrecision_def (S_x : Matrix (Fin m) (Fin m) ℝ)
    (S_b : Matrix (Fin k) (Fin k) ℝ) (H : Matrix (Fin k) (Fin m) ℝ) :
    linearPostPrecision S_x S_b H = S_x⁻¹ + Hᵀ * S_b⁻¹ * H := by rfl

@[simp, grind =]
theorem linearPostPrecision_apply (S_x : Matrix (Fin m) (Fin m) ℝ)
    (S_b : Matrix (Fin k) (Fin k) ℝ) (H : Matrix (Fin k) (Fin m) ℝ) (i j : Fin m) :
    linearPostPrecision S_x S_b H i j = (S_x⁻¹ + Hᵀ * S_b⁻¹ * H) i j := by rfl

/-- Posterior covariance matrix `(S_x⁻¹ + Hᵀ * S_b⁻¹ * H)⁻¹` on `ℝ^m`. -/
def linearPostCov (S_x : Matrix (Fin m) (Fin m) ℝ) (S_b : Matrix (Fin k) (Fin k) ℝ)
    (H : Matrix (Fin k) (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  (linearPostPrecision S_x S_b H)⁻¹

theorem linearPostCov_def (S_x : Matrix (Fin m) (Fin m) ℝ) (S_b : Matrix (Fin k) (Fin k) ℝ)
    (H : Matrix (Fin k) (Fin m) ℝ) :
    linearPostCov S_x S_b H = (linearPostPrecision S_x S_b H)⁻¹ := by rfl

@[simp, grind =]
theorem linearPostCov_apply (S_x : Matrix (Fin m) (Fin m) ℝ) (S_b : Matrix (Fin k) (Fin k) ℝ)
    (H : Matrix (Fin k) (Fin m) ℝ) (i j : Fin m) :
    linearPostCov S_x S_b H i j = (linearPostPrecision S_x S_b H)⁻¹ i j := by rfl

/-- Posterior mean `(linearPostCov S_x S_b H) (S_x⁻¹ m₀ + Hᵀ S_b⁻¹ (b - h₀))` on `ℝ^m`. -/
def linearPostMean (m₀ : EuclideanSpace ℝ (Fin m))
    (S_x : Matrix (Fin m) (Fin m) ℝ) (S_b : Matrix (Fin k) (Fin k) ℝ)
    (H : Matrix (Fin k) (Fin m) ℝ) (h₀ b : EuclideanSpace ℝ (Fin k)) :
    EuclideanSpace ℝ (Fin m) :=
  (linearPostCov S_x S_b H).toEuclideanLin
    (S_x⁻¹.toEuclideanLin m₀ + (Hᵀ * S_b⁻¹).toEuclideanLin (b - h₀))

theorem linearPostMean_def (m₀ : EuclideanSpace ℝ (Fin m))
    (S_x : Matrix (Fin m) (Fin m) ℝ) (S_b : Matrix (Fin k) (Fin k) ℝ)
    (H : Matrix (Fin k) (Fin m) ℝ) (h₀ b : EuclideanSpace ℝ (Fin k)) :
    linearPostMean m₀ S_x S_b H h₀ b =
      (linearPostCov S_x S_b H).toEuclideanLin
        (S_x⁻¹.toEuclideanLin m₀ + (Hᵀ * S_b⁻¹).toEuclideanLin (b - h₀)) := by rfl

/-- Explicit Woodbury innovation quadratic form
`φ = ⟪h₀ + H m₀ - b, (S_b + H S_x Hᵀ)⁻¹ (h₀ + H m₀ - b)⟫ / 2` expressing the minimum value of
`linearObsTargetVecF` directly in terms of the prior drift state `m₀` and observation `b`. -/
def linearPostMinPhi (m₀ : EuclideanSpace ℝ (Fin m))
    (S_x : Matrix (Fin m) (Fin m) ℝ) (S_b : Matrix (Fin k) (Fin k) ℝ)
    (H : Matrix (Fin k) (Fin m) ℝ) (h₀ b : EuclideanSpace ℝ (Fin k)) : ℝ :=
  ⟪h₀ + H.toEuclideanLin m₀ - b,
    (S_b + H * S_x * Hᵀ)⁻¹.toEuclideanLin (h₀ + H.toEuclideanLin m₀ - b)⟫ / 2

theorem linearPostMinPhi_def (m₀ : EuclideanSpace ℝ (Fin m))
    (S_x : Matrix (Fin m) (Fin m) ℝ) (S_b : Matrix (Fin k) (Fin k) ℝ)
    (H : Matrix (Fin k) (Fin m) ℝ) (h₀ b : EuclideanSpace ℝ (Fin k)) :
    linearPostMinPhi m₀ S_x S_b H h₀ b =
      ⟪h₀ + H.toEuclideanLin m₀ - b,
        (S_b + H * S_x * Hᵀ)⁻¹.toEuclideanLin (h₀ + H.toEuclideanLin m₀ - b)⟫ / 2 := by rfl

@[simp, grind =]
theorem linearPostMinPhi_apply (m₀ : EuclideanSpace ℝ (Fin m))
    (S_x : Matrix (Fin m) (Fin m) ℝ) (S_b : Matrix (Fin k) (Fin k) ℝ)
    (H : Matrix (Fin k) (Fin m) ℝ) (h₀ b : EuclideanSpace ℝ (Fin k)) :
    linearPostMinPhi m₀ S_x S_b H h₀ b =
      ⟪h₀ + H.toEuclideanLin m₀ - b,
        (S_b + H * S_x * Hᵀ)⁻¹.toEuclideanLin (h₀ + H.toEuclideanLin m₀ - b)⟫ / 2 := by rfl

/-- Closed-form affine implicit map `X(ξ) = linearPostMean + √(linearPostCov) ξ` on `ℝ^m`. -/
def linearImplicitVecMap (m₀ : EuclideanSpace ℝ (Fin m))
    (S_x : Matrix (Fin m) (Fin m) ℝ) (S_b : Matrix (Fin k) (Fin k) ℝ)
    (H : Matrix (Fin k) (Fin m) ℝ) (h₀ b : EuclideanSpace ℝ (Fin k))
    (ξ : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  linearPostMean m₀ S_x S_b H h₀ b + (CFC.sqrt (linearPostCov S_x S_b H)).toEuclideanLin ξ

theorem linearImplicitVecMap_def (m₀ : EuclideanSpace ℝ (Fin m))
    (S_x : Matrix (Fin m) (Fin m) ℝ) (S_b : Matrix (Fin k) (Fin k) ℝ)
    (H : Matrix (Fin k) (Fin m) ℝ) (h₀ b : EuclideanSpace ℝ (Fin k)) :
    linearImplicitVecMap m₀ S_x S_b H h₀ b = fun ξ ↦
      linearPostMean m₀ S_x S_b H h₀ b +
        (CFC.sqrt (linearPostCov S_x S_b H)).toEuclideanLin ξ := by rfl

@[simp, grind =]
theorem linearImplicitVecMap_apply (m₀ : EuclideanSpace ℝ (Fin m))
    (S_x : Matrix (Fin m) (Fin m) ℝ) (S_b : Matrix (Fin k) (Fin k) ℝ)
    (H : Matrix (Fin k) (Fin m) ℝ) (h₀ b : EuclideanSpace ℝ (Fin k))
    (ξ : EuclideanSpace ℝ (Fin m)) :
    linearImplicitVecMap m₀ S_x S_b H h₀ b ξ =
      linearPostMean m₀ S_x S_b H h₀ b +
        (CFC.sqrt (linearPostCov S_x S_b H)).toEuclideanLin ξ := by rfl

/-- When `S_x` and `S_b` are symmetric positive definite, the posterior precision matrix
`linearPostPrecision S_x S_b H` is symmetric positive definite. -/
theorem posDef_linearPostPrecision {S_x : Matrix (Fin m) (Fin m) ℝ}
    {S_b : Matrix (Fin k) (Fin k) ℝ} (hSx : S_x.PosDef) (hSb : S_b.PosDef)
    (H : Matrix (Fin k) (Fin m) ℝ) : (linearPostPrecision S_x S_b H).PosDef := by
  rw [linearPostPrecision_def, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact hSx.inv.add_posSemidef (hSb.inv.posSemidef.conjTranspose_mul_mul_same H)

/-- When `S_x` and `S_b` are symmetric positive definite, the posterior covariance matrix
`linearPostCov S_x S_b H` is symmetric positive definite. -/
theorem posDef_linearPostCov {S_x : Matrix (Fin m) (Fin m) ℝ}
    {S_b : Matrix (Fin k) (Fin k) ℝ} (hSx : S_x.PosDef) (hSb : S_b.PosDef)
    (H : Matrix (Fin k) (Fin m) ℝ) : (linearPostCov S_x S_b H).PosDef :=
  (posDef_linearPostPrecision hSx hSb H).inv

private lemma posDef_innovCov {S_x : Matrix (Fin m) (Fin m) ℝ}
    {S_b : Matrix (Fin k) (Fin k) ℝ} (hSx : S_x.PosDef) (hSb : S_b.PosDef)
    (H : Matrix (Fin k) (Fin m) ℝ) : (S_b + H * S_x * Hᵀ).PosDef := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact hSb.add_posSemidef (hSx.posSemidef.mul_mul_conjTranspose_same H)

private lemma toEuclideanLin_mul_apply {p q r : ℕ}
    (M : Matrix (Fin p) (Fin q) ℝ) (N : Matrix (Fin q) (Fin r) ℝ)
    (v : EuclideanSpace ℝ (Fin r)) :
    (M * N).toEuclideanLin v = M.toEuclideanLin (N.toEuclideanLin v) := by
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]

private lemma toEuclideanLin_one_apply {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin v = v := by
  simp [Matrix.toEuclideanLin]

private lemma inner_symm_matrix_right {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) (u v : EuclideanSpace ℝ (Fin n)) :
    ⟪M.toEuclideanLin u, v⟫ = ⟪u, M.toEuclideanLin v⟫ := by
  rw [← Matrix.toEuclideanCLM_apply, ← Matrix.toEuclideanCLM_apply,
    ← ContinuousLinearMap.adjoint_inner_right, Matrix.adjoint_toEuclideanCLM, hM.eq]

private lemma kalman_gain_matrix_eq {S_x : Matrix (Fin m) (Fin m) ℝ}
    {S_b : Matrix (Fin k) (Fin k) ℝ} (hSx : S_x.PosDef) (hSb : S_b.PosDef)
    (H : Matrix (Fin k) (Fin m) ℝ) :
    linearPostCov S_x S_b H * Hᵀ * S_b⁻¹ = S_x * Hᵀ * (S_b + H * S_x * Hᵀ)⁻¹ := by
  let A := linearPostPrecision S_x S_b H
  let C := linearPostCov S_x S_b H
  let S := S_b + H * S_x * Hᵀ
  have hA : A.PosDef := posDef_linearPostPrecision hSx hSb H
  have hS : S.PosDef := posDef_innovCov hSx hSb H
  have hUnitA : IsUnit A.det := isUnit_iff_ne_zero.mpr hA.det_pos.ne'
  have hUnitS : IsUnit S.det := isUnit_iff_ne_zero.mpr hS.det_pos.ne'
  have hUnitSx : IsUnit S_x.det := isUnit_iff_ne_zero.mpr hSx.det_pos.ne'
  have hUnitSb : IsUnit S_b.det := isUnit_iff_ne_zero.mpr hSb.det_pos.ne'
  have hKey : A * (S_x * Hᵀ) = Hᵀ * S_b⁻¹ * S := by
    dsimp [A, S]
    rw [linearPostPrecision_def, Matrix.add_mul, ← Matrix.mul_assoc S_x⁻¹,
      Matrix.nonsing_inv_mul _ hUnitSx, Matrix.one_mul, Matrix.mul_add,
      ← Matrix.mul_assoc (Hᵀ * S_b⁻¹), Matrix.mul_assoc Hᵀ S_b⁻¹ S_b,
      Matrix.nonsing_inv_mul _ hUnitSb, Matrix.mul_one]
    simp only [Matrix.mul_assoc]
  have hLeft : S_x * Hᵀ = C * (Hᵀ * S_b⁻¹ * S) := by
    dsimp [C]; rw [linearPostCov_def, ← hKey, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hUnitA, Matrix.one_mul]
  calc
    C * Hᵀ * S_b⁻¹ = C * (Hᵀ * S_b⁻¹ * S) * S⁻¹ := by
      simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hUnitS, Matrix.mul_one]
    _ = S_x * Hᵀ * S⁻¹ := by rw [← hLeft]

/-- Kalman-gain Innovation form of the posterior mean:
`linearPostMean = m₀ + S_x Hᵀ (S_b + H S_x Hᵀ)⁻¹ (b - h₀ - H m₀)`. -/
theorem linearPostMean_eq_kalman (m₀ : EuclideanSpace ℝ (Fin m))
    {S_x : Matrix (Fin m) (Fin m) ℝ} {S_b : Matrix (Fin k) (Fin k) ℝ}
    (hSx : S_x.PosDef) (hSb : S_b.PosDef) (H : Matrix (Fin k) (Fin m) ℝ)
    (h₀ b : EuclideanSpace ℝ (Fin k)) :
    linearPostMean m₀ S_x S_b H h₀ b =
      m₀ + (S_x * Hᵀ * (S_b + H * S_x * Hᵀ)⁻¹).toEuclideanLin (b - h₀ - H.toEuclideanLin m₀) := by
  let A := linearPostPrecision S_x S_b H
  let C := linearPostCov S_x S_b H
  let S := S_b + H * S_x * Hᵀ
  have hA : A.PosDef := posDef_linearPostPrecision hSx hSb H
  have hUnitA : IsUnit A.det := isUnit_iff_ne_zero.mpr hA.det_pos.ne'
  have hGain : (linearPostPrecision S_x S_b H)⁻¹ * Hᵀ * S_b⁻¹ = S_x * Hᵀ * S⁻¹ := by
    simpa only [linearPostCov_def] using kalman_gain_matrix_eq hSx hSb H
  have hPrior : (linearPostPrecision S_x S_b H)⁻¹ * S_x⁻¹ = 1 - S_x * Hᵀ * S⁻¹ * H := by
    have hSub : S_x⁻¹ = A - Hᵀ * S_b⁻¹ * H := by
      dsimp [A]; rw [linearPostPrecision_def]; abel
    calc
      (linearPostPrecision S_x S_b H)⁻¹ * S_x⁻¹ = C * (A - Hᵀ * S_b⁻¹ * H) := by
        dsimp [C]; rw [linearPostCov_def, hSub]
      _ = C * A - (C * Hᵀ * S_b⁻¹) * H := by
        rw [Matrix.mul_sub]; simp only [Matrix.mul_assoc]
      _ = 1 - S_x * Hᵀ * S⁻¹ * H := by
        dsimp [C]; rw [linearPostCov_def, Matrix.nonsing_inv_mul _ hUnitA, hGain]
  rw [linearPostMean_def, map_add, ← toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply,
    linearPostCov_def, ← Matrix.mul_assoc _ Hᵀ S_b⁻¹, hGain, hPrior, map_sub,
    LinearMap.sub_apply, toEuclideanLin_one_apply, toEuclideanLin_mul_apply,
    map_sub, map_sub, map_sub]
  dsimp [S]
  abel

/-- Evaluating `linearObsTargetVecF` at `linearPostMean` yields the Woodbury minimum value
`linearPostMinPhi`. -/
theorem linearObsTargetVecF_linearPostMean_eq (m₀ : EuclideanSpace ℝ (Fin m))
    {S_x : Matrix (Fin m) (Fin m) ℝ} {S_b : Matrix (Fin k) (Fin k) ℝ}
    (hSx : S_x.PosDef) (hSb : S_b.PosDef) (H : Matrix (Fin k) (Fin m) ℝ)
    (h₀ b : EuclideanSpace ℝ (Fin k)) :
    linearObsTargetVecF m₀ S_x S_b H h₀ b (linearPostMean m₀ S_x S_b H h₀ b) =
      linearPostMinPhi m₀ S_x S_b H h₀ b := by
  let S := S_b + H * S_x * Hᵀ
  have hS : S.PosDef := posDef_innovCov hSx hSb H
  have hUnitS : IsUnit S.det := isUnit_iff_ne_zero.mpr hS.det_pos.ne'
  have hUnitSx : IsUnit S_x.det := isUnit_iff_ne_zero.mpr hSx.det_pos.ne'
  have hUnitSb : IsUnit S_b.det := isUnit_iff_ne_zero.mpr hSb.det_pos.ne'
  let δb : EuclideanSpace ℝ (Fin k) := b - h₀ - H.toEuclideanLin m₀
  have hNegδ : h₀ + H.toEuclideanLin m₀ - b = -δb := by dsimp [δb]; abel
  have hDiffMean : linearPostMean m₀ S_x S_b H h₀ b - m₀ = (S_x * Hᵀ * S⁻¹).toEuclideanLin δb := by
    rw [linearPostMean_eq_kalman m₀ hSx hSb H h₀ b]; abel
  have hDiffObs : h₀ + H.toEuclideanLin (linearPostMean m₀ S_x S_b H h₀ b) - b =
      -(S_b * S⁻¹).toEuclideanLin δb := by
    have hSplit : h₀ + H.toEuclideanLin (linearPostMean m₀ S_x S_b H h₀ b) - b =
        H.toEuclideanLin (linearPostMean m₀ S_x S_b H h₀ b - m₀) - δb := by
      rw [map_sub]; dsimp [δb]; abel
    rw [hSplit, hDiffMean, ← toEuclideanLin_mul_apply]
    have hMat : H * (S_x * Hᵀ * S⁻¹) = (S - S_b) * S⁻¹ := by
      dsimp [S]; rw [add_sub_cancel_left]; simp only [Matrix.mul_assoc]
    rw [hMat, Matrix.sub_mul, Matrix.mul_nonsing_inv _ hUnitS, map_sub Matrix.toEuclideanLin,
      LinearMap.sub_apply, toEuclideanLin_one_apply]
    abel
  rw [linearObsTargetVecF_apply, linearPostMinPhi_apply, hDiffMean, hDiffObs, hNegδ]
  rw [Matrix.inner_toEuclideanLin_toEuclideanLin, map_neg, map_neg, inner_neg_left,
    inner_neg_right, neg_neg, Matrix.inner_toEuclideanLin_toEuclideanLin]
  have hSinvT : (S⁻¹)ᴴ = S⁻¹ := hS.inv.isHermitian.eq
  have hSxT : S_xᴴ = S_x := hSx.isHermitian.eq
  have hSbT : S_bᴴ = S_b := hSb.isHermitian.eq
  have hTerm1 : (S_x * Hᵀ * S⁻¹)ᴴ * S_x⁻¹ * (S_x * Hᵀ * S⁻¹) = S⁻¹ * (H * S_x * Hᵀ) * S⁻¹ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hSinvT,
      Matrix.conjTranspose_eq_transpose_of_trivial Hᵀ, Matrix.transpose_transpose, hSxT]
    calc
      S⁻¹ * (H * S_x) * S_x⁻¹ * (S_x * Hᵀ * S⁻¹)
          = S⁻¹ * H * (S_x * S_x⁻¹) * S_x * Hᵀ * S⁻¹ := by simp only [Matrix.mul_assoc]
      _ = S⁻¹ * (H * S_x * Hᵀ) * S⁻¹ := by
          rw [Matrix.mul_nonsing_inv _ hUnitSx, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have hTerm2 : (S_b * S⁻¹)ᴴ * S_b⁻¹ * (S_b * S⁻¹) = S⁻¹ * S_b * S⁻¹ := by
    rw [Matrix.conjTranspose_mul, hSinvT, hSbT]
    calc
      S⁻¹ * S_b * S_b⁻¹ * (S_b * S⁻¹) = S⁻¹ * (S_b * S_b⁻¹) * S_b * S⁻¹ := by
          simp only [Matrix.mul_assoc]
      _ = S⁻¹ * S_b * S⁻¹ := by
          rw [Matrix.mul_nonsing_inv _ hUnitSb, Matrix.mul_one]
  rw [hTerm1, hTerm2, ← add_div]
  have hSum : S⁻¹ * (H * S_x * Hᵀ) * S⁻¹ + S⁻¹ * S_b * S⁻¹ = S⁻¹ := by
    have hFactor : S⁻¹ * (H * S_x * Hᵀ) * S⁻¹ + S⁻¹ * S_b * S⁻¹ = S⁻¹ * S * S⁻¹ := by
      dsimp [S]; rw [Matrix.mul_add, Matrix.add_mul, add_comm]
    rw [hFactor, Matrix.nonsing_inv_mul _ hUnitS, Matrix.one_mul]
  rw [← inner_add_right, ← LinearMap.add_apply, ← map_add Matrix.toEuclideanLin, hSum,
    inner_neg_left, inner_neg_right, neg_neg]

/-- Exact multivariate completion of the square for `linearObsTargetVecF`: for symmetric positive
definite `S_x` and `S_b`, `linearObsTargetVecF` equals the centered posterior quadratic form
around `linearPostMean` plus `linearPostMinPhi`. -/
theorem linearObsTargetVecF_completion_of_squares (m₀ : EuclideanSpace ℝ (Fin m))
    {S_x : Matrix (Fin m) (Fin m) ℝ} {S_b : Matrix (Fin k) (Fin k) ℝ}
    (hSx : S_x.PosDef) (hSb : S_b.PosDef) (H : Matrix (Fin k) (Fin m) ℝ)
    (h₀ b : EuclideanSpace ℝ (Fin k)) (x : EuclideanSpace ℝ (Fin m)) :
    linearObsTargetVecF m₀ S_x S_b H h₀ b x =
      ⟪x - linearPostMean m₀ S_x S_b H h₀ b,
        (linearPostPrecision S_x S_b H).toEuclideanLin
          (x - linearPostMean m₀ S_x S_b H h₀ b)⟫ / 2 +
        linearPostMinPhi m₀ S_x S_b H h₀ b := by
  let μ := linearPostMean m₀ S_x S_b H h₀ b
  let d := x - μ
  let A := linearPostPrecision S_x S_b H
  have hA : A.PosDef := posDef_linearPostPrecision hSx hSb H
  have hUnitA : IsUnit A.det := isUnit_iff_ne_zero.mpr hA.det_pos.ne'
  have hxEq : x - m₀ = d + (μ - m₀) := by dsimp [d]; abel
  have hyEq : h₀ + H.toEuclideanLin x - b = H.toEuclideanLin d + (h₀ + H.toEuclideanLin μ - b) := by
    dsimp [d]; rw [map_sub]; abel
  have hGradZero : S_x⁻¹.toEuclideanLin (μ - m₀) +
      (Hᵀ * S_b⁻¹).toEuclideanLin (h₀ + H.toEuclideanLin μ - b) = 0 := by
    have hAμ : A.toEuclideanLin μ =
        S_x⁻¹.toEuclideanLin m₀ + (Hᵀ * S_b⁻¹).toEuclideanLin (b - h₀) := by
      dsimp [μ]; rw [linearPostMean_def, ← toEuclideanLin_mul_apply]
      have hAC : A * linearPostCov S_x S_b H = 1 := by
        dsimp [A]; rw [linearPostCov_def, Matrix.mul_nonsing_inv _ hUnitA]
      rw [hAC, toEuclideanLin_one_apply]
    have hExpand : S_x⁻¹.toEuclideanLin (μ - m₀) +
        (Hᵀ * S_b⁻¹).toEuclideanLin (h₀ + H.toEuclideanLin μ - b) =
        A.toEuclideanLin μ -
          (S_x⁻¹.toEuclideanLin m₀ + (Hᵀ * S_b⁻¹).toEuclideanLin (b - h₀)) := by
      have hNeg : h₀ + H.toEuclideanLin μ - b = H.toEuclideanLin μ - (b - h₀) := by abel
      rw [map_sub, hNeg, map_sub, ← toEuclideanLin_mul_apply]
      dsimp [A]; rw [linearPostPrecision_def, map_add Matrix.toEuclideanLin, LinearMap.add_apply]
      abel
    rw [hExpand, hAμ, sub_self]
  rw [← linearObsTargetVecF_linearPostMean_eq m₀ hSx hSb H h₀ b]
  change linearObsTargetVecF m₀ S_x S_b H h₀ b x =
    ⟪d, A.toEuclideanLin d⟫ / 2 + linearObsTargetVecF m₀ S_x S_b H h₀ b μ
  rw [linearObsTargetVecF_apply, linearObsTargetVecF_apply, hxEq, hyEq]
  have hSymX := inner_symm_matrix_right hSx.inv.isHermitian d (μ - m₀)
  have hSymB := inner_symm_matrix_right hSb.inv.isHermitian
    (H.toEuclideanLin d) (h₀ + H.toEuclideanLin μ - b)
  have hAdjH : ⟪H.toEuclideanLin d, S_b⁻¹.toEuclideanLin (h₀ + H.toEuclideanLin μ - b)⟫ =
      ⟪d, (Hᵀ * S_b⁻¹).toEuclideanLin (h₀ + H.toEuclideanLin μ - b)⟫ := by
    rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial, toEuclideanLin_mul_apply]
  have hQuadH : ⟪H.toEuclideanLin d, S_b⁻¹.toEuclideanLin (H.toEuclideanLin d)⟫ =
      ⟪d, (Hᵀ * S_b⁻¹ * H).toEuclideanLin d⟫ := by
    rw [Matrix.inner_toEuclideanLin_toEuclideanLin, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hQuadA : ⟪d, A.toEuclideanLin d⟫ =
      ⟪d, S_x⁻¹.toEuclideanLin d⟫ + ⟪d, (Hᵀ * S_b⁻¹ * H).toEuclideanLin d⟫ := by
    dsimp [A]; rw [linearPostPrecision_def, map_add Matrix.toEuclideanLin, LinearMap.add_apply,
      inner_add_right]
  have hCross : ⟪d, S_x⁻¹.toEuclideanLin (μ - m₀)⟫ +
      ⟪d, (Hᵀ * S_b⁻¹).toEuclideanLin (h₀ + H.toEuclideanLin μ - b)⟫ = 0 := by
    rw [← inner_add_right, hGradZero, inner_zero_right]
  have hCrossX : ⟪μ - m₀, S_x⁻¹.toEuclideanLin d⟫ = ⟪d, S_x⁻¹.toEuclideanLin (μ - m₀)⟫ :=
    (real_inner_comm _ _).trans hSymX
  have hCrossB : ⟪h₀ + H.toEuclideanLin μ - b, S_b⁻¹.toEuclideanLin (H.toEuclideanLin d)⟫ =
      ⟪d, (Hᵀ * S_b⁻¹).toEuclideanLin (h₀ + H.toEuclideanLin μ - b)⟫ :=
    ((real_inner_comm _ _).trans hSymB).trans hAdjH
  simp only [map_add, inner_add_left, inner_add_right]
  linarith [hCross, hCrossX, hCrossB, hQuadH, hQuadA]

/-- Exact level-set identity for the closed-form multivariate linear solver:
`linearObsTargetVecF(linearImplicitVecMap(ξ)) - linearPostMinPhi = ‖ξ‖² / 2` for every `ξ ∈ ℝ^m`.
-/
theorem linearObsTargetVecF_linearImplicitVecMap_sub_phi (m₀ : EuclideanSpace ℝ (Fin m))
    {S_x : Matrix (Fin m) (Fin m) ℝ} {S_b : Matrix (Fin k) (Fin k) ℝ}
    (hSx : S_x.PosDef) (hSb : S_b.PosDef) (H : Matrix (Fin k) (Fin m) ℝ)
    (h₀ b : EuclideanSpace ℝ (Fin k)) (ξ : EuclideanSpace ℝ (Fin m)) :
    linearObsTargetVecF m₀ S_x S_b H h₀ b (linearImplicitVecMap m₀ S_x S_b H h₀ b ξ) -
      linearPostMinPhi m₀ S_x S_b H h₀ b = ‖ξ‖ ^ 2 / 2 := by
  let A := linearPostPrecision S_x S_b H
  let C := linearPostCov S_x S_b H
  let R := CFC.sqrt C
  have hA : A.PosDef := posDef_linearPostPrecision hSx hSb H
  have hC : C.PosDef := posDef_linearPostCov hSx hSb H
  have hUnitA : IsUnit A.det := isUnit_iff_ne_zero.mpr hA.det_pos.ne'
  have hDetR : R.det = √C.det := by simpa [R] using hC.posSemidef.det_sqrt
  have hDetRPos : 0 < R.det := by rw [hDetR]; exact Real.sqrt_pos.mpr hC.det_pos
  have hUnitR : IsUnit R.det := isUnit_iff_ne_zero.mpr hDetRPos.ne'
  have hRR : R * R = C := CFC.sqrt_mul_sqrt_self C hC.posSemidef.nonneg
  have hRT : Rᴴ = R := (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg C)).isHermitian.eq
  have hRAR : Rᴴ * A * R = 1 := by
    rw [hRT]
    have hMulR : (R * A * R) * R = 1 * R := by
      calc
        (R * A * R) * R = R * (A * (R * R)) := by simp only [Matrix.mul_assoc]
        _ = R * (A * C) := by rw [hRR]
        _ = R * 1 := by dsimp [C]; rw [linearPostCov_def, Matrix.mul_nonsing_inv _ hUnitA]
        _ = 1 * R := by rw [Matrix.mul_one, Matrix.one_mul]
    calc
      R * A * R = (R * A * R) * R * R⁻¹ := by
        rw [Matrix.mul_assoc (R * A * R) R R⁻¹, Matrix.mul_nonsing_inv _ hUnitR, Matrix.mul_one]
      _ = 1 * R * R⁻¹ := by rw [hMulR]
      _ = 1 := by rw [Matrix.one_mul, Matrix.mul_nonsing_inv _ hUnitR]
  rw [linearObsTargetVecF_completion_of_squares m₀ hSx hSb H h₀ b,
    linearImplicitVecMap_apply, add_sub_cancel_left, add_sub_cancel_right,
    Matrix.inner_toEuclideanLin_toEuclideanLin R A ξ, hRAR, toEuclideanLin_one_apply,
    real_inner_self_eq_norm_sq]

private lemma hasFDerivAt_linearImplicitVecMap (m₀ : EuclideanSpace ℝ (Fin m))
    (S_x : Matrix (Fin m) (Fin m) ℝ) (S_b : Matrix (Fin k) (Fin k) ℝ)
    (H : Matrix (Fin k) (Fin m) ℝ) (h₀ b : EuclideanSpace ℝ (Fin k))
    (ξ : EuclideanSpace ℝ (Fin m)) :
    HasFDerivAt (linearImplicitVecMap m₀ S_x S_b H h₀ b)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (linearPostCov S_x S_b H))) ξ := by
  let L := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (linearPostCov S_x S_b H))
  convert (hasFDerivAt_const (linearPostMean m₀ S_x S_b H h₀ b) ξ).add L.hasFDerivAt using 1
  · ext y
    simp [L, linearImplicitVecMap_apply, Matrix.toEuclideanCLM_apply]
  · simp [L]

/-- Global `IsImplicitSampleMap` theorem for the multivariate linear-observation case on `Set.univ`.
-/
theorem isImplicitSampleMap_linearImplicitVecMap (m₀ : EuclideanSpace ℝ (Fin m))
    {S_x : Matrix (Fin m) (Fin m) ℝ} {S_b : Matrix (Fin k) (Fin k) ℝ}
    (hSx : S_x.PosDef) (hSb : S_b.PosDef) (H : Matrix (Fin k) (Fin m) ℝ)
    (h₀ b : EuclideanSpace ℝ (Fin k)) :
    IsImplicitSampleMap (linearObsTargetVecF m₀ S_x S_b H h₀ b)
      (fun _ ↦ linearPostMinPhi m₀ S_x S_b H h₀ b)
      (linearImplicitVecMap m₀ S_x S_b H h₀ b) Set.univ := by
  let C := linearPostCov S_x S_b H
  let R := CFC.sqrt C
  have hC : C.PosDef := posDef_linearPostCov hSx hSb H
  have hDetR : R.det = √C.det := by simpa [R] using hC.posSemidef.det_sqrt
  have hDetRPos : 0 < R.det := by rw [hDetR]; exact Real.sqrt_pos.mpr hC.det_pos
  have hDetRNe : R.det ≠ 0 := hDetRPos.ne'
  let e := R.toEuclideanCLE hDetRNe
  have hBij : Function.Bijective (linearImplicitVecMap m₀ S_x S_b H h₀ b) := by
    refine ⟨fun ξ₁ ξ₂ hEq ↦ ?_, fun y ↦ ⟨e.symm (y - linearPostMean m₀ S_x S_b H h₀ b), ?_⟩⟩
    · rw [linearImplicitVecMap_apply, linearImplicitVecMap_apply, add_right_inj,
        ← Matrix.toEuclideanCLE_apply R hDetRNe, ← Matrix.toEuclideanCLE_apply R hDetRNe] at hEq
      exact e.injective hEq
    · rw [linearImplicitVecMap_apply, ← Matrix.toEuclideanCLE_apply R hDetRNe]
      change linearPostMean m₀ S_x S_b H h₀ b +
        e (e.symm (y - linearPostMean m₀ S_x S_b H h₀ b)) = y
      rw [e.apply_symm_apply, add_sub_cancel]
  exact IsImplicitSampleMap.of_univ hBij
    (fun ξ ↦ (hasFDerivAt_linearImplicitVecMap m₀ S_x S_b H h₀ b ξ).differentiableAt)
    (linearObsTargetVecF_linearImplicitVecMap_sub_phi m₀ hSx hSb H h₀ b)

/-- Particle-independent multivariate Jacobian: for symmetric positive definite `S_x` and `S_b`,
`implicitJacobian (linearImplicitVecMap m₀ S_x S_b H h₀ b) ξ =`
`(linearPostCov S_x S_b H).det ^ (1/2)`, strictly independent of `m₀`, `h₀`, `b`, and `ξ`. -/
theorem implicitJacobian_linearImplicitVecMap (m₀ : EuclideanSpace ℝ (Fin m))
    {S_x : Matrix (Fin m) (Fin m) ℝ} {S_b : Matrix (Fin k) (Fin k) ℝ}
    (hSx : S_x.PosDef) (hSb : S_b.PosDef) (H : Matrix (Fin k) (Fin m) ℝ)
    (h₀ b : EuclideanSpace ℝ (Fin k)) (ξ : EuclideanSpace ℝ (Fin m)) :
    implicitJacobian (linearImplicitVecMap m₀ S_x S_b H h₀ b) ξ =
      (linearPostCov S_x S_b H).det ^ ((1 : ℝ) / 2) := by
  have hC : (linearPostCov S_x S_b H).PosDef := posDef_linearPostCov hSx hSb H
  have hDetR : (CFC.sqrt (linearPostCov S_x S_b H)).det = √(linearPostCov S_x S_b H).det := by
    simpa using hC.posSemidef.det_sqrt
  rw [implicitJacobian_apply,
    (hasFDerivAt_linearImplicitVecMap m₀ S_x S_b H h₀ b ξ).fderiv,
    Matrix.det_toEuclideanCLM, hDetR, abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_eq_rpow]

/-- Woodbury covariance identity `linearPostCov S_x S_b H = S_x - S_x Hᵀ (S_b + H S_x Hᵀ)⁻¹ H S_x`.
-/
theorem linearPostCov_woodbury {S_x : Matrix (Fin m) (Fin m) ℝ}
    {S_b : Matrix (Fin k) (Fin k) ℝ} (hSx : S_x.PosDef) (hSb : S_b.PosDef)
    (H : Matrix (Fin k) (Fin m) ℝ) :
    linearPostCov S_x S_b H = S_x - S_x * Hᵀ * (S_b + H * S_x * Hᵀ)⁻¹ * H * S_x := by
  let A := linearPostPrecision S_x S_b H
  let C := linearPostCov S_x S_b H
  have hA : A.PosDef := posDef_linearPostPrecision hSx hSb H
  have hUnitA : IsUnit A.det := isUnit_iff_ne_zero.mpr hA.det_pos.ne'
  have hUnitSx : IsUnit S_x.det := isUnit_iff_ne_zero.mpr hSx.det_pos.ne'
  have hGain : (linearPostPrecision S_x S_b H)⁻¹ * Hᵀ * S_b⁻¹ =
      S_x * Hᵀ * (S_b + H * S_x * Hᵀ)⁻¹ := by
    simpa only [linearPostCov_def] using kalman_gain_matrix_eq hSx hSb H
  have hCSxInv : C * S_x⁻¹ = 1 - S_x * Hᵀ * (S_b + H * S_x * Hᵀ)⁻¹ * H := by
    have hSub : S_x⁻¹ = A - Hᵀ * S_b⁻¹ * H := by
      dsimp [A]; rw [linearPostPrecision_def]; abel
    calc
      C * S_x⁻¹ = C * A - (C * Hᵀ * S_b⁻¹) * H := by
        rw [hSub, Matrix.mul_sub]; simp only [Matrix.mul_assoc]
      _ = 1 - S_x * Hᵀ * (S_b + H * S_x * Hᵀ)⁻¹ * H := by
        dsimp [C]; rw [linearPostCov_def, Matrix.nonsing_inv_mul _ hUnitA, hGain]
  calc
    C = (C * S_x⁻¹) * S_x := by
      rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hUnitSx, Matrix.mul_one]
    _ = S_x - S_x * Hᵀ * (S_b + H * S_x * Hᵀ)⁻¹ * H * S_x := by
      rw [hCSxInv, Matrix.sub_mul, Matrix.one_mul]

/-- Optimal sequential importance sampling in the linear-observation regime: for fixed `m₀`, `h₀`,
and `b`, both `φ` and `implicitJacobian` are constant across `ξ`, so the unweighted pushforward of
`stdRefMeasure m` under `linearImplicitVecMap` equals `posteriorMeasure (linearObsTargetVecF ...)`.
-/
theorem map_stdRefMeasure_linearImplicitVecMap_eq_posteriorMeasure
    (m₀ : EuclideanSpace ℝ (Fin m)) {S_x : Matrix (Fin m) (Fin m) ℝ}
    {S_b : Matrix (Fin k) (Fin k) ℝ} (hSx : S_x.PosDef) (hSb : S_b.PosDef)
    (H : Matrix (Fin k) (Fin m) ℝ) (h₀ b : EuclideanSpace ℝ (Fin k)) :
    (stdRefMeasure m).map (linearImplicitVecMap m₀ S_x S_b H h₀ b) =
      posteriorMeasure (linearObsTargetVecF m₀ S_x S_b H h₀ b) := by
  have hMap := isImplicitSampleMap_linearImplicitVecMap m₀ hSx hSb H h₀ b
  have hC : (linearPostCov S_x S_b H).PosDef := posDef_linearPostCov hSx hSb H
  let wConst : ℝ := Real.exp (-linearPostMinPhi m₀ S_x S_b H h₀ b) *
    (linearPostCov S_x S_b H).det ^ ((1 : ℝ) / 2)
  have hwPos : 0 < wConst := mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hC.det_pos _)
  have hwConst : ∀ ξ ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin m))),
      implicitWeight (fun _ ↦ linearPostMinPhi m₀ S_x S_b H h₀ b)
        (linearImplicitVecMap m₀ S_x S_b H h₀ b) ξ = wConst := fun ξ _ ↦ by
    rw [implicitWeight_apply, implicitJacobian_linearImplicitVecMap m₀ hSx hSb H h₀ b ξ]
  have hInt : Integrable (fun x ↦ Real.exp (-linearObsTargetVecF m₀ S_x S_b H h₀ b x)) volume := by
    have hRefInt : Integrable
        (fun ξ ↦ (1 : ℝ) * implicitWeight (fun _ ↦ linearPostMinPhi m₀ S_x S_b H h₀ b)
          (linearImplicitVecMap m₀ S_x S_b H h₀ b) ξ) (stdRefMeasure m) :=
      (integrable_const wConst).congr (Eventually.of_forall fun ξ ↦ by
        dsimp only; rw [one_mul, hwConst ξ (mem_univ ξ)])
    simpa only [one_mul] using (integrable_implicitWeight_stdRefMeasure_iff hMap (fun _ ↦ 1)).mp
      hRefInt
  exact map_stdRefMeasure_eq_posteriorMeasure hMap hwPos hwConst hInt

end MultivariateLinear

end LinearObservation

end Papers.arxiv_1005_4002
