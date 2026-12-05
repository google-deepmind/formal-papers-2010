module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ming Lei, Pierre Del Moral, Christophe
   Baehr, "Error Analysis of Approximated PCRLBs for Nonlinear Dynamics", arXiv:1005.5348 (v1),
   https://arxiv.org/abs/1005.5348v1. Original paper copyright (c) 2010 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_1005_5348.MatrixInversion
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Gaussian.MixedMoments
import TauCeti.Probability.Distributions.Gaussian.Symmetry

/-!
# Nonlinear Dynamics and Approximated Gaussian Form (AGF) Moments

This module formalizes the discrete-time nonlinear dynamical model with additive Gaussian noise
from Section 2.1 of Lei–Del Moral–Baehr (`arXiv:1005.5348v1`) and the two Approximated Gaussian
Form (AGF) moment constructions from Section 3:

1. **Nonlinear dynamical model** (Eq. 1–2): `NonlinearStep` and `NonlinearDynamics` bundle the
   state transition $f_k : \mathbb{R}^n \to \mathbb{R}^n$, measurement map
   $h_k : \mathbb{R}^n \to \mathbb{R}^m$, positive definite noise covariances $Q_k \succ 0$ and
   $R_k \succ 0$, and initial Gaussian prior $(\bar{x}_0, P_0)$ with $P_0 \succ 0$.
2. **Jacobian and coordinate Hessians**: For a $C^2$ map
   $g : \mathbb{R}^{d_1} \to \mathbb{R}^{d_2}$, we define its Jacobian matrix `jacobianMatrix`
   and coordinate Hessian matrices `coordHessianMatrix g x i`, and prove the symmetry of each
   coordinate Hessian (`isSymm_coordHessianMatrix`).
3. **Second-order AGF moments** (Eq. 9–10): Mean correction
   $\breve{g} = \frac{1}{2} \sum_i e_i \mathrm{tr}(S_i P)$ and propagated covariance
   $\breve{P} = F P F^\top + \frac{1}{2} \sum_{i,j} e_i e_j^\top \mathrm{tr}(S_i P S_j P)$,
   together with positive semidefiniteness of $\breve{P}$ (`posSemidef_secondOrderCov`) and
   positive definiteness of $N + \breve{P}$ when $N \succ 0$ (`posDef_agfSecondOrderCov`).
4. **Gaussian Taylor moment theorem**: For the second-order Taylor expansion
   $T(\delta)_i = g_{0,i} + \sum_a F_{i,a} \delta_a + \frac{1}{2} \sum_{a,b} S_{i,a,b}
   \delta_a \delta_b$ evaluated at a centered multivariate Gaussian perturbation
   $\delta \sim \mathcal{N}(0, P)$ with $P \succeq 0$, the exact coordinate expectation equals
   $g_0 + \breve{g}$ (`integral_taylorQuadEval_multivariateGaussian`) and the exact coordinate
   covariance matrix equals $\breve{P}$ (`cov_taylorQuadEval_multivariateGaussian`).
5. **First-order AGF moments** (Eq. 11–12): `agfFirstOrderMean` and `agfFirstOrderCov`.

## Main declarations

- `Papers.arxiv_1005_5348.NonlinearStep`: One-step state and measurement maps with noise
  covariances $Q \succ 0$ and $R \succ 0$.
- `Papers.arxiv_1005_5348.NonlinearDynamics`: Time-varying discrete-time nonlinear dynamics
  with Gaussian initial state $(\bar{x}_0, P_0)$.
- `Papers.arxiv_1005_5348.jacobianMatrix`: Jacobian matrix of $g : E_{d_1} \to E_{d_2}$.
- `Papers.arxiv_1005_5348.coordHessianMatrix`: Hessian matrix of the $i$-th coordinate of $g$.
- `Papers.arxiv_1005_5348.isSymm_coordHessianMatrix`: Symmetry of `coordHessianMatrix` for $C^2$
  maps.
- `Papers.arxiv_1005_5348.secondOrderMeanCorr`: Second-order Hessian trace correction $\breve{f}$.
- `Papers.arxiv_1005_5348.secondOrderCov`: Second-order propagated covariance $\breve{P}$.
- `Papers.arxiv_1005_5348.posSemidef_secondOrderCov`: Positive semidefiniteness of $\breve{P}$.
- `Papers.arxiv_1005_5348.agfSecondOrderMean`, `Papers.arxiv_1005_5348.agfSecondOrderCov`:
  Mean and covariance of the second-order AGF (Eq. 9–10).
- `Papers.arxiv_1005_5348.agfFirstOrderMean`, `Papers.arxiv_1005_5348.agfFirstOrderCov`:
  Mean and covariance of the first-order AGF (Eq. 11–12).
- `Papers.arxiv_1005_5348.integral_taylorQuadEval_multivariateGaussian`: Exact expectation of the
  quadratic Taylor approximation under $\mathcal{N}(0, P)$.
- `Papers.arxiv_1005_5348.cov_taylorQuadEval_multivariateGaussian`: Exact covariance of the
  quadratic Taylor approximation under $\mathcal{N}(0, P)$ equals `secondOrderCov`.

## Source correspondence

- `errorofpcrlb-minglei.tex`:
  - Eqs. (1)–(2): `NonlinearStep`, `NonlinearDynamics`.
  - Eqs. (9)–(10): `secondOrderMeanCorr`, `secondOrderCov`, `agfSecondOrderMean`,
    `agfSecondOrderCov`, `integral_taylorQuadEval_multivariateGaussian`,
    `cov_taylorQuadEval_multivariateGaussian`.
  - Eqs. (11)–(12): `agfFirstOrderMean`, `agfFirstOrderCov`.
-/

@[expose] public section

namespace Papers.arxiv_1005_5348

open MeasureTheory ProbabilityTheory
open scoped Matrix ENNReal

section Model

/-- One step of a discrete-time nonlinear state-space model with additive Gaussian process
and measurement noise (Eq. 1–2):
`x_{k+1} = f x_k + w_k`, `z_k = h x_k + v_k`, where `w_k ~ N(0, Q)` and `v_k ~ N(0, R)` with
`Q.PosDef` and `R.PosDef`. -/
@[ext]
structure NonlinearStep (n m : ℕ) where
  /-- State transition map `f : ℝ^n → ℝ^n`. -/
  f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)
  /-- Measurement map `h : ℝ^n → ℝ^m`. -/
  h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)
  /-- Process noise covariance matrix `Q`. -/
  Q : Matrix (Fin n) (Fin n) ℝ
  /-- Measurement noise covariance matrix `R`. -/
  R : Matrix (Fin m) (Fin m) ℝ
  /-- Positive definiteness of process noise covariance `Q`. -/
  hQ : Q.PosDef
  /-- Positive definiteness of measurement noise covariance `R`. -/
  hR : R.PosDef

/-- A time-varying discrete-time nonlinear dynamical system with initial Gaussian prior mean `xBar₀`
and covariance `P₀`. -/
@[ext]
structure NonlinearDynamics (n m : ℕ) where
  /-- Step `k` transition/measurement model. -/
  step : ℕ → NonlinearStep n m
  /-- Initial Gaussian mean `x̄₀`. -/
  xBar0 : EuclideanSpace ℝ (Fin n)
  /-- Initial Gaussian covariance `P₀`. -/
  P0 : Matrix (Fin n) (Fin n) ℝ
  /-- Positive definiteness of `P₀`. -/
  hP0 : P0.PosDef

end Model

section Derivatives

/-- Standard `i`-th coordinate basis vector in `EuclideanSpace ℝ (Fin d)`. -/
def basisVec (d : ℕ) (i : Fin d) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (Pi.single i (1 : ℝ))

@[simp]
theorem basisVec_apply {d : ℕ} (i j : Fin d) :
    basisVec d i j = if j = i then 1 else 0 := by
  simp [basisVec]

/-- Rank-one basis outer product `e_i * e_jᵀ`, whose `(a, b)` entry is `1` iff `a = i ∧ b = j`. -/
def basisOuter {d : ℕ} (i j : Fin d) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun a b ↦ if a = i ∧ b = j then 1 else 0

@[simp]
theorem basisOuter_apply {d : ℕ} (i j a b : Fin d) :
    basisOuter i j a b = if a = i ∧ b = j then 1 else 0 := rfl

@[simp]
theorem basisOuter_transpose {d : ℕ} (i j : Fin d) :
    (basisOuter i j)ᵀ = basisOuter j i := by
  ext a b
  simp [basisOuter, and_comm]

/-- Jacobian matrix of `g : EuclideanSpace ℝ (Fin d₁) → EuclideanSpace ℝ (Fin d₂)` at `x`,
with `(i, j)` entry `∂g_i / ∂x_j (x) = fderiv ℝ (fun y ↦ g y i) x (basisVec d₁ j)`. -/
noncomputable def jacobianMatrix {d₁ d₂ : ℕ}
    (g : EuclideanSpace ℝ (Fin d₁) → EuclideanSpace ℝ (Fin d₂))
    (x : EuclideanSpace ℝ (Fin d₁)) : Matrix (Fin d₂) (Fin d₁) ℝ :=
  Matrix.of fun i j ↦ fderiv ℝ (fun y ↦ g y i) x (basisVec d₁ j)

/-- Unfolding lemma for `jacobianMatrix`. -/
theorem jacobianMatrix_def {d₁ d₂ : ℕ}
    (g : EuclideanSpace ℝ (Fin d₁) → EuclideanSpace ℝ (Fin d₂))
    (x : EuclideanSpace ℝ (Fin d₁)) :
    jacobianMatrix g x = Matrix.of fun i j ↦ fderiv ℝ (fun y ↦ g y i) x (basisVec d₁ j) := rfl

@[simp]
theorem jacobianMatrix_apply {d₁ d₂ : ℕ}
    (g : EuclideanSpace ℝ (Fin d₁) → EuclideanSpace ℝ (Fin d₂))
    (x : EuclideanSpace ℝ (Fin d₁)) (i : Fin d₂) (j : Fin d₁) :
    jacobianMatrix g x i j = fderiv ℝ (fun y ↦ g y i) x (basisVec d₁ j) := rfl

/-- Coordinate Hessian matrix of the `i`-th component of
`g : EuclideanSpace ℝ (Fin d₁) → EuclideanSpace ℝ (Fin d₂)` at `x`, with `(a, b)` entry
`∂² g_i / (∂x_a ∂x_b) (x)`. -/
noncomputable def coordHessianMatrix {d₁ d₂ : ℕ}
    (g : EuclideanSpace ℝ (Fin d₁) → EuclideanSpace ℝ (Fin d₂))
    (x : EuclideanSpace ℝ (Fin d₁)) (i : Fin d₂) : Matrix (Fin d₁) (Fin d₁) ℝ :=
  Matrix.of fun a b ↦ fderiv ℝ (fderiv ℝ (fun y ↦ g y i)) x (basisVec d₁ a) (basisVec d₁ b)

/-- Unfolding lemma for `coordHessianMatrix`. -/
theorem coordHessianMatrix_def {d₁ d₂ : ℕ}
    (g : EuclideanSpace ℝ (Fin d₁) → EuclideanSpace ℝ (Fin d₂))
    (x : EuclideanSpace ℝ (Fin d₁)) (i : Fin d₂) :
    coordHessianMatrix g x i = Matrix.of fun a b ↦
      fderiv ℝ (fderiv ℝ (fun y ↦ g y i)) x (basisVec d₁ a) (basisVec d₁ b) := rfl

@[simp]
theorem coordHessianMatrix_apply {d₁ d₂ : ℕ}
    (g : EuclideanSpace ℝ (Fin d₁) → EuclideanSpace ℝ (Fin d₂))
    (x : EuclideanSpace ℝ (Fin d₁)) (i : Fin d₂) (a b : Fin d₁) :
    coordHessianMatrix g x i a b =
      fderiv ℝ (fderiv ℝ (fun y ↦ g y i)) x (basisVec d₁ a) (basisVec d₁ b) := rfl

/-- If the `i`-th component of `g` is `C²` at `x`, then its coordinate Hessian matrix is
symmetric (`coordHessianMatrix g x i` satisfies `IsSymm`). -/
theorem isSymm_coordHessianMatrix {d₁ d₂ : ℕ}
    {g : EuclideanSpace ℝ (Fin d₁) → EuclideanSpace ℝ (Fin d₂)}
    {x : EuclideanSpace ℝ (Fin d₁)} {i : Fin d₂}
    (hg : ContDiffAt ℝ 2 (fun y ↦ g y i) x) :
    (coordHessianMatrix g x i).IsSymm := by
  have hsym : IsSymmSndFDerivAt ℝ (fun y ↦ g y i) x :=
    hg.isSymmSndFDerivAt (by simp)
  ext a b
  exact hsym.eq (basisVec d₁ b) (basisVec d₁ a)

end Derivatives

section AGFMoments

/-- Second-order mean correction vector `ğ = (1/2) ∑_i e_i tr(S_i P)` (Eq. 9–10). -/
noncomputable def secondOrderMeanCorr {d₁ d₂ : ℕ}
    (S : Fin d₂ → Matrix (Fin d₁) (Fin d₁) ℝ) (P : Matrix (Fin d₁) (Fin d₁) ℝ) :
    EuclideanSpace ℝ (Fin d₂) :=
  WithLp.toLp 2 fun i ↦ (1 / 2 : ℝ) * Matrix.trace (S i * P)

/-- Unfolding lemma for `secondOrderMeanCorr`. -/
theorem secondOrderMeanCorr_def {d₁ d₂ : ℕ}
    (S : Fin d₂ → Matrix (Fin d₁) (Fin d₁) ℝ) (P : Matrix (Fin d₁) (Fin d₁) ℝ) :
    secondOrderMeanCorr S P = WithLp.toLp 2 fun i ↦ (1 / 2 : ℝ) * Matrix.trace (S i * P) := rfl

@[simp]
theorem secondOrderMeanCorr_apply {d₁ d₂ : ℕ}
    (S : Fin d₂ → Matrix (Fin d₁) (Fin d₁) ℝ) (P : Matrix (Fin d₁) (Fin d₁) ℝ) (i : Fin d₂) :
    secondOrderMeanCorr S P i = (1 / 2 : ℝ) * Matrix.trace (S i * P) := rfl

/-- Second-order propagated covariance `P̆ = F P Fᵀ + (1/2) ∑_{i,j} e_i e_jᵀ tr(S_i P S_j P)`
(Eq. 9–10). -/
noncomputable def secondOrderCov {d₁ d₂ : ℕ}
    (F : Matrix (Fin d₂) (Fin d₁) ℝ) (S : Fin d₂ → Matrix (Fin d₁) (Fin d₁) ℝ)
    (P : Matrix (Fin d₁) (Fin d₁) ℝ) : Matrix (Fin d₂) (Fin d₂) ℝ :=
  F * P * Fᵀ + (1 / 2 : ℝ) • Matrix.of fun i j ↦ Matrix.trace (S i * P * S j * P)

/-- Unfolding lemma for `secondOrderCov`. -/
theorem secondOrderCov_def {d₁ d₂ : ℕ}
    (F : Matrix (Fin d₂) (Fin d₁) ℝ) (S : Fin d₂ → Matrix (Fin d₁) (Fin d₁) ℝ)
    (P : Matrix (Fin d₁) (Fin d₁) ℝ) :
    secondOrderCov F S P =
      F * P * Fᵀ + (1 / 2 : ℝ) • Matrix.of fun i j ↦ Matrix.trace (S i * P * S j * P) := rfl

@[simp]
theorem secondOrderCov_apply {d₁ d₂ : ℕ}
    (F : Matrix (Fin d₂) (Fin d₁) ℝ) (S : Fin d₂ → Matrix (Fin d₁) (Fin d₁) ℝ)
    (P : Matrix (Fin d₁) (Fin d₁) ℝ) (i j : Fin d₂) :
    secondOrderCov F S P i j =
      (F * P * Fᵀ) i j + (1 / 2 : ℝ) * Matrix.trace (S i * P * S j * P) := rfl

/-- Equivalence between the paper's explicit outer-product sum
`(1/2) ∑_i ∑_j basisOuter i j * tr(S_i P S_j P)` and the matrix `(1/2) • Matrix.of ...`. -/
theorem secondOrderCov_eq_sum_basisOuter {d₁ d₂ : ℕ}
    (F : Matrix (Fin d₂) (Fin d₁) ℝ) (S : Fin d₂ → Matrix (Fin d₁) (Fin d₁) ℝ)
    (P : Matrix (Fin d₁) (Fin d₁) ℝ) :
    secondOrderCov F S P =
      F * P * Fᵀ + (1 / 2 : ℝ) • ∑ i : Fin d₂, ∑ j : Fin d₂,
        Matrix.trace (S i * P * S j * P) • basisOuter i j := by
  ext a b
  simp only [secondOrderCov_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply,
    basisOuter_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  congr 1
  rw [Finset.sum_comm]
  simp only [ite_and, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- The second-order propagated covariance `secondOrderCov F S P` is positive semidefinite
whenever `P` is positive semidefinite and every Hessian `S i` is symmetric. -/
theorem posSemidef_secondOrderCov {d₁ d₂ : ℕ}
    (F : Matrix (Fin d₂) (Fin d₁) ℝ) (S : Fin d₂ → Matrix (Fin d₁) (Fin d₁) ℝ)
    {P : Matrix (Fin d₁) (Fin d₁) ℝ} (hP : P.PosSemidef) (hS : ∀ i, (S i).IsSymm) :
    (secondOrderCov F S P).PosSemidef := by
  refine (posSemidef_mul_mul_transpose hP F).add ?_
  exact (posSemidef_trace_gram hP S hS).smul (by norm_num)

/-- Full second-order AGF mean `g(x̂) + ğ(x̂, P̂)` (Eq. 9–10). -/
noncomputable def agfSecondOrderMean {d₁ d₂ : ℕ}
    (g : EuclideanSpace ℝ (Fin d₁) → EuclideanSpace ℝ (Fin d₂))
    (xHat : EuclideanSpace ℝ (Fin d₁)) (PHat : Matrix (Fin d₁) (Fin d₁) ℝ) :
    EuclideanSpace ℝ (Fin d₂) :=
  g xHat + secondOrderMeanCorr (coordHessianMatrix g xHat) PHat

/-- Unfolding lemma for `agfSecondOrderMean`. -/
theorem agfSecondOrderMean_def {d₁ d₂ : ℕ}
    (g : EuclideanSpace ℝ (Fin d₁) → EuclideanSpace ℝ (Fin d₂))
    (xHat : EuclideanSpace ℝ (Fin d₁)) (PHat : Matrix (Fin d₁) (Fin d₁) ℝ) :
    agfSecondOrderMean g xHat PHat =
      g xHat + secondOrderMeanCorr (coordHessianMatrix g xHat) PHat := rfl

@[simp]
theorem agfSecondOrderMean_apply {d₁ d₂ : ℕ}
    (g : EuclideanSpace ℝ (Fin d₁) → EuclideanSpace ℝ (Fin d₂))
    (xHat : EuclideanSpace ℝ (Fin d₁)) (PHat : Matrix (Fin d₁) (Fin d₁) ℝ) (i : Fin d₂) :
    agfSecondOrderMean g xHat PHat i =
      g xHat i + (1 / 2 : ℝ) * Matrix.trace (coordHessianMatrix g xHat i * PHat) := rfl

/-- Full second-order AGF covariance `N + P̆(x̂, P̂)` where `N` is the additive noise covariance
`Q` or `R` (Eq. 9–10). -/
noncomputable def agfSecondOrderCov {d₁ d₂ : ℕ}
    (g : EuclideanSpace ℝ (Fin d₁) → EuclideanSpace ℝ (Fin d₂))
    (xHat : EuclideanSpace ℝ (Fin d₁)) (PHat : Matrix (Fin d₁) (Fin d₁) ℝ)
    (N : Matrix (Fin d₂) (Fin d₂) ℝ) : Matrix (Fin d₂) (Fin d₂) ℝ :=
  secondOrderCov (jacobianMatrix g xHat) (coordHessianMatrix g xHat) PHat + N

/-- Unfolding lemma for `agfSecondOrderCov`. -/
theorem agfSecondOrderCov_def {d₁ d₂ : ℕ}
    (g : EuclideanSpace ℝ (Fin d₁) → EuclideanSpace ℝ (Fin d₂))
    (xHat : EuclideanSpace ℝ (Fin d₁)) (PHat : Matrix (Fin d₁) (Fin d₁) ℝ)
    (N : Matrix (Fin d₂) (Fin d₂) ℝ) :
    agfSecondOrderCov g xHat PHat N =
      secondOrderCov (jacobianMatrix g xHat) (coordHessianMatrix g xHat) PHat + N := rfl

@[simp]
theorem agfSecondOrderCov_apply {d₁ d₂ : ℕ}
    (g : EuclideanSpace ℝ (Fin d₁) → EuclideanSpace ℝ (Fin d₂))
    (xHat : EuclideanSpace ℝ (Fin d₁)) (PHat : Matrix (Fin d₁) (Fin d₁) ℝ)
    (N : Matrix (Fin d₂) (Fin d₂) ℝ) (i j : Fin d₂) :
    agfSecondOrderCov g xHat PHat N i j =
      secondOrderCov (jacobianMatrix g xHat) (coordHessianMatrix g xHat) PHat i j + N i j := rfl

/-- The full second-order AGF covariance `agfSecondOrderCov g xHat PHat N` is positive definite
whenever `N` is positive definite, `PHat` is positive semidefinite, and `g` is `C²` at `xHat`. -/
theorem posDef_agfSecondOrderCov {d₁ d₂ : ℕ}
    {g : EuclideanSpace ℝ (Fin d₁) → EuclideanSpace ℝ (Fin d₂)}
    {xHat : EuclideanSpace ℝ (Fin d₁)} {PHat : Matrix (Fin d₁) (Fin d₁) ℝ}
    {N : Matrix (Fin d₂) (Fin d₂) ℝ}
    (hg : ∀ i, ContDiffAt ℝ 2 (fun y ↦ g y i) xHat)
    (hP : PHat.PosSemidef) (hN : N.PosDef) :
    (agfSecondOrderCov g xHat PHat N).PosDef :=
  posSemidef_add_posDef
    (posSemidef_secondOrderCov _ _ hP fun i ↦ isSymm_coordHessianMatrix (hg i)) hN

/-- First-order AGF mean `g(x̂)` (Eq. 11–12). -/
def agfFirstOrderMean {d₁ d₂ : ℕ}
    (g : EuclideanSpace ℝ (Fin d₁) → EuclideanSpace ℝ (Fin d₂))
    (xHat : EuclideanSpace ℝ (Fin d₁)) : EuclideanSpace ℝ (Fin d₂) :=
  g xHat

@[simp]
theorem agfFirstOrderMean_apply {d₁ d₂ : ℕ}
    (g : EuclideanSpace ℝ (Fin d₁) → EuclideanSpace ℝ (Fin d₂))
    (xHat : EuclideanSpace ℝ (Fin d₁)) (i : Fin d₂) :
    agfFirstOrderMean g xHat i = g xHat i := rfl

/-- First-order AGF covariance `N` (Eq. 11–12). -/
def agfFirstOrderCov {d₂ : ℕ} (N : Matrix (Fin d₂) (Fin d₂) ℝ) : Matrix (Fin d₂) (Fin d₂) ℝ :=
  N

@[simp]
theorem agfFirstOrderCov_apply {d₂ : ℕ} (N : Matrix (Fin d₂) (Fin d₂) ℝ) (i j : Fin d₂) :
    agfFirstOrderCov N i j = N i j := rfl

end AGFMoments

section TaylorGaussianExpectation

/-- Second-order Taylor polynomial of a map with basepoint value `g₀`, Jacobian `F`, and symmetric
coordinate Hessians `S`, evaluated at perturbation `δ`:
`T(δ)_i = g₀_i + ∑_a F_{i,a} δ_a + (1/2) ∑_{a,b} S_{i,a,b} δ_a δ_b`. -/
noncomputable def taylorQuadEval {d₁ d₂ : ℕ} (g₀ : EuclideanSpace ℝ (Fin d₂))
    (F : Matrix (Fin d₂) (Fin d₁) ℝ) (S : Fin d₂ → Matrix (Fin d₁) (Fin d₁) ℝ)
    (δ : EuclideanSpace ℝ (Fin d₁)) : EuclideanSpace ℝ (Fin d₂) :=
  WithLp.toLp 2 fun i ↦
    g₀ i + ∑ a : Fin d₁, F i a * δ a +
      (1 / 2 : ℝ) * ∑ a : Fin d₁, ∑ b : Fin d₁, S i a b * (δ a * δ b)

@[simp]
theorem taylorQuadEval_apply {d₁ d₂ : ℕ} (g₀ : EuclideanSpace ℝ (Fin d₂))
    (F : Matrix (Fin d₂) (Fin d₁) ℝ) (S : Fin d₂ → Matrix (Fin d₁) (Fin d₁) ℝ)
    (δ : EuclideanSpace ℝ (Fin d₁)) (i : Fin d₂) :
    taylorQuadEval g₀ F S δ i =
      g₀ i + ∑ a : Fin d₁, F i a * δ a +
        (1 / 2 : ℝ) * ∑ a : Fin d₁, ∑ b : Fin d₁, S i a b * (δ a * δ b) := rfl

private lemma memLp_coord {d : ℕ} (P : Matrix (Fin d) (Fin d) ℝ) (a : Fin d)
    (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp (fun δ : EuclideanSpace ℝ (Fin d) ↦ δ a) p (multivariateGaussian 0 P) := by
  simpa using IsGaussian.memLp_dual (multivariateGaussian 0 P) (EuclideanSpace.proj a) p hp

private lemma integrable_coord {d : ℕ} (P : Matrix (Fin d) (Fin d) ℝ) (a : Fin d) :
    Integrable (fun δ : EuclideanSpace ℝ (Fin d) ↦ δ a) (multivariateGaussian 0 P) :=
  (memLp_coord P a 1 (by simp)).integrable le_rfl

private lemma integrable_coord_mul {d : ℕ} (P : Matrix (Fin d) (Fin d) ℝ) (a b : Fin d) :
    Integrable (fun δ : EuclideanSpace ℝ (Fin d) ↦ δ a * δ b) (multivariateGaussian 0 P) :=
  (memLp_coord P a 2 (by simp)).integrable_mul (memLp_coord P b 2 (by simp))

private lemma memLp_coord_mul {d : ℕ} (P : Matrix (Fin d) (Fin d) ℝ) (a b : Fin d) :
    MemLp (fun δ : EuclideanSpace ℝ (Fin d) ↦ δ a * δ b) 2 (multivariateGaussian 0 P) :=
  have : ENNReal.HolderTriple 4 4 2 := ⟨by
    rw [← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
      ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), ← mul_assoc,
      ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]⟩
  (memLp_coord P a 4 (by simp)).fun_mul (memLp_coord P b 4 (by simp))

private lemma integrable_coord_mul_three {d : ℕ} (P : Matrix (Fin d) (Fin d) ℝ) (a b c : Fin d) :
    Integrable (fun δ : EuclideanSpace ℝ (Fin d) ↦ δ a * δ b * δ c)
      (multivariateGaussian 0 P) :=
  (memLp_coord_mul P a b).integrable_mul (memLp_coord P c 2 (by simp))

private lemma integral_coord_zero {d : ℕ} (P : Matrix (Fin d) (Fin d) ℝ) (a : Fin d) :
    (∫ δ : EuclideanSpace ℝ (Fin d), δ a ∂multivariateGaussian 0 P) = 0 :=
  TauCeti.Probability.integral_eval_multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) P a

private lemma integral_coord_mul_eq {d : ℕ} {P : Matrix (Fin d) (Fin d) ℝ} (hP : P.PosSemidef)
    (a b : Fin d) :
    (∫ δ : EuclideanSpace ℝ (Fin d), δ a * δ b ∂multivariateGaussian 0 P) = P a b := by
  have hcov := covariance_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ (Fin d))) hP a b
  rw [covariance_eq_sub (memLp_coord P a 2 (by simp)) (memLp_coord P b 2 (by simp))] at hcov
  have ha0 : (multivariateGaussian 0 P)[fun x : EuclideanSpace ℝ (Fin d) ↦ x a] = 0 :=
    integral_coord_zero P a
  have hb0 : (multivariateGaussian 0 P)[fun x : EuclideanSpace ℝ (Fin d) ↦ x b] = 0 :=
    integral_coord_zero P b
  simpa [Pi.mul_apply, ha0, hb0] using hcov

private lemma integral_coord_mul_three_eq_zero {d : ℕ} (P : Matrix (Fin d) (Fin d) ℝ)
    (a b c : Fin d) :
    (∫ δ : EuclideanSpace ℝ (Fin d), δ a * δ b * δ c ∂multivariateGaussian 0 P) = 0 := by
  have hodd := IsGaussian.integral_comp_sub_eq_zero_of_odd
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) P)
    (f := fun δ : EuclideanSpace ℝ (Fin d) ↦ δ a * δ b * δ c)
    (fun δ ↦ by simp only [PiLp.neg_apply]; ring)
  simpa using hodd

private lemma integral_quad_multivariateGaussian_zero {d : ℕ}
    {M P : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsSymm) (hP : P.PosSemidef) :
    (∫ δ : EuclideanSpace ℝ (Fin d),
        ∑ a : Fin d, ∑ b : Fin d, M a b * (δ a * δ b) ∂multivariateGaussian 0 P) =
      Matrix.trace (M * P) := by
  have hint : ∀ a ∈ (Finset.univ : Finset (Fin d)),
      Integrable (fun δ : EuclideanSpace ℝ (Fin d) ↦ ∑ b : Fin d, M a b * (δ a * δ b))
        (multivariateGaussian 0 P) := fun a _ ↦
    integrable_finsetSum _ fun b _ ↦ (integrable_coord_mul P a b).const_mul (M a b)
  rw [integral_finsetSum _ hint]
  simp_rw [integral_finsetSum _ fun b _ ↦ (integrable_coord_mul P _ b).const_mul _,
    integral_const_mul, integral_coord_mul_eq hP]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  rw [hM.apply b a]

private lemma quad_sum_pairing1 {d : ℕ} {A B P : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) :
    (∑ e : Fin d, ∑ f : Fin d, ∑ a : Fin d, ∑ b : Fin d,
        (1 / 4 : ℝ) * A e f * B a b * (P e f * P a b)) =
      ((1 / 2 : ℝ) * Matrix.trace (A * P)) * ((1 / 2 : ℝ) * Matrix.trace (B * P)) := by
  have h1 : (∑ e : Fin d, ∑ f : Fin d, (1 / 2 : ℝ) * (A e f * P e f)) =
      (1 / 2 : ℝ) * Matrix.trace (A * P) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun f _ ↦ ?_
    rw [hA.apply e f]
  have h2 : (∑ a : Fin d, ∑ b : Fin d, (1 / 2 : ℝ) * (B a b * P a b)) =
      (1 / 2 : ℝ) * Matrix.trace (B * P) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [hB.apply a b]
  rw [← h1, ← h2, Finset.sum_mul]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  ring

private lemma trace_four_eq_sum {d : ℕ} (A P B Q : Matrix (Fin d) (Fin d) ℝ) :
    Matrix.trace (A * P * B * Q) =
      ∑ e : Fin d, ∑ f : Fin d, ∑ a : Fin d, ∑ b : Fin d, A e f * P f a * B a b * Q b e := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  calc
    (∑ b : Fin d, ∑ a : Fin d, ∑ f : Fin d, A e f * P f a * B a b * Q b e)
        = ∑ b : Fin d, ∑ f : Fin d, ∑ a : Fin d, A e f * P f a * B a b * Q b e := by
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [Finset.sum_comm]
    _ = ∑ f : Fin d, ∑ b : Fin d, ∑ a : Fin d, A e f * P f a * B a b * Q b e := by
          rw [Finset.sum_comm]
    _ = ∑ f : Fin d, ∑ a : Fin d, ∑ b : Fin d, A e f * P f a * B a b * Q b e := by
          refine Finset.sum_congr rfl fun f _ ↦ ?_
          rw [Finset.sum_comm]

private lemma quad_sum_pairing2 {d : ℕ} {A B P : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsSymm) (hP : P.IsSymm) :
    (∑ e : Fin d, ∑ f : Fin d, ∑ a : Fin d, ∑ b : Fin d,
        (1 / 4 : ℝ) * A e f * B a b * (P e a * P f b)) =
      (1 / 4 : ℝ) * Matrix.trace (A * P * B * P) := by
  rw [trace_four_eq_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [hA.apply e f, hP.apply e b]
  ring

private lemma quad_sum_pairing3 {d : ℕ} {A B P : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) (hP : P.IsSymm) :
    (∑ e : Fin d, ∑ f : Fin d, ∑ a : Fin d, ∑ b : Fin d,
        (1 / 4 : ℝ) * A e f * B a b * (P e b * P f a)) =
      (1 / 4 : ℝ) * Matrix.trace (A * P * B * P) := by
  rw [trace_four_eq_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [hA.apply e f, hB.apply a b, hP.apply e b]
  ring

private lemma memLp_finsetSum_aux {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, MemLp (f i) 2 μ) :
    MemLp (fun x ↦ ∑ i ∈ s, f i x) 2 μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert a s ha ih =>
    have h1 : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x
      exact Finset.sum_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma memLp_taylorQuadEval_coord {d₁ d₂ : ℕ}
    (g₀ : EuclideanSpace ℝ (Fin d₂)) (F : Matrix (Fin d₂) (Fin d₁) ℝ)
    (S : Fin d₂ → Matrix (Fin d₁) (Fin d₁) ℝ) (P : Matrix (Fin d₁) (Fin d₁) ℝ)
    (i : Fin d₂) :
    MemLp (fun δ : EuclideanSpace ℝ (Fin d₁) ↦ taylorQuadEval g₀ F S δ i) 2
      (multivariateGaussian 0 P) := by
  have hlin : MemLp (fun δ : EuclideanSpace ℝ (Fin d₁) ↦ ∑ a : Fin d₁, F i a * δ a) 2
      (multivariateGaussian 0 P) :=
    memLp_finsetSum_aux Finset.univ fun a _ ↦ (memLp_coord P a 2 (by simp)).const_mul (F i a)
  have hquad : MemLp (fun δ : EuclideanSpace ℝ (Fin d₁) ↦
      (1 / 2 : ℝ) * ∑ a : Fin d₁, ∑ b : Fin d₁, S i a b * (δ a * δ b)) 2
      (multivariateGaussian 0 P) :=
    MemLp.const_mul (memLp_finsetSum_aux Finset.univ fun a _ ↦
      memLp_finsetSum_aux Finset.univ fun b _ ↦ (memLp_coord_mul P a b).const_mul (S i a b)) _
  exact ((memLp_const (g₀ i)).add hlin).add hquad

/-- **Exact Gaussian expectation of the quadratic Taylor approximation** (Eq. 9–10):
if `δ ~ N(0, P)` with `P.PosSemidef` and each Hessian `S i` is symmetric, then
`E[taylorQuadEval g₀ F S δ i] = g₀ i + secondOrderMeanCorr S P i`. -/
theorem integral_taylorQuadEval_multivariateGaussian {d₁ d₂ : ℕ}
    (g₀ : EuclideanSpace ℝ (Fin d₂)) (F : Matrix (Fin d₂) (Fin d₁) ℝ)
    {S : Fin d₂ → Matrix (Fin d₁) (Fin d₁) ℝ} (hS : ∀ i, (S i).IsSymm)
    {P : Matrix (Fin d₁) (Fin d₁) ℝ} (hP : P.PosSemidef) (i : Fin d₂) :
    (∫ δ : EuclideanSpace ℝ (Fin d₁), taylorQuadEval g₀ F S δ i ∂multivariateGaussian 0 P) =
      g₀ i + secondOrderMeanCorr S P i := by
  have hlin : Integrable (fun δ : EuclideanSpace ℝ (Fin d₁) ↦ ∑ a : Fin d₁, F i a * δ a)
      (multivariateGaussian 0 P) :=
    integrable_finsetSum _ fun a _ ↦ (integrable_coord P a).const_mul (F i a)
  have hquad : Integrable (fun δ : EuclideanSpace ℝ (Fin d₁) ↦
      (1 / 2 : ℝ) * ∑ a : Fin d₁, ∑ b : Fin d₁, S i a b * (δ a * δ b))
      (multivariateGaussian 0 P) := by
    refine Integrable.const_mul ?_ _
    refine integrable_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ ?_
    exact (integrable_coord_mul P a b).const_mul (S i a b)
  simp only [taylorQuadEval_apply, secondOrderMeanCorr_apply]
  rw [integral_add
      (f := fun δ : EuclideanSpace ℝ (Fin d₁) ↦ g₀ i + ∑ a : Fin d₁, F i a * δ a)
      (g := fun δ : EuclideanSpace ℝ (Fin d₁) ↦
        (1 / 2 : ℝ) * ∑ a : Fin d₁, ∑ b : Fin d₁, S i a b * (δ a * δ b))
      ((integrable_const (g₀ i)).add hlin) hquad,
    integral_add
      (f := fun _ : EuclideanSpace ℝ (Fin d₁) ↦ g₀ i)
      (g := fun δ : EuclideanSpace ℝ (Fin d₁) ↦ ∑ a : Fin d₁, F i a * δ a)
      (integrable_const (g₀ i)) hlin,
    integral_const, probReal_univ, one_smul]
  have hlin0 : (∫ δ : EuclideanSpace ℝ (Fin d₁), ∑ a : Fin d₁, F i a * δ a
      ∂multivariateGaussian 0 P) = 0 := by
    rw [integral_finsetSum _ fun a _ ↦ (integrable_coord P a).const_mul (F i a)]
    simp_rw [integral_const_mul, integral_coord_zero]
    simp
  rw [hlin0, add_zero, integral_const_mul, integral_quad_multivariateGaussian_zero (hS i) hP]

/-- **Exact Gaussian covariance of the quadratic Taylor approximation** (Eq. 9–10):
if `δ ~ N(0, P)` with `P.PosSemidef` and each Hessian `S i` is symmetric, then
`cov[T(δ)_i, T(δ)_j] = secondOrderCov F S P i j`. -/
theorem cov_taylorQuadEval_multivariateGaussian {d₁ d₂ : ℕ}
    (g₀ : EuclideanSpace ℝ (Fin d₂)) (F : Matrix (Fin d₂) (Fin d₁) ℝ)
    {S : Fin d₂ → Matrix (Fin d₁) (Fin d₁) ℝ} (hS : ∀ i, (S i).IsSymm)
    {P : Matrix (Fin d₁) (Fin d₁) ℝ} (hP : P.PosSemidef) (i j : Fin d₂) :
    cov[fun δ : EuclideanSpace ℝ (Fin d₁) ↦ taylorQuadEval g₀ F S δ i,
        fun δ : EuclideanSpace ℝ (Fin d₁) ↦ taylorQuadEval g₀ F S δ j;
        multivariateGaussian 0 P] =
      secondOrderCov F S P i j := by
  have hPsymm : P.IsSymm := Matrix.isHermitian_iff_isSymm.mp hP.isHermitian
  have hi2 := memLp_taylorQuadEval_coord g₀ F S P i
  have hj2 := memLp_taylorQuadEval_coord g₀ F S P j
  rw [covariance_eq_sub hi2 hj2]
  have hmi : (multivariateGaussian 0 P)[fun δ ↦ taylorQuadEval g₀ F S δ i] =
      g₀ i + secondOrderMeanCorr S P i :=
    integral_taylorQuadEval_multivariateGaussian g₀ F hS hP i
  have hmj : (multivariateGaussian 0 P)[fun δ ↦ taylorQuadEval g₀ F S δ j] =
      g₀ j + secondOrderMeanCorr S P j :=
    integral_taylorQuadEval_multivariateGaussian g₀ F hS hP j
  rw [hmi, hmj]
  let L : Fin d₂ → EuclideanSpace ℝ (Fin d₁) → ℝ := fun k δ ↦ ∑ a : Fin d₁, F k a * δ a
  let Q : Fin d₂ → EuclideanSpace ℝ (Fin d₁) → ℝ := fun k δ ↦
    (1 / 2 : ℝ) * ∑ a : Fin d₁, ∑ b : Fin d₁, S k a b * (δ a * δ b)
  let c : Fin d₂ → ℝ := fun k ↦ (1 / 2 : ℝ) * Matrix.trace (S k * P)
  have hLL_expand : ∀ δ : EuclideanSpace ℝ (Fin d₁),
      L i δ * L j δ = ∑ b : Fin d₁, ∑ a : Fin d₁, (F i a * F j b) * (δ a * δ b) := by
    intro δ
    simp only [L, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    ring
  have hLL_int : Integrable (fun δ : EuclideanSpace ℝ (Fin d₁) ↦ L i δ * L j δ)
      (multivariateGaussian 0 P) := by
    simp_rw [hLL_expand]
    exact integrable_finsetSum _ fun b _ ↦ integrable_finsetSum _ fun a _ ↦
      (integrable_coord_mul P a b).const_mul _
  have hLQ_expand : ∀ (k₁ k₂ : Fin d₂) (δ : EuclideanSpace ℝ (Fin d₁)),
      L k₁ δ * Q k₂ δ = ∑ a : Fin d₁, ∑ b : Fin d₁, ∑ e : Fin d₁,
        ((1 / 2 : ℝ) * F k₁ e * S k₂ a b) * (δ e * δ a * δ b) := by
    intro k₁ k₂ δ
    simp only [L, Q, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun e _ ↦ ?_
    ring
  have hLQ_int : ∀ k₁ k₂,
      Integrable (fun δ : EuclideanSpace ℝ (Fin d₁) ↦ L k₁ δ * Q k₂ δ)
        (multivariateGaussian 0 P) := by
    intro k₁ k₂
    simp_rw [hLQ_expand k₁ k₂]
    exact integrable_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦
      integrable_finsetSum _ fun e _ ↦ (integrable_coord_mul_three P e a b).const_mul _
  have hQQ_int : Integrable (fun δ : EuclideanSpace ℝ (Fin d₁) ↦ Q i δ * Q j δ)
      (multivariateGaussian 0 P) := by
    have hQi : MemLp (Q i) 2 (multivariateGaussian 0 P) :=
      MemLp.const_mul (memLp_finsetSum_aux Finset.univ fun a _ ↦
        memLp_finsetSum_aux Finset.univ fun b _ ↦ (memLp_coord_mul P a b).const_mul _) _
    have hQj : MemLp (Q j) 2 (multivariateGaussian 0 P) :=
      MemLp.const_mul (memLp_finsetSum_aux Finset.univ fun a _ ↦
        memLp_finsetSum_aux Finset.univ fun b _ ↦ (memLp_coord_mul P a b).const_mul _) _
    exact hQi.integrable_mul hQj
  have hL_int : ∀ k, Integrable (L k) (multivariateGaussian 0 P) := fun k ↦
    integrable_finsetSum _ fun a _ ↦ (integrable_coord P a).const_mul (F k a)
  have hQ_int : ∀ k, Integrable (Q k) (multivariateGaussian 0 P) := fun k ↦
    Integrable.const_mul (integrable_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦
      (integrable_coord_mul P a b).const_mul (S k a b)) _
  have hL_mean : ∀ k, (∫ δ, L k δ ∂multivariateGaussian 0 P) = 0 := fun k ↦ by
    simp only [L]
    rw [integral_finsetSum _ fun a _ ↦ (integrable_coord P a).const_mul (F k a)]
    simp_rw [integral_const_mul, integral_coord_zero]
    simp
  have hQ_mean : ∀ k, (∫ δ, Q k δ ∂multivariateGaussian 0 P) = c k := fun k ↦ by
    simp only [Q, c, integral_const_mul]
    rw [integral_quad_multivariateGaussian_zero (hS k) hP]
  have hLQ_zero : ∀ k₁ k₂, (∫ δ, L k₁ δ * Q k₂ δ ∂multivariateGaussian 0 P) = 0 := by
    intro k₁ k₂
    simp_rw [hLQ_expand k₁ k₂]
    rw [integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦
      integrable_finsetSum _ fun e _ ↦ (integrable_coord_mul_three P e a b).const_mul _]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    rw [integral_finsetSum _ fun b _ ↦ integrable_finsetSum _ fun e _ ↦
      (integrable_coord_mul_three P e a b).const_mul _]
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    rw [integral_finsetSum _ fun e _ ↦ (integrable_coord_mul_three P e a b).const_mul _]
    refine Finset.sum_eq_zero fun e _ ↦ ?_
    rw [integral_const_mul, integral_coord_mul_three_eq_zero, mul_zero]
  have hLL_val : (∫ δ, L i δ * L j δ ∂multivariateGaussian 0 P) = (F * P * Fᵀ) i j := by
    simp_rw [hLL_expand]
    rw [integral_finsetSum _ fun b _ ↦ integrable_finsetSum _ fun a _ ↦
      (integrable_coord_mul P a b).const_mul _]
    simp_rw [integral_finsetSum _ fun a _ ↦ (integrable_coord_mul P a _).const_mul _,
      integral_const_mul, integral_coord_mul_eq hP]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    ring
  have hQQ_val : (∫ δ, Q i δ * Q j δ ∂multivariateGaussian 0 P) =
      c i * c j + (1 / 2 : ℝ) * Matrix.trace (S i * P * S j * P) := by
    have h4_int : ∀ a b e f : Fin d₁,
        Integrable (fun δ : EuclideanSpace ℝ (Fin d₁) ↦
          ((1 / 4 : ℝ) * S i e f * S j a b) * (δ e * δ f * δ a * δ b))
          (multivariateGaussian 0 P) := by
      intro a b e f
      have hmul4 : Integrable (fun δ : EuclideanSpace ℝ (Fin d₁) ↦ δ e * δ f * δ a * δ b)
          (multivariateGaussian 0 P) := by
        simpa only [Pi.mul_def, mul_assoc] using
          (memLp_coord_mul P e f).integrable_mul (memLp_coord_mul P a b)
      exact hmul4.const_mul _
    have hp : (fun δ : EuclideanSpace ℝ (Fin d₁) ↦ Q i δ * Q j δ) =
        fun δ ↦ ∑ a : Fin d₁, ∑ b : Fin d₁, ∑ e : Fin d₁, ∑ f : Fin d₁,
          ((1 / 4 : ℝ) * S i e f * S j a b) * (δ e * δ f * δ a * δ b) := by
      ext δ
      simp only [Q, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
        Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun f _ ↦ ?_
      ring
    rw [hp, integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦
      integrable_finsetSum _ fun e _ ↦ integrable_finsetSum _ fun f _ ↦ h4_int a b e f]
    simp_rw [integral_finsetSum _ fun b _ ↦ integrable_finsetSum _ fun e _ ↦
      integrable_finsetSum _ fun f _ ↦ h4_int _ b e f]
    simp_rw [integral_finsetSum _ fun e _ ↦ integrable_finsetSum _ fun f _ ↦ h4_int _ _ e f]
    simp_rw [integral_finsetSum _ fun f _ ↦ h4_int _ _ _ f]
    simp_rw [integral_const_mul,
      TauCeti.Probability.integral_mul_mul_mul_multivariateGaussian hP]
    have hreorder : (∑ a : Fin d₁, ∑ b : Fin d₁, ∑ e : Fin d₁, ∑ f : Fin d₁,
        (1 / 4 : ℝ) * S i e f * S j a b * (P e f * P a b + P e a * P f b + P e b * P f a)) =
        ∑ e : Fin d₁, ∑ f : Fin d₁, ∑ a : Fin d₁, ∑ b : Fin d₁,
          (1 / 4 : ℝ) * S i e f * S j a b * (P e f * P a b + P e a * P f b + P e b * P f a) := by
      calc
        (∑ a : Fin d₁, ∑ b : Fin d₁, ∑ e : Fin d₁, ∑ f : Fin d₁,
            (1 / 4 : ℝ) * S i e f * S j a b * (P e f * P a b + P e a * P f b + P e b * P f a))
            = ∑ a : Fin d₁, ∑ e : Fin d₁, ∑ b : Fin d₁, ∑ f : Fin d₁,
                (1 / 4 : ℝ) * S i e f * S j a b *
                  (P e f * P a b + P e a * P f b + P e b * P f a) := by
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              rw [Finset.sum_comm]
        _ = ∑ e : Fin d₁, ∑ a : Fin d₁, ∑ b : Fin d₁, ∑ f : Fin d₁,
              (1 / 4 : ℝ) * S i e f * S j a b *
                (P e f * P a b + P e a * P f b + P e b * P f a) := by
              rw [Finset.sum_comm]
        _ = ∑ e : Fin d₁, ∑ a : Fin d₁, ∑ f : Fin d₁, ∑ b : Fin d₁,
              (1 / 4 : ℝ) * S i e f * S j a b *
                (P e f * P a b + P e a * P f b + P e b * P f a) := by
              refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
              rw [Finset.sum_comm]
        _ = ∑ e : Fin d₁, ∑ f : Fin d₁, ∑ a : Fin d₁, ∑ b : Fin d₁,
              (1 / 4 : ℝ) * S i e f * S j a b *
                (P e f * P a b + P e a * P f b + P e b * P f a) := by
              refine Finset.sum_congr rfl fun e _ ↦ ?_
              rw [Finset.sum_comm]
    have hsplit : (∑ e : Fin d₁, ∑ f : Fin d₁, ∑ a : Fin d₁, ∑ b : Fin d₁,
        (1 / 4 : ℝ) * S i e f * S j a b * (P e f * P a b + P e a * P f b + P e b * P f a)) =
        (∑ e : Fin d₁, ∑ f : Fin d₁, ∑ a : Fin d₁, ∑ b : Fin d₁,
          (1 / 4 : ℝ) * S i e f * S j a b * (P e f * P a b)) +
        (∑ e : Fin d₁, ∑ f : Fin d₁, ∑ a : Fin d₁, ∑ b : Fin d₁,
          (1 / 4 : ℝ) * S i e f * S j a b * (P e a * P f b)) +
        (∑ e : Fin d₁, ∑ f : Fin d₁, ∑ a : Fin d₁, ∑ b : Fin d₁,
          (1 / 4 : ℝ) * S i e f * S j a b * (P e b * P f a)) := by
      simp only [mul_add, Finset.sum_add_distrib]
    rw [hreorder, hsplit, quad_sum_pairing1 (hS i) (hS j), quad_sum_pairing2 (hS i) hPsymm,
      quad_sum_pairing3 (hS i) (hS j) hPsymm]
    dsimp [c]
    ring
  have hQL_int : Integrable (fun δ : EuclideanSpace ℝ (Fin d₁) ↦ Q i δ * L j δ)
      (multivariateGaussian 0 P) := by
    have : (fun δ : EuclideanSpace ℝ (Fin d₁) ↦ Q i δ * L j δ) = fun δ ↦ L j δ * Q i δ :=
      funext fun δ ↦ mul_comm _ _
    rw [this]
    exact hLQ_int j i
  have hQL_zero : (∫ δ, Q i δ * L j δ ∂multivariateGaussian 0 P) = 0 := by
    have : (fun δ : EuclideanSpace ℝ (Fin d₁) ↦ Q i δ * L j δ) = fun δ ↦ L j δ * Q i δ :=
      funext fun δ ↦ mul_comm _ _
    rw [this, hLQ_zero]
  have hintA : Integrable (fun δ ↦ g₀ i * g₀ j + g₀ i * L j δ + g₀ i * Q j δ + L i δ * g₀ j)
      (multivariateGaussian 0 P) :=
    (((integrable_const _).add ((hL_int j).const_mul _)).add
      ((hQ_int j).const_mul _)).add ((hL_int i).mul_const _)
  have hintB : Integrable (fun δ ↦ L i δ * L j δ + L i δ * Q j δ + Q i δ * g₀ j + Q i δ * L j δ)
      (multivariateGaussian 0 P) :=
    ((hLL_int.add (hLQ_int i j)).add ((hQ_int i).mul_const _)).add hQL_int
  have hexpand : (multivariateGaussian 0 P)[(fun δ ↦ taylorQuadEval g₀ F S δ i) *
      (fun δ ↦ taylorQuadEval g₀ F S δ j)] =
      ∫ δ, ((g₀ i * g₀ j + g₀ i * L j δ + g₀ i * Q j δ + L i δ * g₀ j) +
        (L i δ * L j δ + L i δ * Q j δ + Q i δ * g₀ j + Q i δ * L j δ)) +
        Q i δ * Q j δ ∂multivariateGaussian 0 P := by
    refine integral_congr_ae (ae_of_all _ fun δ ↦ ?_)
    simp only [Pi.mul_apply, taylorQuadEval_apply, L, Q]
    ring
  rw [hexpand,
    integral_add
      (f := fun δ ↦ (g₀ i * g₀ j + g₀ i * L j δ + g₀ i * Q j δ + L i δ * g₀ j) +
        (L i δ * L j δ + L i δ * Q j δ + Q i δ * g₀ j + Q i δ * L j δ))
      (g := fun δ ↦ Q i δ * Q j δ)
      (hintA.add hintB) hQQ_int,
    integral_add
      (f := fun δ ↦ g₀ i * g₀ j + g₀ i * L j δ + g₀ i * Q j δ + L i δ * g₀ j)
      (g := fun δ ↦ L i δ * L j δ + L i δ * Q j δ + Q i δ * g₀ j + Q i δ * L j δ)
      hintA hintB,
    integral_add
      (f := fun δ ↦ g₀ i * g₀ j + g₀ i * L j δ + g₀ i * Q j δ)
      (g := fun δ ↦ L i δ * g₀ j)
      (((integrable_const _).add ((hL_int j).const_mul _)).add
        ((hQ_int j).const_mul _)) ((hL_int i).mul_const _),
    integral_add
      (f := fun δ ↦ g₀ i * g₀ j + g₀ i * L j δ)
      (g := fun δ ↦ g₀ i * Q j δ)
      ((integrable_const _).add ((hL_int j).const_mul _)) ((hQ_int j).const_mul _),
    integral_add
      (f := fun _ ↦ g₀ i * g₀ j)
      (g := fun δ ↦ g₀ i * L j δ)
      (integrable_const _) ((hL_int j).const_mul _),
    integral_add
      (f := fun δ ↦ L i δ * L j δ + L i δ * Q j δ + Q i δ * g₀ j)
      (g := fun δ ↦ Q i δ * L j δ)
      ((hLL_int.add (hLQ_int i j)).add ((hQ_int i).mul_const _)) hQL_int,
    integral_add
      (f := fun δ ↦ L i δ * L j δ + L i δ * Q j δ)
      (g := fun δ ↦ Q i δ * g₀ j)
      (hLL_int.add (hLQ_int i j)) ((hQ_int i).mul_const _),
    integral_add
      (f := fun δ ↦ L i δ * L j δ)
      (g := fun δ ↦ L i δ * Q j δ)
      hLL_int (hLQ_int i j)]
  rw [integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul,
    integral_mul_const (g₀ j) (L i), integral_mul_const (g₀ j) (Q i), hLL_val, hLQ_zero,
    hQL_zero, hQQ_val]
  simp only [hL_mean, hQ_mean, secondOrderCov_apply, secondOrderMeanCorr_apply]
  dsimp [c]
  ring

end TaylorGaussianExpectation

end Papers.arxiv_1005_5348
