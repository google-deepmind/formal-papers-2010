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

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Papers.arxiv_1005_5348.GaussianMoments
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Univariate Nonlinear Benchmark Dynamical Model (Section 6)

This module formalizes the univariate nonlinear state-space benchmark model studied in Section 6
(Eq. 27) of Lei–Del Moral–Baehr (`arXiv:1005.5348v1`), originally introduced by Kotecha and
Djurić (2003) as a standard strongly nonlinear, bimodal filtering benchmark:

1. **Benchmark dynamics (Eq. 27)**:
   $$x_k = 0.5 x_{k-1} + \frac{25 x_{k-1}}{1 + x_{k-1}^2} + 8 \cos[1.2(k-1)] + w_k, \qquad
   y_k = \frac{x_k^2}{20} + v_k,$$
   with $w_k \sim \mathcal{N}(0, \sigma_w^2)$, $v_k \sim \mathcal{N}(0, \sigma_v^2)$, and default
   simulation parameters $\sigma_w^2 = 1$, $\sigma_v^2 = 5$, and Gaussian prior
   $p(x_0) \sim 20 \times \mathcal{N}(0, 1)$. We formalize both the variance-20 prior
   `standardBenchmarkDynamics` ($P_0 = 20$) and the amplitude-scaled prior
   `standardBenchmarkDynamicsScaled` ($P_0 = 20^2 = 400$).
2. **Smoothness and exact first/second derivatives**: Smoothness ($C^\infty$) and closed-form
   first and second derivatives of `benchmarkTransition` and `benchmarkMeasurement`, together with
   their realizations as $1 \times 1$ `jacobianMatrix` and `coordHessianMatrix` operators.
3. **Closed-form second-order AGF moments and positivity**: Exact one-dimensional formulas
   $$\breve{h}(\hat{x}, \hat{P}) = \frac{\hat{x}^2 + \hat{P}}{20}, \qquad
   \breve{R}(\hat{x}, \hat{P}) = \frac{\hat{x}^2 \hat{P} + \hat{P}^2 / 2}{100} + \sigma_v^2,$$
   and positive definiteness of the resulting $1 \times 1$ second-order AGF covariance matrix.
4. **Measurement bimodality**: Reflection symmetry $h(-x) = h(x)$ with $-x \neq x$ for all
   $x \neq 0$, explaining the bimodal observation likelihood noted in Section 6.

## Main declarations

- `Papers.arxiv_1005_5348.benchmarkTransition`: Univariate state transition map in Eq. (27).
- `Papers.arxiv_1005_5348.benchmarkMeasurement`: Quadratic measurement map $h(x) = x^2 / 20$.
- `Papers.arxiv_1005_5348.benchmarkStep`, `Papers.arxiv_1005_5348.benchmarkDynamics`:
  Instantiations of `NonlinearStep 1 1` and `NonlinearDynamics 1 1` for Eq. (27).
- `Papers.arxiv_1005_5348.standardBenchmarkDynamics`,
  `Papers.arxiv_1005_5348.standardBenchmarkDynamicsScaled`: Standard parameterizations
  ($\sigma_w^2 = 1, \sigma_v^2 = 5$, $P_0 = 20$ and $P_0 = 400$).
- `Papers.arxiv_1005_5348.deriv_benchmarkTransition`,
  `Papers.arxiv_1005_5348.secondDeriv_benchmarkTransition`,
  `Papers.arxiv_1005_5348.deriv_benchmarkMeasurement`,
  `Papers.arxiv_1005_5348.secondDeriv_benchmarkMeasurement`: Closed-form first and second
  derivatives.
- `Papers.arxiv_1005_5348.agfSecondOrderMean_benchmarkMeasurement`,
  `Papers.arxiv_1005_5348.agfSecondOrderCov_benchmarkMeasurement`: Closed-form 1D second-order
  AGF mean and covariance for the measurement model.
- `Papers.arxiv_1005_5348.posDef_agfSecondOrderCov_benchmarkMeasurement`: Positive definiteness
  of the 1D second-order AGF measurement covariance.
- `Papers.arxiv_1005_5348.benchmarkMeasurement_neg`,
  `Papers.arxiv_1005_5348.benchmarkMeasurement_bimodal`: Reflection symmetry and bimodality
  of `benchmarkMeasurement`.

## Source correspondence

- `errorofpcrlb-minglei.tex`:
  - Eq. (27): `benchmarkTransition`, `benchmarkMeasurement`, `benchmarkStep`,
    `benchmarkDynamics`, `standardBenchmarkDynamics`, `standardBenchmarkDynamicsScaled`.
  - Section 6 prose: `benchmarkMeasurement_neg`, `benchmarkMeasurement_bimodal`.
-/

public section

namespace Papers.arxiv_1005_5348

open scoped Matrix

section Model

/-- State transition map $f_k(x) = 0.5 x + \frac{25 x}{1 + x^2} + 8 \cos(1.2 k)$ at step index
`k : ℕ` (corresponding to $k - 1$ in 1-based indexing) from Eq. (27). -/
@[expose] noncomputable def benchmarkTransition (k : ℕ) (x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * x + 25 * x / (1 + x ^ 2) + 8 * Real.cos ((6 / 5 : ℝ) * (k : ℝ))

/-- Unfolding lemma for `benchmarkTransition`. -/
theorem benchmarkTransition_def (k : ℕ) (x : ℝ) :
    benchmarkTransition k x =
      (1 / 2 : ℝ) * x + 25 * x / (1 + x ^ 2) + 8 * Real.cos ((6 / 5 : ℝ) * (k : ℝ)) := rfl

/-- Measurement map $h(x) = x^2 / 20$ from Eq. (27). -/
@[expose] noncomputable def benchmarkMeasurement (x : ℝ) : ℝ :=
  x ^ 2 / 20

/-- Unfolding lemma for `benchmarkMeasurement`. -/
theorem benchmarkMeasurement_def (x : ℝ) :
    benchmarkMeasurement x = x ^ 2 / 20 := rfl

/-- Any $1 \times 1$ real matrix with strictly positive entry $c > 0$ is positive definite. -/
theorem posDef_fin1_of_pos {c : ℝ} (hc : 0 < c) :
    (Matrix.of fun _ _ : Fin 1 ↦ c).PosDef := by
  refine ⟨?_, ?_⟩
  · ext i j
    simp [Matrix.conjTranspose_apply]
  · intro x hx
    have hx0 : x 0 ≠ 0 := by
      intro h0
      exact hx (Finsupp.ext (fun i ↦ by fin_cases i; exact h0))
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    simp only [Fin.sum_univ_one]
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    simp only [Fin.sum_univ_one, Matrix.of_apply, star_trivial]
    have hsq : 0 < x 0 * x 0 := mul_self_pos.mpr hx0
    calc
      0 < c * (x 0 * x 0) := mul_pos hc hsq
      _ = x 0 * c * x 0 := by ring

/-- One-step nonlinear state-space model for Eq. (27) with process noise variance `σwSq > 0`
and measurement noise variance `σvSq > 0`. -/
@[expose] noncomputable def benchmarkStep (σwSq σvSq : ℝ) (hσw : 0 < σwSq) (hσv : 0 < σvSq)
    (k : ℕ) : NonlinearStep 1 1 where
  f x := WithLp.toLp 2 fun _ : Fin 1 ↦ benchmarkTransition k (x 0)
  h x := WithLp.toLp 2 fun _ : Fin 1 ↦ benchmarkMeasurement (x 0)
  Q := Matrix.of fun _ _ : Fin 1 ↦ σwSq
  R := Matrix.of fun _ _ : Fin 1 ↦ σvSq
  hQ := posDef_fin1_of_pos hσw
  hR := posDef_fin1_of_pos hσv

@[simp]
theorem benchmarkStep_f (σwSq σvSq : ℝ) (hσw : 0 < σwSq) (hσv : 0 < σvSq) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin 1)) :
    (benchmarkStep σwSq σvSq hσw hσv k).f x =
      WithLp.toLp 2 fun _ : Fin 1 ↦ benchmarkTransition k (x 0) := rfl

@[simp]
theorem benchmarkStep_h (σwSq σvSq : ℝ) (hσw : 0 < σwSq) (hσv : 0 < σvSq) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin 1)) :
    (benchmarkStep σwSq σvSq hσw hσv k).h x =
      WithLp.toLp 2 fun _ : Fin 1 ↦ benchmarkMeasurement (x 0) := rfl

@[simp]
theorem benchmarkStep_Q (σwSq σvSq : ℝ) (hσw : 0 < σwSq) (hσv : 0 < σvSq) (k : ℕ) :
    (benchmarkStep σwSq σvSq hσw hσv k).Q = Matrix.of fun _ _ : Fin 1 ↦ σwSq := rfl

@[simp]
theorem benchmarkStep_R (σwSq σvSq : ℝ) (hσw : 0 < σwSq) (hσv : 0 < σvSq) (k : ℕ) :
    (benchmarkStep σwSq σvSq hσw hσv k).R = Matrix.of fun _ _ : Fin 1 ↦ σvSq := rfl

/-- Discrete-time nonlinear dynamical system for Eq. (27) with process noise variance `σwSq > 0`,
measurement noise variance `σvSq > 0`, and initial Gaussian prior $\mathcal{N}(0, P_0)$ with
$P_0 > 0$. -/
@[expose] noncomputable def benchmarkDynamics (σwSq σvSq P0 : ℝ) (hσw : 0 < σwSq) (hσv : 0 < σvSq)
    (hP0 : 0 < P0) : NonlinearDynamics 1 1 where
  step := benchmarkStep σwSq σvSq hσw hσv
  xBar0 := 0
  P0 := Matrix.of fun _ _ : Fin 1 ↦ P0
  hP0 := posDef_fin1_of_pos hP0

@[simp]
theorem benchmarkDynamics_step (σwSq σvSq P0 : ℝ) (hσw : 0 < σwSq) (hσv : 0 < σvSq)
    (hP0 : 0 < P0) :
    (benchmarkDynamics σwSq σvSq P0 hσw hσv hP0).step =
      benchmarkStep σwSq σvSq hσw hσv := rfl

@[simp]
theorem benchmarkDynamics_xBar0 (σwSq σvSq P0 : ℝ) (hσw : 0 < σwSq) (hσv : 0 < σvSq)
    (hP0 : 0 < P0) :
    (benchmarkDynamics σwSq σvSq P0 hσw hσv hP0).xBar0 = 0 := rfl

@[simp]
theorem benchmarkDynamics_P0 (σwSq σvSq P0 : ℝ) (hσw : 0 < σwSq) (hσv : 0 < σvSq)
    (hP0 : 0 < P0) :
    (benchmarkDynamics σwSq σvSq P0 hσw hσv hP0).P0 =
      Matrix.of fun _ _ : Fin 1 ↦ P0 := rfl

/-- Standard benchmark dynamical system with $\sigma_w^2 = 1$, $\sigma_v^2 = 5$, and initial
prior variance $P_0 = 20$. -/
@[expose] noncomputable def standardBenchmarkDynamics : NonlinearDynamics 1 1 :=
  benchmarkDynamics 1 5 20 (by norm_num) (by norm_num) (by norm_num)

/-- Unfolding lemma for `standardBenchmarkDynamics`. -/
theorem standardBenchmarkDynamics_def :
    standardBenchmarkDynamics =
      benchmarkDynamics 1 5 20 (by norm_num) (by norm_num) (by norm_num) := rfl

/-- Standard benchmark dynamical system with $\sigma_w^2 = 1$, $\sigma_v^2 = 5$, and
amplitude-scaled initial prior variance $P_0 = 20^2 = 400$ (for $x_0 = 20 z$ with
$z \sim \mathcal{N}(0, 1)$). -/
@[expose] noncomputable def standardBenchmarkDynamicsScaled : NonlinearDynamics 1 1 :=
  benchmarkDynamics 1 5 400 (by norm_num) (by norm_num) (by norm_num)

/-- Unfolding lemma for `standardBenchmarkDynamicsScaled`. -/
theorem standardBenchmarkDynamicsScaled_def :
    standardBenchmarkDynamicsScaled =
      benchmarkDynamics 1 5 400 (by norm_num) (by norm_num) (by norm_num) := rfl

end Model

section Derivatives

private lemma one_add_sq_ne_zero (x : ℝ) : 1 + x ^ 2 ≠ 0 := by
  nlinarith [sq_nonneg x]

/-- The state transition map `benchmarkTransition k` is smooth ($C^\infty$) on $\mathbb{R}$. -/
theorem contDiff_benchmarkTransition (k : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (benchmarkTransition k) := by
  unfold benchmarkTransition
  refine ((contDiff_const.mul contDiff_id).add ?_).add contDiff_const
  exact (contDiff_const.mul contDiff_id).div
    (contDiff_const.add (contDiff_id.pow 2)) one_add_sq_ne_zero

/-- The measurement map `benchmarkMeasurement` is smooth ($C^\infty$) on $\mathbb{R}$. -/
theorem contDiff_benchmarkMeasurement :
    ContDiff ℝ (⊤ : ℕ∞) benchmarkMeasurement := by
  unfold benchmarkMeasurement
  exact (contDiff_id.pow 2).div_const 20

private lemma hasDerivAt_benchmarkTransition (k : ℕ) (x : ℝ) :
    HasDerivAt (benchmarkTransition k)
      (1 / 2 + 25 * (1 - x ^ 2) / (1 + x ^ 2) ^ 2) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ (1 / 2 : ℝ) * y) ((1 / 2 : ℝ) * 1) x :=
    (hasDerivAt_id x).const_mul (1 / 2 : ℝ)
  have hnum : HasDerivAt (fun y : ℝ ↦ (25 : ℝ) * y) ((25 : ℝ) * 1) x :=
    (hasDerivAt_id x).const_mul (25 : ℝ)
  have hsq : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x ^ (2 - 1)) x :=
    hasDerivAt_pow 2 x
  have hden : HasDerivAt (fun y : ℝ ↦ 1 + y ^ 2) (2 * x ^ (2 - 1)) x :=
    hsq.const_add (1 : ℝ)
  have hquot := hnum.div hden (one_add_sq_ne_zero x)
  have hsum := (h1.add hquot).add_const (8 * Real.cos ((6 / 5 : ℝ) * (k : ℝ)))
  have hne : 1 + x ^ 2 ≠ 0 := one_add_sq_ne_zero x
  convert hsum using 1
  · ext y
    simp [benchmarkTransition]
  · norm_num
    field_simp [hne]
    ring

/-- Exact first derivative of `benchmarkTransition k`:
$$f_k'(x) = \frac{1}{2} + \frac{25(1 - x^2)}{(1 + x^2)^2}.$$ -/
theorem deriv_benchmarkTransition (k : ℕ) (x : ℝ) :
    deriv (benchmarkTransition k) x =
      1 / 2 + 25 * (1 - x ^ 2) / (1 + x ^ 2) ^ 2 :=
  (hasDerivAt_benchmarkTransition k x).deriv

/-- Exact second derivative of `benchmarkTransition k`:
$$f_k''(x) = \frac{50 x (x^2 - 3)}{(1 + x^2)^3}.$$ -/
theorem secondDeriv_benchmarkTransition (k : ℕ) (x : ℝ) :
    deriv (deriv (benchmarkTransition k)) x =
      50 * x * (x ^ 2 - 3) / (1 + x ^ 2) ^ 3 := by
  have hfn : deriv (benchmarkTransition k) =
      fun y : ℝ ↦ 1 / 2 + 25 * (1 - y ^ 2) / (1 + y ^ 2) ^ 2 :=
    funext (deriv_benchmarkTransition k)
  rw [hfn]
  have hsq : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x ^ (2 - 1)) x := hasDerivAt_pow 2 x
  have hnum : HasDerivAt (fun y : ℝ ↦ 25 * (1 - y ^ 2)) (25 * -(2 * x ^ (2 - 1))) x :=
    (hsq.const_sub 1).const_mul 25
  have hbase : HasDerivAt (fun y : ℝ ↦ 1 + y ^ 2) (2 * x ^ (2 - 1)) x :=
    hsq.const_add 1
  have hden : HasDerivAt (fun y : ℝ ↦ (1 + y ^ 2) ^ 2)
      (2 * (1 + x ^ 2) ^ (2 - 1) * (2 * x ^ (2 - 1))) x :=
    hbase.pow 2
  have hne : (1 + x ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 (one_add_sq_ne_zero x)
  have hquot := (hnum.div hden hne).const_add (1 / 2 : ℝ)
  have hder : deriv (fun y : ℝ ↦ 1 / 2 + 25 * (1 - y ^ 2) / (1 + y ^ 2) ^ 2) x =
      (25 * -(2 * x ^ (2 - 1)) * (1 + x ^ 2) ^ 2 -
        25 * (1 - x ^ 2) * (2 * (1 + x ^ 2) ^ (2 - 1) * (2 * x ^ (2 - 1)))) /
        ((1 + x ^ 2) ^ 2) ^ 2 :=
    hquot.deriv
  rw [hder]
  have hne1 : 1 + x ^ 2 ≠ 0 := one_add_sq_ne_zero x
  norm_num
  field_simp [hne1]
  ring

private lemma hasDerivAt_benchmarkMeasurement (x : ℝ) :
    HasDerivAt benchmarkMeasurement (x / 10) x := by
  have hsq : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x ^ (2 - 1)) x := hasDerivAt_pow 2 x
  have hdiv := hsq.div_const (20 : ℝ)
  convert hdiv using 1
  · rfl
  · norm_num
    ring

/-- Exact first derivative of `benchmarkMeasurement`: $h'(x) = x / 10$. -/
theorem deriv_benchmarkMeasurement (x : ℝ) :
    deriv benchmarkMeasurement x = x / 10 :=
  (hasDerivAt_benchmarkMeasurement x).deriv

/-- Exact second derivative of `benchmarkMeasurement`: $h''(x) = 1 / 10$. -/
theorem secondDeriv_benchmarkMeasurement (x : ℝ) :
    deriv (deriv benchmarkMeasurement) x = 1 / 10 := by
  have hfn : deriv benchmarkMeasurement = fun y : ℝ ↦ y / 10 :=
    funext deriv_benchmarkMeasurement
  rw [hfn]
  have hid := (hasDerivAt_id x).div_const (10 : ℝ)
  have hder : deriv (fun y : ℝ ↦ y / 10) x = 1 / 10 := hid.deriv
  exact hder

end Derivatives

section MatricesAndAGF

private lemma fderiv_comp_proj0 {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ)
    (x : EuclideanSpace ℝ (Fin 1)) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 1) ↦ φ (y 0)) x =
      (deriv φ (x 0)) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) := by
  let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hcomp : (fun y : EuclideanSpace ℝ (Fin 1) ↦ φ (y 0)) = φ ∘ L := rfl
  rw [hcomp, fderiv_comp x (hφ.differentiableAt) L.differentiableAt, L.fderiv]
  ext v
  simp [L, smul_eq_mul, mul_comm]

private lemma jacobianMatrix_fin1 {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ)
    (x : EuclideanSpace ℝ (Fin 1)) :
    jacobianMatrix
      (fun y : EuclideanSpace ℝ (Fin 1) ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ φ (y 0)) x =
      Matrix.of fun _ _ : Fin 1 ↦ deriv φ (x 0) := by
  ext i j
  fin_cases i; fin_cases j
  simp only [jacobianMatrix_apply, Matrix.of_apply]
  have hfun : (fun y : EuclideanSpace ℝ (Fin 1) ↦
      (WithLp.toLp 2 fun _ : Fin 1 ↦ φ (y 0)) 0) =
      fun y : EuclideanSpace ℝ (Fin 1) ↦ φ (y 0) := rfl
  rw [hfun, fderiv_comp_proj0 hφ x]
  simp

private lemma coordHessianMatrix_fin1 {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ)
    (hφ' : Differentiable ℝ (deriv φ))
    (x : EuclideanSpace ℝ (Fin 1)) (i : Fin 1) :
    coordHessianMatrix
      (fun y : EuclideanSpace ℝ (Fin 1) ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ φ (y 0)) x i =
      Matrix.of fun _ _ : Fin 1 ↦ deriv (deriv φ) (x 0) := by
  fin_cases i
  ext a b
  fin_cases a; fin_cases b
  simp only [coordHessianMatrix_apply, Matrix.of_apply]
  have hfun : (fun y : EuclideanSpace ℝ (Fin 1) ↦
      (WithLp.toLp 2 fun _ : Fin 1 ↦ φ (y 0)) 0) =
      fun y : EuclideanSpace ℝ (Fin 1) ↦ φ (y 0) := rfl
  rw [hfun]
  have hfd : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 1) ↦ φ (y 0)) =
      fun y : EuclideanSpace ℝ (Fin 1) ↦
        (deriv φ (y 0)) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) :=
    funext (fderiv_comp_proj0 hφ)
  rw [hfd]
  let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let S : ℝ →L[ℝ] (EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) :=
    ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin 1)) ℝ L
  have hcomp : (fun y : EuclideanSpace ℝ (Fin 1) ↦ (deriv φ (y 0)) • L) =
      S ∘ (deriv φ ∘ L) := by
    ext y v
    exact mul_comm _ _
  change fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 1) ↦ (deriv φ (y 0)) • L) x
    (basisVec 1 0) (basisVec 1 0) = deriv (deriv φ) (x 0)
  rw [hcomp, fderiv_comp x S.differentiableAt
    ((hφ'.differentiableAt).comp x L.differentiableAt), S.fderiv]
  change ((S ∘SL fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 1) ↦ deriv φ (y 0)) x)
    (basisVec 1 0)) (basisVec 1 0) = deriv (deriv φ) (x 0)
  rw [fderiv_comp_proj0 hφ' x]
  simp [S, L]

/-- $1 \times 1$ Jacobian matrix of the benchmark state transition map at `x`. -/
theorem jacobianMatrix_benchmarkTransition (k : ℕ) (x : EuclideanSpace ℝ (Fin 1)) :
    jacobianMatrix
      (fun y : EuclideanSpace ℝ (Fin 1) ↦
        WithLp.toLp 2 fun _ : Fin 1 ↦ benchmarkTransition k (y 0)) x =
      Matrix.of fun _ _ : Fin 1 ↦ 1 / 2 + 25 * (1 - (x 0) ^ 2) / (1 + (x 0) ^ 2) ^ 2 := by
  have hdiff : Differentiable ℝ (benchmarkTransition k) :=
    (contDiff_benchmarkTransition k).differentiable (by simp)
  rw [jacobianMatrix_fin1 hdiff x]
  ext i j
  fin_cases i; fin_cases j
  simp [deriv_benchmarkTransition]

/-- $1 \times 1$ coordinate Hessian matrix of the benchmark state transition map at `x`. -/
theorem coordHessianMatrix_benchmarkTransition (k : ℕ) (x : EuclideanSpace ℝ (Fin 1))
    (i : Fin 1) :
    coordHessianMatrix
      (fun y : EuclideanSpace ℝ (Fin 1) ↦
        WithLp.toLp 2 fun _ : Fin 1 ↦ benchmarkTransition k (y 0)) x i =
      Matrix.of fun _ _ : Fin 1 ↦ 50 * x 0 * ((x 0) ^ 2 - 3) / (1 + (x 0) ^ 2) ^ 3 := by
  have hdiff : Differentiable ℝ (benchmarkTransition k) :=
    (contDiff_benchmarkTransition k).differentiable (by simp)
  have hdiff' : Differentiable ℝ (deriv (benchmarkTransition k)) := by
    have hcd : ContDiff ℝ ((1 : ℕ∞) + 1) (benchmarkTransition k) :=
      (contDiff_benchmarkTransition k).of_le (by simp)
    exact (hcd.deriv').differentiable (by simp)
  rw [coordHessianMatrix_fin1 hdiff hdiff' x i]
  ext a b
  fin_cases a; fin_cases b
  simp [secondDeriv_benchmarkTransition]

/-- $1 \times 1$ Jacobian matrix of the benchmark measurement map at `x`. -/
theorem jacobianMatrix_benchmarkMeasurement (x : EuclideanSpace ℝ (Fin 1)) :
    jacobianMatrix
      (fun y : EuclideanSpace ℝ (Fin 1) ↦
        WithLp.toLp 2 fun _ : Fin 1 ↦ benchmarkMeasurement (y 0)) x =
      Matrix.of fun _ _ : Fin 1 ↦ x 0 / 10 := by
  have hdiff : Differentiable ℝ benchmarkMeasurement :=
    contDiff_benchmarkMeasurement.differentiable (by simp)
  rw [jacobianMatrix_fin1 hdiff x]
  ext i j
  fin_cases i; fin_cases j
  simp [deriv_benchmarkMeasurement]

/-- $1 \times 1$ coordinate Hessian matrix of the benchmark measurement map at `x`. -/
theorem coordHessianMatrix_benchmarkMeasurement (x : EuclideanSpace ℝ (Fin 1)) (i : Fin 1) :
    coordHessianMatrix
      (fun y : EuclideanSpace ℝ (Fin 1) ↦
        WithLp.toLp 2 fun _ : Fin 1 ↦ benchmarkMeasurement (y 0)) x i =
      Matrix.of fun _ _ : Fin 1 ↦ 1 / 10 := by
  have hdiff : Differentiable ℝ benchmarkMeasurement :=
    contDiff_benchmarkMeasurement.differentiable (by simp)
  have hdiff' : Differentiable ℝ (deriv benchmarkMeasurement) := by
    have hcd : ContDiff ℝ ((1 : ℕ∞) + 1) benchmarkMeasurement :=
      contDiff_benchmarkMeasurement.of_le (by simp)
    exact (hcd.deriv').differentiable (by simp)
  rw [coordHessianMatrix_fin1 hdiff hdiff' x i]
  ext a b
  fin_cases a; fin_cases b
  simp [secondDeriv_benchmarkMeasurement]

/-- Exact closed-form 1D second-order AGF predicted measurement mean:
$$\breve{z}(\hat{x}, \hat{P}) = h(\hat{x}) + \frac{1}{2} h''(\hat{x}) \hat{P} =
\frac{\hat{x}^2 + \hat{P}}{20}.$$ -/
theorem agfSecondOrderMean_benchmarkMeasurement (xHat PHat : ℝ) :
    agfSecondOrderMean
      (fun y : EuclideanSpace ℝ (Fin 1) ↦
        WithLp.toLp 2 fun _ : Fin 1 ↦ benchmarkMeasurement (y 0))
      (WithLp.toLp 2 fun _ : Fin 1 ↦ xHat)
      (Matrix.of fun _ _ : Fin 1 ↦ PHat) 0 =
      (xHat ^ 2 + PHat) / 20 := by
  rw [agfSecondOrderMean_apply, coordHessianMatrix_benchmarkMeasurement]
  simp only [benchmarkMeasurement_def, Matrix.trace, Matrix.diag, Fin.sum_univ_one,
    Matrix.mul_apply, Matrix.of_apply]
  ring

/-- Exact closed-form 1D second-order AGF predicted measurement covariance:
$$\breve{R}(\hat{x}, \hat{P}) = (h'(\hat{x}))^2 \hat{P} + \frac{1}{2} (h''(\hat{x}))^2 \hat{P}^2
+ \sigma_v^2 = \frac{\hat{x}^2 \hat{P} + \hat{P}^2 / 2}{100} + \sigma_v^2.$$ -/
theorem agfSecondOrderCov_benchmarkMeasurement (xHat PHat σvSq : ℝ) :
    agfSecondOrderCov
      (fun y : EuclideanSpace ℝ (Fin 1) ↦
        WithLp.toLp 2 fun _ : Fin 1 ↦ benchmarkMeasurement (y 0))
      (WithLp.toLp 2 fun _ : Fin 1 ↦ xHat)
      (Matrix.of fun _ _ : Fin 1 ↦ PHat)
      (Matrix.of fun _ _ : Fin 1 ↦ σvSq) 0 0 =
      (xHat ^ 2 * PHat + PHat ^ 2 / 2) / 100 + σvSq := by
  rw [agfSecondOrderCov_apply, secondOrderCov_apply, jacobianMatrix_benchmarkMeasurement,
    coordHessianMatrix_benchmarkMeasurement]
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_one, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.of_apply]
  ring

/-- Concrete positive definiteness of the 1D second-order AGF measurement covariance matrix
whenever `xHat ≠ 0`, `0 < PHat`, and `0 < σvSq`. -/
theorem posDef_agfSecondOrderCov_benchmarkMeasurement {xHat PHat σvSq : ℝ}
    (hx : xHat ≠ 0) (hP : 0 < PHat) (hR : 0 < σvSq) :
    (agfSecondOrderCov
      (fun y : EuclideanSpace ℝ (Fin 1) ↦
        WithLp.toLp 2 fun _ : Fin 1 ↦ benchmarkMeasurement (y 0))
      (WithLp.toLp 2 fun _ : Fin 1 ↦ xHat)
      (Matrix.of fun _ _ : Fin 1 ↦ PHat)
      (Matrix.of fun _ _ : Fin 1 ↦ σvSq)).PosDef := by
  have hmat : agfSecondOrderCov
      (fun y : EuclideanSpace ℝ (Fin 1) ↦
        WithLp.toLp 2 fun _ : Fin 1 ↦ benchmarkMeasurement (y 0))
      (WithLp.toLp 2 fun _ : Fin 1 ↦ xHat)
      (Matrix.of fun _ _ : Fin 1 ↦ PHat)
      (Matrix.of fun _ _ : Fin 1 ↦ σvSq) =
      Matrix.of fun _ _ : Fin 1 ↦ (xHat ^ 2 * PHat + PHat ^ 2 / 2) / 100 + σvSq := by
    ext i j
    fin_cases i; fin_cases j
    exact agfSecondOrderCov_benchmarkMeasurement xHat PHat σvSq
  rw [hmat]
  refine posDef_fin1_of_pos ?_
  have h1 : 0 < xHat ^ 2 * PHat := mul_pos (sq_pos_of_ne_zero hx) hP
  have h2 : 0 ≤ PHat ^ 2 / 2 := by positivity
  linarith

/-- Non-vacuity witness at `xHat = 1`, `PHat = 2`, and `σvSq = 5`: the $1 \times 1$ second-order
AGF measurement covariance is positive definite (with entry $126 / 25 = 5.04$). -/
theorem posDef_agfSecondOrderCov_benchmarkMeasurement_witness :
    (agfSecondOrderCov
      (fun y : EuclideanSpace ℝ (Fin 1) ↦
        WithLp.toLp 2 fun _ : Fin 1 ↦ benchmarkMeasurement (y 0))
      (WithLp.toLp 2 fun _ : Fin 1 ↦ (1 : ℝ))
      (Matrix.of fun _ _ : Fin 1 ↦ (2 : ℝ))
      (Matrix.of fun _ _ : Fin 1 ↦ (5 : ℝ))).PosDef :=
  posDef_agfSecondOrderCov_benchmarkMeasurement (by norm_num) (by norm_num) (by norm_num)

end MatricesAndAGF

section Bimodality

/-- Reflection symmetry of the quadratic measurement map: $h(-x) = h(x)$ for all $x \in \mathbb{R}$.
-/
theorem benchmarkMeasurement_neg (x : ℝ) :
    benchmarkMeasurement (-x) = benchmarkMeasurement x := by
  simp only [benchmarkMeasurement_def]
  ring

/-- Measurement bimodality (Section 6): for every nonzero state $x \neq 0$, the reflected state
$-x$ is distinct from $x$ yet produces the identical noise-free measurement $h(-x) = h(x)$,
so the Gaussian observation likelihood $p(y \mid x)$ is bimodal in $x$. -/
theorem benchmarkMeasurement_bimodal {x : ℝ} (hx : x ≠ 0) :
    -x ≠ x ∧ benchmarkMeasurement (-x) = benchmarkMeasurement x :=
  ⟨fun h ↦ hx (by linarith), benchmarkMeasurement_neg x⟩

end Bimodality

end Papers.arxiv_1005_5348
