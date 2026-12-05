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

public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Mathematical Framework of Implicit Particle Filters

This module formalizes the probabilistic and analytic framework of implicit particle filters for
state-space data assimilation under standard Lean axioms: Euler–Maruyama SDE transitions,
nonlinear Gaussian observations, sequential Bayesian filtering, implicit sampling `F(X) - φ =
‖ξ‖² / 2` over a standard Gaussian reference law, Jacobian-weighted unbiasedness, inverse-CDF
resampling, constant-weight Radon–Nikodym optimality, standard importance sampling, `$U$`-shaped
potentials, and unbiased substitute-potential compensation.

## Main declarations

* `eulerTransitionMean`, `eulerTransitionCov`, `eulerTransitionPDF`, `obsNoiseCov`,
  `obsGaussianPDF`: Euler–Maruyama transition and Gaussian observation moments, densities, and
  pushforward law (`hasLaw_obs_add_mulVec`, `pdf_obs_add_mulVec`).
* `jointStepUnnormPDF`, `jointStepPDF`, `marginalPredPDF`, `marginalFilterPDF`: one-step joint and
  marginal Bayesian filtering densities (`integral_jointStepPDF_fst_eq_marginalFilterPDF`) and
  `not_exists_unmarginalized_bayes_recurrence`.
* `stdRefMeasure`, `implicitJacobian`, `implicitWeight`, `IsImplicitSampleMap` (and scalar
  counterparts): implicit-sampling change-of-variables unbiasedness
  (`integral_implicitWeight_stdRefMeasure`, `selfNormalized_implicitWeight_eq`) and
  `single_branch_abs_not_unbiased`.
* `cumNormWeight`, `resampleIndex`, `setIntegral_resampleIndex`: inverse-CDF resampling.
* `posteriorMeasure`, `standardImportanceWeight`: Gibbs posterior law, constant-weight optimality
  (`map_stdRefMeasure_eq_posteriorMeasure`, `rnDeriv_map_stdRefMeasure_posteriorMeasure`), quantile
  hit rates, and standard importance-sampling unbiasedness.
* `IsUShapedScalar`, `IsUShapedVec`, `substitutePhi`, `paperBiasedSubstitutePhi`: `$U$`-shapedness,
  unique global minimizers, `IsImplicitSampleMap.of_substitute`, and
  `paperBiasedSubstitutePhi_biased_counterexample`.

## Source correspondence

* `CMT10.tex` (`arXiv:1005.4002v1`), Section 1, Equations (1)–(2)
  (lines 53–73); Section 2, Equations (3)–(5) (lines 118–229); Section 3 (lines 338–346, 405–408);
  and Section 5 (lines 553–575, 656–658).

## Formalization Notes

* In `arXiv:1005.4002v1`, Section 2, Equations (3)–(4) (lines 122–142), the displayed right-hand
  side retains `x^n` and defines the joint step density (`jointStepPDF`), whereas
  `P_{n+1}(x^{n+1})` integrates out `x^n` (`marginalFilterPDF`); see
  `not_exists_unmarginalized_bayes_recurrence`.
* In `arXiv:1005.4002v1`, Section 3 (line 406) and Section 5 (line 657), unbiased compensation of
  `F_0(X) - φ_0 = ‖ξ‖² / 2` requires `φ = φ_0 + F(X) - F_0(X)` (`substitutePhi`,
  `IsImplicitSampleMap.of_substitute`), whereas the prose sign `φ_0 + F_0(X) - F(X)`
  (`paperBiasedSubstitutePhi`) biases expectations
  (`paperBiasedSubstitutePhi_biased_counterexample`).
-/

public section

noncomputable section

open Function MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal RealInnerProductSpace Matrix

namespace Papers.arxiv_1005_4002

/-! ### Section 1: State-Space Euler–Maruyama SDE & Observation Densities -/

section StateSpaceModel

private lemma integrable_and_integral_multivariateGaussianPDFReal {n : ℕ}
    (μ : EuclideanSpace ℝ (Fin n)) {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    Integrable (TauCeti.Probability.multivariateGaussianPDFReal μ S) volume ∧
      ∫ y, TauCeti.Probability.multivariateGaussianPDFReal μ S y = 1 := by
  have hLaw := TauCeti.Probability.multivariateGaussian_eq_withDensity hS μ
  have hUniv : (volume.withDensity (TauCeti.Probability.multivariateGaussianPDF μ S)) univ = 1 := by
    rw [← hLaw]; exact measure_univ
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hUniv
  simp_rw [TauCeti.Probability.multivariateGaussianPDF_def] at hUniv
  have hMeas := TauCeti.Probability.measurable_multivariateGaussianPDFReal μ S
  have hNonneg := TauCeti.Probability.multivariateGaussianPDFReal_nonneg μ S
  refine ⟨⟨hMeas.aestronglyMeasurable, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hNonneg), hUniv]
    exact ENNReal.one_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hNonneg)
      hMeas.aestronglyMeasurable, hUniv, ENNReal.toReal_one]

section EulerTransition

variable {m : ℕ} (f : EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin m))
  (gDiag : EuclideanSpace ℝ (Fin m) → ℝ → Fin m → ℝ) (δ t : ℝ) (x : EuclideanSpace ℝ (Fin m))

/-- One-step Euler–Maruyama drift mean `x + δ • f(x, t)` on `ℝ^m`. -/
def eulerTransitionMean : EuclideanSpace ℝ (Fin m) := x + δ • f x t

theorem eulerTransitionMean_def : eulerTransitionMean f δ t = fun y ↦ y + δ • f y t := by rfl

@[simp, grind =]
theorem eulerTransitionMean_apply : eulerTransitionMean f δ t x = x + δ • f x t := by rfl

/-- One-step Euler–Maruyama diagonal covariance matrix `diag(δ g_i(x, t)²)` on `ℝ^m`. -/
def eulerTransitionCov : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.diagonal fun i ↦ δ * (gDiag x t i) ^ 2

theorem eulerTransitionCov_def :
    eulerTransitionCov gDiag δ t x = Matrix.diagonal fun i ↦ δ * (gDiag x t i) ^ 2 := by rfl

@[simp, grind =]
theorem eulerTransitionCov_apply (i j : Fin m) :
    eulerTransitionCov gDiag δ t x i j = if i = j then δ * (gDiag x t i) ^ 2 else 0 := by
  simp [eulerTransitionCov_def, Matrix.diagonal_apply]

/-- One-step Euler–Maruyama Gaussian transition probability density `P(xNext | x)` on `ℝ^m`. -/
def eulerTransitionPDF (xNext : EuclideanSpace ℝ (Fin m)) : ℝ :=
  TauCeti.Probability.multivariateGaussianPDFReal
    (eulerTransitionMean f δ t x) (eulerTransitionCov gDiag δ t x) xNext

theorem eulerTransitionPDF_def :
    eulerTransitionPDF f gDiag δ t x =
      TauCeti.Probability.multivariateGaussianPDFReal
        (eulerTransitionMean f δ t x) (eulerTransitionCov gDiag δ t x) := by rfl

@[simp, grind =]
theorem eulerTransitionPDF_apply (xNext : EuclideanSpace ℝ (Fin m)) :
    eulerTransitionPDF f gDiag δ t x xNext =
      TauCeti.Probability.multivariateGaussianPDFReal
        (x + δ • f x t) (eulerTransitionCov gDiag δ t x) xNext := by rfl

/-- The Euler–Maruyama transition density is everywhere nonnegative. -/
theorem eulerTransitionPDF_nonneg (xNext : EuclideanSpace ℝ (Fin m)) :
    0 ≤ eulerTransitionPDF f gDiag δ t x xNext :=
  TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _

end EulerTransition

/-- For nonnegative step size `δ`, the Euler–Maruyama transition covariance is positive
semidefinite. -/
theorem posSemidef_eulerTransitionCov {m : ℕ}
    (gDiag : EuclideanSpace ℝ (Fin m) → ℝ → Fin m → ℝ)
    {δ : ℝ} (hδ : 0 ≤ δ) (t : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    (eulerTransitionCov gDiag δ t x).PosSemidef := by
  rw [eulerTransitionCov_def, Matrix.posSemidef_diagonal_iff]; intro _; positivity

section EulerPos

variable {m : ℕ} (f : EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin m))
  {gDiag : EuclideanSpace ℝ (Fin m) → ℝ → Fin m → ℝ} {δ t : ℝ} {x : EuclideanSpace ℝ (Fin m)}

/-- For positive step size `δ > 0` and nonvanishing diagonal diffusion entries, the Euler–Maruyama
transition covariance is strictly positive definite. -/
theorem posDef_eulerTransitionCov (hδ : 0 < δ) (hg : ∀ i, gDiag x t i ≠ 0) :
    (eulerTransitionCov gDiag δ t x).PosDef := by
  rw [eulerTransitionCov_def, Matrix.posDef_diagonal_iff]
  intro i; have := sq_pos_of_ne_zero (hg i); positivity

/-- Under `δ > 0` and nonvanishing diagonal diffusion, the Euler–Maruyama transition density is
strictly positive everywhere. -/
theorem eulerTransitionPDF_pos (hδ : 0 < δ) (hg : ∀ i, gDiag x t i ≠ 0)
    (xNext : EuclideanSpace ℝ (Fin m)) : 0 < eulerTransitionPDF f gDiag δ t x xNext :=
  TauCeti.Probability.multivariateGaussianPDFReal_pos
    (posDef_eulerTransitionCov hδ hg).det_pos _ xNext

/-- Under `δ > 0` and nonvanishing diagonal diffusion, the Euler–Maruyama transition density is
Lebesgue integrable in the next state. -/
theorem integrable_eulerTransitionPDF (hδ : 0 < δ) (hg : ∀ i, gDiag x t i ≠ 0) :
    Integrable (eulerTransitionPDF f gDiag δ t x) volume :=
  (integrable_and_integral_multivariateGaussianPDFReal
    (eulerTransitionMean f δ t x) (posDef_eulerTransitionCov hδ hg)).1

/-- Under `δ > 0` and nonvanishing diagonal diffusion, the Euler–Maruyama transition density
integrates to `1` over `ℝ^m`. -/
theorem integral_eulerTransitionPDF (hδ : 0 < δ) (hg : ∀ i, gDiag x t i ≠ 0) :
    ∫ xNext, eulerTransitionPDF f gDiag δ t x xNext = 1 :=
  (integrable_and_integral_multivariateGaussianPDFReal
    (eulerTransitionMean f δ t x) (posDef_eulerTransitionCov hδ hg)).2

end EulerPos

/-- Observation noise covariance matrix `G * Gᵀ` induced by linear noise factor `G`. -/
def obsNoiseCov {k l : ℕ} (G : Matrix (Fin k) (Fin l) ℝ) : Matrix (Fin k) (Fin k) ℝ := G * Gᵀ

theorem obsNoiseCov_def {k l : ℕ} (G : Matrix (Fin k) (Fin l) ℝ) : obsNoiseCov G = G * Gᵀ := by rfl

@[simp, grind =]
theorem obsNoiseCov_apply {k l : ℕ} (G : Matrix (Fin k) (Fin l) ℝ) (i j : Fin k) :
    obsNoiseCov G i j = ∑ r : Fin l, G i r * G j r := by simp [obsNoiseCov_def, Matrix.mul_apply]

/-- The observation noise covariance `G * Gᵀ` is always positive semidefinite. -/
theorem posSemidef_obsNoiseCov {k l : ℕ} (G : Matrix (Fin k) (Fin l) ℝ) :
    (obsNoiseCov G).PosSemidef := by
  rw [obsNoiseCov_def, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.posSemidef_self_mul_conjTranspose G

section ObsModel

variable {m k l : ℕ} (h : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k))

/-- Conditional Gaussian observation density `P(b | x)` for observation model `b = h(x) + G W`. -/
def obsGaussianPDF (G : Matrix (Fin k) (Fin l) ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (b : EuclideanSpace ℝ (Fin k)) : ℝ :=
  TauCeti.Probability.multivariateGaussianPDFReal (h x) (obsNoiseCov G) b

theorem obsGaussianPDF_def (G : Matrix (Fin k) (Fin l) ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    obsGaussianPDF h G x =
      TauCeti.Probability.multivariateGaussianPDFReal (h x) (obsNoiseCov G) := by rfl

@[simp, grind =]
theorem obsGaussianPDF_apply (G : Matrix (Fin k) (Fin l) ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (b : EuclideanSpace ℝ (Fin k)) :
    obsGaussianPDF h G x b =
      TauCeti.Probability.multivariateGaussianPDFReal (h x) (obsNoiseCov G) b := by rfl

/-- The Gaussian observation density is everywhere nonnegative. -/
theorem obsGaussianPDF_nonneg (G : Matrix (Fin k) (Fin l) ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (b : EuclideanSpace ℝ (Fin k)) : 0 ≤ obsGaussianPDF h G x b :=
  TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _

/-- When `obsNoiseCov G` is positive definite, `obsGaussianPDF` is strictly positive everywhere. -/
theorem obsGaussianPDF_pos {G : Matrix (Fin k) (Fin l) ℝ} (hG : (obsNoiseCov G).PosDef)
    (x : EuclideanSpace ℝ (Fin m)) (b : EuclideanSpace ℝ (Fin k)) : 0 < obsGaussianPDF h G x b :=
  TauCeti.Probability.multivariateGaussianPDFReal_pos hG.det_pos (h x) b

/-- When `obsNoiseCov G` is positive definite, `obsGaussianPDF h G x` is Lebesgue integrable. -/
theorem integrable_obsGaussianPDF {G : Matrix (Fin k) (Fin l) ℝ} (hG : (obsNoiseCov G).PosDef)
    (x : EuclideanSpace ℝ (Fin m)) : Integrable (obsGaussianPDF h G x) volume :=
  (integrable_and_integral_multivariateGaussianPDFReal (h x) hG).1

/-- When `obsNoiseCov G` is positive definite, `obsGaussianPDF h G x` integrates to `1` over
`ℝ^k`. -/
theorem integral_obsGaussianPDF {G : Matrix (Fin k) (Fin l) ℝ} (hG : (obsNoiseCov G).PosDef)
    (x : EuclideanSpace ℝ (Fin m)) : ∫ b, obsGaussianPDF h G x b = 1 :=
  (integrable_and_integral_multivariateGaussianPDFReal (h x) hG).2

end ObsModel

/-- If `W` has standard Gaussian law on `ℝ^l`, then the noisy observation `h(x) + G W` (expressed
via matrix-vector multiplication `G *ᵥ ·` on coordinates) has law
`multivariateGaussian (h x) (obsNoiseCov G)`. -/
theorem hasLaw_obs_add_mulVec {m k l : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Ω → EuclideanSpace ℝ (Fin l)}
    (hW : HasLaw W (stdGaussian (EuclideanSpace ℝ (Fin l))) P)
    (h : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k))
    (G : Matrix (Fin k) (Fin l) ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    HasLaw (fun ω ↦ h x + WithLp.toLp 2 (G *ᵥ (W ω).ofLp))
      (multivariateGaussian (h x) (obsNoiseCov G)) P := by
  have hLin : ∀ w : EuclideanSpace ℝ (Fin l),
      h x + WithLp.toLp 2 (G *ᵥ w.ofLp) = G.toEuclideanLin w + h x := by
    intro w; ext i; simp [add_comm]
  have hPush : (stdGaussian (EuclideanSpace ℝ (Fin l))).map
      (fun w ↦ G.toEuclideanLin w + h x) = multivariateGaussian (h x) (obsNoiseCov G) := by
    rw [← multivariateGaussian_zero_one]
    simpa [obsNoiseCov_def] using
      TauCeti.Probability.map_affine_multivariateGaussian
        (0 : EuclideanSpace ℝ (Fin l)) Matrix.PosSemidef.one G (h x)
  let T : EuclideanSpace ℝ (Fin l) →L[ℝ] EuclideanSpace ℝ (Fin k) :=
    G.toEuclideanLin.toContinuousLinearMap
  have hMeas : Measurable (fun w : EuclideanSpace ℝ (Fin l) ↦ G.toEuclideanLin w + h x) := by
    change Measurable (fun w ↦ T w + h x); fun_prop
  have hComp : (fun ω ↦ h x + WithLp.toLp 2 (G *ᵥ (W ω).ofLp)) =
      (fun w ↦ G.toEuclideanLin w + h x) ∘ W := funext fun ω ↦ hLin (W ω)
  refine ⟨by rw [hComp]; exact hMeas.comp_aemeasurable hW.aemeasurable, ?_⟩
  rw [hComp, ← AEMeasurable.map_map_of_aemeasurable hMeas.aemeasurable hW.aemeasurable,
    hW.map_eq, hPush]

/-- When `W` has standard Gaussian law on `ℝ^l` and `obsNoiseCov G` is positive definite, the
observation `h(x) + G W` has Lebesgue probability density `obsGaussianPDF h G x` almost
everywhere. -/
theorem pdf_obs_add_mulVec {m k l : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Ω → EuclideanSpace ℝ (Fin l)}
    (hW : HasLaw W (stdGaussian (EuclideanSpace ℝ (Fin l))) P)
    (h : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k))
    {G : Matrix (Fin k) (Fin l) ℝ} (hG : (obsNoiseCov G).PosDef)
    (x : EuclideanSpace ℝ (Fin m)) :
    pdf (fun ω ↦ h x + WithLp.toLp 2 (G *ᵥ (W ω).ofLp)) P =ᵐ[volume]
      fun b ↦ ENNReal.ofReal (obsGaussianPDF h G x b) :=
  (TauCeti.Probability.pdf_eq_multivariateGaussianPDF_of_hasLaw_multivariateGaussian
    hG (hasLaw_obs_add_mulVec hW h G x)).trans <|
    Eventually.of_forall fun b ↦ by
      rw [TauCeti.Probability.multivariateGaussianPDF_def]
      dsimp only
      rw [obsGaussianPDF_apply]

end StateSpaceModel

/-! ### Section 2: Sequential Bayesian Filtering Recurrence & Discrepancy Note 1 -/

section BayesianRecurrence

/-- Unnormalized one-step joint density `P_n(xCurr) * P(xNext | xCurr) * P(b | xNext)`. -/
def jointStepUnnormPDF {α β : Type*}
    (pCurr : α → ℝ) (pTrans : α → α → ℝ) (pObs : α → β → ℝ)
    (b : β) (xCurr xNext : α) : ℝ :=
  pCurr xCurr * pTrans xCurr xNext * pObs xNext b

theorem jointStepUnnormPDF_def {α β : Type*}
    (pCurr : α → ℝ) (pTrans : α → α → ℝ) (pObs : α → β → ℝ) (b : β) :
    jointStepUnnormPDF pCurr pTrans pObs b =
      fun xCurr xNext ↦ pCurr xCurr * pTrans xCurr xNext * pObs xNext b := by rfl

@[simp, grind =]
theorem jointStepUnnormPDF_apply {α β : Type*}
    (pCurr : α → ℝ) (pTrans : α → α → ℝ) (pObs : α → β → ℝ)
    (b : β) (xCurr xNext : α) :
    jointStepUnnormPDF pCurr pTrans pObs b xCurr xNext =
      pCurr xCurr * pTrans xCurr xNext * pObs xNext b := by rfl

section MeasureSpace

variable {α β : Type*} [MeasureSpace α]

/-- Chapman–Kolmogorov one-step predictive density `∫ xCurr, P_n(xCurr) * P(xNext | xCurr)`. -/
def marginalPredPDF (pCurr : α → ℝ) (pTrans : α → α → ℝ) (xNext : α) : ℝ :=
  ∫ xCurr, pCurr xCurr * pTrans xCurr xNext

theorem marginalPredPDF_def (pCurr : α → ℝ) (pTrans : α → α → ℝ) :
    marginalPredPDF pCurr pTrans = fun xNext ↦ ∫ xCurr, pCurr xCurr * pTrans xCurr xNext := by rfl

@[simp, grind =]
theorem marginalPredPDF_apply (pCurr : α → ℝ) (pTrans : α → α → ℝ) (xNext : α) :
    marginalPredPDF pCurr pTrans xNext = ∫ xCurr, pCurr xCurr * pTrans xCurr xNext := by rfl

/-- Normalized one-step joint density on `(xCurr, xNext)` given observation `b`. -/
def jointStepPDF (pCurr : α → ℝ) (pTrans : α → α → ℝ) (pObs : α → β → ℝ) (b : β)
    (xCurr xNext : α) : ℝ :=
  jointStepUnnormPDF pCurr pTrans pObs b xCurr xNext /
    ∫ y, marginalPredPDF pCurr pTrans y * pObs y b

theorem jointStepPDF_def (pCurr : α → ℝ) (pTrans : α → α → ℝ) (pObs : α → β → ℝ) (b : β) :
    jointStepPDF pCurr pTrans pObs b = fun xCurr xNext ↦
      jointStepUnnormPDF pCurr pTrans pObs b xCurr xNext /
        ∫ y, marginalPredPDF pCurr pTrans y * pObs y b := by rfl

@[simp, grind =]
theorem jointStepPDF_apply (pCurr : α → ℝ) (pTrans : α → α → ℝ) (pObs : α → β → ℝ) (b : β)
    (xCurr xNext : α) : jointStepPDF pCurr pTrans pObs b xCurr xNext =
      jointStepUnnormPDF pCurr pTrans pObs b xCurr xNext /
        ∫ y, marginalPredPDF pCurr pTrans y * pObs y b := by rfl

/-- Marginal Bayesian filtering density `P_{n+1}(xNext)` obtained by integrating out `xCurr` before
updating with the observation likelihood `P(b | xNext)` and normalizing. -/
def marginalFilterPDF (pCurr : α → ℝ) (pTrans : α → α → ℝ) (pObs : α → β → ℝ) (b : β) (xNext : α) :
    ℝ :=
  marginalPredPDF pCurr pTrans xNext * pObs xNext b / ∫ y, marginalPredPDF pCurr pTrans y * pObs y b

theorem marginalFilterPDF_def (pCurr : α → ℝ) (pTrans : α → α → ℝ) (pObs : α → β → ℝ) (b : β) :
    marginalFilterPDF pCurr pTrans pObs b = fun xNext ↦
      marginalPredPDF pCurr pTrans xNext * pObs xNext b /
        ∫ y, marginalPredPDF pCurr pTrans y * pObs y b := by rfl

@[simp, grind =]
theorem marginalFilterPDF_apply (pCurr : α → ℝ) (pTrans : α → α → ℝ) (pObs : α → β → ℝ) (b : β)
    (xNext : α) : marginalFilterPDF pCurr pTrans pObs b xNext =
      marginalPredPDF pCurr pTrans xNext * pObs xNext b /
        ∫ y, marginalPredPDF pCurr pTrans y * pObs y b := by rfl

/-- Nonnegativity of the normalized one-step joint Bayesian density for nonnegative factors. -/
theorem jointStepPDF_nonneg {pCurr : α → ℝ} {pTrans : α → α → ℝ} {pObs : α → β → ℝ} {b : β}
    (hpCurr : ∀ x, 0 ≤ pCurr x) (hpTrans : ∀ x y, 0 ≤ pTrans x y) (hpObs : ∀ y, 0 ≤ pObs y b)
    (xCurr xNext : α) : 0 ≤ jointStepPDF pCurr pTrans pObs b xCurr xNext := by
  rw [jointStepPDF_apply, jointStepUnnormPDF_apply]
  exact div_nonneg (mul_nonneg (mul_nonneg (hpCurr xCurr) (hpTrans xCurr xNext)) (hpObs xNext))
    (integral_nonneg fun y ↦
      mul_nonneg (integral_nonneg fun x ↦ mul_nonneg (hpCurr x) (hpTrans x y)) (hpObs y))

/-- Nonnegativity of the marginal Bayesian filtering density for nonnegative factors. -/
theorem marginalFilterPDF_nonneg {pCurr : α → ℝ} {pTrans : α → α → ℝ} {pObs : α → β → ℝ} {b : β}
    (hpCurr : ∀ x, 0 ≤ pCurr x) (hpTrans : ∀ x y, 0 ≤ pTrans x y) (hpObs : ∀ y, 0 ≤ pObs y b)
    (xNext : α) : 0 ≤ marginalFilterPDF pCurr pTrans pObs b xNext := by
  rw [marginalFilterPDF_apply]
  have hPred : ∀ y, 0 ≤ marginalPredPDF pCurr pTrans y := fun y ↦
    integral_nonneg fun x ↦ mul_nonneg (hpCurr x) (hpTrans x y)
  exact div_nonneg (mul_nonneg (hPred xNext) (hpObs xNext))
    (integral_nonneg fun y ↦ mul_nonneg (hPred y) (hpObs y))

/-- Integrating the normalized joint step density over the previous state `xCurr` recovers the
marginal filtering density `marginalFilterPDF`. -/
theorem integral_jointStepPDF_fst_eq_marginalFilterPDF
    (pCurr : α → ℝ) (pTrans : α → α → ℝ) (pObs : α → β → ℝ) (b : β) (xNext : α) :
    ∫ xCurr, jointStepPDF pCurr pTrans pObs b xCurr xNext =
      marginalFilterPDF pCurr pTrans pObs b xNext := by
  simp only [jointStepPDF_apply, jointStepUnnormPDF_apply, marginalFilterPDF_apply,
    marginalPredPDF_apply]
  have hFactor : (fun xCurr ↦ pCurr xCurr * pTrans xCurr xNext * pObs xNext b /
      ∫ y, (∫ x, pCurr x * pTrans x y) * pObs y b) = fun xCurr ↦
      (pCurr xCurr * pTrans xCurr xNext) *
        (pObs xNext b / ∫ y, (∫ x, pCurr x * pTrans x y) * pObs y b) := funext fun _ ↦ by ring
  rw [hFactor, integral_mul_const, mul_div_assoc]

/-- When the marginal evidence `Z_0` is integrable and strictly positive, `marginalFilterPDF` is
integrable and integrates to `1`. -/
theorem integral_marginalFilterPDF {pCurr : α → ℝ} {pTrans : α → α → ℝ} {pObs : α → β → ℝ} {b : β}
    (hInt : Integrable (fun xNext ↦ marginalPredPDF pCurr pTrans xNext * pObs xNext b))
    (hZ : 0 < ∫ xNext, marginalPredPDF pCurr pTrans xNext * pObs xNext b) :
    Integrable (marginalFilterPDF pCurr pTrans pObs b) ∧
      ∫ xNext, marginalFilterPDF pCurr pTrans pObs b xNext = 1 :=
  ⟨hInt.div_const _, by rw [marginalFilterPDF_def, integral_div, div_self hZ.ne']⟩

/-- Over an `SFinite` state space, when the unnormalized joint step density is integrable on the
product space and the marginal evidence `Z_0` is strictly positive, the normalized joint step
density is integrable on `α × α` and integrates to `1`. -/
theorem integral_jointStepPDF [SFinite (volume : Measure α)]
    {pCurr : α → ℝ} {pTrans : α → α → ℝ} {pObs : α → β → ℝ} {b : β}
    (hIntJoint : Integrable (fun q : α × α ↦ jointStepUnnormPDF pCurr pTrans pObs b q.1 q.2)
      ((volume : Measure α).prod volume))
    (hZ : 0 < ∫ xNext, marginalPredPDF pCurr pTrans xNext * pObs xNext b) :
    Integrable (fun q : α × α ↦ jointStepPDF pCurr pTrans pObs b q.1 q.2)
        ((volume : Measure α).prod volume) ∧
      ∫ q : α × α, jointStepPDF pCurr pTrans pObs b q.1 q.2 ∂((volume : Measure α).prod volume) =
        1 := by
  have hIntNorm : Integrable (fun q : α × α ↦ jointStepPDF pCurr pTrans pObs b q.1 q.2)
      ((volume : Measure α).prod volume) := by
    simpa [jointStepPDF_apply] using hIntJoint.div_const _
  refine ⟨hIntNorm, ?_⟩
  rw [integral_prod_symm _ hIntNorm]; simp_rw [integral_jointStepPDF_fst_eq_marginalFilterPDF]
  rw [marginalFilterPDF_def, integral_div, div_self hZ.ne']

end MeasureSpace

/-- Concrete Gaussian counterexample showing that the unmarginalized expression
`p₀(x₀) * pTrans(x₀, x₁) * pObs(x₁, 0) / Z₀` cannot equal a function `p₁(x₁)` of `x₁` alone for all
`(x₀, x₁) ∈ ℝ × ℝ` and `Z₀ ≠ 0`. -/
theorem not_exists_unmarginalized_bayes_recurrence :
    ¬ ∃ (p₁ : ℝ → ℝ) (Z₀ : ℝ), Z₀ ≠ 0 ∧
      ∀ x₀ x₁ : ℝ, p₁ x₁ =
        gaussianPDFReal 0 1 x₀ * gaussianPDFReal x₀ 1 x₁ * gaussianPDFReal x₁ 1 0 / Z₀ := by
  rintro ⟨p₁, Z₀, hZ₀, hEq⟩
  have hMul := (div_left_inj₀ hZ₀).mp ((hEq 0 0).symm.trans (hEq 1 0))
  have hPos0 : 0 < gaussianPDFReal 0 1 0 := gaussianPDFReal_pos 0 1 0 one_ne_zero
  have hProd := mul_right_cancel₀ hPos0.ne' hMul
  have hEval10 : gaussianPDFReal 1 1 0 = gaussianPDFReal 0 1 1 := by simp [gaussianPDFReal]
  rw [hEval10, TauCeti.Probability.gaussianPDFReal_zero_one 0,
    TauCeti.Probability.gaussianPDFReal_zero_one 1] at hProd
  have hc : (√(2 * π))⁻¹ ≠ 0 := by positivity
  have hExp : Real.exp (-(0 ^ 2 / 2)) * Real.exp (-(0 ^ 2 / 2)) =
      Real.exp (-(1 ^ 2 / 2)) * Real.exp (-(1 ^ 2 / 2)) := by
    apply mul_left_cancel₀ (mul_ne_zero hc hc); linear_combination hProd
  rw [← Real.exp_add, ← Real.exp_add] at hExp
  have hLin := Real.exp_injective hExp
  norm_num at hLin

end BayesianRecurrence

/-! ### Section 3: Implicit Sampling Fundamental Unbiasedness Theorems -/

section ImplicitSampling

private lemma gaussian_shifted_integrals (μ : ℝ) :
    Integrable (fun x : ℝ ↦ Real.exp (-((x - μ) ^ 2 / 2))) volume ∧
      Integrable (fun x : ℝ ↦ x * Real.exp (-((x - μ) ^ 2 / 2))) volume ∧
      (∫ x : ℝ, Real.exp (-((x - μ) ^ 2 / 2))) = √(2 * Real.pi) ∧
      (∫ x : ℝ, x * Real.exp (-((x - μ) ^ 2 / 2))) = μ * √(2 * Real.pi) := by
  have hSqrtPos : 0 < √(2 * Real.pi) := by positivity
  have hPDFEq : ∀ x : ℝ, √(2 * Real.pi) * gaussianPDFReal μ 1 x =
      Real.exp (-((x - μ) ^ 2 / 2)) := fun x ↦ by
    rw [gaussianPDFReal]; simp only [NNReal.coe_one, mul_one]
    rw [mul_inv_cancel_left₀ hSqrtPos.ne']; ring_nf
  have hInt1G : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (gaussianReal μ 1) := integrable_const 1
  rw [TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
    one_ne_zero] at hInt1G
  have hInt1 : Integrable (fun x : ℝ ↦ Real.exp (-((x - μ) ^ 2 / 2))) volume :=
    (hInt1G.const_mul √(2 * Real.pi)).congr (Eventually.of_forall fun x ↦ by
      dsimp only; rw [smul_eq_mul, mul_one, hPDFEq x])
  have hIntIdG : Integrable (fun x : ℝ ↦ x) (gaussianReal μ 1) :=
    (memLp_id_gaussianReal' (μ := μ) (v := 1) 1 (by simp)).integrable le_rfl
  rw [TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
    one_ne_zero] at hIntIdG
  have hIntId : Integrable (fun x : ℝ ↦ x * Real.exp (-((x - μ) ^ 2 / 2))) volume :=
    (hIntIdG.const_mul √(2 * Real.pi)).congr (Eventually.of_forall fun x ↦ by
      dsimp only; rw [smul_eq_mul, ← mul_assoc, hPDFEq x, mul_comm])
  have hVal1 : (∫ x : ℝ, Real.exp (-((x - μ) ^ 2 / 2))) = √(2 * Real.pi) := by
    have hProb : ∫ x : ℝ, gaussianPDFReal μ 1 x = 1 := by
      have := integral_gaussianReal_eq_integral_smul (μ := μ) (v := 1) one_ne_zero
        (f := fun _ : ℝ ↦ (1 : ℝ))
      simpa using this.symm
    simp_rw [← hPDFEq, integral_const_mul, hProb, mul_one]
  have hValId : (∫ x : ℝ, x * Real.exp (-((x - μ) ^ 2 / 2))) = μ * √(2 * Real.pi) := by
    have hMean : ∫ x : ℝ, gaussianPDFReal μ 1 x * x = μ := by
      have := integral_gaussianReal_eq_integral_smul (μ := μ) (v := 1) one_ne_zero
        (f := fun x : ℝ ↦ x)
      have hId : ∫ x : ℝ, x ∂gaussianReal μ 1 = μ := integral_id_gaussianReal
      rw [hId] at this; simpa [smul_eq_mul] using this.symm
    have hRw : (fun x : ℝ ↦ x * Real.exp (-((x - μ) ^ 2 / 2))) =
        fun x ↦ √(2 * Real.pi) * (gaussianPDFReal μ 1 x * x) :=
      funext fun x ↦ by rw [← mul_assoc, hPDFEq x, mul_comm]
    rw [hRw, integral_const_mul, hMean, mul_comm]
  exact ⟨hInt1, hIntId, hVal1, hValId⟩

private lemma integral_exp_neg_pos_aux {α : Type*} [TopologicalSpace α] [MeasureSpace α]
    [Measure.IsOpenPosMeasure (volume : Measure α)] [Nonempty α] {F : α → ℝ}
    (hInt : Integrable (fun x ↦ Real.exp (-F x)) volume) : 0 < ∫ x, Real.exp (-F x) := by
  rw [integral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall fun x ↦ Real.exp_nonneg (-F x)) hInt]
  have hSupp : Function.support (fun x : α ↦ Real.exp (-F x)) = univ := by
    ext x; simp [Real.exp_ne_zero]
  rw [hSupp]; exact isOpen_univ.measure_pos volume univ_nonempty

private lemma selfNormalized_of_integral_eq {α β : Type*} [MeasureSpace α] [MeasureSpace β]
    {μ : Measure α} {F : β → ℝ} {w : α → ℝ} {X : α → β} {c : ℝ}
    (hId : ∀ ψ : β → ℝ, ∫ ξ, ψ (X ξ) * w ξ ∂μ = c * ∫ x, ψ x * Real.exp (-F x))
    (hcPos : 0 < c) (hZPos : 0 < ∫ x, Real.exp (-F x)) (ψ : β → ℝ) :
    0 < ∫ ξ, w ξ ∂μ ∧
      (∫ ξ, ψ (X ξ) * w ξ ∂μ) / (∫ ξ, w ξ ∂μ) =
        (∫ x, ψ x * Real.exp (-F x)) / (∫ x, Real.exp (-F x)) := by
  have hOne : w = fun ξ ↦ (1 : ℝ) * w ξ := funext fun _ ↦ by ring
  have hDen : ∫ ξ, w ξ ∂μ = c * ∫ x, Real.exp (-F x) := by
    conv_lhs => rw [hOne]
    simpa using hId fun _ ↦ 1
  refine ⟨hDen ▸ mul_pos hcPos hZPos, ?_⟩
  rw [hId ψ, hDen, div_eq_div_iff (mul_ne_zero hcPos.ne' hZPos.ne') hZPos.ne']; ring

/-- Standard isotropic Gaussian reference measure `N(0, I_m)` on `ℝ^m`. -/
def stdRefMeasure (m : ℕ) : Measure (EuclideanSpace ℝ (Fin m)) :=
  stdGaussian (EuclideanSpace ℝ (Fin m))

theorem stdRefMeasure_def (m : ℕ) : stdRefMeasure m = stdGaussian (EuclideanSpace ℝ (Fin m)) := by
  rfl

/-- The standard reference measure `stdRefMeasure m` is a probability measure. -/
instance instIsProbabilityMeasureStdRefMeasure (m : ℕ) :
    IsProbabilityMeasure (stdRefMeasure m) := by rw [stdRefMeasure_def]; infer_instance

/-- Density representation of `stdRefMeasure m` against Lebesgue measure on `ℝ^m`. -/
theorem stdRefMeasure_eq_withDensity (m : ℕ) :
    stdRefMeasure m = volume.withDensity fun ξ ↦
      ENNReal.ofReal ((2 * Real.pi) ^ (-(m : ℝ) / 2) * Real.exp (-‖ξ‖ ^ 2 / 2)) := by
  simpa [stdRefMeasure_def] using (TauCeti.Probability.stdGaussian_eq_withDensity (ι := Fin m))

section Multivariate

variable {m : ℕ}

/-- Absolute Jacobian determinant `|det D X(ξ)|` of an implicit sampling map on `ℝ^m`. -/
def implicitJacobian (X : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (ξ : EuclideanSpace ℝ (Fin m)) : ℝ := |(fderiv ℝ X ξ).det|

theorem implicitJacobian_def (X : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) :
    implicitJacobian X = fun ξ ↦ |(fderiv ℝ X ξ).det| := by rfl

@[simp, grind =]
theorem implicitJacobian_apply (X : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (ξ : EuclideanSpace ℝ (Fin m)) : implicitJacobian X ξ = |(fderiv ℝ X ξ).det| := by rfl

/-- The implicit Jacobian factor is everywhere nonnegative. -/
theorem implicitJacobian_nonneg (X : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (ξ : EuclideanSpace ℝ (Fin m)) : 0 ≤ implicitJacobian X ξ := abs_nonneg _

/-- Unnormalized implicit-sampling particle weight `exp(-φ(ξ)) * |det D X(ξ)|` on `ℝ^m`. -/
def implicitWeight (φ : EuclideanSpace ℝ (Fin m) → ℝ)
    (X : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (ξ : EuclideanSpace ℝ (Fin m)) : ℝ := Real.exp (-φ ξ) * implicitJacobian X ξ

theorem implicitWeight_def (φ : EuclideanSpace ℝ (Fin m) → ℝ)
    (X : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) :
    implicitWeight φ X = fun ξ ↦ Real.exp (-φ ξ) * implicitJacobian X ξ := by rfl

@[simp, grind =]
theorem implicitWeight_apply (φ : EuclideanSpace ℝ (Fin m) → ℝ)
    (X : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) (ξ : EuclideanSpace ℝ (Fin m)) :
    implicitWeight φ X ξ = Real.exp (-φ ξ) * implicitJacobian X ξ := by rfl

/-- The implicit-sampling particle weight is everywhere nonnegative. -/
theorem implicitWeight_nonneg (φ : EuclideanSpace ℝ (Fin m) → ℝ)
    (X : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) (ξ : EuclideanSpace ℝ (Fin m)) :
    0 ≤ implicitWeight φ X ξ := mul_nonneg (Real.exp_nonneg _) (implicitJacobian_nonneg X ξ)

/-- Regularity and algebraic level-set predicate for an `m`-dimensional implicit sampling map `X`
solving `F(X(ξ)) - φ(ξ) = ‖ξ‖² / 2` on a full-measure open domain `U` with full-measure image. -/
def IsImplicitSampleMap (F φ : EuclideanSpace ℝ (Fin m) → ℝ)
    (X : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (U : Set (EuclideanSpace ℝ (Fin m))) : Prop :=
  IsOpen U ∧ volume Uᶜ = 0 ∧ volume (X '' U)ᶜ = 0 ∧ Set.InjOn X U ∧
    (∀ ξ ∈ U, DifferentiableAt ℝ X ξ) ∧ (∀ ξ ∈ U, F (X ξ) - φ ξ = ‖ξ‖ ^ 2 / 2)

theorem isImplicitSampleMap_def (F φ : EuclideanSpace ℝ (Fin m) → ℝ)
    (X : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (U : Set (EuclideanSpace ℝ (Fin m))) :
    IsImplicitSampleMap F φ X U = (IsOpen U ∧ volume Uᶜ = 0 ∧ volume (X '' U)ᶜ = 0 ∧
      Set.InjOn X U ∧ (∀ ξ ∈ U, DifferentiableAt ℝ X ξ) ∧
        (∀ ξ ∈ U, F (X ξ) - φ ξ = ‖ξ‖ ^ 2 / 2)) := by rfl

@[simp, grind =]
theorem isImplicitSampleMap_iff (F φ : EuclideanSpace ℝ (Fin m) → ℝ)
    (X : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (U : Set (EuclideanSpace ℝ (Fin m))) :
    IsImplicitSampleMap F φ X U ↔ IsOpen U ∧ volume Uᶜ = 0 ∧ volume (X '' U)ᶜ = 0 ∧
      Set.InjOn X U ∧ (∀ ξ ∈ U, DifferentiableAt ℝ X ξ) ∧
        (∀ ξ ∈ U, F (X ξ) - φ ξ = ‖ξ‖ ^ 2 / 2) := by rfl

section MultivariateResults

variable {F φ : EuclideanSpace ℝ (Fin m) → ℝ}
  {X : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
  {U : Set (EuclideanSpace ℝ (Fin m))}

/-- Global constructor for `IsImplicitSampleMap` on `Set.univ` when `X` is a differentiable
bijection solving `F(X(ξ)) - φ(ξ) = ‖ξ‖² / 2` everywhere. -/
theorem IsImplicitSampleMap.of_univ (hBij : Function.Bijective X) (hDiff : Differentiable ℝ X)
    (hEq : ∀ ξ, F (X ξ) - φ ξ = ‖ξ‖ ^ 2 / 2) : IsImplicitSampleMap F φ X Set.univ := by
  refine ⟨isOpen_univ, by simp, ?_, hBij.injective.injOn, fun ξ _ ↦ hDiff ξ, fun ξ _ ↦ hEq ξ⟩
  rw [Set.image_univ_of_surjective hBij.surjective]; simp

private lemma IsImplicitSampleMap.aemeasurable_stdRefMeasure (hX : IsImplicitSampleMap F φ X U) :
    AEMeasurable X (stdRefMeasure m) := by
  rcases hX with ⟨hOpen, hUc, _, _, hDiff, _⟩
  have hCont : ContinuousOn X U := fun ξ hξ ↦ (hDiff ξ hξ).continuousAt.continuousWithinAt
  have hVol : AEMeasurable X volume := by
    rw [← Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.mpr hUc)]
    exact hCont.aemeasurable hOpen.measurableSet
  rw [stdRefMeasure_eq_withDensity]; exact hVol.mono_ac (withDensity_absolutelyContinuous _ _)

/-- Nonnegative Lebesgue-integral (`lintegral`) change-of-variables formula for implicit sampling
on `ℝ^m`. -/
theorem lintegral_implicitWeight_stdRefMeasure (hX : IsImplicitSampleMap F φ X U)
    (g : EuclideanSpace ℝ (Fin m) → ℝ≥0∞) :
    ∫⁻ ξ, g (X ξ) * ENNReal.ofReal (implicitWeight φ X ξ) ∂(stdRefMeasure m) =
      ENNReal.ofReal ((2 * Real.pi) ^ (-(m : ℝ) / 2)) *
        ∫⁻ x, g x * ENNReal.ofReal (Real.exp (-F x)) := by
  rcases hX with ⟨hOpen, hUc, hImgc, hInj, hDiff, hEq⟩
  let c : ℝ := (2 * Real.pi) ^ (-(m : ℝ) / 2)
  have hc : 0 ≤ c := Real.rpow_nonneg (by positivity) _
  have hDensMeas : Measurable fun ξ : EuclideanSpace ℝ (Fin m) ↦
      ENNReal.ofReal (c * Real.exp (-‖ξ‖ ^ 2 / 2)) := by fun_prop
  rw [stdRefMeasure_eq_withDensity, lintegral_withDensity_eq_lintegral_mul_non_measurable _
    hDensMeas (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [Pi.mul_apply]
  conv_lhs => rw [← Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.mpr hUc)]
  have hCongr : ∫⁻ ξ in U, ENNReal.ofReal (c * Real.exp (-‖ξ‖ ^ 2 / 2)) *
        (g (X ξ) * ENNReal.ofReal (implicitWeight φ X ξ)) =
      ∫⁻ ξ in U, ENNReal.ofReal |(fderiv ℝ X ξ).det| *
        (ENNReal.ofReal c * (g (X ξ) * ENNReal.ofReal (Real.exp (-F (X ξ))))) := by
    refine setLIntegral_congr_fun hOpen.measurableSet fun ξ hξ ↦ ?_
    have hExp : Real.exp (-‖ξ‖ ^ 2 / 2) * Real.exp (-φ ξ) = Real.exp (-F (X ξ)) := by
      rw [← Real.exp_add]; congr 1; linarith [hEq ξ hξ]
    rw [implicitWeight_apply, implicitJacobian_apply, ENNReal.ofReal_mul hc,
      ENNReal.ofReal_mul (Real.exp_nonneg _), ← hExp, ENNReal.ofReal_mul (Real.exp_nonneg _)]; ring
  rw [hCongr, ← lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hOpen.measurableSet
    (fun ξ hξ ↦ (hDiff ξ hξ).hasFDerivAt.hasFDerivWithinAt) hInj
    (fun x ↦ ENNReal.ofReal c * (g x * ENNReal.ofReal (Real.exp (-F x)))),
    Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.mpr hImgc),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

/-- Exact integrability equivalence between the Jacobian-weighted implicit sample observable under
`stdRefMeasure m` and `x ↦ ψ x * exp(-F x)` under Lebesgue measure on `ℝ^m`. -/
theorem integrable_implicitWeight_stdRefMeasure_iff (hX : IsImplicitSampleMap F φ X U)
    (ψ : EuclideanSpace ℝ (Fin m) → ℝ) :
    Integrable (fun ξ ↦ ψ (X ξ) * implicitWeight φ X ξ) (stdRefMeasure m) ↔
      Integrable (fun x ↦ ψ x * Real.exp (-F x)) volume := by
  rcases hX with ⟨hOpen, hUc, hImgc, hInj, hDiff, hEq⟩
  let c : ℝ := (2 * Real.pi) ^ (-(m : ℝ) / 2)
  have hcPos : 0 < c := Real.rpow_pos_of_pos (by positivity) _
  have hDensMeas : Measurable fun ξ : EuclideanSpace ℝ (Fin m) ↦
      ENNReal.ofReal (c * Real.exp (-‖ξ‖ ^ 2 / 2)) := by fun_prop
  rw [stdRefMeasure_eq_withDensity, integrable_withDensity_iff_integrable_smul' hDensMeas
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  conv_lhs => rw [← integrableOn_univ, IntegrableOn, Measure.restrict_univ,
    ← Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.mpr hUc)]
  change IntegrableOn _ U volume ↔ _
  have hCongr : IntegrableOn (fun ξ ↦ (ENNReal.ofReal (c * Real.exp (-‖ξ‖ ^ 2 / 2))).toReal •
        (ψ (X ξ) * implicitWeight φ X ξ)) U volume ↔
      IntegrableOn (fun ξ ↦ c * (|(fderiv ℝ X ξ).det| • (ψ (X ξ) * Real.exp (-F (X ξ))))) U
        volume := by
    refine integrableOn_congr_fun (fun ξ hξ ↦ ?_) hOpen.measurableSet
    have hExp : Real.exp (-‖ξ‖ ^ 2 / 2) * Real.exp (-φ ξ) = Real.exp (-F (X ξ)) := by
      rw [← Real.exp_add]; congr 1; linarith [hEq ξ hξ]
    rw [ENNReal.toReal_ofReal (by positivity), implicitWeight_apply, implicitJacobian_apply,
      smul_eq_mul, smul_eq_mul]
    linear_combination c * |(fderiv ℝ X ξ).det| * ψ (X ξ) * hExp
  have hScale : IntegrableOn (fun ξ ↦ c * (|(fderiv ℝ X ξ).det| •
        (ψ (X ξ) * Real.exp (-F (X ξ))))) U volume ↔
      IntegrableOn (fun ξ ↦ |(fderiv ℝ X ξ).det| • (ψ (X ξ) * Real.exp (-F (X ξ)))) U volume :=
    ⟨fun h ↦ (h.const_mul c⁻¹).congr
      (Eventually.of_forall fun ξ ↦ by dsimp only; rw [inv_mul_cancel_left₀ hcPos.ne']),
      fun h ↦ h.const_mul c⟩
  rw [hCongr, hScale,
    ← integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hOpen.measurableSet
      (fun ξ hξ ↦ (hDiff ξ hξ).hasFDerivAt.hasFDerivWithinAt) hInj
      (fun x ↦ ψ x * Real.exp (-F x)),
    IntegrableOn, Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.mpr hImgc)]

/-- Bochner-integral change-of-variables theorem for implicit sampling on `ℝ^m`: for any
`IsImplicitSampleMap F φ X U` and observable `ψ`, the expectation of
`ψ(X(ξ)) * implicitWeight φ X ξ` under `stdRefMeasure m` equals
`(2π)^(-m/2) * ∫ x, ψ(x) * exp(-F(x))`. -/
theorem integral_implicitWeight_stdRefMeasure (hX : IsImplicitSampleMap F φ X U)
    (ψ : EuclideanSpace ℝ (Fin m) → ℝ) :
    ∫ ξ, ψ (X ξ) * implicitWeight φ X ξ ∂(stdRefMeasure m) =
      (2 * Real.pi) ^ (-(m : ℝ) / 2) * ∫ x, ψ x * Real.exp (-F x) := by
  rcases hX with ⟨hOpen, hUc, hImgc, hInj, hDiff, hEq⟩
  let c : ℝ := (2 * Real.pi) ^ (-(m : ℝ) / 2)
  have hDensMeas : Measurable fun ξ : EuclideanSpace ℝ (Fin m) ↦
      ENNReal.ofReal (c * Real.exp (-‖ξ‖ ^ 2 / 2)) := by fun_prop
  rw [stdRefMeasure_eq_withDensity, integral_withDensity_eq_integral_toReal_smul hDensMeas
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    integral_eq_setIntegral (mem_ae_iff.mpr hUc)]
  have hCongr : ∫ ξ in U, (ENNReal.ofReal (c * Real.exp (-‖ξ‖ ^ 2 / 2))).toReal •
        (ψ (X ξ) * implicitWeight φ X ξ) =
      ∫ ξ in U, |(fderiv ℝ X ξ).det| • (c * (ψ (X ξ) * Real.exp (-F (X ξ)))) := by
    refine setIntegral_congr_fun hOpen.measurableSet fun ξ hξ ↦ ?_
    have hExp : Real.exp (-‖ξ‖ ^ 2 / 2) * Real.exp (-φ ξ) = Real.exp (-F (X ξ)) := by
      rw [← Real.exp_add]; congr 1; linarith [hEq ξ hξ]
    rw [ENNReal.toReal_ofReal (by dsimp [c]; positivity), implicitWeight_apply,
      implicitJacobian_apply, smul_eq_mul, smul_eq_mul]
    linear_combination c * |(fderiv ℝ X ξ).det| * ψ (X ξ) * hExp
  rw [hCongr, ← integral_image_eq_integral_abs_det_fderiv_smul volume hOpen.measurableSet
    (fun ξ hξ ↦ (hDiff ξ hξ).hasFDerivAt.hasFDerivWithinAt) hInj
    (fun x ↦ c * (ψ x * Real.exp (-F x))),
    Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.mpr hImgc), integral_const_mul]

/-- Any Lebesgue-integrable Boltzmann weight `x ↦ exp(-F x)` on `ℝ^m` has strictly positive
partition function `∫ x, exp(-F x) > 0`. -/
theorem integral_exp_neg_pos (hInt : Integrable (fun x ↦ Real.exp (-F x)) volume) :
    0 < ∫ x, Real.exp (-F x) := integral_exp_neg_pos_aux hInt

/-- Self-normalized implicit-sampling unbiasedness theorem on `ℝ^m`: when `exp(-F)` is Lebesgue
integrable, the mean implicit weight is strictly positive and the self-normalized sample average
equals the exact Gibbs posterior expectation `(∫ x, ψ x * exp(-F x)) / (∫ x, exp(-F x))`. -/
theorem selfNormalized_implicitWeight_eq (hX : IsImplicitSampleMap F φ X U)
    (hIntF : Integrable (fun x ↦ Real.exp (-F x)) volume) (ψ : EuclideanSpace ℝ (Fin m) → ℝ) :
    0 < ∫ ξ, implicitWeight φ X ξ ∂(stdRefMeasure m) ∧
      (∫ ξ, ψ (X ξ) * implicitWeight φ X ξ ∂(stdRefMeasure m)) /
          (∫ ξ, implicitWeight φ X ξ ∂(stdRefMeasure m)) =
        (∫ x, ψ x * Real.exp (-F x)) / (∫ x, Real.exp (-F x)) :=
  selfNormalized_of_integral_eq (integral_implicitWeight_stdRefMeasure hX)
    (Real.rpow_pos_of_pos (by positivity) _) (integral_exp_neg_pos hIntF) ψ

end MultivariateResults

end Multivariate

/-- Scalar absolute derivative factor `|X'(ξ)|` for one-dimensional implicit sampling. -/
def implicitJacobianScalar (X : ℝ → ℝ) (ξ : ℝ) : ℝ := |deriv X ξ|

theorem implicitJacobianScalar_def (X : ℝ → ℝ) :
    implicitJacobianScalar X = fun ξ ↦ |deriv X ξ| := by rfl

@[simp, grind =]
theorem implicitJacobianScalar_apply (X : ℝ → ℝ) (ξ : ℝ) :
    implicitJacobianScalar X ξ = |deriv X ξ| := by rfl

/-- The scalar implicit Jacobian factor is everywhere nonnegative. -/
theorem implicitJacobianScalar_nonneg (X : ℝ → ℝ) (ξ : ℝ) : 0 ≤ implicitJacobianScalar X ξ :=
  abs_nonneg _

/-- Scalar implicit-sampling particle weight `exp(-φ(ξ)) * |X'(ξ)|`. -/
def implicitWeightScalar (φ X : ℝ → ℝ) (ξ : ℝ) : ℝ := Real.exp (-φ ξ) * implicitJacobianScalar X ξ

theorem implicitWeightScalar_def (φ X : ℝ → ℝ) :
    implicitWeightScalar φ X = fun ξ ↦ Real.exp (-φ ξ) * implicitJacobianScalar X ξ := by rfl

@[simp, grind =]
theorem implicitWeightScalar_apply (φ X : ℝ → ℝ) (ξ : ℝ) :
    implicitWeightScalar φ X ξ = Real.exp (-φ ξ) * implicitJacobianScalar X ξ := by rfl

/-- The scalar implicit-sampling particle weight is everywhere nonnegative. -/
theorem implicitWeightScalar_nonneg (φ X : ℝ → ℝ) (ξ : ℝ) : 0 ≤ implicitWeightScalar φ X ξ :=
  mul_nonneg (Real.exp_nonneg _) (implicitJacobianScalar_nonneg X ξ)

/-- Scalar counterpart of `IsImplicitSampleMap` for `X : ℝ → ℝ` solving
`F(X(ξ)) - φ(ξ) = ξ² / 2` on a full-measure open subset `U ⊆ ℝ` with full-measure image. -/
def IsImplicitSampleMapScalar (F φ X : ℝ → ℝ) (U : Set ℝ) : Prop :=
  IsOpen U ∧ volume Uᶜ = 0 ∧ volume (X '' U)ᶜ = 0 ∧ Set.InjOn X U ∧
    (∀ ξ ∈ U, DifferentiableAt ℝ X ξ) ∧ (∀ ξ ∈ U, F (X ξ) - φ ξ = ξ ^ 2 / 2)

theorem isImplicitSampleMapScalar_def (F φ X : ℝ → ℝ) (U : Set ℝ) :
    IsImplicitSampleMapScalar F φ X U = (IsOpen U ∧ volume Uᶜ = 0 ∧ volume (X '' U)ᶜ = 0 ∧
      Set.InjOn X U ∧ (∀ ξ ∈ U, DifferentiableAt ℝ X ξ) ∧
        (∀ ξ ∈ U, F (X ξ) - φ ξ = ξ ^ 2 / 2)) := by rfl

@[simp, grind =]
theorem isImplicitSampleMapScalar_iff (F φ X : ℝ → ℝ) (U : Set ℝ) :
    IsImplicitSampleMapScalar F φ X U ↔ IsOpen U ∧ volume Uᶜ = 0 ∧ volume (X '' U)ᶜ = 0 ∧
      Set.InjOn X U ∧ (∀ ξ ∈ U, DifferentiableAt ℝ X ξ) ∧
        (∀ ξ ∈ U, F (X ξ) - φ ξ = ξ ^ 2 / 2) := by rfl

section ScalarResults

variable {F φ X : ℝ → ℝ} {U : Set ℝ}

/-- Global constructor for `IsImplicitSampleMapScalar` on `Set.univ` when `X` is a differentiable
bijection on `ℝ`. -/
theorem IsImplicitSampleMapScalar.of_univ (hBij : Function.Bijective X) (hDiff : Differentiable ℝ X)
    (hEq : ∀ ξ, F (X ξ) - φ ξ = ξ ^ 2 / 2) : IsImplicitSampleMapScalar F φ X Set.univ := by
  refine ⟨isOpen_univ, by simp, ?_, hBij.injective.injOn, fun ξ _ ↦ hDiff ξ, fun ξ _ ↦ hEq ξ⟩
  rw [Set.image_univ_of_surjective hBij.surjective]; simp

private lemma IsImplicitSampleMapScalar.aemeasurable_gaussianReal
    (hX : IsImplicitSampleMapScalar F φ X U) : AEMeasurable X (gaussianReal 0 1) := by
  rcases hX with ⟨hOpen, hUc, _, _, hDiff, _⟩
  have hCont : ContinuousOn X U := fun ξ hξ ↦ (hDiff ξ hξ).continuousAt.continuousWithinAt
  have hVol : AEMeasurable X volume := by
    rw [← Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.mpr hUc)]
    exact hCont.aemeasurable hOpen.measurableSet
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero]
  exact hVol.mono_ac (withDensity_absolutelyContinuous _ _)

/-- Nonnegative Lebesgue-integral (`lintegral`) change-of-variables formula for scalar implicit
sampling under `gaussianReal 0 1`. -/
theorem lintegral_implicitWeightScalar_gaussianReal
    (hX : IsImplicitSampleMapScalar F φ X U) (g : ℝ → ℝ≥0∞) :
    ∫⁻ ξ, g (X ξ) * ENNReal.ofReal (implicitWeightScalar φ X ξ) ∂(gaussianReal 0 1) =
      ENNReal.ofReal (√(2 * Real.pi))⁻¹ *
        ∫⁻ x, g x * ENNReal.ofReal (Real.exp (-F x)) := by
  rcases hX with ⟨hOpen, hUc, hImgc, hInj, hDiff, hEq⟩
  let c : ℝ := (√(2 * Real.pi))⁻¹
  have hc : 0 ≤ c := by positivity
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    lintegral_withDensity_eq_lintegral_mul_non_measurable _ (measurable_gaussianPDF 0 1)
      (Eventually.of_forall fun _ ↦ gaussianPDF_lt_top)]
  simp only [Pi.mul_apply]
  conv_lhs => rw [← Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.mpr hUc)]
  have hCongr : ∫⁻ ξ in U, gaussianPDF 0 1 ξ *
        (g (X ξ) * ENNReal.ofReal (implicitWeightScalar φ X ξ)) =
      ∫⁻ ξ in U, ENNReal.ofReal |deriv X ξ| *
        (ENNReal.ofReal c * (g (X ξ) * ENNReal.ofReal (Real.exp (-F (X ξ))))) := by
    refine setLIntegral_congr_fun hOpen.measurableSet fun ξ hξ ↦ ?_
    have hExp : Real.exp (-(ξ ^ 2 / 2)) * Real.exp (-φ ξ) = Real.exp (-F (X ξ)) := by
      rw [← Real.exp_add]; congr 1; linarith [hEq ξ hξ]
    rw [gaussianPDF_def]; dsimp only
    rw [TauCeti.Probability.gaussianPDFReal_zero_one, implicitWeightScalar_apply,
      implicitJacobianScalar_apply, ENNReal.ofReal_mul hc, ENNReal.ofReal_mul (Real.exp_nonneg _),
      ← hExp, ENNReal.ofReal_mul (Real.exp_nonneg _)]; ring
  rw [hCongr, ← lintegral_image_eq_lintegral_abs_deriv_mul hOpen.measurableSet
    (fun ξ hξ ↦ (hDiff ξ hξ).hasDerivAt.hasDerivWithinAt) hInj
    (fun x ↦ ENNReal.ofReal c * (g x * ENNReal.ofReal (Real.exp (-F x)))),
    Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.mpr hImgc),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

/-- Exact integrability equivalence for scalar implicit sampling under `gaussianReal 0 1`. -/
theorem integrable_implicitWeightScalar_gaussianReal_iff
    (hX : IsImplicitSampleMapScalar F φ X U) (ψ : ℝ → ℝ) :
    Integrable (fun ξ ↦ ψ (X ξ) * implicitWeightScalar φ X ξ) (gaussianReal 0 1) ↔
      Integrable (fun x ↦ ψ x * Real.exp (-F x)) volume := by
  rcases hX with ⟨hOpen, hUc, hImgc, hInj, hDiff, hEq⟩
  let c : ℝ := (√(2 * Real.pi))⁻¹
  have hcPos : 0 < c := by positivity
  rw [TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul one_ne_zero]
  conv_lhs => rw [← integrableOn_univ, IntegrableOn, Measure.restrict_univ,
    ← Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.mpr hUc)]
  change IntegrableOn _ U volume ↔ _
  have hCongr : IntegrableOn (fun ξ ↦ gaussianPDFReal 0 1 ξ •
        (ψ (X ξ) * implicitWeightScalar φ X ξ)) U volume ↔
      IntegrableOn (fun ξ ↦ c * (|deriv X ξ| • (ψ (X ξ) * Real.exp (-F (X ξ))))) U volume := by
    refine integrableOn_congr_fun (fun ξ hξ ↦ ?_) hOpen.measurableSet
    have hExp : Real.exp (-(ξ ^ 2 / 2)) * Real.exp (-φ ξ) = Real.exp (-F (X ξ)) := by
      rw [← Real.exp_add]; congr 1; linarith [hEq ξ hξ]
    rw [TauCeti.Probability.gaussianPDFReal_zero_one, implicitWeightScalar_apply,
      implicitJacobianScalar_apply, smul_eq_mul, smul_eq_mul]
    linear_combination c * |deriv X ξ| * ψ (X ξ) * hExp
  have hScale : IntegrableOn (fun ξ ↦ c * (|deriv X ξ| •
        (ψ (X ξ) * Real.exp (-F (X ξ))))) U volume ↔
      IntegrableOn (fun ξ ↦ |deriv X ξ| • (ψ (X ξ) * Real.exp (-F (X ξ)))) U volume :=
    ⟨fun h ↦ (h.const_mul c⁻¹).congr
      (Eventually.of_forall fun ξ ↦ by dsimp only; rw [inv_mul_cancel_left₀ hcPos.ne']),
      fun h ↦ h.const_mul c⟩
  rw [hCongr, hScale,
    ← integrableOn_image_iff_integrableOn_abs_deriv_smul hOpen.measurableSet
      (fun ξ hξ ↦ (hDiff ξ hξ).hasDerivAt.hasDerivWithinAt) hInj
      (fun x ↦ ψ x * Real.exp (-F x)),
    IntegrableOn, Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.mpr hImgc)]

/-- Scalar Bochner-integral change-of-variables theorem for implicit sampling under
`gaussianReal 0 1`. -/
theorem integral_implicitWeightScalar_gaussianReal
    (hX : IsImplicitSampleMapScalar F φ X U) (ψ : ℝ → ℝ) :
    ∫ ξ, ψ (X ξ) * implicitWeightScalar φ X ξ ∂(gaussianReal 0 1) =
      (√(2 * Real.pi))⁻¹ * ∫ x, ψ x * Real.exp (-F x) := by
  rcases hX with ⟨hOpen, hUc, hImgc, hInj, hDiff, hEq⟩
  let c : ℝ := (√(2 * Real.pi))⁻¹
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    integral_withDensity_eq_integral_toReal_smul (measurable_gaussianPDF 0 1)
      (Eventually.of_forall fun _ ↦ gaussianPDF_lt_top),
    integral_eq_setIntegral (mem_ae_iff.mpr hUc)]
  have hCongr : ∫ ξ in U, (gaussianPDF 0 1 ξ).toReal •
        (ψ (X ξ) * implicitWeightScalar φ X ξ) =
      ∫ ξ in U, |deriv X ξ| • (c * (ψ (X ξ) * Real.exp (-F (X ξ)))) := by
    refine setIntegral_congr_fun hOpen.measurableSet fun ξ hξ ↦ ?_
    have hExp : Real.exp (-(ξ ^ 2 / 2)) * Real.exp (-φ ξ) = Real.exp (-F (X ξ)) := by
      rw [← Real.exp_add]; congr 1; linarith [hEq ξ hξ]
    rw [toReal_gaussianPDF, TauCeti.Probability.gaussianPDFReal_zero_one,
      implicitWeightScalar_apply, implicitJacobianScalar_apply, smul_eq_mul, smul_eq_mul]
    linear_combination c * |deriv X ξ| * ψ (X ξ) * hExp
  rw [hCongr, ← integral_image_eq_integral_abs_deriv_smul hOpen.measurableSet
    (fun ξ hξ ↦ (hDiff ξ hξ).hasDerivAt.hasDerivWithinAt) hInj
    (fun x ↦ c * (ψ x * Real.exp (-F x))),
    Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.mpr hImgc), integral_const_mul]

/-- Any Lebesgue-integrable scalar Boltzmann weight `x ↦ exp(-F x)` on `ℝ` has strictly positive
partition function `∫ x, exp(-F x) > 0`. -/
theorem integral_exp_neg_scalar_pos (hInt : Integrable (fun x ↦ Real.exp (-F x)) volume) :
    0 < ∫ x, Real.exp (-F x) := integral_exp_neg_pos_aux hInt

/-- Scalar self-normalized implicit-sampling unbiasedness theorem under `gaussianReal 0 1`. -/
theorem selfNormalized_implicitWeightScalar_eq (hX : IsImplicitSampleMapScalar F φ X U)
    (hIntF : Integrable (fun x ↦ Real.exp (-F x)) volume) (ψ : ℝ → ℝ) :
    0 < ∫ ξ, implicitWeightScalar φ X ξ ∂(gaussianReal 0 1) ∧
      (∫ ξ, ψ (X ξ) * implicitWeightScalar φ X ξ ∂(gaussianReal 0 1)) /
          (∫ ξ, implicitWeightScalar φ X ξ ∂(gaussianReal 0 1)) =
        (∫ x, ψ x * Real.exp (-F x)) / (∫ x, Real.exp (-F x)) :=
  selfNormalized_of_integral_eq (integral_implicitWeightScalar_gaussianReal hX)
    (by positivity) (integral_exp_neg_scalar_pos hIntF) ψ

end ScalarResults

/-- Necessity of injectivity and distinct sign branches: for `F(x) = x² / 2`, the single-branch
folding map `X_bad(ξ) = |ξ|` solves `F(X_bad(ξ)) = ξ² / 2` with unit Jacobian `|X_bad'(ξ)| = 1`
for every `ξ ≠ 0`, yet its sample mean under `gaussianReal 0 1` is strictly positive while the
true unnormalized posterior first moment `∫ x, x * exp(-F(x))` vanishes. -/
theorem single_branch_abs_not_unbiased :
    let F : ℝ → ℝ := fun x ↦ x ^ 2 / 2
    let XBad : ℝ → ℝ := fun ξ ↦ |ξ|
    (∀ ξ : ℝ, ξ ≠ 0 → F (XBad ξ) = ξ ^ 2 / 2 ∧ |deriv XBad ξ| = 1) ∧
      Integrable (fun x ↦ x * Real.exp (-F x)) volume ∧
      0 < ∫ ξ, XBad ξ ∂(gaussianReal 0 1) ∧ ∫ x, x * Real.exp (-F x) = 0 := by
  dsimp only
  obtain ⟨_, hInt0, _, hMean0⟩ := gaussian_shifted_integrals 0
  refine ⟨?_, by simpa using hInt0, ?_, by simpa using hMean0⟩
  · intro ξ hξ; refine ⟨by rw [sq_abs], ?_⟩
    rcases lt_trichotomy ξ 0 with hlt | rfl | hgt
    · have hEv : (fun y : ℝ ↦ |y|) =ᶠ[nhds ξ] fun y ↦ -y := by
        filter_upwards [Iio_mem_nhds hlt] with y hy using abs_of_neg hy
      rw [hEv.deriv_eq, (hasDerivAt_neg ξ).deriv, abs_neg, abs_one]
    · exact absurd rfl hξ
    · have hEv : (fun y : ℝ ↦ |y|) =ᶠ[nhds ξ] id := by
        filter_upwards [Ioi_mem_nhds hgt] with y hy using abs_of_pos hy
      rw [hEv.deriv_eq, deriv_id ξ, abs_one]
  · rw [TauCeti.Probability.integral_abs_gaussianReal 1]; positivity

end ImplicitSampling

/-! ### Section 4: Cumulative-Weight Inverse-CDF Resampling -/

section Resampling

variable {M : ℕ}

/-- Normalized cumulative particle weight sum `A⁻¹ ∑_{j < k} W_j` for `M` particles. -/
def cumNormWeight (W : Fin M → ℝ) (k : ℕ) : ℝ :=
  (∑ j : Fin M with j.1 < k, W j) / ∑ j : Fin M, W j

theorem cumNormWeight_def (W : Fin M → ℝ) (k : ℕ) :
    cumNormWeight W k = (∑ j : Fin M with j.1 < k, W j) / ∑ j : Fin M, W j := by rfl

@[simp, grind =]
theorem cumNormWeight_zero (W : Fin M → ℝ) : cumNormWeight W 0 = 0 := by simp [cumNormWeight_def]

/-- At `k = M`, the normalized cumulative weight sum equals `1` whenever the total weight is
nonzero. -/
theorem cumNormWeight_full {W : Fin M → ℝ} (hW : ∑ j : Fin M, W j ≠ 0) :
    cumNormWeight W M = 1 := by
  rw [cumNormWeight_def]
  have hUniv : Finset.filter (fun j : Fin M ↦ j.1 < M) Finset.univ = Finset.univ := by ext; simp
  rw [hUniv, div_self hW]

/-- Increment identity `cumNormWeight W (i + 1) - cumNormWeight W i = W i / ∑ j, W j`. -/
theorem cumNormWeight_succ_sub (W : Fin M → ℝ) (i : Fin M) :
    cumNormWeight W (i.1 + 1) - cumNormWeight W i.1 = W i / ∑ j : Fin M, W j := by
  rw [cumNormWeight_def, cumNormWeight_def, ← sub_div]; congr 1
  have hFilt : Finset.filter (fun j : Fin M ↦ j.1 < i.1 + 1) Finset.univ =
      insert i (Finset.filter (fun j : Fin M ↦ j.1 < i.1) Finset.univ) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    refine ⟨fun hj ↦ (Nat.lt_succ_iff_lt_or_eq.mp hj).elim Or.inr (Or.inl ∘ Fin.ext), ?_⟩
    rintro (rfl | hlt); exacts [Nat.lt_succ_self j.1, Nat.lt_succ_of_lt hlt]
  have hNotMem : i ∉ Finset.filter (fun j : Fin M ↦ j.1 < i.1) Finset.univ := by simp
  rw [hFilt, Finset.sum_insert hNotMem]; ring

private lemma cumNormWeight_mono {W : Fin M → ℝ} (hNonneg : ∀ i, 0 ≤ W i)
    (hW : 0 < ∑ j : Fin M, W j) : Monotone (cumNormWeight W) := fun _ _ hab ↦
  div_le_div_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg
    (fun j hj ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; omega)
    fun j _ _ ↦ hNonneg j) hW.le

/-- Inverse-CDF resampling index selector on `θ ∈ (0, 1]`, returning the unique particle index `i`
satisfying `cumNormWeight W i < θ ≤ cumNormWeight W (i + 1)` (with index `0` as fallback outside
`(0, 1]`). -/
def resampleIndex (W : Fin M → ℝ) (hW : 0 < ∑ i : Fin M, W i) (θ : ℝ) : Fin M :=
  if h : ∃ i : Fin M, cumNormWeight W i.1 < θ ∧ θ ≤ cumNormWeight W (i.1 + 1) then h.choose
  else ⟨0, Nat.pos_of_ne_zero fun h0 ↦ by subst h0; simp at hW⟩

theorem resampleIndex_def (W : Fin M → ℝ) (hW : 0 < ∑ i : Fin M, W i) (θ : ℝ) :
    resampleIndex W hW θ =
      if h : ∃ i : Fin M, cumNormWeight W i.1 < θ ∧ θ ≤ cumNormWeight W (i.1 + 1) then h.choose
      else ⟨0, Nat.pos_of_ne_zero fun h0 ↦ by subst h0; simp at hW⟩ := by rfl

private lemma biUnion_Ioc_cumNormWeight {W : Fin M → ℝ}
    (hNonneg : ∀ i, 0 ≤ W i) (hW : 0 < ∑ i : Fin M, W i) : ∀ k ≤ M,
    (⋃ (i : Fin M) (_ : i.1 < k), Set.Ioc (cumNormWeight W i.1) (cumNormWeight W (i.1 + 1))) =
      Set.Ioc 0 (cumNormWeight W k) := by
  intro k hk; induction k with
  | zero => simp
  | succ k ih =>
    have hSplit : (⋃ (i : Fin M) (_ : i.1 < k + 1),
        Set.Ioc (cumNormWeight W i.1) (cumNormWeight W (i.1 + 1))) =
        (⋃ (i : Fin M) (_ : i.1 < k), Set.Ioc (cumNormWeight W i.1) (cumNormWeight W (i.1 + 1))) ∪
          Set.Ioc (cumNormWeight W k) (cumNormWeight W (k + 1)) := by
      ext θ; simp only [mem_iUnion, mem_union]; refine ⟨?_, ?_⟩
      · rintro ⟨i, hi, hθ⟩; exact (Nat.lt_succ_iff_lt_or_eq.mp hi).elim
          (fun hlt ↦ Or.inl ⟨i, hlt, hθ⟩) (fun heq ↦ Or.inr (by simpa [heq] using hθ))
      · rintro (⟨i, hi, hθ⟩ | hθ)
        exacts [⟨i, Nat.lt_succ_of_lt hi, hθ⟩, ⟨⟨k, hk⟩, Nat.lt_succ_self k, hθ⟩]
    rw [hSplit, ih (Nat.le_of_succ_le hk)]
    exact Set.Ioc_union_Ioc_eq_Ioc (by simpa using cumNormWeight_mono hNonneg hW (Nat.zero_le k))
      (cumNormWeight_mono hNonneg hW (Nat.le_succ k))

private lemma iUnion_Ioc_cumNormWeight {W : Fin M → ℝ}
    (hNonneg : ∀ i, 0 ≤ W i) (hW : 0 < ∑ i : Fin M, W i) :
    (⋃ i : Fin M, Set.Ioc (cumNormWeight W i.1) (cumNormWeight W (i.1 + 1))) = Set.Ioc 0 1 := by
  have h := biUnion_Ioc_cumNormWeight hNonneg hW M le_rfl
  rw [cumNormWeight_full hW.ne'] at h; simpa [Fin.is_lt] using h

private lemma pairwiseDisjoint_Ioc_cumNormWeight {W : Fin M → ℝ}
    (hNonneg : ∀ i, 0 ≤ W i) (hW : 0 < ∑ i : Fin M, W i) : Pairwise (Disjoint on fun i : Fin M ↦
      Set.Ioc (cumNormWeight W i.1) (cumNormWeight W (i.1 + 1))) := by
  intro i j hij; rw [Function.onFun, Set.disjoint_left]; intro θ hθi hθj
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
  · linarith [hθi.2, hθj.1, cumNormWeight_mono hNonneg hW hlt]
  · linarith [hθj.2, hθi.1, cumNormWeight_mono hNonneg hW hgt]

/-- For every uniform draw `θ ∈ (0, 1]`, `resampleIndex W hW θ = i` holds if and only if `θ` lies
in the half-open cumulative-weight bin `(cumNormWeight W i, cumNormWeight W (i + 1)]`. -/
@[simp]
theorem resampleIndex_eq_iff {W : Fin M → ℝ} (hNonneg : ∀ i, 0 ≤ W i) (hW : 0 < ∑ i : Fin M, W i)
    {θ : ℝ} (hθ : θ ∈ Set.Ioc 0 1) (i : Fin M) :
    resampleIndex W hW θ = i ↔ cumNormWeight W i.1 < θ ∧ θ ≤ cumNormWeight W (i.1 + 1) := by
  have hMem : θ ∈ ⋃ j : Fin M, Set.Ioc (cumNormWeight W j.1) (cumNormWeight W (j.1 + 1)) := by
    rwa [iUnion_Ioc_cumNormWeight hNonneg hW]
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hMem
  have hEx : ∃ r : Fin M, cumNormWeight W r.1 < θ ∧ θ ≤ cumNormWeight W (r.1 + 1) := ⟨j, hj⟩
  rw [resampleIndex_def, dite_eq_left_of_eq_true (eq_true hEx)]
  refine ⟨fun h ↦ h ▸ hEx.choose_spec, fun hi ↦ ?_⟩
  by_contra hNe
  exact Set.disjoint_left.mp (pairwiseDisjoint_Ioc_cumNormWeight hNonneg hW hNe) hEx.choose_spec hi

/-- Exact inverse-CDF resampling identity: for a uniform random variable `θ` on `(0, 1]`, the
expectation of any observable `ψ(X(resampleIndex W hW θ))` equals the self-normalized weighted
particle average `∑ i, (W i / ∑ j, W j) * ψ(X i)`. -/
theorem setIntegral_resampleIndex {E : Type*} (W : Fin M → ℝ) (hNonneg : ∀ i, 0 ≤ W i)
    (hW : 0 < ∑ i : Fin M, W i) (X : Fin M → E) (ψ : E → ℝ) :
    ∫ θ in Set.Ioc 0 1, ψ (X (resampleIndex W hW θ)) =
      ∑ i : Fin M, (W i / ∑ j : Fin M, W j) * ψ (X i) := by
  let B : Fin M → Set ℝ := fun i ↦ Set.Ioc (cumNormWeight W i.1) (cumNormWeight W (i.1 + 1))
  have hUnion : Set.Ioc (0 : ℝ) 1 = ⋃ i : Fin M, B i := (iUnion_Ioc_cumNormWeight hNonneg hW).symm
  have hSub : ∀ i : Fin M, B i ⊆ Set.Ioc 0 1 := fun i θ hθ ↦ hUnion ▸ Set.mem_iUnion_of_mem i hθ
  have hEqOn : ∀ i : Fin M, Set.EqOn (fun θ ↦ ψ (X (resampleIndex W hW θ))) (fun _ ↦ ψ (X i))
      (B i) := fun i θ hθ ↦ by
    dsimp only; rw [(resampleIndex_eq_iff hNonneg hW (hSub i hθ) i).mpr hθ]
  have hIntPiece : ∀ i : Fin M, IntegrableOn (fun θ ↦ ψ (X (resampleIndex W hW θ))) (B i) volume :=
    fun i ↦ IntegrableOn.congr_fun
      (by rw [integrableOn_const_iff]; right; simp [B, Real.volume_Ioc])
      (hEqOn i).symm measurableSet_Ioc
  rw [hUnion, integral_iUnion_fintype (fun _ ↦ measurableSet_Ioc)
    (pairwiseDisjoint_Ioc_cumNormWeight hNonneg hW) hIntPiece]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [setIntegral_congr_fun measurableSet_Ioc (hEqOn i), setIntegral_const, smul_eq_mul,
    Real.volume_real_Ioc_of_le (cumNormWeight_mono hNonneg hW (Nat.le_succ i.1)),
    cumNormWeight_succ_sub]

end Resampling

/-! ### Section 5: Standard Importance Sampling & Constant-Weight Radon–Nikodym Optimality -/

section RadonNikodymOptimality

/-- Normalized Gibbs posterior probability measure on `ℝ^m` with density
`exp(-F(x)) / ∫ y, exp(-F(y))` against Lebesgue measure. -/
def posteriorMeasure {m : ℕ} (F : EuclideanSpace ℝ (Fin m) → ℝ) :
    Measure (EuclideanSpace ℝ (Fin m)) :=
  volume.withDensity fun x ↦ ENNReal.ofReal (Real.exp (-F x) / ∫ y, Real.exp (-F y))

theorem posteriorMeasure_def {m : ℕ} (F : EuclideanSpace ℝ (Fin m) → ℝ) :
    posteriorMeasure F =
      volume.withDensity fun x ↦ ENNReal.ofReal (Real.exp (-F x) / ∫ y, Real.exp (-F y)) := by rfl

/-- Scalar normalized Gibbs posterior measure on `ℝ` with density
`exp(-F(x)) / ∫ y, exp(-F(y))` against Lebesgue measure. -/
def posteriorMeasureScalar (F : ℝ → ℝ) : Measure ℝ :=
  volume.withDensity fun x ↦ ENNReal.ofReal (Real.exp (-F x) / ∫ y, Real.exp (-F y))

theorem posteriorMeasureScalar_def (F : ℝ → ℝ) :
    posteriorMeasureScalar F =
      volume.withDensity fun x ↦ ENNReal.ofReal (Real.exp (-F x) / ∫ y, Real.exp (-F y)) := by rfl

private lemma isProbabilityMeasure_gibbs {α : Type*} [MeasureSpace α] {F : α → ℝ}
    (hInt : Integrable (fun x ↦ Real.exp (-F x)) volume) (hZ : 0 < ∫ y, Real.exp (-F y)) :
    IsProbabilityMeasure
      (volume.withDensity fun x ↦ ENNReal.ofReal (Real.exp (-F x) / ∫ y, Real.exp (-F y))) := by
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (hInt.div_const _)
      (Eventually.of_forall fun x ↦ div_nonneg (Real.exp_nonneg _) hZ.le),
    integral_div, div_self hZ.ne', ENNReal.ofReal_one]

/-- Whenever `exp(-F)` is Lebesgue integrable on `ℝ^m`, `posteriorMeasure F` is a probability
measure. -/
theorem isProbabilityMeasure_posteriorMeasure {m : ℕ} {F : EuclideanSpace ℝ (Fin m) → ℝ}
    (hInt : Integrable (fun x ↦ Real.exp (-F x)) volume) :
    IsProbabilityMeasure (posteriorMeasure F) :=
  isProbabilityMeasure_gibbs hInt (integral_exp_neg_pos hInt)

/-- Whenever `exp(-F)` is Lebesgue integrable on `ℝ`, `posteriorMeasureScalar F` is a probability
measure. -/
theorem isProbabilityMeasure_posteriorMeasureScalar {F : ℝ → ℝ}
    (hInt : Integrable (fun x ↦ Real.exp (-F x)) volume) :
    IsProbabilityMeasure (posteriorMeasureScalar F) :=
  isProbabilityMeasure_gibbs hInt (integral_exp_neg_scalar_pos hInt)

private lemma map_eq_posterior_of_const_weight {α : Type*} [MeasureSpace α]
    {μRef : Measure α} [IsProbabilityMeasure μRef] {F w : α → ℝ} {X : α → α} {U : Set α} {c k : ℝ}
    (hMeasX : AEMeasurable X μRef) (hUc : μRef Uᶜ = 0)
    (hcPos : 0 < c) (hkPos : 0 < k) (hZPos : 0 < ∫ y, Real.exp (-F y)) (hc : ∀ ξ ∈ U, w ξ = c)
    (hInt1 : ∫ ξ, (1 : ℝ) * w ξ ∂μRef = k * ∫ x, (1 : ℝ) * Real.exp (-F x))
    (hLInt : ∀ g : α → ℝ≥0∞, ∫⁻ ξ, g (X ξ) * ENNReal.ofReal (w ξ) ∂μRef =
      ENNReal.ofReal k * ∫⁻ x, g x * ENNReal.ofReal (Real.exp (-F x))) :
    μRef.map X =
      volume.withDensity fun x ↦ ENNReal.ofReal (Real.exp (-F x) / ∫ y, Real.exp (-F y)) := by
  have hcEq : c = k * ∫ y, Real.exp (-F y) := by
    have hAE : (fun ξ ↦ (1 : ℝ) * w ξ) =ᵐ[μRef] fun _ ↦ c := by
      filter_upwards [mem_ae_iff.mpr hUc] with ξ hξ; rw [one_mul, hc ξ hξ]
    rw [integral_congr_ae hAE, integral_const, probReal_univ, one_smul] at hInt1; simpa using hInt1
  refine Measure.ext fun S hS ↦ ?_
  rw [Measure.map_apply_of_aemeasurable hMeasX hS, withDensity_apply _ hS]
  have hLhs : μRef (X ⁻¹' S) =
      ENNReal.ofReal c⁻¹ * ∫⁻ ξ, S.indicator 1 (X ξ) * ENNReal.ofReal (w ξ) ∂μRef := by
    rw [← lintegral_indicator_one₀ (hMeasX.nullMeasurableSet_preimage hS),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr_ae ?_
    filter_upwards [mem_ae_iff.mpr hUc] with ξ hξ; rw [hc ξ hξ]
    by_cases hMem : X ξ ∈ S
    · have hPre : ξ ∈ X ⁻¹' S := hMem
      rw [Set.indicator_of_mem hPre, Set.indicator_of_mem hMem, Pi.one_apply, Pi.one_apply,
        one_mul, ← ENNReal.ofReal_mul (inv_nonneg.mpr hcPos.le), inv_mul_cancel₀ hcPos.ne',
        ENNReal.ofReal_one]
    · have hPre : ξ ∉ X ⁻¹' S := hMem
      simp [Set.indicator_of_notMem hPre, Set.indicator_of_notMem hMem]
  have hcInv : c⁻¹ * k = (∫ y, Real.exp (-F y))⁻¹ := by rw [hcEq]; field_simp [hkPos.ne', hZPos.ne']
  rw [hLhs, hLInt (S.indicator 1), ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hcPos.le),
    hcInv, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator hS]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : x ∈ S
  · simp only [Set.indicator_of_mem hx, Pi.one_apply, one_mul,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hZPos.le), inv_mul_eq_div]
  · simp [Set.indicator_of_notMem hx]

section VectorOptimality

variable {m : ℕ} {F φ : EuclideanSpace ℝ (Fin m) → ℝ}
  {X : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
  {U : Set (EuclideanSpace ℝ (Fin m))} {c : ℝ}

/-- Constant-weight optimality of implicit sampling on `ℝ^m`: when `implicitWeight φ X` takes a
constant positive value `c` on `U`, the unweighted pushforward proposal `(stdRefMeasure m).map X`
coincides identically with `posteriorMeasure F`. -/
theorem map_stdRefMeasure_eq_posteriorMeasure (hX : IsImplicitSampleMap F φ X U)
    (hcPos : 0 < c) (hc : ∀ ξ ∈ U, implicitWeight φ X ξ = c)
    (hInt : Integrable (fun x ↦ Real.exp (-F x)) volume) :
    (stdRefMeasure m).map X = posteriorMeasure F := by
  have hUcRef : (stdRefMeasure m) Uᶜ = 0 := by
    rw [stdRefMeasure_eq_withDensity]; exact withDensity_absolutelyContinuous _ _ hX.2.1
  exact map_eq_posterior_of_const_weight hX.aemeasurable_stdRefMeasure hUcRef hcPos
    (Real.rpow_pos_of_pos (by positivity) _) (integral_exp_neg_pos hInt) hc
    (integral_implicitWeight_stdRefMeasure hX (fun _ ↦ 1))
    (lintegral_implicitWeight_stdRefMeasure hX)

/-- Constant-weight Radon–Nikodym optimality on `ℝ^m`: when `implicitWeight φ X = c > 0` on `U`,
the Radon–Nikodym derivative of `(stdRefMeasure m).map X` with respect to `posteriorMeasure F`
equals `1` almost everywhere. -/
theorem rnDeriv_map_stdRefMeasure_posteriorMeasure (hX : IsImplicitSampleMap F φ X U)
    (hcPos : 0 < c) (hc : ∀ ξ ∈ U, implicitWeight φ X ξ = c)
    (hInt : Integrable (fun x ↦ Real.exp (-F x)) volume) :
    ((stdRefMeasure m).map X).rnDeriv (posteriorMeasure F) =ᵐ[posteriorMeasure F] 1 := by
  have _ : IsProbabilityMeasure (posteriorMeasure F) := isProbabilityMeasure_posteriorMeasure hInt
  rw [map_stdRefMeasure_eq_posteriorMeasure hX hcPos hc hInt]
  exact Measure.rnDeriv_self (posteriorMeasure F)

/-- Constant-weight hit-rate identity on `ℝ^m`: for any region `S` of posterior mass `p` (in
particular `p = 1 / K` for `K` equiprobable quantile regions), the unweighted implicit proposal
visits `S` with exact probability `p`. -/
theorem map_stdRefMeasure_apply_eq_of_posteriorMeasure_eq (hX : IsImplicitSampleMap F φ X U)
    (hcPos : 0 < c) (hc : ∀ ξ ∈ U, implicitWeight φ X ξ = c)
    (hInt : Integrable (fun x ↦ Real.exp (-F x)) volume)
    {S : Set (EuclideanSpace ℝ (Fin m))} {p : ℝ≥0∞} (hSp : posteriorMeasure F S = p) :
    ((stdRefMeasure m).map X) S = p := by
  rw [map_stdRefMeasure_eq_posteriorMeasure hX hcPos hc hInt, hSp]

end VectorOptimality

/-- Scalar constant-weight optimality: when `implicitWeightScalar φ X = c > 0` on `U`, the
unweighted implicit proposal `(gaussianReal 0 1).map X` equals `posteriorMeasureScalar F`. -/
theorem map_gaussianReal_eq_posteriorMeasureScalar {F φ X : ℝ → ℝ} {U : Set ℝ} {c : ℝ}
    (hX : IsImplicitSampleMapScalar F φ X U)
    (hcPos : 0 < c) (hc : ∀ ξ ∈ U, implicitWeightScalar φ X ξ = c)
    (hInt : Integrable (fun x ↦ Real.exp (-F x)) volume) :
    (gaussianReal 0 1).map X = posteriorMeasureScalar F := by
  have hUcRef : (gaussianReal 0 1) Uᶜ = 0 := by
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero]
    exact withDensity_absolutelyContinuous _ _ hX.2.1
  exact map_eq_posterior_of_const_weight hX.aemeasurable_gaussianReal hUcRef hcPos (by positivity)
    (integral_exp_neg_scalar_pos hInt) hc
    (integral_implicitWeightScalar_gaussianReal hX (fun _ ↦ 1))
    (lintegral_implicitWeightScalar_gaussianReal hX)

/-- Scalar constant-weight Radon–Nikodym optimality: the unweighted implicit proposal has unit
Radon–Nikodym derivative against `posteriorMeasureScalar F` almost everywhere, and assigns exact
mass `1 / K` to every equiprobable posterior quantile interval of mass `1 / K`. -/
theorem rnDeriv_and_quantile_map_gaussianReal_posteriorMeasureScalar
    {F φ X : ℝ → ℝ} {U : Set ℝ} {c : ℝ} (hX : IsImplicitSampleMapScalar F φ X U)
    (hcPos : 0 < c) (hc : ∀ ξ ∈ U, implicitWeightScalar φ X ξ = c)
    (hInt : Integrable (fun x ↦ Real.exp (-F x)) volume) :
    ((gaussianReal 0 1).map X).rnDeriv (posteriorMeasureScalar F) =ᵐ[posteriorMeasureScalar F] 1 ∧
      ∀ (K : ℕ) (S : Set ℝ), posteriorMeasureScalar F S = 1 / (K : ℝ≥0∞) →
        ((gaussianReal 0 1).map X) S = 1 / (K : ℝ≥0∞) := by
  have _ : IsProbabilityMeasure (posteriorMeasureScalar F) :=
    isProbabilityMeasure_posteriorMeasureScalar hInt
  have hEq := map_gaussianReal_eq_posteriorMeasureScalar hX hcPos hc hInt
  exact ⟨hEq ▸ Measure.rnDeriv_self (posteriorMeasureScalar F), fun _ _ hSK ↦ by rw [hEq, hSK]⟩

/-- Standard importance-sampling particle weight `exp(-F(x)) / Q(x)` for a proposal density `Q`. -/
def standardImportanceWeight {α : Type*} (F Q : α → ℝ) (x : α) : ℝ := Real.exp (-F x) / Q x

theorem standardImportanceWeight_def {α : Type*} (F Q : α → ℝ) :
    standardImportanceWeight F Q = fun x ↦ Real.exp (-F x) / Q x := by rfl

@[simp, grind =]
theorem standardImportanceWeight_apply {α : Type*} (F Q : α → ℝ) (x : α) :
    standardImportanceWeight F Q x = Real.exp (-F x) / Q x := by rfl

section ImportanceSampling

variable {α : Type*} [MeasureSpace α] {F Q : α → ℝ}

/-- Exact integrability equivalence for standard importance sampling under a strictly positive
measurable proposal density `Q`. -/
theorem integrable_standardImportanceWeight_iff (hQMeas : Measurable Q) (hQPos : ∀ x, 0 < Q x)
    (ψ : α → ℝ) :
    Integrable (fun x ↦ ψ x * standardImportanceWeight F Q x)
        (volume.withDensity fun x ↦ ENNReal.ofReal (Q x)) ↔
      Integrable (fun x ↦ ψ x * Real.exp (-F x)) volume := by
  rw [integrable_withDensity_iff_integrable_smul' hQMeas.ennreal_ofReal
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integrable_congr (Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [ENNReal.toReal_ofReal (hQPos x).le, standardImportanceWeight_apply, smul_eq_mul]
  have hNe : Q x ≠ 0 := (hQPos x).ne'; field_simp [hNe]

/-- Exact importance-sampling unbiasedness when the proposal density `Q` is measurable and
everywhere strictly positive. -/
theorem integral_standardImportanceWeight (hQMeas : Measurable Q) (hQPos : ∀ x, 0 < Q x)
    (ψ : α → ℝ) :
    ∫ x, ψ x * standardImportanceWeight F Q x ∂(volume.withDensity fun x ↦ ENNReal.ofReal (Q x)) =
      ∫ x, ψ x * Real.exp (-F x) := by
  rw [integral_withDensity_eq_integral_toReal_smul hQMeas.ennreal_ofReal
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [ENNReal.toReal_ofReal (hQPos x).le, standardImportanceWeight_apply, smul_eq_mul]
  have hNe : Q x ≠ 0 := (hQPos x).ne'; field_simp [hNe]

/-- Self-normalized importance-sampling expectation identity for a strictly positive proposal
density `Q` when the partition function `∫ x, exp(-F x)` is strictly positive. -/
theorem selfNormalized_standardImportanceWeight_eq (hQMeas : Measurable Q) (hQPos : ∀ x, 0 < Q x)
    (hZ : 0 < ∫ x, Real.exp (-F x)) (ψ : α → ℝ) :
    0 < ∫ x, standardImportanceWeight F Q x ∂(volume.withDensity fun x ↦ ENNReal.ofReal (Q x)) ∧
      (∫ x, ψ x * standardImportanceWeight F Q x
          ∂(volume.withDensity fun x ↦ ENNReal.ofReal (Q x))) /
        (∫ x, standardImportanceWeight F Q x
          ∂(volume.withDensity fun x ↦ ENNReal.ofReal (Q x))) =
        (∫ x, ψ x * Real.exp (-F x)) / (∫ x, Real.exp (-F x)) := by
  have hOne : standardImportanceWeight F Q = fun x ↦ (1 : ℝ) * standardImportanceWeight F Q x :=
    funext fun _ ↦ by ring
  have hDen : ∫ x, standardImportanceWeight F Q x
      ∂(volume.withDensity fun x ↦ ENNReal.ofReal (Q x)) = ∫ x, Real.exp (-F x) := by
    rw [hOne, integral_standardImportanceWeight hQMeas hQPos (fun _ ↦ 1)]; simp
  exact ⟨by rwa [hDen], by rw [integral_standardImportanceWeight hQMeas hQPos ψ, hDen]⟩

end ImportanceSampling

end RadonNikodymOptimality

/-! ### Section 6: `$U$`-Shaped Functions, Substitute Compensation & Discrepancy Note 4 -/

section UShapedAndSubstitute

/-- A scalar function `F : ℝ → ℝ` is `$U$`-shaped about `z` if it is continuous, strictly
decreasing on `(-∞, z]`, strictly increasing on `[z, +∞)`, and coercive at `±∞`. -/
def IsUShapedScalar (F : ℝ → ℝ) (z : ℝ) : Prop :=
  Continuous F ∧ StrictAntiOn F (Set.Iic z) ∧ StrictMonoOn F (Set.Ici z) ∧
    Tendsto F atBot atTop ∧ Tendsto F atTop atTop

theorem isUShapedScalar_def (F : ℝ → ℝ) (z : ℝ) :
    IsUShapedScalar F z = (Continuous F ∧ StrictAntiOn F (Set.Iic z) ∧
      StrictMonoOn F (Set.Ici z) ∧ Tendsto F atBot atTop ∧ Tendsto F atTop atTop) := by rfl

@[simp, grind =]
theorem isUShapedScalar_iff (F : ℝ → ℝ) (z : ℝ) :
    IsUShapedScalar F z ↔ Continuous F ∧ StrictAntiOn F (Set.Iic z) ∧
      StrictMonoOn F (Set.Ici z) ∧ Tendsto F atBot atTop ∧ Tendsto F atTop atTop := by rfl

section ScalarUShaped

variable {F : ℝ → ℝ} {z x : ℝ}

/-- Strict global minimality of `z` for any scalar `$U$`-shaped function `F`. -/
theorem IsUShapedScalar.strict_gt_of_ne (h : IsUShapedScalar F z) (hx : x ≠ z) : F z < F x :=
  (lt_or_gt_of_ne hx).elim (fun hlt ↦ h.2.1 hlt.le le_rfl hlt) (fun hgt ↦ h.2.2.1 le_rfl hgt.le hgt)

/-- The base point `z` of `IsUShapedScalar F z` is a global minimizer on `ℝ`. -/
theorem IsUShapedScalar.isMinOn_univ (h : IsUShapedScalar F z) : IsMinOn F Set.univ z := fun y _ ↦
  (eq_or_ne y z).elim (fun hEq ↦ hEq ▸ le_rfl) (fun hNe ↦ (h.strict_gt_of_ne hNe).le)

/-- Uniqueness of the center `z` for a scalar `$U$`-shaped function `F`. -/
theorem IsUShapedScalar.eq_of_isUShapedScalar {z₁ z₂ : ℝ}
    (h₁ : IsUShapedScalar F z₁) (h₂ : IsUShapedScalar F z₂) : z₁ = z₂ := by
  by_contra hNe; linarith [h₁.strict_gt_of_ne (Ne.symm hNe), h₂.strict_gt_of_ne hNe]

/-- Any global minimizer of a scalar `$U$`-shaped function `F` equals `z`. -/
theorem IsUShapedScalar.eq_of_isMinOn_univ (h : IsUShapedScalar F z) (hx : IsMinOn F Set.univ x) :
    x = z := by
  by_contra hNe; exact not_lt_of_ge (hx (mem_univ z)) (h.strict_gt_of_ne hNe)

end ScalarUShaped

/-- A multidimensional function `F : ℝ^m → ℝ` is `$U$`-shaped about `z` if every unit-speed line
section `t ↦ F(z + t • u)` (`‖u‖ = 1`) through `z` is `$U$`-shaped in the scalar sense at `0`. -/
def IsUShapedVec {m : ℕ} (F : EuclideanSpace ℝ (Fin m) → ℝ)
    (z : EuclideanSpace ℝ (Fin m)) : Prop :=
  ∀ u : EuclideanSpace ℝ (Fin m), ‖u‖ = 1 → IsUShapedScalar (fun t : ℝ ↦ F (z + t • u)) 0

theorem isUShapedVec_def {m : ℕ} (F : EuclideanSpace ℝ (Fin m) → ℝ)
    (z : EuclideanSpace ℝ (Fin m)) :
    IsUShapedVec F z = (∀ u : EuclideanSpace ℝ (Fin m), ‖u‖ = 1 →
      IsUShapedScalar (fun t : ℝ ↦ F (z + t • u)) 0) := by rfl

@[simp, grind =]
theorem isUShapedVec_iff {m : ℕ} (F : EuclideanSpace ℝ (Fin m) → ℝ)
    (z : EuclideanSpace ℝ (Fin m)) :
    IsUShapedVec F z ↔ ∀ u : EuclideanSpace ℝ (Fin m), ‖u‖ = 1 →
      IsUShapedScalar (fun t : ℝ ↦ F (z + t • u)) 0 := by rfl

section VecUShaped

variable {m : ℕ} {F : EuclideanSpace ℝ (Fin m) → ℝ} {z x : EuclideanSpace ℝ (Fin m)}

/-- Strict global minimality of `z` for any multidimensional `$U$`-shaped function `F`. -/
theorem IsUShapedVec.strict_gt_of_ne (h : IsUShapedVec F z) (hx : x ≠ z) : F z < F x := by
  have hNormPos : 0 < ‖x - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  let u : EuclideanSpace ℝ (Fin m) := ‖x - z‖⁻¹ • (x - z)
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hNormPos),
      inv_mul_cancel₀ hNormPos.ne']
  have hAtT : z + ‖x - z‖ • u = x := by simp [u, smul_smul, mul_inv_cancel₀ hNormPos.ne']
  simpa [hAtT] using (h u hu).strict_gt_of_ne hNormPos.ne'

/-- The base point `z` of `IsUShapedVec F z` is the unique global minimizer of `F` on `ℝ^m`. -/
theorem IsUShapedVec.isMinOn_univ (h : IsUShapedVec F z) : IsMinOn F Set.univ z := fun y _ ↦
  (eq_or_ne y z).elim (fun hEq ↦ hEq ▸ le_rfl) (fun hNe ↦ (h.strict_gt_of_ne hNe).le)

/-- Uniqueness of the global minimizer `z` for a multidimensional `$U$`-shaped function `F`. -/
theorem IsUShapedVec.eq_of_isUShapedVec {z₁ z₂ : EuclideanSpace ℝ (Fin m)}
    (h₁ : IsUShapedVec F z₁) (h₂ : IsUShapedVec F z₂) : z₁ = z₂ := by
  by_contra hNe; linarith [h₁.strict_gt_of_ne (Ne.symm hNe), h₂.strict_gt_of_ne hNe]

end VecUShaped

/-- Unbiased substitute compensation `φ(x) = φ₀ + F(x) - F₀(x)` converting an implicit solver for
`F₀(X) - φ₀ = ‖ξ‖² / 2` into an exact implicit solver for `F`. -/
def substitutePhi {α : Type*} (φ₀ : ℝ) (F F₀ : α → ℝ) (x : α) : ℝ := φ₀ + F x - F₀ x

theorem substitutePhi_def {α : Type*} (φ₀ : ℝ) (F F₀ : α → ℝ) :
    substitutePhi φ₀ F F₀ = fun x ↦ φ₀ + F x - F₀ x := by rfl

@[simp, grind =]
theorem substitutePhi_apply {α : Type*} (φ₀ : ℝ) (F F₀ : α → ℝ) (x : α) :
    substitutePhi φ₀ F F₀ x = φ₀ + F x - F₀ x := by rfl

/-- Sign-flipped expression `φ₀ + F₀(x) - F(x)` written in prose for substitute compensation. -/
def paperBiasedSubstitutePhi {α : Type*} (φ₀ : ℝ) (F F₀ : α → ℝ) (x : α) : ℝ := φ₀ + F₀ x - F x

theorem paperBiasedSubstitutePhi_def {α : Type*} (φ₀ : ℝ) (F F₀ : α → ℝ) :
    paperBiasedSubstitutePhi φ₀ F F₀ = fun x ↦ φ₀ + F₀ x - F x := by rfl

@[simp, grind =]
theorem paperBiasedSubstitutePhi_apply {α : Type*} (φ₀ : ℝ) (F F₀ : α → ℝ) (x : α) :
    paperBiasedSubstitutePhi φ₀ F F₀ x = φ₀ + F₀ x - F x := by rfl

/-- If `X` is an implicit sampling map for a substitute potential `F₀` with constant additive
offset `φ₀`, then compensating via `substitutePhi φ₀ F F₀ (X ξ)` yields a genuine
`IsImplicitSampleMap` for the target potential `F`. -/
theorem IsImplicitSampleMap.of_substitute {m : ℕ}
    {F F₀ : EuclideanSpace ℝ (Fin m) → ℝ} {φ₀ : ℝ}
    {X : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin m))} (hX₀ : IsImplicitSampleMap F₀ (fun _ ↦ φ₀) X U) :
    IsImplicitSampleMap F (fun ξ ↦ substitutePhi φ₀ F F₀ (X ξ)) X U := by
  rcases hX₀ with ⟨hOpen, hUc, hImgc, hInj, hDiff, hEq₀⟩
  refine ⟨hOpen, hUc, hImgc, hInj, hDiff, fun ξ hξ ↦ ?_⟩
  dsimp only; rw [substitutePhi_apply]; linarith [hEq₀ ξ hξ]

/-- Scalar counterpart of `IsImplicitSampleMap.of_substitute`: compensating via
`substitutePhi φ₀ F F₀ (X ξ)` turns a scalar implicit sampling map for `F₀` into an exact scalar
implicit sampling map for `F`. -/
theorem IsImplicitSampleMapScalar.of_substitute {F F₀ : ℝ → ℝ} {φ₀ : ℝ} {X : ℝ → ℝ} {U : Set ℝ}
    (hX₀ : IsImplicitSampleMapScalar F₀ (fun _ ↦ φ₀) X U) :
    IsImplicitSampleMapScalar F (fun ξ ↦ substitutePhi φ₀ F F₀ (X ξ)) X U := by
  rcases hX₀ with ⟨hOpen, hUc, hImgc, hInj, hDiff, hEq₀⟩
  refine ⟨hOpen, hUc, hImgc, hInj, hDiff, fun ξ hξ ↦ ?_⟩
  dsimp only; rw [substitutePhi_apply]; linarith [hEq₀ ξ hξ]

/-- Concrete Gaussian counterexample for the substitute compensation sign: with quadratic
substitute `F₀(x) = x² / 2`, shifted quadratic target `F(x) = (x - 1)² / 2`, `φ₀ = 0`, and exact
solver `X(ξ) = ξ`, the prose formula `paperBiasedSubstitutePhi 0 F F₀` produces self-normalized
mean `-1`, whereas the true posterior mean of `F` (achieved by `substitutePhi 0 F F₀`) is `+1`. -/
theorem paperBiasedSubstitutePhi_biased_counterexample :
    let F₀ : ℝ → ℝ := fun x ↦ x ^ 2 / 2
    let F : ℝ → ℝ := fun x ↦ (x - 1) ^ 2 / 2
    IsImplicitSampleMapScalar F₀ (fun _ ↦ 0) id Set.univ ∧
      Integrable (fun x ↦ x * Real.exp (-F x)) volume ∧
      (∫ x, x * Real.exp (-F x)) / (∫ x, Real.exp (-F x)) = 1 ∧
      (∫ ξ, ξ * implicitWeightScalar (substitutePhi 0 F F₀) id ξ ∂(gaussianReal 0 1)) /
          (∫ ξ, implicitWeightScalar (substitutePhi 0 F F₀) id ξ ∂(gaussianReal 0 1)) = 1 ∧
      (∫ ξ, ξ * implicitWeightScalar (paperBiasedSubstitutePhi 0 F F₀) id ξ ∂(gaussianReal 0 1)) /
          (∫ ξ, implicitWeightScalar (paperBiasedSubstitutePhi 0 F F₀) id ξ ∂(gaussianReal 0 1)) =
        -1 := by
  dsimp only
  let F₀ : ℝ → ℝ := fun x ↦ x ^ 2 / 2
  let F : ℝ → ℝ := fun x ↦ (x - 1) ^ 2 / 2
  have hMap₀ : IsImplicitSampleMapScalar F₀ (fun _ ↦ 0) id Set.univ :=
    IsImplicitSampleMapScalar.of_univ Function.bijective_id differentiable_id
      (fun ξ ↦ by simp [F₀])
  obtain ⟨hIntPos1, hIntPosId, hValPos1, hValPosId⟩ := gaussian_shifted_integrals 1
  obtain ⟨_, _, hValNeg1, hValNegId⟩ := gaussian_shifted_integrals (-1)
  have hSqrtNe : √(2 * Real.pi) ≠ 0 := by positivity
  have hTrueMean : (∫ x, x * Real.exp (-F x)) / (∫ x, Real.exp (-F x)) = 1 := by
    change (∫ x : ℝ, x * Real.exp (-((x - 1) ^ 2 / 2))) /
      (∫ x : ℝ, Real.exp (-((x - 1) ^ 2 / 2))) = 1
    rw [hValPosId, hValPos1, one_mul, div_self hSqrtNe]
  have hSub := hMap₀.of_substitute (F := F)
  have hGoodSub : (∫ ξ, ξ * implicitWeightScalar (substitutePhi 0 F F₀) id ξ ∂(gaussianReal 0 1)) /
      (∫ ξ, implicitWeightScalar (substitutePhi 0 F F₀) id ξ ∂(gaussianReal 0 1)) = 1 := by
    simpa [Function.comp_def, hTrueMean] using
      (selfNormalized_implicitWeightScalar_eq hSub hIntPos1 id).2
  refine ⟨hMap₀, hIntPosId, hTrueMean, hGoodSub, ?_⟩
  have hWeightBad : ∀ ξ : ℝ, gaussianPDFReal 0 1 ξ *
      implicitWeightScalar (paperBiasedSubstitutePhi 0 F F₀) id ξ =
      (√(2 * Real.pi))⁻¹ * Real.exp 1 * Real.exp (-((ξ - (-1)) ^ 2 / 2)) := fun ξ ↦ by
    rw [TauCeti.Probability.gaussianPDFReal_zero_one, implicitWeightScalar_apply,
      implicitJacobianScalar_apply, deriv_id ξ, abs_one, mul_one, paperBiasedSubstitutePhi_apply]
    dsimp [F₀, F]; rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]; congr 2; ring
  have hNum : (∫ ξ, ξ * implicitWeightScalar (paperBiasedSubstitutePhi 0 F F₀) id ξ
      ∂(gaussianReal 0 1)) = -((√(2 * Real.pi))⁻¹ * Real.exp 1 * √(2 * Real.pi)) := by
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
    have hRw : (fun x ↦ gaussianPDFReal 0 1 x •
        (x * implicitWeightScalar (paperBiasedSubstitutePhi 0 F F₀) id x)) =
        fun x ↦ ((√(2 * Real.pi))⁻¹ * Real.exp 1) * (x * Real.exp (-((x - (-1)) ^ 2 / 2))) :=
      funext fun x ↦ by
        rw [smul_eq_mul, ← mul_assoc, mul_comm (gaussianPDFReal 0 1 x) x, mul_assoc, hWeightBad x]
        ring
    rw [hRw, integral_const_mul, hValNegId]; ring
  have hDen : (∫ ξ, implicitWeightScalar (paperBiasedSubstitutePhi 0 F F₀) id ξ
      ∂(gaussianReal 0 1)) = (√(2 * Real.pi))⁻¹ * Real.exp 1 * √(2 * Real.pi) := by
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
    have hRw : (fun x ↦ gaussianPDFReal 0 1 x •
        implicitWeightScalar (paperBiasedSubstitutePhi 0 F F₀) id x) =
        fun x ↦ ((√(2 * Real.pi))⁻¹ * Real.exp 1) * Real.exp (-((x - (-1)) ^ 2 / 2)) :=
      funext fun x ↦ by simpa [smul_eq_mul] using hWeightBad x
    rw [hRw, integral_const_mul, hValNeg1]
  rw [hNum, hDen, neg_div, div_self (by positivity)]

end UShapedAndSubstitute

end Papers.arxiv_1005_4002
