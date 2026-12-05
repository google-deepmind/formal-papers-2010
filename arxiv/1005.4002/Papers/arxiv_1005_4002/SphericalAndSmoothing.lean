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

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.QuadraticForm

/-!
# High-Dimensional Spherical Concentration and Single-Step Backward Smoothing

Formalizes the multidimensional isotropic trace ansatz, high-dimensional spherical concentration
analysis, and single-step backward smoothing under standard Lean axioms:

1. **Spherical unit-vector moments and trace expectation** (`SphericalMoments`): almost-sure
   normalization of `unitDir ξ = ‖ξ‖⁻¹ • ξ` under `stdRefMeasure m` (`0 < m`), coordinate
   covariance `𝔼[η_i η_j] = δ_{ij} / m`, and `𝔼[⟪η, A η⟫] = \mathrm{trace}(A) / m`.
2. **Isotropic trace transformation, constant Jacobian, and halved compensation**
   (`IsotropicTraceMap`): `quadShiftedF`, `isotropicTraceMap`, Jacobian `(traceAvg A) ^ (-m / 2)`,
   `isImplicitSampleMap_isotropicTraceMap` with halved `isotropicCompensatedPhi`, self-normalized
   unbiasedness, and `paperUnhalvedIsotropicPhi_counterexample`.
3. **Spherical fourth moments, exact variance, and weak law of large numbers**
   (`SphericalFourthMomentsAndWLLN`): `𝔼[η_i⁴] = 3 / (m (m + 2))`,
   `𝔼[η_i² η_j²] = 1 / (m (m + 2))` (`i ≠ j`), exact quadratic-form variance
   `2 / (m (m + 2)) * (\mathrm{trace}(A²) - \mathrm{trace}(A)² / m)`, Chebyshev tail bounds, and
   `⟪η, A_n η⟫ - Λ_n → 0` in probability.
4. **Single-step backward smoothing** (`BackwardSmoothing`): `backwardUnnormPDF`,
   `backwardSmoothPotential`, `backwardCondPDF`, three-step Markov conditioning identity,
   `selfNormalized_backwardSmoothPotential_eq`, and `backwardUnnormPDF_euler_pos_and_integrable`.

## Main declarations

* `unitDir`, `traceAvg`, `integral_unitDir_mul_stdRefMeasure`,
  `integral_unitDir_quadForm_stdRefMeasure`, `integrable_unitDir_quadForm_stdRefMeasure`.
* `quadShiftedF`, `isotropicTraceMap`, `isotropicCompensatedPhi`, `paperUnhalvedIsotropicPhi`,
  `isUShapedVec_quadShiftedF`, `isotropicTraceMap_polar_identities`,
  `implicitJacobian_isotropicTraceMap`, `isImplicitSampleMap_isotropicTraceMap`,
  `selfNormalized_isotropicTraceMap_eq`, `paperUnhalvedIsotropicPhi_counterexample`.
* `integral_unitDir_pow_four_stdRefMeasure`, `integral_unitDir_sq_mul_sq_stdRefMeasure`,
  `integral_sq_unitDir_quadForm_sub_traceAvg`, `prob_unitDir_quadForm_sub_traceAvg_le`,
  `tendsto_prob_unitDir_quadForm_sub_traceAvg`, `tendsto_prob_unitDir_quadForm_of_trace_sq_le`.
* `backwardUnnormPDF`, `backwardSmoothPotential`, `backwardCondPDF`, `threeStepMarkovJointPDF`,
  `threeStepMarkov_condPDF_eq_backwardCondPDF`, `integral_backwardCondPDF`,
  `selfNormalized_backwardSmoothPotential_eq`, `backwardUnnormPDF_euler_pos_and_integrable`.

## Source correspondence

* `CMT10.tex` (`arXiv:1005.4002v1`), Section 3, Equations (7)–(9)
  (lines 364–402), and Section 4 (lines 410–436).

## Formalization Notes

* In `arXiv:1005.4002v1`, Section 3 (Equations (7)–(9), line 397), because
  `F(X) - φ_min = ‖ξ‖² / 2` is multiplied by `2` to form `yᵀ A y = ‖ξ‖²` (Equation (7)), replacing
  `λ² (ηᵀ A η) = ‖ξ‖²` (Equation (8)) by `λ² Λ = ‖ξ‖²` (Equation (9)) requires adding
  `(1 / 2) λ² (ηᵀ A η - Λ)` to `φ_min` (`isotropicCompensatedPhi`). Omitting `1 / 2`
  (`paperUnhalvedIsotropicPhi`) breaks `F(X) - φ = ‖ξ‖² / 2` and can yield a non-integrable
  particle weight under `stdRefMeasure m` (`paperUnhalvedIsotropicPhi_counterexample`).
-/

public section

noncomputable section

open Function MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal RealInnerProductSpace Matrix

namespace Papers.arxiv_1005_4002

/-! ### Section 1: High-Dimensional Spherical Unit-Vector Moments & Trace Expectation -/

section SphericalMoments

/-- Radial unit-direction vector `‖ξ‖⁻¹ • ξ` on `ℝ^m` (taking value `0` at `ξ = 0`). -/
def unitDir {m : ℕ} (ξ : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) := ‖ξ‖⁻¹ • ξ

theorem unitDir_def {m : ℕ} :
    unitDir (m := m) = fun ξ : EuclideanSpace ℝ (Fin m) ↦ ‖ξ‖⁻¹ • ξ := by rfl

@[simp, grind =]
theorem unitDir_apply {m : ℕ} (ξ : EuclideanSpace ℝ (Fin m)) : unitDir ξ = ‖ξ‖⁻¹ • ξ := by rfl

/-- Coordinate formula `(unitDir ξ) i = ‖ξ‖⁻¹ * ξ i`. -/
theorem unitDir_coord {m : ℕ} (ξ : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    unitDir ξ i = ‖ξ‖⁻¹ * ξ i := by simp [unitDir_apply]

/-- Normalized trace `\mathrm{trace}(A) / m` of an `m × m` real matrix `A`. -/
def traceAvg {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) : ℝ := A.trace / m

theorem traceAvg_def {m : ℕ} :
    traceAvg (m := m) = fun A : Matrix (Fin m) (Fin m) ℝ ↦ A.trace / m := by rfl

@[simp, grind =]
theorem traceAvg_apply {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) : traceAvg A = A.trace / m := by rfl

/-- For every nonzero vector `ξ ∈ ℝ^m`, `unitDir ξ` has unit Euclidean norm. -/
theorem norm_unitDir_of_ne_zero {m : ℕ} {ξ : EuclideanSpace ℝ (Fin m)} (hξ : ξ ≠ 0) :
    ‖unitDir ξ‖ = 1 := by
  have hPos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  rw [unitDir_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hPos),
    inv_mul_cancel₀ hPos.ne']

/-- For every `ξ ∈ ℝ^m`, the Euclidean norm of `unitDir ξ` is at most `1`. -/
theorem norm_unitDir_le_one {m : ℕ} (ξ : EuclideanSpace ℝ (Fin m)) : ‖unitDir ξ‖ ≤ 1 := by
  by_cases hξ : ξ = 0
  · simp [hξ]
  · exact (norm_unitDir_of_ne_zero hξ).le

/-- Every coordinate of `unitDir ξ` has absolute value at most `1`. -/
theorem abs_unitDir_coord_le_one {m : ℕ} (ξ : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    |unitDir ξ i| ≤ 1 :=
  (Real.norm_eq_abs (unitDir ξ i) ▸ PiLp.norm_apply_le (unitDir ξ) i).trans (norm_unitDir_le_one ξ)

/-- Measurability of the radial unit-direction map `unitDir` on `ℝ^m`. -/
@[fun_prop]
theorem measurable_unitDir {m : ℕ} :
    Measurable (unitDir : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) := by
  rw [unitDir_def]; fun_prop

/-- Measurability of each coordinate `ξ ↦ unitDir ξ i` on `ℝ^m`. -/
@[fun_prop]
theorem measurable_unitDir_coord {m : ℕ} (i : Fin m) :
    Measurable (fun ξ : EuclideanSpace ℝ (Fin m) ↦ unitDir ξ i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).measurable.comp measurable_unitDir

/-- Polar ansatz equivalence for the quadratic level-set equation: for `ξ ≠ 0` and `y = λ • η` with
`η = unitDir ξ`, `⟪y, A y⟫ = ‖ξ‖²` holds if and only if `λ² * ⟪η, A η⟫ = ‖ξ‖²`. -/
theorem inner_polar_unitDir_eq_norm_sq_iff {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    {ξ : EuclideanSpace ℝ (Fin m)} (lam : ℝ) :
    ⟪lam • unitDir ξ, A.toEuclideanLin (lam • unitDir ξ)⟫ = ‖ξ‖ ^ 2 ↔
      lam ^ 2 * ⟪unitDir ξ, A.toEuclideanLin (unitDir ξ)⟫ = ‖ξ‖ ^ 2 := by
  rw [map_smul, real_inner_smul_left, real_inner_smul_right]; ring_nf

/-- In positive dimension `0 < m`, the origin `{0}` has measure zero under `stdRefMeasure m`. -/
theorem stdRefMeasure_singleton_zero {m : ℕ} (hm : 0 < m) :
    (stdRefMeasure m) ({0} : Set (EuclideanSpace ℝ (Fin m))) = 0 := by
  let i₀ : Fin m := ⟨0, hm⟩
  have _ : Nontrivial (EuclideanSpace ℝ (Fin m)) := ⟨0, EuclideanSpace.single i₀ (1 : ℝ), fun h ↦ by
    have hEval := congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ v i₀) h; simp at hEval⟩
  rw [stdRefMeasure_eq_withDensity]
  exact withDensity_absolutelyContinuous _ _ (measure_singleton (0 : EuclideanSpace ℝ (Fin m)))

/-- For `0 < m`, a standard Gaussian draw `ξ` is nonzero almost everywhere under
`stdRefMeasure m`. -/
theorem ae_ne_zero_stdRefMeasure {m : ℕ} (hm : 0 < m) : ∀ᵐ ξ ∂(stdRefMeasure m), ξ ≠ 0 := by
  rw [ae_iff]
  have hCompl : {ξ : EuclideanSpace ℝ (Fin m) | ¬ ξ ≠ 0} = {0} := by ext ξ; simp
  rw [hCompl]; exact stdRefMeasure_singleton_zero hm

/-- For `0 < m`, `‖unitDir ξ‖ = 1` holds almost everywhere under `stdRefMeasure m`. -/
theorem ae_norm_unitDir_stdRefMeasure {m : ℕ} (hm : 0 < m) :
    ∀ᵐ ξ ∂(stdRefMeasure m), ‖unitDir ξ‖ = 1 := by
  filter_upwards [ae_ne_zero_stdRefMeasure hm] with ξ hξ using norm_unitDir_of_ne_zero hξ

/-- For `0 < m`, the sum of squared coordinates `∑ i, (unitDir ξ i)²` equals `1` almost everywhere
under `stdRefMeasure m`. -/
theorem ae_sum_sq_unitDir_stdRefMeasure {m : ℕ} (hm : 0 < m) :
    ∀ᵐ ξ ∂(stdRefMeasure m), ∑ i : Fin m, (unitDir ξ i) ^ 2 = 1 := by
  filter_upwards [ae_norm_unitDir_stdRefMeasure hm] with ξ hξ
  rw [← EuclideanSpace.real_norm_sq_eq, hξ, one_pow]

/-! #### Orthogonal symmetries of `stdRefMeasure m` -/

private lemma integrable_sum_of_integrable {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a u ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (by simp)).add (ih fun i hi ↦ hf i (by simp [hi]))

private lemma integral_finset_sum_aux {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a u ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (hf a (by simp))
      (integrable_sum_of_integrable u fun i hi ↦ hf i (by simp [hi])),
      ih fun i hi ↦ hf i (by simp [hi])]

private lemma mul_le_one_of_nonneg {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb1 : b ≤ 1) : a * b ≤ 1 := by nlinarith

private def singleSignFlipLIE {m : ℕ} (k : Fin m) :
    EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m) where
  toFun ξ := WithLp.toLp 2 fun r : Fin m ↦ if r = k then -ξ r else ξ r
  map_add' x y := by ext r; dsimp; split_ifs <;> ring
  map_smul' c x := by ext r; dsimp; split_ifs <;> ring
  invFun ξ := WithLp.toLp 2 fun r : Fin m ↦ if r = k then -ξ r else ξ r
  left_inv ξ := by ext r; dsimp; split_ifs <;> ring
  right_inv ξ := by ext r; dsimp; split_ifs <;> ring
  norm_map' ξ := by
    let η : EuclideanSpace ℝ (Fin m) :=
      WithLp.toLp 2 fun r : Fin m ↦ if r = k then -ξ r else ξ r
    have hSq : ‖η‖ ^ 2 = ‖ξ‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      change (if r = k then -ξ r else ξ r) ^ 2 = (ξ r) ^ 2; split_ifs <;> ring
    change ‖η‖ = ‖ξ‖; nlinarith [norm_nonneg η, norm_nonneg ξ]

private lemma unitDir_singleSignFlipLIE {m : ℕ} (k : Fin m) (ξ : EuclideanSpace ℝ (Fin m))
    (r : Fin m) :
    unitDir (singleSignFlipLIE k ξ) r = if r = k then -(unitDir ξ r) else unitDir ξ r := by
  rw [unitDir_coord, (singleSignFlipLIE k).norm_map]
  change ‖ξ‖⁻¹ * (if r = k then -ξ r else ξ r) = if r = k then -(unitDir ξ r) else unitDir ξ r
  rw [unitDir_coord]; split_ifs <;> ring

private def coordSwapLIE {m : ℕ} (i j : Fin m) :
    EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i j)

private lemma integral_stdRefMeasure_comp_lie {m : ℕ}
    (e : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m))
    {g : EuclideanSpace ℝ (Fin m) → ℝ} (hg : Measurable g) :
    ∫ ξ, g (e ξ) ∂(stdRefMeasure m) = ∫ ξ, g ξ ∂(stdRefMeasure m) := by
  have hMap : (stdRefMeasure m).map e = stdRefMeasure m := by
    rw [stdRefMeasure_def]; exact stdGaussian_map e
  calc ∫ ξ, g (e ξ) ∂(stdRefMeasure m)
        = ∫ η, g η ∂((stdRefMeasure m).map e) :=
          (integral_map e.continuous.measurable.aemeasurable hg.aestronglyMeasurable).symm
    _ = ∫ ξ, g ξ ∂(stdRefMeasure m) := by rw [hMap]

private lemma unitDir_coordSwapLIE {m : ℕ} (i j : Fin m) (ξ : EuclideanSpace ℝ (Fin m))
    (r : Fin m) : unitDir (coordSwapLIE i j ξ) r = unitDir ξ (Equiv.swap i j r) := by
  rw [unitDir_coord, (coordSwapLIE i j).norm_map, unitDir_coord]; rfl

private lemma integrable_unitDir_Bounded {m : ℕ} {g : EuclideanSpace ℝ (Fin m) → ℝ}
    (hgMeas : Measurable g) {C : ℝ} (hBound : ∀ ξ, |g ξ| ≤ C) :
    Integrable g (stdRefMeasure m) :=
  Integrable.of_bound hgMeas.aestronglyMeasurable C
    (Eventually.of_forall fun ξ ↦ by rw [Real.norm_eq_abs]; exact hBound ξ)

private lemma integral_unitDir_mul_of_ne {m : ℕ} {i j : Fin m} (hij : i ≠ j) :
    ∫ ξ, unitDir ξ i * unitDir ξ j ∂(stdRefMeasure m) = 0 := by
  have hMeas : Measurable fun ξ : EuclideanSpace ℝ (Fin m) ↦ unitDir ξ i * unitDir ξ j := by
    fun_prop
  have hSym := integral_stdRefMeasure_comp_lie (singleSignFlipLIE i) hMeas
  have hNeg : (fun ξ : EuclideanSpace ℝ (Fin m) ↦
      unitDir (singleSignFlipLIE i ξ) i * unitDir (singleSignFlipLIE i ξ) j) =
      fun ξ ↦ -(unitDir ξ i * unitDir ξ j) := by
    ext ξ; rw [unitDir_singleSignFlipLIE, unitDir_singleSignFlipLIE, ite_eq_left rfl,
      ite_eq_right hij.symm]; ring
  rw [hNeg, integral_neg] at hSym; linarith

private lemma integral_unitDir_pow_eq_swap {m : ℕ} (i j : Fin m) (p : ℕ) :
    ∫ ξ, (unitDir ξ i) ^ p ∂(stdRefMeasure m) = ∫ ξ, (unitDir ξ j) ^ p ∂(stdRefMeasure m) := by
  have hMeas : Measurable fun ξ : EuclideanSpace ℝ (Fin m) ↦ (unitDir ξ i) ^ p := by fun_prop
  rw [← integral_stdRefMeasure_comp_lie (coordSwapLIE i j) hMeas]
  refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
  dsimp only; rw [unitDir_coordSwapLIE, Equiv.swap_apply_left]

/-- Exact spherical coordinate covariance under `stdRefMeasure m` (`0 < m`):
`∫ ξ, unitDir ξ i * unitDir ξ j ∂(stdRefMeasure m) = if i = j then 1 / m else 0`. -/
theorem integral_unitDir_mul_stdRefMeasure {m : ℕ} (hm : 0 < m) (i j : Fin m) :
    ∫ ξ, unitDir ξ i * unitDir ξ j ∂(stdRefMeasure m) = if i = j then (1 : ℝ) / m else 0 := by
  by_cases hij : i = j
  · subst hij; rw [ite_eq_left rfl]
    have hIntSq : ∀ k : Fin m,
        Integrable (fun ξ : EuclideanSpace ℝ (Fin m) ↦ (unitDir ξ k) ^ 2) (stdRefMeasure m) :=
      fun k ↦ integrable_unitDir_Bounded (by fun_prop) fun ξ ↦ by
        rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (abs_unitDir_coord_le_one ξ k)
    have hSumOne : ∑ k : Fin m, ∫ ξ, (unitDir ξ k) ^ 2 ∂(stdRefMeasure m) = 1 := by
      rw [← integral_finset_sum_aux _ fun k _ ↦ hIntSq k,
        integral_congr_ae (ae_sum_sq_unitDir_stdRefMeasure hm)]; simp
    have hEqAll : ∀ k : Fin m, ∫ ξ, (unitDir ξ k) ^ 2 ∂(stdRefMeasure m) =
        ∫ ξ, (unitDir ξ i) ^ 2 ∂(stdRefMeasure m) := fun k ↦ integral_unitDir_pow_eq_swap k i 2
    simp_rw [hEqAll, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hSumOne
    have hmNe : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    have hSqEq : (fun ξ : EuclideanSpace ℝ (Fin m) ↦ unitDir ξ i * unitDir ξ i) =
        fun ξ ↦ (unitDir ξ i) ^ 2 := funext fun _ ↦ (sq _).symm
    rw [hSqEq]; exact eq_div_of_mul_eq hmNe (by linarith)
  · rw [ite_eq_right hij]; exact integral_unitDir_mul_of_ne hij

/-- Corollary for diagonal second moments: `∫ ξ, (unitDir ξ i)² ∂(stdRefMeasure m) = 1 / m` when
`0 < m`. -/
theorem integral_unitDir_sq_stdRefMeasure {m : ℕ} (hm : 0 < m) (i : Fin m) :
    ∫ ξ, (unitDir ξ i) ^ 2 ∂(stdRefMeasure m) = (1 : ℝ) / m := by
  have h := integral_unitDir_mul_stdRefMeasure hm i i
  rw [ite_eq_left rfl] at h; simpa [sq] using h

private lemma inner_toEuclideanLin_eq_sum {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (u v : EuclideanSpace ℝ (Fin m)) :
    ⟪u, A.toEuclideanLin v⟫ = ∑ i : Fin m, ∑ j : Fin m, A i j * (u i * v j) := by
  rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hApply : (A.toEuclideanLin v) i = ∑ j : Fin m, A i j * v j := by
    simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  rw [hApply, RCLike.inner_apply, conj_trivial, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Expected quadratic form on the Gaussian unit sphere (`0 < m`): for any real `m × m` matrix `A`
(not necessarily symmetric), `∫ ξ, ⟪unitDir ξ, A.toEuclideanLin (unitDir ξ)⟫ ∂(stdRefMeasure m) =
traceAvg A`. -/
theorem integral_unitDir_quadForm_stdRefMeasure {m : ℕ} (hm : 0 < m)
    (A : Matrix (Fin m) (Fin m) ℝ) :
    ∫ ξ, ⟪unitDir ξ, A.toEuclideanLin (unitDir ξ)⟫ ∂(stdRefMeasure m) = traceAvg A := by
  have hIntPair : ∀ i j : Fin m,
      Integrable (fun ξ : EuclideanSpace ℝ (Fin m) ↦ A i j * (unitDir ξ i * unitDir ξ j))
        (stdRefMeasure m) := fun i j ↦
    (integrable_unitDir_Bounded (by fun_prop) fun ξ ↦ by
      rw [abs_mul]
      exact mul_le_one_of_nonneg (abs_nonneg _) (abs_unitDir_coord_le_one ξ i)
        (abs_unitDir_coord_le_one ξ j)).const_mul (A i j)
  simp_rw [inner_toEuclideanLin_eq_sum]
  rw [integral_finset_sum_aux _ fun i _ ↦
    integrable_sum_of_integrable _ fun j _ ↦ hIntPair i j]
  simp_rw [integral_finset_sum_aux _ fun j _ ↦ hIntPair _ j, integral_const_mul,
    integral_unitDir_mul_stdRefMeasure hm]
  have hInnerSum : ∀ i : Fin m,
      (∑ j : Fin m, A i j * (if i = j then (1 : ℝ) / m else 0)) =
        A i i * ((1 : ℝ) / m) := fun i ↦ by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; rw [ite_eq_right hji.symm, mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  simp_rw [hInnerSum, ← Finset.sum_mul, traceAvg_apply, Matrix.trace, Matrix.diag_apply]; ring

/-- Integrability of the spherical quadratic form `ξ ↦ ⟪unitDir ξ, A.toEuclideanLin (unitDir ξ)⟫`
under `stdRefMeasure m` for any matrix `A`. -/
theorem integrable_unitDir_quadForm_stdRefMeasure {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    Integrable (fun ξ ↦ ⟪unitDir ξ, A.toEuclideanLin (unitDir ξ)⟫) (stdRefMeasure m) := by
  let L : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    A.toEuclideanLin.toContinuousLinearMap
  have hMeas : Measurable fun ξ : EuclideanSpace ℝ (Fin m) ↦ ⟪unitDir ξ, L (unitDir ξ)⟫ := by
    fun_prop
  refine integrable_unitDir_Bounded (C := ‖L‖) hMeas fun ξ ↦ ?_
  calc |⟪unitDir ξ, A.toEuclideanLin (unitDir ξ)⟫|
        ≤ ‖unitDir ξ‖ * ‖L (unitDir ξ)‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖unitDir ξ‖ * (‖L‖ * ‖unitDir ξ‖) :=
        mul_le_mul_of_nonneg_left (L.le_opNorm _) (norm_nonneg _)
    _ ≤ 1 * (‖L‖ * 1) := by gcongr <;> exact norm_unitDir_le_one ξ
    _ = ‖L‖ := by ring

end SphericalMoments

/-! ### Section 2: Isotropic Trace Transformation, Constant Jacobian & Discrepancy Note 3 -/

section IsotropicTraceMap

/-- Shifted quadratic potential `F(x) = φMin + (1 / 2) * ⟪x - a, A (x - a)⟫` on `ℝ^m`. -/
def quadShiftedF {m : ℕ} (φMin : ℝ) (a : EuclideanSpace ℝ (Fin m))
    (A : Matrix (Fin m) (Fin m) ℝ) (x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  φMin + (1 / 2 : ℝ) * ⟪x - a, A.toEuclideanLin (x - a)⟫

theorem quadShiftedF_def {m : ℕ} (φMin : ℝ) (a : EuclideanSpace ℝ (Fin m))
    (A : Matrix (Fin m) (Fin m) ℝ) :
    quadShiftedF φMin a A =
      fun x ↦ φMin + (1 / 2 : ℝ) * ⟪x - a, A.toEuclideanLin (x - a)⟫ := by rfl

@[simp, grind =]
theorem quadShiftedF_apply {m : ℕ} (φMin : ℝ) (a : EuclideanSpace ℝ (Fin m))
    (A : Matrix (Fin m) (Fin m) ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    quadShiftedF φMin a A x = φMin + (1 / 2 : ℝ) * ⟪x - a, A.toEuclideanLin (x - a)⟫ := by rfl

/-- Isotropic trace-scaled implicit map `X(ξ) = a + (√(traceAvg A))⁻¹ • ξ` on `ℝ^m`. -/
def isotropicTraceMap {m : ℕ} (a : EuclideanSpace ℝ (Fin m)) (A : Matrix (Fin m) (Fin m) ℝ)
    (ξ : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  a + (Real.sqrt (traceAvg A))⁻¹ • ξ

theorem isotropicTraceMap_def {m : ℕ} (a : EuclideanSpace ℝ (Fin m))
    (A : Matrix (Fin m) (Fin m) ℝ) :
    isotropicTraceMap a A = fun ξ ↦ a + (Real.sqrt (traceAvg A))⁻¹ • ξ := by rfl

@[simp, grind =]
theorem isotropicTraceMap_apply {m : ℕ} (a : EuclideanSpace ℝ (Fin m))
    (A : Matrix (Fin m) (Fin m) ℝ) (ξ : EuclideanSpace ℝ (Fin m)) :
    isotropicTraceMap a A ξ = a + (Real.sqrt (traceAvg A))⁻¹ • ξ := by rfl

/-- Exact halved compensation `φ(ξ) = φMin + (1 / 2) * ((traceAvg A)⁻¹ * ⟪ξ, A ξ⟫ - ‖ξ‖²)` making
`isotropicTraceMap` satisfy `F(X(ξ)) - φ(ξ) = ‖ξ‖² / 2`. -/
def isotropicCompensatedPhi {m : ℕ} (φMin : ℝ) (A : Matrix (Fin m) (Fin m) ℝ)
    (ξ : EuclideanSpace ℝ (Fin m)) : ℝ :=
  φMin + (1 / 2 : ℝ) * ((traceAvg A)⁻¹ * ⟪ξ, A.toEuclideanLin ξ⟫ - ‖ξ‖ ^ 2)

theorem isotropicCompensatedPhi_def {m : ℕ} (φMin : ℝ) (A : Matrix (Fin m) (Fin m) ℝ) :
    isotropicCompensatedPhi φMin A =
      fun ξ ↦ φMin + (1 / 2 : ℝ) * ((traceAvg A)⁻¹ * ⟪ξ, A.toEuclideanLin ξ⟫ - ‖ξ‖ ^ 2) := by rfl

@[simp, grind =]
theorem isotropicCompensatedPhi_apply {m : ℕ} (φMin : ℝ) (A : Matrix (Fin m) (Fin m) ℝ)
    (ξ : EuclideanSpace ℝ (Fin m)) :
    isotropicCompensatedPhi φMin A ξ =
      φMin + (1 / 2 : ℝ) * ((traceAvg A)⁻¹ * ⟪ξ, A.toEuclideanLin ξ⟫ - ‖ξ‖ ^ 2) := by rfl

/-- Unhalved compensation expression `φMin + ((traceAvg A)⁻¹ * ⟪ξ, A ξ⟫ - ‖ξ‖²)` written in prose
without the factor `1 / 2`. -/
def paperUnhalvedIsotropicPhi {m : ℕ} (φMin : ℝ) (A : Matrix (Fin m) (Fin m) ℝ)
    (ξ : EuclideanSpace ℝ (Fin m)) : ℝ :=
  φMin + ((traceAvg A)⁻¹ * ⟪ξ, A.toEuclideanLin ξ⟫ - ‖ξ‖ ^ 2)

theorem paperUnhalvedIsotropicPhi_def {m : ℕ} (φMin : ℝ) (A : Matrix (Fin m) (Fin m) ℝ) :
    paperUnhalvedIsotropicPhi φMin A =
      fun ξ ↦ φMin + ((traceAvg A)⁻¹ * ⟪ξ, A.toEuclideanLin ξ⟫ - ‖ξ‖ ^ 2) := by rfl

@[simp, grind =]
theorem paperUnhalvedIsotropicPhi_apply {m : ℕ} (φMin : ℝ) (A : Matrix (Fin m) (Fin m) ℝ)
    (ξ : EuclideanSpace ℝ (Fin m)) :
    paperUnhalvedIsotropicPhi φMin A ξ =
      φMin + ((traceAvg A)⁻¹ * ⟪ξ, A.toEuclideanLin ξ⟫ - ‖ξ‖ ^ 2) := by rfl

/-- For `0 < m` and positive-definite `A`, the normalized trace `traceAvg A` is strictly
positive. -/
theorem traceAvg_pos {m : ℕ} (hm : 0 < m) {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.PosDef) :
    0 < traceAvg A := by
  have _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hTrEq := hA.1.trace_pow_eq_sum_eigenvalues_pow 1
  simp only [pow_one] at hTrEq
  have hTrPos : 0 < A.trace := by
    rw [hTrEq]; exact Finset.sum_pos (fun i _ ↦ hA.eigenvalues_pos i) Finset.univ_nonempty
  rw [traceAvg_apply]; exact div_pos hTrPos (Nat.cast_pos.mpr hm)

private lemma posDef_inner_toEuclideanLin_pos {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) {u : EuclideanSpace ℝ (Fin n)} (hu : u ≠ 0) :
    0 < ⟪u, A.toEuclideanLin u⟫ := by
  let vf : Fin n →₀ ℝ := Finsupp.equivFunOnFinite.symm fun i ↦ u i
  have hvfNe : vf ≠ 0 := fun h0 ↦ hu (by
    ext i; have h1 := DFunLike.congr_fun h0 i; simpa [vf] using h1)
  have hDot := hA.2 hvfNe
  have hFinsupp : 0 < ∑ i : Fin n, ∑ j : Fin n, u i * A i j * u j := by
    simpa [vf, Finsupp.sum_fintype] using hDot
  convert hFinsupp using 1
  rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hApp : (A.toEuclideanLin u) i = ∑ j : Fin n, A i j * u j := by
    simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  rw [hApp, RCLike.inner_apply, conj_trivial, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- When `A` is positive definite, `quadShiftedF φMin a A` is `$U$`-shaped about its unique global
minimizer `a`, where it attains minimum value `φMin`. -/
theorem isUShapedVec_quadShiftedF {m : ℕ} (φMin : ℝ) (a : EuclideanSpace ℝ (Fin m))
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.PosDef) :
    IsUShapedVec (quadShiftedF φMin a A) a ∧ quadShiftedF φMin a A a = φMin := by
  refine ⟨?_, by simp⟩
  rw [isUShapedVec_iff]; intro u hu
  have huNe : u ≠ 0 := fun h0 ↦ by simp [h0] at hu
  have hcPos : 0 < ⟪u, A.toEuclideanLin u⟫ := posDef_inner_toEuclideanLin_pos hA huNe
  let c : ℝ := ⟪u, A.toEuclideanLin u⟫
  have hRay : (fun t : ℝ ↦ quadShiftedF φMin a A (a + t • u)) =
      fun t ↦ φMin + (1 / 2 * c) * t ^ 2 := by
    ext t; rw [quadShiftedF_apply, add_sub_cancel_left, map_smul, real_inner_smul_left,
      real_inner_smul_right]; dsimp [c]; ring
  rw [hRay, isUShapedScalar_iff]
  have hHalfPos : 0 < 1 / 2 * c := by positivity
  have hBot : Tendsto (fun t : ℝ ↦ (1 / 2 * c) * t ^ 2) atBot atTop :=
    ((Tendsto.const_mul_atTop hHalfPos (tendsto_pow_atTop (by norm_num : 2 ≠ 0))).comp
      tendsto_abs_atBot_atTop).congr fun t ↦ by simp
  refine ⟨by fun_prop, ?_, ?_, tendsto_const_nhds.add_atTop hBot,
    tendsto_const_nhds.add_atTop
      (Tendsto.const_mul_atTop hHalfPos (tendsto_pow_atTop (by norm_num : 2 ≠ 0)))⟩
  · intro x hx y hy hxy; simp only [mem_Iic] at hx hy; have hSq : y ^ 2 < x ^ 2 := by nlinarith
    nlinarith
  · intro x hx y hy hxy; simp only [mem_Ici] at hx hy; have hSq : x ^ 2 < y ^ 2 := by nlinarith
    nlinarith

/-- Polar-ansatz representation of the isotropic trace solution (`0 < m`, `A.PosDef`, `ξ ≠ 0`):
with `lam = ‖ξ‖ / √(traceAvg A)`, one has `lam² * traceAvg A = ‖ξ‖²`,
`isotropicTraceMap a A ξ - a = lam • unitDir ξ`, and the compensated potentials rewrite in terms of
`lam² * (⟪unitDir ξ, A (unitDir ξ)⟫ - traceAvg A)`. -/
theorem isotropicTraceMap_polar_identities {m : ℕ} (hm : 0 < m) (φMin : ℝ)
    (a : EuclideanSpace ℝ (Fin m)) {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.PosDef)
    {ξ : EuclideanSpace ℝ (Fin m)} (hξ : ξ ≠ 0) :
    let lam : ℝ := ‖ξ‖ / Real.sqrt (traceAvg A)
    lam ^ 2 * traceAvg A = ‖ξ‖ ^ 2 ∧
      isotropicTraceMap a A ξ - a = lam • unitDir ξ ∧
      isotropicCompensatedPhi φMin A ξ =
        φMin + (1 / 2 : ℝ) * lam ^ 2 *
          (⟪unitDir ξ, A.toEuclideanLin (unitDir ξ)⟫ - traceAvg A) ∧
      paperUnhalvedIsotropicPhi φMin A ξ =
        φMin + lam ^ 2 * (⟪unitDir ξ, A.toEuclideanLin (unitDir ξ)⟫ - traceAvg A) := by
  dsimp only
  have hΛ : 0 < traceAvg A := traceAvg_pos hm hA
  have hSqrtNe : Real.sqrt (traceAvg A) ≠ 0 := (Real.sqrt_pos.mpr hΛ).ne'
  have hNormNe : ‖ξ‖ ≠ 0 := norm_ne_zero_iff.mpr hξ
  have hLamSq : (‖ξ‖ / Real.sqrt (traceAvg A)) ^ 2 = ‖ξ‖ ^ 2 / traceAvg A := by
    rw [div_pow, Real.sq_sqrt hΛ.le]
  have hQuadUnit : (‖ξ‖ / Real.sqrt (traceAvg A)) ^ 2 *
      ⟪unitDir ξ, A.toEuclideanLin (unitDir ξ)⟫ = (traceAvg A)⁻¹ * ⟪ξ, A.toEuclideanLin ξ⟫ := by
    rw [hLamSq, unitDir_apply, map_smul, real_inner_smul_left, real_inner_smul_right]
    field_simp [hΛ.ne', hNormNe]
  have hDiff : (‖ξ‖ / Real.sqrt (traceAvg A)) ^ 2 *
      (⟪unitDir ξ, A.toEuclideanLin (unitDir ξ)⟫ - traceAvg A) =
      (traceAvg A)⁻¹ * ⟪ξ, A.toEuclideanLin ξ⟫ - ‖ξ‖ ^ 2 := by
    rw [mul_sub, hQuadUnit, hLamSq, div_mul_cancel₀ _ hΛ.ne']
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hLamSq, div_mul_cancel₀ _ hΛ.ne']
  · rw [isotropicTraceMap_apply, add_sub_cancel_left, unitDir_apply, smul_smul]
    congr 1; field_simp [hSqrtNe, hNormNe]
  · rw [isotropicCompensatedPhi_apply]; linarith
  · rw [paperUnhalvedIsotropicPhi_apply]; linarith

/-- Constant Jacobian of the isotropic trace transformation (`0 < m`, `A.PosDef`):
`implicitJacobian (isotropicTraceMap a A) ξ = (traceAvg A) ^ (-(m : ℝ) / 2)`. -/
theorem implicitJacobian_isotropicTraceMap {m : ℕ} (hm : 0 < m)
    (a : EuclideanSpace ℝ (Fin m)) {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.PosDef)
    (ξ : EuclideanSpace ℝ (Fin m)) :
    implicitJacobian (isotropicTraceMap a A) ξ = (traceAvg A) ^ (-(m : ℝ) / 2) := by
  have hΛ : 0 < traceAvg A := traceAvg_pos hm hA
  let c : ℝ := (Real.sqrt (traceAvg A))⁻¹
  have hcPos : 0 < c := by dsimp [c]; positivity
  have hFDeriv : HasFDerivAt (isotropicTraceMap a A)
      (c • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m))) ξ := by
    rw [isotropicTraceMap_def]
    simpa [c] using ((hasFDerivAt_id (𝕜 := ℝ) ξ).const_smul c).const_add a
  rw [implicitJacobian_apply, hFDeriv.fderiv]
  have hDet : (c • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m))).det = c ^ m := by
    change LinearMap.det (c • LinearMap.id :
      EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) = c ^ m
    rw [LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin]
  rw [hDet, abs_of_pos (pow_pos hcPos m)]; dsimp [c]
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hΛ.le, ← Real.rpow_natCast, ← Real.rpow_mul hΛ.le]
  congr 1; ring

/-- Exact global implicit-sampling property of `isotropicTraceMap` with halved compensation
`isotropicCompensatedPhi` (`0 < m`, `A.PosDef`). -/
theorem isImplicitSampleMap_isotropicTraceMap {m : ℕ} (hm : 0 < m) (φMin : ℝ)
    (a : EuclideanSpace ℝ (Fin m)) {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.PosDef) :
    IsImplicitSampleMap (quadShiftedF φMin a A) (isotropicCompensatedPhi φMin A)
      (isotropicTraceMap a A) Set.univ := by
  have hΛ : 0 < traceAvg A := traceAvg_pos hm hA
  let c : ℝ := (Real.sqrt (traceAvg A))⁻¹
  have hcNe : c ≠ 0 := by dsimp [c]; positivity
  have hBij : Function.Bijective (isotropicTraceMap a A) := by
    refine Function.bijective_iff_has_inverse.mpr ⟨fun x ↦ c⁻¹ • (x - a), ?_, ?_⟩
    · intro ξ; dsimp only
      rw [isotropicTraceMap_apply, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hcNe, one_smul]
    · intro x; dsimp only
      rw [isotropicTraceMap_apply, smul_smul, mul_inv_cancel₀ hcNe, one_smul, add_sub_cancel]
  have hDiff : Differentiable ℝ (isotropicTraceMap a A) := by rw [isotropicTraceMap_def]; fun_prop
  refine IsImplicitSampleMap.of_univ hBij hDiff fun ξ ↦ ?_
  rw [quadShiftedF_apply, isotropicTraceMap_apply, isotropicCompensatedPhi_apply,
    add_sub_cancel_left, map_smul, real_inner_smul_left, real_inner_smul_right]
  have hInvSq : (Real.sqrt (traceAvg A))⁻¹ * ((Real.sqrt (traceAvg A))⁻¹ *
      ⟪ξ, A.toEuclideanLin ξ⟫) = (traceAvg A)⁻¹ * ⟪ξ, A.toEuclideanLin ξ⟫ := by
    rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hΛ.le]
  rw [hInvSq]; ring

/-- For positive-definite `A`, the Boltzmann factor `x ↦ exp(-quadShiftedF φMin a A x)` is Lebesgue
integrable on `ℝ^m`. -/
theorem integrable_exp_neg_quadShiftedF {m : ℕ} (φMin : ℝ) (a : EuclideanSpace ℝ (Fin m))
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.PosDef) :
    Integrable (fun x ↦ Real.exp (-quadShiftedF φMin a A x)) volume := by
  have hAInv : A⁻¹.PosDef := hA.inv
  have hLaw := TauCeti.Probability.multivariateGaussian_eq_withDensity hAInv a
  have hUniv : (volume.withDensity (TauCeti.Probability.multivariateGaussianPDF a A⁻¹)) univ = 1 :=
    by rw [← hLaw]; exact measure_univ
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hUniv
  simp_rw [TauCeti.Probability.multivariateGaussianPDF_def] at hUniv
  have hIntPDF : Integrable (TauCeti.Probability.multivariateGaussianPDFReal a A⁻¹) volume := by
    refine ⟨(TauCeti.Probability.measurable_multivariateGaussianPDFReal a A⁻¹).aestronglyMeasurable,
      ?_⟩
    rw [hasFiniteIntegral_iff_ofReal
      (Eventually.of_forall (TauCeti.Probability.multivariateGaussianPDFReal_nonneg a A⁻¹)), hUniv]
    exact ENNReal.one_lt_top
  have : Invertible A := hA.isUnit.invertible
  have hInvInv : (A⁻¹)⁻¹ = A := Matrix.inv_inv_of_invertible A
  let k : ℝ := (2 * Real.pi) ^ (-(m : ℝ) / 2) * (A⁻¹.det) ^ (-(1 : ℝ) / 2)
  have hkNe : k ≠ 0 := by
    dsimp [k]; exact mul_ne_zero (Real.rpow_pos_of_pos (by positivity) _).ne'
      (Real.rpow_pos_of_pos hAInv.det_pos _).ne'
  refine (hIntPDF.const_mul (Real.exp (-φMin) * k⁻¹)).congr (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def, Fintype.card_fin, hInvInv,
    quadShiftedF_apply, neg_add, Real.exp_add]
  have hExpArg : -(1 / 2 * ⟪x - a, A.toEuclideanLin (x - a)⟫) =
      -⟪x - a, A.toEuclideanLin (x - a)⟫ / 2 := by ring
  rw [hExpArg]
  change Real.exp (-φMin) * k⁻¹ * (k * Real.exp (-⟪x - a, A.toEuclideanLin (x - a)⟫ / 2)) = _
  field_simp [hkNe]

/-- Self-normalized unbiasedness of the isotropic trace sampler (`0 < m`, `A.PosDef`): for every
observable `ψ : ℝ^m → ℝ`, the self-normalized weighted sample expectation equals the exact Gibbs
expectation under `quadShiftedF φMin a A`. -/
theorem selfNormalized_isotropicTraceMap_eq {m : ℕ} (hm : 0 < m) (φMin : ℝ)
    (a : EuclideanSpace ℝ (Fin m)) {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.PosDef)
    (ψ : EuclideanSpace ℝ (Fin m) → ℝ) :
    0 < ∫ ξ, implicitWeight (isotropicCompensatedPhi φMin A) (isotropicTraceMap a A) ξ
        ∂(stdRefMeasure m) ∧
      (∫ ξ, ψ (isotropicTraceMap a A ξ) *
          implicitWeight (isotropicCompensatedPhi φMin A) (isotropicTraceMap a A) ξ
          ∂(stdRefMeasure m)) /
        (∫ ξ, implicitWeight (isotropicCompensatedPhi φMin A) (isotropicTraceMap a A) ξ
          ∂(stdRefMeasure m)) =
        (∫ x, ψ x * Real.exp (-quadShiftedF φMin a A x)) /
          (∫ x, Real.exp (-quadShiftedF φMin a A x)) :=
  selfNormalized_implicitWeight_eq (isImplicitSampleMap_isotropicTraceMap hm φMin a hA)
    (integrable_exp_neg_quadShiftedF φMin a hA) ψ

/-- Counterexample for the unhalved isotropic compensation (`m = 2`, `A = \mathrm{diag}(6, 1)`):
`A` is positive definite with `traceAvg A = 7 / 2`, the halved weight is integrable on
`stdRefMeasure 2`, yet `paperUnhalvedIsotropicPhi 0 A` violates the implicit level-set equation at
`e₂ = (0, 1)` and produces a non-integrable particle weight under `stdRefMeasure 2`. -/
theorem paperUnhalvedIsotropicPhi_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![6, 1]
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
    A.PosDef ∧ traceAvg A = 7 / 2 ∧
      Integrable (implicitWeight (isotropicCompensatedPhi 0 A) (isotropicTraceMap 0 A))
        (stdRefMeasure 2) ∧
      quadShiftedF 0 0 A (isotropicTraceMap 0 A e₁) - paperUnhalvedIsotropicPhi 0 A e₁ ≠
        ‖e₁‖ ^ 2 / 2 ∧
      ¬ Integrable (implicitWeight (paperUnhalvedIsotropicPhi 0 A) (isotropicTraceMap 0 A))
        (stdRefMeasure 2) := by
  dsimp only
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![6, 1]
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  have hAPos : A.PosDef := by
    rw [Matrix.posDef_diagonal_iff]; intro i; fin_cases i <;> norm_num
  have hTrace : traceAvg A = 7 / 2 := by
    rw [traceAvg_apply, Matrix.trace, Fin.sum_univ_two]; simp [A]; norm_num
  have hGoodInt : Integrable
      (implicitWeight (isotropicCompensatedPhi 0 A) (isotropicTraceMap 0 A))
      (stdRefMeasure 2) := by
    have hIff := integrable_implicitWeight_stdRefMeasure_iff
      (isImplicitSampleMap_isotropicTraceMap (by norm_num : 0 < 2) 0 0 hAPos) (fun _ ↦ (1 : ℝ))
    have h2 : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
        (1 : ℝ) * Real.exp (-quadShiftedF 0 0 A x)) volume :=
      (integrable_exp_neg_quadShiftedF 0 0 hAPos).congr
        (Eventually.of_forall fun _ ↦ by dsimp; ring)
    exact (hIff.mpr h2).congr (Eventually.of_forall fun _ ↦ by dsimp; ring)
  have hQuadDiag : ∀ ξ : EuclideanSpace ℝ (Fin 2),
      ⟪ξ, A.toEuclideanLin ξ⟫ = 6 * (ξ 0) ^ 2 + (ξ 1) ^ 2 := fun ξ ↦ by
    rw [inner_toEuclideanLin_eq_sum, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [A]; ring
  have hNormSq2 : ∀ ξ : EuclideanSpace ℝ (Fin 2), ‖ξ‖ ^ 2 = (ξ 0) ^ 2 + (ξ 1) ^ 2 := fun ξ ↦ by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have hLevelNe :
      quadShiftedF 0 0 A (isotropicTraceMap 0 A e₁) - paperUnhalvedIsotropicPhi 0 A e₁ ≠
        ‖e₁‖ ^ 2 / 2 := by
    have hSqrtSq : ((Real.sqrt (7 / 2))⁻¹) ^ 2 = (2 / 7 : ℝ) := by
      rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7 / 2)]; norm_num
    rw [quadShiftedF_apply, isotropicTraceMap_apply, paperUnhalvedIsotropicPhi_apply, hTrace]
    simp only [zero_add, sub_zero]
    rw [map_smul, real_inner_smul_left, real_inner_smul_right, hQuadDiag, hNormSq2]
    have he₁0 : e₁ 0 = 0 := by simp [e₁]
    have he₁1 : e₁ 1 = 1 := by simp [e₁]
    rw [he₁0, he₁1]; nlinarith [hSqrtSq]
  refine ⟨hAPos, hTrace, hGoodInt, hLevelNe, ?_⟩
  intro hBadInt
  let J : ℝ := (7 / 2 : ℝ) ^ (-(2 : ℝ) / 2)
  have hJPos : 0 < J := Real.rpow_pos_of_pos (by norm_num) _
  have hWeightEq : ∀ ξ : EuclideanSpace ℝ (Fin 2),
      implicitWeight (paperUnhalvedIsotropicPhi 0 A) (isotropicTraceMap 0 A) ξ =
        Real.exp ((-5 / 7 : ℝ) * (ξ 0) ^ 2 + (5 / 7 : ℝ) * (ξ 1) ^ 2) * J := fun ξ ↦ by
    rw [implicitWeight_apply, implicitJacobian_isotropicTraceMap (by norm_num : 0 < 2) 0 hAPos ξ,
      hTrace, paperUnhalvedIsotropicPhi_apply, hTrace, hQuadDiag, hNormSq2]
    congr 2; ring
  have hExpInt : Integrable (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
      Real.exp ((-5 / 7 : ℝ) * (ξ 0) ^ 2 + (5 / 7 : ℝ) * (ξ 1) ^ 2)) (stdRefMeasure 2) := by
    refine (hBadInt.mul_const J⁻¹).congr (Eventually.of_forall fun ξ ↦ ?_)
    dsimp only; rw [hWeightEq ξ, mul_inv_cancel_right₀ hJPos.ne']
  rw [stdRefMeasure_def, ← map_pi_eq_stdGaussian] at hExpInt
  have hPiInt : Integrable
      (fun c : Fin 2 → ℝ ↦ Real.exp (1 * ∑ j : Fin 2, (![-5 / 7, 5 / 7] j) * (c j) ^ 2))
      (Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1) := by
    have hPull := (integrable_map_measure hExpInt.aestronglyMeasurable
      (Measurable.aemeasurable (by fun_prop))).mp hExpInt
    refine hPull.congr (Eventually.of_forall fun c ↦ ?_); simp [Fin.sum_univ_two]
  have hMem : (1 : ℝ) ∈ integrableExpSet
      (fun c : Fin 2 → ℝ ↦ ∑ j : Fin 2, (![-5 / 7, 5 / 7] j) * (c j) ^ 2)
      (Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1) := hPiInt
  rw [TauCeti.Probability.mem_integrableExpSet_sum_mul_sq_pi_gaussianReal_iff] at hMem
  have hAt1 := hMem 1; norm_num at hAt1

end IsotropicTraceMap

/-! ### Section 3: Spherical Fourth Moments, Exact Variance & Weak Law of Large Numbers -/

section SphericalFourthMomentsAndWLLN

private lemma planeSym45LIE_invol {m : ℕ} {i j : Fin m} (hij : i ≠ j)
    (ξ : EuclideanSpace ℝ (Fin m)) :
    (WithLp.toLp 2 fun k : Fin m ↦
      if k = i then
        ((if i = i then (ξ i + ξ j) / √2 else if i = j then (ξ i - ξ j) / √2 else ξ i) +
          (if j = i then (ξ i + ξ j) / √2 else if j = j then (ξ i - ξ j) / √2 else ξ j)) / √2
      else if k = j then
        ((if i = i then (ξ i + ξ j) / √2 else if i = j then (ξ i - ξ j) / √2 else ξ i) -
          (if j = i then (ξ i + ξ j) / √2 else if j = j then (ξ i - ξ j) / √2 else ξ j)) / √2
      else (if k = i then (ξ i + ξ j) / √2 else if k = j then (ξ i - ξ j) / √2 else ξ k)) = ξ := by
  have hSqrt2Sq : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt (by positivity)
  ext k; dsimp only [WithLp.ofLp_toLp]
  by_cases hki : k = i
  · subst hki; simp only [ite_true, ite_eq_right hij.symm]
    calc ((ξ k + ξ j) / √2 + (ξ k - ξ j) / √2) / √2 = (2 * ξ k) / (√2 * √2) := by ring
      _ = ξ k := by rw [hSqrt2Sq]; ring
  · by_cases hkj : k = j
    · subst hkj; simp only [ite_true, ite_eq_right hki]
      calc ((ξ i + ξ k) / √2 - (ξ i - ξ k) / √2) / √2 = (2 * ξ k) / (√2 * √2) := by ring
        _ = ξ k := by rw [hSqrt2Sq]; ring
    · simp only [ite_eq_right hki, ite_eq_right hkj]

private def planeSym45LIE {m : ℕ} {i j : Fin m} (hij : i ≠ j) :
    EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m) where
  toFun ξ := WithLp.toLp 2 fun k : Fin m ↦
    if k = i then (ξ i + ξ j) / √2 else if k = j then (ξ i - ξ j) / √2 else ξ k
  map_add' x y := by ext k; dsimp; split_ifs <;> ring
  map_smul' c x := by ext k; dsimp; split_ifs <;> ring
  invFun ξ := WithLp.toLp 2 fun k : Fin m ↦
    if k = i then (ξ i + ξ j) / √2 else if k = j then (ξ i - ξ j) / √2 else ξ k
  left_inv ξ := planeSym45LIE_invol hij ξ
  right_inv ξ := planeSym45LIE_invol hij ξ
  norm_map' ξ := by
    let η : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun k : Fin m ↦
      if k = i then (ξ i + ξ j) / √2 else if k = j then (ξ i - ξ j) / √2 else ξ k
    have hSq : ‖η‖ ^ 2 = ‖ξ‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
      have hMemI : i ∈ (Finset.univ : Finset (Fin m)) := Finset.mem_univ i
      have hMemJ : j ∈ (Finset.univ.erase i : Finset (Fin m)) :=
        Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
      rw [← Finset.add_sum_erase _ _ hMemI, ← Finset.add_sum_erase _ _ hMemJ]; symm
      rw [← Finset.add_sum_erase _ _ hMemI, ← Finset.add_sum_erase _ _ hMemJ]
      have hRest : ∑ k ∈ (Finset.univ.erase i).erase j, (η k) ^ 2 =
          ∑ k ∈ (Finset.univ.erase i).erase j, (ξ k) ^ 2 := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
        have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        change (if k = i then (ξ i + ξ j) / √2 else if k = j then (ξ i - ξ j) / √2 else ξ k) ^ 2 =
          (ξ k) ^ 2
        rw [ite_eq_right hki, ite_eq_right hkj]
      have hPair : (η i) ^ 2 + (η j) ^ 2 = (ξ i) ^ 2 + (ξ j) ^ 2 := by
        have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by positivity)
        have hηi : η i = (ξ i + ξ j) / √2 := by simp [η]
        have hηj : η j = (ξ i - ξ j) / √2 := by simp [η, hij.symm]
        rw [hηi, hηj, div_pow, div_pow, h2]; ring
      linarith
    change ‖η‖ = ‖ξ‖; nlinarith [norm_nonneg η, norm_nonneg ξ]

private lemma integral_unitDir_cube_mul_of_ne {m : ℕ} {i j : Fin m} (hij : i ≠ j) :
    ∫ ξ, (unitDir ξ i) ^ 3 * unitDir ξ j ∂(stdRefMeasure m) = 0 := by
  have hMeas : Measurable fun ξ : EuclideanSpace ℝ (Fin m) ↦ (unitDir ξ i) ^ 3 * unitDir ξ j := by
    fun_prop
  have hSym := integral_stdRefMeasure_comp_lie (singleSignFlipLIE j) hMeas
  have hNeg : (fun ξ : EuclideanSpace ℝ (Fin m) ↦
      (unitDir (singleSignFlipLIE j ξ) i) ^ 3 * unitDir (singleSignFlipLIE j ξ) j) =
      fun ξ ↦ -((unitDir ξ i) ^ 3 * unitDir ξ j) := by
    ext ξ; rw [unitDir_singleSignFlipLIE, unitDir_singleSignFlipLIE, ite_eq_right hij,
      ite_eq_left rfl]; ring
  rw [hNeg, integral_neg] at hSym; linarith

private lemma integral_unitDir_pow_four_eq_three_mul_sq_mul_sq {m : ℕ} {i j : Fin m}
    (hij : i ≠ j) :
    ∫ ξ, (unitDir ξ i) ^ 4 ∂(stdRefMeasure m) =
      3 * ∫ ξ, (unitDir ξ i) ^ 2 * (unitDir ξ j) ^ 2 ∂(stdRefMeasure m) := by
  have hMeas4 : Measurable fun ξ : EuclideanSpace ℝ (Fin m) ↦ (unitDir ξ i) ^ 4 := by fun_prop
  have hRot := integral_stdRefMeasure_comp_lie (planeSym45LIE hij) hMeas4
  have hSqrt4 : (√2 : ℝ) ^ 4 = 4 := by
    calc (√2 : ℝ) ^ 4 = ((√2 : ℝ) ^ 2) ^ 2 := by ring
      _ = 4 := by rw [Real.sq_sqrt (by positivity)]; norm_num
  have hExpand : (fun ξ : EuclideanSpace ℝ (Fin m) ↦ (unitDir (planeSym45LIE hij ξ) i) ^ 4) =
      fun ξ ↦ (1 / 4 : ℝ) * (((unitDir ξ i) ^ 4 + (unitDir ξ j) ^ 4 +
        6 * ((unitDir ξ i) ^ 2 * (unitDir ξ j) ^ 2) +
        4 * ((unitDir ξ i) ^ 3 * unitDir ξ j)) +
        4 * ((unitDir ξ j) ^ 3 * unitDir ξ i)) := by
    ext ξ
    have hCoord : unitDir (planeSym45LIE hij ξ) i = (unitDir ξ i + unitDir ξ j) / √2 := by
      rw [unitDir_coord, (planeSym45LIE hij).norm_map]
      change ‖ξ‖⁻¹ * (if i = i then (ξ i + ξ j) / √2
        else if i = j then (ξ i - ξ j) / √2 else ξ i) = _
      rw [ite_eq_left rfl, unitDir_coord, unitDir_coord]; ring
    rw [hCoord, div_pow, hSqrt4]; ring
  have hIntPow : ∀ (k : Fin m) (p : ℕ),
      Integrable (fun ξ : EuclideanSpace ℝ (Fin m) ↦ (unitDir ξ k) ^ p) (stdRefMeasure m) :=
    fun k p ↦ integrable_unitDir_Bounded (by fun_prop) fun ξ ↦ by
      rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (abs_unitDir_coord_le_one ξ k)
  have hIntMix : ∀ (a b : Fin m) (p q : ℕ) (c : ℝ),
      Integrable (fun ξ : EuclideanSpace ℝ (Fin m) ↦ c * ((unitDir ξ a) ^ p * (unitDir ξ b) ^ q))
        (stdRefMeasure m) := fun a b p q c ↦
    (integrable_unitDir_Bounded (by fun_prop) fun ξ ↦ by
      rw [abs_mul, abs_pow, abs_pow]
      exact mul_le_one_of_nonneg (by positivity)
        (pow_le_one₀ (abs_nonneg _) (abs_unitDir_coord_le_one ξ a))
        (pow_le_one₀ (abs_nonneg _) (abs_unitDir_coord_le_one ξ b))).const_mul c
  have hInt22 := hIntMix i j 2 2 6
  have hInt31 : Integrable (fun ξ ↦ 4 * ((unitDir ξ i) ^ 3 * unitDir ξ j))
      (stdRefMeasure m) := by simpa [pow_one] using hIntMix i j 3 1 4
  have hInt13 : Integrable (fun ξ ↦ 4 * ((unitDir ξ j) ^ 3 * unitDir ξ i))
      (stdRefMeasure m) := by simpa [pow_one] using hIntMix j i 3 1 4
  rw [hExpand, integral_const_mul,
    integral_add (f := fun ξ ↦ (unitDir ξ i) ^ 4 + (unitDir ξ j) ^ 4 +
      6 * ((unitDir ξ i) ^ 2 * (unitDir ξ j) ^ 2) + 4 * ((unitDir ξ i) ^ 3 * unitDir ξ j))
      (g := fun ξ ↦ 4 * ((unitDir ξ j) ^ 3 * unitDir ξ i))
      ((((hIntPow i 4).add (hIntPow j 4)).add hInt22).add hInt31) hInt13,
    integral_add (f := fun ξ ↦ (unitDir ξ i) ^ 4 + (unitDir ξ j) ^ 4 +
      6 * ((unitDir ξ i) ^ 2 * (unitDir ξ j) ^ 2))
      (g := fun ξ ↦ 4 * ((unitDir ξ i) ^ 3 * unitDir ξ j))
      (((hIntPow i 4).add (hIntPow j 4)).add hInt22) hInt31,
    integral_add (f := fun ξ ↦ (unitDir ξ i) ^ 4 + (unitDir ξ j) ^ 4)
      (g := fun ξ ↦ 6 * ((unitDir ξ i) ^ 2 * (unitDir ξ j) ^ 2))
      ((hIntPow i 4).add (hIntPow j 4)) hInt22,
    integral_add (f := fun ξ ↦ (unitDir ξ i) ^ 4) (g := fun ξ ↦ (unitDir ξ j) ^ 4)
      (hIntPow i 4) (hIntPow j 4),
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_unitDir_cube_mul_of_ne hij, integral_unitDir_cube_mul_of_ne hij.symm,
    ← integral_unitDir_pow_eq_swap i j 4] at hRot
  linarith

/-- Exact diagonal fourth moment of a Gaussian unit direction (`0 < m`):
`∫ ξ, (unitDir ξ i)⁴ ∂(stdRefMeasure m) = 3 / (m * (m + 2))`. -/
theorem integral_unitDir_pow_four_stdRefMeasure {m : ℕ} (hm : 0 < m) (i : Fin m) :
    ∫ ξ, (unitDir ξ i) ^ 4 ∂(stdRefMeasure m) = 3 / ((m : ℝ) * (m + 2)) := by
  have hIntProd : ∀ j : Fin m,
      Integrable (fun ξ : EuclideanSpace ℝ (Fin m) ↦ (unitDir ξ i) ^ 2 * (unitDir ξ j) ^ 2)
        (stdRefMeasure m) := fun j ↦
    integrable_unitDir_Bounded (by fun_prop) fun ξ ↦ by
      rw [abs_mul, abs_pow, abs_pow]
      exact mul_le_one_of_nonneg (by positivity)
        (pow_le_one₀ (abs_nonneg _) (abs_unitDir_coord_le_one ξ i))
        (pow_le_one₀ (abs_nonneg _) (abs_unitDir_coord_le_one ξ j))
  have hSumSq : ∑ j : Fin m, ∫ ξ, (unitDir ξ i) ^ 2 * (unitDir ξ j) ^ 2 ∂(stdRefMeasure m) =
      (1 : ℝ) / m := by
    rw [← integral_finset_sum_aux _ fun j _ ↦ hIntProd j]
    have hAE : (fun ξ : EuclideanSpace ℝ (Fin m) ↦
        ∑ j : Fin m, (unitDir ξ i) ^ 2 * (unitDir ξ j) ^ 2) =ᵐ[stdRefMeasure m]
        fun ξ ↦ (unitDir ξ i) ^ 2 := by
      filter_upwards [ae_sum_sq_unitDir_stdRefMeasure hm] with ξ hξ
      rw [← Finset.mul_sum, hξ, mul_one]
    rw [integral_congr_ae hAE, integral_unitDir_sq_stdRefMeasure hm]
  let c₄ : ℝ := ∫ ξ, (unitDir ξ i) ^ 4 ∂(stdRefMeasure m)
  have hTerm : ∀ j : Fin m,
      3 * ∫ ξ, (unitDir ξ i) ^ 2 * (unitDir ξ j) ^ 2 ∂(stdRefMeasure m) =
        c₄ + if j = i then 2 * c₄ else 0 := fun j ↦ by
    by_cases hji : j = i
    · subst hji; rw [ite_eq_left rfl]
      have hPow : (fun ξ : EuclideanSpace ℝ (Fin m) ↦ (unitDir ξ j) ^ 2 * (unitDir ξ j) ^ 2) =
          fun ξ ↦ (unitDir ξ j) ^ 4 := funext fun _ ↦ by ring
      rw [hPow]; dsimp [c₄]; ring
    · rw [ite_eq_right hji, add_zero]
      exact (integral_unitDir_pow_four_eq_three_mul_sq_mul_sq (Ne.symm hji)).symm
  have hThreeSum : 3 * ((1 : ℝ) / m) = ((m : ℝ) + 2) * c₄ := by
    rw [← hSumSq, Finset.mul_sum]; simp_rw [hTerm]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Finset.sum_ite_eq' Finset.univ i]
    simp only [Finset.mem_univ, ite_true]; ring
  have hmPos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm2Pos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
  change c₄ = 3 / ((m : ℝ) * ((m : ℝ) + 2))
  field_simp [hmPos.ne', hm2Pos.ne'] at hThreeSum ⊢; linarith

/-- Exact off-diagonal fourth moment of a Gaussian unit direction (`0 < m`, `i ≠ j`):
`∫ ξ, (unitDir ξ i)² * (unitDir ξ j)² ∂(stdRefMeasure m) = 1 / (m * (m + 2))`. -/
theorem integral_unitDir_sq_mul_sq_stdRefMeasure {m : ℕ} (hm : 0 < m) {i j : Fin m}
    (hij : i ≠ j) :
    ∫ ξ, (unitDir ξ i) ^ 2 * (unitDir ξ j) ^ 2 ∂(stdRefMeasure m) =
      1 / ((m : ℝ) * (m + 2)) := by
  have hRel := integral_unitDir_pow_four_eq_three_mul_sq_mul_sq hij
  rw [integral_unitDir_pow_four_stdRefMeasure hm i] at hRel
  have hSplit : (3 : ℝ) / ((m : ℝ) * (m + 2)) = 3 * (1 / ((m : ℝ) * (m + 2))) := by ring
  linarith

/-- Unified fourth-moment formula for squared coordinates of `unitDir ξ` (`0 < m`). -/
theorem integral_unitDir_sq_mul_sq_eq_ite {m : ℕ} (hm : 0 < m) (i j : Fin m) :
    ∫ ξ, (unitDir ξ i) ^ 2 * (unitDir ξ j) ^ 2 ∂(stdRefMeasure m) =
      if i = j then 3 / ((m : ℝ) * (m + 2)) else 1 / ((m : ℝ) * (m + 2)) := by
  by_cases hij : i = j
  · subst hij; rw [ite_eq_left rfl]
    have hPow : (fun ξ : EuclideanSpace ℝ (Fin m) ↦ (unitDir ξ i) ^ 2 * (unitDir ξ i) ^ 2) =
        fun ξ ↦ (unitDir ξ i) ^ 4 := funext fun _ ↦ by ring
    rw [hPow, integral_unitDir_pow_four_stdRefMeasure hm]
  · rw [ite_eq_right hij, integral_unitDir_sq_mul_sq_stdRefMeasure hm hij]

/-- Exact variance of the spherical quadratic form `⟪unitDir ξ, A (unitDir ξ)⟫` for any symmetric
matrix `A` (`0 < m`):
`∫ ξ, (⟪unitDir ξ, A (unitDir ξ)⟫ - traceAvg A)² ∂(stdRefMeasure m) =
2 / (m * (m + 2)) * (\mathrm{trace}(A * A) - \mathrm{trace}(A)² / m)`. -/
theorem integral_sq_unitDir_quadForm_sub_traceAvg {m : ℕ} (hm : 0 < m)
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsSymm) :
    ∫ ξ, (⟪unitDir ξ, A.toEuclideanLin (unitDir ξ)⟫ - traceAvg A) ^ 2 ∂(stdRefMeasure m) =
      2 / ((m : ℝ) * (m + 2)) * ((A * A).trace - (A.trace) ^ 2 / m) := by
  have hH : A.IsHermitian := by
    rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  let e : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m) :=
    hH.eigenvectorBasis.repr.symm
  let lam : Fin m → ℝ := hH.eigenvalues
  have hUnitMap : ∀ z : EuclideanSpace ℝ (Fin m), unitDir (e z) = e (unitDir z) := fun z ↦ by
    simp [unitDir_apply, e.norm_map]
  have hQuadEigen : ∀ z : EuclideanSpace ℝ (Fin m),
      ⟪unitDir (e z), A.toEuclideanLin (unitDir (e z))⟫ =
        ∑ j : Fin m, lam j * (unitDir z j) ^ 2 := fun z ↦ by
    rw [hUnitMap z]
    have hRepr : e (unitDir z) = ∑ j : Fin m, (unitDir z j) • hH.eigenvectorBasis j := by
      simpa [e] using (hH.eigenvectorBasis.sum_repr (e (unitDir z))).symm
    rw [hRepr]
    have hInn := hH.inner_toEuclideanLin_sum_smul_eigenvectorBasis (fun j ↦ unitDir z j)
    simpa [lam, Real.norm_eq_abs, mul_pow, sq_abs] using hInn
  let L : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    A.toEuclideanLin.toContinuousLinearMap
  have hMeasQ : Measurable fun ξ : EuclideanSpace ℝ (Fin m) ↦
      (⟪unitDir ξ, A.toEuclideanLin (unitDir ξ)⟫ - traceAvg A) ^ 2 := by
    change Measurable fun ξ ↦ (⟪unitDir ξ, L (unitDir ξ)⟫ - traceAvg A) ^ 2; fun_prop
  rw [← integral_stdRefMeasure_comp_lie e hMeasQ]
  simp_rw [hQuadEigen]
  have hTr1 : A.trace = ∑ j : Fin m, lam j := by
    simpa [lam] using hH.trace_pow_eq_sum_eigenvalues_pow 1
  have hTr2 : (A * A).trace = ∑ j : Fin m, (lam j) ^ 2 := by
    simpa [lam, sq] using hH.trace_pow_eq_sum_eigenvalues_pow 2
  have hIntDiag : ∀ j : Fin m,
      Integrable (fun z : EuclideanSpace ℝ (Fin m) ↦ lam j * (unitDir z j) ^ 2)
        (stdRefMeasure m) := fun j ↦
    (integrable_unitDir_Bounded (by fun_prop) fun z ↦ by
      rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (abs_unitDir_coord_le_one z j)).const_mul _
  have hIntDiagSum : Integrable
      (fun z : EuclideanSpace ℝ (Fin m) ↦ ∑ j : Fin m, lam j * (unitDir z j) ^ 2)
      (stdRefMeasure m) := integrable_sum_of_integrable _ fun j _ ↦ hIntDiag j
  have hIntPair : ∀ i j : Fin m,
      Integrable (fun z : EuclideanSpace ℝ (Fin m) ↦
        (lam i * lam j) * ((unitDir z i) ^ 2 * (unitDir z j) ^ 2)) (stdRefMeasure m) :=
    fun i j ↦ (integrable_unitDir_Bounded (by fun_prop) fun z ↦ by
      rw [abs_mul, abs_pow, abs_pow]
      exact mul_le_one_of_nonneg (by positivity)
        (pow_le_one₀ (abs_nonneg _) (abs_unitDir_coord_le_one z i))
        (pow_le_one₀ (abs_nonneg _) (abs_unitDir_coord_le_one z j))).const_mul _
  have hEqSum : (fun z : EuclideanSpace ℝ (Fin m) ↦ (∑ j : Fin m, lam j * (unitDir z j) ^ 2) ^ 2) =
      fun z ↦ ∑ i : Fin m, ∑ j : Fin m,
        (lam i * lam j) * ((unitDir z i) ^ 2 * (unitDir z j) ^ 2) := by
    ext z; rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hInnerInt : ∀ i : Fin m, Integrable
      (fun z ↦ ∑ j : Fin m, (lam i * lam j) * ((unitDir z i) ^ 2 * (unitDir z j) ^ 2))
      (stdRefMeasure m) := fun i ↦ integrable_sum_of_integrable _ fun j _ ↦ hIntPair i j
  have hIntSqSum : Integrable
      (fun z : EuclideanSpace ℝ (Fin m) ↦ (∑ j : Fin m, lam j * (unitDir z j) ^ 2) ^ 2)
      (stdRefMeasure m) := by
    rw [hEqSum]; exact integrable_sum_of_integrable _ fun i _ ↦ hInnerInt i
  have hSecondMoment :
      ∫ z, (∑ j : Fin m, lam j * (unitDir z j) ^ 2) ^ 2 ∂(stdRefMeasure m) =
        1 / ((m : ℝ) * (m + 2)) * (A.trace) ^ 2 + 2 / ((m : ℝ) * (m + 2)) * (A * A).trace := by
    rw [hEqSum, integral_finset_sum_aux _ fun i _ ↦ hInnerInt i]
    simp_rw [integral_finset_sum_aux _ fun j _ ↦ hIntPair _ j, integral_const_mul,
      integral_unitDir_sq_mul_sq_eq_ite hm]
    let d : ℝ := 1 / ((m : ℝ) * (m + 2))
    have hIteSplit : ∀ i j : Fin m,
        (lam i * lam j) * (if i = j then 3 / ((m : ℝ) * (m + 2)) else 1 / ((m : ℝ) * (m + 2))) =
          d * (lam i * lam j) + if j = i then 2 * d * (lam i) ^ 2 else 0 := fun i j ↦ by
      by_cases hij : i = j
      · subst hij; simp only [ite_true]; dsimp [d]; field_simp; ring
      · have hji : j ≠ i := Ne.symm hij
        rw [ite_eq_right hij, ite_eq_right hji]; dsimp [d]; ring
    simp_rw [hIteSplit, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ]
    simp only [Finset.mem_univ, ite_true]
    have hProdSum : (∑ i : Fin m, ∑ j : Fin m, d * (lam i * lam j)) = d * (A.trace) ^ 2 := by
      rw [hTr1, sq, Finset.sum_mul]; simp_rw [← Finset.mul_sum]
    have hSqDiag : (∑ i : Fin m, 2 * d * (lam i) ^ 2) = 2 * d * (A * A).trace := by
      rw [hTr2, Finset.mul_sum]
    rw [hProdSum, hSqDiag]; dsimp [d]; ring
  have hFirstMoment :
      ∫ z, (∑ j : Fin m, lam j * (unitDir z j) ^ 2) ∂(stdRefMeasure m) = traceAvg A := by
    rw [integral_finset_sum_aux _ fun j _ ↦ hIntDiag j]
    simp_rw [integral_const_mul, integral_unitDir_sq_stdRefMeasure hm, ← Finset.sum_mul, ← hTr1,
      traceAvg_apply]; ring
  have hDecomp : (fun z : EuclideanSpace ℝ (Fin m) ↦
      (∑ j : Fin m, lam j * (unitDir z j) ^ 2 - traceAvg A) ^ 2) =
      fun z ↦ ((∑ j : Fin m, lam j * (unitDir z j) ^ 2) ^ 2 -
        2 * traceAvg A * (∑ j : Fin m, lam j * (unitDir z j) ^ 2)) + (traceAvg A) ^ 2 := by
    ext z; ring
  rw [hDecomp,
    integral_add (f := fun z ↦ (∑ j : Fin m, lam j * (unitDir z j) ^ 2) ^ 2 -
      2 * traceAvg A * (∑ j : Fin m, lam j * (unitDir z j) ^ 2))
      (g := fun _ ↦ (traceAvg A) ^ 2)
      (hIntSqSum.sub (hIntDiagSum.const_mul _)) (integrable_const _),
    integral_sub (f := fun z ↦ (∑ j : Fin m, lam j * (unitDir z j) ^ 2) ^ 2)
      (g := fun z ↦ 2 * traceAvg A * (∑ j : Fin m, lam j * (unitDir z j) ^ 2))
      hIntSqSum (hIntDiagSum.const_mul _),
    integral_const_mul, integral_const, probReal_univ, one_smul, hSecondMoment, hFirstMoment,
    traceAvg_apply]
  have hmPos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm2Pos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
  field_simp [hmPos.ne', hm2Pos.ne']; ring

/-- Upper bound on the spherical quadratic-form variance dropping the nonpositive
`-\mathrm{trace}(A)² / m` term (`0 < m`, `A.IsSymm`). -/
theorem integral_sq_unitDir_quadForm_sub_traceAvg_le {m : ℕ} (hm : 0 < m)
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsSymm) :
    ∫ ξ, (⟪unitDir ξ, A.toEuclideanLin (unitDir ξ)⟫ - traceAvg A) ^ 2 ∂(stdRefMeasure m) ≤
      2 * (A * A).trace / ((m : ℝ) * (m + 2)) := by
  rw [integral_sq_unitDir_quadForm_sub_traceAvg hm hA, ← div_mul_eq_mul_div]
  have hNonneg : 0 ≤ (A.trace) ^ 2 / (m : ℝ) := by positivity
  have hCoeff : 0 ≤ 2 / ((m : ℝ) * (m + 2)) := by positivity
  nlinarith

private lemma trace_mul_self_nonneg {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsSymm) :
    0 ≤ (A * A).trace := by
  have hH : A.IsHermitian := by
    rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [← sq, hH.trace_pow_eq_sum_eigenvalues_pow 2]; exact Finset.sum_nonneg fun j _ ↦ sq_nonneg _

/-- Quantitative Chebyshev tail bound on `|⟪unitDir ξ, A (unitDir ξ)⟫ - traceAvg A|` under
`stdRefMeasure m` (`0 < m`, `A.IsSymm`, `0 < ε`). -/
theorem prob_unitDir_quadForm_sub_traceAvg_le {m : ℕ} (hm : 0 < m)
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsSymm) {ε : ℝ} (hε : 0 < ε) :
    (stdRefMeasure m).real
        {ξ | ε ≤ |⟪unitDir ξ, A.toEuclideanLin (unitDir ξ)⟫ - traceAvg A|} ≤
      2 * (A * A).trace / ((m : ℝ) * (m + 2) * ε ^ 2) := by
  let g : EuclideanSpace ℝ (Fin m) → ℝ :=
    fun ξ ↦ ⟪unitDir ξ, A.toEuclideanLin (unitDir ξ)⟫ - traceAvg A
  let L : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    A.toEuclideanLin.toContinuousLinearMap
  have hgMeas : Measurable g := by
    change Measurable fun ξ ↦ ⟪unitDir ξ, L (unitDir ξ)⟫ - traceAvg A; fun_prop
  let S : Set (EuclideanSpace ℝ (Fin m)) := {ξ | ε ≤ |g ξ|}
  have hSMeas : MeasurableSet S :=
    measurableSet_Ici.preimage (continuous_abs.measurable.comp hgMeas)
  have hgSqInt : Integrable (fun ξ ↦ (g ξ) ^ 2) (stdRefMeasure m) := by
    refine integrable_unitDir_Bounded (C := (‖L‖ + |traceAvg A|) ^ 2)
      (hgMeas.pow_const 2) fun ξ ↦ ?_
    have hQ : |⟪unitDir ξ, A.toEuclideanLin (unitDir ξ)⟫| ≤ ‖L‖ := by
      calc |⟪unitDir ξ, A.toEuclideanLin (unitDir ξ)⟫|
            ≤ ‖unitDir ξ‖ * ‖L (unitDir ξ)‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖unitDir ξ‖ * (‖L‖ * ‖unitDir ξ‖) :=
            mul_le_mul_of_nonneg_left (L.le_opNorm _) (norm_nonneg _)
        _ ≤ 1 * (‖L‖ * 1) := by gcongr <;> exact norm_unitDir_le_one ξ
        _ = ‖L‖ := by ring
    have hgBnd : |g ξ| ≤ ‖L‖ + |traceAvg A| := (abs_sub _ _).trans (add_le_add hQ le_rfl)
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hgBnd 2
  have hPoint : ∀ ξ, S.indicator (fun _ ↦ (1 : ℝ)) ξ ≤ (g ξ) ^ 2 / ε ^ 2 := fun ξ ↦ by
    by_cases hMem : ξ ∈ S
    · rw [Set.indicator_of_mem hMem]
      have hSqLe : ε ^ 2 ≤ (g ξ) ^ 2 := by rw [← sq_abs (g ξ)]; exact pow_le_pow_left₀ hε.le hMem 2
      exact (le_div_iff₀ (sq_pos_of_pos hε)).mpr (by linarith)
    · rw [Set.indicator_of_notMem hMem]; exact div_nonneg (sq_nonneg _) (sq_nonneg _)
  have hMarkov : (stdRefMeasure m).real S ≤ (∫ ξ, (g ξ) ^ 2 ∂(stdRefMeasure m)) / ε ^ 2 := by
    have hMono := integral_mono ((integrable_const (1 : ℝ)).indicator hSMeas)
      (hgSqInt.div_const (ε ^ 2)) hPoint
    rwa [integral_indicator hSMeas, setIntegral_const, smul_eq_mul, mul_one, integral_div] at hMono
  have hVar := div_le_div_of_nonneg_right (integral_sq_unitDir_quadForm_sub_traceAvg_le hm hA)
    (sq_nonneg ε)
  exact hMarkov.trans (by rwa [div_div] at hVar)

/-- Stochastic weak law of large numbers for spherical quadratic forms as dimension grows: if
`A n` is a sequence of `(n + 1) × (n + 1)` symmetric matrices with
`\mathrm{trace}(A_n²) / (n + 1)² → 0`, then for every `ε > 0`,
`ℙ(|⟪unitDir ξ, A_n (unitDir ξ)⟫ - traceAvg A_n| ≥ ε) → 0` as `n → ∞`. -/
theorem tendsto_prob_unitDir_quadForm_sub_traceAvg
    {A : (n : ℕ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hSymm : ∀ n, (A n).IsSymm)
    (hLim : Tendsto (fun n : ℕ ↦ (A n * A n).trace / ((n + 1 : ℝ) ^ 2)) atTop (nhds 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (stdRefMeasure (n + 1)).real
      {ξ | ε ≤ |⟪unitDir ξ, (A n).toEuclideanLin (unitDir ξ)⟫ - traceAvg (A n)|})
      atTop (nhds 0) := by
  refine squeeze_zero (g := fun n ↦ (2 / ε ^ 2) * ((A n * A n).trace / ((n + 1 : ℝ) ^ 2)))
    (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) (by simpa using hLim.const_mul (2 / ε ^ 2))
  have hTrNonneg : 0 ≤ (A n * A n).trace := trace_mul_self_nonneg (hSymm n)
  have hmPos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hDenLe : ((n : ℝ) + 1) ^ 2 * ε ^ 2 ≤
      (((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) + 2) * ε ^ 2) := by
    push_cast; refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg ε); nlinarith
  calc (stdRefMeasure (n + 1)).real
        {ξ | ε ≤ |⟪unitDir ξ, (A n).toEuclideanLin (unitDir ξ)⟫ - traceAvg (A n)|}
      ≤ 2 * (A n * A n).trace / (((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) + 2) * ε ^ 2) :=
        prob_unitDir_quadForm_sub_traceAvg_le (Nat.succ_pos n) (hSymm n) hε
    _ ≤ 2 * (A n * A n).trace / (((n : ℝ) + 1) ^ 2 * ε ^ 2) :=
        div_le_div_of_nonneg_left (mul_nonneg zero_le_two hTrNonneg)
          (mul_pos (sq_pos_of_pos hmPos) (sq_pos_of_pos hε)) hDenLe
    _ = (2 / ε ^ 2) * ((A n * A n).trace / ((n + 1 : ℝ) ^ 2)) := by
        field_simp [hmPos.ne', hε.ne']

/-- Uniform Frobenius-growth specialization of the spherical weak law of large numbers: if `A n`
is symmetric and `\mathrm{trace}(A_n²) ≤ C² * (n + 1)` for all `n` (for example when operator norms
are uniformly bounded), then `ℙ(|⟪unitDir ξ, A_n (unitDir ξ)⟫ - traceAvg A_n| ≥ ε) → 0`. -/
theorem tendsto_prob_unitDir_quadForm_of_trace_sq_le
    {A : (n : ℕ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hSymm : ∀ n, (A n).IsSymm)
    {C : ℝ} (hBound : ∀ n, (A n * A n).trace ≤ C ^ 2 * (n + 1 : ℝ)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (stdRefMeasure (n + 1)).real
      {ξ | ε ≤ |⟪unitDir ξ, (A n).toEuclideanLin (unitDir ξ)⟫ - traceAvg (A n)|})
      atTop (nhds 0) := by
  refine tendsto_prob_unitDir_quadForm_sub_traceAvg hSymm ?_ hε
  have hInv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  refine squeeze_zero (g := fun n : ℕ ↦ C ^ 2 * ((n : ℝ) + 1)⁻¹)
    (fun n ↦ div_nonneg (trace_mul_self_nonneg (hSymm n)) (sq_nonneg _)) (fun n ↦ ?_)
    (by simpa using hInv.const_mul (C ^ 2))
  have hmPos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  calc (A n * A n).trace / ((n + 1 : ℝ) ^ 2)
      ≤ (C ^ 2 * ((n : ℝ) + 1)) / (((n : ℝ) + 1) ^ 2) :=
        div_le_div_of_nonneg_right (hBound n) (sq_nonneg _)
    _ = C ^ 2 * ((n : ℝ) + 1)⁻¹ := by field_simp [hmPos.ne']

end SphericalFourthMomentsAndWLLN

/-! ### Section 4: Backward Single-Step Smoothing & Two-Step Sparse-Observation Sampling -/

section BackwardSmoothing

variable {m : ℕ} {βPrev βCurr βNext : Type*}

/-- Unnormalized single-step backward smoothing density
`P(x | xPrev) * P(bCurr | x) * P(xNext | x)` for an intermediate state `x ∈ ℝ^m` given neighboring
states `xPrev`, `xNext` and intermediate observation `bCurr`. -/
def backwardUnnormPDF (pTransPrev : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ)
    (pObsCurr : EuclideanSpace ℝ (Fin m) → βCurr → ℝ)
    (pTransNext : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ)
    (xPrev : EuclideanSpace ℝ (Fin m)) (bCurr : βCurr) (xNext x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  pTransPrev xPrev x * pObsCurr x bCurr * pTransNext x xNext

theorem backwardUnnormPDF_def
    (pTransPrev pTransNext : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ)
    (pObsCurr : EuclideanSpace ℝ (Fin m) → βCurr → ℝ)
    (xPrev : EuclideanSpace ℝ (Fin m)) (bCurr : βCurr) (xNext : EuclideanSpace ℝ (Fin m)) :
    backwardUnnormPDF pTransPrev pObsCurr pTransNext xPrev bCurr xNext =
      fun x ↦ pTransPrev xPrev x * pObsCurr x bCurr * pTransNext x xNext := by rfl

@[simp, grind =]
theorem backwardUnnormPDF_apply
    (pTransPrev pTransNext : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ)
    (pObsCurr : EuclideanSpace ℝ (Fin m) → βCurr → ℝ)
    (xPrev : EuclideanSpace ℝ (Fin m)) (bCurr : βCurr) (xNext x : EuclideanSpace ℝ (Fin m)) :
    backwardUnnormPDF pTransPrev pObsCurr pTransNext xPrev bCurr xNext x =
      pTransPrev xPrev x * pObsCurr x bCurr * pTransNext x xNext := by rfl

/-- Backward-smoothing negative log-potential `F(x) = -\log(backwardUnnormPDF ... x)` on `ℝ^m`. -/
def backwardSmoothPotential (pTransPrev : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ)
    (pObsCurr : EuclideanSpace ℝ (Fin m) → βCurr → ℝ)
    (pTransNext : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ)
    (xPrev : EuclideanSpace ℝ (Fin m)) (bCurr : βCurr) (xNext x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  -Real.log (backwardUnnormPDF pTransPrev pObsCurr pTransNext xPrev bCurr xNext x)

theorem backwardSmoothPotential_def
    (pTransPrev pTransNext : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ)
    (pObsCurr : EuclideanSpace ℝ (Fin m) → βCurr → ℝ)
    (xPrev : EuclideanSpace ℝ (Fin m)) (bCurr : βCurr) (xNext : EuclideanSpace ℝ (Fin m)) :
    backwardSmoothPotential pTransPrev pObsCurr pTransNext xPrev bCurr xNext =
      fun x ↦ -Real.log (backwardUnnormPDF pTransPrev pObsCurr pTransNext xPrev bCurr xNext x) := by
  rfl

@[simp, grind =]
theorem backwardSmoothPotential_apply
    (pTransPrev pTransNext : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ)
    (pObsCurr : EuclideanSpace ℝ (Fin m) → βCurr → ℝ)
    (xPrev : EuclideanSpace ℝ (Fin m)) (bCurr : βCurr) (xNext x : EuclideanSpace ℝ (Fin m)) :
    backwardSmoothPotential pTransPrev pObsCurr pTransNext xPrev bCurr xNext x =
      -Real.log (backwardUnnormPDF pTransPrev pObsCurr pTransNext xPrev bCurr xNext x) := by rfl

/-- Normalized conditional backward-smoothing density of `x` given `(xPrev, bCurr, xNext)`. -/
def backwardCondPDF (pTransPrev : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ)
    (pObsCurr : EuclideanSpace ℝ (Fin m) → βCurr → ℝ)
    (pTransNext : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ)
    (xPrev : EuclideanSpace ℝ (Fin m)) (bCurr : βCurr) (xNext x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  backwardUnnormPDF pTransPrev pObsCurr pTransNext xPrev bCurr xNext x /
    ∫ y, backwardUnnormPDF pTransPrev pObsCurr pTransNext xPrev bCurr xNext y

theorem backwardCondPDF_def
    (pTransPrev pTransNext : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ)
    (pObsCurr : EuclideanSpace ℝ (Fin m) → βCurr → ℝ)
    (xPrev : EuclideanSpace ℝ (Fin m)) (bCurr : βCurr) (xNext : EuclideanSpace ℝ (Fin m)) :
    backwardCondPDF pTransPrev pObsCurr pTransNext xPrev bCurr xNext =
      fun x ↦ backwardUnnormPDF pTransPrev pObsCurr pTransNext xPrev bCurr xNext x /
        ∫ y, backwardUnnormPDF pTransPrev pObsCurr pTransNext xPrev bCurr xNext y := by rfl

@[simp, grind =]
theorem backwardCondPDF_apply
    (pTransPrev pTransNext : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ)
    (pObsCurr : EuclideanSpace ℝ (Fin m) → βCurr → ℝ)
    (xPrev : EuclideanSpace ℝ (Fin m)) (bCurr : βCurr) (xNext x : EuclideanSpace ℝ (Fin m)) :
    backwardCondPDF pTransPrev pObsCurr pTransNext xPrev bCurr xNext x =
      backwardUnnormPDF pTransPrev pObsCurr pTransNext xPrev bCurr xNext x /
        ∫ y, backwardUnnormPDF pTransPrev pObsCurr pTransNext xPrev bCurr xNext y := by rfl

/-- Three-step hidden Markov joint density of `(xPrev, x, xNext)` and observations
`(bPrev, bCurr, bNext)`. -/
def threeStepMarkovJointPDF (pPrev : EuclideanSpace ℝ (Fin m) → ℝ)
    (pObsPrev : EuclideanSpace ℝ (Fin m) → βPrev → ℝ)
    (pTransPrev : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ)
    (pObsCurr : EuclideanSpace ℝ (Fin m) → βCurr → ℝ)
    (pTransNext : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ)
    (pObsNext : EuclideanSpace ℝ (Fin m) → βNext → ℝ)
    (bPrev : βPrev) (bCurr : βCurr) (bNext : βNext)
    (xPrev x xNext : EuclideanSpace ℝ (Fin m)) : ℝ :=
  pPrev xPrev * pObsPrev xPrev bPrev * pTransPrev xPrev x * pObsCurr x bCurr *
    pTransNext x xNext * pObsNext xNext bNext

theorem threeStepMarkovJointPDF_def (pPrev : EuclideanSpace ℝ (Fin m) → ℝ)
    (pObsPrev : EuclideanSpace ℝ (Fin m) → βPrev → ℝ)
    (pTransPrev pTransNext : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ)
    (pObsCurr : EuclideanSpace ℝ (Fin m) → βCurr → ℝ)
    (pObsNext : EuclideanSpace ℝ (Fin m) → βNext → ℝ)
    (bPrev : βPrev) (bCurr : βCurr) (bNext : βNext) :
    threeStepMarkovJointPDF pPrev pObsPrev pTransPrev pObsCurr pTransNext pObsNext
        bPrev bCurr bNext =
      fun xPrev x xNext ↦ pPrev xPrev * pObsPrev xPrev bPrev * pTransPrev xPrev x *
        pObsCurr x bCurr * pTransNext x xNext * pObsNext xNext bNext := by rfl

@[simp, grind =]
theorem threeStepMarkovJointPDF_apply (pPrev : EuclideanSpace ℝ (Fin m) → ℝ)
    (pObsPrev : EuclideanSpace ℝ (Fin m) → βPrev → ℝ)
    (pTransPrev pTransNext : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ)
    (pObsCurr : EuclideanSpace ℝ (Fin m) → βCurr → ℝ)
    (pObsNext : EuclideanSpace ℝ (Fin m) → βNext → ℝ)
    (bPrev : βPrev) (bCurr : βCurr) (bNext : βNext)
    (xPrev x xNext : EuclideanSpace ℝ (Fin m)) :
    threeStepMarkovJointPDF pPrev pObsPrev pTransPrev pObsCurr pTransNext pObsNext
        bPrev bCurr bNext xPrev x xNext =
      pPrev xPrev * pObsPrev xPrev bPrev * pTransPrev xPrev x * pObsCurr x bCurr *
        pTransNext x xNext * pObsNext xNext bNext := by rfl

/-- Boltzmann recovery `exp(-backwardSmoothPotential ... x) = backwardUnnormPDF ... x` for strictly
positive transition and observation factors. -/
theorem exp_neg_backwardSmoothPotential
    {pTransPrev pTransNext : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ}
    {pObsCurr : EuclideanSpace ℝ (Fin m) → βCurr → ℝ}
    {xPrev : EuclideanSpace ℝ (Fin m)} {bCurr : βCurr} {xNext x : EuclideanSpace ℝ (Fin m)}
    (hPrev : 0 < pTransPrev xPrev x) (hObs : 0 < pObsCurr x bCurr)
    (hNext : 0 < pTransNext x xNext) :
    0 < backwardUnnormPDF pTransPrev pObsCurr pTransNext xPrev bCurr xNext x ∧
      Real.exp (-backwardSmoothPotential pTransPrev pObsCurr pTransNext xPrev bCurr xNext x) =
        backwardUnnormPDF pTransPrev pObsCurr pTransNext xPrev bCurr xNext x := by
  have hPos : 0 < backwardUnnormPDF pTransPrev pObsCurr pTransNext xPrev bCurr xNext x := by
    rw [backwardUnnormPDF_apply]; positivity
  exact ⟨hPos, by rw [backwardSmoothPotential_apply, neg_neg, Real.exp_log hPos]⟩

/-- Exact three-step Markov conditional density proportionality: conditioning
`threeStepMarkovJointPDF` on `(xPrev, xNext)` cancels all endpoint factors and yields
`backwardCondPDF`. -/
theorem threeStepMarkov_condPDF_eq_backwardCondPDF
    {pPrev : EuclideanSpace ℝ (Fin m) → ℝ} {pObsPrev : EuclideanSpace ℝ (Fin m) → βPrev → ℝ}
    {pTransPrev pTransNext : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ}
    {pObsCurr : EuclideanSpace ℝ (Fin m) → βCurr → ℝ}
    {pObsNext : EuclideanSpace ℝ (Fin m) → βNext → ℝ}
    {bPrev : βPrev} {bCurr : βCurr} {bNext : βNext} {xPrev xNext : EuclideanSpace ℝ (Fin m)}
    (hpPrev : 0 < pPrev xPrev) (hpObsPrev : 0 < pObsPrev xPrev bPrev)
    (hpObsNext : 0 < pObsNext xNext bNext)
    (hZ : 0 < ∫ y, backwardUnnormPDF pTransPrev pObsCurr pTransNext xPrev bCurr xNext y)
    (x : EuclideanSpace ℝ (Fin m)) :
    0 < ∫ y, threeStepMarkovJointPDF pPrev pObsPrev pTransPrev pObsCurr pTransNext pObsNext
        bPrev bCurr bNext xPrev y xNext ∧
      threeStepMarkovJointPDF pPrev pObsPrev pTransPrev pObsCurr pTransNext pObsNext
          bPrev bCurr bNext xPrev x xNext /
        (∫ y, threeStepMarkovJointPDF pPrev pObsPrev pTransPrev pObsCurr pTransNext pObsNext
          bPrev bCurr bNext xPrev y xNext) =
        backwardCondPDF pTransPrev pObsCurr pTransNext xPrev bCurr xNext x := by
  let c : ℝ := pPrev xPrev * pObsPrev xPrev bPrev * pObsNext xNext bNext
  have hcPos : 0 < c := by dsimp [c]; positivity
  have hFactor : ∀ y : EuclideanSpace ℝ (Fin m),
      threeStepMarkovJointPDF pPrev pObsPrev pTransPrev pObsCurr pTransNext pObsNext
          bPrev bCurr bNext xPrev y xNext =
        c * backwardUnnormPDF pTransPrev pObsCurr pTransNext xPrev bCurr xNext y := fun y ↦ by
    rw [threeStepMarkovJointPDF_apply, backwardUnnormPDF_apply]; dsimp [c]; ring
  simp_rw [hFactor, integral_const_mul]
  exact ⟨mul_pos hcPos hZ, by rw [backwardCondPDF_apply, mul_div_mul_left _ _ hcPos.ne']⟩

/-- When `backwardUnnormPDF` is nonnegative and Lebesgue integrable with positive partition
function, `backwardCondPDF` is nonnegative, integrable, and integrates to `1` on `ℝ^m`. -/
theorem integral_backwardCondPDF
    {pTransPrev pTransNext : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ}
    {pObsCurr : EuclideanSpace ℝ (Fin m) → βCurr → ℝ}
    {xPrev : EuclideanSpace ℝ (Fin m)} {bCurr : βCurr} {xNext : EuclideanSpace ℝ (Fin m)}
    (hNonneg : ∀ x, 0 ≤ backwardUnnormPDF pTransPrev pObsCurr pTransNext xPrev bCurr xNext x)
    (hInt : Integrable (backwardUnnormPDF pTransPrev pObsCurr pTransNext xPrev bCurr xNext) volume)
    (hZ : 0 < ∫ y, backwardUnnormPDF pTransPrev pObsCurr pTransNext xPrev bCurr xNext y) :
    (∀ x, 0 ≤ backwardCondPDF pTransPrev pObsCurr pTransNext xPrev bCurr xNext x) ∧
      Integrable (backwardCondPDF pTransPrev pObsCurr pTransNext xPrev bCurr xNext) volume ∧
      ∫ x, backwardCondPDF pTransPrev pObsCurr pTransNext xPrev bCurr xNext x = 1 :=
  ⟨fun x ↦ div_nonneg (hNonneg x) hZ.le, hInt.div_const _, by
    rw [backwardCondPDF_def, integral_div, div_self hZ.ne']⟩

/-- Exact self-normalized implicit-sampling unbiasedness for single-step backward smoothing: any
`IsImplicitSampleMap` for `backwardSmoothPotential` produces exact conditional expectations against
`backwardCondPDF`. -/
theorem selfNormalized_backwardSmoothPotential_eq
    {pTransPrev pTransNext : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ}
    {pObsCurr : EuclideanSpace ℝ (Fin m) → βCurr → ℝ}
    {xPrev : EuclideanSpace ℝ (Fin m)} {bCurr : βCurr} {xNext : EuclideanSpace ℝ (Fin m)}
    {φ : EuclideanSpace ℝ (Fin m) → ℝ} {X : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin m))}
    (hPrev : ∀ x, 0 < pTransPrev xPrev x) (hObs : ∀ x, 0 < pObsCurr x bCurr)
    (hNext : ∀ x, 0 < pTransNext x xNext)
    (hInt : Integrable (backwardUnnormPDF pTransPrev pObsCurr pTransNext xPrev bCurr xNext) volume)
    (hX : IsImplicitSampleMap
      (backwardSmoothPotential pTransPrev pObsCurr pTransNext xPrev bCurr xNext) φ X U)
    (ψ : EuclideanSpace ℝ (Fin m) → ℝ) :
    0 < ∫ ξ, implicitWeight φ X ξ ∂(stdRefMeasure m) ∧
      (∫ ξ, ψ (X ξ) * implicitWeight φ X ξ ∂(stdRefMeasure m)) /
          (∫ ξ, implicitWeight φ X ξ ∂(stdRefMeasure m)) =
        ∫ x, ψ x * backwardCondPDF pTransPrev pObsCurr pTransNext xPrev bCurr xNext x := by
  have hExpApply : ∀ x, Real.exp
      (-backwardSmoothPotential pTransPrev pObsCurr pTransNext xPrev bCurr xNext x) =
      backwardUnnormPDF pTransPrev pObsCurr pTransNext xPrev bCurr xNext x :=
    fun x ↦ (exp_neg_backwardSmoothPotential (hPrev x) (hObs x) (hNext x)).2
  obtain ⟨hWPos, hRatio⟩ := selfNormalized_implicitWeight_eq hX ((funext hExpApply) ▸ hInt) ψ
  refine ⟨hWPos, ?_⟩
  rw [hRatio]; simp_rw [backwardCondPDF_apply, ← hExpApply, ← mul_div_assoc]; rw [integral_div]

private lemma multivariateGaussianPDFReal_le_const {n : ℕ}
    (μ : EuclideanSpace ℝ (Fin n)) {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef)
    (y : EuclideanSpace ℝ (Fin n)) :
    TauCeti.Probability.multivariateGaussianPDFReal μ S y ≤
      (2 * Real.pi) ^ (-(n : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) := by
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def, Fintype.card_fin]
  have hInnerNonneg : 0 ≤ ⟪y - μ, S⁻¹.toEuclideanLin (y - μ)⟫ := by
    by_cases hv : y - μ = 0
    · simp [hv]
    · exact (posDef_inner_toEuclideanLin_pos hS.inv hv).le
  have hExpLe : Real.exp (-⟪y - μ, S⁻¹.toEuclideanLin (y - μ)⟫ / 2) ≤ 1 := by
    rw [Real.exp_le_one_iff]; linarith
  have hPrefPos : 0 ≤ (2 * Real.pi) ^ (-(n : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) :=
    mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg hS.det_pos.le _)
  exact (mul_le_mul_of_nonneg_left hExpLe hPrefPos).trans (by rw [mul_one])

private lemma eulerTransitionPDF_le_of_gMin
    (f : EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin m))
    {gDiag : EuclideanSpace ℝ (Fin m) → ℝ → Fin m → ℝ}
    {δ t : ℝ} (hδ : 0 < δ) {gMin : ℝ} (hgMinPos : 0 < gMin)
    (hgMin : ∀ x i, gMin ≤ |gDiag x t i|) (x xNext : EuclideanSpace ℝ (Fin m)) :
    eulerTransitionPDF f gDiag δ t x xNext ≤ (2 * Real.pi * δ * gMin ^ 2) ^ (-(m : ℝ) / 2) := by
  have hgNe : ∀ i, gDiag x t i ≠ 0 := fun i h0 ↦ by
    have hle := hgMin x i; rw [h0, abs_zero] at hle; linarith
  have hBasePos : 0 < δ * gMin ^ 2 := by positivity
  have hDetGe : (δ * gMin ^ 2) ^ m ≤ (eulerTransitionCov gDiag δ t x).det := by
    rw [eulerTransitionCov_def, Matrix.det_diagonal]
    have hTerm : ∀ i : Fin m, δ * gMin ^ 2 ≤ δ * (gDiag x t i) ^ 2 := fun i ↦
      mul_le_mul_of_nonneg_left
        (sq_abs (gDiag x t i) ▸ pow_le_pow_left₀ hgMinPos.le (hgMin x i) 2) hδ.le
    have hProd : ∀ s : Finset (Fin m),
        (δ * gMin ^ 2) ^ s.card ≤ ∏ i ∈ s, δ * (gDiag x t i) ^ 2 := by
      intro s; induction s using Finset.induction_on with
      | empty => simp
      | insert a u ha ih =>
        rw [Finset.card_insert_of_notMem ha, pow_succ', Finset.prod_insert ha]
        exact mul_le_mul (hTerm a) ih (pow_nonneg hBasePos.le _) (hBasePos.le.trans (hTerm a))
    simpa using hProd Finset.univ
  have hDetPow : (eulerTransitionCov gDiag δ t x).det ^ (-(1 : ℝ) / 2) ≤
      ((δ * gMin ^ 2) ^ m) ^ (-(1 : ℝ) / 2) :=
    Real.rpow_le_rpow_of_nonpos (pow_pos hBasePos m) hDetGe (by norm_num)
  have hPiPos : 0 < 2 * Real.pi := by positivity
  have hSimplify : (2 * Real.pi) ^ (-(m : ℝ) / 2) * ((δ * gMin ^ 2) ^ m) ^ (-(1 : ℝ) / 2) =
      (2 * Real.pi * δ * gMin ^ 2) ^ (-(m : ℝ) / 2) := by
    rw [← Real.rpow_natCast (δ * gMin ^ 2) m, ← Real.rpow_mul hBasePos.le]
    have hExp : (m : ℝ) * (-(1 : ℝ) / 2) = -(m : ℝ) / 2 := by ring
    rw [hExp, ← Real.mul_rpow hPiPos.le hBasePos.le]; congr 1; ring
  rw [eulerTransitionPDF_def]
  calc TauCeti.Probability.multivariateGaussianPDFReal (eulerTransitionMean f δ t x)
        (eulerTransitionCov gDiag δ t x) xNext
        ≤ (2 * Real.pi) ^ (-(m : ℝ) / 2) *
            (eulerTransitionCov gDiag δ t x).det ^ (-(1 : ℝ) / 2) :=
          multivariateGaussianPDFReal_le_const (eulerTransitionMean f δ t x)
            (posDef_eulerTransitionCov hδ hgNe) xNext
    _ ≤ (2 * Real.pi) ^ (-(m : ℝ) / 2) * ((δ * gMin ^ 2) ^ m) ^ (-(1 : ℝ) / 2) :=
        mul_le_mul_of_nonneg_left hDetPow (Real.rpow_nonneg hPiPos.le _)
    _ = (2 * Real.pi * δ * gMin ^ 2) ^ (-(m : ℝ) / 2) := hSimplify

private lemma continuous_obsGaussianPDF_fst {k l : ℕ}
    (h : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k)) (hContH : Continuous h)
    (G : Matrix (Fin k) (Fin l) ℝ) (b : EuclideanSpace ℝ (Fin k)) :
    Continuous fun x ↦ obsGaussianPDF h G x b := by
  let S : Matrix (Fin k) (Fin k) ℝ := obsNoiseCov G
  let L : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k) :=
    S⁻¹.toEuclideanLin.toContinuousLinearMap
  have hEq : (fun x ↦ obsGaussianPDF h G x b) = fun x ↦
      (2 * Real.pi) ^ (-(k : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) *
        Real.exp (-⟪b - h x, L (b - h x)⟫ / 2) := by
    ext x; rw [obsGaussianPDF_apply, TauCeti.Probability.multivariateGaussianPDFReal_def,
      Fintype.card_fin]; rfl
  rw [hEq]; fun_prop

private lemma inner_inv_diagonal_toEuclideanLin {d : Fin m → ℝ} (hd : ∀ i, d i ≠ 0)
    (v : EuclideanSpace ℝ (Fin m)) :
    ⟪v, (Matrix.diagonal d)⁻¹.toEuclideanLin v⟫ = ∑ i : Fin m, (d i)⁻¹ * (v i) ^ 2 := by
  have hInv : (Matrix.diagonal d)⁻¹ = Matrix.diagonal fun i ↦ (d i)⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_; rw [Matrix.diagonal_mul_diagonal]
    ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply, mul_inv_cancel₀ (hd i)]
  rw [hInv, PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hApp : ((Matrix.diagonal fun i ↦ (d i)⁻¹).toEuclideanLin v) i = (d i)⁻¹ * v i := by
    simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.diagonal_apply]
  rw [hApp, RCLike.inner_apply, conj_trivial]; ring

private lemma continuous_eulerTransitionPDF_fst
    (f : EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin m))
    {gDiag : EuclideanSpace ℝ (Fin m) → ℝ → Fin m → ℝ}
    (hContF : Continuous f.uncurry)
    (hContG : Continuous fun p : EuclideanSpace ℝ (Fin m) × ℝ ↦ gDiag p.1 p.2)
    {δ : ℝ} (hδ : 0 < δ) (t : ℝ) (hg : ∀ x i, gDiag x t i ≠ 0)
    (xNext : EuclideanSpace ℝ (Fin m)) :
    Continuous fun x ↦ eulerTransitionPDF f gDiag δ t x xNext := by
  let d : EuclideanSpace ℝ (Fin m) → Fin m → ℝ := fun x i ↦ δ * (gDiag x t i) ^ 2
  have hdPos : ∀ x i, 0 < d x i := fun x i ↦ by
    have := sq_pos_of_ne_zero (hg x i); dsimp [d]; positivity
  have hdCont : ∀ i, Continuous fun x ↦ d x i := fun i ↦ by
    have hGi : Continuous fun x ↦ gDiag x t i :=
      (continuous_apply i).comp (hContG.comp (continuous_id.prodMk continuous_const))
    dsimp [d]; fun_prop
  let v : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) := fun x ↦ xNext - (x + δ • f x t)
  have hvCont : Continuous v := by
    have hfCont : Continuous fun x ↦ f x t := hContF.comp (continuous_id.prodMk continuous_const)
    change Continuous fun x ↦ xNext - (x + δ • f x t); fun_prop
  have hDetCont : Continuous fun x ↦ (eulerTransitionCov gDiag δ t x).det := by
    have hDetEq : (fun x ↦ (eulerTransitionCov gDiag δ t x).det) = fun x ↦ ∏ i : Fin m, d x i := by
      ext x; rw [eulerTransitionCov_def, Matrix.det_diagonal]
    have hProd : ∀ s : Finset (Fin m), Continuous fun x ↦ ∏ i ∈ s, d x i := by
      intro s; induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert a u ha ih => simp_rw [Finset.prod_insert ha]; exact (hdCont a).mul ih
    rw [hDetEq]; exact hProd Finset.univ
  have hQuadCont : Continuous fun x ↦
      ⟪v x, (eulerTransitionCov gDiag δ t x)⁻¹.toEuclideanLin (v x)⟫ := by
    have hQuadEq : (fun x ↦ ⟪v x, (eulerTransitionCov gDiag δ t x)⁻¹.toEuclideanLin (v x)⟫) =
        fun x ↦ ∑ i : Fin m, (d x i)⁻¹ * (v x i) ^ 2 := by
      ext x; rw [eulerTransitionCov_def]
      exact inner_inv_diagonal_toEuclideanLin (fun i ↦ (hdPos x i).ne') (v x)
    have hSum : ∀ s : Finset (Fin m), Continuous fun x ↦ ∑ i ∈ s, (d x i)⁻¹ * (v x i) ^ 2 := by
      intro s; induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert a u ha ih =>
        have haCont : Continuous fun x ↦ (d x a)⁻¹ * (v x a) ^ 2 :=
          ((hdCont a).inv₀ fun x ↦ (hdPos x a).ne').mul
            (((EuclideanSpace.proj (𝕜 := ℝ) a).continuous.comp hvCont).pow 2)
        simp_rw [Finset.sum_insert ha]; exact haCont.add ih
    rw [hQuadEq]; exact hSum Finset.univ
  have hEq : (fun x ↦ eulerTransitionPDF f gDiag δ t x xNext) = fun x ↦
      (2 * Real.pi) ^ (-(m : ℝ) / 2) * ((eulerTransitionCov gDiag δ t x).det) ^ (-(1 : ℝ) / 2) *
        Real.exp (-⟪v x, (eulerTransitionCov gDiag δ t x)⁻¹.toEuclideanLin (v x)⟫ / 2) := by
    ext x; rw [eulerTransitionPDF_apply, TauCeti.Probability.multivariateGaussianPDFReal_def,
      Fintype.card_fin]
  rw [hEq]
  exact (continuous_const.mul (hDetCont.rpow_const fun x ↦
    Or.inl (posDef_eulerTransitionCov hδ (hg x)).det_pos.ne')).mul
    (Real.continuous_exp.comp (hQuadCont.neg.div_const 2))

/-- Concrete instantiation of `backwardUnnormPDF` on Euler–Maruyama SDE transitions and nonlinear
Gaussian observations, establishing strict positivity and Lebesgue integrability for every state
pair `(xPrev, xNext)` and observation `bCurr` under uniform non-degeneracy
`gMin ≤ |gDiag x tCurr i|` (`0 < gMin`). -/
theorem backwardUnnormPDF_euler_pos_and_integrable {k l : ℕ}
    (f : EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin m))
    {gDiag : EuclideanSpace ℝ (Fin m) → ℝ → Fin m → ℝ}
    (h : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k))
    (hContF : Continuous f.uncurry)
    (hContG : Continuous fun p : EuclideanSpace ℝ (Fin m) × ℝ ↦ gDiag p.1 p.2)
    (hContH : Continuous h) {G : Matrix (Fin k) (Fin l) ℝ} (hG : (obsNoiseCov G).PosDef)
    {δ : ℝ} (hδ : 0 < δ) {tPrev tCurr : ℝ}
    {gMin : ℝ} (hgMinPos : 0 < gMin) (hgMin : ∀ x i, gMin ≤ |gDiag x tCurr i|)
    {xPrev xNext : EuclideanSpace ℝ (Fin m)} (hgPrev : ∀ i, gDiag xPrev tPrev i ≠ 0)
    (bCurr : EuclideanSpace ℝ (Fin k)) :
    (∀ x, 0 < backwardUnnormPDF
      (fun u v ↦ eulerTransitionPDF f gDiag δ tPrev u v) (obsGaussianPDF h G)
      (fun u v ↦ eulerTransitionPDF f gDiag δ tCurr u v) xPrev bCurr xNext x) ∧
    Integrable (backwardUnnormPDF
      (fun u v ↦ eulerTransitionPDF f gDiag δ tPrev u v) (obsGaussianPDF h G)
      (fun u v ↦ eulerTransitionPDF f gDiag δ tCurr u v) xPrev bCurr xNext) volume := by
  have hgCurr : ∀ x i, gDiag x tCurr i ≠ 0 := fun x i h0 ↦ by
    have hle := hgMin x i; rw [h0, abs_zero] at hle; linarith
  let pUnnorm := backwardUnnormPDF
    (fun u v ↦ eulerTransitionPDF f gDiag δ tPrev u v) (obsGaussianPDF h G)
    (fun u v ↦ eulerTransitionPDF f gDiag δ tCurr u v) xPrev bCurr xNext
  have hPosAll : ∀ x, 0 < pUnnorm x := fun x ↦
    (exp_neg_backwardSmoothPotential (eulerTransitionPDF_pos f hδ hgPrev x)
      (obsGaussianPDF_pos h hG x bCurr) (eulerTransitionPDF_pos f hδ (hgCurr x) xNext)).1
  refine ⟨hPosAll, ?_⟩
  let cObs : ℝ := (2 * Real.pi) ^ (-(k : ℝ) / 2) * (obsNoiseCov G).det ^ (-(1 : ℝ) / 2)
  let cNext : ℝ := (2 * Real.pi * δ * gMin ^ 2) ^ (-(m : ℝ) / 2)
  let C : ℝ := cObs * cNext
  have hcObsNonneg : 0 ≤ cObs :=
    mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg hG.det_pos.le _)
  have hAESM : AEStronglyMeasurable pUnnorm volume := by
    have hM1 : Measurable fun x ↦ eulerTransitionPDF f gDiag δ tPrev xPrev x := by
      rw [eulerTransitionPDF_def]
      exact TauCeti.Probability.measurable_multivariateGaussianPDFReal _ _
    exact ((hM1.mul (continuous_obsGaussianPDF_fst h hContH G bCurr).measurable).mul
      (continuous_eulerTransitionPDF_fst f hContF hContG hδ tCurr hgCurr xNext).measurable
      ).aestronglyMeasurable
  refine ((integrable_eulerTransitionPDF f hδ hgPrev).const_mul C).mono' hAESM
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (hPosAll x).le]
  change eulerTransitionPDF f gDiag δ tPrev xPrev x * obsGaussianPDF h G x bCurr *
    eulerTransitionPDF f gDiag δ tCurr x xNext ≤ _
  have hObsLe : obsGaussianPDF h G x bCurr ≤ cObs := by
    rw [obsGaussianPDF_apply]; exact multivariateGaussianPDFReal_le_const (h x) hG bCurr
  have hProdLe : obsGaussianPDF h G x bCurr * eulerTransitionPDF f gDiag δ tCurr x xNext ≤ C :=
    mul_le_mul hObsLe (eulerTransitionPDF_le_of_gMin f hδ hgMinPos hgMin x xNext)
      (eulerTransitionPDF_nonneg _ _ _ _ _ _) hcObsNonneg
  calc eulerTransitionPDF f gDiag δ tPrev xPrev x * obsGaussianPDF h G x bCurr *
        eulerTransitionPDF f gDiag δ tCurr x xNext
      = eulerTransitionPDF f gDiag δ tPrev xPrev x *
          (obsGaussianPDF h G x bCurr * eulerTransitionPDF f gDiag δ tCurr x xNext) := by ring
    _ ≤ eulerTransitionPDF f gDiag δ tPrev xPrev x * C :=
        mul_le_mul_of_nonneg_left hProdLe (eulerTransitionPDF_nonneg _ _ _ _ _ _)
    _ = C * eulerTransitionPDF f gDiag δ tPrev xPrev x := by ring

end BackwardSmoothing

end Papers.arxiv_1005_4002
