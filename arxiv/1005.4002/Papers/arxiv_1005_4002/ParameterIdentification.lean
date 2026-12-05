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

public import PaperLib.Probability.StochasticApproximation.RobbinsMonro
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

import Mathlib.Probability.Distributions.Gaussian.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Stochastic-Approximation Parameter Identification via Filter Increment Autocorrelation

This module formalizes Section 6 ("Parameter identification") of Chorin, Morzfeld, and Tu,
*Implicit particle filters for data assimilation* (`arXiv:1005.4002v1`), in Lean with standard
axioms:

1. **Robbins–Monro parameter identification recursion**: scalar parameter update
   `σ_{n+1} = σ_n - α_n T_n(σ_n)`, equivalence with `ProbabilityTheory.robbinsMonroIter`,
   Robbins–Monro step-size verification for the harmonic schedule `a_n = 1 / (n + 1)`, and
   almost-sure as well as mean-square convergence to the true parameter `σ*` for uniformly bounded
   filter statistics.
2. **Normalized lag-1 increment autocorrelation statistic**: deterministic uniform bound
   `|T(σ)| ≤ |C|`, segmented lag-1 estimator across `S` segments, deterministic antisymmetry under
   alternating sign flips `Δ_k ↦ (-1)^k Δ_k`, and exact zero expectation under mutually independent
   symmetric increments (specializing to arbitrary centered Gaussian product measures).
3. **Random-walk state-space filter innovations and parameter identifiability**: concrete
   discretized Brownian state-space model `x_k = ∑_{j ≤ k} w_j`, `b_k = x_k + η_k` on the product
   Gaussian space, scalar Bayesian/Kalman filter recursion parameterized by candidate step variance
   `v = σ δ`, joint Gaussianity and mutual independence of all estimated increments
   `Δ_0, …, Δ_{m+1}` at the true variance `v = v*` (giving `E[T(σ*)] = 0`), and the exact step-1
   lag-1 covariance mismatch identity `E[Δ_1 Δ_0] = K_1 K_0 s (v* - v) / (v + s)` characterizing
   `v = v*` (note that `covariance_rwFilterIncrement_mismatch_sign` gives the opposite sign to
   `C > 0` in Equation (11), `σ_{n+1} = σ_n - α_n T(σ_n)`, since `E[Δ_1 Δ_0] < 0` when `v > v*`).
4. **Gaussian empirical variance reconstruction benchmark**: exact mean `v` and variance `2 v^2 / N`
   of `(1 / N) ∑_{i=1}^N Z_i^2` for `N` i.i.d. `N(0, v)` observations, specialization to
   `0.02 * v^2` at `N = 100`, and comparison with the prose expression `0.16 * v`.

## Main declarations

* `Papers.«arxiv-1005.4002».paramIdentStep`, `Papers.«arxiv-1005.4002».paramIdentIter`,
  `Papers.«arxiv-1005.4002».harmonicParamStep`,
  `Papers.«arxiv-1005.4002».isRobbinsMonroStepSize_harmonicParamStep`,
  `Papers.«arxiv-1005.4002».paramIdentIter_ae_tendsto_of_gladyshev_bdd`,
  `Papers.«arxiv-1005.4002».paramIdentIter_ae_and_l2_tendsto_of_stronglyMonotone_bdd`.
* `Papers.«arxiv-1005.4002».lagOneAutocorr`, `Papers.«arxiv-1005.4002».segmentedLagOneAutocorr`,
  `Papers.«arxiv-1005.4002».abs_lagOneAutocorr_le`, `Papers.«arxiv-1005.4002».altSignFlip`,
  `Papers.«arxiv-1005.4002».lagOneAutocorr_altSignFlip`,
  `Papers.«arxiv-1005.4002».integral_lagOneAutocorr_eq_zero_of_iIndepFun_symm`,
  `Papers.«arxiv-1005.4002».integral_lagOneAutocorr_pi_gaussianReal_eq_zero`.
* `Papers.«arxiv-1005.4002».rwSampleSpace`, `Papers.«arxiv-1005.4002».rwMeasure`,
  `Papers.«arxiv-1005.4002».rwState`, `Papers.«arxiv-1005.4002».rwObs`,
  `Papers.«arxiv-1005.4002».rwFilterVar`, `Papers.«arxiv-1005.4002».rwKalmanGain`,
  `Papers.«arxiv-1005.4002».rwFilterMean`, `Papers.«arxiv-1005.4002».rwFilterIncrement`,
  `Papers.«arxiv-1005.4002».iIndepFun_rwFilterIncrement_at_true_param`,
  `Papers.«arxiv-1005.4002».integral_lagOneAutocorr_rwFilterIncrement_eq_zero`,
  `Papers.«arxiv-1005.4002».covariance_rwFilterIncrement_mismatch`.
* `Papers.«arxiv-1005.4002».reconstructedGaussianVar`,
  `Papers.«arxiv-1005.4002».integral_reconstructedGaussianVar`,
  `Papers.«arxiv-1005.4002».variance_reconstructedGaussianVar`,
  `Papers.«arxiv-1005.4002».variance_reconstructedGaussianVar_100`,
  `Papers.«arxiv-1005.4002».variance_reconstructedGaussianVar_100_ne_paper_claim`.

## Source correspondence

* `CMT10.tex`, Section 6 (lines 727–835) in `arXiv:1005.4002v1`:
  - Equation (11) and harmonic step schedule (lines 738–781): `paramIdentStep`,
    `paramIdentIter`, `harmonicParamStep`, `isRobbinsMonroStepSize_harmonicParamStep`,
    `paramIdentIter_ae_tendsto_of_gladyshev_bdd`,
    `paramIdentIter_ae_and_l2_tendsto_of_stronglyMonotone_bdd`.
  - Equation (12), lag-1 increment statistic, and segmentation (lines 761–770, 782–790):
    `lagOneAutocorr`, `segmentedLagOneAutocorr`, `abs_lagOneAutocorr_le`,
    `integral_lagOneAutocorr_eq_zero_of_iIndepFun_symm`,
    `integral_lagOneAutocorr_pi_gaussianReal_eq_zero`.
  - Discretized Brownian motion with Gaussian observation noise (lines 754–772): `rwState`, `rwObs`,
    `rwFilterVar`, `rwKalmanGain`, `rwFilterMean`, `rwFilterIncrement`,
    `iIndepFun_rwFilterIncrement_at_true_param`,
    `integral_lagOneAutocorr_rwFilterIncrement_eq_zero`, `covariance_rwFilterIncrement_mismatch`.
  - Empirical Gaussian variance reconstruction from `N = 100` samples (lines 792–803):
    `reconstructedGaussianVar`, `integral_reconstructedGaussianVar`,
    `variance_reconstructedGaussianVar`, `variance_reconstructedGaussianVar_100`,
    `variance_reconstructedGaussianVar_100_ne_paper_claim`.

## Formalization Notes

* Section 6, lines 795–798 (`arXiv:1005.4002v1`): for `N = 100` independent samples `Z_i ~ N(0, v)`
  with mean `0` and variance `v`, the empirical variance `(1 / 100) ∑_{i=1}^{100} Z_i^2` has mean
  `v` and exact variance `2 v^2 / 100 = 0.02 * v^2` (standard deviation `√0.02 * v ≈ 0.1414 * v`),
  rather than variance `0.16 * v`, which disagrees for every `v > 0` with `v ≠ 8` (in particular at
  `v = 10⁻²` and `v = 1`); see `variance_reconstructedGaussianVar_100` and
  `variance_reconstructedGaussianVar_100_ne_paper_claim`, as documented in
  `Papers/arxiv-1005.4002/README.md` (`## Formalization Notes`).
-/

public section

open MeasureTheory ProbabilityTheory Filter Finset Topology
open scoped NNReal ENNReal MeasureTheory ProbabilityTheory InnerProductSpace

namespace Papers.arxiv_1005_4002

/-! ### Section 1: Robbins–Monro Parameter Identification Iteration -/

/-- One-step Robbins–Monro scalar parameter update `σ - α * Tval`. -/
def paramIdentStep (α σ Tval : ℝ) : ℝ := σ - α * Tval

/-- Definitional unfolding of `paramIdentStep`. -/
lemma paramIdentStep_def (α σ Tval : ℝ) : paramIdentStep α σ Tval = σ - α * Tval := by rfl

/-- Evaluation formula for `paramIdentStep`. -/
@[simp, grind =]
lemma paramIdentStep_apply (α σ Tval : ℝ) : paramIdentStep α σ Tval = σ - α * Tval := by rfl

/-- Recursive parameter-identification sequence `σ_{n+1} = σ_n - α_n * T_n(σ_n)` driven by step
sizes `α : ℕ → ℝ` and step-dependent scalar statistics `T : ℕ → ℝ → ℝ` from initial guess `σ₀`. -/
def paramIdentIter (α : ℕ → ℝ) (T : ℕ → ℝ → ℝ) (σ₀ : ℝ) : ℕ → ℝ
  | 0 => σ₀
  | n + 1 => paramIdentStep (α n) (paramIdentIter α T σ₀ n) (T n (paramIdentIter α T σ₀ n))

/-- Structural pattern-matching characterization of `paramIdentIter`. -/
lemma paramIdentIter_def (α : ℕ → ℝ) (T : ℕ → ℝ → ℝ) (σ₀ : ℝ) (n : ℕ) :
    paramIdentIter α T σ₀ n =
      match n with
      | 0 => σ₀
      | m + 1 =>
        paramIdentStep (α m) (paramIdentIter α T σ₀ m) (T m (paramIdentIter α T σ₀ m)) := by
  cases n <;> rfl

/-- Initial value `paramIdentIter α T σ₀ 0 = σ₀`. -/
@[simp, grind =]
lemma paramIdentIter_zero (α : ℕ → ℝ) (T : ℕ → ℝ → ℝ) (σ₀ : ℝ) :
    paramIdentIter α T σ₀ 0 = σ₀ := by rfl

/-- One-step recursion `paramIdentIter α T σ₀ (n + 1) = σ_n - α_n * T_n(σ_n)`. -/
@[simp, grind =]
lemma paramIdentIter_succ (α : ℕ → ℝ) (T : ℕ → ℝ → ℝ) (σ₀ : ℝ) (n : ℕ) :
    paramIdentIter α T σ₀ (n + 1) =
      paramIdentIter α T σ₀ n - α n * T n (paramIdentIter α T σ₀ n) := by rfl

/-- Exact pathwise identification of `paramIdentIter` with `ProbabilityTheory.robbinsMonroIter`
for any mean response function `barT : ℝ → ℝ` and residual noise `T_k(σ_k) - barT(σ_k)`. -/
theorem paramIdentIter_eq_robbinsMonroIter (barT : ℝ → ℝ) (α : ℕ → ℝ) (T : ℕ → ℝ → ℝ)
    (σ₀ : ℝ) (n : ℕ) :
    paramIdentIter α T σ₀ n =
      robbinsMonroIter barT α
        (fun k ↦ T k (paramIdentIter α T σ₀ k) - barT (paramIdentIter α T σ₀ k)) σ₀ n := by
  induction n with
  | zero => rw [paramIdentIter_zero, robbinsMonroIter_zero]
  | succ k ih => rw [paramIdentIter_succ, robbinsMonroIter_succ, ← ih, smul_eq_mul]; ring

/-- Harmonic parameter-identification step-size schedule `a_n = 1 / (n + 1)` (`a_0 = 1` in
0-indexed form, matching `a_1 = 1, a_n = 1 / n` in 1-indexed notation). -/
noncomputable def harmonicParamStep (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

/-- Definitional unfolding of `harmonicParamStep`. -/
lemma harmonicParamStep_def (n : ℕ) : harmonicParamStep n = 1 / ((n : ℝ) + 1) := by rfl

/-- Evaluation formula for `harmonicParamStep`. -/
@[simp, grind =]
lemma harmonicParamStep_apply (n : ℕ) : harmonicParamStep n = 1 / ((n : ℝ) + 1) := by rfl

/-- At `n = 0` (the first iteration), `harmonicParamStep 0 = 1`. -/
@[grind =]
lemma harmonicParamStep_zero : harmonicParamStep 0 = 1 := by norm_num [harmonicParamStep]

/-- Identification of `harmonicParamStep` with `ProbabilityTheory.polyStepSize 1 1 1`. -/
theorem harmonicParamStep_eq_polyStepSize : harmonicParamStep = polyStepSize 1 1 1 := by
  ext n; rw [harmonicParamStep_apply, polyStepSize_apply, Real.rpow_one]

/-- The harmonic schedule `harmonicParamStep` satisfies the Robbins–Monro step-size conditions
`0 ≤ a_n`, `¬ Summable a`, and `Summable (fun n ↦ a_n ^ 2)`. -/
theorem isRobbinsMonroStepSize_harmonicParamStep : IsRobbinsMonroStepSize harmonicParamStep := by
  rw [harmonicParamStep_eq_polyStepSize]
  exact (isRobbinsMonroStepSize_polyStepSize_iff one_pos one_pos).mpr ⟨by norm_num, le_rfl⟩

/-- Pointwise nonnegativity, divergence of `∑ a_n`, and convergence of `∑ a_n^2` for
`harmonicParamStep`. -/
theorem harmonicParamStep_properties :
    (∀ n, 0 ≤ harmonicParamStep n) ∧
      ¬ Summable harmonicParamStep ∧
      Summable (fun n ↦ (harmonicParamStep n) ^ 2) :=
  isRobbinsMonroStepSize_iff.mp isRobbinsMonroStepSize_harmonicParamStep

private lemma bdd_mean_and_noise_bounds {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {barT : ℝ → ℝ} {T : ℕ → Ω → ℝ → ℝ}
    {σSeq : ℕ → Ω → ℝ} {B : ℝ}
    (hbarT_bdd : ∀ σ : ℝ, |barT σ| ≤ B) (hT_bdd : ∀ n ω σ, |T n ω σ| ≤ B)
    (hT_meas : ∀ n, StronglyMeasurable[ℱ (n + 1)] (fun ω ↦ T n ω (σSeq n ω)))
    (hbarT_meas : ∀ n, StronglyMeasurable[ℱ n] (fun ω ↦ barT (σSeq n ω)))
    (hT_cond : ∀ n, μ[fun ω ↦ T n ω (σSeq n ω) - barT (σSeq n ω) | ℱ n] =ᵐ[μ] 0) :
    let ξ : ℕ → Ω → ℝ := fun n ω ↦ T n ω (σSeq n ω) - barT (σSeq n ω)
    IsMartingaleDifference ξ ℱ μ ∧
      (∀ n, MemLp (ξ n) 2 μ) ∧
      (∀ n, ∫ ω, ‖ξ n ω‖ ^ 2 ∂μ ≤ (2 * B) ^ 2) ∧
      (∀ n (xStar : ℝ), μ[fun ω ↦ ‖ξ n ω‖ ^ 2 | ℱ n] ≤ᵐ[μ]
        fun ω ↦ (2 * B) ^ 2 * (1 + ‖σSeq n ω - xStar‖ ^ 2)) := by
  intro ξ
  have hξ_meas : ∀ n, StronglyMeasurable[ℱ (n + 1)] (ξ n) := fun n ↦
    (hT_meas n).sub ((hbarT_meas n).mono (ℱ.mono (Nat.le_succ n)))
  have hξ_pt : ∀ n ω, ‖ξ n ω‖ ≤ 2 * B := fun n ω ↦ by
    dsimp only [ξ]; rw [Real.norm_eq_abs]
    linarith [abs_sub (T n ω (σSeq n ω)) (barT (σSeq n ω)),
      hT_bdd n ω (σSeq n ω), hbarT_bdd (σSeq n ω)]
  have hξ_L2 : ∀ n, MemLp (ξ n) 2 μ := fun n ↦
    MemLp.of_bound ((hξ_meas n).mono (ℱ.le (n + 1))).aestronglyMeasurable (2 * B)
      (ae_of_all _ (hξ_pt n))
  have hξ_sq_pt : ∀ n ω, ‖ξ n ω‖ ^ 2 ≤ (2 * B) ^ 2 := fun n ω ↦
    pow_le_pow_left₀ (norm_nonneg _) (hξ_pt n ω) 2
  have hξ_var : ∀ n, ∫ ω, ‖ξ n ω‖ ^ 2 ∂μ ≤ (2 * B) ^ 2 := fun n ↦
    (integral_mono ((hξ_L2 n).integrable_norm_pow (by norm_num)) (integrable_const _)
      (hξ_sq_pt n)).trans_eq (by simp)
  refine ⟨isMartingaleDifference_iff.mpr
    ⟨hξ_meas, fun n ↦ (hξ_L2 n).integrable one_le_two, hT_cond⟩, hξ_L2, hξ_var, fun n xStar ↦ ?_⟩
  have hcond_le := condExp_mono (m := ℱ n) ((hξ_L2 n).integrable_norm_pow (by norm_num))
    (integrable_const _) (ae_of_all _ (hξ_sq_pt n))
  filter_upwards [hcond_le] with ω hω
  rw [condExp_const (ℱ.le n)] at hω
  have hnn : 0 ≤ ‖σSeq n ω - xStar‖ ^ 2 := sq_nonneg _
  exact hω.trans (by nlinarith [sq_nonneg (2 * B)])

/-- Almost-sure Gladyshev convergence of `paramIdentIter` to `σStar` on a probability space when
the filter statistic `T_n` is uniformly bounded by `B ≥ 0`, has conditional mean `barT(σ_n)` given
`ℱ_n`, and `barT` satisfies acute-angle coercivity `(σ - σStar) * barT σ ≥ 0` with strict
positivity away from `σStar`. -/
theorem paramIdentIter_ae_tendsto_of_gladyshev_bdd
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {α : ℕ → ℝ} {barT : ℝ → ℝ} {T : ℕ → Ω → ℝ → ℝ}
    {σ₀ : Ω → ℝ} {σStar B : ℝ}
    (hα : IsRobbinsMonroStepSize α)
    (hσ₀_meas : StronglyMeasurable[ℱ 0] σ₀) (hσ₀_L2 : MemLp σ₀ 2 μ)
    (hbarT_cont : Continuous barT)
    (hbarT_bdd : ∀ σ : ℝ, |barT σ| ≤ B) (hT_bdd : ∀ n ω σ, |T n ω σ| ≤ B)
    (hT_meas : ∀ n, StronglyMeasurable[ℱ (n + 1)]
      (fun ω ↦ T n ω (paramIdentIter α (fun k ↦ T k ω) (σ₀ ω) n)))
    (hT_cond : ∀ n, μ[fun ω ↦ T n ω (paramIdentIter α (fun k ↦ T k ω) (σ₀ ω) n) -
      barT (paramIdentIter α (fun k ↦ T k ω) (σ₀ ω) n) | ℱ n] =ᵐ[μ] 0)
    (hbarT_nonneg : ∀ σ : ℝ, 0 ≤ (σ - σStar) * barT σ)
    (hbarT_coercive : ∀ ε > 0, ∃ δ > 0, ∀ σ : ℝ, ε ≤ |σ - σStar| → δ ≤ (σ - σStar) * barT σ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ paramIdentIter α (fun k ↦ T k ω) (σ₀ ω) n) atTop (𝓝 σStar) := by
  let σSeq : ℕ → Ω → ℝ := fun n ω ↦ paramIdentIter α (fun k ↦ T k ω) (σ₀ ω) n
  let ξ : ℕ → Ω → ℝ := fun n ω ↦ T n ω (σSeq n ω) - barT (σSeq n ω)
  have hσ_eq : ∀ n ω, σSeq n ω = robbinsMonroIter barT α (fun k ↦ ξ k ω) (σ₀ ω) n :=
    fun n ω ↦ paramIdentIter_eq_robbinsMonroIter barT α (fun k ↦ T k ω) (σ₀ ω) n
  have hσ_adp : StronglyAdapted ℱ σSeq := fun n ↦ by
    induction n with
    | zero => simpa only [σSeq, paramIdentIter_zero] using hσ₀_meas
    | succ k ih =>
      change StronglyMeasurable[ℱ (k + 1)] (fun ω ↦ σSeq k ω - α k * T k ω (σSeq k ω))
      exact (ih.mono (ℱ.mono (Nat.le_succ k))).sub ((hT_meas k).const_mul (α k))
  have hbarT_meas : ∀ n, StronglyMeasurable[ℱ n] (fun ω ↦ barT (σSeq n ω)) :=
    fun n ↦ hbarT_cont.comp_stronglyMeasurable (hσ_adp n)
  obtain ⟨hξ_md, hξ_L2, _, hξ_growth⟩ :=
    bdd_mean_and_noise_bounds hbarT_bdd hT_bdd hT_meas hbarT_meas hT_cond
  have hHX_meas : ∀ n, StronglyMeasurable[ℱ n]
      (fun ω ↦ barT (robbinsMonroIter barT α (fun k ↦ ξ k ω) (σ₀ ω) n)) := fun n ↦ by
    simpa only [← hσ_eq n] using hbarT_meas n
  have hH_growth : ∀ σ : ℝ, ‖barT σ‖ ^ 2 ≤ B ^ 2 * (1 + ‖σ - σStar‖ ^ 2) := fun σ ↦ by
    rw [Real.norm_eq_abs]
    have hB : 0 ≤ B := (abs_nonneg (barT σ)).trans (hbarT_bdd σ)
    have h1 : |barT σ| ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hbarT_bdd σ) 2
    nlinarith [sq_nonneg B, sq_nonneg ‖σ - σStar‖, hB]
  have hξ_growth' : ∀ n, μ[fun ω ↦ ‖ξ n ω‖ ^ 2 | ℱ n] ≤ᵐ[μ] fun ω ↦
      (2 * B) ^ 2 * (1 + ‖robbinsMonroIter barT α (fun k ↦ ξ k ω) (σ₀ ω) n - σStar‖ ^ 2) :=
    fun n ↦ by simpa only [← hσ_eq n] using hξ_growth n σStar
  have h_inner_nonneg : ∀ σ : ℝ, 0 ≤ ⟪barT σ, σ - σStar⟫_ℝ := fun σ ↦ by
    simpa only [real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real,
      mul_comm] using hbarT_nonneg σ
  have h_inner_coercive :
      ∀ ε > 0, ∃ δ > 0, ∀ σ : ℝ, ε ≤ ‖σ - σStar‖ → δ ≤ ⟪barT σ, σ - σStar⟫_ℝ := fun ε hε ↦ by
    obtain ⟨δ, hδ, hc⟩ := hbarT_coercive ε hε
    refine ⟨δ, hδ, fun σ hσ ↦ ?_⟩; rw [Real.norm_eq_abs] at hσ
    simpa only [real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real,
      mul_comm] using hc σ hσ
  have hlim := (gladyshev_robbinsMonro_ae_tendsto hα hσ₀_meas hσ₀_L2 hξ_md hξ_L2 hHX_meas
    (sq_nonneg B) (sq_nonneg (2 * B)) hH_growth hξ_growth' h_inner_nonneg h_inner_coercive).2.2.2
  filter_upwards [hlim] with ω hω using hω.congr fun n ↦ (hσ_eq n ω).symm

/-- Joint almost-sure and mean-square convergence of `paramIdentIter` to `σStar` when `barT`
vanishes at `σStar`, is `L`-Lipschitz and `c`-strongly monotone (`(σ - τ) * (barT σ - barT τ) ≥
c * (σ - τ)^2` with `c > 0`), and the martingale-difference noise `T_n(σ_n) - barT(σ_n)` has
conditional variance bounded by `ν^2`. -/
theorem paramIdentIter_ae_and_l2_tendsto_of_stronglyMonotone_bdd
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {α : ℕ → ℝ} {barT : ℝ → ℝ} {T : ℕ → Ω → ℝ → ℝ}
    {σ₀ : Ω → ℝ} {σStar L c ν : ℝ}
    (hα : IsRobbinsMonroStepSize α)
    (hσ₀_meas : StronglyMeasurable[ℱ 0] σ₀) (hσ₀_L2 : MemLp σ₀ 2 μ)
    (hbarT_root : barT σStar = 0)
    (hL : 0 ≤ L) (hbarT_lip : ∀ σ τ : ℝ, |barT σ - barT τ| ≤ L * |σ - τ|)
    (hc : 0 < c) (hbarT_mono : ∀ σ τ : ℝ, c * (σ - τ) ^ 2 ≤ (σ - τ) * (barT σ - barT τ))
    (hT_meas : ∀ n, StronglyMeasurable[ℱ (n + 1)]
      (fun ω ↦ T n ω (paramIdentIter α (fun k ↦ T k ω) (σ₀ ω) n)))
    (hξ_L2 : ∀ n, MemLp (fun ω ↦ T n ω (paramIdentIter α (fun k ↦ T k ω) (σ₀ ω) n) -
      barT (paramIdentIter α (fun k ↦ T k ω) (σ₀ ω) n)) 2 μ)
    (hT_cond : ∀ n, μ[fun ω ↦ T n ω (paramIdentIter α (fun k ↦ T k ω) (σ₀ ω) n) -
      barT (paramIdentIter α (fun k ↦ T k ω) (σ₀ ω) n) | ℱ n] =ᵐ[μ] 0)
    (hξ_cond_var : ∀ n, μ[fun ω ↦ (T n ω (paramIdentIter α (fun k ↦ T k ω) (σ₀ ω) n) -
      barT (paramIdentIter α (fun k ↦ T k ω) (σ₀ ω) n)) ^ 2 | ℱ n] ≤ᵐ[μ] fun _ ↦ ν ^ 2) :
    (∀ᵐ ω ∂μ, Tendsto (fun n ↦ paramIdentIter α (fun k ↦ T k ω) (σ₀ ω) n) atTop (𝓝 σStar)) ∧
      Tendsto (fun n ↦
        ∫ ω, (paramIdentIter α (fun k ↦ T k ω) (σ₀ ω) n - σStar) ^ 2 ∂μ) atTop (𝓝 0) := by
  let σSeq : ℕ → Ω → ℝ := fun n ω ↦ paramIdentIter α (fun k ↦ T k ω) (σ₀ ω) n
  let ξ : ℕ → Ω → ℝ := fun n ω ↦ T n ω (σSeq n ω) - barT (σSeq n ω)
  have hσ_eq : ∀ n ω, σSeq n ω = robbinsMonroIter barT α (fun k ↦ ξ k ω) (σ₀ ω) n :=
    fun n ω ↦ paramIdentIter_eq_robbinsMonroIter barT α (fun k ↦ T k ω) (σ₀ ω) n
  have hbarT_lip_norm : ∀ σ τ : ℝ, ‖barT σ - barT τ‖ ≤ L * ‖σ - τ‖ := fun σ τ ↦ by
    simpa only [Real.norm_eq_abs] using hbarT_lip σ τ
  have hbarT_cont : Continuous barT :=
    (lipschitzWith_iff_norm_sub_le (C := ⟨L, hL⟩).mpr hbarT_lip_norm).continuous
  have hσ_adp : StronglyAdapted ℱ σSeq := fun n ↦ by
    induction n with
    | zero => simpa only [σSeq, paramIdentIter_zero] using hσ₀_meas
    | succ k ih =>
      change StronglyMeasurable[ℱ (k + 1)] (fun ω ↦ σSeq k ω - α k * T k ω (σSeq k ω))
      exact (ih.mono (ℱ.mono (Nat.le_succ k))).sub ((hT_meas k).const_mul (α k))
  have hξ_meas : ∀ n, StronglyMeasurable[ℱ (n + 1)] (ξ n) := fun n ↦
    (hT_meas n).sub ((hbarT_cont.comp_stronglyMeasurable (hσ_adp n)).mono (ℱ.mono (Nat.le_succ n)))
  have hξ_md : IsMartingaleDifference ξ ℱ μ :=
    isMartingaleDifference_iff.mpr ⟨hξ_meas, fun n ↦ (hξ_L2 n).integrable one_le_two, hT_cond⟩
  have hbarT_mono_inner : ∀ σ τ : ℝ, c * ‖σ - τ‖ ^ 2 ≤ ⟪barT σ - barT τ, σ - τ⟫_ℝ := fun σ τ ↦ by
    rw [Real.norm_eq_abs, sq_abs]
    simpa only [real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real,
      mul_comm] using hbarT_mono σ τ
  have hnorm_sq : ∀ n, (fun ω ↦ ‖ξ n ω‖ ^ 2) = fun ω ↦ (ξ n ω) ^ 2 := fun n ↦ by
    ext ω; rw [Real.norm_eq_abs, sq_abs]
  have hξ_growth : ∀ n, μ[fun ω ↦ ‖ξ n ω‖ ^ 2 | ℱ n] ≤ᵐ[μ] fun ω ↦
      ν ^ 2 * (1 + ‖robbinsMonroIter barT α (fun k ↦ ξ k ω) (σ₀ ω) n - σStar‖ ^ 2) := fun n ↦ by
    filter_upwards [hξ_cond_var n] with ω hω
    rw [hnorm_sq n]
    have hnn : 0 ≤ ‖robbinsMonroIter barT α (fun k ↦ ξ k ω) (σ₀ ω) n - σStar‖ ^ 2 := sq_nonneg _
    exact hω.trans (by nlinarith [sq_nonneg ν])
  have hξ_var : ∀ n, ∫ ω, ‖ξ n ω‖ ^ 2 ∂μ ≤ ν ^ 2 := fun n ↦ by
    rw [← integral_condExp (ℱ.le n)]
    have hle : μ[fun ω ↦ ‖ξ n ω‖ ^ 2 | ℱ n] ≤ᵐ[μ] fun _ ↦ ν ^ 2 := by
      rw [hnorm_sq n]; exact hξ_cond_var n
    exact (integral_mono_ae integrable_condExp (integrable_const _) hle).trans_eq (by simp)
  have hae := (robbinsMonro_ae_tendsto_of_stronglyMonotone hα hσ₀_meas hσ₀_L2 hξ_md hξ_L2
    hbarT_root hL hbarT_lip_norm hc hbarT_mono_inner (sq_nonneg ν) hξ_growth).2.2
  have hl2 := tendsto_integral_norm_robbinsMonroIter_sub_sq_zero hα hL hbarT_lip_norm hc
    hbarT_mono_inner hbarT_root hσ₀_meas hσ₀_L2 hξ_md hξ_L2 hξ_var
  refine ⟨by filter_upwards [hae] with ω hω using hω.congr fun n ↦ (hσ_eq n ω).symm,
    hl2.congr fun n ↦ integral_congr_ae (ae_of_all _ fun ω ↦ ?_)⟩
  rw [← hσ_eq n ω, Real.norm_eq_abs, sq_abs]

/-! ### Section 2: Normalized Lag-1 Autocorrelation Statistic and Alternating-Sign Symmetry -/

/-- Normalized lag-1 autocorrelation statistic
`T = C * (∑_{k=0}^m Δ_{k+1} Δ_k) / √((∑_{k=0}^m Δ_{k+1}^2) * (∑_{k=0}^m Δ_k^2))`
over `N = m + 2 ≥ 2` estimated state increments `Δ : Fin (m + 2) → ℝ`. -/
noncomputable def lagOneAutocorr {m : ℕ} (C : ℝ) (Δ : Fin (m + 2) → ℝ) : ℝ :=
  C * (∑ k : Fin (m + 1), Δ k.succ * Δ k.castSucc) /
    √((∑ k : Fin (m + 1), (Δ k.succ) ^ 2) * (∑ k : Fin (m + 1), (Δ k.castSucc) ^ 2))

/-- Definitional unfolding of `lagOneAutocorr`. -/
lemma lagOneAutocorr_def {m : ℕ} (C : ℝ) (Δ : Fin (m + 2) → ℝ) :
    lagOneAutocorr C Δ =
      C * (∑ k : Fin (m + 1), Δ k.succ * Δ k.castSucc) /
        √((∑ k : Fin (m + 1), (Δ k.succ) ^ 2) * (∑ k : Fin (m + 1), (Δ k.castSucc) ^ 2)) := by
  rfl

/-- Evaluation formula for `lagOneAutocorr`. -/
@[simp, grind =]
lemma lagOneAutocorr_apply {m : ℕ} (C : ℝ) (Δ : Fin (m + 2) → ℝ) :
    lagOneAutocorr C Δ =
      C * (∑ k : Fin (m + 1), Δ k.succ * Δ k.castSucc) /
        √((∑ k : Fin (m + 1), (Δ k.succ) ^ 2) * (∑ k : Fin (m + 1), (Δ k.castSucc) ^ 2)) := by rfl

/-- Segmented lag-1 autocorrelation estimator `(1 / S) ∑_{s=0}^{S-1} T(Δ^{(s)})` averaging
`lagOneAutocorr` across `S` segments of length `L = m + 2`. -/
noncomputable def segmentedLagOneAutocorr {S m : ℕ} (C : ℝ)
    (Δseg : Fin S → Fin (m + 2) → ℝ) : ℝ :=
  (∑ s : Fin S, lagOneAutocorr C (Δseg s)) / S

/-- Definitional unfolding of `segmentedLagOneAutocorr`. -/
lemma segmentedLagOneAutocorr_def {S m : ℕ} (C : ℝ) (Δseg : Fin S → Fin (m + 2) → ℝ) :
    segmentedLagOneAutocorr C Δseg = (∑ s : Fin S, lagOneAutocorr C (Δseg s)) / S := by rfl

/-- Evaluation formula for `segmentedLagOneAutocorr`. -/
@[simp, grind =]
lemma segmentedLagOneAutocorr_apply {S m : ℕ} (C : ℝ) (Δseg : Fin S → Fin (m + 2) → ℝ) :
    segmentedLagOneAutocorr C Δseg = (∑ s : Fin S, lagOneAutocorr C (Δseg s)) / S := by rfl

/-- Uniform deterministic bound `|lagOneAutocorr C Δ| ≤ |C|` for every increment vector
`Δ : Fin (m + 2) → ℝ` (including degenerate zero-denominator inputs). -/
theorem abs_lagOneAutocorr_le {m : ℕ} (C : ℝ) (Δ : Fin (m + 2) → ℝ) :
    |lagOneAutocorr C Δ| ≤ |C| := by
  rw [lagOneAutocorr_def]
  set num := ∑ k : Fin (m + 1), Δ k.succ * Δ k.castSucc
  set S₁ := ∑ k : Fin (m + 1), (Δ k.succ) ^ 2
  set S₂ := ∑ k : Fin (m + 1), (Δ k.castSucc) ^ 2
  have hS₁ : 0 ≤ S₁ := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  by_cases hden : √(S₁ * S₂) = 0
  · rw [hden, div_zero, abs_zero]; exact abs_nonneg C
  · have hden_pos : 0 < √(S₁ * S₂) := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hden)
    have hcs_pos : |num| ≤ √(S₁ * S₂) := by
      calc
        |num| ≤ ∑ k : Fin (m + 1), |Δ k.succ * Δ k.castSucc| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ k : Fin (m + 1), |Δ k.succ| * |Δ k.castSucc| :=
          Finset.sum_congr rfl fun k _ ↦ abs_mul _ _
        _ ≤ √(∑ k : Fin (m + 1), |Δ k.succ| ^ 2) * √(∑ k : Fin (m + 1), |Δ k.castSucc| ^ 2) :=
          Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
            (fun k : Fin (m + 1) ↦ |Δ k.succ|) (fun k : Fin (m + 1) ↦ |Δ k.castSucc|)
        _ = √S₁ * √S₂ := by simp only [S₁, S₂, sq_abs]
        _ = √(S₁ * S₂) := (Real.sqrt_mul hS₁ S₂).symm
    rw [abs_div, abs_mul, abs_of_pos hden_pos, div_le_iff₀ hden_pos]
    exact mul_le_mul_of_nonneg_left hcs_pos (abs_nonneg C)

/-- Uniform deterministic bound `|segmentedLagOneAutocorr C Δseg| ≤ |C|` across any positive
number `S ≥ 1` of segments. -/
theorem abs_segmentedLagOneAutocorr_le {S m : ℕ} (hS : 1 ≤ S) (C : ℝ)
    (Δseg : Fin S → Fin (m + 2) → ℝ) :
    |segmentedLagOneAutocorr C Δseg| ≤ |C| := by
  have hS_pos : (0 : ℝ) < S := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  rw [segmentedLagOneAutocorr_def, abs_div, abs_of_pos hS_pos, div_le_iff₀ hS_pos]
  calc
    |∑ s : Fin S, lagOneAutocorr C (Δseg s)|
      ≤ ∑ s : Fin S, |lagOneAutocorr C (Δseg s)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _s : Fin S, |C| := Finset.sum_le_sum fun s _ ↦ abs_lagOneAutocorr_le C (Δseg s)
    _ = |C| * S := by simp [mul_comm]

/-- Borel measurability of `lagOneAutocorr C` on `Fin (m + 2) → ℝ`. -/
@[fun_prop]
theorem measurable_lagOneAutocorr {m : ℕ} (C : ℝ) :
    Measurable (lagOneAutocorr C : (Fin (m + 2) → ℝ) → ℝ) := by
  unfold lagOneAutocorr; fun_prop

/-- Alternating-sign involution `(altSignFlip Δ)_k = (-1)^k * Δ_k` on `Fin (m + 2) → ℝ`. -/
def altSignFlip {m : ℕ} (Δ : Fin (m + 2) → ℝ) : Fin (m + 2) → ℝ := fun k ↦ (-1 : ℝ) ^ k.1 * Δ k

/-- Definitional unfolding of `altSignFlip`. -/
lemma altSignFlip_def {m : ℕ} (Δ : Fin (m + 2) → ℝ) :
    altSignFlip Δ = fun k ↦ (-1 : ℝ) ^ k.1 * Δ k := by rfl

/-- Coordinatewise evaluation of `altSignFlip`. -/
@[simp, grind =]
lemma altSignFlip_apply {m : ℕ} (Δ : Fin (m + 2) → ℝ) (k : Fin (m + 2)) :
    altSignFlip Δ k = (-1 : ℝ) ^ k.1 * Δ k := by rfl

/-- `altSignFlip` is an involution (`altSignFlip (altSignFlip Δ) = Δ`). -/
theorem altSignFlip_involutive {m : ℕ} : Function.Involutive (altSignFlip (m := m)) := by
  intro Δ; ext k
  rw [altSignFlip_apply, altSignFlip_apply, ← mul_assoc, ← sq, ← pow_mul, mul_comm _ 2,
    pow_mul, neg_one_sq, one_pow, one_mul]

/-- Exact deterministic antisymmetry: `lagOneAutocorr C (altSignFlip Δ) = -lagOneAutocorr C Δ`
for every `Δ : Fin (m + 2) → ℝ`. -/
theorem lagOneAutocorr_altSignFlip {m : ℕ} (C : ℝ) (Δ : Fin (m + 2) → ℝ) :
    lagOneAutocorr C (altSignFlip Δ) = -lagOneAutocorr C Δ := by
  rw [lagOneAutocorr_def, lagOneAutocorr_def]
  have hnum : (∑ k : Fin (m + 1), altSignFlip Δ k.succ * altSignFlip Δ k.castSucc) =
      -(∑ k : Fin (m + 1), Δ k.succ * Δ k.castSucc) := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [altSignFlip_apply, altSignFlip_apply, Fin.val_succ, Fin.val_castSucc, pow_succ]
    have hsq : ((-1 : ℝ) ^ k.1) * ((-1 : ℝ) ^ k.1) = 1 := by
      rw [← sq, ← pow_mul, mul_comm _ 2, pow_mul, neg_one_sq, one_pow]
    calc
      ((-1 : ℝ) ^ k.1 * -1 * Δ k.succ) * ((-1 : ℝ) ^ k.1 * Δ k.castSucc)
        = -(((-1 : ℝ) ^ k.1 * (-1 : ℝ) ^ k.1) * (Δ k.succ * Δ k.castSucc)) := by ring
      _ = -(Δ k.succ * Δ k.castSucc) := by rw [hsq, one_mul]
  have hsq1 : (∑ k : Fin (m + 1), (altSignFlip Δ k.succ) ^ 2) =
      ∑ k : Fin (m + 1), (Δ k.succ) ^ 2 := Finset.sum_congr rfl fun k _ ↦ by
    rw [altSignFlip_apply, mul_pow, ← pow_mul, mul_comm _ 2, pow_mul, neg_one_sq, one_pow, one_mul]
  have hsq2 : (∑ k : Fin (m + 1), (altSignFlip Δ k.castSucc) ^ 2) =
      ∑ k : Fin (m + 1), (Δ k.castSucc) ^ 2 := Finset.sum_congr rfl fun k _ ↦ by
    rw [altSignFlip_apply, mul_pow, ← pow_mul, mul_comm _ 2, pow_mul, neg_one_sq, one_pow, one_mul]
  rw [hnum, hsq1, hsq2, mul_neg, neg_div]

/-- Integrability of `ω ↦ lagOneAutocorr C (fun k ↦ Δ k ω)` on any finite measure space whenever
each coordinate `Δ k` is `P`-a.e. measurable. -/
theorem integrable_lagOneAutocorr {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] {m : ℕ} (C : ℝ) {Δ : Fin (m + 2) → Ω → ℝ}
    (hΔ : ∀ k, AEMeasurable (Δ k) P) :
    Integrable (fun ω ↦ lagOneAutocorr C (fun k ↦ Δ k ω)) P := by
  have hmeas : AEStronglyMeasurable (fun ω ↦ lagOneAutocorr C (fun k ↦ Δ k ω)) P :=
    (measurable_lagOneAutocorr C).comp_aemeasurable (aemeasurable_pi_iff.mpr hΔ)
      |>.aestronglyMeasurable
  exact Integrable.of_bound hmeas |C| (ae_of_all _ fun _ ↦
    (Real.norm_eq_abs _).trans_le (abs_lagOneAutocorr_le C _))

/-- Unbiasedness of `lagOneAutocorr` under mutually independent symmetric increments: on any
probability space `(Ω, P)`, if `Δ : Fin (m + 2) → Ω → ℝ` is a mutually independent family of
symmetric real random variables (`P.map (Δ k) = P.map (-Δ k)`), then `lagOneAutocorr C (Δ · ω)` is
`P`-integrable and has expectation `0`. -/
theorem integral_lagOneAutocorr_eq_zero_of_iIndepFun_symm
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {m : ℕ} (C : ℝ) {Δ : Fin (m + 2) → Ω → ℝ}
    (h_meas : ∀ k, AEMeasurable (Δ k) P)
    (h_indep : iIndepFun Δ P)
    (h_symm : ∀ k, P.map (Δ k) = P.map (fun ω ↦ -Δ k ω)) :
    Integrable (fun ω ↦ lagOneAutocorr C (fun k ↦ Δ k ω)) P ∧
      ∫ ω, lagOneAutocorr C (fun k ↦ Δ k ω) ∂P = 0 := by
  have hint := integrable_lagOneAutocorr C h_meas
  refine ⟨hint, ?_⟩
  let Φ : Ω → Fin (m + 2) → ℝ := fun ω k ↦ Δ k ω
  have hΦ_meas : AEMeasurable Φ P := aemeasurable_pi_iff.mpr h_meas
  have hΦ_law : P.map Φ = Measure.pi (fun k ↦ P.map (Δ k)) :=
    h_indep.map_fun_eq_pi_map h_meas
  let sgn : Fin (m + 2) → ℝ → ℝ := fun k x ↦ (-1 : ℝ) ^ k.1 * x
  have hsgn_meas : ∀ k, Measurable (sgn k) := fun k ↦ measurable_const.mul measurable_id
  have h_flip_indep : iIndepFun (fun k ω ↦ sgn k (Δ k ω)) P :=
    h_indep.comp sgn hsgn_meas
  have h_flip_meas : ∀ k, AEMeasurable (fun ω ↦ sgn k (Δ k ω)) P :=
    fun k ↦ (hsgn_meas k).comp_aemeasurable (h_meas k)
  have h_flip_marg : ∀ k, P.map (fun ω ↦ sgn k (Δ k ω)) = P.map (Δ k) := by
    intro k
    rcases Nat.even_or_odd' k.1 with ⟨q, hq | hq⟩
    · have h1 : (-1 : ℝ) ^ k.1 = 1 := by rw [hq, pow_mul, neg_one_sq, one_pow]
      have heq : (fun ω ↦ sgn k (Δ k ω)) = Δ k := by ext ω; simp [sgn, h1]
      rw [heq]
    · have h1 : (-1 : ℝ) ^ k.1 = -1 := by
        rw [hq, pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul]
      have heq : (fun ω ↦ sgn k (Δ k ω)) = fun ω ↦ -Δ k ω := by ext ω; simp [sgn, h1]
      rw [heq, ← h_symm k]
  have h_flip_law : P.map (fun ω ↦ altSignFlip (Φ ω)) = P.map Φ := by
    change P.map (fun ω k ↦ sgn k (Δ k ω)) = P.map Φ
    rw [h_flip_indep.map_fun_eq_pi_map h_flip_meas, hΦ_law]
    exact congrArg Measure.pi (funext h_flip_marg)
  have hint_eq : ∫ ω, lagOneAutocorr C (Φ ω) ∂P = -∫ ω, lagOneAutocorr C (Φ ω) ∂P := by
    calc
      ∫ ω, lagOneAutocorr C (Φ ω) ∂P
        = ∫ v, lagOneAutocorr C v ∂(P.map Φ) :=
          (integral_map hΦ_meas (measurable_lagOneAutocorr C).aestronglyMeasurable).symm
      _ = ∫ v, lagOneAutocorr C v ∂(P.map (fun ω ↦ altSignFlip (Φ ω))) := by rw [h_flip_law]
      _ = ∫ ω, lagOneAutocorr C (altSignFlip (Φ ω)) ∂P := by
          have h_alt_meas : AEMeasurable (fun ω ↦ altSignFlip (Φ ω)) P :=
            aemeasurable_pi_iff.mpr h_flip_meas
          exact integral_map h_alt_meas (measurable_lagOneAutocorr C).aestronglyMeasurable
      _ = ∫ ω, -lagOneAutocorr C (Φ ω) ∂P := by simp_rw [lagOneAutocorr_altSignFlip]
      _ = -∫ ω, lagOneAutocorr C (Φ ω) ∂P := integral_neg _
  linarith

/-- Under any product of centered real Gaussian distributions `∏_{k=0}^{m+1} N(0, v_k)` (allowing
arbitrary time-varying variances `v : Fin (m + 2) → ℝ≥0`), the normalized lag-1 autocorrelation
statistic `lagOneAutocorr C` has expectation `0`. -/
theorem integral_lagOneAutocorr_pi_gaussianReal_eq_zero
    {m : ℕ} (C : ℝ) (v : Fin (m + 2) → ℝ≥0) :
    ∫ Δ, lagOneAutocorr C Δ ∂(Measure.pi fun k : Fin (m + 2) ↦ gaussianReal 0 (v k)) = 0 := by
  let μ := Measure.pi fun k : Fin (m + 2) ↦ gaussianReal 0 (v k)
  have h_indep : iIndepFun (fun k (Δ : Fin (m + 2) → ℝ) ↦ Δ k) μ :=
    iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)
  have h_meas : ∀ k : Fin (m + 2), AEMeasurable (fun Δ : Fin (m + 2) → ℝ ↦ Δ k) μ :=
    fun k ↦ (measurable_pi_apply k).aemeasurable
  have h_symm : ∀ k : Fin (m + 2),
      μ.map (fun Δ : Fin (m + 2) → ℝ ↦ Δ k) = μ.map (fun Δ : Fin (m + 2) → ℝ ↦ -Δ k) := by
    intro k
    have heval : μ.map (fun Δ : Fin (m + 2) → ℝ ↦ Δ k) = gaussianReal 0 (v k) :=
      (measurePreserving_eval (fun j ↦ gaussianReal 0 (v j)) k).map_eq
    have h2 : μ.map (fun Δ : Fin (m + 2) → ℝ ↦ -Δ k) = gaussianReal 0 (v k) := by
      change μ.map (Neg.neg ∘ fun Δ : Fin (m + 2) → ℝ ↦ Δ k) = gaussianReal 0 (v k)
      rw [← Measure.map_map measurable_neg (measurable_pi_apply (X := fun _ ↦ ℝ) k), heval,
        gaussianReal_map_neg, neg_zero]
    rw [heval, h2]
  exact (integral_lagOneAutocorr_eq_zero_of_iIndepFun_symm C h_meas h_indep h_symm).2

/-- The segmented lag-1 autocorrelation estimator also has expectation `0` whenever each segment
consists of mutually independent symmetric increments (`S : ℕ`, including `S = 0` via `/ 0 = 0`). -/
theorem integral_segmentedLagOneAutocorr_eq_zero_of_iIndepFun_symm
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {S m : ℕ} (C : ℝ) {Δseg : Fin S → Fin (m + 2) → Ω → ℝ}
    (h_meas : ∀ s k, AEMeasurable (Δseg s k) P)
    (h_indep : ∀ s, iIndepFun (Δseg s) P)
    (h_symm : ∀ s k, P.map (Δseg s k) = P.map (fun ω ↦ -Δseg s k ω)) :
    ∫ ω, segmentedLagOneAutocorr C (fun s k ↦ Δseg s k ω) ∂P = 0 := by
  simp only [segmentedLagOneAutocorr_def, integral_div]
  rw [integral_finsetSum Finset.univ fun s _ ↦
    (integral_lagOneAutocorr_eq_zero_of_iIndepFun_symm C (h_meas s) (h_indep s) (h_symm s)).1]
  simp only [fun s ↦
    (integral_lagOneAutocorr_eq_zero_of_iIndepFun_symm C (h_meas s) (h_indep s) (h_symm s)).2,
    Finset.sum_const_zero, zero_div]

/-! ### Section 3: Random-Walk State-Space Filter Innovations and Parameter Identifiability -/

/-- Canonical shock sample space `(Fin (m + 2) → ℝ) × (Fin (m + 2) → ℝ)` for the discretized
Brownian motion increments `w` and additive Gaussian observation noises `η` over `N = m + 2`
time steps. -/
abbrev rwSampleSpace (m : ℕ) : Type :=
  (Fin (m + 2) → ℝ) × (Fin (m + 2) → ℝ)

/-- Canonical product Gaussian probability law `(∏_{k=0}^{m+1} N(0, v*)) × (∏_{k=0}^{m+1} N(0, s))`
governing independent state increments `w` of variance `vStar` and observation noises `η` of
variance `s`. -/
noncomputable def rwMeasure (m : ℕ) (vStar s : ℝ≥0) : Measure (rwSampleSpace m) :=
  (Measure.pi fun _ : Fin (m + 2) ↦ gaussianReal 0 vStar).prod
    (Measure.pi fun _ : Fin (m + 2) ↦ gaussianReal 0 s)

/-- Definitional unfolding of `rwMeasure`. -/
lemma rwMeasure_def (m : ℕ) (vStar s : ℝ≥0) :
    rwMeasure m vStar s =
      (Measure.pi fun _ : Fin (m + 2) ↦ gaussianReal 0 vStar).prod
        (Measure.pi fun _ : Fin (m + 2) ↦ gaussianReal 0 s) := by
  rfl

/-- Product probability-measure instance for `rwMeasure`. -/
instance instIsProbabilityMeasureRwMeasure (m : ℕ) (vStar s : ℝ≥0) :
    IsProbabilityMeasure (rwMeasure m vStar s) := by
  rw [rwMeasure_def]; infer_instance

private lemma isGaussian_pi_gaussianReal {ι : Type*} [Fintype ι] (v : ι → ℝ≥0) :
    IsGaussian (Measure.pi fun i : ι ↦ gaussianReal 0 (v i)) := by
  let μ := Measure.pi fun i : ι ↦ gaussianReal 0 (v i)
  have h1 : ∀ i : ι, HasGaussianLaw (fun ω : ι → ℝ ↦ ω i) μ := fun i ↦
    ⟨(measurable_pi_apply i).aemeasurable, by
      rw [(measurePreserving_eval (fun j ↦ gaussianReal 0 (v j)) i).map_eq]; infer_instance⟩
  have h2 : iIndepFun (fun i (ω : ι → ℝ) ↦ ω i) μ :=
    iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)
  have hg := (h2.hasGaussianLaw h1).isGaussian_map
  have hid : (fun (ω : ι → ℝ) (i : ι) ↦ ω i) = id := rfl
  rwa [hid, Measure.map_id] at hg

/-- Joint Banach-space Gaussianity instance for `rwMeasure`. -/
instance instIsGaussianRwMeasure (m : ℕ) (vStar s : ℝ≥0) :
    IsGaussian (rwMeasure m vStar s) := by
  rw [rwMeasure_def]
  have := isGaussian_pi_gaussianReal (fun _ : Fin (m + 2) ↦ vStar)
  have := isGaussian_pi_gaussianReal (fun _ : Fin (m + 2) ↦ s)
  infer_instance

/-- Cumulative random-walk state `x_k = ∑_{j ≤ k} w_j` starting from `x_{-1} = 0`. -/
def rwState {m : ℕ} (w : Fin (m + 2) → ℝ) (k : Fin (m + 2)) : ℝ :=
  ∑ j ∈ Finset.Iic k, w j

/-- Definitional unfolding of `rwState`. -/
lemma rwState_def {m : ℕ} (w : Fin (m + 2) → ℝ) (k : Fin (m + 2)) :
    rwState w k = ∑ j ∈ Finset.Iic k, w j := by rfl

/-- Coordinatewise evaluation of `rwState`. -/
@[simp, grind =]
lemma rwState_apply {m : ℕ} (w : Fin (m + 2) → ℝ) (k : Fin (m + 2)) :
    rwState w k = ∑ j ∈ Finset.Iic k, w j := by rfl

/-- At `k = 0`, `rwState w 0 = w 0`. -/
lemma rwState_zero {m : ℕ} (w : Fin (m + 2) → ℝ) : rwState w 0 = w 0 := by
  rw [rwState_def]
  have hIic : (Finset.Iic (0 : Fin (m + 2))) = {0} := by ext j; simp
  rw [hIic, Finset.sum_singleton]

/-- One-step state transition `rwState w k.succ = rwState w k.castSucc + w k.succ`. -/
lemma rwState_succ {m : ℕ} (w : Fin (m + 2) → ℝ) (k : Fin (m + 1)) :
    rwState w k.succ = rwState w k.castSucc + w k.succ := by
  rw [rwState_def, rwState_def]
  have hIic : Finset.Iic k.succ = insert k.succ (Finset.Iic k.castSucc) := by
    ext j; simp only [Finset.mem_Iic, Finset.mem_insert]
    exact ⟨fun hj ↦ (lt_or_eq_of_le hj).elim (fun hlt ↦ Or.inr (Fin.le_castSucc_iff.mpr hlt))
      (fun heq ↦ Or.inl heq),
      fun h ↦ h.elim (fun heq ↦ heq.le) (fun hj ↦ le_trans hj Fin.castSucc_lt_succ.le)⟩
  have hnotmem : k.succ ∉ Finset.Iic k.castSucc := by
    rw [Finset.mem_Iic]; exact not_le_of_gt Fin.castSucc_lt_succ
  rw [hIic, Finset.sum_insert hnotmem, add_comm]

/-- Noisy scalar observation `b_k = x_k + η_k` at step `k`. -/
def rwObs {m : ℕ} (w η : Fin (m + 2) → ℝ) (k : Fin (m + 2)) : ℝ := rwState w k + η k

/-- Definitional unfolding of `rwObs`. -/
lemma rwObs_def {m : ℕ} (w η : Fin (m + 2) → ℝ) (k : Fin (m + 2)) :
    rwObs w η k = rwState w k + η k := by rfl

/-- Coordinatewise evaluation of `rwObs`. -/
@[simp, grind =]
lemma rwObs_apply {m : ℕ} (w η : Fin (m + 2) → ℝ) (k : Fin (m + 2)) :
    rwObs w η k = rwState w k + η k := by rfl

/-- Scalar posterior filter variance recursion `P_0 = 0`,
`P_{k+1} = (P_k + v) * s / (P_k + v + s)` for candidate step variance `v` and observation
variance `s`. -/
noncomputable def rwFilterVar (v s : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => (rwFilterVar v s k + v) * s / (rwFilterVar v s k + v + s)

/-- Structural pattern-matching characterization of `rwFilterVar`. -/
lemma rwFilterVar_def (v s : ℝ) (k : ℕ) :
    rwFilterVar v s k =
      match k with
      | 0 => 0
      | j + 1 => (rwFilterVar v s j + v) * s / (rwFilterVar v s j + v + s) := by
  cases k <;> rfl

/-- Prior initial variance `rwFilterVar v s 0 = 0`. -/
@[simp, grind =]
lemma rwFilterVar_zero (v s : ℝ) : rwFilterVar v s 0 = 0 := by rfl

/-- One-step Riccati update for `rwFilterVar`. -/
@[simp, grind =]
lemma rwFilterVar_succ (v s : ℝ) (k : ℕ) :
    rwFilterVar v s (k + 1) = (rwFilterVar v s k + v) * s / (rwFilterVar v s k + v + s) := by rfl

/-- Nonnegativity of `rwFilterVar v s k` for `0 ≤ v` and `0 ≤ s`. -/
lemma rwFilterVar_nonneg {v s : ℝ} (hv : 0 ≤ v) (hs : 0 ≤ s) (k : ℕ) :
    0 ≤ rwFilterVar v s k := by
  induction k with
  | zero => simp
  | succ j ih => rw [rwFilterVar_succ]; positivity

/-- Scalar Kalman gain `K_k = (P_k + v) / (P_k + v + s)` at step `k`. -/
noncomputable def rwKalmanGain (v s : ℝ) (k : ℕ) : ℝ :=
  (rwFilterVar v s k + v) / (rwFilterVar v s k + v + s)

/-- Definitional unfolding of `rwKalmanGain`. -/
lemma rwKalmanGain_def (v s : ℝ) (k : ℕ) :
    rwKalmanGain v s k = (rwFilterVar v s k + v) / (rwFilterVar v s k + v + s) := by rfl

/-- Evaluation formula for `rwKalmanGain`. -/
@[simp, grind =]
lemma rwKalmanGain_apply (v s : ℝ) (k : ℕ) :
    rwKalmanGain v s k = (rwFilterVar v s k + v) / (rwFilterVar v s k + v + s) := by rfl

/-- Strict positivity of `rwKalmanGain v s k` when `0 < v` and `0 < s`. -/
lemma rwKalmanGain_pos {v s : ℝ} (hv : 0 < v) (hs : 0 < s) (k : ℕ) :
    0 < rwKalmanGain v s k := by
  rw [rwKalmanGain_def]; have hP := rwFilterVar_nonneg hv.le hs.le k; positivity

/-- Scalar Bayesian/Kalman posterior mean trajectory `x̂_0 = K_0 b_0`,
`x̂_{k+1} = x̂_k + K_{k+1} (b_{k+1} - x̂_k)` over `Fin (m + 2)`. -/
noncomputable def rwFilterMean {m : ℕ} (v s : ℝ) (b : Fin (m + 2) → ℝ) : Fin (m + 2) → ℝ :=
  Fin.induction (rwKalmanGain v s 0 * b 0)
    (fun k xhat ↦ xhat + rwKalmanGain v s (k.1 + 1) * (b k.succ - xhat))

/-- Definitional unfolding of `rwFilterMean`. -/
lemma rwFilterMean_def {m : ℕ} (v s : ℝ) (b : Fin (m + 2) → ℝ) :
    rwFilterMean v s b =
      Fin.induction (rwKalmanGain v s 0 * b 0)
        (fun k xhat ↦ xhat + rwKalmanGain v s (k.1 + 1) * (b k.succ - xhat)) := by rfl

/-- Initial posterior mean `rwFilterMean v s b 0 = K_0 * b_0`. -/
@[simp, grind =]
lemma rwFilterMean_zero {m : ℕ} (v s : ℝ) (b : Fin (m + 2) → ℝ) :
    rwFilterMean v s b 0 = rwKalmanGain v s 0 * b 0 := by simp [rwFilterMean_def]

/-- One-step posterior mean update `x̂_{k+1} = x̂_k + K_{k+1} * (b_{k+1} - x̂_k)`. -/
@[simp, grind =]
lemma rwFilterMean_succ {m : ℕ} (v s : ℝ) (b : Fin (m + 2) → ℝ) (k : Fin (m + 1)) :
    rwFilterMean v s b k.succ =
      rwFilterMean v s b k.castSucc +
        rwKalmanGain v s (k.1 + 1) * (b k.succ - rwFilterMean v s b k.castSucc) := by
  simp [rwFilterMean_def]

/-- Estimated filter state increments `Δ_0 = x̂_0` and `Δ_{k+1} = x̂_{k+1} - x̂_k` on
`Fin (m + 2)`. -/
noncomputable def rwFilterIncrement {m : ℕ} (v s : ℝ) (b : Fin (m + 2) → ℝ) : Fin (m + 2) → ℝ :=
  Fin.cases (rwFilterMean v s b 0)
    (fun k ↦ rwFilterMean v s b k.succ - rwFilterMean v s b k.castSucc)

/-- Definitional unfolding of `rwFilterIncrement`. -/
lemma rwFilterIncrement_def {m : ℕ} (v s : ℝ) (b : Fin (m + 2) → ℝ) :
    rwFilterIncrement v s b =
      Fin.cases (rwFilterMean v s b 0)
        (fun k ↦ rwFilterMean v s b k.succ - rwFilterMean v s b k.castSucc) := by rfl

/-- Initial estimated increment `Δ_0 = K_0 * b_0`. -/
@[simp, grind =]
lemma rwFilterIncrement_zero {m : ℕ} (v s : ℝ) (b : Fin (m + 2) → ℝ) :
    rwFilterIncrement v s b 0 = rwKalmanGain v s 0 * b 0 := by simp [rwFilterIncrement_def]

/-- Subsequent estimated increment `Δ_{k+1} = K_{k+1} * (b_{k+1} - x̂_k)`. -/
@[simp, grind =]
lemma rwFilterIncrement_succ {m : ℕ} (v s : ℝ) (b : Fin (m + 2) → ℝ) (k : Fin (m + 1)) :
    rwFilterIncrement v s b k.succ =
      rwKalmanGain v s (k.1 + 1) * (b k.succ - rwFilterMean v s b k.castSucc) := by
  simp [rwFilterIncrement_def]

private noncomputable def wCoordCLM {m : ℕ} (j : Fin (m + 2)) : rwSampleSpace m →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.fst ℝ _ _)

private noncomputable def ηCoordCLM {m : ℕ} (j : Fin (m + 2)) : rwSampleSpace m →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.snd ℝ _ _)

private noncomputable def rwObsCLM {m : ℕ} (k : Fin (m + 2)) : rwSampleSpace m →L[ℝ] ℝ :=
  (∑ j ∈ Finset.Iic k, wCoordCLM j) + ηCoordCLM k

private lemma rwObsCLM_apply {m : ℕ} (k : Fin (m + 2)) (ω : rwSampleSpace m) :
    rwObsCLM k ω = rwObs ω.1 ω.2 k := by
  simp [rwObsCLM, wCoordCLM, ηCoordCLM]

private noncomputable def rwFilterMeanCLM {m : ℕ} (v s : ℝ) :
    Fin (m + 2) → (rwSampleSpace m →L[ℝ] ℝ) :=
  Fin.induction (rwKalmanGain v s 0 • rwObsCLM 0)
    (fun k Lprev ↦ Lprev + rwKalmanGain v s (k.1 + 1) • (rwObsCLM k.succ - Lprev))

private lemma rwFilterMeanCLM_apply {m : ℕ} (v s : ℝ) (k : Fin (m + 2)) (ω : rwSampleSpace m) :
    rwFilterMeanCLM v s k ω = rwFilterMean v s (rwObs ω.1 ω.2) k := by
  induction k using Fin.induction with
  | zero =>
    change (rwKalmanGain v s 0 • rwObsCLM 0) ω = rwFilterMean v s (rwObs ω.1 ω.2) 0
    rw [rwFilterMean_zero, FunLike.coe_smul, Pi.smul_apply, rwObsCLM_apply, smul_eq_mul]
  | succ j ih =>
    change (rwFilterMeanCLM v s j.castSucc +
        rwKalmanGain v s (j.1 + 1) • (rwObsCLM j.succ - rwFilterMeanCLM v s j.castSucc)) ω =
      rwFilterMean v s (rwObs ω.1 ω.2) j.succ
    rw [rwFilterMean_succ, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
      FunLike.coe_sub, Pi.sub_apply, rwObsCLM_apply, ih, smul_eq_mul]

private noncomputable def rwFilterIncrementVecCLM {m : ℕ} (v s : ℝ) :
    rwSampleSpace m →L[ℝ] (Fin (m + 2) → ℝ) :=
  ContinuousLinearMap.pi <| Fin.cases (rwFilterMeanCLM v s 0)
    (fun k ↦ rwFilterMeanCLM v s k.succ - rwFilterMeanCLM v s k.castSucc)

private lemma rwFilterIncrementVecCLM_apply {m : ℕ} (v s : ℝ) (ω : rwSampleSpace m) :
    rwFilterIncrementVecCLM v s ω = rwFilterIncrement v s (rwObs ω.1 ω.2) := by
  ext k
  cases k using Fin.cases with
  | zero =>
    change rwFilterMeanCLM v s 0 ω = rwFilterIncrement v s (rwObs ω.1 ω.2) 0
    rw [rwFilterMeanCLM_apply, rwFilterIncrement_zero, rwFilterMean_zero]
  | succ j =>
    change (rwFilterMeanCLM v s j.succ - rwFilterMeanCLM v s j.castSucc) ω =
      rwFilterIncrement v s (rwObs ω.1 ω.2) j.succ
    rw [FunLike.coe_sub, Pi.sub_apply, rwFilterMeanCLM_apply, rwFilterMeanCLM_apply,
      rwFilterIncrement_succ, rwFilterMean_succ, add_sub_cancel_left]

/-- Joint Gaussianity of the estimated filter increment vector `(Δ_0, …, Δ_{m+1})` for any
candidate variance `v` and observation variance `s` under `rwMeasure m vStar sTrue`. -/
theorem hasGaussianLaw_rwFilterIncrement {m : ℕ} (v s : ℝ) (vStar sTrue : ℝ≥0) :
    HasGaussianLaw (fun ω : rwSampleSpace m ↦ rwFilterIncrement v s (rwObs ω.1 ω.2))
      (rwMeasure m vStar sTrue) := by
  have hid : HasGaussianLaw id (rwMeasure m vStar sTrue) := IsGaussian.hasGaussianLaw_id
  simpa only [Function.comp_def, id_eq, rwFilterIncrementVecCLM_apply] using
    hid.map (rwFilterIncrementVecCLM v s)

private lemma memLp_two_wCoord {m : ℕ} (vStar s : ℝ≥0) (j : Fin (m + 2)) :
    MemLp (fun ω : rwSampleSpace m ↦ ω.1 j) 2 (rwMeasure m vStar s) :=
  (IsGaussian.hasGaussianLaw_id (μ := rwMeasure m vStar s) |>.map (wCoordCLM j)).memLp_two

private lemma memLp_two_ηCoord {m : ℕ} (vStar s : ℝ≥0) (j : Fin (m + 2)) :
    MemLp (fun ω : rwSampleSpace m ↦ ω.2 j) 2 (rwMeasure m vStar s) :=
  (IsGaussian.hasGaussianLaw_id (μ := rwMeasure m vStar s) |>.map (ηCoordCLM j)).memLp_two

private lemma memLp_two_rwFilterMean {m : ℕ} (v s : ℝ) (vStar sTrue : ℝ≥0) (k : Fin (m + 2)) :
    MemLp (fun ω : rwSampleSpace m ↦ rwFilterMean v s (rwObs ω.1 ω.2) k) 2
      (rwMeasure m vStar sTrue) := by
  have h1 : MemLp (rwFilterMeanCLM v s k ∘ id) 2 (rwMeasure m vStar sTrue) :=
    ((IsGaussian.hasGaussianLaw_id (μ := rwMeasure m vStar sTrue)).map
      (rwFilterMeanCLM v s k)).memLp_two
  exact h1.ae_eq (ae_of_all _ fun ω ↦ rwFilterMeanCLM_apply v s k ω)

private lemma pi_gaussian_mean_and_cov {m : ℕ} (v : ℝ≥0) (i j : Fin (m + 2)) :
    let μ := Measure.pi fun _ : Fin (m + 2) ↦ gaussianReal 0 v
    (∫ w : Fin (m + 2) → ℝ, w i ∂μ = 0) ∧
      (cov[fun w : Fin (m + 2) → ℝ ↦ w i, fun w ↦ w j; μ] = if i = j then (v : ℝ) else 0) := by
  intro μ
  have hmp := measurePreserving_eval (fun _ : Fin (m + 2) ↦ gaussianReal 0 v) i
  have hev : μ.map (fun w : Fin (m + 2) → ℝ ↦ w i) = gaussianReal 0 v := hmp.map_eq
  have hmeas_i : AEMeasurable (fun w : Fin (m + 2) → ℝ ↦ w i) μ :=
    (measurable_pi_apply (X := fun _ ↦ ℝ) i).aemeasurable
  refine ⟨?_, ?_⟩
  · have hm : AEStronglyMeasurable (fun x : ℝ ↦ x) (μ.map (fun w : Fin (m + 2) → ℝ ↦ w i)) :=
      measurable_id.aestronglyMeasurable
    calc
      ∫ w : Fin (m + 2) → ℝ, w i ∂μ
        = ∫ x : ℝ, x ∂(μ.map (fun w : Fin (m + 2) → ℝ ↦ w i)) := (integral_map hmeas_i hm).symm
      _ = ∫ x : ℝ, x ∂(gaussianReal 0 v) := by rw [hev]
      _ = 0 := integral_id_gaussianReal
  · split_ifs with hij
    · subst hij
      rw [covariance_self hmeas_i]
      have hv_eq : Var[id; μ.map (fun w : Fin (m + 2) → ℝ ↦ w i)] =
          Var[fun w : Fin (m + 2) → ℝ ↦ w i; μ] := variance_map aemeasurable_id hmeas_i
      rw [← hv_eq, hev, variance_id_gaussianReal]
    · exact ((iIndepFun_pi (μ := fun _ : Fin (m + 2) ↦ gaussianReal 0 v)
        (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)).indepFun hij).covariance_eq_zero
        ((memLp_id_gaussianReal 2).comp_measurePreserving hmp)
        ((memLp_id_gaussianReal 2).comp_measurePreserving
          (measurePreserving_eval (fun _ : Fin (m + 2) ↦ gaussianReal 0 v) j))

private lemma integral_wCoord_eq_zero {m : ℕ} (vStar s : ℝ≥0) (j : Fin (m + 2)) :
    ∫ ω : rwSampleSpace m, ω.1 j ∂(rwMeasure m vStar s) = 0 := by
  let μ₁ := Measure.pi fun _ : Fin (m + 2) ↦ gaussianReal 0 vStar
  have hfst : (rwMeasure m vStar s).map Prod.fst = μ₁ := by
    rw [rwMeasure_def]; exact measurePreserving_fst.map_eq
  have hm : AEStronglyMeasurable (fun w : Fin (m + 2) → ℝ ↦ w j)
      ((rwMeasure m vStar s).map Prod.fst) :=
    (measurable_pi_apply (X := fun _ ↦ ℝ) j).aestronglyMeasurable
  calc
    ∫ ω : rwSampleSpace m, ω.1 j ∂(rwMeasure m vStar s)
      = ∫ w : Fin (m + 2) → ℝ, w j ∂((rwMeasure m vStar s).map Prod.fst) :=
        (integral_map measurable_fst.aemeasurable hm).symm
    _ = ∫ w : Fin (m + 2) → ℝ, w j ∂μ₁ := by rw [hfst]
    _ = 0 := (pi_gaussian_mean_and_cov vStar j j).1

private lemma integral_ηCoord_eq_zero {m : ℕ} (vStar s : ℝ≥0) (j : Fin (m + 2)) :
    ∫ ω : rwSampleSpace m, ω.2 j ∂(rwMeasure m vStar s) = 0 := by
  let μ₂ := Measure.pi fun _ : Fin (m + 2) ↦ gaussianReal 0 s
  have hsnd : (rwMeasure m vStar s).map Prod.snd = μ₂ := by
    rw [rwMeasure_def]; exact measurePreserving_snd.map_eq
  have hm : AEStronglyMeasurable (fun η : Fin (m + 2) → ℝ ↦ η j)
      ((rwMeasure m vStar s).map Prod.snd) :=
    (measurable_pi_apply (X := fun _ ↦ ℝ) j).aestronglyMeasurable
  calc
    ∫ ω : rwSampleSpace m, ω.2 j ∂(rwMeasure m vStar s)
      = ∫ η : Fin (m + 2) → ℝ, η j ∂((rwMeasure m vStar s).map Prod.snd) :=
        (integral_map measurable_snd.aemeasurable hm).symm
    _ = ∫ η : Fin (m + 2) → ℝ, η j ∂μ₂ := by rw [hsnd]
    _ = 0 := (pi_gaussian_mean_and_cov s j j).1

private lemma integral_rwFilterIncrement_eq_zero {m : ℕ} (v s : ℝ) (vStar sTrue : ℝ≥0)
    (k : Fin (m + 2)) :
    ∫ ω : rwSampleSpace m,
      rwFilterIncrement v s (rwObs ω.1 ω.2) k ∂(rwMeasure m vStar sTrue) = 0 := by
  let P := rwMeasure m vStar sTrue
  have hint_obs : ∀ j : Fin (m + 2), Integrable (fun ω : rwSampleSpace m ↦ rwObs ω.1 ω.2 j) P :=
    fun j ↦ ((IsGaussian.hasGaussianLaw_id (μ := P)).map (rwObsCLM j)).integrable.congr
      (ae_of_all _ fun ω ↦ rwObsCLM_apply j ω)
  have hmean_obs : ∀ j : Fin (m + 2), ∫ ω : rwSampleSpace m, rwObs ω.1 ω.2 j ∂P = 0 := fun j ↦ by
    simp only [rwObs_def, rwState_def]
    rw [integral_add (integrable_finsetSum _ fun i _ ↦ (memLp_two_wCoord vStar sTrue i).integrable
      one_le_two) ((memLp_two_ηCoord vStar sTrue j).integrable one_le_two),
      integral_finsetSum _ fun i _ ↦ (memLp_two_wCoord vStar sTrue i).integrable one_le_two]
    simp [integral_wCoord_eq_zero, integral_ηCoord_eq_zero]
  have hmean_filt : ∀ j : Fin (m + 2),
      Integrable (fun ω : rwSampleSpace m ↦ rwFilterMean v s (rwObs ω.1 ω.2) j) P ∧
        ∫ ω : rwSampleSpace m, rwFilterMean v s (rwObs ω.1 ω.2) j ∂P = 0 := fun j ↦ by
    induction j using Fin.induction with
    | zero =>
      simp only [rwFilterMean_zero]
      exact ⟨(hint_obs 0).const_mul _, by rw [integral_const_mul, hmean_obs 0, mul_zero]⟩
    | succ i ih =>
      simp only [rwFilterMean_succ]
      have hsub : Integrable (fun ω : rwSampleSpace m ↦
          rwObs ω.1 ω.2 i.succ - rwFilterMean v s (rwObs ω.1 ω.2) i.castSucc) P :=
        (hint_obs i.succ).sub ih.1
      refine ⟨ih.1.add (hsub.const_mul (rwKalmanGain v s (i.1 + 1))), ?_⟩
      rw [integral_add ih.1 (hsub.const_mul (rwKalmanGain v s (i.1 + 1))), ih.2, zero_add,
        integral_const_mul, integral_sub (hint_obs i.succ) ih.1, hmean_obs i.succ, ih.2,
        sub_zero, mul_zero]
  cases k using Fin.cases with
  | zero => simpa only [rwFilterIncrement_zero, ← rwFilterMean_zero] using (hmean_filt 0).2
  | succ j =>
    have hsub : (fun ω : rwSampleSpace m ↦ rwFilterIncrement v s (rwObs ω.1 ω.2) j.succ) =
        fun ω ↦ rwFilterMean v s (rwObs ω.1 ω.2) j.succ -
          rwFilterMean v s (rwObs ω.1 ω.2) j.castSucc := by
      ext ω; rw [rwFilterIncrement_succ, rwFilterMean_succ, add_sub_cancel_left]
    rw [hsub, integral_sub (hmean_filt j.succ).1 (hmean_filt j.castSucc).1,
      (hmean_filt j.succ).2, (hmean_filt j.castSucc).2, sub_self]

private lemma cov_wCoord {m : ℕ} (vStar s : ℝ≥0) (i j : Fin (m + 2)) :
    cov[fun ω : rwSampleSpace m ↦ ω.1 i, fun ω : rwSampleSpace m ↦ ω.1 j;
      rwMeasure m vStar s] = if i = j then (vStar : ℝ) else 0 := by
  have hfst : (rwMeasure m vStar s).map Prod.fst =
      Measure.pi (fun _ : Fin (m + 2) ↦ gaussianReal 0 vStar) := by
    rw [rwMeasure_def]; exact measurePreserving_fst.map_eq
  rw [← (pi_gaussian_mean_and_cov vStar i j).2, ← hfst,
    covariance_map (measurable_pi_apply i).aestronglyMeasurable
      (measurable_pi_apply j).aestronglyMeasurable measurable_fst.aemeasurable]; rfl

private lemma cov_ηCoord {m : ℕ} (vStar s : ℝ≥0) (i j : Fin (m + 2)) :
    cov[fun ω : rwSampleSpace m ↦ ω.2 i, fun ω : rwSampleSpace m ↦ ω.2 j;
      rwMeasure m vStar s] = if i = j then (s : ℝ) else 0 := by
  have hsnd : (rwMeasure m vStar s).map Prod.snd =
      Measure.pi (fun _ : Fin (m + 2) ↦ gaussianReal 0 s) := by
    rw [rwMeasure_def]; exact measurePreserving_snd.map_eq
  rw [← (pi_gaussian_mean_and_cov s i j).2, ← hsnd,
    covariance_map (measurable_pi_apply i).aestronglyMeasurable
      (measurable_pi_apply j).aestronglyMeasurable measurable_snd.aemeasurable]; rfl

private lemma cov_wCoord_ηCoord {m : ℕ} (vStar s : ℝ≥0) (i j : Fin (m + 2)) :
    cov[fun ω : rwSampleSpace m ↦ ω.1 i, fun ω : rwSampleSpace m ↦ ω.2 j;
      rwMeasure m vStar s] = 0 := by
  rw [rwMeasure_def]
  exact covariance_fst_snd_prod
    ((memLp_id_gaussianReal 2).comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin (m + 2) ↦ gaussianReal 0 vStar) i))
    ((memLp_id_gaussianReal 2).comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin (m + 2) ↦ gaussianReal 0 s) j))

private lemma cov_fun_add_left {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] {X Y Z : Ω → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P) (hZ : MemLp Z 2 P) :
    cov[fun ω ↦ X ω + Y ω, Z; P] = cov[X, Z; P] + cov[Y, Z; P] :=
  covariance_add_left hX hY hZ

private lemma cov_lin_comb_pair {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] {U V : Ω → ℝ} (hU : MemLp U 2 P) (hV : MemLp V 2 P)
    (hUV : cov[U, V; P] = 0) (a b c d : ℝ) :
    cov[fun ω ↦ a * U ω + b * V ω, fun ω ↦ c * U ω + d * V ω; P] =
      a * c * cov[U, U; P] + b * d * cov[V, V; P] := by
  change cov[(fun ω ↦ a * U ω) + (fun ω ↦ b * V ω), (fun ω ↦ c * U ω) + (fun ω ↦ d * V ω); P] = _
  rw [covariance_add_left (hU.const_mul a) (hV.const_mul b)
      ((hU.const_mul c).add (hV.const_mul d)),
    covariance_add_right (hU.const_mul a) (hU.const_mul c) (hV.const_mul d),
    covariance_add_right (hV.const_mul b) (hU.const_mul c) (hV.const_mul d)]
  simp only [covariance_const_mul_left, covariance_const_mul_right, hUV, covariance_comm V U,
    mul_zero, add_zero, zero_add]
  ring

private lemma kalman_riccati_step_identities {P' v s : ℝ} (hP' : 0 ≤ P') (hv : 0 < v)
    (hs : 0 < s) :
    let K := (P' + v) / (P' + v + s)
    (1 - K) ^ 2 * (P' + v) + K ^ 2 * s = (P' + v) * s / (P' + v + s) ∧
      -((1 - K) * K) * (P' + v) + K ^ 2 * s = 0 := by
  intro K; have hden : P' + v + s ≠ 0 := by linarith
  dsimp only [K]; constructor <;> · field_simp [hden]; ring

private lemma cov_rwFilterMean_future {m : ℕ} (v s : ℝ) (vStar sTrue : ℝ≥0)
    (k r : Fin (m + 2)) (hkr : k < r) :
    let P := rwMeasure m vStar sTrue
    cov[fun ω : rwSampleSpace m ↦ rwFilterMean v s (rwObs ω.1 ω.2) k, fun ω ↦ ω.1 r; P] = 0 ∧
      cov[fun ω : rwSampleSpace m ↦ rwFilterMean v s (rwObs ω.1 ω.2) k, fun ω ↦ ω.2 r; P] = 0 := by
  intro P
  have hL2_w : ∀ j, MemLp (fun ω : rwSampleSpace m ↦ ω.1 j) 2 P := memLp_two_wCoord vStar sTrue
  have hL2_η : ∀ j, MemLp (fun ω : rwSampleSpace m ↦ ω.2 j) 2 P := memLp_two_ηCoord vStar sTrue
  have hL2_state : ∀ j, MemLp (fun ω : rwSampleSpace m ↦ rwState ω.1 j) 2 P := fun j ↦
    memLp_finsetSum (Finset.Iic j) fun i _ ↦ hL2_w i
  have hL2_obs : ∀ j, MemLp (fun ω : rwSampleSpace m ↦ rwObs ω.1 ω.2 j) 2 P := fun j ↦
    (hL2_state j).add (hL2_η j)
  have hL2_xhat : ∀ j, MemLp (fun ω : rwSampleSpace m ↦ rwFilterMean v s (rwObs ω.1 ω.2) j) 2 P :=
    memLp_two_rwFilterMean v s vStar sTrue
  have hcov_obs : ∀ j : Fin (m + 2), j < r →
      cov[fun ω : rwSampleSpace m ↦ rwObs ω.1 ω.2 j, fun ω ↦ ω.1 r; P] = 0 ∧
        cov[fun ω : rwSampleSpace m ↦ rwObs ω.1 ω.2 j, fun ω ↦ ω.2 r; P] = 0 := by
    intro j hjr
    have hjr_ne : j ≠ r := ne_of_lt hjr
    simp only [rwObs_def]
    constructor
    · rw [cov_fun_add_left (hL2_state j) (hL2_η j) (hL2_w r)]
      simp only [rwState_def]
      rw [covariance_fun_sum_left' (fun i _ ↦ hL2_w i) (hL2_w r),
        covariance_comm (fun ω : rwSampleSpace m ↦ ω.2 j), cov_wCoord_ηCoord, add_zero]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hir : i ≠ r := ne_of_lt (lt_of_le_of_lt (Finset.mem_Iic.mp hi) hjr)
      rw [cov_wCoord vStar sTrue i r, ite_eq_right_iff.mpr fun h ↦ absurd h hir]
    · rw [cov_fun_add_left (hL2_state j) (hL2_η j) (hL2_η r)]
      simp only [rwState_def]
      rw [covariance_fun_sum_left' (fun i _ ↦ hL2_w i) (hL2_η r),
        Finset.sum_eq_zero fun i _ ↦ cov_wCoord_ηCoord vStar sTrue i r, zero_add,
        cov_ηCoord vStar sTrue j r, ite_eq_right_iff.mpr fun h ↦ absurd h hjr_ne]
  induction k using Fin.induction with
  | zero =>
    simp only [rwFilterMean_zero, covariance_const_mul_left, (hcov_obs 0 hkr).1,
      (hcov_obs 0 hkr).2, mul_zero, and_self]
  | succ j ih =>
    obtain ⟨ihw, ihη⟩ := ih (lt_trans Fin.castSucc_lt_succ hkr)
    have hob := hcov_obs j.succ hkr
    have hdiff_L2 : MemLp (fun ω : rwSampleSpace m ↦
        rwObs ω.1 ω.2 j.succ - rwFilterMean v s (rwObs ω.1 ω.2) j.castSucc) 2 P :=
      (hL2_obs j.succ).sub (hL2_xhat j.castSucc)
    simp only [rwFilterMean_succ]
    constructor
    · rw [cov_fun_add_left (hL2_xhat j.castSucc)
          (hdiff_L2.const_mul (rwKalmanGain v s (j.1 + 1))) (hL2_w r),
        covariance_const_mul_left,
        covariance_fun_sub_left (hL2_obs j.succ) (hL2_xhat j.castSucc) (hL2_w r),
        ihw, hob.1, sub_zero, mul_zero, add_zero]
    · rw [cov_fun_add_left (hL2_xhat j.castSucc)
          (hdiff_L2.const_mul (rwKalmanGain v s (j.1 + 1))) (hL2_η r),
        covariance_const_mul_left,
        covariance_fun_sub_left (hL2_obs j.succ) (hL2_xhat j.castSucc) (hL2_η r),
        ihη, hob.2, sub_zero, mul_zero, add_zero]

private lemma cov_rwFilterIncrement_future {m : ℕ} (v s : ℝ) (vStar sTrue : ℝ≥0)
    (j r : Fin (m + 2)) (hjr : j < r) :
    let P := rwMeasure m vStar sTrue
    cov[fun ω : rwSampleSpace m ↦ rwFilterIncrement v s (rwObs ω.1 ω.2) j, fun ω ↦ ω.1 r; P] = 0 ∧
      cov[fun ω : rwSampleSpace m ↦ rwFilterIncrement v s (rwObs ω.1 ω.2) j,
        fun ω ↦ ω.2 r; P] = 0 := by
  intro P
  have hL2_w : ∀ i, MemLp (fun ω : rwSampleSpace m ↦ ω.1 i) 2 P := memLp_two_wCoord vStar sTrue
  have hL2_η : ∀ i, MemLp (fun ω : rwSampleSpace m ↦ ω.2 i) 2 P := memLp_two_ηCoord vStar sTrue
  have hL2_xhat : ∀ i, MemLp (fun ω : rwSampleSpace m ↦ rwFilterMean v s (rwObs ω.1 ω.2) i) 2 P :=
    memLp_two_rwFilterMean v s vStar sTrue
  cases j using Fin.cases with
  | zero =>
    simpa only [rwFilterIncrement_zero, ← rwFilterMean_zero] using
      cov_rwFilterMean_future v s vStar sTrue 0 r hjr
  | succ q =>
    have h1 := cov_rwFilterMean_future v s vStar sTrue q.succ r hjr
    have h2 := cov_rwFilterMean_future v s vStar sTrue q.castSucc r
      (lt_trans Fin.castSucc_lt_succ hjr)
    have hsub : (fun ω : rwSampleSpace m ↦ rwFilterIncrement v s (rwObs ω.1 ω.2) q.succ) =
        fun ω ↦ rwFilterMean v s (rwObs ω.1 ω.2) q.succ -
          rwFilterMean v s (rwObs ω.1 ω.2) q.castSucc := by
      ext ω; rw [rwFilterIncrement_succ, rwFilterMean_succ, add_sub_cancel_left]
    rw [hsub]
    exact ⟨by rw [covariance_fun_sub_left (hL2_xhat q.succ) (hL2_xhat q.castSucc) (hL2_w r),
        h1.1, h2.1, sub_self],
      by rw [covariance_fun_sub_left (hL2_xhat q.succ) (hL2_xhat q.castSucc) (hL2_η r),
        h1.2, h2.2, sub_self]⟩

private lemma rwFilter_kalman_orthogonality {m : ℕ} {vStar s : ℝ≥0}
    (hv : 0 < (vStar : ℝ)) (hs : 0 < (s : ℝ)) :
    let P := rwMeasure m vStar s
    let v := (vStar : ℝ)
    let sr := (s : ℝ)
    let xhat : Fin (m + 2) → rwSampleSpace m → ℝ :=
      fun k ω ↦ rwFilterMean v sr (rwObs ω.1 ω.2) k
    let Δ : Fin (m + 2) → rwSampleSpace m → ℝ :=
      fun k ω ↦ rwFilterIncrement v sr (rwObs ω.1 ω.2) k
    let err : Fin (m + 2) → rwSampleSpace m → ℝ := fun k ω ↦ xhat k ω - rwState ω.1 k
    ∀ k : Fin (m + 2),
      cov[err k, err k; P] = rwFilterVar v sr (k.1 + 1) ∧
        (∀ j : Fin (m + 2), j ≤ k → cov[err k, Δ j; P] = 0) ∧
        (∀ j : Fin (m + 2), j < k → cov[Δ k, Δ j; P] = 0) := by
  intro P v sr xhat Δ err
  have hL2_w : ∀ j, MemLp (fun ω : rwSampleSpace m ↦ ω.1 j) 2 P := memLp_two_wCoord vStar s
  have hL2_η : ∀ j, MemLp (fun ω : rwSampleSpace m ↦ ω.2 j) 2 P := memLp_two_ηCoord vStar s
  have hL2_state : ∀ k, MemLp (fun ω : rwSampleSpace m ↦ rwState ω.1 k) 2 P := fun k ↦
    memLp_finsetSum (Finset.Iic k) fun j _ ↦ hL2_w j
  have hL2_xhat : ∀ k, MemLp (xhat k) 2 P := memLp_two_rwFilterMean v sr vStar s
  have hL2_Δ : ∀ k, MemLp (Δ k) 2 P := fun k ↦
    ((hasGaussianLaw_rwFilterIncrement (m := m) v sr vStar s).eval k).memLp_two
  have hL2_err : ∀ k, MemLp (err k) 2 P := fun k ↦ (hL2_xhat k).sub (hL2_state k)
  have hcov_state_future : ∀ k r : Fin (m + 2), k < r →
      cov[fun ω ↦ rwState ω.1 k, fun ω ↦ ω.1 r; P] = 0 ∧
        cov[fun ω ↦ rwState ω.1 k, fun ω ↦ ω.2 r; P] = 0 := by
    intro k r hkr; simp only [rwState_def]
    rw [covariance_fun_sum_left' (fun j _ ↦ hL2_w j) (hL2_w r),
      covariance_fun_sum_left' (fun j _ ↦ hL2_w j) (hL2_η r)]
    refine ⟨Finset.sum_eq_zero fun j hj ↦ ?_,
      Finset.sum_eq_zero fun j _ ↦ cov_wCoord_ηCoord vStar s j r⟩
    have hjr : j ≠ r := ne_of_lt (lt_of_le_of_lt (Finset.mem_Iic.mp hj) hkr)
    rw [cov_wCoord vStar s j r, ite_eq_right_iff.mpr fun h ↦ absurd h hjr]
  intro k
  induction k using Fin.induction with
  | zero =>
    let K₀ := rwKalmanGain v sr 0
    have hx0 : xhat 0 = fun ω ↦ K₀ * ω.1 0 + K₀ * ω.2 0 := by
      ext ω; dsimp only [xhat]; rw [rwFilterMean_zero, rwObs_def, rwState_zero, mul_add]
    have hΔ0 : Δ 0 = xhat 0 := by ext ω; simp [Δ, xhat]
    have herr0 : err 0 = fun ω ↦ (K₀ - 1) * ω.1 0 + K₀ * ω.2 0 := by
      ext ω; simp only [err, hx0, rwState_zero]; ring
    have hric := kalman_riccati_step_identities (le_rfl : (0 : ℝ) ≤ 0) hv hs
    have hK0_eq : K₀ = (0 + v) / (0 + v + sr) := by
      dsimp only [K₀]; rw [rwKalmanGain_def, rwFilterVar_zero]
    have hvar0 : cov[err 0, err 0; P] = rwFilterVar v sr 1 := by
      rw [herr0, cov_lin_comb_pair (hL2_w 0) (hL2_η 0) (cov_wCoord_ηCoord vStar s 0 0),
        cov_wCoord, cov_ηCoord, rwFilterVar_succ, rwFilterVar_zero, hK0_eq]
      simp only [ite_true]; dsimp only [v, sr] at *; linarith [hric.1]
    have horth0 : ∀ j : Fin (m + 2), j ≤ 0 → cov[err 0, Δ j; P] = 0 := by
      intro j hj
      have hj0 : j = 0 := Fin.le_zero_iff.mp hj
      subst hj0
      rw [hΔ0, herr0, hx0, cov_lin_comb_pair (hL2_w 0) (hL2_η 0) (cov_wCoord_ηCoord vStar s 0 0),
        cov_wCoord, cov_ηCoord, hK0_eq]
      simp only [ite_true]; dsimp only [v, sr] at *; linarith [hric.2]
    exact ⟨hvar0, horth0, fun j hj ↦ by exfalso; exact Fin.not_lt_zero j hj⟩
  | succ i ih =>
    obtain ⟨hvar_i, horth_i, _⟩ := ih
    let P' := rwFilterVar v sr (i.1 + 1)
    let K := rwKalmanGain v sr (i.1 + 1)
    have hP'_nn : 0 ≤ P' := rwFilterVar_nonneg hv.le hs.le (i.1 + 1)
    have hK_eq : K = (P' + v) / (P' + v + sr) := rfl
    have hi_lt : i.castSucc < i.succ := Fin.castSucc_lt_succ
    let u : rwSampleSpace m → ℝ := fun ω ↦ err i.castSucc ω - ω.1 i.succ
    have hL2_u : MemLp u 2 P := (hL2_err i.castSucc).sub (hL2_w i.succ)
    have herr_w_zero : cov[err i.castSucc, fun ω ↦ ω.1 i.succ; P] = 0 := by
      rw [covariance_fun_sub_left (hL2_xhat i.castSucc) (hL2_state i.castSucc) (hL2_w i.succ),
        (cov_rwFilterMean_future v sr vStar s i.castSucc i.succ hi_lt).1,
        (hcov_state_future i.castSucc i.succ hi_lt).1, sub_self]
    have herr_η_zero : cov[err i.castSucc, fun ω ↦ ω.2 i.succ; P] = 0 := by
      rw [covariance_fun_sub_left (hL2_xhat i.castSucc) (hL2_state i.castSucc) (hL2_η i.succ),
        (cov_rwFilterMean_future v sr vStar s i.castSucc i.succ hi_lt).2,
        (hcov_state_future i.castSucc i.succ hi_lt).2, sub_self]
    have hu_var : cov[u, u; P] = P' + v := by
      rw [covariance_fun_sub_left (hL2_err i.castSucc) (hL2_w i.succ) hL2_u,
        covariance_fun_sub_right (hL2_err i.castSucc) (hL2_err i.castSucc) (hL2_w i.succ),
        covariance_fun_sub_right (hL2_w i.succ) (hL2_err i.castSucc) (hL2_w i.succ),
        hvar_i, herr_w_zero, covariance_comm (fun ω : rwSampleSpace m ↦ ω.1 i.succ),
        herr_w_zero, cov_wCoord]; simp [P', v]
    have hu_η_zero : cov[u, fun ω ↦ ω.2 i.succ; P] = 0 := by
      rw [covariance_fun_sub_left (hL2_err i.castSucc) (hL2_w i.succ) (hL2_η i.succ),
        herr_η_zero, cov_wCoord_ηCoord, sub_self]
    have hΔ_succ_eq : Δ i.succ = fun ω ↦ (-K) * u ω + K * ω.2 i.succ := by
      ext ω; dsimp only [Δ, u, err, xhat, K]; rw [rwFilterIncrement_succ, rwObs_def, rwState_succ]
      ring
    have herr_succ_eq : err i.succ = fun ω ↦ (1 - K) * u ω + K * ω.2 i.succ := by
      ext ω; dsimp only [err, u, xhat, K]; rw [rwFilterMean_succ, rwObs_def, rwState_succ]; ring
    have hric := kalman_riccati_step_identities hP'_nn hv hs
    have hvar_succ : cov[err i.succ, err i.succ; P] = rwFilterVar v sr (i.succ.1 + 1) := by
      rw [herr_succ_eq, cov_lin_comb_pair hL2_u (hL2_η i.succ) hu_η_zero, hu_var, cov_ηCoord,
        Fin.val_succ, rwFilterVar_succ, hK_eq]
      simp only [ite_true]; dsimp only [P', v, sr] at hric ⊢; linarith [hric.1]
    have hu_orth_prev : ∀ j : Fin (m + 2), j ≤ i.castSucc → cov[u, Δ j; P] = 0 := fun j hj ↦ by
      rw [covariance_fun_sub_left (hL2_err i.castSucc) (hL2_w i.succ) (hL2_Δ j),
        horth_i j hj, covariance_comm (fun ω : rwSampleSpace m ↦ ω.1 i.succ),
        (cov_rwFilterIncrement_future v sr vStar s j i.succ (lt_of_le_of_lt hj hi_lt)).1, sub_self]
    have hΔ_succ_prev : ∀ j : Fin (m + 2), j < i.succ → cov[Δ i.succ, Δ j; P] = 0 := fun j hj ↦ by
      rw [hΔ_succ_eq, cov_fun_add_left (hL2_u.const_mul (-K)) ((hL2_η i.succ).const_mul K)
          (hL2_Δ j), covariance_const_mul_left, covariance_const_mul_left,
        hu_orth_prev j (Fin.le_castSucc_iff.mpr hj),
        covariance_comm (fun ω : rwSampleSpace m ↦ ω.2 i.succ),
        (cov_rwFilterIncrement_future v sr vStar s j i.succ hj).2]; ring
    have horth_succ : ∀ j : Fin (m + 2), j ≤ i.succ → cov[err i.succ, Δ j; P] = 0 := fun j hj ↦ by
      rcases lt_or_eq_of_le hj with hj_lt | rfl
      · rw [herr_succ_eq, cov_fun_add_left (hL2_u.const_mul _) ((hL2_η i.succ).const_mul _)
            (hL2_Δ j), covariance_const_mul_left, covariance_const_mul_left,
          hu_orth_prev j (Fin.le_castSucc_iff.mpr hj_lt),
          covariance_comm (fun ω : rwSampleSpace m ↦ ω.2 i.succ),
          (cov_rwFilterIncrement_future v sr vStar s j i.succ hj_lt).2]; ring
      · rw [herr_succ_eq, hΔ_succ_eq, cov_lin_comb_pair hL2_u (hL2_η i.succ) hu_η_zero,
          hu_var, cov_ηCoord, hK_eq]
        simp only [ite_true]; dsimp only [v, sr] at hric ⊢; linarith [hric.2]
    exact ⟨hvar_succ, horth_succ, hΔ_succ_prev⟩

/-- Pairwise zero covariance of the estimated filter increments `(Δ_0, …, Δ_{m+1})` when the
candidate step variance matches the true Brownian increment variance `v = vStar > 0` (`s > 0`). -/
theorem covariance_rwFilterIncrement_at_true_param {m : ℕ} {vStar s : ℝ≥0}
    (hv : 0 < vStar) (hs : 0 < s) {i j : Fin (m + 2)} (hij : i ≠ j) :
    cov[fun ω : rwSampleSpace m ↦ rwFilterIncrement vStar s (rwObs ω.1 ω.2) i,
      fun ω : rwSampleSpace m ↦ rwFilterIncrement vStar s (rwObs ω.1 ω.2) j;
      rwMeasure m vStar s] = 0 := by
  have horth := rwFilter_kalman_orthogonality (m := m) (NNReal.coe_pos.mpr hv)
    (NNReal.coe_pos.mpr hs)
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · rw [covariance_comm]; exact (horth j).2.2 i hlt
  · exact absurd rfl hij
  · exact (horth i).2.2 j hgt

/-- Mutual stochastic independence (`ProbabilityTheory.iIndepFun`) of all estimated filter
increments `(Δ_0, …, Δ_{m+1})` at the true parameter `v = vStar > 0` (`s > 0`). -/
theorem iIndepFun_rwFilterIncrement_at_true_param {m : ℕ} {vStar s : ℝ≥0}
    (hv : 0 < vStar) (hs : 0 < s) :
    iIndepFun (fun k (ω : rwSampleSpace m) ↦ rwFilterIncrement vStar s (rwObs ω.1 ω.2) k)
      (rwMeasure m vStar s) := by
  have hg := hasGaussianLaw_rwFilterIncrement (m := m) (vStar : ℝ) (s : ℝ) vStar s
  exact hg.iIndepFun_of_covariance_eq_zero fun _ _ hij ↦
    covariance_rwFilterIncrement_at_true_param hv hs hij

/-- Exact unbiasedness `E[T(σ*)] = 0` of the normalized lag-1 autocorrelation statistic evaluated
on the filter increments `rwFilterIncrement vStar s` at the true parameter `vStar > 0` (`s > 0`). -/
theorem integral_lagOneAutocorr_rwFilterIncrement_eq_zero {m : ℕ} {vStar s : ℝ≥0}
    (hv : 0 < vStar) (hs : 0 < s) (C : ℝ) :
    ∫ ω : rwSampleSpace m,
      lagOneAutocorr C (rwFilterIncrement vStar s (rwObs ω.1 ω.2))
        ∂(rwMeasure m vStar s) = 0 := by
  let P := rwMeasure m vStar s
  let Δ : Fin (m + 2) → rwSampleSpace m → ℝ :=
    fun k ω ↦ rwFilterIncrement vStar s (rwObs ω.1 ω.2) k
  have hgauss := hasGaussianLaw_rwFilterIncrement (m := m) (vStar : ℝ) (s : ℝ) vStar s
  have h_meas : ∀ k, AEMeasurable (Δ k) P := fun k ↦ (hgauss.eval k).aemeasurable
  have h_indep : iIndepFun Δ P := iIndepFun_rwFilterIncrement_at_true_param hv hs
  have h_symm : ∀ k, P.map (Δ k) = P.map (fun ω ↦ -Δ k ω) := fun k ↦ by
    have hk : HasGaussianLaw (Δ k) P := hgauss.eval k
    have hmap1 : P.map (Δ k) = gaussianReal 0 Var[Δ k; P].toNNReal := by
      rw [hk.map_eq_gaussianReal, integral_rwFilterIncrement_eq_zero vStar s vStar s k]
    change P.map (Δ k) = P.map (Neg.neg ∘ Δ k)
    rw [← AEMeasurable.map_map_of_aemeasurable measurable_neg.aemeasurable hk.aemeasurable,
      hmap1, gaussianReal_map_neg, neg_zero]
  exact (integral_lagOneAutocorr_eq_zero_of_iIndepFun_symm C h_meas h_indep h_symm).2

/-- Closed-form lag-1 increment cross-moment under parameter mismatch (`v` versus true `vStar`):
`E[Δ_1(v) Δ_0(v)] = K_1(v) K_0(v) ((1 - K_0(v)) vStar - K_0(v) s)
= K_1(v) K_0(v) s (vStar - v) / (v + s)`. -/
theorem covariance_rwFilterIncrement_mismatch {m : ℕ} {v : ℝ} {vStar s : ℝ≥0}
    (hv : 0 < v) (hs : 0 < s) :
    let P := rwMeasure m vStar s
    let sr := (s : ℝ)
    let K₀ := rwKalmanGain v sr 0
    let K₁ := rwKalmanGain v sr 1
    let Δ₀ : rwSampleSpace m → ℝ := fun ω ↦ rwFilterIncrement v sr (rwObs ω.1 ω.2) 0
    let Δ₁ : rwSampleSpace m → ℝ := fun ω ↦ rwFilterIncrement v sr (rwObs ω.1 ω.2) 1
    (∫ ω, Δ₁ ω * Δ₀ ω ∂P = K₁ * K₀ * ((1 - K₀) * (vStar : ℝ) - K₀ * sr)) ∧
      (∫ ω, Δ₁ ω * Δ₀ ω ∂P = K₁ * K₀ * sr * ((vStar : ℝ) - v) / (v + sr)) := by
  intro P sr K₀ K₁ Δ₀ Δ₁
  have hvs_pos : 0 < v + sr := by linarith [NNReal.coe_pos.mpr hs]
  have hL2_w : ∀ j, MemLp (fun ω : rwSampleSpace m ↦ ω.1 j) 2 P := memLp_two_wCoord vStar s
  have hL2_η : ∀ j, MemLp (fun ω : rwSampleSpace m ↦ ω.2 j) 2 P := memLp_two_ηCoord vStar s
  have hL2_Δ₀ : MemLp Δ₀ 2 P :=
    ((hasGaussianLaw_rwFilterIncrement (m := m) v sr vStar s).eval 0).memLp_two
  have hL2_Δ₁ : MemLp Δ₁ 2 P :=
    ((hasGaussianLaw_rwFilterIncrement (m := m) v sr vStar s).eval 1).memLp_two
  have hint_eq_cov : ∫ ω, Δ₁ ω * Δ₀ ω ∂P = cov[Δ₁, Δ₀; P] := by
    have hc := covariance_eq_sub hL2_Δ₁ hL2_Δ₀
    rw [integral_rwFilterIncrement_eq_zero v sr vStar s 1,
      integral_rwFilterIncrement_eq_zero v sr vStar s 0, zero_mul, sub_zero] at hc
    exact hc.symm
  have h0_ne_1 : (0 : Fin (m + 2)) ≠ (1 : Fin (m + 2)) := fun h ↦ by simpa using congrArg Fin.val h
  have hΔ₀_expand : Δ₀ = fun ω ↦ K₀ * ω.1 0 + K₀ * ω.2 0 := by
    ext ω; dsimp only [Δ₀, K₀]; rw [rwFilterIncrement_zero, rwObs_def, rwState_zero, mul_add]
  have h1_succ : (1 : Fin (m + 2)) = (0 : Fin (m + 1)).succ := rfl
  have hstate1 : ∀ ω : rwSampleSpace m, rwState ω.1 1 = ω.1 0 + ω.1 1 := fun ω ↦ by
    rw [h1_succ, rwState_succ, Fin.castSucc_zero, rwState_zero]
  have hΔ₁_expand : Δ₁ = fun ω ↦
      (K₁ * (1 - K₀)) * ω.1 0 + (-(K₁ * K₀)) * ω.2 0 + K₁ * ω.1 1 + K₁ * ω.2 1 := by
    ext ω
    have hstep : rwFilterIncrement v sr (rwObs ω.1 ω.2) 1 =
        K₁ * (rwObs ω.1 ω.2 1 - rwFilterMean v sr (rwObs ω.1 ω.2) 0) := by
      rw [h1_succ, rwFilterIncrement_succ]; simp [K₁]
    dsimp only [Δ₁, K₀]
    rw [hstep, rwObs_def, hstate1 ω, rwFilterMean_zero, rwObs_def, rwState_zero]; ring
  let A₁ : rwSampleSpace m → ℝ := fun ω ↦ (K₁ * (1 - K₀)) * ω.1 0 + (-(K₁ * K₀)) * ω.2 0
  let A₂ : rwSampleSpace m → ℝ := fun ω ↦ K₁ * ω.1 1 + K₁ * ω.2 1
  have hL2_A₁ : MemLp A₁ 2 P := ((hL2_w 0).const_mul _).add ((hL2_η 0).const_mul _)
  have hL2_A₂ : MemLp A₂ 2 P := ((hL2_w 1).const_mul _).add ((hL2_η 1).const_mul _)
  have hcov_A₂_Δ₀ : cov[A₂, Δ₀; P] = 0 := by
    rw [hΔ₀_expand]
    change cov[(fun ω ↦ K₁ * ω.1 1) + (fun ω ↦ K₁ * ω.2 1),
      (fun ω ↦ K₀ * ω.1 0) + (fun ω ↦ K₀ * ω.2 0); P] = 0
    rw [covariance_add_left ((hL2_w 1).const_mul _) ((hL2_η 1).const_mul _)
        (((hL2_w 0).const_mul _).add ((hL2_η 0).const_mul _)),
      covariance_add_right ((hL2_w 1).const_mul _) ((hL2_w 0).const_mul _) ((hL2_η 0).const_mul _),
      covariance_add_right ((hL2_η 1).const_mul _) ((hL2_w 0).const_mul _) ((hL2_η 0).const_mul _)]
    simp only [covariance_const_mul_left, covariance_const_mul_right]
    rw [cov_wCoord vStar s 1 0, cov_wCoord_ηCoord vStar s 1 0,
      covariance_comm (fun ω : rwSampleSpace m ↦ ω.2 1), cov_wCoord_ηCoord vStar s 0 1,
      cov_ηCoord vStar s 1 0, ite_eq_right_iff.mpr fun h ↦ absurd h h0_ne_1.symm,
      ite_eq_right_iff.mpr fun h ↦ absurd h h0_ne_1.symm]; ring
  have hcov_A₁_Δ₀ : cov[A₁, Δ₀; P] = K₁ * K₀ * ((1 - K₀) * (vStar : ℝ) - K₀ * sr) := by
    rw [hΔ₀_expand]; dsimp only [A₁]
    rw [cov_lin_comb_pair (hL2_w 0) (hL2_η 0) (cov_wCoord_ηCoord vStar s 0 0),
      cov_wCoord, cov_ηCoord]
    simp only [ite_true]; ring
  have hfirst : ∫ ω, Δ₁ ω * Δ₀ ω ∂P = K₁ * K₀ * ((1 - K₀) * (vStar : ℝ) - K₀ * sr) := by
    rw [hint_eq_cov]
    have hsplit : Δ₁ = A₁ + A₂ := by
      ext ω; rw [hΔ₁_expand]; dsimp only [A₁, A₂, Pi.add_apply]; ring
    rw [hsplit, covariance_add_left hL2_A₁ hL2_A₂ hL2_Δ₀, hcov_A₁_Δ₀, hcov_A₂_Δ₀, add_zero]
  refine ⟨hfirst, ?_⟩
  have hK₀_val : K₀ = v / (v + sr) := by
    dsimp only [K₀]; rw [rwKalmanGain_def, rwFilterVar_zero, zero_add]
  rw [hfirst, hK₀_val]; field_simp [hvs_pos.ne']; ring

/-- Sharp sign characterization of parameter identifiability at step 1: for `v > 0`, `vStar : ℝ≥0`,
and `s > 0`, `E[Δ_1(v) Δ_0(v)] = 0 ↔ v = vStar`, with `E[Δ_1(v) Δ_0(v)] > 0` when `v < vStar` and
`E[Δ_1(v) Δ_0(v)] < 0` when `v > vStar`. -/
theorem covariance_rwFilterIncrement_mismatch_sign {m : ℕ} {v : ℝ} {vStar s : ℝ≥0}
    (hv : 0 < v) (hs : 0 < s) :
    let P := rwMeasure m vStar s
    let sr := (s : ℝ)
    let Δ₀ : rwSampleSpace m → ℝ := fun ω ↦ rwFilterIncrement v sr (rwObs ω.1 ω.2) 0
    let Δ₁ : rwSampleSpace m → ℝ := fun ω ↦ rwFilterIncrement v sr (rwObs ω.1 ω.2) 1
    (∫ ω, Δ₁ ω * Δ₀ ω ∂P = 0 ↔ v = (vStar : ℝ)) ∧
      (v < (vStar : ℝ) → 0 < ∫ ω, Δ₁ ω * Δ₀ ω ∂P) ∧
      ((vStar : ℝ) < v → ∫ ω, Δ₁ ω * Δ₀ ω ∂P < 0) := by
  intro P sr Δ₀ Δ₁
  have hsr : 0 < sr := NNReal.coe_pos.mpr hs
  have hK₀_pos : 0 < rwKalmanGain v sr 0 := rwKalmanGain_pos hv hsr 0
  have hK₁_pos : 0 < rwKalmanGain v sr 1 := rwKalmanGain_pos hv hsr 1
  have hvs_pos : 0 < v + sr := by linarith
  have hfac_pos : 0 < rwKalmanGain v sr 1 * rwKalmanGain v sr 0 * sr / (v + sr) := by positivity
  have hform := (covariance_rwFilterIncrement_mismatch (m := m) (vStar := vStar) hv hs).2
  have hrew : ∫ ω, Δ₁ ω * Δ₀ ω ∂P =
      (rwKalmanGain v sr 1 * rwKalmanGain v sr 0 * sr / (v + sr)) * ((vStar : ℝ) - v) := by
    rw [hform]; ring
  rw [hrew]
  refine ⟨⟨?_, fun heq ↦ mul_eq_zero.mpr (Or.inr (by linarith))⟩,
    fun hlt ↦ mul_pos hfac_pos (sub_pos.mpr hlt),
    fun hgt ↦ mul_neg_of_pos_of_neg hfac_pos (sub_neg.mpr hgt)⟩
  rintro h0
  rcases mul_eq_zero.mp h0 with hf | hsub
  · exfalso; exact hfac_pos.ne' hf
  · linarith

/-- Concrete non-degenerate parameter-identification benchmark at the paper's exact parameters
`N = 100` (`m = 98`), `σ* = 10⁻²`, `δ = 10⁻²` (`v* = σ* δ = 10⁻⁴`), `s = 10⁻⁴`, and `C = 4`:
at the true parameter `v = v*`, all `100` estimated increments are mutually independent and
`E[T(σ*)] = 0`, whereas at the initial overestimate `σ_0 = 10 σ*` (`v_0 = 10⁻³ > v*`), the step-1
increment cross-moment `E[Δ_1 Δ_0]` is strictly negative. -/
theorem paper_benchmark_parameter_identification :
    let vStar : ℝ≥0 := ⟨(10 : ℝ)⁻¹ ^ 4, by positivity⟩
    let s : ℝ≥0 := ⟨(10 : ℝ)⁻¹ ^ 4, by positivity⟩
    let P := rwMeasure 98 vStar s
    iIndepFun (fun k (ω : rwSampleSpace 98) ↦ rwFilterIncrement vStar s (rwObs ω.1 ω.2) k) P ∧
      ∫ ω : rwSampleSpace 98,
        lagOneAutocorr 4 (rwFilterIncrement vStar s (rwObs ω.1 ω.2)) ∂P = 0 ∧
      ∫ ω : rwSampleSpace 98,
        rwFilterIncrement ((10 : ℝ)⁻¹ ^ 3) s (rwObs ω.1 ω.2) 1 *
          rwFilterIncrement ((10 : ℝ)⁻¹ ^ 3) s (rwObs ω.1 ω.2) 0 ∂P < 0 := by
  intro vStar s P
  have hvStar_coe : (vStar : ℝ) = (10 : ℝ)⁻¹ ^ 4 := rfl
  have hs_coe : (s : ℝ) = (10 : ℝ)⁻¹ ^ 4 := rfl
  have hvStar : 0 < vStar := NNReal.coe_pos.mp (by rw [hvStar_coe]; positivity)
  have hs : 0 < s := NNReal.coe_pos.mp (by rw [hs_coe]; positivity)
  refine ⟨iIndepFun_rwFilterIncrement_at_true_param hvStar hs,
    integral_lagOneAutocorr_rwFilterIncrement_eq_zero hvStar hs 4,
    (covariance_rwFilterIncrement_mismatch_sign (m := 98) (v := (10 : ℝ)⁻¹ ^ 3)
      (by positivity) hs).2.2 (by rw [hvStar_coe]; norm_num)⟩

/-! ### Section 4: Gaussian Empirical Variance Reconstruction Benchmark -/

/-- Empirical variance estimator `(1 / N) ∑_{i=0}^{N-1} Z_i^2` reconstructed from `N` mean-zero
Gaussian observations `Z : Fin N → ℝ`. -/
noncomputable def reconstructedGaussianVar {N : ℕ} (Z : Fin N → ℝ) : ℝ :=
  (∑ i : Fin N, (Z i) ^ 2) / N

/-- Definitional unfolding of `reconstructedGaussianVar`. -/
lemma reconstructedGaussianVar_def {N : ℕ} (Z : Fin N → ℝ) :
    reconstructedGaussianVar Z = (∑ i : Fin N, (Z i) ^ 2) / N := by rfl

/-- Evaluation formula for `reconstructedGaussianVar`. -/
@[simp, grind =]
lemma reconstructedGaussianVar_apply {N : ℕ} (Z : Fin N → ℝ) :
    reconstructedGaussianVar Z = (∑ i : Fin N, (Z i) ^ 2) / N := by rfl

private lemma memLp_two_sq_gaussianReal_zero (v : ℝ≥0) :
    MemLp (fun z : ℝ ↦ z ^ 2) 2 (gaussianReal 0 v) := by
  rw [memLp_two_iff_integrable_sq (by fun_prop)]
  have h4 := (memLp_id_gaussianReal' (μ := 0) (v := v) 4 (by norm_num)).integrable_norm_pow
    (by norm_num)
  refine h4.congr (ae_of_all _ fun z ↦ ?_)
  simp only [id_eq, Real.norm_eq_abs]
  have hsq : |z| ^ 4 = (|z| ^ 2) ^ 2 := by ring
  rw [hsq, sq_abs]

/-- Exact unbiasedness of `reconstructedGaussianVar`: for `1 ≤ N` i.i.d. `N(0, v)` samples,
`E[(1 / N) ∑_{i=1}^N Z_i^2] = v`. -/
theorem integral_reconstructedGaussianVar {N : ℕ} (hN : 1 ≤ N) (v : ℝ≥0) :
    ∫ Z, reconstructedGaussianVar Z ∂(Measure.pi fun _ : Fin N ↦ gaussianReal 0 v) = (v : ℝ) := by
  let μ := Measure.pi fun _ : Fin N ↦ gaussianReal 0 v
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hint_coord : ∀ i : Fin N, Integrable (fun Z : Fin N → ℝ ↦ (Z i) ^ 2) μ := fun i ↦
    ((memLp_id_gaussianReal' (μ := 0) (v := v) 2 (by norm_num)).comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin N ↦ gaussianReal 0 v) i)).integrable_sq
  have hmean_coord : ∀ i : Fin N, ∫ Z : Fin N → ℝ, (Z i) ^ 2 ∂μ = (v : ℝ) := fun i ↦ by
    have hev : μ.map (fun Z : Fin N → ℝ ↦ Z i) = gaussianReal 0 v :=
      (measurePreserving_eval (fun _ : Fin N ↦ gaussianReal 0 v) i).map_eq
    have hmeas_sq : AEStronglyMeasurable (fun z : ℝ ↦ z ^ 2) (μ.map (fun Z : Fin N → ℝ ↦ Z i)) :=
      (continuous_pow 2).measurable.aestronglyMeasurable
    calc
      ∫ Z : Fin N → ℝ, (Z i) ^ 2 ∂μ
        = ∫ z : ℝ, z ^ 2 ∂(μ.map (fun Z : Fin N → ℝ ↦ Z i)) :=
          (integral_map (measurable_pi_apply (X := fun _ ↦ ℝ) i).aemeasurable hmeas_sq).symm
      _ = ∫ z : ℝ, z ^ 2 ∂(gaussianReal 0 v) := by rw [hev]
      _ = (v : ℝ) := by rw [TauCeti.Probability.integral_sq_gaussianReal]; ring
  simp_rw [reconstructedGaussianVar_def]
  rw [integral_div, integral_finsetSum Finset.univ fun i _ ↦ hint_coord i]
  simp only [hmean_coord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_div_cancel_left₀ _ hN_ne]

/-- Exact variance `Var(Z^2) = 2 v^2` of the square of a centered Gaussian `Z ~ N(0, v)`. -/
theorem variance_sq_gaussianReal_zero (v : ℝ≥0) :
    Var[fun z : ℝ ↦ z ^ 2; gaussianReal 0 v] = 2 * (v : ℝ) ^ 2 := by
  rw [variance_eq_sub (memLp_two_sq_gaussianReal_zero v)]
  have h4 : (∫ z : ℝ, ((fun x : ℝ ↦ x ^ 2) ^ 2) z ∂gaussianReal 0 v) = 3 * (v : ℝ) ^ 2 := by
    have heq : ((fun x : ℝ ↦ x ^ 2) ^ 2) = fun z : ℝ ↦ (z - 0) ^ 4 := by ext z; simp; ring
    rw [heq, TauCeti.Probability.integral_sub_pow_four_gaussianReal]
  have h2 : (∫ z : ℝ, z ^ 2 ∂gaussianReal 0 v) = (v : ℝ) := by
    simpa using TauCeti.Probability.integral_sq_gaussianReal 0 v
  rw [h4, h2]; ring

/-- Exact variance `Var((1 / N) ∑_{i=1}^N Z_i^2) = 2 v^2 / N` for `1 ≤ N` i.i.d. `N(0, v)`
observations. -/
theorem variance_reconstructedGaussianVar {N : ℕ} (hN : 1 ≤ N) (v : ℝ≥0) :
    Var[reconstructedGaussianVar; Measure.pi fun _ : Fin N ↦ gaussianReal 0 v] =
      2 * (v : ℝ) ^ 2 / N := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfn : (reconstructedGaussianVar : (Fin N → ℝ) → ℝ) =
      fun Z ↦ (∑ i : Fin N, (fun _ : Fin N ↦ fun z : ℝ ↦ z ^ 2) i (Z i)) * (N : ℝ)⁻¹ := by
    ext Z; simp [div_eq_mul_inv]
  have hsum_eq : (fun Z : Fin N → ℝ ↦ ∑ i : Fin N, (Z i) ^ 2) =
      ∑ i : Fin N, fun Z : Fin N → ℝ ↦ (fun _ : Fin N ↦ fun z : ℝ ↦ z ^ 2) i (Z i) := by
    ext Z; simp
  rw [hfn, variance_mul_const, hsum_eq,
    variance_sum_pi (fun _ ↦ memLp_two_sq_gaussianReal_zero v)]
  simp only [variance_sq_gaussianReal_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp [hN_ne]

/-- At sample size `N = 100`, the variance of `reconstructedGaussianVar` for `N(0, v)` observations
equals `0.02 * v^2` (standard deviation `√0.02 * v`). -/
theorem variance_reconstructedGaussianVar_100 (v : ℝ≥0) :
    Var[reconstructedGaussianVar; Measure.pi fun _ : Fin 100 ↦ gaussianReal 0 v] =
      (0.02 : ℝ) * (v : ℝ) ^ 2 := by
  rw [variance_reconstructedGaussianVar (by omega)]; norm_num; ring

/-- For every positive variance `v > 0` with `(v : ℝ) ≠ 8`, the exact variance `0.02 * v^2` at
`N = 100` differs from the prose expression `0.16 * v`. -/
theorem variance_reconstructedGaussianVar_100_ne_paper_claim {v : ℝ≥0}
    (hv_pos : 0 < v) (hv_ne : (v : ℝ) ≠ 8) :
    Var[reconstructedGaussianVar; Measure.pi fun _ : Fin 100 ↦ gaussianReal 0 v] ≠
      (0.16 : ℝ) * (v : ℝ) := by
  rw [variance_reconstructedGaussianVar_100]
  intro h; have hv_real_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr hv_pos
  apply hv_ne; nlinarith

/-- Concrete benchmark evaluation at the parameter values `v = 10⁻²` and `v = 1`, confirming
both `E[σ̂] = v` and `Var(σ̂) = 0.02 * v^2 ≠ 0.16 * v` at `N = 100`. -/
theorem reconstructedGaussianVar_100_benchmark_examples :
    let vPaper : ℝ≥0 := ⟨(10 : ℝ)⁻¹ ^ 2, by positivity⟩
    (∫ Z, reconstructedGaussianVar Z ∂(Measure.pi fun _ : Fin 100 ↦ gaussianReal 0 vPaper) =
        (vPaper : ℝ)) ∧
      Var[reconstructedGaussianVar; Measure.pi fun _ : Fin 100 ↦ gaussianReal 0 vPaper] ≠
        (0.16 : ℝ) * (vPaper : ℝ) ∧
      Var[reconstructedGaussianVar; Measure.pi fun _ : Fin 100 ↦ gaussianReal 0 1] ≠
        (0.16 : ℝ) * ((1 : ℝ≥0) : ℝ) := by
  intro vPaper
  have hvPaper_coe : (vPaper : ℝ) = (10 : ℝ)⁻¹ ^ 2 := rfl
  have hvPaper_pos : 0 < vPaper := NNReal.coe_pos.mp (by rw [hvPaper_coe]; positivity)
  have hvPaper_ne : (vPaper : ℝ) ≠ 8 := by rw [hvPaper_coe]; norm_num
  exact ⟨integral_reconstructedGaussianVar (by omega) vPaper,
    variance_reconstructedGaussianVar_100_ne_paper_claim hvPaper_pos hvPaper_ne,
    variance_reconstructedGaussianVar_100_ne_paper_claim one_pos (by norm_num)⟩

end Papers.arxiv_1005_4002
