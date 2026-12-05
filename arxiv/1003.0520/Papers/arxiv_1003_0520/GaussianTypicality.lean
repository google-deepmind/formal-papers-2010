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

import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import PaperLib.Probability.Concentration.GaussianLinearForm
import PaperLib.Probability.Concentration.SubGamma
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Gaussian Vector Concentration, Density Ratios, and Test-Channel Laws

This module establishes the finite-blocklength Gaussian vector concentration inequalities,
truncated second-moment tail bounds, shifted Gaussian density-ratio inequalities, and orthogonal
joint Gaussian test-channel laws used in the random-coding achievability proof of Section 3 of
Grover, Wagner, and Sahai (2010), formalized under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-1003.0520».iidGaussian_norm_sq_tail`: sub-gamma two-sided tail bound for `‖X‖^2`
  under `iidGaussian m v`.
- `Papers.«arxiv-1003.0520».iidGaussian_inner_tail`: sub-Gaussian tail bound for `|⟪w, X⟫|`
  under `iidGaussian m v`.
- `Papers.«arxiv-1003.0520».integrable_norm_sq_iidGaussian`,
  `Papers.«arxiv-1003.0520».iidGaussian_setIntegral_norm_sq_le`: integrability and Chernoff
  truncated second-moment bound for `∫_{E} ‖X‖^2` on rare events `E`.
- `Papers.«arxiv-1003.0520».shiftedIidGaussian`,
  `Papers.«arxiv-1003.0520».shiftedIidGaussian_def`,
  `Papers.«arxiv-1003.0520».isProbabilityMeasure_shiftedIidGaussian`,
  `Papers.«arxiv-1003.0520».iidGaussian_eq_shiftedIidGaussian_zero`,
  `Papers.«arxiv-1003.0520».map_add_iidGaussian`,
  `Papers.«arxiv-1003.0520».shiftedIidGaussian_lintegral_le`,
  `Papers.«arxiv-1003.0520».shiftedIidGaussian_real_le`: shifted i.i.d. Gaussian vector measures,
  translation identity, and Radon–Nikodym likelihood-ratio comparison bounds.
- `Papers.«arxiv-1003.0520».testChannel_YV_law`,
  `Papers.«arxiv-1003.0520».iidGaussian_map_smul`: independence and i.i.d. Gaussianity of
  orthogonal linear combinations of independent white Gaussian vectors.

## Source correspondence

In `InfoEmbeddingITTransFeb25.tex` (`arXiv:1003.0520v1`):
- Section 3.1 (line 337) and Section 3.2 (Eq. (28), lines 353–367): finite-blocklength
  concentration, typicality likelihood ratios, and joint Gaussian test-channel laws for
  Dirty-Paper Coding.
-/

public section

open MeasureTheory ProbabilityTheory Real Filter Set
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace Papers.arxiv_1003_0520

/-! ### Gaussian vector concentration, density ratios, and test-channel laws -/

section GaussianConcentrationAndDensity

private lemma iidGaussian_map_norm_sq (m : ℕ) (v : ℝ≥0) :
    (iidGaussian m v).map (fun x : EuclideanSpace ℝ (Fin m) ↦ ‖x‖ ^ 2) =
      (TauCeti.Probability.chiSquaredMeasure m).map ((v : ℝ) * ·) := by
  rw [iidGaussian_def, Measure.map_map (by fun_prop) (WithLp.measurable_toLp 2 _)]
  have hcomp : ((fun x : EuclideanSpace ℝ (Fin m) ↦ ‖x‖ ^ 2) ∘ WithLp.toLp 2) =
      fun y : Fin m → ℝ ↦ ∑ i : Fin m, y i ^ 2 := by
    ext y
    rw [Function.comp_apply, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs]
  rw [hcomp]
  simpa using TauCeti.Probability.map_sum_sq_pi_gaussianReal (ι := Fin m) v

/-- Two-sided sub-gamma concentration for the squared Euclidean norm of an `iidGaussian` vector. -/
theorem iidGaussian_norm_sq_tail (m : ℕ) {v δ : ℝ} (hv : 0 < v) (hδ : 0 < δ) :
    (iidGaussian m ⟨v, hv.le⟩).real
      {x : EuclideanSpace ℝ (Fin m) | (m : ℝ) * δ ≤ |‖x‖ ^ 2 - (m : ℝ) * v|} ≤
      2 * Real.exp (-(m : ℝ) * (δ ^ 2 / (4 * v * (v + δ)))) := by
  let v_nn : ℝ≥0 := ⟨v, hv.le⟩
  let _ : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure (m : ℝ)) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg m)
  let S_u : Set ℝ := {u : ℝ | (m : ℝ) * δ ≤ |u - (m : ℝ) * v|}
  have hSu_meas : MeasurableSet S_u :=
    measurableSet_le measurable_const
      (continuous_abs.comp (continuous_id.sub continuous_const)).measurable
  have hpre1 : {x : EuclideanSpace ℝ (Fin m) | (m : ℝ) * δ ≤ |‖x‖ ^ 2 - (m : ℝ) * v|} =
      (fun x ↦ ‖x‖ ^ 2) ⁻¹' S_u := rfl
  have hpre2 : ((v : ℝ) * ·) ⁻¹' S_u =
      {y : ℝ | (m : ℝ) * δ / v ≤ |y - (m : ℝ)|} := by
    ext y
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, S_u]
    have habs : |v * y - (m : ℝ) * v| = v * |y - (m : ℝ)| := by
      rw [show v * y - (m : ℝ) * v = v * (y - (m : ℝ)) by ring, abs_mul, abs_of_pos hv]
    rw [habs, div_le_iff₀' hv]
  rw [hpre1, Measure.real, ← Measure.map_apply (by fun_prop) hSu_meas,
    iidGaussian_map_norm_sq m v_nn, Measure.map_apply (by fun_prop) hSu_meas]
  change ((TauCeti.Probability.chiSquaredMeasure ↑m) (((v : ℝ) * ·) ⁻¹' S_u)).toReal ≤ _
  rw [hpre2]
  let m_nn : ℝ≥0 := ⟨m, Nat.cast_nonneg m⟩
  have hsg :=
    (hasTwoSidedSubGammaMGF_sub_chiSquaredMeasure m_nn).measureReal_abs_ge_le
      (t := (m : ℝ) * δ / v) (by positivity)
  refine hsg.trans_eq ?_
  congr 2
  have hm_coe : ((2 * m_nn : ℝ≥0) : ℝ) = 2 * (m : ℝ) := rfl
  rw [hm_coe]
  push_cast
  field_simp
  ring

/-- Two-sided sub-Gaussian concentration for the inner product `⟪w, X⟫` of an `iidGaussian`
vector `X` with a deterministic vector `w`. -/
theorem iidGaussian_inner_tail (m : ℕ) {v B δ : ℝ} (hv : 0 < v) (hB : 0 < B) (hδ : 0 < δ)
    (w : EuclideanSpace ℝ (Fin m)) (hw : ‖w‖ ^ 2 ≤ (m : ℝ) * B) :
    (iidGaussian m ⟨v, hv.le⟩).real
      {x : EuclideanSpace ℝ (Fin m) | (m : ℝ) * δ ≤ |⟪w, x⟫|} ≤
      2 * Real.exp (-(m : ℝ) * (δ ^ 2 / (2 * v * B))) := by
  rcases eq_or_ne m 0 with rfl | hm0
  · let _ : IsProbabilityMeasure (iidGaussian 0 ⟨v, hv.le⟩) :=
      instIsProbabilityMeasureIidGaussian 0 _
    calc (iidGaussian 0 ⟨v, hv.le⟩).real _ ≤ 1 := measureReal_le_one
      _ ≤ 2 * Real.exp _ := by simp
  · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
    let v_nn : ℝ≥0 := ⟨v, hv.le⟩
    let μ_pi : Measure (Fin m → ℝ) := Measure.pi (fun _ : Fin m ↦ gaussianReal 0 v_nn)
    have hV : 0 < (m : ℝ) * B * v := by positivity
    have hsum : ∑ k ∈ (Finset.univ : Finset (Fin m)), (w k) ^ 2 * (v_nn : ℝ) ≤
        (m : ℝ) * B * v := by
      have hwnorm : ‖w‖ ^ 2 = ∑ k : Fin m, (w k) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Real.norm_eq_abs, sq_abs]
      calc ∑ k : Fin m, (w k) ^ 2 * (v_nn : ℝ)
          = (∑ k : Fin m, (w k) ^ 2) * v := by rw [← Finset.sum_mul]; rfl
        _ = ‖w‖ ^ 2 * v := by rw [← hwnorm]
        _ ≤ ((m : ℝ) * B) * v := mul_le_mul_of_nonneg_right hw hv.le
    have hindep : iIndepFun (fun (k : Fin m) (y : Fin m → ℝ) ↦ y k) μ_pi :=
      iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id
    have hlaw : ∀ k : Fin m, HasLaw (fun y : Fin m → ℝ ↦ y k) (gaussianReal 0 v_nn) μ_pi :=
      fun k ↦ ⟨(measurable_pi_apply k).aemeasurable, (measurePreserving_eval _ k).map_eq⟩
    have hconc := ProbabilityTheory.measureReal_abs_sum_mul_ge_le_of_hasLaw_gaussianReal
      hindep hlaw (fun k ↦ w k) Finset.univ (mul_nonneg (Nat.cast_nonneg m) hδ.le) hV hsum
    let S_x : Set (EuclideanSpace ℝ (Fin m)) :=
      {x : EuclideanSpace ℝ (Fin m) | (m : ℝ) * δ ≤ |⟪w, x⟫|}
    have hSx_meas : MeasurableSet S_x :=
      measurableSet_le measurable_const
        (continuous_abs.comp (continuous_const.inner continuous_id)).measurable
    have hpre : WithLp.toLp 2 ⁻¹' S_x =
        {y : Fin m → ℝ | (m : ℝ) * δ ≤ |∑ k ∈ Finset.univ, w k * y k|} := by
      ext y
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, S_x, PiLp.inner_apply, RCLike.inner_apply,
        starRingEnd_apply, star_trivial]
      simp_rw [mul_comm]
    have hreal_eq : (iidGaussian m v_nn).real S_x =
        μ_pi.real {y : Fin m → ℝ | (m : ℝ) * δ ≤ |∑ k ∈ Finset.univ, w k * y k|} := by
      rw [iidGaussian_def, Measure.real,
        Measure.map_apply (WithLp.measurable_toLp 2 _) hSx_meas, hpre]
      rfl
    rw [hreal_eq]
    refine hconc.trans_eq ?_
    congr 2
    field_simp

/-- The squared Euclidean norm `‖X‖^2` is integrable under `iidGaussian m v`. -/
theorem integrable_norm_sq_iidGaussian (m : ℕ) (v : ℝ≥0) :
    Integrable (fun x : EuclideanSpace ℝ (Fin m) ↦ ‖x‖ ^ 2) (iidGaussian m v) := by
  rw [iidGaussian_def,
    integrable_map_measure (by fun_prop) (WithLp.measurable_toLp 2 _).aemeasurable]
  have hnorm : ((fun x : EuclideanSpace ℝ (Fin m) ↦ ‖x‖ ^ 2) ∘ WithLp.toLp 2) =
      fun y : Fin m → ℝ ↦ ∑ i : Fin m, y i ^ 2 := by
    ext y
    rw [Function.comp_apply, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs]
  rw [hnorm]
  exact integrable_finsetSum Finset.univ fun i _ ↦
    ((memLp_id_gaussianReal 2).comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin m ↦ gaussianReal 0 v) i)).integrable_sq

/-- Truncated second-moment bound `∫_{E} ‖X‖^2 ≤ m K P(E) + 4 σ^2 e^{-m}` for `iidGaussian`. -/
theorem iidGaussian_setIntegral_norm_sq_le (m : ℕ) {σ : ℝ} (hσ : 0 < σ)
    {E : Set (EuclideanSpace ℝ (Fin m))} (hE : MeasurableSet E) :
    ∫ x in E, ‖x‖ ^ 2 ∂(iidGaussian m ⟨σ ^ 2, sq_nonneg σ⟩) ≤
      (m : ℝ) * (4 * σ ^ 2 * (1 + Real.log 2)) *
        (iidGaussian m ⟨σ ^ 2, sq_nonneg σ⟩).real E +
        4 * σ ^ 2 * Real.exp (-(m : ℝ)) := by
  let v_nn : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  let μ := iidGaussian m v_nn
  let t : ℝ := (4 * σ ^ 2)⁻¹
  let K : ℝ := 4 * σ ^ 2 * (1 + Real.log 2)
  have ht_pos : 0 < t := by positivity
  have hv_coe : (v_nn : ℝ) = σ ^ 2 := rfl
  have hint_chi : Integrable (fun y : ℝ ↦ Real.exp ((1 / 4 : ℝ) * y))
      (TauCeti.Probability.chiSquaredMeasure m) := by
    rcases eq_or_ne m 0 with rfl | hm0
    · simp only [Nat.cast_zero, TauCeti.Probability.chiSquaredMeasure_zero]
      exact integrable_dirac (by simp)
    · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
      have hmem : (1 / 4 : ℝ) ∈ integrableExpSet id (TauCeti.Probability.chiSquaredMeasure m) := by
        rw [TauCeti.Probability.integrableExpSet_id_chiSquaredMeasure hm_pos]
        norm_num
      simpa [integrableExpSet] using hmem
  have hint_exp0 : Integrable (fun x : EuclideanSpace ℝ (Fin m) ↦ Real.exp (t * ‖x‖ ^ 2)) μ := by
    rw [← Function.comp_def (fun u : ℝ ↦ Real.exp (t * u)) (fun x ↦ ‖x‖ ^ 2),
      ← integrable_map_measure (by fun_prop) (by fun_prop), iidGaussian_map_norm_sq m v_nn,
      integrable_map_measure (by fun_prop) (by fun_prop)]
    refine hint_chi.congr (Eventually.of_forall fun y ↦ ?_)
    simp only [Function.comp_apply]
    congr 1
    rw [hv_coe]; dsimp [t]; field_simp
  have hint_exp : Integrable
      (fun x : EuclideanSpace ℝ (Fin m) ↦ Real.exp (t * (‖x‖ ^ 2 - (m : ℝ) * K))) μ := by
    have heq : (fun x : EuclideanSpace ℝ (Fin m) ↦ Real.exp (t * (‖x‖ ^ 2 - (m : ℝ) * K))) =
        fun x ↦ Real.exp (-(t * (m : ℝ) * K)) * Real.exp (t * ‖x‖ ^ 2) := by
      ext x; rw [← Real.exp_add]; congr 1; ring
    rw [heq]
    exact hint_exp0.const_mul _
  have hmgf_val : ∫ x : EuclideanSpace ℝ (Fin m), Real.exp (t * ‖x‖ ^ 2) ∂μ =
      (2 : ℝ) ^ ((m : ℝ) / 2) := by
    have hmap1 : ∫ y : ℝ, Real.exp (t * y) ∂(μ.map (fun x : EuclideanSpace ℝ (Fin m) ↦ ‖x‖ ^ 2)) =
        ∫ x : EuclideanSpace ℝ (Fin m), Real.exp (t * ‖x‖ ^ 2) ∂μ :=
      integral_map (by fun_prop) (by fun_prop)
    rw [← hmap1, iidGaussian_map_norm_sq m v_nn, integral_map (by fun_prop) (by fun_prop)]
    have heq : (fun y : ℝ ↦ Real.exp (t * ((v_nn : ℝ) * y))) =
        fun y : ℝ ↦ Real.exp ((1 / 4 : ℝ) * id y) := by
      ext y
      simp only [id_eq]
      congr 1
      rw [hv_coe]; dsimp [t]; field_simp
    rw [heq, ← mgf, TauCeti.Probability.mgf_id_chiSquaredMeasure (Nat.cast_nonneg m) (by norm_num)]
    have hbase : (1 : ℝ) - 2 * (1 / 4 : ℝ) = (2 : ℝ)⁻¹ := by norm_num
    rw [hbase, Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two, neg_neg]
  have hint_bound : ∫ x : EuclideanSpace ℝ (Fin m),
      Real.exp (t * (‖x‖ ^ 2 - (m : ℝ) * K)) ∂μ ≤ Real.exp (-(m : ℝ)) := by
    have heq : (fun x : EuclideanSpace ℝ (Fin m) ↦ Real.exp (t * (‖x‖ ^ 2 - (m : ℝ) * K))) =
        fun x ↦ Real.exp (-(t * (m : ℝ) * K)) * Real.exp (t * ‖x‖ ^ 2) := by
      ext x; rw [← Real.exp_add]; congr 1; ring
    rw [heq, integral_const_mul, hmgf_val]
    have hpow_le : (2 : ℝ) ^ ((m : ℝ) / 2) ≤ Real.exp ((m : ℝ) * Real.log 2) := by
      have h1 : (2 : ℝ) ^ ((m : ℝ) / 2) ≤ (2 : ℝ) ^ (m : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith [Nat.cast_nonneg (α := ℝ) m])
      refine h1.trans_eq ?_
      rw [Real.rpow_def_of_pos zero_lt_two, mul_comm]
    calc Real.exp (-(t * (m : ℝ) * K)) * (2 : ℝ) ^ ((m : ℝ) / 2)
        ≤ Real.exp (-(t * (m : ℝ) * K)) * Real.exp ((m : ℝ) * Real.log 2) :=
          mul_le_mul_of_nonneg_left hpow_le (Real.exp_nonneg _)
      _ = Real.exp (-(t * (m : ℝ) * K) + (m : ℝ) * Real.log 2) := (Real.exp_add _ _).symm
      _ = Real.exp (-(m : ℝ)) := by
          congr 1
          dsimp [t, K]
          field_simp
          ring
  have hpt : ∀ x : EuclideanSpace ℝ (Fin m),
      ‖x‖ ^ 2 ≤ (m : ℝ) * K + (4 * σ ^ 2) * Real.exp (t * (‖x‖ ^ 2 - (m : ℝ) * K)) := by
    intro x
    have h4 : 0 ≤ 4 * σ ^ 2 := by positivity
    have hexp := Real.add_one_le_exp (t * (‖x‖ ^ 2 - (m : ℝ) * K))
    have hmul := mul_le_mul_of_nonneg_left hexp h4
    have hcancel : (4 * σ ^ 2) * (t * (‖x‖ ^ 2 - (m : ℝ) * K) + 1) =
        ‖x‖ ^ 2 - (m : ℝ) * K + 4 * σ ^ 2 := by
      dsimp [t]
      field_simp
    rw [hcancel] at hmul
    linarith
  have hrhs_int : IntegrableOn
      (fun x : EuclideanSpace ℝ (Fin m) ↦
        (m : ℝ) * K + (4 * σ ^ 2) * Real.exp (t * (‖x‖ ^ 2 - (m : ℝ) * K))) E μ :=
    ((integrable_const ((m : ℝ) * K)).add (hint_exp.const_mul (4 * σ ^ 2))).integrableOn
  calc ∫ x in E, ‖x‖ ^ 2 ∂μ
      ≤ ∫ x in E, ((m : ℝ) * K + (4 * σ ^ 2) * Real.exp (t * (‖x‖ ^ 2 - (m : ℝ) * K))) ∂μ :=
        setIntegral_mono_on (integrable_norm_sq_iidGaussian m v_nn).integrableOn
          hrhs_int hE fun x _ ↦ hpt x
    _ = (∫ _ in E, (m : ℝ) * K ∂μ) +
          ∫ x in E, (4 * σ ^ 2) * Real.exp (t * (‖x‖ ^ 2 - (m : ℝ) * K)) ∂μ :=
        integral_add (integrableOn_const (C := (m : ℝ) * K) (hs := measure_ne_top μ E))
          (hint_exp.const_mul (4 * σ ^ 2)).integrableOn
    _ ≤ (m : ℝ) * K * μ.real E +
          ∫ x, (4 * σ ^ 2) * Real.exp (t * (‖x‖ ^ 2 - (m : ℝ) * K)) ∂μ := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]
        exact add_le_add_right (setIntegral_le_integral (hint_exp.const_mul (4 * σ ^ 2))
          (Eventually.of_forall fun _ ↦ by positivity)) _
    _ = (m : ℝ) * K * μ.real E + (4 * σ ^ 2) * ∫ x, Real.exp (t * (‖x‖ ^ 2 - (m : ℝ) * K)) ∂μ := by
        rw [integral_const_mul]
    _ ≤ (m : ℝ) * K * μ.real E + 4 * σ ^ 2 * Real.exp (-(m : ℝ)) :=
        add_le_add_right (mul_le_mul_of_nonneg_left hint_bound (by positivity)) _

/-- Shifted i.i.d. isotropic Gaussian vector law `N(mean, v I_m)` on `EuclideanSpace ℝ (Fin m)`. -/
@[expose] noncomputable def shiftedIidGaussian (m : ℕ) (mean : EuclideanSpace ℝ (Fin m))
    (v : ℝ≥0) : Measure (EuclideanSpace ℝ (Fin m)) :=
  (Measure.pi fun i : Fin m ↦ gaussianReal (mean i) v).map (WithLp.toLp 2)

/-- Definitional unfolding of `shiftedIidGaussian`. -/
theorem shiftedIidGaussian_def (m : ℕ) (mean : EuclideanSpace ℝ (Fin m)) (v : ℝ≥0) :
    shiftedIidGaussian m mean v =
      (Measure.pi fun i : Fin m ↦ gaussianReal (mean i) v).map (WithLp.toLp 2) := rfl

/-- `shiftedIidGaussian m mean v` is a probability measure. -/
theorem isProbabilityMeasure_shiftedIidGaussian (m : ℕ) (mean : EuclideanSpace ℝ (Fin m))
    (v : ℝ≥0) : IsProbabilityMeasure (shiftedIidGaussian m mean v) :=
  ⟨by rw [shiftedIidGaussian_def, Measure.map_apply (WithLp.measurable_toLp 2 _) .univ,
    Set.preimage_univ, measure_univ]⟩

/-- The centered `iidGaussian m v` coincides with `shiftedIidGaussian m 0 v`. -/
theorem iidGaussian_eq_shiftedIidGaussian_zero (m : ℕ) (v : ℝ≥0) :
    iidGaussian m v = shiftedIidGaussian m 0 v := by
  rw [iidGaussian_def, shiftedIidGaussian_def]
  rfl

/-- Translating an `iidGaussian m v` vector by `mean` yields `shiftedIidGaussian m mean v`. -/
theorem map_add_iidGaussian (m : ℕ) (mean : EuclideanSpace ℝ (Fin m)) (v : ℝ≥0) :
    (iidGaussian m v).map (fun u ↦ u + mean) = shiftedIidGaussian m mean v := by
  rw [iidGaussian_def, shiftedIidGaussian,
    Measure.map_map (by fun_prop) (WithLp.measurable_toLp 2 _)]
  have hcomp : ((fun u : EuclideanSpace ℝ (Fin m) ↦ u + mean) ∘ WithLp.toLp 2) =
      WithLp.toLp 2 ∘ (fun y : Fin m → ℝ ↦ fun i ↦ y i + mean i) := by
    ext y i; rfl
  rw [hcomp, ← Measure.map_map (WithLp.measurable_toLp 2 _) (by fun_prop)]
  congr 1
  have hsf : ∀ _ : Fin m, SigmaFinite ((gaussianReal 0 v).map (fun x : ℝ ↦ x)) :=
    fun _ ↦ inferInstance
  have hpi := Measure.pi_map_pi (μ := fun _ : Fin m ↦ gaussianReal 0 v)
    (f := fun (i : Fin m) (x : ℝ) ↦ x + mean i) (fun _ ↦ by fun_prop)
  rw [hpi]
  congr 1
  funext i
  rw [gaussianReal_map_add_const, zero_add]

/-- Pointwise density-ratio bound on Lebesgue integrals between two shifted `iidGaussian` laws. -/
theorem shiftedIidGaussian_lintegral_le (m : ℕ) (mean₁ mean₂ : EuclideanSpace ℝ (Fin m))
    {v₁ v₂ : ℝ≥0} (hv₁ : 0 < (v₁ : ℝ)) (hv₂ : 0 < (v₂ : ℝ))
    {A : Set (EuclideanSpace ℝ (Fin m))} (hA : MeasurableSet A)
    {B : ℝ}
    (hB : ∀ w ∈ A, -‖w - mean₁‖ ^ 2 / (2 * (v₁ : ℝ)) + ‖w - mean₂‖ ^ 2 / (2 * (v₂ : ℝ)) ≤ B)
    {g : EuclideanSpace ℝ (Fin m) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ w in A, g w ∂(shiftedIidGaussian m mean₁ v₁) ≤
      ENNReal.ofReal (((v₂ : ℝ) / (v₁ : ℝ)) ^ ((m : ℝ) / 2) * Real.exp B) *
        ∫⁻ w in A, g w ∂(shiftedIidGaussian m mean₂ v₂) := by
  have hv₁_ne : v₁ ≠ 0 := Subtype.coe_ne_coe.mp hv₁.ne'
  have hv₂_ne : v₂ ≠ 0 := Subtype.coe_ne_coe.mp hv₂.ne'
  have hpi_eq : ∀ (mean : EuclideanSpace ℝ (Fin m)) {v : ℝ≥0}, v ≠ 0 →
      (Measure.pi fun i : Fin m ↦ gaussianReal (mean i) v) =
        (Measure.pi fun _ : Fin m ↦ (volume : Measure ℝ)).withDensity
          (fun y ↦ ∏ i : Fin m, gaussianPDF (mean i) v (y i)) := by
    intro mean v hv
    have hwith : ∀ i : Fin m,
        gaussianReal (mean i) v = (volume : Measure ℝ).withDensity (gaussianPDF (mean i) v) :=
      fun i ↦ gaussianReal_of_var_ne_zero (mean i) hv
    have hsf : ∀ i : Fin m,
        SigmaFinite ((volume : Measure ℝ).withDensity (gaussianPDF (mean i) v)) :=
      fun i ↦ by rw [← hwith i]; infer_instance
    simp_rw [hwith]
    exact TauCeti.pi_withDensity (fun _ ↦ volume) (fun i ↦ measurable_gaussianPDF (mean i) v)
  have hlint_rew : ∀ (mean : EuclideanSpace ℝ (Fin m)) {v : ℝ≥0}, v ≠ 0 →
      (∫⁻ w in A, g w ∂(shiftedIidGaussian m mean v)) =
        ∫⁻ y : Fin m → ℝ,
          (∏ i : Fin m, gaussianPDF (mean i) v (y i)) * A.indicator g (WithLp.toLp 2 y)
          ∂(Measure.pi fun _ : Fin m ↦ (volume : Measure ℝ)) := by
    intro mean v hv
    rw [← lintegral_indicator hA, shiftedIidGaussian,
      lintegral_map (hg.indicator hA) (WithLp.measurable_toLp 2 _), hpi_eq mean hv]
    have hmeas_prod : Measurable (fun y : Fin m → ℝ ↦ ∏ i : Fin m, gaussianPDF (mean i) v (y i)) :=
      Finset.measurable_prod _ fun i _ ↦
        (measurable_gaussianPDF (mean i) v).comp (measurable_pi_apply i)
    have hmeas_ind : Measurable (fun y : Fin m → ℝ ↦ A.indicator g (WithLp.toLp 2 y)) :=
      (hg.indicator hA).comp (WithLp.measurable_toLp 2 _)
    exact lintegral_withDensity_eq_lintegral_mul _ hmeas_prod hmeas_ind
  rw [hlint_rew mean₁ hv₁_ne, hlint_rew mean₂ hv₂_ne, ← lintegral_const_mul']
  · refine lintegral_mono fun y ↦ ?_
    let w : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 y
    by_cases hwA : w ∈ A
    · have hind : A.indicator g w = g w := Set.indicator_of_mem hwA g
      change (∏ i, gaussianPDF (mean₁ i) v₁ (w i)) * A.indicator g w ≤
        ENNReal.ofReal (((v₂ : ℝ) / (v₁ : ℝ)) ^ ((m : ℝ) / 2) * Real.exp B) *
          ((∏ i, gaussianPDF (mean₂ i) v₂ (w i)) * A.indicator g w)
      rw [hind, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ bot_le
      have hprod_ofReal : ∀ (mean : EuclideanSpace ℝ (Fin m)) (v : ℝ≥0),
          (∏ i : Fin m, gaussianPDF (mean i) v (w i)) =
            ENNReal.ofReal (∏ i : Fin m, gaussianPDFReal (mean i) v (w i)) := by
        intro mean v
        simp_rw [gaussianPDF_def]
        exact (ENNReal.ofReal_prod_of_nonneg fun i _ ↦ gaussianPDFReal_nonneg (mean i) v (w i)).symm
      rw [hprod_ofReal mean₁ v₁, hprod_ofReal mean₂ v₂, ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hprod_val : ∀ (mean : EuclideanSpace ℝ (Fin m)) {v : ℝ≥0}, 0 < (v : ℝ) →
          (∏ i : Fin m, gaussianPDFReal (mean i) v (w i)) =
            (Real.sqrt (2 * π * (v : ℝ)))⁻¹ ^ m * Real.exp (-‖w - mean‖ ^ 2 / (2 * (v : ℝ))) := by
        intro mean v hv
        have hcoord : ∀ i : Fin m,
            gaussianPDFReal (mean i) v (w i) =
              (Real.sqrt (2 * π * (v : ℝ)))⁻¹ * Real.exp (-(w i - mean i) ^ 2 / (2 * (v : ℝ))) := by
          intro i; rw [gaussianPDFReal_def]
        simp_rw [hcoord, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin, ← Real.exp_sum]
        congr 2
        have hnorm : ‖w - mean‖ ^ 2 = ∑ i : Fin m, (w i - mean i) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Real.norm_eq_abs, sq_abs]; rfl
        rw [hnorm, neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hprod_val mean₁ hv₁, hprod_val mean₂ hv₂]
      have hconst_eq :
          (Real.sqrt (2 * π * (v₁ : ℝ)))⁻¹ ^ m =
            ((v₂ : ℝ) / (v₁ : ℝ)) ^ ((m : ℝ) / 2) * (Real.sqrt (2 * π * (v₂ : ℝ)))⁻¹ ^ m := by
        have hsqrt_ratio :
            (Real.sqrt (2 * π * (v₁ : ℝ)))⁻¹ =
              ((v₂ : ℝ) / (v₁ : ℝ)) ^ (1 / 2 : ℝ) * (Real.sqrt (2 * π * (v₂ : ℝ)))⁻¹ := by
          rw [← Real.sqrt_eq_rpow, Real.sqrt_div hv₂.le,
            Real.sqrt_mul (by positivity) (v₂ : ℝ), Real.sqrt_mul (by positivity) (v₁ : ℝ)]
          have hs1 : 0 < Real.sqrt (2 * π) := Real.sqrt_pos.mpr (by positivity)
          have hs2 : 0 < Real.sqrt (v₁ : ℝ) := Real.sqrt_pos.mpr hv₁
          have hs3 : 0 < Real.sqrt (v₂ : ℝ) := Real.sqrt_pos.mpr hv₂
          field_simp [hs1.ne', hs2.ne', hs3.ne']
        rw [hsqrt_ratio, mul_pow, ← Real.rpow_natCast (((v₂ : ℝ) / (v₁ : ℝ)) ^ (1 / 2 : ℝ)) m,
          ← Real.rpow_mul (by positivity)]
        congr 2; ring
      have hexp_le :
          Real.exp (-‖w - mean₁‖ ^ 2 / (2 * (v₁ : ℝ))) ≤
            Real.exp B * Real.exp (-‖w - mean₂‖ ^ 2 / (2 * (v₂ : ℝ))) := by
        rw [← Real.exp_add]
        have hb := hB w hwA
        simp only [neg_div] at hb ⊢
        exact Real.exp_le_exp.mpr (by linarith)
      calc (Real.sqrt (2 * π * (v₁ : ℝ)))⁻¹ ^ m * Real.exp (-‖w - mean₁‖ ^ 2 / (2 * (v₁ : ℝ)))
          = (((v₂ : ℝ) / (v₁ : ℝ)) ^ ((m : ℝ) / 2) * (Real.sqrt (2 * π * (v₂ : ℝ)))⁻¹ ^ m) *
              Real.exp (-‖w - mean₁‖ ^ 2 / (2 * (v₁ : ℝ))) := by rw [hconst_eq]
        _ ≤ (((v₂ : ℝ) / (v₁ : ℝ)) ^ ((m : ℝ) / 2) * (Real.sqrt (2 * π * (v₂ : ℝ)))⁻¹ ^ m) *
              (Real.exp B * Real.exp (-‖w - mean₂‖ ^ 2 / (2 * (v₂ : ℝ)))) :=
            mul_le_mul_of_nonneg_left hexp_le (by positivity)
        _ = ((v₂ : ℝ) / (v₁ : ℝ)) ^ ((m : ℝ) / 2) * Real.exp B *
              ((Real.sqrt (2 * π * (v₂ : ℝ)))⁻¹ ^ m *
                Real.exp (-‖w - mean₂‖ ^ 2 / (2 * (v₂ : ℝ)))) := by
            ring
    · have hind : A.indicator g w = 0 := Set.indicator_of_notMem hwA g
      change (∏ i, gaussianPDF (mean₁ i) v₁ (w i)) * A.indicator g w ≤
        ENNReal.ofReal (((v₂ : ℝ) / (v₁ : ℝ)) ^ ((m : ℝ) / 2) * Real.exp B) *
          ((∏ i, gaussianPDF (mean₂ i) v₂ (w i)) * A.indicator g w)
      simp [hind]
  · exact ENNReal.ofReal_ne_top

/-- Event probability comparison between two shifted `iidGaussian` laws under a uniform
exponent bound on the event `A`. -/
theorem shiftedIidGaussian_real_le (m : ℕ) (mean₁ mean₂ : EuclideanSpace ℝ (Fin m))
    {v₁ v₂ : ℝ≥0} (hv₁ : 0 < (v₁ : ℝ)) (hv₂ : 0 < (v₂ : ℝ))
    {A : Set (EuclideanSpace ℝ (Fin m))} (hA : MeasurableSet A)
    {B : ℝ}
    (hB : ∀ w ∈ A, -‖w - mean₁‖ ^ 2 / (2 * (v₁ : ℝ)) + ‖w - mean₂‖ ^ 2 / (2 * (v₂ : ℝ)) ≤ B) :
    (shiftedIidGaussian m mean₁ v₁).real A ≤
      ((v₂ : ℝ) / (v₁ : ℝ)) ^ ((m : ℝ) / 2) * Real.exp B *
        (shiftedIidGaussian m mean₂ v₂).real A := by
  let _ : IsProbabilityMeasure (shiftedIidGaussian m mean₁ v₁) :=
    isProbabilityMeasure_shiftedIidGaussian m mean₁ v₁
  let _ : IsProbabilityMeasure (shiftedIidGaussian m mean₂ v₂) :=
    isProbabilityMeasure_shiftedIidGaussian m mean₂ v₂
  have h1 := shiftedIidGaussian_lintegral_le m mean₁ mean₂ hv₁ hv₂ hA hB
    (g := fun _ ↦ 1) measurable_const
  simp only [setLIntegral_const, one_mul] at h1
  have htoReal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) h1
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at htoReal

/-- Orthogonal linear combinations of three independent i.i.d. white Gaussian vectors have
independent i.i.d. white Gaussian laws. -/
theorem testChannel_YV_law (m : ℕ) (v_S v_U : ℝ≥0) (a_Y b_Y a_V b_V c_V : ℝ)
    (horth : a_Y * a_V * (v_S : ℝ) + b_Y * b_V * (v_U : ℝ) + 1 * c_V * 1 = 0) :
    (((iidGaussian m v_S).prod (iidGaussian m v_U)).prod (iidGaussian m 1)).map
      (fun ω : (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) ×
          EuclideanSpace ℝ (Fin m) ↦
        (a_Y • ω.1.1 + b_Y • ω.1.2 + ω.2, a_V • ω.1.1 + b_V • ω.1.2 + c_V • ω.2)) =
      (iidGaussian m ⟨a_Y ^ 2 * v_S + b_Y ^ 2 * v_U + 1, by positivity⟩).prod
        (iidGaussian m ⟨a_V ^ 2 * v_S + b_V ^ 2 * v_U + c_V ^ 2, by positivity⟩) := by
  let v_Y : ℝ≥0 := ⟨a_Y ^ 2 * v_S + b_Y ^ 2 * v_U + 1, by positivity⟩
  let v_V : ℝ≥0 := ⟨a_V ^ 2 * v_S + b_V ^ 2 * v_U + c_V ^ 2, by positivity⟩
  let P₁ : Measure ((ℝ × ℝ) × ℝ) :=
    ((gaussianReal 0 v_S).prod (gaussianReal 0 v_U)).prod (gaussianReal 0 1)
  have : IsProbabilityMeasure P₁ := inferInstance
  let s₁ : (ℝ × ℝ) × ℝ → ℝ := fun q ↦ q.1.1
  let u₁ : (ℝ × ℝ) × ℝ → ℝ := fun q ↦ q.1.2
  let z₁ : (ℝ × ℝ) × ℝ → ℝ := fun q ↦ q.2
  have hs₁_law : HasLaw s₁ (gaussianReal 0 v_S) P₁ := by
    refine ⟨by fun_prop, ?_⟩
    change P₁.map (Prod.fst ∘ Prod.fst) = gaussianReal 0 v_S
    rw [← Measure.map_map measurable_fst measurable_fst]
    simp [P₁]
  have hu₁_law : HasLaw u₁ (gaussianReal 0 v_U) P₁ := by
    refine ⟨by fun_prop, ?_⟩
    change P₁.map (Prod.snd ∘ Prod.fst) = gaussianReal 0 v_U
    rw [← Measure.map_map measurable_snd measurable_fst]
    simp [P₁]
  have hz₁_law : HasLaw z₁ (gaussianReal 0 1) P₁ :=
    ⟨by fun_prop, by dsimp [z₁, P₁]; simp⟩
  have hindep_12 : IndepFun (fun q : (ℝ × ℝ) × ℝ ↦ (s₁ q, u₁ q)) z₁ P₁ := by
    rw [indepFun_iff_map_prod_eq_prod_map_map (by fun_prop) (by fun_prop)]
    have hfst : P₁.map (fun q : (ℝ × ℝ) × ℝ ↦ (s₁ q, u₁ q)) =
        (gaussianReal 0 v_S).prod (gaussianReal 0 v_U) := by
      change P₁.map Prod.fst = _; simp [P₁]
    rw [hfst, hz₁_law.map_eq]; exact Measure.map_id
  have hindep_su : IndepFun s₁ u₁ P₁ := by
    rw [indepFun_iff_map_prod_eq_prod_map_map (by fun_prop) (by fun_prop)]
    have hfst : P₁.map (fun q : (ℝ × ℝ) × ℝ ↦ (s₁ q, u₁ q)) =
        (gaussianReal 0 v_S).prod (gaussianReal 0 v_U) := by
      change P₁.map Prod.fst = _; simp [P₁]
    rw [hfst, hs₁_law.map_eq, hu₁_law.map_eq]
  have hindep_sz : IndepFun s₁ z₁ P₁ := hindep_12.comp measurable_fst measurable_id
  have hindep_uz : IndepFun u₁ z₁ P₁ := hindep_12.comp measurable_snd measurable_id
  have hG_all : HasGaussianLaw (fun q : (ℝ × ℝ) × ℝ ↦ ((s₁ q, u₁ q), z₁ q)) P₁ :=
    hindep_12.hasGaussianLaw
      (hindep_su.hasGaussianLaw hs₁_law.hasGaussianLaw hu₁_law.hasGaussianLaw)
      hz₁_law.hasGaussianLaw
  let pS : ((ℝ × ℝ) × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)
  let pU : ((ℝ × ℝ) × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)
  let pZ : ((ℝ × ℝ) × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ
  let L_Y : ((ℝ × ℝ) × ℝ) →L[ℝ] ℝ := a_Y • pS + b_Y • pU + pZ
  let L_V : ((ℝ × ℝ) × ℝ) →L[ℝ] ℝ := a_V • pS + b_V • pU + c_V • pZ
  have hLY_eq : (L_Y : (ℝ × ℝ) × ℝ → ℝ) = fun q ↦ a_Y * s₁ q + b_Y * u₁ q + z₁ q := by
    ext q; simp [L_Y, pS, pU, pZ, s₁, u₁, z₁]
  have hLV_eq : (L_V : (ℝ × ℝ) × ℝ → ℝ) = fun q ↦ a_V * s₁ q + b_V * u₁ q + c_V * z₁ q := by
    ext q; simp [L_V, pS, pU, pZ, s₁, u₁, z₁]
  have hG_Y : HasGaussianLaw L_Y P₁ := by simpa using hG_all.map_fun L_Y
  have hG_V : HasGaussianLaw L_V P₁ := by simpa using hG_all.map_fun L_V
  have hG_YV : HasGaussianLaw (fun q ↦ (L_Y q, L_V q)) P₁ := by
    simpa using hG_all.map_fun (L_Y.prod L_V)
  have hs_l2 : MemLp s₁ 2 P₁ := hs₁_law.hasGaussianLaw.memLp_two
  have hu_l2 : MemLp u₁ 2 P₁ := hu₁_law.hasGaussianLaw.memLp_two
  have hz_l2 : MemLp z₁ 2 P₁ := hz₁_law.hasGaussianLaw.memLp_two
  have hcov_addL : ∀ (f g h : (ℝ × ℝ) × ℝ → ℝ),
      MemLp f 2 P₁ → MemLp g 2 P₁ → MemLp h 2 P₁ →
      cov[fun q ↦ f q + g q, h; P₁] = cov[f, h; P₁] + cov[g, h; P₁] :=
    fun _ _ _ hf hg hh ↦ covariance_add_left hf hg hh
  have hcov_addR : ∀ (f g h : (ℝ × ℝ) × ℝ → ℝ),
      MemLp f 2 P₁ → MemLp g 2 P₁ → MemLp h 2 P₁ →
      cov[f, fun q ↦ g q + h q; P₁] = cov[f, g; P₁] + cov[f, h; P₁] :=
    fun _ _ _ hf hg hh ↦ covariance_add_right hf hg hh
  have hcov_lin : ∀ (α₁ β₁ γ₁ α₂ β₂ γ₂ : ℝ),
      cov[fun q ↦ α₁ * s₁ q + β₁ * u₁ q + γ₁ * z₁ q,
          fun q ↦ α₂ * s₁ q + β₂ * u₁ q + γ₂ * z₁ q; P₁] =
        α₁ * α₂ * (v_S : ℝ) + β₁ * β₂ * (v_U : ℝ) + γ₁ * γ₂ * 1 := by
    intro α₁ β₁ γ₁ α₂ β₂ γ₂
    have h1 : MemLp (fun q ↦ α₁ * s₁ q + β₁ * u₁ q) 2 P₁ :=
      (hs_l2.const_mul α₁).add (hu_l2.const_mul β₁)
    have h2 : MemLp (fun q ↦ α₂ * s₁ q + β₂ * u₁ q) 2 P₁ :=
      (hs_l2.const_mul α₂).add (hu_l2.const_mul β₂)
    rw [hcov_addL (fun q ↦ α₁ * s₁ q + β₁ * u₁ q) (fun q ↦ γ₁ * z₁ q)
        (fun q ↦ α₂ * s₁ q + β₂ * u₁ q + γ₂ * z₁ q) h1 (hz_l2.const_mul γ₁)
        (h2.add (hz_l2.const_mul γ₂)),
      hcov_addR (fun q ↦ α₁ * s₁ q + β₁ * u₁ q) (fun q ↦ α₂ * s₁ q + β₂ * u₁ q)
        (fun q ↦ γ₂ * z₁ q) h1 h2 (hz_l2.const_mul γ₂),
      hcov_addR (fun q ↦ γ₁ * z₁ q) (fun q ↦ α₂ * s₁ q + β₂ * u₁ q)
        (fun q ↦ γ₂ * z₁ q) (hz_l2.const_mul γ₁) h2 (hz_l2.const_mul γ₂),
      hcov_addL (fun q ↦ α₁ * s₁ q) (fun q ↦ β₁ * u₁ q) (fun q ↦ α₂ * s₁ q + β₂ * u₁ q)
        (hs_l2.const_mul α₁) (hu_l2.const_mul β₁) h2,
      hcov_addR (fun q ↦ α₁ * s₁ q) (fun q ↦ α₂ * s₁ q) (fun q ↦ β₂ * u₁ q)
        (hs_l2.const_mul α₁) (hs_l2.const_mul α₂) (hu_l2.const_mul β₂),
      hcov_addR (fun q ↦ β₁ * u₁ q) (fun q ↦ α₂ * s₁ q) (fun q ↦ β₂ * u₁ q)
        (hu_l2.const_mul β₁) (hs_l2.const_mul α₂) (hu_l2.const_mul β₂),
      hcov_addL (fun q ↦ α₁ * s₁ q) (fun q ↦ β₁ * u₁ q) (fun q ↦ γ₂ * z₁ q)
        (hs_l2.const_mul α₁) (hu_l2.const_mul β₁) (hz_l2.const_mul γ₂),
      hcov_addR (fun q ↦ γ₁ * z₁ q) (fun q ↦ α₂ * s₁ q) (fun q ↦ β₂ * u₁ q)
        (hz_l2.const_mul γ₁) (hs_l2.const_mul α₂) (hu_l2.const_mul β₂)]
    simp only [covariance_const_mul_left, covariance_const_mul_right,
      hindep_su.covariance_eq_zero hs_l2 hu_l2, hindep_su.symm.covariance_eq_zero hu_l2 hs_l2,
      hindep_sz.covariance_eq_zero hs_l2 hz_l2, hindep_sz.symm.covariance_eq_zero hz_l2 hs_l2,
      hindep_uz.covariance_eq_zero hu_l2 hz_l2, hindep_uz.symm.covariance_eq_zero hz_l2 hu_l2,
      mul_zero, add_zero, zero_add]
    rw [covariance_self hs₁_law.aemeasurable, covariance_self hu₁_law.aemeasurable,
      covariance_self hz₁_law.aemeasurable, hs₁_law.variance_eq, hu₁_law.variance_eq,
      hz₁_law.variance_eq]
    simp only [variance_id_gaussianReal, NNReal.coe_one]
    ring
  have hint_add : ∀ (f g : (ℝ × ℝ) × ℝ → ℝ),
      Integrable f P₁ → Integrable g P₁ → P₁[fun q ↦ f q + g q] = P₁[f] + P₁[g] :=
    fun _ _ hf hg ↦ integral_add hf hg
  have hmean_lin : ∀ (α β γ : ℝ), P₁[fun q ↦ α * s₁ q + β * u₁ q + γ * z₁ q] = 0 := by
    intro α β γ
    rw [hint_add (fun q ↦ α * s₁ q + β * u₁ q) (fun q ↦ γ * z₁ q)
        ((hs₁_law.hasGaussianLaw.integrable.const_mul α).add
          (hu₁_law.hasGaussianLaw.integrable.const_mul β))
        (hz₁_law.hasGaussianLaw.integrable.const_mul γ),
      hint_add (fun q ↦ α * s₁ q) (fun q ↦ β * u₁ q)
        (hs₁_law.hasGaussianLaw.integrable.const_mul α)
        (hu₁_law.hasGaussianLaw.integrable.const_mul β),
      integral_const_mul, integral_const_mul, integral_const_mul,
      hs₁_law.integral_eq, hu₁_law.integral_eq, hz₁_law.integral_eq]
    simp
  have hY_law1 : P₁.map L_Y = gaussianReal 0 v_Y := by
    rw [hG_Y.map_eq_gaussianReal, hLY_eq]
    have hm := hmean_lin a_Y b_Y 1; simp only [one_mul] at hm
    have hv := hcov_lin a_Y b_Y 1 a_Y b_Y 1; simp only [one_mul] at hv
    have hnn : 0 ≤ a_Y * a_Y * (v_S : ℝ) + b_Y * b_Y * (v_U : ℝ) + 1 :=
      add_nonneg (add_nonneg (mul_nonneg (mul_self_nonneg a_Y) v_S.2)
        (mul_nonneg (mul_self_nonneg b_Y) v_U.2)) zero_le_one
    have hvY_coe : (v_Y : ℝ) = a_Y ^ 2 * (v_S : ℝ) + b_Y ^ 2 * (v_U : ℝ) + 1 := rfl
    rw [hm, ← covariance_self (by fun_prop), hv]
    congr 1; ext
    rw [Real.coe_toNNReal _ hnn, hvY_coe]
    ring
  have hV_law1 : P₁.map L_V = gaussianReal 0 v_V := by
    rw [hG_V.map_eq_gaussianReal, hLV_eq, hmean_lin, ← covariance_self (by fun_prop), hcov_lin]
    have hnn : 0 ≤ a_V * a_V * (v_S : ℝ) + b_V * b_V * (v_U : ℝ) + c_V * c_V * 1 :=
      add_nonneg (add_nonneg (mul_nonneg (mul_self_nonneg a_V) v_S.2)
        (mul_nonneg (mul_self_nonneg b_V) v_U.2)) (mul_nonneg (mul_self_nonneg c_V) zero_le_one)
    have hvV_coe : (v_V : ℝ) = a_V ^ 2 * (v_S : ℝ) + b_V ^ 2 * (v_U : ℝ) + c_V ^ 2 := rfl
    congr 1; ext
    rw [Real.coe_toNNReal _ hnn, hvV_coe]
    ring
  have hindep_YV1 : IndepFun L_Y L_V P₁ := by
    refine hG_YV.indepFun_of_covariance_eq_zero ?_
    rw [hLY_eq, hLV_eq]
    simpa [one_mul] using (hcov_lin a_Y b_Y 1 a_V b_V c_V).trans horth
  have hYV_law1 : P₁.map (fun q ↦ (L_Y q, L_V q)) =
      (gaussianReal 0 v_Y).prod (gaussianReal 0 v_V) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map (by fun_prop) (by fun_prop)).mp hindep_YV1,
      hY_law1, hV_law1]
  let P_m : Measure (Fin m → (ℝ × ℝ) × ℝ) := Measure.pi (fun _ : Fin m ↦ P₁)
  let toE := MeasurableEquiv.toLp 2 (Fin m → ℝ)
  let e₁ := MeasurableEquiv.arrowProdEquivProdArrow (ℝ × ℝ) ℝ (Fin m)
  let e₂ := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin m)
  let ePhi := e₁.trans ((e₂.trans (toE.prodCongr toE)).prodCongr toE)
  let ePsi := e₂.trans (toE.prodCongr toE)
  have hmpE : ∀ v : ℝ≥0, MeasurePreserving toE (Measure.pi fun _ : Fin m ↦ gaussianReal 0 v)
      (iidGaussian m v) := fun v ↦ ⟨toE.measurable, rfl⟩
  have hPm_phi : P_m.map ePhi =
      ((iidGaussian m v_S).prod (iidGaussian m v_U)).prod (iidGaussian m 1) := by
    have hmp1 := measurePreserving_arrowProdEquivProdArrow (ℝ × ℝ) ℝ (Fin m)
      (fun _ ↦ (gaussianReal 0 v_S).prod (gaussianReal 0 v_U)) (fun _ ↦ gaussianReal 0 1)
    have hmp2 := measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin m)
      (fun _ ↦ gaussianReal 0 v_S) (fun _ ↦ gaussianReal 0 v_U)
    exact (hmp1.trans ((hmp2.trans ((hmpE v_S).prod (hmpE v_U))).prod (hmpE 1))).map_eq
  have hPm_psi : P_m.map (ePsi ∘ (fun ω : Fin m → (ℝ × ℝ) × ℝ ↦ fun i ↦ (L_Y (ω i), L_V (ω i)))) =
      (iidGaussian m v_Y).prod (iidGaussian m v_V) := by
    rw [← Measure.map_map ePsi.measurable (by fun_prop)]
    have hsf : ∀ _ : Fin m, SigmaFinite (P₁.map (fun q ↦ (L_Y q, L_V q))) := fun _ ↦ by
      rw [hYV_law1]; infer_instance
    have hpi := Measure.pi_map_pi (μ := fun _ : Fin m ↦ P₁)
      (f := fun _ q ↦ (L_Y q, L_V q)) (fun _ ↦ by fun_prop)
    simp_rw [hYV_law1] at hpi
    rw [hpi]
    have hmp1 := measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin m)
      (fun _ ↦ gaussianReal 0 v_Y) (fun _ ↦ gaussianReal 0 v_V)
    exact (hmp1.trans ((hmpE v_Y).prod (hmpE v_V))).map_eq
  have hcomp_eq : (fun ω : (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) ×
        EuclideanSpace ℝ (Fin m) ↦
      (a_Y • ω.1.1 + b_Y • ω.1.2 + ω.2, a_V • ω.1.1 + b_V • ω.1.2 + c_V • ω.2)) ∘ ePhi =
      ePsi ∘ (fun ω : Fin m → (ℝ × ℝ) × ℝ ↦ fun i ↦ (L_Y (ω i), L_V (ω i))) := by
    ext ω i <;> rfl
  rw [← hPm_phi, Measure.map_map (by fun_prop) ePhi.measurable, hcomp_eq, hPm_psi]


/-- Scalar multiplication of an `iidGaussian m v` vector by `a : ℝ` has law
`iidGaussian m ⟨a ^ 2 * v, _⟩`. -/
theorem iidGaussian_map_smul (m : ℕ) (v : ℝ≥0) (a : ℝ) :
    (iidGaussian m v).map (fun x : EuclideanSpace ℝ (Fin m) ↦ a • x) =
      iidGaussian m (NNReal.mk (a ^ 2 * v) (mul_nonneg (sq_nonneg a) (NNReal.coe_nonneg v))) := by
  rw [iidGaussian_def, iidGaussian_def,
    Measure.map_map (by fun_prop) (WithLp.measurable_toLp 2 _)]
  have hcomp : ((fun x : EuclideanSpace ℝ (Fin m) ↦ a • x) ∘ WithLp.toLp 2) =
      WithLp.toLp 2 ∘ (fun y : Fin m → ℝ ↦ fun i ↦ a * y i) := by
    ext y i; rfl
  rw [hcomp, ← Measure.map_map (WithLp.measurable_toLp 2 _) (by fun_prop)]
  congr 1
  have hsf : ∀ _ : Fin m, SigmaFinite ((gaussianReal 0 v).map (fun x : ℝ ↦ a * x)) :=
    fun _ ↦ inferInstance
  have hpi := Measure.pi_map_pi (μ := fun _ : Fin m ↦ gaussianReal 0 v)
    (f := fun (_ : Fin m) (x : ℝ) ↦ a * x) (fun _ ↦ by fun_prop)
  rw [hpi]
  congr 1
  funext i
  rw [gaussianReal_map_const_mul, mul_zero]
  congr 1

end GaussianConcentrationAndDensity

end Papers.arxiv_1003_0520
