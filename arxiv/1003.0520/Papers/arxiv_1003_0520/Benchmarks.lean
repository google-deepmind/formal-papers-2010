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

import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_1003_0520.Achievability
import Papers.arxiv_1003_0520.Analysis
import Papers.arxiv_1003_0520.Converse
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Operational Coding Witnesses, Section 4 Benchmarks, and Formalization Note Witnesses

This module constructs explicit linear host-scaling operational coding witnesses on
`EuclideanSpace ℝ (Fin m)`, evaluates the Section 4 analytical and operational benchmarks for
Gaussian information embedding and the vector Witsenhausen counterexample, and provides compiling
Lean witnesses for the boundary and sign clarifications documented under `## Formalization Notes`
in `Papers/arxiv-1003.0520/README.md`, formalized under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-1003.0520».linearScalingEncoder`,
  `Papers.«arxiv-1003.0520».linearScalingDecoder`,
  `Papers.«arxiv-1003.0520».msgAvgPower_linearScalingEncoder`,
  `Papers.«arxiv-1003.0520».blockMSE_linearScaling`,
  `Papers.«arxiv-1003.0520».exists_nontrivial_reliable_witsenhausen_witness`,
  `Papers.«arxiv-1003.0520».exists_nontrivial_active_power_witness`: explicit linear scaling
  encoder-decoder families, exact finite-blocklength power and MSE formulas, and non-trivial
  operational witnesses for the vector Witsenhausen problem.
- `Papers.«arxiv-1003.0520».golden_ratio_algebra`,
  `Papers.«arxiv-1003.0520».golden_ratio_benchmark`,
  `Papers.«arxiv-1003.0520».high_variance_small_power_benchmark`,
  `Papers.«arxiv-1003.0520».zero_power_limit_benchmark`,
  `Papers.«arxiv-1003.0520».nonzero_rate_half_impossibility`: Section 4 numerical and asymptotic
  benchmarks comparing the improved converse bound against the prior Grover–Sahai bound,
  evaluating the small-power regime `P → 0^+` and `(σ, P) = (10, 1 / 100)`, and verifying the
  `R = 1 / 2` capacity threshold `P = 1`.
- `Papers.«arxiv-1003.0520».erratum_gamma_star_nonpositive_witness`,
  `Papers.«arxiv-1003.0520».erratum_gamma_star_zero_denom_witness`,
  `Papers.«arxiv-1003.0520».erratum_upRate_endpoint_indeterminate_witness`,
  `Papers.«arxiv-1003.0520».erratum_small_power_no_nonneg_zero_distortion_rate`: compiling
  counterexample witnesses for the converse substitution `γ^*`, the closed-interval endpoint in
  the zero-distortion capacity formula, and negative zero-distortion capacity at small power.

## Source correspondence

In `InfoEmbeddingITTransFeb25.tex` (`arXiv:1003.0520v1`):
- Section 2 (lines 113–130): operational block-coding witnesses `linearScalingEncoder`,
  `linearScalingDecoder`, `exists_nontrivial_reliable_witsenhausen_witness`, and
  `exists_nontrivial_active_power_witness`.
- Section 3.2, Corollary 2 (Eq. (29), lines 370–431): boundary and sign witnesses
  `erratum_gamma_star_nonpositive_witness`, `erratum_gamma_star_zero_denom_witness`,
  `erratum_upRate_endpoint_indeterminate_witness`, and
  `erratum_small_power_no_nonneg_zero_distortion_rate`.
- Section 4 (lines 433–520): numerical and asymptotic benchmarks `golden_ratio_algebra`,
  `golden_ratio_benchmark`, `high_variance_small_power_benchmark`, `zero_power_limit_benchmark`,
  and `nonzero_rate_half_impossibility`.

See `## Formalization Notes` in `Papers/arxiv-1003.0520/README.md` for full details on the four
boundary and sign clarifications witnessed in the final section of this module.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_1003_0520

/-! ### Operational linear host-scaling coding witnesses -/

section OperationalWitnesses

/-- Linear host-scaling encoder `E_m(0, S^m) = (1 - β) S^m` at zero message rate. -/
@[expose] noncomputable def linearScalingEncoder (m : ℕ) (β : ℝ) : Encoder m 1 :=
  fun p ↦ (1 - β) • p.2

/-- Definitional evaluation of `linearScalingEncoder`. -/
@[simp, grind =]
theorem linearScalingEncoder_apply (m : ℕ) (β : ℝ)
    (p : Fin 1 × EuclideanSpace ℝ (Fin m)) :
    linearScalingEncoder m β p = (1 - β) • p.2 := rfl

/-- Linear memoryless decoder `D_m(Y^m) = (0, a Y^m)` at zero message rate. -/
@[expose] noncomputable def linearScalingDecoder (m : ℕ) (a : ℝ) : Decoder m 1 :=
  fun y ↦ (0, a • y)

/-- Definitional evaluation of `linearScalingDecoder`. -/
@[simp, grind =]
theorem linearScalingDecoder_apply (m : ℕ) (a : ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    linearScalingDecoder m a y = (0, a • y) := rfl

/-- `linearScalingEncoder m β` is Borel measurable. -/
theorem measurable_linearScalingEncoder {m : ℕ} {β : ℝ} :
    Measurable (linearScalingEncoder m β) :=
  ((continuous_const_smul (1 - β)).comp continuous_snd).measurable

/-- `linearScalingDecoder m a` is Borel measurable. -/
theorem measurable_linearScalingDecoder {m : ℕ} {a : ℝ} :
    Measurable (linearScalingDecoder m a) :=
  (continuous_const.prodMk (continuous_const_smul a)).measurable

private lemma integrable_norm_sq_iidGaussian (m : ℕ) (v : ℝ≥0) :
    Integrable (fun s : EuclideanSpace ℝ (Fin m) ↦ ‖s‖ ^ 2) (iidGaussian m v) := by
  rw [iidGaussian_def,
    integrable_map_measure (continuous_norm.measurable.pow_const 2).aestronglyMeasurable
      (WithLp.measurable_toLp 2 _).aemeasurable]
  have hnorm : ((fun s : EuclideanSpace ℝ (Fin m) ↦ ‖s‖ ^ 2) ∘ WithLp.toLp 2) =
      fun y : Fin m → ℝ ↦ ∑ i : Fin m, y i ^ 2 := by
    ext y
    rw [Function.comp_apply, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs]
  rw [hnorm]
  exact integrable_finsetSum Finset.univ fun i _ ↦
    ((memLp_id_gaussianReal 2).comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin m ↦ gaussianReal 0 v) i)).integrable_sq

private lemma measurable_coord_euclideanSpace {m : ℕ} (i : Fin m) :
    Measurable (fun x : EuclideanSpace ℝ (Fin m) ↦ x i) := by
  have hof : Measurable (WithLp.ofLp : EuclideanSpace ℝ (Fin m) → (Fin m → ℝ)) :=
    WithLp.measurable_ofLp 2 _
  exact (continuous_apply i).measurable.comp hof

private lemma integrable_coord_iidGaussian (m : ℕ) (v : ℝ≥0) (i : Fin m) :
    Integrable (fun x : EuclideanSpace ℝ (Fin m) ↦ x i) (iidGaussian m v) := by
  have hmeas := measurable_coord_euclideanSpace i
  have hid : Integrable (fun x : ℝ ↦ x) (gaussianReal 0 v) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  rw [← map_eval_iidGaussian m v i] at hid
  exact (integrable_map_measure measurable_id'.aestronglyMeasurable hmeas.aemeasurable).mp hid

private lemma integral_coord_iidGaussian (m : ℕ) (v : ℝ≥0) (i : Fin m) :
    ∫ x : EuclideanSpace ℝ (Fin m), x i ∂(iidGaussian m v) = 0 := by
  have hmeas := measurable_coord_euclideanSpace i
  have hmap := integral_map (μ := iidGaussian m v) hmeas.aemeasurable
    measurable_id'.aestronglyMeasurable
  rw [map_eval_iidGaussian m v i, integral_id_gaussianReal] at hmap
  exact hmap.symm

/-- Square-integrability of the encoder input power for `linearScalingEncoder`. -/
theorem integrable_msgAvgPower_linearScalingEncoder {m : ℕ} {σ β : ℝ} :
    Integrable (fun s ↦ ‖linearScalingEncoder m β (0, s) - s‖ ^ 2)
      (iidGaussian m ⟨σ ^ 2, sq_nonneg σ⟩) := by
  let vS : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hpt : (fun s : EuclideanSpace ℝ (Fin m) ↦ ‖linearScalingEncoder m β (0, s) - s‖ ^ 2) =
      fun s ↦ β ^ 2 * ‖s‖ ^ 2 := by
    ext s
    rw [linearScalingEncoder_apply]
    dsimp only
    have hvec : (1 - β) • s - s = (-β) • s := by
      calc (1 - β) • s - s
          = (1 - β) • s - (1 : ℝ) • s := by rw [one_smul]
        _ = ((1 - β) - 1) • s := (sub_smul _ _ _).symm
        _ = (-β) • s := by ring_nf
    rw [hvec, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, neg_sq]
  rw [hpt]
  exact (integrable_norm_sq_iidGaussian m vS).const_mul (β ^ 2)

/-- Exact expected input power `m β^2 σ^2` of `linearScalingEncoder m β`. -/
theorem msgAvgPower_linearScalingEncoder {m : ℕ} {σ β : ℝ} :
    msgAvgPower m σ (linearScalingEncoder m β) 0 = m * (β ^ 2 * σ ^ 2) := by
  let vS : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  rw [msgAvgPower_def]
  have hpt : (fun s : EuclideanSpace ℝ (Fin m) ↦ ‖linearScalingEncoder m β (0, s) - s‖ ^ 2) =
      fun s ↦ β ^ 2 * ‖s‖ ^ 2 := by
    ext s
    rw [linearScalingEncoder_apply]
    dsimp only
    have hvec : (1 - β) • s - s = (-β) • s := by
      calc (1 - β) • s - s
          = (1 - β) • s - (1 : ℝ) • s := by rw [one_smul]
        _ = ((1 - β) - 1) • s := (sub_smul _ _ _).symm
        _ = (-β) • s := by ring_nf
    rw [hvec, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, neg_sq]
  change ∫ s, ‖linearScalingEncoder m β (0, s) - s‖ ^ 2 ∂(iidGaussian m vS) = _
  rw [hpt, integral_const_mul, integral_norm_sq_iidGaussian]
  change β ^ 2 * (m * σ ^ 2) = m * (β ^ 2 * σ ^ 2)
  ring

/-- Extended-nonnegative expected input power of `linearScalingEncoder m β`. -/
theorem msgAvgPowerENNReal_linearScalingEncoder {m : ℕ} {σ β : ℝ} :
    msgAvgPowerENNReal m σ (linearScalingEncoder m β) 0 =
      ENNReal.ofReal (m * (β ^ 2 * σ ^ 2)) := by
  rw [msgAvgPowerENNReal_eq_ofReal integrable_msgAvgPower_linearScalingEncoder,
    msgAvgPower_linearScalingEncoder]

private lemma linearScaling_error_vec_eq (m : ℕ) (β a : ℝ)
    (ω : (Fin 1 × EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin m)) :
    modifiedHostRV (linearScalingEncoder m β) ω -
        decodedHostRV (linearScalingEncoder m β) (linearScalingDecoder m a) ω =
      ((1 - a) * (1 - β)) • ω.1.2 - a • ω.2 := by
  rw [modifiedHostRV_apply, decodedHostRV_apply, linearScalingEncoder_apply,
    linearScalingDecoder_apply]
  dsimp only
  calc (1 - β) • ω.1.2 - a • ((1 - β) • ω.1.2 + ω.2)
      = (1 - β) • ω.1.2 - a • ((1 - β) • ω.1.2) - a • ω.2 := by
          rw [smul_add, sub_add_eq_sub_sub]
    _ = (1 : ℝ) • ((1 - β) • ω.1.2) - a • ((1 - β) • ω.1.2) - a • ω.2 := by
          nth_rw 1 [← one_smul ℝ ((1 - β) • ω.1.2)]
    _ = (1 - a) • ((1 - β) • ω.1.2) - a • ω.2 := by rw [← sub_smul]
    _ = ((1 - a) * (1 - β)) • ω.1.2 - a • ω.2 := by rw [mul_smul]

private lemma euclideanSpace_norm_sub_smul_sq {m : ℕ} (c₁ c₂ : ℝ)
    (s z : EuclideanSpace ℝ (Fin m)) :
    ‖c₁ • s - c₂ • z‖ ^ 2 =
      c₁ ^ 2 * ‖s‖ ^ 2 + c₂ ^ 2 * ‖z‖ ^ 2 - 2 * c₁ * c₂ * (∑ i : Fin m, s i * z i) := by
  have hnorm : ∀ x : EuclideanSpace ℝ (Fin m), ‖x‖ ^ 2 = ∑ i : Fin m, x i ^ 2 := by
    intro x
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs]
  rw [hnorm (c₁ • s - c₂ • z), hnorm s, hnorm z]
  have hcoord : ∀ i : Fin m,
      (c₁ • s - c₂ • z) i ^ 2 =
        c₁ ^ 2 * s i ^ 2 + c₂ ^ 2 * z i ^ 2 - 2 * c₁ * c₂ * (s i * z i) := fun i ↦ by
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  simp_rw [hcoord, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- Square-integrability of the reconstruction error for
`(linearScalingEncoder, linearScalingDecoder)`. -/
theorem integrable_blockMSE_linearScaling {m : ℕ} {σ β a : ℝ} :
    Integrable
      (fun ω ↦
        ‖modifiedHostRV (linearScalingEncoder m β) ω -
          decodedHostRV (linearScalingEncoder m β) (linearScalingDecoder m a) ω‖ ^ 2)
      (experimentMeasure m 1 σ) := by
  let vS : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  let μM : Measure (Fin 1) := (PMF.uniformFintype (Fin 1)).toMeasure
  let μS : Measure (EuclideanSpace ℝ (Fin m)) := iidGaussian m vS
  let μZ : Measure (EuclideanSpace ℝ (Fin m)) := iidGaussian m 1
  have : IsProbabilityMeasure μM := PMF.toMeasure.isProbabilityMeasure _
  have : IsProbabilityMeasure μS := instIsProbabilityMeasureIidGaussian m vS
  have : IsProbabilityMeasure μZ := instIsProbabilityMeasureIidGaussian m 1
  let c₁ : ℝ := (1 - a) * (1 - β)
  let c₂ : ℝ := a
  have hpt :
      (fun ω : (Fin 1 × EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin m) ↦
        ‖modifiedHostRV (linearScalingEncoder m β) ω -
          decodedHostRV (linearScalingEncoder m β) (linearScalingDecoder m a) ω‖ ^ 2) =
      fun ω ↦
        (c₁ ^ 2 * ‖ω.1.2‖ ^ 2 + c₂ ^ 2 * ‖ω.2‖ ^ 2) -
          (2 * c₁ * c₂) * (∑ i : Fin m, ω.1.2 i * ω.2 i) := by
    ext ω
    rw [linearScaling_error_vec_eq, euclideanSpace_norm_sub_smul_sq]
  rw [hpt]
  have hIntS :
      Integrable (fun ω : (Fin 1 × EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin m) ↦
        ‖ω.1.2‖ ^ 2) ((μM.prod μS).prod μZ) :=
    ((integrable_norm_sq_iidGaussian m vS).comp_snd μM).comp_fst μZ
  have hIntZ :
      Integrable (fun ω : (Fin 1 × EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin m) ↦
        ‖ω.2‖ ^ 2) ((μM.prod μS).prod μZ) :=
    (integrable_norm_sq_iidGaussian m 1).comp_snd (μM.prod μS)
  have hIntCross_i : ∀ i : Fin m,
      Integrable (fun ω : (Fin 1 × EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin m) ↦
        ω.1.2 i * ω.2 i) ((μM.prod μS).prod μZ) := fun i ↦
    ((integrable_coord_iidGaussian m vS i).comp_snd μM).mul_prod
      (integrable_coord_iidGaussian m 1 i)
  have hIntCross :
      Integrable (fun ω : (Fin 1 × EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin m) ↦
        ∑ i : Fin m, ω.1.2 i * ω.2 i) ((μM.prod μS).prod μZ) :=
    integrable_finsetSum Finset.univ fun i _ ↦ hIntCross_i i
  change Integrable _ ((μM.prod μS).prod μZ)
  exact ((hIntS.const_mul (c₁ ^ 2)).add (hIntZ.const_mul (c₂ ^ 2))).sub
    (hIntCross.const_mul (2 * c₁ * c₂))

/-- Exact per-letter mean-squared error `(1 - a)^2 (1 - β)^2 σ^2 + a^2` of the linear scaling
encoder-decoder pair for any blocklength `m ≥ 1`. -/
theorem blockMSE_linearScaling {m : ℕ} (hm : 1 ≤ m) {σ β a : ℝ} :
    blockMSE m 1 σ (linearScalingEncoder m β) (linearScalingDecoder m a) =
      (1 - a) ^ 2 * (1 - β) ^ 2 * σ ^ 2 + a ^ 2 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let vS : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  let μM : Measure (Fin 1) := (PMF.uniformFintype (Fin 1)).toMeasure
  let μS : Measure (EuclideanSpace ℝ (Fin m)) := iidGaussian m vS
  let μZ : Measure (EuclideanSpace ℝ (Fin m)) := iidGaussian m 1
  have : IsProbabilityMeasure μM := PMF.toMeasure.isProbabilityMeasure _
  have : IsProbabilityMeasure μS := instIsProbabilityMeasureIidGaussian m vS
  have : IsProbabilityMeasure μZ := instIsProbabilityMeasureIidGaussian m 1
  let c₁ : ℝ := (1 - a) * (1 - β)
  let c₂ : ℝ := a
  have hIntS :
      Integrable (fun ω : (Fin 1 × EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin m) ↦
        ‖ω.1.2‖ ^ 2) ((μM.prod μS).prod μZ) :=
    ((integrable_norm_sq_iidGaussian m vS).comp_snd μM).comp_fst μZ
  have hIntZ :
      Integrable (fun ω : (Fin 1 × EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin m) ↦
        ‖ω.2‖ ^ 2) ((μM.prod μS).prod μZ) :=
    (integrable_norm_sq_iidGaussian m 1).comp_snd (μM.prod μS)
  have hIntCross_i : ∀ i : Fin m,
      Integrable (fun ω : (Fin 1 × EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin m) ↦
        ω.1.2 i * ω.2 i) ((μM.prod μS).prod μZ) := fun i ↦
    ((integrable_coord_iidGaussian m vS i).comp_snd μM).mul_prod
      (integrable_coord_iidGaussian m 1 i)
  have hIntCross :
      Integrable (fun ω : (Fin 1 × EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin m) ↦
        ∑ i : Fin m, ω.1.2 i * ω.2 i) ((μM.prod μS).prod μZ) :=
    integrable_finsetSum Finset.univ fun i _ ↦ hIntCross_i i
  have hIntS0 :
      Integrable (fun p : Fin 1 × EuclideanSpace ℝ (Fin m) ↦ ‖p.2‖ ^ 2) (μM.prod μS) :=
    (integrable_norm_sq_iidGaussian m vS).comp_snd μM
  have hvalS :
      (∫ ω, ‖ω.1.2‖ ^ 2 ∂((μM.prod μS).prod μZ)) = m * σ ^ 2 := by
    rw [integral_prod _ (hIntS0.comp_fst μZ)]
    simp only [integral_const, probReal_univ, one_smul]
    rw [integral_prod _ hIntS0]
    simp only [integral_const, probReal_univ, one_smul]
    dsimp only [μS]
    rw [integral_norm_sq_iidGaussian]
    rfl
  have hvalZ :
      (∫ ω, ‖ω.2‖ ^ 2 ∂((μM.prod μS).prod μZ)) = m := by
    rw [integral_prod _ hIntZ]
    simp only [integral_const, probReal_univ, one_smul]
    dsimp only [μZ]
    rw [integral_norm_sq_iidGaussian]
    simp
  have hvalCross :
      (∫ ω, (∑ i : Fin m, ω.1.2 i * ω.2 i) ∂((μM.prod μS).prod μZ)) = 0 := by
    rw [integral_finsetSum Finset.univ fun i _ ↦ hIntCross_i i]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [integral_prod_mul (f := fun p : Fin 1 × EuclideanSpace ℝ (Fin m) ↦ p.2 i)
      (g := fun z : EuclideanSpace ℝ (Fin m) ↦ z i)]
    dsimp only [μZ]
    rw [integral_coord_iidGaussian m 1 i, mul_zero]
  rw [blockMSE_def]
  change (m : ℝ)⁻¹ *
      ∫ ω, ‖modifiedHostRV (linearScalingEncoder m β) ω -
        decodedHostRV (linearScalingEncoder m β) (linearScalingDecoder m a) ω‖ ^ 2 ∂
        ((μM.prod μS).prod μZ) = _
  have hpt :
      (fun ω : (Fin 1 × EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin m) ↦
        ‖modifiedHostRV (linearScalingEncoder m β) ω -
          decodedHostRV (linearScalingEncoder m β) (linearScalingDecoder m a) ω‖ ^ 2) =
      fun ω ↦
        (c₁ ^ 2 * ‖ω.1.2‖ ^ 2 + c₂ ^ 2 * ‖ω.2‖ ^ 2) -
          (2 * c₁ * c₂) * (∑ i : Fin m, ω.1.2 i * ω.2 i) := by
    ext ω
    rw [linearScaling_error_vec_eq, euclideanSpace_norm_sub_smul_sq]
  have hsub := integral_sub ((hIntS.const_mul (c₁ ^ 2)).add (hIntZ.const_mul (c₂ ^ 2)))
    (hIntCross.const_mul (2 * c₁ * c₂))
  have hadd := integral_add (hIntS.const_mul (c₁ ^ 2)) (hIntZ.const_mul (c₂ ^ 2))
  simp only [Pi.add_apply, integral_const_mul] at hsub hadd
  rw [hpt, hsub, hadd, hvalS, hvalZ, hvalCross]
  dsimp only [c₁, c₂]
  field_simp [hm_pos.ne']
  ring

/-- Extended-nonnegative per-letter mean-squared error of
`(linearScalingEncoder, linearScalingDecoder)`. -/
theorem blockMSEENNReal_linearScaling {m : ℕ} (hm : 1 ≤ m) {σ β a : ℝ} :
    blockMSEENNReal m 1 σ (linearScalingEncoder m β) (linearScalingDecoder m a) =
      ENNReal.ofReal ((1 - a) ^ 2 * (1 - β) ^ 2 * σ ^ 2 + a ^ 2) := by
  rw [blockMSEENNReal_eq_ofReal hm integrable_blockMSE_linearScaling,
    blockMSE_linearScaling hm]

/-- For every `σ > 0` and `P > 0`, there exists a reliable zero-rate coding sequence using
strictly positive encoder power whose asymptotic distortion is at most `σ^2 / (σ^2 + 1)`. -/
theorem exists_nontrivial_reliable_witsenhausen_witness {σ P : ℝ} (hσ : 0 < σ) (hP : 0 < P) :
    ∃ (M : ℕ → ℕ+) (enc : ∀ m, Encoder m (M m)) (dec : ∀ m, Decoder m (M m)),
      IsReliableSequence σ P 0 M enc dec ∧
        seqLimsupMSEENNReal σ M enc dec ≤ ENNReal.ofReal (σ ^ 2 / (σ ^ 2 + 1)) := by
  let β : ℝ := min 1 (Real.sqrt P / σ)
  let v : ℝ := (1 - β) ^ 2 * σ ^ 2
  let a : ℝ := v / (v + 1)
  have hβ_pos : 0 < β := lt_min zero_lt_one (div_pos (Real.sqrt_pos.mpr hP) hσ)
  have hβ_le_one : β ≤ 1 := min_le_left _ _
  have hβ_le_div : β ≤ Real.sqrt P / σ := min_le_right _ _
  have hpow_unit : β ^ 2 * σ ^ 2 ≤ P := by
    have hsq : β ^ 2 ≤ (Real.sqrt P / σ) ^ 2 :=
      pow_le_pow_left₀ hβ_pos.le hβ_le_div 2
    have hmul : β ^ 2 * σ ^ 2 ≤ (Real.sqrt P / σ) ^ 2 * σ ^ 2 :=
      mul_le_mul_of_nonneg_right hsq (sq_nonneg σ)
    have hrew : (Real.sqrt P / σ) ^ 2 * σ ^ 2 = P := by
      rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hσ.ne'), Real.sq_sqrt hP.le]
    exact hmul.trans_eq hrew
  have hv_nn : 0 ≤ v := by dsimp only [v]; positivity
  have hv_le : v ≤ σ ^ 2 := by
    have h1m : (1 - β) ^ 2 ≤ 1 := by nlinarith
    dsimp only [v]
    nlinarith [sq_pos_of_pos hσ]
  have hmse_eq : (1 - a) ^ 2 * (1 - β) ^ 2 * σ ^ 2 + a ^ 2 = v / (v + 1) := by
    have hv1 : v + 1 ≠ 0 := by linarith
    have h1ma : 1 - a = 1 / (v + 1) := by
      dsimp only [a]
      rw [one_sub_div hv1]
      ring
    calc (1 - a) ^ 2 * (1 - β) ^ 2 * σ ^ 2 + a ^ 2
        = (1 - a) ^ 2 * v + a ^ 2 := by dsimp only [v]; ring
      _ = (1 / (v + 1)) ^ 2 * v + (v / (v + 1)) ^ 2 := by rw [h1ma]
      _ = v / (v + 1) := by field_simp [hv1]; ring
  have hmse_le : v / (v + 1) ≤ σ ^ 2 / (σ ^ 2 + 1) := by
    rw [div_le_div_iff₀ (by linarith) (by positivity)]
    nlinarith
  let M : ℕ → ℕ+ := fun _ ↦ 1
  let enc : ∀ m, Encoder m (M m) := fun m ↦ linearScalingEncoder m β
  let dec : ∀ m, Decoder m (M m) := fun m ↦ linearScalingDecoder m a
  refine ⟨M, enc, dec, ?_, ?_⟩
  · refine ⟨?_, fun _ _ ↦ ⟨measurable_linearScalingEncoder, measurable_linearScalingDecoder⟩,
      fun m _ j ↦ ?_, ?_⟩
    · simp [M]
    · have hj : j = ⟨0, (M m).pos⟩ := by
        apply Fin.ext
        have hlt : j.val < 1 := j.isLt
        exact Nat.lt_one_iff.mp hlt
      subst hj
      change msgAvgPowerENNReal m σ (linearScalingEncoder m β) 0 ≤ ENNReal.ofReal (m * P)
      rw [msgAvgPowerENNReal_linearScalingEncoder]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hpow_unit (Nat.cast_nonneg m))
    · have herr0 : (fun m : ℕ ↦ errorProb m (M m) σ (enc m) (dec m)) = fun _ ↦ 0 := by
        ext m
        exact errorProb_one m σ (enc m) (dec m)
      rw [herr0]
      exact tendsto_const_nhds
  · rw [seqLimsupMSEENNReal_def]
    refine limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    change blockMSEENNReal m 1 σ (linearScalingEncoder m β) (linearScalingDecoder m a) ≤ _
    rw [blockMSEENNReal_linearScaling hm, hmse_eq]
    exact ENNReal.ofReal_le_ofReal hmse_le

/-- Concrete blocklength-`2` active-power witness at `(σ, P) = (1, 1 / 4)` using `β = 1 / 2` and
`a = 1 / 5`, attaining strictly positive input power `2 * (1 / 4)` and finite-blocklength
distortion `1 / 5 ≥ witsenhausenLowerBound 1 (1 / 4)`. -/
theorem exists_nontrivial_active_power_witness :
    ∃ (enc : Encoder 2 1) (dec : Decoder 2 1),
      Measurable enc ∧ Measurable dec ∧
        0 < msgAvgPower 2 1 enc 0 ∧
        msgAvgPower 2 1 enc 0 = 2 * (1 / 4) ∧
        witsenhausenLowerBound 1 (1 / 4) ≤ blockMSE 2 1 1 enc dec ∧
        blockMSE 2 1 1 enc dec = 1 / 5 := by
  let enc : Encoder 2 1 := linearScalingEncoder 2 (1 / 2)
  let dec : Decoder 2 1 := linearScalingDecoder 2 (1 / 5)
  have hpow : msgAvgPower 2 1 enc 0 = 2 * (1 / 4) := by
    dsimp only [enc]
    rw [msgAvgPower_linearScalingEncoder]
    norm_num
  have hmse : blockMSE 2 1 1 enc dec = 1 / 5 := by
    dsimp only [enc, dec]
    rw [blockMSE_linearScaling (by omega : 1 ≤ 2)]
    norm_num
  refine ⟨enc, dec, measurable_linearScalingEncoder, measurable_linearScalingDecoder,
    ?_, hpow, ?_, hmse⟩
  · linarith
  · exact corollary_1_finite_blocklength_real (by omega : 1 ≤ 2) (by norm_num : (0 : ℝ) < 1)
      (by norm_num : (0 : ℝ) ≤ 1 / 4) measurable_linearScalingEncoder
      measurable_linearScalingDecoder integrable_msgAvgPower_linearScalingEncoder
      integrable_blockMSE_linearScaling hpow.le

end OperationalWitnesses

/-! ### Section 4 numerical and asymptotic benchmarks -/

section Section4Benchmarks

/-- Algebraic identities for the reciprocal golden ratio `φ⁻¹ = (√5 - 1) / 2`. -/
theorem golden_ratio_algebra :
    let φInv := (Real.sqrt 5 - 1) / 2
    0 < φInv ∧ φInv + φInv ^ 2 = 1 ∧ 1 / (1 + φInv) = φInv := by
  intro φInv
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsqrt5_gt : 1 < Real.sqrt 5 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hpos : 0 < φInv := by
    dsimp only [φInv]
    linarith
  have hquad : φInv + φInv ^ 2 = 1 := by
    dsimp only [φInv]
    linear_combination (1 / 4 : ℝ) * h5
  refine ⟨hpos, hquad, ?_⟩
  rw [div_eq_iff (by linarith)]
  linarith

/-- Golden-ratio variance benchmark `σ^2 = (√5 - 1) / 2` at `P = 1 / 4`: the earlier Grover–Sahai
bound vanishes while the improved Witsenhausen lower bound is strictly positive and lower-bounds
`mmse σ (1 / 4) 0`. -/
theorem golden_ratio_benchmark :
    let σ := Real.sqrt ((Real.sqrt 5 - 1) / 2)
    groverSahaiLowerBound σ (1 / 4) = 0 ∧
      0 < witsenhausenLowerBound σ (1 / 4) ∧
      witsenhausenLowerBound σ (1 / 4) ≤ mmse σ (1 / 4) 0 := by
  intro σ
  obtain ⟨hgs, hwit⟩ := groverSahaiLowerBound_lt_witsenhausenLowerBound_goldenRatio
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr golden_ratio_algebra.1
  exact ⟨hgs, hwit, corollary_1_witsenhausen hσ_pos (by norm_num : (0 : ℝ) ≤ 1 / 4)⟩

private lemma witsenhausenLowerBound_ten_one_hundredth_pos :
    0 < witsenhausenLowerBound 10 (1 / 100) := by
  have hgs_pos : 0 < groverSahaiLowerBound 10 (1 / 100) := by
    rw [groverSahaiLowerBound_def]
    have hsqrt_p : Real.sqrt (1 / 100 : ℝ) = 1 / 10 := by
      rw [show (1 / 100 : ℝ) = (1 / 10) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsqrt_p]
    have hsqrt_gt : 1 / 2 < Real.sqrt (10 ^ 2 / (10 ^ 2 + 1 / 100 + 2 * 10 * (1 / 10) + 1)) :=
      Real.lt_sqrt_of_sq_lt (by norm_num)
    have hdiff_pos :
        0 < Real.sqrt (10 ^ 2 / (10 ^ 2 + 1 / 100 + 2 * 10 * (1 / 10) + 1)) - 1 / 10 := by
      linarith
    rw [max_eq_right hdiff_pos.le]
    exact sq_pos_of_pos hdiff_pos
  exact lt_of_lt_of_le hgs_pos
    (groverSahaiLowerBound_le_witsenhausenLowerBound (by norm_num : (0 : ℝ) < 10)
      (by norm_num : (0 : ℝ) ≤ 1 / 100))

/-- High-variance small-power benchmark at `(σ, P) = (10, 1 / 100)`: the zero-distortion capacity
is strictly negative while the Witsenhausen lower bound and `mmse 10 (1 / 100) 0` are strictly
positive. -/
theorem high_variance_small_power_benchmark :
    zeroDistortionCapacity 10 (1 / 100) < 0 ∧
      0 < witsenhausenLowerBound 10 (1 / 100) ∧
      witsenhausenLowerBound 10 (1 / 100) ≤ mmse 10 (1 / 100) 0 :=
  ⟨zeroDistortionCapacity_neg_ten_one_hundredth,
    witsenhausenLowerBound_ten_one_hundredth_pos,
    corollary_1_witsenhausen (by norm_num : (0 : ℝ) < 10) (by norm_num : (0 : ℝ) ≤ 1 / 100)⟩

/-- As `P → 0^+`, the vector Witsenhausen lower bound converges to the linear-estimation limit
`σ^2 / (σ^2 + 1)`. -/
theorem zero_power_limit_benchmark {σ : ℝ} (hσ : 0 < σ) :
    Filter.Tendsto (fun P ↦ witsenhausenLowerBound σ P)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (σ ^ 2 / (σ ^ 2 + 1))) :=
  witsenhausenLowerBound_tendsto_zero_power hσ

/-- As `P → 0^+`, the operational minimum asymptotic distortion `mmse σ P 0` also converges to
`σ^2 / (σ^2 + 1)`. -/
theorem mmse_tendsto_zero_power {σ : ℝ} (hσ : 0 < σ) :
    Filter.Tendsto (fun P ↦ mmse σ P 0)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (σ ^ 2 / (σ ^ 2 + 1))) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (witsenhausenLowerBound_tendsto_zero_power hσ) tendsto_const_nhds ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with P hP
    exact corollary_1_witsenhausen hσ (le_of_lt hP)
  · filter_upwards [self_mem_nhdsWithin] with P hP
    obtain ⟨M, enc, dec, hrel, hlimsup⟩ := exists_nontrivial_reliable_witsenhausen_witness hσ hP
    have hle_enn : mmseENNReal σ P 0 ≤ ENNReal.ofReal (σ ^ 2 / (σ ^ 2 + 1)) :=
      (mmseENNReal_le_of_reliable hrel).trans hlimsup
    have hfin : mmseENNReal σ P 0 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle_enn
    rw [mmse_def]
    rw [← ENNReal.ofReal_toReal hfin, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hle_enn
    exact hle_enn

/-- At rate `R = 1 / 2`, reliable communication is impossible for any power `0 ≤ P < 1`. -/
theorem nonzero_rate_half_impossibility {σ P : ℝ} (hP0 : 0 ≤ P) (hP1 : P < 1)
    (M : ℕ → ℕ+) (enc : ∀ m, Encoder m (M m)) (dec : ∀ m, Decoder m (M m)) :
    ¬ IsReliableSequence σ P (1 / 2) M enc dec := by
  have hlt : P < (2 : ℝ) ^ (2 * (1 / 2 : ℝ)) - 1 := by
    have hexp : 2 * (1 / 2 : ℝ) = 1 := by norm_num
    rw [hexp, Real.rpow_one]
    linarith
  exact theorem_1_converse_impossibility hP0 hlt M enc dec

end Section4Benchmarks

/-! ### Compiling Lean witnesses for `## Formalization Notes` (`arXiv:1003.0520v1`) -/

section SourceErrataWitnesses

/-- Monotonicity of `mmseENNReal` with respect to the communication rate `R`. -/
theorem mmseENNReal_mono_rate {σ P R₁ R₂ : ℝ} (hR : R₁ ≤ R₂) :
    mmseENNReal σ P R₁ ≤ mmseENNReal σ P R₂ := by
  refine le_mmseENNReal_of_forall_reliable fun M enc dec hrel₂ ↦ ?_
  apply mmseENNReal_le_of_reliable
  rw [isReliableSequence_def] at hrel₂ ⊢
  exact ⟨hR.trans hrel₂.1, hrel₂.2⟩

/-- Counterexample witness showing that the converse substitution `γ^* = (σ^2 + σ_SU) /
(σ^2 + P + 2 σ_SU)` can be strictly negative inside the admissible correlation interval,
violating the hypothesis `γ > 0` of the general converse bound. -/
theorem erratum_gamma_star_nonpositive_witness :
    ∃ (σ P R σ_SU : ℝ), 0 < σ ∧ 0 < P ∧ (2 : ℝ) ^ (2 * R) - 1 ≤ P ∧
      corrLowerBound σ P R ≤ σ_SU ∧ σ_SU ≤ corrUpperBound σ P ∧
      (σ ^ 2 + σ_SU) / (σ ^ 2 + P + 2 * σ_SU) < 0 := by
  refine ⟨1, 9, 0, -2, by norm_num, by norm_num, by simp, ?_, ?_, by norm_num⟩
  · rw [corrLowerBound_def]
    have hsqrt9 : Real.sqrt 9 = 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsqrt9]
    simp only [mul_zero, Real.rpow_zero]
    norm_num
  · rw [corrUpperBound_def]
    have hsqrt9 : Real.sqrt 9 = 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsqrt9]
    norm_num

/-- Counterexample witness showing that the denominator `σ^2 + P + 2 σ_SU` of `γ^*` can vanish
at the left endpoint `σ_SU = -1` of the admissible correlation interval when `σ = 1, P = 1,
R = 0`. -/
theorem erratum_gamma_star_zero_denom_witness :
    ∃ (σ P R σ_SU : ℝ), 0 < σ ∧ 0 < P ∧ (2 : ℝ) ^ (2 * R) - 1 ≤ P ∧
      corrLowerBound σ P R ≤ σ_SU ∧ σ_SU ≤ corrUpperBound σ P ∧
      σ ^ 2 + P + 2 * σ_SU = 0 := by
  refine ⟨1, 1, 0, -1, by norm_num, by norm_num, by simp, ?_, ?_, by norm_num⟩
  · rw [corrLowerBound_def]
    simp only [Real.sqrt_one, mul_zero, Real.rpow_zero]
    norm_num
  · rw [corrUpperBound_def]
    simp only [Real.sqrt_one]
    norm_num

/-- Counterexample witness showing that at the closed-interval left endpoint `s = -σ √P`, both
the numerator and denominator inside the logarithm of the zero-distortion capacity formula vanish
simultaneously when `σ = 1, P = 1`. -/
theorem erratum_upRate_endpoint_indeterminate_witness :
    ∃ (σ P : ℝ), 0 < σ ∧ 0 < P ∧
      let s := -σ * Real.sqrt P
      (P * σ ^ 2 - s ^ 2) * (1 + σ ^ 2 + P + 2 * s) = 0 ∧
        σ ^ 2 * (σ ^ 2 + P + 2 * s) = 0 := by
  refine ⟨1, 1, by norm_num, by norm_num, ?_⟩
  dsimp only
  simp only [Real.sqrt_one]
  norm_num

/-- Counterexample witness showing that at `(σ, P) = (10, 1 / 100)`, the zero-distortion capacity
is negative and no nonnegative rate `R ≥ 0` can achieve zero asymptotic distortion. -/
theorem erratum_small_power_no_nonneg_zero_distortion_rate :
    ∀ {R : ℝ}, 0 ≤ R → mmseENNReal 10 (1 / 100) R ≠ 0 := by
  intro R hR
  have hcap : (2 : ℝ) ^ (2 * (0 : ℝ)) - 1 ≤ 1 / 100 := by simp
  have hlb0 : ENNReal.ofReal (witsenhausenLowerBound 10 (1 / 100)) ≤
      mmseENNReal 10 (1 / 100) 0 := by
    have h1 := theorem_1_lower_bound (by norm_num : (0 : ℝ) < 10)
      (by norm_num : (0 : ℝ) ≤ 1 / 100) hcap
    rwa [theorem1LowerBound_zero 10 (by norm_num : (0 : ℝ) ≤ 1 / 100)] at h1
  have hpos_enn : 0 < ENNReal.ofReal (witsenhausenLowerBound 10 (1 / 100)) :=
    ENNReal.ofReal_pos.mpr witsenhausenLowerBound_ten_one_hundredth_pos
  have hmono : mmseENNReal 10 (1 / 100) 0 ≤ mmseENNReal 10 (1 / 100) R :=
    mmseENNReal_mono_rate hR
  exact (lt_of_lt_of_le (lt_of_lt_of_le hpos_enn hlb0) hmono).ne'

end SourceErrataWitnesses

end Papers.arxiv_1003_0520
