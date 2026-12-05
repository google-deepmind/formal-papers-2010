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

public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import Papers.arxiv_1003_0520.Defs

import PaperLib.InformationTheory.Entropy.Conditional
import PaperLib.InformationTheory.KullbackLeibler.ChannelCapacity
import PaperLib.InformationTheory.KullbackLeibler.Gaussian
import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Disintegration.Unique
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Information-Theoretic Inequalities for the Gaussian Information-Embedding Converse

This module develops the block-to-single-letter information inequalities, empirical correlation
second-moment bounds, and AWGN mutual-information upper bounds supporting the converse theorems
in `Papers.«arxiv-1003.0520».Converse`.

## Main declarations

- `Papers.«arxiv-1003.0520».sampleCorr`: per-letter empirical host–input correlation
  `m⁻¹ ∑_i 𝔼[S_i U_i]`.
- `Papers.«arxiv-1003.0520».abs_sampleCorr_le`,
  `Papers.«arxiv-1003.0520».avg_linComb_sq_le`: correlation and linear-combination second-moment
  inequalities.
- `Papers.«arxiv-1003.0520».info_processing_chain`: single-letterization and data-processing
  inequality `I(M; Mhat) + ∑_i I(S_i; Xhat_i) ≤ I(M, S^m; Y^m)`.
- `Papers.«arxiv-1003.0520».awgn_mutualInfo_upper_bound`,
  `Papers.«arxiv-1003.0520».genie_awgn_mutualInfo_upper_bound`: Gaussian maximum-entropy upper
  bounds on channel and genie-aided mutual information.

## Source correspondence

In `InfoEmbeddingITTransFeb25.tex` (`arXiv:1003.0520v1`):
- Section 3.1, Proof of Corollary 1 (Eqs. (4)–(10), lines 162–217) and Section 3.1, "The case of
  nonzero rate" (Eqs. (19)–(22), lines 292–338): empirical correlation `s`, Fano and
  data-processing chain, and AWGN channel mutual-information upper bounds.

For boundary and sign notes on the paper, see `## Formalization Notes` in
`Papers/arxiv-1003.0520/README.md`.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_1003_0520

/-! ### Square-integrability, coordinate norms, and AM–GM inequalities -/

section IntegrabilityHelpers

/-- A nonnegative measurable function with finite extended Lebesgue integral is Bochner
integrable. -/
lemma integrable_of_lintegral_ofReal_ne_top {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : Ω → ℝ} (hf_meas : Measurable f) (hf_nn : ∀ ω, 0 ≤ f ω)
    (hfin : (∫⁻ ω, ENNReal.ofReal (f ω) ∂μ) ≠ ⊤) :
    Integrable f μ := by
  refine ⟨hf_meas.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have heq : (fun ω ↦ (‖f ω‖ₑ : ℝ≥0∞)) = fun ω ↦ ENNReal.ofReal (f ω) := by
    ext ω
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hf_nn ω)]
  rw [heq]
  exact hfin.lt_top

private lemma euclideanSpace_norm_sq_eq_sum {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) :
    ‖x‖ ^ 2 = ∑ i : Fin m, (x i) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs]

private lemma coord_sq_le_norm_sq {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    (x i) ^ 2 ≤ ‖x‖ ^ 2 := by
  rw [euclideanSpace_norm_sq_eq_sum]
  exact Finset.single_le_sum (f := fun j : Fin m ↦ (x j) ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)

private lemma map_fst_experimentMeasure (m M : ℕ) [NeZero M] (σ : ℝ) :
    (experimentMeasure m M σ).map Prod.fst =
      ((PMF.uniformFintype (Fin M)).toMeasure).prod (iidGaussian m ⟨σ ^ 2, sq_nonneg σ⟩) := by
  change (experimentMeasure m M σ).fst = _
  rw [experimentMeasure_def]
  exact Measure.fst_prod

/-- The marginal law of the message random variable `msgRV` under `experimentMeasure` is
uniform on `Fin M`. -/
lemma map_msgRV_experimentMeasure (m M : ℕ) [NeZero M] (σ : ℝ) :
    (experimentMeasure m M σ).map (msgRV (m := m) (M := M)) =
      (PMF.uniformFintype (Fin M)).toMeasure := by
  let μM : Measure (Fin M) := (PMF.uniformFintype (Fin M)).toMeasure
  let μS : Measure (EuclideanSpace ℝ (Fin m)) := iidGaussian m ⟨σ ^ 2, sq_nonneg σ⟩
  have : IsProbabilityMeasure μM := PMF.toMeasure.isProbabilityMeasure _
  have : IsProbabilityMeasure μS := instIsProbabilityMeasureIidGaussian m _
  have : (msgRV (m := m) (M := M)) = Prod.fst ∘ Prod.fst := rfl
  rw [this, ← Measure.map_map measurable_fst measurable_fst, map_fst_experimentMeasure]
  exact Measure.fst_prod

/-- The marginal law of the host vector `hostRV` under `experimentMeasure` is
`iidGaussian m ⟨σ ^ 2, sq_nonneg σ⟩`. -/
lemma map_hostRV_experimentMeasure (m M : ℕ) [NeZero M] (σ : ℝ) :
    (experimentMeasure m M σ).map (hostRV (m := m) (M := M)) =
      iidGaussian m ⟨σ ^ 2, sq_nonneg σ⟩ := by
  let μM : Measure (Fin M) := (PMF.uniformFintype (Fin M)).toMeasure
  let μS : Measure (EuclideanSpace ℝ (Fin m)) := iidGaussian m ⟨σ ^ 2, sq_nonneg σ⟩
  have : IsProbabilityMeasure μM := PMF.toMeasure.isProbabilityMeasure _
  have : IsProbabilityMeasure μS := instIsProbabilityMeasureIidGaussian m _
  have : (hostRV (m := m) (M := M)) = Prod.snd ∘ Prod.fst := rfl
  rw [this, ← Measure.map_map measurable_snd measurable_fst, map_fst_experimentMeasure]
  exact Measure.snd_prod

/-- Square-integrability of `‖hostRV‖` under `experimentMeasure`. -/
lemma integrable_norm_sq_hostRV (m M : ℕ) [NeZero M] (σ : ℝ) :
    Integrable (fun ω ↦ ‖hostRV (m := m) (M := M) ω‖ ^ 2) (experimentMeasure m M σ) := by
  let vS : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hmeas_S : Measurable (fun s : EuclideanSpace ℝ (Fin m) ↦ ‖s‖ ^ 2) :=
    continuous_norm.measurable.pow_const 2
  have hcomp : (fun ω ↦ ‖hostRV (m := m) (M := M) ω‖ ^ 2) =
      (fun s : EuclideanSpace ℝ (Fin m) ↦ ‖s‖ ^ 2) ∘ hostRV := rfl
  rw [hcomp, ← integrable_map_measure hmeas_S.aestronglyMeasurable measurable_hostRV.aemeasurable,
    map_hostRV_experimentMeasure]
  change Integrable (fun s : EuclideanSpace ℝ (Fin m) ↦ ‖s‖ ^ 2)
    ((Measure.pi fun _ : Fin m ↦ gaussianReal 0 vS).map (WithLp.toLp 2))
  rw [integrable_map_measure hmeas_S.aestronglyMeasurable (WithLp.measurable_toLp 2 _).aemeasurable]
  have hnorm : ((fun s : EuclideanSpace ℝ (Fin m) ↦ ‖s‖ ^ 2) ∘ WithLp.toLp 2) =
      fun y : Fin m → ℝ ↦ ∑ i : Fin m, y i ^ 2 := by
    ext y
    exact euclideanSpace_norm_sq_eq_sum (WithLp.toLp 2 y)
  rw [hnorm]
  exact integrable_finsetSum Finset.univ fun i _ ↦
    ((memLp_id_gaussianReal 2).comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin m ↦ gaussianReal 0 vS) i)).integrable_sq

/-- Expected squared Euclidean norm `𝔼[‖S^m‖^2] = m σ^2` of the i.i.d. Gaussian host vector. -/
lemma integral_norm_sq_hostRV (m M : ℕ) [NeZero M] (σ : ℝ) :
    ∫ ω, ‖hostRV (m := m) (M := M) ω‖ ^ 2 ∂(experimentMeasure m M σ) = m * σ ^ 2 := by
  have hmeas_S : Measurable (fun s : EuclideanSpace ℝ (Fin m) ↦ ‖s‖ ^ 2) :=
    continuous_norm.measurable.pow_const 2
  have h1 := integral_map (μ := experimentMeasure m M σ) measurable_hostRV.aemeasurable
    hmeas_S.aestronglyMeasurable
  rw [map_hostRV_experimentMeasure] at h1
  exact h1.symm.trans (integral_norm_sq_iidGaussian m ⟨σ ^ 2, sq_nonneg σ⟩)

/-- Square-integrability of the modified host `‖X^m‖` whenever the input `‖U^m‖` is
square-integrable. -/
lemma integrable_norm_sq_modifiedHostRV {m M : ℕ} [NeZero M] {σ : ℝ}
    {enc : Encoder m M} (henc : Measurable enc)
    (hintU : Integrable (fun ω ↦ ‖inputRV enc ω‖ ^ 2) (experimentMeasure m M σ)) :
    Integrable (fun ω ↦ ‖modifiedHostRV enc ω‖ ^ 2) (experimentMeasure m M σ) := by
  have hmeas : Measurable (fun ω ↦ ‖modifiedHostRV enc ω‖ ^ 2) :=
    (continuous_norm.measurable.comp (measurable_modifiedHostRV henc)).pow_const 2
  refine ((integrable_norm_sq_hostRV m M σ).add hintU).const_mul 2 |>.mono'
    hmeas.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  simp only [Pi.add_apply]
  have htri : ‖modifiedHostRV enc ω‖ ≤ ‖hostRV ω‖ + ‖inputRV enc ω‖ := by
    have heq : modifiedHostRV enc ω = hostRV ω + inputRV enc ω := by
      simp [modifiedHostRV_apply, hostRV_apply, inputRV_apply]
    rw [heq]; exact norm_add_le _ _
  have hsq : ‖modifiedHostRV enc ω‖ ^ 2 ≤ (‖hostRV ω‖ + ‖inputRV enc ω‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  nlinarith [sq_nonneg (‖hostRV ω‖ - ‖inputRV enc ω‖)]

/-- Square-integrability of the reconstructed host `‖Xhat^m‖` from finite input power and
finite mean-square distortion. -/
lemma integrable_norm_sq_decodedHostRV {m M : ℕ} [NeZero M] {σ : ℝ}
    {enc : Encoder m M} {dec : Decoder m M} (henc : Measurable enc) (hdec : Measurable dec)
    (hintX : Integrable (fun ω ↦ ‖modifiedHostRV enc ω‖ ^ 2) (experimentMeasure m M σ))
    (hintD : Integrable (fun ω ↦ ‖modifiedHostRV enc ω - decodedHostRV enc dec ω‖ ^ 2)
      (experimentMeasure m M σ)) :
    Integrable (fun ω ↦ ‖decodedHostRV enc dec ω‖ ^ 2) (experimentMeasure m M σ) := by
  have hmeas : Measurable (fun ω ↦ ‖decodedHostRV enc dec ω‖ ^ 2) :=
    (continuous_norm.measurable.comp (measurable_decodedHostRV henc hdec)).pow_const 2
  refine (hintX.add hintD).const_mul 2 |>.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  simp only [Pi.add_apply]
  have htri : ‖decodedHostRV enc dec ω‖ ≤
      ‖modifiedHostRV enc ω‖ + ‖modifiedHostRV enc ω - decodedHostRV enc dec ω‖ := by
    calc ‖decodedHostRV enc dec ω‖
        = ‖modifiedHostRV enc ω - (modifiedHostRV enc ω - decodedHostRV enc dec ω)‖ := by
          rw [sub_sub_cancel]
      _ ≤ ‖modifiedHostRV enc ω‖ + ‖modifiedHostRV enc ω - decodedHostRV enc dec ω‖ :=
          norm_sub_le _ _
  have hsq : ‖decodedHostRV enc dec ω‖ ^ 2 ≤
      (‖modifiedHostRV enc ω‖ + ‖modifiedHostRV enc ω - decodedHostRV enc dec ω‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  nlinarith [sq_nonneg (‖modifiedHostRV enc ω‖ - ‖modifiedHostRV enc ω - decodedHostRV enc dec ω‖)]

/-- Coordinatewise square-integrability from vector norm square-integrability on
`EuclideanSpace ℝ (Fin m)`. -/
lemma integrable_sq_coord {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m : ℕ}
    {f : Ω → EuclideanSpace ℝ (Fin m)} (hf : Measurable f)
    (hint : Integrable (fun ω ↦ ‖f ω‖ ^ 2) P) (i : Fin m) :
    Integrable (fun ω ↦ (f ω i) ^ 2) P := by
  have hcoord : Measurable (fun ω ↦ (f ω i) ^ 2) :=
    ((continuous_apply i).measurable.comp ((WithLp.measurable_ofLp 2 _).comp hf)).pow_const 2
  refine hint.mono' hcoord.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact coord_sq_le_norm_sq (f ω) i

private lemma integrable_mul_of_integrable_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℝ} (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf : Integrable (fun ω ↦ f ω ^ 2) P) (hg : Integrable (fun ω ↦ g ω ^ 2) P) :
    Integrable (fun ω ↦ f ω * g ω) P := by
  refine ((hf.add hg).div_const 2).mono' (hf_meas.mul hg_meas).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (|f ω| - |g ω|), sq_abs (f ω), sq_abs (g ω), abs_mul (f ω) (g ω)]

/-- Square-integrability of the difference `f - g` of two square-integrable real random
variables. -/
lemma integrable_sub_sq_of_integrable_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℝ} (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf : Integrable (fun ω ↦ f ω ^ 2) P) (hg : Integrable (fun ω ↦ g ω ^ 2) P) :
    Integrable (fun ω ↦ (f ω - g ω) ^ 2) P := by
  refine ((hf.add hg).const_mul 2).mono' ((hf_meas.sub hg_meas).pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (f ω + g ω)]

private lemma sum_integral_sq_coord_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m : ℕ}
    {f : Ω → EuclideanSpace ℝ (Fin m)} (hf : Measurable f)
    (hint : Integrable (fun ω ↦ ‖f ω‖ ^ 2) P) :
    (∑ i : Fin m, ∫ ω, (f ω i) ^ 2 ∂P) = ∫ ω, ‖f ω‖ ^ 2 ∂P := by
  rw [← integral_finsetSum Finset.univ (fun i _ ↦ integrable_sq_coord hf hint i)]
  exact integral_congr_ae (ae_of_all _ fun ω ↦ (euclideanSpace_norm_sq_eq_sum (f ω)).symm)

private lemma amgm_sq_sum_bound {a b τ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ t : ℝ, 0 < t → τ ≤ (1 + t) * a + (1 + t⁻¹) * b) :
    Real.sqrt τ ≤ Real.sqrt a + Real.sqrt b := by
  suffices hsq : τ ≤ (Real.sqrt a + Real.sqrt b) ^ 2 from
    Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · simp only [Real.sqrt_zero, add_zero, Real.sq_sqrt ha]
    have hlim : Tendsto (fun n : ℕ ↦ (1 + ((n : ℝ) + 1)⁻¹) * a) atTop (nhds a) := by
      simpa using
        ((tendsto_const_nhds (x := (1 : ℝ))).add
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))).mul_const a
    refine ge_of_tendsto' hlim fun n ↦ ?_
    simpa using h (((n : ℝ) + 1)⁻¹) (by positivity)
  · rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simp only [Real.sqrt_zero, zero_add, Real.sq_sqrt hb_pos.le]
      have hlim : Tendsto (fun n : ℕ ↦ (1 + ((n : ℝ) + 1)⁻¹) * b) atTop (nhds b) := by
        simpa using
          ((tendsto_const_nhds (x := (1 : ℝ))).add
            (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))).mul_const b
      refine ge_of_tendsto' hlim fun n ↦ ?_
      simpa using h ((n : ℝ) + 1) (by positivity)
    · set sa := Real.sqrt a
      set sb := Real.sqrt b
      have hsa : 0 < sa := Real.sqrt_pos.mpr ha_pos
      have hsb : 0 < sb := Real.sqrt_pos.mpr hb_pos
      have h1 := h (sb / sa) (div_pos hsb hsa)
      rw [inv_div] at h1
      have hsa_sq : sa ^ 2 = a := Real.sq_sqrt ha_pos.le
      have hsb_sq : sb ^ 2 = b := Real.sq_sqrt hb_pos.le
      have hid : (1 + sb / sa) * a + (1 + sa / sb) * b = (sa + sb) ^ 2 := by
        rw [← hsa_sq, ← hsb_sq]; field_simp [hsa.ne', hsb.ne']; ring
      linarith

private lemma amgm_abs_mul_bound {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ t : ℝ, 0 < t → 2 * c ≤ t * a + t⁻¹ * b) :
    c ≤ Real.sqrt a * Real.sqrt b := by
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · simp only [Real.sqrt_zero, mul_zero]
    have hlim : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ * a) atTop (nhds 0) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const a
    have h2c : 2 * c ≤ 0 := ge_of_tendsto' hlim fun n ↦ by
      have ht : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
      simpa using h (((n : ℝ) + 1)⁻¹) ht
    linarith
  · rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simp only [Real.sqrt_zero, zero_mul]
      have hlim : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ * b) atTop (nhds 0) := by
        simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const b
      have h2c : 2 * c ≤ 0 := ge_of_tendsto' hlim fun n ↦ by
        have ht : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        simpa using h ((n : ℝ) + 1) ht
      linarith
    · set sa := Real.sqrt a
      set sb := Real.sqrt b
      have hsa : 0 < sa := Real.sqrt_pos.mpr ha_pos
      have hsb : 0 < sb := Real.sqrt_pos.mpr hb_pos
      have h1 := h (sb / sa) (div_pos hsb hsa)
      rw [inv_div] at h1
      have hsa_sq : sa ^ 2 = a := Real.sq_sqrt ha_pos.le
      have hsb_sq : sb ^ 2 = b := Real.sq_sqrt hb_pos.le
      have hid : (sb / sa) * a + (sa / sb) * b = 2 * (sa * sb) := by
        rw [← hsa_sq, ← hsb_sq]; field_simp [hsa.ne', hsb.ne']; ring
      linarith

end IntegrabilityHelpers

/-! ### Empirical correlation and second-moment bounds -/

section SecondMomentIdentities

/-- Per-letter average host–input correlation `m⁻¹ ∑_i 𝔼[S_i U_i]`. -/
@[expose] noncomputable def sampleCorr (m M : ℕ) [NeZero M] (σ : ℝ) (enc : Encoder m M) : ℝ :=
  (m : ℝ)⁻¹ * ∑ i : Fin m, ∫ ω, hostRV ω i * inputRV enc ω i ∂(experimentMeasure m M σ)

/-- Unfolding lemma for `sampleCorr`. -/
lemma sampleCorr_def (m M : ℕ) [NeZero M] (σ : ℝ) (enc : Encoder m M) :
    sampleCorr m M σ enc =
      (m : ℝ)⁻¹ * ∑ i : Fin m, ∫ ω, hostRV ω i * inputRV enc ω i ∂(experimentMeasure m M σ) :=
  rfl

/-- Measurability of the `i`-th coordinate of the host vector `hostRV`. -/
lemma measurable_coord_hostRV {m M : ℕ} (i : Fin m) :
    Measurable (fun ω : (Fin M × EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin m) ↦
      hostRV ω i) :=
  (continuous_apply i).measurable.comp ((WithLp.measurable_ofLp 2 _).comp measurable_hostRV)

private lemma measurable_coord_inputRV {m M : ℕ} {enc : Encoder m M} (henc : Measurable enc)
    (i : Fin m) :
    Measurable (fun ω ↦ inputRV enc ω i) :=
  (continuous_apply i).measurable.comp
    ((WithLp.measurable_ofLp 2 _).comp (measurable_inputRV henc))

private lemma measurable_coord_modifiedHostRV {m M : ℕ} {enc : Encoder m M}
    (henc : Measurable enc) (i : Fin m) :
    Measurable (fun ω ↦ modifiedHostRV enc ω i) :=
  (continuous_apply i).measurable.comp
    ((WithLp.measurable_ofLp 2 _).comp (measurable_modifiedHostRV henc))

/-- Measurability of the `i`-th coordinate of the reconstructed host `decodedHostRV`. -/
lemma measurable_coord_decodedHostRV {m M : ℕ} {enc : Encoder m M} {dec : Decoder m M}
    (henc : Measurable enc) (hdec : Measurable dec) (i : Fin m) :
    Measurable (fun ω ↦ decodedHostRV enc dec ω i) :=
  (continuous_apply i).measurable.comp
    ((WithLp.measurable_ofLp 2 _).comp (measurable_decodedHostRV henc hdec))

/-- Cauchy–Schwarz / AM–GM bound `|sampleCorr| ≤ σ √P` under average input power `P`. -/
lemma abs_sampleCorr_le {m M : ℕ} [NeZero M] (hm : 1 ≤ m) {σ P : ℝ} (hσ : 0 < σ)
    (hP : 0 ≤ P) {enc : Encoder m M} (henc : Measurable enc)
    (hintU : Integrable (fun ω ↦ ‖inputRV enc ω‖ ^ 2) (experimentMeasure m M σ))
    (hpow : avgPower m M σ enc ≤ m * P) :
    |sampleCorr m M σ enc| ≤ σ * Real.sqrt P := by
  let μ := experimentMeasure m M σ
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hintS := integrable_norm_sq_hostRV m M σ
  have hS_coord := integrable_sq_coord measurable_hostRV hintS
  have hU_coord := integrable_sq_coord (measurable_inputRV henc) hintU
  have hSU_coord : ∀ i : Fin m, Integrable (fun ω ↦ hostRV ω i * inputRV enc ω i) μ :=
    fun i ↦ integrable_mul_of_integrable_sq (measurable_coord_hostRV i)
      (measurable_coord_inputRV henc i) (hS_coord i) (hU_coord i)
  have h_amgm : ∀ t : ℝ, 0 < t → 2 * |sampleCorr m M σ enc| ≤ t * σ ^ 2 + t⁻¹ * P := by
    intro t ht
    have hpt : ∀ (i : Fin m) ω,
        2 * |hostRV ω i * inputRV enc ω i| ≤
          t * (hostRV ω i) ^ 2 + t⁻¹ * (inputRV enc ω i) ^ 2 := fun i ω ↦ by
      rw [abs_mul]
      have hsq : 0 ≤ (Real.sqrt t * |hostRV ω i| - (Real.sqrt t)⁻¹ * |inputRV enc ω i|) ^ 2 :=
        sq_nonneg _
      ring_nf at hsq
      have ht_sq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
      have hinv_sq : (Real.sqrt t)⁻¹ ^ 2 = t⁻¹ := by rw [inv_pow, ht_sq]
      have hcancel : Real.sqrt t * (Real.sqrt t)⁻¹ = 1 :=
        mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr ht)
      have hsq_abs1 : |hostRV ω i| ^ 2 = (hostRV ω i) ^ 2 := sq_abs _
      have hsq_abs2 : |inputRV enc ω i| ^ 2 = (inputRV enc ω i) ^ 2 := sq_abs _
      rw [ht_sq, hinv_sq, hsq_abs1, hsq_abs2] at hsq
      have hcancel' : Real.sqrt t * (Real.sqrt t)⁻¹ * |hostRV ω i| * |inputRV enc ω i| * 2 =
          2 * (|hostRV ω i| * |inputRV enc ω i|) := by
        linear_combination 2 * |hostRV ω i| * |inputRV enc ω i| * hcancel
      linarith
    have h_int_le : ∀ i : Fin m,
        |∫ ω, hostRV ω i * inputRV enc ω i ∂μ| ≤
          (t * ∫ ω, (hostRV ω i) ^ 2 ∂μ + t⁻¹ * ∫ ω, (inputRV enc ω i) ^ 2 ∂μ) / 2 := fun i ↦ by
      have h1 : |∫ ω, hostRV ω i * inputRV enc ω i ∂μ| ≤
          ∫ ω, |hostRV ω i * inputRV enc ω i| ∂μ := abs_integral_le_integral_abs
      have h2 := integral_mono ((hSU_coord i).abs.const_mul 2)
        (((hS_coord i).const_mul t).add ((hU_coord i).const_mul t⁻¹)) (hpt i)
      have hadd := integral_add ((hS_coord i).const_mul t) ((hU_coord i).const_mul t⁻¹)
      simp only [Pi.add_apply, integral_const_mul] at h2 hadd
      linarith
    have hsum_abs :
        |sampleCorr m M σ enc| ≤
          (m : ℝ)⁻¹ * ∑ i : Fin m, |∫ ω, hostRV ω i * inputRV enc ω i ∂μ| := by
      rw [sampleCorr, abs_mul, abs_of_pos (inv_pos.mpr hm_pos)]
      exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hm_pos.le)
    have hsum_S : (∑ i : Fin m, ∫ ω, (hostRV ω i) ^ 2 ∂μ) = m * σ ^ 2 := by
      rw [sum_integral_sq_coord_eq measurable_hostRV hintS, integral_norm_sq_hostRV]
    have hsum_U : (∑ i : Fin m, ∫ ω, (inputRV enc ω i) ^ 2 ∂μ) ≤ m * P := by
      rw [sum_integral_sq_coord_eq (measurable_inputRV henc) hintU, ← avgPower_def]
      exact hpow
    calc 2 * |sampleCorr m M σ enc|
        ≤ 2 * ((m : ℝ)⁻¹ * ∑ i : Fin m, |∫ ω, hostRV ω i * inputRV enc ω i ∂μ|) := by linarith
      _ ≤ 2 * ((m : ℝ)⁻¹ * ∑ i : Fin m,
            ((t * ∫ ω, (hostRV ω i) ^ 2 ∂μ + t⁻¹ * ∫ ω, (inputRV enc ω i) ^ 2 ∂μ) / 2)) := by
          gcongr with i _; exact h_int_le i
      _ = (m : ℝ)⁻¹ * (t * (∑ i : Fin m, ∫ ω, (hostRV ω i) ^ 2 ∂μ) +
            t⁻¹ * (∑ i : Fin m, ∫ ω, (inputRV enc ω i) ^ 2 ∂μ)) := by
          rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
      _ ≤ (m : ℝ)⁻¹ * (t * (m * σ ^ 2) + t⁻¹ * (m * P)) := by rw [hsum_S]; gcongr
      _ = t * σ ^ 2 + t⁻¹ * P := by field_simp [hm_pos.ne']
  have hbound := amgm_abs_mul_bound (sq_nonneg σ) hP h_amgm
  rwa [Real.sqrt_sq hσ.le] at hbound

private lemma avg_modifiedHost_sq_le {m M : ℕ} [NeZero M] (hm : 1 ≤ m) {σ P : ℝ}
    {enc : Encoder m M} (henc : Measurable enc)
    (hintU : Integrable (fun ω ↦ ‖inputRV enc ω‖ ^ 2) (experimentMeasure m M σ))
    (hpow : avgPower m M σ enc ≤ m * P) :
    (m : ℝ)⁻¹ * ∑ i : Fin m, ∫ ω, (modifiedHostRV enc ω i) ^ 2 ∂(experimentMeasure m M σ) ≤
      σ ^ 2 + P + 2 * sampleCorr m M σ enc := by
  let μ := experimentMeasure m M σ
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hintS := integrable_norm_sq_hostRV m M σ
  have hS_coord := integrable_sq_coord measurable_hostRV hintS
  have hU_coord := integrable_sq_coord (measurable_inputRV henc) hintU
  have hSU_coord : ∀ i : Fin m, Integrable (fun ω ↦ hostRV ω i * inputRV enc ω i) μ :=
    fun i ↦ integrable_mul_of_integrable_sq (measurable_coord_hostRV i)
      (measurable_coord_inputRV henc i) (hS_coord i) (hU_coord i)
  have hcoord : ∀ i : Fin m,
      ∫ ω, (modifiedHostRV enc ω i) ^ 2 ∂μ =
        ∫ ω, (hostRV ω i) ^ 2 ∂μ + ∫ ω, (inputRV enc ω i) ^ 2 ∂μ +
          2 * ∫ ω, hostRV ω i * inputRV enc ω i ∂μ := fun i ↦ by
    have hexp : (fun ω ↦ (modifiedHostRV enc ω i) ^ 2) =
        fun ω ↦ ((hostRV ω i) ^ 2 + (inputRV enc ω i) ^ 2) +
          2 * (hostRV ω i * inputRV enc ω i) := by
      ext ω
      have hadd : modifiedHostRV enc ω i = hostRV ω i + inputRV enc ω i := by
        simp [modifiedHostRV_apply, hostRV_apply, inputRV_apply]
      rw [hadd]; ring
    have hadd1 := integral_add ((hS_coord i).add (hU_coord i)) ((hSU_coord i).const_mul 2)
    have hadd2 := integral_add (hS_coord i) (hU_coord i)
    simp only [Pi.add_apply, integral_const_mul] at hadd1 hadd2
    rw [hexp, hadd1, hadd2]
  have hsum_eq :
      (∑ i : Fin m, ∫ ω, (modifiedHostRV enc ω i) ^ 2 ∂μ) =
        ∑ i : Fin m,
          (∫ ω, (hostRV ω i) ^ 2 ∂μ + ∫ ω, (inputRV enc ω i) ^ 2 ∂μ +
            2 * ∫ ω, hostRV ω i * inputRV enc ω i ∂μ) :=
    Finset.sum_congr rfl fun i _ ↦ hcoord i
  change (m : ℝ)⁻¹ * (∑ i : Fin m, ∫ ω, (modifiedHostRV enc ω i) ^ 2 ∂μ) ≤ _
  rw [hsum_eq, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_integral_sq_coord_eq measurable_hostRV hintS, integral_norm_sq_hostRV,
    sum_integral_sq_coord_eq (measurable_inputRV henc) hintU, ← avgPower_def, sampleCorr]
  have hU_le : (m : ℝ)⁻¹ * avgPower m M σ enc ≤ P := by rw [inv_mul_le_iff₀ hm_pos]; exact hpow
  have hS_eq : (m : ℝ)⁻¹ * (m * σ ^ 2) = σ ^ 2 := by field_simp [hm_pos.ne']
  linarith

/-- Triangle and second-moment upper bound on the average squared error
`m⁻¹ ∑_i 𝔼[(S_i - γ Xhat_i)^2]` in terms of `sampleCorr` and `blockMSE`. -/
lemma avg_linComb_sq_le {m M : ℕ} [NeZero M] (hm : 1 ≤ m) {σ P : ℝ}
    {enc : Encoder m M} {dec : Decoder m M} (henc : Measurable enc) (hdec : Measurable dec)
    (hintU : Integrable (fun ω ↦ ‖inputRV enc ω‖ ^ 2) (experimentMeasure m M σ))
    (hintD : Integrable (fun ω ↦ ‖modifiedHostRV enc ω - decodedHostRV enc dec ω‖ ^ 2)
      (experimentMeasure m M σ))
    (hpow : avgPower m M σ enc ≤ m * P) (γ : ℝ) :
    Real.sqrt ((m : ℝ)⁻¹ * ∑ i : Fin m,
        ∫ ω, (hostRV ω i - γ * decodedHostRV enc dec ω i) ^ 2 ∂(experimentMeasure m M σ)) ≤
      Real.sqrt ((1 - γ) ^ 2 * σ ^ 2 + γ ^ 2 * P - 2 * γ * (1 - γ) * sampleCorr m M σ enc) +
        |γ| * Real.sqrt (blockMSE m M σ enc dec) := by
  let μ := experimentMeasure m M σ
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hintS := integrable_norm_sq_hostRV m M σ
  have hintX := integrable_norm_sq_modifiedHostRV henc hintU
  have hintXhat := integrable_norm_sq_decodedHostRV henc hdec hintX hintD
  have hS_coord := integrable_sq_coord measurable_hostRV hintS
  have hU_coord := integrable_sq_coord (measurable_inputRV henc) hintU
  have hX_coord := integrable_sq_coord (measurable_modifiedHostRV henc) hintX
  have hXhat_coord := integrable_sq_coord (measurable_decodedHostRV henc hdec) hintXhat
  have hA_coord : ∀ i : Fin m,
      Integrable (fun ω ↦ ((1 - γ) * hostRV ω i - γ * inputRV enc ω i) ^ 2) μ := fun i ↦ by
    refine integrable_sub_sq_of_integrable_sq
      (measurable_const.mul (measurable_coord_hostRV i))
      (measurable_const.mul (measurable_coord_inputRV henc i)) ?_ ?_
    · have h1 : (fun ω : (Fin M × EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin m) ↦
          ((1 - γ) * hostRV ω i) ^ 2) = fun ω ↦ (1 - γ) ^ 2 * (hostRV ω i) ^ 2 := by
        ext ω; ring
      rw [h1]; exact (hS_coord i).const_mul _
    · have h1 : (fun ω : (Fin M × EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin m) ↦
          (γ * inputRV enc ω i) ^ 2) = fun ω ↦ γ ^ 2 * (inputRV enc ω i) ^ 2 := by
        ext ω; ring
      rw [h1]; exact (hU_coord i).const_mul _
  have hB_coord : ∀ i : Fin m,
      Integrable (fun ω ↦ (-γ * (decodedHostRV enc dec ω i - modifiedHostRV enc ω i)) ^ 2) μ :=
    fun i ↦ by
      have heq : (fun ω : (Fin M × EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin m) ↦
            (-γ * (decodedHostRV enc dec ω i - modifiedHostRV enc ω i)) ^ 2) =
          fun ω ↦ γ ^ 2 * (modifiedHostRV enc ω i - decodedHostRV enc dec ω i) ^ 2 := by
        ext ω; ring
      rw [heq]
      exact (integrable_sub_sq_of_integrable_sq (measurable_coord_modifiedHostRV henc i)
        (measurable_coord_decodedHostRV henc hdec i) (hX_coord i) (hXhat_coord i)).const_mul _
  have hLHS_coord : ∀ i : Fin m,
      Integrable (fun ω ↦ (hostRV ω i - γ * decodedHostRV enc dec ω i) ^ 2) μ := fun i ↦ by
    refine integrable_sub_sq_of_integrable_sq (measurable_coord_hostRV i)
      (measurable_const.mul (measurable_coord_decodedHostRV henc hdec i)) (hS_coord i) ?_
    have h1 : (fun ω : (Fin M × EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin m) ↦
        (γ * decodedHostRV enc dec ω i) ^ 2) =
        fun ω ↦ γ ^ 2 * (decodedHostRV enc dec ω i) ^ 2 := by
      ext ω; ring
    rw [h1]; exact (hXhat_coord i).const_mul _
  let a_term := (m : ℝ)⁻¹ * ∑ i : Fin m,
    ∫ ω, ((1 - γ) * hostRV ω i - γ * inputRV enc ω i) ^ 2 ∂μ
  let b_term := (m : ℝ)⁻¹ * ∑ i : Fin m,
    ∫ ω, (-γ * (decodedHostRV enc dec ω i - modifiedHostRV enc ω i)) ^ 2 ∂μ
  let τ := (m : ℝ)⁻¹ * ∑ i : Fin m,
    ∫ ω, (hostRV ω i - γ * decodedHostRV enc dec ω i) ^ 2 ∂μ
  have ha_nn : 0 ≤ a_term := mul_nonneg (inv_nonneg.mpr hm_pos.le)
    (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
  have hb_nn : 0 ≤ b_term := mul_nonneg (inv_nonneg.mpr hm_pos.le)
    (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
  have h_amgm : ∀ t : ℝ, 0 < t → τ ≤ (1 + t) * a_term + (1 + t⁻¹) * b_term := fun t ht ↦ by
    have hpt : ∀ (i : Fin m) ω,
        (hostRV ω i - γ * decodedHostRV enc dec ω i) ^ 2 ≤
          (1 + t) * ((1 - γ) * hostRV ω i - γ * inputRV enc ω i) ^ 2 +
            (1 + t⁻¹) * (-γ * (decodedHostRV enc dec ω i - modifiedHostRV enc ω i)) ^ 2 :=
      fun i ω ↦ by
        set x := (1 - γ) * hostRV ω i - γ * inputRV enc ω i
        set y := -γ * (decodedHostRV enc dec ω i - modifiedHostRV enc ω i)
        have hxy : hostRV ω i - γ * decodedHostRV enc dec ω i = x + y := by
          have hmod : modifiedHostRV enc ω i = hostRV ω i + inputRV enc ω i := by
            simp [modifiedHostRV_apply, hostRV_apply, inputRV_apply]
          dsimp only [x, y]; rw [hmod]; ring
        rw [hxy]
        have hsq : 0 ≤ (Real.sqrt t * x - (Real.sqrt t)⁻¹ * y) ^ 2 := sq_nonneg _
        have ht_sq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
        have hinv_sq : (Real.sqrt t)⁻¹ ^ 2 = t⁻¹ := by rw [inv_pow, ht_sq]
        have hcancel : Real.sqrt t * (Real.sqrt t)⁻¹ = 1 :=
          mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr ht)
        nlinarith
    have h_int : ∀ i : Fin m,
        ∫ ω, (hostRV ω i - γ * decodedHostRV enc dec ω i) ^ 2 ∂μ ≤
          (1 + t) * ∫ ω, ((1 - γ) * hostRV ω i - γ * inputRV enc ω i) ^ 2 ∂μ +
            (1 + t⁻¹) *
              ∫ ω, (-γ * (decodedHostRV enc dec ω i - modifiedHostRV enc ω i)) ^ 2 ∂μ :=
      fun i ↦ by
        have h1 := integral_mono (hLHS_coord i)
          (((hA_coord i).const_mul (1 + t)).add ((hB_coord i).const_mul (1 + t⁻¹))) (hpt i)
        have hadd := integral_add ((hA_coord i).const_mul (1 + t))
          ((hB_coord i).const_mul (1 + t⁻¹))
        simp only [Pi.add_apply, integral_const_mul] at h1 hadd
        linarith
    dsimp only [τ, a_term, b_term]
    calc (m : ℝ)⁻¹ * ∑ i : Fin m, ∫ ω, (hostRV ω i - γ * decodedHostRV enc dec ω i) ^ 2 ∂μ
        ≤ (m : ℝ)⁻¹ * ∑ i : Fin m,
            ((1 + t) * ∫ ω, ((1 - γ) * hostRV ω i - γ * inputRV enc ω i) ^ 2 ∂μ +
              (1 + t⁻¹) *
                ∫ ω, (-γ * (decodedHostRV enc dec ω i - modifiedHostRV enc ω i)) ^ 2 ∂μ) := by
          gcongr with i _; exact h_int i
      _ = (1 + t) * ((m : ℝ)⁻¹ * ∑ i : Fin m,
              ∫ ω, ((1 - γ) * hostRV ω i - γ * inputRV enc ω i) ^ 2 ∂μ) +
            (1 + t⁻¹) * ((m : ℝ)⁻¹ * ∑ i : Fin m,
              ∫ ω, (-γ * (decodedHostRV enc dec ω i - modifiedHostRV enc ω i)) ^ 2 ∂μ) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
  have ha_le :
      a_term ≤ (1 - γ) ^ 2 * σ ^ 2 + γ ^ 2 * P - 2 * γ * (1 - γ) * sampleCorr m M σ enc := by
    have hSU_coord : ∀ i : Fin m, Integrable (fun ω ↦ hostRV ω i * inputRV enc ω i) μ :=
      fun i ↦ integrable_mul_of_integrable_sq (measurable_coord_hostRV i)
        (measurable_coord_inputRV henc i) (hS_coord i) (hU_coord i)
    have hcoord_a : ∀ i : Fin m,
        ∫ ω, ((1 - γ) * hostRV ω i - γ * inputRV enc ω i) ^ 2 ∂μ =
          (1 - γ) ^ 2 * ∫ ω, (hostRV ω i) ^ 2 ∂μ + γ ^ 2 * ∫ ω, (inputRV enc ω i) ^ 2 ∂μ -
            2 * γ * (1 - γ) * ∫ ω, hostRV ω i * inputRV enc ω i ∂μ := fun i ↦ by
      have hexp : (fun ω ↦ ((1 - γ) * hostRV ω i - γ * inputRV enc ω i) ^ 2) =
          fun ω ↦ ((1 - γ) ^ 2 * (hostRV ω i) ^ 2 + γ ^ 2 * (inputRV enc ω i) ^ 2) -
            (2 * γ * (1 - γ)) * (hostRV ω i * inputRV enc ω i) := by
        ext ω; ring
      have hsub := integral_sub (((hS_coord i).const_mul ((1 - γ) ^ 2)).add
          ((hU_coord i).const_mul (γ ^ 2))) ((hSU_coord i).const_mul (2 * γ * (1 - γ)))
      have hadd := integral_add ((hS_coord i).const_mul ((1 - γ) ^ 2))
        ((hU_coord i).const_mul (γ ^ 2))
      simp only [Pi.add_apply, integral_const_mul] at hsub hadd
      rw [hexp, hsub, hadd]
    have ha_eq :
        a_term = (1 - γ) ^ 2 * σ ^ 2 + γ ^ 2 * ((m : ℝ)⁻¹ * avgPower m M σ enc) -
          2 * γ * (1 - γ) * sampleCorr m M σ enc := by
      dsimp only [a_term]
      simp_rw [hcoord_a, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [sum_integral_sq_coord_eq measurable_hostRV hintS, integral_norm_sq_hostRV,
        sum_integral_sq_coord_eq (measurable_inputRV henc) hintU, ← avgPower_def, sampleCorr]
      have hS_cancel : (m : ℝ)⁻¹ * ((1 - γ) ^ 2 * (m * σ ^ 2)) = (1 - γ) ^ 2 * σ ^ 2 := by
        field_simp [hm_pos.ne']
      linarith
    rw [ha_eq]
    have hU_le : (m : ℝ)⁻¹ * avgPower m M σ enc ≤ P := by rw [inv_mul_le_iff₀ hm_pos]; exact hpow
    nlinarith [sq_nonneg γ]
  have hb_eq : b_term = γ ^ 2 * blockMSE m M σ enc dec := by
    have hcoord_b : ∀ i : Fin m,
        ∫ ω, (-γ * (decodedHostRV enc dec ω i - modifiedHostRV enc ω i)) ^ 2 ∂μ =
          γ ^ 2 * ∫ ω, ((modifiedHostRV enc - decodedHostRV enc dec) ω i) ^ 2 ∂μ := fun i ↦ by
      have hexp : (fun ω ↦ (-γ * (decodedHostRV enc dec ω i - modifiedHostRV enc ω i)) ^ 2) =
          fun ω ↦ γ ^ 2 * ((modifiedHostRV enc - decodedHostRV enc dec) ω i) ^ 2 := by
        ext ω
        have hsub : (modifiedHostRV enc - decodedHostRV enc dec) ω i =
            modifiedHostRV enc ω i - decodedHostRV enc dec ω i := rfl
        rw [hsub]; ring
      rw [hexp, integral_const_mul]
    dsimp only [b_term]
    simp_rw [hcoord_b, ← Finset.mul_sum]
    have hdiff_meas : Measurable (modifiedHostRV enc - decodedHostRV enc dec) :=
      (measurable_modifiedHostRV henc).sub (measurable_decodedHostRV henc hdec)
    rw [sum_integral_sq_coord_eq hdiff_meas hintD, blockMSE_def]
    simp only [Pi.sub_apply]
    ring
  have h1 := amgm_sq_sum_bound ha_nn hb_nn h_amgm
  have h2 : Real.sqrt a_term ≤
      Real.sqrt ((1 - γ) ^ 2 * σ ^ 2 + γ ^ 2 * P - 2 * γ * (1 - γ) * sampleCorr m M σ enc) :=
    Real.sqrt_le_sqrt ha_le
  have h3 : Real.sqrt b_term = |γ| * Real.sqrt (blockMSE m M σ enc dec) := by
    rw [hb_eq, Real.sqrt_mul (sq_nonneg γ), Real.sqrt_sq_eq_abs]
  linarith

end SecondMomentIdentities

/-! ### Mutual information chain rules and independent-source superadditivity -/

section MutualInfoChainRules

private lemma klDiv_map_measurableEquiv {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (e : X ≃ᵐ Y) :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  refine le_antisymm (klDiv_map_le μ ν e.measurable) ?_
  have h := klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable
  rwa [MeasurableEquiv.map_symm_map, MeasurableEquiv.map_symm_map] at h

private lemma map_compProd_id_prodMap {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (μ : Measure α) [SFinite μ] (κ : Kernel α β) [IsMarkovKernel κ]
    {f : β → γ} (hf : Measurable f) :
    (μ ⊗ₘ κ).map (Prod.map id f) = μ ⊗ₘ (κ.map f) := by
  have : IsMarkovKernel (κ.map f) := Kernel.IsMarkovKernel.map κ hf
  ext s hs
  rw [Measure.map_apply (measurable_id.prodMap hf) hs,
    Measure.compProd_apply ((measurable_id.prodMap hf) hs), Measure.compProd_apply hs]
  refine lintegral_congr fun a ↦ ?_
  rw [Kernel.map_apply' κ hf a (measurable_prodMk_left hs)]
  rfl

private lemma mutualInfoRV_add_mutualInfoRV_le_prod {Ω α β γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    [StandardBorelSpace α] [Nonempty α] [StandardBorelSpace γ] [Nonempty γ]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {A : Ω → α} {B : Ω → β} {C : Ω → γ}
    (hA : Measurable A) (hB : Measurable B) (hC : Measurable C)
    (hindep : A ⟂ᵢ[P] B) :
    mutualInfoRV A C P + mutualInfoRV B C P ≤ mutualInfoRV (fun ω ↦ (A ω, B ω)) C P := by
  let μA := P.map A
  let μB := P.map B
  let μC := P.map C
  let ρ : Measure (β × (α × γ)) := P.map (fun ω ↦ (B ω, (A ω, C ω)))
  let σ : Measure (β × (α × γ)) := μB.prod (μA.prod μC)
  have hρ_fst : ρ.fst = μB := by
    rw [Measure.fst, Measure.map_map measurable_fst (hB.prodMk (hA.prodMk hC))]; rfl
  have hρ_snd : ρ.snd = P.map (fun ω ↦ (A ω, C ω)) := by
    rw [Measure.snd, Measure.map_map measurable_snd (hB.prodMk (hA.prodMk hC))]; rfl
  have hσ_fst : σ.fst = μB := Measure.fst_prod
  have hkl_tot : klDiv ρ σ = mutualInfoRV (fun ω ↦ (A ω, B ω)) C P := by
    let e : (α × β) × γ ≃ᵐ β × (α × γ) :=
      ((MeasurableEquiv.prodComm (α := α) (β := β)).prodCongr (MeasurableEquiv.refl γ)).trans
        (MeasurableEquiv.prodAssoc (α := β) (β := α) (γ := γ))
    have hAB : P.map (fun ω ↦ (A ω, B ω)) = μA.prod μB :=
      (indepFun_iff_map_prod_eq_prod_map_map hA.aemeasurable hB.aemeasurable).mp hindep
    have hmap1 : (P.map (fun ω ↦ ((A ω, B ω), C ω))).map e = ρ := by
      rw [Measure.map_map e.measurable ((hA.prodMk hB).prodMk hC)]; rfl
    have hmap2 : ((P.map (fun ω ↦ (A ω, B ω))).prod μC).map e = σ := by
      rw [hAB]
      have hcomm : (μA.prod μB).map (MeasurableEquiv.prodComm (α := α) (β := β)) = μB.prod μA := by
        simpa [MeasurableEquiv.prodComm] using Measure.prod_swap (μ := μA) (ν := μB)
      have hassoc : ((μB.prod μA).prod μC).map
          (MeasurableEquiv.prodAssoc (α := β) (β := α) (γ := γ)) = μB.prod (μA.prod μC) :=
        Measure.prodAssoc_prod
      have hcoe : (⇑((MeasurableEquiv.prodComm (α := α) (β := β)).prodCongr
          (MeasurableEquiv.refl γ))) =
          Prod.map (MeasurableEquiv.prodComm (α := α) (β := β)) id := rfl
      have hcomp_eq : (((μA.prod μB).prod μC).map
          ((MeasurableEquiv.prodComm (α := α) (β := β)).prodCongr
            (MeasurableEquiv.refl γ))).map
          (MeasurableEquiv.prodAssoc (α := β) (β := α) (γ := γ)) =
          ((μA.prod μB).prod μC).map e := by
        rw [hcoe, Measure.map_map (MeasurableEquiv.prodAssoc (α := β) (β := α) (γ := γ)).measurable
          ((MeasurableEquiv.prodComm (α := α) (β := β)).measurable.prodMap measurable_id)]
        rfl
      have hstep1 : ((μA.prod μB).prod μC).map
          ((MeasurableEquiv.prodComm (α := α) (β := β)).prodCongr (MeasurableEquiv.refl γ)) =
          (μB.prod μA).prod μC := by
        rw [hcoe]
        refine (Measure.prod_eq fun u v hu hv ↦ ?_).symm
        have hpre :
            (Prod.map (⇑(MeasurableEquiv.prodComm (α := α) (β := β))) id ⁻¹' (u ×ˢ v)) =
              ((MeasurableEquiv.prodComm (α := α) (β := β)) ⁻¹' u) ×ˢ v := rfl
        rw [Measure.map_apply ((MeasurableEquiv.prodComm (α := α) (β := β)).measurable.prodMap
            measurable_id) (hu.prod hv), hpre, Measure.prod_prod (μ := μA.prod μB) (ν := μC),
          ← hcomm, Measure.map_apply (MeasurableEquiv.prodComm (α := α) (β := β)).measurable hu]
      rw [← hcomp_eq, hstep1, hassoc]
    have hfst1 : (P.map (fun ω ↦ ((A ω, B ω), C ω))).fst = P.map (fun ω ↦ (A ω, B ω)) := by
      rw [Measure.fst, Measure.map_map measurable_fst ((hA.prodMk hB).prodMk hC)]; rfl
    have hsnd1 : (P.map (fun ω ↦ ((A ω, B ω), C ω))).snd = μC := by
      rw [Measure.snd, Measure.map_map measurable_snd ((hA.prodMk hB).prodMk hC)]; rfl
    rw [← hmap1, ← hmap2, klDiv_map_measurableEquiv _ _ e, mutualInfoRV_def,
      klDiv_prod_eq_mutualInfo_add, hfst1, hsnd1, klDiv_self, klDiv_self, add_zero, add_zero]
  have hσ_cond : σ.condKernel =ᵐ[μB] Kernel.const β (μA.prod μC) := by
    have hdis : σ = σ.fst ⊗ₘ Kernel.const β (μA.prod μC) := by rw [hσ_fst, Measure.compProd_const]
    have heq := ProbabilityTheory.eq_condKernel_of_measure_eq_compProd
      (Kernel.const β (μA.prod μC)) hdis
    rw [hσ_fst] at heq
    filter_upwards [heq] with b hb using hb.symm
  let πBC : Measure (β × γ) := P.map (fun ω ↦ (B ω, C ω))
  have hπBC_fst : πBC.fst = μB := by
    rw [Measure.fst, Measure.map_map measurable_fst (hB.prodMk hC)]; rfl
  have hπBC_snd : πBC.snd = μC := by
    rw [Measure.snd, Measure.map_map measurable_snd (hB.prodMk hC)]; rfl
  have hdis_πBC : πBC = πBC.fst ⊗ₘ (ρ.condKernel.map Prod.snd) := by
    rw [hπBC_fst, ← hρ_fst]
    have hproj : ρ.map (Prod.map id Prod.snd) = πBC := by
      rw [Measure.map_map (measurable_id.prodMap measurable_snd) (hB.prodMk (hA.prodMk hC))]; rfl
    rw [← hproj]
    conv_lhs => rw [← ρ.disintegrate ρ.condKernel]
    exact map_compProd_id_prodMap ρ.fst ρ.condKernel measurable_snd
  have : IsMarkovKernel (ρ.condKernel.map Prod.snd) :=
    Kernel.IsMarkovKernel.map ρ.condKernel measurable_snd
  have hρ_snd_cond : ∀ᵐ b ∂μB, (ρ.condKernel b).snd = πBC.condKernel b := by
    have heq := ProbabilityTheory.eq_condKernel_of_measure_eq_compProd
      (ρ.condKernel.map Prod.snd) hdis_πBC
    rw [hπBC_fst] at heq
    filter_upwards [heq] with b hb
    rw [Measure.snd, ← Kernel.map_apply _ measurable_snd, hb]
  let η : Kernel β (α × γ) := Kernel.const β μA ×ₖ πBC.condKernel
  have : IsMarkovKernel η := Kernel.IsMarkovKernel.prod _ _
  have hρ_comp : ρ.condKernel ∘ₘ μB = P.map (fun ω ↦ (A ω, C ω)) := by
    rw [← hρ_fst, ← Measure.snd_compProd, ρ.disintegrate ρ.condKernel, hρ_snd]
  have hη_comp : η ∘ₘ μB = μA.prod μC := by
    refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
    rw [Measure.bind_apply (hs.prod ht) η.aemeasurable]
    have hpt : ∀ b : β, η b (s ×ˢ t) = μA s * πBC.condKernel b t := fun b ↦ by
      rw [Kernel.prod_apply_prod, Kernel.const_apply]
    simp_rw [hpt, lintegral_const_mul _ (Kernel.measurable_coe πBC.condKernel ht)]
    congr 1
    rw [← hπBC_fst]
    have hdis := πBC.disintegrate πBC.condKernel
    have hsnd_eq : πBC.snd t = (πBC.fst ⊗ₘ πBC.condKernel) (Set.univ ×ˢ t) := by
      rw [hdis, Measure.snd_apply ht, Set.univ_prod]
    rw [hπBC_snd] at hsnd_eq
    rw [hsnd_eq, Measure.compProd_apply (MeasurableSet.univ.prod ht)]
    refine lintegral_congr fun b ↦ ?_
    congr 1; ext c; simp
  have hAC_le : mutualInfoRV A C P ≤ ∫⁻ b, klDiv (ρ.condKernel b) (η b) ∂μB := by
    have hπAC_fst : (P.map (fun ω ↦ (A ω, C ω))).fst = μA := by
      rw [Measure.fst, Measure.map_map measurable_fst (hA.prodMk hC)]; rfl
    have hπAC_snd : (P.map (fun ω ↦ (A ω, C ω))).snd = μC := by
      rw [Measure.snd, Measure.map_map measurable_snd (hA.prodMk hC)]; rfl
    rw [mutualInfoRV_def, mutualInfo_def, hπAC_fst, hπAC_snd, ← hρ_comp, ← hη_comp]
    exact klDiv_comp_same_le_lintegral
  have hBC_eq : mutualInfoRV B C P = ∫⁻ b, klDiv (πBC.condKernel b) μC ∂μB := by
    let σBC : Measure (β × γ) := μB.prod μC
    have hσBC_fst : σBC.fst = μB := Measure.fst_prod
    have hσBC_cond : σBC.condKernel =ᵐ[μB] Kernel.const β μC := by
      have hdis : σBC = σBC.fst ⊗ₘ Kernel.const β μC := by rw [hσBC_fst, Measure.compProd_const]
      have heq := ProbabilityTheory.eq_condKernel_of_measure_eq_compProd
        (Kernel.const β μC) hdis
      rw [hσBC_fst] at heq
      filter_upwards [heq] with b hb using hb.symm
    rw [mutualInfoRV_def, mutualInfo_def, hπBC_fst, hπBC_snd]
    change klDiv πBC σBC = _
    rw [TauCeti.klDiv_eq_klDiv_fst_add_lintegral_condKernel, hπBC_fst, hσBC_fst, klDiv_self,
      zero_add]
    refine lintegral_congr_ae ?_
    filter_upwards [hσBC_cond] with b hb
    rw [hb, Kernel.const_apply]
  have hae_split : ∀ᵐ b ∂μB,
      klDiv (ρ.condKernel b) (σ.condKernel b) =
        klDiv (ρ.condKernel b) (η b) + klDiv (πBC.condKernel b) μC := by
    filter_upwards [hσ_cond, hρ_snd_cond] with b hb_σ hb_snd
    have : IsProbabilityMeasure (ρ.condKernel b) := IsMarkovKernel.isProbabilityMeasure b
    have : IsProbabilityMeasure (πBC.condKernel b) := IsMarkovKernel.isProbabilityMeasure b
    rw [hb_σ, Kernel.const_apply, klDiv_prod_eq_mutualInfo_add, hb_snd]
    have hη_b : η b = μA.prod (πBC.condKernel b) := by rw [Kernel.prod_apply, Kernel.const_apply]
    rw [hη_b, klDiv_prod_eq_mutualInfo_add, hb_snd, klDiv_self, add_zero]
  rw [← hkl_tot, TauCeti.klDiv_eq_klDiv_fst_add_lintegral_condKernel, hρ_fst, hσ_fst, klDiv_self,
    zero_add, lintegral_congr_ae hae_split,
    lintegral_add_left (Kernel.measurable_klDiv ρ.condKernel η), hBC_eq]
  exact add_le_add_left hAC_le _

private lemma sum_mutualInfoRV_coord_le {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] [StandardBorelSpace α] [Nonempty α]
    [StandardBorelSpace β] [Nonempty β]
    {P : Measure Ω} [IsProbabilityMeasure P] :
    ∀ {n : ℕ} {S : Fin n → Ω → α} {Y : Fin n → Ω → β},
      (∀ i, Measurable (S i)) → (∀ i, Measurable (Y i)) → iIndepFun S P →
      (∑ i : Fin n, mutualInfoRV (S i) (Y i) P) ≤
        mutualInfoRV (fun ω i ↦ S i ω) (fun ω i ↦ Y i ω) P
  | 0, _, _, _, _, _ => by simp
  | n + 1, S, Y, hS, hY, hindep => by
    rw [Fin.sum_univ_succ]
    let eS : (Fin (n + 1) → α) ≃ᵐ α × (Fin n → α) :=
      MeasurableEquiv.piFinSuccAbove (fun _ ↦ α) 0
    let eY : (Fin (n + 1) → β) ≃ᵐ β × (Fin n → β) :=
      MeasurableEquiv.piFinSuccAbove (fun _ ↦ β) 0
    have hmap_eq :
        mutualInfoRV (fun ω i ↦ S i ω) (fun ω i ↦ Y i ω) P =
          mutualInfoRV (fun ω ↦ (S 0 ω, fun j : Fin n ↦ S j.succ ω))
            (fun ω ↦ (Y 0 ω, fun j : Fin n ↦ Y j.succ ω)) P := by
      rw [mutualInfoRV_def, mutualInfoRV_def]
      change mutualInfo (P.map (fun ω ↦ (fun i ↦ S i ω, fun i ↦ Y i ω))) =
        mutualInfo (P.map (fun ω ↦ (eS (fun i ↦ S i ω), eY (fun i ↦ Y i ω))))
      have heS : P.map (fun ω ↦ eS (fun i ↦ S i ω)) = (P.map (fun ω i ↦ S i ω)).map eS :=
        (Measure.map_map eS.measurable (measurable_pi_iff.mpr hS)).symm
      have heY : P.map (fun ω ↦ eY (fun i ↦ Y i ω)) = (P.map (fun ω i ↦ Y i ω)).map eY :=
        (Measure.map_map eY.measurable (measurable_pi_iff.mpr hY)).symm
      have h1 : (P.map (fun ω ↦ (fun i ↦ S i ω, fun i ↦ Y i ω))).map (eS.prodCongr eY) =
          P.map (fun ω ↦ (eS (fun i ↦ S i ω), eY (fun i ↦ Y i ω))) := by
        rw [Measure.map_map (eS.prodCongr eY).measurable
          ((measurable_pi_iff.mpr hS).prodMk (measurable_pi_iff.mpr hY))]; rfl
      have h2 : ((P.map (fun ω i ↦ S i ω)).prod (P.map (fun ω i ↦ Y i ω))).map
          (eS.prodCongr eY) =
          (P.map (fun ω ↦ eS (fun i ↦ S i ω))).prod (P.map (fun ω ↦ eY (fun i ↦ Y i ω))) := by
        refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
        have hpre : (⇑(eS.prodCongr eY) ⁻¹' (s ×ˢ t)) = (eS ⁻¹' s) ×ˢ (eY ⁻¹' t) := rfl
        rw [Measure.map_apply (eS.prodCongr eY).measurable (hs.prod ht), heS, heY,
          Measure.map_apply eS.measurable hs, Measure.map_apply eY.measurable ht, hpre]
        exact Measure.prod_prod (eS ⁻¹' s) (eY ⁻¹' t)
      have hfst_0 : (P.map (fun ω ↦ (fun i ↦ S i ω, fun i ↦ Y i ω))).fst =
          P.map (fun ω i ↦ S i ω) := by
        rw [Measure.fst, Measure.map_map measurable_fst
          ((measurable_pi_iff.mpr hS).prodMk (measurable_pi_iff.mpr hY))]; rfl
      have hsnd_0 : (P.map (fun ω ↦ (fun i ↦ S i ω, fun i ↦ Y i ω))).snd =
          P.map (fun ω i ↦ Y i ω) := by
        rw [Measure.snd, Measure.map_map measurable_snd
          ((measurable_pi_iff.mpr hS).prodMk (measurable_pi_iff.mpr hY))]; rfl
      have hS_me : Measurable (fun ω ↦ eS (fun i ↦ S i ω)) :=
        eS.measurable.comp (measurable_pi_iff.mpr hS)
      have hY_me : Measurable (fun ω ↦ eY (fun i ↦ Y i ω)) :=
        eY.measurable.comp (measurable_pi_iff.mpr hY)
      have hfst_e : (P.map (fun ω ↦ (eS (fun i ↦ S i ω), eY (fun i ↦ Y i ω)))).fst =
          P.map (fun ω ↦ eS (fun i ↦ S i ω)) := by
        rw [Measure.fst, Measure.map_map measurable_fst (hS_me.prodMk hY_me)]; rfl
      have hsnd_e : (P.map (fun ω ↦ (eS (fun i ↦ S i ω), eY (fun i ↦ Y i ω)))).snd =
          P.map (fun ω ↦ eY (fun i ↦ Y i ω)) := by
        rw [Measure.snd, Measure.map_map measurable_snd (hS_me.prodMk hY_me)]; rfl
      rw [mutualInfo_def, mutualInfo_def, hfst_0, hsnd_0, hfst_e, hsnd_e, ← h1, ← h2,
        klDiv_map_measurableEquiv _ _ (eS.prodCongr eY)]
    have hS0_tail : (S 0) ⟂ᵢ[P] (fun ω (j : Fin n) ↦ S j.succ ω) := by
      let S₀ : Finset (Fin (n + 1)) := {0}
      let T₀ : Finset (Fin (n + 1)) := Finset.univ.erase 0
      have hdisj : Disjoint S₀ T₀ :=
        Finset.disjoint_singleton_left.mpr (Finset.notMem_erase 0 Finset.univ)
      have hsub := hindep.indepFun_finset S₀ T₀ hdisj hS
      exact hsub.comp (measurable_pi_apply ⟨0, Finset.mem_singleton_self 0⟩)
        (measurable_pi_iff.mpr fun j ↦
          measurable_pi_apply ⟨j.succ, Finset.mem_erase.mpr
            ⟨Fin.succ_ne_zero j, Finset.mem_univ _⟩⟩)
    have htail_indep : iIndepFun (fun (j : Fin n) ω ↦ S j.succ ω) P :=
      hindep.precomp (Fin.succ_injective (n := n))
    have htail_meas : ∀ j : Fin n, Measurable (fun ω ↦ S j.succ ω) := fun j ↦ hS j.succ
    have hYtail_meas : ∀ j : Fin n, Measurable (fun ω ↦ Y j.succ ω) := fun j ↦ hY j.succ
    have hY_all_meas : Measurable (fun ω ↦ (Y 0 ω, fun j : Fin n ↦ Y j.succ ω)) :=
      (hY 0).prodMk (measurable_pi_iff.mpr hYtail_meas)
    have hdpi0 :
        mutualInfoRV (S 0) (Y 0) P ≤
          mutualInfoRV (S 0) (fun ω ↦ (Y 0 ω, fun j : Fin n ↦ Y j.succ ω)) P :=
      mutualInfoRV_comp_le (hS 0).aemeasurable hY_all_meas.aemeasurable measurable_id measurable_fst
    have hdpitail :
        mutualInfoRV (fun ω (j : Fin n) ↦ S j.succ ω) (fun ω (j : Fin n) ↦ Y j.succ ω) P ≤
          mutualInfoRV (fun ω (j : Fin n) ↦ S j.succ ω)
            (fun ω ↦ (Y 0 ω, fun j : Fin n ↦ Y j.succ ω)) P :=
      mutualInfoRV_comp_le (measurable_pi_iff.mpr htail_meas).aemeasurable
        hY_all_meas.aemeasurable measurable_id measurable_snd
    rw [hmap_eq]
    calc mutualInfoRV (S 0) (Y 0) P + ∑ j : Fin n, mutualInfoRV (S j.succ) (Y j.succ) P
        ≤ mutualInfoRV (S 0) (fun ω ↦ (Y 0 ω, fun j : Fin n ↦ Y j.succ ω)) P +
            mutualInfoRV (fun ω (j : Fin n) ↦ S j.succ ω)
              (fun ω ↦ (Y 0 ω, fun j : Fin n ↦ Y j.succ ω)) P :=
          add_le_add hdpi0 ((sum_mutualInfoRV_coord_le htail_meas hYtail_meas htail_indep).trans
            hdpitail)
      _ ≤ mutualInfoRV (fun ω ↦ (S 0 ω, fun j : Fin n ↦ S j.succ ω))
            (fun ω ↦ (Y 0 ω, fun j : Fin n ↦ Y j.succ ω)) P :=
          mutualInfoRV_add_mutualInfoRV_le_prod (hS 0) (measurable_pi_iff.mpr htail_meas)
            hY_all_meas hS0_tail

private lemma mutualInfoRV_indep_left_le {Ω α β γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {A : Ω → α} {B : Ω → β} {C : Ω → γ}
    (hA : Measurable A) (hB : Measurable B) (hC : Measurable C)
    (hindep : A ⟂ᵢ[P] B) :
    mutualInfoRV A (fun ω ↦ (B ω, C ω)) P ≤ mutualInfoRV (fun ω ↦ (A ω, B ω)) C P := by
  let μA := P.map A
  let μB := P.map B
  let μC := P.map C
  have hAB : P.map (fun ω ↦ (A ω, B ω)) = μA.prod μB :=
    (indepFun_iff_map_prod_eq_prod_map_map hA.aemeasurable hB.aemeasurable).mp hindep
  let e : (α × β) × γ ≃ᵐ α × (β × γ) := MeasurableEquiv.prodAssoc (α := α) (β := β) (γ := γ)
  have hmap1 : (P.map (fun ω ↦ ((A ω, B ω), C ω))).map e = P.map (fun ω ↦ (A ω, (B ω, C ω))) := by
    rw [Measure.map_map e.measurable ((hA.prodMk hB).prodMk hC)]; rfl
  have hmap2 : ((P.map (fun ω ↦ (A ω, B ω))).prod μC).map e = μA.prod (μB.prod μC) := by
    rw [hAB]; exact Measure.prodAssoc_prod
  have hfst1 : (P.map (fun ω ↦ ((A ω, B ω), C ω))).fst = P.map (fun ω ↦ (A ω, B ω)) := by
    rw [Measure.fst, Measure.map_map measurable_fst ((hA.prodMk hB).prodMk hC)]; rfl
  have hsnd1 : (P.map (fun ω ↦ ((A ω, B ω), C ω))).snd = μC := by
    rw [Measure.snd, Measure.map_map measurable_snd ((hA.prodMk hB).prodMk hC)]; rfl
  have hfst2 : (P.map (fun ω ↦ (A ω, (B ω, C ω)))).fst = μA := by
    rw [Measure.fst, Measure.map_map measurable_fst (hA.prodMk (hB.prodMk hC))]; rfl
  have hsnd2 : (P.map (fun ω ↦ (A ω, (B ω, C ω)))).snd = P.map (fun ω ↦ (B ω, C ω)) := by
    rw [Measure.snd, Measure.map_map measurable_snd (hA.prodMk (hB.prodMk hC))]; rfl
  have hkl :
      klDiv (P.map (fun ω ↦ (A ω, (B ω, C ω)))) (μA.prod (μB.prod μC)) =
        mutualInfoRV (fun ω ↦ (A ω, B ω)) C P := by
    rw [← hmap1, ← hmap2, klDiv_map_measurableEquiv _ _ e, mutualInfoRV_def,
      klDiv_prod_eq_mutualInfo_add, hfst1, hsnd1, klDiv_self, klDiv_self, add_zero, add_zero]
  rw [← hkl, klDiv_prod_eq_mutualInfo_add, hfst2, hsnd2, klDiv_self, add_zero, ← mutualInfoRV_def]
  exact le_self_add

private lemma indepFun_msgRV_hostRV (m M : ℕ) [NeZero M] (σ : ℝ) :
    IndepFun (msgRV (m := m) (M := M)) (hostRV (m := m) (M := M)) (experimentMeasure m M σ) := by
  rw [indepFun_iff_map_prod_eq_prod_map_map measurable_msgRV.aemeasurable
    measurable_hostRV.aemeasurable, map_msgRV_experimentMeasure, map_hostRV_experimentMeasure]
  exact map_fst_experimentMeasure m M σ

private lemma iIndepFun_hostRV_coord (m M : ℕ) [NeZero M] (σ : ℝ) :
    iIndepFun (fun (i : Fin m) ω ↦ hostRV (m := m) (M := M) ω i) (experimentMeasure m M σ) := by
  let vS : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  rw [iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (measurable_coord_hostRV i).aemeasurable]
  have hpi : (experimentMeasure m M σ).map (fun ω (i : Fin m) ↦ hostRV ω i) =
      Measure.pi fun _ : Fin m ↦ gaussianReal 0 vS := by
    have heq : (fun ω (i : Fin m) ↦ hostRV (m := m) (M := M) ω i) = WithLp.ofLp ∘ hostRV := rfl
    rw [heq, ← Measure.map_map (WithLp.measurable_ofLp 2 _) measurable_hostRV,
      map_hostRV_experimentMeasure]
    exact map_ofLp_iidGaussian m vS
  rw [hpi]
  congr 1
  funext i
  have heval : (fun ω ↦ hostRV (m := m) (M := M) ω i) =
      ((fun f : Fin m → ℝ ↦ f i) ∘ WithLp.ofLp) ∘ hostRV := rfl
  rw [heval, ← Measure.map_map ((measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 _))
    measurable_hostRV, map_hostRV_experimentMeasure]
  exact (map_eval_iidGaussian m vS i).symm

/-- Single-letterization and data-processing inequality
`I(M; Mhat) + ∑_i I(S_i; Xhat_i) ≤ I(M, S^m; Y^m)`. -/
lemma info_processing_chain {m M : ℕ} [NeZero M] {σ : ℝ}
    {enc : Encoder m M} {dec : Decoder m M} (henc : Measurable enc) (hdec : Measurable dec) :
    mutualInfoRV msgRV (decodedMsgRV enc dec) (experimentMeasure m M σ) +
      ∑ i : Fin m, mutualInfoRV (fun ω ↦ hostRV ω i) (fun ω ↦ decodedHostRV enc dec ω i)
        (experimentMeasure m M σ) ≤
      mutualInfoRV (fun ω ↦ (msgRV ω, hostRV ω)) (channelOutputRV enc)
        (experimentMeasure m M σ) := by
  let P := experimentMeasure m M σ
  have hS_coord : ∀ i : Fin m, Measurable (fun ω ↦ hostRV (m := m) (M := M) ω i) :=
    measurable_coord_hostRV
  have hXhat_coord : ∀ i : Fin m, Measurable (fun ω ↦ decodedHostRV enc dec ω i) :=
    measurable_coord_decodedHostRV henc hdec
  have hsum :
      (∑ i : Fin m, mutualInfoRV (fun ω ↦ hostRV ω i) (fun ω ↦ decodedHostRV enc dec ω i) P) ≤
        mutualInfoRV hostRV (decodedHostRV enc dec) P := by
    have h1 := sum_mutualInfoRV_coord_le hS_coord hXhat_coord (iIndepFun_hostRV_coord m M σ)
    let e : (Fin m → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin m) := MeasurableEquiv.toLp 2 (Fin m → ℝ)
    have heS : P.map hostRV = (P.map (fun ω i ↦ hostRV (m := m) (M := M) ω i)).map e :=
      (Measure.map_map e.measurable (measurable_pi_iff.mpr hS_coord)).symm
    have heX : P.map (decodedHostRV enc dec) =
        (P.map (fun ω i ↦ decodedHostRV enc dec ω i)).map e :=
      (Measure.map_map e.measurable (measurable_pi_iff.mpr hXhat_coord)).symm
    have hm1 : (P.map (fun ω ↦ (fun i ↦ hostRV (m := m) (M := M) ω i,
        fun i ↦ decodedHostRV enc dec ω i))).map (e.prodCongr e) =
        P.map (fun ω ↦ (hostRV ω, decodedHostRV enc dec ω)) := by
      rw [Measure.map_map (e.prodCongr e).measurable
        ((measurable_pi_iff.mpr hS_coord).prodMk (measurable_pi_iff.mpr hXhat_coord))]
      rfl
    have hm2 : ((P.map (fun ω i ↦ hostRV (m := m) (M := M) ω i)).prod
        (P.map (fun ω i ↦ decodedHostRV enc dec ω i))).map (e.prodCongr e) =
        (P.map hostRV).prod (P.map (decodedHostRV enc dec)) := by
      refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
      have hpre : (⇑(e.prodCongr e) ⁻¹' (s ×ˢ t)) = (e ⁻¹' s) ×ˢ (e ⁻¹' t) := rfl
      rw [Measure.map_apply (e.prodCongr e).measurable (hs.prod ht), heS, heX,
        Measure.map_apply e.measurable hs, Measure.map_apply e.measurable ht, hpre]
      exact Measure.prod_prod (e ⁻¹' s) (e ⁻¹' t)
    have hfst_0 : (P.map (fun ω ↦ (fun i ↦ hostRV (m := m) (M := M) ω i,
        fun i ↦ decodedHostRV enc dec ω i))).fst =
        P.map (fun ω i ↦ hostRV (m := m) (M := M) ω i) := by
      rw [Measure.fst, Measure.map_map measurable_fst
        ((measurable_pi_iff.mpr hS_coord).prodMk (measurable_pi_iff.mpr hXhat_coord))]; rfl
    have hsnd_0 : (P.map (fun ω ↦ (fun i ↦ hostRV (m := m) (M := M) ω i,
        fun i ↦ decodedHostRV enc dec ω i))).snd =
        P.map (fun ω i ↦ decodedHostRV enc dec ω i) := by
      rw [Measure.snd, Measure.map_map measurable_snd
        ((measurable_pi_iff.mpr hS_coord).prodMk (measurable_pi_iff.mpr hXhat_coord))]; rfl
    have hfst_e : (P.map (fun ω ↦ (hostRV (m := m) (M := M) ω, decodedHostRV enc dec ω))).fst =
        P.map hostRV := by
      rw [Measure.fst, Measure.map_map measurable_fst
        (measurable_hostRV.prodMk (measurable_decodedHostRV henc hdec))]; rfl
    have hsnd_e : (P.map (fun ω ↦ (hostRV (m := m) (M := M) ω, decodedHostRV enc dec ω))).snd =
        P.map (decodedHostRV enc dec) := by
      rw [Measure.snd, Measure.map_map measurable_snd
        (measurable_hostRV.prodMk (measurable_decodedHostRV henc hdec))]; rfl
    rw [mutualInfoRV_def (X := fun ω i ↦ hostRV (m := m) (M := M) ω i)] at h1
    rw [mutualInfoRV_def (X := hostRV), mutualInfo_def, hfst_e, hsnd_e, ← hm1, ← hm2,
      klDiv_map_measurableEquiv _ _ (e.prodCongr e), ← hfst_0, ← hsnd_0, ← mutualInfo_def]
    exact h1
  have hdec_pair :
      Measurable (fun ω ↦ (decodedMsgRV enc dec ω, decodedHostRV enc dec ω)) :=
    (measurable_decodedMsgRV henc hdec).prodMk (measurable_decodedHostRV henc hdec)
  have hdpi_M :
      mutualInfoRV msgRV (decodedMsgRV enc dec) P ≤
        mutualInfoRV msgRV (fun ω ↦ (decodedMsgRV enc dec ω, decodedHostRV enc dec ω)) P :=
    mutualInfoRV_comp_le measurable_msgRV.aemeasurable hdec_pair.aemeasurable
      measurable_id measurable_fst
  have hdpi_S :
      mutualInfoRV hostRV (decodedHostRV enc dec) P ≤
        mutualInfoRV hostRV (fun ω ↦ (decodedMsgRV enc dec ω, decodedHostRV enc dec ω)) P :=
    mutualInfoRV_comp_le measurable_hostRV.aemeasurable hdec_pair.aemeasurable
      measurable_id measurable_snd
  have hsup :
      mutualInfoRV msgRV (fun ω ↦ (decodedMsgRV enc dec ω, decodedHostRV enc dec ω)) P +
        mutualInfoRV hostRV (fun ω ↦ (decodedMsgRV enc dec ω, decodedHostRV enc dec ω)) P ≤
        mutualInfoRV (fun ω ↦ (msgRV ω, hostRV ω))
          (fun ω ↦ (decodedMsgRV enc dec ω, decodedHostRV enc dec ω)) P :=
    mutualInfoRV_add_mutualInfoRV_le_prod measurable_msgRV measurable_hostRV hdec_pair
      (indepFun_msgRV_hostRV m M σ)
  have hdpi_Y :
      mutualInfoRV (fun ω ↦ (msgRV ω, hostRV ω))
          (fun ω ↦ (decodedMsgRV enc dec ω, decodedHostRV enc dec ω)) P ≤
        mutualInfoRV (fun ω ↦ (msgRV ω, hostRV ω)) (channelOutputRV enc) P := by
    have heq : (fun ω ↦ (decodedMsgRV enc dec ω, decodedHostRV enc dec ω)) =
        dec ∘ channelOutputRV enc := by ext ω <;> rfl
    rw [heq]
    exact mutualInfoRV_comp_le (measurable_msgRV.prodMk measurable_hostRV).aemeasurable
      (measurable_channelOutputRV henc).aemeasurable measurable_id hdec
  exact (add_le_add hdpi_M (hsum.trans hdpi_S)).trans (hsup.trans hdpi_Y)

end MutualInfoChainRules

/-! ### AWGN channel mutual-information upper bounds -/

section AWGNUpperBounds

private lemma lintegral_klDiv_gaussianReal_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ}
    (hf_sq : Integrable (fun ω ↦ f ω ^ 2) μ) {v₀ : ℝ≥0} (hv₀ : v₀ ≠ 0) :
    (∫⁻ ω, klDiv (gaussianReal (f ω) 1) (gaussianReal 0 v₀) ∂μ) =
      ENNReal.ofReal (2⁻¹ * (Real.log v₀ + (1 + ∫ ω, f ω ^ 2 ∂μ) / v₀ - 1)) := by
  have hkl : ∀ ω, klDiv (gaussianReal (f ω) 1) (gaussianReal 0 v₀) =
      ENNReal.ofReal (2⁻¹ * (Real.log v₀ + (1 + f ω ^ 2) / v₀ - 1)) := fun ω ↦ by
    have h := klDiv_gaussianReal (f ω) 0 one_ne_zero hv₀
    simpa only [NNReal.coe_one, div_one, sub_zero] using h
  simp_rw [hkl]
  have hnn : ∀ ω, 0 ≤ 2⁻¹ * (Real.log v₀ + (1 + f ω ^ 2) / v₀ - 1) := fun ω ↦ by
    have h' := toReal_klDiv_gaussianReal (f ω) 0 one_ne_zero hv₀
    simp only [NNReal.coe_one, div_one, sub_zero] at h'
    rw [← h']
    exact ENNReal.toReal_nonneg
  have hsimp : (fun ω ↦ 2⁻¹ * (Real.log v₀ + (1 + f ω ^ 2) / v₀ - 1)) =
      fun ω ↦ (2⁻¹ * Real.log v₀ + 2⁻¹ / v₀ - 2⁻¹) + (2⁻¹ / v₀) * f ω ^ 2 := by
    ext ω; ring
  have hint : Integrable (fun ω ↦ 2⁻¹ * (Real.log v₀ + (1 + f ω ^ 2) / v₀ - 1)) μ := by
    rw [hsimp]
    exact (integrable_const _).add (hf_sq.const_mul _)
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnn)]
  congr 1
  have hadd := integral_add (μ := μ) (integrable_const (2⁻¹ * Real.log v₀ + 2⁻¹ / v₀ - 2⁻¹))
    (hf_sq.const_mul (2⁻¹ / v₀))
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul] at hadd
  rw [hsimp, hadd]
  ring

private lemma mutualInfoRV_awgn_le_sum {m M : ℕ} [NeZero M] (σ : ℝ)
    {g : Fin M × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)} (hg : Measurable g)
    (v : Fin m → ℝ≥0) (hv : ∀ i, v i ≠ 0) :
    let P := experimentMeasure m M σ
    mutualInfoRV (fun ω ↦ ω.1) (fun ω ↦ g ω.1 + ω.2) P ≤
      ∑ i : Fin m, ∫⁻ ω, klDiv (gaussianReal (g ω.1 i) 1) (gaussianReal 0 (v i)) ∂P := by
  intro P
  let μZ : Measure (EuclideanSpace ℝ (Fin m)) := iidGaussian m 1
  have : IsProbabilityMeasure μZ := instIsProbabilityMeasureIidGaussian m 1
  let κ : Kernel (Fin M × EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m)) :=
    ((Kernel.deterministic g hg) ×ₖ Kernel.const _ μZ).map (fun p ↦ p.1 + p.2)
  have : IsMarkovKernel κ := Kernel.IsMarkovKernel.map _ measurable_add
  have hκ_apply : ∀ w, κ w = μZ.map (fun z ↦ g w + z) := fun w ↦ by
    ext t ht
    rw [Kernel.map_apply' _ measurable_add w ht, Kernel.prod_apply' _ _ _ (measurable_add ht),
      Kernel.deterministic_apply,
      lintegral_dirac' _ (measurable_measure_prodMk_left (measurable_add ht)),
      Kernel.const_apply, Measure.map_apply (measurable_const_add (g w)) ht]
    rfl
  have hjoint : P.map (fun ω ↦ (ω.1, g ω.1 + ω.2)) = (P.map Prod.fst) ⊗ₘ κ := by
    ext s hs
    have hmeas_pair :
        Measurable (fun ω : (Fin M × EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin m) ↦
          (ω.1, g ω.1 + ω.2)) :=
      measurable_fst.prodMk ((hg.comp measurable_fst).add measurable_snd)
    have hinner : ∀ a : Fin M × EuclideanSpace ℝ (Fin m),
        κ a (Prod.mk a ⁻¹' s) = ∫⁻ z, s.indicator 1 (a, g a + z) ∂μZ := fun a ↦ by
      rw [hκ_apply a, Measure.map_apply (measurable_const_add (g a))
        (measurable_prodMk_left hs),
        ← lintegral_indicator_one ((measurable_const_add (g a)) (measurable_prodMk_left hs))]
      rfl
    rw [Measure.map_apply hmeas_pair hs, Measure.compProd_apply hs,
      map_fst_experimentMeasure]
    simp_rw [hinner]
    rw [← lintegral_indicator_one (hmeas_pair hs)]
    have hind_eq :
        (∫⁻ ω, ((fun ω : (Fin M × EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin m) ↦
          (ω.1, g ω.1 + ω.2)) ⁻¹' s).indicator 1 ω ∂P) =
          ∫⁻ ω, s.indicator 1 (ω.1, g ω.1 + ω.2) ∂(experimentMeasure m M σ) := rfl
    rw [hind_eq, experimentMeasure_def]
    exact MeasureTheory.lintegral_prod (ν := μZ)
      (fun p : (Fin M × EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin m) ↦
        s.indicator 1 (p.1, g p.1 + p.2))
      (((measurable_const (a := (1 : ℝ≥0∞))).indicator hs).comp
        (measurable_fst.prodMk ((hg.comp measurable_fst).add measurable_snd))).aemeasurable
  let ν : Measure (EuclideanSpace ℝ (Fin m)) :=
    (Measure.pi fun i : Fin m ↦ gaussianReal 0 (v i)).map (WithLp.toLp 2)
  have hkl_le :
      mutualInfoRV (fun ω ↦ ω.1) (fun ω ↦ g ω.1 + ω.2) P ≤
        ∫⁻ w, klDiv (κ w) ν ∂(P.map Prod.fst) := by
    rw [mutualInfoRV_def, hjoint]
    have h1 := mutualInfo_le_klDiv_fst_prod ((P.map Prod.fst) ⊗ₘ κ) ν
    rw [Measure.fst_compProd, ← Measure.compProd_const, TauCeti.klDiv_compProd_right] at h1
    simpa [Measure.fst_compProd] using h1
  let e : EuclideanSpace ℝ (Fin m) ≃ᵐ (Fin m → ℝ) := (MeasurableEquiv.toLp 2 (Fin m → ℝ)).symm
  have hν_map : ν.map e = Measure.pi fun i : Fin m ↦ gaussianReal 0 (v i) := by
    rw [Measure.map_map e.measurable (WithLp.measurable_toLp 2 _)]; exact Measure.map_id
  have hκ_map : ∀ w, (κ w).map e = Measure.pi fun i : Fin m ↦ gaussianReal (g w i) 1 :=
    fun w ↦ by
      rw [hκ_apply w, Measure.map_map e.measurable (measurable_const_add (g w))]
      have hm_shift : Measurable (fun y : Fin m → ℝ ↦ fun i : Fin m ↦ g w i + y i) :=
        measurable_pi_iff.mpr fun i ↦
          (measurable_const_add (g w i)).comp (measurable_pi_apply i)
      have hcomp : (⇑e ∘ fun z : EuclideanSpace ℝ (Fin m) ↦ g w + z) =
          (fun y : Fin m → ℝ ↦ fun i : Fin m ↦ g w i + y i) ∘ WithLp.ofLp := rfl
      rw [hcomp, ← Measure.map_map hm_shift (WithLp.measurable_ofLp 2 _),
        map_ofLp_iidGaussian m 1,
        Measure.pi_map_pi fun i ↦ (measurable_const_add (g w i)).aemeasurable]
      congr 1
      funext i
      rw [gaussianReal_map_const_add, zero_add]
  have hkl_w : ∀ w, klDiv (κ w) ν =
      ∑ i : Fin m, klDiv (gaussianReal (g w i) 1) (gaussianReal 0 (v i)) := fun w ↦ by
    rw [← klDiv_map_measurableEquiv _ _ e, hκ_map w, hν_map, klDiv_pi_eq_multiInfo_add_sum,
      multiInfo_pi, zero_add]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [(measurePreserving_eval _ i).map_eq]
  have hmeas_i : ∀ i : Fin m,
      Measurable (fun w : Fin M × EuclideanSpace ℝ (Fin m) ↦
        klDiv (gaussianReal (g w i) 1) (gaussianReal 0 (v i))) := fun i ↦ by
    have heq : (fun w : Fin M × EuclideanSpace ℝ (Fin m) ↦
          klDiv (gaussianReal (g w i) 1) (gaussianReal 0 (v i))) =
        fun w ↦ ENNReal.ofReal
          (2⁻¹ * (Real.log (v i) + (1 + (g w i) ^ 2) / (v i) - 1)) := by
      ext w
      have h := klDiv_gaussianReal (g w i) 0 one_ne_zero (hv i)
      simpa only [NNReal.coe_one, div_one, sub_zero] using h
    rw [heq]
    have hg_coord : Measurable (fun w : Fin M × EuclideanSpace ℝ (Fin m) ↦ g w i) :=
      (continuous_apply i).measurable.comp ((WithLp.measurable_ofLp 2 _).comp hg)
    fun_prop
  refine hkl_le.trans_eq ?_
  simp_rw [hkl_w]
  rw [lintegral_finsetSum Finset.univ fun i _ ↦ hmeas_i i]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [lintegral_map (hmeas_i i) measurable_fst]

/-- Gaussian maximum-entropy upper bound on the AWGN channel mutual information
`I(M, S^m; Y^m) ≤ (m/2) log(1 + σ^2 + P + 2 sampleCorr)`. -/
lemma awgn_mutualInfo_upper_bound {m M : ℕ} [NeZero M] (hm : 1 ≤ m) {σ P : ℝ}
    {enc : Encoder m M} (henc : Measurable enc)
    (hintU : Integrable (fun ω ↦ ‖inputRV enc ω‖ ^ 2) (experimentMeasure m M σ))
    (hpow : avgPower m M σ enc ≤ m * P) :
    mutualInfoRV (fun ω ↦ (msgRV ω, hostRV ω)) (channelOutputRV enc) (experimentMeasure m M σ) ≤
      ENNReal.ofReal ((m : ℝ) * (2⁻¹ * Real.log (1 + σ ^ 2 + P + 2 * sampleCorr m M σ enc))) := by
  let μ := experimentMeasure m M σ
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hintX := integrable_norm_sq_modifiedHostRV henc hintU
  have hX_coord := integrable_sq_coord (measurable_modifiedHostRV henc) hintX
  let v : Fin m → ℝ≥0 := fun i ↦
    ⟨1 + ∫ ω, (modifiedHostRV enc ω i) ^ 2 ∂μ,
      add_nonneg zero_le_one (integral_nonneg fun _ ↦ sq_nonneg _)⟩
  have hv_ne : ∀ i : Fin m, v i ≠ 0 := fun i h ↦ by
    have hval : (v i : ℝ) = 0 := congrArg NNReal.toReal h
    change 1 + ∫ ω, (modifiedHostRV enc ω i) ^ 2 ∂μ = 0 at hval
    linarith [integral_nonneg (μ := μ) fun ω ↦ sq_nonneg (modifiedHostRV enc ω i)]
  have h1 :
      mutualInfoRV (fun ω ↦ (msgRV ω, hostRV ω)) (channelOutputRV enc) μ ≤
        ∑ i : Fin m,
          ∫⁻ ω, klDiv (gaussianReal (modifiedHostRV enc ω i) 1) (gaussianReal 0 (v i)) ∂μ := by
    have heq1 : (fun ω : (Fin M × EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin m) ↦
        (msgRV ω, hostRV ω)) = fun ω ↦ ω.1 := by ext ω <;> rfl
    have heq2 : channelOutputRV enc = fun ω ↦ enc ω.1 + ω.2 := rfl
    rw [heq1, heq2]; exact mutualInfoRV_awgn_le_sum σ henc v hv_ne
  have h2 : ∀ i : Fin m,
      (∫⁻ ω, klDiv (gaussianReal (modifiedHostRV enc ω i) 1) (gaussianReal 0 (v i)) ∂μ) =
        ENNReal.ofReal (2⁻¹ * Real.log (v i)) := fun i ↦ by
    rw [lintegral_klDiv_gaussianReal_one (hX_coord i) (hv_ne i)]
    congr 1
    have hv_val : (v i : ℝ) = 1 + ∫ ω, (modifiedHostRV enc ω i) ^ 2 ∂μ := rfl
    have hv_pos : 0 < (v i : ℝ) := by
      rw [hv_val]; linarith [integral_nonneg (μ := μ) fun ω ↦ sq_nonneg (modifiedHostRV enc ω i)]
    rw [← hv_val, div_self hv_pos.ne']; ring
  have hlog_nn : ∀ i : Fin m, 0 ≤ 2⁻¹ * Real.log (v i) := fun i ↦ by
    have hv_ge : (1 : ℝ) ≤ v i := by
      change 1 ≤ 1 + ∫ ω, (modifiedHostRV enc ω i) ^ 2 ∂μ
      linarith [integral_nonneg (μ := μ) fun ω ↦ sq_nonneg (modifiedHostRV enc ω i)]
    exact mul_nonneg (by norm_num) (Real.log_nonneg hv_ge)
  let V_avg : ℝ := 1 + (m : ℝ)⁻¹ * ∑ i : Fin m, ∫ ω, (modifiedHostRV enc ω i) ^ 2 ∂μ
  have hV_ge : 1 ≤ V_avg := by
    dsimp only [V_avg]
    linarith [mul_nonneg (inv_nonneg.mpr hm_pos.le)
      (Finset.sum_nonneg (s := Finset.univ) fun i _ ↦
        integral_nonneg (μ := μ) fun ω ↦ sq_nonneg (modifiedHostRV enc ω i))]
  have hV_pos : 0 < V_avg := by linarith
  have hsum_v : (∑ i : Fin m, (v i : ℝ)) = m * V_avg := by
    have hvi : ∀ i : Fin m, (v i : ℝ) = 1 + ∫ ω, (modifiedHostRV enc ω i) ^ 2 ∂μ := fun _ ↦ rfl
    simp_rw [hvi, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    dsimp only [V_avg]; field_simp [hm_pos.ne']
  have hjensen : (∑ i : Fin m, 2⁻¹ * Real.log (v i)) ≤ (m : ℝ) * (2⁻¹ * Real.log V_avg) := by
    have hterm : ∀ i : Fin m, Real.log (v i) - Real.log V_avg ≤ (v i : ℝ) / V_avg - 1 := fun i ↦ by
      have hv_pos : 0 < (v i : ℝ) := by
        change 0 < 1 + ∫ ω, (modifiedHostRV enc ω i) ^ 2 ∂μ
        linarith [integral_nonneg (μ := μ) fun ω ↦ sq_nonneg (modifiedHostRV enc ω i)]
      rw [← Real.log_div hv_pos.ne' hV_pos.ne']
      exact Real.log_le_sub_one_of_pos (div_pos hv_pos hV_pos)
    have hsum_le := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hterm i
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_div, hsum_v,
      mul_div_cancel_right₀ _ hV_pos.ne'] at hsum_le
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      sub_self] at hsum_le
    rw [← Finset.mul_sum]; linarith
  have hV_le : V_avg ≤ 1 + σ ^ 2 + P + 2 * sampleCorr m M σ enc := by
    dsimp only [V_avg]; linarith [avg_modifiedHost_sq_le hm henc hintU hpow]
  have hlog_V : Real.log V_avg ≤ Real.log (1 + σ ^ 2 + P + 2 * sampleCorr m M σ enc) :=
    Real.log_le_log hV_pos hV_le
  refine h1.trans ?_
  simp_rw [h2]
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hlog_nn i]
  exact ENNReal.ofReal_le_ofReal (hjensen.trans (by gcongr))

/-- Host-cancelled (genie-aided) AWGN mutual information upper bound
`I(M; Mhat) ≤ (m/2) log(1 + P)`. -/
lemma genie_awgn_mutualInfo_upper_bound {m M : ℕ} [NeZero M] (hm : 1 ≤ m) {σ P : ℝ}
    (hP : 0 ≤ P) {enc : Encoder m M} {dec : Decoder m M} (henc : Measurable enc)
    (hdec : Measurable dec)
    (hintU : Integrable (fun ω ↦ ‖inputRV enc ω‖ ^ 2) (experimentMeasure m M σ))
    (hpow : avgPower m M σ enc ≤ m * P) :
    mutualInfoRV msgRV (decodedMsgRV enc dec) (experimentMeasure m M σ) ≤
      ENNReal.ofReal ((m : ℝ) * (2⁻¹ * Real.log (1 + P))) := by
  let μ := experimentMeasure m M σ
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hU_coord := integrable_sq_coord (measurable_inputRV henc) hintU
  let Yg : (Fin M × EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin m) := fun ω ↦ inputRV enc ω + noiseRV ω
  have hYg_meas : Measurable Yg := (measurable_inputRV henc).add measurable_noiseRV
  have hdec_eq : decodedMsgRV enc dec =
      (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦ (dec (p.1 + p.2)).1) ∘
        fun ω ↦ (hostRV ω, Yg ω) := by
    ext ω
    simp only [Function.comp_apply, decodedMsgRV_apply, Yg, inputRV_apply, hostRV_apply,
      noiseRV_apply]
    abel_nf
  have hdpi :
      mutualInfoRV msgRV (decodedMsgRV enc dec) μ ≤
        mutualInfoRV msgRV (fun ω ↦ (hostRV ω, Yg ω)) μ := by
    rw [hdec_eq]
    exact mutualInfoRV_comp_le measurable_msgRV.aemeasurable
      (measurable_hostRV.prodMk hYg_meas).aemeasurable measurable_id
      (measurable_fst.comp (hdec.comp (measurable_fst.add measurable_snd)))
  have hchain :
      mutualInfoRV msgRV (fun ω ↦ (hostRV ω, Yg ω)) μ ≤
        mutualInfoRV (fun ω ↦ (msgRV ω, hostRV ω)) Yg μ :=
    mutualInfoRV_indep_left_le measurable_msgRV measurable_hostRV hYg_meas
      (indepFun_msgRV_hostRV m M σ)
  let g : Fin M × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) := fun p ↦ enc p - p.2
  have hg : Measurable g := henc.sub measurable_snd
  let v : Fin m → ℝ≥0 := fun _ ↦ ⟨1 + P, by positivity⟩
  have hv_ne : ∀ i : Fin m, v i ≠ 0 := fun i h ↦ by
    have hval : (v i : ℝ) = 0 := congrArg NNReal.toReal h
    change 1 + P = 0 at hval; linarith
  have hawgn :
      mutualInfoRV (fun ω ↦ (msgRV ω, hostRV ω)) Yg μ ≤
        ∑ i : Fin m, ∫⁻ ω, klDiv (gaussianReal (inputRV enc ω i) 1) (gaussianReal 0 (v i)) ∂μ := by
    have heq1 : (fun ω : (Fin M × EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin m) ↦
        (msgRV ω, hostRV ω)) = fun ω ↦ ω.1 := by ext ω <;> rfl
    have heq2 : Yg = fun ω ↦ g ω.1 + ω.2 := by ext ω; simp [Yg, g, inputRV_apply, noiseRV_apply]
    rw [heq1, heq2]; exact mutualInfoRV_awgn_le_sum σ hg v hv_ne
  have hterm : ∀ i : Fin m,
      (∫⁻ ω, klDiv (gaussianReal (inputRV enc ω i) 1) (gaussianReal 0 (v i)) ∂μ) =
        ENNReal.ofReal (2⁻¹ * (Real.log (1 + P) +
          (1 + ∫ ω, (inputRV enc ω i) ^ 2 ∂μ) / (1 + P) - 1)) := fun i ↦ by
    rw [lintegral_klDiv_gaussianReal_one (hU_coord i) (hv_ne i)]
    rfl
  have hterm_nn : ∀ i : Fin m,
      0 ≤ 2⁻¹ * (Real.log (1 + P) + (1 + ∫ ω, (inputRV enc ω i) ^ 2 ∂μ) / (1 + P) - 1) :=
    fun i ↦ by
      have h1P : 0 < 1 + P := by linarith
      have hlog_inv : -Real.log (1 + P) ≤ (1 + P)⁻¹ - 1 := by
        rw [← Real.log_inv]
        exact Real.log_le_sub_one_of_pos (inv_pos.mpr h1P)
      have hint_nn : 0 ≤ ∫ ω, (inputRV enc ω i) ^ 2 ∂μ :=
        integral_nonneg fun ω ↦ sq_nonneg (inputRV enc ω i)
      have h2 : (1 + P)⁻¹ ≤ (1 + ∫ ω, (inputRV enc ω i) ^ 2 ∂μ) / (1 + P) := by
        rw [inv_eq_one_div]
        exact div_le_div_of_nonneg_right (by linarith) h1P.le
      linarith
  have hsum_le :
      (∑ i : Fin m, 2⁻¹ * (Real.log (1 + P) +
          (1 + ∫ ω, (inputRV enc ω i) ^ 2 ∂μ) / (1 + P) - 1)) ≤
        (m : ℝ) * (2⁻¹ * Real.log (1 + P)) := by
    have hrewrite :
        (∑ i : Fin m, 2⁻¹ * (Real.log (1 + P) +
            (1 + ∫ ω, (inputRV enc ω i) ^ 2 ∂μ) / (1 + P) - 1)) =
          (m : ℝ) * (2⁻¹ * Real.log (1 + P)) +
            2⁻¹ * (((m : ℝ) + ∑ i : Fin m, ∫ ω, (inputRV enc ω i) ^ 2 ∂μ) / (1 + P) - m) := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_div,
        Finset.sum_add_distrib]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      ring
    rw [hrewrite, sum_integral_sq_coord_eq (measurable_inputRV henc) hintU, ← avgPower_def]
    have hquot : ((m : ℝ) + avgPower m M σ enc) / (1 + P) ≤ m := by
      rw [div_le_iff₀ (by linarith)]; linarith
    linarith
  refine hdpi.trans (hchain.trans (hawgn.trans ?_))
  simp_rw [hterm]
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hterm_nn i]
  exact ENNReal.ofReal_le_ofReal hsum_le

end AWGNUpperBounds


end Papers.arxiv_1003_0520
