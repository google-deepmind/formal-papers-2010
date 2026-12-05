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

import PaperLib.InformationTheory.Entropy.Conditional
import PaperLib.InformationTheory.KullbackLeibler.Gaussian
import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_1003_0520.Analysis
import Papers.arxiv_1003_0520.ConverseInfo
import TauCeti.InformationTheory.KullbackLeibler.Variational
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Converse Lower Bounds and Impossibility Results for Gaussian Information Embedding

This module establishes the information-theoretic converse bounds for Gaussian information
embedding with modified-host reconstruction (Theorem 1) and its zero-rate specialization to the
vector Witsenhausen counterexample (Corollary 1).

## Main declarations

- `Papers.«arxiv-1003.0520».corollary_1_finite_blocklength`,
  `Papers.«arxiv-1003.0520».corollary_1_finite_blocklength_real`: finite-blocklength distortion
  lower bound `witsenhausenLowerBound σ P ≤ MMSE_m` at zero rate for every `m ≥ 1`.
- `Papers.«arxiv-1003.0520».corollary_1_witsenhausen_cost`,
  `Papers.«arxiv-1003.0520».corollary_1_witsenhausen_cost_real`: finite-blocklength lower bound
  `k^2 P + witsenhausenLowerBound σ P` on the Witsenhausen weighted cost.
- `Papers.«arxiv-1003.0520».corollary_1_witsenhausen`: asymptotic lower bound
  `witsenhausenLowerBound σ P ≤ mmse σ P 0` on the vector Witsenhausen problem.
- `Papers.«arxiv-1003.0520».theorem_1_lower_bound`,
  `Papers.«arxiv-1003.0520».theorem_1_lower_bound_of_ne_top`: general asymptotic converse lower
  bound `theorem1LowerBound σ P R ≤ MMSE(P, R)` for `P ≥ 2^{2R} - 1`.
- `Papers.«arxiv-1003.0520».theorem_1_converse_impossibility`,
  `Papers.«arxiv-1003.0520».mmseENNReal_eq_top_of_lt_capacity`: strong converse impossibility of
  reliable communication when `P < 2^{2R} - 1`.

## Source correspondence

In `InfoEmbeddingITTransFeb25.tex` (`arXiv:1003.0520v1`):
- Theorem 1 (Eq. (2), lines 134–142 & lines 292–338): `theorem_1_lower_bound`,
  `theorem_1_lower_bound_of_ne_top`, `theorem_1_converse_impossibility`,
  `mmseENNReal_eq_top_of_lt_capacity`.
- Corollary 1 (Eq. (3), lines 144–151 & lines 155–273): `corollary_1_finite_blocklength`,
  `corollary_1_finite_blocklength_real`, `corollary_1_witsenhausen_cost`,
  `corollary_1_witsenhausen_cost_real`, `corollary_1_witsenhausen`.

For boundary and sign notes on the paper, see `## Formalization Notes` in
`Papers/arxiv-1003.0520/README.md`.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_1003_0520

/-! ### Donsker–Varadhan variational lower bound on conditional differential entropy -/

section DonskerVaradhanDistortion

private lemma donsker_varadhan_gaussian_pair {v₀ : ℝ≥0} (hv₀ : v₀ ≠ 0) {μ_avg : Measure (ℝ × ℝ)}
    [IsProbabilityMeasure μ_avg] (hfst : μ_avg.fst = gaussianReal 0 v₀)
    (hint1 : Integrable (fun p : ℝ × ℝ ↦ p.1 ^ 2) μ_avg)
    (hint2 : Integrable (fun p : ℝ × ℝ ↦ p.2 ^ 2) μ_avg)
    (hfin : mutualInfo μ_avg ≠ ⊤) (γ : ℝ) :
    let τ := ∫ p : ℝ × ℝ, (p.1 - γ * p.2) ^ 2 ∂μ_avg
    0 < τ ∧ ENNReal.ofReal (2⁻¹ * Real.log ((v₀ : ℝ) / τ)) ≤ mutualInfo μ_avg := by
  intro τ
  have hv₀_pos : 0 < (v₀ : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv₀)
  have hint_diff : Integrable (fun p : ℝ × ℝ ↦ (p.1 - γ * p.2) ^ 2) μ_avg := by
    refine integrable_sub_sq_of_integrable_sq measurable_fst (measurable_const.mul measurable_snd)
      hint1 ?_
    have : (fun p : ℝ × ℝ ↦ (γ * p.2) ^ 2) = fun p ↦ γ ^ 2 * p.2 ^ 2 := by ext p; ring
    rw [this]; exact hint2.const_mul _
  have hτ_nn : 0 ≤ τ := integral_nonneg fun _ ↦ sq_nonneg _
  have hkl_eq : mutualInfo μ_avg = klDiv μ_avg ((gaussianReal 0 v₀).prod μ_avg.snd) := by
    rw [mutualInfo_def, hfst]
  have hac : μ_avg ≪ (gaussianReal 0 v₀).prod μ_avg.snd := by
    rw [hkl_eq] at hfin
    exact (klDiv_ne_top_iff.mp hfin).1
  have hτ_pos : 0 < τ := by
    rcases hτ_nn.eq_or_lt with h0 | hpos
    · exfalso
      have hae : (fun p : ℝ × ℝ ↦ (p.1 - γ * p.2) ^ 2) =ᵐ[μ_avg] 0 :=
        (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint_diff).mp h0.symm
      have hae_eq : ∀ᵐ p ∂μ_avg, p.1 = γ * p.2 := by
        filter_upwards [hae] with p hp
        simp only [Pi.zero_apply, sq_eq_zero_iff, sub_eq_zero] at hp
        exact hp
      have hmeas_set : MeasurableSet {p : ℝ × ℝ | p.1 = γ * p.2} :=
        measurableSet_eq_fun measurable_fst (measurable_const.mul measurable_snd)
      have hμ_one : μ_avg {p : ℝ × ℝ | p.1 = γ * p.2} = 1 := by
        rw [← measure_univ (μ := μ_avg)]
        exact measure_congr (ae_eq_univ.mpr hae_eq)
      have hprod_zero : ((gaussianReal 0 v₀).prod μ_avg.snd) {p : ℝ × ℝ | p.1 = γ * p.2} = 0 := by
        rw [Measure.prod_apply_symm hmeas_set]
        have hsec : ∀ y : ℝ,
            gaussianReal 0 v₀ ((fun x : ℝ ↦ (x, y)) ⁻¹' {p : ℝ × ℝ | p.1 = γ * p.2}) = 0 :=
          fun y ↦ by
            have : NullSingletonClass (gaussianReal 0 v₀) := nullSingletonClass_gaussianReal hv₀
            have hset : ((fun x : ℝ ↦ (x, y)) ⁻¹' {p : ℝ × ℝ | p.1 = γ * p.2}) = {γ * y} := by
              ext x; simp
            rw [hset, measure_singleton]
        simp_rw [hsec]
        simp
      exact zero_ne_one ((hac hprod_zero).symm.trans hμ_one)
    · exact hpos
  let f : ℝ × ℝ → ℝ := fun p ↦ -(p.1 - γ * p.2) ^ 2 / (2 * τ) + p.1 ^ 2 / (2 * (v₀ : ℝ))
  have hf_int : Integrable f μ_avg :=
    (hint_diff.neg.div_const (2 * τ)).add (hint1.div_const (2 * (v₀ : ℝ)))
  have hf_val : ∫ p, f p ∂μ_avg = 0 := by
    have hp1_sq : ∫ p : ℝ × ℝ, p.1 ^ 2 ∂μ_avg = (v₀ : ℝ) := by
      have hmap : ∫ p : ℝ × ℝ, p.1 ^ 2 ∂μ_avg = ∫ x : ℝ, x ^ 2 ∂(μ_avg.map Prod.fst) :=
        (integral_map measurable_fst.aemeasurable
          (measurable_id.pow_const 2).aestronglyMeasurable).symm
      change ∫ p : ℝ × ℝ, p.1 ^ 2 ∂μ_avg = _ at hmap
      rw [hmap, ← Measure.fst, hfst, TauCeti.Probability.integral_sq_gaussianReal]
      ring
    dsimp only [f]
    have h1_int : Integrable (fun p : ℝ × ℝ ↦ -(p.1 - γ * p.2) ^ 2 / (2 * τ)) μ_avg :=
      hint_diff.neg.div_const (2 * τ)
    have h2_int : Integrable (fun p : ℝ × ℝ ↦ p.1 ^ 2 / (2 * (v₀ : ℝ))) μ_avg :=
      hint1.div_const (2 * (v₀ : ℝ))
    rw [integral_add h1_int h2_int, integral_div, integral_div, integral_neg, hp1_sq]
    change -τ / (2 * τ) + (v₀ : ℝ) / (2 * (v₀ : ℝ)) = 0
    field_simp [hτ_pos.ne', hv₀_pos.ne']
    ring
  let vτ : ℝ≥0 := ⟨τ, hτ_pos.le⟩
  have hvτ : vτ ≠ 0 := fun h ↦ hτ_pos.ne' (congrArg NNReal.toReal h)
  have hpdf_eq : ∀ x y : ℝ,
      gaussianPDFReal 0 v₀ x * Real.exp (f (x, y)) =
        Real.sqrt (τ / (v₀ : ℝ)) * gaussianPDFReal (γ * y) vτ x := fun x y ↦ by
    dsimp only [f, gaussianPDFReal, vτ]
    simp only [sub_zero]
    have hmul_exp :
        Real.exp (-x ^ 2 / (2 * (v₀ : ℝ))) *
          Real.exp (-(x - γ * y) ^ 2 / (2 * τ) + x ^ 2 / (2 * (v₀ : ℝ))) =
          Real.exp (-(x - γ * y) ^ 2 / (2 * τ)) := by
      rw [← Real.exp_add]
      congr 1; ring
    have hsqrt_div : Real.sqrt (τ / (v₀ : ℝ)) = Real.sqrt τ / Real.sqrt (v₀ : ℝ) :=
      Real.sqrt_div hτ_pos.le (v₀ : ℝ)
    have hsqrt1 : Real.sqrt (2 * π * (v₀ : ℝ)) = Real.sqrt (2 * π) * Real.sqrt (v₀ : ℝ) :=
      Real.sqrt_mul (by positivity) _
    have hsqrt2 : Real.sqrt (2 * π * τ) = Real.sqrt (2 * π) * Real.sqrt τ :=
      Real.sqrt_mul (by positivity) _
    calc (√(2 * π * (v₀ : ℝ)))⁻¹ * Real.exp (-x ^ 2 / (2 * (v₀ : ℝ))) *
            Real.exp (-(x - γ * y) ^ 2 / (2 * τ) + x ^ 2 / (2 * (v₀ : ℝ)))
        = (√(2 * π * (v₀ : ℝ)))⁻¹ * Real.exp (-(x - γ * y) ^ 2 / (2 * τ)) := by
          rw [mul_assoc, hmul_exp]
      _ = Real.sqrt (τ / (v₀ : ℝ)) *
            ((√(2 * π * τ))⁻¹ * Real.exp (-(x - γ * y) ^ 2 / (2 * τ))) := by
          rw [hsqrt_div, hsqrt1, hsqrt2]
          field_simp [(Real.sqrt_pos.mpr (by positivity)).ne', (Real.sqrt_pos.mpr hv₀_pos).ne',
            (Real.sqrt_pos.mpr hτ_pos).ne']
  have hinner_lint : ∀ y : ℝ,
      (∫⁻ x, ENNReal.ofReal (Real.exp (f (x, y))) ∂(gaussianReal 0 v₀)) =
        ENNReal.ofReal (Real.sqrt (τ / (v₀ : ℝ))) := fun y ↦ by
    rw [gaussianReal_of_var_ne_zero 0 hv₀,
      lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 v₀) (by fun_prop)]
    have hcongr : ∀ x : ℝ,
        gaussianPDF 0 v₀ x * ENNReal.ofReal (Real.exp (f (x, y))) =
          ENNReal.ofReal (Real.sqrt (τ / (v₀ : ℝ))) * gaussianPDF (γ * y) vτ x := fun x ↦ by
      rw [gaussianPDF_def, gaussianPDF_def,
        ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 v₀ x), hpdf_eq x y,
        ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    simp_rw [Pi.mul_apply, hcongr]
    rw [lintegral_const_mul _ (measurable_gaussianPDF (γ * y) vτ)]
    simp_rw [gaussianPDF_def]
    rw [lintegral_gaussianPDFReal_eq_one (γ * y) hvτ, mul_one]
  have hinner_int : ∀ y : ℝ, Integrable (fun x ↦ Real.exp (f (x, y))) (gaussianReal 0 v₀) :=
    fun y ↦ integrable_of_lintegral_ofReal_ne_top (by fun_prop) (fun _ ↦ (Real.exp_pos _).le)
      (by rw [hinner_lint y]; exact ENNReal.ofReal_ne_top)
  have hinner_val : ∀ y : ℝ,
      (∫ x, Real.exp (f (x, y)) ∂(gaussianReal 0 v₀)) = Real.sqrt (τ / (v₀ : ℝ)) := fun y ↦ by
    have h1 := ofReal_integral_eq_lintegral_ofReal (hinner_int y)
      (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
    rw [hinner_lint y] at h1
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ (Real.exp_pos _).le)
      (Real.sqrt_nonneg _)).mp h1
  have hef_int :
      Integrable (fun p : ℝ × ℝ ↦ Real.exp (f p)) ((gaussianReal 0 v₀).prod μ_avg.snd) := by
    rw [integrable_prod_iff' (by fun_prop)]
    refine ⟨ae_of_all _ hinner_int, ?_⟩
    have hnorm : (fun y : ℝ ↦ ∫ x, ‖Real.exp (f (x, y))‖ ∂(gaussianReal 0 v₀)) =
        fun _ ↦ Real.sqrt (τ / (v₀ : ℝ)) := by
      ext y
      rw [← hinner_val y]
      congr 1 with x
      exact Real.norm_of_nonneg (Real.exp_pos _).le
    rw [hnorm]
    exact integrable_const _
  have hef_val :
      (∫ p : ℝ × ℝ, Real.exp (f p) ∂((gaussianReal 0 v₀).prod μ_avg.snd)) =
        Real.sqrt (τ / (v₀ : ℝ)) := by
    rw [integral_prod_symm _ hef_int]
    simp_rw [hinner_val]
    rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
  refine ⟨hτ_pos, ?_⟩
  have hdv := TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv hf_int hef_int
  rw [hf_val, hef_val, zero_sub, ← hkl_eq] at hdv
  have hlog_eq : -Real.log (Real.sqrt (τ / (v₀ : ℝ))) = 2⁻¹ * Real.log ((v₀ : ℝ) / τ) := by
    rw [Real.log_sqrt (div_nonneg hτ_pos.le hv₀_pos.le), Real.log_div hτ_pos.ne' hv₀_pos.ne',
      Real.log_div hv₀_pos.ne' hτ_pos.ne']
    ring
  rwa [hlog_eq] at hdv

private lemma sum_coord_mutualInfo_ge_donsker_varadhan {m M : ℕ} [NeZero M] (hm : 1 ≤ m)
    {σ : ℝ} (hσ : 0 < σ) {enc : Encoder m M} {dec : Decoder m M} (henc : Measurable enc)
    (hdec : Measurable dec)
    (hintXhat : Integrable (fun ω ↦ ‖decodedHostRV enc dec ω‖ ^ 2) (experimentMeasure m M σ))
    (hfin : (∑ i : Fin m, mutualInfoRV (fun ω ↦ hostRV ω i)
      (fun ω ↦ decodedHostRV enc dec ω i) (experimentMeasure m M σ)) ≠ ⊤) (γ : ℝ) :
    let τ := (m : ℝ)⁻¹ * ∑ i : Fin m,
      ∫ ω, (hostRV ω i - γ * decodedHostRV enc dec ω i) ^ 2 ∂(experimentMeasure m M σ)
    0 < τ ∧
      ENNReal.ofReal ((m : ℝ) * (2⁻¹ * Real.log (σ ^ 2 / τ))) ≤
        ∑ i : Fin m, mutualInfoRV (fun ω ↦ hostRV ω i)
          (fun ω ↦ decodedHostRV enc dec ω i) (experimentMeasure m M σ) := by
  intro τ
  let P := experimentMeasure m M σ
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm_ne_nat : m ≠ 0 := by omega
  have hintS := integrable_norm_sq_hostRV m M σ
  have hS_coord := integrable_sq_coord measurable_hostRV hintS
  have hXhat_coord := integrable_sq_coord (measurable_decodedHostRV henc hdec) hintXhat
  let v₀ : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv₀ : v₀ ≠ 0 := fun h ↦ (sq_pos_of_pos hσ).ne' (congrArg NNReal.toReal h)
  let ρ : Fin m → Measure (ℝ × ℝ) := fun i ↦
    P.map (fun ω ↦ (hostRV ω i, decodedHostRV enc dec ω i))
  have hρ_fst : ∀ i : Fin m, (ρ i).fst = gaussianReal 0 v₀ := fun i ↦ by
    dsimp only [ρ]
    rw [Measure.fst, Measure.map_map measurable_fst ((measurable_coord_hostRV i).prodMk
      (measurable_coord_decodedHostRV henc hdec i))]
    have heval : (fun ω ↦ hostRV (m := m) (M := M) ω i) =
        ((fun f : Fin m → ℝ ↦ f i) ∘ WithLp.ofLp) ∘ hostRV := rfl
    change P.map (fun ω ↦ hostRV ω i) = _
    rw [heval, ← Measure.map_map ((measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 _))
      measurable_hostRV, map_hostRV_experimentMeasure]
    exact map_eval_iidGaussian m v₀ i
  let w : Fin m → ℝ≥0 := fun _ ↦ (m : ℝ≥0)⁻¹
  have hw_sum : ∑ i : Fin m, w i = 1 := by
    simp only [w, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hm_ne_nat)
  have hw_sum_enn : (∑ i : Fin m, (w i : ℝ≥0∞)) = 1 := by exact_mod_cast hw_sum
  let μ_avg : Measure (ℝ × ℝ) := ∑ i : Fin m, w i • ρ i
  have hμ_prob : IsProbabilityMeasure μ_avg := by
    refine ⟨?_⟩
    change (∑ i : Fin m, w i • ρ i) Set.univ = 1
    rw [sum_apply Finset.univ (fun i ↦ w i • ρ i) Set.univ]
    simp_rw [smul_apply, ENNReal.smul_def, smul_eq_mul, measure_univ, mul_one, hw_sum_enn]
  have hμ_fst : μ_avg.fst = gaussianReal 0 v₀ := by
    ext s hs
    rw [Measure.fst_apply hs]
    change (∑ i : Fin m, w i • ρ i) (Prod.fst ⁻¹' s) = gaussianReal 0 v₀ s
    rw [sum_apply Finset.univ (fun i ↦ w i • ρ i) (Prod.fst ⁻¹' s)]
    have hterm : ∀ i : Fin m, (w i • ρ i) (Prod.fst ⁻¹' s) = (w i : ℝ≥0∞) * gaussianReal 0 v₀ s :=
      fun i ↦ by
        simp only [smul_apply, ENNReal.smul_def, smul_eq_mul]
        rw [← Measure.fst_apply hs, hρ_fst i]
    simp_rw [hterm, ← Finset.sum_mul, hw_sum_enn, one_mul]
  have hprod_sum :
      (∑ i : Fin m, w i • ((ρ i).fst.prod (ρ i).snd)) = μ_avg.fst.prod μ_avg.snd := by
    refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
    rw [sum_apply Finset.univ (fun i ↦ w i • ((ρ i).fst.prod (ρ i).snd)) (s ×ˢ t)]
    have hterm : ∀ i : Fin m,
        (w i • ((ρ i).fst.prod (ρ i).snd)) (s ×ˢ t) =
          μ_avg.fst s * ((w i : ℝ≥0∞) * (ρ i).snd t) := fun i ↦ by
      simp only [smul_apply, ENNReal.smul_def, smul_eq_mul]
      rw [Measure.prod_prod, hρ_fst i, hμ_fst]
      ring
    simp_rw [hterm, ← Finset.mul_sum]
    congr 1
    rw [Measure.snd_apply ht]
    change _ = (∑ i : Fin m, w i • ρ i) (Prod.snd ⁻¹' t)
    rw [sum_apply Finset.univ (fun i ↦ w i • ρ i) (Prod.snd ⁻¹' t)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [smul_apply, ENNReal.smul_def, smul_eq_mul, Measure.snd_apply ht]
  have hconv :
      (m : ℝ≥0∞) * mutualInfo μ_avg ≤
        ∑ i : Fin m, mutualInfoRV (fun ω ↦ hostRV ω i) (fun ω ↦ decodedHostRV enc dec ω i) P := by
    have hkl := klDiv_finset_sum_le (s := Finset.univ) hw_sum (μ := ρ)
      (ν := fun i ↦ (ρ i).fst.prod (ρ i).snd)
    change klDiv μ_avg (∑ i : Fin m, w i • ((ρ i).fst.prod (ρ i).snd)) ≤ _ at hkl
    rw [hprod_sum, ← mutualInfo_def] at hkl
    have h_term_mi : ∀ i : Fin m,
        klDiv (ρ i) ((ρ i).fst.prod (ρ i).snd) =
          mutualInfoRV (fun ω ↦ hostRV ω i) (fun ω ↦ decodedHostRV enc dec ω i) P := fun i ↦ by
      rw [← mutualInfo_def, mutualInfoRV_def]
    have hrhs :
        (∑ i : Fin m, (w i : ℝ≥0∞) * klDiv (ρ i) ((ρ i).fst.prod (ρ i).snd)) =
          (((m : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) *
            ∑ i : Fin m,
              mutualInfoRV (fun ω ↦ hostRV ω i) (fun ω ↦ decodedHostRV enc dec ω i) P := by
      simp_rw [h_term_mi, w]
      rw [← Finset.mul_sum]
    rw [hrhs] at hkl
    have hm_enn : (m : ℝ≥0∞) * (((m : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) = 1 := by
      rw [← ENNReal.coe_natCast m, ← ENNReal.coe_mul,
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hm_ne_nat), ENNReal.coe_one]
    calc (m : ℝ≥0∞) * mutualInfo μ_avg
        ≤ (m : ℝ≥0∞) * ((((m : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) *
            ∑ i : Fin m,
              mutualInfoRV (fun ω ↦ hostRV ω i) (fun ω ↦ decodedHostRV enc dec ω i) P) := by
          gcongr
      _ = ((m : ℝ≥0∞) * (((m : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞)) *
            ∑ i : Fin m,
              mutualInfoRV (fun ω ↦ hostRV ω i) (fun ω ↦ decodedHostRV enc dec ω i) P := by
          rw [mul_assoc]
      _ = ∑ i : Fin m,
            mutualInfoRV (fun ω ↦ hostRV ω i) (fun ω ↦ decodedHostRV enc dec ω i) P := by
          rw [hm_enn, one_mul]
  have hμ_fin : mutualInfo μ_avg ≠ ⊤ := by
    intro htop
    rw [htop] at hconv
    have hmul_top : (m : ℝ≥0∞) * ⊤ = ⊤ :=
      ENNReal.mul_top (Nat.cast_ne_zero.mpr hm_ne_nat)
    rw [hmul_top, top_le_iff] at hconv
    exact hfin hconv
  have hsum_int : ∀ (φ : ℝ × ℝ → ℝ), (∀ i : Fin m, Integrable φ (ρ i)) →
      Integrable φ μ_avg ∧ ∫ p, φ p ∂μ_avg = (m : ℝ)⁻¹ * ∑ i : Fin m, ∫ p, φ p ∂(ρ i) := by
    intro φ hφ
    suffices h : ∀ s : Finset (Fin m),
        Integrable φ (∑ i ∈ s, w i • ρ i) ∧
          ∫ p, φ p ∂(∑ i ∈ s, w i • ρ i) = ∑ i ∈ s, (m : ℝ)⁻¹ * ∫ p, φ p ∂(ρ i) by
      obtain ⟨hi, heq⟩ := h Finset.univ
      exact ⟨hi, heq.trans (Finset.mul_sum _ _ _).symm⟩
    intro s
    classical
    refine Finset.induction_on s ?_ ?_
    · simp
    · intro i s' hi ih
      rw [Finset.sum_insert hi]
      have hwi : Integrable φ (w i • ρ i) := (hφ i).smul_measure_nnreal
      refine ⟨hwi.add_measure ih.1, ?_⟩
      rw [integral_add_measure hwi ih.1, integral_smul_nnreal_measure, ih.2,
        Finset.sum_insert hi]
      simp [w, NNReal.smul_def]
  have hint1 : Integrable (fun p : ℝ × ℝ ↦ p.1 ^ 2) μ_avg :=
    (hsum_int _ fun i ↦ by
      have hφ_meas : Measurable (fun p : ℝ × ℝ ↦ p.1 ^ 2) := measurable_fst.pow_const 2
      have hf_meas := (measurable_coord_hostRV (M := M) i).prodMk
        (measurable_coord_decodedHostRV henc hdec i)
      dsimp only [ρ]
      rw [integrable_map_measure hφ_meas.aestronglyMeasurable hf_meas.aemeasurable]
      exact hS_coord i).1
  have hint2 : Integrable (fun p : ℝ × ℝ ↦ p.2 ^ 2) μ_avg :=
    (hsum_int _ fun i ↦ by
      have hφ_meas : Measurable (fun p : ℝ × ℝ ↦ p.2 ^ 2) := measurable_snd.pow_const 2
      have hf_meas := (measurable_coord_hostRV (M := M) i).prodMk
        (measurable_coord_decodedHostRV henc hdec i)
      dsimp only [ρ]
      rw [integrable_map_measure hφ_meas.aestronglyMeasurable hf_meas.aemeasurable]
      exact hXhat_coord i).1
  have hdiff_ρ : ∀ i : Fin m, Integrable (fun p : ℝ × ℝ ↦ (p.1 - γ * p.2) ^ 2) (ρ i) := fun i ↦ by
    have hφ_meas : Measurable (fun p : ℝ × ℝ ↦ (p.1 - γ * p.2) ^ 2) :=
      (measurable_fst.sub (measurable_const.mul measurable_snd)).pow_const 2
    have hf_meas := (measurable_coord_hostRV (M := M) i).prodMk
      (measurable_coord_decodedHostRV henc hdec i)
    dsimp only [ρ]
    rw [integrable_map_measure hφ_meas.aestronglyMeasurable hf_meas.aemeasurable]
    refine integrable_sub_sq_of_integrable_sq (measurable_coord_hostRV i)
      (measurable_const.mul (measurable_coord_decodedHostRV henc hdec i)) (hS_coord i) ?_
    have h1 : (fun ω : (Fin M × EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin m) ↦
        (γ * decodedHostRV enc dec ω i) ^ 2) =
        fun ω ↦ γ ^ 2 * (decodedHostRV enc dec ω i) ^ 2 := by ext ω; ring
    rw [h1]; exact (hXhat_coord i).const_mul _
  have hτ_eq : (∫ p : ℝ × ℝ, (p.1 - γ * p.2) ^ 2 ∂μ_avg) = τ := by
    rw [(hsum_int _ hdiff_ρ).2]
    dsimp only [τ]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hφ_meas : Measurable (fun p : ℝ × ℝ ↦ (p.1 - γ * p.2) ^ 2) :=
      (measurable_fst.sub (measurable_const.mul measurable_snd)).pow_const 2
    have hf_meas := (measurable_coord_hostRV (M := M) i).prodMk
      (measurable_coord_decodedHostRV henc hdec i)
    dsimp only [ρ]
    exact integral_map hf_meas.aemeasurable hφ_meas.aestronglyMeasurable
  obtain ⟨hτ_pos, hdv⟩ := donsker_varadhan_gaussian_pair hv₀ hμ_fst hint1 hint2 hμ_fin γ
  rw [hτ_eq] at hτ_pos
  have hdv' : ENNReal.ofReal (2⁻¹ * Real.log (σ ^ 2 / τ)) ≤ mutualInfo μ_avg := by
    have hv₀_val : (v₀ : ℝ) = σ ^ 2 := rfl
    rwa [hτ_eq, hv₀_val] at hdv
  refine ⟨hτ_pos, ?_⟩
  have hmul : (m : ℝ≥0∞) * ENNReal.ofReal (2⁻¹ * Real.log (σ ^ 2 / τ)) ≤
      (m : ℝ≥0∞) * mutualInfo μ_avg := by gcongr
  have hm_ofReal : (m : ℝ≥0∞) = ENNReal.ofReal (m : ℝ) := (ENNReal.ofReal_natCast m).symm
  rcases le_or_gt (2⁻¹ * Real.log (σ ^ 2 / τ)) 0 with hle0 | hgt0
  · have hprod_le : (m : ℝ) * (2⁻¹ * Real.log (σ ^ 2 / τ)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hm_pos.le hle0
    rw [ENNReal.ofReal_of_nonpos hprod_le]
    exact bot_le
  · rw [hm_ofReal, ← ENNReal.ofReal_mul hm_pos.le] at hmul
    rw [← hm_ofReal] at hmul
    exact hmul.trans hconv

end DonskerVaradhanDistortion

/-! ### Finite-blocklength converse bounds (Theorem 1 finite-`m` and Corollary 1) -/

section FiniteBlocklengthConverse

private lemma le_toReal_sub_of_ofReal_add_le {x : ℝ} {y z : ℝ≥0∞} (hy : y ≠ ⊤) (hz : z ≠ ⊤)
    (h : ENNReal.ofReal x + y ≤ z) : x ≤ z.toReal - y.toReal := by
  rcases le_or_gt x 0 with hx | hx
  · rw [ENNReal.ofReal_of_nonpos hx, zero_add] at h
    have hyz := ENNReal.toReal_mono hz h
    linarith
  · rw [← ENNReal.ofReal_toReal hy, ← ENNReal.ofReal_add hx.le ENNReal.toReal_nonneg,
      ENNReal.ofReal_le_iff_le_toReal hz] at h
    linarith

private lemma fano_msg_rate_bound {m M : ℕ} [NeZero M] (hm : 1 ≤ m) (σ : ℝ)
    {enc : Encoder m M} {dec : Decoder m M} (henc : Measurable enc) (hdec : Measurable dec) :
    let P := experimentMeasure m M σ
    (1 - errorProb m M σ enc dec) * ((m : ℝ)⁻¹ * Real.logb 2 M) - (m : ℝ)⁻¹ ≤
      (m : ℝ)⁻¹ * (mutualInfoRV msgRV (decodedMsgRV enc dec) P).toReal / Real.log 2 := by
  intro P
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  rcases eq_or_ne M 1 with rfl | hM_ne
  · simp only [errorProb_one, sub_zero, Nat.cast_one, Real.logb_one, mul_zero]
    have hmi_nn : 0 ≤ (mutualInfoRV msgRV (decodedMsgRV enc dec) P).toReal := ENNReal.toReal_nonneg
    have hrhs_nn :
        0 ≤ (m : ℝ)⁻¹ * (mutualInfoRV msgRV (decodedMsgRV enc dec) P).toReal / Real.log 2 := by
      positivity
    linarith [inv_pos.mpr hm_pos]
  · have hM_ge2 : 2 ≤ Fintype.card (Fin M) := by
      rw [Fintype.card_fin]
      have hpos : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
      omega
    have hU : AEMeasurable (msgRV (m := m) (M := M)) P := measurable_msgRV.aemeasurable
    have hV : AEMeasurable (decodedMsgRV enc dec) P :=
      (measurable_decodedMsgRV henc hdec).aemeasurable
    have hmi_eq := toReal_mutualInfoRV_eq_sub_condEntropyRVReal hU hV
    have hunif : ∀ x : Fin M, (P.map (msgRV (m := m) (M := M))) {x} =
        (Fintype.card (Fin M) : ℝ≥0∞)⁻¹ := fun x ↦ by
      rw [map_msgRV_experimentMeasure,
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
        PMF.uniformFintype_apply, Fintype.card_fin]
    have hH_U : shannonEntropyRVReal (msgRV (m := m) (M := M)) P = Real.log M := by
      rw [shannonEntropyRVReal_def,
        (shannonEntropyReal_eq_log_card_iff _).2 hunif, Fintype.card_fin]
    have hfano := condEntropyRVReal_sub_log_two_le_mul_error hM_ge2 hU hV measurable_id
    have herr_eq : P.real {ω | id (decodedMsgRV enc dec ω) ≠ msgRV ω} = errorProb m M σ enc dec :=
      rfl
    rw [herr_eq] at hfano
    have hM_sub_pos : (0 : ℝ) < (M : ℝ) - 1 := by
      have : (2 : ℝ) ≤ M := by exact_mod_cast (by simpa [Fintype.card_fin] using hM_ge2)
      linarith
    have hlog_le : Real.log ((M : ℝ) - 1) ≤ Real.log M :=
      Real.log_le_log hM_sub_pos (by linarith)
    have herr_nn : 0 ≤ errorProb m M σ enc dec := errorProb_nonneg m M σ enc dec
    have hfano2 :
        condEntropyRVReal (msgRV (m := m) (M := M)) (decodedMsgRV enc dec) P - Real.log 2 ≤
          errorProb m M σ enc dec * Real.log M := by
      have hmul := mul_le_mul_of_nonneg_left hlog_le herr_nn
      rw [Fintype.card_fin] at hfano
      exact hfano.trans hmul
    have hmi_ge : (1 - errorProb m M σ enc dec) * Real.log M - Real.log 2 ≤
        (mutualInfoRV msgRV (decodedMsgRV enc dec) P).toReal := by
      linarith
    have hdiv_ge := div_le_div_of_nonneg_right hmi_ge (mul_pos hm_pos hlog2_pos).le
    have hlhs : ((1 - errorProb m M σ enc dec) * Real.log M - Real.log 2) / ((m : ℝ) * Real.log 2) =
        (1 - errorProb m M σ enc dec) * ((m : ℝ)⁻¹ * Real.logb 2 M) - (m : ℝ)⁻¹ := by
      rw [Real.logb]
      field_simp [hm_pos.ne', hlog2_pos.ne']
    have hrhs : (mutualInfoRV msgRV (decodedMsgRV enc dec) P).toReal / ((m : ℝ) * Real.log 2) =
        (m : ℝ)⁻¹ * (mutualInfoRV msgRV (decodedMsgRV enc dec) P).toReal / Real.log 2 := by
      field_simp [hm_pos.ne', hlog2_pos.ne']
    linarith

private lemma finite_blocklength_rate_distortion_bound {m M : ℕ} [NeZero M] (hm : 1 ≤ m)
    {σ P : ℝ} (hσ : 0 < σ) (hP : 0 ≤ P) {enc : Encoder m M} {dec : Decoder m M}
    (henc : Measurable enc) (hdec : Measurable dec)
    (hpow : ∀ j : Fin M, msgAvgPowerENNReal m σ enc j ≤ ENNReal.ofReal (m * P))
    (hmse_fin : blockMSEENNReal m M σ enc dec ≠ ⊤) :
    let μ := experimentMeasure m M σ
    let s := sampleCorr m M σ enc
    let R_nat := (m : ℝ)⁻¹ * (mutualInfoRV msgRV (decodedMsgRV enc dec) μ).toReal / Real.log 2
    corrLowerBound σ P R_nat ≤ s ∧ s ≤ corrUpperBound σ P ∧
      lowerBoundAtCorr σ P R_nat s ≤ blockMSE m M σ enc dec := by
  intro μ s R_nat
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have havg_enn := avgPowerENNReal_le_of_msgAvgPowerENNReal_le m M σ P hP henc hpow
  have hintU : Integrable (fun ω ↦ ‖inputRV enc ω‖ ^ 2) μ :=
    integrable_of_lintegral_ofReal_ne_top
      ((continuous_norm.measurable.comp (measurable_inputRV henc)).pow_const 2)
      (fun _ ↦ sq_nonneg _) (ne_top_of_le_ne_top ENNReal.ofReal_ne_top havg_enn)
  have hpow_real : avgPower m M σ enc ≤ m * P := by
    rw [avgPowerENNReal_eq_ofReal hintU,
      ENNReal.ofReal_le_ofReal_iff (mul_nonneg hm_pos.le hP)] at havg_enn
    exact havg_enn
  have hintD := integrable_of_blockMSEENNReal_ne_top henc hdec hmse_fin
  have hintX := integrable_norm_sq_modifiedHostRV henc hintU
  have hintXhat := integrable_norm_sq_decodedHostRV henc hdec hintX hintD
  have habs_s : |s| ≤ σ * Real.sqrt P := abs_sampleCorr_le hm hσ hP henc hintU hpow_real
  have hs_lo : -σ * Real.sqrt P ≤ s := by linarith [(abs_le.mp habs_s).1]
  have hs_hi : s ≤ corrUpperBound σ P := by rw [corrUpperBound_def]; exact (abs_le.mp habs_s).2
  have hden_ge_one : 1 ≤ 1 + σ ^ 2 + P + 2 * s := by
    have hsq : Real.sqrt P ^ 2 = P := Real.sq_sqrt hP
    have hnn : 0 ≤ (σ - Real.sqrt P) ^ 2 := sq_nonneg _
    nlinarith
  have hden_pos : 0 < 1 + σ ^ 2 + P + 2 * s := by linarith
  have hchain := info_processing_chain (m := m) (M := M) (σ := σ) henc hdec
  have hawgn := awgn_mutualInfo_upper_bound hm henc hintU hpow_real
  have htot := hchain.trans hawgn
  let I_M := mutualInfoRV msgRV (decodedMsgRV enc dec) μ
  let I_S := ∑ i : Fin m, mutualInfoRV (fun ω ↦ hostRV ω i) (fun ω ↦ decodedHostRV enc dec ω i) μ
  have htot' : I_M + I_S ≤ ENNReal.ofReal ((m : ℝ) * (2⁻¹ * Real.log (1 + σ ^ 2 + P + 2 * s))) :=
    htot
  have hI_M_ne_top : I_M ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_self_add.trans htot')
  have hI_S_ne_top : I_S ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_add_self.trans htot')
  have hR_nat_bound : R_nat * Real.log 2 ≤ 2⁻¹ * Real.log (1 + σ ^ 2 + P + 2 * s) := by
    have hM_le : I_M ≤ ENNReal.ofReal ((m : ℝ) * (2⁻¹ * Real.log (1 + σ ^ 2 + P + 2 * s))) :=
      le_self_add.trans htot'
    have hM_real : I_M.toReal ≤ (m : ℝ) * (2⁻¹ * Real.log (1 + σ ^ 2 + P + 2 * s)) := by
      have h' : ENNReal.ofReal I_M.toReal ≤
          ENNReal.ofReal ((m : ℝ) * (2⁻¹ * Real.log (1 + σ ^ 2 + P + 2 * s))) := by
        rwa [ENNReal.ofReal_toReal hI_M_ne_top]
      exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hm_pos.le
        (mul_nonneg (by norm_num) (Real.log_nonneg hden_ge_one)))).mp h'
    have hdiv : (m : ℝ)⁻¹ * I_M.toReal ≤ 2⁻¹ * Real.log (1 + σ ^ 2 + P + 2 * s) := by
      rw [inv_mul_le_iff₀ hm_pos]
      exact hM_real
    have hR_eq : R_nat * Real.log 2 = (m : ℝ)⁻¹ * I_M.toReal := by
      dsimp only [R_nat]
      exact div_mul_cancel₀ _ hlog2_pos.ne'
    linarith
  have hrpow_le : (2 : ℝ) ^ (2 * R_nat) ≤ 1 + σ ^ 2 + P + 2 * s := by
    have hexp : (2 : ℝ) ^ (2 * R_nat) = Real.exp (2 * (R_nat * Real.log 2)) := by
      rw [Real.rpow_def_of_pos zero_lt_two]
      congr 1; ring
    rw [hexp, ← Real.exp_log hden_pos]
    exact Real.exp_le_exp.mpr (by linarith)
  have hcorr_lo : corrLowerBound σ P R_nat ≤ s := by
    rw [corrLowerBound_def, max_le_iff]
    exact ⟨hs_lo, by linarith⟩
  refine ⟨hcorr_lo, hs_hi, ?_⟩
  have hne_Ioi : (lowerBoundTerm σ P R_nat s '' Set.Ioi 0).Nonempty :=
    ⟨lowerBoundTerm σ P R_nat s 1, ⟨1, zero_lt_one, rfl⟩⟩
  rw [lowerBoundAtCorr_def]
  refine csSup_le hne_Ioi ?_
  rintro _ ⟨γ, hγ : 0 < γ, rfl⟩
  obtain ⟨hτ_pos, hdv⟩ := sum_coord_mutualInfo_ge_donsker_varadhan hm hσ henc hdec hintXhat
    hI_S_ne_top γ
  let τ := (m : ℝ)⁻¹ * ∑ i : Fin m, ∫ ω, (hostRV ω i - γ * decodedHostRV enc dec ω i) ^ 2 ∂μ
  have hdv_add :
      ENNReal.ofReal ((m : ℝ) * (2⁻¹ * Real.log (σ ^ 2 / τ))) + I_M ≤
        ENNReal.ofReal ((m : ℝ) * (2⁻¹ * Real.log (1 + σ ^ 2 + P + 2 * s))) := by
    calc ENNReal.ofReal ((m : ℝ) * (2⁻¹ * Real.log (σ ^ 2 / τ))) + I_M
        ≤ I_S + I_M := add_le_add_left hdv I_M
      _ = I_M + I_S := add_comm _ _
      _ ≤ ENNReal.ofReal ((m : ℝ) * (2⁻¹ * Real.log (1 + σ ^ 2 + P + 2 * s))) := htot'
  have hlog_ineq := le_toReal_sub_of_ofReal_add_le hI_M_ne_top ENNReal.ofReal_ne_top hdv_add
  rw [ENNReal.toReal_ofReal (mul_nonneg hm_pos.le
    (mul_nonneg (by norm_num) (Real.log_nonneg hden_ge_one)))] at hlog_ineq
  have hR_eq : R_nat * Real.log 2 = (m : ℝ)⁻¹ * I_M.toReal := by
    dsimp only [R_nat]; exact div_mul_cancel₀ _ hlog2_pos.ne'
  have hlog_div :
      2⁻¹ * Real.log (σ ^ 2 / τ) ≤ 2⁻¹ * Real.log (1 + σ ^ 2 + P + 2 * s) - R_nat * Real.log 2 :=
    by
      have hmul := mul_le_mul_of_nonneg_left hlog_ineq (inv_nonneg.mpr hm_pos.le)
      have h1 :
          (m : ℝ)⁻¹ * ((m : ℝ) * (2⁻¹ * Real.log (σ ^ 2 / τ))) = 2⁻¹ * Real.log (σ ^ 2 / τ) := by
        field_simp [hm_pos.ne']
      have h2 : (m : ℝ)⁻¹ * ((m : ℝ) * (2⁻¹ * Real.log (1 + σ ^ 2 + P + 2 * s)) - I_M.toReal) =
          2⁻¹ * Real.log (1 + σ ^ 2 + P + 2 * s) - R_nat * Real.log 2 := by
        rw [mul_sub, hR_eq]
        congr 1; field_simp [hm_pos.ne']
      linarith
  have hquot_le : σ ^ 2 * (2 : ℝ) ^ (2 * R_nat) / (1 + σ ^ 2 + P + 2 * s) ≤ τ := by
    have hexp_le :
        Real.exp (Real.log (σ ^ 2 / τ) + Real.log 2 * (2 * R_nat)) ≤
          Real.exp (Real.log (1 + σ ^ 2 + P + 2 * s)) :=
      Real.exp_le_exp.mpr (by linarith)
    rw [Real.exp_add, Real.exp_log (div_pos (sq_pos_of_pos hσ) hτ_pos),
      ← Real.rpow_def_of_pos zero_lt_two, Real.exp_log hden_pos] at hexp_le
    rw [div_le_iff₀ hden_pos]
    have hmul_τ := mul_le_mul_of_nonneg_right hexp_le hτ_pos.le
    have hcancel : (σ ^ 2 / τ) * (2 : ℝ) ^ (2 * R_nat) * τ = σ ^ 2 * (2 : ℝ) ^ (2 * R_nat) := by
      rw [mul_right_comm, div_mul_cancel₀ _ hτ_pos.ne']
    linarith
  have hsqrt_le := (Real.sqrt_le_sqrt hquot_le).trans
    (avg_linComb_sq_le hm henc hdec hintU hintD hpow_real γ)
  rw [abs_of_pos hγ] at hsqrt_le
  have hdiff_le :
      Real.sqrt (σ ^ 2 * (2 : ℝ) ^ (2 * R_nat) / (1 + σ ^ 2 + P + 2 * s)) -
        Real.sqrt ((1 - γ) ^ 2 * σ ^ 2 + γ ^ 2 * P - 2 * γ * (1 - γ) * s) ≤
        γ * Real.sqrt (blockMSE m M σ enc dec) := by
    linarith
  have hmax_le :
      max 0 (Real.sqrt (σ ^ 2 * (2 : ℝ) ^ (2 * R_nat) / (1 + σ ^ 2 + P + 2 * s)) -
        Real.sqrt ((1 - γ) ^ 2 * σ ^ 2 + γ ^ 2 * P - 2 * γ * (1 - γ) * s)) ≤
        γ * Real.sqrt (blockMSE m M σ enc dec) :=
    max_le (mul_nonneg hγ.le (Real.sqrt_nonneg _)) hdiff_le
  have hsq_le :
      (max 0 (Real.sqrt (σ ^ 2 * (2 : ℝ) ^ (2 * R_nat) / (1 + σ ^ 2 + P + 2 * s)) -
        Real.sqrt ((1 - γ) ^ 2 * σ ^ 2 + γ ^ 2 * P - 2 * γ * (1 - γ) * s))) ^ 2 ≤
        γ ^ 2 * blockMSE m M σ enc dec := by
    calc (max 0 _) ^ 2 ≤ (γ * Real.sqrt (blockMSE m M σ enc dec)) ^ 2 :=
          pow_le_pow_left₀ (le_max_left _ _) hmax_le 2
      _ = γ ^ 2 * Real.sqrt (blockMSE m M σ enc dec) ^ 2 := mul_pow _ _ 2
      _ = γ ^ 2 * blockMSE m M σ enc dec := by
          rw [Real.sq_sqrt (blockMSE_nonneg m M σ enc dec)]
  rw [lowerBoundTerm_def]
  calc (1 / γ ^ 2) * (max 0 _) ^ 2
      ≤ (1 / γ ^ 2) * (γ ^ 2 * blockMSE m M σ enc dec) :=
        mul_le_mul_of_nonneg_left hsq_le (by positivity)
    _ = blockMSE m M σ enc dec := by field_simp [hγ.ne']

/-- **Finite-blocklength Corollary 1** (extended-nonnegative form): for every blocklength `m ≥ 1`
and any measurable encoder–decoder pair `(enc, dec)` at zero rate (`M = 1`) satisfying
`𝔼[‖S^m - E_m(0, S^m)‖^2] ≤ m P`, the per-letter mean-squared error is at least
`witsenhausenLowerBound σ P`. -/
theorem corollary_1_finite_blocklength {m : ℕ} (hm : 1 ≤ m) {σ P : ℝ} (hσ : 0 < σ) (hP : 0 ≤ P)
    {enc : Encoder m 1} {dec : Decoder m 1} (henc : Measurable enc) (hdec : Measurable dec)
    (hpow : msgAvgPowerENNReal m σ enc 0 ≤ ENNReal.ofReal (m * P)) :
    ENNReal.ofReal (witsenhausenLowerBound σ P) ≤ blockMSEENNReal m 1 σ enc dec := by
  by_cases hmse_top : blockMSEENNReal m 1 σ enc dec = ⊤
  · rw [hmse_top]; exact le_top
  · have hpow_all : ∀ j : Fin 1, msgAvgPowerENNReal m σ enc j ≤ ENNReal.ofReal (m * P) := fun j ↦ by
      rw [Subsingleton.elim j 0]; exact hpow
    obtain ⟨_, _, hlb⟩ :=
      finite_blocklength_rate_distortion_bound hm hσ hP henc hdec hpow_all hmse_top
    have hmi_zero :
        mutualInfoRV (msgRV (m := m) (M := 1)) (decodedMsgRV enc dec)
          (experimentMeasure m 1 σ) = 0 := by
      let μ := experimentMeasure m 1 σ
      have h1 : (μ.map (fun ω ↦ (msgRV (m := m) (M := 1) ω, decodedMsgRV enc dec ω))) =
          (μ.map (msgRV (m := m) (M := 1))).prod (μ.map (decodedMsgRV enc dec)) := by
        refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
        rw [Measure.map_apply measurable_msgRV hs,
          Measure.map_apply (measurable_decodedMsgRV henc hdec) ht,
          Measure.map_apply (measurable_msgRV.prodMk (measurable_decodedMsgRV henc hdec))
            (hs.prod ht)]
        by_cases h0 : (0 : Fin 1) ∈ s
        · have hs_univ : s = Set.univ := by ext j; simp [Subsingleton.elim j 0, h0]
          subst hs_univ
          simp only [Set.preimage_univ, measure_univ, one_mul, Set.univ_prod]
          rfl
        · have hs_emp : s = ∅ := by ext j; simp [Subsingleton.elim j 0, h0]
          subst hs_emp
          simp
      rw [mutualInfoRV_def, mutualInfo_def, h1]
      have hfst : ((μ.map (msgRV (m := m) (M := 1))).prod (μ.map (decodedMsgRV enc dec))).fst =
          μ.map (msgRV (m := m) (M := 1)) := Measure.fst_prod
      have hsnd : ((μ.map (msgRV (m := m) (M := 1))).prod (μ.map (decodedMsgRV enc dec))).snd =
          μ.map (decodedMsgRV enc dec) := Measure.snd_prod
      rw [hfst, hsnd, klDiv_self]
    have hR0 :
        (m : ℝ)⁻¹ * (mutualInfoRV (msgRV (m := m) (M := 1)) (decodedMsgRV enc dec)
          (experimentMeasure m 1 σ)).toReal / Real.log 2 = 0 := by
      rw [hmi_zero]; simp
    rw [hR0] at hlb
    have hs_mem : sampleCorr m 1 σ enc ∈ Set.Icc (-σ * Real.sqrt P) (σ * Real.sqrt P) := by
      have habs := abs_sampleCorr_le hm hσ hP henc
        (integrable_of_lintegral_ofReal_ne_top
          ((continuous_norm.measurable.comp (measurable_inputRV henc)).pow_const 2)
          (fun _ ↦ sq_nonneg _)
          (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
            (avgPowerENNReal_le_of_msgAvgPowerENNReal_le m 1 σ P hP henc hpow_all)))
        (by
          have havg := avgPowerENNReal_le_of_msgAvgPowerENNReal_le m 1 σ P hP henc hpow_all
          have hintU := integrable_of_lintegral_ofReal_ne_top
            ((continuous_norm.measurable.comp (measurable_inputRV henc)).pow_const 2)
            (fun _ ↦ sq_nonneg _) (ne_top_of_le_ne_top ENNReal.ofReal_ne_top havg)
          rw [avgPowerENNReal_eq_ofReal hintU,
            ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Nat.cast_nonneg m) hP)] at havg
          exact havg)
      exact ⟨by linarith [(abs_le.mp habs).1], (abs_le.mp habs).2⟩
    have hbdd_below :
        BddBelow (lowerBoundAtCorr σ P 0 '' Set.Icc (-σ * Real.sqrt P) (σ * Real.sqrt P)) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨_, _, rfl⟩
      exact lowerBoundAtCorr_nonneg σ P 0 _
    have hwit_le : witsenhausenLowerBound σ P ≤ blockMSE m 1 σ enc dec := by
      rw [witsenhausenLowerBound_def]
      exact (csInf_le hbdd_below ⟨sampleCorr m 1 σ enc, hs_mem, rfl⟩).trans hlb
    have hintD := integrable_of_blockMSEENNReal_ne_top henc hdec hmse_top
    rw [blockMSEENNReal_eq_ofReal hm hintD]
    exact ENNReal.ofReal_le_ofReal hwit_le

/-- **Finite-blocklength Corollary 1** (real-valued form): for square-integrable `(enc, dec)` at
zero rate (`M = 1`) with `msgAvgPower m σ enc 0 ≤ m * P`, `witsenhausenLowerBound σ P` lower
bounds `blockMSE m 1 σ enc dec`. -/
theorem corollary_1_finite_blocklength_real {m : ℕ} (hm : 1 ≤ m) {σ P : ℝ} (hσ : 0 < σ)
    (hP : 0 ≤ P) {enc : Encoder m 1} {dec : Decoder m 1} (henc : Measurable enc)
    (hdec : Measurable dec)
    (hint_pow : Integrable (fun s ↦ ‖enc (0, s) - s‖ ^ 2) (iidGaussian m ⟨σ ^ 2, sq_nonneg σ⟩))
    (hint_mse : Integrable (fun ω ↦ ‖modifiedHostRV enc ω - decodedHostRV enc dec ω‖ ^ 2)
      (experimentMeasure m 1 σ))
    (hpow : msgAvgPower m σ enc 0 ≤ m * P) :
    witsenhausenLowerBound σ P ≤ blockMSE m 1 σ enc dec := by
  have h1 := corollary_1_finite_blocklength hm hσ hP henc hdec
    (msgAvgPowerENNReal_le_of_integrable hint_pow hpow)
  rw [blockMSEENNReal_eq_ofReal hm hint_mse,
    ENNReal.ofReal_le_ofReal_iff (blockMSE_nonneg m 1 σ enc dec)] at h1
  exact h1

private lemma integrable_and_avgPower_zero_rate {m : ℕ} {σ : ℝ} {enc : Encoder m 1}
    (henc : Measurable enc)
    (hint_pow : Integrable (fun s ↦ ‖enc (0, s) - s‖ ^ 2) (iidGaussian m ⟨σ ^ 2, sq_nonneg σ⟩)) :
    Integrable (fun ω ↦ ‖inputRV enc ω‖ ^ 2) (experimentMeasure m 1 σ) ∧
      avgPower m 1 σ enc = msgAvgPower m σ enc 0 := by
  let μM : Measure (Fin 1) := (PMF.uniformFintype (Fin 1)).toMeasure
  let μS : Measure (EuclideanSpace ℝ (Fin m)) := iidGaussian m ⟨σ ^ 2, sq_nonneg σ⟩
  let μZ : Measure (EuclideanSpace ℝ (Fin m)) := iidGaussian m 1
  have : IsProbabilityMeasure μM := PMF.toMeasure.isProbabilityMeasure _
  have : IsProbabilityMeasure μS := instIsProbabilityMeasureIidGaussian m _
  have : IsProbabilityMeasure μZ := instIsProbabilityMeasureIidGaussian m 1
  have hmeas_sq : Measurable (fun p : Fin 1 × EuclideanSpace ℝ (Fin m) ↦ ‖enc p - p.2‖ ^ 2) :=
    (continuous_norm.measurable.comp (henc.sub measurable_snd)).pow_const 2
  have hint_j : ∀ j : Fin 1, Integrable (fun s ↦ ‖enc (j, s) - s‖ ^ 2) μS := fun j ↦ by
    rw [Subsingleton.elim j 0]; exact hint_pow
  have h_inner_int : Integrable (fun p : Fin 1 × EuclideanSpace ℝ (Fin m) ↦ ‖enc p - p.2‖ ^ 2)
      (μM.prod μS) := by
    rw [integrable_prod_iff hmeas_sq.aestronglyMeasurable]
    exact ⟨ae_of_all _ hint_j, Integrable.of_finite⟩
  refine ⟨?_, ?_⟩
  · rw [experimentMeasure_def]; exact h_inner_int.comp_fst μZ
  · have h_eq : avgPower m 1 σ enc =
        ∫ p : Fin 1 × EuclideanSpace ℝ (Fin m), ‖enc p - p.2‖ ^ 2 ∂(μM.prod μS) := by
      rw [avgPower_def, experimentMeasure_def]
      simp_rw [inputRV_apply]
      rw [integral_prod _ (h_inner_int.comp_fst μZ)]
      simp [integral_const, probReal_univ]
    rw [h_eq, integral_prod _ h_inner_int, integral_fintype Integrable.of_finite]
    have hsum : (∑ j : Fin 1, μM.real {j} • ∫ y, ‖enc (j, y) - (j, y).2‖ ^ 2 ∂μS) =
        μM.real {0} * ∫ y, ‖enc (0, y) - y‖ ^ 2 ∂μS := by
      simp
    have hμ0 : μM.real {0} = 1 := by
      have huniv : ({0} : Set (Fin 1)) = Set.univ := by ext j; simp [Subsingleton.elim j 0]
      rw [huniv, probReal_univ]
    rw [hsum, hμ0, one_mul, ← msgAvgPower_def]

/-- **Finite-blocklength Witsenhausen weighted cost bound** (extended-nonnegative form): when
`msgAvgPowerENNReal m σ enc 0 = ENNReal.ofReal (m * P)`, the expected Witsenhausen cost is at
least `k^2 P + witsenhausenLowerBound σ P`. -/
theorem corollary_1_witsenhausen_cost {m : ℕ} (hm : 1 ≤ m) {σ P k : ℝ} (hσ : 0 < σ)
    (hP : 0 ≤ P) {enc : Encoder m 1} {dec : Decoder m 1} (henc : Measurable enc)
    (hdec : Measurable dec)
    (hpow : msgAvgPowerENNReal m σ enc 0 = ENNReal.ofReal (m * P)) :
    ENNReal.ofReal (k ^ 2 * P + witsenhausenLowerBound σ P) ≤
      witsenhausenAvgCostENNReal m 1 σ k enc dec := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hint_pow := integrable_of_msgAvgPowerENNReal_ne_top henc
    (hpow ▸ ENNReal.ofReal_ne_top)
  have hpow_real : msgAvgPower m σ enc 0 = m * P := by
    rw [msgAvgPowerENNReal_eq_ofReal hint_pow,
      ENNReal.ofReal_eq_ofReal_iff (msgAvgPower_nonneg m σ enc 0) (mul_nonneg hm_pos.le hP)] at hpow
    exact hpow
  obtain ⟨hintU, havg_eq⟩ := integrable_and_avgPower_zero_rate henc hint_pow
  have havg_enn : avgPowerENNReal m 1 σ enc = ENNReal.ofReal (m * P) := by
    rw [avgPowerENNReal_eq_ofReal hintU, havg_eq, hpow_real]
  have hmse_le := corollary_1_finite_blocklength hm hσ hP henc hdec hpow.le
  have hk_term :
      (ENNReal.ofReal m)⁻¹ * ENNReal.ofReal (k ^ 2) * avgPowerENNReal m 1 σ enc =
        ENNReal.ofReal (k ^ 2 * P) := by
    rw [havg_enn, ← ENNReal.ofReal_inv_of_pos hm_pos,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hm_pos.le),
      ← ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr hm_pos.le) (sq_nonneg k))]
    congr 1
    field_simp [hm_pos.ne']
  rw [ENNReal.ofReal_add (mul_nonneg (sq_nonneg k) hP) (witsenhausenLowerBound_nonneg σ P),
    witsenhausenAvgCostENNReal_def, hk_term]
  exact add_le_add_right hmse_le _

/-- **Finite-blocklength Witsenhausen weighted cost bound** (real-valued form). -/
theorem corollary_1_witsenhausen_cost_real {m : ℕ} (hm : 1 ≤ m) {σ P k : ℝ} (hσ : 0 < σ)
    (hP : 0 ≤ P) {enc : Encoder m 1} {dec : Decoder m 1} (henc : Measurable enc)
    (hdec : Measurable dec)
    (hint_pow : Integrable (fun s ↦ ‖enc (0, s) - s‖ ^ 2) (iidGaussian m ⟨σ ^ 2, sq_nonneg σ⟩))
    (hint_mse : Integrable (fun ω ↦ ‖modifiedHostRV enc ω - decodedHostRV enc dec ω‖ ^ 2)
      (experimentMeasure m 1 σ))
    (hpow : msgAvgPower m σ enc 0 = m * P) :
    k ^ 2 * P + witsenhausenLowerBound σ P ≤ witsenhausenAvgCost m 1 σ k enc dec := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hpow_enn : msgAvgPowerENNReal m σ enc 0 = ENNReal.ofReal (m * P) := by
    rw [msgAvgPowerENNReal_eq_ofReal hint_pow, hpow]
  have h1 := corollary_1_witsenhausen_cost hm hσ hP (k := k) henc hdec hpow_enn
  obtain ⟨hintU, _⟩ := integrable_and_avgPower_zero_rate henc hint_pow
  rw [witsenhausenAvgCostENNReal_eq_ofReal hm hintU hint_mse] at h1
  have hcost_nn : 0 ≤ witsenhausenAvgCost m 1 σ k enc dec := by
    rw [witsenhausenAvgCost_def]
    exact add_nonneg (mul_nonneg (mul_nonneg (inv_nonneg.mpr hm_pos.le) (sq_nonneg k))
      (avgPower_nonneg m 1 σ enc)) (blockMSE_nonneg m 1 σ enc dec)
  exact (ENNReal.ofReal_le_ofReal_iff hcost_nn).mp h1

end FiniteBlocklengthConverse

/-! ### Left-continuity of `theorem1LowerBound` and asymptotic converse theorems -/

section AsymptoticConverse

private lemma lowerBoundAtCorr_eq_closedForm {σ P R' s : ℝ} (hσ : 0 < σ) (hP : 0 ≤ P)
    (hlo : corrLowerBound σ P R' ≤ s) (hhi : s ≤ corrUpperBound σ P) :
    let A := Real.sqrt (σ ^ 2 * (2 : ℝ) ^ (2 * R') / (1 + σ ^ 2 + P + 2 * s))
    let c := (σ ^ 2 + s) / σ ^ 2
    let Δ := P - s ^ 2 / σ ^ 2
    lowerBoundAtCorr σ P R' s =
      (max 0 (A * c - Real.sqrt Δ * Real.sqrt (σ ^ 2 - A ^ 2) / σ)) ^ 2 := by
  intro A c Δ
  have hlo' : -σ * Real.sqrt P ≤ s :=
    le_trans (by rw [corrLowerBound_def]; exact le_max_left _ _) hlo
  have hlo_rate : ((2 : ℝ) ^ (2 * R') - 1 - P - σ ^ 2) / 2 ≤ s :=
    le_trans (by rw [corrLowerBound_def]; exact le_max_right _ _) hlo
  have hhi' : s ≤ σ * Real.sqrt P := by simpa [corrUpperBound_def] using hhi
  have hrpow : 0 < (2 : ℝ) ^ (2 * R') := Real.rpow_pos_of_pos zero_lt_two _
  have hden_ge : (2 : ℝ) ^ (2 * R') ≤ 1 + σ ^ 2 + P + 2 * s := by linarith
  have hden_pos : 0 < 1 + σ ^ 2 + P + 2 * s := lt_of_lt_of_le hrpow hden_ge
  have hσ2_pos : 0 < σ ^ 2 := sq_pos_of_pos hσ
  have hA_pos : 0 < A := Real.sqrt_pos.mpr (div_pos (mul_pos hσ2_pos hrpow) hden_pos)
  have hA_le_σ : A ≤ σ := by
    have hfrac : σ ^ 2 * (2 : ℝ) ^ (2 * R') / (1 + σ ^ 2 + P + 2 * s) ≤ σ ^ 2 := by
      rw [div_le_iff₀ hden_pos]; nlinarith
    exact (Real.sqrt_le_sqrt hfrac).trans_eq (Real.sqrt_sq hσ.le)
  have hσA_nn : 0 ≤ σ ^ 2 - A ^ 2 := by
    nlinarith [Real.sqrt_nonneg (σ ^ 2 * (2 : ℝ) ^ (2 * R') / (1 + σ ^ 2 + P + 2 * s))]
  have hΔ_nn : 0 ≤ Δ := by
    dsimp only [Δ]
    have hsqP : Real.sqrt P ^ 2 = P := Real.sq_sqrt hP
    have hs_sq : s ^ 2 ≤ σ ^ 2 * P := by
      have habs : |s| ≤ σ * Real.sqrt P := abs_le.mpr ⟨by linarith, hhi'⟩
      calc s ^ 2 = |s| ^ 2 := (sq_abs s).symm
        _ ≤ (σ * Real.sqrt P) ^ 2 := pow_le_pow_left₀ (abs_nonneg s) habs 2
        _ = σ ^ 2 * P := by rw [mul_pow, hsqP]
    rw [sub_nonneg, div_le_iff₀ hσ2_pos]
    linarith
  have hquad_id : ∀ t : ℝ,
      (t - 1) ^ 2 * σ ^ 2 + P - 2 * (t - 1) * s = σ ^ 2 * (t - c) ^ 2 + Δ := fun t ↦ by
    dsimp only [c, Δ]; field_simp [hσ2_pos.ne']; ring
  have hterm_t : ∀ t : ℝ, 0 < t →
      lowerBoundTerm σ P R' s (1 / t) =
        (max 0 (A * t - Real.sqrt (σ ^ 2 * (t - c) ^ 2 + Δ))) ^ 2 := fun t ht ↦ by
    rw [lowerBoundTerm_def]
    have h1 : 1 / (1 / t) ^ 2 = t ^ 2 := by field_simp [ht.ne']
    have hrad : (1 - 1 / t) ^ 2 * σ ^ 2 + (1 / t) ^ 2 * P - 2 * (1 / t) * (1 - 1 / t) * s =
        ((t - 1) ^ 2 * σ ^ 2 + P - 2 * (t - 1) * s) / t ^ 2 := by
      field_simp [ht.ne']
    have hq_nn : 0 ≤ σ ^ 2 * (t - c) ^ 2 + Δ :=
      add_nonneg (mul_nonneg hσ2_pos.le (sq_nonneg _)) hΔ_nn
    rw [h1, hrad, hquad_id t, Real.sqrt_div hq_nn, Real.sqrt_sq ht.le]
    have hmul : t ^ 2 * (max 0 (A - Real.sqrt (σ ^ 2 * (t - c) ^ 2 + Δ) / t)) ^ 2 =
        (t * max 0 (A - Real.sqrt (σ ^ 2 * (t - c) ^ 2 + Δ) / t)) ^ 2 := (mul_pow _ _ 2).symm
    rw [hmul, mul_max_of_nonneg _ _ ht.le, mul_zero, mul_sub, mul_div_cancel₀ _ ht.ne', mul_comm]
  let L := A * c - Real.sqrt Δ * Real.sqrt (σ ^ 2 - A ^ 2) / σ
  have hupper_t : ∀ t : ℝ, 0 < t → A * t - Real.sqrt (σ ^ 2 * (t - c) ^ 2 + Δ) ≤ L := fun t _ ↦ by
    let u₁ := A
    let u₂ := Real.sqrt (σ ^ 2 - A ^ 2)
    let v₁ := σ * (t - c)
    let v₂ := Real.sqrt Δ
    have hcs_sq : (u₁ * v₁ + u₂ * v₂) ^ 2 ≤ (u₁ ^ 2 + u₂ ^ 2) * (v₁ ^ 2 + v₂ ^ 2) := by
      nlinarith [sq_nonneg (u₁ * v₂ - u₂ * v₁)]
    have hu_sq : u₁ ^ 2 + u₂ ^ 2 = σ ^ 2 := by
      dsimp only [u₁, u₂]; rw [Real.sq_sqrt hσA_nn]; ring
    have hv_sq : v₁ ^ 2 + v₂ ^ 2 = σ ^ 2 * (t - c) ^ 2 + Δ := by
      dsimp only [v₁, v₂]; rw [Real.sq_sqrt hΔ_nn]; ring
    have hq_nn : 0 ≤ σ ^ 2 * (t - c) ^ 2 + Δ :=
      add_nonneg (mul_nonneg hσ2_pos.le (sq_nonneg _)) hΔ_nn
    have hcs : u₁ * v₁ + u₂ * v₂ ≤ σ * Real.sqrt (σ ^ 2 * (t - c) ^ 2 + Δ) := by
      have hprod_sq : (u₁ * v₁ + u₂ * v₂) ^ 2 ≤ (σ * Real.sqrt (σ ^ 2 * (t - c) ^ 2 + Δ)) ^ 2 :=
        by rw [mul_pow, Real.sq_sqrt hq_nn, ← hv_sq, ← hu_sq]; exact hcs_sq
      rcases le_or_gt (u₁ * v₁ + u₂ * v₂) 0 with hneg | hpos
      · exact hneg.trans (mul_nonneg hσ.le (Real.sqrt_nonneg _))
      · exact (abs_le_of_sq_le_sq' hprod_sq (mul_nonneg hσ.le (Real.sqrt_nonneg _))).2
    have hmul_σ : σ * (A * t - Real.sqrt (σ ^ 2 * (t - c) ^ 2 + Δ)) ≤ σ * L := by
      have hid1 : σ * (A * t - Real.sqrt (σ ^ 2 * (t - c) ^ 2 + Δ)) =
          σ * A * c + u₁ * v₁ - σ * Real.sqrt (σ ^ 2 * (t - c) ^ 2 + Δ) := by
        dsimp only [u₁, v₁]; ring
      have hid2 : σ * L = σ * A * c - u₂ * v₂ := by
        dsimp only [L, u₂, v₂]; field_simp [hσ.ne']
      linarith
    exact le_of_mul_le_mul_left hmul_σ hσ
  refine le_antisymm ?_ ?_
  · rw [lowerBoundAtCorr_def]
    refine csSup_le ⟨lowerBoundTerm σ P R' s 1, ⟨1, zero_lt_one, rfl⟩⟩ ?_
    rintro _ ⟨γ, hγ : 0 < γ, rfl⟩
    have hγ_eq : γ = 1 / (1 / γ) := (one_div_one_div γ).symm
    rw [hγ_eq, hterm_t (1 / γ) (one_div_pos.mpr hγ)]
    exact pow_le_pow_left₀ (le_max_left _ _)
      (max_le_max_left 0 (hupper_t (1 / γ) (one_div_pos.mpr hγ))) 2
  · rcases le_or_gt L 0 with hL0 | hL_pos
    · rw [max_eq_left hL0, sq]
      simp only [mul_zero]
      exact lowerBoundAtCorr_nonneg σ P R' s
    · rw [max_eq_right hL_pos.le]
      have hc_pos : 0 < c := by
        have hsub_nn : 0 ≤ Real.sqrt Δ * Real.sqrt (σ ^ 2 - A ^ 2) / σ := by positivity
        have hAc : 0 < A * c := by dsimp only [L] at hL_pos; linarith
        exact pos_of_mul_pos_right hAc hA_pos.le
      rcases lt_or_eq_of_le hA_le_σ with hA_lt | hA_eq
      · have hσA_pos : 0 < σ ^ 2 - A ^ 2 := by nlinarith
        let u₂ := Real.sqrt (σ ^ 2 - A ^ 2)
        let v₂ := Real.sqrt Δ
        have hu₂_pos : 0 < u₂ := Real.sqrt_pos.mpr hσA_pos
        let t := c + A * v₂ / (σ * u₂)
        have ht_pos : 0 < t := by dsimp only [t]; positivity
        have hrad_eq : σ ^ 2 * (t - c) ^ 2 + Δ = (σ * v₂ / u₂) ^ 2 := by
          have htc : t - c = A * v₂ / (σ * u₂) := by dsimp only [t]; ring
          rw [htc]
          have hu₂_sq : u₂ ^ 2 = σ ^ 2 - A ^ 2 := Real.sq_sqrt hσA_pos.le
          have hv₂_sq : v₂ ^ 2 = Δ := Real.sq_sqrt hΔ_nn
          rw [← hv₂_sq]
          field_simp [hσ.ne', hu₂_pos.ne']
          rw [hu₂_sq]
          ring
        have hsqrt_rad : Real.sqrt (σ ^ 2 * (t - c) ^ 2 + Δ) = σ * v₂ / u₂ := by
          rw [hrad_eq, Real.sqrt_sq (by positivity)]
        have hval_L : A * t - Real.sqrt (σ ^ 2 * (t - c) ^ 2 + Δ) = L := by
          rw [hsqrt_rad]
          dsimp only [t, L, u₂, v₂]
          field_simp [hσ.ne', hu₂_pos.ne']
          rw [mul_sub, mul_left_comm (Real.sqrt (σ ^ 2 - A ^ 2)) (Real.sqrt Δ),
            Real.mul_self_sqrt hσA_pos.le]
          ring
        have hterm_eq : lowerBoundTerm σ P R' s (1 / t) = L ^ 2 := by
          rw [hterm_t t ht_pos, hval_L, max_eq_right hL_pos.le]
        rw [← hterm_eq]
        exact lowerBoundTerm_le_lowerBoundAtCorr hσ hP hlo hhi (one_div_pos.mpr ht_pos)
      · have hL_eq : L = σ * c := by
          dsimp only [L]
          rw [hA_eq, sub_self, Real.sqrt_zero, mul_zero, zero_div, sub_zero]
        rw [hL_eq]
        have hseq : ∀ n : ℕ,
            (max 0 (σ * c - Δ / (2 * σ * ((n : ℝ) + 1)))) ^ 2 ≤ lowerBoundAtCorr σ P R' s :=
          fun n ↦ by
            let t := c + ((n : ℝ) + 1)
            have ht_pos : 0 < t := by dsimp only [t]; positivity
            have htc_pos : 0 < t - c := by dsimp only [t]; linarith
            have hq_nn : 0 ≤ σ ^ 2 * (t - c) ^ 2 + Δ :=
              add_nonneg (mul_nonneg hσ2_pos.le (sq_nonneg _)) hΔ_nn
            have hsum_pos : 0 < Real.sqrt (σ ^ 2 * (t - c) ^ 2 + Δ) + σ * (t - c) := by
              linarith [Real.sqrt_nonneg (σ ^ 2 * (t - c) ^ 2 + Δ), mul_pos hσ htc_pos]
            have hdiff_id :
                Real.sqrt (σ ^ 2 * (t - c) ^ 2 + Δ) - σ * (t - c) =
                  Δ / (Real.sqrt (σ ^ 2 * (t - c) ^ 2 + Δ) + σ * (t - c)) := by
              rw [eq_div_iff hsum_pos.ne']
              have hsq := Real.sq_sqrt hq_nn
              linear_combination hsq
            have hsum_ge :
                2 * σ * ((n : ℝ) + 1) ≤ Real.sqrt (σ ^ 2 * (t - c) ^ 2 + Δ) + σ * (t - c) := by
              have hsqrt_ge : σ * (t - c) ≤ Real.sqrt (σ ^ 2 * (t - c) ^ 2 + Δ) := by
                rw [← Real.sqrt_sq (mul_nonneg hσ.le htc_pos.le), mul_pow]
                exact Real.sqrt_le_sqrt (by linarith)
              have htc_eq : t - c = (n : ℝ) + 1 := by dsimp only [t]; ring
              linarith
            have hdiff_le :
                Real.sqrt (σ ^ 2 * (t - c) ^ 2 + Δ) - σ * (t - c) ≤
                  Δ / (2 * σ * ((n : ℝ) + 1)) := by
              rw [hdiff_id]
              exact div_le_div_of_nonneg_left hΔ_nn (by positivity) hsum_ge
            have hgt_ge :
                σ * c - Δ / (2 * σ * ((n : ℝ) + 1)) ≤
                  A * t - Real.sqrt (σ ^ 2 * (t - c) ^ 2 + Δ) := by
              rw [hA_eq]; linarith
            calc (max 0 (σ * c - Δ / (2 * σ * ((n : ℝ) + 1)))) ^ 2
                ≤ (max 0 (A * t - Real.sqrt (σ ^ 2 * (t - c) ^ 2 + Δ))) ^ 2 :=
                  pow_le_pow_left₀ (le_max_left _ _) (max_le_max_left 0 hgt_ge) 2
              _ = lowerBoundTerm σ P R' s (1 / t) := (hterm_t t ht_pos).symm
              _ ≤ lowerBoundAtCorr σ P R' s :=
                  lowerBoundTerm_le_lowerBoundAtCorr hσ hP hlo hhi (one_div_pos.mpr ht_pos)
        have hσc_pos : 0 < σ * c := by rw [← hL_eq]; exact hL_pos
        have hlim :
            Tendsto (fun n : ℕ ↦ (max 0 (σ * c - Δ / (2 * σ * ((n : ℝ) + 1)))) ^ 2)
              atTop (nhds ((σ * c) ^ 2)) := by
          have h1 : Tendsto (fun n : ℕ ↦ Δ / (2 * σ * ((n : ℝ) + 1))) atTop (nhds 0) := by
            have heq : (fun n : ℕ ↦ Δ / (2 * σ * ((n : ℝ) + 1))) =
                fun n : ℕ ↦ (Δ / (2 * σ)) * (1 / ((n : ℝ) + 1)) := by
              ext n; field_simp [hσ.ne']
            rw [heq]
            simpa using
              (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (Δ / (2 * σ))
          have h2 : Tendsto (fun n : ℕ ↦ (max 0 (σ * c - Δ / (2 * σ * ((n : ℝ) + 1)))) ^ 2)
              atTop (nhds ((max 0 (σ * c - 0)) ^ 2)) :=
            ((continuous_const.max continuous_id).pow 2).tendsto _ |>.comp
              ((tendsto_const_nhds (x := σ * c)).sub h1)
          simpa [max_eq_right hσc_pos.le] using h2
        exact le_of_tendsto' hlim hseq

private lemma theorem1LowerBound_left_continuous {σ P R L₀ : ℝ} (hσ : 0 < σ) (hP : 0 ≤ P)
    (hcap : (2 : ℝ) ^ (2 * R) - 1 ≤ P)
    (hle : ∀ R' : ℝ, R' < R → theorem1LowerBound σ P R' ≤ L₀) :
    theorem1LowerBound σ P R ≤ L₀ := by
  have hσ2_pos : 0 < σ ^ 2 := sq_pos_of_pos hσ
  let F : ℝ × ℝ → ℝ := fun p ↦
    (max 0 (Real.sqrt (σ ^ 2 * (2 : ℝ) ^ (2 * p.1) / (1 + σ ^ 2 + P + 2 * p.2)) *
        ((σ ^ 2 + p.2) / σ ^ 2) -
      Real.sqrt (max 0 (P - p.2 ^ 2 / σ ^ 2)) *
        Real.sqrt (max 0 (σ ^ 2 - σ ^ 2 * (2 : ℝ) ^ (2 * p.1) / (1 + σ ^ 2 + P + 2 * p.2))) /
          σ)) ^ 2
  have hF_eq : ∀ R' s : ℝ, corrLowerBound σ P R' ≤ s → s ≤ corrUpperBound σ P →
      lowerBoundAtCorr σ P R' s = F (R', s) := by
    intro R' s hlo hhi
    rw [lowerBoundAtCorr_eq_closedForm hσ hP hlo hhi]
    have hlo' : -σ * Real.sqrt P ≤ s :=
      le_trans (by rw [corrLowerBound_def]; exact le_max_left _ _) hlo
    have hlo_rate : ((2 : ℝ) ^ (2 * R') - 1 - P - σ ^ 2) / 2 ≤ s :=
      le_trans (by rw [corrLowerBound_def]; exact le_max_right _ _) hlo
    have hhi' : s ≤ σ * Real.sqrt P := by simpa [corrUpperBound_def] using hhi
    have hden_ge : (2 : ℝ) ^ (2 * R') ≤ 1 + σ ^ 2 + P + 2 * s := by linarith
    have hden_pos : 0 < 1 + σ ^ 2 + P + 2 * s :=
      lt_of_lt_of_le (Real.rpow_pos_of_pos zero_lt_two _) hden_ge
    have hΔ_nn : 0 ≤ P - s ^ 2 / σ ^ 2 := by
      have hsqP : Real.sqrt P ^ 2 = P := Real.sq_sqrt hP
      have hs_sq : s ^ 2 ≤ σ ^ 2 * P := by
        have habs : |s| ≤ σ * Real.sqrt P := abs_le.mpr ⟨by linarith, hhi'⟩
        calc s ^ 2 = |s| ^ 2 := (sq_abs s).symm
          _ ≤ (σ * Real.sqrt P) ^ 2 := pow_le_pow_left₀ (abs_nonneg s) habs 2
          _ = σ ^ 2 * P := by rw [mul_pow, hsqP]
      rw [sub_nonneg, div_le_iff₀ hσ2_pos]; linarith
    have hfrac_le : σ ^ 2 * (2 : ℝ) ^ (2 * R') / (1 + σ ^ 2 + P + 2 * s) ≤ σ ^ 2 := by
      rw [div_le_iff₀ hden_pos]; nlinarith
    have hσA_nn : 0 ≤ σ ^ 2 - σ ^ 2 * (2 : ℝ) ^ (2 * R') / (1 + σ ^ 2 + P + 2 * s) :=
      sub_nonneg.mpr hfrac_le
    have hsq_A :
        (Real.sqrt (σ ^ 2 * (2 : ℝ) ^ (2 * R') / (1 + σ ^ 2 + P + 2 * s))) ^ 2 =
          σ ^ 2 * (2 : ℝ) ^ (2 * R') / (1 + σ ^ 2 + P + 2 * s) :=
      Real.sq_sqrt (div_nonneg (mul_nonneg hσ2_pos.le (Real.rpow_pos_of_pos zero_lt_two _).le)
        hden_pos.le)
    dsimp only [F]
    rw [max_eq_right hΔ_nn, max_eq_right hσA_nn, hsq_A]
  let K : Set ℝ := Set.Icc (-σ * Real.sqrt P) (σ * Real.sqrt P)
  have hF_cont : ContinuousOn F (Set.univ ×ˢ K) := by
    have hden_pos : ∀ p ∈ (Set.univ ×ˢ K : Set (ℝ × ℝ)), 0 < 1 + σ ^ 2 + P + 2 * p.2 := by
      rintro ⟨_, s⟩ ⟨_, hlo', hhi'⟩
      have hsqP : Real.sqrt P ^ 2 = P := Real.sq_sqrt hP
      have hnn : 0 ≤ (σ - Real.sqrt P) ^ 2 := sq_nonneg _
      nlinarith
    have hc_rpow : ContinuousOn (fun p : ℝ × ℝ ↦ (2 : ℝ) ^ (2 * p.1)) (Set.univ ×ˢ K) :=
      (Continuous.rpow continuous_const (continuous_const.mul continuous_fst)
        (fun _ ↦ Or.inl two_ne_zero)).continuousOn
    have hc_frac :
        ContinuousOn (fun p : ℝ × ℝ ↦ σ ^ 2 * (2 : ℝ) ^ (2 * p.1) / (1 + σ ^ 2 + P + 2 * p.2))
          (Set.univ ×ˢ K) :=
      ContinuousOn.div (continuousOn_const.mul hc_rpow) (by fun_prop)
        (fun p hp ↦ (hden_pos p hp).ne')
    have hc_A :
        ContinuousOn (fun p : ℝ × ℝ ↦
          Real.sqrt (σ ^ 2 * (2 : ℝ) ^ (2 * p.1) / (1 + σ ^ 2 + P + 2 * p.2))) (Set.univ ×ˢ K) :=
      Real.continuous_sqrt.comp_continuousOn hc_frac
    have hc_c : ContinuousOn (fun p : ℝ × ℝ ↦ (σ ^ 2 + p.2) / σ ^ 2) (Set.univ ×ˢ K) :=
      ContinuousOn.div (by fun_prop) continuousOn_const (fun _ _ ↦ hσ2_pos.ne')
    have hmax0 : Continuous (fun y : ℝ ↦ max (0 : ℝ) y) := continuous_const.max continuous_id
    have hc_Δ : ContinuousOn (fun p : ℝ × ℝ ↦ Real.sqrt (max 0 (P - p.2 ^ 2 / σ ^ 2)))
        (Set.univ ×ˢ K) :=
      Real.continuous_sqrt.comp_continuousOn (hmax0.comp_continuousOn
        (continuousOn_const.sub (ContinuousOn.div (continuous_snd.pow 2).continuousOn
          continuousOn_const (fun _ _ ↦ hσ2_pos.ne'))))
    have hc_σA :
        ContinuousOn (fun p : ℝ × ℝ ↦
          Real.sqrt (max 0 (σ ^ 2 - σ ^ 2 * (2 : ℝ) ^ (2 * p.1) / (1 + σ ^ 2 + P + 2 * p.2))))
          (Set.univ ×ˢ K) :=
      Real.continuous_sqrt.comp_continuousOn
        (hmax0.comp_continuousOn (continuousOn_const.sub hc_frac))
    exact (hmax0.comp_continuousOn ((hc_A.mul hc_c).sub
      (ContinuousOn.div (hc_Δ.mul hc_σA) continuousOn_const (fun _ _ ↦ hσ.ne')))).pow 2
  have h_exists_s : ∀ n : ℕ, ∃ s : ℝ,
      s ∈ Set.Icc (corrLowerBound σ P (R - 1 / ((n : ℝ) + 1))) (corrUpperBound σ P) ∧
        lowerBoundAtCorr σ P (R - 1 / ((n : ℝ) + 1)) s ≤ L₀ + 1 / ((n : ℝ) + 1) := by
    intro n
    let Rn := R - 1 / ((n : ℝ) + 1)
    have hRn_lt : Rn < R := by
      dsimp only [Rn]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    have hcap_n : (2 : ℝ) ^ (2 * Rn) - 1 ≤ P := by
      have : (2 : ℝ) ^ (2 * Rn) ≤ (2 : ℝ) ^ (2 * R) :=
        Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
      linarith
    have hne_n :
        (lowerBoundAtCorr σ P Rn ''
          Set.Icc (corrLowerBound σ P Rn) (corrUpperBound σ P)).Nonempty :=
      ⟨lowerBoundAtCorr σ P Rn (corrUpperBound σ P),
        ⟨corrUpperBound σ P, ⟨corrLowerBound_le_corrUpperBound hσ.le hP hcap_n, le_rfl⟩, rfl⟩⟩
    have hinf_lt :
        sInf (lowerBoundAtCorr σ P Rn '' Set.Icc (corrLowerBound σ P Rn) (corrUpperBound σ P)) <
          L₀ + 1 / ((n : ℝ) + 1) := by
      have := hle Rn hRn_lt
      rw [theorem1LowerBound_def] at this
      linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    obtain ⟨_, ⟨s, hs, rfl⟩, hs_lt⟩ := exists_lt_of_csInf_lt hne_n hinf_lt
    exact ⟨s, hs, hs_lt.le⟩
  choose s hs_mem hs_le using h_exists_s
  have hs_K : ∀ n : ℕ, s n ∈ K := fun n ↦
    ⟨le_trans (by rw [corrLowerBound_def]; exact le_max_left _ _) (hs_mem n).1,
      by simpa [corrUpperBound_def] using (hs_mem n).2⟩
  obtain ⟨s₀, hs₀_K, φ, hφ_mono, hφ_lim⟩ := isCompact_Icc.tendsto_subseq hs_K
  have hRn_lim : Tendsto (fun n : ℕ ↦ R - 1 / ((φ n : ℝ) + 1)) atTop (nhds R) := by
    have h1 : Tendsto (fun n : ℕ ↦ 1 / ((φ n : ℝ) + 1)) atTop (nhds 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ_mono.tendsto_atTop
    simpa using (tendsto_const_nhds (x := R)).sub h1
  have hcorr_cont : Continuous (fun r : ℝ ↦ corrLowerBound σ P r) := by
    have hcorr_eq : (fun r : ℝ ↦ corrLowerBound σ P r) =
        fun r ↦ max (-σ * Real.sqrt P) (((2 : ℝ) ^ (2 * r) - 1 - P - σ ^ 2) / 2) :=
      funext fun r ↦ corrLowerBound_def σ P r
    rw [hcorr_eq]
    have hpow_c : Continuous (fun r : ℝ ↦ (2 : ℝ) ^ (2 * r)) :=
      Continuous.rpow continuous_const (continuous_const.mul continuous_id)
        (fun _ ↦ Or.inl two_ne_zero)
    exact continuous_const.max
      ((((hpow_c.sub continuous_const).sub continuous_const).sub continuous_const).div_const 2)
  have hs₀_lo : corrLowerBound σ P R ≤ s₀ :=
    le_of_tendsto_of_tendsto (hcorr_cont.tendsto R |>.comp hRn_lim) hφ_lim
      (Eventually.of_forall fun n ↦ (hs_mem (φ n)).1)
  have hs₀_hi : s₀ ≤ corrUpperBound σ P := by simpa [corrUpperBound_def] using hs₀_K.2
  have hpair_lim :
      Tendsto (fun n : ℕ ↦ (R - 1 / ((φ n : ℝ) + 1), s (φ n))) atTop (nhds (R, s₀)) :=
    hRn_lim.prodMk_nhds hφ_lim
  have hF_lim :
      Tendsto (fun n : ℕ ↦ F (R - 1 / ((φ n : ℝ) + 1), s (φ n))) atTop (nhds (F (R, s₀))) := by
    have hcont_at : ContinuousWithinAt F (Set.univ ×ˢ K) (R, s₀) :=
      hF_cont (R, s₀) ⟨Set.mem_univ R, hs₀_K⟩
    exact hcont_at.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hpair_lim
      (Eventually.of_forall fun n ↦ ⟨Set.mem_univ _, hs_K (φ n)⟩))
  have hF_seq : ∀ n : ℕ, F (R - 1 / ((φ n : ℝ) + 1), s (φ n)) ≤ L₀ + 1 / ((φ n : ℝ) + 1) :=
    fun n ↦ by
      rw [← hF_eq _ _ (hs_mem (φ n)).1 (hs_mem (φ n)).2]
      exact hs_le (φ n)
  have hL₀_lim : Tendsto (fun n : ℕ ↦ L₀ + 1 / ((φ n : ℝ) + 1)) atTop (nhds L₀) := by
    have h1 : Tendsto (fun n : ℕ ↦ 1 / ((φ n : ℝ) + 1)) atTop (nhds 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ_mono.tendsto_atTop
    simpa using (tendsto_const_nhds (x := L₀)).add h1
  have hFR_le : F (R, s₀) ≤ L₀ :=
    le_of_tendsto_of_tendsto hF_lim hL₀_lim (Eventually.of_forall hF_seq)
  have hbdd_below :
      BddBelow (lowerBoundAtCorr σ P R '' Set.Icc (corrLowerBound σ P R) (corrUpperBound σ P)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨_, _, rfl⟩
    exact lowerBoundAtCorr_nonneg σ P R _
  rw [theorem1LowerBound_def]
  refine (csInf_le hbdd_below ⟨s₀, ⟨hs₀_lo, hs₀_hi⟩, rfl⟩).trans ?_
  rw [hF_eq R s₀ hs₀_lo hs₀_hi]
  exact hFR_le

/-- **Theorem 1** (asymptotic converse lower bound, extended-nonnegative form): for `σ > 0`,
`P ≥ 0`, and `P ≥ 2^{2R} - 1`, `ENNReal.ofReal (theorem1LowerBound σ P R) ≤ mmseENNReal σ P R`. -/
theorem theorem_1_lower_bound {σ P R : ℝ} (hσ : 0 < σ) (hP : 0 ≤ P)
    (hcap : (2 : ℝ) ^ (2 * R) - 1 ≤ P) :
    ENNReal.ofReal (theorem1LowerBound σ P R) ≤ mmseENNReal σ P R := by
  refine le_mmseENNReal_of_forall_reliable fun M enc dec hrel ↦ ?_
  obtain ⟨hR, hmeas, hpow, herr⟩ := hrel
  let L₀ := theorem1LowerBound σ P R
  by_contra! hlt
  obtain ⟨B, hB_nn, hB_gt, hB_lt⟩ := ENNReal.lt_iff_exists_real_btwn.mp hlt
  have hB_lt_L₀ : B < L₀ := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hB_nn).mp hB_lt
  have hev_mse :
      ∀ᶠ m : ℕ in atTop, blockMSEENNReal m (M m) σ (enc m) (dec m) < ENNReal.ofReal B :=
    eventually_lt_of_limsup_lt hB_gt
  have hrate_bdd : IsBoundedUnder (· ≥ ·) atTop
      (fun m : ℕ ↦ (m : ℝ)⁻¹ * Real.logb 2 (M m)) := by
    refine isBoundedUnder_of ⟨0, fun m ↦ ?_⟩
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m))
      (Real.logb_nonneg one_lt_two (by exact_mod_cast (M m).pos))
  have hle_B : ∀ R' : ℝ, R' < R → theorem1LowerBound σ P R' ≤ B := by
    intro R' hR'_lt
    let R'' := (R + R') / 2
    have hR''_lt : R'' < R := by dsimp only [R'']; linarith
    have hR'_lt_R'' : R' < R'' := by dsimp only [R'']; linarith
    have hev_rate : ∀ᶠ m : ℕ in atTop, R'' < (m : ℝ)⁻¹ * Real.logb 2 (M m) :=
      eventually_lt_of_lt_liminf (hR''_lt.trans_le hR) hrate_bdd
    have hev_m1 : ∀ᶠ m : ℕ in atTop, 1 ≤ m := eventually_ge_atTop 1
    have hlim_fano :
        Tendsto (fun m : ℕ ↦ (1 - errorProb m (M m) σ (enc m) (dec m)) * R'' - (m : ℝ)⁻¹)
          atTop (nhds R'') := by
      have hinv : Tendsto (fun m : ℕ ↦ (m : ℝ)⁻¹) atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub herr).mul_const R'').sub hinv
    have hev_fano :
        ∀ᶠ m : ℕ in atTop, R' < (1 - errorProb m (M m) σ (enc m) (dec m)) * R'' - (m : ℝ)⁻¹ :=
      hlim_fano.eventually (Ioi_mem_nhds hR'_lt_R'')
    obtain ⟨m, hm1, hmse_m, hrate_m, hfano_m⟩ :=
      (hev_m1.and (hev_mse.and (hev_rate.and hev_fano))).exists
    have hmse_ne_top : blockMSEENNReal m (M m) σ (enc m) (dec m) ≠ ⊤ :=
      ne_top_of_lt (hmse_m.trans hB_lt)
    have hintD := integrable_of_blockMSEENNReal_ne_top (hmeas m hm1).1 (hmeas m hm1).2 hmse_ne_top
    have hmse_real_lt : blockMSE m (M m) σ (enc m) (dec m) < B := by
      rw [blockMSEENNReal_eq_ofReal hm1 hintD] at hmse_m
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg
        (blockMSE_nonneg m (M m) σ (enc m) (dec m))).mp hmse_m
    obtain ⟨hcorr_lo, hcorr_hi, hlb_m⟩ := finite_blocklength_rate_distortion_bound hm1 hσ hP
      (hmeas m hm1).1 (hmeas m hm1).2 (hpow m hm1) hmse_ne_top
    let R_nat := (m : ℝ)⁻¹ * (mutualInfoRV (msgRV (m := m) (M := M m))
      (decodedMsgRV (enc m) (dec m)) (experimentMeasure m (M m) σ)).toReal / Real.log 2
    have hR'_le_Rnat : R' ≤ R_nat := by
      have hf1 := fano_msg_rate_bound hm1 σ (hmeas m hm1).1 (hmeas m hm1).2
      have h1err_nn : 0 ≤ 1 - errorProb m (M m) σ (enc m) (dec m) :=
        sub_nonneg.mpr (errorProb_le_one m (M m) σ (enc m) (dec m))
      have hmul : (1 - errorProb m (M m) σ (enc m) (dec m)) * R'' ≤
          (1 - errorProb m (M m) σ (enc m) (dec m)) * ((m : ℝ)⁻¹ * Real.logb 2 (M m)) :=
        mul_le_mul_of_nonneg_left hrate_m.le h1err_nn
      dsimp only [R_nat]
      linarith
    have hcorr_lo' : corrLowerBound σ P R' ≤ sampleCorr m (M m) σ (enc m) := by
      have hmono : corrLowerBound σ P R' ≤ corrLowerBound σ P R_nat := by
        rw [corrLowerBound_def, corrLowerBound_def]
        exact max_le_max_left _ (div_le_div_of_nonneg_right
          (sub_le_sub_right (sub_le_sub_right (sub_le_sub_right
            (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)) 1) P) (σ ^ 2))
          (by norm_num))
      exact hmono.trans hcorr_lo
    have hterm_mono :
        lowerBoundAtCorr σ P R' (sampleCorr m (M m) σ (enc m)) ≤
          lowerBoundAtCorr σ P R_nat (sampleCorr m (M m) σ (enc m)) := by
      rw [lowerBoundAtCorr_def]
      refine csSup_le ⟨lowerBoundTerm σ P R' _ 1, ⟨1, zero_lt_one, rfl⟩⟩ ?_
      rintro _ ⟨γ, hγ : 0 < γ, rfl⟩
      refine le_trans ?_ (lowerBoundTerm_le_lowerBoundAtCorr hσ hP hcorr_lo hcorr_hi hγ)
      rw [lowerBoundTerm_def, lowerBoundTerm_def]
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_max_left _ _)
        (max_le_max_left 0 (sub_le_sub_right (Real.sqrt_le_sqrt ?_) _)) 2) (by positivity)
      have hden_pos : 0 < 1 + σ ^ 2 + P + 2 * sampleCorr m (M m) σ (enc m) := by
        have hlo_s : -σ * Real.sqrt P ≤ sampleCorr m (M m) σ (enc m) :=
          le_trans (by rw [corrLowerBound_def]; exact le_max_left _ _) hcorr_lo
        have hsqP : Real.sqrt P ^ 2 = P := Real.sq_sqrt hP
        have hnn : 0 ≤ (σ - Real.sqrt P) ^ 2 := sq_nonneg _
        nlinarith
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)) (sq_nonneg σ)) hden_pos.le
    have hbdd_below :
        BddBelow
          (lowerBoundAtCorr σ P R' '' Set.Icc (corrLowerBound σ P R') (corrUpperBound σ P)) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨_, _, rfl⟩
      exact lowerBoundAtCorr_nonneg σ P R' _
    rw [theorem1LowerBound_def]
    exact (csInf_le hbdd_below ⟨sampleCorr m (M m) σ (enc m), ⟨hcorr_lo', hcorr_hi⟩, rfl⟩).trans
      (hterm_mono.trans (hlb_m.trans hmse_real_lt.le))
  linarith [theorem1LowerBound_left_continuous hσ hP hcap hle_B]

/-- **Theorem 1** (real-valued form when `mmseENNReal σ P R ≠ ⊤`). -/
theorem theorem_1_lower_bound_of_ne_top {σ P R : ℝ} (hσ : 0 < σ) (hP : 0 ≤ P)
    (hcap : (2 : ℝ) ^ (2 * R) - 1 ≤ P) (hfin : mmseENNReal σ P R ≠ ⊤) :
    theorem1LowerBound σ P R ≤ mmse σ P R := by
  rw [mmse_def]
  exact (ENNReal.ofReal_le_iff_le_toReal hfin).mp (theorem_1_lower_bound hσ hP hcap)

/-- **Corollary 1** (asymptotic vector Witsenhausen lower bound): for `σ > 0` and `P ≥ 0`,
`witsenhausenLowerBound σ P ≤ mmse σ P 0`. -/
theorem corollary_1_witsenhausen {σ P : ℝ} (hσ : 0 < σ) (hP : 0 ≤ P) :
    witsenhausenLowerBound σ P ≤ mmse σ P 0 := by
  have hcap : (2 : ℝ) ^ (2 * (0 : ℝ)) - 1 ≤ P := by simp [hP]
  have h1 := theorem_1_lower_bound hσ hP hcap
  rw [theorem1LowerBound_zero σ hP] at h1
  let M₀ : ℕ → ℕ+ := fun _ ↦ 1
  let enc₀ : ∀ m, Encoder m (M₀ m) := fun _ p ↦ p.2
  let dec₀ : ∀ m, Decoder m (M₀ m) := fun _ _ ↦ (0, 0)
  have hrel₀ : IsReliableSequence σ P 0 M₀ enc₀ dec₀ := by
    refine ⟨?_, fun _ _ ↦ ⟨measurable_snd, measurable_const⟩, fun m _ j ↦ ?_, ?_⟩
    · simp [M₀]
    · simp [enc₀, msgAvgPowerENNReal_def]
    · have herr0 : (fun m : ℕ ↦ errorProb m (M₀ m) σ (enc₀ m) (dec₀ m)) = fun _ ↦ 0 := by
        ext m; exact errorProb_one m σ (enc₀ m) (dec₀ m)
      rw [herr0]; exact tendsto_const_nhds
  have hmse₀ : ∀ m : ℕ, 1 ≤ m →
      blockMSEENNReal m (M₀ m) σ (enc₀ m) (dec₀ m) = ENNReal.ofReal (σ ^ 2) :=
    fun m hm ↦ by
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
      have hintD : Integrable
          (fun ω ↦ ‖modifiedHostRV (enc₀ m) ω - decodedHostRV (enc₀ m) (dec₀ m) ω‖ ^ 2)
          (experimentMeasure m (M₀ m) σ) := by
        simpa [modifiedHostRV_apply, decodedHostRV_apply, enc₀, dec₀] using
          integrable_norm_sq_hostRV m (M₀ m) σ
      rw [blockMSEENNReal_eq_ofReal hm hintD]
      congr 1
      rw [blockMSE_def]
      have hdiff :
          (∫ ω, ‖modifiedHostRV (enc₀ m) ω - decodedHostRV (enc₀ m) (dec₀ m) ω‖ ^ 2 ∂
            (experimentMeasure m (M₀ m) σ)) = m * σ ^ 2 := by
        simpa [modifiedHostRV_apply, decodedHostRV_apply, enc₀, dec₀] using
          integral_norm_sq_hostRV m (M₀ m) σ
      rw [hdiff]
      field_simp [hm_pos.ne']
  have hlimsup_le : seqLimsupMSEENNReal σ M₀ enc₀ dec₀ ≤ ENNReal.ofReal (σ ^ 2) := by
    rw [seqLimsupMSEENNReal_def]
    refine limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    exact (hmse₀ m hm).le
  have hfin : mmseENNReal σ P 0 ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      ((mmseENNReal_le_of_reliable hrel₀).trans hlimsup_le)
  rw [mmse_def]
  exact (ENNReal.ofReal_le_iff_le_toReal hfin).mp h1

/-- **Theorem 1** (strong converse / capacity impossibility): for `P < 2^{2R} - 1`, no reliable
encoder–decoder sequence exists. -/
theorem theorem_1_converse_impossibility {σ P R : ℝ} (hP : 0 ≤ P)
    (hlt : P < (2 : ℝ) ^ (2 * R) - 1) (M : ℕ → ℕ+) (enc : ∀ m, Encoder m (M m))
    (dec : ∀ m, Decoder m (M m)) :
    ¬ IsReliableSequence σ P R M enc dec := by
  rintro ⟨hR, hmeas, hpow, herr⟩
  let C := (1 / 2) * Real.logb 2 (1 + P)
  have hC_lt_R : C < R := by
    have h1P_pos : 0 < 1 + P := by linarith
    have hlogb : Real.logb 2 (1 + P) < 2 * R :=
      (Real.logb_lt_iff_lt_rpow one_lt_two h1P_pos).mpr (by linarith)
    dsimp only [C]; linarith
  let R' := (R + C) / 2
  have hC_lt_R' : C < R' := by dsimp only [R']; linarith
  have hR'_lt_R : R' < R := by dsimp only [R']; linarith
  have hrate_bdd : IsBoundedUnder (· ≥ ·) atTop
      (fun m : ℕ ↦ (m : ℝ)⁻¹ * Real.logb 2 (M m)) := by
    refine isBoundedUnder_of ⟨0, fun m ↦ ?_⟩
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m))
      (Real.logb_nonneg one_lt_two (by exact_mod_cast (M m).pos))
  have hev_rate : ∀ᶠ m : ℕ in atTop, R' < (m : ℝ)⁻¹ * Real.logb 2 (M m) :=
    eventually_lt_of_lt_liminf (hR'_lt_R.trans_le hR) hrate_bdd
  have hseq_le :
      ∀ᶠ m : ℕ in atTop,
        (1 - errorProb m (M m) σ (enc m) (dec m)) * R' - (m : ℝ)⁻¹ ≤ C := by
    filter_upwards [eventually_ge_atTop 1, hev_rate] with m hm1 hrate_m
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have havg_enn := avgPowerENNReal_le_of_msgAvgPowerENNReal_le m (M m) σ P hP
      (hmeas m hm1).1 (hpow m hm1)
    have hintU := integrable_of_lintegral_ofReal_ne_top
      ((continuous_norm.measurable.comp (measurable_inputRV (hmeas m hm1).1)).pow_const 2)
      (fun _ ↦ sq_nonneg _) (ne_top_of_le_ne_top ENNReal.ofReal_ne_top havg_enn)
    have hpow_real : avgPower m (M m) σ (enc m) ≤ m * P := by
      rw [avgPowerENNReal_eq_ofReal hintU,
        ENNReal.ofReal_le_ofReal_iff (mul_nonneg hm_pos.le hP)] at havg_enn
      exact havg_enn
    have hgenie := genie_awgn_mutualInfo_upper_bound hm1 hP (hmeas m hm1).1 (hmeas m hm1).2
      hintU hpow_real
    let I_M := mutualInfoRV (msgRV (m := m) (M := M m))
      (decodedMsgRV (enc m) (dec m)) (experimentMeasure m (M m) σ)
    have hI_M_ne_top : I_M ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hgenie
    have hI_M_real : I_M.toReal ≤ (m : ℝ) * (2⁻¹ * Real.log (1 + P)) := by
      have h' : ENNReal.ofReal I_M.toReal ≤
          ENNReal.ofReal ((m : ℝ) * (2⁻¹ * Real.log (1 + P))) := by
        rwa [ENNReal.ofReal_toReal hI_M_ne_top]
      exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hm_pos.le
        (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith))))).mp h'
    have hRnat_le_C :
        (m : ℝ)⁻¹ * I_M.toReal / Real.log 2 ≤ C := by
      have hdiv1 : (m : ℝ)⁻¹ * I_M.toReal ≤ 2⁻¹ * Real.log (1 + P) := by
        rw [inv_mul_le_iff₀ hm_pos]; exact hI_M_real
      have hdiv2 := div_le_div_of_nonneg_right hdiv1 hlog2_pos.le
      have hC_eq : (2⁻¹ * Real.log (1 + P)) / Real.log 2 = C := by
        dsimp only [C]; rw [Real.logb]; ring
      linarith
    have hf1 := fano_msg_rate_bound hm1 σ (hmeas m hm1).1 (hmeas m hm1).2
    have h1err_nn : 0 ≤ 1 - errorProb m (M m) σ (enc m) (dec m) :=
      sub_nonneg.mpr (errorProb_le_one m (M m) σ (enc m) (dec m))
    have hmul : (1 - errorProb m (M m) σ (enc m) (dec m)) * R' ≤
        (1 - errorProb m (M m) σ (enc m) (dec m)) * ((m : ℝ)⁻¹ * Real.logb 2 (M m)) :=
      mul_le_mul_of_nonneg_left hrate_m.le h1err_nn
    dsimp only [I_M] at hRnat_le_C
    linarith
  have hlim_seq :
      Tendsto (fun m : ℕ ↦ (1 - errorProb m (M m) σ (enc m) (dec m)) * R' - (m : ℝ)⁻¹)
        atTop (nhds R') := by
    have hinv : Tendsto (fun m : ℕ ↦ (m : ℝ)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub herr).mul_const R').sub hinv
  exact absurd (le_of_tendsto hlim_seq hseq_le) (not_le.mpr hC_lt_R')

/-- **Theorem 1** (infinite asymptotic distortion below capacity): for `P < 2^{2R} - 1`,
`mmseENNReal σ P R = ⊤`. -/
theorem mmseENNReal_eq_top_of_lt_capacity {σ P R : ℝ} (hP : 0 ≤ P)
    (hlt : P < (2 : ℝ) ^ (2 * R) - 1) :
    mmseENNReal σ P R = ⊤ := by
  simp [mmseENNReal_def, theorem_1_converse_impossibility hP hlt]

end AsymptoticConverse

end Papers.arxiv_1003_0520
