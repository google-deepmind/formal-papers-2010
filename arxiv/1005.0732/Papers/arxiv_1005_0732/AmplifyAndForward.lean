module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zoran Hadzi-Velkov, Nikola Zlatanov,
   "Outage rates and outage durations of opportunistic relaying systems", arXiv:1005.0732 (v1),
   https://arxiv.org/abs/1005.0732, DOI: https://doi.org/10.1109/LCOMM.2010.02.091683. Original
   paper copyright (c) 2010 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1005_0732.GeneralOutage
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Amplify-and-Forward Opportunistic Relaying Outage Rate and Outage Duration

Formalizes Section III-C (Equations 20–21 and their combination with Equations 11–12) and the
symmetric fixed-endpoint normalized specialization in Section IV of Zoran Hadzi-Velkov and
Nikola Zlatanov, *Outage Rates and Outage Durations of Opportunistic Relaying Systems*
(`arXiv:1005.0732v1`).

## Main declarations

- `afBesselArg`, `afOutageCDF`, `afOutageCDF_of_pos`, `afOutageCDF_pos`: exact closed-form CDF
  `F_{W_k^{AF}}(Z)` of `W_k^{AF} = α_Sk α_kD / √(C_k + α_kD²)` in Rayleigh fading (Equation 20).
- `measureReal_afSelectionVar_le_eq`, `cdf_map_afSelectionVar_eq`: derivation of Equation 20 via
  the Basset–Macdonald integral representation `Real.besselK_eq_basset_integral` of `K_1`.
- `afDerivFormula`, `hasDerivAt_afSelectionVar`: exact pathwise time derivative of `W_k^{AF}(t)`.
- `afJointCondIntegrand`, `afJointPDF`, `map_afSelectionVar_deriv_eq_withDensity_afJointPDF`:
  joint Lebesgue PDF `f_{W_k^{AF}, Ẇ_k^{AF}}(w, ẇ)` of `(W_k^{AF}(t₀), Ẇ_k^{AF}(t₀))`.
- `afOutageRateFormula`, `afOutageRateFormula_pos`, `riceLevelCrossingRate_afJointPDF_eq`: exact
  single-integral average outage rate `N_k(Z)` of `W_k^{AF}(t)` (Equation 21).
- `afBranchOutageRate`, `afSystemOutageRate_eq`, `afSystemOutageDuration_eq`,
  `afNormalizedSystemOutageRate_eq`, `afNormalizedSystemOutageDuration_eq`: system AOR/AOD
  (Equations 11–12, 20–21) and Doppler-normalized specialization in Section IV.

## Source correspondence

- `Outage_Rates_Opportunistic_Relaying_Arxiv.tex`, Section III-C (Equations 20–21: `\label{18}`,
  `\label{19}`) and Section IV.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal

namespace Papers.arxiv_1005_0732

noncomputable section

/-! ### Exact CDF of the fixed-gain AF selection variable (Equation 20) -/

/-- Argument `b_k(Z) = 2 Z √(C_k / (Ω_Sk Ω_kD))` of `K_1` in `F_{W_k^{AF}}(Z)` (Equation 20). -/
def afBesselArg (C_k Ω_Sk Ω_kD Z : ℝ) : ℝ := 2 * Z * Real.sqrt (C_k / (Ω_Sk * Ω_kD))

/-- Unfolding equation for `afBesselArg`. -/
theorem afBesselArg_def (C_k Ω_Sk Ω_kD Z : ℝ) :
    afBesselArg C_k Ω_Sk Ω_kD Z = 2 * Z * Real.sqrt (C_k / (Ω_Sk * Ω_kD)) := by
  unfold afBesselArg; rfl

/-- `afBesselArg` is strictly positive when `0 < C_k`, `0 < Ω_Sk`, `0 < Ω_kD`, and `0 < Z`. -/
theorem afBesselArg_pos {C_k Ω_Sk Ω_kD Z : ℝ}
    (hC : 0 < C_k) (hSk : 0 < Ω_Sk) (hkD : 0 < Ω_kD) (hZ : 0 < Z) :
    0 < afBesselArg C_k Ω_Sk Ω_kD Z := by rw [afBesselArg_def]; positivity

/-- Exact cumulative distribution function `F_{W_k^{AF}}(Z)` of the fixed-gain AF selection
variable `W_k^{AF} = α_Sk α_kD / √(C_k + α_kD²)` in Rayleigh fading (Equation 20). -/
def afOutageCDF (C_k Ω_Sk Ω_kD Z : ℝ) : ℝ := if Z ≤ 0 then 0
  else 1 - afBesselArg C_k Ω_Sk Ω_kD Z * Real.exp (-Z ^ 2 / Ω_Sk) *
    Real.besselK 1 (afBesselArg C_k Ω_Sk Ω_kD Z)

/-- Unfolding equation for `afOutageCDF`. -/
theorem afOutageCDF_def (C_k Ω_Sk Ω_kD Z : ℝ) : afOutageCDF C_k Ω_Sk Ω_kD Z = if Z ≤ 0 then 0
      else 1 - afBesselArg C_k Ω_Sk Ω_kD Z * Real.exp (-Z ^ 2 / Ω_Sk) *
        Real.besselK 1 (afBesselArg C_k Ω_Sk Ω_kD Z) := by unfold afOutageCDF; rfl

/-- `afOutageCDF` vanishes for non-positive outage thresholds `Z ≤ 0`. -/
@[simp]
theorem afOutageCDF_of_nonpos {Z : ℝ} (hZ : Z ≤ 0) (C_k Ω_Sk Ω_kD : ℝ) :
    afOutageCDF C_k Ω_Sk Ω_kD Z = 0 := by rw [afOutageCDF_def, ite_eq_left hZ]

/-- Closed-form expression for `afOutageCDF` at positive thresholds `0 < Z` (Equation 20). -/
@[simp]
theorem afOutageCDF_of_pos (C_k Ω_Sk Ω_kD : ℝ) {Z : ℝ} (hZ : 0 < Z) :
    afOutageCDF C_k Ω_Sk Ω_kD Z =
      1 - 2 * Z * Real.sqrt (C_k / (Ω_Sk * Ω_kD)) * Real.exp (-Z ^ 2 / Ω_Sk) *
        Real.besselK 1 (2 * Z * Real.sqrt (C_k / (Ω_Sk * Ω_kD))) := by
  rw [afOutageCDF_def, ite_eq_right (not_le.mpr hZ), afBesselArg_def]

private lemma nullSingletonClass_rayleighMeasure (Ω : ℝ) :
    NullSingletonClass (rayleighMeasure Ω) := by
  rw [rayleighMeasure_def, TauCeti.Probability.weibullMeasure_def]; infer_instance

private lemma rayleighMeasure_eq_withDensity (Ω : ℝ) :
    rayleighMeasure Ω = volume.withDensity (fun x ↦ ENNReal.ofReal (rayleighPDFReal Ω x)) := by
  rw [rayleighMeasure_def, TauCeti.Probability.weibullMeasure_def]
  congr 1; ext x; rw [TauCeti.Probability.weibullPDF_eq_ofReal, rayleighPDFReal_def]

private lemma rayleighMeasure_Iic_zero {Ω : ℝ} (hΩ : 0 < Ω) : rayleighMeasure Ω (Iic 0) = 0 := by
  have hprob := isProbabilityMeasure_rayleighMeasure hΩ
  have hreal : (rayleighMeasure Ω).real (Iic 0) = 0 := by
    rw [← cdf_eq_real, cdf_rayleighMeasure_eq hΩ 0, ite_eq_left le_rfl]
  rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at hreal
  exact hreal.resolve_right (measure_ne_top _ _)

private lemma rayleighMeasure_Ioo_zero_pos {Ω b : ℝ} (hΩ : 0 < Ω) (hb : 0 < b) :
    0 < rayleighMeasure Ω (Ioo 0 b) := by
  have hprob := isProbabilityMeasure_rayleighMeasure hΩ
  have hnull := nullSingletonClass_rayleighMeasure Ω
  have hreal : 0 < (rayleighMeasure Ω).real (Ioo 0 b) := by
    have hIoc : (rayleighMeasure Ω).real (Ioc 0 b) = (rayleighMeasure Ω).real (Ioo 0 b) := by
      rw [← Ioo_union_right hb, measureReal_union (by simp) (measurableSet_singleton b)]
      simp [measureReal_def, measure_singleton b]
    have hu := measureReal_union (μ := rayleighMeasure Ω)
      (Iic_disjoint_Ioc (a := (0 : ℝ)) (b := 0) (c := b) le_rfl) measurableSet_Ioc
    rw [Iic_union_Ioc_eq_Iic hb.le, ← cdf_eq_real, ← cdf_eq_real, cdf_rayleighMeasure_eq hΩ b,
      ite_eq_right (not_le.mpr hb), cdf_rayleighMeasure_eq hΩ 0, ite_eq_left le_rfl] at hu
    have hexp : Real.exp (-b ^ 2 / Ω) < 1 :=
      Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_lt_zero.mpr (sq_pos_of_pos hb)) hΩ)
    linarith
  exact (ENNReal.toReal_pos_iff.mp hreal).1

private lemma afSelectionVar_pos {C_k x y : ℝ} (hC : 0 < C_k) (hx : 0 < x) (hy : 0 < y) :
    0 < afSelectionVar C_k x y := by rw [afSelectionVar_def]; positivity

private lemma lt_afSelectionVar_iff {C_k x y Z : ℝ} (hC : 0 < C_k) (hy : 0 < y) :
    Z < afSelectionVar C_k x y ↔ Z * Real.sqrt (C_k + y ^ 2) / y < x := by
  have hrad : 0 < Real.sqrt (C_k + y ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [afSelectionVar_def, lt_div_iff₀ hrad, div_lt_iff₀ hy]

private lemma integral_radial_basset_eq {C_k Ω_Sk Ω_kD Z : ℝ}
    (hC : 0 < C_k) (hSk : 0 < Ω_Sk) (hkD : 0 < Ω_kD) (hZ : 0 < Z) : (∫ y in Ioi (0 : ℝ),
        (2 * y / Ω_kD) * Real.exp (-(y ^ 2 / Ω_kD + Z ^ 2 * C_k / (Ω_Sk * y ^ 2)))) =
      afBesselArg C_k Ω_Sk Ω_kD Z * Real.besselK 1 (afBesselArg C_k Ω_Sk Ω_kD Z) := by
  set a : ℝ := Z ^ 2 * C_k / Ω_Sk; have ha : 0 < a := by positivity
  set s : ℝ := Z * Real.sqrt (C_k * Ω_kD / Ω_Sk); have hs : 0 < s := by positivity
  set b : ℝ := afBesselArg C_k Ω_Sk Ω_kD Z; have hb : 0 < b := afBesselArg_pos hC hSk hkD hZ
  have hs_div : s / Ω_kD = b / 2 := by
    have hsq : (s / Ω_kD) ^ 2 = (b / 2) ^ 2 := by
      dsimp only [s, b]; rw [afBesselArg_def]; simp only [div_pow, mul_pow]
      rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)];
        field_simp [hSk.ne', hkD.ne']
    nlinarith [div_pos hs hkD, half_pos hb]
  have ha_div : a / s = b / 2 := by
    have hsq : (a / s) ^ 2 = (b / 2) ^ 2 := by
      dsimp only [a, s, b]; rw [afBesselArg_def]; simp only [div_pow, mul_pow]
      rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      field_simp [hC.ne', hSk.ne', hkD.ne', hZ.ne']
    nlinarith [div_pos ha hs, half_pos hb]
  let g : ℝ → ℝ := fun v ↦ Real.exp (-(v / Ω_kD + a / v))
  have hstep1 : (∫ y in Ioi (0 : ℝ),
        (2 * y / Ω_kD) * Real.exp (-(y ^ 2 / Ω_kD + Z ^ 2 * C_k / (Ω_Sk * y ^ 2)))) =
        Ω_kD⁻¹ * ∫ v in Ioi (0 : ℝ), g v := by
    have hcongr : (fun y : ℝ ↦
          (2 * y / Ω_kD) * Real.exp (-(y ^ 2 / Ω_kD + Z ^ 2 * C_k / (Ω_Sk * y ^ 2)))) =
          fun y : ℝ ↦ Ω_kD⁻¹ * (((2 : ℝ) * y ^ ((2 : ℝ) - 1)) • g (y ^ (2 : ℝ))) := by
      ext y; dsimp only [g, a]
      rw [smul_eq_mul, Real.rpow_ofNat, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one,
        show -(y ^ 2 / Ω_kD + Z ^ 2 * C_k / (Ω_Sk * y ^ 2)) =
          -(y ^ 2 / Ω_kD + Z ^ 2 * C_k / Ω_Sk / y ^ 2) by ring]; ring
    rw [hcongr, integral_const_mul, integral_comp_rpow_Ioi_of_pos two_pos]
  have hstep2 : (∫ v in Ioi (0 : ℝ), g v) =
      s * ∫ u in Ioi (0 : ℝ), u ^ ((1 : ℝ) - 1) * Real.exp (-(b / 2) * (u + u⁻¹)) := by
    have hmul := integral_comp_mul_left_Ioi g 0 hs; rw [mul_zero, smul_eq_mul] at hmul
    rw [show (∫ v in Ioi (0 : ℝ), g v) = s * ∫ u in Ioi (0 : ℝ), g (s * u) by
      rw [hmul, ← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]]
    congr 1; refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_; dsimp only [g]
    rw [sub_self, Real.rpow_zero, one_mul,
      show -((s * u) / Ω_kD + a / (s * u)) = -((s / Ω_kD) * u + (a / s) * u⁻¹) by ring,
      hs_div, ha_div]; ring_nf
  have hbasset : (∫ u in Ioi (0 : ℝ), u ^ ((1 : ℝ) - 1) * Real.exp (-(b / 2) * (u + u⁻¹))) =
      2 * Real.besselK 1 b := by linarith [Real.besselK_eq_basset_integral 1 hb]
  rw [hstep1, hstep2, hbasset,
    show Ω_kD⁻¹ * (s * (2 * Real.besselK 1 b)) = (2 * (s / Ω_kD)) * Real.besselK 1 b by ring,
    hs_div]; ring

/-- **Equation 20 (`\label{18}`, probabilistic CDF)**: For independent Rayleigh channel gains
`α_Sk ~ rayleighMeasure Ω_Sk` and `α_kD ~ rayleighMeasure Ω_kD` (`0 < C_k`, `0 < Ω_Sk`,
`0 < Ω_kD`), `Pr{W_k^{AF} ≤ Z} = afOutageCDF C_k Ω_Sk Ω_kD Z`. -/
theorem measureReal_afSelectionVar_le_eq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {α_Sk α_kD : Ω → ℝ} {C_k Ω_Sk Ω_kD : ℝ}
    (hC : 0 < C_k) (hSk : 0 < Ω_Sk) (hkD : 0 < Ω_kD) (hindep : IndepFun α_Sk α_kD P)
    (hlaw_Sk : HasLaw α_Sk (rayleighMeasure Ω_Sk) P)
    (hlaw_kD : HasLaw α_kD (rayleighMeasure Ω_kD) P) (Z : ℝ) :
    P.real {ω | afSelectionVar C_k (α_Sk ω) (α_kD ω) ≤ Z} = afOutageCDF C_k Ω_Sk Ω_kD Z := by
  let μX : Measure ℝ := rayleighMeasure Ω_Sk; let μY : Measure ℝ := rayleighMeasure Ω_kD
  have hprobX := isProbabilityMeasure_rayleighMeasure hSk
  have hprobY := isProbabilityMeasure_rayleighMeasure hkD
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | afSelectionVar C_k p.1 p.2 ≤ Z}
  have hφ_meas : Measurable (fun p : ℝ × ℝ ↦ afSelectionVar C_k p.1 p.2) := by
    rw [show (fun p : ℝ × ℝ ↦ afSelectionVar C_k p.1 p.2) =
      fun p ↦ p.1 * p.2 / Real.sqrt (C_k + p.2 ^ 2) from funext fun p ↦ afSelectionVar_def ..]
    fun_prop
  have hS_meas : MeasurableSet S := hφ_meas measurableSet_Iic
  have hmap_prod : P.map (fun ω ↦ (α_Sk ω, α_kD ω)) = μX.prod μY := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map
      hlaw_Sk.aemeasurable hlaw_kD.aemeasurable).mp hindep, hlaw_Sk.map_eq, hlaw_kD.map_eq]
  change P.real ((fun ω ↦ (α_Sk ω, α_kD ω)) ⁻¹' S) = _
  rw [← map_measureReal_apply_of_aemeasurable
    (hlaw_Sk.aemeasurable.prodMk hlaw_kD.aemeasurable) hS_meas, hmap_prod]
  rcases le_or_gt Z 0 with hZ | hZ
  · rw [afOutageCDF_of_nonpos hZ]
    have hsub : S ⊆ (Iic (0 : ℝ) ×ˢ univ) ∪ (univ ×ˢ Iic (0 : ℝ)) := by
      intro p hp; by_cases hx : p.1 ≤ 0
      · exact Or.inl ⟨hx, trivial⟩
      · by_cases hy : p.2 ≤ 0
        · exact Or.inr ⟨trivial, hy⟩
        · exact absurd (hZ.trans_lt (afSelectionVar_pos hC (not_le.mp hx) (not_le.mp hy)))
            (not_lt_of_ge hp)
    have hnull : (μX.prod μY) ((Iic (0 : ℝ) ×ˢ univ) ∪ (univ ×ˢ Iic (0 : ℝ))) = 0 :=
      measure_union_null (by rw [Measure.prod_prod, rayleighMeasure_Iic_zero hSk, zero_mul])
        (by rw [Measure.prod_prod, rayleighMeasure_Iic_zero hkD, mul_zero])
    rw [measureReal_def, measure_mono_null hsub hnull, ENNReal.toReal_zero]
  · have hcompl : (μX.prod μY).real S = 1 - (μX.prod μY).real Sᶜ := by
      have hu := measureReal_union_add_inter (μ := μX.prod μY) (s := S) hS_meas.compl
      rw [union_compl_self, inter_compl_self, measureReal_empty, add_zero,
        measureReal_def, measure_univ, ENNReal.toReal_one] at hu; linarith
    rw [hcompl]
    have hSc_eq : Sᶜ = {p : ℝ × ℝ | Z < afSelectionVar C_k p.1 p.2} := by ext p; simp [S]
    have hIoi_eq : (∫⁻ y, μX {x | (x, y) ∈ Sᶜ} ∂μY) =
        ∫⁻ y in Ioi (0 : ℝ), μX {x | (x, y) ∈ Sᶜ} ∂μY := by
      have hdecomp := lintegral_union (μ := μY) (f := fun y ↦ μX {x | (x, y) ∈ Sᶜ})
        (A := Iic (0 : ℝ)) (B := Ioi (0 : ℝ)) measurableSet_Ioi (Iic_disjoint_Ioi le_rfl)
      rw [Iic_union_Ioi, setLIntegral_univ,
        setLIntegral_measure_zero _ _ (rayleighMeasure_Iic_zero hkD), zero_add] at hdecomp
      exact hdecomp
    let inner : ℝ → ℝ := fun y ↦ Real.exp (-(Z * Real.sqrt (C_k + y ^ 2) / y) ^ 2 / Ω_Sk)
    have hsec_eq : ∀ y ∈ Ioi (0 : ℝ), μX {x | (x, y) ∈ Sᶜ} = ENNReal.ofReal (inner y) := by
      intro y (hy : 0 < y)
      have hset_x : {x | (x, y) ∈ Sᶜ} = Ioi (Z * Real.sqrt (C_k + y ^ 2) / y) := by
        ext x; rw [hSc_eq]; exact lt_afSelectionVar_iff hC hy
      have hrad : 0 < Real.sqrt (C_k + y ^ 2) := Real.sqrt_pos.mpr (by positivity)
      rw [hset_x, ← ENNReal.ofReal_toReal (measure_ne_top μX _), ← measureReal_def,
        measureReal_Ioi_rayleighMeasure hSk (by positivity)]
    have hinner_nn : ∀ y, 0 ≤ inner y := fun _ ↦ (Real.exp_pos _).le
    have hinner_int : IntegrableOn inner (Ioi 0) μY := by
      refine Integrable.integrableOn (Integrable.mono' (integrable_const (1 : ℝ))
        (by dsimp only [inner]; fun_prop : Measurable inner).aestronglyMeasurable
        (Eventually.of_forall fun y ↦ ?_))
      rw [Real.norm_of_nonneg (hinner_nn y)]
      exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (sq_nonneg _)) hSk.le)
    have hreal_Sc : (μX.prod μY).real Sᶜ = ∫ y in Ioi (0 : ℝ), inner y ∂μY := by
      rw [measureReal_def, Measure.prod_apply_symm hS_meas.compl]
      change (∫⁻ y, μX {x | (x, y) ∈ Sᶜ} ∂μY).toReal = _
      rw [hIoi_eq, setLIntegral_congr_fun measurableSet_Ioi hsec_eq,
        ← ofReal_integral_eq_lintegral_ofReal hinner_int (Eventually.of_forall hinner_nn),
        ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioi fun y _ ↦ hinner_nn y)]
    have hbochner : (∫ y in Ioi (0 : ℝ), inner y ∂μY) = Real.exp (-Z ^ 2 / Ω_Sk) *
            ∫ y in Ioi (0 : ℝ),
              (2 * y / Ω_kD) * Real.exp (-(y ^ 2 / Ω_kD + Z ^ 2 * C_k / (Ω_Sk * y ^ 2))) := by
      dsimp only [μY];
        rw [← integral_indicator measurableSet_Ioi, integral_rayleighMeasure_eq Ω_kD]
      have hcongr : (fun y : ℝ ↦ rayleighPDFReal Ω_kD y * (Ioi (0 : ℝ)).indicator inner y) =
            (Ioi (0 : ℝ)).indicator (fun y : ℝ ↦ Real.exp (-Z ^ 2 / Ω_Sk) * ((2 * y / Ω_kD) *
                  Real.exp (-(y ^ 2 / Ω_kD + Z ^ 2 * C_k / (Ω_Sk * y ^ 2))))) := by
        ext y; by_cases hy : y ∈ Ioi (0 : ℝ)
        · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, rayleighPDFReal_of_pos hkD hy]
          dsimp only [inner]
          have harg : -(Z * Real.sqrt (C_k + y ^ 2) / y) ^ 2 / Ω_Sk =
              -Z ^ 2 / Ω_Sk + (-Z ^ 2 * C_k / (Ω_Sk * y ^ 2)) := by
            rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)];
              field_simp [hSk.ne', hy.ne']; ring
          rw [harg, Real.exp_add, show (2 * y / Ω_kD * Real.exp (-y ^ 2 / Ω_kD)) *
                (Real.exp (-Z ^ 2 / Ω_Sk) * Real.exp (-Z ^ 2 * C_k / (Ω_Sk * y ^ 2))) =
              Real.exp (-Z ^ 2 / Ω_Sk) * ((2 * y / Ω_kD) *
                (Real.exp (-y ^ 2 / Ω_kD) * Real.exp (-Z ^ 2 * C_k / (Ω_Sk * y ^ 2)))) by ring,
            ← Real.exp_add, show -y ^ 2 / Ω_kD + -Z ^ 2 * C_k / (Ω_Sk * y ^ 2) =
              -(y ^ 2 / Ω_kD + Z ^ 2 * C_k / (Ω_Sk * y ^ 2)) by ring]
        · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, mul_zero]
      rw [hcongr, integral_indicator measurableSet_Ioi, integral_const_mul]
    rw [hreal_Sc, hbochner, integral_radial_basset_eq hC hSk hkD hZ, afOutageCDF_def,
      ite_eq_right (not_le.mpr hZ)]; ring

/-- **Equation 20 (`\label{18}`, canonical product-law CDF)** for `(rayleighMeasure Ω_Sk).prod
(rayleighMeasure Ω_kD)`. -/
theorem cdf_map_afSelectionVar_eq {C_k Ω_Sk Ω_kD : ℝ}
    (hC : 0 < C_k) (hSk : 0 < Ω_Sk) (hkD : 0 < Ω_kD) (Z : ℝ) :
    cdf (((rayleighMeasure Ω_Sk).prod (rayleighMeasure Ω_kD)).map
      (fun p : ℝ × ℝ ↦ afSelectionVar C_k p.1 p.2)) Z = afOutageCDF C_k Ω_Sk Ω_kD Z := by
  let μX : Measure ℝ := rayleighMeasure Ω_Sk; let μY : Measure ℝ := rayleighMeasure Ω_kD
  have hprobX := isProbabilityMeasure_rayleighMeasure hSk
  have hprobY := isProbabilityMeasure_rayleighMeasure hkD
  let P : Measure (ℝ × ℝ) := μX.prod μY
  have hφ_meas : Measurable (fun p : ℝ × ℝ ↦ afSelectionVar C_k p.1 p.2) := by
    rw [show (fun p : ℝ × ℝ ↦ afSelectionVar C_k p.1 p.2) =
      fun p ↦ p.1 * p.2 / Real.sqrt (C_k + p.2 ^ 2) from funext fun p ↦ afSelectionVar_def ..]
    fun_prop
  have hindep : IndepFun (Prod.fst : ℝ × ℝ → ℝ) Prod.snd P := by
    rw [indepFun_iff_map_prod_eq_prod_map_map
      measurable_fst.aemeasurable measurable_snd.aemeasurable]
    simp [P, Measure.map_fst_prod, Measure.map_snd_prod]
  rw [cdf_eq_real, map_measureReal_apply hφ_meas measurableSet_Iic]
  exact measureReal_afSelectionVar_le_eq hC hSk hkD hindep
    ⟨measurable_fst.aemeasurable, by dsimp only [P, μX]; simp [Measure.map_fst_prod]⟩
    ⟨measurable_snd.aemeasurable, by dsimp only [P, μY]; simp [Measure.map_snd_prod]⟩ Z

/-- `afOutageCDF` lies in `[0, 1]` whenever `0 < C_k`, `0 < Ω_Sk`, and `0 < Ω_kD`. -/
theorem afOutageCDF_nonneg {C_k Ω_Sk Ω_kD : ℝ}
    (hC : 0 < C_k) (hSk : 0 < Ω_Sk) (hkD : 0 < Ω_kD) (Z : ℝ) :
    0 ≤ afOutageCDF C_k Ω_Sk Ω_kD Z := by
  have hprobX := isProbabilityMeasure_rayleighMeasure hSk
  have hprobY := isProbabilityMeasure_rayleighMeasure hkD
  rw [← cdf_map_afSelectionVar_eq hC hSk hkD Z]; exact cdf_nonneg _ Z

/-- `afOutageCDF` is at most `1` whenever `0 < C_k`, `0 < Ω_Sk`, and `0 < Ω_kD`. -/
theorem afOutageCDF_le_one {C_k Ω_Sk Ω_kD : ℝ}
    (hC : 0 < C_k) (hSk : 0 < Ω_Sk) (hkD : 0 < Ω_kD) (Z : ℝ) :
    afOutageCDF C_k Ω_Sk Ω_kD Z ≤ 1 := by
  have hprobX := isProbabilityMeasure_rayleighMeasure hSk
  have hprobY := isProbabilityMeasure_rayleighMeasure hkD
  rw [← cdf_map_afSelectionVar_eq hC hSk hkD Z]; exact cdf_le_one _ Z

/-- **Strict positivity of `afOutageCDF`** for `0 < Z` (`0 < C_k`, `0 < Ω_Sk`, `0 < Ω_kD`),
guaranteeing nonzero branch CDF denominators in Equation 12
  (`systemOutageDuration_eq_inv_sum_div`).
-/
theorem afOutageCDF_pos {C_k Ω_Sk Ω_kD Z : ℝ}
    (hC : 0 < C_k) (hSk : 0 < Ω_Sk) (hkD : 0 < Ω_kD) (hZ : 0 < Z) :
    0 < afOutageCDF C_k Ω_Sk Ω_kD Z := by
  let μX : Measure ℝ := rayleighMeasure Ω_Sk; let μY : Measure ℝ := rayleighMeasure Ω_kD
  have hprobX := isProbabilityMeasure_rayleighMeasure hSk
  have hprobY := isProbabilityMeasure_rayleighMeasure hkD
  let P : Measure (ℝ × ℝ) := μX.prod μY
  have hindep : IndepFun (Prod.fst : ℝ × ℝ → ℝ) Prod.snd P := by
    rw [indepFun_iff_map_prod_eq_prod_map_map
      measurable_fst.aemeasurable measurable_snd.aemeasurable]
    simp [P, Measure.map_fst_prod, Measure.map_snd_prod]
  rw [← measureReal_afSelectionVar_le_eq hC hSk hkD hindep
    ⟨measurable_fst.aemeasurable, by dsimp only [P, μX]; simp [Measure.map_fst_prod]⟩
    ⟨measurable_snd.aemeasurable, by dsimp only [P, μY]; simp [Measure.map_snd_prod]⟩ Z]
  have hsub : Ioo (0 : ℝ) Z ×ˢ Ioo (0 : ℝ) 1 ⊆
      {p : ℝ × ℝ | afSelectionVar C_k p.1 p.2 ≤ Z} := by
    rintro ⟨x, y⟩ ⟨⟨hx0, hxZ⟩, ⟨hy0, _⟩⟩; rw [mem_ofPred_eq, afSelectionVar_def]
    have hrad_gt : y < Real.sqrt (C_k + y ^ 2) := by
      calc y = Real.sqrt (y ^ 2) := (Real.sqrt_sq hy0.le).symm
        _ < Real.sqrt (C_k + y ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg y) (by linarith)
    have hfrac_lt : y / Real.sqrt (C_k + y ^ 2) < 1 :=
      (div_lt_one (hy0.trans hrad_gt)).mpr hrad_gt
    nlinarith [show x * y / Real.sqrt (C_k + y ^ 2) = x * (y / Real.sqrt (C_k + y ^ 2)) by ring]
  have hbox_pos : 0 < P (Ioo (0 : ℝ) Z ×ˢ Ioo (0 : ℝ) 1) := by
    rw [Measure.prod_prod]; exact ENNReal.mul_pos (rayleighMeasure_Ioo_zero_pos hSk hZ).ne'
      (rayleighMeasure_Ioo_zero_pos hkD zero_lt_one).ne'
  rw [measureReal_def]
  exact ENNReal.toReal_pos (hbox_pos.trans_le (measure_mono hsub)).ne' (measure_ne_top P _)

/-! ### Pathwise derivative and joint PDF of `(W_k^{AF}(t), Ẇ_k^{AF}(t))` -/

/-- Pathwise time derivative formula for `W_k^{AF}(t) = α_Sk(t) α_kD(t) / √(C_k + α_kD(t)²)`. -/
def afDerivFormula (C_k α_Sk α_kD αdot_Sk αdot_kD : ℝ) : ℝ :=
  (α_kD / Real.sqrt (C_k + α_kD ^ 2)) * αdot_Sk +
    (α_Sk * C_k / (Real.sqrt (C_k + α_kD ^ 2)) ^ 3) * αdot_kD

/-- Unfolding equation for `afDerivFormula`. -/
theorem afDerivFormula_def (C_k α_Sk α_kD αdot_Sk αdot_kD : ℝ) :
    afDerivFormula C_k α_Sk α_kD αdot_Sk αdot_kD =
      (α_kD / Real.sqrt (C_k + α_kD ^ 2)) * αdot_Sk +
        (α_Sk * C_k / (Real.sqrt (C_k + α_kD ^ 2)) ^ 3) * αdot_kD := by
  unfold afDerivFormula; rfl

/-- Pathwise derivative of `t ↦ afSelectionVar C_k (α_Sk t) (α_kD t)` at `t₀` for `0 < C_k`. -/
theorem hasDerivAt_afSelectionVar {C_k t₀ αdot_Sk αdot_kD : ℝ} {α_Sk α_kD : ℝ → ℝ}
    (hC : 0 < C_k) (hSk : HasDerivAt α_Sk αdot_Sk t₀) (hkD : HasDerivAt α_kD αdot_kD t₀) :
    HasDerivAt (fun t ↦ afSelectionVar C_k (α_Sk t) (α_kD t))
      (afDerivFormula C_k (α_Sk t₀) (α_kD t₀) αdot_Sk αdot_kD) t₀ := by
  rw [show (fun t ↦ afSelectionVar C_k (α_Sk t) (α_kD t)) =
      fun t ↦ (α_Sk t * α_kD t) / Real.sqrt (C_k + α_kD t ^ 2) from
        funext fun t ↦ afSelectionVar_def .., afDerivFormula_def]
  have hinner : HasDerivAt (fun t ↦ C_k + α_kD t ^ 2)
      ((2 : ℕ) * α_kD t₀ ^ (2 - 1) * αdot_kD) t₀ := by
    simpa only [Pi.pow_apply] using (hkD.pow 2).const_add C_k
  have hsqrt := HasDerivAt.sqrt hinner (by positivity : C_k + α_kD t₀ ^ 2 ≠ 0)
  have hs_pos : 0 < Real.sqrt (C_k + α_kD t₀ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  refine ((hSk.mul hkD).div hsqrt hs_pos.ne').congr_deriv ?_
  have hsq : (Real.sqrt (C_k + α_kD t₀ ^ 2)) ^ 2 = C_k + α_kD t₀ ^ 2 := Real.sq_sqrt (by
    positivity)
  rw [show (Real.sqrt (C_k + α_kD t₀ ^ 2)) ^ 3 =
    (C_k + α_kD t₀ ^ 2) * Real.sqrt (C_k + α_kD t₀ ^ 2) by
      rw [show (Real.sqrt (C_k + α_kD t₀ ^ 2)) ^ 3 =
        (Real.sqrt (C_k + α_kD t₀ ^ 2)) ^ 2 * Real.sqrt (C_k + α_kD t₀ ^ 2) by ring, hsq]]
  simp only [Pi.mul_apply]; field_simp [hs_pos.ne',
    (by positivity : (C_k + α_kD t₀ ^ 2) * Real.sqrt (C_k + α_kD t₀ ^ 2) ≠ 0)]
  push_cast; rw [hsq]; ring

/-- Conditional variance `σ_{Ẇ_k^{AF} | W_k^{AF} = w, α_kD = y}² : ℝ≥0` of `Ẇ_k^{AF}` given
`W_k^{AF} = w` and `α_kD = y`. -/
def afCondDerivVar (C_k : ℝ) (v_Sk v_kD : NNReal) (w y : ℝ) : NNReal :=
  ⟨(y / Real.sqrt (C_k + y ^ 2)) ^ 2, sq_nonneg _⟩ * v_Sk +
    ⟨(w * C_k / (y * (C_k + y ^ 2))) ^ 2, sq_nonneg _⟩ * v_kD

/-- Unfolding equation for `afCondDerivVar`. -/
theorem afCondDerivVar_def (C_k : ℝ) (v_Sk v_kD : NNReal) (w y : ℝ) :
    afCondDerivVar C_k v_Sk v_kD w y = ⟨(y / Real.sqrt (C_k + y ^ 2)) ^ 2, sq_nonneg _⟩ * v_Sk +
        ⟨(w * C_k / (y * (C_k + y ^ 2))) ^ 2, sq_nonneg _⟩ * v_kD := by unfold afCondDerivVar; rfl

private lemma coe_afCondDerivVar_eq {C_k : ℝ} (hC : 0 < C_k) (v_Sk v_kD : NNReal)
    {w y : ℝ} (hy : 0 < y) :
    (afCondDerivVar C_k v_Sk v_kD w y : ℝ) = (y ^ 2 / (C_k + y ^ 2) ^ 2) *
        ((v_Sk : ℝ) * (y ^ 2 + C_k) + (1 / y ^ 4) * (v_kD : ℝ) * C_k ^ 2 * w ^ 2) := by
  rw [afCondDerivVar_def]; change (y / Real.sqrt (C_k + y ^ 2)) ^ 2 * (v_Sk : ℝ) +
    (w * C_k / (y * (C_k + y ^ 2))) ^ 2 * (v_kD : ℝ) = _
  rw [div_pow, div_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ C_k + y ^ 2)]
  field_simp [hy.ne', (by positivity : C_k + y ^ 2 ≠ 0)]; ring

private lemma afCondDerivVar_ne_zero {C_k : ℝ} (hC : 0 < C_k) {v_Sk v_kD : NNReal}
    (hv : 0 < (v_Sk : ℝ) + (v_kD : ℝ)) {w y : ℝ} (hw : 0 < w) (hy : 0 < y) :
    afCondDerivVar C_k v_Sk v_kD w y ≠ 0 := by
  rw [← NNReal.coe_ne_zero, coe_afCondDerivVar_eq hC v_Sk v_kD hy]
  have h1 : 0 < y ^ 2 / (C_k + y ^ 2) ^ 2 := by positivity
  have h2 : 0 < (v_Sk : ℝ) * (y ^ 2 + C_k) + (1 / y ^ 4) * (v_kD : ℝ) * C_k ^ 2 * w ^ 2 := by
    rcases lt_or_ge 0 (v_Sk : ℝ) with hv1 | hv1
    · positivity
    · have hv2 : 0 < (v_kD : ℝ) := by linarith
      positivity
  exact (mul_pos h1 h2).ne'

private lemma sqrt_coe_afCondDerivVar_eq {C_k : ℝ} (hC : 0 < C_k) (v_Sk v_kD : NNReal)
    {w y : ℝ} (hy : 0 < y) :
    Real.sqrt (afCondDerivVar C_k v_Sk v_kD w y : ℝ) = (y / (C_k + y ^ 2)) *
        Real.sqrt ((v_Sk : ℝ) * (y ^ 2 + C_k) + (1 / y ^ 4) * (v_kD : ℝ) * C_k ^ 2 * w ^ 2) := by
  rw [coe_afCondDerivVar_eq hC v_Sk v_kD hy, Real.sqrt_mul (by positivity),
    show Real.sqrt (y ^ 2 / (C_k + y ^ 2) ^ 2) = Real.sqrt ((y / (C_k + y ^ 2)) ^ 2) by
      rw [div_pow], Real.sqrt_sq (by positivity)]

/-- Conditional density integrand over `y = α_kD > 0` for `f_{W_k^{AF}, Ẇ_k^{AF}}(w, ẇ)`. -/
def afJointCondIntegrand (C_k Ω_Sk Ω_kD : ℝ) (v_Sk v_kD : NNReal) (p : ℝ × ℝ) (y : ℝ) : ℝ :=
  if p.1 ≤ 0 ∨ y ≤ 0 then 0 else
    (4 * p.1 * (C_k + y ^ 2) / (y * Ω_Sk * Ω_kD)) * Real.exp (-p.1 ^ 2 / Ω_Sk) *
      Real.exp (-(Ω_Sk * y ^ 4 + C_k * Ω_kD * p.1 ^ 2) / (y ^ 2 * Ω_Sk * Ω_kD)) *
      gaussianPDFReal 0 (afCondDerivVar C_k v_Sk v_kD p.1 y) p.2

/-- Unfolding equation for `afJointCondIntegrand`. -/
theorem afJointCondIntegrand_def (C_k Ω_Sk Ω_kD : ℝ) (v_Sk v_kD : NNReal) (p : ℝ × ℝ) (y : ℝ) :
    afJointCondIntegrand C_k Ω_Sk Ω_kD v_Sk v_kD p y = if p.1 ≤ 0 ∨ y ≤ 0 then 0
      else
        (4 * p.1 * (C_k + y ^ 2) / (y * Ω_Sk * Ω_kD)) * Real.exp (-p.1 ^ 2 / Ω_Sk) *
          Real.exp (-(Ω_Sk * y ^ 4 + C_k * Ω_kD * p.1 ^ 2) / (y ^ 2 * Ω_Sk * Ω_kD)) *
          gaussianPDFReal 0 (afCondDerivVar C_k v_Sk v_kD p.1 y) p.2 := by
  unfold afJointCondIntegrand; rfl

/-- `afJointCondIntegrand` is everywhere nonnegative for `0 < C_k`, `0 < Ω_Sk`, `0 < Ω_kD`. -/
theorem afJointCondIntegrand_nonneg {C_k Ω_Sk Ω_kD : ℝ}
    (hC : 0 < C_k) (hSk : 0 < Ω_Sk) (hkD : 0 < Ω_kD) (v_Sk v_kD : NNReal) (p : ℝ × ℝ) (y : ℝ) :
    0 ≤ afJointCondIntegrand C_k Ω_Sk Ω_kD v_Sk v_kD p y := by
  rw [afJointCondIntegrand_def]; split_ifs with h
  · exact le_rfl
  · push Not at h; rcases h with ⟨hw, hy⟩
    have h4 := gaussianPDFReal_nonneg (0 : ℝ) (afCondDerivVar C_k v_Sk v_kD p.1 y) p.2; positivity

/-- Joint PDF `f_{W_k^{AF}, Ẇ_k^{AF}}(w, ẇ)` of `(W_k^{AF}(t₀), Ẇ_k^{AF}(t₀))`. -/
def afJointPDF (C_k Ω_Sk Ω_kD : ℝ) (v_Sk v_kD : NNReal) (p : ℝ × ℝ) : ℝ :=
  ∫ y in Ioi (0 : ℝ), afJointCondIntegrand C_k Ω_Sk Ω_kD v_Sk v_kD p y

/-- Unfolding equation for `afJointPDF`. -/
theorem afJointPDF_def (C_k Ω_Sk Ω_kD : ℝ) (v_Sk v_kD : NNReal) (p : ℝ × ℝ) :
    afJointPDF C_k Ω_Sk Ω_kD v_Sk v_kD p =
      ∫ y in Ioi (0 : ℝ), afJointCondIntegrand C_k Ω_Sk Ω_kD v_Sk v_kD p y := by
  unfold afJointPDF; rfl

/-- `afJointPDF` is everywhere nonnegative for `0 < C_k`, `0 < Ω_Sk`, `0 < Ω_kD`. -/
theorem afJointPDF_nonneg {C_k Ω_Sk Ω_kD : ℝ}
    (hC : 0 < C_k) (hSk : 0 < Ω_Sk) (hkD : 0 < Ω_kD) (v_Sk v_kD : NNReal) (p : ℝ × ℝ) :
    0 ≤ afJointPDF C_k Ω_Sk Ω_kD v_Sk v_kD p := by
  rw [afJointPDF_def]; exact setIntegral_nonneg measurableSet_Ioi fun y _ ↦
    afJointCondIntegrand_nonneg hC hSk hkD v_Sk v_kD p y

private lemma measurable_afCondDerivVar (C_k : ℝ) (v_Sk v_kD : NNReal) :
    Measurable (fun q : ℝ × ℝ ↦ afCondDerivVar C_k v_Sk v_kD q.1 q.2) := by
  rw [show (fun q : ℝ × ℝ ↦ afCondDerivVar C_k v_Sk v_kD q.1 q.2) = fun q : ℝ × ℝ ↦
    ⟨(q.2 / Real.sqrt (C_k + q.2 ^ 2)) ^ 2, sq_nonneg _⟩ * v_Sk +
      ⟨(q.1 * C_k / (q.2 * (C_k + q.2 ^ 2))) ^ 2, sq_nonneg _⟩ * v_kD from
    funext fun q ↦ afCondDerivVar_def ..]
  fun_prop

private lemma measurable_afJointCondIntegrand (C_k Ω_Sk Ω_kD : ℝ) (v_Sk v_kD : NNReal) :
    Measurable (fun q : (ℝ × ℝ) × ℝ ↦ afJointCondIntegrand C_k Ω_Sk Ω_kD v_Sk v_kD q.1 q.2) := by
  rw [show (fun q : (ℝ × ℝ) × ℝ ↦ afJointCondIntegrand C_k Ω_Sk Ω_kD v_Sk v_kD q.1 q.2) =
      fun q : (ℝ × ℝ) × ℝ ↦ if q.1.1 ≤ 0 ∨ q.2 ≤ 0 then 0
        else (4 * q.1.1 * (C_k + q.2 ^ 2) / (q.2 * Ω_Sk * Ω_kD)) *
            Real.exp (-q.1.1 ^ 2 / Ω_Sk) *
            Real.exp (-(Ω_Sk * q.2 ^ 4 + C_k * Ω_kD * q.1.1 ^ 2) / (q.2 ^ 2 * Ω_Sk * Ω_kD)) *
            gaussianPDFReal 0 (afCondDerivVar C_k v_Sk v_kD q.1.1 q.2) q.1.2 from
    funext fun q ↦ afJointCondIntegrand_def ..]
  have hcond : MeasurableSet {q : (ℝ × ℝ) × ℝ | q.1.1 ≤ 0 ∨ q.2 ≤ 0} :=
    (measurableSet_le (measurable_fst.comp measurable_fst) measurable_const).union
      (measurableSet_le measurable_snd measurable_const)
  refine Measurable.ite hcond measurable_const ?_
  have hg_meas : Measurable (fun q : (ℝ × ℝ) × ℝ ↦
      gaussianPDFReal 0 (afCondDerivVar C_k v_Sk v_kD q.1.1 q.2) q.1.2) :=
    measurable_uncurry_gaussianPDFReal.comp (measurable_const.prodMk
      (((measurable_afCondDerivVar C_k v_Sk v_kD).comp
        ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).prodMk
        (measurable_snd.comp measurable_fst)))
  fun_prop

/-- `afJointPDF` is Borel measurable on `ℝ × ℝ`. -/
@[fun_prop]
theorem measurable_afJointPDF (C_k Ω_Sk Ω_kD : ℝ) (v_Sk v_kD : NNReal) :
    Measurable (afJointPDF C_k Ω_Sk Ω_kD v_Sk v_kD) := by
  rw [show afJointPDF C_k Ω_Sk Ω_kD v_Sk v_kD = fun p : ℝ × ℝ ↦
      ∫ y, (fun q : (ℝ × ℝ) × ℝ ↦ afJointCondIntegrand C_k Ω_Sk Ω_kD v_Sk v_kD q.1 q.2) (p, y)
        ∂(volume.restrict (Ioi (0 : ℝ))) from funext fun p ↦ afJointPDF_def ..]
  exact (measurable_afJointCondIntegrand C_k Ω_Sk Ω_kD v_Sk v_kD).stronglyMeasurable
    |>.integral_prod_right'.measurable

private lemma lintegral_Ioi_comp_mul_left {c : ℝ} (hc : 0 < c) {f : ℝ → ℝ≥0∞} (hf :
  Measurable f) :
    (∫⁻ x in Ioi (0 : ℝ), f (c * x)) = ENNReal.ofReal c⁻¹ * ∫⁻ w in Ioi (0 : ℝ), f w := by
  have hmap : (volume.restrict (Ioi (0 : ℝ))).map (fun x : ℝ ↦ c * x) =
      ENNReal.ofReal c⁻¹ • volume.restrict (Ioi (0 : ℝ)) := by
    ext s hs; rw [Measure.map_apply (measurable_const_mul c) hs,
      Measure.restrict_apply ((measurable_const_mul c) hs),
      smul_apply, Measure.restrict_apply hs, smul_eq_mul, inter_comm]
    have hpre : Ioi (0 : ℝ) ∩ (fun x : ℝ ↦ c * x) ⁻¹' s =
        (fun x : ℝ ↦ c * x) ⁻¹' (Ioi (0 : ℝ) ∩ s) := by
      ext x; simp only [mem_inter_iff, mem_Ioi, mem_preimage, mul_pos_iff_of_pos_left hc]
    rw [hpre, ← Measure.map_apply (measurable_const_mul c) (measurableSet_Ioi.inter hs),
      Real.map_volume_mul_left (hc.ne'), smul_apply, smul_eq_mul,
      abs_of_pos (inv_pos.mpr hc), inter_comm s]
  calc
    (∫⁻ x in Ioi (0 : ℝ), f (c * x))
        = ∫⁻ w, f w ∂((volume.restrict (Ioi (0 : ℝ))).map (fun x : ℝ ↦ c * x)) :=
          (lintegral_map hf (measurable_const_mul c)).symm
    _ = ENNReal.ofReal c⁻¹ * ∫⁻ w in Ioi (0 : ℝ), f w := by
          rw [hmap, lintegral_smul_measure, smul_eq_mul]

private lemma map_afDerivFormula_gaussian_eq {C_k : ℝ} (hC : 0 < C_k)
    {v_Sk v_kD : NNReal} (hv : 0 < (v_Sk : ℝ) + (v_kD : ℝ))
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : let w := afSelectionVar C_k x y
    ((gaussianReal 0 v_Sk).prod (gaussianReal 0 v_kD)).map
      (fun d : ℝ × ℝ ↦ afDerivFormula C_k x y d.1 d.2) =
      volume.withDensity (gaussianPDF 0 (afCondDerivVar C_k v_Sk v_kD w y)) := by
  intro w
  let μ1 : Measure ℝ := gaussianReal 0 v_Sk; let μ2 : Measure ℝ := gaussianReal 0 v_kD
  let Q : Measure (ℝ × ℝ) := μ1.prod μ2
  set a : ℝ := y / Real.sqrt (C_k + y ^ 2); set b : ℝ := w * C_k / (y * (C_k + y ^ 2))
  have hw_pos : 0 < w := afSelectionVar_pos hC hx hy
  have hderiv_eq : (fun d : ℝ × ℝ ↦ afDerivFormula C_k x y d.1 d.2) =
      ((fun z : ℝ ↦ a * z) ∘ Prod.fst) + ((fun z : ℝ ↦ b * z) ∘ Prod.snd) := by
    ext d; simp only [Pi.add_apply, Function.comp_apply]; rw [afDerivFormula_def]
    dsimp only [a, b, w]; rw [afSelectionVar_def]
    have hs_pos : 0 < Real.sqrt (C_k + y ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hsq : (Real.sqrt (C_k + y ^ 2)) ^ 2 = C_k + y ^ 2 := Real.sq_sqrt (by positivity)
    rw [show (Real.sqrt (C_k + y ^ 2)) ^ 3 = (C_k + y ^ 2) * Real.sqrt (C_k + y ^ 2) by
      rw [show (Real.sqrt (C_k + y ^ 2)) ^ 3 =
        (Real.sqrt (C_k + y ^ 2)) ^ 2 * Real.sqrt (C_k + y ^ 2) by ring, hsq]]
    field_simp [hy.ne', hs_pos.ne',
      (by positivity : (C_k + y ^ 2) * Real.sqrt (C_k + y ^ 2) ≠ 0)]
  have hindep : IndepFun (Prod.fst : ℝ × ℝ → ℝ) Prod.snd Q := by
    rw [indepFun_iff_map_prod_eq_prod_map_map
      measurable_fst.aemeasurable measurable_snd.aemeasurable]
    simp [Q, Measure.map_fst_prod, Measure.map_snd_prod]
  have hlaw_a := gaussianReal_const_mul
    (⟨measurable_fst.aemeasurable, by simp [Q, Measure.map_fst_prod]⟩ : HasLaw Prod.fst μ1 Q) a
  rw [mul_zero] at hlaw_a
  have hlaw_b := gaussianReal_const_mul
    (⟨measurable_snd.aemeasurable, by simp [Q, Measure.map_snd_prod]⟩ : HasLaw Prod.snd μ2 Q) b
  rw [mul_zero] at hlaw_b; rw [hderiv_eq, gaussianReal_add_gaussianReal_of_indepFun
    (hindep.comp (measurable_const_mul a) (measurable_const_mul b)) hlaw_a hlaw_b, add_zero]
  have hv_eq : NNReal.mk (a ^ 2) (sq_nonneg _) * v_Sk + NNReal.mk (b ^ 2) (sq_nonneg _) * v_kD =
        afCondDerivVar C_k v_Sk v_kD w y := by rw [afCondDerivVar_def]; dsimp only [a, b]; rfl
  rw [hv_eq, gaussianReal_of_var_ne_zero 0 (afCondDerivVar_ne_zero hC hv hw_pos hy)]

private lemma afJointCondIntegrand_eq_rayleigh_mul {C_k Ω_Sk Ω_kD : ℝ}
    (hC : 0 < C_k) (hSk : 0 < Ω_Sk) (hkD : 0 < Ω_kD)
    (v_Sk v_kD : NNReal) {w w_dot y : ℝ} (hw : 0 < w) (hy : 0 < y) :
    afJointCondIntegrand C_k Ω_Sk Ω_kD v_Sk v_kD (w, w_dot) y = (Real.sqrt (C_k + y ^ 2) / y) *
        rayleighPDFReal Ω_Sk (w * Real.sqrt (C_k + y ^ 2) / y) * rayleighPDFReal Ω_kD y *
        gaussianPDFReal 0 (afCondDerivVar C_k v_Sk v_kD w y) w_dot := by
  have hnot : ¬(w ≤ 0 ∨ y ≤ 0) := not_or.mpr ⟨not_le.mpr hw, not_le.mpr hy⟩
  have hrad_pos : 0 < Real.sqrt (C_k + y ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [afJointCondIntegrand_def, ite_eq_right hnot,
    rayleighPDFReal_of_pos hSk (by positivity), rayleighPDFReal_of_pos hkD hy]
  have hsq : (Real.sqrt (C_k + y ^ 2)) ^ 2 = C_k + y ^ 2 := Real.sq_sqrt (by positivity)
  have hexp :
      Real.exp (-(w * Real.sqrt (C_k + y ^ 2) / y) ^ 2 / Ω_Sk) * Real.exp (-y ^ 2 / Ω_kD) =
        Real.exp (-w ^ 2 / Ω_Sk) *
          Real.exp (-(Ω_Sk * y ^ 4 + C_k * Ω_kD * w ^ 2) / (y ^ 2 * Ω_Sk * Ω_kD)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1
    rw [div_pow, mul_pow, hsq]; field_simp [hSk.ne', hkD.ne', hy.ne']; ring
  have hpref : 4 * w * (C_k + y ^ 2) / (y * Ω_Sk * Ω_kD) = (Real.sqrt (C_k + y ^ 2) / y) *
          (2 * (w * Real.sqrt (C_k + y ^ 2) / y) / Ω_Sk) * (2 * y / Ω_kD) := by
    calc 4 * w * (C_k + y ^ 2) / (y * Ω_Sk * Ω_kD)
        = 4 * w * (Real.sqrt (C_k + y ^ 2)) ^ 2 / (y * Ω_Sk * Ω_kD) := by rw [hsq]
      _ = (Real.sqrt (C_k + y ^ 2) / y) *
            (2 * (w * Real.sqrt (C_k + y ^ 2) / y) / Ω_Sk) * (2 * y / Ω_kD) := by
          field_simp [hy.ne', hSk.ne', hkD.ne']; ring
  calc
    (4 * w * (C_k + y ^ 2) / (y * Ω_Sk * Ω_kD)) * Real.exp (-w ^ 2 / Ω_Sk) *
        Real.exp (-(Ω_Sk * y ^ 4 + C_k * Ω_kD * w ^ 2) / (y ^ 2 * Ω_Sk * Ω_kD)) *
        gaussianPDFReal 0 (afCondDerivVar C_k v_Sk v_kD w y) w_dot
        = (4 * w * (C_k + y ^ 2) / (y * Ω_Sk * Ω_kD)) * (Real.exp (-w ^ 2 / Ω_Sk) *
              Real.exp (-(Ω_Sk * y ^ 4 + C_k * Ω_kD * w ^ 2) / (y ^ 2 * Ω_Sk * Ω_kD))) *
            gaussianPDFReal 0 (afCondDerivVar C_k v_Sk v_kD w y) w_dot := by ring
    _ = (Real.sqrt (C_k + y ^ 2) / y) * (2 * (w * Real.sqrt (C_k + y ^ 2) / y) / Ω_Sk *
            Real.exp (-(w * Real.sqrt (C_k + y ^ 2) / y) ^ 2 / Ω_Sk)) *
          (2 * y / Ω_kD * Real.exp (-y ^ 2 / Ω_kD)) *
          gaussianPDFReal 0 (afCondDerivVar C_k v_Sk v_kD w y) w_dot := by
        rw [← hexp, hpref]; ring

private lemma integrableOn_rpow_mul_exp_basset (k : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun y : ℝ ↦ y ^ k * Real.exp (-(a * y ^ 2 + b / y ^ 2))) (Ioi 0) := by
  set s : ℝ := Real.sqrt (b / a); have hs : 0 < s := by positivity
  set x : ℝ := 2 * Real.sqrt (a * b); have hx : 0 < x := by positivity
  set ν : ℝ := (k + 1) / 2
  have has : a * s = x / 2 := by
    have hsq : (a * s) ^ 2 = (x / 2) ^ 2 := by
      dsimp only [s, x]; simp only [div_pow, mul_pow]
      rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; field_simp [ha.ne']
    nlinarith [mul_pos ha hs, half_pos hx]
  have hbs : b / s = x / 2 := by
    have hsq : (b / s) ^ 2 = (x / 2) ^ 2 := by
      dsimp only [s, x]; simp only [div_pow, mul_pow]
      rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; field_simp [ha.ne', hb.ne']
    nlinarith [div_pos hb hs, half_pos hx]
  let g : ℝ → ℝ := fun v ↦ v ^ ((k - 1) / 2) * Real.exp (-(a * v + b / v))
  have hg_scale : IntegrableOn (fun u : ℝ ↦ g (s * u)) (Ioi 0) := by
    have hbasset : IntegrableOn
        (fun u : ℝ ↦ s ^ ((k - 1) / 2) * (u ^ (ν - 1) * Real.exp (-(x / 2) * (u + u⁻¹))))
        (Ioi 0) := (Real.integrableOn_bassetMacdonald ν hx).const_mul _
    refine hbasset.congr_fun (fun u (hu : 0 < u) ↦ ?_) measurableSet_Ioi
    dsimp only [g, ν]
    rw [Real.mul_rpow hs.le hu.le, show (k + 1) / 2 - 1 = (k - 1) / 2 by ring,
      show -(a * (s * u) + b / (s * u)) = -((a * s) * u + (b / s) * u⁻¹) by ring,
      has, hbs, show -((x / 2) * u + (x / 2) * u⁻¹) = -(x / 2) * (u + u⁻¹) by ring]; ring
  have hg_int : IntegrableOn g (Ioi 0) := by
    have hg_meas : Measurable g := by dsimp only [g]; fun_prop
    refine ⟨hg_meas.aestronglyMeasurable, ?_⟩
    have hg_nn : ∀ᵐ v ∂(volume.restrict (Ioi (0 : ℝ))), 0 ≤ g v := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with v (hv : 0 < v)
      dsimp only [g]; positivity
    have hgs_nn : ∀ᵐ u ∂(volume.restrict (Ioi (0 : ℝ))), 0 ≤ g (s * u) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
      dsimp only [g]; positivity
    rw [hasFiniteIntegral_iff_ofReal hg_nn]
    have hlin := lintegral_Ioi_comp_mul_left hs (Measurable.ennreal_ofReal hg_meas)
    have hfin_scale : (∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (g (s * u))) < ⊤ :=
      (hasFiniteIntegral_iff_ofReal hgs_nn).mp hg_scale.2
    rw [show (∫⁻ v in Ioi (0 : ℝ), ENNReal.ofReal (g v)) =
        ENNReal.ofReal s * ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (g (s * u)) by
      rw [hlin, ← mul_assoc, ← ENNReal.ofReal_mul hs.le, mul_inv_cancel₀ hs.ne',
        ENNReal.ofReal_one, one_mul]]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin_scale
  have hcomp_rpow : IntegrableOn
      (fun y : ℝ ↦ (1 / 2 : ℝ) * ((|2| * y ^ ((2 : ℝ) - 1)) • g (y ^ (2 : ℝ)))) (Ioi 0) :=
    ((integrableOn_Ioi_comp_rpow_iff g two_ne_zero).mpr hg_int).const_mul (1 / 2 : ℝ)
  refine hcomp_rpow.congr_fun (fun y (hy : 0 < y) ↦ ?_) measurableSet_Ioi
  dsimp only [g]; rw [smul_eq_mul, abs_of_pos two_pos, Real.rpow_ofNat,
    show (y ^ 2) ^ ((k - 1) / 2) = y ^ (k - 1) by
      rw [← Real.rpow_natCast y, ← Real.rpow_mul hy.le]; congr 1; push_cast; ring,
    show 1 / 2 * (2 * y ^ ((2 : ℝ) - 1) * (y ^ (k - 1) * Real.exp (-(a * y ^ 2 + b / y ^ 2)))) =
      (y ^ ((2 : ℝ) - 1) * y ^ (k - 1)) * Real.exp (-(a * y ^ 2 + b / y ^ 2)) by ring,
    ← Real.rpow_add hy, show (2 : ℝ) - 1 + (k - 1) = k by ring]

private lemma integrableOn_afJointCondIntegrand {C_k Ω_Sk Ω_kD : ℝ}
    (hC : 0 < C_k) (hSk : 0 < Ω_Sk) (hkD : 0 < Ω_kD)
    {v_Sk v_kD : NNReal} (hv : 0 < (v_Sk : ℝ) + (v_kD : ℝ)) {p : ℝ × ℝ} (hw : 0 < p.1) :
    IntegrableOn (fun y : ℝ ↦ afJointCondIntegrand C_k Ω_Sk Ω_kD v_Sk v_kD p y) (Ioi 0) := by
  set c_min : ℝ := (v_Sk : ℝ) * C_k + (v_kD : ℝ) * C_k ^ 2 * p.1 ^ 2
  have hc_min : 0 < c_min := by
    dsimp only [c_min]; rcases lt_or_ge 0 (v_Sk : ℝ) with hv1 | hv1
    · positivity
    · have hv2 : 0 < (v_kD : ℝ) := by linarith
      positivity
  set M : ℝ := (4 * p.1 / (Ω_Sk * Ω_kD)) * Real.exp (-p.1 ^ 2 / Ω_Sk) *
    (4 * (1 + C_k) ^ 2 / Real.sqrt (2 * Real.pi * c_min))
  let bound : ℝ → ℝ := fun y : ℝ ↦ M * (y ^ (-2 : ℝ) + y ^ (4 : ℝ)) *
      Real.exp (-(y ^ 2 / Ω_kD + C_k * p.1 ^ 2 / (Ω_Sk * y ^ 2)))
  have hbound_int : IntegrableOn bound (Ioi 0) := by
    have hm2 := (integrableOn_rpow_mul_exp_basset (-2) (inv_pos.mpr hkD)
      (by positivity : 0 < C_k * p.1 ^ 2 / Ω_Sk)).const_mul M
    have h4 := (integrableOn_rpow_mul_exp_basset 4 (inv_pos.mpr hkD)
      (by positivity : 0 < C_k * p.1 ^ 2 / Ω_Sk)).const_mul M
    refine (hm2.add h4).congr (Eventually.of_forall fun y ↦ ?_)
    dsimp only [Pi.add_apply, bound]
    rw [show -(Ω_kD⁻¹ * y ^ 2 + C_k * p.1 ^ 2 / Ω_Sk / y ^ 2) =
      -(y ^ 2 / Ω_kD + C_k * p.1 ^ 2 / (Ω_Sk * y ^ 2)) by ring]; ring
  have haesm : AEStronglyMeasurable
      (fun y : ℝ ↦ afJointCondIntegrand C_k Ω_Sk Ω_kD v_Sk v_kD p y)
      (volume.restrict (Ioi 0)) :=
    ((measurable_afJointCondIntegrand C_k Ω_Sk Ω_kD v_Sk v_kD).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  refine hbound_int.mono' haesm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y)
  rw [Real.norm_of_nonneg (afJointCondIntegrand_nonneg hC hSk hkD v_Sk v_kD p y),
    afJointCondIntegrand_def, ite_eq_right (not_or.mpr ⟨not_le.mpr hw, not_le.mpr hy⟩)]
  set q : ℝ := (v_Sk : ℝ) * (y ^ 2 + C_k) + (1 / y ^ 4) * (v_kD : ℝ) * C_k ^ 2 * p.1 ^ 2
  have hq_pos : 0 < q := by
    dsimp only [q]; rcases lt_or_ge 0 (v_Sk : ℝ) with hv1 | hv1
    · positivity
    · have hv2 : 0 < (v_kD : ℝ) := by linarith
      positivity
  have hq_lower : c_min ≤ (1 + y ^ 4) * q := by
    have h1 : (v_Sk : ℝ) * C_k ≤ q := by
      dsimp only [q]; nlinarith [show 0 ≤ (v_Sk : ℝ) * y ^ 2 by positivity,
        show 0 ≤ (1 / y ^ 4) * (v_kD : ℝ) * C_k ^ 2 * p.1 ^ 2 by positivity]
    have h2 : (v_kD : ℝ) * C_k ^ 2 * p.1 ^ 2 ≤ y ^ 4 * q := by
      rw [show y ^ 4 * q = (v_Sk : ℝ) * y ^ 4 * (y ^ 2 + C_k) + (v_kD : ℝ) * C_k ^ 2 * p.1 ^ 2 by
        dsimp only [q]; field_simp [hy.ne']]
      nlinarith [show 0 ≤ (v_Sk : ℝ) * y ^ 4 * (y ^ 2 + C_k) by positivity]
    dsimp only [c_min]; nlinarith [sq_nonneg (y ^ 2)]
  have hsq_lower : Real.sqrt c_min ≤ (1 + y ^ 2) * Real.sqrt q := by
    have h14 : 1 + y ^ 4 ≤ (1 + y ^ 2) ^ 2 := by nlinarith [sq_nonneg y]
    have h14q : (1 + y ^ 4) * q ≤ (1 + y ^ 2) ^ 2 * q := mul_le_mul_of_nonneg_right h14 hq_pos.le
    calc Real.sqrt c_min ≤ Real.sqrt (((1 + y ^ 2) * Real.sqrt q) ^ 2) :=
          Real.sqrt_le_sqrt (by rw [mul_pow, Real.sq_sqrt hq_pos.le]; linarith)
      _ = (1 + y ^ 2) * Real.sqrt q := Real.sqrt_sq (by positivity)
  have hpdf_le :
      ((C_k + y ^ 2) / y) * gaussianPDFReal 0 (afCondDerivVar C_k v_Sk v_kD p.1 y) p.2 ≤
        4 * (1 + C_k) ^ 2 / Real.sqrt (2 * Real.pi * c_min) * (y ^ (-2 : ℝ) + y ^ (4 : ℝ)) := by
    rw [gaussianPDFReal_def]; dsimp only
    rw [Real.sqrt_mul (by positivity), sqrt_coe_afCondDerivVar_eq hC v_Sk v_kD hy]
    have hexp_le :
        Real.exp (-(p.2 - 0) ^ 2 / (2 * (afCondDerivVar C_k v_Sk v_kD p.1 y : ℝ))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
    have hcancel : ((C_k + y ^ 2) / y) *
          (Real.sqrt (2 * Real.pi) * ((y / (C_k + y ^ 2)) * Real.sqrt q))⁻¹ =
          ((C_k + y ^ 2) / y) ^ 2 * (Real.sqrt (2 * Real.pi) * Real.sqrt q)⁻¹ := by
      have hcy : C_k + y ^ 2 ≠ 0 := by positivity
      have hsq2 : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      have hsqq : Real.sqrt q ≠ 0 := (Real.sqrt_pos.mpr hq_pos).ne'
      field_simp [hy.ne', hcy, hsq2, hsqq]
    have hinv_le : (Real.sqrt (2 * Real.pi) * Real.sqrt q)⁻¹ ≤
        (1 + y ^ 2) / Real.sqrt (2 * Real.pi * c_min) := by
      rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi), le_div_iff₀ (by positivity)]
      calc (Real.sqrt (2 * Real.pi) * Real.sqrt q)⁻¹ * (Real.sqrt (2 * Real.pi) * Real.sqrt c_min)
          = Real.sqrt c_min * (Real.sqrt q)⁻¹ := by
              have hsq2 : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
              field_simp [hsq2]
        _ ≤ ((1 + y ^ 2) * Real.sqrt q) * (Real.sqrt q)⁻¹ := by gcongr
        _ = 1 + y ^ 2 := mul_inv_cancel_right₀ (Real.sqrt_pos.mpr hq_pos).ne' _
    have hpoly : ((C_k + y ^ 2) / y) ^ 2 * (1 + y ^ 2) ≤
        4 * (1 + C_k) ^ 2 * (y ^ (-2 : ℝ) + y ^ (4 : ℝ)) := by
      rw [Real.rpow_neg hy.le, Real.rpow_ofNat, Real.rpow_ofNat]
      have hcy : C_k + y ^ 2 ≤ (1 + C_k) * (1 + y ^ 2) := by
        nlinarith [mul_nonneg hC.le (sq_nonneg y)]
      have hsq_cy : (C_k + y ^ 2) ^ 2 ≤ (1 + C_k) ^ 2 * (1 + y ^ 2) ^ 2 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hcy 2
      have hcube : (1 + y ^ 2) ^ 3 ≤ 4 * (1 + (y ^ 2) ^ 3) := by
        nlinarith [sq_nonneg (y ^ 2 - 1), sq_nonneg y]
      rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos hy),
        show 4 * (1 + C_k) ^ 2 * ((y ^ 2)⁻¹ + y ^ 4) * y ^ 2 =
          4 * (1 + C_k) ^ 2 * (1 + (y ^ 2) ^ 3) by field_simp [hy.ne']]
      nlinarith [sq_nonneg (1 + C_k), show 0 ≤ 1 + y ^ 2 by positivity]
    calc
      ((C_k + y ^ 2) / y) * ((Real.sqrt (2 * Real.pi) * ((y / (C_k + y ^ 2)) * Real.sqrt q))⁻¹ *
          Real.exp (-(p.2 - 0) ^ 2 / (2 * (afCondDerivVar C_k v_Sk v_kD p.1 y : ℝ))))
          ≤ ((C_k + y ^ 2) / y) *
              ((Real.sqrt (2 * Real.pi) * ((y / (C_k + y ^ 2)) * Real.sqrt q))⁻¹ * 1) := by gcongr
      _ = ((C_k + y ^ 2) / y) ^ 2 * (Real.sqrt (2 * Real.pi) * Real.sqrt q)⁻¹ := by
            rw [mul_one, hcancel]
      _ ≤ ((C_k + y ^ 2) / y) ^ 2 * ((1 + y ^ 2) / Real.sqrt (2 * Real.pi * c_min)) := by gcongr
      _ ≤ (4 * (1 + C_k) ^ 2 * (y ^ (-2 : ℝ) + y ^ (4 : ℝ))) /
            Real.sqrt (2 * Real.pi * c_min) := by rw [mul_div_assoc']; gcongr
      _ = 4 * (1 + C_k) ^ 2 / Real.sqrt (2 * Real.pi * c_min) *
            (y ^ (-2 : ℝ) + y ^ (4 : ℝ)) := by ring
  dsimp only [bound, M]
  rw [show -(Ω_Sk * y ^ 4 + C_k * Ω_kD * p.1 ^ 2) / (y ^ 2 * Ω_Sk * Ω_kD) =
    -(y ^ 2 / Ω_kD + C_k * p.1 ^ 2 / (Ω_Sk * y ^ 2)) by field_simp [hy.ne', hSk.ne', hkD.ne']]
  calc
    (4 * p.1 * (C_k + y ^ 2) / (y * Ω_Sk * Ω_kD)) * Real.exp (-p.1 ^ 2 / Ω_Sk) *
        Real.exp (-(y ^ 2 / Ω_kD + C_k * p.1 ^ 2 / (Ω_Sk * y ^ 2))) *
        gaussianPDFReal 0 (afCondDerivVar C_k v_Sk v_kD p.1 y) p.2
        = ((4 * p.1 / (Ω_Sk * Ω_kD)) * Real.exp (-p.1 ^ 2 / Ω_Sk) *
            Real.exp (-(y ^ 2 / Ω_kD + C_k * p.1 ^ 2 / (Ω_Sk * y ^ 2)))) *
            (((C_k + y ^ 2) / y) *
              gaussianPDFReal 0 (afCondDerivVar C_k v_Sk v_kD p.1 y) p.2) := by ring
    _ ≤ ((4 * p.1 / (Ω_Sk * Ω_kD)) * Real.exp (-p.1 ^ 2 / Ω_Sk) *
            Real.exp (-(y ^ 2 / Ω_kD + C_k * p.1 ^ 2 / (Ω_Sk * y ^ 2)))) *
            (4 * (1 + C_k) ^ 2 / Real.sqrt (2 * Real.pi * c_min) *
              (y ^ (-2 : ℝ) + y ^ (4 : ℝ))) := by gcongr
    _ = (4 * p.1 / (Ω_Sk * Ω_kD)) * Real.exp (-p.1 ^ 2 / Ω_Sk) *
          (4 * (1 + C_k) ^ 2 / Real.sqrt (2 * Real.pi * c_min)) * (y ^ (-2 : ℝ) + y ^ (4 : ℝ)) *
          Real.exp (-(y ^ 2 / Ω_kD + C_k * p.1 ^ 2 / (Ω_Sk * y ^ 2))) := by ring

/-- **Joint density of `(W_k^{AF}(t₀), Ẇ_k^{AF}(t₀))`**: Under mutually independent Rayleigh
channel gains `α_Sk(t₀), α_kD(t₀)` and zero-mean Gaussian time derivatives `α̇_Sk(t₀), α̇_kD(t₀)`
with variances `v_Sk, v_kD` (`0 < (v_Sk : ℝ) + (v_kD : ℝ)`), `(W_k^{AF}(t₀), deriv W_k^{AF} t₀)`
has joint Lebesgue density `afJointPDF C_k Ω_Sk Ω_kD v_Sk v_kD`. -/
theorem map_afSelectionVar_deriv_eq_withDensity_afJointPDF
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {α_Sk α_kD αdot_Sk αdot_kD : Ω → ℝ → ℝ} {t₀ C_k Ω_Sk Ω_kD : ℝ} {v_Sk v_kD : NNReal}
    (hC : 0 < C_k) (hSk : 0 < Ω_Sk) (hkD : 0 < Ω_kD) (hv : 0 < (v_Sk : ℝ) + (v_kD : ℝ))
    (hderiv_Sk : ∀ ω, HasDerivAt (α_Sk ω) (αdot_Sk ω t₀) t₀)
    (hderiv_kD : ∀ ω, HasDerivAt (α_kD ω) (αdot_kD ω t₀) t₀)
    (hmeas_Sk : Measurable (fun ω ↦ α_Sk ω t₀)) (hmeas_kD : Measurable (fun ω ↦ α_kD ω t₀))
    (hmeas_dSk : Measurable (fun ω ↦ αdot_Sk ω t₀))
    (hmeas_dkD : Measurable (fun ω ↦ αdot_kD ω t₀)) (hindep : iIndepFun
      ![fun ω ↦ α_Sk ω t₀, fun ω ↦ α_kD ω t₀, fun ω ↦ αdot_Sk ω t₀, fun ω ↦ αdot_kD ω t₀] P)
    (hlaw_Sk : HasLaw (fun ω ↦ α_Sk ω t₀) (rayleighMeasure Ω_Sk) P)
    (hlaw_kD : HasLaw (fun ω ↦ α_kD ω t₀) (rayleighMeasure Ω_kD) P)
    (hlaw_dSk : HasLaw (fun ω ↦ αdot_Sk ω t₀) (gaussianReal 0 v_Sk) P)
    (hlaw_dkD : HasLaw (fun ω ↦ αdot_kD ω t₀) (gaussianReal 0 v_kD) P) :
    P.map (fun ω ↦ (afSelectionVar C_k (α_Sk ω t₀) (α_kD ω t₀),
        deriv (fun t ↦ afSelectionVar C_k (α_Sk ω t) (α_kD ω t)) t₀)) =
      (volume : Measure (ℝ × ℝ)).withDensity
        (fun p ↦ ENNReal.ofReal (afJointPDF C_k Ω_Sk Ω_kD v_Sk v_kD p)) := by
  let μX : Measure ℝ := rayleighMeasure Ω_Sk; let μY : Measure ℝ := rayleighMeasure Ω_kD
  let μdX : Measure ℝ := gaussianReal 0 v_Sk; let μdY : Measure ℝ := gaussianReal 0 v_kD
  have hprobX := isProbabilityMeasure_rayleighMeasure hSk
  have hprobY := isProbabilityMeasure_rayleighMeasure hkD
  let X₁ : Ω → ℝ := fun ω ↦ α_Sk ω t₀; let X₂ : Ω → ℝ := fun ω ↦ α_kD ω t₀
  let D₁ : Ω → ℝ := fun ω ↦ αdot_Sk ω t₀; let D₂ : Ω → ℝ := fun ω ↦ αdot_kD ω t₀
  have hZ_eq : (fun ω ↦ (afSelectionVar C_k (X₁ ω) (X₂ ω),
        deriv (fun t ↦ afSelectionVar C_k (α_Sk ω t) (α_kD ω t)) t₀)) =
      fun ω ↦ (afSelectionVar C_k (X₁ ω) (X₂ ω),
        afDerivFormula C_k (X₁ ω) (X₂ ω) (D₁ ω) (D₂ ω)) := by
    ext ω; · rfl
    · exact (hasDerivAt_afSelectionVar hC (hderiv_Sk ω) (hderiv_kD ω)).deriv
  change P.map (fun ω ↦ (afSelectionVar C_k (X₁ ω) (X₂ ω),
    deriv (fun t ↦ afSelectionVar C_k (α_Sk ω t) (α_kD ω t)) t₀)) = _
  rw [hZ_eq]
  have hind_X : IndepFun X₁ X₂ P := by
    simpa [X₁, X₂] using hindep.indepFun (by decide : (0 : Fin 4) ≠ 1)
  have hind_D : IndepFun D₁ D₂ P := by
    simpa [D₁, D₂] using hindep.indepFun (by decide : (2 : Fin 4) ≠ 3)
  have hind_XD : IndepFun (fun ω ↦ (X₁ ω, X₂ ω)) (fun ω ↦ (D₁ ω, D₂ ω)) P := by
    have hfin := hindep.indepFun_finset ({0, 1} : Finset (Fin 4)) ({2, 3} : Finset (Fin 4))
      (by decide) fun i ↦ by fin_cases i <;> assumption
    exact hfin.comp
      (by fun_prop : Measurable fun g : {j : Fin 4 // j ∈ ({0, 1} : Finset (Fin 4))} → ℝ ↦
        (g ⟨0, by decide⟩, g ⟨1, by decide⟩))
      (by fun_prop : Measurable fun g : {j : Fin 4 // j ∈ ({2, 3} : Finset (Fin 4))} → ℝ ↦
        (g ⟨2, by decide⟩, g ⟨3, by decide⟩))
  have hmap_all : P.map (fun ω ↦ ((X₁ ω, X₂ ω), (D₁ ω, D₂ ω))) =
      (μX.prod μY).prod (μdX.prod μdY) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map (hmeas_Sk.prodMk hmeas_kD).aemeasurable
          (hmeas_dSk.prodMk hmeas_dkD).aemeasurable).mp hind_XD,
      (indepFun_iff_map_prod_eq_prod_map_map
        hmeas_Sk.aemeasurable hmeas_kD.aemeasurable).mp hind_X,
      (indepFun_iff_map_prod_eq_prod_map_map
        hmeas_dSk.aemeasurable hmeas_dkD.aemeasurable).mp hind_D,
      hlaw_Sk.map_eq, hlaw_kD.map_eq, hlaw_dSk.map_eq, hlaw_dkD.map_eq]
  let ψ : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ := fun q ↦
    (afSelectionVar C_k q.1.1 q.1.2, afDerivFormula C_k q.1.1 q.1.2 q.2.1 q.2.2)
  have hψ_meas : Measurable ψ := by
    rw [show ψ = fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦ (q.1.1 * q.1.2 / Real.sqrt (C_k + q.1.2 ^ 2),
        (q.1.2 / Real.sqrt (C_k + q.1.2 ^ 2)) * q.2.1 +
          (q.1.1 * C_k / (Real.sqrt (C_k + q.1.2 ^ 2)) ^ 3) * q.2.2) from
      funext fun q ↦ Prod.ext (afSelectionVar_def ..) (afDerivFormula_def ..)]
    fun_prop
  ext S hS
  have hcomp_meas : Measurable (ψ ∘ fun ω ↦ ((X₁ ω, X₂ ω), (D₁ ω, D₂ ω))) :=
    hψ_meas.comp ((hmeas_Sk.prodMk hmeas_kD).prodMk (hmeas_dSk.prodMk hmeas_dkD))
  change (P.map (ψ ∘ fun ω ↦ ((X₁ ω, X₂ ω), (D₁ ω, D₂ ω)))) S = _
  rw [Measure.map_apply hcomp_meas hS, withDensity_apply _ hS,
    show (ψ ∘ fun ω ↦ ((X₁ ω, X₂ ω), (D₁ ω, D₂ ω))) ⁻¹' S =
      (fun ω ↦ ((X₁ ω, X₂ ω), (D₁ ω, D₂ ω))) ⁻¹' (ψ ⁻¹' S) from rfl,
    ← Measure.map_apply ((hmeas_Sk.prodMk hmeas_kD).prodMk (hmeas_dSk.prodMk hmeas_dkD))
      (hψ_meas hS),
    hmap_all, Measure.prod_apply (hψ_meas hS)]
  let F : ℝ × ℝ → ℝ≥0∞ := fun xy ↦ ∫⁻ w_dot, S.indicator
      (fun p ↦ ENNReal.ofReal
        (gaussianPDFReal 0 (afCondDerivVar C_k v_Sk v_kD (afSelectionVar C_k xy.1 xy.2) xy.2)
          w_dot))
      (afSelectionVar C_k xy.1 xy.2, w_dot)
  have hF_meas : Measurable F := by
    have hsel_m : Measurable (fun q : (ℝ × ℝ) × ℝ ↦ afSelectionVar C_k q.1.1 q.1.2) := by
      rw [show (fun q : (ℝ × ℝ) × ℝ ↦ afSelectionVar C_k q.1.1 q.1.2) =
        fun q ↦ q.1.1 * q.1.2 / Real.sqrt (C_k + q.1.2 ^ 2) from
        funext fun q ↦ afSelectionVar_def ..]
      fun_prop
    have hv_meas : Measurable (fun q : (ℝ × ℝ) × ℝ ↦
        afCondDerivVar C_k v_Sk v_kD (afSelectionVar C_k q.1.1 q.1.2) q.1.2) :=
      (measurable_afCondDerivVar C_k v_Sk v_kD).comp
        (hsel_m.prodMk (measurable_snd.comp measurable_fst))
    have hinner : Measurable (fun q : (ℝ × ℝ) × ℝ ↦ S.indicator (fun p ↦ ENNReal.ofReal
          (gaussianPDFReal 0 (afCondDerivVar C_k v_Sk v_kD
            (afSelectionVar C_k q.1.1 q.1.2) q.1.2) q.2))
          (afSelectionVar C_k q.1.1 q.1.2, q.2)) :=
      Measurable.ite ((hsel_m.prodMk measurable_snd) hS)
        (Measurable.ennreal_ofReal (measurable_uncurry_gaussianPDFReal.comp
          (measurable_const.prodMk (hv_meas.prodMk measurable_snd))))
        measurable_const
    exact hinner.lintegral_prod_right'
  have hae_xy :
      (fun xy : ℝ × ℝ ↦ (μdX.prod μdY) (Prod.mk xy ⁻¹' (ψ ⁻¹' S))) =ᵐ[μX.prod μY] F := by
    have hnullU : (μX.prod μY) ((Iic (0 : ℝ) ×ˢ univ) ∪ (univ ×ˢ Iic (0 : ℝ))) = 0 :=
      measure_union_null (by rw [Measure.prod_prod, rayleighMeasure_Iic_zero hSk, zero_mul])
        (by rw [Measure.prod_prod, rayleighMeasure_Iic_zero hkD, mul_zero])
    rw [EventuallyEq, ae_iff]
    refine measure_mono_null (fun xy hne ↦ ?_) hnullU
    by_contra hnotU
    simp only [mem_union, mem_prod, mem_Iic, mem_univ, and_true, true_and, not_or, not_le]
      at hnotU
    rcases hnotU with ⟨hx, hy⟩
    let w := afSelectionVar C_k xy.1 xy.2
    let L : ℝ × ℝ → ℝ := fun d ↦ afDerivFormula C_k xy.1 xy.2 d.1 d.2
    have hL_meas : Measurable L := by
      rw [show L = fun d : ℝ × ℝ ↦ (xy.2 / Real.sqrt (C_k + xy.2 ^ 2)) * d.1 +
          (xy.1 * C_k / (Real.sqrt (C_k + xy.2 ^ 2)) ^ 3) * d.2 from
        funext fun d ↦ afDerivFormula_def ..]
      fun_prop
    let Sw : Set ℝ := {w_dot : ℝ | (w, w_dot) ∈ S}
    have hSw_meas : MeasurableSet Sw := hS.preimage (measurable_const.prodMk measurable_id)
    refine hne ?_
    change (μdX.prod μdY) (L ⁻¹' Sw) = F xy
    rw [← Measure.map_apply hL_meas hSw_meas, map_afDerivFormula_gaussian_eq hC hv hx hy,
      withDensity_apply _ hSw_meas, ← lintegral_indicator hSw_meas]
    refine lintegral_congr fun w_dot ↦ ?_
    by_cases hw_dot : w_dot ∈ Sw
    · rw [Set.indicator_of_mem hw_dot, Set.indicator_of_mem (show (w, w_dot) ∈ S from hw_dot),
        gaussianPDF]
    · rw [Set.indicator_of_notMem hw_dot,
        Set.indicator_of_notMem (show (w, w_dot) ∉ S from hw_dot)]
  rw [lintegral_congr_ae hae_xy, lintegral_prod_symm _ hF_meas.aemeasurable]
  have houter_Ioi : (∫⁻ y, ∫⁻ x, F (x, y) ∂μX ∂μY) =
      ∫⁻ y in Ioi (0 : ℝ), ∫⁻ x in Ioi (0 : ℝ), F (x, y) ∂μX ∂μY := by
    have hdecompY := lintegral_union (μ := μY) (f := fun y ↦ ∫⁻ x, F (x, y) ∂μX)
      (A := Iic (0 : ℝ)) (B := Ioi (0 : ℝ)) measurableSet_Ioi (Iic_disjoint_Ioi le_rfl)
    rw [Iic_union_Ioi, setLIntegral_univ,
      setLIntegral_measure_zero _ _ (rayleighMeasure_Iic_zero hkD), zero_add] at hdecompY
    rw [hdecompY]
    refine setLIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
    have hdecompX := lintegral_union (μ := μX) (f := fun x ↦ F (x, y))
      (A := Iic (0 : ℝ)) (B := Ioi (0 : ℝ)) measurableSet_Ioi (Iic_disjoint_Ioi le_rfl)
    rw [Iic_union_Ioi, setLIntegral_univ,
      setLIntegral_measure_zero _ _ (rayleighMeasure_Iic_zero hSk), zero_add] at hdecompX
    exact hdecompX
  rw [houter_Ioi]
  have hstep_rayleigh : (∫⁻ y in Ioi (0 : ℝ), ∫⁻ x in Ioi (0 : ℝ), F (x, y) ∂μX ∂μY) =
        ∫⁻ y in Ioi (0 : ℝ), ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (rayleighPDFReal Ω_kD y) *
            (ENNReal.ofReal (rayleighPDFReal Ω_Sk x) * F (x, y)) := by
    set νY : Measure ℝ := volume.withDensity (fun y ↦ ENNReal.ofReal (rayleighPDFReal Ω_kD y))
    rw [show μY = νY from rayleighMeasure_eq_withDensity Ω_kD]; dsimp only [νY]
    rw [restrict_withDensity measurableSet_Ioi,
      lintegral_withDensity_eq_lintegral_mul (volume.restrict (Ioi (0 : ℝ)))
        (Measurable.ennreal_ofReal (measurable_rayleighPDFReal Ω_kD))
        (hF_meas.lintegral_prod_left')]
    refine setLIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
    dsimp only [Pi.mul_apply]
    set νX : Measure ℝ := volume.withDensity (fun x ↦ ENNReal.ofReal (rayleighPDFReal Ω_Sk x))
    have hFx_meas : Measurable (fun x : ℝ ↦ F (x, y)) :=
      hF_meas.comp (measurable_id'.prodMk measurable_const)
    rw [show μX = νX from rayleighMeasure_eq_withDensity Ω_Sk]; dsimp only [νX]
    rw [restrict_withDensity measurableSet_Ioi,
      lintegral_withDensity_eq_lintegral_mul (volume.restrict (Ioi (0 : ℝ)))
        (Measurable.ennreal_ofReal (measurable_rayleighPDFReal Ω_Sk)) hFx_meas,
      ← lintegral_const_mul _
        ((Measurable.ennreal_ofReal (measurable_rayleighPDFReal Ω_Sk)).mul hFx_meas)]
    refine setLIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_; dsimp only [Pi.mul_apply]
  rw [hstep_rayleigh]
  have hcov : (∫⁻ y in Ioi (0 : ℝ), ∫⁻ x in Ioi (0 : ℝ),
        ENNReal.ofReal (rayleighPDFReal Ω_kD y) *
          (ENNReal.ofReal (rayleighPDFReal Ω_Sk x) * F (x, y))) =
        ∫⁻ y in Ioi (0 : ℝ), ∫⁻ w in Ioi (0 : ℝ), ∫⁻ w_dot, S.indicator (fun p : ℝ × ℝ ↦
            ENNReal.ofReal (afJointCondIntegrand C_k Ω_Sk Ω_kD v_Sk v_kD p y)) (w, w_dot) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_
    let c : ℝ := y / Real.sqrt (C_k + y ^ 2)
    have hc : 0 < c := by
      have hrad : 0 < Real.sqrt (C_k + y ^ 2) := Real.sqrt_pos.mpr (by positivity); positivity
    have hc_inv : c⁻¹ = Real.sqrt (C_k + y ^ 2) / y := by dsimp only [c]; rw [inv_div]
    let G : ℝ → ℝ≥0∞ := fun w ↦
      ENNReal.ofReal (rayleighPDFReal Ω_kD y) * ENNReal.ofReal (rayleighPDFReal Ω_Sk (c⁻¹ * w)) *
        ∫⁻ w_dot, S.indicator (fun p : ℝ × ℝ ↦
          ENNReal.ofReal (gaussianPDFReal 0 (afCondDerivVar C_k v_Sk v_kD p.1 y) p.2)) (w, w_dot)
    have hG_meas : Measurable G := by
      have hg_w : Measurable (fun q : ℝ × ℝ ↦ ENNReal.ofReal
          (gaussianPDFReal 0 (afCondDerivVar C_k v_Sk v_kD q.1 y) q.2)) :=
        Measurable.ennreal_ofReal (measurable_uncurry_gaussianPDFReal.comp
          (measurable_const.prodMk (((measurable_afCondDerivVar C_k v_Sk v_kD).comp
            (measurable_fst.prodMk measurable_const)).prodMk measurable_snd)))
      exact (measurable_const.mul (Measurable.ennreal_ofReal
        ((measurable_rayleighPDFReal Ω_Sk).comp (measurable_const_mul c⁻¹)))).mul
        (Measurable.ite hS hg_w measurable_const).lintegral_prod_right'
    have hcongr_x : (fun x : ℝ ↦ ENNReal.ofReal (rayleighPDFReal Ω_kD y) *
          (ENNReal.ofReal (rayleighPDFReal Ω_Sk x) * F (x, y))) = fun x ↦ G (c * x) := by
      ext x; dsimp only [G, F]; rw [inv_mul_cancel_left₀ hc.ne' x,
        show afSelectionVar C_k x y = c * x by rw [afSelectionVar_def]; dsimp only [c]; ring,
        mul_assoc]; rfl
    rw [hcongr_x, lintegral_Ioi_comp_mul_left hc hG_meas, ← lintegral_const_mul _ hG_meas]
    refine setLIntegral_congr_fun measurableSet_Ioi fun w (hw : 0 < w) ↦ ?_
    dsimp only [G]
    let k_const : ℝ≥0∞ := ENNReal.ofReal c⁻¹ * (ENNReal.ofReal (rayleighPDFReal Ω_kD y) *
        ENNReal.ofReal (rayleighPDFReal Ω_Sk (c⁻¹ * w)))
    have hk_eq : ENNReal.ofReal c⁻¹ * (ENNReal.ofReal (rayleighPDFReal Ω_kD y) *
            ENNReal.ofReal (rayleighPDFReal Ω_Sk (c⁻¹ * w)) *
            ∫⁻ w_dot, S.indicator (fun p : ℝ × ℝ ↦
              ENNReal.ofReal (gaussianPDFReal 0 (afCondDerivVar C_k v_Sk v_kD p.1 y) p.2))
              (w, w_dot)) =
          ∫⁻ w_dot, k_const * S.indicator (fun p : ℝ × ℝ ↦
            ENNReal.ofReal (gaussianPDFReal 0 (afCondDerivVar C_k v_Sk v_kD p.1 y) p.2))
            (w, w_dot) := by
      rw [← mul_assoc]
      have hfm : Measurable (fun w_dot : ℝ ↦ S.indicator (fun p : ℝ × ℝ ↦
          ENNReal.ofReal (gaussianPDFReal 0 (afCondDerivVar C_k v_Sk v_kD p.1 y) p.2))
          (w, w_dot)) :=
        (Measurable.ite hS (Measurable.ennreal_ofReal
          (measurable_uncurry_gaussianPDFReal.comp (measurable_const.prodMk
            (((measurable_afCondDerivVar C_k v_Sk v_kD).comp
              (measurable_fst.prodMk measurable_const)).prodMk measurable_snd))))
          measurable_const).comp (measurable_const.prodMk measurable_id)
      exact (lintegral_const_mul k_const hfm).symm
    rw [hk_eq]
    refine lintegral_congr fun w_dot ↦ ?_
    dsimp only [k_const]
    by_cases hp : (w, w_dot) ∈ S
    · have hrad_pos : 0 < Real.sqrt (C_k + y ^ 2) := Real.sqrt_pos.mpr (by positivity)
      have hnn1 : 0 ≤ Real.sqrt (C_k + y ^ 2) / y * (rayleighPDFReal Ω_kD y *
            rayleighPDFReal Ω_Sk (Real.sqrt (C_k + y ^ 2) / y * w)) :=
        mul_nonneg (by positivity)
          (mul_nonneg (rayleighPDFReal_nonneg Ω_kD y) (rayleighPDFReal_nonneg Ω_Sk _))
      rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp, hc_inv,
        ← ENNReal.ofReal_mul (rayleighPDFReal_nonneg Ω_kD y),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hnn1,
        afJointCondIntegrand_eq_rayleigh_mul hC hSk hkD v_Sk v_kD hw hy]
      congr 1
      rw [show Real.sqrt (C_k + y ^ 2) / y * w = w * Real.sqrt (C_k + y ^ 2) / y by ring]; ring
    · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hp, mul_zero]
  rw [hcov]
  have hIoi_to_univ : (∫⁻ y in Ioi (0 : ℝ), ∫⁻ w in Ioi (0 : ℝ), ∫⁻ w_dot,
        S.indicator (fun p : ℝ × ℝ ↦
          ENNReal.ofReal (afJointCondIntegrand C_k Ω_Sk Ω_kD v_Sk v_kD p y)) (w, w_dot)) =
        ∫⁻ y in Ioi (0 : ℝ), ∫⁻ w, ∫⁻ w_dot, S.indicator (fun p : ℝ × ℝ ↦
            ENNReal.ofReal (afJointCondIntegrand C_k Ω_Sk Ω_kD v_Sk v_kD p y)) (w, w_dot) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
    have hdecomp := lintegral_union (μ := volume)
      (f := fun w : ℝ ↦ ∫⁻ w_dot, S.indicator (fun p : ℝ × ℝ ↦
          ENNReal.ofReal (afJointCondIntegrand C_k Ω_Sk Ω_kD v_Sk v_kD p y)) (w, w_dot))
      (A := Iic (0 : ℝ)) (B := Ioi (0 : ℝ)) measurableSet_Ioi (Iic_disjoint_Ioi le_rfl)
    rw [Iic_union_Ioi, setLIntegral_univ] at hdecomp
    have hzero : ∫⁻ w in Iic (0 : ℝ), ∫⁻ w_dot, S.indicator (fun p : ℝ × ℝ ↦
          ENNReal.ofReal (afJointCondIntegrand C_k Ω_Sk Ω_kD v_Sk v_kD p y)) (w, w_dot) = 0 := by
      refine setLIntegral_eq_zero measurableSet_Iic fun w (hw : w ≤ 0) ↦ ?_
      have h0 : ∀ w_dot : ℝ, S.indicator (fun p : ℝ × ℝ ↦
            ENNReal.ofReal (afJointCondIntegrand C_k Ω_Sk Ω_kD v_Sk v_kD p y))
            (w, w_dot) = 0 := by
        intro w_dot; by_cases hp : (w, w_dot) ∈ S
        · rw [Set.indicator_of_mem hp, afJointCondIntegrand_def, ite_eq_left (Or.inl hw),
            ENNReal.ofReal_zero]
        · rw [Set.indicator_of_notMem hp]
      simp_rw [h0]; exact lintegral_zero
    rw [hdecomp, hzero, zero_add]
  rw [hIoi_to_univ]
  have hprod_meas : Measurable (fun q : ℝ × (ℝ × ℝ) ↦ S.indicator (fun p : ℝ × ℝ ↦
        ENNReal.ofReal (afJointCondIntegrand C_k Ω_Sk Ω_kD v_Sk v_kD p q.1)) q.2) :=
    Measurable.ite (measurable_snd hS) (Measurable.ennreal_ofReal
      ((measurable_afJointCondIntegrand C_k Ω_Sk Ω_kD v_Sk v_kD).comp
        (measurable_snd.prodMk measurable_fst))) measurable_const
  have h1 : ∀ y : ℝ, (∫⁻ w, ∫⁻ w_dot, S.indicator (fun p : ℝ × ℝ ↦
          ENNReal.ofReal (afJointCondIntegrand C_k Ω_Sk Ω_kD v_Sk v_kD p y)) (w, w_dot)) =
        ∫⁻ p : ℝ × ℝ, S.indicator (fun p : ℝ × ℝ ↦
            ENNReal.ofReal (afJointCondIntegrand C_k Ω_Sk Ω_kD v_Sk v_kD p y)) p := fun y ↦ by
    have hy_meas : Measurable (fun p : ℝ × ℝ ↦ S.indicator (fun p : ℝ × ℝ ↦
          ENNReal.ofReal (afJointCondIntegrand C_k Ω_Sk Ω_kD v_Sk v_kD p y)) p) :=
      Measurable.ite hS (Measurable.ennreal_ofReal
        ((measurable_afJointCondIntegrand C_k Ω_Sk Ω_kD v_Sk v_kD).comp
          (measurable_id.prodMk measurable_const))) measurable_const
    rw [Measure.volume_eq_prod, lintegral_prod _ hy_meas.aemeasurable]
  simp_rw [h1]; rw [lintegral_lintegral_swap hprod_meas.aemeasurable]
  have hswap : (∫⁻ p : ℝ × ℝ, ∫⁻ y in Ioi (0 : ℝ), S.indicator (fun q : ℝ × ℝ ↦
          ENNReal.ofReal (afJointCondIntegrand C_k Ω_Sk Ω_kD v_Sk v_kD q y)) p) =
        ∫⁻ p in S, ∫⁻ y in Ioi (0 : ℝ),
          ENNReal.ofReal (afJointCondIntegrand C_k Ω_Sk Ω_kD v_Sk v_kD p y) := by
    rw [← lintegral_indicator hS]; refine lintegral_congr fun p ↦ ?_
    by_cases hp : p ∈ S
    · rw [Set.indicator_of_mem hp]
      exact setLIntegral_congr_fun measurableSet_Ioi fun y _ ↦ Set.indicator_of_mem hp _
    · rw [Set.indicator_of_notMem hp]
      have h0 : ∀ y : ℝ, S.indicator (fun q : ℝ × ℝ ↦
            ENNReal.ofReal (afJointCondIntegrand C_k Ω_Sk Ω_kD v_Sk v_kD q y)) p = 0 :=
        fun _ ↦ Set.indicator_of_notMem hp _
      simp_rw [h0]; exact lintegral_zero
  rw [hswap]; refine setLIntegral_congr_fun hS fun p _ ↦ ?_; rw [afJointPDF_def]
  rcases le_or_gt p.1 0 with hw | hw
  · have h0 : ∀ y : ℝ, afJointCondIntegrand C_k Ω_Sk Ω_kD v_Sk v_kD p y = 0 :=
      fun y ↦ by rw [afJointCondIntegrand_def, ite_eq_left (Or.inl hw)]
    simp_rw [h0, integral_zero, ENNReal.ofReal_zero]; exact lintegral_zero
  · rw [ofReal_integral_eq_lintegral_ofReal (integrableOn_afJointCondIntegrand hC hSk hkD hv hw)
      (Eventually.of_forall fun y ↦ afJointCondIntegrand_nonneg hC hSk hkD v_Sk v_kD p y)]

/-! ### Exact AOR `N_k(Z)` of fixed-gain AF relaying (Equation 21) -/

/-- Exact single-integral average outage rate `N_k(Z)` of `W_k^{AF}(t)` in Rayleigh fading
(Equation 21). -/
def afOutageRateFormula (C_k Ω_Sk Ω_kD σSq_Sk σSq_kD Z : ℝ) : ℝ :=
  Real.sqrt (2 / Real.pi) * (2 * Z * Real.exp (-Z ^ 2 / Ω_Sk) / (Ω_Sk * Ω_kD)) *
    ∫ y in Ioi (0 : ℝ),
      Real.sqrt (σSq_Sk * (y ^ 2 + C_k) + (1 / y ^ 4) * σSq_kD * C_k ^ 2 * Z ^ 2) *
        Real.exp (-(Ω_Sk * y ^ 4 + C_k * Ω_kD * Z ^ 2) / (y ^ 2 * Ω_Sk * Ω_kD))

/-- Unfolding equation for `afOutageRateFormula`. -/
theorem afOutageRateFormula_def (C_k Ω_Sk Ω_kD σSq_Sk σSq_kD Z : ℝ) :
    afOutageRateFormula C_k Ω_Sk Ω_kD σSq_Sk σSq_kD Z =
      Real.sqrt (2 / Real.pi) * (2 * Z * Real.exp (-Z ^ 2 / Ω_Sk) / (Ω_Sk * Ω_kD)) *
        ∫ y in Ioi (0 : ℝ),
          Real.sqrt (σSq_Sk * (y ^ 2 + C_k) + (1 / y ^ 4) * σSq_kD * C_k ^ 2 * Z ^ 2) *
            Real.exp (-(Ω_Sk * y ^ 4 + C_k * Ω_kD * Z ^ 2) / (y ^ 2 * Ω_Sk * Ω_kD)) := by
  unfold afOutageRateFormula; rfl

/-- Integrability on `(0, ∞)` of the single-integral integrand in Equation 21. -/
theorem integrableOn_afOutageRateIntegrand {C_k Ω_Sk Ω_kD σSq_Sk σSq_kD Z : ℝ}
    (hC : 0 < C_k) (hSk : 0 < Ω_Sk) (hkD : 0 < Ω_kD)
    (hσ1 : 0 ≤ σSq_Sk) (hσ2 : 0 ≤ σSq_kD) (hZ : 0 < Z) : IntegrableOn
      (fun y : ℝ ↦ Real.sqrt (σSq_Sk * (y ^ 2 + C_k) + (1 / y ^ 4) * σSq_kD * C_k ^ 2 * Z ^ 2) *
          Real.exp (-(Ω_Sk * y ^ 4 + C_k * Ω_kD * Z ^ 2) / (y ^ 2 * Ω_Sk * Ω_kD)))
      (Ioi 0) := by
  set a : ℝ := Ω_kD⁻¹; have ha : 0 < a := inv_pos.mpr hkD
  set b : ℝ := C_k * Z ^ 2 / Ω_Sk; have hb : 0 < b := by positivity
  let c1 : ℝ := Real.sqrt σSq_Sk; let c0 : ℝ := Real.sqrt σSq_Sk * Real.sqrt C_k
  let cm2 : ℝ := Real.sqrt σSq_kD * C_k * Z
  let dom : ℝ → ℝ := fun y : ℝ ↦ (c1 * y ^ (1 : ℝ) + c0 * y ^ (0 : ℝ) + cm2 * y ^ (-2 : ℝ)) *
      Real.exp (-(a * y ^ 2 + b / y ^ 2))
  have hdom_int : IntegrableOn dom (Ioi 0) := by
    refine (((integrableOn_rpow_mul_exp_basset 1 ha hb).const_mul c1).add
      ((integrableOn_rpow_mul_exp_basset 0 ha hb).const_mul c0) |>.add
      ((integrableOn_rpow_mul_exp_basset (-2) ha hb).const_mul cm2)).congr
      (Eventually.of_forall fun y ↦ ?_)
    dsimp only [Pi.add_apply, dom]; ring
  refine hdom_int.mono' (by fun_prop : Measurable _).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y)
  rw [Real.norm_of_nonneg (by positivity),
    show -(Ω_Sk * y ^ 4 + C_k * Ω_kD * Z ^ 2) / (y ^ 2 * Ω_Sk * Ω_kD) =
      -(a * y ^ 2 + b / y ^ 2) by dsimp only [a, b]; field_simp [hy.ne', hSk.ne', hkD.ne']]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  set A : ℝ := σSq_Sk * (y ^ 2 + C_k); set B : ℝ := (1 / y ^ 4) * σSq_kD * C_k ^ 2 * Z ^ 2
  have hsqrt_add : Real.sqrt (A + B) ≤ Real.sqrt A + Real.sqrt B := by
    have hsq1 : (Real.sqrt (A + B)) ^ 2 = A + B := Real.sq_sqrt (by positivity)
    have hsq2 : (Real.sqrt A + Real.sqrt B) ^ 2 = A + B + 2 * Real.sqrt A * Real.sqrt B := by
      rw [add_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; ring
    nlinarith [Real.sqrt_nonneg (A + B), Real.sqrt_nonneg A, Real.sqrt_nonneg B]
  have hsqrtA : Real.sqrt A ≤ c1 * y ^ (1 : ℝ) + c0 * y ^ (0 : ℝ) := by
    dsimp only [A, c1, c0]; rw [Real.sqrt_mul hσ1, Real.rpow_one, Real.rpow_zero, mul_one]
    have hrad : Real.sqrt (y ^ 2 + C_k) ≤ y + Real.sqrt C_k := by
      have hsq1 : (Real.sqrt (y ^ 2 + C_k)) ^ 2 = y ^ 2 + C_k := Real.sq_sqrt (by positivity)
      have hsq2 : (y + Real.sqrt C_k) ^ 2 = y ^ 2 + C_k + 2 * y * Real.sqrt C_k := by
        rw [add_sq, Real.sq_sqrt hC.le]; ring
      nlinarith [Real.sqrt_nonneg (y ^ 2 + C_k), Real.sqrt_nonneg C_k]
    nlinarith [Real.sqrt_nonneg σSq_Sk]
  have hsqrtB : Real.sqrt B = cm2 * y ^ (-2 : ℝ) := by
    dsimp only [B, cm2]
    have hB_eq : (1 / y ^ 4) * σSq_kD * C_k ^ 2 * Z ^ 2 =
        (Real.sqrt σSq_kD * C_k * Z * y ^ (-2 : ℝ)) ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hσ2, ← Real.rpow_natCast (y ^ (-2 : ℝ)),
        ← Real.rpow_mul hy.le, show ((-2 : ℝ) * ((2 : ℕ) : ℝ)) = -4 by push_cast; ring,
        Real.rpow_neg hy.le, Real.rpow_ofNat]; ring
    rw [hB_eq, Real.sqrt_sq (by positivity)]
  linarith

/-- Strict positivity of `afOutageRateFormula` when `0 < C_k`, `0 < Ω_Sk`, `0 < Ω_kD`,
`0 ≤ σSq_Sk`, `0 ≤ σSq_kD`, `0 < σSq_Sk + σSq_kD`, and `0 < Z`. -/
theorem afOutageRateFormula_pos {C_k Ω_Sk Ω_kD σSq_Sk σSq_kD Z : ℝ}
    (hC : 0 < C_k) (hSk : 0 < Ω_Sk) (hkD : 0 < Ω_kD)
    (hσ1 : 0 ≤ σSq_Sk) (hσ2 : 0 ≤ σSq_kD) (hσ : 0 < σSq_Sk + σSq_kD) (hZ : 0 < Z) :
    0 < afOutageRateFormula C_k Ω_Sk Ω_kD σSq_Sk σSq_kD Z := by
  rw [afOutageRateFormula_def]
  let g : ℝ → ℝ := fun y : ℝ ↦
    Real.sqrt (σSq_Sk * (y ^ 2 + C_k) + (1 / y ^ 4) * σSq_kD * C_k ^ 2 * Z ^ 2) *
      Real.exp (-(Ω_Sk * y ^ 4 + C_k * Ω_kD * Z ^ 2) / (y ^ 2 * Ω_Sk * Ω_kD))
  have hg_pos : ∀ y ∈ Ioi (0 : ℝ), 0 < g y := by
    intro y (hy : 0 < y); dsimp only [g]
    have hrad : 0 < σSq_Sk * (y ^ 2 + C_k) + (1 / y ^ 4) * σSq_kD * C_k ^ 2 * Z ^ 2 := by
      rcases lt_or_ge 0 σSq_Sk with h1 | h1
      · positivity
      · have h2 : 0 < σSq_kD := by linarith
        positivity
    positivity
  have hint_pos : 0 < ∫ y in Ioi (0 : ℝ), g y := by
    rw [integral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun y ↦ by positivity)
      (integrableOn_afOutageRateIntegrand hC hSk hkD hσ1 hσ2 hZ),
      Measure.restrict_apply' measurableSet_Ioi]
    exact (IsOpen.measure_pos volume isOpen_Ioi nonempty_Ioi).trans_le
      (measure_mono fun y hy ↦ ⟨(hg_pos y hy).ne', hy⟩)
  positivity

private lemma integrableOn_and_integral_Ioi_mul_gaussianPDFReal (v : NNReal) :
    IntegrableOn (fun w_dot : ℝ ↦ w_dot * gaussianPDFReal 0 v w_dot) (Ioi 0) ∧
      (∫ w_dot in Ioi (0 : ℝ), w_dot * gaussianPDFReal 0 v w_dot) =
        Real.sqrt (v : ℝ) / Real.sqrt (2 * Real.pi) := by
  by_cases hv : v = 0
  · subst hv
    have h0 : ∀ w_dot ∈ Ioi (0 : ℝ), w_dot * gaussianPDFReal 0 0 w_dot = 0 := by
      intro w_dot _; simp [gaussianPDFReal_zero_var]
    exact ⟨integrableOn_zero.congr_fun (fun w_dot hw ↦ (h0 w_dot hw).symm) measurableSet_Ioi, by
      rw [setIntegral_congr_fun measurableSet_Ioi h0]; simp⟩
  · have hv_pos : 0 < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
    have h2v : 0 < 2 * (v : ℝ) := by positivity
    have hprob := isProbabilityMeasure_rayleighMeasure h2v
    let c : ℝ := (v : ℝ) / Real.sqrt (2 * Real.pi * (v : ℝ))
    have hcongr_Ioi : ∀ w_dot ∈ Ioi (0 : ℝ),
        w_dot * gaussianPDFReal 0 v w_dot = c * rayleighPDFReal (2 * (v : ℝ)) w_dot := by
      intro w_dot (hw : 0 < w_dot)
      rw [gaussianPDFReal_def, rayleighPDFReal_of_pos h2v hw]; dsimp only [c]; rw [sub_zero]
      field_simp [hv_pos.ne',
        (Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi * (v : ℝ))).ne']
    have hray_int : IntegrableOn (fun w_dot : ℝ ↦ c * rayleighPDFReal (2 * (v : ℝ)) w_dot)
        (Ioi 0) := (integrable_rayleighPDFReal (2 * (v : ℝ))).integrableOn.const_mul c
    refine ⟨hray_int.congr_fun (fun w_dot hw ↦ (hcongr_Ioi w_dot hw).symm) measurableSet_Ioi, ?_⟩
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr_Ioi, integral_const_mul,
      ← integral_indicator measurableSet_Ioi]
    have hsupp : (Ioi (0 : ℝ)).indicator (rayleighPDFReal (2 * (v : ℝ))) =
        rayleighPDFReal (2 * (v : ℝ)) := by
      ext w_dot; by_cases hw : w_dot ∈ Ioi (0 : ℝ)
      · rw [Set.indicator_of_mem hw]
      · rw [Set.indicator_of_notMem hw, rayleighPDFReal_of_nonpos (not_lt.mp hw)]
    have h1 := integral_rayleighMeasure_eq (2 * (v : ℝ)) (fun _ ↦ (1 : ℝ))
    simp only [integral_const, probReal_univ, one_smul, mul_one] at h1
    rw [hsupp, ← h1, mul_one]; dsimp only [c]; rw [Real.sqrt_mul (by positivity)]
    have hsqv : Real.sqrt (v : ℝ) * Real.sqrt (v : ℝ) = (v : ℝ) := Real.mul_self_sqrt hv_pos.le
    calc (v : ℝ) / (Real.sqrt (2 * Real.pi) * Real.sqrt (v : ℝ))
        = (Real.sqrt (v : ℝ) * Real.sqrt (v : ℝ)) /
            (Real.sqrt (2 * Real.pi) * Real.sqrt (v : ℝ)) := by rw [hsqv]
      _ = Real.sqrt (v : ℝ) / Real.sqrt (2 * Real.pi) :=
          mul_div_mul_right _ _ (Real.sqrt_pos.mpr hv_pos).ne'

private lemma lintegral_ofReal_mul_afJointPDF_eq {C_k Ω_Sk Ω_kD : ℝ}
    (hC : 0 < C_k) (hSk : 0 < Ω_Sk) (hkD : 0 < Ω_kD)
    {v_Sk v_kD : NNReal} (hv : 0 < (v_Sk : ℝ) + (v_kD : ℝ)) {Z : ℝ} (hZ : 0 < Z) :
    (∫⁻ w_dot in Ioi (0 : ℝ),
        ENNReal.ofReal (w_dot * afJointPDF C_k Ω_Sk Ω_kD v_Sk v_kD (Z, w_dot))) =
      ENNReal.ofReal (afOutageRateFormula C_k Ω_Sk Ω_kD (v_Sk : ℝ) (v_kD : ℝ) Z) := by
  let μ₀ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let H : ℝ → ℝ → ℝ := fun w_dot y ↦
    w_dot * afJointCondIntegrand C_k Ω_Sk Ω_kD v_Sk v_kD (Z, w_dot) y
  let K : ℝ := (4 * Z / (Ω_Sk * Ω_kD)) * Real.exp (-Z ^ 2 / Ω_Sk) / Real.sqrt (2 * Real.pi)
  let J : ℝ → ℝ := fun y : ℝ ↦
    Real.sqrt ((v_Sk : ℝ) * (y ^ 2 + C_k) + (1 / y ^ 4) * (v_kD : ℝ) * C_k ^ 2 * Z ^ 2) *
      Real.exp (-(Ω_Sk * y ^ 4 + C_k * Ω_kD * Z ^ 2) / (y ^ 2 * Ω_Sk * Ω_kD))
  have hH_meas : Measurable (Function.uncurry H) :=
    measurable_fst.mul ((measurable_afJointCondIntegrand C_k Ω_Sk Ω_kD v_Sk v_kD).comp
      ((measurable_const.prodMk measurable_fst).prodMk measurable_snd))
  have hstep1 :
      (∫⁻ w_dot, ENNReal.ofReal (w_dot * afJointPDF C_k Ω_Sk Ω_kD v_Sk v_kD (Z, w_dot)) ∂μ₀) =
        ∫⁻ w_dot, ∫⁻ y, ENNReal.ofReal (H w_dot y) ∂μ₀ ∂μ₀ := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun w_dot (hw : 0 < w_dot) ↦ ?_
    rw [afJointPDF_def, ← integral_const_mul, ofReal_integral_eq_lintegral_ofReal
        ((integrableOn_afJointCondIntegrand hC hSk hkD hv hZ).const_mul w_dot)
        (Eventually.of_forall fun y ↦
          mul_nonneg hw.le (afJointCondIntegrand_nonneg hC hSk hkD v_Sk v_kD (Z, w_dot) y))]
  have hstep2 : (∫⁻ y, ∫⁻ w_dot, ENNReal.ofReal (H w_dot y) ∂μ₀ ∂μ₀) =
        ∫⁻ y, ENNReal.ofReal (K * J y) ∂μ₀ := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_
    have hnot : ¬(Z ≤ 0 ∨ y ≤ 0) := not_or.mpr ⟨not_le.mpr hZ, not_le.mpr hy⟩
    let c_y : ℝ := (4 * Z * (C_k + y ^ 2) / (y * Ω_Sk * Ω_kD)) * Real.exp (-Z ^ 2 / Ω_Sk) *
        Real.exp (-(Ω_Sk * y ^ 4 + C_k * Ω_kD * Z ^ 2) / (y ^ 2 * Ω_Sk * Ω_kD))
    have hc_y : 0 ≤ c_y := by positivity
    have hcongr : ∀ w_dot : ℝ, H w_dot y =
        c_y * (w_dot * gaussianPDFReal 0 (afCondDerivVar C_k v_Sk v_kD Z y) w_dot) :=
      fun w_dot ↦ by
        dsimp only [H, c_y]; rw [afJointCondIntegrand_def, ite_eq_right hnot]; ring
    rcases integrableOn_and_integral_Ioi_mul_gaussianPDFReal
        (afCondDerivVar C_k v_Sk v_kD Z y) with ⟨hg_int, hg_val⟩
    simp_rw [hcongr]; rw [← ofReal_integral_eq_lintegral_ofReal (hg_int.const_mul c_y)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with w_dot (hw : 0 < w_dot)
          exact mul_nonneg hc_y (mul_nonneg hw.le (gaussianPDFReal_nonneg _ _ _))),
      integral_const_mul, hg_val, sqrt_coe_afCondDerivVar_eq hC v_Sk v_kD hy]
    congr 1; dsimp only [c_y, K, J]; field_simp [hy.ne', (by positivity : C_k + y ^ 2 ≠ 0)]
  have hKJ_eq : K * ∫ y, J y ∂μ₀ = afOutageRateFormula C_k Ω_Sk Ω_kD (v_Sk : ℝ) (v_kD : ℝ) Z := by
    rw [afOutageRateFormula_def]; dsimp only [K, J]
    have hpref : (4 * Z / (Ω_Sk * Ω_kD)) * Real.exp (-Z ^ 2 / Ω_Sk) / Real.sqrt (2 * Real.pi) =
          Real.sqrt (2 / Real.pi) * (2 * Z * Real.exp (-Z ^ 2 / Ω_Sk) / (Ω_Sk * Ω_kD)) := by
      have hsq :
          ((4 * Z / (Ω_Sk * Ω_kD)) * Real.exp (-Z ^ 2 / Ω_Sk) / Real.sqrt (2 * Real.pi)) ^ 2 =
          (Real.sqrt (2 / Real.pi) * (2 * Z * Real.exp (-Z ^ 2 / Ω_Sk) / (Ω_Sk * Ω_kD))) ^ 2 := by
        simp only [div_pow, mul_pow]
        rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        field_simp [hSk.ne', hkD.ne', Real.pi_ne_zero]; ring
      nlinarith [show 0 ≤ (4 * Z / (Ω_Sk * Ω_kD)) * Real.exp (-Z ^ 2 / Ω_Sk) /
          Real.sqrt (2 * Real.pi) by positivity,
        show 0 ≤ Real.sqrt (2 / Real.pi) * (2 * Z * Real.exp (-Z ^ 2 / Ω_Sk) / (Ω_Sk * Ω_kD)) by
          positivity]
    rw [hpref]
  have hJ_int : Integrable J μ₀ :=
    integrableOn_afOutageRateIntegrand hC hSk hkD v_Sk.coe_nonneg v_kD.coe_nonneg hZ
  rw [hstep1, lintegral_lintegral_swap (Measurable.ennreal_ofReal hH_meas).aemeasurable,
    hstep2, ← ofReal_integral_eq_lintegral_ofReal (hJ_int.const_mul K)
      (Eventually.of_forall fun y ↦ mul_nonneg (by positivity) (by dsimp only [J]; positivity)),
    integral_const_mul, hKJ_eq]

/-- Integrability on `(0, ∞)` of the Rice integrand `ẇ ↦ ẇ * afJointPDF ... (Z, ẇ)` for
`0 < C_k`, `0 < Ω_Sk`, `0 < Ω_kD`, `0 < (v_Sk : ℝ) + (v_kD : ℝ)`, and `0 < Z`. -/
theorem integrableOn_mul_afJointPDF {C_k Ω_Sk Ω_kD : ℝ}
    (hC : 0 < C_k) (hSk : 0 < Ω_Sk) (hkD : 0 < Ω_kD)
    {v_Sk v_kD : NNReal} (hv : 0 < (v_Sk : ℝ) + (v_kD : ℝ)) {Z : ℝ} (hZ : 0 < Z) : IntegrableOn
      (fun w_dot : ℝ ↦ w_dot * afJointPDF C_k Ω_Sk Ω_kD v_Sk v_kD (Z, w_dot)) (Ioi 0) := by
  refine ⟨(measurable_id.mul ((measurable_afJointPDF C_k Ω_Sk Ω_kD v_Sk v_kD).comp
    (measurable_const.prodMk measurable_id))).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with w_dot (hw : 0 < w_dot)
        exact mul_nonneg hw.le (afJointPDF_nonneg hC hSk hkD v_Sk v_kD (Z, w_dot))),
    lintegral_ofReal_mul_afJointPDF_eq hC hSk hkD hv hZ]
  exact ENNReal.ofReal_lt_top

/-- **Equation 21 (`\label{19}`, Rice level-crossing rate of `afJointPDF`)**: For `0 < C_k`,
`0 < Ω_Sk`, `0 < Ω_kD`, `0 < (v_Sk : ℝ) + (v_kD : ℝ)`, and `0 < Z`, the downward Rice
level-crossing rate `N_k(Z) = ∫_0^∞ ẇ f_{W_k^{AF}, Ẇ_k^{AF}}(Z, ẇ) dẇ` equals
`afOutageRateFormula`. -/
theorem riceLevelCrossingRate_afJointPDF_eq {C_k Ω_Sk Ω_kD : ℝ}
    (hC : 0 < C_k) (hSk : 0 < Ω_Sk) (hkD : 0 < Ω_kD)
    {v_Sk v_kD : NNReal} (hv : 0 < (v_Sk : ℝ) + (v_kD : ℝ)) {Z : ℝ} (hZ : 0 < Z) :
    riceLevelCrossingRate (afJointPDF C_k Ω_Sk Ω_kD v_Sk v_kD) Z =
      afOutageRateFormula C_k Ω_Sk Ω_kD (v_Sk : ℝ) (v_kD : ℝ) Z := by
  rw [riceLevelCrossingRate_def]
  have hLHS_nn : 0 ≤ ∫ w_dot in Ioi (0 : ℝ),
      w_dot * afJointPDF C_k Ω_Sk Ω_kD v_Sk v_kD (Z, w_dot) :=
    setIntegral_nonneg measurableSet_Ioi fun w_dot (hw : 0 < w_dot) ↦
      mul_nonneg hw.le (afJointPDF_nonneg hC hSk hkD v_Sk v_kD (Z, w_dot))
  have hRHS_nn : 0 ≤ afOutageRateFormula C_k Ω_Sk Ω_kD (v_Sk : ℝ) (v_kD : ℝ) Z := by
    rw [afOutageRateFormula_def]
    exact mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioi fun y _ ↦ by
      positivity)
  rw [← ENNReal.ofReal_eq_ofReal_iff hLHS_nn hRHS_nn,
    ofReal_integral_eq_lintegral_ofReal (integrableOn_mul_afJointPDF hC hSk hkD hv hZ)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with w_dot (hw : 0 < w_dot)
          exact mul_nonneg hw.le (afJointPDF_nonneg hC hSk hkD v_Sk v_kD (Z, w_dot))),
    lintegral_ofReal_mul_afJointPDF_eq hC hSk hkD hv hZ]

/-! ### Doppler-parameterized AF branch AOR and system AOR / AOD (Equations 11–12, 20–21) -/

/-- Doppler-parameterized average outage rate `N_k(Z)` of fixed-gain AF relay branch `k` under 2D
isotropic scattering with maximum Doppler frequencies `f_mS, f_mk, f_mD` (Equations 4–5, 21). -/
def afBranchOutageRate (C_k Ω_Sk Ω_kD f_mS f_mk f_mD Z : ℝ) : ℝ :=
  afOutageRateFormula C_k Ω_Sk Ω_kD
    (dopplerDerivVar Ω_Sk f_mS f_mk) (dopplerDerivVar Ω_kD f_mk f_mD) Z

/-- Unfolding equation for `afBranchOutageRate`. -/
theorem afBranchOutageRate_def (C_k Ω_Sk Ω_kD f_mS f_mk f_mD Z : ℝ) :
    afBranchOutageRate C_k Ω_Sk Ω_kD f_mS f_mk f_mD Z = afOutageRateFormula C_k Ω_Sk Ω_kD
        (dopplerDerivVar Ω_Sk f_mS f_mk) (dopplerDerivVar Ω_kD f_mk f_mD) Z := by
  unfold afBranchOutageRate; rfl

/-- Evaluation of `riceLevelCrossingRate` for `afJointPDF` with isotropic-scattering Doppler
variances `dopplerDerivVarNNReal`. -/
theorem riceLevelCrossingRate_afJointPDF_doppler_eq {C_k Ω_Sk Ω_kD f_mS f_mk f_mD Z : ℝ}
    (hC : 0 < C_k) (hSk : 0 < Ω_Sk) (hkD : 0 < Ω_kD)
    (hf : 0 < f_mS ^ 2 + f_mk ^ 2 ∨ 0 < f_mk ^ 2 + f_mD ^ 2) (hZ : 0 < Z) :
    riceLevelCrossingRate
      (afJointPDF C_k Ω_Sk Ω_kD
        (dopplerDerivVarNNReal Ω_Sk f_mS f_mk) (dopplerDerivVarNNReal Ω_kD f_mk f_mD)) Z =
      afBranchOutageRate C_k Ω_Sk Ω_kD f_mS f_mk f_mD Z := by
  have hv : 0 < (dopplerDerivVarNNReal Ω_Sk f_mS f_mk : ℝ) +
      (dopplerDerivVarNNReal Ω_kD f_mk f_mD : ℝ) := by
    rw [coe_dopplerDerivVarNNReal hSk.le, coe_dopplerDerivVarNNReal hkD.le,
      dopplerDerivVar_def, dopplerDerivVar_def]
    rcases hf with h1 | h2
    · have : 0 ≤ Real.pi ^ 2 * Ω_kD * (f_mk ^ 2 + f_mD ^ 2) := by positivity
      linarith [show 0 < Real.pi ^ 2 * Ω_Sk * (f_mS ^ 2 + f_mk ^ 2) by positivity]
    · have : 0 ≤ Real.pi ^ 2 * Ω_Sk * (f_mS ^ 2 + f_mk ^ 2) := by positivity
      linarith [show 0 < Real.pi ^ 2 * Ω_kD * (f_mk ^ 2 + f_mD ^ 2) by positivity]
  rw [riceLevelCrossingRate_afJointPDF_eq hC hSk hkD hv hZ,
    coe_dopplerDerivVarNNReal hSk.le, coe_dopplerDerivVarNNReal hkD.le, afBranchOutageRate_def]

/-- **System AOR of fixed-gain AF opportunistic relaying (combining Equations 11, 20, and 21)**:
`N(Z) = ∑_{k=1}^M (∏_{i ≠ k} F_{W_i^{AF}}(Z)) N_k(Z)` for `0 < Z`. -/
theorem afSystemOutageRate_eq {M : ℕ} {C Ω_Sk Ω_kD : Fin M → ℝ} {v_Sk v_kD : Fin M → NNReal}
    (hC : ∀ k, 0 < C k) (hSk : ∀ k, 0 < Ω_Sk k) (hkD : ∀ k, 0 < Ω_kD k)
    (hv : ∀ k, 0 < (v_Sk k : ℝ) + (v_kD k : ℝ)) {Z : ℝ} (hZ : 0 < Z) : systemOutageRate
      (fun k ↦ afJointPDF (C k) (Ω_Sk k) (Ω_kD k) (v_Sk k) (v_kD k))
      (fun k ↦ ((rayleighMeasure (Ω_Sk k)).prod (rayleighMeasure (Ω_kD k))).map
        (fun p : ℝ × ℝ ↦ afSelectionVar (C k) p.1 p.2)) Z =
      ∑ k : Fin M, (∏ i ∈ Finset.univ.erase k, afOutageCDF (C i) (Ω_Sk i) (Ω_kD i) Z) *
          afOutageRateFormula (C k) (Ω_Sk k) (Ω_kD k) (v_Sk k : ℝ) (v_kD k : ℝ) Z := by
  rw [systemOutageRate_eq_sum _
    (fun k ↦ integrableOn_mul_afJointPDF (hC k) (hSk k) (hkD k) (hv k) hZ)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [otherBranchesOutageProb_def, branchOutageRate_def, ← riceLevelCrossingRate_def,
    riceLevelCrossingRate_afJointPDF_eq (hC k) (hSk k) (hkD k) (hv k) hZ]
  congr 1
  exact Finset.prod_congr rfl fun i _ ↦ cdf_map_afSelectionVar_eq (hC i) (hSk i) (hkD i) Z

/-- **System AOD of fixed-gain AF opportunistic relaying (combining Equations 12, 20, and 21)**:
`T(Z) = (∑_{k=1}^M N_k(Z) / F_{W_k^{AF}}(Z))⁻¹` for `0 < Z`, using `afOutageCDF_pos`. -/
theorem afSystemOutageDuration_eq {M : ℕ} {C Ω_Sk Ω_kD : Fin M → ℝ} {v_Sk v_kD : Fin M → NNReal}
    (hC : ∀ k, 0 < C k) (hSk : ∀ k, 0 < Ω_Sk k) (hkD : ∀ k, 0 < Ω_kD k)
    (hv : ∀ k, 0 < (v_Sk k : ℝ) + (v_kD k : ℝ)) {Z : ℝ} (hZ : 0 < Z) : systemOutageDuration
      (fun k ↦ afJointPDF (C k) (Ω_Sk k) (Ω_kD k) (v_Sk k) (v_kD k))
      (fun k ↦ ((rayleighMeasure (Ω_Sk k)).prod (rayleighMeasure (Ω_kD k))).map
        (fun p : ℝ × ℝ ↦ afSelectionVar (C k) p.1 p.2)) Z =
      (∑ k : Fin M, afOutageRateFormula (C k) (Ω_Sk k) (Ω_kD k) (v_Sk k : ℝ) (v_kD k : ℝ) Z /
          afOutageCDF (C k) (Ω_Sk k) (Ω_kD k) Z)⁻¹ := by
  have hcdf_ne : ∀ k : Fin M,
      cdf (((rayleighMeasure (Ω_Sk k)).prod (rayleighMeasure (Ω_kD k))).map
        (fun p : ℝ × ℝ ↦ afSelectionVar (C k) p.1 p.2)) Z ≠ 0 := by
    intro k; rw [cdf_map_afSelectionVar_eq (hC k) (hSk k) (hkD k) Z]
    exact (afOutageCDF_pos (hC k) (hSk k) (hkD k) hZ).ne'
  rw [systemOutageDuration_eq_inv_sum_div
    (fun k ↦ integrableOn_mul_afJointPDF (hC k) (hSk k) (hkD k) (hv k) hZ) hcdf_ne]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [branchOutageRate_def, ← riceLevelCrossingRate_def,
    riceLevelCrossingRate_afJointPDF_eq (hC k) (hSk k) (hkD k) (hv k) hZ,
    cdf_map_afSelectionVar_eq (hC k) (hSk k) (hkD k) Z]

/-! ### Section IV: Symmetric fixed-endpoint Doppler-normalized AF AOR and AOD -/

/-- Doppler-normalized system AOR `N(Z) / f_m0` for a symmetric `M`-relay fixed-gain AF system
with fixed endpoints (`f_mS = f_mD = 0`), mobile relays (`f_mk = f_m0`), and `Ω_Sk = Ω_kD = Ω`. -/
def afNormalizedSystemOutageRate (M : ℕ) (C Ω Z : ℝ) : ℝ :=
  (M : ℝ) * afOutageCDF C Ω Ω Z ^ (M - 1) * afBranchOutageRate C Ω Ω 0 1 0 Z

/-- Doppler-normalized system AOD `T(Z) * f_m0` for a symmetric `M`-relay fixed-gain AF system
with fixed endpoints (`f_mS = f_mD = 0`), mobile relays (`f_mk = f_m0`), and `Ω_Sk = Ω_kD = Ω`. -/
def afNormalizedSystemOutageDuration (M : ℕ) (C Ω Z : ℝ) : ℝ :=
  afOutageCDF C Ω Ω Z / ((M : ℝ) * afBranchOutageRate C Ω Ω 0 1 0 Z)

/-- Factoring out the relay Doppler frequency `f_m0 ≥ 0` from `N_k(Z)` when `f_mS = f_mD = 0` and
`f_mk = f_m0` (Section IV). -/
theorem afBranchOutageRate_fixed_endpoints {C_k Ω_Sk Ω_kD f_m0 Z : ℝ} (hf : 0 ≤ f_m0) :
    afBranchOutageRate C_k Ω_Sk Ω_kD 0 f_m0 0 Z =
      f_m0 * afBranchOutageRate C_k Ω_Sk Ω_kD 0 1 0 Z := by
  rw [afBranchOutageRate_def, afBranchOutageRate_def,
    afOutageRateFormula_def, afOutageRateFormula_def]
  have hv1 : dopplerDerivVar Ω_Sk 0 f_m0 = f_m0 ^ 2 * dopplerDerivVar Ω_Sk 0 1 := by
    rw [dopplerDerivVar_def, dopplerDerivVar_def]; ring
  have hv2 : dopplerDerivVar Ω_kD f_m0 0 = f_m0 ^ 2 * dopplerDerivVar Ω_kD 1 0 := by
    rw [dopplerDerivVar_def, dopplerDerivVar_def]; ring
  rw [hv1, hv2]
  have hcongr : (fun y : ℝ ↦ Real.sqrt (f_m0 ^ 2 * dopplerDerivVar Ω_Sk 0 1 * (y ^ 2 + C_k) +
          (1 / y ^ 4) * (f_m0 ^ 2 * dopplerDerivVar Ω_kD 1 0) * C_k ^ 2 * Z ^ 2) *
          Real.exp (-(Ω_Sk * y ^ 4 + C_k * Ω_kD * Z ^ 2) / (y ^ 2 * Ω_Sk * Ω_kD))) =
        fun y : ℝ ↦ f_m0 * (Real.sqrt (dopplerDerivVar Ω_Sk 0 1 * (y ^ 2 + C_k) +
            (1 / y ^ 4) * dopplerDerivVar Ω_kD 1 0 * C_k ^ 2 * Z ^ 2) *
            Real.exp (-(Ω_Sk * y ^ 4 + C_k * Ω_kD * Z ^ 2) / (y ^ 2 * Ω_Sk * Ω_kD))) := by
    ext y
    have hfactor : f_m0 ^ 2 * dopplerDerivVar Ω_Sk 0 1 * (y ^ 2 + C_k) +
          (1 / y ^ 4) * (f_m0 ^ 2 * dopplerDerivVar Ω_kD 1 0) * C_k ^ 2 * Z ^ 2 =
          f_m0 ^ 2 * (dopplerDerivVar Ω_Sk 0 1 * (y ^ 2 + C_k) +
            (1 / y ^ 4) * dopplerDerivVar Ω_kD 1 0 * C_k ^ 2 * Z ^ 2) := by ring
    rw [hfactor, Real.sqrt_mul (sq_nonneg f_m0), Real.sqrt_sq hf]; ring
  rw [hcongr, integral_const_mul]; ring

/-- **Section IV normalized system AOR `N(Z) / f_m0`** for symmetric fixed-gain AF relays. -/
theorem afNormalizedSystemOutageRate_eq {M : ℕ} {C Ω f_m0 Z : ℝ}
    (hC : 0 < C) (hΩ : 0 < Ω) (hf : 0 < f_m0) (hZ : 0 < Z) : systemOutageRate
      (fun _ : Fin M ↦ afJointPDF C Ω Ω
        (dopplerDerivVarNNReal Ω 0 f_m0) (dopplerDerivVarNNReal Ω f_m0 0))
      (fun _ : Fin M ↦ ((rayleighMeasure Ω).prod (rayleighMeasure Ω)).map
        (fun p : ℝ × ℝ ↦ afSelectionVar C p.1 p.2)) Z / f_m0 =
      afNormalizedSystemOutageRate M C Ω Z := by
  have hv : 0 < (dopplerDerivVarNNReal Ω 0 f_m0 : ℝ) + (dopplerDerivVarNNReal Ω f_m0 0 : ℝ) := by
    rw [coe_dopplerDerivVarNNReal hΩ.le, coe_dopplerDerivVarNNReal hΩ.le,
      dopplerDerivVar_def, dopplerDerivVar_def]; positivity
  rw [afSystemOutageRate_eq (fun _ ↦ hC) (fun _ ↦ hΩ) (fun _ ↦ hΩ) (fun _ ↦ hv) hZ]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _),
    coe_dopplerDerivVarNNReal hΩ.le]
  rw [← afBranchOutageRate_def, afBranchOutageRate_fixed_endpoints hf.le,
    afNormalizedSystemOutageRate]
  field_simp [hf.ne']

/-- **Section IV normalized system AOD `T(Z) * f_m0`** for symmetric fixed-gain AF relays
(`M ≥ 1`). -/
theorem afNormalizedSystemOutageDuration_eq {M : ℕ} [NeZero M] {C Ω f_m0 Z : ℝ}
    (hC : 0 < C) (hΩ : 0 < Ω) (hf : 0 < f_m0) (hZ : 0 < Z) : systemOutageDuration
      (fun _ : Fin M ↦ afJointPDF C Ω Ω
        (dopplerDerivVarNNReal Ω 0 f_m0) (dopplerDerivVarNNReal Ω f_m0 0))
      (fun _ : Fin M ↦ ((rayleighMeasure Ω).prod (rayleighMeasure Ω)).map
        (fun p : ℝ × ℝ ↦ afSelectionVar C p.1 p.2)) Z * f_m0 =
      afNormalizedSystemOutageDuration M C Ω Z := by
  have hv : 0 < (dopplerDerivVarNNReal Ω 0 f_m0 : ℝ) + (dopplerDerivVarNNReal Ω f_m0 0 : ℝ) := by
    rw [coe_dopplerDerivVarNNReal hΩ.le, coe_dopplerDerivVarNNReal hΩ.le,
      dopplerDerivVar_def, dopplerDerivVar_def]; positivity
  rw [afSystemOutageDuration_eq (fun _ ↦ hC) (fun _ ↦ hΩ) (fun _ ↦ hΩ) (fun _ ↦ hv) hZ]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    coe_dopplerDerivVarNNReal hΩ.le]
  rw [← afBranchOutageRate_def, afBranchOutageRate_fixed_endpoints hf.le,
    afNormalizedSystemOutageDuration]
  have hM : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hcdf : afOutageCDF C Ω Ω Z ≠ 0 := (afOutageCDF_pos hC hΩ hΩ hZ).ne'
  have hrate : afBranchOutageRate C Ω Ω 0 1 0 Z ≠ 0 := by
    rw [afBranchOutageRate_def]
    refine (afOutageRateFormula_pos hC hΩ hΩ
      (by rw [dopplerDerivVar_def]; positivity)
      (by rw [dopplerDerivVar_def]; positivity) ?_ hZ).ne'
    rw [dopplerDerivVar_def, dopplerDerivVar_def]; positivity
  field_simp [hM, hcdf, hrate, hf.ne']

/-- Section IV parameter specialization `Ω = 1 / 2` (`0.5`) and `R = 1` bps/Hz. -/
theorem sectionIV_benchmark_params (P_T N_0 : ℝ) :
    afGainParam P_T N_0 (1 / 2) = 1 / 2 + N_0 / P_T ∧
      outageThreshold P_T N_0 1 = Real.sqrt (3 / (P_T / N_0)) := by
  refine ⟨afGainParam_def P_T N_0 (1 / 2), ?_⟩
  rw [outageThreshold_def]; congr 2; norm_num

end

end Papers.arxiv_1005_0732
