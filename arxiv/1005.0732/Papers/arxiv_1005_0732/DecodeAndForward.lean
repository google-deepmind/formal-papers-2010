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
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Decode-and-Forward Relaying Outage Rate and Outage Duration

Formalizes Section III-B (Equations 13–19) and the decode-and-forward specialization of Section IV
of Zoran Hadzi-Velkov and Nikola Zlatanov, *Outage Rates and Outage Durations of Opportunistic
Relaying Systems* (`arXiv:1005.0732v1`).

## Main declarations

- `dfRayleighRate`, `dfBranchMeasure`, `dfBranchPDF`: harmonic-sum Rayleigh rate
  `Λ_k = Ω_{Sk}⁻¹ + Ω_{kD}⁻¹`, Rayleigh law, and density `f_{W_k}(w)` of the decode-and-forward
  (DF) selection variable `W_k^{DF} = min {α_{Sk}, α_{kD}}` (Equations 13 and 14).
- `hasLaw_dfSelectionVar`: probabilistic proof that for independent Rayleigh hop gains `α_{Sk}`
  and `α_{kD}`, `W_k^{DF} = min {α_{Sk}, α_{kD}}` follows `dfBranchMeasure Ω_{Sk} Ω_{kD}`.
- `dfDerivSelector`, `hasDerivAt_dfSelectionVar`: piecewise time-derivative selector `Ẇ_k`
  (Equation 15) and pathwise differentiability of `min {α_{Sk}(t), α_{kD}(t)}` off the tie locus.
- `dfJointPDF`, `map_dfSelectionVar_deriv_eq_withDensity_dfJointPDF`: joint probability density
  `f_{W_k, Ẇ_k}(w, ẇ)` (Equation 16) derived as the pushforward law of `(W_k^{DF}, Ẇ_k^{DF})`
  from mutually independent Rayleigh hop gains and zero-mean Gaussian hop derivatives.
- `dfDerivPDF`, `dfJointPDF_eq_mul`, `hasLaw_dfDerivSelector_and_indepFun`: marginal derivative
  density `f_{Ẇ_k}(ẇ)` (Equation 18), product factorization
  `f_{W_k, Ẇ_k}(w, ẇ) = f_{W_k}(w) f_{Ẇ_k}(ẇ)` (Equation 17), and stochastic independence of
  `W_k^{DF}` and `Ẇ_k^{DF}`.
- `riceLevelCrossingRate_dfJointPDF_doppler`, `dfBranchOutageRate_eq`: closed-form DF dual-hop
  branch average outage rate `N_k(Z)` (Equation 19).
- `dfSystemOutageRate`, `dfSystemOutageDuration`, `dfSystemOutageRate_eq_sum`,
  `dfSystemOutageDuration_eq_inv_sum_div`, `dfSystemOutageRate_symm_fixed_div`,
  `dfSystemOutageDuration_symm_fixed_mul`: multi-relay DF system AOR/AOD via Equations 11 and 12
  and Doppler-normalized formulas for symmetric fixed-endpoint relays (Section IV).

## Source correspondence

- `Outage_Rates_Opportunistic_Relaying_Arxiv.tex`, Section III-B (Equations 13–19: `\label{11}`,
  `\label{12}`, `\label{13}`, `\label{14}`, `\label{15}`, `\label{16}`, `\label{17}`) and
  Section IV.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal

namespace Papers.arxiv_1005_0732

noncomputable section

/-! ### DF harmonic-sum parameter, branch law, and PDF (Equations 13 and 14) -/

/-- Harmonic-sum Rayleigh rate `Λ_k = Ω_{Sk}⁻¹ + Ω_{kD}⁻¹` of a decode-and-forward (DF) dual-hop
branch with average squared hop gains `Ω_{Sk}` and `Ω_{kD}` (Equation 14). -/
def dfRayleighRate (Ω_Sk Ω_kD : ℝ) : ℝ :=
  Ω_Sk⁻¹ + Ω_kD⁻¹

/-- Unfolding equation for `dfRayleighRate`. -/
theorem dfRayleighRate_def (Ω_Sk Ω_kD : ℝ) :
    dfRayleighRate Ω_Sk Ω_kD = Ω_Sk⁻¹ + Ω_kD⁻¹ := by
  unfold dfRayleighRate
  rfl

/-- `dfRayleighRate` is strictly positive whenever `0 < Ω_{Sk}` and `0 < Ω_{kD}`. -/
theorem dfRayleighRate_pos {Ω_Sk Ω_kD : ℝ} (hSk : 0 < Ω_Sk) (hkD : 0 < Ω_kD) :
    0 < dfRayleighRate Ω_Sk Ω_kD := by
  unfold dfRayleighRate
  positivity

/-- Quotient form `Λ_k = (Ω_{Sk} + Ω_{kD}) / (Ω_{Sk} Ω_{kD})` for nonzero hop gains. -/
theorem dfRayleighRate_eq_div {Ω_Sk Ω_kD : ℝ} (hSk : Ω_Sk ≠ 0) (hkD : Ω_kD ≠ 0) :
    dfRayleighRate Ω_Sk Ω_kD = (Ω_Sk + Ω_kD) / (Ω_Sk * Ω_kD) := by
  unfold dfRayleighRate
  field_simp [hSk, hkD]
  ring

/-- Probability law `rayleighMeasure (Λ_k⁻¹)` of the DF branch selection variable `W_k^{DF}`
(Equation 14). -/
def dfBranchMeasure (Ω_Sk Ω_kD : ℝ) : Measure ℝ :=
  rayleighMeasure (dfRayleighRate Ω_Sk Ω_kD)⁻¹

/-- Unfolding equation for `dfBranchMeasure`. -/
theorem dfBranchMeasure_def (Ω_Sk Ω_kD : ℝ) :
    dfBranchMeasure Ω_Sk Ω_kD = rayleighMeasure (dfRayleighRate Ω_Sk Ω_kD)⁻¹ := by
  unfold dfBranchMeasure
  rfl

/-- `dfBranchMeasure Ω_Sk Ω_kD` is a probability measure when `0 < Ω_{Sk}` and `0 < Ω_{kD}`. -/
theorem isProbabilityMeasure_dfBranchMeasure {Ω_Sk Ω_kD : ℝ}
    (hSk : 0 < Ω_Sk) (hkD : 0 < Ω_kD) :
    IsProbabilityMeasure (dfBranchMeasure Ω_Sk Ω_kD) := by
  rw [dfBranchMeasure_def]
  exact isProbabilityMeasure_rayleighMeasure (inv_pos.mpr (dfRayleighRate_pos hSk hkD))

/-- Probability density function `f_{W_k}(w)` of the DF branch selection variable `W_k^{DF}`
(Equation 14). -/
def dfBranchPDF (Ω_Sk Ω_kD w : ℝ) : ℝ :=
  rayleighPDFReal (dfRayleighRate Ω_Sk Ω_kD)⁻¹ w

/-- Unfolding equation for `dfBranchPDF`. -/
theorem dfBranchPDF_def (Ω_Sk Ω_kD w : ℝ) :
    dfBranchPDF Ω_Sk Ω_kD w = rayleighPDFReal (dfRayleighRate Ω_Sk Ω_kD)⁻¹ w := by
  unfold dfBranchPDF
  rfl

/-- `dfBranchPDF` is everywhere nonnegative. -/
theorem dfBranchPDF_nonneg (Ω_Sk Ω_kD w : ℝ) :
    0 ≤ dfBranchPDF Ω_Sk Ω_kD w :=
  rayleighPDFReal_nonneg _ w

/-- `dfBranchPDF` is measurable in `w`. -/
@[fun_prop]
theorem measurable_dfBranchPDF (Ω_Sk Ω_kD : ℝ) :
    Measurable (dfBranchPDF Ω_Sk Ω_kD) :=
  measurable_rayleighPDFReal _

/-- `dfBranchPDF` vanishes for `w ≤ 0`. -/
@[simp]
theorem dfBranchPDF_of_nonpos {w : ℝ} (hw : w ≤ 0) (Ω_Sk Ω_kD : ℝ) :
    dfBranchPDF Ω_Sk Ω_kD w = 0 :=
  rayleighPDFReal_of_nonpos hw _

/-- **Equation 14, PDF (`\label{12}`)**: For `0 < Ω_{Sk}`, `0 < Ω_{kD}`, and `0 < w`,
`f_{W_k}(w) = 2 Λ_k w exp(-Λ_k w²)`. -/
@[simp]
theorem dfBranchPDF_of_pos {Ω_Sk Ω_kD w : ℝ}
    (hSk : 0 < Ω_Sk) (hkD : 0 < Ω_kD) (hw : 0 < w) :
    dfBranchPDF Ω_Sk Ω_kD w =
      2 * dfRayleighRate Ω_Sk Ω_kD * w * Real.exp (-dfRayleighRate Ω_Sk Ω_kD * w ^ 2) := by
  have hΛ : 0 < dfRayleighRate Ω_Sk Ω_kD := dfRayleighRate_pos hSk hkD
  rw [dfBranchPDF_def, rayleighPDFReal_of_pos (inv_pos.mpr hΛ) hw,
    show 2 * w / (dfRayleighRate Ω_Sk Ω_kD)⁻¹ = 2 * dfRayleighRate Ω_Sk Ω_kD * w by
      rw [div_inv_eq_mul]; ring,
    show -w ^ 2 / (dfRayleighRate Ω_Sk Ω_kD)⁻¹ = -dfRayleighRate Ω_Sk Ω_kD * w ^ 2 by
      rw [div_inv_eq_mul]; ring]

/-- **Equation 14, CDF (`\label{12}`)**: `F_{W_k}(w) = 1 - exp(-Λ_k w²)` for `0 < w` and `0` for
`w ≤ 0`. -/
@[simp]
theorem cdf_dfBranchMeasure_eq {Ω_Sk Ω_kD : ℝ}
    (hSk : 0 < Ω_Sk) (hkD : 0 < Ω_kD) (w : ℝ) :
    cdf (dfBranchMeasure Ω_Sk Ω_kD) w =
      if w ≤ 0 then 0 else 1 - Real.exp (-dfRayleighRate Ω_Sk Ω_kD * w ^ 2) := by
  have hΛ : 0 < dfRayleighRate Ω_Sk Ω_kD := dfRayleighRate_pos hSk hkD
  rw [dfBranchMeasure_def, cdf_rayleighMeasure_eq (inv_pos.mpr hΛ) w]
  split_ifs with hw
  · rfl
  · congr 2
    rw [div_inv_eq_mul]
    ring

/-- **Equation 13 (`\label{11}`)**: Decomposition of the DF branch PDF into single-hop densities
weighted by opposite-hop survival probabilities,
`f_{W_k}(w) = f_{α_{Sk}}(w) Pr{α_{kD} > w} + f_{α_{kD}}(w) Pr{α_{Sk} > w}`. -/
theorem dfBranchPDF_eq_hop_sum {Ω_Sk Ω_kD w : ℝ}
    (hSk : 0 < Ω_Sk) (hkD : 0 < Ω_kD) (hw : 0 < w) :
    dfBranchPDF Ω_Sk Ω_kD w =
      rayleighPDFReal Ω_Sk w * (rayleighMeasure Ω_kD).real (Ioi w) +
        rayleighPDFReal Ω_kD w * (rayleighMeasure Ω_Sk).real (Ioi w) := by
  rw [dfBranchPDF_of_pos hSk hkD hw, rayleighPDFReal_of_pos hSk hw, rayleighPDFReal_of_pos hkD hw,
    measureReal_Ioi_rayleighMeasure hSk hw, measureReal_Ioi_rayleighMeasure hkD hw,
    dfRayleighRate_def]
  have hexp1 :
      Real.exp (-w ^ 2 / Ω_Sk) * Real.exp (-w ^ 2 / Ω_kD) =
        Real.exp (-(Ω_Sk⁻¹ + Ω_kD⁻¹) * w ^ 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    2 * (Ω_Sk⁻¹ + Ω_kD⁻¹) * w * Real.exp (-(Ω_Sk⁻¹ + Ω_kD⁻¹) * w ^ 2)
        = (2 * w / Ω_Sk + 2 * w / Ω_kD) * Real.exp (-(Ω_Sk⁻¹ + Ω_kD⁻¹) * w ^ 2) := by ring
    _ = 2 * w / Ω_Sk * Real.exp (-w ^ 2 / Ω_Sk) * Real.exp (-w ^ 2 / Ω_kD) +
          2 * w / Ω_kD * Real.exp (-w ^ 2 / Ω_kD) * Real.exp (-w ^ 2 / Ω_Sk) := by
        rw [← hexp1]
        ring

/-- **Probabilistic distribution of `W_k^{DF}` (Equation 14)**: For independent Rayleigh hop
gains `α_{Sk}` and `α_{kD}` with average squared gains `0 < Ω_{Sk}` and `0 < Ω_{kD}`, the DF
selection variable `W_k^{DF} = min {α_{Sk}, α_{kD}}` has law `dfBranchMeasure Ω_{Sk} Ω_{kD}`. -/
theorem hasLaw_dfSelectionVar
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {α_Sk α_kD : Ω → ℝ} {Ω_Sk Ω_kD : ℝ} (hSk : 0 < Ω_Sk) (hkD : 0 < Ω_kD)
    (hindep : IndepFun α_Sk α_kD P)
    (hSk_law : HasLaw α_Sk (rayleighMeasure Ω_Sk) P)
    (hkD_law : HasLaw α_kD (rayleighMeasure Ω_kD) P) :
    HasLaw (fun ω ↦ dfSelectionVar (α_Sk ω) (α_kD ω)) (dfBranchMeasure Ω_Sk Ω_kD) P := by
  have hprob_Sk : IsProbabilityMeasure (rayleighMeasure Ω_Sk) :=
    isProbabilityMeasure_rayleighMeasure hSk
  have hprob_kD : IsProbabilityMeasure (rayleighMeasure Ω_kD) :=
    isProbabilityMeasure_rayleighMeasure hkD
  have hprob_df : IsProbabilityMeasure (dfBranchMeasure Ω_Sk Ω_kD) :=
    isProbabilityMeasure_dfBranchMeasure hSk hkD
  have hmin_meas : Measurable (fun p : ℝ × ℝ ↦ dfSelectionVar p.1 p.2) := by
    simp only [dfSelectionVar_def]
    exact measurable_fst.min measurable_snd
  have hae_pair : AEMeasurable (fun ω ↦ (α_Sk ω, α_kD ω)) P :=
    hSk_law.aemeasurable.prodMk hkD_law.aemeasurable
  have hae_df : AEMeasurable (fun ω ↦ dfSelectionVar (α_Sk ω) (α_kD ω)) P :=
    hmin_meas.comp_aemeasurable hae_pair
  have hprod_law :
      P.map (fun ω ↦ (α_Sk ω, α_kD ω)) =
        (rayleighMeasure Ω_Sk).prod (rayleighMeasure Ω_kD) := by
    rw [indepFun_iff_map_prod_eq_prod_map_map hSk_law.aemeasurable hkD_law.aemeasurable]
      at hindep
    rwa [hSk_law.map_eq, hkD_law.map_eq] at hindep
  have hmap_df :
      P.map (fun ω ↦ dfSelectionVar (α_Sk ω) (α_kD ω)) =
        ((rayleighMeasure Ω_Sk).prod (rayleighMeasure Ω_kD)).map
          (fun p : ℝ × ℝ ↦ dfSelectionVar p.1 p.2) := by
    rw [← hprod_law, AEMeasurable.map_map_of_aemeasurable hmin_meas.aemeasurable hae_pair]
    rfl
  refine ⟨hae_df, ?_⟩
  have hprob_map : IsProbabilityMeasure (P.map (fun ω ↦ dfSelectionVar (α_Sk ω) (α_kD ω))) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hae_df MeasurableSet.univ, preimage_univ,
      measure_univ]⟩
  apply Measure.eq_of_cdf
  ext w
  rw [cdf_eq_real, hmap_df, map_measureReal_apply hmin_meas measurableSet_Iic,
    cdf_dfBranchMeasure_eq hSk hkD w]
  let Q : Measure (ℝ × ℝ) := (rayleighMeasure Ω_Sk).prod (rayleighMeasure Ω_kD)
  have hpre :
      ((fun p : ℝ × ℝ ↦ dfSelectionVar p.1 p.2) ⁻¹' Iic w) =
        (Ioi w ×ˢ Ioi w)ᶜ := by
    ext p
    simp only [dfSelectionVar_def, mem_preimage, mem_Iic, min_le_iff, mem_compl_iff, mem_prod,
      mem_Ioi, not_and_or, not_lt]
  have hcompl :
      Q.real ((Ioi w ×ˢ Ioi w)ᶜ) = 1 - Q.real (Ioi w ×ˢ Ioi w) := by
    rw [measureReal_def, measure_compl (measurableSet_Ioi.prod measurableSet_Ioi)
      (measure_ne_top Q _), measure_univ, ENNReal.toReal_sub_of_le prob_le_one
      ENNReal.one_ne_top, ENNReal.toReal_one, measureReal_def]
  have hrect :
      Q.real (Ioi w ×ˢ Ioi w) =
        (rayleighMeasure Ω_Sk).real (Ioi w) * (rayleighMeasure Ω_kD).real (Ioi w) := by
    simp only [Q, measureReal_def, Measure.prod_prod, ENNReal.toReal_mul]
  rw [hpre, hcompl, hrect]
  split_ifs with hw
  · have hSk_Ioi : (rayleighMeasure Ω_Sk).real (Ioi w) = 1 := by
      have hc : (rayleighMeasure Ω_Sk).real (Iic w) = 0 := by
        rw [← cdf_eq_real, cdf_rayleighMeasure_eq hSk w]
        simp [hw]
      rw [← compl_Iic, measureReal_def, measure_compl measurableSet_Iic
        (measure_ne_top _ _), measure_univ,
        ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one,
        ← measureReal_def, hc, sub_zero]
    have hkD_Ioi : (rayleighMeasure Ω_kD).real (Ioi w) = 1 := by
      have hc : (rayleighMeasure Ω_kD).real (Iic w) = 0 := by
        rw [← cdf_eq_real, cdf_rayleighMeasure_eq hkD w]
        simp [hw]
      rw [← compl_Iic, measureReal_def, measure_compl measurableSet_Iic
        (measure_ne_top _ _), measure_univ,
        ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one,
        ← measureReal_def, hc, sub_zero]
    rw [hSk_Ioi, hkD_Ioi]
    ring
  · push Not at hw
    rw [measureReal_Ioi_rayleighMeasure hSk hw, measureReal_Ioi_rayleighMeasure hkD hw,
      dfRayleighRate_def, ← Real.exp_add]
    congr 2
    ring

/-! ### DF derivative selector, joint PDF, and independence (Equations 15–18) -/

/-- Piecewise time derivative `Ẇ_k` of the DF selection variable `W_k^{DF} = min {α_{Sk}, α_{kD}}`,
equal to `α̇_{Sk}` when `α_{Sk} ≤ α_{kD}` and `α̇_{kD}` when `α_{kD} < α_{Sk}` (Equation 15). -/
def dfDerivSelector (α_Sk α_kD αdot_Sk αdot_kD : ℝ) : ℝ :=
  if α_Sk ≤ α_kD then αdot_Sk else αdot_kD

/-- Unfolding equation for `dfDerivSelector`. -/
theorem dfDerivSelector_def (α_Sk α_kD αdot_Sk αdot_kD : ℝ) :
    dfDerivSelector α_Sk α_kD αdot_Sk αdot_kD = if α_Sk ≤ α_kD then αdot_Sk else αdot_kD := by
  unfold dfDerivSelector
  rfl

/-- Evaluation of `dfDerivSelector` when `α_{Sk} ≤ α_{kD}`. -/
@[simp]
theorem dfDerivSelector_of_le {α_Sk α_kD : ℝ} (h : α_Sk ≤ α_kD) (αdot_Sk αdot_kD : ℝ) :
    dfDerivSelector α_Sk α_kD αdot_Sk αdot_kD = αdot_Sk := by
  unfold dfDerivSelector
  simp [h]

/-- Evaluation of `dfDerivSelector` when `α_{kD} < α_{Sk}`. -/
@[simp]
theorem dfDerivSelector_of_gt {α_Sk α_kD : ℝ} (h : α_kD < α_Sk) (αdot_Sk αdot_kD : ℝ) :
    dfDerivSelector α_Sk α_kD αdot_Sk αdot_kD = αdot_kD := by
  unfold dfDerivSelector
  simp [not_le.mpr h]

/-- **Pathwise derivative justification for Equation 15 (`\label{13}`)**: At any time `t₀` where
`α_{Sk}(t₀) ≠ α_{kD}(t₀)` and both hop gains are differentiable, `t ↦ min {α_{Sk}(t), α_{kD}(t)}`
has derivative `dfDerivSelector (α_{Sk}(t₀)) (α_{kD}(t₀)) α̇_{Sk} α̇_{kD}` at `t₀`. -/
theorem hasDerivAt_dfSelectionVar
    {α_Sk α_kD : ℝ → ℝ} {αdot_Sk αdot_kD t₀ : ℝ}
    (hSk : HasDerivAt α_Sk αdot_Sk t₀) (hkD : HasDerivAt α_kD αdot_kD t₀)
    (hne : α_Sk t₀ ≠ α_kD t₀) :
    HasDerivAt (fun t ↦ dfSelectionVar (α_Sk t) (α_kD t))
      (dfDerivSelector (α_Sk t₀) (α_kD t₀) αdot_Sk αdot_kD) t₀ := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [dfDerivSelector_of_le hlt.le]
    have hev : (fun t ↦ dfSelectionVar (α_Sk t) (α_kD t)) =ᶠ[𝓝 t₀] α_Sk := by
      filter_upwards [Tendsto.eventually_lt hSk.continuousAt hkD.continuousAt hlt] with t ht
      rw [dfSelectionVar_def, min_eq_left ht.le]
    exact hSk.congr_of_eventuallyEq hev
  · rw [dfDerivSelector_of_gt hgt]
    have hev : (fun t ↦ dfSelectionVar (α_Sk t) (α_kD t)) =ᶠ[𝓝 t₀] α_kD := by
      filter_upwards [Tendsto.eventually_lt hkD.continuousAt hSk.continuousAt hgt] with t ht
      rw [dfSelectionVar_def, min_eq_right ht.le]
    exact hkD.congr_of_eventuallyEq hev

/-- Joint probability density function `f_{W_k, Ẇ_k}(w, ẇ)` of the DF selection variable
`W_k^{DF}` and its time derivative `Ẇ_k^{DF}` (Equation 16). -/
def dfJointPDF (Ω_Sk Ω_kD : ℝ) (v_Sk v_kD : NNReal) (p : ℝ × ℝ) : ℝ :=
  gaussianPDFReal 0 v_Sk p.2 * rayleighPDFReal Ω_Sk p.1 *
      (rayleighMeasure Ω_kD).real (Ioi p.1) +
    gaussianPDFReal 0 v_kD p.2 * rayleighPDFReal Ω_kD p.1 *
      (rayleighMeasure Ω_Sk).real (Ioi p.1)

/-- Unfolding equation for `dfJointPDF`. -/
theorem dfJointPDF_def (Ω_Sk Ω_kD : ℝ) (v_Sk v_kD : NNReal) (p : ℝ × ℝ) :
    dfJointPDF Ω_Sk Ω_kD v_Sk v_kD p =
      gaussianPDFReal 0 v_Sk p.2 * rayleighPDFReal Ω_Sk p.1 *
        (rayleighMeasure Ω_kD).real (Ioi p.1) +
      gaussianPDFReal 0 v_kD p.2 * rayleighPDFReal Ω_kD p.1 *
        (rayleighMeasure Ω_Sk).real (Ioi p.1) := by
  unfold dfJointPDF
  rfl

/-- `dfJointPDF` is everywhere nonnegative. -/
theorem dfJointPDF_nonneg (Ω_Sk Ω_kD : ℝ) (v_Sk v_kD : NNReal) (p : ℝ × ℝ) :
    0 ≤ dfJointPDF Ω_Sk Ω_kD v_Sk v_kD p := by
  unfold dfJointPDF
  exact add_nonneg
    (mul_nonneg (mul_nonneg (gaussianPDFReal_nonneg 0 v_Sk p.2)
      (rayleighPDFReal_nonneg Ω_Sk p.1)) measureReal_nonneg)
    (mul_nonneg (mul_nonneg (gaussianPDFReal_nonneg 0 v_kD p.2)
      (rayleighPDFReal_nonneg Ω_kD p.1)) measureReal_nonneg)

/-- Helper showing that `w ↦ (rayleighMeasure Ω).real (Ioi w)` is antitone and hence measurable. -/
private lemma antitone_measureReal_Ioi_rayleighMeasure (Ω : ℝ) :
    Antitone (fun w : ℝ ↦ (rayleighMeasure Ω).real (Ioi w)) := by
  have hfin : IsFiniteMeasure (rayleighMeasure Ω) := by
    rw [rayleighMeasure_def, TauCeti.Probability.weibullMeasure_def]
    refine ⟨lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := ∫ x, rayleighPDFReal Ω x))⟩
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ofReal_integral_eq_lintegral_ofReal (integrable_rayleighPDFReal Ω)
        (ae_of_all _ (rayleighPDFReal_nonneg Ω))]
    refine lintegral_mono fun x ↦ ?_
    rw [TauCeti.Probability.weibullPDF_eq_ofReal, rayleighPDFReal_def]
  intro a b hab
  exact measureReal_mono (Ioi_subset_Ioi hab) (measure_ne_top _ _)

/-- `dfJointPDF` is measurable. -/
@[fun_prop]
theorem measurable_dfJointPDF (Ω_Sk Ω_kD : ℝ) (v_Sk v_kD : NNReal) :
    Measurable (dfJointPDF Ω_Sk Ω_kD v_Sk v_kD) := by
  unfold dfJointPDF
  refine (((measurable_gaussianPDFReal 0 v_Sk).comp measurable_snd).mul
    ((measurable_rayleighPDFReal Ω_Sk).comp measurable_fst) |>.mul
    ((antitone_measureReal_Ioi_rayleighMeasure Ω_kD).measurable.comp measurable_fst)).add ?_
  exact ((measurable_gaussianPDFReal 0 v_kD).comp measurable_snd).mul
    ((measurable_rayleighPDFReal Ω_kD).comp measurable_fst) |>.mul
    ((antitone_measureReal_Ioi_rayleighMeasure Ω_Sk).measurable.comp measurable_fst)

/-- Representation of `rayleighMeasure Ω` as Lebesgue measure weighted by `rayleighPDFReal Ω`. -/
private lemma rayleighMeasure_eq_withDensity (Ω : ℝ) :
    rayleighMeasure Ω =
      volume.withDensity (fun x ↦ ENNReal.ofReal (rayleighPDFReal Ω x)) := by
  rw [rayleighMeasure_def, TauCeti.Probability.weibullMeasure_def]
  congr 1
  ext x
  rw [TauCeti.Probability.weibullPDF_eq_ofReal, rayleighPDFReal_def]

/-- Atomlessness of `rayleighMeasure Ω`. -/
private lemma nullSingletonClass_rayleighMeasure (Ω : ℝ) :
    NullSingletonClass (rayleighMeasure Ω) := by
  rw [rayleighMeasure_def, TauCeti.Probability.weibullMeasure_def]
  infer_instance

/-- Measurability of vertical sections of a Borel set `S : Set (ℝ × ℝ)` under a weighted
Lebesgue measure `volume.withDensity g`. -/
private lemma measurable_withDensity_prodMk_left {g : ℝ → ℝ≥0∞} (hg : Measurable g)
    {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) :
    Measurable (fun x : ℝ ↦ (volume.withDensity g) (Prod.mk x ⁻¹' S)) := by
  have heq :
      (fun x : ℝ ↦ (volume.withDensity g) (Prod.mk x ⁻¹' S)) =
        fun x : ℝ ↦ ∫⁻ y : ℝ, S.indicator (fun p : ℝ × ℝ ↦ g p.2) (x, y) := by
    ext x
    rw [withDensity_apply _ (hS.preimage measurable_prodMk_left),
      ← lintegral_indicator (hS.preimage measurable_prodMk_left)]
    rfl
  rw [heq]
  exact (Measurable.indicator (hg.comp measurable_snd) hS).lintegral_prod_right'

/-- **Probabilistic derivation of Equation 16 (`\label{14}`)**: Let `(α_{Sk}, α_{kD})` be
independent Rayleigh hop gains (`0 < Ω_{Sk}`, `0 < Ω_{kD}`) and `(α̇_{Sk}, α̇_{kD})` be
independent zero-mean Gaussian hop derivatives (`v_{Sk} ≠ 0`, `v_{kD} ≠ 0`), independent of the
channel gains `(α_{Sk}, α_{kD})`. Then the joint pushforward law of `(W_k^{DF}, Ẇ_k^{DF})` has
Lebesgue density `dfJointPDF Ω_{Sk} Ω_{kD} v_{Sk} v_{kD}`. -/
theorem map_dfSelectionVar_deriv_eq_withDensity_dfJointPDF
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {α_Sk α_kD αdot_Sk αdot_kD : Ω → ℝ}
    {Ω_Sk Ω_kD : ℝ} {v_Sk v_kD : NNReal}
    (hSk : 0 < Ω_Sk) (hkD : 0 < Ω_kD) (hv_Sk : v_Sk ≠ 0) (hv_kD : v_kD ≠ 0)
    (hindep_α : IndepFun α_Sk α_kD P)
    (hindep_dot : IndepFun αdot_Sk αdot_kD P)
    (hindep_pair : IndepFun (fun ω ↦ (α_Sk ω, α_kD ω)) (fun ω ↦ (αdot_Sk ω, αdot_kD ω)) P)
    (hSk_law : HasLaw α_Sk (rayleighMeasure Ω_Sk) P)
    (hkD_law : HasLaw α_kD (rayleighMeasure Ω_kD) P)
    (hSk_dot_law : HasLaw αdot_Sk (gaussianReal 0 v_Sk) P)
    (hkD_dot_law : HasLaw αdot_kD (gaussianReal 0 v_kD) P) :
    P.map (fun ω ↦
      (dfSelectionVar (α_Sk ω) (α_kD ω),
        dfDerivSelector (α_Sk ω) (α_kD ω) (αdot_Sk ω) (αdot_kD ω))) =
      (volume : Measure (ℝ × ℝ)).withDensity
        (fun p ↦ ENNReal.ofReal (dfJointPDF Ω_Sk Ω_kD v_Sk v_kD p)) := by
  let μ1 : Measure ℝ := rayleighMeasure Ω_Sk
  let μ2 : Measure ℝ := rayleighMeasure Ω_kD
  let ν1 : Measure ℝ := gaussianReal 0 v_Sk
  let ν2 : Measure ℝ := gaussianReal 0 v_kD
  have hprob_μ1 : IsProbabilityMeasure μ1 := isProbabilityMeasure_rayleighMeasure hSk
  have hprob_μ2 : IsProbabilityMeasure μ2 := isProbabilityMeasure_rayleighMeasure hkD
  have hnull_μ1 : NullSingletonClass μ1 := nullSingletonClass_rayleighMeasure Ω_Sk
  have hnull_μ2 : NullSingletonClass μ2 := nullSingletonClass_rayleighMeasure Ω_kD
  let Q : Measure ((ℝ × ℝ) × (ℝ × ℝ)) := (μ1.prod μ2).prod (ν1.prod ν2)
  let φ : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ := fun q ↦
    (dfSelectionVar q.1.1 q.1.2, dfDerivSelector q.1.1 q.1.2 q.2.1 q.2.2)
  have hφ_meas : Measurable φ := by
    refine Measurable.prodMk ?_ ?_
    · simp only [dfSelectionVar_def]
      exact (measurable_fst.comp measurable_fst).min (measurable_snd.comp measurable_fst)
    · simp only [dfDerivSelector_def]
      exact Measurable.ite
        (measurableSet_le (measurable_fst.comp measurable_fst) (measurable_snd.comp measurable_fst))
        (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd)
  have hae_α : AEMeasurable (fun ω ↦ (α_Sk ω, α_kD ω)) P :=
    hSk_law.aemeasurable.prodMk hkD_law.aemeasurable
  have hae_dot : AEMeasurable (fun ω ↦ (αdot_Sk ω, αdot_kD ω)) P :=
    hSk_dot_law.aemeasurable.prodMk hkD_dot_law.aemeasurable
  have hmap_α : P.map (fun ω ↦ (α_Sk ω, α_kD ω)) = μ1.prod μ2 := by
    rw [indepFun_iff_map_prod_eq_prod_map_map hSk_law.aemeasurable hkD_law.aemeasurable]
      at hindep_α
    rwa [hSk_law.map_eq, hkD_law.map_eq] at hindep_α
  have hmap_dot : P.map (fun ω ↦ (αdot_Sk ω, αdot_kD ω)) = ν1.prod ν2 := by
    rw [indepFun_iff_map_prod_eq_prod_map_map hSk_dot_law.aemeasurable hkD_dot_law.aemeasurable]
      at hindep_dot
    rwa [hSk_dot_law.map_eq, hkD_dot_law.map_eq] at hindep_dot
  have hmap_all :
      P.map (fun ω ↦ ((α_Sk ω, α_kD ω), (αdot_Sk ω, αdot_kD ω))) = Q := by
    rw [indepFun_iff_map_prod_eq_prod_map_map hae_α hae_dot] at hindep_pair
    rwa [hmap_α, hmap_dot] at hindep_pair
  have hpush :
      P.map (fun ω ↦
        (dfSelectionVar (α_Sk ω) (α_kD ω),
          dfDerivSelector (α_Sk ω) (α_kD ω) (αdot_Sk ω) (αdot_kD ω))) =
        Q.map φ := by
    rw [← hmap_all,
      AEMeasurable.map_map_of_aemeasurable hφ_meas.aemeasurable (hae_α.prodMk hae_dot)]
    rfl
  rw [hpush]
  ext S hS
  rw [Measure.map_apply hφ_meas hS, withDensity_apply _ hS]
  let E1 : Set ((ℝ × ℝ) × (ℝ × ℝ)) := {q | q.1.1 ≤ q.1.2}
  let E2 : Set ((ℝ × ℝ) × (ℝ × ℝ)) := {q | q.1.2 < q.1.1}
  have hE1_meas : MeasurableSet E1 :=
    measurableSet_le (measurable_fst.comp measurable_fst) (measurable_snd.comp measurable_fst)
  have hE2_meas : MeasurableSet E2 :=
    measurableSet_lt (measurable_snd.comp measurable_fst) (measurable_fst.comp measurable_fst)
  have hunion : (E1 ∩ φ ⁻¹' S) ∪ (E2 ∩ φ ⁻¹' S) = φ ⁻¹' S := by
    ext q
    simp only [E1, E2, mem_union, mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
    · intro h
      rcases le_or_gt q.1.1 q.1.2 with hle | hgt
      · exact Or.inl ⟨hle, h⟩
      · exact Or.inr ⟨hgt, h⟩
  have hdisj : Disjoint (E1 ∩ φ ⁻¹' S) (E2 ∩ φ ⁻¹' S) := by
    rw [Set.disjoint_left]
    intro q ⟨h1, _⟩ ⟨h2, _⟩
    change q.1.1 ≤ q.1.2 at h1
    change q.1.2 < q.1.1 at h2
    exact not_lt.mpr h1 h2
  rw [← hunion, measure_union hdisj (hE2_meas.inter (hφ_meas hS))]
  have hpart1 :
      Q (E1 ∩ φ ⁻¹' S) =
        ∫⁻ p in S, ENNReal.ofReal
          (gaussianPDFReal 0 v_Sk p.2 * rayleighPDFReal Ω_Sk p.1 * μ2.real (Ioi p.1)) := by
    rw [Measure.prod_apply (hE1_meas.inter (hφ_meas hS))]
    have hsec1 : ∀ a : ℝ × ℝ,
        (ν1.prod ν2) (Prod.mk a ⁻¹' (E1 ∩ φ ⁻¹' S)) =
          {a : ℝ × ℝ | a.1 ≤ a.2}.indicator
            (fun a ↦ ∫⁻ y : ℝ, (Prod.mk a.1 ⁻¹' S).indicator
              (fun y ↦ ENNReal.ofReal (gaussianPDFReal 0 v_Sk y)) y) a := by
      intro a
      by_cases ha : a.1 ≤ a.2
      · rw [Set.indicator_of_mem ha]
        have hpre : Prod.mk a ⁻¹' (E1 ∩ φ ⁻¹' S) = (Prod.mk a.1 ⁻¹' S) ×ˢ univ := by
          ext d
          simp only [E1, φ, dfSelectionVar_def, dfDerivSelector_def, mem_preimage,
            mem_inter_iff, Set.mem_ofPred_eq, ha, min_eq_left, ↓reduceIte, mem_prod, mem_univ,
            and_true, true_and]
        rw [hpre, Measure.prod_prod, measure_univ, mul_one]
        simp only [ν1, gaussianReal_of_var_ne_zero _ hv_Sk,
          withDensity_apply _ (hS.preimage measurable_prodMk_left), gaussianPDF_def,
          lintegral_indicator (hS.preimage measurable_prodMk_left)]
      · rw [Set.indicator_of_notMem ha]
        have hpre : Prod.mk a ⁻¹' (E1 ∩ φ ⁻¹' S) = ∅ := by
          ext d
          simp [E1, ha]
        rw [hpre, measure_empty]
    simp_rw [hsec1]
    have hmeas_inner :
        Measurable (fun a : ℝ × ℝ ↦
          {a : ℝ × ℝ | a.1 ≤ a.2}.indicator
            (fun a ↦ ∫⁻ y : ℝ, (Prod.mk a.1 ⁻¹' S).indicator
              (fun y ↦ ENNReal.ofReal (gaussianPDFReal 0 v_Sk y)) y) a) := by
      refine Measurable.indicator ?_ (measurableSet_le measurable_fst measurable_snd)
      have heq :
          (fun a : ℝ × ℝ ↦ ∫⁻ y : ℝ, (Prod.mk a.1 ⁻¹' S).indicator
            (fun y ↦ ENNReal.ofReal (gaussianPDFReal 0 v_Sk y)) y) =
            fun a : ℝ × ℝ ↦
              (volume.withDensity fun y ↦ ENNReal.ofReal (gaussianPDFReal 0 v_Sk y))
                (Prod.mk a.1 ⁻¹' S) := by
        ext a
        rw [withDensity_apply _ (hS.preimage measurable_prodMk_left),
          lintegral_indicator (hS.preimage measurable_prodMk_left)]
      rw [heq]
      exact (measurable_withDensity_prodMk_left
        (Measurable.ennreal_ofReal (measurable_gaussianPDFReal 0 v_Sk)) hS).comp measurable_fst
    rw [lintegral_prod _ hmeas_inner.aemeasurable]
    have hinner_w1 : ∀ w₁ : ℝ,
        (∫⁻ w₂ : ℝ,
          {a : ℝ × ℝ | a.1 ≤ a.2}.indicator
            (fun a ↦ ∫⁻ y : ℝ, (Prod.mk a.1 ⁻¹' S).indicator
              (fun y ↦ ENNReal.ofReal (gaussianPDFReal 0 v_Sk y)) y) (w₁, w₂) ∂μ2) =
          ENNReal.ofReal (μ2.real (Ioi w₁)) *
            ∫⁻ y : ℝ, (Prod.mk w₁ ⁻¹' S).indicator
              (fun y ↦ ENNReal.ofReal (gaussianPDFReal 0 v_Sk y)) y := by
      intro w₁
      have hind_eq :
          (fun w₂ : ℝ ↦
            {a : ℝ × ℝ | a.1 ≤ a.2}.indicator
              (fun a ↦ ∫⁻ y : ℝ, (Prod.mk a.1 ⁻¹' S).indicator
                (fun y ↦ ENNReal.ofReal (gaussianPDFReal 0 v_Sk y)) y) (w₁, w₂)) =
            (Ici w₁).indicator
              (fun _ ↦ ∫⁻ y : ℝ, (Prod.mk w₁ ⁻¹' S).indicator
                (fun y ↦ ENNReal.ofReal (gaussianPDFReal 0 v_Sk y)) y) := by
        ext w₂
        by_cases hle : w₁ ≤ w₂ <;> simp [hle]
      have hIci : Ici w₁ = Ioi w₁ ∪ {w₁} := by
        ext x; simp [le_iff_lt_or_eq]
      rw [hind_eq, lintegral_indicator measurableSet_Ici, setLIntegral_const, mul_comm]
      congr 1
      rw [hIci, measure_union (Set.disjoint_singleton_right.mpr (by simp))
        (measurableSet_singleton w₁), measure_singleton, add_zero, measureReal_def,
        ENNReal.ofReal_toReal (measure_ne_top μ2 _)]
    simp_rw [hinner_w1]
    rw [show μ1 = volume.withDensity (fun x ↦ ENNReal.ofReal (rayleighPDFReal Ω_Sk x)) from
      rayleighMeasure_eq_withDensity Ω_Sk]
    have hmeas_g : Measurable (fun w₁ : ℝ ↦
        ENNReal.ofReal (μ2.real (Ioi w₁)) *
          ∫⁻ y : ℝ, (Prod.mk w₁ ⁻¹' S).indicator
            (fun y ↦ ENNReal.ofReal (gaussianPDFReal 0 v_Sk y)) y) := by
      refine (Measurable.ennreal_ofReal
        (antitone_measureReal_Ioi_rayleighMeasure Ω_kD).measurable).mul ?_
      have heq :
          (fun w₁ : ℝ ↦ ∫⁻ y : ℝ, (Prod.mk w₁ ⁻¹' S).indicator
            (fun y ↦ ENNReal.ofReal (gaussianPDFReal 0 v_Sk y)) y) =
            fun w₁ : ℝ ↦
              (volume.withDensity fun y ↦ ENNReal.ofReal (gaussianPDFReal 0 v_Sk y))
                (Prod.mk w₁ ⁻¹' S) := by
        ext w₁
        rw [withDensity_apply _ (hS.preimage measurable_prodMk_left),
          lintegral_indicator (hS.preimage measurable_prodMk_left)]
      rw [heq]
      exact measurable_withDensity_prodMk_left
        (Measurable.ennreal_ofReal (measurable_gaussianPDFReal 0 v_Sk)) hS
    rw [lintegral_withDensity_eq_lintegral_mul _
      (Measurable.ennreal_ofReal (measurable_rayleighPDFReal Ω_Sk)) hmeas_g]
    rw [← lintegral_indicator hS, Measure.volume_eq_prod]
    have hmeas_prod_fn :
        Measurable (S.indicator fun p : ℝ × ℝ ↦ ENNReal.ofReal
          (gaussianPDFReal 0 v_Sk p.2 * rayleighPDFReal Ω_Sk p.1 * μ2.real (Ioi p.1))) := by
      refine Measurable.indicator (Measurable.ennreal_ofReal ?_) hS
      exact (((measurable_gaussianPDFReal 0 v_Sk).comp measurable_snd).mul
        ((measurable_rayleighPDFReal Ω_Sk).comp measurable_fst)).mul
        ((antitone_measureReal_Ioi_rayleighMeasure Ω_kD).measurable.comp measurable_fst)
    rw [lintegral_prod _ hmeas_prod_fn.aemeasurable]
    refine lintegral_congr fun w₁ ↦ ?_
    simp only [Pi.mul_apply]
    rw [← mul_assoc, ← lintegral_const_mul _
      ((Measurable.ennreal_ofReal (measurable_gaussianPDFReal 0 v_Sk)).indicator
        (hS.preimage measurable_prodMk_left))]
    refine lintegral_congr fun w₂ ↦ ?_
    by_cases hpS : (w₁, w₂) ∈ S
    · have hw2 : w₂ ∈ Prod.mk w₁ ⁻¹' S := hpS
      rw [Set.indicator_of_mem hpS, Set.indicator_of_mem hw2,
        ← ENNReal.ofReal_mul (rayleighPDFReal_nonneg Ω_Sk w₁),
        ← ENNReal.ofReal_mul (mul_nonneg (rayleighPDFReal_nonneg Ω_Sk w₁) measureReal_nonneg)]
      congr 1
      ring
    · have hw2 : w₂ ∉ Prod.mk w₁ ⁻¹' S := hpS
      rw [Set.indicator_of_notMem hpS, Set.indicator_of_notMem hw2, mul_zero]
  have hpart2 :
      Q (E2 ∩ φ ⁻¹' S) =
        ∫⁻ p in S, ENNReal.ofReal
          (gaussianPDFReal 0 v_kD p.2 * rayleighPDFReal Ω_kD p.1 * μ1.real (Ioi p.1)) := by
    rw [Measure.prod_apply (hE2_meas.inter (hφ_meas hS))]
    have hsec2 : ∀ a : ℝ × ℝ,
        (ν1.prod ν2) (Prod.mk a ⁻¹' (E2 ∩ φ ⁻¹' S)) =
          {a : ℝ × ℝ | a.2 < a.1}.indicator
            (fun a ↦ ∫⁻ y : ℝ, (Prod.mk a.2 ⁻¹' S).indicator
              (fun y ↦ ENNReal.ofReal (gaussianPDFReal 0 v_kD y)) y) a := by
      intro a
      by_cases ha : a.2 < a.1
      · rw [Set.indicator_of_mem ha]
        have hpre : Prod.mk a ⁻¹' (E2 ∩ φ ⁻¹' S) = univ ×ˢ (Prod.mk a.2 ⁻¹' S) := by
          ext d
          simp only [E2, φ, dfSelectionVar_def, dfDerivSelector_def, mem_preimage,
            mem_inter_iff, Set.mem_ofPred_eq, min_eq_right ha.le, not_le.mpr ha, ↓reduceIte,
            mem_prod, mem_univ, true_and]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨ha, h⟩⟩
        rw [hpre, Measure.prod_prod, measure_univ, one_mul]
        simp only [ν2, gaussianReal_of_var_ne_zero _ hv_kD,
          withDensity_apply _ (hS.preimage measurable_prodMk_left), gaussianPDF_def,
          lintegral_indicator (hS.preimage measurable_prodMk_left)]
      · rw [Set.indicator_of_notMem ha]
        have hpre : Prod.mk a ⁻¹' (E2 ∩ φ ⁻¹' S) = ∅ := by
          ext d
          simp [E2, ha]
        rw [hpre, measure_empty]
    simp_rw [hsec2]
    have hmeas_inner2 :
        Measurable (fun a : ℝ × ℝ ↦
          {a : ℝ × ℝ | a.2 < a.1}.indicator
            (fun a ↦ ∫⁻ y : ℝ, (Prod.mk a.2 ⁻¹' S).indicator
              (fun y ↦ ENNReal.ofReal (gaussianPDFReal 0 v_kD y)) y) a) := by
      refine Measurable.indicator ?_ (measurableSet_lt measurable_snd measurable_fst)
      have heq :
          (fun a : ℝ × ℝ ↦ ∫⁻ y : ℝ, (Prod.mk a.2 ⁻¹' S).indicator
            (fun y ↦ ENNReal.ofReal (gaussianPDFReal 0 v_kD y)) y) =
            fun a : ℝ × ℝ ↦
              (volume.withDensity fun y ↦ ENNReal.ofReal (gaussianPDFReal 0 v_kD y))
                (Prod.mk a.2 ⁻¹' S) := by
        ext a
        rw [withDensity_apply _ (hS.preimage measurable_prodMk_left),
          lintegral_indicator (hS.preimage measurable_prodMk_left)]
      rw [heq]
      exact (measurable_withDensity_prodMk_left
        (Measurable.ennreal_ofReal (measurable_gaussianPDFReal 0 v_kD)) hS).comp measurable_snd
    rw [lintegral_prod_symm _ hmeas_inner2.aemeasurable]
    have hinner_w2 : ∀ w₂ : ℝ,
        (∫⁻ w₁ : ℝ,
          {a : ℝ × ℝ | a.2 < a.1}.indicator
            (fun a ↦ ∫⁻ y : ℝ, (Prod.mk a.2 ⁻¹' S).indicator
              (fun y ↦ ENNReal.ofReal (gaussianPDFReal 0 v_kD y)) y) (w₁, w₂) ∂μ1) =
          ENNReal.ofReal (μ1.real (Ioi w₂)) *
            ∫⁻ y : ℝ, (Prod.mk w₂ ⁻¹' S).indicator
              (fun y ↦ ENNReal.ofReal (gaussianPDFReal 0 v_kD y)) y := by
      intro w₂
      have hind_eq :
          (fun w₁ : ℝ ↦
            {a : ℝ × ℝ | a.2 < a.1}.indicator
              (fun a ↦ ∫⁻ y : ℝ, (Prod.mk a.2 ⁻¹' S).indicator
                (fun y ↦ ENNReal.ofReal (gaussianPDFReal 0 v_kD y)) y) (w₁, w₂)) =
            (Ioi w₂).indicator
              (fun _ ↦ ∫⁻ y : ℝ, (Prod.mk w₂ ⁻¹' S).indicator
                (fun y ↦ ENNReal.ofReal (gaussianPDFReal 0 v_kD y)) y) := by
        ext w₁
        by_cases hlt : w₂ < w₁ <;> simp [hlt]
      rw [hind_eq, lintegral_indicator measurableSet_Ioi, setLIntegral_const, mul_comm]
      congr 1
      rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ1 _)]
    simp_rw [hinner_w2]
    rw [show μ2 = volume.withDensity (fun x ↦ ENNReal.ofReal (rayleighPDFReal Ω_kD x)) from
      rayleighMeasure_eq_withDensity Ω_kD]
    have hmeas_g2 : Measurable (fun w₂ : ℝ ↦
        ENNReal.ofReal (μ1.real (Ioi w₂)) *
          ∫⁻ y : ℝ, (Prod.mk w₂ ⁻¹' S).indicator
            (fun y ↦ ENNReal.ofReal (gaussianPDFReal 0 v_kD y)) y) := by
      refine (Measurable.ennreal_ofReal
        (antitone_measureReal_Ioi_rayleighMeasure Ω_Sk).measurable).mul ?_
      have heq :
          (fun w₂ : ℝ ↦ ∫⁻ y : ℝ, (Prod.mk w₂ ⁻¹' S).indicator
            (fun y ↦ ENNReal.ofReal (gaussianPDFReal 0 v_kD y)) y) =
            fun w₂ : ℝ ↦
              (volume.withDensity fun y ↦ ENNReal.ofReal (gaussianPDFReal 0 v_kD y))
                (Prod.mk w₂ ⁻¹' S) := by
        ext w₂
        rw [withDensity_apply _ (hS.preimage measurable_prodMk_left),
          lintegral_indicator (hS.preimage measurable_prodMk_left)]
      rw [heq]
      exact measurable_withDensity_prodMk_left
        (Measurable.ennreal_ofReal (measurable_gaussianPDFReal 0 v_kD)) hS
    rw [lintegral_withDensity_eq_lintegral_mul _
      (Measurable.ennreal_ofReal (measurable_rayleighPDFReal Ω_kD)) hmeas_g2]
    rw [← lintegral_indicator hS, Measure.volume_eq_prod]
    have hmeas_prod_fn2 :
        Measurable (S.indicator fun p : ℝ × ℝ ↦ ENNReal.ofReal
          (gaussianPDFReal 0 v_kD p.2 * rayleighPDFReal Ω_kD p.1 * μ1.real (Ioi p.1))) := by
      refine Measurable.indicator (Measurable.ennreal_ofReal ?_) hS
      exact (((measurable_gaussianPDFReal 0 v_kD).comp measurable_snd).mul
        ((measurable_rayleighPDFReal Ω_kD).comp measurable_fst)).mul
        ((antitone_measureReal_Ioi_rayleighMeasure Ω_Sk).measurable.comp measurable_fst)
    rw [lintegral_prod _ hmeas_prod_fn2.aemeasurable]
    refine lintegral_congr fun w₁ ↦ ?_
    simp only [Pi.mul_apply]
    rw [← mul_assoc, ← lintegral_const_mul _
      ((Measurable.ennreal_ofReal (measurable_gaussianPDFReal 0 v_kD)).indicator
        (hS.preimage measurable_prodMk_left))]
    refine lintegral_congr fun w₂ ↦ ?_
    by_cases hpS : (w₁, w₂) ∈ S
    · have hw2 : w₂ ∈ Prod.mk w₁ ⁻¹' S := hpS
      rw [Set.indicator_of_mem hpS, Set.indicator_of_mem hw2,
        ← ENNReal.ofReal_mul (rayleighPDFReal_nonneg Ω_kD w₁),
        ← ENNReal.ofReal_mul (mul_nonneg (rayleighPDFReal_nonneg Ω_kD w₁) measureReal_nonneg)]
      congr 1
      ring
    · have hw2 : w₂ ∉ Prod.mk w₁ ⁻¹' S := hpS
      rw [Set.indicator_of_notMem hpS, Set.indicator_of_notMem hw2, mul_zero]
  rw [hpart1, hpart2, ← lintegral_add_left]
  · refine setLIntegral_congr_fun hS fun p _ ↦ ?_
    rw [dfJointPDF_def, ENNReal.ofReal_add
      (mul_nonneg (mul_nonneg (gaussianPDFReal_nonneg 0 v_Sk p.2)
        (rayleighPDFReal_nonneg Ω_Sk p.1)) measureReal_nonneg)
      (mul_nonneg (mul_nonneg (gaussianPDFReal_nonneg 0 v_kD p.2)
        (rayleighPDFReal_nonneg Ω_kD p.1)) measureReal_nonneg)]
  · exact Measurable.ennreal_ofReal
      ((((measurable_gaussianPDFReal 0 v_Sk).comp measurable_snd).mul
        ((measurable_rayleighPDFReal Ω_Sk).comp measurable_fst)).mul
        ((antitone_measureReal_Ioi_rayleighMeasure Ω_kD).measurable.comp measurable_fst))

/-- Marginal probability density function `f_{Ẇ_k}(ẇ)` of the DF selection variable's time
derivative `Ẇ_k^{DF}`, given by the Gaussian mixture in Equation 18:
`f_{Ẇ_k}(ẇ) = (Ω_{kD} / (Ω_{Sk} + Ω_{kD})) f_{α̇_{Sk}}(ẇ) +`
`(Ω_{Sk} / (Ω_{Sk} + Ω_{kD})) f_{α̇_{kD}}(ẇ)`. -/
def dfDerivPDF (Ω_Sk Ω_kD : ℝ) (v_Sk v_kD : NNReal) (w_dot : ℝ) : ℝ :=
  (Ω_kD / (Ω_Sk + Ω_kD)) * gaussianPDFReal 0 v_Sk w_dot +
    (Ω_Sk / (Ω_Sk + Ω_kD)) * gaussianPDFReal 0 v_kD w_dot

/-- Unfolding equation for `dfDerivPDF`. -/
theorem dfDerivPDF_def (Ω_Sk Ω_kD : ℝ) (v_Sk v_kD : NNReal) (w_dot : ℝ) :
    dfDerivPDF Ω_Sk Ω_kD v_Sk v_kD w_dot =
      (Ω_kD / (Ω_Sk + Ω_kD)) * gaussianPDFReal 0 v_Sk w_dot +
        (Ω_Sk / (Ω_Sk + Ω_kD)) * gaussianPDFReal 0 v_kD w_dot := by
  unfold dfDerivPDF
  rfl

/-- `dfDerivPDF` is nonnegative whenever `0 ≤ Ω_{Sk}` and `0 ≤ Ω_{kD}`. -/
theorem dfDerivPDF_nonneg {Ω_Sk Ω_kD : ℝ} (hSk : 0 ≤ Ω_Sk) (hkD : 0 ≤ Ω_kD)
    (v_Sk v_kD : NNReal) (w_dot : ℝ) :
    0 ≤ dfDerivPDF Ω_Sk Ω_kD v_Sk v_kD w_dot := by
  unfold dfDerivPDF
  have h1 : 0 ≤ Ω_kD / (Ω_Sk + Ω_kD) := div_nonneg hkD (add_nonneg hSk hkD)
  have h2 : 0 ≤ Ω_Sk / (Ω_Sk + Ω_kD) := div_nonneg hSk (add_nonneg hSk hkD)
  exact add_nonneg
    (mul_nonneg h1 (gaussianPDFReal_nonneg 0 v_Sk w_dot))
    (mul_nonneg h2 (gaussianPDFReal_nonneg 0 v_kD w_dot))

/-- `dfDerivPDF` is measurable. -/
@[fun_prop]
theorem measurable_dfDerivPDF (Ω_Sk Ω_kD : ℝ) (v_Sk v_kD : NNReal) :
    Measurable (dfDerivPDF Ω_Sk Ω_kD v_Sk v_kD) := by
  unfold dfDerivPDF
  exact ((measurable_gaussianPDFReal 0 v_Sk).const_mul _).add
    ((measurable_gaussianPDFReal 0 v_kD).const_mul _)

/-- `dfDerivPDF` is Lebesgue integrable. -/
theorem integrable_dfDerivPDF (Ω_Sk Ω_kD : ℝ) (v_Sk v_kD : NNReal) :
    Integrable (dfDerivPDF Ω_Sk Ω_kD v_Sk v_kD) := by
  unfold dfDerivPDF
  exact ((integrable_gaussianPDFReal 0 v_Sk).const_mul _).add
    ((integrable_gaussianPDFReal 0 v_kD).const_mul _)

/-- **Equation 17 (`\label{15}`)**: In Rayleigh fading (`0 < Ω_{Sk}`, `0 < Ω_{kD}`), the DF
joint density factors as the product of the marginal densities of `W_k^{DF}` and `Ẇ_k^{DF}`:
`f_{W_k, Ẇ_k}(w, ẇ) = f_{W_k}(w) f_{Ẇ_k}(ẇ)`. -/
theorem dfJointPDF_eq_mul {Ω_Sk Ω_kD : ℝ} (hSk : 0 < Ω_Sk) (hkD : 0 < Ω_kD)
    (v_Sk v_kD : NNReal) (p : ℝ × ℝ) :
    dfJointPDF Ω_Sk Ω_kD v_Sk v_kD p =
      dfBranchPDF Ω_Sk Ω_kD p.1 * dfDerivPDF Ω_Sk Ω_kD v_Sk v_kD p.2 := by
  rcases le_or_gt p.1 0 with hp | hp
  · simp [dfJointPDF_def, hp]
  · have hsum_ne : Ω_Sk + Ω_kD ≠ 0 := (add_pos hSk hkD).ne'
    rw [dfJointPDF_def, dfBranchPDF_of_pos hSk hkD hp, dfDerivPDF_def,
      rayleighPDFReal_of_pos hSk hp, rayleighPDFReal_of_pos hkD hp,
      measureReal_Ioi_rayleighMeasure hSk hp, measureReal_Ioi_rayleighMeasure hkD hp,
      dfRayleighRate_def]
    have hexp1 :
        Real.exp (-p.1 ^ 2 / Ω_Sk) * Real.exp (-p.1 ^ 2 / Ω_kD) =
          Real.exp (-(Ω_Sk⁻¹ + Ω_kD⁻¹) * p.1 ^ 2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hexp2 :
        Real.exp (-p.1 ^ 2 / Ω_kD) * Real.exp (-p.1 ^ 2 / Ω_Sk) =
          Real.exp (-(Ω_Sk⁻¹ + Ω_kD⁻¹) * p.1 ^ 2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have ht1 :
        gaussianPDFReal 0 v_Sk p.2 * (2 * p.1 / Ω_Sk * Real.exp (-p.1 ^ 2 / Ω_Sk)) *
          Real.exp (-p.1 ^ 2 / Ω_kD) =
          gaussianPDFReal 0 v_Sk p.2 * (2 * p.1 / Ω_Sk) *
            Real.exp (-(Ω_Sk⁻¹ + Ω_kD⁻¹) * p.1 ^ 2) := by
      rw [← hexp1]
      ring
    have ht2 :
        gaussianPDFReal 0 v_kD p.2 * (2 * p.1 / Ω_kD * Real.exp (-p.1 ^ 2 / Ω_kD)) *
          Real.exp (-p.1 ^ 2 / Ω_Sk) =
          gaussianPDFReal 0 v_kD p.2 * (2 * p.1 / Ω_kD) *
            Real.exp (-(Ω_Sk⁻¹ + Ω_kD⁻¹) * p.1 ^ 2) := by
      rw [← hexp2]
      ring
    have hcoeff :
        gaussianPDFReal 0 v_Sk p.2 * (2 * p.1 / Ω_Sk) +
          gaussianPDFReal 0 v_kD p.2 * (2 * p.1 / Ω_kD) =
          2 * (Ω_Sk⁻¹ + Ω_kD⁻¹) * p.1 *
            (Ω_kD / (Ω_Sk + Ω_kD) * gaussianPDFReal 0 v_Sk p.2 +
              Ω_Sk / (Ω_Sk + Ω_kD) * gaussianPDFReal 0 v_kD p.2) := by
      field_simp [hSk.ne', hkD.ne', hsum_ne]
      ring
    rw [ht1, ht2, ← add_mul, hcoeff]
    ring

/-- **Marginal law of `Ẇ_k^{DF}` (Equation 18)** and **independence of `W_k^{DF}` and `Ẇ_k^{DF}`
(Equation 17)**: Under independent Rayleigh hop gains (`0 < Ω_{Sk}`, `0 < Ω_{kD}`) and independent
zero-mean Gaussian hop derivatives (`v_{Sk} ≠ 0`, `v_{kD} ≠ 0`), `Ẇ_k^{DF}` has Lebesgue density
`dfDerivPDF Ω_{Sk} Ω_{kD} v_{Sk} v_{kD}` and is independent of `W_k^{DF}`. -/
theorem hasLaw_dfDerivSelector_and_indepFun
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {α_Sk α_kD αdot_Sk αdot_kD : Ω → ℝ}
    {Ω_Sk Ω_kD : ℝ} {v_Sk v_kD : NNReal}
    (hSk : 0 < Ω_Sk) (hkD : 0 < Ω_kD) (hv_Sk : v_Sk ≠ 0) (hv_kD : v_kD ≠ 0)
    (hindep_α : IndepFun α_Sk α_kD P)
    (hindep_dot : IndepFun αdot_Sk αdot_kD P)
    (hindep_pair : IndepFun (fun ω ↦ (α_Sk ω, α_kD ω)) (fun ω ↦ (αdot_Sk ω, αdot_kD ω)) P)
    (hSk_law : HasLaw α_Sk (rayleighMeasure Ω_Sk) P)
    (hkD_law : HasLaw α_kD (rayleighMeasure Ω_kD) P)
    (hSk_dot_law : HasLaw αdot_Sk (gaussianReal 0 v_Sk) P)
    (hkD_dot_law : HasLaw αdot_kD (gaussianReal 0 v_kD) P) :
    HasLaw (fun ω ↦ dfDerivSelector (α_Sk ω) (α_kD ω) (αdot_Sk ω) (αdot_kD ω))
      (volume.withDensity
        (fun w_dot ↦ ENNReal.ofReal (dfDerivPDF Ω_Sk Ω_kD v_Sk v_kD w_dot))) P ∧
    IndepFun (fun ω ↦ dfSelectionVar (α_Sk ω) (α_kD ω))
      (fun ω ↦ dfDerivSelector (α_Sk ω) (α_kD ω) (αdot_Sk ω) (αdot_kD ω)) P := by
  let W : Ω → ℝ := fun ω ↦ dfSelectionVar (α_Sk ω) (α_kD ω)
  let Wdot : Ω → ℝ := fun ω ↦ dfDerivSelector (α_Sk ω) (α_kD ω) (αdot_Sk ω) (αdot_kD ω)
  have hW_law : HasLaw W (dfBranchMeasure Ω_Sk Ω_kD) P :=
    hasLaw_dfSelectionVar hSk hkD hindep_α hSk_law hkD_law
  have hjoint :
      P.map (fun ω ↦ (W ω, Wdot ω)) =
        (volume : Measure (ℝ × ℝ)).withDensity
          (fun p ↦ ENNReal.ofReal (dfJointPDF Ω_Sk Ω_kD v_Sk v_kD p)) :=
    map_dfSelectionVar_deriv_eq_withDensity_dfJointPDF hSk hkD hv_Sk hv_kD
      hindep_α hindep_dot hindep_pair hSk_law hkD_law hSk_dot_law hkD_dot_law
  have hae_pair : AEMeasurable (fun ω ↦ (W ω, Wdot ω)) P := by
    refine hW_law.aemeasurable.prodMk ?_
    have hsel_meas : Measurable (fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦
        dfDerivSelector q.1.1 q.1.2 q.2.1 q.2.2) := by
      simp only [dfDerivSelector_def]
      exact Measurable.ite
        (measurableSet_le (measurable_fst.comp measurable_fst) (measurable_snd.comp measurable_fst))
        (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd)
    exact hsel_meas.comp_aemeasurable
      ((hSk_law.aemeasurable.prodMk hkD_law.aemeasurable).prodMk
        (hSk_dot_law.aemeasurable.prodMk hkD_dot_law.aemeasurable))
  have hae_Wdot : AEMeasurable Wdot P := measurable_snd.comp_aemeasurable hae_pair
  have hprob_df : IsProbabilityMeasure (dfBranchMeasure Ω_Sk Ω_kD) :=
    isProbabilityMeasure_dfBranchMeasure hSk hkD
  have hint_df_one : ∫⁻ x : ℝ, ENNReal.ofReal (dfBranchPDF Ω_Sk Ω_kD x) = 1 := by
    have huniv : (dfBranchMeasure Ω_Sk Ω_kD) univ = 1 := measure_univ
    rw [dfBranchMeasure_def, rayleighMeasure_eq_withDensity, withDensity_apply _ MeasurableSet.univ,
      setLIntegral_univ] at huniv
    simpa only [dfBranchPDF_def] using huniv
  have hWdot_map :
      P.map Wdot =
        volume.withDensity
          (fun w_dot ↦ ENNReal.ofReal (dfDerivPDF Ω_Sk Ω_kD v_Sk v_kD w_dot)) := by
    ext B hB
    have hcomp : Wdot = Prod.snd ∘ fun ω ↦ (W ω, Wdot ω) := rfl
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hae_pair,
      Measure.map_apply measurable_snd hB, hjoint,
      withDensity_apply _ (measurable_snd hB), withDensity_apply _ hB]
    have hpre : (Prod.snd ⁻¹' B : Set (ℝ × ℝ)) = univ ×ˢ B := by
      ext p; simp
    rw [hpre, ← lintegral_indicator (MeasurableSet.univ.prod hB), ← lintegral_indicator hB,
      Measure.volume_eq_prod]
    have hmeas_ind :
        Measurable ((univ ×ˢ B : Set (ℝ × ℝ)).indicator
          (fun p : ℝ × ℝ ↦ ENNReal.ofReal (dfJointPDF Ω_Sk Ω_kD v_Sk v_kD p))) :=
      (Measurable.ennreal_ofReal (measurable_dfJointPDF Ω_Sk Ω_kD v_Sk v_kD)).indicator
        (MeasurableSet.univ.prod hB)
    rw [lintegral_prod_symm _ hmeas_ind.aemeasurable]
    refine lintegral_congr fun y ↦ ?_
    by_cases hy : y ∈ B
    · rw [Set.indicator_of_mem hy]
      have hsec :
          (fun x : ℝ ↦ (univ ×ˢ B : Set (ℝ × ℝ)).indicator
            (fun p : ℝ × ℝ ↦ ENNReal.ofReal (dfJointPDF Ω_Sk Ω_kD v_Sk v_kD p)) (x, y)) =
            fun x : ℝ ↦
              ENNReal.ofReal (dfBranchPDF Ω_Sk Ω_kD x) *
                ENNReal.ofReal (dfDerivPDF Ω_Sk Ω_kD v_Sk v_kD y) := by
        ext x
        have hmem : (x, y) ∈ (univ ×ˢ B : Set (ℝ × ℝ)) := ⟨mem_univ x, hy⟩
        rw [Set.indicator_of_mem hmem, dfJointPDF_eq_mul hSk hkD v_Sk v_kD (x, y),
          ENNReal.ofReal_mul (dfBranchPDF_nonneg Ω_Sk Ω_kD x)]
      rw [hsec,
        lintegral_mul_const _ (Measurable.ennreal_ofReal (measurable_dfBranchPDF Ω_Sk Ω_kD)),
        hint_df_one, one_mul]
    · rw [Set.indicator_of_notMem hy]
      have hsec :
          (fun x : ℝ ↦ (univ ×ˢ B : Set (ℝ × ℝ)).indicator
            (fun p : ℝ × ℝ ↦ ENNReal.ofReal (dfJointPDF Ω_Sk Ω_kD v_Sk v_kD p)) (x, y)) = 0 := by
        ext x
        have hnmem : (x, y) ∉ (univ ×ˢ B : Set (ℝ × ℝ)) := fun h ↦ hy h.2
        rw [Set.indicator_of_notMem hnmem, Pi.zero_apply]
      rw [hsec]
      exact lintegral_zero
  refine ⟨⟨hae_Wdot, hWdot_map⟩, ?_⟩
  rw [indepFun_iff_map_prod_eq_prod_map_map hW_law.aemeasurable hae_Wdot, hjoint, hW_law.map_eq,
    hWdot_map]
  ext S hS
  rw [withDensity_apply _ hS, Measure.prod_apply hS]
  have hW_dens :
      dfBranchMeasure Ω_Sk Ω_kD =
        volume.withDensity (fun x ↦ ENNReal.ofReal (dfBranchPDF Ω_Sk Ω_kD x)) := by
    rw [dfBranchMeasure_def, rayleighMeasure_eq_withDensity]
    rfl
  rw [hW_dens]
  have hmeas_sec :
      Measurable (fun x : ℝ ↦
        (volume.withDensity (fun w_dot ↦ ENNReal.ofReal (dfDerivPDF Ω_Sk Ω_kD v_Sk v_kD w_dot)))
          (Prod.mk x ⁻¹' S)) :=
    measurable_withDensity_prodMk_left
      (Measurable.ennreal_ofReal (measurable_dfDerivPDF Ω_Sk Ω_kD v_Sk v_kD)) hS
  rw [lintegral_withDensity_eq_lintegral_mul _
    (Measurable.ennreal_ofReal (measurable_dfBranchPDF Ω_Sk Ω_kD)) hmeas_sec]
  rw [← lintegral_indicator hS, Measure.volume_eq_prod]
  have hmeas_j :
      Measurable (S.indicator fun p : ℝ × ℝ ↦
        ENNReal.ofReal (dfJointPDF Ω_Sk Ω_kD v_Sk v_kD p)) :=
    (Measurable.ennreal_ofReal (measurable_dfJointPDF Ω_Sk Ω_kD v_Sk v_kD)).indicator hS
  rw [lintegral_prod _ hmeas_j.aemeasurable]
  refine lintegral_congr fun x ↦ ?_
  simp only [Pi.mul_apply, withDensity_apply _ (hS.preimage measurable_prodMk_left)]
  rw [← lintegral_indicator (hS.preimage measurable_prodMk_left),
    ← lintegral_const_mul _
      ((Measurable.ennreal_ofReal (measurable_dfDerivPDF Ω_Sk Ω_kD v_Sk v_kD)).indicator
        (hS.preimage measurable_prodMk_left))]
  refine lintegral_congr fun y ↦ ?_
  by_cases hpS : (x, y) ∈ S
  · have hy : y ∈ Prod.mk x ⁻¹' S := hpS
    rw [Set.indicator_of_mem hpS, Set.indicator_of_mem hy,
      dfJointPDF_eq_mul hSk hkD v_Sk v_kD (x, y),
      ENNReal.ofReal_mul (dfBranchPDF_nonneg Ω_Sk Ω_kD x)]
  · have hy : y ∉ Prod.mk x ⁻¹' S := hpS
    rw [Set.indicator_of_notMem hpS, Set.indicator_of_notMem hy, mul_zero]

/-! ### Half-line Gaussian moment and DF branch average outage rate (Equation 19) -/

/-- Derivative of the half-line antiderivative `-(√v / √(2π)) exp(-x² / (2v))` for `v ≠ 0`. -/
private lemma hasDerivAt_neg_gaussianHalfAntideriv {v : NNReal} (hv : v ≠ 0) (x : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ -(Real.sqrt (v : ℝ) / Real.sqrt (2 * Real.pi)) *
        Real.exp (-t ^ 2 / (2 * (v : ℝ))))
      (x * gaussianPDFReal 0 v x) x := by
  have hc : 0 < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hquad :
      HasDerivAt (fun t : ℝ ↦ -t ^ 2 / (2 * (v : ℝ))) (-(2 * x) / (2 * (v : ℝ))) x := by
    simpa using (((hasDerivAt_pow 2 x).neg).div_const (2 * (v : ℝ)))
  have hG := hquad.exp.const_mul (-(Real.sqrt (v : ℝ) / Real.sqrt (2 * Real.pi)))
  convert hG using 1
  simp only [gaussianPDFReal_def, sub_zero]
  rw [Real.sqrt_mul (by positivity) (v : ℝ)]
  have hsqc : Real.sqrt (v : ℝ) * Real.sqrt (v : ℝ) = (v : ℝ) := Real.mul_self_sqrt hc.le
  have hsc_ne : Real.sqrt (v : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
  have hsp_ne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr Real.two_pi_pos).ne'
  field_simp [hc.ne', hsc_ne, hsp_ne]
  rw [sq, hsqc]

/-- Vanishing at `+∞` of `-(√v / √(2π)) exp(-x² / (2v))` for `v ≠ 0`. -/
private lemma tendsto_neg_gaussianHalfAntideriv {v : NNReal} (hv : v ≠ 0) :
    Tendsto
      (fun t : ℝ ↦ -(Real.sqrt (v : ℝ) / Real.sqrt (2 * Real.pi)) *
        Real.exp (-t ^ 2 / (2 * (v : ℝ))))
      atTop (𝓝 0) := by
  have hc : 0 < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hpow : Tendsto (fun x : ℝ ↦ x ^ 2) atTop atTop := tendsto_pow_atTop (by norm_num)
  have hmul : Tendsto (fun x : ℝ ↦ (2 * (v : ℝ))⁻¹ * x ^ 2) atTop atTop :=
    hpow.const_mul_atTop (by positivity)
  have hneg : Tendsto (fun x : ℝ ↦ -((2 * (v : ℝ))⁻¹ * x ^ 2)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp hmul
  have harg : ∀ x : ℝ, -x ^ 2 / (2 * (v : ℝ)) = -((2 * (v : ℝ))⁻¹ * x ^ 2) := fun x ↦ by ring
  have hexp : Tendsto (fun x : ℝ ↦ Real.exp (-x ^ 2 / (2 * (v : ℝ)))) atTop (𝓝 0) := by
    simp_rw [harg]
    exact Real.tendsto_exp_atBot.comp hneg
  simpa using hexp.const_mul (-(Real.sqrt (v : ℝ) / Real.sqrt (2 * Real.pi)))

/-- Integrability of `ẇ ↦ ẇ f_N(ẇ; 0, v)` on `(0, ∞)` for any nonnegative variance `v : ℝ≥0`. -/
theorem integrableOn_Ioi_mul_gaussianPDFReal (v : NNReal) :
    IntegrableOn (fun w_dot : ℝ ↦ w_dot * gaussianPDFReal 0 v w_dot) (Ioi 0) := by
  by_cases hv : v = 0
  · subst hv
    simp
  · exact integrableOn_Ioi_deriv_of_nonneg'
      (fun x _ ↦ hasDerivAt_neg_gaussianHalfAntideriv hv x)
      (fun x hx ↦ mul_nonneg hx.le (gaussianPDFReal_nonneg 0 v x))
      (tendsto_neg_gaussianHalfAntideriv hv)

/-- Half-line first moment `∫_0^∞ ẇ f_N(ẇ; 0, v) dẇ = √v / √(2π)` of a zero-mean Gaussian
density for any `v : ℝ≥0`. -/
theorem integral_Ioi_mul_gaussianPDFReal (v : NNReal) :
    ∫ w_dot in Ioi (0 : ℝ), w_dot * gaussianPDFReal 0 v w_dot =
      Real.sqrt (v : ℝ) / Real.sqrt (2 * Real.pi) := by
  by_cases hv : v = 0
  · subst hv
    simp
  · rw [integral_Ioi_of_hasDerivAt_of_nonneg'
      (fun x _ ↦ hasDerivAt_neg_gaussianHalfAntideriv hv x)
      (fun x hx ↦ mul_nonneg hx.le (gaussianPDFReal_nonneg 0 v x))
      (tendsto_neg_gaussianHalfAntideriv hv)]
    simp

/-- Integrability of the Rice integrand `ẇ ↦ ẇ f_{W_k, Ẇ_k}(Z, ẇ)` on `(0, ∞)` for the DF
joint density. -/
theorem integrableOn_Ioi_mul_dfJointPDF {Ω_Sk Ω_kD : ℝ} (hSk : 0 < Ω_Sk) (hkD : 0 < Ω_kD)
    (v_Sk v_kD : NNReal) (Z : ℝ) :
    IntegrableOn (fun w_dot : ℝ ↦ w_dot * dfJointPDF Ω_Sk Ω_kD v_Sk v_kD (Z, w_dot)) (Ioi 0) := by
  have hcongr :
      (fun w_dot : ℝ ↦ w_dot * dfJointPDF Ω_Sk Ω_kD v_Sk v_kD (Z, w_dot)) =
        fun w_dot : ℝ ↦
          (dfBranchPDF Ω_Sk Ω_kD Z * (Ω_kD / (Ω_Sk + Ω_kD))) *
            (w_dot * gaussianPDFReal 0 v_Sk w_dot) +
          (dfBranchPDF Ω_Sk Ω_kD Z * (Ω_Sk / (Ω_Sk + Ω_kD))) *
            (w_dot * gaussianPDFReal 0 v_kD w_dot) := by
    ext w_dot
    rw [dfJointPDF_eq_mul hSk hkD v_Sk v_kD (Z, w_dot), dfDerivPDF_def]
    ring
  rw [hcongr]
  exact ((integrableOn_Ioi_mul_gaussianPDFReal v_Sk).const_mul _).add
    ((integrableOn_Ioi_mul_gaussianPDFReal v_kD).const_mul _)

/-- **Equation 19 (`\label{17}`)**: Closed-form Rice level-crossing rate / average outage rate of
a DF dual-hop relay branch with hop average squared gains `0 < Ω_{Sk}`, `0 < Ω_{kD}` and Doppler
rates `(f_{mS}, f_{mk}, f_{mD})`:
`N_k(Z) = ((Ω_{kD} σ_{α̇_{Sk}} + Ω_{Sk} σ_{α̇_{kD}}) / (Ω_{Sk} + Ω_{kD})) ·`
`(f_{W_k}(Z) / √(2π))`. -/
theorem riceLevelCrossingRate_dfJointPDF_doppler
    {Ω_Sk Ω_kD : ℝ} (hSk : 0 < Ω_Sk) (hkD : 0 < Ω_kD) (f_mS f_mk f_mD Z : ℝ) :
    riceLevelCrossingRate
      (dfJointPDF Ω_Sk Ω_kD
        (dopplerDerivVarNNReal Ω_Sk f_mS f_mk)
        (dopplerDerivVarNNReal Ω_kD f_mk f_mD)) Z =
      ((Ω_kD * dopplerDerivStd Ω_Sk f_mS f_mk +
          Ω_Sk * dopplerDerivStd Ω_kD f_mk f_mD) / (Ω_Sk + Ω_kD)) *
        (dfBranchPDF Ω_Sk Ω_kD Z / Real.sqrt (2 * Real.pi)) := by
  let v_Sk := dopplerDerivVarNNReal Ω_Sk f_mS f_mk
  let v_kD := dopplerDerivVarNNReal Ω_kD f_mk f_mD
  rw [riceLevelCrossingRate_def]
  have hcongr :
      (fun w_dot : ℝ ↦ w_dot * dfJointPDF Ω_Sk Ω_kD v_Sk v_kD (Z, w_dot)) =
        fun w_dot : ℝ ↦
          (dfBranchPDF Ω_Sk Ω_kD Z * (Ω_kD / (Ω_Sk + Ω_kD))) *
            (w_dot * gaussianPDFReal 0 v_Sk w_dot) +
          (dfBranchPDF Ω_Sk Ω_kD Z * (Ω_Sk / (Ω_Sk + Ω_kD))) *
            (w_dot * gaussianPDFReal 0 v_kD w_dot) := by
    ext w_dot
    rw [dfJointPDF_eq_mul hSk hkD v_Sk v_kD (Z, w_dot), dfDerivPDF_def]
    ring
  rw [hcongr, integral_add
    ((integrableOn_Ioi_mul_gaussianPDFReal v_Sk).const_mul _)
    ((integrableOn_Ioi_mul_gaussianPDFReal v_kD).const_mul _),
    integral_const_mul, integral_const_mul,
    integral_Ioi_mul_gaussianPDFReal v_Sk, integral_Ioi_mul_gaussianPDFReal v_kD]
  simp only [v_Sk, v_kD, coe_dopplerDerivVarNNReal hSk.le, coe_dopplerDerivVarNNReal hkD.le,
    sqrt_dopplerDerivVar hSk.le, sqrt_dopplerDerivVar hkD.le]
  ring

/-! ### Multi-relay DF system AOR/AOD (Equations 11, 12, 19) and Section IV specialization -/

/-- Family of branch joint densities `f_{W_k, Ẇ_k}` for an `M`-relay DF system. -/
def dfBranchJointPDF {M : ℕ} (Ω_Sk Ω_kD : Fin M → ℝ) (f_mS : ℝ) (f_mk : Fin M → ℝ)
    (f_mD : ℝ) (k : Fin M) (p : ℝ × ℝ) : ℝ :=
  dfJointPDF (Ω_Sk k) (Ω_kD k)
    (dopplerDerivVarNNReal (Ω_Sk k) f_mS (f_mk k))
    (dopplerDerivVarNNReal (Ω_kD k) (f_mk k) f_mD) p

/-- System average outage rate `N(Z)` of an `M`-relay opportunistic DF relaying system
(Equations 11 and 19). -/
def dfSystemOutageRate {M : ℕ} (Ω_Sk Ω_kD : Fin M → ℝ) (f_mS : ℝ) (f_mk : Fin M → ℝ)
    (f_mD Z : ℝ) : ℝ :=
  systemOutageRate (dfBranchJointPDF Ω_Sk Ω_kD f_mS f_mk f_mD)
    (fun k ↦ dfBranchMeasure (Ω_Sk k) (Ω_kD k)) Z

/-- System average outage duration `T(Z)` of an `M`-relay opportunistic DF relaying system
(Equations 12 and 19). -/
def dfSystemOutageDuration {M : ℕ} (Ω_Sk Ω_kD : Fin M → ℝ) (f_mS : ℝ) (f_mk : Fin M → ℝ)
    (f_mD Z : ℝ) : ℝ :=
  systemOutageDuration (dfBranchJointPDF Ω_Sk Ω_kD f_mS f_mk f_mD)
    (fun k ↦ dfBranchMeasure (Ω_Sk k) (Ω_kD k)) Z

/-- Integrability of the `k`-th branch Rice integrand in an `M`-relay DF system. -/
theorem integrableOn_Ioi_mul_dfBranchJointPDF {M : ℕ} {Ω_Sk Ω_kD : Fin M → ℝ}
    (hSk : ∀ k, 0 < Ω_Sk k) (hkD : ∀ k, 0 < Ω_kD k)
    (f_mS : ℝ) (f_mk : Fin M → ℝ) (f_mD : ℝ) (k : Fin M) (Z : ℝ) :
    IntegrableOn
      (fun w_dot : ℝ ↦ w_dot * dfBranchJointPDF Ω_Sk Ω_kD f_mS f_mk f_mD k (Z, w_dot))
      (Ioi 0) :=
  integrableOn_Ioi_mul_dfJointPDF (hSk k) (hkD k) _ _ Z

/-- Closed-form DF branch average outage rate `N_k(Z)` (Equation 19). -/
theorem dfBranchOutageRate_eq {M : ℕ} {Ω_Sk Ω_kD : Fin M → ℝ}
    (hSk : ∀ k, 0 < Ω_Sk k) (hkD : ∀ k, 0 < Ω_kD k)
    (f_mS : ℝ) (f_mk : Fin M → ℝ) (f_mD : ℝ) (k : Fin M) (Z : ℝ) :
    branchOutageRate (dfBranchJointPDF Ω_Sk Ω_kD f_mS f_mk f_mD) k Z =
      ((Ω_kD k * dopplerDerivStd (Ω_Sk k) f_mS (f_mk k) +
          Ω_Sk k * dopplerDerivStd (Ω_kD k) (f_mk k) f_mD) / (Ω_Sk k + Ω_kD k)) *
        (dfBranchPDF (Ω_Sk k) (Ω_kD k) Z / Real.sqrt (2 * Real.pi)) := by
  rw [branchOutageRate_def, ← riceLevelCrossingRate_def]
  exact riceLevelCrossingRate_dfJointPDF_doppler (hSk k) (hkD k) f_mS (f_mk k) f_mD Z

/-- **Closed-form DF system AOR (inserting Equation 19 into Equation 11)**:
`N(Z) = ∑_{k=1}^M (∏_{i ≠ k} (1 - exp(-Λ_i Z²))) · N_k(Z)` for `0 < Z`. -/
theorem dfSystemOutageRate_eq_sum {M : ℕ} {Ω_Sk Ω_kD : Fin M → ℝ}
    (hSk : ∀ k, 0 < Ω_Sk k) (hkD : ∀ k, 0 < Ω_kD k)
    (f_mS : ℝ) (f_mk : Fin M → ℝ) (f_mD : ℝ) {Z : ℝ} (hZ : 0 < Z) :
    dfSystemOutageRate Ω_Sk Ω_kD f_mS f_mk f_mD Z =
      ∑ k : Fin M,
        (∏ i ∈ Finset.univ.erase k,
          (1 - Real.exp (-dfRayleighRate (Ω_Sk i) (Ω_kD i) * Z ^ 2))) *
          (((Ω_kD k * dopplerDerivStd (Ω_Sk k) f_mS (f_mk k) +
              Ω_Sk k * dopplerDerivStd (Ω_kD k) (f_mk k) f_mD) / (Ω_Sk k + Ω_kD k)) *
            (dfBranchPDF (Ω_Sk k) (Ω_kD k) Z / Real.sqrt (2 * Real.pi))) := by
  unfold dfSystemOutageRate
  rw [systemOutageRate_eq_sum _
    (fun k ↦ integrableOn_Ioi_mul_dfBranchJointPDF hSk hkD f_mS f_mk f_mD k Z)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [otherBranchesOutageProb_def, dfBranchOutageRate_eq hSk hkD f_mS f_mk f_mD k Z]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [cdf_dfBranchMeasure_eq (hSk i) (hkD i) Z]
  simp [not_le.mpr hZ]

/-- **Closed-form DF system AOD (inserting Equation 19 into Equation 12)**:
`T(Z) = (∑_{k=1}^M N_k(Z) / (1 - exp(-Λ_k Z²)))⁻¹` for `0 < Z`. -/
theorem dfSystemOutageDuration_eq_inv_sum_div {M : ℕ} {Ω_Sk Ω_kD : Fin M → ℝ}
    (hSk : ∀ k, 0 < Ω_Sk k) (hkD : ∀ k, 0 < Ω_kD k)
    (f_mS : ℝ) (f_mk : Fin M → ℝ) (f_mD : ℝ) {Z : ℝ} (hZ : 0 < Z) :
    dfSystemOutageDuration Ω_Sk Ω_kD f_mS f_mk f_mD Z =
      (∑ k : Fin M,
        (((Ω_kD k * dopplerDerivStd (Ω_Sk k) f_mS (f_mk k) +
            Ω_Sk k * dopplerDerivStd (Ω_kD k) (f_mk k) f_mD) / (Ω_Sk k + Ω_kD k)) *
          (dfBranchPDF (Ω_Sk k) (Ω_kD k) Z / Real.sqrt (2 * Real.pi))) /
          (1 - Real.exp (-dfRayleighRate (Ω_Sk k) (Ω_kD k) * Z ^ 2)))⁻¹ := by
  have hcdf_pos : ∀ k : Fin M,
      0 < cdf (dfBranchMeasure (Ω_Sk k) (Ω_kD k)) Z := by
    intro k
    rw [cdf_dfBranchMeasure_eq (hSk k) (hkD k) Z]
    simp only [not_le.mpr hZ, ↓reduceIte]
    have hneg : -dfRayleighRate (Ω_Sk k) (Ω_kD k) * Z ^ 2 < 0 := by
      have hΛ := dfRayleighRate_pos (hSk k) (hkD k)
      nlinarith [sq_pos_of_pos hZ]
    linarith [Real.exp_lt_one_iff.mpr hneg]
  unfold dfSystemOutageDuration
  rw [systemOutageDuration_eq_inv_sum_div
    (fun k ↦ integrableOn_Ioi_mul_dfBranchJointPDF hSk hkD f_mS f_mk f_mD k Z)
    (fun k ↦ (hcdf_pos k).ne')]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [dfBranchOutageRate_eq hSk hkD f_mS f_mk f_mD k Z,
    cdf_dfBranchMeasure_eq (hSk k) (hkD k) Z]
  simp [not_le.mpr hZ]

/-- Helper simplifying the symmetric fixed-endpoint branch outage rate `N_k(Z)` when
`f_{mS} = f_{mD} = 0`, `f_{mk} = f_{m0} > 0`, and `Ω_{Sk} = Ω_{kD} = Ω > 0`. -/
private lemma dfBranchRate_symm_fixed {Ω f_m0 Z : ℝ}
    (hΩ : 0 < Ω) (hf : 0 < f_m0) (hZ : 0 < Z) :
    ((Ω * dopplerDerivStd Ω 0 f_m0 + Ω * dopplerDerivStd Ω f_m0 0) / (Ω + Ω)) *
      (dfBranchPDF Ω Ω Z / Real.sqrt (2 * Real.pi)) =
      f_m0 * (2 * Real.sqrt (2 * Real.pi) * Z / Real.sqrt Ω * Real.exp (-2 * Z ^ 2 / Ω)) := by
  have hΛ : dfRayleighRate Ω Ω = 2 / Ω := by
    rw [dfRayleighRate_def]; ring
  have hstd1 : dopplerDerivStd Ω 0 f_m0 = Real.pi * Real.sqrt Ω * f_m0 := by
    rw [dopplerDerivStd_def, zero_pow two_ne_zero, zero_add, Real.sqrt_sq hf.le]
  have hstd2 : dopplerDerivStd Ω f_m0 0 = Real.pi * Real.sqrt Ω * f_m0 := by
    rw [dopplerDerivStd_def, zero_pow two_ne_zero, add_zero, Real.sqrt_sq hf.le]
  have h2_nn : (0 : ℝ) ≤ 2 := by norm_num
  have h2_pos : (0 : ℝ) < 2 := by norm_num
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt h2_nn
  have hsqpi : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
    Real.mul_self_sqrt Real.pi_pos.le
  have hsqΩ : Real.sqrt Ω * Real.sqrt Ω = Ω := Real.mul_self_sqrt hΩ.le
  have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr h2_pos).ne'
  have hspi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hsΩ_ne : Real.sqrt Ω ≠ 0 := (Real.sqrt_pos.mpr hΩ).ne'
  have hpi_div : Real.pi / Real.sqrt (2 * Real.pi) = Real.sqrt (2 * Real.pi) / 2 := by
    rw [Real.sqrt_mul h2_nn Real.pi]
    calc
      Real.pi / (Real.sqrt 2 * Real.sqrt Real.pi)
          = (Real.sqrt Real.pi * Real.sqrt Real.pi) / (Real.sqrt 2 * Real.sqrt Real.pi) := by
            rw [hsqpi]
      _ = (Real.sqrt 2 * Real.sqrt Real.pi) / 2 := by
            field_simp [hs2_ne, hspi_ne]
            rw [sq, hsq2]
  have hΩ_div : Real.sqrt Ω / Ω = (Real.sqrt Ω)⁻¹ := by
    calc
      Real.sqrt Ω / Ω = Real.sqrt Ω / (Real.sqrt Ω * Real.sqrt Ω) := by rw [hsqΩ]
      _ = (Real.sqrt Ω)⁻¹ := by field_simp [hsΩ_ne]
  have hcoeff :
      (Real.pi * Real.sqrt Ω * f_m0) * ((2 * (2 / Ω) * Z) / Real.sqrt (2 * Real.pi)) =
        f_m0 * (2 * Real.sqrt (2 * Real.pi) * Z / Real.sqrt Ω) := by
    calc
      (Real.pi * Real.sqrt Ω * f_m0) * ((2 * (2 / Ω) * Z) / Real.sqrt (2 * Real.pi))
          = (Real.pi / Real.sqrt (2 * Real.pi)) * (Real.sqrt Ω / Ω) * (4 * f_m0 * Z) := by
            ring
      _ = (Real.sqrt (2 * Real.pi) / 2) * (Real.sqrt Ω)⁻¹ * (4 * f_m0 * Z) := by
            rw [hpi_div, hΩ_div]
      _ = f_m0 * (2 * Real.sqrt (2 * Real.pi) * Z / Real.sqrt Ω) := by
            ring
  calc
    ((Ω * dopplerDerivStd Ω 0 f_m0 + Ω * dopplerDerivStd Ω f_m0 0) / (Ω + Ω)) *
        (dfBranchPDF Ω Ω Z / Real.sqrt (2 * Real.pi))
        = (Real.pi * Real.sqrt Ω * f_m0) *
            ((2 * (2 / Ω) * Z * Real.exp (-2 * Z ^ 2 / Ω)) / Real.sqrt (2 * Real.pi)) := by
          rw [hstd1, hstd2, dfBranchPDF_of_pos hΩ hΩ hZ, hΛ]
          have harg : -(2 / Ω) * Z ^ 2 = -2 * Z ^ 2 / Ω := by ring
          rw [harg]
          field_simp [hΩ.ne']
    _ = ((Real.pi * Real.sqrt Ω * f_m0) * ((2 * (2 / Ω) * Z) / Real.sqrt (2 * Real.pi))) *
          Real.exp (-2 * Z ^ 2 / Ω) := by ring
    _ = f_m0 * (2 * Real.sqrt (2 * Real.pi) * Z / Real.sqrt Ω) * Real.exp (-2 * Z ^ 2 / Ω) := by
          rw [hcoeff]
    _ = f_m0 * (2 * Real.sqrt (2 * Real.pi) * Z / Real.sqrt Ω * Real.exp (-2 * Z ^ 2 / Ω)) := by
          ring

/-- **Section IV normalized DF AOR for symmetric fixed-endpoint relays**: When source and
destination are fixed (`f_{mS} = f_{mD} = 0`), all `M` relays share Doppler rate `f_{m0} > 0`,
and all hops have equal average squared gain `Ω > 0` (`Ω = 0.5` in Section IV), the normalized
outage rate `N(Z) / f_{m0}` simplifies to
`M (1 - exp(-2 Z² / Ω))^{M - 1} · (2 √(2π) Z / √Ω) exp(-2 Z² / Ω)`, independent of `f_{m0}`. -/
theorem dfSystemOutageRate_symm_fixed_div (M : ℕ) {Ω f_m0 Z : ℝ}
    (hΩ : 0 < Ω) (hf : 0 < f_m0) (hZ : 0 < Z) :
    dfSystemOutageRate (fun _ : Fin M ↦ Ω) (fun _ : Fin M ↦ Ω) 0 (fun _ : Fin M ↦ f_m0) 0 Z /
        f_m0 =
      M * (1 - Real.exp (-2 * Z ^ 2 / Ω)) ^ (M - 1) *
        (2 * Real.sqrt (2 * Real.pi) * Z / Real.sqrt Ω * Real.exp (-2 * Z ^ 2 / Ω)) := by
  rw [dfSystemOutageRate_eq_sum (fun _ ↦ hΩ) (fun _ ↦ hΩ) 0 (fun _ ↦ f_m0) 0 hZ]
  have hΛ : dfRayleighRate Ω Ω = 2 / Ω := by
    rw [dfRayleighRate_def]; ring
  have hprod : ∀ k : Fin M,
      (∏ i ∈ Finset.univ.erase k, (1 - Real.exp (-dfRayleighRate Ω Ω * Z ^ 2))) =
        (1 - Real.exp (-2 * Z ^ 2 / Ω)) ^ (M - 1) := by
    intro k
    have harg : -dfRayleighRate Ω Ω * Z ^ 2 = -2 * Z ^ 2 / Ω := by
      rw [hΛ]; ring
    simp_rw [harg, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ k),
      Finset.card_univ, Fintype.card_fin]
  simp_rw [hprod, dfBranchRate_symm_fixed hΩ hf hZ, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp [hf.ne']

/-- **Section IV normalized DF AOD for symmetric fixed-endpoint relays**: Under the same
symmetric fixed-endpoint parameters (`M ≥ 1`, `0 < Ω`, `0 < f_{m0}`, `0 < Z`), the normalized
average outage duration `T(Z) · f_{m0}` simplifies to
`(1 - exp(-2 Z² / Ω)) / (M · (2 √(2π) Z / √Ω) exp(-2 Z² / Ω))`, independent of `f_{m0}`. -/
theorem dfSystemOutageDuration_symm_fixed_mul (M : ℕ) [NeZero M] {Ω f_m0 Z : ℝ}
    (hΩ : 0 < Ω) (hf : 0 < f_m0) (hZ : 0 < Z) :
    dfSystemOutageDuration (fun _ : Fin M ↦ Ω) (fun _ : Fin M ↦ Ω) 0 (fun _ : Fin M ↦ f_m0) 0 Z *
        f_m0 =
      (1 - Real.exp (-2 * Z ^ 2 / Ω)) /
        (M * (2 * Real.sqrt (2 * Real.pi) * Z / Real.sqrt Ω * Real.exp (-2 * Z ^ 2 / Ω))) := by
  rw [dfSystemOutageDuration_eq_inv_sum_div (fun _ ↦ hΩ) (fun _ ↦ hΩ) 0 (fun _ ↦ f_m0) 0 hZ]
  have hΛ : dfRayleighRate Ω Ω = 2 / Ω := by
    rw [dfRayleighRate_def]; ring
  have harg : -dfRayleighRate Ω Ω * Z ^ 2 = -2 * Z ^ 2 / Ω := by
    rw [hΛ]; ring
  simp_rw [dfBranchRate_symm_fixed hΩ hf hZ, harg, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have hM : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hnum : 1 - Real.exp (-2 * Z ^ 2 / Ω) ≠ 0 := by
    have hneg : -2 * Z ^ 2 / Ω < 0 := div_neg_of_neg_of_pos (by nlinarith [sq_pos_of_pos hZ]) hΩ
    linarith [Real.exp_lt_one_iff.mpr hneg]
  have hden : 2 * Real.sqrt (2 * Real.pi) * Z / Real.sqrt Ω * Real.exp (-2 * Z ^ 2 / Ω) ≠ 0 := by
    positivity
  field_simp [hf.ne', hM, hnum, hden]

end

end Papers.arxiv_1005_0732
