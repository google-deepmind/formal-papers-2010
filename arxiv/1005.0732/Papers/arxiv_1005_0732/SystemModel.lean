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

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Probability.CDF
public import TauCeti.Probability.Distributions.Weibull.Basic

/-!
# System Model for Opportunistic Relaying in Rayleigh Fading

Formalizes Section II of Zoran Hadzi-Velkov and Nikola Zlatanov,
*Outage Rates and Outage Durations of Opportunistic Relaying Systems* (`arXiv:1005.0732v1`).

## Main declarations

- `rayleighMeasure`, `rayleighPDFReal`: Rayleigh fading channel gain distribution with average
  squared gain `Ω = E[α²]`, realized via `TauCeti.Probability.weibullMeasure 2 (Real.sqrt Ω)`.
- `instSNR`, `avgSNR`: instantaneous and average hop SNRs `γ = P_T α² / N_0` and
  `γ̄ = P_T Ω / N_0`.
- `bestRelay`, `maxSelectionVar`: opportunistic relay selection policy (Equation 1) and maximum
  selection variable `W_max` (Section II-C, Equation 7).
- `dfSelectionVar`, `afGainParam`, `afSelectionVar`: decode-and-forward (`min {α_Sk, α_kD}`,
  Equation 2) and fixed-gain amplify-and-forward (`α_Sk α_kD / √(C_k + α_kD²)`, Equation 3)
  selection variables and their exact dual-hop SNR identities.
- `dopplerDerivVar`, `dopplerDerivStd`: time-derivative Gaussian variances and standard
  deviations under 2D isotropic scattering (Equations 4 and 5).
- `dualHopCapacity`, `outageThreshold`, `dualHopCapacity_le_iff`: mutual information `I(t)`
  (Equation 6) and equivalence between capacity outage `I(t) ≤ R` and `W_max ≤ Z` (Equation 8).

## Source correspondence

- `Outage_Rates_Opportunistic_Relaying_Arxiv.tex`, Section II-A (Equation 1 unlabeled;
  Equation 2 `\label{1}`, Equation 3 `\label{2}`), Section II-B (Equations 4–5 `\label{3a}`,
  `\label{3b}`), Section II-C (Equations 6–8 `\label{4}`, `\label{5}`, `\label{6}`).
-/

public section

open MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_1005_0732

noncomputable section

/-! ### Rayleigh fading channel distribution -/

/-- The Rayleigh probability distribution on `ℝ` with average squared channel gain `Ω = E[α²]`,
parameterized as the shape-`2` Weibull measure with scale `√Ω`. -/
def rayleighMeasure (Ω : ℝ) : Measure ℝ :=
  TauCeti.Probability.weibullMeasure 2 (Real.sqrt Ω)

/-- The real-valued Rayleigh probability density function with average squared gain `Ω`. -/
def rayleighPDFReal (Ω w : ℝ) : ℝ :=
  TauCeti.Probability.weibullPDFReal 2 (Real.sqrt Ω) w

/-- Defining equation for `rayleighMeasure`. -/
theorem rayleighMeasure_def (Ω : ℝ) :
    rayleighMeasure Ω = TauCeti.Probability.weibullMeasure 2 (Real.sqrt Ω) := by
  unfold rayleighMeasure
  rfl

/-- Defining equation for `rayleighPDFReal`. -/
theorem rayleighPDFReal_def (Ω w : ℝ) :
    rayleighPDFReal Ω w = TauCeti.Probability.weibullPDFReal 2 (Real.sqrt Ω) w := by
  unfold rayleighPDFReal
  rfl

/-- For `0 < Ω`, `rayleighMeasure Ω` is a probability measure. -/
theorem isProbabilityMeasure_rayleighMeasure {Ω : ℝ} (hΩ : 0 < Ω) :
    IsProbabilityMeasure (rayleighMeasure Ω) :=
  TauCeti.Probability.isProbabilityMeasure_weibullMeasure two_pos (Real.sqrt_pos.mpr hΩ)

/-- Closed-form Rayleigh density `f_α(w) = (2 w / Ω) exp(-w² / Ω)` for `0 < Ω` and `0 < w`. -/
@[simp]
theorem rayleighPDFReal_of_pos {Ω w : ℝ} (hΩ : 0 < Ω) (hw : 0 < w) :
    rayleighPDFReal Ω w = 2 * w / Ω * Real.exp (-w ^ 2 / Ω) := by
  have hsq : 0 < Real.sqrt Ω := Real.sqrt_pos.mpr hΩ
  rw [rayleighPDFReal_def, TauCeti.Probability.weibullPDFReal_of_pos two_pos hsq hw]
  have hpow : (w / Real.sqrt Ω) ^ ((2 : ℝ) - 1) = w / Real.sqrt Ω := by
    norm_num
  rw [hpow, Real.rpow_two, div_pow, Real.sq_sqrt hΩ.le]
  have hmul : 2 / Real.sqrt Ω * (w / Real.sqrt Ω) = 2 * w / Ω := by
    rw [div_mul_div_comm, ← sq, Real.sq_sqrt hΩ.le]
  rw [hmul, neg_div]

/-- The Rayleigh density vanishes for `w ≤ 0`. -/
@[simp]
theorem rayleighPDFReal_of_nonpos {w : ℝ} (hw : w ≤ 0) (Ω : ℝ) :
    rayleighPDFReal Ω w = 0 :=
  TauCeti.Probability.weibullPDFReal_of_nonpos hw 2 (Real.sqrt Ω)

/-- The Rayleigh density is everywhere nonnegative. -/
theorem rayleighPDFReal_nonneg (Ω w : ℝ) : 0 ≤ rayleighPDFReal Ω w :=
  TauCeti.Probability.weibullPDFReal_nonneg 2 (Real.sqrt Ω) w

/-- The Rayleigh density is measurable. -/
@[fun_prop]
theorem measurable_rayleighPDFReal (Ω : ℝ) : Measurable (rayleighPDFReal Ω) :=
  TauCeti.Probability.measurable_weibullPDFReal 2 (Real.sqrt Ω)

/-- The Rayleigh density is Lebesgue integrable. -/
theorem integrable_rayleighPDFReal (Ω : ℝ) : Integrable (rayleighPDFReal Ω) :=
  TauCeti.Probability.integrable_weibullPDFReal 2 (Real.sqrt Ω)

/-- Integrability against `rayleighMeasure Ω` transfers to weighted Lebesgue integrability. -/
theorem integrable_rayleighMeasure_iff (Ω : ℝ) {g : ℝ → ℝ} :
    Integrable g (rayleighMeasure Ω) ↔ Integrable (fun x ↦ rayleighPDFReal Ω x * g x) := by
  rw [rayleighMeasure_def, TauCeti.Probability.integrable_weibullMeasure_iff 2 (Real.sqrt Ω)]
  simp only [rayleighPDFReal_def, smul_eq_mul]

/-- Integration against `rayleighMeasure Ω` transfers to a density-weighted Lebesgue integral. -/
theorem integral_rayleighMeasure_eq (Ω : ℝ) (g : ℝ → ℝ) :
    ∫ x, g x ∂rayleighMeasure Ω = ∫ x, rayleighPDFReal Ω x * g x := by
  rw [rayleighMeasure_def, TauCeti.Probability.integral_weibullMeasure_eq 2 (Real.sqrt Ω) g]
  simp only [rayleighPDFReal_def, smul_eq_mul]

/-- Closed-form Rayleigh cumulative distribution function `F_α(w) = 1 - exp(-w² / Ω)` for `0 < w`
and `0` for `w ≤ 0`. -/
@[simp]
theorem cdf_rayleighMeasure_eq {Ω : ℝ} (hΩ : 0 < Ω) (w : ℝ) :
    cdf (rayleighMeasure Ω) w = if w ≤ 0 then 0 else 1 - Real.exp (-w ^ 2 / Ω) := by
  rw [rayleighMeasure_def,
    TauCeti.Probability.cdf_weibullMeasure_eq two_pos (Real.sqrt_pos.mpr hΩ) w]
  split_ifs with hw
  · rfl
  · congr 2
    rw [Real.rpow_two, div_pow, Real.sq_sqrt hΩ.le, neg_div]

/-- Closed-form upper tail probability `Pr{α > w} = exp(-w² / Ω)` for `0 < Ω` and `0 < w`. -/
theorem measureReal_Ioi_rayleighMeasure {Ω w : ℝ} (hΩ : 0 < Ω) (hw : 0 < w) :
    (rayleighMeasure Ω).real (Ioi w) = Real.exp (-w ^ 2 / Ω) := by
  rw [rayleighMeasure_def,
    TauCeti.Probability.measureReal_Ioi_weibullMeasure two_pos (Real.sqrt_pos.mpr hΩ) hw]
  congr 1
  rw [Real.rpow_two, div_pow, Real.sq_sqrt hΩ.le, neg_div]

/-- Verification of average squared channel gain `E[α²] = Ω` for `0 < Ω`. -/
theorem integral_sq_rayleighMeasure {Ω : ℝ} (hΩ : 0 < Ω) :
    ∫ y, y ^ 2 ∂rayleighMeasure Ω = Ω := by
  rw [rayleighMeasure_def,
    TauCeti.Probability.integral_pow_weibullMeasure two_pos (Real.sqrt_pos.mpr hΩ) 2,
    Real.sq_sqrt hΩ.le]
  norm_num

/-! ### Instantaneous and average SNRs -/

/-- Instantaneous received SNR `γ = P_T α² / N_0` for transmit power `P_T`, noise power `N_0`,
and channel gain `α`. -/
def instSNR (P_T N_0 α : ℝ) : ℝ :=
  P_T * α ^ 2 / N_0

/-- Unfolding equation for `instSNR`. -/
theorem instSNR_def (P_T N_0 α : ℝ) : instSNR P_T N_0 α = P_T * α ^ 2 / N_0 := by
  unfold instSNR
  rfl

/-- Average received SNR `γ̄ = P_T Ω / N_0` for transmit power `P_T`, noise power `N_0`, and
average squared channel gain `Ω`. -/
def avgSNR (P_T N_0 Ω : ℝ) : ℝ :=
  P_T * Ω / N_0

/-- Unfolding equation for `avgSNR`. -/
theorem avgSNR_def (P_T N_0 Ω : ℝ) : avgSNR P_T N_0 Ω = P_T * Ω / N_0 := by
  unfold avgSNR
  rfl

/-- Instantaneous SNR is nonnegative when `0 ≤ P_T` and `0 ≤ N_0`. -/
theorem instSNR_nonneg {P_T N_0 : ℝ} (hP : 0 ≤ P_T) (hN : 0 ≤ N_0) (α : ℝ) :
    0 ≤ instSNR P_T N_0 α := by
  unfold instSNR
  positivity

/-- The expected instantaneous SNR under `rayleighMeasure Ω` equals `avgSNR P_T N_0 Ω`. -/
theorem integral_instSNR_rayleighMeasure {P_T N_0 Ω : ℝ} (hΩ : 0 < Ω) :
    ∫ α, instSNR P_T N_0 α ∂rayleighMeasure Ω = avgSNR P_T N_0 Ω := by
  have hrewrite : (fun α ↦ instSNR P_T N_0 α) = fun α ↦ (P_T / N_0) * α ^ 2 := by
    ext α
    unfold instSNR
    ring
  rw [hrewrite, integral_const_mul, integral_sq_rayleighMeasure hΩ]
  unfold avgSNR
  ring

/-! ### Opportunistic relay selection and maximum selection variable -/

/-- Distributed opportunistic relay selection policy `b = argmax_{1 ≤ k ≤ M} W_k` (Equation 1). -/
def bestRelay {M : ℕ} [NeZero M] (W : Fin M → ℝ) : Fin M :=
  Classical.choose (Finset.exists_max_image Finset.univ W Finset.univ_nonempty)

/-- The selected `bestRelay W` dominates every relay branch `W k`. -/
theorem le_bestRelay {M : ℕ} [NeZero M] (W : Fin M → ℝ) (k : Fin M) :
    W k ≤ W (bestRelay W) :=
  (Classical.choose_spec (Finset.exists_max_image Finset.univ W Finset.univ_nonempty)).2 k
    (Finset.mem_univ k)

/-- Maximum selection variable `W_max = max {W_1, ..., W_M}` across `M` relays (Equation 7). -/
def maxSelectionVar {M : ℕ} [NeZero M] (W : Fin M → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty W

/-- Unfolding equation for `maxSelectionVar`. -/
theorem maxSelectionVar_def {M : ℕ} [NeZero M] (W : Fin M → ℝ) :
    maxSelectionVar W = Finset.univ.sup' Finset.univ_nonempty W := by
  unfold maxSelectionVar
  rfl

/-- Every relay's selection variable is bounded above by `maxSelectionVar W`. -/
theorem le_maxSelectionVar {M : ℕ} [NeZero M] (W : Fin M → ℝ) (k : Fin M) :
    W k ≤ maxSelectionVar W :=
  Finset.le_sup' W (Finset.mem_univ k)

/-- The selected best relay achieves `maxSelectionVar W`. -/
theorem maxSelectionVar_eq_bestRelay {M : ℕ} [NeZero M] (W : Fin M → ℝ) :
    maxSelectionVar W = W (bestRelay W) := by
  have hspec :=
    (Classical.choose_spec (Finset.exists_max_image Finset.univ W Finset.univ_nonempty)).2
  apply le_antisymm
  · exact Finset.sup'_le Finset.univ_nonempty W (fun k _ ↦ hspec k (Finset.mem_univ k))
  · exact le_maxSelectionVar W (bestRelay W)

/-- Characterization of `maxSelectionVar W ≤ Z` as simultaneous bounds across all `M` branches. -/
theorem maxSelectionVar_le_iff {M : ℕ} [NeZero M] (W : Fin M → ℝ) (Z : ℝ) :
    maxSelectionVar W ≤ Z ↔ ∀ k : Fin M, W k ≤ Z := by
  simp only [maxSelectionVar, Finset.sup'_le_iff, Finset.mem_univ, forall_true_left]

/-! ### Decode-and-forward and amplify-and-forward selection variables -/

/-- Decode-and-forward (DF) selection variable `W_k^{DF} = min {α_Sk, α_kD}` (Equation 2). -/
def dfSelectionVar (α_Sk α_kD : ℝ) : ℝ :=
  min α_Sk α_kD

/-- Unfolding lemma for `dfSelectionVar`. -/
theorem dfSelectionVar_def (α_Sk α_kD : ℝ) :
    dfSelectionVar α_Sk α_kD = min α_Sk α_kD := by
  unfold dfSelectionVar
  rfl

/-- `dfSelectionVar` is nonnegative for nonnegative channel gains. -/
theorem dfSelectionVar_nonneg {α_Sk α_kD : ℝ} (h1 : 0 ≤ α_Sk) (h2 : 0 ≤ α_kD) :
    0 ≤ dfSelectionVar α_Sk α_kD :=
  le_min h1 h2

/-- The effective SNR `P_T (W_k^{DF})² / N_0` equals `min {γ_Sk, γ_kD}` (Section II-A-1). -/
theorem instSNR_dfSelectionVar {P_T N_0 α_Sk α_kD : ℝ}
    (hP : 0 ≤ P_T) (hN : 0 ≤ N_0) (h1 : 0 ≤ α_Sk) (h2 : 0 ≤ α_kD) :
    instSNR P_T N_0 (dfSelectionVar α_Sk α_kD) =
      min (instSNR P_T N_0 α_Sk) (instSNR P_T N_0 α_kD) := by
  unfold dfSelectionVar instSNR
  rcases le_total α_Sk α_kD with hle | hle
  · have hsq : α_Sk ^ 2 ≤ α_kD ^ 2 := by nlinarith
    have hsnr : P_T * α_Sk ^ 2 / N_0 ≤ P_T * α_kD ^ 2 / N_0 := by
      gcongr
    rw [min_eq_left hle, min_eq_left hsnr]
  · have hsq : α_kD ^ 2 ≤ α_Sk ^ 2 := by nlinarith
    have hsnr : P_T * α_kD ^ 2 / N_0 ≤ P_T * α_Sk ^ 2 / N_0 := by
      gcongr
    rw [min_eq_right hle, min_eq_right hsnr]

/-- Fixed-gain amplify-and-forward (AF) normalization constant `C_k = Ω_Sk + N_0 / P_T`
(Section II-A-2). -/
def afGainParam (P_T N_0 Ω_Sk : ℝ) : ℝ :=
  Ω_Sk + N_0 / P_T

/-- Unfolding equation for `afGainParam`. -/
theorem afGainParam_def (P_T N_0 Ω_Sk : ℝ) :
    afGainParam P_T N_0 Ω_Sk = Ω_Sk + N_0 / P_T := by
  unfold afGainParam
  rfl

/-- `afGainParam` is strictly positive when `0 < P_T`, `0 < N_0`, and `0 ≤ Ω_Sk`. -/
theorem afGainParam_pos {P_T N_0 Ω_Sk : ℝ} (hP : 0 < P_T) (hN : 0 < N_0) (hΩ : 0 ≤ Ω_Sk) :
    0 < afGainParam P_T N_0 Ω_Sk := by
  unfold afGainParam
  positivity

/-- Fixed-gain amplify-and-forward (AF) selection variable
`W_k^{AF} = α_Sk α_kD / √(C_k + α_kD²)` (Equation 3). -/
def afSelectionVar (C_k α_Sk α_kD : ℝ) : ℝ :=
  α_Sk * α_kD / Real.sqrt (C_k + α_kD ^ 2)

/-- Unfolding lemma for `afSelectionVar`. -/
theorem afSelectionVar_def (C_k α_Sk α_kD : ℝ) :
    afSelectionVar C_k α_Sk α_kD = α_Sk * α_kD / Real.sqrt (C_k + α_kD ^ 2) := by
  unfold afSelectionVar
  rfl

/-- `afSelectionVar` is nonnegative for nonnegative channel gains. -/
theorem afSelectionVar_nonneg {C_k α_Sk α_kD : ℝ} (h1 : 0 ≤ α_Sk) (h2 : 0 ≤ α_kD) :
    0 ≤ afSelectionVar C_k α_Sk α_kD := by
  unfold afSelectionVar
  positivity

/-- The effective dual-hop SNR `P_T (W_k^{AF})² / N_0` equals the relayed end-to-end SNR
`γ_Sk γ_kD / (γ̄_Sk + 1 + γ_kD)` (Section II-A-2). -/
theorem instSNR_afSelectionVar {P_T N_0 Ω_Sk α_Sk α_kD : ℝ}
    (hP : 0 < P_T) (hN : 0 < N_0) (hΩ : 0 ≤ Ω_Sk) :
    instSNR P_T N_0 (afSelectionVar (afGainParam P_T N_0 Ω_Sk) α_Sk α_kD) =
      (instSNR P_T N_0 α_Sk * instSNR P_T N_0 α_kD) /
        (avgSNR P_T N_0 Ω_Sk + 1 + instSNR P_T N_0 α_kD) := by
  have hC : 0 < Ω_Sk + N_0 / P_T + α_kD ^ 2 := by positivity
  have hden : avgSNR P_T N_0 Ω_Sk + 1 + instSNR P_T N_0 α_kD ≠ 0 := by
    unfold avgSNR instSNR
    positivity
  unfold instSNR afSelectionVar afGainParam avgSNR
  rw [div_pow, Real.sq_sqrt hC.le]
  have hP0 : P_T ≠ 0 := hP.ne'
  have hN0 : N_0 ≠ 0 := hN.ne'
  have hC0 : Ω_Sk + N_0 / P_T + α_kD ^ 2 ≠ 0 := hC.ne'
  field_simp [hP0, hN0, hC0, hden]

/-! ### Mobility and time-derivative variances -/

/-- Time-derivative variance `σ_{α̇}² = π² Ω (f₁² + f₂²)` under 2D isotropic scattering
(Equations 4 and 5). -/
def dopplerDerivVar (Ω f_1 f_2 : ℝ) : ℝ :=
  Real.pi ^ 2 * Ω * (f_1 ^ 2 + f_2 ^ 2)

/-- Unfolding equation for `dopplerDerivVar`. -/
theorem dopplerDerivVar_def (Ω f_1 f_2 : ℝ) :
    dopplerDerivVar Ω f_1 f_2 = Real.pi ^ 2 * Ω * (f_1 ^ 2 + f_2 ^ 2) := by
  unfold dopplerDerivVar
  rfl

/-- `dopplerDerivVar` is nonnegative whenever `0 ≤ Ω`. -/
theorem dopplerDerivVar_nonneg {Ω : ℝ} (hΩ : 0 ≤ Ω) (f_1 f_2 : ℝ) :
    0 ≤ dopplerDerivVar Ω f_1 f_2 := by
  unfold dopplerDerivVar
  positivity

/-- Nonnegative-real variance `σ_{α̇}² : ℝ≥0` for `ProbabilityTheory.gaussianReal 0`. -/
def dopplerDerivVarNNReal (Ω f_1 f_2 : ℝ) : NNReal :=
  ⟨max 0 (dopplerDerivVar Ω f_1 f_2), le_max_left 0 _⟩

/-- Coercion of `dopplerDerivVarNNReal` to `ℝ` for `0 ≤ Ω`. -/
@[simp]
theorem coe_dopplerDerivVarNNReal {Ω : ℝ} (hΩ : 0 ≤ Ω) (f_1 f_2 : ℝ) :
    (dopplerDerivVarNNReal Ω f_1 f_2 : ℝ) = dopplerDerivVar Ω f_1 f_2 :=
  max_eq_right (dopplerDerivVar_nonneg hΩ f_1 f_2)

/-- Standard deviation `σ_{α̇} = π √Ω √(f₁² + f₂²)` of the channel-gain time derivative. -/
def dopplerDerivStd (Ω f_1 f_2 : ℝ) : ℝ :=
  Real.pi * Real.sqrt Ω * Real.sqrt (f_1 ^ 2 + f_2 ^ 2)

/-- Unfolding equation for `dopplerDerivStd`. -/
theorem dopplerDerivStd_def (Ω f_1 f_2 : ℝ) :
    dopplerDerivStd Ω f_1 f_2 = Real.pi * Real.sqrt Ω * Real.sqrt (f_1 ^ 2 + f_2 ^ 2) := by
  unfold dopplerDerivStd
  rfl

/-- `dopplerDerivStd` is nonnegative. -/
theorem dopplerDerivStd_nonneg (Ω f_1 f_2 : ℝ) :
    0 ≤ dopplerDerivStd Ω f_1 f_2 := by
  unfold dopplerDerivStd
  positivity

/-- Squaring `dopplerDerivStd` recovers `dopplerDerivVar` when `0 ≤ Ω`. -/
theorem dopplerDerivStd_sq {Ω : ℝ} (hΩ : 0 ≤ Ω) (f_1 f_2 : ℝ) :
    dopplerDerivStd Ω f_1 f_2 ^ 2 = dopplerDerivVar Ω f_1 f_2 := by
  unfold dopplerDerivStd dopplerDerivVar
  have hsum : 0 ≤ f_1 ^ 2 + f_2 ^ 2 := by positivity
  calc
    (Real.pi * Real.sqrt Ω * Real.sqrt (f_1 ^ 2 + f_2 ^ 2)) ^ 2
        = Real.pi ^ 2 * (Real.sqrt Ω) ^ 2 * (Real.sqrt (f_1 ^ 2 + f_2 ^ 2)) ^ 2 := by ring
    _ = Real.pi ^ 2 * Ω * (f_1 ^ 2 + f_2 ^ 2) := by
        rw [Real.sq_sqrt hΩ, Real.sq_sqrt hsum]

/-- `Real.sqrt (dopplerDerivVar Ω f_1 f_2)` equals `dopplerDerivStd Ω f_1 f_2` when `0 ≤ Ω`. -/
theorem sqrt_dopplerDerivVar {Ω : ℝ} (hΩ : 0 ≤ Ω) (f_1 f_2 : ℝ) :
    Real.sqrt (dopplerDerivVar Ω f_1 f_2) = dopplerDerivStd Ω f_1 f_2 := by
  rw [← dopplerDerivStd_sq hΩ f_1 f_2, Real.sqrt_sq (dopplerDerivStd_nonneg Ω f_1 f_2)]

/-! ### Mutual information and capacity outage threshold -/

/-- Dual-hop end-to-end mutual information `I(t) = (1/2) log₂(1 + (P_T / N_0) W_max(t)²)`
(Equation 6). -/
def dualHopCapacity (P_T N_0 w_max : ℝ) : ℝ :=
  (1 / 2) * Real.logb 2 (1 + (P_T / N_0) * w_max ^ 2)

/-- Unfolding equation for `dualHopCapacity`. -/
theorem dualHopCapacity_def (P_T N_0 w_max : ℝ) :
    dualHopCapacity P_T N_0 w_max = (1 / 2) * Real.logb 2 (1 + (P_T / N_0) * w_max ^ 2) := by
  unfold dualHopCapacity
  rfl

/-- Outage threshold `Z = √((2^{2R} - 1) / (P_T / N_0))` corresponding to target spectral
efficiency `R` (Equation 8). -/
def outageThreshold (P_T N_0 R : ℝ) : ℝ :=
  Real.sqrt ((2 ^ (2 * R) - 1) / (P_T / N_0))

/-- Unfolding equation for `outageThreshold`. -/
theorem outageThreshold_def (P_T N_0 R : ℝ) :
    outageThreshold P_T N_0 R = Real.sqrt ((2 ^ (2 * R) - 1) / (P_T / N_0)) := by
  unfold outageThreshold
  rfl

/-- `outageThreshold` is strictly positive for `0 < P_T`, `0 < N_0`, and `0 < R`. -/
theorem outageThreshold_pos {P_T N_0 R : ℝ} (hP : 0 < P_T) (hN : 0 < N_0) (hR : 0 < R) :
    0 < outageThreshold P_T N_0 R := by
  unfold outageThreshold
  apply Real.sqrt_pos.mpr
  have h1 : (1 : ℝ) < (2 : ℝ) ^ (2 * R) :=
    Real.one_lt_rpow one_lt_two (by linarith)
  have hsnr : 0 < P_T / N_0 := div_pos hP hN
  exact div_pos (by linarith) hsnr

/-- Capacity outage `I(t) ≤ R` is equivalent to `W_max(t) ≤ Z` for `0 ≤ w_max` and `0 ≤ R`
(Equation 8). -/
theorem dualHopCapacity_le_iff {P_T N_0 R w_max : ℝ}
    (hP : 0 < P_T) (hN : 0 < N_0) (hR : 0 ≤ R) (hw : 0 ≤ w_max) :
    dualHopCapacity P_T N_0 w_max ≤ R ↔ w_max ≤ outageThreshold P_T N_0 R := by
  have hsnr : 0 < P_T / N_0 := div_pos hP hN
  have harg : 0 < 1 + (P_T / N_0) * w_max ^ 2 := by positivity
  have hnum_nonneg : 0 ≤ (2 : ℝ) ^ (2 * R) - 1 := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * R) :=
      Real.one_le_rpow one_le_two (by linarith)
    linarith
  have hrad_nonneg : 0 ≤ ((2 : ℝ) ^ (2 * R) - 1) / (P_T / N_0) :=
    div_nonneg hnum_nonneg hsnr.le
  unfold dualHopCapacity outageThreshold
  calc
    (1 / 2) * Real.logb 2 (1 + (P_T / N_0) * w_max ^ 2) ≤ R
      ↔ Real.logb 2 (1 + (P_T / N_0) * w_max ^ 2) ≤ 2 * R := by
          constructor <;> intro h <;> linarith
    _ ↔ 1 + (P_T / N_0) * w_max ^ 2 ≤ (2 : ℝ) ^ (2 * R) :=
          Real.logb_le_iff_le_rpow one_lt_two harg
    _ ↔ (P_T / N_0) * w_max ^ 2 ≤ (2 : ℝ) ^ (2 * R) - 1 := by
          constructor <;> intro h <;> linarith
    _ ↔ w_max ^ 2 ≤ ((2 : ℝ) ^ (2 * R) - 1) / (P_T / N_0) := by
          rw [le_div_iff₀ hsnr, mul_comm]
    _ ↔ √(w_max ^ 2) ≤ √(((2 : ℝ) ^ (2 * R) - 1) / (P_T / N_0)) :=
          (Real.sqrt_le_sqrt_iff hrad_nonneg).symm
    _ ↔ w_max ≤ √(((2 : ℝ) ^ (2 * R) - 1) / (P_T / N_0)) := by
          rw [Real.sqrt_sq hw]

end

end Papers.arxiv_1005_0732
