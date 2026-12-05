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

import Papers.arxiv_1003_0520.Analysis
import Papers.arxiv_1003_0520.CodebookExistence
import Papers.arxiv_1003_0520.CodebookSelection
import Papers.arxiv_1003_0520.CodebookTypicality
import Papers.arxiv_1003_0520.ConverseInfo
import Papers.arxiv_1003_0520.Diagonalization
import Papers.arxiv_1003_0520.GaussianTypicality
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Achievability Theorems for Information Embedding Meets Distributed Control

This module proves the operational achievability results of Grover, Wagner, and Sahai
(`arXiv:1003.0520v1`), formalized under standard Lean axioms:

- Linear-plus-Dirty-Paper-Coding (Linear+DPC) achievability at any rate `R < R_DPC(P_lin, P_dpc, α)`
  and total power `P = P_lin + P_dpc` with asymptotic MSE at most `MMSE_DPC(P_lin, P_dpc, α)`.
- Costa capacity achievability: for any `R` satisfying `2^{2R} - 1 ≤ P`, there exists a reliable
  coding sequence at power `P` and rate `R` with asymptotic MSE at most `σ^2`.
- Zero-distortion capacity achievability (**Corollary 2**): for any `0 ≤ R ≤ C(P)`, there exists a
  reliable coding sequence at power `P` and rate `R` with vanishing asymptotic MSE (`mmse = 0`),
  together with `C(P) ≤ (1/2) log₂(1 + P)`.

## Main declarations

- `Papers.«arxiv-1003.0520».dpc_achievability_eps`,
  `Papers.«arxiv-1003.0520».dpc_achievability`: Linear+DPC achievability with finite slack and
  exact asymptotic MSE bound via diagonalization.
- `Papers.«arxiv-1003.0520».mmseENNReal_le_dpcDistortion`,
  `Papers.«arxiv-1003.0520».mmse_le_dpcDistortion`: upper bounds on operational `mmseENNReal` and
  `mmse` by `dpcDistortion`.
- `Papers.«arxiv-1003.0520».costa_capacity_achievability`,
  `Papers.«arxiv-1003.0520».mmseENNReal_le_sq_of_ge_capacity`,
  `Papers.«arxiv-1003.0520».mmseENNReal_ne_top_of_ge_capacity`,
  `Papers.«arxiv-1003.0520».mmse_le_sq_of_ge_capacity`: Costa capacity achievability (`α = P/(P+1)`,
  `P_lin = 0`) and finiteness of `mmseENNReal` up to `(1/2) log₂(1 + P)`.
- `Papers.«arxiv-1003.0520».zeroDistortionCapacity_le_awgn`: upper bound `C(P) ≤ (1/2) log₂(1 + P)`.
- `Papers.«arxiv-1003.0520».corollary_2_achievability_of_lt`,
  `Papers.«arxiv-1003.0520».corollary_2_achievability`,
  `Papers.«arxiv-1003.0520».mmseENNReal_eq_zero_of_lt_zeroDistortionCapacity`,
  `Papers.«arxiv-1003.0520».mmse_eq_zero_of_lt_zeroDistortionCapacity`,
  `Papers.«arxiv-1003.0520».mmseENNReal_eq_zero_of_le_zeroDistortionCapacity`,
  `Papers.«arxiv-1003.0520».mmse_eq_zero_of_le_zeroDistortionCapacity`: Corollary 2 achievability of
  zero asymptotic MSE for all `0 ≤ R ≤ C(P)`.

## Source correspondence

In `InfoEmbeddingITTransFeb25.tex` (`arXiv:1003.0520v1`):
- Section 3.2 (Eq. (28), lines 353–368): Linear+DPC strategy, rate `R_DPC`, distortion `MMSE_DPC`,
  and random-coding achievability.
- Section 3.2, Corollary 2 (Eq. (29), lines 370–431) and Section 3.1 (line 337): `C(P)`
  characterization of zero-distortion capacity and comparison with Costa's capacity
  `(1/2) log₂(1 + P)`.
-/

public section

open MeasureTheory ProbabilityTheory Real Filter Set
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace Papers.arxiv_1003_0520

/-! ### Achievability theorems: Linear+DPC, Costa capacity, and Corollary 2 -/

section AchievabilityTheorems

/-- Finite-slack Linear+DPC achievability: for any `0 ≤ R < dpcRate σ P_lin P_dpc α` and
`ε > 0`, there exists a reliable sequence at power `P_lin + P_dpc` and rate `R` with asymptotic
`limsup` MSE at most `ENNReal.ofReal (dpcDistortion σ P_lin P_dpc α + ε)`. -/
theorem dpc_achievability_eps {σ P_lin P_dpc α R ε : ℝ}
    (hσ : 0 < σ) (hPlin : 0 ≤ P_lin) (hPdpc : 0 < P_dpc) (hR0 : 0 ≤ R)
    (hR : R < dpcRate σ P_lin P_dpc α) (hε : 0 < ε) :
    ∃ (enc : ∀ m, Encoder m (messageCountPNat m R))
      (dec : ∀ m, Decoder m (messageCountPNat m R)),
      IsReliableSequence σ (P_lin + P_dpc) R (fun m ↦ messageCountPNat m R) enc dec ∧
      seqLimsupMSEENNReal σ (fun m ↦ messageCountPNat m R) enc dec ≤
        ENNReal.ofReal (dpcDistortion σ P_lin P_dpc α + ε) := by
  obtain ⟨p, hp, hp_lt, hR_p, hD_p⟩ :=
    exists_sub_dpc_power hPdpc hR (by positivity : 0 < ε / 4)
  let ΔP := P_dpc - p
  have hΔP : 0 < ΔP := sub_pos.mpr hp_lt
  have hP_eq : P_lin + p + ΔP = P_lin + P_dpc := by dsimp only [ΔP]; ring
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let c_lin := linScale σ P_lin ^ 2 + 2 * |linScale σ P_lin| + 1
  have hc_lin_pos : 0 < c_lin := by dsimp only [c_lin]; positivity
  have hKD_pos := scaleKDist_pos σ P_lin p α
  have hCD_pos := scaleCDec_pos (σ := σ) (P_lin := P_lin) hp α
  have hCE_pos := scaleCEnc_pos (σ := σ) (P_lin := P_lin) hp α
  let δ_Z := min 1 (min (ΔP / c_lin) (min ((ε / 2) / scaleKDist σ P_lin p α)
    (((dpcRate σ P_lin p α - R) * Real.log 2) / (2 * (scaleCDec σ P_lin p α hp.le + 1)))))
  have hδ_Z : 0 < δ_Z :=
    lt_min zero_lt_one (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have hδZ1 : δ_Z ≤ 1 := min_le_left _ _
  have hδZ_ΔP : c_lin * δ_Z ≤ ΔP := by
    have h1 : δ_Z ≤ ΔP / c_lin := (min_le_right _ _).trans (min_le_left _ _)
    rwa [le_div_iff₀' hc_lin_pos] at h1
  have hδZ_eps : scaleKDist σ P_lin p α * δ_Z ≤ ε / 2 := by
    have h1 : δ_Z ≤ (ε / 2) / scaleKDist σ P_lin p α :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    rwa [le_div_iff₀' hKD_pos] at h1
  have hδZ_rate : (scaleCDec σ P_lin p α hp.le + 1) * δ_Z ≤
      ((dpcRate σ P_lin p α - R) * Real.log 2) / 2 := by
    have h1 : δ_Z ≤ ((dpcRate σ P_lin p α - R) * Real.log 2) /
        (2 * (scaleCDec σ P_lin p α hp.le + 1)) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  let c_Z := scaleCZ σ P_lin p α δ_Z hp.le
  have hcZ_pos : 0 < c_Z := scaleCZ_pos hp.le α hδ_Z
  let δ_enc := min δ_Z ((c_Z / 4) / (3 * scaleCEnc σ P_lin p α hp.le))
  have hδ_enc : 0 < δ_enc := lt_min hδ_Z (by positivity)
  have hδ_le : δ_enc ≤ δ_Z := min_le_left _ _
  have hslack : c_lin * δ_enc ≤ ΔP :=
    (mul_le_mul_of_nonneg_left hδ_le hc_lin_pos.le).trans hδZ_ΔP
  have hδ_enc_rate : 3 * scaleCEnc σ P_lin p α hp.le * δ_enc ≤ c_Z / 4 := by
    have h1 : δ_enc ≤ (c_Z / 4) / (3 * scaleCEnc σ P_lin p α hp.le) := min_le_right _ _
    rwa [le_div_iff₀' (by positivity)] at h1
  let c_tail := min (δ_enc ^ 2 / (4 * p * (p + δ_enc))) (δ_enc ^ 2 / (2 * p * (σ ^ 2 + 1)))
  have hc_tail_pos : 0 < c_tail := lt_min (by positivity) (by positivity)
  let m₀ : ℕ := max 1 ⌈8 / c_tail⌉₊
  have hm₀_pos : 1 ≤ m₀ := le_max_left _ _
  have hm_tail_of_ge : ∀ {m : ℕ}, m₀ ≤ m →
      4 * Real.exp (-(m : ℝ) * c_tail) ≤ 1 / 2 := by
    intro m hm
    have hceil : ⌈8 / c_tail⌉₊ ≤ m := (le_max_right _ _).trans hm
    have h8 : 8 ≤ (m : ℝ) * c_tail := by
      have h1 : 8 / c_tail ≤ (m : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hceil)
      rwa [div_le_iff₀ hc_tail_pos] at h1
    have hexp_ge : 8 ≤ Real.exp ((m : ℝ) * c_tail) := by
      linarith [Real.add_one_le_exp ((m : ℝ) * c_tail)]
    have hinv : Real.exp (-(m : ℝ) * c_tail) ≤ 1 / 8 := by
      rw [neg_mul, Real.exp_neg]
      have h1 := inv_anti₀ (by norm_num : (0 : ℝ) < 8) hexp_ge
      linarith
    linarith
  let M : ℕ → ℕ+ := fun m ↦ messageCountPNat m R
  have hex_m : ∀ m : ℕ, ∃ (enc_m : Encoder m (M m)) (dec_m : Decoder m (M m)),
      Measurable enc_m ∧ Measurable dec_m ∧
      (∀ i : Fin (M m),
        msgAvgPowerENNReal m σ enc_m i ≤ ENNReal.ofReal ((m : ℝ) * (P_lin + P_dpc))) ∧
      (m₀ ≤ m →
        ∃ (c_exp C_mse : ℝ), 0 < c_exp ∧ 0 ≤ C_mse ∧
          ∀ m' : ℕ, m₀ ≤ m' →
            ∃ (enc' : Encoder m' (M m')) (dec' : Decoder m' (M m')),
              Measurable enc' ∧ Measurable dec' ∧
              (∀ i : Fin (M m'),
                msgAvgPowerENNReal m' σ enc' i ≤ ENNReal.ofReal ((m' : ℝ) * (P_lin + P_dpc))) ∧
              Integrable (fun ω ↦ ‖modifiedHostRV enc' ω - decodedHostRV enc' dec' ω‖ ^ 2)
                (experimentMeasure m' (M m') σ) ∧
              errorProb m' (M m') σ enc' dec' ≤ 201 * Real.exp (-(m' : ℝ) * c_exp) ∧
              blockMSE m' (M m') σ enc' dec' ≤
                dpcDistortion σ P_lin p α + scaleKDist σ P_lin p α * δ_Z +
                  3 * (C_mse + 1) * Real.exp (-(m' : ℝ) * c_exp)) := by
    intro m
    by_cases hm : m₀ ≤ m
    · obtain ⟨hc_exp_pos, hCmse_nn, L, C, henc, hdec, _, hpow, _, _⟩ :=
        exists_good_dpc_codebook (hm₀_pos.trans hm) hσ hPlin hp hR0 hR_p hδ_enc hδ_Z hδ_le
          hδZ1 hslack hδ_enc_rate hδZ_rate (hm_tail_of_ge hm)
      refine ⟨dpcEnc m (M m) L σ P_lin p α δ_enc C,
        dpcDec m (M m) L σ P_lin p α δ_Z hp.le C,
        henc, hdec, fun i ↦ (hpow i).trans_eq (by rw [hP_eq]),
        fun _ ↦ ⟨_, _, hc_exp_pos, hCmse_nn, fun m' hm' ↦ ?_⟩⟩
      obtain ⟨_, _, L', C', henc', hdec', hint', hpow', herr', hmse'⟩ :=
        exists_good_dpc_codebook (hm₀_pos.trans hm') hσ hPlin hp hR0 hR_p hδ_enc hδ_Z hδ_le
          hδZ1 hslack hδ_enc_rate hδZ_rate (hm_tail_of_ge hm')
      exact ⟨dpcEnc m' (M m') L' σ P_lin p α δ_enc C',
        dpcDec m' (M m') L' σ P_lin p α δ_Z hp.le C',
        henc', hdec', fun i ↦ (hpow' i).trans_eq (by rw [hP_eq]), hint', herr', hmse'⟩
    · refine ⟨fun p ↦ p.2, fun _ ↦ (⟨0, (M m).2⟩, 0),
        measurable_snd, measurable_const, fun i ↦ ?_, fun h ↦ absurd h hm⟩
      rw [msgAvgPowerENNReal_def]
      simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        ENNReal.ofReal_zero, lintegral_const, zero_mul]
      exact bot_le
  obtain ⟨_, _, _, _, _, hex_m₀⟩ := hex_m m₀
  obtain ⟨c_exp, C_mse, hc_exp_pos, hCmse_nn, hunif⟩ := hex_m₀ le_rfl
  have hex_clean : ∀ m : ℕ, ∃ (enc_m : Encoder m (M m)) (dec_m : Decoder m (M m)),
      Measurable enc_m ∧ Measurable dec_m ∧
      (∀ i : Fin (M m),
        msgAvgPowerENNReal m σ enc_m i ≤ ENNReal.ofReal ((m : ℝ) * (P_lin + P_dpc))) ∧
      (m₀ ≤ m →
        Integrable (fun ω ↦ ‖modifiedHostRV enc_m ω - decodedHostRV enc_m dec_m ω‖ ^ 2)
          (experimentMeasure m (M m) σ) ∧
        errorProb m (M m) σ enc_m dec_m ≤ 201 * Real.exp (-(m : ℝ) * c_exp) ∧
        blockMSE m (M m) σ enc_m dec_m ≤
          dpcDistortion σ P_lin p α + scaleKDist σ P_lin p α * δ_Z +
            3 * (C_mse + 1) * Real.exp (-(m : ℝ) * c_exp)) := by
    intro m
    by_cases hm : m₀ ≤ m
    · obtain ⟨enc', dec', henc', hdec', hpow', hint', herr', hmse'⟩ := hunif m hm
      exact ⟨enc', dec', henc', hdec', hpow', fun _ ↦ ⟨hint', herr', hmse'⟩⟩
    · obtain ⟨enc', dec', henc', hdec', hpow', _⟩ := hex_m m
      exact ⟨enc', dec', henc', hdec', hpow', fun h ↦ absurd h hm⟩
  choose enc dec hmeas_e hmeas_d hpow_ed hbound_ed using hex_clean
  refine ⟨enc, dec, ⟨?_, fun m _ ↦ ⟨hmeas_e m, hmeas_d m⟩, fun m _ i ↦ hpow_ed m i, ?_⟩, ?_⟩
  · have hbdd_cob : IsCoboundedUnder (· ≥ ·) atTop
        (fun m : ℕ ↦ (m : ℝ)⁻¹ * Real.logb 2 (M m)) := by
      refine ⟨R + 1, fun a ha ↦ ?_⟩
      rw [Filter.eventually_map] at ha
      obtain ⟨m, hm⟩ := ha.exists
      rcases eq_or_ne m 0 with rfl | hm0
      · simp only [Nat.cast_zero, inv_zero, zero_mul] at hm; linarith
      · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
        have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
        have hceil : (messageCount m R : ℝ) ≤ (2 : ℝ) ^ ((m : ℝ) * R + 1) := by
          have h1 := messageCount_le_rpow_add_one m R
          have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ ((m : ℝ) * R) :=
            Real.one_le_rpow one_le_two (mul_nonneg hm_pos.le hR0)
          calc (messageCount m R : ℝ)
              ≤ (2 : ℝ) ^ ((m : ℝ) * R) + 1 := h1
            _ ≤ (2 : ℝ) ^ ((m : ℝ) * R) + (2 : ℝ) ^ ((m : ℝ) * R) := by linarith
            _ = (2 : ℝ) ^ ((m : ℝ) * R) * (2 : ℝ) ^ (1 : ℝ) := by ring
            _ = (2 : ℝ) ^ ((m : ℝ) * R + 1) := (Real.rpow_add zero_lt_two ((m : ℝ) * R) 1).symm
        have hlog : Real.logb 2 (M m) ≤ (m : ℝ) * R + 1 := by
          have hle := Real.logb_le_logb_of_le one_lt_two (Nat.cast_pos.mpr (M m).2) hceil
          rwa [Real.logb_rpow zero_lt_two one_lt_two.ne'] at hle
        have hrate_le : (m : ℝ)⁻¹ * Real.logb 2 (M m) ≤ R + 1 := by
          calc (m : ℝ)⁻¹ * Real.logb 2 (M m)
              ≤ (m : ℝ)⁻¹ * ((m : ℝ) * R + 1) := mul_le_mul_of_nonneg_left hlog (by positivity)
            _ = R + (m : ℝ)⁻¹ := by field_simp [hm_pos.ne']
            _ ≤ R + 1 := by linarith [inv_le_one_of_one_le₀ (Nat.one_le_cast (α := ℝ).mpr hm1)]
        exact hm.trans hrate_le
    refine le_liminf_of_le hbdd_cob ?_
    filter_upwards [eventually_ge_atTop 1] with m hm1
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
    have hlog := Real.logb_le_logb_of_le one_lt_two (Real.rpow_pos_of_pos zero_lt_two _)
      (rpow_le_messageCount m R)
    rw [Real.logb_rpow zero_lt_two one_lt_two.ne'] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hm_pos.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hm_pos.ne', one_mul] at hmul
  · rw [Metric.tendsto_atTop]
    intro η hη
    let m₁ := max m₀ ⌈(202 / η) / c_exp⌉₊
    refine ⟨m₁, fun m hm ↦ ?_⟩
    have hm_ge : m₀ ≤ m := (le_max_left _ _).trans hm
    have hceil : ⌈(202 / η) / c_exp⌉₊ ≤ m := (le_max_right _ _).trans hm
    have hmc : 202 / η ≤ (m : ℝ) * c_exp := by
      have h1 : (202 / η) / c_exp ≤ (m : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hceil)
      rwa [div_le_iff₀ hc_exp_pos] at h1
    have hexp_ge : 202 / η ≤ Real.exp ((m : ℝ) * c_exp) := by
      linarith [Real.add_one_le_exp ((m : ℝ) * c_exp)]
    have hexp_le : Real.exp (-(m : ℝ) * c_exp) ≤ η / 202 := by
      rw [neg_mul, Real.exp_neg]
      have hinv := inv_anti₀ (by positivity) hexp_ge
      rwa [inv_div] at hinv
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (errorProb_nonneg m (M m) σ (enc m) (dec m))]
    calc errorProb m (M m) σ (enc m) (dec m)
        ≤ 201 * Real.exp (-(m : ℝ) * c_exp) := (hbound_ed m hm_ge).2.1
      _ ≤ 201 * (η / 202) := mul_le_mul_of_nonneg_left hexp_le (by norm_num)
      _ < η := by linarith
  · rw [seqLimsupMSEENNReal_def]
    refine limsup_le_of_le (by isBoundedDefault) ?_
    let B_mse := 3 * (C_mse + 1)
    have hBmse_pos : 0 < B_mse := by dsimp only [B_mse]; positivity
    let m₂ := max m₀ ⌈(4 * B_mse / ε) / c_exp⌉₊
    filter_upwards [eventually_ge_atTop m₂] with m hm
    have hm_ge : m₀ ≤ m := (le_max_left _ _).trans hm
    have hm1 : 1 ≤ m := hm₀_pos.trans hm_ge
    have hceil : ⌈(4 * B_mse / ε) / c_exp⌉₊ ≤ m := (le_max_right _ _).trans hm
    have hmc : 4 * B_mse / ε ≤ (m : ℝ) * c_exp := by
      have h1 : (4 * B_mse / ε) / c_exp ≤ (m : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hceil)
      rwa [div_le_iff₀ hc_exp_pos] at h1
    have hexp_ge : 4 * B_mse / ε ≤ Real.exp ((m : ℝ) * c_exp) := by
      linarith [Real.add_one_le_exp ((m : ℝ) * c_exp)]
    have hexp_le : Real.exp (-(m : ℝ) * c_exp) ≤ ε / (4 * B_mse) := by
      rw [neg_mul, Real.exp_neg]
      have hinv := inv_anti₀ (by positivity) hexp_ge
      rwa [inv_div] at hinv
    have hbmse_real : blockMSE m (M m) σ (enc m) (dec m) ≤
        dpcDistortion σ P_lin P_dpc α + ε := by
      have h1 := (hbound_ed m hm_ge).2.2
      have h2 : B_mse * Real.exp (-(m : ℝ) * c_exp) ≤ ε / 4 := by
        calc B_mse * Real.exp (-(m : ℝ) * c_exp)
            ≤ B_mse * (ε / (4 * B_mse)) := mul_le_mul_of_nonneg_left hexp_le hBmse_pos.le
          _ = ε / 4 := by field_simp [hBmse_pos.ne']
      dsimp only [B_mse] at h2
      linarith
    rw [blockMSEENNReal_eq_ofReal hm1 (hbound_ed m hm_ge).1]
    exact ENNReal.ofReal_le_ofReal hbmse_real

/-- Exact Linear+DPC achievability: for any `0 ≤ R < dpcRate σ P_lin P_dpc α`, there exists a
reliable coding sequence at power `P_lin + P_dpc` and rate `R` with asymptotic `limsup` MSE at
most `ENNReal.ofReal (dpcDistortion σ P_lin P_dpc α)`. -/
theorem dpc_achievability {σ P_lin P_dpc α R : ℝ}
    (hσ : 0 < σ) (hPlin : 0 ≤ P_lin) (hPdpc : 0 < P_dpc) (hR0 : 0 ≤ R)
    (hR : R < dpcRate σ P_lin P_dpc α) :
    ∃ (enc : ∀ m, Encoder m (messageCountPNat m R))
      (dec : ∀ m, Decoder m (messageCountPNat m R)),
      IsReliableSequence σ (P_lin + P_dpc) R (fun m ↦ messageCountPNat m R) enc dec ∧
      seqLimsupMSEENNReal σ (fun m ↦ messageCountPNat m R) enc dec ≤
        ENNReal.ofReal (dpcDistortion σ P_lin P_dpc α) := by
  let D := dpcDistortion σ P_lin P_dpc α
  have hD_nn : 0 ≤ D := dpcDistortion_nonneg hPdpc.le α
  refine exists_diag_at_fixed_M (C := ENNReal.ofReal D) (fun m ↦ messageCountPNat m R) fun k ↦ ?_
  have hk_pos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
  obtain ⟨enc, dec, hrel, hmse⟩ := dpc_achievability_eps hσ hPlin hPdpc hR0 hR hk_pos
  refine ⟨enc, dec, hrel, hmse.trans ?_⟩
  rw [ENNReal.ofReal_add hD_nn hk_pos.le]

/-- Operational `mmseENNReal` is bounded above by `ENNReal.ofReal (dpcDistortion σ P_lin P_dpc α)`
for any rate `0 ≤ R < dpcRate σ P_lin P_dpc α`. -/
theorem mmseENNReal_le_dpcDistortion {σ P_lin P_dpc α R : ℝ}
    (hσ : 0 < σ) (hPlin : 0 ≤ P_lin) (hPdpc : 0 < P_dpc) (hR0 : 0 ≤ R)
    (hR : R < dpcRate σ P_lin P_dpc α) :
    mmseENNReal σ (P_lin + P_dpc) R ≤ ENNReal.ofReal (dpcDistortion σ P_lin P_dpc α) := by
  obtain ⟨enc, dec, hrel, hlimsup⟩ := dpc_achievability hσ hPlin hPdpc hR0 hR
  exact (mmseENNReal_le_of_reliable hrel).trans hlimsup

/-- Real-valued operational `mmse` is bounded above by `dpcDistortion σ P_lin P_dpc α` for any
rate `0 ≤ R < dpcRate σ P_lin P_dpc α`. -/
theorem mmse_le_dpcDistortion {σ P_lin P_dpc α R : ℝ}
    (hσ : 0 < σ) (hPlin : 0 ≤ P_lin) (hPdpc : 0 < P_dpc) (hR0 : 0 ≤ R)
    (hR : R < dpcRate σ P_lin P_dpc α) :
    mmse σ (P_lin + P_dpc) R ≤ dpcDistortion σ P_lin P_dpc α := by
  have hle := mmseENNReal_le_dpcDistortion hσ hPlin hPdpc hR0 hR
  rw [mmse_def]
  exact ENNReal.toReal_le_of_le_ofReal (dpcDistortion_nonneg hPdpc.le α) hle

/-- Costa capacity achievability: for any `σ > 0`, `P ≥ 0`, and `R ≥ 0` with `2^{2R} - 1 ≤ P`,
there exists a reliable coding sequence at power `P` and rate `R` with asymptotic `limsup` MSE at
most `ENNReal.ofReal (σ ^ 2)`. -/
theorem costa_capacity_achievability {σ P R : ℝ}
    (hσ : 0 < σ) (hP : 0 ≤ P) (hR0 : 0 ≤ R) (hcap : (2 : ℝ) ^ (2 * R) - 1 ≤ P) :
    ∃ (M : ℕ → ℕ+) (enc : ∀ m, Encoder m (M m)) (dec : ∀ m, Decoder m (M m)),
      IsReliableSequence σ P R M enc dec ∧
      seqLimsupMSEENNReal σ M enc dec ≤ ENNReal.ofReal (σ ^ 2) := by
  by_cases hP0 : P = 0
  · subst hP0
    have hrpow : (2 : ℝ) ^ (2 * R) ≤ (2 : ℝ) ^ (0 : ℝ) := by
      rw [Real.rpow_zero]; linarith
    have h2R : 2 * R ≤ 0 := (Real.rpow_le_rpow_left_iff one_lt_two).mp hrpow
    have hR_eq : R = 0 := le_antisymm (by linarith) hR0
    subst hR_eq
    let M₀ : ℕ → ℕ+ := fun _ ↦ 1
    let enc₀ : ∀ m, Encoder m (M₀ m) := fun _ p ↦ p.2
    let dec₀ : ∀ m, Decoder m (M₀ m) := fun _ _ ↦ (0, 0)
    refine ⟨M₀, enc₀, dec₀, ⟨?_, fun _ _ ↦ ⟨measurable_snd, measurable_const⟩, ?_, ?_⟩, ?_⟩
    · simp [M₀]
    · intro m _ j
      simp [enc₀, msgAvgPowerENNReal_def]
    · have herr0 : (fun m : ℕ ↦ errorProb m (M₀ m) σ (enc₀ m) (dec₀ m)) = fun _ ↦ 0 := by
        ext m; exact errorProb_one m σ (enc₀ m) (dec₀ m)
      rw [herr0]; exact tendsto_const_nhds
    · rw [seqLimsupMSEENNReal_def]
      refine limsup_le_of_le (by isBoundedDefault) ?_
      filter_upwards [eventually_ge_atTop 1] with m hm
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
      have hintD : Integrable
          (fun ω ↦ ‖modifiedHostRV (enc₀ m) ω - decodedHostRV (enc₀ m) (dec₀ m) ω‖ ^ 2)
          (experimentMeasure m (M₀ m) σ) := by
        simpa [modifiedHostRV_apply, decodedHostRV_apply, enc₀, dec₀] using
          integrable_norm_sq_hostRV m (M₀ m) σ
      rw [blockMSEENNReal_eq_ofReal hm hintD]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      rw [blockMSE_def]
      have hdiff :
          (∫ ω, ‖modifiedHostRV (enc₀ m) ω - decodedHostRV (enc₀ m) (dec₀ m) ω‖ ^ 2 ∂
            (experimentMeasure m (M₀ m) σ)) = m * σ ^ 2 := by
        simpa [modifiedHostRV_apply, decodedHostRV_apply, enc₀, dec₀] using
          integral_norm_sq_hostRV m (M₀ m) σ
      rw [hdiff]
      field_simp [hm_pos.ne']
  · have hP_pos : 0 < P := lt_of_le_of_ne hP (Ne.symm hP0)
    let C_awgn := (1 / 2) * Real.logb 2 (1 + P)
    have hR_le : R ≤ C_awgn := by
      have h1 : (2 : ℝ) ^ (2 * R) ≤ 1 + P := by linarith
      have hlog := Real.logb_le_logb_of_le one_lt_two (Real.rpow_pos_of_pos zero_lt_two _) h1
      rw [Real.logb_rpow zero_lt_two one_lt_two.ne'] at hlog
      dsimp only [C_awgn]; linarith
    have h_lt : ∀ R' : ℝ, 0 ≤ R' → R' < C_awgn →
        ∃ (M : ℕ → ℕ+) (enc : ∀ m, Encoder m (M m)) (dec : ∀ m, Decoder m (M m)),
          IsReliableSequence σ P R' M enc dec ∧
          seqLimsupMSEENNReal σ M enc dec ≤ ENNReal.ofReal (σ ^ 2) := by
      intro R' hR'0 hR'_lt
      let α := P / (P + 1)
      have hP1 : 0 < P + 1 := by linarith
      have hshv : scaledHostVar σ 0 = σ ^ 2 := by
        rw [scaledHostVar_def, Real.sqrt_zero, zero_div, sub_zero, one_pow, mul_one]
      have h1_α : 1 - α = 1 / (P + 1) := by
        dsimp only [α]; field_simp [hP1.ne']; ring
      have hdenom : dpcDenom σ 0 P α = P * (P + σ ^ 2 + 1) / (P + 1) := by
        rw [dpcDenom_def, hshv, h1_α]
        dsimp only [α]; field_simp [hP1.ne']; ring
      have hrate : dpcRate σ 0 P α = C_awgn := by
        rw [dpcRate_def, hshv, hdenom]
        dsimp only [C_awgn]
        congr 2
        field_simp [hP_pos.ne', hP1.ne', show P + σ ^ 2 + 1 ≠ 0 by positivity]
        ring
      have hdist : dpcDistortion σ 0 P α ≤ σ ^ 2 := by
        rw [dpcDistortion_def, hshv, h1_α, hdenom]
        have heq : P * σ ^ 2 * (1 / (P + 1)) ^ 2 / (P * (P + σ ^ 2 + 1) / (P + 1)) =
            σ ^ 2 / ((P + 1) * (P + σ ^ 2 + 1)) := by
          field_simp [hP_pos.ne', hP1.ne', show P + σ ^ 2 + 1 ≠ 0 by positivity]
        rw [heq]
        exact div_le_self (sq_nonneg σ) (by nlinarith [sq_nonneg σ])
      obtain ⟨enc, dec, hrel, hlimsup⟩ :=
        dpc_achievability hσ le_rfl hP_pos hR'0 (hR'_lt.trans_eq hrate.symm)
      rw [zero_add] at hrel
      exact ⟨fun m ↦ messageCountPNat m R', enc, dec, hrel,
        hlimsup.trans (ENNReal.ofReal_le_ofReal hdist)⟩
    rcases lt_or_eq_of_le hR_le with hR_lt | rfl
    · exact h_lt R hR0 hR_lt
    · have hC_pos : 0 < C_awgn := by
        dsimp only [C_awgn]
        exact mul_pos (by norm_num) (Real.logb_pos one_lt_two (by linarith))
      exact exists_diag_reliable_of_forall_lt hC_pos h_lt

/-- Operational `mmseENNReal σ P R` is at most `ENNReal.ofReal (σ ^ 2)` whenever
`2^{2R} - 1 ≤ P`. -/
theorem mmseENNReal_le_sq_of_ge_capacity {σ P R : ℝ}
    (hσ : 0 < σ) (hP : 0 ≤ P) (hR0 : 0 ≤ R) (hcap : (2 : ℝ) ^ (2 * R) - 1 ≤ P) :
    mmseENNReal σ P R ≤ ENNReal.ofReal (σ ^ 2) := by
  obtain ⟨M, enc, dec, hrel, hlimsup⟩ := costa_capacity_achievability hσ hP hR0 hcap
  exact (mmseENNReal_le_of_reliable hrel).trans hlimsup

/-- Operational `mmseENNReal σ P R` is finite (`≠ ⊤`) whenever `2^{2R} - 1 ≤ P`. -/
theorem mmseENNReal_ne_top_of_ge_capacity {σ P R : ℝ}
    (hσ : 0 < σ) (hP : 0 ≤ P) (hR0 : 0 ≤ R) (hcap : (2 : ℝ) ^ (2 * R) - 1 ≤ P) :
    mmseENNReal σ P R ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (mmseENNReal_le_sq_of_ge_capacity hσ hP hR0 hcap)

/-- Real-valued operational `mmse σ P R` is at most `σ ^ 2` whenever `2^{2R} - 1 ≤ P`. -/
theorem mmse_le_sq_of_ge_capacity {σ P R : ℝ}
    (hσ : 0 < σ) (hP : 0 ≤ P) (hR0 : 0 ≤ R) (hcap : (2 : ℝ) ^ (2 * R) - 1 ≤ P) :
    mmse σ P R ≤ σ ^ 2 := by
  have hle := mmseENNReal_le_sq_of_ge_capacity hσ hP hR0 hcap
  rw [mmse_def]
  exact ENNReal.toReal_le_of_le_ofReal (sq_nonneg σ) hle

/-- Zero-distortion capacity `C(P)` never exceeds the AWGN capacity `(1/2) log₂(1 + P)`. -/
theorem zeroDistortionCapacity_le_awgn {σ P : ℝ} (hσ : 0 < σ) (hP : 0 ≤ P) :
    zeroDistortionCapacity σ P ≤ (1 / 2) * Real.logb 2 (1 + P) := by
  by_cases hP0 : P = 0
  · subst hP0
    have hemp : Set.Ioc (-σ * Real.sqrt 0) 0 = ∅ := by simp
    rw [zeroDistortionCapacity_def, hemp, Set.image_empty, Real.sSup_empty]
    simp
  · have hP_pos : 0 < P := lt_of_le_of_ne hP (Ne.symm hP0)
    have h0_mem : (0 : ℝ) ∈ Set.Ioc (-σ * Real.sqrt P) 0 :=
      Set.right_mem_Ioc.mpr (by have := mul_pos hσ (Real.sqrt_pos.mpr hP_pos); linarith)
    have hne : (zeroDistortionRateAt σ P '' Set.Ioc (-σ * Real.sqrt P) 0).Nonempty :=
      ⟨_, ⟨0, h0_mem, rfl⟩⟩
    rw [zeroDistortionCapacity_def]
    refine csSup_le hne ?_
    rintro _ ⟨s, ⟨hs_gt, hs_le⟩, rfl⟩
    have hsum_pos : 0 < σ ^ 2 + P + 2 * s := by
      nlinarith [Real.sq_sqrt hP, sq_nonneg (σ - Real.sqrt P)]
    have hD_pos : 0 < σ ^ 2 * (σ ^ 2 + P + 2 * s) := by positivity
    have hnum_pos : 0 < P * σ ^ 2 - s ^ 2 := by
      nlinarith [Real.sq_sqrt hP]
    have h1_pos : 0 < 1 + σ ^ 2 + P + 2 * s := by linarith
    have hfrac_pos :
        0 < (P * σ ^ 2 - s ^ 2) * (1 + σ ^ 2 + P + 2 * s) / (σ ^ 2 * (σ ^ 2 + P + 2 * s)) := by
      positivity
    have hfrac_le :
        (P * σ ^ 2 - s ^ 2) * (1 + σ ^ 2 + P + 2 * s) / (σ ^ 2 * (σ ^ 2 + P + 2 * s)) ≤ 1 + P := by
      rw [div_le_iff₀ hD_pos]
      nlinarith [sq_nonneg (σ ^ 2 + s), mul_nonneg (sq_nonneg s) hsum_pos.le]
    rw [zeroDistortionRateAt_def]
    exact mul_le_mul_of_nonneg_left
      (Real.logb_le_logb_of_le one_lt_two hfrac_pos hfrac_le) (by norm_num)

/-- **Corollary 2** (strict sub-capacity case): for any `0 ≤ R < zeroDistortionCapacity σ P`,
there exists a reliable coding sequence at power `P` and rate `R` with vanishing asymptotic
MSE (`seqLimsupMSEENNReal = 0`). -/
theorem corollary_2_achievability_of_lt {σ P R : ℝ}
    (hσ : 0 < σ) (hP : 0 ≤ P) (hR0 : 0 ≤ R) (hR : R < zeroDistortionCapacity σ P) :
    ∃ (M : ℕ → ℕ+) (enc : ∀ m, Encoder m (M m)) (dec : ∀ m, Decoder m (M m)),
      IsReliableSequence σ P R M enc dec ∧ seqLimsupMSEENNReal σ M enc dec ≤ 0 := by
  have hP0 : P ≠ 0 := by
    rintro rfl
    have hemp : Set.Ioc (-σ * Real.sqrt 0) 0 = ∅ := by simp
    rw [zeroDistortionCapacity_def, hemp, Set.image_empty, Real.sSup_empty] at hR
    linarith
  have hP_pos : 0 < P := lt_of_le_of_ne hP (Ne.symm hP0)
  have h0_mem : (0 : ℝ) ∈ Set.Ioc (-σ * Real.sqrt P) 0 :=
    Set.right_mem_Ioc.mpr (by have := mul_pos hσ (Real.sqrt_pos.mpr hP_pos); linarith)
  have hne : (zeroDistortionRateAt σ P '' Set.Ioc (-σ * Real.sqrt P) 0).Nonempty :=
    ⟨_, ⟨0, h0_mem, rfl⟩⟩
  obtain ⟨_, ⟨s, ⟨hs_gt, hs_le⟩, rfl⟩, hR_s⟩ := exists_lt_of_lt_csSup hne hR
  let P_lin := s ^ 2 / σ ^ 2
  let P_dpc := (P * σ ^ 2 - s ^ 2) / σ ^ 2
  have hPlin : 0 ≤ P_lin := by dsimp only [P_lin]; positivity
  have hnum_pos : 0 < P * σ ^ 2 - s ^ 2 := by nlinarith [Real.sq_sqrt hP]
  have hPdpc : 0 < P_dpc := by dsimp only [P_dpc]; positivity
  have hP_sum : P_lin + P_dpc = P := by
    dsimp only [P_lin, P_dpc]; field_simp [hσ.ne']; ring
  have hsqrt : Real.sqrt P_lin = -s / σ := by
    dsimp only [P_lin]
    rw [Real.sqrt_div (sq_nonneg s), Real.sqrt_sq_eq_abs, Real.sqrt_sq hσ.le, abs_of_nonpos hs_le]
  have hshv : scaledHostVar σ P_lin = (σ ^ 2 + s) ^ 2 / σ ^ 2 := by
    rw [scaledHostVar_def, hsqrt]; field_simp [hσ.ne']; ring
  have hdenom : dpcDenom σ P_lin P_dpc 1 = σ ^ 2 + P + 2 * s := by
    rw [dpcDenom_def, hshv]; dsimp only [P_dpc]; field_simp [hσ.ne']; ring
  have hsum_pos : 0 < σ ^ 2 + P + 2 * s := by
    nlinarith [Real.sq_sqrt hP, sq_nonneg (σ - Real.sqrt P)]
  have hrate : dpcRate σ P_lin P_dpc 1 = zeroDistortionRateAt σ P s := by
    rw [dpcRate_def, zeroDistortionRateAt_def, hshv, hdenom]
    dsimp only [P_dpc]
    congr 2
    field_simp [hσ.ne', hsum_pos.ne']
    ring
  have hdist : dpcDistortion σ P_lin P_dpc 1 = 0 := by
    rw [dpcDistortion_def]; simp
  obtain ⟨enc, dec, hrel, hlimsup⟩ :=
    dpc_achievability hσ hPlin hPdpc hR0 (hR_s.trans_eq hrate.symm)
  rw [hP_sum] at hrel
  rw [hdist, ENNReal.ofReal_zero] at hlimsup
  exact ⟨fun m ↦ messageCountPNat m R, enc, dec, hrel, hlimsup⟩

/-- **Corollary 2** (full zero-distortion capacity): whenever `0 < zeroDistortionCapacity σ P`,
for any `0 ≤ R ≤ zeroDistortionCapacity σ P` there exists a reliable coding sequence at power
`P` and rate `R` with vanishing asymptotic MSE (`seqLimsupMSEENNReal = 0`). -/
theorem corollary_2_achievability {σ P R : ℝ}
    (hσ : 0 < σ) (hP : 0 ≤ P) (hC : 0 < zeroDistortionCapacity σ P)
    (hR0 : 0 ≤ R) (hR : R ≤ zeroDistortionCapacity σ P) :
    ∃ (M : ℕ → ℕ+) (enc : ∀ m, Encoder m (M m)) (dec : ∀ m, Decoder m (M m)),
      IsReliableSequence σ P R M enc dec ∧ seqLimsupMSEENNReal σ M enc dec ≤ 0 := by
  rcases lt_or_eq_of_le hR with hR_lt | rfl
  · exact corollary_2_achievability_of_lt hσ hP hR0 hR_lt
  · exact exists_diag_reliable_of_forall_lt hC
      (fun R' hR'0 hR'_lt ↦ corollary_2_achievability_of_lt hσ hP hR'0 hR'_lt)

/-- Operational `mmseENNReal σ P R` vanishes for any `0 ≤ R < zeroDistortionCapacity σ P`. -/
theorem mmseENNReal_eq_zero_of_lt_zeroDistortionCapacity {σ P R : ℝ}
    (hσ : 0 < σ) (hP : 0 ≤ P) (hR0 : 0 ≤ R) (hR : R < zeroDistortionCapacity σ P) :
    mmseENNReal σ P R = 0 := by
  obtain ⟨M, enc, dec, hrel, hlimsup⟩ := corollary_2_achievability_of_lt hσ hP hR0 hR
  exact le_bot_iff.mp ((mmseENNReal_le_of_reliable hrel).trans hlimsup)

/-- Real-valued operational `mmse σ P R` vanishes for any `0 ≤ R < zeroDistortionCapacity σ P`. -/
theorem mmse_eq_zero_of_lt_zeroDistortionCapacity {σ P R : ℝ}
    (hσ : 0 < σ) (hP : 0 ≤ P) (hR0 : 0 ≤ R) (hR : R < zeroDistortionCapacity σ P) :
    mmse σ P R = 0 := by
  rw [mmse_def, mmseENNReal_eq_zero_of_lt_zeroDistortionCapacity hσ hP hR0 hR, ENNReal.toReal_zero]

/-- Operational `mmseENNReal σ P R` vanishes for all `0 ≤ R ≤ zeroDistortionCapacity σ P`
whenever `0 < zeroDistortionCapacity σ P`. -/
theorem mmseENNReal_eq_zero_of_le_zeroDistortionCapacity {σ P R : ℝ}
    (hσ : 0 < σ) (hP : 0 ≤ P) (hC : 0 < zeroDistortionCapacity σ P)
    (hR0 : 0 ≤ R) (hR : R ≤ zeroDistortionCapacity σ P) :
    mmseENNReal σ P R = 0 := by
  obtain ⟨M, enc, dec, hrel, hlimsup⟩ := corollary_2_achievability hσ hP hC hR0 hR
  exact le_bot_iff.mp ((mmseENNReal_le_of_reliable hrel).trans hlimsup)

/-- Real-valued operational `mmse σ P R` vanishes for all `0 ≤ R ≤ zeroDistortionCapacity σ P`
whenever `0 < zeroDistortionCapacity σ P`. -/
theorem mmse_eq_zero_of_le_zeroDistortionCapacity {σ P R : ℝ}
    (hσ : 0 < σ) (hP : 0 ≤ P) (hC : 0 < zeroDistortionCapacity σ P)
    (hR0 : 0 ≤ R) (hR : R ≤ zeroDistortionCapacity σ P) :
    mmse σ P R = 0 := by
  rw [mmse_def, mmseENNReal_eq_zero_of_le_zeroDistortionCapacity hσ hP hC hR0 hR,
    ENNReal.toReal_zero]

end AchievabilityTheorems

end Papers.arxiv_1003_0520
