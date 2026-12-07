module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuqing Jiang, Zongxia Liang, Weiming Wu,
   "Stock loan with Automatic termination clause, cap and margin", arXiv:1005.1357 (v3),
   https://arxiv.org/abs/1005.1357. Original paper copyright (c) 2010 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1005_1357.Defs
public import TauCeti.Probability.BrownianMotion.Filtered

import Papers.arxiv_1005_1357.BasicBounds
import PaperLib.Probability.FunctionalLimit.Donsker
import PaperLib.Probability.OptimalStopping.DiscountedVerification
import PaperLib.Probability.OptimalStopping.DriftedBrownianExit
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Probability.Process.HittingTime

/-!
# Capped-Margin Payoff Bounds and Exit Expectations (Section 5)

Martingale upper bound `integral_cappedMarginPayoff_le`, upper boundedness of
`cappedMarginStockLoanValue`, and exact exit expectations for `upperExerciseTime`,
`downwardExerciseTime`, and `τ = ⊤` for Jiang–Liang–Wu (`arXiv:1005.1357v3`).
-/

public section
noncomputable section
namespace Papers.arxiv_1005_1357
open MeasureTheory ProbabilityTheory Set Filter TauCeti.Probability
open scoped NNReal Topology ENNReal

section CappedPayoffBoundsAndExit

/-- Expected-payoff upper bound `E[cappedMarginPayoff τ] ≤ x` for every stopping time `τ`. -/
theorem integral_cappedMarginPayoff_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) [IsProbabilityMeasure P]
    (hcont : ∀ ω, Continuous (W · ω)) (r γ σ a L : ℝ) {δ q k x : ℝ}
    (hq : 0 < q) (hδ : 0 ≤ δ) (hk0 : 0 ≤ k) (hk1 : k ≤ 1) (hx : 0 ≤ x)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) :
    ∫ ω, cappedMarginPayoff r γ δ σ q a L k x W τ ω ∂P ≤ x := by
  by_cases hInt : Integrable (cappedMarginPayoff r γ δ σ q a L k x W τ) P
  · let τa := lowerTerminationTime x r γ δ σ a W
    let ρ : Ω → WithTop ℝ≥0 := fun ω ↦ min (τ ω) (τa ω)
    have hρ : IsStoppingTime ℱ ρ :=
      hτ.min (isStoppingTime_lowerTerminationTime hW.adapted hcont x r γ δ σ a)
    let M : ℝ≥0 → Ω → ℝ := fun t ω ↦ x * exponentialMartingale σ W t ω
    have hM : Martingale M ℱ P := (hW.martingale_exponentialMartingale σ).smul x
    have hMcont : ∀ ω, Continuous (M · ω) := fun ω ↦ by
      simp_rw [M, exponentialMartingale_def]
      exact continuous_const.mul (Real.continuous_exp.comp
        (((continuous_const.mul (hcont ω)).sub
          ((continuous_const.mul NNReal.continuous_coe).div_const 2))))
    have hint_n : ∀ n : ℕ,
        Integrable (stoppedValue M (fun ω ↦ min (ρ ω) ((n : ℝ≥0) : WithTop ℝ≥0))) P ∧
        ∫ ω, stoppedValue M (fun ω ↦ min (ρ ω) ((n : ℝ≥0) : WithTop ℝ≥0)) ω ∂P =
          ∫ ω, M 0 ω ∂P := fun n ↦ by
      obtain ⟨Z, hZ_int, hZ_dom⟩ :=
        exists_integrable_bound_exponentialMartingale hW hcont σ (n : ℝ≥0)
      refine integral_stoppedValue_min_eq_of_dominated hM hMcont hρ (n : ℝ≥0)
        (hZ_int.const_mul x) (hZ_dom.mono fun ω hω t ht ↦ ?_)
      rw [show M t ω = x * exponentialMartingale σ W t ω from rfl, abs_mul, abs_of_nonneg hx]
      exact mul_le_mul_of_nonneg_left (hω t ht) hx
    have hM0 : ∫ ω, M 0 ω ∂P = x := by
      simp_rw [M, integral_const_mul, hW.toIsPreBrownianReal.integral_exponentialMartingale σ 0,
        mul_one]
    have h_dom_t : ∀ (t : ℝ≥0) (ω : Ω),
        Real.exp (-rTilde r γ * (t : ℝ)) * discountedStockPrice x r γ δ σ W t ω ≤
          x * exponentialMartingale σ W t ω := fun t ω ↦ by
      have hexp_eq : Real.exp (-(r - γ) * (t : ℝ)) * Real.exp ((r - γ - δ) * (t : ℝ)) =
          Real.exp (-δ * (t : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
      calc Real.exp (-rTilde r γ * (t : ℝ)) * discountedStockPrice x r γ δ σ W t ω
          = Real.exp (-(r - γ) * (t : ℝ)) *
              (x * Real.exp ((r - γ - δ) * (t : ℝ)) * exponentialMartingale σ W t ω) := by
            rw [rTilde_def, discountedStockPrice_apply,
              geometricBrownianMotion_eq_mul_exponentialMartingale]
        _ = x * (Real.exp (-(r - γ) * (t : ℝ)) * Real.exp ((r - γ - δ) * (t : ℝ))) *
              exponentialMartingale σ W t ω := by ring
        _ = x * Real.exp (-δ * (t : ℝ)) * exponentialMartingale σ W t ω := by rw [hexp_eq]
        _ ≤ x * 1 * exponentialMartingale σ W t ω := by
            have hexp : Real.exp (-δ * (t : ℝ)) ≤ 1 :=
              Real.exp_le_one_iff.mpr (by nlinarith [t.coe_nonneg])
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp hx)
              (exponentialMartingale_pos σ W t ω).le
        _ = x * exponentialMartingale σ W t ω := by rw [mul_one]
    let f : ℕ → Ω → ℝ≥0∞ := fun n ω ↦
      ENNReal.ofReal (stoppedValue M (fun ω' ↦ min (ρ ω') ((n : ℝ≥0) : WithTop ℝ≥0)) ω)
    have h_meas : ∀ n, AEMeasurable (f n) P := fun n ↦
      (hint_n n).1.aemeasurable.ennreal_ofReal
    have h_pt : ∀ ω,
        ENNReal.ofReal (cappedMarginPayoff r γ δ σ q a L k x W τ ω) ≤
          liminf (fun n ↦ f n ω) atTop := fun ω ↦ by
      refine le_liminf_of_le (h := ?_)
      by_cases hfin : ρ ω < ⊤
      · obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hfin.ne
        obtain ⟨N, hN⟩ := exists_nat_ge t
        rw [Filter.eventually_atTop]
        refine ⟨N, fun n hn ↦ ENNReal.ofReal_le_ofReal ?_⟩
        have hmin : min (ρ ω) ((n : ℝ≥0) : WithTop ℝ≥0) = (t : WithTop ℝ≥0) := by
          rw [← ht]
          exact min_eq_left (WithTop.coe_le_coe.mpr (hN.trans (Nat.cast_le.mpr hn)))
        have hstop : stoppedValue M (fun ω' ↦ min (ρ ω') ((n : ℝ≥0) : WithTop ℝ≥0)) ω =
            x * exponentialMartingale σ W t ω := by
          change M (min (ρ ω) ((n : ℝ≥0) : WithTop ℝ≥0)).untopA ω = _
          rw [hmin]; rfl
        rw [hstop]
        by_cases hlt : τ ω < τa ω
        · have hρ_eq : ρ ω = τ ω := min_eq_left hlt.le
          have ht_eq : (τ ω).untopD 0 = t := by rw [← hρ_eq, ← ht, WithTop.untopD_coe]
          rw [cappedMarginPayoff_of_lt hlt, ht_eq]
          have hmax : max (min (discountedStockPrice x r γ δ σ W t ω) L - q) 0 ≤
              discountedStockPrice x r γ δ σ W t ω :=
            max_le (by linarith [min_le_left (discountedStockPrice x r γ δ σ W t ω) L])
              (discountedStockPrice_nonneg hx r γ δ σ W t ω)
          exact (mul_le_mul_of_nonneg_left hmax (Real.exp_pos _).le).trans (h_dom_t t ω)
        · have hle : τa ω ≤ τ ω := not_lt.mp hlt
          have hρ_eq : ρ ω = τa ω := min_eq_right hle
          have hτa_fin : τa ω < ⊤ := hρ_eq ▸ hfin
          have ht_eq : (τa ω).untopD 0 = t := by rw [← hρ_eq, ← ht, WithTop.untopD_coe]
          rw [cappedMarginPayoff_of_le_of_lt_top hle hτa_fin]; dsimp only
          rw [ht_eq, mul_assoc]
          have hnn : 0 ≤ Real.exp (-rTilde r γ * (t : ℝ)) *
              discountedStockPrice x r γ δ σ W t ω :=
            mul_nonneg (Real.exp_pos _).le (discountedStockPrice_nonneg hx r γ δ σ W t ω)
          exact (mul_le_of_le_one_left hnn hk1).trans (h_dom_t t ω)
      · have htop : ρ ω = ⊤ := eq_top_iff.mpr (not_lt.mp hfin)
        have hτ_top : τ ω = ⊤ := top_le_iff.mp (htop ▸ min_le_left _ _)
        have hτa_top : τa ω = ⊤ := top_le_iff.mp (htop ▸ min_le_right _ _)
        rw [cappedMarginPayoff_of_top hτa_top hτ_top]
        exact Eventually.of_forall fun _ ↦ by simp
    have h_int_f : ∀ n, ∫⁻ ω, f n ω ∂P = ENNReal.ofReal x := fun n ↦ by
      have hnn : 0 ≤ᵐ[P] stoppedValue M (fun ω' ↦ min (ρ ω') ((n : ℝ≥0) : WithTop ℝ≥0)) :=
        Eventually.of_forall fun ω ↦ mul_nonneg hx (exponentialMartingale_pos σ W _ ω).le
      rw [← ofReal_integral_eq_lintegral_ofReal (hint_n n).1 hnn, (hint_n n).2, hM0]
    have h_le : ENNReal.ofReal (∫ ω, cappedMarginPayoff r γ δ σ q a L k x W τ ω ∂P) ≤
        ENNReal.ofReal x := by
      have hnn : 0 ≤ᵐ[P] cappedMarginPayoff r γ δ σ q a L k x W τ :=
        Eventually.of_forall (cappedMarginPayoff_nonneg r γ δ σ q a L hk0 hx W τ)
      calc ENNReal.ofReal (∫ ω, cappedMarginPayoff r γ δ σ q a L k x W τ ω ∂P)
          = ∫⁻ ω, ENNReal.ofReal (cappedMarginPayoff r γ δ σ q a L k x W τ ω) ∂P :=
            ofReal_integral_eq_lintegral_ofReal hInt hnn
        _ ≤ ∫⁻ ω, liminf (fun n ↦ f n ω) atTop ∂P := lintegral_mono h_pt
        _ ≤ liminf (fun n ↦ ∫⁻ ω, f n ω ∂P) atTop := lintegral_liminf_le' h_meas
        _ = ENNReal.ofReal x := by simp_rw [h_int_f, liminf_const]
    exact (ENNReal.ofReal_le_ofReal_iff hx).mp h_le
  · rw [integral_undef hInt]; exact hx

/-- Upper boundedness of the stopping-time value set defining `cappedMarginStockLoanValue`. -/
theorem bddAbove_cappedMarginStockLoanValue_set {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) [IsProbabilityMeasure P]
    (hcont : ∀ ω, Continuous (W · ω)) (r γ σ a L : ℝ) {δ q k x : ℝ}
    (hq : 0 < q) (hδ : 0 ≤ δ) (hk0 : 0 ≤ k) (hk1 : k ≤ 1) (hx : 0 ≤ x) :
    BddAbove {v : ℝ | ∃ τ : Ω → WithTop ℝ≥0,
      IsStoppingTime ℱ τ ∧ v = ∫ ω, cappedMarginPayoff r γ δ σ q a L k x W τ ω ∂P} :=
  ⟨x, fun _ ⟨_, hτ,
    hv⟩ ↦ hv ▸ integral_cappedMarginPayoff_le hW hcont r γ σ a L hq hδ hk0 hk1 hx hτ⟩

private lemma isFilteredPreBrownianReal_zeroed_cap {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) :
    let W₀ : ℝ≥0 → Ω → ℝ := fun t ω ↦ if W 0 ω = 0 then W t ω else 0
    IsFilteredPreBrownianReal ℱ W₀ P := by
  intro W₀
  have hS : MeasurableSet[ℱ 0] {ω | W 0 ω = 0} :=
    (hW.adapted 0) (measurableSet_singleton 0)
  have hAd : Adapted ℱ W₀ := fun t ↦ by
    have heq : W₀ t = {ω | W 0 ω = 0}.indicator (W t) := by
      ext ω; simp only [W₀, indicator, mem_ofPred_eq]
    rw [heq]
    exact (hW.adapted t).indicator (ℱ.mono (bot_le : (0 : ℝ≥0) ≤ t) _ hS)
  exact hW.congr hAd fun t ↦ hW.eval_zero_ae_eq_zero.mono fun ω hω ↦ by simp [W₀, hω]

private lemma upperExerciseTime_eq_drifted_cap {Ω : Type*} (W : ℝ≥0 → Ω → ℝ)
    {r γ δ σ x u : ℝ} (hσ : 0 < σ) (hx : 0 < x) (hu : 0 < u) :
    upperExerciseTime x r γ δ σ u W =
      driftedUpperHitTime W (driftParam r γ δ σ) (Real.log x / σ) (Real.log u / σ) := by
  classical
  ext ω
  simp only [upperExerciseTime_apply, driftedUpperHitTime_apply, upperHitTime_def, hittingAfter_def]
  have hmem : ∀ t : ℝ≥0, discountedStockPrice x r γ δ σ W t ω ∈ Ici u ↔
      driftedProcess W (driftParam r γ δ σ) t ω ∈ Ici (Real.log u / σ - Real.log x / σ) :=
        fun t ↦ by
    rw [mem_Ici, mem_Ici, discountedStockPrice_eq_exp_drifted x r γ δ hσ.ne' W t ω,
      ← driftedProcess_apply, ← div_le_iff₀' hx]
    conv_lhs => rw [← Real.exp_log (div_pos hu hx)]
    rw [Real.exp_le_exp, Real.log_div hu.ne' hx.ne', ← div_le_iff₀' hσ]; ring_nf
  simp only [hmem]

private lemma lowerTerminationTime_eq_drifted_cap {Ω : Type*} (W : ℝ≥0 → Ω → ℝ)
    {r γ δ σ x a : ℝ} (hσ : 0 < σ) (hx : 0 < x) (ha : 0 < a) :
    lowerTerminationTime x r γ δ σ a W =
      driftedLowerHitTime W (driftParam r γ δ σ) (Real.log x / σ) (Real.log a / σ) := by
  classical
  ext ω
  simp only [lowerTerminationTime_apply, driftedLowerHitTime_apply, lowerHitTime_def,
    hittingAfter_def]
  have hmem : ∀ t : ℝ≥0, discountedStockPrice x r γ δ σ W t ω ∈ Iic a ↔
      -driftedProcess W (driftParam r γ δ σ) t ω ∈ Ici (Real.log x / σ - Real.log a / σ) :=
        fun t ↦ by
    rw [mem_Iic, mem_Ici, discountedStockPrice_eq_exp_drifted x r γ δ hσ.ne' W t ω,
      ← driftedProcess_apply]
    constructor
    · intro h
      have h1 : Real.exp (σ * driftedProcess W (driftParam r γ δ σ) t ω) ≤ a / x :=
        (le_div_iff₀' hx).mpr h
      rw [← Real.exp_log (div_pos ha hx), Real.exp_le_exp, Real.log_div ha.ne' hx.ne'] at h1
      have h2 := (le_div_iff₀' hσ).mpr h1
      have h3 : Real.log a / σ - Real.log x / σ = -(Real.log x / σ - Real.log a / σ) := by ring
      linarith [show (Real.log a - Real.log x) / σ = Real.log a / σ - Real.log x / σ by ring]
    · intro h
      have h1 : σ * driftedProcess W (driftParam r γ δ σ) t ω ≤ Real.log a - Real.log x := by
        have h' : driftedProcess W (driftParam r γ δ σ) t ω ≤ (Real.log a - Real.log x) / σ := by
          have hsub : (Real.log a - Real.log x) / σ = -(Real.log x / σ - Real.log a / σ) := by
            ring
          linarith
        exact (le_div_iff₀' hσ).mp h'
      rw [← Real.log_div ha.ne' hx.ne', ← Real.exp_le_exp,
        Real.exp_log (div_pos ha hx)] at h1
      exact (le_div_iff₀' hx).mp h1
  simp only [hmem]

private lemma eq_of_hittingAfter_Ici_lt_top_cap {Ω : Type*} {S : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hS : Continuous (S · ω)) {c : ℝ} (hc : S 0 ω < c)
    (hfin : hittingAfter S (Ici c) 0 ω < ⊤) :
    S ((hittingAfter S (Ici c) 0 ω).untopD 0) ω = c := by
  obtain ⟨u, hu_eq, _, hu_mem⟩ := isClosed_Ici.exists_hittingAfter_eq hS hfin.ne
  have huntop : (hittingAfter S (Ici c) 0 ω).untopD 0 = u := by rw [hu_eq, WithTop.untopD_coe]
  have hu_pos : 0 < u := pos_iff_ne_zero.mpr fun h0 ↦ (mem_Ici.mp (h0 ▸ hu_mem)).not_gt hc
  have hne : (𝓝[<] u).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hu_pos⟩
  have hle : S u ω ≤ c := le_of_tendsto hS.continuousAt.continuousWithinAt.tendsto
    (eventually_nhdsWithin_of_forall fun t ht ↦ by
      have ht' : t < u := mem_Iio.mp ht
      by_contra hgt
      have hct : c < S t ω := not_le.mp hgt
      obtain ⟨v, hv, hvc⟩ := intermediate_value_Icc (f := fun r : ℝ≥0 ↦ S r ω)
        (bot_le : (0 : ℝ≥0) ≤ t) hS.continuousOn ⟨hc.le, hct.le⟩
      have hvt : v < t := hv.2.lt_of_ne fun h ↦ by rw [h] at hvc; linarith
      have hhit : hittingAfter S (Ici c) 0 ω < (t : WithTop ℝ≥0) :=
        (hittingAfter_le_of_mem bot_le (show c ≤ S v ω by linarith)).trans_lt
          (WithTop.coe_lt_coe.mpr hvt)
      exact hhit.not_ge (hu_eq ▸ WithTop.coe_le_coe.mpr ht'.le))
  exact huntop ▸ le_antisymm hle (mem_Ici.mp hu_mem)

private lemma eq_of_hittingAfter_Iic_lt_top_cap {Ω : Type*} {S : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hS : Continuous (S · ω)) {c : ℝ} (hc : c < S 0 ω)
    (hfin : hittingAfter S (Iic c) 0 ω < ⊤) :
    S ((hittingAfter S (Iic c) 0 ω).untopD 0) ω = c := by
  obtain ⟨u, hu_eq, _, hu_mem⟩ := isClosed_Iic.exists_hittingAfter_eq hS hfin.ne
  have huntop : (hittingAfter S (Iic c) 0 ω).untopD 0 = u := by rw [hu_eq, WithTop.untopD_coe]
  have hu_pos : 0 < u := pos_iff_ne_zero.mpr fun h0 ↦ (mem_Iic.mp (h0 ▸ hu_mem)).not_gt hc
  have hne : (𝓝[<] u).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hu_pos⟩
  have hge : c ≤ S u ω := ge_of_tendsto hS.continuousAt.continuousWithinAt.tendsto
    (eventually_nhdsWithin_of_forall fun t ht ↦ by
      have ht' : t < u := mem_Iio.mp ht
      by_contra hlt
      have hct : S t ω < c := not_le.mp hlt
      obtain ⟨v, hv, hvc⟩ := intermediate_value_Icc' (f := fun r : ℝ≥0 ↦ S r ω)
        (bot_le : (0 : ℝ≥0) ≤ t) hS.continuousOn ⟨hct.le, hc.le⟩
      have hvt : v < t := hv.2.lt_of_ne fun h ↦ by rw [h] at hvc; linarith
      have hhit : hittingAfter S (Iic c) 0 ω < (t : WithTop ℝ≥0) :=
        (hittingAfter_le_of_mem bot_le (show S v ω ≤ c by linarith)).trans_lt
          (WithTop.coe_lt_coe.mpr hvt)
      exact hhit.not_ge (hu_eq ▸ WithTop.coe_le_coe.mpr ht'.le))
  exact huntop ▸ le_antisymm (mem_Iic.mp hu_mem) hge

private lemma exp_drift_factor_eq_cap {r γ δ σ a x u : ℝ}
    (ha : 0 < a) (hx : 0 < x) (hu : 0 < u) :
    let μ := driftParam r γ δ σ
    let d := Real.sqrt (discriminant r γ δ σ)
    let a₀ := Real.log a / σ; let x₀ := Real.log x / σ; let u₀ := Real.log u / σ
    Real.exp (μ * (u₀ - x₀)) *
        (Real.exp (d * (x₀ - a₀)) - Real.exp (-d * (x₀ - a₀))) /
      (Real.exp (d * (u₀ - a₀)) - Real.exp (-d * (u₀ - a₀))) =
      (1 / normConstC r γ δ σ a u) *
        (u ^ (μ / σ) * a ^ (-d / σ) * x ^ charExponentPos r γ δ σ -
          u ^ (μ / σ) * a ^ (d / σ) * x ^ charExponentNeg r γ δ σ) := by
  intro μ d a₀ x₀ u₀
  have hpow : ∀ {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (e : ℝ),
      Real.exp (e * (Real.log p₁ / σ - Real.log p₂ / σ)) = p₁ ^ (e / σ) * p₂ ^ (-e / σ) :=
    fun {p₁ p₂} hp₁ hp₂ e ↦ by
      rw [show e * (Real.log p₁ / σ - Real.log p₂ / σ) =
          (e / σ) * Real.log p₁ + (-e / σ) * Real.log p₂ by ring,
        Real.exp_add, Real.rpow_def_of_pos hp₁, Real.rpow_def_of_pos hp₂,
        mul_comm (Real.log p₁), mul_comm (Real.log p₂)]
  have hpow_div : ∀ {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (e : ℝ),
      Real.exp (e * (Real.log p₁ / σ - Real.log p₂ / σ)) = (p₁ / p₂) ^ (e / σ) :=
    fun {p₁ p₂} hp₁ hp₂ e ↦ by
      rw [show e * (Real.log p₁ / σ - Real.log p₂ / σ) = Real.log (p₁ / p₂) * (e / σ) by
          rw [Real.log_div hp₁.ne' hp₂.ne']; ring,
        ← Real.rpow_def_of_pos (div_pos hp₁ hp₂)]
  have hx1 : x ^ (-μ / σ) * x ^ (d / σ) = x ^ charExponentPos r γ δ σ := by
    rw [← Real.rpow_add hx, charExponentPos_def]; congr 1; ring
  have hx2 : x ^ (-μ / σ) * x ^ (-d / σ) = x ^ charExponentNeg r γ δ σ := by
    rw [← Real.rpow_add hx, charExponentNeg_def]; congr 1; ring
  rw [hpow hu hx μ, hpow hx ha d, show Real.exp (-d * (x₀ - a₀)) =
      x ^ (-d / σ) * a ^ (d / σ) by simpa only [neg_neg] using hpow hx ha (-d),
    hpow_div hu ha d,
    show Real.exp (-d * (u₀ - a₀)) = (a / u) ^ (d / σ) by
      rw [hpow_div hu ha (-d), neg_div, ← inv_div a u,
        Real.inv_rpow (div_nonneg ha.le hu.le), ← Real.rpow_neg (div_nonneg ha.le hu.le), neg_neg],
    ← normConstC_def, one_div, div_eq_inv_mul]
  congr 1
  linear_combination (u ^ (μ / σ) * a ^ (-d / σ)) * hx1 - (u ^ (μ / σ) * a ^ (d / σ)) * hx2

/-- Expected capped-margin payoff at `upperExerciseTime u` equals `cappedContinuation ... u k x`
when `a < x < u` and `q ≤ u ≤ L`. -/
theorem integral_cappedMarginPayoff_upperExerciseTime {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω))
    {r γ δ σ q a L u k x : ℝ} (ha : 0 < a) (hσ : 0 < σ)
    (hΔ : 0 < discriminant r γ δ σ) (hqu : q ≤ u) (huL : u ≤ L)
    (hax : a < x) (hxu : x < u) :
    ∫ ω, cappedMarginPayoff r γ δ σ q a L k x W (upperExerciseTime x r γ δ σ u W) ω ∂P =
      cappedContinuation r γ δ σ q a u k x := by
  have hx : 0 < x := ha.trans hax
  have hu : 0 < u := hx.trans hxu
  let W₀ : ℝ≥0 → Ω → ℝ := fun t ω ↦ if W 0 ω = 0 then W t ω else 0
  have hW₀ := isFilteredPreBrownianReal_zeroed_cap hW
  have hcont₀ : ∀ ω, Continuous (W₀ · ω) := fun ω ↦ by
    by_cases h : W 0 ω = 0 <;> simp [W₀, h, hcont ω, continuous_const]
  have h0₀ : ∀ ω, W₀ 0 ω = 0 := fun ω ↦ by simp only [W₀]; split_ifs with h <;> simp [h]
  let μ := driftParam r γ δ σ
  let a₀ := Real.log a / σ; let x₀ := Real.log x / σ; let u₀ := Real.log u / σ
  have ha₀x₀ : a₀ < x₀ := div_lt_div_of_pos_right (Real.log_lt_log ha hax) hσ
  have hx₀u₀ : x₀ < u₀ := div_lt_div_of_pos_right (Real.log_lt_log hx hxu) hσ
  have hdisc : 0 < μ ^ 2 - 2 * lambdaParam r γ := discriminant_def r γ δ σ ▸ hΔ
  let τu := upperExerciseTime x r γ δ σ u W
  let τa := lowerTerminationTime x r γ δ σ a W
  let τu₀ := driftedUpperHitTime W₀ μ x₀ u₀
  let τa₀ := driftedLowerHitTime W₀ μ x₀ a₀
  have hW_ae : ∀ᵐ ω ∂P, ∀ t, W₀ t ω = W t ω :=
    hW.eval_zero_ae_eq_zero.mono fun ω hω t ↦ by simp [W₀, hω]
  have hup_ae : ∀ᵐ ω ∂P, τu ω = τu₀ ω := hW_ae.mono fun ω hω ↦ by
    dsimp only [τu, τu₀]; rw [← upperExerciseTime_eq_drifted_cap W₀ hσ hx hu]
    classical
    simp only [upperExerciseTime_apply, hittingAfter_def, discountedStockPrice_apply,
      geometricBrownianMotion_def, hω]
  have hlo_ae : ∀ᵐ ω ∂P, τa ω = τa₀ ω := hW_ae.mono fun ω hω ↦ by
    dsimp only [τa, τa₀]; rw [← lowerTerminationTime_eq_drifted_cap W₀ hσ hx ha]
    classical
    simp only [lowerTerminationTime_apply, hittingAfter_def, discountedStockPrice_apply,
      geometricBrownianMotion_def, hω]
  have h_exit_eq : ∀ ω, driftedExitIntervalTime W₀ μ x₀ a₀ u₀ ω = min (τa₀ ω) (τu₀ ω) :=
    fun ω ↦ by
      rw [driftedExitIntervalTime_apply, exitIntervalTime_def, ← driftedLowerHitTime_apply,
        ← driftedUpperHitTime_apply]
  have hfin₀ : ∀ᵐ ω ∂P, driftedExitIntervalTime W₀ μ x₀ a₀ u₀ ω < ⊤ :=
    ae_driftedExitIntervalTime_lt_top hW₀ hcont₀ h0₀ μ ha₀x₀.le hx₀u₀.le
  let A : Set Ω := {ω | τu₀ ω < τa₀ ω}
  let B : Set Ω := {ω | τa₀ ω < τu₀ ω}
  have hτu₀_m := measurable_driftedUpperHitTime
    (fun t ↦ (hW₀.adapted t).mono (ℱ.le t) le_rfl) hcont₀ μ x₀ u₀
  have hτa₀_m := measurable_driftedLowerHitTime
    (fun t ↦ (hW₀.adapted t).mono (ℱ.le t) le_rfl) hcont₀ μ x₀ a₀
  have hA_m : MeasurableSet A := measurableSet_lt hτu₀_m hτa₀_m
  have hB_m : MeasurableSet B := measurableSet_lt hτa₀_m hτu₀_m
  have h_ae : cappedMarginPayoff r γ δ σ q a L k x W τu =ᵐ[P] fun ω ↦
      A.indicator (fun ω' ↦ (u - q) *
        Real.exp (lambdaParam r γ * (((τu₀ ω').untopD 0 : ℝ≥0) : ℝ))) ω +
      B.indicator (fun ω' ↦ (k * a) *
        Real.exp (lambdaParam r γ * (((τa₀ ω').untopD 0 : ℝ≥0) : ℝ))) ω := by
    filter_upwards [hW.eval_zero_ae_eq_zero, hup_ae, hlo_ae, hfin₀] with ω hW0 hup hlo hfin
    have hS0 : discountedStockPrice x r γ δ σ W 0 ω = x := by
      simp [discountedStockPrice_apply, geometricBrownianMotion_def, hW0]
    have hS_cont := continuous_discountedStockPrice x r γ δ σ hcont ω
    by_cases hlt : τu₀ ω < τa₀ ω
    · have hlt' : τu ω < τa ω := by rwa [hup, hlo]
      have hτu_fin : hittingAfter (discountedStockPrice x r γ δ σ W) (Ici u) 0 ω < ⊤ := by
        rw [← upperExerciseTime_apply]; exact hlt'.trans_le le_top
      have hSu : discountedStockPrice x r γ δ σ W ((τu ω).untopD 0) ω = u := by
        dsimp only [τu]; rw [upperExerciseTime_apply]
        exact eq_of_hittingAfter_Ici_lt_top_cap hS_cont (hS0.symm ▸ hxu) hτu_fin
      rw [indicator_of_mem hlt, indicator_of_notMem (not_lt.mpr hlt.le), add_zero,
        cappedMarginPayoff_of_lt hlt', hSu, min_eq_left huL, max_eq_left (sub_nonneg.mpr hqu),
        hup, rTilde_eq_neg_lambdaParam, neg_neg, mul_comm]
    · have hle₀ : τa₀ ω ≤ τu₀ ω := not_lt.mp hlt
      have hτa₀_fin : τa₀ ω < ⊤ := by
        rw [h_exit_eq, min_eq_left hle₀] at hfin; exact hfin
      have hτa_fin : hittingAfter (discountedStockPrice x r γ δ σ W) (Iic a) 0 ω < ⊤ := by
        rw [← lowerTerminationTime_apply]; change τa ω < ⊤; rw [hlo]; exact hτa₀_fin
      have hSa : discountedStockPrice x r γ δ σ W ((τa ω).untopD 0) ω = a := by
        dsimp only [τa]; rw [lowerTerminationTime_apply]
        exact eq_of_hittingAfter_Iic_lt_top_cap hS_cont (hS0.symm ▸ hax) hτa_fin
      have hne : τa₀ ω ≠ τu₀ ω := fun heq ↦ by
        have hτu_fin : hittingAfter (discountedStockPrice x r γ δ σ W) (Ici u) 0 ω < ⊤ := by
          rw [← upperExerciseTime_apply]; change τu ω < ⊤; rw [hup, ← heq]; exact hτa₀_fin
        have hSu : discountedStockPrice x r γ δ σ W ((τu ω).untopD 0) ω = u := by
          dsimp only [τu]; rw [upperExerciseTime_apply]
          exact eq_of_hittingAfter_Ici_lt_top_cap hS_cont (hS0.symm ▸ hxu) hτu_fin
        have hun : (τa ω).untopD 0 = (τu ω).untopD 0 := by rw [hlo, hup, heq]
        linarith [hun ▸ hSa]
      have hlt_ba : τa₀ ω < τu₀ ω := lt_of_le_of_ne hle₀ hne
      have hle' : τa ω ≤ τu ω := by rwa [hlo, hup]
      have hτa_top : lowerTerminationTime x r γ δ σ a W ω < ⊤ := by
        change τa ω < ⊤; rw [hlo]; exact hτa₀_fin
      rw [indicator_of_notMem hlt, indicator_of_mem hlt_ba, zero_add,
        cappedMarginPayoff_of_le_of_lt_top hle' hτa_top]; dsimp only
      change k * Real.exp (-rTilde r γ * (((τa ω).untopD 0 : ℝ≥0) : ℝ)) *
        discountedStockPrice x r γ δ σ W ((τa ω).untopD 0) ω = _
      rw [hSa, hlo, rTilde_eq_neg_lambdaParam, neg_neg]; ring
  have h_dom_exit : Integrable (fun ω ↦ Real.exp ((μ ^ 2 / 2) *
      (((driftedExitIntervalTime W₀ μ x₀ a₀ u₀ ω).untopD 0 : ℝ≥0) : ℝ))) P :=
    integrable_exp_half_sq_driftedExitIntervalTime hW₀ hcont₀ h0₀ μ ha₀x₀.le hx₀u₀.le
  have hlam_le : lambdaParam r γ ≤ μ ^ 2 / 2 := by linarith [hdisc]
  have hIntA : Integrable (A.indicator fun ω ↦ (u - q) *
      Real.exp (lambdaParam r γ * (((τu₀ ω).untopD 0 : ℝ≥0) : ℝ))) P := by
    refine (h_dom_exit.const_mul |u - q|).mono' ?_ ?_
    · refine ((Measurable.const_mul (Real.continuous_exp.measurable.comp
        (measurable_const.mul (NNReal.continuous_coe.measurable.comp
          (hτu₀_m.untopD 0)))) (u - q)).indicator hA_m).aestronglyMeasurable
    · refine Eventually.of_forall fun ω ↦ ?_
      by_cases hmem : ω ∈ A
      · rw [indicator_of_mem hmem]
        simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (abs_nonneg _)
        rw [h_exit_eq, min_eq_right (le_of_lt hmem)]
        exact mul_le_mul_of_nonneg_right hlam_le (NNReal.coe_nonneg _)
      · rw [indicator_of_notMem hmem, norm_zero]
        exact mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
  have hIntB : Integrable (B.indicator fun ω ↦ (k * a) *
      Real.exp (lambdaParam r γ * (((τa₀ ω).untopD 0 : ℝ≥0) : ℝ))) P := by
    refine (h_dom_exit.const_mul |k * a|).mono' ?_ ?_
    · refine ((Measurable.const_mul (Real.continuous_exp.measurable.comp
        (measurable_const.mul (NNReal.continuous_coe.measurable.comp
          (hτa₀_m.untopD 0)))) (k * a)).indicator hB_m).aestronglyMeasurable
    · refine Eventually.of_forall fun ω ↦ ?_
      by_cases hmem : ω ∈ B
      · rw [indicator_of_mem hmem]
        simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        rw [← abs_mul]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (abs_nonneg _)
        rw [h_exit_eq, min_eq_left (le_of_lt hmem)]
        exact mul_le_mul_of_nonneg_right hlam_le (NNReal.coe_nonneg _)
      · rw [indicator_of_notMem hmem, norm_zero]
        exact mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
  rw [integral_congr_ae h_ae, integral_add hIntA hIntB, integral_indicator hA_m,
    integral_indicator hB_m, integral_const_mul, integral_const_mul,
    integral_exp_mul_driftedUpperHitTime_lt_lower hW₀ hcont₀ h0₀ hdisc ha₀x₀ hx₀u₀,
    integral_exp_mul_driftedLowerHitTime_lt_upper hW₀ hcont₀ h0₀ hdisc ha₀x₀ hx₀u₀]
  have h1 := exp_drift_factor_eq_cap (r := r) (γ := γ) (δ := δ) (σ := σ) ha hx hu
  have h2 : Real.exp (μ * (a₀ - x₀)) *
      (Real.exp (Real.sqrt (μ ^ 2 - 2 * lambdaParam r γ) * (u₀ - x₀)) -
        Real.exp (-Real.sqrt (μ ^ 2 - 2 * lambdaParam r γ) * (u₀ - x₀))) /
      (Real.exp (Real.sqrt (μ ^ 2 - 2 * lambdaParam r γ) * (u₀ - a₀)) -
        Real.exp (-Real.sqrt (μ ^ 2 - 2 * lambdaParam r γ) * (u₀ - a₀))) =
      (1 / normConstC r γ δ σ a u) *
        (a ^ (μ / σ) * u ^ (Real.sqrt (discriminant r γ δ σ) / σ) *
          x ^ charExponentNeg r γ δ σ -
        a ^ (μ / σ) * u ^ (-Real.sqrt (discriminant r γ δ σ) / σ) *
          x ^ charExponentPos r γ δ σ) := by
    have hpow : ∀ {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (e : ℝ),
        Real.exp (e * (Real.log p₁ / σ - Real.log p₂ / σ)) = p₁ ^ (e / σ) * p₂ ^ (-e / σ) :=
      fun {p₁ p₂} hp₁ hp₂ e ↦ by
        rw [show e * (Real.log p₁ / σ - Real.log p₂ / σ) =
            (e / σ) * Real.log p₁ + (-e / σ) * Real.log p₂ by ring,
          Real.exp_add, Real.rpow_def_of_pos hp₁, Real.rpow_def_of_pos hp₂,
          mul_comm (Real.log p₁), mul_comm (Real.log p₂)]
    have hpow_div : ∀ {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (e : ℝ),
        Real.exp (e * (Real.log p₁ / σ - Real.log p₂ / σ)) = (p₁ / p₂) ^ (e / σ) :=
      fun {p₁ p₂} hp₁ hp₂ e ↦ by
        rw [show e * (Real.log p₁ / σ - Real.log p₂ / σ) = Real.log (p₁ / p₂) * (e / σ) by
            rw [Real.log_div hp₁.ne' hp₂.ne']; ring,
          ← Real.rpow_def_of_pos (div_pos hp₁ hp₂)]
    set d := Real.sqrt (discriminant r γ δ σ)
    have hd_eq : Real.sqrt (μ ^ 2 - 2 * lambdaParam r γ) = d := by rw [← discriminant_def]
    have hx1 : x ^ (-μ / σ) * x ^ (-d / σ) = x ^ charExponentNeg r γ δ σ := by
      rw [← Real.rpow_add hx, charExponentNeg_def]; congr 1; ring
    have hx2 : x ^ (-μ / σ) * x ^ (d / σ) = x ^ charExponentPos r γ δ σ := by
      rw [← Real.rpow_add hx, charExponentPos_def]; congr 1; ring
    rw [hd_eq, hpow ha hx μ, hpow hu hx d, show Real.exp (-d * (u₀ - x₀)) =
        x ^ (d / σ) * u ^ (-d / σ) by
          simpa only [neg_neg, mul_comm] using hpow hu hx (-d),
      hpow_div hu ha d,
      show Real.exp (-d * (u₀ - a₀)) = (a / u) ^ (d / σ) by
        rw [hpow_div hu ha (-d), neg_div, ← inv_div a u,
          Real.inv_rpow (div_nonneg ha.le hu.le), ← Real.rpow_neg (div_nonneg ha.le hu.le),
          neg_neg],
      ← normConstC_def, one_div, div_eq_inv_mul]
    congr 1
    linear_combination (a ^ (μ / σ) * u ^ (d / σ)) * hx1 - (a ^ (μ / σ) * u ^ (-d / σ)) * hx2
  have hsq : Real.sqrt (μ ^ 2 - 2 * lambdaParam r γ) = Real.sqrt (discriminant r γ δ σ) := by
    dsimp only [μ]; rw [← discriminant_def]
  change (u - q) * _ + k * a * _ = _
  dsimp only at h1
  rw [hsq] at h2 ⊢
  rw [h1, h2, cappedContinuation_def]; dsimp only [μ]; ring

private lemma integral_exp_lowerTerminationTime {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω))
    {r γ δ σ b x : ℝ} (hb : 0 < b) (hbx : b < x) (hσ : 0 < σ)
    (hreg : 0 < δ ∧ 0 ≤ γ - r + δ ∨ δ = 0 ∧ σ ^ 2 / 2 < γ - r) :
    (∀ᵐ ω ∂P, lowerTerminationTime x r γ δ σ b W ω < ⊤) ∧
      ∫ ω, Real.exp (-rTilde r γ *
          (((lowerTerminationTime x r γ δ σ b W ω).untopD 0 : ℝ≥0) : ℝ)) ∂P =
        (x / b) ^ charExponentNeg r γ δ σ := by
  have hx : 0 < x := hb.trans hbx
  let W₀ : ℝ≥0 → Ω → ℝ := fun t ω ↦ if W 0 ω = 0 then W t ω else 0
  have hW₀ := isFilteredPreBrownianReal_zeroed_cap hW
  have hcont₀ : ∀ ω, Continuous (W₀ · ω) := fun ω ↦ by
    by_cases h : W 0 ω = 0 <;> simp [W₀, h, hcont ω, continuous_const]
  have h0₀ : ∀ ω, W₀ 0 ω = 0 := fun ω ↦ by simp only [W₀]; split_ifs with h <;> simp [h]
  let μ := driftParam r γ δ σ
  let b₀ := Real.log b / σ; let x₀ := Real.log x / σ
  have hμ : μ < 0 := driftParam_neg hσ hreg
  have hdisc : 0 < μ ^ 2 - 2 * lambdaParam r γ :=
    discriminant_def r γ δ σ ▸ discriminant_pos hσ hreg
  have hb₀x₀ : b₀ < x₀ := div_lt_div_of_pos_right (Real.log_lt_log hb hbx) hσ
  let τb := lowerTerminationTime x r γ δ σ b W
  let τb₀ := driftedLowerHitTime W₀ μ x₀ b₀
  have hW_ae : ∀ᵐ ω ∂P, ∀ t, W₀ t ω = W t ω :=
    hW.eval_zero_ae_eq_zero.mono fun ω hω t ↦ by simp [W₀, hω]
  have hlo_ae : ∀ᵐ ω ∂P, τb ω = τb₀ ω := hW_ae.mono fun ω hω ↦ by
    dsimp only [τb, τb₀]; rw [← lowerTerminationTime_eq_drifted_cap W₀ hσ hx hb]
    classical
    simp only [lowerTerminationTime_apply, hittingAfter_def, discountedStockPrice_apply,
      geometricBrownianMotion_def, hω]
  have hfin₀ : ∀ᵐ ω ∂P, τb₀ ω < ⊤ :=
    ae_driftedLowerHitTime_lt_top hW₀ hcont₀ h0₀ hμ hb₀x₀.le
  refine ⟨hlo_ae.mp (hfin₀.mono fun ω hfin hlo ↦ by change τb ω < ⊤; rw [hlo]; exact hfin), ?_⟩
  have hae : (fun ω ↦ Real.exp (-rTilde r γ *
      (((lowerTerminationTime x r γ δ σ b W ω).untopD 0 : ℝ≥0) : ℝ))) =ᵐ[P]
      fun ω ↦ Real.exp (lambdaParam r γ * (((τb₀ ω).untopD 0 : ℝ≥0) : ℝ)) :=
    hlo_ae.mono fun ω hlo ↦ by
      change Real.exp (-rTilde r γ * (((τb ω).untopD 0 : ℝ≥0) : ℝ)) = _
      rw [hlo, rTilde_eq_neg_lambdaParam, neg_neg]
  rw [integral_congr_ae hae,
    integral_exp_mul_driftedLowerHitTime hW₀ hcont₀ h0₀ hμ hdisc hb₀x₀.le]
  have hexp : (μ + Real.sqrt (μ ^ 2 - 2 * lambdaParam r γ)) * (b₀ - x₀) =
      Real.log (x / b) * charExponentNeg r γ δ σ := by
    rw [← discriminant_def, charExponentNeg_def, Real.log_div hx.ne' hb.ne']
    dsimp only [b₀, x₀, μ]; field_simp; ring
  rw [hexp, ← Real.rpow_def_of_pos (div_pos hx hb)]

/-- Expected capped-margin payoff at `downwardExerciseTime L` equals
`(L - q) * (x / L) ^ charExponentNeg r γ δ σ` when `0 < a < q < L < x`. -/
theorem integral_cappedMarginPayoff_downwardExerciseTime {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω))
    {r γ δ σ q a L k x : ℝ} (ha : 0 < a) (haq : a < q) (hqL : q < L) (hLx : L < x)
    (hσ : 0 < σ) (hreg : 0 < δ ∧ 0 ≤ γ - r + δ ∨ δ = 0 ∧ σ ^ 2 / 2 < γ - r) :
    ∫ ω, cappedMarginPayoff r γ δ σ q a L k x W (downwardExerciseTime x r γ δ σ L W) ω ∂P =
      (L - q) * (x / L) ^ charExponentNeg r γ δ σ := by
  have hL : 0 < L := (ha.trans haq).trans hqL
  obtain ⟨hfinL, hintL⟩ := integral_exp_lowerTerminationTime hW hcont hL hLx hσ hreg
  let τL := downwardExerciseTime x r γ δ σ L W
  let τa := lowerTerminationTime x r γ δ σ a W
  have hae : cappedMarginPayoff r γ δ σ q a L k x W τL =ᵐ[P] fun ω ↦
      (L - q) * Real.exp (-rTilde r γ * (((τL ω).untopD 0 : ℝ≥0) : ℝ)) := by
    filter_upwards [hW.eval_zero_ae_eq_zero, hfinL] with ω hW0 hfin
    have hS0 : discountedStockPrice x r γ δ σ W 0 ω = x := by
      simp [discountedStockPrice_apply, geometricBrownianMotion_def, hW0]
    have hS_cont := continuous_discountedStockPrice x r γ δ σ hcont ω
    have hτL_fin : hittingAfter (discountedStockPrice x r γ δ σ W) (Iic L) 0 ω < ⊤ := by
      rw [← downwardExerciseTime_apply, downwardExerciseTime_def, ← lowerTerminationTime_def]
      exact hfin
    have hSL : discountedStockPrice x r γ δ σ W ((τL ω).untopD 0) ω = L := by
      dsimp only [τL]; rw [downwardExerciseTime_apply]
      exact eq_of_hittingAfter_Iic_lt_top_cap hS_cont (hS0.symm ▸ hLx) hτL_fin
    have hlt : τL ω < τa ω := by
      have hle : τL ω ≤ τa ω := by
        rcases eq_or_ne (τa ω) ⊤ with htop | hne
        · rw [htop]; exact le_top
        · have hne' : hittingAfter (discountedStockPrice x r γ δ σ W) (Iic a) 0 ω ≠ ⊤ := by
            simpa only [τa, lowerTerminationTime_apply] using hne
          obtain ⟨t, ht, _, hSt⟩ := isClosed_Iic.exists_hittingAfter_eq hS_cont hne'
          dsimp only [τL, τa]; rw [downwardExerciseTime_apply, lowerTerminationTime_apply, ht]
          exact hittingAfter_le_of_mem bot_le (hSt.trans (haq.trans hqL).le)
      refine lt_of_le_of_ne hle fun heq ↦ ?_
      have hτa_fin : hittingAfter (discountedStockPrice x r γ δ σ W) (Iic a) 0 ω < ⊤ := by
        rw [← lowerTerminationTime_apply]; change τa ω < ⊤
        rw [← heq]; simpa only [τL, downwardExerciseTime_def, ← lowerTerminationTime_def] using hfin
      have hSa : discountedStockPrice x r γ δ σ W ((τa ω).untopD 0) ω = a := by
        dsimp only [τa]; rw [lowerTerminationTime_apply]
        exact eq_of_hittingAfter_Iic_lt_top_cap hS_cont (hS0.symm ▸ ((haq.trans hqL).trans hLx))
          hτa_fin
      linarith [congrArg
        (fun u : WithTop ℝ≥0 ↦ discountedStockPrice x r γ δ σ W (u.untopD 0) ω) heq]
    rw [cappedMarginPayoff_of_lt hlt, hSL, min_self, max_eq_left (sub_nonneg.mpr hqL.le),
      mul_comm]
  rw [integral_congr_ae hae, integral_const_mul]
  simpa only [τL, downwardExerciseTime_def, ← lowerTerminationTime_def] using
    congrArg ((L - q) * ·) hintL

/-- Expected capped-margin payoff of never exercising (`τ = ⊤`) equals
`k * a * (x / a) ^ charExponentNeg r γ δ σ` when `0 < a < x`. -/
theorem integral_cappedMarginPayoff_top {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω))
    {r γ δ σ q a L k x : ℝ} (ha : 0 < a) (hax : a < x) (hσ : 0 < σ)
    (hreg : 0 < δ ∧ 0 ≤ γ - r + δ ∨ δ = 0 ∧ σ ^ 2 / 2 < γ - r) :
    ∫ ω, cappedMarginPayoff r γ δ σ q a L k x W (fun _ ↦ ⊤) ω ∂P =
      k * a * (x / a) ^ charExponentNeg r γ δ σ := by
  obtain ⟨hfina, hinta⟩ := integral_exp_lowerTerminationTime hW hcont ha hax hσ hreg
  let τa := lowerTerminationTime x r γ δ σ a W
  have hae : cappedMarginPayoff r γ δ σ q a L k x W (fun _ ↦ ⊤) =ᵐ[P] fun ω ↦
      (k * a) * Real.exp (-rTilde r γ * (((τa ω).untopD 0 : ℝ≥0) : ℝ)) := by
    filter_upwards [hW.eval_zero_ae_eq_zero, hfina] with ω hW0 hfin
    have hS0 : discountedStockPrice x r γ δ σ W 0 ω = x := by
      simp [discountedStockPrice_apply, geometricBrownianMotion_def, hW0]
    have hτa_fin : hittingAfter (discountedStockPrice x r γ δ σ W) (Iic a) 0 ω < ⊤ := by
      simpa only [← lowerTerminationTime_apply] using hfin
    have hSa : discountedStockPrice x r γ δ σ W ((τa ω).untopD 0) ω = a := by
      dsimp only [τa]; rw [lowerTerminationTime_apply]
      exact eq_of_hittingAfter_Iic_lt_top_cap (continuous_discountedStockPrice x r γ δ σ hcont ω)
        (hS0.symm ▸ hax) hτa_fin
    have hle_top : τa ω ≤ (fun _ : Ω ↦ (⊤ : WithTop ℝ≥0)) ω := le_top
    rw [cappedMarginPayoff_of_le_of_lt_top hle_top hfin]; dsimp only
    rw [hSa]; ring
  rw [integral_congr_ae hae, integral_const_mul]
  simpa only [← mul_assoc] using congrArg ((k * a) * ·) hinta

end CappedPayoffBoundsAndExit

end Papers.arxiv_1005_1357
