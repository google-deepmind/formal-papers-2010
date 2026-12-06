module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Jean-Yves Le Boudec, "The Stationary Behaviour of Fluid
Limits of Reversible Processes is Concentrated on Stationary Points",
arXiv:1009.5021v4 (updated 2022-06-27; post-publication version of Networks and
Heterogeneous Media 8(2), 2014, pp. 529-540, http://dx.doi.org/10.3934/nhm.2013.8.529),
https://arxiv.org/abs/1009.5021. Original paper copyright (c) 2010 Jean-Yves Le Boudec,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_1009_5021.CrowdDriftBounds
public import Papers.arxiv_1009_5021.CrowdProcess

import PaperLib.NumericalAnalysis.TimeIntegration.DiscreteGronwall
import PaperLib.Probability.Martingale.ConvexComposition
import PaperLib.Probability.StochasticApproximation.MartingaleDifference
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.MarkovChain.MarkovProperty
import TauCeti.Probability.Martingale.MaximalInequality.Basic

/-!
# Martingale Concentration and Finite-Horizon Fluid Trajectory Convergence

Establishes finite-horizon sup-norm convergence in probability (Eq. (22)) of `crowdScaledPath N`
under `crowdPathMeasure` to `crowdFlow` as $N \to \infty$, proved under standard Lean axioms for
Section 5 of Jean-Yves Le Boudec (`arXiv:1009.5021v4`). Corresponds to
`ex.tex` (Section 5, Theorem 4 and Eq. (22), lines 74--121).
-/

public section

namespace Papers.arxiv_1009_5021

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal ProbabilityTheory Topology

private lemma measure_exists_abs_martingaleSum_ge_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {d : ℕ → Ω → ℝ}
    (hd : IsMartingaleDifference d ℱ μ) (hd_L2 : ∀ k, MemLp (d k) 2 μ) {v : ℝ}
    (hvar : ∀ k, ∫ ω, ‖d k ω‖ ^ 2 ∂μ ≤ v) (K : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    μ {ω | ∃ m ∈ Finset.range (K + 1), δ ≤ |martingaleSum d m ω|} ≤
      ENNReal.ofReal ((K : ℝ) * v / δ ^ 2) := by
  have hsum_L2 (m : ℕ) : MemLp (martingaleSum d m) (ENNReal.ofReal 2) μ := by
    rw [show ENNReal.ofReal 2 = (2 : ℝ≥0∞) by norm_num, show martingaleSum d m =
      weightedNoiseSum (fun _ _ ↦ (1 : ℝ)) d m from funext fun ω ↦
        (weightedNoiseSum_const_one d m ω).symm]
    exact memLp_weightedNoiseSum (fun k ↦ by simpa [one_smul] using hd_L2 k) m
  let ε_nn : ℝ≥0 := ⟨δ ^ 2, sq_nonneg δ⟩
  have hmax := (hd.martingale_martingaleSum.norm_rpow_of_memLp (p := 2) (by norm_num)
    hsum_L2).mul_measure_exists_mem_le_le (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) ε_nn
    (F := Finset.range (K + 1)) (T := K) fun _ hm ↦ Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have hset : {ω | ∃ m ∈ Finset.range (K + 1), δ ≤ |martingaleSum d m ω|} =
      {ω | ∃ m ∈ Finset.range (K + 1), (ε_nn : ℝ) ≤ ‖martingaleSum d m ω‖ ^ (2 : ℝ)} := by
    ext ω; simp only [Set.mem_ofPred_eq, Real.rpow_two, Real.norm_eq_abs]
    exact exists_congr fun _ ↦ and_congr_right fun _ ↦ (sq_le_sq₀ hδ.le (abs_nonneg _)).symm
  have hint_le : ∫ ω, ‖martingaleSum d K ω‖ ^ (2 : ℝ) ∂μ ≤ (K : ℝ) * v := by
    rw [show (fun ω ↦ ‖martingaleSum d K ω‖ ^ (2 : ℝ)) = fun ω ↦ ‖martingaleSum d K ω‖ ^ 2 from
      funext fun _ ↦ Real.rpow_two _, hd.integral_norm_martingaleSum_sq_eq hd_L2 K]
    exact (Finset.sum_le_sum fun k _ ↦ hvar k).trans_eq (by simp)
  have hδ2_pos : 0 < δ ^ 2 := sq_pos_of_pos hδ
  have hε_eq : (ε_nn : ℝ≥0∞) = ENNReal.ofReal (δ ^ 2) :=
    (ENNReal.ofReal_eq_coe_nnreal (sq_nonneg δ)).symm
  rw [← hset, hε_eq] at hmax
  have hm := mul_le_mul_of_nonneg_left (hmax.trans (ENNReal.ofReal_le_ofReal hint_le))
    (zero_le : (0 : ℝ≥0∞) ≤ (ENNReal.ofReal (δ ^ 2))⁻¹)
  rwa [ENNReal.inv_mul_cancel_left (ENNReal.ofReal_pos.mpr hδ2_pos).ne' ENNReal.ofReal_ne_top,
    ← ENNReal.ofReal_inv_of_pos hδ2_pos, ← ENNReal.ofReal_mul (inv_nonneg.mpr hδ2_pos.le),
    inv_mul_eq_div] at hm

private noncomputable def crowdClockDiff (N : ℕ+) (k : ℕ) (ξ : ℕ → ℝ) : ℝ := ξ k - (N : ℝ)⁻¹
private lemma stronglyMeasurable_crowdClockDiff (N : ℕ+) (k : ℕ) :
    StronglyMeasurable (crowdClockDiff N k) :=
  ((measurable_pi_apply k).sub measurable_const).stronglyMeasurable
private noncomputable def crowdClockFiltration (N : ℕ+) :
    Filtration ℕ (inferInstance : MeasurableSpace (ℕ → ℝ)) where
  seq | 0 => ⊥ | k + 1 => Filtration.natural _ (stronglyMeasurable_crowdClockDiff N) k
  mono' | 0, _, _ => bot_le | _ + 1, 0, h => absurd h (Nat.not_lt_zero _)
        | _ + 1, _ + 1, h => (Filtration.natural _ (stronglyMeasurable_crowdClockDiff N)).mono
            (Nat.succ_le_succ_iff.mp h)
  le' | 0 => bot_le | a + 1 => (Filtration.natural _ (stronglyMeasurable_crowdClockDiff N)).le a

private lemma measure_exists_arrivalSum_sub_ge_le (N : ℕ+) (K : ℕ) {η : ℝ} (hη : 0 < η) :
    (Measure.infinitePi fun _ : ℕ ↦ expMeasure (N : ℝ))
      {ξ | ∃ m ∈ Finset.range (K + 1), η ≤ |arrivalSum m ξ - (m : ℝ) / (N : ℝ)|} ≤
      ENNReal.ofReal ((K : ℝ) / ((N : ℝ) ^ 2 * η ^ 2)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr N.pos
  let _ : IsProbabilityMeasure (expMeasure (N : ℝ)) := isProbabilityMeasure_expMeasure hN_pos
  let μ₂ : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ expMeasure (N : ℝ)
  have hd_L2 (k : ℕ) : MemLp (crowdClockDiff N k) 2 μ₂ :=
    ((TauCeti.Probability.memLp_id_expMeasure hN_pos).comp_measurePreserving
      (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ expMeasure (N : ℝ)) k)).sub
      (memLp_const ((N : ℝ)⁻¹))
  have heval_int (k : ℕ) (g : ℝ → ℝ) (hg : Measurable g) :
      ∫ ξ, g (ξ k) ∂μ₂ = ∫ x, g x ∂expMeasure (N : ℝ) := by
    rw [← (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ expMeasure (N : ℝ)) k).map_eq,
      integral_map (measurable_pi_apply k).aemeasurable hg.aestronglyMeasurable]
  have hx1 : Integrable (fun x : ℝ ↦ x) (expMeasure (N : ℝ)) := by
    simpa only [pow_one] using TauCeti.Probability.integrable_pow_expMeasure hN_pos 1
  have hx2 := TauCeti.Probability.integrable_pow_expMeasure hN_pos 2
  have hint_zero (k : ℕ) : ∫ ξ, crowdClockDiff N k ξ ∂μ₂ = 0 := by
    change ∫ ξ, (fun x : ℝ ↦ x - (N : ℝ)⁻¹) (ξ k) ∂μ₂ = 0
    rw [heval_int k (fun x ↦ x - (N : ℝ)⁻¹) (measurable_id.sub measurable_const),
      integral_sub hx1 (integrable_const _), TauCeti.Probability.integral_id_expMeasure hN_pos,
      integral_const, smul_eq_mul, probReal_univ, one_mul, sub_self]
  have hvar_eq (k : ℕ) : ∫ ξ, ‖crowdClockDiff N k ξ‖ ^ 2 ∂μ₂ ≤ 1 / (N : ℝ) ^ 2 := by
    change ∫ ξ, (fun x : ℝ ↦ ‖x - (N : ℝ)⁻¹‖ ^ 2) (ξ k) ∂μ₂ ≤ 1 / (N : ℝ) ^ 2
    have hi1 : Integrable (fun x : ℝ ↦ 2 * (N : ℝ)⁻¹ * x) (expMeasure (N : ℝ)) := hx1.const_mul _
    have hi12 : Integrable (fun x : ℝ ↦ x ^ 2 - 2 * (N : ℝ)⁻¹ * x) _ := hx2.sub hi1
    rw [heval_int k (fun x ↦ ‖x - (N : ℝ)⁻¹‖ ^ 2)
        ((measurable_id.sub measurable_const).norm.pow_const 2),
      show (fun x : ℝ ↦ ‖x - (N : ℝ)⁻¹‖ ^ 2) = fun x ↦ (x ^ 2 - 2 * (N : ℝ)⁻¹ * x) +
        ((N : ℝ)⁻¹) ^ 2 from funext fun x ↦ by rw [Real.norm_eq_abs, sq_abs]; ring,
      integral_add hi12 (integrable_const _), integral_sub hx2 hi1,
      TauCeti.Probability.integral_sq_expMeasure hN_pos, integral_const_mul,
      TauCeti.Probability.integral_id_expMeasure hN_pos, integral_const, smul_eq_mul,
      probReal_univ, one_mul]
    exact le_of_eq (by field_simp [hN_pos.ne']; ring)
  have hind : iIndepFun (crowdClockDiff N) μ₂ := (iIndepFun_infinitePi
    (P := fun _ : ℕ ↦ expMeasure (N : ℝ)) (X := fun _ x ↦ x) (fun _ ↦ measurable_id)).comp
    (fun _ x ↦ x - (N : ℝ)⁻¹) (fun _ ↦ measurable_id.sub measurable_const)
  have hd : IsMartingaleDifference (crowdClockDiff N) (crowdClockFiltration N) μ₂ := by
    rw [isMartingaleDifference_iff]
    refine ⟨fun k ↦ Filtration.stronglyAdapted_natural (stronglyMeasurable_crowdClockDiff N) k,
      fun k ↦ (hd_L2 k).integrable one_le_two, ?_⟩; rintro (_ | j)
    · change μ₂[crowdClockDiff N 0 | (⊥ : MeasurableSpace (ℕ → ℝ))] =ᵐ[μ₂] 0
      rw [condExp_bot, hint_zero 0]; rfl
    · filter_upwards [hind.condExp_natural_ae_eq_of_lt (stronglyMeasurable_crowdClockDiff N)
        (Nat.lt_succ_self j)] with ξ hξ
      change μ₂[crowdClockDiff N (j + 1) |
        Filtration.natural (crowdClockDiff N) (stronglyMeasurable_crowdClockDiff N) j] ξ = 0
      rw [hξ, hint_zero (j + 1)]
  have hms (m : ℕ) (ξ : ℕ → ℝ) :
      arrivalSum m ξ - (m : ℝ) / (N : ℝ) = martingaleSum (crowdClockDiff N) m ξ := by
    rw [martingaleSum_def, arrivalSum_def]; dsimp only [crowdClockDiff]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, div_eq_mul_inv]
  simp_rw [hms]
  exact (measure_exists_abs_martingaleSum_ge_le hd hd_L2 hvar_eq K hη).trans_eq (by congr 1; ring)

section ChainMartingale
variable {V : Type*} [Fintype V]

private noncomputable def crowdMartingaleDiff (G : SimpleGraph V) (s : ℝ) (N : ℕ+) (i : V)
    (k : ℕ) (Z : ℕ → CrowdConfig V N) : ℝ :=
  (scaleConfig V N (Z (k + 1))).1 i - (scaleConfig V N (Z k)).1 i -
    (N : ℝ)⁻¹ * crowdDriftApprox G s N (scaleConfig V N (Z k)).1 i
private lemma norm_crowdDrift_sub_le {G : SimpleGraph V} {s : ℝ} (hs : 0 ≤ s) (x y : Simplex V) :
    ‖crowdDrift G s x.1 - crowdDrift G s y.1‖ ≤
      ((1 + (Fintype.card V : ℝ)) * (1 + s)) * ‖x.1 - y.1‖ := by
  have hlip := (lipschitzWith_crowdClampedDrift G hs).dist_le_mul x.1 y.1
  rw [dist_eq_norm, dist_eq_norm, crowdClampedDrift_eq_crowdDrift G s x.2.1 (simplex_le_one V x),
    crowdClampedDrift_eq_crowdDrift G s y.2.1 (simplex_le_one V y)] at hlip; exact hlip

private lemma norm_crowdFlow_euler_step_le [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected)
    {s : ℝ} (hs : 0 ≤ s) (y : Simplex V) {t₀ h : ℝ} (ht₀ : 0 ≤ t₀) (hh : 0 ≤ h) :
    ‖(crowdFlow hG hs (t₀ + h) y).1 - (crowdFlow hG hs t₀ y).1 -
        h • crowdDrift G s (crowdFlow hG hs t₀ y).1‖ ≤
      ((1 + (Fintype.card V : ℝ)) * (1 + s)) * (1 + (Fintype.card V : ℝ)) * h ^ 2 := by
  let B : ℝ := 1 + (Fintype.card V : ℝ); let L : ℝ := B * (1 + s)
  let v₀ : V → ℝ := crowdDrift G s (crowdFlow hG hs t₀ y).1
  let g (r : ℝ) : V → ℝ := (crowdFlow hG hs r y).1 - (r - t₀) • v₀
  have hderiv (r : ℝ) (hr : r ∈ Set.Icc t₀ (t₀ + h)) :
      HasDerivWithinAt g (crowdDrift G s (crowdFlow hG hs r y).1 - v₀)
        (Set.Icc t₀ (t₀ + h)) r := by
    have hdf : HasDerivWithinAt (fun u ↦ (crowdFlow hG hs u y).1)
        (crowdDrift G s (crowdFlow hG hs r y).1) (Set.Icc t₀ (t₀ + h)) r := by
      rcases eq_or_lt_of_le hr.1 with rfl | hlt
      · exact (hasDerivWithinAt_crowdFlow_val hG hs y ht₀).mono Set.Icc_subset_Ici_self
      · exact (hasDerivAt_crowdFlow_val hG hs y (ht₀.trans_lt hlt)).hasDerivWithinAt
    have hd := ((hasDerivAt_id' r).sub_const t₀).smul_const v₀
    rw [one_smul] at hd; exact hdf.sub hd.hasDerivWithinAt
  have hbound (r : ℝ) (hr : r ∈ Set.Icc t₀ (t₀ + h)) :
      ‖crowdDrift G s (crowdFlow hG hs r y).1 - v₀‖ ≤ L * B * h := by
    have habs : |r - t₀| ≤ h := by rw [abs_of_nonneg (sub_nonneg.mpr hr.1)]; linarith [hr.2]
    exact (norm_crowdDrift_sub_le hs (crowdFlow hG hs r y) (crowdFlow hG hs t₀ y)).trans
      ((mul_le_mul_of_nonneg_left ((norm_crowdFlow_sub_le hG hs y (ht₀.trans hr.1) ht₀).trans
        (mul_le_mul_of_nonneg_left habs (by positivity))) (by positivity)).trans_eq
        (mul_assoc L B h).symm)
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
    (convex_Icc t₀ (t₀ + h)) ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩
  have hg_diff : g (t₀ + h) - g t₀ =
      (crowdFlow hG hs (t₀ + h) y).1 - (crowdFlow hG hs t₀ y).1 - h • v₀ := by
    dsimp only [g]; rw [sub_self, zero_smul, sub_zero, add_sub_cancel_left]; abel
  rw [hg_diff, add_sub_cancel_left, Real.norm_of_nonneg hh] at hmv; exact hmv.trans_eq (by ring)

/-- Finite-horizon trajectory sup-norm error
$\sup_{t \in [0, T]} \|Y^N(t, \omega) - \varphi_t(y_0)\|_\infty$ between `crowdScaledPath N ω` and
`crowdFlow hG hs · y₀`. -/
noncomputable def crowdSupNormError [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected)
    {s : ℝ} (hs : 0 ≤ s) (N : ℕ+) (y₀ : Simplex V) (T : ℝ≥0) (ω : CrowdSampleSpace V N) : ℝ :=
  sSup ((fun t : ℝ≥0 ↦ ‖(crowdScaledPath N ω t).1 - (crowdFlow hG hs (t : ℝ) y₀).1‖) ''
    Set.Icc 0 T)

/-- Unfolding identity for `crowdSupNormError`. -/
theorem crowdSupNormError_def [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected)
    {s : ℝ} (hs : 0 ≤ s) (N : ℕ+) (y₀ : Simplex V) (T : ℝ≥0) (ω : CrowdSampleSpace V N) :
    crowdSupNormError hG hs N y₀ T ω =
      sSup ((fun t : ℝ≥0 ↦ ‖(crowdScaledPath N ω t).1 - (crowdFlow hG hs (t : ℝ) y₀).1‖) ''
        Set.Icc 0 T) := by rfl

/-- The image set defining `crowdSupNormError` is bounded above by `2`. -/
theorem bddAbove_crowdSupNormError_image [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected)
    {s : ℝ} (hs : 0 ≤ s) (N : ℕ+) (y₀ : Simplex V) (T : ℝ≥0) (ω : CrowdSampleSpace V N) :
    BddAbove ((fun t : ℝ≥0 ↦ ‖(crowdScaledPath N ω t).1 - (crowdFlow hG hs (t : ℝ) y₀).1‖) ''
      Set.Icc 0 T) := by
  refine ⟨2, ?_⟩; rintro _ ⟨t, _, rfl⟩
  refine (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ ?_
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [(crowdScaledPath N ω t).2.1 i,
      simplex_le_one V (crowdFlow hG hs (t : ℝ) y₀) i],
    by linarith [simplex_le_one V (crowdScaledPath N ω t) i, (crowdFlow hG hs (t : ℝ) y₀).2.1 i]⟩

/-- Every point evaluation on `[0, T]` is bounded above by `crowdSupNormError`. -/
theorem le_crowdSupNormError [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected)
    {s : ℝ} (hs : 0 ≤ s) (N : ℕ+) (y₀ : Simplex V) (T : ℝ≥0) (ω : CrowdSampleSpace V N)
    {t : ℝ≥0} (ht : t ∈ Set.Icc 0 T) :
    ‖(crowdScaledPath N ω t).1 - (crowdFlow hG hs (t : ℝ) y₀).1‖ ≤
      crowdSupNormError hG hs N y₀ T ω :=
  le_csSup (bddAbove_crowdSupNormError_image hG hs N y₀ T ω) ⟨t, ht, rfl⟩

/-- `crowdSupNormError` is always nonnegative. -/
theorem crowdSupNormError_nonneg [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected)
    {s : ℝ} (hs : 0 ≤ s) (N : ℕ+) (y₀ : Simplex V) (T : ℝ≥0) (ω : CrowdSampleSpace V N) :
    0 ≤ crowdSupNormError hG hs N y₀ T ω :=
  (norm_nonneg _).trans (le_crowdSupNormError hG hs N y₀ T ω ⟨le_rfl, zero_le⟩)

/-- Upper-bound characterization of `crowdSupNormError` over `t ∈ Set.Icc 0 T`. -/
theorem crowdSupNormError_le_iff [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected)
    {s : ℝ} (hs : 0 ≤ s) (N : ℕ+) (y₀ : Simplex V) (T : ℝ≥0) (ω : CrowdSampleSpace V N) {ε : ℝ} :
    crowdSupNormError hG hs N y₀ T ω ≤ ε ↔
      ∀ t ∈ Set.Icc 0 T, ‖(crowdScaledPath N ω t).1 - (crowdFlow hG hs (t : ℝ) y₀).1‖ ≤ ε := by
  rw [crowdSupNormError_def, csSup_le_iff (bddAbove_crowdSupNormError_image hG hs N y₀ T ω)
    ((Set.nonempty_Icc.mpr zero_le).image _)]; simp

/-- Borel measurability of `crowdSupNormError hG hs N y₀ T` on `CrowdSampleSpace V N`, proved by
right-continuity of the càdlàg error trajectory over rationals in `[0, T]` plus `T`. -/
theorem measurable_crowdSupNormError [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected)
    {s : ℝ} (hs : 0 ≤ s) (N : ℕ+) (y₀ : Simplex V) (T : ℝ≥0) :
    Measurable (crowdSupNormError hG hs N y₀ T) := by
  let φ (t : ℝ≥0) (ω : CrowdSampleSpace V N) : ℝ :=
    ‖(crowdScaledPath N ω t).1 - (crowdFlow hG hs (t : ℝ) y₀).1‖
  have hφ_meas (t : ℝ≥0) : Measurable (φ t) := ((continuous_subtype_val.measurable.comp
    (SkorokhodSpace.measurable_comp_eval_of_secondCountable
      (measurable_crowdScaledPath (V := V) N) t)).sub measurable_const).norm
  refine measurable_of_Iic fun r ↦ ?_
  have hset : crowdSupNormError hG hs N y₀ T ⁻¹' Set.Iic r =
      {ω | φ T ω ≤ r} ∩ ⋂ (q : ℚ) (hq0 : (0 : ℝ) ≤ (q : ℝ)) (_ : (q : ℝ) ≤ (T : ℝ)),
        {ω | φ ⟨(q : ℝ), hq0⟩ ω ≤ r} := by
    ext ω; simp only [Set.mem_preimage, Set.mem_Iic, crowdSupNormError_le_iff, Set.mem_inter_iff,
      Set.mem_ofPred_eq, Set.mem_iInter]
    refine ⟨fun h ↦ ⟨h T ⟨zero_le, le_rfl⟩, fun q hq0 hqT ↦
      h ⟨(q : ℝ), hq0⟩ ⟨zero_le, NNReal.coe_le_coe.mp hqT⟩⟩, fun ⟨hT, hQ⟩ t ht ↦ ?_⟩
    rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
    · exact hT
    · by_contra! hgt
      have hrc1 : Tendsto (fun u : ℝ≥0 ↦ (crowdScaledPath N ω u).1) (𝓝[>] t)
          (𝓝 (crowdScaledPath N ω t).1) :=
        (continuous_subtype_val.tendsto _).comp ((crowdScaledPath N ω).isCadlag.1 t)
      have hrc2 : Tendsto (fun u : ℝ≥0 ↦ (crowdFlow hG hs (u : ℝ) y₀).1) (𝓝[>] t)
          (𝓝 (crowdFlow hG hs (t : ℝ) y₀).1) := tendsto_nhdsWithin_of_tendsto_nhds
        (((continuous_crowdFlow_time hG hs y₀).comp NNReal.continuous_coe).tendsto t)
      obtain ⟨U, hUo, htU, hUsub⟩ := mem_nhdsWithin.mp ((hrc1.sub hrc2).norm (Ioi_mem_nhds hgt))
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hUo t htU
      obtain ⟨q, hqt, hqb⟩ := exists_rat_btwn
        (lt_min (NNReal.coe_lt_coe.mpr ht_lt) (show (t : ℝ) < (t : ℝ) + δ / 2 by linarith))
      have hq0 : (0 : ℝ) ≤ (q : ℝ) := (NNReal.coe_nonneg t).trans hqt.le
      have hqT : (q : ℝ) ≤ (T : ℝ) := hqb.le.trans (min_le_left _ _)
      let uq : ℝ≥0 := ⟨(q : ℝ), hq0⟩
      have huq_ball : uq ∈ Metric.ball t δ := by
        rw [Metric.mem_ball, NNReal.dist_eq]; change |(q : ℝ) - (t : ℝ)| < δ
        rw [abs_of_pos (sub_pos.mpr hqt)]
        linarith [hqb.trans_le (min_le_right (T : ℝ) ((t : ℝ) + δ / 2))]
      exact (not_lt_of_ge (hQ q hq0 hqT)) (hUsub ⟨hball huq_ball, NNReal.coe_lt_coe.mp hqt⟩)
  rw [hset]; exact (measurableSet_le (hφ_meas T) measurable_const).inter
    (MeasurableSet.iInter fun q ↦ MeasurableSet.iInter fun hq0 ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_le (hφ_meas ⟨(q : ℝ), hq0⟩) measurable_const)

section DecidableChain
variable [DecidableEq V]

private lemma abs_apply_le_sum {N : ℕ+} (g : CrowdConfig V N → CrowdConfig V N → ℝ)
    (a b : CrowdConfig V N) : |g a b| ≤ ∑ a', ∑ b', |g a' b'| :=
  (Finset.single_le_sum (f := fun b' ↦ |g a b'|) (fun _ _ ↦ abs_nonneg _)
    (Finset.mem_univ b)).trans (Finset.single_le_sum
      (f := fun a' ↦ ∑ b' : CrowdConfig V N, |g a' b'|)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ a))

/-- Exact one-step coordinate drift of the uniformized discrete Markov chain from `n`. -/
theorem sum_crowdUnifMatrix_scaleConfig_sub [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected)
    (s : ℝ) (N : ℕ+) (n : CrowdConfig V N) (i : V) :
    ∑ n' : CrowdConfig V N, crowdUnifMatrix G (crowdChatRate s N) N n n' *
        ((scaleConfig V N n').1 i - (scaleConfig V N n).1 i) =
      (N : ℝ)⁻¹ * crowdDriftApprox G s N (scaleConfig V N n).1 i := by
  let c : ℝ := crowdChatRate s N
  have hoff (n' : CrowdConfig V N) : crowdUnifMatrix G c N n n' *
      ((scaleConfig V N n').1 i - (scaleConfig V N n).1 i) = (N : ℝ)⁻¹ *
      (crowdJumpRate G c N n n' * ((scaleConfig V N n').1 i - (scaleConfig V N n).1 i)) := by
    if hne : n = n' then subst hne; simp else rw [crowdUnifMatrix_of_ne G c N hne, mul_assoc]
  rw [Finset.sum_congr rfl fun n' _ ↦ hoff n', ← Finset.mul_sum]; congr 1
  rw [sum_crowdJumpRate_mul G c N n fun n' ↦ (scaleConfig V N n').1 i - (scaleConfig V N n).1 i]
  have hterm (a b : V) :
      (if h : a ≠ b ∧ 1 ≤ n.1 a then (n.1 a : ℝ) * crowdDepRate c (n.1 a) * routingMatrix G a b *
        ((scaleConfig V N (moveConfig n h.1 h.2)).1 i - (scaleConfig V N n).1 i) else 0) =
      (if a = i then -((n.1 a : ℝ) / (N : ℝ) * crowdDepRate c (n.1 a) * routingMatrix G a b)
        else 0) +
      (if b = i then (n.1 a : ℝ) / (N : ℝ) * crowdDepRate c (n.1 a) * routingMatrix G a b
        else 0) := by
    by_cases h : a ≠ b ∧ 1 ≤ n.1 a
    · rw [dite_eq_left_of_eq_true (eq_true h)]; by_cases hai : a = i
      · subst hai; have hbi : b ≠ a := h.1.symm
        rw [scaleConfig_apply, scaleConfig_apply, moveConfig_apply_left, Nat.cast_sub h.2,
          Nat.cast_one]; simp only [↓reduceIte, hbi]; ring
      · by_cases hbi : b = i
        · subst hbi; rw [scaleConfig_apply, scaleConfig_apply, moveConfig_apply_right,
            Nat.cast_add, Nat.cast_one]; simp only [hai, ↓reduceIte]; ring
        · rw [scaleConfig_apply, scaleConfig_apply,
            moveConfig_apply_of_ne n h.1 h.2 (Ne.symm hai) (Ne.symm hbi)]
          simp only [hai, hbi, ↓reduceIte]; ring
    · rw [dite_eq_right_of_eq_false (eq_false h)]; by_cases hab : a = b
      · subst hab; simp [routingMatrix_diag]
      · have : ¬ 1 ≤ n.1 a := fun ha ↦ h ⟨hab, ha⟩; simp [show n.1 a = 0 by omega]
  simp_rw [hterm, Finset.sum_add_distrib]
  have hleft : ∑ a : V, ∑ b : V, (if a = i then
        -((n.1 a : ℝ) / (N : ℝ) * crowdDepRate c (n.1 a) * routingMatrix G a b) else 0) =
      -((n.1 i : ℝ) / (N : ℝ) * crowdDepRate c (n.1 i)) := by
    rw [Finset.sum_eq_single i (fun a _ hai ↦ by simp [hai]) (by simp)]; simp only [↓reduceIte]
    rw [Finset.sum_neg_distrib, ← Finset.mul_sum, sum_routingMatrix_row hG i, mul_one]
  have hright : ∑ a : V, ∑ b : V, (if b = i then
        (n.1 a : ℝ) / (N : ℝ) * crowdDepRate c (n.1 a) * routingMatrix G a b else 0) =
      ∑ a : V, (n.1 a : ℝ) / (N : ℝ) * crowdDepRate c (n.1 a) * routingMatrix G a i :=
    Finset.sum_congr rfl fun a _ ↦ by
      rw [Finset.sum_eq_single i (fun b _ hbi ↦ by simp [hbi]) (by simp)]; simp
  rw [hleft, hright, crowdDriftApprox_of_scaleConfig]

private lemma condExp_pair_crowdUnif [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected)
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (N : ℕ+) (n₀ : CrowdConfig V N)
    (g : CrowdConfig V N → CrowdConfig V N → ℝ) (k : ℕ) :
    (TauCeti.Probability.markovChainLaw (Measure.dirac n₀) (crowdUnifKernel hG hc0 hc1 N))[
      fun Z ↦ g (Z k) (Z (k + 1)) | Filtration.piLE k] =ᵐ[
      TauCeti.Probability.markovChainLaw (Measure.dirac n₀) (crowdUnifKernel hG hc0 hc1 N)]
      fun Z ↦ ∑ n' : CrowdConfig V N, crowdUnifMatrix G c N (Z k) n' * g (Z k) n' := by
  let κ := crowdUnifKernel hG hc0 hc1 N; let f (Y : ℕ → CrowdConfig V N) : ℝ := g (Y 0) (Y 1)
  have hpair : Measurable (fun Y : ℕ → CrowdConfig V N ↦ (Y 0, Y 1)) :=
    (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
  have hint : Integrable f
      (TauCeti.Probability.markovChainLaw ((κ ^ k : Kernel _ _) ∘ₘ Measure.dirac n₀) κ) :=
    Integrable.of_bound ((Measurable.of_discrete (f := fun p : _ × _ ↦ g p.1 p.2)).comp
      hpair).aestronglyMeasurable (∑ a, ∑ b, |g a b|)
      (Filter.Eventually.of_forall fun Y ↦ by
        rw [Real.norm_eq_abs]; exact abs_apply_le_sum g (Y 0) (Y 1))
  rw [show (fun Z : ℕ → CrowdConfig V N ↦ g (Z k) (Z (k + 1))) =
      fun Z ↦ f ((TauCeti.Probability.shift (CrowdConfig V N))^[k] Z) from by
    ext Z; simp only [f, TauCeti.Probability.shift_iterate_apply, zero_add, Nat.add_comm 1 k]]
  filter_upwards [Measure.condExp_shift_iterate_markovChainLaw (ν := Measure.dirac n₀) (κ := κ) k
    hint] with Z hZ
  rw [hZ]; let Pz := TauCeti.Probability.markovChainLaw (Measure.dirac (Z k)) κ
  have hae0 : ∀ᵐ Y ∂Pz, f Y = g (Z k) (Y 1) := by
    filter_upwards [TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero (κ := κ) (Z k)]
      with Y hY; dsimp only [f]; rw [hY]
  have hmap1 : Pz.map (fun Y : ℕ → CrowdConfig V N ↦ Y 1) = κ (Z k) := by
    dsimp only [Pz]; rw [← Kernel.markovChainKernel_apply,
      ← Kernel.map_apply _ (measurable_pi_apply 1), Kernel.markovChainKernel_map_eval, pow_one]
  rw [integral_congr_ae hae0, ← integral_map (measurable_pi_apply 1).aemeasurable
      (Measurable.of_discrete (f := g (Z k))).aestronglyMeasurable,
    hmap1, integral_fintype Integrable.of_finite]
  exact Finset.sum_congr rfl fun n' _ ↦ by
    rw [smul_eq_mul, measureReal_def, crowdUnifKernel_apply_singleton]

private lemma measure_exists_crowdMartingaleDiff_ge_le [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) {s : ℝ} (hs : 0 ≤ s) (N : ℕ+) (n₀ : CrowdConfig V N) (K : ℕ)
    {δ : ℝ} (hδ : 0 < δ) :
    Kernel.markovChainKernel
      (crowdUnifKernel hG (crowdChatRate_nonneg hs N) (crowdChatRate_lt_one N).le N) n₀
      {Z | ∃ m ∈ Finset.range (K + 1), ∃ i : V,
        δ ≤ |martingaleSum (crowdMartingaleDiff G s N i) m Z|} ≤
      ENNReal.ofReal ((Fintype.card V : ℝ) * (K : ℝ) / ((N : ℝ) ^ 2 * δ ^ 2)) := by
  have hc0 := crowdChatRate_nonneg hs N; have hc1 := (crowdChatRate_lt_one (s := s) N).le
  have hst := isStochasticMatrix_crowdUnifMatrix hG hc0 hc1 N
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr N.pos
  let P := TauCeti.Probability.markovChainLaw (Measure.dirac n₀) (crowdUnifKernel hG hc0 hc1 N)
  rw [Kernel.markovChainKernel_apply]
  have hcoord (i : V) : P {Z | ∃ m ∈ Finset.range (K + 1),
        δ ≤ |martingaleSum (crowdMartingaleDiff G s N i) m Z|} ≤
      ENNReal.ofReal ((K : ℝ) / ((N : ℝ) ^ 2 * δ ^ 2)) := by
    let g (a b : CrowdConfig V N) : ℝ := (scaleConfig V N b).1 i - (scaleConfig V N a).1 i -
      (N : ℝ)⁻¹ * crowdDriftApprox G s N (scaleConfig V N a).1 i
    have hadp : ∀ m : ℕ, Measurable[Filtration.piLE m] (fun Z : ℕ → CrowdConfig V N ↦ Z m) :=
      Filtration.adapted_piLE
    have hsm (k : ℕ) : StronglyMeasurable[Filtration.piLE (k + 1)]
        (crowdMartingaleDiff G s N i k) :=
      ((Measurable.of_discrete (f := fun p : _ × _ ↦ g p.1 p.2)).comp
        (((hadp k).mono (Filtration.piLE.mono (Nat.le_succ k)) le_rfl).prodMk
          (hadp (k + 1)))).stronglyMeasurable
    have hd_L2 (k : ℕ) : MemLp (crowdMartingaleDiff G s N i k) 2 P :=
      MemLp.of_bound ((hsm k).measurable.mono (Filtration.piLE.le _) le_rfl).aestronglyMeasurable
        (∑ a, ∑ b, |g a b|) (Filter.Eventually.of_forall fun Z ↦ by
          rw [Real.norm_eq_abs]; exact abs_apply_le_sum g (Z k) (Z (k + 1)))
    have hd : IsMartingaleDifference (crowdMartingaleDiff G s N i) Filtration.piLE P := by
      rw [isMartingaleDifference_iff]
      refine ⟨hsm, fun k ↦ (hd_L2 k).integrable one_le_two, fun k ↦ ?_⟩
      filter_upwards [condExp_pair_crowdUnif hG hc0 hc1 N n₀ g k] with Z hZ
      change P[fun Z' ↦ g (Z' k) (Z' (k + 1)) | Filtration.piLE k] Z = 0
      rw [hZ, show (∑ n', crowdUnifMatrix G (crowdChatRate s N) N (Z k) n' * g (Z k) n') =
        (∑ n', crowdUnifMatrix G (crowdChatRate s N) N (Z k) n' *
          ((scaleConfig V N n').1 i - (scaleConfig V N (Z k)).1 i)) -
        (∑ n', crowdUnifMatrix G (crowdChatRate s N) N (Z k) n') *
          ((N : ℝ)⁻¹ * crowdDriftApprox G s N (scaleConfig V N (Z k)).1 i) by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ mul_sub _ _ _,
        sum_crowdUnifMatrix_scaleConfig_sub hG s N (Z k) i, hst.row_sum (Z k), one_mul, sub_self]
    have hvar (k : ℕ) : ∫ Z, ‖crowdMartingaleDiff G s N i k Z‖ ^ 2 ∂P ≤ 1 / (N : ℝ) ^ 2 := by
      let g2 (a b : CrowdConfig V N) : ℝ := ‖g a b‖ ^ 2
      change ∫ Z, g2 (Z k) (Z (k + 1)) ∂P ≤ 1 / (N : ℝ) ^ 2
      rw [← integral_condExp (Filtration.piLE.le k),
        integral_congr_ae (condExp_pair_crowdUnif hG hc0 hc1 N n₀ g2 k)]
      let rowSum (n : CrowdConfig V N) : ℝ :=
        ∑ n' : CrowdConfig V N, crowdUnifMatrix G (crowdChatRate s N) N n n' * g2 n n'
      have hstep (n : CrowdConfig V N) : rowSum n ≤ 1 / (N : ℝ) ^ 2 := by
        let p (n' : CrowdConfig V N) : ℝ := crowdUnifMatrix G (crowdChatRate s N) N n n'
        let Δ (n' : CrowdConfig V N) : ℝ := (scaleConfig V N n').1 i - (scaleConfig V N n).1 i
        let μn : ℝ := (N : ℝ)⁻¹ * crowdDriftApprox G s N (scaleConfig V N n).1 i
        have hvar_id : rowSum n = (∑ n', p n' * Δ n' ^ 2) - μn ^ 2 := by
          have h1 : rowSum n = (∑ n', p n' * Δ n' ^ 2) - 2 * μn * (∑ n', p n' * Δ n') +
              (∑ n', p n') * μn ^ 2 := by
            simp only [rowSum, g2, g, Real.norm_eq_abs, sq_abs]
            rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib,
              ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only [p, Δ, μn]; ring
          rw [h1, show ∑ n', p n' * Δ n' = μn from sum_crowdUnifMatrix_scaleConfig_sub hG s N n i,
            show (∑ n', p n') = 1 from hst.row_sum n]; ring
        have hterm (n' : CrowdConfig V N) : p n' * Δ n' ^ 2 ≤ p n' * (1 / (N : ℝ) ^ 2) := by
          by_cases hne : n = n'
          · subst hne; simp only [Δ, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
              zero_pow, mul_zero]; exact mul_nonneg (hst.nonneg n n) (by positivity)
          · by_cases hmov : ∃ a b : V, ∃ (hab : a ≠ b) (ha : 1 ≤ n.1 a), n' = moveConfig n hab ha
            · obtain ⟨a, b, hab, ha, rfl⟩ := hmov
              have hc := norm_le_pi_norm
                ((scaleConfig V N (moveConfig n hab ha)).1 - (scaleConfig V N n).1) i
              rw [Pi.sub_apply, Real.norm_eq_abs, norm_scaleConfig_moveConfig_sub n hab ha] at hc
              refine mul_le_mul_of_nonneg_left ?_ (hst.nonneg n _)
              rw [← sq_abs]; exact ((sq_le_sq₀ (abs_nonneg _)
                (one_div_nonneg.mpr hN_pos.le)).mpr hc).trans_eq (by rw [div_pow, one_pow])
            · push Not at hmov; dsimp only [p]; rw [crowdUnifMatrix_of_ne G _ N hne,
                crowdJumpRate_eq_zero_of_not_move G _ N fun a b hab ha ↦ hmov a b hab ha]; simp
        exact (hvar_id.trans_le (sub_le_self _ (sq_nonneg μn))).trans
          ((Finset.sum_le_sum fun n' _ ↦ hterm n').trans_eq <| by
            rw [← Finset.sum_mul, show (∑ n', p n') = 1 from hst.row_sum n, one_mul])
      have hint_rhs : Integrable (fun Z : ℕ → CrowdConfig V N ↦ rowSum (Z k)) P :=
        Integrable.of_bound ((Measurable.of_discrete (f := rowSum)).comp
          (measurable_pi_apply k)).aestronglyMeasurable
          (1 / (N : ℝ) ^ 2) (Filter.Eventually.of_forall fun Z ↦ by
            rw [Real.norm_of_nonneg (Finset.sum_nonneg fun n' _ ↦
              mul_nonneg (hst.nonneg (Z k) n') (sq_nonneg _))]; exact hstep (Z k))
      exact (integral_mono hint_rhs (integrable_const _) fun Z ↦ hstep (Z k)).trans_eq (by simp)
    exact (measure_exists_abs_martingaleSum_ge_le hd hd_L2 hvar K hδ).trans_eq (by congr 1; ring)
  refine (measure_mono (t := ⋃ i : V, {Z | ∃ m ∈ Finset.range (K + 1),
      δ ≤ |martingaleSum (crowdMartingaleDiff G s N i) m Z|})
    fun Z hZ ↦ by obtain ⟨m, hm, i, hi⟩ := hZ; exact Set.mem_iUnion.mpr ⟨i, m, hm, hi⟩).trans
    ((measure_iUnion_fintype_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ hcoord i).trans_eq ?_))
  rw [Finset.sum_const, Finset.card_univ, ← ENNReal.ofReal_nsmul, nsmul_eq_mul]; congr 1; ring
end DecidableChain

private lemma tendsto_crowdSupNormError_prob_of_tendsto [Nontrivial V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) {s : ℝ} (hs : 0 ≤ s) {α : Type*} {l : Filter α}
    {Nseq : α → ℕ+} (hNseq : Tendsto Nseq l atTop) (n₀ : ∀ a : α, CrowdConfig V (Nseq a))
    {y₀ : Simplex V} (hy₀ : Tendsto (fun a : α ↦ scaleConfig V (Nseq a) (n₀ a)) l (𝓝 y₀))
    (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun a : α ↦ crowdPathMeasure hG (crowdChatRate_nonneg hs (Nseq a))
      (crowdChatRate_lt_one (Nseq a)).le (Nseq a) (n₀ a)
      {ω | ε < crowdSupNormError hG hs (Nseq a) y₀ T ω}) l (𝓝 0) := by
  let B : ℝ := 1 + (Fintype.card V : ℝ); let L : ℝ := B * (1 + s)
  let ET : ℝ := Real.exp (L * ((T : ℝ) + 2)); have hET_pos : 0 < ET := Real.exp_pos _
  have hB_pos : 0 < B := add_pos_of_pos_of_nonneg one_pos (Nat.cast_nonneg _)
  let δ : ℝ := ε / (4 * ET); let η : ℝ := min (1 / 2) (ε / (4 * B))
  have hδ_pos : 0 < δ := div_pos hε (mul_pos (by norm_num) hET_pos)
  have hη_pos : 0 < η := lt_min (by norm_num) (div_pos hε (mul_pos (by norm_num) hB_pos))
  have hBη_le : B * η ≤ ε / 4 :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hB_pos.le).trans_eq (by field_simp [hB_pos.ne'])
  have hδ_ET : δ * ET = ε / 4 := by dsimp only [δ]; field_simp [hET_pos.ne']
  have hN_real : Tendsto (fun a : α ↦ ((Nseq a : ℕ) : ℝ)) l atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_PNat_val_atTop_atTop.comp hNseq)
  have hinv0 : Tendsto (fun a : α ↦ (1 : ℝ) / (Nseq a : ℝ)) l (𝓝 0) :=
    tendsto_const_nhds.div_atTop hN_real
  let remSeq (a : α) : ℝ := (((T : ℝ) + 2) * (B * crowdErrorBound s (Nseq a)) +
    ((T : ℝ) + 2) * (L * B) * ((1 : ℝ) / (Nseq a : ℝ))) * ET + B * ((1 : ℝ) / (Nseq a : ℝ)) +
    dist (scaleConfig V (Nseq a) (n₀ a)) y₀ * Real.exp (L * (T : ℝ))
  have hrem0 : Tendsto remSeq l (𝓝 0) := by
    simpa [remSeq, add_assoc] using
      (((((tendsto_crowdErrorBound_zero hs).comp hNseq).const_mul B).const_mul ((T : ℝ) + 2)).add
      (hinv0.const_mul (((T : ℝ) + 2) * (L * B)))).mul_const ET |>.add ((hinv0.const_mul B).add
        ((tendsto_iff_dist_tendsto_zero.mp hy₀).mul_const (Real.exp (L * (T : ℝ)))))
  let C_tail : ℝ := ((T : ℝ) + 2) * ((Fintype.card V : ℝ) / δ ^ 2 + 1 / η ^ 2)
  let upper (a : α) : ℝ≥0∞ := ENNReal.ofReal (C_tail * ((1 : ℝ) / (Nseq a : ℝ)))
  have hupper0 : Tendsto upper l (𝓝 0) := by
    simpa only [upper, Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp (by simpa using hinv0.const_mul C_tail)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper0
    (Filter.Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hN_real.eventually_gt_atTop s,
    hrem0.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < ε / 2))] with a hsN hrem
  let N := Nseq a; let K : ℕ := Nat.ceil ((N : ℝ) * ((T : ℝ) + 1))
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr N.pos
  have hN_inv : 0 ≤ (N : ℝ)⁻¹ := inv_nonneg.mpr hN_pos.le
  have hKN_le : (K : ℝ) / (N : ℝ) ≤ (T : ℝ) + 2 := by
    have hlt := Nat.ceil_lt_add_one (show 0 ≤ (N : ℝ) * ((T : ℝ) + 1) by positivity)
    have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast N.pos
    rw [div_le_iff₀ hN_pos]; nlinarith
  have hKN2_le : (K : ℝ) / (N : ℝ) ^ 2 ≤ ((T : ℝ) + 2) * ((1 : ℝ) / (N : ℝ)) := by
    rw [show (K : ℝ) / (N : ℝ) ^ 2 = ((K : ℝ) / (N : ℝ)) * ((1 : ℝ) / (N : ℝ)) by ring]
    exact mul_le_mul_of_nonneg_right hKN_le (by positivity)
  let κ := crowdUnifKernel hG (crowdChatRate_nonneg hs N) (crowdChatRate_lt_one N).le N
  let μ₁ := Kernel.markovChainKernel κ (n₀ a)
  let μ₂ : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ expMeasure (N : ℝ)
  let _ : IsProbabilityMeasure (expMeasure (N : ℝ)) := isProbabilityMeasure_expMeasure hN_pos
  let E_clock : Set (CrowdSampleSpace V N) :=
    Set.univ ×ˢ {ξ | ∃ m ∈ Finset.range (K + 1), η ≤ |arrivalSum m ξ - (m : ℝ) / (N : ℝ)|}
  let E_mart : Set (CrowdSampleSpace V N) := {Z | ∃ m ∈ Finset.range (K + 1), ∃ i : V,
    δ ≤ |martingaleSum (crowdMartingaleDiff G s N i) m Z|} ×ˢ Set.univ
  have hbad_ae : ({ω : CrowdSampleSpace V N | ε < crowdSupNormError hG hs N y₀ T ω} : Set _) ≤ᵐ[
      μ₁.prod μ₂] E_clock ∪ E_mart := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_goodArrivals N),
      Measure.quasiMeasurePreserving_fst.ae (by
        dsimp only [μ₁]; rw [Kernel.markovChainKernel_apply]
        exact TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero (κ := κ) (n₀ a))]
      with ⟨Z, ξ⟩ hgood hZ0 hω
    by_contra hnot; simp only [Set.mem_union, E_clock, E_mart, Set.mem_ofPred_eq, Set.mem_prod,
      Set.mem_univ, true_and, and_true] at hnot; push Not at hnot; obtain ⟨hclock, hmart⟩ := hnot
    let y₀N := scaleConfig V N (n₀ a); have herr_nn := crowdErrorBound_nonneg hs N
    let e (m : ℕ) : ℝ := ‖(scaleConfig V N (Z m)).1 - (crowdFlow hG hs ((m : ℝ) / (N : ℝ)) y₀N).1‖
    let A : ℝ := δ + ((K : ℝ) / (N : ℝ)) * (B * crowdErrorBound s N) +
      ((K : ℝ) / (N : ℝ) ^ 2) * (L * B)
    let step (m : ℕ) : V → ℝ := (N : ℝ)⁻¹ • crowdDriftApprox G s N (scaleConfig V N (Z m)).1 -
      ((crowdFlow hG hs (((m + 1 : ℕ) : ℝ) / (N : ℝ)) y₀N).1 -
        (crowdFlow hG hs ((m : ℝ) / (N : ℝ)) y₀N).1)
    have htel (m : ℕ) : (scaleConfig V N (Z m)).1 - (crowdFlow hG hs ((m : ℝ) / (N : ℝ)) y₀N).1 =
        (fun i ↦ martingaleSum (crowdMartingaleDiff G s N i) m Z) +
          ∑ j ∈ Finset.range m, step j := by
      induction m with
      | zero => ext i; simp [y₀N, show Z 0 = n₀ a from hZ0, crowdFlow_zero]
      | succ m ih =>
        ext i; have hm := congrFun ih i
        simp only [Pi.sub_apply, Pi.add_apply, Finset.sum_apply, Finset.sum_range_succ,
          martingaleSum_succ, crowdMartingaleDiff, step, Pi.smul_apply, smul_eq_mul] at hm ⊢
        linarith
    have hrec (m : ℕ) (hmK : m ≤ K) : e m ≤ A + L * (N : ℝ)⁻¹ * ∑ j ∈ Finset.range m, e j := by
      have hstep_norm (j : ℕ) : ‖step j‖ ≤
          ((N : ℝ)⁻¹ * (B * crowdErrorBound s N) + L * B * ((N : ℝ)⁻¹) ^ 2) +
            (L * (N : ℝ)⁻¹) * e j := by
        let u := (scaleConfig V N (Z j)).1; let v := (crowdFlow hG hs ((j : ℝ) / (N : ℝ)) y₀N).1
        let v' := (crowdFlow hG hs (((j + 1 : ℕ) : ℝ) / (N : ℝ)) y₀N).1
        have hsp : step j = (N : ℝ)⁻¹ • (crowdDriftApprox G s N u - crowdDrift G s u) +
            (N : ℝ)⁻¹ • (crowdDrift G s u - crowdDrift G s v) -
            (v' - v - (N : ℝ)⁻¹ • crowdDrift G s v) := by
          ext i; simp only [step, u, v, v', Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
            smul_eq_mul]; ring
        have h1 : ‖(N : ℝ)⁻¹ • (crowdDriftApprox G s N u - crowdDrift G s u)‖ ≤
            (N : ℝ)⁻¹ * (B * crowdErrorBound s N) := by
          rw [norm_smul, Real.norm_of_nonneg hN_inv]
          exact mul_le_mul_of_nonneg_left (norm_crowdDriftApprox_sub_crowdDrift_le G hs hsN (Z j))
            hN_inv
        have h2 : ‖(N : ℝ)⁻¹ • (crowdDrift G s u - crowdDrift G s v)‖ ≤
            (L * (N : ℝ)⁻¹) * e j := by
          rw [norm_smul, Real.norm_of_nonneg hN_inv]
          exact (mul_le_mul_of_nonneg_left (norm_crowdDrift_sub_le hs (scaleConfig V N (Z j))
            (crowdFlow hG hs ((j : ℝ) / (N : ℝ)) y₀N)) hN_inv).trans_eq (by ring)
        have h3 : ‖v' - v - (N : ℝ)⁻¹ • crowdDrift G s v‖ ≤ L * B * ((N : ℝ)⁻¹) ^ 2 := by
          dsimp only [v', v]; rw [show (((j + 1 : ℕ) : ℝ) / (N : ℝ)) =
            (j : ℝ) / (N : ℝ) + (N : ℝ)⁻¹ by push_cast; ring]
          exact norm_crowdFlow_euler_step_le hG hs y₀N (div_nonneg (Nat.cast_nonneg _) hN_pos.le)
            hN_inv
        rw [hsp]
        linarith [norm_sub_le ((N : ℝ)⁻¹ • (crowdDriftApprox G s N u - crowdDrift G s u) +
            (N : ℝ)⁻¹ • (crowdDrift G s u - crowdDrift G s v))
            (v' - v - (N : ℝ)⁻¹ • crowdDrift G s v),
          norm_add_le ((N : ℝ)⁻¹ • (crowdDriftApprox G s N u - crowdDrift G s u))
            ((N : ℝ)⁻¹ • (crowdDrift G s u - crowdDrift G s v))]
      have hM : ‖fun i ↦ martingaleSum (crowdMartingaleDiff G s N i) m Z‖ ≤ δ :=
        (pi_norm_le_iff_of_nonneg hδ_pos.le).mpr fun i ↦ by
          rw [Real.norm_eq_abs]
          exact (hmart m (Finset.mem_range.mpr (Nat.lt_succ_of_le hmK)) i).le
      have hsum : ‖∑ j ∈ Finset.range m, step j‖ ≤
          ((K : ℝ) / (N : ℝ)) * (B * crowdErrorBound s N) +
            ((K : ℝ) / (N : ℝ) ^ 2) * (L * B) + (L * (N : ℝ)⁻¹) * ∑ j ∈ Finset.range m, e j := by
        refine (norm_sum_le _ _).trans (((Finset.sum_le_sum fun j _ ↦ hstep_norm j).trans_eq <| by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            Finset.mul_sum]).trans (add_le_add_left ?_ _))
        exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hmK) (by positivity)).trans_eq
          (by field_simp [hN_pos.ne'])
      dsimp only [e, A]; rw [htel m]
      linarith [norm_add_le (fun i ↦ martingaleSum (crowdMartingaleDiff G s N i) m Z)
        (∑ j ∈ Finset.range m, step j)]
    refine not_lt_of_ge ((crowdSupNormError_le_iff hG hs N y₀ T (Z, ξ)).mpr fun t ht ↦ ?_) hω
    have hKN_ge : (T : ℝ) + 1 ≤ (K : ℝ) / (N : ℝ) :=
      (le_div_iff₀ hN_pos).mpr (by rw [mul_comm]; exact Nat.le_ceil _)
    have hK_err := (abs_lt.mp (hclock K (Finset.mem_range.mpr (Nat.lt_succ_self K)))).1
    have ht_lt_K : (t : ℝ) < arrivalSum K ξ := by
      linarith [NNReal.coe_le_coe.mpr ht.2, min_le_left (1 / 2 : ℝ) (ε / (4 * B))]
    obtain ⟨k, hk1, hk2⟩ := arrivalSum_cell_of_good hgood t
    have hsm_arr : StrictMono (fun j ↦ arrivalSum j ξ) := strictMono_nat_of_lt_succ fun j ↦ by
      rw [arrivalSum_succ]; linarith [hgood.pos j]
    have hk_lt : k < K := by by_contra! hge; linarith [hsm_arr.monotone hge]
    have hk_err := abs_lt.mp (hclock k (Finset.mem_range.mpr (by omega)))
    have hk1_err := abs_lt.mp (hclock (k + 1) (Finset.mem_range.mpr (by omega)))
    rw [show ((k + 1 : ℕ) : ℝ) / (N : ℝ) = (k : ℝ) / (N : ℝ) + 1 / (N : ℝ) by push_cast; ring]
      at hk1_err
    have htime : |(t : ℝ) - (k : ℝ) / (N : ℝ)| ≤ η + 1 / (N : ℝ) :=
      abs_le.mpr ⟨by linarith [one_div_pos.mpr hN_pos], by linarith [one_div_pos.mpr hN_pos]⟩
    rw [crowdScaledPath_apply, crowdCTMCRaw_of_good N hgood t,
      arrivalEpochCount_eq_of_good hgood hk1 hk2]
    have hgrid : e k ≤ (δ + ((T : ℝ) + 2) * (B * crowdErrorBound s N) +
        ((T : ℝ) + 2) * (L * B) * (1 / (N : ℝ))) * ET := by
      have hg := discrete_gronwall_time_mesh (by positivity : 0 ≤ A) (by positivity : 0 ≤ L)
        hN_inv hk_lt.le fun n hn ↦ hrec n (hn.trans hk_lt.le)
      have hexp : Real.exp (L * ((K : ℝ) * (N : ℝ)⁻¹)) ≤ ET := by
        rw [← div_eq_mul_inv]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hKN_le (by positivity))
      have hA_le : A ≤ δ + ((T : ℝ) + 2) * (B * crowdErrorBound s N) +
          ((T : ℝ) + 2) * (L * B) * (1 / (N : ℝ)) := by
        dsimp only [A]; linarith [mul_le_mul_of_nonneg_right hKN_le
          (by positivity : 0 ≤ B * crowdErrorBound s N),
          mul_le_mul_of_nonneg_right hKN2_le (by positivity : 0 ≤ L * B)]
      exact hg.trans (mul_le_mul hA_le hexp (Real.exp_nonneg _) (by positivity))
    have hinc := norm_crowdFlow_sub_le hG hs y₀N (t₁ := (k : ℝ) / (N : ℝ)) (t₂ := (t : ℝ))
      (div_nonneg (Nat.cast_nonneg k) hN_pos.le) t.coe_nonneg
    rw [abs_sub_comm] at hinc; have hpB := hinc.trans (mul_le_mul_of_nonneg_left htime hB_pos.le)
    have hst_fl := dist_crowdFlow_le hG hs y₀N y₀ t.coe_nonneg
    rw [Subtype.dist_eq, dist_eq_norm] at hst_fl
    have hpC : ‖(crowdFlow hG hs (t : ℝ) y₀N).1 - (crowdFlow hG hs (t : ℝ) y₀).1‖ ≤
        dist y₀N y₀ * Real.exp (L * (T : ℝ)) := hst_fl.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr ht.2)
        (by positivity))) dist_nonneg)
    dsimp only [e] at hgrid; dsimp only [remSeq] at hrem
    linarith [norm_sub_le_norm_sub_add_norm_sub (scaleConfig V N (Z k)).1
        (crowdFlow hG hs ((k : ℝ) / (N : ℝ)) y₀N).1 (crowdFlow hG hs (t : ℝ) y₀).1,
      norm_sub_le_norm_sub_add_norm_sub (crowdFlow hG hs ((k : ℝ) / (N : ℝ)) y₀N).1
        (crowdFlow hG hs (t : ℝ) y₀N).1 (crowdFlow hG hs (t : ℝ) y₀).1]
  have hclock_le : (μ₁.prod μ₂) E_clock ≤ ENNReal.ofReal ((K : ℝ) / ((N : ℝ) ^ 2 * η ^ 2)) := by
    dsimp only [E_clock]; rw [Measure.prod_prod, measure_univ, one_mul]
    exact measure_exists_arrivalSum_sub_ge_le N K hη_pos
  have hmart_le : (μ₁.prod μ₂) E_mart ≤
      ENNReal.ofReal ((Fintype.card V : ℝ) * (K : ℝ) / ((N : ℝ) ^ 2 * δ ^ 2)) := by
    dsimp only [E_mart]; rw [Measure.prod_prod, measure_univ, mul_one]
    exact measure_exists_crowdMartingaleDiff_ge_le hG hs N (n₀ a) K hδ_pos
  change (μ₁.prod μ₂) {ω | ε < crowdSupNormError hG hs N y₀ T ω} ≤ upper a
  refine ((measure_mono_ae hbad_ae).trans ((measure_union_le _ _).trans
    (add_le_add hclock_le hmart_le))).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; refine ENNReal.ofReal_le_ofReal ?_
  rw [show (K : ℝ) / ((N : ℝ) ^ 2 * η ^ 2) +
      (Fintype.card V : ℝ) * (K : ℝ) / ((N : ℝ) ^ 2 * δ ^ 2) =
      ((K : ℝ) / (N : ℝ) ^ 2) * ((Fintype.card V : ℝ) / δ ^ 2 + 1 / η ^ 2) by ring]
  exact (mul_le_mul_of_nonneg_right hKN2_le (by positivity)).trans_eq
    (by dsimp only [C_tail]; ring)

/-- Subsequential finite-horizon sup-norm convergence in probability of `crowdScaledPath (Nsub k)`
to `crowdFlow hG hs · y₀` along any strictly increasing population subsequence `Nsub : ℕ → ℕ+`. -/
theorem tendsto_crowdSupNormError_subseq_prob [Nontrivial V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) {s : ℝ} (hs : 0 ≤ s) {Nsub : ℕ → ℕ+}
    (hNsub : StrictMono Nsub) (n₀ : ∀ k : ℕ, CrowdConfig V (Nsub k)) {y₀ : Simplex V}
    (hy₀ : Tendsto (fun k : ℕ ↦ scaleConfig V (Nsub k) (n₀ k)) atTop (𝓝 y₀))
    (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k : ℕ ↦ crowdPathMeasure hG (crowdChatRate_nonneg hs (Nsub k))
      (crowdChatRate_lt_one (Nsub k)).le (Nsub k) (n₀ k)
      {ω | ε < crowdSupNormError hG hs (Nsub k) y₀ T ω}) atTop (𝓝 0) := by
  have hle_id (k : ℕ) : k ≤ (Nsub k : ℕ) := by
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih => have : (Nsub k : ℕ) < (Nsub (k + 1) : ℕ) := hNsub (Nat.lt_succ_self k); omega
  exact tendsto_crowdSupNormError_prob_of_tendsto hG hs
    (tendsto_atTop_atTop.mpr fun b ↦ ⟨(b : ℕ), fun k hk ↦ hk.trans (hle_id k)⟩) n₀ hy₀ T hε

/-- Full-sequence finite-horizon sup-norm convergence in probability of `crowdScaledPath N` to
`crowdFlow hG hs · y₀` as `N → ∞` in `ℕ+`. -/
theorem tendsto_crowdSupNormError_prob [Nontrivial V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) {s : ℝ} (hs : 0 ≤ s) (n₀ : ∀ N : ℕ+, CrowdConfig V N)
    {y₀ : Simplex V} (hy₀ : Tendsto (fun N : ℕ+ ↦ scaleConfig V N (n₀ N)) atTop (𝓝 y₀))
    (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N : ℕ+ ↦ crowdPathMeasure hG (crowdChatRate_nonneg hs N)
      (crowdChatRate_lt_one N).le N (n₀ N)
      {ω | ε < crowdSupNormError hG hs N y₀ T ω}) atTop (𝓝 0) :=
  tendsto_crowdSupNormError_prob_of_tendsto hG hs tendsto_id n₀ hy₀ T hε

end ChainMartingale

end Papers.arxiv_1009_5021
