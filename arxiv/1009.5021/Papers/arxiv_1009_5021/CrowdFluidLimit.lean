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

public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Papers.arxiv_1009_5021.CrowdMartingale
public import Papers.arxiv_1009_5021.CrowdRegularGraph
public import Papers.arxiv_1009_5021.FluidLimit

import Mathlib.Analysis.Normed.Module.Seminorm.Norm

/-!
# Crowd Dynamics Fluid Limit Theorem and Regular-Graph Stationary Convergence

Synthesizes the finite-horizon uniformized trajectory convergence, Hypothesis 1 verification,
stationary cluster-point concentration, and subcritical regular-graph weak convergence for
Section 5 of Jean-Yves Le Boudec's paper *The Stationary Behaviour of Fluid Limits of Reversible
Processes is Concentrated on Stationary Points* (`arXiv:1009.5021v4`) under standard Lean axioms.

## Main declarations

- **Uniform convergence in probability under arbitrary norms (Theorem 4, Eq. (22))**:
  `Papers.arxiv_1009_5021.crowdSeminormError`,
  `Papers.arxiv_1009_5021.measurable_crowdSeminormError`,
  `Papers.arxiv_1009_5021.tendsto_crowdSeminormError_prob`,
  `Papers.arxiv_1009_5021.tendsto_crowdEquivNormError_prob`,
  `Papers.arxiv_1009_5021.tendsto_crowdScaledPath_eval_prob`.
- **Verification of Hypothesis 1 (Eq. (2) and subsequential form)**:
  `Papers.arxiv_1009_5021.hasFluidLimit_crowdSimplexKernel`,
  `Papers.arxiv_1009_5021.hasSubseqFluidLimit_crowdSimplexKernel`.
- **Stationary cluster-point concentration (Eq. (21))**:
  `Papers.arxiv_1009_5021.isReversibleSemiFlow_crowdFlow_of_mapClusterPt`,
  `Papers.arxiv_1009_5021.measure_stationarySet_crowdFlow_eq_one_of_mapClusterPt`,
  `Papers.arxiv_1009_5021.measure_crowdDrift_eq_zero_eq_one_of_mapClusterPt`,
  `Papers.arxiv_1009_5021.measure_stationarySet_crowdFlow_eq_one_of_skorokhodProcess`.
- **Subcritical regular-graph convergence to uniform distribution and joint witness**:
  `Papers.arxiv_1009_5021.tendsto_crowdSimplexMeasure_uniformSimplex_of_lt_crowdCriticalS`,
  `Papers.arxiv_1009_5021.tendsto_crowdSimplexMeasure_uniformSimplex_completeGraph_fin3_two`.

## Source correspondence

Corresponds to `ex.tex` (Section 5):
- Theorem 4 and Eq. (22) for any norm on $\mathbb{R}^I$ (lines 74--83, 122--123):
  `tendsto_crowdSeminormError_prob`, `tendsto_crowdEquivNormError_prob`,
  `tendsto_crowdScaledPath_eval_prob`, `hasFluidLimit_crowdSimplexKernel`,
  `hasSubseqFluidLimit_crowdSimplexKernel`.
- Stationary limit concentration on ODE equilibria (lines 125--126):
  `isReversibleSemiFlow_crowdFlow_of_mapClusterPt`,
  `measure_stationarySet_crowdFlow_eq_one_of_mapClusterPt`,
  `measure_crowdDrift_eq_zero_eq_one_of_mapClusterPt`,
  `measure_stationarySet_crowdFlow_eq_one_of_skorokhodProcess`.
- Regular-graph subcritical convergence to $(1/I, \dots, 1/I)$ (lines 127--132):
  `tendsto_crowdSimplexMeasure_uniformSimplex_of_lt_crowdCriticalS`,
  `tendsto_crowdSimplexMeasure_uniformSimplex_completeGraph_fin3_two`.
-/

public section

namespace Papers.arxiv_1009_5021

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped BoundedContinuousFunction ENNReal NNReal ProbabilityTheory Topology

/-! ### 1. Finite-horizon uniform convergence in probability for arbitrary norms -/

section ArbitraryNormConvergence

variable {V : Type*} [Fintype V]

private lemma seminorm_le_sum_mul_norm [DecidableEq V] (p : Seminorm ℝ (V → ℝ))
    (x : V → ℝ) : p x ≤ (∑ i : V, p (Pi.single i (1 : ℝ))) * ‖x‖ := by
  have hx : x = ∑ i : V, x i • Pi.single i (1 : ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  calc p x = p (∑ i : V, x i • Pi.single i (1 : ℝ)) := congrArg p hx
    _ ≤ ∑ i : V, p (x i • Pi.single i (1 : ℝ)) :=
        Finset.le_sum_of_subadditive p (map_zero p).le (map_add_le_add p) _ _
    _ = ∑ i : V, |x i| * p (Pi.single i (1 : ℝ)) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul_eq_mul, Real.norm_eq_abs]
    _ ≤ ∑ i : V, ‖x‖ * p (Pi.single i (1 : ℝ)) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        exact mul_le_mul_of_nonneg_right
          ((Real.norm_eq_abs _).symm ▸ norm_le_pi_norm x i) (apply_nonneg p _)
    _ = (∑ i : V, p (Pi.single i (1 : ℝ))) * ‖x‖ := by
        rw [← Finset.mul_sum, mul_comm]

private lemma abs_seminorm_sub_le [DecidableEq V] (p : Seminorm ℝ (V → ℝ))
    (x y : V → ℝ) : |p x - p y| ≤ (∑ i : V, p (Pi.single i (1 : ℝ))) * ‖x - y‖ := by
  have h1 : p x - p y ≤ p (x - y) := sub_le_iff_le_add'.mpr (by
    calc p x = p (y + (x - y)) := by congr 1; abel
      _ ≤ p y + p (x - y) := map_add_le_add p y (x - y))
  have h2 : p y - p x ≤ p (x - y) := sub_le_iff_le_add'.mpr (by
    calc p y = p (x + -(x - y)) := by congr 1; abel
      _ ≤ p x + p (-(x - y)) := map_add_le_add p x (-(x - y))
      _ = p x + p (x - y) := by rw [map_neg_eq_map])
  exact (abs_sub_le_iff.mpr ⟨h1, h2⟩).trans (seminorm_le_sum_mul_norm p (x - y))

/-- Finite-horizon trajectory deviation
$\sup_{t \in [0, T]} p(Y^N(t, \omega) - \varphi_t(y_0))$ for an arbitrary seminorm (or norm)
`p : Seminorm ℝ (V → ℝ)`. -/
noncomputable def crowdSeminormError [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected)
    {s : ℝ} (hs : 0 ≤ s) (p : Seminorm ℝ (V → ℝ)) (N : ℕ+) (y₀ : Simplex V) (T : ℝ≥0)
    (ω : CrowdSampleSpace V N) : ℝ :=
  sSup ((fun t : ℝ≥0 ↦ p ((crowdScaledPath N ω t).1 - (crowdFlow hG hs (t : ℝ) y₀).1)) ''
    Set.Icc 0 T)

/-- Unfolding identity for `crowdSeminormError`. -/
theorem crowdSeminormError_def [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected)
    {s : ℝ} (hs : 0 ≤ s) (p : Seminorm ℝ (V → ℝ)) (N : ℕ+) (y₀ : Simplex V) (T : ℝ≥0)
    (ω : CrowdSampleSpace V N) :
    crowdSeminormError hG hs p N y₀ T ω =
      sSup ((fun t : ℝ≥0 ↦
        p ((crowdScaledPath N ω t).1 - (crowdFlow hG hs (t : ℝ) y₀).1)) '' Set.Icc 0 T) := by
  rfl

/-- Boundedness above of the image set defining `crowdSeminormError`. -/
theorem bddAbove_crowdSeminormError_image [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) {s : ℝ} (hs : 0 ≤ s) (p : Seminorm ℝ (V → ℝ)) (N : ℕ+)
    (y₀ : Simplex V) (T : ℝ≥0) (ω : CrowdSampleSpace V N) :
    BddAbove ((fun t : ℝ≥0 ↦
      p ((crowdScaledPath N ω t).1 - (crowdFlow hG hs (t : ℝ) y₀).1)) '' Set.Icc 0 T) := by
  classical
  let C : ℝ := ∑ i : V, p (Pi.single i (1 : ℝ))
  refine ⟨C * crowdSupNormError hG hs N y₀ T ω, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  exact (seminorm_le_sum_mul_norm p _).trans
    (mul_le_mul_of_nonneg_left (le_crowdSupNormError hG hs N y₀ T ω ht)
      (Finset.sum_nonneg fun _ _ ↦ apply_nonneg p _))

/-- Pointwise comparison `crowdSeminormError ≤ (∑ i, p (e_i)) * crowdSupNormError`. -/
theorem crowdSeminormError_le_mul_crowdSupNormError [Nontrivial V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) {s : ℝ} (hs : 0 ≤ s) (p : Seminorm ℝ (V → ℝ))
    (N : ℕ+) (y₀ : Simplex V) (T : ℝ≥0) (ω : CrowdSampleSpace V N) :
    crowdSeminormError hG hs p N y₀ T ω ≤
      (∑ i : V, p (Pi.single i (1 : ℝ))) * crowdSupNormError hG hs N y₀ T ω := by
  rw [crowdSeminormError_def]
  refine csSup_le ((Set.nonempty_Icc.mpr zero_le).image _) ?_
  rintro _ ⟨t, ht, rfl⟩
  exact (seminorm_le_sum_mul_norm p _).trans
    (mul_le_mul_of_nonneg_left (le_crowdSupNormError hG hs N y₀ T ω ht)
      (Finset.sum_nonneg fun _ _ ↦ apply_nonneg p _))

/-- Upper-bound characterization of `crowdSeminormError` over `t ∈ Set.Icc 0 T`. -/
theorem crowdSeminormError_le_iff [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) {s : ℝ} (hs : 0 ≤ s) (p : Seminorm ℝ (V → ℝ)) (N : ℕ+)
    (y₀ : Simplex V) (T : ℝ≥0) (ω : CrowdSampleSpace V N) {ε : ℝ} :
    crowdSeminormError hG hs p N y₀ T ω ≤ ε ↔
      ∀ t ∈ Set.Icc 0 T,
        p ((crowdScaledPath N ω t).1 - (crowdFlow hG hs (t : ℝ) y₀).1) ≤ ε := by
  rw [crowdSeminormError_def,
    csSup_le_iff (bddAbove_crowdSeminormError_image hG hs p N y₀ T ω)
      ((Set.nonempty_Icc.mpr zero_le).image _)]
  simp

/-- Borel measurability of `crowdSeminormError hG hs p N y₀ T` on `CrowdSampleSpace V N`. -/
theorem measurable_crowdSeminormError [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) {s : ℝ} (hs : 0 ≤ s) (p : Seminorm ℝ (V → ℝ)) (N : ℕ+)
    (y₀ : Simplex V) (T : ℝ≥0) :
    Measurable (crowdSeminormError hG hs p N y₀ T) := by
  classical
  let C : ℝ := ∑ i : V, p (Pi.single i (1 : ℝ))
  have hC_nn : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ apply_nonneg p _
  have hp_cont : Continuous p := continuous_iff_continuousAt.mpr fun x ↦
    Metric.continuousAt_iff.mpr fun ε hε ↦ by
      refine ⟨ε / (C + 1), div_pos hε (by positivity), fun {y} hy ↦ ?_⟩
      rw [Real.dist_eq]
      rw [dist_eq_norm] at hy
      calc |p y - p x| ≤ C * ‖y - x‖ := abs_seminorm_sub_le p y x
        _ ≤ C * (ε / (C + 1)) := mul_le_mul_of_nonneg_left hy.le hC_nn
        _ < (C + 1) * (ε / (C + 1)) := by
            have : 0 < ε / (C + 1) := div_pos hε (by positivity)
            linarith
        _ = ε := mul_div_cancel₀ ε (by positivity)
  let φ (t : ℝ≥0) (ω : CrowdSampleSpace V N) : ℝ :=
    p ((crowdScaledPath N ω t).1 - (crowdFlow hG hs (t : ℝ) y₀).1)
  have hφ_meas (t : ℝ≥0) : Measurable (φ t) := hp_cont.measurable.comp
    ((continuous_subtype_val.measurable.comp
      (SkorokhodSpace.measurable_comp_eval_of_secondCountable
        (measurable_crowdScaledPath (V := V) N) t)).sub measurable_const)
  refine measurable_of_Iic fun r ↦ ?_
  have hset : crowdSeminormError hG hs p N y₀ T ⁻¹' Set.Iic r =
      {ω | φ T ω ≤ r} ∩ ⋂ (q : ℚ) (hq0 : (0 : ℝ) ≤ (q : ℝ)) (_ : (q : ℝ) ≤ (T : ℝ)),
        {ω | φ ⟨(q : ℝ), hq0⟩ ω ≤ r} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_Iic, crowdSeminormError_le_iff, Set.mem_inter_iff,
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
      obtain ⟨U, hUo, htU, hUsub⟩ := mem_nhdsWithin.mp
        (((hp_cont.tendsto _).comp (hrc1.sub hrc2)) (Ioi_mem_nhds hgt))
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hUo t htU
      obtain ⟨q, hqt, hqb⟩ := exists_rat_btwn
        (lt_min (NNReal.coe_lt_coe.mpr ht_lt) (show (t : ℝ) < (t : ℝ) + δ / 2 by linarith))
      have hq0 : (0 : ℝ) ≤ (q : ℝ) := (NNReal.coe_nonneg t).trans hqt.le
      have hqT : (q : ℝ) ≤ (T : ℝ) := hqb.le.trans (min_le_left _ _)
      let uq : ℝ≥0 := ⟨(q : ℝ), hq0⟩
      have huq_ball : uq ∈ Metric.ball t δ := by
        rw [Metric.mem_ball, NNReal.dist_eq]
        change |(q : ℝ) - (t : ℝ)| < δ
        rw [abs_of_pos (sub_pos.mpr hqt)]
        linarith [hqb.trans_le (min_le_right (T : ℝ) ((t : ℝ) + δ / 2))]
      exact (not_lt_of_ge (hQ q hq0 hqT)) (hUsub ⟨hball huq_ball, NNReal.coe_lt_coe.mp hqt⟩)
  rw [hset]
  exact (measurableSet_le (hφ_meas T) measurable_const).inter
    (MeasurableSet.iInter fun q ↦ MeasurableSet.iInter fun hq0 ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_le (hφ_meas ⟨(q : ℝ), hq0⟩) measurable_const)

/-- Uniform finite-horizon convergence in probability of `crowdScaledPath N` to
`crowdFlow hG hs · y₀` under any seminorm (or norm) `p : Seminorm ℝ (V → ℝ)`. -/
theorem tendsto_crowdSeminormError_prob [Nontrivial V] [DecidableEq V] {G : SimpleGraph V}
    (hG : G.Connected) {s : ℝ} (hs : 0 ≤ s) (p : Seminorm ℝ (V → ℝ))
    (n₀ : ∀ N : ℕ+, CrowdConfig V N) {y₀ : Simplex V}
    (hy₀ : Tendsto (fun N : ℕ+ ↦ scaleConfig V N (n₀ N)) atTop (𝓝 y₀))
    (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N : ℕ+ ↦
      crowdPathMeasure hG (crowdChatRate_nonneg hs N) (crowdChatRate_lt_one N).le N (n₀ N)
        {ω | ε < crowdSeminormError hG hs p N y₀ T ω}) atTop (𝓝 0) := by
  let C : ℝ := ∑ i : V, p (Pi.single i (1 : ℝ))
  have hC_nn : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ apply_nonneg p _
  rcases hC_nn.eq_or_lt with hC0 | hC_pos
  · refine tendsto_const_nhds.congr' (Eventually.of_forall fun N ↦ ?_)
    have hempty : {ω : CrowdSampleSpace V N | ε < crowdSeminormError hG hs p N y₀ T ω} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      have hle := crowdSeminormError_le_mul_crowdSupNormError hG hs p N y₀ T ω
      change crowdSeminormError hG hs p N y₀ T ω ≤ C * crowdSupNormError hG hs N y₀ T ω at hle
      rw [← hC0, zero_mul] at hle
      exact hle.trans hε.le
    dsimp only
    rw [hempty, measure_empty]
  · have hsup := tendsto_crowdSupNormError_prob hG hs n₀ hy₀ T (div_pos hε hC_pos)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsup
      (fun _ ↦ zero_le) (fun N ↦ measure_mono fun ω hω ↦ ?_)
    have hle := crowdSeminormError_le_mul_crowdSupNormError hG hs p N y₀ T ω
    change crowdSeminormError hG hs p N y₀ T ω ≤ C * crowdSupNormError hG hs N y₀ T ω at hle
    exact (div_lt_iff₀' hC_pos).mpr (lt_of_lt_of_le hω hle)

/-- Uniform finite-horizon convergence in probability of `crowdScaledPath N` to
`crowdFlow hG hs · y₀` measured in any normed `ℝ`-vector space `(W, ‖·‖)` linearly isomorphic to
`V → ℝ` via `e : (V → ℝ) ≃ₗ[ℝ] W`. -/
theorem tendsto_crowdEquivNormError_prob [Nontrivial V] [DecidableEq V] {G : SimpleGraph V}
    (hG : G.Connected) {s : ℝ} (hs : 0 ≤ s) {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] (e : (V → ℝ) ≃ₗ[ℝ] W) (n₀ : ∀ N : ℕ+, CrowdConfig V N)
    {y₀ : Simplex V} (hy₀ : Tendsto (fun N : ℕ+ ↦ scaleConfig V N (n₀ N)) atTop (𝓝 y₀))
    (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N : ℕ+ ↦
      crowdPathMeasure hG (crowdChatRate_nonneg hs N) (crowdChatRate_lt_one N).le N (n₀ N)
        {ω | ε < sSup ((fun t : ℝ≥0 ↦
          ‖e ((crowdScaledPath N ω t).1 - (crowdFlow hG hs (t : ℝ) y₀).1)‖) ''
          Set.Icc 0 T)}) atTop (𝓝 0) := by
  let p : Seminorm ℝ (V → ℝ) := (normSeminorm ℝ W).comp (e : (V → ℝ) →ₗ[ℝ] W)
  have hp_eq (x : V → ℝ) : p x = ‖e x‖ := by
    simp [p, Seminorm.comp_apply, coe_normSeminorm]
  simpa only [crowdSeminormError_def, hp_eq] using
    tendsto_crowdSeminormError_prob hG hs p n₀ hy₀ T hε

/-- Single-time convergence in probability of `crowdScaledPath N ω t` to `crowdFlow hG hs t y₀`
for any fixed `t : ℝ≥0`. -/
theorem tendsto_crowdScaledPath_eval_prob [Nontrivial V] [DecidableEq V] {G : SimpleGraph V}
    (hG : G.Connected) {s : ℝ} (hs : 0 ≤ s) (n₀ : ∀ N : ℕ+, CrowdConfig V N) {y₀ : Simplex V}
    (hy₀ : Tendsto (fun N : ℕ+ ↦ scaleConfig V N (n₀ N)) atTop (𝓝 y₀))
    (t : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N : ℕ+ ↦
      crowdPathMeasure hG (crowdChatRate_nonneg hs N) (crowdChatRate_lt_one N).le N (n₀ N)
        {ω | ε < dist (crowdScaledPath N ω t) (crowdFlow hG hs (t : ℝ) y₀)}) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_crowdSupNormError_prob hG hs n₀ hy₀ t hε) (fun _ ↦ zero_le)
    (fun N ↦ measure_mono fun ω hω ↦ ?_)
  rw [Set.mem_ofPred_eq, Subtype.dist_eq, dist_eq_norm] at hω
  exact lt_of_lt_of_le hω (le_crowdSupNormError hG hs N y₀ t ω ⟨zero_le, le_rfl⟩)

end ArbitraryNormConvergence

/-! ### 2. Verification of Hypothesis 1 for the crowd dynamics kernel -/

section HypothesisOneVerification

variable {V : Type*} [Fintype V]

/-- Full-sequence fluid-limit convergence (`HasFluidLimit`) of the rescaled crowd dynamics
Feller kernels `crowdSimplexKernel` on `crowdSupport V` toward `crowdFlow hG hs`. -/
theorem hasFluidLimit_crowdSimplexKernel [Nontrivial V] [DecidableEq V] {G : SimpleGraph V}
    (hG : G.Connected) {s : ℝ} (hs : 0 ≤ s) :
    HasFluidLimit (crowdSupport V)
      (fun N ↦ crowdSimplexKernel G (crowdChatRate_lt_one (s := s) N).le N)
      (crowdFlow hG hs) := by
  rw [hasFluidLimit_iff_integral]
  refine ⟨isContinuousSemigroup_crowdFlow hG hs, fun y₀ y₀Seq hyMem hyTend t h ↦ ?_⟩
  choose n₀ hn₀ using fun N ↦ (mem_crowdSupport_iff V).mp (hyMem N)
  have hy₀_scale : Tendsto (fun N : ℕ+ ↦ scaleConfig V N (n₀ N)) atTop (𝓝 y₀) := by
    simpa only [hn₀] using hyTend
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ_cont⟩ := Metric.continuousAt_iff.mp
    (h.continuous.continuousAt (x := crowdFlow hG hs (t : ℝ) y₀)) (ε / 4) (by positivity)
  have hprob := tendsto_crowdSupNormError_prob hG hs n₀ hy₀_scale t (half_pos hδ_pos)
  let M : ℝ := max ‖h‖ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hM_le : ∀ y : Simplex V, |h y| ≤ M := fun y ↦
    ((Real.norm_eq_abs _).symm.trans_le (h.norm_coe_le_norm y)).trans (le_max_left _ _)
  have htail := (ENNReal.tendsto_nhds_zero.mp hprob) (ENNReal.ofReal (ε / (8 * M)))
    (ENNReal.ofReal_pos.mpr (by positivity))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp htail
  refine ⟨N₀, fun N hN ↦ ?_⟩
  have hc0 : 0 ≤ crowdChatRate s N := crowdChatRate_nonneg hs N
  have hc1 : crowdChatRate s N ≤ 1 := (crowdChatRate_lt_one N).le
  let P := crowdPathMeasure hG hc0 hc1 N (n₀ N)
  have hmap : crowdSimplexKernel G hc1 N t (y₀Seq N) = P.map (fun ω ↦ crowdScaledPath N ω t) := by
    rw [← hn₀ N, crowdPathMeasure_map_crowdScaledPath hG hc0 hc1 N (n₀ N) t]
  have heval_meas : Measurable (fun ω : CrowdSampleSpace V N ↦ crowdScaledPath N ω t) :=
    SkorokhodSpace.measurable_comp_eval_of_secondCountable (measurable_crowdScaledPath N) t
  have hint_eq : ∫ z, h z ∂(crowdSimplexKernel G hc1 N t (y₀Seq N)) =
      ∫ ω, h (crowdScaledPath N ω t) ∂P := by
    rw [hmap, integral_map heval_meas.aemeasurable h.continuous.aestronglyMeasurable]
  let E_bad : Set (CrowdSampleSpace V N) := {ω | δ / 2 < crowdSupNormError hG hs N y₀ t ω}
  have hE_meas : MeasurableSet E_bad :=
    measurableSet_lt measurable_const (measurable_crowdSupNormError hG hs N y₀ t)
  have hP_bad : P.real E_bad ≤ ε / (8 * M) := by
    rw [Measure.real, ← ENNReal.toReal_ofReal (by positivity : 0 ≤ ε / (8 * M))]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (hN₀ N hN)
  let boundFn : CrowdSampleSpace V N → ℝ := fun ω ↦ ε / 4 + E_bad.indicator (fun _ ↦ 2 * M) ω
  have hbound_int : Integrable boundFn P :=
    (integrable_const (ε / 4)).add ((integrable_const (2 * M)).indicator hE_meas)
  have hh_int : Integrable (fun ω ↦ h (crowdScaledPath N ω t)) P :=
    Integrable.of_bound (h.continuous.measurable.comp heval_meas).aestronglyMeasurable M
      (Eventually.of_forall fun ω ↦ (Real.norm_eq_abs _).trans_le (hM_le _))
  have hf_int :
      Integrable (fun ω ↦ h (crowdScaledPath N ω t) - h (crowdFlow hG hs (t : ℝ) y₀)) P :=
    hh_int.sub (integrable_const _)
  have hae_le : ∀ᵐ ω ∂P,
      ‖h (crowdScaledPath N ω t) - h (crowdFlow hG hs (t : ℝ) y₀)‖ ≤ boundFn ω := by
    refine Eventually.of_forall fun ω ↦ ?_
    rw [Real.norm_eq_abs]
    by_cases hω : ω ∈ E_bad
    · dsimp only [boundFn]
      rw [Set.indicator_of_mem hω]
      calc |h (crowdScaledPath N ω t) - h (crowdFlow hG hs (t : ℝ) y₀)|
          ≤ |h (crowdScaledPath N ω t)| + |h (crowdFlow hG hs (t : ℝ) y₀)| := abs_sub _ _
        _ ≤ M + M := add_le_add (hM_le _) (hM_le _)
        _ ≤ ε / 4 + 2 * M := by linarith
    · have hle_err : crowdSupNormError hG hs N y₀ t ω ≤ δ / 2 := not_lt.mp hω
      have hdist : dist (crowdScaledPath N ω t) (crowdFlow hG hs (t : ℝ) y₀) < δ := by
        rw [Subtype.dist_eq, dist_eq_norm]
        exact ((le_crowdSupNormError hG hs N y₀ t ω ⟨zero_le, le_rfl⟩).trans hle_err).trans_lt
          (by linarith)
      have hlt_h := hδ_cont hdist
      rw [Real.dist_eq] at hlt_h
      dsimp only [boundFn]
      rw [Set.indicator_of_notMem hω, add_zero]
      exact hlt_h.le
  rw [Real.dist_eq, hint_eq]
  have hconst_int : h (crowdFlow hG hs (t : ℝ) y₀) =
      ∫ _ω, h (crowdFlow hG hs (t : ℝ) y₀) ∂P := by
    rw [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
  calc |∫ ω, h (crowdScaledPath N ω t) ∂P - h (crowdFlow hG hs (t : ℝ) y₀)|
      = ‖∫ ω, (h (crowdScaledPath N ω t) - h (crowdFlow hG hs (t : ℝ) y₀)) ∂P‖ := by
          rw [integral_sub hh_int (integrable_const _), ← hconst_int, Real.norm_eq_abs]
    _ ≤ ∫ ω, ‖h (crowdScaledPath N ω t) - h (crowdFlow hG hs (t : ℝ) y₀)‖ ∂P :=
          norm_integral_le_integral_norm _
    _ ≤ ∫ ω, boundFn ω ∂P := integral_mono_ae hf_int.norm hbound_int hae_le
    _ = ε / 4 + P.real E_bad * (2 * M) := by
          dsimp only [boundFn]
          rw [integral_add (integrable_const (ε / 4))
            ((integrable_const (2 * M)).indicator hE_meas),
            integral_const, Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul,
            integral_indicator hE_meas, setIntegral_const, smul_eq_mul, Measure.real]
    _ ≤ ε / 4 + (ε / (8 * M)) * (2 * M) := by gcongr
    _ = ε / 2 := by field_simp [hM_pos.ne']; ring
    _ < ε := half_lt_self hε

/-- Subsequential fluid-limit convergence (`HasSubseqFluidLimit`) of the rescaled crowd dynamics
Feller kernels `crowdSimplexKernel` on `crowdSupport V` toward `crowdFlow hG hs`. -/
theorem hasSubseqFluidLimit_crowdSimplexKernel [Nontrivial V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) {s : ℝ} (hs : 0 ≤ s) :
    HasSubseqFluidLimit (crowdSupport V)
      (fun N ↦ crowdSimplexKernel G (crowdChatRate_lt_one (s := s) N).le N)
      (crowdFlow hG hs) :=
  hasSubseqFluidLimit_of_hasFluidLimit_of_denseSupport
    (hasFluidLimit_crowdSimplexKernel hG hs) (exists_tendsto_crowdSupport V)

end HypothesisOneVerification

/-! ### 3. Stationary cluster-point concentration and subcritical regular-graph convergence -/

section StationaryLimitApplications

variable {V : Type*} [Fintype V]

/-- Every weak limit point `μLim` of the rescaled product-form stationary distributions
`crowdSimplexMeasure` makes the limiting ODE semi-flow `crowdFlow hG hs` reversible. -/
theorem isReversibleSemiFlow_crowdFlow_of_mapClusterPt [Nontrivial V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) {s : ℝ} (hs : 0 ≤ s)
    {μLim : ProbabilityMeasure (Simplex V)}
    (hcluster : MapClusterPt μLim atTop
      (fun N : ℕ+ ↦ crowdSimplexMeasure hG (crowdChatRate_lt_one (s := s) N) N)) :
    Dynamics.Semigroup.IsReversibleSemigroup (crowdFlow hG hs) (μLim : Measure (Simplex V)) :=
  isReversibleSemiFlow_of_mapClusterPt_isReversibleMeasure hcluster
    (fun N ↦ isReversibleMeasure_crowdSimplexMeasure hG (crowdChatRate_lt_one N) N)
    (hasSubseqFluidLimit_crowdSimplexKernel hG hs)

/-- Every weak limit point `μLim` of the rescaled product-form stationary distributions
`crowdSimplexMeasure` concentrates full mass `1` on the stationary points of `crowdFlow hG hs`. -/
theorem measure_stationarySet_crowdFlow_eq_one_of_mapClusterPt [Nontrivial V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) {s : ℝ} (hs : 0 ≤ s)
    {μLim : ProbabilityMeasure (Simplex V)}
    (hcluster : MapClusterPt μLim atTop
      (fun N : ℕ+ ↦ crowdSimplexMeasure hG (crowdChatRate_lt_one (s := s) N) N)) :
    (μLim : Measure (Simplex V)) (Dynamics.Semigroup.stationarySet (crowdFlow hG hs)) = 1 :=
  measure_stationarySet_eq_one_of_mapClusterPt_isReversibleMeasure hcluster
    (fun N ↦ isReversibleMeasure_crowdSimplexMeasure hG (crowdChatRate_lt_one N) N)
    (hasSubseqFluidLimit_crowdSimplexKernel hG hs)

/-- Process-level Skorokhod derivation: every weak limit point `μLim` of the initial marginals of
the stationary càdlàg crowd dynamics processes `crowdScaledPath N` under
`crowdStationaryPathMeasure` concentrates full mass `1` on `stationarySet (crowdFlow hG hs)`. -/
theorem measure_stationarySet_crowdFlow_eq_one_of_skorokhodProcess [Nontrivial V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) {s : ℝ} (hs : 0 ≤ s)
    {μLim : ProbabilityMeasure (Simplex V)}
    (hcluster : MapClusterPt μLim atTop
      (fun N : ℕ+ ↦ crowdSimplexMeasure hG (crowdChatRate_lt_one (s := s) N) N)) :
    (μLim : Measure (Simplex V)) (Dynamics.Semigroup.stationarySet (crowdFlow hG hs)) = 1 :=
  measure_stationarySet_eq_one_of_mapClusterPt_skorokhodProcess
    (fun N ↦ crowdStationaryPathMeasure hG (crowdChatRate_nonneg hs N)
      (crowdChatRate_lt_one N) N)
    (fun N ↦ crowdScaledPath N)
    (fun N ↦ measurable_crowdScaledPath N)
    (fun N ↦ isCondTransitionKernel_crowdStationaryPathMeasure hG
      (crowdChatRate_nonneg hs N) (crowdChatRate_lt_one N) N)
    (fun N ↦ crowdStationaryPathMeasure_map_eval_zero hG
      (crowdChatRate_nonneg hs N) (crowdChatRate_lt_one N) N)
    (fun N ↦ (isReversibleMeasure_crowdSimplexMeasure hG (crowdChatRate_lt_one N) N).1)
    (fun N ↦ integral_pair_swap_crowdStationaryPathMeasure hG
      (crowdChatRate_nonneg hs N) (crowdChatRate_lt_one N) N)
    hcluster
    (hasSubseqFluidLimit_crowdSimplexKernel hG hs)

/-- Equilibrium-set formulation: every weak limit point `μLim` of `crowdSimplexMeasure` assigns
probability `1` to `{y : Simplex V | crowdDrift G s y.1 = 0}`. -/
theorem measure_crowdDrift_eq_zero_eq_one_of_mapClusterPt [Nontrivial V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) {s : ℝ} (hs : 0 ≤ s)
    {μLim : ProbabilityMeasure (Simplex V)}
    (hcluster : MapClusterPt μLim atTop
      (fun N : ℕ+ ↦ crowdSimplexMeasure hG (crowdChatRate_lt_one (s := s) N) N)) :
    (μLim : Measure (Simplex V)) {y : Simplex V | crowdDrift G s y.1 = 0} = 1 := by
  have hset : {y : Simplex V | crowdDrift G s y.1 = 0} =
      Dynamics.Semigroup.stationarySet (crowdFlow hG hs) := by
    ext y
    exact (mem_stationarySet_crowdFlow_iff hG hs y).symm
  rw [hset]
  exact measure_stationarySet_crowdFlow_eq_one_of_mapClusterPt hG hs hcluster

/-- On any connected `d`-regular city graph `G` with `0 ≤ s < crowdCriticalS (Fintype.card V)`,
the rescaled stationary distribution `crowdSimplexMeasure` converges weakly as `N → ∞` to the
Dirac mass `diracProba (uniformSimplex V)` at the uniform distribution `(1 / |V|, ..., 1 / |V|)`. -/
theorem tendsto_crowdSimplexMeasure_uniformSimplex_of_lt_crowdCriticalS [Nontrivial V]
    [DecidableEq V] {G : SimpleGraph V} [G.LocallyFinite] (hG : G.Connected) {d : ℕ}
    (hreg : G.IsRegularOfDegree d) {s : ℝ} (hs : 0 ≤ s)
    (hs_lt : s < crowdCriticalS (Fintype.card V)) :
    Tendsto (fun N : ℕ+ ↦ crowdSimplexMeasure hG (crowdChatRate_lt_one (s := s) N) N)
      atTop (𝓝 (diracProba (uniformSimplex V))) :=
  tendsto_dirac_of_compactSpace_unique_stationaryPoint
    (fun N ↦ isReversibleMeasure_crowdSimplexMeasure hG (crowdChatRate_lt_one N) N)
    (hasSubseqFluidLimit_crowdSimplexKernel hG hs)
    (isStationaryPoint_crowdFlow_uniformSimplex hG hreg hs)
    (fun _ hy ↦ eq_uniformSimplex_of_isStationaryPoint_lt_crowdCriticalS hG hreg hs hs_lt hy)

/-- Concrete non-degenerate joint instantiation on the triangle graph `K_3`
(`⊤ : SimpleGraph (Fin 3)`, `2`-regular and connected) at sensitivity `s = 2 < s^*`:
the rescaled product-form stationary distributions converge weakly to
`diracProba (uniformSimplex (Fin 3))` (`(1/3, 1/3, 1/3)`). -/
theorem tendsto_crowdSimplexMeasure_uniformSimplex_completeGraph_fin3_two :
    Tendsto
      (fun N : ℕ+ ↦ crowdSimplexMeasure
        (SimpleGraph.connected_top (V := Fin 3)) (crowdChatRate_lt_one (s := (2 : ℝ)) N) N)
      atTop (𝓝 (diracProba (uniformSimplex (Fin 3)))) := by
  have hreg : (⊤ : SimpleGraph (Fin 3)).IsRegularOfDegree 2 := by
    intro v
    fin_cases v <;> decide
  have hs_lt : (2 : ℝ) < crowdCriticalS (Fintype.card (Fin 3)) := by
    rw [Fintype.card_fin]
    linarith [crowdCriticalS_three_bounds.1]
  exact tendsto_crowdSimplexMeasure_uniformSimplex_of_lt_crowdCriticalS
    (SimpleGraph.connected_top (V := Fin 3)) hreg (by norm_num) hs_lt

end StationaryLimitApplications

end Papers.arxiv_1009_5021
