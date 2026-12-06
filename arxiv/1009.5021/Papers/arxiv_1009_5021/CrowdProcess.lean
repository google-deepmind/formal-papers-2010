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

public import Papers.arxiv_1009_5021.CrowdSamplePath

import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Conditional Transition Kernels and Stationary Reversibility of Uniformized Crowd Paths

Identifies the time-$t$ marginal distribution of `crowdCTMCRaw N · t` under `crowdPathMeasure` with
`crowdConfigKernel` ($\exp(t Q^N)$), proves `IsCondTransitionKernel` for `crowdScaledPath` under
both deterministic initial conditions (`crowdPathMeasure`) and the product-form stationary law
(`crowdStationaryPathMeasure`), and establishes process-level two-time reversibility
`integral_pair_swap_crowdStationaryPathMeasure` for Section 5 of Jean-Yves Le Boudec
(`arXiv:1009.5021v4`).

## Main declarations

- `Papers.arxiv_1009_5021.crowdPathMeasure_map_crowdCTMCRaw`: time-$t$ marginal of `crowdCTMCRaw`
  equals `crowdConfigKernel`.
- `Papers.arxiv_1009_5021.crowdPathMeasure_map_crowdScaledPath`: time-$t$ marginal of
  `crowdScaledPath` equals `crowdSimplexKernel` at `scaleConfig V N n₀`.
- `Papers.arxiv_1009_5021.isCondTransitionKernel_crowdScaledPath`: conditional transition kernel
  bridge for deterministic initial configurations.
- `Papers.arxiv_1009_5021.crowdStationaryPathMeasure`,
  `Papers.arxiv_1009_5021.crowdStationaryPathMeasure_map_eval_zero`,
  `Papers.arxiv_1009_5021.isCondTransitionKernel_crowdStationaryPathMeasure`,
  `Papers.arxiv_1009_5021.integral_pair_swap_crowdStationaryPathMeasure`: stationary Skorokhod
  path law and process-level Theorem 3 (Section 5, `ex.tex:35-38`).

## Source correspondence

Corresponds to `ex.tex` (Section 5, lines 22--45, Theorem 3) and
`assu.tex` (Section 2, lines 26--52).
-/

public section

namespace Papers.arxiv_1009_5021

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped BoundedContinuousFunction ENNReal Matrix NNReal ProbabilityTheory Topology

section UniformizedCTMCProcess

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma dirac_compProd {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass α] (a : α) (κ : Kernel α β) [IsSFiniteKernel κ] :
    Measure.dirac a ⊗ₘ κ = (κ a).map (Prod.mk a) := by
  ext s hs
  rw [Measure.dirac_compProd_apply hs, Measure.map_apply measurable_prodMk_left hs]

/-- Marginal distribution of `crowdCTMCRaw N · t` under `crowdPathMeasure` matches
`crowdConfigKernel G hc1 N t n₀` ($\exp(t Q^N)$). -/
theorem crowdPathMeasure_map_crowdCTMCRaw [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected)
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (N : ℕ+) (n₀ : CrowdConfig V N) (t : ℝ≥0) :
    (crowdPathMeasure hG hc0 hc1 N n₀).map (fun ω ↦ crowdCTMCRaw N ω t) =
      crowdConfigKernel G hc1 N t n₀ := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr N.pos
  let _ : IsProbabilityMeasure (expMeasure (N : ℝ)) := isProbabilityMeasure_expMeasure hN_pos
  let μ₁ := Kernel.markovChainKernel (crowdUnifKernel hG hc0 hc1 N) n₀
  let μ₂ : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ expMeasure (N : ℝ)
  have hraw_meas : Measurable (fun ω : CrowdSampleSpace V N ↦ crowdCTMCRaw N ω t) :=
    measurable_crowdCTMCRaw N t
  ext s _
  have hs_fin : s.Finite := Set.toFinite s
  rw [Measure.map_apply hraw_meas hs_fin.measurableSet]
  have heq_single (n : CrowdConfig V N) :
      crowdPathMeasure hG hc0 hc1 N n₀ {ω | crowdCTMCRaw N ω t = n} =
        crowdConfigKernel G hc1 N t n₀ {n} := by
    rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with rfl | ht_pos
    · have h0 : {ω : CrowdSampleSpace V N | crowdCTMCRaw N ω 0 = n} =
          {Z : ℕ → CrowdConfig V N | Z 0 = n} ×ˢ Set.univ := by
        ext ⟨Z, ξ⟩
        simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_univ, and_true]
        by_cases hgood : GoodArrivals ξ
        · have h1 : arrivalSum 0 ξ ≤ ((0 : ℝ≥0) : ℝ) := by simp
          have h2 : ((0 : ℝ≥0) : ℝ) < arrivalSum 1 ξ := by
            simpa [arrivalSum_succ] using hgood.pos 0
          have hep := arrivalEpochCount_eq_of_good hgood h1 h2
          rw [crowdCTMCRaw_of_good N hgood 0, hep]
        · rw [crowdCTMCRaw_of_not_good N hgood 0]
      change (μ₁.prod μ₂) {ω | crowdCTMCRaw N ω 0 = n} = crowdConfigKernel G hc1 N 0 n₀ {n}
      rw [h0, Measure.prod_prod, measure_univ, mul_one]
      have hZ0 : μ₁ {Z : ℕ → CrowdConfig V N | Z 0 = n} =
          (μ₁.map (fun Z ↦ Z 0)) {n} := by
        rw [Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton n)]
        rfl
      rw [hZ0]
      have hmap0 : μ₁.map (fun Z ↦ Z 0) = Measure.dirac n₀ := by
        dsimp only [μ₁]
        rw [Kernel.markovChainKernel_apply]
        exact TauCeti.Probability.markovChainLaw_map_eval_zero _ _
      rw [hmap0, crowdConfigKernel_apply_singleton]
      simp only [crowdSemigroup_zero, Measure.dirac_apply' _ (measurableSet_singleton n)]
      by_cases hn : n₀ = n
      · subst hn; simp
      · simp [hn, Matrix.one_apply_ne hn]
    · let C (m : ℕ) : Set (ℕ → ℝ) :=
        {ξ | (∀ k, 0 < ξ k) ∧ arrivalSum m ξ ≤ (t : ℝ) ∧ (t : ℝ) < arrivalSum (m + 1) ξ}
      have hC_meas (m : ℕ) : MeasurableSet (C m) := by
        rw [show C m = (⋂ k : ℕ, {ξ | 0 < ξ k}) ∩
            ({ξ | arrivalSum m ξ ≤ (t : ℝ)} ∩ {ξ | (t : ℝ) < arrivalSum (m + 1) ξ}) by
          ext ξ; simp [C]]
        simp only [arrivalSum_def]
        exact (MeasurableSet.iInter fun k ↦ measurableSet_lt measurable_const
          (measurable_pi_apply k)).inter
          ((measurableSet_le (Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j)
            measurable_const).inter
          (measurableSet_lt measurable_const
            (Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j)))
      have hC_disj : Pairwise (Function.onFun Disjoint C) := fun m₁ m₂ hne ↦
        Set.disjoint_left.mpr fun ξ h1 h2 ↦ by
          have hsm : StrictMono (fun k ↦ arrivalSum k ξ) := strictMono_nat_of_lt_succ fun k ↦ by
            rw [arrivalSum_succ]; linarith [h1.1 k]
          rcases lt_or_gt_of_ne hne with hlt | hlt
          · linarith [h1.2.2, h2.2.1, hsm.monotone (show m₁ + 1 ≤ m₂ by omega)]
          · linarith [h2.2.2, h1.2.1, hsm.monotone (show m₂ + 1 ≤ m₁ by omega)]
      have hae_cover : ∀ᵐ ξ ∂μ₂, ξ ∈ ⋃ m : ℕ, C m := by
        filter_upwards [ae_goodArrivals N] with ξ hgood
        obtain ⟨m, hm1, hm2⟩ := arrivalSum_cell_of_good hgood t
        exact Set.mem_iUnion.mpr ⟨m, hgood.pos, hm1, hm2⟩
      have hae_prod :
          ({ω : CrowdSampleSpace V N | crowdCTMCRaw N ω t = n} :
              Set (CrowdSampleSpace V N)) =ᵐ[μ₁.prod μ₂]
            ⋃ m : ℕ, {Z : ℕ → CrowdConfig V N | Z m = n} ×ˢ C m := by
        have hgood_ae : ∀ᵐ ω ∂(μ₁.prod μ₂), GoodArrivals ω.2 :=
          Measure.quasiMeasurePreserving_snd.ae (ae_goodArrivals N)
        have hcov_ae : ∀ᵐ ω ∂(μ₁.prod μ₂), ω.2 ∈ ⋃ m : ℕ, C m :=
          Measure.quasiMeasurePreserving_snd.ae hae_cover
        filter_upwards [hgood_ae, hcov_ae] with ⟨Z, ξ⟩ hgood hcov
        obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hcov
        have hep : arrivalEpochCount arrivalSum (t : ℝ) ξ = m :=
          arrivalEpochCount_eq_of_good hgood hm.2.1 hm.2.2
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_prod,
          crowdCTMCRaw_of_good N hgood t, hep]
        refine ⟨fun h ↦ ⟨m, h, hm⟩, fun ⟨m', hm'1, hm'2⟩ ↦ ?_⟩
        have heq_m : m = m' := by
          by_contra hne
          exact Set.disjoint_left.mp (hC_disj hne) hm hm'2
        exact heq_m ▸ hm'1
      have hpiece_disj : Pairwise
          (Function.onFun Disjoint fun m : ℕ ↦ {Z : ℕ → CrowdConfig V N | Z m = n} ×ˢ C m) :=
        fun m₁ m₂ hne ↦ Set.disjoint_left.mpr fun ω h1 h2 ↦
          Set.disjoint_left.mp (hC_disj hne) h1.2 h2.2
      have hpiece_meas (m : ℕ) :
          MeasurableSet ({Z : ℕ → CrowdConfig V N | Z m = n} ×ˢ C m) :=
        ((measurableSet_singleton n).preimage (measurable_pi_apply m)).prod (hC_meas m)
      change (μ₁.prod μ₂) {ω | crowdCTMCRaw N ω t = n} = crowdConfigKernel G hc1 N t n₀ {n}
      rw [measure_congr hae_prod, measure_iUnion hpiece_disj hpiece_meas]
      have hpow_stoch (m : ℕ) : IsStochasticMatrix (crowdUnifMatrix G c N ^ m) := by
        have hst := isStochasticMatrix_crowdUnifMatrix hG hc0 hc1 N
        induction m with
        | zero => rw [pow_zero]; exact isStochasticMatrix_one
        | succ k ihk => rw [pow_succ]; exact ihk.mul hst
      have hterm (m : ℕ) :
          (μ₁.prod μ₂) ({Z : ℕ → CrowdConfig V N | Z m = n} ×ˢ C m) =
            ENNReal.ofReal (Real.exp (-((N : ℝ) * (t : ℝ))) *
              (((N : ℝ) * (t : ℝ)) ^ m / (m.factorial : ℝ)) *
              (crowdUnifMatrix G c N ^ m) n₀ n) := by
        rw [Measure.prod_prod]
        have hZ : μ₁ {Z : ℕ → CrowdConfig V N | Z m = n} =
            ((crowdUnifKernel hG hc0 hc1 N ^ m) n₀ {n}) := by
          have h1 : μ₁ {Z : ℕ → CrowdConfig V N | Z m = n} = (μ₁.map fun Z ↦ Z m) {n} := by
            rw [Measure.map_apply (measurable_pi_apply m) (measurableSet_singleton n)]
            rfl
          rw [h1]
          have hmap : μ₁.map (fun Z ↦ Z m) = (crowdUnifKernel hG hc0 hc1 N ^ m) n₀ := by
            dsimp only [μ₁]
            rw [← Kernel.map_apply _ (measurable_pi_apply m), Kernel.markovChainKernel_map_eval]
          rw [hmap]
        have hZ_enn : ((crowdUnifKernel hG hc0 hc1 N ^ m) n₀ {n}) =
            ENNReal.ofReal ((crowdUnifMatrix G c N ^ m) n₀ n) := by
          rw [← crowdUnifKernel_pow_apply_singleton hG hc0 hc1 N m n₀ n,
            ENNReal.ofReal_toReal (measure_ne_top _ _)]
        have hC_enn : μ₂ (C m) = ENNReal.ofReal
            (Real.exp (-((N : ℝ) * (t : ℝ))) * ((N : ℝ) * (t : ℝ)) ^ m / (m.factorial : ℝ)) := by
          simpa [C, arrivalSum_def] using
            canonical_poisson_count_prob (lam := (N : ℝ)) (T := (t : ℝ)) hN_pos ht_pos m
        have hnn1 : 0 ≤ (crowdUnifMatrix G c N ^ m) n₀ n := (hpow_stoch m).nonneg n₀ n
        rw [hZ, hZ_enn, hC_enn, ← ENNReal.ofReal_mul hnn1,
          mul_comm ((crowdUnifMatrix G c N ^ m) n₀ n)]
        congr 1
        ring
      simp_rw [hterm]
      have hhasSum := Matrix.hasSum_exp_smul_uniformizedChain_apply (crowdGenerator G c N)
        hN_pos.ne' (t : ℝ) n₀ n
      have hnn_term (m : ℕ) : 0 ≤ Real.exp (-((N : ℝ) * (t : ℝ))) *
          (((N : ℝ) * (t : ℝ)) ^ m / (m.factorial : ℝ)) * (crowdUnifMatrix G c N ^ m) n₀ n := by
        exact mul_nonneg (by positivity) ((hpow_stoch m).nonneg n₀ n)
      simp_rw [crowdUnifMatrix_def] at hnn_term ⊢
      rw [← ENNReal.ofReal_tsum_of_nonneg hnn_term hhasSum.summable, hhasSum.tsum_eq,
        crowdConfigKernel_apply_singleton, crowdSemigroup_def, crowdGenerator_def]
  have hpre_eq : (fun ω : CrowdSampleSpace V N ↦ crowdCTMCRaw N ω t) ⁻¹' s =
      ⋃ n ∈ s, {ω | crowdCTMCRaw N ω t = n} := by
    ext ω
    simp
  have hdisj_pre : s.PairwiseDisjoint fun n ↦ {ω : CrowdSampleSpace V N | crowdCTMCRaw N ω t = n} :=
    fun n₁ _ n₂ _ hne ↦ Set.disjoint_left.mpr fun ω h1 h2 ↦ hne (h1.symm.trans h2)
  have hdisj_sing : s.PairwiseDisjoint fun n : CrowdConfig V N ↦ ({n} : Set (CrowdConfig V N)) :=
    fun n₁ _ n₂ _ hne ↦ by simp [hne]
  have hs_eq : s = ⋃ n ∈ s, {n} := by ext x; simp
  have h_lhs : crowdPathMeasure hG hc0 hc1 N n₀ ((fun ω ↦ crowdCTMCRaw N ω t) ⁻¹' s) =
      ∑' (p : s), crowdPathMeasure hG hc0 hc1 N n₀ {ω | crowdCTMCRaw N ω t = p.1} := by
    rw [hpre_eq]
    exact measure_biUnion hs_fin.countable hdisj_pre fun n _ ↦ hraw_meas (measurableSet_singleton n)
  have h_rhs : crowdConfigKernel G hc1 N t n₀ s =
      ∑' (p : s), crowdConfigKernel G hc1 N t n₀ {p.1} := by
    conv_lhs => rw [hs_eq]
    exact measure_biUnion hs_fin.countable hdisj_sing fun n _ ↦ measurableSet_singleton n
  rw [h_lhs, h_rhs]
  exact tsum_congr fun p ↦ heq_single p.1

/-- Time-`$t$` marginal distribution of `crowdScaledPath N · t` under `crowdPathMeasure` equals
`crowdSimplexKernel G hc1 N t (scaleConfig V N n₀)`. -/
theorem crowdPathMeasure_map_crowdScaledPath [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (N : ℕ+) (n₀ : CrowdConfig V N)
    (t : ℝ≥0) :
    (crowdPathMeasure hG hc0 hc1 N n₀).map (fun ω ↦ crowdScaledPath N ω t) =
      crowdSimplexKernel G hc1 N t (scaleConfig V N n₀) := by
  have hcomp : (fun ω ↦ crowdScaledPath N ω t) =
      scaleConfig V N ∘ (fun ω ↦ crowdCTMCRaw N ω t) := rfl
  have hscale_meas : Measurable (scaleConfig V N) := measurable_of_finite _
  have hraw_meas : Measurable (fun ω : CrowdSampleSpace V N ↦ crowdCTMCRaw N ω t) :=
    measurable_crowdCTMCRaw N t
  rw [hcomp, ← Measure.map_map hscale_meas hraw_meas,
    crowdPathMeasure_map_crowdCTMCRaw hG hc0 hc1 N n₀ t, crowdSimplexKernel_apply_scaleConfig]

private lemma crowdPathMeasure_map_crowdScaledPath_zero [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (N : ℕ+) (n₀ : CrowdConfig V N) :
    (∀ᵐ ω ∂(crowdPathMeasure hG hc0 hc1 N n₀),
      crowdScaledPath N ω 0 = scaleConfig V N n₀) ∧
    (crowdPathMeasure hG hc0 hc1 N n₀).map (fun ω ↦ crowdScaledPath N ω 0) =
      Measure.dirac (scaleConfig V N n₀) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr N.pos
  let _ : IsProbabilityMeasure (expMeasure (N : ℝ)) := isProbabilityMeasure_expMeasure hN_pos
  have hlaw0 : (crowdPathMeasure hG hc0 hc1 N n₀).map (fun ω ↦ crowdCTMCRaw N ω 0) =
      Measure.dirac n₀ := by
    rw [crowdPathMeasure_map_crowdCTMCRaw hG hc0 hc1 N n₀ 0]
    ext s _
    have heq_single (n : CrowdConfig V N) :
        crowdConfigKernel G hc1 N 0 n₀ {n} = Measure.dirac n₀ {n} := by
      rw [crowdConfigKernel_apply_singleton]
      simp only [crowdSemigroup_zero, Measure.dirac_apply' _ (measurableSet_singleton n)]
      by_cases hn : n₀ = n
      · subst hn; simp
      · simp [hn, Matrix.one_apply_ne hn]
    have hs_eq : s = ⋃ n ∈ s, {n} := by ext x; simp
    have hdisj_sing : s.PairwiseDisjoint fun n : CrowdConfig V N ↦ ({n} : Set (CrowdConfig V N)) :=
      fun n₁ _ n₂ _ hne ↦ by simp [hne]
    have h_lhs : crowdConfigKernel G hc1 N 0 n₀ s =
        ∑' (p : s), crowdConfigKernel G hc1 N 0 n₀ {p.1} := by
      conv_lhs => rw [hs_eq]
      exact measure_biUnion (Set.toFinite s).countable hdisj_sing
        fun n _ ↦ measurableSet_singleton n
    have h_rhs : Measure.dirac n₀ s = ∑' (p : s), Measure.dirac n₀ {p.1} := by
      conv_lhs => rw [hs_eq]
      exact measure_biUnion (Set.toFinite s).countable hdisj_sing
        fun n _ ↦ measurableSet_singleton n
    rw [h_lhs, h_rhs]
    exact tsum_congr fun p ↦ heq_single p.1
  have hraw_meas0 : Measurable (fun ω : CrowdSampleSpace V N ↦ crowdCTMCRaw N ω 0) :=
    measurable_crowdCTMCRaw N 0
  have hae0 : ∀ᵐ ω ∂(crowdPathMeasure hG hc0 hc1 N n₀),
      crowdScaledPath N ω 0 = scaleConfig V N n₀ := by
    have hae_raw : ∀ᵐ ω ∂(crowdPathMeasure hG hc0 hc1 N n₀), crowdCTMCRaw N ω 0 = n₀ :=
      HasLaw.ae_eq_of_dirac ⟨hraw_meas0.aemeasurable, hlaw0⟩
    filter_upwards [hae_raw] with ω hω
    simp [crowdScaledPath_apply, hω]
  refine ⟨hae0, ?_⟩
  rw [Measure.map_congr hae0, Measure.map_const, measure_univ, one_smul]

/-- Under `crowdPathMeasure hG hc0 hc1 N n₀`, `crowdScaledPath N` has conditional transition
kernel `crowdSimplexKernel G hc1 N`. -/
theorem isCondTransitionKernel_crowdScaledPath [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (N : ℕ+) (n₀ : CrowdConfig V N) :
    IsCondTransitionKernel (crowdScaledPath N) (crowdPathMeasure hG hc0 hc1 N n₀)
      (crowdSimplexKernel G hc1 N) := by
  intro t
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr N.pos
  let _ : IsProbabilityMeasure (expMeasure (N : ℝ)) := isProbabilityMeasure_expMeasure hN_pos
  have hY_meas : Measurable (crowdScaledPath (V := V) N) := measurable_crowdScaledPath N
  have heval (s : ℝ≥0) : Measurable (fun ω ↦ crowdScaledPath N ω s) :=
    SkorokhodSpace.measurable_comp_eval_of_secondCountable hY_meas s
  obtain ⟨hae0, hmap0⟩ := crowdPathMeasure_map_crowdScaledPath_zero hG hc0 hc1 N n₀
  have hmapt := crowdPathMeasure_map_crowdScaledPath hG hc0 hc1 N n₀ t
  have hpair : (crowdPathMeasure hG hc0 hc1 N n₀).map
      (fun ω ↦ (crowdScaledPath N ω 0, crowdScaledPath N ω t)) =
      ((crowdPathMeasure hG hc0 hc1 N n₀).map (fun ω ↦ crowdScaledPath N ω t)).map
        (Prod.mk (scaleConfig V N n₀)) := by
    rw [Measure.map_map measurable_prodMk_left (heval t)]
    refine Measure.map_congr ?_
    filter_upwards [hae0] with ω hω
    simp [hω]
  rw [hpair, hmapt, hmap0, dirac_compProd]

/-- Stationary path-space probability measure of $Y^N$ on `CrowdSampleSpace V N` started from the
product-form stationary law `crowdStatPMF hG hc1 N`. -/
noncomputable def crowdStationaryPathMeasure [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) (N : ℕ+) :
    Measure (CrowdSampleSpace V N) :=
  (crowdStatPMF hG hc1 N).toMeasure.bind (fun n₀ ↦ crowdPathMeasure hG hc0 hc1.le N n₀)

/-- `crowdStationaryPathMeasure hG hc0 hc1 N` is a probability measure. -/
instance instIsProbabilityMeasureCrowdStationaryPathMeasure [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) (N : ℕ+) :
    IsProbabilityMeasure (crowdStationaryPathMeasure hG hc0 hc1 N) :=
  MeasureTheory.isProbabilityMeasure_bind (m := (crowdStatPMF hG hc1 N).toMeasure)
    (measurable_of_finite _).aemeasurable (Eventually.of_forall fun _ ↦ inferInstance)

/-- Time-`0` marginal of `crowdStationaryPathMeasure` equals `crowdSimplexMeasure`. -/
theorem crowdStationaryPathMeasure_map_eval_zero [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) (N : ℕ+) :
    (crowdStationaryPathMeasure hG hc0 hc1 N).map (fun ω ↦ crowdScaledPath N ω 0) =
      (crowdSimplexMeasure hG hc1 N : Measure (Simplex V)) := by
  have hY_meas : Measurable (crowdScaledPath (V := V) N) := measurable_crowdScaledPath N
  have heval0 : Measurable (fun ω ↦ crowdScaledPath N ω 0) :=
    SkorokhodSpace.measurable_comp_eval_of_secondCountable hY_meas 0
  have hscale_meas : Measurable (scaleConfig V N) := measurable_of_finite _
  dsimp only [crowdStationaryPathMeasure]
  rw [Measure.map_bind (measurable_of_finite _).aemeasurable heval0.aemeasurable]
  simp_rw [fun n₀ ↦ (crowdPathMeasure_map_crowdScaledPath_zero hG hc0 hc1.le N n₀).2]
  rw [Measure.bind_dirac_eq_map _ hscale_meas, crowdSimplexMeasure_toMeasure]

/-- Under `crowdStationaryPathMeasure`, `crowdScaledPath N` has conditional transition kernel
`crowdSimplexKernel G hc1.le N`. -/
theorem isCondTransitionKernel_crowdStationaryPathMeasure [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) (N : ℕ+) :
    IsCondTransitionKernel (crowdScaledPath N) (crowdStationaryPathMeasure hG hc0 hc1 N)
      (crowdSimplexKernel G hc1.le N) := by
  intro t
  have hY_meas : Measurable (crowdScaledPath (V := V) N) := measurable_crowdScaledPath N
  have heval (s : ℝ≥0) : Measurable (fun ω ↦ crowdScaledPath N ω s) :=
    SkorokhodSpace.measurable_comp_eval_of_secondCountable hY_meas s
  have hpair_meas : Measurable (fun ω ↦ (crowdScaledPath N ω 0, crowdScaledPath N ω t)) :=
    (heval 0).prodMk (heval t)
  have hscale_meas : Measurable (scaleConfig V N) := measurable_of_finite _
  rw [crowdStationaryPathMeasure_map_eval_zero hG hc0 hc1 N]
  dsimp only [crowdStationaryPathMeasure]
  rw [Measure.map_bind (measurable_of_finite _).aemeasurable hpair_meas.aemeasurable]
  have heach (n₀ : CrowdConfig V N) :
      (crowdPathMeasure hG hc0 hc1.le N n₀).map
          (fun ω ↦ (crowdScaledPath N ω 0, crowdScaledPath N ω t)) =
        (crowdSimplexKernel G hc1.le N t (scaleConfig V N n₀)).map
          (Prod.mk (scaleConfig V N n₀)) := by
    have hcond := isCondTransitionKernel_crowdScaledPath hG hc0 hc1.le N n₀ t
    have hmap0 := (crowdPathMeasure_map_crowdScaledPath_zero hG hc0 hc1.le N n₀).2
    rw [hcond, hmap0, dirac_compProd]
  simp_rw [heach]
  rw [crowdSimplexMeasure_toMeasure]
  ext s hs
  rw [Measure.bind_apply hs (measurable_of_finite _).aemeasurable,
    Measure.compProd_apply hs]
  change (∫⁻ n₀, ((crowdSimplexKernel G hc1.le N t (scaleConfig V N n₀)).map
      (Prod.mk (scaleConfig V N n₀))) s ∂(crowdStatPMF hG hc1 N).toMeasure) =
    ∫⁻ y, crowdSimplexKernel G hc1.le N t y (Prod.mk y ⁻¹' s)
      ∂((crowdStatPMF hG hc1 N).toMeasure.map (scaleConfig V N))
  rw [lintegral_map (by exact Kernel.measurable_kernel_prodMk_left hs) hscale_meas]
  refine lintegral_congr fun n₀ ↦ ?_
  rw [Measure.map_apply measurable_prodMk_left hs]

/-- Under `crowdStationaryPathMeasure`, the càdlàg process `crowdScaledPath N` satisfies two-time
path symmetry for all `t ≥ 0` and all bounded continuous pair observables
`h : (Simplex V × Simplex V) →ᵇ ℝ`. -/
theorem integral_pair_swap_crowdStationaryPathMeasure [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) (N : ℕ+) (t : ℝ≥0)
    (h : (Simplex V × Simplex V) →ᵇ ℝ) :
    ∫ ω, h (crowdScaledPath N ω 0, crowdScaledPath N ω t)
        ∂(crowdStationaryPathMeasure hG hc0 hc1 N) =
      ∫ ω, h (crowdScaledPath N ω t, crowdScaledPath N ω 0)
        ∂(crowdStationaryPathMeasure hG hc0 hc1 N) := by
  have hsupp : (crowdSimplexMeasure hG hc1 N : Measure (Simplex V)) (crowdSupport V N)ᶜ = 0 :=
    (isReversibleMeasure_crowdSimplexMeasure hG hc1 N).1
  exact (isReversibleMeasure_iff_integral_pair_swap (measurable_crowdScaledPath N)
    (isCondTransitionKernel_crowdStationaryPathMeasure hG hc0 hc1 N)
    (crowdStationaryPathMeasure_map_eval_zero hG hc0 hc1 N) hsupp).mp
    (isReversibleMeasure_crowdSimplexMeasure hG hc1 N) t h

end UniformizedCTMCProcess

end Papers.arxiv_1009_5021
