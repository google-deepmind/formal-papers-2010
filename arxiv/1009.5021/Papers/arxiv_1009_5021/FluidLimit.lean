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

public import Papers.arxiv_1009_5021.Defs
public import Mathlib.MeasureTheory.Measure.Tight

import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.Topology.Sequences
import TauCeti.MeasureTheory.Measure.Prokhorov

/-!
# Stationary Behaviour of Fluid Limits of Reversible Processes

Formalizes Theorems 1 and 2 and Corollary 1 of Jean-Yves Le Boudec's paper
*The Stationary Behaviour of Fluid Limits of Reversible Processes is Concentrated on
Stationary Points* (`arXiv:1009.5021v4`):
1. Every probability measure making a space-continuous semi-flow reversible concentrates full mass
   on its stationary set (`measure_stationarySet_eq_one_of_isReversibleSemiFlow`); in particular,
   a continuous semi-flow without stationary points admits no reversible probability measure.
2. Every weak limit point $\Pi$ of stationary reversible measures $(\Pi^N)$ under the
   subsequential fluid-limit hypothesis (`HasSubseqFluidLimit`) — and under the literal
   full-sequence `HasFluidLimit` when supports approximate all points of $E$ — makes the fluid
   limit $\varphi$ reversible and therefore concentrates on the stationary points of $\varphi$
   (`isReversibleSemiFlow_of_mapClusterPt_isReversibleMeasure`,
   `measure_stationarySet_eq_one_of_mapClusterPt_isReversibleMeasure`).
3. If $(\Pi^N)$ is tight (in particular if $E$ is compact) and $\varphi$ has a unique stationary
   point $y^*$, then $(\Pi^N)$ converges weakly to $\delta_{y^*}$
   (`tendsto_dirac_of_isTightMeasureSet_unique_stationaryPoint`,
   `tendsto_dirac_of_compactSpace_unique_stationaryPoint`).

## Main declarations

- **Section 3 (Theorem 1)**:
  `Papers.arxiv_1009_5021.measure_compl_stationarySet_eq_zero_of_isReversibleSemiFlow`,
  `Papers.arxiv_1009_5021.measure_stationarySet_eq_one_of_isReversibleSemiFlow`,
  `Papers.arxiv_1009_5021.not_isReversibleSemiFlow_of_stationarySet_empty`.
- **Section 4 (Theorem 2)**:
  `Papers.arxiv_1009_5021.isReversibleSemiFlow_of_tendsto_isReversibleMeasure`,
  `Papers.arxiv_1009_5021.isReversibleSemiFlow_of_mapClusterPt_isReversibleMeasure`,
  `Papers.arxiv_1009_5021.measure_stationarySet_eq_one_of_mapClusterPt_isReversibleMeasure`,
  `Papers.arxiv_1009_5021.isReversibleSemiFlow_of_mapClusterPt_hasFluidLimit`,
  `Papers.arxiv_1009_5021.measure_stationarySet_eq_one_of_mapClusterPt_hasFluidLimit`,
  `Papers.arxiv_1009_5021.measure_stationarySet_eq_one_of_mapClusterPt_skorokhodProcess`.
- **Section 4 (Corollary 1)**:
  `Papers.arxiv_1009_5021.tendsto_dirac_of_isTightMeasureSet_unique_stationaryPoint`,
  `Papers.arxiv_1009_5021.tendsto_dirac_of_isTightMeasureSet_hasFluidLimit`,
  `Papers.arxiv_1009_5021.tendsto_dirac_of_compactSpace_unique_stationaryPoint`,
  `Papers.arxiv_1009_5021.tendsto_dirac_of_compactSpace_hasFluidLimit`.

## Source correspondence

Corresponds to `rev.tex` (Sections 3 and 4):
- Section 3, Theorem 1 (lines 2--4): `measure_stationarySet_eq_one_of_isReversibleSemiFlow`,
  `measure_compl_stationarySet_eq_zero_of_isReversibleSemiFlow`.
- Section 3, remark on empty stationary set (line 84):
  `not_isReversibleSemiFlow_of_stationarySet_empty`.
- Section 4, Theorem 2 (lines 89--92): `isReversibleSemiFlow_of_mapClusterPt_isReversibleMeasure`,
  `measure_stationarySet_eq_one_of_mapClusterPt_isReversibleMeasure`, and process/dense-support
  forms `measure_stationarySet_eq_one_of_mapClusterPt_hasFluidLimit`,
  `measure_stationarySet_eq_one_of_mapClusterPt_skorokhodProcess`.
- Section 4, Corollary 1 (lines 153--167):
  `tendsto_dirac_of_isTightMeasureSet_unique_stationaryPoint`,
  `tendsto_dirac_of_isTightMeasureSet_hasFluidLimit`,
  `tendsto_dirac_of_compactSpace_unique_stationaryPoint`,
  `tendsto_dirac_of_compactSpace_hasFluidLimit`.

## Formalization notes

See `Papers/arxiv_1009_5021/README.md` (`## Formalization Notes`) and
`Papers/arxiv_1009_5021/Errata.lean`: the proof of Theorem 2 (`rev.tex:127-130`) invokes
full-sequence Hypothesis 1 along a subsequence $(N_k)$; Theorem 2 and Corollary 1 hold verbatim
under `HasSubseqFluidLimit` and under literal `HasFluidLimit` whenever `supp N` asymptotically
approximates every point of $E$.
-/

public section

namespace Papers.arxiv_1009_5021

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped BoundedContinuousFunction ENNReal NNReal ProbabilityTheory Topology

/-! ### 1. Reversible continuous semi-flows concentrate on stationary points -/

section Theorem1

variable {E : Type*} [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]

/-- On a Polish Borel space $E$, any probability measure making a space-continuous semi-flow `φ`
reversible assigns measure zero to the complement of the stationary set of `φ`. -/
theorem measure_compl_stationarySet_eq_zero_of_isReversibleSemiFlow {φ : ℝ → E → E}
    (hφ : Dynamics.Semigroup.IsContinuousSemigroup φ) (π : ProbabilityMeasure E)
    (hrev : Dynamics.Semigroup.IsReversibleSemigroup φ (π : Measure E)) :
    (π : Measure E) (Dynamics.Semigroup.stationarySet φ)ᶜ = 0 :=
  Dynamics.Semigroup.measure_compl_stationarySet_eq_zero_of_isReversibleSemigroup_polish hφ hrev

/-- On a Polish Borel space $E$, every probability measure making a space-continuous semi-flow `φ`
reversible concentrates full mass on the stationary set of `φ`. -/
theorem measure_stationarySet_eq_one_of_isReversibleSemiFlow {φ : ℝ → E → E}
    (hφ : Dynamics.Semigroup.IsContinuousSemigroup φ) (π : ProbabilityMeasure E)
    (hrev : Dynamics.Semigroup.IsReversibleSemigroup φ (π : Measure E)) :
    (π : Measure E) (Dynamics.Semigroup.stationarySet φ) = 1 :=
  Dynamics.Semigroup.measure_stationarySet_eq_one_of_isReversibleSemigroup_polish hφ hrev

/-- A space-continuous semi-flow on a Polish Borel space $E$ with empty stationary set cannot be
reversible under any probability measure. -/
theorem not_isReversibleSemiFlow_of_stationarySet_empty {φ : ℝ → E → E}
    (hφ : Dynamics.Semigroup.IsContinuousSemigroup φ)
    (hempty : Dynamics.Semigroup.stationarySet φ = ∅) (π : ProbabilityMeasure E) :
    ¬ Dynamics.Semigroup.IsReversibleSemigroup φ (π : Measure E) :=
  Dynamics.Semigroup.not_isReversibleSemigroup_of_stationarySet_empty_polish
    hφ hempty (π : Measure E)

end Theorem1

/-! ### 2. Continuous convergence and fluid-limit reversibility (Theorem 2) -/

section Theorem2

private lemma tendsto_integral_of_tendsto_probMeasure_of_bcf {E : Type*} [TopologicalSpace E]
    [SecondCountableTopology E] [PseudoMetrizableSpace E] [MeasurableSpace E] [BorelSpace E]
    {xSeq : ℕ → E} {x₀ : E} {μSeq : ℕ → ProbabilityMeasure E} {μ₀ : ProbabilityMeasure E}
    (hx : Tendsto xSeq atTop (𝓝 x₀)) (hμ : Tendsto μSeq atTop (𝓝 μ₀)) (h : (E × E) →ᵇ ℝ) :
    Tendsto (fun k : ℕ ↦ ∫ z, h (xSeq k, z) ∂(μSeq k : Measure E)) atTop
      (𝓝 (∫ z, h (x₀, z) ∂(μ₀ : Measure E))) := by
  have hprod : Tendsto (fun k ↦ (diracProba (xSeq k)).prod (μSeq k)) atTop
      (𝓝 ((diracProba x₀).prod μ₀)) :=
    (ProbabilityMeasure.continuous_prod.tendsto _).comp
      (((continuous_diracProba.tendsto x₀).comp hx).prodMk_nhds hμ)
  have hint := ((ProbabilityMeasure.continuous_integral_boundedContinuousFunction h).tendsto
    ((diracProba x₀).prod μ₀)).comp hprod
  have heval (x : E) (ν : ProbabilityMeasure E) :
      ∫ p, h p ∂(((diracProba x).prod ν : ProbabilityMeasure (E × E)) : Measure (E × E)) =
        ∫ z, h (x, z) ∂(ν : Measure E) := by
    have hdir : (((diracProba x).prod ν : ProbabilityMeasure (E × E)) : Measure (E × E)) =
        (ν : Measure E).map (Prod.mk x) := Measure.dirac_prod x (ν := (ν : Measure E))
    rw [hdir, integral_map measurable_prodMk_left.aemeasurable
      h.continuous.measurable.aestronglyMeasurable]
  simpa only [Function.comp_def, heval] using hint

private lemma eventually_dist_abs_sub_lt_of_tendsto_kernel {E : Type*} [MetricSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {Fsub : ℕ → Set E} {κsub : ℕ → ℝ≥0 → Kernel E E} [∀ k t, IsMarkovKernel (κsub k t)]
    {φ : ℝ → E → E} (hφ : Dynamics.Semigroup.IsContinuousSemigroup φ)
    (hlim : ∀ (y₀ : E) (ψ : ℕ → ℕ), StrictMono ψ → ∀ (x : ℕ → E),
      (∀ j : ℕ, x j ∈ Fsub (ψ j)) → Tendsto x atTop (𝓝 y₀) → ∀ t : ℝ≥0,
        Tendsto (fun j : ℕ ↦ kernelProbabilityMeasure (κsub (ψ j) t) (x j))
          atTop (𝓝 (diracProba (φ (t : ℝ) y₀))))
    (h : (E × E) →ᵇ ℝ) (t : ℝ≥0) (y₀ : E) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∃ K₀ : ℕ, ∀ k ≥ K₀, ∀ x ∈ Fsub k, dist x y₀ < δ →
      |∫ z, h (x, z) ∂(κsub k t x) - h (x, φ (t : ℝ) x)| < ε := by
  classical
  let a (k : ℕ) (x : E) : ℝ := ∫ z, h (x, z) ∂(κsub k t x)
  let aLim : E → ℝ := fun x ↦ h (x, φ (t : ℝ) x)
  have haLim_cont : Continuous aLim :=
    h.continuous.comp (continuous_id.prodMk (hφ.continuous_map t.coe_nonneg))
  have hpoint : ∃ δ₁ > 0, ∃ K₀ : ℕ, ∀ k ≥ K₀, ∀ x ∈ Fsub k, dist x y₀ < δ₁ →
      |a k x - aLim y₀| < ε / 2 := by
    by_contra hnot
    push Not at hnot
    have hEx (n : ℕ) : ∃ k : ℕ, n ≤ k ∧ ∃ x ∈ Fsub k, dist x y₀ < 1 / ((n : ℝ) + 1) ∧
        ε / 2 ≤ |a k x - aLim y₀| := by
      obtain ⟨k, hk, x, hxF, hxdist, hxle⟩ :=
        hnot (1 / ((n : ℝ) + 1)) (by positivity) n
      exact ⟨k, hk, x, hxF, hxdist, hxle⟩
    let ψ : ℕ → ℕ := Nat.rec (Nat.find (hEx 0)) fun _ prev ↦ Nat.find (hEx (prev + 1))
    have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun j ↦ by
      have hge := (Nat.find_spec (hEx (ψ j + 1))).1
      exact Nat.lt_of_succ_le hge
    have hψ_prop (j : ℕ) : (j : ℕ) ≤ ψ j ∧ ∃ x ∈ Fsub (ψ j),
        dist x y₀ < 1 / ((j : ℝ) + 1) ∧ ε / 2 ≤ |a (ψ j) x - aLim y₀| := by
      induction j with
      | zero =>
        obtain ⟨h0, x, hxF, hxd, hxle⟩ := Nat.find_spec (hEx 0)
        exact ⟨h0, x, hxF, hxd, hxle⟩
      | succ j ih =>
        obtain ⟨hge, x, hxF, hxd, hxle⟩ := Nat.find_spec (hEx (ψ j + 1))
        have hj1 : j + 1 ≤ ψ (j + 1) := le_trans (Nat.succ_le_succ ih.1) hge
        have hj_le : (j + 1 : ℝ) ≤ (ψ j + 1 : ℕ) := by
          exact_mod_cast Nat.succ_le_succ ih.1
        have hlt_inv : 1 / ((ψ j + 1 : ℕ) + (1 : ℝ)) ≤ 1 / ((j + 1 : ℝ) + 1) := by
          gcongr
        have hlt_x : dist x y₀ < 1 / (((j + 1 : ℕ) : ℝ) + 1) := by
          simpa only [Nat.cast_add, Nat.cast_one] using lt_of_lt_of_le hxd hlt_inv
        exact ⟨hj1, x, hxF, hlt_x, hxle⟩
    choose x hxF hxdist hxle using fun j ↦ (hψ_prop j).2
    have hx_tend : Tendsto x atTop (𝓝 y₀) := by
      refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ ↦ dist_nonneg)
        (fun j ↦ (hxdist j).le) ?_)
      exact tendsto_one_div_add_atTop_nhds_zero_nat
    have hμ_tend := hlim y₀ ψ hψ_mono x hxF hx_tend t
    have hint_tend := tendsto_integral_of_tendsto_probMeasure_of_bcf hx_tend hμ_tend h
    have hdir : ∫ z : E, h (y₀, z) ∂((diracProba (φ (t : ℝ) y₀) : ProbabilityMeasure E) :
        Measure E) = aLim y₀ := by
      change ∫ z : E, h (y₀, z) ∂Measure.dirac (φ (t : ℝ) y₀) = h (y₀, φ (t : ℝ) y₀)
      exact integral_dirac' (fun z ↦ h (y₀, z)) _
        (h.continuous.comp (continuous_const.prodMk continuous_id)).stronglyMeasurable
    rw [hdir] at hint_tend
    obtain ⟨J, hJ⟩ := Metric.tendsto_atTop.mp hint_tend (ε / 2) (half_pos hε)
    have hJ0 := hJ J le_rfl
    rw [Real.dist_eq] at hJ0
    exact (not_lt_of_ge (hxle J)) hJ0
  obtain ⟨δ₁, hδ₁, K₀, hK₀⟩ := hpoint
  obtain ⟨δ₂, hδ₂, hcont⟩ := Metric.continuousAt_iff.mp haLim_cont.continuousAt (ε / 2)
    (half_pos hε)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, K₀, fun k hk x hxF hxd ↦ ?_⟩
  have h1 := hK₀ k hk x hxF (lt_of_lt_of_le hxd (min_le_left _ _))
  have h2 := hcont (lt_of_lt_of_le hxd (min_le_right _ _))
  rw [Real.dist_eq] at h2
  calc |a k x - aLim x|
      = |(a k x - aLim y₀) - (aLim x - aLim y₀)| := by ring_nf
    _ ≤ |a k x - aLim y₀| + |aLim x - aLim y₀| := abs_sub _ _
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := add_halves ε

private lemma tendsto_integral_of_delta_uniform {E : Type*} [MetricSpace E]
    [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    {Fsub : ℕ → Set E} {μsub : ℕ → ProbabilityMeasure E} {μLim : ProbabilityMeasure E}
    (hμ : Tendsto μsub atTop (𝓝 μLim))
    (hF_ae : ∀ k : ℕ, ∀ᵐ y ∂(μsub k : Measure E), y ∈ Fsub k)
    {f : ℕ → E → ℝ} (hf_meas : ∀ k : ℕ, StronglyMeasurable (f k))
    {M : ℝ} (hf_bdd : ∀ k y, |f k y| ≤ M) (fLim : E →ᵇ ℝ)
    (hfLim_bdd : ∀ y, |fLim y| ≤ M)
    (hunif : ∀ y₀ : E, ∀ ε > 0, ∃ δ > 0, ∃ K₀ : ℕ,
      ∀ k ≥ K₀, ∀ x ∈ Fsub k, dist x y₀ < δ → |f k x - fLim x| < ε) :
    Tendsto (fun k : ℕ ↦ ∫ y, f k y ∂(μsub k : Measure E)) atTop
      (𝓝 (∫ y, fLim y ∂(μLim : Measure E))) := by
  classical
  rw [Metric.tendsto_atTop]
  intro ε hε
  let M₀ : ℝ := max M 1
  have hM₀_pos : 0 < M₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hM_le : M ≤ M₀ := le_max_left _ _
  let ε₁ : ℝ := ε / (4 * (2 * M₀ + 1))
  have hε₁_pos : 0 < ε₁ := by positivity
  have htight := TauCeti.isTightMeasureSet_range_of_tendsto hμ
  obtain ⟨K, hK_comp, hK_tail⟩ :=
    isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp htight
      (ENNReal.ofReal ε₁) (ENNReal.ofReal_pos.mpr hε₁_pos)
  choose δ hδ_pos N hδ_bound using fun y : E ↦ hunif y ε₁ hε₁_pos
  obtain ⟨T, hTK⟩ := hK_comp.elim_finite_subcover (fun y ↦ Metric.ball y (δ y))
    (fun _ ↦ Metric.isOpen_ball) (fun y _ ↦ Set.mem_iUnion.mpr ⟨y, Metric.mem_ball_self (hδ_pos y)⟩)
  let U : Set E := ⋃ y ∈ T, Metric.ball y (δ y)
  have hU_open : IsOpen U := isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball
  have hUc_meas : MeasurableSet Uᶜ := hU_open.isClosed_compl.measurableSet
  let K₀ : ℕ := T.sup N
  have hμ_int := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hμ) fLim
  obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp hμ_int (ε / 2) (half_pos hε)
  refine ⟨max K₀ K₁, fun k hk ↦ ?_⟩
  have hk₀ : K₀ ≤ k := le_trans (le_max_left _ _) hk
  have hk₁ : K₁ ≤ k := le_trans (le_max_right _ _) hk
  have htail_le : (μsub k : Measure E) Uᶜ ≤ ENNReal.ofReal ε₁ :=
    (measure_mono (Set.compl_subset_compl.mpr hTK)).trans
      (hK_tail ((μsub k : ProbabilityMeasure E) : Measure E) (Set.mem_range_self k))
  have htail_real : (μsub k : Measure E).real Uᶜ ≤ ε₁ := by
    rw [Measure.real, ← ENNReal.toReal_ofReal hε₁_pos.le]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top htail_le
  have hfk_int : Integrable (f k) (μsub k : Measure E) :=
    Integrable.of_bound (hf_meas k).aestronglyMeasurable M
      (Eventually.of_forall fun y ↦ (Real.norm_eq_abs _).trans_le (hf_bdd k y))
  have hfLim_int : Integrable fLim (μsub k : Measure E) := fLim.integrable _
  let boundFn : E → ℝ := fun y ↦ ε₁ + Uᶜ.indicator (fun _ ↦ 2 * M₀) y
  have hbound_int : Integrable boundFn (μsub k : Measure E) :=
    (integrable_const ε₁).add ((integrable_const (2 * M₀)).indicator hUc_meas)
  have hae_le : ∀ᵐ y ∂(μsub k : Measure E), ‖f k y - fLim y‖ ≤ boundFn y := by
    filter_upwards [hF_ae k] with y hyF
    rw [Real.norm_eq_abs]
    by_cases hyU : y ∈ U
    · simp only [U, Set.mem_iUnion, exists_prop] at hyU
      obtain ⟨y₀, hy₀T, hy₀_ball⟩ := hyU
      have hN_le : N y₀ ≤ k := (Finset.le_sup hy₀T).trans hk₀
      have hlt := hδ_bound y₀ k hN_le y hyF hy₀_ball
      have hind_nn : 0 ≤ Uᶜ.indicator (fun _ ↦ 2 * M₀) y :=
        Set.indicator_nonneg (fun _ _ ↦ by positivity) y
      dsimp only [boundFn]
      linarith
    · have hyUc : y ∈ Uᶜ := hyU
      dsimp only [boundFn]
      rw [Set.indicator_of_mem hyUc]
      calc |f k y - fLim y|
          ≤ |f k y| + |fLim y| := abs_sub _ _
        _ ≤ M + M := add_le_add (hf_bdd k y) (hfLim_bdd y)
        _ ≤ 2 * M₀ := by linarith
        _ ≤ ε₁ + 2 * M₀ := le_add_of_nonneg_left hε₁_pos.le
  have hdiff_bound :
      |∫ y, f k y ∂(μsub k : Measure E) - ∫ y, fLim y ∂(μsub k : Measure E)| < ε / 2 := by
    calc |∫ y, f k y ∂(μsub k : Measure E) - ∫ y, fLim y ∂(μsub k : Measure E)|
        = ‖∫ y, (f k y - fLim y) ∂(μsub k : Measure E)‖ := by
            rw [← integral_sub hfk_int hfLim_int, Real.norm_eq_abs]
      _ ≤ ∫ y, ‖f k y - fLim y‖ ∂(μsub k : Measure E) := norm_integral_le_integral_norm _
      _ ≤ ∫ y, boundFn y ∂(μsub k : Measure E) :=
            integral_mono_ae (hfk_int.sub hfLim_int).norm hbound_int hae_le
      _ = ε₁ + (μsub k : Measure E).real Uᶜ * (2 * M₀) := by
            dsimp only [boundFn]
            rw [integral_add (integrable_const ε₁) ((integrable_const (2 * M₀)).indicator hUc_meas),
              integral_const, Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul,
              integral_indicator hUc_meas, setIntegral_const, smul_eq_mul, Measure.real]
      _ ≤ ε₁ + ε₁ * (2 * M₀) := by gcongr
      _ = (2 * M₀ + 1) * ε₁ := by ring
      _ = ε / 4 := by
            dsimp only [ε₁]
            have hne : (2 * M₀ + 1 : ℝ) ≠ 0 := by positivity
            field_simp [hne]
      _ < ε / 2 := by linarith
  have hlim_dist := hK₁ k hk₁
  rw [Real.dist_eq] at hlim_dist ⊢
  calc |∫ y, f k y ∂(μsub k : Measure E) - ∫ y, fLim y ∂(μLim : Measure E)|
      = |(∫ y, f k y ∂(μsub k : Measure E) - ∫ y, fLim y ∂(μsub k : Measure E)) +
          (∫ y, fLim y ∂(μsub k : Measure E) - ∫ y, fLim y ∂(μLim : Measure E))| := by ring_nf
    _ ≤ |∫ y, f k y ∂(μsub k : Measure E) - ∫ y, fLim y ∂(μsub k : Measure E)| +
          |∫ y, fLim y ∂(μsub k : Measure E) - ∫ y, fLim y ∂(μLim : Measure E)| := abs_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hdiff_bound hlim_dist
    _ = ε := add_halves ε

variable {E : Type*} [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]

/-- If a subsequence `(μSeq (Nsub k))` of stationary reversible probability measures converges
weakly to `μLim`, and `(κ (Nsub k))` satisfies `HasSubseqFluidLimit` toward `φ`, then `φ` is
reversible under `μLim`. -/
theorem isReversibleSemiFlow_of_tendsto_isReversibleMeasure
    {supp : ℕ+ → Set E} {κ : ℕ+ → ℝ≥0 → Kernel E E} [∀ N t, IsMarkovKernel (κ N t)]
    {μSeq : ℕ+ → ProbabilityMeasure E} {μLim : ProbabilityMeasure E}
    {Nsub : ℕ → ℕ+} (hNsub : StrictMono Nsub)
    (hμ_tend : Tendsto (fun k : ℕ ↦ μSeq (Nsub k)) atTop (𝓝 μLim))
    (hrev : ∀ N : ℕ+, IsReversibleMeasure (supp N) (κ N) (μSeq N))
    {φ : ℝ → E → E} (hlim : HasSubseqFluidLimit supp κ φ) :
    Dynamics.Semigroup.IsReversibleSemigroup φ (μLim : Measure E) := by
  let _ : MetricSpace E := TopologicalSpace.completelyMetrizableMetric E
  have _ : CompleteSpace E := TopologicalSpace.complete_completelyMetrizableMetric E
  have _ : SecondCountableTopology E := inferInstance
  intro t ht h
  let t₀ : ℝ≥0 := ⟨t, ht⟩
  have ht₀ : (t₀ : ℝ) = t := rfl
  let M : ℝ := ‖h‖
  have hM_bdd : ∀ p : E × E, |h p| ≤ M := fun p ↦ (Real.norm_eq_abs _).symm ▸ h.norm_coe_le_norm p
  have ha_sub_lim : ∀ (y₀ : E) (ψ : ℕ → ℕ), StrictMono ψ → ∀ (x : ℕ → E),
      (∀ j : ℕ, x j ∈ supp (Nsub (ψ j))) → Tendsto x atTop (𝓝 y₀) → ∀ s : ℝ≥0,
        Tendsto (fun j : ℕ ↦ kernelProbabilityMeasure (κ (Nsub (ψ j)) s) (x j))
          atTop (𝓝 (diracProba (φ (s : ℝ) y₀))) :=
    fun y₀ ψ hψ x hx s ↦ hlim.2 y₀ (Nsub ∘ ψ) (hNsub.comp hψ) x hx s
  have ha_meas (k : ℕ) : StronglyMeasurable (fun y : E ↦ ∫ z, h (y, z) ∂(κ (Nsub k) t₀ y)) :=
    h.continuous.stronglyMeasurable.integral_kernel_prod_right'
  have ha_bdd (k : ℕ) (y : E) : |∫ z, h (y, z) ∂(κ (Nsub k) t₀ y)| ≤ M := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := M)
      (Eventually.of_forall fun z ↦ (Real.norm_eq_abs _).trans_le (hM_bdd (y, z)))).trans_eq ?_
    simp [measureReal_def]
  let aLim : E →ᵇ ℝ :=
    h.compContinuous ⟨fun y ↦ (y, φ t y), continuous_id.prodMk (hlim.1.continuous_map ht)⟩
  have haLim_bdd (y : E) : |aLim y| ≤ M := hM_bdd (y, φ t y)
  have ha_unif : ∀ y₀ : E, ∀ ε > 0, ∃ δ > 0, ∃ K₀ : ℕ,
      ∀ k ≥ K₀, ∀ x ∈ supp (Nsub k), dist x y₀ < δ →
        |∫ z, h (x, z) ∂(κ (Nsub k) t₀ x) - aLim x| < ε := by
    intro y₀ ε hε
    simpa only [aLim, BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk, ht₀]
      using eventually_dist_abs_sub_lt_of_tendsto_kernel hlim.1 ha_sub_lim h t₀ y₀ hε
  have ha_tend : Tendsto (fun k : ℕ ↦
      ∫ y, (∫ z, h (y, z) ∂(κ (Nsub k) t₀ y)) ∂(μSeq (Nsub k) : Measure E))
      atTop (𝓝 (∫ y, h (y, φ t y) ∂(μLim : Measure E))) := by
    simpa only [aLim, BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk] using
      tendsto_integral_of_delta_uniform hμ_tend (fun k ↦ (hrev (Nsub k)).ae_mem)
        ha_meas ha_bdd aLim haLim_bdd ha_unif
  let hswap : (E × E) →ᵇ ℝ := h.compContinuous ContinuousMap.prodSwap
  have hswap_bdd (p : E × E) : |hswap p| ≤ M := hM_bdd p.swap
  have hb_meas (k : ℕ) : StronglyMeasurable (fun y : E ↦ ∫ z, h (z, y) ∂(κ (Nsub k) t₀ y)) :=
    hswap.continuous.stronglyMeasurable.integral_kernel_prod_right'
  have hb_bdd (k : ℕ) (y : E) : |∫ z, h (z, y) ∂(κ (Nsub k) t₀ y)| ≤ M := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := M)
      (Eventually.of_forall fun z ↦ (Real.norm_eq_abs _).trans_le (hM_bdd (z, y)))).trans_eq ?_
    simp [measureReal_def]
  let bLim : E →ᵇ ℝ :=
    hswap.compContinuous ⟨fun y ↦ (y, φ t y), continuous_id.prodMk (hlim.1.continuous_map ht)⟩
  have hbLim_bdd (y : E) : |bLim y| ≤ M := hswap_bdd (y, φ t y)
  have hb_unif : ∀ y₀ : E, ∀ ε > 0, ∃ δ > 0, ∃ K₀ : ℕ,
      ∀ k ≥ K₀, ∀ x ∈ supp (Nsub k), dist x y₀ < δ →
        |∫ z, h (z, x) ∂(κ (Nsub k) t₀ x) - bLim x| < ε := by
    intro y₀ ε hε
    simpa only [bLim, hswap, BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk,
      ContinuousMap.prodSwap_apply, ht₀] using
      eventually_dist_abs_sub_lt_of_tendsto_kernel hlim.1 ha_sub_lim hswap t₀ y₀ hε
  have hb_tend : Tendsto (fun k : ℕ ↦
      ∫ y, (∫ z, h (z, y) ∂(κ (Nsub k) t₀ y)) ∂(μSeq (Nsub k) : Measure E))
      atTop (𝓝 (∫ y, h (φ t y, y) ∂(μLim : Measure E))) := by
    simpa only [bLim, hswap, BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk,
      ContinuousMap.prodSwap_apply] using
      tendsto_integral_of_delta_uniform hμ_tend (fun k ↦ (hrev (Nsub k)).ae_mem)
        hb_meas hb_bdd bLim hbLim_bdd hb_unif
  have heq_k :
      (fun k : ℕ ↦ ∫ y, (∫ z, h (y, z) ∂(κ (Nsub k) t₀ y)) ∂(μSeq (Nsub k) : Measure E)) =
        fun k : ℕ ↦ ∫ y, (∫ z, h (z, y) ∂(κ (Nsub k) t₀ y)) ∂(μSeq (Nsub k) : Measure E) :=
    funext fun k ↦ (hrev (Nsub k)).2 t₀ h
  rw [heq_k] at ha_tend
  exact tendsto_nhds_unique ha_tend hb_tend

/-- If every process `κ N` is reversible under `μSeq N`, `HasSubseqFluidLimit` holds toward `φ`,
and `μLim : ProbabilityMeasure E` is a weak limit point of `(μSeq N)`, then `φ` is reversible
under `μLim`. -/
theorem isReversibleSemiFlow_of_mapClusterPt_isReversibleMeasure
    {supp : ℕ+ → Set E} {κ : ℕ+ → ℝ≥0 → Kernel E E} [∀ N t, IsMarkovKernel (κ N t)]
    {μSeq : ℕ+ → ProbabilityMeasure E} {μLim : ProbabilityMeasure E}
    (hcluster : MapClusterPt μLim atTop μSeq)
    (hrev : ∀ N : ℕ+, IsReversibleMeasure (supp N) (κ N) (μSeq N))
    {φ : ℝ → E → E} (hlim : HasSubseqFluidLimit supp κ φ) :
    Dynamics.Semigroup.IsReversibleSemigroup φ (μLim : Measure E) := by
  let _ : MetricSpace E := TopologicalSpace.completelyMetrizableMetric E
  let succPNat : ℕ → ℕ+ := fun n ↦ ⟨n + 1, Nat.succ_pos n⟩
  have hsucc_mono : StrictMono succPNat := strictMono_nat_of_lt_succ fun n ↦ by
    change n + 1 < n + 2; omega
  have hmap_eq : Filter.map succPNat atTop = (atTop : Filter ℕ+) := by
    apply le_antisymm
    · exact Filter.tendsto_atTop_atTop.mpr fun b ↦
        ⟨(b : ℕ), fun n hn ↦ by change (b : ℕ) ≤ n + 1; omega⟩
    · intro s hs
      rw [Filter.mem_map, Filter.mem_atTop_sets] at hs
      rw [Filter.mem_atTop_sets]
      obtain ⟨a, ha⟩ := hs
      refine ⟨⟨a + 1, Nat.succ_pos a⟩, fun N hN ↦ ?_⟩
      have hsub := ha ((N : ℕ) - 1) (by
        have hN1 : a + 1 ≤ (N : ℕ) := hN
        omega)
      have hsucc : succPNat ((N : ℕ) - 1) = N := Subtype.ext (Nat.sub_add_cancel N.pos)
      rwa [Set.mem_preimage, hsucc] at hsub
  let seq : ℕ → ProbabilityMeasure E := μSeq ∘ succPNat
  have hcluster_seq : MapClusterPt μLim atTop seq := by
    rw [MapClusterPt, ← Filter.map_map, hmap_eq]
    exact hcluster
  obtain ⟨φ_nat, hφ_mono, hφ_tend⟩ := hcluster_seq.tendsto_subseq
  exact isReversibleSemiFlow_of_tendsto_isReversibleMeasure (hsucc_mono.comp hφ_mono) hφ_tend
    hrev hlim

/-- Every weak limit point `μLim` of stationary reversible probability measures `(μSeq N)` under
`HasSubseqFluidLimit` assigns full mass to the stationary set of the fluid limit `φ`. -/
theorem measure_stationarySet_eq_one_of_mapClusterPt_isReversibleMeasure
    {supp : ℕ+ → Set E} {κ : ℕ+ → ℝ≥0 → Kernel E E} [∀ N t, IsMarkovKernel (κ N t)]
    {μSeq : ℕ+ → ProbabilityMeasure E} {μLim : ProbabilityMeasure E}
    (hcluster : MapClusterPt μLim atTop μSeq)
    (hrev : ∀ N : ℕ+, IsReversibleMeasure (supp N) (κ N) (μSeq N))
    {φ : ℝ → E → E} (hlim : HasSubseqFluidLimit supp κ φ) :
    (μLim : Measure E) (Dynamics.Semigroup.stationarySet φ) = 1 :=
  measure_stationarySet_eq_one_of_isReversibleSemiFlow hlim.1 μLim
    (isReversibleSemiFlow_of_mapClusterPt_isReversibleMeasure hcluster hrev hlim)

/-- Reversibility of the fluid limit `φ` under a weak limit point `μLim` of `(μSeq N)` from the
full-sequence `HasFluidLimit` hypothesis when the supports `(supp N)` asymptotically approximate
every point of $E$. -/
theorem isReversibleSemiFlow_of_mapClusterPt_hasFluidLimit
    {supp : ℕ+ → Set E} {κ : ℕ+ → ℝ≥0 → Kernel E E} [∀ N t, IsMarkovKernel (κ N t)]
    {μSeq : ℕ+ → ProbabilityMeasure E} {μLim : ProbabilityMeasure E}
    (hcluster : MapClusterPt μLim atTop μSeq)
    (hrev : ∀ N : ℕ+, IsReversibleMeasure (supp N) (κ N) (μSeq N))
    {φ : ℝ → E → E} (hlim : HasFluidLimit supp κ φ)
    (hdense : ∀ y₀ : E, ∃ z : ℕ+ → E, (∀ N : ℕ+, z N ∈ supp N) ∧ Tendsto z atTop (𝓝 y₀)) :
    Dynamics.Semigroup.IsReversibleSemigroup φ (μLim : Measure E) :=
  isReversibleSemiFlow_of_mapClusterPt_isReversibleMeasure hcluster hrev
    (hasSubseqFluidLimit_of_hasFluidLimit_of_denseSupport hlim hdense)

/-- Concentration of every weak limit point `μLim` of `(μSeq N)` on `stationarySet φ` from the
full-sequence `HasFluidLimit` hypothesis when the supports `(supp N)` asymptotically approximate
every point of $E$. -/
theorem measure_stationarySet_eq_one_of_mapClusterPt_hasFluidLimit
    {supp : ℕ+ → Set E} {κ : ℕ+ → ℝ≥0 → Kernel E E} [∀ N t, IsMarkovKernel (κ N t)]
    {μSeq : ℕ+ → ProbabilityMeasure E} {μLim : ProbabilityMeasure E}
    (hcluster : MapClusterPt μLim atTop μSeq)
    (hrev : ∀ N : ℕ+, IsReversibleMeasure (supp N) (κ N) (μSeq N))
    {φ : ℝ → E → E} (hlim : HasFluidLimit supp κ φ)
    (hdense : ∀ y₀ : E, ∃ z : ℕ+ → E, (∀ N : ℕ+, z N ∈ supp N) ∧ Tendsto z atTop (𝓝 y₀)) :
    (μLim : Measure E) (Dynamics.Semigroup.stationarySet φ) = 1 :=
  measure_stationarySet_eq_one_of_mapClusterPt_isReversibleMeasure hcluster hrev
    (hasSubseqFluidLimit_of_hasFluidLimit_of_denseSupport hlim hdense)

end Theorem2

section SkorokhodProcessTheorem2

/-- Given càdlàg stochastic processes `Y N : Ω N → SkorokhodSpace E` on probability spaces
`(Ω N, P N)` with initial distributions `μSeq N` carried by `supp N`, conditional transition
kernels `κ N`, stationary two-time symmetry
`∫ ω, h (Y N ω 0, Y N ω t) ∂P N = ∫ ω, h (Y N ω t, Y N ω 0) ∂P N`, and `HasSubseqFluidLimit`
toward `φ`, every weak limit point `μLim` of `(μSeq N)` concentrates on `stationarySet φ`. -/
theorem measure_stationarySet_eq_one_of_mapClusterPt_skorokhodProcess
    {E : Type*} [MetricSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    {Ω : ℕ+ → Type*} [∀ N, MeasurableSpace (Ω N)] (P : ∀ N, Measure (Ω N))
    [∀ N, IsProbabilityMeasure (P N)] (Y : ∀ N, Ω N → SkorokhodSpace E)
    (hY : ∀ N, Measurable (Y N))
    {supp : ℕ+ → Set E} {κ : ℕ+ → ℝ≥0 → Kernel E E} [∀ N t, IsMarkovKernel (κ N t)]
    (hcond : ∀ N, IsCondTransitionKernel (Y N) (P N) (κ N))
    {μSeq : ℕ+ → ProbabilityMeasure E}
    (hπ₀ : ∀ N, (P N).map (fun ω ↦ Y N ω 0) = (μSeq N : Measure E))
    (hsupp : ∀ N, (μSeq N : Measure E) (supp N)ᶜ = 0)
    (hsymm : ∀ N (t : ℝ≥0) (h : (E × E) →ᵇ ℝ),
      ∫ ω, h (Y N ω 0, Y N ω t) ∂(P N) = ∫ ω, h (Y N ω t, Y N ω 0) ∂(P N))
    {μLim : ProbabilityMeasure E} (hcluster : MapClusterPt μLim atTop μSeq)
    {φ : ℝ → E → E} (hlim : HasSubseqFluidLimit supp κ φ) :
    (μLim : Measure E) (Dynamics.Semigroup.stationarySet φ) = 1 := by
  have _ : SecondCountableTopology E := inferInstance
  have hrev : ∀ N : ℕ+, IsReversibleMeasure (supp N) (κ N) (μSeq N) := fun N ↦
    (isReversibleMeasure_iff_integral_pair_swap (hY N) (hcond N) (hπ₀ N) (hsupp N)).mpr (hsymm N)
  exact measure_stationarySet_eq_one_of_mapClusterPt_isReversibleMeasure hcluster hrev hlim

end SkorokhodProcessTheorem2

/-! ### 3. Uniqueness of the stationary point and weak convergence -/

section Corollary1

variable {E : Type*} [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]

private lemma probabilityMeasure_eq_diracProba_of_singleton {μ : ProbabilityMeasure E} {y : E}
    (hy : (μ : Measure E) {y} = 1) : μ = diracProba y := by
  apply ProbabilityMeasure.toMeasure_injective
  ext s hs
  have hdir_eq : ((diracProba y : ProbabilityMeasure E) : Measure E) = Measure.dirac y := rfl
  rw [hdir_eq, Measure.dirac_apply' y hs]
  by_cases hmem : y ∈ s
  · rw [Set.indicator_of_mem hmem, Pi.one_apply]
    exact le_antisymm prob_le_one (hy ▸ measure_mono (Set.singleton_subset_iff.mpr hmem))
  · have hsub : s ⊆ ({y} : Set E)ᶜ := Set.subset_compl_singleton_iff.mpr hmem
    have hzero : (μ : Measure E) ({y} : Set E)ᶜ = 0 :=
      (prob_compl_eq_zero_iff (measurableSet_singleton y)).mpr hy
    have hs0 : (μ : Measure E) s = 0 := measure_mono_null hsub hzero
    rw [hs0, Set.indicator_of_notMem hmem]

/-- If every process `κ N` is reversible under `μSeq N`, the sequence `(μSeq N)` is tight,
`HasSubseqFluidLimit` holds toward `φ`, and `φ` has a unique stationary point `yStar`, then `μSeq`
converges weakly to `diracProba yStar`. -/
theorem tendsto_dirac_of_isTightMeasureSet_unique_stationaryPoint
    {supp : ℕ+ → Set E} {κ : ℕ+ → ℝ≥0 → Kernel E E} [∀ N t, IsMarkovKernel (κ N t)]
    {μSeq : ℕ+ → ProbabilityMeasure E}
    (hrev : ∀ N : ℕ+, IsReversibleMeasure (supp N) (κ N) (μSeq N))
    (htight : IsTightMeasureSet (Set.range fun N : ℕ+ ↦ (μSeq N : Measure E)))
    {φ : ℝ → E → E} (hlim : HasSubseqFluidLimit supp κ φ)
    {yStar : E} (hstat : Dynamics.Semigroup.IsStationaryPoint φ yStar)
    (huniq : ∀ y : E, Dynamics.Semigroup.IsStationaryPoint φ y → y = yStar) :
    Tendsto μSeq atTop (𝓝 (diracProba yStar)) := by
  have hstat_eq : Dynamics.Semigroup.stationarySet φ = {yStar} := by
    ext y
    simp only [Dynamics.Semigroup.mem_stationarySet_iff, Set.mem_singleton_iff]
    exact ⟨huniq y, fun h ↦ h ▸ hstat⟩
  let S : Set (ProbabilityMeasure E) := Set.range μSeq
  have hS_tight : IsTightMeasureSet {((μ : ProbabilityMeasure E) : Measure E) | μ ∈ S} := by
    refine htight.subset ?_
    rintro _ ⟨_, ⟨N, rfl⟩, rfl⟩
    exact Set.mem_range_self N
  have hK_comp : IsCompact (closure S) := isCompact_closure_of_isTightMeasureSet hS_tight
  refine hK_comp.tendsto_nhds_of_unique_mapClusterPt
    (Eventually.of_forall fun N ↦ subset_closure (Set.mem_range_self N)) fun μ _ hcluster ↦ ?_
  have hfull := measure_stationarySet_eq_one_of_mapClusterPt_isReversibleMeasure hcluster hrev hlim
  rw [hstat_eq] at hfull
  exact probabilityMeasure_eq_diracProba_of_singleton hfull

/-- Weak convergence of `(μSeq N)` to `diracProba yStar` under tightness, unique stationary point
`yStar`, the full-sequence `HasFluidLimit` hypothesis, and asymptotic support density. -/
theorem tendsto_dirac_of_isTightMeasureSet_hasFluidLimit
    {supp : ℕ+ → Set E} {κ : ℕ+ → ℝ≥0 → Kernel E E} [∀ N t, IsMarkovKernel (κ N t)]
    {μSeq : ℕ+ → ProbabilityMeasure E}
    (hrev : ∀ N : ℕ+, IsReversibleMeasure (supp N) (κ N) (μSeq N))
    (htight : IsTightMeasureSet (Set.range fun N : ℕ+ ↦ (μSeq N : Measure E)))
    {φ : ℝ → E → E} (hlim : HasFluidLimit supp κ φ)
    (hdense : ∀ y₀ : E, ∃ z : ℕ+ → E, (∀ N : ℕ+, z N ∈ supp N) ∧ Tendsto z atTop (𝓝 y₀))
    {yStar : E} (hstat : Dynamics.Semigroup.IsStationaryPoint φ yStar)
    (huniq : ∀ y : E, Dynamics.Semigroup.IsStationaryPoint φ y → y = yStar) :
    Tendsto μSeq atTop (𝓝 (diracProba yStar)) :=
  tendsto_dirac_of_isTightMeasureSet_unique_stationaryPoint hrev htight
    (hasSubseqFluidLimit_of_hasFluidLimit_of_denseSupport hlim hdense) hstat huniq

/-- When the Polish state space `E` is compact, tightness holds automatically, so uniqueness of the
stationary point `yStar` of `φ` under `HasSubseqFluidLimit` forces weak convergence of `(μSeq N)`
to `diracProba yStar`. -/
theorem tendsto_dirac_of_compactSpace_unique_stationaryPoint [CompactSpace E]
    {supp : ℕ+ → Set E} {κ : ℕ+ → ℝ≥0 → Kernel E E} [∀ N t, IsMarkovKernel (κ N t)]
    {μSeq : ℕ+ → ProbabilityMeasure E}
    (hrev : ∀ N : ℕ+, IsReversibleMeasure (supp N) (κ N) (μSeq N))
    {φ : ℝ → E → E} (hlim : HasSubseqFluidLimit supp κ φ)
    {yStar : E} (hstat : Dynamics.Semigroup.IsStationaryPoint φ yStar)
    (huniq : ∀ y : E, Dynamics.Semigroup.IsStationaryPoint φ y → y = yStar) :
    Tendsto μSeq atTop (𝓝 (diracProba yStar)) := by
  have htight : IsTightMeasureSet (Set.range fun N : ℕ+ ↦ (μSeq N : Measure E)) :=
    isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr fun _ _ ↦
      ⟨Set.univ, isCompact_univ, fun _ _ ↦ by simp⟩
  exact tendsto_dirac_of_isTightMeasureSet_unique_stationaryPoint hrev htight hlim hstat huniq

/-- Compact-state weak convergence of `(μSeq N)` to `diracProba yStar` under a unique stationary
point `yStar`, the full-sequence `HasFluidLimit` hypothesis, and asymptotic support density. -/
theorem tendsto_dirac_of_compactSpace_hasFluidLimit [CompactSpace E]
    {supp : ℕ+ → Set E} {κ : ℕ+ → ℝ≥0 → Kernel E E} [∀ N t, IsMarkovKernel (κ N t)]
    {μSeq : ℕ+ → ProbabilityMeasure E}
    (hrev : ∀ N : ℕ+, IsReversibleMeasure (supp N) (κ N) (μSeq N))
    {φ : ℝ → E → E} (hlim : HasFluidLimit supp κ φ)
    (hdense : ∀ y₀ : E, ∃ z : ℕ+ → E, (∀ N : ℕ+, z N ∈ supp N) ∧ Tendsto z atTop (𝓝 y₀))
    {yStar : E} (hstat : Dynamics.Semigroup.IsStationaryPoint φ yStar)
    (huniq : ∀ y : E, Dynamics.Semigroup.IsStationaryPoint φ y → y = yStar) :
    Tendsto μSeq atTop (𝓝 (diracProba yStar)) :=
  tendsto_dirac_of_compactSpace_unique_stationaryPoint hrev
    (hasSubseqFluidLimit_of_hasFluidLimit_of_denseSupport hlim hdense) hstat huniq

end Corollary1

end Papers.arxiv_1009_5021
