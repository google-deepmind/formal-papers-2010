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

public import Papers.arxiv_1009_5021.CrowdStationary
public import Papers.arxiv_1009_5021.FluidLimit

import Mathlib.Topology.MetricSpace.Polish

/-!
# Formalization Note Counterexamples for `arXiv:1009.5021v4`

Formalizes compact Polish and finite-Markov-chain counterexamples witnessing two statement
discrepancies in `arXiv:1009.5021v4`:

1. **Section 4, `rev.tex` lines 127--130** (Section 2, Hypothesis 1, Eq. (2), `assu.tex:99-107`,
   and Theorem 2 / Corollary 1 under literal full-sequence `HasFluidLimit`): on $E = [0, 1]$ with
   $\varphi_t(y) = e^{-t} y$, $\kappa^N_t(y) = \delta_y$, $\Pi^{2k+1} = \delta_0$, and
   $\Pi^{2k} = \frac{1}{2}\delta_0 + \frac{1}{2}\delta_1$, every standing hypothesis holds
   (including `HasFluidLimit`), yet $\frac{1}{2}\delta_0 + \frac{1}{2}\delta_1$ is a weak cluster
   point under which $\varphi$ is not reversible, $\Pi(\{0\}) = \frac{1}{2} \ne 1$, and
   $\Pi^N \not\to \delta_0$.
2. **Section 5, `ex.tex` line 25** (Eq. (14) literal numerator product vs denominator product;
   cf. the v4 title-page Erratum footnote at `main.tex:598-601`): on $K_2$
   (`⊤ : SimpleGraph (Fin 2)`), $N = 2$, and $c = 1/2$, the literal formula
   $f_i^{\mathrm{lit}}(n) = \frac{\theta_i^n}{n!} \prod_{m=1}^n \mu^N(m)$ assigns distinct
   stationary weights to $(2, 0)$ and $(1, 1)$ in ratio $1 : 4$, violating detailed balance
   and global balance $P^{\mathrm{lit}} Q^2 = 0$, whereas the repaired denominator formula
   `crowdStatPMF` gives the uniform stationary law $(1/3, 1/3, 1/3)$.

## Main declarations

- `Papers.arxiv_1009_5021.unitIntervalFlow`: continuous exponential contraction semi-flow
  $y \mapsto e^{-\max(t, 0)} y$ on $E = [0, 1]$ with unique stationary point $0$.
- `Papers.arxiv_1009_5021.oscillatingSupport`,
  `Papers.arxiv_1009_5021.oscillatingMeasure`,
  `Papers.arxiv_1009_5021.halfZeroHalfOne`: alternating exact-support reversible laws.
- `Papers.arxiv_1009_5021.hasFluidLimit_oscillating`,
  `Papers.arxiv_1009_5021.not_hasSubseqFluidLimit_oscillating`,
  `Papers.arxiv_1009_5021.not_isReversibleSemigroup_halfZeroHalfOne`,
  `Papers.arxiv_1009_5021.not_tendsto_oscillatingMeasure_dirac_zero`: verified counterexample
  for `rev.tex:127-130` and literal full-sequence `HasFluidLimit`.
- `Papers.arxiv_1009_5021.literalCrowdStatFactor`,
  `Papers.arxiv_1009_5021.literalCrowdStatPMF`,
  `Papers.arxiv_1009_5021.not_isJumpReversible_literalCrowdStatPMF_k2`,
  `Papers.arxiv_1009_5021.literalCrowdStatPMF_vecMul_crowdGenerator_k2_ne_zero`,
  `Papers.arxiv_1009_5021.crowdStatPMF_k2_eq_third`: verified counterexample for `ex.tex:25`
  and confirmation of `crowdStatPMF` on $K_2$.

## Source correspondence

- `rev.tex`, Section 4, lines 127--130 (and Theorem 2 / Corollary 1
  under literal Hypothesis 1, Eq. (2), `assu.tex:99-107`).
- `ex.tex`, Section 5, line 25 (Eq. (14) product-form factor; cf.
  title-page Erratum footnote at `main.tex:598-601`).

## Formalization notes

Documents and witnesses both compiled-source discrepancies listed in
`Papers/arxiv_1009_5021/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_1009_5021

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped BoundedContinuousFunction ENNReal NNReal ProbabilityTheory Topology

/-! ### 1. State space $E = [0, 1]$ and exponential contraction semi-flow -/

/-- The compact Polish state space $E = [0, 1] \subseteq \mathbb{R}$. -/
abbrev UnitIntervalState : Type := Set.Icc (0 : ℝ) 1

/-- Left endpoint $0 \in [0, 1]$. -/
def unitZero : UnitIntervalState := ⟨0, le_rfl, zero_le_one⟩

/-- Right endpoint $1 \in [0, 1]$. -/
def unitOne : UnitIntervalState := ⟨1, zero_le_one, le_rfl⟩

/-- `unitZero` and `unitOne` are distinct points of `UnitIntervalState`. -/
theorem unitZero_ne_unitOne : unitZero ≠ unitOne := by
  intro h
  have := congrArg Subtype.val h
  norm_num [unitZero, unitOne] at this

/-- Exponential contraction semi-flow $\varphi_t(y) = e^{-\max(t, 0)} y$ on $[0, 1]$. -/
@[expose] noncomputable def unitIntervalFlow (t : ℝ) (y : UnitIntervalState) : UnitIntervalState :=
  ⟨Real.exp (-max t 0) * y.1,
    mul_nonneg (Real.exp_pos _).le y.2.1,
    (mul_le_mul_of_nonneg_left y.2.2 (Real.exp_pos _).le).trans
      (by rw [mul_one]; exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_max_right t 0)))⟩

@[simp]
theorem unitIntervalFlow_val (t : ℝ) (y : UnitIntervalState) :
    (unitIntervalFlow t y : ℝ) = Real.exp (-max t 0) * y.1 := rfl

/-- `unitIntervalFlow` is a continuous dynamical semigroup on `[0, 1]`. -/
theorem isContinuousSemigroup_unitIntervalFlow :
    Dynamics.Semigroup.IsContinuousSemigroup unitIntervalFlow :=
  ⟨fun y ↦ Subtype.ext (by simp),
    fun t s ht hs y ↦ Subtype.ext (by
      simp only [unitIntervalFlow_val, max_eq_left ht, max_eq_left hs,
        max_eq_left (add_nonneg ht hs), neg_add, Real.exp_add]
      ring),
    fun t _ ↦ Continuous.subtype_mk (continuous_const.mul continuous_subtype_val) _⟩

/-- `unitZero` is a stationary point of `unitIntervalFlow`. -/
theorem isStationaryPoint_unitIntervalFlow_zero :
    Dynamics.Semigroup.IsStationaryPoint unitIntervalFlow unitZero := by
  intro t _
  ext
  simp [unitZero]

/-- `unitZero` is the unique stationary point of `unitIntervalFlow` on `[0, 1]`. -/
theorem eq_unitZero_of_isStationaryPoint_unitIntervalFlow {y : UnitIntervalState}
    (hy : Dynamics.Semigroup.IsStationaryPoint unitIntervalFlow y) : y = unitZero := by
  have h1 := congrArg Subtype.val (hy zero_le_one)
  simp only [unitIntervalFlow_val, max_eq_left zero_le_one] at h1
  have hne : Real.exp (-1) - 1 ≠ 0 := by
    have hlt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    linarith
  have hy0 : y.1 = 0 := by
    have hfac : (Real.exp (-1) - 1) * y.1 = 0 := by linarith
    exact (mul_eq_zero.mp hfac).resolve_left hne
  exact Subtype.ext hy0

/-- Exact stationary set of `unitIntervalFlow` on `[0, 1]`. -/
theorem stationarySet_unitIntervalFlow :
    Dynamics.Semigroup.stationarySet unitIntervalFlow = {unitZero} := by
  ext y
  simp only [Dynamics.Semigroup.mem_stationarySet_iff, Set.mem_singleton_iff]
  exact ⟨eq_unitZero_of_isStationaryPoint_unitIntervalFlow,
    fun h ↦ h ▸ isStationaryPoint_unitIntervalFlow_zero⟩

/-- `unitOne` is not a stationary point of `unitIntervalFlow`. -/
theorem unitOne_notMem_stationarySet_unitIntervalFlow :
    unitOne ∉ Dynamics.Semigroup.stationarySet unitIntervalFlow := by
  rw [stationarySet_unitIntervalFlow, Set.mem_singleton_iff]
  exact unitZero_ne_unitOne.symm

/-! ### 2. Feller identity kernel, alternating exact-support laws, and `HasFluidLimit` -/

/-- Constant-path Markov kernel family $\kappa_t(y) = \delta_y$ on `[0, 1]`. -/
@[expose] noncomputable def constIdKernelFamily :
    ℝ≥0 → Kernel UnitIntervalState UnitIntervalState :=
  fun _ ↦ Kernel.id

/-- `constIdKernelFamily t` is a Markov kernel for every `t : ℝ≥0`. -/
instance instIsMarkovKernelConstIdKernelFamily (t : ℝ≥0) :
    IsMarkovKernel (constIdKernelFamily t) :=
  inferInstanceAs (IsMarkovKernel Kernel.id)

/-- `constIdKernelFamily t` satisfies `ProbabilityTheory.IsFellerKernel` on `[0, 1]` for every
`t : ℝ≥0`. -/
theorem isFellerKernel_constIdKernelFamily (t : ℝ≥0) :
    IsFellerKernel (constIdKernelFamily t) where
  continuous_integral h := by
    have heq :
        (fun y₀ : UnitIntervalState ↦ ∫ z, h z ∂(constIdKernelFamily t y₀)) = fun y₀ ↦ h y₀ := by
      ext y₀
      change ∫ z, h z ∂Measure.dirac y₀ = h y₀
      exact integral_dirac' _ _ h.continuous.stronglyMeasurable
    rw [heq]
    exact h.continuous

/-- Alternating support set $E^N = \{0\}$ for odd $N$ and $E^N = \{0, 1\}$ for even $N$. -/
def oscillatingSupport (N : ℕ+) : Set UnitIntervalState :=
  if Even (N : ℕ) then {unitZero, unitOne} else {unitZero}

/-- Uniform measure $\frac{1}{2}\delta_0 + \frac{1}{2}\delta_1$ on `{0, 1} ⊆ [0, 1]`. -/
@[expose] noncomputable def halfZeroHalfOne : ProbabilityMeasure UnitIntervalState :=
  ⟨(2⁻¹ : ℝ≥0∞) • Measure.dirac unitZero + (2⁻¹ : ℝ≥0∞) • Measure.dirac unitOne,
    ⟨by simp [ENNReal.inv_two_add_inv_two]⟩⟩

@[simp]
theorem halfZeroHalfOne_toMeasure :
    (halfZeroHalfOne : Measure UnitIntervalState) =
      (2⁻¹ : ℝ≥0∞) • Measure.dirac unitZero + (2⁻¹ : ℝ≥0∞) • Measure.dirac unitOne :=
  rfl

/-- Alternating stationary probability measure $\Pi^N$: $\delta_0$ for odd $N$ and
$\frac{1}{2}\delta_0 + \frac{1}{2}\delta_1$ for even $N$. -/
noncomputable def oscillatingMeasure (N : ℕ+) : ProbabilityMeasure UnitIntervalState :=
  if Even (N : ℕ) then halfZeroHalfOne else diracProba unitZero

/-- Every point of `oscillatingSupport N` has strictly positive `oscillatingMeasure N`-mass, so
`oscillatingSupport N` is the exact support of `oscillatingMeasure N`. -/
theorem oscillatingMeasure_pos_of_mem (N : ℕ+) {y : UnitIntervalState}
    (hy : y ∈ oscillatingSupport N) :
    0 < (oscillatingMeasure N : Measure UnitIntervalState) {y} := by
  dsimp only [oscillatingSupport, oscillatingMeasure] at hy ⊢
  split_ifs at hy ⊢ with hN
  · rcases hy with rfl | rfl
    · rw [halfZeroHalfOne_toMeasure, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
        Measure.dirac_apply' _ (measurableSet_singleton _),
        Measure.dirac_apply' _ (measurableSet_singleton _)]
      simp [Set.indicator_of_mem]
    · rw [halfZeroHalfOne_toMeasure, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
        Measure.dirac_apply' _ (measurableSet_singleton _),
        Measure.dirac_apply' _ (measurableSet_singleton _)]
      simp [Set.indicator_of_mem]
  · rcases hy with rfl
    have hdir : ((diracProba unitZero : ProbabilityMeasure UnitIntervalState) :
        Measure UnitIntervalState) = Measure.dirac unitZero := rfl
    rw [hdir, Measure.dirac_apply' _ (measurableSet_singleton _)]
    simp

/-- `oscillatingMeasure N` assigns measure zero to `(oscillatingSupport N)ᶜ`. -/
theorem oscillatingMeasure_compl_support (N : ℕ+) :
    (oscillatingMeasure N : Measure UnitIntervalState) (oscillatingSupport N)ᶜ = 0 := by
  dsimp only [oscillatingSupport, oscillatingMeasure]
  split_ifs with hN
  · rw [halfZeroHalfOne_toMeasure, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      Measure.dirac_apply' _ ((measurableSet_singleton _).insert _).compl,
      Measure.dirac_apply' _ ((measurableSet_singleton _).insert _).compl]
    have h0 : unitZero ∉ ({unitZero, unitOne} : Set UnitIntervalState)ᶜ := by simp
    have h1 : unitOne ∉ ({unitZero, unitOne} : Set UnitIntervalState)ᶜ := by simp
    rw [Set.indicator_of_notMem h0, Set.indicator_of_notMem h1, mul_zero, add_zero]
  · have hdir : ((diracProba unitZero : ProbabilityMeasure UnitIntervalState) :
        Measure UnitIntervalState) = Measure.dirac unitZero := rfl
    rw [hdir, Measure.dirac_apply' _ (measurableSet_singleton _).compl]
    have h0 : unitZero ∉ ({unitZero} : Set UnitIntervalState)ᶜ := by simp
    rw [Set.indicator_of_notMem h0]

/-- `constIdKernelFamily` is reversible under `oscillatingMeasure N` for every `N : ℕ+`. -/
theorem isReversibleMeasure_oscillating (N : ℕ+) :
    IsReversibleMeasure (oscillatingSupport N) constIdKernelFamily (oscillatingMeasure N) := by
  refine ⟨oscillatingMeasure_compl_support N, fun t h ↦ ?_⟩
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  change ∫ z, h (y, z) ∂Measure.dirac y = ∫ z, h (z, y) ∂Measure.dirac y
  rw [integral_dirac (fun z ↦ h (y, z)) y, integral_dirac (fun z ↦ h (z, y)) y]

/-- Realization of `(constIdKernelFamily, oscillatingMeasure)` by bona fide càdlàg constant-path
processes on `SkorokhodSpace UnitIntervalState`. -/
noncomputable def oscillatingSkorokhodProcess (_N : ℕ+) :
    UnitIntervalState → SkorokhodSpace UnitIntervalState :=
  fun y ↦ SkorokhodSpace.ofContinuous (ContinuousMap.const ℝ≥0 y)

/-- Borel measurability of `oscillatingSkorokhodProcess N`. -/
theorem measurable_oscillatingSkorokhodProcess (N : ℕ+) :
    Measurable (oscillatingSkorokhodProcess N) := by
  have hcont : Continuous (oscillatingSkorokhodProcess N) :=
    SkorokhodSpace.continuous_ofContinuous.comp ContinuousMap.continuous_const'
  exact hcont.measurable

/-- `constIdKernelFamily` is the conditional transition kernel of `oscillatingSkorokhodProcess N`
under `oscillatingMeasure N`. -/
theorem isCondTransitionKernel_oscillatingSkorokhodProcess (N : ℕ+) :
    IsCondTransitionKernel (oscillatingSkorokhodProcess N)
      (oscillatingMeasure N : Measure UnitIntervalState) constIdKernelFamily := by
  intro t
  have heq : (fun ω : UnitIntervalState ↦
      (oscillatingSkorokhodProcess N ω 0, oscillatingSkorokhodProcess N ω t)) =
      fun y ↦ (y, y) := rfl
  have heq₀ : (fun ω : UnitIntervalState ↦ oscillatingSkorokhodProcess N ω 0) = id := rfl
  rw [heq, heq₀, Measure.map_id]
  change (oscillatingMeasure N : Measure UnitIntervalState).map (fun y ↦ (y, y)) =
    (oscillatingMeasure N : Measure UnitIntervalState) ⊗ₘ Kernel.id
  exact Measure.compProd_id.symm

/-- Full-sequence `HasFluidLimit` holds for `(oscillatingSupport, constIdKernelFamily)` toward
`unitIntervalFlow`: any full sequence `y₀Seq N ∈ oscillatingSupport N` equals `unitZero` on all
odd `N`, forcing its limit `y₀` to be `unitZero`. -/
theorem hasFluidLimit_oscillating :
    HasFluidLimit oscillatingSupport (fun _ ↦ constIdKernelFamily) unitIntervalFlow := by
  refine ⟨isContinuousSemigroup_unitIntervalFlow, fun y₀ y₀Seq hyMem hyTend t ↦ ?_⟩
  let oddPNat : ℕ → ℕ+ := fun k ↦ ⟨2 * k + 1, Nat.succ_pos _⟩
  have hodd : ∀ k : ℕ, y₀Seq (oddPNat k) = unitZero := by
    intro k
    have hk := hyMem (oddPNat k)
    dsimp only [oscillatingSupport, oddPNat] at hk
    have hnot : ¬ Even (2 * k + 1) := by
      rw [Nat.not_even_iff_odd]
      exact ⟨k, rfl⟩
    split_ifs at hk with h
    · exact (hnot h).elim
    · exact Set.mem_singleton_iff.mp hk
  have hsub_tend : Tendsto oddPNat atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun M ↦ ⟨(M : ℕ), fun k hk ↦ by
      change (M : ℕ) ≤ 2 * k + 1
      omega⟩
  have hy_const : Tendsto (fun k : ℕ ↦ y₀Seq (oddPNat k)) atTop (𝓝 unitZero) := by
    simpa only [hodd] using tendsto_const_nhds
  have hy₀_eq : y₀ = unitZero := tendsto_nhds_unique (hyTend.comp hsub_tend) hy_const
  subst hy₀_eq
  have hker : (fun N : ℕ+ ↦ kernelProbabilityMeasure (constIdKernelFamily t) (y₀Seq N)) =
      fun N ↦ diracProba (y₀Seq N) := by
    ext N s
    change (Measure.dirac (y₀Seq N)) s = (Measure.dirac (y₀Seq N)) s
    rfl
  rw [hker, isStationaryPoint_unitIntervalFlow_zero t.coe_nonneg]
  exact (continuous_diracProba.tendsto unitZero).comp hyTend

/-! ### 3. Failure of subsequential convergence and cluster-point reversibility -/

/-- Even though `hasFluidLimit_oscillating` holds, along the even subsequence `Nsub k = 2 * (k + 1)`
the constant sequence `xSeq k = unitOne ∈ oscillatingSupport (Nsub k)` converges to `unitOne`, yet
`constIdKernelFamily 1 unitOne = δ_1` does not converge weakly to `δ_{e⁻¹}`, so
`HasSubseqFluidLimit` fails. -/
theorem not_hasSubseqFluidLimit_oscillating :
    ¬ HasSubseqFluidLimit oscillatingSupport (fun _ ↦ constIdKernelFamily) unitIntervalFlow := by
  intro hsub
  let Nsub : ℕ → ℕ+ := fun k ↦ ⟨2 * (k + 1), by positivity⟩
  have hNsub_mono : StrictMono Nsub := strictMono_nat_of_lt_succ fun k ↦ by
    change 2 * (k + 1) < 2 * (k + 2)
    omega
  have hxMem : ∀ k : ℕ, unitOne ∈ oscillatingSupport (Nsub k) := by
    intro k
    dsimp only [oscillatingSupport, Nsub]
    have heven : Even ((⟨2 * (k + 1), by positivity⟩ : ℕ+) : ℕ) := ⟨k + 1, by dsimp; ring⟩
    simp [heven]
  have hlim := hsub.2 unitOne Nsub hNsub_mono (fun _ ↦ unitOne) hxMem tendsto_const_nhds 1
  have hconst : (fun k : ℕ ↦ kernelProbabilityMeasure (constIdKernelFamily 1) unitOne) =
      fun _ ↦ diracProba unitOne := by
    ext k s
    change (Measure.dirac unitOne) s = (Measure.dirac unitOne) s
    rfl
  rw [hconst] at hlim
  have heq : diracProba unitOne = diracProba (unitIntervalFlow (1 : ℝ≥0) unitOne) :=
    tendsto_nhds_unique tendsto_const_nhds hlim
  have hpt : unitOne = unitIntervalFlow (1 : ℝ≥0) unitOne :=
    injective_diracProba heq
  have hval := congrArg Subtype.val hpt
  simp only [unitOne, unitIntervalFlow_val, NNReal.coe_one, max_eq_left zero_le_one,
    mul_one] at hval
  have hlt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  linarith

/-- `halfZeroHalfOne` is a weak cluster point of `(oscillatingMeasure N)`. -/
theorem mapClusterPt_halfZeroHalfOne_oscillatingMeasure :
    MapClusterPt halfZeroHalfOne atTop oscillatingMeasure := by
  rw [mapClusterPt_iff_frequently]
  intro s hs
  rw [Filter.frequently_atTop]
  intro N
  refine ⟨⟨2 * (N : ℕ), by positivity⟩, ?_, ?_⟩
  · change (N : ℕ) ≤ 2 * (N : ℕ)
    omega
  · have hmeas : oscillatingMeasure ⟨2 * (N : ℕ), by positivity⟩ = halfZeroHalfOne := by
      dsimp only [oscillatingMeasure]
      have heven : Even ((⟨2 * (N : ℕ), by positivity⟩ : ℕ+) : ℕ) :=
        ⟨(N : ℕ), by dsimp; ring⟩
      simp [heven]
    rw [hmeas]
    exact mem_of_mem_nhds hs

/-- `halfZeroHalfOne` assigns mass `1/2 ≠ 1` to `stationarySet unitIntervalFlow`. -/
theorem halfZeroHalfOne_stationarySet_ne_one :
    (halfZeroHalfOne : Measure UnitIntervalState)
        (Dynamics.Semigroup.stationarySet unitIntervalFlow) = 2⁻¹ ∧
      (halfZeroHalfOne : Measure UnitIntervalState)
        (Dynamics.Semigroup.stationarySet unitIntervalFlow) ≠ 1 := by
  rw [stationarySet_unitIntervalFlow, halfZeroHalfOne_toMeasure, add_apply,
    smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.dirac_apply' _ (measurableSet_singleton _),
    Measure.dirac_apply' _ (measurableSet_singleton _),
    Set.indicator_of_mem (Set.mem_singleton _),
    Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr unitZero_ne_unitOne.symm),
    Pi.one_apply, mul_one, mul_zero, add_zero]
  refine ⟨rfl, ?_⟩
  intro h
  have hreal : (2⁻¹ : ℝ≥0∞).toReal = (1 : ℝ≥0∞).toReal := congrArg ENNReal.toReal h
  norm_num at hreal

/-- Although `halfZeroHalfOne` is a weak cluster point of `(oscillatingMeasure N)` and full-sequence
`HasFluidLimit` holds, `unitIntervalFlow` is not reversible under `halfZeroHalfOne`. -/
theorem not_isReversibleSemigroup_halfZeroHalfOne :
    ¬ Dynamics.Semigroup.IsReversibleSemigroup unitIntervalFlow
        (halfZeroHalfOne : Measure UnitIntervalState) := by
  intro hrev
  have h1 := measure_stationarySet_eq_one_of_isReversibleSemiFlow
    isContinuousSemigroup_unitIntervalFlow halfZeroHalfOne hrev
  exact halfZeroHalfOne_stationarySet_ne_one.2 h1

/-- Even on the compact Polish space `[0, 1]` where tightness holds automatically and
`unitIntervalFlow` has unique stationary point `unitZero`, `(oscillatingMeasure N)` does not
converge weakly to `diracProba unitZero`. -/
theorem not_tendsto_oscillatingMeasure_dirac_zero :
    ¬ Tendsto oscillatingMeasure atTop (𝓝 (diracProba unitZero)) := by
  intro htend
  let evenPNat : ℕ+ → ℕ+ := fun N ↦ ⟨2 * (N : ℕ), by positivity⟩
  have hsub_tend : Tendsto evenPNat atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun M ↦ ⟨M, fun N hN ↦ by
      change (M : ℕ) ≤ 2 * (N : ℕ)
      have hMN : (M : ℕ) ≤ (N : ℕ) := hN
      omega⟩
  have heven_const : (oscillatingMeasure ∘ evenPNat) = fun _ ↦ halfZeroHalfOne := by
    funext N
    dsimp only [Function.comp_def, oscillatingMeasure, evenPNat]
    have heven : Even ((evenPNat N : ℕ+) : ℕ) := ⟨(N : ℕ), by dsimp [evenPNat]; ring⟩
    split_ifs with h
    · rfl
    · exact (h heven).elim
  have hlim := htend.comp hsub_tend
  rw [heven_const] at hlim
  have heq : halfZeroHalfOne = diracProba unitZero :=
    tendsto_nhds_unique tendsto_const_nhds hlim
  have h1 := congrArg (fun μ : ProbabilityMeasure UnitIntervalState ↦
    (μ : Measure UnitIntervalState) (Dynamics.Semigroup.stationarySet unitIntervalFlow)) heq
  have hdir : ((diracProba unitZero : ProbabilityMeasure UnitIntervalState) :
      Measure UnitIntervalState) = Measure.dirac unitZero := rfl
  rw [halfZeroHalfOne_stationarySet_ne_one.1, hdir, stationarySet_unitIntervalFlow,
    Measure.dirac_apply' _ (measurableSet_singleton _),
    Set.indicator_of_mem (Set.mem_singleton _), Pi.one_apply] at h1
  have hreal : (2⁻¹ : ℝ≥0∞).toReal = (1 : ℝ≥0∞).toReal := congrArg ENNReal.toReal h1
  norm_num at hreal

/-! ### 4. Literal numerator product vs denominator product on $K_2$ -/

section ProductFormLiteralCounterexample

variable {V : Type*} [Fintype V]

/-- Unnormalized single-station factor with $\prod_{m=1}^n \mu^N(m)$ placed in the numerator:
$f_i^{\mathrm{lit}}(n) = \frac{\theta_i^n}{n!} \prod_{m=1}^n \mu^N(m)$. -/
noncomputable def literalCrowdStatFactor (G : SimpleGraph V) (c : ℝ) (i : V)
    (n : ℕ) : ℝ :=
  (routingStatDist G i ^ n / (n.factorial : ℝ)) * ∏ m ∈ Finset.Icc 1 n, crowdDepRate c m

/-- Unfolding formula for `literalCrowdStatFactor`. -/
theorem literalCrowdStatFactor_apply (G : SimpleGraph V) (c : ℝ) (i : V) (n : ℕ) :
    literalCrowdStatFactor G c i n =
      (routingStatDist G i ^ n / (n.factorial : ℝ)) * ∏ m ∈ Finset.Icc 1 n, crowdDepRate c m := by
  rfl

/-- Positivity of `literalCrowdStatFactor` when `c < 1` on a connected nontrivial graph. -/
theorem literalCrowdStatFactor_pos [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected)
    {c : ℝ} (hc : c < 1) (i : V) (n : ℕ) : 0 < literalCrowdStatFactor G c i n := by
  have hnum : 0 < routingStatDist G i ^ n := pow_pos (routingStatDist_pos hG i) n
  have hfac : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hprod : 0 < ∏ m ∈ Finset.Icc 1 n, crowdDepRate c m :=
    Finset.prod_pos fun m _ ↦ crowdDepRate_pos hc m
  exact mul_pos (div_pos hnum hfac) hprod

/-- Unnormalized configuration weight $\prod_{i \in V} f_i^{\mathrm{lit}}(n_i)$. -/
noncomputable def literalCrowdStatWeight (G : SimpleGraph V) (c : ℝ) (N : ℕ+)
    (n : CrowdConfig V N) : ℝ :=
  ∏ i : V, literalCrowdStatFactor G c i (n.1 i)

/-- Positivity of `literalCrowdStatWeight` when `c < 1` on a connected nontrivial graph. -/
theorem literalCrowdStatWeight_pos [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected)
    {c : ℝ} (hc : c < 1) (N : ℕ+) (n : CrowdConfig V N) :
    0 < literalCrowdStatWeight G c N n :=
  Finset.prod_pos fun i _ ↦ literalCrowdStatFactor_pos hG hc i (n.1 i)

variable [DecidableEq V]

/-- Normalizing constant for `literalCrowdStatWeight`. -/
noncomputable def literalCrowdNormConst (G : SimpleGraph V) (c : ℝ) (N : ℕ+) : ℝ :=
  (∑ n : CrowdConfig V N, literalCrowdStatWeight G c N n)⁻¹

/-- Positivity of `literalCrowdNormConst` when `c < 1` on a connected nontrivial graph. -/
theorem literalCrowdNormConst_pos [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected)
    {c : ℝ} (hc : c < 1) (N : ℕ+) : 0 < literalCrowdNormConst G c N :=
  inv_pos.mpr (Finset.sum_pos (fun n _ ↦ literalCrowdStatWeight_pos hG hc N n)
    Finset.univ_nonempty)

/-- Normalized distribution $P^{\mathrm{lit}}$ obtained from `literalCrowdStatWeight`. -/
noncomputable def literalCrowdStatPMF [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) {c : ℝ} (hc : c < 1) (N : ℕ+) : PMF (CrowdConfig V N) :=
  PMF.ofFintype
    (fun n ↦ ENNReal.ofReal (literalCrowdNormConst G c N * literalCrowdStatWeight G c N n))
    (by
      have hnn : ∀ n : CrowdConfig V N,
          0 ≤ literalCrowdNormConst G c N * literalCrowdStatWeight G c N n :=
        fun n ↦ mul_nonneg (literalCrowdNormConst_pos hG hc N).le
          (literalCrowdStatWeight_pos hG hc N n).le
      rw [← ENNReal.ofReal_sum_of_nonneg (fun n _ ↦ hnn n), ← Finset.mul_sum,
        literalCrowdNormConst, inv_mul_cancel₀ (Finset.sum_pos
          (fun n _ ↦ literalCrowdStatWeight_pos hG hc N n) Finset.univ_nonempty).ne',
        ENNReal.ofReal_one])

/-- Singleton real probability of `literalCrowdStatPMF`. -/
theorem literalCrowdStatPMF_apply_real [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected)
    {c : ℝ} (hc : c < 1) (N : ℕ+) (n : CrowdConfig V N) :
    (literalCrowdStatPMF hG hc N).toMeasure.real {n} =
      literalCrowdNormConst G c N * literalCrowdStatWeight G c N n := by
  rw [measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton n)]
  dsimp only [literalCrowdStatPMF]
  rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal
    (mul_nonneg (literalCrowdNormConst_pos hG hc N).le
      (literalCrowdStatWeight_pos hG hc N n).le)]

/-- The complete graph $K_2$ on `Fin 2` is connected. -/
theorem connected_top_finTwo : (⊤ : SimpleGraph (Fin 2)).Connected :=
  ⟨fun u v ↦ by
    by_cases h : u = v
    · subst h; exact SimpleGraph.Reachable.refl u
    · exact SimpleGraph.Adj.reachable (by simp [h])⟩

private lemma routingStatDist_top_finTwo (i : Fin 2) :
    routingStatDist (⊤ : SimpleGraph (Fin 2)) i = 1 / 2 := by
  rw [routingStatDist_apply]
  have hdeg : ∀ k : Fin 2, (⊤ : SimpleGraph (Fin 2)).degree k = 1 := by
    intro k
    fin_cases k <;> decide
  simp only [hdeg, Nat.cast_one, Fin.sum_univ_two]
  norm_num

private lemma routingMatrix_top_finTwo_zero_one :
    routingMatrix (⊤ : SimpleGraph (Fin 2)) 0 1 = 1 := by
  rw [routingMatrix_apply]
  have hadj : (⊤ : SimpleGraph (Fin 2)).Adj 0 1 := by decide
  have hdeg : (⊤ : SimpleGraph (Fin 2)).degree 0 = 1 := by decide
  simp [hadj, hdeg]

private lemma routingMatrix_top_finTwo_one_zero :
    routingMatrix (⊤ : SimpleGraph (Fin 2)) 1 0 = 1 := by
  rw [routingMatrix_apply]
  have hadj : (⊤ : SimpleGraph (Fin 2)).Adj 1 0 := by decide
  have hdeg : (⊤ : SimpleGraph (Fin 2)).degree 1 = 1 := by decide
  simp [hadj, hdeg]

private def cfg20 : CrowdConfig (Fin 2) 2 :=
  ⟨fun i ↦ if i = 0 then 2 else 0, by simp⟩

private def cfg11 : CrowdConfig (Fin 2) 2 :=
  ⟨fun _ ↦ 1, by simp⟩

private def cfg02 : CrowdConfig (Fin 2) 2 :=
  ⟨fun i ↦ if i = 0 then 0 else 2, by simp [Fin.sum_univ_two]⟩

private lemma crowdConfig_fin2_two_cases (n : CrowdConfig (Fin 2) 2) :
    n = cfg20 ∨ n = cfg11 ∨ n = cfg02 := by
  have hsum : n.1 0 + n.1 1 = 2 := by simpa [Fin.sum_univ_two] using n.2
  have hn0 : n.1 0 = 2 ∧ n.1 1 = 0 ∨ n.1 0 = 1 ∧ n.1 1 = 1 ∨ n.1 0 = 0 ∧ n.1 1 = 2 := by
    omega
  rcases hn0 with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
  · left
    ext i
    fin_cases i <;> simp [cfg20, h0, h1]
  · right; left
    ext i
    fin_cases i <;> simp [cfg11, h0, h1]
  · right; right
    ext i
    fin_cases i <;> simp [cfg02, h0, h1]

private lemma cfg20_ne_cfg11 : cfg20 ≠ cfg11 := by
  intro h
  have := congrArg (fun n : CrowdConfig (Fin 2) 2 ↦ n.1 0) h
  norm_num [cfg20, cfg11] at this

private lemma cfg20_ne_cfg02 : cfg20 ≠ cfg02 := by
  intro h
  have := congrArg (fun n : CrowdConfig (Fin 2) 2 ↦ n.1 0) h
  norm_num [cfg20, cfg02] at this

private lemma cfg11_ne_cfg02 : cfg11 ≠ cfg02 := by
  intro h
  have := congrArg (fun n : CrowdConfig (Fin 2) 2 ↦ n.1 0) h
  norm_num [cfg11, cfg02] at this

private lemma univ_crowdConfig_fin2_two :
    (Finset.univ : Finset (CrowdConfig (Fin 2) 2)) = {cfg20, cfg11, cfg02} := by
  ext n
  simp [crowdConfig_fin2_two_cases n]

private lemma literalCrowdStatFactor_k2_val (i : Fin 2) :
    literalCrowdStatFactor (⊤ : SimpleGraph (Fin 2)) (1 / 2 : ℝ) i 0 = 1 ∧
    literalCrowdStatFactor (⊤ : SimpleGraph (Fin 2)) (1 / 2 : ℝ) i 1 = 1 / 2 ∧
    literalCrowdStatFactor (⊤ : SimpleGraph (Fin 2)) (1 / 2 : ℝ) i 2 = 1 / 16 := by
  have hθ : routingStatDist (⊤ : SimpleGraph (Fin 2)) i = 1 / 2 :=
    routingStatDist_top_finTwo i
  refine ⟨?_, ?_, ?_⟩
  · simp [literalCrowdStatFactor, hθ]
  · simp [literalCrowdStatFactor, hθ, crowdDepRate_apply]
  · rw [literalCrowdStatFactor_apply,
      show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by decide,
      Finset.prod_pair (by decide : (1 : ℕ) ≠ 2),
      crowdDepRate_apply, crowdDepRate_apply, hθ]
    norm_num

private lemma crowdStatFactor_k2_val (i : Fin 2) :
    crowdStatFactor (⊤ : SimpleGraph (Fin 2)) (1 / 2 : ℝ) i 0 = 1 ∧
    crowdStatFactor (⊤ : SimpleGraph (Fin 2)) (1 / 2 : ℝ) i 1 = 1 / 2 ∧
    crowdStatFactor (⊤ : SimpleGraph (Fin 2)) (1 / 2 : ℝ) i 2 = 1 / 4 := by
  have hθ : routingStatDist (⊤ : SimpleGraph (Fin 2)) i = 1 / 2 :=
    routingStatDist_top_finTwo i
  refine ⟨?_, ?_, ?_⟩
  · simp [crowdStatFactor_apply, hθ]
  · simp [crowdStatFactor_apply, hθ, crowdDepRate_apply]
  · rw [crowdStatFactor_apply,
      show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by decide,
      Finset.prod_pair (by decide : (1 : ℕ) ≠ 2),
      crowdDepRate_apply, crowdDepRate_apply, hθ]
    norm_num

private lemma moveConfig_cfg20 :
    moveConfig cfg20 (by decide : (0 : Fin 2) ≠ 1) (by decide) = cfg11 := by
  ext i
  fin_cases i <;> decide

private lemma moveConfig_cfg11_one_zero :
    moveConfig cfg11 (by decide : (1 : Fin 2) ≠ 0) (by decide) = cfg20 := by
  ext i
  fin_cases i <;> decide

/-- On $K_2$ (`⊤ : SimpleGraph (Fin 2)`), $N = 2$, and $c = 1/2$, `literalCrowdStatPMF` fails
detailed balance for `crowdJumpRate`. -/
theorem not_isJumpReversible_literalCrowdStatPMF_k2 :
    ¬ IsJumpReversible
      (literalCrowdStatPMF connected_top_finTwo (c := (1 / 2 : ℝ)) (by norm_num) 2).toMeasure
      (crowdJumpRate (⊤ : SimpleGraph (Fin 2)) (1 / 2 : ℝ) 2) := by
  intro hrev
  have hbal := hrev (x := cfg20) (y := cfg11) cfg20_ne_cfg11
  rw [literalCrowdStatPMF_apply_real, literalCrowdStatPMF_apply_real] at hbal
  have hnorm_pos : 0 < literalCrowdNormConst (⊤ : SimpleGraph (Fin 2)) (1 / 2 : ℝ) 2 :=
    literalCrowdNormConst_pos connected_top_finTwo (by norm_num) 2
  have hw20 : literalCrowdStatWeight (⊤ : SimpleGraph (Fin 2)) (1 / 2 : ℝ) 2 cfg20 = 1 / 16 := by
    dsimp only [literalCrowdStatWeight]
    rw [Fin.prod_univ_two]
    have h0 := (literalCrowdStatFactor_k2_val 0).2.2
    have h1 := (literalCrowdStatFactor_k2_val 1).1
    change literalCrowdStatFactor _ _ 0 (cfg20.1 0) * literalCrowdStatFactor _ _ 1 (cfg20.1 1) = _
    have hc0 : cfg20.1 0 = 2 := by decide
    have hc1 : cfg20.1 1 = 0 := by decide
    rw [hc0, hc1, h0, h1]
    norm_num
  have hw11 : literalCrowdStatWeight (⊤ : SimpleGraph (Fin 2)) (1 / 2 : ℝ) 2 cfg11 = 1 / 4 := by
    dsimp only [literalCrowdStatWeight]
    rw [Fin.prod_univ_two]
    have h0 := (literalCrowdStatFactor_k2_val 0).2.1
    have h1 := (literalCrowdStatFactor_k2_val 1).2.1
    change literalCrowdStatFactor _ _ 0 (cfg11.1 0) * literalCrowdStatFactor _ _ 1 (cfg11.1 1) = _
    have hc0 : cfg11.1 0 = 1 := by decide
    have hc1 : cfg11.1 1 = 1 := by decide
    rw [hc0, hc1, h0, h1]
    norm_num
  have hq_20_11 :
      crowdJumpRate (⊤ : SimpleGraph (Fin 2)) (1 / 2 : ℝ) 2 cfg20 cfg11 = 1 := by
    rw [← moveConfig_cfg20, crowdJumpRate_moveConfig]
    have hc0 : cfg20.1 0 = 2 := by decide
    rw [hc0, crowdDepRate_apply, routingMatrix_top_finTwo_zero_one]
    norm_num
  have hq_11_20 :
      crowdJumpRate (⊤ : SimpleGraph (Fin 2)) (1 / 2 : ℝ) 2 cfg11 cfg20 = 1 := by
    rw [← moveConfig_cfg11_one_zero, crowdJumpRate_moveConfig]
    have hc1 : cfg11.1 1 = 1 := by decide
    rw [hc1, crowdDepRate_apply, routingMatrix_top_finTwo_one_zero]
    norm_num
  rw [hw20, hw11, hq_20_11, hq_11_20] at hbal
  nlinarith

/-- On $K_2$, $N = 2$, and $c = 1/2$, `literalCrowdStatPMF` is not stationary for the CTMC
generator `crowdGenerator` ($P^{\mathrm{lit}} Q^2 \ne 0$). -/
theorem literalCrowdStatPMF_vecMul_crowdGenerator_k2_ne_zero :
    Matrix.vecMul (fun n ↦
      (literalCrowdStatPMF connected_top_finTwo (c := (1 / 2 : ℝ)) (by norm_num) 2).toMeasure.real
        {n}) (crowdGenerator (⊤ : SimpleGraph (Fin 2)) (1 / 2 : ℝ) 2) ≠ 0 := by
  intro hzero
  have h0 := congrFun hzero cfg20
  change (∑ n : CrowdConfig (Fin 2) 2,
    (literalCrowdStatPMF connected_top_finTwo (c := (1 / 2 : ℝ)) (by norm_num) 2).toMeasure.real
      {n} * crowdGenerator (⊤ : SimpleGraph (Fin 2)) (1 / 2 : ℝ) 2 n cfg20) = 0 at h0
  rw [univ_crowdConfig_fin2_two,
    Finset.sum_insert (by simp [cfg20_ne_cfg11, cfg20_ne_cfg02]),
    Finset.sum_insert (by simp [cfg11_ne_cfg02]), Finset.sum_singleton] at h0
  have hpmf (n : CrowdConfig (Fin 2) 2) :
      (literalCrowdStatPMF connected_top_finTwo (c := (1 / 2 : ℝ)) (by norm_num) 2).toMeasure.real
        {n} = literalCrowdNormConst (⊤ : SimpleGraph (Fin 2)) (1 / 2 : ℝ) 2 *
          literalCrowdStatWeight (⊤ : SimpleGraph (Fin 2)) (1 / 2 : ℝ) 2 n :=
    literalCrowdStatPMF_apply_real connected_top_finTwo (by norm_num) 2 n
  have hw20 : literalCrowdStatWeight (⊤ : SimpleGraph (Fin 2)) (1 / 2 : ℝ) 2 cfg20 = 1 / 16 := by
    dsimp only [literalCrowdStatWeight]
    rw [Fin.prod_univ_two]
    have hc0 : cfg20.1 0 = 2 := by decide
    have hc1 : cfg20.1 1 = 0 := by decide
    rw [hc0, hc1, (literalCrowdStatFactor_k2_val 0).2.2, (literalCrowdStatFactor_k2_val 1).1]
    norm_num
  have hw11 : literalCrowdStatWeight (⊤ : SimpleGraph (Fin 2)) (1 / 2 : ℝ) 2 cfg11 = 1 / 4 := by
    dsimp only [literalCrowdStatWeight]
    rw [Fin.prod_univ_two]
    have hc0 : cfg11.1 0 = 1 := by decide
    have hc1 : cfg11.1 1 = 1 := by decide
    rw [hc0, hc1, (literalCrowdStatFactor_k2_val 0).2.1, (literalCrowdStatFactor_k2_val 1).2.1]
    norm_num
  have hw02 : literalCrowdStatWeight (⊤ : SimpleGraph (Fin 2)) (1 / 2 : ℝ) 2 cfg02 = 1 / 16 := by
    dsimp only [literalCrowdStatWeight]
    rw [Fin.prod_univ_two]
    have hc0 : cfg02.1 0 = 0 := by decide
    have hc1 : cfg02.1 1 = 2 := by decide
    rw [hc0, hc1, (literalCrowdStatFactor_k2_val 0).1, (literalCrowdStatFactor_k2_val 1).2.2]
    norm_num
  have hgen_row20 :
      crowdGenerator (⊤ : SimpleGraph (Fin 2)) (1 / 2 : ℝ) 2 cfg20 cfg20 +
        crowdGenerator (⊤ : SimpleGraph (Fin 2)) (1 / 2 : ℝ) 2 cfg20 cfg11 +
        crowdGenerator (⊤ : SimpleGraph (Fin 2)) (1 / 2 : ℝ) 2 cfg20 cfg02 = 0 := by
    have hrow := (isMarkovGenerator_crowdGenerator (⊤ : SimpleGraph (Fin 2))
      (c := (1 / 2 : ℝ)) (by norm_num) 2).row_sum cfg20
    rw [univ_crowdConfig_fin2_two,
      Finset.sum_insert (by simp [cfg20_ne_cfg11, cfg20_ne_cfg02]),
      Finset.sum_insert (by simp [cfg11_ne_cfg02]), Finset.sum_singleton] at hrow
    linarith
  have hq20_11 :
      crowdGenerator (⊤ : SimpleGraph (Fin 2)) (1 / 2 : ℝ) 2 cfg20 cfg11 = 1 := by
    rw [crowdGenerator_of_ne _ _ _ cfg20_ne_cfg11, ← moveConfig_cfg20, crowdJumpRate_moveConfig]
    have hc0 : cfg20.1 0 = 2 := by decide
    rw [hc0, crowdDepRate_apply, routingMatrix_top_finTwo_zero_one]
    norm_num
  have hq20_02 :
      crowdGenerator (⊤ : SimpleGraph (Fin 2)) (1 / 2 : ℝ) 2 cfg20 cfg02 = 0 := by
    rw [crowdGenerator_of_ne _ _ _ cfg20_ne_cfg02]
    refine crowdJumpRate_eq_zero_of_not_move _ _ _ fun i j hij hi heq ↦ ?_
    have hi_val : cfg02.1 i = cfg20.1 i - 1 := by
      have := congrArg (fun m : CrowdConfig (Fin 2) 2 ↦ m.1 i) heq
      simpa using this
    fin_cases i
    · have h0a : cfg02.1 0 = 0 := by decide
      have h0b : cfg20.1 0 = 2 := by decide
      dsimp at hi_val
      omega
    · have h1b : cfg20.1 1 = 0 := by decide
      dsimp at hi
      omega
  have hq20_20 :
      crowdGenerator (⊤ : SimpleGraph (Fin 2)) (1 / 2 : ℝ) 2 cfg20 cfg20 = -1 := by
    linarith
  have hq11_20 :
      crowdGenerator (⊤ : SimpleGraph (Fin 2)) (1 / 2 : ℝ) 2 cfg11 cfg20 = 1 := by
    rw [crowdGenerator_of_ne _ _ _ cfg20_ne_cfg11.symm, ← moveConfig_cfg11_one_zero,
      crowdJumpRate_moveConfig]
    have hc1 : cfg11.1 1 = 1 := by decide
    rw [hc1, crowdDepRate_apply, routingMatrix_top_finTwo_one_zero]
    norm_num
  have hq02_20 :
      crowdGenerator (⊤ : SimpleGraph (Fin 2)) (1 / 2 : ℝ) 2 cfg02 cfg20 = 0 := by
    rw [crowdGenerator_of_ne _ _ _ cfg20_ne_cfg02.symm]
    refine crowdJumpRate_eq_zero_of_not_move _ _ _ fun i j hij hi heq ↦ ?_
    have hi_val : cfg20.1 i = cfg02.1 i - 1 := by
      have := congrArg (fun m : CrowdConfig (Fin 2) 2 ↦ m.1 i) heq
      simpa using this
    fin_cases i
    · have h0a : cfg02.1 0 = 0 := by decide
      dsimp at hi
      omega
    · have h1a : cfg02.1 1 = 2 := by decide
      have h1b : cfg20.1 1 = 0 := by decide
      dsimp at hi_val
      omega
  rw [hpmf cfg20, hpmf cfg11, hpmf cfg02, hw20, hw11, hw02, hq20_20, hq11_20, hq02_20] at h0
  have hnorm_pos : 0 < literalCrowdNormConst (⊤ : SimpleGraph (Fin 2)) (1 / 2 : ℝ) 2 :=
    literalCrowdNormConst_pos connected_top_finTwo (by norm_num) 2
  nlinarith

/-- On $K_2$, $N = 2$, and $c = 1/2$, `crowdStatPMF` assigns equal stationary probability $1/3$ to
every configuration `(2, 0)`, `(1, 1)`, and `(0, 2)`. -/
theorem crowdStatPMF_k2_eq_third (n : CrowdConfig (Fin 2) 2) :
    (crowdStatPMF connected_top_finTwo (c := (1 / 2 : ℝ)) (by norm_num) 2).toMeasure.real {n} =
      1 / 3 := by
  have hw (m : CrowdConfig (Fin 2) 2) :
      crowdStatWeight (⊤ : SimpleGraph (Fin 2)) (1 / 2 : ℝ) 2 m = 1 / 4 := by
    rcases crowdConfig_fin2_two_cases m with rfl | rfl | rfl
    · rw [crowdStatWeight_apply, Fin.prod_univ_two]
      have hc0 : cfg20.1 0 = 2 := by decide
      have hc1 : cfg20.1 1 = 0 := by decide
      rw [hc0, hc1, (crowdStatFactor_k2_val 0).2.2, (crowdStatFactor_k2_val 1).1]
      norm_num
    · rw [crowdStatWeight_apply, Fin.prod_univ_two]
      have hc0 : cfg11.1 0 = 1 := by decide
      have hc1 : cfg11.1 1 = 1 := by decide
      rw [hc0, hc1, (crowdStatFactor_k2_val 0).2.1, (crowdStatFactor_k2_val 1).2.1]
      norm_num
    · rw [crowdStatWeight_apply, Fin.prod_univ_two]
      have hc0 : cfg02.1 0 = 0 := by decide
      have hc1 : cfg02.1 1 = 2 := by decide
      rw [hc0, hc1, (crowdStatFactor_k2_val 0).1, (crowdStatFactor_k2_val 1).2.2]
      norm_num
  have hsum1 :
      ∑ m : CrowdConfig (Fin 2) 2,
        (crowdStatPMF connected_top_finTwo (c := (1 / 2 : ℝ)) (by norm_num) 2).toMeasure.real
          {m} = 1 := by
    let μ := (crowdStatPMF connected_top_finTwo (c := (1 / 2 : ℝ)) (by norm_num) 2).toMeasure
    have hint : ∫ _x : CrowdConfig (Fin 2) 2, (1 : ℝ) ∂μ =
        ∑ m : CrowdConfig (Fin 2) 2, μ.real {m} := by
      simp [integral_fintype (μ := μ) (f := fun _ : CrowdConfig (Fin 2) 2 ↦ (1 : ℝ)) (.of_finite)]
    rw [← hint, integral_const]
    simp [μ, measureReal_def, measure_univ]
  have hval : ∀ m : CrowdConfig (Fin 2) 2,
      (crowdStatPMF connected_top_finTwo (c := (1 / 2 : ℝ)) (by norm_num) 2).toMeasure.real {m} =
        crowdNormConst (⊤ : SimpleGraph (Fin 2)) (1 / 2 : ℝ) 2 * (1 / 4) := fun m ↦ by
    rw [crowdStatPMF_apply_real, hw m]
  rw [univ_crowdConfig_fin2_two,
    Finset.sum_insert (by simp [cfg20_ne_cfg11, cfg20_ne_cfg02]),
    Finset.sum_insert (by simp [cfg11_ne_cfg02]), Finset.sum_singleton,
    hval cfg20, hval cfg11, hval cfg02] at hsum1
  rw [hval n]
  linarith

end ProductFormLiteralCounterexample

end Papers.arxiv_1009_5021
