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

public import PaperLib.Probability.Renewal.FiniteTimeZeroReserveRuin.PoissonBridge
public import Papers.arxiv_1009_5021.CrowdStationary
public import TauCeti.Probability.Process.MarkovChain

import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Kernel.Matrix.Invariance

/-!
# Poisson Uniformization and Raw Càdlàg Trajectories of the Crowd Dynamics CTMC

Constructs the rate-$N$ Poisson-uniformized discrete-time Markov chain `crowdUnifKernel`, the
product path measure `crowdPathMeasure`, the exponential inter-arrival sums `arrivalSum` and
regularity event `GoodArrivals`, and the càdlàg rescaled sample path `crowdScaledPath` in
`SkorokhodSpace (Simplex V)` for Section 5 of Jean-Yves Le Boudec's paper *The Stationary
Behaviour of Fluid Limits of Reversible Processes is Concentrated on Stationary Points*
(`arXiv:1009.5021v4`).

## Main declarations

- `Papers.«arxiv-1009.5021».departureRate_crowdGenerator_le`,
  `Papers.«arxiv-1009.5021».crowdUnifMatrix`,
  `Papers.«arxiv-1009.5021».crowdUnifKernel`,
  `Papers.«arxiv-1009.5021».crowdUnifKernel_apply_singleton`,
  `Papers.«arxiv-1009.5021».crowdUnifKernel_pow_apply_singleton`.
- `Papers.«arxiv-1009.5021».CrowdSampleSpace`,
  `Papers.«arxiv-1009.5021».crowdPathMeasure`,
  `Papers.«arxiv-1009.5021».arrivalSum`, `Papers.«arxiv-1009.5021».GoodArrivals`,
  `Papers.«arxiv-1009.5021».ae_goodArrivals`.
- `Papers.«arxiv-1009.5021».crowdCTMCRaw`,
  `Papers.«arxiv-1009.5021».isCadlag_crowdCTMCRaw`,
  `Papers.«arxiv-1009.5021».crowdScaledPath`.

## Source correspondence

Corresponds to `ex.tex` (Section 5):
- Continuous-time Markov chain $X^N(t)$ and rescaled occupancy process $Y^N(t) = X^N(t) / N$
  (Eq. (17), lines 15--45): `crowdUnifMatrix`, `crowdUnifKernel`, `crowdPathMeasure`,
  `crowdCTMCRaw`, `crowdScaledPath`.
-/

public section

namespace Papers.arxiv_1009_5021

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal Matrix NNReal ProbabilityTheory Topology

/-! ### 1. Uniformized discrete-time Markov chain and path-space measure -/

section SampleSpace

/-- Canonical sample space `(ℕ → CrowdConfig V N) × (ℕ → ℝ)` pairing the discrete uniformized
Markov chain trajectory with inter-arrival clock increments. -/
abbrev CrowdSampleSpace (V : Type*) [Fintype V] (N : ℕ+) : Type _ :=
  (ℕ → CrowdConfig V N) × (ℕ → ℝ)

end SampleSpace

section UniformizedChain

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Total departure rate from any state `n : CrowdConfig V N` is bounded above by `N`
whenever `0 ≤ c ≤ 1`. -/
theorem departureRate_crowdGenerator_le [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected)
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (N : ℕ+) (n : CrowdConfig V N) :
    Matrix.departureRate (crowdGenerator G c N) n ≤ (N : ℝ) := by
  rw [Matrix.departureRate_def]
  have hoff : ∀ n' ∈ Finset.univ.erase n,
      crowdGenerator G c N n n' = crowdJumpRate G c N n n' := fun n' hn' ↦
    crowdGenerator_of_ne G c N (Finset.ne_of_mem_erase hn').symm
  rw [Finset.sum_congr rfl hoff]
  calc ∑ n' ∈ Finset.univ.erase n, crowdJumpRate G c N n n'
      ≤ ∑ n' : CrowdConfig V N, crowdJumpRate G c N n n' :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun n' _ _ ↦ crowdJumpRate_nonneg G hc1 N n n'
    _ = ∑ i : V, ∑ j : V,
          if h : i ≠ j ∧ 1 ≤ n.1 i then
            (n.1 i : ℝ) * crowdDepRate c (n.1 i) * routingMatrix G i j
          else 0 := by
        simpa only [mul_one] using sum_crowdJumpRate_mul G c N n (fun _ ↦ 1)
    _ ≤ ∑ i : V, ∑ j : V, (n.1 i : ℝ) * routingMatrix G i j := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        split_ifs with h
        · have hle : crowdDepRate c (n.1 i) ≤ 1 := crowdDepRate_le_one hc0 hc1 (n.1 i)
          have hnn : 0 ≤ (n.1 i : ℝ) * routingMatrix G i j :=
            mul_nonneg (Nat.cast_nonneg _) (routingMatrix_nonneg G i j)
          calc (n.1 i : ℝ) * crowdDepRate c (n.1 i) * routingMatrix G i j
              = crowdDepRate c (n.1 i) * ((n.1 i : ℝ) * routingMatrix G i j) := by ring
            _ ≤ 1 * ((n.1 i : ℝ) * routingMatrix G i j) :=
                mul_le_mul_of_nonneg_right hle hnn
            _ = (n.1 i : ℝ) * routingMatrix G i j := one_mul _
        · exact mul_nonneg (Nat.cast_nonneg _) (routingMatrix_nonneg G i j)
    _ = ∑ i : V, (n.1 i : ℝ) * ∑ j : V, routingMatrix G i j :=
        Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
    _ = ∑ i : V, (n.1 i : ℝ) := by simp [sum_routingMatrix_row hG]
    _ = (N : ℝ) := by exact_mod_cast n.2

/-- Uniformized discrete-time transition matrix $P^N = I + N^{-1} Q^N$ for $X^N$. -/
noncomputable def crowdUnifMatrix (G : SimpleGraph V) (c : ℝ) (N : ℕ+) :
    Matrix (CrowdConfig V N) (CrowdConfig V N) ℝ :=
  Matrix.uniformizedChain (crowdGenerator G c N) (N : ℝ)

/-- Unfolding identity for `crowdUnifMatrix`. -/
theorem crowdUnifMatrix_def (G : SimpleGraph V) (c : ℝ) (N : ℕ+) :
    crowdUnifMatrix G c N = Matrix.uniformizedChain (crowdGenerator G c N) (N : ℝ) := by rfl

/-- Off-diagonal entry formula `crowdUnifMatrix G c N n n' = (N : ℝ)⁻¹ * crowdJumpRate G c N n n'`
for `n ≠ n'`. -/
theorem crowdUnifMatrix_of_ne (G : SimpleGraph V) (c : ℝ) (N : ℕ+)
    {n n' : CrowdConfig V N} (hne : n ≠ n') :
    crowdUnifMatrix G c N n n' = (N : ℝ)⁻¹ * crowdJumpRate G c N n n' := by
  rw [crowdUnifMatrix_def, Matrix.uniformizedChain_of_ne _ _ hne, crowdGenerator_of_ne _ _ _ hne]

/-- `crowdUnifMatrix G c N` is row-stochastic whenever `0 ≤ c ≤ 1` on a connected nontrivial
graph. -/
theorem isStochasticMatrix_crowdUnifMatrix [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected)
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (N : ℕ+) :
    IsStochasticMatrix (crowdUnifMatrix G c N) :=
  Matrix.isStochasticMatrix_uniformizedChain (isMarkovGenerator_crowdGenerator G hc1 N)
    (Nat.cast_pos.mpr N.pos) (departureRate_crowdGenerator_le hG hc0 hc1 N)

/-- Row-stochastic Markov kernel for one uniformized step of $X^N$. -/
noncomputable def crowdUnifKernel [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected)
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (N : ℕ+) :
    Kernel (CrowdConfig V N) (CrowdConfig V N) :=
  Matrix.rowStochastic.toKernel
    ⟨Matrix.of fun i j ↦ ⟨crowdUnifMatrix G c N i j,
        (isStochasticMatrix_crowdUnifMatrix hG hc0 hc1 N).nonneg i j⟩,
      by
        rw [Matrix.mem_rowStochastic_iff_sum]
        refine ⟨fun _ _ ↦ zero_le, fun i ↦ ?_⟩
        ext
        push_cast
        exact (isStochasticMatrix_crowdUnifMatrix hG hc0 hc1 N).row_sum i⟩

/-- `crowdUnifKernel hG hc0 hc1 N` is a Markov kernel. -/
instance instIsMarkovKernelCrowdUnifKernel [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected)
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (N : ℕ+) :
    IsMarkovKernel (crowdUnifKernel hG hc0 hc1 N) :=
  inferInstanceAs (IsMarkovKernel (Matrix.rowStochastic.toKernel _))

/-- Real singleton transition probability of `crowdUnifKernel` equals `crowdUnifMatrix`. -/
theorem crowdUnifKernel_apply_singleton [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected)
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (N : ℕ+) (n₁ n₂ : CrowdConfig V N) :
    (crowdUnifKernel hG hc0 hc1 N n₁ {n₂}).toReal = crowdUnifMatrix G c N n₁ n₂ := by
  dsimp only [crowdUnifKernel]
  rw [Matrix.rowStochastic.toKernel_apply_singleton, ENNReal.coe_toReal]
  rfl

/-- Real `m`-step singleton transition probability of `crowdUnifKernel ^ m` equals
`(crowdUnifMatrix G c N ^ m) n₀ n`. -/
theorem crowdUnifKernel_pow_apply_singleton [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected)
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (N : ℕ+) (m : ℕ) (n₀ n : CrowdConfig V N) :
    ((crowdUnifKernel hG hc0 hc1 N ^ m) n₀ {n}).toReal = (crowdUnifMatrix G c N ^ m) n₀ n := by
  let M : Matrix.rowStochastic ℝ≥0 (CrowdConfig V N) :=
    ⟨Matrix.of fun i j ↦ ⟨crowdUnifMatrix G c N i j,
        (isStochasticMatrix_crowdUnifMatrix hG hc0 hc1 N).nonneg i j⟩,
      by
        rw [Matrix.mem_rowStochastic_iff_sum]
        refine ⟨fun _ _ ↦ zero_le, fun i ↦ ?_⟩
        ext
        push_cast
        exact (isStochasticMatrix_crowdUnifMatrix hG hc0 hc1 N).row_sum i⟩
  change (((Matrix.rowStochastic.toKernel M) ^ m) n₀ {n}).toReal = _
  rw [← Matrix.rowStochastic.toKernel_pow, Matrix.rowStochastic.toKernel_apply_singleton,
    ENNReal.coe_toReal]
  have hpow : ((M ^ m).val n₀ n : ℝ) = (crowdUnifMatrix G c N ^ m) n₀ n := by
    induction m generalizing n₀ n with
    | zero =>
        rw [pow_zero, pow_zero]
        change ((1 : Matrix (CrowdConfig V N) (CrowdConfig V N) ℝ≥0) n₀ n : ℝ) =
          (1 : Matrix (CrowdConfig V N) (CrowdConfig V N) ℝ) n₀ n
        by_cases h : n₀ = n
        · subst h; simp
        · simp [h]
    | succ k ih =>
        rw [pow_succ, Submonoid.coe_mul, Matrix.mul_apply, pow_succ, Matrix.mul_apply]
        push_cast
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        have hih := ih n₀ r
        change (((M ^ k).val n₀ r : ℝ) * (M.val r n : ℝ)) = _
        rw [hih]
        rfl
  exact hpow

/-- Uniformized path measure starting at `n₀ : CrowdConfig V N`: product of the discrete Markov
chain law `Kernel.markovChainKernel (crowdUnifKernel hG hc0 hc1 N) n₀` and i.i.d. rate-`N`
exponential inter-arrival times `Measure.infinitePi (fun _ : ℕ ↦ expMeasure (N : ℝ))`. -/
@[expose] noncomputable def crowdPathMeasure [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected)
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (N : ℕ+) (n₀ : CrowdConfig V N) :
    Measure (CrowdSampleSpace V N) :=
  (Kernel.markovChainKernel (crowdUnifKernel hG hc0 hc1 N) n₀).prod
    (Measure.infinitePi fun _ : ℕ ↦ expMeasure (N : ℝ))

/-- Unfolding identity for `crowdPathMeasure`. -/
theorem crowdPathMeasure_def [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected)
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (N : ℕ+) (n₀ : CrowdConfig V N) :
    crowdPathMeasure hG hc0 hc1 N n₀ =
      (Kernel.markovChainKernel (crowdUnifKernel hG hc0 hc1 N) n₀).prod
        (Measure.infinitePi fun _ : ℕ ↦ expMeasure (N : ℝ)) := rfl

/-- `crowdPathMeasure hG hc0 hc1 N n₀` is a probability measure on `CrowdSampleSpace V N`. -/
instance instIsProbabilityMeasureCrowdPathMeasure [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (N : ℕ+) (n₀ : CrowdConfig V N) :
    IsProbabilityMeasure (crowdPathMeasure hG hc0 hc1 N n₀) := by
  let _ : IsProbabilityMeasure (expMeasure (N : ℝ)) :=
    isProbabilityMeasure_expMeasure (Nat.cast_pos.mpr N.pos)
  exact Measure.prod.instIsProbabilityMeasure _ _

end UniformizedChain

/-! ### 2. Inter-arrival partial sums and càdlàg sample trajectories -/

section ArrivalClock

/-- Partial sum of inter-arrival times $T_k(\xi) = \sum_{j=0}^{k-1} \xi_j$. -/
def arrivalSum (k : ℕ) (ξ : ℕ → ℝ) : ℝ :=
  ∑ j ∈ Finset.range k, ξ j

/-- Unfolding formula for `arrivalSum`. -/
theorem arrivalSum_def (k : ℕ) (ξ : ℕ → ℝ) :
    arrivalSum k ξ = ∑ j ∈ Finset.range k, ξ j := by rfl

@[simp]
theorem arrivalSum_zero (ξ : ℕ → ℝ) : arrivalSum 0 ξ = 0 := Finset.sum_range_zero _

/-- Step recurrence `arrivalSum (k + 1) ξ = arrivalSum k ξ + ξ k`. -/
theorem arrivalSum_succ (k : ℕ) (ξ : ℕ → ℝ) : arrivalSum (k + 1) ξ = arrivalSum k ξ + ξ k :=
  Finset.sum_range_succ _ _

/-- Well-behaved inter-arrival event: all inter-arrival times are strictly positive and their
partial sums diverge to $+\infty$. -/
def GoodArrivals (ξ : ℕ → ℝ) : Prop :=
  (∀ k : ℕ, 0 < ξ k) ∧ Tendsto (fun k ↦ arrivalSum k ξ) atTop atTop

@[simp]
theorem goodArrivals_iff {ξ : ℕ → ℝ} :
    GoodArrivals ξ ↔ (∀ k : ℕ, 0 < ξ k) ∧ Tendsto (fun k ↦ arrivalSum k ξ) atTop atTop := by
  rfl

/-- Every inter-arrival time in `GoodArrivals ξ` is strictly positive. -/
theorem GoodArrivals.pos {ξ : ℕ → ℝ} (hξ : GoodArrivals ξ) (k : ℕ) : 0 < ξ k := hξ.1 k

/-- Partial arrival sums diverge to $+\infty$ on `GoodArrivals ξ`. -/
theorem GoodArrivals.tendsto {ξ : ℕ → ℝ} (hξ : GoodArrivals ξ) :
    Tendsto (fun k ↦ arrivalSum k ξ) atTop atTop := hξ.2

/-- Borel measurability of the event `{ξ : ℕ → ℝ | GoodArrivals ξ}`. -/
theorem measurableSet_goodArrivals :
    MeasurableSet {ξ : ℕ → ℝ | GoodArrivals ξ} := by
  have heq : {ξ : ℕ → ℝ | GoodArrivals ξ} =
      (⋂ k : ℕ, {ξ : ℕ → ℝ | 0 < ξ k}) ∩
        (⋂ M : ℕ, ⋃ K : ℕ, ⋂ k : ℕ, ⋂ (_ : K ≤ k), {ξ : ℕ → ℝ | (M : ℝ) ≤ arrivalSum k ξ}) := by
    ext ξ
    simp only [Set.mem_ofPred_eq, goodArrivals_iff, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_iUnion, tendsto_atTop_atTop]
    refine and_congr Iff.rfl ⟨fun h M ↦ ?_, fun h M ↦ ?_⟩
    · obtain ⟨K, hK⟩ := h (M : ℝ)
      exact ⟨K, fun k hk ↦ hK k hk⟩
    · obtain ⟨m, hm⟩ := exists_nat_ge M
      obtain ⟨K, hK⟩ := h m
      exact ⟨K, fun k hk ↦ hm.trans (hK k hk)⟩
  rw [heq]
  refine (MeasurableSet.iInter fun k ↦ measurableSet_lt measurable_const
    (measurable_pi_apply k)).inter ?_
  refine MeasurableSet.iInter fun M ↦ MeasurableSet.iUnion fun K ↦
    MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun _ ↦ ?_
  simpa only [arrivalSum_def] using
    measurableSet_le measurable_const (Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j)

/-- Under i.i.d. rate-`N` exponential inter-arrival times, `GoodArrivals` holds almost surely. -/
theorem ae_goodArrivals (N : ℕ+) :
    ∀ᵐ ξ ∂(Measure.infinitePi fun _ : ℕ ↦ expMeasure (N : ℝ)), GoodArrivals ξ := by
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr N.pos
  let _ : IsProbabilityMeasure (expMeasure (N : ℝ)) := isProbabilityMeasure_expMeasure hN
  let P_Δ := Measure.infinitePi fun _ : ℕ ↦ expMeasure (N : ℝ)
  have hind : iIndepFun (fun k (w : ℕ → ℝ) ↦ arrivalSum (k + 1) w - arrivalSum k w) P_Δ := by
    have hbase : iIndepFun (fun k (w : ℕ → ℝ) ↦ w k) P_Δ :=
      iIndepFun_infinitePi (P := fun _ : ℕ ↦ expMeasure (N : ℝ))
        (X := fun _ x ↦ x) (fun _ ↦ measurable_id)
    simpa [arrivalSum, Finset.sum_range_succ] using hbase
  have hstep := ae_tendsto_arrival_atTop_of_exp (P := P_Δ) (T_arr := arrivalSum) hN
    (fun _ ↦ arrivalSum_zero _) hind fun k ↦ by
      simpa [arrivalSum, Finset.sum_range_succ] using
        (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ expMeasure (N : ℝ)) k).hasLaw
  filter_upwards [hstep] with ξ ⟨hpos, htop⟩
  exact ⟨fun k ↦ by simpa [arrivalSum, Finset.sum_range_succ] using hpos k, htop⟩

/-- On `GoodArrivals ξ`, `arrivalEpochCount arrivalSum t ξ = k` whenever
`arrivalSum k ξ ≤ t < arrivalSum (k + 1) ξ`. -/
theorem arrivalEpochCount_eq_of_good {ξ : ℕ → ℝ} (hξ : GoodArrivals ξ) {t : ℝ}
    {k : ℕ} (h1 : arrivalSum k ξ ≤ t) (h2 : t < arrivalSum (k + 1) ξ) :
    arrivalEpochCount arrivalSum t ξ = k := by
  rw [arrivalEpochCount_apply]
  have hsm : StrictMono (fun j ↦ arrivalSum j ξ) := strictMono_nat_of_lt_succ fun j ↦ by
    rw [arrivalSum_succ]; linarith [hξ.1 j]
  have hset : {j : ℕ | arrivalSum j ξ ≤ t} = {j : ℕ | j ≤ k} := by
    ext j
    simp only [Set.mem_ofPred_eq]
    refine ⟨fun hj ↦ ?_, fun hj ↦ (hsm.monotone hj).trans h1⟩
    by_contra! hgt
    linarith [h2, hsm.monotone (show k + 1 ≤ j by omega)]
  rw [hset]
  exact le_antisymm (csSup_le ⟨0, Nat.zero_le k⟩ fun _ hj ↦ hj)
    (le_csSup ⟨k, fun _ hj ↦ hj⟩ (Set.mem_ofPred_eq.mpr le_rfl))

/-- On `GoodArrivals ξ`, every nonnegative time `t : ℝ≥0` falls into a unique arrival interval
`[arrivalSum k ξ, arrivalSum (k + 1) ξ)`. -/
theorem arrivalSum_cell_of_good {ξ : ℕ → ℝ} (hξ : GoodArrivals ξ) (t : ℝ≥0) :
    ∃ k : ℕ, arrivalSum k ξ ≤ (t : ℝ) ∧ (t : ℝ) < arrivalSum (k + 1) ξ := by
  obtain ⟨K, hK⟩ := (tendsto_atTop.mp hξ.2 ((t : ℝ) + 1)).exists_forall_of_atTop
  have hbdd : BddAbove {j : ℕ | arrivalSum j ξ ≤ (t : ℝ)} :=
    ⟨K, fun j (hj : arrivalSum j ξ ≤ (t : ℝ)) ↦ by by_contra! hgt; linarith [hK j hgt.le]⟩
  have h0 : 0 ∈ {j : ℕ | arrivalSum j ξ ≤ (t : ℝ)} := by simp [arrivalSum_zero]
  set k := sSup {j : ℕ | arrivalSum j ξ ≤ (t : ℝ)}
  refine ⟨k, Nat.sSup_mem ⟨0, h0⟩ hbdd, ?_⟩
  by_contra! hle
  exact Nat.not_succ_le_self k (le_csSup hbdd hle)

end ArrivalClock

section RawAndScaledTrajectory

variable {V : Type*} [Fintype V]

/-- Raw discrete-state CTMC trajectory $X^N(t, \omega)$ on `CrowdConfig V N`, defaulting to the
initial configuration `ω.1 0` on the null complement of `GoodArrivals`. -/
noncomputable def crowdCTMCRaw (N : ℕ+) (ω : CrowdSampleSpace V N) (t : ℝ≥0) :
    CrowdConfig V N := by
  classical
  exact if GoodArrivals ω.2 then ω.1 (arrivalEpochCount arrivalSum (t : ℝ) ω.2) else ω.1 0

/-- On `GoodArrivals ω.2`, `crowdCTMCRaw N ω t` evaluates the discrete Markov chain at epoch
`arrivalEpochCount arrivalSum (t : ℝ) ω.2`. -/
theorem crowdCTMCRaw_of_good (N : ℕ+) {ω : CrowdSampleSpace V N} (hgood : GoodArrivals ω.2)
    (t : ℝ≥0) :
    crowdCTMCRaw N ω t = ω.1 (arrivalEpochCount arrivalSum (t : ℝ) ω.2) := by
  classical
  dsimp only [crowdCTMCRaw]
  simp only [hgood, ↓reduceIte]

/-- Outside `GoodArrivals ω.2`, `crowdCTMCRaw N ω t` stays constant at `ω.1 0`. -/
theorem crowdCTMCRaw_of_not_good (N : ℕ+) {ω : CrowdSampleSpace V N} (hbad : ¬ GoodArrivals ω.2)
    (t : ℝ≥0) :
    crowdCTMCRaw N ω t = ω.1 0 := by
  classical
  dsimp only [crowdCTMCRaw]
  simp only [hbad, ↓reduceIte]

/-- Every rescaled sample path `t ↦ scaleConfig V N (crowdCTMCRaw N ω t)` is càdlàg on `[0, ∞)`. -/
theorem isCadlag_crowdCTMCRaw (N : ℕ+) (ω : CrowdSampleSpace V N) :
    IsCadlag (fun t : ℝ≥0 ↦ scaleConfig V N (crowdCTMCRaw N ω t)) := by
  classical
  by_cases hgood : GoodArrivals ω.2
  · have hsm : StrictMono (fun j ↦ arrivalSum j ω.2) := strictMono_nat_of_lt_succ fun j ↦ by
      rw [arrivalSum_succ]; linarith [hgood.1 j]
    refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
    · obtain ⟨k, hk1, hk2⟩ := arrivalSum_cell_of_good hgood t
      have ht_ep : arrivalEpochCount arrivalSum (t : ℝ) ω.2 = k :=
        arrivalEpochCount_eq_of_good hgood hk1 hk2
      have ht_eq : crowdCTMCRaw N ω t = ω.1 k := by
        rw [crowdCTMCRaw_of_good N hgood t, ht_ep]
      refine tendsto_const_nhds.congr' ?_
      let tnext : ℝ≥0 := ⟨arrivalSum (k + 1) ω.2, (hk1.trans hk2.le).trans'
        (by simpa [arrivalSum_zero] using hsm.monotone (Nat.zero_le k))⟩
      have hlt_nn : t < tnext := NNReal.coe_lt_coe.mp hk2
      filter_upwards [Ioo_mem_nhdsGT hlt_nn] with s hs
      have hs1 : arrivalSum k ω.2 ≤ (s : ℝ) := hk1.trans (NNReal.coe_le_coe.mpr hs.1.le)
      have hs2 : (s : ℝ) < arrivalSum (k + 1) ω.2 := NNReal.coe_lt_coe.mp hs.2
      have hs_ep : arrivalEpochCount arrivalSum (s : ℝ) ω.2 = k :=
        arrivalEpochCount_eq_of_good hgood hs1 hs2
      have hs_eq : crowdCTMCRaw N ω s = ω.1 k := by
        rw [crowdCTMCRaw_of_good N hgood s, hs_ep]
      rw [ht_eq, hs_eq]
    · rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with rfl | ht_pos
      · exact ⟨scaleConfig V N (crowdCTMCRaw N ω 0), by
          rw [show Set.Iio (0 : ℝ≥0) = ∅ by ext x; simp, nhdsWithin_empty]; exact tendsto_bot⟩
      · obtain ⟨k, hk1, hk2⟩ := arrivalSum_cell_of_good hgood t
        rcases eq_or_lt_of_le hk1 with heq | hlt
        · have hk_pos : 0 < k := by
            by_contra! hk0
            have hk_eq : k = 0 := Nat.le_zero.mp hk0
            subst hk_eq
            simp only [arrivalSum_zero] at heq
            exact ht_pos.ne' (NNReal.coe_injective heq.symm)
          let m := k - 1
          have hm1 : m + 1 = k := Nat.sub_add_cancel hk_pos
          have hm_nn : 0 ≤ arrivalSum m ω.2 := by
            simpa [arrivalSum_zero] using hsm.monotone (Nat.zero_le m)
          let tm : ℝ≥0 := ⟨arrivalSum m ω.2, hm_nn⟩
          have hlt_m : tm < t := by
            change arrivalSum m ω.2 < (t : ℝ)
            rw [← heq, ← hm1]
            exact hsm (Nat.lt_succ_self m)
          refine ⟨scaleConfig V N (ω.1 m), tendsto_const_nhds.congr' ?_⟩
          filter_upwards [Ioo_mem_nhdsLT hlt_m] with s hs
          have hs1 : arrivalSum m ω.2 ≤ (s : ℝ) := NNReal.coe_le_coe.mpr hs.1.le
          have hs2 : (s : ℝ) < arrivalSum (m + 1) ω.2 := by
            rw [hm1, heq]; exact NNReal.coe_lt_coe.mp hs.2
          have hs_ep : arrivalEpochCount arrivalSum (s : ℝ) ω.2 = m :=
            arrivalEpochCount_eq_of_good hgood hs1 hs2
          have hs_eq : crowdCTMCRaw N ω s = ω.1 m := by
            rw [crowdCTMCRaw_of_good N hgood s, hs_ep]
          rw [hs_eq]
        · have hk_nn : 0 ≤ arrivalSum k ω.2 := by
            simpa [arrivalSum_zero] using hsm.monotone (Nat.zero_le k)
          let tk : ℝ≥0 := ⟨arrivalSum k ω.2, hk_nn⟩
          have hlt_k : tk < t := NNReal.coe_lt_coe.mp hlt
          refine ⟨scaleConfig V N (ω.1 k), tendsto_const_nhds.congr' ?_⟩
          filter_upwards [Ioo_mem_nhdsLT hlt_k] with s hs
          have hs1 : arrivalSum k ω.2 ≤ (s : ℝ) := NNReal.coe_le_coe.mpr hs.1.le
          have hs2 : (s : ℝ) < arrivalSum (k + 1) ω.2 :=
            lt_trans (show (s : ℝ) < (t : ℝ) from NNReal.coe_lt_coe.mp hs.2) hk2
          have hs_ep : arrivalEpochCount arrivalSum (s : ℝ) ω.2 = k :=
            arrivalEpochCount_eq_of_good hgood hs1 hs2
          have hs_eq : crowdCTMCRaw N ω s = ω.1 k := by
            rw [crowdCTMCRaw_of_good N hgood s, hs_ep]
          rw [hs_eq]
  · have hconst : (fun t : ℝ≥0 ↦ scaleConfig V N (crowdCTMCRaw N ω t)) =
        fun _ ↦ scaleConfig V N (ω.1 0) := by
      ext t i
      rw [crowdCTMCRaw_of_not_good N hgood t]
    rw [hconst]
    exact continuous_const.isCadlag

/-- Rescaled càdlàg CTMC sample path $Y^N(\omega) = X^N(\omega)/N \in D([0, \infty), \Delta_V)$. -/
@[expose] noncomputable def crowdScaledPath (N : ℕ+) (ω : CrowdSampleSpace V N) :
    SkorokhodSpace (Simplex V) :=
  ⟨fun t ↦ scaleConfig V N (crowdCTMCRaw N ω t), isCadlag_crowdCTMCRaw N ω⟩

@[simp]
theorem crowdScaledPath_apply (N : ℕ+) (ω : CrowdSampleSpace V N) (t : ℝ≥0) :
    crowdScaledPath N ω t = scaleConfig V N (crowdCTMCRaw N ω t) := rfl

end RawAndScaledTrajectory

end Papers.arxiv_1009_5021
