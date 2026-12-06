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

public import PaperLib.Probability.InteractingParticleSystem.JumpGenerator
public import PaperLib.Probability.MarkovProcess.MatrixUniformization
public import Papers.arxiv_1009_5021.CrowdModel
public import Papers.arxiv_1009_5021.Defs
public import TauCeti.Probability.Kernel.Matrix.Basic

import Mathlib.Probability.Kernel.MeasurableIntegral
import TauCeti.Probability.Kernel.Matrix.Invariance

/-!
# Crowd Dynamics Generator, Product-Form Stationary Law, and Reversibility (Theorem 3)

Formalizes the normalized product-form stationary distribution $P^N$ (Eq. (14)), the conservative
continuous-time Markov chain generator $Q^N$ and matrix semigroup $\exp(t Q^N)$, and Theorem 3
(Section 5, `ex.tex:35-38`) of Jean-Yves Le Boudec's paper *The Stationary Behaviour of Fluid
Limits of Reversible Processes is Concentrated on Stationary Points* (`arXiv:1009.5021v4`):
- Normalized product-form law `crowdStatPMF` (Eq. (14)), single-person jump transitions
  `moveConfig`, jump rate kernel `crowdJumpRate`, conservative generator `crowdGenerator`, and
  exponential transition semigroup `crowdSemigroup`.
- Detailed balance of `crowdStatPMF` with respect to `crowdJumpRate`
  (`isJumpReversible_crowdStatPMF`) and semigroup detailed balance
  (`crowdStatPMF_mul_crowdSemigroup_comm`).
- Lifted simplex stationary law `crowdSimplexMeasure`, continuous Feller extension
  `crowdSimplexKernel` (`isFellerKernel_crowdSimplexKernel`), and simplex reversibility
  (`isReversibleMeasure_crowdSimplexMeasure`).

## Main declarations

- `Papers.arxiv_1009_5021.crowdNormConst`, `Papers.arxiv_1009_5021.crowdStatPMF`,
  `Papers.arxiv_1009_5021.moveConfig`, `Papers.arxiv_1009_5021.crowdJumpRate`,
  `Papers.arxiv_1009_5021.crowdGenerator`, `Papers.arxiv_1009_5021.crowdSemigroup`.
- `Papers.arxiv_1009_5021.isJumpReversible_crowdStatPMF`,
  `Papers.arxiv_1009_5021.crowdStatPMF_mul_crowdSemigroup_comm`.
- `Papers.arxiv_1009_5021.crowdConfigKernel`,
  `Papers.arxiv_1009_5021.crowdSimplexMeasure`,
  `Papers.arxiv_1009_5021.crowdSimplexKernel`,
  `Papers.arxiv_1009_5021.isFellerKernel_crowdSimplexKernel`,
  `Papers.arxiv_1009_5021.isReversibleMeasure_crowdSimplexMeasure`.

## Source correspondence

Corresponds to `ex.tex` (Section 5):
- Eq. (14) (lines 22--25): `crowdNormConst`, `crowdStatPMF`, `crowdSimplexMeasure`.
- Theorem 3 (lines 35--38): `isJumpReversible_crowdStatPMF`,
  `crowdStatPMF_mul_crowdSemigroup_comm`, `isFellerKernel_crowdSimplexKernel`,
  `isReversibleMeasure_crowdSimplexMeasure`.

## Formalization notes

See `Papers/arxiv_1009_5021/README.md` (`## Formalization Notes`) and
`Papers/arxiv_1009_5021/Errata.lean` for the denominator product in Eq. (14) (matching the v4
title-page Erratum footnote at `main.tex:598-601`).
-/

public section

namespace Papers.arxiv_1009_5021

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped BoundedContinuousFunction ENNReal Matrix NNReal ProbabilityTheory Topology

section ProductFormAndReversibility

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Normalizing constant $\eta^N = (\sum_n \prod_i f_i^N(n_i))^{-1}$ for `crowdStatWeight`. -/
noncomputable def crowdNormConst (G : SimpleGraph V) (c : ℝ) (N : ℕ+) : ℝ :=
  (∑ n : CrowdConfig V N, crowdStatWeight G c N n)⁻¹

/-- Strict positivity of `crowdNormConst` when `c < 1` on a connected nontrivial graph. -/
theorem crowdNormConst_pos [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected)
    {c : ℝ} (hc : c < 1) (N : ℕ+) : 0 < crowdNormConst G c N :=
  inv_pos.mpr (Finset.sum_pos (fun n _ ↦ crowdStatWeight_pos hG hc N n) Finset.univ_nonempty)

/-- Product-form stationary probability mass function $P^N$ on `CrowdConfig V N`. -/
noncomputable def crowdStatPMF [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected)
    {c : ℝ} (hc : c < 1) (N : ℕ+) : PMF (CrowdConfig V N) :=
  PMF.ofFintype
    (fun n ↦ ENNReal.ofReal (crowdNormConst G c N * crowdStatWeight G c N n))
    (by
      have hnn : ∀ n : CrowdConfig V N, 0 ≤ crowdNormConst G c N * crowdStatWeight G c N n :=
        fun n ↦ mul_nonneg (crowdNormConst_pos hG hc N).le (crowdStatWeight_pos hG hc N n).le
      rw [← ENNReal.ofReal_sum_of_nonneg (fun n _ ↦ hnn n), ← Finset.mul_sum, crowdNormConst,
        inv_mul_cancel₀ (Finset.sum_pos (fun n _ ↦ crowdStatWeight_pos hG hc N n)
          Finset.univ_nonempty).ne', ENNReal.ofReal_one])

/-- Real singleton mass `(crowdStatPMF hG hc N).toMeasure.real {n}` equals
`crowdNormConst G c N * crowdStatWeight G c N n`. -/
theorem crowdStatPMF_apply_real [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected)
    {c : ℝ} (hc : c < 1) (N : ℕ+) (n : CrowdConfig V N) :
    (crowdStatPMF hG hc N).toMeasure.real {n} =
      crowdNormConst G c N * crowdStatWeight G c N n := by
  rw [measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton n)]
  dsimp only [crowdStatPMF]
  rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal
    (mul_nonneg (crowdNormConst_pos hG hc N).le (crowdStatWeight_pos hG hc N n).le)]

/-- Transition `n - e_i + e_j` obtained by moving one person from vertex `i` to vertex `j`. -/
@[expose] def moveConfig {N : ℕ+} (n : CrowdConfig V N) {i j : V} (hij : i ≠ j)
    (hi : 1 ≤ n.1 i) : CrowdConfig V N :=
  ⟨fun k ↦ if k = i then n.1 i - 1 else if k = j then n.1 j + 1 else n.1 k, by
    let rest : Finset V := (Finset.univ.erase i).erase j
    have h1 : ∑ k : V, (if k = i then n.1 i - 1 else if k = j then n.1 j + 1 else n.1 k) =
        (n.1 i - 1) + (n.1 j + 1) + ∑ k ∈ rest, n.1 k := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
      simp only [↓reduceIte, hij.symm]
      have hrest : ∑ k ∈ rest, (if k = i then n.1 i - 1 else if k = j then n.1 j + 1 else n.1 k) =
          ∑ k ∈ rest, n.1 k :=
        Finset.sum_congr rfl fun k hk ↦ by
          have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
          have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          simp [hki, hkj]
      rw [hrest, ← add_assoc]
    have h2 : (∑ k : V, n.1 k) = n.1 i + n.1 j + ∑ k ∈ rest, n.1 k := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
        ← add_assoc]
    have hn2 : (∑ k : V, n.1 k) = (N : ℕ) := n.2
    have hsum : (n.1 i - 1) + (n.1 j + 1) + ∑ k ∈ rest, n.1 k = (N : ℕ) := by omega
    exact h1.trans hsum⟩

@[simp]
theorem moveConfig_apply_left {N : ℕ+} (n : CrowdConfig V N) {i j : V} (hij : i ≠ j)
    (hi : 1 ≤ n.1 i) : (moveConfig n hij hi).1 i = n.1 i - 1 := by
  simp [moveConfig]

@[simp]
theorem moveConfig_apply_right {N : ℕ+} (n : CrowdConfig V N) {i j : V} (hij : i ≠ j)
    (hi : 1 ≤ n.1 i) : (moveConfig n hij hi).1 j = n.1 j + 1 := by
  simp [moveConfig, hij.symm]

@[simp]
theorem moveConfig_apply_of_ne {N : ℕ+} (n : CrowdConfig V N) {i j k : V} (hij : i ≠ j)
    (hi : 1 ≤ n.1 i) (hki : k ≠ i) (hkj : k ≠ j) : (moveConfig n hij hi).1 k = n.1 k := by
  simp [moveConfig, hki, hkj]

/-- Moving one person between distinct vertices always changes the configuration. -/
theorem moveConfig_ne_self {N : ℕ+} (n : CrowdConfig V N) {i j : V} (hij : i ≠ j)
    (hi : 1 ≤ n.1 i) : moveConfig n hij hi ≠ n := by
  intro h
  have := congrArg (fun m : CrowdConfig V N ↦ m.1 i) h
  simp only [moveConfig_apply_left] at this
  omega

/-- A single-person move `moveConfig n hij hi` uniquely determines both the origin `i` and
destination `j`. -/
theorem moveConfig_eq_iff {N : ℕ+} {n n' : CrowdConfig V N} {i₁ j₁ i₂ j₂ : V}
    (hij₁ : i₁ ≠ j₁) (hi₁ : 1 ≤ n.1 i₁) (hij₂ : i₂ ≠ j₂) (hi₂ : 1 ≤ n.1 i₂)
    (h1 : n' = moveConfig n hij₁ hi₁) (h2 : n' = moveConfig n hij₂ hi₂) :
    i₁ = i₂ ∧ j₁ = j₂ := by
  have heq : moveConfig n hij₁ hi₁ = moveConfig n hij₂ hi₂ := h1.symm.trans h2
  have hi_eq : i₁ = i₂ := by
    by_contra hne
    have hv := congrArg (fun m : CrowdConfig V N ↦ m.1 i₁) heq
    rw [moveConfig_apply_left] at hv
    by_cases hij : i₁ = j₂
    · subst hij
      rw [moveConfig_apply_right] at hv
      omega
    · rw [moveConfig_apply_of_ne _ _ _ hne hij] at hv
      omega
  subst hi_eq
  have hj_eq : j₁ = j₂ := by
    by_contra hne
    have hv := congrArg (fun m : CrowdConfig V N ↦ m.1 j₁) heq
    rw [moveConfig_apply_right] at hv
    rw [moveConfig_apply_of_ne _ _ _ hij₁.symm hne] at hv
    omega
  exact ⟨rfl, hj_eq⟩

/-- Reversing a single-person move from `i` to `j` by moving from `j` back to `i` restores `n`. -/
theorem moveConfig_symm_eq {N : ℕ+} (n : CrowdConfig V N) {i j : V} (hij : i ≠ j)
    (hi : 1 ≤ n.1 i) :
    moveConfig (moveConfig n hij hi) hij.symm (by simp) = n := by
  ext k
  by_cases hki : k = i
  · subst hki
    rw [moveConfig_apply_right, moveConfig_apply_left]
    omega
  · by_cases hkj : k = j
    · subst hkj
      rw [moveConfig_apply_left, moveConfig_apply_right]
      omega
    · rw [moveConfig_apply_of_ne _ _ _ hkj hki, moveConfig_apply_of_ne _ _ _ hki hkj]

/-- Jump rate kernel $q^N(n, n')$ of $X^N$: moving one person from vertex `i` to vertex `j` at
rate $n_i \mu^N(n_i) Q_{i, j}$. -/
noncomputable def crowdJumpRate (G : SimpleGraph V) (c : ℝ) (N : ℕ+)
    (n n' : CrowdConfig V N) : ℝ :=
  ∑ i : V, ∑ j : V,
    if h : i ≠ j ∧ 1 ≤ n.1 i then
      if n' = moveConfig n h.1 h.2 then
        (n.1 i : ℝ) * crowdDepRate c (n.1 i) * routingMatrix G i j
      else 0
    else 0

/-- Jump rates `crowdJumpRate G c N n n'` are nonnegative whenever `c ≤ 1`. -/
theorem crowdJumpRate_nonneg (G : SimpleGraph V) {c : ℝ} (hc : c ≤ 1) (N : ℕ+)
    (n n' : CrowdConfig V N) : 0 ≤ crowdJumpRate G c N n n' := by
  refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
  split_ifs
  · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (crowdDepRate_nonneg hc _))
      (routingMatrix_nonneg G i j)
  · exact le_rfl
  · exact le_rfl

/-- `crowdJumpRate G c N` has nonnegative off-diagonal entries whenever `c ≤ 1`. -/
theorem hasNonnegOffDiag_crowdJumpRate (G : SimpleGraph V) {c : ℝ} (hc : c ≤ 1) (N : ℕ+) :
    HasNonnegOffDiag (crowdJumpRate G c N) :=
  hasNonnegOffDiag_of_nonneg (crowdJumpRate_nonneg G hc N)

/-- Exact jump rate from `n` to `moveConfig n hij hi`. -/
theorem crowdJumpRate_moveConfig (G : SimpleGraph V) (c : ℝ) (N : ℕ+)
    (n : CrowdConfig V N) {i j : V} (hij : i ≠ j) (hi : 1 ≤ n.1 i) :
    crowdJumpRate G c N n (moveConfig n hij hi) =
      (n.1 i : ℝ) * crowdDepRate c (n.1 i) * routingMatrix G i j := by
  dsimp only [crowdJumpRate]
  rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
  · simp [hij, hi]
  · intro j' _ hj'
    split_ifs with h1 h2
    · exfalso
      exact hj' (moveConfig_eq_iff h1.1 h1.2 hij hi h2 rfl).2
    · rfl
    · rfl
  · simp
  · intro i' _ hi'
    refine Finset.sum_eq_zero fun j' _ ↦ ?_
    split_ifs with h1 h2
    · exfalso
      exact hi' (moveConfig_eq_iff h1.1 h1.2 hij hi h2 rfl).1
    · rfl
    · rfl
  · simp

/-- `crowdJumpRate G c N n n'` vanishes whenever `n'` is not reachable from `n` by a single-person
move. -/
theorem crowdJumpRate_eq_zero_of_not_move (G : SimpleGraph V) (c : ℝ) (N : ℕ+)
    {n n' : CrowdConfig V N}
    (hnot : ∀ ⦃i j : V⦄ (hij : i ≠ j) (hi : 1 ≤ n.1 i), n' ≠ moveConfig n hij hi) :
    crowdJumpRate G c N n n' = 0 := by
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  split_ifs with h1 h2
  · exact (hnot h1.1 h1.2 h2).elim
  · rfl
  · rfl

/-- Self-jump rate `crowdJumpRate G c N n n` vanishes. -/
theorem crowdJumpRate_eq_zero_self (G : SimpleGraph V) (c : ℝ) (N : ℕ+)
    (n : CrowdConfig V N) : crowdJumpRate G c N n n = 0 :=
  crowdJumpRate_eq_zero_of_not_move G c N fun _ _ hij hi heq ↦
    (moveConfig_ne_self n hij hi heq.symm)

/-- Summation of `crowdJumpRate G c N n n' * g n'` over all target configurations `n'` reduces to a
double sum over origin-destination vertex pairs `(i, j)`. -/
theorem sum_crowdJumpRate_mul (G : SimpleGraph V) (c : ℝ) (N : ℕ+) (n : CrowdConfig V N)
    (g : CrowdConfig V N → ℝ) :
    ∑ n' : CrowdConfig V N, crowdJumpRate G c N n n' * g n' =
      ∑ i : V, ∑ j : V,
        if h : i ≠ j ∧ 1 ≤ n.1 i then
          (n.1 i : ℝ) * crowdDepRate c (n.1 i) * routingMatrix G i j * g (moveConfig n h.1 h.2)
        else 0 := by
  calc ∑ n' : CrowdConfig V N, crowdJumpRate G c N n n' * g n'
      = ∑ n' : CrowdConfig V N, ∑ i : V, ∑ j : V,
          (if h : i ≠ j ∧ 1 ≤ n.1 i then
            if n' = moveConfig n h.1 h.2 then
              (n.1 i : ℝ) * crowdDepRate c (n.1 i) * routingMatrix G i j * g n'
            else 0
          else 0) := by
          refine Finset.sum_congr rfl fun n' _ ↦ ?_
          dsimp only [crowdJumpRate]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          split_ifs <;> simp
    _ = ∑ i : V, ∑ j : V, ∑ n' : CrowdConfig V N,
          (if h : i ≠ j ∧ 1 ≤ n.1 i then
            if n' = moveConfig n h.1 h.2 then
              (n.1 i : ℝ) * crowdDepRate c (n.1 i) * routingMatrix G i j * g n'
            else 0
          else 0) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    _ = ∑ i : V, ∑ j : V,
          if h : i ≠ j ∧ 1 ≤ n.1 i then
            (n.1 i : ℝ) * crowdDepRate c (n.1 i) * routingMatrix G i j * g (moveConfig n h.1 h.2)
          else 0 := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          split_ifs with h
          · rw [Finset.sum_ite_eq' Finset.univ (moveConfig n h.1 h.2)]
            simp
          · simp

/-- Conservative continuous-time Markov chain generator matrix $Q^N$ for $X^N$. -/
noncomputable def crowdGenerator (G : SimpleGraph V) (c : ℝ) (N : ℕ+) :
    Matrix (CrowdConfig V N) (CrowdConfig V N) ℝ :=
  jumpRateMatrix (crowdJumpRate G c N)

/-- Unfolding identity for `crowdGenerator`. -/
theorem crowdGenerator_def (G : SimpleGraph V) (c : ℝ) (N : ℕ+) :
    crowdGenerator G c N = jumpRateMatrix (crowdJumpRate G c N) := by rfl

/-- Off-diagonal entries of `crowdGenerator G c N` agree with `crowdJumpRate G c N`. -/
theorem crowdGenerator_of_ne (G : SimpleGraph V) (c : ℝ) (N : ℕ+)
    {n n' : CrowdConfig V N} (hne : n ≠ n') :
    crowdGenerator G c N n n' = crowdJumpRate G c N n n' :=
  jumpRateMatrix_of_ne _ hne

/-- `crowdGenerator G c N` is a conservative Markov generator whenever `c ≤ 1`. -/
theorem isMarkovGenerator_crowdGenerator (G : SimpleGraph V) {c : ℝ} (hc : c ≤ 1) (N : ℕ+) :
    (crowdGenerator G c N).IsMarkovGenerator :=
  (Matrix.isMarkovGenerator_jumpRateMatrix_iff _).mpr (hasNonnegOffDiag_crowdJumpRate G hc N)

/-- Continuous-time Markov transition matrix semigroup $\exp(t Q^N)$ of $X^N$. -/
noncomputable def crowdSemigroup (G : SimpleGraph V) (c : ℝ) (N : ℕ+) (t : ℝ≥0) :
    Matrix (CrowdConfig V N) (CrowdConfig V N) ℝ :=
  NormedSpace.exp ((t : ℝ) • crowdGenerator G c N)

/-- Unfolding identity for `crowdSemigroup`. -/
theorem crowdSemigroup_def (G : SimpleGraph V) (c : ℝ) (N : ℕ+) (t : ℝ≥0) :
    crowdSemigroup G c N t = NormedSpace.exp ((t : ℝ) • crowdGenerator G c N) := by rfl

@[simp]
theorem crowdSemigroup_zero (G : SimpleGraph V) (c : ℝ) (N : ℕ+) :
    crowdSemigroup G c N 0 = 1 := by
  simp [crowdSemigroup]

/-- For every `t : ℝ≥0` and `c ≤ 1`, `crowdSemigroup G c N t` is row-stochastic. -/
theorem isStochasticMatrix_crowdSemigroup (G : SimpleGraph V) {c : ℝ} (hc : c ≤ 1) (N : ℕ+)
    (t : ℝ≥0) : IsStochasticMatrix (crowdSemigroup G c N t) :=
  Matrix.isStochasticMatrix_exp_smul (isMarkovGenerator_crowdGenerator G hc N) t.coe_nonneg

private lemma crowdStatWeight_move_balance [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected)
    {c : ℝ} (hc : c < 1) (N : ℕ+) (n : CrowdConfig V N) {i j : V} (hij : i ≠ j)
    (hi : 1 ≤ n.1 i) :
    crowdStatWeight G c N n * ((n.1 i : ℝ) * crowdDepRate c (n.1 i) * routingMatrix G i j) =
      crowdStatWeight G c N (moveConfig n hij hi) *
        (((moveConfig n hij hi).1 j : ℝ) * crowdDepRate c ((moveConfig n hij hi).1 j) *
          routingMatrix G j i) := by
  let n' : CrowdConfig V N := moveConfig n hij hi
  let rest : Finset V := (Finset.univ.erase i).erase j
  have hw_n : crowdStatWeight G c N n =
      crowdStatFactor G c i (n.1 i) * crowdStatFactor G c j (n.1 j) *
        ∏ k ∈ rest, crowdStatFactor G c k (n.1 k) := by
    rw [crowdStatWeight_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
      ← mul_assoc]
  have hw_n' : crowdStatWeight G c N n' =
      crowdStatFactor G c i (n.1 i - 1) * crowdStatFactor G c j (n.1 j + 1) *
        ∏ k ∈ rest, crowdStatFactor G c k (n.1 k) := by
    rw [crowdStatWeight_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
      ← mul_assoc]
    have hi_eq : n'.1 i = n.1 i - 1 := moveConfig_apply_left n hij hi
    have hj_eq : n'.1 j = n.1 j + 1 := moveConfig_apply_right n hij hi
    have hrest_eq : ∏ k ∈ rest, crowdStatFactor G c k (n'.1 k) =
        ∏ k ∈ rest, crowdStatFactor G c k (n.1 k) :=
      Finset.prod_congr rfl fun k hk ↦ by
        have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
        have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        rw [moveConfig_apply_of_ne n hij hi hki hkj]
    rw [hi_eq, hj_eq, hrest_eq]
  have hfi : crowdStatFactor G c i (n.1 i) * ((n.1 i : ℝ) * crowdDepRate c (n.1 i)) =
      crowdStatFactor G c i (n.1 i - 1) * routingStatDist G i := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n.1 i ≠ 0)
    rw [hm, Nat.succ_sub_one]
    simpa [Nat.cast_add, Nat.cast_one] using crowdStatFactor_succ_mul G hc i m
  have hfj : crowdStatFactor G c j (n.1 j + 1) * ((n.1 j + 1 : ℝ) * crowdDepRate c (n.1 j + 1)) =
      crowdStatFactor G c j (n.1 j) * routingStatDist G j :=
    crowdStatFactor_succ_mul G hc j (n.1 j)
  have hQ := routingStatDist_mul_routingMatrix_comm hG i j
  rw [hw_n, hw_n']
  change _ = (crowdStatFactor G c i (n.1 i - 1) * crowdStatFactor G c j (n.1 j + 1) *
      ∏ k ∈ rest, crowdStatFactor G c k (n.1 k)) *
      ((n'.1 j : ℝ) * crowdDepRate c (n'.1 j) * routingMatrix G j i)
  rw [moveConfig_apply_right n hij hi, Nat.cast_add, Nat.cast_one]
  calc
    (crowdStatFactor G c i (n.1 i) * crowdStatFactor G c j (n.1 j) *
        ∏ k ∈ rest, crowdStatFactor G c k (n.1 k)) *
        ((n.1 i : ℝ) * crowdDepRate c (n.1 i) * routingMatrix G i j)
      = (crowdStatFactor G c i (n.1 i) * ((n.1 i : ℝ) * crowdDepRate c (n.1 i))) *
          crowdStatFactor G c j (n.1 j) * routingMatrix G i j *
          ∏ k ∈ rest, crowdStatFactor G c k (n.1 k) := by ring
    _ = (crowdStatFactor G c i (n.1 i - 1) * routingStatDist G i) *
          crowdStatFactor G c j (n.1 j) * routingMatrix G i j *
          ∏ k ∈ rest, crowdStatFactor G c k (n.1 k) := by rw [hfi]
    _ = crowdStatFactor G c i (n.1 i - 1) * crowdStatFactor G c j (n.1 j) *
          (routingStatDist G i * routingMatrix G i j) *
          ∏ k ∈ rest, crowdStatFactor G c k (n.1 k) := by ring
    _ = crowdStatFactor G c i (n.1 i - 1) * crowdStatFactor G c j (n.1 j) *
          (routingStatDist G j * routingMatrix G j i) *
          ∏ k ∈ rest, crowdStatFactor G c k (n.1 k) := by rw [hQ]
    _ = crowdStatFactor G c i (n.1 i - 1) *
          (crowdStatFactor G c j (n.1 j) * routingStatDist G j) *
          routingMatrix G j i * ∏ k ∈ rest, crowdStatFactor G c k (n.1 k) := by ring
    _ = crowdStatFactor G c i (n.1 i - 1) *
          (crowdStatFactor G c j (n.1 j + 1) *
            ((n.1 j + 1 : ℝ) * crowdDepRate c (n.1 j + 1))) *
          routingMatrix G j i * ∏ k ∈ rest, crowdStatFactor G c k (n.1 k) := by rw [← hfj]
    _ = (crowdStatFactor G c i (n.1 i - 1) * crowdStatFactor G c j (n.1 j + 1) *
          ∏ k ∈ rest, crowdStatFactor G c k (n.1 k)) *
          ((n.1 j + 1 : ℝ) * crowdDepRate c (n.1 j + 1) * routingMatrix G j i) := by ring

/-- For every $N \in \mathbb{N}^+$ and $c < 1$ on a connected nontrivial graph, the jump rate
kernel `crowdJumpRate G c N` satisfies detailed balance under `crowdStatPMF hG hc N`. -/
theorem isJumpReversible_crowdStatPMF [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected)
    {c : ℝ} (hc : c < 1) (N : ℕ+) :
    IsJumpReversible (crowdStatPMF hG hc N).toMeasure (crowdJumpRate G c N) := by
  intro n n' _
  rw [crowdStatPMF_apply_real, crowdStatPMF_apply_real]
  by_cases hex : ∃ (i j : V) (hij : i ≠ j) (hi : 1 ≤ n.1 i), n' = moveConfig n hij hi
  · rcases hex with ⟨i, j, hij, hi, rfl⟩
    rw [crowdJumpRate_moveConfig G c N n hij hi]
    have hback : moveConfig (moveConfig n hij hi) hij.symm (by simp) = n :=
      moveConfig_symm_eq n hij hi
    have hrate : crowdJumpRate G c N (moveConfig n hij hi) n =
        ((moveConfig n hij hi).1 j : ℝ) * crowdDepRate c ((moveConfig n hij hi).1 j) *
          routingMatrix G j i := by
      rw [← crowdJumpRate_moveConfig G c N (moveConfig n hij hi) hij.symm (by simp), hback]
    rw [hrate]
    have hbal := crowdStatWeight_move_balance hG hc N n hij hi
    linear_combination crowdNormConst G c N * hbal
  · push Not at hex
    have h0L : crowdJumpRate G c N n n' = 0 := crowdJumpRate_eq_zero_of_not_move G c N hex
    have hex' : ∀ ⦃j i : V⦄ (hji : j ≠ i) (hj : 1 ≤ n'.1 j), n ≠ moveConfig n' hji hj := by
      intro j i hji hj heq
      have hi1 : 1 ≤ n.1 i := by
        have := congrArg (fun m : CrowdConfig V N ↦ m.1 i) heq
        rw [this, moveConfig_apply_right]
        omega
      have hsym : moveConfig n hji.symm hi1 = n' := by
        ext k
        by_cases hki : k = i
        · subst hki
          rw [moveConfig_apply_left]
          have := congrArg (fun m : CrowdConfig V N ↦ m.1 k) heq
          rw [this, moveConfig_apply_right]
          omega
        · by_cases hkj : k = j
          · subst hkj
            rw [moveConfig_apply_right]
            have := congrArg (fun m : CrowdConfig V N ↦ m.1 k) heq
            rw [this, moveConfig_apply_left]
            omega
          · rw [moveConfig_apply_of_ne _ _ _ hki hkj]
            have := congrArg (fun m : CrowdConfig V N ↦ m.1 k) heq
            rw [this, moveConfig_apply_of_ne _ _ _ hkj hki]
      exact hex i j hji.symm hi1 hsym.symm
    have h0R : crowdJumpRate G c N n' n = 0 := crowdJumpRate_eq_zero_of_not_move G c N hex'
    rw [h0L, h0R, mul_zero, mul_zero]

/-- For every $t \ge 0$ and $c < 1$ on a connected nontrivial graph, the transition semigroup
`crowdSemigroup G c N t` satisfies detailed balance under `crowdStatPMF hG hc N`. -/
theorem crowdStatPMF_mul_crowdSemigroup_comm [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) {c : ℝ} (hc : c < 1) (N : ℕ+) (t : ℝ≥0)
    (n₁ n₂ : CrowdConfig V N) :
    (crowdStatPMF hG hc N).toMeasure.real {n₁} * crowdSemigroup G c N t n₁ n₂ =
      (crowdStatPMF hG hc N).toMeasure.real {n₂} * crowdSemigroup G c N t n₂ n₁ := by
  let μ := (crowdStatPMF hG hc N).toMeasure
  have hrev := isJumpReversible_crowdStatPMF hG hc N
  let f : CrowdConfig V N → ℝ := fun n ↦ if n = n₁ then 1 else 0
  let g : CrowdConfig V N → ℝ := fun n ↦ if n = n₂ then 1 else 0
  have hcomm := hrev.integral_mul_jumpSemigroup_comm (t : ℝ) f g
  have heval_sem (x y : CrowdConfig V N) :
      jumpSemigroup (crowdJumpRate G c N) (t : ℝ) (fun n ↦ if n = y then (1 : ℝ) else 0) x =
        crowdSemigroup G c N t x y := by
    rw [← Matrix.exp_smul_jumpRateMatrix_mulVec]
    change (crowdSemigroup G c N t *ᵥ (fun n ↦ if n = y then (1 : ℝ) else 0)) x = _
    simp [Matrix.mulVec, dotProduct]
  have hint_l : ∫ x, f x * jumpSemigroup (crowdJumpRate G c N) (t : ℝ) g x ∂μ =
      μ.real {n₁} * crowdSemigroup G c N t n₁ n₂ := by
    rw [integral_fintype (.of_finite)]
    rw [Finset.sum_eq_single n₁]
    · simp only [f, ↓reduceIte, smul_eq_mul, one_mul, measureReal_def]
      exact congrArg (_ * ·) (heval_sem n₁ n₂)
    · intro x _ hx
      simp [f, hx]
    · simp
  have hint_r : ∫ x, jumpSemigroup (crowdJumpRate G c N) (t : ℝ) f x * g x ∂μ =
      μ.real {n₂} * crowdSemigroup G c N t n₂ n₁ := by
    rw [integral_fintype (.of_finite)]
    rw [Finset.sum_eq_single n₂]
    · simp only [g, ↓reduceIte, smul_eq_mul, mul_one, measureReal_def]
      rw [heval_sem n₂ n₁, mul_comm]
    · intro x _ hx
      simp [g, hx]
    · simp
  rw [hint_l, hint_r] at hcomm
  exact hcomm

/-- Continuous-time Markov transition kernel on `CrowdConfig V N` given by $\exp(t Q^N)$. -/
noncomputable def crowdConfigKernel (G : SimpleGraph V) {c : ℝ} (hc : c ≤ 1) (N : ℕ+)
    (t : ℝ≥0) : Kernel (CrowdConfig V N) (CrowdConfig V N) :=
  Matrix.rowStochastic.toKernel
    ⟨Matrix.of fun i j ↦ ⟨crowdSemigroup G c N t i j,
      (isStochasticMatrix_crowdSemigroup G hc N t).nonneg i j⟩,
      by
        rw [Matrix.mem_rowStochastic_iff_sum]
        refine ⟨fun _ _ ↦ zero_le, fun i ↦ ?_⟩
        ext
        push_cast
        exact (isStochasticMatrix_crowdSemigroup G hc N t).row_sum i⟩

/-- `crowdConfigKernel G hc N t` is a Markov kernel. -/
instance instIsMarkovKernelCrowdConfigKernel (G : SimpleGraph V) {c : ℝ} (hc : c ≤ 1) (N : ℕ+)
    (t : ℝ≥0) : IsMarkovKernel (crowdConfigKernel G hc N t) :=
  inferInstanceAs (IsMarkovKernel (Matrix.rowStochastic.toKernel _))

/-- Singleton transition probability of `crowdConfigKernel` equals
`ENNReal.ofReal (crowdSemigroup G c N t n₁ n₂)`. -/
theorem crowdConfigKernel_apply_singleton (G : SimpleGraph V) {c : ℝ} (hc : c ≤ 1) (N : ℕ+)
    (t : ℝ≥0) (n₁ n₂ : CrowdConfig V N) :
    crowdConfigKernel G hc N t n₁ {n₂} =
      ENNReal.ofReal (crowdSemigroup G c N t n₁ n₂) := by
  dsimp only [crowdConfigKernel]
  rw [Matrix.rowStochastic.toKernel_apply_singleton]
  have hnn : 0 ≤ crowdSemigroup G c N t n₁ n₂ :=
    (isStochasticMatrix_crowdSemigroup G hc N t).nonneg n₁ n₂
  exact (ENNReal.ofReal_eq_coe_nnreal hnn).symm

/-- Rescaled stationary probability measure $\Pi^N$ on `Simplex V` obtained by pushing forward
`crowdStatPMF hG hc N` along `scaleConfig V N`. -/
noncomputable def crowdSimplexMeasure [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) {c : ℝ} (hc : c < 1) (N : ℕ+) : ProbabilityMeasure (Simplex V) :=
  ⟨(crowdStatPMF hG hc N).toMeasure.map (scaleConfig V N),
    ⟨by
      rw [Measure.map_apply (measurable_of_finite _) MeasurableSet.univ, Set.preimage_univ]
      exact measure_univ⟩⟩

/-- Underlying Borel measure of `crowdSimplexMeasure`. -/
theorem crowdSimplexMeasure_toMeasure [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected)
    {c : ℝ} (hc : c < 1) (N : ℕ+) :
    (crowdSimplexMeasure hG hc N : Measure (Simplex V)) =
      (crowdStatPMF hG hc N).toMeasure.map (scaleConfig V N) := by rfl

/-- Continuous Feller Markov transition kernel family $\kappa^N_t$ on `Simplex V` extending the
pushforward of `crowdConfigKernel` from $\Delta_V^N = \mathrm{range}(\mathrm{scaleConfig}_N)$. -/
noncomputable def crowdSimplexKernel (G : SimpleGraph V) {c : ℝ} (hc : c ≤ 1) (N : ℕ+)
    (t : ℝ≥0) : Kernel (Simplex V) (Simplex V) :=
  fellerKernelExtension (Finset.univ.image (scaleConfig V N)) fun y ↦
    ((crowdConfigKernel G hc N t) (Classical.choose (Finset.mem_image.mp y.2))).map
      (scaleConfig V N)

/-- `crowdSimplexKernel G hc N t` is a Markov kernel on `Simplex V`. -/
instance instIsMarkovKernelCrowdSimplexKernel (G : SimpleGraph V) {c : ℝ} (hc : c ≤ 1) (N : ℕ+)
    (t : ℝ≥0) : IsMarkovKernel (crowdSimplexKernel G hc N t) := by
  let μ : (Finset.univ.image (scaleConfig V N)) → Measure (Simplex V) := fun y ↦
    ((crowdConfigKernel G hc N t) (Classical.choose (Finset.mem_image.mp y.2))).map
      (scaleConfig V N)
  have : ∀ y, IsProbabilityMeasure (μ y) := fun y ↦
    ⟨by
      rw [Measure.map_apply (measurable_of_finite _) MeasurableSet.univ, Set.preimage_univ]
      exact measure_univ⟩
  exact isMarkovKernel_fellerKernelExtension _ μ

/-- `crowdSimplexKernel G hc N t` satisfies `ProbabilityTheory.IsFellerKernel` on `Simplex V` for
every `t : ℝ≥0`. -/
theorem isFellerKernel_crowdSimplexKernel (G : SimpleGraph V) {c : ℝ} (hc : c ≤ 1) (N : ℕ+)
    (t : ℝ≥0) : IsFellerKernel (crowdSimplexKernel G hc N t) := by
  let μ : (Finset.univ.image (scaleConfig V N)) → Measure (Simplex V) := fun y ↦
    ((crowdConfigKernel G hc N t) (Classical.choose (Finset.mem_image.mp y.2))).map
      (scaleConfig V N)
  have : ∀ y, IsProbabilityMeasure (μ y) := fun y ↦
    ⟨by
      rw [Measure.map_apply (measurable_of_finite _) MeasurableSet.univ, Set.preimage_univ]
      exact measure_univ⟩
  exact isFellerKernel_fellerKernelExtension _ μ

/-- On feasible grid points `scaleConfig V N n`, `crowdSimplexKernel` reproduces the pushforward of
`crowdConfigKernel G hc N t n`. -/
theorem crowdSimplexKernel_apply_scaleConfig (G : SimpleGraph V) {c : ℝ} (hc : c ≤ 1) (N : ℕ+)
    (t : ℝ≥0) (n : CrowdConfig V N) :
    crowdSimplexKernel G hc N t (scaleConfig V N n) =
      (crowdConfigKernel G hc N t n).map (scaleConfig V N) := by
  have hmem : scaleConfig V N n ∈ Finset.univ.image (scaleConfig V N) :=
    Finset.mem_image_of_mem _ (Finset.mem_univ n)
  dsimp only [crowdSimplexKernel]
  rw [fellerKernelExtension_apply_of_mem _ _ hmem]
  have hch : Classical.choose (Finset.mem_image.mp hmem) = n :=
    scaleConfig_injective V N (Classical.choose_spec (Finset.mem_image.mp hmem)).2
  rw [hch]

/-- For every $N \in \mathbb{N}^+$ and $c < 1$ on a connected nontrivial graph, the rescaled Feller
kernel family `crowdSimplexKernel G hc.le N` is reversible under `crowdSimplexMeasure hG hc N`
carried by `crowdSupport V N`. -/
theorem isReversibleMeasure_crowdSimplexMeasure [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) {c : ℝ} (hc : c < 1) (N : ℕ+) :
    IsReversibleMeasure (crowdSupport V N) (crowdSimplexKernel G hc.le N)
      (crowdSimplexMeasure hG hc N) := by
  have hscale_meas : Measurable (scaleConfig V N) := measurable_of_finite _
  have hsupp_meas : MeasurableSet (crowdSupport V N) :=
    (Set.finite_range (scaleConfig V N)).measurableSet
  refine isReversibleMeasure_of_measure_eq_one hsupp_meas ?_ fun t h ↦ ?_
  · change ((crowdStatPMF hG hc N).toMeasure.map (scaleConfig V N)) (crowdSupport V N) = 1
    rw [Measure.map_apply hscale_meas hsupp_meas]
    simp [crowdSupport_def]
  · have hint_map (f : Simplex V → ℝ) (hf : StronglyMeasurable f) :
        ∫ y, f y ∂(crowdSimplexMeasure hG hc N : Measure (Simplex V)) =
          ∑ n : CrowdConfig V N,
            (crowdStatPMF hG hc N).toMeasure.real {n} * f (scaleConfig V N n) := by
      rw [crowdSimplexMeasure_toMeasure,
        integral_map hscale_meas.aemeasurable hf.aestronglyMeasurable,
        integral_fintype (.of_finite)]
      simp_rw [smul_eq_mul]
    have hint_k (n : CrowdConfig V N) (g : Simplex V → ℝ) (hg : Continuous g) :
        ∫ z, g z ∂(crowdSimplexKernel G hc.le N t (scaleConfig V N n)) =
          ∑ n' : CrowdConfig V N,
            crowdSemigroup G c N t n n' * g (scaleConfig V N n') := by
      rw [crowdSimplexKernel_apply_scaleConfig, integral_map hscale_meas.aemeasurable
        hg.stronglyMeasurable.aestronglyMeasurable, integral_fintype (.of_finite)]
      refine Finset.sum_congr rfl fun n' _ ↦ ?_
      have hnn : 0 ≤ crowdSemigroup G c N t n n' :=
        (isStochasticMatrix_crowdSemigroup G hc.le N t).nonneg n n'
      rw [smul_eq_mul, measureReal_def, crowdConfigKernel_apply_singleton G hc.le N t n n',
        ENNReal.toReal_ofReal hnn]
    have hint_outer1 : StronglyMeasurable (fun y : Simplex V ↦
        ∫ z, h (y, z) ∂(crowdSimplexKernel G hc.le N t y)) :=
      MeasureTheory.StronglyMeasurable.integral_kernel_prod_right'
        (h.continuous.stronglyMeasurable :
          StronglyMeasurable (fun p : Simplex V × Simplex V ↦ h p))
    have hint_outer2 : StronglyMeasurable (fun y : Simplex V ↦
        ∫ z, h (z, y) ∂(crowdSimplexKernel G hc.le N t y)) :=
      MeasureTheory.StronglyMeasurable.integral_kernel_prod_left'
        (h.continuous.stronglyMeasurable :
          StronglyMeasurable (fun p : Simplex V × Simplex V ↦ h p))
    rw [hint_map _ hint_outer1, hint_map _ hint_outer2]
    have hsum1 :
        ∑ n : CrowdConfig V N,
          (crowdStatPMF hG hc N).toMeasure.real {n} *
            ∫ z, h (scaleConfig V N n, z)
              ∂(crowdSimplexKernel G hc.le N t (scaleConfig V N n)) =
        ∑ n : CrowdConfig V N, (crowdStatPMF hG hc N).toMeasure.real {n} *
          ∑ n' : CrowdConfig V N,
            crowdSemigroup G c N t n n' * h (scaleConfig V N n, scaleConfig V N n') :=
      Finset.sum_congr rfl fun n _ ↦ congrArg _ (hint_k n (fun z ↦ h (scaleConfig V N n, z))
        (h.continuous.comp (continuous_const.prodMk continuous_id)))
    have hsum2 :
        ∑ n : CrowdConfig V N,
          (crowdStatPMF hG hc N).toMeasure.real {n} *
            ∫ z, h (z, scaleConfig V N n)
              ∂(crowdSimplexKernel G hc.le N t (scaleConfig V N n)) =
        ∑ n : CrowdConfig V N, (crowdStatPMF hG hc N).toMeasure.real {n} *
          ∑ n' : CrowdConfig V N,
            crowdSemigroup G c N t n n' * h (scaleConfig V N n', scaleConfig V N n) :=
      Finset.sum_congr rfl fun n _ ↦ congrArg _ (hint_k n (fun z ↦ h (z, scaleConfig V N n))
        (h.continuous.comp (continuous_id.prodMk continuous_const)))
    rw [hsum1, hsum2]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n₁ _ ↦ Finset.sum_congr rfl fun n₂ _ ↦ ?_
    rw [← mul_assoc, ← mul_assoc, crowdStatPMF_mul_crowdSemigroup_comm hG hc N t n₁ n₂]

end ProductFormAndReversibility

end Papers.arxiv_1009_5021
