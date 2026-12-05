module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
W. Ross Morrow and Steven J. Skerlos, "Fixed-Point Approaches to Computing Bertrand-Nash
Equilibrium Prices Under Mixed-Logit Demand: A Technical Framework for Analysis and Efficient
Computational Methods", arXiv:1012.5836 (v1), https://arxiv.org/abs/1012.5836. Original paper
copyright (c) 2010 the authors, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties
(see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.Analysis.Matrix.Perturbation
public import Papers.arxiv_1012_5836.ConcreteModels
public import Papers.arxiv_1012_5836.Model

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Counterexamples to Discrepant Compiled Statements in arXiv:1012.5836v1

Formal counterexamples on genuine `MixedLogitModel` instances and `C^2` utility functions
demonstrating six mathematical discrepancies in the compiled source of Morrow and Skerlos
(arXiv:1012.5836v1). The remaining two asymptotic counterexamples live in
`Papers/arxiv_1012_5836/AsymptoticCounterexamples.lean` (`weakLPNonOutwardModel`) and
`Papers/arxiv_1012_5836/LVACounterexample.lean` (`lvaNonVanishingModel`).

## Main declarations
- `Papers.arxiv_1012_5836.paretoNonVanishingModel` and theorems: bounded-profits tail does not
  force profits to vanish as prices diverge to `∞`.
- `Papers.arxiv_1012_5836.cubicInflectionModel` and theorems: strict monotonicity and `C^1`
  regularity alone allow `λ_j(p) = 0` at an inflection point.
- `Papers.arxiv_1012_5836.etaCondCounterexample` and theorems: reversed condition-number
  inequality in Lemma `EtaCondition`.
- `Papers.arxiv_1012_5836.logBarrierLogitModel` and theorems: `HasBoundedOmegaProducts` does not
  imply a uniform upper bound `< 1` on `‖Ω~(p)‖_∞` near `p = 0`.
- `Papers.arxiv_1012_5836.oscillatingUtil` and theorems: `C^2` utility with `w' < 0` and `w' → -∞`
  need not admit a limit for `w'' / (w')^2` below `1`.
- `Papers.arxiv_1012_5836.zeroCostNonExistenceModel` and theorems: zero marginal costs `c = 0`
  allow non-existence of a simultaneously stationary price vector under the hypotheses of the
  alternative existence corollary.

## Source correspondence
- `framework.tex` (lines 350–414, 617–623, 756–775, 982–1002,
  1105–1118).
- `extendednummethods.tex` (lines 526–530).
- `othermethods.tex` (lines 368–401).

## Formalization Notes
All six items document discrepancies in the compiled statements of `arXiv:1012.5836v1` under the
paper's own standing hypotheses; see also `Papers/arxiv_1012_5836/AsymptoticCounterexamples.lean`
(`weakLPNonOutwardModel`) and `Papers/arxiv_1012_5836/LVACounterexample.lean`
(`lvaNonVanishingModel`).
-/

@[expose] public section

namespace Papers.arxiv_1012_5836

open Filter MeasureTheory Set
open scoped ENNReal Topology Matrix Matrix.Norms.L2Operator

section Helpers

private noncomputable def natWeightMeasure (wgt : ℕ → ℝ) : MeasureTheory.Measure ℕ :=
  MeasureTheory.Measure.sum (fun n ↦ ENNReal.ofReal (wgt n) • MeasureTheory.Measure.dirac n)

private lemma natWeightMeasure_apply (wgt : ℕ → ℝ) (s : Set ℕ) :
    natWeightMeasure wgt s = ∑' n : ℕ, s.indicator (fun m ↦ ENNReal.ofReal (wgt m)) n := by
  classical
  rw [natWeightMeasure, MeasureTheory.Measure.sum_apply _ MeasurableSet.of_discrete]
  refine tsum_congr fun n ↦ ?_
  rw [smul_apply, smul_eq_mul, MeasureTheory.Measure.dirac_apply' _ MeasurableSet.of_discrete,
    Set.indicator_apply, Set.indicator_apply]; split_ifs <;> simp

private lemma natWeightMeasure_toReal_apply {wgt : ℕ → ℝ} (hw : ∀ n, 0 ≤ wgt n)
    (hsum : Summable wgt) (s : Set ℕ) :
    (natWeightMeasure wgt s).toReal = ∑' n : ℕ, s.indicator wgt n := by
  classical
  have hs : Summable (s.indicator wgt) := hsum.of_nonneg_of_le
    (fun n ↦ Set.indicator_nonneg (fun _ _ ↦ hw _) _)
    (fun n ↦ by rw [Set.indicator_apply]; split_ifs <;> linarith [hw n])
  rw [natWeightMeasure_apply, show (∑' n : ℕ, s.indicator (fun m ↦ ENNReal.ofReal (wgt m)) n) =
      ENNReal.ofReal (∑' n : ℕ, s.indicator wgt n) from by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun n ↦ Set.indicator_nonneg (fun _ _ ↦ hw _) _) hs]
    exact tsum_congr fun n ↦ by simp only [Set.indicator_apply]; split_ifs <;> simp,
    ENNReal.toReal_ofReal (tsum_nonneg fun n ↦ Set.indicator_nonneg (fun _ _ ↦ hw _) _)]

/-- Geometric tail sum `∑' n, (1 / 2) ^ (n + 1) = 1`. -/
lemma hasSum_half_pow_succ : HasSum (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ (n + 1)) 1 := by
  have h := (hasSum_geometric_of_lt_one (by norm_num) (by norm_num : (2 : ℝ)⁻¹ < 1)).mul_left
    (2 : ℝ)⁻¹
  convert h using 1 <;> [ext n; skip] <;> [rw [pow_succ']; norm_num]

/-- A countable sum of Dirac measures on `ℕ` with nonnegative weights summing to `1` is a
probability measure. -/
lemma isProbabilityMeasure_sum_dirac_ofReal {wgt : ℕ → ℝ} (hw : ∀ n, 0 ≤ wgt n)
    (hsum : HasSum wgt 1) :
    MeasureTheory.IsProbabilityMeasure (MeasureTheory.Measure.sum
      (fun n : ℕ ↦ ENNReal.ofReal (wgt n) • MeasureTheory.Measure.dirac n)) := by
  refine ⟨?_⟩; change natWeightMeasure wgt Set.univ = 1; rw [natWeightMeasure_apply]
  have hof : (∑' n : ℕ, (Set.univ : Set ℕ).indicator (fun m ↦ ENNReal.ofReal (wgt m)) n) =
      ENNReal.ofReal (∑' n : ℕ, wgt n) := by
    rw [ENNReal.ofReal_tsum_of_nonneg hw hsum.summable]; exact tsum_congr fun _ ↦ by simp
  rw [hof, hsum.tsum_eq, ENNReal.ofReal_one]

private lemma integral_natWeightMeasure {wgt : ℕ → ℝ} (hw : ∀ n, 0 ≤ wgt n) (f : ℕ → ℝ) :
    ∫ n, f n ∂(natWeightMeasure wgt) = ∑' n : ℕ, wgt n * f n := by
  rw [natWeightMeasure, MeasureTheory.integral_sum_dirac (fun _ ↦ ENNReal.ofReal_ne_top)]
  exact tsum_congr fun n ↦ by rw [ENNReal.toReal_ofReal (hw n), smul_eq_mul]

private lemma essSup_natWeightMeasure_eq {wgt : ℕ → ℝ} (hw : ∀ n, 0 < wgt n)
    {ς : ℕ → ℝ≥0∞} {a : ℝ≥0∞} (hle : ∀ n, ς n ≤ a)
    (hgt : ∀ b : ℝ≥0∞, b < a → ∃ n : ℕ, b < ς n) :
    essSup ς (natWeightMeasure wgt) = a := by
  classical
  refine le_antisymm (essSup_le_of_ae_le _ (Filter.Eventually.of_forall hle)) ?_
  by_contra hlt; obtain ⟨n, hn⟩ := hgt _ (not_le.mp hlt)
  have hpos : 0 < natWeightMeasure wgt {n} := by
    rw [natWeightMeasure_apply]; simp only [Set.indicator_apply, Set.mem_singleton_iff, tsum_ite_eq]
    exact ENNReal.ofReal_pos.mpr (hw n)
  exact hpos.ne' (le_bot_iff.mp ((MeasureTheory.measure_mono fun m hm ↦ by
    rw [Set.mem_singleton_iff.mp hm]; exact hn).trans_eq
    (meas_essSup_lt (f := ς) (μ := natWeightMeasure wgt))))

private lemma tsum_geom_from {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (c : ℝ) (n₀ : ℕ) :
    ∑' n : ℕ, (Set.Ici n₀).indicator (fun k ↦ c * r ^ (k + 1)) n =
      c * r ^ n₀ * (r * (1 - r)⁻¹) := by
  classical
  have h0 := ((hasSum_geometric_of_lt_one hr0 hr1).mul_left r).mul_left (c * r ^ n₀)
  have hiff := Function.Injective.hasSum_iff (a := c * r ^ n₀ * (r * (1 - r)⁻¹))
    (fun _ _ h ↦ Nat.add_left_cancel h)
    (f := (Set.Ici n₀).indicator (fun k ↦ c * r ^ (k + 1))) fun n hn ↦ by
      simp only [Set.mem_range, not_exists, Set.indicator_apply, Set.mem_Ici] at hn ⊢
      split_ifs with hle <;> [exact absurd (Nat.add_sub_of_le hle) (hn (n - n₀)); rfl]
  refine (hiff.mp (h0.congr_fun fun k ↦ ?_)).tsum_eq
  simp only [Function.comp_apply, Set.indicator_of_mem (Set.mem_Ici.mpr (Nat.le_add_right n₀ k)),
    pow_add, pow_one]; ring

private lemma discrete_isMixedLogitUtility_aux {J F : ℕ} {m : MixedLogitModel ℕ J F}
    (hw : ∀ j (n : ℕ), ContDiffOn ℝ 1 (m.w j n) {p | 0 < p ∧ ENNReal.ofReal p < m.ς n} ∧
      StrictAntiOn (m.w j n) {p | 0 < p ∧ ENNReal.ofReal p < m.ς n} ∧
      (m.ς n = ⊤ → Filter.Tendsto (m.w j n) Filter.atTop Filter.atBot) ∧
      (m.ς n ≠ ⊤ → Filter.Tendsto (m.w j n) (𝓝[<] (m.ς n).toReal) Filter.atBot)) :
    m.IsMixedLogitUtility :=
  (MixedLogitModel.isMixedLogitUtility_def m).mpr ⟨fun _ ↦ MeasurableSet.of_discrete, fun j ↦
    ⟨fun _ ↦ (measurable_of_countable _).aestronglyMeasurable, Filter.Eventually.of_forall (hw j)⟩⟩

private lemma simpleLogitModel_w_fn {J F : ℕ} (firm : Fin J → Fin F) (cost : Fin J → ℝ)
    (hcost : ∀ j, 0 ≤ cost j) (w : Fin J → ℝ → ℝ) (v : Fin J → ℝ) (ϑ : ℝ)
    (ς : ℝ≥0∞) (hς : 0 < ς) (j : Fin J) (θ : Unit) :
    (simpleLogitModel firm cost hcost w v ϑ ς hς).w j θ = w j := rfl

private lemma simpleLogit_isMixedLogitUtility_top {J F : ℕ} {firm : Fin J → Fin F}
    {cost : Fin J → ℝ} {hcost : ∀ j, 0 ≤ cost j} {w : Fin J → ℝ → ℝ} {v : Fin J → ℝ} {ϑ : ℝ}
    (hw : ∀ j, ContDiffOn ℝ 1 (w j) {p : ℝ | 0 < p} ∧ StrictAntiOn (w j) {p : ℝ | 0 < p} ∧
      Filter.Tendsto (w j) Filter.atTop Filter.atBot) :
    (simpleLogitModel firm cost hcost w v ϑ ⊤ bot_lt_top).IsMixedLogitUtility := by
  rw [MixedLogitModel.isMixedLogitUtility_def]; refine ⟨fun r ↦ ?_, fun j ↦
    ⟨fun _ ↦ (measurable_of_finite _).aestronglyMeasurable, Filter.Eventually.of_forall fun _ ↦ ?_⟩⟩
  · rw [show (simpleLogitModel firm cost hcost w v ϑ ⊤ bot_lt_top).activeSet r = Set.univ from by
      ext _; simp [ENNReal.ofReal_lt_top]]; exact MeasurableSet.univ
  · rw [simpleLogitModel_ς, show {p : ℝ | 0 < p ∧ ENNReal.ofReal p < ⊤} = {p : ℝ | 0 < p} from by
      ext p; simp [ENNReal.ofReal_lt_top]]
    exact ⟨(hw j).1, (hw j).2.1, fun _ ↦ (hw j).2.2, fun hne ↦ absurd rfl hne⟩

private lemma simpleLogit_hasVanishingProfitsTail_top {J F : ℕ} {firm : Fin J → Fin F}
    {cost : Fin J → ℝ} {hcost : ∀ j, 0 ≤ cost j} {w : Fin J → ℝ → ℝ} {v : Fin J → ℝ} {ϑ : ℝ}
    {p₀ : ℝ} (hp₀ : 0 ≤ p₀)
    (hbound : ∀ j p, p₀ ≤ p → 0 < p → w j p + v j ≤ -2 * Real.log p + ϑ) :
    (simpleLogitModel firm cost hcost w v ϑ ⊤ bot_lt_top).HasVanishingProfitsTail := by
  rw [MixedLogitModel.hasVanishingProfitsTail_def]; intro j
  refine ⟨fun _ ↦ 2, fun _ ↦ p₀, measurable_const, fun _ ↦ one_lt_two, fun _ ↦ hp₀,
    fun _ ↦ ?_, fun hne ↦ absurd (simpleLogitModel_ςStar _ _ _ _ _ _ _ _) hne,
    Filter.Eventually.of_forall fun _ p hp0 hp _ ↦ ?_⟩
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop p₀] with p hp
    rw [show {θ : Unit | p < p₀} = ∅ from by ext _; simp [hp.not_gt],
      MeasureTheory.measure_empty, ENNReal.toReal_zero, mul_zero]
  · simp only [simpleLogitModel_w, simpleLogitModel_v, simpleLogitModel_ϑ]
    simpa [neg_mul] using hbound j p hp0 hp

private lemma fin2_eq (j : Fin 2) : j = 0 ∨ j = 1 := by fin_cases j <;> [left; right] <;> rfl

private lemma twoByTwo_diag_l2CondNumber {d : Fin 2 → ℝ} (hd : ∀ i, d i ≠ 0) :
    (Matrix.diagonal d).l2CondNumber = ‖d‖ * ‖fun i ↦ (d i)⁻¹‖ := by
  rw [Matrix.l2CondNumber_def, Matrix.l2_opNorm_diagonal]
  have hinv : (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun i ↦ (d i)⁻¹) := by
    refine Matrix.inv_eq_left_inv ?_; rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one (n := Fin 2) (α := ℝ) using 2; ext i; exact inv_mul_cancel₀ (hd i)
  rw [hinv, Matrix.l2_opNorm_diagonal]

private lemma norm_fin2_eq (a b : ℝ) : ‖(![a, b] : Fin 2 → ℝ)‖ = max |a| |b| := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (le_max_of_le_left (abs_nonneg _))).mpr fun i ↦ ?_)
    (max_le (by simpa using norm_le_pi_norm (![a, b] : Fin 2 → ℝ) 0)
      (by simpa using norm_le_pi_norm (![a, b] : Fin 2 → ℝ) 1))
  rcases fin2_eq i with rfl | rfl <;> [exact le_max_left _ _; exact le_max_right _ _]

private lemma div_one_add_le_one {x : ℝ} (hx : 0 ≤ x) : x / (1 + x) ≤ 1 :=
  (div_le_one (by linarith)).mpr (by linarith)

end Helpers

/-! ## Counterexample 1: Non-vanishing profits under `HasBoundedProfitsAssump` -/

section Counterexample1

private lemma paretoWeight_pos (n : ℕ) : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (n + 1) := by positivity

/-- Mixed-logit model with Pareto-like reservation prices `ς(n) = 2^{n+1}` and dyadic weights
`μ({n}) = 2^{-(n+1)}`, satisfying `HasBoundedProfitsAssump` while `profit 0 (2^k) ≥ 1 / 10`. -/
noncomputable def paretoNonVanishingModel : MixedLogitModel ℕ 1 1 where
  μ := MeasureTheory.Measure.sum
    (fun n : ℕ ↦ ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (n + 1)) • MeasureTheory.Measure.dirac n)
  isProbabilityMeasure := isProbabilityMeasure_sum_dirac_ofReal
    (fun _ ↦ by positivity) hasSum_half_pow_succ
  firm := fun _ ↦ 0
  cost := fun _ ↦ 0
  cost_nonneg := fun _ ↦ le_rfl
  w := fun _ n p ↦ 2 * Real.log (1 - p / (2 : ℝ) ^ (n + 1))
  v := fun _ _ ↦ 0
  ϑ := fun _ ↦ 0
  ς := fun n ↦ ENNReal.ofReal ((2 : ℝ) ^ (n + 1))
  ς_pos := Filter.Eventually.of_forall fun n ↦ ENNReal.ofReal_pos.mpr (by positivity)

private lemma pareto_μ :
    paretoNonVanishingModel.μ = natWeightMeasure (fun n ↦ (2 : ℝ)⁻¹ ^ (n + 1)) := rfl
private lemma pareto_w_fn (j : Fin 1) (n : ℕ) :
    paretoNonVanishingModel.w j n = fun p ↦ 2 * Real.log (1 - p / (2 : ℝ) ^ (n + 1)) := rfl
private lemma pareto_ς (n : ℕ) :
    paretoNonVanishingModel.ς n = ENNReal.ofReal ((2 : ℝ) ^ (n + 1)) := rfl

/-- The essential supremum reservation price of `paretoNonVanishingModel` is `⊤`. -/
lemma paretoNonVanishingModel_ςStar : paretoNonVanishingModel.ςStar = ⊤ := by
  rw [MixedLogitModel.ςStar_def, pareto_μ]
  refine essSup_natWeightMeasure_eq paretoWeight_pos (fun _ ↦ le_top) fun a ha ↦ ?_
  obtain ⟨N, hN⟩ := exists_nat_gt a.toReal; refine ⟨N, ?_⟩
  rw [pareto_ς, ← ENNReal.ofReal_toReal ha.ne, ENNReal.ofReal_lt_ofReal_iff (by positivity)]
  have : (N : ℝ) < (2 : ℝ) ^ N := by exact_mod_cast Nat.lt_two_pow_self
  rw [pow_succ]; linarith [show (0 : ℝ) < (2 : ℝ) ^ N by positivity]

private lemma pareto_hasDerivAt (n : ℕ) {p : ℝ} (hp : p < (2 : ℝ) ^ (n + 1)) :
    HasDerivAt (fun x ↦ 2 * Real.log (1 - x / (2 : ℝ) ^ (n + 1)))
      (-2 / ((2 : ℝ) ^ (n + 1) - p)) p := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (n + 1) := by positivity
  have hlin : HasDerivAt (fun x ↦ 1 - x / (2 : ℝ) ^ (n + 1)) (-((2 : ℝ) ^ (n + 1))⁻¹) p := by
    convert (hasDerivAt_const p (1 : ℝ)).sub ((hasDerivAt_id p).div_const ((2 : ℝ) ^ (n + 1)))
      using 1 <;> [ext x; skip] <;> simp
  convert (hlin.log (sub_pos.mpr ((div_lt_one h2pos).mpr hp)).ne').const_mul 2 using 1
  field_simp [h2pos.ne', (sub_pos.mpr hp).ne']

/-- `paretoNonVanishingModel` satisfies `IsMixedLogitUtility`. -/
lemma paretoNonVanishingModel_isMixedLogitUtility :
    paretoNonVanishingModel.IsMixedLogitUtility := by
  refine discrete_isMixedLogitUtility_aux fun j n ↦ ?_; obtain rfl : j = 0 := Subsingleton.elim j 0
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (n + 1) := by positivity
  have hiff : ∀ p : ℝ, (0 < p ∧ ENNReal.ofReal p < paretoNonVanishingModel.ς n) ↔
      0 < p ∧ p < (2 : ℝ) ^ (n + 1) := fun p ↦ by rw [pareto_ς, ENNReal.ofReal_lt_ofReal_iff h2pos]
  refine ⟨ContDiffOn.const_smul (2 : ℝ) (ContDiffOn.log
    ((contDiff_const.sub (contDiff_id.div_const _)).contDiffOn) fun p hp ↦
      (sub_pos.mpr ((div_lt_one h2pos).mpr ((hiff p).mp hp).2)).ne'),
    fun x _ y hy hxy ↦ by
      change 2 * Real.log (1 - y / (2 : ℝ) ^ (n + 1)) < 2 * Real.log (1 - x / (2 : ℝ) ^ (n + 1))
      exact mul_lt_mul_of_pos_left (Real.log_lt_log (sub_pos.mpr ((div_lt_one h2pos).mpr
        ((hiff y).mp hy).2)) (by linarith [div_lt_div_of_pos_right hxy h2pos])) zero_lt_two,
    fun htop ↦ absurd htop (by simp [pareto_ς]), fun _ ↦ ?_⟩
  rw [pareto_ς, ENNReal.toReal_ofReal h2pos.le, pareto_w_fn]
  have hsub : Filter.Tendsto (fun p : ℝ ↦ 1 - p / (2 : ℝ) ^ (n + 1))
      (𝓝[<] ((2 : ℝ) ^ (n + 1))) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h0 : Filter.Tendsto (fun p : ℝ ↦ 1 - p / (2 : ℝ) ^ (n + 1))
          (𝓝 ((2 : ℝ) ^ (n + 1))) (𝓝 (1 - (2 : ℝ) ^ (n + 1) / (2 : ℝ) ^ (n + 1))) :=
        tendsto_const_nhds.sub (continuousAt_id.tendsto.div_const _)
      rw [div_self h2pos.ne', sub_self] at h0; exact h0.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with p hp; exact sub_pos.mpr ((div_lt_one h2pos).mpr hp)
  exact Filter.Tendsto.const_mul_atBot zero_lt_two (Real.tendsto_log_nhdsGT_zero.comp hsub)

/-- `paretoNonVanishingModel` has strictly negative utility price derivatives. -/
lemma paretoNonVanishingModel_hasStrictlyNegUtilityDeriv :
    paretoNonVanishingModel.HasStrictlyNegUtilityDeriv := by
  rw [MixedLogitModel.hasStrictlyNegUtilityDeriv_def]
  intro j; obtain rfl : j = 0 := Subsingleton.elim j 0
  refine Filter.Eventually.of_forall fun n p _ hpς ↦ ?_
  rw [pareto_ς, ENNReal.ofReal_lt_ofReal_iff (by positivity)] at hpς
  rw [pareto_w_fn, (pareto_hasDerivAt n hpς).deriv]
  exact div_neg_of_neg_of_pos (by norm_num) (sub_pos.mpr hpς)

private lemma pareto_psiDom_eq (n : ℕ) (q : ℝ) :
    paretoNonVanishingModel.psiDom 0 n q =
      max (2 * (1 - q / (2 : ℝ) ^ (n + 1)) /
        ((2 : ℝ) ^ (n + 1) * (1 + (1 - q / (2 : ℝ) ^ (n + 1)) ^ 2))) 0 := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (n + 1) := by positivity
  by_cases hlt : ENNReal.ofReal q < paretoNonVanishingModel.ς n
  · have hq : q < (2 : ℝ) ^ (n + 1) := by rwa [pareto_ς, ENNReal.ofReal_lt_ofReal_iff h2pos] at hlt
    have hu : 0 < 1 - q / (2 : ℝ) ^ (n + 1) := sub_pos.mpr ((div_lt_one h2pos).mpr hq)
    have hexp : paretoNonVanishingModel.expUtil 0 n q = (1 - q / (2 : ℝ) ^ (n + 1)) ^ 2 := by
      rw [paretoNonVanishingModel.expUtil_of_lt hlt]
      change Real.exp (2 * Real.log (1 - q / (2 : ℝ) ^ (n + 1)) + 0) = _
      rw [add_zero, show (2 : ℝ) * Real.log (1 - q / (2 : ℝ) ^ (n + 1)) =
        Real.log ((1 - q / (2 : ℝ) ^ (n + 1)) ^ 2) by rw [Real.log_pow]; ring,
        Real.exp_log (sq_pos_of_pos hu)]
    have hϑ0 : paretoNonVanishingModel.ϑ n = 0 := rfl
    rw [paretoNonVanishingModel.psiDom_of_lt hlt, pareto_w_fn, (pareto_hasDerivAt n hq).deriv,
      hexp, hϑ0, Real.exp_zero, abs_div, abs_neg, abs_two, abs_of_pos (sub_pos.mpr hq),
      max_eq_left (div_nonneg (mul_nonneg zero_le_two hu.le) (by positivity))]
    field_simp [h2pos.ne', (sub_pos.mpr hq).ne',
      (by positivity : 1 + (1 - q / (2 : ℝ) ^ (n + 1)) ^ 2 ≠ 0)]
  · have hq : (2 : ℝ) ^ (n + 1) ≤ q := by
      by_contra hlt'; exact hlt (by rw [pareto_ς, ENNReal.ofReal_lt_ofReal_iff h2pos]; linarith)
    rw [paretoNonVanishingModel.psiDom_of_le (not_lt.mp hlt), max_eq_right
      (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos zero_le_two
        (sub_nonpos.mpr ((one_le_div h2pos).mpr hq))) (by positivity))]

/-- `paretoNonVanishingModel` satisfies `HasLeibnizRuleCondition`. -/
lemma paretoNonVanishingModel_hasLeibnizRuleCondition :
    paretoNonVanishingModel.HasLeibnizRuleCondition := by
  rw [MixedLogitModel.hasLeibnizRuleCondition_def]
  intro k; obtain rfl : k = 0 := Subsingleton.elim k 0
  refine ⟨Filter.Eventually.of_forall fun n ↦ ?_, fun _ _ _ ↦ ?_⟩
  · rw [show paretoNonVanishingModel.psiDom 0 n = fun q ↦ max (2 * (1 - q / (2 : ℝ) ^ (n + 1)) /
        ((2 : ℝ) ^ (n + 1) * (1 + (1 - q / (2 : ℝ) ^ (n + 1)) ^ 2))) 0 from
      funext (pareto_psiDom_eq n)]
    exact (Continuous.max (Continuous.div
      (continuous_const.mul (continuous_const.sub (continuous_id.div_const _)))
      (continuous_const.mul
        (continuous_const.add ((continuous_const.sub (continuous_id.div_const _)).pow 2)))
      fun _ ↦ (mul_pos (by positivity) (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _))).ne')
      continuous_const).continuousOn
  · refine ⟨fun _ ↦ 1, 1, zero_lt_one, MeasureTheory.integrable_const _, fun _ ↦ zero_le_one,
      Filter.Eventually.of_forall fun n q hq _ _ ↦ ?_⟩
    rw [pareto_psiDom_eq, max_le_iff]
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (n + 1) := by positivity
    have h2ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by
      simpa using pow_le_pow_right₀ one_le_two (Nat.succ_le_succ (Nat.zero_le n))
    have hden : 0 < (2 : ℝ) ^ (n + 1) * (1 + (1 - q / (2 : ℝ) ^ (n + 1)) ^ 2) := by positivity
    refine ⟨(div_le_one hden).mpr ?_, zero_le_one⟩
    calc 2 * (1 - q / (2 : ℝ) ^ (n + 1)) ≤ 2 := by linarith [div_pos hq h2pos]
      _ ≤ (2 : ℝ) ^ (n + 1) * 1 := by linarith
      _ ≤ (2 : ℝ) ^ (n + 1) * (1 + (1 - q / (2 : ℝ) ^ (n + 1)) ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith [sq_nonneg (1 - q / (2 : ℝ) ^ (n + 1))]) h2pos.le

/-- `paretoNonVanishingModel` satisfies `HasBoundedProfitsAssump` (with `C = 2`). -/
lemma paretoNonVanishingModel_hasBoundedProfitsAssump :
    paretoNonVanishingModel.HasBoundedProfitsAssump := by
  rw [MixedLogitModel.hasBoundedProfitsAssump_def]; intro _
  refine ⟨fun _ ↦ 2, fun n ↦ (2 : ℝ) ^ (n + 1), measurable_of_countable _,
    fun _ ↦ one_lt_two, fun _ ↦ by positivity, ⟨2, fun p hp _ ↦ ?_⟩,
    Filter.Eventually.of_forall fun n q hqp _ hqς ↦ ?_⟩
  · have hex : ∃ n : ℕ, p < (2 : ℝ) ^ (n + 1) := by
      obtain ⟨N, hN⟩ := exists_nat_gt p
      have : (N : ℝ) < (2 : ℝ) ^ N := by exact_mod_cast Nat.lt_two_pow_self
      exact ⟨N, hN.trans (by rw [pow_succ]; linarith [show (0 : ℝ) < (2 : ℝ) ^ N by positivity])⟩
    classical
    let n₀ := Nat.find hex
    have hmeas_le : paretoNonVanishingModel.μ {n : ℕ | p < (2 : ℝ) ^ (n + 1)} ≤
        paretoNonVanishingModel.μ (Set.Ici n₀) := MeasureTheory.measure_mono fun n hn ↦ by
      by_contra hlt; exact Nat.find_min hex (not_le.mp hlt) hn
    have htoReal : (paretoNonVanishingModel.μ (Set.Ici n₀)).toReal = (2 : ℝ)⁻¹ ^ n₀ := by
      rw [pareto_μ, natWeightMeasure_toReal_apply
        (fun n ↦ (paretoWeight_pos n).le) hasSum_half_pow_succ.summable]
      simpa [show (2 : ℝ)⁻¹ * (1 - (2 : ℝ)⁻¹)⁻¹ = 1 by norm_num] using
        tsum_geom_from (by norm_num) (by norm_num : (2 : ℝ)⁻¹ < 1) (1 : ℝ) n₀
    calc p * (paretoNonVanishingModel.μ {n : ℕ | p < (2 : ℝ) ^ (n + 1)}).toReal
        ≤ p * (2 : ℝ)⁻¹ ^ n₀ := mul_le_mul_of_nonneg_left
          (htoReal ▸ ENNReal.toReal_mono (measure_ne_top _ _) hmeas_le) hp.le
      _ ≤ (2 : ℝ) ^ (n₀ + 1) * (2 : ℝ)⁻¹ ^ n₀ :=
          mul_le_mul_of_nonneg_right (Nat.find_spec hex).le (by positivity)
      _ = 2 := by
          rw [pow_succ', mul_assoc, ← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow, mul_one]
  · rw [pareto_ς, ENNReal.ofReal_lt_ofReal_iff (by positivity)] at hqς
    exact absurd (lt_of_le_of_lt hqp hqς) (lt_irrefl _)

/-- For every `k : ℕ`, firm `0`'s profit at `p = 2^k` in `paretoNonVanishingModel` is `≥ 1 / 10`. -/
lemma paretoNonVanishingModel_profit_ge (k : ℕ) :
    (1 / 10 : ℝ) ≤ paretoNonVanishingModel.profit 0 (fun _ ↦ (2 : ℝ) ^ k) := by
  let p : Fin 1 → ℝ := fun _ ↦ (2 : ℝ) ^ k
  rw [MixedLogitModel.profit_def, Fin.sum_univ_one]
  simp only [MixedLogitModel.choiceProb_def, pareto_μ,
    integral_natWeightMeasure (fun n ↦ (paretoWeight_pos n).le)]
  have hk_le := (hasSum_half_pow_succ.summable.of_nonneg_of_le
    (fun n ↦ mul_nonneg (paretoWeight_pos n).le (paretoNonVanishingModel.logitProb_nonneg 0 n p))
    (fun n ↦ mul_le_of_le_one_right (paretoWeight_pos n).le
      (paretoNonVanishingModel.logitProb_le_one 0 n p))).le_tsum k
    (fun n _ ↦ mul_nonneg (paretoWeight_pos n).le (paretoNonVanishingModel.logitProb_nonneg 0 n p))
  have hlt : ENNReal.ofReal (p 0) < paretoNonVanishingModel.ς k := by
    rw [pareto_ς, ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    change (2 : ℝ) ^ k < (2 : ℝ) ^ (k + 1)
    rw [pow_succ]; linarith [show (0 : ℝ) < (2 : ℝ) ^ k by positivity]
  have hdiv : p 0 / (2 : ℝ) ^ (k + 1) = 1 / 2 := by
    change (2 : ℝ) ^ k / (2 : ℝ) ^ (k + 1) = 1 / 2
    rw [pow_succ, ← div_div, div_self (by positivity), one_div]
  have hexp : paretoNonVanishingModel.expUtil 0 k (p 0) = 1 / 4 := by
    rw [paretoNonVanishingModel.expUtil_of_lt hlt]
    change Real.exp (2 * Real.log (1 - p 0 / (2 : ℝ) ^ (k + 1)) + 0) = 1 / 4
    rw [add_zero, hdiv, show (2 : ℝ) * Real.log (1 - 1 / 2) = Real.log ((1 / 2 : ℝ) ^ 2) by
      rw [Real.log_pow]; norm_num, Real.exp_log (by norm_num)]; norm_num
  have hprob : paretoNonVanishingModel.logitProb 0 k p = 1 / 5 := by
    have hϑ0 : paretoNonVanishingModel.ϑ k = 0 := rfl
    rw [MixedLogitModel.logitProb_def, MixedLogitModel.denom_def, Fin.sum_univ_one,
      hϑ0, Real.exp_zero, hexp]; norm_num
  have hcost0 : paretoNonVanishingModel.cost 0 = 0 := rfl
  have hfirm0 : paretoNonVanishingModel.firm 0 = 0 := rfl
  simp only [hfirm0, ↓reduceIte, hcost0, sub_zero]
  calc (1 / 10 : ℝ) = (2 : ℝ)⁻¹ * (((2 : ℝ)⁻¹ ^ k * (2 : ℝ) ^ k) * (1 / 5)) := by
        rw [← mul_pow, inv_mul_cancel₀ two_ne_zero, one_pow, one_mul]; norm_num
    _ = ((2 : ℝ)⁻¹ ^ (k + 1) * paretoNonVanishingModel.logitProb 0 k p) * (2 : ℝ) ^ k := by
        rw [hprob, pow_succ']; ring
    _ ≤ (∑' n : ℕ, (2 : ℝ)⁻¹ ^ (n + 1) * paretoNonVanishingModel.logitProb 0 n p) * p 0 :=
        mul_le_mul_of_nonneg_right hk_le (by positivity)

/-- Firm `0`'s profits along `p = 2^k` do not tend to `0` in `paretoNonVanishingModel`. -/
lemma paretoNonVanishingModel_not_tendsto_zero :
    ¬ Filter.Tendsto (fun k : ℕ ↦ paretoNonVanishingModel.profit 0 (fun _ ↦ (2 : ℝ) ^ k))
      Filter.atTop (nhds 0) := by
  intro htend; obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp htend (1 / 10) (by norm_num)
  have h1 := hK K le_rfl
  have h2 := paretoNonVanishingModel_profit_ge K
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by linarith)] at h1; linarith

end Counterexample1

/-! ## Counterexample 2: Inflection point in Lemma `LambdaNonsingular` -/

section Counterexample2

/-- Simple logit model with `w(p) = -(p - 1)^3`, `C^1` and strictly decreasing on `(0, ∞)`
with vanishing profits tail, yet `λ_0(1) = 0`. -/
noncomputable def cubicInflectionModel : MixedLogitModel Unit 1 1 :=
  simpleLogitModel (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ le_rfl)
    (fun _ p ↦ -(p - 1) ^ 3) (fun _ ↦ 0) 0 ⊤ bot_lt_top

private lemma cubicInflectionModel_def :
    cubicInflectionModel = simpleLogitModel (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ le_rfl)
      (fun _ p ↦ -(p - 1) ^ 3) (fun _ ↦ 0) 0 ⊤ bot_lt_top := rfl

/-- `cubicInflectionModel` satisfies `IsMixedLogitUtility`. -/
lemma cubicInflectionModel_isMixedLogitUtility :
    cubicInflectionModel.IsMixedLogitUtility := by
  rw [cubicInflectionModel_def]
  refine simpleLogit_isMixedLogitUtility_top fun _ ↦
    ⟨((contDiff_id.sub contDiff_const).pow 3).neg.contDiffOn,
     fun x _ y _ hxy ↦ neg_lt_neg ((by decide : Odd 3).strictMono_pow (sub_lt_sub_right hxy 1)),
     Filter.tendsto_atBot.mpr fun b ↦
       Filter.eventually_atTop.mpr ⟨max 2 (1 + |b|), fun p hp ↦ ?_⟩⟩
  have hp2 : 2 ≤ p := (le_max_left _ _).trans hp
  have hpb : 1 + |b| ≤ p := (le_max_right _ _).trans hp
  have hcub : p - 1 ≤ (p - 1) ^ 3 := by nlinarith [sq_nonneg (p - 1)]
  linarith [neg_abs_le b]

private lemma cubicInflection_deriv (q : ℝ) :
    deriv (fun p : ℝ ↦ -(p - 1) ^ 3) q = -3 * (q - 1) ^ 2 := by
  have h : HasDerivAt (fun p : ℝ ↦ -(p - 1) ^ 3) (-3 * (q - 1) ^ 2) q := by
    convert (((hasDerivAt_id q).sub_const 1).pow 3).neg using 1 <;> [ext p; skip] <;>
      simp [Nat.cast_ofNat]
  exact h.deriv

/-- `cubicInflectionModel` satisfies `HasLeibnizRuleCondition`. -/
lemma cubicInflectionModel_hasLeibnizRuleCondition :
    cubicInflectionModel.HasLeibnizRuleCondition := by
  rw [MixedLogitModel.hasLeibnizRuleCondition_def]
  intro k; obtain rfl : k = 0 := Subsingleton.elim k 0
  have hpsi : ∀ θ q, cubicInflectionModel.psiDom 0 θ q =
      3 * (q - 1) ^ 2 * (Real.exp (-(q - 1) ^ 3) / (1 + Real.exp (-(q - 1) ^ 3))) := fun θ q ↦ by
    rw [cubicInflectionModel.psiDom_of_lt
        (by rw [cubicInflectionModel_def, simpleLogitModel_ς]; exact ENNReal.ofReal_lt_top),
      cubicInflectionModel.expUtil_of_lt
        (by rw [cubicInflectionModel_def, simpleLogitModel_ς]; exact ENNReal.ofReal_lt_top),
      cubicInflectionModel_def, simpleLogitModel_w_fn, simpleLogitModel_v,
      simpleLogitModel_ϑ, add_zero, Real.exp_zero, cubicInflection_deriv, abs_mul, abs_neg,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3), abs_of_nonneg (sq_nonneg _)]
  refine ⟨Filter.Eventually.of_forall fun θ ↦ ?_, fun p _ _ ↦ ?_⟩
  · rw [show cubicInflectionModel.psiDom 0 θ = fun q ↦
        3 * (q - 1) ^ 2 * (Real.exp (-(q - 1) ^ 3) / (1 + Real.exp (-(q - 1) ^ 3))) from
      funext (hpsi θ)]
    exact ((continuous_const.mul ((continuous_id.sub continuous_const).pow 2)).mul
      ((Real.continuous_exp.comp ((continuous_id.sub continuous_const).pow 3).neg).div
        (continuous_const.add
          (Real.continuous_exp.comp ((continuous_id.sub continuous_const).pow 3).neg))
        fun _ ↦ (add_pos zero_lt_one (Real.exp_pos _)).ne')).continuousOn
  · refine ⟨fun _ ↦ 3 * (p + 2) ^ 2, 1, zero_lt_one, MeasureTheory.integrable_const _,
      fun _ ↦ by positivity, Filter.Eventually.of_forall fun θ q _ _ hqp ↦ ?_⟩
    rw [hpsi]
    have hq1 : |q - 1| ≤ p + 2 := by
      rw [abs_sub_le_iff]; have := abs_lt.mp hqp; constructor <;> linarith
    have hsq : (q - 1) ^ 2 ≤ (p + 2) ^ 2 := by
      rw [← sq_abs (q - 1), ← sq_abs (p + 2), abs_of_pos (show 0 < p + 2 by linarith)]
      exact pow_le_pow_left₀ (abs_nonneg _) hq1 2
    nlinarith [sq_nonneg (q - 1), div_one_add_le_one (Real.exp_pos (-(q - 1) ^ 3)).le]

/-- `cubicInflectionModel` satisfies `HasVanishingProfitsTail`. -/
lemma cubicInflectionModel_hasVanishingProfitsTail :
    cubicInflectionModel.HasVanishingProfitsTail := by
  rw [cubicInflectionModel_def]
  refine simpleLogit_hasVanishingProfitsTail_top (by norm_num : (0 : ℝ) ≤ 3) fun _ p hp3 hp ↦ ?_
  have hlog : Real.log p ≤ p - 1 := Real.log_le_sub_one_of_pos hp
  have hp1 : 2 ≤ p - 1 := by linarith
  have hcub : 2 * (p - 1) ≤ (p - 1) ^ 3 := by nlinarith [sq_nonneg (p - 1)]
  linarith

/-- `cubicInflectionModel` satisfies `HasBoundedProfitsAssump`. -/
lemma cubicInflectionModel_hasBoundedProfitsAssump :
    cubicInflectionModel.HasBoundedProfitsAssump :=
  cubicInflectionModel_hasVanishingProfitsTail.hasBoundedProfitsAssump

/-- The price vector `p = 1` lies in `cubicInflectionModel.priceDomain`. -/
lemma cubicInflectionModel_mem_priceDomain :
    (fun _ ↦ (1 : ℝ)) ∈ cubicInflectionModel.priceDomain := by
  rw [MixedLogitModel.mem_priceDomain_iff]; intro _; simp [cubicInflectionModel_def]

/-- At `p = 1`, `cubicInflectionModel.lambdaDiag (fun _ ↦ 1) 0 = 0`. -/
lemma cubicInflectionModel_lambdaDiag_eq_zero :
    cubicInflectionModel.lambdaDiag (fun _ ↦ 1) 0 = 0 := by
  have h := simpleLogitModel_lambdaDiag_of_mem (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ le_rfl)
    (fun _ p ↦ -(p - 1) ^ 3) (fun _ ↦ 0) 0 ⊤ bot_lt_top cubicInflectionModel_mem_priceDomain 0
  rw [cubicInflectionModel_def, h, cubicInflection_deriv]; norm_num

/-- At `p = 1`, `cubicInflectionModel.lambdaMat (fun _ ↦ 1)` is singular. -/
lemma cubicInflectionModel_det_lambdaMat_eq_zero :
    Matrix.det (cubicInflectionModel.lambdaMat (fun _ ↦ 1)) = 0 := by
  have hmat : cubicInflectionModel.lambdaMat (fun _ ↦ 1) = 0 := by
    ext i j; obtain rfl : i = 0 := Subsingleton.elim i 0
    obtain rfl : j = 0 := Subsingleton.elim j 0
    rw [MixedLogitModel.lambdaMat_apply]; simp only [↓reduceIte, Matrix.zero_apply]
    exact cubicInflectionModel_lambdaDiag_eq_zero
  rw [hmat]; simp

end Counterexample2

/-! ## Counterexample 3: Reversed condition-number bound in Lemma `EtaCondition` -/

section Counterexample3

/-- Two-product, two-firm simple logit model with `w 0 p = -4p`, `v 0 = 4`, `w 1 p = -3p`,
`v 1 = 3 + log 2`, violating the condition-number inequality of Lemma `EtaCondition` at `p = 1`. -/
noncomputable def etaCondCounterexample : MixedLogitModel Unit 2 2 :=
  simpleLogitModel id (fun _ ↦ 1) (fun _ ↦ zero_le_one)
    (fun j p ↦ if j = 0 then -4 * p else -3 * p)
    (fun j ↦ if j = 0 then 4 else 3 + Real.log 2) 0 ⊤ bot_lt_top

private lemma etaCondCounterexample_def :
    etaCondCounterexample = simpleLogitModel id (fun _ ↦ 1) (fun _ ↦ zero_le_one)
      (fun j p ↦ if j = 0 then -4 * p else -3 * p)
      (fun j ↦ if j = 0 then 4 else 3 + Real.log 2) 0 ⊤ bot_lt_top := rfl

/-- `etaCondCounterexample` satisfies `IsMixedLogitUtility`. -/
lemma etaCondCounterexample_isMixedLogitUtility :
    etaCondCounterexample.IsMixedLogitUtility := by
  rw [etaCondCounterexample_def]
  refine simpleLogit_isMixedLogitUtility_top fun j ↦ ?_
  rcases fin2_eq j with rfl | rfl
  · refine ⟨by simp only [↓reduceIte]; exact (contDiff_const.mul contDiff_id).contDiffOn,
      fun x _ y _ hxy ↦ by simp only [↓reduceIte]; linarith,
      Filter.tendsto_atBot.mpr fun b ↦
        Filter.eventually_atTop.mpr ⟨-b / 4, fun p hp ↦ by simp only [↓reduceIte]; linarith⟩⟩
  · refine ⟨by
        simp only [Fin.reduceEq, ↓reduceIte]; exact (contDiff_const.mul contDiff_id).contDiffOn,
      fun x _ y _ hxy ↦ by simp only [Fin.reduceEq, ↓reduceIte]; linarith,
      Filter.tendsto_atBot.mpr fun b ↦ Filter.eventually_atTop.mpr
        ⟨-b / 3, fun p hp ↦ by simp only [Fin.reduceEq, ↓reduceIte]; linarith⟩⟩

private lemma etaCond_deriv (j : Fin 2) (p : ℝ) :
    deriv (fun x : ℝ ↦ if j = 0 then -4 * x else -3 * x) p = if j = 0 then -4 else -3 := by
  rcases fin2_eq j with rfl | rfl
  · simp only [↓reduceIte]
    exact (show HasDerivAt (fun x : ℝ ↦ -4 * x) (-4) p by
      simpa using (hasDerivAt_id p).const_mul (-4 : ℝ)).deriv
  · simp only [Fin.reduceEq, ↓reduceIte]
    exact (show HasDerivAt (fun x : ℝ ↦ -3 * x) (-3) p by
      simpa using (hasDerivAt_id p).const_mul (-3 : ℝ)).deriv

/-- `etaCondCounterexample` has strictly negative utility price derivatives. -/
lemma etaCondCounterexample_hasStrictlyNegUtilityDeriv :
    etaCondCounterexample.HasStrictlyNegUtilityDeriv := by
  rw [MixedLogitModel.hasStrictlyNegUtilityDeriv_def]
  intro j; refine Filter.Eventually.of_forall fun _ p _ _ ↦ ?_
  rw [etaCondCounterexample_def, simpleLogitModel_w_fn, etaCond_deriv]
  rcases fin2_eq j with rfl | rfl <;> norm_num

/-- `etaCondCounterexample` satisfies `HasLeibnizRuleCondition`. -/
lemma etaCondCounterexample_hasLeibnizRuleCondition :
    etaCondCounterexample.HasLeibnizRuleCondition := by
  rw [MixedLogitModel.hasLeibnizRuleCondition_def]; intro k
  have hpsi : ∀ θ q, etaCondCounterexample.psiDom k θ q =
      (if k = 0 then 4 else 3) * (etaCondCounterexample.expUtil k θ q /
        (1 + etaCondCounterexample.expUtil k θ q)) := fun θ q ↦ by
    rw [etaCondCounterexample.psiDom_of_lt
        (by rw [etaCondCounterexample_def, simpleLogitModel_ς]; exact ENNReal.ofReal_lt_top),
      etaCondCounterexample_def, simpleLogitModel_w_fn, simpleLogitModel_ϑ, Real.exp_zero,
      etaCond_deriv]
    rcases fin2_eq k with rfl | rfl <;> norm_num
  refine ⟨Filter.Eventually.of_forall fun θ ↦ ?_, fun _ _ _ ↦ ?_⟩
  · rw [show etaCondCounterexample.psiDom k θ = fun q ↦
        (if k = 0 then 4 else 3) * (etaCondCounterexample.expUtil k θ q /
          (1 + etaCondCounterexample.expUtil k θ q)) from funext (hpsi θ)]
    have hexp_cont : Continuous (fun q ↦ etaCondCounterexample.expUtil k θ q) := by
      rw [show (fun q ↦ etaCondCounterexample.expUtil k θ q) =
          fun q ↦ Real.exp (etaCondCounterexample.w k θ q + etaCondCounterexample.v k θ) from
        funext fun q ↦ etaCondCounterexample.expUtil_of_lt
          (by rw [etaCondCounterexample_def, simpleLogitModel_ς]; exact ENNReal.ofReal_lt_top)]
      rw [etaCondCounterexample_def]; simp only [simpleLogitModel_w, simpleLogitModel_v]
      refine Real.continuous_exp.comp ?_
      rcases fin2_eq k with rfl | rfl
      · simp only [↓reduceIte]; exact (continuous_const.mul continuous_id).add continuous_const
      · simp only [Fin.reduceEq, ↓reduceIte]
        exact (continuous_const.mul continuous_id).add continuous_const
    exact (continuous_const.mul (hexp_cont.div (continuous_const.add hexp_cont) fun q ↦
      (add_pos_of_pos_of_nonneg zero_lt_one
        (etaCondCounterexample.expUtil_nonneg k θ q)).ne')).continuousOn
  · refine ⟨fun _ ↦ 4, 1, zero_lt_one, MeasureTheory.integrable_const _,
      fun _ ↦ by norm_num, Filter.Eventually.of_forall fun θ q _ _ _ ↦ ?_⟩
    rw [hpsi]
    have hc : (if k = 0 then (4 : ℝ) else 3) ≤ 4 := by split_ifs <;> norm_num
    exact (mul_le_of_le_one_right (by split_ifs <;> norm_num)
      (div_one_add_le_one (etaCondCounterexample.expUtil_nonneg k θ q))).trans hc

private lemma etaCond_lambdaDiag {p : Fin 2 → ℝ}
    (hp : p ∈ etaCondCounterexample.priceDomain) (j : Fin 2) :
    etaCondCounterexample.lambdaDiag p j =
      (if j = 0 then -4 else -3) * etaCondCounterexample.logitProb j () p := by
  have h := simpleLogitModel_lambdaDiag_of_mem id (fun _ ↦ 1) (fun _ ↦ zero_le_one)
    (fun j p ↦ if j = 0 then -4 * p else -3 * p)
    (fun j ↦ if j = 0 then 4 else 3 + Real.log 2) 0 ⊤ bot_lt_top hp j
  rw [etaCondCounterexample_def, h, etaCond_deriv]

private lemma etaCond_logitProb_pos (j : Fin 2) (p : Fin 2 → ℝ) :
    0 < etaCondCounterexample.logitProb j () p :=
  etaCondCounterexample.logitProb_pos_of_mem_activeSet
    (by simp [etaCondCounterexample_def, ENNReal.ofReal_lt_top])

private lemma etaCond_lambdaDiag_ne {p : Fin 2 → ℝ}
    (hp : p ∈ etaCondCounterexample.priceDomain) (i : Fin 2) :
    etaCondCounterexample.lambdaDiag p i ≠ 0 := by
  rw [etaCond_lambdaDiag hp i]
  exact mul_ne_zero (by split_ifs <;> norm_num) (etaCond_logitProb_pos i p).ne'

private lemma etaCond_omegaMat_diag {p : Fin 2 → ℝ}
    (hp : p ∈ etaCondCounterexample.priceDomain) (k : Fin 2) :
    etaCondCounterexample.omegaMat p k k = etaCondCounterexample.logitProb k () p := by
  have hgam := simpleLogitModel_gammaMat_of_mem id (fun _ ↦ 1) (fun _ ↦ zero_le_one)
    (fun j p ↦ if j = 0 then -4 * p else -3 * p)
    (fun j ↦ if j = 0 then 4 else 3 + Real.log 2) 0 ⊤ bot_lt_top hp k k
  rw [etaCondCounterexample.omegaMat_apply_of_inv (etaCond_lambdaDiag_ne hp) k k]
  simp only [↓reduceIte]
  rw [etaCondCounterexample_def, hgam, ← etaCondCounterexample_def,
    etaCond_lambdaDiag hp k, etaCond_deriv]
  have hc : (if k = 0 then (-4 : ℝ) else -3) ≠ 0 := by split_ifs <;> norm_num
  field_simp [(etaCond_logitProb_pos k p).ne', hc]

/-- `etaCondCounterexample` satisfies `HasBoundedEtaAssump`. -/
lemma etaCondCounterexample_hasBoundedEtaAssump :
    etaCondCounterexample.HasBoundedEtaAssump 1 (1 / (1 + Real.exp 4 + 2 * Real.exp 3)) := by
  set ε : ℝ := 1 / (1 + Real.exp 4 + 2 * Real.exp 3)
  have hε_lt : ε < 1 := by
    rw [div_lt_one (by positivity)]; linarith [Real.exp_pos 4, Real.exp_pos 3]
  refine ⟨zero_lt_one, by positivity, hε_lt, fun p hp ↦ ?_, fun p hp k ↦ ?_⟩
  · rw [etaCondCounterexample.inv_lambdaMat_eq_diagonal (etaCond_lambdaDiag_ne hp),
      pi_norm_le_iff_of_nonneg zero_le_one]
    intro j; rw [Matrix.mulVec_diagonal, MixedLogitModel.choiceProbVec_apply,
      etaCondCounterexample_def, simpleLogitModel_choiceProb, ← etaCondCounterexample_def,
      etaCond_lambdaDiag hp j, Real.norm_eq_abs]
    have hpos := (etaCond_logitProb_pos j p).ne'
    rcases fin2_eq j with rfl | rfl
    · simp only [↓reduceIte]; rw [show (-4 * etaCondCounterexample.logitProb 0 () p)⁻¹ *
        etaCondCounterexample.logitProb 0 () p = -1 / 4 by field_simp [hpos]]; norm_num
    · simp only [Fin.reduceEq, ↓reduceIte]
      rw [show (-3 * etaCondCounterexample.logitProb 1 () p)⁻¹ *
        etaCondCounterexample.logitProb 1 () p = -1 / 3 by field_simp [hpos]]
      norm_num
  · rw [Finset.sum_eq_single k (fun j _ hjk ↦ by
        rw [etaCondCounterexample.omegaMat_apply_of_ne (etaCond_lambdaDiag_ne hp)
          (by simpa [etaCondCounterexample_def] using hjk), abs_zero])
        (fun hk ↦ absurd (Finset.mem_univ k) hk),
      etaCond_omegaMat_diag hp k, abs_of_pos (etaCond_logitProb_pos k p)]
    have hpk : 0 < p k := (etaCondCounterexample.mem_priceDomain_iff.mp hp k).1
    have hden_ge :
        1 + etaCondCounterexample.expUtil k () (p k) ≤ etaCondCounterexample.denom () p := by
      rw [MixedLogitModel.denom_def]
      have hϑ : Real.exp (etaCondCounterexample.ϑ ()) = 1 := by simp [etaCondCounterexample_def]
      linarith [Finset.single_le_sum (fun i _ ↦ etaCondCounterexample.expUtil_nonneg i () (p i))
        (Finset.mem_univ k)]
    have hprob_le : etaCondCounterexample.logitProb k () p ≤
        etaCondCounterexample.expUtil k () (p k) /
          (1 + etaCondCounterexample.expUtil k () (p k)) := by
      rw [MixedLogitModel.logitProb_def]
      exact div_le_div_of_nonneg_left (etaCondCounterexample.expUtil_nonneg k () (p k))
        (by linarith [etaCondCounterexample.expUtil_nonneg k () (p k)]) hden_ge
    have hexp_bound : etaCondCounterexample.expUtil k () (p k) ≤ Real.exp 4 + 2 * Real.exp 3 := by
      rw [etaCondCounterexample.expUtil_of_lt
        (by simp [etaCondCounterexample_def, ENNReal.ofReal_lt_top]),
        etaCondCounterexample_def, simpleLogitModel_w, simpleLogitModel_v]
      rcases fin2_eq k with rfl | rfl
      · simp only [↓reduceIte]
        linarith [Real.exp_le_exp.mpr (show -4 * p 0 + 4 ≤ 4 by linarith), Real.exp_pos 3]
      · simp only [Fin.reduceEq, ↓reduceIte]
        rw [show -3 * p 1 + (3 + Real.log 2) = Real.log 2 + (-3 * p 1 + 3) by ring,
          Real.exp_add, Real.exp_log zero_lt_two]
        linarith [Real.exp_le_exp.mpr (show -3 * p 1 + 3 ≤ 3 by linarith), Real.exp_pos 4]
    have hsub : (Real.exp 4 + 2 * Real.exp 3) / (1 + Real.exp 4 + 2 * Real.exp 3) = 1 - ε := by
      dsimp [ε]; field_simp [(by positivity : 1 + Real.exp 4 + 2 * Real.exp 3 ≠ 0)]; ring
    have hratio : etaCondCounterexample.expUtil k () (p k) /
          (1 + etaCondCounterexample.expUtil k () (p k)) ≤ 1 - ε := by
      rw [← hsub, div_le_div_iff₀ (by linarith [etaCondCounterexample.expUtil_nonneg k () (p k)])
        (by positivity)]; nlinarith
    linarith

/-- `etaCondCounterexample` satisfies `HasVanishingProfitsTail`. -/
lemma etaCondCounterexample_hasVanishingProfitsTail :
    etaCondCounterexample.HasVanishingProfitsTail := by
  rw [etaCondCounterexample_def]
  refine simpleLogit_hasVanishingProfitsTail_top (by norm_num : (0 : ℝ) ≤ 10) fun j p hp10 hp ↦ ?_
  have hlogp : Real.log p ≤ p - 1 := Real.log_le_sub_one_of_pos hp
  have hlog2 : Real.log 2 ≤ 2 - 1 := Real.log_le_sub_one_of_pos zero_lt_two
  rcases fin2_eq j with rfl | rfl <;> simp <;> linarith

/-- The price vector `p = 1` lies in `etaCondCounterexample.priceDomain`. -/
lemma etaCondCounterexample_one_mem_priceDomain :
    (fun _ ↦ (1 : ℝ)) ∈ etaCondCounterexample.priceDomain := by
  rw [MixedLogitModel.mem_priceDomain_iff]; intro _; simp [etaCondCounterexample_def]

private lemma etaCond_at_one_probs :
    let p : Fin 2 → ℝ := fun _ ↦ 1
    etaCondCounterexample.logitProb 0 () p = 1 / 4 ∧
    etaCondCounterexample.logitProb 1 () p = 1 / 2 := by
  dsimp only; let p : Fin 2 → ℝ := fun _ ↦ 1
  have he0 : etaCondCounterexample.expUtil 0 () 1 = 1 := by
    rw [etaCondCounterexample.expUtil_of_lt (by simp [etaCondCounterexample_def])]
    simp [etaCondCounterexample_def]
  have he1 : etaCondCounterexample.expUtil 1 () 1 = 2 := by
    rw [etaCondCounterexample.expUtil_of_lt (by simp [etaCondCounterexample_def])]
    simp [etaCondCounterexample_def, Real.exp_log zero_lt_two]
  have hden : etaCondCounterexample.denom () p = 4 := by
    rw [MixedLogitModel.denom_def, Fin.sum_univ_two]
    have hϑ : Real.exp (etaCondCounterexample.ϑ ()) = 1 := by simp [etaCondCounterexample_def]
    simp only [p, hϑ, he0, he1]; norm_num
  rw [MixedLogitModel.logitProb_def, MixedLogitModel.logitProb_def, hden]; simp only [he0, he1]
  norm_num

/-- At `p = 1`, `|λ_0(1)| = 1` and `|λ_1(1)| = 3 / 2` in `etaCondCounterexample`. -/
lemma etaCondCounterexample_lambdaDiag_at_one :
    let p : Fin 2 → ℝ := fun _ ↦ 1
    |etaCondCounterexample.lambdaDiag p 0| = 1 ∧
    |etaCondCounterexample.lambdaDiag p 1| = 3 / 2 := by
  dsimp only; obtain ⟨hp0, hp1⟩ := etaCond_at_one_probs
  rw [etaCond_lambdaDiag etaCondCounterexample_one_mem_priceDomain 0,
    etaCond_lambdaDiag etaCondCounterexample_one_mem_priceDomain 1, hp0, hp1]; norm_num

private lemma deriv_logit_step (a b c : ℝ) (hb : 0 < b) (ha : 0 ≤ a) :
    deriv (fun t : ℝ ↦ a * Real.exp (-c * t + c) / (b + a * Real.exp (-c * t + c))) 1 =
      -(a * b * c) / (b + a) ^ 2 := by
  have hexp : HasDerivAt (fun t : ℝ ↦ a * Real.exp (-c * t + c)) (-a * c) 1 := by
    convert (((hasDerivAt_id (1 : ℝ)).const_mul (-c) |>.add_const c).exp).const_mul a using 1
    · ext t; simp
    · simp only [id_eq, mul_one, neg_add_cancel, Real.exp_zero]; ring
  have hden : HasDerivAt (fun t : ℝ ↦ b + a * Real.exp (-c * t + c)) (-a * c) 1 := by
    convert (hasDerivAt_const 1 b).add hexp using 1; ring
  have hpos : b + a * Real.exp (-c * 1 + c) ≠ 0 := by
    have : Real.exp (-c * 1 + c) = 1 := by rw [show -c * 1 + c = 0 by ring, Real.exp_zero]
    rw [this]; linarith
  have hd : HasDerivAt (fun t : ℝ ↦ a * Real.exp (-c * t + c) / (b + a * Real.exp (-c * t + c)))
      (-(a * b * c) / (b + a) ^ 2) 1 := by
    convert hexp.div hden hpos using 1
    have he0 : -c * 1 + c = 0 := by ring
    rw [he0, Real.exp_zero]; field_simp [(by linarith : b + a ≠ 0)]; ring
  exact hd.deriv

/-- At `p = 1`, `κ_2((D~P)^T) = 1` and `κ_2(I - Ω~) = 3 / 2`, reversing the bound claimed in
Lemma `EtaCondition`. -/
lemma etaCondCounterexample_condNumber_reversal :
    let p : Fin 2 → ℝ := fun _ ↦ 1
    ((etaCondCounterexample.intraFirmJac p)ᵀ).l2CondNumber = 1 ∧
    (1 - etaCondCounterexample.omegaMat p).l2CondNumber = 3 / 2 ∧
    (min |etaCondCounterexample.lambdaDiag p 0| |etaCondCounterexample.lambdaDiag p 1| /
      max |etaCondCounterexample.lambdaDiag p 0| |etaCondCounterexample.lambdaDiag p 1|) *
        ((etaCondCounterexample.intraFirmJac p)ᵀ).l2CondNumber <
      (1 - etaCondCounterexample.omegaMat p).l2CondNumber := by
  dsimp only; set p : Fin 2 → ℝ := fun _ ↦ 1
  obtain ⟨hp0, hp1⟩ := etaCond_at_one_probs
  have hmem := etaCondCounterexample_one_mem_priceDomain
  have hj0 : partialDeriv (etaCondCounterexample.choiceProb 0) 0 p = -3 / 4 := by
    rw [partialDeriv_def]
    have hfun : (fun t ↦ etaCondCounterexample.choiceProb 0 (Function.update p 0 t)) =
        fun t ↦ 1 * Real.exp (-4 * t + 4) / (3 + 1 * Real.exp (-4 * t + 4)) := funext fun t ↦ by
      rw [etaCondCounterexample_def, simpleLogitModel_choiceProb, ← etaCondCounterexample_def,
        MixedLogitModel.logitProb_def, MixedLogitModel.denom_def, Fin.sum_univ_two]
      have h0 : etaCondCounterexample.expUtil 0 () t = Real.exp (-4 * t + 4) := by
        rw [etaCondCounterexample.expUtil_of_lt (by simp [etaCondCounterexample_def])]
        simp [etaCondCounterexample_def]
      have h1 : etaCondCounterexample.expUtil 1 () (p 1) = 2 := by
        rw [etaCondCounterexample.expUtil_of_lt (by simp [etaCondCounterexample_def])]
        simp [etaCondCounterexample_def, p, Real.exp_log zero_lt_two]
      have hϑ : Real.exp (etaCondCounterexample.ϑ ()) = 1 := by simp [etaCondCounterexample_def]
      simp only [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
        h0, h1, hϑ]; ring
    rw [hfun, show p 0 = 1 from rfl, deriv_logit_step 1 3 4 (by norm_num) zero_le_one]; norm_num
  have hj1 : partialDeriv (etaCondCounterexample.choiceProb 1) 1 p = -3 / 4 := by
    rw [partialDeriv_def]
    have hfun : (fun t ↦ etaCondCounterexample.choiceProb 1 (Function.update p 1 t)) =
        fun t ↦ 2 * Real.exp (-3 * t + 3) / (2 + 2 * Real.exp (-3 * t + 3)) := funext fun t ↦ by
      rw [etaCondCounterexample_def, simpleLogitModel_choiceProb, ← etaCondCounterexample_def,
        MixedLogitModel.logitProb_def, MixedLogitModel.denom_def, Fin.sum_univ_two]
      have h0 : etaCondCounterexample.expUtil 0 () (p 0) = 1 := by
        rw [etaCondCounterexample.expUtil_of_lt (by simp [etaCondCounterexample_def])]
        simp [etaCondCounterexample_def, p]
      have h1 : etaCondCounterexample.expUtil 1 () t = 2 * Real.exp (-3 * t + 3) := by
        rw [etaCondCounterexample.expUtil_of_lt (by simp [etaCondCounterexample_def])]
        simp only [etaCondCounterexample_def, simpleLogitModel_w, simpleLogitModel_v,
          Fin.reduceEq, ↓reduceIte]
        rw [show -3 * t + (3 + Real.log 2) = Real.log 2 + (-3 * t + 3) by ring,
          Real.exp_add, Real.exp_log zero_lt_two]
      have hϑ : Real.exp (etaCondCounterexample.ϑ ()) = 1 := by simp [etaCondCounterexample_def]
      simp only [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1),
        h0, h1, hϑ]; ring
    rw [hfun, show p 1 = 1 from rfl, deriv_logit_step 2 2 3 (by norm_num) (by norm_num)]; norm_num
  have hjac : (etaCondCounterexample.intraFirmJac p)ᵀ =
      Matrix.diagonal (fun _ : Fin 2 ↦ (-3 / 4 : ℝ)) := by
    ext i j
    rw [Matrix.transpose_apply, etaCondCounterexample.intraFirmJac_apply, Matrix.diagonal_apply]
    rcases fin2_eq i with rfl | rfl <;> rcases fin2_eq j with rfl | rfl
    · simp only [↓reduceIte]; exact hj0
    · simp [etaCondCounterexample_def]
    · simp [etaCondCounterexample_def]
    · simp only [↓reduceIte]; exact hj1
  have hcondJ : ((etaCondCounterexample.intraFirmJac p)ᵀ).l2CondNumber = 1 := by
    rw [hjac, twoByTwo_diag_l2CondNumber (fun _ ↦ by norm_num),
      show (fun _ : Fin 2 ↦ (-3 / 4 : ℝ)) = ![-3 / 4, -3 / 4] from
        funext fun i ↦ by rcases fin2_eq i with rfl | rfl <;> simp,
      show (fun _ : Fin 2 ↦ ((-3 / 4 : ℝ))⁻¹) = ![(-3 / 4 : ℝ)⁻¹, (-3 / 4 : ℝ)⁻¹] from
        funext fun i ↦ by rcases fin2_eq i with rfl | rfl <;> simp,
      norm_fin2_eq, norm_fin2_eq]; norm_num
  have homega : 1 - etaCondCounterexample.omegaMat p = Matrix.diagonal ![3 / 4, 1 / 2] := by
    ext i j; rw [Matrix.sub_apply, Matrix.one_apply, Matrix.diagonal_apply]
    rcases fin2_eq i with rfl | rfl <;> rcases fin2_eq j with rfl | rfl
    · simp only [↓reduceIte, Matrix.cons_val_zero]; rw [etaCond_omegaMat_diag hmem 0, hp0]; norm_num
    · rw [etaCondCounterexample.omegaMat_apply_of_ne (etaCond_lambdaDiag_ne hmem)
        (by simp [etaCondCounterexample_def])]; simp
    · rw [etaCondCounterexample.omegaMat_apply_of_ne (etaCond_lambdaDiag_ne hmem)
        (by simp [etaCondCounterexample_def])]; simp
    · simp only [↓reduceIte, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [etaCond_omegaMat_diag hmem 1, hp1]; norm_num
  have hcondO : (1 - etaCondCounterexample.omegaMat p).l2CondNumber = 3 / 2 := by
    rw [homega, twoByTwo_diag_l2CondNumber
      (fun i ↦ by rcases fin2_eq i with rfl | rfl <;> norm_num)]
    rw [norm_fin2_eq, show (fun i : Fin 2 ↦ (![3 / 4, 1 / 2] i : ℝ)⁻¹) =
        ![(3 / 4 : ℝ)⁻¹, (1 / 2 : ℝ)⁻¹] from
      funext fun i ↦ by rcases fin2_eq i with rfl | rfl <;> simp, norm_fin2_eq]; norm_num
  obtain ⟨hl0, hl1⟩ := etaCondCounterexample_lambdaDiag_at_one
  refine ⟨hcondJ, hcondO, ?_⟩; rw [hl0, hl1, hcondJ, hcondO]; norm_num

end Counterexample3

/-! ## Counterexample 4: Failure of Lemma `LGBound2ImpliesLGBound` -/

section Counterexample4

/-- Simple logit model with `w(p) = -p - log p`, satisfying `HasBoundedOmegaProducts 1` while
`∑ j, |Ω~(p)_{0,j}| = P_0(p) → 1` as `p ↓ 0`. -/
noncomputable def logBarrierLogitModel : MixedLogitModel Unit 1 1 :=
  simpleLogitModel (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ le_rfl)
    (fun _ p ↦ -p - Real.log p) (fun _ ↦ 0) 0 ⊤ bot_lt_top

private lemma logBarrierLogitModel_def :
    logBarrierLogitModel = simpleLogitModel (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ le_rfl)
      (fun _ p ↦ -p - Real.log p) (fun _ ↦ 0) 0 ⊤ bot_lt_top := rfl

/-- `logBarrierLogitModel` satisfies `IsMixedLogitUtility`. -/
lemma logBarrierLogitModel_isMixedLogitUtility :
    logBarrierLogitModel.IsMixedLogitUtility := by
  rw [logBarrierLogitModel_def]
  refine simpleLogit_isMixedLogitUtility_top fun _ ↦ ⟨?_, ?_, ?_⟩
  · exact contDiff_neg.contDiffOn.sub fun p hp ↦ (Real.contDiffAt_log.mpr hp.ne').contDiffWithinAt
  · intro x hx y hy hxy; have hlog := Real.log_lt_log hx hxy; linarith
  · refine Filter.tendsto_atBot.mpr fun b ↦
      Filter.eventually_atTop.mpr ⟨max 1 (-b), fun p hp ↦ ?_⟩
    linarith [Real.log_nonneg ((le_max_left _ _).trans hp), le_max_right (1 : ℝ) (-b)]

private lemma logBarrier_hasDerivAt {p : ℝ} (hp : 0 < p) :
    HasDerivAt (fun x : ℝ ↦ -x - Real.log x) (-1 - p⁻¹) p :=
  (hasDerivAt_neg p).sub (Real.hasDerivAt_log hp.ne')

/-- `logBarrierLogitModel` has strictly negative utility price derivatives. -/
lemma logBarrierLogitModel_hasStrictlyNegUtilityDeriv :
    logBarrierLogitModel.HasStrictlyNegUtilityDeriv := by
  rw [MixedLogitModel.hasStrictlyNegUtilityDeriv_def]
  intro j; obtain rfl : j = 0 := Subsingleton.elim j 0
  refine Filter.Eventually.of_forall fun _ p hp _ ↦ ?_
  rw [show logBarrierLogitModel.w 0 () = fun x ↦ -x - Real.log x from rfl,
    (logBarrier_hasDerivAt hp).deriv]
  linarith [inv_pos.mpr hp]

/-- `logBarrierLogitModel` satisfies `HasLeibnizRuleCondition`. -/
lemma logBarrierLogitModel_hasLeibnizRuleCondition :
    logBarrierLogitModel.HasLeibnizRuleCondition := by
  rw [MixedLogitModel.hasLeibnizRuleCondition_def]
  intro k; obtain rfl : k = 0 := Subsingleton.elim k 0
  have hpsi : ∀ θ {q : ℝ}, 0 < q → logBarrierLogitModel.psiDom 0 θ q =
      (1 + q⁻¹) * (logBarrierLogitModel.expUtil 0 θ q /
        (1 + logBarrierLogitModel.expUtil 0 θ q)) := fun θ q hq ↦ by
    rw [logBarrierLogitModel.psiDom_of_lt
        (by rw [logBarrierLogitModel_def, simpleLogitModel_ς]; exact ENNReal.ofReal_lt_top),
      logBarrierLogitModel_def, simpleLogitModel_w_fn, simpleLogitModel_ϑ, Real.exp_zero,
      (logBarrier_hasDerivAt hq).deriv, show -1 - q⁻¹ = -(1 + q⁻¹) by ring, abs_neg,
      abs_of_pos (by positivity)]
  refine ⟨Filter.Eventually.of_forall fun θ ↦ ?_, fun p hp _ ↦ ?_⟩
  · have hcont : ContinuousOn (fun q : ℝ ↦
        (1 + q⁻¹) * (Real.exp (-q - Real.log q) / (1 + Real.exp (-q - Real.log q))))
        {q : ℝ | 0 < q ∧ ENNReal.ofReal q < logBarrierLogitModel.ςStar} := fun q hq ↦ by
      have hexp : ContinuousAt (fun x : ℝ ↦ Real.exp (-x - Real.log x)) q :=
        Real.continuous_exp.continuousAt.comp
          (continuousAt_neg.sub (Real.continuousAt_log hq.1.ne'))
      exact ((continuousAt_const.add (continuousAt_inv₀ hq.1.ne')).mul
        (hexp.div (continuousAt_const.add hexp)
          (add_pos zero_lt_one (Real.exp_pos _)).ne')).continuousWithinAt
    exact hcont.congr fun q hq ↦ by
      rw [hpsi θ hq.1, logBarrierLogitModel.expUtil_of_lt
        (by simp [logBarrierLogitModel_def, ENNReal.ofReal_lt_top])]
      simp [logBarrierLogitModel_def]
  · refine ⟨fun _ ↦ 1 + 2 / p, p / 2, half_pos hp, MeasureTheory.integrable_const _,
      fun _ ↦ by positivity, Filter.Eventually.of_forall fun θ q hq _ hqp ↦ ?_⟩
    rw [hpsi θ hq]
    have hq_gt : p / 2 < q := by linarith [(abs_lt.mp hqp).1]
    have hinv : q⁻¹ < 2 / p := by
      rw [inv_lt_comm₀ hq (by positivity)]
      linarith [show (2 / p)⁻¹ = p / 2 by field_simp [hp.ne']]
    exact (mul_le_of_le_one_right (by positivity)
      (div_one_add_le_one (logBarrierLogitModel.expUtil_nonneg 0 θ q))).trans (by linarith)

/-- `logBarrierLogitModel` satisfies `HasVanishingProfitsTail`. -/
lemma logBarrierLogitModel_hasVanishingProfitsTail :
    logBarrierLogitModel.HasVanishingProfitsTail := by
  rw [logBarrierLogitModel_def]
  refine simpleLogit_hasVanishingProfitsTail_top zero_le_one fun _ p _ hp ↦ ?_
  linarith [Real.log_le_sub_one_of_pos hp]

private lemma logBarrier_omegaMat_eq {p : Fin 1 → ℝ}
    (hp : p ∈ logBarrierLogitModel.priceDomain) :
    logBarrierLogitModel.omegaMat p 0 0 = logBarrierLogitModel.logitProb 0 () p := by
  have hp0 : 0 < p 0 := (logBarrierLogitModel.mem_priceDomain_iff.mp hp 0).1
  have hprob_pos : 0 < logBarrierLogitModel.logitProb 0 () p :=
    logBarrierLogitModel.logitProb_pos_of_mem_activeSet
      (by simp [logBarrierLogitModel_def, ENNReal.ofReal_lt_top])
  have hlam : ∀ i, logBarrierLogitModel.lambdaDiag p i ≠ 0 := fun i ↦ by
    obtain rfl : i = 0 := Subsingleton.elim i 0
    have h := simpleLogitModel_lambdaDiag_of_mem (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ le_rfl)
      (fun _ x ↦ -x - Real.log x) (fun _ ↦ 0) 0 ⊤ bot_lt_top hp 0
    rw [logBarrierLogitModel_def, h, (logBarrier_hasDerivAt hp0).deriv]
    exact mul_ne_zero (by linarith [inv_pos.mpr hp0]) hprob_pos.ne'
  have hlam0 := simpleLogitModel_lambdaDiag_of_mem (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ le_rfl)
    (fun _ x ↦ -x - Real.log x) (fun _ ↦ 0) 0 ⊤ bot_lt_top hp 0
  have hgam0 := simpleLogitModel_gammaMat_of_mem (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ le_rfl)
    (fun _ x ↦ -x - Real.log x) (fun _ ↦ 0) 0 ⊤ bot_lt_top hp 0 0
  rw [logBarrierLogitModel.omegaMat_apply_of_inv hlam 0 0]; simp only [↓reduceIte]
  rw [logBarrierLogitModel_def, hgam0, hlam0, ← logBarrierLogitModel_def,
    (logBarrier_hasDerivAt hp0).deriv]
  field_simp [hprob_pos.ne', (show -1 - (p 0)⁻¹ ≠ 0 by linarith [inv_pos.mpr hp0])]
  exact div_self (by linarith)

/-- `logBarrierLogitModel` satisfies `HasBoundedOmegaProducts 1`. -/
lemma logBarrierLogitModel_hasBoundedOmegaProducts :
    logBarrierLogitModel.HasBoundedOmegaProducts 1 := by
  rw [MixedLogitModel.hasBoundedOmegaProducts_def]
  refine ⟨zero_le_one, fun p hp ↦ ?_⟩
  rw [pi_norm_le_iff_of_nonneg zero_le_one]; intro k; obtain rfl : k = 0 := Subsingleton.elim k 0
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_one, logBarrier_omegaMat_eq hp]
  have hp0 : 0 < p 0 := (logBarrierLogitModel.mem_priceDomain_iff.mp hp 0).1
  have hcost0 : logBarrierLogitModel.cost 0 = 0 := rfl
  simp only [Pi.sub_apply, hcost0, sub_zero, Real.norm_eq_abs]
  rw [abs_mul, abs_of_nonneg (logBarrierLogitModel.logitProb_nonneg 0 () p), abs_of_pos hp0]
  have hexp : logBarrierLogitModel.expUtil 0 () (p 0) = Real.exp (-p 0) / p 0 := by
    rw [logBarrierLogitModel.expUtil_of_lt
      (by simp [logBarrierLogitModel_def, ENNReal.ofReal_lt_top])]
    simp only [logBarrierLogitModel_def, simpleLogitModel_w, simpleLogitModel_v, add_zero,
      sub_eq_add_neg, Real.exp_add, Real.exp_neg, Real.exp_log hp0, div_eq_mul_inv]
  have hden_ge : 1 ≤ logBarrierLogitModel.denom () p := by
    simpa [logBarrierLogitModel_def] using logBarrierLogitModel.exp_ϑ_le_denom () p
  have hprob_le : logBarrierLogitModel.logitProb 0 () p ≤ Real.exp (-p 0) / p 0 := by
    rw [MixedLogitModel.logitProb_def, hexp]; exact div_le_self (by positivity) hden_ge
  calc logBarrierLogitModel.logitProb 0 () p * p 0
      ≤ (Real.exp (-p 0) / p 0) * p 0 := mul_le_mul_of_nonneg_right hprob_le hp0.le
    _ = Real.exp (-p 0) := div_mul_cancel₀ _ hp0.ne'
    _ ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)

/-- `logBarrierLogitModel` does not admit any uniform upper bound `< 1` on the row sums of
`|Ω~(p)|`. -/
lemma logBarrierLogitModel_not_hasUniformOmegaRowSumBound :
    ¬ ∃ ε > 0, ∀ p ∈ logBarrierLogitModel.priceDomain,
      ∑ j, |logBarrierLogitModel.omegaMat p 0 j| ≤ 1 - ε := by
  rintro ⟨ε, hε, hbound⟩
  let t : ℝ := min (1 / 4) (ε / 4)
  have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
  let p : Fin 1 → ℝ := fun _ ↦ t
  have hp : p ∈ logBarrierLogitModel.priceDomain := by
    rw [MixedLogitModel.mem_priceDomain_iff]
    intro _; exact ⟨ht_pos, by simp [logBarrierLogitModel_def, ENNReal.ofReal_lt_top]⟩
  have h0 := hbound p hp
  rw [Fin.sum_univ_one, logBarrier_omegaMat_eq hp,
    abs_of_nonneg (logBarrierLogitModel.logitProb_nonneg 0 () p)] at h0
  have hexp : logBarrierLogitModel.expUtil 0 () t = Real.exp (-t) / t := by
    rw [logBarrierLogitModel.expUtil_of_lt
      (by simp [logBarrierLogitModel_def, ENNReal.ofReal_lt_top])]
    simp only [logBarrierLogitModel_def, simpleLogitModel_w, simpleLogitModel_v, add_zero,
      sub_eq_add_neg, Real.exp_add, Real.exp_neg, Real.exp_log ht_pos, div_eq_mul_inv]
  have hden : logBarrierLogitModel.denom () p = 1 + Real.exp (-t) / t := by
    rw [MixedLogitModel.denom_def, Fin.sum_univ_one]
    have hϑ : Real.exp (logBarrierLogitModel.ϑ ()) = 1 := by simp [logBarrierLogitModel_def]
    simp [p, hϑ, hexp]
  have hexp_ge : 3 / 4 ≤ Real.exp (-t) := by
    linarith [Real.add_one_le_exp (-t), min_le_left (1 / 4 : ℝ) (ε / 4)]
  have hprob_eq : logBarrierLogitModel.logitProb 0 () p = 1 - t / (t + Real.exp (-t)) := by
    rw [MixedLogitModel.logitProb_def, hden, show p 0 = t from rfl, hexp]
    field_simp [ht_pos.ne', (by positivity : t + Real.exp (-t) ≠ 0),
      (by positivity : 1 + Real.exp (-t) / t ≠ 0)]; ring
  have hfrac_lt : t / (t + Real.exp (-t)) < ε := by
    calc t / (t + Real.exp (-t)) ≤ t / (3 / 4) :=
          div_le_div_of_nonneg_left ht_pos.le (by norm_num) (by linarith)
      _ = 4 / 3 * t := by ring
      _ ≤ 4 / 3 * (ε / 4) := by linarith [min_le_right (1 / 4 : ℝ) (ε / 4)]
      _ < ε := by linarith
  linarith

end Counterexample4

/-! ## Counterexample 7: Oscillating `D^2 w / (Dw)^2` in Claim `MustBeSubQuadratic` -/

section Counterexample7

/-- Smooth (`C^2`) utility function on `(0, 1)` with `w'(p) < 0` and `w'(p) → -∞` as `p ↑ 1`,
whose curvature ratio `w''(p) / (w'(p))^2` exceeds `2` arbitrarily close to `1`. -/
noncomputable def oscillatingUtil (p : ℝ) : ℝ :=
  -(1 - p)⁻¹ + (4 / 5 : ℝ) * Real.sin (1 - p)⁻¹

private noncomputable def oscDeriv1 (p : ℝ) : ℝ :=
  (-1 + (4 / 5 : ℝ) * Real.cos (1 - p)⁻¹) * ((1 - p) ^ 2)⁻¹

private noncomputable def oscDeriv2 (p : ℝ) : ℝ :=
  -(4 / 5 : ℝ) * Real.sin (1 - p)⁻¹ * ((1 - p) ^ 4)⁻¹ +
    (-1 + (4 / 5 : ℝ) * Real.cos (1 - p)⁻¹) * (2 * ((1 - p) ^ 3)⁻¹)

/-- `oscillatingUtil` is `C^2` on `(0, 1)`. -/
lemma oscillatingUtil_contDiffOn : ContDiffOn ℝ 2 oscillatingUtil (Set.Ioo 0 1) := by
  have hinv : ContDiffOn ℝ 2 (fun p : ℝ ↦ (1 - p)⁻¹) (Set.Ioo 0 1) :=
    ((contDiff_const.sub contDiff_id).contDiffOn.inv fun p hp ↦ (sub_pos.mpr hp.2).ne')
  exact hinv.neg.add ((Real.contDiff_sin.comp_contDiffOn hinv).const_smul (4 / 5 : ℝ))

private lemma osc_inv_hasDerivAt {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    HasDerivAt (fun x : ℝ ↦ (1 - x)⁻¹) ((1 - p) ^ 2)⁻¹ p := by
  have h := ((hasDerivAt_const p (1 : ℝ)).sub (hasDerivAt_id p)).inv (sub_pos.mpr hp.2).ne'
  convert h using 1 <;> [ext x; skip] <;> simp

private lemma oscillatingUtil_hasDerivAt {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    HasDerivAt oscillatingUtil (oscDeriv1 p) p := by
  have hinv := osc_inv_hasDerivAt hp
  have hsin : HasDerivAt (fun x : ℝ ↦ (4 / 5 : ℝ) * Real.sin (1 - x)⁻¹)
      ((4 / 5 : ℝ) * Real.cos (1 - p)⁻¹ * ((1 - p) ^ 2)⁻¹) p := by
    convert ((Real.hasDerivAt_sin (1 - p)⁻¹).comp p hinv).const_mul (4 / 5 : ℝ) using 1
    · ext x; simp
    · ring
  convert hinv.neg.add hsin using 1
  · ext x; simp [oscillatingUtil]
  · simp [oscDeriv1]; ring

private lemma oscDeriv1_hasDerivAt {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    HasDerivAt oscDeriv1 (oscDeriv2 p) p := by
  have hinv := osc_inv_hasDerivAt hp
  have hf : HasDerivAt (fun x : ℝ ↦ -1 + (4 / 5 : ℝ) * Real.cos (1 - x)⁻¹)
      (-(4 / 5 : ℝ) * Real.sin (1 - p)⁻¹ * ((1 - p) ^ 2)⁻¹) p := by
    have hcos := ((Real.hasDerivAt_cos (1 - p)⁻¹).comp p hinv).const_mul (4 / 5 : ℝ)
    convert (hasDerivAt_const p (-1 : ℝ)).add hcos using 1 <;> [ext x; skip] <;> simp; ring
  have hg : HasDerivAt (fun x : ℝ ↦ ((1 - x) ^ 2)⁻¹) (2 * ((1 - p) ^ 3)⁻¹) p := by
    convert hinv.pow 2 using 1
    · ext x; simp [inv_pow]
    · simp only [← inv_pow]; ring
  convert hf.mul hg using 1
  · ext x; simp [oscDeriv1]
  · simp only [oscDeriv2, ← inv_pow]; ring

/-- `deriv oscillatingUtil p < 0` for all `p ∈ (0, 1)`. -/
lemma oscillatingUtil_deriv_neg : ∀ p ∈ Set.Ioo 0 1, deriv oscillatingUtil p < 0 := by
  intro p hp; rw [(oscillatingUtil_hasDerivAt hp).deriv, oscDeriv1]
  exact mul_neg_of_neg_of_pos (by linarith [Real.cos_le_one (1 - p)⁻¹])
    (inv_pos.mpr (sq_pos_of_pos (sub_pos.mpr hp.2)))

/-- `deriv oscillatingUtil p → -∞` as `p ↑ 1`. -/
lemma oscillatingUtil_deriv_tendsto_atBot :
    Filter.Tendsto (deriv oscillatingUtil) (𝓝[<] 1) Filter.atBot := by
  have hev : deriv oscillatingUtil =ᶠ[𝓝[<] 1] oscDeriv1 := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with p hp
    exact (oscillatingUtil_hasDerivAt hp).deriv
  rw [tendsto_congr' hev]
  have hle : ∀ᶠ p in 𝓝[<] 1, oscDeriv1 p ≤ -(1 / 5 : ℝ) * ((1 - p) ^ 2)⁻¹ := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with p hp
    exact mul_le_mul_of_nonneg_right (by linarith [Real.cos_le_one (1 - p)⁻¹])
      (inv_nonneg.mpr (sq_nonneg _))
  refine Filter.tendsto_atBot_mono' (𝓝[<] 1) hle ?_
  have h1p : Filter.Tendsto (fun p : ℝ ↦ (1 - p) ^ 2) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h0 : Filter.Tendsto (fun p : ℝ ↦ (1 - p) ^ 2) (𝓝 1) (𝓝 ((1 - 1) ^ 2)) :=
        ((continuous_const.sub continuous_id).pow 2).tendsto 1
      rw [sub_self, zero_pow two_ne_zero] at h0; exact h0.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with p hp; exact sq_pos_of_pos (sub_pos.mpr hp)
  exact Filter.Tendsto.const_mul_atTop_of_neg (by norm_num : -(1 / 5 : ℝ) < 0)
    (tendsto_inv_nhdsGT_zero.comp h1p)

/-- For every `a < 1`, there exists `p ∈ (a, 1)` where `w''(p) / (w'(p))^2 > 2`. -/
lemma oscillatingUtil_ratio_frequently_gt_two :
    ∀ a < (1 : ℝ), ∃ p ∈ Set.Ioo a 1,
      2 < deriv (deriv oscillatingUtil) p / (deriv oscillatingUtil p) ^ 2 := by
  intro a ha; let b : ℝ := max a 0; have hb1 : b < 1 := max_lt ha zero_lt_one
  let M : ℝ := max (1 / (1 - b)) 40
  obtain ⟨k, hk⟩ := exists_nat_gt ((M + Real.pi / 6) / (2 * Real.pi))
  let x : ℝ := (k : ℝ) * (2 * Real.pi) - Real.pi / 6
  have hx_gt : M < x := by
    have := (div_lt_iff₀ (by positivity : 0 < 2 * Real.pi)).mp hk; dsimp [x]; linarith
  have hx40 : 40 < x := lt_of_le_of_lt (le_max_right _ _) hx_gt
  let p : ℝ := 1 - x⁻¹
  have hp1 : p < 1 := by dsimp [p]; linarith [inv_pos.mpr (by linarith : 0 < x)]
  have hp_gt_b : b < p := by
    have hinv : x⁻¹ < 1 - b := by
      rw [inv_lt_comm₀ (by linarith) (sub_pos.mpr hb1), ← one_div]
      exact (le_max_left _ _).trans_lt hx_gt
    dsimp [p]; linarith
  have hp_Ioo : p ∈ Set.Ioo 0 1 := ⟨lt_of_le_of_lt (le_max_right _ _) hp_gt_b, hp1⟩
  refine ⟨p, ⟨lt_of_le_of_lt (le_max_left a 0) hp_gt_b, hp1⟩, ?_⟩
  have hd1 : deriv oscillatingUtil p = oscDeriv1 p := (oscillatingUtil_hasDerivAt hp_Ioo).deriv
  have hd2 : deriv (deriv oscillatingUtil) p = oscDeriv2 p := by
    have hev : deriv oscillatingUtil =ᶠ[𝓝 p] oscDeriv1 :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hp_Ioo) fun q hq ↦
        (oscillatingUtil_hasDerivAt hq).deriv
    rw [hev.deriv_eq, (oscDeriv1_hasDerivAt hp_Ioo).deriv]
  have hinv_p : (1 - p)⁻¹ = x := by dsimp [p]; simp
  have hsin : Real.sin x = -1 / 2 := by
    rw [show x = -Real.pi / 6 + k * (2 * Real.pi) by dsimp [x]; ring,
      Real.sin_add_nat_mul_two_pi, neg_div, Real.sin_neg, Real.sin_pi_div_six]; ring
  have hcos : Real.cos x = Real.sqrt 3 / 2 := by
    rw [show x = -Real.pi / 6 + k * (2 * Real.pi) by dsimp [x]; ring,
      Real.cos_periodic.nat_mul k (-Real.pi / 6), neg_div, Real.cos_neg, Real.cos_pi_div_six]
  have hsqrt3 : 3 / 2 < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  let c : ℝ := 1 - (4 / 5 : ℝ) * Real.cos x
  have hc_pos : 1 / 5 ≤ c := by dsimp [c]; linarith [Real.cos_le_one x]
  have hc_lt : c < 2 / 5 := by dsimp [c]; rw [hcos]; linarith
  have hc_eq : -1 + (4 / 5 : ℝ) * Real.cos x = -c := by dsimp [c]; ring
  have hratio : oscDeriv2 p / (oscDeriv1 p) ^ 2 = (2 / 5 : ℝ) / c ^ 2 - 2 * (1 - p) / c := by
    rw [oscDeriv1, oscDeriv2, hinv_p, hsin, hc_eq]
    field_simp [(sub_pos.mpr hp1).ne', (by linarith : c ≠ 0)]; ring
  rw [hd1, hd2, hratio]
  have h1p_lt : 1 - p < 1 / 40 := by
    rw [show 1 - p = x⁻¹ by dsimp [p]; ring, inv_lt_comm₀ (by linarith) (by norm_num)]; linarith
  have ht1 : (5 / 2 : ℝ) < (2 / 5 : ℝ) / c ^ 2 := by
    rw [lt_div_iff₀ (sq_pos_of_pos (by linarith))]
    nlinarith [pow_lt_pow_left₀ hc_lt (by linarith) two_ne_zero]
  have ht2 : 2 * (1 - p) / c < 1 / 4 := by
    calc 2 * (1 - p) / c ≤ 2 * (1 - p) / (1 / 5) :=
          div_le_div_of_nonneg_left (by linarith [sub_pos.mpr hp1]) (by norm_num) hc_pos
      _ = 10 * (1 - p) := by ring
      _ < 10 * (1 / 40) := by linarith
      _ = 1 / 4 := by norm_num
  linarith

/-- No limit `L < 1` exists for `w''(p) / (w'(p))^2` as `p ↑ 1`. -/
lemma oscillatingUtil_not_tendsto_lt_one :
    ¬ ∃ L < (1 : ℝ), Filter.Tendsto
      (fun p ↦ deriv (deriv oscillatingUtil) p / (deriv oscillatingUtil p) ^ 2)
      (𝓝[<] 1) (nhds L) := by
  rintro ⟨L, hL, htend⟩
  obtain ⟨a, ha, hfa⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
    (htend.eventually (gt_mem_nhds (by linarith : L < 2)))
  obtain ⟨p, hp, hgt⟩ := oscillatingUtil_ratio_frequently_gt_two a ha
  exact hgt.not_ge (hfa hp).le

end Counterexample7

/-! ## Counterexample 8: Non-existence at zero marginal cost -/

section Counterexample8

/-- Two-product, two-firm simple logit model with zero marginal costs `c = 0` and price utility
`w(p) = -p + 4 / p` on `(0, ∞)`, satisfying all hypotheses of the alternative existence corollary
while admitting no simultaneously stationary price vector in `priceDomain`. -/
noncomputable def zeroCostNonExistenceModel : MixedLogitModel Unit 2 2 :=
  simpleLogitModel id (fun _ ↦ 0) (fun _ ↦ le_rfl)
    (fun _ p ↦ -p + 4 / p) (fun _ ↦ 0) 0 ⊤ bot_lt_top

private lemma zeroCostNonExistenceModel_def :
    zeroCostNonExistenceModel = simpleLogitModel id (fun _ ↦ 0) (fun _ ↦ le_rfl)
      (fun _ p ↦ -p + 4 / p) (fun _ ↦ 0) 0 ⊤ bot_lt_top := rfl

private lemma zeroCost_hasDerivAt {p : ℝ} (hp : 0 < p) :
    HasDerivAt (fun x : ℝ ↦ -x + 4 / x) (-1 - 4 / p ^ 2) p := by
  convert (hasDerivAt_neg p).add ((hasDerivAt_inv hp.ne').const_mul (4 : ℝ)) using 1 <;>
    [ext x; skip] <;> [simp [div_eq_mul_inv]; ring]

/-- The essential supremum reservation price of `zeroCostNonExistenceModel` is `⊤`. -/
lemma zeroCostNonExistenceModel_ςStar : zeroCostNonExistenceModel.ςStar = ⊤ := by
  simp [zeroCostNonExistenceModel_def]

/-- `zeroCostNonExistenceModel` satisfies `IsMixedLogitUtility`. -/
lemma zeroCostNonExistenceModel_isMixedLogitUtility :
    zeroCostNonExistenceModel.IsMixedLogitUtility := by
  rw [zeroCostNonExistenceModel_def]
  refine simpleLogit_isMixedLogitUtility_top fun _ ↦ ⟨?_, ?_, ?_⟩
  · exact contDiff_neg.contDiffOn.add
      (contDiffOn_const.div contDiff_id.contDiffOn fun _ hp ↦ hp.ne')
  · intro x hx y _ hxy; linarith [div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 4) hx hxy]
  · refine Filter.tendsto_atBot.mpr fun b ↦
      Filter.eventually_atTop.mpr ⟨max 4 (1 - b), fun p hp ↦ ?_⟩
    have hp4 : 4 ≤ p := (le_max_left _ _).trans hp
    linarith [(div_le_one (by linarith : 0 < p)).mpr hp4, le_max_right 4 (1 - b)]

/-- `zeroCostNonExistenceModel` has strictly negative utility price derivatives. -/
lemma zeroCostNonExistenceModel_hasStrictlyNegUtilityDeriv :
    zeroCostNonExistenceModel.HasStrictlyNegUtilityDeriv := by
  rw [MixedLogitModel.hasStrictlyNegUtilityDeriv_def]
  intro j; refine Filter.Eventually.of_forall fun _ p hp _ ↦ ?_
  rw [zeroCostNonExistenceModel_def, simpleLogitModel_w_fn, (zeroCost_hasDerivAt hp).deriv]
  linarith [show (0 : ℝ) < 4 / p ^ 2 by positivity]

/-- `zeroCostNonExistenceModel` satisfies `HasLeibnizRuleCondition`. -/
lemma zeroCostNonExistenceModel_hasLeibnizRuleCondition :
    zeroCostNonExistenceModel.HasLeibnizRuleCondition := by
  rw [MixedLogitModel.hasLeibnizRuleCondition_def]; intro k
  have hpsi : ∀ θ {q : ℝ}, 0 < q → zeroCostNonExistenceModel.psiDom k θ q =
      (1 + 4 / q ^ 2) * (zeroCostNonExistenceModel.expUtil k θ q /
        (1 + zeroCostNonExistenceModel.expUtil k θ q)) := fun θ q hq ↦ by
    rw [zeroCostNonExistenceModel.psiDom_of_lt
        (by rw [zeroCostNonExistenceModel_def, simpleLogitModel_ς]; exact ENNReal.ofReal_lt_top),
      zeroCostNonExistenceModel_def, simpleLogitModel_w_fn, simpleLogitModel_ϑ, Real.exp_zero,
      (zeroCost_hasDerivAt hq).deriv, show -1 - 4 / q ^ 2 = -(1 + 4 / q ^ 2) by ring, abs_neg,
      abs_of_pos (by positivity)]
  refine ⟨Filter.Eventually.of_forall fun θ ↦ ?_, fun p hp _ ↦ ?_⟩
  · refine (ContinuousOn.congr (f := fun q : ℝ ↦
        (1 + 4 / q ^ 2) * (Real.exp (-q + 4 / q) / (1 + Real.exp (-q + 4 / q)))) ?_ fun q hq ↦ ?_)
    · intro q hq
      have hexp : ContinuousAt (fun x : ℝ ↦ Real.exp (-x + 4 / x)) q :=
        Real.continuous_exp.continuousAt.comp
          (continuousAt_neg.add (continuousAt_const.div continuousAt_id hq.1.ne'))
      exact ((continuousAt_const.add
        (continuousAt_const.div (continuousAt_id.pow 2) (sq_pos_of_pos hq.1).ne')).mul
        (hexp.div (continuousAt_const.add hexp)
          (add_pos zero_lt_one (Real.exp_pos _)).ne')).continuousWithinAt
    · rw [hpsi θ hq.1, zeroCostNonExistenceModel.expUtil_of_lt
        (by simp [zeroCostNonExistenceModel_def, ENNReal.ofReal_lt_top])]
      simp [zeroCostNonExistenceModel_def]
  · refine ⟨fun _ ↦ 1 + 16 / p ^ 2, p / 2, half_pos hp, MeasureTheory.integrable_const _,
      fun _ ↦ by positivity, Filter.Eventually.of_forall fun θ q hq _ hqp ↦ ?_⟩
    rw [hpsi θ hq]
    have hq_gt : p / 2 < q := by linarith [(abs_lt.mp hqp).1]
    have hdiv : 4 / q ^ 2 ≤ 16 / p ^ 2 :=
      (div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (pow_le_pow_left₀ (by positivity) hq_gt.le 2)).trans_eq (by field_simp [hp.ne']; ring)
    exact (mul_le_of_le_one_right (by positivity)
      (div_one_add_le_one (zeroCostNonExistenceModel.expUtil_nonneg k θ q))).trans (by linarith)

/-- `zeroCostNonExistenceModel` satisfies `HasVanishingProfitsTail`. -/
lemma zeroCostNonExistenceModel_hasVanishingProfitsTail :
    zeroCostNonExistenceModel.HasVanishingProfitsTail := by
  rw [zeroCostNonExistenceModel_def]
  refine simpleLogit_hasVanishingProfitsTail_top (by norm_num : (0 : ℝ) ≤ 16) fun _ p hp16 hp ↦ ?_
  have hs : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp
  have hs4 : 4 ≤ Real.sqrt p := Real.le_sqrt_of_sq_le (by linarith)
  have hlog : Real.log p = 2 * Real.log (Real.sqrt p) := by
    rw [← Real.mul_self_sqrt hp.le, Real.log_mul hs.ne' hs.ne', Real.mul_self_sqrt hp.le]; ring
  have hsp : 4 * Real.sqrt p ≤ p := by
    calc 4 * Real.sqrt p ≤ Real.sqrt p * Real.sqrt p := mul_le_mul_of_nonneg_right hs4 hs.le
      _ = p := Real.mul_self_sqrt hp.le
  linarith [Real.log_le_sub_one_of_pos hs, (div_le_one hp).mpr (by linarith : 4 ≤ p)]

/-- `zeroCostNonExistenceModel` satisfies `HasBoundedProfitsAssump`. -/
lemma zeroCostNonExistenceModel_hasBoundedProfitsAssump :
    zeroCostNonExistenceModel.HasBoundedProfitsAssump :=
  zeroCostNonExistenceModel_hasVanishingProfitsTail.hasBoundedProfitsAssump

private lemma zeroCost_lambdaDiag_eq {p : Fin 2 → ℝ}
    (hp : p ∈ zeroCostNonExistenceModel.priceDomain) (k : Fin 2) :
    zeroCostNonExistenceModel.lambdaDiag p k =
      -(1 + 4 / (p k) ^ 2) * zeroCostNonExistenceModel.logitProb k () p := by
  have hpk : 0 < p k := (zeroCostNonExistenceModel.mem_priceDomain_iff.mp hp k).1
  have h := simpleLogitModel_lambdaDiag_of_mem id (fun _ ↦ 0) (fun _ ↦ le_rfl)
    (fun _ x ↦ -x + 4 / x) (fun _ ↦ 0) 0 ⊤ bot_lt_top hp k
  rw [zeroCostNonExistenceModel_def, h, ← zeroCostNonExistenceModel_def,
    (zeroCost_hasDerivAt hpk).deriv]; ring

private lemma zeroCost_lambdaDiag_ne {p : Fin 2 → ℝ}
    (hp : p ∈ zeroCostNonExistenceModel.priceDomain) (k : Fin 2) :
    zeroCostNonExistenceModel.lambdaDiag p k ≠ 0 := by
  have hpk : 0 < p k := (zeroCostNonExistenceModel.mem_priceDomain_iff.mp hp k).1
  have hprob : 0 < zeroCostNonExistenceModel.logitProb k () p :=
    zeroCostNonExistenceModel.logitProb_pos_of_mem_activeSet
      (by simp [zeroCostNonExistenceModel_def, ENNReal.ofReal_lt_top])
  rw [zeroCost_lambdaDiag_eq hp k]
  exact mul_ne_zero (neg_ne_zero.mpr (by positivity)) hprob.ne'

private lemma zeroCost_omegaMat_diag {p : Fin 2 → ℝ}
    (hp : p ∈ zeroCostNonExistenceModel.priceDomain) (k : Fin 2) :
    zeroCostNonExistenceModel.omegaMat p k k = zeroCostNonExistenceModel.logitProb k () p := by
  have hpk : 0 < p k := (zeroCostNonExistenceModel.mem_priceDomain_iff.mp hp k).1
  have hprob : 0 < zeroCostNonExistenceModel.logitProb k () p :=
    zeroCostNonExistenceModel.logitProb_pos_of_mem_activeSet
      (by simp [zeroCostNonExistenceModel_def, ENNReal.ofReal_lt_top])
  have hgam := simpleLogitModel_gammaMat_of_mem id (fun _ ↦ 0) (fun _ ↦ le_rfl)
    (fun _ x ↦ -x + 4 / x) (fun _ ↦ 0) 0 ⊤ bot_lt_top hp k k
  rw [zeroCostNonExistenceModel.omegaMat_apply_of_inv (zeroCost_lambdaDiag_ne hp) k k]
  simp only [↓reduceIte]
  rw [zeroCost_lambdaDiag_eq hp k, zeroCostNonExistenceModel_def, hgam,
    ← zeroCostNonExistenceModel_def, (zeroCost_hasDerivAt hpk).deriv,
    show -1 - 4 / (p k) ^ 2 = -(1 + 4 / (p k) ^ 2) by ring]
  field_simp [hprob.ne', (show 1 + 4 / (p k) ^ 2 ≠ 0 by positivity)]

/-- `zeroCostNonExistenceModel` satisfies `HasBoundedOmegaProducts 5`. -/
lemma zeroCostNonExistenceModel_hasBoundedOmegaProducts :
    zeroCostNonExistenceModel.HasBoundedOmegaProducts 5 := by
  rw [MixedLogitModel.hasBoundedOmegaProducts_def]
  refine ⟨by norm_num, fun p hp ↦ ?_⟩
  rw [pi_norm_le_iff_of_nonneg (by norm_num)]; intro k
  have hpk : 0 < p k := (zeroCostNonExistenceModel.mem_priceDomain_iff.mp hp k).1
  have hrow : (zeroCostNonExistenceModel.omegaMat p *ᵥ (p - zeroCostNonExistenceModel.cost)) k =
      zeroCostNonExistenceModel.logitProb k () p * p k := by
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single k
      (fun j _ hjk ↦ by
        rw [zeroCostNonExistenceModel.omegaMat_apply_of_ne (zeroCost_lambdaDiag_ne hp)
          (by simpa [zeroCostNonExistenceModel_def] using hjk), zero_mul])
      (fun hk ↦ absurd (Finset.mem_univ k) hk), zeroCost_omegaMat_diag hp k]
    simp [zeroCostNonExistenceModel_def]
  rw [hrow, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (zeroCostNonExistenceModel.logitProb_nonneg k () p), abs_of_pos hpk]
  by_cases hle : p k ≤ 5
  · exact (mul_le_of_le_one_left hpk.le
      (zeroCostNonExistenceModel.logitProb_le_one k () p)).trans hle
  · have hgt : 5 < p k := not_le.mp hle
    have hexp_le : zeroCostNonExistenceModel.expUtil k () (p k) ≤ Real.exp (-(p k - 1)) := by
      rw [zeroCostNonExistenceModel.expUtil_of_lt
        (by simp [zeroCostNonExistenceModel_def, ENNReal.ofReal_lt_top])]
      simp only [zeroCostNonExistenceModel_def, simpleLogitModel_w, simpleLogitModel_v, add_zero]
      exact Real.exp_le_exp.mpr (by linarith [(div_le_one hpk).mpr (by linarith : 4 ≤ p k)])
    have hden_ge : 1 ≤ zeroCostNonExistenceModel.denom () p := by
      simpa [zeroCostNonExistenceModel_def] using zeroCostNonExistenceModel.exp_ϑ_le_denom () p
    have hprob_le : zeroCostNonExistenceModel.logitProb k () p ≤ Real.exp (-(p k - 1)) := by
      rw [MixedLogitModel.logitProb_def]
      exact (div_le_self (zeroCostNonExistenceModel.expUtil_nonneg k () (p k)) hden_ge).trans
        hexp_le
    have hx : Real.exp (-(p k - 1)) * p k ≤ 1 := by
      rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _), mul_one]
      linarith [Real.add_one_le_exp (p k - 1)]
    exact ((mul_le_mul_of_nonneg_right hprob_le hpk.le).trans hx).trans (by norm_num)

private lemma zeroCost_choiceProb_div_abs_lambda_le_one {p : Fin 2 → ℝ}
    (hp : p ∈ zeroCostNonExistenceModel.priceDomain) (k : Fin 2) :
    zeroCostNonExistenceModel.choiceProb k p / |zeroCostNonExistenceModel.lambdaDiag p k| ≤ 1 := by
  have hpk : 0 < p k := (zeroCostNonExistenceModel.mem_priceDomain_iff.mp hp k).1
  have hprob : 0 < zeroCostNonExistenceModel.logitProb k () p :=
    zeroCostNonExistenceModel.logitProb_pos_of_mem_activeSet
      (by simp [zeroCostNonExistenceModel_def, ENNReal.ofReal_lt_top])
  rw [zeroCost_lambdaDiag_eq hp k, zeroCostNonExistenceModel_def, simpleLogitModel_choiceProb,
    ← zeroCostNonExistenceModel_def, abs_mul, abs_neg,
    abs_of_pos (by positivity : 0 < 1 + 4 / (p k) ^ 2), abs_of_pos hprob,
    div_le_one (by positivity)]
  exact le_mul_of_one_le_left hprob.le (by linarith [show (0 : ℝ) ≤ 4 / (p k) ^ 2 by positivity])

/-- `zeroCostNonExistenceModel` satisfies `HasComponentwiseWeakLPBound 0`. -/
lemma zeroCostNonExistenceModel_hasComponentwiseWeakLPBound :
    zeroCostNonExistenceModel.HasComponentwiseWeakLPBound 0 := by
  rw [MixedLogitModel.hasComponentwiseWeakLPBound_def]
  refine ⟨zeroCostNonExistenceModel_ςStar, le_rfl, zero_lt_one,
    fun k ε hε ↦ ⟨1 / ε, div_pos zero_lt_one hε, fun p hp hRp ↦ ?_⟩⟩
  have h1 : 1 ≤ (0 + ε) * p k := by rw [zero_add, ← div_le_iff₀' hε]; simpa [one_div] using hRp
  exact (zeroCost_choiceProb_div_abs_lambda_le_one hp k).trans h1

/-- `zeroCostNonExistenceModel` satisfies `HasWeakLPBound 0`. -/
lemma zeroCostNonExistenceModel_hasWeakLPBound :
    zeroCostNonExistenceModel.HasWeakLPBound 0 := by
  rw [MixedLogitModel.hasWeakLPBound_def]
  refine ⟨zeroCostNonExistenceModel_ςStar, le_rfl, zero_lt_one,
    fun ε hε ↦ ⟨1 / ε, div_pos zero_lt_one hε, fun p hp hRp ↦ ?_⟩⟩
  have h1 : 1 ≤ (0 + ε) * ‖p‖ := by rw [zero_add, ← div_le_iff₀' hε]; simpa [one_div] using hRp
  rw [zeroCostNonExistenceModel.inv_lambdaMat_eq_diagonal (zeroCost_lambdaDiag_ne hp),
    pi_norm_le_iff_of_nonneg (by positivity)]
  intro k
  rw [Matrix.mulVec_diagonal, MixedLogitModel.choiceProbVec_apply, Real.norm_eq_abs, abs_mul,
    abs_inv, abs_of_nonneg (zeroCostNonExistenceModel.choiceProb_nonneg k p), inv_mul_eq_div]
  exact (zeroCost_choiceProb_div_abs_lambda_le_one hp k).trans h1

/-- No price vector in `zeroCostNonExistenceModel.priceDomain` is simultaneously stationary. -/
theorem zeroCostNonExistenceModel_not_exists_simultaneouslyStationary :
    ¬ ∃ p ∈ zeroCostNonExistenceModel.priceDomain,
      zeroCostNonExistenceModel.IsSimultaneouslyStationary p := by
  rintro ⟨p, hp, hstat⟩
  rw [MixedLogitModel.isSimultaneouslyStationary_iff] at hstat
  have hk_ge : ∀ k : Fin 2, 3 / 4 ≤ zeroCostNonExistenceModel.logitProb k () p := fun k ↦ by
    have hpk : 0 < p k := (zeroCostNonExistenceModel.mem_priceDomain_iff.mp hp k).1
    let B : ℝ := 1 + ∑ j ∈ Finset.univ.erase k, zeroCostNonExistenceModel.expUtil j () (p j)
    have hB_pos : 0 < B := add_pos_of_pos_of_nonneg zero_lt_one
      (Finset.sum_nonneg fun j _ ↦ zeroCostNonExistenceModel.expUtil_nonneg j () (p j))
    let E : ℝ → ℝ := fun t ↦ Real.exp (-t + 4 / t)
    have hexp : ∀ t : ℝ, zeroCostNonExistenceModel.expUtil k () t = E t := fun t ↦ by
      rw [zeroCostNonExistenceModel.expUtil_of_lt
        (by simp [zeroCostNonExistenceModel_def, ENNReal.ofReal_lt_top])]
      simp [zeroCostNonExistenceModel_def, E]
    have hden_upd : ∀ t : ℝ, zeroCostNonExistenceModel.denom () (Function.update p k t) =
        B + E t := fun t ↦ by
      rw [MixedLogitModel.denom_def,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ k), Function.update_self]
      have hrest : (∑ j ∈ Finset.univ.erase k,
          zeroCostNonExistenceModel.expUtil j () (Function.update p k t j)) =
          ∑ j ∈ Finset.univ.erase k, zeroCostNonExistenceModel.expUtil j () (p j) :=
        Finset.sum_congr rfl fun j hj ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      have hϑ : Real.exp (zeroCostNonExistenceModel.ϑ ()) = 1 := by
        simp [zeroCostNonExistenceModel_def]
      rw [hrest, hϑ, hexp t]; dsimp [B]; ring
    have hprof : (fun t : ℝ ↦ zeroCostNonExistenceModel.profit k (Function.update p k t)) =
        fun t : ℝ ↦ (E t / (B + E t)) * t := funext fun t ↦ by
      rw [MixedLogitModel.profit_def, Finset.sum_eq_single k
        (fun j _ hjk ↦ by simp [zeroCostNonExistenceModel_def, hjk])
        (fun hk ↦ absurd (Finset.mem_univ k) hk)]
      simp only [zeroCostNonExistenceModel_def, simpleLogitModel_firm, id_eq, ↓reduceIte,
        simpleLogitModel_choiceProb, simpleLogitModel_cost, sub_zero, Function.update_self]
      rw [← zeroCostNonExistenceModel_def, MixedLogitModel.logitProb_def, hden_upd t,
        Function.update_self, hexp t]
    let c : ℝ := 1 + 4 / (p k) ^ 2
    have hE_der : HasDerivAt E (E (p k) * (-c)) (p k) := by
      convert (zeroCost_hasDerivAt hpk).exp using 1; dsimp [c]; ring
    have hD_pos : 0 < B + E (p k) := add_pos hB_pos (Real.exp_pos _)
    have hquot : HasDerivAt (fun t ↦ E t / (B + E t))
        ((-c * E (p k) * B) / (B + E (p k)) ^ 2) (p k) := by
      convert hE_der.div (hE_der.const_add B) hD_pos.ne' using 1; ring
    have hprod : HasDerivAt (fun t ↦ (E t / (B + E t)) * t)
        (((-c * E (p k) * B) / (B + E (p k)) ^ 2) * p k + E (p k) / (B + E (p k))) (p k) := by
      convert hquot.mul (hasDerivAt_id (p k)) using 1 <;> [rfl; (dsimp only [id_eq]; ring)]
    have hgrad0 : partialDeriv (zeroCostNonExistenceModel.profit k) k p = 0 := by
      simpa [zeroCostNonExistenceModel_def] using congrFun hstat k
    rw [partialDeriv_def, hprof, hprod.deriv] at hgrad0
    have hPk_eq : zeroCostNonExistenceModel.logitProb k () p = E (p k) / (B + E (p k)) := by
      have hup : Function.update p k (p k) = p := Function.update_eq_self k p
      rw [← hup, MixedLogitModel.logitProb_def, hden_upd (p k), Function.update_self, hexp (p k)]
    have h1_sub : 1 - zeroCostNonExistenceModel.logitProb k () p = B / (B + E (p k)) := by
      rw [hPk_eq]; field_simp [hD_pos.ne']; ring
    have hfoc : c * p k * (1 - zeroCostNonExistenceModel.logitProb k () p) = 1 := by
      rw [h1_sub]
      have hrew : ((-c * E (p k) * B) / (B + E (p k)) ^ 2) * p k + E (p k) / (B + E (p k)) =
          (E (p k) / (B + E (p k))) * (1 - c * p k * (B / (B + E (p k)))) := by
        field_simp [hD_pos.ne']; ring
      rw [hrew] at hgrad0
      rcases mul_eq_zero.mp hgrad0 with h1 | h2
      · exact absurd h1 (div_pos (Real.exp_pos _) hD_pos).ne'
      · linarith
    have hc_ge : 4 ≤ c * p k := by
      rw [show c * p k = ((p k) ^ 2 + 4) / p k by dsimp [c]; field_simp [hpk.ne'],
        le_div_iff₀ hpk]
      nlinarith [sq_nonneg (p k - 2)]
    have h4_le : 4 * (1 - zeroCostNonExistenceModel.logitProb k () p) ≤ 1 :=
      (mul_le_mul_of_nonneg_right hc_ge
        (sub_nonneg.mpr (zeroCostNonExistenceModel.logitProb_le_one k () p))).trans_eq hfoc
    linarith
  have hsum := zeroCostNonExistenceModel.sum_logitProb_lt_one () p
  rw [Fin.sum_univ_two] at hsum
  linarith [hk_ge 0, hk_ge 1]

end Counterexample8

end Papers.arxiv_1012_5836
