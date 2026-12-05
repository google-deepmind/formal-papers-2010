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

public import Papers.arxiv_1012_5836.Model

import Papers.arxiv_1012_5836.Counterexamples
import Papers.arxiv_1012_5836.JacobianNonsingularity
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Discrete Counterexample Model for Lemma `EventuallyPointsOutward` in arXiv:1012.5836v1

Construction and standing regularity/tail proofs for the discrete mixed-logit model
`Papers.arxiv_1012_5836.weakLPNonOutwardModel` over `ℕ`, used in
`Papers/arxiv_1012_5836/AsymptoticCounterexamples.lean` to show that normwise
`HasWeakLPBound (1 / 2)` together with `HasBoundedOmegaProducts` does not imply componentwise
outward pointing `EventuallyPointsOutward`.

## Main declarations
- `Papers.arxiv_1012_5836.natMeasure`
- `Papers.arxiv_1012_5836.weakLPR`, `weakLPB`, `weakLPAlpha`, `weakLPF`, `weakLPWgt`
- `Papers.arxiv_1012_5836.weakLPNonOutwardModel`
- `Papers.arxiv_1012_5836.weakLPNonOutwardModel_isMixedLogitUtility`
- `Papers.arxiv_1012_5836.weakLPNonOutwardModel_hasStrictlyNegUtilityDeriv`
- `Papers.arxiv_1012_5836.weakLPNonOutwardModel_hasLeibnizRuleCondition`
- `Papers.arxiv_1012_5836.weakLPNonOutwardModel_hasVanishingProfitsTail`
- `Papers.arxiv_1012_5836.weakLPNonOutwardModel_hasBoundedProfitsAssump`

## Source correspondence
- `framework.tex` (lines 1039–1085, Lemma `EventuallyPointsOutward`)
  and `extendednummethods.tex` (lines 197–208, `BoundedAssumption2`).
-/

public section

namespace Papers.arxiv_1012_5836

open Filter MeasureTheory Set
open scoped ENNReal Topology

section NatMeasureHelpers

/-- Counting measure on `ℕ` weighted by `wgt`. -/
noncomputable def natMeasure (wgt : ℕ → ℝ) : MeasureTheory.Measure ℕ :=
  MeasureTheory.Measure.sum (fun n ↦ ENNReal.ofReal (wgt n) • MeasureTheory.Measure.dirac n)

lemma natMeasure_def (wgt : ℕ → ℝ) :
    natMeasure wgt =
      MeasureTheory.Measure.sum (fun n ↦ ENNReal.ofReal (wgt n) • MeasureTheory.Measure.dirac n) :=
  by rfl

private lemma hasSum_one_sub_tail {f : ℕ → ℝ} (hf : Summable (fun k ↦ f (k + 1))) :
    HasSum (fun n : ℕ ↦ if n = 0 then 1 - ∑' k : ℕ, f (k + 1) else f n) 1 := by
  refine (hasSum_nat_add_iff' 1).mp ?_; simpa [sub_sub_cancel] using hf.hasSum

lemma integral_natMeasure {wgt : ℕ → ℝ} (hw : ∀ n, 0 ≤ wgt n) (f : ℕ → ℝ) :
    ∫ n, f n ∂(natMeasure wgt) = ∑' n : ℕ, wgt n * f n := by
  rw [natMeasure, MeasureTheory.integral_sum_dirac (fun _ ↦ ENNReal.ofReal_ne_top)]
  exact tsum_congr fun n ↦ by rw [ENNReal.toReal_ofReal (hw n), smul_eq_mul]

private lemma essSup_natMeasure_top {wgt : ℕ → ℝ} (hw : ∀ n, 0 < wgt n) :
    essSup (fun _ : ℕ ↦ (⊤ : ℝ≥0∞)) (natMeasure wgt) = ⊤ := by
  classical
  refine le_antisymm (essSup_le_of_ae_le _ (Filter.Eventually.of_forall fun _ ↦ le_top)) ?_
  by_contra hlt
  have hpos : 0 < natMeasure wgt {0} := by
    rw [natMeasure, MeasureTheory.Measure.sum_apply _ MeasurableSet.of_discrete]
    exact lt_of_lt_of_le (by simp [hw 0]) (le_tsum (fun i ↦ (ENNReal.ofReal (wgt i) •
      MeasureTheory.Measure.dirac i) ({0} : Set ℕ)) 0)
  have hle : natMeasure wgt {0} ≤ natMeasure wgt {n : ℕ | essSup (fun _ : ℕ ↦ (⊤ : ℝ≥0∞))
      (natMeasure wgt) < (⊤ : ℝ≥0∞)} :=
    MeasureTheory.measure_mono fun _ _ ↦ not_le.mp hlt
  exact hpos.ne' (le_bot_iff.mp (hle.trans_eq
    (meas_essSup_lt (f := fun _ : ℕ ↦ (⊤ : ℝ≥0∞)) (μ := natMeasure wgt))))

private lemma natMeasure_toReal_set {wgt : ℕ → ℝ} (hw : ∀ n, 0 ≤ wgt n) (hsum : Summable wgt)
    (s : Set ℕ) : (natMeasure wgt s).toReal = ∑' n : ℕ, s.indicator wgt n := by
  classical
  have hs : Summable (s.indicator wgt) := hsum.of_nonneg_of_le
    (fun n ↦ Set.indicator_nonneg (fun _ _ ↦ hw _) _)
    (fun n ↦ by rw [Set.indicator_apply]; split_ifs <;> linarith [hw n])
  rw [natMeasure, MeasureTheory.Measure.sum_apply _ MeasurableSet.of_discrete,
    show (∑' n : ℕ, (ENNReal.ofReal (wgt n) • MeasureTheory.Measure.dirac n) s) =
      ENNReal.ofReal (∑' n : ℕ, s.indicator wgt n) from by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun n ↦ Set.indicator_nonneg (fun _ _ ↦ hw _) _) hs]
      refine tsum_congr fun n ↦ ?_
      rw [smul_apply, smul_eq_mul, MeasureTheory.Measure.dirac_apply' _ MeasurableSet.of_discrete,
        Set.indicator_apply, Set.indicator_apply]; split_ifs <;> simp,
    ENNReal.toReal_ofReal (tsum_nonneg fun n ↦ Set.indicator_nonneg (fun _ _ ↦ hw _) _)]

private lemma summable_ite_left {f : ℕ → ℝ} (hf : Summable f) (hf0 : ∀ k, 0 ≤ f k)
    (P : ℕ → Prop) [DecidablePred P] :
    Summable (fun k ↦ if P k then f k else 0) :=
  hf.of_nonneg_of_le (fun k ↦ by by_cases h : P k <;> simp [h, hf0 k])
    (fun k ↦ by by_cases h : P k <;> simp [h, hf0 k])

private lemma tendsto_p_mul_tail_zero {wgt pBar : ℕ → ℝ} (hw : ∀ n, 0 ≤ wgt n)
    (hsum : Summable wgt) (hpBar : ∀ n, 0 ≤ pBar n)
    (hbound : Summable (fun n : ℕ ↦ wgt n * pBar n)) :
    Filter.Tendsto (fun p : ℝ ↦ p * (natMeasure wgt {n : ℕ | p < pBar n}).toReal)
      Filter.atTop (nhds 0) := by
  have htann : Filter.Tendsto (fun p : ℝ ↦ ∑' n : ℕ, if p < pBar n then wgt n * pBar n else 0)
      Filter.atTop (nhds (∑' _ : ℕ, (0 : ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence hbound (fun n ↦ ?_) ?_
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (pBar n)] with p hp; simp [not_lt.mpr hp]
    · filter_upwards with p n; split_ifs with hlt
      · rw [Real.norm_of_nonneg (mul_nonneg (hw n) (hpBar n))]
      · rw [norm_zero]; exact mul_nonneg (hw n) (hpBar n)
  rw [tsum_zero] at htann
  refine squeeze_zero' (Filter.eventually_atTop.mpr ⟨0, fun p hp ↦
      mul_nonneg hp ENNReal.toReal_nonneg⟩) (Filter.eventually_atTop.mpr ⟨0, fun p _ ↦ ?_⟩) htann
  rw [natMeasure_toReal_set hw hsum, ← tsum_mul_left]
  have hs1 : Summable (fun n ↦ p * ({n : ℕ | p < pBar n}.indicator wgt n)) :=
    (hsum.of_nonneg_of_le (fun n ↦ Set.indicator_nonneg (fun _ _ ↦ hw _) _)
      (fun n ↦ by rw [Set.indicator_apply]; split_ifs <;> linarith [hw n])).mul_left p
  have hs2 := summable_ite_left hbound (fun n ↦ mul_nonneg (hw n) (hpBar n)) (fun n ↦ p < pBar n)
  refine hs1.tsum_le_tsum (fun n ↦ ?_) hs2
  by_cases hlt : p < pBar n
  · simp only [Set.indicator_apply, Set.mem_ofPred_eq, hlt, ↓reduceIte]
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left hlt.le (hw n)
  · simp only [Set.indicator_apply, Set.mem_ofPred_eq, hlt, ↓reduceIte, mul_zero, le_refl]

private lemma isMixedLogitUtility_nat_top {J F : ℕ} {m : MixedLogitModel ℕ J F}
    (hς : ∀ n : ℕ, m.ς n = ⊤)
    (hw : ∀ j (n : ℕ), ContDiffOn ℝ 1 (m.w j n) {p : ℝ | 0 < p} ∧
      StrictAntiOn (m.w j n) {p : ℝ | 0 < p} ∧
      Filter.Tendsto (m.w j n) Filter.atTop Filter.atBot) :
    m.IsMixedLogitUtility := by
  rw [MixedLogitModel.isMixedLogitUtility_def]
  refine ⟨fun _ ↦ MeasurableSet.of_discrete, fun j ↦
    ⟨fun _ ↦ (measurable_of_countable _).aestronglyMeasurable,
      Filter.Eventually.of_forall fun n ↦ ?_⟩⟩
  rw [hς n, show {p : ℝ | 0 < p ∧ ENNReal.ofReal p < ⊤} = {p : ℝ | 0 < p} from by
    ext p; simp [ENNReal.ofReal_lt_top]]
  exact ⟨(hw j n).1, (hw j n).2.1, fun _ ↦ (hw j n).2.2, fun hne ↦ absurd rfl (hς n ▸ hne)⟩

private lemma fin2_cases (j : Fin 2) : j = 0 ∨ j = 1 := by fin_cases j <;> [left; right] <;> rfl

lemma tsum_setIntegral_natMeasure {wgt : ℕ → ℝ} (hw : ∀ n, 0 ≤ wgt n)
    {s : Set ℕ} {f : ℕ → ℝ} :
    ∫ n in s, f n ∂(natMeasure wgt) = ∑' n : ℕ, s.indicator (fun k ↦ wgt k * f k) n := by
  classical
  rw [← MeasureTheory.integral_indicator (MeasurableSet.of_discrete (s := s)),
    integral_natMeasure hw]
  exact tsum_congr fun n ↦ by rw [Set.indicator_apply, Set.indicator_apply]; split_ifs <;> simp

end NatMeasureHelpers

/-! ## Discrete Counterexample Model for Lemma `EventuallyPointsOutward` -/

section WeakLPModel

/-- Scale parameter `R_n = 4^{n^2}` for the discrete counterexample to `EventuallyPointsOutward`. -/
noncomputable def weakLPR (n : ℕ) : ℝ := (4 : ℝ) ^ (n ^ 2)
/-- Price upper endpoint `B_n = 20 * R_n` for atom `n`. -/
noncomputable def weakLPB (n : ℕ) : ℝ := 20 * weakLPR n
/-- Price slope `α_n = 1 / (4 * R_n)` for atom `n`. -/
noncomputable def weakLPAlpha (n : ℕ) : ℝ := 1 / (4 * weakLPR n)
/-- Atom mass prefactor `f_n` ensuring summability and vanishing profits tail. -/
noncomputable def weakLPF (n : ℕ) : ℝ :=
  1 / ((2 : ℝ) ^ (n + 2) * (1 + 40 * weakLPR n) ^ 5)

lemma weakLPR_def : weakLPR = fun n : ℕ ↦ (4 : ℝ) ^ (n ^ 2) := by rfl
lemma weakLPR_apply (n : ℕ) : weakLPR n = (4 : ℝ) ^ (n ^ 2) := by rfl
lemma weakLPB_def : weakLPB = fun n : ℕ ↦ 20 * weakLPR n := by rfl
lemma weakLPB_apply (n : ℕ) : weakLPB n = 20 * weakLPR n := by rfl
lemma weakLPAlpha_def : weakLPAlpha = fun n : ℕ ↦ 1 / (4 * weakLPR n) := by rfl
lemma weakLPAlpha_apply (n : ℕ) : weakLPAlpha n = 1 / (4 * weakLPR n) := by rfl
lemma weakLPF_def : weakLPF = fun n : ℕ ↦ 1 / ((2 : ℝ) ^ (n + 2) * (1 + 40 * weakLPR n) ^ 5) := by
  rfl
lemma weakLPF_apply (n : ℕ) : weakLPF n = 1 / ((2 : ℝ) ^ (n + 2) * (1 + 40 * weakLPR n) ^ 5) := by
  rfl

lemma weakLPR_ge_one (n : ℕ) : 1 ≤ weakLPR n := by
  rw [weakLPR]; exact one_le_pow₀ (by norm_num)
lemma weakLPR_pos (n : ℕ) : 0 < weakLPR n := lt_of_lt_of_le zero_lt_one (weakLPR_ge_one n)
lemma weakLPAlpha_pos (n : ℕ) : 0 < weakLPAlpha n := by
  rw [weakLPAlpha]; positivity [weakLPR_pos n]
lemma weakLPF_pos (n : ℕ) : 0 < weakLPF n := by rw [weakLPF]; positivity [weakLPR_pos n]

lemma weakLPF_le_inv_two_pow (n : ℕ) : weakLPF n ≤ (2 : ℝ)⁻¹ ^ (n + 2) := by
  rw [weakLPF, one_div, inv_pow, mul_inv]
  exact mul_le_of_le_one_right (by positivity)
    (inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [weakLPR_pos n])))

lemma summable_weakLPF_succ : Summable (fun k : ℕ ↦ weakLPF (k + 1)) :=
  ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (2 : ℝ)⁻¹ < 1)).comp_injective
    (fun _ _ h ↦ by omega)).of_nonneg_of_le (fun k ↦ (weakLPF_pos (k + 1)).le)
    (fun k ↦ weakLPF_le_inv_two_pow (k + 1))

lemma hasSum_inv_two_pow_add_three :
    HasSum (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ (k + 3)) (1 / 4) := by
  have h0 := (hasSum_geometric_of_lt_one (by norm_num) (by norm_num : (2 : ℝ)⁻¹ < 1)).mul_left
    ((2 : ℝ)⁻¹ ^ 3)
  convert h0 using 1 <;> [ext k; skip] <;> [rw [pow_add, mul_comm]; norm_num]

lemma tsum_weakLPF_succ_le : ∑' k : ℕ, weakLPF (k + 1) ≤ 1 / 4 :=
  summable_weakLPF_succ.tsum_le_tsum (fun k ↦ weakLPF_le_inv_two_pow (k + 1))
    hasSum_inv_two_pow_add_three.summable |>.trans_eq hasSum_inv_two_pow_add_three.tsum_eq

/-- Probability weights `wgt(n)` summing to `1` for `weakLPNonOutwardModel`. -/
noncomputable def weakLPWgt (n : ℕ) : ℝ :=
  if n = 0 then 1 - ∑' k : ℕ, weakLPF (k + 1) else weakLPF n

lemma weakLPWgt_def :
    weakLPWgt = fun n : ℕ ↦ if n = 0 then 1 - ∑' k : ℕ, weakLPF (k + 1) else weakLPF n := by rfl
lemma weakLPWgt_zero : weakLPWgt 0 = 1 - ∑' k : ℕ, weakLPF (k + 1) := by rfl
lemma weakLPWgt_succ (k : ℕ) : weakLPWgt (k + 1) = weakLPF (k + 1) := by rfl

lemma weakLPWgt_zero_ge : (3 / 4 : ℝ) ≤ weakLPWgt 0 := by
  simp only [weakLPWgt, ↓reduceIte]; linarith [tsum_weakLPF_succ_le]

lemma weakLPWgt_pos (n : ℕ) : 0 < weakLPWgt n := by
  cases n with
  | zero => exact lt_of_lt_of_le (by norm_num) weakLPWgt_zero_ge
  | succ k => simpa [weakLPWgt] using weakLPF_pos (k + 1)

lemma weakLPWgt_hasSum : HasSum weakLPWgt 1 := hasSum_one_sub_tail summable_weakLPF_succ

/-- Mixed-logit model on `Θ = ℕ` with `2` single-product firms, `ς = ⊤`, and vanishing profits
tail, satisfying `HasBoundedOmegaProducts` and normwise `HasWeakLPBound (1 / 2)` while failing
componentwise outward pointing `EventuallyPointsOutward`. -/
noncomputable def weakLPNonOutwardModel : MixedLogitModel ℕ 2 2 where
  μ := natMeasure weakLPWgt
  isProbabilityMeasure :=
    isProbabilityMeasure_sum_dirac_ofReal (fun n ↦ (weakLPWgt_pos n).le) weakLPWgt_hasSum
  firm := id
  cost := fun _ ↦ 0
  cost_nonneg := fun _ ↦ le_rfl
  w := fun j n p ↦
    if n = 0 then (if j = 0 then -p else -2 * Real.log (1 + p))
    else (if j = 0 then -weakLPAlpha n * p else -p)
  v := fun j n ↦
    if n = 0 then 0 else (if j = 0 then -Real.log (weakLPR n) else weakLPB n)
  ϑ := fun _ ↦ 0
  ς := fun _ ↦ ⊤
  ς_pos := Filter.Eventually.of_forall fun _ ↦ bot_lt_top

lemma weakLP_μ : weakLPNonOutwardModel.μ = natMeasure weakLPWgt := by rfl
lemma weakLP_firm (j : Fin 2) : weakLPNonOutwardModel.firm j = j := by rfl
lemma weakLP_cost : weakLPNonOutwardModel.cost = 0 := by rfl
lemma weakLP_ϑ (n : ℕ) : weakLPNonOutwardModel.ϑ n = 0 := by rfl
lemma weakLP_ς (n : ℕ) : weakLPNonOutwardModel.ς n = ⊤ := by rfl
lemma weakLP_ςStar : weakLPNonOutwardModel.ςStar = ⊤ := by
  rw [MixedLogitModel.ςStar_def, weakLP_μ]; exact essSup_natMeasure_top weakLPWgt_pos
lemma weakLP_mem_priceDomain_iff {p : Fin 2 → ℝ} :
    p ∈ weakLPNonOutwardModel.priceDomain ↔ ∀ j : Fin 2, 0 < p j := by
  simp [MixedLogitModel.mem_priceDomain_iff, weakLP_ςStar, ENNReal.ofReal_lt_top]
lemma weakLP_w_eq_0_0 : weakLPNonOutwardModel.w 0 0 = fun x : ℝ ↦ -x := by rfl
lemma weakLP_w_eq_1_0 :
    weakLPNonOutwardModel.w 1 0 = fun x : ℝ ↦ -2 * Real.log (1 + x) := by rfl
lemma weakLP_w_eq_0_succ (k : ℕ) :
    weakLPNonOutwardModel.w 0 (k + 1) = fun x : ℝ ↦ -weakLPAlpha (k + 1) * x := by rfl
lemma weakLP_w_eq_1_succ (k : ℕ) :
    weakLPNonOutwardModel.w 1 (k + 1) = fun x : ℝ ↦ -x := by rfl
lemma weakLP_v_zero (j : Fin 2) : weakLPNonOutwardModel.v j 0 = 0 := by rfl
lemma weakLP_v_0_succ (k : ℕ) :
    weakLPNonOutwardModel.v 0 (k + 1) = -Real.log (weakLPR (k + 1)) := by rfl
lemma weakLP_v_1_succ (k : ℕ) :
    weakLPNonOutwardModel.v 1 (k + 1) = weakLPB (k + 1) := by rfl

lemma weakLP_w_deriv (j : Fin 2) (n : ℕ) {p : ℝ} (hp : 0 < p) :
    deriv (weakLPNonOutwardModel.w j n) p =
      if n = 0 then (if j = 0 then -1 else -2 / (1 + p))
      else (if j = 0 then -weakLPAlpha n else -1) := by
  cases n with
  | zero =>
    rcases fin2_cases j with rfl | rfl
    · rw [weakLP_w_eq_0_0]; simp [(hasDerivAt_neg p).deriv]
    · rw [weakLP_w_eq_1_0]
      have h1 : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 p := by
        convert (hasDerivAt_const p (1 : ℝ)).add (hasDerivAt_id p) using 1 <;> [ext x; skip] <;>
          simp
      have hd : HasDerivAt (fun x : ℝ ↦ -2 * Real.log (1 + x)) (-2 / (1 + p)) p := by
        convert (h1.log (by linarith)).const_mul (-2 : ℝ) using 1; ring
      exact hd.deriv
  | succ k =>
    rcases fin2_cases j with rfl | rfl
    · rw [weakLP_w_eq_0_succ]
      have hd := ((hasDerivAt_id p).const_mul (-weakLPAlpha (k + 1))).deriv
      dsimp only [id_eq] at hd; rw [mul_one] at hd; rw [hd]; simp
    · rw [weakLP_w_eq_1_succ]; simp [(hasDerivAt_neg p).deriv]

/-- `weakLPNonOutwardModel` satisfies `IsMixedLogitUtility`. -/
lemma weakLPNonOutwardModel_isMixedLogitUtility :
    weakLPNonOutwardModel.IsMixedLogitUtility := by
  refine isMixedLogitUtility_nat_top weakLP_ς fun j n ↦ ?_
  cases n with
  | zero =>
    rcases fin2_cases j with rfl | rfl
    · rw [weakLP_w_eq_0_0]
      exact ⟨contDiff_neg.contDiffOn, fun _ _ _ _ hxy ↦ neg_lt_neg hxy, tendsto_neg_atTop_atBot⟩
    · rw [weakLP_w_eq_1_0]
      refine ⟨ContDiffOn.const_smul (-2 : ℝ)
          (((contDiff_const.add contDiff_id).contDiffOn).log fun x hx ↦ by
            have hx0 : 0 < x := hx; change 1 + x ≠ 0; linarith),
        fun x hx y _ hxy ↦ by
          have hx0 : 0 < x := hx
          have hlog := Real.log_lt_log (by linarith) (by linarith : 1 + x < 1 + y)
          linarith,
        Filter.Tendsto.const_mul_atTop_of_neg (by norm_num)
          (Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_left atTop 1 tendsto_id))⟩
  | succ k =>
    rcases fin2_cases j with rfl | rfl
    · rw [weakLP_w_eq_0_succ]
      refine ⟨(contDiff_const.mul contDiff_id).contDiffOn,
        fun _ _ _ _ hxy ↦ mul_lt_mul_of_neg_left hxy (neg_lt_zero.mpr (weakLPAlpha_pos (k + 1))),
        Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr (weakLPAlpha_pos (k + 1)))
          tendsto_id⟩
    · rw [weakLP_w_eq_1_succ]
      exact ⟨contDiff_neg.contDiffOn, fun _ _ _ _ hxy ↦ neg_lt_neg hxy, tendsto_neg_atTop_atBot⟩

/-- `weakLPNonOutwardModel` has strictly negative utility price derivatives. -/
lemma weakLPNonOutwardModel_hasStrictlyNegUtilityDeriv :
    weakLPNonOutwardModel.HasStrictlyNegUtilityDeriv := by
  rw [MixedLogitModel.hasStrictlyNegUtilityDeriv_def]
  intro j; refine Filter.Eventually.of_forall fun n p hp _ ↦ ?_
  rw [weakLP_w_deriv j n hp]
  cases n with
  | zero =>
    rcases fin2_cases j with rfl | rfl
    · norm_num
    · exact div_neg_of_neg_of_pos (by norm_num) (by linarith)
  | succ k =>
    rcases fin2_cases j with rfl | rfl
    · exact neg_lt_zero.mpr (weakLPAlpha_pos (k + 1))
    · norm_num

/-- `weakLPNonOutwardModel` satisfies `HasLeibnizRuleCondition`. -/
lemma weakLPNonOutwardModel_hasLeibnizRuleCondition :
    weakLPNonOutwardModel.HasLeibnizRuleCondition := by
  rw [MixedLogitModel.hasLeibnizRuleCondition_def]; intro k
  have hpsi : ∀ n {q : ℝ}, 0 < q → weakLPNonOutwardModel.psiDom k n q =
      |deriv (weakLPNonOutwardModel.w k n) q| *
        (weakLPNonOutwardModel.expUtil k n q / (1 + weakLPNonOutwardModel.expUtil k n q)) :=
    fun n q _ ↦ by
      rw [weakLPNonOutwardModel.psiDom_of_lt (by rw [weakLP_ς]; exact ENNReal.ofReal_lt_top),
        weakLP_ϑ, Real.exp_zero]
  refine ⟨Filter.Eventually.of_forall fun n ↦ ?_, fun _ _ _ ↦ ?_⟩
  · have heq : Set.EqOn (weakLPNonOutwardModel.psiDom k n)
        (fun q ↦ (if n = 0 then (if k = 0 then 1 else 2 / (1 + q))
          else (if k = 0 then weakLPAlpha n else 1)) *
          (Real.exp (weakLPNonOutwardModel.w k n q + weakLPNonOutwardModel.v k n) /
            (1 + Real.exp (weakLPNonOutwardModel.w k n q + weakLPNonOutwardModel.v k n))))
        {q : ℝ | 0 < q ∧ ENNReal.ofReal q < weakLPNonOutwardModel.ςStar} := by
      intro q hq
      rw [hpsi n hq.1, weakLPNonOutwardModel.expUtil_of_lt
        (by rw [weakLP_ς]; exact ENNReal.ofReal_lt_top), weakLP_w_deriv k n hq.1]
      congr 1
      cases n with
      | zero => rcases fin2_cases k with rfl | rfl <;>
          [norm_num; simp [abs_div, abs_of_pos (show 0 < 1 + q by linarith [hq.1])]]
      | succ m => rcases fin2_cases k with rfl | rfl <;>
          [simp [abs_of_pos (weakLPAlpha_pos (m + 1))]; norm_num]
    refine ContinuousOn.congr ?_ heq
    have hw_all : ContDiffOn ℝ 1 (weakLPNonOutwardModel.w k n) {q : ℝ | 0 < q} := by
      cases n with
      | zero =>
        rcases fin2_cases k with rfl | rfl
        · rw [weakLP_w_eq_0_0]; exact contDiff_neg.contDiffOn
        · rw [weakLP_w_eq_1_0]
          exact ContDiffOn.const_smul (-2 : ℝ)
            (((contDiff_const.add contDiff_id).contDiffOn).log fun x hx ↦ by
              have hx0 : 0 < x := hx; change 1 + x ≠ 0; linarith)
      | succ m =>
        rcases fin2_cases k with rfl | rfl
        · rw [weakLP_w_eq_0_succ]; exact (contDiff_const.mul contDiff_id).contDiffOn
        · rw [weakLP_w_eq_1_succ]; exact contDiff_neg.contDiffOn
    have hexp_cont : ContinuousOn
        (fun q ↦ Real.exp (weakLPNonOutwardModel.w k n q + weakLPNonOutwardModel.v k n))
        {q : ℝ | 0 < q ∧ ENNReal.ofReal q < weakLPNonOutwardModel.ςStar} :=
      Real.continuous_exp.comp_continuousOn
        ((hw_all.continuousOn.mono fun q (hq : q ∈ {x : ℝ | 0 < x ∧ _}) ↦ hq.1).add
          continuousOn_const)
    have hcoeff : ContinuousOn (fun q : ℝ ↦
        if n = 0 then (if k = 0 then 1 else 2 / (1 + q))
        else (if k = 0 then weakLPAlpha n else 1))
        {q : ℝ | 0 < q ∧ ENNReal.ofReal q < weakLPNonOutwardModel.ςStar} := by
      cases n with
      | zero =>
        rcases fin2_cases k with rfl | rfl
        · simp [continuousOn_const]
        · exact continuousOn_const.div (continuousOn_const.add continuousOn_id)
            fun q (hq : 0 < q ∧ _) ↦ by change 1 + q ≠ 0; linarith [hq.1]
      | succ m => rcases fin2_cases k with rfl | rfl <;> simp [continuousOn_const]
    exact hcoeff.mul (hexp_cont.div (continuousOn_const.add hexp_cont)
      fun q _ ↦ (add_pos zero_lt_one (Real.exp_pos _)).ne')
  · refine ⟨fun _ ↦ 2, 1, zero_lt_one, MeasureTheory.integrable_const _,
      fun _ ↦ by norm_num, Filter.Eventually.of_forall fun n q hq _ _ ↦ ?_⟩
    rw [hpsi n hq]
    have hder_le : |deriv (weakLPNonOutwardModel.w k n) q| ≤ 2 := by
      rw [weakLP_w_deriv k n hq]
      cases n with
      | zero =>
        rcases fin2_cases k with rfl | rfl
        · norm_num
        · simp only [↓reduceIte, Fin.reduceEq, abs_div, abs_neg, abs_two, abs_of_pos
            (show 0 < 1 + q by linarith)]
          exact div_le_self (by norm_num) (by linarith)
      | succ m =>
        rcases fin2_cases k with rfl | rfl
        · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, abs_neg,
            abs_of_pos (weakLPAlpha_pos (m + 1))]
          rw [weakLPAlpha]
          exact ((div_le_one (by positivity [weakLPR_pos (m + 1)])).mpr
            (by linarith [weakLPR_ge_one (m + 1)])).trans (by norm_num)
        · norm_num
    have hrat : weakLPNonOutwardModel.expUtil k n q /
        (1 + weakLPNonOutwardModel.expUtil k n q) ≤ 1 :=
      (div_le_one (add_pos_of_pos_of_nonneg zero_lt_one
        (weakLPNonOutwardModel.expUtil_nonneg k n q))).mpr
        (by linarith [weakLPNonOutwardModel.expUtil_nonneg k n q])
    exact (mul_le_of_le_one_right (abs_nonneg _) hrat).trans hder_le

/-- `weakLPNonOutwardModel` satisfies `HasVanishingProfitsTail`. -/
lemma weakLPNonOutwardModel_hasVanishingProfitsTail :
    weakLPNonOutwardModel.HasVanishingProfitsTail := by
  rw [MixedLogitModel.hasVanishingProfitsTail_def]; intro j
  let pBar : ℕ → ℝ := fun n ↦ (12 * weakLPR n) ^ 2
  refine ⟨fun _ ↦ 3 / 2, pBar, measurable_of_countable _, fun _ ↦ by norm_num,
    fun n ↦ by dsimp [pBar]; positivity [weakLPR_pos n], fun _ ↦ ?_,
    fun hne ↦ absurd weakLP_ςStar hne, Filter.Eventually.of_forall fun n p hpBar hp _ ↦ ?_⟩
  · have hsucc : Summable (fun k : ℕ ↦ weakLPWgt (k + 1) * pBar (k + 1)) := by
      refine hasSum_inv_two_pow_add_three.summable.of_nonneg_of_le
        (fun k ↦ mul_nonneg (weakLPWgt_pos _).le
          (by dsimp [pBar]; positivity [weakLPR_pos (k + 1)])) fun k ↦ ?_
      have hr : 1 ≤ weakLPR (k + 1) := weakLPR_ge_one (k + 1)
      have hden : (144 : ℝ) * (weakLPR (k + 1)) ^ 2 ≤ (1 + 40 * weakLPR (k + 1)) ^ 5 := by
        have h1 : 40 * weakLPR (k + 1) ≤ 1 + 40 * weakLPR (k + 1) := by linarith
        have hpow : (40 * weakLPR (k + 1)) ^ 2 ≤ (1 + 40 * weakLPR (k + 1)) ^ 2 :=
          pow_le_pow_left₀ (by positivity [weakLPR_pos (k + 1)]) h1 2
        have hpow5 : (1 + 40 * weakLPR (k + 1)) ^ 2 ≤ (1 + 40 * weakLPR (k + 1)) ^ 5 :=
          pow_le_pow_right₀ (by linarith) (by norm_num)
        nlinarith [sq_nonneg (weakLPR (k + 1))]
      have hp5 : 0 < (1 + 40 * weakLPR (k + 1)) ^ 5 := by positivity [weakLPR_pos (k + 1)]
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ (k + 3) := by positivity
      calc weakLPWgt (k + 1) * pBar (k + 1)
          = ((144 : ℝ) * (weakLPR (k + 1)) ^ 2) /
              ((2 : ℝ) ^ (k + 3) * (1 + 40 * weakLPR (k + 1)) ^ 5) := by
            rw [weakLPWgt_succ, weakLPF]; dsimp [pBar]; ring
        _ ≤ (1 + 40 * weakLPR (k + 1)) ^ 5 /
              ((2 : ℝ) ^ (k + 3) * (1 + 40 * weakLPR (k + 1)) ^ 5) :=
            div_le_div_of_nonneg_right hden (by positivity)
        _ = (2 : ℝ)⁻¹ ^ (k + 3) := by rw [inv_pow]; field_simp [h2pos.ne', hp5.ne']
    have hsum : Summable (fun n ↦ weakLPWgt n * pBar n) := (summable_nat_add_iff 1).mp hsucc
    rw [weakLP_μ]
    exact tendsto_p_mul_tail_zero (fun n ↦ (weakLPWgt_pos n).le) weakLPWgt_hasSum.summable
      (fun n ↦ by dsimp [pBar]; positivity [weakLPR_pos n]) hsum
  · rw [weakLP_ϑ, add_zero]
    have hlogp : (3 / 2 : ℝ) * Real.log p ≤ 3 * Real.sqrt p := by
      have hs : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp
      have hlog : Real.log (Real.sqrt p) ≤ Real.sqrt p - 1 := Real.log_le_sub_one_of_pos hs
      have h2 : Real.log p = 2 * Real.log (Real.sqrt p) := by
        calc Real.log p = Real.log (Real.sqrt p * Real.sqrt p) := by rw [Real.mul_self_sqrt hp.le]
          _ = 2 * Real.log (Real.sqrt p) := by rw [Real.log_mul hs.ne' hs.ne']; ring
      linarith
    have hsqrt : 12 * weakLPR n ≤ Real.sqrt p := by
      calc 12 * weakLPR n = Real.sqrt ((12 * weakLPR n) ^ 2) :=
            (Real.sqrt_sq (by positivity [weakLPR_pos n])).symm
        _ ≤ Real.sqrt p := Real.sqrt_le_sqrt hpBar
    have h3s : 3 * Real.sqrt p ≤ p / (4 * weakLPR n) := by
      rw [le_div_iff₀ (by positivity [weakLPR_pos n])]
      calc 3 * Real.sqrt p * (4 * weakLPR n) = (12 * weakLPR n) * Real.sqrt p := by ring
        _ ≤ Real.sqrt p * Real.sqrt p := mul_le_mul_of_nonneg_right hsqrt (Real.sqrt_nonneg _)
        _ = p := Real.mul_self_sqrt hp.le
    cases n with
    | zero =>
      rcases fin2_cases j with rfl | rfl
      · rw [congrFun weakLP_w_eq_0_0 p, weakLP_v_zero]
        have hR0 : weakLPR 0 = 1 := by simp [weakLPR]
        rw [hR0] at h3s; linarith
      · rw [congrFun weakLP_w_eq_1_0 p, weakLP_v_zero]
        have hp1 : 1 ≤ p := by
          have : 144 ≤ p := calc (144 : ℝ) = (12 * 1) ^ 2 := by norm_num
            _ ≤ (12 * weakLPR 0) ^ 2 := by gcongr; exact weakLPR_ge_one 0
            _ ≤ p := hpBar
          linarith
        have hlog_le : Real.log p ≤ Real.log (1 + p) := Real.log_le_log hp (by linarith)
        linarith [Real.log_nonneg hp1]
    | succ m =>
      rcases fin2_cases j with rfl | rfl
      · rw [congrFun (weakLP_w_eq_0_succ m) p, weakLP_v_0_succ m, weakLPAlpha]
        have hlogR : 0 ≤ Real.log (weakLPR (m + 1)) := Real.log_nonneg (weakLPR_ge_one (m + 1))
        linarith [show -(1 / (4 * weakLPR (m + 1))) * p = -(p / (4 * weakLPR (m + 1))) by ring]
      · rw [congrFun (weakLP_w_eq_1_succ m) p, weakLP_v_1_succ m]
        have hr1 : 1 ≤ weakLPR (m + 1) := weakLPR_ge_one (m + 1)
        have hp144 : 144 * (weakLPR (m + 1)) ^ 2 ≤ p := by
          calc 144 * (weakLPR (m + 1)) ^ 2 = (12 * weakLPR (m + 1)) ^ 2 := by ring
            _ ≤ p := hpBar
        have hpB : weakLPB (m + 1) ≤ p / 2 := by
          dsimp [weakLPB]; nlinarith [sq_nonneg (weakLPR (m + 1))]
        have h3p : 3 * Real.sqrt p ≤ p / 2 :=
          h3s.trans (div_le_div_of_nonneg_left hp.le (by norm_num) (by linarith))
        linarith

/-- `weakLPNonOutwardModel` satisfies `HasBoundedProfitsAssump`. -/
lemma weakLPNonOutwardModel_hasBoundedProfitsAssump :
    weakLPNonOutwardModel.HasBoundedProfitsAssump :=
  weakLPNonOutwardModel_hasVanishingProfitsTail.hasBoundedProfitsAssump

end WeakLPModel

end Papers.arxiv_1012_5836
