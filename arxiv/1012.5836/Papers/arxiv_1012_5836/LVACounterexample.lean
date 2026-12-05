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

public import Papers.arxiv_1012_5836.Counterexamples
public import Papers.arxiv_1012_5836.JacobianNonsingularity
public import Papers.arxiv_1012_5836.Model
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Counterexample to Lemma `LambdaVanishes` under Assumption `LVA` in arXiv:1012.5836v1

Formal counterexample `Papers.arxiv_1012_5836.lvaNonVanishingModel` on a genuine
`MixedLogitModel` over `ℕ` demonstrating that `HasVanishingLambdaAssump` (pointwise a.e. vanishing
of `p * psiDom 0 θ p` together with uniform `L^1` boundedness, without a uniform integrable
dominating function) does not imply `p * |λ_0(p)| → 0` as `p → ∞`.

## Main declarations
- `Papers.arxiv_1012_5836.lvaNonVanishingModel`
- `Papers.arxiv_1012_5836.lvaNonVanishingModel_isMixedLogitUtility`
- `Papers.arxiv_1012_5836.lvaNonVanishingModel_hasStrictlyNegUtilityDeriv`
- `Papers.arxiv_1012_5836.lvaNonVanishingModel_hasLeibnizRuleCondition`
- `Papers.arxiv_1012_5836.lvaNonVanishingModel_hasVanishingProfitsTail`
- `Papers.arxiv_1012_5836.lvaNonVanishingModel_hasBoundedProfitsAssump`
- `Papers.arxiv_1012_5836.lvaNonVanishingModel_hasVanishingLambdaAssump`
- `Papers.arxiv_1012_5836.lvaNonVanishingModel_not_tendsto_zero`

## Source correspondence
- `extendednummethods.tex` (lines 97–118, Assumption `LVA` and Lemma
  `LambdaVanishes`).

## Formalization Notes
`lvaNonVanishingModel` satisfies `HasVanishingLambdaAssump`, `IsMixedLogitUtility`,
`HasStrictlyNegUtilityDeriv`, `HasLeibnizRuleCondition`, `HasVanishingProfitsTail`, and
`HasBoundedProfitsAssump`, while `2^(k + 1) * |λ_0(![2^(k + 1)])| ≥ 1 / 72` along `2^(k + 1) → ∞`.
-/

@[expose] public section

namespace Papers.arxiv_1012_5836

open Filter MeasureTheory Set
open scoped ENNReal Topology

section LVAHelpers

/-- Counting measure on `ℕ` weighted by `wgt`. -/
noncomputable def lvaNatMeasure (wgt : ℕ → ℝ) : MeasureTheory.Measure ℕ :=
  MeasureTheory.Measure.sum (fun n ↦ ENNReal.ofReal (wgt n) • MeasureTheory.Measure.dirac n)

private lemma lva_integral_natMeasure {wgt : ℕ → ℝ} (hw : ∀ n, 0 ≤ wgt n) (f : ℕ → ℝ) :
    ∫ n, f n ∂(lvaNatMeasure wgt) = ∑' n : ℕ, wgt n * f n := by
  rw [lvaNatMeasure, MeasureTheory.integral_sum_dirac (fun _ ↦ ENNReal.ofReal_ne_top)]
  exact tsum_congr fun n ↦ by rw [ENNReal.toReal_ofReal (hw n), smul_eq_mul]

private lemma lva_tsum_setIntegral_natMeasure {wgt : ℕ → ℝ} (hw : ∀ n, 0 ≤ wgt n)
    {s : Set ℕ} {f : ℕ → ℝ} :
    ∫ n in s, f n ∂(lvaNatMeasure wgt) = ∑' n : ℕ, s.indicator (fun k ↦ wgt k * f k) n := by
  classical
  rw [← MeasureTheory.integral_indicator (MeasurableSet.of_discrete (s := s)),
    lva_integral_natMeasure hw]
  refine tsum_congr fun n ↦ ?_
  rw [Set.indicator_apply, Set.indicator_apply]; split_ifs <;> simp

private lemma lva_essSup_top {wgt : ℕ → ℝ} (hw : ∀ n, 0 < wgt n) :
    essSup (fun _ : ℕ ↦ (⊤ : ℝ≥0∞)) (lvaNatMeasure wgt) = ⊤ := by
  classical
  refine le_antisymm (essSup_le_of_ae_le _ (Filter.Eventually.of_forall fun _ ↦ le_top)) ?_
  by_contra hlt
  have hpos : 0 < lvaNatMeasure wgt {0} := by
    rw [lvaNatMeasure, MeasureTheory.Measure.sum_apply _ MeasurableSet.of_discrete]
    have h0 : 0 < (ENNReal.ofReal (wgt 0) • MeasureTheory.Measure.dirac 0) ({0} : Set ℕ) := by
      simp [hw 0]
    exact lt_of_lt_of_le h0 (le_tsum (fun i ↦ (ENNReal.ofReal (wgt i) •
      MeasureTheory.Measure.dirac i) ({0} : Set ℕ)) 0)
  have hle : lvaNatMeasure wgt {0} ≤ lvaNatMeasure wgt {n : ℕ | essSup (fun _ : ℕ ↦ (⊤ : ℝ≥0∞))
      (lvaNatMeasure wgt) < (⊤ : ℝ≥0∞)} :=
    MeasureTheory.measure_mono fun _ _ ↦ not_le.mp hlt
  exact hpos.ne' (le_bot_iff.mp (hle.trans_eq
    (meas_essSup_lt (f := fun _ : ℕ ↦ (⊤ : ℝ≥0∞)) (μ := lvaNatMeasure wgt))))

/-- Geometric probability weights `2^{-(n + 1)}` on `ℕ` for `lvaNonVanishingModel`. -/
noncomputable def lvaWgt (n : ℕ) : ℝ := (2 : ℝ)⁻¹ ^ (n + 1)
lemma lvaWgt_pos (n : ℕ) : 0 < lvaWgt n := by rw [lvaWgt]; positivity
lemma lvaWgt_hasSum : HasSum lvaWgt 1 := hasSum_half_pow_succ

/-- Spike center `2^{n + 1}` for consumer type `n`. -/
noncomputable def lvaCenter (n : ℕ) : ℝ := (2 : ℝ) ^ (n + 1)
/-- Spike slope `2^{2(n + 1)}` for consumer type `n`. -/
noncomputable def lvaSlope (n : ℕ) : ℝ := (2 : ℝ) ^ (2 * (n + 1))

private lemma lvaCenter_pos (n : ℕ) : 0 < lvaCenter n := by rw [lvaCenter]; positivity
private lemma lvaSlope_pos (n : ℕ) : 0 < lvaSlope n := by rw [lvaSlope]; positivity

private lemma lvaWgt_mul_slope (n : ℕ) : lvaWgt n * lvaSlope n = lvaCenter n := by
  rw [lvaWgt, lvaSlope, lvaCenter, show 2 * (n + 1) = (n + 1) + (n + 1) by ring, pow_add,
    inv_pow]
  field_simp [(by positivity : (2 : ℝ) ^ (n + 1) ≠ 0)]
  ring

/-- Price utility `w(n, p) = -2 log(1 + p) - arctan((p - 2^{n + 1}) * 2^{2(n + 1)})`. -/
noncomputable def lvaUtil (n : ℕ) (p : ℝ) : ℝ :=
  -2 * Real.log (1 + p) - Real.arctan ((p - lvaCenter n) * lvaSlope n)

private noncomputable def lvaUtilDeriv (n : ℕ) (p : ℝ) : ℝ :=
  -(2 / (1 + p) + lvaSlope n / (1 + ((p - lvaCenter n) * lvaSlope n) ^ 2))

private lemma lvaUtil_hasDerivAt (n : ℕ) {p : ℝ} (hp : 0 < p) :
    HasDerivAt (lvaUtil n) (lvaUtilDeriv n p) p := by
  have h1 : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 p := by
    convert (hasDerivAt_const p (1 : ℝ)).add (hasDerivAt_id p) using 1
    · ext x; simp
    · simp
  have hlog : HasDerivAt (fun x : ℝ ↦ -2 * Real.log (1 + x)) (-(2 / (1 + p))) p := by
    convert (h1.log (by linarith)).const_mul (-2 : ℝ) using 1; ring
  have harg : HasDerivAt (fun x : ℝ ↦ (x - lvaCenter n) * lvaSlope n) (lvaSlope n) p := by
    simpa using ((hasDerivAt_id p).sub_const (lvaCenter n)).mul_const (lvaSlope n)
  have harc : HasDerivAt (fun x : ℝ ↦ Real.arctan ((x - lvaCenter n) * lvaSlope n))
      (lvaSlope n / (1 + ((p - lvaCenter n) * lvaSlope n) ^ 2)) p := by
    convert (Real.hasDerivAt_arctan' ((p - lvaCenter n) * lvaSlope n)).comp p harg using 1
    · ext x; simp
    · ring
  convert hlog.sub harc using 1
  · ext x; simp [lvaUtil]
  · rw [lvaUtilDeriv]; ring

private lemma lvaUtilDeriv_neg (n : ℕ) {p : ℝ} (hp : 0 < p) : lvaUtilDeriv n p < 0 := by
  rw [lvaUtilDeriv]
  have h1 : 0 < 2 / (1 + p) := by positivity
  have h2 : 0 < lvaSlope n / (1 + ((p - lvaCenter n) * lvaSlope n) ^ 2) := by
    positivity [lvaSlope_pos n]
  linarith

private lemma lvaUtil_contDiffOn (n : ℕ) :
    ContDiffOn ℝ 1 (lvaUtil n) {p : ℝ | 0 < p} := by
  have hlog : ContDiffOn ℝ 1 (fun x : ℝ ↦ -2 * Real.log (1 + x)) {p : ℝ | 0 < p} :=
    ContDiffOn.const_smul (-2 : ℝ)
      (((contDiff_const.add contDiff_id).contDiffOn).log fun x hx ↦ by
        have hx0 : 0 < x := hx; change 1 + x ≠ 0; linarith)
  have harc : ContDiffOn ℝ 1 (fun x : ℝ ↦ Real.arctan ((x - lvaCenter n) * lvaSlope n))
      {p : ℝ | 0 < p} :=
    (Real.contDiff_arctan.comp ((contDiff_id.sub contDiff_const).mul contDiff_const)).contDiffOn
  exact hlog.sub harc

private lemma lvaUtil_strictAntiOn (n : ℕ) :
    StrictAntiOn (lvaUtil n) {p : ℝ | 0 < p} := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi (0 : ℝ))
    (lvaUtil_contDiffOn n).continuousOn fun x hx ↦ ?_
  have hx0 : 0 < x := by simpa using hx
  rw [(lvaUtil_hasDerivAt n hx0).deriv]
  exact lvaUtilDeriv_neg n hx0

private lemma lvaUtil_tendsto_atBot (n : ℕ) : Tendsto (lvaUtil n) atTop atBot := by
  have hlog : Tendsto (fun p : ℝ ↦ -2 * Real.log (1 + p) + Real.pi / 2) atTop atBot := by
    refine Tendsto.atBot_add ?_ tendsto_const_nhds
    exact Filter.Tendsto.const_mul_atTop_of_neg (by norm_num)
      (Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_left atTop 1 tendsto_id))
  refine tendsto_atBot_mono (fun p ↦ ?_) hlog
  rw [lvaUtil]
  linarith [Real.neg_pi_div_two_lt_arctan ((p - lvaCenter n) * lvaSlope n)]

/-- Single-product mixed-logit model on `Θ = ℕ` satisfying `HasVanishingLambdaAssump` (and all
standing regularity/tail assumptions) while `q * |λ_0(q)|` does not vanish as `q → ∞`. -/
noncomputable def lvaNonVanishingModel : MixedLogitModel ℕ 1 1 where
  μ := lvaNatMeasure lvaWgt
  isProbabilityMeasure :=
    isProbabilityMeasure_sum_dirac_ofReal (fun n ↦ (lvaWgt_pos n).le) lvaWgt_hasSum
  firm := fun _ ↦ 0
  cost := fun _ ↦ 0
  cost_nonneg := fun _ ↦ le_rfl
  w := fun _ n p ↦ lvaUtil n p
  v := fun _ _ ↦ -(Real.pi / 2)
  ϑ := fun _ ↦ 0
  ς := fun _ ↦ ⊤
  ς_pos := Filter.Eventually.of_forall fun _ ↦ bot_lt_top

private lemma lva_μ : lvaNonVanishingModel.μ = lvaNatMeasure lvaWgt := rfl
private lemma lva_ς (n : ℕ) : lvaNonVanishingModel.ς n = ⊤ := rfl
private lemma lva_w_fn (j : Fin 1) (n : ℕ) : lvaNonVanishingModel.w j n = lvaUtil n := rfl

private lemma lva_ςStar : lvaNonVanishingModel.ςStar = ⊤ := by
  rw [MixedLogitModel.ςStar_def, lva_μ]
  exact lva_essSup_top lvaWgt_pos

private lemma lva_mem_priceDomain_iff {p : Fin 1 → ℝ} :
    p ∈ lvaNonVanishingModel.priceDomain ↔ 0 < p 0 := by
  simp [MixedLogitModel.mem_priceDomain_iff, lva_ςStar, ENNReal.ofReal_lt_top, Fin.forall_fin_one]

/-- `lvaNonVanishingModel` satisfies `IsMixedLogitUtility`. -/
lemma lvaNonVanishingModel_isMixedLogitUtility :
    lvaNonVanishingModel.IsMixedLogitUtility := by
  rw [MixedLogitModel.isMixedLogitUtility_def]
  refine ⟨fun _ ↦ MeasurableSet.of_discrete, fun j ↦
    ⟨fun _ ↦ (measurable_of_countable _).aestronglyMeasurable,
      Filter.Eventually.of_forall fun n ↦ ?_⟩⟩
  rw [lva_ς n, lva_w_fn, show {p : ℝ | 0 < p ∧ ENNReal.ofReal p < ⊤} = {p : ℝ | 0 < p} from by
    ext p; simp [ENNReal.ofReal_lt_top]]
  exact ⟨lvaUtil_contDiffOn n, lvaUtil_strictAntiOn n, fun _ ↦ lvaUtil_tendsto_atBot n,
    fun hne ↦ absurd rfl hne⟩

/-- `lvaNonVanishingModel` has strictly negative utility price derivatives. -/
lemma lvaNonVanishingModel_hasStrictlyNegUtilityDeriv :
    lvaNonVanishingModel.HasStrictlyNegUtilityDeriv := by
  rw [MixedLogitModel.hasStrictlyNegUtilityDeriv_def]
  intro j; refine Filter.Eventually.of_forall fun n p hp _ ↦ ?_
  rw [lva_w_fn, (lvaUtil_hasDerivAt n hp).deriv]
  exact lvaUtilDeriv_neg n hp

private lemma lva_psiDom_eq (k : Fin 1) (n : ℕ) {q : ℝ} (hq : 0 < q) :
    lvaNonVanishingModel.psiDom k n q =
      (-lvaUtilDeriv n q) *
        (lvaNonVanishingModel.expUtil k n q / (1 + lvaNonVanishingModel.expUtil k n q)) := by
  rw [lvaNonVanishingModel.psiDom_of_lt (by rw [lva_ς]; exact ENNReal.ofReal_lt_top)]
  have hϑ : lvaNonVanishingModel.ϑ n = 0 := rfl
  rw [hϑ, Real.exp_zero, lva_w_fn, (lvaUtil_hasDerivAt n hq).deriv,
    abs_of_neg (lvaUtilDeriv_neg n hq)]

private lemma lva_expUtil_le (k : Fin 1) (n : ℕ) {q : ℝ} (hq : 0 < q) :
    lvaNonVanishingModel.expUtil k n q ≤ 1 / (1 + q) ^ 2 := by
  rw [lvaNonVanishingModel.expUtil_of_lt (by rw [lva_ς]; exact ENNReal.ofReal_lt_top)]
  have hwv : lvaNonVanishingModel.w k n q + lvaNonVanishingModel.v k n ≤ -2 * Real.log (1 + q) := by
    rw [congrFun (lva_w_fn k n) q]
    have hv : lvaNonVanishingModel.v k n = -(Real.pi / 2) := rfl
    rw [hv, lvaUtil]
    linarith [Real.neg_pi_div_two_lt_arctan ((q - lvaCenter n) * lvaSlope n)]
  calc Real.exp (lvaNonVanishingModel.w k n q + lvaNonVanishingModel.v k n)
      ≤ Real.exp (-2 * Real.log (1 + q)) := Real.exp_le_exp.mpr hwv
    _ = 1 / (1 + q) ^ 2 := by
        rw [show -2 * Real.log (1 + q) = -Real.log ((1 + q) ^ 2) by rw [Real.log_pow]; ring,
          Real.exp_neg, Real.exp_log (sq_pos_of_pos (by linarith)), one_div]

/-- `lvaNonVanishingModel` satisfies `HasLeibnizRuleCondition`. -/
lemma lvaNonVanishingModel_hasLeibnizRuleCondition :
    lvaNonVanishingModel.HasLeibnizRuleCondition := by
  rw [MixedLogitModel.hasLeibnizRuleCondition_def]; intro k
  refine ⟨Filter.Eventually.of_forall fun n ↦ ?_, fun p hp _ ↦ ?_⟩
  · have heq : Set.EqOn (lvaNonVanishingModel.psiDom k n)
        (fun q ↦ (-lvaUtilDeriv n q) *
          (Real.exp (lvaUtil n q + -(Real.pi / 2)) /
            (1 + Real.exp (lvaUtil n q + -(Real.pi / 2)))))
        {q : ℝ | 0 < q ∧ ENNReal.ofReal q < lvaNonVanishingModel.ςStar} := by
      intro q hq
      rw [lva_psiDom_eq k n hq.1, lvaNonVanishingModel.expUtil_of_lt
        (by rw [lva_ς]; exact ENNReal.ofReal_lt_top), lva_w_fn]
      rfl
    refine ContinuousOn.congr ?_ heq
    have hw_cont : ContinuousOn (lvaUtil n)
        {q : ℝ | 0 < q ∧ ENNReal.ofReal q < lvaNonVanishingModel.ςStar} :=
      (lvaUtil_contDiffOn n).continuousOn.mono fun q (hq : 0 < q ∧ _) ↦ hq.1
    have hder_cont : ContinuousOn (fun q ↦ -lvaUtilDeriv n q)
        {q : ℝ | 0 < q ∧ ENNReal.ofReal q < lvaNonVanishingModel.ςStar} := by
      have heq_der : (fun q ↦ -lvaUtilDeriv n q) =
          fun q ↦ 2 / (1 + q) + lvaSlope n / (1 + ((q - lvaCenter n) * lvaSlope n) ^ 2) := by
        ext q; simp [lvaUtilDeriv]
      rw [heq_der]
      refine (continuousOn_const.div (continuousOn_const.add continuousOn_id)
        fun q (hq : 0 < q ∧ _) ↦ by change 1 + q ≠ 0; linarith [hq.1]).add ?_
      exact continuousOn_const.div (continuousOn_const.add (((continuousOn_id.sub
        continuousOn_const).mul continuousOn_const).pow 2))
        fun q _ ↦ (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _)).ne'
    have hexp_cont : ContinuousOn (fun q ↦ Real.exp (lvaUtil n q + -(Real.pi / 2)))
        {q : ℝ | 0 < q ∧ ENNReal.ofReal q < lvaNonVanishingModel.ςStar} :=
      Real.continuous_exp.comp_continuousOn (hw_cont.add continuousOn_const)
    exact hder_cont.mul (hexp_cont.div (continuousOn_const.add hexp_cont)
      fun q _ ↦ (add_pos zero_lt_one (Real.exp_pos _)).ne')
  · obtain ⟨N, hN⟩ := exists_nat_gt (p + 2)
    let φ : ℕ → ℝ := fun n ↦ 3 + if n < N then lvaSlope n else 0
    have hφ_int : MeasureTheory.Integrable φ lvaNonVanishingModel.μ := by
      rw [lva_μ]
      have hsumm : Summable (fun n ↦ (ENNReal.ofReal (lvaWgt n)).toReal * ‖φ n‖) := by
        have hconst : Summable (fun n ↦ lvaWgt n * 3) := lvaWgt_hasSum.summable.mul_right 3
        have hfin : Summable (fun n ↦ if n < N then lvaWgt n * lvaSlope n else 0) := by
          refine summable_of_ne_finset_zero (s := Finset.range N) fun n hn ↦ ?_
          rw [Finset.mem_range, not_lt] at hn
          simp [not_lt.mpr hn]
        refine (hconst.add hfin).of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
        have hφ_nn : 0 ≤ φ n := by dsimp [φ]; split_ifs <;> positivity [lvaSlope_pos n]
        rw [ENNReal.toReal_ofReal (lvaWgt_pos n).le, Real.norm_of_nonneg hφ_nn]
        dsimp [φ]
        split_ifs
        · rw [mul_add]
        · simp only [add_zero]; exact le_rfl
      exact MeasureTheory.integrable_sum_dirac (fun _ ↦ ENNReal.ofReal_ne_top) hsumm
    refine ⟨φ, 1, zero_lt_one, hφ_int,
      fun n ↦ by dsimp [φ]; split_ifs <;> positivity [lvaSlope_pos n],
      Filter.Eventually.of_forall fun n q hq _ hqp ↦ ?_⟩
    rw [lva_psiDom_eq k n hq]
    have hrat : lvaNonVanishingModel.expUtil k n q /
        (1 + lvaNonVanishingModel.expUtil k n q) ≤ 1 :=
      (div_le_one (add_pos_of_pos_of_nonneg zero_lt_one
        (lvaNonVanishingModel.expUtil_nonneg k n q))).mpr
        (by linarith [lvaNonVanishingModel.expUtil_nonneg k n q])
    have hq_le : q ≤ p + 1 := by linarith [(abs_lt.mp hqp).2]
    have hder_le : -lvaUtilDeriv n q ≤ φ n := by
      rw [lvaUtilDeriv, neg_neg]
      have h2q : 2 / (1 + q) ≤ 2 := div_le_self (by norm_num) (by linarith)
      by_cases hnN : n < N
      · have h2 : lvaSlope n / (1 + ((q - lvaCenter n) * lvaSlope n) ^ 2) ≤ lvaSlope n :=
          div_le_self (lvaSlope_pos n).le (by linarith [sq_nonneg ((q - lvaCenter n) * lvaSlope n)])
        dsimp [φ]; simp only [hnN, ↓reduceIte]; linarith
      · have hle_N : N ≤ n := not_lt.mp hnN
        have h2pow : (N : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by
          have h1 : (N : ℝ) ≤ (2 : ℝ) ^ N := by exact_mod_cast Nat.lt_two_pow_self.le
          exact h1.trans (pow_le_pow_right₀ one_le_two (by omega))
        have hdist : 1 ≤ lvaCenter n - q := by rw [lvaCenter]; linarith
        have hsq : (lvaSlope n) ^ 2 ≤ ((q - lvaCenter n) * lvaSlope n) ^ 2 := by
          have hmul : lvaSlope n ≤ (lvaCenter n - q) * lvaSlope n := by
            simpa only [one_mul] using mul_le_mul_of_nonneg_right hdist (lvaSlope_pos n).le
          calc (lvaSlope n) ^ 2 ≤ ((lvaCenter n - q) * lvaSlope n) ^ 2 :=
                pow_le_pow_left₀ (lvaSlope_pos n).le hmul 2
            _ = ((q - lvaCenter n) * lvaSlope n) ^ 2 := by ring
        have hslope_le : lvaSlope n / (1 + ((q - lvaCenter n) * lvaSlope n) ^ 2) ≤ 1 := by
          rw [div_le_one (by positivity)]
          have hs1 : 1 ≤ lvaSlope n := by rw [lvaSlope]; exact one_le_pow₀ one_le_two
          nlinarith
        dsimp [φ]; simp only [hnN, ↓reduceIte]; linarith
    exact (mul_le_of_le_one_right (neg_pos.mpr (lvaUtilDeriv_neg n hq)).le hrat).trans hder_le

/-- `lvaNonVanishingModel` satisfies `HasVanishingProfitsTail`. -/
lemma lvaNonVanishingModel_hasVanishingProfitsTail :
    lvaNonVanishingModel.HasVanishingProfitsTail := by
  rw [MixedLogitModel.hasVanishingProfitsTail_def]; intro j
  refine ⟨fun _ ↦ 2, fun _ ↦ 1, measurable_const, fun _ ↦ one_lt_two, fun _ ↦ zero_le_one,
    fun _ ↦ ?_, fun hne ↦ absurd lva_ςStar hne, Filter.Eventually.of_forall fun n p _ hp _ ↦ ?_⟩
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with p hp
    have hset : {θ : ℕ | p < (1 : ℝ)} = ∅ := by ext _; simp [not_lt.mpr hp]
    rw [hset, MeasureTheory.measure_empty, ENNReal.toReal_zero, mul_zero]
  · have hϑ : lvaNonVanishingModel.ϑ n = 0 := rfl
    have hv : lvaNonVanishingModel.v j n = -(Real.pi / 2) := rfl
    rw [lva_w_fn, hv, hϑ, add_zero, lvaUtil]
    have hlog : Real.log p ≤ Real.log (1 + p) := Real.log_le_log hp (by linarith)
    have harc := Real.neg_pi_div_two_lt_arctan ((p - lvaCenter n) * lvaSlope n)
    linarith

/-- `lvaNonVanishingModel` satisfies `HasBoundedProfitsAssump`. -/
lemma lvaNonVanishingModel_hasBoundedProfitsAssump :
    lvaNonVanishingModel.HasBoundedProfitsAssump :=
  lvaNonVanishingModel_hasVanishingProfitsTail.hasBoundedProfitsAssump

private lemma lva_fin_interval_card (q : ℝ) :
    ∃ s : Finset ℕ, (∀ n : ℕ, q / 2 < lvaCenter n → lvaCenter n < 2 * q → n ∈ s) ∧
      s.card ≤ 2 := by
  by_cases hq : 0 < q
  · obtain ⟨N, hN⟩ := exists_nat_gt (2 * q)
    let f : Finset ℕ := (Finset.range N).filter (fun n ↦ q / 2 < lvaCenter n ∧ lvaCenter n < 2 * q)
    refine ⟨f, fun n hn1 hn2 ↦ ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hn1, hn2⟩
      have h2n : (n : ℝ) ≤ lvaCenter n := by
        rw [lvaCenter]
        have hlt : n ≤ 2 ^ n := Nat.lt_two_pow_self.le
        have h1 : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast hlt
        exact h1.trans (pow_le_pow_right₀ one_le_two (by omega))
      exact_mod_cast (by linarith : (n : ℝ) < N)
    · by_contra hgt
      have h3 : 3 ≤ f.card := by omega
      have hne : f.Nonempty := Finset.card_pos.mp (by omega)
      let m := f.min' hne
      have hm : m ∈ f := Finset.min'_mem f hne
      have hmsub : (f.erase m).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem hm]; omega
      let m2 := (f.erase m).min' hmsub
      have hm2_mem : m2 ∈ f := Finset.mem_of_mem_erase (Finset.min'_mem _ hmsub)
      have hm2_ne : m2 ≠ m := (Finset.mem_erase.mp (Finset.min'_mem _ hmsub)).1
      have hm_lt : m < m2 := lt_of_le_of_ne (Finset.min'_le f m2 hm2_mem) hm2_ne.symm
      have hsub2 : ((f.erase m).erase m2).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.min'_mem _ hmsub),
          Finset.card_erase_of_mem hm]; omega
      obtain ⟨m3, hm3⟩ := hsub2
      have hm3_ne2 : m3 ≠ m2 := (Finset.mem_erase.mp hm3).1
      have hm3_in1 : m3 ∈ f.erase m := (Finset.mem_erase.mp hm3).2
      have hm3_f : m3 ∈ f := (Finset.mem_erase.mp hm3_in1).2
      have hm2_lt : m2 < m3 := lt_of_le_of_ne (Finset.min'_le _ m3 hm3_in1) hm3_ne2.symm
      have hm_2 : m + 2 ≤ m3 := by omega
      have hca := (Finset.mem_filter.mp hm).2.1
      have hcb := (Finset.mem_filter.mp hm3_f).2.2
      have h4 : 4 * lvaCenter m ≤ lvaCenter m3 := by
        rw [lvaCenter, lvaCenter]
        calc 4 * (2 : ℝ) ^ (m + 1) = (2 : ℝ) ^ 2 * (2 : ℝ) ^ (m + 1) := by norm_num
          _ = (2 : ℝ) ^ (m + 3) := by rw [← pow_add]; ring_nf
          _ ≤ (2 : ℝ) ^ (m3 + 1) := pow_le_pow_right₀ one_le_two (by omega)
      linarith
  · refine ⟨∅, fun n hn1 hn2 ↦ False.elim (by linarith [lvaCenter_pos n]), by norm_num⟩

private lemma lva_sum_range_le (M : ℕ) :
    ∑ n ∈ Finset.range (M + 1), lvaCenter n ≤ 2 * lvaCenter M := by
  induction M with
  | zero => simp [lvaCenter]
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hstep : lvaCenter (k + 1) = 2 * lvaCenter k := by
      rw [lvaCenter, lvaCenter, pow_succ]; ring
    linarith

private lemma lva_sum_geom_le {q : ℝ} (hq : 0 < q) (s : Finset ℕ)
    (hs : ∀ n ∈ s, lvaCenter n ≤ q / 2) :
    ∑ n ∈ s, lvaCenter n / q ≤ 1 := by
  by_cases hne : s.Nonempty
  · let M := s.max' hne
    have hM_le : lvaCenter M ≤ q / 2 := hs M (Finset.max'_mem s hne)
    have hsub : s ⊆ Finset.range (M + 1) := fun n hn ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' s n hn))
    have hsum1 : ∑ n ∈ s, lvaCenter n ≤ ∑ n ∈ Finset.range (M + 1), lvaCenter n :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ ↦ (lvaCenter_pos n).le
    rw [← Finset.sum_div, div_le_one hq]
    linarith [hsum1.trans (lva_sum_range_le M)]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]; exact zero_le_one

/-- `lvaNonVanishingModel` satisfies Assumption `LVA` (`HasVanishingLambdaAssump`), even
though `q * |λ_0(q)|` does not vanish as `q → ∞`. -/
lemma lvaNonVanishingModel_hasVanishingLambdaAssump :
    lvaNonVanishingModel.HasVanishingLambdaAssump := by
  rw [MixedLogitModel.hasVanishingLambdaAssump_def]; intro k
  refine ⟨Filter.Eventually.of_forall fun n ↦ ⟨fun _ ↦ ?_, fun hne ↦ absurd rfl hne⟩,
    8, 2, by norm_num, by norm_num, by rw [lva_ςStar]; exact ENNReal.ofReal_lt_top,
    fun q hq _ ↦ ?_⟩
  · have hbound : ∀ᶠ q : ℝ in atTop,
        0 ≤ q * lvaNonVanishingModel.psiDom k n q ∧
        q * lvaNonVanishingModel.psiDom k n q ≤ (3 / q) := by
      filter_upwards [Filter.eventually_ge_atTop (max 2 (2 * lvaCenter n))] with q hq
      have hq2 : 2 ≤ q := (le_max_left _ _).trans hq
      have hqc : 2 * lvaCenter n ≤ q := (le_max_right _ _).trans hq
      have hq0 : 0 < q := by linarith
      rw [lva_psiDom_eq k n hq0]
      have h1 : lvaNonVanishingModel.expUtil k n q /
          (1 + lvaNonVanishingModel.expUtil k n q) ≤ 1 / q ^ 2 := by
        have hden : 1 ≤ 1 + lvaNonVanishingModel.expUtil k n q := by
          linarith [lvaNonVanishingModel.expUtil_nonneg k n q]
        have hqsq : q ^ 2 ≤ (1 + q) ^ 2 := pow_le_pow_left₀ hq0.le (by linarith) 2
        calc lvaNonVanishingModel.expUtil k n q / (1 + lvaNonVanishingModel.expUtil k n q)
            ≤ lvaNonVanishingModel.expUtil k n q :=
              div_le_self (lvaNonVanishingModel.expUtil_nonneg k n q) hden
          _ ≤ 1 / (1 + q) ^ 2 := lva_expUtil_le k n hq0
          _ ≤ 1 / q ^ 2 := div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos hq0) hqsq
      have hder : -lvaUtilDeriv n q ≤ 3 := by
        rw [lvaUtilDeriv, neg_neg]
        have h2q : 2 / (1 + q) ≤ 2 := div_le_self (by norm_num) (by linarith)
        have hdist : 1 ≤ q - lvaCenter n := by
          have : 1 ≤ lvaCenter n := by rw [lvaCenter]; exact one_le_pow₀ one_le_two
          linarith
        have hsq : (lvaSlope n) ^ 2 ≤ ((q - lvaCenter n) * lvaSlope n) ^ 2 := by
          have hmul : lvaSlope n ≤ (q - lvaCenter n) * lvaSlope n := by
            simpa only [one_mul] using mul_le_mul_of_nonneg_right hdist (lvaSlope_pos n).le
          exact pow_le_pow_left₀ (lvaSlope_pos n).le hmul 2
        have hsp : lvaSlope n / (1 + ((q - lvaCenter n) * lvaSlope n) ^ 2) ≤ 1 := by
          rw [div_le_one (by positivity)]
          have hs1 : 1 ≤ lvaSlope n := by rw [lvaSlope]; exact one_le_pow₀ one_le_two
          nlinarith
        linarith
      refine ⟨mul_nonneg hq0.le (mul_nonneg (neg_pos.mpr (lvaUtilDeriv_neg n hq0)).le
        (div_nonneg (lvaNonVanishingModel.expUtil_nonneg k n q)
          (by linarith [lvaNonVanishingModel.expUtil_nonneg k n q]))), ?_⟩
      calc q * ((-lvaUtilDeriv n q) *
              (lvaNonVanishingModel.expUtil k n q / (1 + lvaNonVanishingModel.expUtil k n q)))
          ≤ q * (3 * (1 / q ^ 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hder h1
              (div_nonneg (lvaNonVanishingModel.expUtil_nonneg k n q)
                (by linarith [lvaNonVanishingModel.expUtil_nonneg k n q]))
              (by norm_num)) hq0.le
        _ = 3 / q := by field_simp [hq0.ne']
    refine squeeze_zero' (hbound.mono fun _ h ↦ h.1) (hbound.mono fun _ h ↦ h.2) ?_
    simpa using tendsto_const_nhds.div_atTop tendsto_id
  · have hq0 : 0 < q := by linarith
    have hterm_le : ∀ n : ℕ, 0 ≤ lvaNonVanishingModel.psiDom k n q ∧
        q * (lvaWgt n * lvaNonVanishingModel.psiDom k n q) ≤
          2 * lvaWgt n +
          (if lvaCenter n ≤ q / 2 then lvaCenter n / q else 0) +
          (if q / 2 < lvaCenter n ∧ lvaCenter n < 2 * q then 2 else 0) +
          (if 2 * q ≤ lvaCenter n then lvaWgt n else 0) := fun n ↦ by
      rw [lva_psiDom_eq k n hq0]
      have hrat : lvaNonVanishingModel.expUtil k n q /
          (1 + lvaNonVanishingModel.expUtil k n q) ≤ 1 / q ^ 2 := by
        have hden : 1 ≤ 1 + lvaNonVanishingModel.expUtil k n q := by
          linarith [lvaNonVanishingModel.expUtil_nonneg k n q]
        have hqsq : q ^ 2 ≤ (1 + q) ^ 2 := pow_le_pow_left₀ hq0.le (by linarith) 2
        calc lvaNonVanishingModel.expUtil k n q / (1 + lvaNonVanishingModel.expUtil k n q)
            ≤ lvaNonVanishingModel.expUtil k n q :=
              div_le_self (lvaNonVanishingModel.expUtil_nonneg k n q) hden
          _ ≤ 1 / (1 + q) ^ 2 := lva_expUtil_le k n hq0
          _ ≤ 1 / q ^ 2 := div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos hq0) hqsq
      have hnn : 0 ≤ (-lvaUtilDeriv n q) *
          (lvaNonVanishingModel.expUtil k n q / (1 + lvaNonVanishingModel.expUtil k n q)) :=
        mul_nonneg (neg_pos.mpr (lvaUtilDeriv_neg n hq0)).le
          (div_nonneg (lvaNonVanishingModel.expUtil_nonneg k n q)
            (by linarith [lvaNonVanishingModel.expUtil_nonneg k n q]))
      have hlin : q * (lvaWgt n * ((2 / (1 + q)) *
          (lvaNonVanishingModel.expUtil k n q / (1 + lvaNonVanishingModel.expUtil k n q)))) ≤
          2 * lvaWgt n := by
        have hq1 : q * (2 / (1 + q)) ≤ 2 := by
          rw [mul_div_assoc', div_le_iff₀ (by linarith)]; linarith
        have hr1 : lvaNonVanishingModel.expUtil k n q /
            (1 + lvaNonVanishingModel.expUtil k n q) ≤ 1 :=
          (div_le_one (by linarith [lvaNonVanishingModel.expUtil_nonneg k n q])).mpr
            (by linarith [lvaNonVanishingModel.expUtil_nonneg k n q])
        calc q * (lvaWgt n * ((2 / (1 + q)) *
                (lvaNonVanishingModel.expUtil k n q /
                  (1 + lvaNonVanishingModel.expUtil k n q))))
            = lvaWgt n * (q * (2 / (1 + q))) *
                (lvaNonVanishingModel.expUtil k n q /
                  (1 + lvaNonVanishingModel.expUtil k n q)) := by ring
          _ ≤ lvaWgt n * 2 * 1 :=
              mul_le_mul (mul_le_mul_of_nonneg_left hq1 (lvaWgt_pos n).le) hr1
                (div_nonneg (lvaNonVanishingModel.expUtil_nonneg k n q)
                  (by linarith [lvaNonVanishingModel.expUtil_nonneg k n q]))
                (by positivity [lvaWgt_pos n])
          _ = 2 * lvaWgt n := by ring
      have hspike : q * (lvaWgt n *
          ((lvaSlope n / (1 + ((q - lvaCenter n) * lvaSlope n) ^ 2)) *
            (lvaNonVanishingModel.expUtil k n q / (1 + lvaNonVanishingModel.expUtil k n q)))) ≤
          (if lvaCenter n ≤ q / 2 then lvaCenter n / q else 0) +
          (if q / 2 < lvaCenter n ∧ lvaCenter n < 2 * q then 2 else 0) +
          (if 2 * q ≤ lvaCenter n then lvaWgt n else 0) := by
        have hprod_ws : lvaWgt n * lvaSlope n = lvaCenter n := lvaWgt_mul_slope n
        have hbase : q * (lvaWgt n *
            ((lvaSlope n / (1 + ((q - lvaCenter n) * lvaSlope n) ^ 2)) *
              (lvaNonVanishingModel.expUtil k n q /
                (1 + lvaNonVanishingModel.expUtil k n q)))) ≤
            lvaCenter n / q := by
          have h1d : lvaSlope n / (1 + ((q - lvaCenter n) * lvaSlope n) ^ 2) ≤ lvaSlope n :=
            div_le_self (lvaSlope_pos n).le
              (by linarith [sq_nonneg ((q - lvaCenter n) * lvaSlope n)])
          have hrat_nn : 0 ≤ lvaNonVanishingModel.expUtil k n q /
              (1 + lvaNonVanishingModel.expUtil k n q) :=
            div_nonneg (lvaNonVanishingModel.expUtil_nonneg k n q)
              (by linarith [lvaNonVanishingModel.expUtil_nonneg k n q])
          calc q * (lvaWgt n * ((lvaSlope n / (1 + ((q - lvaCenter n) * lvaSlope n) ^ 2)) *
                  (lvaNonVanishingModel.expUtil k n q /
                    (1 + lvaNonVanishingModel.expUtil k n q))))
              ≤ q * (lvaWgt n * (lvaSlope n * (1 / q ^ 2))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                  (mul_le_mul h1d hrat hrat_nn (lvaSlope_pos n).le) (lvaWgt_pos n).le) hq0.le
            _ = (lvaWgt n * lvaSlope n) * (q * (1 / q ^ 2)) := by ring
            _ = lvaCenter n / q := by rw [hprod_ws]; field_simp [hq0.ne']
        rcases le_or_gt (lvaCenter n) (q / 2) with h1 | h1
        · have h1' : ¬(q / 2 < lvaCenter n ∧ lvaCenter n < 2 * q) := by
            intro h; exact absurd h.1 h1.not_gt
          have h2' : ¬(2 * q ≤ lvaCenter n) := by
            intro h; exact absurd (by linarith [hq0] : q / 2 < 2 * q) (not_lt.mpr (h.trans h1))
          simp only [h1, ↓reduceIte, h1', h2', add_zero]
          exact hbase
        · rcases lt_or_ge (lvaCenter n) (2 * q) with h2 | h2
          · have h1' : ¬(lvaCenter n ≤ q / 2) := h1.not_ge
            have h2' : ¬(2 * q ≤ lvaCenter n) := h2.not_ge
            simp only [h1', ↓reduceIte, h1, h2, and_self, h2', zero_add, add_zero]
            have hc2q : lvaCenter n ≤ 2 * q := h2.le
            have hdiv2 : lvaCenter n / q ≤ 2 := by rw [div_le_iff₀ hq0]; linarith
            exact hbase.trans hdiv2
          · have h1' : ¬(lvaCenter n ≤ q / 2) := h1.not_ge
            have h2' : ¬(q / 2 < lvaCenter n ∧ lvaCenter n < 2 * q) := by
              intro h; exact absurd h.2 h2.not_gt
            simp only [h1', ↓reduceIte, h2', h2, zero_add]
            have hdist : (2 : ℝ) ^ n ≤ lvaCenter n - q := by
              have hc : lvaCenter n = 2 * (2 : ℝ) ^ n := by rw [lvaCenter, pow_succ']
              linarith
            have hsq : ((2 : ℝ) ^ n * lvaSlope n) ^ 2 ≤ ((q - lvaCenter n) * lvaSlope n) ^ 2 := by
              calc ((2 : ℝ) ^ n * lvaSlope n) ^ 2
                  ≤ ((lvaCenter n - q) * lvaSlope n) ^ 2 :=
                    pow_le_pow_left₀ (by positivity [lvaSlope_pos n])
                      (mul_le_mul_of_nonneg_right hdist (lvaSlope_pos n).le) 2
                _ = ((q - lvaCenter n) * lvaSlope n) ^ 2 := by ring
            have hinv : lvaSlope n / (1 + ((q - lvaCenter n) * lvaSlope n) ^ 2) ≤ 1 := by
              have hle1 : lvaSlope n ≤ 1 + ((q - lvaCenter n) * lvaSlope n) ^ 2 := by
                have h2n : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ one_le_two
                have hs1 : 1 ≤ lvaSlope n := by rw [lvaSlope]; exact one_le_pow₀ one_le_two
                have h2n2 : (1 : ℝ) ≤ (2 : ℝ) ^ n * (2 : ℝ) ^ n := by nlinarith
                have h12 : lvaSlope n ≤ ((2 : ℝ) ^ n * lvaSlope n) ^ 2 := by
                  calc lvaSlope n = 1 * (1 * lvaSlope n) := by ring
                    _ ≤ ((2 : ℝ) ^ n * (2 : ℝ) ^ n) * (lvaSlope n * lvaSlope n) :=
                        mul_le_mul h2n2 (mul_le_mul_of_nonneg_right hs1 (lvaSlope_pos n).le)
                          (by positivity [lvaSlope_pos n]) (by positivity)
                    _ = ((2 : ℝ) ^ n * lvaSlope n) ^ 2 := by ring
                linarith
              exact (div_le_one (by positivity)).mpr hle1
            have hrat_nn : 0 ≤ lvaNonVanishingModel.expUtil k n q /
                (1 + lvaNonVanishingModel.expUtil k n q) :=
              div_nonneg (lvaNonVanishingModel.expUtil_nonneg k n q)
                (by linarith [lvaNonVanishingModel.expUtil_nonneg k n q])
            have hq_inv : q * (1 / q ^ 2) ≤ 1 := by
              rw [mul_one_div, div_le_one (sq_pos_of_pos hq0)]; nlinarith
            calc q * (lvaWgt n * ((lvaSlope n / (1 + ((q - lvaCenter n) * lvaSlope n) ^ 2)) *
                    (lvaNonVanishingModel.expUtil k n q /
                      (1 + lvaNonVanishingModel.expUtil k n q))))
                ≤ q * (lvaWgt n * (1 * (1 / q ^ 2))) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                    (mul_le_mul hinv hrat hrat_nn zero_le_one) (lvaWgt_pos n).le) hq0.le
              _ = lvaWgt n * (q * (1 / q ^ 2)) := by ring
              _ ≤ lvaWgt n * 1 := mul_le_mul_of_nonneg_left hq_inv (lvaWgt_pos n).le
              _ = lvaWgt n := mul_one _
      refine ⟨hnn, ?_⟩
      have hsplit : q * (lvaWgt n * ((-lvaUtilDeriv n q) *
          (lvaNonVanishingModel.expUtil k n q / (1 + lvaNonVanishingModel.expUtil k n q)))) =
          q * (lvaWgt n * ((2 / (1 + q)) *
            (lvaNonVanishingModel.expUtil k n q / (1 + lvaNonVanishingModel.expUtil k n q)))) +
          q * (lvaWgt n * ((lvaSlope n / (1 + ((q - lvaCenter n) * lvaSlope n) ^ 2)) *
            (lvaNonVanishingModel.expUtil k n q / (1 + lvaNonVanishingModel.expUtil k n q)))) := by
        rw [lvaUtilDeriv, neg_neg]; ring
      rw [hsplit]
      linarith
    have hpsi_int : MeasureTheory.Integrable (fun n ↦ lvaNonVanishingModel.psiDom k n q)
        lvaNonVanishingModel.μ := by
      have hsumm : Summable (fun n ↦ (ENNReal.ofReal (lvaWgt n)).toReal *
          ‖lvaNonVanishingModel.psiDom k n q‖) := by
        have hdom_summ : Summable (fun n ↦ q⁻¹ * (2 * lvaWgt n +
            (if lvaCenter n ≤ q / 2 then lvaCenter n / q else 0) +
            (if q / 2 < lvaCenter n ∧ lvaCenter n < 2 * q then 2 else 0) +
            (if 2 * q ≤ lvaCenter n then lvaWgt n else 0))) := by
          refine Summable.mul_left q⁻¹
            (((lvaWgt_hasSum.summable.mul_left 2).add ?_).add ?_ |>.add ?_)
          · obtain ⟨N, hN⟩ := exists_nat_gt (q / 2)
            refine summable_of_ne_finset_zero (s := Finset.range N) fun n hn ↦ ?_
            rw [Finset.mem_range, not_lt] at hn
            have hn_ge : q / 2 < lvaCenter n := by
              rw [lvaCenter]
              have : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self.le
              have hNn : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
              calc q / 2 < N := hN
                _ ≤ n := hNn
                _ ≤ 2 ^ n := this
                _ ≤ 2 ^ (n + 1) := pow_le_pow_right₀ one_le_two (by omega)
            simp [hn_ge.not_ge]
          · obtain ⟨N, hN⟩ := exists_nat_gt (2 * q)
            refine summable_of_ne_finset_zero (s := Finset.range N) fun n hn ↦ ?_
            rw [Finset.mem_range, not_lt] at hn
            have hn_ge : 2 * q < lvaCenter n := by
              rw [lvaCenter]
              have : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self.le
              have hNn : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
              calc 2 * q < N := hN
                _ ≤ n := hNn
                _ ≤ 2 ^ n := this
                _ ≤ 2 ^ (n + 1) := pow_le_pow_right₀ one_le_two (by omega)
            have hn_not : ¬(q / 2 < lvaCenter n ∧ lvaCenter n < 2 * q) := by
              intro h; linarith
            simp [hn_not]
          · refine lvaWgt_hasSum.summable.of_nonneg_of_le
              (fun n ↦ by split_ifs <;> [exact (lvaWgt_pos n).le; exact le_rfl])
              (fun n ↦ by split_ifs <;> [exact le_rfl; exact (lvaWgt_pos n).le])
        refine hdom_summ.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
        rw [ENNReal.toReal_ofReal (lvaWgt_pos n).le, Real.norm_of_nonneg (hterm_le n).1]
        calc lvaWgt n * lvaNonVanishingModel.psiDom k n q
            = q⁻¹ * (q * (lvaWgt n * lvaNonVanishingModel.psiDom k n q)) := by
              field_simp [hq0.ne']
          _ ≤ q⁻¹ * _ := mul_le_mul_of_nonneg_left (hterm_le n).2 (inv_nonneg.mpr hq0.le)
      rw [lva_μ, lvaNatMeasure]
      exact MeasureTheory.integrable_sum_dirac (fun _ ↦ ENNReal.ofReal_ne_top) hsumm
    refine ⟨hpsi_int, ?_⟩
    rw [lva_μ, lva_integral_natMeasure (fun n ↦ (lvaWgt_pos n).le), ← tsum_mul_left]
    have hts1 : Summable (fun n ↦ q * (lvaWgt n * lvaNonVanishingModel.psiDom k n q)) := by
      rw [lva_μ, lvaNatMeasure] at hpsi_int
      have hm :=
        (MeasureTheory.integrable_sum_dirac_iff (fun _ ↦ ENNReal.ofReal_ne_top)).mp hpsi_int
      have hnorm : Summable (fun n ↦ lvaWgt n * lvaNonVanishingModel.psiDom k n q) := by
        refine hm.congr fun n ↦ ?_
        rw [ENNReal.toReal_ofReal (lvaWgt_pos n).le, Real.norm_of_nonneg (hterm_le n).1]
      exact hnorm.mul_left q
    obtain ⟨N1, hN1⟩ := exists_nat_gt (q / 2)
    obtain ⟨sMid, hsMid_mem, hsMid_card⟩ := lva_fin_interval_card q
    let sLow : Finset ℕ := (Finset.range N1).filter (fun n ↦ lvaCenter n ≤ q / 2)
    have hsLow_mem : ∀ n, lvaCenter n ≤ q / 2 → n ∈ sLow := fun n hn ↦ by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hn⟩
      have hlt : n ≤ 2 ^ n := Nat.lt_two_pow_self.le
      have h1 : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast hlt
      have h2 : (n : ℝ) ≤ lvaCenter n := by
        rw [lvaCenter]; exact h1.trans (pow_le_pow_right₀ one_le_two (by omega))
      exact_mod_cast (by linarith : (n : ℝ) < N1)
    have hs_low : Summable (fun n : ℕ ↦ if lvaCenter n ≤ q / 2 then lvaCenter n / q else 0) :=
      summable_of_ne_finset_zero (s := sLow) fun n hn ↦
        ite_eq_right_iff.mpr fun hle ↦ False.elim (hn (hsLow_mem n hle))
    have hs_mid : Summable (fun n : ℕ ↦
        if q / 2 < lvaCenter n ∧ lvaCenter n < 2 * q then (2 : ℝ) else 0) :=
      summable_of_ne_finset_zero (s := sMid) fun n hn ↦
        ite_eq_right_iff.mpr fun h ↦ False.elim (hn (hsMid_mem n h.1 h.2))
    have hs_hi : Summable (fun n : ℕ ↦ if 2 * q ≤ lvaCenter n then lvaWgt n else 0) :=
      lvaWgt_hasSum.summable.of_nonneg_of_le
        (fun n ↦ by split_ifs <;> [exact (lvaWgt_pos n).le; exact le_rfl])
        (fun n ↦ by split_ifs <;> [exact le_rfl; exact (lvaWgt_pos n).le])
    have hs_2wgt : Summable (fun n : ℕ ↦ 2 * lvaWgt n) := lvaWgt_hasSum.summable.mul_left 2
    have hts_rhs := ((hs_2wgt.add hs_low).add hs_mid).add hs_hi
    calc ∑' n : ℕ, q * (lvaWgt n * lvaNonVanishingModel.psiDom k n q)
        ≤ ∑' n : ℕ, (2 * lvaWgt n +
            (if lvaCenter n ≤ q / 2 then lvaCenter n / q else 0) +
            (if q / 2 < lvaCenter n ∧ lvaCenter n < 2 * q then 2 else 0) +
            (if 2 * q ≤ lvaCenter n then lvaWgt n else 0)) :=
          hts1.tsum_le_tsum (fun n ↦ (hterm_le n).2) hts_rhs
      _ = (∑' n : ℕ, 2 * lvaWgt n) +
            (∑' n : ℕ, if lvaCenter n ≤ q / 2 then lvaCenter n / q else 0) +
            (∑' n : ℕ, if q / 2 < lvaCenter n ∧ lvaCenter n < 2 * q then 2 else 0) +
            (∑' n : ℕ, if 2 * q ≤ lvaCenter n then lvaWgt n else 0) := by
          rw [((hs_2wgt.add hs_low).add hs_mid).tsum_add hs_hi,
            (hs_2wgt.add hs_low).tsum_add hs_mid, hs_2wgt.tsum_add hs_low]
      _ ≤ 2 + 1 + 4 + 1 := by
          have h1 : ∑' n : ℕ, 2 * lvaWgt n = 2 := by
            rw [tsum_mul_left, lvaWgt_hasSum.tsum_eq, mul_one]
          have h2 : ∑' n : ℕ, (if lvaCenter n ≤ q / 2 then lvaCenter n / q else 0) ≤ 1 := by
            rw [tsum_eq_sum (s := sLow) fun n hn ↦
              ite_eq_right_iff.mpr fun hle ↦ False.elim (hn (hsLow_mem n hle))]
            calc ∑ n ∈ sLow, (if lvaCenter n ≤ q / 2 then lvaCenter n / q else 0)
                ≤ ∑ n ∈ sLow, lvaCenter n / q :=
                  Finset.sum_le_sum fun n _ ↦ by
                    split_ifs <;> [exact le_rfl; exact div_nonneg (lvaCenter_pos n).le hq0.le]
              _ ≤ 1 := lva_sum_geom_le hq0 sLow fun n hn ↦ (Finset.mem_filter.mp hn).2
          have h3 :
              ∑' n : ℕ, (if q / 2 < lvaCenter n ∧ lvaCenter n < 2 * q then (2 : ℝ) else 0) ≤
                4 := by
            rw [tsum_eq_sum (s := sMid) fun n hn ↦
              ite_eq_right_iff.mpr fun h ↦ False.elim (hn (hsMid_mem n h.1 h.2))]
            calc ∑ n ∈ sMid, (if q / 2 < lvaCenter n ∧ lvaCenter n < 2 * q then (2 : ℝ) else 0)
                ≤ ∑ _n ∈ sMid, (2 : ℝ) := Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> norm_num
              _ = sMid.card * (2 : ℝ) := by simp
              _ ≤ 2 * 2 := by gcongr; exact_mod_cast hsMid_card
              _ = 4 := by norm_num
          have h4 : ∑' n : ℕ, (if 2 * q ≤ lvaCenter n then lvaWgt n else 0) ≤ 1 := by
            calc ∑' n : ℕ, (if 2 * q ≤ lvaCenter n then lvaWgt n else 0)
                ≤ ∑' n : ℕ, lvaWgt n :=
                  hs_hi.tsum_le_tsum
                    (fun n ↦ by split_ifs <;> [exact le_rfl; exact (lvaWgt_pos n).le])
                    lvaWgt_hasSum.summable
              _ = 1 := lvaWgt_hasSum.tsum_eq
          linarith
      _ = 8 := by norm_num

/-- Negation of Lemma `LambdaVanishes`: along `q_k = 2^(k + 1) → ∞`,
`q_k * |λ_0(![q_k])| ≥ 1 / 72 > 0`. -/
theorem lvaNonVanishingModel_not_tendsto_zero :
    ¬ Tendsto (fun q : ℝ ↦ q * |lvaNonVanishingModel.lambdaDiag ![q] 0|) atTop (nhds 0) := by
  intro hlim
  obtain ⟨R, hR⟩ := Metric.tendsto_atTop.mp hlim (1 / 72) (by norm_num)
  obtain ⟨K, hK⟩ := exists_nat_gt (max R 2)
  let k : ℕ := max K 1
  have hk_ge : R ≤ lvaCenter k := by
    have hlt : k ≤ 2 ^ k := Nat.lt_two_pow_self.le
    have h1k : (k : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast hlt
    have h1 : (k : ℝ) ≤ lvaCenter k := by
      rw [lvaCenter]; exact h1k.trans (pow_le_pow_right₀ one_le_two (by omega))
    have hkK : (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_max_left K 1
    linarith [le_max_left R 2]
  have hq_ge2 : 2 ≤ lvaCenter k := by
    rw [lvaCenter]
    have h1 : 1 ≤ k := le_max_right K 1
    have h2 : (2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ (k + 1) := pow_le_pow_right₀ one_le_two (by omega)
    linarith
  have hdist := hR (lvaCenter k) hk_ge
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (mul_nonneg (lvaCenter_pos k).le (abs_nonneg _))] at hdist
  have hq0 : 0 < lvaCenter k := lvaCenter_pos k
  have hp_mem : ![lvaCenter k] ∈ lvaNonVanishingModel.priceDomain := by
    rw [lva_mem_priceDomain_iff]; simpa using hq0
  have hlam_neg : lvaNonVanishingModel.lambdaDiag ![lvaCenter k] 0 < 0 :=
    lvaNonVanishingModel.lambdaDiag_neg_of_mem_priceDomain lvaNonVanishingModel_isMixedLogitUtility
      lvaNonVanishingModel_hasLeibnizRuleCondition lvaNonVanishingModel_hasStrictlyNegUtilityDeriv
      hp_mem 0
  have hprob_eq : ∀ n, lvaNonVanishingModel.logitProb 0 n ![lvaCenter k] =
      lvaNonVanishingModel.expUtil 0 n (lvaCenter k) /
        (1 + lvaNonVanishingModel.expUtil 0 n (lvaCenter k)) := fun n ↦ by
    rw [MixedLogitModel.logitProb_def, MixedLogitModel.denom_def, Fin.sum_univ_one]
    have hϑ : Real.exp (lvaNonVanishingModel.ϑ n) = 1 := by simp [lvaNonVanishingModel]
    rw [hϑ]; rfl
  have hlam_eq : |lvaNonVanishingModel.lambdaDiag ![lvaCenter k] 0| =
      ∑' n : ℕ, lvaWgt n * lvaNonVanishingModel.psiDom 0 n (lvaCenter k) := by
    rw [abs_of_neg hlam_neg, MixedLogitModel.lambdaDiag_apply, lva_μ,
      lva_tsum_setIntegral_natMeasure (fun n ↦ (lvaWgt_pos n).le), ← tsum_neg]
    refine tsum_congr fun n ↦ ?_
    have hmem : n ∈ lvaNonVanishingModel.activeSet (![lvaCenter k] 0) := by
      rw [MixedLogitModel.mem_activeSet_iff, lva_ς]; exact ENNReal.ofReal_lt_top
    rw [Set.indicator_of_mem hmem, Matrix.cons_val_zero, lva_psiDom_eq 0 n hq0, lva_w_fn,
      (lvaUtil_hasDerivAt n hq0).deriv, hprob_eq n]
    ring
  have hsumm_psi : Summable (fun n ↦ lvaWgt n * lvaNonVanishingModel.psiDom 0 n (lvaCenter k)) := by
    have h := lvaNonVanishingModel.integrable_lambdaIntegrand
      lvaNonVanishingModel_isMixedLogitUtility lvaNonVanishingModel_hasLeibnizRuleCondition hp_mem 0
    rw [lva_μ, lvaNatMeasure] at h
    have hm := (MeasureTheory.integrable_sum_dirac_iff (fun _ ↦ ENNReal.ofReal_ne_top)).mp h
    refine hm.congr fun n ↦ ?_
    have hmem : n ∈ lvaNonVanishingModel.activeSet (![lvaCenter k] 0) := by
      rw [MixedLogitModel.mem_activeSet_iff, lva_ς]; exact ENNReal.ofReal_lt_top
    rw [ENNReal.toReal_ofReal (lvaWgt_pos n).le,
      lvaNonVanishingModel.lambdaIntegrand_of_mem hmem, Matrix.cons_val_zero,
      lva_psiDom_eq 0 n hq0, lva_w_fn, (lvaUtil_hasDerivAt n hq0).deriv, hprob_eq n]
    have hnn_rat : 0 ≤ lvaNonVanishingModel.expUtil 0 n (lvaCenter k) /
        (1 + lvaNonVanishingModel.expUtil 0 n (lvaCenter k)) :=
      div_nonneg (lvaNonVanishingModel.expUtil_nonneg 0 n (lvaCenter k))
        (by linarith [lvaNonVanishingModel.expUtil_nonneg 0 n (lvaCenter k)])
    have hnorm_der : ‖lvaUtilDeriv n (lvaCenter k)‖ = -lvaUtilDeriv n (lvaCenter k) := by
      rw [Real.norm_eq_abs, abs_of_neg (lvaUtilDeriv_neg n hq0)]
    rw [norm_mul, hnorm_der, Real.norm_of_nonneg hnn_rat]
  have hterm_k_ge : (1 / 72 : ℝ) ≤
      lvaCenter k * (lvaWgt k * lvaNonVanishingModel.psiDom 0 k (lvaCenter k)) := by
    rw [lva_psiDom_eq 0 k hq0]
    have hder_k : lvaSlope k ≤ -lvaUtilDeriv k (lvaCenter k) := by
      rw [lvaUtilDeriv, neg_neg, sub_self, zero_mul, sq, zero_mul, add_zero, div_one]
      linarith [show (0 : ℝ) < 2 / (1 + lvaCenter k) by positivity]
    have hexp_k : (1 / (72 * (lvaCenter k) ^ 2) : ℝ) ≤
        lvaNonVanishingModel.expUtil 0 k (lvaCenter k) /
          (1 + lvaNonVanishingModel.expUtil 0 k (lvaCenter k)) := by
      have hexp_pi : (1 / 9 : ℝ) ≤ Real.exp (-(Real.pi / 2)) := by
        have hpi : Real.pi / 2 ≤ 2 := by linarith [Real.pi_lt_four]
        have he1 : Real.exp 1 ≤ 3 := Real.exp_one_lt_three.le
        have he2 : Real.exp 2 ≤ 9 := by
          calc Real.exp 2 = Real.exp (1 + 1) := by ring_nf
            _ = Real.exp 1 * Real.exp 1 := Real.exp_add 1 1
            _ ≤ 3 * 3 := mul_le_mul he1 he1 (Real.exp_pos 1).le (by norm_num)
            _ = 9 := by norm_num
        calc (1 / 9 : ℝ) = (9 : ℝ)⁻¹ := one_div _
          _ ≤ (Real.exp 2)⁻¹ := inv_anti₀ (Real.exp_pos 2) he2
          _ = Real.exp (-2) := (Real.exp_neg 2).symm
          _ ≤ Real.exp (-(Real.pi / 2)) := Real.exp_le_exp.mpr (by linarith)
      have hexp_val : lvaNonVanishingModel.expUtil 0 k (lvaCenter k) =
          Real.exp (-(Real.pi / 2)) / (1 + lvaCenter k) ^ 2 := by
        rw [lvaNonVanishingModel.expUtil_of_lt (by rw [lva_ς]; exact ENNReal.ofReal_lt_top)]
        have hwv : lvaNonVanishingModel.w 0 k (lvaCenter k) + lvaNonVanishingModel.v 0 k =
            -Real.log ((1 + lvaCenter k) ^ 2) + -(Real.pi / 2) := by
          rw [congrFun (lva_w_fn 0 k) (lvaCenter k)]
          have hv : lvaNonVanishingModel.v 0 k = -(Real.pi / 2) := rfl
          rw [hv, lvaUtil, sub_self, zero_mul, Real.arctan_zero, sub_zero, Real.log_pow]
          ring
        rw [hwv, Real.exp_add, Real.exp_neg, Real.exp_log (sq_pos_of_pos (by linarith)), mul_comm,
          div_eq_mul_inv]
        ring
      have h1k : 1 + lvaCenter k ≤ 2 * lvaCenter k := by linarith
      have h1k2 : (1 + lvaCenter k) ^ 2 ≤ 4 * (lvaCenter k) ^ 2 := by
        calc (1 + lvaCenter k) ^ 2 ≤ (2 * lvaCenter k) ^ 2 := pow_le_pow_left₀ (by linarith) h1k 2
          _ = 4 * (lvaCenter k) ^ 2 := by ring
      have hexp_lb : 1 / (36 * (lvaCenter k) ^ 2) ≤
          lvaNonVanishingModel.expUtil 0 k (lvaCenter k) := by
        rw [hexp_val]
        calc 1 / (36 * (lvaCenter k) ^ 2) = (1 / 9 : ℝ) / (4 * (lvaCenter k) ^ 2) := by ring
          _ ≤ Real.exp (-(Real.pi / 2)) / (1 + lvaCenter k) ^ 2 :=
              div_le_div₀ (Real.exp_pos _).le hexp_pi (sq_pos_of_pos (by linarith)) h1k2
      have hden_le2 : 1 + lvaNonVanishingModel.expUtil 0 k (lvaCenter k) ≤ 2 := by
        have hle := lva_expUtil_le 0 k hq0
        have hqsq1 : 1 ≤ (1 + lvaCenter k) ^ 2 := one_le_pow₀ (by linarith)
        have : lvaNonVanishingModel.expUtil 0 k (lvaCenter k) ≤ 1 :=
          hle.trans ((div_le_one (by positivity)).mpr hqsq1)
        linarith
      have hexp_nn : 0 ≤ lvaNonVanishingModel.expUtil 0 k (lvaCenter k) :=
        lvaNonVanishingModel.expUtil_nonneg 0 k (lvaCenter k)
      calc 1 / (72 * (lvaCenter k) ^ 2)
          = (1 / (36 * (lvaCenter k) ^ 2)) / 2 := by ring
        _ ≤ lvaNonVanishingModel.expUtil 0 k (lvaCenter k) /
              (1 + lvaNonVanishingModel.expUtil 0 k (lvaCenter k)) :=
            div_le_div₀ hexp_nn hexp_lb (by linarith) hden_le2
    have hprod_ws : lvaWgt k * lvaSlope k = lvaCenter k := lvaWgt_mul_slope k
    have hdiv72 : 0 ≤ (1 : ℝ) / (72 * lvaCenter k ^ 2) := by positivity [hq0]
    calc (1 / 72 : ℝ) = (lvaCenter k) ^ 2 * (1 / (72 * (lvaCenter k) ^ 2)) := by
          field_simp [hq0.ne']
      _ = lvaCenter k * (lvaWgt k * (lvaSlope k * (1 / (72 * (lvaCenter k) ^ 2)))) := by
          calc (lvaCenter k) ^ 2 * (1 / (72 * (lvaCenter k) ^ 2))
              = lvaCenter k * ((lvaWgt k * lvaSlope k) * (1 / (72 * (lvaCenter k) ^ 2))) := by
                rw [hprod_ws]; ring
            _ = _ := by ring
      _ ≤ lvaCenter k * (lvaWgt k * ((-lvaUtilDeriv k (lvaCenter k)) *
            (lvaNonVanishingModel.expUtil 0 k (lvaCenter k) /
              (1 + lvaNonVanishingModel.expUtil 0 k (lvaCenter k))))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul hder_k hexp_k hdiv72 (neg_pos.mpr (lvaUtilDeriv_neg k hq0)).le)
            (lvaWgt_pos k).le) hq0.le
  have hle_sum : lvaWgt k * lvaNonVanishingModel.psiDom 0 k (lvaCenter k) ≤
      |lvaNonVanishingModel.lambdaDiag ![lvaCenter k] 0| := by
    rw [hlam_eq]
    exact hsumm_psi.le_tsum k fun n _ ↦ mul_nonneg (lvaWgt_pos n).le
      (lvaNonVanishingModel.psiDom_nonneg 0 n (lvaCenter k))
  have hge_total : (1 / 72 : ℝ) ≤
      lvaCenter k * |lvaNonVanishingModel.lambdaDiag ![lvaCenter k] 0| :=
    hterm_k_ge.trans (mul_le_mul_of_nonneg_left hle_sum hq0.le)
  linarith

end LVAHelpers

end Papers.arxiv_1012_5836
