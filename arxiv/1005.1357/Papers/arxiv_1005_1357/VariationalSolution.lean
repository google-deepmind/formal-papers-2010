module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuqing Jiang, Zongxia Liang, Weiming Wu,
   "Stock loan with Automatic termination clause, cap and margin", arXiv:1005.1357 (v2),
   https://arxiv.org/abs/1005.1357. Original paper copyright (c) 2010 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1005_1357.Defs
public import Papers.arxiv_1005_1357.BasicBounds
public import TauCeti.Probability.BrownianMotion.Filtered

import PaperLib.Probability.FunctionalLimit.Donsker
import PaperLib.Probability.OptimalStopping.ConcaveMollification
import PaperLib.Probability.OptimalStopping.DiscountedVerification
import PaperLib.Probability.OptimalStopping.DriftedBrownianExit
import PaperLib.Probability.StochasticCalculus.ItoFormula.DiscountedIto
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import TauCeti.Probability.Process.HittingTime

/-!
# Variational Verification Theorem and Expectation Representation

Case-1 counterexample to literal Theorem 3.1 (`\label{main}`) without a growth bound, sharp
repaired variational verification theorems (`thm_3_1_verification_step1`,
`thm_3_1_verification_repaired`), integrability and expectation formulas for the upper exercise
stopping time (`stockLoanPayoff_upperExerciseTime_integrable`,
`integral_stockLoanPayoff_upperExerciseTime`), and Corollary 4.1 (`\label{expectform}`,
`cor_4_1_expectform`) for Jiang–Liang–Wu (`arXiv:1005.1357v2`).

## Main declarations

* `thm_3_1_variational_counterexample`: explicit quadratic counterexample on `(1, ∞)` showing
  literal Theorem 3.1 (`\label{main}`) fails without a linear growth bound such as `f(x) ≤ x`.
* `thm_3_1_verification_step1`: superharmonic verification upper bound (Step 1, `\label{step1}`)
  without requiring `f(x) ≤ x`.
* `stockLoanPayoff_upperExerciseTime_integrable`, `integral_stockLoanPayoff_upperExerciseTime`:
  integrability and exit-set integral identity for `stockLoanPayoff` at `upperExerciseTime`.
* `thm_3_1_verification_repaired`: sharp repaired variational verification theorem establishing
  `f(x) = stockLoanValue` and optimality of `upperExerciseTime`.
* `remark_3_4_dynamic_value_identity`: dynamic discounting identity linking `e^{-r t} V_t` and
  `e^{-\tilde{r} t} f(\tilde{S}_t)`.
* `cor_4_1_expectform`: piecewise expectation formula (`\label{expectform}`).

## Formalization notes

* Literal Theorem 3.1 (`\label{main}`) omits the growth condition `f(x) ≤ x` (from
  `\label{inequality}`) needed to exclude spurious super-linear solutions of the variational
  inequality (`\label{variational}`) such as `4(x^2 - x) 1_{x > 1}`; see
  `thm_3_1_variational_counterexample` and `thm_3_1_verification_repaired`.
-/

public section
noncomputable section
namespace Papers.arxiv_1005_1357
open MeasureTheory ProbabilityTheory Set Filter TauCeti.Probability
open scoped NNReal Topology

section Counterexample

/-- Explicit counterexample showing that without a linear growth bound such as `f(x) ≤ x`, a
function satisfying the variational inequality (`\label{variational}`) and regularity hypotheses
need not equal `stockLoanValue`. -/
theorem thm_3_1_variational_counterexample :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ)
      (r γ δ σ q a b : ℝ) (f : ℝ → ℝ),
      Nontrivial Ω ∧ IsBrownianReal W P ∧ IsFilteredPreBrownianReal ℱ W P ∧
      (∀ ω, W 0 ω = 0 ∧ Continuous (W · ω)) ∧
      0 < r ∧ r ≤ γ ∧ 0 ≤ δ ∧ 0 < σ ∧ 0 < q ∧ 0 < a ∧ a ≤ q ∧
      ((0 < δ ∧ 0 ≤ γ - r + δ) ∨ (δ = 0 ∧ σ ^ 2 / 2 < γ - r)) ∧ 0 ≤ b ∧
      ContinuousOn f (Ioi 0) ∧ ContDiffOn ℝ 1 f (Ioi 0 \ {a}) ∧
      ContDiffOn ℝ 2 f (Ioi 0 \ {a, b}) ∧ (∀ x ≤ a, f x = 0) ∧
      (∀ x > a, max (stockLoanOperator r γ δ σ f x) (max (x - q) 0 - f x) = 0) ∧
      stockLoanValue ℱ P W r γ δ σ q a 2 < f 2 ∧
      f 2 ≠ stockLoanValue ℱ P W r γ δ σ q a 2 := by
  have hm : ∀ t, StronglyMeasurable (gluedWienerProcess t) :=
    fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
  let ℱ := Filtration.natural gluedWienerProcess hm
  have hW : IsFilteredPreBrownianReal ℱ gluedWienerProcess stdWienerInfinitePi :=
    isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural hm
  have hnt : Nontrivial (ℕ → C(unitInterval, ℝ)) :=
    ⟨⟨0, fun _ ↦ ContinuousMap.const unitInterval 1,
      fun h ↦ zero_ne_one (congrArg (fun g : ℕ → C(unitInterval, ℝ) ↦ g 0 0) h)⟩⟩
  let f : ℝ → ℝ := fun x ↦ if x ≤ 1 then 0 else 4 * (x ^ 2 - x)
  have hf_cont : ContinuousOn f (Ioi 0) := by
    have h1 : ContinuousOn f (Iic 1) :=
      continuousOn_const.congr fun x hx ↦ ite_eq_left_iff.mpr fun hn ↦ (hn hx).elim
    have h2 : ContinuousOn f (Ici 1) :=
      (Continuous.continuousOn (by fun_prop : Continuous fun x : ℝ ↦ 4 * (x ^ 2 - x))).congr
        fun x hx ↦ by
      rcases eq_or_lt_of_le hx with rfl | hgt
      · simp [f]
      · exact ite_eq_right_iff.mpr fun hle ↦ (hgt.not_ge hle).elim
    exact (Iic_union_Ici (a := (1 : ℝ)) ▸ h1.union_of_isClosed h2 isClosed_Iic isClosed_Ici).mono
      (subset_univ _)
  have hf_c1 : ContDiffOn ℝ 1 f (Ioi 0 \ {1}) := by
    refine contDiffOn_of_locally_contDiffOn fun x hx ↦ ?_
    rcases lt_or_gt_of_ne (by simpa using hx.2 : x ≠ 1) with hlt | hgt
    · refine ⟨Iio 1, isOpen_Iio, hlt, (contDiffOn_const (c := (0 : ℝ))).congr fun y hy ↦ ?_⟩
      exact ite_eq_left_iff.mpr fun hn ↦ (hn hy.2.le).elim
    · refine ⟨Ioi 1, isOpen_Ioi, hgt, ?_⟩
      refine ((contDiffOn_const (c := (4 : ℝ))).mul
        ((contDiffOn_id.pow 2).sub contDiffOn_id)).congr fun y hy ↦ ?_
      exact ite_eq_right_iff.mpr fun hle ↦ (hy.2.not_ge hle).elim
  have hf_c2 : ContDiffOn ℝ 2 f (Ioi 0 \ {1, 3}) := by
    refine contDiffOn_of_locally_contDiffOn fun x hx ↦ ?_
    rcases lt_or_gt_of_ne (fun h ↦ hx.2 (Or.inl h) : x ≠ 1) with hlt | hgt
    · refine ⟨Iio 1, isOpen_Iio, hlt, (contDiffOn_const (c := (0 : ℝ))).congr fun y hy ↦ ?_⟩
      exact ite_eq_left_iff.mpr fun hn ↦ (hn hy.2.le).elim
    · refine ⟨Ioi 1, isOpen_Ioi, hgt, ?_⟩
      refine ((contDiffOn_const (c := (4 : ℝ))).mul
        ((contDiffOn_id.pow 2).sub contDiffOn_id)).congr fun y hy ↦ ?_
      exact ite_eq_right_iff.mpr fun hle ↦ (hy.2.not_ge hle).elim
  have hf_le1 : ∀ x ≤ 1, f x = 0 := fun x hx ↦ ite_eq_left_iff.mpr fun hn ↦ (hn hx).elim
  have hf_d1 : ∀ y : ℝ, 1 < y → deriv f y = 4 * (2 * y - 1) := fun y hy ↦ by
    have hev : f =ᶠ[𝓝 y] fun z ↦ 4 * (z ^ 2 - z) :=
      eventually_of_mem (Ioi_mem_nhds hy) fun z (hz : 1 < z) ↦
        ite_eq_right_iff.mpr fun hle ↦ (hz.not_ge hle).elim
    have hd : HasDerivAt (fun z : ℝ ↦ 4 * (z ^ 2 - z)) (4 * (2 * y - 1)) y :=
      (((hasDerivAt_pow 2 y).sub (hasDerivAt_id y)).const_mul 4).congr_deriv (by simp)
    exact (hd.congr_of_eventuallyEq hev).deriv
  have hf_var : ∀ x > 1, max (stockLoanOperator 1 2 0 1 f x) (max (x - 2) 0 - f x) = 0 := by
    intro x hx
    have hev : deriv f =ᶠ[𝓝 x] fun z ↦ 4 * (2 * z - 1) :=
      eventually_of_mem (Ioi_mem_nhds hx) fun z hz ↦ hf_d1 z hz
    have hd2 : deriv (deriv f) x = 8 := by
      have hd : HasDerivAt (fun z : ℝ ↦ 4 * (2 * z - 1)) 8 x :=
        ((((hasDerivAt_id x).const_mul 2).sub_const 1).const_mul 4).congr_deriv (by norm_num)
      exact (hd.congr_of_eventuallyEq hev).deriv
    have hfx : f x = 4 * (x ^ 2 - x) := ite_eq_right_iff.mpr fun hle ↦ (hx.not_ge hle).elim
    have hop : stockLoanOperator 1 2 0 1 f x = 0 := by
      rw [stockLoanOperator_apply, rTilde_def, hf_d1 x hx, hd2, hfx]; ring
    have hle0 : max (x - 2) 0 - f x ≤ 0 := by
      rw [hfx, sub_nonpos, max_le_iff]
      exact ⟨by nlinarith [sq_nonneg (2 * x - 5 / 4)], by nlinarith⟩
    rw [hop, max_eq_left hle0]
  have hval_le := (prop_3_1_stockLoanValue_bounds hW continuous_gluedWienerProcess 1 2 1
    (δ := 0) (q := 2) (a := 1) (x := 2) (by norm_num) (by norm_num) le_rfl (by norm_num)).2
  have hf2 : f 2 = 8 := by
    have h2 : ¬ (2 : ℝ) ≤ 1 := by norm_num
    rw [show f 2 = if (2 : ℝ) ≤ 1 then 0 else 4 * ((2 : ℝ) ^ 2 - 2) from rfl,
      ite_eq_right_iff.mpr fun h ↦ (h2 h).elim]
    norm_num
  have hlt : stockLoanValue ℱ stdWienerInfinitePi gluedWienerProcess 1 2 0 1 2 1 2 < f 2 := by
    linarith
  refine ⟨ℕ → C(unitInterval, ℝ), inferInstance, stdWienerInfinitePi, inferInstance, ℱ,
    gluedWienerProcess, 1, 2, 0, 1, 2, 1, 3, f, hnt, isBrownianReal_gluedWienerProcess, hW,
    fun ω ↦ ⟨gluedWienerProcess_zero ω, continuous_gluedWienerProcess ω⟩,
    by norm_num, by norm_num, le_rfl, by norm_num, by norm_num, by norm_num, by norm_num,
    Or.inr ⟨rfl, by norm_num⟩, by norm_num, hf_cont, hf_c1, hf_c2, hf_le1, hf_var, hlt, hlt.ne'⟩

end Counterexample

section VerificationHelpers

private lemma hittingAfter_congr_mem {ι : Type*} [ConditionallyCompleteLinearOrderBot ι]
    {Ω E F : Type*} {u : ι → Ω → E} {v : ι → Ω → F} {s : Set E} {t : Set F} {n : ι} {ω : Ω}
    (h : ∀ j, n ≤ j → (u j ω ∈ s ↔ v j ω ∈ t)) :
    hittingAfter u s n ω = hittingAfter v t n ω := by
  classical
  rw [hittingAfter_def, hittingAfter_def]
  have hset : {i | n ≤ i ∧ u i ω ∈ s} = {i | n ≤ i ∧ v i ω ∈ t} :=
    Set.ext fun i ↦ and_congr_right fun hi ↦ h i hi
  have hex : (∃ j, n ≤ j ∧ u j ω ∈ s) ↔ (∃ j, n ≤ j ∧ v j ω ∈ t) :=
    exists_congr fun j ↦ and_congr_right fun hj ↦ h j hj
  change (if ∃ j, n ≤ j ∧ u j ω ∈ s then ↑(sInf {i | n ≤ i ∧ u i ω ∈ s}) else (⊤ : WithTop ι)) = _
  simp only [hset, hex]

private lemma le_of_le_hittingAfter_Ici {Ω : Type*} {S : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hS : Continuous (S · ω)) {c : ℝ} (hc : S 0 ω < c) {t : ℝ≥0}
    (ht : (t : WithTop ℝ≥0) ≤ hittingAfter S (Ici c) 0 ω) : S t ω ≤ c := by
  by_contra hgt
  have hct : c < S t ω := not_le.mp hgt
  obtain ⟨u, hu, huc⟩ := intermediate_value_Icc (f := fun r : ℝ≥0 ↦ S r ω)
    (bot_le : (0 : ℝ≥0) ≤ t) hS.continuousOn ⟨hc.le, hct.le⟩
  have hut : u < t := hu.2.lt_of_ne fun h ↦ by rw [h] at huc; linarith
  have hhit : hittingAfter S (Ici c) 0 ω < (t : WithTop ℝ≥0) :=
    (hittingAfter_le_of_mem bot_le (show c ≤ S u ω by linarith)).trans_lt
      (WithTop.coe_lt_coe.mpr hut)
  exact hhit.not_ge ht

private lemma le_of_le_hittingAfter_Iic {Ω : Type*} {S : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hS : Continuous (S · ω)) {c : ℝ} (hc : c < S 0 ω) {t : ℝ≥0}
    (ht : (t : WithTop ℝ≥0) ≤ hittingAfter S (Iic c) 0 ω) : c ≤ S t ω := by
  have hhit : hittingAfter S (Iic c) 0 ω = hittingAfter (fun s ω' ↦ -S s ω') (Ici (-c)) 0 ω :=
    hittingAfter_congr_mem fun _ _ ↦ neg_le_neg_iff.symm
  exact neg_le_neg_iff.mp (le_of_le_hittingAfter_Ici hS.neg (neg_lt_neg hc) (hhit ▸ ht))

private lemma eq_of_hittingAfter_Ici_lt_top {Ω : Type*} {S : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hS : Continuous (S · ω)) {c : ℝ} (hc : S 0 ω < c)
    (hfin : hittingAfter S (Ici c) 0 ω < ⊤) :
    S ((hittingAfter S (Ici c) 0 ω).untopD 0) ω = c := by
  obtain ⟨u, hu_eq, _, hu_mem⟩ := isClosed_Ici.exists_hittingAfter_eq hS hfin.ne
  have huntop : (hittingAfter S (Ici c) 0 ω).untopD 0 = u := by rw [hu_eq, WithTop.untopD_coe]
  have hu_pos : 0 < u := pos_iff_ne_zero.mpr fun h0 ↦ (mem_Ici.mp (h0 ▸ hu_mem)).not_gt hc
  have hne : (𝓝[<] u).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hu_pos⟩
  have hle : S u ω ≤ c := le_of_tendsto hS.continuousAt.continuousWithinAt.tendsto
    (eventually_nhdsWithin_of_forall fun t ht ↦
      le_of_le_hittingAfter_Ici hS hc (hu_eq ▸ WithTop.coe_le_coe.mpr (mem_Iio.mp ht).le))
  exact huntop ▸ le_antisymm hle (mem_Ici.mp hu_mem)

private lemma eq_of_hittingAfter_Iic_lt_top {Ω : Type*} {S : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hS : Continuous (S · ω)) {c : ℝ} (hc : c < S 0 ω)
    (hfin : hittingAfter S (Iic c) 0 ω < ⊤) :
    S ((hittingAfter S (Iic c) 0 ω).untopD 0) ω = c := by
  have hhit : hittingAfter S (Iic c) 0 ω = hittingAfter (fun s ω' ↦ -S s ω') (Ici (-c)) 0 ω :=
    hittingAfter_congr_mem fun _ _ ↦ neg_le_neg_iff.symm
  have h := eq_of_hittingAfter_Ici_lt_top hS.neg (neg_lt_neg hc) (hhit ▸ hfin)
  rw [← hhit] at h; exact neg_inj.mp h

private lemma zero_lt_hittingAfter_Iic {Ω : Type*} {S : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hS : Continuous (S · ω)) {a : ℝ} (ha : a < S 0 ω) :
    (0 : WithTop ℝ≥0) < hittingAfter S (Iic a) 0 ω := by
  refine not_le.mp fun hle ↦ ?_
  rw [← WithTop.coe_zero, IsClosed.hittingAfter_le_iff isClosed_Iic hS] at hle
  obtain ⟨u, ⟨hu0, hu0'⟩, hua⟩ := hle
  rw [le_antisymm hu0' hu0] at hua
  exact hua.not_gt ha

private lemma measurable_stockLoanPayoff {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} (hW : Adapted ℱ W)
    (hcont : ∀ ω, Continuous (W · ω)) (r γ δ σ q a x : ℝ)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) :
    Measurable (stockLoanPayoff r γ δ σ q a x W τ) := by
  let S := discountedStockPrice x r γ δ σ W
  have hS_prog : IsStronglyProgressive ℱ S :=
    (stronglyAdapted_discountedStockPrice hW x r γ δ σ).isStronglyProgressive_of_continuous
      (continuous_discountedStockPrice x r γ δ σ hcont)
  have hτa := isStoppingTime_lowerTerminationTime hW hcont x r γ δ σ a
  have hlt_meas : MeasurableSet {ω | τ ω < lowerTerminationTime x r γ δ σ a W ω} :=
    measurableSet_lt hτ.measurable' hτa.measurable'
  have huntop_meas : Measurable fun ω ↦ (((τ ω).untopD 0 : ℝ≥0) : ℝ) :=
    NNReal.continuous_coe.measurable.comp (hτ.measurable'.untopD 0)
  have hstop_meas : Measurable (stoppedValue S τ) :=
    (measurable_stoppedValue hS_prog hτ).mono hτ.measurableSpace_le le_rfl
  have heq : stockLoanPayoff r γ δ σ q a x W τ = fun ω ↦
      if τ ω < lowerTerminationTime x r γ δ σ a W ω then
        Real.exp (-rTilde r γ * (((τ ω).untopD 0 : ℝ≥0) : ℝ)) *
          max (stoppedValue S τ ω - q) 0 else 0 := by
    ext ω; rw [stockLoanPayoff_apply]; split_ifs with hlt
    · obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hlt)
      simp only [stoppedValue, ← ht, WithTop.untopD_coe]; rfl
    · rfl
  rw [heq]
  exact Measurable.ite hlt_meas ((Real.continuous_exp.measurable.comp
    (measurable_const.mul huntop_meas)).mul ((hstop_meas.sub_const q).max measurable_const))
    measurable_const

private lemma isFilteredPreBrownianReal_zero_start {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) :
    let W₀ : ℝ≥0 → Ω → ℝ := fun t ω ↦ if W 0 ω = 0 then W t ω else 0
    IsFilteredPreBrownianReal ℱ W₀ P := by
  intro W₀
  have h0_set : MeasurableSet[ℱ 0] {ω | W 0 ω = 0} :=
    (hW.adapted 0) (measurableSet_singleton (0 : ℝ))
  have hW₀_ad : Adapted ℱ W₀ := fun t ↦
    Measurable.ite (ℱ.mono bot_le _ h0_set) (hW.adapted t) measurable_const
  refine hW.congr hW₀_ad fun t ↦ ?_
  filter_upwards [hW.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω h0
  exact (ite_eq_left_iff.mpr fun hn ↦ (hn h0).elim).symm

private lemma lowerTerminationTime_eq_drifted {Ω : Type*} {r γ δ σ a x : ℝ}
    (ha : 0 < a) (hax : a ≤ x) (hσ : 0 < σ) (W : ℝ≥0 → Ω → ℝ) {ω : Ω} (h0 : W 0 ω = 0) :
    let W₀ : ℝ≥0 → Ω → ℝ := fun t ω' ↦ if W 0 ω' = 0 then W t ω' else 0
    let μ : ℝ := driftParam r γ δ σ
    let a₁ : ℝ := (1 / σ) * Real.log (a / x)
    lowerTerminationTime x r γ δ σ a W ω = driftedLowerHitTime W₀ μ 0 a₁ ω := by
  intro W₀ μ a₁
  have hx : 0 < x := ha.trans_le hax
  rw [lowerTerminationTime_apply, driftedLowerHitTime_apply, lowerHitTime_def]
  refine hittingAfter_congr_mem fun j _ ↦ ?_
  simp only [mem_Iic, mem_Ici, zero_sub, neg_le_neg_iff]
  have hW₀j : W₀ j ω = W j ω := by dsimp only [W₀]; exact ite_eq_left_iff.mpr fun hn ↦ (hn h0).elim
  rw [discountedStockPrice_eq_exp_drifted x r γ δ hσ.ne' W j ω, driftedProcess_apply, hW₀j]
  have hdiv : 0 < a / x := div_pos ha hx
  calc x * Real.exp (σ * (W j ω + μ * (j : ℝ))) ≤ a
      ↔ Real.exp (σ * (W j ω + μ * (j : ℝ))) ≤ a / x := by rw [← le_div_iff₀' hx]
    _ ↔ σ * (W j ω + μ * (j : ℝ)) ≤ Real.log (a / x) := (Real.le_log_iff_exp_le hdiv).symm
    _ ↔ W j ω + μ * (j : ℝ) ≤ (1 / σ) * Real.log (a / x) := by
        rw [one_div, inv_mul_eq_div, le_div_iff₀' hσ]

private lemma upperExerciseTime_eq_drifted {Ω : Type*} {r γ δ σ b x : ℝ}
    (hx : 0 < x) (hxb : x ≤ b) (hσ : 0 < σ) (W : ℝ≥0 → Ω → ℝ) {ω : Ω} (h0 : W 0 ω = 0) :
    let W₀ : ℝ≥0 → Ω → ℝ := fun t ω' ↦ if W 0 ω' = 0 then W t ω' else 0
    let μ : ℝ := driftParam r γ δ σ
    let b₁ : ℝ := (1 / σ) * Real.log (b / x)
    upperExerciseTime x r γ δ σ b W ω = driftedUpperHitTime W₀ μ 0 b₁ ω := by
  intro W₀ μ b₁
  have hb : 0 < b := hx.trans_le hxb
  rw [upperExerciseTime_apply, driftedUpperHitTime_apply, upperHitTime_def]
  refine hittingAfter_congr_mem fun j _ ↦ ?_
  simp only [mem_Ici, sub_zero]
  have hW₀j : W₀ j ω = W j ω := by dsimp only [W₀]; exact ite_eq_left_iff.mpr fun hn ↦ (hn h0).elim
  rw [discountedStockPrice_eq_exp_drifted x r γ δ hσ.ne' W j ω, driftedProcess_apply, hW₀j]
  have hdiv : 0 < b / x := div_pos hb hx
  calc b ≤ x * Real.exp (σ * (W j ω + μ * (j : ℝ)))
      ↔ b / x ≤ Real.exp (σ * (W j ω + μ * (j : ℝ))) := by rw [div_le_iff₀' hx]
    _ ↔ Real.log (b / x) ≤ σ * (W j ω + μ * (j : ℝ)) := (Real.log_le_iff_le_exp hdiv).symm
    _ ↔ (1 / σ) * Real.log (b / x) ≤ W j ω + μ * (j : ℝ) := by
        rw [one_div, inv_mul_eq_div, div_le_iff₀' hσ]

private lemma ae_exit_lt_top_and_integrable_exp_half_sq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    {r γ δ σ a x b : ℝ} (ha : 0 < a) (hax : a < x) (hxb : x < b) (hσ : 0 < σ) :
    let τa := lowerTerminationTime x r γ δ σ a W
    let τb := upperExerciseTime x r γ δ σ b W
    let μ := driftParam r γ δ σ
    (∀ᵐ ω ∂P, min (τa ω) (τb ω) < ⊤) ∧ (∀ᵐ ω ∂P, τa ω ≠ τb ω) ∧
    Integrable (fun ω ↦ Real.exp ((μ ^ 2 / 2) *
      (((min (τa ω) (τb ω)).untopD 0 : ℝ≥0) : ℝ))) P := by
  intro τa τb μ
  have hx : 0 < x := ha.trans hax
  let W₀ : ℝ≥0 → Ω → ℝ := fun t ω ↦ if W 0 ω = 0 then W t ω else 0
  have hW₀ := isFilteredPreBrownianReal_zero_start hW
  have hcont_W₀ : ∀ ω, Continuous (W₀ · ω) := fun ω ↦ by
    dsimp [W₀]; split_ifs
    · exact hcont ω
    · exact continuous_const
  have h0_W₀ : ∀ ω, W₀ 0 ω = 0 := fun ω ↦ by dsimp [W₀]; split_ifs with h <;> simp [h]
  let a₁ : ℝ := (1 / σ) * Real.log (a / x)
  let b₁ : ℝ := (1 / σ) * Real.log (b / x)
  have ha₁ : a₁ < 0 := mul_neg_of_pos_of_neg (one_div_pos.mpr hσ)
    (Real.log_neg (div_pos ha hx) ((div_lt_one hx).mpr hax))
  have hb₁ : 0 < b₁ := mul_pos (one_div_pos.mpr hσ) (Real.log_pos ((one_lt_div hx).mpr hxb))
  have hfin_d := ae_driftedExitIntervalTime_lt_top hW₀ hcont_W₀ h0_W₀ μ ha₁.le hb₁.le
  have hint_d := integrable_exp_half_sq_driftedExitIntervalTime hW₀ hcont_W₀ h0_W₀ μ ha₁.le hb₁.le
  have hae_eq : ∀ᵐ ω ∂P, τa ω = driftedLowerHitTime W₀ μ 0 a₁ ω ∧
      τb ω = driftedUpperHitTime W₀ μ 0 b₁ ω := by
    filter_upwards [hW.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω h0
    exact ⟨lowerTerminationTime_eq_drifted ha hax.le hσ W h0,
      upperExerciseTime_eq_drifted hx hxb.le hσ W h0⟩
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [hae_eq, hfin_d] with ω ⟨h1, h2⟩ hfin
    rw [driftedExitIntervalTime_apply, exitIntervalTime_def, ← driftedLowerHitTime_apply,
      ← driftedUpperHitTime_apply] at hfin
    rwa [h1, h2]
  · filter_upwards [hae_eq, hfin_d] with ω ⟨h1, h2⟩ hfin
    rw [h1, h2]
    exact driftedLowerHitTime_ne_driftedUpperHitTime_of_lt (hcont_W₀ ω) (h0_W₀ ω)
      ha₁.le hb₁.le (ha₁.trans hb₁) hfin
  · refine hint_d.congr ?_
    filter_upwards [hae_eq] with ω ⟨h1, h2⟩
    rw [driftedExitIntervalTime_apply, exitIntervalTime_def, ← driftedLowerHitTime_apply,
      ← driftedUpperHitTime_apply, ← h1, ← h2]

private lemma tendsto_hittingAfter_Ici_of_tendsto_lt {Ω : Type*} {S : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hS : Continuous (S · ω)) {x b : ℝ} (hS0 : S 0 ω = x) {u : ℕ → ℝ}
    (hu_gt : ∀ n, x < u n) (hu_lt : ∀ n, u n < b) (hu_mono : Monotone u)
    (hu_tend : Tendsto u atTop (𝓝 b)) (hfin : hittingAfter S (Ici b) 0 ω < ⊤) :
    Tendsto (fun n ↦ (hittingAfter S (Ici (u n)) 0 ω).untopD 0) atTop
      (𝓝 ((hittingAfter S (Ici b) 0 ω).untopD 0)) := by
  obtain ⟨t_b, ht_b⟩ := WithTop.ne_top_iff_exists.mp hfin.ne
  have hτ_le : ∀ n, hittingAfter S (Ici (u n)) 0 ω ≤ hittingAfter S (Ici b) 0 ω := fun n ↦ by
    obtain ⟨t, ht, _, hSt⟩ := isClosed_Ici.exists_hittingAfter_eq hS hfin.ne
    rw [ht]; exact hittingAfter_le_of_mem bot_le ((hu_lt n).le.trans hSt)
  have hτ_ub : ∀ n, (hittingAfter S (Ici (u n)) 0 ω).untopD 0 ≤ t_b := fun n ↦ by
    obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp ((hτ_le n).trans_lt hfin).ne
    rw [← ht, WithTop.untopD_coe]
    exact WithTop.coe_le_coe.mp (ht ▸ (hτ_le n).trans_eq ht_b.symm)
  have hτ_mono : Monotone fun n ↦ (hittingAfter S (Ici (u n)) 0 ω).untopD 0 := fun m₁ m₂ hm ↦ by
    have hfin2 : hittingAfter S (Ici (u m₂)) 0 ω < ⊤ := (hτ_le m₂).trans_lt hfin
    obtain ⟨t₂, ht₂, _, hSt₂⟩ := isClosed_Ici.exists_hittingAfter_eq hS hfin2.ne
    have h1 : hittingAfter S (Ici (u m₁)) 0 ω ≤ hittingAfter S (Ici (u m₂)) 0 ω := by
      rw [ht₂]; exact hittingAfter_le_of_mem bot_le ((hu_mono hm).trans hSt₂)
    obtain ⟨t₁, ht₁⟩ := WithTop.ne_top_iff_exists.mp (h1.trans_lt hfin2).ne
    dsimp only; rw [← ht₁, ht₂, WithTop.untopD_coe, WithTop.untopD_coe]
    exact WithTop.coe_le_coe.mp (ht₁ ▸ ht₂ ▸ h1)
  obtain ⟨t_star, h_star⟩ := (tendsto_atTop_of_monotone hτ_mono).resolve_left fun htop ↦ by
    obtain ⟨m, hm⟩ := (tendsto_atTop.mp htop (t_b + 1)).exists
    exact (hτ_ub m).not_gt ((lt_add_of_pos_right t_b zero_lt_one).trans_le hm)
  have h_star_le : t_star ≤ t_b := le_of_tendsto h_star (.of_forall hτ_ub)
  have hS_eq : ∀ n, S ((hittingAfter S (Ici (u n)) 0 ω).untopD 0) ω = u n := fun n ↦
    eq_of_hittingAfter_Ici_lt_top hS (hS0.symm ▸ hu_gt n) ((hτ_le n).trans_lt hfin)
  have hS_star : S t_star ω = b :=
    tendsto_nhds_unique ((hS.tendsto t_star).comp h_star) (hu_tend.congr fun n ↦ (hS_eq n).symm)
  have htb_le : t_b ≤ t_star := WithTop.coe_le_coe.mp
    (ht_b ▸ hittingAfter_le_of_mem bot_le (show b ≤ S t_star ω by linarith))
  rw [← ht_b, WithTop.untopD_coe]
  rwa [le_antisymm h_star_le htb_le] at h_star

private lemma tendsto_hittingAfter_Iic_of_tendsto_gt {Ω : Type*} {S : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hS : Continuous (S · ω)) {a x : ℝ} (hS0 : S 0 ω = x) {l : ℕ → ℝ}
    (hl_gt : ∀ n, a < l n) (hl_lt : ∀ n, l n < x) (hl_anti : Antitone l)
    (hl_tend : Tendsto l atTop (𝓝 a)) (hfin : hittingAfter S (Iic a) 0 ω < ⊤) :
    Tendsto (fun n ↦ (hittingAfter S (Iic (l n)) 0 ω).untopD 0) atTop
      (𝓝 ((hittingAfter S (Iic a) 0 ω).untopD 0)) := by
  let S' : ℝ≥0 → Ω → ℝ := fun s ω' ↦ -S s ω'
  have hhit (y : ℝ) : hittingAfter S (Iic y) 0 ω = hittingAfter S' (Ici (-y)) 0 ω :=
    hittingAfter_congr_mem fun _ _ ↦ neg_le_neg_iff.symm
  simpa only [hhit] using tendsto_hittingAfter_Ici_of_tendsto_lt hS.neg (congrArg Neg.neg hS0)
    (fun n ↦ neg_lt_neg (hl_lt n)) (fun n ↦ neg_lt_neg (hl_gt n))
    (fun _ _ hm ↦ neg_le_neg (hl_anti hm)) hl_tend.neg (hhit a ▸ hfin)

end VerificationHelpers

section VariationalVerification

/-- Step 1 superharmonic verification bound (`\label{step1}`): any function `f` continuous on
`(0, ∞)` with `f(y) = 0` for `y ≤ a`, `C¹` on `(a, ∞)`, `C²` on `(a, ∞) \ {b}` with locally
bounded derivatives off `{b}`, satisfying `max (y - q) 0 ≤ f(y)` and `stockLoanOperator f y ≤ 0`
on `(a, ∞) \ {b}` dominates the expected discounted payoff for every stopping time `τ` (and hence
`stockLoanValue`), without requiring `f(y) ≤ y`. -/
theorem thm_3_1_verification_step1
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω))
    {r γ δ σ q a b : ℝ} (ha : 0 < a) {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Ioi 0))
    (hf_le_a : ∀ y ≤ a, f y = 0)
    (hf_c1 : ContDiffOn ℝ 1 f (Ioi a))
    (hf_c2 : ContDiffOn ℝ 2 f (Ioi a \ {b}))
    (hf_bdd : ∀ ⦃l r' : ℝ⦄, a < l → l ≤ r' →
      ∃ B : ℝ, ∀ y ∈ Icc l r' \ ({b} : Set ℝ), |deriv f y| ≤ B ∧ |deriv (deriv f) y| ≤ B)
    (hf_sub : ∀ y ∈ Ici a, max (y - q) 0 ≤ f y)
    (hf_op_le : ∀ y ∈ Ioi a \ {b}, stockLoanOperator r γ δ σ f y ≤ 0)
    (x : ℝ) :
    (∀ {τ : Ω → WithTop ℝ≥0}, IsStoppingTime ℱ τ →
      ∫ ω, stockLoanPayoff r γ δ σ q a x W τ ω ∂P ≤ f x) ∧
    stockLoanValue ℱ P W r γ δ σ q a x ≤ f x := by
  have hstep : ∀ {τ : Ω → WithTop ℝ≥0}, IsStoppingTime ℱ τ →
      ∫ ω, stockLoanPayoff r γ δ σ q a x W τ ω ∂P ≤ f x := by
    intro τ hτ
    rcases le_or_gt x a with hxa | hax
    · have hae : stockLoanPayoff r γ δ σ q a x W τ =ᵐ[P] fun _ ↦ 0 := by
        filter_upwards [hW.toIsPreBrownianReal.ae_geometricBrownianMotion_zero x (r - γ - δ) σ]
          with ω hω
        have hhit : lowerTerminationTime x r γ δ σ a W ω ≤ 0 := by
          rw [lowerTerminationTime_apply]
          exact hittingAfter_le_of_mem le_rfl (by rw [discountedStockPrice_apply, hω]; exact hxa)
        exact stockLoanPayoff_of_le (hhit.trans bot_le)
      rw [integral_congr_ae hae, integral_zero, hf_le_a x hxa]
    · have hg_cont : ContinuousOn f (Ici a) := hf_cont.mono fun y hy ↦ ha.trans_le hy
      have hg_nn : ∀ y ∈ Ici a, 0 ≤ f y := fun y hy ↦ le_trans (le_max_right _ _) (hf_sub y hy)
      have hs_eq : (({b} : Finset ℝ) : Set ℝ) = {b} := Finset.coe_singleton b
      have hg_c2 : ContDiffOn ℝ 2 f (Ioi a \ (({b} : Finset ℝ) : Set ℝ)) := hs_eq ▸ hf_c2
      have hg_kinks : ∀ c ∈ ({b} : Finset ℝ), c ∈ Ioi a → ∃ dL dR : ℝ,
          Tendsto (deriv f) (𝓝[<] c) (𝓝 dL) ∧ Tendsto (deriv f) (𝓝[>] c) (𝓝 dR) ∧ dR ≤ dL := by
        intro c hc hca
        rw [Finset.mem_singleton] at hc; obtain rfl := hc
        have hd_cd : ContDiffOn ℝ (0 : WithTop ℕ∞) (deriv f) (Ioi a) :=
          ((contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi).mp hf_c1).2.2
        have hd_at := ((contDiffOn_zero.mp hd_cd).continuousWithinAt hca).continuousAt
          (Ioi_mem_nhds hca)
        exact ⟨deriv f c, deriv f c, hd_at.tendsto.mono_left nhdsWithin_le_nhds,
          hd_at.tendsto.mono_left nhdsWithin_le_nhds, le_rfl⟩
      have hg_bdd : ∀ ⦃l r' : ℝ⦄, a < l → l ≤ r' → ∃ B : ℝ,
          ∀ y ∈ Icc l r' \ (({b} : Finset ℝ) : Set ℝ),
            |deriv f y| ≤ B ∧ |deriv (deriv f) y| ≤ B := fun l r' hl hlr ↦ by
        simpa only [hs_eq] using hf_bdd hl hlr
      have hg_le : ∀ y ∈ Ioi a \ (({b} : Finset ℝ) : Set ℝ),
          gbmOperator (rTilde r γ) δ σ f y ≤ 0 := fun y hy ↦ by
        rw [hs_eq] at hy
        rw [gbmOperator_apply, ← stockLoanOperator_apply]
        exact hf_op_le y hy
      have hΦ_nn : ∀ᵐ ω ∂P, 0 ≤ stockLoanPayoff r γ δ σ q a x W τ ω :=
        .of_forall (stockLoanPayoff_nonneg r γ δ σ q a x W τ)
      have hΦ_le : ∀ᵐ ω ∂P,
          let S := geometricBrownianMotion x (rTilde r γ - δ) σ W
          let τa := hittingAfter S (Iic a) 0
          stockLoanPayoff r γ δ σ q a x W τ ω ≤ if min (τ ω) (τa ω) < ⊤ then
            Real.exp (-rTilde r γ * (((min (τ ω) (τa ω)).untopD 0 : ℝ≥0) : ℝ)) *
              f (S ((min (τ ω) (τa ω)).untopD 0) ω) else 0 := by
        filter_upwards [hW.toIsPreBrownianReal.ae_geometricBrownianMotion_zero x (r - γ - δ) σ]
          with ω hS0
        dsimp only
        have hS_cont : Continuous (geometricBrownianMotion x (rTilde r γ - δ) σ W · ω) := by
          simpa only [← discountedStockPrice_def, rTilde_def r γ] using
            continuous_discountedStockPrice x r γ δ σ hcont ω
        have hS0' : geometricBrownianMotion x (rTilde r γ - δ) σ W 0 ω = x := by
          simpa [rTilde_def r γ] using hS0
        by_cases hlt : τ ω < lowerTerminationTime x r γ δ σ a W ω
        · have hlt' : τ ω <
              hittingAfter (geometricBrownianMotion x (rTilde r γ - δ) σ W) (Iic a) 0 ω := by
            rwa [lowerTerminationTime_apply, discountedStockPrice_def, ← rTilde_def r γ] at hlt
          have hfin : τ ω < ⊤ := hlt'.trans_le le_top
          obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hfin.ne
          rw [min_eq_left hlt'.le, ite_eq_left_iff.mpr fun hn ↦ (hn hfin).elim,
            stockLoanPayoff_of_lt hlt, ← ht, WithTop.untopD_coe, discountedStockPrice_def,
            ← rTilde_def r γ]
          exact mul_le_mul_of_nonneg_left (hf_sub _ (le_of_le_hittingAfter_Iic hS_cont
            (hS0'.symm ▸ hax) (ht ▸ hlt'.le))) (Real.exp_pos _).le
        · rw [stockLoanPayoff_of_le (not_lt.mp hlt)]
          split_ifs with hfin
          · obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hfin.ne
            rw [← ht, WithTop.untopD_coe]
            exact mul_nonneg (Real.exp_pos _).le (hg_nn _ (le_of_le_hittingAfter_Iic hS_cont
              (hS0'.symm ▸ hax) (ht ▸ min_le_right _ _)))
          · exact le_rfl
      exact expected_discounted_stopped_le_of_piecewise_concavity hW hcont hax hg_cont hg_nn hg_c2
        hg_kinks hg_bdd hg_le hτ hΦ_nn hΦ_le
  refine ⟨hstep, ?_⟩
  rw [stockLoanValue_def]
  exact csSup_le ⟨∫ ω, stockLoanPayoff r γ δ σ q a x W (fun _ ↦ ⊤) ω ∂P,
    ⟨fun _ ↦ ⊤, fun t ↦ by simp, rfl⟩⟩ fun _ ⟨_, hτ, hv⟩ ↦ hv ▸ hstep hτ

/-- Integrability of `stockLoanPayoff` stopped at `upperExerciseTime x r γ δ σ b W` in the
standing regime. -/
theorem stockLoanPayoff_upperExerciseTime_integrable
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) [IsProbabilityMeasure P]
    (hcont : ∀ ω, Continuous (W · ω))
    {r γ δ σ q a b : ℝ} (ha : 0 < a) (hσ : 0 < σ)
    (hreg : (0 < δ ∧ 0 ≤ γ - r + δ) ∨ (δ = 0 ∧ σ ^ 2 / 2 < γ - r))
    (x : ℝ) :
    Integrable (stockLoanPayoff r γ δ σ q a x W (upperExerciseTime x r γ δ σ b W)) P := by
  let τb := upperExerciseTime x r γ δ σ b W
  let τa := lowerTerminationTime x r γ δ σ a W
  have hτb_st := isStoppingTime_upperExerciseTime hW.adapted hcont x r γ δ σ b
  have hmeas := measurable_stockLoanPayoff hW.adapted hcont r γ δ σ q a x hτb_st
  rcases le_or_gt x a with hxa | hax
  · have hae : stockLoanPayoff r γ δ σ q a x W τb =ᵐ[P] fun _ ↦ 0 := by
      filter_upwards [hW.toIsPreBrownianReal.ae_geometricBrownianMotion_zero x (r - γ - δ) σ]
        with ω hω
      have hhit : τa ω ≤ 0 := by
        dsimp only [τa]; rw [lowerTerminationTime_apply]
        exact hittingAfter_le_of_mem le_rfl (by rw [discountedStockPrice_apply, hω]; exact hxa)
      exact stockLoanPayoff_of_le (hhit.trans bot_le)
    exact (integrable_zero Ω ℝ P).congr hae.symm
  · rcases le_or_gt b x with hbx | hxb
    · have hae : stockLoanPayoff r γ δ σ q a x W τb =ᵐ[P] fun _ ↦ max (x - q) 0 := by
        filter_upwards [hW.toIsPreBrownianReal.ae_geometricBrownianMotion_zero x (r - γ - δ) σ]
          with ω hω
        have hS0 : discountedStockPrice x r γ δ σ W 0 ω = x := by
          rw [discountedStockPrice_apply, hω]
        have hτb0 : τb ω = 0 := by
          dsimp only [τb]; rw [upperExerciseTime_apply]
          exact le_antisymm (hittingAfter_le_of_mem le_rfl (by rw [hS0]; exact hbx)) bot_le
        have hτa_pos : (0 : WithTop ℝ≥0) < τa ω := by
          dsimp only [τa]; rw [lowerTerminationTime_apply]
          exact zero_lt_hittingAfter_Iic (continuous_discountedStockPrice x r γ δ σ hcont ω)
            (hS0.symm ▸ hax)
        rw [stockLoanPayoff_of_lt (hτb0.symm ▸ hτa_pos), hτb0, ← WithTop.coe_zero,
          WithTop.untopD_coe, NNReal.coe_zero, mul_zero, Real.exp_zero, one_mul, hS0]
      exact (integrable_const (max (x - q) 0)).congr hae.symm
    · obtain ⟨hfin, _, hint_dom⟩ :=
        ae_exit_lt_top_and_integrable_exp_half_sq hW hcont ha hax hxb hσ
      have hΔ : 0 < discriminant r γ δ σ := discriminant_pos hσ hreg
      have hlam_le : -rTilde r γ ≤ driftParam r γ δ σ ^ 2 / 2 := by
        rw [← lambdaParam_eq_neg_rTilde]
        linarith [discriminant_def r γ δ σ ▸ hΔ]
      refine (hint_dom.const_mul (max (b - q) 0)).mono' hmeas.aestronglyMeasurable ?_
      filter_upwards [hW.toIsPreBrownianReal.ae_geometricBrownianMotion_zero x (r - γ - δ) σ,
        hfin] with ω hω hfin_ω
      have hS_cont := continuous_discountedStockPrice x r γ δ σ hcont ω
      have hS0 : discountedStockPrice x r γ δ σ W 0 ω = x := by
        rw [discountedStockPrice_apply, hω]
      rw [Real.norm_eq_abs, abs_of_nonneg (stockLoanPayoff_nonneg r γ δ σ q a x W τb ω)]
      by_cases hlt : τb ω < τa ω
      · have hτb_fin0 : τb ω < ⊤ := min_eq_right hlt.le ▸ hfin_ω
        have hτb_fin : hittingAfter (discountedStockPrice x r γ δ σ W) (Ici b) 0 ω < ⊤ := by
          rwa [← upperExerciseTime_apply]
        have hSb : discountedStockPrice x r γ δ σ W ((τb ω).untopD 0) ω = b := by
          dsimp only [τb]; rw [upperExerciseTime_apply]
          exact eq_of_hittingAfter_Ici_lt_top hS_cont (hS0.symm ▸ hxb) hτb_fin
        rw [stockLoanPayoff_of_lt hlt, hSb, mul_comm]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (le_max_right _ _)
        rw [min_eq_right hlt.le]
        exact mul_le_mul_of_nonneg_right hlam_le (NNReal.coe_nonneg _)
      · rw [stockLoanPayoff_of_le (not_lt.mp hlt)]
        exact mul_nonneg (le_max_right _ _) (Real.exp_pos _).le

/-- Integral of `stockLoanPayoff` at `upperExerciseTime x r γ δ σ b W` equals
`(b - q) * ∫_{τ_b < τ_a} exp (-rTilde * τ_b) dP` for `a < x < b` and `q ≤ b`. -/
theorem integral_stockLoanPayoff_upperExerciseTime
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω))
    {r γ δ σ q a b : ℝ} (ha : 0 < a) (hσ : 0 < σ)
    (hqb : q ≤ b) {x : ℝ} (hax : a < x) (hxb : x < b) :
    ∫ ω, stockLoanPayoff r γ δ σ q a x W (upperExerciseTime x r γ δ σ b W) ω ∂P =
      (b - q) * ∫ ω in {ω | upperExerciseTime x r γ δ σ b W ω <
          lowerTerminationTime x r γ δ σ a W ω},
        Real.exp (-rTilde r γ *
          (((upperExerciseTime x r γ δ σ b W ω).untopD 0 : ℝ≥0) : ℝ)) ∂P := by
  let τb := upperExerciseTime x r γ δ σ b W
  let τa := lowerTerminationTime x r γ δ σ a W
  let A : Set Ω := {ω | τb ω < τa ω}
  have hA_meas : MeasurableSet A := measurableSet_lt
    (isStoppingTime_upperExerciseTime hW.adapted hcont x r γ δ σ b).measurable'
    (isStoppingTime_lowerTerminationTime hW.adapted hcont x r γ δ σ a).measurable'
  obtain ⟨hfin, _, _⟩ := ae_exit_lt_top_and_integrable_exp_half_sq hW hcont ha hax hxb hσ
  have hae : stockLoanPayoff r γ δ σ q a x W τb =ᵐ[P]
      A.indicator (fun ω ↦ (b - q) *
        Real.exp (-rTilde r γ * (((τb ω).untopD 0 : ℝ≥0) : ℝ))) := by
    filter_upwards [hW.toIsPreBrownianReal.ae_geometricBrownianMotion_zero x (r - γ - δ) σ,
      hfin] with ω hω hfin_ω
    have hS0 : discountedStockPrice x r γ δ σ W 0 ω = x := by
      rw [discountedStockPrice_apply, hω]
    by_cases hlt : τb ω < τa ω
    · have hτb_fin0 : τb ω < ⊤ := min_eq_right hlt.le ▸ hfin_ω
      have hτb_fin : hittingAfter (discountedStockPrice x r γ δ σ W) (Ici b) 0 ω < ⊤ := by
        rwa [← upperExerciseTime_apply]
      have hSb : discountedStockPrice x r γ δ σ W ((τb ω).untopD 0) ω = b := by
        dsimp only [τb]; rw [upperExerciseTime_apply]
        exact eq_of_hittingAfter_Ici_lt_top (continuous_discountedStockPrice x r γ δ σ hcont ω)
          (hS0.symm ▸ hxb) hτb_fin
      rw [indicator_of_mem hlt, stockLoanPayoff_of_lt hlt, hSb,
        max_eq_left (sub_nonneg.mpr hqb), mul_comm]
    · rw [indicator_of_notMem hlt, stockLoanPayoff_of_le (not_lt.mp hlt)]
  rw [integral_congr_ae hae, integral_indicator hA_meas, integral_const_mul]

private lemma integral_stopped_local_Ioo_eq
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) [IsProbabilityMeasure P]
    (hcont : ∀ ω, Continuous (W · ω))
    {r γ δ σ a b x : ℝ} (ha : 0 < a) (hσ : 0 < σ)
    {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Ioi 0)) (hf_c2 : ContDiffOn ℝ 2 f (Ioi a \ {b}))
    (hf_bdd : ∀ ⦃l r' : ℝ⦄, a < l → l ≤ r' →
      ∃ B : ℝ, ∀ y ∈ Icc l r' \ ({b} : Set ℝ), |deriv f y| ≤ B ∧ |deriv (deriv f) y| ≤ B)
    (hf_nn : ∀ y ∈ Ioo a b, 0 ≤ f y) (hf_growth : ∀ y ∈ Ici a, f y ≤ y)
    (hf_op_eq : ∀ y ∈ Ioo a b, stockLoanOperator r γ δ σ f y = 0)
    {l u : ℝ} (hal : a < l) (hlx : l < x) (hxu : x < u) (hub : u < b) (n : ℕ) :
    let S := discountedStockPrice x r γ δ σ W
    let π := fun ω ↦ min (min (hittingAfter S (Iic l) 0 ω) (hittingAfter S (Ici u) 0 ω))
      ((n : ℝ≥0) : WithTop ℝ≥0)
    Integrable (fun ω ↦ Real.exp (-rTilde r γ * (((π ω).untopD 0 : ℝ≥0) : ℝ)) *
        f (S ((π ω).untopD 0) ω)) P ∧
      ∫ ω, Real.exp (-rTilde r γ * (((π ω).untopD 0 : ℝ≥0) : ℝ)) *
        f (S ((π ω).untopD 0) ω) ∂P = f x := by
  intro S π
  let ρ : Ω → WithTop ℝ≥0 := fun ω ↦
    min (hittingAfter S (Iic l) 0 ω) (hittingAfter S (Ici u) 0 ω)
  have hS_cont : ∀ ω, Continuous (S · ω) := continuous_discountedStockPrice x r γ δ σ hcont
  have hS_ad : Adapted ℱ S := (stronglyAdapted_discountedStockPrice hW.adapted x r γ δ σ).adapted
  have hρ_st : IsStoppingTime ℱ ρ :=
    (hS_ad.isStoppingTime_hittingAfter_of_isClosed hS_cont isClosed_Iic 0).min
      (hS_ad.isStoppingTime_hittingAfter_of_isClosed hS_cont isClosed_Ici 0)
  have hS_eq : geometricBrownianMotion x (rTilde r γ - δ) σ W = S := by
    dsimp only [S]; rw [rTilde_def, discountedStockPrice_def]
  have hS_ito : IsItoProcess ℱ W P S (fun t ω ↦ (rTilde r γ - δ) * S t ω)
      (fun t ω ↦ σ * S t ω) := hS_eq ▸ isItoProcess_geometricBrownianMotion x (rTilde r γ - δ) σ hW
    (.of_forall hcont) (hW.adapted.stronglyAdapted.isStronglyPredictable_of_continuous hcont)
  let F : ℝ → ℝ := (Ioo a b).piecewise f 0
  have hF_cd : ContDiffOn ℝ 2 F (Ioo a b) :=
    (hf_c2.mono (fun _ hy ↦ ⟨hy.1, hy.2.ne⟩ : Ioo a b ⊆ Ioi a \ {b})).congr
      fun _ hy ↦ Set.piecewise_eq_of_mem _ _ _ hy
  have hF_meas : Measurable F :=
    (hf_cont.mono (fun _ hy ↦ ha.trans hy.1 : Ioo a b ⊆ Ioi 0)).measurable_piecewise
      continuousOn_const measurableSet_Ioo
  have hS0_ae : ∀ᵐ ω ∂P, S 0 ω = x := by
    filter_upwards [hW.toIsPreBrownianReal.ae_geometricBrownianMotion_zero x (r - γ - δ) σ]
      with ω h0
    simpa [S] using h0
  have h_in_Icc : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ π ω → S t ω ∈ Icc l u := by
    filter_upwards [hS0_ae] with ω hS0 t ht
    exact ⟨le_of_le_hittingAfter_Iic (hS_cont ω) (hS0.symm ▸ hlx)
        (ht.trans ((min_le_left _ _).trans (min_le_left _ _))),
      le_of_le_hittingAfter_Ici (hS_cont ω) (hS0.symm ▸ hxu)
        (ht.trans ((min_le_left _ _).trans (min_le_right _ _)))⟩
  have hIcc_U : Icc l u ⊆ Ioo a b := fun _ hy ↦ ⟨hal.trans_le hy.1, hy.2.trans_lt hub⟩
  have hXU : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ π ω → S t ω ∈ Ioo a b :=
    h_in_Icc.mono fun _ hω t ht ↦ hIcc_U (hω t ht)
  have hF_eq : ∀ y ∈ Ioo a b, F y = f y := fun _ hy ↦ Set.piecewise_eq_of_mem _ _ _ hy
  have hF_d1 : ∀ y ∈ Ioo a b, deriv F y = deriv f y := fun y hy ↦
    Filter.EventuallyEq.deriv_eq (eventually_of_mem (isOpen_Ioo.mem_nhds hy) hF_eq)
  have hF_d2 : ∀ y ∈ Ioo a b, deriv (deriv F) y = deriv (deriv f) y := fun y hy ↦
    Filter.EventuallyEq.deriv_eq (eventually_of_mem (isOpen_Ioo.mem_nhds hy) hF_d1)
  have hF_bdd : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ π ω → |F (S t ω)| ≤ u :=
    h_in_Icc.mono fun _ hω t ht ↦ by
      have hmem := hω t ht; have hU := hIcc_U hmem
      rw [hF_eq _ hU, abs_of_nonneg (hf_nn _ hU)]
      exact (hf_growth _ (hal.le.trans hmem.1)).trans hmem.2
  obtain ⟨B, hB⟩ := hf_bdd hal (hlx.trans hxu).le
  have hB_nn : 0 ≤ B := le_trans (abs_nonneg _)
    (hB l ⟨⟨le_rfl, (hlx.trans hxu).le⟩, (hlx.trans (hxu.trans hub)).ne⟩).1
  have hσ_bdd : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ π ω →
      |deriv F (S t ω) * (σ * S t ω)| ≤ B * (σ * u) :=
    h_in_Icc.mono fun ω hω t ht ↦ by
      have hmem := hω t ht; have hU := hIcc_U hmem
      have hne_b : S t ω ∉ ({b} : Set ℝ) := fun h ↦ by
        rw [mem_singleton_iff] at h; linarith [hmem.2, hub]
      rw [hF_d1 _ hU, abs_mul, abs_of_pos (mul_pos hσ (ha.trans hU.1))]
      exact mul_le_mul (hB _ ⟨hmem, hne_b⟩).1 (mul_le_mul_of_nonneg_left hmem.2 hσ.le)
        (mul_pos hσ (ha.trans hU.1)).le hB_nn
  have hL_zero : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, (s : WithTop ℝ≥0) ≤ π ω →
      deriv F (S s ω) * ((rTilde r γ - δ) * S s ω) +
        (1 / 2 : ℝ) * deriv (deriv F) (S s ω) * (σ * S s ω) ^ 2 - rTilde r γ * F (S s ω) = 0 :=
    h_in_Icc.mono fun ω hω s hs ↦ by
      have hU := hIcc_U (hω s hs)
      rw [hF_eq _ hU, hF_d1 _ hU, hF_d2 _ hU]
      have halg : deriv f (S s ω) * ((rTilde r γ - δ) * S s ω) +
          (1 / 2 : ℝ) * deriv (deriv f) (S s ω) * (σ * S s ω) ^ 2 - rTilde r γ * f (S s ω) =
          stockLoanOperator r γ δ σ f (S s ω) := by rw [stockLoanOperator_apply]; ring
      rw [halg, hf_op_eq _ hU]
  have h_le := integral_exp_neg_mul_stoppedProcess_le hS_ito (rTilde r γ) (n : ℝ≥0) hρ_st
    isOpen_Ioo hF_cd hF_meas hXU hF_bdd hσ_bdd le_rfl (hL_zero.mono fun ω hω s hs ↦ (hω s hs).le)
  have h_eq := integral_exp_neg_mul_stoppedProcess_eq hS_ito (rTilde r γ) (n : ℝ≥0) hρ_st
    isOpen_Ioo hF_cd hF_meas hXU hF_bdd hσ_bdd
  have hπ_lt : ∀ ω, π ω < ⊤ := fun ω ↦ (min_le_right _ _).trans_lt (WithTop.coe_lt_top (n : ℝ≥0))
  have h_ae_int : (fun ω ↦ Real.exp (-rTilde r γ * (((π ω).untopD 0 : ℝ≥0) : ℝ)) *
        F (S ((π ω).untopD 0) ω)) =ᵐ[P]
      fun ω ↦ Real.exp (-rTilde r γ * (((π ω).untopD 0 : ℝ≥0) : ℝ)) *
        f (S ((π ω).untopD 0) ω) := by
    filter_upwards [h_in_Icc] with ω hω
    obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp (hπ_lt ω).ne
    rw [← ht, WithTop.untopD_coe, hF_eq _ (hIcc_U (hω t (ht ▸ le_rfl)))]
  have h_F0 : ∫ ω, F (S 0 ω) ∂P = f x := by
    have hae0 : (fun ω ↦ F (S 0 ω)) =ᵐ[P] fun _ ↦ f x := hS0_ae.mono fun ω h0 ↦ by
      dsimp only; rw [h0, hF_eq _ ⟨hal.trans hlx, hxu.trans hub⟩]
    rw [integral_congr_ae hae0, integral_const, smul_eq_mul, probReal_univ, one_mul]
  have hrhs0 : (fun ω ↦ ∫ s in Ioc (0 : ℝ≥0) ((π ω).untopD 0),
      Real.exp (-rTilde r γ * (s : ℝ)) *
        (deriv F (S s ω) * ((rTilde r γ - δ) * S s ω) +
          (1 / 2 : ℝ) * deriv (deriv F) (S s ω) * (σ * S s ω) ^ 2 -
          rTilde r γ * F (S s ω)) ∂TauCeti.nnvolume) =ᵐ[P] fun _ ↦ 0 := by
    filter_upwards [hL_zero] with ω hω
    have hzero : EqOn (fun s : ℝ≥0 ↦ Real.exp (-rTilde r γ * (s : ℝ)) *
        (deriv F (S s ω) * ((rTilde r γ - δ) * S s ω) +
          (1 / 2 : ℝ) * deriv (deriv F) (S s ω) * (σ * S s ω) ^ 2 -
          rTilde r γ * F (S s ω))) (fun _ ↦ 0) (Ioc 0 ((π ω).untopD 0)) := fun s hs ↦ by
      obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp (hπ_lt ω).ne
      have hst : (s : WithTop ℝ≥0) ≤ π ω :=
        calc (s : WithTop ℝ≥0)
            ≤ (((π ω).untopD 0 : ℝ≥0) : WithTop ℝ≥0) := WithTop.coe_le_coe.mpr hs.2
          _ = π ω := by rw [← ht, WithTop.untopD_coe]
      dsimp only; rw [hω s hst, mul_zero]
    rw [setIntegral_congr_fun measurableSet_Ioc hzero, integral_zero]
  change (∫ ω, Real.exp (-rTilde r γ * (((π ω).untopD 0 : ℝ≥0) : ℝ)) *
      F (S ((π ω).untopD 0) ω) ∂P) - ∫ ω, F (S 0 ω) ∂P = _ at h_eq
  rw [integral_congr_ae hrhs0, integral_zero, h_F0, sub_eq_zero] at h_eq
  exact ⟨h_le.1.congr h_ae_int, (integral_congr_ae h_ae_int).symm.trans h_eq⟩

/-- Repaired variational verification theorem (`\label{main}`): adding the linear growth bound
`f(y) ≤ y` (from `\label{inequality}`) together with the free-boundary conditions `L f = 0` on
`(a, b)` and `f(y) = y - q` on `[b, ∞)` identifies `f` with `stockLoanValue` and proves
optimality of `upperExerciseTime`. -/
theorem thm_3_1_verification_repaired
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) [IsProbabilityMeasure P]
    (hcont : ∀ ω, Continuous (W · ω))
    {r γ δ σ q a b : ℝ} (ha : 0 < a) (hσ : 0 < σ)
    (hreg : (0 < δ ∧ 0 ≤ γ - r + δ) ∨ (δ = 0 ∧ σ ^ 2 / 2 < γ - r))
    (hab : a < b) {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Ioi 0)) (hf_le_a : ∀ y ≤ a, f y = 0)
    (hf_c1 : ContDiffOn ℝ 1 f (Ioi a)) (hf_c2 : ContDiffOn ℝ 2 f (Ioi a \ {b}))
    (hf_bdd : ∀ ⦃l r' : ℝ⦄, a < l → l ≤ r' →
      ∃ B : ℝ, ∀ y ∈ Icc l r' \ ({b} : Set ℝ), |deriv f y| ≤ B ∧ |deriv (deriv f) y| ≤ B)
    (hf_growth : ∀ y ∈ Ici a, f y ≤ y) (hf_sub : ∀ y ∈ Ici a, max (y - q) 0 ≤ f y)
    (hf_op_le : ∀ y ∈ Ioi a \ {b}, stockLoanOperator r γ δ σ f y ≤ 0)
    (hf_op_eq : ∀ y ∈ Ioo a b, stockLoanOperator r γ δ σ f y = 0)
    (hf_ge_b : ∀ y ∈ Ici b, f y = y - q) (x : ℝ) :
    f x = stockLoanValue ℱ P W r γ δ σ q a x ∧
    f x = ∫ ω, stockLoanPayoff r γ δ σ q a x W (upperExerciseTime x r γ δ σ b W) ω ∂P ∧
    IsStoppingTime ℱ (upperExerciseTime x r γ δ σ b W) := by
  let τb := upperExerciseTime x r γ δ σ b W
  let τa := lowerTerminationTime x r γ δ σ a W
  have hτb_st := isStoppingTime_upperExerciseTime hW.adapted hcont x r γ δ σ b
  have hstep1 := thm_3_1_verification_step1 hW hcont ha hf_cont hf_le_a hf_c1 hf_c2 hf_bdd
    hf_sub hf_op_le x
  have hbdd_val : BddAbove {v : ℝ | ∃ τ : Ω → WithTop ℝ≥0,
      IsStoppingTime ℱ τ ∧ v = ∫ ω, stockLoanPayoff r γ δ σ q a x W τ ω ∂P} :=
    ⟨f x, fun _ ⟨_, hτ, hv⟩ ↦ hv ▸ hstep1.1 hτ⟩
  have hqb : q ≤ b := by
    have h1 := hf_sub b hab.le; rw [hf_ge_b b le_rfl] at h1; linarith [le_max_right (b - q) 0]
  have h_opt : f x = ∫ ω, stockLoanPayoff r γ δ σ q a x W τb ω ∂P := by
    rcases le_or_gt x a with hxa | hax
    · have hae : stockLoanPayoff r γ δ σ q a x W τb =ᵐ[P] fun _ ↦ 0 := by
        filter_upwards [hW.toIsPreBrownianReal.ae_geometricBrownianMotion_zero x (r - γ - δ) σ]
          with ω hω
        have hhit : τa ω ≤ 0 := by
          dsimp only [τa]; rw [lowerTerminationTime_apply]
          exact hittingAfter_le_of_mem le_rfl (by rw [discountedStockPrice_apply, hω]; exact hxa)
        exact stockLoanPayoff_of_le (hhit.trans bot_le)
      rw [integral_congr_ae hae, integral_zero, hf_le_a x hxa]
    · rcases le_or_gt b x with hbx | hxb
      · have hae : stockLoanPayoff r γ δ σ q a x W τb =ᵐ[P] fun _ ↦ x - q := by
          filter_upwards [hW.toIsPreBrownianReal.ae_geometricBrownianMotion_zero x (r - γ - δ) σ]
            with ω hω
          have hS0 : discountedStockPrice x r γ δ σ W 0 ω = x := by
            rw [discountedStockPrice_apply, hω]
          have hτb0 : τb ω = 0 := by
            dsimp only [τb]; rw [upperExerciseTime_apply]
            exact le_antisymm (hittingAfter_le_of_mem le_rfl (by rw [hS0]; exact hbx)) bot_le
          have hτa_pos : (0 : WithTop ℝ≥0) < τa ω := by
            dsimp only [τa]; rw [lowerTerminationTime_apply]
            exact zero_lt_hittingAfter_Iic (continuous_discountedStockPrice x r γ δ σ hcont ω)
              (hS0.symm ▸ hax)
          rw [stockLoanPayoff_of_lt (hτb0.symm ▸ hτa_pos), hτb0, ← WithTop.coe_zero,
            WithTop.untopD_coe, NNReal.coe_zero, mul_zero, Real.exp_zero, one_mul, hS0,
            max_eq_left (sub_nonneg.mpr (hqb.trans hbx))]
        rw [integral_congr_ae hae, integral_const, smul_eq_mul, probReal_univ, one_mul,
          hf_ge_b x hbx]
      · let S := discountedStockPrice x r γ δ σ W
        have hS_cont : ∀ ω, Continuous (S · ω) := continuous_discountedStockPrice x r γ δ σ hcont
        let l : ℕ → ℝ := fun n ↦ a + (x - a) / ((n : ℝ) + 2)
        let u : ℕ → ℝ := fun n ↦ b - (b - x) / ((n : ℝ) + 2)
        have hl_gt : ∀ n, a < l n := fun n ↦ lt_add_of_pos_right a (by positivity)
        have hl_lt : ∀ n, l n < x := fun n ↦ by
          dsimp [l]; have : (x - a) / ((n : ℝ) + 2) < x - a :=
            div_lt_self (sub_pos.mpr hax) (by linarith); linarith
        have hu_gt : ∀ n, x < u n := fun n ↦ by
          dsimp [u]; have : (b - x) / ((n : ℝ) + 2) < b - x :=
            div_lt_self (sub_pos.mpr hxb) (by linarith); linarith
        have hu_lt : ∀ n, u n < b := fun n ↦ sub_lt_self b (by positivity)
        have hl_anti : Antitone l := fun m n hmn ↦ add_le_add le_rfl
          (div_le_div_of_nonneg_left (sub_nonneg.mpr hax.le) (by positivity) (by gcongr))
        have hu_mono : Monotone u := fun m n hmn ↦ sub_le_sub le_rfl
          (div_le_div_of_nonneg_left (sub_nonneg.mpr hxb.le) (by positivity) (by gcongr))
        have hl_tend : Tendsto l atTop (𝓝 a) := by
          dsimp only [l]
          simpa using tendsto_const_nhds.add ((tendsto_const_nhds (x := x - a)).div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
        have hu_tend : Tendsto u atTop (𝓝 b) := by
          dsimp only [u]
          simpa using tendsto_const_nhds.sub ((tendsto_const_nhds (x := b - x)).div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
        let π : ℕ → Ω → WithTop ℝ≥0 := fun n ω ↦
          min (min (hittingAfter S (Iic (l n)) 0 ω) (hittingAfter S (Ici (u n)) 0 ω))
            ((n : ℝ≥0) : WithTop ℝ≥0)
        let F : ℕ → Ω → ℝ := fun n ω ↦
          Real.exp (-rTilde r γ * (((π n ω).untopD 0 : ℝ≥0) : ℝ)) * f (S ((π n ω).untopD 0) ω)
        have h_loc := fun n ↦ integral_stopped_local_Ioo_eq hW hcont ha hσ hf_cont hf_c2 hf_bdd
          (fun y hy ↦ le_trans (le_max_right _ _) (hf_sub y hy.1.le)) hf_growth hf_op_eq
          (hl_gt n) (hl_lt n) (hu_gt n) (hu_lt n) n
        obtain ⟨hfin, hne, hint_dom⟩ :=
          ae_exit_lt_top_and_integrable_exp_half_sq hW hcont ha hax hxb hσ
        let μ := driftParam r γ δ σ
        have hlam_le : -rTilde r γ ≤ μ ^ 2 / 2 := by
          rw [← lambdaParam_eq_neg_rTilde]
          linarith [discriminant_def r γ δ σ ▸ discriminant_pos hσ hreg]
        have hS0_ae : ∀ᵐ ω ∂P, S 0 ω = x := by
          filter_upwards [hW.toIsPreBrownianReal.ae_geometricBrownianMotion_zero x (r - γ - δ) σ]
            with ω h0
          simpa [S] using h0
        have hτl_le : ∀ n ω, hittingAfter S (Iic (l n)) 0 ω ≤ τa ω := fun n ω ↦ by
          rcases eq_or_ne (τa ω) ⊤ with htop | hne_top
          · exact htop ▸ le_top
          · have hne' : hittingAfter S (Iic a) 0 ω ≠ ⊤ := by
              simpa [τa, lowerTerminationTime_apply] using hne_top
            obtain ⟨t, ht, _, hSt⟩ := isClosed_Iic.exists_hittingAfter_eq (hS_cont ω) hne'
            have hta : τa ω = (t : WithTop ℝ≥0) := by
              dsimp only [τa]; rw [lowerTerminationTime_apply]; exact ht
            rw [hta]; exact hittingAfter_le_of_mem bot_le (hSt.trans (hl_gt n).le)
        have hτu_le : ∀ n ω, hittingAfter S (Ici (u n)) 0 ω ≤ τb ω := fun n ω ↦ by
          rcases eq_or_ne (τb ω) ⊤ with htop | hne_top
          · exact htop ▸ le_top
          · have hne' : hittingAfter S (Ici b) 0 ω ≠ ⊤ := by
              simpa [τb, upperExerciseTime_apply] using hne_top
            obtain ⟨t, ht, _, hSt⟩ := isClosed_Ici.exists_hittingAfter_eq (hS_cont ω) hne'
            have htb : τb ω = (t : WithTop ℝ≥0) := by
              dsimp only [τb]; rw [upperExerciseTime_apply]; exact ht
            rw [htb]; exact hittingAfter_le_of_mem bot_le ((hu_lt n).le.trans hSt)
        have h_bound : ∀ n, ∀ᵐ ω ∂P,
            ‖F n ω‖ ≤ b * Real.exp ((μ ^ 2 / 2) * (((min (τa ω) (τb ω)).untopD 0 : ℝ≥0) : ℝ)) :=
          fun n ↦ by
          filter_upwards [hS0_ae, hfin] with ω hS0 hfin_ω
          have hπ_lt : π n ω < ⊤ := (min_le_right _ _).trans_lt (WithTop.coe_lt_top (n : ℝ≥0))
          obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hπ_lt.ne
          have ht_le : (t : WithTop ℝ≥0) ≤ π n ω := ht ▸ le_rfl
          have hS_in : S t ω ∈ Ioo a b :=
            ⟨(hl_gt n).trans_le (le_of_le_hittingAfter_Iic (hS_cont ω) (hS0.symm ▸ hl_lt n)
              (ht_le.trans ((min_le_left _ _).trans (min_le_left _ _)))),
             (le_of_le_hittingAfter_Ici (hS_cont ω) (hS0.symm ▸ hu_gt n)
              (ht_le.trans ((min_le_left _ _).trans (min_le_right _ _)))).trans_lt (hu_lt n)⟩
          have hf_nn' : 0 ≤ f (S t ω) := le_trans (le_max_right _ _) (hf_sub _ hS_in.1.le)
          have hf_le' : f (S t ω) ≤ b := (hf_growth _ hS_in.1.le).trans hS_in.2.le
          have hπ_le_min : π n ω ≤ min (τa ω) (τb ω) :=
            (min_le_left _ _).trans (min_le_min (hτl_le n ω) (hτu_le n ω))
          obtain ⟨t_m, htm⟩ := WithTop.ne_top_iff_exists.mp hfin_ω.ne
          have htm_le : (t : ℝ) ≤ (t_m : ℝ) :=
            NNReal.coe_le_coe.mpr (WithTop.coe_le_coe.mp (ht ▸ htm ▸ hπ_le_min))
          have hexp_le : Real.exp (-rTilde r γ * (t : ℝ)) ≤
              Real.exp ((μ ^ 2 / 2) * (t_m : ℝ)) := Real.exp_le_exp.mpr
            (le_trans (mul_le_mul_of_nonneg_right hlam_le t.coe_nonneg)
              (mul_le_mul_of_nonneg_left htm_le (by positivity)))
          dsimp only [F]; rw [← ht, ← htm, WithTop.untopD_coe, WithTop.untopD_coe, Real.norm_eq_abs,
            abs_of_nonneg (mul_nonneg (Real.exp_pos _).le hf_nn'), mul_comm]
          exact mul_le_mul hf_le' hexp_le (Real.exp_pos _).le (ha.trans hab).le
        have h_lim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ F n ω) atTop
            (𝓝 (stockLoanPayoff r γ δ σ q a x W τb ω)) := by
          filter_upwards [hS0_ae, hfin, hne] with ω hS0 hfin_ω hne_ω
          rcases lt_or_gt_of_ne hne_ω with h_lt | h_gt
          · have hτa_fin : hittingAfter S (Iic a) 0 ω < ⊤ := by
              rw [← lowerTerminationTime_apply]; exact min_eq_left h_lt.le ▸ hfin_ω
            obtain ⟨t_a, ht_a⟩ := WithTop.ne_top_iff_exists.mp hτa_fin.ne
            have h_lt_b : ∀ s ∈ Icc (0 : ℝ≥0) t_a, S s ω < b := fun s hs ↦ by
              by_contra hle
              have hhit : τb ω ≤ (s : WithTop ℝ≥0) := by
                dsimp only [τb]; rw [upperExerciseTime_apply]
                exact hittingAfter_le_of_mem hs.1 (not_lt.mp hle)
              have hτa_coe : τa ω = (t_a : WithTop ℝ≥0) := by
                dsimp only [τa]; rw [lowerTerminationTime_apply]; exact ht_a.symm
              exact (hhit.trans (WithTop.coe_le_coe.mpr hs.2)).not_gt (hτa_coe ▸ h_lt)
            obtain ⟨s₀, hs₀, hmax⟩ := isCompact_Icc.exists_isMaxOn
              ⟨0, le_rfl, bot_le⟩ (hS_cont ω).continuousOn
            have hev_u : ∀ᶠ n in atTop, S s₀ ω < u n :=
              hu_tend.eventually (Ioi_mem_nhds (h_lt_b s₀ hs₀))
            obtain ⟨N, hN⟩ := exists_nat_ge t_a
            have hev_π : ∀ᶠ n in atTop, π n ω = hittingAfter S (Iic (l n)) 0 ω := by
              filter_upwards [hev_u, eventually_ge_atTop N] with n hn_u hn_N
              have hnot_u : ¬ (hittingAfter S (Ici (u n)) 0 ω ≤ (t_a : WithTop ℝ≥0)) := by
                rw [IsClosed.hittingAfter_le_iff isClosed_Ici (hS_cont ω)]
                rintro ⟨s, hs, hsu⟩; exact not_lt_of_ge (hmax hs) (hn_u.trans_le hsu)
              have hle1 : hittingAfter S (Iic (l n)) 0 ω ≤ (t_a : WithTop ℝ≥0) :=
                (hτl_le n ω).trans_eq (by dsimp only [τa]; rw [lowerTerminationTime_apply, ← ht_a])
              have hle_u : hittingAfter S (Iic (l n)) 0 ω ≤ hittingAfter S (Ici (u n)) 0 ω :=
                hle1.trans (not_le.mp hnot_u).le
              have hle_N : hittingAfter S (Iic (l n)) 0 ω ≤ ((n : ℝ≥0) : WithTop ℝ≥0) :=
                hle1.trans (WithTop.coe_le_coe.mpr (hN.trans (Nat.cast_le.mpr hn_N)))
              dsimp only [π]; rw [min_eq_left hle_u, min_eq_left hle_N]
            have ht_tend : Tendsto (fun n ↦ (π n ω).untopD 0) atTop (𝓝 t_a) := by
              have h1 := tendsto_hittingAfter_Iic_of_tendsto_gt (hS_cont ω) hS0 hl_gt hl_lt
                hl_anti hl_tend hτa_fin
              rw [← ht_a, WithTop.untopD_coe] at h1
              exact h1.congr' (hev_π.mono fun n hn ↦ by dsimp only; rw [hn])
            have hS_tend : Tendsto (fun n ↦ S ((π n ω).untopD 0) ω) atTop (𝓝 a) := by
              refine hl_tend.congr' (hev_π.mono fun n hn ↦ ?_)
              dsimp only; rw [hn]
              exact (eq_of_hittingAfter_Iic_lt_top (hS_cont ω) (hS0.symm ▸ hl_lt n)
                ((hτl_le n ω).trans_lt (by simpa [τa,
                  lowerTerminationTime_apply] using hτa_fin))).symm
            have h_exp : Tendsto (fun n ↦ Real.exp (-rTilde r γ * (((π n ω).untopD 0 : ℝ≥0) : ℝ)))
                atTop (𝓝 (Real.exp (-rTilde r γ * (t_a : ℝ)))) :=
              (Real.continuous_exp.tendsto _).comp (tendsto_const_nhds.mul
                ((NNReal.continuous_coe.tendsto _).comp ht_tend))
            have h_f : Tendsto (fun n ↦ f (S ((π n ω).untopD 0) ω)) atTop (𝓝 (f a)) :=
              (hf_cont.continuousAt (Ioi_mem_nhds ha)).tendsto.comp hS_tend
            rw [stockLoanPayoff_of_le h_lt.le, ← mul_zero (Real.exp (-rTilde r γ * (t_a : ℝ))),
              ← hf_le_a a le_rfl]
            exact h_exp.mul h_f
          · have hτb_fin : hittingAfter S (Ici b) 0 ω < ⊤ := by
              rw [← upperExerciseTime_apply]; exact min_eq_right h_gt.le ▸ hfin_ω
            obtain ⟨t_b, ht_b⟩ := WithTop.ne_top_iff_exists.mp hτb_fin.ne
            have h_gt_a : ∀ s ∈ Icc (0 : ℝ≥0) t_b, a < S s ω := fun s hs ↦ by
              by_contra hle
              have hhit : τa ω ≤ (s : WithTop ℝ≥0) := by
                dsimp only [τa]; rw [lowerTerminationTime_apply]
                exact hittingAfter_le_of_mem hs.1 (not_lt.mp hle)
              have hτb_coe : τb ω = (t_b : WithTop ℝ≥0) := by
                dsimp only [τb]; rw [upperExerciseTime_apply]; exact ht_b.symm
              exact (hhit.trans (WithTop.coe_le_coe.mpr hs.2)).not_gt (hτb_coe ▸ h_gt)
            obtain ⟨s₀, hs₀, hmin⟩ := isCompact_Icc.exists_isMinOn
              ⟨0, le_rfl, bot_le⟩ (hS_cont ω).continuousOn
            have hev_l : ∀ᶠ n in atTop, l n < S s₀ ω :=
              hl_tend.eventually (Iio_mem_nhds (h_gt_a s₀ hs₀))
            obtain ⟨N, hN⟩ := exists_nat_ge t_b
            have hev_π : ∀ᶠ n in atTop, π n ω = hittingAfter S (Ici (u n)) 0 ω := by
              filter_upwards [hev_l, eventually_ge_atTop N] with n hn_l hn_N
              have hnot_l : ¬ (hittingAfter S (Iic (l n)) 0 ω ≤ (t_b : WithTop ℝ≥0)) := by
                rw [IsClosed.hittingAfter_le_iff isClosed_Iic (hS_cont ω)]
                rintro ⟨s, hs, hsl⟩; exact not_lt_of_ge (hmin hs) (hsl.trans_lt hn_l)
              have hle1 : hittingAfter S (Ici (u n)) 0 ω ≤ (t_b : WithTop ℝ≥0) :=
                (hτu_le n ω).trans_eq (by dsimp only [τb]; rw [upperExerciseTime_apply, ← ht_b])
              have hle_l : hittingAfter S (Ici (u n)) 0 ω ≤ hittingAfter S (Iic (l n)) 0 ω :=
                hle1.trans (not_le.mp hnot_l).le
              have hle_N : hittingAfter S (Ici (u n)) 0 ω ≤ ((n : ℝ≥0) : WithTop ℝ≥0) :=
                hle1.trans (WithTop.coe_le_coe.mpr (hN.trans (Nat.cast_le.mpr hn_N)))
              dsimp only [π]; rw [min_eq_right hle_l, min_eq_left hle_N]
            have ht_tend : Tendsto (fun n ↦ (π n ω).untopD 0) atTop (𝓝 t_b) := by
              have h1 := tendsto_hittingAfter_Ici_of_tendsto_lt (hS_cont ω) hS0 hu_gt hu_lt
                hu_mono hu_tend hτb_fin
              rw [← ht_b, WithTop.untopD_coe] at h1
              exact h1.congr' (hev_π.mono fun n hn ↦ by dsimp only; rw [hn])
            have hS_tend : Tendsto (fun n ↦ S ((π n ω).untopD 0) ω) atTop (𝓝 b) := by
              refine hu_tend.congr' (hev_π.mono fun n hn ↦ ?_)
              dsimp only; rw [hn]
              exact (eq_of_hittingAfter_Ici_lt_top (hS_cont ω) (hS0.symm ▸ hu_gt n)
                ((hτu_le n ω).trans_lt (by simpa [τb, upperExerciseTime_apply] using hτb_fin))).symm
            have h_exp : Tendsto (fun n ↦ Real.exp (-rTilde r γ * (((π n ω).untopD 0 : ℝ≥0) : ℝ)))
                atTop (𝓝 (Real.exp (-rTilde r γ * (t_b : ℝ)))) :=
              (Real.continuous_exp.tendsto _).comp (tendsto_const_nhds.mul
                ((NNReal.continuous_coe.tendsto _).comp ht_tend))
            have h_f : Tendsto (fun n ↦ f (S ((π n ω).untopD 0) ω)) atTop (𝓝 (f b)) :=
              (hf_cont.continuousAt (Ioi_mem_nhds (ha.trans hab))).tendsto.comp hS_tend
            have hSb : discountedStockPrice x r γ δ σ W ((τb ω).untopD 0) ω = b := by
              dsimp only [τb]; rw [upperExerciseTime_apply]
              exact eq_of_hittingAfter_Ici_lt_top (hS_cont ω) (hS0.symm ▸ hxb) hτb_fin
            have hτb_untop : (τb ω).untopD 0 = t_b := by
              dsimp only [τb]; rw [upperExerciseTime_apply, ← ht_b, WithTop.untopD_coe]
            rw [stockLoanPayoff_of_lt h_gt, hSb, hτb_untop, max_eq_left (sub_nonneg.mpr hqb),
              ← hf_ge_b b le_rfl]
            exact h_exp.mul h_f
        have h_dct := tendsto_integral_of_dominated_convergence
          (fun ω ↦ b * Real.exp ((μ ^ 2 / 2) * (((min (τa ω) (τb ω)).untopD 0 : ℝ≥0) : ℝ)))
          (fun n ↦ (h_loc n).1.aestronglyMeasurable) (hint_dom.const_mul b) h_bound h_lim
        exact tendsto_nhds_unique (tendsto_const_nhds.congr fun n ↦ (h_loc n).2.symm) h_dct
  exact ⟨le_antisymm (by
    rw [stockLoanValue_def]; exact h_opt.symm ▸ le_csSup hbdd_val ⟨τb, hτb_st, rfl⟩) hstep1.2,
    h_opt, hτb_st⟩

/-- Piecewise expectation representation (`\label{expectform}`): under the hypotheses of the
repaired variational verification theorem, `f(x)` and `stockLoanValue` equal `0` on `x ≤ a`,
`x - q` on `b ≤ x`, and `(b - q) E[exp (-rTilde * τ_b) 1_{τ_b < τ_a}]` on `a < x < b`. -/
theorem cor_4_1_expectform
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) [IsProbabilityMeasure P]
    (hcont : ∀ ω, Continuous (W · ω))
    {r γ δ σ q a b : ℝ} (ha : 0 < a) (hσ : 0 < σ)
    (hreg : (0 < δ ∧ 0 ≤ γ - r + δ) ∨ (δ = 0 ∧ σ ^ 2 / 2 < γ - r))
    (hab : a < b) {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Ioi 0)) (hf_le_a : ∀ y ≤ a, f y = 0)
    (hf_c1 : ContDiffOn ℝ 1 f (Ioi a)) (hf_c2 : ContDiffOn ℝ 2 f (Ioi a \ {b}))
    (hf_bdd : ∀ ⦃l r' : ℝ⦄, a < l → l ≤ r' →
      ∃ B : ℝ, ∀ y ∈ Icc l r' \ ({b} : Set ℝ), |deriv f y| ≤ B ∧ |deriv (deriv f) y| ≤ B)
    (hf_growth : ∀ y ∈ Ici a, f y ≤ y) (hf_sub : ∀ y ∈ Ici a, max (y - q) 0 ≤ f y)
    (hf_op_le : ∀ y ∈ Ioi a \ {b}, stockLoanOperator r γ δ σ f y ≤ 0)
    (hf_op_eq : ∀ y ∈ Ioo a b, stockLoanOperator r γ δ σ f y = 0)
    (hf_ge_b : ∀ y ∈ Ici b, f y = y - q) (x : ℝ) :
    (x ≤ a → f x = 0 ∧ stockLoanValue ℱ P W r γ δ σ q a x = 0) ∧
    (b ≤ x → f x = x - q ∧ stockLoanValue ℱ P W r γ δ σ q a x = x - q) ∧
    (a < x → x < b →
      f x = (b - q) * ∫ ω in {ω | upperExerciseTime x r γ δ σ b W ω <
          lowerTerminationTime x r γ δ σ a W ω},
        Real.exp (-rTilde r γ *
          (((upperExerciseTime x r γ δ σ b W ω).untopD 0 : ℝ≥0) : ℝ)) ∂P ∧
      stockLoanValue ℱ P W r γ δ σ q a x =
        (b - q) * ∫ ω in {ω | upperExerciseTime x r γ δ σ b W ω <
            lowerTerminationTime x r γ δ σ a W ω},
          Real.exp (-rTilde r γ *
            (((upperExerciseTime x r γ δ σ b W ω).untopD 0 : ℝ≥0) : ℝ)) ∂P) := by
  obtain ⟨hval, hint, _⟩ := thm_3_1_verification_repaired hW hcont ha hσ hreg hab hf_cont
    hf_le_a hf_c1 hf_c2 hf_bdd hf_growth hf_sub hf_op_le hf_op_eq hf_ge_b x
  have hqb : q ≤ b := by
    have h1 := hf_sub b hab.le; rw [hf_ge_b b le_rfl] at h1; linarith [le_max_right (b - q) 0]
  refine ⟨fun hxa ↦ ⟨hf_le_a x hxa, hval.symm.trans (hf_le_a x hxa)⟩,
    fun hbx ↦ ⟨hf_ge_b x hbx, hval.symm.trans (hf_ge_b x hbx)⟩,
    fun hax hxb ↦ ?_⟩
  have heq := hint.trans
    (integral_stockLoanPayoff_upperExerciseTime hW hcont ha hσ hqb hax hxb)
  exact ⟨heq, hval.symm.trans heq⟩

/-- Dynamic discounting identity linking `e^{-r t} V_t` with
`V_t = e^{\gamma t} f(e^{-\gamma t} S_t)` to `e^{-\tilde{r} t} f(\tilde{S}_t)`. -/
theorem remark_3_4_dynamic_value_identity (r γ t S : ℝ) (f : ℝ → ℝ) :
    Real.exp (-r * t) * (Real.exp (γ * t) * f (Real.exp (-γ * t) * S)) =
      Real.exp (-rTilde r γ * t) * f (Real.exp (-γ * t) * S) := by
  rw [← mul_assoc, ← Real.exp_add, rTilde_def]
  congr 2
  ring

end VariationalVerification
end Papers.arxiv_1005_1357
