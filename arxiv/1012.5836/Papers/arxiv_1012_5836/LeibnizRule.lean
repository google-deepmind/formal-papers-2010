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

public import Papers.arxiv_1012_5836.ProfitsAndStationarity

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Leibniz Differentiation Rule and $C^1$ Choice Probabilities

Formalization of Section 2.5 (`LeibnizRule` and continuous differentiability of choice
probabilities on `priceDomain`) in Morrow & Skerlos (`arXiv:1012.5836v1`, `framework.tex`).

## Main declarations
- `Papers.arxiv_1012_5836.MixedLogitModel.hasDerivAt_logitProb`,
  `partialDeriv_logitProb_eq_ae`, `abs_partialDeriv_logitProb_le_psiDom_ae`,
  `continuousOn_partialDeriv_logitProb_ae`.
- `Papers.arxiv_1012_5836.MixedLogitModel.hasDerivAt_choiceProb_leibniz`,
  `partialDeriv_choiceProb_eq_integral`, `continuousOn_partialDeriv_choiceProb`,
  `contDiffOn_choiceProbVec_of_hasLeibnizRuleCondition`.

## Source correspondence
- `framework.tex`, Section 2.5 (lines 585–720): `LeibnizRule`.

## Formalization Notes
- None.
-/

@[expose] public section

namespace Papers.arxiv_1012_5836
namespace MixedLogitModel

open Filter MeasureTheory Set
open scoped ENNReal Topology Matrix ContDiff

section LeibnizAndC1

variable {Θ : Type*} [MeasurableSpace Θ] {J F : ℕ} (m : MixedLogitModel Θ J F)

/-- Pointwise coordinate derivative formula for `logitProb j θ` with respect to `p_k`. -/
noncomputable def logitDerivFormula (j k : Fin J) (θ : Θ) (p : Fin J → ℝ) : ℝ :=
  @ite ℝ (θ ∈ m.activeSet (p k)) (Classical.propDecidable _)
    (((if j = k then 1 else 0) - m.logitProb j θ p) * m.logitProb k θ p * deriv (m.w k θ) (p k))
    0
lemma logitDerivFormula_def (j k : Fin J) (θ : Θ) (p : Fin J → ℝ) :
    m.logitDerivFormula j k θ p =
      @ite ℝ (θ ∈ m.activeSet (p k)) (Classical.propDecidable _)
        (((if j = k then 1 else 0) - m.logitProb j θ p) * m.logitProb k θ p *
          deriv (m.w k θ) (p k)) 0 := rfl
/-- Evaluation of `logitDerivFormula` on `activeSet (p k)`. -/
lemma logitDerivFormula_of_mem {j k : Fin J} {θ : Θ} {p : Fin J → ℝ}
    (h : θ ∈ m.activeSet (p k)) : m.logitDerivFormula j k θ p =
      ((if j = k then 1 else 0) - m.logitProb j θ p) * m.logitProb k θ p *
        deriv (m.w k θ) (p k) := by simp only [logitDerivFormula, h, ↓reduceIte]
/-- Vanishing of `logitDerivFormula` outside `activeSet (p k)`. -/
lemma logitDerivFormula_of_notMem {j k : Fin J} {θ : Θ} {p : Fin J → ℝ}
    (h : θ ∉ m.activeSet (p k)) : m.logitDerivFormula j k θ p = 0 := by
  simp only [logitDerivFormula, h, ↓reduceIte]
/-- Pointwise bound `|logitDerivFormula j k θ p| ≤ psiDom k θ (p k)`. -/
lemma abs_logitDerivFormula_le_psiDom (j k : Fin J) (θ : Θ) (p : Fin J → ℝ) :
    |m.logitDerivFormula j k θ p| ≤ m.psiDom k θ (p k) := by
  by_cases hact : θ ∈ m.activeSet (p k)
  · rw [m.logitDerivFormula_of_mem hact, m.psiDom_of_lt ((m.mem_activeSet_iff).mp hact), abs_mul,
      abs_mul, abs_of_nonneg (m.logitProb_nonneg k θ p)]
    have hdiff_le : |(if j = k then (1 : ℝ) else 0) - m.logitProb j θ p| ≤ 1 := by
      have h0 := m.logitProb_nonneg j θ p; have h1 := m.logitProb_le_one j θ p
      split_ifs <;> rw [abs_le] <;> constructor <;> linarith
    calc |(if j = k then (1 : ℝ) else 0) - m.logitProb j θ p| * m.logitProb k θ p *
          |deriv (m.w k θ) (p k)|
        ≤ 1 * m.singleLogitUpper k θ (p k) * |deriv (m.w k θ) (p k)| :=
          mul_le_mul_of_nonneg_right (mul_le_mul hdiff_le (m.logitProb_le_singleLogitUpper k θ p)
            (m.logitProb_nonneg k θ p) zero_le_one) (abs_nonneg _)
      _ = |deriv (m.w k θ) (p k)| *
          (m.expUtil k θ (p k) / (Real.exp (m.ϑ θ) + m.expUtil k θ (p k))) := by
          rw [singleLogitUpper_def]; ring
  · rw [m.logitDerivFormula_of_notMem hact, abs_zero,
      m.psiDom_of_le (not_lt.mp fun h ↦ hact ((m.mem_activeSet_iff).mpr h))]
/-- Almost-sure regularity package extracted from `IsMixedLogitUtility` and
`HasLeibnizRuleCondition`. -/
lemma goodTheta_ae (hm : m.IsMixedLogitUtility) (hl : m.HasLeibnizRuleCondition) :
    ∀ᵐ θ ∂m.μ, 0 < m.ς θ ∧ m.ς θ ≤ m.ςStar ∧
      (∀ i : Fin J, ContDiffOn ℝ 1 (m.w i θ) {q | 0 < q ∧ ENNReal.ofReal q < m.ς θ} ∧
        StrictAntiOn (m.w i θ) {q | 0 < q ∧ ENNReal.ofReal q < m.ς θ} ∧
        (m.ς θ = ⊤ → Tendsto (m.w i θ) atTop atBot) ∧
        (m.ς θ ≠ ⊤ → Tendsto (m.w i θ) (𝓝[<] (m.ς θ).toReal) atBot)) ∧
      (∀ k : Fin J, ContinuousOn (m.psiDom k θ) {q | 0 < q ∧ ENNReal.ofReal q < m.ςStar}) := by
  filter_upwards [m.ς_pos, m.ae_le_ςStar, ae_all_iff.mpr fun i ↦ (hm.2 i).2,
    ae_all_iff.mpr fun k ↦ (hl k).1] with θ h1 h2 h3 h4; exact ⟨h1, h2, h3, h4⟩
private lemma continuousOn_expUtil_of_good {θ : Θ} {i : Fin J}
    (hw_cd : ContDiffOn ℝ 1 (m.w i θ) {q | 0 < q ∧ ENNReal.ofReal q < m.ς θ})
    (hw_bot : m.ς θ ≠ ⊤ → Tendsto (m.w i θ) (𝓝[<] (m.ς θ).toReal) atBot) :
    ContinuousOn (m.expUtil i θ) {q : ℝ | 0 < q ∧ ENNReal.ofReal q < m.ςStar} := by
  intro q hq; by_cases hlt : ENNReal.ofReal q < m.ς θ
  · have hS := (isOpen_priceInterval (m.ς θ)).mem_nhds ⟨hq.1, hlt⟩
    have hw_at : ContinuousAt (m.w i θ) q := hw_cd.continuousOn.continuousAt hS
    have hexp_at : ContinuousAt (fun t ↦ Real.exp (m.w i θ t + m.v i θ)) q :=
      Real.continuous_exp.continuousAt.comp (hw_at.add continuousAt_const)
    refine (hexp_at.congr ?_).continuousWithinAt; filter_upwards [hS] with t ht
    exact (m.expUtil_of_lt ht.2).symm
  · have hle : m.ς θ ≤ ENNReal.ofReal q := not_lt.mp hlt
    rcases lt_or_eq_of_le hle with hgt | heq
    · have hne_top : m.ς θ ≠ ⊤ := fun htop ↦ by rw [htop] at hgt; exact hgt.not_ge le_top
      have hq_gt : (m.ς θ).toReal < q := by
        rw [← ENNReal.ofReal_lt_ofReal_iff hq.1, ENNReal.ofReal_toReal hne_top]; exact hgt
      have hzero : ContinuousAt (fun _ : ℝ ↦ (0 : ℝ)) q := continuousAt_const
      refine (hzero.congr ?_).continuousWithinAt
      filter_upwards [isOpen_Ioi.mem_nhds hq_gt] with t ht
      exact (m.expUtil_of_le
        ((ENNReal.ofReal_toReal hne_top) ▸ ENNReal.ofReal_le_ofReal ht.le)).symm
    · have hne_top : m.ς θ ≠ ⊤ := by rw [heq]; exact ENNReal.ofReal_ne_top
      have hq_eq : q = (m.ς θ).toReal := by rw [heq, ENNReal.toReal_ofReal hq.1.le]
      rw [ContinuousWithinAt, m.expUtil_of_le hle]
      have hleft : Tendsto (m.expUtil i θ) (𝓝[<] q) (nhds 0) := by
        have hw_lim : Tendsto (m.w i θ) (𝓝[<] q) atBot := by simpa [hq_eq] using hw_bot hne_top
        have hsum : Tendsto (fun t ↦ m.w i θ t + m.v i θ) (𝓝[<] q) atBot :=
          hw_lim.atBot_add tendsto_const_nhds
        refine (Real.tendsto_exp_atBot.comp hsum).congr' ?_
        filter_upwards [nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hq.1),
          self_mem_nhdsWithin] with t _ htq
        have ht_lt : ENNReal.ofReal t < m.ς θ := by
          rw [heq]; exact (ENNReal.ofReal_lt_ofReal_iff hq.1).mpr htq
        exact (m.expUtil_of_lt ht_lt).symm
      have hright : Tendsto (m.expUtil i θ) (𝓝[≥] q) (nhds 0) := by
        refine tendsto_const_nhds.congr' ?_; filter_upwards [self_mem_nhdsWithin] with t ht
        exact (m.expUtil_of_le (hle.trans (ENNReal.ofReal_le_ofReal ht))).symm
      have hboth : Tendsto (m.expUtil i θ) (𝓝 q) (nhds 0) := by
        rw [← nhdsLT_sup_nhdsGE q, tendsto_sup]; exact ⟨hleft, hright⟩
      exact hboth.mono_left nhdsWithin_le_nhds
/-- Continuity of `logitProb j θ` on `priceDomain` for regular consumer types. -/
lemma continuousOn_logitProb_of_good {θ : Θ} (j : Fin J)
    (hw : ∀ i : Fin J, ContDiffOn ℝ 1 (m.w i θ) {q | 0 < q ∧ ENNReal.ofReal q < m.ς θ} ∧
      (m.ς θ ≠ ⊤ → Tendsto (m.w i θ) (𝓝[<] (m.ς θ).toReal) atBot)) :
    ContinuousOn (fun p : Fin J → ℝ ↦ m.logitProb j θ p) m.priceDomain := by
  have hcomp : ∀ i : Fin J, ContinuousOn (fun p : Fin J → ℝ ↦ m.expUtil i θ (p i)) m.priceDomain :=
    fun i ↦ (m.continuousOn_expUtil_of_good (hw i).1 (hw i).2).comp
      (continuous_apply i).continuousOn fun p hp ↦ (m.mem_priceDomain_iff.mp hp) i
  simp_rw [logitProb_def, denom_def]
  exact (hcomp j).div (continuousOn_const.add (continuousOn_finsetSum _ fun i _ ↦ hcomp i))
    fun p _ ↦ (m.denom_pos θ p).ne'
/-- Coordinate derivative of `logitProb j θ` on `priceDomain` for regular consumer types. -/
lemma hasDerivAt_logitProb_good {θ : Θ} (j k : Fin J)
    (hw_cd : ContDiffOn ℝ 1 (m.w k θ) {q | 0 < q ∧ ENNReal.ofReal q < m.ς θ})
    (hw_bot : m.ς θ ≠ ⊤ → Tendsto (m.w k θ) (𝓝[<] (m.ς θ).toReal) atBot)
    (hpsi : ContinuousOn (m.psiDom k θ) {q | 0 < q ∧ ENNReal.ofReal q < m.ςStar})
    {p : Fin J → ℝ} (hp : p ∈ m.priceDomain) :
    HasDerivAt (fun t ↦ m.logitProb j θ (Function.update p k t))
      (m.logitDerivFormula j k θ p) (p k) := by
  let rest : ℝ := Real.exp (m.ϑ θ) + ∑ i ∈ Finset.univ.erase k, m.expUtil i θ (p i)
  have hrest_pos : 0 < rest := add_pos_of_pos_of_nonneg (Real.exp_pos _)
    (Finset.sum_nonneg fun i _ ↦ m.expUtil_nonneg i θ (p i))
  have hdenom : ∀ t : ℝ, m.denom θ (Function.update p k t) = rest + m.expUtil k θ t := fun t ↦ by
    rw [denom_def, ← Finset.sum_erase_add _ _ (Finset.mem_univ k)]
    have hsum_eq : ∑ i ∈ Finset.univ.erase k, m.expUtil i θ (Function.update p k t i) =
        ∑ i ∈ Finset.univ.erase k, m.expUtil i θ (p i) :=
      Finset.sum_congr rfl fun i hi ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    rw [hsum_eq, Function.update_self]; ring
  have hnum : ∀ t : ℝ, m.expUtil j θ (Function.update p k t j) =
      if j = k then m.expUtil k θ t else m.expUtil j θ (p j) := fun t ↦ by
    by_cases hjk : j = k <;> simp [hjk]
  have hcase_lt : ∀ q : ℝ, 0 < q → ENNReal.ofReal q < m.ς θ →
      HasDerivAt (fun t ↦ m.logitProb j θ (Function.update p k t))
        (m.logitDerivFormula j k θ (Function.update p k q)) q := fun q hq0 hq_lt ↦ by
    have hS := (isOpen_priceInterval (m.ς θ)).mem_nhds ⟨hq0, hq_lt⟩
    have hw_diff : HasDerivAt (m.w k θ) (deriv (m.w k θ) q) q :=
      ((hw_cd.differentiableOn one_ne_zero q ⟨hq0, hq_lt⟩).differentiableAt hS).hasDerivAt
    have hexp_diff := (hw_diff.add_const (m.v k θ)).exp
    have hD_pos : 0 < rest + Real.exp (m.w k θ q + m.v k θ) := by positivity
    by_cases hjk : j = k
    · subst hjk
      refine ((hexp_diff.fun_div (hexp_diff.const_add rest) hD_pos.ne').congr_of_eventuallyEq (by
        filter_upwards [hS] with t ht
        rw [logitProb_def, hdenom t, Function.update_self, m.expUtil_of_lt ht.2])).congr_deriv ?_
      rw [m.logitDerivFormula_of_mem (by simpa [m.mem_activeSet_iff] using hq_lt)]
      simp only [↓reduceIte, logitProb_def, hdenom q, Function.update_self, m.expUtil_of_lt hq_lt]
      field_simp [hD_pos.ne']
    · refine (((hasDerivAt_const q (m.expUtil j θ (p j))).fun_div
          (hexp_diff.const_add rest) hD_pos.ne').congr_of_eventuallyEq (by
        filter_upwards [hS] with t ht
        rw [logitProb_def, hdenom t, hnum t]; simp [hjk, m.expUtil_of_lt ht.2])).congr_deriv ?_
      rw [m.logitDerivFormula_of_mem (by simpa [m.mem_activeSet_iff] using hq_lt)]
      simp only [hjk, ↓reduceIte, logitProb_def, hdenom q, hnum q, Function.update_self,
        m.expUtil_of_lt hq_lt]
      field_simp [hD_pos.ne']; ring
  have hpk0 : 0 < p k := ((m.mem_priceDomain_iff.mp hp) k).1
  have hpkς : ENNReal.ofReal (p k) < m.ςStar := ((m.mem_priceDomain_iff.mp hp) k).2
  by_cases hlt : ENNReal.ofReal (p k) < m.ς θ
  · simpa using hcase_lt (p k) hpk0 hlt
  · have hle : m.ς θ ≤ ENNReal.ofReal (p k) := not_lt.mp hlt
    rw [m.logitDerivFormula_of_notMem (by simpa [m.mem_activeSet_iff] using hle)]
    rcases lt_or_eq_of_le hle with hgt | heq
    · have hne_top : m.ς θ ≠ ⊤ := fun htop ↦ by rw [htop] at hgt; exact hgt.not_ge le_top
      have hpk_gt : (m.ς θ).toReal < p k := by
        rw [← ENNReal.ofReal_lt_ofReal_iff hpk0, ENNReal.ofReal_toReal hne_top]; exact hgt
      refine (hasDerivAt_const (p k) (m.logitProb j θ p)).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioi.mem_nhds hpk_gt] with t ht
      have hle_t : m.ς θ ≤ ENNReal.ofReal t := by
        rw [← ENNReal.ofReal_toReal hne_top]; exact ENNReal.ofReal_le_ofReal ht.le
      have hdp : m.denom θ p = rest + m.expUtil k θ (p k) := by
        simpa [Function.update_eq_self] using hdenom (p k)
      rw [logitProb_def, logitProb_def, hdenom t, hdp, hnum t,
        m.expUtil_of_le hle_t, m.expUtil_of_le hle]
      by_cases hjk : j = k
      · subst hjk; simp [m.expUtil_of_le hle]
      · simp [hjk]
    · let g : ℝ → ℝ := fun t ↦ m.logitProb j θ (Function.update p k t)
      change HasDerivAt g 0 (p k); rw [hasDerivAt_iff_tendsto_slope_left_right]; constructor
      · have hpsi_lim : Tendsto (m.psiDom k θ) (𝓝[<] (p k)) (nhds 0) := by
          have hcont_at := hpsi.continuousAt ((isOpen_priceInterval m.ςStar).mem_nhds ⟨hpk0, hpkς⟩)
          rw [ContinuousAt, m.psiDom_of_le hle] at hcont_at
          exact hcont_at.mono_left nhdsWithin_le_nhds
        rw [Metric.tendsto_nhds]; intro ε hε
        obtain ⟨a, ha_lt, ha_mem⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' hpk0).mp
          (hpsi_lim.eventually (gt_mem_nhds hε))
        filter_upwards [Ioo_mem_nhdsLT (max_lt ha_lt hpk0)] with t ht
        have ht0 : 0 < t := lt_of_le_of_lt (le_max_right _ _) ht.1
        have hta : a < t := lt_of_le_of_lt (le_max_left _ _) ht.1
        have hcexp : ContinuousOn (m.expUtil k θ) (Set.Icc t (p k)) :=
          (m.continuousOn_expUtil_of_good hw_cd hw_bot).mono fun y hy ↦
            ⟨lt_of_lt_of_le ht0 hy.1, (ENNReal.ofReal_le_ofReal hy.2).trans_lt hpkς⟩
        have hnum_c : ContinuousOn (fun y ↦ if j = k then m.expUtil k θ y
            else m.expUtil j θ (p j)) (Set.Icc t (p k)) := by
          by_cases hjk : j = k <;> [simpa [hjk] using hcexp; simpa [hjk] using continuousOn_const]
        have hcont_seg : ContinuousOn g (Set.Icc t (p k)) :=
          (hnum_c.div (continuousOn_const.add hcexp) fun y _ ↦
            (add_pos_of_pos_of_nonneg hrest_pos (m.expUtil_nonneg k θ y)).ne').congr fun y _ ↦ by
            dsimp only [g, Pi.div_apply, Pi.add_apply]; rw [logitProb_def, hdenom y, hnum y]
        obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope g _ ht.2 hcont_seg fun x hx ↦
          hcase_lt x (lt_trans ht0 hx.1)
            (by rw [heq]; exact (ENNReal.ofReal_lt_ofReal_iff hpk0).mpr hx.2)
        have hslope_eq : slope g (p k) t = m.logitDerivFormula j k θ (Function.update p k c) := by
          rw [slope_def_field, hc_eq, ← neg_sub (p k) t, ← neg_sub (g (p k)) (g t), neg_div_neg_eq]
        have hc_le : |m.logitDerivFormula j k θ (Function.update p k c)| ≤ m.psiDom k θ c := by
          simpa [Function.update_self] using m.abs_logitDerivFormula_le_psiDom j k θ
            (Function.update p k c)
        rw [Real.dist_eq, sub_zero, hslope_eq]
        exact hc_le.trans_lt (ha_mem ⟨hta.trans hc_mem.1, hc_mem.2⟩)
      · refine tendsto_const_nhds.congr' ?_; filter_upwards [self_mem_nhdsWithin] with t ht
        have hle_t : m.ς θ ≤ ENNReal.ofReal t := hle.trans (ENNReal.ofReal_le_ofReal ht.le)
        have hgt_eq : g t = g (p k) := by
          simp only [g, logitProb_def, hdenom t, hdenom (p k), hnum t, hnum (p k),
            m.expUtil_of_le hle_t, m.expUtil_of_le hle]
        rw [slope_def_field, hgt_eq, sub_self, zero_div]
/-- Pointwise derivative formula for `logitProb j θ` on `priceDomain`, valid for `μ`-a.e. `θ`. -/
theorem hasDerivAt_logitProb (hm : m.IsMixedLogitUtility) (hl : m.HasLeibnizRuleCondition)
    {p : Fin J → ℝ} (hp : p ∈ m.priceDomain) (j k : Fin J) :
    ∀ᵐ θ ∂m.μ, HasDerivAt (fun t ↦ m.logitProb j θ (Function.update p k t))
      (@ite ℝ (θ ∈ m.activeSet (p k)) (Classical.propDecidable _)
        (((if j = k then 1 else 0) - m.logitProb j θ p) * m.logitProb k θ p *
          deriv (m.w k θ) (p k)) 0) (p k) := by
  filter_upwards [m.goodTheta_ae hm hl] with θ ⟨_, _, hw, hpsi⟩
  exact m.hasDerivAt_logitProb_good j k (hw k).1 (hw k).2.2.2 (hpsi k) hp
/-- Almost-everywhere formula for `partialDeriv (logitProb j θ) k` across `priceDomain`. -/
lemma partialDeriv_logitProb_eq_formula_ae (hm : m.IsMixedLogitUtility)
    (hl : m.HasLeibnizRuleCondition) (j k : Fin J) :
    ∀ᵐ θ ∂m.μ, ∀ p ∈ m.priceDomain,
      partialDeriv (m.logitProb j θ) k p = m.logitDerivFormula j k θ p := by
  filter_upwards [m.goodTheta_ae hm hl] with θ ⟨_, _, hw, hpsi⟩ p hp; rw [partialDeriv_def]
  exact (m.hasDerivAt_logitProb_good j k (hw k).1 (hw k).2.2.2 (hpsi k) hp).deriv

/-- Almost-everywhere formula for `partialDeriv (m.logitProb j θ) k p` on `priceDomain`. -/
theorem partialDeriv_logitProb_eq_ae (hm : m.IsMixedLogitUtility) (hl : m.HasLeibnizRuleCondition)
    {p : Fin J → ℝ} (hp : p ∈ m.priceDomain) (j k : Fin J) :
    ∀ᵐ θ ∂m.μ, partialDeriv (m.logitProb j θ) k p =
      @ite ℝ (θ ∈ m.activeSet (p k)) (Classical.propDecidable _)
        (((if j = k then 1 else 0) - m.logitProb j θ p) * m.logitProb k θ p *
          deriv (m.w k θ) (p k)) 0 := by
  filter_upwards [m.partialDeriv_logitProb_eq_formula_ae hm hl j k] with θ hθ; exact hθ p hp

/-- Pointwise dominance bound `|partialDeriv (m.logitProb j θ) k p| ≤ m.psiDom k θ (p k)` a.e. -/
theorem abs_partialDeriv_logitProb_le_psiDom_ae (hm : m.IsMixedLogitUtility)
    (hl : m.HasLeibnizRuleCondition) {p : Fin J → ℝ} (hp : p ∈ m.priceDomain) (j k : Fin J) :
    ∀ᵐ θ ∂m.μ, |partialDeriv (m.logitProb j θ) k p| ≤ m.psiDom k θ (p k) := by
  filter_upwards [m.partialDeriv_logitProb_eq_formula_ae hm hl j k] with θ hθ
  rw [hθ p hp]; exact m.abs_logitDerivFormula_le_psiDom j k θ p

/-- Continuity of `logitDerivFormula j k θ` on `priceDomain` for `μ`-a.e. `θ`. -/
lemma continuousOn_logitDerivFormula_ae (hm : m.IsMixedLogitUtility)
    (hl : m.HasLeibnizRuleCondition) (j k : Fin J) :
    ∀ᵐ θ ∂m.μ, ContinuousOn (fun p ↦ m.logitDerivFormula j k θ p) m.priceDomain := by
  filter_upwards [m.goodTheta_ae hm hl] with θ ⟨_, _, hw, hpsi⟩ p hp
  have hpk0 : 0 < p k := ((m.mem_priceDomain_iff.mp hp) k).1
  have hpkς : ENNReal.ofReal (p k) < m.ςStar := ((m.mem_priceDomain_iff.mp hp) k).2
  by_cases hlt : ENNReal.ofReal (p k) < m.ς θ
  · have hS_int := isOpen_priceInterval (m.ς θ)
    have hnb : (fun q : Fin J → ℝ ↦ q k) ⁻¹' {q : ℝ | 0 < q ∧ ENNReal.ofReal q < m.ς θ} ∈ 𝓝 p :=
      (hS_int.preimage (continuous_apply k)).mem_nhds
        (show 0 < p k ∧ ENNReal.ofReal (p k) < m.ς θ from ⟨hpk0, hlt⟩)
    have hderiv_at : ContinuousAt (deriv (m.w k θ)) (p k) :=
      ((hw k).1.continuousOn_deriv_of_isOpen hS_int le_rfl).continuousAt
        (hS_int.mem_nhds ⟨hpk0, hlt⟩)
    have hcont_wk : ContinuousAt (fun q : Fin J → ℝ ↦ deriv (m.w k θ) (q k)) p :=
      ContinuousAt.comp (f := fun q : Fin J → ℝ ↦ q k) hderiv_at (continuous_apply k).continuousAt
    have hcont_pj :=
      (m.continuousOn_logitProb_of_good j fun i ↦ ⟨(hw i).1, (hw i).2.2.2⟩).continuousAt
        (m.isOpen_priceDomain.mem_nhds hp)
    have hcont_pk :=
      (m.continuousOn_logitProb_of_good k fun i ↦ ⟨(hw i).1, (hw i).2.2.2⟩).continuousAt
        (m.isOpen_priceDomain.mem_nhds hp)
    have hsub : ContinuousAt (fun q : Fin J → ℝ ↦
        ((if j = k then (1 : ℝ) else 0) - m.logitProb j θ q) * m.logitProb k θ q *
          deriv (m.w k θ) (q k)) p :=
      (((continuousAt_const (y := if j = k then (1 : ℝ) else 0)).sub hcont_pj).mul hcont_pk).mul
        hcont_wk
    refine (hsub.congr ?_).continuousWithinAt; filter_upwards [hnb] with q hq
    exact (m.logitDerivFormula_of_mem (by simpa [m.mem_activeSet_iff] using hq.2)).symm
  · have hle : m.ς θ ≤ ENNReal.ofReal (p k) := not_lt.mp hlt
    have hact_not : θ ∉ m.activeSet (p k) := by simpa [m.mem_activeSet_iff] using hle
    rcases lt_or_eq_of_le hle with hgt | _
    · have hne_top : m.ς θ ≠ ⊤ := fun htop ↦ by rw [htop] at hgt; exact hgt.not_ge le_top
      have hpk_gt : (m.ς θ).toReal < p k := by
        rw [← ENNReal.ofReal_lt_ofReal_iff hpk0, ENNReal.ofReal_toReal hne_top]; exact hgt
      have hzero : ContinuousAt (fun _ : Fin J → ℝ ↦ (0 : ℝ)) p := continuousAt_const
      refine (hzero.congr ?_).continuousWithinAt
      filter_upwards [(isOpen_Ioi.preimage (continuous_apply k)).mem_nhds hpk_gt] with q hq
      have hle_q : m.ς θ ≤ ENNReal.ofReal (q k) := by
        rw [← ENNReal.ofReal_toReal hne_top]; exact ENNReal.ofReal_le_ofReal (le_of_lt hq)
      exact (m.logitDerivFormula_of_notMem (by simpa [m.mem_activeSet_iff] using hle_q)).symm
    · rw [ContinuousWithinAt, m.logitDerivFormula_of_notMem hact_not,
        tendsto_zero_iff_abs_tendsto_zero]
      have hpsi_at : ContinuousAt (m.psiDom k θ) (p k) :=
        (hpsi k).continuousAt ((isOpen_priceInterval m.ςStar).mem_nhds ⟨hpk0, hpkς⟩)
      have hcont_psi : ContinuousAt (fun q : Fin J → ℝ ↦ m.psiDom k θ (q k)) p :=
        ContinuousAt.comp (f := fun q : Fin J → ℝ ↦ q k) hpsi_at (continuous_apply k).continuousAt
      have hpsi_lim : Tendsto (fun q : Fin J → ℝ ↦ m.psiDom k θ (q k))
          (𝓝[m.priceDomain] p) (nhds 0) := by
        rw [← m.psiDom_of_le hle]; exact hcont_psi.tendsto.mono_left nhdsWithin_le_nhds
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpsi_lim
        (fun _ ↦ abs_nonneg _) (fun q ↦ m.abs_logitDerivFormula_le_psiDom j k θ q)

/-- Continuity of `p ↦ partialDeriv (m.logitProb j θ) k p` on `priceDomain` for `μ`-a.e. `θ`. -/
theorem continuousOn_partialDeriv_logitProb_ae (hm : m.IsMixedLogitUtility)
    (hl : m.HasLeibnizRuleCondition) (j k : Fin J) :
    ∀ᵐ θ ∂m.μ, ContinuousOn (fun p ↦ partialDeriv (m.logitProb j θ) k p) m.priceDomain := by
  filter_upwards [m.partialDeriv_logitProb_eq_formula_ae hm hl j k,
    m.continuousOn_logitDerivFormula_ae hm hl j k] with θ hθ hcont
  exact hcont.congr fun p hp ↦ hθ p hp

/-- Measurability of `θ ↦ partialDeriv (logitProb j θ) k p` on `priceDomain`. -/
lemma aestronglyMeasurable_partialDeriv_logitProb (hm : m.IsMixedLogitUtility)
    (hl : m.HasLeibnizRuleCondition) {p : Fin J → ℝ} (hp : p ∈ m.priceDomain) (j k : Fin J) :
    AEStronglyMeasurable (fun θ ↦ partialDeriv (m.logitProb j θ) k p) m.μ := by
  let g : ℕ → Θ → ℝ := fun n θ ↦
    ((n : ℝ) + 1) *
      (m.logitProb j θ (Function.update p k (p k + ((n : ℝ) + 1)⁻¹)) - m.logitProb j θ p)
  have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝[≠] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds),
      Eventually.of_forall fun n ↦ ?_⟩
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff, inv_eq_zero]; positivity
  have hlim : ∀ᵐ θ ∂m.μ, Tendsto (fun n ↦ g n θ) atTop
      (nhds (partialDeriv (m.logitProb j θ) k p)) := by
    filter_upwards [m.goodTheta_ae hm hl, m.partialDeriv_logitProb_eq_formula_ae hm hl j k] with
      θ ⟨_, _, hw, hpsi⟩ heq
    have hd' : HasDerivAt (fun t ↦ m.logitProb j θ (Function.update p k t))
        (partialDeriv (m.logitProb j θ) k p) (p k) := by
      rw [heq p hp]; exact m.hasDerivAt_logitProb_good j k (hw k).1 (hw k).2.2.2 (hpsi k) hp
    exact (hd'.tendsto_slope_zero.comp hinv).congr fun n ↦ by simp [g, smul_eq_mul, inv_inv]
  exact aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦
    ((aestronglyMeasurable_logitProb hm j _).sub
      (aestronglyMeasurable_logitProb hm j p)).const_mul _) hlim
/-- Dominated Leibniz differentiation under `HasLeibnizRuleCondition`. -/
lemma hasDerivAt_integral_of_psiDom (hl : m.HasLeibnizRuleCondition) {p : Fin J → ℝ}
    (hp : p ∈ m.priceDomain) (k : Fin J) (F F' : (Fin J → ℝ) → Θ → ℝ)
    (hF_meas : ∀ t, AEStronglyMeasurable (F (Function.update p k t)) m.μ)
    (hF_int : Integrable (F p) m.μ) (hF'_meas : AEStronglyMeasurable (F' p) m.μ)
    (hbound : ∀ᵐ θ ∂m.μ, ∀ q ∈ m.priceDomain, ‖F' q θ‖ ≤ m.psiDom k θ (q k))
    (hdiff : ∀ᵐ θ ∂m.μ, ∀ q ∈ m.priceDomain,
      HasDerivAt (fun r ↦ F (Function.update q k r) θ) (F' q θ) (q k)) :
    HasDerivAt (fun t ↦ ∫ θ, F (Function.update p k t) θ ∂m.μ) (∫ θ, F' p θ ∂m.μ) (p k) := by
  obtain ⟨φ, δ, hδ_pos, hφ_int, _, hdom⟩ := (hl k).2 (p k)
    ((m.mem_priceDomain_iff.mp hp) k).1 ((m.mem_priceDomain_iff.mp hp) k).2
  obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ := Metric.isOpen_iff.mp (isOpen_priceInterval m.ςStar)
    (p k) ((m.mem_priceDomain_iff.mp hp) k)
  let s := Metric.ball (p k) (min δ δ₁)
  have hs_dom : ∀ t ∈ s, Function.update p k t ∈ m.priceDomain := fun t ht ↦ by
    have ht_int := hδ₁_sub (lt_of_lt_of_le (Metric.mem_ball.mp ht) (min_le_right _ _))
    exact m.mem_priceDomain_update hp k ht_int.1 ht_int.2
  have h_bound : ∀ᵐ θ ∂m.μ, ∀ t ∈ s, ‖F' (Function.update p k t) θ‖ ≤ φ θ := by
    filter_upwards [hbound, hdom] with θ hb hd t ht; have ht_dom := hs_dom t ht
    have ht_int := (m.mem_priceDomain_iff.mp ht_dom) k; simp only [Function.update_self] at ht_int
    exact (hb _ ht_dom).trans (by
      simpa using hd t ht_int.1 ht_int.2
        (by simpa [Real.dist_eq] using lt_of_lt_of_le (Metric.mem_ball.mp ht) (min_le_left _ _)))
  have h_diff : ∀ᵐ θ ∂m.μ, ∀ t ∈ s,
      HasDerivAt (fun r ↦ F (Function.update p k r) θ) (F' (Function.update p k t) θ) t := by
    filter_upwards [hdiff] with θ hd t ht
    simpa [Function.update_idem, Function.update_self] using hd _ (hs_dom t ht)
  simpa [Function.update_eq_self] using (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds (p k) (lt_min hδ_pos hδ₁_pos)) (Eventually.of_forall hF_meas)
    (by simpa [Function.update_eq_self] using hF_int)
    (by simpa [Function.update_eq_self] using hF'_meas) h_bound hφ_int h_diff).2

/-- Leibniz rule (`LeibnizRule`): under `IsMixedLogitUtility` and `HasLeibnizRuleCondition`,
every mixed-logit choice probability `choiceProb j` is coordinatewise differentiable on
`priceDomain` with derivative given by integrating `partialDeriv (logitProb j θ) k p`. -/
theorem hasDerivAt_choiceProb_leibniz (hm : m.IsMixedLogitUtility)
    (hl : m.HasLeibnizRuleCondition) {p : Fin J → ℝ} (hp : p ∈ m.priceDomain) (j k : Fin J) :
    HasDerivAt (fun t ↦ m.choiceProb j (Function.update p k t))
      (∫ θ, partialDeriv (m.logitProb j θ) k p ∂m.μ) (p k) := by
  simp_rw [choiceProb_def]; refine m.hasDerivAt_integral_of_psiDom hl hp k
    (fun q θ ↦ m.logitProb j θ q) (fun q θ ↦ partialDeriv (m.logitProb j θ) k q)
    (fun t ↦ aestronglyMeasurable_logitProb hm j (Function.update p k t))
    (integrable_logitProb_of_isMixedLogitUtility hm j p)
    (m.aestronglyMeasurable_partialDeriv_logitProb hm hl hp j k) ?_ ?_
  · filter_upwards [m.partialDeriv_logitProb_eq_formula_ae hm hl j k] with θ hθ q hq
    rw [Real.norm_eq_abs, hθ q hq]; exact m.abs_logitDerivFormula_le_psiDom j k θ q
  · filter_upwards [m.goodTheta_ae hm hl, m.partialDeriv_logitProb_eq_formula_ae hm hl j k] with
      θ ⟨_, _, hw, hpsi⟩ heq q hq
    rw [heq q hq]; exact m.hasDerivAt_logitProb_good j k (hw k).1 (hw k).2.2.2 (hpsi k) hq

/-- `partialDeriv (m.choiceProb j) k p = ∫ θ, partialDeriv (m.logitProb j θ) k p ∂m.μ` on
`priceDomain`. -/
theorem partialDeriv_choiceProb_eq_integral (hm : m.IsMixedLogitUtility)
    (hl : m.HasLeibnizRuleCondition) {p : Fin J → ℝ} (hp : p ∈ m.priceDomain) (j k : Fin J) :
    partialDeriv (m.choiceProb j) k p = ∫ θ, partialDeriv (m.logitProb j θ) k p ∂m.μ := by
  rw [partialDeriv_def]; exact (m.hasDerivAt_choiceProb_leibniz hm hl hp j k).deriv
/-- Dominated continuity of `psiDom`-bounded integrals on `priceDomain`. -/
lemma continuousOn_integral_of_psiDom (hl : m.HasLeibnizRuleCondition) (k : Fin J)
    {F : (Fin J → ℝ) → Θ → ℝ} (hmeas : ∀ p ∈ m.priceDomain, AEStronglyMeasurable (F p) m.μ)
    (hbound : ∀ p ∈ m.priceDomain, ∀ᵐ θ ∂m.μ, ‖F p θ‖ ≤ m.psiDom k θ (p k))
    (hcont : ∀ᵐ θ ∂m.μ, ContinuousOn (fun p ↦ F p θ) m.priceDomain) :
    ContinuousOn (fun p ↦ ∫ θ, F p θ ∂m.μ) m.priceDomain := by
  intro p₀ hp₀; obtain ⟨φ, δ, _, hφ_int, _, hdom⟩ := (hl k).2 (p₀ k)
    ((m.mem_priceDomain_iff.mp hp₀) k).1 ((m.mem_priceDomain_iff.mp hp₀) k).2
  have hIoo : (fun p : Fin J → ℝ ↦ p k) ⁻¹' Set.Ioo (p₀ k - δ) (p₀ k + δ) ∈ 𝓝 p₀ :=
    (isOpen_Ioo.preimage (continuous_apply k)).mem_nhds
      (show p₀ k - δ < p₀ k ∧ p₀ k < p₀ k + δ from ⟨by linarith, by linarith⟩)
  have hnb : m.priceDomain ∩ {p : Fin J → ℝ | |p k - p₀ k| < δ} ∈ 𝓝 p₀ :=
    Filter.inter_mem (m.isOpen_priceDomain.mem_nhds hp₀)
      (Filter.mem_of_superset hIoo fun q hq ↦ by
        change |q k - p₀ k| < δ; rw [abs_lt]; constructor <;> linarith [hq.1, hq.2])
  refine (continuousAt_of_dominated
    (by filter_upwards [m.isOpen_priceDomain.mem_nhds hp₀] with p hp; exact hmeas p hp)
    (by filter_upwards [hnb] with p ⟨hp, hdist⟩; filter_upwards [hbound p hp, hdom] with θ h1 h2
        exact h1.trans (h2 (p k) ((m.mem_priceDomain_iff.mp hp) k).1
          ((m.mem_priceDomain_iff.mp hp) k).2 hdist)) hφ_int
    (by filter_upwards [hcont] with θ hθ
        exact hθ.continuousAt (m.isOpen_priceDomain.mem_nhds hp₀))).continuousWithinAt

/-- Continuity of the mixed-logit partial derivative `partialDeriv (m.choiceProb j) k` on
`priceDomain`. -/
theorem continuousOn_partialDeriv_choiceProb (hm : m.IsMixedLogitUtility)
    (hl : m.HasLeibnizRuleCondition) (j k : Fin J) :
    ContinuousOn (partialDeriv (m.choiceProb j) k) m.priceDomain :=
  (m.continuousOn_integral_of_psiDom hl k
    (fun _ hp ↦ m.aestronglyMeasurable_partialDeriv_logitProb hm hl hp j k)
    (fun _ hp ↦ by filter_upwards [m.abs_partialDeriv_logitProb_le_psiDom_ae hm hl hp j k] with θ hθ
                   simpa [Real.norm_eq_abs] using hθ)
    (m.continuousOn_partialDeriv_logitProb_ae hm hl j k)).congr
    fun p hp ↦ m.partialDeriv_choiceProb_eq_integral hm hl hp j k
private lemma contDiffOn_one_of_partialDeriv {S : Set (Fin J → ℝ)} (hS : IsOpen S)
    {g : (Fin J → ℝ) → ℝ} {D : Fin J → (Fin J → ℝ) → ℝ}
    (hd : ∀ k : Fin J, ∀ p ∈ S, HasDerivAt (fun t ↦ g (Function.update p k t)) (D k p) (p k))
    (hc : ∀ k : Fin J, ContinuousOn (D k) S) : ContDiffOn ℝ 1 g S := by
  let g' : (Fin J → ℝ) → (Fin J → ℝ) →L[ℝ] ℝ := fun p ↦
    ∑ k : Fin J, D k p • ContinuousLinearMap.proj (R := ℝ) (ι := Fin J) (φ := fun _ ↦ ℝ) k
  have hfderiv : ∀ p ∈ S, HasFDerivAt g (g' p) p := by
    intro p hp; rw [hasFDerivAt_iff_tendsto, Metric.tendsto_nhds]; intro ε hε
    obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.isOpen_iff.mp hS p hp
    rcases eq_or_ne J 0 with rfl | hJ
    · refine Eventually.of_forall fun q ↦ ?_; have hqp : q = p := Subsingleton.elim q p
      have h0 : ‖q - p‖⁻¹ * ‖g q - g p - g' p (q - p)‖ = 0 := by
        rw [hqp, sub_self, norm_zero, inv_zero, zero_mul]
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (h0 ▸ le_rfl), h0]; exact hε
    · have hcont_k : ∀ k : Fin J, ∃ r_k : ℝ, 0 < r_k ∧ ∀ y ∈ Metric.ball p r_k,
          |D k y - D k p| < ε / (J + 1 : ℝ) := fun k ↦
        Metric.continuousAt_iff.mp ((hc k).continuousAt (hS.mem_nhds hp))
          (ε / (J + 1 : ℝ)) (div_pos hε (by positivity))
      choose rk hrk_pos hrk using hcont_k
      have hne : (Finset.univ : Finset (Fin J)).Nonempty :=
        ⟨⟨0, Nat.pos_of_ne_zero hJ⟩, Finset.mem_univ _⟩
      let r := min r₁ (Finset.univ.inf' hne rk)
      have hr_pos : 0 < r := lt_min hr₁_pos ((Finset.lt_inf'_iff _).mpr fun k _ ↦ hrk_pos k)
      filter_upwards [Metric.ball_mem_nhds p hr_pos] with q hq
      have hq_dist : ‖q - p‖ < r := by simpa [dist_eq_norm] using hq
      let path : ℕ → Fin J → ℝ := fun n i ↦ if (i : ℕ) < n then q i else p i
      have hpath0 : path 0 = p := by ext i; simp [path]
      have hpathJ : path J = q := by ext i; simp [path, i.isLt]
      have hpath_upd : ∀ k : Fin J, path (k.1 + 1) = Function.update (path k.1) k (q k) := by
        intro k; ext i; by_cases hik : i = k
        · subst hik; simp [path]
        · have hne_val : (i : ℕ) ≠ (k : ℕ) := fun h ↦ hik (Fin.ext h)
          have hiff : (i : ℕ) < (k : ℕ) + 1 ↔ (i : ℕ) < (k : ℕ) := by omega
          simp [path, Function.update_of_ne hik, hiff]
      have hpath_ball : ∀ (k : Fin J) (t : ℝ), t ∈ Set.uIcc (p k) (q k) →
          Function.update (path k.1) k t ∈ Metric.ball p r := fun k t ht ↦ by
        rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hr_pos]; intro i; rw [Pi.sub_apply]
        by_cases hik : i = k
        · subst hik; rw [Function.update_self, Real.norm_eq_abs]
          have htk : |t - p i| ≤ |q i - p i| := by
            rcases le_total (p i) (q i) with hle | hle
            · rw [Set.uIcc_of_le hle] at ht
              rw [abs_of_nonneg (sub_nonneg.mpr ht.1), abs_of_nonneg (sub_nonneg.mpr hle)]
              linarith [ht.2]
            · rw [Set.uIcc_of_ge hle] at ht
              rw [abs_of_nonpos (sub_nonpos.mpr ht.2), abs_of_nonpos (sub_nonpos.mpr hle)]
              linarith [ht.1]
          exact htk.trans_lt ((norm_le_pi_norm (q - p) i).trans_lt hq_dist)
        · rw [Function.update_of_ne hik]; by_cases hlt : (i : ℕ) < (k : ℕ)
          · simp only [path, hlt, ↓reduceIte]; exact (norm_le_pi_norm (q - p) i).trans_lt hq_dist
          · simpa [path, hlt] using hr_pos
      have hstep : ∀ k : Fin J, ‖(g (path (k.1 + 1)) - g (path k.1)) - D k p * (q k - p k)‖ ≤
          (ε / (J + 1 : ℝ)) * ‖q - p‖ := fun k ↦ by
        let h_k : ℝ → ℝ := fun t ↦ g (Function.update (path k.1) k t) - D k p * t
        have hh_eq : h_k (q k) - h_k (p k) =
            (g (path (k.1 + 1)) - g (path k.1)) - D k p * (q k - p k) := by
          have hp_eq : Function.update (path k.1) k (p k) = path k.1 := by
            ext i; by_cases hik : i = k <;> simp [path, hik]
          simp only [h_k, hpath_upd k, hp_eq]; ring
        have hh_deriv : ∀ t ∈ Set.uIcc (p k) (q k),
            HasDerivAt h_k (D k (Function.update (path k.1) k t) - D k p) t := fun t ht ↦ by
          have hmem_S := hr₁ (lt_of_lt_of_le (Metric.mem_ball.mp (hpath_ball k t ht))
            (min_le_left _ _))
          have hdk := hd k (Function.update (path k.1) k t) hmem_S
          simp only [Function.update_idem, Function.update_self] at hdk
          exact hdk.sub (by simpa using (hasDerivAt_id t).const_mul (D k p))
        have hh_bound : ∀ t ∈ Set.uIcc (p k) (q k),
            ‖D k (Function.update (path k.1) k t) - D k p‖ ≤ ε / (J + 1 : ℝ) := fun t ht ↦
          (hrk k _ (lt_of_lt_of_le (Metric.mem_ball.mp (hpath_ball k t ht))
            ((min_le_right _ _).trans (Finset.inf'_le rk (Finset.mem_univ k))))).le
        have hmv : ‖h_k (q k) - h_k (p k)‖ ≤ (ε / (J + 1 : ℝ)) * |q k - p k| := by
          rcases le_total (p k) (q k) with hle | hle
          · rw [Set.uIcc_of_le hle] at hh_deriv hh_bound; rw [abs_of_nonneg (sub_nonneg.mpr hle)]
            exact norm_image_sub_le_of_norm_deriv_le_segment'
              (fun t ht ↦ (hh_deriv t ht).hasDerivWithinAt)
              (fun t ht ↦ hh_bound t (Set.Ico_subset_Icc_self ht)) (q k) (Set.right_mem_Icc.mpr hle)
          · rw [Set.uIcc_of_ge hle] at hh_deriv hh_bound
            rw [norm_sub_rev, abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
            exact norm_image_sub_le_of_norm_deriv_le_segment'
              (fun t ht ↦ (hh_deriv t ht).hasDerivWithinAt)
              (fun t ht ↦ hh_bound t (Set.Ico_subset_Icc_self ht)) (p k) (Set.right_mem_Icc.mpr hle)
        rw [← hh_eq]; exact hmv.trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm (q - p) k)
          (div_pos hε (by positivity)).le)
      have htel : g q - g p - g' p (q - p) =
          ∑ k : Fin J, ((g (path (k.1 + 1)) - g (path k.1)) - D k p * (q k - p k)) := by
        have hsum_g : ∑ k : Fin J, (g (path (k.1 + 1)) - g (path k.1)) = g q - g p := by
          rw [Fin.sum_univ_eq_sum_range (fun n ↦ g (path (n + 1)) - g (path n)) J,
            Finset.sum_range_sub (fun n ↦ g (path n)) J, hpathJ, hpath0]
        rw [Finset.sum_sub_distrib, hsum_g]; simp [g', sum_apply, smul_eq_mul]
      rw [Real.dist_eq, sub_zero, abs_of_nonneg
        (mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _))]
      by_cases hqp_eq : q = p
      · subst hqp_eq; simpa using hε
      · have hnorm_pos : 0 < ‖q - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hqp_eq)
        have hsum_norm : ‖g q - g p - g' p (q - p)‖ ≤ (J : ℝ) * (ε / (J + 1 : ℝ)) * ‖q - p‖ := by
          rw [htel]; refine (norm_sum_le _ _).trans ?_
          calc ∑ k : Fin J, ‖(g (path (k.1 + 1)) - g (path k.1)) - D k p * (q k - p k)‖
              ≤ ∑ _ : Fin J, (ε / (J + 1 : ℝ)) * ‖q - p‖ := Finset.sum_le_sum fun k _ ↦ hstep k
            _ = (J : ℝ) * (ε / (J + 1 : ℝ)) * ‖q - p‖ := by
                simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, mul_assoc]
        calc ‖q - p‖⁻¹ * ‖g q - g p - g' p (q - p)‖
            ≤ ‖q - p‖⁻¹ * ((J : ℝ) * (ε / (J + 1 : ℝ)) * ‖q - p‖) :=
              mul_le_mul_of_nonneg_left hsum_norm (inv_nonneg.mpr hnorm_pos.le)
          _ = (J : ℝ) / (J + 1 : ℝ) * ε := by field_simp [hnorm_pos.ne']
          _ < 1 * ε := mul_lt_mul_of_pos_right (by rw [div_lt_one (by positivity)]; linarith) hε
          _ = ε := one_mul ε
  have hg'_cont : ContinuousOn g' S :=
    continuousOn_finsetSum _ fun k _ ↦ (hc k).smul continuousOn_const
  have hfderivWithin_eq : ContinuousOn (fderivWithin ℝ g S) S :=
    hg'_cont.congr fun p hp ↦ by rw [fderivWithin_of_isOpen hS hp, (hfderiv p hp).fderiv]
  have hcd_one : ContDiffOn ℝ ((0 : ℕ∞ω) + 1) g S := contDiffOn_succ_of_fderivWithin
    (fun p hp ↦ (hfderiv p hp).differentiableAt.differentiableWithinAt)
    (fun h ↦ absurd h (by simp)) (contDiffOn_zero.mpr hfderivWithin_eq)
  simpa using hcd_one

/-- Under `IsMixedLogitUtility` and `HasLeibnizRuleCondition`, `choiceProbVec` is `C^1` on
`priceDomain`. -/
theorem contDiffOn_choiceProbVec_of_hasLeibnizRuleCondition (hm : m.IsMixedLogitUtility)
    (hl : m.HasLeibnizRuleCondition) : ContDiffOn ℝ 1 m.choiceProbVec m.priceDomain :=
  contDiffOn_pi.mpr fun j ↦ contDiffOn_one_of_partialDeriv m.isOpen_priceDomain
    (fun k p hp ↦ by
      rw [m.partialDeriv_choiceProb_eq_integral hm hl hp j k]
      exact m.hasDerivAt_choiceProb_leibniz hm hl hp j k)
    (fun k ↦ m.continuousOn_partialDeriv_choiceProb hm hl j k)

end LeibnizAndC1

end MixedLogitModel
end Papers.arxiv_1012_5836
