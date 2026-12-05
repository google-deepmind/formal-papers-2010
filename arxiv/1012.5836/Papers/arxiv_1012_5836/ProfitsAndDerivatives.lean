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

public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_1012_5836.LeibnizRule
public import Papers.arxiv_1012_5836.ProfitsAndStationarity

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Instances.Matrix

/-!
# Mixed-Logit Jacobian Decomposition, Inclusive Values, and Matrix Continuity

Formalization of Section 2.5 (`MixedLogitDerivatives`, inclusive-value derivative, symmetry
characterization of `Γ`, and continuity of `Λ`, `Γ`, and `\tilde{D}P`) in Morrow & Skerlos
(`arXiv:1012.5836v1`, `framework.tex`). Re-exports `ProfitsAndStationarity` and `LeibnizRule`.

## Main declarations
- `Papers.arxiv_1012_5836.MixedLogitModel.lambdaIntegrand`, `integrable_lambdaIntegrand`,
  `integrable_gammaIntegrand`, `choiceJac_eq_lambdaMat_sub_gammaMat`,
  `intraFirmJac_eq_lambdaMat_sub_intraFirmGamma`.
- `Papers.arxiv_1012_5836.MixedLogitModel.hasDerivAt_inclusiveValueL`,
  `hasDerivAt_inclusiveValue`, `partialDeriv_inclusiveValue_eq_lambdaDiag`.
- `Papers.arxiv_1012_5836.MixedLogitModel.gammaMat_symm_of_deriv_const`,
  `gammaMat_eq_comm_iff_of_strictAnti`, `gammaMat_eq_comm_iff_of_strictMono`.
- `Papers.arxiv_1012_5836.MixedLogitModel.continuousOn_lambdaDiag`, `continuousOn_gammaMat`,
  `continuousOn_intraFirmJac`.

## Source correspondence
- `framework.tex`, Section 2.5 (lines 724–895):
  `MixedLogitDerivatives`.

## Formalization Notes
- None.
-/

@[expose] public section

namespace Papers.arxiv_1012_5836
namespace MixedLogitModel

open Filter MeasureTheory Set
open scoped ENNReal Topology Matrix ContDiff

section DerivativeDecomposition
variable {Θ : Type*} [MeasurableSpace Θ] {J F : ℕ} (m : MixedLogitModel Θ J F)
/-- Pointwise integrand `(Dw_k)(θ, p_k) P_k^L(θ, p)` of `λ_k(p)` on `activeSet (p k)`, extended by
`0` outside `activeSet (p k)`. -/
noncomputable def lambdaIntegrand (k : Fin J) (θ : Θ) (p : Fin J → ℝ) : ℝ :=
  @ite ℝ (θ ∈ m.activeSet (p k)) (Classical.propDecidable _)
    (deriv (m.w k θ) (p k) * m.logitProb k θ p) 0
lemma lambdaIntegrand_def (k : Fin J) (θ : Θ) (p : Fin J → ℝ) :
    m.lambdaIntegrand k θ p = @ite ℝ (θ ∈ m.activeSet (p k)) (Classical.propDecidable _)
      (deriv (m.w k θ) (p k) * m.logitProb k θ p) 0 := rfl
lemma lambdaIntegrand_of_mem {k : Fin J} {θ : Θ} {p : Fin J → ℝ} (h : θ ∈ m.activeSet (p k)) :
    m.lambdaIntegrand k θ p = deriv (m.w k θ) (p k) * m.logitProb k θ p := by
  simp only [lambdaIntegrand, h, ↓reduceIte]
lemma lambdaIntegrand_of_notMem {k : Fin J} {θ : Θ} {p : Fin J → ℝ} (h : θ ∉ m.activeSet (p k)) :
    m.lambdaIntegrand k θ p = 0 := by simp only [lambdaIntegrand, h, ↓reduceIte]
private lemma lambdaIntegrand_eq_div (k : Fin J) (θ : Θ) (p : Fin J → ℝ) :
    m.lambdaIntegrand k θ p = m.logitDerivFormula k k θ p / (1 - m.logitProb k θ p) := by
  have hlt1 : 0 < 1 - m.logitProb k θ p := sub_pos.mpr (m.logitProb_lt_one k θ p)
  by_cases hact : θ ∈ m.activeSet (p k)
  · rw [m.lambdaIntegrand_of_mem hact, m.logitDerivFormula_of_mem hact]
    simp only [↓reduceIte]; field_simp [hlt1.ne']
  · rw [m.lambdaIntegrand_of_notMem hact, m.logitDerivFormula_of_notMem hact, zero_div]
private lemma abs_lambdaIntegrand_le_psiDom (k : Fin J) (θ : Θ) (p : Fin J → ℝ) :
    |m.lambdaIntegrand k θ p| ≤ m.psiDom k θ (p k) := by
  by_cases hact : θ ∈ m.activeSet (p k)
  · rw [m.lambdaIntegrand_of_mem hact, m.psiDom_of_lt ((m.mem_activeSet_iff).mp hact), abs_mul,
      abs_of_nonneg (m.logitProb_nonneg k θ p)]
    exact mul_le_mul_of_nonneg_left (m.logitProb_le_singleLogitUpper k θ p) (abs_nonneg _)
  · rw [m.lambdaIntegrand_of_notMem hact, abs_zero,
      m.psiDom_of_le (not_lt.mp fun h ↦ hact ((m.mem_activeSet_iff).mpr h))]
private lemma aestronglyMeasurable_lambdaIntegrand (hm : m.IsMixedLogitUtility)
    (hl : m.HasLeibnizRuleCondition) {p : Fin J → ℝ} (hp : p ∈ m.priceDomain) (k : Fin J) :
    AEStronglyMeasurable (fun θ ↦ m.lambdaIntegrand k θ p) m.μ := by
  refine ((m.aestronglyMeasurable_partialDeriv_logitProb hm hl hp k k).div₀
    ((aestronglyMeasurable_const (b := (1 : ℝ))).sub
      (aestronglyMeasurable_logitProb hm k p))).congr ?_
  filter_upwards [m.partialDeriv_logitProb_eq_formula_ae hm hl k k] with θ hθ
  dsimp only [Pi.div_apply, Pi.sub_apply]; rw [hθ p hp, m.lambdaIntegrand_eq_div]
lemma integrable_lambdaIntegrand (hm : m.IsMixedLogitUtility) (hl : m.HasLeibnizRuleCondition)
    {p : Fin J → ℝ} (hp : p ∈ m.priceDomain) (k : Fin J) :
    Integrable (fun θ ↦ m.lambdaIntegrand k θ p) m.μ := by
  obtain ⟨φ, δ, hδ_pos, hφ_int, _, hdom⟩ := (hl k).2 (p k)
    ((m.mem_priceDomain_iff.mp hp) k).1 ((m.mem_priceDomain_iff.mp hp) k).2
  refine hφ_int.mono' (m.aestronglyMeasurable_lambdaIntegrand hm hl hp k) ?_
  filter_upwards [hdom] with θ hθ; rw [Real.norm_eq_abs]
  exact (m.abs_lambdaIntegrand_le_psiDom k θ p).trans (hθ (p k)
    ((m.mem_priceDomain_iff.mp hp) k).1 ((m.mem_priceDomain_iff.mp hp) k).2
      (by simpa [abs_zero] using hδ_pos))
lemma lambdaDiag_eq_integral_lambdaIntegrand (hm : m.IsMixedLogitUtility) (p : Fin J → ℝ)
    (k : Fin J) : m.lambdaDiag p k = ∫ θ, m.lambdaIntegrand k θ p ∂m.μ := by
  rw [lambdaDiag_apply, ← integral_indicator (measurableSet_activeSet hm (p k))]
  refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
  by_cases h : θ ∈ m.activeSet (p k) <;>
    simp [h, m.lambdaIntegrand_of_mem, m.lambdaIntegrand_of_notMem]
lemma integrable_gammaIntegrand (hm : m.IsMixedLogitUtility) (hl : m.HasLeibnizRuleCondition)
    {p : Fin J → ℝ} (hp : p ∈ m.priceDomain) (j k : Fin J) :
    Integrable (fun θ ↦ m.logitProb j θ p * m.lambdaIntegrand k θ p) m.μ := by
  refine (m.integrable_lambdaIntegrand hm hl hp k).norm.mono'
    ((aestronglyMeasurable_logitProb hm j p).mul
      (m.aestronglyMeasurable_lambdaIntegrand hm hl hp k)) (Eventually.of_forall fun θ ↦ ?_)
  rw [norm_mul, Real.norm_of_nonneg (m.logitProb_nonneg j θ p), Real.norm_eq_abs]
  exact mul_le_of_le_one_left (abs_nonneg _) (m.logitProb_le_one j θ p)
lemma gammaMat_eq_integral (hm : m.IsMixedLogitUtility) (p : Fin J → ℝ) (j k : Fin J) :
    m.gammaMat p j k = ∫ θ, m.logitProb j θ p * m.lambdaIntegrand k θ p ∂m.μ := by
  rw [gammaMat_apply, ← integral_indicator
    ((measurableSet_activeSet hm (p j)).inter (measurableSet_activeSet hm (p k)))]
  congr 1; ext θ; by_cases h : θ ∈ m.activeSet (p j) ∩ m.activeSet (p k)
  · simp only [Set.indicator_of_mem h, m.lambdaIntegrand_of_mem h.2]; ring
  · rw [Set.indicator_of_notMem h]; by_cases hk : θ ∈ m.activeSet (p k)
    · rw [m.logitProb_eq_zero_of_notMem_activeSet (fun hj ↦ h ⟨hj, hk⟩), zero_mul]
    · rw [m.lambdaIntegrand_of_notMem hk, mul_zero]

/-- Choice probability Jacobian decomposition (`MixedLogitDerivatives`):
`(DP)(p) = Λ(p) - Γ(p)` on `priceDomain`. -/
theorem choiceJac_eq_lambdaMat_sub_gammaMat (hm : m.IsMixedLogitUtility)
    (hl : m.HasLeibnizRuleCondition) {p : Fin J → ℝ} (hp : p ∈ m.priceDomain) :
    m.choiceJac p = m.lambdaMat p - m.gammaMat p := by
  ext j k; rw [choiceJac_apply, Matrix.sub_apply, lambdaMat_apply,
    m.partialDeriv_choiceProb_eq_integral hm hl hp j k]
  have h_ae : ∀ᵐ θ ∂m.μ, partialDeriv (m.logitProb j θ) k p =
      (if j = k then m.lambdaIntegrand k θ p else 0) -
        m.logitProb j θ p * m.lambdaIntegrand k θ p := by
    filter_upwards [m.partialDeriv_logitProb_eq_formula_ae hm hl j k] with θ hθ
    rw [hθ p hp]; by_cases hact : θ ∈ m.activeSet (p k)
    · rw [m.logitDerivFormula_of_mem hact, m.lambdaIntegrand_of_mem hact]
      by_cases hjk : j = k
      · subst hjk; simp; ring
      · simp [hjk]; ring
    · rw [m.logitDerivFormula_of_notMem hact, m.lambdaIntegrand_of_notMem hact]; simp
  rw [integral_congr_ae h_ae]
  have hint1 : Integrable (fun θ ↦ if j = k then m.lambdaIntegrand k θ p else 0) m.μ := by
    by_cases hjk : j = k <;> [simpa [hjk] using m.integrable_lambdaIntegrand hm hl hp k; simp [hjk]]
  rw [integral_sub hint1 (m.integrable_gammaIntegrand hm hl hp j k),
    ← m.gammaMat_eq_integral hm p j k]
  by_cases hjk : j = k
  · subst hjk; simp only [↓reduceIte]; rw [m.lambdaDiag_eq_integral_lambdaIntegrand hm p j]
  · simp [hjk]

/-- Intra-firm Jacobian decomposition (`MixedLogitDerivatives`):
`(\tilde{D}P)(p) = Λ(p) - \tilde{Γ}(p)` on `priceDomain`. -/
theorem intraFirmJac_eq_lambdaMat_sub_intraFirmGamma (hm : m.IsMixedLogitUtility)
    (hl : m.HasLeibnizRuleCondition) {p : Fin J → ℝ} (hp : p ∈ m.priceDomain) :
    m.intraFirmJac p = m.lambdaMat p - m.intraFirmGamma p := by
  have hcj := m.choiceJac_eq_lambdaMat_sub_gammaMat hm hl hp
  ext j k; by_cases hjk : m.firm j = m.firm k
  · have h := congr_fun (congr_fun hcj j) k
    simp only [choiceJac_apply, Matrix.sub_apply, lambdaMat_apply] at h
    rw [m.intraFirmJac_apply_of_eq hjk, Matrix.sub_apply, lambdaMat_apply,
      m.intraFirmGamma_apply_of_eq hjk, h]
  · have hne : j ≠ k := fun h ↦ hjk (h ▸ rfl)
    rw [m.intraFirmJac_apply_of_ne hjk, Matrix.sub_apply, lambdaMat_apply, ite_eq_right_iff.mpr
      (fun h ↦ absurd h hne), m.intraFirmGamma_apply_of_ne hjk, sub_zero]
private lemma hasDerivAt_inclusiveValueL_good {θ : Θ} (k : Fin J)
    (hw_cd : ContDiffOn ℝ 1 (m.w k θ) {q | 0 < q ∧ ENNReal.ofReal q < m.ς θ})
    (hw_bot : m.ς θ ≠ ⊤ → Tendsto (m.w k θ) (𝓝[<] (m.ς θ).toReal) atBot)
    (hpsi : ContinuousOn (m.psiDom k θ) {q | 0 < q ∧ ENNReal.ofReal q < m.ςStar})
    {p : Fin J → ℝ} (hp : p ∈ m.priceDomain) :
    HasDerivAt (fun t ↦ m.inclusiveValueL θ (Function.update p k t))
      (m.lambdaIntegrand k θ p) (p k) := by
  let rest : ℝ := Real.exp (m.ϑ θ) + ∑ i ∈ Finset.univ.erase k, m.expUtil i θ (p i)
  have hrest_pos : 0 < rest := add_pos_of_pos_of_nonneg (Real.exp_pos _)
    (Finset.sum_nonneg fun i _ ↦ m.expUtil_nonneg i θ (p i))
  have hident : ∀ t : ℝ, m.inclusiveValueL θ (Function.update p k t) =
      Real.log rest - Real.log (1 - m.logitProb k θ (Function.update p k t)) := fun t ↦ by
    have hden : m.denom θ (Function.update p k t) = rest + m.expUtil k θ t := by
      rw [denom_def, ← Finset.sum_erase_add _ _ (Finset.mem_univ k), Finset.sum_congr rfl
        fun i hi ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)],
        Function.update_self]; ring
    have h1sub : 1 - m.logitProb k θ (Function.update p k t) =
        rest / m.denom θ (Function.update p k t) := by
      rw [logitProb_def, Function.update_self, one_sub_div (m.denom_pos θ _).ne', hden,
        add_sub_cancel_right]
    have hlt1 := sub_pos.mpr (m.logitProb_lt_one k θ (Function.update p k t))
    rw [inclusiveValueL_def, show m.denom θ (Function.update p k t) =
        rest / (1 - m.logitProb k θ (Function.update p k t)) by
      rw [h1sub, div_div_cancel₀ hrest_pos.ne'], Real.log_div hrest_pos.ne' hlt1.ne']
  have hd := m.hasDerivAt_logitProb_good k k hw_cd hw_bot hpsi hp
  have hne1 : 1 - m.logitProb k θ (Function.update p k (p k)) ≠ 0 := by
    rw [Function.update_eq_self]; exact (sub_pos.mpr (m.logitProb_lt_one k θ p)).ne'
  refine (((hasDerivAt_const (p k) (Real.log rest)).fun_sub
      (((hasDerivAt_const (p k) (1 : ℝ)).fun_sub hd).log hne1)).congr_of_eventuallyEq
      (Eventually.of_forall hident)).congr_deriv ?_
  rw [Function.update_eq_self, m.lambdaIntegrand_eq_div]; ring

/-- Pointwise coordinate derivative of the conditional inclusive value `inclusiveValueL` on
`priceDomain`, valid for `μ`-a.e. `θ`. -/
theorem hasDerivAt_inclusiveValueL (hm : m.IsMixedLogitUtility) (hl : m.HasLeibnizRuleCondition)
    {p : Fin J → ℝ} (hp : p ∈ m.priceDomain) (k : Fin J) :
    ∀ᵐ θ ∂m.μ, HasDerivAt (fun t ↦ m.inclusiveValueL θ (Function.update p k t))
      (m.lambdaIntegrand k θ p) (p k) := by
  filter_upwards [m.goodTheta_ae hm hl] with θ ⟨_, _, hw, hpsi⟩
  exact m.hasDerivAt_inclusiveValueL_good k (hw k).1 (hw k).2.2.2 (hpsi k) hp

/-- Coordinate derivative of the aggregate inclusive value `inclusiveValue` on `priceDomain`:
`D_k ι(p) = λ_k(p)`. -/
theorem hasDerivAt_inclusiveValue (hm : m.IsMixedLogitUtility) (hl : m.HasLeibnizRuleCondition)
    {p : Fin J → ℝ} (hp : p ∈ m.priceDomain)
    (hint : Integrable (fun θ ↦ m.inclusiveValueL θ p) m.μ) (k : Fin J) :
    HasDerivAt (fun t ↦ m.inclusiveValue (Function.update p k t)) (m.lambdaDiag p k) (p k) := by
  have haesm_log : ∀ {f : Θ → ℝ}, AEStronglyMeasurable f m.μ → (∀ θ, 0 < f θ) →
      AEStronglyMeasurable (fun θ ↦ Real.log (f θ)) m.μ := fun {f} hf hpos ↦
    aestronglyMeasurable_of_tendsto_ae atTop (fun n : ℕ ↦
      ((continuous_id.max continuous_const).log fun x ↦
        (lt_of_lt_of_le (by positivity : (0 : ℝ) < ((n : ℝ) + 1)⁻¹) (le_max_right x _)).ne'
        ).comp_aestronglyMeasurable hf) (Eventually.of_forall fun θ ↦
      tendsto_const_nhds.congr' (by
        filter_upwards [(tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add
          (tendsto_const_nhds (x := (1 : ℝ))))).eventually (gt_mem_nhds (hpos θ))] with n hn
        change Real.log (f θ) = Real.log (max (f θ) ((n : ℝ) + 1)⁻¹)
        rw [max_eq_left (by simpa using hn.le)]))
  have hmeas_q : ∀ q : Fin J → ℝ, AEStronglyMeasurable (fun θ ↦ m.inclusiveValueL θ q) m.μ := by
    intro q; have hlog_m : ∀ r : Fin J → ℝ,
        AEStronglyMeasurable (fun θ ↦ Real.log (1 - ∑ j : Fin J, m.logitProb j θ r)) m.μ :=
      fun r ↦ haesm_log (aestronglyMeasurable_const.sub
        (Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦ aestronglyMeasurable_logitProb hm j r))
        (fun θ ↦ sub_pos.mpr (m.sum_logitProb_lt_one θ r))
    refine ((hint.aestronglyMeasurable.add (hlog_m p)).sub (hlog_m q)).congr
      (Eventually.of_forall fun θ ↦ ?_)
    have hrel : ∀ r : Fin J → ℝ,
        Real.log (1 - ∑ j : Fin J, m.logitProb j θ r) = m.ϑ θ - m.inclusiveValueL θ r := fun r ↦ by
      rw [show 1 - ∑ j : Fin J, m.logitProb j θ r = Real.exp (m.ϑ θ) / m.denom θ r by
          linarith [m.sum_logitProb_eq_one_sub θ r],
        Real.log_div (Real.exp_pos _).ne' (m.denom_pos θ r).ne', Real.log_exp, inclusiveValueL_def]
    simp only [Pi.add_apply, Pi.sub_apply]; linarith [hrel p, hrel q]
  simp_rw [inclusiveValue_def]; rw [m.lambdaDiag_eq_integral_lambdaIntegrand hm p k]
  refine m.hasDerivAt_integral_of_psiDom hl hp k (fun q θ ↦ m.inclusiveValueL θ q)
    (fun q θ ↦ m.lambdaIntegrand k θ q) (fun t ↦ hmeas_q (Function.update p k t)) hint
    (m.aestronglyMeasurable_lambdaIntegrand hm hl hp k) (Eventually.of_forall fun θ q _ ↦ by
      simpa [Real.norm_eq_abs] using m.abs_lambdaIntegrand_le_psiDom k θ q) ?_
  filter_upwards [m.goodTheta_ae hm hl] with θ ⟨_, _, hw, hpsi⟩ q hq
  exact m.hasDerivAt_inclusiveValueL_good k (hw k).1 (hw k).2.2.2 (hpsi k) hq

/-- Partial derivative identity `partialDeriv m.inclusiveValue k p = m.lambdaDiag p k` on
`priceDomain`. -/
theorem partialDeriv_inclusiveValue_eq_lambdaDiag (hm : m.IsMixedLogitUtility)
    (hl : m.HasLeibnizRuleCondition) {p : Fin J → ℝ} (hp : p ∈ m.priceDomain)
    (hint : Integrable (fun θ ↦ m.inclusiveValueL θ p) m.μ) (k : Fin J) :
    partialDeriv m.inclusiveValue k p = m.lambdaDiag p k := by
  rw [partialDeriv_def]; exact (m.hasDerivAt_inclusiveValue hm hl hp hint k).deriv
private lemma gammaMat_eq_comm_of_deriv_eq_ae (hm : m.IsMixedLogitUtility) {p : Fin J → ℝ}
    {j k : Fin J} (heq : ∀ᵐ θ ∂m.μ, θ ∈ m.activeSet (p j) ∩ m.activeSet (p k) →
      deriv (m.w j θ) (p j) = deriv (m.w k θ) (p k)) :
    m.gammaMat p j k = m.gammaMat p k j := by
  rw [gammaMat_apply, gammaMat_apply, Set.inter_comm (m.activeSet (p k)) (m.activeSet (p j))]
  refine setIntegral_congr_ae
    ((measurableSet_activeSet hm (p j)).inter (measurableSet_activeSet hm (p k))) ?_
  filter_upwards [heq] with θ hθ hmem; rw [hθ hmem]; ring
private lemma gammaMat_lt_of_deriv_lt_ae (hm : m.IsMixedLogitUtility)
    (hl : m.HasLeibnizRuleCondition) {p : Fin J → ℝ} (hp : p ∈ m.priceDomain) {j k : Fin J}
    (hlt : ∀ᵐ θ ∂m.μ, θ ∈ m.activeSet (p j) ∩ m.activeSet (p k) →
      deriv (m.w k θ) (p k) < deriv (m.w j θ) (p j)) :
    m.gammaMat p j k < m.gammaMat p k j := by
  let S := m.activeSet (p j) ∩ m.activeSet (p k)
  have hS_pos : 0 < m.μ S := by
    have hmax_pos : 0 < m.μ (m.activeSet (max (p j) (p k))) := by
      rcases max_choice (p j) (p k) with hmax | hmax <;>
        simpa [hmax] using m.activeSet_pos_measure_of_mem_priceDomain hp _
    exact lt_of_lt_of_le hmax_pos (measure_mono fun θ hθ ↦
      ⟨m.activeSet_anti (le_max_left _ _) hθ, m.activeSet_anti (le_max_right _ _) hθ⟩)
  let d : Θ → ℝ := fun θ ↦
    m.logitProb k θ p * m.lambdaIntegrand j θ p - m.logitProb j θ p * m.lambdaIntegrand k θ p
  have hd_int : Integrable d m.μ :=
    (m.integrable_gammaIntegrand hm hl hp k j).sub (m.integrable_gammaIntegrand hm hl hp j k)
  have hd_eq : ∀ θ, d θ = S.indicator (fun θ ↦ m.logitProb j θ p * m.logitProb k θ p *
      (deriv (m.w j θ) (p j) - deriv (m.w k θ) (p k))) θ := fun θ ↦ by
    by_cases hS : θ ∈ S
    · rw [Set.indicator_of_mem hS]; dsimp only [d]
      rw [m.lambdaIntegrand_of_mem hS.1, m.lambdaIntegrand_of_mem hS.2]; ring
    · rw [Set.indicator_of_notMem hS]; dsimp only [d]; by_cases hj : θ ∈ m.activeSet (p j)
      · have hk : θ ∉ m.activeSet (p k) := fun hk ↦ hS ⟨hj, hk⟩
        rw [m.logitProb_eq_zero_of_notMem_activeSet hk, m.lambdaIntegrand_of_notMem hk,
          zero_mul, mul_zero, sub_zero]
      · rw [m.logitProb_eq_zero_of_notMem_activeSet hj, m.lambdaIntegrand_of_notMem hj,
          mul_zero, zero_mul, sub_zero]
  have hnonneg : ∀ᵐ θ ∂m.μ, 0 ≤ d θ := by
    filter_upwards [hlt] with θ hθ; rw [hd_eq θ]; by_cases hS : θ ∈ S
    · rw [Set.indicator_of_mem hS]
      exact mul_nonneg (mul_nonneg (m.logitProb_nonneg j θ p) (m.logitProb_nonneg k θ p))
        (sub_nonneg.mpr (hθ hS).le)
    · rw [Set.indicator_of_notMem hS]
  have hsetpos : 0 < ∫ θ in S, d θ ∂m.μ := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_restrict_of_ae hnonneg) hd_int.integrableOn]
    have hnull : m.μ (S \ (Function.support d ∩ S)) = 0 := measure_mono_null
      (s := S \ (Function.support d ∩ S)) (t := {θ | ¬(θ ∈ S → deriv (m.w k θ) (p k) <
        deriv (m.w j θ) (p j))}) (fun θ hθ himp ↦ hθ.2 ⟨Function.mem_support.mpr (by
          rw [hd_eq θ, Set.indicator_of_mem hθ.1]
          exact mul_ne_zero (mul_ne_zero (m.logitProb_pos_of_mem_activeSet hθ.1.1).ne'
            (m.logitProb_pos_of_mem_activeSet hθ.1.2).ne') (sub_pos.mpr (himp hθ.1)).ne'), hθ.1⟩)
      (ae_iff.mp hlt)
    exact lt_of_lt_of_le hS_pos ((measure_mono (Set.subset_sdiff_union S _)).trans
      ((measure_union_le _ _).trans_eq (by rw [hnull, zero_add])))
  have hint_pos := lt_of_lt_of_le hsetpos (setIntegral_le_integral hd_int hnonneg)
  rw [integral_sub (m.integrable_gammaIntegrand hm hl hp k j)
    (m.integrable_gammaIntegrand hm hl hp j k), ← m.gammaMat_eq_integral hm p k j,
    ← m.gammaMat_eq_integral hm p j k] at hint_pos; linarith

/-- Symmetry of `Γ(p)` when `(Dw_k)(θ, q)` is independent of product `k` and price `q` on
`(0, ς(θ))`. -/
theorem gammaMat_symm_of_deriv_const (hm : m.IsMixedLogitUtility) {α : Θ → ℝ}
    (hderiv : ∀ k : Fin J, ∀ᵐ θ ∂m.μ, ∀ q : ℝ, 0 < q → ENNReal.ofReal q < m.ς θ →
      deriv (m.w k θ) q = α θ)
    {p : Fin J → ℝ} (hp : p ∈ m.priceDomain) : (m.gammaMat p)ᵀ = m.gammaMat p := by
  ext j k; rw [Matrix.transpose_apply]; refine (m.gammaMat_eq_comm_of_deriv_eq_ae hm ?_).symm
  filter_upwards [hderiv j, hderiv k] with θ hj hk hmem
  rw [hj (p j) ((m.mem_priceDomain_iff.mp hp) j).1 ((m.mem_activeSet_iff).mp hmem.1),
    hk (p k) ((m.mem_priceDomain_iff.mp hp) k).1 ((m.mem_activeSet_iff).mp hmem.2)]
private lemma gammaMat_eq_comm_of_eq_deriv (hm : m.IsMixedLogitUtility) {g : Θ → ℝ → ℝ}
    (hderiv : ∀ i : Fin J, ∀ᵐ θ ∂m.μ, ∀ q : ℝ, 0 < q → ENNReal.ofReal q < m.ς θ →
      deriv (m.w i θ) q = g θ q)
    {p : Fin J → ℝ} (hp : p ∈ m.priceDomain) {j k : Fin J} (hjk : p j = p k) :
    m.gammaMat p j k = m.gammaMat p k j := by
  refine m.gammaMat_eq_comm_of_deriv_eq_ae hm ?_
  filter_upwards [hderiv j, hderiv k] with θ hj hk hmem
  rw [hj (p j) ((m.mem_priceDomain_iff.mp hp) j).1 ((m.mem_activeSet_iff).mp hmem.1),
    hk (p k) ((m.mem_priceDomain_iff.mp hp) k).1 ((m.mem_activeSet_iff).mp hmem.2), hjk]

/-- Asymmetry characterization of `Γ(p)` when `(Dw_k)(θ, ·)` is independent of `k` and strictly
decreasing in price on `(0, ς(θ))` (strictly concave utility): `γ_{j,k}(p) = γ_{k,j}(p)` iff
`p_j = p_k`. -/
theorem gammaMat_eq_comm_iff_of_strictAnti (hm : m.IsMixedLogitUtility)
    (hl : m.HasLeibnizRuleCondition) {g : Θ → ℝ → ℝ}
    (hderiv : ∀ i : Fin J, ∀ᵐ θ ∂m.μ, ∀ q : ℝ, 0 < q → ENNReal.ofReal q < m.ς θ →
      deriv (m.w i θ) q = g θ q)
    (hanti : ∀ᵐ θ ∂m.μ, StrictAntiOn (g θ) {q | 0 < q ∧ ENNReal.ofReal q < m.ς θ})
    {p : Fin J → ℝ} (hp : p ∈ m.priceDomain) (j k : Fin J) :
    m.gammaMat p j k = m.gammaMat p k j ↔ p j = p k := by
  have hlt_imp : ∀ {a b : Fin J}, p a < p b → m.gammaMat p a b < m.gammaMat p b a := fun hab ↦ by
    refine m.gammaMat_lt_of_deriv_lt_ae hm hl hp ?_
    filter_upwards [hderiv _, hderiv _, hanti] with θ ha hb hga hmem
    rw [hb _ ((m.mem_priceDomain_iff.mp hp) _).1 ((m.mem_activeSet_iff).mp hmem.2),
      ha _ ((m.mem_priceDomain_iff.mp hp) _).1 ((m.mem_activeSet_iff).mp hmem.1)]
    exact hga ⟨((m.mem_priceDomain_iff.mp hp) _).1, (m.mem_activeSet_iff).mp hmem.1⟩
      ⟨((m.mem_priceDomain_iff.mp hp) _).1, (m.mem_activeSet_iff).mp hmem.2⟩ hab
  refine ⟨fun heq ↦ ?_, m.gammaMat_eq_comm_of_eq_deriv hm hderiv hp⟩
  rcases lt_trichotomy (p j) (p k) with hlt | hsame | hgt
  · exact absurd heq (hlt_imp hlt).ne
  · exact hsame
  · exact absurd heq.symm (hlt_imp hgt).ne

/-- Asymmetry characterization of `Γ(p)` when `(Dw_k)(θ, ·)` is independent of `k` and strictly
increasing in price on `(0, ς(θ))`: `γ_{j,k}(p) = γ_{k,j}(p)` iff `p_j = p_k`. -/
theorem gammaMat_eq_comm_iff_of_strictMono (hm : m.IsMixedLogitUtility)
    (hl : m.HasLeibnizRuleCondition) {g : Θ → ℝ → ℝ}
    (hderiv : ∀ i : Fin J, ∀ᵐ θ ∂m.μ, ∀ q : ℝ, 0 < q → ENNReal.ofReal q < m.ς θ →
      deriv (m.w i θ) q = g θ q)
    (hmono : ∀ᵐ θ ∂m.μ, StrictMonoOn (g θ) {q | 0 < q ∧ ENNReal.ofReal q < m.ς θ})
    {p : Fin J → ℝ} (hp : p ∈ m.priceDomain) (j k : Fin J) :
    m.gammaMat p j k = m.gammaMat p k j ↔ p j = p k := by
  have hlt_imp : ∀ {a b : Fin J}, p a < p b → m.gammaMat p b a < m.gammaMat p a b := fun hab ↦ by
    refine m.gammaMat_lt_of_deriv_lt_ae hm hl hp ?_
    filter_upwards [hderiv _, hderiv _, hmono] with θ hb ha hgm hmem
    rw [ha _ ((m.mem_priceDomain_iff.mp hp) _).1 ((m.mem_activeSet_iff).mp hmem.2),
      hb _ ((m.mem_priceDomain_iff.mp hp) _).1 ((m.mem_activeSet_iff).mp hmem.1)]
    exact hgm ⟨((m.mem_priceDomain_iff.mp hp) _).1, (m.mem_activeSet_iff).mp hmem.2⟩
      ⟨((m.mem_priceDomain_iff.mp hp) _).1, (m.mem_activeSet_iff).mp hmem.1⟩ hab
  refine ⟨fun heq ↦ ?_, m.gammaMat_eq_comm_of_eq_deriv hm hderiv hp⟩
  rcases lt_trichotomy (p j) (p k) with hlt | hsame | hgt
  · exact absurd heq.symm (hlt_imp hlt).ne
  · exact hsame
  · exact absurd heq (hlt_imp hgt).ne
private lemma continuousOn_lambdaIntegrand_ae (hm : m.IsMixedLogitUtility)
    (hl : m.HasLeibnizRuleCondition) (k : Fin J) :
    ∀ᵐ θ ∂m.μ, ContinuousOn (fun p ↦ m.lambdaIntegrand k θ p) m.priceDomain := by
  filter_upwards [m.continuousOn_logitDerivFormula_ae hm hl k k,
    m.goodTheta_ae hm hl] with θ hcont ⟨_, _, hw, _⟩
  refine (hcont.div (continuousOn_const.sub
    (m.continuousOn_logitProb_of_good k fun i ↦ ⟨(hw i).1, (hw i).2.2.2⟩)) fun p _ ↦
    (sub_pos.mpr (m.logitProb_lt_one k θ p)).ne').congr fun p _ ↦ m.lambdaIntegrand_eq_div k θ p
lemma continuousOn_matrix_of_entries {m' n' : Type*} {A : (Fin J → ℝ) → Matrix m' n' ℝ}
    {s : Set (Fin J → ℝ)} (h : ∀ j k, ContinuousOn (fun p ↦ A p j k) s) : ContinuousOn A s :=
  continuousOn_pi.mpr fun j ↦ continuousOn_pi.mpr fun k ↦ h j k

/-- Continuity of `lambdaDiag` on `priceDomain`. -/
theorem continuousOn_lambdaDiag (hm : m.IsMixedLogitUtility) (hl : m.HasLeibnizRuleCondition) :
    ContinuousOn m.lambdaDiag m.priceDomain :=
  continuousOn_pi.mpr fun k ↦ (m.continuousOn_integral_of_psiDom hl k
    (fun _ hp ↦ m.aestronglyMeasurable_lambdaIntegrand hm hl hp k)
    (fun p _ ↦ Eventually.of_forall fun θ ↦ by
      simpa [Real.norm_eq_abs] using m.abs_lambdaIntegrand_le_psiDom k θ p)
    (m.continuousOn_lambdaIntegrand_ae hm hl k)).congr
    fun p _ ↦ m.lambdaDiag_eq_integral_lambdaIntegrand hm p k

/-- Continuity of `gammaMat` on `priceDomain`. -/
theorem continuousOn_gammaMat (hm : m.IsMixedLogitUtility) (hl : m.HasLeibnizRuleCondition) :
    ContinuousOn m.gammaMat m.priceDomain :=
  continuousOn_matrix_of_entries fun j k ↦ (m.continuousOn_integral_of_psiDom hl k
    (fun p hp ↦ (aestronglyMeasurable_logitProb hm j p).mul
      (m.aestronglyMeasurable_lambdaIntegrand hm hl hp k))
    (fun p _ ↦ Eventually.of_forall fun θ ↦ by
      change ‖m.logitProb j θ p * m.lambdaIntegrand k θ p‖ ≤ m.psiDom k θ (p k)
      rw [norm_mul, Real.norm_of_nonneg (m.logitProb_nonneg j θ p), Real.norm_eq_abs]
      exact (mul_le_mul (m.logitProb_le_one j θ p) (m.abs_lambdaIntegrand_le_psiDom k θ p)
        (abs_nonneg _) zero_le_one).trans_eq (one_mul _))
    (by filter_upwards [m.goodTheta_ae hm hl, m.continuousOn_lambdaIntegrand_ae hm hl k] with
          θ ⟨_, _, hw, _⟩ hlam
        exact (m.continuousOn_logitProb_of_good j fun i ↦ ⟨(hw i).1, (hw i).2.2.2⟩).mul hlam)).congr
    fun p _ ↦ m.gammaMat_eq_integral hm p j k

/-- Continuity of the intra-firm Jacobian `intraFirmJac` on `priceDomain`. -/
theorem continuousOn_intraFirmJac (hm : m.IsMixedLogitUtility)
    (hl : m.HasLeibnizRuleCondition) : ContinuousOn m.intraFirmJac m.priceDomain :=
  continuousOn_matrix_of_entries fun j k ↦ by
    by_cases hjk : m.firm j = m.firm k
    · exact (m.continuousOn_partialDeriv_choiceProb hm hl j k).congr
        fun p _ ↦ m.intraFirmJac_apply_of_eq hjk
    · exact continuousOn_const.congr fun p _ ↦ m.intraFirmJac_apply_of_ne hjk
end DerivativeDecomposition

end MixedLogitModel
end Papers.arxiv_1012_5836
