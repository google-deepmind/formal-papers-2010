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

public import PaperLib.LinearAlgebra.Matrix.DiagDominant
public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_1012_5836.ProfitsAndDerivatives

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Instances.Matrix

/-!
# Jacobian Nonsingularity, Diagonal Dominance, Inverse Positivity, and Markup Continuity

Formalization of the end of Section 2.5 of Morrow & Skerlos (`arXiv:1012.5836v1`, `framework.tex`):
strict negativity and nonsingularity of $\Lambda(\vec{p})$ (`LambdaNonsingular`), the
$\Lambda_f(I - \Omega_f)$ / $\Lambda(I - \tilde{\Omega})$ factorization, $L^\infty$ contraction,
strict diagonal dominance (`Matrix.IsStrictlyRowDiagDominant`), Levy–Desplanques nonsingularity,
and Neumann-series inverse positivity (`LamGamLemma`), strict diagonal dominance and
nonsingularity of $(D_f\vec{P}_f)^\top$ and $(\tilde{D}\vec{P})^\top$ (`DPNonSingular`), and
continuity of $\tilde{\Omega}$, $\eta$, and $\zeta$ on $(0, \varsigma_*)^J$.

## Main declarations
- `Papers.arxiv_1012_5836.MixedLogitModel.lambdaDiag_neg_of_mem_priceDomain`,
  `lambdaDiag_ne_zero_of_mem_priceDomain`, `det_lambdaMat_ne_zero_of_mem_priceDomain`,
  `isUnit_lambdaMat_of_mem_priceDomain`, `det_lambdaFirm_ne_zero_of_mem_priceDomain`,
  `isUnit_lambdaFirm_of_mem_priceDomain`: strict negativity and invertibility of $\Lambda$ and
  $\Lambda_f$ (`LambdaNonsingular`).
- `Papers.arxiv_1012_5836.MixedLogitModel.intraFirmJac_transpose_eq`,
  `choiceJacFirm_transpose_eq`, `omegaMat_nonneg`, `omegaFirm_nonneg`,
  `sum_omegaMat_row_lt_one`, `sum_omegaFirm_row_lt_one`, `norm_omegaMat_lt_one`,
  `norm_omegaFirm_lt_one`: matrix factorizations and $L^\infty$ contractions (`LamGamLemma`
  (i)-(ii)).
- `Papers.arxiv_1012_5836.MixedLogitModel.isStrictlyRowDiagDominant_one_sub_omegaMat`,
  `isStrictlyRowDiagDominant_one_sub_omegaFirm`, `strictDiagDom_one_sub_omegaMat`,
  `strictDiagDom_one_sub_omegaFirm`, `isUnit_one_sub_omegaMat`, `isUnit_one_sub_omegaFirm`,
  `le_inv_one_sub_omegaMat_mulVec`, `inv_one_sub_omegaMat_mulVec_pos`,
  `le_inv_one_sub_omegaFirm_mulVec`, `inv_one_sub_omegaFirm_mulVec_pos`:
  strict diagonal dominance, Levy–Desplanques invertibility, and inverse positivity of
  $I - \tilde{\Omega}$ and $I - \Omega_f$ (`LamGamLemma` (iii)-(iv)).
- `Papers.arxiv_1012_5836.MixedLogitModel.isStrictlyRowDiagDominant_intraFirmJac_transpose`,
  `isStrictlyRowDiagDominant_choiceJacFirm_transpose`, `strictDiagDom_intraFirmJac_transpose`,
  `strictDiagDom_choiceJacFirm_transpose`, `isUnit_intraFirmJac_transpose`,
  `det_intraFirmJac_transpose_ne_zero`, `isUnit_choiceJacFirm_transpose`,
  `det_choiceJacFirm_transpose_ne_zero`: strict diagonal dominance and Levy–Desplanques
  nonsingularity of $(\tilde{D}\vec{P})^\top$ and $(D_f\vec{P}_f)^\top$ (`DPNonSingular`).
- `Papers.arxiv_1012_5836.MixedLogitModel.continuousOn_omegaMat`,
  `continuousOn_etaMap`, `continuousOn_zetaMap`: continuity of $\tilde{\Omega}$, $\eta$, and $\zeta$
  on `priceDomain`.

## Source correspondence
- `framework.tex`, Section 2.5 (lines 615–719,
  `LambdaNonsingular`, `LamGamLemma`, `DPNonSingular`).
-/

@[expose] public section

namespace Papers.arxiv_1012_5836
namespace MixedLogitModel

open Filter MeasureTheory Set
open scoped ENNReal Topology Matrix

section NonsingularityAndContinuity

variable {Θ : Type*} [MeasurableSpace Θ] {J F : ℕ} (m : MixedLogitModel Θ J F)

private lemma setIntegral_pos_of_pos_ae {s : Set Θ} (hs_pos : 0 < m.μ s)
    {f : Θ → ℝ} (hint : Integrable f m.μ) (hnonneg : ∀ᵐ θ ∂m.μ, 0 ≤ f θ)
    (hpos : ∀ᵐ θ ∂m.μ, θ ∈ s → f θ ≠ 0) : 0 < ∫ θ, f θ ∂m.μ := by
  have hsetpos : 0 < ∫ θ in s, f θ ∂m.μ := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_restrict_of_ae hnonneg) hint.integrableOn]
    have hsub : s \ (Function.support f ∩ s) ⊆ {θ | ¬(θ ∈ s → f θ ≠ 0)} := fun θ hθ himp ↦
      hθ.2 ⟨Function.mem_support.mpr (himp hθ.1), hθ.1⟩
    have hnull : m.μ (s \ (Function.support f ∩ s)) = 0 := measure_mono_null hsub (ae_iff.mp hpos)
    have hle : m.μ s ≤ m.μ (Function.support f ∩ s) := by
      refine le_trans (measure_mono (Set.subset_sdiff_union s (Function.support f ∩ s))) ?_
      refine (measure_union_le _ _).trans ?_; rw [hnull, zero_add]
    exact lt_of_lt_of_le hs_pos hle
  exact lt_of_lt_of_le hsetpos (setIntegral_le_integral hint hnonneg)

/-- Under `IsMixedLogitUtility`, `HasLeibnizRuleCondition`, and `HasStrictlyNegUtilityDeriv`,
every diagonal entry `λ_j(p)` is strictly negative on `priceDomain` (`LambdaNonsingular`). -/
theorem lambdaDiag_neg_of_mem_priceDomain (hm : m.IsMixedLogitUtility)
    (hl : m.HasLeibnizRuleCondition) (hsneg : m.HasStrictlyNegUtilityDeriv)
    {p : Fin J → ℝ} (hp : p ∈ m.priceDomain) (j : Fin J) : m.lambdaDiag p j < 0 := by
  have hpos : 0 < ∫ θ, (-m.lambdaIntegrand j θ p) ∂m.μ := by
    refine m.setIntegral_pos_of_pos_ae (m.activeSet_pos_measure_of_mem_priceDomain hp j)
      (m.integrable_lambdaIntegrand hm hl hp j).neg ?_ ?_
    · filter_upwards [hsneg j] with θ hθ
      by_cases hact : θ ∈ m.activeSet (p j)
      · rw [m.lambdaIntegrand_of_mem hact, neg_mul_eq_neg_mul]
        exact mul_nonneg (neg_nonneg.mpr (hθ (p j) ((m.mem_priceDomain_iff.mp hp) j).1
          ((m.mem_activeSet_iff).mp hact)).le) (m.logitProb_nonneg j θ p)
      · rw [m.lambdaIntegrand_of_notMem hact, neg_zero]
    · filter_upwards [hsneg j] with θ hθ hact
      rw [m.lambdaIntegrand_of_mem hact, neg_ne_zero]
      exact mul_ne_zero (hθ (p j) ((m.mem_priceDomain_iff.mp hp) j).1
        ((m.mem_activeSet_iff).mp hact)).ne (m.logitProb_pos_of_mem_activeSet hact).ne'
  rw [integral_neg, ← m.lambdaDiag_eq_integral_lambdaIntegrand hm p j] at hpos; linarith

/-- Nonvanishing of `lambdaDiag` on `priceDomain`. -/
theorem lambdaDiag_ne_zero_of_mem_priceDomain (hm : m.IsMixedLogitUtility)
    (hl : m.HasLeibnizRuleCondition) (hsneg : m.HasStrictlyNegUtilityDeriv)
    {p : Fin J → ℝ} (hp : p ∈ m.priceDomain) (j : Fin J) : m.lambdaDiag p j ≠ 0 :=
  (m.lambdaDiag_neg_of_mem_priceDomain hm hl hsneg hp j).ne

/-- Nonvanishing determinant of `Λ(p)` on `priceDomain`. -/
theorem det_lambdaMat_ne_zero_of_mem_priceDomain (hm : m.IsMixedLogitUtility)
    (hl : m.HasLeibnizRuleCondition) (hsneg : m.HasStrictlyNegUtilityDeriv)
    {p : Fin J → ℝ} (hp : p ∈ m.priceDomain) : (m.lambdaMat p).det ≠ 0 := by
  rw [lambdaMat_def, Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.mpr
    fun j _ ↦ m.lambdaDiag_ne_zero_of_mem_priceDomain hm hl hsneg hp j

/-- `Λ(p)` is a unit in `Matrix (Fin J) (Fin J) ℝ` on `priceDomain`. -/
theorem isUnit_lambdaMat_of_mem_priceDomain (hm : m.IsMixedLogitUtility)
    (hl : m.HasLeibnizRuleCondition) (hsneg : m.HasStrictlyNegUtilityDeriv)
    {p : Fin J → ℝ} (hp : p ∈ m.priceDomain) : IsUnit (m.lambdaMat p) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr (m.det_lambdaMat_ne_zero_of_mem_priceDomain hm hl hsneg hp))

/-- Nonvanishing determinant of `Λ_f(p)` on `priceDomain`. -/
theorem det_lambdaFirm_ne_zero_of_mem_priceDomain (hm : m.IsMixedLogitUtility)
    (hl : m.HasLeibnizRuleCondition) (hsneg : m.HasStrictlyNegUtilityDeriv)
    (f : Fin F) {p : Fin J → ℝ} (hp : p ∈ m.priceDomain) : (m.lambdaFirm f p).det ≠ 0 := by
  rw [m.lambdaFirm_eq_diagonal, Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.mpr fun j _ ↦
    m.lambdaDiag_ne_zero_of_mem_priceDomain hm hl hsneg hp j.1

/-- `Λ_f(p)` is a unit on `priceDomain`. -/
theorem isUnit_lambdaFirm_of_mem_priceDomain (hm : m.IsMixedLogitUtility)
    (hl : m.HasLeibnizRuleCondition) (hsneg : m.HasStrictlyNegUtilityDeriv)
    (f : Fin F) {p : Fin J → ℝ} (hp : p ∈ m.priceDomain) : IsUnit (m.lambdaFirm f p) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr (m.det_lambdaFirm_ne_zero_of_mem_priceDomain hm hl hsneg f hp))

/-- Factorization `(\tilde{D}P)(p)ᵀ = Λ(p) * (I - \tilde{Ω}(p))` on `priceDomain`. -/
theorem intraFirmJac_transpose_eq (hm : m.IsMixedLogitUtility)
    (hl : m.HasLeibnizRuleCondition) (hsneg : m.HasStrictlyNegUtilityDeriv)
    {p : Fin J → ℝ} (hp : p ∈ m.priceDomain) :
    (m.intraFirmJac p)ᵀ = m.lambdaMat p * (1 - m.omegaMat p) := by
  have hunit := isUnit_iff_ne_zero.mpr (m.det_lambdaMat_ne_zero_of_mem_priceDomain hm hl hsneg hp)
  rw [mul_sub, mul_one, omegaMat_def, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hunit,
    Matrix.one_mul, m.intraFirmJac_eq_lambdaMat_sub_intraFirmGamma hm hl hp,
    Matrix.transpose_sub, m.lambdaMat_transpose]

/-- Factorization `(D_f P_f)(p)ᵀ = Λ_f(p) * (I - Ω_f(p))` on `priceDomain`. -/
theorem choiceJacFirm_transpose_eq (hm : m.IsMixedLogitUtility)
    (hl : m.HasLeibnizRuleCondition) (hsneg : m.HasStrictlyNegUtilityDeriv)
    (f : Fin F) {p : Fin J → ℝ} (hp : p ∈ m.priceDomain) :
    (m.choiceJacFirm f p)ᵀ = m.lambdaFirm f p * (1 - m.omegaFirm f p) := by
  have hlam := m.lambdaDiag_ne_zero_of_mem_priceDomain hm hl hsneg hp
  rw [m.choiceJacFirm_eq_firmBlock_intraFirmJac, ← firmBlock_transpose,
    m.intraFirmJac_transpose_eq hm hl hsneg hp,
    m.firmBlock_mul_of_intraFirm f (fun j k hjk ↦ by
      have hne : j ≠ k := fun h ↦ hjk (h ▸ rfl); simp [lambdaMat_apply, hne]),
    ← lambdaFirm_def, firmBlock_sub, firmBlock_one, ← m.omegaFirm_eq_firmBlock_omegaMat f hlam]

/-- Nonnegativity of entries of `\tilde{Ω}(p)` on `priceDomain`. -/
theorem omegaMat_nonneg (hm : m.IsMixedLogitUtility) (hl : m.HasLeibnizRuleCondition)
    (hsneg : m.HasStrictlyNegUtilityDeriv) {p : Fin J → ℝ} (hp : p ∈ m.priceDomain)
    (k j : Fin J) : 0 ≤ m.omegaMat p k j := by
  rw [m.omegaMat_apply_of_inv (m.lambdaDiag_ne_zero_of_mem_priceDomain hm hl hsneg hp) k j]
  split_ifs with hjk
  · have hgam_nonpos : m.gammaMat p j k ≤ 0 := by
      rw [m.gammaMat_eq_integral hm p j k]
      refine integral_nonpos_of_ae ?_
      filter_upwards [hsneg k] with θ hθ
      by_cases hk : θ ∈ m.activeSet (p k)
      · rw [m.lambdaIntegrand_of_mem hk]
        exact mul_nonpos_of_nonneg_of_nonpos (m.logitProb_nonneg j θ p)
          (mul_nonpos_of_nonpos_of_nonneg (hθ (p k) ((m.mem_priceDomain_iff.mp hp) k).1
            ((m.mem_activeSet_iff).mp hk)).le (m.logitProb_nonneg k θ p))
      · rw [m.lambdaIntegrand_of_notMem hk, mul_zero]; exact le_rfl
    exact mul_nonneg_of_nonpos_of_nonpos
      (inv_nonpos.mpr (m.lambdaDiag_neg_of_mem_priceDomain hm hl hsneg hp k).le) hgam_nonpos
  · exact le_rfl

/-- Nonnegativity of entries of `Ω_f(p)` on `priceDomain`. -/
theorem omegaFirm_nonneg (hm : m.IsMixedLogitUtility) (hl : m.HasLeibnizRuleCondition)
    (hsneg : m.HasStrictlyNegUtilityDeriv) (f : Fin F) {p : Fin J → ℝ} (hp : p ∈ m.priceDomain)
    (k j : {i : Fin J // m.firm i = f}) : 0 ≤ m.omegaFirm f p k j := by
  rw [m.omegaFirm_eq_firmBlock_omegaMat f (m.lambdaDiag_ne_zero_of_mem_priceDomain hm hl hsneg hp),
    firmBlock_apply]
  exact m.omegaMat_nonneg hm hl hsneg hp k.1 j.1

/-- Strict row-sum bound `∑_j \tilde{Ω}_{k,j}(p) < 1` on `priceDomain`. -/
theorem sum_omegaMat_row_lt_one (hm : m.IsMixedLogitUtility) (hl : m.HasLeibnizRuleCondition)
    (hsneg : m.HasStrictlyNegUtilityDeriv) {p : Fin J → ℝ} (hp : p ∈ m.priceDomain) (k : Fin J) :
    ∑ j : Fin J, m.omegaMat p k j < 1 := by
  have hlam := m.lambdaDiag_ne_zero_of_mem_priceDomain hm hl hsneg hp
  have hlam_neg := m.lambdaDiag_neg_of_mem_priceDomain hm hl hsneg hp k
  have hsum_eq : ∑ j : Fin J, m.omegaMat p k j =
      (m.lambdaDiag p k)⁻¹ * ∫ θ, (∑ j : Fin J,
        if m.firm j = m.firm k then m.logitProb j θ p else 0) *
          m.lambdaIntegrand k θ p ∂m.μ := by
    have h_entry : ∀ j : Fin J, m.omegaMat p k j = (m.lambdaDiag p k)⁻¹ *
        ∫ θ, (if m.firm j = m.firm k then m.logitProb j θ p else 0) *
          m.lambdaIntegrand k θ p ∂m.μ := fun j ↦ by
      rw [m.omegaMat_apply_of_inv hlam k j]
      by_cases hjk : m.firm j = m.firm k
      · simp only [hjk, ↓reduceIte, m.gammaMat_eq_integral hm p j k]
      · simp [hjk]
    simp_rw [h_entry, ← Finset.mul_sum]; congr 1
    rw [← MeasureTheory.integral_finsetSum _ fun j _ ↦ by
      by_cases hjk : m.firm j = m.firm k
      · simpa [hjk] using m.integrable_gammaIntegrand hm hl hp j k
      · simp [hjk]]
    congr 1; ext θ; rw [Finset.sum_mul]
  have hsum_lt_one : ∀ θ : Θ,
      (∑ j : Fin J, if m.firm j = m.firm k then m.logitProb j θ p else 0) < 1 := fun θ ↦
    (Finset.sum_le_sum fun j _ ↦ by
      split_ifs <;> [exact le_rfl; exact m.logitProb_nonneg j θ p]).trans_lt
      (m.sum_logitProb_lt_one θ p)
  have h1_int : Integrable (fun θ ↦ -m.lambdaIntegrand k θ p) m.μ :=
    (m.integrable_lambdaIntegrand hm hl hp k).neg
  have h2_int : Integrable (fun θ ↦ (∑ j : Fin J,
      if m.firm j = m.firm k then m.logitProb j θ p else 0) * (-m.lambdaIntegrand k θ p)) m.μ := by
    simp_rw [Finset.sum_mul]
    refine integrable_finsetSum _ fun j _ ↦ ?_
    by_cases hjk : m.firm j = m.firm k
    · simpa [hjk, mul_neg] using (m.integrable_gammaIntegrand hm hl hp j k).neg
    · simp [hjk]
  have hdiff_pos : 0 < ∫ θ, (-m.lambdaIntegrand k θ p) - (∑ j : Fin J,
      if m.firm j = m.firm k then m.logitProb j θ p else 0) * (-m.lambdaIntegrand k θ p) ∂m.μ := by
    refine m.setIntegral_pos_of_pos_ae (m.activeSet_pos_measure_of_mem_priceDomain hp k)
      (h1_int.sub h2_int) ?_ ?_
    · filter_upwards [hsneg k] with θ hθ
      rw [← one_sub_mul]
      refine mul_nonneg (sub_nonneg.mpr (hsum_lt_one θ).le) ?_
      by_cases hk : θ ∈ m.activeSet (p k)
      · rw [m.lambdaIntegrand_of_mem hk, neg_mul_eq_neg_mul]
        exact mul_nonneg (neg_nonneg.mpr (hθ (p k) ((m.mem_priceDomain_iff.mp hp) k).1
          ((m.mem_activeSet_iff).mp hk)).le) (m.logitProb_nonneg k θ p)
      · rw [m.lambdaIntegrand_of_notMem hk, neg_zero]
    · filter_upwards [hsneg k] with θ hθ hk
      rw [← one_sub_mul, m.lambdaIntegrand_of_mem hk]
      exact mul_ne_zero (sub_pos.mpr (hsum_lt_one θ)).ne' (neg_ne_zero.mpr (mul_ne_zero
        (hθ (p k) ((m.mem_priceDomain_iff.mp hp) k).1 ((m.mem_activeSet_iff).mp hk)).ne
        (m.logitProb_pos_of_mem_activeSet hk).ne'))
  rw [integral_sub h1_int h2_int, integral_neg, ← m.lambdaDiag_eq_integral_lambdaIntegrand hm p k]
    at hdiff_pos
  simp_rw [mul_neg, integral_neg, sub_neg_eq_add] at hdiff_pos
  have hlt_neg : -(∫ θ, (∑ j : Fin J, if m.firm j = m.firm k then m.logitProb j θ p else 0) *
      m.lambdaIntegrand k θ p ∂m.μ) < -(m.lambdaDiag p k) := by linarith
  calc ∑ j : Fin J, m.omegaMat p k j
      = (-m.lambdaDiag p k)⁻¹ * (-(∫ θ, (∑ j : Fin J,
          if m.firm j = m.firm k then m.logitProb j θ p else 0) *
            m.lambdaIntegrand k θ p ∂m.μ)) := by rw [hsum_eq, inv_neg, neg_mul_neg]
    _ < (-m.lambdaDiag p k)⁻¹ * (-m.lambdaDiag p k) :=
        mul_lt_mul_of_pos_left hlt_neg (inv_pos.mpr (neg_pos.mpr hlam_neg))
    _ = 1 := inv_mul_cancel₀ (neg_ne_zero.mpr hlam_neg.ne)

/-- Strict row-sum bound `∑_j (Ω_f)_{k,j}(p) < 1` on `priceDomain`. -/
theorem sum_omegaFirm_row_lt_one (hm : m.IsMixedLogitUtility) (hl : m.HasLeibnizRuleCondition)
    (hsneg : m.HasStrictlyNegUtilityDeriv) (f : Fin F) {p : Fin J → ℝ} (hp : p ∈ m.priceDomain)
    (k : {i : Fin J // m.firm i = f}) :
    ∑ j : {i : Fin J // m.firm i = f}, m.omegaFirm f p k j < 1 := by
  have hlam := m.lambdaDiag_ne_zero_of_mem_priceDomain hm hl hsneg hp
  have heq : ∑ j : {i : Fin J // m.firm i = f}, m.omegaFirm f p k j =
      ∑ j : Fin J, m.omegaMat p k.1 j := by
    have hzero : ∀ i : Fin J, i ∉ Finset.univ.filter (fun i ↦ m.firm i = f) →
        m.omegaMat p k.1 i = 0 := fun i hi ↦
      m.omegaMat_apply_of_ne hlam fun h ↦
        (Finset.mem_filter.not.mp hi) ⟨Finset.mem_univ _, h.trans k.2⟩
    rw [← Finset.sum_filter_of_ne (p := fun i ↦ m.firm i = f) fun i _ hne ↦
      by_contra fun hc ↦ hne (hzero i (by simpa using hc)),
      Finset.sum_subtype (Finset.univ.filter fun i ↦ m.firm i = f)
        (p := fun i ↦ m.firm i = f) (fun _ ↦ by simp)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [m.omegaFirm_eq_firmBlock_omegaMat f hlam, firmBlock_apply]
  exact heq ▸ m.sum_omegaMat_row_lt_one hm hl hsneg hp k.1

end NonsingularityAndContinuity

section MatrixNorms

open scoped Matrix.Norms.Operator

variable {Θ : Type*} [MeasurableSpace Θ] {J F : ℕ} (m : MixedLogitModel Θ J F)

private lemma norm_lt_one_of_nonneg_row_sum {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hnonneg : ∀ i j, 0 ≤ A i j) (hrow : ∀ i, ∑ j, A i j < 1) :
    ‖A‖ < 1 := by
  rw [Matrix.linfty_opNorm_def, NNReal.coe_lt_one]
  refine (Finset.sup_lt_iff (by positivity : (⊥ : NNReal) < 1)).mpr fun i _ ↦ ?_
  refine NNReal.coe_lt_coe.mp ?_
  have hsum : ((∑ j : n, ‖A i j‖₊ : NNReal) : ℝ) = ∑ j : n, A i j := by
    simp [NNReal.coe_sum, coe_nnNorm, abs_of_nonneg (hnonneg i _)]
  rw [hsum, NNReal.coe_one]; exact hrow i

/-- Operator `L^∞` norm contraction `‖\tilde{Ω}(p)‖ < 1` on `priceDomain`. -/
theorem norm_omegaMat_lt_one (hm : m.IsMixedLogitUtility) (hl : m.HasLeibnizRuleCondition)
    (hsneg : m.HasStrictlyNegUtilityDeriv) {p : Fin J → ℝ} (hp : p ∈ m.priceDomain) :
    ‖m.omegaMat p‖ < 1 :=
  norm_lt_one_of_nonneg_row_sum (m.omegaMat_nonneg hm hl hsneg hp)
    (m.sum_omegaMat_row_lt_one hm hl hsneg hp)

/-- Operator `L^∞` norm contraction `‖Ω_f(p)‖ < 1` on `priceDomain`. -/
theorem norm_omegaFirm_lt_one (hm : m.IsMixedLogitUtility) (hl : m.HasLeibnizRuleCondition)
    (hsneg : m.HasStrictlyNegUtilityDeriv) (f : Fin F) {p : Fin J → ℝ} (hp : p ∈ m.priceDomain) :
    ‖m.omegaFirm f p‖ < 1 :=
  norm_lt_one_of_nonneg_row_sum (m.omegaFirm_nonneg hm hl hsneg f hp)
    (m.sum_omegaFirm_row_lt_one hm hl hsneg f hp)

private lemma inv_one_sub_mulVec_pos_of_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hnonneg : ∀ i j, 0 ≤ A i j) (hrow : ∀ i, ∑ j, A i j < 1)
    {v : n → ℝ} (hv : ∀ i, 0 < v i) :
    ∀ i, v i ≤ ((1 - A)⁻¹ *ᵥ v) i := by
  have hnorm : ‖A‖ < 1 := norm_lt_one_of_nonneg_row_sum hnonneg hrow
  have hpow_nonneg : ∀ k : ℕ, ∀ r s : n, 0 ≤ (A ^ k) r s := fun k ↦ by
    induction k with
    | zero => intro r s; by_cases hrs : r = s <;> simp [hrs]
    | succ k hk =>
      intro r s; rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun t _ ↦ mul_nonneg (hk r t) (hnonneg t s)
  have hinv_eq : (1 - A)⁻¹ = ∑' k : ℕ, A ^ k := by
    rw [Matrix.nonsing_inv_eq_ringInverse]; exact (geom_series_eq_inverse A hnorm).symm
  have hsum : Summable (fun k : ℕ ↦ A ^ k) := summable_geometric_of_norm_lt_one hnorm
  intro i
  let Lm : Matrix n n ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun B ↦ (B *ᵥ v) i
      map_add' := fun B₁ B₂ ↦ by simp [Matrix.add_mulVec]
      map_smul' := fun c B ↦ by simp [Matrix.smul_mulVec] }
  let L : Matrix n n ℝ →L[ℝ] ℝ := ⟨Lm, Lm.continuous_of_finiteDimensional⟩
  have hL_tsum : ((1 - A)⁻¹ *ᵥ v) i = ∑' k : ℕ, ((A ^ k) *ᵥ v) i := by
    change L (1 - A)⁻¹ = ∑' k : ℕ, L (A ^ k); rw [hinv_eq, L.map_tsum hsum]
  have hsum_L : Summable (fun k : ℕ ↦ ((A ^ k) *ᵥ v) i) := L.summable hsum
  have hterm_nonneg : ∀ k : ℕ, 0 ≤ ((A ^ k) *ᵥ v) i := fun k ↦
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hpow_nonneg k i j) (hv j).le
  rw [hL_tsum, hsum_L.tsum_eq_zero_add, pow_zero, Matrix.one_mulVec]
  exact le_add_of_nonneg_right (tsum_nonneg fun k ↦ hterm_nonneg (k + 1))

end MatrixNorms

section DiagDomNonsingularityAndPositivity

variable {Θ : Type*} [MeasurableSpace Θ] {J F : ℕ} (m : MixedLogitModel Θ J F)

private lemma isStrictlyRowDiagDominant_one_sub_of_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hnonneg : ∀ i j, 0 ≤ A i j) (hrow : ∀ i, ∑ j, A i j < 1) :
    (1 - A).IsStrictlyRowDiagDominant := by
  rw [Matrix.isStrictlyRowDiagDominant_iff]
  intro k
  rw [Matrix.offDiagRowSum_def]
  simp only [Real.norm_eq_abs]
  have hkk_pos : 0 < 1 - A k k := by
    have hle := Finset.single_le_sum (fun j _ ↦ hnonneg k j) (Finset.mem_univ k)
    linarith [hrow k]
  have hsum_off : ∑ j ∈ Finset.univ.erase k, |(1 - A) k j| = (∑ j, A k j) - A k k := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ k)]
    have hcongr : ∑ j ∈ Finset.univ.erase k, |(1 - A) k j| =
        ∑ j ∈ Finset.univ.erase k, A k j := Finset.sum_congr rfl fun j hj ↦ by
      simp [Matrix.one_apply_ne (Finset.ne_of_mem_erase hj).symm, abs_of_nonneg (hnonneg k j)]
    rw [hcongr]; ring
  rw [hsum_off, Matrix.sub_apply, Matrix.one_apply_eq, abs_of_pos hkk_pos]; linarith [hrow k]

private lemma strictDiagDom_of_isStrictlyRowDiagDominant {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsStrictlyRowDiagDominant) (k : n) :
    ∑ j ∈ Finset.univ.erase k, |A k j| < |A k k| := by
  have hk := Matrix.isStrictlyRowDiagDominant_iff.mp hA k
  simpa only [Matrix.offDiagRowSum_def, Real.norm_eq_abs] using hk

/-- Strict row diagonal dominance of `I - \tilde{Ω}(p)` on `priceDomain`. -/
theorem isStrictlyRowDiagDominant_one_sub_omegaMat (hm : m.IsMixedLogitUtility)
    (hl : m.HasLeibnizRuleCondition) (hsneg : m.HasStrictlyNegUtilityDeriv)
    {p : Fin J → ℝ} (hp : p ∈ m.priceDomain) :
    (1 - m.omegaMat p).IsStrictlyRowDiagDominant :=
  isStrictlyRowDiagDominant_one_sub_of_nonneg (m.omegaMat_nonneg hm hl hsneg hp)
    (m.sum_omegaMat_row_lt_one hm hl hsneg hp)

/-- Strict row diagonal dominance of `I - Ω_f(p)` on `priceDomain`. -/
theorem isStrictlyRowDiagDominant_one_sub_omegaFirm (hm : m.IsMixedLogitUtility)
    (hl : m.HasLeibnizRuleCondition) (hsneg : m.HasStrictlyNegUtilityDeriv)
    (f : Fin F) {p : Fin J → ℝ} (hp : p ∈ m.priceDomain) :
    (1 - m.omegaFirm f p).IsStrictlyRowDiagDominant :=
  isStrictlyRowDiagDominant_one_sub_of_nonneg (m.omegaFirm_nonneg hm hl hsneg f hp)
    (m.sum_omegaFirm_row_lt_one hm hl hsneg f hp)

/-- Coordinatewise strict row diagonal dominance of `I - \tilde{Ω}(p)` on `priceDomain`. -/
theorem strictDiagDom_one_sub_omegaMat (hm : m.IsMixedLogitUtility)
    (hl : m.HasLeibnizRuleCondition) (hsneg : m.HasStrictlyNegUtilityDeriv)
    {p : Fin J → ℝ} (hp : p ∈ m.priceDomain) (k : Fin J) :
    ∑ j ∈ Finset.univ.erase k, |(1 - m.omegaMat p) k j| < |(1 - m.omegaMat p) k k| :=
  strictDiagDom_of_isStrictlyRowDiagDominant
    (m.isStrictlyRowDiagDominant_one_sub_omegaMat hm hl hsneg hp) k

/-- Coordinatewise strict row diagonal dominance of `I - Ω_f(p)` on `priceDomain`. -/
theorem strictDiagDom_one_sub_omegaFirm (hm : m.IsMixedLogitUtility)
    (hl : m.HasLeibnizRuleCondition) (hsneg : m.HasStrictlyNegUtilityDeriv)
    (f : Fin F) {p : Fin J → ℝ} (hp : p ∈ m.priceDomain) (k : {i : Fin J // m.firm i = f}) :
    ∑ j ∈ Finset.univ.erase k, |(1 - m.omegaFirm f p) k j| < |(1 - m.omegaFirm f p) k k| :=
  strictDiagDom_of_isStrictlyRowDiagDominant
    (m.isStrictlyRowDiagDominant_one_sub_omegaFirm hm hl hsneg f hp) k

/-- Strict row diagonal dominance of `(\tilde{D}P)(p)ᵀ` on `priceDomain`. -/
theorem isStrictlyRowDiagDominant_intraFirmJac_transpose (hm : m.IsMixedLogitUtility)
    (hl : m.HasLeibnizRuleCondition) (hsneg : m.HasStrictlyNegUtilityDeriv)
    {p : Fin J → ℝ} (hp : p ∈ m.priceDomain) :
    (m.intraFirmJac p)ᵀ.IsStrictlyRowDiagDominant := by
  rw [m.intraFirmJac_transpose_eq hm hl hsneg hp, lambdaMat_def]
  exact (m.isStrictlyRowDiagDominant_one_sub_omegaMat hm hl hsneg hp).diagonal_mul
    (m.lambdaDiag_ne_zero_of_mem_priceDomain hm hl hsneg hp)

/-- Strict row diagonal dominance of `(D_f P_f)(p)ᵀ` on `priceDomain`. -/
theorem isStrictlyRowDiagDominant_choiceJacFirm_transpose (hm : m.IsMixedLogitUtility)
    (hl : m.HasLeibnizRuleCondition) (hsneg : m.HasStrictlyNegUtilityDeriv)
    (f : Fin F) {p : Fin J → ℝ} (hp : p ∈ m.priceDomain) :
    (m.choiceJacFirm f p)ᵀ.IsStrictlyRowDiagDominant := by
  rw [m.choiceJacFirm_transpose_eq hm hl hsneg f hp, m.lambdaFirm_eq_diagonal]
  exact (m.isStrictlyRowDiagDominant_one_sub_omegaFirm hm hl hsneg f hp).diagonal_mul
    fun i ↦ by
      rw [firmVec_apply]
      exact m.lambdaDiag_ne_zero_of_mem_priceDomain hm hl hsneg hp i.1

/-- Coordinatewise strict row diagonal dominance of `(\tilde{D}P)(p)ᵀ` on `priceDomain`. -/
theorem strictDiagDom_intraFirmJac_transpose (hm : m.IsMixedLogitUtility)
    (hl : m.HasLeibnizRuleCondition) (hsneg : m.HasStrictlyNegUtilityDeriv)
    {p : Fin J → ℝ} (hp : p ∈ m.priceDomain) (k : Fin J) :
    ∑ j ∈ Finset.univ.erase k, |(m.intraFirmJac p)ᵀ k j| < |(m.intraFirmJac p)ᵀ k k| :=
  strictDiagDom_of_isStrictlyRowDiagDominant
    (m.isStrictlyRowDiagDominant_intraFirmJac_transpose hm hl hsneg hp) k

/-- Coordinatewise strict row diagonal dominance of `(D_f P_f)(p)ᵀ` on `priceDomain`. -/
theorem strictDiagDom_choiceJacFirm_transpose (hm : m.IsMixedLogitUtility)
    (hl : m.HasLeibnizRuleCondition) (hsneg : m.HasStrictlyNegUtilityDeriv)
    (f : Fin F) {p : Fin J → ℝ} (hp : p ∈ m.priceDomain) (k : {i : Fin J // m.firm i = f}) :
    ∑ j ∈ Finset.univ.erase k, |(m.choiceJacFirm f p)ᵀ k j| < |(m.choiceJacFirm f p)ᵀ k k| :=
  strictDiagDom_of_isStrictlyRowDiagDominant
    (m.isStrictlyRowDiagDominant_choiceJacFirm_transpose hm hl hsneg f hp) k

/-- Nonsingularity (`IsUnit`) of `I - \tilde{Ω}(p)` on `priceDomain`. -/
theorem isUnit_one_sub_omegaMat (hm : m.IsMixedLogitUtility)
    (hl : m.HasLeibnizRuleCondition) (hsneg : m.HasStrictlyNegUtilityDeriv)
    {p : Fin J → ℝ} (hp : p ∈ m.priceDomain) : IsUnit (1 - m.omegaMat p) :=
  (m.isStrictlyRowDiagDominant_one_sub_omegaMat hm hl hsneg hp).isUnit

/-- Nonvanishing determinant of `I - \tilde{Ω}(p)` on `priceDomain`. -/
theorem det_one_sub_omegaMat_ne_zero (hm : m.IsMixedLogitUtility)
    (hl : m.HasLeibnizRuleCondition) (hsneg : m.HasStrictlyNegUtilityDeriv)
    {p : Fin J → ℝ} (hp : p ∈ m.priceDomain) : (1 - m.omegaMat p).det ≠ 0 :=
  (m.isStrictlyRowDiagDominant_one_sub_omegaMat hm hl hsneg hp).det_ne_zero

/-- Nonsingularity (`IsUnit`) of `I - Ω_f(p)` on `priceDomain`. -/
theorem isUnit_one_sub_omegaFirm (hm : m.IsMixedLogitUtility)
    (hl : m.HasLeibnizRuleCondition) (hsneg : m.HasStrictlyNegUtilityDeriv)
    (f : Fin F) {p : Fin J → ℝ} (hp : p ∈ m.priceDomain) : IsUnit (1 - m.omegaFirm f p) :=
  (m.isStrictlyRowDiagDominant_one_sub_omegaFirm hm hl hsneg f hp).isUnit

/-- Nonvanishing determinant of `I - Ω_f(p)` on `priceDomain`. -/
theorem det_one_sub_omegaFirm_ne_zero (hm : m.IsMixedLogitUtility)
    (hl : m.HasLeibnizRuleCondition) (hsneg : m.HasStrictlyNegUtilityDeriv)
    (f : Fin F) {p : Fin J → ℝ} (hp : p ∈ m.priceDomain) : (1 - m.omegaFirm f p).det ≠ 0 :=
  (m.isStrictlyRowDiagDominant_one_sub_omegaFirm hm hl hsneg f hp).det_ne_zero

/-- Nonsingularity (`IsUnit`) of `(\tilde{D}P)(p)ᵀ` on `priceDomain`. -/
theorem isUnit_intraFirmJac_transpose (hm : m.IsMixedLogitUtility)
    (hl : m.HasLeibnizRuleCondition) (hsneg : m.HasStrictlyNegUtilityDeriv)
    {p : Fin J → ℝ} (hp : p ∈ m.priceDomain) : IsUnit (m.intraFirmJac p)ᵀ :=
  (m.isStrictlyRowDiagDominant_intraFirmJac_transpose hm hl hsneg hp).isUnit

/-- Nonvanishing determinant of `(\tilde{D}P)(p)ᵀ` on `priceDomain`. -/
theorem det_intraFirmJac_transpose_ne_zero (hm : m.IsMixedLogitUtility)
    (hl : m.HasLeibnizRuleCondition) (hsneg : m.HasStrictlyNegUtilityDeriv)
    {p : Fin J → ℝ} (hp : p ∈ m.priceDomain) : ((m.intraFirmJac p)ᵀ).det ≠ 0 :=
  (m.isStrictlyRowDiagDominant_intraFirmJac_transpose hm hl hsneg hp).det_ne_zero

/-- Nonsingularity (`IsUnit`) of `(D_f P_f)(p)ᵀ` on `priceDomain`. -/
theorem isUnit_choiceJacFirm_transpose (hm : m.IsMixedLogitUtility)
    (hl : m.HasLeibnizRuleCondition) (hsneg : m.HasStrictlyNegUtilityDeriv)
    (f : Fin F) {p : Fin J → ℝ} (hp : p ∈ m.priceDomain) : IsUnit (m.choiceJacFirm f p)ᵀ :=
  (m.isStrictlyRowDiagDominant_choiceJacFirm_transpose hm hl hsneg f hp).isUnit

/-- Nonvanishing determinant of `(D_f P_f)(p)ᵀ` on `priceDomain`. -/
theorem det_choiceJacFirm_transpose_ne_zero (hm : m.IsMixedLogitUtility)
    (hl : m.HasLeibnizRuleCondition) (hsneg : m.HasStrictlyNegUtilityDeriv)
    (f : Fin F) {p : Fin J → ℝ} (hp : p ∈ m.priceDomain) : ((m.choiceJacFirm f p)ᵀ).det ≠ 0 :=
  (m.isStrictlyRowDiagDominant_choiceJacFirm_transpose hm hl hsneg f hp).det_ne_zero

/-- Componentwise lower bound `v ≤ (I - \tilde{Ω}(p))⁻¹ v` for positive `v`. -/
theorem le_inv_one_sub_omegaMat_mulVec (hm : m.IsMixedLogitUtility)
    (hl : m.HasLeibnizRuleCondition) (hsneg : m.HasStrictlyNegUtilityDeriv)
    {p : Fin J → ℝ} (hp : p ∈ m.priceDomain) {v : Fin J → ℝ} (hv : ∀ i, 0 < v i) (i : Fin J) :
    v i ≤ ((1 - m.omegaMat p)⁻¹ *ᵥ v) i :=
  inv_one_sub_mulVec_pos_of_nonneg (m.omegaMat_nonneg hm hl hsneg hp)
    (m.sum_omegaMat_row_lt_one hm hl hsneg hp) hv i

/-- Inverse positivity of `(I - \tilde{Ω}(p))⁻¹` on positive vectors. -/
theorem inv_one_sub_omegaMat_mulVec_pos (hm : m.IsMixedLogitUtility)
    (hl : m.HasLeibnizRuleCondition) (hsneg : m.HasStrictlyNegUtilityDeriv)
    {p : Fin J → ℝ} (hp : p ∈ m.priceDomain) {v : Fin J → ℝ} (hv : ∀ i, 0 < v i) (i : Fin J) :
    0 < ((1 - m.omegaMat p)⁻¹ *ᵥ v) i :=
  lt_of_lt_of_le (hv i) (m.le_inv_one_sub_omegaMat_mulVec hm hl hsneg hp hv i)

/-- Componentwise lower bound `v ≤ (I - Ω_f(p))⁻¹ v` for positive `v`. -/
theorem le_inv_one_sub_omegaFirm_mulVec (hm : m.IsMixedLogitUtility)
    (hl : m.HasLeibnizRuleCondition) (hsneg : m.HasStrictlyNegUtilityDeriv)
    (f : Fin F) {p : Fin J → ℝ} (hp : p ∈ m.priceDomain)
    {v : {i : Fin J // m.firm i = f} → ℝ} (hv : ∀ i, 0 < v i) (i : {i : Fin J // m.firm i = f}) :
    v i ≤ ((1 - m.omegaFirm f p)⁻¹ *ᵥ v) i :=
  inv_one_sub_mulVec_pos_of_nonneg (m.omegaFirm_nonneg hm hl hsneg f hp)
    (m.sum_omegaFirm_row_lt_one hm hl hsneg f hp) hv i

/-- Inverse positivity of `(I - Ω_f(p))⁻¹` on positive vectors. -/
theorem inv_one_sub_omegaFirm_mulVec_pos (hm : m.IsMixedLogitUtility)
    (hl : m.HasLeibnizRuleCondition) (hsneg : m.HasStrictlyNegUtilityDeriv)
    (f : Fin F) {p : Fin J → ℝ} (hp : p ∈ m.priceDomain)
    {v : {i : Fin J // m.firm i = f} → ℝ} (hv : ∀ i, 0 < v i) (i : {i : Fin J // m.firm i = f}) :
    0 < ((1 - m.omegaFirm f p)⁻¹ *ᵥ v) i :=
  lt_of_lt_of_le (hv i) (m.le_inv_one_sub_omegaFirm_mulVec hm hl hsneg f hp hv i)

/-- Continuity of `\tilde{Ω}` on `priceDomain`. -/
theorem continuousOn_omegaMat (hm : m.IsMixedLogitUtility) (hl : m.HasLeibnizRuleCondition)
    (hsneg : m.HasStrictlyNegUtilityDeriv) : ContinuousOn m.omegaMat m.priceDomain :=
  continuousOn_matrix_of_entries fun k j ↦ by
    have hlam_cont := (continuous_apply k).comp_continuousOn (m.continuousOn_lambdaDiag hm hl)
    have hgam_pi : ContinuousOn (fun p (r c : Fin J) ↦ m.gammaMat p r c) m.priceDomain :=
      m.continuousOn_gammaMat hm hl
    have hgam_cont : ContinuousOn (fun p ↦ m.gammaMat p j k) m.priceDomain :=
      (continuous_apply k).comp_continuousOn ((continuous_apply j).comp_continuousOn hgam_pi)
    by_cases hjk : m.firm j = m.firm k
    · exact ((hlam_cont.inv₀ fun p hp ↦
          m.lambdaDiag_ne_zero_of_mem_priceDomain hm hl hsneg hp k).mul hgam_cont).congr
        fun p hp ↦ by
          rw [m.omegaMat_apply_of_inv (m.lambdaDiag_ne_zero_of_mem_priceDomain hm hl hsneg hp) k j,
            ite_eq_left_iff.mpr (fun h ↦ absurd hjk h)]
          rfl
    · exact continuousOn_const.congr fun p hp ↦
        m.omegaMat_apply_of_ne (m.lambdaDiag_ne_zero_of_mem_priceDomain hm hl hsneg hp) hjk

/-- Continuity of the BLP markup map `η` on `priceDomain`. -/
theorem continuousOn_etaMap (hm : m.IsMixedLogitUtility) (hl : m.HasLeibnizRuleCondition)
    (hsneg : m.HasStrictlyNegUtilityDeriv) : ContinuousOn m.etaMap m.priceDomain := by
  have hjacT : ContinuousOn (fun p ↦ (m.intraFirmJac p)ᵀ) m.priceDomain :=
    continuous_id.matrix_transpose.comp_continuousOn (m.continuousOn_intraFirmJac hm hl)
  have hinv_cont : ContinuousOn (fun p ↦ ((m.intraFirmJac p)ᵀ)⁻¹) m.priceDomain := fun p hp ↦
    ContinuousAt.comp_continuousWithinAt
      (continuousAt_matrix_inv ((m.intraFirmJac p)ᵀ)
        ((continuousAt_inv₀ (m.det_intraFirmJac_transpose_ne_zero hm hl hsneg hp)).congr
          (Eventually.of_forall fun x ↦ (Ring.inverse_eq_inv x).symm)))
      (hjacT p hp)
  have hinv_pi : ContinuousOn (fun p (r c : Fin J) ↦ ((m.intraFirmJac p)ᵀ)⁻¹ r c) m.priceDomain :=
    hinv_cont
  have hP := (m.contDiffOn_choiceProbVec_of_hasLeibnizRuleCondition hm hl).continuousOn
  have hcomp : ContinuousOn (fun p (k : Fin J) ↦
      ∑ j : Fin J, -((m.intraFirmJac p)ᵀ)⁻¹ k j * m.choiceProbVec p j) m.priceDomain :=
    continuousOn_pi.mpr fun k ↦ continuousOn_finsetSum _ fun j _ ↦
      (((continuous_apply j).comp_continuousOn
        ((continuous_apply k).comp_continuousOn hinv_pi)).neg).mul
        ((continuous_apply j).comp_continuousOn hP)
  refine hcomp.congr fun p _ ↦ ?_
  ext k; simp [etaMap_def, Matrix.mulVec, dotProduct]

/-- Continuity of the `ζ`-markup map `ζ` on `priceDomain`. -/
theorem continuousOn_zetaMap (hm : m.IsMixedLogitUtility) (hl : m.HasLeibnizRuleCondition)
    (hsneg : m.HasStrictlyNegUtilityDeriv) : ContinuousOn m.zetaMap m.priceDomain := by
  refine continuousOn_pi.mpr fun k ↦ ?_
  have hlam_cont := (continuous_apply k).comp_continuousOn (m.continuousOn_lambdaDiag hm hl)
  have hP_cont := (continuous_apply k).comp_continuousOn
    (m.contDiffOn_choiceProbVec_of_hasLeibnizRuleCondition hm hl).continuousOn
  have hom_pi : ContinuousOn (fun p (r c : Fin J) ↦ m.omegaMat p r c) m.priceDomain :=
    m.continuousOn_omegaMat hm hl hsneg
  have hsum_cont : ContinuousOn (fun p ↦ (∑ j : Fin J, m.omegaMat p k j * (p j - m.cost j)) -
      (m.lambdaDiag p k)⁻¹ * m.choiceProb k p) m.priceDomain :=
    (continuousOn_finsetSum _ fun j _ ↦
      ((continuous_apply j).comp_continuousOn ((continuous_apply k).comp_continuousOn hom_pi)).mul
        ((continuous_apply j).continuousOn.sub continuousOn_const)).sub
      ((hlam_cont.inv₀ fun p hp ↦
        m.lambdaDiag_ne_zero_of_mem_priceDomain hm hl hsneg hp k).mul hP_cont)
  exact hsum_cont.congr fun p hp ↦
    m.zetaMap_apply_of_inv (m.lambdaDiag_ne_zero_of_mem_priceDomain hm hl hsneg hp) k

end DiagDomNonsingularityAndPositivity

end MixedLogitModel
end Papers.arxiv_1012_5836
end
