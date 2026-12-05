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

public import Papers.arxiv_1012_5836.ConcreteModels
public import Papers.arxiv_1012_5836.SecondDerivatives

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.Prod
import Papers.arxiv_1012_5836.JacobianNonsingularity
import Papers.arxiv_1012_5836.LeibnizRule

/-!
# Markup-Map Jacobians and Concrete Second-Order Leibniz Verification

Coordinate differentiability and Jacobian formulas for the BLP ($\eta$) and $\zeta$ markup maps on
`(0, \varsigma_*)^J`, derivative of the diagonal scaling vector $\bsym{\lambda}(\vec{p})$,
sufficient constant-cutoff criteria, and verification of `HasSecondLeibnizCondition` on both the
homogeneous-cutoff `twoFirmLinearLogit` model and the heterogeneous-cutoff Berry–Levinsohn–Pakes
`blpModel` for `2 < α`.

## Main declarations
- `Papers.arxiv_1012_5836.MixedLogitModel.differentiableAt_etaMap_update`,
  `intraFirmJac_transpose_mul_etaJac_eq`: coordinate differentiability of `etaMap` and the matrix
  system $(\tilde{D}\vec{P})(\vec{p})^\top (D\bsym{\eta})(\vec{p}) =
  -(\vec{A}(\vec{p}) + (D\vec{P})(\vec{p}))$.
- `Papers.arxiv_1012_5836.MixedLogitModel.hasDerivAt_lambdaDiag_update`, `zetaJac_apply_eq`:
  coordinate derivative of `lambdaDiag` and explicit entrywise formula for `zetaJac`.
- `Papers.arxiv_1012_5836.MixedLogitModel.HasSecondLeibnizCondition.of_ςStar_le`: sufficient
  condition under almost-sure constant cutoff `m.ςStar ≤ m.ς θ`.
- `Papers.arxiv_1012_5836.twoFirmLinearLogit_hasSecondLeibnizCondition`,
  `blpModel_hasSecondLeibnizCondition`: concrete verification of `HasSecondLeibnizCondition` for
  `twoFirmLinearLogit` and for `blpModel` when `2 < α`.

## Source correspondence
- `extendednummethods.tex`, Section 3.5 (lines 640–708):
  second-order Leibniz conditions and Jacobians of the BLP ($\eta$) and $\zeta$ markup maps.

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_1012_5836

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix ContDiff

namespace MixedLogitModel

section MarkupJacobians

variable {Θ : Type*} [MeasurableSpace Θ] {J F : ℕ} {m : MixedLogitModel Θ J F}

private lemma isOpen_priceInterval_ςStar (m : MixedLogitModel Θ J F) :
    IsOpen {q : ℝ | 0 < q ∧ ENNReal.ofReal q < m.ςStar} :=
  isOpen_Ioi.inter (isOpen_Iio.preimage ENNReal.continuous_ofReal)

private lemma nhds_update_mem_priceDomain {p : Fin J → ℝ} (hp : p ∈ m.priceDomain) (l : Fin J) :
    {t : ℝ | Function.update p l t ∈ m.priceDomain} ∈ 𝓝 (p l) := by
  filter_upwards [m.isOpen_priceInterval_ςStar.mem_nhds ((m.mem_priceDomain_iff.mp hp) l)]
    with t ht
  exact m.mem_priceDomain_update hp l ht.1 ht.2

private lemma differentiableAt_matrix_det {A : ℝ → Matrix (Fin J) (Fin J) ℝ} {t₀ : ℝ}
    (hA : ∀ i j : Fin J, DifferentiableAt ℝ (fun t ↦ A t i j) t₀) :
    DifferentiableAt ℝ (fun t ↦ (A t).det) t₀ := by
  have hdet : (fun t ↦ (A t).det) = fun t ↦
      ∑ σ : Equiv.Perm (Fin J), ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin J, A t (σ i) i := by
    ext t; exact Matrix.det_apply' (A t)
  rw [hdet]; refine DifferentiableAt.fun_sum fun σ _ ↦ DifferentiableAt.const_mul ?_ _
  exact (HasFDerivAt.finsetProd fun i _ ↦ (hA (σ i) i).hasFDerivAt).differentiableAt

/-- Coordinate differentiability of `m.etaMap` on `m.priceDomain`, proved via Cramer's adjugate
formula and nonsingularity of `(m.intraFirmJac p)ᵀ`. -/
theorem differentiableAt_etaMap_update
    (hm : m.IsMixedLogitUtility) (hneg : m.HasStrictlyNegUtilityDeriv)
    (hl : m.HasLeibnizRuleCondition) (hl2 : m.HasSecondLeibnizCondition)
    {p : Fin J → ℝ} (hp : p ∈ m.priceDomain) (k l : Fin J) :
    DifferentiableAt ℝ (fun t ↦ m.etaMap (Function.update p l t) k) (p l) := by
  let A : ℝ → Matrix (Fin J) (Fin J) ℝ := fun t ↦ (m.intraFirmJac (Function.update p l t))ᵀ
  have hA : ∀ i j : Fin J, DifferentiableAt ℝ (fun t ↦ A t i j) (p l) := fun i j ↦ by
    simp only [A, Matrix.transpose_apply, intraFirmJac_apply]
    by_cases hji : m.firm j = m.firm i
    · simp only [hji, ↓reduceIte]
      exact (hasDerivAt_partialDeriv_choiceProb_secondLeibniz hm hl hl2 hp j i l).differentiableAt
    · simp only [hji, ↓reduceIte]; exact differentiableAt_const _
  have hdet_diff : DifferentiableAt ℝ (fun t ↦ (A t).det) (p l) :=
    differentiableAt_matrix_det hA
  have hdet_ne : (A (p l)).det ≠ 0 := by
    simpa [A, Function.update_eq_self] using m.det_intraFirmJac_transpose_ne_zero hm hl hneg hp
  have hadj_diff : ∀ i j : Fin J, DifferentiableAt ℝ (fun t ↦ (A t).adjugate i j) (p l) :=
    fun i j ↦ by
      simp_rw [Matrix.adjugate_apply]
      refine differentiableAt_matrix_det fun r s ↦ ?_
      by_cases hrj : r = j
      · subst hrj
        simp only [Matrix.updateRow_self]
        exact differentiableAt_const _
      · simp only [Matrix.updateRow_ne hrj]; exact hA r s
  have hinv_diff : ∀ i j : Fin J, DifferentiableAt ℝ (fun t ↦ (A t)⁻¹ i j) (p l) :=
    fun i j ↦ by
      have heq : (fun t ↦ (A t)⁻¹ i j) = fun t ↦ (A t).det⁻¹ * (A t).adjugate i j := by
        ext t; rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]
      rw [heq]; exact (hdet_diff.inv hdet_ne).fun_mul (hadj_diff i j)
  have hP_diff : ∀ j : Fin J, DifferentiableAt ℝ
      (fun t ↦ m.choiceProb j (Function.update p l t)) (p l) :=
    fun j ↦ (m.hasDerivAt_choiceProb_leibniz hm hl hp j l).differentiableAt
  have heta : (fun t ↦ m.etaMap (Function.update p l t) k) =
      fun t ↦ -∑ j : Fin J, (A t)⁻¹ k j * m.choiceProb j (Function.update p l t) := by
    ext t; simp [etaMap_def, A, Matrix.mulVec, dotProduct]
  rw [heta]; exact (DifferentiableAt.fun_sum fun j _ ↦ (hinv_diff k j).fun_mul (hP_diff j)).neg

/-- Matrix equation satisfied by the Jacobian of the BLP markup map:
`(m.intraFirmJac p)ᵀ * m.etaJac p = -(m.etaSecondDerivMat p + m.choiceJac p)` on
`m.priceDomain`. -/
theorem intraFirmJac_transpose_mul_etaJac_eq
    (hm : m.IsMixedLogitUtility) (hneg : m.HasStrictlyNegUtilityDeriv)
    (hl : m.HasLeibnizRuleCondition) (hl2 : m.HasSecondLeibnizCondition)
    {p : Fin J → ℝ} (hp : p ∈ m.priceDomain) :
    (m.intraFirmJac p)ᵀ * m.etaJac p = -(m.etaSecondDerivMat p + m.choiceJac p) := by
  ext k l
  have hev : (fun t ↦ ∑ j : Fin J, (m.intraFirmJac (Function.update p l t))ᵀ k j *
      m.etaMap (Function.update p l t) j) =ᶠ[𝓝 (p l)]
      fun t ↦ -m.choiceProb k (Function.update p l t) := by
    filter_upwards [nhds_update_mem_priceDomain hp l] with t ht
    have hdet : IsUnit ((m.intraFirmJac (Function.update p l t))ᵀ).det :=
      Ne.isUnit (m.det_intraFirmJac_transpose_ne_zero hm hl hneg ht)
    have hmul : (m.intraFirmJac (Function.update p l t))ᵀ *ᵥ
        m.etaMap (Function.update p l t) = -m.choiceProbVec (Function.update p l t) := by
      rw [etaMap_def, Matrix.neg_mulVec, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
    simpa [Matrix.mulVec, dotProduct] using congr_fun hmul k
  have hLHS : HasDerivAt (fun t ↦ ∑ j : Fin J,
      (m.intraFirmJac (Function.update p l t))ᵀ k j * m.etaMap (Function.update p l t) j)
      (∑ j : Fin J, ((if m.firm j = m.firm k then
          partialDeriv (fun q ↦ partialDeriv (m.choiceProb j) k q) l p * m.etaMap p j else 0) +
        (m.intraFirmJac p)ᵀ k j * partialDeriv (fun q ↦ m.etaMap q j) l p)) (p l) := by
    refine HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ ?_
    have hA : HasDerivAt (fun t ↦ (m.intraFirmJac (Function.update p l t))ᵀ k j)
        (if m.firm j = m.firm k then
          partialDeriv (fun q ↦ partialDeriv (m.choiceProb j) k q) l p else 0) (p l) := by
      simp only [Matrix.transpose_apply, intraFirmJac_apply]
      by_cases hjk : m.firm j = m.firm k
      · simp only [hjk, ↓reduceIte]
        have hd := hasDerivAt_partialDeriv_choiceProb_secondLeibniz hm hl hl2 hp j k l
        rw [partialDeriv_def]; convert hd using 1; exact hd.deriv
      · simp only [hjk, ↓reduceIte]; exact hasDerivAt_const _ _
    have hE : HasDerivAt (fun t ↦ m.etaMap (Function.update p l t) j)
        (partialDeriv (fun q ↦ m.etaMap q j) l p) (p l) := by
      rw [partialDeriv_def]; exact (differentiableAt_etaMap_update hm hneg hl hl2 hp j l).hasDerivAt
    have hprod := hA.fun_mul hE
    simp only [Function.update_eq_self] at hprod
    refine hprod.congr_deriv ?_
    by_cases hjk : m.firm j = m.firm k <;> simp [hjk]
  have hRHS : HasDerivAt (fun t ↦ -m.choiceProb k (Function.update p l t))
      (-partialDeriv (m.choiceProb k) l p) (p l) := by
    rw [m.partialDeriv_choiceProb_eq_integral hm hl hp k l]
    exact (m.hasDerivAt_choiceProb_leibniz hm hl hp k l).neg
  have heq_deriv := (hLHS.congr_of_eventuallyEq hev.symm).unique hRHS
  rw [Finset.sum_add_distrib] at heq_deriv
  simp only [Matrix.mul_apply, etaJac_apply, Matrix.neg_apply, Matrix.add_apply,
    etaSecondDerivMat_apply, choiceJac_apply]
  linarith

private lemma norm_lambdaDiag_deriv_integrand_le {q : Fin J → ℝ} {k l : Fin J} {θ : Θ} :
    ‖(if k = l then (deriv (deriv (m.w k θ)) (q k) + (deriv (m.w k θ) (q k)) ^ 2) *
        m.logitProb k θ q else 0) -
      deriv (m.w k θ) (q k) * m.logitProb k θ q * m.logitProb l θ q *
        deriv (m.w l θ) (q l)‖ ≤
      (if k = l then m.psi2DiagDom k θ (q k) else 0) +
        m.psi1ExpDom k θ (q k) * m.psi1ExpDom l θ (q l) := by
  have ht1 : |if k = l then (deriv (deriv (m.w k θ)) (q k) + (deriv (m.w k θ) (q k)) ^ 2) *
      m.logitProb k θ q else 0| ≤ if k = l then m.psi2DiagDom k θ (q k) else 0 := by
    by_cases hkl : k = l
    · subst hkl; simp only [↓reduceIte]
      by_cases hk : θ ∈ m.activeSet (q k)
      · rw [abs_mul, abs_of_nonneg (m.logitProb_nonneg k θ q),
          m.psi2DiagDom_of_lt (m.mem_activeSet_iff.mp hk)]
        exact mul_le_mul_of_nonneg_left (m.logitProb_le_exp_sub_of_mem_activeSet hk)
          (abs_nonneg _)
      · rw [m.logitProb_eq_zero_of_notMem_activeSet hk, mul_zero, abs_zero]
        exact m.psi2DiagDom_nonneg k θ (q k)
    · simp [hkl]
  have ht2 : |deriv (m.w k θ) (q k) * m.logitProb k θ q * m.logitProb l θ q *
      deriv (m.w l θ) (q l)| ≤ m.psi1ExpDom k θ (q k) * m.psi1ExpDom l θ (q l) := by
    by_cases hact : θ ∈ m.activeSet (q k) ∧ θ ∈ m.activeSet (q l)
    · rw [m.psi1ExpDom_of_lt (m.mem_activeSet_iff.mp hact.1),
        m.psi1ExpDom_of_lt (m.mem_activeSet_iff.mp hact.2),
        abs_mul, abs_mul, abs_mul, abs_of_nonneg (m.logitProb_nonneg k θ q),
        abs_of_nonneg (m.logitProb_nonneg l θ q)]
      have h0k := m.logitProb_nonneg k θ q; have h0l := m.logitProb_nonneg l θ q
      have hPk := m.logitProb_le_exp_sub_of_mem_activeSet hact.1
      have hPl := m.logitProb_le_exp_sub_of_mem_activeSet hact.2
      calc |deriv (m.w k θ) (q k)| * m.logitProb k θ q * m.logitProb l θ q *
            |deriv (m.w l θ) (q l)|
          ≤ |deriv (m.w k θ) (q k)| * Real.exp (m.w k θ (q k) + m.v k θ - m.ϑ θ) *
              Real.exp (m.w l θ (q l) + m.v l θ - m.ϑ θ) * |deriv (m.w l θ) (q l)| := by gcongr
        _ = _ := by ring
    · rw [not_and_or] at hact
      have hz : deriv (m.w k θ) (q k) * m.logitProb k θ q * m.logitProb l θ q *
          deriv (m.w l θ) (q l) = 0 := by
        rcases hact with hk | hl
        · simp [m.logitProb_eq_zero_of_notMem_activeSet hk]
        · simp [m.logitProb_eq_zero_of_notMem_activeSet hl]
      rw [hz, abs_zero]
      exact mul_nonneg (m.psi1ExpDom_nonneg _ _ _) (m.psi1ExpDom_nonneg _ _ _)
  refine (norm_sub_le _ _).trans ?_
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  exact add_le_add ht1 ht2

/-- Derivative of `m.lambdaDiag` along coordinate `l` on `m.priceDomain`:
`(D_l \lambda_k)(p) = \delta_{k,l} \int_{\mathcal{L}(p_k)} ((D^2 w_k)(\theta, p_k) +
(Dw_k)(\theta, p_k)^2) P_k^L(\theta, p)\,d\mu(\theta) - \phi_{k,l}(p)`. -/
theorem hasDerivAt_lambdaDiag_update
    (hm : m.IsMixedLogitUtility) (hl : m.HasLeibnizRuleCondition)
    (hl2 : m.HasSecondLeibnizCondition) {p : Fin J → ℝ} (hp : p ∈ m.priceDomain) (k l : Fin J) :
    HasDerivAt (fun t ↦ m.lambdaDiag (Function.update p l t) k)
      ((if k = l then ∫ θ in m.activeSet (p k),
          (deriv (deriv (m.w k θ)) (p k) + (deriv (m.w k θ) (p k)) ^ 2) *
            m.logitProb k θ p ∂m.μ else 0) - m.phiMat p k l) (p l) := by
  have hpk := (m.mem_priceDomain_iff.mp hp) k; have hpl := (m.mem_priceDomain_iff.mp hp) l
  obtain ⟨φ₂, δ₂, hδ₂_pos, hφ₂_int, hφ₂_nn, hb₂⟩ := hl2.2.1 k (p k) hpk.1 hpk.2
  obtain ⟨φ₃, δ₃, hδ₃_pos, hφ₃_int, _, hb₃⟩ := hl2.2.2 k l (p k) (p l) hpk.1 hpk.2 hpl.1 hpl.2
  obtain ⟨δ₀, hδ₀_pos, hδ₀_sub⟩ :=
    Metric.mem_nhds_iff.mp (m.isOpen_priceInterval_ςStar.mem_nhds hpl)
  set η : ℝ := min δ₀ (min δ₂ δ₃)
  have hη_pos : 0 < η := lt_min hδ₀_pos (lt_min hδ₂_pos hδ₃_pos)
  set s : Set ℝ := Metric.ball (p l) η
  have hs_mem : ∀ t ∈ s, Function.update p l t ∈ m.priceDomain := fun t ht ↦
    have hq := hδ₀_sub (Metric.ball_subset_ball (min_le_left _ _) ht)
    m.mem_priceDomain_update hp l hq.1 hq.2
  let F : ℝ → Θ → ℝ := fun t θ ↦
    deriv (m.w k θ) (Function.update p l t k) * m.logitProb k θ (Function.update p l t)
  let F' : ℝ → Θ → ℝ := fun t θ ↦
    (if k = l then (deriv (deriv (m.w k θ)) (Function.update p l t k) +
        (deriv (m.w k θ) (Function.update p l t k)) ^ 2) *
        m.logitProb k θ (Function.update p l t) else 0) -
      deriv (m.w k θ) (Function.update p l t k) * m.logitProb k θ (Function.update p l t) *
        m.logitProb l θ (Function.update p l t) * deriv (m.w l θ) t
  have hF_meas : ∀ᶠ t in 𝓝 (p l), MeasureTheory.AEStronglyMeasurable (F t) m.μ := by
    filter_upwards [Metric.ball_mem_nhds (p l) hη_pos] with t ht
    exact (integrable_deriv_w_mul_logitProb hm hl (hs_mem t ht) k).aestronglyMeasurable
  have hF_int : MeasureTheory.Integrable (F (p l)) m.μ := by
    simpa [F, Function.update_eq_self] using integrable_deriv_w_mul_logitProb hm hl hp k
  have hF'_meas : MeasureTheory.AEStronglyMeasurable (F' (p l)) m.μ := by
    simp only [F', Function.update_eq_self]
    have hphi := (integrable_phi_integrand hm hl hl2 hp k l).aestronglyMeasurable
    by_cases hkl : k = l
    · subst hkl; simp only [↓reduceIte]
      exact (integrable_d2w_add_dw_sq_mul_logitProb hm hl hl2 hp k).aestronglyMeasurable.sub hphi
    · simp only [hkl, ↓reduceIte, zero_sub]; exact hphi.neg
  have hF'_bound : ∀ᵐ θ ∂m.μ, ∀ t ∈ s, ‖F' t θ‖ ≤ φ₂ θ + φ₃ θ := by
    filter_upwards [hb₂, hb₃] with θ h2 h3 t ht
    have hq_dom := hs_mem t ht
    have hqk := (m.mem_priceDomain_iff.mp hq_dom) k; have hql := (m.mem_priceDomain_iff.mp hq_dom) l
    have ht_dom : 0 < t ∧ ENNReal.ofReal t < m.ςStar := by simpa [Function.update_self] using hql
    have ht_lt : |t - p l| < η := by simpa [s, Metric.mem_ball, Real.dist_eq] using ht
    have hdist_t : |t - p l| < min δ₂ δ₃ := lt_of_lt_of_le ht_lt (min_le_right _ _)
    have hdist_k3 : |Function.update p l t k - p k| < δ₃ := by
      by_cases hkl : k = l
      · subst hkl; simpa [Function.update_self] using lt_of_lt_of_le hdist_t (min_le_right _ _)
      · simpa [Function.update_of_ne hkl] using hδ₃_pos
    have hn : ‖F' t θ‖ ≤
        (if k = l then m.psi2DiagDom k θ (Function.update p l t k) else 0) +
          m.psi1ExpDom k θ (Function.update p l t k) * m.psi1ExpDom l θ t := by
      have hn0 := norm_lambdaDiag_deriv_integrand_le (m := m) (q := Function.update p l t)
        (k := k) (l := l) (θ := θ)
      rwa [Function.update_self] at hn0
    have hb2_le : (if k = l then m.psi2DiagDom k θ (Function.update p l t k) else 0) ≤ φ₂ θ := by
      by_cases hkl : k = l
      · subst hkl; simp only [↓reduceIte, Function.update_self]
        exact h2 t ht_dom.1 ht_dom.2 (lt_of_lt_of_le hdist_t (min_le_left _ _))
      · simp [hkl, hφ₂_nn θ]
    have hb3_le : m.psi1ExpDom k θ (Function.update p l t k) * m.psi1ExpDom l θ t ≤ φ₃ θ :=
      h3 _ t hqk.1 hqk.2 ht_dom.1 ht_dom.2 hdist_k3 (lt_of_lt_of_le hdist_t (min_le_right _ _))
    exact hn.trans (add_le_add hb2_le hb3_le)
  have hdiff_ae : ∀ᵐ θ ∂m.μ, ∀ t ∈ s, HasDerivAt (F · θ) (F' t θ) t := by
    filter_upwards [m.goodTheta_ae hm hl, m.partialDeriv_logitProb_eq_formula_ae hm hl k k,
      m.hasDerivAt_partialDeriv_logitProb_ae hm hl hl2 k k l] with θ ⟨_, _, hw, hpsi⟩ hpd hd2p t ht
    set q := Function.update p l t
    have hq : q ∈ m.priceDomain := hs_mem t ht
    have hql_eq : q l = t := Function.update_self l t p
    have hd0 := hd2p q hq
    simp only [↓reduceIte] at hd0
    have hdP := m.hasDerivAt_logitProb_good k l (hw l).1 (hw l).2.2.2 (hpsi l) hq
    have hne : 1 - m.logitProb k θ q ≠ 0 := sub_ne_zero.mpr (m.logitProb_lt_one k θ q).ne'
    have hd_quot := (hd0.fun_div ((hasDerivAt_const (q l) (1 : ℝ)).fun_sub hdP)
        (by simpa [Function.update_eq_self] using hne)).congr_deriv
      (show _ = (if k = l then (deriv (deriv (m.w k θ)) (q k) + (deriv (m.w k θ) (q k)) ^ 2) *
          m.logitProb k θ q else 0) -
        deriv (m.w k θ) (q k) * m.logitProb k θ q * m.logitProb l θ q * deriv (m.w l θ) (q l) by
        simp only [Function.update_eq_self]
        rw [hpd q hq]
        by_cases hk_act : θ ∈ m.activeSet (q k)
        · by_cases hl_act : θ ∈ m.activeSet (q l)
          · rw [m.logitDerivFormula_of_mem hk_act, m.logitDerivFormula_of_mem hl_act]
            by_cases hkl : k = l
            · subst hkl; simp only [↓reduceIte]; field_simp [hne]; ring
            · simp only [hkl, ↓reduceIte]; field_simp [hne]; ring
          · have hkl : k ≠ l := fun h ↦ hl_act (h ▸ hk_act)
            rw [m.logitDerivFormula_of_mem hk_act, m.logitDerivFormula_of_notMem hl_act,
              m.logitProb_eq_zero_of_notMem_activeSet hl_act]
            simp [hkl]
        · rw [m.logitDerivFormula_of_notMem hk_act, m.logitProb_eq_zero_of_notMem_activeSet hk_act]
          by_cases hkl : k = l <;> simp [hkl])
    have hev_eq : (fun r ↦ F r θ) =ᶠ[𝓝 (q l)] fun r ↦
        partialDeriv (m.logitProb k θ) k (Function.update q l r) /
          (1 - m.logitProb k θ (Function.update q l r)) := by
      filter_upwards [nhds_update_mem_priceDomain hq l] with r hr
      have hupd : Function.update q l r = Function.update p l r := by simp [q, Function.update_idem]
      rw [hpd _ hr, hupd]
      have hne_r : 1 - m.logitProb k θ (Function.update p l r) ≠ 0 :=
        sub_ne_zero.mpr (m.logitProb_lt_one k θ _).ne'
      by_cases hact : θ ∈ m.activeSet (Function.update p l r k)
      · rw [m.logitDerivFormula_of_mem hact]; simp only [F, ↓reduceIte]; field_simp [hne_r]
      · rw [m.logitDerivFormula_of_notMem hact, zero_div]
        simp [F, m.logitProb_eq_zero_of_notMem_activeSet hact]
    have hd_F := hd_quot.congr_of_eventuallyEq hev_eq
    have hF'_eq : (if k = l then (deriv (deriv (m.w k θ)) (q k) + (deriv (m.w k θ) (q k)) ^ 2) *
          m.logitProb k θ q else 0) -
        deriv (m.w k θ) (q k) * m.logitProb k θ q * m.logitProb l θ q * deriv (m.w l θ) (q l) =
        F' t θ := by
      dsimp only [F', q]; rw [Function.update_self]
    rwa [hF'_eq, hql_eq] at hd_F
  obtain ⟨_, hderiv⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds (p l) hη_pos) hF_meas hF_int hF'_meas hF'_bound
    (hφ₂_int.add hφ₃_int) hdiff_ae
  have heq_lam : (fun t ↦ m.lambdaDiag (Function.update p l t) k) =ᶠ[𝓝 (p l)]
      fun t ↦ ∫ θ, F t θ ∂m.μ := by
    filter_upwards [Metric.ball_mem_nhds (p l) hη_pos] with t _
    rw [lambdaDiag_apply]
    exact MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun θ hθ ↦ by
      rw [m.logitProb_eq_zero_of_notMem_activeSet (by simpa [Function.update_self] using hθ),
        mul_zero]
  have hrhs_eq : (∫ θ, F' (p l) θ ∂m.μ) =
      (if k = l then ∫ θ in m.activeSet (p k),
        (deriv (deriv (m.w k θ)) (p k) + (deriv (m.w k θ) (p k)) ^ 2) *
          m.logitProb k θ p ∂m.μ else 0) - m.phiMat p k l := by
    simp only [F', Function.update_eq_self]
    have h1 : MeasureTheory.Integrable (fun θ ↦ if k = l then
        (deriv (deriv (m.w k θ)) (p k) + (deriv (m.w k θ) (p k)) ^ 2) *
          m.logitProb k θ p else 0) m.μ := by
      by_cases hkl : k = l
      · subst hkl; simp only [↓reduceIte]
        exact integrable_d2w_add_dw_sq_mul_logitProb hm hl hl2 hp k
      · simp [hkl]
    rw [MeasureTheory.integral_sub h1 (integrable_phi_integrand hm hl hl2 hp k l)]
    congr 1
    · by_cases hkl : k = l
      · subst hkl; simp only [↓reduceIte]
        exact (MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun θ hθ ↦ by
          rw [m.logitProb_eq_zero_of_notMem_activeSet hθ, mul_zero]).symm
      · simp [hkl]
    · rw [phiMat_apply]
      exact (MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun θ hθ ↦ by
        by_cases hk : θ ∈ m.activeSet (p k)
        · rw [m.logitProb_eq_zero_of_notMem_activeSet (fun hl' ↦ hθ ⟨hk, hl'⟩), mul_zero,
            zero_mul]
        · rw [m.logitProb_eq_zero_of_notMem_activeSet hk, mul_zero, zero_mul, zero_mul]).symm
  rw [hrhs_eq] at hderiv
  exact hderiv.congr_of_eventuallyEq heq_lam

private lemma combinedGrad_apply_eq_lambdaDiag_mul
    (hm : m.IsMixedLogitUtility) (hneg : m.HasStrictlyNegUtilityDeriv)
    (hl : m.HasLeibnizRuleCondition) {p : Fin J → ℝ} (hp : p ∈ m.priceDomain) (k : Fin J) :
    m.combinedGrad p k = m.lambdaDiag p k * (p k - m.cost k - m.zetaMap p k) := by
  have hunit := isUnit_iff_ne_zero.mpr (m.det_lambdaMat_ne_zero_of_mem_priceDomain hm hl hneg hp)
  have hvec : m.combinedGrad p = m.lambdaMat p *ᵥ (p - m.cost - m.zetaMap p) := by
    calc m.combinedGrad p
        = (m.lambdaMat p * (1 - m.omegaMat p)) *ᵥ (p - m.cost) + m.choiceProbVec p := by
          rw [m.combinedGrad_eq_intraFirmJac_transpose_mulVec_add_of_contDiffOn
              (m.contDiffOn_choiceProbVec_of_hasLeibnizRuleCondition hm hl) hp,
            m.intraFirmJac_transpose_eq hm hl hneg hp]
      _ = m.lambdaMat p *ᵥ (p - m.cost) - m.lambdaMat p *ᵥ (m.omegaMat p *ᵥ (p - m.cost)) +
            (m.lambdaMat p * (m.lambdaMat p)⁻¹) *ᵥ m.choiceProbVec p := by
          rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mulVec, Matrix.mulVec_mulVec,
            Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
      _ = m.lambdaMat p *ᵥ (p - m.cost - m.zetaMap p) := by
          simp only [zetaMap_def, Matrix.mulVec_sub, ← Matrix.mulVec_mulVec]
          ext i; simp only [Pi.add_apply, Pi.sub_apply]; ring
  have hk := congr_fun hvec k
  rwa [lambdaMat_def, Matrix.mulVec_diagonal] at hk

/-- Exact componentwise formula for the Jacobian `(D\bsym{\zeta})(\vec{p})` of the
$\zeta$-markup map on `m.priceDomain`. -/
theorem zetaJac_apply_eq
    (hm : m.IsMixedLogitUtility) (hneg : m.HasStrictlyNegUtilityDeriv)
    (hl : m.HasLeibnizRuleCondition) (hl2 : m.HasSecondLeibnizCondition)
    {p : Fin J → ℝ} (hp : p ∈ m.priceDomain) (k l : Fin J) :
    m.zetaJac p k l =
      (m.lambdaDiag p k)⁻¹ *
        ((if k = l then
            (∫ θ in m.activeSet (p k),
              m.logitProb k θ p *
                (deriv (deriv (m.w k θ)) (p k) + (deriv (m.w k θ) (p k)) ^ 2) *
                (m.logitProfit (m.firm k) θ p - m.zetaMap p k) ∂m.μ) -
              m.lambdaDiag p k
          else 0) +
          m.zetaMap p k * m.phiMat p k l + m.gammaMat p k l +
          (if m.firm k = m.firm l then m.phiMat p k l * (p l - m.cost l) else 0) +
          (if m.firm k = m.firm l then m.gammaMat p l k else 0) -
          2 * m.psiMat p k l) := by
  have hlam : m.lambdaDiag p k ≠ 0 := m.lambdaDiag_ne_zero_of_mem_priceDomain hm hl hneg hp k
  have hev : (fun t ↦ m.zetaMap (Function.update p l t) k) =ᶠ[𝓝 (p l)]
      fun t ↦ (Function.update p l t k - m.cost k) -
        (m.lambdaDiag (Function.update p l t) k)⁻¹ *
          m.combinedGrad (Function.update p l t) k := by
    filter_upwards [nhds_update_mem_priceDomain hp l] with t ht
    have hq := combinedGrad_apply_eq_lambdaDiag_mul hm hneg hl ht k
    have hlam_t : m.lambdaDiag (Function.update p l t) k ≠ 0 :=
      m.lambdaDiag_ne_zero_of_mem_priceDomain hm hl hneg ht k
    field_simp [hlam_t]; linarith
  have hk_coord : HasDerivAt (fun t ↦ Function.update p l t k - m.cost k)
      (if k = l then (1 : ℝ) else 0) (p l) := by
    by_cases hkl : k = l
    · subst hkl; simpa using (hasDerivAt_id (p k)).sub_const (m.cost k)
    · simpa [hkl, Function.update_of_ne hkl] using hasDerivAt_const (p l) (p k - m.cost k)
  have hL := hasDerivAt_lambdaDiag_update hm hl hl2 hp k l
  have hG := hasDerivAt_combinedGrad_update hm hl hl2 hp k l
  have hdz := (hk_coord.fun_sub ((hL.inv (by simpa [Function.update_eq_self] using hlam)).fun_mul
    hG)).congr_of_eventuallyEq hev
  rw [zetaJac_apply, partialDeriv_def, hdz.deriv]
  simp only [Function.update_eq_self]
  have hG_eq : m.combinedGrad p k = m.lambdaDiag p k * (p k - m.cost k - m.zetaMap p k) :=
    combinedGrad_apply_eq_lambdaDiag_mul hm hneg hl hp k
  have hchi_int :
      (∫ θ in m.activeSet (p k), m.logitProb k θ p *
        (deriv (deriv (m.w k θ)) (p k) + (deriv (m.w k θ) (p k)) ^ 2) *
        (m.logitProfit (m.firm k) θ p - m.zetaMap p k) ∂m.μ) =
      (∫ θ in m.activeSet (p k),
        (deriv (deriv (m.w k θ)) (p k) + (deriv (m.w k θ) (p k)) ^ 2) *
          m.logitProb k θ p ∂m.μ) * (p k - m.cost k - m.zetaMap p k) - 2 * m.chiVec p k := by
    have hd2 := ((integrable_d2w_add_dw_sq_mul_logitProb hm hl hl2 hp k).integrableOn
      (s := m.activeSet (p k))).mul_const (p k - m.cost k - m.zetaMap p k)
    have hchi_on := (integrable_chi_integrand hm hl hl2 hp k).integrableOn
      (s := m.activeSet (p k))
    have hsub := MeasureTheory.integral_sub hd2 hchi_on
    have hmul_c := MeasureTheory.integral_mul_const (p k - m.cost k - m.zetaMap p k)
      (μ := m.μ.restrict (m.activeSet (p k)))
      (fun θ ↦ (deriv (deriv (m.w k θ)) (p k) + (deriv (m.w k θ) (p k)) ^ 2) * m.logitProb k θ p)
    rw [chiVec_apply]
    have hsub_val : (∫ θ in m.activeSet (p k),
        m.logitProb k θ p * (deriv (deriv (m.w k θ)) (p k) + (deriv (m.w k θ) (p k)) ^ 2) *
          (m.logitProfit (m.firm k) θ p - m.zetaMap p k) ∂m.μ) =
        ∫ θ in m.activeSet (p k),
          ((deriv (deriv (m.w k θ)) (p k) + (deriv (m.w k θ) (p k)) ^ 2) * m.logitProb k θ p *
            (p k - m.cost k - m.zetaMap p k) -
          (deriv (deriv (m.w k θ)) (p k) + (deriv (m.w k θ) (p k)) ^ 2) * m.logitProb k θ p *
            (p k - m.cost k - m.logitProfit (m.firm k) θ p)) ∂m.μ :=
      MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ by ring)
    rw [hsub_val, hsub, hmul_c]; ring
  have hphi_symm : m.phiMat p l k = m.phiMat p k l :=
    congr_fun (congr_fun (m.phiMat_transpose p) k) l
  have hlam_inv_id : (fun t ↦ m.lambdaDiag (Function.update p l t) k)⁻¹ (p l) =
      (m.lambdaDiag p k)⁻¹ := by simp [Function.update_eq_self]
  by_cases hkl : k = l
  · subst hkl
    simp only [↓reduceIte, hchi_int, hG_eq, xiMat_apply, hlam_inv_id]
    field_simp [hlam]; ring
  · by_cases hfl : m.firm k = m.firm l
    · simp only [hkl, Ne.symm hkl, hfl, ↓reduceIte, hG_eq, xiMat_apply, hphi_symm, hlam_inv_id]
      field_simp [hlam]; ring
    · simp only [hkl, hfl, ↓reduceIte, hG_eq, xiMat_apply, hlam_inv_id]
      field_simp [hlam]; ring

/-- Sufficient condition for `HasSecondLeibnizCondition` when consumer reservation prices satisfy
`m.ςStar ≤ m.ς θ` almost everywhere and the unguarded second-order exponential kernels are locally
dominated on `(0, ς_*)`. -/
theorem HasSecondLeibnizCondition.of_ςStar_le
    (h1 : ∀ j : Fin J, ∀ᵐ θ ∂m.μ, m.ςStar ≤ m.ς θ ∧
      ContDiffOn ℝ 2 (m.w j θ) {q : ℝ | 0 < q ∧ ENNReal.ofReal q < m.ςStar})
    (h2 : ∀ j : Fin J, ∀ p : ℝ, 0 < p → ENNReal.ofReal p < m.ςStar →
      ∃ (φ : Θ → ℝ) (δ : ℝ), 0 < δ ∧ MeasureTheory.Integrable φ m.μ ∧ (∀ θ, 0 ≤ φ θ) ∧
        ∀ᵐ θ ∂m.μ, ∀ q : ℝ, 0 < q → ENNReal.ofReal q < m.ςStar → |q - p| < δ →
          |deriv (deriv (m.w j θ)) q + (deriv (m.w j θ) q) ^ 2| *
            Real.exp (m.w j θ q + m.v j θ - m.ϑ θ) ≤ φ θ)
    (h3 : ∀ j k : Fin J, ∀ p p' : ℝ, 0 < p → ENNReal.ofReal p < m.ςStar →
      0 < p' → ENNReal.ofReal p' < m.ςStar →
      ∃ (φ : Θ → ℝ) (δ : ℝ), 0 < δ ∧ MeasureTheory.Integrable φ m.μ ∧ (∀ θ, 0 ≤ φ θ) ∧
        ∀ᵐ θ ∂m.μ, ∀ q q' : ℝ, 0 < q → ENNReal.ofReal q < m.ςStar →
          0 < q' → ENNReal.ofReal q' < m.ςStar → |q - p| < δ → |q' - p'| < δ →
          |deriv (m.w j θ) q| * Real.exp (m.w j θ q + m.v j θ - m.ϑ θ) *
            Real.exp (m.w k θ q' + m.v k θ - m.ϑ θ) * |deriv (m.w k θ) q'| ≤ φ θ) :
    m.HasSecondLeibnizCondition := by
  rw [m.hasSecondLeibnizCondition_def]
  refine ⟨fun j ↦ ?_, fun j p hp0 hpς ↦ ?_, fun j k p p' hp0 hpς hp0' hpς' ↦ ?_⟩
  · filter_upwards [h1 j, m.ae_le_ςStar] with θ ⟨hge, hw⟩ hle
    have hς_eq : m.ς θ = m.ςStar := le_antisymm hle hge
    have hS : IsOpen {q : ℝ | 0 < q ∧ ENNReal.ofReal q < m.ςStar} := m.isOpen_priceInterval_ςStar
    have hd1_cd : ContDiffOn ℝ 1 (deriv (m.w j θ)) {q | 0 < q ∧ ENNReal.ofReal q < m.ςStar} :=
      hw.deriv_of_isOpen hS (by norm_num)
    have hd1 : ContinuousOn (deriv (m.w j θ)) {q | 0 < q ∧ ENNReal.ofReal q < m.ςStar} :=
      hd1_cd.continuousOn
    have hd2 : ContinuousOn (deriv (deriv (m.w j θ)))
        {q | 0 < q ∧ ENNReal.ofReal q < m.ςStar} :=
      hd1_cd.continuousOn_deriv_of_isOpen hS le_rfl
    have hexp : ContinuousOn (fun q ↦ Real.exp (m.w j θ q + m.v j θ - m.ϑ θ))
        {q | 0 < q ∧ ENNReal.ofReal q < m.ςStar} :=
      Real.continuous_exp.comp_continuousOn
        ((hw.continuousOn.add continuousOn_const).sub continuousOn_const)
    refine ⟨by simpa [hς_eq] using hw, ?_, ?_⟩
    · refine ((continuous_abs.comp_continuousOn (hd2.add (hd1.pow 2))).mul hexp).congr ?_
      intro q hq; simp [m.psi2DiagDom_of_lt (hς_eq ▸ hq.2)]
    · refine ((continuous_abs.comp_continuousOn hd1).mul hexp).congr ?_
      intro q hq; simp [m.psi1ExpDom_of_lt (hς_eq ▸ hq.2)]
  · obtain ⟨φ, δ, hδ, hφ_int, hφ_nn, hb⟩ := h2 j p hp0 hpς
    refine ⟨φ, δ, hδ, hφ_int, hφ_nn, hb.mono fun θ hθ q hq0 hqς hqp ↦ ?_⟩
    by_cases hlt : ENNReal.ofReal q < m.ς θ
    · rw [m.psi2DiagDom_of_lt hlt]; exact hθ q hq0 hqς hqp
    · rw [m.psi2DiagDom_of_le (not_lt.mp hlt)]; exact hφ_nn θ
  · obtain ⟨φ, δ, hδ, hφ_int, hφ_nn, hb⟩ := h3 j k p p' hp0 hpς hp0' hpς'
    refine ⟨φ, δ, hδ, hφ_int, hφ_nn, hb.mono fun θ hθ q q' hq0 hqς hq0' hqς' hqp hqp' ↦ ?_⟩
    by_cases hlt : ENNReal.ofReal q < m.ς θ ∧ ENNReal.ofReal q' < m.ς θ
    · rw [m.psi1ExpDom_of_lt hlt.1, m.psi1ExpDom_of_lt hlt.2]
      calc |deriv (m.w j θ) q| * Real.exp (m.w j θ q + m.v j θ - m.ϑ θ) *
            (|deriv (m.w k θ) q'| * Real.exp (m.w k θ q' + m.v k θ - m.ϑ θ))
          = |deriv (m.w j θ) q| * Real.exp (m.w j θ q + m.v j θ - m.ϑ θ) *
              Real.exp (m.w k θ q' + m.v k θ - m.ϑ θ) * |deriv (m.w k θ) q'| := by ring
        _ ≤ φ θ := hθ q q' hq0 hqς hq0' hqς' hqp hqp'
    · rw [not_and_or] at hlt
      rcases hlt with hq | hq'
      · rw [m.psi1ExpDom_of_le (not_lt.mp hq), zero_mul]; exact hφ_nn θ
      · rw [m.psi1ExpDom_of_le (not_lt.mp hq'), mul_zero]; exact hφ_nn θ

end MarkupJacobians

end MixedLogitModel

section ConcreteWitness

open MixedLogitModel

/-- Verification that the concrete `twoFirmLinearLogit` model satisfies `HasSecondLeibnizCondition`.
-/
theorem twoFirmLinearLogit_hasSecondLeibnizCondition :
    twoFirmLinearLogit.HasSecondLeibnizCondition := by
  have hderiv1 : ∀ (j : Fin 2) (θ : Unit) (q : ℝ),
      deriv (twoFirmLinearLogit.w j θ) q = -1 := fun j θ q ↦ by
    change deriv (fun x : ℝ ↦ -x) q = -1; exact (hasDerivAt_neg q).deriv
  have hderiv2 : ∀ (j : Fin 2) (θ : Unit) (q : ℝ),
      deriv (deriv (twoFirmLinearLogit.w j θ)) q = 0 := fun j θ q ↦ by
    rw [show deriv (twoFirmLinearLogit.w j θ) = fun _ ↦ (-1 : ℝ) from funext (hderiv1 j θ)]
    exact deriv_const q (-1)
  refine HasSecondLeibnizCondition.of_ςStar_le
    (fun j ↦ Filter.Eventually.of_forall fun θ ↦ ⟨by simp [twoFirmLinearLogit_def],
      (contDiff_neg : ContDiff ℝ 2 (fun x : ℝ ↦ -x)).contDiffOn⟩)
    (fun j _ _ _ ↦ ⟨fun _ ↦ 1, 1, zero_lt_one, MeasureTheory.integrable_const _,
      fun _ ↦ zero_le_one, Filter.Eventually.of_forall fun θ q hq _ _ ↦ ?_⟩)
    (fun j k _ _ _ _ _ _ ↦ ⟨fun _ ↦ 1, 1, zero_lt_one, MeasureTheory.integrable_const _,
      fun _ ↦ zero_le_one, Filter.Eventually.of_forall fun θ q q' hq _ hq' _ _ _ ↦ ?_⟩)
  · rw [hderiv1, hderiv2]
    simpa [twoFirmLinearLogit_def] using Real.exp_le_one_iff.mpr (neg_nonpos.mpr hq.le)
  · rw [hderiv1, hderiv1]
    simpa [twoFirmLinearLogit_def] using mul_le_mul
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hq.le))
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hq'.le)) (Real.exp_pos _).le zero_le_one

private lemma integrable_exp_linear_blpMeasure {K : ℕ} (mφ : ℝ) (vφ : ℝ≥0)
    (mβ : Fin K → ℝ) (vβ : Fin K → ℝ≥0) (m0 : ℝ) (v0 : ℝ≥0) (a : Fin K → ℝ) (c : ℝ) :
    MeasureTheory.Integrable
      (fun θ : ℝ × (Fin K → ℝ) × ℝ ↦ Real.exp (dotProduct θ.2.1 a + c * θ.2.2))
      (blpMeasure K mφ vφ mβ vβ m0 v0) := by
  have hpi : MeasureTheory.Integrable (fun β : Fin K → ℝ ↦ Real.exp (dotProduct β a))
      (MeasureTheory.Measure.pi fun i ↦ ProbabilityTheory.gaussianReal (mβ i) (vβ i)) := by
    have hprod := MeasureTheory.Integrable.fintype_prod_dep
      (μ := fun i : Fin K ↦ ProbabilityTheory.gaussianReal (mβ i) (vβ i))
      (f := fun i (y : ℝ) ↦ Real.exp (a i * y))
      (fun i ↦ ProbabilityTheory.integrable_exp_mul_gaussianReal (a i))
    refine hprod.congr (Filter.Eventually.of_forall fun β ↦ ?_)
    dsimp only; rw [← Real.exp_sum]
    exact congrArg Real.exp (Finset.sum_congr rfl fun i _ ↦ mul_comm (a i) (β i))
  have hg0 : MeasureTheory.Integrable (fun β0 : ℝ ↦ Real.exp (c * β0))
      (ProbabilityTheory.gaussianReal m0 v0) :=
    ProbabilityTheory.integrable_exp_mul_gaussianReal c
  have h23 : MeasureTheory.Integrable
      (fun z : (Fin K → ℝ) × ℝ ↦ Real.exp (dotProduct z.1 a + c * z.2))
      ((MeasureTheory.Measure.pi fun i ↦ ProbabilityTheory.gaussianReal (mβ i) (vβ i)).prod
        (ProbabilityTheory.gaussianReal m0 v0)) := by
    refine (hpi.mul_prod hg0).congr (Filter.Eventually.of_forall fun z ↦ ?_)
    exact (Real.exp_add _ _).symm
  rw [blpMeasure_def]
  exact ((MeasureTheory.integrable_const (1 : ℝ)).mul_prod h23).congr
    (Filter.Eventually.of_forall fun θ ↦ one_mul _)

private lemma blpModel_dom_eq {J F K : ℕ} (firm : Fin J → Fin F) (cost : Fin J → ℝ)
    (hcost : ∀ j, 0 ≤ cost j) (x : Fin J → Fin K → ℝ) {α : ℝ} (hα : 2 < α) (mφ : ℝ) (vφ : ℝ≥0)
    (mβ : Fin K → ℝ) (vβ : Fin K → ℝ≥0) (m0 : ℝ) (v0 : ℝ≥0) (j : Fin J)
    {θ : ℝ × (Fin K → ℝ) × ℝ} (hθ : 0 < θ.1) (q : ℝ) :
    (blpModel firm cost hcost x α mφ vφ mβ vβ m0 v0).psi2DiagDom j θ q =
      (α ^ 2 - α) / θ.1 ^ 2 * (max 0 ((θ.1 - q) / θ.1)) ^ (α - 2) *
        Real.exp (dotProduct θ.2.1 (x j) - θ.2.2) ∧
    (blpModel firm cost hcost x α mφ vφ mβ vβ m0 v0).psi1ExpDom j θ q =
      α / θ.1 * (max 0 ((θ.1 - q) / θ.1)) ^ (α - 1) *
        Real.exp (dotProduct θ.2.1 (x j) - θ.2.2) := by
  let m := blpModel firm cost hcost x α mφ vφ mβ vβ m0 v0
  have hα0 : 0 < α := by linarith
  have hα1 : 0 < α - 1 := by linarith
  have hα2 : 0 < α - 2 := by linarith
  have hα2_sub : 0 < α ^ 2 - α := by nlinarith
  by_cases hq_lt : q < θ.1
  · have hsub : 0 < θ.1 - q := sub_pos.mpr hq_lt
    have hu_pos : 0 < (θ.1 - q) / θ.1 := div_pos hsub hθ
    have hmax : max 0 ((θ.1 - q) / θ.1) = (θ.1 - q) / θ.1 := max_eq_right hu_pos.le
    have hς_lt : ENNReal.ofReal q < m.ς θ := (ENNReal.ofReal_lt_ofReal_iff hθ).mpr hq_lt
    have hhd1 : ∀ y : ℝ, y < θ.1 → HasDerivAt (m.w j θ) (-(α / (θ.1 - y))) y := fun y hy ↦ by
      have h1 : HasDerivAt (fun z : ℝ ↦ θ.1 - z) (-1) y := by
        simpa using (hasDerivAt_const y θ.1).fun_sub (hasDerivAt_id y)
      have h2 := (h1.log (sub_pos.mpr hy).ne').const_mul α
      change HasDerivAt (m.w j θ) (α * (-1 / (θ.1 - y))) y at h2
      exact h2.congr_deriv (by ring)
    have hdw1 : deriv (m.w j θ) q = -(α / (θ.1 - q)) := (hhd1 q hq_lt).deriv
    have hdw2 : deriv (deriv (m.w j θ)) q = -(α / (θ.1 - q) ^ 2) := by
      have h1 : HasDerivAt (fun y : ℝ ↦ θ.1 - y) (-1) q := by
        simpa using (hasDerivAt_const q θ.1).fun_sub (hasDerivAt_id q)
      have h2 := (h1.inv hsub.ne').const_mul (-α)
      have hev : deriv (m.w j θ) =ᶠ[𝓝 q] fun y ↦ -α * (θ.1 - y)⁻¹ := by
        filter_upwards [isOpen_Iio.mem_nhds hq_lt] with y hy
        rw [(hhd1 y hy).deriv]; ring
      exact ((h2.congr_of_eventuallyEq hev).congr_deriv (by ring)).deriv
    have hexp : Real.exp (m.w j θ q + m.v j θ - m.ϑ θ) =
        ((θ.1 - q) / θ.1) ^ α * Real.exp (dotProduct θ.2.1 (x j) - θ.2.2) := by
      change Real.exp (α * Real.log (θ.1 - q) + dotProduct θ.2.1 (x j) -
        (α * Real.log θ.1 + θ.2.2)) = _
      have hlog : α * Real.log (θ.1 - q) + dotProduct θ.2.1 (x j) - (α * Real.log θ.1 + θ.2.2) =
          Real.log ((θ.1 - q) / θ.1) * α + (dotProduct θ.2.1 (x j) - θ.2.2) := by
        rw [Real.log_div hsub.ne' hθ.ne']; ring
      rw [hlog, Real.exp_add, ← Real.rpow_def_of_pos hu_pos α]
    have hrpow1 : ((θ.1 - q) / θ.1) ^ α =
        ((θ.1 - q) / θ.1) ^ (α - 1) * ((θ.1 - q) / θ.1) := by
      conv_lhs => rw [show α = (α - 1) + 1 by ring]
      exact Real.rpow_add_one hu_pos.ne' (α - 1)
    have hrpow2 : ((θ.1 - q) / θ.1) ^ α =
        ((θ.1 - q) / θ.1) ^ (α - 2) * ((θ.1 - q) / θ.1) ^ 2 := by
      have h1 : ((θ.1 - q) / θ.1) ^ (α - 1) =
          ((θ.1 - q) / θ.1) ^ (α - 2) * ((θ.1 - q) / θ.1) := by
        conv_lhs => rw [show α - 1 = (α - 2) + 1 by ring]
        exact Real.rpow_add_one hu_pos.ne' (α - 2)
      rw [hrpow1, h1]; ring
    constructor
    · have hsum_sq : -(α / (θ.1 - q) ^ 2) + (-(α / (θ.1 - q))) ^ 2 =
          (α ^ 2 - α) / (θ.1 - q) ^ 2 := by field_simp [hsub.ne']; ring
      rw [m.psi2DiagDom_of_lt hς_lt, hdw1, hdw2, hexp, hrpow2, hmax, hsum_sq,
        abs_of_pos (div_pos hα2_sub (sq_pos_of_pos hsub))]
      field_simp [hsub.ne', hθ.ne']
    · rw [m.psi1ExpDom_of_lt hς_lt, hdw1, hexp, hrpow1, hmax, abs_neg,
        abs_of_pos (div_pos hα0 hsub)]
      field_simp [hsub.ne', hθ.ne']
  · have hq_ge : θ.1 ≤ q := not_lt.mp hq_lt
    have hς_le : m.ς θ ≤ ENNReal.ofReal q := ENNReal.ofReal_le_ofReal hq_ge
    have hmax : max 0 ((θ.1 - q) / θ.1) = 0 :=
      max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hq_ge) hθ.le)
    refine ⟨?_, ?_⟩
    · rw [m.psi2DiagDom_of_le hς_le, hmax, Real.zero_rpow hα2.ne']; ring
    · rw [m.psi1ExpDom_of_le hς_le, hmax, Real.zero_rpow hα1.ne']; ring

/-- Verification that the heterogeneous-cutoff Berry–Levinsohn–Pakes model `blpModel` satisfies
`HasSecondLeibnizCondition` whenever `2 < α`. -/
theorem blpModel_hasSecondLeibnizCondition {J F K : ℕ} (firm : Fin J → Fin F) (cost : Fin J → ℝ)
    (hcost : ∀ j, 0 ≤ cost j) (x : Fin J → Fin K → ℝ) {α : ℝ} (hα : 2 < α) (mφ : ℝ) (vφ : ℝ≥0)
    (mβ : Fin K → ℝ) (vβ : Fin K → ℝ≥0) (m0 : ℝ) (v0 : ℝ≥0) :
    (blpModel firm cost hcost x α mφ vφ mβ vβ m0 v0).HasSecondLeibnizCondition := by
  let m := blpModel firm cost hcost x α mφ vφ mβ vβ m0 v0
  have hae : ∀ᵐ θ ∂m.μ, 0 < θ.1 :=
    TauCeti.ae_of_ae_fst (TauCeti.Probability.ae_pos_logNormalMeasure mφ vφ)
  have hα0 : 0 < α := by linarith
  have hα1 : 0 < α - 1 := by linarith
  have hα2 : 0 < α - 2 := by linarith
  have hα2_sub : 0 < α ^ 2 - α := by nlinarith
  rw [m.hasSecondLeibnizCondition_def]
  refine ⟨fun j ↦ ?_, fun j p hp0 _ ↦ ?_, fun j k p p' hp0 _ hp0' _ ↦ ?_⟩
  · filter_upwards [hae] with θ hθ
    have hς_eq : m.ς θ = ENNReal.ofReal θ.1 := rfl
    have hdom_eq : {q : ℝ | 0 < q ∧ ENNReal.ofReal q < m.ς θ} = Set.Ioo 0 θ.1 := by
      ext q; simp [hς_eq, ENNReal.ofReal_lt_ofReal_iff hθ]
    have hcd : ContDiffOn ℝ 2 (m.w j θ) {q : ℝ | 0 < q ∧ ENNReal.ofReal q < m.ς θ} := by
      rw [hdom_eq]
      have hlin : ContDiffOn ℝ 2 (fun q : ℝ ↦ θ.1 - q) (Set.Ioo 0 θ.1) :=
        (contDiff_const.sub contDiff_id).contDiffOn
      exact (hlin.log fun q hq ↦ sub_ne_zero.mpr hq.2.ne').const_smul α
    have hmax_cont : Continuous fun q : ℝ ↦ max 0 ((θ.1 - q) / θ.1) :=
      continuous_const.max ((continuous_const.sub continuous_id).div_const θ.1)
    have h2_eq : m.psi2DiagDom j θ = fun q : ℝ ↦
        (α ^ 2 - α) / θ.1 ^ 2 * (max 0 ((θ.1 - q) / θ.1)) ^ (α - 2) *
          Real.exp (dotProduct θ.2.1 (x j) - θ.2.2) :=
      funext fun q ↦ (blpModel_dom_eq firm cost hcost x hα mφ vφ mβ vβ m0 v0 j hθ q).1
    have h1_eq : m.psi1ExpDom j θ = fun q : ℝ ↦
        α / θ.1 * (max 0 ((θ.1 - q) / θ.1)) ^ (α - 1) *
          Real.exp (dotProduct θ.2.1 (x j) - θ.2.2) :=
      funext fun q ↦ (blpModel_dom_eq firm cost hcost x hα mφ vφ mβ vβ m0 v0 j hθ q).2
    refine ⟨hcd, ?_, ?_⟩
    · rw [h2_eq]
      exact ((continuous_const.mul (hmax_cont.rpow_const fun _ ↦ Or.inr hα2.le)).mul
        continuous_const).continuousOn
    · rw [h1_eq]
      exact ((continuous_const.mul (hmax_cont.rpow_const fun _ ↦ Or.inr hα1.le)).mul
        continuous_const).continuousOn
  · let C : ℝ := (α ^ 2 - α) * (2 / p) ^ 2
    have hC_nn : 0 ≤ C := mul_nonneg hα2_sub.le (sq_nonneg _)
    refine ⟨fun θ ↦ C * Real.exp (dotProduct θ.2.1 (x j) + (-1) * θ.2.2), p / 2, half_pos hp0,
      (integrable_exp_linear_blpMeasure mφ vφ mβ vβ m0 v0 (x j) (-1)).const_mul C,
      fun θ ↦ mul_nonneg hC_nn (Real.exp_pos _).le,
      hae.mono fun θ hθ q hq0 _ hqp ↦ ?_⟩
    rw [(blpModel_dom_eq firm cost hcost x hα mφ vφ mβ vβ m0 v0 j hθ q).1,
      show dotProduct θ.2.1 (x j) - θ.2.2 = dotProduct θ.2.1 (x j) + (-1) * θ.2.2 by ring]
    by_cases hq_lt : q < θ.1
    · have hq_gt : p / 2 < q := by linarith [(abs_lt.mp hqp).1]
      have hθ_gt : p / 2 < θ.1 := hq_gt.trans hq_lt
      have hinv_le : θ.1⁻¹ ≤ 2 / p := by
        have h1 := one_div_le_one_div_of_le (half_pos hp0) hθ_gt.le
        simpa [one_div, div_div_eq_mul_div] using h1
      have hrpow_le : (max 0 ((θ.1 - q) / θ.1)) ^ (α - 2) ≤ 1 :=
        Real.rpow_le_one (le_max_left _ _)
          (max_le zero_le_one ((div_le_one hθ).mpr (by linarith))) hα2.le
      have hcoef : (α ^ 2 - α) / θ.1 ^ 2 * (max 0 ((θ.1 - q) / θ.1)) ^ (α - 2) ≤ C := by
        calc (α ^ 2 - α) / θ.1 ^ 2 * (max 0 ((θ.1 - q) / θ.1)) ^ (α - 2)
            = (α ^ 2 - α) * (θ.1⁻¹) ^ 2 * (max 0 ((θ.1 - q) / θ.1)) ^ (α - 2) := by
                rw [div_eq_mul_inv, inv_pow]
          _ ≤ (α ^ 2 - α) * (2 / p) ^ 2 * 1 := by gcongr
          _ = C := mul_one C
      exact mul_le_mul_of_nonneg_right hcoef (Real.exp_pos _).le
    · have hmax : max 0 ((θ.1 - q) / θ.1) = 0 :=
        max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (not_lt.mp hq_lt)) hθ.le)
      rw [hmax, Real.zero_rpow hα2.ne', mul_zero, zero_mul]
      exact mul_nonneg hC_nn (Real.exp_pos _).le
  · let C : ℝ := α * (2 / p) * (α * (2 / p'))
    have hC_nn : 0 ≤ C := by positivity
    refine ⟨fun θ ↦ C * Real.exp (dotProduct θ.2.1 (x j + x k) + (-2) * θ.2.2),
      min (p / 2) (p' / 2), lt_min (half_pos hp0) (half_pos hp0'),
      (integrable_exp_linear_blpMeasure mφ vφ mβ vβ m0 v0 (x j + x k) (-2)).const_mul C,
      fun θ ↦ mul_nonneg hC_nn (Real.exp_pos _).le,
      hae.mono fun θ hθ q q' hq0 _ hq0' _ hqp hqp' ↦ ?_⟩
    have hbound1 : ∀ (i : Fin J) (r r₀ : ℝ), 0 < r₀ → 0 < r → |r - r₀| < r₀ / 2 →
        m.psi1ExpDom i θ r ≤ α * (2 / r₀) * Real.exp (dotProduct θ.2.1 (x i) - θ.2.2) :=
      fun i r r₀ hr₀ hr0 hrp ↦ by
        rw [(blpModel_dom_eq firm cost hcost x hα mφ vφ mβ vβ m0 v0 i hθ r).2]
        by_cases hr_lt : r < θ.1
        · have hr_gt : r₀ / 2 < r := by linarith [(abs_lt.mp hrp).1]
          have hθ_gt : r₀ / 2 < θ.1 := hr_gt.trans hr_lt
          have hinv_le : θ.1⁻¹ ≤ 2 / r₀ := by
            have h1 := one_div_le_one_div_of_le (half_pos hr₀) hθ_gt.le
            simpa [one_div, div_div_eq_mul_div] using h1
          have hrpow_le : (max 0 ((θ.1 - r) / θ.1)) ^ (α - 1) ≤ 1 :=
            Real.rpow_le_one (le_max_left _ _)
              (max_le zero_le_one ((div_le_one hθ).mpr (by linarith))) hα1.le
          have hcoef : α / θ.1 * (max 0 ((θ.1 - r) / θ.1)) ^ (α - 1) ≤ α * (2 / r₀) := by
            rw [div_eq_mul_inv]
            refine (mul_le_mul (mul_le_mul_of_nonneg_left hinv_le hα0.le) hrpow_le
              (Real.rpow_nonneg (le_max_left _ _) _) (by positivity)).trans_eq (mul_one _)
          exact mul_le_mul_of_nonneg_right hcoef (Real.exp_pos _).le
        · have hmax : max 0 ((θ.1 - r) / θ.1) = 0 :=
            max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (not_lt.mp hr_lt)) hθ.le)
          rw [hmax, Real.zero_rpow hα1.ne', mul_zero, zero_mul]
          positivity
    have hbj := hbound1 j q p hp0 hq0 (lt_of_lt_of_le hqp (min_le_left _ _))
    have hbk := hbound1 k q' p' hp0' hq0' (lt_of_lt_of_le hqp' (min_le_right _ _))
    calc m.psi1ExpDom j θ q * m.psi1ExpDom k θ q'
        ≤ (α * (2 / p) * Real.exp (dotProduct θ.2.1 (x j) - θ.2.2)) *
            (α * (2 / p') * Real.exp (dotProduct θ.2.1 (x k) - θ.2.2)) :=
          mul_le_mul hbj hbk (m.psi1ExpDom_nonneg _ _ _) (by positivity)
      _ = C * (Real.exp (dotProduct θ.2.1 (x j) - θ.2.2) *
            Real.exp (dotProduct θ.2.1 (x k) - θ.2.2)) := by dsimp [C]; ring
      _ = C * Real.exp (dotProduct θ.2.1 (x j + x k) + (-2) * θ.2.2) := by
          rw [← Real.exp_add, dotProduct_add]; ring_nf

end ConcreteWitness

end Papers.arxiv_1012_5836
end
