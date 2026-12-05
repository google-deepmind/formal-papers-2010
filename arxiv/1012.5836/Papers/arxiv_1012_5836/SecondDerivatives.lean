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

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Papers.arxiv_1012_5836.ProfitsAndDerivatives

/-!
# Second-Order Derivatives, Leibniz Rules, and Profit Hessians

Second-order derivative theory for mixed-logit choice probabilities, combined profit gradients,
firm-level profit Hessians, and second-order Jacobian carriers for the BLP ($\eta$) and $\zeta$
markup maps, together with the second-order Leibniz differentiation rule for heterogeneous
reservation prices (`HasSecondLeibnizCondition` and
`hasDerivAt_partialDeriv_choiceProb_secondLeibniz`). Markup Jacobian differentiability and
explicit formulas are established in `Papers/arxiv_1012_5836/MarkupJacobians.lean`.

## Main declarations
- `Papers.arxiv_1012_5836.MixedLogitModel.phiMat`, `psiMat`, `chiVec`, `chiMat`, `xiMat`,
  `intraFirmXi`, `combinedGradJac`, `profitHessFirm`, `etaJac`, `zetaJac`, `etaSecondDerivMat`:
  second-derivative integral matrices, combined-gradient Jacobian, firm profit Hessians, and
  markup Jacobians.
- `Papers.arxiv_1012_5836.MixedLogitModel.hasDerivAt_logitProb_of_mem_activeSet`,
  `hasDerivAt_deriv_w_update`, `logitProb_le_exp_sub_of_mem_activeSet`,
  `hasDerivAt_partialDeriv_logitProb`, `hasDerivAt_partialDeriv_logitProfit`:
  pointwise first and second derivatives and exponential upper bounds for conditional logit choice
  probabilities and firm profits.
- `Papers.arxiv_1012_5836.MixedLogitModel.psi2DiagDom`, `psi1ExpDom`,
  `HasSecondLeibnizCondition`, `hasSecondLeibnizCondition_def`,
  `hasDerivAt_partialDeriv_logitProb_ae`, `hasDerivAt_partialDeriv_choiceProb_secondLeibniz`,
  `continuousOn_secondPartialDeriv_choiceProb`, `integrable_deriv_w_mul_logitProb`,
  `integrable_phi_integrand`, `integrable_d2w_add_dw_sq_mul_logitProb`,
  `integrable_chi_integrand`: active-set second-order dominance kernels, second-order Leibniz rule
  conditions, differentiation under the integral, continuity of second partials, and integrability
  of second-order kernels.
- `Papers.arxiv_1012_5836.MixedLogitModel.hasDerivAt_combinedGrad_update`,
  `combinedGradJac_apply_eq`, `combinedGradJac_eq`,
  `logitProb_ae_eq_zero_of_choiceProb_eq_zero`, `xiMat_eq_zero_left_of_choiceProb_eq_zero`,
  `xiMat_eq_zero_right_of_choiceProb_eq_zero`, `psiMat_eq_zero_left_of_choiceProb_eq_zero`,
  `psiMat_eq_zero_right_of_choiceProb_eq_zero`, `zeroSecondDers_of_choiceProb_eq_zero`,
  `profitHessFirm_eq`: component and matrix formulas for the combined-gradient Jacobian, vanishing
  when `choiceProb k p = 0`, and firm profit Hessians.

## Source correspondence
- `extendednummethods.tex`, Section 3.5 (lines 561–676):
  `MixedLogitSecondDerivatives`, `SecondLeibnizRule`, `ZeroSecondDers`, `Hessians`, and the
  second-order matrix carriers `etaJac`, `zetaJac`, and `etaSecondDerivMat`.

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_1012_5836

open Filter MeasureTheory Set
open scoped ENNReal Topology Matrix ContDiff

namespace MixedLogitModel

section SecondDerivDefs

variable {Θ : Type*} [MeasurableSpace Θ] {J F : ℕ} (m : MixedLogitModel Θ J F)

/-- Second-order cross-price integral matrix $\bsym{\Phi}(\vec{p})$. -/
noncomputable def phiMat (p : Fin J → ℝ) : Matrix (Fin J) (Fin J) ℝ :=
  Matrix.of fun k l ↦ ∫ θ in m.activeSet (p k) ∩ m.activeSet (p l),
    deriv (m.w k θ) (p k) * m.logitProb k θ p * m.logitProb l θ p * deriv (m.w l θ) (p l) ∂m.μ
lemma phiMat_def (p : Fin J → ℝ) : m.phiMat p = Matrix.of fun k l ↦
    ∫ θ in m.activeSet (p k) ∩ m.activeSet (p l), deriv (m.w k θ) (p k) *
      m.logitProb k θ p * m.logitProb l θ p * deriv (m.w l θ) (p l) ∂m.μ := rfl
@[simp] lemma phiMat_apply (p : Fin J → ℝ) (k l : Fin J) : m.phiMat p k l =
    ∫ θ in m.activeSet (p k) ∩ m.activeSet (p l), deriv (m.w k θ) (p k) *
      m.logitProb k θ p * m.logitProb l θ p * deriv (m.w l θ) (p l) ∂m.μ := rfl
@[simp] lemma phiMat_transpose (p : Fin J → ℝ) : (m.phiMat p)ᵀ = m.phiMat p := by
  ext k l; rw [Matrix.transpose_apply, phiMat_apply, phiMat_apply, Set.inter_comm]
  exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ by ring)

/-- Second-order profit-weighted cross-price integral matrix $\bsym{\Psi}(\vec{p})$. -/
noncomputable def psiMat (p : Fin J → ℝ) : Matrix (Fin J) (Fin J) ℝ :=
  Matrix.of fun k l ↦ ∫ θ in m.activeSet (p k) ∩ m.activeSet (p l),
    deriv (m.w k θ) (p k) * m.logitProb k θ p * m.logitProfit (m.firm k) θ p *
      m.logitProb l θ p * deriv (m.w l θ) (p l) ∂m.μ
lemma psiMat_def (p : Fin J → ℝ) : m.psiMat p = Matrix.of fun k l ↦
    ∫ θ in m.activeSet (p k) ∩ m.activeSet (p l), deriv (m.w k θ) (p k) *
      m.logitProb k θ p * m.logitProfit (m.firm k) θ p * m.logitProb l θ p *
      deriv (m.w l θ) (p l) ∂m.μ := rfl
@[simp] lemma psiMat_apply (p : Fin J → ℝ) (k l : Fin J) : m.psiMat p k l =
    ∫ θ in m.activeSet (p k) ∩ m.activeSet (p l), deriv (m.w k θ) (p k) *
      m.logitProb k θ p * m.logitProfit (m.firm k) θ p * m.logitProb l θ p *
      deriv (m.w l θ) (p l) ∂m.μ := rfl

/-- Second-order diagonal correction vector $\bsym{\chi}(\vec{p}) \in \mathbb{R}^J$. -/
noncomputable def chiVec (p : Fin J → ℝ) : Fin J → ℝ := fun k ↦ (1 / 2 : ℝ) *
  ∫ θ in m.activeSet (p k), (deriv (deriv (m.w k θ)) (p k) + (deriv (m.w k θ) (p k)) ^ 2) *
    m.logitProb k θ p * ((p k - m.cost k) - m.logitProfit (m.firm k) θ p) ∂m.μ
lemma chiVec_def (p : Fin J → ℝ) : m.chiVec p = fun k ↦ (1 / 2 : ℝ) *
    ∫ θ in m.activeSet (p k), (deriv (deriv (m.w k θ)) (p k) + (deriv (m.w k θ) (p k)) ^ 2) *
      m.logitProb k θ p * ((p k - m.cost k) - m.logitProfit (m.firm k) θ p) ∂m.μ := rfl
@[simp] lemma chiVec_apply (p : Fin J → ℝ) (k : Fin J) : m.chiVec p k = (1 / 2 : ℝ) *
    ∫ θ in m.activeSet (p k), (deriv (deriv (m.w k θ)) (p k) + (deriv (m.w k θ) (p k)) ^ 2) *
      m.logitProb k θ p * ((p k - m.cost k) - m.logitProfit (m.firm k) θ p) ∂m.μ := rfl

/-- Diagonal matrix $\vec{X}(\vec{p}) = \mathrm{diag}(\bsym{\chi}(\vec{p}))$. -/
noncomputable def chiMat (p : Fin J → ℝ) : Matrix (Fin J) (Fin J) ℝ := Matrix.diagonal (m.chiVec p)
lemma chiMat_def (p : Fin J → ℝ) : m.chiMat p = Matrix.diagonal (m.chiVec p) := rfl
@[simp] lemma chiMat_apply (p : Fin J → ℝ) (k l : Fin J) :
    m.chiMat p k l = if k = l then m.chiVec p k else 0 := Matrix.diagonal_apply (m.chiVec p) k l
@[simp] lemma chiMat_transpose (p : Fin J → ℝ) : (m.chiMat p)ᵀ = m.chiMat p :=
  Matrix.diagonal_transpose (m.chiVec p)

/-- Second-order matrix $\bsym{\Xi}(\vec{p}) = \bsym{\Lambda}(\vec{p}) - \bsym{\Gamma}(\vec{p})
- \mathrm{diag}(\vec{p} - \vec{c})\bsym{\Phi}(\vec{p}) + \vec{X}(\vec{p})$. -/
noncomputable def xiMat (p : Fin J → ℝ) : Matrix (Fin J) (Fin J) ℝ :=
  m.lambdaMat p - m.gammaMat p - Matrix.diagonal (p - m.cost) * m.phiMat p + m.chiMat p
lemma xiMat_def (p : Fin J → ℝ) : m.xiMat p =
    m.lambdaMat p - m.gammaMat p - Matrix.diagonal (p - m.cost) * m.phiMat p + m.chiMat p := rfl
@[simp] lemma xiMat_apply (p : Fin J → ℝ) (k l : Fin J) : m.xiMat p k l =
    (if k = l then m.lambdaDiag p k else 0) - m.gammaMat p k l -
      (p k - m.cost k) * m.phiMat p k l + (if k = l then m.chiVec p k else 0) := by
  simp [xiMat_def, Matrix.diagonal_mul]

/-- Intra-firm restriction $\tilde{\bsym{\Xi}}(\vec{p})$. -/
noncomputable def intraFirmXi (p : Fin J → ℝ) : Matrix (Fin J) (Fin J) ℝ :=
  Matrix.of fun k l ↦ if m.firm k = m.firm l then m.xiMat p k l else 0
lemma intraFirmXi_def (p : Fin J → ℝ) : m.intraFirmXi p =
    Matrix.of fun k l ↦ if m.firm k = m.firm l then m.xiMat p k l else 0 := rfl
@[simp] lemma intraFirmXi_apply (p : Fin J → ℝ) (k l : Fin J) :
    m.intraFirmXi p k l = if m.firm k = m.firm l then m.xiMat p k l else 0 := rfl
lemma intraFirmXi_apply_of_eq {p : Fin J → ℝ} {k l : Fin J} (h : m.firm k = m.firm l) :
    m.intraFirmXi p k l = m.xiMat p k l := by simp [h]
lemma intraFirmXi_apply_of_ne {p : Fin J → ℝ} {k l : Fin J} (h : m.firm k ≠ m.firm l) :
    m.intraFirmXi p k l = 0 := by simp [h]
@[simp] lemma firmBlock_intraFirmXi (f : Fin F) (p : Fin J → ℝ) :
    m.firmBlock f (m.intraFirmXi p) = m.firmBlock f (m.xiMat p) := by
  ext j k; simp [j.2, k.2]

/-- Jacobian matrix $(D\tilde{\nabla}\hat{\pi})(\vec{p})$ of the combined profit gradient. -/
noncomputable def combinedGradJac (p : Fin J → ℝ) : Matrix (Fin J) (Fin J) ℝ :=
  Matrix.of fun k l ↦ partialDeriv (fun q ↦ m.combinedGrad q k) l p
lemma combinedGradJac_def (p : Fin J → ℝ) : m.combinedGradJac p =
    Matrix.of fun k l ↦ partialDeriv (fun q ↦ m.combinedGrad q k) l p := rfl
@[simp] lemma combinedGradJac_apply (p : Fin J → ℝ) (k l : Fin J) :
    m.combinedGradJac p k l = partialDeriv (fun q ↦ m.combinedGrad q k) l p := rfl

/-- Firm-level profit Hessian $(D_f \nabla_f \hat{\pi}_f)(\vec{p})$ for firm `f`. -/
noncomputable def profitHessFirm (f : Fin F) (p : Fin J → ℝ) :
    Matrix {j : Fin J // m.firm j = f} {j : Fin J // m.firm j = f} ℝ :=
  m.firmBlock f (m.combinedGradJac p)
lemma profitHessFirm_def (f : Fin F) (p : Fin J → ℝ) :
    m.profitHessFirm f p = m.firmBlock f (m.combinedGradJac p) := rfl
@[simp] lemma profitHessFirm_apply (f : Fin F) (p : Fin J → ℝ)
    (j k : {i : Fin J // m.firm i = f}) :
    m.profitHessFirm f p j k = partialDeriv (fun q ↦ m.combinedGrad q j.1) k.1 p := rfl

/-- Jacobian matrix $(D\bsym{\eta})(\vec{p})$ of the BLP markup map. -/
noncomputable def etaJac (p : Fin J → ℝ) : Matrix (Fin J) (Fin J) ℝ :=
  Matrix.of fun k l ↦ partialDeriv (fun q ↦ m.etaMap q k) l p
lemma etaJac_def (p : Fin J → ℝ) :
    m.etaJac p = Matrix.of fun k l ↦ partialDeriv (fun q ↦ m.etaMap q k) l p := rfl
@[simp] lemma etaJac_apply (p : Fin J → ℝ) (k l : Fin J) :
    m.etaJac p k l = partialDeriv (fun q ↦ m.etaMap q k) l p := rfl

/-- Jacobian matrix $(D\bsym{\zeta})(\vec{p})$ of the $\zeta$-markup map. -/
noncomputable def zetaJac (p : Fin J → ℝ) : Matrix (Fin J) (Fin J) ℝ :=
  Matrix.of fun k l ↦ partialDeriv (fun q ↦ m.zetaMap q k) l p
lemma zetaJac_def (p : Fin J → ℝ) :
    m.zetaJac p = Matrix.of fun k l ↦ partialDeriv (fun q ↦ m.zetaMap q k) l p := rfl
@[simp] lemma zetaJac_apply (p : Fin J → ℝ) (k l : Fin J) :
    m.zetaJac p k l = partialDeriv (fun q ↦ m.zetaMap q k) l p := rfl

/-- Second-derivative contraction matrix $\vec{A}(\vec{p})$ with `(k, l)` entry
$\sum_{j : f(j) = f(k)} (D_l D_k P_j)(\vec{p}) \eta_j(\vec{p})$. -/
noncomputable def etaSecondDerivMat (p : Fin J → ℝ) : Matrix (Fin J) (Fin J) ℝ :=
  Matrix.of fun k l ↦ ∑ j : Fin J,
    if m.firm j = m.firm k then
      partialDeriv (fun q ↦ partialDeriv (m.choiceProb j) k q) l p * m.etaMap p j
    else 0
lemma etaSecondDerivMat_def (p : Fin J → ℝ) : m.etaSecondDerivMat p = Matrix.of fun k l ↦
    ∑ j : Fin J, if m.firm j = m.firm k then
      partialDeriv (fun q ↦ partialDeriv (m.choiceProb j) k q) l p * m.etaMap p j else 0 := rfl
@[simp] lemma etaSecondDerivMat_apply (p : Fin J → ℝ) (k l : Fin J) :
    m.etaSecondDerivMat p k l = ∑ j : Fin J, if m.firm j = m.firm k then
      partialDeriv (fun q ↦ partialDeriv (m.choiceProb j) k q) l p * m.etaMap p j else 0 := rfl

end SecondDerivDefs

section PointwiseLogitDerivatives

variable {Θ : Type*} [MeasurableSpace Θ] {J F : ℕ} (m : MixedLogitModel Θ J F)

private lemma isOpen_priceInterval_ςStar :
    IsOpen {q : ℝ | 0 < q ∧ ENNReal.ofReal q < m.ςStar} :=
  isOpen_priceInterval m.ςStar

private lemma isOpen_activeSet_price (θ : Θ) : IsOpen {q : ℝ | ENNReal.ofReal q < m.ς θ} :=
  isOpen_Iio.preimage ENNReal.continuous_ofReal

private lemma nhds_update_mem_priceDomain {p : Fin J → ℝ} (hp : p ∈ m.priceDomain) (l : Fin J) :
    {t : ℝ | Function.update p l t ∈ m.priceDomain} ∈ 𝓝 (p l) := by
  filter_upwards [m.isOpen_priceInterval_ςStar.mem_nhds ((m.mem_priceDomain_iff.mp hp) l)] with t ht
  exact m.mem_priceDomain_update hp l ht.1 ht.2

private lemma denom_update_eq (θ : Θ) (p : Fin J → ℝ) (k : Fin J) (t : ℝ) :
    m.denom θ (Function.update p k t) =
      (Real.exp (m.ϑ θ) + ∑ i ∈ Finset.univ.erase k, m.expUtil i θ (p i)) + m.expUtil k θ t := by
  rw [denom_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ k), Function.update_self]
  have hsum : (∑ i ∈ Finset.univ.erase k, m.expUtil i θ (Function.update p k t i)) =
      ∑ i ∈ Finset.univ.erase k, m.expUtil i θ (p i) :=
    Finset.sum_congr rfl fun i hi ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [hsum]; ring

private lemma hasDerivAt_expUtil_of_mem_activeSet {k : Fin J} {θ : Θ} {t w' : ℝ}
    (hθ : θ ∈ m.activeSet t) (hw : HasDerivAt (m.w k θ) w' t) :
    HasDerivAt (fun r ↦ m.expUtil k θ r) (w' * m.expUtil k θ t) t := by
  have hmem : t ∈ {r : ℝ | ENNReal.ofReal r < m.ς θ} := m.mem_activeSet_iff.mp hθ
  have hev : (fun r ↦ m.expUtil k θ r) =ᶠ[𝓝 t] fun r ↦ Real.exp (m.w k θ r + m.v k θ) := by
    filter_upwards [(m.isOpen_activeSet_price θ).mem_nhds hmem] with r hr
    exact m.expUtil_of_lt hr
  have hd := (hw.add_const (m.v k θ)).exp
  rw [mul_comm, ← m.expUtil_of_lt hmem] at hd
  exact hd.congr_of_eventuallyEq hev

/-- Pointwise coordinate derivative of `m.logitProb j θ` at `p` when `θ ∈ m.activeSet (p k)`. -/
theorem hasDerivAt_logitProb_of_mem_activeSet {j k : Fin J} {θ : Θ} {p : Fin J → ℝ}
    {w' : ℝ} (hθ : θ ∈ m.activeSet (p k)) (hw : HasDerivAt (m.w k θ) w' (p k)) :
    HasDerivAt (fun t ↦ m.logitProb j θ (Function.update p k t))
      (w' * m.logitProb k θ p * ((if j = k then (1 : ℝ) else 0) - m.logitProb j θ p)) (p k) := by
  have hE := m.hasDerivAt_expUtil_of_mem_activeSet hθ hw
  have hD : HasDerivAt (fun t ↦ m.denom θ (Function.update p k t))
      (w' * m.expUtil k θ (p k)) (p k) := by
    have hconst := hasDerivAt_const (p k)
      (Real.exp (m.ϑ θ) + ∑ i ∈ Finset.univ.erase k, m.expUtil i θ (p i))
    simpa [zero_add] using (hconst.fun_add hE).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ m.denom_update_eq θ p k t)
  have hDpos : m.denom θ p ≠ 0 := (m.denom_pos θ p).ne'
  have hDupd : m.denom θ (Function.update p k (p k)) = m.denom θ p := by
    rw [Function.update_eq_self]
  by_cases hjk : j = k
  · subst hjk; have hq := hE.fun_div hD (by rw [hDupd]; exact hDpos)
    have hcongr : (fun t ↦ m.logitProb j θ (Function.update p j t)) =
        fun t ↦ m.expUtil j θ t / m.denom θ (Function.update p j t) := by
      ext t; simp [logitProb_def]
    rw [hcongr]; convert hq using 1
    rw [hDupd, logitProb_def]; simp only [↓reduceIte]; field_simp [hDpos]
  · have hq := (hasDerivAt_const (p k) (m.expUtil j θ (p j))).fun_div hD
      (by rw [hDupd]; exact hDpos)
    have hcongr : (fun t ↦ m.logitProb j θ (Function.update p k t)) =
        fun t ↦ m.expUtil j θ (p j) / m.denom θ (Function.update p k t) := by
      ext t; simp [logitProb_def, Function.update_of_ne hjk]
    rw [hcongr]; convert hq using 1
    rw [hDupd, logitProb_def, logitProb_def, ite_eq_right hjk]; field_simp [hDpos]; ring

private lemma partialDeriv_logitProb_eq_of_mem_activeSet {j k : Fin J} {θ : Θ}
    {p : Fin J → ℝ} (hθ : θ ∈ m.activeSet (p k)) (hw : DifferentiableAt ℝ (m.w k θ) (p k)) :
    partialDeriv (m.logitProb j θ) k p = deriv (m.w k θ) (p k) * m.logitProb k θ p *
      ((if j = k then (1 : ℝ) else 0) - m.logitProb j θ p) := by
  rw [partialDeriv_def]; exact (m.hasDerivAt_logitProb_of_mem_activeSet hθ hw.hasDerivAt).deriv

private lemma eventually_active_and_diff_update {k l : Fin J} {θ : Θ} {p : Fin J → ℝ}
    (hθ : θ ∈ m.activeSet (p k)) (hwk : ContDiffAt ℝ 2 (m.w k θ) (p k)) :
    ∀ᶠ t in 𝓝 (p l), θ ∈ m.activeSet (Function.update p l t k) ∧
      DifferentiableAt ℝ (m.w k θ) (Function.update p l t k) := by
  by_cases hkl : l = k
  · subst hkl
    have hdiff_ev : ∀ᶠ t in 𝓝 (p l), DifferentiableAt ℝ (m.w l θ) t :=
      (hwk.eventually (by norm_num)).mono fun t ht ↦ ht.differentiableAt (by norm_num)
    have hact_ev : ∀ᶠ t in 𝓝 (p l), θ ∈ m.activeSet t :=
      (m.isOpen_activeSet_price θ).mem_nhds (m.mem_activeSet_iff.mp hθ)
    filter_upwards [hdiff_ev, hact_ev] with t hdt hat; simpa using ⟨hat, hdt⟩
  · have hdk : DifferentiableAt ℝ (m.w k θ) (p k) := hwk.differentiableAt (by norm_num)
    exact Filter.Eventually.of_forall fun t ↦
      ⟨by simpa [Function.update_of_ne (Ne.symm hkl)] using hθ,
       by simpa [Function.update_of_ne (Ne.symm hkl)] using hdk⟩

/-- Coordinate derivative of `t ↦ deriv (m.w k θ) (Function.update p l t k)` when `m.w k θ` is
`C^2` at `p k`. -/
theorem hasDerivAt_deriv_w_update {k l : Fin J} {θ : Θ} {p : Fin J → ℝ}
    (hwk : ContDiffAt ℝ 2 (m.w k θ) (p k)) :
    HasDerivAt (fun t ↦ deriv (m.w k θ) (Function.update p l t k))
      (if k = l then deriv (deriv (m.w k θ)) (p k) else 0) (p l) := by
  by_cases hkl : k = l
  · subst hkl
    have hd := ((hwk.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasDerivAt
    simpa [Function.update_self] using hd
  · simpa [hkl, Function.update_of_ne hkl] using hasDerivAt_const (p l) (deriv (m.w k θ) (p k))

/-- Pointwise second derivative of the conditional logit choice probability
`(D_l D_k P_j^L)(θ, p)` on `θ ∈ m.activeSet (p k) ∩ m.activeSet (p l)` when `m.w k θ` and
`m.w l θ` are `C^2` at `p k` and `p l` respectively. -/
theorem hasDerivAt_partialDeriv_logitProb {j k l : Fin J} {θ : Θ} {p : Fin J → ℝ}
    (hθ : θ ∈ m.activeSet (p k) ∩ m.activeSet (p l))
    (hwk : ContDiffAt ℝ 2 (m.w k θ) (p k)) (hwl : ContDiffAt ℝ 2 (m.w l θ) (p l)) :
    HasDerivAt (fun t ↦ partialDeriv (m.logitProb j θ) k (Function.update p l t))
      ((if k = l then
          (deriv (deriv (m.w k θ)) (p k) + (deriv (m.w k θ) (p k)) ^ 2) *
            m.logitProb k θ p * ((if j = k then (1 : ℝ) else 0) - m.logitProb j θ p)
        else 0) +
        deriv (m.w k θ) (p k) * m.logitProb k θ p * m.logitProb l θ p * deriv (m.w l θ) (p l) *
          (2 * m.logitProb j θ p - (if j = k then (1 : ℝ) else 0) -
            (if j = l then (1 : ℝ) else 0))) (p l) := by
  have hev_formula :
      (fun t ↦ partialDeriv (m.logitProb j θ) k (Function.update p l t)) =ᶠ[𝓝 (p l)]
        fun t ↦ deriv (m.w k θ) (Function.update p l t k) *
          m.logitProb k θ (Function.update p l t) *
          ((if j = k then (1 : ℝ) else 0) - m.logitProb j θ (Function.update p l t)) := by
    filter_upwards [m.eventually_active_and_diff_update (l := l) hθ.1 hwk] with t ⟨hat, hdt⟩
    exact m.partialDeriv_logitProb_eq_of_mem_activeSet hat hdt
  have h1 := m.hasDerivAt_deriv_w_update (l := l) (p := p) hwk
  have hwl_diff : DifferentiableAt ℝ (m.w l θ) (p l) := hwl.differentiableAt (by norm_num)
  have h2 := m.hasDerivAt_logitProb_of_mem_activeSet (j := k) hθ.2 hwl_diff.hasDerivAt
  have h3 := (hasDerivAt_const (p l) (if j = k then (1 : ℝ) else 0)).fun_sub
    (m.hasDerivAt_logitProb_of_mem_activeSet (j := j) hθ.2 hwl_diff.hasDerivAt)
  refine (((h1.fun_mul h2).fun_mul h3).congr_of_eventuallyEq hev_formula).congr_deriv ?_
  simp only [Function.update_eq_self, zero_sub]
  by_cases hkl : k = l <;> by_cases hjk : j = k <;> by_cases hjl : j = l <;>
    simp only [hkl, hjk, hjl, ↓reduceIte] <;> ring

private lemma hasDerivAt_logitProfit_of_mem_activeSet {f : Fin F} {k : Fin J} {θ : Θ}
    {p : Fin J → ℝ} {w' : ℝ} (hθ : θ ∈ m.activeSet (p k))
    (hw : HasDerivAt (m.w k θ) w' (p k)) :
    HasDerivAt (fun t ↦ m.logitProfit f θ (Function.update p k t))
      (w' * m.logitProb k θ p *
          ((if m.firm k = f then p k - m.cost k else 0) - m.logitProfit f θ p) +
        if m.firm k = f then m.logitProb k θ p else 0) (p k) := by
  have hterm : ∀ j : Fin J, HasDerivAt
      (fun t ↦ if m.firm j = f then
        m.logitProb j θ (Function.update p k t) * (Function.update p k t j - m.cost j) else 0)
      (if m.firm j = f then
        (w' * m.logitProb k θ p * ((if j = k then (1 : ℝ) else 0) - m.logitProb j θ p)) *
          (p j - m.cost j) + m.logitProb j θ p * (if j = k then (1 : ℝ) else 0)
      else 0) (p k) := fun j ↦ by
    by_cases hfj : m.firm j = f
    · simp only [hfj, ↓reduceIte]
      have hP := m.hasDerivAt_logitProb_of_mem_activeSet (j := j) hθ hw
      have hpj : HasDerivAt (fun t ↦ Function.update p k t j - m.cost j)
          (if j = k then (1 : ℝ) else 0) (p k) := by
        by_cases hjk : j = k
        · subst hjk; simpa using (hasDerivAt_id (p j)).sub_const (m.cost j)
        · simpa [hjk, Function.update_of_ne hjk] using hasDerivAt_const (p k) (p j - m.cost j)
      simpa [Function.update_eq_self] using hP.fun_mul hpj
    · simp only [hfj, ↓reduceIte]; exact hasDerivAt_const (p k) 0
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ hterm j
  have hcongr : (fun t ↦ m.logitProfit f θ (Function.update p k t)) = fun t ↦ ∑ j : Fin J,
      if m.firm j = f then
        m.logitProb j θ (Function.update p k t) * (Function.update p k t j - m.cost j)
      else 0 := by ext t; exact m.logitProfit_def f θ (Function.update p k t)
  rw [hcongr]; refine hsum.congr_deriv ?_
  have hs1 : (∑ j : Fin J,
      (if m.firm j = f then (if j = k then (1 : ℝ) else 0) * (p j - m.cost j) else 0)) =
      if m.firm k = f then p k - m.cost k else 0 := by
    rw [Finset.sum_eq_single k] <;> simp +contextual
  have hs2 : (∑ j : Fin J,
      (if m.firm j = f then m.logitProb j θ p * (if j = k then (1 : ℝ) else 0) else 0)) =
      if m.firm k = f then m.logitProb k θ p else 0 := by
    rw [Finset.sum_eq_single k] <;> simp +contextual
  rw [← hs1, ← hs2, logitProfit_def, ← Finset.sum_sub_distrib, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring

private lemma partialDeriv_logitProfit_eq_of_mem_activeSet {k : Fin J} {θ : Θ}
    {p : Fin J → ℝ} (hθ : θ ∈ m.activeSet (p k)) (hw : DifferentiableAt ℝ (m.w k θ) (p k)) :
    partialDeriv (m.logitProfit (m.firm k) θ) k p =
      deriv (m.w k θ) (p k) * m.logitProb k θ p *
          ((p k - m.cost k) - m.logitProfit (m.firm k) θ p) + m.logitProb k θ p := by
  rw [partialDeriv_def]
  simpa using (m.hasDerivAt_logitProfit_of_mem_activeSet (f := m.firm k) hθ hw.hasDerivAt).deriv

/-- Pointwise second derivative of the conditional logit firm profit
`(D_l D_k \hat{\pi}_{f(k)}^L)(θ, p)` on `θ ∈ m.activeSet (p k) ∩ m.activeSet (p l)` when
`m.w k θ` and `m.w l θ` are `C^2` at `p k` and `p l` respectively. -/
theorem hasDerivAt_partialDeriv_logitProfit {k l : Fin J} {θ : Θ} {p : Fin J → ℝ}
    (hθ : θ ∈ m.activeSet (p k) ∩ m.activeSet (p l))
    (hwk : ContDiffAt ℝ 2 (m.w k θ) (p k)) (hwl : ContDiffAt ℝ 2 (m.w l θ) (p l)) :
    HasDerivAt (fun t ↦ partialDeriv (m.logitProfit (m.firm k) θ) k (Function.update p l t))
      ((if k = l then
          2 * deriv (m.w k θ) (p k) * m.logitProb k θ p +
            (deriv (deriv (m.w k θ)) (p k) + (deriv (m.w k θ) (p k)) ^ 2) *
              m.logitProb k θ p * ((p k - m.cost k) - m.logitProfit (m.firm k) θ p)
        else 0) -
        m.logitProb k θ p * m.logitProb l θ p * deriv (m.w l θ) (p l) -
        (if m.firm k = m.firm l then
          m.logitProb l θ p * m.logitProb k θ p * deriv (m.w k θ) (p k) else 0) -
        (p k - m.cost k) * deriv (m.w k θ) (p k) * m.logitProb k θ p * m.logitProb l θ p *
          deriv (m.w l θ) (p l) -
        (if m.firm k = m.firm l then
          (p l - m.cost l) * deriv (m.w l θ) (p l) * m.logitProb l θ p * m.logitProb k θ p *
            deriv (m.w k θ) (p k) else 0) +
        2 * deriv (m.w k θ) (p k) * m.logitProb k θ p * m.logitProfit (m.firm k) θ p *
          m.logitProb l θ p * deriv (m.w l θ) (p l)) (p l) := by
  have hev :
      (fun t ↦ partialDeriv (m.logitProfit (m.firm k) θ) k (Function.update p l t)) =ᶠ[𝓝 (p l)]
        fun t ↦ deriv (m.w k θ) (Function.update p l t k) *
          m.logitProb k θ (Function.update p l t) *
          ((Function.update p l t k - m.cost k) -
            m.logitProfit (m.firm k) θ (Function.update p l t)) +
          m.logitProb k θ (Function.update p l t) := by
    filter_upwards [m.eventually_active_and_diff_update (l := l) hθ.1 hwk] with t ⟨hat, hdt⟩
    exact m.partialDeriv_logitProfit_eq_of_mem_activeSet hat hdt
  have h1 := m.hasDerivAt_deriv_w_update (l := l) (p := p) hwk
  have hwl_diff : DifferentiableAt ℝ (m.w l θ) (p l) := hwl.differentiableAt (by norm_num)
  have h2 := m.hasDerivAt_logitProb_of_mem_activeSet (j := k) hθ.2 hwl_diff.hasDerivAt
  have hk_coord : HasDerivAt (fun t ↦ Function.update p l t k - m.cost k)
      (if k = l then (1 : ℝ) else 0) (p l) := by
    by_cases hkl : k = l
    · subst hkl; simpa using (hasDerivAt_id (p k)).sub_const (m.cost k)
    · simpa [hkl, Function.update_of_ne hkl] using hasDerivAt_const (p l) (p k - m.cost k)
  have hpi := m.hasDerivAt_logitProfit_of_mem_activeSet (f := m.firm k) (k := l)
    hθ.2 hwl_diff.hasDerivAt
  refine ((((h1.fun_mul h2).fun_mul (hk_coord.fun_sub hpi)).fun_add h2).congr_of_eventuallyEq
    hev).congr_deriv ?_
  simp only [Function.update_eq_self]
  by_cases hkl : k = l
  · subst hkl; simp only [↓reduceIte]; ring
  · by_cases hfl : m.firm k = m.firm l
    · simp only [ite_eq_right hkl, ite_eq_left hfl, ite_eq_left hfl.symm]; ring
    · have hfl' : m.firm l ≠ m.firm k := fun h ↦ hfl h.symm
      simp only [ite_eq_right hkl, ite_eq_right hfl, ite_eq_right hfl']; ring

/-- Exponential upper bound `m.logitProb i θ q ≤ exp(w_i(θ, q_i) + v_i(θ) - ϑ(θ))` when
`θ ∈ m.activeSet (q i)`. -/
theorem logitProb_le_exp_sub_of_mem_activeSet {i : Fin J} {θ : Θ} {q : Fin J → ℝ}
    (hθ : θ ∈ m.activeSet (q i)) :
    m.logitProb i θ q ≤ Real.exp (m.w i θ (q i) + m.v i θ - m.ϑ θ) := by
  rw [logitProb_def, m.expUtil_of_lt (m.mem_activeSet_iff.mp hθ), Real.exp_sub]
  exact div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.exp_pos _) (m.exp_ϑ_le_denom θ q)

/-- Second-order diagonal Leibniz dominance kernel on the consumer's active set. -/
noncomputable def psi2DiagDom (j : Fin J) (θ : Θ) (q : ℝ) : ℝ :=
  @ite ℝ (ENNReal.ofReal q < m.ς θ) (Classical.propDecidable _)
    (|deriv (deriv (m.w j θ)) q + (deriv (m.w j θ) q) ^ 2| *
      Real.exp (m.w j θ q + m.v j θ - m.ϑ θ)) 0
lemma psi2DiagDom_def (j : Fin J) (θ : Θ) (q : ℝ) :
    m.psi2DiagDom j θ q = @ite ℝ (ENNReal.ofReal q < m.ς θ) (Classical.propDecidable _)
      (|deriv (deriv (m.w j θ)) q + (deriv (m.w j θ) q) ^ 2| *
        Real.exp (m.w j θ q + m.v j θ - m.ϑ θ)) 0 := rfl
lemma psi2DiagDom_of_lt {j : Fin J} {θ : Θ} {q : ℝ} (h : ENNReal.ofReal q < m.ς θ) :
    m.psi2DiagDom j θ q = |deriv (deriv (m.w j θ)) q + (deriv (m.w j θ) q) ^ 2| *
      Real.exp (m.w j θ q + m.v j θ - m.ϑ θ) := by simp only [psi2DiagDom_def, h, ↓reduceIte]
@[simp] lemma psi2DiagDom_of_le {j : Fin J} {θ : Θ} {q : ℝ} (h : m.ς θ ≤ ENNReal.ofReal q) :
    m.psi2DiagDom j θ q = 0 := by simp only [psi2DiagDom_def, not_lt.mpr h, ↓reduceIte]
lemma psi2DiagDom_nonneg (j : Fin J) (θ : Θ) (q : ℝ) : 0 ≤ m.psi2DiagDom j θ q := by
  by_cases h : ENNReal.ofReal q < m.ς θ
  · rw [m.psi2DiagDom_of_lt h]; exact mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
  · rw [m.psi2DiagDom_of_le (not_lt.mp h)]

/-- First-order exponential Leibniz dominance factor on the consumer's active set. -/
noncomputable def psi1ExpDom (j : Fin J) (θ : Θ) (q : ℝ) : ℝ :=
  @ite ℝ (ENNReal.ofReal q < m.ς θ) (Classical.propDecidable _)
    (|deriv (m.w j θ) q| * Real.exp (m.w j θ q + m.v j θ - m.ϑ θ)) 0
lemma psi1ExpDom_def (j : Fin J) (θ : Θ) (q : ℝ) :
    m.psi1ExpDom j θ q = @ite ℝ (ENNReal.ofReal q < m.ς θ) (Classical.propDecidable _)
      (|deriv (m.w j θ) q| * Real.exp (m.w j θ q + m.v j θ - m.ϑ θ)) 0 := rfl
lemma psi1ExpDom_of_lt {j : Fin J} {θ : Θ} {q : ℝ} (h : ENNReal.ofReal q < m.ς θ) :
    m.psi1ExpDom j θ q = |deriv (m.w j θ) q| * Real.exp (m.w j θ q + m.v j θ - m.ϑ θ) := by
  simp only [psi1ExpDom_def, h, ↓reduceIte]
@[simp] lemma psi1ExpDom_of_le {j : Fin J} {θ : Θ} {q : ℝ} (h : m.ς θ ≤ ENNReal.ofReal q) :
    m.psi1ExpDom j θ q = 0 := by simp only [psi1ExpDom_def, not_lt.mpr h, ↓reduceIte]
lemma psi1ExpDom_nonneg (j : Fin J) (θ : Θ) (q : ℝ) : 0 ≤ m.psi1ExpDom j θ q := by
  by_cases h : ENNReal.ofReal q < m.ς θ
  · rw [m.psi1ExpDom_of_lt h]; exact mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
  · rw [m.psi1ExpDom_of_le (not_lt.mp h)]

/-- Second-order Leibniz rule condition for general heterogeneous reservation prices `ς(θ)`:
(i) for every product `j` and `μ`-a.e. `θ`, `m.w j θ` is `C^2` on `(0, ς(θ))` and the active-set
dominance kernels `m.psi2DiagDom j θ` and `m.psi1ExpDom j θ` are continuous on `(0, ς_*)`;
(ii) around every `p ∈ (0, ς_*)`, `m.psi2DiagDom j θ` is locally uniformly `μ`-integrable;
(iii) around every `(p, p') ∈ (0, ς_*)^2`, `m.psi1ExpDom j θ q * m.psi1ExpDom k θ q'` is locally
uniformly `μ`-integrable. -/
def HasSecondLeibnizCondition : Prop :=
  (∀ j : Fin J, ∀ᵐ θ ∂m.μ,
    ContDiffOn ℝ 2 (m.w j θ) {q : ℝ | 0 < q ∧ ENNReal.ofReal q < m.ς θ} ∧
    ContinuousOn (m.psi2DiagDom j θ) {q : ℝ | 0 < q ∧ ENNReal.ofReal q < m.ςStar} ∧
    ContinuousOn (m.psi1ExpDom j θ) {q : ℝ | 0 < q ∧ ENNReal.ofReal q < m.ςStar}) ∧
  (∀ j : Fin J, ∀ p : ℝ, 0 < p → ENNReal.ofReal p < m.ςStar →
    ∃ (φ : Θ → ℝ) (δ : ℝ), 0 < δ ∧ MeasureTheory.Integrable φ m.μ ∧ (∀ θ, 0 ≤ φ θ) ∧
      ∀ᵐ θ ∂m.μ, ∀ q : ℝ, 0 < q → ENNReal.ofReal q < m.ςStar → |q - p| < δ →
        m.psi2DiagDom j θ q ≤ φ θ) ∧
  (∀ j k : Fin J, ∀ p p' : ℝ, 0 < p → ENNReal.ofReal p < m.ςStar →
    0 < p' → ENNReal.ofReal p' < m.ςStar →
    ∃ (φ : Θ → ℝ) (δ : ℝ), 0 < δ ∧ MeasureTheory.Integrable φ m.μ ∧ (∀ θ, 0 ≤ φ θ) ∧
      ∀ᵐ θ ∂m.μ, ∀ q q' : ℝ, 0 < q → ENNReal.ofReal q < m.ςStar →
        0 < q' → ENNReal.ofReal q' < m.ςStar → |q - p| < δ → |q' - p'| < δ →
        m.psi1ExpDom j θ q * m.psi1ExpDom k θ q' ≤ φ θ)

lemma hasSecondLeibnizCondition_def :
    m.HasSecondLeibnizCondition ↔
      (∀ j : Fin J, ∀ᵐ θ ∂m.μ,
        ContDiffOn ℝ 2 (m.w j θ) {q : ℝ | 0 < q ∧ ENNReal.ofReal q < m.ς θ} ∧
        ContinuousOn (m.psi2DiagDom j θ) {q : ℝ | 0 < q ∧ ENNReal.ofReal q < m.ςStar} ∧
        ContinuousOn (m.psi1ExpDom j θ) {q : ℝ | 0 < q ∧ ENNReal.ofReal q < m.ςStar}) ∧
      (∀ j : Fin J, ∀ p : ℝ, 0 < p → ENNReal.ofReal p < m.ςStar →
        ∃ (φ : Θ → ℝ) (δ : ℝ), 0 < δ ∧ MeasureTheory.Integrable φ m.μ ∧ (∀ θ, 0 ≤ φ θ) ∧
          ∀ᵐ θ ∂m.μ, ∀ q : ℝ, 0 < q → ENNReal.ofReal q < m.ςStar → |q - p| < δ →
            m.psi2DiagDom j θ q ≤ φ θ) ∧
      (∀ j k : Fin J, ∀ p p' : ℝ, 0 < p → ENNReal.ofReal p < m.ςStar →
        0 < p' → ENNReal.ofReal p' < m.ςStar →
        ∃ (φ : Θ → ℝ) (δ : ℝ), 0 < δ ∧ MeasureTheory.Integrable φ m.μ ∧ (∀ θ, 0 ≤ φ θ) ∧
          ∀ᵐ θ ∂m.μ, ∀ q q' : ℝ, 0 < q → ENNReal.ofReal q < m.ςStar →
            0 < q' → ENNReal.ofReal q' < m.ςStar → |q - p| < δ → |q' - p'| < δ →
            m.psi1ExpDom j θ q * m.psi1ExpDom k θ q' ≤ φ θ) := Iff.rfl

private noncomputable def secondLogitDerivExpr (j k l : Fin J) (q : Fin J → ℝ) (θ : Θ) : ℝ :=
  (if k = l then
    (deriv (deriv (m.w k θ)) (q k) + (deriv (m.w k θ) (q k)) ^ 2) *
      m.logitProb k θ q * ((if j = k then (1 : ℝ) else 0) - m.logitProb j θ q) else 0) +
  deriv (m.w k θ) (q k) * m.logitProb k θ q * m.logitProb l θ q * deriv (m.w l θ) (q l) *
    (2 * m.logitProb j θ q - (if j = k then (1 : ℝ) else 0) - (if j = l then (1 : ℝ) else 0))

private lemma secondLogitDerivExpr_eq_zero_of_notMem {j k l : Fin J} {q : Fin J → ℝ} {θ : Θ}
    (h : θ ∉ m.activeSet (q k) ∨ θ ∉ m.activeSet (q l)) :
    m.secondLogitDerivExpr j k l q θ = 0 := by
  rcases h with hk | hl
  · simp [secondLogitDerivExpr, m.logitProb_eq_zero_of_notMem_activeSet hk]
  · by_cases hkl : k = l
    · subst hkl; simp [secondLogitDerivExpr, m.logitProb_eq_zero_of_notMem_activeSet hl]
    · simp [secondLogitDerivExpr, hkl, m.logitProb_eq_zero_of_notMem_activeSet hl]

private lemma norm_secondLogitDerivExpr_le (j k l : Fin J) (q : Fin J → ℝ) (θ : Θ) :
    ‖m.secondLogitDerivExpr j k l q θ‖ ≤
      (if k = l then m.psi2DiagDom k θ (q k) else 0) +
      2 * (m.psi1ExpDom k θ (q k) * m.psi1ExpDom l θ (q l)) := by
  by_cases hact : θ ∈ m.activeSet (q k) ∧ θ ∈ m.activeSet (q l)
  · rcases hact with ⟨hk, hl⟩
    rw [secondLogitDerivExpr, Real.norm_eq_abs, m.psi1ExpDom_of_lt (m.mem_activeSet_iff.mp hk),
      m.psi1ExpDom_of_lt (m.mem_activeSet_iff.mp hl)]
    have hP1 : |(if j = k then (1 : ℝ) else 0) - m.logitProb j θ q| ≤ 1 := by
      have h0 := m.logitProb_nonneg j θ q; have h1 := m.logitProb_le_one j θ q
      rw [abs_le]; split_ifs <;> constructor <;> linarith
    have hP2 : |2 * m.logitProb j θ q - (if j = k then (1 : ℝ) else 0) -
        (if j = l then (1 : ℝ) else 0)| ≤ 2 := by
      have h0 := m.logitProb_nonneg j θ q; have h1 := m.logitProb_le_one j θ q
      rw [abs_le]; split_ifs <;> constructor <;> linarith
    have hPk := m.logitProb_le_exp_sub_of_mem_activeSet hk
    have hPl := m.logitProb_le_exp_sub_of_mem_activeSet hl
    have hterm1 : |if k = l then (deriv (deriv (m.w k θ)) (q k) + (deriv (m.w k θ) (q k)) ^ 2) *
        m.logitProb k θ q * ((if j = k then (1 : ℝ) else 0) - m.logitProb j θ q) else 0| ≤
        if k = l then m.psi2DiagDom k θ (q k) else 0 := by
      by_cases hkl : k = l
      · subst hkl; rw [m.psi2DiagDom_of_lt (m.mem_activeSet_iff.mp hk)]
        simp only [↓reduceIte, abs_mul, abs_of_nonneg (m.logitProb_nonneg k θ q)]
        calc |deriv (deriv (m.w k θ)) (q k) + deriv (m.w k θ) (q k) ^ 2| * m.logitProb k θ q *
              |(if j = k then (1 : ℝ) else 0) - m.logitProb j θ q|
            ≤ |deriv (deriv (m.w k θ)) (q k) + deriv (m.w k θ) (q k) ^ 2| *
                Real.exp (m.w k θ (q k) + m.v k θ - m.ϑ θ) * 1 :=
              mul_le_mul (mul_le_mul_of_nonneg_left hPk (abs_nonneg _)) hP1 (abs_nonneg _)
                (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)
          _ = _ := mul_one _
      · simp [hkl]
    have hterm2 : |deriv (m.w k θ) (q k) * m.logitProb k θ q * m.logitProb l θ q *
        deriv (m.w l θ) (q l) * (2 * m.logitProb j θ q - (if j = k then (1 : ℝ) else 0) -
          (if j = l then (1 : ℝ) else 0))| ≤
        2 * ((|deriv (m.w k θ) (q k)| * Real.exp (m.w k θ (q k) + m.v k θ - m.ϑ θ)) *
          (|deriv (m.w l θ) (q l)| * Real.exp (m.w l θ (q l) + m.v l θ - m.ϑ θ))) := by
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (m.logitProb_nonneg k θ q),
        abs_of_nonneg (m.logitProb_nonneg l θ q)]
      have h0k := m.logitProb_nonneg k θ q; have h0l := m.logitProb_nonneg l θ q
      calc |deriv (m.w k θ) (q k)| * m.logitProb k θ q * m.logitProb l θ q *
            |deriv (m.w l θ) (q l)| * |2 * m.logitProb j θ q - (if j = k then (1 : ℝ) else 0) -
              (if j = l then (1 : ℝ) else 0)|
          ≤ |deriv (m.w k θ) (q k)| * Real.exp (m.w k θ (q k) + m.v k θ - m.ϑ θ) *
              Real.exp (m.w l θ (q l) + m.v l θ - m.ϑ θ) * |deriv (m.w l θ) (q l)| * 2 := by gcongr
        _ = _ := by ring
    exact (abs_add_le _ _).trans (add_le_add hterm1 hterm2)
  · rw [not_and_or] at hact
    rw [m.secondLogitDerivExpr_eq_zero_of_notMem hact, norm_zero]
    have h1 : 0 ≤ if k = l then m.psi2DiagDom k θ (q k) else 0 := by
      by_cases hkl : k = l <;> simp [hkl, m.psi2DiagDom_nonneg]
    exact add_nonneg h1
      (mul_nonneg zero_le_two (mul_nonneg (m.psi1ExpDom_nonneg _ _ _) (m.psi1ExpDom_nonneg _ _ _)))

end PointwiseLogitDerivatives

section SecondOrderLeibniz

variable {Θ : Type*} [MeasurableSpace Θ] {J F : ℕ} {m : MixedLogitModel Θ J F}

private lemma aestronglyMeasurable_partialDeriv_of_ae (m : MixedLogitModel Θ J F)
    {f : Θ → (Fin J → ℝ) → ℝ} {p : Fin J → ℝ} {k : Fin J} {U : Set ℝ} (hU : U ∈ 𝓝 (p k))
    (hmeas : ∀ t ∈ U, MeasureTheory.AEStronglyMeasurable
      (fun θ ↦ f θ (Function.update p k t)) m.μ)
    (hdiff : ∀ᵐ θ ∂m.μ, DifferentiableAt ℝ (fun t ↦ f θ (Function.update p k t)) (p k)) :
    MeasureTheory.AEStronglyMeasurable (fun θ ↦ partialDeriv (f θ) k p) m.μ := by
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hseq_mem : ∀ n : ℕ, p k + ((n + N + 1 : ℕ) : ℝ)⁻¹ ∈ U := fun n ↦ hδ (by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Real.norm_of_nonneg (by positivity)]
    have hn_pos : (0 : ℝ) < (n + N + 1 : ℕ) := by positivity
    have hgt : 1 / δ < (n + N + 1 : ℕ) :=
      lt_of_lt_of_le hN (by exact_mod_cast (by omega : N ≤ n + N + 1))
    have hmul : 1 < δ * (n + N + 1 : ℕ) := by
      calc (1 : ℝ) = δ * (1 / δ) := by field_simp [hδ_pos.ne']
        _ < δ * (n + N + 1 : ℕ) := mul_lt_mul_of_pos_left hgt hδ_pos
    exact (inv_lt_iff_one_lt_mul₀ hn_pos).mpr (by linarith))
  have hmeas_seq : ∀ n : ℕ, MeasureTheory.AEStronglyMeasurable
      (fun θ ↦ ((n + N + 1 : ℕ) : ℝ) *
        (f θ (Function.update p k (p k + ((n + N + 1 : ℕ) : ℝ)⁻¹)) - f θ p)) m.μ := fun n ↦
    ((hmeas _ (hseq_mem n)).sub
      (by simpa [Function.update_eq_self] using hmeas _ (mem_of_mem_nhds hU))).const_mul _
  have htend_inv : Filter.Tendsto (fun n : ℕ ↦ ((n + N + 1 : ℕ) : ℝ)⁻¹)
      Filter.atTop (𝓝[>] (0 : ℝ)) := by
    refine tendsto_inv_atTop_nhdsGT_zero.comp ?_
    have hcast : (fun n : ℕ ↦ ((n + N + 1 : ℕ) : ℝ)) = fun n : ℕ ↦ (n : ℝ) + ((N + 1 : ℕ) : ℝ) :=
      funext fun n ↦ by push_cast; ring
    rw [hcast]; exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hlim : ∀ᵐ θ ∂m.μ, Filter.Tendsto
      (fun n : ℕ ↦ ((n + N + 1 : ℕ) : ℝ) *
        (f θ (Function.update p k (p k + ((n + N + 1 : ℕ) : ℝ)⁻¹)) - f θ p))
      Filter.atTop (𝓝 (partialDeriv (f θ) k p)) :=
    hdiff.mono fun θ hθ ↦ (hθ.hasDerivAt.tendsto_slope_zero_right.comp htend_inv).congr fun n ↦ by
      simp only [Function.comp_apply, Function.update_eq_self, smul_eq_mul, inv_inv]
  exact aestronglyMeasurable_of_tendsto_ae Filter.atTop hmeas_seq hlim

private lemma logitDerivFormula_update_eq_of_le (m : MixedLogitModel Θ J F)
    {j k l : Fin J} {θ : Θ} {p : Fin J → ℝ} {t : ℝ}
    (hpl : m.ς θ ≤ ENNReal.ofReal (p l)) (ht : m.ς θ ≤ ENNReal.ofReal t) :
    m.logitDerivFormula j k θ (Function.update p l t) = m.logitDerivFormula j k θ p := by
  have hexp : ∀ i : Fin J, m.expUtil i θ (Function.update p l t i) = m.expUtil i θ (p i) :=
    fun i ↦ by
      by_cases hil : i = l
      · subst hil; simp [m.expUtil_of_le ht, m.expUtil_of_le hpl]
      · simp [Function.update_of_ne hil]
  have hden : m.denom θ (Function.update p l t) = m.denom θ p := by simp only [denom_def, hexp]
  have hprob : ∀ i : Fin J, m.logitProb i θ (Function.update p l t) = m.logitProb i θ p :=
    fun i ↦ by simp only [logitProb_def, hexp, hden]
  by_cases hkl : k = l
  · subst hkl
    have hnk1 : θ ∉ m.activeSet (Function.update p k t k) := by
      simpa [Function.update_self, m.mem_activeSet_iff] using ht
    have hnk2 : θ ∉ m.activeSet (p k) := by simpa [m.mem_activeSet_iff] using hpl
    rw [m.logitDerivFormula_of_notMem hnk1, m.logitDerivFormula_of_notMem hnk2]
  · rw [logitDerivFormula_def, logitDerivFormula_def, Function.update_of_ne hkl, hprob j, hprob k]

private noncomputable def secondDomBound (m : MixedLogitModel Θ J F)
    (k l : Fin J) (θ : Θ) (q : Fin J → ℝ) : ℝ :=
  (if k = l then m.psi2DiagDom k θ (q k) else 0) +
    2 * (m.psi1ExpDom k θ (q k) * m.psi1ExpDom l θ (q l))

private lemma continuousAt_secondDomBound (m : MixedLogitModel Θ J F)
    {k l : Fin J} {θ : Θ} {p : Fin J → ℝ} (hp : p ∈ m.priceDomain)
    (h2k : ContinuousOn (m.psi2DiagDom k θ) {q | 0 < q ∧ ENNReal.ofReal q < m.ςStar})
    (h1k : ContinuousOn (m.psi1ExpDom k θ) {q | 0 < q ∧ ENNReal.ofReal q < m.ςStar})
    (h1l : ContinuousOn (m.psi1ExpDom l θ) {q | 0 < q ∧ ENNReal.ofReal q < m.ςStar}) :
    ContinuousAt (m.secondDomBound k l θ) p := by
  have hpk := (m.mem_priceDomain_iff.mp hp) k; have hpl := (m.mem_priceDomain_iff.mp hp) l
  have h1 : ContinuousAt
      (fun q : Fin J → ℝ ↦ if k = l then m.psi2DiagDom k θ (q k) else 0) p := by
    by_cases hkl : k = l
    · subst hkl; simp only [↓reduceIte]
      exact ContinuousAt.comp (f := fun q : Fin J → ℝ ↦ q k)
        (h2k.continuousAt (m.isOpen_priceInterval_ςStar.mem_nhds hpk))
        (continuous_apply k).continuousAt
    · simp only [hkl, ↓reduceIte]; exact continuousAt_const
  have hck : ContinuousAt (fun q : Fin J → ℝ ↦ m.psi1ExpDom k θ (q k)) p :=
    ContinuousAt.comp (f := fun q : Fin J → ℝ ↦ q k)
      (h1k.continuousAt (m.isOpen_priceInterval_ςStar.mem_nhds hpk))
      (continuous_apply k).continuousAt
  have hcl : ContinuousAt (fun q : Fin J → ℝ ↦ m.psi1ExpDom l θ (q l)) p :=
    ContinuousAt.comp (f := fun q : Fin J → ℝ ↦ q l)
      (h1l.continuousAt (m.isOpen_priceInterval_ςStar.mem_nhds hpl))
      (continuous_apply l).continuousAt
  exact h1.add (continuousAt_const.mul (hck.mul hcl))

private lemma secondDomBound_eq_zero_of_le (m : MixedLogitModel Θ J F)
    {k l : Fin J} {θ : Θ} {p : Fin J → ℝ}
    (h : m.ς θ ≤ ENNReal.ofReal (p k) ∨ m.ς θ ≤ ENNReal.ofReal (p l)) :
    m.secondDomBound k l θ p = 0 := by
  rcases eq_or_ne k l with rfl | hkl
  · rcases h with hle | hle <;> simp [secondDomBound, hle]
  · rcases h with hle | hle <;> simp [secondDomBound, hkl, hle]

private lemma continuous_update_coord (p : Fin J → ℝ) (l : Fin J) :
    Continuous fun y : ℝ ↦ Function.update p l y :=
  continuous_pi fun i ↦ by
    by_cases hil : i = l
    · subst hil; simpa only [Function.update_self] using continuous_id'
    · simpa only [Function.update_of_ne hil] using continuous_const

/-- Pointwise second coordinate derivative of `m.logitProb j θ` across `m.priceDomain`, valid for
`μ`-almost every `θ` under `IsMixedLogitUtility`, `HasLeibnizRuleCondition`, and
`HasSecondLeibnizCondition`. -/
theorem hasDerivAt_partialDeriv_logitProb_ae
    (hm : m.IsMixedLogitUtility) (hl : m.HasLeibnizRuleCondition)
    (hl2 : m.HasSecondLeibnizCondition) (j k l : Fin J) :
    ∀ᵐ θ ∂m.μ, ∀ p ∈ m.priceDomain,
      HasDerivAt (fun t ↦ partialDeriv (m.logitProb j θ) k (Function.update p l t))
        ((if k = l then
            (deriv (deriv (m.w k θ)) (p k) + (deriv (m.w k θ) (p k)) ^ 2) *
              m.logitProb k θ p * ((if j = k then (1 : ℝ) else 0) - m.logitProb j θ p)
          else 0) +
          deriv (m.w k θ) (p k) * m.logitProb k θ p * m.logitProb l θ p * deriv (m.w l θ) (p l) *
            (2 * m.logitProb j θ p - (if j = k then (1 : ℝ) else 0) -
              (if j = l then (1 : ℝ) else 0))) (p l) := by
  filter_upwards [m.partialDeriv_logitProb_eq_formula_ae hm hl j k,
    m.continuousOn_logitDerivFormula_ae hm hl j k, m.ae_le_ςStar,
    Filter.eventually_all.mpr hl2.1] with θ hpd hcont_form hς_le h2 p hp
  change HasDerivAt (fun t ↦ partialDeriv (m.logitProb j θ) k (Function.update p l t))
    (m.secondLogitDerivExpr j k l p θ) (p l)
  have hpk := (m.mem_priceDomain_iff.mp hp) k; have hpl := (m.mem_priceDomain_iff.mp hp) l
  have hev_pd : (fun t ↦ partialDeriv (m.logitProb j θ) k (Function.update p l t)) =ᶠ[𝓝 (p l)]
      fun t ↦ m.logitDerivFormula j k θ (Function.update p l t) := by
    filter_upwards [m.nhds_update_mem_priceDomain hp l] with t ht; exact hpd _ ht
  by_cases hk_act : k = l ∨ θ ∈ m.activeSet (p k)
  · have hcase_lt : ∀ x : ℝ, 0 < x → ENNReal.ofReal x < m.ς θ →
        HasDerivAt (fun t ↦ m.logitDerivFormula j k θ (Function.update p l t))
          (m.secondLogitDerivExpr j k l (Function.update p l x) θ) x := fun x hx0 hx_lt ↦ by
      set q := Function.update p l x
      have hql_eq : q l = x := Function.update_self l x p
      have hql_act : θ ∈ m.activeSet (q l) := by simpa [hql_eq, m.mem_activeSet_iff] using hx_lt
      have hqk_int : q k ∈ {r : ℝ | 0 < r ∧ ENNReal.ofReal r < m.ς θ} := by
        rcases hk_act with rfl | hpk_act
        · simpa [hql_eq] using ⟨hx0, hx_lt⟩
        · by_cases hkl : k = l
          · subst hkl; simpa [hql_eq] using ⟨hx0, hx_lt⟩
          · simpa [q, Function.update_of_ne hkl] using ⟨hpk.1, m.mem_activeSet_iff.mp hpk_act⟩
      have hS := isOpen_priceInterval (m.ς θ)
      have hd := m.hasDerivAt_partialDeriv_logitProb (j := j)
        ⟨m.mem_activeSet_iff.mpr hqk_int.2, hql_act⟩
        ((h2 k).1.contDiffAt (hS.mem_nhds hqk_int))
        ((h2 l).1.contDiffAt (hS.mem_nhds (by simpa [hql_eq] using ⟨hx0, hx_lt⟩)))
      have hfn : (fun r ↦ m.logitDerivFormula j k θ (Function.update p l r)) =ᶠ[𝓝 (q l)]
          fun r ↦ partialDeriv (m.logitProb j θ) k (Function.update q l r) := by
        rw [hql_eq]
        filter_upwards [m.isOpen_priceInterval_ςStar.mem_nhds
          ⟨hx0, lt_of_lt_of_le hx_lt hς_le⟩] with r hr
        simpa [q, Function.update_idem] using (hpd _ (m.mem_priceDomain_update hp l hr.1 hr.2)).symm
      have hd' := hd.congr_of_eventuallyEq hfn
      change HasDerivAt (fun t ↦ m.logitDerivFormula j k θ (Function.update p l t))
        (m.secondLogitDerivExpr j k l q θ) (q l) at hd'
      rwa [hql_eq] at hd'
    by_cases hlt : ENNReal.ofReal (p l) < m.ς θ
    · have hd := hcase_lt (p l) hpl.1 hlt
      rw [Function.update_eq_self] at hd
      exact hd.congr_of_eventuallyEq hev_pd
    · have hle : m.ς θ ≤ ENNReal.ofReal (p l) := not_lt.mp hlt
      have hnpl : θ ∉ m.activeSet (p l) := by simpa [m.mem_activeSet_iff] using hle
      rw [m.secondLogitDerivExpr_eq_zero_of_notMem (Or.inr hnpl)]
      refine (?_ : HasDerivAt (fun t ↦ m.logitDerivFormula j k θ (Function.update p l t)) 0
        (p l)).congr_of_eventuallyEq hev_pd
      rcases lt_or_eq_of_le hle with hgt | heq
      · have hne_top : m.ς θ ≠ ⊤ := fun htop ↦ by rw [htop] at hgt; exact hgt.not_ge le_top
        have hpl_gt : (m.ς θ).toReal < p l := by
          rw [← ENNReal.ofReal_lt_ofReal_iff hpl.1, ENNReal.ofReal_toReal hne_top]; exact hgt
        refine (hasDerivAt_const (p l) (m.logitDerivFormula j k θ p)).congr_of_eventuallyEq ?_
        filter_upwards [isOpen_Ioi.mem_nhds hpl_gt] with t ht
        exact logitDerivFormula_update_eq_of_le m (j := j) (k := k) hle
          ((ENNReal.ofReal_toReal hne_top) ▸ ENNReal.ofReal_le_ofReal ht.le)
      · let g : ℝ → ℝ := fun t ↦ m.logitDerivFormula j k θ (Function.update p l t)
        change HasDerivAt g 0 (p l); rw [hasDerivAt_iff_tendsto_slope_left_right]; constructor
        · let B : ℝ → ℝ := (m.secondDomBound k l θ) ∘ (fun c ↦ Function.update p l c)
          have hB_cont : ContinuousAt B (p l) := by
            refine ContinuousAt.comp ?_ (continuous_update_coord p l).continuousAt
            rw [Function.update_eq_self]
            exact continuousAt_secondDomBound m hp (h2 k).2.1 (h2 k).2.2 (h2 l).2.2
          have hB_zero : B (p l) = 0 := by
            simpa [B, Function.update_eq_self] using secondDomBound_eq_zero_of_le m (Or.inr hle)
          have hB_lim : Tendsto B (𝓝[<] (p l)) (nhds 0) := by
            rw [← hB_zero]; exact hB_cont.tendsto.mono_left nhdsWithin_le_nhds
          rw [Metric.tendsto_nhds]; intro ε hε
          obtain ⟨a, ha_lt, ha_mem⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' hpl.1).mp
            (hB_lim.eventually (gt_mem_nhds hε))
          filter_upwards [Ioo_mem_nhdsLT (max_lt ha_lt hpl.1)] with t ht
          have ht0 : 0 < t := lt_of_le_of_lt (le_max_right _ _) ht.1
          have hta : a < t := lt_of_le_of_lt (le_max_left _ _) ht.1
          have hcont_seg : ContinuousOn g (Set.Icc t (p l)) :=
            hcont_form.comp (continuous_update_coord p l).continuousOn fun y hy ↦
              m.mem_priceDomain_update hp l (lt_of_lt_of_le ht0 hy.1)
                ((ENNReal.ofReal_le_ofReal hy.2).trans_lt hpl.2)
          obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope g _ ht.2 hcont_seg fun x hx ↦
            hcase_lt x (lt_trans ht0 hx.1)
              (by rw [heq]; exact (ENNReal.ofReal_lt_ofReal_iff hpl.1).mpr hx.2)
          have hslope_eq : slope g (p l) t =
              m.secondLogitDerivExpr j k l (Function.update p l c) θ := by
            rw [slope_def_field, hc_eq, ← neg_sub (p l) t, ← neg_sub (g (p l)) (g t),
              neg_div_neg_eq]
          have hc_le : |m.secondLogitDerivExpr j k l (Function.update p l c) θ| ≤ B c := by
            simpa [Real.norm_eq_abs, B, secondDomBound] using
              m.norm_secondLogitDerivExpr_le j k l (Function.update p l c) θ
          rw [Real.dist_eq, sub_zero, hslope_eq]
          exact hc_le.trans_lt (ha_mem ⟨hta.trans hc_mem.1, hc_mem.2⟩)
        · refine tendsto_const_nhds.congr' ?_; filter_upwards [self_mem_nhdsWithin] with t ht
          have hgt_eq : g t = g (p l) := by
            dsimp only [g]; rw [Function.update_eq_self]
            exact logitDerivFormula_update_eq_of_le m hle
              (hle.trans (ENNReal.ofReal_le_ofReal ht.le))
          rw [slope_def_field, hgt_eq, sub_self, zero_div]
  · push Not at hk_act; rcases hk_act with ⟨hkl, hnk⟩
    rw [m.secondLogitDerivExpr_eq_zero_of_notMem (Or.inl hnk)]
    refine (hasDerivAt_const (p l) 0).congr_of_eventuallyEq ?_
    refine hev_pd.trans (Filter.Eventually.of_forall fun t ↦ ?_)
    exact m.logitDerivFormula_of_notMem (by simpa [Function.update_of_ne hkl] using hnk)

private lemma exists_dominated_ball_secondLogitDeriv
    (hl2 : m.HasSecondLeibnizCondition) {p : Fin J → ℝ} (hp : p ∈ m.priceDomain) (j k l : Fin J) :
    ∃ (bound : Θ → ℝ) (η : ℝ), 0 < η ∧ MeasureTheory.Integrable bound m.μ ∧
      Metric.ball p η ⊆ m.priceDomain ∧
      ∀ᵐ θ ∂m.μ, ∀ q ∈ Metric.ball p η, ‖m.secondLogitDerivExpr j k l q θ‖ ≤ bound θ := by
  have hpk := (m.mem_priceDomain_iff.mp hp) k; have hpl := (m.mem_priceDomain_iff.mp hp) l
  obtain ⟨φ₂, δ₂, hδ₂_pos, hφ₂_int, hφ₂_nn, hb₂⟩ := hl2.2.1 k (p k) hpk.1 hpk.2
  obtain ⟨φ₃, δ₃, hδ₃_pos, hφ₃_int, _, hb₃⟩ := hl2.2.2 k l (p k) (p l) hpk.1 hpk.2 hpl.1 hpl.2
  obtain ⟨δ₀, hδ₀_pos, hδ₀_sub⟩ := Metric.mem_nhds_iff.mp (m.isOpen_priceDomain.mem_nhds hp)
  set η : ℝ := min δ₀ (min δ₂ δ₃)
  refine ⟨fun θ ↦ φ₂ θ + 2 * φ₃ θ, η, lt_min hδ₀_pos (lt_min hδ₂_pos hδ₃_pos),
    hφ₂_int.add (hφ₃_int.const_mul 2),
    fun q hq ↦ hδ₀_sub (Metric.ball_subset_ball (min_le_left _ _) hq), ?_⟩
  filter_upwards [hb₂, hb₃] with θ h2 h3 q hq
  have hq_dom : q ∈ m.priceDomain := hδ₀_sub (Metric.ball_subset_ball (min_le_left _ _) hq)
  have hqk := (m.mem_priceDomain_iff.mp hq_dom) k; have hql := (m.mem_priceDomain_iff.mp hq_dom) l
  have hq_lt : ‖q - p‖ < η := by simpa [Metric.mem_ball, dist_eq_norm] using hq
  have hqp_lt : ‖q - p‖ < min δ₂ δ₃ := lt_of_lt_of_le hq_lt (min_le_right _ _)
  have hdk2 : |q k - p k| < δ₂ :=
    lt_of_le_of_lt (norm_le_pi_norm (q - p) k) (lt_of_lt_of_le hqp_lt (min_le_left _ _))
  have hdk3 : |q k - p k| < δ₃ :=
    lt_of_le_of_lt (norm_le_pi_norm (q - p) k) (lt_of_lt_of_le hqp_lt (min_le_right _ _))
  have hdl3 : |q l - p l| < δ₃ :=
    lt_of_le_of_lt (norm_le_pi_norm (q - p) l) (lt_of_lt_of_le hqp_lt (min_le_right _ _))
  have hnorm := m.norm_secondLogitDerivExpr_le j k l q θ
  have hbound1 : (if k = l then m.psi2DiagDom k θ (q k) else 0) ≤ φ₂ θ := by
    by_cases hkl : k = l
    · subst hkl; simp only [↓reduceIte]; exact h2 (q k) hqk.1 hqk.2 hdk2
    · simp only [hkl, ↓reduceIte]; exact hφ₂_nn θ
  linarith [h3 (q k) (q l) hqk.1 hqk.2 hql.1 hql.2 hdk3 hdl3]

private lemma aestronglyMeasurable_secondLogitDerivExpr
    (hm : m.IsMixedLogitUtility) (hl : m.HasLeibnizRuleCondition)
    (hl2 : m.HasSecondLeibnizCondition)
    {q : Fin J → ℝ} (hq : q ∈ m.priceDomain) (j k l : Fin J) :
    MeasureTheory.AEStronglyMeasurable (m.secondLogitDerivExpr j k l q) m.μ := by
  have hU := m.nhds_update_mem_priceDomain hq l
  have hae := hasDerivAt_partialDeriv_logitProb_ae hm hl hl2 j k l
  have hpd_meas := m.aestronglyMeasurable_partialDeriv_of_ae hU
    (fun t ht ↦ m.aestronglyMeasurable_partialDeriv_logitProb hm hl ht j k)
    (hae.mono fun θ hθ ↦ (hθ q hq).differentiableAt)
  exact hpd_meas.congr (hae.mono fun θ hθ ↦ (hθ q hq).deriv)

/-- Second-order Leibniz rule for mixed-logit choice probabilities: under
`IsMixedLogitUtility`, `HasLeibnizRuleCondition`, and `HasSecondLeibnizCondition`,
`t ↦ partialDeriv (m.choiceProb j) k (Function.update p l t)` is differentiable at `p l` for
every `p ∈ m.priceDomain`, with derivative equal to the integral of
`partialDeriv (fun q ↦ partialDeriv (m.logitProb j θ) k q) l p`. -/
theorem hasDerivAt_partialDeriv_choiceProb_secondLeibniz
    (hm : m.IsMixedLogitUtility) (hl : m.HasLeibnizRuleCondition)
    (hl2 : m.HasSecondLeibnizCondition) {p : Fin J → ℝ} (hp : p ∈ m.priceDomain)
    (j k l : Fin J) :
    HasDerivAt (fun t ↦ partialDeriv (m.choiceProb j) k (Function.update p l t))
      (∫ θ, partialDeriv (fun q ↦ partialDeriv (m.logitProb j θ) k q) l p ∂m.μ) (p l) := by
  obtain ⟨bound, η, hη_pos, hbound_int, hball_sub, hbound_ae⟩ :=
    exists_dominated_ball_secondLogitDeriv hl2 hp j k l
  set s : Set ℝ := Metric.ball (p l) η
  have hs_mem : ∀ t ∈ s, Function.update p l t ∈ m.priceDomain := fun t ht ↦ hball_sub (by
    rw [Metric.mem_ball, dist_pi_lt_iff hη_pos]
    intro i; by_cases hi : i = l
    · subst hi; simpa [s, Metric.mem_ball] using ht
    · simpa [Function.update_of_ne hi] using hη_pos)
  let F : ℝ → Θ → ℝ := fun t θ ↦ partialDeriv (m.logitProb j θ) k (Function.update p l t)
  let F' : ℝ → Θ → ℝ := fun t θ ↦ m.secondLogitDerivExpr j k l (Function.update p l t) θ
  have hF_meas : ∀ᶠ t in 𝓝 (p l), MeasureTheory.AEStronglyMeasurable (F t) m.μ := by
    filter_upwards [Metric.ball_mem_nhds (p l) hη_pos] with t ht
    exact m.aestronglyMeasurable_partialDeriv_logitProb hm hl (hs_mem t ht) j k
  have hF_int : MeasureTheory.Integrable (F (p l)) m.μ := by
    have hpk := (m.mem_priceDomain_iff.mp hp) k
    obtain ⟨φ, δ, hδ_pos, hφ_int, _, hb⟩ := (hl k).2 (p k) hpk.1 hpk.2
    refine hφ_int.mono' (by simpa [F, Function.update_eq_self] using
      m.aestronglyMeasurable_partialDeriv_logitProb hm hl hp j k) ?_
    filter_upwards [m.abs_partialDeriv_logitProb_le_psiDom_ae hm hl hp j k, hb] with θ hle hθ
    simpa [F, Function.update_eq_self] using
      hle.trans (hθ (p k) hpk.1 hpk.2 (by simpa using hδ_pos))
  have hF'_meas : MeasureTheory.AEStronglyMeasurable (F' (p l)) m.μ := by
    simpa [F', Function.update_eq_self] using
      aestronglyMeasurable_secondLogitDerivExpr hm hl hl2 hp j k l
  have hF'_bound : ∀ᵐ θ ∂m.μ, ∀ t ∈ s, ‖F' t θ‖ ≤ bound θ :=
    hbound_ae.mono fun θ hθ t ht ↦ hθ (Function.update p l t) (by
      rw [Metric.mem_ball, dist_pi_lt_iff hη_pos]
      intro i; by_cases hi : i = l
      · subst hi; simpa [s, Metric.mem_ball] using ht
      · simpa [Function.update_of_ne hi] using hη_pos)
  have hae2 := hasDerivAt_partialDeriv_logitProb_ae hm hl hl2 j k l
  have hdiff_ae : ∀ᵐ θ ∂m.μ, ∀ t ∈ s, HasDerivAt (F · θ) (F' t θ) t := by
    filter_upwards [hae2] with θ hθ t ht
    have hd := hθ (Function.update p l t) (hs_mem t ht)
    change HasDerivAt (fun r ↦ partialDeriv (m.logitProb j θ) k (Function.update p l r))
      (m.secondLogitDerivExpr j k l (Function.update p l t) θ) t
    simpa [secondLogitDerivExpr, Function.update_idem, Function.update_self] using hd
  obtain ⟨_, hderiv⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds (p l) hη_pos) hF_meas hF_int hF'_meas hF'_bound hbound_int hdiff_ae
  have heq_choice : (fun t ↦ partialDeriv (m.choiceProb j) k (Function.update p l t)) =ᶠ[𝓝 (p l)]
      fun t ↦ ∫ θ, F t θ ∂m.μ := by
    filter_upwards [Metric.ball_mem_nhds (p l) hη_pos] with t ht
    exact m.partialDeriv_choiceProb_eq_integral hm hl (hs_mem t ht) j k
  have heq_int : (∫ θ, F' (p l) θ ∂m.μ) =
      ∫ θ, partialDeriv (fun q ↦ partialDeriv (m.logitProb j θ) k q) l p ∂m.μ := by
    refine MeasureTheory.integral_congr_ae (hae2.mono fun θ hθ ↦ ?_)
    change m.secondLogitDerivExpr j k l (Function.update p l (p l)) θ =
      partialDeriv (fun q ↦ partialDeriv (m.logitProb j θ) k q) l p
    rw [Function.update_eq_self, partialDeriv_def]; exact (hθ p hp).deriv.symm
  rw [heq_int] at hderiv
  exact hderiv.congr_of_eventuallyEq heq_choice

/-- Continuity of the second partial derivatives
`q ↦ partialDeriv (fun r ↦ partialDeriv (m.choiceProb j) k r) l q` on `m.priceDomain`. -/
theorem continuousOn_secondPartialDeriv_choiceProb
    (hm : m.IsMixedLogitUtility) (hl : m.HasLeibnizRuleCondition)
    (hl2 : m.HasSecondLeibnizCondition) (j k l : Fin J) :
    ContinuousOn (fun q ↦ partialDeriv (fun r ↦ partialDeriv (m.choiceProb j) k r) l q)
      m.priceDomain := by
  intro p hp
  obtain ⟨bound, η, hη_pos, hbound_int, hball_sub, hbound_ae⟩ :=
    exists_dominated_ball_secondLogitDeriv hl2 hp j k l
  have hF_meas : ∀ᶠ q in 𝓝 p,
      MeasureTheory.AEStronglyMeasurable (m.secondLogitDerivExpr j k l q) m.μ := by
    filter_upwards [Metric.ball_mem_nhds p hη_pos] with q hq
    exact aestronglyMeasurable_secondLogitDerivExpr hm hl hl2 (hball_sub hq) j k l
  have hF_bound : ∀ᶠ q in 𝓝 p, ∀ᵐ θ ∂m.μ, ‖m.secondLogitDerivExpr j k l q θ‖ ≤ bound θ := by
    filter_upwards [Metric.ball_mem_nhds p hη_pos] with q hq
    exact hbound_ae.mono fun θ hθ ↦ hθ q hq
  have hcont_ae : ∀ᵐ θ ∂m.μ, ContinuousAt (fun q ↦ m.secondLogitDerivExpr j k l q θ) p := by
    filter_upwards [m.goodTheta_ae hm hl, Filter.eventually_all.mpr hl2.1] with
      θ ⟨_, _, hw1, _⟩ h2
    have hpk := (m.mem_priceDomain_iff.mp hp) k; have hpl := (m.mem_priceDomain_iff.mp hp) l
    by_cases hact : ENNReal.ofReal (p k) < m.ς θ ∧ ENNReal.ofReal (p l) < m.ς θ
    · have hS := isOpen_priceInterval (m.ς θ)
      have hcont_dwk : ContinuousAt (fun q : Fin J → ℝ ↦ deriv (m.w k θ) (q k)) p :=
        ContinuousAt.comp (f := fun q : Fin J → ℝ ↦ q k)
          (((h2 k).1.continuousOn_deriv_of_isOpen hS (by norm_num)).continuousAt
            (hS.mem_nhds ⟨hpk.1, hact.1⟩))
          (continuous_apply k).continuousAt
      have hcont_dwl : ContinuousAt (fun q : Fin J → ℝ ↦ deriv (m.w l θ) (q l)) p :=
        ContinuousAt.comp (f := fun q : Fin J → ℝ ↦ q l)
          (((h2 l).1.continuousOn_deriv_of_isOpen hS (by norm_num)).continuousAt
            (hS.mem_nhds ⟨hpl.1, hact.2⟩))
          (continuous_apply l).continuousAt
      have hcont_d2w : ContinuousAt (fun q : Fin J → ℝ ↦ deriv (deriv (m.w k θ)) (q k)) p :=
        ContinuousAt.comp (f := fun q : Fin J → ℝ ↦ q k)
          ((((h2 k).1.deriv_of_isOpen hS (m := 1) (by norm_num)).continuousOn_deriv_of_isOpen hS
            le_rfl).continuousAt (hS.mem_nhds ⟨hpk.1, hact.1⟩))
          (continuous_apply k).continuousAt
      have hcont_P : ∀ i : Fin J, ContinuousAt (fun q : Fin J → ℝ ↦ m.logitProb i θ q) p :=
        fun i ↦ (m.continuousOn_logitProb_of_good i
          (fun r ↦ ⟨(hw1 r).1, (hw1 r).2.2.2⟩)).continuousAt (m.isOpen_priceDomain.mem_nhds hp)
      simp only [secondLogitDerivExpr]
      refine ContinuousAt.add ?_ (((((hcont_dwk.mul (hcont_P k)).mul (hcont_P l)).mul
        hcont_dwl).mul (((continuousAt_const.mul (hcont_P j)).sub continuousAt_const).sub
        continuousAt_const)))
      by_cases hkl : k = l
      · subst hkl; simp only [↓reduceIte]
        exact ((hcont_d2w.add (hcont_dwk.pow 2)).mul (hcont_P k)).mul
          (continuousAt_const.sub (hcont_P j))
      · simp only [hkl, ↓reduceIte]; exact continuousAt_const
    · rw [not_and_or] at hact
      have hle_or : m.ς θ ≤ ENNReal.ofReal (p k) ∨ m.ς θ ≤ ENNReal.ofReal (p l) :=
        hact.imp not_lt.mp not_lt.mp
      have hnot : θ ∉ m.activeSet (p k) ∨ θ ∉ m.activeSet (p l) :=
        hle_or.imp (fun h ↦ by simpa [m.mem_activeSet_iff] using h)
          (fun h ↦ by simpa [m.mem_activeSet_iff] using h)
      rw [ContinuousAt, m.secondLogitDerivExpr_eq_zero_of_notMem hnot,
        tendsto_zero_iff_norm_tendsto_zero]
      have hΦ_lim : Tendsto (m.secondDomBound k l θ) (𝓝 p) (nhds 0) := by
        rw [← secondDomBound_eq_zero_of_le m hle_or]
        exact (continuousAt_secondDomBound m hp (h2 k).2.1 (h2 k).2.2 (h2 l).2.2).tendsto
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hΦ_lim
        (fun _ ↦ norm_nonneg _) (fun q ↦ m.norm_secondLogitDerivExpr_le j k l q θ)
  have hcont_int := MeasureTheory.continuousAt_of_dominated hF_meas hF_bound hbound_int hcont_ae
  have heq_nhds : (fun q ↦ partialDeriv (fun r ↦ partialDeriv (m.choiceProb j) k r) l q) =ᶠ[𝓝 p]
      fun q ↦ ∫ θ, m.secondLogitDerivExpr j k l q θ ∂m.μ := by
    filter_upwards [m.isOpen_priceDomain.mem_nhds hp] with q hq
    rw [partialDeriv_def,
      (hasDerivAt_partialDeriv_choiceProb_secondLeibniz hm hl hl2 hq j k l).deriv]
    exact MeasureTheory.integral_congr_ae
      ((hasDerivAt_partialDeriv_logitProb_ae hm hl hl2 j k l).mono fun θ hθ ↦ (hθ q hq).deriv)
  exact (hcont_int.congr_of_eventuallyEq heq_nhds).continuousWithinAt

end SecondOrderLeibniz

section SecondDerivativesMain

variable {Θ : Type*} [MeasurableSpace Θ] {J F : ℕ} {m : MixedLogitModel Θ J F}

/-- Integrability of `θ ↦ deriv (m.w k θ) (p k) * m.logitProb k θ p` on `m.priceDomain` under
`HasLeibnizRuleCondition`. -/
theorem integrable_deriv_w_mul_logitProb
    (hm : m.IsMixedLogitUtility) (hl : m.HasLeibnizRuleCondition)
    {p : Fin J → ℝ} (hp : p ∈ m.priceDomain) (k : Fin J) :
    MeasureTheory.Integrable (fun θ ↦ deriv (m.w k θ) (p k) * m.logitProb k θ p) m.μ := by
  refine (m.integrable_lambdaIntegrand hm hl hp k).congr (Filter.Eventually.of_forall fun θ ↦ ?_)
  dsimp only
  by_cases hk : θ ∈ m.activeSet (p k)
  · exact m.lambdaIntegrand_of_mem hk
  · rw [m.lambdaIntegrand_of_notMem hk, m.logitProb_eq_zero_of_notMem_activeSet hk, mul_zero]

/-- Integrability of the `m.phiMat` cross-derivative integrand on `m.priceDomain` under
`HasSecondLeibnizCondition`. -/
theorem integrable_phi_integrand
    (hm : m.IsMixedLogitUtility) (hl : m.HasLeibnizRuleCondition)
    (hl2 : m.HasSecondLeibnizCondition) {p : Fin J → ℝ} (hp : p ∈ m.priceDomain) (k l : Fin J) :
    MeasureTheory.Integrable (fun θ ↦ deriv (m.w k θ) (p k) * m.logitProb k θ p *
      m.logitProb l θ p * deriv (m.w l θ) (p l)) m.μ := by
  have hk := (m.mem_priceDomain_iff.mp hp) k; have hl_p := (m.mem_priceDomain_iff.mp hp) l
  obtain ⟨φ₃, δ₃, hδ₃_pos, hφ₃_int, hφ₃_nn, hb₃⟩ := hl2.2.2 k l (p k) (p l) hk.1 hk.2 hl_p.1 hl_p.2
  have hmeas : MeasureTheory.AEStronglyMeasurable (fun θ ↦ deriv (m.w k θ) (p k) *
      m.logitProb k θ p * m.logitProb l θ p * deriv (m.w l θ) (p l)) m.μ := by
    have heq : (fun θ ↦ deriv (m.w k θ) (p k) * m.logitProb k θ p *
        m.logitProb l θ p * deriv (m.w l θ) (p l)) = fun θ ↦
        (deriv (m.w k θ) (p k) * m.logitProb k θ p) *
          (deriv (m.w l θ) (p l) * m.logitProb l θ p) := funext fun _ ↦ by ring
    rw [heq]; exact (integrable_deriv_w_mul_logitProb hm hl hp k).aestronglyMeasurable.mul
      (integrable_deriv_w_mul_logitProb hm hl hp l).aestronglyMeasurable
  refine hφ₃_int.mono' hmeas ?_
  filter_upwards [hb₃] with θ h3
  by_cases hact : θ ∈ m.activeSet (p k) ∧ θ ∈ m.activeSet (p l)
  · have hPk := m.logitProb_le_exp_sub_of_mem_activeSet hact.1
    have hPl := m.logitProb_le_exp_sub_of_mem_activeSet hact.2
    have h0k := m.logitProb_nonneg k θ p; have h0l := m.logitProb_nonneg l θ p
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg h0k, abs_of_nonneg h0l]
    calc |deriv (m.w k θ) (p k)| * m.logitProb k θ p * m.logitProb l θ p * |deriv (m.w l θ) (p l)|
        ≤ (|deriv (m.w k θ) (p k)| * Real.exp (m.w k θ (p k) + m.v k θ - m.ϑ θ)) *
            (|deriv (m.w l θ) (p l)| * Real.exp (m.w l θ (p l) + m.v l θ - m.ϑ θ)) := by
          calc |deriv (m.w k θ) (p k)| * m.logitProb k θ p * m.logitProb l θ p *
                |deriv (m.w l θ) (p l)|
              ≤ |deriv (m.w k θ) (p k)| * Real.exp (m.w k θ (p k) + m.v k θ - m.ϑ θ) *
                  Real.exp (m.w l θ (p l) + m.v l θ - m.ϑ θ) * |deriv (m.w l θ) (p l)| := by gcongr
            _ = _ := by ring
      _ = m.psi1ExpDom k θ (p k) * m.psi1ExpDom l θ (p l) := by
          rw [m.psi1ExpDom_of_lt (m.mem_activeSet_iff.mp hact.1),
            m.psi1ExpDom_of_lt (m.mem_activeSet_iff.mp hact.2)]
      _ ≤ φ₃ θ := h3 (p k) (p l) hk.1 hk.2 hl_p.1 hl_p.2 (by simpa using hδ₃_pos)
          (by simpa using hδ₃_pos)
  · rw [not_and_or] at hact
    rcases hact with hnk | hnl
    · simp [m.logitProb_eq_zero_of_notMem_activeSet hnk, hφ₃_nn θ]
    · simp [m.logitProb_eq_zero_of_notMem_activeSet hnl, hφ₃_nn θ]

private lemma aestronglyMeasurable_logitProfit
    (hm : m.IsMixedLogitUtility) (f : Fin F) (p : Fin J → ℝ) :
    MeasureTheory.AEStronglyMeasurable (fun θ ↦ m.logitProfit f θ p) m.μ := by
  have heq : (fun θ ↦ m.logitProfit f θ p) = fun θ ↦ ∑ j : Fin J,
      if m.firm j = f then m.logitProb j θ p * (p j - m.cost j) else 0 :=
    funext fun θ ↦ m.logitProfit_def f θ p
  rw [heq]; refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦ ?_
  by_cases hfj : m.firm j = f
  · simp only [hfj, ↓reduceIte]; exact (aestronglyMeasurable_logitProb hm j p).mul_const _
  · simp only [hfj, ↓reduceIte]; exact aestronglyMeasurable_const

private lemma norm_logitProfit_le (m : MixedLogitModel Θ J F)
    (f : Fin F) (θ : Θ) (p : Fin J → ℝ) :
    ‖m.logitProfit f θ p‖ ≤ ∑ j : Fin J, |p j - m.cost j| := by
  rw [Real.norm_eq_abs, logitProfit_def]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  by_cases hfj : m.firm j = f
  · simp only [hfj, ↓reduceIte, abs_mul, abs_of_nonneg (m.logitProb_nonneg j θ p)]
    exact mul_le_of_le_one_left (abs_nonneg _) (m.logitProb_le_one j θ p)
  · simp [hfj, abs_nonneg]

private lemma integrable_psi_integrand
    (hm : m.IsMixedLogitUtility) (hl : m.HasLeibnizRuleCondition)
    (hl2 : m.HasSecondLeibnizCondition) {p : Fin J → ℝ} (hp : p ∈ m.priceDomain) (k l : Fin J) :
    MeasureTheory.Integrable (fun θ ↦ deriv (m.w k θ) (p k) * m.logitProb k θ p *
      m.logitProfit (m.firm k) θ p * m.logitProb l θ p * deriv (m.w l θ) (p l)) m.μ := by
  have hphi := integrable_phi_integrand hm hl hl2 hp k l
  have heq : (fun θ ↦ deriv (m.w k θ) (p k) * m.logitProb k θ p *
      m.logitProfit (m.firm k) θ p * m.logitProb l θ p * deriv (m.w l θ) (p l)) =
      fun θ ↦ m.logitProfit (m.firm k) θ p *
        (deriv (m.w k θ) (p k) * m.logitProb k θ p * m.logitProb l θ p *
          deriv (m.w l θ) (p l)) := funext fun _ ↦ by ring
  rw [heq]
  refine (hphi.norm.const_mul (∑ j : Fin J, |p j - m.cost j|)).mono'
    ((aestronglyMeasurable_logitProfit hm (m.firm k) p).mul hphi.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun θ ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs (m.logitProfit (m.firm k) θ p),
    ← Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (m.norm_logitProfit_le (m.firm k) θ p) (norm_nonneg _)

/-- Integrability of `θ ↦ (deriv (deriv (m.w k θ)) (p k) + (deriv (m.w k θ) (p k)) ^ 2) *
m.logitProb k θ p` on `m.priceDomain` under `HasSecondLeibnizCondition`. -/
theorem integrable_d2w_add_dw_sq_mul_logitProb
    (hm : m.IsMixedLogitUtility) (hl : m.HasLeibnizRuleCondition)
    (hl2 : m.HasSecondLeibnizCondition) {p : Fin J → ℝ} (hp : p ∈ m.priceDomain) (k : Fin J) :
    MeasureTheory.Integrable (fun θ ↦
      (deriv (deriv (m.w k θ)) (p k) + (deriv (m.w k θ) (p k)) ^ 2) * m.logitProb k θ p) m.μ := by
  have hpk := (m.mem_priceDomain_iff.mp hp) k
  obtain ⟨φ₂, δ₂, hδ₂_pos, hφ₂_int, hφ₂_nn, hb₂⟩ := hl2.2.1 k (p k) hpk.1 hpk.2
  have hsec := aestronglyMeasurable_secondLogitDerivExpr hm hl hl2 hp k k k
  have hphi := (integrable_phi_integrand hm hl hl2 hp k k).aestronglyMeasurable
  have hdiff_eq : (fun θ ↦ (deriv (deriv (m.w k θ)) (p k) + (deriv (m.w k θ) (p k)) ^ 2) *
      m.logitProb k θ p) = fun θ ↦ (m.secondLogitDerivExpr k k k p θ -
      (deriv (m.w k θ) (p k) * m.logitProb k θ p * m.logitProb k θ p * deriv (m.w k θ) (p k)) *
        (2 * m.logitProb k θ p - 1 - 1)) / (1 - m.logitProb k θ p) := by
    ext θ; have hne : 1 - m.logitProb k θ p ≠ 0 := sub_ne_zero.mpr (m.logitProb_lt_one k θ p).ne'
    simp only [secondLogitDerivExpr, ↓reduceIte]; field_simp [hne]; ring
  have hmeas : MeasureTheory.AEStronglyMeasurable (fun θ ↦
      (deriv (deriv (m.w k θ)) (p k) + (deriv (m.w k θ) (p k)) ^ 2) * m.logitProb k θ p) m.μ := by
    rw [hdiff_eq]
    exact (hsec.sub (hphi.mul (((aestronglyMeasurable_logitProb hm k p).const_mul 2).sub
      aestronglyMeasurable_const |>.sub aestronglyMeasurable_const))).div₀
      (aestronglyMeasurable_const.sub (aestronglyMeasurable_logitProb hm k p))
  refine hφ₂_int.mono' hmeas ?_
  filter_upwards [hb₂] with θ h2
  by_cases hk : θ ∈ m.activeSet (p k)
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (m.logitProb_nonneg k θ p)]
    calc |deriv (deriv (m.w k θ)) (p k) + deriv (m.w k θ) (p k) ^ 2| * m.logitProb k θ p
        ≤ |deriv (deriv (m.w k θ)) (p k) + deriv (m.w k θ) (p k) ^ 2| *
            Real.exp (m.w k θ (p k) + m.v k θ - m.ϑ θ) :=
          mul_le_mul_of_nonneg_left (m.logitProb_le_exp_sub_of_mem_activeSet hk) (abs_nonneg _)
      _ = m.psi2DiagDom k θ (p k) := (m.psi2DiagDom_of_lt (m.mem_activeSet_iff.mp hk)).symm
      _ ≤ φ₂ θ := h2 (p k) hpk.1 hpk.2 (by simpa using hδ₂_pos)
  · simp [m.logitProb_eq_zero_of_notMem_activeSet hk, hφ₂_nn θ]

/-- Integrability of the `m.chiVec` integrand on `m.priceDomain` under
`HasSecondLeibnizCondition`. -/
theorem integrable_chi_integrand
    (hm : m.IsMixedLogitUtility) (hl : m.HasLeibnizRuleCondition)
    (hl2 : m.HasSecondLeibnizCondition) {p : Fin J → ℝ} (hp : p ∈ m.priceDomain) (k : Fin J) :
    MeasureTheory.Integrable (fun θ ↦
      (deriv (deriv (m.w k θ)) (p k) + (deriv (m.w k θ) (p k)) ^ 2) * m.logitProb k θ p *
        ((p k - m.cost k) - m.logitProfit (m.firm k) θ p)) m.μ := by
  have hd2 := integrable_d2w_add_dw_sq_mul_logitProb hm hl hl2 hp k
  refine (hd2.norm.const_mul (|p k - m.cost k| + ∑ j : Fin J, |p j - m.cost j|)).mono'
    (hd2.aestronglyMeasurable.mul (aestronglyMeasurable_const.sub
      (aestronglyMeasurable_logitProfit hm (m.firm k) p)))
    (Filter.Eventually.of_forall fun θ ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, mul_comm,
    ← Real.norm_eq_abs ((deriv (deriv (m.w k θ)) (p k) + deriv (m.w k θ) (p k) ^ 2) *
      m.logitProb k θ p)]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have hsub : ‖(p k - m.cost k) - m.logitProfit (m.firm k) θ p‖ ≤
      |p k - m.cost k| + ∑ j : Fin J, |p j - m.cost j| :=
    (norm_sub_le _ _).trans
      (add_le_add (Real.norm_eq_abs _).le (m.norm_logitProfit_le (m.firm k) θ p))
  simpa [Real.norm_eq_abs] using hsub

private lemma partialDeriv_choiceProb_eq_lambdaDiag_sub_gammaMat
    (hm : m.IsMixedLogitUtility) (hl : m.HasLeibnizRuleCondition)
    {p : Fin J → ℝ} (hp : p ∈ m.priceDomain) (j k : Fin J) :
    partialDeriv (m.choiceProb j) k p =
      (if j = k then m.lambdaDiag p k else 0) - m.gammaMat p j k := by
  have h := congr_fun (congr_fun (m.choiceJac_eq_lambdaMat_sub_gammaMat hm hl hp) j) k
  simp only [choiceJac_apply, Matrix.sub_apply, lambdaMat_apply] at h
  by_cases hjk : j = k
  · subst hjk; exact h
  · simpa [hjk] using h

private lemma integral_sum_secondLogitDerivExpr_eq
    (hm : m.IsMixedLogitUtility) (hl : m.HasLeibnizRuleCondition)
    (hl2 : m.HasSecondLeibnizCondition) {p : Fin J → ℝ} (hp : p ∈ m.priceDomain) (k l : Fin J) :
    (∫ θ, (∑ j : Fin J, if m.firm j = m.firm k then
      m.secondLogitDerivExpr j k l p θ * (p j - m.cost j) else 0) ∂m.μ) =
      (if k = l then 2 * m.chiVec p k else 0) + 2 * m.psiMat p k l -
        (p k - m.cost k) * m.phiMat p k l -
        (if m.firm k = m.firm l then (p l - m.cost l) * m.phiMat p l k else 0) := by
  have hint_d2 := integrable_chi_integrand hm hl hl2 hp k
  have hint_phi := integrable_phi_integrand hm hl hl2 hp k l
  have hint_psi := integrable_psi_integrand hm hl hl2 hp k l
  have hset_chi : m.chiVec p k = (1 / 2 : ℝ) * ∫ θ,
      (deriv (deriv (m.w k θ)) (p k) + (deriv (m.w k θ) (p k)) ^ 2) * m.logitProb k θ p *
        ((p k - m.cost k) - m.logitProfit (m.firm k) θ p) ∂m.μ := by
    rw [chiVec_apply]; congr 1
    exact MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun θ hθ ↦ by
      rw [m.logitProb_eq_zero_of_notMem_activeSet hθ, mul_zero, zero_mul]
  have hset_phi : m.phiMat p k l = ∫ θ, deriv (m.w k θ) (p k) * m.logitProb k θ p *
      m.logitProb l θ p * deriv (m.w l θ) (p l) ∂m.μ := by
    rw [phiMat_apply]
    exact MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun θ hθ ↦ by
      by_cases hk : θ ∈ m.activeSet (p k)
      · rw [m.logitProb_eq_zero_of_notMem_activeSet (fun hl' ↦ hθ ⟨hk, hl'⟩), mul_zero, zero_mul]
      · rw [m.logitProb_eq_zero_of_notMem_activeSet hk, mul_zero, zero_mul, zero_mul]
  have hset_psi : m.psiMat p k l = ∫ θ, deriv (m.w k θ) (p k) * m.logitProb k θ p *
      m.logitProfit (m.firm k) θ p * m.logitProb l θ p * deriv (m.w l θ) (p l) ∂m.μ := by
    rw [psiMat_apply]
    exact MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun θ hθ ↦ by
      by_cases hk : θ ∈ m.activeSet (p k)
      · rw [m.logitProb_eq_zero_of_notMem_activeSet (fun hl' ↦ hθ ⟨hk, hl'⟩), mul_zero, zero_mul]
      · rw [m.logitProb_eq_zero_of_notMem_activeSet hk, mul_zero, zero_mul, zero_mul, zero_mul]
  let T1 : Θ → ℝ := fun θ ↦ if k = l then (deriv (deriv (m.w k θ)) (p k) +
    (deriv (m.w k θ) (p k)) ^ 2) * m.logitProb k θ p *
    ((p k - m.cost k) - m.logitProfit (m.firm k) θ p) else 0
  let T2 : Θ → ℝ := fun θ ↦ deriv (m.w k θ) (p k) * m.logitProb k θ p *
    m.logitProfit (m.firm k) θ p * m.logitProb l θ p * deriv (m.w l θ) (p l)
  let T3 : Θ → ℝ := fun θ ↦ deriv (m.w k θ) (p k) * m.logitProb k θ p *
    m.logitProb l θ p * deriv (m.w l θ) (p l)
  let c3 : ℝ := (p k - m.cost k) + (if m.firm k = m.firm l then p l - m.cost l else 0)
  have hpt : ∀ θ : Θ, (∑ j : Fin J, if m.firm j = m.firm k then
      m.secondLogitDerivExpr j k l p θ * (p j - m.cost j) else 0) =
      T1 θ + 2 * T2 θ - c3 * T3 θ := fun θ ↦ by
    have hk1 : (∑ j : Fin J, if m.firm j = m.firm k then
        (if j = k then (1 : ℝ) else 0) * (p j - m.cost j) else 0) = p k - m.cost k := by
      rw [Finset.sum_eq_single k] <;> simp +contextual
    have hl1 : (∑ j : Fin J, if m.firm j = m.firm k then
        (if j = l then (1 : ℝ) else 0) * (p j - m.cost j) else 0) =
        if m.firm k = m.firm l then p l - m.cost l else 0 := by
      rw [Finset.sum_eq_single l]
      · by_cases hfl : m.firm k = m.firm l <;> simp [hfl, eq_comm]
      · intro j _ hjl; simp [hjl]
      · intro hl'; exact absurd (Finset.mem_univ l) hl'
    have hs1 : (∑ j : Fin J, if m.firm j = m.firm k then
        ((if j = k then (1 : ℝ) else 0) - m.logitProb j θ p) * (p j - m.cost j) else 0) =
        (p k - m.cost k) - m.logitProfit (m.firm k) θ p := by
      rw [logitProfit_def, ← hk1, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
    have hs2 : (∑ j : Fin J, if m.firm j = m.firm k then
        (2 * m.logitProb j θ p - (if j = k then (1 : ℝ) else 0) -
          (if j = l then (1 : ℝ) else 0)) * (p j - m.cost j) else 0) =
        2 * m.logitProfit (m.firm k) θ p - (p k - m.cost k) -
          (if m.firm k = m.firm l then p l - m.cost l else 0) := by
      rw [logitProfit_def, Finset.mul_sum, ← hk1, ← hl1, ← Finset.sum_sub_distrib,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
    have hdecomp : (∑ j : Fin J, if m.firm j = m.firm k then
        m.secondLogitDerivExpr j k l p θ * (p j - m.cost j) else 0) =
        (if k = l then (deriv (deriv (m.w k θ)) (p k) + (deriv (m.w k θ) (p k)) ^ 2) *
          m.logitProb k θ p * ∑ j : Fin J, if m.firm j = m.firm k then
            ((if j = k then (1 : ℝ) else 0) - m.logitProb j θ p) * (p j - m.cost j) else 0
        else 0) +
        T3 θ * ∑ j : Fin J, if m.firm j = m.firm k then
            (2 * m.logitProb j θ p - (if j = k then (1 : ℝ) else 0) -
              (if j = l then (1 : ℝ) else 0)) * (p j - m.cost j) else 0 := by
      simp only [secondLogitDerivExpr, T3]
      by_cases hkl : k = l
      · simp only [hkl, ↓reduceIte, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
      · simp only [hkl, ↓reduceIte, zero_add, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
    rw [hdecomp, hs1, hs2]; dsimp [T1, T2, T3, c3]; split_ifs <;> ring
  have h1 : MeasureTheory.Integrable T1 m.μ := by
    by_cases hkl : k = l
    · subst hkl; exact hint_d2.congr (Filter.Eventually.of_forall fun θ ↦ by simp [T1])
    · exact (MeasureTheory.integrable_zero _ _ m.μ).congr
        (Filter.Eventually.of_forall fun θ ↦ by simp [T1, hkl])
  have hsub_i := MeasureTheory.integral_sub (h1.add (hint_psi.const_mul 2)) (hint_phi.const_mul c3)
  have hadd_i := MeasureTheory.integral_add h1 (hint_psi.const_mul 2)
  have h2_i : (∫ θ, (2 * T2 θ) ∂m.μ) = 2 * m.psiMat p k l := by
    rw [MeasureTheory.integral_const_mul, ← hset_psi]
  have h3_i : (∫ θ, (c3 * T3 θ) ∂m.μ) = c3 * m.phiMat p k l := by
    rw [MeasureTheory.integral_const_mul, ← hset_phi]
  have hchi_term : (∫ θ, T1 θ ∂m.μ) = if k = l then 2 * m.chiVec p k else 0 := by
    by_cases hkl : k = l
    · subst hkl; simp only [T1, ↓reduceIte, hset_chi]; ring
    · simp [T1, hkl]
  have hphi_symm : m.phiMat p l k = m.phiMat p k l :=
    congr_fun (congr_fun (m.phiMat_transpose p) k) l
  have hsplit_eq : (∫ θ, T1 θ + 2 * T2 θ - c3 * T3 θ ∂m.μ) =
      (∫ θ, T1 θ ∂m.μ) + (∫ θ, 2 * T2 θ ∂m.μ) - (∫ θ, c3 * T3 θ ∂m.μ) := by
    change (∫ θ, (T1 + fun x ↦ 2 * T2 x) θ - (fun x ↦ c3 * T3 x) θ ∂m.μ) = _; rw [hsub_i]
    change (∫ θ, T1 θ + (fun x ↦ 2 * T2 x) θ ∂m.μ) - _ = _; rw [hadd_i]
  rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hpt), hsplit_eq,
    hchi_term, h2_i, h3_i, hphi_symm]
  dsimp [c3]; split_ifs <;> ring

/-- Coordinatewise differentiability of the combined profit gradient on `m.priceDomain`, with
explicit integral derivative formula. -/
theorem hasDerivAt_combinedGrad_update
    (hm : m.IsMixedLogitUtility) (hl : m.HasLeibnizRuleCondition)
    (hl2 : m.HasSecondLeibnizCondition) {p : Fin J → ℝ} (hp : p ∈ m.priceDomain) (k l : Fin J) :
    HasDerivAt (fun t ↦ m.combinedGrad (Function.update p l t) k)
      (m.xiMat p k l + 2 * m.psiMat p k l +
        (if m.firm k = m.firm l then m.xiMat p l k else 0)) (p l) := by
  have hterm : ∀ j : Fin J, HasDerivAt
      (fun t ↦ if m.firm j = m.firm k then
        partialDeriv (m.choiceProb j) k (Function.update p l t) *
          (Function.update p l t j - m.cost j) else 0)
      (if m.firm j = m.firm k then
        partialDeriv (fun q ↦ partialDeriv (m.choiceProb j) k q) l p * (p j - m.cost j) +
          partialDeriv (m.choiceProb j) k p * (if j = l then (1 : ℝ) else 0) else 0) (p l) :=
    fun j ↦ by
      by_cases hfj : m.firm j = m.firm k
      · simp only [hfj, ↓reduceIte]
        have hP2 := hasDerivAt_partialDeriv_choiceProb_secondLeibniz hm hl hl2 hp j k l
        have hP2' : HasDerivAt (fun t ↦ partialDeriv (m.choiceProb j) k (Function.update p l t))
            (partialDeriv (fun q ↦ partialDeriv (m.choiceProb j) k q) l p) (p l) := by
          rw [partialDeriv_def]; convert hP2 using 1; exact hP2.deriv
        have hpj : HasDerivAt (fun t ↦ Function.update p l t j - m.cost j)
            (if j = l then (1 : ℝ) else 0) (p l) := by
          by_cases hjl : j = l
          · subst hjl; simpa using (hasDerivAt_id (p j)).sub_const (m.cost j)
          · simpa [hjl, Function.update_of_ne hjl] using hasDerivAt_const (p l) (p j - m.cost j)
        simpa [Function.update_eq_self] using hP2'.fun_mul hpj
      · simp only [hfj, ↓reduceIte]; exact hasDerivAt_const (p l) 0
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ hterm j
  have hPk : HasDerivAt (fun t ↦ m.choiceProb k (Function.update p l t))
      (partialDeriv (m.choiceProb k) l p) (p l) := by
    rw [m.partialDeriv_choiceProb_eq_integral hm hl hp k l]
    exact m.hasDerivAt_choiceProb_leibniz hm hl hp k l
  have hev : (fun t ↦ m.combinedGrad (Function.update p l t) k) =ᶠ[𝓝 (p l)]
      fun t ↦ (∑ j : Fin J, if m.firm j = m.firm k then
        partialDeriv (m.choiceProb j) k (Function.update p l t) *
          (Function.update p l t j - m.cost j) else 0) +
        m.choiceProb k (Function.update p l t) := by
    filter_upwards [m.nhds_update_mem_priceDomain hp l] with t ht
    rw [combinedGrad_apply]
    exact m.partialDeriv_profit_eq rfl
      fun j _ ↦ (m.hasDerivAt_choiceProb_leibniz hm hl ht j k).differentiableAt
  refine ((hsum.fun_add hPk).congr_of_eventuallyEq hev).congr_deriv ?_
  have hsum_extra : (∑ j : Fin J, if m.firm j = m.firm k then
      partialDeriv (m.choiceProb j) k p * (if j = l then (1 : ℝ) else 0) else 0) =
      if m.firm k = m.firm l then partialDeriv (m.choiceProb l) k p else 0 := by
    rw [Finset.sum_eq_single l]
    · by_cases hfl : m.firm k = m.firm l <;> simp [hfl, eq_comm]
    · intro j _ hjl; simp [hjl]
    · intro hl'; exact absurd (Finset.mem_univ l) hl'
  have hsplit_sum : (∑ j : Fin J, if m.firm j = m.firm k then
      partialDeriv (fun q ↦ partialDeriv (m.choiceProb j) k q) l p * (p j - m.cost j) +
        partialDeriv (m.choiceProb j) k p * (if j = l then (1 : ℝ) else 0) else 0) =
      (∑ j : Fin J, if m.firm j = m.firm k then
        partialDeriv (fun q ↦ partialDeriv (m.choiceProb j) k q) l p * (p j - m.cost j) else 0) +
      ∑ j : Fin J, if m.firm j = m.firm k then
        partialDeriv (m.choiceProb j) k p * (if j = l then (1 : ℝ) else 0) else 0 := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
  rw [hsplit_sum, hsum_extra]
  have h2nd : ∀ j : Fin J, partialDeriv (fun q ↦ partialDeriv (m.choiceProb j) k q) l p =
      ∫ θ, m.secondLogitDerivExpr j k l p θ ∂m.μ := fun j ↦ by
    rw [partialDeriv_def,
      (hasDerivAt_partialDeriv_choiceProb_secondLeibniz hm hl hl2 hp j k l).deriv]
    exact MeasureTheory.integral_congr_ae
      ((hasDerivAt_partialDeriv_logitProb_ae hm hl hl2 j k l).mono fun θ hθ ↦ (hθ p hp).deriv)
  have hint_sec : ∀ j : Fin J,
      MeasureTheory.Integrable (m.secondLogitDerivExpr j k l p) m.μ := fun j ↦ by
    obtain ⟨bound, _, hη_pos, hbound_int, _, hbound_ae⟩ :=
      exists_dominated_ball_secondLogitDeriv hl2 hp j k l
    exact hbound_int.mono' (aestronglyMeasurable_secondLogitDerivExpr hm hl hl2 hp j k l)
      (hbound_ae.mono fun θ hθ ↦ hθ p (Metric.mem_ball_self hη_pos))
  simp_rw [h2nd]
  have hsum_int : (∑ j : Fin J, if m.firm j = m.firm k then
      (∫ θ, m.secondLogitDerivExpr j k l p θ ∂m.μ) * (p j - m.cost j) else 0) =
      ∫ θ, (∑ j : Fin J, if m.firm j = m.firm k then
        m.secondLogitDerivExpr j k l p θ * (p j - m.cost j) else 0) ∂m.μ := by
    have hmul : ∀ j : Fin J, (if m.firm j = m.firm k then
        (∫ θ, m.secondLogitDerivExpr j k l p θ ∂m.μ) * (p j - m.cost j) else 0) =
        ∫ θ, (if m.firm j = m.firm k then
          m.secondLogitDerivExpr j k l p θ * (p j - m.cost j) else 0) ∂m.μ := fun j ↦ by
      by_cases hfj : m.firm j = m.firm k <;> simp [hfj, MeasureTheory.integral_mul_const]
    simp_rw [hmul]
    refine (MeasureTheory.integral_finsetSum Finset.univ fun j _ ↦ ?_).symm
    by_cases hfj : m.firm j = m.firm k
    · simp only [hfj, ↓reduceIte]; exact (hint_sec j).mul_const _
    · simp only [hfj, ↓reduceIte]; exact MeasureTheory.integrable_zero _ _ m.μ
  rw [hsum_int, integral_sum_secondLogitDerivExpr_eq hm hl hl2 hp k l,
    partialDeriv_choiceProb_eq_lambdaDiag_sub_gammaMat hm hl hp l k,
    partialDeriv_choiceProb_eq_lambdaDiag_sub_gammaMat hm hl hp k l]
  by_cases hkl : k = l
  · subst hkl; simp only [↓reduceIte, xiMat_apply]; ring
  · by_cases hfl : m.firm k = m.firm l <;>
      simp only [hkl, Ne.symm hkl, hfl, ↓reduceIte, xiMat_apply] <;> ring

/-- Componentwise formula for the combined-gradient Jacobian (`MixedLogitSecondDerivatives` (i)):
`(D_l D_k \hat{\pi}_{f(k)})(p) = \xi_{k,l}(p) + 2\psi_{k,l}(p) + \delta_{f(k),f(l)} \xi_{l,k}(p)`.
-/
theorem combinedGradJac_apply_eq
    (hm : m.IsMixedLogitUtility) (hl : m.HasLeibnizRuleCondition)
    (hl2 : m.HasSecondLeibnizCondition) {p : Fin J → ℝ} (hp : p ∈ m.priceDomain) (k l : Fin J) :
    m.combinedGradJac p k l = m.xiMat p k l + 2 * m.psiMat p k l +
      (if m.firm k = m.firm l then m.xiMat p l k else 0) := by
  rw [combinedGradJac_apply, partialDeriv_def]
  exact (hasDerivAt_combinedGrad_update hm hl hl2 hp k l).deriv

/-- Matrix formula for the combined-gradient Jacobian (`MixedLogitSecondDerivatives` (ii)):
`(D\tilde{\nabla}\hat{\pi})(p) = \Xi(p) + 2\Psi(p) + \tilde{\Xi}(p)^T`. -/
theorem combinedGradJac_eq
    (hm : m.IsMixedLogitUtility) (hl : m.HasLeibnizRuleCondition)
    (hl2 : m.HasSecondLeibnizCondition) {p : Fin J → ℝ} (hp : p ∈ m.priceDomain) :
    m.combinedGradJac p = m.xiMat p + (2 : ℝ) • m.psiMat p + (m.intraFirmXi p)ᵀ := by
  ext k l
  simp only [combinedGradJac_apply_eq hm hl hl2 hp k l, Matrix.add_apply, Matrix.smul_apply,
    Matrix.transpose_apply, intraFirmXi_apply, smul_eq_mul, eq_comm]

/-- If `m.IsMixedLogitUtility` holds and `m.choiceProb k p = 0`, then `m.logitProb k · p = 0`
`μ`-almost everywhere. -/
theorem logitProb_ae_eq_zero_of_choiceProb_eq_zero
    (hm : m.IsMixedLogitUtility) {p : Fin J → ℝ} {k : Fin J} (hk : m.choiceProb k p = 0) :
    (fun θ ↦ m.logitProb k θ p) =ᵐ[m.μ] 0 := by
  rw [choiceProb_def] at hk
  exact (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae
    (Filter.Eventually.of_forall fun θ ↦ m.logitProb_nonneg k θ p)
    (integrable_logitProb_of_isMixedLogitUtility hm k p)).mp hk

private lemma row_col_integrals_zero_of_logitProb_ae_zero
    {p : Fin J → ℝ} {k : Fin J} (h0 : (fun θ ↦ m.logitProb k θ p) =ᵐ[m.μ] 0) (l : Fin J) :
    m.lambdaDiag p k = 0 ∧ m.chiVec p k = 0 ∧ m.gammaMat p k l = 0 ∧ m.gammaMat p l k = 0 ∧
      m.phiMat p k l = 0 ∧ m.phiMat p l k = 0 ∧ m.psiMat p k l = 0 ∧ m.psiMat p l k = 0 := by
  have hz : ∀ (s : Set Θ) (g : Θ → ℝ),
      (∀ θ, m.logitProb k θ p = 0 → g θ = 0) → ∫ θ in s, g θ ∂m.μ = 0 := fun s g hg ↦
    MeasureTheory.integral_eq_zero_of_ae
      ((MeasureTheory.ae_restrict_of_ae h0).mono fun θ hθ ↦ hg θ hθ)
  refine ⟨hz _ _ fun θ h ↦ by simp [h], mul_eq_zero_of_right _ (hz _ _ fun θ h ↦ by simp [h]),
    hz _ _ fun θ h ↦ by simp [h], hz _ _ fun θ h ↦ by simp [h],
    hz _ _ fun θ h ↦ by simp [h], hz _ _ fun θ h ↦ by simp [h],
    hz _ _ fun θ h ↦ by simp [h], hz _ _ fun θ h ↦ by simp [h]⟩

/-- When `m.choiceProb k p = 0`, row `k` of `m.xiMat p` vanishes. -/
theorem xiMat_eq_zero_left_of_choiceProb_eq_zero
    (hm : m.IsMixedLogitUtility) {p : Fin J → ℝ} {k : Fin J} (hk : m.choiceProb k p = 0)
    (l : Fin J) : m.xiMat p k l = 0 := by
  obtain ⟨hlam, hchi, hgam, _, hphi, _, _, _⟩ :=
    row_col_integrals_zero_of_logitProb_ae_zero (logitProb_ae_eq_zero_of_choiceProb_eq_zero hm hk) l
  rw [xiMat_apply, hlam, hchi, hgam, hphi]; simp

/-- When `m.choiceProb k p = 0`, column `k` of `m.xiMat p` vanishes. -/
theorem xiMat_eq_zero_right_of_choiceProb_eq_zero
    (hm : m.IsMixedLogitUtility) {p : Fin J → ℝ} {k : Fin J} (hk : m.choiceProb k p = 0)
    (l : Fin J) : m.xiMat p l k = 0 := by
  obtain ⟨hlam, hchi, _, hgam, _, hphi, _, _⟩ :=
    row_col_integrals_zero_of_logitProb_ae_zero (logitProb_ae_eq_zero_of_choiceProb_eq_zero hm hk) l
  rw [xiMat_apply, hgam, hphi]
  by_cases hlk : l = k
  · subst hlk; simp only [↓reduceIte, hlam, hchi]; ring
  · simp [hlk]

/-- When `m.choiceProb k p = 0`, row `k` of `m.psiMat p` vanishes. -/
theorem psiMat_eq_zero_left_of_choiceProb_eq_zero
    (hm : m.IsMixedLogitUtility) {p : Fin J → ℝ} {k : Fin J} (hk : m.choiceProb k p = 0)
    (l : Fin J) : m.psiMat p k l = 0 :=
  (row_col_integrals_zero_of_logitProb_ae_zero
    (logitProb_ae_eq_zero_of_choiceProb_eq_zero hm hk) l).2.2.2.2.2.2.1

/-- When `m.choiceProb k p = 0`, column `k` of `m.psiMat p` vanishes. -/
theorem psiMat_eq_zero_right_of_choiceProb_eq_zero
    (hm : m.IsMixedLogitUtility) {p : Fin J → ℝ} {k : Fin J} (hk : m.choiceProb k p = 0)
    (l : Fin J) : m.psiMat p l k = 0 :=
  (row_col_integrals_zero_of_logitProb_ae_zero
    (logitProb_ae_eq_zero_of_choiceProb_eq_zero hm hk) l).2.2.2.2.2.2.2

/-- Proposition `ZeroSecondDers`: when `m.choiceProb k p = 0`, both the `k`-th row and `k`-th
column of `m.xiMat p + (2 : ℝ) • m.psiMat p + (m.intraFirmXi p)ᵀ` vanish identically. -/
theorem zeroSecondDers_of_choiceProb_eq_zero
    (hm : m.IsMixedLogitUtility) {p : Fin J → ℝ} {k : Fin J} (hk : m.choiceProb k p = 0)
    (l : Fin J) :
    (m.xiMat p + (2 : ℝ) • m.psiMat p + (m.intraFirmXi p)ᵀ) k l = 0 ∧
      (m.xiMat p + (2 : ℝ) • m.psiMat p + (m.intraFirmXi p)ᵀ) l k = 0 := by
  have hx1 := xiMat_eq_zero_left_of_choiceProb_eq_zero hm hk l
  have hx2 := xiMat_eq_zero_right_of_choiceProb_eq_zero hm hk l
  have hp1 := psiMat_eq_zero_left_of_choiceProb_eq_zero hm hk l
  have hp2 := psiMat_eq_zero_right_of_choiceProb_eq_zero hm hk l
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.transpose_apply, intraFirmXi_apply,
    smul_eq_mul]
  rw [hx1, hx2, hp1, hp2]
  constructor <;> split_ifs <;> ring

/-- Corollary `Hessians`: firm `f`'s profit Hessian satisfies
`(D_f \nabla_f \hat{\pi}_f)(p) = \Xi_{f,f}(p) + 2\Psi_{f,f}(p) + \Xi_{f,f}(p)^T` on
`m.priceDomain`. -/
theorem profitHessFirm_eq
    (hm : m.IsMixedLogitUtility) (hl : m.HasLeibnizRuleCondition)
    (hl2 : m.HasSecondLeibnizCondition) {p : Fin J → ℝ} (hp : p ∈ m.priceDomain) (f : Fin F) :
    m.profitHessFirm f p = m.firmBlock f (m.xiMat p) + (2 : ℝ) • m.firmBlock f (m.psiMat p) +
      (m.firmBlock f (m.xiMat p))ᵀ := by
  rw [profitHessFirm_def, combinedGradJac_eq hm hl hl2 hp, firmBlock_add, firmBlock_add,
    firmBlock_smul, firmBlock_transpose, firmBlock_intraFirmXi]

end SecondDerivativesMain

end MixedLogitModel
end Papers.arxiv_1012_5836
end
