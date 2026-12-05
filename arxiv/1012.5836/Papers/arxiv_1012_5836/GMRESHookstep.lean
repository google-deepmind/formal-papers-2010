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
public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.BiLanczos
public import Papers.arxiv_1012_5836.MarkupJacobians
public import Papers.arxiv_1012_5836.Model

import PaperLib.NumericalAnalysis.LinearAlgebra.Preconditioning
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_1012_5836.JacobianNonsingularity
import Papers.arxiv_1012_5836.LeibnizRule

/-!
# Preconditioned GMRES-Newton and GMRES-Newton Hookstep Theory

Formalization of preconditioned inexact Newton bounds, diagonal `ℓ₂` condition-number formulas,
and Householder GMRES-Newton hookstep algebraic, trust-region optimality, least-squares,
descent-direction, and Krylov-stagnation theory for mixed-logit Bertrand-Nash pricing
(`arXiv:1012.5836v1`).

## Main declarations

- `MixedLogitModel.one_sub_zetaJac_eq_inv_lambdaMat_mul_combinedGradJac`: Jacobian identity
  $I - D\zeta(p) = \Lambda(p)^{-1} D\tilde{\nabla}\hat{\pi}(p)$ at stationary `p ∈ m.priceDomain`.
- `precondAlpha`, `one_le_precondAlpha`, `precondAlpha_le_l2CondNumber`,
  `relResidual_le_precondAlpha_mul`, `relResidual_le_of_precond_relResidual_le`: left-preconditioned
  relative residual distortion bound and tolerance transfer.
- `l2_opNorm_diagonal_eq_sup`, `l2_opNorm_diagonal_eq_sup'`, `l2CondNumber_diagonal_eq_div`,
  `precondNewtonTol`, `precondNewtonTol_le`, `inexactNewton_of_precondInexactNewton`,
  `relResidual_combinedGrad_le_l2CondNumber_mul`: diagonal `ℓ₂` norm/condition number and
  preconditioned inexact Newton bounds.
- `householderGMRESBeta`, `abs_householderGMRESBeta`, `householderGMRESFirstReflector`,
  `householderGMRESFirstReflector_toEuclideanLin`,
  `householder_toEuclideanLin_single_zero_of_apply_zero`, `householderGMRESBasis`,
  `householderGMRESBasis_isUnitaryCols`, `householderGMRESBasis_transpose_mulVec`,
  `isRectArnoldi_gram_eq`, `isRectArnoldi_rhs_eq`: Householder GMRES reflectors, orthonormal
  Krylov basis, and rectangular Arnoldi reductions.
- `localModel`, `localModel_eq`, `localModel_subspace_le_of_damped_normal_eq`,
  `localModel_le_of_damped_normal_eq`, `hookstepR`, `hookstepQ`,
  `hookstepQ_solves_damped_normal_eq`, `hookstepQ_minimizes_localModel_subspace`,
  `norm_sq_hookstepQ_eq`, `existsUnique_pos_hookstepQ_norm_eq`, `hookstepQ_zero_minimizes_residual`:
  trust-region optimality, thin-SVD hookstep normal equations, unique `μ > 0`, and least-squares.
- `hookstep_directional_deriv_eq`, `hookstep_directional_deriv_nonpos`,
  `hookstep_directional_deriv_neg`, `hookstep_directional_deriv_neg_of_full_dim`,
  `gmresStagnation_counterexample`: hookstep directional derivative, strict descent under
  `∃ i, Ũ 0 i ≠ 0` and at `n = J` for nonsingular `DF`, and `1 ≤ n < J` stagnation witness.

## Source correspondence

- `gnhs.tex`, Section 4.1–4.3 (lines 11–303):
  Householder GMRES (lines 45–76); Lemma `\label{DzetaDPIIdentity}` (lines 91–97);
  Eqn. `\label{RelNormBound}` (lines 122–143); Eqn. `\label{PreCondTolerance}` and `ℓ₂` norm
  (lines 109–120, 146–159); trust-region & GMRES-Newton hookstep (lines 185–303).

## Formalization Notes

- `gnhs.tex`, lines 296–302 (`arXiv:1012.5836v1`): strict descent
  `F(x)ᵀ DF(x) s^{(n)}(μ) < 0` requires the first row `Ũ(0, ·)` to be nonzero. For proper Krylov
  dimensions `1 ≤ n < J`, GMRES can stagnate even for orthogonal nonsingular `DF(x)`
  (`gmresStagnation_counterexample`), giving `Ũ(0, ·) = 0`, `q(μ) = 0`, and zero directional
  derivative. Strict descent holds whenever `∃ i, Ũ 0 i ≠ 0` (`hookstep_directional_deriv_neg`)
  and unconditionally at full dimension `n = J` for nonsingular `DF`
  (`hookstep_directional_deriv_neg_of_full_dim`).
-/

@[expose] public section

namespace Papers.arxiv_1012_5836

open Filter
open scoped Topology Matrix

section PreconditionerJacobian

private lemma tendsto_update_nhds {J : ℕ} (p : Fin J → ℝ) (l : Fin J) :
    Tendsto (fun t : ℝ ↦ Function.update p l t) (𝓝 (p l)) (𝓝 p) := by
  have hcont : Continuous (fun t : ℝ ↦ Function.update p l t) :=
    continuous_pi fun k ↦ by
      by_cases hk : k = l
      · subst hk; simp only [Function.update_self]; exact continuous_id
      · simp only [Function.update_of_ne hk]; exact continuous_const
  simpa only [Function.update_eq_self] using hcont.tendsto (p l)

private lemma one_sub_zetaJac_eq_inv_lambdaMat_mul_combinedGradJac_aux
    {Θ : Type*} [MeasurableSpace Θ] {J F : ℕ} (m : MixedLogitModel Θ J F) {p : Fin J → ℝ}
    (hstat : m.IsSimultaneouslyStationary p) (hlam : ∀ k, m.lambdaDiag p k ≠ 0)
    (hrel : ∀ᶠ q in 𝓝 p, m.combinedGrad q = m.lambdaMat q *ᵥ m.residualZeta q)
    (hdiff_lam : ∀ k l, DifferentiableAt ℝ (fun t ↦ m.lambdaDiag (Function.update p l t) k) (p l))
    (hdiff_zeta : ∀ k l, DifferentiableAt ℝ (fun t ↦ m.zetaMap (Function.update p l t) k) (p l)) :
    1 - Matrix.of (fun k l ↦ partialDeriv (fun q ↦ m.zetaMap q k) l p) =
      (m.lambdaMat p)⁻¹ *
        Matrix.of (fun k l ↦ partialDeriv (fun q ↦ m.combinedGrad q k) l p) := by
  have hrel_p : m.combinedGrad p = m.lambdaMat p *ᵥ m.residualZeta p := hrel.self_of_nhds
  have hstat_p : m.combinedGrad p = 0 := m.isSimultaneouslyStationary_iff.mp hstat
  have hres0 : ∀ k, m.residualZeta p k = 0 := fun k ↦ by
    have hk := congrFun (hstat_p.symm.trans hrel_p) k
    rw [MixedLogitModel.lambdaMat_def, Matrix.mulVec_diagonal] at hk
    exact (mul_eq_zero.mp hk.symm).resolve_left (hlam k)
  rw [m.inv_lambdaMat_eq_diagonal hlam]
  ext k l
  simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply, Matrix.diagonal_mul]
  have hcoord : (fun t ↦ m.combinedGrad (Function.update p l t) k) =ᶠ[𝓝 (p l)]
      (fun t ↦ m.lambdaDiag (Function.update p l t) k *
        m.residualZeta (Function.update p l t) k) := by
    refine ((tendsto_update_nhds p l).eventually hrel).mono fun t ht ↦ ?_
    have hkt := congrFun ht k
    rwa [MixedLogitModel.lambdaMat_def, Matrix.mulVec_diagonal] at hkt
  have hupd_diff : DifferentiableAt ℝ (fun t : ℝ ↦ Function.update p l t k) (p l) := by
    by_cases hk : k = l <;> simp [hk]
  have hupd_deriv : deriv (fun t : ℝ ↦ Function.update p l t k) (p l) =
      if k = l then 1 else 0 := by
    by_cases hk : k = l <;> simp [hk]
  have hres_diff : DifferentiableAt ℝ
      (fun t ↦ m.residualZeta (Function.update p l t) k) (p l) := by
    simp_rw [MixedLogitModel.residualZeta_apply]
    exact (hupd_diff.sub_const (m.cost k)).sub (hdiff_zeta k l)
  have hres_deriv : deriv (fun t ↦ m.residualZeta (Function.update p l t) k) (p l) =
      (if k = l then 1 else 0) - partialDeriv (fun q ↦ m.zetaMap q k) l p := by
    simp_rw [MixedLogitModel.residualZeta_apply]
    change deriv ((fun t ↦ Function.update p l t k - m.cost k) -
        (fun t ↦ m.zetaMap (Function.update p l t) k)) (p l) = _
    rw [deriv_sub (hupd_diff.sub_const (m.cost k)) (hdiff_zeta k l),
      deriv_sub_const, hupd_deriv, partialDeriv_def]
  have hprod : deriv (fun t ↦ m.lambdaDiag (Function.update p l t) k *
      m.residualZeta (Function.update p l t) k) (p l) =
      deriv (fun t ↦ m.lambdaDiag (Function.update p l t) k) (p l) * m.residualZeta p k +
        m.lambdaDiag p k * deriv (fun t ↦ m.residualZeta (Function.update p l t) k) (p l) := by
    have hmul : HasDerivAt (fun t ↦ m.lambdaDiag (Function.update p l t) k *
        m.residualZeta (Function.update p l t) k)
        (deriv (fun t ↦ m.lambdaDiag (Function.update p l t) k) (p l) *
          m.residualZeta (Function.update p l (p l)) k +
          m.lambdaDiag (Function.update p l (p l)) k *
            deriv (fun t ↦ m.residualZeta (Function.update p l t) k) (p l)) (p l) :=
      (hdiff_lam k l).hasDerivAt.mul hres_diff.hasDerivAt
    simpa only [Function.update_eq_self] using hmul.deriv
  have hcomb : partialDeriv (fun q ↦ m.combinedGrad q k) l p =
      m.lambdaDiag p k *
        ((if k = l then 1 else 0) - partialDeriv (fun q ↦ m.zetaMap q k) l p) := by
    rw [partialDeriv_def, hcoord.deriv_eq, hprod, hres0 k, mul_zero, zero_add, hres_deriv]
  rw [hcomb, ← mul_assoc, inv_mul_cancel₀ (hlam k), one_mul]

/-- At any simultaneously stationary price vector `p` in `m.priceDomain`, differentiating
`m.combinedGrad q = m.lambdaMat q *ᵥ m.residualZeta q` yields
`1 - m.zetaJac p = (m.lambdaMat p)⁻¹ * m.combinedGradJac p`. -/
theorem MixedLogitModel.one_sub_zetaJac_eq_inv_lambdaMat_mul_combinedGradJac
    {Θ : Type*} [MeasurableSpace Θ] {J F : ℕ} (m : MixedLogitModel Θ J F)
    (hm : m.IsMixedLogitUtility) (hl : m.HasLeibnizRuleCondition)
    (hsneg : m.HasStrictlyNegUtilityDeriv) (hl2 : m.HasSecondLeibnizCondition)
    {p : Fin J → ℝ} (hp : p ∈ m.priceDomain) (hstat : m.IsSimultaneouslyStationary p) :
    1 - m.zetaJac p = (m.lambdaMat p)⁻¹ * m.combinedGradJac p := by
  have hrel_dom : ∀ {q : Fin J → ℝ}, q ∈ m.priceDomain →
      m.combinedGrad q = m.lambdaMat q *ᵥ m.residualZeta q := fun {q} hq ↦ by
    have hunit :=
      isUnit_iff_ne_zero.mpr (m.det_lambdaMat_ne_zero_of_mem_priceDomain hm hl hsneg hq)
    calc m.combinedGrad q
        = (m.lambdaMat q * (1 - m.omegaMat q)) *ᵥ (q - m.cost) + m.choiceProbVec q := by
          rw [m.combinedGrad_eq_intraFirmJac_transpose_mulVec_add_of_contDiffOn
              (m.contDiffOn_choiceProbVec_of_hasLeibnizRuleCondition hm hl) hq,
            m.intraFirmJac_transpose_eq hm hl hsneg hq]
      _ = m.lambdaMat q *ᵥ (q - m.cost) - m.lambdaMat q *ᵥ (m.omegaMat q *ᵥ (q - m.cost)) +
            (m.lambdaMat q * (m.lambdaMat q)⁻¹) *ᵥ m.choiceProbVec q := by
          rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mulVec, Matrix.mulVec_mulVec,
            Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
      _ = m.lambdaMat q *ᵥ m.residualZeta q := by
          have hres : m.residualZeta q = q - m.cost - m.zetaMap q := by
            ext i; simp [MixedLogitModel.residualZeta_apply]
          rw [hres]
          simp only [MixedLogitModel.zetaMap_def, Matrix.mulVec_sub, ← Matrix.mulVec_mulVec]
          ext i; simp only [Pi.add_apply, Pi.sub_apply]; ring
  have hp_nhds : m.priceDomain ∈ 𝓝 p := (MixedLogitModel.isOpen_priceDomain m).mem_nhds hp
  have hrel : ∀ᶠ q in 𝓝 p, m.combinedGrad q = m.lambdaMat q *ᵥ m.residualZeta q :=
    Filter.mem_of_superset hp_nhds fun _ hq ↦ hrel_dom hq
  have hdiff_lam : ∀ k l,
      DifferentiableAt ℝ (fun t ↦ m.lambdaDiag (Function.update p l t) k) (p l) :=
    fun k l ↦ (m.hasDerivAt_lambdaDiag_update hm hl hl2 hp k l).differentiableAt
  have hdiff_zeta : ∀ k l,
      DifferentiableAt ℝ (fun t ↦ m.zetaMap (Function.update p l t) k) (p l) := fun k l ↦ by
    have hev : (fun t ↦ m.zetaMap (Function.update p l t) k) =ᶠ[𝓝 (p l)]
        fun t ↦ (Function.update p l t k - m.cost k) -
          (m.lambdaDiag (Function.update p l t) k)⁻¹ *
            m.combinedGrad (Function.update p l t) k := by
      filter_upwards [(tendsto_update_nhds p l).eventually hp_nhds] with t ht
      have hk := congrFun (hrel_dom ht) k
      rw [MixedLogitModel.lambdaMat_def, Matrix.mulVec_diagonal,
        MixedLogitModel.residualZeta_apply] at hk
      have hlam_t := m.lambdaDiag_ne_zero_of_mem_priceDomain hm hl hsneg ht k
      field_simp [hlam_t]; linarith
    have hupd_diff : DifferentiableAt ℝ (fun t : ℝ ↦ Function.update p l t k) (p l) := by
      by_cases hkl : k = l <;> simp [hkl]
    have hlam_p : m.lambdaDiag (Function.update p l (p l)) k ≠ 0 := by
      simpa [Function.update_eq_self] using
        m.lambdaDiag_ne_zero_of_mem_priceDomain hm hl hsneg hp k
    have hrhs_diff : DifferentiableAt ℝ
        (fun t ↦ (Function.update p l t k - m.cost k) -
          (m.lambdaDiag (Function.update p l t) k)⁻¹ *
            m.combinedGrad (Function.update p l t) k) (p l) :=
      (hupd_diff.sub_const (m.cost k)).sub
        (((hdiff_lam k l).inv hlam_p).mul
          (m.hasDerivAt_combinedGrad_update hm hl hl2 hp k l).differentiableAt)
    exact hrhs_diff.congr_of_eventuallyEq hev
  rw [m.zetaJac_def, m.combinedGradJac_def]
  exact one_sub_zetaJac_eq_inv_lambdaMat_mul_combinedGradJac_aux m hstat
    (m.lambdaDiag_ne_zero_of_mem_priceDomain hm hl hsneg hp) hrel hdiff_lam hdiff_zeta

end PreconditionerJacobian

section PreconditionedResidualBound

open scoped Matrix.Norms.L2Operator

/-- Left-preconditioned relative-residual multiplier
$\alpha(M, b) = \|M\|_2 \|M^{-1} b\|_2 / \|b\|_2$. -/
noncomputable def precondAlpha {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ)
    (b : EuclideanSpace ℝ (Fin N)) : ℝ :=
  ‖M‖ * ‖M⁻¹.toEuclideanLin b‖ / ‖b‖

/-- Definitional formula for `precondAlpha`. -/
lemma precondAlpha_def {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ)
    (b : EuclideanSpace ℝ (Fin N)) :
    precondAlpha M b = ‖M‖ * ‖M⁻¹.toEuclideanLin b‖ / ‖b‖ := rfl

private lemma toEuclideanLin_inv_mul_self {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ}
    (hM : IsUnit M.det) (b : EuclideanSpace ℝ (Fin N)) :
    M.toEuclideanLin (M⁻¹.toEuclideanLin b) = b := by
  apply WithLp.ofLp_injective 2
  change M *ᵥ (M⁻¹ *ᵥ b.ofLp) = b.ofLp
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hM, Matrix.one_mulVec]

private lemma inv_toEuclideanLin_ne_zero {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ}
    (hM : IsUnit M.det) {b : EuclideanSpace ℝ (Fin N)} (hb : b ≠ 0) :
    M⁻¹.toEuclideanLin b ≠ 0 := fun h0 ↦
  hb (by rw [← toEuclideanLin_inv_mul_self hM b, h0, map_zero])

private lemma norm_toEuclideanLin_le {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (v : EuclideanSpace ℝ (Fin N)) : ‖A.toEuclideanLin v‖ ≤ ‖A‖ * ‖v‖ := by
  have h := A.l2_opNorm_mulVec v
  have heq : (EuclideanSpace.equiv (Fin N) ℝ).symm (A *ᵥ v.ofLp) = A.toEuclideanLin v := rfl
  rwa [heq] at h

/-- For nonsingular `M` and `b ≠ 0`, `1 ≤ precondAlpha M b`. -/
theorem one_le_precondAlpha {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ} (hM : IsUnit M.det)
    {b : EuclideanSpace ℝ (Fin N)} (hb : b ≠ 0) : 1 ≤ precondAlpha M b := by
  have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have hle : ‖b‖ ≤ ‖M‖ * ‖M⁻¹.toEuclideanLin b‖ := by
    conv_lhs => rw [← toEuclideanLin_inv_mul_self hM b]
    exact norm_toEuclideanLin_le M (M⁻¹.toEuclideanLin b)
  rw [precondAlpha_def]; exact (one_le_div hb_pos).mpr hle

/-- Unconditionally, `precondAlpha M b ≤ M.l2CondNumber`. -/
theorem precondAlpha_le_l2CondNumber {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ)
    (b : EuclideanSpace ℝ (Fin N)) : precondAlpha M b ≤ M.l2CondNumber := by
  rw [precondAlpha_def, Matrix.l2CondNumber_def]
  by_cases hb : b = 0
  · subst hb; rw [map_zero, norm_zero, mul_zero, div_zero]; positivity
  · have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb
    have hle := norm_toEuclideanLin_le M⁻¹ b
    rw [div_le_iff₀ hb_pos]
    calc ‖M‖ * ‖M⁻¹.toEuclideanLin b‖
        ≤ ‖M‖ * (‖M⁻¹‖ * ‖b‖) := mul_le_mul_of_nonneg_left hle (norm_nonneg M)
      _ = ‖M‖ * ‖M⁻¹‖ * ‖b‖ := by ring

/-- For nonsingular `M` and `b ≠ 0`, `precondAlpha M b ∈ Set.Icc 1 M.l2CondNumber`. -/
theorem precondAlpha_mem_Icc {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ} (hM : IsUnit M.det)
    {b : EuclideanSpace ℝ (Fin N)} (hb : b ≠ 0) :
    precondAlpha M b ∈ Set.Icc 1 M.l2CondNumber :=
  ⟨one_le_precondAlpha hM hb, precondAlpha_le_l2CondNumber M b⟩

/-- Left-preconditioned relative residual bound: for nonsingular `M` and `b ≠ 0`,
`‖A x - b‖ / ‖b‖ ≤ precondAlpha M b * (‖(M⁻¹ * A) x - M⁻¹ b‖ / ‖M⁻¹ b‖)`. -/
theorem relResidual_le_precondAlpha_mul {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ}
    (hM : IsUnit M.det) {b : EuclideanSpace ℝ (Fin N)} (hb : b ≠ 0)
    (A : Matrix (Fin N) (Fin N) ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    ‖A.toEuclideanLin x - b‖ / ‖b‖ ≤
      precondAlpha M b *
        (‖(M⁻¹ * A).toEuclideanLin x - M⁻¹.toEuclideanLin b‖ / ‖M⁻¹.toEuclideanLin b‖) := by
  have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have hMinv_b_pos : 0 < ‖M⁻¹.toEuclideanLin b‖ :=
    norm_pos_iff.mpr (inv_toEuclideanLin_ne_zero hM hb)
  have hne_nonempty : Nonempty (Fin N) := by
    by_contra h
    have hempty : IsEmpty (Fin N) := not_nonempty_iff.mp h
    exact hb (WithLp.ofLp_injective 2 (funext fun i ↦ hempty.elim i))
  have hM_unit : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).mpr hM
  have h1le : 1 ≤ M.l2CondNumber := Matrix.one_le_l2CondNumber hM_unit
  have hM_pos : 0 < ‖M‖ := by
    by_contra hle
    have h0 : ‖M‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg M)
    rw [Matrix.l2CondNumber_def, h0, zero_mul] at h1le
    linarith
  have hsand := (Matrix.norm_linearResidual_leftPrecond_sandwich (A := A) hM_unit hM_pos b x).1
  rw [Matrix.linearResidual_def, Matrix.linearResidual_def, norm_sub_rev,
    norm_sub_rev (M⁻¹.toEuclideanLin b)] at hsand
  have hbound : ‖A.toEuclideanLin x - b‖ ≤
      ‖M‖ * ‖(M⁻¹ * A).toEuclideanLin x - M⁻¹.toEuclideanLin b‖ := by
    rwa [inv_mul_eq_div, div_le_iff₀' hM_pos] at hsand
  rw [precondAlpha_def]
  calc ‖A.toEuclideanLin x - b‖ / ‖b‖
      ≤ (‖M‖ * ‖(M⁻¹ * A).toEuclideanLin x - M⁻¹.toEuclideanLin b‖) / ‖b‖ :=
        div_le_div_of_nonneg_right hbound hb_pos.le
    _ = (‖M‖ * ‖M⁻¹.toEuclideanLin b‖ / ‖b‖) *
          (‖(M⁻¹ * A).toEuclideanLin x - M⁻¹.toEuclideanLin b‖ / ‖M⁻¹.toEuclideanLin b‖) := by
        have hne : ‖M⁻¹.toEuclideanLin b‖ ≠ 0 := hMinv_b_pos.ne'
        field_simp

/-- Preconditioned tolerance transfer: if the left-preconditioned relative residual is at most
`δ / precondAlpha M b`, then the original relative residual is at most `δ`. -/
theorem relResidual_le_of_precond_relResidual_le {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ}
    (hM : IsUnit M.det) {b : EuclideanSpace ℝ (Fin N)} (hb : b ≠ 0)
    {A : Matrix (Fin N) (Fin N) ℝ} {x : EuclideanSpace ℝ (Fin N)} {δ : ℝ}
    (hpre : ‖(M⁻¹ * A).toEuclideanLin x - M⁻¹.toEuclideanLin b‖ / ‖M⁻¹.toEuclideanLin b‖ ≤
      δ / precondAlpha M b) :
    ‖A.toEuclideanLin x - b‖ / ‖b‖ ≤ δ := by
  have hα_pos : 0 < precondAlpha M b := zero_lt_one.trans_le (one_le_precondAlpha hM hb)
  calc ‖A.toEuclideanLin x - b‖ / ‖b‖
      ≤ precondAlpha M b *
          (‖(M⁻¹ * A).toEuclideanLin x - M⁻¹.toEuclideanLin b‖ / ‖M⁻¹.toEuclideanLin b‖) :=
        relResidual_le_precondAlpha_mul hM hb A x
    _ ≤ precondAlpha M b * (δ / precondAlpha M b) :=
        mul_le_mul_of_nonneg_left hpre hα_pos.le
    _ = δ := mul_div_cancel₀ δ hα_pos.ne'

end PreconditionedResidualBound

section DiagonalNormAndInexactNewton

open scoped Matrix.Norms.L2Operator

/-- The `ℓ₂` operator norm of a real diagonal matrix equals the `NNReal` supremum of `‖d j‖₊`. -/
theorem l2_opNorm_diagonal_eq_sup {J : ℕ} (d : Fin J → ℝ) :
    ‖Matrix.diagonal d‖ = ((Finset.sup Finset.univ (fun j ↦ ‖d j‖₊) : NNReal) : ℝ) := by
  rw [Matrix.l2_opNorm_diagonal, Pi.norm_def]

/-- For nonempty dimension `[NeZero J]`, the `ℓ₂` operator norm of `Matrix.diagonal d` equals
`Finset.univ.sup' Finset.univ_nonempty (fun j ↦ |d j|)`. -/
theorem l2_opNorm_diagonal_eq_sup' {J : ℕ} [NeZero J] (d : Fin J → ℝ) :
    ‖Matrix.diagonal d‖ = Finset.univ.sup' Finset.univ_nonempty (fun j ↦ |d j|) := by
  rw [Matrix.l2_opNorm_diagonal]
  refine le_antisymm ?_ ?_
  · rw [pi_norm_le_iff_of_nonneg]
    · exact fun j ↦ Finset.le_sup' (fun k ↦ |d k|) (Finset.mem_univ j)
    · exact Finset.le_sup'_of_le (fun j ↦ |d j|) (Finset.mem_univ 0) (abs_nonneg (d 0))
  · refine Finset.sup'_le _ _ fun j _ ↦ ?_
    simpa [Real.norm_eq_abs] using norm_le_pi_norm d j

/-- For `[NeZero J]` and everywhere nonzero `d : Fin J → ℝ`, the `ℓ₂` condition number of
`Matrix.diagonal d` equals `(sup' |d j|) / (inf' |d j|)`. -/
theorem l2CondNumber_diagonal_eq_div {J : ℕ} [NeZero J] {d : Fin J → ℝ} (hd : ∀ j, d j ≠ 0) :
    (Matrix.diagonal d).l2CondNumber =
      (Finset.univ.sup' Finset.univ_nonempty (fun j ↦ |d j|)) /
        (Finset.univ.inf' Finset.univ_nonempty (fun j ↦ |d j|)) := by
  have hinv : (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun j ↦ (d j)⁻¹) := by
    refine Matrix.inv_eq_left_inv ?_
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one (n := Fin J) (α := ℝ) using 2
    ext j; exact inv_mul_cancel₀ (hd j)
  rw [Matrix.l2CondNumber_def, l2_opNorm_diagonal_eq_sup' d, hinv, l2_opNorm_diagonal_eq_sup']
  have hinf_pos : 0 < Finset.univ.inf' Finset.univ_nonempty (fun j ↦ |d j|) := by
    rw [Finset.lt_inf'_iff]; exact fun j _ ↦ abs_pos.mpr (hd j)
  have hsup_inv : Finset.univ.sup' Finset.univ_nonempty (fun j ↦ |(d j)⁻¹|) =
      (Finset.univ.inf' Finset.univ_nonempty (fun j ↦ |d j|))⁻¹ := by
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun j _ ↦ ?_
      rw [abs_inv]
      exact inv_anti₀ hinf_pos (Finset.inf'_le (fun k ↦ |d k|) (Finset.mem_univ j))
    · obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun j ↦ |d j|)
      rw [hj₀, ← abs_inv]
      exact Finset.le_sup' (fun j ↦ |(d j)⁻¹|) (Finset.mem_univ j₀)
  rw [hsup_inv, div_eq_mul_inv]

/-- Preconditioned inexact-Newton tolerance `δ'(p, δ)` defined by
`precondNewtonTol m p δ = (‖g‖₂ / (‖Λ(p)‖₂ * ‖Λ(p)⁻¹ g‖₂)) * δ` where `g = m.combinedGrad p`. -/
noncomputable def precondNewtonTol {Θ : Type*} [MeasurableSpace Θ] {J F : ℕ}
    (m : MixedLogitModel Θ J F) (p : Fin J → ℝ) (δ : ℝ) : ℝ :=
  (‖WithLp.toLp 2 (m.combinedGrad p)‖ /
    (‖m.lambdaMat p‖ * ‖(m.lambdaMat p)⁻¹.toEuclideanLin (WithLp.toLp 2 (m.combinedGrad p))‖)) * δ

/-- Definitional formula for `precondNewtonTol`. -/
lemma precondNewtonTol_def {Θ : Type*} [MeasurableSpace Θ] {J F : ℕ}
    (m : MixedLogitModel Θ J F) (p : Fin J → ℝ) (δ : ℝ) :
    precondNewtonTol m p δ =
      (‖WithLp.toLp 2 (m.combinedGrad p)‖ /
        (‖m.lambdaMat p‖ *
          ‖(m.lambdaMat p)⁻¹.toEuclideanLin (WithLp.toLp 2 (m.combinedGrad p))‖)) * δ := rfl

/-- Relation between `precondNewtonTol` and `precondAlpha`. -/
lemma precondNewtonTol_eq_div_precondAlpha {Θ : Type*} [MeasurableSpace Θ] {J F : ℕ}
    (m : MixedLogitModel Θ J F) (p : Fin J → ℝ) (δ : ℝ) :
    precondNewtonTol m p δ =
      δ / precondAlpha (m.lambdaMat p) (WithLp.toLp 2 (m.combinedGrad p)) := by
  rw [precondNewtonTol_def, precondAlpha_def, div_div_eq_mul_div, div_mul_eq_mul_div, mul_comm δ]

/-- For `[NeZero J]`, `precondNewtonTol` displays `‖Λ(p)‖₂ = max_j |λ_j(p)|` explicitly. -/
theorem precondNewtonTol_eq_max_abs {Θ : Type*} [MeasurableSpace Θ] {J F : ℕ} [NeZero J]
    (m : MixedLogitModel Θ J F) (p : Fin J → ℝ) (δ : ℝ) :
    precondNewtonTol m p δ =
      (‖WithLp.toLp 2 (m.combinedGrad p)‖ /
        (Finset.univ.sup' Finset.univ_nonempty (fun j ↦ |m.lambdaDiag p j|) *
          ‖(m.lambdaMat p)⁻¹.toEuclideanLin (WithLp.toLp 2 (m.combinedGrad p))‖)) * δ := by
  rw [precondNewtonTol_def, MixedLogitModel.lambdaMat_def, l2_opNorm_diagonal_eq_sup']

private lemma isUnit_lambdaMat_det {Θ : Type*} [MeasurableSpace Θ] {J F : ℕ}
    (m : MixedLogitModel Θ J F) {p : Fin J → ℝ} (hlam : ∀ j, m.lambdaDiag p j ≠ 0) :
    IsUnit (m.lambdaMat p).det := by
  rw [MixedLogitModel.lambdaMat_def, Matrix.det_diagonal, isUnit_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ hlam j

private lemma toLp_combinedGrad_ne_zero {Θ : Type*} [MeasurableSpace Θ] {J F : ℕ}
    {m : MixedLogitModel Θ J F} {p : Fin J → ℝ} (hg : m.combinedGrad p ≠ 0) :
    WithLp.toLp 2 (m.combinedGrad p) ≠ 0 := fun h0 ↦ hg (congrArg WithLp.ofLp h0)

/-- The preconditioned inexact Newton tolerance satisfies `precondNewtonTol m p δ ≤ δ` whenever
`Λ(p)` is nonsingular, `m.combinedGrad p ≠ 0`, and `0 ≤ δ`. -/
theorem precondNewtonTol_le {Θ : Type*} [MeasurableSpace Θ] {J F : ℕ}
    (m : MixedLogitModel Θ J F) {p : Fin J → ℝ} (hlam : ∀ j, m.lambdaDiag p j ≠ 0)
    (hg : m.combinedGrad p ≠ 0) {δ : ℝ} (hδ : 0 ≤ δ) :
    precondNewtonTol m p δ ≤ δ := by
  rw [precondNewtonTol_eq_div_precondAlpha]
  exact div_le_self hδ
    (one_le_precondAlpha (isUnit_lambdaMat_det m hlam) (toLp_combinedGrad_ne_zero hg))

/-- Satisfaction of the preconditioned inexact Newton condition with tolerance
`precondNewtonTol m p δ` implies satisfaction of the unpreconditioned inexact Newton condition
with tolerance `δ`. -/
theorem inexactNewton_of_precondInexactNewton {Θ : Type*} [MeasurableSpace Θ] {J F : ℕ}
    (m : MixedLogitModel Θ J F) {p : Fin J → ℝ} (hlam : ∀ j, m.lambdaDiag p j ≠ 0)
    (hg : m.combinedGrad p ≠ 0) (DF : Matrix (Fin J) (Fin J) ℝ)
    (s : EuclideanSpace ℝ (Fin J)) {δ : ℝ}
    (hpre : ‖(m.lambdaMat p)⁻¹.toEuclideanLin (WithLp.toLp 2 (m.combinedGrad p)) +
        ((m.lambdaMat p)⁻¹ * DF).toEuclideanLin s‖ ≤
      precondNewtonTol m p δ *
        ‖(m.lambdaMat p)⁻¹.toEuclideanLin (WithLp.toLp 2 (m.combinedGrad p))‖) :
    ‖WithLp.toLp 2 (m.combinedGrad p) + DF.toEuclideanLin s‖ ≤
      δ * ‖WithLp.toLp 2 (m.combinedGrad p)‖ := by
  let g : EuclideanSpace ℝ (Fin J) := WithLp.toLp 2 (m.combinedGrad p)
  have hg_ne : g ≠ 0 := toLp_combinedGrad_ne_zero hg
  have hdet : IsUnit (m.lambdaMat p).det := isUnit_lambdaMat_det m hlam
  have hMinv_g_pos : 0 < ‖(m.lambdaMat p)⁻¹.toEuclideanLin g‖ :=
    norm_pos_iff.mpr (inv_toEuclideanLin_ne_zero hdet hg_ne)
  have hrel_pre : ‖((m.lambdaMat p)⁻¹ * DF).toEuclideanLin (-s) -
      (m.lambdaMat p)⁻¹.toEuclideanLin g‖ / ‖(m.lambdaMat p)⁻¹.toEuclideanLin g‖ ≤
      δ / precondAlpha (m.lambdaMat p) g := by
    rw [← precondNewtonTol_eq_div_precondAlpha, div_le_iff₀ hMinv_g_pos]
    have hnorm_eq : ‖((m.lambdaMat p)⁻¹ * DF).toEuclideanLin (-s) -
        (m.lambdaMat p)⁻¹.toEuclideanLin g‖ =
        ‖(m.lambdaMat p)⁻¹.toEuclideanLin g + ((m.lambdaMat p)⁻¹ * DF).toEuclideanLin s‖ := by
      rw [map_neg, ← neg_add', norm_neg, add_comm]
    rwa [hnorm_eq]
  have hrel := relResidual_le_of_precond_relResidual_le hdet hg_ne hrel_pre
  have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg_ne
  have hnorm_orig : ‖g + DF.toEuclideanLin s‖ = ‖DF.toEuclideanLin (-s) - g‖ := by
    rw [map_neg, ← neg_add', norm_neg, add_comm]
  rw [hnorm_orig, ← div_le_iff₀ hg_pos]
  exact hrel

/-- Condition-number bound on the relative Newton residual from the preconditioned relative
residual tolerance `δ'`. -/
theorem relResidual_combinedGrad_le_l2CondNumber_mul {Θ : Type*} [MeasurableSpace Θ] {J F : ℕ}
    (m : MixedLogitModel Θ J F) {p : Fin J → ℝ} (hlam : ∀ j, m.lambdaDiag p j ≠ 0)
    (hg : m.combinedGrad p ≠ 0) (DF : Matrix (Fin J) (Fin J) ℝ)
    (s : EuclideanSpace ℝ (Fin J)) {δ' : ℝ}
    (hpre : ‖(m.lambdaMat p)⁻¹.toEuclideanLin (WithLp.toLp 2 (m.combinedGrad p)) +
        ((m.lambdaMat p)⁻¹ * DF).toEuclideanLin s‖ ≤
      δ' * ‖(m.lambdaMat p)⁻¹.toEuclideanLin (WithLp.toLp 2 (m.combinedGrad p))‖) :
    ‖WithLp.toLp 2 (m.combinedGrad p) + DF.toEuclideanLin s‖ /
      ‖WithLp.toLp 2 (m.combinedGrad p)‖ ≤ (m.lambdaMat p).l2CondNumber * δ' := by
  let g : EuclideanSpace ℝ (Fin J) := WithLp.toLp 2 (m.combinedGrad p)
  have hg_ne : g ≠ 0 := toLp_combinedGrad_ne_zero hg
  have hdet : IsUnit (m.lambdaMat p).det := isUnit_lambdaMat_det m hlam
  have hMinv_g_pos : 0 < ‖(m.lambdaMat p)⁻¹.toEuclideanLin g‖ :=
    norm_pos_iff.mpr (inv_toEuclideanLin_ne_zero hdet hg_ne)
  have hδ'_nonneg : 0 ≤ δ' :=
    nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hpre) hMinv_g_pos
  have hrel_pre : ‖((m.lambdaMat p)⁻¹ * DF).toEuclideanLin (-s) -
      (m.lambdaMat p)⁻¹.toEuclideanLin g‖ / ‖(m.lambdaMat p)⁻¹.toEuclideanLin g‖ ≤ δ' := by
    rw [div_le_iff₀ hMinv_g_pos, map_neg, ← neg_add', norm_neg, add_comm]
    exact hpre
  have hbound := relResidual_le_precondAlpha_mul hdet hg_ne DF (-s)
  have hnorm_orig : ‖g + DF.toEuclideanLin s‖ = ‖DF.toEuclideanLin (-s) - g‖ := by
    rw [map_neg, ← neg_add', norm_neg, add_comm]
  rw [hnorm_orig]
  calc ‖DF.toEuclideanLin (-s) - g‖ / ‖g‖
      ≤ precondAlpha (m.lambdaMat p) g *
          (‖((m.lambdaMat p)⁻¹ * DF).toEuclideanLin (-s) - (m.lambdaMat p)⁻¹.toEuclideanLin g‖ /
            ‖(m.lambdaMat p)⁻¹.toEuclideanLin g‖) := hbound
    _ ≤ precondAlpha (m.lambdaMat p) g * δ' :=
        mul_le_mul_of_nonneg_left hrel_pre (div_nonneg (by positivity) (norm_nonneg _))
    _ ≤ (m.lambdaMat p).l2CondNumber * δ' :=
        mul_le_mul_of_nonneg_right (precondAlpha_le_l2CondNumber (m.lambdaMat p) g) hδ'_nonneg

end DiagonalNormAndInexactNewton

section GMRESHookstepTheory

/-- Local trust-region quadratic model
$\hat{m}_x(s) = \frac{1}{2} \|F + DF \cdot s\|_2^2$. -/
noncomputable def localModel {J : ℕ} (F : EuclideanSpace ℝ (Fin J))
    (DF : Matrix (Fin J) (Fin J) ℝ) (s : EuclideanSpace ℝ (Fin J)) : ℝ :=
  (1 / 2) * ‖F + DF.toEuclideanLin s‖ ^ 2

/-- Definitional formula for `localModel`. -/
lemma localModel_def {J : ℕ} (F : EuclideanSpace ℝ (Fin J)) (DF : Matrix (Fin J) (Fin J) ℝ)
    (s : EuclideanSpace ℝ (Fin J)) :
    localModel F DF s = (1 / 2) * ‖F + DF.toEuclideanLin s‖ ^ 2 := rfl

private lemma inner_toEuclideanLin_eq_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin n)) :
    inner ℝ u (A.toEuclideanLin v) = inner ℝ (Aᵀ.toEuclideanLin u) v := by
  have h1 : inner ℝ u (A.toEuclideanLin v) = dotProduct u.ofLp (A *ᵥ v.ofLp) := by
    rw [PiLp.inner_apply]
    simp [dotProduct, Matrix.toLpLin_apply, mul_comm]
  have h2 : inner ℝ (Aᵀ.toEuclideanLin u) v = dotProduct (Aᵀ *ᵥ u.ofLp) v.ofLp := by
    rw [PiLp.inner_apply]
    simp [dotProduct, Matrix.toLpLin_apply, mul_comm]
  rw [h1, h2, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]

/-- Expansion of the local trust-region quadratic model:
`localModel F DF s = (1 / 2) * ‖F‖ ^ 2 + inner ℝ (DFᵀ F) s + (1 / 2) * inner ℝ s ((DFᵀ * DF) s)`. -/
theorem localModel_eq {J : ℕ} (F : EuclideanSpace ℝ (Fin J)) (DF : Matrix (Fin J) (Fin J) ℝ)
    (s : EuclideanSpace ℝ (Fin J)) :
    localModel F DF s = (1 / 2) * ‖F‖ ^ 2 + inner ℝ (DFᵀ.toEuclideanLin F) s +
      (1 / 2) * inner ℝ s ((DFᵀ * DF).toEuclideanLin s) := by
  have hmul : (DFᵀ * DF).toEuclideanLin s = DFᵀ.toEuclideanLin (DF.toEuclideanLin s) :=
    WithLp.ofLp_injective 2 (by
      change (DFᵀ * DF) *ᵥ s.ofLp = DFᵀ *ᵥ (DF *ᵥ s.ofLp)
      rw [Matrix.mulVec_mulVec])
  have hsq : ‖DF.toEuclideanLin s‖ ^ 2 = inner ℝ s ((DFᵀ * DF).toEuclideanLin s) := by
    rw [← real_inner_self_eq_norm_sq, inner_toEuclideanLin_eq_transpose DF (DF.toEuclideanLin s) s,
      ← hmul, real_inner_comm]
  rw [localModel_def, norm_add_sq_real, inner_toEuclideanLin_eq_transpose DF F s, hsq]
  ring

/-- Subspace trust-region global optimality: for any `Q` with orthonormal columns, any `y`
solving the damped subspace normal equations with `μ ≥ 0` and complementarity
`(μ = 0 ∧ ‖y‖ ≤ δ) ∨ (0 < μ ∧ ‖y‖ = δ)` globally minimizes `localModel F DF (Q y')` over all
`‖y'‖ ≤ δ`, with `‖Q y‖ = ‖y‖ ≤ δ`. -/
theorem localModel_subspace_le_of_damped_normal_eq {J n : ℕ}
    {F : EuclideanSpace ℝ (Fin J)} {DF : Matrix (Fin J) (Fin J) ℝ}
    {Q : Matrix (Fin J) (Fin n) ℝ} (hQ : Q.IsUnitaryCols)
    {y : EuclideanSpace ℝ (Fin n)} {μ δ : ℝ} (hμ : 0 ≤ μ)
    (hnorm_eq : (Qᵀ * DFᵀ * DF * Q + μ • 1) *ᵥ y.ofLp + Qᵀ *ᵥ (DFᵀ *ᵥ F.ofLp) = 0)
    (hcomp : (μ = 0 ∧ ‖y‖ ≤ δ) ∨ (0 < μ ∧ ‖y‖ = δ)) :
    ‖Q.toEuclideanLin y‖ = ‖y‖ ∧ ‖Q.toEuclideanLin y‖ ≤ δ ∧
      ∀ y' : EuclideanSpace ℝ (Fin n), ‖y'‖ ≤ δ →
        localModel F DF (Q.toEuclideanLin y) ≤ localModel F DF (Q.toEuclideanLin y') := by
  have hQy_norm : ‖Q.toEuclideanLin y‖ = ‖y‖ := hQ.norm_toEuclideanLin y
  have hy_le : ‖y‖ ≤ δ := by
    rcases hcomp with ⟨_, hle⟩ | ⟨_, heq⟩
    · exact hle
    · exact heq.le
  refine ⟨hQy_norm, hQy_norm.trans_le hy_le, fun y' hy' ↦ ?_⟩
  let d : EuclideanSpace ℝ (Fin n) := y' - y
  let r : EuclideanSpace ℝ (Fin J) := F + DF.toEuclideanLin (Q.toEuclideanLin y)
  let w : EuclideanSpace ℝ (Fin J) := (DF * Q).toEuclideanLin d
  have hy'_eq : F + DF.toEuclideanLin (Q.toEuclideanLin y') = r + w := by
    apply WithLp.ofLp_injective 2
    change F.ofLp + DF *ᵥ (Q *ᵥ y'.ofLp) =
      (F.ofLp + DF *ᵥ (Q *ᵥ y.ofLp)) + (DF * Q) *ᵥ (y'.ofLp - y.ofLp)
    rw [Matrix.mulVec_sub, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    abel
  have hgrad : (DF * Q)ᵀ.toEuclideanLin r = -(μ • y) := by
    apply WithLp.ofLp_injective 2
    change (DF * Q)ᵀ *ᵥ (F.ofLp + DF *ᵥ (Q *ᵥ y.ofLp)) = -(μ • y.ofLp)
    have hvec : (Qᵀ * DFᵀ * DF * Q) *ᵥ y.ofLp + Qᵀ *ᵥ (DFᵀ *ᵥ F.ofLp) + μ • y.ofLp = 0 := by
      simpa [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, add_assoc, add_comm]
        using hnorm_eq
    have hlhs : (DF * Q)ᵀ *ᵥ (F.ofLp + DF *ᵥ (Q *ᵥ y.ofLp)) =
        (Qᵀ * DFᵀ * DF * Q) *ᵥ y.ofLp + Qᵀ *ᵥ (DFᵀ *ᵥ F.ofLp) := by
      rw [Matrix.transpose_mul, Matrix.mulVec_add, add_comm]
      simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [hlhs, eq_neg_iff_add_eq_zero]
    exact hvec
  have hinner_rw : inner ℝ r w = -μ * inner ℝ y d := by
    rw [inner_toEuclideanLin_eq_transpose (DF * Q) r d, hgrad, inner_neg_left,
      real_inner_smul_left]
    ring
  have hdiff : localModel F DF (Q.toEuclideanLin y') - localModel F DF (Q.toEuclideanLin y) =
      -μ * inner ℝ y d + (1 / 2) * ‖w‖ ^ 2 := by
    rw [localModel_def, localModel_def, hy'_eq, norm_add_sq_real, hinner_rw]
    ring
  have hyd : -2 * inner ℝ y d = ‖y‖ ^ 2 - ‖y'‖ ^ 2 + ‖d‖ ^ 2 := by
    have hnorm_y' : ‖y'‖ ^ 2 = ‖y + d‖ ^ 2 := by simp [d]
    rw [hnorm_y', norm_add_sq_real]
    ring
  have hterm1 : 0 ≤ -μ * inner ℝ y d := by
    have heq : -μ * inner ℝ y d = (μ / 2) * (-2 * inner ℝ y d) := by ring
    rw [heq, hyd]
    rcases hcomp with ⟨hμ0, _⟩ | ⟨_, hy_eq⟩
    · simp [hμ0]
    · have hsq_le : ‖y'‖ ^ 2 ≤ ‖y‖ ^ 2 :=
        (sq_le_sq₀ (norm_nonneg y') (norm_nonneg y)).mpr (hy'.trans_eq hy_eq.symm)
      exact mul_nonneg (div_nonneg hμ zero_le_two) (by linarith [sq_nonneg ‖d‖])
  linarith [sq_nonneg ‖w‖]

/-- Full-space trust-region global optimality: if `0 ≤ μ`, `s` solves the Levenberg–Marquardt
damped normal equations, and `(μ = 0 ∧ ‖s‖ ≤ δ) ∨ (0 < μ ∧ ‖s‖ = δ)`, then `s` globally
minimizes `localModel F DF` over the closed ball `{s' | ‖s'‖ ≤ δ}`. -/
theorem localModel_le_of_damped_normal_eq {J : ℕ}
    {F : EuclideanSpace ℝ (Fin J)} {DF : Matrix (Fin J) (Fin J) ℝ}
    {s : EuclideanSpace ℝ (Fin J)} {μ δ : ℝ} (hμ : 0 ≤ μ)
    (hnorm_eq : (DFᵀ * DF + μ • 1) *ᵥ s.ofLp + DFᵀ *ᵥ F.ofLp = 0)
    (hcomp : (μ = 0 ∧ ‖s‖ ≤ δ) ∨ (0 < μ ∧ ‖s‖ = δ)) :
    ∀ s' : EuclideanSpace ℝ (Fin J), ‖s'‖ ≤ δ → localModel F DF s ≤ localModel F DF s' := by
  have hone_lin : ∀ v : EuclideanSpace ℝ (Fin J),
      (1 : Matrix (Fin J) (Fin J) ℝ).toEuclideanLin v = v := fun v ↦
    WithLp.ofLp_injective 2 (Matrix.one_mulVec v.ofLp)
  have hnorm1 : ((1 : Matrix (Fin J) (Fin J) ℝ)ᵀ * DFᵀ * DF * 1 + μ • 1) *ᵥ s.ofLp +
      (1 : Matrix (Fin J) (Fin J) ℝ)ᵀ *ᵥ (DFᵀ *ᵥ F.ofLp) = 0 := by
    simpa [Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, Matrix.one_mulVec] using hnorm_eq
  intro s' hs'
  simpa only [hone_lin] using
    (localModel_subspace_le_of_damped_normal_eq Matrix.isUnitaryCols_one hμ hnorm1 hcomp).2.2
      s' hs'

/-- Scalar factor `β = -householderPhase (F 0) * ‖F‖` produced by the initial Householder
reflector in GMRES started at zero. -/
noncomputable def householderGMRESBeta {J : ℕ} [NeZero J]
    (F : EuclideanSpace ℝ (Fin J)) : ℝ :=
  Matrix.householderTarget 0 F

/-- Explicit formula for `householderGMRESBeta`. -/
lemma householderGMRESBeta_def {J : ℕ} [NeZero J] (F : EuclideanSpace ℝ (Fin J)) :
    householderGMRESBeta F = -Matrix.householderPhase (F.ofLp 0) * ‖F‖ :=
  Matrix.householderTarget_def 0 F

/-- The magnitude of `householderGMRESBeta F` equals `‖F‖`. -/
theorem abs_householderGMRESBeta {J : ℕ} [NeZero J] (F : EuclideanSpace ℝ (Fin J)) :
    |householderGMRESBeta F| = ‖F‖ := by
  simpa only [householderGMRESBeta, Real.norm_eq_abs] using Matrix.norm_householderTarget 0 F

/-- First Householder reflector `P⁽¹⁾` in Householder GMRES started at zero. -/
noncomputable def householderGMRESFirstReflector {J : ℕ} [NeZero J]
    (F : EuclideanSpace ℝ (Fin J)) : Matrix (Fin J) (Fin J) ℝ :=
  Matrix.householder (Matrix.householderElimVec 0 F)

/-- Definitional formula for `householderGMRESFirstReflector`. -/
lemma householderGMRESFirstReflector_def {J : ℕ} [NeZero J]
    (F : EuclideanSpace ℝ (Fin J)) :
    householderGMRESFirstReflector F = Matrix.householder (Matrix.householderElimVec 0 F) := rfl

/-- The initial Householder reflector maps `F` to `householderGMRESBeta F • e₀` and belongs to
`Matrix.unitaryGroup (Fin J) ℝ`. -/
theorem householderGMRESFirstReflector_toEuclideanLin {J : ℕ} [NeZero J]
    (F : EuclideanSpace ℝ (Fin J)) :
    (householderGMRESFirstReflector F).toEuclideanLin F =
      householderGMRESBeta F • EuclideanSpace.single 0 1 ∧
      householderGMRESFirstReflector F ∈ Matrix.unitaryGroup (Fin J) ℝ :=
  ⟨Matrix.householder_householderElimVec_toEuclideanLin 0 F,
    Matrix.householder_mem_unitaryGroup _⟩

/-- Any subsequent Householder reflector generated by `v` with `v.ofLp 0 = 0` fixes `e₀` and
belongs to `Matrix.unitaryGroup (Fin J) ℝ`. -/
theorem householder_toEuclideanLin_single_zero_of_apply_zero {J : ℕ} [NeZero J]
    {v : EuclideanSpace ℝ (Fin J)} (hv : v.ofLp 0 = 0) :
    (Matrix.householder v).toEuclideanLin (EuclideanSpace.single 0 1) =
      EuclideanSpace.single 0 1 ∧
      Matrix.householder v ∈ Matrix.unitaryGroup (Fin J) ℝ := by
  refine ⟨Matrix.householder_toEuclideanLin_of_inner_eq_zero ?_,
    Matrix.householder_mem_unitaryGroup v⟩
  rw [PiLp.inner_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  by_cases hi : i = 0
  · subst hi; simp [hv]
  · have hsingle : (EuclideanSpace.single (0 : Fin J) (1 : ℝ)).ofLp i = 0 := by
      change (PiLp.single 2 (0 : Fin J) (1 : ℝ) : EuclideanSpace ℝ (Fin J)).ofLp i = 0
      rw [PiLp.single_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hi]
    rw [hsingle, inner_zero_right]

/-- The `(n + 1)`-column Householder GMRES basis `Q⁽ⁿ⁺¹⁾` generated by `P⁽¹⁾` and subsequent
orthogonal transformations `P_rest`. -/
noncomputable def householderGMRESBasis {J n : ℕ} [NeZero J]
    (F : EuclideanSpace ℝ (Fin J)) (P_rest : List (Matrix (Fin J) (Fin J) ℝ))
    (hn : n + 1 ≤ J) : Matrix (Fin J) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j ↦
    (householderGMRESFirstReflector F * P_rest.prod) i ⟨j.1, lt_of_lt_of_le j.2 hn⟩

/-- Definitional formula for `householderGMRESBasis`. -/
lemma householderGMRESBasis_def {J n : ℕ} [NeZero J]
    (F : EuclideanSpace ℝ (Fin J)) (P_rest : List (Matrix (Fin J) (Fin J) ℝ))
    (hn : n + 1 ≤ J) :
    householderGMRESBasis F P_rest hn =
      Matrix.of fun i j ↦
        (householderGMRESFirstReflector F * P_rest.prod) i ⟨j.1, lt_of_lt_of_le j.2 hn⟩ := rfl

/-- Orthonormality of the columns of `householderGMRESBasis F P_rest hn`. -/
theorem householderGMRESBasis_isUnitaryCols {J n : ℕ} [NeZero J]
    (F : EuclideanSpace ℝ (Fin J)) (P_rest : List (Matrix (Fin J) (Fin J) ℝ))
    (hn : n + 1 ≤ J) (hP : ∀ P ∈ P_rest, P ∈ Matrix.unitaryGroup (Fin J) ℝ) :
    (householderGMRESBasis F P_rest hn).IsUnitaryCols := by
  have hprod : P_rest.prod ∈ Matrix.unitaryGroup (Fin J) ℝ := Submonoid.list_prod_mem _ hP
  have hU : householderGMRESFirstReflector F * P_rest.prod ∈ Matrix.unitaryGroup (Fin J) ℝ :=
    Submonoid.mul_mem _ (householderGMRESFirstReflector_toEuclideanLin F).2 hprod
  have hUtU : (householderGMRESFirstReflector F * P_rest.prod)ᵀ *
      (householderGMRESFirstReflector F * P_rest.prod) = 1 :=
    Matrix.isUnitaryCols_iff.mp (Matrix.IsUnitaryCols.of_mem_unitaryGroup hU)
  rw [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial]
  ext j₁ j₂
  let j₁' : Fin J := ⟨j₁.1, lt_of_lt_of_le j₁.2 hn⟩
  let j₂' : Fin J := ⟨j₂.1, lt_of_lt_of_le j₂.2 hn⟩
  have hentry := congr_fun (congr_fun hUtU j₁') j₂'
  have h1 : ((householderGMRESBasis F P_rest hn)ᵀ * householderGMRESBasis F P_rest hn) j₁ j₂ =
      ((householderGMRESFirstReflector F * P_rest.prod)ᵀ *
        (householderGMRESFirstReflector F * P_rest.prod)) j₁' j₂' := by
    simp only [householderGMRESBasis_def, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.of_apply, j₁', j₂']
  have h2 : (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) j₁ j₂ =
      (1 : Matrix (Fin J) (Fin J) ℝ) j₁' j₂' := by
    simp only [Matrix.one_apply, j₁', j₂', Fin.ext_iff]
  rw [h1, h2, hentry]

/-- Action of `(householderGMRESBasis F P_rest hn)ᵀ` on `F`: when each `P ∈ P_rest` is orthogonal
and fixes `e₀`, `(Q⁽ⁿ⁺¹⁾)ᵀ F = householderGMRESBeta F • e₀`. -/
theorem householderGMRESBasis_transpose_mulVec {J n : ℕ} [NeZero J]
    (F : EuclideanSpace ℝ (Fin J)) (P_rest : List (Matrix (Fin J) (Fin J) ℝ))
    (hn : n + 1 ≤ J)
    (hP : ∀ P ∈ P_rest, P ∈ Matrix.unitaryGroup (Fin J) ℝ ∧
      P.toEuclideanLin (EuclideanSpace.single 0 1) = EuclideanSpace.single 0 1) :
    (householderGMRESBasis F P_rest hn)ᵀ *ᵥ F.ofLp =
      householderGMRESBeta F • Pi.single 0 1 := by
  have hsingle : (EuclideanSpace.single (0 : Fin J) (1 : ℝ)).ofLp =
      (Pi.single 0 1 : Fin J → ℝ) := by
    ext i
    have hpi : (EuclideanSpace.single (0 : Fin J) (1 : ℝ)).ofLp i =
        if i = 0 then (1 : ℝ) else 0 := by
      change (PiLp.single 2 (0 : Fin J) (1 : ℝ) : EuclideanSpace ℝ (Fin J)).ofLp i = _
      rw [PiLp.single_apply]
    rw [hpi]
    by_cases hi : i = 0
    · subst hi; simp
    · simp [hi]
  have hlist : ∀ L : List (Matrix (Fin J) (Fin J) ℝ),
      (∀ P ∈ L, P ∈ Matrix.unitaryGroup (Fin J) ℝ ∧
        P.toEuclideanLin (EuclideanSpace.single 0 1) = EuclideanSpace.single 0 1) →
      L.prodᵀ *ᵥ (Pi.single 0 1 : Fin J → ℝ) = Pi.single 0 1 := by
    intro L
    induction L with
    | nil => intro _; rw [List.prod_nil, Matrix.transpose_one, Matrix.one_mulVec]
    | cons P Ps ih =>
      intro hL
      obtain ⟨hP_unit, hP_fix⟩ := hL P List.mem_cons_self
      have hPtP : Pᵀ * P = 1 :=
        Matrix.isUnitaryCols_iff.mp (Matrix.IsUnitaryCols.of_mem_unitaryGroup hP_unit)
      have hP_vec : P *ᵥ (Pi.single 0 1 : Fin J → ℝ) = Pi.single 0 1 := by
        have h' := congrArg WithLp.ofLp hP_fix
        rw [Matrix.toLpLin_apply, hsingle] at h'
        exact h'
      have hPt_vec : Pᵀ *ᵥ (Pi.single 0 1 : Fin J → ℝ) = Pi.single 0 1 := by
        calc Pᵀ *ᵥ (Pi.single 0 1 : Fin J → ℝ)
            = Pᵀ *ᵥ (P *ᵥ Pi.single 0 1) := by rw [hP_vec]
          _ = (Pᵀ * P) *ᵥ Pi.single 0 1 := by rw [Matrix.mulVec_mulVec]
          _ = Pi.single 0 1 := by rw [hPtP, Matrix.one_mulVec]
      rw [List.prod_cons, Matrix.transpose_mul, ← Matrix.mulVec_mulVec, hPt_vec]
      exact ih fun Q hQ ↦ hL Q (List.mem_cons_of_mem P hQ)
  have hP1_symm : (householderGMRESFirstReflector F)ᵀ = householderGMRESFirstReflector F := by
    simpa [householderGMRESFirstReflector_def] using
      Matrix.conjTranspose_householder (Matrix.householderElimVec 0 F)
  have hP1_vec : householderGMRESFirstReflector F *ᵥ F.ofLp =
      householderGMRESBeta F • (Pi.single 0 1 : Fin J → ℝ) := by
    have h' := congrArg WithLp.ofLp (householderGMRESFirstReflector_toEuclideanLin F).1
    rw [Matrix.toLpLin_apply, WithLp.ofLp_smul, hsingle] at h'
    exact h'
  have hfull : (householderGMRESFirstReflector F * P_rest.prod)ᵀ *ᵥ F.ofLp =
      householderGMRESBeta F • (Pi.single 0 1 : Fin J → ℝ) := by
    rw [Matrix.transpose_mul, ← Matrix.mulVec_mulVec, hP1_symm, hP1_vec,
      Matrix.mulVec_smul, hlist P_rest hP]
  ext j
  have hj := congr_fun hfull ⟨j.1, lt_of_lt_of_le j.2 hn⟩
  have hcol : ((householderGMRESBasis F P_rest hn)ᵀ *ᵥ F.ofLp) j =
      ((householderGMRESFirstReflector F * P_rest.prod)ᵀ *ᵥ F.ofLp)
        ⟨j.1, lt_of_lt_of_le j.2 hn⟩ := by
    simp [householderGMRESBasis_def, Matrix.mulVec, dotProduct]
  rw [hcol, hj]
  by_cases hj0 : j.1 = 0
  · simp [show j = 0 from Fin.ext hj0]
  · have hj_ne : j ≠ 0 := fun h ↦ hj0 (congrArg Fin.val h)
    have hj'_ne : (⟨j.1, lt_of_lt_of_le j.2 hn⟩ : Fin J) ≠ 0 :=
      fun h ↦ hj0 (congrArg Fin.val h)
    simp [Pi.single_eq_of_ne hj_ne, Pi.single_eq_of_ne hj'_ne]

private lemma gmres_gram_eq {J n : ℕ} {DF : Matrix (Fin J) (Fin J) ℝ}
    {Q : Matrix (Fin J) (Fin n) ℝ} {Q1 : Matrix (Fin J) (Fin (n + 1)) ℝ}
    {H_tilde : Matrix (Fin (n + 1)) (Fin n) ℝ}
    (harnoldi : DF * Q = Q1 * H_tilde) (hQ1 : Q1ᵀ * Q1 = 1) :
    Qᵀ * DFᵀ * DF * Q = H_tildeᵀ * H_tilde := by
  calc Qᵀ * DFᵀ * DF * Q
      = (DF * Q)ᵀ * (DF * Q) := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = H_tildeᵀ * (Q1ᵀ * Q1) * H_tilde := by
        rw [harnoldi, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    _ = H_tildeᵀ * H_tilde := by rw [hQ1, Matrix.mul_one]

private lemma gmres_rhs_eq {J n : ℕ} {DF : Matrix (Fin J) (Fin J) ℝ}
    {Q : Matrix (Fin J) (Fin n) ℝ} {Q1 : Matrix (Fin J) (Fin (n + 1)) ℝ}
    {H_tilde : Matrix (Fin (n + 1)) (Fin n) ℝ} {F : EuclideanSpace ℝ (Fin J)} {β : ℝ}
    (harnoldi : DF * Q = Q1 * H_tilde) (hF : Q1ᵀ *ᵥ F.ofLp = β • Pi.single 0 1) :
    Qᵀ *ᵥ (DFᵀ *ᵥ F.ofLp) = β • (H_tildeᵀ *ᵥ Pi.single 0 1) := by
  calc Qᵀ *ᵥ (DFᵀ *ᵥ F.ofLp)
      = (DF * Q)ᵀ *ᵥ F.ofLp := by rw [Matrix.mulVec_mulVec, Matrix.transpose_mul]
    _ = H_tildeᵀ *ᵥ (Q1ᵀ *ᵥ F.ofLp) := by
        rw [harnoldi, Matrix.transpose_mul, Matrix.mulVec_mulVec]
    _ = β • (H_tildeᵀ *ᵥ Pi.single 0 1) := by rw [hF, Matrix.mulVec_smul]

/-- Rectangular Arnoldi Gram reduction: if `DF.IsRectArnoldi Q1 H̃`, then
`(Q1.firstCols)ᵀ * DFᵀ * DF * Q1.firstCols = H̃ᵀ * H̃`. -/
theorem isRectArnoldi_gram_eq {J n : ℕ} {DF : Matrix (Fin J) (Fin J) ℝ}
    {Q1 : Matrix (Fin J) (Fin (n + 1)) ℝ} {H_tilde : Matrix (Fin (n + 1)) (Fin n) ℝ}
    (harnoldi : DF.IsRectArnoldi Q1 H_tilde) :
    (Q1.firstCols)ᵀ * DFᵀ * DF * Q1.firstCols = H_tildeᵀ * H_tilde := by
  rcases Matrix.isRectArnoldi_iff.mp harnoldi with ⟨hQ1, _, hAQ⟩
  exact gmres_gram_eq hAQ (Matrix.isUnitaryCols_iff.mp hQ1)

/-- Rectangular Arnoldi right-hand-side reduction: if `DF.IsRectArnoldi Q1 H̃` and
`Q1ᵀ *ᵥ F.ofLp = β • Pi.single 0 1`, then
`(Q1.firstCols)ᵀ *ᵥ (DFᵀ *ᵥ F.ofLp) = β • (H̃ᵀ *ᵥ Pi.single 0 1)`. -/
theorem isRectArnoldi_rhs_eq {J n : ℕ} {DF : Matrix (Fin J) (Fin J) ℝ}
    {Q1 : Matrix (Fin J) (Fin (n + 1)) ℝ} {H_tilde : Matrix (Fin (n + 1)) (Fin n) ℝ}
    {F : EuclideanSpace ℝ (Fin J)} {β : ℝ}
    (harnoldi : DF.IsRectArnoldi Q1 H_tilde) (hF : Q1ᵀ *ᵥ F.ofLp = β • Pi.single 0 1) :
    (Q1.firstCols)ᵀ *ᵥ (DFᵀ *ᵥ F.ofLp) = β • (H_tildeᵀ *ᵥ Pi.single 0 1) :=
  gmres_rhs_eq (Matrix.isRectArnoldi_iff.mp harnoldi).2.2 hF

/-- Spectral-coordinate GMRES hookstep vector
`r_i(μ) = -β * (σ_i / (σ_i^2 + μ)) * Ũ_{0, i}`. -/
noncomputable def hookstepR {n : ℕ} (σ : Fin n → ℝ) (U_tilde : Matrix (Fin (n + 1)) (Fin n) ℝ)
    (β μ : ℝ) : Fin n → ℝ :=
  fun i ↦ -β * (σ i / ((σ i) ^ 2 + μ)) * U_tilde 0 i

/-- Definitional formula for `hookstepR`. -/
lemma hookstepR_def {n : ℕ} (σ : Fin n → ℝ) (U_tilde : Matrix (Fin (n + 1)) (Fin n) ℝ)
    (β μ : ℝ) :
    hookstepR σ U_tilde β μ = fun i ↦ -β * (σ i / ((σ i) ^ 2 + μ)) * U_tilde 0 i := rfl

/-- Coordinate evaluation for `hookstepR`. -/
@[simp] lemma hookstepR_apply {n : ℕ} (σ : Fin n → ℝ)
    (U_tilde : Matrix (Fin (n + 1)) (Fin n) ℝ) (β μ : ℝ) (i : Fin n) :
    hookstepR σ U_tilde β μ i = -β * (σ i / ((σ i) ^ 2 + μ)) * U_tilde 0 i := rfl

/-- Krylov-coordinate GMRES hookstep vector `q(μ) = V *ᵥ hookstepR σ Ũ β μ`. -/
noncomputable def hookstepQ {n : ℕ} (V : Matrix (Fin n) (Fin n) ℝ) (σ : Fin n → ℝ)
    (U_tilde : Matrix (Fin (n + 1)) (Fin n) ℝ) (β μ : ℝ) : Fin n → ℝ :=
  V *ᵥ hookstepR σ U_tilde β μ

/-- Definitional formula for `hookstepQ`. -/
lemma hookstepQ_def {n : ℕ} (V : Matrix (Fin n) (Fin n) ℝ) (σ : Fin n → ℝ)
    (U_tilde : Matrix (Fin (n + 1)) (Fin n) ℝ) (β μ : ℝ) :
    hookstepQ V σ U_tilde β μ = V *ᵥ hookstepR σ U_tilde β μ := rfl

private lemma transpose_mulVec_single_zero {m n : ℕ} (M : Matrix (Fin (m + 1)) (Fin n) ℝ) :
    Mᵀ *ᵥ Pi.single 0 1 = fun i ↦ M 0 i := by
  ext i; simp [Matrix.mulVec_single]

/-- For every damping parameter `μ ≥ 0`, `hookstepQ V σ Ũ β μ` solves the damped normal equation
`(H̃ᵀ * H̃ + μ • 1) *ᵥ q + β • (H̃ᵀ *ᵥ Pi.single 0 1) = 0`. -/
theorem hookstepQ_solves_damped_normal_eq {n : ℕ} {H_tilde : Matrix (Fin (n + 1)) (Fin n) ℝ}
    {U_tilde : Matrix (Fin (n + 1)) (Fin n) ℝ} {V : Matrix (Fin n) (Fin n) ℝ} {σ : Fin n → ℝ}
    (hSVD : H_tilde = U_tilde * Matrix.diagonal σ * Vᵀ) (hU : U_tildeᵀ * U_tilde = 1)
    (hVtV : Vᵀ * V = 1) (hVVt : V * Vᵀ = 1) (hσ : ∀ i, 0 < σ i) (β : ℝ) {μ : ℝ} (hμ : 0 ≤ μ) :
    (H_tildeᵀ * H_tilde + μ • 1) *ᵥ hookstepQ V σ U_tilde β μ +
      β • (H_tildeᵀ *ᵥ Pi.single 0 1) = 0 := by
  have hHt : H_tildeᵀ = V * Matrix.diagonal σ * U_tildeᵀ := by
    rw [hSVD, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose, Matrix.mul_assoc]
  have hgram : H_tildeᵀ * H_tilde = V * Matrix.diagonal (fun i ↦ (σ i) ^ 2) * Vᵀ := by
    calc H_tildeᵀ * H_tilde
        = V * (Matrix.diagonal σ * (U_tildeᵀ * U_tilde) * Matrix.diagonal σ) * Vᵀ := by
            rw [hHt, hSVD]; simp only [Matrix.mul_assoc]
      _ = V * Matrix.diagonal (fun i ↦ (σ i) ^ 2) * Vᵀ := by
            rw [hU, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
            simp only [← sq]
  have hshift : H_tildeᵀ * H_tilde + μ • 1 =
      V * Matrix.diagonal (fun i ↦ (σ i) ^ 2 + μ) * Vᵀ := by
    have hμV : μ • (1 : Matrix (Fin n) (Fin n) ℝ) = V * Matrix.diagonal (fun _ ↦ μ) * Vᵀ := by
      have hdiag : μ • (1 : Matrix (Fin n) (Fin n) ℝ) = Matrix.diagonal (fun _ ↦ μ) := by
        rw [← Matrix.diagonal_one, ← Matrix.diagonal_smul]; congr 1; ext i; simp
      calc μ • (1 : Matrix (Fin n) (Fin n) ℝ)
          = μ • (V * Vᵀ) := by rw [hVVt]
        _ = V * Matrix.diagonal (fun _ ↦ μ) * Vᵀ := by
            rw [← hdiag, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    rw [hgram, hμV, ← Matrix.add_mul, ← Matrix.mul_add, Matrix.diagonal_add]
  have hlhs : (H_tildeᵀ * H_tilde + μ • 1) *ᵥ hookstepQ V σ U_tilde β μ =
      V *ᵥ (fun i ↦ -β * σ i * U_tilde 0 i) := by
    rw [hshift, hookstepQ_def]
    calc (V * Matrix.diagonal (fun i ↦ (σ i) ^ 2 + μ) * Vᵀ) *ᵥ (V *ᵥ hookstepR σ U_tilde β μ)
        = (V * Matrix.diagonal (fun i ↦ (σ i) ^ 2 + μ) * (Vᵀ * V)) *ᵥ
            hookstepR σ U_tilde β μ := by
            rw [Matrix.mulVec_mulVec]; simp only [Matrix.mul_assoc]
      _ = V *ᵥ (Matrix.diagonal (fun i ↦ (σ i) ^ 2 + μ) *ᵥ hookstepR σ U_tilde β μ) := by
            rw [hVtV, Matrix.mul_one, Matrix.mulVec_mulVec]
      _ = V *ᵥ (fun i ↦ -β * σ i * U_tilde 0 i) := by
            congr 1; ext i; rw [Matrix.mulVec_diagonal, hookstepR_apply]
            have hden : (σ i) ^ 2 + μ ≠ 0 :=
              (add_pos_of_pos_of_nonneg (sq_pos_of_pos (hσ i)) hμ).ne'
            field_simp [hden]
  have hrhs : β • (H_tildeᵀ *ᵥ Pi.single 0 1) = V *ᵥ (fun i ↦ β * σ i * U_tilde 0 i) := by
    rw [hHt, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      transpose_mulVec_single_zero U_tilde, ← Matrix.mulVec_smul]
    congr 1; ext i; simp [Matrix.mulVec_diagonal]; ring
  rw [hlhs, hrhs, ← Matrix.mulVec_add]
  convert Matrix.mulVec_zero V
  ext i; simp [add_comm]

/-- Subspace trust-region optimality of `hookstepQ`: under `DF.IsRectArnoldi Q1 H̃`,
`Q1ᵀ *ᵥ F.ofLp = β • Pi.single 0 1`, thin SVD `H̃ = Ũ * diag(σ) * Vᵀ` with `σ_i > 0`, `μ ≥ 0`,
and complementarity for `q = WithLp.toLp 2 (hookstepQ V σ Ũ β μ)`, `q` globally minimizes
`localModel F DF (Q1.firstCols y')` over all `‖y'‖ ≤ δ`. -/
theorem hookstepQ_minimizes_localModel_subspace {J n : ℕ}
    {F : EuclideanSpace ℝ (Fin J)} {DF : Matrix (Fin J) (Fin J) ℝ}
    {Q1 : Matrix (Fin J) (Fin (n + 1)) ℝ} {H_tilde : Matrix (Fin (n + 1)) (Fin n) ℝ}
    {U_tilde : Matrix (Fin (n + 1)) (Fin n) ℝ} {V : Matrix (Fin n) (Fin n) ℝ}
    {σ : Fin n → ℝ} {β μ δ : ℝ}
    (harnoldi : DF.IsRectArnoldi Q1 H_tilde) (hF : Q1ᵀ *ᵥ F.ofLp = β • Pi.single 0 1)
    (hSVD : H_tilde = U_tilde * Matrix.diagonal σ * Vᵀ) (hU : U_tildeᵀ * U_tilde = 1)
    (hVtV : Vᵀ * V = 1) (hσ : ∀ i, 0 < σ i) (hμ : 0 ≤ μ)
    (hcomp : (μ = 0 ∧ ‖WithLp.toLp 2 (hookstepQ V σ U_tilde β μ)‖ ≤ δ) ∨
      (0 < μ ∧ ‖WithLp.toLp 2 (hookstepQ V σ U_tilde β μ)‖ = δ)) :
    ∀ y' : EuclideanSpace ℝ (Fin n), ‖y'‖ ≤ δ →
      localModel F DF (Q1.firstCols.toEuclideanLin (WithLp.toLp 2 (hookstepQ V σ U_tilde β μ))) ≤
        localModel F DF (Q1.firstCols.toEuclideanLin y') := by
  have hQ : Q1.firstCols.IsUnitaryCols :=
    Matrix.isUnitaryCols_iff.mpr (Matrix.isArnoldiDecomp_iff.mp harnoldi.isArnoldiDecomp).1
  have hnorm_eq :
      ((Q1.firstCols)ᵀ * DFᵀ * DF * Q1.firstCols + μ • 1) *ᵥ hookstepQ V σ U_tilde β μ +
        (Q1.firstCols)ᵀ *ᵥ (DFᵀ *ᵥ F.ofLp) = 0 := by
    rw [isRectArnoldi_gram_eq harnoldi, isRectArnoldi_rhs_eq harnoldi hF]
    exact hookstepQ_solves_damped_normal_eq hSVD hU hVtV (mul_eq_one_comm.mp hVtV) hσ β hμ
  exact (localModel_subspace_le_of_damped_normal_eq hQ hμ hnorm_eq hcomp).2.2

/-- Squared Euclidean norm of `hookstepQ V σ Ũ β μ` in terms of `σ` and the first row of `Ũ`. -/
theorem norm_sq_hookstepQ_eq {n : ℕ} {U_tilde : Matrix (Fin (n + 1)) (Fin n) ℝ}
    {V : Matrix (Fin n) (Fin n) ℝ} {σ : Fin n → ℝ} (hVtV : Vᵀ * V = 1) (β μ : ℝ) :
    ‖WithLp.toLp 2 (hookstepQ V σ U_tilde β μ)‖ ^ 2 =
      ∑ i : Fin n, (β * σ i * U_tilde 0 i / ((σ i) ^ 2 + μ)) ^ 2 := by
  have hV : V.IsUnitaryCols := Matrix.isUnitaryCols_iff.mpr hVtV
  have heq : WithLp.toLp 2 (hookstepQ V σ U_tilde β μ) =
      V.toEuclideanLin (WithLp.toLp 2 (hookstepR σ U_tilde β μ)) := rfl
  rw [heq, hV.norm_toEuclideanLin, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change ‖hookstepR σ U_tilde β μ i‖ ^ 2 = _
  rw [Real.norm_eq_abs, sq_abs, hookstepR_apply]; ring

/-- Existence and uniqueness of the positive trust-region Lagrange multiplier `μ > 0` when the
undamped GMRES hookstep exceeds the trust-region radius `0 < δ < ‖q(0)‖₂`. -/
theorem existsUnique_pos_hookstepQ_norm_eq {n : ℕ} {U_tilde : Matrix (Fin (n + 1)) (Fin n) ℝ}
    {V : Matrix (Fin n) (Fin n) ℝ} {σ : Fin n → ℝ} {β δ : ℝ}
    (hVtV : Vᵀ * V = 1) (hσ : ∀ i, 0 < σ i) (hδ : 0 < δ)
    (hgt : δ < ‖WithLp.toLp 2 (hookstepQ V σ U_tilde β 0)‖) :
    ∃! μ : ℝ, 0 < μ ∧ ‖WithLp.toLp 2 (hookstepQ V σ U_tilde β μ)‖ = δ := by
  let c : Fin n → ℝ := fun i ↦ β * σ i * U_tilde 0 i
  let g : ℝ → ℝ := fun μ ↦ ∑ i : Fin n, (c i / ((σ i) ^ 2 + μ)) ^ 2
  have hg_eq : ∀ μ, ‖WithLp.toLp 2 (hookstepQ V σ U_tilde β μ)‖ ^ 2 = g μ :=
    fun μ ↦ norm_sq_hookstepQ_eq hVtV β μ
  have hnorm_iff : ∀ μ, ‖WithLp.toLp 2 (hookstepQ V σ U_tilde β μ)‖ = δ ↔ g μ = δ ^ 2 :=
    fun μ ↦ (sq_eq_sq₀ (norm_nonneg _) hδ.le).symm.trans (by rw [hg_eq])
  have hg0_gt : δ ^ 2 < g 0 := by
    rw [← hg_eq 0]; exact (sq_lt_sq₀ hδ.le (norm_nonneg _)).mpr hgt
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, c i₀ ≠ 0 := by
    by_contra! hall
    have hg0_zero : g 0 = 0 := Finset.sum_eq_zero fun i _ ↦ by simp [c, hall i]
    linarith [sq_pos_of_pos hδ]
  have hanti : StrictAntiOn g (Set.Ici 0) := by
    intro μ₁ hμ₁ μ₂ hμ₂ hlt
    have hd1 : ∀ i, 0 < (σ i) ^ 2 + μ₁ :=
      fun i ↦ add_pos_of_pos_of_nonneg (sq_pos_of_pos (hσ i)) hμ₁
    have hd2 : ∀ i, 0 < (σ i) ^ 2 + μ₂ :=
      fun i ↦ add_pos_of_pos_of_nonneg (sq_pos_of_pos (hσ i)) hμ₂
    refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    · have hle : |c i| / ((σ i) ^ 2 + μ₂) ≤ |c i| / ((σ i) ^ 2 + μ₁) :=
        div_le_div_of_nonneg_left (abs_nonneg _) (hd1 i) (by linarith)
      rw [← sq_abs (c i / _), ← sq_abs (c i / _), abs_div, abs_div,
        abs_of_pos (hd2 i), abs_of_pos (hd1 i)]
      exact (sq_le_sq₀ (div_nonneg (abs_nonneg _) (hd2 i).le)
        (div_nonneg (abs_nonneg _) (hd1 i).le)).mpr hle
    · have hlt' : |c i₀| / ((σ i₀) ^ 2 + μ₂) < |c i₀| / ((σ i₀) ^ 2 + μ₁) :=
        div_lt_div_of_pos_left (abs_pos.mpr hi₀) (hd1 i₀) (by linarith)
      rw [← sq_abs (c i₀ / _), ← sq_abs (c i₀ / _), abs_div, abs_div,
        abs_of_pos (hd2 i₀), abs_of_pos (hd1 i₀)]
      exact (sq_lt_sq₀ (div_nonneg (abs_nonneg _) (hd2 i₀).le)
        (div_nonneg (abs_nonneg _) (hd1 i₀).le)).mpr hlt'
  have hcont : ContinuousOn g (Set.Ici 0) :=
    continuousOn_finsetSum Finset.univ fun i _ ↦
      ((continuousOn_const.div (continuousOn_const.add continuousOn_id) fun μ hμ ↦
        (add_pos_of_pos_of_nonneg (sq_pos_of_pos (hσ i)) hμ).ne')).pow 2
  let S : ℝ := ∑ i : Fin n, (c i) ^ 2
  let M : ℝ := S / δ ^ 2 + 1
  have hM_pos : 0 < M := by positivity
  have hgM_lt : g M < δ ^ 2 := by
    have hle : g M ≤ S / M ^ 2 := by
      rw [Finset.sum_div]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hdM : 0 < (σ i) ^ 2 + M := add_pos_of_nonneg_of_pos (sq_nonneg _) hM_pos
      have hdiv : |c i| / ((σ i) ^ 2 + M) ≤ |c i| / M :=
        div_le_div_of_nonneg_left (abs_nonneg _) hM_pos (by linarith [sq_nonneg (σ i)])
      rw [← div_pow, ← sq_abs (c i / _), ← sq_abs (c i / M), abs_div, abs_div,
        abs_of_pos hdM, abs_of_pos hM_pos]
      exact (sq_le_sq₀ (div_nonneg (abs_nonneg _) hdM.le)
        (div_nonneg (abs_nonneg _) hM_pos.le)).mpr hdiv
    have hSM : S / M ^ 2 < δ ^ 2 := by
      rw [div_lt_iff₀ (sq_pos_of_pos hM_pos), ← div_lt_iff₀' (sq_pos_of_pos hδ)]
      have hM_ge1 : 1 ≤ M :=
        le_add_of_nonneg_left (div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity))
      have hM_le_sq : M ≤ M ^ 2 := by nlinarith
      linarith [show S / δ ^ 2 < M by dsimp [M]; linarith]
    exact hle.trans_lt hSM
  obtain ⟨μ₀, hμ₀_mem, hμ₀_eq⟩ := intermediate_value_Icc' hM_pos.le
    (hcont.mono Set.Icc_subset_Ici_self) ⟨hgM_lt.le, hg0_gt.le⟩
  have hμ₀_pos : 0 < μ₀ := lt_of_le_of_ne hμ₀_mem.1 fun h0 ↦ by subst h0; linarith
  refine ⟨μ₀, ⟨hμ₀_pos, (hnorm_iff μ₀).mpr hμ₀_eq⟩, fun μ ⟨hμ_pos, hμ_norm⟩ ↦ ?_⟩
  exact hanti.injOn hμ_pos.le hμ₀_pos.le (((hnorm_iff μ).mp hμ_norm).trans hμ₀_eq.symm)

private def extendOrthogonal {n : ℕ} (U_tilde : Matrix (Fin (n + 1)) (Fin n) ℝ)
    (u_last : Fin (n + 1) → ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun k j ↦ Fin.lastCases (u_last k) (fun i ↦ U_tilde k i) j

private lemma extendOrthogonal_transpose_mul_self {n : ℕ}
    {U_tilde : Matrix (Fin (n + 1)) (Fin n) ℝ} (hU : U_tildeᵀ * U_tilde = 1)
    {u_last : Fin (n + 1) → ℝ} (hu_unit : dotProduct u_last u_last = 1)
    (hu_orth : U_tildeᵀ *ᵥ u_last = 0) :
    (extendOrthogonal U_tilde u_last)ᵀ * extendOrthogonal U_tilde u_last = 1 := by
  ext j₁ j₂
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  simp only [extendOrthogonal, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
  cases j₁ using Fin.lastCases with
  | last =>
    cases j₂ using Fin.lastCases with
    | last =>
      simp only [Fin.lastCases_last, ↓reduceIte]
      have hsum : (∑ x : Fin n, u_last x.castSucc * u_last x.castSucc) +
          u_last (Fin.last n) * u_last (Fin.last n) = dotProduct u_last u_last := by
        rw [dotProduct, Fin.sum_univ_castSucc]
      exact hsum.trans hu_unit
    | cast i₂ =>
      simp only [Fin.lastCases_last, Fin.lastCases_castSucc,
        Fin.ne_of_gt (Fin.castSucc_lt_last i₂), ↓reduceIte]
      have hsum : (∑ x : Fin n, u_last x.castSucc * U_tilde x.castSucc i₂) +
          u_last (Fin.last n) * U_tilde (Fin.last n) i₂ = (U_tildeᵀ *ᵥ u_last) i₂ := by
        rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
        simp only [Matrix.transpose_apply, mul_comm (u_last _)]
      rw [hsum, hu_orth, Pi.zero_apply]
  | cast i₁ =>
    cases j₂ using Fin.lastCases with
    | last =>
      simp only [Fin.lastCases_castSucc, Fin.lastCases_last,
        Fin.ne_of_lt (Fin.castSucc_lt_last i₁), ↓reduceIte]
      have hsum : (∑ x : Fin n, U_tilde x.castSucc i₁ * u_last x.castSucc) +
          U_tilde (Fin.last n) i₁ * u_last (Fin.last n) = (U_tildeᵀ *ᵥ u_last) i₁ := by
        rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]; simp only [Matrix.transpose_apply]
      rw [hsum, hu_orth, Pi.zero_apply]
    | cast i₂ =>
      simp only [Fin.lastCases_castSucc, Fin.castSucc_inj]
      have hsum : (∑ x : Fin n, U_tilde x.castSucc i₁ * U_tilde x.castSucc i₂) +
          U_tilde (Fin.last n) i₁ * U_tilde (Fin.last n) i₂ = (U_tildeᵀ * U_tilde) i₁ i₂ := by
        rw [Matrix.mul_apply, Fin.sum_univ_castSucc]; simp only [Matrix.transpose_apply]
      rw [hsum, hU, Matrix.one_apply]

private lemma norm_extendOrthogonal_transpose_mulVec {n : ℕ}
    {U_tilde : Matrix (Fin (n + 1)) (Fin n) ℝ} (hU : U_tildeᵀ * U_tilde = 1)
    {u_last : Fin (n + 1) → ℝ} (hu_unit : dotProduct u_last u_last = 1)
    (hu_orth : U_tildeᵀ *ᵥ u_last = 0) (w : EuclideanSpace ℝ (Fin (n + 1))) :
    ‖(extendOrthogonal U_tilde u_last)ᵀ.toEuclideanLin w‖ = ‖w‖ := by
  let U := extendOrthogonal U_tilde u_last
  have hUUt : U * Uᵀ = 1 :=
    mul_eq_one_comm.mp (extendOrthogonal_transpose_mul_self hU hu_unit hu_orth)
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have hinner_eq := (inner_toEuclideanLin_eq_transpose U w (Uᵀ.toEuclideanLin w)).symm
  have hmul : U.toEuclideanLin (Uᵀ.toEuclideanLin w) = w :=
    WithLp.ofLp_injective 2 (by
      change U *ᵥ (Uᵀ *ᵥ w.ofLp) = w.ofLp
      rw [Matrix.mulVec_mulVec, hUUt, Matrix.one_mulVec])
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  exact hinner_eq.trans (by rw [hmul])

private lemma extendOrthogonal_transpose_mulVec_residual {n : ℕ}
    {H_tilde : Matrix (Fin (n + 1)) (Fin n) ℝ} {U_tilde : Matrix (Fin (n + 1)) (Fin n) ℝ}
    {V : Matrix (Fin n) (Fin n) ℝ} {σ : Fin n → ℝ}
    (hSVD : H_tilde = U_tilde * Matrix.diagonal σ * Vᵀ) (hU : U_tildeᵀ * U_tilde = 1)
    {u_last : Fin (n + 1) → ℝ} (hu_orth : U_tildeᵀ *ᵥ u_last = 0) (β : ℝ)
    (q : EuclideanSpace ℝ (Fin n)) :
    ‖(extendOrthogonal U_tilde u_last)ᵀ.toEuclideanLin
        (H_tilde.toEuclideanLin q + WithLp.toLp 2 (β • Pi.single 0 1))‖ ^ 2 =
      (∑ i : Fin n, (σ i * (Vᵀ *ᵥ q.ofLp) i + β * U_tilde 0 i) ^ 2) + (β * u_last 0) ^ 2 := by
  let U := extendOrthogonal U_tilde u_last
  have hU_mul_H : Uᵀ * H_tilde =
      Matrix.of fun j k ↦ Fin.lastCases (0 : ℝ) (fun i ↦ σ i * Vᵀ i k) j := by
    ext j k
    rw [Matrix.mul_apply, hSVD, Matrix.mul_assoc, Fin.sum_univ_castSucc]
    simp only [U, extendOrthogonal, Matrix.transpose_apply, Matrix.of_apply]
    cases j using Fin.lastCases with
    | last =>
      simp only [Fin.lastCases_last]
      have hdot : (∑ x : Fin n, u_last x.castSucc *
          (U_tilde * (Matrix.diagonal σ * Vᵀ)) x.castSucc k) +
          u_last (Fin.last n) * (U_tilde * (Matrix.diagonal σ * Vᵀ)) (Fin.last n) k =
          dotProduct u_last (fun r ↦ (U_tilde * (Matrix.diagonal σ * Vᵀ)) r k) := by
        rw [dotProduct, Fin.sum_univ_castSucc]
      rw [hdot]
      have hvec : dotProduct u_last (U_tilde *ᵥ (fun r ↦ (Matrix.diagonal σ * Vᵀ) r k)) = 0 := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hu_orth, zero_dotProduct]
      simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using hvec
    | cast i =>
      simp only [Fin.lastCases_castSucc]
      have hprod : (∑ x : Fin n, U_tilde x.castSucc i *
          (U_tilde * (Matrix.diagonal σ * Vᵀ)) x.castSucc k) +
          U_tilde (Fin.last n) i * (U_tilde * (Matrix.diagonal σ * Vᵀ)) (Fin.last n) k =
          (U_tildeᵀ * (U_tilde * (Matrix.diagonal σ * Vᵀ))) i k := by
        calc (∑ x : Fin n, U_tilde x.castSucc i *
              (U_tilde * (Matrix.diagonal σ * Vᵀ)) x.castSucc k) +
              U_tilde (Fin.last n) i * (U_tilde * (Matrix.diagonal σ * Vᵀ)) (Fin.last n) k
            = ∑ r : Fin (n + 1),
                U_tilde r i * (U_tilde * (Matrix.diagonal σ * Vᵀ)) r k := by
              rw [Fin.sum_univ_castSucc]
          _ = (U_tildeᵀ * (U_tilde * (Matrix.diagonal σ * Vᵀ))) i k := rfl
      rw [hprod, ← Matrix.mul_assoc U_tildeᵀ U_tilde, hU, Matrix.one_mul, Matrix.diagonal_mul]
      rfl
  have hU_mul_vec : Uᵀ.toEuclideanLin
      (H_tilde.toEuclideanLin q + WithLp.toLp 2 (β • Pi.single 0 1)) =
      WithLp.toLp 2 (Fin.lastCases (β * u_last 0)
        (fun i ↦ σ i * (Vᵀ *ᵥ q.ofLp) i + β * U_tilde 0 i)) := by
    apply WithLp.ofLp_injective 2
    change Uᵀ *ᵥ (H_tilde *ᵥ q.ofLp + β • Pi.single 0 1) = _
    rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, hU_mul_H, Matrix.mulVec_smul,
      transpose_mulVec_single_zero U]
    ext j
    cases j using Fin.lastCases with
    | last => simp [U, extendOrthogonal, Matrix.mulVec, dotProduct]
    | cast i =>
      simp only [U, extendOrthogonal, Matrix.of_apply, Fin.lastCases_castSucc, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
      have hsum : (∑ x : Fin n, σ i * Vᵀ i x * q.ofLp x) = σ i * (Vᵀ *ᵥ q.ofLp) i := by
        rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ by ring
      rw [hsum]; rfl
  rw [hU_mul_vec, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
  simp only [Fin.lastCases_castSucc, Fin.lastCases_last, Real.norm_eq_abs, sq_abs, add_comm]

/-- Uniqueness of the full-SVD residual factor `|u_last 0|` in terms of the first row of `Ũ`:
`(u_last 0) ^ 2 = 1 - ∑ i : Fin n, (Ũ 0 i) ^ 2`. -/
theorem sq_u_last_zero_eq {n : ℕ} {U_tilde : Matrix (Fin (n + 1)) (Fin n) ℝ}
    (hU : U_tildeᵀ * U_tilde = 1) {u_last : Fin (n + 1) → ℝ}
    (hu_unit : dotProduct u_last u_last = 1) (hu_orth : U_tildeᵀ *ᵥ u_last = 0) :
    (u_last 0) ^ 2 = 1 - ∑ i : Fin n, (U_tilde 0 i) ^ 2 := by
  let e0 : EuclideanSpace ℝ (Fin (n + 1)) := WithLp.toLp 2 (Pi.single 0 1)
  have hsq : ‖(extendOrthogonal U_tilde u_last)ᵀ.toEuclideanLin e0‖ ^ 2 = 1 := by
    rw [norm_extendOrthogonal_transpose_mulVec hU hu_unit hu_orth e0]; simp [e0]
  have heq : (extendOrthogonal U_tilde u_last)ᵀ.toEuclideanLin e0 =
      WithLp.toLp 2 (Fin.lastCases (u_last 0) (fun i ↦ U_tilde 0 i)) := by
    apply WithLp.ofLp_injective 2
    change (extendOrthogonal U_tilde u_last)ᵀ *ᵥ Pi.single 0 1 = _
    rw [transpose_mulVec_single_zero]; ext j
    cases j using Fin.lastCases <;> simp [extendOrthogonal]
  rw [heq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc] at hsq
  simp only [Fin.lastCases_castSucc, Fin.lastCases_last, Real.norm_eq_abs, sq_abs] at hsq
  linarith

/-- Full-SVD least-squares optimality at `μ = 0`: `hookstepQ V σ Ũ β 0` minimizes
`‖H̃ q + β e₀‖₂` over all `q : EuclideanSpace ℝ (Fin n)` with exact minimum residual
`|u_last 0| * |β|`. -/
theorem hookstepQ_zero_minimizes_residual {n : ℕ} {H_tilde : Matrix (Fin (n + 1)) (Fin n) ℝ}
    {U_tilde : Matrix (Fin (n + 1)) (Fin n) ℝ} {V : Matrix (Fin n) (Fin n) ℝ} {σ : Fin n → ℝ}
    (hSVD : H_tilde = U_tilde * Matrix.diagonal σ * Vᵀ) (hU : U_tildeᵀ * U_tilde = 1)
    (hVtV : Vᵀ * V = 1) (hσ : ∀ i, 0 < σ i) {u_last : Fin (n + 1) → ℝ}
    (hu_unit : dotProduct u_last u_last = 1) (hu_orth : U_tildeᵀ *ᵥ u_last = 0) (β : ℝ) :
    ‖H_tilde.toEuclideanLin (WithLp.toLp 2 (hookstepQ V σ U_tilde β 0)) +
        WithLp.toLp 2 (β • Pi.single 0 1)‖ = |u_last 0| * |β| ∧
      ∀ q : EuclideanSpace ℝ (Fin n),
        ‖H_tilde.toEuclideanLin (WithLp.toLp 2 (hookstepQ V σ U_tilde β 0)) +
            WithLp.toLp 2 (β • Pi.single 0 1)‖ ≤
          ‖H_tilde.toEuclideanLin q + WithLp.toLp 2 (β • Pi.single 0 1)‖ := by
  have hnorm_eq : ∀ q : EuclideanSpace ℝ (Fin n),
      ‖H_tilde.toEuclideanLin q + WithLp.toLp 2 (β • Pi.single 0 1)‖ ^ 2 =
        (∑ i : Fin n, (σ i * (Vᵀ *ᵥ q.ofLp) i + β * U_tilde 0 i) ^ 2) +
          (β * u_last 0) ^ 2 := fun q ↦ by
    rw [← norm_extendOrthogonal_transpose_mulVec hU hu_unit hu_orth]
    exact extendOrthogonal_transpose_mulVec_residual hSVD hU hu_orth β q
  have hopt_sq : ‖H_tilde.toEuclideanLin (WithLp.toLp 2 (hookstepQ V σ U_tilde β 0)) +
      WithLp.toLp 2 (β • Pi.single 0 1)‖ ^ 2 = (β * u_last 0) ^ 2 := by
    rw [hnorm_eq]
    have hVtq : Vᵀ *ᵥ hookstepQ V σ U_tilde β 0 = hookstepR σ U_tilde β 0 := by
      rw [hookstepQ_def, Matrix.mulVec_mulVec, hVtV, Matrix.one_mulVec]
    have hsum0 : ∑ i : Fin n, (σ i * (Vᵀ *ᵥ hookstepQ V σ U_tilde β 0) i +
        β * U_tilde 0 i) ^ 2 = 0 := Finset.sum_eq_zero fun i _ ↦ by
      rw [hVtq, hookstepR_apply, add_zero]
      have hσi : σ i ≠ 0 := (hσ i).ne'
      have hzero : σ i * (-β * (σ i / (σ i) ^ 2) * U_tilde 0 i) + β * U_tilde 0 i = 0 := by
        field_simp [hσi]; ring
      rw [hzero, sq, mul_zero]
    simp [hsum0]
  have hopt : ‖H_tilde.toEuclideanLin (WithLp.toLp 2 (hookstepQ V σ U_tilde β 0)) +
      WithLp.toLp 2 (β • Pi.single 0 1)‖ = |u_last 0| * |β| := by
    refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [hopt_sq, mul_pow, mul_pow, sq_abs, sq_abs, mul_comm (u_last 0 ^ 2)]
  refine ⟨hopt, fun q ↦ (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_⟩
  rw [hopt_sq, hnorm_eq q]
  exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

private lemma hookstep_directional_deriv_eq_aux {J n : ℕ} {F : EuclideanSpace ℝ (Fin J)}
    {DF : Matrix (Fin J) (Fin J) ℝ} {Q : Matrix (Fin J) (Fin n) ℝ}
    {Q1 : Matrix (Fin J) (Fin (n + 1)) ℝ} {H_tilde : Matrix (Fin (n + 1)) (Fin n) ℝ}
    {U_tilde : Matrix (Fin (n + 1)) (Fin n) ℝ} {V : Matrix (Fin n) (Fin n) ℝ} {σ : Fin n → ℝ}
    {β : ℝ} (harnoldi : DF * Q = Q1 * H_tilde) (hF : Q1ᵀ *ᵥ F.ofLp = β • Pi.single 0 1)
    (hSVD : H_tilde = U_tilde * Matrix.diagonal σ * Vᵀ) (hVtV : Vᵀ * V = 1) (μ : ℝ) :
    dotProduct F.ofLp (DF *ᵥ (Q *ᵥ hookstepQ V σ U_tilde β μ)) =
      -(β ^ 2) * ∑ i : Fin n, ((σ i) ^ 2 / ((σ i) ^ 2 + μ)) * (U_tilde 0 i) ^ 2 := by
  have h1 : DF *ᵥ (Q *ᵥ hookstepQ V σ U_tilde β μ) =
      Q1 *ᵥ (U_tilde *ᵥ (Matrix.diagonal σ *ᵥ hookstepR σ U_tilde β μ)) := by
    calc DF *ᵥ (Q *ᵥ hookstepQ V σ U_tilde β μ)
        = (DF * Q) *ᵥ (V *ᵥ hookstepR σ U_tilde β μ) := by rw [Matrix.mulVec_mulVec, hookstepQ_def]
      _ = (Q1 * (U_tilde * Matrix.diagonal σ) * (Vᵀ * V)) *ᵥ hookstepR σ U_tilde β μ := by
            rw [harnoldi, hSVD, Matrix.mulVec_mulVec]; simp only [Matrix.mul_assoc]
      _ = Q1 *ᵥ (U_tilde *ᵥ (Matrix.diagonal σ *ᵥ hookstepR σ U_tilde β μ)) := by
            rw [hVtV, Matrix.mul_one, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  rw [h1, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hF,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_smul,
    transpose_mulVec_single_zero U_tilde]
  simp only [dotProduct, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul,
    hookstepR_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma hookstep_directional_deriv_neg_aux {J n : ℕ} {F : EuclideanSpace ℝ (Fin J)}
    {DF : Matrix (Fin J) (Fin J) ℝ} {Q : Matrix (Fin J) (Fin n) ℝ}
    {Q1 : Matrix (Fin J) (Fin (n + 1)) ℝ} {H_tilde : Matrix (Fin (n + 1)) (Fin n) ℝ}
    {U_tilde : Matrix (Fin (n + 1)) (Fin n) ℝ} {V : Matrix (Fin n) (Fin n) ℝ} {σ : Fin n → ℝ}
    {β : ℝ} (harnoldi : DF * Q = Q1 * H_tilde) (hF : Q1ᵀ *ᵥ F.ofLp = β • Pi.single 0 1)
    (hSVD : H_tilde = U_tilde * Matrix.diagonal σ * Vᵀ) (hVtV : Vᵀ * V = 1) (hσ : ∀ i, 0 < σ i)
    {μ : ℝ} (hμ : 0 ≤ μ) (hβ : β ≠ 0) (hU0 : ∃ i : Fin n, U_tilde 0 i ≠ 0) :
    dotProduct F.ofLp (DF *ᵥ (Q *ᵥ hookstepQ V σ U_tilde β μ)) < 0 := by
  rw [hookstep_directional_deriv_eq_aux harnoldi hF hSVD hVtV μ]
  obtain ⟨i₀, hi₀⟩ := hU0
  have hterm_pos : 0 < ((σ i₀) ^ 2 / ((σ i₀) ^ 2 + μ)) * (U_tilde 0 i₀) ^ 2 :=
    mul_pos
      (div_pos (sq_pos_of_pos (hσ i₀)) (add_pos_of_pos_of_nonneg (sq_pos_of_pos (hσ i₀)) hμ))
      (sq_pos_of_ne_zero hi₀)
  have hsum_pos : 0 < ∑ i : Fin n, ((σ i) ^ 2 / ((σ i) ^ 2 + μ)) * (U_tilde 0 i) ^ 2 :=
    Finset.sum_pos' (fun i _ ↦ mul_nonneg
      (div_nonneg (sq_nonneg _) (add_nonneg (sq_nonneg _) hμ)) (sq_nonneg _))
      ⟨i₀, Finset.mem_univ i₀, hterm_pos⟩
  exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (sq_pos_of_ne_zero hβ)) hsum_pos

/-- Exact directional-derivative identity for the GMRES-Newton hookstep:
for `s = Q1.firstCols *ᵥ hookstepQ V σ Ũ β μ`,
`F ⬝ᵥ (DF *ᵥ s) = -β^2 * ∑ i, (σ_i^2 / (σ_i^2 + μ)) * Ũ_{0, i}^2`. -/
theorem hookstep_directional_deriv_eq {J n : ℕ} {F : EuclideanSpace ℝ (Fin J)}
    {DF : Matrix (Fin J) (Fin J) ℝ} {Q1 : Matrix (Fin J) (Fin (n + 1)) ℝ}
    {H_tilde : Matrix (Fin (n + 1)) (Fin n) ℝ} {U_tilde : Matrix (Fin (n + 1)) (Fin n) ℝ}
    {V : Matrix (Fin n) (Fin n) ℝ} {σ : Fin n → ℝ} {β : ℝ}
    (harnoldi : DF.IsRectArnoldi Q1 H_tilde) (hF : Q1ᵀ *ᵥ F.ofLp = β • Pi.single 0 1)
    (hSVD : H_tilde = U_tilde * Matrix.diagonal σ * Vᵀ) (hVtV : Vᵀ * V = 1) (μ : ℝ) :
    dotProduct F.ofLp (DF *ᵥ (Q1.firstCols *ᵥ hookstepQ V σ U_tilde β μ)) =
      -(β ^ 2) * ∑ i : Fin n, ((σ i) ^ 2 / ((σ i) ^ 2 + μ)) * (U_tilde 0 i) ^ 2 :=
  hookstep_directional_deriv_eq_aux (Matrix.isRectArnoldi_iff.mp harnoldi).2.2 hF hSVD hVtV μ

/-- Nonpositivity of the GMRES-Newton hookstep directional derivative for all `μ ≥ 0`:
`F ⬝ᵥ (DF *ᵥ (Q1.firstCols *ᵥ hookstepQ V σ Ũ β μ)) ≤ 0`. -/
theorem hookstep_directional_deriv_nonpos {J n : ℕ} {F : EuclideanSpace ℝ (Fin J)}
    {DF : Matrix (Fin J) (Fin J) ℝ} {Q1 : Matrix (Fin J) (Fin (n + 1)) ℝ}
    {H_tilde : Matrix (Fin (n + 1)) (Fin n) ℝ} {U_tilde : Matrix (Fin (n + 1)) (Fin n) ℝ}
    {V : Matrix (Fin n) (Fin n) ℝ} {σ : Fin n → ℝ} {β : ℝ}
    (harnoldi : DF.IsRectArnoldi Q1 H_tilde) (hF : Q1ᵀ *ᵥ F.ofLp = β • Pi.single 0 1)
    (hSVD : H_tilde = U_tilde * Matrix.diagonal σ * Vᵀ) (hVtV : Vᵀ * V = 1) {μ : ℝ}
    (hμ : 0 ≤ μ) :
    dotProduct F.ofLp (DF *ᵥ (Q1.firstCols *ᵥ hookstepQ V σ U_tilde β μ)) ≤ 0 := by
  rw [hookstep_directional_deriv_eq harnoldi hF hSVD hVtV μ]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg β))
    (Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (div_nonneg (sq_nonneg _) (add_nonneg (sq_nonneg _) hμ)) (sq_nonneg _))

/-- Strict descent of the GMRES-Newton hookstep: whenever `σ_i > 0`, `μ ≥ 0`, `β ≠ 0`, and
`Ũ_{0, i} ≠ 0` for some `i`, `F ⬝ᵥ (DF *ᵥ (Q1.firstCols *ᵥ hookstepQ V σ Ũ β μ)) < 0`. -/
theorem hookstep_directional_deriv_neg {J n : ℕ} {F : EuclideanSpace ℝ (Fin J)}
    {DF : Matrix (Fin J) (Fin J) ℝ} {Q1 : Matrix (Fin J) (Fin (n + 1)) ℝ}
    {H_tilde : Matrix (Fin (n + 1)) (Fin n) ℝ} {U_tilde : Matrix (Fin (n + 1)) (Fin n) ℝ}
    {V : Matrix (Fin n) (Fin n) ℝ} {σ : Fin n → ℝ} {β : ℝ}
    (harnoldi : DF.IsRectArnoldi Q1 H_tilde) (hF : Q1ᵀ *ᵥ F.ofLp = β • Pi.single 0 1)
    (hSVD : H_tilde = U_tilde * Matrix.diagonal σ * Vᵀ) (hVtV : Vᵀ * V = 1) (hσ : ∀ i, 0 < σ i)
    {μ : ℝ} (hμ : 0 ≤ μ) (hβ : β ≠ 0) (hU0 : ∃ i : Fin n, U_tilde 0 i ≠ 0) :
    dotProduct F.ofLp (DF *ᵥ (Q1.firstCols *ᵥ hookstepQ V σ U_tilde β μ)) < 0 :=
  hookstep_directional_deriv_neg_aux (Matrix.isRectArnoldi_iff.mp harnoldi).2.2 hF hSVD hVtV
    hσ hμ hβ hU0

/-- Unconditional full-dimension (`n = J`) strict descent: for any `J`-step Arnoldi
decomposition `DF.IsArnoldiDecomp Q H h_sub q_next` of nonsingular `DF` with
`Qᵀ *ᵥ F.ofLp = β • Pi.single 0 1`, `H̃.topSquare = H`, `β ≠ 0`, and `μ ≥ 0`, the GMRES-Newton
hookstep satisfies `F ⬝ᵥ (DF *ᵥ (Q *ᵥ hookstepQ V σ Ũ β μ)) < 0` without assuming
`∃ i, Ũ 0 i ≠ 0`. -/
theorem hookstep_directional_deriv_neg_of_full_dim {J : ℕ} [NeZero J]
    {F : EuclideanSpace ℝ (Fin J)} {DF Q H : Matrix (Fin J) (Fin J) ℝ}
    {h_sub : ℝ} {q_next : EuclideanSpace ℝ (Fin J)}
    {H_tilde U_tilde : Matrix (Fin (J + 1)) (Fin J) ℝ}
    {V : Matrix (Fin J) (Fin J) ℝ} {σ : Fin J → ℝ} {β μ : ℝ}
    (harnoldi : DF.IsArnoldiDecomp Q H h_sub q_next)
    (hF : Qᵀ *ᵥ F.ofLp = β • Pi.single 0 1) (hH_top : H_tilde.topSquare = H)
    (hSVD : H_tilde = U_tilde * Matrix.diagonal σ * Vᵀ) (hVtV : Vᵀ * V = 1)
    (hσ : ∀ i, 0 < σ i) (hDF : IsUnit DF) (hμ : 0 ≤ μ) (hβ : β ≠ 0) :
    dotProduct F.ofLp (DF *ᵥ (Q *ᵥ hookstepQ V σ U_tilde β μ)) < 0 := by
  rcases Matrix.isArnoldiDecomp_iff.mp harnoldi with ⟨hQtQ, hq_orth, -, -, hAQ⟩
  have hQQt : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQtQ
  have hq_zero : q_next.ofLp = 0 := by
    have hmul : Qᵀ *ᵥ q_next.ofLp = 0 := by
      simpa [Matrix.toLpLin_apply] using congrArg WithLp.ofLp hq_orth
    calc q_next.ofLp = (Q * Qᵀ) *ᵥ q_next.ofLp := by rw [hQQt, Matrix.one_mulVec]
      _ = Q *ᵥ (Qᵀ *ᵥ q_next.ofLp) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hmul, Matrix.mulVec_zero]
  have hDFQ : DF * Q = Q * H := by
    rw [hAQ, show (Matrix.of fun i (j : Fin J) ↦
      if (j : ℕ) + 1 = J then h_sub * q_next.ofLp i else 0) = 0 by ext; simp [hq_zero], add_zero]
  let Q1 : Matrix (Fin J) (Fin (J + 1)) ℝ :=
    Matrix.of fun i l ↦ Fin.lastCases 0 (fun j ↦ Q i j) l
  have hDFQ1 : DF * Q = Q1 * H_tilde := by
    rw [hDFQ, ← hH_top]; ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_castSucc]
    simp [Q1, Matrix.topSquare_apply]
  have hF1 : Q1ᵀ *ᵥ F.ofLp = β • Pi.single 0 1 := by
    ext l
    cases l using Fin.lastCases with
    | last =>
      have hne : Fin.last J ≠ (0 : Fin (J + 1)) :=
        Fin.ext_iff.not.mpr (by simp [Nat.ne_of_gt (NeZero.pos J)])
      simp [Q1, Matrix.mulVec, dotProduct, Pi.single_eq_of_ne hne]
    | cast r =>
      have hr := congr_fun hF r
      have hcol : (Q1ᵀ *ᵥ F.ofLp) r.castSucc = (Qᵀ *ᵥ F.ofLp) r := by
        simp [Q1, Matrix.mulVec, dotProduct]
      rw [hcol, hr]
      by_cases hr0 : r = 0
      · subst hr0; simp
      · have hne : r.castSucc ≠ (0 : Fin (J + 1)) :=
          fun h ↦ hr0 (Fin.ext (by simpa using congrArg Fin.val h))
        simp [Pi.single_eq_of_ne hr0, Pi.single_eq_of_ne hne]
  have hU0 : ∃ i : Fin J, U_tilde 0 i ≠ 0 := by
    by_contra! hall
    have hHt0 : H_tildeᵀ *ᵥ Pi.single 0 1 = 0 := by
      have hHt : H_tildeᵀ = V * Matrix.diagonal σ * U_tildeᵀ := by
        rw [hSVD, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
          Matrix.diagonal_transpose, Matrix.mul_assoc]
      have hUt0 : U_tildeᵀ *ᵥ Pi.single 0 1 = 0 := by
        rw [transpose_mulVec_single_zero]; ext i; exact hall i
      rw [hHt, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hUt0,
        Matrix.mulVec_zero, Matrix.mulVec_zero]
    have hQtDF : Qᵀ *ᵥ (DFᵀ *ᵥ F.ofLp) = 0 := by
      rw [gmres_rhs_eq hDFQ1 hF1, hHt0, smul_zero]
    have hDFtF : DFᵀ *ᵥ F.ofLp = 0 := by
      calc DFᵀ *ᵥ F.ofLp = (Q * Qᵀ) *ᵥ (DFᵀ *ᵥ F.ofLp) := by rw [hQQt, Matrix.one_mulVec]
        _ = Q *ᵥ (Qᵀ *ᵥ (DFᵀ *ᵥ F.ofLp)) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hQtDF, Matrix.mulVec_zero]
    have hdet : IsUnit DFᵀ.det := by
      rw [Matrix.det_transpose]; exact (Matrix.isUnit_iff_isUnit_det DF).mp hDF
    have hF0 : F.ofLp = 0 := by
      calc F.ofLp = (DFᵀ⁻¹ * DFᵀ) *ᵥ F.ofLp := by
            rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
        _ = DFᵀ⁻¹ *ᵥ (DFᵀ *ᵥ F.ofLp) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hDFtF, Matrix.mulVec_zero]
    exact hβ (by simpa [hF0] using (congr_fun hF 0).symm)
  exact hookstep_directional_deriv_neg_aux hDFQ1 hF1 hSVD hVtV hσ hμ hβ hU0

/-- Orthogonal `2 × 2` Jacobian matrix witnessing `n = 1` GMRES stagnation. -/
def gmresStagnationDF : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, -1], ![1, 0]]
lemma gmresStagnationDF_def : gmresStagnationDF = Matrix.of ![![0, -1], ![1, 0]] := rfl

/-- Initial nonzero residual vector `F = e₀ ∈ ℝ²` for the `n = 1` stagnation witness. -/
noncomputable def gmresStagnationF : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
lemma gmresStagnationF_def : gmresStagnationF = WithLp.toLp 2 ![1, 0] := rfl

/-- Orthonormal `(n + 1)`-column Krylov basis `Q1 = 1` for `n = 1 < J = 2`. -/
def gmresStagnationQ1 : Matrix (Fin 2) (Fin 2) ℝ := 1
lemma gmresStagnationQ1_def : gmresStagnationQ1 = 1 := rfl

/-- Upper-Hessenberg `2 × 1` matrix `H̃` for the `n = 1` stagnation witness. -/
def gmresStagnationH : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![0], ![1]]
lemma gmresStagnationH_def : gmresStagnationH = Matrix.of ![![0], ![1]] := rfl

/-- Left singular matrix `Ũ` of `gmresStagnationH`, with vanishing top row `Ũ 0 = 0`. -/
def gmresStagnationU : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![0], ![1]]
lemma gmresStagnationU_def : gmresStagnationU = Matrix.of ![![0], ![1]] := rfl

/-- Strictly positive singular-value vector `σ = ![1]` of `gmresStagnationH`. -/
def gmresStagnationSigma : Fin 1 → ℝ := fun _ ↦ 1
lemma gmresStagnationSigma_def : gmresStagnationSigma = fun _ ↦ 1 := rfl

/-- Right singular matrix `V = 1` of `gmresStagnationH`. -/
def gmresStagnationV : Matrix (Fin 1) (Fin 1) ℝ := 1
lemma gmresStagnationV_def : gmresStagnationV = 1 := rfl

/-- Explicit `1 = n < J = 2` GMRES stagnation counterexample: `gmresStagnationDF` is nonsingular,
`gmresStagnationF ≠ 0`, `gmresStagnationDF.IsRectArnoldi gmresStagnationQ1 gmresStagnationH` and
the thin SVD with `σ > 0` hold, yet `hookstepQ = 0` and the directional derivative vanishes for
every `μ ≥ 0`. -/
theorem gmresStagnation_counterexample :
    (IsUnit gmresStagnationDF ∧ gmresStagnationDF.det = 1 ∧ gmresStagnationF ≠ 0) ∧
      gmresStagnationDF.IsRectArnoldi gmresStagnationQ1 gmresStagnationH ∧
      (gmresStagnationQ1ᵀ *ᵥ gmresStagnationF.ofLp = (1 : ℝ) • Pi.single 0 1 ∧
        |(1 : ℝ)| = ‖gmresStagnationF‖) ∧
      (gmresStagnationH =
          gmresStagnationU * Matrix.diagonal gmresStagnationSigma * gmresStagnationVᵀ ∧
        gmresStagnationUᵀ * gmresStagnationU = 1 ∧
        gmresStagnationVᵀ * gmresStagnationV = 1 ∧
        ∀ i, 0 < gmresStagnationSigma i) ∧
      ∀ μ : ℝ, 0 ≤ μ →
        hookstepQ gmresStagnationV gmresStagnationSigma gmresStagnationU 1 μ = 0 ∧
          dotProduct gmresStagnationF.ofLp
            (gmresStagnationDF *ᵥ
              (gmresStagnationQ1.firstCols *ᵥ
                hookstepQ gmresStagnationV gmresStagnationSigma gmresStagnationU 1 μ)) = 0 := by
  have hdet : gmresStagnationDF.det = 1 := by
    simp [gmresStagnationDF_def, Matrix.det_fin_two_of]
  have hunit : IsUnit gmresStagnationDF :=
    (Matrix.isUnit_iff_isUnit_det gmresStagnationDF).mpr (by simp [hdet])
  have hF_ne : gmresStagnationF ≠ 0 := by
    intro h0
    have h1 := congr_fun (congrArg WithLp.ofLp h0) 0
    simp [gmresStagnationF_def] at h1
  have hF_norm : |(1 : ℝ)| = ‖gmresStagnationF‖ := by
    have hsq : ‖gmresStagnationF‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [gmresStagnationF_def]
    have hn : ‖gmresStagnationF‖ = 1 :=
      (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq)
    simp [hn]
  refine ⟨⟨hunit, hdet, hF_ne⟩, ?_, ⟨?_, hF_norm⟩, ⟨?_, ?_, ?_, fun _ ↦ zero_lt_one⟩, ?_⟩
  · rw [Matrix.isRectArnoldi_iff, gmresStagnationQ1_def]
    refine ⟨Matrix.isUnitaryCols_one, Matrix.isRectUpperHessenberg_iff.mpr fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp at hij, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [gmresStagnationDF_def, gmresStagnationH_def, Matrix.firstCols_apply,
        Matrix.mul_apply, Matrix.one_apply]
  · ext i; fin_cases i <;> simp [gmresStagnationQ1_def, gmresStagnationF_def]
  · ext i j
    fin_cases i
    · fin_cases j; simp [gmresStagnationH_def, gmresStagnationU_def, gmresStagnationSigma_def,
        gmresStagnationV_def, Matrix.mul_apply]
    · fin_cases j; simp [gmresStagnationH_def, gmresStagnationU_def, gmresStagnationSigma_def,
        gmresStagnationV_def, Matrix.mul_apply]
  · ext i j; fin_cases i; fin_cases j
    simp [gmresStagnationU_def, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i; fin_cases j; simp [gmresStagnationV_def]
  · intro μ _
    have hq0 : hookstepQ gmresStagnationV gmresStagnationSigma gmresStagnationU 1 μ = 0 := by
      ext i; fin_cases i; simp [hookstepQ_def, gmresStagnationV_def, gmresStagnationU_def]
    exact ⟨hq0, by simp [hq0]⟩
end GMRESHookstepTheory
end Papers.arxiv_1012_5836
