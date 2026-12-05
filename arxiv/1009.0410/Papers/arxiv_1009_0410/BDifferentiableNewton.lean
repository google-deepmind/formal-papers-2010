module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: T. Hoheisel, C. Kanzow, B. S. Mordukhovich,
   H. Phan, "Generalized Newton's Method based on Graphical Derivatives", arXiv:1009.0410v1,
   https://arxiv.org/abs/1009.0410v1. Original paper copyright (c) 2010 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1009_0410.GeneralizedNewton
public import Papers.arxiv_1009_0410.GraphicalDerivatives
public import Papers.arxiv_1009_0410.SemismoothExamples
public import Papers.arxiv_1009_0410.ThibaultRegularity

import Mathlib.Analysis.Calculus.Deriv.Abs
import Papers.arxiv_1009_0410.SemismoothComparison

/-!
# The $B$-Differentiable Newton Method and Subdifferential Relationships

This module formalizes Pang's $B$-differentiable Newton method, its reduction to the graphical
derivative-based generalized Newton method, the scalarized coderivative criterion for metric
regularity, local superlinear convergence results (Theorem 5.1 and Corollary 5.2), and the
relationships between the Bouligand subdifferential, the scalarized limiting subdifferential, and
Clarke's generalized Jacobian from Hoheisel, Kanzow, Mordukhovich, and Phan
(`arXiv:1009.0410v1`, Section 5) under standard Lean axioms:

1. **The $B$-differentiable Newton method and generalized Newton reduction**:
   - Direction set `bDiffNewtonDirSet H x` of solutions to `-H x = H'(x; d)` and iteration
     predicate `IsBDiffNewtonSeq H xSeq`;
   - Unconditional inclusion `bDiffNewtonDirSet_subset_newtonDirSet` and exact agreement
     `bDiffNewtonDirSet_eq_newtonDirSet_of_locallyLipschitzAt_of_hasRightDirDerivAt` and
     `isBDiffNewtonSeq_iff_isGeneralizedNewtonSeq_of_locallyLipschitz_of_hasRightDirDeriv` under
     local Lipschitz continuity and right directional differentiability.
2. **Scalarized Mordukhovich coderivative criterion**:
   - Local radial-retraction reduction eliminating global continuity hypotheses for locally
     Lipschitz mappings (`isMetricallyRegularAt_iff_ker_coderivative_eq_zero_of_locallyLipschitzAt`)
     and the scalarized limiting-subdifferential characterization (5.3)
     (`isMetricallyRegularAt_iff_ker_scalarized_subdiff_eq_zero`).
3. **Solvability and local superlinear convergence (Theorem 5.1 and Corollary 5.2)**:
   - `bDiffNewton_local_superlinear_convergence_of_isMetricallyRegularAt` and
     `bDiffNewton_local_superlinear_convergence_of_ker_scalarized_subdiff` (Theorem 5.1);
   - `bDiffNewton_local_superlinear_convergence_of_zero_notMem_thibaultDeriv`,
     `bDiffNewton_local_superlinear_convergence_of_hasMaximalRankClarkeJacobian`, and
     `bDiffNewton_local_superlinear_convergence_of_forall_clarkeJacobian_det_ne_zero`
     (Corollary 5.2).
4. **Bouligand, limiting-subdifferential, and Clarke inclusions (Proposition 5.3)**:
   - `bouligandJacobian_adjoint_subset_innerLimitingSubdiff_inner` and
     `innerLimitingSubdiff_inner_subset_clarkeJacobian_adjoint` establishing
     `\partial_B H(\bar{x})^T z \subset \partial \langle z, H \rangle(\bar{x}) \subset`
     `\partial_C H(\bar{x})^T z`, together with Euclidean matrix-transpose forms;
   - Exact formulas for `H(x) = |x|` at `0` for `z ≥ 0` and `z < 0`, strictly separating both
     inclusions (`z = 1` for the first inclusion and `z = -1` for the second);
   - Necessary Bouligand-Jacobian and sufficient Clarke-Jacobian nonsingularity criteria for
     metric regularity (`forall_bouligandJacobian_bijective_of_isMetricallyRegularAt`,
     `forall_bouligandJacobian_det_ne_zero_of_isMetricallyRegularAt`,
     `isMetricallyRegularAt_of_hasMaximalRankClarkeJacobian_via_subdiff`) and a concrete
     non-differentiable joint-satisfiability witness (`fun x : ℝ ↦ 2 * x + |x|` at `0`).

## Main declarations

In `Papers.arxiv_1009_0410`:
- `bDiffNewtonDirSet`, `mem_bDiffNewtonDirSet_iff_of_hasRightDirDerivAt`, `IsBDiffNewtonSeq`,
  `isBDiffNewtonSeq_iff_exists_dir`, `bDiffNewtonDirSet_subset_newtonDirSet`,
  `bDiffNewtonDirSet_eq_newtonDirSet_of_locallyLipschitzAt_of_hasRightDirDerivAt`,
  `isBDiffNewtonSeq_iff_isGeneralizedNewtonSeq_of_locallyLipschitz_of_hasRightDirDeriv`.
- `isMetricallyRegularAt_iff_ker_coderivative_eq_zero_of_locallyLipschitzAt`,
  `isMetricallyRegularAt_iff_ker_scalarized_subdiff_eq_zero`.
- `bDiffNewton_local_superlinear_convergence_of_isMetricallyRegularAt`,
  `bDiffNewton_local_superlinear_convergence_of_ker_scalarized_subdiff`,
  `bDiffNewton_local_superlinear_convergence_of_zero_notMem_thibaultDeriv`,
  `bDiffNewton_local_superlinear_convergence_of_hasMaximalRankClarkeJacobian`,
  `bDiffNewton_local_superlinear_convergence_of_forall_clarkeJacobian_det_ne_zero`.
- `bouligandJacobian_adjoint_subset_innerLimitingSubdiff_inner`,
  `innerLimitingSubdiff_inner_subset_clarkeJacobian_adjoint`,
  `bouligandJacobian_transpose_mulVec_subset_innerLimitingSubdiff_sum`,
  `innerLimitingSubdiff_sum_subset_clarkeJacobian_transpose_mulVec`,
  `bouligandJacobian_abs_zero_adjoint_apply`, `clarkeJacobian_abs_zero_adjoint_apply`,
  `innerLimitingSubdiff_mul_abs_zero_of_nonneg`, `innerLimitingSubdiff_mul_abs_zero_of_neg`,
  `bouligandJacobian_abs_zero_adjoint_ssubset_innerLimitingSubdiff`,
  `innerLimitingSubdiff_abs_zero_ssubset_clarkeJacobian_adjoint`,
  `forall_bouligandJacobian_bijective_of_isMetricallyRegularAt`,
  `forall_bouligandJacobian_det_ne_zero_of_isMetricallyRegularAt`,
  `isMetricallyRegularAt_of_hasMaximalRankClarkeJacobian_via_subdiff`,
  `bDiffNewton_twoMulAddAbs_local_superlinear_convergence`.

## Source correspondence

Anchored to `hkmp10.tex` (Section 5, lines 1470–1704):
- Equations (5.1), (5.2), and generalized Newton reduction (lines 1481–1503):
  `bDiffNewtonDirSet`, `IsBDiffNewtonSeq`, `bDiffNewtonDirSet_subset_newtonDirSet`,
  `bDiffNewtonDirSet_eq_newtonDirSet_of_locallyLipschitzAt_of_hasRightDirDerivAt`,
  `isBDiffNewtonSeq_iff_isGeneralizedNewtonSeq_of_locallyLipschitz_of_hasRightDirDeriv`.
- `Theorem 5.1` (equation (5.3), lines 1514–1542):
  `isMetricallyRegularAt_iff_ker_coderivative_eq_zero_of_locallyLipschitzAt`,
  `isMetricallyRegularAt_iff_ker_scalarized_subdiff_eq_zero`,
  `bDiffNewton_local_superlinear_convergence_of_isMetricallyRegularAt`,
  `bDiffNewton_local_superlinear_convergence_of_ker_scalarized_subdiff`.
- `Corollary 5.2` (lines 1547–1569):
  `bDiffNewton_local_superlinear_convergence_of_zero_notMem_thibaultDeriv`,
  `bDiffNewton_local_superlinear_convergence_of_hasMaximalRankClarkeJacobian`,
  `bDiffNewton_local_superlinear_convergence_of_forall_clarkeJacobian_det_ne_zero`.
- `Proposition 5.3` (equation (5.4), lines 1591–1675):
  `bouligandJacobian_adjoint_subset_innerLimitingSubdiff_inner`,
  `innerLimitingSubdiff_inner_subset_clarkeJacobian_adjoint`,
  `bouligandJacobian_transpose_mulVec_subset_innerLimitingSubdiff_sum`,
  `innerLimitingSubdiff_sum_subset_clarkeJacobian_transpose_mulVec`,
  `bouligandJacobian_abs_zero_adjoint_apply`, `clarkeJacobian_abs_zero_adjoint_apply`,
  `innerLimitingSubdiff_mul_abs_zero_of_nonneg`, `innerLimitingSubdiff_mul_abs_zero_of_neg`,
  `bouligandJacobian_abs_zero_adjoint_ssubset_innerLimitingSubdiff`,
  `innerLimitingSubdiff_abs_zero_ssubset_clarkeJacobian_adjoint`,
  `forall_bouligandJacobian_bijective_of_isMetricallyRegularAt`,
  `forall_bouligandJacobian_det_ne_zero_of_isMetricallyRegularAt`,
  `isMetricallyRegularAt_of_hasMaximalRankClarkeJacobian_via_subdiff`.
-/

public section

open Filter Set
open scoped Topology NNReal Pointwise InnerProductSpace RealInnerProductSpace Matrix

namespace Papers.arxiv_1009_0410

/-! ### Part 1: B-Differentiable Newton Method and Generalized Newton Reduction -/

section BDifferentiableNewton

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Solution set `{d : E | H'(x; d) = -H x}` to the $B$-differentiable Newton equation
`-H x = H'(x; d)` when `H : E → F` is right directionally differentiable at `x`. -/
def bDiffNewtonDirSet (H : E → F) (x : E) : Set E :=
  {d : E | ∃ D : E → F, Optimization.HasRightDirDerivAt H D x ∧ D d = -H x}

/-- Definitional unfolding of `bDiffNewtonDirSet`. -/
theorem bDiffNewtonDirSet_def (H : E → F) (x : E) :
    bDiffNewtonDirSet H x =
      {d : E | ∃ D : E → F, Optimization.HasRightDirDerivAt H D x ∧ D d = -H x} := by rfl

/-- Membership characterization for `bDiffNewtonDirSet`. -/
@[simp, grind =]
theorem mem_bDiffNewtonDirSet_iff {H : E → F} {x d : E} :
    d ∈ bDiffNewtonDirSet H x ↔
      ∃ D : E → F, Optimization.HasRightDirDerivAt H D x ∧ D d = -H x := Iff.rfl

/-- Membership in `bDiffNewtonDirSet H x` given an explicit right directional derivative `D`. -/
theorem mem_bDiffNewtonDirSet_iff_of_hasRightDirDerivAt {H : E → F} {D : E → F} {x d : E}
    (hD : Optimization.HasRightDirDerivAt H D x) :
    d ∈ bDiffNewtonDirSet H x ↔ D d = -H x :=
  ⟨fun ⟨_, hD', hEq⟩ ↦ (hD'.unique hD) ▸ hEq, fun hEq ↦ ⟨D, hD, hEq⟩⟩

/-- Predicate expressing that `xSeq : ℕ → E` is a $B$-differentiable Newton sequence for `H`:
every increment `xSeq (k + 1) - xSeq k` solves `-H (xSeq k) = H'(xSeq k; d^k)`. -/
def IsBDiffNewtonSeq (H : E → F) (xSeq : ℕ → E) : Prop :=
  ∀ k : ℕ, xSeq (k + 1) - xSeq k ∈ bDiffNewtonDirSet H (xSeq k)

/-- Definitional unfolding of `IsBDiffNewtonSeq`. -/
theorem isBDiffNewtonSeq_def (H : E → F) (xSeq : ℕ → E) :
    IsBDiffNewtonSeq H xSeq =
      (∀ k : ℕ, xSeq (k + 1) - xSeq k ∈ bDiffNewtonDirSet H (xSeq k)) := by rfl

/-- Logical characterization of `IsBDiffNewtonSeq`. -/
@[simp, grind =]
theorem isBDiffNewtonSeq_iff {H : E → F} {xSeq : ℕ → E} :
    IsBDiffNewtonSeq H xSeq ↔
      ∀ k : ℕ, xSeq (k + 1) - xSeq k ∈ bDiffNewtonDirSet H (xSeq k) := Iff.rfl

/-- Equivalence between `IsBDiffNewtonSeq` and the existence of step directions
`dSeq k ∈ bDiffNewtonDirSet H (xSeq k)` with `xSeq (k + 1) = xSeq k + dSeq k`. -/
theorem isBDiffNewtonSeq_iff_exists_dir {H : E → F} {xSeq : ℕ → E} :
    IsBDiffNewtonSeq H xSeq ↔ ∃ dSeq : ℕ → E,
      ∀ k : ℕ, dSeq k ∈ bDiffNewtonDirSet H (xSeq k) ∧ xSeq (k + 1) = xSeq k + dSeq k :=
  ⟨fun h ↦ ⟨fun k ↦ xSeq (k + 1) - xSeq k, fun k ↦ ⟨h k, (add_sub_cancel (xSeq k) _).symm⟩⟩,
    fun ⟨dSeq, hd⟩ k ↦ by
      rw [(hd k).2, add_sub_cancel_left]
      exact (hd k).1⟩

/-- Unconditional inclusion of the $B$-differentiable Newton direction set into the
graphical-derivative Newton direction set `newtonDirSet H x`. -/
theorem bDiffNewtonDirSet_subset_newtonDirSet (H : E → F) (x : E) :
    bDiffNewtonDirSet H x ⊆ newtonDirSet H x := by
  rintro d ⟨D, hD, hEq⟩
  rw [mem_newtonDirSet_iff]
  refine restrGraphicalDeriv_subset_graphicalDeriv (fun u ↦ {H u}) x (H x) d ?_
  rw [restrGraphicalDeriv_singleton_eq_of_hasRightDirDerivAt hD d, mem_singleton_iff]
  exact hEq.symm

/-- When `H` is locally Lipschitz and right directionally differentiable at `x`, the
$B$-differentiable Newton direction set coincides with `newtonDirSet H x`. -/
theorem bDiffNewtonDirSet_eq_newtonDirSet_of_locallyLipschitzAt_of_hasRightDirDerivAt
    {H : E → F} {D : E → F} {x : E}
    (hLip : VariationalAnalysis.LocallyLipschitzAt H x)
    (hD : Optimization.HasRightDirDerivAt H D x) :
    bDiffNewtonDirSet H x = newtonDirSet H x := by
  ext d
  rw [mem_bDiffNewtonDirSet_iff_of_hasRightDirDerivAt hD, mem_newtonDirSet_iff,
    ← restrGraphicalDeriv_singleton_eq_graphicalDeriv_of_locallyLipschitzAt hLip d,
    restrGraphicalDeriv_singleton_eq_of_hasRightDirDerivAt hD d, mem_singleton_iff, eq_comm]

/-- Every $B$-differentiable Newton sequence is unconditionally a generalized Newton sequence. -/
theorem isBDiffNewtonSeq_imp_isGeneralizedNewtonSeq {H : E → F} {xSeq : ℕ → E}
    (h : IsBDiffNewtonSeq H xSeq) : IsGeneralizedNewtonSeq H xSeq :=
  isGeneralizedNewtonSeq_iff.mpr fun k ↦ bDiffNewtonDirSet_subset_newtonDirSet H (xSeq k) (h k)

/-- On any set `U` where `H` is locally Lipschitz and right directionally differentiable,
$B$-differentiable Newton sequences and generalized Newton sequences coincide. -/
theorem isBDiffNewtonSeq_iff_isGeneralizedNewtonSeq_of_locallyLipschitz_of_hasRightDirDeriv
    {H : E → F} {U : Set E} {xSeq : ℕ → E}
    (hx : ∀ k : ℕ, xSeq k ∈ U)
    (hLip : ∀ x ∈ U, VariationalAnalysis.LocallyLipschitzAt H x)
    (hDir : ∀ x ∈ U, ∃ D : E → F, Optimization.HasRightDirDerivAt H D x) :
    IsBDiffNewtonSeq H xSeq ↔ IsGeneralizedNewtonSeq H xSeq := by
  refine ⟨isBDiffNewtonSeq_imp_isGeneralizedNewtonSeq, fun h k ↦ ?_⟩
  obtain ⟨D, hD⟩ := hDir (xSeq k) (hx k)
  rw [bDiffNewtonDirSet_eq_newtonDirSet_of_locallyLipschitzAt_of_hasRightDirDerivAt
    (hLip (xSeq k) (hx k)) hD]
  exact isGeneralizedNewtonSeq_iff.mp h k

end BDifferentiableNewton

/-! ### Part 2: Scalarized Mordukhovich Coderivative Criterion -/

section ScalarizedCoderivativeCriterion

private lemma isMetricallyRegularAt_congr_closedBall {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [NormedAddCommGroup H₂]
    {A B : H₁ → H₂} {xBar : H₁} {r : ℝ} (hr : 0 < r)
    (hEq : ∀ x ∈ Metric.closedBall xBar r, A x = B x)
    (hContA : ContinuousAt A xBar)
    (hReg : VariationalAnalysis.IsMetricallyRegularAt A xBar) :
    VariationalAnalysis.IsMetricallyRegularAt B xBar := by
  obtain ⟨μ, hμ, U, hU, V, hV, hMR⟩ := hReg
  let δ : ℝ := r / (4 * μ)
  have hδ : 0 < δ := div_pos hr (by positivity)
  have hAxBar : A xBar = B xBar := hEq xBar (Metric.mem_closedBall_self hr.le)
  let U' : Set H₁ :=
    U ∩ Metric.ball xBar (r / 2) ∩ A ⁻¹' Metric.ball (A xBar) δ
  let V' : Set H₂ := V ∩ Metric.ball (A xBar) δ
  have hU' : U' ∈ 𝓝 xBar :=
    Filter.inter_mem (Filter.inter_mem hU (Metric.ball_mem_nhds xBar (half_pos hr)))
      (hContA.preimage_mem_nhds (Metric.ball_mem_nhds (A xBar) hδ))
  have hV' : V' ∈ 𝓝 (B xBar) := by
    rw [← hAxBar]
    exact Filter.inter_mem hV (Metric.ball_mem_nhds (A xBar) hδ)
  refine ⟨μ, hμ, U', hU', V', hV', fun x hx y hy ↦ ?_⟩
  obtain ⟨⟨hxU, hxBall⟩, hAxBall⟩ := hx
  obtain ⟨hyV, hyBall⟩ := hy
  have hxCB : x ∈ Metric.closedBall xBar r :=
    Metric.closedBall_subset_closedBall (half_le_self hr.le) (Metric.ball_subset_closedBall hxBall)
  have hBx : B x = A x := (hEq x hxCB).symm
  obtain ⟨z, hzEq, hzBound⟩ := hMR x hxU y hyV
  have hyAx : ‖y - A x‖ < r / (2 * μ) := by
    have h1 : ‖y - A xBar‖ < δ := by simpa [dist_eq_norm] using Metric.mem_ball.mp hyBall
    have h2 : ‖A xBar - A x‖ < δ := by
      rw [norm_sub_rev]; simpa [dist_eq_norm] using Metric.mem_ball.mp hAxBall
    calc ‖y - A x‖ ≤ ‖y - A xBar‖ + ‖A xBar - A x‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < δ + δ := add_lt_add h1 h2
      _ = r / (2 * μ) := by dsimp only [δ]; field_simp [hμ.ne']; ring
  have hzx : ‖z - x‖ ≤ r / 2 := by
    calc ‖z - x‖ ≤ μ * ‖y - A x‖ := hzBound
      _ ≤ μ * (r / (2 * μ)) := mul_le_mul_of_nonneg_left hyAx.le hμ.le
      _ = r / 2 := by field_simp [hμ.ne']
  have hzCB : z ∈ Metric.closedBall xBar r := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hxN : ‖x - xBar‖ < r / 2 := by simpa [dist_eq_norm] using Metric.mem_ball.mp hxBall
    linarith [norm_sub_le_norm_sub_add_norm_sub z x xBar]
  refine ⟨z, ?_, ?_⟩
  · rw [← hEq z hzCB]; exact hzEq
  · rw [hBx]; exact hzBound

/-- Local Mordukhovich coderivative criterion for a map `H : H₁ → H₂` that is locally Lipschitz at
`xBar` between finite-dimensional real inner product spaces (without global continuity). -/
theorem isMetricallyRegularAt_iff_ker_coderivative_eq_zero_of_locallyLipschitzAt
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [FiniteDimensional ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [FiniteDimensional ℝ H₂]
    {H : H₁ → H₂} {xBar : H₁} (hLip : VariationalAnalysis.LocallyLipschitzAt H xBar) :
    VariationalAnalysis.IsMetricallyRegularAt H xBar ↔
      ∀ z : H₂,
        (0 : H₁) ∈ VariationalAnalysis.innerLimitingCoderivative (fun x ↦ {H x}) xBar (H xBar) z →
          z = 0 := by
  obtain ⟨K, r₀, hr₀, hLipOn⟩ := hLip.exists_ball_lipschitzOnWith
  let r : ℝ := r₀ / 2
  have hr : 0 < r := half_pos hr₀
  let ρ : H₁ → H₁ := fun x ↦ xBar + (r / max r ‖x - xBar‖) • (x - xBar)
  have hDenPos : ∀ x : H₁, 0 < max r ‖x - xBar‖ := fun x ↦ lt_of_lt_of_le hr (le_max_left _ _)
  have hρCont : Continuous ρ :=
    continuous_const.add
      ((continuous_const.div (continuous_const.max (continuous_id.sub continuous_const).norm)
        fun x ↦ (hDenPos x).ne').smul (continuous_id.sub continuous_const))
  have hρMem : ∀ x : H₁, ρ x ∈ Metric.closedBall xBar r := fun x ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (div_nonneg hr.le (hDenPos x).le), div_mul_eq_mul_div,
      div_le_iff₀ (hDenPos x)]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) hr.le
  have hρEq : ∀ x ∈ Metric.closedBall xBar r, ρ x = x := fun x hx ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm] at hx
    simp [ρ, max_eq_left hx, div_self hr.ne']
  let H' : H₁ → H₂ := H ∘ ρ
  have hContH' : Continuous H' :=
    (hLipOn.continuousOn.mono (Metric.closedBall_subset_ball (half_lt_self hr₀))).comp_continuous
      hρCont hρMem
  have hH'Eq : ∀ x ∈ Metric.closedBall xBar r, H' x = H x := fun x hx ↦ congrArg H (hρEq x hx)
  have hH'xBar : H' xBar = H xBar := hH'Eq xBar (Metric.mem_closedBall_self hr.le)
  have hRegEquiv :
      VariationalAnalysis.IsMetricallyRegularAt H xBar ↔
        VariationalAnalysis.IsMetricallyRegularAt H' xBar :=
    ⟨isMetricallyRegularAt_congr_closedBall hr (fun x hx ↦ (hH'Eq x hx).symm) hLip.continuousAt,
      isMetricallyRegularAt_congr_closedBall hr hH'Eq hContH'.continuousAt⟩
  have hNhds : (fun x ↦ ({H x} : Set H₂)) =ᶠ[𝓝 xBar] (fun x ↦ {H' x}) :=
    Filter.mem_of_superset (Metric.closedBall_mem_nhds xBar hr) fun x hx ↦
      show ({H x} : Set H₂) = {H' x} by rw [hH'Eq x hx]
  have hCodEq : ∀ z : H₂,
      VariationalAnalysis.innerLimitingCoderivative (fun x ↦ {H x}) xBar (H xBar) z =
        VariationalAnalysis.innerLimitingCoderivative (fun x ↦ {H' x}) xBar (H' xBar) z :=
    fun z ↦ by
      rw [hH'xBar]
      exact VariationalAnalysis.innerLimitingCoderivative_congr_nhds hNhds z
  rw [hRegEquiv, isMetricallyRegularAt_iff_ker_coderivative_eq_zero hContH' xBar]
  simp_rw [hCodEq]

/-- **Scalarized Mordukhovich coderivative criterion** (equation (5.3)): for a map `H : H₁ → H₂`
locally Lipschitz at `xBar` between finite-dimensional real inner product spaces,
`IsMetricallyRegularAt H xBar` holds if and only if
`∀ z, 0 ∈ innerLimitingSubdiff (fun x ↦ ((⟪z, H x⟫_ℝ : ℝ) : EReal)) xBar → z = 0`. -/
theorem isMetricallyRegularAt_iff_ker_scalarized_subdiff_eq_zero
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [FiniteDimensional ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [FiniteDimensional ℝ H₂]
    {H : H₁ → H₂} {xBar : H₁} (hLip : VariationalAnalysis.LocallyLipschitzAt H xBar) :
    VariationalAnalysis.IsMetricallyRegularAt H xBar ↔
      ∀ z : H₂,
        (0 : H₁) ∈
            VariationalAnalysis.innerLimitingSubdiff (fun x ↦ ((⟪z, H x⟫_ℝ : ℝ) : EReal)) xBar →
          z = 0 := by
  rw [isMetricallyRegularAt_iff_ker_coderivative_eq_zero_of_locallyLipschitzAt hLip]
  refine forall_congr' fun z ↦ ?_
  rw [VariationalAnalysis.innerLimitingCoderivative_singleton_eq_innerLimitingSubdiff_inner hLip z]

end ScalarizedCoderivativeCriterion

/-! ### Part 3: Solvability and Local Superlinear Convergence (Theorem 5.1 and Corollary 5.2) -/

section BDifferentiableNewtonConvergence

/-- **Theorem 5.1 (solvability and local superlinear convergence via metric regularity)**:
if `H : E → E` on a finite-dimensional real normed space `E` satisfies `H xBar = 0`, is
semismooth at `xBar` (`IsSemismoothAt H xBar`, encoding local Lipschitz continuity, right
directional differentiability on a neighborhood of `xBar`, and the directional Clarke-Jacobian
limit condition), is locally injective around `xBar`, and is metrically regular around `xBar`,
then on some closed ball `Metric.closedBall xBar ε` (`ε > 0`) the $B$-differentiable Newton
equation `-H x = H'(x; d)` is solvable, a $B$-differentiable Newton sequence exists from every
starting point `x0 ∈ Metric.closedBall xBar ε`, and every $B$-differentiable Newton sequence
starting in `Metric.closedBall xBar ε` remains in that ball, contracts by `1 / 2` per step,
converges to `xBar`, and converges superlinearly. -/
theorem bDiffNewton_local_superlinear_convergence_of_isMetricallyRegularAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : E → E} {xBar : E} (HxBar : H xBar = 0)
    (hSemi : IsSemismoothAt H xBar)
    (hInj : ∃ U ∈ 𝓝 xBar, Set.InjOn H U)
    (hReg : VariationalAnalysis.IsMetricallyRegularAt H xBar) :
    ∃ ε > (0 : ℝ),
      (∀ x ∈ Metric.closedBall xBar ε, (bDiffNewtonDirSet H x).Nonempty) ∧
      ∀ x0 ∈ Metric.closedBall xBar ε,
        (∃ xSeq : ℕ → E, xSeq 0 = x0 ∧ IsBDiffNewtonSeq H xSeq) ∧
        ∀ xSeq : ℕ → E, xSeq 0 = x0 → IsBDiffNewtonSeq H xSeq →
          (∀ k : ℕ, xSeq k ∈ Metric.closedBall xBar ε) ∧
          (∀ k : ℕ, ‖xSeq (k + 1) - xBar‖ ≤ (1 / 2 : ℝ) * ‖xSeq k - xBar‖) ∧
          Tendsto xSeq atTop (𝓝 xBar) ∧
          (fun k ↦ xSeq (k + 1) - xBar) =o[atTop] (fun k ↦ xSeq k - xBar) := by
  obtain ⟨hLip, hDir, _⟩ := isSemismoothAt_iff.mp hSemi
  obtain ⟨_, U_lip, hU_lip, hLipOn⟩ := VariationalAnalysis.locallyLipschitzAt_iff.mp hLip
  have hH1 : SatisfiesH1 H xBar :=
    satisfiesH1_of_isMetricallyRegularAt hLip.continuousAt hReg
      (isDirectionallyBoundedAround_of_locallyLipschitzAt hLip) hInj
  have hH2 : SatisfiesH2 H xBar := satisfiesH2_of_isSemismoothAt hSemi
  obtain ⟨ε₀, hε₀, hSolv₀, hConv₀⟩ :=
    local_superlinear_convergence HxBar hLip.continuousAt hReg hH1 hH2
  obtain ⟨r, hr, hrSub⟩ := Metric.mem_nhds_iff.mp (inter_mem (interior_mem_nhds.mpr hU_lip) hDir)
  let ε : ℝ := min ε₀ (r / 2)
  have hεPos : 0 < ε := lt_min hε₀ (half_pos hr)
  have hBallSubε₀ : Metric.closedBall xBar ε ⊆ Metric.closedBall xBar ε₀ :=
    Metric.closedBall_subset_closedBall (min_le_left _ _)
  have hBallSubR : Metric.closedBall xBar ε ⊆ Metric.ball xBar r := fun x hx ↦
    Metric.mem_ball.mpr <| (Metric.mem_closedBall.mp hx).trans_lt <|
      (min_le_right _ _).trans_lt (half_lt_self hr)
  have hLipBall : ∀ x ∈ Metric.closedBall xBar ε, VariationalAnalysis.LocallyLipschitzAt H x :=
    fun x hx ↦ hLipOn.locallyLipschitzAt
      (Filter.mem_of_superset (isOpen_interior.mem_nhds (hrSub (hBallSubR hx)).1)
        interior_subset)
  have hDirBall : ∀ x ∈ Metric.closedBall xBar ε,
      ∃ D : E → E, Optimization.HasRightDirDerivAt H D x :=
    fun x hx ↦ (hrSub (hBallSubR hx)).2
  have hSolv : ∀ x ∈ Metric.closedBall xBar ε, (bDiffNewtonDirSet H x).Nonempty := fun x hx ↦ by
    obtain ⟨D, hD⟩ := hDirBall x hx
    rw [bDiffNewtonDirSet_eq_newtonDirSet_of_locallyLipschitzAt_of_hasRightDirDerivAt
      (hLipBall x hx) hD]
    exact hSolv₀ x (hBallSubε₀ hx)
  refine ⟨ε, hεPos, hSolv, fun x0 hx0 ↦ ?_⟩
  obtain ⟨⟨xSeq₀, hxSeq₀, hNewt₀⟩, hAll₀⟩ := hConv₀ x0 (hBallSubε₀ hx0)
  have hStay : ∀ xSeq : ℕ → E, xSeq 0 = x0 →
      (∀ k : ℕ, ‖xSeq (k + 1) - xBar‖ ≤ (1 / 2 : ℝ) * ‖xSeq k - xBar‖) →
      ∀ k : ℕ, xSeq k ∈ Metric.closedBall xBar ε := fun xSeq hxSeq0 hContract k ↦ by
    induction k with
    | zero => simpa [hxSeq0] using hx0
    | succ k ih =>
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hkPrev : ‖xSeq k - xBar‖ ≤ ε := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using ih
      linarith [hContract k, hεPos]
  have hExBDiff : ∃ xSeq : ℕ → E, xSeq 0 = x0 ∧ IsBDiffNewtonSeq H xSeq := by
    obtain ⟨-, hContract₀, -, -⟩ := hAll₀ xSeq₀ hxSeq₀ hNewt₀
    refine ⟨xSeq₀, hxSeq₀, ?_⟩
    exact (isBDiffNewtonSeq_iff_isGeneralizedNewtonSeq_of_locallyLipschitz_of_hasRightDirDeriv
      (hStay xSeq₀ hxSeq₀ hContract₀) hLipBall hDirBall).mpr hNewt₀
  refine ⟨hExBDiff, fun xSeq hxSeq0 hBDiff ↦ ?_⟩
  obtain ⟨-, hContract, hTendsto, hLittleO⟩ :=
    hAll₀ xSeq hxSeq0 (isBDiffNewtonSeq_imp_isGeneralizedNewtonSeq hBDiff)
  exact ⟨hStay xSeq hxSeq0 hContract, hContract, hTendsto, hLittleO⟩

/-- **Theorem 5.1 (scalarized coderivative criterion (5.3))**:
on a finite-dimensional real inner product space `E`, if `H : E → E` satisfies `H xBar = 0`, is
semismooth at `xBar`, is locally injective around `xBar`, and satisfies
`∀ z, 0 ∈ ∂⟨z, H⟩(xBar) → z = 0`, then the $B$-differentiable Newton method is well defined near
`xBar` and converges locally superlinearly to `xBar`. -/
theorem bDiffNewton_local_superlinear_convergence_of_ker_scalarized_subdiff
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {H : E → E} {xBar : E} (HxBar : H xBar = 0)
    (hSemi : IsSemismoothAt H xBar)
    (hInj : ∃ U ∈ 𝓝 xBar, Set.InjOn H U)
    (hKer : ∀ z : E,
      (0 : E) ∈ VariationalAnalysis.innerLimitingSubdiff
        (fun x ↦ ((⟪z, H x⟫_ℝ : ℝ) : EReal)) xBar → z = 0) :
    ∃ ε > (0 : ℝ),
      (∀ x ∈ Metric.closedBall xBar ε, (bDiffNewtonDirSet H x).Nonempty) ∧
      ∀ x0 ∈ Metric.closedBall xBar ε,
        (∃ xSeq : ℕ → E, xSeq 0 = x0 ∧ IsBDiffNewtonSeq H xSeq) ∧
        ∀ xSeq : ℕ → E, xSeq 0 = x0 → IsBDiffNewtonSeq H xSeq →
          (∀ k : ℕ, xSeq k ∈ Metric.closedBall xBar ε) ∧
          (∀ k : ℕ, ‖xSeq (k + 1) - xBar‖ ≤ (1 / 2 : ℝ) * ‖xSeq k - xBar‖) ∧
          Tendsto xSeq atTop (𝓝 xBar) ∧
          (fun k ↦ xSeq (k + 1) - xBar) =o[atTop] (fun k ↦ xSeq k - xBar) :=
  bDiffNewton_local_superlinear_convergence_of_isMetricallyRegularAt HxBar hSemi hInj
    ((isMetricallyRegularAt_iff_ker_scalarized_subdiff_eq_zero
      (isSemismoothAt_iff.mp hSemi).1).mpr hKer)

/-- **Corollary 5.2 (via Thibault's derivative)**:
if `H : E → E` on a finite-dimensional real normed space `E` satisfies `H xBar = 0`, is
semismooth at `xBar`, and satisfies `0 ∉ thibaultDeriv H xBar z` for every nonzero `z`, then `H`
is automatically locally injective and metrically regular around `xBar`, so the $B$-differentiable
Newton method is well defined near `xBar` and converges locally superlinearly to `xBar`. -/
theorem bDiffNewton_local_superlinear_convergence_of_zero_notMem_thibaultDeriv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : E → E} {xBar : E} (HxBar : H xBar = 0)
    (hSemi : IsSemismoothAt H xBar)
    (hthib : ∀ z : E, z ≠ 0 → (0 : E) ∉ thibaultDeriv H xBar z) :
    ∃ ε > (0 : ℝ),
      (∀ x ∈ Metric.closedBall xBar ε, (bDiffNewtonDirSet H x).Nonempty) ∧
      ∀ x0 ∈ Metric.closedBall xBar ε,
        (∃ xSeq : ℕ → E, xSeq 0 = x0 ∧ IsBDiffNewtonSeq H xSeq) ∧
        ∀ xSeq : ℕ → E, xSeq 0 = x0 → IsBDiffNewtonSeq H xSeq →
          (∀ k : ℕ, xSeq k ∈ Metric.closedBall xBar ε) ∧
          (∀ k : ℕ, ‖xSeq (k + 1) - xBar‖ ≤ (1 / 2 : ℝ) * ‖xSeq k - xBar‖) ∧
          Tendsto xSeq atTop (𝓝 xBar) ∧
          (fun k ↦ xSeq (k + 1) - xBar) =o[atTop] (fun k ↦ xSeq k - xBar) :=
  let hLip := (isSemismoothAt_iff.mp hSemi).1
  bDiffNewton_local_superlinear_convergence_of_isMetricallyRegularAt HxBar hSemi
    (exists_nhds_injOn_of_zero_notMem_thibaultDeriv hLip hthib)
    (isMetricallyRegularAt_of_zero_notMem_thibaultDeriv hLip hthib)

/-- **Corollary 5.2 (maximal-rank Clarke generalized Jacobian specialization)**:
if `H : E → E` on a finite-dimensional real normed space `E` satisfies `H xBar = 0`, is
semismooth at `xBar`, and has maximal-rank Clarke generalized Jacobian at `xBar`, then the
$B$-differentiable Newton method is well defined near `xBar` and converges locally superlinearly to
`xBar`. -/
theorem bDiffNewton_local_superlinear_convergence_of_hasMaximalRankClarkeJacobian
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : E → E} {xBar : E} (HxBar : H xBar = 0)
    (hSemi : IsSemismoothAt H xBar)
    (hmax : VariationalAnalysis.HasMaximalRankClarkeJacobian H xBar) :
    ∃ ε > (0 : ℝ),
      (∀ x ∈ Metric.closedBall xBar ε, (bDiffNewtonDirSet H x).Nonempty) ∧
      ∀ x0 ∈ Metric.closedBall xBar ε,
        (∃ xSeq : ℕ → E, xSeq 0 = x0 ∧ IsBDiffNewtonSeq H xSeq) ∧
        ∀ xSeq : ℕ → E, xSeq 0 = x0 → IsBDiffNewtonSeq H xSeq →
          (∀ k : ℕ, xSeq k ∈ Metric.closedBall xBar ε) ∧
          (∀ k : ℕ, ‖xSeq (k + 1) - xBar‖ ≤ (1 / 2 : ℝ) * ‖xSeq k - xBar‖) ∧
          Tendsto xSeq atTop (𝓝 xBar) ∧
          (fun k ↦ xSeq (k + 1) - xBar) =o[atTop] (fun k ↦ xSeq k - xBar) :=
  bDiffNewton_local_superlinear_convergence_of_zero_notMem_thibaultDeriv HxBar hSemi
    fun _ hz ↦ zero_notMem_thibaultDeriv_of_hasMaximalRankClarkeJacobian
      (isSemismoothAt_iff.mp hSemi).1 hmax hz

/-- **Corollary 5.2 (determinant nonsingularity specialization, Qi–Sun)**:
if `H : E → E` on a finite-dimensional real normed space `E` satisfies `H xBar = 0`, is
semismooth at `xBar`, and `A.det ≠ 0` for every `A ∈ clarkeJacobian H xBar`, then the
$B$-differentiable Newton method is well defined near `xBar` and converges locally superlinearly to
`xBar`. -/
theorem bDiffNewton_local_superlinear_convergence_of_forall_clarkeJacobian_det_ne_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : E → E} {xBar : E} (HxBar : H xBar = 0)
    (hSemi : IsSemismoothAt H xBar)
    (hdet : ∀ A ∈ VariationalAnalysis.clarkeJacobian H xBar, A.det ≠ 0) :
    ∃ ε > (0 : ℝ),
      (∀ x ∈ Metric.closedBall xBar ε, (bDiffNewtonDirSet H x).Nonempty) ∧
      ∀ x0 ∈ Metric.closedBall xBar ε,
        (∃ xSeq : ℕ → E, xSeq 0 = x0 ∧ IsBDiffNewtonSeq H xSeq) ∧
        ∀ xSeq : ℕ → E, xSeq 0 = x0 → IsBDiffNewtonSeq H xSeq →
          (∀ k : ℕ, xSeq k ∈ Metric.closedBall xBar ε) ∧
          (∀ k : ℕ, ‖xSeq (k + 1) - xBar‖ ≤ (1 / 2 : ℝ) * ‖xSeq k - xBar‖) ∧
          Tendsto xSeq atTop (𝓝 xBar) ∧
          (fun k ↦ xSeq (k + 1) - xBar) =o[atTop] (fun k ↦ xSeq k - xBar) :=
  bDiffNewton_local_superlinear_convergence_of_hasMaximalRankClarkeJacobian HxBar hSemi
    (VariationalAnalysis.hasMaximalRankClarkeJacobian_iff_forall_det_ne_zero.mpr hdet)

end BDifferentiableNewtonConvergence

/-! ### Part 4: Bouligand, Limiting-Subdifferential, and Clarke Inclusions -/

section SubdifferentialInclusions

/-- **Proposition 5.3 (first inclusion)**: for a locally Lipschitz map `H : H₁ → H₂` between
finite-dimensional real inner product spaces and every `z : H₂`,
`∂_B H(xBar)^* z ⊆ ∂⟨z, H⟩(xBar)`. -/
theorem bouligandJacobian_adjoint_subset_innerLimitingSubdiff_inner
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [FiniteDimensional ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [FiniteDimensional ℝ H₂]
    {H : H₁ → H₂} {xBar : H₁} (hH : VariationalAnalysis.LocallyLipschitzAt H xBar) (z : H₂) :
    (fun A : H₁ →L[ℝ] H₂ ↦ ContinuousLinearMap.adjoint A z) ''
        VariationalAnalysis.bouligandJacobian H xBar ⊆
      VariationalAnalysis.innerLimitingSubdiff (fun x ↦ ((⟪z, H x⟫_ℝ : ℝ) : EReal)) xBar := by
  rintro _ ⟨A, hA, rfl⟩
  rw [← VariationalAnalysis.innerLimitingCoderivative_singleton_eq_innerLimitingSubdiff_inner hH z]
  exact VariationalAnalysis.adjoint_mem_innerLimitingCoderivative_of_mem_bouligandJacobian hH hA z

/-- **Proposition 5.3 (second inclusion)**: for a locally Lipschitz map `H : H₁ → H₂` between
finite-dimensional real inner product spaces and every `z : H₂`,
`∂⟨z, H⟩(xBar) ⊆ ∂_C H(xBar)^* z`. -/
theorem innerLimitingSubdiff_inner_subset_clarkeJacobian_adjoint
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [FiniteDimensional ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [FiniteDimensional ℝ H₂]
    {H : H₁ → H₂} {xBar : H₁} (hH : VariationalAnalysis.LocallyLipschitzAt H xBar) (z : H₂) :
    VariationalAnalysis.innerLimitingSubdiff (fun x ↦ ((⟪z, H x⟫_ℝ : ℝ) : EReal)) xBar ⊆
      (fun A : H₁ →L[ℝ] H₂ ↦ ContinuousLinearMap.adjoint A z) ''
        VariationalAnalysis.clarkeJacobian H xBar := by
  rw [← VariationalAnalysis.innerLimitingCoderivative_singleton_eq_innerLimitingSubdiff_inner hH z,
    ← convexHull_innerLimitingCoderivative_singleton_eq hH z]
  exact subset_convexHull ℝ _

/-- Euclidean matrix-transpose form of the first inclusion in Proposition 5.3. -/
theorem bouligandJacobian_transpose_mulVec_subset_innerLimitingSubdiff_sum {n m : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {xBar : EuclideanSpace ℝ (Fin n)} (hH : VariationalAnalysis.LocallyLipschitzAt H xBar)
    (z : EuclideanSpace ℝ (Fin m)) :
    (fun M : Matrix (Fin m) (Fin n) ℝ ↦ WithLp.toLp 2 (Mᵀ *ᵥ z.ofLp)) ''
        (VariationalAnalysis.euclideanCLMToMatrix n m ''
          VariationalAnalysis.bouligandJacobian H xBar) ⊆
      VariationalAnalysis.innerLimitingSubdiff
        (fun x ↦ ((∑ i : Fin m, z i * H x i : ℝ) : EReal)) xBar := by
  rw [← innerLimitingCoderivative_euclidean_eq_innerLimitingSubdiff_sum hH z,
    VariationalAnalysis.innerLimitingCoderivative_singleton_eq_innerLimitingSubdiff_inner hH z]
  rintro _ ⟨M, ⟨A, hA, rfl⟩, rfl⟩
  dsimp only
  rw [← VariationalAnalysis.ofLp_adjoint_eq_transpose_mulVec A z, WithLp.toLp_ofLp]
  exact bouligandJacobian_adjoint_subset_innerLimitingSubdiff_inner hH z ⟨A, hA, rfl⟩

/-- Euclidean matrix-transpose form of the second inclusion in Proposition 5.3. -/
theorem innerLimitingSubdiff_sum_subset_clarkeJacobian_transpose_mulVec {n m : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {xBar : EuclideanSpace ℝ (Fin n)} (hH : VariationalAnalysis.LocallyLipschitzAt H xBar)
    (z : EuclideanSpace ℝ (Fin m)) :
    VariationalAnalysis.innerLimitingSubdiff
        (fun x ↦ ((∑ i : Fin m, z i * H x i : ℝ) : EReal)) xBar ⊆
      (fun M : Matrix (Fin m) (Fin n) ℝ ↦ WithLp.toLp 2 (Mᵀ *ᵥ z.ofLp)) ''
        (VariationalAnalysis.euclideanCLMToMatrix n m ''
          VariationalAnalysis.clarkeJacobian H xBar) := by
  rw [← innerLimitingCoderivative_euclidean_eq_innerLimitingSubdiff_sum hH z,
    VariationalAnalysis.innerLimitingCoderivative_singleton_eq_innerLimitingSubdiff_inner hH z]
  intro g hg
  obtain ⟨A, hA, rfl⟩ := innerLimitingSubdiff_inner_subset_clarkeJacobian_adjoint hH z hg
  refine ⟨VariationalAnalysis.euclideanCLMToMatrix n m A, ⟨A, hA, rfl⟩, ?_⟩
  dsimp only
  rw [← VariationalAnalysis.ofLp_adjoint_eq_transpose_mulVec A z, WithLp.toLp_ofLp]

end SubdifferentialInclusions

section AbsStrictnessWitnesses

private lemma locallyLipschitzAt_abs_zero :
    VariationalAnalysis.LocallyLipschitzAt (abs : ℝ → ℝ) 0 :=
  ⟨1, univ, univ_mem, lipschitzOnWith_iff_dist_le_mul.2 fun x _ y _ ↦ by
    simpa [Real.dist_eq] using abs_abs_sub_abs_le_abs_sub x y⟩

private lemma innerLimitingSubdiff_mul_abs_eq_inner :
    ∀ z : ℝ,
      VariationalAnalysis.innerLimitingSubdiff (fun x : ℝ ↦ ((z * |x| : ℝ) : EReal)) 0 =
        VariationalAnalysis.innerLimitingSubdiff (fun x : ℝ ↦ ((⟪z, |x|⟫_ℝ : ℝ) : EReal)) 0 :=
  fun z ↦ by
    congr 1; ext x; congr 1
    simp [mul_comm]

/-- Exact Bouligand adjoint image of `abs : ℝ → ℝ` at `0`: `{-z, z}`. -/
theorem bouligandJacobian_abs_zero_adjoint_apply (z : ℝ) :
    (fun A : ℝ →L[ℝ] ℝ ↦ ContinuousLinearMap.adjoint A z) ''
        VariationalAnalysis.bouligandJacobian (abs : ℝ → ℝ) 0 =
      {-z, z} := by
  rw [VariationalAnalysis.bouligandJacobian_abs_zero]
  ext w
  simp only [mem_image, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨A, rfl | rfl, rfl⟩
    · right; rw [ContinuousLinearMap.adjoint_id]; rfl
    · left; rw [map_neg, ContinuousLinearMap.adjoint_id]; rfl
  · rintro (rfl | rfl)
    · refine ⟨-ContinuousLinearMap.id ℝ ℝ, Or.inr rfl, ?_⟩
      rw [map_neg, ContinuousLinearMap.adjoint_id]; rfl
    · refine ⟨ContinuousLinearMap.id ℝ ℝ, Or.inl rfl, ?_⟩
      rw [ContinuousLinearMap.adjoint_id]; rfl

/-- Exact Clarke Jacobian adjoint image of `abs : ℝ → ℝ` at `0`: `[-|z|, |z|]`. -/
theorem clarkeJacobian_abs_zero_adjoint_apply (z : ℝ) :
    (fun A : ℝ →L[ℝ] ℝ ↦ ContinuousLinearMap.adjoint A z) ''
        VariationalAnalysis.clarkeJacobian (abs : ℝ → ℝ) 0 =
      Set.Icc (-|z|) |z| := by
  rw [VariationalAnalysis.clarkeJacobian_abs_zero, ← image_comp]
  have hadj : ∀ c : ℝ,
      ContinuousLinearMap.adjoint (c • ContinuousLinearMap.id ℝ ℝ) z = c * z := fun c ↦ by
    rw [map_smul, ContinuousLinearMap.adjoint_id]; rfl
  ext w
  simp only [Function.comp_apply, hadj, mem_image, mem_Icc]
  rcases eq_or_ne z 0 with rfl | hz
  · constructor
    · rintro ⟨c, -, rfl⟩; simp
    · intro ⟨h1, h2⟩
      simp only [abs_zero, neg_zero] at h1 h2
      exact ⟨0, ⟨by norm_num, by norm_num⟩, by linarith⟩
  · constructor
    · rintro ⟨c, ⟨hc1, hc2⟩, rfl⟩
      have hcw : |c * z| ≤ |z| := by
        rw [abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg z) (abs_le.mpr ⟨hc1, hc2⟩)
      exact abs_le.mp hcw
    · intro ⟨hw1, hw2⟩
      refine ⟨w / z, ?_, div_mul_cancel₀ w hz⟩
      rw [← abs_le, abs_div]
      exact (div_le_one (abs_pos.mpr hz)).mpr (abs_le.mpr ⟨hw1, hw2⟩)

/-- Exact limiting subdifferential of `x ↦ z * |x|` at `0` for `z ≥ 0`: `[-z, z]`. -/
theorem innerLimitingSubdiff_mul_abs_zero_of_nonneg {z : ℝ} (hz : 0 ≤ z) :
    VariationalAnalysis.innerLimitingSubdiff (fun x : ℝ ↦ ((z * |x| : ℝ) : EReal)) 0 =
      Set.Icc (-z) z := by
  refine Subset.antisymm ?_ ?_
  · rw [innerLimitingSubdiff_mul_abs_eq_inner z]
    have hsub := innerLimitingSubdiff_inner_subset_clarkeJacobian_adjoint
      locallyLipschitzAt_abs_zero z
    rwa [clarkeJacobian_abs_zero_adjoint_apply, abs_of_nonneg hz] at hsub
  · intro g hg
    refine VariationalAnalysis.innerFrechetSubdiff_subset_innerLimitingSubdiff _ 0 ?_
    rw [VariationalAnalysis.mem_innerFrechetSubdiff_iff_exists_pos]
    refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun ε hε ↦ ⟨1, zero_lt_one, fun y _ ↦ ?_⟩⟩
    simp only [abs_zero, mul_zero, EReal.toReal_coe, zero_add, sub_zero, EReal.coe_le_coe_iff,
      RCLike.inner_apply, conj_trivial, Real.norm_eq_abs]
    have hgy : y * g ≤ z * |y| := by
      have h1 : y * g ≤ |y| * |g| := le_trans (le_abs_self _) (by rw [abs_mul])
      have h2 : |g| ≤ z := abs_le.mpr hg
      calc y * g ≤ |y| * |g| := h1
        _ ≤ |y| * z := mul_le_mul_of_nonneg_left h2 (abs_nonneg y)
        _ = z * |y| := mul_comm |y| z
    linarith [mul_nonneg hε.le (abs_nonneg y)]

/-- Exact limiting subdifferential of `x ↦ z * |x|` at `0` for `z < 0`: `{-z, z}`. -/
theorem innerLimitingSubdiff_mul_abs_zero_of_neg {z : ℝ} (hz : z < 0) :
    VariationalAnalysis.innerLimitingSubdiff (fun x : ℝ ↦ ((z * |x| : ℝ) : EReal)) 0 =
      {-z, z} := by
  refine Subset.antisymm ?_ ?_
  · intro g hg
    rw [VariationalAnalysis.mem_innerLimitingSubdiff_iff_exists_seq] at hg
    rcases hg with ⟨-, -, u, d, hmem, -, -, hdLim⟩
    have hdPair : ∀ k : ℕ, d k ∈ ({-z, z} : Set ℝ) := fun k ↦ by
      have hk := VariationalAnalysis.mem_innerFrechetSubdiff_iff_exists_pos.mp (hmem k)
      rcases lt_trichotomy (u k) 0 with huNeg | huZero | huPos
      · left
        refine le_antisymm ?_ ?_
        · by_contra hNot
          push Not at hNot
          let ε : ℝ := (d k - (-z)) / 2
          have hε : 0 < ε := half_pos (sub_pos.mpr hNot)
          obtain ⟨δ', hδ', hB'⟩ := hk.2.2 ε hε
          let r : ℝ := min (-u k / 2) (δ' / 2)
          have hr : 0 < r := lt_min (half_pos (neg_pos.mpr huNeg)) (half_pos hδ')
          have hyNeg : u k + r < 0 := by linarith [min_le_left (-u k / 2) (δ' / 2)]
          have hBound := hB' (u k + r) (by
            rw [Real.norm_eq_abs, add_sub_cancel_left, abs_of_pos hr]
            exact (min_le_right _ _).trans_lt (half_lt_self hδ'))
          simp only [EReal.toReal_coe, EReal.coe_le_coe_iff, RCLike.inner_apply, conj_trivial,
            Real.norm_eq_abs] at hBound
          rw [abs_of_neg huNeg, abs_of_neg hyNeg, add_sub_cancel_left, abs_of_pos hr] at hBound
          have hLin : r * (d k - (-z) - ε) ≤ 0 := by nlinarith
          have hPos : 0 < r * (d k - (-z) - ε) := mul_pos hr (by dsimp only [ε]; linarith)
          linarith
        · by_contra hNot
          push Not at hNot
          let ε : ℝ := ((-z) - d k) / 2
          have hε : 0 < ε := half_pos (sub_pos.mpr hNot)
          obtain ⟨δ', hδ', hB'⟩ := hk.2.2 ε hε
          let r : ℝ := min (-u k / 2) (δ' / 2)
          have hr : 0 < r := lt_min (half_pos (neg_pos.mpr huNeg)) (half_pos hδ')
          have hyNeg : u k - r < 0 := by linarith [hr]
          have hBound := hB' (u k - r) (by
            rw [Real.norm_eq_abs, show (u k - r) - u k = -r by ring, abs_neg, abs_of_pos hr]
            exact (min_le_right _ _).trans_lt (half_lt_self hδ'))
          simp only [EReal.toReal_coe, EReal.coe_le_coe_iff, RCLike.inner_apply, conj_trivial,
            Real.norm_eq_abs] at hBound
          rw [abs_of_neg huNeg, abs_of_neg hyNeg, show (u k - r) - u k = -r by ring, abs_neg,
            abs_of_pos hr] at hBound
          have hLin : r * ((-z) - d k - ε) ≤ 0 := by nlinarith
          have hPos : 0 < r * ((-z) - d k - ε) := mul_pos hr (by dsimp only [ε]; linarith)
          linarith
      · exfalso
        obtain ⟨δ, hδ, hBall⟩ := hk.2.2 ((-z) / 2) (half_pos (neg_pos.mpr hz))
        let r : ℝ := δ / 2
        have hr : 0 < r := half_pos hδ
        have hPosB := hBall r (by
          rw [huZero, sub_zero, Real.norm_eq_abs, abs_of_pos hr]; exact half_lt_self hδ)
        have hNegB := hBall (-r) (by
          rw [huZero, sub_zero, Real.norm_eq_abs, abs_neg, abs_of_pos hr]; exact half_lt_self hδ)
        simp only [huZero, abs_zero, mul_zero, EReal.toReal_coe, zero_add, sub_zero,
          EReal.coe_le_coe_iff, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs] at hPosB hNegB
        rw [abs_neg] at hNegB
        rw [abs_of_pos hr] at hPosB hNegB
        nlinarith [mul_pos hr (neg_pos.mpr hz)]
      · right
        refine le_antisymm ?_ ?_
        · by_contra hNot
          push Not at hNot
          let ε : ℝ := (d k - z) / 2
          have hε : 0 < ε := half_pos (sub_pos.mpr hNot)
          obtain ⟨δ', hδ', hB'⟩ := hk.2.2 ε hε
          let r : ℝ := min (u k / 2) (δ' / 2)
          have hr : 0 < r := lt_min (half_pos huPos) (half_pos hδ')
          have hyPos : 0 < u k + r := by linarith
          have hBound := hB' (u k + r) (by
            rw [Real.norm_eq_abs, add_sub_cancel_left, abs_of_pos hr]
            exact (min_le_right _ _).trans_lt (half_lt_self hδ'))
          simp only [EReal.toReal_coe, EReal.coe_le_coe_iff, RCLike.inner_apply, conj_trivial,
            Real.norm_eq_abs] at hBound
          rw [abs_of_pos huPos, abs_of_pos hyPos, add_sub_cancel_left, abs_of_pos hr] at hBound
          have hLin : r * (d k - z - ε) ≤ 0 := by nlinarith
          have hPos : 0 < r * (d k - z - ε) := mul_pos hr (by dsimp only [ε]; linarith)
          linarith
        · by_contra hNot
          push Not at hNot
          let ε : ℝ := (z - d k) / 2
          have hε : 0 < ε := half_pos (sub_pos.mpr hNot)
          obtain ⟨δ', hδ', hB'⟩ := hk.2.2 ε hε
          let r : ℝ := min (u k / 2) (δ' / 2)
          have hr : 0 < r := lt_min (half_pos huPos) (half_pos hδ')
          have hyPos : 0 < u k - r := by linarith [min_le_left (u k / 2) (δ' / 2)]
          have hBound := hB' (u k - r) (by
            rw [Real.norm_eq_abs, show (u k - r) - u k = -r by ring, abs_neg, abs_of_pos hr]
            exact (min_le_right _ _).trans_lt (half_lt_self hδ'))
          simp only [EReal.toReal_coe, EReal.coe_le_coe_iff, RCLike.inner_apply, conj_trivial,
            Real.norm_eq_abs] at hBound
          rw [abs_of_pos huPos, abs_of_pos hyPos, show (u k - r) - u k = -r by ring, abs_neg,
            abs_of_pos hr] at hBound
          have hLin : r * (z - d k - ε) ≤ 0 := by nlinarith
          have hPos : 0 < r * (z - d k - ε) := mul_pos hr (by dsimp only [ε]; linarith)
          linarith
    have hClosed : IsClosed ({-z, z} : Set ℝ) := isClosed_singleton.union isClosed_singleton
    exact hClosed.mem_of_tendsto hdLim (Eventually.of_forall hdPair)
  · rw [innerLimitingSubdiff_mul_abs_eq_inner z, ← bouligandJacobian_abs_zero_adjoint_apply z]
    exact bouligandJacobian_adjoint_subset_innerLimitingSubdiff_inner locallyLipschitzAt_abs_zero z

/-- Scalarized inner-product form of `innerLimitingSubdiff_mul_abs_zero_of_nonneg`. -/
theorem innerLimitingSubdiff_inner_abs_zero_of_nonneg {z : ℝ} (hz : 0 ≤ z) :
    VariationalAnalysis.innerLimitingSubdiff (fun x : ℝ ↦ ((⟪z, |x|⟫_ℝ : ℝ) : EReal)) 0 =
      Set.Icc (-z) z := by
  rw [← innerLimitingSubdiff_mul_abs_eq_inner z]
  exact innerLimitingSubdiff_mul_abs_zero_of_nonneg hz

/-- Scalarized inner-product form of `innerLimitingSubdiff_mul_abs_zero_of_neg`. -/
theorem innerLimitingSubdiff_inner_abs_zero_of_neg {z : ℝ} (hz : z < 0) :
    VariationalAnalysis.innerLimitingSubdiff (fun x : ℝ ↦ ((⟪z, |x|⟫_ℝ : ℝ) : EReal)) 0 =
      {-z, z} := by
  rw [← innerLimitingSubdiff_mul_abs_eq_inner z]
  exact innerLimitingSubdiff_mul_abs_zero_of_neg hz

/-- Strictness of the first inclusion in Proposition 5.3 on `abs : ℝ → ℝ` at `0` with `z = 1`:
`∂_B(|·|)(0)^T 1 = {-1, 1} ⊂ [-1, 1] = ∂(1 · |·|)(0)`. -/
theorem bouligandJacobian_abs_zero_adjoint_ssubset_innerLimitingSubdiff :
    (fun A : ℝ →L[ℝ] ℝ ↦ ContinuousLinearMap.adjoint A (1 : ℝ)) ''
        VariationalAnalysis.bouligandJacobian (abs : ℝ → ℝ) 0 ⊂
      VariationalAnalysis.innerLimitingSubdiff
        (fun x : ℝ ↦ ((⟪(1 : ℝ), |x|⟫_ℝ : ℝ) : EReal)) 0 := by
  rw [bouligandJacobian_abs_zero_adjoint_apply 1,
    innerLimitingSubdiff_inner_abs_zero_of_nonneg zero_le_one, ssubset_iff_subset_ne]
  refine ⟨fun w hw ↦ ?_, fun hEq ↦ ?_⟩
  · rcases hw with rfl | rfl <;> norm_num
  · have h0 : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by norm_num
    rw [← hEq] at h0
    rcases h0 with h | h <;> norm_num at h

/-- Strictness of the second inclusion in Proposition 5.3 on `abs : ℝ → ℝ` at `0` with `z = -1`:
`∂((-1) · |·|)(0) = {1, -1} ⊂ [-1, 1] = ∂_C(|·|)(0)^T (-1)`. -/
theorem innerLimitingSubdiff_abs_zero_ssubset_clarkeJacobian_adjoint :
    VariationalAnalysis.innerLimitingSubdiff
        (fun x : ℝ ↦ ((⟪(-1 : ℝ), |x|⟫_ℝ : ℝ) : EReal)) 0 ⊂
      (fun A : ℝ →L[ℝ] ℝ ↦ ContinuousLinearMap.adjoint A (-1 : ℝ)) ''
        VariationalAnalysis.clarkeJacobian (abs : ℝ → ℝ) 0 := by
  rw [innerLimitingSubdiff_inner_abs_zero_of_neg (by norm_num),
    clarkeJacobian_abs_zero_adjoint_apply (-1), abs_neg, abs_one, ssubset_iff_subset_ne]
  refine ⟨fun w hw ↦ ?_, fun hEq ↦ ?_⟩
  · rcases hw with rfl | rfl <;> norm_num
  · have h0 : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by norm_num
    rw [← hEq] at h0
    rcases h0 with h | h <;> norm_num at h

end AbsStrictnessWitnesses

section JacobianNonsingularityAndWitness

/-- **Necessary condition from Proposition 5.3 and equation (5.3)**: if `H : H₁ → H₁` on a
finite-dimensional real inner product space is locally Lipschitz and metrically regular at `xBar`,
then every `A ∈ bouligandJacobian H xBar` is bijective. -/
theorem forall_bouligandJacobian_bijective_of_isMetricallyRegularAt
    {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [FiniteDimensional ℝ H₁]
    {H : H₁ → H₁} {xBar : H₁} (hLip : VariationalAnalysis.LocallyLipschitzAt H xBar)
    (hReg : VariationalAnalysis.IsMetricallyRegularAt H xBar) :
    ∀ A ∈ VariationalAnalysis.bouligandJacobian H xBar, Function.Bijective A := by
  intro A hA
  have hKer := (isMetricallyRegularAt_iff_ker_scalarized_subdiff_eq_zero hLip).mp hReg
  have hSurj : Function.Surjective A := by
    by_contra hNotSurj
    rw [Function.Surjective] at hNotSurj
    push Not at hNotSurj
    obtain ⟨v, hv⟩ := hNotSurj
    have hRange : v ∉ A.range := fun ⟨u, hu⟩ ↦ hv u hu
    have : CompleteSpace A.range := FiniteDimensional.completeSpace ℝ A.range
    obtain ⟨y, hy, z, hz, hvEq⟩ := Submodule.exists_add_mem_mem_orthogonal (K := A.range) v
    have hzNe : z ≠ 0 := fun hz0 ↦ by
      rw [hz0, add_zero] at hvEq
      exact hRange (hvEq ▸ hy)
    have hAdjZero : ContinuousLinearMap.adjoint A z = 0 := by
      rw [A.orthogonal_range] at hz
      exact hz
    have hSub : (0 : H₁) ∈ VariationalAnalysis.innerLimitingSubdiff
        (fun x ↦ ((⟪z, H x⟫_ℝ : ℝ) : EReal)) xBar := by
      rw [← hAdjZero]
      exact bouligandJacobian_adjoint_subset_innerLimitingSubdiff_inner hLip z ⟨A, hA, rfl⟩
    exact hzNe (hKer z hSub)
  exact ⟨A.toLinearMap.injective_iff_surjective.mpr hSurj, hSurj⟩

/-- Determinant form of the necessary condition in Proposition 5.3: if `H : H₁ → H₁` on a
finite-dimensional real inner product space is locally Lipschitz and metrically regular at `xBar`,
then `A.det ≠ 0` for every `A ∈ bouligandJacobian H xBar`. -/
theorem forall_bouligandJacobian_det_ne_zero_of_isMetricallyRegularAt
    {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [FiniteDimensional ℝ H₁]
    {H : H₁ → H₁} {xBar : H₁} (hLip : VariationalAnalysis.LocallyLipschitzAt H xBar)
    (hReg : VariationalAnalysis.IsMetricallyRegularAt H xBar) :
    ∀ A ∈ VariationalAnalysis.bouligandJacobian H xBar, A.det ≠ 0 := by
  intro A hA
  have hBij := forall_bouligandJacobian_bijective_of_isMetricallyRegularAt hLip hReg A hA
  rw [ContinuousLinearMap.det, ← isUnit_iff_ne_zero, ← LinearMap.isUnit_iff_isUnit_det,
    Module.End.isUnit_iff]
  exact hBij

/-- **Sufficient condition from Proposition 5.3 and equation (5.3)**: if `H : H₁ → H₁` on a
finite-dimensional real inner product space is locally Lipschitz at `xBar` and has maximal-rank
Clarke generalized Jacobian at `xBar`, then `IsMetricallyRegularAt H xBar`. -/
theorem isMetricallyRegularAt_of_hasMaximalRankClarkeJacobian_via_subdiff
    {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [FiniteDimensional ℝ H₁]
    {H : H₁ → H₁} {xBar : H₁} (hLip : VariationalAnalysis.LocallyLipschitzAt H xBar)
    (hmax : VariationalAnalysis.HasMaximalRankClarkeJacobian H xBar) :
    VariationalAnalysis.IsMetricallyRegularAt H xBar := by
  rw [isMetricallyRegularAt_iff_ker_scalarized_subdiff_eq_zero hLip]
  intro z hz
  obtain ⟨A, hA, hAdjEq⟩ := innerLimitingSubdiff_inner_subset_clarkeJacobian_adjoint hLip z hz
  have hSurj : Function.Surjective A :=
    (VariationalAnalysis.hasMaximalRankClarkeJacobian_iff.mp hmax A hA).2
  obtain ⟨x, hx⟩ := hSurj z
  have hNorm : ‖z‖ ^ 2 = 0 := by
    calc ‖z‖ ^ 2 = ⟪z, z⟫_ℝ := (real_inner_self_eq_norm_sq z).symm
      _ = ⟪z, A x⟫_ℝ := by rw [hx]
      _ = ⟪ContinuousLinearMap.adjoint A z, x⟫_ℝ :=
        (ContinuousLinearMap.adjoint_inner_left A x z).symm
      _ = ⟪(0 : H₁), x⟫_ℝ := by dsimp only at hAdjEq; rw [hAdjEq]
      _ = 0 := inner_zero_left x
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hNorm)

/-- **Concrete non-differentiable joint-satisfiability witness**: the piecewise-linear map
`H(x) = 2x + |x|` satisfies `H 0 = 0`, fails Fréchet differentiability at `0`, yet is semismooth
at `0` with nonsingular Clarke generalized Jacobian (`∀ A ∈ ∂_C H(0), A.det ≠ 0`), so both
Theorem 5.1 and Corollary 5.2 yield local solvability and superlinear convergence at `0`. -/
theorem bDiffNewton_twoMulAddAbs_local_superlinear_convergence :
    let H : ℝ → ℝ := fun x ↦ 2 * x + |x|
    H 0 = 0 ∧
      ¬ DifferentiableAt ℝ H 0 ∧
      IsSemismoothAt H 0 ∧
      (∀ A ∈ VariationalAnalysis.clarkeJacobian H 0, A.det ≠ 0) ∧
      ∃ ε > (0 : ℝ),
        (∀ x ∈ Metric.closedBall (0 : ℝ) ε, (bDiffNewtonDirSet H x).Nonempty) ∧
        ∀ x0 ∈ Metric.closedBall (0 : ℝ) ε,
          (∃ xSeq : ℕ → ℝ, xSeq 0 = x0 ∧ IsBDiffNewtonSeq H xSeq) ∧
          ∀ xSeq : ℕ → ℝ, xSeq 0 = x0 → IsBDiffNewtonSeq H xSeq →
            (∀ k : ℕ, xSeq k ∈ Metric.closedBall (0 : ℝ) ε) ∧
            (∀ k : ℕ, ‖xSeq (k + 1) - 0‖ ≤ (1 / 2 : ℝ) * ‖xSeq k - 0‖) ∧
            Tendsto xSeq atTop (𝓝 0) ∧
            (fun k ↦ xSeq (k + 1) - 0) =o[atTop] (fun k ↦ xSeq k - 0) := by
  intro H
  have h0 : H 0 = 0 := by simp [H]
  have hNotDiff : ¬ DifferentiableAt ℝ H 0 := by
    intro hDiff
    have hAbsDiff : DifferentiableAt ℝ (abs : ℝ → ℝ) 0 := by
      have hSub : DifferentiableAt ℝ (fun x : ℝ ↦ H x - 2 * x) 0 :=
        hDiff.sub ((differentiableAt_const (2 : ℝ)).mul differentiableAt_id)
      simpa [H] using hSub
    exact not_differentiableAt_abs_zero hAbsDiff
  have hLip0 : VariationalAnalysis.LocallyLipschitzAt H 0 := by
    have hLipWith : LipschitzWith 3 H := LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [Real.dist_eq, Real.dist_eq]
      calc |H x - H y| = |2 * (x - y) + (|x| - |y|)| := by dsimp [H]; ring_nf
        _ ≤ |2 * (x - y)| + |(|x| - |y|)| := abs_add_le _ _
        _ ≤ 2 * |x - y| + |x - y| :=
          add_le_add (by rw [abs_mul, abs_of_pos (by norm_num)])
            (abs_abs_sub_abs_le_abs_sub x y)
        _ = ((3 : ℝ≥0) : ℝ) * |x - y| := by norm_num; ring
    exact hLipWith.locallyLipschitzAt 0
  have hEvNeg : ∀ {x : ℝ}, x < 0 → H =ᶠ[𝓝 x] (id : ℝ → ℝ) := fun hx ↦
    Filter.mem_of_superset (Iio_mem_nhds hx) fun y (hy : y < 0) ↦ by
      change 2 * y + |y| = y
      rw [abs_of_neg hy]; ring
  have hEvPos : ∀ {x : ℝ}, 0 < x → H =ᶠ[𝓝 x] (fun y : ℝ ↦ (3 : ℝ) • y) := fun hx ↦
    Filter.mem_of_superset (Ioi_mem_nhds hx) fun y (hy : 0 < y) ↦ by
      change 2 * y + |y| = (3 : ℝ) • y
      rw [abs_of_pos hy, smul_eq_mul]; ring
  have hDirAll : ∀ x : ℝ, ∃ D : ℝ → ℝ, Optimization.HasRightDirDerivAt H D x := fun x ↦ by
    rcases lt_trichotomy x 0 with hxNeg | rfl | hxPos
    · refine ⟨(ContinuousLinearMap.id ℝ ℝ : ℝ → ℝ), ?_⟩
      exact ((hasFDerivAt_id x).congr_of_eventuallyEq (hEvNeg hxNeg)).hasRightDirDerivAt
    · refine ⟨H, fun z ↦ tendsto_const_nhds.congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      change H z = t⁻¹ • (H (0 + t • z) - H 0)
      dsimp only [H]
      simp only [zero_add, smul_eq_mul, abs_zero, mul_zero, add_zero, sub_zero, abs_mul,
        abs_of_pos ht]
      field_simp [ht.ne']
    · refine ⟨((3 : ℝ) • ContinuousLinearMap.id ℝ ℝ : ℝ → ℝ), ?_⟩
      have hFD : HasFDerivAt (fun y : ℝ ↦ (3 : ℝ) • y) ((3 : ℝ) • ContinuousLinearMap.id ℝ ℝ) x :=
        (hasFDerivAt_id x).const_smul (3 : ℝ)
      exact (hFD.congr_of_eventuallyEq (hEvPos hxPos)).hasRightDirDerivAt
  have hApprox : HasClarkeNewtonApproxAt H 0 := by
    rw [hasClarkeNewtonApproxAt_iff]
    intro ε hε
    refine Eventually.of_forall fun x A hA ↦ ?_
    rcases lt_trichotomy x 0 with hxNeg | rfl | hxPos
    · rw [VariationalAnalysis.clarkeJacobian_congr (hEvNeg hxNeg),
        (hasStrictFDerivAt_id x).clarkeJacobian_eq_singleton, mem_singleton_iff] at hA
      subst hA
      have hZero : H x - H 0 - ContinuousLinearMap.id ℝ ℝ (x - 0) = 0 := by
        dsimp [H]; rw [abs_of_neg hxNeg]; simp; ring
      rw [hZero, norm_zero]
      exact mul_nonneg hε.le (norm_nonneg _)
    · simp [h0]
    · have hSFD : HasStrictFDerivAt (fun y : ℝ ↦ (3 : ℝ) • y)
          ((3 : ℝ) • ContinuousLinearMap.id ℝ ℝ) x :=
        (hasStrictFDerivAt_id x).const_smul (3 : ℝ)
      rw [VariationalAnalysis.clarkeJacobian_congr (hEvPos hxPos),
        hSFD.clarkeJacobian_eq_singleton, mem_singleton_iff] at hA
      subst hA
      have hZero : H x - H 0 - ((3 : ℝ) • ContinuousLinearMap.id ℝ ℝ) (x - 0) = 0 := by
        dsimp [H]; rw [abs_of_pos hxPos]; simp [smul_eq_mul]; ring
      rw [hZero, norm_zero]
      exact mul_nonneg hε.le (norm_nonneg _)
  have hSemi : IsSemismoothAt H 0 :=
    isSemismoothAt_iff_hasClarkeNewtonApproxAt.mpr ⟨hLip0, Eventually.of_forall hDirAll, hApprox⟩
  have hMax : VariationalAnalysis.HasMaximalRankClarkeJacobian H 0 := by
    have hSFD2 : HasStrictFDerivAt (fun z : ℝ ↦ (2 : ℝ) • z)
        ((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) 0 :=
      (hasStrictFDerivAt_id 0).const_smul (2 : ℝ)
    have hEqFun : H = fun z : ℝ ↦ abs z + (2 : ℝ) • z :=
      funext fun z ↦ by simp [H, smul_eq_mul, add_comm]
    have hCJ : VariationalAnalysis.clarkeJacobian H 0 =
        (fun M : ℝ →L[ℝ] ℝ ↦ M + (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) ''
          VariationalAnalysis.clarkeJacobian (abs : ℝ → ℝ) 0 := by
      rw [hEqFun]
      exact hSFD2.clarkeJacobian_add_right locallyLipschitzAt_abs_zero
    rw [VariationalAnalysis.hasMaximalRankClarkeJacobian_iff]
    intro A hA
    rw [hCJ, VariationalAnalysis.clarkeJacobian_abs_zero] at hA
    rcases hA with ⟨M, ⟨c, hc, rfl⟩, rfl⟩
    have hc2 : c + 2 ≠ 0 := by linarith [hc.1]
    refine ⟨fun x y hxy ↦ ?_, fun y ↦ ⟨y / (c + 2), ?_⟩⟩
    · have h1 : (c + 2) * x = (c + 2) * y := by
        simpa [add_apply, smul_apply, smul_eq_mul, add_mul] using hxy
      exact mul_left_cancel₀ hc2 h1
    · simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
      field_simp [hc2]
  have hDet : ∀ A ∈ VariationalAnalysis.clarkeJacobian H 0, A.det ≠ 0 :=
    VariationalAnalysis.hasMaximalRankClarkeJacobian_iff_forall_det_ne_zero.mp hMax
  exact ⟨h0, hNotDiff, hSemi, hDet,
    bDiffNewton_local_superlinear_convergence_of_forall_clarkeJacobian_det_ne_zero h0 hSemi hDet⟩

end JacobianNonsingularityAndWitness

end Papers.arxiv_1009_0410
