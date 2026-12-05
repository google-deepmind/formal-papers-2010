module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yong Feng, Wenyuan Wu, Jingzhong Zhang,
   "Exact Bivariate Polynomial Factorization in Q by Approximation of Roots", arXiv:1008.3596,
   https://arxiv.org/abs/1008.3596v1. Original paper copyright (c) 2010 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.Variety.Constructible
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Topology.KrullDimension

import PaperLib.AlgebraicGeometry.Variety.ComplexAnalyticClosure
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.KrullDimension.Regular
import Mathlib.RingTheory.Spectrum.Prime.Jacobson
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.NoetherianSpace
import TauCeti.Analysis.MvPolynomial.Jacobian
import TauCeti.RingTheory.KrullDimension.FiniteType
import TauCeti.RingTheory.KrullDimension.Quotient

/-!
# Coefficient-Parameter Homotopy Theorem

This module formalizes and proves Theorem 1 (the Sommese–Wampler Coefficient-Parameter Homotopy
Theorem) from Yong Feng, Wenyuan Wu, and Jingzhong Zhang,
*"Exact Bivariate Polynomial Factorization in Q by Approximation of Roots"*, `arXiv:1008.3596v1`,
unconditionally under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1008_3596.evalPolySys`: evaluation of a parametrized complex polynomial system
  `F(z; q)` at variables `z : Fin n → ℂ` and parameters `q : Fin m → ℂ`.
- `Papers.arxiv_1008_3596.specPolySys`: specialization of `F(z; q)` at fixed parameters `q` to
  an `n`-variable polynomial system in `MvPolynomial (Fin n) ℂ`.
- `Papers.arxiv_1008_3596.jacobianZ`: the `z`-Jacobian matrix `∂F/∂z(z; q)`.
- `Papers.arxiv_1008_3596.nonsingularSolutions`, `Papers.arxiv_1008_3596.nonsingularSolCount`:
  the set and cardinality `𝒩(q)` of nonsingular solutions of `F(z; q) = 0` (Eq. (5)).
- `Papers.arxiv_1008_3596.thm_coeff_para`: Theorem 1, establishing
  the generic nonsingular root count `N`, Zariski-open generic locus `U`, proper Zariski-closed
  exceptional affine variety `Y` of Krull dimension at most `m - 1` contained in an
  `(m - 1)`-dimensional affine variety when `1 ≤ m`, continuous nonsingular homotopy solution
  paths on `[0, 1)`, and `t → 1⁻` limit coverage of all nonsingular roots of `F(z; φ(1))`.
- `Papers.arxiv_1008_3596.quadraticParam_witness`: non-degenerate concrete witness on
  `F(z; q) = z^2 - q` with `N = 2` and `Y = {0}`.

## Formalization notes

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_1008_3596

open MvPolynomial AlgebraicGeometry Filter
open scoped Topology ContDiff

/-! ### Core Definitions -/

/-- Evaluation of a parametrized polynomial system `F(z; q)` at variables `z : Fin n → ℂ` and
parameters `q : Fin m → ℂ`. -/
def evalPolySys {n m : ℕ} (F : Fin n → MvPolynomial (Fin n ⊕ Fin m) ℂ)
    (z : Fin n → ℂ) (q : Fin m → ℂ) : Fin n → ℂ :=
  fun i ↦ MvPolynomial.eval (Sum.elim z q) (F i)
/-- Definitional formula for `evalPolySys`. -/
theorem evalPolySys_def {n m : ℕ} (F : Fin n → MvPolynomial (Fin n ⊕ Fin m) ℂ)
    (z : Fin n → ℂ) (q : Fin m → ℂ) :
    evalPolySys F z q = fun i ↦ MvPolynomial.eval (Sum.elim z q) (F i) := by
  funext i; unfold evalPolySys; rfl
/-- Coordinatewise evaluation of `evalPolySys`. -/
@[simp] theorem evalPolySys_apply {n m : ℕ} (F : Fin n → MvPolynomial (Fin n ⊕ Fin m) ℂ)
    (z : Fin n → ℂ) (q : Fin m → ℂ) (i : Fin n) :
    evalPolySys F z q i = MvPolynomial.eval (Sum.elim z q) (F i) := by rw [evalPolySys_def]
/-- Specialization of a parametrized polynomial system `F(z; q)` at a fixed parameter vector
`q : Fin m → ℂ` to a polynomial system in `n` variables. -/
noncomputable def specPolySys {n m : ℕ} (F : Fin n → MvPolynomial (Fin n ⊕ Fin m) ℂ)
    (q : Fin m → ℂ) : Fin n → MvPolynomial (Fin n) ℂ :=
  fun i ↦ MvPolynomial.aeval (Sum.elim MvPolynomial.X (fun j ↦ MvPolynomial.C (q j))) (F i)
/-- Definitional formula for `specPolySys`. -/
theorem specPolySys_def {n m : ℕ} (F : Fin n → MvPolynomial (Fin n ⊕ Fin m) ℂ)
    (q : Fin m → ℂ) :
    specPolySys F q =
      fun i ↦ MvPolynomial.aeval (Sum.elim MvPolynomial.X (fun j ↦ MvPolynomial.C (q j))) (F i) :=
  by funext i; unfold specPolySys; rfl
/-- Coordinatewise evaluation of `specPolySys`. -/
@[simp] theorem specPolySys_apply {n m : ℕ} (F : Fin n → MvPolynomial (Fin n ⊕ Fin m) ℂ)
    (q : Fin m → ℂ) (i : Fin n) :
    specPolySys F q i =
      MvPolynomial.aeval (Sum.elim MvPolynomial.X (fun j ↦ MvPolynomial.C (q j))) (F i) := by
  rw [specPolySys_def]
/-- The `z`-Jacobian matrix `∂F/∂z(z; q)` of a parametrized polynomial system `F(z; q)`. -/
noncomputable def jacobianZ {n m : ℕ} (F : Fin n → MvPolynomial (Fin n ⊕ Fin m) ℂ)
    (z : Fin n → ℂ) (q : Fin m → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j ↦ MvPolynomial.eval (Sum.elim z q) (MvPolynomial.pderiv (Sum.inl j) (F i))
/-- Definitional formula for `jacobianZ`. -/
theorem jacobianZ_def {n m : ℕ} (F : Fin n → MvPolynomial (Fin n ⊕ Fin m) ℂ)
    (z : Fin n → ℂ) (q : Fin m → ℂ) :
    jacobianZ F z q =
      fun i j ↦ MvPolynomial.eval (Sum.elim z q) (MvPolynomial.pderiv (Sum.inl j) (F i)) := by
  ext i j; unfold jacobianZ; rfl
/-- Entrywise evaluation of `jacobianZ`. -/
@[simp] theorem jacobianZ_apply {n m : ℕ} (F : Fin n → MvPolynomial (Fin n ⊕ Fin m) ℂ)
    (z : Fin n → ℂ) (q : Fin m → ℂ) (i j : Fin n) :
    jacobianZ F z q i j =
      MvPolynomial.eval (Sum.elim z q) (MvPolynomial.pderiv (Sum.inl j) (F i)) := by
  rw [jacobianZ_def]
/-- The set of nonsingular solutions `z ∈ ℂ^n` of `F(z; q) = 0`. -/
def nonsingularSolutions {n m : ℕ} (F : Fin n → MvPolynomial (Fin n ⊕ Fin m) ℂ)
    (q : Fin m → ℂ) : Set (Fin n → ℂ) :=
  {z : Fin n → ℂ | evalPolySys F z q = 0 ∧ (jacobianZ F z q).det ≠ 0}
/-- Definitional formula for `nonsingularSolutions`. -/
theorem nonsingularSolutions_def {n m : ℕ} (F : Fin n → MvPolynomial (Fin n ⊕ Fin m) ℂ)
    (q : Fin m → ℂ) :
    nonsingularSolutions F q =
      {z : Fin n → ℂ | evalPolySys F z q = 0 ∧ (jacobianZ F z q).det ≠ 0} := by
  rw [nonsingularSolutions]
/-- Membership characterization for `nonsingularSolutions`. -/
@[simp] theorem mem_nonsingularSolutions_iff {n m : ℕ}
    (F : Fin n → MvPolynomial (Fin n ⊕ Fin m) ℂ) (q : Fin m → ℂ) (z : Fin n → ℂ) :
    z ∈ nonsingularSolutions F q ↔ evalPolySys F z q = 0 ∧ (jacobianZ F z q).det ≠ 0 := by
  rw [nonsingularSolutions]; rfl
/-- The number `𝒩(q)` of nonsingular solutions of `F(z; q) = 0`. -/
noncomputable def nonsingularSolCount {n m : ℕ} (F : Fin n → MvPolynomial (Fin n ⊕ Fin m) ℂ)
    (q : Fin m → ℂ) : ℕ :=
  (nonsingularSolutions F q).ncard
/-- Definitional formula for `nonsingularSolCount`. -/
@[simp] theorem nonsingularSolCount_def {n m : ℕ}
    (F : Fin n → MvPolynomial (Fin n ⊕ Fin m) ℂ) (q : Fin m → ℂ) :
    nonsingularSolCount F q = (nonsingularSolutions F q).ncard := by rw [nonsingularSolCount]

/-! ### Step 1: Algebraic Bridges and Implicit Function Theorem -/

private lemma eval_specPoly_eq {n m : ℕ} (p : MvPolynomial (Fin n ⊕ Fin m) ℂ)
    (z : Fin n → ℂ) (q : Fin m → ℂ) :
    MvPolynomial.eval z
        (MvPolynomial.aeval (Sum.elim MvPolynomial.X (fun j ↦ MvPolynomial.C (q j))) p) =
      MvPolynomial.eval (Sum.elim z q) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p r hp hr => rw [map_add, map_add, map_add, hp, hr]
  | mul_X p v hp => rw [map_mul, map_mul, map_mul, hp]; cases v <;> simp

private lemma pderiv_specPoly_eq {n m : ℕ} (p : MvPolynomial (Fin n ⊕ Fin m) ℂ)
    (q : Fin m → ℂ) (j : Fin n) :
    MvPolynomial.pderiv j
        (MvPolynomial.aeval (Sum.elim MvPolynomial.X (fun k ↦ MvPolynomial.C (q k))) p) =
      MvPolynomial.aeval (Sum.elim MvPolynomial.X (fun k ↦ MvPolynomial.C (q k)))
        (MvPolynomial.pderiv (Sum.inl j) p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p r hp hr => rw [map_add, map_add, map_add, map_add, hp, hr]
  | mul_X p v hp =>
    cases v with
    | inl k =>
      simp only [map_mul, MvPolynomial.aeval_X, Sum.elim_inl, Derivation.leibniz,
        MvPolynomial.pderiv_X, hp, Pi.single_apply, smul_eq_mul]
      by_cases hkj : k = j
      · subst hkj; simp
      · simp [hkj, show (Sum.inl k : Fin n ⊕ Fin m) ≠ Sum.inl j from fun h ↦ hkj (Sum.inl.inj h)]
    | inr k =>
      simp only [map_mul, MvPolynomial.aeval_X, Sum.elim_inr, Derivation.leibniz,
        MvPolynomial.pderiv_C, MvPolynomial.pderiv_X, Pi.single_apply,
        ite_eq_right_iff.2 (fun h ↦ absurd h Sum.inr_ne_inl), smul_eq_mul, mul_zero, zero_add, hp]

private lemma contDiff_mvPolynomial_eval {σ : Type*} [Fintype σ] (p : MvPolynomial σ ℂ) :
    ContDiff ℂ (1 : ℕ∞ω) (fun y : σ → ℂ ↦ MvPolynomial.eval y p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using contDiff_const
  | add p r hp hr => simpa using hp.add hr
  | mul_X p v hp => simpa using hp.mul (contDiff_apply ℂ (fun _ : σ ↦ ℂ) v)

private noncomputable def prodToSumCLM (n m : ℕ) :
    ((Fin m → ℂ) × (Fin n → ℂ)) →L[ℂ] (Fin n ⊕ Fin m → ℂ) :=
  ContinuousLinearMap.pi (Sum.elim
    (fun j ↦ (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.snd ℂ _ _))
    (fun j ↦ (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.fst ℂ _ _)))

private lemma prodToSumCLM_apply {n m : ℕ} (p : (Fin m → ℂ) × (Fin n → ℂ)) :
    prodToSumCLM n m p = Sum.elim p.2 p.1 := by ext v; cases v <;> rfl

private lemma continuous_det_jacobianZ {n m : ℕ} (F : Fin n → MvPolynomial (Fin n ⊕ Fin m) ℂ) :
    Continuous (fun p : (Fin m → ℂ) × (Fin n → ℂ) ↦ (jacobianZ F p.2 p.1).det) :=
  Continuous.matrix_det (continuous_pi fun i ↦ continuous_pi fun j ↦ by
    simpa only [Function.comp_def, prodToSumCLM_apply, jacobianZ_apply] using
      (contDiff_mvPolynomial_eval (MvPolynomial.pderiv (Sum.inl j) (F i))).continuous.comp
        (prodToSumCLM n m).continuous)

private lemma fderiv_evalPolySys_inr {n m : ℕ} (F : Fin n → MvPolynomial (Fin n ⊕ Fin m) ℂ)
    (q₀ : Fin m → ℂ) (z₀ : Fin n → ℂ) (v : Fin n → ℂ) :
    (fderiv ℂ (fun p : (Fin m → ℂ) × (Fin n → ℂ) ↦ evalPolySys F p.2 p.1) (q₀, z₀) ∘L
      ContinuousLinearMap.inr ℂ (Fin m → ℂ) (Fin n → ℂ)) v = (jacobianZ F z₀ q₀).mulVec v := by
  let L := prodToSumCLM n m
  have hG_eq : (fun p : (Fin m → ℂ) × (Fin n → ℂ) ↦ evalPolySys F p.2 p.1) =
      (fun y i ↦ MvPolynomial.eval y (F i)) ∘ L := by ext p i; simp [L, prodToSumCLM_apply]
  have hDF_eval : HasFDerivAt (fun y i ↦ MvPolynomial.eval y (F i))
      (ContinuousLinearMap.pi fun i ↦ ∑ s : Fin n ⊕ Fin m,
        MvPolynomial.eval (Sum.elim z₀ q₀) (MvPolynomial.pderiv s (F i)) •
          (ContinuousLinearMap.proj s : (Fin n ⊕ Fin m → ℂ) →L[ℂ] ℂ)) (L (q₀, z₀)) := by
    rw [prodToSumCLM_apply]; exact TauCeti.hasFDerivAt_eval_family F (Sum.elim z₀ q₀)
  have hfderiv : fderiv ℂ (fun p : (Fin m → ℂ) × (Fin n → ℂ) ↦ evalPolySys F p.2 p.1) (q₀, z₀) =
      (ContinuousLinearMap.pi fun i ↦ ∑ s : Fin n ⊕ Fin m,
        MvPolynomial.eval (Sum.elim z₀ q₀) (MvPolynomial.pderiv s (F i)) •
          (ContinuousLinearMap.proj s : (Fin n ⊕ Fin m → ℂ) →L[ℂ] ℂ)).comp L :=
    (hG_eq ▸ hDF_eval.comp (q₀, z₀) L.hasFDerivAt).fderiv
  rw [hfderiv]; ext i
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, L, prodToSumCLM_apply,
    ContinuousLinearMap.pi_apply, Fintype.sum_sum_type, add_apply, FunLike.coe_sum,
    Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero,
    Matrix.mulVec, dotProduct, jacobianZ_apply]
private lemma exists_local_implicit_sheet_aux {n m : ℕ}
    {G : (Fin m → ℂ) × (Fin n → ℂ) → (Fin n → ℂ)} {q₀ : Fin m → ℂ} {z₀ : Fin n → ℂ}
    (hG0 : G (q₀, z₀) = 0) (hG_cd : ContDiffAt ℂ (1 : ℕ∞ω) G (q₀, z₀))
    (hif₂ :
      (fderiv ℂ G (q₀, z₀) ∘L ContinuousLinearMap.inr ℂ (Fin m → ℂ) (Fin n → ℂ)).IsInvertible) :
    ∃ s : (Fin m → ℂ) → (Fin n → ℂ),
      s q₀ = z₀ ∧ ContinuousAt s q₀ ∧ (∀ᶠ q in 𝓝 q₀, ContinuousAt s q) ∧
      (∀ᶠ q in 𝓝 q₀, G (q, s q) = 0) ∧ (∀ᶠ p in 𝓝 (q₀, z₀), G p = 0 ↔ s p.1 = p.2) := by
  have h1ne : (1 : ℕ∞ω) ≠ 0 := one_ne_zero
  refine ⟨hG_cd.implicitFunction h1ne hif₂, hG_cd.implicitFunction_apply_self h1ne hif₂,
    (hG_cd.contDiffAt_implicitFunction h1ne hif₂).continuousAt, ?_, ?_, ?_⟩
  · obtain ⟨U, hU_nhds, hU_cd⟩ :=
      (hG_cd.contDiffAt_implicitFunction h1ne hif₂).contDiffOn (m := 1) le_rfl (by simp)
    obtain ⟨V, hV_sub, hV_open, hq₀_V⟩ := mem_nhds_iff.1 hU_nhds
    exact Filter.eventually_of_mem (hV_open.mem_nhds hq₀_V) fun q hq ↦
      (hU_cd.continuousOn.mono hV_sub).continuousAt (hV_open.mem_nhds hq)
  · have h := (hG_cd.hasStrictFDerivAt_fderiv h1ne)
      |>.eventually_apply_implicitFunctionOfProdDomain hif₂
    rw [← ContDiffAt.implicitFunction_def hG_cd h1ne hif₂] at h
    filter_upwards [h] with q hq; exact hq.trans hG0
  · have h := (hG_cd.hasStrictFDerivAt_fderiv h1ne)
      |>.eventually_apply_eq_iff_implicitFunctionOfProdDomain hif₂
    rw [← ContDiffAt.implicitFunction_def hG_cd h1ne hif₂] at h
    filter_upwards [h] with p hp; rw [hG0] at hp; exact hp
private lemma contDiffAt_evalPolySys {n m : ℕ} (F : Fin n → MvPolynomial (Fin n ⊕ Fin m) ℂ)
    (q₀ : Fin m → ℂ) (z₀ : Fin n → ℂ) :
    ContDiffAt ℂ (1 : ℕ∞ω)
      (fun p : (Fin m → ℂ) × (Fin n → ℂ) ↦ evalPolySys F p.2 p.1) (q₀, z₀) := by
  have hG_eq : (fun p : (Fin m → ℂ) × (Fin n → ℂ) ↦ evalPolySys F p.2 p.1) =
      (fun y i ↦ MvPolynomial.eval y (F i)) ∘ prodToSumCLM n m := by
    ext p i; simp [prodToSumCLM_apply]
  rw [hG_eq]
  exact ((contDiff_pi.2 fun i ↦ contDiff_mvPolynomial_eval (F i)).comp
    (prodToSumCLM n m).contDiff).contDiffAt
private lemma isInvertible_fderiv_evalPolySys_inr {n m : ℕ}
    (F : Fin n → MvPolynomial (Fin n ⊕ Fin m) ℂ) {q₀ : Fin m → ℂ} {z₀ : Fin n → ℂ}
    (hdet : (jacobianZ F z₀ q₀).det ≠ 0) :
    (fderiv ℂ (fun p : (Fin m → ℂ) × (Fin n → ℂ) ↦ evalPolySys F p.2 p.1) (q₀, z₀) ∘L
      ContinuousLinearMap.inr ℂ (Fin m → ℂ) (Fin n → ℂ)).IsInvertible := by
  have hunit : IsUnit (jacobianZ F z₀ q₀).det := isUnit_iff_ne_zero.2 hdet
  let D₂ := fderiv ℂ (fun p : (Fin m → ℂ) × (Fin n → ℂ) ↦ evalPolySys F p.2 p.1) (q₀, z₀) ∘L
    ContinuousLinearMap.inr ℂ (Fin m → ℂ) (Fin n → ℂ)
  let invD₂ : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ) := ContinuousLinearMap.pi fun i ↦ ∑ j : Fin n,
    (jacobianZ F z₀ q₀)⁻¹ i j • (ContinuousLinearMap.proj j : (Fin n → ℂ) →L[ℂ] ℂ)
  have hinv (v : Fin n → ℂ) : invD₂ v = (jacobianZ F z₀ q₀)⁻¹.mulVec v := by
    ext i; simp only [invD₂, ContinuousLinearMap.pi_apply, FunLike.coe_sum, Finset.sum_apply,
      FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
      Matrix.mulVec, dotProduct]
  refine ⟨ContinuousLinearEquiv.equivOfInverse D₂ invD₂
    (fun v ↦ by rw [hinv, fderiv_evalPolySys_inr, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec])
    (fun v ↦ by rw [fderiv_evalPolySys_inr, hinv, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]), rfl⟩
private lemma continuousAt_comp_prod {α β γ : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [TopologicalSpace γ] {g : α × β → γ} {s : α → β} {a : α}
    (hg : Continuous g) (hs : ContinuousAt s a) : ContinuousAt (fun x ↦ g (x, s x)) a :=
  hg.continuousAt.comp (continuousAt_id.prodMk hs)
private lemma exists_local_implicit_sheet {n m : ℕ}
    (F : Fin n → MvPolynomial (Fin n ⊕ Fin m) ℂ) {q₀ : Fin m → ℂ} {z₀ : Fin n → ℂ}
    (hz₀ : z₀ ∈ nonsingularSolutions F q₀) :
    ∃ (s : (Fin m → ℂ) → (Fin n → ℂ)) (Uq : Set (Fin m → ℂ)) (Uz : Set (Fin n → ℂ)),
      IsOpen Uq ∧ q₀ ∈ Uq ∧ IsOpen Uz ∧ z₀ ∈ Uz ∧ s q₀ = z₀ ∧ ContinuousOn s Uq ∧
      (∀ q ∈ Uq, s q ∈ Uz) ∧ (∀ q ∈ Uq, s q ∈ nonsingularSolutions F q) ∧
      (∀ q ∈ Uq, ∀ z ∈ Uz, evalPolySys F z q = 0 ↔ z = s q) := by
  obtain ⟨s, hs_self, hs_cont0, hs_ev_cont, hs_ev_eq, hs_ev_iff⟩ :=
    exists_local_implicit_sheet_aux hz₀.1 (contDiffAt_evalPolySys F q₀ z₀)
      (isInvertible_fderiv_evalPolySys_inr F hz₀.2)
  rw [nhds_prod_eq, Filter.eventually_prod_iff] at hs_ev_iff
  obtain ⟨P₁, hP₁, P₂, hP₂, hP₁₂⟩ := hs_ev_iff
  obtain ⟨Uz, hUz_sub, hUz_open, hz₀_Uz⟩ := mem_nhds_iff.1 hP₂
  have hs_ev_det : ∀ᶠ q in 𝓝 q₀, (jacobianZ F (s q) q).det ≠ 0 :=
    (continuousAt_comp_prod (g := fun p : (Fin m → ℂ) × (Fin n → ℂ) ↦ (jacobianZ F p.2 p.1).det)
      (continuous_det_jacobianZ F) hs_cont0).eventually_ne (by rw [hs_self]; exact hz₀.2)
  have hs_ev_Uz : ∀ᶠ q in 𝓝 q₀, s q ∈ Uz :=
    hs_cont0.eventually (hUz_open.mem_nhds (hs_self.symm ▸ hz₀_Uz))
  obtain ⟨Uq, hUq_sub, hUq_open, hq₀_Uq⟩ := mem_nhds_iff.1
    (Filter.inter_mem hP₁ (Filter.inter_mem hs_ev_cont
      (Filter.inter_mem hs_ev_eq (Filter.inter_mem hs_ev_det hs_ev_Uz))))
  exact ⟨s, Uq, Uz, hUq_open, hq₀_Uq, hUz_open, hz₀_Uz, hs_self,
    fun q hq ↦ (hUq_sub hq).2.1.continuousWithinAt, fun q hq ↦ (hUq_sub hq).2.2.2.2,
    fun q hq ↦ ⟨(hUq_sub hq).2.2.1, (hUq_sub hq).2.2.2.1⟩,
    fun q hq z hz ↦ (hP₁₂ (hUq_sub hq).1 (hUz_sub hz)).trans eq_comm⟩

private lemma exists_disjoint_implicit_sheets {n m k : ℕ}
    (F : Fin n → MvPolynomial (Fin n ⊕ Fin m) ℂ) {q₀ : Fin m → ℂ} {f : Fin k → (Fin n → ℂ)}
    (hf_inj : Function.Injective f) (hf_mem : ∀ a, f a ∈ nonsingularSolutions F q₀) :
    ∃ (Bq : Set (Fin m → ℂ)) (s : Fin k → (Fin m → ℂ) → (Fin n → ℂ)),
      IsOpen Bq ∧ q₀ ∈ Bq ∧ (∀ a, ContinuousOn (s a) Bq) ∧
      (∀ q ∈ Bq, Function.Injective (fun a ↦ s a q)) ∧
      (∀ q ∈ Bq, ∀ a, s a q ∈ nonsingularSolutions F q) := by
  classical
  choose s Uq _ hUq_open hq₀_Uq _ _ hs_self hs_cont _ hs_ns _ using
    fun a : Fin k ↦ exists_local_implicit_sheet F (hf_mem a)
  let Uall : Set (Fin m → ℂ) := ⋂ a : Fin k, Uq a
  have hUall_open : IsOpen Uall := isOpen_iInter_of_finite hUq_open
  have hUall_sub (a : Fin k) : Uall ⊆ Uq a := fun q hq ↦ Set.mem_iInter.1 hq a
  let Bq : Set (Fin m → ℂ) := Uall ∩ ⋂ (a : Fin k) (b : Fin k) (_ : a ≠ b),
    Uall ∩ (fun q ↦ s a q - s b q) ⁻¹' ({0} : Set (Fin n → ℂ))ᶜ
  have hBq_open : IsOpen Bq := hUall_open.inter (isOpen_iInter_of_finite fun a ↦
    isOpen_iInter_of_finite fun b ↦ isOpen_iInter_of_finite fun _ ↦
      (((hs_cont a).mono (hUall_sub a)).sub ((hs_cont b).mono (hUall_sub b))).isOpen_inter_preimage
        hUall_open isClosed_singleton.isOpen_compl)
  have hq₀_Uall : q₀ ∈ Uall := Set.mem_iInter.2 hq₀_Uq
  have hq₀_Bq : q₀ ∈ Bq := ⟨hq₀_Uall, Set.mem_iInter.2 fun a ↦ Set.mem_iInter.2 fun b ↦
    Set.mem_iInter.2 fun hab ↦ ⟨hq₀_Uall, by
      simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff, sub_eq_zero, hs_self]
      exact fun h ↦ hab (hf_inj h)⟩⟩
  refine ⟨Bq, s, hBq_open, hq₀_Bq,
    fun a ↦ (hs_cont a).mono (Set.inter_subset_left.trans (hUall_sub a)),
    fun q hq a b hab ↦ ?_, fun q hq a ↦ hs_ns a q (hUall_sub a hq.1)⟩
  dsimp only at hab; by_contra hne
  have h := (Set.mem_iInter.1 (Set.mem_iInter.1 (Set.mem_iInter.1 hq.2 a) b) hne).2
  simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff, sub_eq_zero] at h
  exact h hab

/-! ### Step 2: Finiteness, Constructibility, and Uniform Bound -/

private lemma isOpen_affineZariski_basicOpen_local {σ : Type*} (h : MvPolynomial σ ℂ) :
    @IsOpen (σ → ℂ) (affineZariskiTopology ℂ σ) {x : σ → ℂ | MvPolynomial.aeval x h ≠ 0} := by
  rw [isOpen_affineZariski_iff]; refine ⟨Ideal.span {h}, Set.ext fun x ↦ ?_⟩
  simp only [MvPolynomial.mem_zeroLocus_iff, Ideal.mem_span_singleton, Set.mem_compl_iff,
    Set.mem_ofPred_eq, not_not]
  exact ⟨fun hx ↦ by simpa [MvPolynomial.aeval_eq_eval] using hx h ⟨1, by simp⟩,
    fun hx p ⟨r, hr⟩ ↦ by subst hr; simp [MvPolynomial.aeval_eq_eval] at hx; simp [hx]⟩

private lemma nonsingularSolutions_finite {n m : ℕ}
    (F : Fin n → MvPolynomial (Fin n ⊕ Fin m) ℂ) (q : Fin m → ℂ) :
    (nonsingularSolutions F q).Finite := by
  classical
  let g : Fin n → MvPolynomial (Fin n) ℂ := specPolySys F q
  let V : Set (Fin n → ℂ) := ⋂ i : Fin n, MvPolynomial.zeroLocus ℂ (Ideal.span {g i})
  let h : MvPolynomial (Fin n) ℂ := (Matrix.of fun i j : Fin n ↦ MvPolynomial.pderiv j (g i)).det
  let Uh : Set (Fin n → ℂ) := {z : Fin n → ℂ | MvPolynomial.aeval z h ≠ 0}
  have hV_closed : @IsClosed (Fin n → ℂ) (affineZariskiTopology ℂ (Fin n)) V := by
    let _ : TopologicalSpace (Fin n → ℂ) := affineZariskiTopology ℂ (Fin n)
    exact isClosed_iInter fun i ↦ isClosed_affineZariski_zeroLocus _
  have hUh_open : @IsOpen (Fin n → ℂ) (affineZariskiTopology ℂ (Fin n)) Uh :=
    isOpen_affineZariski_basicOpen_local h
  have hdet_eq (z : Fin n → ℂ) : MvPolynomial.aeval z h = (jacobianZ F z q).det := by
    dsimp only [h]; change (MvPolynomial.aeval z).toRingHom _ = _
    rw [RingHom.map_det]; congr 1; ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, MvPolynomial.aeval_eq_eval, g, specPolySys_apply, pderiv_specPoly_eq,
      eval_specPoly_eq, jacobianZ_apply]
  let S := nonsingularSolutions F q
  have hS_eq : S = V ∩ Uh := Set.ext fun z ↦ by
    simp only [S, mem_nonsingularSolutions_iff, Set.mem_inter_iff, V, Set.mem_iInter,
      MvPolynomial.mem_zeroLocus_iff, Ideal.mem_span_singleton, Uh, Set.mem_ofPred_eq, hdet_eq]
    refine ⟨fun ⟨hz0, hdet⟩ ↦ ⟨fun i p ⟨r, hr⟩ ↦ ?_, hdet⟩,
      fun ⟨hV, hdet⟩ ↦ ⟨funext fun i ↦ ?_, hdet⟩⟩
    · subst hr; have h0 := congrFun hz0 i; rw [evalPolySys_apply, Pi.zero_apply] at h0
      have hgi : MvPolynomial.eval z (g i) = 0 := by
        simpa only [g, specPolySys_apply, eval_specPoly_eq] using h0
      simp [hgi]
    · have hgi := hV i (g i) ⟨1, by simp⟩; rw [evalPolySys_apply, Pi.zero_apply]
      simpa only [MvPolynomial.aeval_eq_eval, g, specPolySys_apply, eval_specPoly_eq] using hgi
  let _ : TopologicalSpace (Fin n → ℂ) := affineZariskiTopology ℂ (Fin n)
  have _ : TopologicalSpace.NoetherianSpace (Fin n → ℂ) := instNoetherianSpaceAffineZariski
  have _ : T1Space (Fin n → ℂ) := t1Space_affineZariski
  let Z : Set (Fin n → ℂ) := closure S
  have hZ_sub_V : Z ⊆ V := closure_minimal (hS_eq ▸ Set.inter_subset_left) hV_closed
  have hcomp_fin : (irreducibleComponents Z).Finite :=
    TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
  have hcomp_singleton : ∀ C ∈ irreducibleComponents Z, (((↑) : Z → Fin n → ℂ) '' C).Finite := by
    intro C hC; let W : Set (Fin n → ℂ) := ((↑) : Z → Fin n → ℂ) '' C
    have hW_closed : IsClosed W := isClosed_closure.isClosedEmbedding_subtypeVal.isClosedMap _
      (isClosed_of_mem_irreducibleComponents _ hC)
    have hW_irr : IsIrreducible W := hC.1.image _ continuous_subtype_val.continuousOn
    have hW_sub_V : W ⊆ V := by rintro _ ⟨⟨x, hxZ⟩, _, rfl⟩; exact hZ_sub_V hxZ
    let others : Set (Set Z) := irreducibleComponents Z \ {C}
    let O : Set Z := (⋃₀ others)ᶜ
    have hO_open : IsOpen O := by
      dsimp only [O]; rw [Set.sUnion_eq_biUnion]
      exact (hcomp_fin.sdiff.isClosed_biUnion fun D hD ↦
        isClosed_of_mem_irreducibleComponents D hD.1).isOpen_compl
    have hO_sub : O ⊆ C := fun x hxO ↦ by
      obtain ⟨D, hD_mem, hxD⟩ :=
        Set.mem_sUnion.1 ((sUnion_irreducibleComponents (X := Z)).symm ▸ Set.mem_univ x)
      by_cases hDC : D = C
      · exact hDC ▸ hxD
      · have hD_in : D ∈ others := ⟨hD_mem, fun h ↦ hDC (Set.mem_singleton_iff.1 h)⟩
        exact absurd (Set.mem_sUnion.2 ⟨D, hD_in, hxD⟩) hxO
    have hO_ne : O.Nonempty := by
      by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
      exact (mem_of_subset_sUnion_irreducibleComponents C hC others hcomp_fin.sdiff Set.sdiff_subset
        fun x _ ↦ by by_contra hnot; exact Set.notMem_empty x (hemp ▸ hnot)).2 rfl
    have hS_dense : Dense (((↑) : Z → Fin n → ℂ) ⁻¹' S) := by
      rw [Subtype.dense_iff, Subtype.image_preimage_coe, Set.inter_eq_right.2 (subset_closure)]
    obtain ⟨⟨z, hzZ⟩, hzO, hzS⟩ := hS_dense.inter_open_nonempty O hO_open hO_ne
    have hzW : z ∈ W := ⟨⟨z, hzZ⟩, hO_sub hzO, rfl⟩
    have hzUh : z ∈ Uh := (hS_eq ▸ hzS).2
    have hW_eq : W = {z} := by
      by_contra hne
      let U' : Set (Fin n → ℂ) := Uh ∩ ({z} : Set (Fin n → ℂ))ᶜ
      have hU'_open : IsOpen U' := hUh_open.inter isClosed_singleton.isOpen_compl
      have hWU'_ne : (W ∩ U').Nonempty := by
        by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
        have hWUh_eq : W ∩ Uh = {z} := Set.Subset.antisymm (fun x ⟨hxW, hxU⟩ ↦ by
          by_contra hxz; exact Set.notMem_empty x (hemp ▸ ⟨hxW, hxU, hxz⟩))
          (Set.singleton_subset_iff.2 ⟨hzW, hzUh⟩)
        have hdense : W ⊆ closure (W ∩ Uh) := fun w hw ↦ mem_closure_iff.2 fun P hP hwP ↦ by
          obtain ⟨y, hyW, hyP, hyU⟩ :=
            hW_irr.isPreirreducible P Uh hP hUh_open ⟨w, hw, hwP⟩ ⟨z, hzW, hzUh⟩
          exact ⟨y, hyP, hyW, hyU⟩
        rw [hWUh_eq, isClosed_singleton.closure_eq] at hdense
        exact hne (Set.Subset.antisymm hdense (Set.singleton_subset_iff.2 hzW))
      have heuc_cl : @closure (Fin n → ℂ) Pi.topologicalSpace (W ∩ U') = W :=
        euclideanClosure_inter_open_eq_of_isIrreducible_affineZariski
          hW_closed hW_irr hU'_open hWU'_ne
      obtain ⟨s, Uq, Uz, _, hq_Uq, hUz_open, hz_Uz, hs_self, _, _, _, hs_iff⟩ :=
        exists_local_implicit_sheet F hzS
      obtain ⟨y, hy_Uz, hyW, hyUh, hy_nez⟩ :=
        (@mem_closure_iff (Fin n → ℂ) Pi.topologicalSpace _ _).1
        (heuc_cl.symm ▸ hzW) Uz hUz_open hz_Uz
      have hyS : y ∈ S := hS_eq.symm ▸ ⟨hW_sub_V hyW, hyUh⟩
      exact hy_nez (((hs_iff q hq_Uq y hy_Uz).1 hyS.1).trans hs_self)
    change W.Finite; rw [hW_eq]; exact Set.finite_singleton z
  exact (hcomp_fin.biUnion hcomp_singleton).subset fun z hz ↦ Set.mem_iUnion₂.2
    ⟨irreducibleComponent (⟨z, subset_closure hz⟩ : Z),
      irreducibleComponent_mem_irreducibleComponents _, ⟨z, subset_closure hz⟩,
      mem_irreducibleComponent, rfl⟩

private lemma le_nonsingularSolCount_iff {n m : ℕ}
    (F : Fin n → MvPolynomial (Fin n ⊕ Fin m) ℂ) (q : Fin m → ℂ) (k : ℕ) :
    k ≤ nonsingularSolCount F q ↔
      ∃ f : Fin k → (Fin n → ℂ), Function.Injective f ∧ ∀ a, f a ∈ nonsingularSolutions F q := by
  have hfin := nonsingularSolutions_finite F q; rw [nonsingularSolCount_def]; constructor
  · intro hk; rw [Set.ncard_eq_toFinset_card _ hfin] at hk
    obtain ⟨t, ht_sub, ht_card⟩ := Finset.exists_subset_card_eq hk
    let e := t.equivFinOfCardEq ht_card
    exact ⟨fun a ↦ (e.symm a).1, fun a b hab ↦ e.symm.injective (Subtype.ext hab),
      fun a ↦ hfin.mem_toFinset.1 (ht_sub (e.symm a).2)⟩
  · rintro ⟨f, hf_inj, hf_mem⟩
    have hsub : Set.range f ⊆ nonsingularSolutions F q := by rintro _ ⟨a, rfl⟩; exact hf_mem a
    calc k = Nat.card (Fin k) := (Nat.card_fin k).symm
      _ = (Set.range f).ncard := (Set.ncard_range_of_injective hf_inj).symm
      _ ≤ (nonsingularSolutions F q).ncard := Set.ncard_le_ncard hsub hfin

private lemma isConstructible_affineZariski_le_nonsingularSolCount {n m : ℕ}
    (F : Fin n → MvPolynomial (Fin n ⊕ Fin m) ℂ) (k : ℕ) :
    @Topology.IsConstructible (Fin m → ℂ) (affineZariskiTopology ℂ (Fin m))
      {q : Fin m → ℂ | k ≤ nonsingularSolCount F q} := by
  classical
  let σ := (Fin k × Fin n) ⊕ Fin m
  let _ : TopologicalSpace (σ → ℂ) := affineZariskiTopology ℂ σ
  let zOf (x : σ → ℂ) (a : Fin k) : Fin n → ℂ := fun j ↦ x (Sum.inl (a, j))
  let qOf (x : σ → ℂ) : Fin m → ℂ := fun j ↦ x (Sum.inr j)
  let emb (a : Fin k) : Fin n ⊕ Fin m → σ := Sum.elim (fun j ↦ Sum.inl (a, j)) Sum.inr
  let P (a : Fin k) (i : Fin n) : MvPolynomial σ ℂ := MvPolynomial.rename (emb a) (F i)
  let D (a : Fin k) : MvPolynomial σ ℂ :=
    (Matrix.of fun i j : Fin n ↦
      MvPolynomial.rename (emb a) (MvPolynomial.pderiv (Sum.inl j) (F i))).det
  have hcomp_eq (x : σ → ℂ) (a : Fin k) : x ∘ emb a = Sum.elim (zOf x a) (qOf x) := by
    ext v; cases v <;> rfl
  have hP_eval (x : σ → ℂ) (a : Fin k) (i : Fin n) :
      MvPolynomial.eval x (P a i) = evalPolySys F (zOf x a) (qOf x) i := by
    simp only [P, MvPolynomial.eval_rename, hcomp_eq, evalPolySys_apply]
  have hD_eval (x : σ → ℂ) (a : Fin k) :
      MvPolynomial.aeval x (D a) = (jacobianZ F (zOf x a) (qOf x)).det := by
    dsimp only [D]; change (MvPolynomial.aeval x).toRingHom _ = _
    rw [RingHom.map_det]; congr 1; ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, MvPolynomial.aeval_eq_eval, MvPolynomial.eval_rename, hcomp_eq,
      jacobianZ_apply]
  let Z₁ : Set (σ → ℂ) := ⋂ a : Fin k, ⋂ i : Fin n, {x : σ → ℂ | MvPolynomial.eval x (P a i) = 0}
  let Z₂ : Set (σ → ℂ) := ⋂ a : Fin k, {x : σ → ℂ | MvPolynomial.aeval x (D a) ≠ 0}
  let Z₃ : Set (σ → ℂ) := ⋂ a : Fin k, ⋂ b : Fin k, ⋂ (_ : a ≠ b),
    ⋃ j : Fin n, {x : σ → ℂ | MvPolynomial.aeval x
      (MvPolynomial.X (Sum.inl (a, j)) - MvPolynomial.X (Sum.inl (b, j)) : MvPolynomial σ ℂ) ≠ 0}
  have hZ₁_closed : IsClosed Z₁ := isClosed_iInter fun a ↦ isClosed_iInter fun i ↦ by
    have heq : {x : σ → ℂ | MvPolynomial.eval x (P a i) = 0} =
        MvPolynomial.zeroLocus ℂ (Ideal.span {P a i}) := Set.ext fun x ↦ by
      simp only [Set.mem_ofPred_eq, MvPolynomial.mem_zeroLocus_iff, Ideal.mem_span_singleton]
      exact ⟨fun h p ⟨r, hr⟩ ↦ by subst hr; simp [h], fun h ↦ h (P a i) ⟨1, by simp⟩⟩
    rw [heq]; exact isClosed_affineZariski_zeroLocus _
  have hZ₂_open : IsOpen Z₂ :=
    isOpen_iInter_of_finite fun a ↦ isOpen_affineZariski_basicOpen_local (D a)
  have hZ₃_open : IsOpen Z₃ := isOpen_iInter_of_finite fun _ ↦ isOpen_iInter_of_finite fun _ ↦
    isOpen_iInter_of_finite fun _ ↦ isOpen_iUnion fun _ ↦ isOpen_affineZariski_basicOpen_local _
  have hX_cons : @Topology.IsConstructible (σ → ℂ) (affineZariskiTopology ℂ σ) (Z₁ ∩ Z₂ ∩ Z₃) :=
    ((isConstructible_affineZariski_of_isClosed hZ₁_closed).inter
      (isConstructible_affineZariski_of_isOpen hZ₂_open)).inter
      (isConstructible_affineZariski_of_isOpen hZ₃_open)
  have himg_eq : (fun x : σ → ℂ ↦ x ∘ Sum.inr) '' (Z₁ ∩ Z₂ ∩ Z₃) =
      {q : Fin m → ℂ | k ≤ nonsingularSolCount F q} := Set.ext fun q ↦ by
    change q ∈ (fun x : σ → ℂ ↦ x ∘ Sum.inr) '' (Z₁ ∩ Z₂ ∩ Z₃) ↔ k ≤ nonsingularSolCount F q
    rw [le_nonsingularSolCount_iff]; constructor
    · rintro ⟨x, ⟨⟨hx₁, hx₂⟩, hx₃⟩, rfl⟩
      refine ⟨zOf x, fun a b hab ↦ ?_, fun a ↦ ⟨funext fun i ↦ ?_, ?_⟩⟩
      · by_contra hne
        obtain ⟨j, hj⟩ := Set.mem_iUnion.1
          (Set.mem_iInter.1 (Set.mem_iInter.1 (Set.mem_iInter.1 hx₃ a) b) hne)
        simp only [Set.mem_ofPred_eq, map_sub, MvPolynomial.aeval_X, sub_ne_zero] at hj
        exact hj (congrFun hab j)
      · change evalPolySys F (zOf x a) (qOf x) i = 0; rw [← hP_eval]
        exact Set.mem_iInter.1 (Set.mem_iInter.1 hx₁ a) i
      · change (jacobianZ F (zOf x a) (qOf x)).det ≠ 0; rw [← hD_eval]
        exact Set.mem_iInter.1 hx₂ a
    · rintro ⟨f, hf_inj, hf_mem⟩
      let x : σ → ℂ := Sum.elim (Function.uncurry f) q
      refine ⟨x, ⟨⟨Set.mem_iInter.2 fun a ↦ Set.mem_iInter.2 fun i ↦ ?_,
        Set.mem_iInter.2 fun a ↦ ?_⟩,
        Set.mem_iInter.2 fun a ↦ Set.mem_iInter.2 fun b ↦ Set.mem_iInter.2 fun hab ↦ ?_⟩, rfl⟩
      · rw [Set.mem_ofPred_eq, hP_eval]; exact congrFun (hf_mem a).1 i
      · rw [Set.mem_ofPred_eq, hD_eval]; exact (hf_mem a).2
      · obtain ⟨j, hj⟩ := Function.ne_iff.1 (fun h ↦ hab (hf_inj h))
        exact Set.mem_iUnion.2 ⟨j, by simpa [x, sub_ne_zero] using hj⟩
  rw [← himg_eq]; exact isConstructible_affineZariski_image_precomp Sum.inr hX_cons

private lemma exists_uniform_bound_nonsingularSolCount {n m : ℕ}
    (F : Fin n → MvPolynomial (Fin n ⊕ Fin m) ℂ) :
    ∃ K : ℕ, ∀ q : Fin m → ℂ, nonsingularSolCount F q < K := by
  let D : ℕ → Set (Fin m → ℂ) := fun k ↦ {q : Fin m → ℂ | k ≤ nonsingularSolCount F q}
  by_contra hno; push Not at hno
  obtain ⟨q₀, hq₀⟩ := nonempty_iInter_of_antitone_isConstructible_complex (D := D)
    (fun _ _ hle _ hq ↦ hle.trans hq) hno (isConstructible_affineZariski_le_nonsingularSolCount F)
  have hle : nonsingularSolCount F q₀ + 1 ≤ nonsingularSolCount F q₀ := Set.mem_iInter.1 hq₀ _
  omega

/-! ### Step 3: Euclidean Openness and Hypersurface Dimension `m - 1` -/

private lemma isOpen_le_nonsingularSolCount {n m : ℕ}
    (F : Fin n → MvPolynomial (Fin n ⊕ Fin m) ℂ) (k : ℕ) :
    IsOpen {q : Fin m → ℂ | k ≤ nonsingularSolCount F q} := by
  rw [isOpen_iff_forall_mem_open]; intro q₀ hq₀
  obtain ⟨f, hf_inj, hf_mem⟩ := (le_nonsingularSolCount_iff F q₀ k).1 hq₀
  obtain ⟨Bq, s, hBq_open, hq₀_Bq, _, hs_inj, hs_ns⟩ :=
    exists_disjoint_implicit_sheets F hf_inj hf_mem
  exact ⟨Bq, fun q hq ↦ (le_nonsingularSolCount_iff F q k).2
    ⟨fun a ↦ s a q, hs_inj q hq, hs_ns q hq⟩, hBq_open, hq₀_Bq⟩

private lemma topologicalKrullDim_closedPoints_eq_local {X : Type*} [TopologicalSpace X]
    [JacobsonSpace X] : topologicalKrullDim (closedPoints X) = topologicalKrullDim X := by
  refine le_antisymm Topology.IsEmbedding.subtypeVal.isInducing.topologicalKrullDim_le ?_
  let f : TopologicalSpace.IrreducibleCloseds X →
      TopologicalSpace.IrreducibleCloseds (closedPoints X) := fun C ↦
    { carrier := Subtype.val ⁻¹' (C : Set X)
      isIrreducible' := ⟨by
        by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty
        have hsub : (C : Set X) ∩ closedPoints X = ∅ := Set.ext fun x ↦
          ⟨fun ⟨hxC, hxc⟩ ↦ Set.notMem_empty (⟨x, hxc⟩ : closedPoints X)
            (hempty ▸ (hxC : (⟨x, hxc⟩ : closedPoints X) ∈ Subtype.val ⁻¹' (C : Set X))),
              False.elim⟩
        exact C.isIrreducible.nonempty.ne_empty
          (by rw [← JacobsonSpace.closure_inter_closedPoints C.isClosed, hsub, closure_empty]),
        fun U' V' hU' hV' ⟨⟨x, _⟩, hxC, hxU⟩ ⟨⟨y, _⟩, hyC, hyV⟩ ↦ by
          obtain ⟨U, hU, rfl⟩ := Topology.IsInducing.subtypeVal.isOpen_iff.1 hU'
          obtain ⟨V, hV, rfl⟩ := Topology.IsInducing.subtypeVal.isOpen_iff.1 hV'
          obtain ⟨z, hzC, hzU, hzV⟩ := C.isIrreducible.isPreirreducible U V hU hV
            ⟨x, hxC, hxU⟩ ⟨y, hyC, hyV⟩
          obtain ⟨w, ⟨hwU, hwV⟩, hwC, hwc⟩ := mem_closure_iff.1
            ((JacobsonSpace.closure_inter_closedPoints C.isClosed).symm ▸ hzC) (U ∩ V)
            (hU.inter hV) ⟨hzU, hzV⟩
          exact ⟨⟨w, hwc⟩, hwC, hwU, hwV⟩⟩
      isClosed' := C.isClosed.preimage continuous_subtype_val }
  refine Order.krullDim_le_of_strictMono f fun C₁ C₂ hlt ↦
    lt_of_le_of_ne (Set.preimage_mono hlt.le) fun heq ↦ hlt.ne ?_
  have himg (D : TopologicalSpace.IrreducibleCloseds X) :
      Subtype.val '' (f D : Set (closedPoints X)) = (D : Set X) ∩ closedPoints X :=
        Set.ext fun x ↦ by
    simp only [Set.mem_image, Subtype.exists, Set.mem_inter_iff, mem_closedPoints_iff, f]
    exact ⟨fun ⟨y, hy, hyD, hyx⟩ ↦ hyx ▸ ⟨hyD, hy⟩, fun ⟨hxD, hxc⟩ ↦ ⟨x, hxc, hxD, rfl⟩⟩
  apply TopologicalSpace.IrreducibleCloseds.ext
  rw [← JacobsonSpace.closure_inter_closedPoints C₁.isClosed,
    ← JacobsonSpace.closure_inter_closedPoints C₂.isClosed, ← himg C₁, ← himg C₂, heq]

private lemma topologicalKrullDim_zeroLocus_eq_ringKrullDim_local {m : ℕ}
    (I : Ideal (MvPolynomial (Fin m) ℂ)) :
    @topologicalKrullDim {x // x ∈ MvPolynomial.zeroLocus ℂ I}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology ℂ (Fin m))) =
      ringKrullDim (MvPolynomial (Fin m) ℂ ⧸ I) := by
  let _ : TopologicalSpace (Fin m → ℂ) := affineZariskiTopology ℂ (Fin m)
  let Z : Set (PrimeSpectrum (MvPolynomial (Fin m) ℂ)) := PrimeSpectrum.zeroLocus (I : Set _)
  have hZrange : IsLocallyClosed (Set.range (Subtype.val : Z → _)) := by
    have hZc : IsClosed Z := PrimeSpectrum.isClosed_zeroLocus (I : Set (MvPolynomial (Fin m) ℂ))
    simpa [Subtype.range_coe] using hZc.isLocallyClosed
  have hpre : MvPolynomial.pointToPoint (k := ℂ) (K := ℂ) ⁻¹' Z = MvPolynomial.zeroLocus ℂ I :=
    Set.ext fun x ↦ by
      simp only [Set.mem_preimage, Z, PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe,
        MvPolynomial.pointToPoint, MvPolynomial.mem_zeroLocus_iff]
      exact ⟨fun h p hp ↦ (MvPolynomial.mem_vanishingIdeal_singleton_iff x p).1 (h hp),
        fun h p hp ↦ (MvPolynomial.mem_vanishingIdeal_singleton_iff x p).2 (h p hp)⟩
  rw [← hpre, isEmbedding_pointToPoint_affineZariski.topologicalKrullDim_preimage Z,
    range_pointToPoint_eq_closedPoints]
  have _ : JacobsonSpace Z := jacobsonSpace_iff_locallyClosed.2 fun S hSne hS ↦ by
    obtain ⟨_, ⟨z, hzS, rfl⟩, hyc⟩ := nonempty_inter_closedPoints (hSne.image Subtype.val)
      (hS.image Topology.IsEmbedding.subtypeVal.isInducing hZrange)
    refine ⟨z, hzS, ?_⟩; rw [mem_closedPoints_iff] at hyc ⊢
    exact (show (Subtype.val : Z → _) ⁻¹' {z.1} = ({z} : Set Z) by ext w; simp [Subtype.ext_iff]) ▸
      hyc.preimage continuous_subtype_val
  have hcp_pre : (Subtype.val : Z → _) ⁻¹' closedPoints (PrimeSpectrum (MvPolynomial (Fin m) ℂ)) =
      closedPoints Z := Set.Subset.antisymm
    (preimage_closedPoints_subset Subtype.val_injective continuous_subtype_val) fun x hx ↦ by
      rw [Set.mem_preimage, mem_closedPoints_iff]
      apply isClosed_singleton_of_isLocallyClosed_singleton; rw [← Set.image_singleton]
      exact (mem_closedPoints_iff.1 hx).isLocallyClosed.image
        Topology.IsEmbedding.subtypeVal.isInducing hZrange
  have h1 := Topology.IsEmbedding.subtypeVal (p := (· ∈ Z)).topologicalKrullDim_preimage
    (closedPoints (PrimeSpectrum (MvPolynomial (Fin m) ℂ)))
  rw [Subtype.range_coe] at h1
  rw [(Homeomorph.setCongr (Set.inter_comm Z (closedPoints _))).isHomeomorph.topologicalKrullDim_eq,
    ← h1, (Homeomorph.setCongr hcp_pre).isHomeomorph.topologicalKrullDim_eq,
    topologicalKrullDim_closedPoints_eq_local, Ideal.topologicalKrullDim_zeroLocus]

private lemma exists_hypersurface_containing_proper_variety {m : ℕ} (hm : 1 ≤ m)
    {Y : Set (Fin m → ℂ)}
    (hY_closed : @IsClosed (Fin m → ℂ) (affineZariskiTopology ℂ (Fin m)) Y) (hY_ne : Y ≠ Set.univ) :
    @topologicalKrullDim {q // q ∈ Y}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology ℂ (Fin m))) ≤
      ((m - 1 : ℕ) : WithBot ℕ∞) ∧
    ∃ W : Set (Fin m → ℂ),
      @IsClosed (Fin m → ℂ) (affineZariskiTopology ℂ (Fin m)) W ∧ Y ⊆ W ∧
      @topologicalKrullDim {q // q ∈ W}
          (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology ℂ (Fin m))) =
        ((m - 1 : ℕ) : WithBot ℕ∞) := by
  classical
  have hg_exists : ∃ (g : MvPolynomial (Fin m) ℂ) (q₀ : Fin m → ℂ),
      g ≠ 0 ∧ MvPolynomial.eval q₀ g = 0 ∧ ∀ q ∈ Y, MvPolynomial.eval q g = 0 := by
    by_cases hYe : Y = ∅
    · exact ⟨MvPolynomial.X ⟨0, hm⟩, 0, MvPolynomial.X_ne_zero _, by simp, by simp [hYe]⟩
    · obtain ⟨q₀, hq₀⟩ := Set.nonempty_iff_ne_empty.2 hYe
      have hvan_ne : MvPolynomial.vanishingIdeal ℂ Y ≠ ⊥ := fun hbot ↦ hY_ne <| by
        rw [← isClosed_affineZariski_iff_zariskiClosure.1 hY_closed,
          MvPolynomial.zariskiClosure_apply, hbot, MvPolynomial.zeroLocus_bot, Set.top_eq_univ]
      obtain ⟨g, hg_mem, hg_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hvan_ne
      have hg_van : ∀ q ∈ Y, MvPolynomial.eval q g = 0 := fun q hq ↦ by
        simpa [MvPolynomial.aeval_eq_eval] using hg_mem q hq
      exact ⟨g, q₀, hg_ne, hg_van q₀ hq₀, hg_van⟩
  obtain ⟨g, q₀, hg_ne, hg_q₀, hg_van⟩ := hg_exists
  let W : Set (Fin m → ℂ) := MvPolynomial.zeroLocus ℂ (Ideal.span {g})
  have hY_sub_W : Y ⊆ W := fun q hq p hp ↦ by
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.1 hp; simp [hg_van q hq]
  have hdim_W : @topologicalKrullDim {q // q ∈ W}
      (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology ℂ (Fin m))) =
      ((m - 1 : ℕ) : WithBot ℕ∞) := by
    rw [topologicalKrullDim_zeroLocus_eq_ringKrullDim_local]
    let R := MvPolynomial (Fin m) ℂ
    have hdim_R : ringKrullDim R = (m : WithBot ℕ∞) := by
      rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field ℂ,
        zero_add, Nat.card_fin]
    let p : Ideal R := MvPolynomial.vanishingIdeal ℂ {q₀}
    have hdim_Rp : ringKrullDim (R ⧸ p) = 0 := ringKrullDim_eq_zero_of_isField
      ((Ideal.Quotient.maximal_ideal_iff_isField_quotient p).1 inferInstance)
    have hp_ht : (p.height : WithBot ℕ∞) = ringKrullDim R := by
      have h := Ideal.height_add_ringKrullDim_quotient_of_finiteType (k := ℂ) p
      rwa [hdim_Rp, add_zero] at h
    have hg_mem_p : g ∈ p := by
      rw [MvPolynomial.mem_vanishingIdeal_singleton_iff]
      simpa [MvPolynomial.aeval_eq_eval] using hg_q₀
    have hadd1 := Module.ringKrullDim_quotient_add_one_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_of_ne_zero hg_ne) hp_ht hg_mem_p
    rw [hdim_R] at hadd1
    cases hval : ringKrullDim (R ⧸ Ideal.span {g}) with
    | bot => rw [hval] at hadd1; simp at hadd1
    | coe x =>
      cases x with
      | top =>
        rw [hval] at hadd1
        exact absurd (WithBot.coe_injective (by simpa using hadd1) : (⊤ : ℕ∞) = (m : ℕ∞))
          (ENat.top_ne_natCast m)
      | coe k =>
        rw [hval] at hadd1
        have hk : k + 1 = m := by exact_mod_cast hadd1
        have hkm : k = m - 1 := by omega
        subst hkm; rfl
  let _ : TopologicalSpace (Fin m → ℂ) := affineZariskiTopology ℂ (Fin m)
  exact ⟨hdim_W ▸ (Topology.IsEmbedding.inclusion hY_sub_W).isInducing.topologicalKrullDim_le,
    W, isClosed_affineZariski_zeroLocus _, hY_sub_W, hdim_W⟩

/-! ### Step 4 & Step 5: Local Trivialization, Path Lifting, and Limit Coverage -/

private lemma exists_local_trivialization {n m N : ℕ}
    (F : Fin n → MvPolynomial (Fin n ⊕ Fin m) ℂ)
    (hmax : ∀ q : Fin m → ℂ, nonsingularSolCount F q ≤ N)
    {q₀ : Fin m → ℂ} (hq₀ : nonsingularSolCount F q₀ = N) :
    ∃ (Bq : Set (Fin m → ℂ)) (s : Fin N → (Fin m → ℂ) → (Fin n → ℂ)),
      IsOpen Bq ∧ q₀ ∈ Bq ∧ (∀ k, ContinuousOn (s k) Bq) ∧
      (∀ q ∈ Bq, Function.Injective (fun k ↦ s k q)) ∧
      (∀ q ∈ Bq, ∀ k, s k q ∈ nonsingularSolutions F q) ∧
      (∀ q ∈ Bq, Set.range (fun k ↦ s k q) = nonsingularSolutions F q) := by
  obtain ⟨f, hf_inj, hf_mem⟩ := (le_nonsingularSolCount_iff F q₀ N).1 hq₀.ge
  obtain ⟨Bq, s, hBq_open, hq₀_Bq, hs_cont, hs_inj, hs_ns⟩ :=
    exists_disjoint_implicit_sheets F hf_inj hf_mem
  refine ⟨Bq, s, hBq_open, hq₀_Bq, hs_cont, hs_inj, hs_ns, fun q hq ↦
    Set.eq_of_subset_of_ncard_le (by rintro _ ⟨k, rfl⟩; exact hs_ns q hq k) ?_
      (nonsingularSolutions_finite F q)⟩
  calc (nonsingularSolutions F q).ncard = nonsingularSolCount F q := rfl
    _ ≤ N := hmax q
    _ = Nat.card (Fin N) := (Nat.card_fin N).symm
    _ = (Set.range (fun k ↦ s k q)).ncard := (Set.ncard_range_of_injective (hs_inj q hq)).symm

private lemma lift_unique_on_Icc {n m N : ℕ}
    (F : Fin n → MvPolynomial (Fin n ⊕ Fin m) ℂ) {φ : ℝ → (Fin m → ℂ)} {b : ℝ} (hb : 0 ≤ b)
    (hφ : ContinuousOn φ (Set.Icc 0 b)) {z z' : Fin N → ℝ → (Fin n → ℂ)}
    (hz_cont : ∀ k, ContinuousOn (z k) (Set.Icc 0 b))
    (hz'_cont : ∀ k, ContinuousOn (z' k) (Set.Icc 0 b))
    (hz_ns : ∀ t ∈ Set.Icc 0 b, ∀ k, z k t ∈ nonsingularSolutions F (φ t))
    (hz'_ns : ∀ t ∈ Set.Icc 0 b, ∀ k, z' k t ∈ nonsingularSolutions F (φ t))
    (h0 : ∀ k, z k 0 = z' k 0) : ∀ t ∈ Set.Icc 0 b, ∀ k, z k t = z' k t := by
  let I := Set.Icc (0 : ℝ) b; let A : Set I := {t : I | ∀ k : Fin N, z k t.1 = z' k t.1}
  have hA_closed : IsClosed A := by
    rw [show A = ⋂ k : Fin N, {t : I | z k t.1 = z' k t.1} by ext t; simp [A]]
    exact isClosed_iInter fun k ↦ isClosed_eq
      (continuousOn_iff_continuous_domRestrict.1 (hz_cont k))
      (continuousOn_iff_continuous_domRestrict.1 (hz'_cont k))
  have hA_open : IsOpen A := isOpen_iff_forall_mem_open.2 fun t₀ ht₀ ↦ by
    choose s Uq Uz hUq_open hφ_Uq hUz_open hz_Uz _ _ _ _ hs_iff using
      fun k : Fin N ↦ exists_local_implicit_sheet F (hz_ns t₀.1 t₀.2 k)
    let V : Set I := ⋂ k : Fin N, ((fun t : I ↦ φ t.1) ⁻¹' Uq k) ∩
      ((fun t : I ↦ z k t.1) ⁻¹' Uz k) ∩ ((fun t : I ↦ z' k t.1) ⁻¹' Uz k)
    refine ⟨V, fun t ht k ↦ ?_, isOpen_iInter_of_finite fun k ↦ IsOpen.inter (IsOpen.inter
      ((hUq_open k).preimage (continuousOn_iff_continuous_domRestrict.1 hφ))
      ((hUz_open k).preimage (continuousOn_iff_continuous_domRestrict.1 (hz_cont k))))
      ((hUz_open k).preimage (continuousOn_iff_continuous_domRestrict.1 (hz'_cont k))),
      Set.mem_iInter.2 fun k ↦ ⟨⟨hφ_Uq k, hz_Uz k⟩, by
        change z' k t₀.1 ∈ Uz k; rw [← ht₀ k]; exact hz_Uz k⟩⟩
    have htk := Set.mem_iInter.1 ht k
    exact ((hs_iff k (φ t.1) htk.1.1 (z k t.1) htk.1.2).1 (hz_ns t.1 t.2 k).1).trans
      ((hs_iff k (φ t.1) htk.1.1 (z' k t.1) htk.2).1 (hz'_ns t.1 t.2 k).1).symm
  have _ : ConnectedSpace I :=
    Subtype.connectedSpace ⟨⟨0, Set.left_mem_Icc.2 hb⟩, isPreconnected_Icc⟩
  have hA_univ : A = Set.univ :=
    IsClopen.eq_univ ⟨hA_closed, hA_open⟩ ⟨⟨0, Set.left_mem_Icc.2 hb⟩, h0⟩
  intro t ht k; exact (show (⟨t, ht⟩ : I) ∈ A from hA_univ.symm ▸ trivial) k

private lemma exists_lift_on_Icc {n m N : ℕ}
    (F : Fin n → MvPolynomial (Fin n ⊕ Fin m) ℂ)
    (hmax : ∀ q : Fin m → ℂ, nonsingularSolCount F q ≤ N)
    {φ : ℝ → (Fin m → ℂ)} {b : ℝ} (hb : 0 ≤ b) (hφ_cont : ContinuousOn φ (Set.Icc 0 b))
    (hφ_U : ∀ t ∈ Set.Icc 0 b, nonsingularSolCount F (φ t) = N)
    {z₀ : Fin N → (Fin n → ℂ)} (hz₀_inj : Function.Injective z₀)
    (hz₀_rng : Set.range z₀ = nonsingularSolutions F (φ 0)) :
    ∃ z : Fin N → ℝ → (Fin n → ℂ),
      (∀ k, z k 0 = z₀ k) ∧ (∀ k, ContinuousOn (z k) (Set.Icc 0 b)) ∧
      (∀ t ∈ Set.Icc 0 b, Function.Injective (fun k ↦ z k t)) ∧
      (∀ t ∈ Set.Icc 0 b, ∀ k, z k t ∈ nonsingularSolutions F (φ t)) ∧
      (∀ t ∈ Set.Icc 0 b, Set.range (fun k ↦ z k t) = nonsingularSolutions F (φ t)) := by
  classical
  have hcov : ∀ t ∈ Set.Icc 0 b, ∃ r > 0,
      ∃ (Bq : Set (Fin m → ℂ)) (s : Fin N → (Fin m → ℂ) → (Fin n → ℂ)),
        (∀ u ∈ Set.Icc 0 b, dist u t < r → φ u ∈ Bq) ∧ (∀ k, ContinuousOn (s k) Bq) ∧
        (∀ q ∈ Bq, Function.Injective (fun k ↦ s k q)) ∧
        (∀ q ∈ Bq, ∀ k, s k q ∈ nonsingularSolutions F q) ∧
        (∀ q ∈ Bq, Set.range (fun k ↦ s k q) = nonsingularSolutions F q) := fun t ht ↦ by
    obtain ⟨Bq, s, hBq_open, hφt_Bq, hs_cont, hs_inj, hs_ns, hs_rng⟩ :=
      exists_local_trivialization F hmax (hφ_U t ht)
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhdsWithin_iff.1
      ((hφ_cont t ht).preimage_mem_nhdsWithin (hBq_open.mem_nhds hφt_Bq))
    exact ⟨r, hr_pos, Bq, s, fun u hu hdu ↦ hr_sub ⟨hdu, hu⟩, hs_cont, hs_inj, hs_ns, hs_rng⟩
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := lebesgue_number_lemma_of_metric isCompact_Icc
    (fun t : Set.Icc 0 b ↦ Metric.isOpen_ball (x := t.1) (ε := (hcov t.1 t.2).choose))
    (fun x hx ↦ Set.mem_iUnion.2 ⟨⟨x, hx⟩, Metric.mem_ball_self (hcov x hx).choose_spec.1⟩)
  obtain ⟨M, hM⟩ := exists_nat_gt (b / δ)
  let M' : ℕ := M + 1; have hM'_pos : (0 : ℝ) < (M' : ℝ) := by positivity
  let step : ℝ := b / (M' : ℝ); have hstep_nn : 0 ≤ step := div_nonneg hb hM'_pos.le
  have hstep_lt : step < δ := by
    have hlt : b / δ < (M' : ℝ) := hM.trans (by norm_cast; omega)
    exact (div_lt_iff₀ hM'_pos).2 ((div_lt_iff₀ hδ_pos).1 hlt |> fun h ↦ by linarith)
  let grid (j : ℕ) : ℝ := (j : ℝ) * step
  have hgrid_M' : grid M' = b := by simp [grid, step, mul_div_cancel₀ _ hM'_pos.ne']
  have hgrid_mono {j₁ j₂ : ℕ} (h : j₁ ≤ j₂) : grid j₁ ≤ grid j₂ :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast h) hstep_nn
  have hgrid_le_b {j : ℕ} (hj : j ≤ M') : grid j ≤ b := (hgrid_mono hj).trans hgrid_M'.le
  have hgrid_nn (j : ℕ) : 0 ≤ grid j := mul_nonneg (Nat.cast_nonneg j) hstep_nn
  have hind : ∀ j ≤ M', ∃ z : Fin N → ℝ → (Fin n → ℂ),
      (∀ k, z k 0 = z₀ k) ∧ (∀ k, ContinuousOn (z k) (Set.Icc 0 (grid j))) ∧
      (∀ t ∈ Set.Icc 0 (grid j), Function.Injective (fun k ↦ z k t)) ∧
      (∀ t ∈ Set.Icc 0 (grid j), ∀ k, z k t ∈ nonsingularSolutions F (φ t)) ∧
      (∀ t ∈ Set.Icc 0 (grid j), Set.range (fun k ↦ z k t) = nonsingularSolutions F (φ t)) := by
    intro j; induction j with
    | zero =>
      intro _; refine ⟨fun k _ ↦ z₀ k, fun _ ↦ rfl, fun _ ↦ continuousOn_const, ?_, ?_, ?_⟩
      · intro t ht; simp only [grid, Nat.cast_zero, zero_mul, Set.Icc_self] at ht
        subst ht; exact hz₀_inj
      · intro t ht k; simp only [grid, Nat.cast_zero, zero_mul, Set.Icc_self] at ht
        subst ht; rw [← hz₀_rng]; exact ⟨k, rfl⟩
      · intro t ht; simp only [grid, Nat.cast_zero, zero_mul, Set.Icc_self] at ht
        subst ht; exact hz₀_rng
    | succ j ih =>
      intro hj_le
      obtain ⟨z, hz0, hz_cont, hz_inj, hz_ns, hz_rng⟩ := ih (Nat.le_of_succ_le hj_le)
      obtain ⟨t_c, hball_sub⟩ := hδ_sub (grid j) ⟨hgrid_nn j, hgrid_le_b (Nat.le_of_succ_le hj_le)⟩
      obtain ⟨Bq, s, hφ_Bq, hs_cont, hs_inj, hs_ns, hs_rng⟩ := (hcov t_c.1 t_c.2).choose_spec.2
      have hsub_Bq : Set.MapsTo φ (Set.Icc (grid j) (grid (j + 1))) Bq := fun u hu ↦ by
        have hdu : dist u (grid j) < δ := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hu.1)]
          have : grid (j + 1) - grid j = step := by simp [grid]; ring
          linarith [hu.2]
        exact hφ_Bq u ⟨(hgrid_nn j).trans hu.1, hu.2.trans (hgrid_le_b hj_le)⟩ (hball_sub hdu)
      choose π hπ using fun k : Fin N ↦ show ∃ l, s l (φ (grid j)) = z k (grid j) by
        have hmem := hz_ns (grid j) ⟨hgrid_nn j, le_rfl⟩ k
        rwa [← hs_rng (φ (grid j)) (hsub_Bq ⟨le_rfl, hgrid_mono (Nat.le_succ j)⟩)] at hmem
      have hπ_inj : Function.Injective π := fun k₁ k₂ hEq ↦
        hz_inj (grid j) ⟨hgrid_nn j, le_rfl⟩ ((hπ k₁).symm.trans (hEq ▸ hπ k₂))
      have hπ_surj : Function.Surjective π := Finite.injective_iff_surjective.1 hπ_inj
      let z' (k : Fin N) (t : ℝ) : Fin n → ℂ := if t ≤ grid j then z k t else s (π k) (φ t)
      have hz'_L {t : ℝ} (hle : t ≤ grid j) : (fun k ↦ z' k t) = (fun k ↦ z k t) :=
        funext fun k ↦ ite_eq_left_iff.2 fun h ↦ absurd hle h
      have hz'_R {t : ℝ} (ht : t ∈ Set.Icc (grid j) (grid (j + 1))) :
          (fun k ↦ z' k t) = (fun l ↦ s l (φ t)) ∘ π := funext fun k ↦ by
        dsimp only [z', Function.comp_def]; split_ifs with hle
        · have heq : t = grid j := le_antisymm hle ht.1; subst heq; exact (hπ k).symm
        · rfl
      refine ⟨z', fun k ↦ by simp [z', hgrid_nn j, hz0 k], fun k ↦ ?_,
        fun t ht ↦ if hle : t ≤ grid j then hz'_L hle ▸ hz_inj t ⟨ht.1, hle⟩ else
          have htR : t ∈ Set.Icc (grid j) (grid (j + 1)) := ⟨le_of_not_ge hle, ht.2⟩
          hz'_R htR ▸ (hs_inj (φ t) (hsub_Bq htR)).comp hπ_inj,
        fun t ht k ↦ if hle : t ≤ grid j then by simpa [z', hle] using hz_ns t ⟨ht.1, hle⟩ k else
          have htR : t ∈ Set.Icc (grid j) (grid (j + 1)) := ⟨le_of_not_ge hle, ht.2⟩
          congrFun (hz'_R htR) k ▸ hs_ns (φ t) (hsub_Bq htR) (π k),
        fun t ht ↦ if hle : t ≤ grid j then hz'_L hle ▸ hz_rng t ⟨ht.1, hle⟩ else by
          have htR : t ∈ Set.Icc (grid j) (grid (j + 1)) := ⟨le_of_not_ge hle, ht.2⟩
          rw [hz'_R htR, Set.range_comp, hπ_surj.range_eq, Set.image_univ]
          exact hs_rng (φ t) (hsub_Bq htR)⟩
      rw [← Set.Icc_union_Icc_eq_Icc (hgrid_nn j) (hgrid_mono (Nat.le_succ j))]
      have hsub_Icc : Set.Icc (grid j) (grid (j + 1)) ⊆ Set.Icc 0 b :=
        fun t ht ↦ ⟨(hgrid_nn j).trans ht.1, ht.2.trans (hgrid_le_b hj_le)⟩
      have hc₁ : ContinuousOn (z' k) (Set.Icc 0 (grid j)) :=
        (hz_cont k).congr fun t ht ↦ congrFun (hz'_L ht.2) k
      exact hc₁.union_of_isClosed (((hs_cont (π k)).comp (hφ_cont.mono hsub_Icc) hsub_Bq).congr
        fun t ht ↦ congrFun (hz'_R ht) k) isClosed_Icc isClosed_Icc
  simpa [hgrid_M'] using hind M' le_rfl

/-! ### Main Theorem (Theorem 1) -/

/-- **Theorem 1** (Sommese–Wampler Coefficient-Parameter Homotopy
Theorem): For any parametrized polynomial system `F(z; q)` of `n` polynomials in `n` variables and
`m` parameters over `ℂ`, there exists `N : ℕ` such that the generic locus `U = {q | 𝒩(q) = N}` is
nonempty and Zariski-open, the exceptional set `Y = {q | 𝒩(q) < N}` is a proper Zariski-closed
affine variety of Krull dimension at most `m - 1` contained in an `(m - 1)`-dimensional affine
variety (when `1 ≤ m`), any continuous path `φ : [0, 1) → ℂ^m \ Y` admits `N` continuous distinct
nonsingular solution paths exhausting all nonsingular solutions along `φ`, and if `φ(t) → φ(1)`
as `t → 1⁻` then every nonsingular solution of `F(z; φ(1)) = 0` is the limit of one of these
paths. -/
theorem thm_coeff_para {n m : ℕ} (F : Fin n → MvPolynomial (Fin n ⊕ Fin m) ℂ) :
    ∃ N : ℕ,
      let U : Set (Fin m → ℂ) := {q | nonsingularSolCount F q = N}
      let Y : Set (Fin m → ℂ) := {q | nonsingularSolCount F q < N}
      (∀ q : Fin m → ℂ, (nonsingularSolutions F q).Finite ∧ nonsingularSolCount F q ≤ N) ∧
      U.Nonempty ∧
      @IsOpen (Fin m → ℂ) (affineZariskiTopology ℂ (Fin m)) U ∧
      @IsClosed (Fin m → ℂ) (affineZariskiTopology ℂ (Fin m)) Y ∧
      Y ≠ Set.univ ∧
      (1 ≤ m →
        @topologicalKrullDim {q // q ∈ Y}
            (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology ℂ (Fin m))) ≤
          ((m - 1 : ℕ) : WithBot ℕ∞) ∧
        ∃ W : Set (Fin m → ℂ),
          @IsClosed (Fin m → ℂ) (affineZariskiTopology ℂ (Fin m)) W ∧ Y ⊆ W ∧
          @topologicalKrullDim {q // q ∈ W}
              (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology ℂ (Fin m))) =
            ((m - 1 : ℕ) : WithBot ℕ∞)) ∧
      (∀ φ : ℝ → (Fin m → ℂ), ContinuousOn φ (Set.Ico (0 : ℝ) 1) →
        (∀ t ∈ Set.Ico (0 : ℝ) 1, φ t ∉ Y) →
        ∃ z : Fin N → ℝ → (Fin n → ℂ),
          (∀ k : Fin N, ContinuousOn (z k) (Set.Ico (0 : ℝ) 1)) ∧
          (∀ t ∈ Set.Ico (0 : ℝ) 1, Function.Injective (fun k ↦ z k t)) ∧
          (∀ t ∈ Set.Ico (0 : ℝ) 1, ∀ k : Fin N, z k t ∈ nonsingularSolutions F (φ t)) ∧
          (∀ t ∈ Set.Ico (0 : ℝ) 1, Set.range (fun k ↦ z k t) = nonsingularSolutions F (φ t)) ∧
          (Tendsto φ (𝓝[<] (1 : ℝ)) (𝓝 (φ 1)) →
            ∀ zStar ∈ nonsingularSolutions F (φ 1),
              ∃ k : Fin N, Tendsto (z k) (𝓝[<] (1 : ℝ)) (𝓝 zStar))) := by
  classical
  obtain ⟨K, hK⟩ := exists_uniform_bound_nonsingularSolCount F
  let S : Finset ℕ := (Finset.range K).filter fun k ↦ ∃ q : Fin m → ℂ, nonsingularSolCount F q = k
  have hS_ne : S.Nonempty :=
    ⟨nonsingularSolCount F 0, Finset.mem_filter.2 ⟨Finset.mem_range.2 (hK 0), 0, rfl⟩⟩
  let N : ℕ := S.max' hS_ne
  have hmax : ∀ q : Fin m → ℂ, nonsingularSolCount F q ≤ N := fun q ↦
    Finset.le_max' S (nonsingularSolCount F q)
      (Finset.mem_filter.2 ⟨Finset.mem_range.2 (hK q), q, rfl⟩)
  let U : Set (Fin m → ℂ) := {q | nonsingularSolCount F q = N}
  let Y : Set (Fin m → ℂ) := {q | nonsingularSolCount F q < N}
  have hU_eq : U = {q | N ≤ nonsingularSolCount F q} :=
    Set.ext fun q ↦ ⟨fun h ↦ h.ge, fun h ↦ le_antisymm (hmax q) h⟩
  have hY_eq : Y = Uᶜ := Set.ext fun q ↦ by
    simp only [Y, U, Set.mem_compl_iff, Set.mem_ofPred_eq]
    exact ⟨ne_of_lt, fun h ↦ lt_of_le_of_ne (hmax q) h⟩
  have hU_ne : U.Nonempty := (Finset.mem_filter.1 (Finset.max'_mem S hS_ne)).2
  have hU_zopen : @IsOpen (Fin m → ℂ) (affineZariskiTopology ℂ (Fin m)) U := hU_eq ▸
    isOpen_affineZariski_of_isConstructible_of_isOpen
      (isConstructible_affineZariski_le_nonsingularSolCount F N) (isOpen_le_nonsingularSolCount F N)
  have hY_closed : @IsClosed (Fin m → ℂ) (affineZariskiTopology ℂ (Fin m)) Y :=
    hY_eq ▸ @IsOpen.isClosed_compl _ (affineZariskiTopology ℂ (Fin m)) _ hU_zopen
  have hY_ne_univ : Y ≠ Set.univ := fun huniv ↦ by
    obtain ⟨q, hq⟩ := hU_ne; exact (hY_eq ▸ (huniv ▸ Set.mem_univ q : q ∈ Y)) hq
  refine ⟨N, fun q ↦ ⟨nonsingularSolutions_finite F q, hmax q⟩, hU_ne, hU_zopen, hY_closed,
    hY_ne_univ, fun hm ↦ exists_hypersurface_containing_proper_variety hm hY_closed hY_ne_univ,
    fun φ hφ_cont hφ_notY ↦ ?_⟩
  have hφ_U : ∀ t ∈ Set.Ico (0 : ℝ) 1, nonsingularSolCount F (φ t) = N := fun t ht ↦
    le_antisymm (hmax (φ t)) (not_lt.1 (hφ_notY t ht))
  have h0_mem : (0 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := ⟨le_rfl, zero_lt_one⟩
  obtain ⟨z₀, hz₀_inj, hz₀_mem⟩ := (le_nonsingularSolCount_iff F (φ 0) N).1 (hφ_U 0 h0_mem).ge
  have hz₀_rng : Set.range z₀ = nonsingularSolutions F (φ 0) :=
    Set.eq_of_subset_of_ncard_le (by rintro _ ⟨k, rfl⟩; exact hz₀_mem k)
      (show (nonsingularSolutions F (φ 0)).ncard = (Set.range z₀).ncard by
        rw [Set.ncard_range_of_injective hz₀_inj, Nat.card_fin, ← nonsingularSolCount_def,
          hφ_U 0 h0_mem]).le (nonsingularSolutions_finite F (φ 0))
  choose lift hlift0 hlift_cont hlift_inj hlift_ns hlift_rng using
    fun b (hb : b ∈ Set.Ico (0 : ℝ) 1) ↦
      have hsub : Set.Icc 0 b ⊆ Set.Ico (0 : ℝ) 1 := fun t ht ↦ ⟨ht.1, lt_of_le_of_lt ht.2 hb.2⟩
      exists_lift_on_Icc F hmax hb.1 (hφ_cont.mono hsub) (fun t ht ↦ hφ_U t (hsub ht))
        hz₀_inj hz₀_rng
  have hlift_agree {b₁ b₂ : ℝ} (hb₁ : b₁ ∈ Set.Ico (0 : ℝ) 1) (hb₂ : b₂ ∈ Set.Ico (0 : ℝ) 1)
      (hle : b₁ ≤ b₂) {t : ℝ} (ht : t ∈ Set.Icc 0 b₁) (k : Fin N) :
      lift b₁ hb₁ k t = lift b₂ hb₂ k t :=
    lift_unique_on_Icc F hb₁.1 (hφ_cont.mono fun u hu ↦ ⟨hu.1, lt_of_le_of_lt hu.2 hb₁.2⟩)
      (hlift_cont b₁ hb₁) (fun j ↦ (hlift_cont b₂ hb₂ j).mono (Set.Icc_subset_Icc_right hle))
      (hlift_ns b₁ hb₁) (fun u hu j ↦ hlift_ns b₂ hb₂ u (Set.Icc_subset_Icc_right hle hu) j)
      (fun j ↦ (hlift0 b₁ hb₁ j).trans (hlift0 b₂ hb₂ j).symm) t ht k
  let mid (t : ℝ) : ℝ := (t + 1) / 2
  have hmid_mem {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1) : mid t ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨by dsimp [mid]; linarith [ht.1, ht.2], by dsimp [mid]; linarith [ht.2]⟩
  have hlt_mid {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1) : t < mid t := by dsimp [mid]; linarith [ht.2]
  let z (k : Fin N) (t : ℝ) : Fin n → ℂ :=
    if ht : t ∈ Set.Ico (0 : ℝ) 1 then lift (mid t) (hmid_mem ht) k t else 0
  have hz_apply {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1) (k : Fin N) :
      z k t = lift (mid t) (hmid_mem ht) k t := by dsimp only [z]; split_ifs; rfl
  have hz_eq_lift {b : ℝ} (hb : b ∈ Set.Ico (0 : ℝ) 1) {t : ℝ} (ht : t ∈ Set.Icc 0 b) (k : Fin N) :
      z k t = lift b hb k t := by
    have ht_Ico : t ∈ Set.Ico (0 : ℝ) 1 := ⟨ht.1, lt_of_le_of_lt ht.2 hb.2⟩
    have hb' : max (mid t) b ∈ Set.Ico (0 : ℝ) 1 :=
      ⟨le_trans hb.1 (le_max_right _ _), max_lt (hmid_mem ht_Ico).2 hb.2⟩
    rw [hz_apply ht_Ico]
    exact (hlift_agree (hmid_mem ht_Ico) hb' (le_max_left _ _) ⟨ht.1, (hlt_mid ht_Ico).le⟩ k).trans
      (hlift_agree hb hb' (le_max_right _ _) ht k).symm
  have hz_cont : ∀ k : Fin N, ContinuousOn (z k) (Set.Ico (0 : ℝ) 1) := fun k t₀ ht₀ ↦ by
    let b := mid t₀; have hb := hmid_mem ht₀; have hlt := hlt_mid ht₀
    have hnhds : Set.Ico (0 : ℝ) b ∈ 𝓝[Set.Ico (0 : ℝ) 1] t₀ :=
      mem_nhdsWithin.2 ⟨Set.Iio b, isOpen_Iio, hlt, fun u ⟨hu1, hu2⟩ ↦ ⟨hu2.1, hu1⟩⟩
    exact (((hlift_cont b hb k t₀ ⟨ht₀.1,
      hlt.le⟩).mono Set.Ico_subset_Icc_self).mono_of_mem_nhdsWithin
      hnhds).congr_of_eventuallyEq
      (Filter.eventually_of_mem hnhds fun u hu ↦ hz_eq_lift hb ⟨hu.1, hu.2.le⟩ k)
      (hz_eq_lift hb ⟨ht₀.1, hlt.le⟩ k)
  have hz_inj : ∀ t ∈ Set.Ico (0 : ℝ) 1, Function.Injective (fun k ↦ z k t) := fun t ht ↦ by
    rw [show (fun k ↦ z k t) = (fun k ↦ lift (mid t) (hmid_mem ht) k t) from
      funext fun k ↦ hz_apply ht k]
    exact hlift_inj (mid t) (hmid_mem ht) t ⟨ht.1, (hlt_mid ht).le⟩
  have hz_ns : ∀ t ∈ Set.Ico (0 : ℝ) 1, ∀ k : Fin N, z k t ∈ nonsingularSolutions F (φ t) :=
    fun t ht k ↦ hz_apply ht k ▸ hlift_ns (mid t) (hmid_mem ht) t ⟨ht.1, (hlt_mid ht).le⟩ k
  have hz_rng : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      Set.range (fun k ↦ z k t) = nonsingularSolutions F (φ t) := fun t ht ↦ by
    rw [show (fun k ↦ z k t) = (fun k ↦ lift (mid t) (hmid_mem ht) k t) from
      funext fun k ↦ hz_apply ht k]
    exact hlift_rng (mid t) (hmid_mem ht) t ⟨ht.1, (hlt_mid ht).le⟩
  refine ⟨z, hz_cont, hz_inj, hz_ns, hz_rng, fun hφ_tendsto zStar hzStar ↦ ?_⟩
  obtain ⟨s, Uq, _, hUq_open, hφ1_Uq, _, _, hs_self, hs_cont, _, hs_ns, _⟩ :=
    exists_local_implicit_sheet F hzStar
  obtain ⟨ε, hε_pos, hε_sub⟩ :=
    Metric.mem_nhdsWithin_iff.1 (hφ_tendsto (hUq_open.mem_nhds hφ1_Uq))
  let t₀ : ℝ := max 0 (1 - ε / 2); have ht₀_lt : t₀ < 1 := max_lt zero_lt_one (by linarith)
  have hIco_sub_Uq : Set.MapsTo φ (Set.Ico t₀ 1) Uq := fun t ht ↦ hε_sub ⟨by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.2 ht.2)]
    linarith [ht.1, lt_of_lt_of_le (show 1 - ε < 1 - ε / 2 by linarith) (le_max_right 0 _)], ht.2⟩
  have hIco_sub_01 : Set.Ico t₀ 1 ⊆ Set.Ico (0 : ℝ) 1 := Set.Ico_subset_Ico_left (le_max_left _ _)
  let J := Set.Ico t₀ 1; let A (k : Fin N) : Set J := {t : J | z k t.1 = s (φ t.1)}
  have hA_closed (k : Fin N) : IsClosed (A k) :=
    isClosed_eq (continuousOn_iff_continuous_domRestrict.1 ((hz_cont k).mono hIco_sub_01))
      (continuousOn_iff_continuous_domRestrict.1
        (hs_cont.comp (hφ_cont.mono hIco_sub_01) hIco_sub_Uq))
  have hA_cov : ∀ t : J, ∃ k : Fin N, t ∈ A k := fun t ↦ by
    have hmem := hs_ns (φ t.1) (hIco_sub_Uq t.2); rwa [← hz_rng t.1 (hIco_sub_01 t.2)] at hmem
  obtain ⟨k₀, hk₀⟩ := hA_cov ⟨t₀, Set.left_mem_Ico.2 ht₀_lt⟩
  have hA_open : IsOpen (A k₀) := by
    rw [← isClosed_compl_iff]
    have heq : (A k₀)ᶜ = ⋃ (k : Fin N) (_ : k ≠ k₀), A k := Set.ext fun t ↦ by
      simp only [Set.mem_compl_iff, Set.mem_iUnion, exists_prop]
      exact ⟨fun hnot ↦ let ⟨k, hk⟩ := hA_cov t; ⟨k, fun h ↦ hnot (h ▸ hk), hk⟩,
        fun ⟨k, hne, hk⟩ h0 ↦ hne (hz_inj t.1 (hIco_sub_01 t.2) (hk.trans h0.symm))⟩
    rw [heq]; exact isClosed_iUnion_of_finite fun k ↦ isClosed_iUnion_of_finite fun _ ↦ hA_closed k
  have _ : ConnectedSpace J :=
    Subtype.connectedSpace ⟨⟨t₀, Set.left_mem_Ico.2 ht₀_lt⟩, isPreconnected_Ico⟩
  have hA_univ : A k₀ = Set.univ :=
    IsClopen.eq_univ ⟨hA_closed k₀, hA_open⟩ ⟨⟨t₀, Set.left_mem_Ico.2 ht₀_lt⟩, hk₀⟩
  refine ⟨k₀, ?_⟩
  have hs_tendsto : Tendsto (s ∘ φ) (𝓝[<] (1 : ℝ)) (𝓝 zStar) :=
    hs_self ▸ (hs_cont.continuousAt (hUq_open.mem_nhds hφ1_Uq)).tendsto.comp hφ_tendsto
  exact hs_tendsto.congr' (Filter.eventually_of_mem (Ioo_mem_nhdsLT ht₀_lt) fun t ht ↦
    (show (⟨t, ⟨ht.1.le, ht.2⟩⟩ : J) ∈ A k₀ from hA_univ.symm ▸ trivial).symm)

/-! ### Non-Degenerate Concrete Witness (`F(z; q) = z^2 - q`) -/

/-- Non-degenerate witness on `F(z; q) = z^2 - q` (`n = 1, m = 1`): for every `q ≠ 0` there are
exactly `2` nonsingular solutions, while for `q = 0` there are `0`, so `N = 2` and `Y = {0}`. -/
theorem quadraticParam_witness :
    let F : Fin 1 → MvPolynomial (Fin 1 ⊕ Fin 1) ℂ :=
      fun _ ↦ MvPolynomial.X (Sum.inl 0) ^ 2 - MvPolynomial.X (Sum.inr 0)
    (∀ q : Fin 1 → ℂ, q 0 ≠ 0 → nonsingularSolCount F q = 2) ∧
    nonsingularSolCount F 0 = 0 := by
  intro F
  have heval (z q : Fin 1 → ℂ) : evalPolySys F z q = 0 ↔ z 0 ^ 2 = q 0 := by
    simp [F, evalPolySys_def, funext_iff, sub_eq_zero]
  have hdet (z q : Fin 1 → ℂ) : (jacobianZ F z q).det = 2 * z 0 := by
    rw [Matrix.det_fin_one, jacobianZ_apply]; simp [F, MvPolynomial.pderiv_X]
  refine ⟨fun q hq ↦ ?_, ?_⟩
  · have hdeg : (Polynomial.X ^ 2 - Polynomial.C (q 0) : Polynomial ℂ).degree ≠ 0 := by
      rw [Polynomial.degree_X_pow_sub_C (by norm_num : 0 < 2)]; decide
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root (Polynomial.X ^ 2 - Polynomial.C (q 0)) hdeg
    have hr_sq : r ^ 2 = q 0 := by simpa [Polynomial.IsRoot.def, sub_eq_zero] using hr
    have hr_ne : r ≠ 0 := fun h0 ↦ hq (by rw [← hr_sq, h0]; ring)
    have hset : nonsingularSolutions F q = {fun _ ↦ r, fun _ ↦ -r} := Set.ext fun z ↦ by
      simp only [mem_nonsingularSolutions_iff, heval, hdet, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      refine ⟨fun ⟨hz_sq, _⟩ ↦ ?_, fun h ↦ h.elim (fun h ↦ h ▸ ⟨hr_sq,
        mul_ne_zero (by norm_num) hr_ne⟩)
        (fun h ↦ h ▸ ⟨by ring_nf; exact hr_sq, mul_ne_zero (by norm_num) (neg_ne_zero.2 hr_ne)⟩)⟩
      rcases mul_eq_zero.1 (show (z 0 - r) * (z 0 + r) = 0 by linear_combination hz_sq - hr_sq) with
        h1 | h2
      · left; ext i; fin_cases i; exact sub_eq_zero.1 h1
      · right; ext i; fin_cases i; exact eq_neg_of_add_eq_zero_left h2
    rw [nonsingularSolCount_def, hset, Set.ncard_pair]
    intro heq; exact hr_ne (by simpa using (show (2 : ℂ) * r =
      0 by linear_combination congrFun heq 0))
  · have hset : nonsingularSolutions F 0 = ∅ := Set.ext fun z ↦ by
      simp only [mem_nonsingularSolutions_iff, heval, hdet, Pi.zero_apply,
        Set.mem_empty_iff_false, iff_false, not_and, not_not]
      intro hz_sq; simp [sq_eq_zero_iff.1 hz_sq]
    simp [nonsingularSolCount_def, hset]

end Papers.arxiv_1008_3596
