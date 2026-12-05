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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_1012_5836.ConcreteModels
public import Papers.arxiv_1012_5836.Model

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Papers.arxiv_1012_5836.JacobianNonsingularity
import Papers.arxiv_1012_5836.ProfitsAndDerivatives

/-!
# Nonlinear Preconditioning and Vanishing Profit Derivatives

Formalization of Sections 3.1–3.2 of Morrow and Skerlos (`arXiv:1012.5836v1`,
`extendednummethods.tex`, lines 57–123): nonlinear preconditioning and exact radial Newton
convergence basin for $F(x) = x / (1 + \|x\|_2^2)$, explicit profit-derivative formulas and uniform
vanishing under linear simple Logit (`EX:LogitProfitsVanish`), and the repaired `LambdaVanishes`
lemmas under `HasDominatedVanishingLambda`.

## Main declarations
- `Papers.arxiv_1012_5836.simplePrecondExample`, `simplePrecondOp`, `simplePrecondFDeriv`,
  `simpleNewtonMap`, `isUnit_simplePrecondOp`, `simplePrecondExample_eq_zero_iff`,
  `newtonStep_preconditioned_id_eq_zero`, `norm_simplePrecondExample`,
  `tendsto_norm_simplePrecondExample_atTop`, `not_isBounded_sublevel_simplePrecondExample`,
  `hasFDerivAt_simplePrecondExample`, `fderiv_simplePrecondExample_self`,
  `no_newtonStep_simplePrecondExample_of_norm_eq_one`, `newtonStep_simplePrecondExample_iff`,
  `norm_simpleNewtonMap`, `norm_simpleNewtonMap_lt_iff`, `simpleNewtonMap_eq_neg_of_norm_eq`,
  `tendsto_norm_simpleNewtonMap_iterate_atTop`,
  `exists_newtonSeq_simplePrecondExample_tendsto_zero_iff`:
  nonlinear preconditioning and radial Newton convergence characterization (`EX:SimpleExample`).
- `Papers.arxiv_1012_5836.linearSimpleLogitModel`,
  `linearSimpleLogitModel_isMixedLogitUtility`, `linearSimpleLogitModel_hasStrictlyNegUtilityDeriv`,
  `linearSimpleLogitModel_hasLeibnizRuleCondition`,
  `linearSimpleLogitModel_hasVanishingProfitsTail`,
  `partialDeriv_profit_linearSimpleLogitModel`, `profit_bounded_linearSimpleLogitModel`,
  `tendsto_partialDeriv_profit_linearSimpleLogitModel_zero`:
  linear simple Logit model and vanishing profit derivatives (`EX:LogitProfitsVanish`).
- `Papers.arxiv_1012_5836.MixedLogitModel.tendsto_mul_abs_lambdaDiag_zero_seq`,
  `MixedLogitModel.tendsto_mul_abs_lambdaDiag_zero`,
  `MixedLogitModel.tendsto_mul_abs_gammaMat_zero_seq`,
  `MixedLogitModel.tendsto_mul_abs_gammaMat_zero`,
  `MixedLogitModel.tendsto_combinedGrad_zero_of_linearGrowth`,
  `MixedLogitModel.tendsto_combinedGrad_update_zero`,
  `MixedLogitModel.tendsto_combinedGrad_zero_of_ςStar_ne_top`,
  `MixedLogitModel.tendsto_combinedGrad_zero_of_hasBoundedOmegaProducts`:
  repaired `LambdaVanishes` theorems under `HasDominatedVanishingLambda`.

## Source correspondence
- `extendednummethods.tex`, Section 3.1 (lines 57–72):
  `EX:SimpleExample`.
- `extendednummethods.tex`, Section 3.2 (lines 77–123):
  `EX:LogitProfitsVanish`, `LVA`, `LambdaVanishes`.

## Formalization Notes
- `extendednummethods.tex` (lines 97–118, Assumption `LVA` and
  Lemma `LambdaVanishes`): uniform $L^1$ boundedness of $p_k \psi_k(\theta, p_k)$ together with
  pointwise a.e. convergence to $0$ does not yield Dominated Convergence without an integrable
  dominating function (`HasDominatedVanishingLambda`); moreover, when $\varsigma_* = \infty$ and
  firms offer multiple products, $(D_k \hat{\pi}_{f(k)})(\vec{p}) \to 0$ as $p_k \to \infty$ holds
  when competitor prices in $\mathcal{J}_{f(k)}$ grow at most linearly in $p_k$ (for instance when
  $p_{-k}$ is held fixed) or under `HasBoundedOmegaProducts`.
-/

@[expose] public section

namespace Papers.arxiv_1012_5836

open Filter MeasureTheory Set
open scoped ENNReal Topology Matrix RealInnerProductSpace

/-! ### Section 3.1: Nonlinear Preconditioning and Radial Newton Basin (`EX:SimpleExample`) -/

section SimplePreconditioningExample

/-- Nonlinear map $F(x) = (1 + \|x\|_2^2)^{-1} x$ on `EuclideanSpace ℝ (Fin N)` illustrating poor
global Newton convergence vs. nonlinear preconditioning. -/
noncomputable def simplePrecondExample {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin N) :=
  (1 + ‖x‖ ^ 2)⁻¹ • x

lemma simplePrecondExample_def {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) :
    simplePrecondExample x = (1 + ‖x‖ ^ 2)⁻¹ • x := rfl

@[simp] lemma simplePrecondExample_zero {N : ℕ} :
    simplePrecondExample (0 : EuclideanSpace ℝ (Fin N)) = 0 := by
  simp [simplePrecondExample_def]

/-- Scalar-multiple linear preconditioner $A(x) = (1 + \|x\|_2^2)^{-1} I$ on
`EuclideanSpace ℝ (Fin N)`. -/
noncomputable def simplePrecondOp {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
  (1 + ‖x‖ ^ 2)⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N))

lemma simplePrecondOp_def {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) :
    simplePrecondOp x =
      (1 + ‖x‖ ^ 2)⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)) := rfl

@[simp] lemma simplePrecondOp_apply {N : ℕ} (x v : EuclideanSpace ℝ (Fin N)) :
    simplePrecondOp x v = (1 + ‖x‖ ^ 2)⁻¹ • v := rfl

/-- Preconditioned factorization $F(x) = A(x) f(x)$ with $f = \mathrm{id}$. -/
theorem simplePrecondExample_eq_op_apply {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) :
    simplePrecondExample x = simplePrecondOp x (id x) := rfl

/-- Nonsingularity of $A(x) = (1 + \|x\|_2^2)^{-1} I$ for every $x \in \mathbb{R}^N$. -/
theorem isUnit_simplePrecondOp {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) :
    IsUnit (simplePrecondOp x) := by
  have hpos : (1 : ℝ) + ‖x‖ ^ 2 ≠ 0 := by positivity
  refine ⟨⟨simplePrecondOp x, (1 + ‖x‖ ^ 2) • ContinuousLinearMap.id ℝ _, ?_, ?_⟩, rfl⟩ <;>
    ext v <;> simp [simplePrecondOp_def, smul_smul, inv_mul_cancel₀ hpos, mul_inv_cancel₀ hpos]

/-- Equivalence of solution sets: $F(x) = 0 \iff x = 0$. -/
@[simp] theorem simplePrecondExample_eq_zero_iff {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) :
    simplePrecondExample x = 0 ↔ x = 0 := by
  rw [simplePrecondExample_def, smul_eq_zero]
  exact or_iff_right (inv_ne_zero (by positivity))

/-- Newton's method applied to the preconditioned map $f(x) = x$ converges to $0$ in a single step
from every initial point $x_0 \in \mathbb{R}^N$. -/
theorem newtonStep_preconditioned_id_eq_zero {N : ℕ} (x₀ : EuclideanSpace ℝ (Fin N)) :
    fderiv ℝ (id : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) x₀ =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)) ∧
    (fderiv ℝ (id : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) x₀) (0 - x₀) = -id x₀ :=
  ⟨fderiv_id, by simp [fderiv_id]⟩

/-- Euclidean norm of $F(x)$: $\|F(x)\|_2 = \|x\|_2 / (1 + \|x\|_2^2)$. -/
theorem norm_simplePrecondExample {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) :
    ‖simplePrecondExample x‖ = ‖x‖ / (1 + ‖x‖ ^ 2) := by
  rw [simplePrecondExample_def, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_eq_div]

/-- $\|F(x)\|_2 \to 0$ as $\|x\|_2 \to \infty$. -/
theorem tendsto_norm_simplePrecondExample_atTop {N : ℕ} :
    Tendsto (fun x : EuclideanSpace ℝ (Fin N) ↦ ‖simplePrecondExample x‖)
      (comap norm atTop) (nhds 0) := by
  have h1d : Tendsto (fun r : ℝ ↦ r / (1 + r ^ 2)) atTop (nhds 0) := by
    refine squeeze_zero' (eventually_ge_atTop (0 : ℝ) |>.mono fun r hr ↦ by positivity)
      (eventually_gt_atTop (0 : ℝ) |>.mono fun r hr ↦ ?_) tendsto_inv_atTop_zero
    calc r / (1 + r ^ 2) ≤ r / r ^ 2 :=
          div_le_div_of_nonneg_left hr.le (sq_pos_of_pos hr) (by linarith)
      _ = r⁻¹ := by rw [sq, div_mul_eq_div_div, div_self hr.ne', one_div]
  exact (h1d.comp tendsto_comap).congr fun x ↦ (norm_simplePrecondExample x).symm

/-- For `N ≥ 1` and every `c > 0`, the sublevel set `{x | ‖F(x)‖₂ ≤ c}` is unbounded. -/
theorem not_isBounded_sublevel_simplePrecondExample {N : ℕ} [NeZero N] {c : ℝ} (hc : 0 < c) :
    ¬ Bornology.IsBounded {x : EuclideanSpace ℝ (Fin N) | ‖simplePrecondExample x‖ ≤ c} := by
  intro hb
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hb
  let t : ℝ := max (max R 0) c⁻¹ + 1
  have ht_pos : 0 < t := by positivity
  have hc_lt : c⁻¹ < t := lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)
  have hR_lt : R < t :=
    lt_of_le_of_lt ((le_max_left R 0).trans (le_max_left _ _)) (lt_add_one _)
  let e₀ : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (Pi.single 0 1)
  have he₀ : ‖e₀‖ = 1 := by
    have hsq : ‖e₀‖ ^ 2 = 1 := by simp [e₀]
    nlinarith [norm_nonneg e₀]
  let x : EuclideanSpace ℝ (Fin N) := t • e₀
  have hx_norm : ‖x‖ = t := by rw [norm_smul, Real.norm_of_nonneg ht_pos.le, he₀, mul_one]
  have hx_mem : ‖simplePrecondExample x‖ ≤ c := by
    rw [norm_simplePrecondExample, hx_norm]
    calc t / (1 + t ^ 2) ≤ t / t ^ 2 :=
          div_le_div_of_nonneg_left ht_pos.le (sq_pos_of_pos ht_pos) (by linarith)
      _ = t⁻¹ := by rw [sq, div_mul_eq_div_div, div_self ht_pos.ne', one_div]
      _ ≤ c := (inv_lt_comm₀ ht_pos hc).mpr hc_lt |>.le
  exact hR_lt.not_ge (hx_norm ▸ hR x hx_mem)

/-- Explicit Fréchet derivative operator of `simplePrecondExample` at `x`. -/
noncomputable def simplePrecondFDeriv {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
  (1 + ‖x‖ ^ 2)⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)) -
    (2 * ((1 + ‖x‖ ^ 2) ^ 2)⁻¹) • (innerSL ℝ x).smulRight x

lemma simplePrecondFDeriv_def {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) :
    simplePrecondFDeriv x =
      (1 + ‖x‖ ^ 2)⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)) -
        (2 * ((1 + ‖x‖ ^ 2) ^ 2)⁻¹) • (innerSL ℝ x).smulRight x := rfl

@[simp] lemma simplePrecondFDeriv_apply {N : ℕ} (x h : EuclideanSpace ℝ (Fin N)) :
    simplePrecondFDeriv x h =
      (1 + ‖x‖ ^ 2)⁻¹ • h - (2 * ((1 + ‖x‖ ^ 2) ^ 2)⁻¹ * ⟪x, h⟫) • x := by
  simp [simplePrecondFDeriv_def, smul_smul, mul_assoc]

/-- Exact Fréchet derivative of $F(x) = (1 + \|x\|_2^2)^{-1} x$ on `EuclideanSpace ℝ (Fin N)`. -/
theorem hasFDerivAt_simplePrecondExample {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) :
    HasFDerivAt simplePrecondExample (simplePrecondFDeriv x) x := by
  have hden_ne : (1 : ℝ) + ‖x‖ ^ 2 ≠ 0 := by positivity
  have hnsq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin N) ↦ 1 + ‖y‖ ^ 2) (2 • innerSL ℝ x) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_add 1
  have hinv : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin N) ↦ (1 + ‖y‖ ^ 2)⁻¹)
      (-(2 * ((1 + ‖x‖ ^ 2) ^ 2)⁻¹) • innerSL ℝ x) x := by
    refine (HasDerivAt.comp_hasFDerivAt x (hasDerivAt_inv hden_ne) hnsq).congr_fderiv ?_
    ext h; simp; ring
  refine (hinv.smul (hasFDerivAt_id x)).congr_fderiv ?_
  ext h i
  simp [simplePrecondFDeriv_apply, sub_eq_add_neg, mul_assoc]

/-- Evaluation of `fderiv ℝ simplePrecondExample x`. -/
theorem fderiv_simplePrecondExample {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) :
    fderiv ℝ simplePrecondExample x = simplePrecondFDeriv x :=
  (hasFDerivAt_simplePrecondExample x).fderiv

/-- Radial action `(DF(x)) x = ((1 - ‖x‖^2) / (1 + ‖x‖^2)^2) • x`. -/
theorem fderiv_simplePrecondExample_self {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) :
    (fderiv ℝ simplePrecondExample x) x = ((1 - ‖x‖ ^ 2) / (1 + ‖x‖ ^ 2) ^ 2) • x := by
  rw [fderiv_simplePrecondExample, simplePrecondFDeriv_apply, real_inner_self_eq_norm_sq]
  have hpos : (1 : ℝ) + ‖x‖ ^ 2 ≠ 0 := by positivity
  ext i; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp [hpos]; ring

/-- On the unit sphere `‖x‖ = 1`, `DF(x)` annihilates `x` and the Newton linear system
`DF(x) s = -F(x)` has no solution. -/
theorem no_newtonStep_simplePrecondExample_of_norm_eq_one {N : ℕ} {x : EuclideanSpace ℝ (Fin N)}
    (hx : ‖x‖ = 1) :
    (fderiv ℝ simplePrecondExample x) x = 0 ∧
    ¬ ∃ s : EuclideanSpace ℝ (Fin N),
      (fderiv ℝ simplePrecondExample x) s = -simplePrecondExample x := by
  refine ⟨by rw [fderiv_simplePrecondExample_self, hx, one_pow, sub_self, zero_div, zero_smul], ?_⟩
  rintro ⟨s, hs⟩
  have hlhs : ⟪x, (fderiv ℝ simplePrecondExample x) s⟫ = 0 := by
    rw [fderiv_simplePrecondExample, simplePrecondFDeriv_apply, inner_sub_right,
      real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hx]
    norm_num
  have hrhs : ⟪x, -simplePrecondExample x⟫ = -(1 / 2 : ℝ) := by
    rw [simplePrecondExample_def, inner_neg_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hx]
    norm_num
  rw [hs] at hlhs; linarith

/-- Explicit radial Newton iteration map $x_+ = -(2 \|x\|_2^2 / (1 - \|x\|_2^2)) x$ for
`simplePrecondExample`. -/
noncomputable def simpleNewtonMap {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin N) :=
  -(2 * ‖x‖ ^ 2 / (1 - ‖x‖ ^ 2)) • x

lemma simpleNewtonMap_def {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) :
    simpleNewtonMap x = -(2 * ‖x‖ ^ 2 / (1 - ‖x‖ ^ 2)) • x := rfl

private noncomputable def simplePrecondFDerivInv {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
  (1 + ‖x‖ ^ 2) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)) +
    (2 * (1 + ‖x‖ ^ 2) / (1 - ‖x‖ ^ 2)) • (innerSL ℝ x).smulRight x

private lemma simplePrecondFDeriv_comp_inv {N : ℕ} {x : EuclideanSpace ℝ (Fin N)}
    (hx : ‖x‖ ≠ 1) :
    simplePrecondFDeriv x ∘L simplePrecondFDerivInv x = ContinuousLinearMap.id ℝ _ ∧
    simplePrecondFDerivInv x ∘L simplePrecondFDeriv x = ContinuousLinearMap.id ℝ _ := by
  have h1p : (1 : ℝ) + ‖x‖ ^ 2 ≠ 0 := by positivity
  have h1m : (1 : ℝ) - ‖x‖ ^ 2 ≠ 0 := by
    intro h0; apply hx
    have hsq : ‖x‖ ^ 2 = 1 ^ 2 := by linarith
    exact (sq_eq_sq₀ (norm_nonneg x) zero_le_one).mp hsq
  constructor <;> ext v i
  · have hinn : ⟪x, simplePrecondFDerivInv x v⟫ =
        ((1 + ‖x‖ ^ 2) ^ 2 / (1 - ‖x‖ ^ 2)) * ⟪x, v⟫ := by
      simp only [simplePrecondFDerivInv, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
        Pi.smul_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
        innerSL_apply_apply, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [h1m]; ring
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      simplePrecondFDeriv_apply, hinn]
    simp only [simplePrecondFDerivInv, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
      Pi.smul_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
      innerSL_apply_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [h1p, h1m]; ring
  · have hinn : ⟪x, simplePrecondFDeriv x v⟫ =
        ((1 - ‖x‖ ^ 2) / (1 + ‖x‖ ^ 2) ^ 2) * ⟪x, v⟫ := by
      rw [simplePrecondFDeriv_apply, inner_sub_right, real_inner_smul_right,
        real_inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [h1p]; ring
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      simplePrecondFDerivInv, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, hinn]
    rw [simplePrecondFDeriv_apply]
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [h1p, h1m]; ring

/-- Off the unit sphere (`‖x‖ ≠ 1`), `fderiv ℝ simplePrecondExample x` is invertible and the unique
Newton update `x + s` solving `DF(x) s = -F(x)` equals `simpleNewtonMap x`. -/
theorem newtonStep_simplePrecondExample_iff {N : ℕ} {x s : EuclideanSpace ℝ (Fin N)}
    (hx : ‖x‖ ≠ 1) :
    IsUnit (fderiv ℝ simplePrecondExample x) ∧
    ((fderiv ℝ simplePrecondExample x) s = -simplePrecondExample x ↔
      x + s = simpleNewtonMap x) := by
  obtain ⟨hcomp1, hcomp2⟩ := simplePrecondFDeriv_comp_inv hx
  rw [fderiv_simplePrecondExample]
  have hunit : IsUnit (simplePrecondFDeriv x) :=
    ⟨⟨simplePrecondFDeriv x, simplePrecondFDerivInv x, hcomp1, hcomp2⟩, rfl⟩
  have h1p : (1 : ℝ) + ‖x‖ ^ 2 ≠ 0 := by positivity
  have h1m : (1 : ℝ) - ‖x‖ ^ 2 ≠ 0 := fun h0 ↦
    hx ((sq_eq_sq₀ (norm_nonneg x) zero_le_one).mp (by linarith))
  have hstep : simplePrecondFDeriv x (simpleNewtonMap x - x) = -simplePrecondExample x := by
    have hsmul : simpleNewtonMap x - x = -((1 + ‖x‖ ^ 2) / (1 - ‖x‖ ^ 2)) • x := by
      ext i; simp only [simpleNewtonMap_def, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp [h1m]; ring
    rw [hsmul, map_smul, ← fderiv_simplePrecondExample,
      fderiv_simplePrecondExample_self, smul_smul, simplePrecondExample_def]
    ext i; simp only [PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [h1p, h1m]
  refine ⟨hunit, ⟨fun hs ↦ ?_, fun hxs ↦ ?_⟩⟩
  · have hinj : s = simpleNewtonMap x - x := by
      have h := congrArg (simplePrecondFDerivInv x) (hs.trans hstep.symm)
      rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply, hcomp2] at h
      simpa using h
    rw [hinj, add_sub_cancel]
  · rw [show s = simpleNewtonMap x - x by rw [← hxs, add_sub_cancel_left], hstep]

/-- Norm of `simpleNewtonMap x`: `‖simpleNewtonMap x‖ = 2 * ‖x‖ ^ 3 / |1 - ‖x‖ ^ 2|`. -/
theorem norm_simpleNewtonMap {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) :
    ‖simpleNewtonMap x‖ = 2 * ‖x‖ ^ 3 / |1 - ‖x‖ ^ 2| := by
  rw [simpleNewtonMap_def, norm_smul, Real.norm_eq_abs, abs_neg, abs_div,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * ‖x‖ ^ 2)]
  ring

/-- For `x ≠ 0` and `‖x‖ ≠ 1`, a Newton step strictly decreases the Euclidean norm if and only if
`‖x‖ < 1 / √3`. -/
theorem norm_simpleNewtonMap_lt_iff {N : ℕ} {x : EuclideanSpace ℝ (Fin N)}
    (hx0 : x ≠ 0) (hx1 : ‖x‖ ≠ 1) :
    ‖simpleNewtonMap x‖ < ‖x‖ ↔ ‖x‖ < 1 / Real.sqrt 3 := by
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have h1m : 1 - ‖x‖ ^ 2 ≠ 0 := fun h0 ↦
    hx1 ((sq_eq_sq₀ (norm_nonneg x) zero_le_one).mp (by linarith))
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq_iff : ‖x‖ < 1 / Real.sqrt 3 ↔ 3 * ‖x‖ ^ 2 < 1 := by
    rw [lt_div_iff₀ hsqrt3_pos, ← sq_lt_sq₀ (by positivity) zero_le_one, mul_pow,
      Real.sq_sqrt (by norm_num)]; ring_nf
  rw [norm_simpleNewtonMap, hsq_iff, div_lt_iff₀ (abs_pos.mpr h1m)]
  rcases lt_or_gt_of_ne hx1 with hlt | hgt
  · have h1m_pos : 0 < 1 - ‖x‖ ^ 2 := by nlinarith
    rw [abs_of_pos h1m_pos]
    constructor <;> intro h
    · nlinarith [hpos]
    · calc 2 * ‖x‖ ^ 3 = (2 * ‖x‖ ^ 2) * ‖x‖ := by ring
        _ < (1 - ‖x‖ ^ 2) * ‖x‖ := mul_lt_mul_of_pos_right (by linarith) hpos
        _ = ‖x‖ * (1 - ‖x‖ ^ 2) := mul_comm _ _
  · have h1m_neg : 1 - ‖x‖ ^ 2 < 0 := by nlinarith
    rw [abs_of_neg h1m_neg]
    constructor <;> intro h <;> nlinarith [sq_nonneg (‖x‖ - 1)]

/-- Period-2 oscillation on the boundary sphere `‖x₀‖ = 1 / √3`: `simpleNewtonMap x₀ = -x₀` and
`(simpleNewtonMap^[2]) x₀ = x₀`. -/
theorem simpleNewtonMap_eq_neg_of_norm_eq {N : ℕ} {x₀ : EuclideanSpace ℝ (Fin N)}
    (hx₀ : ‖x₀‖ = 1 / Real.sqrt 3) :
    simpleNewtonMap x₀ = -x₀ ∧ (simpleNewtonMap^[2]) x₀ = x₀ := by
  have hsq : ‖x₀‖ ^ 2 = 1 / 3 := by
    rw [hx₀, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have h1 : simpleNewtonMap x₀ = -x₀ := by
    rw [simpleNewtonMap_def, hsq]
    norm_num
  refine ⟨h1, ?_⟩
  simp [Function.iterate_succ_apply', h1, simpleNewtonMap_def, norm_neg, hsq]
  norm_num

/-- Outside the unit ball (`1 < ‖x₀‖`), `simpleNewtonMap` is nonsingular at every step and its
iterates diverge to infinity with `2 ^ n * ‖x₀‖ ≤ ‖(simpleNewtonMap^[n]) x₀‖`. -/
theorem tendsto_norm_simpleNewtonMap_iterate_atTop {N : ℕ} {x₀ : EuclideanSpace ℝ (Fin N)}
    (hx₀ : 1 < ‖x₀‖) :
    (∀ n, 1 < ‖(simpleNewtonMap^[n]) x₀‖) ∧
    Tendsto (fun n : ℕ ↦ ‖(simpleNewtonMap^[n]) x₀‖) atTop atTop := by
  have hbound : ∀ n : ℕ, (2 : ℝ) ^ n * ‖x₀‖ ≤ ‖(simpleNewtonMap^[n]) x₀‖ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hn1 : 1 < ‖(simpleNewtonMap^[n]) x₀‖ :=
        lt_of_lt_of_le (by nlinarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := n)]) ih
      rw [Function.iterate_succ_apply', norm_simpleNewtonMap]
      set r := ‖(simpleNewtonMap^[n]) x₀‖
      have hr_gt : 1 < r := hn1
      have hr_sq : 1 < r ^ 2 := by nlinarith
      have habs : |1 - r ^ 2| = r ^ 2 - 1 := by rw [abs_of_neg (sub_neg.mpr hr_sq)]; ring
      rw [habs, pow_succ', mul_assoc]
      calc 2 * (2 ^ n * ‖x₀‖) ≤ 2 * r := by linarith
        _ ≤ 2 * r ^ 3 / (r ^ 2 - 1) := by
          rw [le_div_iff₀ (by linarith)]; nlinarith [sq_nonneg (r - 1), hr_gt]
  refine ⟨fun n ↦ lt_of_lt_of_le
      (by nlinarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := n)]) (hbound n), ?_⟩
  exact tendsto_atTop_mono hbound
    ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).atTop_mul_const (by linarith))

/-- Exact global Newton convergence characterization for `simplePrecondExample`: a sequence of
Newton steps starting from `x₀` exists and converges to `0` if and only if `‖x₀‖ < 1 / √3`. -/
theorem exists_newtonSeq_simplePrecondExample_tendsto_zero_iff {N : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin N)) :
    (∃ x : ℕ → EuclideanSpace ℝ (Fin N),
      x 0 = x₀ ∧
      (∀ n, (fderiv ℝ simplePrecondExample (x n)) (x (n + 1) - x n) =
        -simplePrecondExample (x n)) ∧
      Tendsto x atTop (nhds 0)) ↔
    ‖x₀‖ < 1 / Real.sqrt 3 := by
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hinv_lt_one : 1 / Real.sqrt 3 < 1 := by
    rw [div_lt_one hsqrt3_pos]
    exact (Real.lt_sqrt zero_le_one).mpr (by norm_num)
  constructor
  · rintro ⟨x, rfl, hstep, htend⟩
    by_contra hge
    have hge' : 1 / Real.sqrt 3 ≤ ‖x 0‖ := not_lt.mp hge
    have hall : ∀ n, 1 / Real.sqrt 3 ≤ ‖x n‖ := by
      intro n
      induction n with
      | zero => exact hge'
      | succ n ih =>
        have hne1 : ‖x n‖ ≠ 1 := fun h1 ↦
          (no_newtonStep_simplePrecondExample_of_norm_eq_one h1).2 ⟨x (n + 1) - x n, hstep n⟩
        have hupd : x (n + 1) = simpleNewtonMap (x n) := by
          have h := (newtonStep_simplePrecondExample_iff hne1).2.mp (hstep n)
          simpa using h
        rw [hupd]
        have hxn_pos : 0 < ‖x n‖ := lt_of_lt_of_le (div_pos zero_lt_one hsqrt3_pos) ih
        have hnot_lt : ¬ ‖simpleNewtonMap (x n)‖ < ‖x n‖ := by
          rw [norm_simpleNewtonMap_lt_iff (norm_pos_iff.mp hxn_pos) hne1]; exact not_lt.mpr ih
        exact ih.trans (not_lt.mp hnot_lt)
    have hlim_norm : Tendsto (fun n ↦ ‖x n‖) atTop (nhds 0) := by
      simpa using htend.norm
    have hle0 : 1 / Real.sqrt 3 ≤ 0 :=
      ge_of_tendsto hlim_norm (Eventually.of_forall hall)
    linarith [div_pos zero_lt_one hsqrt3_pos]
  · intro hlt
    refine ⟨fun n ↦ (simpleNewtonMap^[n]) x₀, rfl, ?_, ?_⟩
    · have hq_lt : 2 * ‖x₀‖ ^ 2 / (1 - ‖x₀‖ ^ 2) < 1 := by
        have h3 : 3 * ‖x₀‖ ^ 2 < 1 := by
          have h1 : ‖x₀‖ * Real.sqrt 3 < 1 := (lt_div_iff₀ hsqrt3_pos).mp hlt
          have h2 : (‖x₀‖ * Real.sqrt 3) ^ 2 < 1 ^ 2 :=
            sq_lt_sq₀ (by positivity) zero_le_one |>.mpr h1
          rw [mul_pow, Real.sq_sqrt (by norm_num)] at h2; linarith
        rw [div_lt_one (by linarith)]; linarith
      have hle_init : ∀ n, ‖(simpleNewtonMap^[n]) x₀‖ ≤ ‖x₀‖ := by
        intro n
        induction n with
        | zero => exact le_rfl
        | succ n ih =>
          rw [Function.iterate_succ_apply', norm_simpleNewtonMap]
          have hlt1 : ‖(simpleNewtonMap^[n]) x₀‖ < 1 := ih.trans_lt (hlt.trans hinv_lt_one)
          have h1m_pos : 0 < 1 - ‖(simpleNewtonMap^[n]) x₀‖ ^ 2 := by
            nlinarith [norm_nonneg ((simpleNewtonMap^[n]) x₀)]
          rw [abs_of_pos h1m_pos]
          have h3 : 3 * ‖(simpleNewtonMap^[n]) x₀‖ ^ 2 ≤ 1 := by
            have h1m0_pos : 0 < 1 - ‖x₀‖ ^ 2 := by
              have h1m0 : ‖x₀‖ ^ 2 < 1 := by
                have := sq_lt_sq₀ (norm_nonneg _) zero_le_one |>.mpr (hlt.trans hinv_lt_one)
                simpa using this
              linarith
            have h30 : 3 * ‖x₀‖ ^ 2 < 1 := by linarith [(div_lt_one h1m0_pos).mp hq_lt]
            have hsq : ‖(simpleNewtonMap^[n]) x₀‖ ^ 2 ≤ ‖x₀‖ ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) ih 2
            linarith
          have hle_self : 2 * ‖(simpleNewtonMap^[n]) x₀‖ ^ 3 /
              (1 - ‖(simpleNewtonMap^[n]) x₀‖ ^ 2) ≤ ‖(simpleNewtonMap^[n]) x₀‖ := by
            rw [div_le_iff₀ h1m_pos]
            nlinarith [norm_nonneg ((simpleNewtonMap^[n]) x₀)]
          exact hle_self.trans ih
      intro n
      have hne1 : ‖(simpleNewtonMap^[n]) x₀‖ ≠ 1 :=
        ((hle_init n).trans_lt (hlt.trans hinv_lt_one)).ne
      exact (newtonStep_simplePrecondExample_iff hne1).2.mpr (by
        change (simpleNewtonMap^[n]) x₀ +
          ((simpleNewtonMap^[n + 1]) x₀ - (simpleNewtonMap^[n]) x₀) =
          simpleNewtonMap ((simpleNewtonMap^[n]) x₀)
        rw [Function.iterate_succ_apply', add_sub_cancel])
    · set q : ℝ := 2 * ‖x₀‖ ^ 2 / (1 - ‖x₀‖ ^ 2)
      have h3 : 3 * ‖x₀‖ ^ 2 < 1 := by
        have h1 : ‖x₀‖ * Real.sqrt 3 < 1 := (lt_div_iff₀ hsqrt3_pos).mp hlt
        have h2 := (sq_lt_sq₀ (by positivity) zero_le_one).mpr h1
        rw [mul_pow, Real.sq_sqrt (by norm_num)] at h2; linarith
      have h1m0 : 0 < 1 - ‖x₀‖ ^ 2 := by linarith [sq_nonneg ‖x₀‖]
      have hq0 : 0 ≤ q := div_nonneg (by positivity) h1m0.le
      have hq1 : q < 1 := (div_lt_one h1m0).mpr (by linarith)
      have hgeom : ∀ n, ‖(simpleNewtonMap^[n]) x₀‖ ≤ q ^ n * ‖x₀‖ := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          have hle_x0 : ‖(simpleNewtonMap^[n]) x₀‖ ≤ ‖x₀‖ :=
            ih.trans (mul_le_of_le_one_left (norm_nonneg x₀) (pow_le_one₀ hq0 hq1.le))
          have hr_sq : ‖(simpleNewtonMap^[n]) x₀‖ ^ 2 ≤ ‖x₀‖ ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hle_x0 2
          have h1mr : 0 < 1 - ‖(simpleNewtonMap^[n]) x₀‖ ^ 2 := by linarith
          have hratio : 2 * ‖(simpleNewtonMap^[n]) x₀‖ ^ 2 /
              (1 - ‖(simpleNewtonMap^[n]) x₀‖ ^ 2) ≤ q := by
            dsimp [q]; rw [div_le_div_iff₀ h1mr h1m0]; nlinarith
          rw [Function.iterate_succ_apply', norm_simpleNewtonMap, abs_of_pos h1mr]
          calc 2 * ‖(simpleNewtonMap^[n]) x₀‖ ^ 3 / (1 - ‖(simpleNewtonMap^[n]) x₀‖ ^ 2)
              = (2 * ‖(simpleNewtonMap^[n]) x₀‖ ^ 2 / (1 - ‖(simpleNewtonMap^[n]) x₀‖ ^ 2)) *
                  ‖(simpleNewtonMap^[n]) x₀‖ := by ring
            _ ≤ q * (q ^ n * ‖x₀‖) :=
                mul_le_mul hratio ih (norm_nonneg _) hq0
            _ = q ^ (n + 1) * ‖x₀‖ := by rw [pow_succ', mul_assoc]
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) hgeom ?_
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const ‖x₀‖

end SimplePreconditioningExample

/-! ### Section 3.2: Vanishing Profit Derivatives (`EX:LogitProfitsVanish`, `LambdaVanishes`) -/

section LinearSimpleLogitAndVanishingDerivatives

/-- Simple logit Bertrand pricing model with linear price utility `w_j(p) = -α * p`,
product-specific intercepts `v : Fin J → ℝ`, outside-good valuation `ϑ : ℝ`, and infinite
reservation price `ς = ⊤`. -/
noncomputable def linearSimpleLogitModel {J F : ℕ} (firm : Fin J → Fin F) (cost : Fin J → ℝ)
    (hcost : ∀ j, 0 ≤ cost j) (α : ℝ) (v : Fin J → ℝ) (ϑ : ℝ) : MixedLogitModel Unit J F :=
  simpleLogitModel firm cost hcost (fun _ p ↦ -α * p) v ϑ ⊤ bot_lt_top

lemma linearSimpleLogitModel_def {J F : ℕ} (firm : Fin J → Fin F) (cost : Fin J → ℝ)
    (hcost : ∀ j, 0 ≤ cost j) (α : ℝ) (v : Fin J → ℝ) (ϑ : ℝ) :
    linearSimpleLogitModel firm cost hcost α v ϑ =
      simpleLogitModel firm cost hcost (fun _ p ↦ -α * p) v ϑ ⊤ bot_lt_top := rfl

@[simp] lemma linearSimpleLogitModel_ςStar {J F : ℕ} (firm : Fin J → Fin F) (cost : Fin J → ℝ)
    (hcost : ∀ j, 0 ≤ cost j) (α : ℝ) (v : Fin J → ℝ) (ϑ : ℝ) :
    (linearSimpleLogitModel firm cost hcost α v ϑ).ςStar = ⊤ := by
  simp [linearSimpleLogitModel_def]

lemma mem_priceDomain_linearSimpleLogitModel_iff {J F : ℕ} {firm : Fin J → Fin F}
    {cost : Fin J → ℝ} {hcost : ∀ j, 0 ≤ cost j} {α : ℝ} {v : Fin J → ℝ} {ϑ : ℝ}
    {p : Fin J → ℝ} :
    p ∈ (linearSimpleLogitModel firm cost hcost α v ϑ).priceDomain ↔ ∀ j, 0 < p j := by
  simp [MixedLogitModel.mem_priceDomain_iff, linearSimpleLogitModel_def, ENNReal.ofReal_lt_top]

private lemma linearSimpleLogitModel_deriv {α : ℝ} (p : ℝ) :
    deriv (fun x : ℝ ↦ -α * x) p = -α := by
  simp

private lemma linearSimpleLogitModel_expUtil {J F : ℕ} (firm : Fin J → Fin F) (cost : Fin J → ℝ)
    (hcost : ∀ j, 0 ≤ cost j) (α : ℝ) (v : Fin J → ℝ) (ϑ : ℝ) (j : Fin J) (θ : Unit) (q : ℝ) :
    (linearSimpleLogitModel firm cost hcost α v ϑ).expUtil j θ q = Real.exp (-α * q + v j) := by
  rw [(linearSimpleLogitModel firm cost hcost α v ϑ).expUtil_of_lt
    (by simp [linearSimpleLogitModel_def, ENNReal.ofReal_lt_top])]
  simp [linearSimpleLogitModel_def]

/-- For `α > 0`, `linearSimpleLogitModel` satisfies `IsMixedLogitUtility`. -/
theorem linearSimpleLogitModel_isMixedLogitUtility {J F : ℕ} {firm : Fin J → Fin F}
    {cost : Fin J → ℝ} {hcost : ∀ j, 0 ≤ cost j} {α : ℝ} (hα : 0 < α)
    (v : Fin J → ℝ) (ϑ : ℝ) :
    (linearSimpleLogitModel firm cost hcost α v ϑ).IsMixedLogitUtility := by
  refine ⟨fun r ↦ ?_, fun j ↦ ⟨fun _ ↦ (measurable_of_finite _).aestronglyMeasurable,
    Eventually.of_forall fun _ ↦ ?_⟩⟩
  · rw [show (linearSimpleLogitModel firm cost hcost α v ϑ).activeSet r = Set.univ by
      ext _; simp [linearSimpleLogitModel_def, ENNReal.ofReal_lt_top]]
    exact MeasurableSet.univ
  · refine ⟨(contDiff_const.mul contDiff_id).contDiffOn,
      fun x _ y _ hxy ↦ by simp only [linearSimpleLogitModel_def, simpleLogitModel_w]; nlinarith,
      fun _ ↦ tendsto_atBot.mpr fun b ↦ eventually_atTop.mpr ⟨-b / α, fun p hp ↦ ?_⟩,
      fun hne ↦ absurd (by simp [linearSimpleLogitModel_def]) hne⟩
    simp only [linearSimpleLogitModel_def, simpleLogitModel_w]
    have hmul : -b ≤ p * α := (div_le_iff₀ hα).mp hp
    linarith

/-- For `α > 0`, `linearSimpleLogitModel` satisfies `HasStrictlyNegUtilityDeriv`. -/
theorem linearSimpleLogitModel_hasStrictlyNegUtilityDeriv {J F : ℕ} {firm : Fin J → Fin F}
    {cost : Fin J → ℝ} {hcost : ∀ j, 0 ≤ cost j} {α : ℝ} (hα : 0 < α)
    (v : Fin J → ℝ) (ϑ : ℝ) :
    (linearSimpleLogitModel firm cost hcost α v ϑ).HasStrictlyNegUtilityDeriv := by
  intro j; refine Eventually.of_forall fun _ p _ _ ↦ ?_
  change deriv (fun x : ℝ ↦ -α * x) p < 0
  rw [linearSimpleLogitModel_deriv]; linarith

/-- For `α > 0`, `linearSimpleLogitModel` satisfies `HasLeibnizRuleCondition`. -/
theorem linearSimpleLogitModel_hasLeibnizRuleCondition {J F : ℕ} {firm : Fin J → Fin F}
    {cost : Fin J → ℝ} {hcost : ∀ j, 0 ≤ cost j} {α : ℝ} (hα : 0 < α)
    (v : Fin J → ℝ) (ϑ : ℝ) :
    (linearSimpleLogitModel firm cost hcost α v ϑ).HasLeibnizRuleCondition := by
  let m := linearSimpleLogitModel firm cost hcost α v ϑ
  have hpsi : ∀ k θ q, m.psiDom k θ q =
      α * (Real.exp (-α * q + v k) / (Real.exp ϑ + Real.exp (-α * q + v k))) := fun k θ q ↦ by
    rw [m.psiDom_of_lt (by simp [m, linearSimpleLogitModel_def, ENNReal.ofReal_lt_top]),
      linearSimpleLogitModel_expUtil]
    change |deriv (fun x : ℝ ↦ -α * x) q| * _ = _
    rw [linearSimpleLogitModel_deriv, abs_neg, abs_of_pos hα]
    rfl
  intro k; refine ⟨Eventually.of_forall fun θ ↦ ?_, fun _ _ _ ↦ ?_⟩
  · rw [show m.psiDom k θ = fun q ↦
        α * (Real.exp (-α * q + v k) / (Real.exp ϑ + Real.exp (-α * q + v k))) from
      funext (hpsi k θ)]
    have hexp : Continuous (fun q : ℝ ↦ Real.exp (-α * q + v k)) :=
      Real.continuous_exp.comp ((continuous_const.mul continuous_id).add continuous_const)
    exact (continuous_const.mul (hexp.div (continuous_const.add hexp)
      fun _ ↦ (add_pos_of_pos_of_nonneg (Real.exp_pos ϑ) (Real.exp_pos _).le).ne')).continuousOn
  · refine ⟨fun _ ↦ α, 1, zero_lt_one, integrable_const _, fun _ ↦ hα.le,
      Eventually.of_forall fun θ q _ _ _ ↦ ?_⟩
    rw [hpsi]
    exact mul_le_of_le_one_right hα.le
      ((div_le_one (by positivity)).mpr (by linarith [Real.exp_pos ϑ]))

/-- For `α > 0`, `linearSimpleLogitModel` satisfies `HasVanishingProfitsTail` and
`HasBoundedProfitsAssump`. -/
theorem linearSimpleLogitModel_hasVanishingProfitsTail {J F : ℕ} {firm : Fin J → Fin F}
    {cost : Fin J → ℝ} {hcost : ∀ j, 0 ≤ cost j} {α : ℝ} (hα : 0 < α)
    (v : Fin J → ℝ) (ϑ : ℝ) :
    (linearSimpleLogitModel firm cost hcost α v ϑ).HasVanishingProfitsTail := by
  intro j
  let p₀ : ℝ := max 1 ((|v j - ϑ| + 8 / α) * (2 / α))
  have hp₀ : 0 ≤ p₀ := le_trans zero_le_one (le_max_left _ _)
  refine ⟨fun _ ↦ 2, fun _ ↦ p₀, measurable_const, fun _ ↦ one_lt_two, fun _ ↦ hp₀,
    fun _ ↦ ?_, fun hne ↦ absurd (linearSimpleLogitModel_ςStar _ _ _ _ _ _) hne,
    Eventually.of_forall fun _ p hp_ge hp _ ↦ ?_⟩
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop p₀] with p hp
    rw [show {θ : Unit | p < p₀} = ∅ by ext _; simp [hp.not_gt],
      measure_empty, ENNReal.toReal_zero, mul_zero]
  · simp only [linearSimpleLogitModel_def, simpleLogitModel_w, simpleLogitModel_v,
      simpleLogitModel_ϑ]
    have hlog_scaled : Real.log ((α / 4) * p) ≤ (α / 4) * p - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_mul (by positivity) hp.ne'] at hlog_scaled
    have hc_bound : -2 * Real.log (α / 4) ≤ 8 / α := by
      have h1 := Real.log_le_sub_one_of_pos (by positivity : 0 < 4 / α)
      have hinv : (α / 4)⁻¹ = 4 / α := by field_simp [hα.ne']
      rw [← hinv, Real.log_inv, hinv] at h1
      calc -2 * Real.log (α / 4) = 2 * (-Real.log (α / 4)) := by ring
        _ ≤ 2 * (4 / α - 1) := by linarith
        _ = 8 / α - 2 := by ring
        _ ≤ 8 / α := by linarith
    have hp_large : (|v j - ϑ| + 8 / α) * (2 / α) ≤ p := (le_max_right _ _).trans hp_ge
    have hhalf : |v j - ϑ| + 8 / α ≤ (α / 2) * p := by
      have := mul_le_mul_of_nonneg_left hp_large (by positivity : 0 ≤ α / 2)
      calc |v j - ϑ| + 8 / α = (α / 2) * ((|v j - ϑ| + 8 / α) * (2 / α)) := by
            field_simp [hα.ne']
        _ ≤ (α / 2) * p := this
    have hvϑ : v j - ϑ ≤ |v j - ϑ| := le_abs_self _
    have hlog_le : Real.log p ≤ (α / 4) * p - 1 - Real.log (α / 4) := by linarith
    have htwo_log : 2 * Real.log p ≤ (α / 2) * p + 8 / α := by
      calc 2 * Real.log p ≤ 2 * ((α / 4) * p - 1 - Real.log (α / 4)) := by linarith
        _ = (α / 2) * p - 2 + (-2 * Real.log (α / 4)) := by ring
        _ ≤ (α / 2) * p - 2 + 8 / α := by linarith
        _ ≤ (α / 2) * p + 8 / α := by linarith
    calc -α * p + v j ≤ -α * p + (ϑ + |v j - ϑ|) := by linarith
      _ = -(α / 2) * p - (α / 2) * p + |v j - ϑ| + ϑ := by ring
      _ ≤ -(α / 2) * p - 8 / α + ϑ := by linarith
      _ ≤ -2 * Real.log p + ϑ := by linarith

/-- Explicit profit derivative formula for `linearSimpleLogitModel` (`EX:LogitProfitsVanish`):
for `m.firm k = f` and `p ∈ m.priceDomain`,
`(D_k \hat{\pi}_f)(p) = -α P_k^L(p)(p_k - c_k) + α P_k^L(p) \hat{\pi}_f(p) + P_k^L(p)`. -/
theorem partialDeriv_profit_linearSimpleLogitModel {J F : ℕ} {firm : Fin J → Fin F}
    {cost : Fin J → ℝ} {hcost : ∀ j, 0 ≤ cost j} {α : ℝ} (hα : 0 < α)
    {v : Fin J → ℝ} {ϑ : ℝ} {f : Fin F} {k : Fin J} (hk : firm k = f)
    {p : Fin J → ℝ} (hp : p ∈ (linearSimpleLogitModel firm cost hcost α v ϑ).priceDomain) :
    let m := linearSimpleLogitModel firm cost hcost α v ϑ
    partialDeriv (m.profit f) k p =
      -α * m.logitProb k () p * (p k - cost k) +
        α * m.logitProb k () p * m.profit f p + m.logitProb k () p := by
  intro m
  have hm := linearSimpleLogitModel_isMixedLogitUtility (firm := firm) (cost := cost)
    (hcost := hcost) hα v ϑ
  have hl := linearSimpleLogitModel_hasLeibnizRuleCondition (firm := firm) (cost := cost)
    (hcost := hcost) hα v ϑ
  rw [m.partialDeriv_profit_eq hk fun j _ ↦
    (m.hasDerivAt_choiceProb_leibniz hm hl hp j k).differentiableAt]
  have hcj := m.choiceJac_eq_lambdaMat_sub_gammaMat hm hl hp
  have hlam : m.lambdaDiag p k = -α * m.logitProb k () p := by
    have h := simpleLogitModel_lambdaDiag_of_mem firm cost hcost (fun _ x ↦ -α * x) v ϑ ⊤
      bot_lt_top hp k
    simpa [m, linearSimpleLogitModel_def, linearSimpleLogitModel_deriv] using h
  have hgam : ∀ j, m.gammaMat p j k = -α * m.logitProb j () p * m.logitProb k () p := fun j ↦ by
    have h := simpleLogitModel_gammaMat_of_mem firm cost hcost (fun _ x ↦ -α * x) v ϑ ⊤
      bot_lt_top hp j k
    simpa [m, linearSimpleLogitModel_def, linearSimpleLogitModel_deriv, mul_assoc,
      mul_left_comm, mul_comm] using h
  have hpart : ∀ j, partialDeriv (m.choiceProb j) k p =
      (if j = k then -α * m.logitProb k () p else 0) +
        α * m.logitProb j () p * m.logitProb k () p := fun j ↦ by
    have h := congr_fun (congr_fun hcj j) k
    simp only [MixedLogitModel.choiceJac_apply, Matrix.sub_apply,
      MixedLogitModel.lambdaMat_apply] at h
    rw [h, hgam j]
    by_cases hjk : j = k
    · subst hjk; simp only [↓reduceIte, hlam]; ring
    · simp only [hjk, ↓reduceIte]; ring
  have hcp : ∀ j, m.choiceProb j p = m.logitProb j () p := fun j ↦ by
    simp [m, linearSimpleLogitModel_def]
  simp_rw [hpart, m.profit_def, hcp]
  have hcost_eq : m.cost = cost := rfl
  have hfirm_eq : m.firm = firm := rfl
  simp_rw [hcost_eq, hfirm_eq]
  have hsplit : (∑ j : Fin J, if firm j = f then
        ((if j = k then -α * m.logitProb k () p else 0) +
          α * m.logitProb j () p * m.logitProb k () p) * (p j - cost j) else 0) =
      (∑ j : Fin J, if j = k then -α * m.logitProb k () p * (p j - cost j) else 0) +
      α * m.logitProb k () p * ∑ j : Fin J,
        if firm j = f then m.logitProb j () p * (p j - cost j) else 0 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : firm j = f
    · by_cases hjk : j = k
      · subst hjk; simp [hj]; ring
      · simp [hj, hjk]; ring
    · have hjk : j ≠ k := fun h ↦ hj (h ▸ hk)
      simp [hj, hjk]
  rw [hsplit, Finset.sum_ite_eq' Finset.univ k]
  simp

/-- Boundedness of firm profits on `priceDomain` for `linearSimpleLogitModel`
(`EX:LogitProfitsVanish`). -/
theorem profit_bounded_linearSimpleLogitModel {J F : ℕ} {firm : Fin J → Fin F}
    {cost : Fin J → ℝ} {hcost : ∀ j, 0 ≤ cost j} {α : ℝ} (hα : 0 < α)
    (v : Fin J → ℝ) (ϑ : ℝ) (f : Fin F) :
    ∃ B : ℝ, ∀ p ∈ (linearSimpleLogitModel firm cost hcost α v ϑ).priceDomain,
      |(linearSimpleLogitModel firm cost hcost α v ϑ).profit f p| ≤ B :=
  (linearSimpleLogitModel firm cost hcost α v ϑ).profit_bounded_of_hasBoundedProfitsAssump
    (linearSimpleLogitModel_isMixedLogitUtility hα v ϑ)
    (linearSimpleLogitModel_hasVanishingProfitsTail hα v ϑ).hasBoundedProfitsAssump f

/-- Uniform vanishing of `(D_k \hat{\pi}_f)(p)` as `p_k → ∞` over all `p ∈ priceDomain` in
`linearSimpleLogitModel` (`EX:LogitProfitsVanish`). -/
theorem tendsto_partialDeriv_profit_linearSimpleLogitModel_zero {J F : ℕ} {firm : Fin J → Fin F}
    {cost : Fin J → ℝ} {hcost : ∀ j, 0 ≤ cost j} {α : ℝ} (hα : 0 < α)
    (v : Fin J → ℝ) (ϑ : ℝ) {f : Fin F} {k : Fin J} (hk : firm k = f) :
    let m := linearSimpleLogitModel firm cost hcost α v ϑ
    Tendsto (fun p : m.priceDomain ↦ partialDeriv (m.profit f) k p.1)
      (comap (fun p : m.priceDomain ↦ p.1 k) atTop) (nhds 0) := by
  intro m
  obtain ⟨B, hB⟩ := profit_bounded_linearSimpleLogitModel hα v ϑ f
  have hB_nn : 0 ≤ B := by
    obtain ⟨p₀, hp₀⟩ := m.priceDomain_nonempty
    exact (abs_nonneg _).trans (hB p₀ hp₀)
  let g : ℝ → ℝ := fun q ↦
    Real.exp (v k - ϑ) *
      (α * (q * Real.exp (-α * q)) + (α * cost k + α * B + 1) * Real.exp (-α * q))
  have hg_lim : Tendsto g atTop (nhds 0) := by
    have hexp0 : Tendsto (fun q : ℝ ↦ Real.exp (-α * q)) atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hα))
    have hmul0 : Tendsto (fun q : ℝ ↦ q * Real.exp (-α * q)) atTop (nhds 0) := by
      have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
        (tendsto_id.const_mul_atTop hα)
      have h2 := h1.const_mul α⁻¹
      rw [mul_zero] at h2
      refine h2.congr fun q ↦ ?_
      change α⁻¹ * ((α * q) ^ 1 * Real.exp (-(α * q))) = q * Real.exp (-α * q)
      rw [pow_one, neg_mul]; field_simp [hα.ne']
    simpa [g] using tendsto_const_nhds.mul
      ((tendsto_const_nhds.mul hmul0).add (tendsto_const_nhds.mul hexp0))
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun p ↦ ?_) (hg_lim.comp tendsto_comap)
  have hp := p.2
  have hpk0 : 0 < p.1 k := (mem_priceDomain_linearSimpleLogitModel_iff.mp hp) k
  change |partialDeriv (m.profit f) k p.1| ≤ g (p.1 k)
  rw [partialDeriv_profit_linearSimpleLogitModel hα hk hp]
  have hprob_le : m.logitProb k () p.1 ≤ Real.exp (v k - ϑ) * Real.exp (-α * p.1 k) := by
    rw [m.logitProb_def, linearSimpleLogitModel_expUtil]
    have hden : Real.exp ϑ ≤ m.denom () p.1 := m.exp_ϑ_le_denom () p.1
    calc Real.exp (-α * p.1 k + v k) / m.denom () p.1
        ≤ Real.exp (-α * p.1 k + v k) / Real.exp ϑ :=
          div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.exp_pos _) hden
      _ = Real.exp (v k - ϑ) * Real.exp (-α * p.1 k) := by
          rw [div_eq_mul_inv, ← Real.exp_neg, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hprob_nn := m.logitProb_nonneg k () p.1
  have habs_pc : |p.1 k - cost k| ≤ p.1 k + cost k := by
    rw [abs_le]; constructor <;> linarith [hcost k]
  calc |-α * m.logitProb k () p.1 * (p.1 k - cost k) +
          α * m.logitProb k () p.1 * m.profit f p.1 + m.logitProb k () p.1|
      ≤ α * m.logitProb k () p.1 * |p.1 k - cost k| +
          α * m.logitProb k () p.1 * |m.profit f p.1| + m.logitProb k () p.1 := by
        refine (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (abs_of_nonneg hprob_nn).le)
          |>.trans ?_
        simp only [abs_mul, abs_neg, abs_of_pos hα, abs_of_nonneg hprob_nn]; exact le_rfl
    _ ≤ m.logitProb k () p.1 * (α * (p.1 k + cost k) + α * B + 1) := by
        have h1 := mul_le_mul_of_nonneg_left habs_pc (mul_nonneg hα.le hprob_nn)
        have h2 := mul_le_mul_of_nonneg_left (hB p.1 hp) (mul_nonneg hα.le hprob_nn)
        linarith
    _ ≤ (Real.exp (v k - ϑ) * Real.exp (-α * p.1 k)) * (α * (p.1 k + cost k) + α * B + 1) :=
        mul_le_mul_of_nonneg_right hprob_le
          (add_nonneg (add_nonneg (mul_nonneg hα.le (add_nonneg hpk0.le (hcost k)))
            (mul_nonneg hα.le hB_nn)) zero_le_one)
    _ = g (p.1 k) := by dsimp [g]; ring

namespace MixedLogitModel

section VanishingLambdaLemma

variable {Θ : Type*} [MeasurableSpace Θ] {J F : ℕ} (m : MixedLogitModel Θ J F)

private lemma abs_lambdaIntegrand_le_psiDom' (k : Fin J) (θ : Θ) (p : Fin J → ℝ) :
    |m.lambdaIntegrand k θ p| ≤ m.psiDom k θ (p k) := by
  by_cases hact : θ ∈ m.activeSet (p k)
  · rw [m.lambdaIntegrand_of_mem hact, m.psiDom_of_lt ((m.mem_activeSet_iff).mp hact), abs_mul,
      abs_of_nonneg (m.logitProb_nonneg k θ p), logitProb_def]
    refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (m.expUtil_nonneg k θ (p k))
      (add_pos_of_pos_of_nonneg (Real.exp_pos _) (m.expUtil_nonneg k θ (p k))) ?_) (abs_nonneg _)
    rw [denom_def]
    linarith [Finset.single_le_sum (fun i _ ↦ m.expUtil_nonneg i θ (p i)) (Finset.mem_univ k)]
  · rw [m.lambdaIntegrand_of_notMem hact, abs_zero,
      m.psiDom_of_le (not_lt.mp fun h ↦ hact ((m.mem_activeSet_iff).mpr h))]

private lemma tendsto_mul_integral_psiDom_seq (hdvl : m.HasDominatedVanishingLambda) (k : Fin J)
    {u : ℕ → ℝ} (hu_pos : ∀ n, 0 < u n) (hu_lt : ∀ n, ENNReal.ofReal (u n) < m.ςStar)
    (hu_top : m.ςStar = ⊤ → Tendsto u atTop atTop)
    (hu_ne : m.ςStar ≠ ⊤ → Tendsto u atTop (𝓝[<] m.ςStar.toReal)) :
    Tendsto (fun n ↦ u n * ∫ θ, m.psiDom k θ (u n) ∂m.μ) atTop (nhds 0) := by
  obtain ⟨htend, φ, pBar, hpBar0, hpBarς, hφ_int, _, hmeas, hdom⟩ := hdvl k
  have hev_pBar : ∀ᶠ n in atTop, pBar < u n := by
    by_cases hς : m.ςStar = ⊤
    · exact (hu_top hς).eventually (eventually_gt_atTop pBar)
    · have hpBar_lt : pBar < m.ςStar.toReal := by
        rw [← ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos m.ςStar_pos.ne' hς),
          ENNReal.ofReal_toReal hς]
        exact hpBarς
      exact ((hu_ne hς).mono_right nhdsWithin_le_nhds).eventually (eventually_gt_nhds hpBar_lt)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev_pBar
  rw [← tendsto_add_atTop_iff_nat N]
  let v : ℕ → ℝ := fun n ↦ u (n + N)
  have hv_gt : ∀ n, pBar < v n := fun n ↦ hN (n + N) (Nat.le_add_left N n)
  have hv_pos : ∀ n, 0 < v n := fun n ↦ hu_pos (n + N)
  have hv_lt : ∀ n, ENNReal.ofReal (v n) < m.ςStar := fun n ↦ hu_lt (n + N)
  have h_ae : ∀ᵐ θ ∂m.μ, Tendsto (fun n ↦ v n * m.psiDom k θ (v n)) atTop (nhds 0) := by
    filter_upwards [m.ς_pos, m.ae_le_ςStar, htend] with θ _ hθ_le hθ_lim
    by_cases hς : m.ςStar = ⊤
    · have hv_top : Tendsto v atTop atTop := (hu_top hς).comp (tendsto_add_atTop_nat N)
      by_cases hθ_top : m.ς θ = ⊤
      · exact (hθ_lim.1 hθ_top).comp hv_top
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [hv_top.eventually (Ici_mem_atTop (m.ς θ).toReal)] with n hn
        have hle : m.ς θ ≤ ENNReal.ofReal (v n) := by
          rw [← ENNReal.ofReal_toReal hθ_top]; exact ENNReal.ofReal_le_ofReal hn
        rw [m.psiDom_of_le hle, mul_zero]
    · have hv_ne : Tendsto v atTop (𝓝[<] m.ςStar.toReal) :=
        (hu_ne hς).comp (tendsto_add_atTop_nat N)
      have hθ_ne : m.ς θ ≠ ⊤ := ne_top_of_le_ne_top hς hθ_le
      rcases lt_or_eq_of_le (ENNReal.toReal_mono hς hθ_le) with hlt | heq
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [(hv_ne.mono_right nhdsWithin_le_nhds).eventually
          (eventually_gt_nhds hlt)] with n hn
        have hle : m.ς θ ≤ ENNReal.ofReal (v n) := by
          rw [← ENNReal.ofReal_toReal hθ_ne]; exact ENNReal.ofReal_le_ofReal hn.le
        rw [m.psiDom_of_le hle, mul_zero]
      · exact (hθ_lim.2 hθ_ne).comp (heq ▸ hv_ne)
  have hdct := tendsto_integral_of_dominated_convergence φ
    (fun n ↦ (hmeas (v n) (hv_gt n) (hv_lt n)).const_mul (v n)) hφ_int
    (fun n ↦ by
      filter_upwards [hdom] with θ hθ
      rw [Real.norm_of_nonneg (mul_nonneg (hv_pos n).le (m.psiDom_nonneg k θ (v n)))]
      exact hθ (v n) (hv_gt n) (hv_lt n)) h_ae
  simpa [v, integral_const_mul] using hdct

private lemma abs_lambdaDiag_and_gammaMat_le_psiDom (hm : m.IsMixedLogitUtility)
    (hl : m.HasLeibnizRuleCondition) (hdvl : m.HasDominatedVanishingLambda)
    {p : Fin J → ℝ} (hp : p ∈ m.priceDomain) (j k : Fin J) :
    ∃ pBar : ℝ, ENNReal.ofReal pBar < m.ςStar ∧
      (pBar < p k → |m.lambdaDiag p k| ≤ ∫ θ, m.psiDom k θ (p k) ∂m.μ ∧
        |m.gammaMat p j k| ≤ ∫ θ, m.psiDom k θ (p k) ∂m.μ) := by
  obtain ⟨_, _, pBar, _, _, hpBarς, hpsi_int⟩ := hdvl.hasVanishingLambdaAssump k
  refine ⟨pBar, hpBarς, fun hgt ↦ ?_⟩
  have hint := (hpsi_int (p k) hgt ((m.mem_priceDomain_iff.mp hp) k).2).1
  have h1 : |m.lambdaDiag p k| ≤ ∫ θ, m.psiDom k θ (p k) ∂m.μ := by
    rw [m.lambdaDiag_eq_integral_lambdaIntegrand hm p k, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans
      (integral_mono (m.integrable_lambdaIntegrand hm hl hp k).norm hint fun θ ↦ ?_)
    simpa [Real.norm_eq_abs] using m.abs_lambdaIntegrand_le_psiDom' k θ p
  have h2 : |m.gammaMat p j k| ≤ ∫ θ, m.psiDom k θ (p k) ∂m.μ := by
    rw [m.gammaMat_eq_integral hm p j k, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans
      (integral_mono (m.integrable_gammaIntegrand hm hl hp j k).norm hint fun θ ↦ ?_)
    rw [norm_mul, Real.norm_of_nonneg (m.logitProb_nonneg j θ p), Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (abs_nonneg _) (m.logitProb_le_one j θ p)).trans
      (m.abs_lambdaIntegrand_le_psiDom' k θ p)
  exact ⟨h1, h2⟩

/-- Repaired `LambdaVanishes` (part 1, sequence form): under `IsMixedLogitUtility`,
`HasLeibnizRuleCondition`, and `HasDominatedVanishingLambda`, `p_k^{(n)} |λ_k(p^{(n)})| → 0` and
`|λ_k(p^{(n)})| → 0` whenever `p^{(n)} ∈ priceDomain` and `p_k^{(n)} ↑ ς_*`. -/
theorem tendsto_mul_abs_lambdaDiag_zero_seq (hm : m.IsMixedLogitUtility)
    (hl : m.HasLeibnizRuleCondition) (hdvl : m.HasDominatedVanishingLambda)
    (k : Fin J) {p : ℕ → Fin J → ℝ} (hp : ∀ n, p n ∈ m.priceDomain)
    (htop : m.ςStar = ⊤ → Tendsto (fun n ↦ p n k) atTop atTop)
    (hlt : m.ςStar ≠ ⊤ → Tendsto (fun n ↦ p n k) atTop (𝓝[<] m.ςStar.toReal)) :
    Tendsto (fun n ↦ p n k * |m.lambdaDiag (p n) k|) atTop (nhds 0) ∧
    Tendsto (fun n ↦ |m.lambdaDiag (p n) k|) atTop (nhds 0) := by
  have hlim_psi := m.tendsto_mul_integral_psiDom_seq hdvl k
    (fun n ↦ ((m.mem_priceDomain_iff.mp (hp n)) k).1)
    (fun n ↦ ((m.mem_priceDomain_iff.mp (hp n)) k).2) htop hlt
  obtain ⟨_, _, pBar, _, _, hpBarς, hpsi_int⟩ := hdvl.hasVanishingLambdaAssump k
  have hev_pBar : ∀ᶠ n in atTop, pBar < p n k := by
    by_cases hς : m.ςStar = ⊤
    · exact (htop hς).eventually (eventually_gt_atTop pBar)
    · have hpBar_lt : pBar < m.ςStar.toReal := by
        rw [← ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos m.ςStar_pos.ne' hς),
          ENNReal.ofReal_toReal hς]; exact hpBarς
      exact ((hlt hς).mono_right nhdsWithin_le_nhds).eventually (eventually_gt_nhds hpBar_lt)
  have h1 : Tendsto (fun n ↦ p n k * |m.lambdaDiag (p n) k|) atTop (nhds 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n ↦
      mul_nonneg ((m.mem_priceDomain_iff.mp (hp n)) k).1.le (abs_nonneg _)) ?_ hlim_psi
    filter_upwards [hev_pBar] with n hn
    have hint := (hpsi_int (p n k) hn ((m.mem_priceDomain_iff.mp (hp n)) k).2).1
    have hlam_le : |m.lambdaDiag (p n) k| ≤ ∫ θ, m.psiDom k θ (p n k) ∂m.μ := by
      rw [m.lambdaDiag_eq_integral_lambdaIntegrand hm (p n) k, ← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans
        (integral_mono (m.integrable_lambdaIntegrand hm hl (hp n) k).norm hint fun θ ↦ ?_)
      simpa [Real.norm_eq_abs] using m.abs_lambdaIntegrand_le_psiDom' k θ (p n)
    exact mul_le_mul_of_nonneg_left hlam_le ((m.mem_priceDomain_iff.mp (hp n)) k).1.le
  refine ⟨h1, ?_⟩
  have hinv_lim : ∃ c : ℝ, Tendsto (fun n ↦ (p n k)⁻¹) atTop (nhds c) := by
    by_cases hς : m.ςStar = ⊤
    · exact ⟨0, tendsto_inv_atTop_zero.comp (htop hς)⟩
    · have hpos := ENNReal.toReal_pos m.ςStar_pos.ne' hς
      exact ⟨(m.ςStar.toReal)⁻¹,
        ((hlt hς).mono_right nhdsWithin_le_nhds).inv₀ hpos.ne'⟩
  obtain ⟨c, hc⟩ := hinv_lim
  have hprod := hc.mul h1
  rw [mul_zero] at hprod
  refine hprod.congr fun n ↦ ?_
  have hpk0 := ((m.mem_priceDomain_iff.mp (hp n)) k).1.ne'
  change (p n k)⁻¹ * (p n k * |m.lambdaDiag (p n) k|) = |m.lambdaDiag (p n) k|
  rw [← mul_assoc, inv_mul_cancel₀ hpk0, one_mul]

/-- Repaired `LambdaVanishes` (part 1, uniform filter form): `p_k |λ_k(p)| → 0` uniformly over
`p ∈ priceDomain` as `p_k ↑ ς_*`. -/
theorem tendsto_mul_abs_lambdaDiag_zero (hm : m.IsMixedLogitUtility)
    (hl : m.HasLeibnizRuleCondition) (hdvl : m.HasDominatedVanishingLambda) (k : Fin J) :
    (m.ςStar = ⊤ → Tendsto (fun p : m.priceDomain ↦ p.1 k * |m.lambdaDiag p.1 k|)
      (comap (fun p : m.priceDomain ↦ p.1 k) atTop) (nhds 0)) ∧
    (m.ςStar ≠ ⊤ → Tendsto (fun p : m.priceDomain ↦ p.1 k * |m.lambdaDiag p.1 k|)
      (comap (fun p : m.priceDomain ↦ p.1 k) (𝓝[<] m.ςStar.toReal)) (nhds 0)) := by
  refine ⟨fun hς ↦ Filter.tendsto_iff_seq_tendsto.mpr fun u hu ↦
    (m.tendsto_mul_abs_lambdaDiag_zero_seq hm hl hdvl k (fun n ↦ (u n).2)
      (fun _ ↦ tendsto_comap_iff.mp hu) (fun hne ↦ absurd hς hne)).1,
    fun hς ↦ Filter.tendsto_iff_seq_tendsto.mpr fun u hu ↦
    (m.tendsto_mul_abs_lambdaDiag_zero_seq hm hl hdvl k (fun n ↦ (u n).2)
      (fun htop ↦ absurd htop hς) (fun _ ↦ tendsto_comap_iff.mp hu)).1⟩

/-- Repaired `LambdaVanishes` (part 2, sequence form): `p_k^{(n)} |γ_{j,k}(p^{(n)})| → 0` and
`|γ_{j,k}(p^{(n)})| → 0` whenever `p^{(n)} ∈ priceDomain` and `p_k^{(n)} ↑ ς_*`. -/
theorem tendsto_mul_abs_gammaMat_zero_seq (hm : m.IsMixedLogitUtility)
    (hl : m.HasLeibnizRuleCondition) (hdvl : m.HasDominatedVanishingLambda)
    (j k : Fin J) {p : ℕ → Fin J → ℝ} (hp : ∀ n, p n ∈ m.priceDomain)
    (htop : m.ςStar = ⊤ → Tendsto (fun n ↦ p n k) atTop atTop)
    (hlt : m.ςStar ≠ ⊤ → Tendsto (fun n ↦ p n k) atTop (𝓝[<] m.ςStar.toReal)) :
    Tendsto (fun n ↦ p n k * |m.gammaMat (p n) j k|) atTop (nhds 0) ∧
    Tendsto (fun n ↦ |m.gammaMat (p n) j k|) atTop (nhds 0) := by
  have hlim_psi := m.tendsto_mul_integral_psiDom_seq hdvl k
    (fun n ↦ ((m.mem_priceDomain_iff.mp (hp n)) k).1)
    (fun n ↦ ((m.mem_priceDomain_iff.mp (hp n)) k).2) htop hlt
  obtain ⟨_, _, pBar', _, _, hpBar'ς, hpsi_int⟩ := hdvl.hasVanishingLambdaAssump k
  have hev_pBar : ∀ᶠ n in atTop, pBar' < p n k := by
    by_cases hς : m.ςStar = ⊤
    · exact (htop hς).eventually (eventually_gt_atTop pBar')
    · have hpBar_lt : pBar' < m.ςStar.toReal := by
        rw [← ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos m.ςStar_pos.ne' hς),
          ENNReal.ofReal_toReal hς]; exact hpBar'ς
      exact ((hlt hς).mono_right nhdsWithin_le_nhds).eventually (eventually_gt_nhds hpBar_lt)
  have h1 : Tendsto (fun n ↦ p n k * |m.gammaMat (p n) j k|) atTop (nhds 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n ↦
      mul_nonneg ((m.mem_priceDomain_iff.mp (hp n)) k).1.le (abs_nonneg _)) ?_ hlim_psi
    filter_upwards [hev_pBar] with n hn
    have hint := (hpsi_int (p n k) hn ((m.mem_priceDomain_iff.mp (hp n)) k).2).1
    have hgam_le : |m.gammaMat (p n) j k| ≤ ∫ θ, m.psiDom k θ (p n k) ∂m.μ := by
      rw [m.gammaMat_eq_integral hm (p n) j k, ← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans
        (integral_mono (m.integrable_gammaIntegrand hm hl (hp n) j k).norm hint fun θ ↦ ?_)
      rw [norm_mul, Real.norm_of_nonneg (m.logitProb_nonneg j θ (p n)), Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (abs_nonneg _) (m.logitProb_le_one j θ (p n))).trans
        (m.abs_lambdaIntegrand_le_psiDom' k θ (p n))
    exact mul_le_mul_of_nonneg_left hgam_le ((m.mem_priceDomain_iff.mp (hp n)) k).1.le
  refine ⟨h1, ?_⟩
  have hinv_lim : ∃ c : ℝ, Tendsto (fun n ↦ (p n k)⁻¹) atTop (nhds c) := by
    by_cases hς : m.ςStar = ⊤
    · exact ⟨0, tendsto_inv_atTop_zero.comp (htop hς)⟩
    · exact ⟨(m.ςStar.toReal)⁻¹,
        ((hlt hς).mono_right nhdsWithin_le_nhds).inv₀
          (ENNReal.toReal_pos m.ςStar_pos.ne' hς).ne'⟩
  obtain ⟨c, hc⟩ := hinv_lim
  have hprod := hc.mul h1
  rw [mul_zero] at hprod
  exact hprod.congr fun n ↦ by
    rw [← mul_assoc, inv_mul_cancel₀ ((m.mem_priceDomain_iff.mp (hp n)) k).1.ne', one_mul]

/-- Repaired `LambdaVanishes` (part 2, uniform filter form): `p_k |γ_{j,k}(p)| → 0` uniformly over
`p ∈ priceDomain` as `p_k ↑ ς_*`. -/
theorem tendsto_mul_abs_gammaMat_zero (hm : m.IsMixedLogitUtility)
    (hl : m.HasLeibnizRuleCondition) (hdvl : m.HasDominatedVanishingLambda) (j k : Fin J) :
    (m.ςStar = ⊤ → Tendsto (fun p : m.priceDomain ↦ p.1 k * |m.gammaMat p.1 j k|)
      (comap (fun p : m.priceDomain ↦ p.1 k) atTop) (nhds 0)) ∧
    (m.ςStar ≠ ⊤ → Tendsto (fun p : m.priceDomain ↦ p.1 k * |m.gammaMat p.1 j k|)
      (comap (fun p : m.priceDomain ↦ p.1 k) (𝓝[<] m.ςStar.toReal)) (nhds 0)) := by
  refine ⟨fun hς ↦ Filter.tendsto_iff_seq_tendsto.mpr fun u hu ↦
    (m.tendsto_mul_abs_gammaMat_zero_seq hm hl hdvl j k (fun n ↦ (u n).2)
      (fun _ ↦ tendsto_comap_iff.mp hu) (fun hne ↦ absurd hς hne)).1,
    fun hς ↦ Filter.tendsto_iff_seq_tendsto.mpr fun u hu ↦
    (m.tendsto_mul_abs_gammaMat_zero_seq hm hl hdvl j k (fun n ↦ (u n).2)
      (fun htop ↦ absurd htop hς) (fun _ ↦ tendsto_comap_iff.mp hu)).1⟩

private lemma tendsto_choiceProb_zero_seq (hm : m.IsMixedLogitUtility) (k : Fin J)
    {p : ℕ → Fin J → ℝ}
    (htop : m.ςStar = ⊤ → Tendsto (fun n ↦ p n k) atTop atTop)
    (hlt : m.ςStar ≠ ⊤ → Tendsto (fun n ↦ p n k) atTop (𝓝[<] m.ςStar.toReal)) :
    Tendsto (fun n ↦ m.choiceProb k (p n)) atTop (nhds 0) := by
  have h_ae : ∀ᵐ θ ∂m.μ, Tendsto (fun n ↦ m.logitProb k θ (p n)) atTop (nhds 0) := by
    filter_upwards [m.ae_le_ςStar, (hm.2 k).2] with θ hθ_le hθ_w
    by_cases hς : m.ςStar = ⊤
    · by_cases hθ_top : m.ς θ = ⊤
      · have hexp : Tendsto (fun n ↦ Real.exp (m.w k θ (p n k) + m.v k θ - m.ϑ θ))
            atTop (nhds 0) := by
          simp_rw [sub_eq_add_neg]
          exact Real.tendsto_exp_atBot.comp ((((hθ_w.2.2.1 hθ_top).comp (htop hς)).atBot_add
            tendsto_const_nhds).atBot_add tendsto_const_nhds)
        refine squeeze_zero (fun n ↦ m.logitProb_nonneg k θ (p n)) (fun n ↦ ?_) hexp
        by_cases hact : ENNReal.ofReal (p n k) < m.ς θ
        · rw [m.logitProb_def, m.expUtil_of_lt hact]
          exact (div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.exp_pos _)
            (m.exp_ϑ_le_denom θ (p n))).trans_eq
            (by rw [div_eq_mul_inv, ← Real.exp_neg, ← Real.exp_add, ← sub_eq_add_neg])
        · rw [m.logitProb_eq_zero_of_notMem_activeSet (by simpa using hact)]
          exact (Real.exp_pos _).le
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [(htop hς).eventually (Ici_mem_atTop (m.ς θ).toReal)] with n hn
        have hle : m.ς θ ≤ ENNReal.ofReal (p n k) := by
          rw [← ENNReal.ofReal_toReal hθ_top]; exact ENNReal.ofReal_le_ofReal hn
        exact (m.logitProb_eq_zero_of_notMem_activeSet (by simpa using hle)).symm
    · have hθ_ne : m.ς θ ≠ ⊤ := ne_top_of_le_ne_top hς hθ_le
      rcases lt_or_eq_of_le (ENNReal.toReal_mono hς hθ_le) with hlt_θ | heq_θ
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [((hlt hς).mono_right nhdsWithin_le_nhds).eventually
          (eventually_gt_nhds hlt_θ)] with n hn
        have hle : m.ς θ ≤ ENNReal.ofReal (p n k) := by
          rw [← ENNReal.ofReal_toReal hθ_ne]; exact ENNReal.ofReal_le_ofReal hn.le
        exact (m.logitProb_eq_zero_of_notMem_activeSet (by simpa using hle)).symm
      · have hexp : Tendsto (fun n ↦ Real.exp (m.w k θ (p n k) + m.v k θ - m.ϑ θ))
            atTop (nhds 0) := by
          simp_rw [sub_eq_add_neg]
          exact Real.tendsto_exp_atBot.comp ((((hθ_w.2.2.2 hθ_ne).comp (heq_θ ▸ hlt hς)).atBot_add
            tendsto_const_nhds).atBot_add tendsto_const_nhds)
        refine squeeze_zero (fun n ↦ m.logitProb_nonneg k θ (p n)) (fun n ↦ ?_) hexp
        by_cases hact : ENNReal.ofReal (p n k) < m.ς θ
        · rw [m.logitProb_def, m.expUtil_of_lt hact]
          exact (div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.exp_pos _)
            (m.exp_ϑ_le_denom θ (p n))).trans_eq
            (by rw [div_eq_mul_inv, ← Real.exp_neg, ← Real.exp_add, ← sub_eq_add_neg])
        · rw [m.logitProb_eq_zero_of_notMem_activeSet (by simpa using hact)]
          exact (Real.exp_pos _).le
  simpa [choiceProb_def] using tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    (fun n ↦ aestronglyMeasurable_logitProb hm k (p n)) (integrable_const _)
    (fun n ↦ Eventually.of_forall fun θ ↦ by
      rw [Real.norm_of_nonneg (m.logitProb_nonneg k θ (p n))]
      exact m.logitProb_le_one k θ (p n)) h_ae

/-- Repaired `LambdaVanishes` (part 3, sequence form with linearly bounded same-firm prices):
`(D_k \hat{\pi}_{f(k)})(p^{(n)}) → 0` as `p_k^{(n)} ↑ ς_*` whenever same-firm prices satisfy
`p_j^{(n)} ≤ A_j p_k^{(n)} + B_j`. -/
theorem tendsto_combinedGrad_zero_of_linearGrowth (hm : m.IsMixedLogitUtility)
    (hl : m.HasLeibnizRuleCondition) (hdvl : m.HasDominatedVanishingLambda)
    (k : Fin J) {p : ℕ → Fin J → ℝ} (hp : ∀ n, p n ∈ m.priceDomain)
    (htop : m.ςStar = ⊤ → Tendsto (fun n ↦ p n k) atTop atTop)
    (hlt : m.ςStar ≠ ⊤ → Tendsto (fun n ↦ p n k) atTop (𝓝[<] m.ςStar.toReal))
    (hgrowth : ∀ j : Fin J, m.firm j = m.firm k →
      ∃ A B : ℝ, ∀ n, p n j ≤ A * p n k + B) :
    Tendsto (fun n ↦ m.combinedGrad (p n) k) atTop (nhds 0) := by
  have hP := m.tendsto_choiceProb_zero_seq hm k htop hlt
  obtain ⟨hlam_mul, hlam⟩ := m.tendsto_mul_abs_lambdaDiag_zero_seq hm hl hdvl k hp htop hlt
  have hformula : ∀ n, m.combinedGrad (p n) k =
      (∑ j : Fin J, if m.firm j = m.firm k then
        ((if j = k then m.lambdaDiag (p n) k else 0) - m.gammaMat (p n) j k) *
          (p n j - m.cost j) else 0) + m.choiceProb k (p n) := fun n ↦ by
    rw [combinedGrad_apply, m.partialDeriv_profit_eq rfl
      fun j _ ↦ (m.hasDerivAt_choiceProb_leibniz hm hl (hp n) j k).differentiableAt]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hcj := congr_fun (congr_fun (m.choiceJac_eq_lambdaMat_sub_gammaMat hm hl (hp n)) j) k
    simp only [choiceJac_apply, Matrix.sub_apply, lambdaMat_apply] at hcj
    rw [hcj]
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [hjk]
  simp_rw [hformula]
  have hsum0 : Tendsto (fun n ↦ ∑ j : Fin J,
      if m.firm j = m.firm k then
        ((if j = k then m.lambdaDiag (p n) k else 0) - m.gammaMat (p n) j k) *
          (p n j - m.cost j) else 0)
      atTop (nhds (∑ _ : Fin J, (0 : ℝ))) := by
    refine tendsto_finsetSum Finset.univ fun j _ ↦ ?_
    by_cases hj : m.firm j = m.firm k
    · simp only [hj, ↓reduceIte]
      obtain ⟨A, B, hAB⟩ := hgrowth j hj
      let A' : ℝ := max A 0
      let B' : ℝ := max B 0 + m.cost j
      obtain ⟨hgam_mul, hgam⟩ := m.tendsto_mul_abs_gammaMat_zero_seq hm hl hdvl j k hp htop hlt
      have hcoef_mul : Tendsto (fun n ↦ p n k *
          |(if j = k then m.lambdaDiag (p n) k else 0) - m.gammaMat (p n) j k|)
          atTop (nhds 0) := by
        refine squeeze_zero (fun n ↦ mul_nonneg ((m.mem_priceDomain_iff.mp (hp n)) k).1.le
          (abs_nonneg _)) (fun n ↦ ?_) (by simpa using hlam_mul.add hgam_mul)
        have htri : |(if j = k then m.lambdaDiag (p n) k else 0) - m.gammaMat (p n) j k| ≤
            |m.lambdaDiag (p n) k| + |m.gammaMat (p n) j k| := by
          refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
          by_cases hjk : j = k <;> simp [hjk]
        calc p n k * |(if j = k then m.lambdaDiag (p n) k else 0) - m.gammaMat (p n) j k|
            ≤ p n k * (|m.lambdaDiag (p n) k| + |m.gammaMat (p n) j k|) :=
              mul_le_mul_of_nonneg_left htri ((m.mem_priceDomain_iff.mp (hp n)) k).1.le
          _ = p n k * |m.lambdaDiag (p n) k| + p n k * |m.gammaMat (p n) j k| := mul_add _ _ _
      have hcoef : Tendsto (fun n ↦
          |(if j = k then m.lambdaDiag (p n) k else 0) - m.gammaMat (p n) j k|)
          atTop (nhds 0) := by
        refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun n ↦ ?_) (by simpa using hlam.add hgam)
        refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
        by_cases hjk : j = k <;> simp [hjk]
      rw [tendsto_zero_iff_abs_tendsto_zero]
      refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun n ↦ ?_)
        (by simpa using (hcoef_mul.const_mul A').add (hcoef.const_mul B'))
      dsimp only [Function.comp_def]
      rw [abs_mul]
      have hpj_pos := ((m.mem_priceDomain_iff.mp (hp n)) j).1
      have hpk_pos := ((m.mem_priceDomain_iff.mp (hp n)) k).1
      have hpj_bound : |p n j - m.cost j| ≤ A' * p n k + B' := by
        rw [abs_le]; constructor
        · have h1 : 0 ≤ A' * p n k := mul_nonneg (le_max_right _ _) hpk_pos.le
          have h2 : 0 ≤ max B 0 := le_max_right _ _
          dsimp [B']; linarith
        · have h1 : A * p n k ≤ A' * p n k :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) hpk_pos.le
          have h2 : B ≤ max B 0 := le_max_left _ _
          dsimp [B']; linarith [hAB n, m.cost_nonneg j]
      calc |(if j = k then m.lambdaDiag (p n) k else 0) - m.gammaMat (p n) j k| * |p n j - m.cost j|
          ≤ |(if j = k then m.lambdaDiag (p n) k else 0) - m.gammaMat (p n) j k| *
              (A' * p n k + B') := mul_le_mul_of_nonneg_left hpj_bound (abs_nonneg _)
        _ = A' * (p n k * |(if j = k then m.lambdaDiag (p n) k else 0) - m.gammaMat (p n) j k|) +
              B' * |(if j = k then m.lambdaDiag (p n) k else 0) - m.gammaMat (p n) j k| := by ring
    · simp [hj]
  simpa using hsum0.add hP

/-- Repaired `LambdaVanishes` (part 3, holding competitor prices `p_{-k}` fixed): for any
`p ∈ priceDomain`, `(D_k \hat{\pi}_{f(k)})(Function.update p k t) → 0` as `t ↑ ς_*`. -/
theorem tendsto_combinedGrad_update_zero (hm : m.IsMixedLogitUtility)
    (hl : m.HasLeibnizRuleCondition) (hdvl : m.HasDominatedVanishingLambda)
    {p : Fin J → ℝ} (hp : p ∈ m.priceDomain) (k : Fin J) :
    (m.ςStar = ⊤ → Tendsto (fun t : ℝ ↦ m.combinedGrad (Function.update p k t) k)
      atTop (nhds 0)) ∧
    (m.ςStar ≠ ⊤ → Tendsto (fun t : ℝ ↦ m.combinedGrad (Function.update p k t) k)
      (𝓝[<] m.ςStar.toReal) (nhds 0)) := by
  refine ⟨fun hς ↦ ?_, fun hς ↦ ?_⟩
  · rw [Filter.tendsto_iff_seq_tendsto]
    intro u hu
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hu.eventually (eventually_gt_atTop (0 : ℝ)))
    rw [← tendsto_add_atTop_iff_nat N]
    let q : ℕ → Fin J → ℝ := fun n ↦ Function.update p k (u (n + N))
    have hq_dom : ∀ n, q n ∈ m.priceDomain := fun n ↦
      m.mem_priceDomain_update hp k (hN (n + N) (Nat.le_add_left N n))
        (by rw [hς]; exact ENNReal.ofReal_lt_top)
    have hq_top : Tendsto (fun n ↦ q n k) atTop atTop :=
      (hu.comp (tendsto_add_atTop_nat N)).congr fun n ↦ by simp [q]
    exact m.tendsto_combinedGrad_zero_of_linearGrowth hm hl hdvl k hq_dom
      (fun _ ↦ hq_top) (fun hne ↦ absurd hς hne) fun j _ ↦ by
        by_cases hjk : j = k
        · subst hjk; exact ⟨1, 0, fun n ↦ by simp⟩
        · exact ⟨0, p j, fun n ↦ by rw [Function.update_of_ne hjk]; linarith⟩
  · rw [Filter.tendsto_iff_seq_tendsto]
    intro u hu
    have hς_pos := ENNReal.toReal_pos m.ςStar_pos.ne' hς
    have hev : ∀ᶠ n in atTop, 0 < u n ∧ u n < m.ςStar.toReal :=
      ((hu.mono_right nhdsWithin_le_nhds).eventually (eventually_gt_nhds hς_pos)).and
        (hu.eventually self_mem_nhdsWithin)
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev
    rw [← tendsto_add_atTop_iff_nat N]
    let q : ℕ → Fin J → ℝ := fun n ↦ Function.update p k (u (n + N))
    have hq_dom : ∀ n, q n ∈ m.priceDomain := fun n ↦ by
      obtain ⟨h0, hlt_r⟩ := hN (n + N) (Nat.le_add_left N n)
      refine m.mem_priceDomain_update hp k h0 ?_
      rw [← ENNReal.ofReal_toReal hς]
      exact (ENNReal.ofReal_lt_ofReal_iff hς_pos).mpr hlt_r
    have hq_lt : Tendsto (fun n ↦ q n k) atTop (𝓝[<] m.ςStar.toReal) :=
      (hu.comp (tendsto_add_atTop_nat N)).congr fun n ↦ by simp [q]
    exact m.tendsto_combinedGrad_zero_of_linearGrowth hm hl hdvl k hq_dom
      (fun htop ↦ absurd htop hς) (fun _ ↦ hq_lt) fun j _ ↦
        ⟨0, m.ςStar.toReal, fun n ↦ by
          have hpj_lt : q n j < m.ςStar.toReal := by
            rw [← ENNReal.ofReal_lt_ofReal_iff hς_pos, ENNReal.ofReal_toReal hς]
            exact ((m.mem_priceDomain_iff.mp (hq_dom n)) j).2
          linarith⟩

/-- When `ς_* < ∞`, `(D_k \hat{\pi}_{f(k)})(p) → 0` uniformly over all `p ∈ priceDomain` as
`p_k ↑ ς_*`. -/
theorem tendsto_combinedGrad_zero_of_ςStar_ne_top (hς : m.ςStar ≠ ⊤) (hm : m.IsMixedLogitUtility)
    (hl : m.HasLeibnizRuleCondition) (hdvl : m.HasDominatedVanishingLambda) (k : Fin J) :
    Tendsto (fun p : m.priceDomain ↦ m.combinedGrad p.1 k)
      (comap (fun p : m.priceDomain ↦ p.1 k) (𝓝[<] m.ςStar.toReal)) (nhds 0) := by
  rw [Filter.tendsto_iff_seq_tendsto]
  intro u hu
  have hς_pos := ENNReal.toReal_pos m.ςStar_pos.ne' hς
  exact m.tendsto_combinedGrad_zero_of_linearGrowth hm hl hdvl k (fun n ↦ (u n).2)
    (fun htop ↦ absurd htop hς) (fun _ ↦ tendsto_comap_iff.mp hu) fun j _ ↦
      ⟨0, m.ςStar.toReal, fun n ↦ by
        have hpj_lt : (u n).1 j < m.ςStar.toReal := by
          rw [← ENNReal.ofReal_lt_ofReal_iff hς_pos, ENNReal.ofReal_toReal hς]
          exact ((m.mem_priceDomain_iff.mp (u n).2) j).2
        linarith⟩

/-- When `ς_* = ∞` and `HasBoundedOmegaProducts L` holds (together with
`HasStrictlyNegUtilityDeriv`), `(D_k \hat{\pi}_{f(k)})(p) → 0` uniformly over all
`p ∈ priceDomain` as `p_k → ∞`. -/
theorem tendsto_combinedGrad_zero_of_hasBoundedOmegaProducts (hς : m.ςStar = ⊤)
    (hm : m.IsMixedLogitUtility) (hl : m.HasLeibnizRuleCondition)
    (hsneg : m.HasStrictlyNegUtilityDeriv) (hdvl : m.HasDominatedVanishingLambda)
    {L : ℝ} (hω : m.HasBoundedOmegaProducts L) (k : Fin J) :
    Tendsto (fun p : m.priceDomain ↦ m.combinedGrad p.1 k)
      (comap (fun p : m.priceDomain ↦ p.1 k) atTop) (nhds 0) := by
  rw [Filter.tendsto_iff_seq_tendsto]
  intro u hu
  have hu_top : Tendsto (fun n ↦ (u n).1 k) atTop atTop := tendsto_comap_iff.mp hu
  obtain ⟨hlam_mul, hlam⟩ := m.tendsto_mul_abs_lambdaDiag_zero_seq hm hl hdvl k
    (fun n ↦ (u n).2) (fun _ ↦ hu_top) (fun hne ↦ absurd hς hne)
  have hP := m.tendsto_choiceProb_zero_seq hm k (fun _ ↦ hu_top) (fun hne ↦ absurd hς hne)
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun n ↦ ?_)
    (by simpa using ((hlam_mul.add (hlam.const_mul (m.cost k))).add (hlam.const_mul L)).add hP)
  have hp := (u n).2
  have hlam_ne := m.lambdaDiag_ne_zero_of_mem_priceDomain hm hl hsneg hp
  have hcg := congr_fun (m.combinedGrad_eq_intraFirmJac_transpose_mulVec_add_of_contDiffOn
    (m.contDiffOn_choiceProbVec_of_hasLeibnizRuleCondition hm hl) hp) k
  rw [m.intraFirmJac_transpose_eq hm hl hsneg hp, Matrix.mul_sub, Matrix.mul_one,
    Matrix.sub_mulVec, ← Matrix.mulVec_mulVec] at hcg
  simp only [Pi.add_apply, Pi.sub_apply, lambdaMat_def, Matrix.mulVec_diagonal,
    choiceProbVec_apply] at hcg
  have hpk_pos := ((m.mem_priceDomain_iff.mp hp) k).1
  have habs_pc : |(u n).1 k - m.cost k| ≤ (u n).1 k + m.cost k := by
    rw [abs_le]; constructor <;> linarith [m.cost_nonneg k]
  have hom_le : |(m.omegaMat (u n).1 *ᵥ ((u n).1 - m.cost)) k| ≤ L :=
    (norm_le_pi_norm (m.omegaMat (u n).1 *ᵥ ((u n).1 - m.cost)) k).trans (hω.2 (u n).1 hp)
  change |m.combinedGrad (u n).1 k| ≤ _
  rw [hcg]
  calc |m.lambdaDiag (u n).1 k * ((u n).1 k - m.cost k) -
          m.lambdaDiag (u n).1 k * (m.omegaMat (u n).1 *ᵥ ((u n).1 - m.cost)) k +
          m.choiceProb k (u n).1|
      ≤ |m.lambdaDiag (u n).1 k| * |(u n).1 k - m.cost k| +
          |m.lambdaDiag (u n).1 k| * |(m.omegaMat (u n).1 *ᵥ ((u n).1 - m.cost)) k| +
          m.choiceProb k (u n).1 := by
        refine (abs_add_le _ _).trans (add_le_add (abs_sub _ _)
          (abs_of_nonneg (m.choiceProb_nonneg k (u n).1)).le) |>.trans ?_
        simp only [abs_mul]; exact le_rfl
    _ ≤ |m.lambdaDiag (u n).1 k| * ((u n).1 k + m.cost k) +
          |m.lambdaDiag (u n).1 k| * L + m.choiceProb k (u n).1 :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_left habs_pc (abs_nonneg _))
          (mul_le_mul_of_nonneg_left hom_le (abs_nonneg _))) le_rfl
    _ = ((u n).1 k * |m.lambdaDiag (u n).1 k| + m.cost k * |m.lambdaDiag (u n).1 k| +
          L * |m.lambdaDiag (u n).1 k|) + m.choiceProb k (u n).1 := by ring

end VanishingLambdaLemma

end MixedLogitModel

end LinearSimpleLogitAndVanishingDerivatives

end Papers.arxiv_1012_5836
end
