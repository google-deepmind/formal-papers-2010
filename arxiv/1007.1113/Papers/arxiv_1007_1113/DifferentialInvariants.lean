module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mehdi Nadjafikhah, Saeed Dodangeh, "Group
   analysis for generalized reaction-diffusion convection equation", arXiv:1007.1113v1,
   https://arxiv.org/abs/1007.1113v1. Original paper copyright (c) 2010 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1007_1113.SpecialCases
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Zero-Order Differential Invariants and Similarity Reductions (Section 4)

Formalization of Section 4 ("Resulted differential invariants") of Mehdi Nadjafikhah and
Saeed Dodangeh, "Group analysis for generalized reaction-diffusion convection equation",
`arXiv:1007.1113v1` (`EG.tex`), under standard Lean axioms:

1. **Invariant pairs and gradient independence**: `IsInvariantPairOn` and
   `IsIndependentInvariantPairOn` (nonvanishing of at least one `2 × 2` Jacobian minor of
   `(r, w)` with respect to `(x, t, u)`).
2. **Characteristic equations and Table 2**: verification of zero-order invariance and gradient
   independence across all nine generator entries of Table 2 (Cases A, B, C, and D), together with
   the Case B and Case C characteristic ratios and the Case A `X₁` invariant repair
   (`w = u e^{-a t}` vs printed `w = u - a t`).
3. **Invariant similarity reductions**:
   * Case B, `X₁ = -t ∂_t + x ∂_x - u ∂_u`: invariant graph condition for `u(x, t) = w(x t) / x`,
     derivative formulas `u_t`, `u_x`, `u_{xx}`, the exact reduced ODE `caseBReducedEq`, and a
     counterexample (`not_caseB_X1_reduced_paper`) to the printed ODE in `EG.tex`.
   * Case C, `X₁ = -(1/b) x e^{b t} ∂_x + e^{b t} ∂_u`: invariant graph condition for
     `u(x, t) = w(t) - b ln x`, derivative formulas `u_t = w_r`, `u_x = -b / x`, `u_{xx} = b / x²`,
     cancellation of `ln x` under the repaired reaction `k(x, u) = c + b u`
     (`caseC_X1_reduced_eq_repaired`), residual `2 b² ln x` under `k(x, u) = c - b u`
     (`caseC_X1_reduced_eq_paper`), and a counterexample (`not_caseC_X1_reduced_paper`) to the
     printed ODE `w_r = c + a b - 2 a`.

## Main declarations

* `IsInvariantPairOn`, `IsIndependentInvariantPairOn`.
* `caseA_X1_paper_invariantPair`, `not_isInvariant_caseAX1_repaired_sub`,
  `caseA_X1_repaired_invariantPair`, `caseA_X2_invariantPair`, `caseA_X3_paper_invariantPair`,
  `caseA_X3_repaired_invariantPair`.
* `caseB_X1_characteristic_ratios`, `caseB_X1_invariantPair`, `caseB_X2_invariantPair`.
* `caseC_X1_characteristic_ratios`, `caseC_X1_invariantPair`, `caseC_X2_invariantPair`.
* `caseD_X1_invariantPair`, `caseD_X2_invariantPair`.
* `caseBAnsatz`, `isInvariantSurfaceOn_caseBAnsatz`, `caseBAnsatz_derivs`, `caseBReducedEq`,
  `caseB_X1_reduced_eq`, `not_caseB_X1_reduced_paper`.
* `caseCAnsatz`, `isInvariantSurfaceOn_caseCAnsatz`, `caseCAnsatz_derivs`,
  `caseCReducedEqRepaired`, `caseC_X1_reduced_eq_repaired`, `caseC_X1_reduced_eq_paper`,
  `not_caseC_X1_reduced_paper`.

## Source correspondence

* `EG.tex`, Section 4 (lines 183–244) and Table 2 (lines 200–218).

## Formalization notes

* Section 4, Case C characteristic ratio (`EG.tex`, line 196): `EG.tex` prints
  `\frac{b\,dx}{x\exp(b t)} = \frac{dt}{0} = \frac{du}{\exp(b t)}` (omitting the minus sign from
  `X₁ = -\frac{1}{b} x e^{bt}\partial_x + e^{bt}\partial_u`), while integrating to `r = t` and
  `w = u + b \ln x` (`caseC_X1_invariantPair`).
* Section 4, Table 2, Case A `X₁` (`EG.tex`, line 204): `EG.tex` lists `w = u - a t` (invariant
  under the misprinted `caseAX1_paper`, see `caseA_X1_paper_invariantPair`), whereas the repaired
  generator `caseAX1_repaired` admits `w = u e^{-a t}` (`caseA_X1_repaired_invariantPair`).
* Section 4, Case B `X₁`-reduced equation (`EG.tex`, lines 227–234): the true reduced ODE is
  `caseBReducedEq` (`caseB_X1_reduced_eq`), whereas line 233 prints a mismatched polynomial
  expression (`not_caseB_X1_reduced_paper`).
* Section 4, Case C `X₁`-reduced equation (`EG.tex`, lines 236–243): for `u(x, t) = w(t) - b \ln x`,
  `u_x = -b / x` and `u_{xx} = b / x²` (lines 238–239 omit `b`), and for `k(x, u) = c + b u` the
  true reduced ODE is `w_r = c - a b e^{-w / b}` (`caseC_X1_reduced_eq_repaired`), rather than
  `w_r = c + a b - 2 a` (`not_caseC_X1_reduced_paper`).
-/

public section

open Filter Topology
open scoped ContDiff

namespace Papers.arxiv_1007_1113

open EvolutionSymmetry

/-! ### 1. Invariant pairs and functional independence -/

/-- A pair `(r, w)` of functions on base space `ℝ × ℝ × ℝ` is jointly infinitesimally invariant
under a point vector field `X` on `U` if `X(r) = 0` and `X(w) = 0` everywhere on `U`. -/
def IsInvariantPairOn (U : Set (ℝ × ℝ × ℝ)) (X : PointVectorField2D)
    (r w : ℝ × ℝ × ℝ → ℝ) : Prop :=
  X.IsInvariantFuncOn U r ∧ X.IsInvariantFuncOn U w

lemma isInvariantPairOn_def (U : Set (ℝ × ℝ × ℝ)) (X : PointVectorField2D)
    (r w : ℝ × ℝ × ℝ → ℝ) :
    IsInvariantPairOn U X r w = (X.IsInvariantFuncOn U r ∧ X.IsInvariantFuncOn U w) := by rfl

@[simp, grind =]
lemma isInvariantPairOn_iff (U : Set (ℝ × ℝ × ℝ)) (X : PointVectorField2D)
    (r w : ℝ × ℝ × ℝ → ℝ) :
    IsInvariantPairOn U X r w ↔ X.IsInvariantFuncOn U r ∧ X.IsInvariantFuncOn U w := Iff.rfl

/-- Functional independence of `(r, w)` on `U`: at every point `p ∈ U`, the `2 × 3` Jacobian
matrix of `(r, w)` with respect to `(x, t, u)` has rank `2` (at least one `2 × 2` minor is
nonzero). -/
def IsIndependentInvariantPairOn (U : Set (ℝ × ℝ × ℝ)) (r w : ℝ × ℝ × ℝ → ℝ) : Prop :=
  ∀ p ∈ U,
    partialX r p * partialT w p - partialT r p * partialX w p ≠ 0 ∨
    partialX r p * partialU w p - partialU r p * partialX w p ≠ 0 ∨
    partialT r p * partialU w p - partialU r p * partialT w p ≠ 0

lemma isIndependentInvariantPairOn_def (U : Set (ℝ × ℝ × ℝ)) (r w : ℝ × ℝ × ℝ → ℝ) :
    IsIndependentInvariantPairOn U r w =
      (∀ p ∈ U,
        partialX r p * partialT w p - partialT r p * partialX w p ≠ 0 ∨
        partialX r p * partialU w p - partialU r p * partialX w p ≠ 0 ∨
        partialT r p * partialU w p - partialU r p * partialT w p ≠ 0) := by rfl

section Helpers

private lemma diffAt_coordX (p : ℝ × ℝ × ℝ) :
    DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ ↦ q.1) p := differentiableAt_fst

private lemma diffAt_coordT (p : ℝ × ℝ × ℝ) :
    DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ ↦ q.2.1) p :=
  differentiableAt_fst.comp p differentiableAt_snd

private lemma diffAt_coordU (p : ℝ × ℝ × ℝ) :
    DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ ↦ q.2.2) p :=
  differentiableAt_snd.comp p differentiableAt_snd

private lemma partialT_u_sub_at (a : ℝ) (p : ℝ × ℝ × ℝ) :
    partialT (fun q : ℝ × ℝ × ℝ ↦ q.2.2 - a * q.2.1) p = -a := by
  rw [partialT_def]
  change deriv (fun τ : ℝ ↦ p.2.2 - a * τ) p.2.1 = _
  have h1 : HasDerivAt (fun τ : ℝ ↦ p.2.2 - a * τ) (0 - a * 1) p.2.1 :=
    (hasDerivAt_const p.2.1 p.2.2).sub ((hasDerivAt_id' p.2.1).const_mul a)
  rw [h1.deriv]; ring

private lemma partialU_u_sub_at (a : ℝ) (p : ℝ × ℝ × ℝ) :
    partialU (fun q : ℝ × ℝ × ℝ ↦ q.2.2 - a * q.2.1) p = 1 := by
  rw [partialU_def]
  change deriv (fun τ : ℝ ↦ τ - a * p.2.1) p.2.2 = _
  simp

private lemma partialT_u_exp_t (a : ℝ) (p : ℝ × ℝ × ℝ) :
    partialT (fun q : ℝ × ℝ × ℝ ↦ q.2.2 * Real.exp (-a * q.2.1)) p =
      p.2.2 * (-a * Real.exp (-a * p.2.1)) := by
  rw [partialT_def]
  change deriv (fun τ : ℝ ↦ p.2.2 * Real.exp (-a * τ)) p.2.1 = _
  have h1 : HasDerivAt (fun τ : ℝ ↦ -a * τ) (-a) p.2.1 := by
    simpa using (hasDerivAt_id' p.2.1).const_mul (-a)
  rw [(h1.exp.const_mul p.2.2).deriv]; ring

private lemma partialU_u_exp_t (a : ℝ) (p : ℝ × ℝ × ℝ) :
    partialU (fun q : ℝ × ℝ × ℝ ↦ q.2.2 * Real.exp (-a * q.2.1)) p = Real.exp (-a * p.2.1) := by
  rw [partialU_def]
  change deriv (fun τ : ℝ ↦ τ * Real.exp (-a * p.2.1)) p.2.2 = _
  simp

private lemma partialX_log_x {p : ℝ × ℝ × ℝ} (hx : 0 < p.1) :
    partialX (fun q : ℝ × ℝ × ℝ ↦ Real.log q.1) p = p.1⁻¹ := by
  rw [partialX_def]
  change deriv Real.log p.1 = _
  exact (Real.hasDerivAt_log hx.ne').deriv

private lemma partialT_log_x (p : ℝ × ℝ × ℝ) :
    partialT (fun q : ℝ × ℝ × ℝ ↦ Real.log q.1) p = 0 := by
  rw [partialT_def]; simp

private lemma partialU_log_x (p : ℝ × ℝ × ℝ) :
    partialU (fun q : ℝ × ℝ × ℝ ↦ Real.log q.1) p = 0 := by
  rw [partialU_def]; simp

end Helpers

/-! ### 2. Characteristic equations and Table 2 differential invariants -/

section Table2

/-- Table 2, Case A (`X₁` printed): `(r, w) = (x, u - a t)` is an independent invariant pair for
`caseAX1_paper a = e^{a t} ∂_t + a e^{a t} ∂_u`. -/
theorem caseA_X1_paper_invariantPair (a : ℝ) :
    IsInvariantPairOn Set.univ (caseAX1_paper a) (fun p ↦ p.1) (fun p ↦ p.2.2 - a * p.2.1) ∧
      IsIndependentInvariantPairOn Set.univ (fun p ↦ p.1) (fun p ↦ p.2.2 - a * p.2.1) := by
  rw [isInvariantPairOn_iff, PointVectorField2D.isInvariantFuncOn_iff,
    PointVectorField2D.isInvariantFuncOn_iff]
  refine ⟨⟨fun p _ ↦ ?_, fun p _ ↦ ?_⟩, fun p _ ↦ Or.inr (Or.inl ?_)⟩
  · rw [PointVectorField2D.actionBase_eq_coord_sum _ (diffAt_coordX p), caseAX1_paper_def]; simp
  · have hd : DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ ↦ q.2.2 - a * q.2.1) p :=
      (diffAt_coordU p).sub ((differentiableAt_const a).mul (diffAt_coordT p))
    rw [PointVectorField2D.actionBase_eq_coord_sum _ hd, caseAX1_paper_def]
    simp only [partialT_u_sub_at, partialU_u_sub_at, Pi.zero_apply, zero_mul, zero_add]
    ring
  · simp [partialU_u_sub_at]

/-- For `a ≠ 0`, `w(x, t, u) = u - a t` is not invariant under the repaired generator
`caseAX1_repaired a = e^{a t} ∂_t + a u e^{a t} ∂_u` on `domainA`. -/
theorem not_isInvariant_caseAX1_repaired_sub {a : ℝ} (ha : a ≠ 0) :
    ¬ (caseAX1_repaired a).IsInvariantFuncOn domainA (fun p ↦ p.2.2 - a * p.2.1) := by
  rw [PointVectorField2D.isInvariantFuncOn_iff]
  intro hinv
  have hp : ((1 : ℝ), (0 : ℝ), (2 : ℝ)) ∈ domainA := by simp [mem_domainA_iff]
  have h0 := hinv ((1 : ℝ), (0 : ℝ), (2 : ℝ)) hp
  have hd : DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ ↦ q.2.2 - a * q.2.1)
      ((1 : ℝ), (0 : ℝ), (2 : ℝ)) :=
    (diffAt_coordU _).sub ((differentiableAt_const a).mul (diffAt_coordT _))
  rw [PointVectorField2D.actionBase_eq_coord_sum _ hd, caseAX1_repaired_def] at h0
  simp only [partialT_u_sub_at, partialU_u_sub_at, Pi.zero_apply, zero_mul, zero_add,
    mul_zero, Real.exp_zero, one_mul, mul_one] at h0
  ring_nf at h0
  exact ha h0

/-- Table 2, Case A (`X₁` repaired): `(r, w) = (x, u e^{-a t})` is an independent invariant pair
for `caseAX1_repaired a = e^{a t} ∂_t + a u e^{a t} ∂_u` on `ℝ³`. -/
theorem caseA_X1_repaired_invariantPair (a : ℝ) :
    IsInvariantPairOn Set.univ (caseAX1_repaired a) (fun p ↦ p.1)
        (fun p ↦ p.2.2 * Real.exp (-a * p.2.1)) ∧
      IsIndependentInvariantPairOn Set.univ (fun p ↦ p.1)
        (fun p ↦ p.2.2 * Real.exp (-a * p.2.1)) := by
  rw [isInvariantPairOn_iff, PointVectorField2D.isInvariantFuncOn_iff,
    PointVectorField2D.isInvariantFuncOn_iff]
  refine ⟨⟨fun p _ ↦ ?_, fun p _ ↦ ?_⟩, fun p _ ↦ Or.inr (Or.inl ?_)⟩
  · rw [PointVectorField2D.actionBase_eq_coord_sum _ (diffAt_coordX p), caseAX1_repaired_def]; simp
  · have hd : DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ ↦ q.2.2 * Real.exp (-a * q.2.1)) p :=
      (diffAt_coordU p).mul ((differentiableAt_const (-a)).mul (diffAt_coordT p)).exp
    rw [PointVectorField2D.actionBase_eq_coord_sum _ hd, caseAX1_repaired_def]
    simp only [partialT_u_exp_t, partialU_u_exp_t, Pi.zero_apply, zero_mul, zero_add]
    have hexp : Real.exp (a * p.2.1) * Real.exp (-a * p.2.1) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    calc Real.exp (a * p.2.1) * (p.2.2 * (-a * Real.exp (-a * p.2.1))) +
          a * p.2.2 * Real.exp (a * p.2.1) * Real.exp (-a * p.2.1)
        = a * p.2.2 * (Real.exp (a * p.2.1) * Real.exp (-a * p.2.1)) -
          a * p.2.2 * (Real.exp (a * p.2.1) * Real.exp (-a * p.2.1)) := by ring
      _ = 0 := sub_self _
  · have hpu : partialU (fun q : ℝ × ℝ × ℝ ↦ q.2.2 * Real.exp (-a * q.2.1)) p =
        Real.exp (-a * p.2.1) := partialU_u_exp_t a p
    simp only [partialX_fst, one_mul, partialU_fst, zero_mul, sub_zero, hpu, ne_eq,
      Real.exp_ne_zero, not_false_eq_true]

/-- Table 2, Case A (`X₂ = ∂_t`): `(r, w) = (x, u)` is an independent invariant pair on `ℝ³`. -/
theorem caseA_X2_invariantPair :
    IsInvariantPairOn Set.univ caseAX2 (fun p ↦ p.1) (fun p ↦ p.2.2) ∧
      IsIndependentInvariantPairOn Set.univ (fun p ↦ p.1) (fun p ↦ p.2.2) := by
  rw [isInvariantPairOn_iff, PointVectorField2D.isInvariantFuncOn_iff,
    PointVectorField2D.isInvariantFuncOn_iff]
  refine ⟨⟨fun p _ ↦ ?_, fun p _ ↦ ?_⟩, fun p _ ↦ Or.inr (Or.inl ?_)⟩
  · rw [PointVectorField2D.actionBase_eq_coord_sum _ (diffAt_coordX p), caseAX2_def]; simp
  · rw [PointVectorField2D.actionBase_eq_coord_sum _ (diffAt_coordU p), caseAX2_def]; simp
  · simp

/-- Table 2, Case A (`X₃` printed `√x ∂_x`): `(r, w) = (t, u)` is an independent invariant pair on
`{p | 0 < p.1}`. -/
theorem caseA_X3_paper_invariantPair :
    IsInvariantPairOn {p : ℝ × ℝ × ℝ | 0 < p.1} caseAX3_paper (fun p ↦ p.2.1) (fun p ↦ p.2.2) ∧
      IsIndependentInvariantPairOn {p : ℝ × ℝ × ℝ | 0 < p.1} (fun p ↦ p.2.1) (fun p ↦ p.2.2) := by
  rw [isInvariantPairOn_iff, PointVectorField2D.isInvariantFuncOn_iff,
    PointVectorField2D.isInvariantFuncOn_iff]
  refine ⟨⟨fun p _ ↦ ?_, fun p _ ↦ ?_⟩, fun p _ ↦ Or.inr (Or.inr ?_)⟩
  · rw [PointVectorField2D.actionBase_eq_coord_sum _ (diffAt_coordT p), caseAX3_paper_def]; simp
  · rw [PointVectorField2D.actionBase_eq_coord_sum _ (diffAt_coordU p), caseAX3_paper_def]; simp
  · simp

/-- Table 2, Case A (`X₃` repaired `x ∂_x - u ∂_u`): `(r, w) = (t, x u)` is an independent
invariant pair on `{p | p.1 ≠ 0}`. -/
theorem caseA_X3_repaired_invariantPair :
    IsInvariantPairOn Set.univ caseAX3_repaired (fun p ↦ p.2.1) (fun p ↦ p.1 * p.2.2) ∧
      IsIndependentInvariantPairOn {p : ℝ × ℝ × ℝ | p.1 ≠ 0} (fun p ↦ p.2.1)
        (fun p ↦ p.1 * p.2.2) := by
  rw [isInvariantPairOn_iff, PointVectorField2D.isInvariantFuncOn_iff,
    PointVectorField2D.isInvariantFuncOn_iff]
  refine ⟨⟨fun p _ ↦ ?_, fun p _ ↦ ?_⟩, fun p hp ↦ Or.inr (Or.inr ?_)⟩
  · rw [PointVectorField2D.actionBase_eq_coord_sum _ (diffAt_coordT p), caseAX3_repaired_def]
    simp
  · have hd : DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ ↦ q.1 * q.2.2) p :=
      (diffAt_coordX p).mul (diffAt_coordU p)
    rw [PointVectorField2D.actionBase_eq_coord_sum _ hd, caseAX3_repaired_def]
    simp [partialX_mul (diffAt_coordX p) (diffAt_coordU p),
      partialT_mul (diffAt_coordX p) (diffAt_coordU p),
      partialU_mul (diffAt_coordX p) (diffAt_coordU p)]
    ring
  · simp only [partialT_snd_fst, partialU_mul (diffAt_coordX p) (diffAt_coordU p),
      partialU_fst, zero_mul, partialU_snd_snd, mul_one, zero_add, one_mul, partialU_snd_fst,
      partialT_mul (diffAt_coordX p) (diffAt_coordU p), partialT_fst,
      partialT_snd_snd, sub_zero, ne_eq]
    exact hp

/-- Section 4 characteristic ratio equations for Case B (`X₁ = -t ∂_t + x ∂_x - u ∂_u`):
`dx / x = dt / (-t) = du / (-u)` and invariant relation `u / t = (x u) / (x t)`. -/
theorem caseB_X1_characteristic_ratios (p : ℝ × ℝ × ℝ) :
    p.1 * caseBX1.eta p = -p.2.1 * caseBX1.xi p ∧
      p.1 * caseBX1.phi p = -p.2.2 * caseBX1.xi p ∧
      (p.1 ≠ 0 → p.2.1 ≠ 0 → p.2.2 / p.2.1 = (p.1 * p.2.2) / (p.1 * p.2.1)) := by
  refine ⟨?_, ?_, fun hx ht ↦ ?_⟩
  · simp [caseBX1_def]; ring
  · simp [caseBX1_def]; ring
  · field_simp

/-- Table 2, Case B (`X₁ = -t ∂_t + x ∂_x - u ∂_u`): `(r, w) = (x t, x u)` is an independent
invariant pair on `{p | p.1 ≠ 0}`. -/
theorem caseB_X1_invariantPair :
    IsInvariantPairOn Set.univ caseBX1 (fun p ↦ p.1 * p.2.1) (fun p ↦ p.1 * p.2.2) ∧
      IsIndependentInvariantPairOn {p : ℝ × ℝ × ℝ | p.1 ≠ 0} (fun p ↦ p.1 * p.2.1)
        (fun p ↦ p.1 * p.2.2) := by
  rw [isInvariantPairOn_iff, PointVectorField2D.isInvariantFuncOn_iff,
    PointVectorField2D.isInvariantFuncOn_iff]
  refine ⟨⟨fun p _ ↦ ?_, fun p _ ↦ ?_⟩, fun p hp ↦ Or.inr (Or.inr ?_)⟩
  · have hd : DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ ↦ q.1 * q.2.1) p :=
      (diffAt_coordX p).mul (diffAt_coordT p)
    rw [PointVectorField2D.actionBase_eq_coord_sum _ hd, caseBX1_def]
    simp [partialX_mul (diffAt_coordX p) (diffAt_coordT p),
      partialT_mul (diffAt_coordX p) (diffAt_coordT p),
      partialU_mul (diffAt_coordX p) (diffAt_coordT p)]
    ring
  · have hd : DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ ↦ q.1 * q.2.2) p :=
      (diffAt_coordX p).mul (diffAt_coordU p)
    rw [PointVectorField2D.actionBase_eq_coord_sum _ hd, caseBX1_def]
    simp [partialX_mul (diffAt_coordX p) (diffAt_coordU p),
      partialT_mul (diffAt_coordX p) (diffAt_coordU p),
      partialU_mul (diffAt_coordX p) (diffAt_coordU p)]
    ring
  · simp only [partialT_mul (diffAt_coordX p) (diffAt_coordT p), partialT_fst,
      zero_mul, partialT_snd_fst, mul_one, zero_add,
      partialU_mul (diffAt_coordX p) (diffAt_coordU p), partialU_fst,
      partialU_snd_snd, partialU_mul (diffAt_coordX p) (diffAt_coordT p),
      partialU_snd_fst, partialT_mul (diffAt_coordX p) (diffAt_coordU p),
      partialT_snd_snd, mul_zero, sub_zero, ne_eq]
    convert mul_ne_zero hp hp using 1

/-- Table 2, Case B (`X₂ = ∂_t`): `(r, w) = (x, u)` is an independent invariant pair on `ℝ³`. -/
theorem caseB_X2_invariantPair :
    IsInvariantPairOn Set.univ caseBX2 (fun p ↦ p.1) (fun p ↦ p.2.2) ∧
      IsIndependentInvariantPairOn Set.univ (fun p ↦ p.1) (fun p ↦ p.2.2) := by
  rw [isInvariantPairOn_iff, PointVectorField2D.isInvariantFuncOn_iff,
    PointVectorField2D.isInvariantFuncOn_iff]
  refine ⟨⟨fun p _ ↦ ?_, fun p _ ↦ ?_⟩, fun p _ ↦ Or.inr (Or.inl ?_)⟩
  · rw [PointVectorField2D.actionBase_eq_coord_sum _ (diffAt_coordX p), caseBX2_def]; simp
  · rw [PointVectorField2D.actionBase_eq_coord_sum _ (diffAt_coordU p), caseBX2_def]; simp
  · simp

/-- Section 4 characteristic ratio equations for Case C
(`X₁ = -(1/b) x e^{b t} ∂_x + e^{b t} ∂_u`, `b ≠ 0`): `η = 0` and
`-b · ξ = x · φ` (with ratio `(-b) / (x e^{b t}) = 1 / e^{b t}` when `x ≠ 0`). -/
theorem caseC_X1_characteristic_ratios {b : ℝ} (hb : b ≠ 0) (p : ℝ × ℝ × ℝ) :
    (caseCX1 b).eta p = 0 ∧
      -b * (caseCX1 b).xi p = p.1 * (caseCX1 b).phi p ∧
      (p.1 ≠ 0 → (-b * (caseCX1 b).xi p) / (p.1 * Real.exp (b * p.2.1)) =
        (caseCX1 b).phi p / Real.exp (b * p.2.1)) := by
  rw [caseCX1_def]
  refine ⟨rfl, ?_, fun hx ↦ ?_⟩
  · dsimp only; field_simp
  · dsimp only
    have hexp : Real.exp (b * p.2.1) ≠ 0 := Real.exp_ne_zero _
    field_simp

/-- Table 2, Case C (`X₁ = -(1/b) x e^{b t} ∂_x + e^{b t} ∂_u`, `b ≠ 0`):
`(r, w) = (t, u + b ln x)` is an independent invariant pair on `{p | 0 < p.1}`. -/
theorem caseC_X1_invariantPair {b : ℝ} (hb : b ≠ 0) :
    IsInvariantPairOn {p : ℝ × ℝ × ℝ | 0 < p.1} (caseCX1 b) (fun p ↦ p.2.1)
        (fun p ↦ p.2.2 + b * Real.log p.1) ∧
      IsIndependentInvariantPairOn {p : ℝ × ℝ × ℝ | 0 < p.1} (fun p ↦ p.2.1)
        (fun p ↦ p.2.2 + b * Real.log p.1) := by
  rw [isInvariantPairOn_iff, PointVectorField2D.isInvariantFuncOn_iff,
    PointVectorField2D.isInvariantFuncOn_iff]
  refine ⟨⟨fun p _ ↦ ?_, fun p hp ↦ ?_⟩, fun p hp ↦ Or.inr (Or.inr ?_)⟩
  · rw [PointVectorField2D.actionBase_eq_coord_sum _ (diffAt_coordT p), caseCX1_def]; simp
  · have hx : p.1 ≠ 0 := hp.ne'
    have hlog : DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ ↦ Real.log q.1) p :=
      (Real.differentiableAt_log hx).comp p (diffAt_coordX p)
    have hdx : DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ ↦ b * Real.log q.1) p :=
      (differentiableAt_const b).mul hlog
    have hsum : DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ ↦ q.2.2 + b * Real.log q.1) p :=
      (diffAt_coordU p).add hdx
    rw [PointVectorField2D.actionBase_eq_coord_sum _ hsum, caseCX1_def]
    simp only [partialX_add (diffAt_coordU p) hdx,
      partialT_add (diffAt_coordU p) hdx, partialU_add (diffAt_coordU p) hdx,
      partialX_snd_snd, partialT_snd_snd, partialU_snd_snd, zero_add,
      partialX_smul, partialX_log_x hp, partialT_smul, partialU_smul,
      partialT_log_x, partialU_log_x, Pi.zero_apply, mul_zero, add_zero]
    field_simp
    ring
  · have hx : p.1 ≠ 0 := hp.ne'
    have hlog : DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ ↦ Real.log q.1) p :=
      (Real.differentiableAt_log hx).comp p (diffAt_coordX p)
    have hdu : DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ ↦ b * Real.log q.1) p :=
      (differentiableAt_const b).mul hlog
    simp [partialU_add (diffAt_coordU p) hdu, partialU_log_x]

/-- Table 2, Case C (`X₂ = ∂_t`): `(r, w) = (x, u)` is an independent invariant pair on `ℝ³`. -/
theorem caseC_X2_invariantPair :
    IsInvariantPairOn Set.univ caseCX2 (fun p ↦ p.1) (fun p ↦ p.2.2) ∧
      IsIndependentInvariantPairOn Set.univ (fun p ↦ p.1) (fun p ↦ p.2.2) := by
  rw [isInvariantPairOn_iff, PointVectorField2D.isInvariantFuncOn_iff,
    PointVectorField2D.isInvariantFuncOn_iff]
  refine ⟨⟨fun p _ ↦ ?_, fun p _ ↦ ?_⟩, fun p _ ↦ Or.inr (Or.inl ?_)⟩
  · rw [PointVectorField2D.actionBase_eq_coord_sum _ (diffAt_coordX p), caseCX2_def]; simp
  · rw [PointVectorField2D.actionBase_eq_coord_sum _ (diffAt_coordU p), caseCX2_def]; simp
  · simp

/-- Table 2, Case D (`X₁ = ∂_t`): `(r, w) = (x, u)` is an independent invariant pair on `ℝ³`. -/
theorem caseD_X1_invariantPair :
    IsInvariantPairOn Set.univ caseDX1 (fun p ↦ p.1) (fun p ↦ p.2.2) ∧
      IsIndependentInvariantPairOn Set.univ (fun p ↦ p.1) (fun p ↦ p.2.2) := by
  rw [isInvariantPairOn_iff, PointVectorField2D.isInvariantFuncOn_iff,
    PointVectorField2D.isInvariantFuncOn_iff]
  refine ⟨⟨fun p _ ↦ ?_, fun p _ ↦ ?_⟩, fun p _ ↦ Or.inr (Or.inl ?_)⟩
  · rw [PointVectorField2D.actionBase_eq_coord_sum _ (diffAt_coordX p), caseDX1_def]; simp
  · rw [PointVectorField2D.actionBase_eq_coord_sum _ (diffAt_coordU p), caseDX1_def]; simp
  · simp

/-- Table 2, Case D (`X₂ = x ∂_x`): `(r, w) = (t, u)` is an independent invariant pair on `ℝ³`. -/
theorem caseD_X2_invariantPair :
    IsInvariantPairOn Set.univ caseDX2 (fun p ↦ p.2.1) (fun p ↦ p.2.2) ∧
      IsIndependentInvariantPairOn Set.univ (fun p ↦ p.2.1) (fun p ↦ p.2.2) := by
  rw [isInvariantPairOn_iff, PointVectorField2D.isInvariantFuncOn_iff,
    PointVectorField2D.isInvariantFuncOn_iff]
  refine ⟨⟨fun p _ ↦ ?_, fun p _ ↦ ?_⟩, fun p _ ↦ Or.inr (Or.inr ?_)⟩
  · rw [PointVectorField2D.actionBase_eq_coord_sum _ (diffAt_coordT p), caseDX2_def]; simp
  · rw [PointVectorField2D.actionBase_eq_coord_sum _ (diffAt_coordU p), caseDX2_def]; simp
  · simp

end Table2

/-! ### 3. Invariant similarity reduction for Case B (`X₁`) -/

section CaseBReduction

/-- Similarity ansatz `u(x, t) = w(x t) / x` associated with `r = x t`, `w = x u` in Case B. -/
noncomputable def caseBAnsatz (w : ℝ → ℝ) (q : ℝ × ℝ) : ℝ := w (q.1 * q.2) / q.1

lemma caseBAnsatz_def (w : ℝ → ℝ) (q : ℝ × ℝ) : caseBAnsatz w q = w (q.1 * q.2) / q.1 := by rfl

private lemma hasDerivAt_caseBAnsatz_t {w : ℝ → ℝ} (hw : Differentiable ℝ w) {x : ℝ} (hx : x ≠ 0)
    (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ caseBAnsatz w (x, τ)) (deriv w (x * t)) t := by
  have h1 : HasDerivAt (fun τ : ℝ ↦ x * τ) x t := by
    simpa using (hasDerivAt_id' t).const_mul x
  have h2 : HasDerivAt (fun τ : ℝ ↦ w (x * τ)) (deriv w (x * t) * x) t :=
    (hw (x * t)).hasDerivAt.comp t h1
  have h3 : HasDerivAt (fun τ : ℝ ↦ w (x * τ) / x) ((deriv w (x * t) * x) / x) t :=
    h2.div_const x
  have h4 : (deriv w (x * t) * x) / x = deriv w (x * t) := mul_div_cancel_right₀ _ hx
  rw [h4] at h3
  simpa [caseBAnsatz_def] using h3

private lemma hasDerivAt_caseBAnsatz_x {w : ℝ → ℝ} (hw : Differentiable ℝ w) {x : ℝ} (hx : x ≠ 0)
    (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ caseBAnsatz w (τ, t))
      ((x * t * deriv w (x * t) - w (x * t)) / x ^ 2) x := by
  have h1 : HasDerivAt (fun τ : ℝ ↦ τ * t) t x := by
    simpa using (hasDerivAt_id' x).mul_const t
  have h2 : HasDerivAt (fun τ : ℝ ↦ w (τ * t)) (deriv w (x * t) * t) x :=
    (hw (x * t)).hasDerivAt.comp x h1
  have h3 := h2.fun_div (hasDerivAt_id' x) hx
  have h4 : (deriv w (x * t) * t * x - w (x * t) * 1) / x ^ 2 =
      (x * t * deriv w (x * t) - w (x * t)) / x ^ 2 := by ring
  rw [h4] at h3
  simpa [caseBAnsatz_def] using h3

/-- For any differentiable profile `w : ℝ → ℝ`, the graph of `u(x, t) = w(x t) / x` is invariant
under `caseBX1 = -t ∂_t + x ∂_x - u ∂_u` on `{ (x, t) | x ≠ 0 }`. -/
theorem isInvariantSurfaceOn_caseBAnsatz {w : ℝ → ℝ} (hw : Differentiable ℝ w) :
    caseBX1.IsInvariantSurfaceOn {q : ℝ × ℝ | q.1 ≠ 0} (caseBAnsatz w) := by
  rw [PointVectorField2D.isInvariantSurfaceOn_iff]
  intro x t hx
  change x ≠ 0 at hx
  rw [(hasDerivAt_caseBAnsatz_x hw hx t).deriv, (hasDerivAt_caseBAnsatz_t hw hx t).deriv]
  simp [caseBX1_def, caseBAnsatz_def]
  field_simp
  ring

/-- First and second coordinate derivatives of `u(x, t) = w(x t) / x` for `x ≠ 0`. -/
theorem caseBAnsatz_derivs {w : ℝ → ℝ} (hw : ContDiff ℝ 2 w) {x : ℝ} (hx : x ≠ 0) (t : ℝ) :
    deriv (fun τ : ℝ ↦ caseBAnsatz w (x, τ)) t = deriv w (x * t) ∧
      deriv (fun τ : ℝ ↦ caseBAnsatz w (τ, t)) x =
        (x * t * deriv w (x * t) - w (x * t)) / x ^ 2 ∧
      deriv (fun ξ : ℝ ↦ deriv (fun τ : ℝ ↦ caseBAnsatz w (τ, t)) ξ) x =
        (x ^ 2 * t ^ 2 * deriv (deriv w) (x * t) - 2 * x * t * deriv w (x * t) +
          2 * w (x * t)) / x ^ 3 := by
  have hw1 : Differentiable ℝ w := hw.differentiable (by decide)
  have hdw : Differentiable ℝ (deriv w) :=
    (hw.iterate_deriv' 1 1).differentiable (by decide)
  refine ⟨(hasDerivAt_caseBAnsatz_t hw1 hx t).deriv,
    (hasDerivAt_caseBAnsatz_x hw1 hx t).deriv, ?_⟩
  have heq : (fun ξ : ℝ ↦ deriv (fun τ : ℝ ↦ caseBAnsatz w (τ, t)) ξ) =ᶠ[𝓝 x]
      (fun ξ : ℝ ↦ (ξ * t * deriv w (ξ * t) - w (ξ * t)) / ξ ^ 2) := by
    filter_upwards [isOpen_ne.mem_nhds hx] with ξ hξ
    exact (hasDerivAt_caseBAnsatz_x hw1 hξ t).deriv
  rw [heq.deriv_eq]
  have hmul : HasDerivAt (fun ξ : ℝ ↦ ξ * t) t x := by
    simpa using (hasDerivAt_id' x).mul_const t
  have hw_x : HasDerivAt (fun ξ : ℝ ↦ w (ξ * t)) (deriv w (x * t) * t) x :=
    (hw1 (x * t)).hasDerivAt.comp x hmul
  have hdw_x : HasDerivAt (fun ξ : ℝ ↦ deriv w (ξ * t)) (deriv (deriv w) (x * t) * t) x := by
    rw [← Function.comp_def]
    exact (hdw (x * t)).hasDerivAt.comp x hmul
  have hnum : HasDerivAt (fun ξ : ℝ ↦ ξ * t * deriv w (ξ * t) - w (ξ * t))
      (t * deriv w (x * t) + x * t * (deriv (deriv w) (x * t) * t) - deriv w (x * t) * t) x :=
    (hmul.mul hdw_x).sub hw_x
  have hden : HasDerivAt (fun ξ : ℝ ↦ ξ ^ 2) (2 * x) x := by
    convert (hasDerivAt_id' x).pow 2 using 1
    simp
  have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx
  rw [(hnum.fun_div hden hx2).deriv]
  field_simp
  ring

/-- True `X₁`-reduced ODE residual for Case B (`r = x t`, `w = x u`):
`w_r - (a r² w w_{rr} + a r² w_r² - a w² + b (r w_r - w) / w + w)`. -/
noncomputable def caseBReducedEq (a b : ℝ) (w : ℝ → ℝ) (r : ℝ) : ℝ :=
  deriv w r - (a * r ^ 2 * w r * deriv (deriv w) r + a * r ^ 2 * deriv w r ^ 2 -
    a * w r ^ 2 + b * (r * deriv w r - w r) / w r + w r)

lemma caseBReducedEq_def (a b : ℝ) (w : ℝ → ℝ) (r : ℝ) :
    caseBReducedEq a b w r =
      deriv w r - (a * r ^ 2 * w r * deriv (deriv w) r + a * r ^ 2 * deriv w r ^ 2 -
        a * w r ^ 2 + b * (r * deriv w r - w r) / w r + w r) := by rfl

private lemma partial1_caseBF_pt (a : ℝ) (q : ℝ × ℝ) :
    partial1 (caseBF a) q = 4 * a * q.1 ^ 3 * q.2 := by
  rw [partial1_def]
  have heq : (fun τ : ℝ ↦ caseBF a (τ, q.2)) = fun τ : ℝ ↦ a * τ ^ 4 * q.2 := by
    ext τ; exact caseBF_def a (τ, q.2)
  rw [heq]
  have hp : HasDerivAt (fun τ : ℝ ↦ τ ^ 4) (4 * q.1 ^ 3) q.1 := by
    convert (hasDerivAt_id' q.1).pow 4 using 1; simp
  rw [((hp.const_mul a).mul_const q.2).deriv]; ring

private lemma partial2_caseBF_pt (a : ℝ) (q : ℝ × ℝ) :
    partial2 (caseBF a) q = a * q.1 ^ 4 := by
  rw [partial2_def]
  have heq : (fun τ : ℝ ↦ caseBF a (q.1, τ)) = fun τ : ℝ ↦ a * q.1 ^ 4 * τ := by
    ext τ; exact caseBF_def a (q.1, τ)
  rw [heq]
  have hp : HasDerivAt (fun τ : ℝ ↦ a * q.1 ^ 4 * τ) (a * q.1 ^ 4) q.2 := by
    simpa using ((hasDerivAt_id' q.2).const_mul (a * q.1 ^ 4))
  exact hp.deriv

/-- Evaluation of the Case B G-RDC operator on `u(x, t) = w(x t) / x` (`x ≠ 0`, `w(x t) ≠ 0`)
equals `caseBReducedEq a b w (x * t)`. -/
theorem caseB_X1_reduced_eq (a b : ℝ) {w : ℝ → ℝ} (hw : ContDiff ℝ 2 w)
    {x t : ℝ} (hx : x ≠ 0) (hw0 : w (x * t) ≠ 0) :
    grdcDelta (caseBF a) (caseBH b) caseBK (jet2Ext2D (caseBAnsatz w) x t) =
      caseBReducedEq a b w (x * t) := by
  rcases caseBAnsatz_derivs hw hx t with ⟨hut, hux, huxx⟩
  rw [grdcDelta_def, caseBReducedEq_def, jet2Ext2D_fst, jet2Ext2D_snd_fst, jet2Ext2D_snd_snd_fst,
    hut, hux, huxx]
  simp only [caseBAnsatz_def, partial1_caseBF_pt, partial2_caseBF_pt, caseBF_def, caseBH_def,
    caseBK_def]
  field_simp
  ring

/-- Counterexample showing that the printed `X₁`-reduced ODE in `EG.tex` line 233 does not match
the true reduced ODE `caseBReducedEq` (for `a = 1, b = 1, w ≡ 1, r = 1`, `caseBReducedEq` equals `1`
whereas the printed equation has residual `-5`). -/
theorem not_caseB_X1_reduced_paper :
    let a : ℝ := 1
    let b : ℝ := 1
    let w : ℝ → ℝ := fun _ ↦ 1
    let r : ℝ := 1
    caseBReducedEq a b w r = 1 ∧
      deriv w r - (b + (1 - 4 * a) * w r + (6 * a + a * r ^ 3) * w r ^ 2 +
        (4 * a * r - 2 * a * w r + a * w r * r - 2 * a * r * w r) * deriv w r +
        a * w r * r * (r - a) * deriv (deriv w) r) = -5 := by
  simp [caseBReducedEq_def]
  norm_num

end CaseBReduction

/-! ### 4. Invariant similarity reduction for Case C (`X₁`) -/

section CaseCReduction

/-- Similarity ansatz `u(x, t) = w(t) - b ln x` associated with `r = t`, `w = u + b ln x` in
Case C (`x > 0`). -/
noncomputable def caseCAnsatz (b : ℝ) (w : ℝ → ℝ) (q : ℝ × ℝ) : ℝ := w q.2 - b * Real.log q.1

lemma caseCAnsatz_def (b : ℝ) (w : ℝ → ℝ) (q : ℝ × ℝ) :
    caseCAnsatz b w q = w q.2 - b * Real.log q.1 := by rfl

private lemma hasDerivAt_caseCAnsatz_t (b : ℝ) {w : ℝ → ℝ} (hw : Differentiable ℝ w) (x t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ caseCAnsatz b w (x, τ)) (deriv w t) t := by
  simpa [caseCAnsatz_def] using (hw t).hasDerivAt.sub_const (b * Real.log x)

private lemma hasDerivAt_caseCAnsatz_x (b : ℝ) (w : ℝ → ℝ) {x : ℝ} (hx : 0 < x) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ caseCAnsatz b w (τ, t)) (-b / x) x := by
  have hd : HasDerivAt (fun τ : ℝ ↦ w t - b * Real.log τ) (0 - b * x⁻¹) x :=
    (hasDerivAt_const x (w t)).sub ((Real.hasDerivAt_log hx.ne').const_mul b)
  have heq : 0 - b * x⁻¹ = -b / x := by ring
  rw [heq] at hd
  simpa [caseCAnsatz_def] using hd

/-- For `b ≠ 0` and any differentiable profile `w : ℝ → ℝ`, the graph of
`u(x, t) = w(t) - b ln x` is invariant under `caseCX1 b = -(1/b) x e^{b t} ∂_x + e^{b t} ∂_u` on
`{ (x, t) | 0 < x }`. -/
theorem isInvariantSurfaceOn_caseCAnsatz {b : ℝ} (hb : b ≠ 0) {w : ℝ → ℝ}
    (hw : Differentiable ℝ w) :
    (caseCX1 b).IsInvariantSurfaceOn {q : ℝ × ℝ | 0 < q.1} (caseCAnsatz b w) := by
  rw [PointVectorField2D.isInvariantSurfaceOn_iff]
  intro x t hx
  change 0 < x at hx
  rw [(hasDerivAt_caseCAnsatz_x b w hx t).deriv, (hasDerivAt_caseCAnsatz_t b hw x t).deriv]
  simp only [caseCX1_def, Pi.zero_apply, zero_mul, sub_zero]
  have hx0 : x ≠ 0 := hx.ne'
  field_simp
  ring

/-- First and second coordinate derivatives of `u(x, t) = w(t) - b ln x` for `x > 0`
(correcting the missing factor `b` in `u_x = -b / x` and `u_{xx} = b / x²`). -/
theorem caseCAnsatz_derivs (b : ℝ) {w : ℝ → ℝ} (hw : Differentiable ℝ w) {x : ℝ} (hx : 0 < x)
    (t : ℝ) :
    deriv (fun τ : ℝ ↦ caseCAnsatz b w (x, τ)) t = deriv w t ∧
      deriv (fun τ : ℝ ↦ caseCAnsatz b w (τ, t)) x = -b / x ∧
      deriv (fun ξ : ℝ ↦ deriv (fun τ : ℝ ↦ caseCAnsatz b w (τ, t)) ξ) x = b / x ^ 2 := by
  refine ⟨(hasDerivAt_caseCAnsatz_t b hw x t).deriv,
    (hasDerivAt_caseCAnsatz_x b w hx t).deriv, ?_⟩
  have heq : (fun ξ : ℝ ↦ deriv (fun τ : ℝ ↦ caseCAnsatz b w (τ, t)) ξ) =ᶠ[𝓝 x]
      (fun ξ : ℝ ↦ -b * ξ⁻¹) := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with ξ hξ
    rw [(hasDerivAt_caseCAnsatz_x b w hξ t).deriv]; ring
  rw [heq.deriv_eq]
  have hx0 : x ≠ 0 := hx.ne'
  have hd : HasDerivAt (fun ξ : ℝ ↦ -b * ξ⁻¹) (-b * (-1 / x ^ 2)) x :=
    ((hasDerivAt_id' x).inv hx0).const_mul (-b)
  rw [hd.deriv]
  field_simp

/-- True `X₁`-reduced ODE residual for repaired Case C (`k(x, u) = c + b u`):
`w_r - (c - a b e^{-w / b})`. -/
noncomputable def caseCReducedEqRepaired (a b c : ℝ) (w : ℝ → ℝ) (r : ℝ) : ℝ :=
  deriv w r - (c - a * b * Real.exp (-w r / b))

lemma caseCReducedEqRepaired_def (a b c : ℝ) (w : ℝ → ℝ) (r : ℝ) :
    caseCReducedEqRepaired a b c w r = deriv w r - (c - a * b * Real.exp (-w r / b)) := by rfl

private lemma partial1_caseCF_pt (a b : ℝ) (q : ℝ × ℝ) :
    partial1 (caseCF a b) q = a * Real.exp (-q.2 / b) := by
  rw [partial1_def]
  have heq : (fun τ : ℝ ↦ caseCF a b (τ, q.2)) = fun τ : ℝ ↦ a * τ * Real.exp (-q.2 / b) := by
    ext τ; exact caseCF_def a b (τ, q.2)
  rw [heq]
  simp

private lemma partial2_caseCF_pt (a b : ℝ) (q : ℝ × ℝ) :
    partial2 (caseCF a b) q = a * q.1 * (-(1 / b) * Real.exp (-q.2 / b)) := by
  rw [partial2_def]
  have heq : (fun τ : ℝ ↦ caseCF a b (q.1, τ)) = fun τ : ℝ ↦ a * q.1 * Real.exp (-τ / b) := by
    ext τ; exact caseCF_def a b (q.1, τ)
  rw [heq]
  have h1 : HasDerivAt (fun τ : ℝ ↦ -τ / b) (-1 / b) q.2 :=
    (hasDerivAt_id' q.2).neg.div_const b
  rw [(h1.exp.const_mul (a * q.1)).deriv]; ring

/-- Evaluation of the repaired Case C G-RDC operator (`k(x, u) = c + b u`, `b ≠ 0`, `x > 0`) on
`u(x, t) = w(t) - b ln x` cancels `ln x` identically and yields
`caseCReducedEqRepaired a b c w t = w'(t) - (c - a b e^{-w(t) / b})`. -/
theorem caseC_X1_reduced_eq_repaired (a : ℝ) {b : ℝ} (hb : b ≠ 0) (c : ℝ)
    {w : ℝ → ℝ} (hw : Differentiable ℝ w) {x : ℝ} (hx : 0 < x) (t : ℝ) :
    grdcDelta (caseCF a b) caseCH (caseCK_repaired b c) (jet2Ext2D (caseCAnsatz b w) x t) =
      caseCReducedEqRepaired a b c w t := by
  rcases caseCAnsatz_derivs b hw hx t with ⟨hut, hux, huxx⟩
  rw [grdcDelta_def, caseCReducedEqRepaired_def, jet2Ext2D_fst, jet2Ext2D_snd_fst,
    jet2Ext2D_snd_snd_fst, hut, hux, huxx]
  simp only [caseCAnsatz_def, partial1_caseCF_pt, partial2_caseCF_pt, caseCF_def, caseCH_def,
    caseCK_repaired_def]
  have hx0 : x ≠ 0 := hx.ne'
  have hexp_split : Real.exp (-(w t - b * Real.log x) / b) =
      Real.exp (-w t / b) * x := by
    have harg : -(w t - b * Real.log x) / b = -w t / b + Real.log x := by field_simp; ring
    rw [harg, Real.exp_add, Real.exp_log hx]
  rw [hexp_split]
  field_simp
  ring

/-- Evaluation of the printed Case C G-RDC operator (`k(x, u) = c - b u`, `b ≠ 0`, `x > 0`) on
`u(x, t) = w(t) - b ln x` leaves a nonzero `2 b² ln x` residual, confirming why `X₁` fails to
be a symmetry for `k(x, u) = c - b u`. -/
theorem caseC_X1_reduced_eq_paper (a : ℝ) {b : ℝ} (hb : b ≠ 0) (c : ℝ)
    {w : ℝ → ℝ} (hw : Differentiable ℝ w) {x : ℝ} (hx : 0 < x) (t : ℝ) :
    grdcDelta (caseCF a b) caseCH (caseCK_paper b c) (jet2Ext2D (caseCAnsatz b w) x t) =
      deriv w t - (-a * b * Real.exp (-w t / b) + c - 2 * b * w t + 2 * b ^ 2 * Real.log x) := by
  rcases caseCAnsatz_derivs b hw hx t with ⟨hut, hux, huxx⟩
  rw [grdcDelta_def, jet2Ext2D_fst, jet2Ext2D_snd_fst, jet2Ext2D_snd_snd_fst, hut, hux, huxx]
  simp only [caseCAnsatz_def, partial1_caseCF_pt, partial2_caseCF_pt, caseCF_def, caseCH_def,
    caseCK_paper_def]
  have hx0 : x ≠ 0 := hx.ne'
  have hexp_split : Real.exp (-(w t - b * Real.log x) / b) =
      Real.exp (-w t / b) * x := by
    have harg : -(w t - b * Real.log x) / b = -w t / b + Real.log x := by field_simp; ring
    rw [harg, Real.exp_add, Real.exp_log hx]
  rw [hexp_split]
  field_simp
  ring

/-- Counterexample showing that the printed `X₁`-reduced ODE `w_r = c + a b - 2 a` in `EG.tex`
line 242 does not agree with the true reduced ODE `caseCReducedEqRepaired`: for `a = 1, b = 1,
c = 2`, `w(r) = r` solves `w_r = c + a b - 2 a = 1` identically, yet
`caseCReducedEqRepaired 1 1 2 (fun r ↦ r) 1 = exp(-1) - 1 ≠ 0`. -/
theorem not_caseC_X1_reduced_paper :
    let a : ℝ := 1
    let b : ℝ := 1
    let c : ℝ := 2
    let w : ℝ → ℝ := fun r ↦ r
    (∀ r : ℝ, deriv w r = c + a * b - 2 * a) ∧
      caseCReducedEqRepaired a b c w 1 ≠ 0 := by
  refine ⟨fun r ↦ ?_, ?_⟩
  · simp only [deriv_id'']; norm_num
  · simp only [caseCReducedEqRepaired_def, deriv_id'']
    intro h
    have hexp : Real.exp (-1 : ℝ) = 1 := by linarith
    have hlt : Real.exp (-1 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    linarith

end CaseCReduction

end Papers.arxiv_1007_1113
