module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mehdi Nadjafikhah, Fatemeh Ahangari, Saeed
   Dodangeh, "Group Analysis via Weak Symmetries For Benjamin-Bona-Mahony Equation",
   arXiv:1007.1212, https://arxiv.org/abs/1007.1212. Original paper copyright (c) 2010 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Papers.arxiv_1007_1212.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import TauCeti.Analysis.Calculus.ParametricFDeriv

/-!
# Classical Lie Symmetry Algebra of the KdV-Type Equation

This module formalizes the classical symmetry classification of the KdV-type equation (1.2),
`u_t + u_x + u u_x + u_{xxx} = 0`, from Section 4.2 of Nadjafikhah, Ahangari, and Dodangeh
(`arXiv:1007.1212`) in Lean with standard Lean axioms.

## Main declarations

* `Papers.arxiv_1007_1212.kdvSymmetry`, `Papers.arxiv_1007_1212.kdvX1`,
  `Papers.arxiv_1007_1212.kdvX2`, `Papers.arxiv_1007_1212.kdvX3`,
  `Papers.arxiv_1007_1212.kdvX4`: the 4-parameter classical infinitesimal symmetry generator
  (eq. 4.9) and its four basis generators (eq. 4.10).
* `Papers.arxiv_1007_1212.kdvSymmetry_eq_linearComb`,
  `Papers.arxiv_1007_1212.kdvGenerators_linearIndependent`,
  `Papers.arxiv_1007_1212.kdvGenerators_linearIndependent_family`,
  `Papers.arxiv_1007_1212.kdvSymmetry_injective`: spanning, `ℝ`-linear independence, and
  unique parameterization of the 4-dimensional symmetry algebra.
* `Papers.arxiv_1007_1212.lieBracket`, `Papers.arxiv_1007_1212.lieBracket_kdvX1_kdvX2`,
  `Papers.arxiv_1007_1212.lieBracket_kdvX1_kdvX3`,
  `Papers.arxiv_1007_1212.lieBracket_kdvX1_kdvX4`,
  `Papers.arxiv_1007_1212.lieBracket_kdvX2_kdvX3`,
  `Papers.arxiv_1007_1212.lieBracket_kdvX2_kdvX4`,
  `Papers.arxiv_1007_1212.lieBracket_kdvX3_kdvX4`: Lie bracket on `PointVectorField` and
  commutator closure of the 4-dimensional symmetry algebra.
* `Papers.arxiv_1007_1212.prolongKdVType_kdvSymmetry`,
  `Papers.arxiv_1007_1212.kdvSymmetry_isClassicalSymmetry`,
  `Papers.arxiv_1007_1212.classicalKdVSymmetry_classification`: exact third-order prolongation
  identity, sufficiency, and complete necessity for arbitrary `C³` point vector fields.

## Source correspondence

* Section 4.2, Theorem & eq. (4.9) (`Ma-0901.tex:301–309`): `kdvSymmetry`,
  `prolongKdVType_kdvSymmetry`, `kdvSymmetry_isClassicalSymmetry`,
  `classicalKdVSymmetry_classification`.
* Section 4.2, Corollary & eq. (4.10) (`Ma-0901.tex:313–320`): `kdvX1`, `kdvX2`, `kdvX3`,
  `kdvX4`, `kdvSymmetry_eq_linearComb`, `kdvGenerators_linearIndependent`,
  `kdvGenerators_linearIndependent_family`, `lieBracket`, and `lieBracket_kdvX*`.
-/

public section

noncomputable section

open Filter
open scoped ContDiff Topology

namespace Papers.arxiv_1007_1212

/-! ### Private projection helpers for definitions from `Basic.lean` -/

private theorem kdvTypeResidual_apply (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    kdvTypeResidual u p = partialT u p + partialX u p + u p * partialX u p + partialXXX u p := rfl

private theorem prolongX_apply (X : PointVectorField) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    prolongX X u p = partialX (fun q ↦ X.φ (q.1, q.2, u q)) p -
      partialX (fun q ↦ X.ξ (q.1, q.2, u q)) p * partialX u p -
      partialX (fun q ↦ X.η (q.1, q.2, u q)) p * partialT u p := rfl

private theorem prolongT_apply (X : PointVectorField) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    prolongT X u p = partialT (fun q ↦ X.φ (q.1, q.2, u q)) p -
      partialT (fun q ↦ X.ξ (q.1, q.2, u q)) p * partialX u p -
      partialT (fun q ↦ X.η (q.1, q.2, u q)) p * partialT u p := rfl

private theorem prolongXX_apply (X : PointVectorField) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    prolongXX X u p = partialX (prolongX X u) p -
      partialX (fun q ↦ X.ξ (q.1, q.2, u q)) p * partialXX u p -
      partialX (fun q ↦ X.η (q.1, q.2, u q)) p * partialXT u p := rfl

private theorem prolongXXX_apply (X : PointVectorField) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    prolongXXX X u p = partialX (prolongXX X u) p -
      partialX (fun q ↦ X.ξ (q.1, q.2, u q)) p * partialXXX u p -
      partialX (fun q ↦ X.η (q.1, q.2, u q)) p * partialXXT u p := rfl

private theorem prolongKdVType_apply (X : PointVectorField) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    prolongKdVType X u p = prolongT X u p + prolongX X u p +
      X.φ (p.1, p.2, u p) * partialX u p + u p * prolongX X u p + prolongXXX X u p := rfl

private theorem sechSq_apply (r : ℝ) : sechSq r = 1 / Real.cosh r ^ 2 := rfl

/-! ### Classical Symmetry Generators of the KdV-Type Equation -/

/-- General 4-parameter classical infinitesimal symmetry generator (eq. 4.9):
`ξ = (1/3) c₁ (x + 2t) + c₃ t + c₄`, `η = c₁ t + c₂`, `φ = -(2/3) c₁ u + c₃`. -/
@[expose] def kdvSymmetry (c₁ c₂ c₃ c₄ : ℝ) : PointVectorField :=
  ⟨fun q ↦ (1 / 3 : ℝ) * c₁ * (q.1 + 2 * q.2.1) + c₃ * q.2.1 + c₄,
   fun q ↦ c₁ * q.2.1 + c₂, fun q ↦ -(2 / 3 : ℝ) * c₁ * q.2.2 + c₃⟩

@[simp] theorem kdvSymmetry_ξ (c₁ c₂ c₃ c₄ : ℝ) (q : ℝ × ℝ × ℝ) :
    (kdvSymmetry c₁ c₂ c₃ c₄).ξ q = (1 / 3 : ℝ) * c₁ * (q.1 + 2 * q.2.1) + c₃ * q.2.1 + c₄ := rfl
@[simp] theorem kdvSymmetry_η (c₁ c₂ c₃ c₄ : ℝ) (q : ℝ × ℝ × ℝ) :
    (kdvSymmetry c₁ c₂ c₃ c₄).η q = c₁ * q.2.1 + c₂ := rfl
@[simp] theorem kdvSymmetry_φ (c₁ c₂ c₃ c₄ : ℝ) (q : ℝ × ℝ × ℝ) :
    (kdvSymmetry c₁ c₂ c₃ c₄).φ q = -(2 / 3 : ℝ) * c₁ * q.2.2 + c₃ := rfl

/-- First basis generator `X₁ = (x + 2t) ∂_x + 3t ∂_t - 2u ∂_u` (eq. 4.10). -/
@[expose] def kdvX1 : PointVectorField :=
  ⟨fun q ↦ q.1 + 2 * q.2.1, fun q ↦ 3 * q.2.1, fun q ↦ -2 * q.2.2⟩
@[simp] theorem kdvX1_ξ (q : ℝ × ℝ × ℝ) : kdvX1.ξ q = q.1 + 2 * q.2.1 := rfl
@[simp] theorem kdvX1_η (q : ℝ × ℝ × ℝ) : kdvX1.η q = 3 * q.2.1 := rfl
@[simp] theorem kdvX1_φ (q : ℝ × ℝ × ℝ) : kdvX1.φ q = -2 * q.2.2 := rfl

/-- Second basis generator `X₂ = ∂_t` (eq. 4.10). -/
@[expose] def kdvX2 : PointVectorField := ⟨fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ 0⟩
@[simp] theorem kdvX2_ξ (q : ℝ × ℝ × ℝ) : kdvX2.ξ q = 0 := rfl
@[simp] theorem kdvX2_η (q : ℝ × ℝ × ℝ) : kdvX2.η q = 1 := rfl
@[simp] theorem kdvX2_φ (q : ℝ × ℝ × ℝ) : kdvX2.φ q = 0 := rfl

/-- Third basis generator `X₃ = t ∂_x + ∂_u` (eq. 4.10). -/
@[expose] def kdvX3 : PointVectorField := ⟨fun q ↦ q.2.1, fun _ ↦ 0, fun _ ↦ 1⟩
@[simp] theorem kdvX3_ξ (q : ℝ × ℝ × ℝ) : kdvX3.ξ q = q.2.1 := rfl
@[simp] theorem kdvX3_η (q : ℝ × ℝ × ℝ) : kdvX3.η q = 0 := rfl
@[simp] theorem kdvX3_φ (q : ℝ × ℝ × ℝ) : kdvX3.φ q = 1 := rfl

/-- Fourth basis generator `X₄ = ∂_x` (eq. 4.10). -/
@[expose] def kdvX4 : PointVectorField := ⟨fun _ ↦ 1, fun _ ↦ 0, fun _ ↦ 0⟩
@[simp] theorem kdvX4_ξ (q : ℝ × ℝ × ℝ) : kdvX4.ξ q = 1 := rfl
@[simp] theorem kdvX4_η (q : ℝ × ℝ × ℝ) : kdvX4.η q = 0 := rfl
@[simp] theorem kdvX4_φ (q : ℝ × ℝ × ℝ) : kdvX4.φ q = 0 := rfl

/-- Decomposition of `kdvSymmetry c₁ c₂ c₃ c₄` into `(c₁ / 3) X₁ + c₂ X₂ + c₃ X₃ + c₄ X₄`. -/
theorem kdvSymmetry_eq_linearComb (c₁ c₂ c₃ c₄ : ℝ) (q : ℝ × ℝ × ℝ) :
    (kdvSymmetry c₁ c₂ c₃ c₄).ξ q =
      (c₁ / 3) * kdvX1.ξ q + c₂ * kdvX2.ξ q + c₃ * kdvX3.ξ q + c₄ * kdvX4.ξ q ∧
    (kdvSymmetry c₁ c₂ c₃ c₄).η q =
      (c₁ / 3) * kdvX1.η q + c₂ * kdvX2.η q + c₃ * kdvX3.η q + c₄ * kdvX4.η q ∧
    (kdvSymmetry c₁ c₂ c₃ c₄).φ q =
      (c₁ / 3) * kdvX1.φ q + c₂ * kdvX2.φ q + c₃ * kdvX3.φ q + c₄ * kdvX4.φ q := by
  simp only [kdvSymmetry_ξ, kdvSymmetry_η, kdvSymmetry_φ, kdvX1_ξ, kdvX1_η, kdvX1_φ,
    kdvX2_ξ, kdvX2_η, kdvX2_φ, kdvX3_ξ, kdvX3_η, kdvX3_φ, kdvX4_ξ, kdvX4_η, kdvX4_φ]
  exact ⟨by ring, by ring, by ring⟩

/-- Componentwise linear independence of `kdvX1`, `kdvX2`, `kdvX3`, `kdvX4` over `ℝ`. -/
theorem kdvGenerators_linearIndependent (a₁ a₂ a₃ a₄ : ℝ)
    (hξ : ∀ q, a₁ * kdvX1.ξ q + a₂ * kdvX2.ξ q + a₃ * kdvX3.ξ q + a₄ * kdvX4.ξ q = 0)
    (hη : ∀ q, a₁ * kdvX1.η q + a₂ * kdvX2.η q + a₃ * kdvX3.η q + a₄ * kdvX4.η q = 0)
    (hφ : ∀ q, a₁ * kdvX1.φ q + a₂ * kdvX2.φ q + a₃ * kdvX3.φ q + a₄ * kdvX4.φ q = 0) :
    a₁ = 0 ∧ a₂ = 0 ∧ a₃ = 0 ∧ a₄ = 0 := by
  have h000 := hξ (0, 0, 0); have h100 := hξ (1, 0, 0)
  have he00 := hη (0, 0, 0); have hp00 := hφ (0, 0, 0)
  simp only [kdvX1_ξ, kdvX1_η, kdvX1_φ, kdvX2_ξ, kdvX2_η, kdvX2_φ,
    kdvX3_ξ, kdvX3_η, kdvX3_φ, kdvX4_ξ, kdvX4_η, kdvX4_φ] at h000 h100 he00 hp00
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Injectivity of the parameterization `(c₁, c₂, c₃, c₄) ↦ kdvSymmetry c₁ c₂ c₃ c₄`. -/
theorem kdvSymmetry_injective {c₁ c₂ c₃ c₄ d₁ d₂ d₃ d₄ : ℝ}
    (h : kdvSymmetry c₁ c₂ c₃ c₄ = kdvSymmetry d₁ d₂ d₃ d₄) :
    c₁ = d₁ ∧ c₂ = d₂ ∧ c₃ = d₃ ∧ c₄ = d₄ := by
  have hlin := kdvGenerators_linearIndependent ((c₁ - d₁) / 3) (c₂ - d₂) (c₃ - d₃) (c₄ - d₄)
    (fun q ↦ by linarith [congrArg (fun X ↦ X.ξ q) h,
      (kdvSymmetry_eq_linearComb c₁ c₂ c₃ c₄ q).1, (kdvSymmetry_eq_linearComb d₁ d₂ d₃ d₄ q).1])
    (fun q ↦ by linarith [congrArg (fun X ↦ X.η q) h,
      (kdvSymmetry_eq_linearComb c₁ c₂ c₃ c₄ q).2.1,
      (kdvSymmetry_eq_linearComb d₁ d₂ d₃ d₄ q).2.1])
    (fun q ↦ by linarith [congrArg (fun X ↦ X.φ q) h,
      (kdvSymmetry_eq_linearComb c₁ c₂ c₃ c₄ q).2.2,
      (kdvSymmetry_eq_linearComb d₁ d₂ d₃ d₄ q).2.2])
  exact ⟨by linarith [hlin.1], by linarith [hlin.2.1],
    by linarith [hlin.2.2.1], by linarith [hlin.2.2.2]⟩

/-- Embedding of `PointVectorField` into `ℝ × ℝ × ℝ → ℝ × ℝ × ℝ`. -/
@[expose] def pointVectorFieldToFun (X : PointVectorField) : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ :=
  fun q ↦ (X.ξ q, X.η q, X.φ q)

/-- Linear independence of `![kdvX1, kdvX2, kdvX3, kdvX4]` in `ℝ × ℝ × ℝ → ℝ × ℝ × ℝ`. -/
theorem kdvGenerators_linearIndependent_family :
    LinearIndependent ℝ ![pointVectorFieldToFun kdvX1, pointVectorFieldToFun kdvX2,
      pointVectorFieldToFun kdvX3, pointVectorFieldToFun kdvX4] := by
  rw [Fintype.linearIndependent_iff]; intro g hg
  have hq : ∀ q : ℝ × ℝ × ℝ,
      (g 0 * kdvX1.ξ q + g 1 * kdvX2.ξ q + g 2 * kdvX3.ξ q + g 3 * kdvX4.ξ q = 0) ∧
      (g 0 * kdvX1.η q + g 1 * kdvX2.η q + g 2 * kdvX3.η q + g 3 * kdvX4.η q = 0) ∧
      (g 0 * kdvX1.φ q + g 1 * kdvX2.φ q + g 2 * kdvX3.φ q + g 3 * kdvX4.φ q = 0) := fun q ↦ by
    have h0 := congrFun hg q
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
      add_zero, pointVectorFieldToFun, Pi.add_apply, Pi.smul_apply, Prod.smul_mk, Prod.mk_add_mk,
      Pi.zero_apply, smul_eq_mul] at h0
    change (g 0 * kdvX1.ξ q + (g 1 * kdvX2.ξ q + (g 2 * kdvX3.ξ q + g 3 * kdvX4.ξ q)),
      g 0 * kdvX1.η q + (g 1 * kdvX2.η q + (g 2 * kdvX3.η q + g 3 * kdvX4.η q)),
      g 0 * kdvX1.φ q + (g 1 * kdvX2.φ q + (g 2 * kdvX3.φ q + g 3 * kdvX4.φ q))) =
      (0, 0, 0) at h0
    exact ⟨by linarith [congrArg Prod.fst h0], by linarith [congrArg (fun p ↦ p.2.1) h0],
      by linarith [congrArg (fun p ↦ p.2.2) h0]⟩
  have hcomp := kdvGenerators_linearIndependent (g 0) (g 1) (g 2) (g 3)
    (fun q ↦ (hq q).1) (fun q ↦ (hq q).2.1) (fun q ↦ (hq q).2.2)
  intro i; fin_cases i <;> simp [hcomp]

/-! ### Lie Bracket and Closure Relations (eq. 4.10) -/

/-- Directional derivative `X(f)` of a scalar function `f : ℝ × ℝ × ℝ → ℝ` along `X`. -/
@[expose] def pointVectorFieldDeriv (X : PointVectorField) (f : ℝ × ℝ × ℝ → ℝ)
    (q : ℝ × ℝ × ℝ) : ℝ :=
  X.ξ q * deriv (fun x ↦ f (x, q.2.1, q.2.2)) q.1 +
  X.η q * deriv (fun t ↦ f (q.1, t, q.2.2)) q.2.1 +
  X.φ q * deriv (fun u ↦ f (q.1, q.2.1, u)) q.2.2

/-- Lie bracket `[X, Y]` of two point vector fields on `ℝ × ℝ × ℝ`. -/
@[expose] def lieBracket (X Y : PointVectorField) : PointVectorField :=
  ⟨fun q ↦ pointVectorFieldDeriv X Y.ξ q - pointVectorFieldDeriv Y X.ξ q,
   fun q ↦ pointVectorFieldDeriv X Y.η q - pointVectorFieldDeriv Y X.η q,
   fun q ↦ pointVectorFieldDeriv X Y.φ q - pointVectorFieldDeriv Y X.φ q⟩

@[simp] theorem lieBracket_ξ (X Y : PointVectorField) (q : ℝ × ℝ × ℝ) :
    (lieBracket X Y).ξ q =
      (X.ξ q * deriv (fun x ↦ Y.ξ (x, q.2.1, q.2.2)) q.1 +
        X.η q * deriv (fun t ↦ Y.ξ (q.1, t, q.2.2)) q.2.1 +
        X.φ q * deriv (fun u ↦ Y.ξ (q.1, q.2.1, u)) q.2.2) -
      (Y.ξ q * deriv (fun x ↦ X.ξ (x, q.2.1, q.2.2)) q.1 +
        Y.η q * deriv (fun t ↦ X.ξ (q.1, t, q.2.2)) q.2.1 +
        Y.φ q * deriv (fun u ↦ X.ξ (q.1, q.2.1, u)) q.2.2) := rfl

@[simp] theorem lieBracket_η (X Y : PointVectorField) (q : ℝ × ℝ × ℝ) :
    (lieBracket X Y).η q =
      (X.ξ q * deriv (fun x ↦ Y.η (x, q.2.1, q.2.2)) q.1 +
        X.η q * deriv (fun t ↦ Y.η (q.1, t, q.2.2)) q.2.1 +
        X.φ q * deriv (fun u ↦ Y.η (q.1, q.2.1, u)) q.2.2) -
      (Y.ξ q * deriv (fun x ↦ X.η (x, q.2.1, q.2.2)) q.1 +
        Y.η q * deriv (fun t ↦ X.η (q.1, t, q.2.2)) q.2.1 +
        Y.φ q * deriv (fun u ↦ X.η (q.1, q.2.1, u)) q.2.2) := rfl

@[simp] theorem lieBracket_φ (X Y : PointVectorField) (q : ℝ × ℝ × ℝ) :
    (lieBracket X Y).φ q =
      (X.ξ q * deriv (fun x ↦ Y.φ (x, q.2.1, q.2.2)) q.1 +
        X.η q * deriv (fun t ↦ Y.φ (q.1, t, q.2.2)) q.2.1 +
        X.φ q * deriv (fun u ↦ Y.φ (q.1, q.2.1, u)) q.2.2) -
      (Y.ξ q * deriv (fun x ↦ X.φ (x, q.2.1, q.2.2)) q.1 +
        Y.η q * deriv (fun t ↦ X.φ (q.1, t, q.2.2)) q.2.1 +
        Y.φ q * deriv (fun u ↦ X.φ (q.1, q.2.1, u)) q.2.2) := rfl

private theorem kdvX1_derivs (q : ℝ × ℝ × ℝ) :
    deriv (fun x ↦ kdvX1.ξ (x, q.2.1, q.2.2)) q.1 = 1 ∧
    deriv (fun t ↦ kdvX1.ξ (q.1, t, q.2.2)) q.2.1 = 2 ∧
    deriv (fun t ↦ kdvX1.η (q.1, t, q.2.2)) q.2.1 = 3 ∧
    deriv (fun u ↦ kdvX1.φ (q.1, q.2.1, u)) q.2.2 = -2 :=
  ⟨by simp [kdvX1_ξ], by simp [kdvX1_ξ], by simp [kdvX1_η], by simp [kdvX1_φ]⟩

/-- Commutator `[X₁, X₂] = -3 X₂ - 2 X₄`. -/
theorem lieBracket_kdvX1_kdvX2 (q : ℝ × ℝ × ℝ) :
    (lieBracket kdvX1 kdvX2).ξ q = -3 * kdvX2.ξ q - 2 * kdvX4.ξ q ∧
    (lieBracket kdvX1 kdvX2).η q = -3 * kdvX2.η q - 2 * kdvX4.η q ∧
    (lieBracket kdvX1 kdvX2).φ q = -3 * kdvX2.φ q - 2 * kdvX4.φ q := by
  obtain ⟨h1, h2, h3, h4⟩ := kdvX1_derivs q
  rw [lieBracket_ξ, lieBracket_η, lieBracket_φ, h1, h2, h3, h4]
  simp only [kdvX1_ξ, kdvX1_η, kdvX1_φ, kdvX2_ξ, kdvX2_η, kdvX2_φ, kdvX4_ξ, kdvX4_η, kdvX4_φ,
    deriv_const']
  exact ⟨by ring, by ring, by ring⟩

/-- Commutator `[X₁, X₃] = 2 X₃`. -/
theorem lieBracket_kdvX1_kdvX3 (q : ℝ × ℝ × ℝ) :
    (lieBracket kdvX1 kdvX3).ξ q = 2 * kdvX3.ξ q ∧
    (lieBracket kdvX1 kdvX3).η q = 2 * kdvX3.η q ∧
    (lieBracket kdvX1 kdvX3).φ q = 2 * kdvX3.φ q := by
  obtain ⟨h1, h2, h3, h4⟩ := kdvX1_derivs q
  rw [lieBracket_ξ, lieBracket_η, lieBracket_φ, h1, h2, h3, h4]
  simp only [kdvX1_ξ, kdvX1_η, kdvX1_φ, kdvX3_ξ, kdvX3_η, kdvX3_φ, deriv_const', deriv_id'']
  exact ⟨by ring, by ring, by ring⟩

/-- Commutator `[X₁, X₄] = -X₄`. -/
theorem lieBracket_kdvX1_kdvX4 (q : ℝ × ℝ × ℝ) :
    (lieBracket kdvX1 kdvX4).ξ q = -kdvX4.ξ q ∧
    (lieBracket kdvX1 kdvX4).η q = -kdvX4.η q ∧
    (lieBracket kdvX1 kdvX4).φ q = -kdvX4.φ q := by
  obtain ⟨h1, h2, h3, h4⟩ := kdvX1_derivs q
  rw [lieBracket_ξ, lieBracket_η, lieBracket_φ, h1, h2, h3, h4]
  simp only [kdvX1_ξ, kdvX1_η, kdvX1_φ, kdvX4_ξ, kdvX4_η, kdvX4_φ, deriv_const']
  exact ⟨by ring, by ring, by ring⟩

/-- Commutator `[X₂, X₃] = X₄`. -/
theorem lieBracket_kdvX2_kdvX3 (q : ℝ × ℝ × ℝ) :
    (lieBracket kdvX2 kdvX3).ξ q = kdvX4.ξ q ∧
    (lieBracket kdvX2 kdvX3).η q = kdvX4.η q ∧
    (lieBracket kdvX2 kdvX3).φ q = kdvX4.φ q := by
  simp only [lieBracket_ξ, lieBracket_η, lieBracket_φ, kdvX2_ξ, kdvX2_η, kdvX2_φ,
    kdvX3_ξ, kdvX3_η, kdvX3_φ, kdvX4_ξ, kdvX4_η, kdvX4_φ, deriv_const', deriv_id'']
  exact ⟨by ring, by ring, by ring⟩

/-- Commutator `[X₂, X₄] = 0`. -/
theorem lieBracket_kdvX2_kdvX4 (q : ℝ × ℝ × ℝ) : (lieBracket kdvX2 kdvX4).ξ q = 0 ∧
    (lieBracket kdvX2 kdvX4).η q = 0 ∧ (lieBracket kdvX2 kdvX4).φ q = 0 := by simp [deriv_const']

/-- Commutator `[X₃, X₄] = 0`. -/
theorem lieBracket_kdvX3_kdvX4 (q : ℝ × ℝ × ℝ) : (lieBracket kdvX3 kdvX4).ξ q = 0 ∧
    (lieBracket kdvX3 kdvX4).η q = 0 ∧ (lieBracket kdvX3 kdvX4).φ q = 0 := by simp [deriv_const']

/-! ### Sufficiency of `kdvSymmetry c₁ c₂ c₃ c₄` for the KdV-Type Equation -/

private theorem kdvSymmetry_partialX_ξ_η (c₁ c₂ c₃ c₄ : ℝ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialX (fun q ↦ (kdvSymmetry c₁ c₂ c₃ c₄).ξ (q.1, q.2, u q)) p = (1 / 3 : ℝ) * c₁ ∧
    partialX (fun q ↦ (kdvSymmetry c₁ c₂ c₃ c₄).η (q.1, q.2, u q)) p = 0 := by
  refine ⟨?_, ?_⟩
  · have h : HasDerivAt (fun x ↦ (kdvSymmetry c₁ c₂ c₃ c₄).ξ (x, p.2, u (x, p.2)))
        ((1 / 3 : ℝ) * c₁ * (1 + 0) + 0 + 0) p.1 := by
      simp only [kdvSymmetry_ξ]
      exact ((((hasDerivAt_id p.1).add (hasDerivAt_const p.1 (2 * p.2))).const_mul
        ((1 / 3 : ℝ) * c₁)).add (hasDerivAt_const p.1 (c₃ * p.2))).add
        (hasDerivAt_const p.1 c₄)
    rw [partialX_def, h.deriv]; ring
  · rw [show (fun q : ℝ × ℝ ↦ (kdvSymmetry c₁ c₂ c₃ c₄).η (q.1, q.2, u q)) =
      fun q ↦ c₁ * q.2 + c₂ by ext q; simp, partialX_def]
    simp [deriv_const']

private theorem prolongX_kdvSymmetry (c₁ c₂ c₃ c₄ : ℝ) {u : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hu : ContDiffAt ℝ 1 u p) : prolongX (kdvSymmetry c₁ c₂ c₃ c₄) u p = -c₁ * partialX u p := by
  have hdφ : partialX (fun q ↦ (kdvSymmetry c₁ c₂ c₃ c₄).φ (q.1, q.2, u q)) p =
      -(2 / 3 : ℝ) * c₁ * partialX u p := by
    rw [show (fun q : ℝ × ℝ ↦ (kdvSymmetry c₁ c₂ c₃ c₄).φ (q.1, q.2, u q)) =
      fun q ↦ -(2 / 3 : ℝ) * c₁ * u q + c₃ by ext q; simp,
      partialX_add ((differentiableAt_fst_slice (hu.differentiableAt one_ne_zero)).const_mul _)
        (differentiableAt_const (x := p.1) (c := c₃)),
      partialX_const, add_zero, partialX_const_mul]
  obtain ⟨hdξ, hdη⟩ := kdvSymmetry_partialX_ξ_η c₁ c₂ c₃ c₄ u p
  rw [prolongX_apply, hdφ, hdξ, hdη]; ring

private theorem prolongXX_kdvSymmetry (c₁ c₂ c₃ c₄ : ℝ) {u : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hu : ContDiffAt ℝ 2 u p) :
    prolongXX (kdvSymmetry c₁ c₂ c₃ c₄) u p = -(4 / 3 : ℝ) * c₁ * partialXX u p := by
  have hev : prolongX (kdvSymmetry c₁ c₂ c₃ c₄) u =ᶠ[𝓝 p] fun q ↦ -c₁ * partialX u q := by
    filter_upwards [(hu.of_le one_le_two).eventually (by simp)] with q hq using
      prolongX_kdvSymmetry c₁ c₂ c₃ c₄ hq
  obtain ⟨hdξ, hdη⟩ := kdvSymmetry_partialX_ξ_η c₁ c₂ c₃ c₄ u p
  rw [prolongXX_apply, partialX_congr_nhds hev, partialX_const_mul, ← partialXX_apply, hdξ, hdη]
  ring

private theorem prolongXXX_kdvSymmetry (c₁ c₂ c₃ c₄ : ℝ) {u : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hu : ContDiffAt ℝ 3 u p) :
    prolongXXX (kdvSymmetry c₁ c₂ c₃ c₄) u p = -(5 / 3 : ℝ) * c₁ * partialXXX u p := by
  have hev : prolongXX (kdvSymmetry c₁ c₂ c₃ c₄) u =ᶠ[𝓝 p]
      fun q ↦ -(4 / 3 : ℝ) * c₁ * partialXX u q := by
    filter_upwards [(hu.of_le (by norm_num : (2 : ℕ∞ω) ≤ 3)).eventually (by simp)] with q hq using
      prolongXX_kdvSymmetry c₁ c₂ c₃ c₄ hq
  obtain ⟨hdξ, hdη⟩ := kdvSymmetry_partialX_ξ_η c₁ c₂ c₃ c₄ u p
  rw [prolongXXX_apply, partialX_congr_nhds hev, partialX_const_mul, ← partialXXX_apply, hdξ, hdη]
  ring

private theorem prolongT_kdvSymmetry (c₁ c₂ c₃ c₄ : ℝ) {u : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hu : ContDiffAt ℝ 1 u p) :
    prolongT (kdvSymmetry c₁ c₂ c₃ c₄) u p =
      -(5 / 3 : ℝ) * c₁ * partialT u p - ((2 / 3 : ℝ) * c₁ + c₃) * partialX u p := by
  have hdφ : partialT (fun q ↦ (kdvSymmetry c₁ c₂ c₃ c₄).φ (q.1, q.2, u q)) p =
      -(2 / 3 : ℝ) * c₁ * partialT u p := by
    rw [show (fun q : ℝ × ℝ ↦ (kdvSymmetry c₁ c₂ c₃ c₄).φ (q.1, q.2, u q)) =
      fun q ↦ -(2 / 3 : ℝ) * c₁ * u q + c₃ by ext q; simp,
      partialT_add ((differentiableAt_snd_slice (hu.differentiableAt one_ne_zero)).const_mul _)
        (differentiableAt_const (x := p.2) (c := c₃)),
      partialT_const, add_zero, partialT_const_mul]
  have hdξ : partialT (fun q ↦ (kdvSymmetry c₁ c₂ c₃ c₄).ξ (q.1, q.2, u q)) p =
      (2 / 3 : ℝ) * c₁ + c₃ := by
    have h : HasDerivAt (fun t ↦ (kdvSymmetry c₁ c₂ c₃ c₄).ξ (p.1, t, u (p.1, t)))
        ((1 / 3 : ℝ) * c₁ * (0 + 2 * 1) + c₃ * 1 + 0) p.2 := by
      simp only [kdvSymmetry_ξ]
      exact ((((hasDerivAt_const p.2 p.1).add ((hasDerivAt_id p.2).const_mul 2)).const_mul
        ((1 / 3 : ℝ) * c₁)).add ((hasDerivAt_id p.2).const_mul c₃)).add
        (hasDerivAt_const p.2 c₄)
    rw [partialT_def, h.deriv]; ring
  have hdη : partialT (fun q ↦ (kdvSymmetry c₁ c₂ c₃ c₄).η (q.1, q.2, u q)) p = c₁ := by
    have h : HasDerivAt (fun t ↦ (kdvSymmetry c₁ c₂ c₃ c₄).η (p.1, t, u (p.1, t)))
        (c₁ * 1 + 0) p.2 := by
      simp only [kdvSymmetry_η]
      exact ((hasDerivAt_id p.2).const_mul c₁).add (hasDerivAt_const p.2 c₂)
    rw [partialT_def, h.deriv]; ring
  rw [prolongT_apply, hdφ, hdξ, hdη]; ring

/-- Exact prolongation identity for `kdvSymmetry c₁ c₂ c₃ c₄`:
`pr^(3) X (u_t + u_x + u u_x + u_{xxx}) = -(5/3) c₁ (u_t + u_x + u u_x + u_{xxx})`. -/
theorem prolongKdVType_kdvSymmetry (c₁ c₂ c₃ c₄ : ℝ) {u : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hu : ContDiffAt ℝ 3 u p) :
    prolongKdVType (kdvSymmetry c₁ c₂ c₃ c₄) u p = -(5 / 3 : ℝ) * c₁ * kdvTypeResidual u p := by
  rw [prolongKdVType_apply, kdvTypeResidual_apply,
    prolongT_kdvSymmetry c₁ c₂ c₃ c₄ (hu.of_le (by norm_num)),
    prolongX_kdvSymmetry c₁ c₂ c₃ c₄ (hu.of_le (by norm_num)),
    prolongXXX_kdvSymmetry c₁ c₂ c₃ c₄ hu, kdvSymmetry_φ]; ring

/-- Every vector field in `kdvSymmetry c₁ c₂ c₃ c₄` is a classical symmetry of (1.2). -/
theorem kdvSymmetry_isClassicalSymmetry (c₁ c₂ c₃ c₄ : ℝ) {u : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hu : ContDiffAt ℝ 3 u p) (hsol : kdvTypeResidual u p = 0) :
    prolongKdVType (kdvSymmetry c₁ c₂ c₃ c₄) u p = 0 := by
  rw [prolongKdVType_kdvSymmetry c₁ c₂ c₃ c₄ hu, hsol, mul_zero]

/-! ### Necessity of `kdvSymmetry c₁ c₂ c₃ c₄` (Complete Classification) -/

private def pX (f : ℝ × ℝ × ℝ → ℝ) (q : ℝ × ℝ × ℝ) : ℝ := deriv (fun x ↦ f (x, q.2.1, q.2.2)) q.1
private def pT (f : ℝ × ℝ × ℝ → ℝ) (q : ℝ × ℝ × ℝ) : ℝ := deriv (fun t ↦ f (q.1, t, q.2.2)) q.2.1
private def pU (f : ℝ × ℝ × ℝ → ℝ) (q : ℝ × ℝ × ℝ) : ℝ := deriv (fun u ↦ f (q.1, q.2.1, u)) q.2.2

private theorem isConst_of_deriv_eq_zero' {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (h0 : ∀ x, deriv f x = 0) (x y : ℝ) : f x = f y := by
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · obtain ⟨c, _, hc⟩ := exists_deriv_eq_slope f hlt hf.continuous.continuousOn hf.differentiableOn
    rw [h0 c] at hc; exact (sub_eq_zero.mp ((div_eq_zero_iff.mp hc.symm).resolve_right
      (sub_ne_zero.mpr hlt.ne'))).symm
  · rfl
  · obtain ⟨c, _, hc⟩ := exists_deriv_eq_slope f hgt hf.continuous.continuousOn hf.differentiableOn
    rw [h0 c] at hc; exact sub_eq_zero.mp ((div_eq_zero_iff.mp hc.symm).resolve_right
      (sub_ne_zero.mpr hgt.ne'))

private theorem deriv_contDiff {n : ℕ∞ω} {f : ℝ → ℝ} (hf : ContDiff ℝ (n + 1) f) :
    ContDiff ℝ n (deriv f) := contDiff_iff_contDiffAt.mpr fun _ ↦ deriv_contDiffAt hf.contDiffAt

private theorem pX_eq_fderiv {f : ℝ × ℝ × ℝ → ℝ} {q : ℝ × ℝ × ℝ}
    (hf : DifferentiableAt ℝ f q) : pX f q = fderiv ℝ f q (1, 0, 0) :=
  (hf.hasFDerivAt.comp_hasDerivAt q.1 ((hasDerivAt_id q.1).prodMk
    ((hasDerivAt_const q.1 q.2.1).prodMk (hasDerivAt_const q.1 q.2.2)))).deriv

private theorem pT_eq_fderiv {f : ℝ × ℝ × ℝ → ℝ} {q : ℝ × ℝ × ℝ}
    (hf : DifferentiableAt ℝ f q) : pT f q = fderiv ℝ f q (0, 1, 0) :=
  (hf.hasFDerivAt.comp_hasDerivAt q.2.1 ((hasDerivAt_const q.2.1 q.1).prodMk
    ((hasDerivAt_id q.2.1).prodMk (hasDerivAt_const q.2.1 q.2.2)))).deriv

private theorem pU_eq_fderiv {f : ℝ × ℝ × ℝ → ℝ} {q : ℝ × ℝ × ℝ}
    (hf : DifferentiableAt ℝ f q) : pU f q = fderiv ℝ f q (0, 0, 1) :=
  (hf.hasFDerivAt.comp_hasDerivAt q.2.2 ((hasDerivAt_const q.2.2 q.1).prodMk
    ((hasDerivAt_const q.2.2 q.2.1).prodMk (hasDerivAt_id q.2.2)))).deriv

private theorem pX_contDiff {n : ℕ∞ω} {f : ℝ × ℝ × ℝ → ℝ} (hf : ContDiff ℝ (n + 1) f) :
    ContDiff ℝ n (pX f) := by
  have heq : pX f = fun q ↦ fderiv ℝ f q (1, 0, 0) :=
    funext fun q ↦ pX_eq_fderiv (hf.differentiable (by simp) q)
  rw [heq]
  exact (hf.fderiv_right (m := n) le_rfl).clm_apply contDiff_const

private theorem pT_contDiff {n : ℕ∞ω} {f : ℝ × ℝ × ℝ → ℝ} (hf : ContDiff ℝ (n + 1) f) :
    ContDiff ℝ n (pT f) := by
  have heq : pT f = fun q ↦ fderiv ℝ f q (0, 1, 0) :=
    funext fun q ↦ pT_eq_fderiv (hf.differentiable (by simp) q)
  rw [heq]
  exact (hf.fderiv_right (m := n) le_rfl).clm_apply contDiff_const

private theorem pU_contDiff {n : ℕ∞ω} {f : ℝ × ℝ × ℝ → ℝ} (hf : ContDiff ℝ (n + 1) f) :
    ContDiff ℝ n (pU f) := by
  have heq : pU f = fun q ↦ fderiv ℝ f q (0, 0, 1) :=
    funext fun q ↦ pU_eq_fderiv (hf.differentiable (by simp) q)
  rw [heq]
  exact (hf.fderiv_right (m := n) le_rfl).clm_apply contDiff_const

private theorem hasDerivAt_sliceX {f : ℝ × ℝ × ℝ → ℝ} (hf : ContDiff ℝ 1 f) (x t u : ℝ) :
    HasDerivAt (fun r ↦ f (r, t, u)) (pX f (x, t, u)) x := by
  rw [pX_eq_fderiv (hf.differentiable one_ne_zero _)]
  exact (hf.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt x
    ((hasDerivAt_id x).prodMk ((hasDerivAt_const x t).prodMk (hasDerivAt_const x u)))

private theorem hasDerivAt_sliceT {f : ℝ × ℝ × ℝ → ℝ} (hf : ContDiff ℝ 1 f) (x t u : ℝ) :
    HasDerivAt (fun s ↦ f (x, s, u)) (pT f (x, t, u)) t := by
  rw [pT_eq_fderiv (hf.differentiable one_ne_zero _)]
  exact (hf.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_const t x).prodMk ((hasDerivAt_id t).prodMk (hasDerivAt_const t u)))

private theorem hasDerivAt_sliceU {f : ℝ × ℝ × ℝ → ℝ} (hf : ContDiff ℝ 1 f) (x t u : ℝ) :
    HasDerivAt (fun v ↦ f (x, t, v)) (pU f (x, t, u)) u := by
  rw [pU_eq_fderiv (hf.differentiable one_ne_zero _)]
  exact (hf.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt u
    ((hasDerivAt_const u x).prodMk ((hasDerivAt_const u t).prodMk (hasDerivAt_id u)))

private theorem pT_pX_comm {f : ℝ × ℝ × ℝ → ℝ} (hf : ContDiff ℝ 2 f) (q : ℝ × ℝ × ℝ) :
    pT (pX f) q = pX (pT f) q := by
  have h2 : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ f (p.1, p.2, q.2.2)) (q.1, q.2.1) :=
    hf.contDiffAt.comp _ (contDiffAt_fst.prodMk (contDiffAt_snd.prodMk contDiffAt_const))
  exact (deriv_deriv_comm (𝕜 := ℝ) (g := fun p : ℝ × ℝ ↦ f (p.1, p.2, q.2.2))
    (t := q.1) (x := q.2.1) (h2.of_le (by simp))).symm

private theorem pU_pX_comm {f : ℝ × ℝ × ℝ → ℝ} (hf : ContDiff ℝ 2 f) (q : ℝ × ℝ × ℝ) :
    pU (pX f) q = pX (pU f) q := by
  have h2 : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ f (p.1, q.2.1, p.2)) (q.1, q.2.2) :=
    hf.contDiffAt.comp _ (contDiffAt_fst.prodMk (contDiffAt_const.prodMk contDiffAt_snd))
  exact (deriv_deriv_comm (𝕜 := ℝ) (g := fun p : ℝ × ℝ ↦ f (p.1, q.2.1, p.2))
    (t := q.1) (x := q.2.2) (h2.of_le (by simp))).symm

private theorem partialX_comp_surface {f : ℝ × ℝ × ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    {u : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hu : ContDiffAt ℝ 1 u p) :
    partialX (fun r ↦ f (r.1, r.2, u r)) p =
      pX f (p.1, p.2, u p) + pU f (p.1, p.2, u p) * partialX u p := by
  have hsl : HasDerivAt (fun x : ℝ ↦ (x, p.2, u (x, p.2))) (1, 0, partialX u p) p.1 :=
    (hasDerivAt_id p.1).prodMk ((hasDerivAt_const p.1 p.2).prodMk
      (differentiableAt_fst_slice (hu.differentiableAt one_ne_zero)).hasDerivAt)
  have hfd := hf.differentiable one_ne_zero (p.1, p.2, u p)
  have hv : ((1, 0, partialX u p) : ℝ × ℝ × ℝ) = (1, 0, 0) + partialX u p • (0, 0, 1) := by
    ext <;> simp
  rw [partialX_def]; dsimp only; change deriv (f ∘ fun x : ℝ ↦ (x, p.2, u (x, p.2))) p.1 = _
  rw [(hfd.hasFDerivAt.comp_hasDerivAt p.1 hsl).deriv, pX_eq_fderiv hfd, pU_eq_fderiv hfd, hv,
    map_add, map_smul, smul_eq_mul]; ring

private theorem partialT_comp_surface {f : ℝ × ℝ × ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    {u : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hu : ContDiffAt ℝ 1 u p) :
    partialT (fun r ↦ f (r.1, r.2, u r)) p =
      pT f (p.1, p.2, u p) + pU f (p.1, p.2, u p) * partialT u p := by
  have hsl : HasDerivAt (fun t : ℝ ↦ (p.1, t, u (p.1, t))) (0, 1, partialT u p) p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk ((hasDerivAt_id p.2).prodMk
      (differentiableAt_snd_slice (hu.differentiableAt one_ne_zero)).hasDerivAt)
  have hfd := hf.differentiable one_ne_zero (p.1, p.2, u p)
  have hv : ((0, 1, partialT u p) : ℝ × ℝ × ℝ) = (0, 1, 0) + partialT u p • (0, 0, 1) := by
    ext <;> simp
  rw [partialT_def]; dsimp only; change deriv (f ∘ fun t : ℝ ↦ (p.1, t, u (p.1, t))) p.2 = _
  rw [(hfd.hasFDerivAt.comp_hasDerivAt p.2 hsl).deriv, pT_eq_fderiv hfd, pU_eq_fderiv hfd, hv,
    map_add, map_smul, smul_eq_mul]; ring

private theorem diff_fst_cd1 {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 1 f) (q : ℝ × ℝ) :
    DifferentiableAt ℝ (fun x ↦ f (x, q.2)) q.1 :=
  differentiableAt_fst_slice (hf.differentiable one_ne_zero q)

private theorem diff_surface_fst {g : ℝ × ℝ × ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 1 u) (q : ℝ × ℝ) :
    DifferentiableAt ℝ (fun x ↦ g (x, q.2, u (x, q.2))) q.1 := by
  have hsl : HasDerivAt (fun x : ℝ ↦ (x, q.2, u (x, q.2))) (1, 0, partialX u q) q.1 :=
    (hasDerivAt_id q.1).prodMk ((hasDerivAt_const q.1 q.2).prodMk
      (diff_fst_cd1 hu q).hasDerivAt)
  exact ((hg.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt q.1 hsl).differentiableAt

private theorem diff_surface_dx {g : ℝ × ℝ × ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 2 u) (q : ℝ × ℝ) :
    DifferentiableAt ℝ (fun x ↦ partialX (fun r ↦ g (r.1, r.2, u r)) (x, q.2)) q.1 :=
  diff_fst_cd1 (partialX_contDiff (hg.comp (contDiff_fst.prodMk (contDiff_snd.prodMk hu)))) q

private theorem diff_surface_dxx {g : ℝ × ℝ × ℝ → ℝ} (hg : ContDiff ℝ 3 g)
    {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 3 u) (q : ℝ × ℝ) :
    DifferentiableAt ℝ (fun x ↦ partialXX (fun r ↦ g (r.1, r.2, u r)) (x, q.2)) q.1 :=
  diff_fst_cd1 (partialX_contDiff (partialX_contDiff
    (hg.comp (contDiff_fst.prodMk (contDiff_snd.prodMk hu))))) q

private theorem partialXX_comp_surface {f : ℝ × ℝ × ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 2 u) (p : ℝ × ℝ) :
    partialXX (fun r ↦ f (r.1, r.2, u r)) p =
      pX (pX f) (p.1, p.2, u p) + 2 * pX (pU f) (p.1, p.2, u p) * partialX u p +
      pU (pU f) (p.1, p.2, u p) * partialX u p ^ 2 + pU f (p.1, p.2, u p) * partialXX u p := by
  have h1 : partialX (fun r ↦ f (r.1, r.2, u r)) =
      fun q ↦ pX f (q.1, q.2, u q) + pU f (q.1, q.2, u q) * partialX u q :=
    funext fun q ↦ partialX_comp_surface (hf.of_le one_le_two) (hu.contDiffAt.of_le one_le_two)
  have hdiff_ux := diff_fst_cd1 (partialX_contDiff hu) p
  have hdiff_pU := diff_surface_fst (pU_contDiff hf) (hu.of_le one_le_two) p
  have hdiff_pX := diff_surface_fst (pX_contDiff hf) (hu.of_le one_le_two) p
  rw [partialXX_apply, h1, partialX_add hdiff_pX (hdiff_pU.mul hdiff_ux),
    partialX_mul hdiff_pU hdiff_ux,
    partialX_comp_surface (pX_contDiff hf) (hu.contDiffAt.of_le one_le_two),
    partialX_comp_surface (pU_contDiff hf) (hu.contDiffAt.of_le one_le_two),
    ← partialXX_apply, pU_pX_comm hf]; ring

private def kdvShiftedSoliton (x₀ t₀ u₀ k : ℝ) (p : ℝ × ℝ) : ℝ :=
  u₀ + 3 * k ^ 2 * sechSq (k * ((p.1 - x₀) - (1 + u₀ + k ^ 2) * (p.2 - t₀)) / 2)

private theorem deriv_comp_aff_shift {G : ℝ → ℝ} (hG : ContDiff ℝ 1 G) (a b r : ℝ) :
    deriv (fun y : ℝ ↦ G (a * (y + b))) r = a * deriv G (a * (r + b)) := by
  have ha : HasDerivAt (fun y : ℝ ↦ a * (y + b)) (a * (1 + 0)) r :=
    ((hasDerivAt_id r).add (hasDerivAt_const r b)).const_mul a
  have hc := ((hG.differentiable one_ne_zero _).hasDerivAt.comp r ha).deriv
  change deriv (G ∘ fun y : ℝ ↦ a * (y + b)) r = _; rw [hc]; ring

private theorem kdvShiftedSoliton_derivs (x₀ t₀ u₀ k : ℝ) :
    let c := 1 + u₀ + k ^ 2
    let F : ℝ → ℝ := fun r ↦ u₀ + 3 * k ^ 2 * sechSq ((k / 2) * (r - x₀ + c * t₀))
    ContDiff ℝ (⊤ : ℕ∞ω) F ∧ kdvShiftedSoliton x₀ t₀ u₀ k = (fun q ↦ F (q.1 - c * q.2)) ∧
    (∀ r, deriv F r = (3 / 2 : ℝ) * k ^ 3 * deriv sechSq ((k / 2) * (r - x₀ + c * t₀))) ∧
    (∀ r, deriv (deriv F) r =
      (3 / 4 : ℝ) * k ^ 4 * deriv (deriv sechSq) ((k / 2) * (r - x₀ + c * t₀))) ∧
    (∀ r, deriv (deriv (deriv F)) r =
      (3 / 8 : ℝ) * k ^ 5 * deriv (deriv (deriv sechSq)) ((k / 2) * (r - x₀ + c * t₀))) := by
  intro c F
  have hF : ContDiff ℝ (⊤ : ℕ∞ω) F := contDiff_const.add (contDiff_const.mul
    (sechSq_contDiff.comp (contDiff_const.mul
      ((contDiff_id.sub contDiff_const).add contDiff_const))))
  have hEq : kdvShiftedSoliton x₀ t₀ u₀ k = fun q ↦ F (q.1 - c * q.2) := by
    ext q; simp only [kdvShiftedSoliton, F, c]; ring_nf
  have hcd1 : ContDiff ℝ 3 (deriv sechSq) := deriv_contDiff (sechSq_contDiff.of_le le_top)
  have hcd2 : ContDiff ℝ 2 (deriv (deriv sechSq)) := deriv_contDiff hcd1
  have hsh : ∀ r, (k / 2) * (r + (-x₀ + c * t₀)) = (k / 2) * (r - x₀ + c * t₀) := fun r ↦ by ring
  have hd1 : ∀ r, deriv F r =
      (3 / 2 : ℝ) * k ^ 3 * deriv sechSq ((k / 2) * (r - x₀ + c * t₀)) := fun r ↦ by
    have h1 : F = fun y : ℝ ↦ u₀ + 3 * k ^ 2 * sechSq ((k / 2) * (y + (-x₀ + c * t₀))) := by
      ext y; dsimp [F]; rw [hsh]
    rw [h1, deriv_const_add', deriv_const_mul_field,
      deriv_comp_aff_shift (sechSq_contDiff.of_le le_top), hsh]; ring
  have hd2 : ∀ r, deriv (deriv F) r =
      (3 / 4 : ℝ) * k ^ 4 * deriv (deriv sechSq) ((k / 2) * (r - x₀ + c * t₀)) := fun r ↦ by
    have h1 : deriv F = fun y : ℝ ↦
        (3 / 2 : ℝ) * k ^ 3 * deriv sechSq ((k / 2) * (y + (-x₀ + c * t₀))) :=
      funext fun y ↦ by rw [hd1 y, hsh]
    rw [h1, deriv_const_mul_field, deriv_comp_aff_shift (hcd1.of_le (by norm_num)), hsh]; ring
  have hd3 : ∀ r, deriv (deriv (deriv F)) r =
      (3 / 8 : ℝ) * k ^ 5 * deriv (deriv (deriv sechSq)) ((k / 2) * (r - x₀ + c * t₀)) :=
    fun r ↦ by
      have h1 : deriv (deriv F) = fun y : ℝ ↦
          (3 / 4 : ℝ) * k ^ 4 * deriv (deriv sechSq) ((k / 2) * (y + (-x₀ + c * t₀))) :=
        funext fun y ↦ by rw [hd2 y, hsh]
      rw [h1, deriv_const_mul_field, deriv_comp_aff_shift (hcd2.of_le one_le_two), hsh]; ring
  exact ⟨hF, hEq, hd1, hd2, hd3⟩

private theorem kdvShiftedSoliton_deriv5 (x₀ t₀ u₀ k : ℝ) :
    let c := 1 + u₀ + k ^ 2
    let F : ℝ → ℝ := fun r ↦ u₀ + 3 * k ^ 2 * sechSq ((k / 2) * (r - x₀ + c * t₀))
    ∀ r, deriv (deriv (deriv (deriv (deriv F)))) r =
      (3 / 32 : ℝ) * k ^ 7 *
        deriv (deriv (deriv (deriv (deriv sechSq)))) ((k / 2) * (r - x₀ + c * t₀)) := by
  intro c F
  obtain ⟨_, _, _, _, hd3⟩ := kdvShiftedSoliton_derivs x₀ t₀ u₀ k
  have hcd3 : ContDiff ℝ 3 (deriv (deriv (deriv sechSq))) :=
    deriv_contDiff (deriv_contDiff (deriv_contDiff (sechSq_contDiff.of_le le_top)))
  have hcd4 : ContDiff ℝ 2 (deriv (deriv (deriv (deriv sechSq)))) := deriv_contDiff hcd3
  have hsh : ∀ r, (k / 2) * (r + (-x₀ + c * t₀)) = (k / 2) * (r - x₀ + c * t₀) := fun r ↦ by ring
  have hd4 : ∀ r, deriv (deriv (deriv (deriv F))) r =
      (3 / 16 : ℝ) * k ^ 6 *
        deriv (deriv (deriv (deriv sechSq))) ((k / 2) * (r - x₀ + c * t₀)) := fun r ↦ by
    have h1 : deriv (deriv (deriv F)) = fun y : ℝ ↦
        (3 / 8 : ℝ) * k ^ 5 * deriv (deriv (deriv sechSq)) ((k / 2) * (y + (-x₀ + c * t₀))) :=
      funext fun y ↦ by rw [hd3 y, hsh]
    rw [h1, deriv_const_mul_field, deriv_comp_aff_shift (hcd3.of_le (by norm_num)), hsh]; ring
  intro r
  have h1 : deriv (deriv (deriv (deriv F))) = fun y : ℝ ↦ (3 / 16 : ℝ) * k ^ 6 *
      deriv (deriv (deriv (deriv sechSq))) ((k / 2) * (y + (-x₀ + c * t₀))) :=
    funext fun y ↦ by rw [hd4 y, hsh]
  rw [h1, deriv_const_mul_field, deriv_comp_aff_shift (hcd4.of_le one_le_two), hsh]; ring

private theorem kdvShiftedSoliton_contDiff (x₀ t₀ u₀ k : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞ω) (kdvShiftedSoliton x₀ t₀ u₀ k) := by
  obtain ⟨hF, hEq, _, _, _⟩ := kdvShiftedSoliton_derivs x₀ t₀ u₀ k
  rw [hEq]; exact hF.comp (contDiff_fst.sub (contDiff_const.mul contDiff_snd))

private theorem kdvShiftedSoliton_isKdVTypeSolution (x₀ t₀ u₀ k : ℝ) :
    IsKdVTypeSolution (kdvShiftedSoliton x₀ t₀ u₀ k) := by
  obtain ⟨hF, hEq, hd1, _, hd3⟩ := kdvShiftedSoliton_derivs x₀ t₀ u₀ k
  let c := 1 + u₀ + k ^ 2
  refine ⟨(kdvShiftedSoliton_contDiff x₀ t₀ u₀ k).of_le le_top, fun p ↦ ?_⟩
  rw [kdvTypeResidual_apply, hEq,
    partialT_travelingWave c ((hF.of_le le_top).differentiable three_ne_zero _),
    partialX_travelingWave c ((hF.of_le le_top).differentiable three_ne_zero _),
    partialXXX_travelingWave c (hF.of_le le_top).contDiffAt]
  set r := p.1 - c * p.2; rw [hd1 r, hd3 r, deriv_sechSq, deriv3_sechSq]; dsimp [c]; ring

private theorem sechSq_zero : sechSq 0 = 1 := by simp [sechSq_apply]
private theorem deriv_sechSq_zero : deriv sechSq 0 = 0 := by simp [deriv_sechSq]
private theorem deriv2_sechSq_zero : deriv (deriv sechSq) 0 = -2 := by
  rw [deriv2_sechSq, sechSq_zero]; norm_num
private theorem deriv3_sechSq_zero : deriv (deriv (deriv sechSq)) 0 = 0 := by
  simp [deriv3_sechSq]

private theorem kdvShiftedSoliton_jets_at_center (x₀ t₀ u_val k : ℝ) :
    let u := kdvShiftedSoliton x₀ t₀ (u_val - 3 * k ^ 2) k
    u (x₀, t₀) = u_val ∧ partialX u (x₀, t₀) = 0 ∧ partialT u (x₀, t₀) = 0 ∧
    partialXX u (x₀, t₀) = -(3 / 2 : ℝ) * k ^ 4 ∧
    partialXT u (x₀, t₀) = (3 / 2 : ℝ) * (1 + u_val - 2 * k ^ 2) * k ^ 4 ∧
    partialXXX u (x₀, t₀) = 0 ∧ partialXXT u (x₀, t₀) = 0 := by
  intro u; let u₀ := u_val - 3 * k ^ 2; let c := 1 + u₀ + k ^ 2
  let F : ℝ → ℝ := fun r ↦ u₀ + 3 * k ^ 2 * sechSq ((k / 2) * (r - x₀ + c * t₀))
  obtain ⟨hF, hEq, hd1, hd2, hd3⟩ := kdvShiftedSoliton_derivs x₀ t₀ u₀ k
  have huEq : u = fun q ↦ F (q.1 - c * q.2) := hEq
  have harg : (k / 2) * (x₀ - c * t₀ - x₀ + c * t₀) = 0 := by ring
  have hF3 := (hF.of_le le_top).differentiable three_ne_zero
  have hxt : partialXT u (x₀, t₀) = -c * deriv (deriv F) (x₀ - c * t₀) := by
    have hev : partialX u =ᶠ[𝓝 (x₀, t₀)] fun q ↦ deriv F (q.1 - c * q.2) := by
      filter_upwards with q; rw [huEq, partialX_travelingWave c (hF3 _)]
    rw [partialXT_apply, partialT_congr_nhds hev,
      partialT_travelingWave c ((deriv_contDiff (hF.of_le le_top)).differentiable two_ne_zero _)]
  refine ⟨by simp [u, kdvShiftedSoliton, sechSq_zero], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [huEq, partialX_travelingWave c (hF3 _), hd1, harg, deriv_sechSq_zero, mul_zero]
  · rw [huEq, partialT_travelingWave c (hF3 _), hd1, harg, deriv_sechSq_zero]; ring
  · rw [huEq, partialXX_travelingWave c (hF.of_le le_top).contDiffAt, hd2, harg,
      deriv2_sechSq_zero]; ring
  · rw [hxt, hd2, harg, deriv2_sechSq_zero]; dsimp [c, u₀]; ring
  · rw [huEq, partialXXX_travelingWave c (hF.of_le le_top).contDiffAt, hd3, harg,
      deriv3_sechSq_zero, mul_zero]
  · rw [huEq, partialXXT_travelingWave c (hF.of_le le_top).contDiffAt, hd3, harg,
      deriv3_sechSq_zero, mul_zero]; ring

private theorem prolongKdVType_of_vanishing_odd_jets {X : PointVectorField}
    (hξ : ContDiff ℝ 3 X.ξ) (hη : ContDiff ℝ 3 X.η) (hφ : ContDiff ℝ 3 X.φ)
    {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 3 u) {p : ℝ × ℝ}
    (hux : partialX u p = 0) (hut : partialT u p = 0)
    (huxxx : partialXXX u p = 0) (huxxt : partialXXT u p = 0) :
    prolongKdVType X u p =
      pT X.φ (p.1, p.2, u p) + (1 + u p) * pX X.φ (p.1, p.2, u p) +
        pX (pX (pX X.φ)) (p.1, p.2, u p) +
      3 * (pX (pU X.φ) (p.1, p.2, u p) - pX (pX X.ξ) (p.1, p.2, u p)) * partialXX u p -
      3 * pX (pX X.η) (p.1, p.2, u p) * partialXT u p -
      3 * pU X.ξ (p.1, p.2, u p) * partialXX u p ^ 2 -
      3 * pU X.η (p.1, p.2, u p) * (partialXX u p * partialXT u p) := by
  have hu2 : ContDiff ℝ 2 u := hu.of_le (by norm_num)
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by norm_num)
  have hdiff_ux : ∀ q : ℝ × ℝ, DifferentiableAt ℝ (fun x ↦ partialX u (x, q.2)) q.1 :=
    fun q ↦ diff_fst_cd1 (partialX_contDiff hu2) q
  have hdiff_ut : ∀ q : ℝ × ℝ, DifferentiableAt ℝ (fun x ↦ partialT u (x, q.2)) q.1 :=
    fun q ↦ diff_fst_cd1 (partialT_contDiff hu2) q
  have hdiff_uxx : DifferentiableAt ℝ (fun x ↦ partialXX u (x, p.2)) p.1 :=
    diff_fst_cd1 (partialX_contDiff (partialX_contDiff hu)) p
  have hdiff_uxt : DifferentiableAt ℝ (fun x ↦ partialXT u (x, p.2)) p.1 :=
    diff_fst_cd1 (partialT_contDiff (partialX_contDiff hu)) p
  have h_dxx_ξ : partialXX (fun r ↦ X.ξ (r.1, r.2, u r)) p =
      pX (pX X.ξ) (p.1, p.2, u p) + pU X.ξ (p.1, p.2, u p) * partialXX u p := by
    rw [partialXX_comp_surface (hξ.of_le (by norm_num)) hu2 p, hux]; ring
  have h_dxx_η : partialXX (fun r ↦ X.η (r.1, r.2, u r)) p =
      pX (pX X.η) (p.1, p.2, u p) + pU X.η (p.1, p.2, u p) * partialXX u p := by
    rw [partialXX_comp_surface (hη.of_le (by norm_num)) hu2 p, hux]; ring
  have huxxx' : partialX (partialXX u) p = 0 := by rw [← partialXXX_apply]; exact huxxx
  have h_dxxx_φ : partialX (partialXX (fun r ↦ X.φ (r.1, r.2, u r))) p =
      pX (pX (pX X.φ)) (p.1, p.2, u p) + 3 * pX (pU X.φ) (p.1, p.2, u p) * partialXX u p := by
    have hxx_fn : partialXX (fun r ↦ X.φ (r.1, r.2, u r)) = fun q ↦
        pX (pX X.φ) (q.1, q.2, u q) + 2 * pX (pU X.φ) (q.1, q.2, u q) * partialX u q +
        pU (pU X.φ) (q.1, q.2, u q) * (partialX u q * partialX u q) +
        pU X.φ (q.1, q.2, u q) * partialXX u q := funext fun q ↦ by
      rw [partialXX_comp_surface (hφ.of_le (by norm_num)) hu2 q]; ring
    have ha := diff_surface_fst (pX_contDiff (pX_contDiff (hφ.of_le (by norm_num)))) hu1 p
    have hb1 :=
      (diff_surface_fst (pX_contDiff (pU_contDiff (hφ.of_le (by norm_num)))) hu1 p).const_mul 2
    have hc1 := diff_surface_fst (pU_contDiff (pU_contDiff (hφ.of_le (by norm_num)))) hu1 p
    have hd1 := diff_surface_fst (pU_contDiff (hφ.of_le (by norm_num))) hu1 p
    have hc2 : DifferentiableAt ℝ (fun x ↦ partialX u (x, p.2) * partialX u (x, p.2)) p.1 :=
      (hdiff_ux p).mul (hdiff_ux p)
    have hmul_c :
        partialX (fun q ↦ pU (pU X.φ) (q.1, q.2, u q) * (partialX u q * partialX u q)) p =
        partialX (fun q ↦ pU (pU X.φ) (q.1, q.2, u q)) p * (partialX u p * partialX u p) +
        pU (pU X.φ) (p.1, p.2, u p) * partialX (fun q ↦ partialX u q * partialX u q) p :=
      partialX_mul hc1 hc2
    rw [hxx_fn,
      partialX_add ((ha.add (hb1.mul (hdiff_ux p))).add (hc1.mul hc2)) (hd1.mul hdiff_uxx),
      partialX_add (ha.add (hb1.mul (hdiff_ux p))) (hc1.mul hc2),
      partialX_add ha (hb1.mul (hdiff_ux p)), partialX_mul hb1 (hdiff_ux p),
      hmul_c, partialX_mul hd1 hdiff_uxx, partialX_mul (hdiff_ux p) (hdiff_ux p),
      partialX_comp_surface (pX_contDiff (pX_contDiff (hφ.of_le (by norm_num)))) hu1.contDiffAt,
      partialX_comp_surface (pU_contDiff (hφ.of_le (by norm_num))) hu1.contDiffAt,
      hux, huxxx', ← partialXX_apply]; ring
  have hpXX_fn : prolongXX X u = fun q ↦
      partialXX (fun r ↦ X.φ (r.1, r.2, u r)) q -
      (partialXX (fun r ↦ X.ξ (r.1, r.2, u r)) q * partialX u q +
        partialX (fun r ↦ X.ξ (r.1, r.2, u r)) q * partialXX u q) -
      (partialXX (fun r ↦ X.η (r.1, r.2, u r)) q * partialT u q +
        partialX (fun r ↦ X.η (r.1, r.2, u r)) q * partialXT u q) -
      partialX (fun r ↦ X.ξ (r.1, r.2, u r)) q * partialXX u q -
      partialX (fun r ↦ X.η (r.1, r.2, u r)) q * partialXT u q := by
    have hdx_φ := fun q ↦ diff_surface_dx (hφ.of_le (by norm_num)) hu2 q
    have hdx_ξ := fun q ↦ diff_surface_dx (hξ.of_le (by norm_num)) hu2 q
    have hdx_η := fun q ↦ diff_surface_dx (hη.of_le (by norm_num)) hu2 q
    ext q; rw [prolongXX_apply, funext (prolongX_apply X u),
      partialX_sub ((hdx_φ q).sub ((hdx_ξ q).mul (hdiff_ux q))) ((hdx_η q).mul (hdiff_ut q)),
      partialX_sub (hdx_φ q) ((hdx_ξ q).mul (hdiff_ux q)),
      partialX_mul (hdx_ξ q) (hdiff_ux q), partialX_mul (hdx_η q) (hdiff_ut q),
      ← partialT_partialX_eq hu2.contDiffAt, ← partialXT_apply]
    simp only [← partialXX_apply]
  have hpXXX_at_p : prolongXXX X u p =
      pX (pX (pX X.φ)) (p.1, p.2, u p) +
      3 * (pX (pU X.φ) (p.1, p.2, u p) - pX (pX X.ξ) (p.1, p.2, u p)) * partialXX u p -
      3 * pX (pX X.η) (p.1, p.2, u p) * partialXT u p -
      3 * pU X.ξ (p.1, p.2, u p) * partialXX u p ^ 2 -
      3 * pU X.η (p.1, p.2, u p) * (partialXX u p * partialXT u p) := by
    rw [prolongXXX_apply]; simp only [huxxx, huxxt, mul_zero, sub_zero]; rw [hpXX_fn]
    have huxxt' : partialX (partialXT u) p = 0 :=
      (partialX_partialXT_eq_partialXXT hu.contDiffAt).trans huxxt
    have t0 := diff_surface_dxx hφ hu p; have t1_1 := diff_surface_dxx hξ hu p
    have t2_1 := diff_surface_dx (hξ.of_le (by norm_num)) hu2 p
    have t3_1 := diff_surface_dxx hη hu p
    have t4_1 := diff_surface_dx (hη.of_le (by norm_num)) hu2 p
    rw [partialX_sub (((t0.sub ((t1_1.mul (hdiff_ux p)).add (t2_1.mul hdiff_uxx))).sub
        ((t3_1.mul (hdiff_ut p)).add (t4_1.mul hdiff_uxt))).sub (t2_1.mul hdiff_uxx))
        (t4_1.mul hdiff_uxt),
      partialX_sub ((t0.sub ((t1_1.mul (hdiff_ux p)).add (t2_1.mul hdiff_uxx))).sub
        ((t3_1.mul (hdiff_ut p)).add (t4_1.mul hdiff_uxt))) (t2_1.mul hdiff_uxx),
      partialX_sub (t0.sub ((t1_1.mul (hdiff_ux p)).add (t2_1.mul hdiff_uxx)))
        ((t3_1.mul (hdiff_ut p)).add (t4_1.mul hdiff_uxt)),
      partialX_sub t0 ((t1_1.mul (hdiff_ux p)).add (t2_1.mul hdiff_uxx)),
      partialX_add (t1_1.mul (hdiff_ux p)) (t2_1.mul hdiff_uxx),
      partialX_add (t3_1.mul (hdiff_ut p)) (t4_1.mul hdiff_uxt),
      partialX_mul t1_1 (hdiff_ux p), partialX_mul t2_1 hdiff_uxx,
      partialX_mul t3_1 (hdiff_ut p), partialX_mul t4_1 hdiff_uxt,
      ← partialT_partialX_eq hu2.contDiffAt, ← partialXT_apply]
    simp only [← partialXX_apply]
    rw [hux, hut, huxxx', huxxt', h_dxxx_φ, h_dxx_ξ, h_dxx_η]; ring
  have hpT_at_p : prolongT X u p = pT X.φ (p.1, p.2, u p) := by
    rw [prolongT_apply, partialT_comp_surface (hφ.of_le (by norm_num)) hu1.contDiffAt, hux, hut]
    ring
  have hpX_at_p : prolongX X u p = pX X.φ (p.1, p.2, u p) := by
    rw [prolongX_apply, partialX_comp_surface (hφ.of_le (by norm_num)) hu1.contDiffAt, hux, hut]
    ring
  rw [prolongKdVType_apply, hpT_at_p, hpX_at_p, hpXXX_at_p, hux]; ring

private theorem necessity_step1 (X : PointVectorField)
    (hξ : ContDiff ℝ 3 X.ξ) (hη : ContDiff ℝ 3 X.η) (hφ : ContDiff ℝ 3 X.φ)
    (hsym : ∀ u : ℝ × ℝ → ℝ, IsKdVTypeSolution u → ∀ p : ℝ × ℝ, prolongKdVType X u p = 0)
    (q : ℝ × ℝ × ℝ) :
    pU X.η q = 0 ∧ pU X.ξ q = 0 ∧ pX (pX X.η) q = 0 ∧
    pX (pU X.φ) q = pX (pX X.ξ) q ∧
    pT X.φ q + (1 + q.2.2) * pX X.φ q + pX (pX (pX X.φ)) q = 0 := by
  let A := pT X.φ q + (1 + q.2.2) * pX X.φ q + pX (pX (pX X.φ)) q
  let B := (pX (pU X.φ) q - pX (pX X.ξ) q) + (1 + q.2.2) * pX (pX X.η) q
  let C := pX (pX X.η) q; let D := pU X.ξ q - (1 + q.2.2) * pU X.η q; let E := pU X.η q
  have hpoly : ∀ k : ℝ, A - (9 / 2 : ℝ) * B * k ^ 4 + 9 * C * k ^ 6 -
      (27 / 4 : ℝ) * D * k ^ 8 - (27 / 2 : ℝ) * E * k ^ 10 = 0 := fun k ↦ by
    have hsol := kdvShiftedSoliton_isKdVTypeSolution q.1 q.2.1 (q.2.2 - 3 * k ^ 2) k
    obtain ⟨hu0, hux, hut, huxx, huxt, huxxx, huxxt⟩ :=
      kdvShiftedSoliton_jets_at_center q.1 q.2.1 q.2.2 k
    have hpr := prolongKdVType_of_vanishing_odd_jets hξ hη hφ hsol.1 hux hut huxxx huxxt
    have hk0 := hsym _ hsol (q.1, q.2.1); dsimp only at hpr hu0 huxx huxt
    rw [hk0, hu0, huxx, huxt, show (q.1, q.2.1, q.2.2) = q by ext <;> rfl] at hpr
    dsimp only [A, B, C, D, E]; linarith [hpr]
  have hp0 := hpoly 0; have hp1 := hpoly 1; have hp2 := hpoly 2
  have hp3 := hpoly 3; have hp4 := hpoly 4; norm_num at hp0 hp1 hp2 hp3 hp4
  have hE : E = 0 := by linarith
  have hD : D = 0 := by linarith
  have hC : C = 0 := by linarith
  have hB : B = 0 := by linarith
  dsimp only [A, B, C, D, E] at hp0 hB hC hD hE
  rw [hE, mul_zero, sub_zero] at hD; rw [hC, mul_zero, add_zero, sub_eq_zero] at hB
  exact ⟨hE, hD, hC, hB, hp0⟩

private theorem sechSq_one_bounds :
    (0 : ℝ) < sechSq 1 ∧ Real.tanh 1 ≠ 0 ∧
    (4 * sechSq 1 - 6 * sechSq 1 ^ 2 ≠ 0) ∧ (-8 + 24 * sechSq 1 ≠ 0) := by
  have hlo16 : (17 / 16 : ℝ) < Real.exp (1 / 16) := by
    linarith [Real.add_one_lt_exp (by norm_num : (1 / 16 : ℝ) ≠ 0)]
  have hhi16 : Real.exp (1 / 16) < 16 / 15 := by
    have hneg : (15 / 16 : ℝ) < Real.exp (-(1 / 16)) := by
      linarith [Real.add_one_lt_exp (by norm_num : -(1 / 16 : ℝ) ≠ 0)]
    rw [Real.exp_neg, lt_inv_comm₀ (by norm_num : (0 : ℝ) < 15 / 16) (Real.exp_pos _)] at hneg
    linarith
  have hexp1 : Real.exp 1 = Real.exp (1 / 16) ^ 16 := by rw [← Real.exp_nat_mul]; norm_num
  have hexp1_lo : (17 / 16 : ℝ) ^ 16 < Real.exp 1 := by
    rw [hexp1]; exact pow_lt_pow_left₀ hlo16 (by norm_num) (by norm_num)
  have hexp1_hi : Real.exp 1 < (16 / 15 : ℝ) ^ 16 := by
    rw [hexp1]; exact pow_lt_pow_left₀ hhi16 (Real.exp_pos _).le (by norm_num)
  have he1_lo : (263 / 100 : ℝ) < Real.exp 1 :=
    lt_trans (by norm_num : (263 / 100 : ℝ) < (17 / 16) ^ 16) hexp1_lo
  have he1_hi : Real.exp 1 < (282 / 100 : ℝ) :=
    lt_trans hexp1_hi (by norm_num : (16 / 15 : ℝ) ^ 16 < 282 / 100)
  have hen1_lo : (35 / 100 : ℝ) < Real.exp (-1) := by
    have h1 := inv_strictAnti₀ (Real.exp_pos _) hexp1_hi
    rw [Real.exp_neg]; norm_num at h1 ⊢; linarith
  have hen1_hi : Real.exp (-1) < (39 / 100 : ℝ) := by
    have h1 := inv_strictAnti₀ (pow_pos (by norm_num : (0 : ℝ) < 17 / 16) 16) hexp1_lo
    rw [Real.exp_neg]; norm_num at h1 ⊢; linarith
  have hcosh_lo : (149 / 100 : ℝ) < Real.cosh 1 := by rw [Real.cosh_eq]; linarith
  have hcosh_hi : Real.cosh 1 < 161 / 100 := by rw [Real.cosh_eq]; linarith
  have hcosh2_lo : (222 / 100 : ℝ) < Real.cosh 1 ^ 2 := by nlinarith
  have hcosh2_hi : Real.cosh 1 ^ 2 < 260 / 100 := by nlinarith
  have hs_pos : (0 : ℝ) < sechSq 1 := div_pos zero_lt_one (by linarith)
  have hs_lo : (100 / 260 : ℝ) < sechSq 1 := by
    rw [sechSq_apply, lt_div_iff₀ (by linarith)]; linarith
  have hs_hi : sechSq 1 < 100 / 222 := by
    rw [sechSq_apply, div_lt_iff₀ (by linarith)]; linarith
  have htanh : Real.tanh 1 ≠ 0 := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq]
    have h1 : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
    have h2 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    exact div_ne_zero (by linarith) (by linarith)
  refine ⟨hs_pos, htanh, ?_, by linarith⟩
  rw [show 4 * sechSq 1 - 6 * sechSq 1 ^ 2 = 2 * sechSq 1 * (2 - 3 * sechSq 1) by ring]
  exact mul_ne_zero (mul_ne_zero two_ne_zero hs_pos.ne') (by linarith)

private theorem kdvShiftedSoliton_jets_at_one (x₀ t₀ u_val k : ℝ) (hk : k ≠ 0) :
    let u := kdvShiftedSoliton (x₀ - 2 / k) t₀ (u_val - 3 * k ^ 2 * sechSq 1) k
    u (x₀, t₀) = u_val ∧
    partialX u (x₀, t₀) = -3 * Real.tanh 1 * sechSq 1 * k ^ 3 ∧
    partialXX u (x₀, t₀) = (3 / 4 : ℝ) * (4 * sechSq 1 - 6 * sechSq 1 ^ 2) * k ^ 4 ∧
    partialXXX u (x₀, t₀) =
      (3 / 8 : ℝ) * (-8 + 24 * sechSq 1) * Real.tanh 1 * sechSq 1 * k ^ 5 ∧
    partialX (partialX (partialXXX u)) (x₀, t₀) =
      (3 / 32 : ℝ) * deriv (deriv (deriv (deriv (deriv sechSq)))) 1 * k ^ 7 := by
  intro u; let x₁ := x₀ - 2 / k; let u₀ := u_val - 3 * k ^ 2 * sechSq 1; let c := 1 + u₀ + k ^ 2
  let F : ℝ → ℝ := fun r ↦ u₀ + 3 * k ^ 2 * sechSq ((k / 2) * (r - x₁ + c * t₀))
  obtain ⟨hF, hEq, hd1, hd2, hd3⟩ := kdvShiftedSoliton_derivs x₁ t₀ u₀ k
  have huEq : u = fun q ↦ F (q.1 - c * q.2) := hEq
  have harg : (k / 2) * (x₀ - c * t₀ - x₁ + c * t₀) = 1 := by
    dsimp only [x₁]; field_simp [hk]; ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have harg0 : k * (x₀ - (x₀ - 2 / k)) / 2 = 1 := by field_simp [hk]; ring
    simp only [u, kdvShiftedSoliton, sub_self, mul_zero, sub_zero]; rw [harg0]; ring
  · rw [huEq, partialX_travelingWave c ((hF.of_le le_top).differentiable three_ne_zero _),
      hd1, harg, deriv_sechSq]; ring
  · rw [huEq, partialXX_travelingWave c (hF.of_le le_top).contDiffAt, hd2, harg, deriv2_sechSq]
    ring
  · rw [huEq, partialXXX_travelingWave c (hF.of_le le_top).contDiffAt, hd3, harg, deriv3_sechSq]
    ring
  · have hd5 := kdvShiftedSoliton_deriv5 x₁ t₀ u₀ k (x₀ - c * t₀)
    have hcd3 : ContDiff ℝ 2 (deriv (deriv (deriv F))) :=
      deriv_contDiff (deriv_contDiff (deriv_contDiff (hF.of_le le_top)))
    rw [show partialX (partialX (partialXXX u)) (x₀, t₀) = partialXX (partialXXX u) (x₀, t₀)
        from (partialXX_apply (partialXXX u) (x₀, t₀)).symm,
      show partialXXX u = fun q ↦ deriv (deriv (deriv F)) (q.1 - c * q.2) from funext fun q ↦ by
        rw [huEq, partialXXX_travelingWave c (hF.of_le le_top).contDiffAt],
      partialXX_travelingWave c hcd3.contDiffAt, hd5, harg]; ring

private theorem prolongKdVType_of_indep_u {X : PointVectorField}
    (hξ : ContDiff ℝ 3 X.ξ) (hη : ContDiff ℝ 3 X.η) (hφ : ContDiff ℝ 3 X.φ)
    (hUξ : ∀ q, pU X.ξ q = 0) (hUη : ∀ q, pU X.η q = 0)
    (hXXη : ∀ q, pX (pX X.η) q = 0) (hXUφ : ∀ q, pX (pU X.φ) q = pX (pX X.ξ) q)
    {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 5 u) {p : ℝ × ℝ}
    (hsol : kdvTypeResidual u p = 0) (hsol_xx : partialXX (kdvTypeResidual u) p = 0) :
    prolongKdVType X u p =
      (pT X.φ (p.1, p.2, u p) + (1 + u p) * pX X.φ (p.1, p.2, u p) +
        pX (pX (pX X.φ)) (p.1, p.2, u p)) +
      ((1 + u p) * (pT X.η (p.1, p.2, u p) - pX X.ξ (p.1, p.2, u p)) -
        pT X.ξ (p.1, p.2, u p) + X.φ (p.1, p.2, u p) +
        3 * pX (pX (pU X.φ)) (p.1, p.2, u p) - pX (pX (pX X.ξ)) (p.1, p.2, u p) +
        (1 + u p) ^ 2 * pX X.η (p.1, p.2, u p)) * partialX u p +
      pX (pU (pU X.φ)) (p.1, p.2, u p) * partialX u p ^ 2 +
      pU (pU (pU X.φ)) (p.1, p.2, u p) * partialX u p ^ 3 +
      (3 * pU (pU X.φ) (p.1, p.2, u p) + 9 * pX X.η (p.1, p.2, u p)) *
        (partialX u p * partialXX u p) +
      (pT X.η (p.1, p.2, u p) - 3 * pX X.ξ (p.1, p.2, u p) +
        4 * (1 + u p) * pX X.η (p.1, p.2, u p)) * partialXXX u p +
      3 * pX X.η (p.1, p.2, u p) * partialX (partialX (partialXXX u)) p := by
  have hu3 : ContDiff ℝ 3 u := hu.of_le (by norm_num)
  have hu2 : ContDiff ℝ 2 u := hu.of_le (by norm_num)
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by norm_num)
  have hut : partialT u p = -(1 + u p) * partialX u p - partialXXX u p := by
    rw [kdvTypeResidual_apply] at hsol; linarith
  have hdiff_u : ∀ q : ℝ × ℝ, DifferentiableAt ℝ (fun x ↦ u (x, q.2)) q.1 :=
    fun q ↦ diff_fst_cd1 hu1 q
  have hdiff_ux : ∀ q : ℝ × ℝ, DifferentiableAt ℝ (fun x ↦ partialX u (x, q.2)) q.1 :=
    fun q ↦ diff_fst_cd1 (partialX_contDiff hu2) q
  have hdiff_uxx : ∀ q : ℝ × ℝ, DifferentiableAt ℝ (fun x ↦ partialXX u (x, q.2)) q.1 :=
    fun q ↦ diff_fst_cd1 (partialX_contDiff (partialX_contDiff hu3)) q
  have hdiff_ut : ∀ q : ℝ × ℝ, DifferentiableAt ℝ (fun x ↦ partialT u (x, q.2)) q.1 :=
    fun q ↦ diff_fst_cd1 (partialT_contDiff hu2) q
  have huxxx_cd : ContDiff ℝ 2 (partialXXX u) :=
    partialX_contDiff (partialX_contDiff (partialX_contDiff hu))
  have hdiff_uxxx : ∀ q : ℝ × ℝ, DifferentiableAt ℝ (fun x ↦ partialXXX u (x, q.2)) q.1 :=
    fun q ↦ diff_fst_cd1 (huxxx_cd.of_le one_le_two) q
  have huxxt : partialXXT u p =
      -(1 + u p) * partialXXX u p - 3 * partialX u p * partialXX u p -
      partialX (partialX (partialXXX u)) p := by
    have hr1_fn : partialX (kdvTypeResidual u) = fun q ↦
        partialXT u q + partialXX u q + partialX u q * partialX u q + u q * partialXX u q +
          partialX (partialXXX u) q := funext fun q ↦ by
      rw [funext (kdvTypeResidual_apply u),
        partialX_add (((hdiff_ut q).add (hdiff_ux q)).add ((hdiff_u q).mul (hdiff_ux q)))
          (hdiff_uxxx q),
        partialX_add ((hdiff_ut q).add (hdiff_ux q)) ((hdiff_u q).mul (hdiff_ux q)),
        partialX_add (hdiff_ut q) (hdiff_ux q), partialX_mul (hdiff_u q) (hdiff_ux q),
        ← partialXX_apply, partialXT_apply, partialT_partialX_eq hu2.contDiffAt]; ring
    have hdiff_uxt : DifferentiableAt ℝ (fun x ↦ partialXT u (x, p.2)) p.1 :=
      diff_fst_cd1 (partialT_contDiff (partialX_contDiff hu3)) p
    have hdiff_uxxxx := diff_fst_cd1 (partialX_contDiff huxxx_cd) p
    rw [partialXX_apply, hr1_fn,
      partialX_add (((hdiff_uxt.add (hdiff_uxx p)).add ((hdiff_ux p).mul (hdiff_ux p))).add
        ((hdiff_u p).mul (hdiff_uxx p))) hdiff_uxxxx,
      partialX_add ((hdiff_uxt.add (hdiff_uxx p)).add ((hdiff_ux p).mul (hdiff_ux p)))
        ((hdiff_u p).mul (hdiff_uxx p)),
      partialX_add (hdiff_uxt.add (hdiff_uxx p)) ((hdiff_ux p).mul (hdiff_ux p)),
      partialX_add hdiff_uxt (hdiff_uxx p), partialX_mul (hdiff_u p) (hdiff_uxx p),
      partialX_mul (hdiff_ux p) (hdiff_ux p),
      partialX_partialXT_eq_partialXXT hu3.contDiffAt, ← partialXXX_apply] at hsol_xx
    simp only [← partialXX_apply] at hsol_xx
    rw [partialXX_apply (partialXXX u) p] at hsol_xx; linarith [hsol_xx]
  have hU_pXξ : ∀ q, pU (pX X.ξ) q = 0 := fun q ↦ by
    rw [pU_pX_comm (hξ.of_le (by norm_num)), funext hUξ, pX]; exact deriv_const _ _
  have hU_pXη : ∀ q, pU (pX X.η) q = 0 := fun q ↦ by
    rw [pU_pX_comm (hη.of_le (by norm_num)), funext hUη, pX]; exact deriv_const _ _
  have hpX_eq : ∀ q, prolongX X u q =
      pX X.φ (q.1, q.2, u q) + (pU X.φ (q.1, q.2, u q) - pX X.ξ (q.1, q.2, u q)) * partialX u q -
      pX X.η (q.1, q.2, u q) * partialT u q := fun q ↦ by
    rw [prolongX_apply, partialX_comp_surface (hφ.of_le (by norm_num)) hu1.contDiffAt,
      partialX_comp_surface (hξ.of_le (by norm_num)) hu1.contDiffAt,
      partialX_comp_surface (hη.of_le (by norm_num)) hu1.contDiffAt, hUξ, hUη]; ring
  have hpXX_eq : ∀ q, prolongXX X u q =
      pX (pX X.φ) (q.1, q.2, u q) + pX (pX X.ξ) (q.1, q.2, u q) * partialX u q +
      pU (pU X.φ) (q.1, q.2, u q) * (partialX u q * partialX u q) +
      (pU X.φ (q.1, q.2, u q) - 2 * pX X.ξ (q.1, q.2, u q)) * partialXX u q -
      2 * pX X.η (q.1, q.2, u q) * partialXT u q := fun q ↦ by
    rw [prolongXX_apply, funext hpX_eq,
      partialX_comp_surface (hξ.of_le (by norm_num)) hu1.contDiffAt,
      partialX_comp_surface (hη.of_le (by norm_num)) hu1.contDiffAt, hUξ, hUη]
    have hd_a := diff_surface_fst (pX_contDiff (hφ.of_le (by norm_num))) hu1 q
    have hd_b1 := diff_surface_fst ((pU_contDiff (hφ.of_le (by norm_num))).sub
      (pX_contDiff (hξ.of_le (by norm_num)))) hu1 q
    have hd_c1 := diff_surface_fst (pX_contDiff (hη.of_le (by norm_num))) hu1 q
    have hsub_x : pX (fun r ↦ pU X.φ r - pX X.ξ r) (q.1, q.2, u q) =
        pX (pU X.φ) (q.1, q.2, u q) - pX (pX X.ξ) (q.1, q.2, u q) :=
      ((hasDerivAt_sliceX (pU_contDiff (hφ.of_le (by norm_num))) q.1 q.2 (u q)).sub
        (hasDerivAt_sliceX (pX_contDiff (hξ.of_le (by norm_num))) q.1 q.2 (u q))).deriv
    have hsub_u : pU (fun r ↦ pU X.φ r - pX X.ξ r) (q.1, q.2, u q) =
        pU (pU X.φ) (q.1, q.2, u q) - pU (pX X.ξ) (q.1, q.2, u q) :=
      ((hasDerivAt_sliceU (pU_contDiff (hφ.of_le (by norm_num))) q.1 q.2 (u q)).sub
        (hasDerivAt_sliceU (pX_contDiff (hξ.of_le (by norm_num))) q.1 q.2 (u q))).deriv
    rw [partialX_sub (hd_a.add (hd_b1.mul (hdiff_ux q))) (hd_c1.mul (hdiff_ut q)),
      partialX_add hd_a (hd_b1.mul (hdiff_ux q)),
      partialX_mul hd_b1 (hdiff_ux q), partialX_mul hd_c1 (hdiff_ut q),
      partialX_comp_surface (pX_contDiff (hφ.of_le (by norm_num))) hu1.contDiffAt,
      partialX_comp_surface ((pU_contDiff (hφ.of_le (by norm_num))).sub
        (pX_contDiff (hξ.of_le (by norm_num)))) hu1.contDiffAt,
      partialX_comp_surface (pX_contDiff (hη.of_le (by norm_num))) hu1.contDiffAt,
      ← partialXX_apply, ← partialT_partialX_eq hu2.contDiffAt, ← partialXT_apply,
      hsub_x, hsub_u, pU_pX_comm (hφ.of_le (by norm_num)),
      hXUφ, hU_pXξ, hXXη, hU_pXη]; ring
  have hpXXX_eq : prolongXXX X u p =
      pX (pX (pX X.φ)) (p.1, p.2, u p) +
      (3 * pX (pX (pU X.φ)) (p.1, p.2, u p) - pX (pX (pX X.ξ)) (p.1, p.2, u p)) * partialX u p +
      pX (pU (pU X.φ)) (p.1, p.2, u p) * partialX u p ^ 2 +
      pU (pU (pU X.φ)) (p.1, p.2, u p) * partialX u p ^ 3 +
      3 * pU (pU X.φ) (p.1, p.2, u p) * partialX u p * partialXX u p +
      (pU X.φ (p.1, p.2, u p) - 3 * pX X.ξ (p.1, p.2, u p)) * partialXXX u p -
      3 * pX X.η (p.1, p.2, u p) * partialXXT u p := by
    rw [prolongXXX_apply, funext hpXX_eq,
      partialX_comp_surface (hξ.of_le (by norm_num)) hu1.contDiffAt,
      partialX_comp_surface (hη.of_le (by norm_num)) hu1.contDiffAt, hUξ, hUη]
    have h2pXξ : ContDiff ℝ 1 (fun r ↦ 2 * pX X.ξ r) :=
      contDiff_const.mul (pX_contDiff (hξ.of_le (by norm_num)))
    have hdiff_uxt : DifferentiableAt ℝ (fun x ↦ partialXT u (x, p.2)) p.1 :=
      diff_fst_cd1 (partialT_contDiff (partialX_contDiff hu3)) p
    have hd_a := diff_surface_fst (pX_contDiff (pX_contDiff (hφ.of_le (by norm_num)))) hu1 p
    have hd_b1 := diff_surface_fst (pX_contDiff (pX_contDiff (hξ.of_le (by norm_num)))) hu1 p
    have hd_c1 := diff_surface_fst (pU_contDiff (pU_contDiff (hφ.of_le (by norm_num)))) hu1 p
    have hd_c2 : DifferentiableAt ℝ (fun x ↦ partialX u (x, p.2) * partialX u (x, p.2)) p.1 :=
      (hdiff_ux p).mul (hdiff_ux p)
    have hd_d1 := diff_surface_fst ((pU_contDiff (hφ.of_le (by norm_num))).sub h2pXξ) hu1 p
    have hd_e1 := (diff_surface_fst (pX_contDiff (hη.of_le (by norm_num))) hu1 p).const_mul 2
    have hmul_c :
        partialX (fun q ↦ pU (pU X.φ) (q.1, q.2, u q) * (partialX u q * partialX u q)) p =
        partialX (fun q ↦ pU (pU X.φ) (q.1, q.2, u q)) p * (partialX u p * partialX u p) +
        pU (pU X.φ) (p.1, p.2, u p) * partialX (fun q ↦ partialX u q * partialX u q) p :=
      partialX_mul hd_c1 hd_c2
    rw [partialX_sub (((hd_a.add (hd_b1.mul (hdiff_ux p))).add (hd_c1.mul hd_c2)).add
        (hd_d1.mul (hdiff_uxx p))) (hd_e1.mul hdiff_uxt),
      partialX_add ((hd_a.add (hd_b1.mul (hdiff_ux p))).add (hd_c1.mul hd_c2))
        (hd_d1.mul (hdiff_uxx p)),
      partialX_add (hd_a.add (hd_b1.mul (hdiff_ux p))) (hd_c1.mul hd_c2),
      partialX_add hd_a (hd_b1.mul (hdiff_ux p)), partialX_mul hd_b1 (hdiff_ux p),
      hmul_c, partialX_mul hd_d1 (hdiff_uxx p), partialX_mul hd_e1 hdiff_uxt,
      partialX_const_mul, partialX_mul (hdiff_ux p) (hdiff_ux p),
      partialX_comp_surface (pX_contDiff (pX_contDiff (hφ.of_le (by norm_num)))) hu1.contDiffAt,
      partialX_comp_surface (pX_contDiff (pX_contDiff (hξ.of_le (by norm_num)))) hu1.contDiffAt,
      partialX_comp_surface (pU_contDiff (pU_contDiff (hφ.of_le (by norm_num)))) hu1.contDiffAt,
      partialX_comp_surface ((pU_contDiff (hφ.of_le (by norm_num))).sub h2pXξ) hu1.contDiffAt,
      partialX_comp_surface (pX_contDiff (hη.of_le (by norm_num))) hu1.contDiffAt,
      ← partialXX_apply, ← partialXXX_apply, partialXT_apply,
      partialX_partialXT_eq_partialXXT hu3.contDiffAt]
    have hU_pXXφ : pU (pX (pX X.φ)) (p.1, p.2, u p) = pX (pX (pX X.ξ)) (p.1, p.2, u p) := by
      rw [pU_pX_comm (pX_contDiff (hφ.of_le (by norm_num))),
        funext fun q ↦ pU_pX_comm (hφ.of_le (by norm_num)) q, funext hXUφ]
    have hXXUφ : pX (pX (pU X.φ)) (p.1, p.2, u p) = pX (pX (pX X.ξ)) (p.1, p.2, u p) := by
      rw [funext hXUφ]
    have hU_pXXξ : pU (pX (pX X.ξ)) (p.1, p.2, u p) = 0 := by
      rw [pU_pX_comm (pX_contDiff (hξ.of_le (by norm_num))), funext hU_pXξ, pX]
      exact deriv_const _ _
    have hsub_px2 : pX (fun r ↦ pU X.φ r - 2 * pX X.ξ r) (p.1, p.2, u p) =
        pX (pU X.φ) (p.1, p.2, u p) - 2 * pX (pX X.ξ) (p.1, p.2, u p) :=
      ((hasDerivAt_sliceX (pU_contDiff (hφ.of_le (by norm_num))) p.1 p.2 (u p)).sub
        ((hasDerivAt_sliceX (pX_contDiff (hξ.of_le (by norm_num))) p.1 p.2 (u p)).const_mul
          2)).deriv
    have hsub_pu2 : pU (fun r ↦ pU X.φ r - 2 * pX X.ξ r) (p.1, p.2, u p) =
        pU (pU X.φ) (p.1, p.2, u p) := by
      have hd := ((hasDerivAt_sliceU (pU_contDiff (hφ.of_le (by norm_num))) p.1 p.2 (u p)).sub
        ((hasDerivAt_sliceU (pX_contDiff (hξ.of_le (by norm_num))) p.1 p.2 (u p)).const_mul
          2)).deriv
      exact hd.trans (by
        change pU (pU X.φ) (p.1, p.2, u p) - 2 * pU (pX X.ξ) (p.1, p.2, u p) = _
        rw [hU_pXξ]; ring)
    rw [hU_pXXφ, hXXUφ, hU_pXXξ, hU_pXη, hsub_px2, hsub_pu2, hXUφ, hXXη]; ring
  have hpT_eq : prolongT X u p =
      pT X.φ (p.1, p.2, u p) + (pU X.φ (p.1, p.2, u p) - pT X.η (p.1, p.2, u p)) * partialT u p -
      pT X.ξ (p.1, p.2, u p) * partialX u p := by
    rw [prolongT_apply, partialT_comp_surface (hφ.of_le (by norm_num)) hu1.contDiffAt,
      partialT_comp_surface (hξ.of_le (by norm_num)) hu1.contDiffAt,
      partialT_comp_surface (hη.of_le (by norm_num)) hu1.contDiffAt, hUξ, hUη]; ring
  rw [prolongKdVType_apply, hpT_eq, hpX_eq, hpXXX_eq, hut, huxxt]; ring

private theorem pT_linComb_φ {X : PointVectorField}
    (hξ : ContDiff ℝ 2 X.ξ) (hη : ContDiff ℝ 2 X.η)
    (hφ : X.φ = fun r ↦ pT X.ξ r - (2 / 3 : ℝ) * (1 + r.2.2) * pT X.η r) (q : ℝ × ℝ × ℝ) :
    pT X.φ q = pT (pT X.ξ) q - (2 / 3 : ℝ) * (1 + q.2.2) * pT (pT X.η) q := by
  have hd : HasDerivAt
      (fun t : ℝ ↦ pT X.ξ (q.1, t, q.2.2) - (2 / 3 : ℝ) * (1 + q.2.2) * pT X.η (q.1, t, q.2.2))
      (pT (pT X.ξ) q - (2 / 3 : ℝ) * (1 + q.2.2) * pT (pT X.η) q) q.2.1 :=
    (hasDerivAt_sliceT (pT_contDiff hξ) q.1 q.2.1 q.2.2).sub
      ((hasDerivAt_sliceT (pT_contDiff hη) q.1 q.2.1 q.2.2).const_mul ((2 / 3 : ℝ) * (1 + q.2.2)))
  rw [hφ, pT, hd.deriv]

private theorem pX_linComb_φ {X : PointVectorField}
    (hξ : ContDiff ℝ 2 X.ξ) (hη : ContDiff ℝ 2 X.η)
    (hφ : X.φ = fun r ↦ pT X.ξ r - (2 / 3 : ℝ) * (1 + r.2.2) * pT X.η r) (q : ℝ × ℝ × ℝ) :
    pX X.φ q = pX (pT X.ξ) q - (2 / 3 : ℝ) * (1 + q.2.2) * pX (pT X.η) q := by
  have hd : HasDerivAt (fun x : ℝ ↦
      pT X.ξ (x, q.2.1, q.2.2) - (2 / 3 : ℝ) * (1 + q.2.2) * pT X.η (x, q.2.1, q.2.2))
      (pX (pT X.ξ) q - (2 / 3 : ℝ) * (1 + q.2.2) * pX (pT X.η) q) q.1 :=
    (hasDerivAt_sliceX (pT_contDiff hξ) q.1 q.2.1 q.2.2).sub
      ((hasDerivAt_sliceX (pT_contDiff hη) q.1 q.2.1 q.2.2).const_mul ((2 / 3 : ℝ) * (1 + q.2.2)))
  rw [hφ, pX, hd.deriv]

private theorem indep_u_of_pU_zero {f : ℝ × ℝ × ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hU : ∀ q, pU f q = 0) (x t u₁ u₂ : ℝ) : f (x, t, u₁) = f (x, t, u₂) :=
  isConst_of_deriv_eq_zero' (fun u ↦ (hasDerivAt_sliceU hf x t u).differentiableAt)
    (fun u ↦ hU (x, t, u)) u₁ u₂

private theorem pX_indep_u {f : ℝ × ℝ × ℝ → ℝ}
    (hind : ∀ x t u₁ u₂ : ℝ, f (x, t, u₁) = f (x, t, u₂)) (x t u₁ u₂ : ℝ) :
    pX f (x, t, u₁) = pX f (x, t, u₂) := by
  simp only [pX]; congr 1; ext r; exact hind r t u₁ u₂

private theorem pT_indep_u {f : ℝ × ℝ × ℝ → ℝ}
    (hind : ∀ x t u₁ u₂ : ℝ, f (x, t, u₁) = f (x, t, u₂)) (x t u₁ u₂ : ℝ) :
    pT f (x, t, u₁) = pT f (x, t, u₂) := by
  simp only [pT]; congr 1; ext s; exact hind x s u₁ u₂

private theorem pTT_indep_u {f : ℝ × ℝ × ℝ → ℝ}
    (hind : ∀ x t u₁ u₂ : ℝ, f (x, t, u₁) = f (x, t, u₂)) (x t u₁ u₂ : ℝ) :
    pT (pT f) (x, t, u₁) = pT (pT f) (x, t, u₂) :=
  pT_indep_u (fun a b v₁ v₂ ↦ pT_indep_u hind a b v₁ v₂) x t u₁ u₂

private theorem necessity_step2 (X : PointVectorField)
    (hξ : ContDiff ℝ 3 X.ξ) (hη : ContDiff ℝ 3 X.η) (hφ : ContDiff ℝ 3 X.φ)
    (hsym : ∀ u : ℝ × ℝ → ℝ, IsKdVTypeSolution u → ∀ p : ℝ × ℝ, prolongKdVType X u p = 0) :
    (∀ q, pU X.η q = 0) ∧ (∀ q, pU X.ξ q = 0) ∧
    (∀ q, pX X.η q = 0) ∧ (∀ q, pT (pT X.η) q = 0) ∧
    (∀ q, pX X.ξ q = (1 / 3 : ℝ) * pT X.η q) ∧ (∀ q, pT (pT X.ξ) q = 0) ∧
    (∀ q, X.φ q = pT X.ξ q - (2 / 3 : ℝ) * (1 + q.2.2) * pT X.η q) := by
  have h1 := necessity_step1 X hξ hη hφ hsym
  have hUη : ∀ q, pU X.η q = 0 := fun q ↦ (h1 q).1
  have hUξ : ∀ q, pU X.ξ q = 0 := fun q ↦ (h1 q).2.1
  have hXXη : ∀ q, pX (pX X.η) q = 0 := fun q ↦ (h1 q).2.2.1
  have hXUφ : ∀ q, pX (pU X.φ) q = pX (pX X.ξ) q := fun q ↦ (h1 q).2.2.2.1
  have hconst_pde : ∀ q, pT X.φ q + (1 + q.2.2) * pX X.φ q + pX (pX (pX X.φ)) q = 0 :=
    fun q ↦ (h1 q).2.2.2.2
  obtain ⟨hs_pos, htanh, h4s, h8s⟩ := sechSq_one_bounds
  have hstep2_q : ∀ q : ℝ × ℝ × ℝ,
      pT X.η q - 3 * pX X.ξ q + 4 * (1 + q.2.2) * pX X.η q = 0 ∧
      (1 + q.2.2) * (pT X.η q - pX X.ξ q) - pT X.ξ q + X.φ q +
        3 * pX (pX (pU X.φ)) q - pX (pX (pX X.ξ)) q + (1 + q.2.2) ^ 2 * pX X.η q = 0 := by
    intro q
    let a := -3 * Real.tanh 1 * sechSq 1
    let b := (3 / 4 : ℝ) * (4 * sechSq 1 - 6 * sechSq 1 ^ 2)
    let c := (3 / 8 : ℝ) * (-8 + 24 * sechSq 1) * Real.tanh 1 * sechSq 1
    let d5_1 := (3 / 32 : ℝ) * deriv (deriv (deriv (deriv (deriv sechSq)))) 1
    have ha : a ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) htanh) hs_pos.ne'
    have hc : c ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h8s) htanh) hs_pos.ne'
    let C3 := ((1 + q.2.2) * (pT X.η q - pX X.ξ q) - pT X.ξ q + X.φ q +
      3 * pX (pX (pU X.φ)) q - pX (pX (pX X.ξ)) q + (1 + q.2.2) ^ 2 * pX X.η q) * a
    let C5 := (pT X.η q - 3 * pX X.ξ q + 4 * (1 + q.2.2) * pX X.η q) * c
    let C6 := pX (pU (pU X.φ)) q * a ^ 2
    let C7 := (3 * pU (pU X.φ) q + 9 * pX X.η q) * (a * b) + 3 * pX X.η q * d5_1
    let C9 := pU (pU (pU X.φ)) q * a ^ 3
    have hpoly : ∀ k : ℝ, k ≠ 0 →
        C3 * k ^ 3 + C5 * k ^ 5 + C6 * k ^ 6 + C7 * k ^ 7 + C9 * k ^ 9 = 0 := fun k hk ↦ by
      have hsol := kdvShiftedSoliton_isKdVTypeSolution (q.1 - 2 / k) q.2.1
        (q.2.2 - 3 * k ^ 2 * sechSq 1) k
      have hsol_xx : partialXX (kdvTypeResidual (kdvShiftedSoliton (q.1 - 2 / k) q.2.1
          (q.2.2 - 3 * k ^ 2 * sechSq 1) k)) (q.1, q.2.1) = 0 := by
        rw [funext hsol.2, partialXX_const]
      obtain ⟨hu0, hux, huxx, huxxx, huxxxxx⟩ :=
        kdvShiftedSoliton_jets_at_one q.1 q.2.1 q.2.2 k hk
      have hpr := prolongKdVType_of_indep_u hξ hη hφ hUξ hUη hXXη hXUφ
        ((kdvShiftedSoliton_contDiff _ _ _ _).of_le le_top) (hsol.2 (q.1, q.2.1)) hsol_xx
      have hk0 := hsym _ hsol (q.1, q.2.1); dsimp only at hpr hu0 hux huxx huxxx huxxxxx
      rw [hk0, hu0, hux, huxx, huxxx, huxxxxx, hconst_pde (q.1, q.2.1, q.2.2), zero_add,
        show (q.1, q.2.1, q.2.2) = q by ext <;> rfl] at hpr
      dsimp only [C3, C5, C6, C7, C9, a, b, c, d5_1]; linarith [hpr]
    have hk1 := hpoly 1 (by norm_num); have hk2 := hpoly 2 (by norm_num)
    have hk3 := hpoly 3 (by norm_num); have hk4 := hpoly 4 (by norm_num)
    have hk5 := hpoly 5 (by norm_num); norm_num at hk1 hk2 hk3 hk4 hk5
    have hC5 : C5 = 0 := by linarith
    have hC3 : C3 = 0 := by linarith
    exact ⟨(mul_eq_zero.mp hC5).resolve_right hc, (mul_eq_zero.mp hC3).resolve_right ha⟩
  have hη_indep := indep_u_of_pU_zero (hη.of_le (by norm_num)) hUη
  have hξ_indep := indep_u_of_pU_zero (hξ.of_le (by norm_num)) hUξ
  have hXη : ∀ q, pX X.η q = 0 := fun q ↦ by
    have hq0 := (hstep2_q (q.1, q.2.1, 0)).1; have hq1 := (hstep2_q (q.1, q.2.1, 1)).1
    rw [pX_indep_u hη_indep q.1 q.2.1 q.2.2 0]
    linarith [hq0, hq1, pX_indep_u hη_indep q.1 q.2.1 0 1,
      pT_indep_u hη_indep q.1 q.2.1 0 1, pX_indep_u hξ_indep q.1 q.2.1 0 1]
  have hXξ : ∀ q, pX X.ξ q = (1 / 3 : ℝ) * pT X.η q := fun q ↦ by
    have hq := (hstep2_q q).1; rw [hXη q] at hq; linarith
  have hXXξ : ∀ q, pX (pX X.ξ) q = 0 := fun q ↦ by
    rw [funext hXξ, pX, deriv_const_mul_field]; change (1 / 3 : ℝ) * pX (pT X.η) q = 0
    rw [← pT_pX_comm (hη.of_le (by norm_num)), funext hXη, pT]; simp [deriv_const]
  have hφ_eq : ∀ q, X.φ q = pT X.ξ q - (2 / 3 : ℝ) * (1 + q.2.2) * pT X.η q := fun q ↦ by
    have hq := (hstep2_q q).2
    have h1 : pX (pX (pU X.φ)) q = 0 := by
      rw [funext hXUφ, funext hXXξ, pX]; exact deriv_const _ _
    have h2 : pX (pX (pX X.ξ)) q = 0 := by rw [funext hXXξ, pX]; exact deriv_const _ _
    rw [hXη q, hXξ q, h1, h2] at hq; linarith
  have hφ_fn : X.φ = fun r ↦ pT X.ξ r - (2 / 3 : ℝ) * (1 + r.2.2) * pT X.η r := funext hφ_eq
  have hXφ_all : ∀ r, pX X.φ r = (1 / 3 : ℝ) * pT (pT X.η) r := fun r ↦ by
    rw [pX_linComb_φ (hξ.of_le (by norm_num)) (hη.of_le (by norm_num)) hφ_fn,
      ← pT_pX_comm (hξ.of_le (by norm_num)), ← pT_pX_comm (hη.of_le (by norm_num)),
      funext hXξ, funext hXη, pT, deriv_const_mul_field, pT, deriv_const']
    change (1 / 3 : ℝ) * pT (pT X.η) r - (2 / 3 : ℝ) * (1 + r.2.2) * 0 = _; ring
  have hXXXφ_all : ∀ r, pX (pX (pX X.φ)) r = 0 := fun r ↦ by
    have hXXφ_fn : ∀ s, pX (pX X.φ) s = 0 := fun s ↦ by
      rw [funext hXφ_all, pX, deriv_const_mul_field]; change (1 / 3 : ℝ) * pX (pT (pT X.η)) s = 0
      rw [← pT_pX_comm (pT_contDiff hη)]
      have hXTη_fn : pX (pT X.η) = fun _ ↦ 0 := funext fun z ↦ by
        rw [← pT_pX_comm (hη.of_le (by norm_num)), funext hXη, pT]; exact deriv_const _ _
      rw [hXTη_fn, pT]; simp [deriv_const]
    rw [funext hXXφ_fn, pX]; exact deriv_const _ _
  have hTTη : ∀ q, pT (pT X.η) q = 0 := fun q ↦ by
    have hp0 := hconst_pde (q.1, q.2.1, 0); have hp1 := hconst_pde (q.1, q.2.1, 1)
    rw [pT_linComb_φ (hξ.of_le (by norm_num)) (hη.of_le (by norm_num)) hφ_fn,
      hXφ_all, hXXXφ_all] at hp0 hp1
    rw [pTT_indep_u hη_indep q.1 q.2.1 q.2.2 0]
    linarith [hp0, hp1, pTT_indep_u hξ_indep q.1 q.2.1 0 1, pTT_indep_u hη_indep q.1 q.2.1 0 1]
  have hTTξ : ∀ q, pT (pT X.ξ) q = 0 := fun q ↦ by
    have hp0 := hconst_pde (q.1, q.2.1, 0)
    rw [pT_linComb_φ (hξ.of_le (by norm_num)) (hη.of_le (by norm_num)) hφ_fn,
      hXφ_all, hXXXφ_all, hTTη] at hp0
    rw [pTT_indep_u hξ_indep q.1 q.2.1 q.2.2 0]; linarith [hp0]
  exact ⟨hUη, hUξ, hXη, hTTη, hXξ, hTTξ, hφ_eq⟩

private theorem affine_of_sliceT {f : ℝ × ℝ × ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    {x u c : ℝ} (hdt : ∀ t, pT f (x, t, u) = c) (t : ℝ) : f (x, t, u) = c * t + f (x, 0, u) := by
  have hd : ∀ s, HasDerivAt (fun r : ℝ ↦ f (x, r, u) - c * r) (pT f (x, s, u) - c * 1) s :=
    fun s ↦ (hasDerivAt_sliceT hf x s u).sub ((hasDerivAt_id s).const_mul c)
  linarith [isConst_of_deriv_eq_zero' (fun s ↦ (hd s).differentiableAt)
    (fun s ↦ by rw [(hd s).deriv, hdt s]; ring) t 0]

private theorem affine_of_sliceX {f : ℝ × ℝ × ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    {t u c : ℝ} (hdx : ∀ x, pX f (x, t, u) = c) (x : ℝ) : f (x, t, u) = c * x + f (0, t, u) := by
  have hd : ∀ y, HasDerivAt (fun r : ℝ ↦ f (r, t, u) - c * r) (pX f (y, t, u) - c * 1) y :=
    fun y ↦ (hasDerivAt_sliceX hf y t u).sub ((hasDerivAt_id y).const_mul c)
  linarith [isConst_of_deriv_eq_zero' (fun y ↦ (hd y).differentiableAt)
    (fun y ↦ by rw [(hd y).deriv, hdx y]; ring) x 0]

private theorem pointVectorField_ext {X Y : PointVectorField}
    (hξ : ∀ q, X.ξ q = Y.ξ q) (hη : ∀ q, X.η q = Y.η q) (hφ : ∀ q, X.φ q = Y.φ q) : X = Y := by
  cases X; cases Y; congr 1 <;> funext q <;> [exact hξ q; exact hη q; exact hφ q]

/-- Complete classification of classical infinitesimal symmetries (Theorem, eq. 4.9) of the
KdV-type equation (1.2): every `C³` point vector field `X` whose third prolongation annihilates
every global `C³` solution of `u_t + u_x + u u_x + u_{xxx} = 0` belongs uniquely to
`kdvSymmetry c₁ c₂ c₃ c₄`. -/
theorem classicalKdVSymmetry_classification {X : PointVectorField}
    (hξ : ContDiff ℝ 3 X.ξ) (hη : ContDiff ℝ 3 X.η) (hφ : ContDiff ℝ 3 X.φ)
    (hsym : ∀ u : ℝ × ℝ → ℝ, IsKdVTypeSolution u → ∀ p : ℝ × ℝ, prolongKdVType X u p = 0) :
    ∃! c : ℝ × ℝ × ℝ × ℝ, X = kdvSymmetry c.1 c.2.1 c.2.2.1 c.2.2.2 := by
  obtain ⟨hUη, hUξ, hXη, hTTη, hXξ, hTTξ, hφ_eq⟩ := necessity_step2 X hξ hη hφ hsym
  let c₁ : ℝ := pT X.η (0, 0, 0); let c₂ : ℝ := X.η (0, 0, 0)
  let c₃ : ℝ := pT X.ξ (0, 0, 0) - (2 / 3 : ℝ) * c₁; let c₄ : ℝ := X.ξ (0, 0, 0)
  have hTη_const : ∀ t : ℝ, pT X.η (0, t, 0) = c₁ := fun t ↦ isConst_of_deriv_eq_zero'
    (fun s ↦ (hasDerivAt_sliceT (pT_contDiff (hη.of_le (by norm_num))) 0 s 0).differentiableAt)
    (fun s ↦ hTTη (0, s, 0)) t 0
  have hη_all : ∀ q : ℝ × ℝ × ℝ, X.η q = c₁ * q.2.1 + c₂ := fun q ↦ by
    have h2 := isConst_of_deriv_eq_zero'
      (fun x ↦ (hasDerivAt_sliceX (hη.of_le (by norm_num)) x q.2.1 0).differentiableAt)
      (fun x ↦ hXη (x, q.2.1, 0)) q.1 0
    rw [indep_u_of_pU_zero (hη.of_le (by norm_num)) hUη q.1 q.2.1 q.2.2 0, h2,
      affine_of_sliceT (hη.of_le (by norm_num)) hTη_const q.2.1]
  have hTη_all : ∀ q : ℝ × ℝ × ℝ, pT X.η q = c₁ := fun q ↦ by
    have hd : HasDerivAt (fun t : ℝ ↦ c₁ * t + c₂) (c₁ * 1 + 0) q.2.1 :=
      ((hasDerivAt_id q.2.1).const_mul c₁).add (hasDerivAt_const q.2.1 c₂)
    rw [funext hη_all, pT, hd.deriv]; ring
  have hTξ_const : ∀ t : ℝ, pT X.ξ (0, t, 0) = (2 / 3 : ℝ) * c₁ + c₃ := fun t ↦ by
    have hc := isConst_of_deriv_eq_zero'
      (fun s ↦ (hasDerivAt_sliceT (pT_contDiff (hξ.of_le (by norm_num))) 0 s 0).differentiableAt)
      (fun s ↦ hTTξ (0, s, 0)) t 0
    dsimp only [c₃]; linarith [hc]
  have hξ_all : ∀ q : ℝ × ℝ × ℝ,
      X.ξ q = (1 / 3 : ℝ) * c₁ * (q.1 + 2 * q.2.1) + c₃ * q.2.1 + c₄ := fun q ↦ by
    rw [indep_u_of_pU_zero (hξ.of_le (by norm_num)) hUξ q.1 q.2.1 q.2.2 0,
      affine_of_sliceX (hξ.of_le (by norm_num)) (t := q.2.1) (u := 0)
        (fun x ↦ by rw [hXξ, hTη_all]) q.1,
      affine_of_sliceT (hξ.of_le (by norm_num)) hTξ_const q.2.1]; dsimp only [c₄]; ring
  have hTξ_all : ∀ q : ℝ × ℝ × ℝ, pT X.ξ q = (2 / 3 : ℝ) * c₁ + c₃ := fun q ↦ by
    have hd : HasDerivAt (fun t : ℝ ↦ (1 / 3 : ℝ) * c₁ * (q.1 + 2 * t) + c₃ * t + c₄)
        ((1 / 3 : ℝ) * c₁ * (0 + 2 * 1) + c₃ * 1 + 0) q.2.1 :=
      ((((hasDerivAt_const q.2.1 q.1).add ((hasDerivAt_id q.2.1).const_mul 2)).const_mul
        ((1 / 3 : ℝ) * c₁)).add ((hasDerivAt_id q.2.1).const_mul c₃)).add
        (hasDerivAt_const q.2.1 c₄)
    rw [funext hξ_all, pT, hd.deriv]; ring
  have hφ_all : ∀ q : ℝ × ℝ × ℝ, X.φ q = -(2 / 3 : ℝ) * c₁ * q.2.2 + c₃ := fun q ↦ by
    rw [hφ_eq q, hTξ_all q, hTη_all q]; ring
  refine ⟨(c₁, c₂, c₃, c₄), pointVectorField_ext hξ_all hη_all hφ_all, fun d hd ↦ ?_⟩
  have hinj := kdvSymmetry_injective (hd.symm.trans (pointVectorField_ext hξ_all hη_all hφ_all))
  rcases d with ⟨d₁, d₂, d₃, d₄⟩
  simp only [Prod.mk.injEq]; exact ⟨hinj.1, hinj.2.1, hinj.2.2.1, hinj.2.2.2⟩

end Papers.arxiv_1007_1212
end
end
