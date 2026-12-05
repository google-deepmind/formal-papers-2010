module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ming Lei, Pierre Del Moral, Christophe
   Baehr, "Error Analysis of Approximated PCRLBs for Nonlinear Dynamics", arXiv:1005.5348 (v1),
   https://arxiv.org/abs/1005.5348v1. Original paper copyright (c) 2010 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.Ring

/-!
# Matrix Inversion Identities and Positivity for Recursive PCRLB Analysis

This module establishes the algebraic matrix inversion identities and positive-definiteness
results used in the error analysis of approximated Posterior Cramér-Rao Lower Bounds (PCRLBs):

1. **Woodbury / Eves matrix inversion lemma**: For invertible matrices $A, B, A + B$ over a
   commutative ring, $(A + B)^{-1} = A^{-1} - (A B^{-1} A + A)^{-1}$, together with its factored
   form $(A B^{-1} A + A)^{-1} = (B^{-1} A + I)^{-1} A^{-1}$ and the perturbation identity
   $(A + B)^{-1} = A^{-1} - (A + B)^{-1} B A^{-1}$.
2. **Positive definiteness and trace-Gram matrices**: Sums of positive semidefinite and positive
   definite real matrices remain positive definite (hence invertible), and the trace-Gram matrix
   $G_{i,j} = \mathrm{tr}(S_i P S_j P)$ formed from symmetric matrices $S_i$ and a positive
   semidefinite matrix $P$ is symmetric and positive semidefinite.
3. **PCRLB matrix inequality**: Loewner-order formulation $C \succeq J^{-1}$ for estimator
   error covariance matrices $C$ and Fisher information matrices $J$.

## Main declarations

- `Papers.arxiv_1005_5348.woodbury_add_inv`: Woodbury / Eves matrix inversion identity.
- `Papers.arxiv_1005_5348.woodbury_middle_inv`: Factored form of $(A B^{-1} A + A)^{-1}$.
- `Papers.arxiv_1005_5348.woodbury_add_inv_factored`: Factored inverse sum decomposition.
- `Papers.arxiv_1005_5348.woodbury_add_inv_uninverted`: Perturbation inverse identity without
  inverting $B$.
- `Papers.arxiv_1005_5348.posDef_add_posSemidef`: Sum of a positive definite matrix and a
  positive semidefinite matrix is positive definite.
- `Papers.arxiv_1005_5348.posSemidef_trace_gram`: Positive semidefiniteness of the fourth-order
  trace-Gram matrix $(\mathrm{tr}(S_i P S_j P))_{i,j}$.
- `Papers.arxiv_1005_5348.IsPCRLBValid`: Loewner-order PCRLB inequality $C - J^{-1} \succeq 0$.

## Source correspondence

- `errorofpcrlb-minglei.tex`:
  - Eq. (3): `IsPCRLBValid`, `isPCRLBValid_iff`.
  - Eq. (19): `woodbury_add_inv`, `isUnit_woodbury_middle`.
  - Eqs. (25)–(26): `woodbury_middle_inv`, `woodbury_add_inv_factored`.
-/

public section

namespace Papers.arxiv_1005_5348

open scoped Matrix

section MatrixUnits

variable {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [CommRing R]

/-- The product of two matrices with unit determinants has unit determinant. -/
theorem isUnit_det_mul {A B : Matrix n n R} (hA : IsUnit A.det) (hB : IsUnit B.det) :
    IsUnit (A * B).det := by
  rw [Matrix.det_mul]
  exact hA.mul hB

/-- The inverse of a matrix with unit determinant has unit determinant. -/
theorem isUnit_det_inv {A : Matrix n n R} (hA : IsUnit A.det) : IsUnit A⁻¹.det := by
  rw [Matrix.det_nonsing_inv]
  exact hA.ringInverse

/-- The transpose of a matrix with unit determinant has unit determinant. -/
theorem isUnit_det_transpose {A : Matrix n n R} (hA : IsUnit A.det) : IsUnit Aᵀ.det := by
  rw [Matrix.det_transpose]
  exact hA

/-- Uninverted perturbation inverse identity: `(A + B)⁻¹ = A⁻¹ - (A + B)⁻¹ * B * A⁻¹` whenever
`A` and `A + B` have unit determinants. -/
theorem woodbury_add_inv_uninverted {A B : Matrix n n R} (hA : IsUnit A.det)
    (hAB : IsUnit (A + B).det) :
    (A + B)⁻¹ = A⁻¹ - (A + B)⁻¹ * B * A⁻¹ := by
  have h1 : (A + B)⁻¹ * (A + B) = 1 := Matrix.nonsing_inv_mul (A + B) hAB
  calc
    (A + B)⁻¹ = (A + B)⁻¹ * 1 := by rw [Matrix.mul_one]
    _ = (A + B)⁻¹ * (A * A⁻¹) := by rw [Matrix.mul_nonsing_inv A hA]
    _ = (A + B)⁻¹ * ((A + B - B) * A⁻¹) := by rw [add_sub_cancel_right]
    _ = (A + B)⁻¹ * ((A + B) * A⁻¹ - B * A⁻¹) := by rw [sub_mul]
    _ = (A + B)⁻¹ * (A + B) * A⁻¹ - (A + B)⁻¹ * (B * A⁻¹) := by
      rw [Matrix.mul_sub, Matrix.mul_assoc]
    _ = 1 * A⁻¹ - (A + B)⁻¹ * B * A⁻¹ := by rw [h1, Matrix.mul_assoc]
    _ = A⁻¹ - (A + B)⁻¹ * B * A⁻¹ := by rw [Matrix.one_mul]

/-- The Woodbury factor `B⁻¹ * A + 1` has unit determinant whenever `A`, `B`, and `A + B` have
unit determinants, since `B * (B⁻¹ * A + 1) = A + B`. -/
theorem isUnit_woodbury_factor {A B : Matrix n n R} (hB : IsUnit B.det)
    (hAB : IsUnit (A + B).det) :
    IsUnit (B⁻¹ * A + 1).det := by
  have hfac : B * (B⁻¹ * A + 1) = A + B := by
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_nonsing_inv_cancel_left B A hB, add_comm]
  have hdet : B.det * (B⁻¹ * A + 1).det = (A + B).det := by
    rw [← Matrix.det_mul, hfac]
  rw [← hdet] at hAB
  exact isUnit_of_mul_isUnit_right hAB

/-- The Woodbury middle matrix `A * B⁻¹ * A + A` has unit determinant whenever `A`, `B`, and
`A + B` have unit determinants, since `A * B⁻¹ * A + A = A * (B⁻¹ * A + 1)`. -/
theorem isUnit_woodbury_middle {A B : Matrix n n R} (hA : IsUnit A.det) (hB : IsUnit B.det)
    (hAB : IsUnit (A + B).det) :
    IsUnit (A * B⁻¹ * A + A).det := by
  have hfac : A * B⁻¹ * A + A = A * (B⁻¹ * A + 1) := by
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_assoc]
  rw [hfac, Matrix.det_mul]
  exact hA.mul (isUnit_woodbury_factor hB hAB)

/-- Factored inverse of the Woodbury middle term:
`(A * B⁻¹ * A + A)⁻¹ = (B⁻¹ * A + 1)⁻¹ * A⁻¹`. -/
theorem woodbury_middle_inv {A B : Matrix n n R} (hA : IsUnit A.det) (hB : IsUnit B.det)
    (hAB : IsUnit (A + B).det) :
    (A * B⁻¹ * A + A)⁻¹ = (B⁻¹ * A + 1)⁻¹ * A⁻¹ := by
  have hM : IsUnit (A * B⁻¹ * A + A).det := isUnit_woodbury_middle hA hB hAB
  have hF : IsUnit (B⁻¹ * A + 1).det := isUnit_woodbury_factor hB hAB
  have hfac : A * B⁻¹ * A + A = A * (B⁻¹ * A + 1) := by
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_assoc]
  have hprod : (A * B⁻¹ * A + A) * ((B⁻¹ * A + 1)⁻¹ * A⁻¹) = 1 := by
    calc
      (A * B⁻¹ * A + A) * ((B⁻¹ * A + 1)⁻¹ * A⁻¹)
          = (A * (B⁻¹ * A + 1)) * ((B⁻¹ * A + 1)⁻¹ * A⁻¹) := by rw [hfac]
      _ = A * ((B⁻¹ * A + 1) * (B⁻¹ * A + 1)⁻¹) * A⁻¹ := by
          simp only [Matrix.mul_assoc]
      _ = A * 1 * A⁻¹ := by rw [Matrix.mul_nonsing_inv _ hF]
      _ = A * A⁻¹ := by rw [Matrix.mul_one]
      _ = 1 := Matrix.mul_nonsing_inv A hA
  calc
    (A * B⁻¹ * A + A)⁻¹
        = (A * B⁻¹ * A + A)⁻¹ * ((A * B⁻¹ * A + A) * ((B⁻¹ * A + 1)⁻¹ * A⁻¹)) := by
          rw [hprod, Matrix.mul_one]
    _ = ((A * B⁻¹ * A + A)⁻¹ * (A * B⁻¹ * A + A)) * ((B⁻¹ * A + 1)⁻¹ * A⁻¹) := by
          simp only [Matrix.mul_assoc]
    _ = 1 * ((B⁻¹ * A + 1)⁻¹ * A⁻¹) := by rw [Matrix.nonsing_inv_mul _ hM]
    _ = (B⁻¹ * A + 1)⁻¹ * A⁻¹ := Matrix.one_mul _

/-- Factored Woodbury / Eves matrix inversion identity (Eq. 25–26 form):
`(A + B)⁻¹ = A⁻¹ - (B⁻¹ * A + 1)⁻¹ * A⁻¹`. -/
theorem woodbury_add_inv_factored {A B : Matrix n n R} (hA : IsUnit A.det) (hB : IsUnit B.det)
    (hAB : IsUnit (A + B).det) :
    (A + B)⁻¹ = A⁻¹ - (B⁻¹ * A + 1)⁻¹ * A⁻¹ := by
  have hF : IsUnit (B⁻¹ * A + 1).det := isUnit_woodbury_factor hB hAB
  have hfac : B * (B⁻¹ * A + 1) = A + B := by
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_nonsing_inv_cancel_left B A hB, add_comm]
  have hstep : (A + B)⁻¹ * B = (B⁻¹ * A + 1)⁻¹ := by
    calc
      (A + B)⁻¹ * B
          = (A + B)⁻¹ * B * 1 := by rw [Matrix.mul_one]
      _ = (A + B)⁻¹ * B * ((B⁻¹ * A + 1) * (B⁻¹ * A + 1)⁻¹) := by
          rw [Matrix.mul_nonsing_inv _ hF]
      _ = (A + B)⁻¹ * (B * (B⁻¹ * A + 1)) * (B⁻¹ * A + 1)⁻¹ := by
          simp only [Matrix.mul_assoc]
      _ = (A + B)⁻¹ * (A + B) * (B⁻¹ * A + 1)⁻¹ := by rw [hfac]
      _ = 1 * (B⁻¹ * A + 1)⁻¹ := by rw [Matrix.nonsing_inv_mul _ hAB]
      _ = (B⁻¹ * A + 1)⁻¹ := Matrix.one_mul _
  rw [woodbury_add_inv_uninverted hA hAB, hstep]

/-- Woodbury / Eves matrix inversion lemma (Eq. 19):
`(A + B)⁻¹ = A⁻¹ - (A * B⁻¹ * A + A)⁻¹` whenever `A`, `B`, and `A + B` are invertible. -/
theorem woodbury_add_inv {A B : Matrix n n R} (hA : IsUnit A.det) (hB : IsUnit B.det)
    (hAB : IsUnit (A + B).det) :
    (A + B)⁻¹ = A⁻¹ - (A * B⁻¹ * A + A)⁻¹ := by
  rw [woodbury_add_inv_factored hA hB hAB, woodbury_middle_inv hA hB hAB]

end MatrixUnits

section Positivity

/-- The sum of a positive definite real matrix and a positive semidefinite real matrix is
positive definite. -/
theorem posDef_add_posSemidef {n : Type*} {A B : Matrix n n ℝ} (hA : A.PosDef)
    (hB : B.PosSemidef) :
    (A + B).PosDef :=
  hA.add_posSemidef hB

/-- The sum of a positive semidefinite real matrix and a positive definite real matrix is
positive definite. -/
theorem posSemidef_add_posDef {n : Type*} {A B : Matrix n n ℝ} (hA : A.PosSemidef)
    (hB : B.PosDef) :
    (A + B).PosDef := by
  rw [add_comm]
  exact hB.add_posSemidef hA

/-- Any positive definite real matrix has unit determinant. -/
theorem isUnit_det_of_posDef {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}
    (hA : A.PosDef) : IsUnit A.det :=
  (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit

/-- Congruence `F * P * Fᵀ` preserves positive semidefiniteness for rectangular matrices `F`. -/
theorem posSemidef_mul_mul_transpose {n ι : Type*} [Fintype n] [Finite ι]
    {P : Matrix n n ℝ} (hP : P.PosSemidef) (F : Matrix ι n ℝ) :
    (F * P * Fᵀ).PosSemidef := by
  have h1 : (F * P * Fᴴ).PosSemidef := hP.mul_mul_conjTranspose_same F
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using h1

/-- The trace of the product of two positive semidefinite real matrices is nonnegative. -/
private lemma trace_mul_nonneg_of_posSemidef {n : Type*} [Fintype n]
    {A P : Matrix n n ℝ} (hA : A.PosSemidef) (hP : P.PosSemidef) :
    0 ≤ Matrix.trace (A * P) := by
  classical
  let U : Matrix n n ℝ := hP.1.eigenvectorUnitary.1
  have hspec : P = U * Matrix.diagonal (RCLike.ofReal ∘ hP.1.eigenvalues) * star U := by
    simpa [U, Unitary.conjStarAlgAut_apply] using hP.1.spectral_theorem
  have hUAU : (star U * A * U).PosSemidef := by
    simpa [Matrix.star_eq_conjTranspose] using hA.conjTranspose_mul_mul_same U
  rw [hspec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_cycle,
    ← Matrix.mul_assoc]
  have hdiag : Matrix.trace (star U * A * U * Matrix.diagonal (RCLike.ofReal ∘ hP.1.eigenvalues)) =
      ∑ i : n, (star U * A * U) i i * hP.1.eigenvalues i := by
    simp [Matrix.trace, Matrix.mul_apply, Matrix.diagonal]
  rw [hdiag]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  exact mul_nonneg hUAU.diag_nonneg (hP.eigenvalues_nonneg i)

/-- The fourth-order trace-Gram matrix `G i j = trace (S i * P * S j * P)` is symmetric and
positive semidefinite whenever `P` is positive semidefinite and each `S i` is symmetric. -/
theorem posSemidef_trace_gram {n ι : Type*} [Fintype n]
    {P : Matrix n n ℝ} (hP : P.PosSemidef) (S : ι → Matrix n n ℝ)
    (hS : ∀ i, (S i).IsSymm) :
    (Matrix.of fun i j ↦ Matrix.trace (S i * P * S j * P)).PosSemidef := by
  classical
  refine ⟨?_, ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
    calc
      Matrix.trace (S j * P * S i * P)
          = Matrix.trace ((S j * P) * (S i * P)) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace ((S i * P) * (S j * P)) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace (S i * P * S j * P) := by simp only [Matrix.mul_assoc]
  · intro x
    let M : Matrix n n ℝ := x.sum fun i xi ↦ xi • S i
    have hMsymm : M.IsSymm := by
      ext a b
      simp [M, Finsupp.sum, Matrix.sum_apply, (hS _).apply a b]
    have hquad : (x.sum fun i xi ↦ x.sum fun j xj ↦
        star xi * (Matrix.of fun i j ↦ Matrix.trace (S i * P * S j * P)) i j * xj) =
        Matrix.trace ((M * P * M) * P) := by
      simp only [Matrix.of_apply, star_trivial, M, Finsupp.sum, Finset.sum_mul, Finset.mul_sum,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have htr : Matrix.trace (S i * P * S j * P) = Matrix.trace (S j * P * S i * P) := by
        calc
          Matrix.trace (S i * P * S j * P)
              = Matrix.trace ((S i * P) * (S j * P)) := by simp only [Matrix.mul_assoc]
          _ = Matrix.trace ((S j * P) * (S i * P)) := Matrix.trace_mul_comm _ _
          _ = Matrix.trace (S j * P * S i * P) := by simp only [Matrix.mul_assoc]
      rw [htr]
      ring
    rw [hquad]
    have hMPM : (M * P * M).PosSemidef := by
      have h1 := posSemidef_mul_mul_transpose hP M
      rwa [hMsymm.eq] at h1
    exact trace_mul_nonneg_of_posSemidef hMPM hP

/-- The Posterior Cramér-Rao Lower Bound (PCRLB) Loewner inequality (Eq. 3):
an error covariance matrix `C` satisfies the PCRLB relative to Fisher information matrix `J`
when `C - J⁻¹` is positive semidefinite. -/
@[expose] def IsPCRLBValid {n : Type*} [Fintype n] [DecidableEq n] (C J : Matrix n n ℝ) : Prop :=
  (C - J⁻¹).PosSemidef

/-- Unfolding lemma for `IsPCRLBValid`. -/
theorem isPCRLBValid_def {n : Type*} [Fintype n] [DecidableEq n] (C J : Matrix n n ℝ) :
    IsPCRLBValid C J = (C - J⁻¹).PosSemidef :=
  rfl

/-- Characterization of `IsPCRLBValid`. -/
@[simp]
theorem isPCRLBValid_iff {n : Type*} [Fintype n] [DecidableEq n] (C J : Matrix n n ℝ) :
    IsPCRLBValid C J ↔ (C - J⁻¹).PosSemidef :=
  Iff.rfl

/-- Equality case of the PCRLB: `J⁻¹` satisfies the PCRLB with respect to `J`. -/
theorem isPCRLBValid_self_inv {n : Type*} [Fintype n] [DecidableEq n] (J : Matrix n n ℝ) :
    IsPCRLBValid J⁻¹ J := by
  rw [isPCRLBValid_iff, sub_self]
  exact Matrix.PosSemidef.zero

/-- Monotonicity of the PCRLB under Loewner ordering: if `C₁ ⪰ J₁⁻¹` and `J₁⁻¹ ⪰ J₂⁻¹`, then
`C₁ ⪰ J₂⁻¹`. -/
theorem isPCRLBValid_of_loewner {n : Type*} [Fintype n] [DecidableEq n]
    {C J₁ J₂ : Matrix n n ℝ} (hC : IsPCRLBValid C J₁)
    (hJ : (J₁⁻¹ - J₂⁻¹).PosSemidef) :
    IsPCRLBValid C J₂ := by
  rw [isPCRLBValid_iff] at hC ⊢
  have heq : C - J₂⁻¹ = (C - J₁⁻¹) + (J₁⁻¹ - J₂⁻¹) := by abel
  rw [heq]
  exact hC.add hJ

end Positivity

end Papers.arxiv_1005_5348
