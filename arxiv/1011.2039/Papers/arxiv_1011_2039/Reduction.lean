module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jia Xu, Yong Yao, "An algorithm for
   determining copositive matrices", arXiv:1011.2039, https://arxiv.org/abs/1011.2039. Original
   paper copyright (c) 2010 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1011_2039.Defs

import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Block Matrix Reduction, Lemma 1.1, and Sign-Slice Decomposition

Formalization of Section 1 of Jia Xu and Yong Yao's paper (`yaoyong.tex:160-338`):

1. **Block quadratic identity**: decomposition of `xᵀ A x` for a symmetric matrix
   `A ∈ ℝ^{(n+1)×(n+1)}` into `α₁₁ x₀² + 2 (αᵀ y) x₀ + yᵀ A₂ y` and the Schur discriminant
   identity `α₁₁ (xᵀ A x) = (α₁₁ x₀ + αᵀ y)² + yᵀ B y` with `B = α₁₁ A₂ - α αᵀ`.
2. **Fact 1 (`yaoyong.tex:226-228`)**: when `α ≥ 0`, `A` is (strictly) copositive if and only if
   `α₁₁ ≥ 0` (`> 0`) and `A₂` is (strictly) copositive.
3. **Lemma 1.1 (`\label{lem1}`, `yaoyong.tex:230-249`)**: reduction of (strict) copositivity of
   `A` to `α₁₁`, `A₂`, and the cone-projected matrices `Wᵀ B W` over a polytope cover or
   simplicial subdivision of `T⁻ = {y ∈ Δₙ | αᵀ y ≤ 0}`.
4. **Diagonal sign-normalization (Equation (1), `\label{eqa0}`, `yaoyong.tex:268-302`)**: invariance
   of (strict) copositivity under `A ↦ Â = diag(1, D) A diag(1, D)`.
5. **Sign-slice decomposition (Equation (2), `\label{eqa1}`, `yaoyong.tex:308-337`)**:
   representation of `T̂⁻ = negHalfspacePolytope β` for `β ∈ {-1, 0, 1}ᵐ` as
   `conv({e_{c₁},…,e_{cᵣ}} ∪ S⁻)` and lifting of simplicial subdivisions of `S⁻` to `T̂⁻`.

## Main declarations

- `Papers.arxiv_1011_2039.dotProduct_block_mulVec`,
  `Papers.arxiv_1011_2039.topLeft_mul_quadratic_eq_sq_add_schur`.
- `Papers.arxiv_1011_2039.isCopositive_iff_of_nonneg_offDiag`,
  `Papers.arxiv_1011_2039.isStrictlyCopositive_iff_of_nonneg_offDiag`.
- `Papers.arxiv_1011_2039.simplexVertexMat`, `Papers.arxiv_1011_2039.lemma_1_1_copositive`,
  `Papers.arxiv_1011_2039.lemma_1_1_strictlyCopositive`,
  `Papers.arxiv_1011_2039.lemma_1_1_subdivision_copositive`,
  `Papers.arxiv_1011_2039.lemma_1_1_subdivision_strictlyCopositive`.
- `Papers.arxiv_1011_2039.isCopositive_normalizedBlockMat_iff`,
  `Papers.arxiv_1011_2039.isStrictlyCopositive_normalizedBlockMat_iff`.
- `Papers.arxiv_1011_2039.validSliceLists_of_sign_partition`,
  `Papers.arxiv_1011_2039.negHalfspacePolytope_eq_convexHull_zeroCoords`,
  `Papers.arxiv_1011_2039.extendSimplexWithZeroCoords`,
  `Papers.arxiv_1011_2039.negHalfspacePolytope_eq_iUnion_extendSimplexList`,
  `Papers.arxiv_1011_2039.isSimplicialSubdivision_extendSimplexList`.

## Source correspondence

Corresponds to `yaoyong.tex`:
- `yaoyong.tex:214-224`: `dotProduct_block_mulVec`, `topLeft_mul_quadratic_eq_sq_add_schur`.
- `yaoyong.tex:226-228` (Fact 1): `isCopositive_iff_of_nonneg_offDiag`,
  `isStrictlyCopositive_iff_of_nonneg_offDiag`.
- `yaoyong.tex:230-249` (`\label{lem1}`): `simplexVertexMat`, `lemma_1_1_copositive`,
  `lemma_1_1_strictlyCopositive`, `lemma_1_1_subdivision_copositive`,
  `lemma_1_1_subdivision_strictlyCopositive`.
- `yaoyong.tex:268-302` (`\label{eqa0}`): `isCopositive_normalizedBlockMat_iff`,
  `isStrictlyCopositive_normalizedBlockMat_iff`.
- `yaoyong.tex:308-337` (`\label{eqa1}`): `validSliceLists_of_sign_partition`,
  `negHalfspacePolytope_eq_convexHull_zeroCoords`, `extendSimplexWithZeroCoords`,
  `negHalfspacePolytope_eq_iUnion_extendSimplexList`, `isSimplicialSubdivision_extendSimplexList`.
-/

@[expose] public section

noncomputable section

open scoped Matrix

namespace Papers.arxiv_1011_2039

/-! ### Block quadratic identity and Schur discriminant identity -/

section BlockQuadratic

/-- Block quadratic expansion of `x ⬝ᵥ (A *ᵥ x)` for a real symmetric `(n + 1) × (n + 1)`
matrix `A` partitioned into `topLeft A`, `offDiagCol A`, and `trailingSubmatrix A`. -/
theorem dotProduct_block_mulVec {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hA : A.IsHermitian) (x : Fin (n + 1) → ℝ) :
    x ⬝ᵥ (A *ᵥ x) =
      topLeft A * (x 0) ^ 2 +
        2 * (offDiagCol A ⬝ᵥ (fun i : Fin n ↦ x i.succ)) * x 0 +
        (fun i : Fin n ↦ x i.succ) ⬝ᵥ (trailingSubmatrix A *ᵥ (fun i : Fin n ↦ x i.succ)) := by
  have hsym : ∀ j : Fin n, A 0 j.succ = A j.succ 0 := by
    intro j
    simpa [Matrix.conjTranspose_apply] using (congr_fun (congr_fun hA 0) j.succ).symm
  simp only [dotProduct, Matrix.mulVec, topLeft_def, offDiagCol_apply, trailingSubmatrix_apply]
  rw [Fin.sum_univ_succ]
  simp only [Fin.sum_univ_succ, hsym]
  have hcross :
      x 0 * ∑ j : Fin n, A j.succ 0 * x j.succ +
        ∑ i : Fin n, x i.succ * (A i.succ 0 * x 0) =
      2 * (∑ i : Fin n, A i.succ 0 * x i.succ) * x 0 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  calc
    x 0 * (A 0 0 * x 0 + ∑ j : Fin n, A j.succ 0 * x j.succ) +
        ∑ i : Fin n, x i.succ * (A i.succ 0 * x 0 + ∑ j : Fin n, A i.succ j.succ * x j.succ)
      = A 0 0 * x 0 ^ 2 +
          (x 0 * ∑ j : Fin n, A j.succ 0 * x j.succ +
            ∑ i : Fin n, x i.succ * (A i.succ 0 * x 0)) +
          ∑ i : Fin n, x i.succ * ∑ j : Fin n, A i.succ j.succ * x j.succ := by
        simp only [mul_add, Finset.sum_add_distrib]
        ring
    _ = A 0 0 * x 0 ^ 2 + 2 * (∑ i : Fin n, A i.succ 0 * x i.succ) * x 0 +
          ∑ i : Fin n, x i.succ * ∑ j : Fin n, A i.succ j.succ * x j.succ := by
        rw [hcross]

/-- Specialization of `dotProduct_block_mulVec` to `Fin.cases x₀ y`. -/
theorem dotProduct_block_mulVec_cons {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hA : A.IsHermitian) (x₀ : ℝ) (y : Fin n → ℝ) :
    (Fin.cases x₀ y : Fin (n + 1) → ℝ) ⬝ᵥ (A *ᵥ Fin.cases x₀ y) =
      topLeft A * x₀ ^ 2 + 2 * (offDiagCol A ⬝ᵥ y) * x₀ + y ⬝ᵥ (trailingSubmatrix A *ᵥ y) := by
  simpa using dotProduct_block_mulVec hA (Fin.cases x₀ y)

private lemma dotProduct_vecMulVec_self {n : ℕ} (α y : Fin n → ℝ) :
    y ⬝ᵥ (Matrix.vecMulVec α α *ᵥ y) = (α ⬝ᵥ y) ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, sq]
  calc
    ∑ i : Fin n, y i * ∑ j : Fin n, α i * α j * y j
      = ∑ i : Fin n, (α i * y i) * ∑ j : Fin n, α j * y j := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
    _ = (∑ i : Fin n, α i * y i) * ∑ j : Fin n, α j * y j := by
        rw [← Finset.sum_mul]

/-- Completing-the-square identity relating `topLeft A * (x ⬝ᵥ (A *ᵥ x))` to
`schurComplementMat A = α₁₁ A₂ - α αᵀ`. -/
theorem topLeft_mul_quadratic_eq_sq_add_schur {n : ℕ}
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hA : A.IsHermitian) (x : Fin (n + 1) → ℝ) :
    topLeft A * (x ⬝ᵥ (A *ᵥ x)) =
      (topLeft A * x 0 + offDiagCol A ⬝ᵥ (fun i : Fin n ↦ x i.succ)) ^ 2 +
        (fun i : Fin n ↦ x i.succ) ⬝ᵥ
          (schurComplementMat A *ᵥ (fun i : Fin n ↦ x i.succ)) := by
  let y : Fin n → ℝ := fun i ↦ x i.succ
  have hschur : y ⬝ᵥ (schurComplementMat A *ᵥ y) =
      topLeft A * (y ⬝ᵥ (trailingSubmatrix A *ᵥ y)) - (offDiagCol A ⬝ᵥ y) ^ 2 := by
    rw [schurComplementMat_def, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, dotProduct_vecMulVec_self]
  rw [dotProduct_block_mulVec hA x]
  change topLeft A * (topLeft A * x 0 ^ 2 + 2 * (offDiagCol A ⬝ᵥ y) * x 0 +
      y ⬝ᵥ (trailingSubmatrix A *ᵥ y)) =
    (topLeft A * x 0 + offDiagCol A ⬝ᵥ y) ^ 2 + y ⬝ᵥ (schurComplementMat A *ᵥ y)
  rw [hschur]
  ring

/-- Specialization of `topLeft_mul_quadratic_eq_sq_add_schur` to `Fin.cases x₀ y`. -/
theorem topLeft_mul_quadratic_cons_eq_sq_add_schur {n : ℕ}
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hA : A.IsHermitian) (x₀ : ℝ) (y : Fin n → ℝ) :
    topLeft A * ((Fin.cases x₀ y : Fin (n + 1) → ℝ) ⬝ᵥ (A *ᵥ Fin.cases x₀ y)) =
      (topLeft A * x₀ + offDiagCol A ⬝ᵥ y) ^ 2 + y ⬝ᵥ (schurComplementMat A *ᵥ y) := by
  simpa using topLeft_mul_quadratic_eq_sq_add_schur hA (Fin.cases x₀ y)

end BlockQuadratic

/-! ### Fact 1: Nonnegative off-diagonal reduction -/

section NonnegOffDiag

/-- Fact 1 (copositive case, `yaoyong.tex:226-228`): when `offDiagCol A ≥ 0`, `A` is copositive if
and only if `topLeft A ≥ 0` and `trailingSubmatrix A` is copositive. -/
theorem isCopositive_iff_of_nonneg_offDiag {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hA : A.IsHermitian) (hα : ∀ i, 0 ≤ offDiagCol A i) :
    IsCopositive A ↔ 0 ≤ topLeft A ∧ IsCopositive (trailingSubmatrix A) := by
  constructor
  · intro hcop
    refine ⟨?_, ?_⟩
    · have h0 := hcop (stdVertex 0) (stdVertex_nonneg 0)
      have hsub : (fun i : Fin n ↦ stdVertex (0 : Fin (n + 1)) i.succ) = 0 := by
        ext i
        simp
      rw [dotProduct_block_mulVec hA, hsub] at h0
      simpa using h0
    · intro y hy
      have hx : ∀ i : Fin (n + 1), 0 ≤ (Fin.cases 0 y : Fin (n + 1) → ℝ) i :=
        Fin.cases le_rfl hy
      have hq := hcop (Fin.cases 0 y) hx
      rw [dotProduct_block_mulVec_cons hA] at hq
      simpa using hq
  · rintro ⟨htl, h2⟩ x hx
    let y : Fin n → ℝ := fun i ↦ x i.succ
    have hy : ∀ i, 0 ≤ y i := fun i ↦ hx i.succ
    have hαy : 0 ≤ offDiagCol A ⬝ᵥ y :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hα i) (hy i)
    rw [dotProduct_block_mulVec hA]
    have ht1 : 0 ≤ topLeft A * x 0 ^ 2 := mul_nonneg htl (sq_nonneg _)
    have ht2 : 0 ≤ 2 * (offDiagCol A ⬝ᵥ y) * x 0 :=
      mul_nonneg (mul_nonneg (by norm_num) hαy) (hx 0)
    have ht3 : 0 ≤ y ⬝ᵥ (trailingSubmatrix A *ᵥ y) := h2 y hy
    linarith

/-- Fact 1 (strictly copositive case, `yaoyong.tex:226-228`): when `offDiagCol A ≥ 0`, `A` is
strictly copositive if and only if `topLeft A > 0` and `trailingSubmatrix A` is strictly
copositive. -/
theorem isStrictlyCopositive_iff_of_nonneg_offDiag {n : ℕ}
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hA : A.IsHermitian)
    (hα : ∀ i, 0 ≤ offDiagCol A i) :
    IsStrictlyCopositive A ↔ 0 < topLeft A ∧ IsStrictlyCopositive (trailingSubmatrix A) := by
  constructor
  · intro hscop
    refine ⟨?_, ?_⟩
    · have hne : (stdVertex (0 : Fin (n + 1))) ≠ 0 := by
        intro h0
        have := congr_fun h0 0
        simp at this
      have h0 := hscop (stdVertex 0) (stdVertex_nonneg 0) hne
      have hsub : (fun i : Fin n ↦ stdVertex (0 : Fin (n + 1)) i.succ) = 0 := by
        ext i
        simp
      rw [dotProduct_block_mulVec hA, hsub] at h0
      simpa using h0
    · intro y hy hy0
      have hx : ∀ i : Fin (n + 1), 0 ≤ (Fin.cases 0 y : Fin (n + 1) → ℝ) i :=
        Fin.cases le_rfl hy
      have hx0 : (Fin.cases 0 y : Fin (n + 1) → ℝ) ≠ 0 := by
        intro h0
        apply hy0
        ext i
        simpa using congr_fun h0 i.succ
      have hq := hscop (Fin.cases 0 y) hx hx0
      rw [dotProduct_block_mulVec_cons hA] at hq
      simpa using hq
  · rintro ⟨htl, h2⟩ x hx hx0
    let y : Fin n → ℝ := fun i ↦ x i.succ
    have hy : ∀ i, 0 ≤ y i := fun i ↦ hx i.succ
    have hαy : 0 ≤ offDiagCol A ⬝ᵥ y :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hα i) (hy i)
    rw [dotProduct_block_mulVec hA]
    have ht2 : 0 ≤ 2 * (offDiagCol A ⬝ᵥ y) * x 0 :=
      mul_nonneg (mul_nonneg (by norm_num) hαy) (hx 0)
    by_cases hx0_zero : x 0 = 0
    · have hy0 : y ≠ 0 := by
        intro hy_zero
        apply hx0
        ext i
        refine Fin.cases hx0_zero (fun j ↦ congr_fun hy_zero j) i
      have ht3 : 0 < y ⬝ᵥ (trailingSubmatrix A *ᵥ y) := h2 y hy hy0
      simp only [hx0_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        zero_add]
      linarith
    · have hx0_pos : 0 < x 0 := lt_of_le_of_ne (hx 0) (Ne.symm hx0_zero)
      have ht1 : 0 < topLeft A * x 0 ^ 2 := mul_pos htl (sq_pos_of_pos hx0_pos)
      have ht3 : 0 ≤ y ⬝ᵥ (trailingSubmatrix A *ᵥ y) := by
        by_cases hy0 : y = 0
        · simp [hy0]
        · exact (h2 y hy hy0).le
      linarith

end NonnegOffDiag

/-! ### Lemma 1.1: Cone-subdivision copositivity reduction -/

section Lemma1_1

/-- Matrix `W ∈ ℝ^{n × (d+1)}` whose columns are the vertices `σ.points j` of a `d`-simplex
`σ` in `ℝⁿ`. -/
def simplexVertexMat {n d : ℕ} (σ : Affine.Simplex ℝ (Fin n → ℝ) d) :
    Matrix (Fin n) (Fin (d + 1)) ℝ :=
  fun i j ↦ σ.points j i

/-- Definitional unfolding of `simplexVertexMat`. -/
theorem simplexVertexMat_def {n d : ℕ} (σ : Affine.Simplex ℝ (Fin n → ℝ) d) :
    simplexVertexMat σ = fun i j ↦ σ.points j i :=
  rfl

/-- Entry evaluation of `simplexVertexMat`. -/
@[simp]
theorem simplexVertexMat_apply {n d : ℕ} (σ : Affine.Simplex ℝ (Fin n → ℝ) d)
    (i : Fin n) (j : Fin (d + 1)) :
    simplexVertexMat σ i j = σ.points j i :=
  rfl

private lemma dotProduct_transpose_schur_mulVec {n d : ℕ}
    (B : Matrix (Fin n) (Fin n) ℝ) (W : Matrix (Fin n) (Fin d) ℝ) (lam : Fin d → ℝ) :
    lam ⬝ᵥ ((Wᵀ * B * W) *ᵥ lam) = (W *ᵥ lam) ⬝ᵥ (B *ᵥ (W *ᵥ lam)) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose]

private lemma offDiag_dotProduct_mulVec_nonpos {n d : ℕ} {α : Fin n → ℝ}
    {W : Matrix (Fin n) (Fin d) ℝ}
    (hW : ∀ j : Fin d, (fun i ↦ W i j) ∈ negHalfspacePolytope α)
    {lam : Fin d → ℝ} (hlam : ∀ j, 0 ≤ lam j) :
    α ⬝ᵥ (W *ᵥ lam) ≤ 0 := by
  simp only [dotProduct, Matrix.mulVec]
  have hswap :
      ∑ i : Fin n, α i * ∑ j : Fin d, W i j * lam j =
        ∑ j : Fin d, lam j * ∑ i : Fin n, α i * W i j := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hswap]
  exact Finset.sum_nonpos fun j _ ↦ mul_nonpos_of_nonneg_of_nonpos (hlam j) (hW j).2

private lemma mulVec_nonneg_of_cols_mem {n d : ℕ} {α : Fin n → ℝ}
    {W : Matrix (Fin n) (Fin d) ℝ}
    (hW : ∀ j : Fin d, (fun i ↦ W i j) ∈ negHalfspacePolytope α)
    {lam : Fin d → ℝ} (hlam : ∀ j, 0 ≤ lam j) :
    ∀ i, 0 ≤ (W *ᵥ lam) i := by
  intro i
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_nonneg fun j _ ↦ ?_
  have hj := (hW j).1.1 i
  exact mul_nonneg hj (hlam j)

private lemma mulVec_ne_zero_of_cols_mem {n d : ℕ} {α : Fin n → ℝ}
    {W : Matrix (Fin n) (Fin d) ℝ}
    (hW : ∀ j : Fin d, (fun i ↦ W i j) ∈ negHalfspacePolytope α)
    {lam : Fin d → ℝ} (hlam : ∀ j, 0 ≤ lam j) (hlam0 : lam ≠ 0) :
    W *ᵥ lam ≠ 0 := by
  intro hzero
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hlam0
  have hlam_pos : 0 < lam j₀ := lt_of_le_of_ne (hlam j₀) (Ne.symm hj₀)
  have hcol_ne : (fun i ↦ W i j₀) ≠ 0 := ne_zero_of_mem_stdSimplex (hW j₀).1
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hcol_ne
  have hWij_nonneg : ∀ j, 0 ≤ W i₀ j := fun j ↦ (hW j).1.1 i₀
  have hWij₀_pos : 0 < W i₀ j₀ := lt_of_le_of_ne (hWij_nonneg j₀) (Ne.symm hi₀)
  have hsum := congr_fun hzero i₀
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hsum
  have hpos : 0 < ∑ j : Fin d, W i₀ j * lam j := by
    refine Finset.sum_pos' (fun j _ ↦ mul_nonneg (hWij_nonneg j) (hlam j)) ?_
    exact ⟨j₀, Finset.mem_univ j₀, mul_pos hWij₀_pos hlam_pos⟩
  linarith

private lemma exists_weights_of_mem_convexHull_cols {n d : ℕ}
    (W : Matrix (Fin n) (Fin d) ℝ) {y : Fin n → ℝ}
    (hy : y ∈ convexHull ℝ (Set.range (fun j : Fin d ↦ fun i ↦ W i j))) :
    ∃ lam : Fin d → ℝ, (∀ j, 0 ≤ lam j) ∧ (∑ j : Fin d, lam j = 1) ∧ W *ᵥ lam = y := by
  rw [convexHull_range_eq_exists_affineCombination] at hy
  rcases hy with ⟨s, w, hw_nn, hw_sum, hw_eq⟩
  refine ⟨fun j ↦ if j ∈ s then w j else 0, ?_, ?_, ?_⟩
  · intro j
    dsimp only
    split_ifs with hj
    · exact hw_nn j hj
    · exact le_rfl
  · dsimp only
    rw [Finset.sum_ite_mem, Finset.univ_inter, hw_sum]
  · ext i
    have hi := congr_fun hw_eq i
    rw [Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one s w _ hw_sum 0] at hi
    simp only [Matrix.mulVec, dotProduct]
    have hite :
        ∀ x : Fin d, W i x * (if x ∈ s then w x else 0) = if x ∈ s then w x * W i x else 0 :=
      fun x ↦ by split_ifs <;> ring
    simp_rw [hite]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
    simpa [Finset.weightedVSubOfPoint_apply] using hi

private lemma topLeft_and_trailing_of_isCopositive {n : ℕ}
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hA : A.IsHermitian)
    (hcop : IsCopositive A) :
    0 ≤ topLeft A ∧ IsCopositive (trailingSubmatrix A) := by
  refine ⟨?_, ?_⟩
  · have h0 := hcop (stdVertex 0) (stdVertex_nonneg 0)
    have hsub : (fun i : Fin n ↦ stdVertex (0 : Fin (n + 1)) i.succ) = 0 := by
      ext i
      simp
    rw [dotProduct_block_mulVec hA, hsub] at h0
    simpa using h0
  · intro y hy
    have hq := hcop (Fin.cases 0 y) (Fin.cases le_rfl hy)
    rw [dotProduct_block_mulVec_cons hA] at hq
    simpa using hq

private lemma topLeft_and_trailing_of_isStrictlyCopositive {n : ℕ}
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hA : A.IsHermitian)
    (hscop : IsStrictlyCopositive A) :
    0 < topLeft A ∧ IsStrictlyCopositive (trailingSubmatrix A) := by
  refine ⟨?_, ?_⟩
  · have hne : (stdVertex (0 : Fin (n + 1))) ≠ 0 := by
      intro h0
      have := congr_fun h0 0
      simp at this
    have h0 := hscop (stdVertex 0) (stdVertex_nonneg 0) hne
    have hsub : (fun i : Fin n ↦ stdVertex (0 : Fin (n + 1)) i.succ) = 0 := by
      ext i
      simp
    rw [dotProduct_block_mulVec hA, hsub] at h0
    simpa using h0
  · intro y hy hy0
    have hx0 : (Fin.cases 0 y : Fin (n + 1) → ℝ) ≠ 0 := by
      intro h0
      apply hy0
      ext i
      simpa using congr_fun h0 i.succ
    have hq := hscop (Fin.cases 0 y) (Fin.cases le_rfl hy) hx0
    rw [dotProduct_block_mulVec_cons hA] at hq
    simpa using hq

/-- Lemma 1.1(a) (`\label{lem1}`, `yaoyong.tex:244-245`): given vertex matrices `Ws` whose
columns lie in `negHalfspacePolytope (offDiagCol A)` and whose convex hulls cover
`negHalfspacePolytope (offDiagCol A)`, `A` is copositive if and only if `topLeft A ≥ 0`,
`trailingSubmatrix A` is copositive, and `Wᵀ * schurComplementMat A * W` is copositive for
every `W ∈ Ws`. -/
theorem lemma_1_1_copositive {n d : ℕ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hA : A.IsHermitian) (Ws : List (Matrix (Fin n) (Fin d) ℝ))
    (hW_mem : ∀ W ∈ Ws, ∀ j : Fin d, (fun i ↦ W i j) ∈ negHalfspacePolytope (offDiagCol A))
    (hW_cov : negHalfspacePolytope (offDiagCol A) ⊆
      ⋃ W ∈ Ws, convexHull ℝ (Set.range (fun j : Fin d ↦ fun i ↦ W i j))) :
    IsCopositive A ↔
      0 ≤ topLeft A ∧ IsCopositive (trailingSubmatrix A) ∧
        ∀ W ∈ Ws, IsCopositive (Wᵀ * schurComplementMat A * W) := by
  constructor
  · intro hcop
    obtain ⟨htl, h2⟩ := topLeft_and_trailing_of_isCopositive hA hcop
    refine ⟨htl, h2, fun W hW lam hlam ↦ ?_⟩
    rw [dotProduct_transpose_schur_mulVec]
    set z : Fin n → ℝ := W *ᵥ lam
    have hz_nn : ∀ i, 0 ≤ z i := mulVec_nonneg_of_cols_mem (hW_mem W hW) hlam
    have hαz : offDiagCol A ⬝ᵥ z ≤ 0 := offDiag_dotProduct_mulVec_nonpos (hW_mem W hW) hlam
    by_cases htl0 : topLeft A = 0
    · by_cases hαz0 : offDiagCol A ⬝ᵥ z = 0
      · rw [schurComplementMat_def, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub,
          dotProduct_smul, smul_eq_mul, dotProduct_vecMulVec_self, htl0, hαz0]
        norm_num
      · exfalso
        have hαz_neg : offDiagCol A ⬝ᵥ z < 0 := lt_of_le_of_ne hαz hαz0
        let c : ℝ := z ⬝ᵥ (trailingSubmatrix A *ᵥ z)
        let t : ℝ := (|c| + 1) / (2 * (-(offDiagCol A ⬝ᵥ z)))
        have ht_nn : 0 ≤ t := div_nonneg (by positivity) (by linarith)
        have hq := hcop (Fin.cases t z) (Fin.cases ht_nn hz_nn)
        rw [dotProduct_block_mulVec_cons hA, htl0, zero_mul, zero_add] at hq
        have hprod : 2 * (offDiagCol A ⬝ᵥ z) * t = -(|c| + 1) := by
          have hden : 2 * (-(offDiagCol A ⬝ᵥ z)) ≠ 0 := by linarith
          dsimp [t]
          field_simp [hden]
        have hle : c ≤ |c| := le_abs_self c
        linarith
    · have htl_pos : 0 < topLeft A := lt_of_le_of_ne htl (Ne.symm htl0)
      let x₀ : ℝ := -(offDiagCol A ⬝ᵥ z) / topLeft A
      have hx₀_nn : 0 ≤ x₀ := div_nonneg (neg_nonneg.mpr hαz) htl_pos.le
      have hq := hcop (Fin.cases x₀ z) (Fin.cases hx₀_nn hz_nn)
      have hmul : 0 ≤ topLeft A * ((Fin.cases x₀ z : Fin (n + 1) → ℝ) ⬝ᵥ (A *ᵥ Fin.cases x₀ z)) :=
        mul_nonneg htl_pos.le hq
      rw [topLeft_mul_quadratic_cons_eq_sq_add_schur hA] at hmul
      have hlin : topLeft A * x₀ + offDiagCol A ⬝ᵥ z = 0 := by
        dsimp [x₀]
        field_simp [htl_pos.ne']
        ring
      rw [hlin, zero_pow (by decide : 2 ≠ 0), zero_add] at hmul
      exact hmul
  · rintro ⟨htl, h2, hW_cop⟩ x hx
    let y : Fin n → ℝ := fun i ↦ x i.succ
    have hy : ∀ i, 0 ≤ y i := fun i ↦ hx i.succ
    by_cases hx0 : x 0 = 0
    · rw [dotProduct_block_mulVec hA, hx0]
      simpa using h2 y hy
    · have hx0_pos : 0 < x 0 := lt_of_le_of_ne (hx 0) (Ne.symm hx0)
      by_cases hy0 : y = 0
      · rw [dotProduct_block_mulVec hA]
        change 0 ≤ topLeft A * x 0 ^ 2 + 2 * (offDiagCol A ⬝ᵥ y) * x 0 +
          y ⬝ᵥ (trailingSubmatrix A *ᵥ y)
        rw [hy0]
        simpa using mul_nonneg htl (sq_nonneg _)
      · by_cases hαy : 0 ≤ offDiagCol A ⬝ᵥ y
        · rw [dotProduct_block_mulVec hA]
          have ht1 : 0 ≤ topLeft A * x 0 ^ 2 := mul_nonneg htl (sq_nonneg _)
          have ht2 : 0 ≤ 2 * (offDiagCol A ⬝ᵥ y) * x 0 :=
            mul_nonneg (mul_nonneg (by norm_num) hαy) hx0_pos.le
          have ht3 : 0 ≤ y ⬝ᵥ (trailingSubmatrix A *ᵥ y) := h2 y hy
          linarith
        · rw [not_le] at hαy
          let t : ℝ := ∑ i : Fin n, y i
          have ht_pos : 0 < t := by
            obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hy0
            exact Finset.sum_pos' (fun i _ ↦ hy i)
              ⟨i₀, Finset.mem_univ i₀, lt_of_le_of_ne (hy i₀) (Ne.symm hi₀)⟩
          let yNorm : Fin n → ℝ := t⁻¹ • y
          have hyNorm_mem : yNorm ∈ negHalfspacePolytope (offDiagCol A) := by
            refine ⟨?_, ?_⟩
            · refine ⟨fun i ↦ mul_nonneg (inv_nonneg.mpr ht_pos.le) (hy i), ?_⟩
              simp only [yNorm, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
              exact inv_mul_cancel₀ ht_pos.ne'
            · simp only [yNorm, dotProduct_smul, smul_eq_mul]
              exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht_pos.le) hαy.le
          have hcov := hW_cov hyNorm_mem
          simp only [Set.mem_iUnion, exists_prop] at hcov
          rcases hcov with ⟨W, hW, hyNorm_hull⟩
          obtain ⟨lam, hlam_nn, _, hWlam⟩ := exists_weights_of_mem_convexHull_cols W hyNorm_hull
          have hschur_yNorm : 0 ≤ yNorm ⬝ᵥ (schurComplementMat A *ᵥ yNorm) := by
            rw [← hWlam, ← dotProduct_transpose_schur_mulVec]
            exact hW_cop W hW lam hlam_nn
          have hy_eq : y = t • yNorm := by
            ext i
            simp [yNorm, ht_pos.ne']
          have hschur_y : 0 ≤ y ⬝ᵥ (schurComplementMat A *ᵥ y) := by
            rw [hy_eq, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul,
              smul_eq_mul]
            exact mul_nonneg ht_pos.le (mul_nonneg ht_pos.le hschur_yNorm)
          have htl_pos : 0 < topLeft A := by
            refine lt_of_le_of_ne htl fun htl0 ↦ ?_
            have hneg : yNorm ⬝ᵥ (schurComplementMat A *ᵥ yNorm) < 0 := by
              rw [schurComplementMat_def, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub,
                dotProduct_smul, smul_eq_mul, dotProduct_vecMulVec_self, ← htl0, zero_mul,
                zero_sub]
              have hαyNorm : offDiagCol A ⬝ᵥ yNorm < 0 := by
                simp only [yNorm, dotProduct_smul, smul_eq_mul]
                exact mul_neg_of_pos_of_neg (inv_pos.mpr ht_pos) hαy
              nlinarith
            linarith
          have hmul := topLeft_mul_quadratic_eq_sq_add_schur hA x
          have hmul_nn : 0 ≤ topLeft A * (x ⬝ᵥ (A *ᵥ x)) := by
            rw [hmul]
            have hsq : 0 ≤ (topLeft A * x 0 + offDiagCol A ⬝ᵥ (fun i : Fin n ↦ x i.succ)) ^ 2 :=
              sq_nonneg _
            change 0 ≤ (topLeft A * x 0 + offDiagCol A ⬝ᵥ y) ^ 2 +
              y ⬝ᵥ (schurComplementMat A *ᵥ y)
            linarith
          exact nonneg_of_mul_nonneg_right hmul_nn htl_pos

/-- Lemma 1.1(b) (`\label{lem1}`, `yaoyong.tex:247-248`): given vertex matrices `Ws` whose
columns lie in `negHalfspacePolytope (offDiagCol A)` and whose convex hulls cover
`negHalfspacePolytope (offDiagCol A)`, `A` is strictly copositive if and only if `topLeft A > 0`,
`trailingSubmatrix A` is strictly copositive, and `Wᵀ * schurComplementMat A * W` is strictly
copositive for every `W ∈ Ws`. -/
theorem lemma_1_1_strictlyCopositive {n d : ℕ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hA : A.IsHermitian) (Ws : List (Matrix (Fin n) (Fin d) ℝ))
    (hW_mem : ∀ W ∈ Ws, ∀ j : Fin d, (fun i ↦ W i j) ∈ negHalfspacePolytope (offDiagCol A))
    (hW_cov : negHalfspacePolytope (offDiagCol A) ⊆
      ⋃ W ∈ Ws, convexHull ℝ (Set.range (fun j : Fin d ↦ fun i ↦ W i j))) :
    IsStrictlyCopositive A ↔
      0 < topLeft A ∧ IsStrictlyCopositive (trailingSubmatrix A) ∧
        ∀ W ∈ Ws, IsStrictlyCopositive (Wᵀ * schurComplementMat A * W) := by
  constructor
  · intro hscop
    obtain ⟨htl, h2⟩ := topLeft_and_trailing_of_isStrictlyCopositive hA hscop
    refine ⟨htl, h2, fun W hW lam hlam hlam0 ↦ ?_⟩
    rw [dotProduct_transpose_schur_mulVec]
    set z : Fin n → ℝ := W *ᵥ lam
    have hz_nn : ∀ i, 0 ≤ z i := mulVec_nonneg_of_cols_mem (hW_mem W hW) hlam
    have hz_ne : z ≠ 0 := mulVec_ne_zero_of_cols_mem (hW_mem W hW) hlam hlam0
    have hαz : offDiagCol A ⬝ᵥ z ≤ 0 := offDiag_dotProduct_mulVec_nonpos (hW_mem W hW) hlam
    let x₀ : ℝ := -(offDiagCol A ⬝ᵥ z) / topLeft A
    have hx₀_nn : 0 ≤ x₀ := div_nonneg (neg_nonneg.mpr hαz) htl.le
    have hx_ne : (Fin.cases x₀ z : Fin (n + 1) → ℝ) ≠ 0 := by
      intro h0
      apply hz_ne
      ext i
      simpa using congr_fun h0 i.succ
    have hq := hscop (Fin.cases x₀ z) (Fin.cases hx₀_nn hz_nn) hx_ne
    have hmul : 0 < topLeft A * ((Fin.cases x₀ z : Fin (n + 1) → ℝ) ⬝ᵥ (A *ᵥ Fin.cases x₀ z)) :=
      mul_pos htl hq
    rw [topLeft_mul_quadratic_cons_eq_sq_add_schur hA] at hmul
    have hlin : topLeft A * x₀ + offDiagCol A ⬝ᵥ z = 0 := by
      dsimp [x₀]
      field_simp [htl.ne']
      ring
    rw [hlin, zero_pow (by decide : 2 ≠ 0), zero_add] at hmul
    exact hmul
  · rintro ⟨htl, h2, hW_scop⟩ x hx hx0
    let y : Fin n → ℝ := fun i ↦ x i.succ
    have hy : ∀ i, 0 ≤ y i := fun i ↦ hx i.succ
    by_cases hx0_zero : x 0 = 0
    · have hy0 : y ≠ 0 := by
        intro hy_zero
        apply hx0
        ext i
        refine Fin.cases hx0_zero (fun j ↦ congr_fun hy_zero j) i
      rw [dotProduct_block_mulVec hA, hx0_zero]
      simpa using h2 y hy hy0
    · have hx0_pos : 0 < x 0 := lt_of_le_of_ne (hx 0) (Ne.symm hx0_zero)
      by_cases hy0 : y = 0
      · rw [dotProduct_block_mulVec hA]
        change 0 < topLeft A * x 0 ^ 2 + 2 * (offDiagCol A ⬝ᵥ y) * x 0 +
          y ⬝ᵥ (trailingSubmatrix A *ᵥ y)
        rw [hy0]
        simpa using mul_pos htl (sq_pos_of_pos hx0_pos)
      · by_cases hαy : 0 ≤ offDiagCol A ⬝ᵥ y
        · rw [dotProduct_block_mulVec hA]
          have ht1 : 0 < topLeft A * x 0 ^ 2 := mul_pos htl (sq_pos_of_pos hx0_pos)
          have ht2 : 0 ≤ 2 * (offDiagCol A ⬝ᵥ y) * x 0 :=
            mul_nonneg (mul_nonneg (by norm_num) hαy) hx0_pos.le
          have ht3 : 0 ≤ y ⬝ᵥ (trailingSubmatrix A *ᵥ y) := (h2 y hy hy0).le
          linarith
        · rw [not_le] at hαy
          let t : ℝ := ∑ i : Fin n, y i
          have ht_pos : 0 < t := by
            obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hy0
            exact Finset.sum_pos' (fun i _ ↦ hy i)
              ⟨i₀, Finset.mem_univ i₀, lt_of_le_of_ne (hy i₀) (Ne.symm hi₀)⟩
          let yNorm : Fin n → ℝ := t⁻¹ • y
          have hyNorm_mem : yNorm ∈ negHalfspacePolytope (offDiagCol A) := by
            refine ⟨?_, ?_⟩
            · refine ⟨fun i ↦ mul_nonneg (inv_nonneg.mpr ht_pos.le) (hy i), ?_⟩
              simp only [yNorm, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
              exact inv_mul_cancel₀ ht_pos.ne'
            · simp only [yNorm, dotProduct_smul, smul_eq_mul]
              exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht_pos.le) hαy.le
          have hcov := hW_cov hyNorm_mem
          simp only [Set.mem_iUnion, exists_prop] at hcov
          rcases hcov with ⟨W, hW, hyNorm_hull⟩
          obtain ⟨lam, hlam_nn, hlam_sum, hWlam⟩ :=
            exists_weights_of_mem_convexHull_cols W hyNorm_hull
          have hlam_ne : lam ≠ 0 := by
            intro h0
            simp [h0] at hlam_sum
          have hschur_yNorm : 0 < yNorm ⬝ᵥ (schurComplementMat A *ᵥ yNorm) := by
            rw [← hWlam, ← dotProduct_transpose_schur_mulVec]
            exact hW_scop W hW lam hlam_nn hlam_ne
          have hy_eq : y = t • yNorm := by
            ext i
            simp [yNorm, ht_pos.ne']
          have hschur_y : 0 < y ⬝ᵥ (schurComplementMat A *ᵥ y) := by
            rw [hy_eq, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul,
              smul_eq_mul]
            exact mul_pos ht_pos (mul_pos ht_pos hschur_yNorm)
          have hmul := topLeft_mul_quadratic_eq_sq_add_schur hA x
          have hmul_pos : 0 < topLeft A * (x ⬝ᵥ (A *ᵥ x)) := by
            rw [hmul]
            have hsq : 0 ≤ (topLeft A * x 0 + offDiagCol A ⬝ᵥ (fun i : Fin n ↦ x i.succ)) ^ 2 :=
              sq_nonneg _
            change 0 < (topLeft A * x 0 + offDiagCol A ⬝ᵥ y) ^ 2 +
              y ⬝ᵥ (schurComplementMat A *ᵥ y)
            linarith
          exact pos_of_mul_pos_right hmul_pos htl.le

private lemma vertexMat_cols_mem_and_cover {n d : ℕ} {α : Fin n → ℝ}
    {S : List (Affine.Simplex ℝ (Fin n → ℝ) d)}
    (hS : IsSimplicialSubdivision (negHalfspacePolytope α) S) :
    (∀ W ∈ S.map simplexVertexMat, ∀ j : Fin (d + 1),
      (fun i ↦ W i j) ∈ negHalfspacePolytope α) ∧
    (negHalfspacePolytope α ⊆
      ⋃ W ∈ S.map simplexVertexMat,
        convexHull ℝ (Set.range (fun j : Fin (d + 1) ↦ fun i ↦ W i j))) := by
  refine ⟨?_, ?_⟩
  · intro W hW j
    rcases List.mem_map.mp hW with ⟨σ, hσ, rfl⟩
    exact hS.1 σ hσ ⟨j, rfl⟩
  · intro y hy
    rw [hS.2.1] at hy
    simp only [Set.mem_iUnion, exists_prop] at hy ⊢
    rcases hy with ⟨σ, hσ, hyσ⟩
    refine ⟨simplexVertexMat σ, List.mem_map.mpr ⟨σ, hσ, rfl⟩, ?_⟩
    have hrange : (fun j : Fin (d + 1) ↦ fun i ↦ simplexVertexMat σ i j) = σ.points := by
      ext j i
      rfl
    rw [hrange, Affine.Simplex.convexHull_eq_closedInterior]
    exact hyσ

/-- Lemma 1.1(a) specialized to a simplicial subdivision `S` of
`negHalfspacePolytope (offDiagCol A)`. -/
theorem lemma_1_1_subdivision_copositive {n d : ℕ}
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hA : A.IsHermitian)
    {S : List (Affine.Simplex ℝ (Fin n → ℝ) d)}
    (hS : IsSimplicialSubdivision (negHalfspacePolytope (offDiagCol A)) S) :
    IsCopositive A ↔
      0 ≤ topLeft A ∧ IsCopositive (trailingSubmatrix A) ∧
        ∀ σ ∈ S,
          IsCopositive ((simplexVertexMat σ)ᵀ * schurComplementMat A * simplexVertexMat σ) := by
  obtain ⟨hmem, hcov⟩ := vertexMat_cols_mem_and_cover hS
  rw [lemma_1_1_copositive hA (S.map simplexVertexMat) hmem hcov]
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]

/-- Lemma 1.1(b) specialized to a simplicial subdivision `S` of
`negHalfspacePolytope (offDiagCol A)`. -/
theorem lemma_1_1_subdivision_strictlyCopositive {n d : ℕ}
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hA : A.IsHermitian)
    {S : List (Affine.Simplex ℝ (Fin n → ℝ) d)}
    (hS : IsSimplicialSubdivision (negHalfspacePolytope (offDiagCol A)) S) :
    IsStrictlyCopositive A ↔
      0 < topLeft A ∧ IsStrictlyCopositive (trailingSubmatrix A) ∧
        ∀ σ ∈ S,
          IsStrictlyCopositive ((simplexVertexMat σ)ᵀ * schurComplementMat A *
            simplexVertexMat σ) := by
  obtain ⟨hmem, hcov⟩ := vertexMat_cols_mem_and_cover hS
  rw [lemma_1_1_strictlyCopositive hA (S.map simplexVertexMat) hmem hcov]
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]

end Lemma1_1

/-! ### Diagonal sign-normalization invariance -/

section Normalization

/-- Positive diagonal sign-normalization (`\label{eqa0}`, `yaoyong.tex:279-301`) preserves and
reflects copositivity. -/
theorem isCopositive_normalizedBlockMat_iff {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    IsCopositive (normalizedBlockMat A) ↔ IsCopositive A :=
  isCopositive_diagonal_congr_iff (fullDiagScaleVec_pos (offDiagCol A))

/-- Positive diagonal sign-normalization (`\label{eqa0}`, `yaoyong.tex:279-301`) preserves and
reflects strict copositivity. -/
theorem isStrictlyCopositive_normalizedBlockMat_iff {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    IsStrictlyCopositive (normalizedBlockMat A) ↔ IsStrictlyCopositive A :=
  isStrictlyCopositive_diagonal_congr_iff (fullDiagScaleVec_pos (offDiagCol A))

end Normalization

/-! ### Sign-partition decomposition `T̂⁻ = conv({e_{c₁},…,e_{cᵣ}} ∪ S⁻)` -/

section SignSliceDecomposition

/-- For a sign vector `β : Fin m → ℝ` with at least one `-1` coordinate, the positive and
negative index lists form a `ValidSliceLists` pair (`yaoyong.tex:308-318`). -/
theorem validSliceLists_of_sign_partition {m : ℕ} (β : Fin m → ℝ)
    (hb : ((List.finRange m).filter (fun i ↦ β i = -1)) ≠ []) :
    ValidSliceLists m ((List.finRange m).filter (fun i ↦ β i = 1))
      ((List.finRange m).filter (fun i ↦ β i = -1)) := by
  refine ⟨(List.nodup_finRange m).filter _, (List.nodup_finRange m).filter _, ?_, hb⟩
  intro x hxa hxb
  simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hxa hxb
  linarith

private lemma dotProduct_sign_eq_sub {m : ℕ} {β : Fin m → ℝ}
    (hβ : ∀ i, β i = 1 ∨ β i = -1 ∨ β i = 0) (y : Fin m → ℝ) :
    β ⬝ᵥ y =
      (∑ i ∈ ((List.finRange m).filter (fun i ↦ β i = 1)).toFinset, y i) -
        (∑ j ∈ ((List.finRange m).filter (fun i ↦ β i = -1)).toFinset, y j) := by
  have ha : ((List.finRange m).filter (fun i ↦ β i = 1)).toFinset =
      Finset.univ.filter (fun i : Fin m ↦ β i = 1) := by
    ext i
    simp
  have hb : ((List.finRange m).filter (fun i ↦ β i = -1)).toFinset =
      Finset.univ.filter (fun i : Fin m ↦ β i = -1) := by
    ext i
    simp
  rw [ha, hb]
  simp only [Finset.sum_filter, ← Finset.sum_sub_distrib, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases hβ i with h1 | hm1 | h0
  · simp only [h1, one_mul, ↓reduceIte]
    norm_num
  · simp only [hm1, neg_one_mul, ↓reduceIte]
    norm_num
  · simp [h0]

/-- Equation (2) (`\label{eqa1}`, `yaoyong.tex:323-325`): for `β ∈ {-1, 0, 1}ᵐ`,
`negHalfspacePolytope β` equals the convex hull of
`{stdVertex i | β i = 0} ∪ slicePolytope m aIdx bIdx`. -/
theorem negHalfspacePolytope_eq_convexHull_zeroCoords {m : ℕ} {β : Fin m → ℝ}
    (hβ : ∀ i, β i = 1 ∨ β i = -1 ∨ β i = 0) :
    negHalfspacePolytope β =
      convexHull ℝ ((stdVertex '' {i : Fin m | β i = 0}) ∪
        slicePolytope m ((List.finRange m).filter (fun i ↦ β i = 1))
          ((List.finRange m).filter (fun i ↦ β i = -1))) := by
  set aIdx := (List.finRange m).filter (fun i ↦ β i = 1)
  set bIdx := (List.finRange m).filter (fun i ↦ β i = -1)
  set U := (stdVertex '' {i : Fin m | β i = 0}) ∪ slicePolytope m aIdx bIdx
  apply Set.Subset.antisymm
  · intro y hy
    rcases hy with ⟨hy_simp, hβy⟩
    obtain ⟨hy_nn, hy_sum⟩ := hy_simp
    let Cfin : Finset (Fin m) := Finset.univ.filter (fun i ↦ β i = 0)
    let s₀ : ℝ := ∑ c ∈ Cfin, y c
    let s₁ : ℝ := ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ β i = 0), y i
    have hs_sum : s₀ + s₁ = 1 := by
      dsimp [s₀, s₁, Cfin]
      rw [Finset.sum_filter_add_sum_filter_not, hy_sum]
    have hs₁_nn : 0 ≤ s₁ := Finset.sum_nonneg fun i _ ↦ hy_nn i
    by_cases hs₁0 : s₁ = 0
    · have hy_out : ∀ i : Fin m, β i ≠ 0 → y i = 0 := by
        intro i hi
        have hsum0 : ∑ j ∈ Finset.univ.filter (fun j ↦ ¬ β j = 0), y j = 0 := hs₁0
        rw [Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ hy_nn j)] at hsum0
        exact hsum0 i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
      have hy_eq : y = ∑ c ∈ Cfin, y c • stdVertex c := by
        ext k
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, stdVertex_apply]
        by_cases hk : β k = 0
        · have hkC : k ∈ Cfin := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
          simp [hkC]
        · have hkC : k ∉ Cfin := by simp [Cfin, hk]
          simp [hkC, hy_out k hk]
      have hs₀1 : s₀ = 1 := by linarith
      rw [hy_eq]
      refine (convex_convexHull ℝ U).sum_mem (fun c _ ↦ hy_nn c) hs₀1 fun c hc ↦ ?_
      apply subset_convexHull ℝ U
      left
      exact ⟨c, (Finset.mem_filter.mp hc).2, rfl⟩
    · have hs₁_pos : 0 < s₁ := lt_of_le_of_ne hs₁_nn (Ne.symm hs₁0)
      let z : Fin m → ℝ := fun i ↦ if β i = 0 then 0 else s₁⁻¹ * y i
      have hz_mem : z ∈ slicePolytope m aIdx bIdx := by
        refine ⟨?_, ?_, ?_⟩
        · refine ⟨fun i ↦ ?_, ?_⟩
          · dsimp [z]
            split_ifs
            · exact le_rfl
            · exact mul_nonneg (inv_nonneg.mpr hs₁_pos.le) (hy_nn i)
          · have hsumz : ∑ i : Fin m, z i =
                ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ β i = 0), s₁⁻¹ * y i := by
              simp only [z, Finset.sum_filter]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              split_ifs <;> rfl
            rw [hsumz, ← Finset.mul_sum]
            exact inv_mul_cancel₀ hs₁_pos.ne'
        · rw [← dotProduct_sign_eq_sub hβ z]
          have hβz : β ⬝ᵥ z = s₁⁻¹ * (β ⬝ᵥ y) := by
            simp only [dotProduct, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            dsimp [z]
            split_ifs with h0
            · simp [h0]
            · ring
          rw [hβz]
          exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hs₁_pos.le) hβy
        · intro k hka hkb
          have hk1 : β k ≠ 1 := fun h1 ↦
            hka (List.mem_filter.mpr ⟨List.mem_finRange k, by simp [h1]⟩)
          have hkm1 : β k ≠ -1 := fun hm1 ↦
            hkb (List.mem_filter.mpr ⟨List.mem_finRange k, by simp [hm1]⟩)
          rcases hβ k with h1 | hm1 | h0
          · exact absurd h1 hk1
          · exact absurd hm1 hkm1
          · simp [z, h0]
      have hy_comb : y = s₁ • z + ∑ c ∈ Cfin, y c • stdVertex c := by
        ext k
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, stdVertex_apply]
        by_cases hk : β k = 0
        · have hkC : k ∈ Cfin := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
          simp [z, hk, hkC]
        · have hkC : k ∉ Cfin := by simp [Cfin, hk]
          simp [z, hk, hkC, hs₁_pos.ne']
      let w : Option Cfin → ℝ := fun u ↦ match u with
        | none => s₁
        | some c => y c.1
      let p : Option Cfin → (Fin m → ℝ) := fun u ↦ match u with
        | none => z
        | some c => stdVertex c.1
      have hw_nn : ∀ u ∈ (Finset.univ : Finset (Option Cfin)), 0 ≤ w u := by
        rintro (none | c) _
        · exact hs₁_pos.le
        · exact hy_nn c.1
      have hw_sum : ∑ u : Option Cfin, w u = 1 := by
        rw [Fintype.sum_option, Finset.sum_coe_sort Cfin y]
        linarith
      have hp_mem : ∀ u ∈ (Finset.univ : Finset (Option Cfin)), p u ∈ convexHull ℝ U := by
        rintro (none | c) _
        · exact subset_convexHull ℝ U (Or.inr hz_mem)
        · exact subset_convexHull ℝ U (Or.inl ⟨c.1, (Finset.mem_filter.mp c.2).2, rfl⟩)
      have hy_eq_sum : y = ∑ u : Option Cfin, w u • p u := by
        rw [Fintype.sum_option, hy_comb]
        congr 1
        exact (Finset.sum_coe_sort Cfin (fun c ↦ y c • stdVertex c)).symm
      rw [hy_eq_sum]
      exact (convex_convexHull ℝ U).sum_mem hw_nn hw_sum hp_mem
  · refine convexHull_min ?_ (convex_negHalfspacePolytope β)
    rintro y (⟨c, hc, rfl⟩ | hy)
    · refine ⟨stdVertex_mem_stdSimplex c, ?_⟩
      have hdot : β ⬝ᵥ stdVertex c = β c := by
        simp [dotProduct, stdVertex_apply]
      rw [hdot, show β c = 0 from hc]
    · refine ⟨hy.1, ?_⟩
      rw [dotProduct_sign_eq_sub hβ y]
      exact hy.2.1

/-- Point-family concatenation of `pts : Fin (d + 1) → (Fin m → ℝ)` and
`extra : Fin r → (Fin m → ℝ)` indexed by `Fin (d + r + 1)`. -/
def appendSimplexPoints {m d r : ℕ} (pts : Fin (d + 1) → (Fin m → ℝ))
    (extra : Fin r → (Fin m → ℝ)) : Fin (d + r + 1) → (Fin m → ℝ) :=
  fun u ↦ Fin.addCases pts extra (finCongr (Nat.add_right_comm d 1 r).symm u)

private lemma range_appendSimplexPoints {m d r : ℕ} (pts : Fin (d + 1) → (Fin m → ℝ))
    (extra : Fin r → (Fin m → ℝ)) :
    Set.range (appendSimplexPoints pts extra) = Set.range pts ∪ Set.range extra := by
  ext y
  simp only [appendSimplexPoints, Set.mem_range, Set.mem_union]
  constructor
  · rintro ⟨u, rfl⟩
    let e := finCongr (Nat.add_right_comm d 1 r).symm
    obtain ⟨v, rfl⟩ := e.symm.surjective u
    rw [Equiv.apply_symm_apply]
    refine Fin.addCases (fun j ↦ Or.inl ⟨j, by simp⟩) (fun k ↦ Or.inr ⟨k, by simp⟩) v
  · rintro (⟨j, rfl⟩ | ⟨k, rfl⟩)
    · refine ⟨finCongr (Nat.add_right_comm d 1 r) (Fin.castAdd r j), ?_⟩
      simp
    · refine ⟨finCongr (Nat.add_right_comm d 1 r) (Fin.natAdd (d + 1) k), ?_⟩
      simp

/-- Adjoining the zero-sign canonical vertices `{stdVertex c | c ∈ cIdx}` to an affine-independent
simplex `σ` supported in `slicePolytope m aIdx bIdx` preserves affine independence. -/
theorem affineIndependent_appendSimplexPoints {m d : ℕ} (β : Fin m → ℝ)
    (σ : Affine.Simplex ℝ (Fin m → ℝ) d)
    (hσ : Set.range σ.points ⊆
      slicePolytope m ((List.finRange m).filter (fun i ↦ β i = 1))
        ((List.finRange m).filter (fun i ↦ β i = -1))) :
    AffineIndependent ℝ (appendSimplexPoints σ.points
      (fun k : Fin ((List.finRange m).filter (fun i ↦ β i = 0)).length ↦
        stdVertex (((List.finRange m).filter (fun i ↦ β i = 0))[k]))) := by
  set cIdx := (List.finRange m).filter (fun i ↦ β i = 0)
  have hcnodup : cIdx.Nodup := (List.nodup_finRange m).filter _
  let extra : Fin cIdx.length → (Fin m → ℝ) := fun k ↦ stdVertex cIdx[k]
  rw [affineIndependent_iff_of_fintype]
  intro w hw_sum hw_vsub
  let e : Fin (d + cIdx.length + 1) ≃ Fin ((d + 1) + cIdx.length) :=
    finCongr (Nat.add_right_comm d 1 cIdx.length).symm
  let w₁ : Fin (d + 1) → ℝ := fun j ↦ w (e.symm (Fin.castAdd cIdx.length j))
  let w₂ : Fin cIdx.length → ℝ := fun k ↦ w (e.symm (Fin.natAdd (d + 1) k))
  have hvsub_split :
      (∑ j : Fin (d + 1), w₁ j • σ.points j) + (∑ k : Fin cIdx.length, w₂ k • extra k) = 0 := by
    rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero Finset.univ w _ hw_sum 0]
      at hw_vsub
    have h0 : ∑ u : Fin (d + cIdx.length + 1), w u • appendSimplexPoints σ.points extra u = 0 := by
      simpa [Finset.weightedVSubOfPoint_apply, extra, cIdx] using hw_vsub
    rw [← Equiv.sum_comp e.symm, Fin.sum_univ_add] at h0
    rw [← h0]
    congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ ?_ <;>
      simp [w₁, w₂, appendSimplexPoints, e, cIdx]
  have hw₂_zero : ∀ k : Fin cIdx.length, w₂ k = 0 := by
    intro k₀
    have hk₀_mem : cIdx[k₀] ∈ cIdx := List.getElem_mem k₀.2
    have hβ_zero : β cIdx[k₀] = 0 := by
      simpa [cIdx] using (List.mem_filter.mp hk₀_mem).2
    have hnot_a : cIdx[k₀] ∉ (List.finRange m).filter (fun i ↦ β i = 1) := by
      simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
      linarith
    have hnot_b : cIdx[k₀] ∉ (List.finRange m).filter (fun i ↦ β i = -1) := by
      simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
      linarith
    have hcoord := congr_fun hvsub_split cIdx[k₀]
    simp only [Pi.add_apply, Pi.zero_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hcoord
    have h1 : ∑ j : Fin (d + 1), w₁ j * σ.points j cIdx[k₀] = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by rw [(hσ ⟨j, rfl⟩).2.2 cIdx[k₀] hnot_a hnot_b, mul_zero]
    have h2 : ∑ k : Fin cIdx.length, w₂ k * extra k cIdx[k₀] = w₂ k₀ := by
      have hterm : ∀ k : Fin cIdx.length,
          w₂ k * extra k cIdx[k₀] = if k = k₀ then w₂ k₀ else 0 := by
        intro k
        dsimp [extra]
        rw [stdVertex_apply]
        by_cases h1 : cIdx[k₀] = cIdx[k]
        · have hk : k = k₀ := Fin.ext (hcnodup.getElem_inj_iff.mp h1).symm
          subst hk
          simp
        · have hk : k ≠ k₀ := fun hk ↦ h1 (by subst hk; rfl)
          simp only [mul_ite, mul_one, mul_zero, hk, ↓reduceIte, ite_eq_right_iff]
          intro h2
          exact absurd h2 h1
      simp_rw [hterm]
      simp
    linarith
  have hw₁_sum : ∑ j : Fin (d + 1), w₁ j = 0 := by
    have hsum0 := hw_sum
    rw [← Equiv.sum_comp e.symm, Fin.sum_univ_add] at hsum0
    have hsum2 : ∑ k : Fin cIdx.length, w₂ k = 0 :=
      Finset.sum_eq_zero fun k _ ↦ hw₂_zero k
    change (∑ j : Fin (d + 1), w₁ j) + (∑ k : Fin cIdx.length, w₂ k) = 0 at hsum0
    linarith
  have hw₁_vsub : Finset.univ.weightedVSub σ.points w₁ = 0 := by
    rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero Finset.univ w₁ _ hw₁_sum 0]
    have hsum2 : ∑ k : Fin cIdx.length, w₂ k • extra k = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by simp [hw₂_zero k]
    rw [hsum2, add_zero] at hvsub_split
    simpa [Finset.weightedVSubOfPoint_apply] using hvsub_split
  have hw₁_zero : ∀ j : Fin (d + 1), w₁ j = 0 :=
    (affineIndependent_iff_of_fintype ℝ σ.points).mp σ.independent w₁ hw₁_sum hw₁_vsub
  intro u
  obtain ⟨v, rfl⟩ := e.symm.surjective u
  refine Fin.addCases (fun j ↦ hw₁_zero j) (fun k ↦ hw₂_zero k) v

/-- Extension of a `d`-simplex `σ` in `slicePolytope m aIdx bIdx` by adjoining all zero-sign
canonical vertices `{stdVertex c | c ∈ cIdx}`, yielding a `(d + cIdx.length)`-simplex in
`negHalfspacePolytope β` (`yaoyong.tex:334-335`). -/
def extendSimplexWithZeroCoords {m d : ℕ} (β : Fin m → ℝ)
    (σ : Affine.Simplex ℝ (Fin m → ℝ) d)
    (hσ : Set.range σ.points ⊆
      slicePolytope m ((List.finRange m).filter (fun i ↦ β i = 1))
        ((List.finRange m).filter (fun i ↦ β i = -1))) :
    Affine.Simplex ℝ (Fin m → ℝ) (d + ((List.finRange m).filter (fun i ↦ β i = 0)).length) where
  points := appendSimplexPoints σ.points
    (fun k : Fin ((List.finRange m).filter (fun i ↦ β i = 0)).length ↦
      stdVertex (((List.finRange m).filter (fun i ↦ β i = 0))[k]))
  independent := affineIndependent_appendSimplexPoints β σ hσ

/-- Definitional unfolding of the vertex map of `extendSimplexWithZeroCoords`. -/
theorem extendSimplexWithZeroCoords_points_def {m d : ℕ} (β : Fin m → ℝ)
    (σ : Affine.Simplex ℝ (Fin m → ℝ) d)
    (hσ : Set.range σ.points ⊆
      slicePolytope m ((List.finRange m).filter (fun i ↦ β i = 1))
        ((List.finRange m).filter (fun i ↦ β i = -1))) :
    (extendSimplexWithZeroCoords β σ hσ).points =
      appendSimplexPoints σ.points
        (fun k : Fin ((List.finRange m).filter (fun i ↦ β i = 0)).length ↦
          stdVertex (((List.finRange m).filter (fun i ↦ β i = 0))[k])) :=
  rfl

private lemma convexHull_extendSimplex_eq {m d : ℕ} (β : Fin m → ℝ)
    (σ : Affine.Simplex ℝ (Fin m → ℝ) d)
    (hσ : Set.range σ.points ⊆
      slicePolytope m ((List.finRange m).filter (fun i ↦ β i = 1))
        ((List.finRange m).filter (fun i ↦ β i = -1))) :
    (extendSimplexWithZeroCoords β σ hσ).closedInterior =
      convexHull ℝ ((stdVertex '' {i : Fin m | β i = 0}) ∪ Set.range σ.points) := by
  rw [← Affine.Simplex.convexHull_eq_closedInterior, extendSimplexWithZeroCoords_points_def,
    range_appendSimplexPoints, Set.union_comm]
  congr 2
  ext y
  simp only [Set.mem_range, Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨k, rfl⟩
    refine ⟨((List.finRange m).filter (fun i ↦ β i = 0))[k], ?_, rfl⟩
    have hk := List.getElem_mem k.2
    simpa using (List.mem_filter.mp hk).2
  · rintro ⟨c, hc, rfl⟩
    have hc_mem : c ∈ (List.finRange m).filter (fun i ↦ β i = 0) :=
      List.mem_filter.mpr ⟨List.mem_finRange c, by simp [hc]⟩
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hc_mem
    exact ⟨⟨idx, hidx⟩, rfl⟩

private lemma extendSimplex_interior_disjoint {m d : ℕ} [NeZero d] (β : Fin m → ℝ)
    {σ₁ σ₂ : Affine.Simplex ℝ (Fin m → ℝ) d}
    (hσ₁ : Set.range σ₁.points ⊆
      slicePolytope m ((List.finRange m).filter (fun i ↦ β i = 1))
        ((List.finRange m).filter (fun i ↦ β i = -1)))
    (hσ₂ : Set.range σ₂.points ⊆
      slicePolytope m ((List.finRange m).filter (fun i ↦ β i = 1))
        ((List.finRange m).filter (fun i ↦ β i = -1)))
    (hdisj : Disjoint σ₁.interior σ₂.interior) :
    Disjoint (extendSimplexWithZeroCoords β σ₁ hσ₁).interior
      (extendSimplexWithZeroCoords β σ₂ hσ₂).interior := by
  set cIdx := (List.finRange m).filter (fun i ↦ β i = 0)
  rw [Set.disjoint_left]
  rintro p ⟨w₁, hw₁_sum, hw₁_oo, hw₁_eq⟩ ⟨w₂, hw₂_sum, hw₂_oo, hw₂_eq⟩
  let e : Fin (d + cIdx.length + 1) ≃ Fin ((d + 1) + cIdx.length) :=
    finCongr (Nat.add_right_comm d 1 cIdx.length).symm
  let u₁ : Fin (d + 1) → ℝ := fun j ↦ w₁ (e.symm (Fin.castAdd cIdx.length j))
  let v₁ : Fin cIdx.length → ℝ := fun k ↦ w₁ (e.symm (Fin.natAdd (d + 1) k))
  let u₂ : Fin (d + 1) → ℝ := fun j ↦ w₂ (e.symm (Fin.castAdd cIdx.length j))
  let v₂ : Fin cIdx.length → ℝ := fun k ↦ w₂ (e.symm (Fin.natAdd (d + 1) k))
  have hp₁ : p = (∑ j : Fin (d + 1), u₁ j • σ₁.points j) +
      (∑ k : Fin cIdx.length, v₁ k • stdVertex cIdx[k]) := by
    rw [← hw₁_eq,
      Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ _ hw₁_sum 0]
    simp only [Finset.weightedVSubOfPoint_apply, vsub_eq_sub, sub_zero, vadd_eq_add, add_zero]
    rw [← Equiv.sum_comp e.symm, Fin.sum_univ_add]
    congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ ?_ <;>
      simp [u₁, v₁, extendSimplexWithZeroCoords_points_def, appendSimplexPoints, e, cIdx]
  have hp₂ : p = (∑ j : Fin (d + 1), u₂ j • σ₂.points j) +
      (∑ k : Fin cIdx.length, v₂ k • stdVertex cIdx[k]) := by
    rw [← hw₂_eq,
      Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ _ hw₂_sum 0]
    simp only [Finset.weightedVSubOfPoint_apply, vsub_eq_sub, sub_zero, vadd_eq_add, add_zero]
    rw [← Equiv.sum_comp e.symm, Fin.sum_univ_add]
    congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ ?_ <;>
      simp [u₂, v₂, extendSimplexWithZeroCoords_points_def, appendSimplexPoints, e, cIdx]
  have hcnodup : cIdx.Nodup := (List.nodup_finRange m).filter _
  have hv_eq : ∀ k : Fin cIdx.length, v₁ k = v₂ k := by
    intro k₀
    have hβ_zero : β cIdx[k₀] = 0 := by
      simpa [cIdx] using (List.mem_filter.mp (List.getElem_mem k₀.2)).2
    have hnot_a : cIdx[k₀] ∉ (List.finRange m).filter (fun i ↦ β i = 1) := by
      simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
      linarith
    have hnot_b : cIdx[k₀] ∉ (List.finRange m).filter (fun i ↦ β i = -1) := by
      simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
      linarith
    have heval₁ : p cIdx[k₀] = v₁ k₀ := by
      have h := congr_fun hp₁ cIdx[k₀]
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, stdVertex_apply] at h
      have hzero₁ : ∑ j : Fin (d + 1), u₁ j * σ₁.points j cIdx[k₀] = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by rw [(hσ₁ ⟨j, rfl⟩).2.2 cIdx[k₀] hnot_a hnot_b, mul_zero]
      have hterm₁ : ∀ k : Fin cIdx.length,
          v₁ k * (if cIdx[k₀] = cIdx[k] then (1 : ℝ) else 0) = if k = k₀ then v₁ k₀ else 0 := by
        intro k
        by_cases h1 : cIdx[k₀] = cIdx[k]
        · have hk : k = k₀ := Fin.ext (hcnodup.getElem_inj_iff.mp h1).symm
          subst hk
          simp
        · have hk : k ≠ k₀ := fun hk ↦ h1 (by subst hk; rfl)
          rw [ite_eq_right_iff.mpr (fun h1' ↦ absurd h1' h1)]
          simp [hk]
      rw [hzero₁, zero_add] at h
      simp_rw [hterm₁] at h
      simpa using h
    have heval₂ : p cIdx[k₀] = v₂ k₀ := by
      have h := congr_fun hp₂ cIdx[k₀]
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, stdVertex_apply] at h
      have hzero₂ : ∑ j : Fin (d + 1), u₂ j * σ₂.points j cIdx[k₀] = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by rw [(hσ₂ ⟨j, rfl⟩).2.2 cIdx[k₀] hnot_a hnot_b, mul_zero]
      have hterm₂ : ∀ k : Fin cIdx.length,
          v₂ k * (if cIdx[k₀] = cIdx[k] then (1 : ℝ) else 0) = if k = k₀ then v₂ k₀ else 0 := by
        intro k
        by_cases h1 : cIdx[k₀] = cIdx[k]
        · have hk : k = k₀ := Fin.ext (hcnodup.getElem_inj_iff.mp h1).symm
          subst hk
          simp
        · have hk : k ≠ k₀ := fun hk ↦ h1 (by subst hk; rfl)
          rw [ite_eq_right_iff.mpr (fun h1' ↦ absurd h1' h1)]
          simp [hk]
      rw [hzero₂, zero_add] at h
      simp_rw [hterm₂] at h
      simpa using h
    linarith
  have hu_sum_eq : ∑ j : Fin (d + 1), u₁ j = ∑ j : Fin (d + 1), u₂ j := by
    have hs₁ := hw₁_sum
    have hs₂ := hw₂_sum
    rw [← Equiv.sum_comp e.symm, Fin.sum_univ_add] at hs₁ hs₂
    have hvsum : ∑ k : Fin cIdx.length, v₁ k = ∑ k : Fin cIdx.length, v₂ k :=
      Finset.sum_congr rfl fun k _ ↦ hv_eq k
    change (∑ j : Fin (d + 1), u₁ j) + (∑ k : Fin cIdx.length, v₁ k) = 1 at hs₁
    change (∑ j : Fin (d + 1), u₂ j) + (∑ k : Fin cIdx.length, v₂ k) = 1 at hs₂
    linarith
  have hu_pt_eq :
      ∑ j : Fin (d + 1), u₁ j • σ₁.points j = ∑ j : Fin (d + 1), u₂ j • σ₂.points j := by
    have hvpt : ∑ k : Fin cIdx.length, v₁ k • stdVertex cIdx[k] =
        ∑ k : Fin cIdx.length, v₂ k • stdVertex cIdx[k] :=
      Finset.sum_congr rfl fun k _ ↦ by rw [hv_eq k]
    rw [hp₁, hvpt] at hp₂
    exact add_right_cancel hp₂
  let s : ℝ := ∑ j : Fin (d + 1), u₁ j
  have hs_pos : 0 < s := Finset.sum_pos (fun j _ ↦ (hw₁_oo _).1) Finset.univ_nonempty
  have hwt_ioo : ∀ (u : Fin (d + 1) → ℝ), (∀ j, 0 < u j) → ∑ j, u j = s →
      ∀ j, s⁻¹ * u j ∈ Set.Ioo (0 : ℝ) 1 := by
    intro u hu_pos hu_sum j
    refine ⟨mul_pos (inv_pos.mpr hs_pos) (hu_pos j), ?_⟩
    have hd_pos : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
    have hj_lt : j.val < d + 1 := j.2
    let j' : Fin (d + 1) := ⟨(j.val + 1) % (d + 1), Nat.mod_lt _ (Nat.succ_pos d)⟩
    have hj'_ne : j' ≠ j := by
      intro heq
      have hval : (j.val + 1) % (d + 1) = j.val := congr_arg Fin.val heq
      by_cases htop : j.val + 1 < d + 1
      · rw [Nat.mod_eq_of_lt htop] at hval
        omega
      · have htop2 : j.val + 1 = d + 1 := by omega
        rw [htop2, Nat.mod_self] at hval
        omega
    have hsplit : ∑ i : Fin (d + 1), u i = u j + ∑ i ∈ Finset.univ.erase j, u i :=
      (Finset.add_sum_erase Finset.univ u (Finset.mem_univ j)).symm
    have herase_pos : 0 < ∑ i ∈ Finset.univ.erase j, u i :=
      Finset.sum_pos (fun i _ ↦ hu_pos i)
        ⟨j', Finset.mem_erase.mpr ⟨hj'_ne, Finset.mem_univ j'⟩⟩
    have hlt : u j < s := by linarith
    rw [inv_mul_lt_one₀ hs_pos]
    exact hlt
  let q : Fin m → ℝ := s⁻¹ • ∑ j : Fin (d + 1), u₁ j • σ₁.points j
  have hq₁ : q ∈ σ₁.interior := by
    have hu1_sum : ∑ j : Fin (d + 1), s⁻¹ * u₁ j = 1 := by
      rw [← Finset.mul_sum]
      exact inv_mul_cancel₀ hs_pos.ne'
    refine ⟨fun j ↦ s⁻¹ * u₁ j, hu1_sum, hwt_ioo u₁ (fun j ↦ (hw₁_oo _).1) rfl, ?_⟩
    rw [Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ _ hu1_sum 0]
    simp only [q, Finset.weightedVSubOfPoint_apply, vsub_eq_sub, sub_zero, vadd_eq_add, add_zero,
      Finset.smul_sum, smul_smul]
  have hq₂ : q ∈ σ₂.interior := by
    have hu2_sum : ∑ j : Fin (d + 1), s⁻¹ * u₂ j = 1 := by
      rw [← Finset.mul_sum, ← hu_sum_eq]
      exact inv_mul_cancel₀ hs_pos.ne'
    refine ⟨fun j ↦ s⁻¹ * u₂ j, hu2_sum, hwt_ioo u₂ (fun j ↦ (hw₂_oo _).1) hu_sum_eq.symm, ?_⟩
    rw [Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ _ hu2_sum 0]
    simp only [q, Finset.weightedVSubOfPoint_apply, vsub_eq_sub, sub_zero, vadd_eq_add, add_zero]
    simp_rw [← smul_smul]
    rw [← Finset.smul_sum, ← hu_pt_eq]
  exact Set.disjoint_left.mp hdisj hq₁ hq₂

/-- Extending each simplex `σ` in a subdivision `S` of `slicePolytope m aIdx bIdx` (with
`bIdx ≠ []`) by adjoining `{stdVertex c | c ∈ cIdx}` produces a family of simplices whose
vertices lie in `negHalfspacePolytope β` and whose closed interiors (equivalently convex hulls
of vertices) cover `negHalfspacePolytope β` (`yaoyong.tex:334-337`). -/
theorem negHalfspacePolytope_eq_iUnion_extendSimplexList {m d : ℕ} {β : Fin m → ℝ}
    (hβ : ∀ i, β i = 1 ∨ β i = -1 ∨ β i = 0)
    (hb : ((List.finRange m).filter (fun i ↦ β i = -1)) ≠ [])
    {S : List (Affine.Simplex ℝ (Fin m → ℝ) d)}
    (hS : IsSimplicialSubdivision
      (slicePolytope m ((List.finRange m).filter (fun i ↦ β i = 1))
        ((List.finRange m).filter (fun i ↦ β i = -1))) S) :
    let S' := S.attach.map (fun ⟨σ, hσ⟩ ↦ extendSimplexWithZeroCoords β σ (hS.1 σ hσ))
    (∀ τ ∈ S', Set.range τ.points ⊆ negHalfspacePolytope β) ∧
      negHalfspacePolytope β = ⋃ τ ∈ S', τ.closedInterior := by
  set aIdx := (List.finRange m).filter (fun i ↦ β i = 1)
  set bIdx := (List.finRange m).filter (fun i ↦ β i = -1)
  set C₀ := stdVertex '' {i : Fin m | β i = 0}
  have hvalid := validSliceLists_of_sign_partition β hb
  have hS_nonempty : S ≠ [] := by
    intro hnil
    have hb_head : bIdx.head hb ∈ bIdx := List.head_mem hb
    have hmem : stdVertex (bIdx.head hb) ∈ slicePolytope m aIdx bIdx :=
      stdVertex_mem_slicePolytope hvalid.2.2.1 hb_head
    rw [hS.2.1, hnil] at hmem
    simp at hmem
  have hsub_slice : slicePolytope m aIdx bIdx ⊆ negHalfspacePolytope β := by
    rw [negHalfspacePolytope_eq_convexHull_zeroCoords hβ]
    exact Set.subset_union_right.trans (subset_convexHull ℝ _)
  have hsub_C₀ : C₀ ⊆ negHalfspacePolytope β := by
    rw [negHalfspacePolytope_eq_convexHull_zeroCoords hβ]
    exact Set.subset_union_left.trans (subset_convexHull ℝ _)
  have hvtx : ∀ τ ∈ S.attach.map (fun ⟨σ, hσ⟩ ↦ extendSimplexWithZeroCoords β σ (hS.1 σ hσ)),
      Set.range τ.points ⊆ negHalfspacePolytope β := by
    intro τ hτ
    rcases List.mem_map.mp hτ with ⟨⟨σ, hσ⟩, _, rfl⟩
    rw [extendSimplexWithZeroCoords_points_def, range_appendSimplexPoints]
    refine Set.union_subset ((hS.1 σ hσ).trans hsub_slice) ?_
    rintro y ⟨k, rfl⟩
    apply hsub_C₀
    refine ⟨((List.finRange m).filter (fun i ↦ β i = 0))[k], ?_, rfl⟩
    have hk := List.getElem_mem k.2
    simpa using (List.mem_filter.mp hk).2
  refine ⟨hvtx, Set.Subset.antisymm ?_ ?_⟩
  · intro y hy
    rcases hy with ⟨hy_simp, hβy⟩
    obtain ⟨hy_nn, hy_sum⟩ := hy_simp
    let Cfin : Finset (Fin m) := Finset.univ.filter (fun i ↦ β i = 0)
    let s₀ : ℝ := ∑ c ∈ Cfin, y c
    let s₁ : ℝ := ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ β i = 0), y i
    have hs_sum : s₀ + s₁ = 1 := by
      dsimp [s₀, s₁, Cfin]
      rw [Finset.sum_filter_add_sum_filter_not, hy_sum]
    have hs₁_nn : 0 ≤ s₁ := Finset.sum_nonneg fun i _ ↦ hy_nn i
    by_cases hs₁0 : s₁ = 0
    · obtain ⟨σ₀, hσ₀⟩ := List.exists_mem_of_ne_nil S hS_nonempty
      simp only [Set.mem_iUnion, exists_prop, List.mem_map, List.mem_attach, true_and,
        Subtype.exists]
      refine ⟨extendSimplexWithZeroCoords β σ₀ (hS.1 σ₀ hσ₀), ⟨σ₀, hσ₀, rfl⟩, ?_⟩
      rw [convexHull_extendSimplex_eq]
      have hy_out : ∀ i : Fin m, β i ≠ 0 → y i = 0 := by
        intro i hi
        have hsum0 : ∑ j ∈ Finset.univ.filter (fun j ↦ ¬ β j = 0), y j = 0 := hs₁0
        rw [Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ hy_nn j)] at hsum0
        exact hsum0 i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
      have hy_eq : y = ∑ c ∈ Cfin, y c • stdVertex c := by
        ext k
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, stdVertex_apply]
        by_cases hk : β k = 0
        · have hkC : k ∈ Cfin := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
          simp [hkC]
        · have hkC : k ∉ Cfin := by simp [Cfin, hk]
          simp [hkC, hy_out k hk]
      have hs₀1 : s₀ = 1 := by linarith
      rw [hy_eq]
      refine (convex_convexHull ℝ (C₀ ∪ Set.range σ₀.points)).sum_mem
        (fun c _ ↦ hy_nn c) hs₀1 fun c hc ↦ ?_
      apply subset_convexHull ℝ (C₀ ∪ Set.range σ₀.points)
      left
      exact ⟨c, (Finset.mem_filter.mp hc).2, rfl⟩
    · have hs₁_pos : 0 < s₁ := lt_of_le_of_ne hs₁_nn (Ne.symm hs₁0)
      let z : Fin m → ℝ := fun i ↦ if β i = 0 then 0 else s₁⁻¹ * y i
      have hz_mem : z ∈ slicePolytope m aIdx bIdx := by
        refine ⟨?_, ?_, ?_⟩
        · refine ⟨fun i ↦ ?_, ?_⟩
          · dsimp [z]
            split_ifs
            · exact le_rfl
            · exact mul_nonneg (inv_nonneg.mpr hs₁_pos.le) (hy_nn i)
          · have hsumz : ∑ i : Fin m, z i =
                ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ β i = 0), s₁⁻¹ * y i := by
              simp only [z, Finset.sum_filter]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              split_ifs <;> rfl
            rw [hsumz, ← Finset.mul_sum]
            exact inv_mul_cancel₀ hs₁_pos.ne'
        · rw [← dotProduct_sign_eq_sub hβ z]
          have hβz : β ⬝ᵥ z = s₁⁻¹ * (β ⬝ᵥ y) := by
            simp only [dotProduct, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            dsimp [z]
            split_ifs with h0
            · simp [h0]
            · ring
          rw [hβz]
          exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hs₁_pos.le) hβy
        · intro k hka hkb
          have hk1 : β k ≠ 1 := fun h1 ↦
            hka (List.mem_filter.mpr ⟨List.mem_finRange k, by simp [h1]⟩)
          have hkm1 : β k ≠ -1 := fun hm1 ↦
            hkb (List.mem_filter.mpr ⟨List.mem_finRange k, by simp [hm1]⟩)
          rcases hβ k with h1 | hm1 | h0
          · exact absurd h1 hk1
          · exact absurd hm1 hkm1
          · simp [z, h0]
      rw [hS.2.1] at hz_mem
      simp only [Set.mem_iUnion, exists_prop] at hz_mem
      rcases hz_mem with ⟨σ, hσ, hzσ⟩
      simp only [Set.mem_iUnion, exists_prop, List.mem_map, List.mem_attach, true_and,
        Subtype.exists]
      refine ⟨extendSimplexWithZeroCoords β σ (hS.1 σ hσ), ⟨σ, hσ, rfl⟩, ?_⟩
      rw [convexHull_extendSimplex_eq]
      have hz_hull : z ∈ convexHull ℝ (C₀ ∪ Set.range σ.points) := by
        rw [← Affine.Simplex.convexHull_eq_closedInterior] at hzσ
        exact convexHull_mono Set.subset_union_right hzσ
      have hy_comb : y = s₁ • z + ∑ c ∈ Cfin, y c • stdVertex c := by
        ext k
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, stdVertex_apply]
        by_cases hk : β k = 0
        · have hkC : k ∈ Cfin := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
          simp [z, hk, hkC]
        · have hkC : k ∉ Cfin := by simp [Cfin, hk]
          simp [z, hk, hkC, hs₁_pos.ne']
      let w : Option Cfin → ℝ := fun u ↦ match u with
        | none => s₁
        | some c => y c.1
      let p : Option Cfin → (Fin m → ℝ) := fun u ↦ match u with
        | none => z
        | some c => stdVertex c.1
      have hw_nn : ∀ u ∈ (Finset.univ : Finset (Option Cfin)), 0 ≤ w u := by
        rintro (none | c) _
        · exact hs₁_pos.le
        · exact hy_nn c.1
      have hw_sum : ∑ u : Option Cfin, w u = 1 := by
        rw [Fintype.sum_option, Finset.sum_coe_sort Cfin y]
        linarith
      have hp_mem : ∀ u ∈ (Finset.univ : Finset (Option Cfin)),
          p u ∈ convexHull ℝ (C₀ ∪ Set.range σ.points) := by
        rintro (none | c) _
        · exact hz_hull
        · exact subset_convexHull ℝ (C₀ ∪ Set.range σ.points)
            (Or.inl ⟨c.1, (Finset.mem_filter.mp c.2).2, rfl⟩)
      have hy_eq_sum : y = ∑ u : Option Cfin, w u • p u := by
        rw [Fintype.sum_option, hy_comb]
        congr 1
        exact (Finset.sum_coe_sort Cfin (fun c ↦ y c • stdVertex c)).symm
      rw [hy_eq_sum]
      exact (convex_convexHull ℝ (C₀ ∪ Set.range σ.points)).sum_mem hw_nn hw_sum hp_mem
  · simp only [Set.iUnion_subset_iff]
    intro τ hτ
    rw [← Affine.Simplex.convexHull_eq_closedInterior]
    exact convexHull_min (hvtx τ hτ) (convex_negHalfspacePolytope β)

/-- When `d ≥ 1` (`[NeZero d]`), extending each `d`-simplex in a simplicial subdivision `S` of
`slicePolytope m aIdx bIdx` (with `bIdx ≠ []`) by adjoining `{stdVertex c | c ∈ cIdx}` yields
a simplicial subdivision of `negHalfspacePolytope β` (`yaoyong.tex:334-337`). -/
theorem isSimplicialSubdivision_extendSimplexList {m d : ℕ} [NeZero d] {β : Fin m → ℝ}
    (hβ : ∀ i, β i = 1 ∨ β i = -1 ∨ β i = 0)
    (hb : ((List.finRange m).filter (fun i ↦ β i = -1)) ≠ [])
    {S : List (Affine.Simplex ℝ (Fin m → ℝ) d)}
    (hS : IsSimplicialSubdivision
      (slicePolytope m ((List.finRange m).filter (fun i ↦ β i = 1))
        ((List.finRange m).filter (fun i ↦ β i = -1))) S) :
    IsSimplicialSubdivision (negHalfspacePolytope β)
      (S.attach.map (fun ⟨σ, hσ⟩ ↦ extendSimplexWithZeroCoords β σ (hS.1 σ hσ))) := by
  obtain ⟨hvtx, hcov⟩ := negHalfspacePolytope_eq_iUnion_extendSimplexList hβ hb hS
  refine ⟨hvtx, hcov, ?_⟩
  rw [List.pairwise_map]
  have hattach : S.attach.Pairwise (fun a b ↦ Disjoint a.1.interior b.1.interior) := by
    rw [← List.pairwise_map]
    have hmap : S.attach.map (fun x ↦ x.1.interior) = S.map Affine.Simplex.interior := by
      simp
    rw [hmap, List.pairwise_map]
    exact hS.2.2
  exact hattach.imp fun hdisj ↦ extendSimplex_interior_disjoint β _ _ hdisj

end SignSliceDecomposition

end Papers.arxiv_1011_2039
