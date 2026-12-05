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

public import Papers.arxiv_1011_2039.Reduction
public import Papers.arxiv_1011_2039.Subdivision
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The `Proj` Operator, `COPOMATRIX` Algorithm, and Complexity Bound

Formalization of Section 3 of Jia Xu and Yong Yao's paper
(`yaoyong.tex`, lines 696–809):

1. **Projection operator `Proj(A)` (`yaoyong.tex:726-736`)**:
   - `projMatrices A` produces `[trailingSubmatrix Â]` when `β = signVec (offDiagCol A)` has no
     `-1` entry, and `trailingSubmatrix Â :: [W₁ᵀ B W₁, …, Wₚᵀ B Wₚ]` otherwise, where
     `W₁, …, Wₚ` are the vertex matrices of the simplicial subdivision of `T̂⁻` induced by
     `vmatrixSimplices` and `extendSimplexWithZeroCoords`.
   - `isHermitian_of_mem_projMatrices`, `isCopositive_iff_projMatrices`, and
     `isStrictlyCopositive_iff_projMatrices` establish symmetry preservation and exact reduction
     of (strict) copositivity of `A` to `projMatrices A`.
2. **Algorithm 2 (`COPOMATRIX`, `yaoyong.tex:740-773`)**:
   - Recursive decision procedures `copomatrixDecide` and `strictCopomatrixDecide`, proved sound
     and complete in `copomatrixDecide_eq_true_iff_isCopositive` and
     `strictCopomatrixDecide_eq_true_iff_isStrictlyCopositive`.
   - Breadth-first frontier algorithm `copomatrixFrontierLoop` / `copomatrixBFS` modeling steps
     C1 and C21–C23, proved sound and complete in `copomatrixBFS_eq_true_iff_isCopositive`.
3. **Worst-case complexity bound (`yaoyong.tex:774-798`)**:
   - `worstCaseBranching m = Nat.choose m (m / 2) + 1`,
     `worstCaseSubproblems n = ∏ m ∈ Finset.Icc 2 (n - 2), worstCaseBranching m`,
     `projMatrices_length_le`, `copomatrixFrontier_level_card_le`, and
     `worstCaseSubproblems_le_two_pow`.
4. **Non-vacuity witnesses**:
   - Concrete `Fin 3` symmetric non-PSD copositive matrix `copositiveFin3Witness` and
     non-copositive matrix `nonCopositiveFin3Witness` verified via `copomatrixDecide` and
     `copomatrixBFS`.

## Main declarations

- `Papers.arxiv_1011_2039.projMatrices`,
  `Papers.arxiv_1011_2039.isHermitian_of_mem_projMatrices`,
  `Papers.arxiv_1011_2039.isCopositive_iff_projMatrices`,
  `Papers.arxiv_1011_2039.isStrictlyCopositive_iff_projMatrices`.
- `Papers.arxiv_1011_2039.copomatrixDecide`,
  `Papers.arxiv_1011_2039.copomatrixDecide_eq_true_iff_isCopositive`,
  `Papers.arxiv_1011_2039.strictCopomatrixDecide`,
  `Papers.arxiv_1011_2039.strictCopomatrixDecide_eq_true_iff_isStrictlyCopositive`.
- `Papers.arxiv_1011_2039.copomatrixFrontierStep`,
  `Papers.arxiv_1011_2039.copomatrixFrontierLoop`,
  `Papers.arxiv_1011_2039.copomatrixBFS`,
  `Papers.arxiv_1011_2039.copomatrixBFS_eq_true_iff_isCopositive`.
- `Papers.arxiv_1011_2039.worstCaseBranching`,
  `Papers.arxiv_1011_2039.worstCaseSubproblems`,
  `Papers.arxiv_1011_2039.projMatrices_length_le`,
  `Papers.arxiv_1011_2039.copomatrixFrontierAt`,
  `Papers.arxiv_1011_2039.copomatrixFrontier_level_card_le`,
  `Papers.arxiv_1011_2039.worstCaseSubproblems_le_two_pow`.
- `Papers.arxiv_1011_2039.copositiveFin3Witness`,
  `Papers.arxiv_1011_2039.nonCopositiveFin3Witness`.

## Source correspondence

Corresponds to `yaoyong.tex`, Section 3 (`yaoyong.tex:696-809`):
- `yaoyong.tex:726-736`: `projMatrices`, `isHermitian_of_mem_projMatrices`,
  `isCopositive_iff_projMatrices`, `isStrictlyCopositive_iff_projMatrices`.
- `yaoyong.tex:740-773` (Algorithm 2, `COPOMATRIX`): `copomatrixDecide`,
  `copomatrixDecide_eq_true_iff_isCopositive`, `strictCopomatrixDecide`,
  `strictCopomatrixDecide_eq_true_iff_isStrictlyCopositive`, `copomatrixFrontierStep`,
  `copomatrixFrontierLoop`, `copomatrixBFS`, `copomatrixBFS_eq_true_iff_isCopositive`.
- `yaoyong.tex:774-798`: `worstCaseBranching`, `worstCaseSubproblems`, `projMatrices_length_le`,
  `copomatrixFrontierAt`, `copomatrixFrontier_level_card_le`, `worstCaseSubproblems_le_two_pow`.
-/

@[expose] public section

noncomputable section

open scoped Matrix

namespace Papers.arxiv_1011_2039

/-! ### Helper lemmas for sign-partition counts and matrix reindexing -/

section Helpers

private theorem filter_sign_list_lengths_eq {m : ℕ} (β : Fin m → ℝ)
    (hβ : ∀ i, β i = 1 ∨ β i = -1 ∨ β i = 0) (l : List (Fin m)) :
    (l.filter (fun i ↦ β i = 1)).length +
      (l.filter (fun i ↦ β i = -1)).length +
      (l.filter (fun i ↦ β i = 0)).length = l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.filter_cons, List.length_cons]
    rcases hβ x with h1 | hm1 | h0
    · have h1' : decide (β x = 1) = true := decide_eq_true h1
      have hm1' : decide (β x = -1) = false := decide_eq_false (by linarith)
      have h0' : decide (β x = 0) = false := decide_eq_false (by linarith)
      simp only [List.length_cons, h1', hm1', h0', ↓reduceIte, Bool.false_eq_true]
      omega
    · have h1' : decide (β x = 1) = false := decide_eq_false (by linarith)
      have hm1' : decide (β x = -1) = true := decide_eq_true hm1
      have h0' : decide (β x = 0) = false := decide_eq_false (by linarith)
      simp only [List.length_cons, h1', hm1', h0', ↓reduceIte, Bool.false_eq_true]
      omega
    · have h1' : decide (β x = 1) = false := decide_eq_false (by linarith)
      have hm1' : decide (β x = -1) = false := decide_eq_false (by linarith)
      have h0' : decide (β x = 0) = true := decide_eq_true h0
      simp only [List.length_cons, h1', hm1', h0', ↓reduceIte, Bool.false_eq_true]
      omega

private theorem sign_partition_total_length {m : ℕ} {β : Fin m → ℝ}
    (hβ : ∀ i, β i = 1 ∨ β i = -1 ∨ β i = 0) :
    ((List.finRange m).filter (fun i ↦ β i = 1)).length +
      ((List.finRange m).filter (fun i ↦ β i = -1)).length +
      ((List.finRange m).filter (fun i ↦ β i = 0)).length = m := by
  simpa using filter_sign_list_lengths_eq β hβ (List.finRange m)

/-- Dimension identity `((s + t - 1) + r) + 1 = n + 1` for the sign-partition lists of
`offDiagCol A` when the `-1` index list is nonempty. -/
theorem projMatrices_dim_eq {n : ℕ} (A : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ)
    (hb : ((List.finRange (n + 1)).filter (fun i ↦ signVec (offDiagCol A) i = -1)) ≠ []) :
    ((((List.finRange (n + 1)).filter (fun i ↦ signVec (offDiagCol A) i = 1)).length +
        ((List.finRange (n + 1)).filter (fun i ↦ signVec (offDiagCol A) i = -1)).length - 1) +
      ((List.finRange (n + 1)).filter (fun i ↦ signVec (offDiagCol A) i = 0)).length) + 1 =
      n + 1 := by
  have htot := sign_partition_total_length (signVec_mem_trichotomy (offDiagCol A))
  have hb_pos : 1 ≤ ((List.finRange (n + 1)).filter
      (fun i ↦ signVec (offDiagCol A) i = -1)).length :=
    List.length_pos_of_ne_nil hb
  omega

private theorem isHermitian_reindex_self {m n : ℕ} (e : Fin m ≃ Fin n)
    {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.IsHermitian) :
    (Matrix.reindex e e M).IsHermitian := by
  ext i j
  simpa [Matrix.reindex_apply, Matrix.conjTranspose_apply] using
    congr_fun (congr_fun hM (e.symm i)) (e.symm j)

private theorem isHermitian_transpose_mul_self {m d : ℕ}
    {B : Matrix (Fin m) (Fin m) ℝ} (hB : B.IsHermitian) (W : Matrix (Fin m) (Fin d) ℝ) :
    (Wᵀ * B * W).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.mul_apply, Matrix.transpose_apply]
  have hB' : ∀ r c : Fin m, B r c = B c r := fun r c ↦ by
    simpa [Matrix.conjTranspose_apply] using (congr_fun (congr_fun hB r) c).symm
  calc
    ∑ k : Fin m, (∑ l : Fin m, W l j * B l k) * W k i
      = ∑ k : Fin m, ∑ l : Fin m, W k i * B k l * W l j := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [hB' l k]
        ring
    _ = ∑ l : Fin m, ∑ k : Fin m, W k i * B k l * W l j := Finset.sum_comm
    _ = ∑ l : Fin m, (∑ k : Fin m, W k i * B k l) * W l j := by
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [Finset.sum_mul]

private theorem dotProduct_reindex_mulVec {m n : ℕ} (e : Fin m ≃ Fin n)
    (M : Matrix (Fin m) (Fin m) ℝ) (y : Fin n → ℝ) :
    y ⬝ᵥ ((Matrix.reindex e e M) *ᵥ y) = (y ∘ e) ⬝ᵥ (M *ᵥ (y ∘ e)) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.reindex_apply, Function.comp_apply]
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Equiv.sum_comp e]
  simp

private theorem isCopositive_reindex_iff {m n : ℕ} (e : Fin m ≃ Fin n)
    (M : Matrix (Fin m) (Fin m) ℝ) :
    IsCopositive (Matrix.reindex e e M) ↔ IsCopositive M := by
  constructor
  · intro hM x hx
    have hq := hM (x ∘ e.symm) fun j ↦ hx (e.symm j)
    rw [dotProduct_reindex_mulVec] at hq
    have hcomp : (x ∘ e.symm) ∘ e = x := by
      ext i
      simp
    rwa [hcomp] at hq
  · intro hM y hy
    rw [dotProduct_reindex_mulVec]
    exact hM (y ∘ e) fun i ↦ hy (e i)

private theorem isStrictlyCopositive_reindex_iff {m n : ℕ} (e : Fin m ≃ Fin n)
    (M : Matrix (Fin m) (Fin m) ℝ) :
    IsStrictlyCopositive (Matrix.reindex e e M) ↔ IsStrictlyCopositive M := by
  constructor
  · intro hM x hx hx0
    have hx' : x ∘ e.symm ≠ 0 := by
      intro h0
      apply hx0
      ext i
      simpa using congr_fun h0 (e i)
    have hq := hM (x ∘ e.symm) (fun j ↦ hx (e.symm j)) hx'
    rw [dotProduct_reindex_mulVec] at hq
    have hcomp : (x ∘ e.symm) ∘ e = x := by
      ext i
      simp
    rwa [hcomp] at hq
  · intro hM y hy hy0
    have hy' : y ∘ e ≠ 0 := by
      intro h0
      apply hy0
      ext j
      simpa using congr_fun h0 (e.symm j)
    rw [dotProduct_reindex_mulVec]
    exact hM (y ∘ e) (fun i ↦ hy (e i)) hy'

end Helpers

/-! ### Projection operator `Proj(A)` (`yaoyong.tex:726-736`) -/

section Projection

/-- The projection set `Proj(A)` of a real `(n + 2) × (n + 2)` matrix `A` (`yaoyong.tex:726-736`):
- `[trailingSubmatrix Â]` when `β = signVec (offDiagCol A)` has no `-1` entry;
- `trailingSubmatrix Â :: [W₁ᵀ B W₁, …, Wₚᵀ B Wₚ]` otherwise, where `Â = normalizedBlockMat A`,
  `B = schurComplementMat Â`, and `W₁, …, Wₚ` are the vertex matrices of the simplicial
  subdivision of `T̂⁻ = negHalfspacePolytope β`. -/
def projMatrices {n : ℕ} (A : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ) :
    List (Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :=
  let Â := normalizedBlockMat A
  let β := signVec (offDiagCol A)
  let aIdx := (List.finRange (n + 1)).filter (fun i ↦ β i = 1)
  let bIdx := (List.finRange (n + 1)).filter (fun i ↦ β i = -1)
  if hb : bIdx = [] then
    [trailingSubmatrix Â]
  else
    let S₀ := vmatrixSimplices aIdx bIdx (validSliceLists_of_sign_partition β hb)
    let S' := S₀.attach.map fun ⟨σ, hσ⟩ ↦
      extendSimplexWithZeroCoords β σ ((isSimplicialSubdivision_vmatrixSimplices _).1 σ hσ)
    let hd : ((aIdx.length + bIdx.length - 1) +
        ((List.finRange (n + 1)).filter (fun i ↦ β i = 0)).length) + 1 = n + 1 :=
      projMatrices_dim_eq A hb
    trailingSubmatrix Â :: S'.map fun τ ↦
      Matrix.reindex (finCongr hd) (finCongr hd)
        ((simplexVertexMat τ)ᵀ * schurComplementMat Â * simplexVertexMat τ)

/-- `projMatrices A` preserves symmetry (`IsHermitian`). -/
theorem isHermitian_of_mem_projMatrices {n : ℕ}
    {A : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ} (hA : A.IsHermitian) :
    ∀ K ∈ projMatrices A, K.IsHermitian := by
  have hÂ : (normalizedBlockMat A).IsHermitian := isHermitian_normalizedBlockMat hA
  dsimp only [projMatrices]
  split_ifs with hb
  · intro K hK
    rw [List.mem_singleton] at hK
    rw [hK]
    exact isHermitian_trailingSubmatrix hÂ
  · intro K hK
    simp only [List.mem_cons, List.mem_map] at hK
    rcases hK with rfl | ⟨τ, _, rfl⟩
    · exact isHermitian_trailingSubmatrix hÂ
    · exact isHermitian_reindex_self _
        (isHermitian_transpose_mul_self (isHermitian_schurComplementMat hÂ) (simplexVertexMat τ))

/-- Reduction of copositivity across `projMatrices A` (`yaoyong.tex:726-736`, Lemma 1.1). -/
theorem isCopositive_iff_projMatrices {n : ℕ}
    {A : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ} (hA : A.IsHermitian) (htl : 0 ≤ topLeft A) :
    IsCopositive A ↔ ∀ K ∈ projMatrices A, IsCopositive K := by
  rw [← isCopositive_normalizedBlockMat_iff A]
  set Â := normalizedBlockMat A
  have hÂ : Â.IsHermitian := isHermitian_normalizedBlockMat hA
  have htlÂ : 0 ≤ topLeft Â := by simpa [Â] using htl
  set β := signVec (offDiagCol A)
  set aIdx := (List.finRange (n + 1)).filter (fun i ↦ β i = 1)
  set bIdx := (List.finRange (n + 1)).filter (fun i ↦ β i = -1)
  dsimp only [projMatrices]
  split_ifs with hb
  · have hα_nn : ∀ i : Fin (n + 1), 0 ≤ offDiagCol Â i := by
      intro i
      rw [offDiagCol_normalizedBlockMat]
      change 0 ≤ β i
      have hnot_m1 : β i ≠ -1 := by
        intro hm1
        have hmem : i ∈ bIdx := List.mem_filter.mpr ⟨List.mem_finRange i, by simp [hm1]⟩
        dsimp only [bIdx] at hmem
        rw [hb] at hmem
        simp at hmem
      rcases signVec_mem_trichotomy (offDiagCol A) i with h1 | hm1 | h0
      · linarith
      · exact absurd hm1 hnot_m1
      · linarith
    rw [isCopositive_iff_of_nonneg_offDiag hÂ hα_nn]
    simp only [htlÂ, true_and, List.mem_singleton, forall_eq]
    rfl
  · set S₀ := vmatrixSimplices aIdx bIdx (validSliceLists_of_sign_partition β hb)
    set S' := S₀.attach.map fun ⟨σ, hσ⟩ ↦
      extendSimplexWithZeroCoords β σ ((isSimplicialSubdivision_vmatrixSimplices _).1 σ hσ)
    have hsub₀ :=
      isSimplicialSubdivision_vmatrixSimplices (validSliceLists_of_sign_partition β hb)
    obtain ⟨hvtx, hcov⟩ := negHalfspacePolytope_eq_iUnion_extendSimplexList
      (signVec_mem_trichotomy (offDiagCol A)) hb hsub₀
    have hW_mem : ∀ W ∈ S'.map simplexVertexMat,
        ∀ j, (fun i ↦ W i j) ∈ negHalfspacePolytope (offDiagCol Â) := by
      intro W hW j
      rcases List.mem_map.mp hW with ⟨τ, hτ, rfl⟩
      rw [offDiagCol_normalizedBlockMat]
      exact hvtx τ hτ ⟨j, rfl⟩
    have hW_cov : negHalfspacePolytope (offDiagCol Â) ⊆
        ⋃ W ∈ S'.map simplexVertexMat,
          convexHull ℝ (Set.range (fun j ↦ fun i ↦ W i j)) := by
      intro y hy
      rw [offDiagCol_normalizedBlockMat, hcov] at hy
      simp only [Set.mem_iUnion, exists_prop] at hy ⊢
      rcases hy with ⟨τ, hτ, hyτ⟩
      refine ⟨simplexVertexMat τ, List.mem_map.mpr ⟨τ, hτ, rfl⟩, ?_⟩
      have hrange : (fun j ↦ fun i ↦ simplexVertexMat τ i j) = τ.points := by
        ext j i
        rfl
      rw [hrange, Affine.Simplex.convexHull_eq_closedInterior]
      exact hyτ
    rw [lemma_1_1_copositive hÂ (S'.map simplexVertexMat) hW_mem hW_cov]
    simp only [htlÂ, true_and, List.mem_map, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂, List.mem_cons, forall_eq_or_imp, isCopositive_reindex_iff]
    rfl

/-- Reduction of strict copositivity across `projMatrices A` (`yaoyong.tex:726-736, 769-770`). -/
theorem isStrictlyCopositive_iff_projMatrices {n : ℕ}
    {A : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ} (hA : A.IsHermitian) (htl : 0 < topLeft A) :
    IsStrictlyCopositive A ↔ ∀ K ∈ projMatrices A, IsStrictlyCopositive K := by
  rw [← isStrictlyCopositive_normalizedBlockMat_iff A]
  set Â := normalizedBlockMat A
  have hÂ : Â.IsHermitian := isHermitian_normalizedBlockMat hA
  have htlÂ : 0 < topLeft Â := by simpa [Â] using htl
  set β := signVec (offDiagCol A)
  set aIdx := (List.finRange (n + 1)).filter (fun i ↦ β i = 1)
  set bIdx := (List.finRange (n + 1)).filter (fun i ↦ β i = -1)
  dsimp only [projMatrices]
  split_ifs with hb
  · have hα_nn : ∀ i : Fin (n + 1), 0 ≤ offDiagCol Â i := by
      intro i
      rw [offDiagCol_normalizedBlockMat]
      change 0 ≤ β i
      have hnot_m1 : β i ≠ -1 := by
        intro hm1
        have hmem : i ∈ bIdx := List.mem_filter.mpr ⟨List.mem_finRange i, by simp [hm1]⟩
        dsimp only [bIdx] at hmem
        rw [hb] at hmem
        simp at hmem
      rcases signVec_mem_trichotomy (offDiagCol A) i with h1 | hm1 | h0
      · linarith
      · exact absurd hm1 hnot_m1
      · linarith
    rw [isStrictlyCopositive_iff_of_nonneg_offDiag hÂ hα_nn]
    simp only [htlÂ, true_and, List.mem_singleton, forall_eq]
    rfl
  · set S₀ := vmatrixSimplices aIdx bIdx (validSliceLists_of_sign_partition β hb)
    set S' := S₀.attach.map fun ⟨σ, hσ⟩ ↦
      extendSimplexWithZeroCoords β σ ((isSimplicialSubdivision_vmatrixSimplices _).1 σ hσ)
    have hsub₀ :=
      isSimplicialSubdivision_vmatrixSimplices (validSliceLists_of_sign_partition β hb)
    obtain ⟨hvtx, hcov⟩ := negHalfspacePolytope_eq_iUnion_extendSimplexList
      (signVec_mem_trichotomy (offDiagCol A)) hb hsub₀
    have hW_mem : ∀ W ∈ S'.map simplexVertexMat,
        ∀ j, (fun i ↦ W i j) ∈ negHalfspacePolytope (offDiagCol Â) := by
      intro W hW j
      rcases List.mem_map.mp hW with ⟨τ, hτ, rfl⟩
      rw [offDiagCol_normalizedBlockMat]
      exact hvtx τ hτ ⟨j, rfl⟩
    have hW_cov : negHalfspacePolytope (offDiagCol Â) ⊆
        ⋃ W ∈ S'.map simplexVertexMat,
          convexHull ℝ (Set.range (fun j ↦ fun i ↦ W i j)) := by
      intro y hy
      rw [offDiagCol_normalizedBlockMat, hcov] at hy
      simp only [Set.mem_iUnion, exists_prop] at hy ⊢
      rcases hy with ⟨τ, hτ, hyτ⟩
      refine ⟨simplexVertexMat τ, List.mem_map.mpr ⟨τ, hτ, rfl⟩, ?_⟩
      have hrange : (fun j ↦ fun i ↦ simplexVertexMat τ i j) = τ.points := by
        ext j i
        rfl
      rw [hrange, Affine.Simplex.convexHull_eq_closedInterior]
      exact hyτ
    rw [lemma_1_1_strictlyCopositive hÂ (S'.map simplexVertexMat) hW_mem hW_cov]
    simp only [htlÂ, true_and, List.mem_map, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂, List.mem_cons, forall_eq_or_imp,
      isStrictlyCopositive_reindex_iff]
    rfl

end Projection

/-! ### Algorithm 2 (`COPOMATRIX`): recursive and breadth-first formulations -/

section Algorithm2

/-- Constructive boolean check that every entry of a real `n × n` matrix is nonnegative. -/
def isEntrywiseNonneg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Bool :=
  (List.finRange n).all fun i ↦ (List.finRange n).all fun j ↦ decide (0 ≤ A i j)

/-- Characterization of `isEntrywiseNonneg`. -/
@[simp]
theorem isEntrywiseNonneg_eq_true_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    isEntrywiseNonneg A = true ↔ ∀ i j, 0 ≤ A i j := by
  simp [isEntrywiseNonneg]

/-- Constructive boolean check that every entry of a real `n × n` matrix is strictly positive. -/
def isEntrywisePos {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Bool :=
  (List.finRange n).all fun i ↦ (List.finRange n).all fun j ↦ decide (0 < A i j)

/-- Characterization of `isEntrywisePos`. -/
@[simp]
theorem isEntrywisePos_eq_true_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    isEntrywisePos A = true ↔ ∀ i j, 0 < A i j := by
  simp [isEntrywisePos]

/-- Recursive decision procedure for copositivity of a real symmetric `n × n` matrix via
successive `Proj` reductions and entrywise nonnegativity pruning (`yaoyong.tex:740-765`). -/
def copomatrixDecide : {n : ℕ} → Matrix (Fin n) (Fin n) ℝ → Bool
  | 0, _ => true
  | 1, A => decide (0 ≤ A 0 0)
  | _ + 2, A =>
    if isEntrywiseNonneg A then true
    else if decide (topLeft A < 0) then false
    else (projMatrices A).all copomatrixDecide

private theorem isCopositive_fin_one_iff (A : Matrix (Fin 1) (Fin 1) ℝ) :
    IsCopositive A ↔ 0 ≤ A 0 0 := by
  constructor
  · intro hA
    have hq := hA (fun _ ↦ 1) (fun _ ↦ zero_le_one)
    simpa [dotProduct, Matrix.mulVec] using hq
  · intro h0 x hx
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one]
    exact mul_nonneg (hx 0) (mul_nonneg h0 (hx 0))

private theorem not_isCopositive_of_topLeft_lt_zero {n : ℕ}
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (htl : topLeft A < 0) :
    ¬ IsCopositive A := by
  intro hA
  have hq := hA (stdVertex 0) (stdVertex_nonneg 0)
  have heval : (stdVertex (0 : Fin (n + 1))) ⬝ᵥ (A *ᵥ stdVertex 0) = topLeft A := by
    simp [dotProduct, Matrix.mulVec, stdVertex_apply, topLeft_def]
  linarith

/-- Soundness and completeness of `copomatrixDecide` on real symmetric matrices. -/
theorem copomatrixDecide_eq_true_iff_isCopositive :
    ∀ {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ},
      A.IsHermitian → (copomatrixDecide A = true ↔ IsCopositive A)
  | 0, A, _ => by
    simp only [copomatrixDecide, true_iff]
    intro x _
    simp [dotProduct]
  | 1, A, _ => by
    simp only [copomatrixDecide, decide_eq_true_eq]
    exact (isCopositive_fin_one_iff A).symm
  | n + 2, A, hA => by
    simp only [copomatrixDecide]
    split_ifs with hnn htl
    · rw [isEntrywiseNonneg_eq_true_iff] at hnn
      exact iff_of_true rfl (isCopositive_of_nonneg_entries hnn)
    · rw [decide_eq_true_eq] at htl
      exact iff_of_false id (not_isCopositive_of_topLeft_lt_zero htl)
    · rw [decide_eq_true_eq, not_lt] at htl
      rw [List.all_eq_true, isCopositive_iff_projMatrices hA htl]
      refine ⟨fun h K hK ↦ (copomatrixDecide_eq_true_iff_isCopositive
        (isHermitian_of_mem_projMatrices hA K hK)).mp (h K hK),
        fun h K hK ↦ (copomatrixDecide_eq_true_iff_isCopositive
        (isHermitian_of_mem_projMatrices hA K hK)).mpr (h K hK)⟩

/-- Recursive decision procedure for strict copositivity of a real symmetric `n × n` matrix
(`yaoyong.tex:769-770`). -/
def strictCopomatrixDecide : {n : ℕ} → Matrix (Fin n) (Fin n) ℝ → Bool
  | 0, _ => true
  | 1, A => decide (0 < A 0 0)
  | _ + 2, A =>
    if isEntrywisePos A then true
    else if decide (topLeft A ≤ 0) then false
    else (projMatrices A).all strictCopomatrixDecide

private theorem isStrictlyCopositive_fin_one_iff (A : Matrix (Fin 1) (Fin 1) ℝ) :
    IsStrictlyCopositive A ↔ 0 < A 0 0 := by
  constructor
  · intro hA
    have hne : (fun _ : Fin 1 ↦ (1 : ℝ)) ≠ 0 := by
      intro h0
      have := congr_fun h0 0
      simp at this
    have hq := hA (fun _ ↦ 1) (fun _ ↦ zero_le_one) hne
    simpa [dotProduct, Matrix.mulVec] using hq
  · intro h0 x hx hx0
    have hx0' : x 0 ≠ 0 := fun h ↦ hx0 (funext fun i ↦ by fin_cases i; exact h)
    have hpos : 0 < x 0 := lt_of_le_of_ne (hx 0) (Ne.symm hx0')
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one]
    exact mul_pos hpos (mul_pos h0 hpos)

private theorem not_isStrictlyCopositive_of_topLeft_le_zero {n : ℕ}
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (htl : topLeft A ≤ 0) :
    ¬ IsStrictlyCopositive A := by
  intro hA
  have hne : (stdVertex (0 : Fin (n + 1))) ≠ 0 := by
    intro h0
    have := congr_fun h0 0
    simp at this
  have hq := hA (stdVertex 0) (stdVertex_nonneg 0) hne
  have heval : (stdVertex (0 : Fin (n + 1))) ⬝ᵥ (A *ᵥ stdVertex 0) = topLeft A := by
    simp [dotProduct, Matrix.mulVec, stdVertex_apply, topLeft_def]
  linarith

/-- Soundness and completeness of `strictCopomatrixDecide` on real symmetric matrices. -/
theorem strictCopomatrixDecide_eq_true_iff_isStrictlyCopositive :
    ∀ {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ},
      A.IsHermitian → (strictCopomatrixDecide A = true ↔ IsStrictlyCopositive A)
  | 0, A, _ => by
    simp only [strictCopomatrixDecide, true_iff]
    intro x _ hx0
    exfalso
    apply hx0
    ext i
    exact Fin.elim0 i
  | 1, A, _ => by
    simp only [strictCopomatrixDecide, decide_eq_true_eq]
    exact (isStrictlyCopositive_fin_one_iff A).symm
  | n + 2, A, hA => by
    simp only [strictCopomatrixDecide]
    split_ifs with hpos htl
    · rw [isEntrywisePos_eq_true_iff] at hpos
      exact iff_of_true rfl (isStrictlyCopositive_of_pos_entries hpos)
    · rw [decide_eq_true_eq] at htl
      exact iff_of_false id (not_isStrictlyCopositive_of_topLeft_le_zero htl)
    · rw [decide_eq_true_eq, not_le] at htl
      rw [List.all_eq_true, isStrictlyCopositive_iff_projMatrices hA htl]
      refine ⟨fun h K hK ↦ (strictCopomatrixDecide_eq_true_iff_isStrictlyCopositive
        (isHermitian_of_mem_projMatrices hA K hK)).mp (h K hK),
        fun h K hK ↦ (strictCopomatrixDecide_eq_true_iff_isStrictlyCopositive
        (isHermitian_of_mem_projMatrices hA K hK)).mpr (h K hK)⟩

/-- One breadth-first frontier expansion step (Step C23 of **Algorithm 2 (`COPOMATRIX`)**,
`yaoyong.tex:760-764`): compute `P := ⋃_{K ∈ F} Proj(K)` and remove entrywise nonnegative
matrices. -/
def copomatrixFrontierStep {n : ℕ} (F : List (Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ)) :
    List (Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :=
  (F.flatMap projMatrices).filter (fun M ↦ !isEntrywiseNonneg M)

/-- Breadth-first frontier loop of **Algorithm 2 (`COPOMATRIX`)** (`yaoyong.tex:749-765`)
implementing steps C21–C23 on a frontier `F` of `d × d` matrices. -/
def copomatrixFrontierLoop : {d : ℕ} → List (Matrix (Fin d) (Fin d) ℝ) → Bool
  | 0, _ => true
  | 1, F => F.all (fun K ↦ decide (0 ≤ K 0 0))
  | _ + 2, F =>
    if F.isEmpty then true
    else if F.any (fun K ↦ decide (topLeft K < 0)) then false
    else copomatrixFrontierLoop (copomatrixFrontierStep F)

/-- **Algorithm 2 (`COPOMATRIX`)** (`yaoyong.tex:740-765`) starting from `F := [A]` (step C1). -/
def copomatrixBFS {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Bool :=
  copomatrixFrontierLoop [A]

/-- Frontier-level invariant for `copomatrixFrontierLoop`: on a frontier of symmetric matrices,
`copomatrixFrontierLoop F = true` if and only if every matrix in `F` is copositive. -/
theorem copomatrixFrontierLoop_eq_true_iff :
    ∀ {d : ℕ} {F : List (Matrix (Fin d) (Fin d) ℝ)},
      (∀ K ∈ F, K.IsHermitian) →
        (copomatrixFrontierLoop F = true ↔ ∀ K ∈ F, IsCopositive K)
  | 0, F, _ => by
    simp only [copomatrixFrontierLoop, true_iff]
    intro _ _ x _
    simp [dotProduct]
  | 1, F, _ => by
    simp only [copomatrixFrontierLoop, List.all_eq_true, decide_eq_true_eq]
    refine ⟨fun h K hK ↦ (isCopositive_fin_one_iff K).mpr (h K hK),
      fun h K hK ↦ (isCopositive_fin_one_iff K).mp (h K hK)⟩
  | n + 2, F, hF => by
    simp only [copomatrixFrontierLoop]
    split_ifs with hemp hany
    · rw [List.isEmpty_iff] at hemp
      subst hemp
      simp
    · simp only [List.any_eq_true, decide_eq_true_eq] at hany
      rcases hany with ⟨K₀, hK₀, htl₀⟩
      simp only [false_iff, not_forall]
      exact ⟨K₀, hK₀, not_isCopositive_of_topLeft_lt_zero htl₀⟩
    · have htl_nn : ∀ K ∈ F, 0 ≤ topLeft K := by
        intro K hK
        by_contra hneg
        rw [not_le] at hneg
        apply hany
        rw [List.any_eq_true]
        exact ⟨K, hK, decide_eq_true hneg⟩
      have hStepHerm : ∀ M ∈ copomatrixFrontierStep F, M.IsHermitian := by
        intro M hM
        simp only [copomatrixFrontierStep, List.mem_filter, List.mem_flatMap] at hM
        rcases hM with ⟨⟨K, hK, hMK⟩, _⟩
        exact isHermitian_of_mem_projMatrices (hF K hK) M hMK
      rw [copomatrixFrontierLoop_eq_true_iff hStepHerm]
      constructor
      · intro hStep K hK
        rw [isCopositive_iff_projMatrices (hF K hK) (htl_nn K hK)]
        intro M hMK
        by_cases hMnn : ∀ i j, 0 ≤ M i j
        · exact isCopositive_of_nonneg_entries hMnn
        · apply hStep
          simp only [copomatrixFrontierStep, List.mem_filter, List.mem_flatMap, Bool.not_eq_true',
            Bool.eq_false_iff, ne_eq, isEntrywiseNonneg_eq_true_iff]
          exact ⟨⟨K, hK, hMK⟩, hMnn⟩
      · intro hAll M hM
        simp only [copomatrixFrontierStep, List.mem_filter, List.mem_flatMap] at hM
        rcases hM with ⟨⟨K, hK, hMK⟩, _⟩
        exact (isCopositive_iff_projMatrices (hF K hK) (htl_nn K hK)).mp (hAll K hK) M hMK

/-- Soundness and completeness of **Algorithm 2 (`COPOMATRIX`)** (`copomatrixBFS`) on real
symmetric matrices (`yaoyong.tex:772-773`). -/
theorem copomatrixBFS_eq_true_iff_isCopositive {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    copomatrixBFS A = true ↔ IsCopositive A := by
  dsimp only [copomatrixBFS]
  rw [copomatrixFrontierLoop_eq_true_iff]
  · simp
  · simpa using hA

end Algorithm2

/-! ### Worst-case complexity bound (`yaoyong.tex:774-798`) -/

section Complexity

/-- Worst-case number of subproblems produced by `Proj(K)` on a `(m + 2) × (m + 2)` matrix:
`Nat.choose m (m / 2) + 1` (`yaoyong.tex:779-794`). -/
def worstCaseBranching (m : ℕ) : ℕ :=
  Nat.choose m (m / 2) + 1

/-- Worst-case subproblem bound `∏_{m=2}^{n-2} (C(m, ⌊m/2⌋) + 1)` (`yaoyong.tex:779-794`). -/
def worstCaseSubproblems (n : ℕ) : ℕ :=
  ∏ m ∈ Finset.Icc 2 (n - 2), worstCaseBranching m

private theorem choose_half_mono_succ (r : ℕ) :
    Nat.choose r (r / 2) ≤ Nat.choose (r + 1) ((r + 1) / 2) := by
  rcases Nat.even_or_odd r with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · have h1 : (q + q) / 2 = q := by omega
    have h2 : (q + q + 1) / 2 = q := by omega
    rw [h1, h2]
    exact Nat.choose_le_choose q (Nat.le_succ _)
  · have h1 : (2 * q + 1) / 2 = q := by omega
    have h2 : (2 * q + 1 + 1) / 2 = q + 1 := by omega
    rw [h1, h2]
    have hsym : Nat.choose (2 * q + 1) q = Nat.choose (2 * q + 1) (q + 1) := by
      have : 2 * q + 1 - q = q + 1 := by omega
      rw [← this]
      exact (Nat.choose_symm (n := 2 * q + 1) (k := q) (by omega)).symm
    rw [hsym]
    exact Nat.choose_le_choose (q + 1) (Nat.le_succ _)

private theorem choose_half_le_of_le {r n : ℕ} (hrn : r ≤ n) :
    Nat.choose r (r / 2) ≤ Nat.choose n (n / 2) := by
  induction n with
  | zero =>
    have hr : r = 0 := by omega
    subst hr
    exact le_rfl
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hrn with rfl | hlt
    · exact le_rfl
    · exact (ih (Nat.lt_succ_iff.mp hlt)).trans (choose_half_mono_succ k)

/-- Worst-case branching bound on `Proj(A)` for `A : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ`:
`(projMatrices A).length ≤ Nat.choose n (n / 2) + 1` (`yaoyong.tex:779-794`). -/
theorem projMatrices_length_le {n : ℕ} (A : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ) :
    (projMatrices A).length ≤ worstCaseBranching n := by
  dsimp only [projMatrices, worstCaseBranching]
  split_ifs with hb
  · simp
  · simp only [List.length_cons, List.length_map, List.length_attach, length_vmatrixSimplices]
    set aIdx := (List.finRange (n + 1)).filter (fun i ↦ signVec (offDiagCol A) i = 1)
    set bIdx := (List.finRange (n + 1)).filter (fun i ↦ signVec (offDiagCol A) i = -1)
    have htot := sign_partition_total_length (signVec_mem_trichotomy (offDiagCol A))
    change aIdx.length + bIdx.length +
      ((List.finRange (n + 1)).filter (fun i ↦ signVec (offDiagCol A) i = 0)).length = n + 1
      at htot
    have hb_pos : 1 ≤ bIdx.length := List.length_pos_of_ne_nil hb
    have hr_le : aIdx.length + bIdx.length - 1 ≤ n := by omega
    have h1 := Nat.choose_le_middle aIdx.length (aIdx.length + bIdx.length - 1)
    have h2 := choose_half_le_of_le hr_le
    omega

/-- Frontier list `Fₜ` at step `t` (`t + 1 ≤ n`) of **Algorithm 2 (`COPOMATRIX`)** starting from
`F₀ = [A]`. -/
def copomatrixFrontierAt {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    (t : ℕ) → t + 1 ≤ n → List (Matrix (Fin (n - t)) (Fin (n - t)) ℝ)
  | 0, _ => [A]
  | t + 1, ht =>
    let Ft : List (Matrix (Fin ((n - t - 2) + 2)) (Fin ((n - t - 2) + 2)) ℝ) :=
      (copomatrixFrontierAt A t (by omega)).map
        (Matrix.reindex (finCongr (by omega)) (finCongr (by omega)))
    (copomatrixFrontierStep Ft).map
      (Matrix.reindex (finCongr (by omega)) (finCongr (by omega)))

private theorem list_sum_le_of_forall {α : Type*} (l : List α) (f g : α → ℕ)
    (h : ∀ x ∈ l, f x ≤ g x) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h x (List.mem_cons_self ..))
      (ih fun y hy ↦ h y (List.mem_cons_of_mem x hy))

private theorem length_copomatrixFrontierStep_le {m : ℕ}
    (F : List (Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ)) :
    (copomatrixFrontierStep F).length ≤ F.length * worstCaseBranching m := by
  calc
    (copomatrixFrontierStep F).length ≤ (F.flatMap projMatrices).length :=
      List.length_filter_le _ _
    _ = (F.map (fun K ↦ (projMatrices K).length)).sum := List.length_flatMap
    _ ≤ (F.map (fun _ ↦ worstCaseBranching m)).sum :=
      list_sum_le_of_forall F _ _ fun K _ ↦ projMatrices_length_le K
    _ = F.length * worstCaseBranching m := by
      simp [List.sum_replicate]

/-- Frontier size bound at step `t ≤ n - 2` of **Algorithm 2 (`COPOMATRIX`)** on an `n × n` matrix
(`4 ≤ n`): at most `∏ m ∈ Finset.Icc (n - 1 - t) (n - 2), worstCaseBranching m`
(`yaoyong.tex:776-794`). -/
theorem copomatrixFrontier_level_card_le {n : ℕ} (hn : 4 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) (t : ℕ) (ht : t ≤ n - 2) :
    (copomatrixFrontierAt A t (by omega)).length ≤
      ∏ m ∈ Finset.Icc (n - 1 - t) (n - 2), worstCaseBranching m := by
  induction t with
  | zero =>
    have hemp : Finset.Icc (n - 1 - 0) (n - 2) = ∅ := by
      apply Finset.Icc_eq_empty
      omega
    simp only [copomatrixFrontierAt, List.length_singleton, hemp, Finset.prod_empty, le_rfl]
  | succ k ih =>
    have hk : k ≤ n - 2 := Nat.le_of_succ_le ht
    have hstep :
        (copomatrixFrontierAt A (k + 1) (by omega)).length ≤
          (copomatrixFrontierAt A k (by omega)).length * worstCaseBranching (n - k - 2) := by
      simp only [copomatrixFrontierAt, List.length_map]
      refine (length_copomatrixFrontierStep_le _).trans ?_
      simp
    have hins :
        Finset.Icc (n - 1 - (k + 1)) (n - 2) =
          insert (n - k - 2) (Finset.Icc (n - 1 - k) (n - 2)) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : n - k - 2 ∉ Finset.Icc (n - 1 - k) (n - 2) := by
      simp only [Finset.mem_Icc]
      omega
    rw [hins, Finset.prod_insert hnotmem, mul_comm]
    exact hstep.trans (Nat.mul_le_mul_right _ (ih hk))

/-- In particular, at `t = n - 3` (producing the `3 × 3` subproblems), the frontier size is at
most `worstCaseSubproblems n` (`yaoyong.tex:779-794`). -/
theorem copomatrixFrontier_subproblem_card_le {n : ℕ} (hn : 4 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    (copomatrixFrontierAt A (n - 3) (by omega)).length ≤ worstCaseSubproblems n := by
  have h := copomatrixFrontier_level_card_le hn A (n - 3) (by omega)
  have heq : n - 1 - (n - 3) = 2 := by omega
  rwa [heq] at h

private theorem worstCaseBranching_le_two_pow_pred {m : ℕ} (hm : 3 ≤ m) :
    worstCaseBranching m ≤ 2 ^ (m - 1) := by
  induction m, hm using Nat.le_induction with
  | base =>
    dsimp only [worstCaseBranching]
    decide
  | succ k hk ih =>
    dsimp only [worstCaseBranching] at ih ⊢
    set j := (k + 1) / 2 - 1
    have hj : (k + 1) / 2 = j + 1 := by omega
    rw [hj, Nat.choose_succ_succ]
    have h1 := Nat.choose_le_middle j k
    have h2 := Nat.choose_le_middle j.succ k
    have hpow : 2 ^ (k + 1 - 1) = 2 ^ (k - 1) + 2 ^ (k - 1) := by
      have : k + 1 - 1 = (k - 1) + 1 := by omega
      rw [this, pow_succ', two_mul]
    omega

/-- **Worst-case complexity bound (`yaoyong.tex:776-796`)**: for all `4 ≤ n`,
`∏_{m=2}^{n-2} (C(m, ⌊m/2⌋) + 1) ≤ 2^{(n - 2)(n - 3)/2 + 1}`. -/
theorem worstCaseSubproblems_le_two_pow {n : ℕ} (hn : 4 ≤ n) :
    worstCaseSubproblems n ≤ 2 ^ ((n - 2) * (n - 3) / 2 + 1) := by
  induction n, hn using Nat.le_induction with
  | base =>
    dsimp only [worstCaseSubproblems, worstCaseBranching]
    decide
  | succ k hk ih =>
    have hins : Finset.Icc 2 (k + 1 - 2) = insert (k - 1) (Finset.Icc 2 (k - 2)) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : k - 1 ∉ Finset.Icc 2 (k - 2) := by
      simp only [Finset.mem_Icc]
      omega
    dsimp only [worstCaseSubproblems] at ih ⊢
    rw [hins, Finset.prod_insert hnotmem]
    have hbr : worstCaseBranching (k - 1) ≤ 2 ^ (k - 2) := by
      have h := worstCaseBranching_le_two_pow_pred (by omega : 3 ≤ k - 1)
      have heq : k - 1 - 1 = k - 2 := by omega
      rwa [heq] at h
    calc
      worstCaseBranching (k - 1) * ∏ m ∈ Finset.Icc 2 (k - 2), worstCaseBranching m
        ≤ 2 ^ (k - 2) * 2 ^ ((k - 2) * (k - 3) / 2 + 1) := Nat.mul_le_mul hbr ih
      _ = 2 ^ ((k - 2) + ((k - 2) * (k - 3) / 2 + 1)) := (pow_add 2 _ _).symm
      _ = 2 ^ ((k + 1 - 2) * (k + 1 - 3) / 2 + 1) := by
        congr 1
        have h1 : k + 1 - 2 = k - 1 := by omega
        have h2 : k + 1 - 3 = k - 2 := by omega
        rw [h1, h2]
        have hmul : (k - 1) * (k - 2) = 2 * (k - 2) + (k - 2) * (k - 3) := by
          have hk1 : k - 1 = (k - 3) + 2 := by omega
          rw [hk1]
          ring
        omega

end Complexity

/-! ### Concrete `Fin 3` non-vacuity witnesses -/

section Witnesses

/-- Concrete `3 × 3` symmetric non-PSD copositive matrix
`!![1, -1, 2; -1, 1, 2; 2, 2, 1]`. -/
def copositiveFin3Witness : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, -1, 2; -1, 1, 2; 2, 2, 1]

/-- `copositiveFin3Witness` is symmetric (`IsHermitian`). -/
theorem isHermitian_copositiveFin3Witness : copositiveFin3Witness.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [copositiveFin3Witness]

/-- `copositiveFin3Witness` is copositive, and both `copomatrixDecide` and `copomatrixBFS` accept
it. -/
theorem copositiveFin3Witness_verified :
    IsCopositive copositiveFin3Witness ∧
      copomatrixDecide copositiveFin3Witness = true ∧
      copomatrixBFS copositiveFin3Witness = true := by
  have hcop : IsCopositive copositiveFin3Witness := by
    intro x hx
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, copositiveFin3Witness,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    nlinarith [sq_nonneg (x 0 - x 1), hx 0, hx 1, hx 2]
  exact ⟨hcop,
    (copomatrixDecide_eq_true_iff_isCopositive isHermitian_copositiveFin3Witness).mpr hcop,
    (copomatrixBFS_eq_true_iff_isCopositive isHermitian_copositiveFin3Witness).mpr hcop⟩

/-- `copositiveFin3Witness` is not positive semidefinite (`v = ![1, 1, -1]` gives `-7 < 0`). -/
theorem not_posSemidef_copositiveFin3Witness : ¬ copositiveFin3Witness.PosSemidef := by
  intro hpsd
  have hq := hpsd.dotProduct_mulVec_nonneg (![1, 1, -1] : Fin 3 → ℝ)
  simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_three, copositiveFin3Witness,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at hq
  norm_num at hq

/-- Concrete `3 × 3` symmetric non-copositive matrix `![![1, -2, 0], ![-2, 1, 0], ![0, 0, 1]]`. -/
def nonCopositiveFin3Witness : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, -2, 0; -2, 1, 0; 0, 0, 1]

/-- `nonCopositiveFin3Witness` is symmetric (`IsHermitian`). -/
theorem isHermitian_nonCopositiveFin3Witness : nonCopositiveFin3Witness.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [nonCopositiveFin3Witness]

/-- `nonCopositiveFin3Witness` is not copositive (`v = ![1, 1, 0]` gives `-2 < 0`), and both
`copomatrixDecide` and `copomatrixBFS` reject it. -/
theorem nonCopositiveFin3Witness_verified :
    ¬ IsCopositive nonCopositiveFin3Witness ∧
      copomatrixDecide nonCopositiveFin3Witness = false ∧
      copomatrixBFS nonCopositiveFin3Witness = false := by
  have hnot : ¬ IsCopositive nonCopositiveFin3Witness := by
    intro hcop
    have hnn : ∀ i : Fin 3, 0 ≤ (![1, 1, 0] : Fin 3 → ℝ) i := by
      intro i
      fin_cases i <;> norm_num
    have hq := hcop (![1, 1, 0] : Fin 3 → ℝ) hnn
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, nonCopositiveFin3Witness,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at hq
    norm_num at hq
  have hdec : copomatrixDecide nonCopositiveFin3Witness = false := by
    cases hd : copomatrixDecide nonCopositiveFin3Witness
    · rfl
    · exact absurd
        ((copomatrixDecide_eq_true_iff_isCopositive isHermitian_nonCopositiveFin3Witness).mp hd)
        hnot
  have hbfs : copomatrixBFS nonCopositiveFin3Witness = false := by
    cases hb : copomatrixBFS nonCopositiveFin3Witness
    · rfl
    · exact absurd
        ((copomatrixBFS_eq_true_iff_isCopositive isHermitian_nonCopositiveFin3Witness).mp hb)
        hnot
  exact ⟨hnot, hdec, hbfs⟩

end Witnesses

end Papers.arxiv_1011_2039
