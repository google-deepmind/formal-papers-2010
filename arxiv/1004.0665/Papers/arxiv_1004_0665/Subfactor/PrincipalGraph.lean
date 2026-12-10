/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frank Calegari, Kim Morrison, Noah Snyder,
   "Cyclotomic integers, fusion categories, and subfactors", arXiv:1004.0665 (v2),
   https://arxiv.org/abs/1004.0665, DOI: https://doi.org/10.1007/s00220-010-1136-2. Original
   paper copyright (c) 2010 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1004_0665.Fusion.Dimension
public import Papers.arxiv_1004_0665.Fusion.GrothendieckAlgebra
public import PaperLib.Combinatorics.SpectralGraph.SpectralRadius

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.FieldTheory.Galois.Abelian
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.NumberTheory.Cyclotomic.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Polynomial.Vieta
import PaperLib.Combinatorics.WeightedSpectrum.Equitable
import TauCeti.RingTheory.Semisimple.Star
import TauCeti.RingTheory.Semisimple.Wedderburn.Presentation

/-!
# Principal graphs of finite-depth subfactors

Section 3 of the paper, for subfactors. The paper uses three facts about a finite-depth subfactor
`A < B` (all recalled in Section 3):

1. its principal even part `C` is a fusion category containing `X = {}_A B_A`;
2. if `B` is the biadjacency matrix of the principal graph, between the even vertices (simple
   objects of `C`) and the odd vertices, then `B Bᵀ` is the matrix of left multiplication by `[X]`
   on `K(C)`;
3. the index `[B : A]` is `FP(X)`.

No von Neumann algebras are formalized here. Instead `FiniteDepthSubfactorData C` packages
exactly the data in (1)–(3), and every theorem about subfactors is a theorem about this
structure. This is what the paper's arguments use, but the passage from an actual subfactor to
this data is not formalized.

## Main definitions

* `FiniteDepthSubfactorData C`: an object `genObj : C` and a matrix `biadj` with
  `biadj * biadjᵀ = ` left multiplication by `[genObj]`.
* `FiniteDepthSubfactorData.index`: `FP(genObj)`.
* `FiniteDepthSubfactorData.IsPrincipalGraph`: a simple graph is the principal graph.

## Main results

* `FiniteDepthSubfactorData.isAbelianOverRat_sq_of_finrank_ker_eq_one`: Lemma 3.0.7. If `λ` is a
  multiplicity-one eigenvalue of the principal graph
  then `ℚ(λ²)` is abelian (assuming `ENOCyclotomic C`).
* `FiniteDepthSubfactorData.IsPrincipalGraph.index_eq`: the index is the square of the largest
  eigenvalue of the principal graph.
* `FiniteDepthSubfactorData.index_eq_four_cos_sq_of_le_four`: Lemma 3.0.9. An index `≤ 4` is
  `4 cos²(π/n)`. (This does not need
  `ENOCyclotomic`.)
-/

public section

open scoped BigOperators ComplexConjugate Matrix Real Polynomial
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open Complex Matrix PaperLib.CategoryTheory TauCeti

universe u v w

namespace Papers.arxiv_1004_0665

/-! ### Subfactor data and bipartite adjacency matrices -/

/-- Combinatorial and categorical data of a finite-depth subfactor `A < B` with principal even
part `C`, generating bimodule `X = {}_A B_A ∈ C`, finite odd vertex set `Odd`, and biadjacency
matrix `B` satisfying `B Bᵀ = leftMulMatrix [X]` in the simple basis of `K₀(C)`. -/
structure FiniteDepthSubfactorData (C : Type u) [Category.{v} C] [Abelian C] [Linear ℂ C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C]
    [IsFiniteSemisimpleCategory C] [EssentiallySmall.{w} C] [IsFusionCategory ℂ C]
    [Fintype (SimpleClasses C)] [DecidableEq (SimpleClasses C)] where
  /-- The generating bimodule `X = {}_A B_A` in the principal even part `C`. -/
  genObj : C
  /-- Finite type of odd vertices (simple `A`-`B` bimodules). -/
  Odd : Type
  [fintypeOdd : Fintype Odd]
  [decEqOdd : DecidableEq Odd]
  /-- The biadjacency matrix `B` of the principal graph `Γ`. -/
  biadj : Matrix (SimpleClasses C) Odd ℕ
  /-- The two-step even walk matrix `B Bᵀ` equals left multiplication by `[X]` on `K₀(C)`. -/
  biadj_mul_transpose_eq :
    (biadj * biadjᵀ).map (Nat.cast : ℕ → ℤ) =
      Algebra.leftMulMatrix (SplitK0.simpleBasis.{w} C) (SplitK0.of genObj)

attribute [instance] FiniteDepthSubfactorData.fintypeOdd FiniteDepthSubfactorData.decEqOdd

/-- The bipartite adjacency matrix `M(Γ) = [[0, B], [Bᵀ, 0]]`. -/
def bipartiteAdjacencyMatrix {ι κ : Type*} (B : Matrix ι κ ℕ) : Matrix (ι ⊕ κ) (ι ⊕ κ) ℕ :=
  Matrix.fromBlocks 0 B Bᵀ 0

/-- The complexified bipartite adjacency matrix `M(Γ)`. -/
def bipartiteAdjacencyMatrixC {ι κ : Type*} (B : Matrix ι κ ℕ) : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ :=
  (bipartiteAdjacencyMatrix B).map (Nat.cast : ℕ → ℂ)

lemma isHermitian_bipartiteAdjacencyMatrixC {ι κ : Type*} (B : Matrix ι κ ℕ) :
    (bipartiteAdjacencyMatrixC B).IsHermitian := by
  ext x y; cases x <;> cases y <;>
    simp [bipartiteAdjacencyMatrixC, bipartiteAdjacencyMatrix, Matrix.conjTranspose_apply]

private lemma eigenvalue_im_eq_zero_of_isHermitian {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℂ} (hM : M.IsHermitian) {lam : ℂ} {v : ι → ℂ} (hv : v ≠ 0)
    (heig : M *ᵥ v = lam • v) : lam.im = 0 := by
  have h1 : dotProduct (star v) (M *ᵥ v) = lam * dotProduct (star v) v := by
    rw [heig, dotProduct_smul, smul_eq_mul]
  have h2 : star (dotProduct (star v) (M *ᵥ v)) = dotProduct (star v) (M *ᵥ v) := by
    calc star (dotProduct (star v) (M *ᵥ v))
        = dotProduct (star (M *ᵥ v)) v := by simp [dotProduct, star_sum, mul_comm]
      _ = dotProduct (star v) (M *ᵥ v) := by
          rw [Matrix.star_mulVec, hM.eq, Matrix.dotProduct_mulVec]
  have hpos : dotProduct (star v) v ≠ 0 := by
    intro h0; apply hv; funext i
    have hre := congrArg Complex.re h0
    simp only [dotProduct, Complex.re_sum, Pi.star_apply, RCLike.star_def,
      Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re, Complex.zero_re] at hre
    have hle := Finset.single_le_sum (f := fun j => ‖v j‖ ^ 2)
      (fun j _ => sq_nonneg ‖v j‖) (Finset.mem_univ i)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith [sq_nonneg ‖v i‖]))
  rw [h1, star_mul', show star (dotProduct (star v) v) = dotProduct (star v) v by
    simp [dotProduct, star_sum, mul_comm]] at h2
  exact Complex.conj_eq_iff_im.mp (mul_right_cancel₀ hpos (by simpa [mul_comm] using h2))

private lemma mulVec_eq_smul_of_mem_ker {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} {lam : ℂ} {v : ι → ℂ} (hv : v ∈ LinearMap.ker ((M - lam • 1).mulVecLin)) :
    M *ᵥ v = lam • v :=
  sub_eq_zero.mp (by
    simpa [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] using LinearMap.mem_ker.mp hv)

private lemma map_mul_transpose_nat {ι κ : Type*} [Fintype κ] (B : Matrix ι κ ℕ) :
    (B * Bᵀ).map (Nat.cast : ℕ → ℂ) = B.map (Nat.cast : ℕ → ℂ) * (B.map (Nat.cast : ℕ → ℂ))ᵀ := by
  ext i j; simp [Matrix.mul_apply]

/-- For `lam ≠ 0`, the `lam`-eigenspace of `[[0, B], [Bᵀ, 0]]` is linearly isomorphic to the
`lam^2`-eigenspace of `B Bᵀ`. -/
noncomputable def kerBipartiteEquivKerMulTranspose {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (B : Matrix ι κ ℕ) {lam : ℂ} (hlam : lam ≠ 0) :
    LinearMap.ker ((bipartiteAdjacencyMatrixC B - lam • 1).mulVecLin) ≃ₗ[ℂ]
      LinearMap.ker ((((B * Bᵀ).map (Nat.cast : ℕ → ℂ)) - (lam ^ 2) • 1).mulVecLin) where
  toFun w := ⟨fun i => w.1 (Sum.inl i), by
    rw [LinearMap.mem_ker]
    have hw := mulVec_eq_smul_of_mem_ker w.2
    have htop : (B.map (Nat.cast : ℕ → ℂ)) *ᵥ (fun k => w.1 (Sum.inr k)) =
        lam • (fun i => w.1 (Sum.inl i)) := funext fun i => by
      simpa [bipartiteAdjacencyMatrixC, bipartiteAdjacencyMatrix, Matrix.mulVec, dotProduct,
        Fintype.sum_sum_type] using congrFun hw (Sum.inl i)
    have hbot : (B.map (Nat.cast : ℕ → ℂ))ᵀ *ᵥ (fun i => w.1 (Sum.inl i)) =
        lam • (fun k => w.1 (Sum.inr k)) := funext fun k => by
      simpa [bipartiteAdjacencyMatrixC, bipartiteAdjacencyMatrix, Matrix.mulVec, dotProduct,
        Fintype.sum_sum_type] using congrFun hw (Sum.inr k)
    simp only [Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [map_mul_transpose_nat, ← Matrix.mulVec_mulVec, hbot, Matrix.mulVec_smul, htop, smul_smul,
      sq, sub_self]⟩
  invFun u := ⟨Sum.elim u.1 (lam⁻¹ • ((B.map (Nat.cast : ℕ → ℂ))ᵀ *ᵥ u.1)), by
    rw [LinearMap.mem_ker]
    have hu' : (B.map (Nat.cast : ℕ → ℂ)) *ᵥ ((B.map (Nat.cast : ℕ → ℂ))ᵀ *ᵥ u.1) =
        (lam ^ 2) • u.1 := by
      rw [Matrix.mulVec_mulVec, ← map_mul_transpose_nat]; exact mulVec_eq_smul_of_mem_ker u.2
    simp only [Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [sub_eq_zero]; funext x
    cases x with
    | inl i =>
      have hmul : (B.map (Nat.cast : ℕ → ℂ)) *ᵥ
          (lam⁻¹ • ((B.map (Nat.cast : ℕ → ℂ))ᵀ *ᵥ u.1)) = lam • u.1 := by
        rw [Matrix.mulVec_smul, hu', smul_smul]; congr 1; rw [sq, inv_mul_cancel_left₀ hlam]
      simpa [bipartiteAdjacencyMatrixC, bipartiteAdjacencyMatrix, Matrix.mulVec, dotProduct,
        Fintype.sum_sum_type] using congrFun hmul i
    | inr k =>
      simp [bipartiteAdjacencyMatrixC, bipartiteAdjacencyMatrix, Matrix.mulVec, dotProduct,
        Fintype.sum_sum_type, mul_inv_cancel_left₀ hlam]⟩
  left_inv w := Subtype.ext <| funext fun x => by
    have hw := mulVec_eq_smul_of_mem_ker w.2
    cases x with
    | inl i => rfl
    | inr k =>
      have hk' : ((B.map (Nat.cast : ℕ → ℂ))ᵀ *ᵥ (fun i => w.1 (Sum.inl i))) k =
          lam * w.1 (Sum.inr k) := by
        simpa [bipartiteAdjacencyMatrixC, bipartiteAdjacencyMatrix, Matrix.mulVec, dotProduct,
          Fintype.sum_sum_type] using congrFun hw (Sum.inr k)
      simp [hk', inv_mul_cancel_left₀ hlam]
  right_inv u := by ext i; rfl
  map_add' _ _ := by ext i; rfl
  map_smul' _ _ := by ext i; rfl

private lemma mul_transpose_eigenvalue_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ]
    (B : Matrix ι κ ℕ) {μ : ℂ} {v : ι → ℂ} (hv : v ≠ 0)
    (heig : (B * Bᵀ).map (Nat.cast : ℕ → ℂ) *ᵥ v = μ • v) : μ.im = 0 ∧ 0 ≤ μ.re := by
  have hmap : (B * Bᵀ).map (Nat.cast : ℕ → ℂ) =
      B.map (Nat.cast : ℕ → ℂ) * (B.map (Nat.cast : ℕ → ℂ))ᴴ := by
    ext i j; simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
  have h1 : dotProduct (star v) ((B * Bᵀ).map (Nat.cast : ℕ → ℂ) *ᵥ v) =
      μ * dotProduct (star v) v := by rw [heig, dotProduct_smul, smul_eq_mul]
  let w : κ → ℂ := (B.map (Nat.cast : ℕ → ℂ))ᴴ *ᵥ v
  have h2 : dotProduct (star v) ((B * Bᵀ).map (Nat.cast : ℕ → ℂ) *ᵥ v) = dotProduct (star w) w := by
    rw [hmap, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
    simp [w, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
  have hdot_w : dotProduct (star w) w = ((∑ k : κ, ‖w k‖ ^ 2 : ℝ) : ℂ) := by
    simp [dotProduct, Complex.conj_mul', Complex.ofReal_sum]
  have hdot_v : dotProduct (star v) v = ((∑ i : ι, ‖v i‖ ^ 2 : ℝ) : ℂ) := by
    simp [dotProduct, Complex.conj_mul', Complex.ofReal_sum]
  have hv_pos : 0 < ∑ i : ι, ‖v i‖ ^ 2 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
    exact Finset.sum_pos' (fun j _ => sq_nonneg ‖v j‖)
      ⟨i, Finset.mem_univ i, sq_pos_of_pos (norm_pos_iff.mpr hi)⟩
  have hμ : μ = (((∑ k : κ, ‖w k‖ ^ 2 : ℝ) / (∑ i : ι, ‖v i‖ ^ 2 : ℝ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_div]
    exact eq_div_of_mul_eq (Complex.ofReal_ne_zero.mpr (ne_of_gt hv_pos))
      (by rw [← hdot_v, ← hdot_w, ← h1, h2])
  rw [hμ]
  exact ⟨Complex.ofReal_im _, div_nonneg (Finset.sum_nonneg fun k _ => sq_nonneg _) hv_pos.le⟩

/-- **Lemma 3.0.9 (arithmetic form)**: If `α : ℝ` is an algebraic integer whose Galois conjugates
are all real and lie in `[0, α]`, and `α ≤ 4`, then `α = 4 cos(π/n)^2 = 2 + 2 cos(2π/n)` for
some `n ≥ 1`. (`n = 1` covers `α = 4`.) -/
theorem eq_four_cos_sq_of_conjugates_mem_Icc {α : ℝ} (hint : IsIntegral ℤ (α : ℂ))
    (hconj : ∀ z ∈ (minpoly ℚ (α : ℂ)).rootSet ℂ, z.im = 0 ∧ 0 ≤ z.re ∧ z.re ≤ α)
    (hle : α ≤ 4) :
    ∃ n : ℕ, 1 ≤ n ∧
      α = 4 * Real.cos (Real.pi / n) ^ 2 ∧ α = 2 + 2 * Real.cos (2 * Real.pi / n) := by
  have hα_alg : IsAlgebraic ℚ (α : ℂ) := hint.tower_top.isAlgebraic
  have hα0 : 0 ≤ α := by
    simpa using (hconj (α : ℂ)
      ((isGaloisConjugate_iff_mem_rootSet hα_alg).mp (IsGaloisConjugate.refl hα_alg))).2.1
  let lam : ℝ := Real.sqrt α
  have hlam0 : 0 ≤ lam := Real.sqrt_nonneg α
  have hlamsq : (lam : ℂ) ^ 2 = (α : ℂ) := by rw [← Complex.ofReal_pow, Real.sq_sqrt hα0]
  have hlam_int : IsIntegral ℤ (lam : ℂ) :=
    IsIntegral.of_pow (by norm_num : 0 < 2) (by rwa [hlamsq])
  have hlam_alg : IsAlgebraic ℚ (lam : ℂ) := hlam_int.tower_top.isAlgebraic
  have hlam_conj : ∀ w ∈ (minpoly ℚ (lam : ℂ)).rootSet ℂ, w.im = 0 ∧ ‖w‖ ≤ lam := by
    intro w hw
    have hdvd : minpoly ℚ (lam : ℂ) ∣ (minpoly ℚ (α : ℂ)).comp (Polynomial.X ^ 2) :=
      minpoly.dvd ℚ (lam : ℂ) (by simp [Polynomial.aeval_comp, hlamsq])
    have hw2_root : w ^ 2 ∈ (minpoly ℚ (α : ℂ)).rootSet ℂ :=
      Polynomial.mem_rootSet.mpr ⟨minpoly.ne_zero hα_alg.isIntegral, by
        rcases hdvd with ⟨q, hq⟩
        have := congrArg (Polynomial.aeval w) hq
        simpa [Polynomial.aeval_comp, (Polynomial.mem_rootSet.mp hw).2] using this⟩
    obtain ⟨him2, hre0, hre_le⟩ := hconj (w ^ 2) hw2_root
    have him_eq : 2 * w.re * w.im = 0 := by
      have : (w ^ 2).im = 2 * w.re * w.im := by simp [sq, Complex.mul_im]; ring
      linarith
    have hre_eq : (w ^ 2).re = w.re ^ 2 - w.im ^ 2 := by simp [sq, Complex.mul_re]
    have hw_im : w.im = 0 := by
      by_contra hne
      have : w.re = 0 := (mul_eq_zero.mp him_eq).elim
        (fun h => (mul_eq_zero.mp h).resolve_left (by norm_num)) (fun h => absurd h hne)
      rw [this] at hre_eq; nlinarith [sq_pos_of_ne_zero hne]
    refine ⟨hw_im, ?_⟩
    rw [show w = (w.re : ℂ) from Complex.ext rfl (by simpa using hw_im), Complex.norm_real,
      Real.norm_eq_abs]
    have hsq_le : w.re ^ 2 ≤ lam ^ 2 := by rw [Real.sq_sqrt hα0]; rw [hw_im] at hre_eq; linarith
    simpa [abs_of_nonneg hlam0] using sq_le_sq.mp hsq_le
  have hlam_house : house (lam : ℂ) = lam := le_antisymm
    ((house_le_iff hlam_alg).mpr fun w hw => (hlam_conj w hw).2) (by
      have h := self_norm_le_house hlam_alg
      rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlam0] at h)
  have hlam_le_two : house (lam : ℂ) ≤ 2 := by
    rw [hlam_house]
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith [Real.sqrt_le_sqrt hle]
  rcases house_le_two_cases hlam_int
      (isTotallyReal_iff.mpr ⟨hlam_alg, fun w hw => (hlam_conj w hw).1⟩) hlam_le_two with
    h2 | ⟨n, hn2, hcos⟩
  · rw [hlam_house] at h2
    have hα4 : α = 4 := by nlinarith [Real.sq_sqrt hα0]
    exact ⟨1, le_refl 1, by simp [hα4], by simp [hα4]; norm_num⟩
  · rw [hlam_house] at hcos
    have hα_eq : α = 4 * Real.cos (Real.pi / n) ^ 2 := by
      have := congrArg (· ^ 2) hcos; rw [Real.sq_sqrt hα0] at this; linarith
    refine ⟨n, by omega, hα_eq, hα_eq.trans ?_⟩
    rw [show 2 * Real.pi / (n : ℝ) = 2 * (Real.pi / (n : ℝ)) by ring, Real.cos_two_mul]; ring

section SubfactorTheorems

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C]
  [IsFiniteSemisimpleCategory C] [EssentiallySmall.{w} C] [IsFusionCategory ℂ C]
  [Fintype (SimpleClasses C)] [DecidableEq (SimpleClasses C)]

/-- The adjacency matrix `M(Γ)` of the principal graph of a finite-depth subfactor. -/
def FiniteDepthSubfactorData.adjacencyMatrix (D : FiniteDepthSubfactorData.{u, v, w} C) :
    Matrix (SimpleClasses C ⊕ D.Odd) (SimpleClasses C ⊕ D.Odd) ℕ :=
  bipartiteAdjacencyMatrix D.biadj

/-- The index `[B : A] = FP({}_A B_A)` of a finite-depth subfactor. -/
noncomputable def FiniteDepthSubfactorData.index (D : FiniteDepthSubfactorData.{u, v, w} C) : ℝ :=
  letI : Simple (𝟙_ C) := IsFusionCategory.simpleUnit (k := ℂ) (C := C)
  TauCeti.frobeniusPerronDim.{w} ℂ D.genObj

/-- **Lemma 3.0.7 (`lemma:graphcyclo`, geometric multiplicity-1 form)**:
If `Γ` is the principal graph of a finite-depth subfactor whose principal even part `C` satisfies
`ENOCyclotomic C`, and `lam ∈ ℂ` is a multiplicity-1 eigenvalue of `M(Γ)`, then `ℚ(lam^2)` is
abelian and `lam^2` is a totally real cyclotomic integer. -/
theorem FiniteDepthSubfactorData.isAbelianOverRat_sq_of_finrank_ker_eq_one
    (hENO : ENOCyclotomic.{u, v, w} C)
    (D : FiniteDepthSubfactorData.{u, v, w} C) (lam : ℂ)
    (hmult : Module.finrank ℂ
      (LinearMap.ker ((bipartiteAdjacencyMatrixC D.biadj - lam • 1).mulVecLin)) = 1) :
    IsAbelianOverRat (lam ^ 2) ∧ IsCyclotomicInt (lam ^ 2) ∧ IsTotallyReal (lam ^ 2) := by
  by_cases hlam : lam = 0
  · subst hlam
    exact ⟨by simpa using isAbelianOverRat_zero, by simpa using IsCyclotomicInt.zero,
      by simpa using isTotallyReal_of_mem_cyclotomic_of_im_zero (n := 1) (zero_mem _) rfl⟩
  · have hmult_sq : Module.finrank ℂ (LinearMap.ker
        ((leftMulComplex (C := C) (SplitK0.of D.genObj) - (lam ^ 2) • 1).mulVecLin)) = 1 := by
      have hmat : (D.biadj * D.biadjᵀ).map (Nat.cast : ℕ → ℂ) =
          leftMulComplex (C := C) (SplitK0.of D.genObj) := by
        rw [show (D.biadj * D.biadjᵀ).map (Nat.cast : ℕ → ℂ) =
            ((D.biadj * D.biadjᵀ).map (Nat.cast : ℕ → ℤ)).map (Int.cast : ℤ → ℂ) by ext i j; simp,
          D.biadj_mul_transpose_eq, leftMulComplex_eq_map]
      rw [← hmat]; exact (kerBipartiteEquivKerMulTranspose D.biadj hlam).symm.finrank_eq.trans hmult
    obtain ⟨f, hf⟩ := exists_ringHom_eq_of_finrank_ker_leftMul_eq_one (C := C)
      (SplitK0.of D.genObj) (lam ^ 2) hmult_sq
    have hcyc : IsCyclotomicInt (lam ^ 2) := hf ▸ hENO.isCyclotomicInt f D.genObj
    have hlam_im : lam.im = 0 := by
      have : Nontrivial (LinearMap.ker ((bipartiteAdjacencyMatrixC D.biadj - lam • 1).mulVecLin)) :=
        Module.nontrivial_of_finrank_pos (by rw [hmult]; exact Nat.one_pos)
      obtain ⟨⟨v, hv⟩, hv0⟩ := exists_ne (0 : LinearMap.ker
        ((bipartiteAdjacencyMatrixC D.biadj - lam • 1).mulVecLin))
      exact eigenvalue_im_eq_zero_of_isHermitian (isHermitian_bipartiteAdjacencyMatrixC D.biadj)
        (fun h0 => hv0 (Subtype.ext h0)) (mulVec_eq_smul_of_mem_ker hv)
    obtain ⟨n, hn, hmem⟩ := hcyc.exists_mem_cyclotomic
    have : NeZero n := ⟨Nat.ne_of_gt hn⟩
    exact ⟨hf ▸ hENO.isAbelianOverRat f D.genObj, hcyc,
      isTotallyReal_of_mem_cyclotomic_of_im_zero hmem (by simp [sq, Complex.mul_im, hlam_im])⟩

/-- **Lemma 3.0.7 (`lemma:graphcyclo`, algebraic multiplicity-1 form)**. -/
theorem FiniteDepthSubfactorData.isAbelianOverRat_sq_of_rootMultiplicity_eq_one
    (hENO : ENOCyclotomic.{u, v, w} C)
    (D : FiniteDepthSubfactorData.{u, v, w} C) (lam : ℂ)
    (hmult : Polynomial.rootMultiplicity lam (bipartiteAdjacencyMatrixC D.biadj).charpoly = 1) :
    IsAbelianOverRat (lam ^ 2) ∧ IsCyclotomicInt (lam ^ 2) ∧ IsTotallyReal (lam ^ 2) := by
  apply FiniteDepthSubfactorData.isAbelianOverRat_sq_of_finrank_ker_eq_one hENO D lam
  rw [← Matrix.charpoly_mulVecLin] at hmult
  have h1 := finrank_ker_eq_one_of_rootMultiplicity_charpoly_eq_one
    (bipartiteAdjacencyMatrixC D.biadj).mulVecLin lam hmult
  have heq : (bipartiteAdjacencyMatrixC D.biadj - lam • 1).mulVecLin =
      (bipartiteAdjacencyMatrixC D.biadj).mulVecLin - lam • 1 := by ext v i; simp
  rwa [heq]

/-- **Obstruction form of Lemma 3.0.7**: a principal graph of a finite-depth subfactor satisfying
`ENOCyclotomic` cannot have a multiplicity-one eigenvalue `lam` with `ℚ(lam^2)` non-abelian. -/
theorem not_principalGraph_of_not_isAbelianOverRat_sq (hENO : ENOCyclotomic.{u, v, w} C)
    (D : FiniteDepthSubfactorData.{u, v, w} C) (lam : ℂ)
    (hmult : Module.finrank ℂ
      (LinearMap.ker ((bipartiteAdjacencyMatrixC D.biadj - lam • 1).mulVecLin)) = 1)
    (hnot : ¬ IsAbelianOverRat (lam ^ 2)) : False :=
  hnot (FiniteDepthSubfactorData.isAbelianOverRat_sq_of_finrank_ker_eq_one hENO D lam hmult).1

/-- Every Galois conjugate of `D.index` is a nonnegative real number bounded above by `D.index`. -/
theorem FiniteDepthSubfactorData.index_conjugates_bounds
    (D : FiniteDepthSubfactorData.{u, v, w} C) :
    IsIntegral ℤ (D.index : ℂ) ∧
    ∀ z ∈ (minpoly ℚ (D.index : ℂ)).rootSet ℂ, z.im = 0 ∧ 0 ≤ z.re ∧ z.re ≤ D.index := by
  have : Simple (𝟙_ C) := IsFusionCategory.simpleUnit (k := ℂ) (C := C)
  let χ : SplitK0.{w} C →+* ℂ := Complex.ofRealHom.comp (SplitK0.frobeniusPerronChar.{w} ℂ C)
  have hint : IsIntegral ℤ (D.index : ℂ) := by
    simpa [FiniteDepthSubfactorData.index, χ, SplitK0.frobeniusPerronChar_of] using
      SplitK0.isIntegral_ringHom_apply χ (SplitK0.of D.genObj)
  refine ⟨hint, fun z hz => ?_⟩
  let M : Matrix (SimpleClasses C) (SimpleClasses C) ℕ := D.biadj * D.biadjᵀ
  let MC : Matrix (SimpleClasses C) (SimpleClasses C) ℂ := M.map (Nat.cast : ℕ → ℂ)
  have hMC_eq : MC = leftMulComplex (C := C) (SplitK0.of D.genObj) := by
    have hcast : MC = (M.map (Nat.cast : ℕ → ℤ)).map (Int.cast : ℤ → ℂ) := by ext i j; simp [MC, M]
    rw [hcast, D.biadj_mul_transpose_eq, leftMulComplex_eq_map]
  let vFP : SimpleClasses C → ℂ := fun S => (TauCeti.frobeniusPerronDim.{w} ℂ S.repr : ℂ)
  have hvFP_ne : vFP ≠ 0 := fun h0 => by
    have h1 := congrFun h0 (SimpleClasses.classOf (𝟙_ C))
    have hdim : TauCeti.frobeniusPerronDim.{w} ℂ (SimpleClasses.classOf (𝟙_ C)).repr = 1 := by
      rw [TauCeti.frobeniusPerronDim_eq_of_iso ℂ (SimpleClasses.classOfReprIso (𝟙_ C)),
        TauCeti.frobeniusPerronDim_tensorUnit]
    simp [vFP, hdim] at h1
  have hvFP_eig : MC *ᵥ vFP = (D.index : ℂ) • vFP := by
    rw [show MC = MCᵀ by ext i j; simp [MC, M, Matrix.mul_apply, mul_comm], hMC_eq]; funext S
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.smul_apply, smul_eq_mul,
      vFP, FiniteDepthSubfactorData.index]
    have hχ := congrArg χ
      (((SplitK0.simpleBasis.{w} C).sum_repr (SplitK0.of D.genObj * SplitK0.simpleBasis C S)).symm)
    simp only [map_mul, map_sum, zsmul_eq_mul, map_intCast] at hχ
    have hU : ∀ U : SimpleClasses C,
        χ (SplitK0.simpleBasis.{w} C U) = (TauCeti.frobeniusPerronDim.{w} ℂ U.repr : ℂ) :=
      fun U => by simp [χ, SplitK0.frobeniusPerronChar_of]
    have hX : χ (SplitK0.of D.genObj) = (TauCeti.frobeniusPerronDim.{w} ℂ D.genObj : ℂ) := by
      simp [χ, SplitK0.frobeniusPerronChar_of]
    simp only [hU, hX] at hχ
    trans ∑ U : SimpleClasses C, (((SplitK0.simpleBasis.{w} C).repr
        (SplitK0.of D.genObj * SplitK0.simpleBasis C S) U : ℤ) : ℂ) *
        (TauCeti.frobeniusPerronDim.{w} ℂ U.repr : ℂ)
    · exact Finset.sum_congr rfl fun U _ => by rw [leftMulComplex_apply]
    · exact hχ.symm
  have hroot_idx : MC.charpoly.IsRoot (D.index : ℂ) := by
    rw [Polynomial.IsRoot, Matrix.eval_charpoly]
    refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨vFP, hvFP_ne, ?_⟩
    rw [Matrix.sub_mulVec, show Matrix.scalar _ (D.index : ℂ) *ᵥ vFP = (D.index : ℂ) • vFP by
      ext i; simp [Matrix.scalar_apply, Matrix.mulVec_diagonal], hvFP_eig, sub_self]
  let MQ : Matrix (SimpleClasses C) (SimpleClasses C) ℚ := M.map (Nat.cast : ℕ → ℚ)
  have hcpC : MQ.charpoly.map (algebraMap ℚ ℂ) = MC.charpoly := by
    rw [show MC = MQ.map (Rat.cast : ℚ → ℂ) by ext i j; simp [MC, MQ]]
    exact (Matrix.charpoly_map MQ (algebraMap ℚ ℂ)).symm
  have hdvd : minpoly ℚ (D.index : ℂ) ∣ MQ.charpoly := minpoly.dvd ℚ (D.index : ℂ) (by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hcpC]; exact hroot_idx)
  have hzcp : MC.charpoly.IsRoot z := by
    rcases hdvd with ⟨q, hq⟩
    have hz0 : Polynomial.aeval z MQ.charpoly = 0 := by
      rw [hq, map_mul, (Polynomial.mem_rootSet.mp hz).2, zero_mul]
    rwa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hcpC] at hz0
  obtain ⟨v, hv_ne, hveig⟩ := exists_eigenvector_of_isRoot_charpoly MC hzcp
  have hnn := mul_transpose_eigenvalue_nonneg D.biadj hv_ne hveig
  have hle_sr : ‖z‖ ≤ D.index := by
    have hsr := Module.Basis.spectralRadius_leftMulMatrix (SplitK0.simpleBasis.{w} C)
      (fun S T U => SplitK0.simpleBasis_repr_simpleBasis_mul_simpleBasis_nonneg S T U)
      (fun T U => SplitK0.sum_simpleBasis_repr_simpleBasis_mul_simpleBasis_pos ℂ T U)
      (χ := SplitK0.frobeniusPerronChar.{w} ℂ C)
      (fun S => (SplitK0.frobeniusPerronChar_simpleBasis_pos ℂ S).le)
      (x := SplitK0.of D.genObj) (fun S => by simp [SplitK0.simpleBasis_repr_of])
    have hmem_sp : z ∈ spectrum ℂ MC := by
      rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
      intro hdet0; apply hdet0
      rw [Algebra.algebraMap_eq_smul_one, show z • (1 : Matrix _ _ ℂ) = Matrix.scalar _ z by
        rw [Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]]
      exact (Matrix.eval_charpoly MC z).symm.trans hzcp
    have hmem_sr : (‖z‖₊ : ENNReal) ≤ spectralRadius ℂ MC := by
      rw [spectralRadius_eq_of_unital]
      exact le_iSup₂ (f := fun (x : ℂ) (_ : x ∈ spectrum ℂ MC) => (‖x‖₊ : ENNReal)) z hmem_sp
    rw [show MC = (Algebra.leftMulMatrix (SplitK0.simpleBasis.{w} C)
        (SplitK0.of D.genObj)).map (Int.cast : ℤ → ℂ) from
        hMC_eq.trans (leftMulComplex_eq_map _), hsr,
      SplitK0.frobeniusPerronChar_of] at hmem_sr
    have hcoe : ENNReal.ofReal ‖z‖ = (‖z‖₊ : ENNReal) := by
      rw [ENNReal.ofReal_eq_coe_nnreal (norm_nonneg z)]; rfl
    rw [← hcoe] at hmem_sr
    exact (ENNReal.ofReal_le_ofReal_iff (TauCeti.frobeniusPerronDim_nonneg.{w} ℂ D.genObj)).mp
      hmem_sr
  refine ⟨hnn.1, hnn.2, ?_⟩
  have hnorm : ‖z‖ = z.re := by
    conv_lhs => rw [show z = (z.re : ℂ) from Complex.ext rfl (by simpa using hnn.1)]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn.2]
  linarith

/-- Under `ENOCyclotomic C`, the index of a finite-depth subfactor is a cyclotomic integer. -/
theorem FiniteDepthSubfactorData.index_isCyclotomicInt (hENO : ENOCyclotomic.{u, v, w} C)
    (D : FiniteDepthSubfactorData.{u, v, w} C) : IsCyclotomicInt (D.index : ℂ) :=
  hENO.frobeniusPerronDim_isCyclotomicInt D.genObj

/-- **Spectral-radius obstruction**: if `lam^2 = D.index` for a finite-depth subfactor `D`
satisfying `ENOCyclotomic C`, then `ℚ(lam^2)` is abelian. -/
theorem FiniteDepthSubfactorData.isAbelianOverRat_sq_of_sq_eq_index
    (hENO : ENOCyclotomic.{u, v, w} C) (D : FiniteDepthSubfactorData.{u, v, w} C) {lam : ℝ}
    (hlam : lam ^ 2 = D.index) : IsAbelianOverRat ((lam : ℂ) ^ 2) := by
  rw [show ((lam : ℂ) ^ 2) = (D.index : ℂ) by exact_mod_cast hlam]
  exact ((isCyclotomicInt_iff_isIntegral_and_isAbelianOverRat _).mp
    (D.index_isCyclotomicInt hENO)).2

/-- **Lemma 3.0.9 (`lemma:joe2`, finite-depth subfactor form)**:
If `A < B` is a finite-depth subfactor with `[B : A] ≤ 4`, then `[B : A] = 4 cos(π/n)^2 =
2 + 2 cos(2π/n)` for some positive integer `n ≥ 1`. -/
theorem FiniteDepthSubfactorData.index_eq_four_cos_sq_of_le_four
    (D : FiniteDepthSubfactorData.{u, v, w} C) (hle : D.index ≤ 4) :
    ∃ n : ℕ, 1 ≤ n ∧ D.index = 4 * Real.cos (Real.pi / n) ^ 2 ∧
      D.index = 2 + 2 * Real.cos (2 * Real.pi / n) :=
  eq_four_cos_sq_of_conjugates_mem_Icc D.index_conjugates_bounds.1 D.index_conjugates_bounds.2 hle

/-! ### The principal graph and the index -/

/-- The Frobenius–Perron dimensions of the simple objects form an eigenvector of `B Bᵀ` with
eigenvalue `[B : A]`. -/
private lemma FiniteDepthSubfactorData.mulVec_frobeniusPerronDim
    (D : FiniteDepthSubfactorData.{u, v, w} C) :
    letI : Simple (𝟙_ C) := IsFusionCategory.simpleUnit (k := ℂ) (C := C)
    (D.biadj * D.biadjᵀ).map (Nat.cast : ℕ → ℝ) *ᵥ
        (fun S : SimpleClasses C => TauCeti.frobeniusPerronDim.{w} ℂ S.repr) =
      D.index • fun S : SimpleClasses C => TauCeti.frobeniusPerronDim.{w} ℂ S.repr := by
  have : Simple (𝟙_ C) := IsFusionCategory.simpleUnit (k := ℂ) (C := C)
  let χ : SplitK0.{w} C →+* ℝ := SplitK0.frobeniusPerronChar.{w} ℂ C
  have hsymm : (D.biadj * D.biadjᵀ).map (Nat.cast : ℕ → ℝ) =
      ((D.biadj * D.biadjᵀ).map (Nat.cast : ℕ → ℝ))ᵀ := by
    ext i j; simp [Matrix.mul_apply, mul_comm]
  have hM : (D.biadj * D.biadjᵀ).map (Nat.cast : ℕ → ℝ) =
      (Algebra.leftMulMatrix (SplitK0.simpleBasis.{w} C) (SplitK0.of D.genObj)).map
        (Int.cast : ℤ → ℝ) := by
    rw [← D.biadj_mul_transpose_eq]; ext i j; simp
  rw [hsymm, hM]; funext S
  have hχ := congrArg χ
    (((SplitK0.simpleBasis.{w} C).sum_repr (SplitK0.of D.genObj * SplitK0.simpleBasis C S)).symm)
  simp only [map_mul, map_sum, zsmul_eq_mul, map_intCast, χ, SplitK0.simpleBasis_apply,
    SplitK0.frobeniusPerronChar_of] at hχ
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.map_apply,
    Algebra.leftMulMatrix_eq_repr_mul, Pi.smul_apply, smul_eq_mul,
    FiniteDepthSubfactorData.index, SplitK0.simpleBasis_apply]
  exact hχ.symm

/-- A finite simple graph `G` *is the principal graph* of the finite-depth subfactor data `D` if,
after identifying the vertices of `G` with the even and odd vertices of `D`, the adjacency matrix
of `G` is `M(Γ) = [[0, B], [Bᵀ, 0]]`. (In particular `B` then has entries in `{0, 1}`.) -/
def FiniteDepthSubfactorData.IsPrincipalGraph (D : FiniteDepthSubfactorData.{u, v, w} C)
    {W : Type*} (G : SimpleGraph W) [DecidableRel G.Adj] : Prop :=
  ∃ e : W ≃ SimpleClasses C ⊕ D.Odd, ∀ a b, G.adjMatrix ℕ a b = D.adjacencyMatrix (e a) (e b)

/-- **The index is the square of the norm of the principal graph** (Section 3): if `G` is the
principal graph of `D`, then `[B : A] = ρ(G)^2`, where `ρ(G)` is the largest eigenvalue of the
adjacency matrix of `G`. -/
theorem FiniteDepthSubfactorData.IsPrincipalGraph.index_eq
    {D : FiniteDepthSubfactorData.{u, v, w} C} {W : Type*} [Fintype W] {G : SimpleGraph W}
    [DecidableRel G.Adj] (h : D.IsPrincipalGraph G) : D.index = G.adjSpectralRadius ^ 2 := by
  classical
  have : Simple (𝟙_ C) := IsFusionCategory.simpleUnit (k := ℂ) (C := C)
  obtain ⟨e, he⟩ := h
  have : Nonempty W := ⟨e.symm (Sum.inl (SimpleClasses.classOf (𝟙_ C)))⟩
  set d : SimpleClasses C → ℝ := fun S => TauCeti.frobeniusPerronDim.{w} ℂ S.repr with hd
  have hd_pos : ∀ S, 0 < d S := fun S => TauCeti.frobeniusPerronDim_pos_of_simple ℂ S.repr
  set B : Matrix (SimpleClasses C) D.Odd ℝ := D.biadj.map (Nat.cast : ℕ → ℝ) with hB
  have hBB : B *ᵥ (Bᵀ *ᵥ d) = D.index • d := by
    rw [Matrix.mulVec_mulVec, ← D.mulVec_frobeniusPerronDim]
    congr 1; ext i j; simp [hB, Matrix.mul_apply]
  have hδ : 0 ≤ D.index := TauCeti.frobeniusPerronDim_nonneg.{w} ℂ D.genObj
  -- The adjacency matrix of `G` acts as `[[0, B], [Bᵀ, 0]]` after relabelling along `e`.
  have hact : ∀ (x : SimpleClasses C → ℝ) (y : D.Odd → ℝ),
      G.adjMatrix ℝ *ᵥ (Sum.elim x y ∘ e) = Sum.elim (B *ᵥ y) (Bᵀ *ᵥ x) ∘ e := by
    intro x y; funext a
    have hrow : ∀ b, G.adjMatrix ℝ a b =
        (Matrix.fromBlocks 0 B Bᵀ 0 : Matrix _ _ ℝ) (e a) (e b) := fun b => by
      have h1 := congrArg (Nat.cast : ℕ → ℝ) (he a b)
      rw [show ((G.adjMatrix ℕ a b : ℕ) : ℝ) = G.adjMatrix ℝ a b by
        simp only [SimpleGraph.adjMatrix_apply]; split_ifs <;> simp] at h1
      rw [h1, FiniteDepthSubfactorData.adjacencyMatrix, bipartiteAdjacencyMatrix, hB]
      rcases e a with i | k <;> rcases e b with j | l <;> simp
    simp only [Matrix.mulVec, dotProduct, Function.comp_apply, hrow]
    rw [e.sum_comp (fun c => (Matrix.fromBlocks 0 B Bᵀ 0 : Matrix _ _ ℝ) (e a) c * Sum.elim x y c)]
    rcases e a with i | k <;> simp [Fintype.sum_sum_type, Matrix.mulVec, dotProduct]
  -- Lower bound: `(√δ • d, Bᵀ d)` is an eigenvector with eigenvalue `√δ`.
  have hlower : 0 < D.index → D.index ≤ G.adjSpectralRadius ^ 2 := fun hpos => by
    have heig : G.adjMatrix ℝ *ᵥ (Sum.elim (Real.sqrt D.index • d) (Bᵀ *ᵥ d) ∘ e) =
        Real.sqrt D.index • (Sum.elim (Real.sqrt D.index • d) (Bᵀ *ᵥ d) ∘ e) := by
      rw [hact, hBB, Matrix.mulVec_smul]
      funext a; simp only [Function.comp_apply, Pi.smul_apply]
      rcases e a with i | k
      · simp only [Sum.elim_inl, Pi.smul_apply, smul_eq_mul]
        rw [← mul_assoc, Real.mul_self_sqrt hδ]
      · simp only [Sum.elim_inr, Pi.smul_apply, smul_eq_mul]
    have hne : (Sum.elim (Real.sqrt D.index • d) (Bᵀ *ᵥ d) ∘ e) ≠ 0 := fun h0 => by
      have h1 := congrFun h0 (e.symm (Sum.inl (SimpleClasses.classOf (𝟙_ C))))
      simp only [Function.comp_apply, Equiv.apply_symm_apply, Sum.elim_inl, Pi.smul_apply,
        smul_eq_mul, Pi.zero_apply] at h1
      exact (mul_pos (Real.sqrt_pos.mpr hpos) (hd_pos _)).ne' h1
    have hle := Matrix.abs_le_realSpectralRadius_of_mulVec_eq_smul hne heig
    rw [abs_of_nonneg (Real.sqrt_nonneg _)] at hle
    calc D.index = Real.sqrt D.index ^ 2 := (Real.sq_sqrt hδ).symm
      _ ≤ G.adjSpectralRadius ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
  -- Upper bound: pair a nonnegative Perron eigenvector of `G` with `d`.
  obtain ⟨u, hu_nonneg, hu_unit, hu_eig⟩ := G.exists_unit_nonneg_eigenvector_adjSpectralRadius
  set x : SimpleClasses C → ℝ := fun i => u (e.symm (Sum.inl i)) with hx
  set y : D.Odd → ℝ := fun k => u (e.symm (Sum.inr k)) with hy
  have hu_eq : u = Sum.elim x y ∘ e := by
    funext a
    rw [Function.comp_apply, ← e.symm_apply_apply a]
    rcases e a with i | k <;> simp [hx, hy]
  rw [hu_eq, hact] at hu_eig
  have hBy : B *ᵥ y = G.adjSpectralRadius • x := by
    funext i; simpa using congrFun hu_eig (e.symm (Sum.inl i))
  have hBx : Bᵀ *ᵥ x = G.adjSpectralRadius • y := by
    funext k; simpa using congrFun hu_eig (e.symm (Sum.inr k))
  have hpair : D.index * (d ⬝ᵥ x) = G.adjSpectralRadius ^ 2 * (d ⬝ᵥ x) := by
    calc D.index * (d ⬝ᵥ x) = (B *ᵥ (Bᵀ *ᵥ d)) ⬝ᵥ x := by rw [hBB, smul_dotProduct, smul_eq_mul]
      _ = d ⬝ᵥ (B *ᵥ (Bᵀ *ᵥ x)) := by
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
            ← Matrix.mulVec_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]
      _ = G.adjSpectralRadius ^ 2 * (d ⬝ᵥ x) := by
          rw [hBx, Matrix.mulVec_smul, hBy, smul_smul, dotProduct_smul, smul_eq_mul, sq]
  by_cases hdx : d ⬝ᵥ x = 0
  · -- Then `x = 0`, so `ρ • y = 0` with `y ≠ 0`, forcing `ρ = 0` and hence `δ = 0`.
    have hx0 : x = 0 := by
      funext i
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ => mul_nonneg (hd_pos j).le (hu_nonneg _))).mp hdx i (Finset.mem_univ i)
      exact (mul_eq_zero.mp hterm).resolve_left (hd_pos i).ne'
    have hρ : G.adjSpectralRadius = 0 := by
      by_contra hρ
      have hy0 : y = 0 := by
        have h0 : G.adjSpectralRadius • y = 0 := by rw [← hBx, hx0, Matrix.mulVec_zero]
        exact (smul_eq_zero.mp h0).resolve_left hρ
      have : u = 0 := by
        rw [hu_eq, hx0, hy0]; funext a
        rw [Function.comp_apply]; cases e a <;> rfl
      rw [this, dotProduct_zero] at hu_unit
      exact zero_ne_one hu_unit
    rcases hδ.eq_or_lt with h0 | hpos
    · rw [← h0, hρ]; norm_num
    · have := hlower hpos; rw [hρ] at this; nlinarith
  · exact mul_right_cancel₀ hdx hpair

/-- If `G` is the principal graph of a finite-depth subfactor whose principal even part satisfies
`ENOCyclotomic`, then `ρ(G)^2` is a cyclotomic integer. -/
theorem FiniteDepthSubfactorData.IsPrincipalGraph.isCyclotomicInt_sq_adjSpectralRadius
    {D : FiniteDepthSubfactorData.{u, v, w} C} {W : Type*} [Fintype W] {G : SimpleGraph W}
    [DecidableRel G.Adj] (h : D.IsPrincipalGraph G) (hENO : ENOCyclotomic.{u, v, w} C) :
    IsCyclotomicInt ((G.adjSpectralRadius : ℂ) ^ 2) := by
  rw [show ((G.adjSpectralRadius : ℂ) ^ 2) = (D.index : ℂ) by rw [h.index_eq]; push_cast; rfl]
  exact D.index_isCyclotomicInt hENO

end SubfactorTheorems

/-! ### Non-vacuity: subfactor data on the category of vector spaces -/

section NonVacuity

private noncomputable def mkFDRepUnitSubfactor (X : FDRep ℂ Unit) (Odd : Type)
    [Fintype Odd] [DecidableEq Odd] (c m : ℕ) (hm : Fintype.card Odd * (c * c) = m)
    (hX : SplitK0.of X = (m : ℤ) • (1 : SplitK0.{0} (FDRep ℂ Unit))) :
    letI : Fintype (SimpleClasses (FDRep ℂ Unit)) := Fintype.ofFinite _
    letI : DecidableEq (SimpleClasses (FDRep ℂ Unit)) := Classical.decEq _
    FiniteDepthSubfactorData.{1, 0, 0} (FDRep ℂ Unit) :=
  letI : Fintype (SimpleClasses (FDRep ℂ Unit)) := Fintype.ofFinite _
  letI : DecidableEq (SimpleClasses (FDRep ℂ Unit)) := Classical.decEq _
  { genObj := X, Odd := Odd, biadj := Matrix.of fun _ _ => c
    biadj_mul_transpose_eq := by
      ext U S
      rw [simpleClasses_fdRepUnit_eq_unit U, simpleClasses_fdRepUnit_eq_unit S]
      have hlhs : ((Matrix.of (fun (_ : SimpleClasses (FDRep ℂ Unit)) (_ : Odd) => c) *
          (Matrix.of (fun (_ : SimpleClasses (FDRep ℂ Unit)) (_ : Odd) => c))ᵀ).map
            (Nat.cast : ℕ → ℤ))
          (SimpleClasses.classOf (𝟙_ (FDRep ℂ Unit)))
          (SimpleClasses.classOf (𝟙_ (FDRep ℂ Unit))) = (m : ℤ) := by
        simp [Matrix.mul_apply, Function.swap, ← hm]
      rw [hlhs, Algebra.leftMulMatrix_eq_repr_mul, ← SplitK0.one_eq_simpleBasis, mul_one, hX,
        SplitK0.one_eq_simpleBasis, map_zsmul, Module.Basis.repr_self]; simp }

/-- **Unconditional non-vacuity of `FiniteDepthSubfactorData`**: the `A₃` principal graph
(`B = [[1, 1]]`, `X = 𝟙 ⊞ 𝟙`) on `FDRep ℂ Unit` has index `2 = 4 cos(π/4)^2`. -/
noncomputable def subfactorWitnessA3 :
    letI : Fintype (SimpleClasses (FDRep ℂ Unit)) := Fintype.ofFinite _
    letI : DecidableEq (SimpleClasses (FDRep ℂ Unit)) := Classical.decEq _
    FiniteDepthSubfactorData.{1, 0, 0} (FDRep ℂ Unit) :=
  mkFDRepUnitSubfactor (𝟙_ (FDRep ℂ Unit) ⊞ 𝟙_ (FDRep ℂ Unit)) (Fin 2) 1 2 (by simp)
    (by simp [SplitK0.of_biprod, ← SplitK0.one_def, zsmul_eq_mul]; ring)

/-- The `A₃` subfactor witness has index `2 = 4 cos(π/4)^2`. -/
theorem subfactorWitnessA3_index :
    letI : Fintype (SimpleClasses (FDRep ℂ Unit)) := Fintype.ofFinite _
    letI : DecidableEq (SimpleClasses (FDRep ℂ Unit)) := Classical.decEq _
    subfactorWitnessA3.index = 2 ∧
      subfactorWitnessA3.index = 4 * Real.cos (Real.pi / (4 : ℕ)) ^ 2 := by
  let _ : Fintype (SimpleClasses (FDRep ℂ Unit)) := Fintype.ofFinite _
  let _ : DecidableEq (SimpleClasses (FDRep ℂ Unit)) := Classical.decEq _
  have h2 : subfactorWitnessA3.index = 2 := by
    simp [FiniteDepthSubfactorData.index, subfactorWitnessA3, mkFDRepUnitSubfactor]; norm_num
  refine ⟨h2, ?_⟩
  rw [h2, Nat.cast_ofNat, Real.cos_pi_div_four]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num); nlinarith

/-- **Index-4 boundary witness for Lemma 3.0.9**: `X = (𝟙 ⊞ 𝟙) ⊞ (𝟙 ⊞ 𝟙)` with `B = [[2]]` has
index `4 = 4 cos(π/1)^2` (attaining `n = 1`). -/
noncomputable def subfactorWitnessIndex4 :
    letI : Fintype (SimpleClasses (FDRep ℂ Unit)) := Fintype.ofFinite _
    letI : DecidableEq (SimpleClasses (FDRep ℂ Unit)) := Classical.decEq _
    FiniteDepthSubfactorData.{1, 0, 0} (FDRep ℂ Unit) :=
  mkFDRepUnitSubfactor
    ((𝟙_ (FDRep ℂ Unit) ⊞ 𝟙_ (FDRep ℂ Unit)) ⊞ (𝟙_ (FDRep ℂ Unit) ⊞ 𝟙_ (FDRep ℂ Unit)))
    Unit 2 4 (by simp)
    (by simp [SplitK0.of_biprod, ← SplitK0.one_def, zsmul_eq_mul]; ring)

/-- The index-4 witness attains `[B : A] = 4 = 4 cos(π/1)^2`. -/
theorem subfactorWitnessIndex4_index :
    letI : Fintype (SimpleClasses (FDRep ℂ Unit)) := Fintype.ofFinite _
    letI : DecidableEq (SimpleClasses (FDRep ℂ Unit)) := Classical.decEq _
    subfactorWitnessIndex4.index = 4 ∧
      subfactorWitnessIndex4.index = 4 * Real.cos (Real.pi / (1 : ℕ)) ^ 2 := by
  let _ : Fintype (SimpleClasses (FDRep ℂ Unit)) := Fintype.ofFinite _
  let _ : DecidableEq (SimpleClasses (FDRep ℂ Unit)) := Classical.decEq _
  have h4 : subfactorWitnessIndex4.index = 4 := by
    simp [FiniteDepthSubfactorData.index, subfactorWitnessIndex4, mkFDRepUnitSubfactor]; norm_num
  exact ⟨h4, by simp [h4]⟩

end NonVacuity

end Papers.arxiv_1004_0665
