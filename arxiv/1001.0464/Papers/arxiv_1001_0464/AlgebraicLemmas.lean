module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Kowalczyk, Jin-Yi Cai, "Holant
   Problems for Regular Graphs with Complex Edge Functions", arXiv:1001.0464v2,
   https://arxiv.org/abs/1001.0464v2. Original paper copyright (c) 2010 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Complex.Arg
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Finset.Card
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Linear-Algebraic, Eigenvalue, and Eigenvalue-Shifted-Pair Lemmas

Formalizes the linear-algebraic and complex-polynomial lemmas from Sections 3 and 4 of
Kowalczyk and Cai (`arXiv:1001.0464`):

* `lemma_linAlg` (`Kowalczyk.tex:455-468`, `\label{linAlg}`): existence of a finisher producing
  `n` pairwise linearly independent vectors within `n^3 + 1` iterations.
* `lemma_starterCriterion` (`Kowalczyk.tex:1194-1196`, `\label{starterCriterion}`): Krylov
  determinant criterion for non-orthogonality to all row eigenvectors.
* `not_colEigenvector_pow_of_eigenvalue_ratio` (`Kowalczyk.tex:797-812`): non-root-of-unity
  eigenvalue ratio + row-eigenvector non-orthogonality implies `s` is never an eigenvector of
  `M ^ k` (`k ≥ 1`).
* `lemma_relaxedUnary` (`Kowalczyk.tex:1054-1059`, `\label{relaxedUnary}`): equal-norm root
  criteria for monic quadratic complex polynomials.
* `lemma_relaxedBinary` (`Kowalczyk.tex:1064-1067`, `\label{relaxedBinary}`): equal-norm root
  criterion for monic cubic complex polynomials.
* `IsEigenvalueShiftedPair` (`Kowalczyk.tex:1078-1082`), `lemma_eigenvalueShift`
  (`Kowalczyk.tex:1091-1097`, `\label{eigenvalueShift}`), and `corollary_ESP`
  (`Kowalczyk.tex:1116-1121`, `\label{ESP}`).
* `coordinate_change_XZ` (`Kowalczyk.tex:1427-1448`): equivalence between `(X, Y)` and `(X, Z)`
  tractability categories.
-/

public section

namespace Papers.arxiv_1001_0464

open scoped Matrix ComplexConjugate

/-! ### Row Spaces, Linear Independence, and Lemma `linAlg` -/

/-- Two vectors in a vector space are linearly independent iff no nonzero linear combination
vanishes (equivalently, `![u, v]` is linearly independent over `ℂ`). -/
@[expose] def PairwiseLinIndep {ι : Type*} (u v : ι → ℂ) : Prop :=
  LinearIndependent ℂ ![u, v]

/-- Equivalent characterization of `PairwiseLinIndep` on `Fin 2 → ℂ` via the `2 × 2` determinant. -/
theorem pairwiseLinIndep_fin2_iff (u v : Fin 2 → ℂ) :
    PairwiseLinIndep u v ↔ u 0 * v 1 - u 1 * v 0 ≠ 0 := by
  constructor
  · intro h hdet
    by_cases hu : u = 0
    · have h0 := h.ne_zero (0 : Fin 2)
      simp [hu] at h0
    · by_cases hu0 : u 0 = 0
      · have hu1 : u 1 ≠ 0 := by
          intro h1
          apply hu
          ext i; fin_cases i <;> assumption
        have hv0 : v 0 = 0 := by
          have : -(u 1 * v 0) = 0 := by simpa [hu0] using hdet
          exact (mul_eq_zero.mp (neg_eq_zero.mp this)).resolve_left hu1
        have hlin : (v 1) • u + (-u 1) • v = 0 := by
          ext i; fin_cases i
          · simp [hu0, hv0]
          · simp; ring
        have hc := Fintype.linearIndependent_iff.mp h ![v 1, -u 1] (by
          simpa [Fin.sum_univ_two] using hlin) 1
        exact hu1 (neg_eq_zero.mp hc)
      · have hlin : (v 0) • u + (-u 0) • v = 0 := by
          ext i; fin_cases i
          · simp; ring
          · simp; linear_combination -hdet
        have hc := Fintype.linearIndependent_iff.mp h ![v 0, -u 0] (by
          simpa [Fin.sum_univ_two] using hlin) 1
        exact hu0 (neg_eq_zero.mp hc)
  · intro hdet
    rw [PairwiseLinIndep, Fintype.linearIndependent_iff]
    intro g hg i
    have h0 : g 0 * u 0 + g 1 * v 0 = 0 := by
      have := congrFun hg 0
      simpa [Fin.sum_univ_two] using this
    have h1 : g 0 * u 1 + g 1 * v 1 = 0 := by
      have := congrFun hg 1
      simpa [Fin.sum_univ_two] using this
    fin_cases i
    · have : g 0 * (u 0 * v 1 - u 1 * v 0) = 0 := by linear_combination v 1 * h0 - v 0 * h1
      exact (mul_eq_zero.mp this).resolve_right hdet
    · have : g 1 * (u 0 * v 1 - u 1 * v 0) = 0 := by linear_combination u 0 * h1 - u 1 * h0
      exact (mul_eq_zero.mp this).resolve_right hdet

/-- Row space of a matrix `F : Matrix (Fin m) (Fin n) ℂ` as a submodule of `Fin n → ℂ`. -/
@[expose] def rowSpace {m n : ℕ} (F : Matrix (Fin m) (Fin n) ℂ) : Submodule ℂ (Fin n → ℂ) :=
  Submodule.span ℂ (Set.range (fun i : Fin m => fun j : Fin n => F i j))

theorem rank_eq_finrank_rowSpace {m n : ℕ} (F : Matrix (Fin m) (Fin n) ℂ) :
    F.rank = Module.finrank ℂ (rowSpace F) := by
  rw [Matrix.rank_eq_finrank_span_row, rowSpace]; rfl

theorem finrank_rowSpace_eq_of_linearIndependent {m n : ℕ} {F : Matrix (Fin m) (Fin n) ℂ}
    (hli : LinearIndependent ℂ (fun i : Fin m => fun j : Fin n => F i j)) :
    Module.finrank ℂ (rowSpace F) = m := by
  rw [rowSpace, finrank_span_eq_card hli, Fintype.card_fin]

theorem mem_rowSpace_iff {m n : ℕ} (F : Matrix (Fin m) (Fin n) ℂ) (v : Fin n → ℂ) :
    v ∈ rowSpace F ↔ ∃ w : Fin m → ℂ, w ᵥ* F = v := by
  rw [rowSpace, Submodule.mem_span_range_iff_exists_fun]
  constructor <;> rintro ⟨w, hw⟩ <;> refine ⟨w, ?_⟩
  · ext j; rw [← hw]; simp [Matrix.vecMul, dotProduct]
  · ext j; rw [← hw]; simp [Matrix.vecMul, dotProduct]

private lemma not_linIndep_iff_span_eq {ι : Type*} (u v : ι → ℂ) :
    ¬ PairwiseLinIndep u v ↔
      u = 0 ∨ v = 0 ∨
        Submodule.span ℂ ({u} : Set (ι → ℂ)) = Submodule.span ℂ ({v} : Set (ι → ℂ)) := by
  constructor
  · intro h
    by_cases hu : u = 0
    · exact Or.inl hu
    by_cases hv : v = 0
    · exact Or.inr (Or.inl hv)
    right; right
    rw [PairwiseLinIndep, Fintype.linearIndependent_iff] at h
    push Not at h
    obtain ⟨g, hsum, i, hi⟩ := h
    rw [Fin.sum_univ_two] at hsum
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hsum
    have hg0 : g 0 ≠ 0 := by
      intro h0
      rw [h0, zero_smul, zero_add] at hsum
      have hg1 : g 1 = 0 := (smul_eq_zero.mp hsum).resolve_right hv
      fin_cases i <;> contradiction
    have hg1 : g 1 ≠ 0 := by
      intro h1
      rw [h1, zero_smul, add_zero] at hsum
      exact hg0 ((smul_eq_zero.mp hsum).resolve_right hu)
    have huv : u = (-(g 0)⁻¹ * g 1) • v := by
      have h1 : g 0 • u = -(g 1 • v) := eq_neg_of_add_eq_zero_left hsum
      calc u = (g 0)⁻¹ • (g 0 • u) := by rw [inv_smul_smul₀ hg0]
        _ = (g 0)⁻¹ • (-(g 1 • v)) := by rw [h1]
        _ = (-(g 0)⁻¹ * g 1) • v := by simp [smul_neg, mul_smul]
    have hvu : v = (-(g 1)⁻¹ * g 0) • u := by
      have h1 : g 1 • v = -(g 0 • u) := eq_neg_of_add_eq_zero_right hsum
      calc v = (g 1)⁻¹ • (g 1 • v) := by rw [inv_smul_smul₀ hg1]
        _ = (g 1)⁻¹ • (-(g 0 • u)) := by rw [h1]
        _ = (-(g 1)⁻¹ * g 0) • u := by simp [smul_neg, mul_smul]
    apply le_antisymm
    · rw [Submodule.span_singleton_le_iff_mem, huv]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton v))
    · rw [Submodule.span_singleton_le_iff_mem, hvu]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton u))
  · rintro (rfl | rfl | hspan) hli
    · exact hli.ne_zero (0 : Fin 2) rfl
    · exact hli.ne_zero (1 : Fin 2) rfl
    · have hu : u ∈ Submodule.span ℂ ({v} : Set (ι → ℂ)) := by
        rw [← hspan]; exact Submodule.subset_span (Set.mem_singleton u)
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hu
      have h0 := Fintype.linearIndependent_iff.mp hli ![1, -c] (by
        simp [Fin.sum_univ_two, hc, neg_smul]) 0
      exact one_ne_zero h0

private lemma exists_finisher_linIndep_pair {F : Fin 3 → Matrix (Fin 2) (Fin 3) ℂ}
    (hRank : ∀ i, (F i).rank = 2)
    (hInter : ⨅ i : Fin 3, rowSpace (F i) = ⊥)
    {u v : Fin 3 → ℂ} (huv : PairwiseLinIndep u v) :
    ∃ i : Fin 3, PairwiseLinIndep ((F i) *ᵥ u) ((F i) *ᵥ v) := by
  -- Define N : Matrix (Fin 3) (Fin 2) ℂ with columns u, v
  let N : Matrix (Fin 3) (Fin 2) ℂ := Matrix.of fun r c => if c = 0 then u r else v r
  -- Every row of F i is in rowSpace (F i); we find w ≠ 0 orthogonal to u and v (i.e. ker Nᵀ)
  -- Since ker(Nᵀ) has dimension 1, it is generated by a single nonzero vector w₀.
  have hN_lin : LinearIndependent ℂ (fun c : Fin 2 => fun r : Fin 3 => N r c) := by
    have heq : (fun c : Fin 2 => fun r : Fin 3 => N r c) = ![u, v] := by
      ext c r
      fin_cases c <;> simp [N]
    rw [heq]
    exact huv
  -- Consider the linear map L : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ), w ↦ Nᵀ *ᵥ w = ![w ⬝ᵥ u, w ⬝ᵥ v]
  let L : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) := Matrix.mulVecLin Nᵀ
  have hL_range : Module.finrank ℂ (LinearMap.range L) = 2 := by
    have hrk : Nᵀ.rank = 2 := by
      rw [Matrix.rank_transpose, Matrix.rank]
      have hrange : LinearMap.range N.mulVecLin =
          Submodule.span ℂ (Set.range fun c => fun r => N r c) := by
        ext x
        simp only [LinearMap.mem_range, Matrix.mulVecLin_apply,
          Submodule.mem_span_range_iff_exists_fun]
        constructor <;> rintro ⟨y, hy⟩ <;> refine ⟨y, ?_⟩
        · ext r; rw [← hy]; simp [Matrix.mulVec, dotProduct, mul_comm]
        · ext r; rw [← hy]; simp [Matrix.mulVec, dotProduct, mul_comm]
      rw [hrange, finrank_span_eq_card hN_lin, Fintype.card_fin]
    simpa [L, Matrix.rank] using hrk
  have hL_ker : Module.finrank ℂ (LinearMap.ker L) = 1 := by
    have hnull := LinearMap.finrank_range_add_finrank_ker L
    rw [hL_range, Module.finrank_fin_fun] at hnull
    omega
  obtain ⟨w₀, hw₀_mem, hw₀_ne⟩ : ∃ w₀ ∈ LinearMap.ker L, w₀ ≠ 0 := by
    have hne : LinearMap.ker L ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at hL_ker
      omega
    exact Submodule.exists_mem_ne_zero_of_ne_bot hne
  -- w₀ cannot belong to all three row spaces
  have hnotall : ¬ ∀ i : Fin 3, w₀ ∈ rowSpace (F i) := by
    intro hall
    have hle : Submodule.span ℂ {w₀} ≤ ⨅ i : Fin 3, rowSpace (F i) :=
      le_iInf fun i => by rw [Submodule.span_singleton_le_iff_mem]; exact hall i
    rw [hInter] at hle
    have h0 : w₀ ∈ (⊥ : Submodule ℂ (Fin 3 → ℂ)) :=
      hle (Submodule.subset_span (Set.mem_singleton w₀))
    rw [Submodule.mem_bot] at h0
    exact hw₀_ne h0
  push Not at hnotall
  obtain ⟨i, hi⟩ := hnotall
  refine ⟨i, ?_⟩
  -- Show (F i *ᵥ u) and (F i *ᵥ v) are linearly independent:
  -- equivalently, ker((F i * N)ᵀ) = ⊥, i.e., if y ᵥ* (F i * N) = 0 then y = 0.
  have hker_zero : ∀ y : Fin 2 → ℂ, y ᵥ* (F i * N) = 0 → y = 0 := by
    intro y hy
    have h1 : (y ᵥ* F i) ∈ LinearMap.ker L := by
      rw [LinearMap.mem_ker]
      change Nᵀ *ᵥ (y ᵥ* F i) = 0
      rw [Matrix.mulVec_transpose, Matrix.vecMul_vecMul]
      exact hy
    -- Since dim ker L = 1 and w₀ ≠ 0 in ker L, ker L = span {w₀}
    have hspan_ker : LinearMap.ker L = Submodule.span ℂ {w₀} := by
      symm
      apply Submodule.eq_of_le_of_finrank_eq
      · rw [Submodule.span_singleton_le_iff_mem]; exact hw₀_mem
      · rw [finrank_span_singleton hw₀_ne, hL_ker]
    rw [hspan_ker, Submodule.mem_span_singleton] at h1
    obtain ⟨c, hc⟩ := h1
    have hc0 : c = 0 := by
      by_contra hne
      apply hi
      have hmem : c • w₀ ∈ rowSpace (F i) := by
        rw [hc]
        exact (mem_rowSpace_iff (F i) (y ᵥ* F i)).mpr ⟨y, rfl⟩
      simpa [inv_smul_smul₀ hne] using Submodule.smul_mem (rowSpace (F i)) c⁻¹ hmem
    have hyF : y ᵥ* F i = 0 := by rw [← hc, hc0, zero_smul]
    -- Since rank (F i) = 2, ker (F i)ᵀ = ⊥, so y = 0
    have hkerF : LinearMap.ker (F i)ᵀ.mulVecLin = ⊥ := by
      have htr : Module.finrank ℂ (LinearMap.range (F i)ᵀ.mulVecLin) = 2 := by
        change (F i)ᵀ.rank = 2
        rw [Matrix.rank_transpose]
        exact hRank i
      have hnull := LinearMap.finrank_range_add_finrank_ker (F i)ᵀ.mulVecLin
      rw [htr, Module.finrank_fin_fun] at hnull
      exact Submodule.finrank_eq_zero.mp (by omega)
    have hyker : y ∈ LinearMap.ker (F i)ᵀ.mulVecLin := by
      rw [LinearMap.mem_ker]
      change (F i)ᵀ *ᵥ y = 0
      rw [Matrix.mulVec_transpose]
      exact hyF
    rw [hkerF, Submodule.mem_bot] at hyker
    exact hyker
  -- Convert row-kernel triviality of F i * N to PairwiseLinIndep (F i *ᵥ u) (F i *ᵥ v)
  rw [pairwiseLinIndep_fin2_iff]
  intro hdet
  have hFN_det : (F i * N).det = 0 := by
    rw [Matrix.det_fin_two]
    have h00 : (F i * N) 0 0 = (F i *ᵥ u) 0 := by
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, N]
    have h01 : (F i * N) 0 1 = (F i *ᵥ v) 0 := by
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, N]
    have h10 : (F i * N) 1 0 = (F i *ᵥ u) 1 := by
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, N]
    have h11 : (F i * N) 1 1 = (F i *ᵥ v) 1 := by
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, N]
    rw [h00, h01, h10, h11]
    linear_combination hdet
  have htr_det : (F i * N)ᵀ.det = 0 := by rw [Matrix.det_transpose]; exact hFN_det
  obtain ⟨y, hy_ne, hy_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr htr_det
  apply hy_ne
  apply hker_zero y
  ext c
  simpa [Matrix.mulVec, Matrix.vecMul, dotProduct, mul_comm] using congrFun hy_zero c

/-- **Lemma `linAlg`** (`Kowalczyk.tex:455-468`, index-set form):
If `M ∈ ℂ^{3 × 3}` is nonsingular, `s ≠ 0` is not a column eigenvector of `M ^ k` for any `k ≥ 1`,
and `F₀, F₁, F₂ ∈ ℂ^{2 × 3}` have rank 2 with trivial row-space intersection, then for every `n`
there exist `i : Fin 3` and `S ⊆ Fin (n ^ 3 + 1)` with `S.card ≥ n` such that the vectors
`F i *ᵥ (M ^ k *ᵥ s)` (`k ∈ S`) are pairwise linearly independent. -/
theorem lemma_linAlg_indices {M : Matrix (Fin 3) (Fin 3) ℂ} (hM : IsUnit M.det)
    {s : Fin 3 → ℂ} (hs : s ≠ 0)
    (hNoEig : ∀ k : ℕ, 1 ≤ k → ∀ c : ℂ, M ^ k *ᵥ s ≠ c • s)
    {F : Fin 3 → Matrix (Fin 2) (Fin 3) ℂ}
    (hRank : ∀ i, (F i).rank = 2)
    (hInter : ⨅ i : Fin 3, rowSpace (F i) = ⊥)
    (n : ℕ) :
    ∃ (i : Fin 3) (S : Finset (Fin (n ^ 3 + 1))),
      n ≤ S.card ∧
      (S : Set (Fin (n ^ 3 + 1))).Pairwise fun k k' =>
        PairwiseLinIndep (F i *ᵥ (M ^ k.val *ᵥ s)) (F i *ᵥ (M ^ k'.val *ᵥ s)) := by
  classical
  -- First show M ^ j *ᵥ s and M ^ k *ᵥ s are linearly independent for j ≠ k
  have hPair : ∀ j k : ℕ, j ≠ k → PairwiseLinIndep (M ^ j *ᵥ s) (M ^ k *ᵥ s) := by
    intro j k hjk
    wlog hlt : j < k generalizing j k
    · have hgt : k < j := lt_of_le_of_ne (not_lt.mp hlt) hjk.symm
      have hli := this k j hjk.symm hgt
      rw [PairwiseLinIndep, Fintype.linearIndependent_iff] at hli ⊢
      intro g hg idx
      have hg' : ∑ x : Fin 2, (![g 1, g 0] x) • (![M ^ k *ᵥ s, M ^ j *ᵥ s] x) = 0 := by
        rw [Fin.sum_univ_two] at hg ⊢
        simpa [add_comm] using hg
      have h0 := hli ![g 1, g 0] hg' 0
      have h1 := hli ![g 1, g 0] hg' 1
      fin_cases idx <;> simpa using ‹_›
    · rw [PairwiseLinIndep, Fintype.linearIndependent_iff]
      intro g hg idx
      rw [Fin.sum_univ_two] at hg
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hg
      have hMj_unit : IsUnit (M ^ j).det := by
        rw [Matrix.det_pow]; exact hM.pow j
      have hmul : (M ^ j) *ᵥ (g 0 • s + g 1 • (M ^ (k - j) *ᵥ s)) = 0 := by
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
          ← pow_add, Nat.add_sub_cancel' hlt.le]
        exact hg
      have hinner : g 0 • s + g 1 • (M ^ (k - j) *ᵥ s) = 0 := by
        have hinv := congrArg ((M ^ j)⁻¹ *ᵥ ·) hmul
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hMj_unit, Matrix.one_mulVec,
          Matrix.mulVec_zero] at hinv
        exact hinv
      by_cases hg1 : g 1 = 0
      · rw [hg1, zero_smul, add_zero] at hinner
        have hg0 : g 0 = 0 := (smul_eq_zero.mp hinner).resolve_right hs
        fin_cases idx <;> assumption
      · exfalso
        have heq : M ^ (k - j) *ᵥ s = (-(g 1)⁻¹ * g 0) • s := by
          have h1 : g 1 • (M ^ (k - j) *ᵥ s) = -(g 0 • s) := eq_neg_of_add_eq_zero_right hinner
          calc M ^ (k - j) *ᵥ s = (g 1)⁻¹ • (g 1 • (M ^ (k - j) *ᵥ s)) := by
                rw [inv_smul_smul₀ hg1]
            _ = (g 1)⁻¹ • (-(g 0 • s)) := by rw [h1]
            _ = (-(g 1)⁻¹ * g 0) • s := by simp [smul_neg, mul_smul]
        exact hNoEig (k - j) (by omega) (-(g 1)⁻¹ * g 0) heq
  -- For each i : Fin 3, color k by the subspace span {F i *ᵥ (M ^ k *ᵥ s)}
  let color : Fin 3 → Fin (n ^ 3 + 1) → Submodule ℂ (Fin 2 → ℂ) :=
    fun i k => Submodule.span ℂ {F i *ᵥ (M ^ k.val *ᵥ s)}
  -- If some i has ≥ n nonzero colors, picking one representative per nonzero color gives S
  by_cases hex : ∃ i : Fin 3,
      n ≤ ((Finset.univ.image (color i)).erase ⊥).card
  · obtain ⟨i, hi⟩ := hex
    let C := (Finset.univ.image (color i)).erase ⊥
    have hmem : ∀ W ∈ C, ∃ k : Fin (n ^ 3 + 1), color i k = W := fun W hW => by
      obtain ⟨k, _, hk⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hW)
      exact ⟨k, hk⟩
    choose rep hrep using fun W (hW : W ∈ C) => hmem W hW
    let S : Finset (Fin (n ^ 3 + 1)) := C.attach.image fun W => rep W.1 W.2
    refine ⟨i, S, ?_, ?_⟩
    · have hinj : Set.InjOn (fun W : {x // x ∈ C} => rep W.1 W.2)
          (C.attach : Set {x // x ∈ C}) := by
        intro W₁ _ W₂ _ hEq
        dsimp only at hEq
        ext
        rw [← hrep W₁.1 W₁.2, ← hrep W₂.1 W₂.2, hEq]
      rw [Finset.card_image_of_injOn hinj, Finset.card_attach]
      exact hi
    · intro k₁ hk₁ k₂ hk₂ hne
      obtain ⟨W₁, _, rfl⟩ := Finset.mem_image.mp hk₁
      obtain ⟨W₂, _, rfl⟩ := Finset.mem_image.mp hk₂
      have hWne : W₁.1 ≠ W₂.1 := fun h => hne (by cases W₁; cases W₂; simp only at h; subst h; rfl)
      have h1ne : F i *ᵥ (M ^ (rep W₁.1 W₁.2).val *ᵥ s) ≠ 0 := by
        intro hz
        have hbot : color i (rep W₁.1 W₁.2) = ⊥ := by
          change Submodule.span ℂ {F i *ᵥ (M ^ (rep W₁.1 W₁.2).val *ᵥ s)} = ⊥
          rw [hz, Submodule.span_singleton_eq_bot]
        rw [hrep W₁.1 W₁.2] at hbot
        exact (Finset.ne_of_mem_erase W₁.2) hbot
      have h2ne : F i *ᵥ (M ^ (rep W₂.1 W₂.2).val *ᵥ s) ≠ 0 := by
        intro hz
        have hbot : color i (rep W₂.1 W₂.2) = ⊥ := by
          change Submodule.span ℂ {F i *ᵥ (M ^ (rep W₂.1 W₂.2).val *ᵥ s)} = ⊥
          rw [hz, Submodule.span_singleton_eq_bot]
        rw [hrep W₂.1 W₂.2] at hbot
        exact (Finset.ne_of_mem_erase W₂.2) hbot
      by_contra hdep
      rcases (not_linIndep_iff_span_eq _ _).mp hdep with h | h | hsp
      · exact h1ne h
      · exact h2ne h
      · exact hWne (by rw [← hrep W₁.1 W₁.2, ← hrep W₂.1 W₂.2]; exact hsp)
  · -- Contradiction by pigeonhole!
    exfalso
    push Not at hex
    have hcard_i : ∀ i : Fin 3, (Finset.univ.image (color i)).card ≤ n := fun i => by
      have hlt := hex i
      by_cases hmem : (⊥ : Submodule ℂ (Fin 2 → ℂ)) ∈ Finset.univ.image (color i)
      · have h1 := Finset.card_erase_of_mem hmem
        omega
      · rw [Finset.erase_eq_of_notMem hmem] at hlt
        omega
    let colTuple : Fin (n ^ 3 + 1) → Fin 3 → Submodule ℂ (Fin 2 → ℂ) :=
      fun k i => color i k
    let target : Finset (Fin 3 → Submodule ℂ (Fin 2 → ℂ)) :=
      Fintype.piFinset fun i => Finset.univ.image (color i)
    have hmaps : ∀ k ∈ (Finset.univ : Finset (Fin (n ^ 3 + 1))), colTuple k ∈ target := fun k _ =>
      Fintype.mem_piFinset.mpr fun i => Finset.mem_image_of_mem _ (Finset.mem_univ k)
    have hcard_target : target.card < (Finset.univ : Finset (Fin (n ^ 3 + 1))).card := by
      rw [Fintype.card_piFinset, Finset.card_univ, Fintype.card_fin]
      calc ∏ i : Fin 3, (Finset.univ.image (color i)).card
          ≤ ∏ _i : Fin 3, n :=
            Finset.prod_le_prod fun i _ => hcard_i i
        _ = n ^ 3 := by simp
        _ < n ^ 3 + 1 := Nat.lt_succ_self _
    obtain ⟨k₁, _, k₂, _, hne, heq⟩ :=
      Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard_target hmaps
    have hval_ne : k₁.val ≠ k₂.val := fun h => hne (Fin.ext h)
    obtain ⟨i, hi⟩ := exists_finisher_linIndep_pair hRank hInter (hPair k₁.val k₂.val hval_ne)
    have hci : color i k₁ = color i k₂ := congrFun heq i
    exact (not_linIndep_iff_span_eq _ _).mpr (Or.inr (Or.inr hci)) hi

/-- **Lemma `linAlg`** (`Kowalczyk.tex:455-468`, set form):
There exists `i : Fin 3` and a subset `S ⊆ {F i *ᵥ (M ^ k *ᵥ s) | 0 ≤ k ≤ n ^ 3}` of size at
least `n` whose vectors are pairwise linearly independent. -/
theorem lemma_linAlg {M : Matrix (Fin 3) (Fin 3) ℂ} (hM : IsUnit M.det)
    {s : Fin 3 → ℂ} (hs : s ≠ 0)
    (hNoEig : ∀ k : ℕ, 1 ≤ k → ∀ c : ℂ, M ^ k *ᵥ s ≠ c • s)
    {F : Fin 3 → Matrix (Fin 2) (Fin 3) ℂ}
    (hRank : ∀ i, (F i).rank = 2)
    (hInter : ⨅ i : Fin 3, rowSpace (F i) = ⊥)
    (n : ℕ) :
    ∃ (i : Fin 3) (S : Finset (Fin 2 → ℂ)),
      S ⊆ Finset.univ.image (fun k : Fin (n ^ 3 + 1) => F i *ᵥ (M ^ k.val *ᵥ s)) ∧
      n ≤ S.card ∧
      (S : Set (Fin 2 → ℂ)).Pairwise PairwiseLinIndep := by
  classical
  obtain ⟨i, idxS, hcard, hpair⟩ := lemma_linAlg_indices hM hs hNoEig hRank hInter n
  let g : Fin (n ^ 3 + 1) → Fin 2 → ℂ := fun k => F i *ᵥ (M ^ k.val *ᵥ s)
  have hinj : Set.InjOn g (idxS : Set (Fin (n ^ 3 + 1))) := by
    intro k₁ hk₁ k₂ hk₂ heq
    by_contra hne
    have hli := hpair hk₁ hk₂ hne
    dsimp only [g] at heq
    exact (not_linIndep_iff_span_eq _ _).mpr (Or.inr (Or.inr (by rw [heq]))) hli
  refine ⟨i, idxS.image g, Finset.image_subset_image (Finset.subset_univ _), ?_, ?_⟩
  · rw [Finset.card_image_of_injOn hinj]; exact hcard
  · intro u hu v hv huv
    obtain ⟨k₁, hk₁, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨k₂, hk₂, rfl⟩ := Finset.mem_image.mp hv
    exact hpair hk₁ hk₂ fun h => huv (congrArg g h)

/-! ### Krylov Starter Criterion and Non-Root-of-Unity Eigenvalue Criterion -/

/-- The Krylov matrix `[s, M s, M² s, …, M^{n-1} s]`. -/
@[expose] def krylovMatrix {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (s : Fin n → ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun r c => (M ^ c.val *ᵥ s) r

theorem krylovMatrix_entry {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (s : Fin n → ℂ)
    (r c : Fin n) : krylovMatrix M s r c = (M ^ c.val *ᵥ s) r := rfl

/-- **Lemma `starterCriterion`** (`Kowalczyk.tex:1194-1196`):
If `det [s, M s, …, M^{n-1} s] ≠ 0`, then `s` is not orthogonal (under bilinear dot product)
to any row eigenvector of `M`. -/
theorem lemma_starterCriterion {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (s : Fin n → ℂ)
    (hdet : (krylovMatrix M s).det ≠ 0) :
    ∀ (v : Fin n → ℂ) (μ : ℂ), v ≠ 0 → v ᵥ* M = μ • v → v ⬝ᵥ s ≠ 0 := by
  intro v μ hv hveig horth
  have hpow : ∀ k : ℕ, v ᵥ* (M ^ k) = μ ^ k • v := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        rw [pow_succ, ← Matrix.vecMul_vecMul, ih, Matrix.smul_vecMul, hveig, smul_smul,
          ← pow_succ]
  have hvK : v ᵥ* krylovMatrix M s = 0 := by
    ext c
    have h1 : (v ᵥ* krylovMatrix M s) c = v ⬝ᵥ (M ^ c.val *ᵥ s) := by
      simp [Matrix.vecMul, krylovMatrix, dotProduct]
    rw [h1, Matrix.dotProduct_mulVec, hpow c.val, smul_dotProduct, horth, smul_zero, Pi.zero_apply]
  have htr : (krylovMatrix M s)ᵀ *ᵥ v = 0 := by
    ext c
    simpa [Matrix.mulVec, Matrix.vecMul, dotProduct, mul_comm] using congrFun hvK c
  have hdet0 : (krylovMatrix M s)ᵀ.det = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv, htr⟩
  rw [Matrix.det_transpose] at hdet0
  exact hdet hdet0

/-- **Eigenvalue-ratio non-eigenvector criterion** (`Kowalczyk.tex:797-812`):
If `M ∈ ℂ^{n × n}` is nonsingular, `α` and `β` are eigenvalues of `M` whose ratio `α / β` is
not a root of unity, and `s` is not orthogonal to any row eigenvector of `M`, then `s ≠ 0` and
`s` is not a column eigenvector of `M ^ k` for any `k ≥ 1`. -/
theorem not_colEigenvector_pow_of_eigenvalue_ratio {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℂ} (hM : IsUnit M.det)
    {α β : ℂ} (hα : M.charpoly.IsRoot α) (hβ : M.charpoly.IsRoot β)
    (hRatio : ∀ k : ℕ, 1 ≤ k → (α / β) ^ k ≠ 1)
    {s : Fin n → ℂ}
    (hNonOrth : ∀ (v : Fin n → ℂ) (μ : ℂ), v ≠ 0 → v ᵥ* M = μ • v → v ⬝ᵥ s ≠ 0) :
    s ≠ 0 ∧ ∀ k : ℕ, 1 ≤ k → ∀ c : ℂ, M ^ k *ᵥ s ≠ c • s := by
  have exists_row_eig : ∀ μ, M.charpoly.IsRoot μ → ∃ v : Fin n → ℂ, v ≠ 0 ∧ v ᵥ* M = μ • v := by
    intro μ hμ
    have hdet0 : (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - M).det = 0 := by
      have hev := Matrix.eval_charpoly M μ
      rw [Polynomial.IsRoot.def] at hμ
      have hsc : Matrix.scalar (Fin n) μ = μ • (1 : Matrix (Fin n) (Fin n) ℂ) := by
        ext i j; simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]
      rw [← hsc, ← hev, hμ]
    have htr0 : (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - M)ᵀ.det = 0 := by
      rw [Matrix.det_transpose]; exact hdet0
    obtain ⟨v, hv, hmv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr htr0
    refine ⟨v, hv, ?_⟩
    have hvm : v ᵥ* (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - M) = 0 := by
      ext c
      simpa [Matrix.mulVec, Matrix.vecMul, dotProduct, mul_comm] using congrFun hmv c
    rw [Matrix.vecMul_sub, Matrix.vecMul_smul, Matrix.vecMul_one, sub_eq_zero] at hvm
    exact hvm.symm
  obtain ⟨u, hu_ne, hu_eig⟩ := exists_row_eig α hα
  obtain ⟨v, hv_ne, hv_eig⟩ := exists_row_eig β hβ
  have hus : u ⬝ᵥ s ≠ 0 := hNonOrth u α hu_ne hu_eig
  have hvs : v ⬝ᵥ s ≠ 0 := hNonOrth v β hv_ne hv_eig
  have hs_ne : s ≠ 0 := fun hs0 => hus (by simp [hs0])
  have hβ_ne : β ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hv_eig
    have htr : Mᵀ *ᵥ v = 0 := by
      ext c; simpa [Matrix.mulVec, Matrix.vecMul, dotProduct, mul_comm] using congrFun hv_eig c
    have hd : M.det = 0 := by
      rw [← Matrix.det_transpose]
      exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv_ne, htr⟩
    exact hM.ne_zero hd
  have hpow : ∀ (w : Fin n → ℂ) (μ : ℂ), w ᵥ* M = μ • w → ∀ k : ℕ, w ᵥ* (M ^ k) = μ ^ k • w := by
    intro w μ hw k
    induction k with
    | zero => simp
    | succ k ih =>
        rw [pow_succ, ← Matrix.vecMul_vecMul, ih, Matrix.smul_vecMul, hw, smul_smul, ← pow_succ]
  refine ⟨hs_ne, fun k hk c hc => ?_⟩
  have h1 : α ^ k * (u ⬝ᵥ s) = c * (u ⬝ᵥ s) := by
    calc α ^ k * (u ⬝ᵥ s) = (α ^ k • u) ⬝ᵥ s := by simp [smul_dotProduct]
      _ = (u ᵥ* M ^ k) ⬝ᵥ s := by rw [hpow u α hu_eig k]
      _ = u ⬝ᵥ (M ^ k *ᵥ s) := by rw [Matrix.dotProduct_mulVec]
      _ = u ⬝ᵥ (c • s) := by rw [hc]
      _ = c * (u ⬝ᵥ s) := by simp [dotProduct_smul]
  have h2 : β ^ k * (v ⬝ᵥ s) = c * (v ⬝ᵥ s) := by
    calc β ^ k * (v ⬝ᵥ s) = (β ^ k • v) ⬝ᵥ s := by simp [smul_dotProduct]
      _ = (v ᵥ* M ^ k) ⬝ᵥ s := by rw [hpow v β hv_eig k]
      _ = v ⬝ᵥ (M ^ k *ᵥ s) := by rw [Matrix.dotProduct_mulVec]
      _ = v ⬝ᵥ (c • s) := by rw [hc]
      _ = c * (v ⬝ᵥ s) := by simp [dotProduct_smul]
  have hαk : α ^ k = c := mul_right_cancel₀ hus h1
  have hβk : β ^ k = c := mul_right_cancel₀ hvs h2
  apply hRatio k hk
  rw [div_pow, hαk, hβk]
  exact div_self (hβk ▸ pow_ne_zero k hβ_ne)

/-! ### Relaxed Equal-Norm Criteria (Lemmas `relaxedUnary` and `relaxedBinary`) -/

/-- **Lemma `relaxedUnary`** (`Kowalczyk.tex:1054-1059`):
If both roots `μ₁, μ₂` of `x² + B x + C` have the same norm (`‖μ₁‖ = ‖μ₂‖`), then
`B * ‖C‖ = conj B * C` and `B² * conj C = (conj B)² * C`; moreover if `B ≠ 0` and `C ≠ 0`
then `Complex.arg (B ^ 2) = Complex.arg C`. -/
theorem lemma_relaxedUnary {B C μ₁ μ₂ : ℂ}
    (hB : B = -(μ₁ + μ₂)) (hC : C = μ₁ * μ₂) (hnorm : ‖μ₁‖ = ‖μ₂‖) :
    (B * (‖C‖ : ℂ) = conj B * C ∧ B ^ 2 * conj C = (conj B) ^ 2 * C) ∧
      (B ≠ 0 → C ≠ 0 → Complex.arg (B ^ 2) = Complex.arg C) := by
  have h1 : B * (‖C‖ : ℂ) = conj B * C := by
    have hmul : ∀ z : ℂ, z * conj z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hnormC : (‖C‖ : ℂ) = ((‖μ₁‖ ^ 2 : ℝ) : ℂ) := by
      rw [hC, norm_mul, ← hnorm, ← sq]
    rw [hnormC, hB, hC, map_neg, map_add]
    have hμ1 : μ₁ * conj μ₁ = ((‖μ₁‖ ^ 2 : ℝ) : ℂ) := hmul μ₁
    have hμ2 : μ₂ * conj μ₂ = ((‖μ₁‖ ^ 2 : ℝ) : ℂ) := by rw [hmul μ₂, hnorm]
    linear_combination μ₂ * hμ1 + μ₁ * hμ2
  have h2 : B ^ 2 * conj C = (conj B) ^ 2 * C := by
    by_cases hC0 : C = 0
    · simp [hC0]
    · have h1sq : (B * (‖C‖ : ℂ)) ^ 2 = (conj B * C) ^ 2 := congrArg (· ^ 2) h1
      have hnormC2 : ((‖C‖ : ℂ) ^ 2) = C * conj C := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
      have h3 : C * (B ^ 2 * conj C - (conj B) ^ 2 * C) = 0 := by
        linear_combination h1sq - B ^ 2 * hnormC2
      exact sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left hC0)
  refine ⟨⟨h1, h2⟩, fun hB0 hC0 => ?_⟩
  have hpos : (0 : ℝ) < ‖B ^ 2‖ / ‖C‖ := div_pos (norm_pos_iff.mpr (pow_ne_zero 2 hB0))
    (norm_pos_iff.mpr hC0)
  have hBconj : B * conj B = ((‖B ^ 2‖ : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow]
  have hscaled : B ^ 2 = (((‖B ^ 2‖ / ‖C‖ : ℝ) : ℂ)) * C := by
    have hCnorm0 : (‖C‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hC0)
    have hmul : B ^ 2 * (‖C‖ : ℂ) = ((‖B ^ 2‖ : ℝ) : ℂ) * C := by
      calc B ^ 2 * (‖C‖ : ℂ) = B * (B * (‖C‖ : ℂ)) := by ring
        _ = B * (conj B * C) := by rw [h1]
        _ = (B * conj B) * C := by ring
        _ = ((‖B ^ 2‖ : ℝ) : ℂ) * C := by rw [hBconj]
    rw [Complex.ofReal_div]
    field_simp [hCnorm0]
    exact hmul
  rw [hscaled, Complex.arg_real_mul C hpos]

/-- **Lemma `relaxedBinary`** (`Kowalczyk.tex:1064-1067`):
If all three roots `μ₁, μ₂, μ₃` of `x³ + B x² + C x + D` have the same norm, then
`C * ‖C‖² = conj B * ‖B‖² * D`. -/
theorem lemma_relaxedBinary {B C D μ₁ μ₂ μ₃ : ℂ}
    (hB : B = -(μ₁ + μ₂ + μ₃))
    (hC : C = μ₁ * μ₂ + μ₂ * μ₃ + μ₃ * μ₁)
    (hD : D = -(μ₁ * μ₂ * μ₃))
    (h12 : ‖μ₁‖ = ‖μ₂‖) (h23 : ‖μ₂‖ = ‖μ₃‖) :
    C * ((‖C‖ : ℂ) ^ 2) = conj B * ((‖B‖ : ℂ) ^ 2) * D := by
  have hnorm : ∀ z : ℂ, ((‖z‖ : ℂ) ^ 2) = z * conj z := fun z => by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
  rw [hnorm C, hnorm B]
  have h1 : μ₁ * conj μ₁ = ((‖μ₁‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h2 : μ₂ * conj μ₂ = ((‖μ₁‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← h12]
  have h3 : μ₃ * conj μ₃ = ((‖μ₁‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← h23, ← h12]
  set r2 : ℂ := ((‖μ₁‖ ^ 2 : ℝ) : ℂ)
  have hC_rel : r2 * C = conj B * D := by
    rw [hB, hC, hD, map_neg, map_add, map_add]
    linear_combination -(μ₁ * μ₂) * h3 - (μ₂ * μ₃) * h1 - (μ₃ * μ₁) * h2
  have hCc_rel : r2 * conj C = B * conj D := by
    have := congrArg conj hC_rel
    have hr2c : conj r2 = r2 := by simp [r2]
    simpa [hr2c] using this
  have hDDc : D * conj D = r2 ^ 3 := by
    rw [hD, map_neg, map_mul, map_mul]
    linear_combination (μ₂ * conj μ₂) * (μ₃ * conj μ₃) * h1 +
      r2 * (μ₃ * conj μ₃) * h2 + r2 ^ 2 * h3
  by_cases hr : r2 = 0
  · have hμ10 : μ₁ = 0 := by
      have : ‖μ₁‖ ^ 2 = 0 := Complex.ofReal_eq_zero.mp hr
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp this)
    have hμ20 : μ₂ = 0 := norm_eq_zero.mp (by rw [← h12, hμ10, norm_zero])
    have hμ30 : μ₃ = 0 := norm_eq_zero.mp (by rw [← h23, hμ20, norm_zero])
    simp [hB, hC, hD, hμ10, hμ20, hμ30]
  · have hmul : r2 ^ 3 * (C * (C * conj C) - conj B * (B * conj B) * D) = 0 := by
      linear_combination
        (r2 * C) * (r2 * conj C) * hC_rel +
        (conj B * D) * (r2 * conj C) * hC_rel +
        (conj B * D) ^ 2 * hCc_rel +
        (conj B ^ 2 * B * D) * hDDc
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 3 hr))

/-! ### Eigenvalue Shifted Pairs (Definition, Lemma `eigenvalueShift`, Corollary `ESP`) -/

/-- **Definition (Eigenvalue Shifted Pair)** (`Kowalczyk.tex:1078-1082`):
Two nonsingular `n × n` complex matrices `M` and `M'` form an Eigenvalue Shifted Pair (ESP)
with shift `δ ≠ 0` if `M' = M + δ • 1` and `M` has distinct eigenvalues. -/
structure IsEigenvalueShiftedPair {n : ℕ} (M M' : Matrix (Fin n) (Fin n) ℂ) (δ : ℂ) : Prop where
  /-- `M` is nonsingular. -/
  det_ne_zero : M.det ≠ 0
  /-- `M'` is nonsingular. -/
  det'_ne_zero : M'.det ≠ 0
  /-- The shift `δ` is nonzero. -/
  shift_ne_zero : δ ≠ 0
  /-- `M' = M + δ • 1`. -/
  shift_eq : M' = M + δ • (1 : Matrix (Fin n) (Fin n) ℂ)
  /-- `M` has distinct eigenvalues (its characteristic polynomial has no repeated roots). -/
  distinct_eigenvalues : M.charpoly.roots.Nodup

/-- **Lemma `eigenvalueShift`** (`Kowalczyk.tex:1091-1097`):
If `‖α‖ = ‖β‖`, `α ≠ β`, `δ ≠ 0`, and `‖α + δ‖ = ‖β + δ‖`, then there exist `r, s ∈ ℝ`
such that `r * δ = α + β` and `s * δ² = α * β`. -/
theorem lemma_eigenvalueShift {α β δ : ℂ} (hnorm : ‖α‖ = ‖β‖) (hne : α ≠ β)
    (hδ : δ ≠ 0) (hshift : ‖α + δ‖ = ‖β + δ‖) :
    ∃ r s : ℝ, (r : ℂ) * δ = α + β ∧ (s : ℂ) * δ ^ 2 = α * β := by
  -- From ‖α + δ‖² = ‖β + δ‖² and ‖α‖² = ‖β‖²:
  -- (α + δ) conj(α + δ) = (β + δ) conj(β + δ) => (α - β) conj δ = conj(β - α) δ
  have hsq : (α + δ) * conj (α + δ) = (β + δ) * conj (β + δ) := by
    rw [Complex.mul_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
      hshift]
  have hnsq : α * conj α = β * conj β := by
    rw [Complex.mul_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
      hnorm]
  have hlin : (α - β) * conj δ + conj (α - β) * δ = 0 := by
    simp only [map_add, map_sub] at hsq ⊢
    linear_combination hsq - hnsq
  -- Also (α + β) * conj (α - β) = (α conj α - β conj β) + (β conj α - α conj β)
  -- Better: directly check Im((α + β) / δ) = 0 and Im((α * β) / δ²) = 0!
  -- Multiply hlin by (α + β) and use α conj α = β conj β:
  -- Note: conj(α - β) * (α + β) = α conj α - β conj β + β conj α - α conj β = -(α - β) conj(α + β)
  have hanti : (α + β) * conj (α - β) = -((α - β) * conj (α + β)) := by
    simp only [map_add, map_sub]
    linear_combination 2 * hnsq
  have hprod : (α - β) * ((α + β) * conj δ - conj (α + β) * δ) = 0 := by
    have h1 : (α - β) * (α + β) * conj δ + (α + β) * conj (α - β) * δ = 0 := by
      linear_combination (α + β) * hlin
    rw [hanti] at h1
    linear_combination h1
  have hab_real : conj ((α + β) / δ) = (α + β) / δ := by
    have hsub : (α + β) * conj δ - conj (α + β) * δ = 0 :=
      (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hne)
    rw [map_div₀]
    have hδc : conj δ ≠ 0 := star_ne_zero.mpr hδ
    field_simp [hδ, hδc]
    linear_combination -hsub
  have hm1 : (α * β) * conj (α - β) = -((α - β) * (α * conj α)) := by
    simp only [map_sub]
    linear_combination α * hnsq
  have hm2 : (α - β) * conj (α * β) = -(conj (α - β) * (α * conj α)) := by
    simp only [map_sub, map_mul]
    linear_combination (conj α) * hnsq
  have hsq_eq : (α - β) ^ 2 * conj (α * β) = conj (α - β) ^ 2 * (α * β) := by
    linear_combination (α - β) * hm2 - conj (α - β) * hm1
  have hlin_sq : (α - β) ^ 2 * (conj δ) ^ 2 = conj (α - β) ^ 2 * δ ^ 2 := by
    have h1 : (α - β) * conj δ = -(conj (α - β) * δ) := eq_neg_of_add_eq_zero_left hlin
    have h2 := congrArg (· ^ 2) h1
    linear_combination h2
  have hprod2 : (α - β) ^ 2 * (conj (α * β) * δ ^ 2 - (α * β) * (conj δ) ^ 2) = 0 := by
    by_cases hcne : conj (α - β) = 0
    · exfalso; exact sub_ne_zero.mpr hne (star_eq_zero.mp hcne)
    · have hkey : conj (α - β) ^ 2 *
          ((α - β) ^ 2 * (conj (α * β) * δ ^ 2 - (α * β) * (conj δ) ^ 2)) = 0 := by
        linear_combination (conj (α - β) ^ 2 * δ ^ 2) * hsq_eq -
          (conj (α - β) ^ 2 * (α * β)) * hlin_sq
      exact (mul_eq_zero.mp hkey).resolve_left (pow_ne_zero 2 hcne)
  have hmul_real : conj ((α * β) / δ ^ 2) = (α * β) / δ ^ 2 := by
    have hsub : conj (α * β) * δ ^ 2 - (α * β) * (conj δ) ^ 2 = 0 :=
      (mul_eq_zero.mp hprod2).resolve_left (pow_ne_zero 2 (sub_ne_zero.mpr hne))
    rw [map_div₀, map_pow]
    have hδc : conj δ ≠ 0 := star_ne_zero.mpr hδ
    field_simp [pow_ne_zero 2 hδ, pow_ne_zero 2 hδc]
    exact sub_eq_zero.mp hsub
  refine ⟨((α + β) / δ).re, ((α * β) / δ ^ 2).re, ?_, ?_⟩
  · have hr : (((α + β) / δ).re : ℂ) = (α + β) / δ := Complex.conj_eq_iff_re.mp hab_real
    rw [hr, div_mul_cancel₀ _ hδ]
  · have hs : (((α * β) / δ ^ 2).re : ℂ) = (α * β) / δ ^ 2 := Complex.conj_eq_iff_re.mp hmul_real
    rw [hs, div_mul_cancel₀ _ (pow_ne_zero 2 hδ)]

/-- Explicit characteristic polynomial of a `2 × 2` matrix: `X² - tr(M) X + det(M)`. -/
theorem charpoly_fin_two (M : Matrix (Fin 2) (Fin 2) ℂ) :
    M.charpoly = Polynomial.X ^ 2 - Polynomial.C M.trace * Polynomial.X + Polynomial.C M.det := by
  rw [Matrix.charpoly, Matrix.det_fin_two,
    Matrix.charmatrix_apply_eq M (0 : Fin 2), Matrix.charmatrix_apply_eq M (1 : Fin 2),
    Matrix.charmatrix_apply_ne M (0 : Fin 2) (1 : Fin 2) (by decide),
    Matrix.charmatrix_apply_ne M (1 : Fin 2) (0 : Fin 2) (by decide)]
  simp only [Matrix.trace_fin_two, Matrix.det_fin_two, map_add, map_sub, map_mul]
  ring

/-- Every `2 × 2` complex matrix has eigenvalues `α, β` with `α + β = tr(M)` and
`α * β = det(M)`. -/
theorem exists_eigenvalues_fin_two (M : Matrix (Fin 2) (Fin 2) ℂ) :
    ∃ α β : ℂ, M.charpoly = (Polynomial.X - Polynomial.C α) * (Polynomial.X - Polynomial.C β) ∧
      α + β = M.trace ∧ α * β = M.det := by
  have hdeg : M.charpoly.degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree (Matrix.charpoly_monic M).ne_zero,
      Matrix.charpoly_natDegree_eq_dim M]
    decide
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_root M.charpoly hdeg
  let β : ℂ := M.trace - α
  have hev : α ^ 2 - M.trace * α + M.det = 0 := by
    have h1 := hα
    rw [Polynomial.IsRoot.def, charpoly_fin_two] at h1
    simpa [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C] using h1
  have htr : α + β = M.trace := by simp [β]
  have hdet : α * β = M.det := by simp only [β]; linear_combination -hev
  have hfac : M.charpoly = (Polynomial.X - Polynomial.C α) * (Polynomial.X - Polynomial.C β) := by
    rw [charpoly_fin_two, ← htr, ← hdet]
    simp only [map_add, map_mul]
    ring
  exact ⟨α, β, hfac, htr, hdet⟩

/-- **Corollary `ESP`** (`Kowalczyk.tex:1116-1121`):
If `M` and `M' = M + δ • 1` form a `2 × 2` Eigenvalue Shifted Pair and both `M` and `M'` have
eigenvalues of equal norm, then there exist `r, s ∈ ℝ` such that `tr(M) = r * δ` and
`det(M) = s * δ²`. -/
theorem corollary_ESP {M M' : Matrix (Fin 2) (Fin 2) ℂ} {δ : ℂ}
    (hESP : IsEigenvalueShiftedPair M M' δ)
    (hNorm : ∀ α β, M.charpoly.IsRoot α → M.charpoly.IsRoot β → ‖α‖ = ‖β‖)
    (hNorm' : ∀ α' β', M'.charpoly.IsRoot α' → M'.charpoly.IsRoot β' → ‖α'‖ = ‖β'‖) :
    ∃ r s : ℝ, M.trace = (r : ℂ) * δ ∧ M.det = (s : ℂ) * δ ^ 2 := by
  obtain ⟨α, β, hfac, htr, hdet⟩ := exists_eigenvalues_fin_two M
  have hα : M.charpoly.IsRoot α := by simp [Polynomial.IsRoot, hfac]
  have hβ : M.charpoly.IsRoot β := by simp [Polynomial.IsRoot, hfac]
  have hne : α ≠ β := by
    intro heq
    have hroots : M.charpoly.roots = {α, β} := by
      rw [hfac, Polynomial.roots_mul
        (mul_ne_zero (Polynomial.X_sub_C_ne_zero α) (Polynomial.X_sub_C_ne_zero β))]
      simp [Polynomial.roots_X_sub_C]
    have hnd := hESP.distinct_eigenvalues
    rw [hroots, heq] at hnd
    simp at hnd
  have hfac' : M'.charpoly =
      (Polynomial.X - Polynomial.C (α + δ)) * (Polynomial.X - Polynomial.C (β + δ)) := by
    rw [charpoly_fin_two, hESP.shift_eq]
    have htr' : (M + δ • (1 : Matrix (Fin 2) (Fin 2) ℂ)).trace = M.trace + 2 * δ := by
      simp [Matrix.trace_fin_two]; ring
    have hdet' : (M + δ • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det = M.det + δ * M.trace + δ ^ 2 := by
      simp [Matrix.det_fin_two, Matrix.trace_fin_two]; ring
    rw [htr', hdet', ← htr, ← hdet]
    simp only [map_add, map_mul, map_pow, map_ofNat]
    ring
  have hα' : M'.charpoly.IsRoot (α + δ) := by simp [Polynomial.IsRoot, hfac']
  have hβ' : M'.charpoly.IsRoot (β + δ) := by simp [Polynomial.IsRoot, hfac']
  obtain ⟨r, s, hr, hs⟩ := lemma_eigenvalueShift (hNorm α β hα hβ) hne hESP.shift_ne_zero
    (hNorm' (α + δ) (β + δ) hα' hβ')
  exact ⟨r, s, by rw [← htr, hr], by rw [← hdet, hs]⟩

/-! ### Coordinate Change `(X, Y) ↔ (X, Z)` (`Kowalczyk.tex:1427-1448`) -/

/-- Exact equivalence between the `(X, Y)` tractability categories of Section 4 and the `(X, Z)`
tractability categories of Theorem 1 (`thm:main-intro`), where `X = a * b`, `Y = a³ + b³`,
and `Z = ((a³ + b³) / 2)²`. -/
theorem coordinate_change_XZ (a b : ℂ) :
    let X := a * b
    let Y := a ^ 3 + b ^ 3
    let Z := ((a ^ 3 + b ^ 3) / 2) ^ 2
    ((X = 1 ∨ (X = 0 ∧ Y = 0) ∨ (X = -1 ∧ (Y = 0 ∨ Y = 2 * Complex.I ∨ Y = -(2 * Complex.I)))) ↔
      (X = 1 ∨ (X = 0 ∧ Z = 0) ∨ (X = -1 ∧ Z = 0) ∨ (X = -1 ∧ Z = -1))) ∧
    (4 * X ^ 3 = Y ^ 2 ↔ X ^ 3 = Z) ∧
    (4 * X ^ 3 = Y ^ 2 ↔ a ^ 3 = b ^ 3) := by
  intro X Y Z
  have hZ0 : Z = 0 ↔ Y = 0 := by
    simp only [Z, Y, sq_eq_zero_iff, div_eq_zero_iff, OfNat.ofNat_ne_zero, or_false]
  have hZm1 : Z = -1 ↔ Y = 2 * Complex.I ∨ Y = -(2 * Complex.I) := by
    have h : Z + 1 = ((Y - 2 * Complex.I) * (Y + 2 * Complex.I)) / 4 := by
      simp only [Z, Y]
      have hI : Complex.I ^ 2 = -1 := Complex.I_sq
      rw [eq_div_iff (by norm_num : (4 : ℂ) ≠ 0)]
      linear_combination 4 * hI
    constructor
    · intro h1
      have h0 : ((Y - 2 * Complex.I) * (Y + 2 * Complex.I)) / 4 = 0 := by
        rw [← h, h1]; ring
      have hprod : (Y - 2 * Complex.I) * (Y + 2 * Complex.I) = 0 := by
        simpa using h0
      rcases mul_eq_zero.mp hprod with h2 | h2
      · exact Or.inl (sub_eq_zero.mp h2)
      · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
    · rintro (h2 | h2)
      · rw [show Z = Z + 1 - 1 by ring, h, h2]; ring
      · rw [show Z = Z + 1 - 1 by ring, h, h2]; ring
  refine ⟨?_, ?_, ?_⟩
  · simp only [hZ0, hZm1]
    tauto
  · constructor <;> intro h
    · simp only [Z, Y] at h ⊢
      linear_combination h / 4
    · simp only [Z, Y] at h ⊢
      linear_combination 4 * h
  · constructor <;> intro h
    · have hsq : (a ^ 3 - b ^ 3) ^ 2 = 0 := by
        simp only [X, Y] at h
        linear_combination -h
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    · simp only [X, Y]
      have h1 : (a * b) ^ 3 = a ^ 3 * b ^ 3 := by ring
      rw [h1, h]
      ring

end Papers.arxiv_1001_0464
