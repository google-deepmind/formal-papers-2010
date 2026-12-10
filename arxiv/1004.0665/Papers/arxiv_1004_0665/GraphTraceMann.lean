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

public import Papers.arxiv_1004_0665.GraphSmithRepeat
public import Papers.arxiv_1004_0665.GraphCyclotomicBound
public import PaperLib.NumberTheory.Cyclotomic.MinimalVanishingSum
public import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.KroneckerWeber

/-!
# Section 10: Galois Groups of Graphs (Main Theorem 10.0.1)

This module completes the formalization of Section 10 ("Galois groups of graphs") of
Calegari–Morrison–Snyder (arXiv:1004.0665v2), proving Lemma 10.1.4 (`lemma:suf2`), the
Gross–Hironaka–McMullen cyclotomic-root finiteness bound from Mann's theorem, the cyclotomic
`9/4` normalized-trace lower bound, and Theorem 10.0.1 (`theorem_galois`).
-/

public section

open scoped BigOperators ComplexConjugate Matrix Polynomial Real
open Complex Matrix Polynomial SimpleGraph

namespace Papers.arxiv_1004_0665

/-! ### 5. Lemma 10.1.4 (`lemma:suf2`): Exact Quartic Trace Identity -/

/-- The exact graph constant $K(\Gamma, v) \in \mathbb{Z}$ such that for every $m \ge 1$,
$\sum_{\lambda} (\lambda^2 - 2)^2 = 2(|V| + m) + K(\Gamma, v)$. -/
@[expose] def graphK {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (v : V) : ℤ :=
  (∑ u : V, (2 * (Γ.degree u : ℤ) - 1) * ((Γ.degree u : ℤ) - 2)) +
    (4 * (Γ.degree v : ℤ) - 4) +
    ((Finset.univ.filter (fun q : V × V × V × V =>
      q.1 ≠ q.2.2.1 ∧ q.2.1 ≠ q.2.2.2 ∧
        Γ.Adj q.1 q.2.1 ∧ Γ.Adj q.2.1 q.2.2.1 ∧
        Γ.Adj q.2.2.1 q.2.2.2 ∧ Γ.Adj q.2.2.2 q.1)).card : ℤ)

/-- For any finite simple graph `G`, `∑ i, G.adjEigenvalues i ^ 2 = ∑ u, G.degree u`
and `∑ i, G.adjEigenvalues i ^ 4 = tr(A^4) = 2 ∑ d_u^2 - ∑ d_u + |ord C_4(G)|`. -/
private lemma trace_adjMatrix_pow_two {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] :
    ((G.adjMatrix ℝ) ^ 2).trace = ∑ u : W, (G.degree u : ℝ) := by
  simp only [Matrix.trace, Matrix.diag_apply, sq, Matrix.mul_apply, SimpleGraph.adjMatrix_apply]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hdeg : (G.degree u : ℝ) = ∑ w : W, if G.Adj u w then (1 : ℝ) else 0 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_sum_ones, Nat.cast_sum,
      ← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => by simp)
    ext w; simp [SimpleGraph.mem_neighborFinset]
  rw [hdeg]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases h : G.Adj u w
  · simp [h, G.symm.symm _ _ h]
  · simp [h]

private lemma trace_adjMatrix_pow_four {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] :
    ((G.adjMatrix ℝ) ^ 4).trace =
      2 * (∑ u : W, (G.degree u : ℝ) ^ 2) - (∑ u : W, (G.degree u : ℝ)) +
        ((Finset.univ.filter (fun q : W × W × W × W =>
          q.1 ≠ q.2.2.1 ∧ q.2.1 ≠ q.2.2.2 ∧
            G.Adj q.1 q.2.1 ∧ G.Adj q.2.1 q.2.2.1 ∧
            G.Adj q.2.2.1 q.2.2.2 ∧ G.Adj q.2.2.2 q.1)).card : ℝ) := by
  have hpow4 : (G.adjMatrix ℝ) ^ 4 = ((G.adjMatrix ℝ) ^ 2) * ((G.adjMatrix ℝ) ^ 2) := by
    rw [← pow_add]
  have htr : ((G.adjMatrix ℝ) ^ 4).trace =
      ∑ a : W, ∑ b : W, ∑ c : W, ∑ d : W,
        if G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a then (1 : ℝ) else 0 := by
    rw [hpow4]
    simp only [Matrix.trace, Matrix.diag_apply, sq, Matrix.mul_apply, SimpleGraph.adjMatrix_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    calc
      ∑ c : W, (∑ b : W, (if G.Adj a b then (1 : ℝ) else 0) * (if G.Adj b c then 1 else 0)) *
          (∑ d : W, (if G.Adj c d then (1 : ℝ) else 0) * (if G.Adj d a then 1 else 0))
          = ∑ c : W, ∑ b : W, ∑ d : W,
              ((if G.Adj a b then (1 : ℝ) else 0) * (if G.Adj b c then 1 else 0)) *
                ((if G.Adj c d then 1 else 0) * (if G.Adj d a then 1 else 0)) := by
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.mul_sum]
      _ = ∑ b : W, ∑ c : W, ∑ d : W,
            ((if G.Adj a b then (1 : ℝ) else 0) * (if G.Adj b c then 1 else 0)) *
              ((if G.Adj c d then 1 else 0) * (if G.Adj d a then 1 else 0)) := Finset.sum_comm
      _ = ∑ b : W, ∑ c : W, ∑ d : W,
            if G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a then (1 : ℝ) else 0 := by
            refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ =>
              Finset.sum_congr rfl fun d _ => ?_
            by_cases h1 : G.Adj a b <;> by_cases h2 : G.Adj b c <;>
              by_cases h3 : G.Adj c d <;> by_cases h4 : G.Adj d a <;> simp [h1, h2, h3, h4]
  -- Partition closed 4-walks into: (1) a = c, (2) a ≠ c ∧ b = d, (3) a ≠ c ∧ b ≠ d
  have hsplit : ((G.adjMatrix ℝ) ^ 4).trace =
      (∑ a : W, ∑ b : W, ∑ d : W, if G.Adj a b ∧ G.Adj a d then (1 : ℝ) else 0) +
      (∑ b : W, ∑ a : W, ∑ c : W, if a ≠ c ∧ G.Adj b a ∧ G.Adj b c then (1 : ℝ) else 0) +
      ((Finset.univ.filter (fun q : W × W × W × W =>
        q.1 ≠ q.2.2.1 ∧ q.2.1 ≠ q.2.2.2 ∧
          G.Adj q.1 q.2.1 ∧ G.Adj q.2.1 q.2.2.1 ∧
          G.Adj q.2.2.1 q.2.2.2 ∧ G.Adj q.2.2.2 q.1)).card : ℝ) := by
    rw [htr]
    -- Rewrite the 3rd term as a 4-fold sum
    have h3 : ((Finset.univ.filter (fun q : W × W × W × W =>
          q.1 ≠ q.2.2.1 ∧ q.2.1 ≠ q.2.2.2 ∧
            G.Adj q.1 q.2.1 ∧ G.Adj q.2.1 q.2.2.1 ∧
            G.Adj q.2.2.1 q.2.2.2 ∧ G.Adj q.2.2.2 q.1)).card : ℝ) =
        ∑ a : W, ∑ b : W, ∑ c : W, ∑ d : W,
          if a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a then (1 : ℝ) else 0 := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
      simp_rw [Fintype.sum_prod_type]
      simp
    have h1 : (∑ a : W, ∑ b : W, ∑ d : W, if G.Adj a b ∧ G.Adj a d then (1 : ℝ) else 0) =
        ∑ a : W, ∑ b : W, ∑ c : W, ∑ d : W,
          if a = c ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.sum_eq_single a]
      · by_cases hab : G.Adj a b <;> by_cases had : G.Adj a d
        · simp [hab, had, G.symm.symm _ _ hab, G.symm.symm _ _ had]
        · simp [hab, had]
        · simp [hab, had]
        · simp [hab, had]
      · intro c _ hca; simp [hca.symm]
      · simp
    have h2 : (∑ b : W, ∑ a : W, ∑ c : W, if a ≠ c ∧ G.Adj b a ∧ G.Adj b c then (1 : ℝ) else 0) =
        ∑ a : W, ∑ b : W, ∑ c : W, ∑ d : W,
          if a ≠ c ∧ b = d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a then (1 : ℝ) else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_eq_single b]
      · by_cases hac : a ≠ c <;> by_cases hba : G.Adj b a <;> by_cases hbc : G.Adj b c
        · simp [hac, hba, hbc, G.symm.symm _ _ hba, G.symm.symm _ _ hbc]
        · simp [hac, hba, hbc]
        · simp [hac, hba, hbc]
        · simp [hac, hba, hbc]
        · simp [hac, hba, hbc]
        · simp [hac, hba, hbc]
        · simp [hac, hba, hbc]
        · simp [hac, hba, hbc]
      · intro d _ hdb; simp [hdb.symm]
      · simp
    rw [h1, h2, h3]
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    by_cases hac : a = c <;> by_cases hbd : b = d <;> simp [hac, hbd]
  rw [hsplit]
  have hterm1 : (∑ a : W, ∑ b : W, ∑ d : W, if G.Adj a b ∧ G.Adj a d then (1 : ℝ) else 0) =
      ∑ a : W, (G.degree a : ℝ) ^ 2 := by
    refine Finset.sum_congr rfl fun a _ => ?_
    have hdeg : (G.degree a : ℝ) = ∑ b : W, if G.Adj a b then (1 : ℝ) else 0 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_sum_ones, Nat.cast_sum,
        ← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => by simp)
      ext w; simp [SimpleGraph.mem_neighborFinset]
    rw [sq, hdeg, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    by_cases h1 : G.Adj a b <;> by_cases h2 : G.Adj a d <;> simp [h1, h2]
  have hterm2 : (∑ b : W, ∑ a : W, ∑ c : W, if a ≠ c ∧ G.Adj b a ∧ G.Adj b c then (1 : ℝ) else 0) =
      (∑ b : W, (G.degree b : ℝ) ^ 2) - ∑ b : W, (G.degree b : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hdeg : (G.degree b : ℝ) = ∑ a : W, if G.Adj b a then (1 : ℝ) else 0 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_sum_ones, Nat.cast_sum,
        ← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => by simp)
      ext w; simp [SimpleGraph.mem_neighborFinset]
    have hdiag : (∑ a : W, ∑ c : W, if a = c ∧ G.Adj b a ∧ G.Adj b c then (1 : ℝ) else 0) =
        (G.degree b : ℝ) := by
      rw [hdeg]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single a]
      · by_cases h : G.Adj b a <;> simp [h]
      · intro c _ hca; simp [hca.symm]
      · simp
    have htot : (∑ a : W, ∑ c : W, if G.Adj b a ∧ G.Adj b c then (1 : ℝ) else 0) =
        (G.degree b : ℝ) ^ 2 := by
      rw [sq, hdeg, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      by_cases h1 : G.Adj b a <;> by_cases h2 : G.Adj b c <;> simp [h1, h2]
    rw [← htot, ← hdiag]
    have : (∑ a : W, ∑ c : W, if a ≠ c ∧ G.Adj b a ∧ G.Adj b c then (1 : ℝ) else 0) +
        (∑ a : W, ∑ c : W, if a = c ∧ G.Adj b a ∧ G.Adj b c then (1 : ℝ) else 0) =
        ∑ a : W, ∑ c : W, if G.Adj b a ∧ G.Adj b c then (1 : ℝ) else 0 := by
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
      by_cases hac : a = c <;> simp [hac]
    linarith
  rw [hterm1, hterm2]; ring

/-- For any finite simple graph `G`,
`∑ i, (λ_i^2 - 2)^2 = 2 |W| + ∑ u, (2 d_u - 1)(d_u - 2) + |ord C_4(G)|`. -/
lemma sum_adjEigenvalues_sq_sub_two_sq {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] :
    ∑ i : Fin (Fintype.card W), (G.adjEigenvalues i ^ 2 - 2) ^ 2 =
      2 * (Fintype.card W : ℝ) +
        (∑ u : W, (2 * (G.degree u : ℝ) - 1) * ((G.degree u : ℝ) - 2)) +
        ((Finset.univ.filter (fun q : W × W × W × W =>
          q.1 ≠ q.2.2.1 ∧ q.2.1 ≠ q.2.2.2 ∧
            G.Adj q.1 q.2.1 ∧ G.Adj q.2.1 q.2.2.1 ∧
            G.Adj q.2.2.1 q.2.2.2 ∧ G.Adj q.2.2.2 q.1)).card : ℝ) := by
  have htr_pow : ∀ k : ℕ, ∑ i : Fin (Fintype.card W), G.adjEigenvalues i ^ k =
      ((G.adjMatrix ℝ) ^ k).trace := by
    intro k
    have hH := G.isHermitian_adjMatrix_real
    have hspec := hH.spectral_theorem
    -- A = U * D * Uᵀ, so A^k = U * D^k * Uᵀ, hence tr(A^k) = tr(D^k) = ∑ λ_i^k
    let U : Matrix W W ℝ := (hH.eigenvectorUnitary : Matrix W W ℝ)
    have hU : U * Uᵀ = 1 := by
      have := Unitary.coe_mul_star_self hH.eigenvectorUnitary
      simpa [U, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial] using this
    have hU' : Uᵀ * U = 1 := by
      have := Unitary.coe_star_mul_self hH.eigenvectorUnitary
      simpa [U, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial] using this
    let eigs : W → ℝ := hH.eigenvalues
    have hA : G.adjMatrix ℝ = U * Matrix.diagonal eigs * Uᵀ := by
      simpa [U, eigs, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
        Unitary.conjStarAlgAut_apply] using hspec
    have hAk : (G.adjMatrix ℝ) ^ k =
        U * Matrix.diagonal (fun w => eigs w ^ k) * Uᵀ := by
      induction k with
      | zero => simp [hU]
      | succ k ih =>
        rw [pow_succ, ih, hA]
        calc
          U * Matrix.diagonal (fun w => eigs w ^ k) * Uᵀ *
              (U * Matrix.diagonal eigs * Uᵀ)
              = U * Matrix.diagonal (fun w => eigs w ^ k) * (Uᵀ * U) *
                  Matrix.diagonal eigs * Uᵀ := by simp [Matrix.mul_assoc]
          _ = U * (Matrix.diagonal (fun w => eigs w ^ k) *
                  Matrix.diagonal eigs) * Uᵀ := by simp [hU', Matrix.mul_assoc]
          _ = U * Matrix.diagonal (fun w => eigs w ^ (k + 1)) * Uᵀ := by
                rw [Matrix.diagonal_mul_diagonal]
                rfl
    rw [hAk, Matrix.trace_mul_cycle, hU', Matrix.one_mul, Matrix.trace_diagonal]
    have hm : Multiset.map G.adjEigenvalues Finset.univ.val =
        Multiset.map eigs Finset.univ.val := by
      rw [← roots_charpoly_adjMatrix_real G]
      have hcp := hH.charpoly_eq
      rw [hcp, Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun w _ =>
        Polynomial.X_sub_C_ne_zero _)]
      simp [eigs, Polynomial.roots_X_sub_C]
    have hm_pow := congrArg (fun s => (s.map (fun x : ℝ => x ^ k)).sum) hm
    simp only [Multiset.map_map, Function.comp_def] at hm_pow
    exact hm_pow
  have hsum2 := htr_pow 2
  have hsum4 := htr_pow 4
  rw [trace_adjMatrix_pow_two] at hsum2
  rw [trace_adjMatrix_pow_four] at hsum4
  have hexp : ∑ i : Fin (Fintype.card W), (G.adjEigenvalues i ^ 2 - 2) ^ 2 =
      (∑ i : Fin (Fintype.card W), G.adjEigenvalues i ^ 4) -
        4 * (∑ i : Fin (Fintype.card W), G.adjEigenvalues i ^ 2) +
        4 * (Fintype.card W : ℝ) := by
    have h1 : ∀ i : Fin (Fintype.card W),
        (G.adjEigenvalues i ^ 2 - 2) ^ 2 =
          G.adjEigenvalues i ^ 4 - 4 * G.adjEigenvalues i ^ 2 + 4 := fun i => by ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [hexp, hsum4, hsum2]
  have halg : (∑ u : W, (2 * (G.degree u : ℝ) - 1) * ((G.degree u : ℝ) - 2)) =
      2 * (∑ u : W, (G.degree u : ℝ) ^ 2) - 5 * (∑ u : W, (G.degree u : ℝ)) +
        2 * (Fintype.card W : ℝ) := by
    have h2 : ∀ u : W, (2 * (G.degree u : ℝ) - 1) * ((G.degree u : ℝ) - 2) =
        2 * (G.degree u : ℝ) ^ 2 - 5 * (G.degree u : ℝ) + 2 := fun u => by ring
    simp_rw [h2, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  linarith

/-- **Lemma 10.1.4 (`lemma:suf2`)**: For every `m ≥ 1`,
`∑ i, ((extendGraph Γ v m).adjEigenvalues i ^ 2 - 2) ^ 2 = 2 * (|V| + m) + graphK Γ v`. -/
theorem sum_extendGraph_eigenvalues_sq_sub_two_sq {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (v : V) {m : ℕ} (hm : 1 ≤ m) :
    ∑ i : Fin (Fintype.card (V ⊕ Fin m)),
        ((extendGraph Γ v m).adjEigenvalues i ^ 2 - 2) ^ 2 =
      2 * ((Fintype.card V + m : ℕ) : ℝ) + (graphK Γ v : ℝ) := by
  rw [sum_adjEigenvalues_sq_sub_two_sq (extendGraph Γ v m)]
  have hcard : Fintype.card (V ⊕ Fin m) = Fintype.card V + m := by
    simp [Fintype.card_sum]
  rw [hcard]
  -- 1. Degrees of extendGraph Γ v m:
  --    inl u (u ≠ v) has degree Γ.degree u
  --    inl v has degree Γ.degree v + 1
  --    inr i (i.val + 1 < m) has degree 2
  --    inr ⟨m - 1, _⟩ has degree 1
  have hdeg_inl : ∀ u : V,
      (extendGraph Γ v m).degree (.inl u) = if u = v then Γ.degree v + 1 else Γ.degree u := by
    intro u
    by_cases huv : u = v
    · subst huv
      have hdisj : Disjoint (Finset.image Sum.inl (Γ.neighborFinset u))
          ({Sum.inr ⟨0, by omega⟩} : Finset (V ⊕ Fin m)) := by
        simp [Finset.disjoint_singleton_right]
      have heq : (extendGraph Γ u m).neighborFinset (.inl u) =
          Finset.image Sum.inl (Γ.neighborFinset u) ∪ {Sum.inr ⟨0, by omega⟩} := by
        ext x
        cases x with
        | inl w => simp [SimpleGraph.mem_neighborFinset, extendGraph_adj]
        | inr i =>
          simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, Finset.mem_image,
            Finset.mem_singleton, Sum.inr.injEq, Fin.ext_iff, extendGraph_adj, true_and,
            reduceCtorEq, and_false, exists_false, false_or]
      simp only [↓reduceIte, ← SimpleGraph.card_neighborFinset_eq_degree, heq,
        Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ Sum.inl_injective,
        Finset.card_singleton]
    · have heq : (extendGraph Γ v m).neighborFinset (.inl u) =
          Finset.image Sum.inl (Γ.neighborFinset u) := by
        ext x
        cases x with
        | inl w => simp [SimpleGraph.mem_neighborFinset, extendGraph_adj]
        | inr i => simp [SimpleGraph.mem_neighborFinset, extendGraph_adj, huv]
      simp only [huv, ↓reduceIte, ← SimpleGraph.card_neighborFinset_eq_degree, heq,
        Finset.card_image_of_injective _ Sum.inl_injective]
  have hdeg_inr : ∀ i : Fin m,
      (extendGraph Γ v m).degree (.inr i) = if i.val + 1 = m then 1 else 2 := by
    intro i
    by_cases hi0 : i.val = 0
    · by_cases hm1 : m = 1
      · have heq : (extendGraph Γ v m).neighborFinset (.inr i) = {Sum.inl v} := by
          ext x
          cases x with
          | inl w => simp [SimpleGraph.mem_neighborFinset, extendGraph_adj, hi0]
          | inr j =>
            simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton, extendGraph_adj,
              reduceCtorEq, iff_false]
            have := j.isLt; omega
        simp [← SimpleGraph.card_neighborFinset_eq_degree, heq, hi0, hm1]
      · have heq : (extendGraph Γ v m).neighborFinset (.inr i) =
            {Sum.inl v, Sum.inr ⟨1, by omega⟩} := by
          ext x
          cases x with
          | inl w => simp [SimpleGraph.mem_neighborFinset, extendGraph_adj, hi0]
          | inr j =>
            simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton,
              Sum.inr.injEq, Fin.ext_iff, extendGraph_adj, reduceCtorEq, false_or]
            omega
        have hne : (Sum.inl v : V ⊕ Fin m) ≠ Sum.inr ⟨1, by omega⟩ := by simp
        have h1m : 1 ≠ m := fun h => hm1 h.symm
        simp [← SimpleGraph.card_neighborFinset_eq_degree, heq, Finset.card_pair hne, hi0, h1m]
    · by_cases hilast : i.val + 1 = m
      · have heq : (extendGraph Γ v m).neighborFinset (.inr i) =
            {Sum.inr ⟨i.val - 1, by omega⟩} := by
          ext x
          cases x with
          | inl w => simp [SimpleGraph.mem_neighborFinset, extendGraph_adj, hi0]
          | inr j =>
            simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton, Sum.inr.injEq,
              Fin.ext_iff, extendGraph_adj]
            have := j.isLt; omega
        simp [← SimpleGraph.card_neighborFinset_eq_degree, heq, hilast]
      · have heq : (extendGraph Γ v m).neighborFinset (.inr i) =
            {Sum.inr ⟨i.val - 1, by omega⟩, Sum.inr ⟨i.val + 1, by omega⟩} := by
          ext x
          cases x with
          | inl w => simp [SimpleGraph.mem_neighborFinset, extendGraph_adj, hi0]
          | inr j =>
            simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton,
              Sum.inr.injEq, Fin.ext_iff, extendGraph_adj]
            have := j.isLt; omega
        have hne : (Sum.inr ⟨i.val - 1, by omega⟩ : V ⊕ Fin m) ≠ Sum.inr ⟨i.val + 1, by omega⟩ := by
          simp only [ne_eq, Sum.inr.injEq, Fin.ext_iff]; omega
        simp [← SimpleGraph.card_neighborFinset_eq_degree, heq, Finset.card_pair hne, hilast]
  -- 2. Sum of (2 d - 1)(d - 2) over V ⊕ Fin m
  have hdeg_sum : (∑ x : V ⊕ Fin m,
        (2 * ((extendGraph Γ v m).degree x : ℝ) - 1) * (((extendGraph Γ v m).degree x : ℝ) - 2)) =
      (∑ u : V, (2 * (Γ.degree u : ℝ) - 1) * ((Γ.degree u : ℝ) - 2)) +
        (4 * (Γ.degree v : ℝ) - 4) := by
    rw [Fintype.sum_sum_type]
    have hL : (∑ u : V,
          (2 * ((extendGraph Γ v m).degree (.inl u) : ℝ) - 1) *
            (((extendGraph Γ v m).degree (.inl u) : ℝ) - 2)) =
        (∑ u : V, (2 * (Γ.degree u : ℝ) - 1) * ((Γ.degree u : ℝ) - 2)) +
          (4 * (Γ.degree v : ℝ) - 3) := by
      have hdiff : ∀ u : V,
          (2 * ((extendGraph Γ v m).degree (.inl u) : ℝ) - 1) *
              (((extendGraph Γ v m).degree (.inl u) : ℝ) - 2) =
            (2 * (Γ.degree u : ℝ) - 1) * ((Γ.degree u : ℝ) - 2) +
              if u = v then 4 * (Γ.degree v : ℝ) - 3 else 0 := by
        intro u
        rw [hdeg_inl u]
        by_cases huv : u = v
        · subst huv; simp; ring
        · simp [huv]
      simp_rw [hdiff]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp
    have hR : (∑ i : Fin m,
          (2 * ((extendGraph Γ v m).degree (.inr i) : ℝ) - 1) *
            (((extendGraph Γ v m).degree (.inr i) : ℝ) - 2)) = -1 := by
      have hterm : ∀ i : Fin m,
          (2 * ((extendGraph Γ v m).degree (.inr i) : ℝ) - 1) *
              (((extendGraph Γ v m).degree (.inr i) : ℝ) - 2) =
            if i = ⟨m - 1, by omega⟩ then (-1 : ℝ) else 0 := by
        intro i
        rw [hdeg_inr i]
        by_cases hil : i.val + 1 = m
        · have heq : i = ⟨m - 1, by omega⟩ := by ext; dsimp; omega
          rw [ite_eq_left hil, ite_eq_left heq]
          norm_num
        · have hne : i ≠ ⟨m - 1, by omega⟩ := by intro h; rw [h] at hil; dsimp at hil; omega
          rw [ite_eq_right hil, ite_eq_right hne]
          norm_num
      simp_rw [hterm]
      rw [Finset.sum_ite_eq']
      simp
    rw [hL, hR]; ring
  -- 3. No 4-cycle in extendGraph Γ v m visits any tail vertex .inr i
  have hC4 : (Finset.univ.filter (fun q : (V ⊕ Fin m) × (V ⊕ Fin m) × (V ⊕ Fin m) × (V ⊕ Fin m) =>
        q.1 ≠ q.2.2.1 ∧ q.2.1 ≠ q.2.2.2 ∧
          (extendGraph Γ v m).Adj q.1 q.2.1 ∧ (extendGraph Γ v m).Adj q.2.1 q.2.2.1 ∧
          (extendGraph Γ v m).Adj q.2.2.1 q.2.2.2 ∧ (extendGraph Γ v m).Adj q.2.2.2 q.1)).card =
      (Finset.univ.filter (fun q : V × V × V × V =>
        q.1 ≠ q.2.2.1 ∧ q.2.1 ≠ q.2.2.2 ∧
          Γ.Adj q.1 q.2.1 ∧ Γ.Adj q.2.1 q.2.2.1 ∧
          Γ.Adj q.2.2.1 q.2.2.2 ∧ Γ.Adj q.2.2.2 q.1)).card := by
    -- Helper: any tail vertex in a 4-cycle leads to contradiction (tail is a bridge-attached tree)
    have hno_tail : ∀ a b c d : V ⊕ Fin m,
        a ≠ c → b ≠ d →
        (extendGraph Γ v m).Adj a b → (extendGraph Γ v m).Adj b c →
        (extendGraph Γ v m).Adj c d → (extendGraph Γ v m).Adj d a →
        ∀ i : Fin m, a ≠ .inr i ∧ b ≠ .inr i ∧ c ≠ .inr i ∧ d ≠ .inr i := by
      -- Prove by showing max tail index in {a, b, c, d} cannot have two distinct neighbors
      -- with strictly smaller tail index (a tail vertex i has at most 1 neighbor of smaller index!)
      have hmax : ∀ a b c d : V ⊕ Fin m,
          a ≠ c → b ≠ d →
          (extendGraph Γ v m).Adj a b → (extendGraph Γ v m).Adj b c →
          (extendGraph Γ v m).Adj c d → (extendGraph Γ v m).Adj d a →
          (∀ i : Fin m, a ≠ .inr i) := by
        intro a b c d hac hbd hab hbc hcd hda i hai
        -- Define depth: inl u ↦ 0, inr j ↦ j.val + 1
        let dep : V ⊕ Fin m → ℕ := fun x => match x with | .inl _ => 0 | .inr j => j.val + 1
        have hstep : ∀ x y : V ⊕ Fin m, (extendGraph Γ v m).Adj x y →
            (dep x = 0 ∧ dep y = 0) ∨ dep x + 1 = dep y ∨ dep y + 1 = dep x := by
          intro x y hxy
          cases x <;> cases y <;> simp only [dep, extendGraph_adj] at hxy ⊢
          · exact Or.inl ⟨trivial, trivial⟩
          · exact Or.inr (Or.inl (by omega))
          · exact Or.inr (Or.inr (by omega))
          · rcases hxy with h | h
            · exact Or.inr (Or.inl (by omega))
            · exact Or.inr (Or.inr (by omega))
        -- Every vertex with dep > 0 has a UNIQUE neighbor of smaller depth!
        have huniq_down : ∀ x y₁ y₂ : V ⊕ Fin m, 0 < dep x →
            (extendGraph Γ v m).Adj x y₁ → (extendGraph Γ v m).Adj x y₂ →
            dep y₁ < dep x → dep y₂ < dep x → y₁ = y₂ := by
          intro x y₁ y₂ hx h1 h2 hd1 hd2
          cases x with
          | inl _ => simp [dep] at hx
          | inr j =>
            cases y₁ <;> cases y₂ <;> simp only [dep, extendGraph_adj] at h1 h2 hd1 hd2 ⊢
            · rw [h1.1, h2.1]
            · omega
            · omega
            · congr 1; ext; omega
        -- Take the maximum depth among a, b, c, d (which is ≥ dep a = i.val + 1 > 0)
        have ha_pos : 0 < dep a := by simp [dep, hai]
        have hab' := hstep a b hab
        have hbc' := hstep b c hbc
        have hcd' := hstep c d hcd
        have hda' := hstep d a hda
        -- Whichever of a, b, c, d attains the max depth has both neighbors of strictly smaller
        -- depth (no edge connects two equal positive depths), contradicting distinctness!
        by_cases hAmax : dep b ≤ dep a ∧ dep c ≤ dep a ∧ dep d ≤ dep a
        · exact hbd (huniq_down a b d ha_pos hab ((extendGraph Γ v m).symm.symm _ _ hda)
            (by omega) (by omega))
        · by_cases hBmax : dep a ≤ dep b ∧ dep c ≤ dep b ∧ dep d ≤ dep b
          · exact hac (huniq_down b a c (by omega) ((extendGraph Γ v m).symm.symm _ _ hab) hbc
              (by omega) (by omega))
          · by_cases hCmax : dep a ≤ dep c ∧ dep b ≤ dep c ∧ dep d ≤ dep c
            · exact hbd (huniq_down c b d (by omega) ((extendGraph Γ v m).symm.symm _ _ hbc) hcd
                (by omega) (by omega))
            · have hDmax : dep a ≤ dep d ∧ dep b ≤ dep d ∧ dep c ≤ dep d := by omega
              exact hac (huniq_down d a c (by omega) hda ((extendGraph Γ v m).symm.symm _ _ hcd)
                (by omega) (by omega))
      intro a b c d hac hbd hab hbc hcd hda i
      refine ⟨hmax a b c d hac hbd hab hbc hcd hda i,
        hmax b c d a hbd hac.symm hbc hcd hda hab i,
        hmax c d a b hac.symm hbd.symm hcd hda hab hbc i,
        hmax d a b c hbd.symm hac hda hab hbc hcd i⟩
    refine (Finset.card_bij
      (fun (q : V × V × V × V) _ => (Sum.inl q.1, Sum.inl q.2.1, Sum.inl q.2.2.1, Sum.inl q.2.2.2))
      (fun q hq => ?_) (fun q₁ _ q₂ _ h => ?_) (fun q hq => ?_)).symm
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      exact ⟨by simpa using hq.1, by simpa using hq.2.1,
        (extendGraph_adj Γ v m _ _).mpr hq.2.2.1, (extendGraph_adj Γ v m _ _).mpr hq.2.2.2.1,
        (extendGraph_adj Γ v m _ _).mpr hq.2.2.2.2.1, (extendGraph_adj Γ v m _ _).mpr hq.2.2.2.2.2⟩
    · simp only [Prod.mk.injEq, Sum.inl.injEq] at h
      exact Prod.ext h.1 (Prod.ext h.2.1 (Prod.ext h.2.2.1 h.2.2.2))
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      rcases q with ⟨a, b, c, d⟩
      rcases hq with ⟨hac, hbd, hab, hbc, hcd, hda⟩
      cases a with
      | inr i => exact absurd rfl (hno_tail _ _ _ _ hac hbd hab hbc hcd hda i).1
      | inl a =>
        cases b with
        | inr i => exact absurd rfl (hno_tail _ _ _ _ hac hbd hab hbc hcd hda i).2.1
        | inl b =>
          cases c with
          | inr i => exact absurd rfl (hno_tail _ _ _ _ hac hbd hab hbc hcd hda i).2.2.1
          | inl c =>
            cases d with
            | inr i => exact absurd rfl (hno_tail _ _ _ _ hac hbd hab hbc hcd hda i).2.2.2
            | inl d =>
              refine ⟨(a, b, c, d), ?_, rfl⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨by simpa using hac, by simpa using hbd,
                (extendGraph_adj Γ v m _ _).mp hab, (extendGraph_adj Γ v m _ _).mp hbc,
                (extendGraph_adj Γ v m _ _).mp hcd, (extendGraph_adj Γ v m _ _).mp hda⟩
  rw [hdeg_sum, hC4]
  simp only [graphK]
  push_cast
  ring

/-! ### 6. Gross–Hironaka–McMullen Cyclotomic-Root Finiteness from Mann's Theorem -/

/-- The $\ell^1$ norm $\sum_j |a_j|$ of an integer polynomial $A(t) = \sum a_j t^j$. -/
def polyL1Norm (A : ℤ[X]) : ℕ :=
  ∑ j ∈ A.support, (A.coeff j).natAbs

lemma polyL1Norm_def (A : ℤ[X]) : polyL1Norm A = ∑ j ∈ A.support, (A.coeff j).natAbs := by rfl

private lemma coeff_polyRev_eq {D : ℕ} {A : ℤ[X]} (k : ℕ) :
    (polyRev D A).coeff k = if k ≤ D then A.coeff (D - k) else 0 := by
  rw [polyRev_def]
  change (Polynomial.lcoeff ℤ k) (∑ j ∈ Finset.range (D + 1),
    Polynomial.C (A.coeff j) * Polynomial.X ^ (D - j)) = _
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply]
  by_cases hk : k ≤ D
  · rw [ite_eq_left hk]
    have hmem : D - k ∈ Finset.range (D + 1) := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single (D - k)]
    · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      have : k = D - (D - k) := by omega
      rw [ite_eq_left this, mul_one]
    · intro j hj hne
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      have hjD : j ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have : k ≠ D - j := by omega
      simp [this]
    · intro h; exact absurd hmem h
  · rw [ite_eq_right hk]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    have hjD : j ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have : k ≠ D - j := by omega
    simp [this]

private lemma sum_range_eq_list_sum_complex (n : ℕ) (g : ℕ → ℂ) :
    ∑ j ∈ Finset.range n, g j = ((List.range n).map g).sum := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.sum_append,
      List.map_singleton, List.sum_singleton, ih]

private lemma list_flatMap_replicate_sum_eq {D : ℕ} (A : ℤ[X]) (f : ℕ → ℂ) :
    (((List.range (D + 1)).flatMap fun j =>
        List.replicate (A.coeff j).natAbs (j, if 0 < A.coeff j then (1 : ℤ) else -1)).map
      fun p => (p.2 : ℂ) * f p.1).sum =
      ∑ j ∈ Finset.range (D + 1), (A.coeff j : ℂ) * f j := by
  have hlist : ∀ l : List ℕ,
      ((l.flatMap fun j =>
          List.replicate (A.coeff j).natAbs (j, if 0 < A.coeff j then (1 : ℤ) else -1)).map
        fun p => (p.2 : ℂ) * f p.1).sum =
      (l.map fun j => (A.coeff j : ℂ) * f j).sum := by
    intro l
    induction l with
    | nil => simp
    | cons j tl ih =>
      rw [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, ih]
      congr 1
      rw [List.map_replicate, List.sum_replicate, nsmul_eq_mul, ← mul_assoc]
      congr 1
      by_cases hpos : 0 < A.coeff j
      · rw [ite_eq_left hpos]
        have habs : ((A.coeff j).natAbs : ℤ) = A.coeff j := Int.natAbs_of_nonneg (le_of_lt hpos)
        rw [Int.cast_one, mul_one, ← Int.cast_natCast, habs]
      · rw [ite_eq_right hpos]
        have habs : ((A.coeff j).natAbs : ℤ) = -A.coeff j :=
          Int.ofNat_natAbs_of_nonpos (not_lt.mp hpos)
        rw [Int.cast_neg, Int.cast_one, mul_neg_one, ← Int.cast_natCast, habs, Int.cast_neg,
          neg_neg]
  rw [hlist, sum_range_eq_list_sum_complex]

private lemma sum_fin_getElem_eq_list_sum {α : Type*} (l : List α) (g : α → ℂ) :
    ∑ i : Fin l.length, g l[i] = (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.length_cons, Fin.sum_univ_succ, List.map_cons, List.sum_cons]
    exact congrArg (_ + ·) ih

private lemma polyL1Norm_eq_sum_range {D : ℕ} {A : ℤ[X]} (hdeg : A.natDegree ≤ D) :
    polyL1Norm A = ∑ j ∈ Finset.range (D + 1), (A.coeff j).natAbs := by
  rw [polyL1Norm]
  refine Finset.sum_subset (fun j hj => Finset.mem_range.mpr
    (Nat.lt_succ_of_le ((Polynomial.le_natDegree_of_mem_supp j hj).trans hdeg))) ?_
  intro j _ hj
  rw [Polynomial.notMem_support_iff.mp hj]
  simp

private lemma isOfFinOrder_of_isRootOfUnity {ζ : ℂ} (hζ : IsRootOfUnity ζ) : IsOfFinOrder ζ := by
  obtain ⟨m, hm, hpow⟩ := isRootOfUnity_iff.mp hζ
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm, hpow⟩

private lemma primorial_dvd_of_le {a b : ℕ} (hab : a ≤ b) : primorial a ∣ primorial b := by
  unfold primorial
  refine Finset.prod_dvd_prod_of_subset _ _ _ ?_
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢
  exact ⟨by omega, hp.2⟩

private lemma two_dvd_primorial_of_two_le {n : ℕ} (hn : 2 ≤ n) : 2 ∣ primorial n := by
  have h2 : primorial 2 = 2 := by decide
  rw [← h2]
  exact primorial_dvd_of_le hn

private lemma minimal_vanishing_pair_of_two_sides {n : ℕ} {w : Fin n → ℂ} {side : Fin n → Bool}
    (hw_fin : ∀ i, IsOfFinOrder (w i)) {S : Finset (Fin n)} (hSne : S.Nonempty)
    (hmin : rootsOfUnity.IsMinimalVanishingRootSum (w ∘ S.orderEmbOfFin rfl))
    (hsame : ∀ x ∈ S, ∀ y ∈ S, side x = side y → w x = w y) :
    ∃ x y : Fin n, S = {x, y} ∧ side x = true ∧ side y = false ∧ w x + w y = 0 := by
  let St := S.filter (fun i => side i = true)
  let Sf := S.filter (fun i => side i = false)
  have hdisj : Disjoint St Sf := by
    rw [Finset.disjoint_left]; intro i ht hf
    have h1 := (Finset.mem_filter.mp ht).2; have h2 := (Finset.mem_filter.mp hf).2
    rw [h1] at h2; exact Bool.noConfusion h2
  have hunion : St ∪ Sf = S := by
    ext i; simp only [St, Sf, Finset.mem_union, Finset.mem_filter]
    cases side i <;> simp
  have hsum0 : ∑ i ∈ S, w i = 0 := by
    have h0 := hmin.isVanishingRootSum.sum_eq_zero
    rw [← h0]
    refine (Finset.sum_bij (fun j _ => S.orderEmbOfFin rfl j)
      (fun j _ => S.orderEmbOfFin_mem rfl j)
      (fun _ _ _ _ h => (S.orderEmbOfFin rfl).injective h)
      (fun i hi => ⟨(S.orderIsoOfFin rfl).symm ⟨i, hi⟩, Finset.mem_univ _,
        congrArg Subtype.val ((S.orderIsoOfFin rfl).apply_symm_apply ⟨i, hi⟩)⟩)
      (fun _ _ => rfl)).symm
  have hnorm_w : ∀ i : Fin n, ‖w i‖ = 1 := fun i => by
    obtain ⟨m, hm, hp⟩ := isOfFinOrder_iff_pow_eq_one.mp (hw_fin i)
    have h1 : ‖w i‖ ^ m = 1 := by rw [← norm_pow, hp, norm_one]
    rcases lt_trichotomy ‖w i‖ 1 with hlt | heq | hgt
    · exact absurd h1 (ne_of_lt (pow_lt_one₀ (norm_nonneg _) hlt hm.ne'))
    · exact heq
    · exact absurd h1 (ne_of_gt (one_lt_pow₀ hgt hm.ne'))
  have hSt_ne : St.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hSf_eq : Sf = S := by rw [← hunion, hempty, Finset.empty_union]
    obtain ⟨y₀, hy₀⟩ := hSne
    have hy₀' : y₀ ∈ Sf := hSf_eq ▸ hy₀
    have hSsum : ∑ i ∈ S, w i = (S.card : ℂ) * w y₀ := by
      have h1 : ∑ i ∈ S, w i = (Sf.card : ℂ) * w y₀ := by
        rw [← hSf_eq, Finset.sum_congr rfl (fun y hy => hsame y (Finset.mem_filter.mp hy).1 y₀ hy₀
          ((Finset.mem_filter.mp hy).2.trans (Finset.mem_filter.mp hy₀').2.symm)),
          Finset.sum_const, nsmul_eq_mul]
      rw [h1, hSf_eq]
    rw [hSsum] at hsum0
    have hc0 : (S.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨y₀, hy₀⟩).ne'
    have hwy0 : w y₀ = 0 := (mul_eq_zero.mp hsum0).resolve_left hc0
    have := hnorm_w y₀; rw [hwy0, norm_zero] at this; norm_num at this
  have hSf_ne : Sf.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hSt_eq : St = S := by rw [← hunion, hempty, Finset.union_empty]
    obtain ⟨x₀, hx₀⟩ := hSne
    have hx₀' : x₀ ∈ St := hSt_eq ▸ hx₀
    have hSsum : ∑ i ∈ S, w i = (S.card : ℂ) * w x₀ := by
      have h1 : ∑ i ∈ S, w i = (St.card : ℂ) * w x₀ := by
        rw [← hSt_eq, Finset.sum_congr rfl (fun x hx => hsame x (Finset.mem_filter.mp hx).1 x₀ hx₀
          ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hx₀').2.symm)),
          Finset.sum_const, nsmul_eq_mul]
      rw [h1, hSt_eq]
    rw [hSsum] at hsum0
    have hc0 : (S.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨x₀, hx₀⟩).ne'
    have hwx0 : w x₀ = 0 := (mul_eq_zero.mp hsum0).resolve_left hc0
    have := hnorm_w x₀; rw [hwx0, norm_zero] at this; norm_num at this
  obtain ⟨x₀, hx₀⟩ := hSt_ne
  obtain ⟨y₀, hy₀⟩ := hSf_ne
  have hsum_split : (St.card : ℂ) * w x₀ + (Sf.card : ℂ) * w y₀ = 0 := by
    rw [← hsum0, ← hunion, Finset.sum_union hdisj,
      Finset.sum_congr rfl (fun x hx => hsame x (Finset.mem_filter.mp hx).1 x₀
        (Finset.mem_filter.mp hx₀).1
        ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hx₀).2.symm)),
      Finset.sum_congr rfl (fun y hy => hsame y (Finset.mem_filter.mp hy).1 y₀
        (Finset.mem_filter.mp hy₀).1
        ((Finset.mem_filter.mp hy).2.trans (Finset.mem_filter.mp hy₀).2.symm)),
      Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have hcard_eq : St.card = Sf.card := by
    have h1 : (St.card : ℂ) * w x₀ = -((Sf.card : ℂ) * w y₀) :=
      eq_neg_of_add_eq_zero_left hsum_split
    have h2 := congrArg norm h1
    rw [norm_neg, norm_mul, norm_mul, hnorm_w x₀, hnorm_w y₀, mul_one, mul_one,
      Complex.norm_natCast, Complex.norm_natCast] at h2
    exact_mod_cast h2
  have hpair0 : w x₀ + w y₀ = 0 := by
    rw [hcard_eq, ← mul_add] at hsum_split
    have hc0 : (Sf.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨y₀, hy₀⟩).ne'
    exact (mul_eq_zero.mp hsum_split).resolve_left hc0
  have hxy_ne : x₀ ≠ y₀ := fun h => by
    have h1 := (Finset.mem_filter.mp hx₀).2; have h2 := (Finset.mem_filter.mp hy₀).2
    rw [h, h2] at h1; exact Bool.noConfusion h1
  have hS_eq : S = {x₀, y₀} := by
    let eS := S.orderIsoOfFin rfl
    let ix := eS.symm ⟨x₀, (Finset.mem_filter.mp hx₀).1⟩
    let iy := eS.symm ⟨y₀, (Finset.mem_filter.mp hy₀).1⟩
    have hixy : ix ≠ iy := fun h => hxy_ne (congrArg Subtype.val (eS.symm.injective h))
    have hsub_sum : ∑ j ∈ ({ix, iy} : Finset (Fin S.card)), (w ∘ S.orderEmbOfFin rfl) j = 0 := by
      rw [Finset.sum_pair hixy]
      have hx1 : (S.orderEmbOfFin rfl) ix = x₀ :=
        congrArg Subtype.val (eS.apply_symm_apply ⟨x₀, (Finset.mem_filter.mp hx₀).1⟩)
      have hy1 : (S.orderEmbOfFin rfl) iy = y₀ :=
        congrArg Subtype.val (eS.apply_symm_apply ⟨y₀, (Finset.mem_filter.mp hy₀).1⟩)
      simp only [Function.comp_apply, hx1, hy1, hpair0]
    have huniv : ({ix, iy} : Finset (Fin S.card)) = Finset.univ :=
      hmin.eq_univ_of_sum_eq_zero (Finset.insert_nonempty _ _) hsub_sum
    ext i
    constructor
    · intro hi
      have hmem : eS.symm ⟨i, hi⟩ ∈ ({ix, iy} : Finset (Fin S.card)) := by
        rw [huniv]; exact Finset.mem_univ _
      rw [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h
      · exact Finset.mem_insert.mpr (Or.inl (congrArg Subtype.val (eS.symm.injective h)))
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr
          (congrArg Subtype.val (eS.symm.injective h))))
    · intro hi
      rw [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl
      · exact (Finset.mem_filter.mp hx₀).1
      · exact (Finset.mem_filter.mp hy₀).1
  exact ⟨x₀, y₀, hS_eq, (Finset.mem_filter.mp hx₀).2, (Finset.mem_filter.mp hy₀).2, hpair0⟩

private lemma mann_coeff_sym_of_pair_partition {n s : ℕ} {ε : ℤ} {A : ℤ[X]}
    (side : Fin n → Bool) (exp : Fin n → ℕ) (sgn : Fin n → ℤ)
    (hε : ε = 1 ∨ ε = -1)
    (hsgn : ∀ i : Fin n, sgn i = if 0 < A.coeff (exp i) then 1 else -1)
    (hcount : ∀ (b : Bool) (j : ℕ),
      (Finset.univ.filter (fun i : Fin n => side i = b ∧ exp i = j)).card = (A.coeff j).natAbs)
    (P : Finset (Finset (Fin n)))
    (hP_disj : (P : Set (Finset (Fin n))).PairwiseDisjoint id)
    (hP_union : P.biUnion id = Finset.univ)
    (hP_pair : ∀ S ∈ P, ∃ x y : Fin n,
      S = {x, y} ∧ side x = true ∧ side y = false ∧ exp x + exp y = s ∧ sgn x * sgn y = ε) :
    ∀ j : ℕ, A.coeff j = if j ≤ s then ε * A.coeff (s - j) else 0 := by
  classical
  have hex_piece : ∀ i : Fin n, ∃ S ∈ P, i ∈ S := fun i => by
    have hmem : i ∈ P.biUnion id := by rw [hP_union]; exact Finset.mem_univ i
    exact Finset.mem_biUnion.mp hmem
  intro j
  let T_j := Finset.univ.filter (fun i : Fin n => side i = true ∧ exp i = j)
  let F_sj := Finset.univ.filter (fun i : Fin n => side i = false ∧ exp i = s - j)
  have hTj_card : T_j.card = (A.coeff j).natAbs := hcount true j
  by_cases hjs : j ≤ s
  · rw [ite_eq_left hjs]
    have hFsj_card : F_sj.card = (A.coeff (s - j)).natAbs := hcount false (s - j)
    let P_j := P.filter (fun S => ∃ x ∈ S, x ∈ T_j)
    have hTj_eq_Pj : T_j.card = P_j.card := by
      refine Finset.card_bij (fun x _ => (hex_piece x).choose)
        (fun x hx => Finset.mem_filter.mpr
          ⟨(hex_piece x).choose_spec.1, ⟨x, (hex_piece x).choose_spec.2, hx⟩⟩)
        (fun x₁ hx₁ x₂ hx₂ heq => by
          set S := (hex_piece x₁).choose
          have hS : S ∈ P := (hex_piece x₁).choose_spec.1
          have hx₁S : x₁ ∈ S := (hex_piece x₁).choose_spec.2
          have hx₂S : x₂ ∈ S := heq ▸ (hex_piece x₂).choose_spec.2
          obtain ⟨x, y, hSxy, _, hyf, _, _⟩ := hP_pair S hS
          rw [hSxy, Finset.mem_insert, Finset.mem_singleton] at hx₁S hx₂S
          have hx₁t := (Finset.mem_filter.mp hx₁).2.1
          have hx₂t := (Finset.mem_filter.mp hx₂).2.1
          rcases hx₁S with rfl | rfl
          · rcases hx₂S with rfl | rfl
            · rfl
            · rw [hyf] at hx₂t; exact Bool.noConfusion hx₂t
          · rw [hyf] at hx₁t; exact Bool.noConfusion hx₁t)
        (fun S hS => by
          obtain ⟨hSP, x, hxS, hxT⟩ := Finset.mem_filter.mp hS
          refine ⟨x, hxT, ?_⟩
          have hS' := (hex_piece x).choose_spec.1
          have hxS' := (hex_piece x).choose_spec.2
          by_contra hne
          exact Finset.disjoint_left.mp (hP_disj hS' hSP hne) hxS' hxS)
    have hFsj_eq_Pj : F_sj.card = P_j.card := by
      refine Finset.card_bij (fun y _ => (hex_piece y).choose)
        (fun y hy => by
          set S := (hex_piece y).choose
          have hS : S ∈ P := (hex_piece y).choose_spec.1
          have hyS : y ∈ S := (hex_piece y).choose_spec.2
          obtain ⟨x, y', hSxy, hxt, _, hsum_s, _⟩ := hP_pair S hS
          have hy_eq : y = y' := by
            rw [hSxy, Finset.mem_insert, Finset.mem_singleton] at hyS
            rcases hyS with rfl | rfl
            · have := (Finset.mem_filter.mp hy).2.1; rw [hxt] at this; exact Bool.noConfusion this
            · rfl
          subst hy_eq
          have hyj : exp y = s - j := (Finset.mem_filter.mp hy).2.2
          exact Finset.mem_filter.mpr ⟨hS, x, hSxy ▸ Finset.mem_insert_self _ _,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxt, by omega⟩⟩)
        (fun y₁ hy₁ y₂ hy₂ heq => by
          set S := (hex_piece y₁).choose
          have hS : S ∈ P := (hex_piece y₁).choose_spec.1
          have hy₁S : y₁ ∈ S := (hex_piece y₁).choose_spec.2
          have hy₂S : y₂ ∈ S := heq ▸ (hex_piece y₂).choose_spec.2
          obtain ⟨x, y, hSxy, hxt, _, _, _⟩ := hP_pair S hS
          rw [hSxy, Finset.mem_insert, Finset.mem_singleton] at hy₁S hy₂S
          have hy₁f := (Finset.mem_filter.mp hy₁).2.1
          have hy₂f := (Finset.mem_filter.mp hy₂).2.1
          rcases hy₁S with rfl | rfl
          · rw [hxt] at hy₁f; exact Bool.noConfusion hy₁f
          · rcases hy₂S with rfl | rfl
            · rw [hxt] at hy₂f; exact Bool.noConfusion hy₂f
            · rfl)
        (fun S hS => by
          obtain ⟨hSP, x, hxS, hxT⟩ := Finset.mem_filter.mp hS
          obtain ⟨x', y, hSxy, _, hyf, hsum_s, _⟩ := hP_pair S hSP
          have hx_eq : x = x' := by
            rw [hSxy, Finset.mem_insert, Finset.mem_singleton] at hxS
            rcases hxS with rfl | rfl
            · rfl
            · have := (Finset.mem_filter.mp hxT).2.1; rw [hyf] at this; exact Bool.noConfusion this
          subst hx_eq
          have hxj : exp x = j := (Finset.mem_filter.mp hxT).2.2
          have hyF : y ∈ F_sj := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyf, by omega⟩
          refine ⟨y, hyF, ?_⟩
          have hS' := (hex_piece y).choose_spec.1
          have hyS' := (hex_piece y).choose_spec.2
          by_contra hne
          exact Finset.disjoint_left.mp (hP_disj hS' hSP hne) hyS'
            (hSxy ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    have habs_eq : (A.coeff j).natAbs = (A.coeff (s - j)).natAbs := by omega
    by_cases h0 : A.coeff j = 0
    · have h0' : A.coeff (s - j) = 0 := Int.natAbs_eq_zero.mp (by rw [← habs_eq, h0]; rfl)
      rw [h0, h0', mul_zero]
    · obtain ⟨x, hxT⟩ := Finset.card_pos.mp (by rw [hTj_card]; exact Int.natAbs_pos.mpr h0)
      set S := (hex_piece x).choose
      have hS : S ∈ P := (hex_piece x).choose_spec.1
      have hxS : x ∈ S := (hex_piece x).choose_spec.2
      obtain ⟨x', y, hSxy, _, hyf, hsum_s, hprod_ε⟩ := hP_pair S hS
      have hx_eq : x = x' := by
        rw [hSxy, Finset.mem_insert, Finset.mem_singleton] at hxS
        rcases hxS with rfl | rfl
        · rfl
        · have := (Finset.mem_filter.mp hxT).2.1; rw [hyf] at this; exact Bool.noConfusion this
      subst hx_eq
      have hxj : exp x = j := (Finset.mem_filter.mp hxT).2.2
      have hyj : exp y = s - j := by omega
      rw [hsgn x, hsgn y, hxj, hyj] at hprod_ε
      rcases hε with hε1 | hε1 <;> rw [hε1] at hprod_ε ⊢
      · by_cases hp1 : 0 < A.coeff j <;> by_cases hp2 : 0 < A.coeff (s - j)
        · have := Int.natAbs_of_nonneg (le_of_lt hp1)
          have := Int.natAbs_of_nonneg (le_of_lt hp2); omega
        · simp [hp1, hp2] at hprod_ε
        · simp [hp1, hp2] at hprod_ε
        · have := Int.ofNat_natAbs_of_nonpos (not_lt.mp hp1)
          have := Int.ofNat_natAbs_of_nonpos (not_lt.mp hp2); omega
      · by_cases hp1 : 0 < A.coeff j <;> by_cases hp2 : 0 < A.coeff (s - j)
        · simp [hp1, hp2] at hprod_ε
        · have := Int.natAbs_of_nonneg (le_of_lt hp1)
          have := Int.ofNat_natAbs_of_nonpos (not_lt.mp hp2); omega
        · have := Int.ofNat_natAbs_of_nonpos (not_lt.mp hp1)
          have := Int.natAbs_of_nonneg (le_of_lt hp2); omega
        · simp [hp1, hp2] at hprod_ε
  · rw [ite_eq_right hjs]
    by_contra h0
    obtain ⟨x, hxT⟩ := Finset.card_pos.mp (by rw [hTj_card]; exact Int.natAbs_pos.mpr h0)
    set S := (hex_piece x).choose
    have hS : S ∈ P := (hex_piece x).choose_spec.1
    have hxS : x ∈ S := (hex_piece x).choose_spec.2
    obtain ⟨x', y, hSxy, _, hyf, hsum_s, _⟩ := hP_pair S hS
    have hx_eq : x = x' := by
      rw [hSxy, Finset.mem_insert, Finset.mem_singleton] at hxS
      rcases hxS with rfl | rfl
      · rfl
      · have := (Finset.mem_filter.mp hxT).2.1; rw [hyf] at this; exact Bool.noConfusion this
    subst hx_eq
    have hxj : exp x = j := (Finset.mem_filter.mp hxT).2.2
    omega

private lemma mann_uniform_pair_partition {n D k L : ℕ} {ζ : ℂ}
    (hL : 1 ≤ L) (hζ : IsRootOfUnity ζ)
    (hno1 : ∀ d : ℕ, 1 ≤ d → d ≤ D → ζ ^ (d * primorial (2 * L)) ≠ 1)
    (hno2 : ∀ d : ℕ, 1 ≤ d → d ≤ 2 * D → ζ ^ (2 * d) ≠ 1)
    (side : Fin n → Bool) (exp : Fin n → ℕ) (sgn : Fin n → ℤ) (w : Fin n → ℂ)
    (hw_def : ∀ i, w i =
      if side i then (sgn i : ℂ) * ζ ^ (k + exp i) else -(sgn i : ℂ) * ζ ^ (D - exp i))
    (hexp_le : ∀ i, exp i ≤ D)
    (hsgn_eq : ∀ i j, exp i = exp j → sgn i = sgn j)
    (hsgn_pm : ∀ i, sgn i = 1 ∨ sgn i = -1)
    (hn : n = 2 * L) (hw_fin : ∀ i, IsOfFinOrder (w i))
    (P : Finset (Finset (Fin n))) (hP_ne : ∀ S ∈ P, S.Nonempty)
    (hP_union : P.biUnion id = Finset.univ)
    (hP_min : ∀ S ∈ P, rootsOfUnity.IsMinimalVanishingRootSum (w ∘ S.orderEmbOfFin rfl)) :
    ∃ (s : ℕ) (ε : ℤ), (ε = 1 ∨ ε = -1) ∧
      ∀ S ∈ P, ∃ x y : Fin n,
        S = {x, y} ∧ side x = true ∧ side y = false ∧ exp x + exp y = s ∧ sgn x * sgn y = ε := by
  have hneg1_prim : (-1 : ℂ) ^ primorial (2 * L) = 1 := by
    obtain ⟨t, ht⟩ := two_dvd_primorial_of_two_le (by omega : 2 ≤ 2 * L)
    rw [ht, pow_mul, neg_one_sq, one_pow]
  have hpiece_ratio : ∀ S ∈ P, ∀ x ∈ S, ∀ y ∈ S,
      (w x * (w y)⁻¹) ^ primorial (2 * L) = 1 := by
    intro S hS x hx y hy
    obtain ⟨ρ, _, hρ_ne, hρ_pow⟩ := rootsOfUnity.exists_rotation_pow_primorial_eq_one (hP_min S hS)
    have hS_le : S.card ≤ 2 * L := by
      have := Finset.card_le_univ S; rw [Fintype.card_fin] at this; omega
    obtain ⟨q, hq⟩ := primorial_dvd_of_le hS_le
    let eS := S.orderIsoOfFin rfl
    have hx' := hρ_pow (eS.symm ⟨x, hx⟩); have hy' := hρ_pow (eS.symm ⟨y, hy⟩)
    have hex : (S.orderEmbOfFin rfl) (eS.symm ⟨x, hx⟩) = x :=
      congrArg Subtype.val (eS.apply_symm_apply ⟨x, hx⟩)
    have hey : (S.orderEmbOfFin rfl) (eS.symm ⟨y, hy⟩) = y :=
      congrArg Subtype.val (eS.apply_symm_apply ⟨y, hy⟩)
    simp only [Function.comp_apply, hex, hey] at hx' hy'
    have hx_big : (ρ * w x) ^ primorial (2 * L) = 1 := by rw [hq, pow_mul, hx', one_pow]
    have hy_big : (ρ * w y) ^ primorial (2 * L) = 1 := by rw [hq, pow_mul, hy', one_pow]
    have hwy_ne : w y ≠ 0 := by
      obtain ⟨m, hm, hp⟩ := isOfFinOrder_iff_pow_eq_one.mp (hw_fin y)
      intro h0; rw [h0, zero_pow hm.ne'] at hp; exact zero_ne_one hp
    rw [show w x * (w y)⁻¹ = (ρ * w x) * (ρ * w y)⁻¹ by field_simp [hρ_ne, hwy_ne],
      mul_pow, inv_pow, hx_big, hy_big, inv_one, mul_one]
  have hsame_exp : ∀ S ∈ P, ∀ x ∈ S, ∀ y ∈ S, side x = side y → exp x = exp y := by
    intro S hS x hx y hy hside
    by_contra hne
    have hrat := hpiece_ratio S hS x hx y hy
    have hsign_pow : ∀ (a b : ℂ), (a = 1 ∨ a = -1) → (b = 1 ∨ b = -1) →
        (a * b⁻¹) ^ primorial (2 * L) = 1 := by
      intro a b ha hb; rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [hneg1_prim]
    have hζ_pow_diff : ∀ a b : ℕ, a ≤ D → b ≤ D → a ≠ b →
        (ζ ^ a * (ζ ^ b)⁻¹) ^ primorial (2 * L) = 1 → False := by
      intro a b ha hb hab hpow
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · have h1 : ζ ^ (b - a) = (ζ ^ a * (ζ ^ b)⁻¹)⁻¹ := by
          rw [mul_inv, inv_inv, mul_comm, eq_mul_inv_iff_mul_eq₀ (pow_ne_zero a hζ.ne_zero),
            ← pow_add, Nat.sub_add_cancel hlt.le]
        exact hno1 (b - a) (by omega) (by omega) (by rw [pow_mul, h1, inv_pow, hpow, inv_one])
      · have h1 : ζ ^ (a - b) = ζ ^ a * (ζ ^ b)⁻¹ := by
          rw [eq_mul_inv_iff_mul_eq₀ (pow_ne_zero b hζ.ne_zero), ← pow_add,
            Nat.sub_add_cancel hgt.le]
        exact hno1 (a - b) (by omega) (by omega) (by rw [pow_mul, h1, hpow])
    have hsC : ∀ i, (sgn i : ℂ) = 1 ∨ (sgn i : ℂ) = -1 := fun i => by
      rcases hsgn_pm i with h | h <;> simp [h]
    cases hbx : side x with
    | true =>
      have hby : side y = true := hside.symm.trans hbx
      rw [hw_def x, hw_def y, ite_eq_left hbx, ite_eq_left hby, mul_inv, mul_mul_mul_comm,
        mul_pow, hsign_pow _ _ (hsC x) (hsC y), one_mul,
        show ζ ^ (k + exp x) * (ζ ^ (k + exp y))⁻¹ = ζ ^ exp x * (ζ ^ exp y)⁻¹ by
          rw [pow_add, pow_add, mul_inv]; field_simp [pow_ne_zero k hζ.ne_zero]] at hrat
      exact hζ_pow_diff _ _ (hexp_le x) (hexp_le y) hne hrat
    | false =>
      have hby : side y = false := hside.symm.trans hbx
      have hnx : -(sgn x : ℂ) = 1 ∨ -(sgn x : ℂ) = -1 := by
        rcases hsC x with h | h <;> [right; left] <;> simp [h]
      have hny : -(sgn y : ℂ) = 1 ∨ -(sgn y : ℂ) = -1 := by
        rcases hsC y with h | h <;> [right; left] <;> simp [h]
      rw [hw_def x, hw_def y, ite_eq_right (by rw [hbx]; decide),
        ite_eq_right (by rw [hby]; decide), mul_inv, mul_mul_mul_comm, mul_pow,
        hsign_pow _ _ hnx hny, one_mul] at hrat
      exact hζ_pow_diff (D - exp x) (D - exp y) (by omega) (by omega)
        (by have := hexp_le x; have := hexp_le y; omega) hrat
  have hpiece_pair : ∀ S ∈ P, ∃ x y : Fin n,
      S = {x, y} ∧ side x = true ∧ side y = false ∧ w x + w y = 0 := fun S hS =>
    minimal_vanishing_pair_of_two_sides hw_fin (hP_ne S hS) (hP_min S hS) (fun x hx y hy hside => by
      have hj := hsame_exp S hS x hx y hy hside
      rw [hw_def x, hw_def y, hside, hj, hsgn_eq x y hj])
  have hpair_eq : ∀ x y : Fin n, side x = true → side y = false → w x + w y = 0 →
      ζ ^ ((k : ℤ) - (D : ℤ) + (exp x : ℤ) + (exp y : ℤ)) = ((sgn x * sgn y : ℤ) : ℂ) := by
    intro x y hxt hyf h0
    rw [hw_def x, hw_def y, ite_eq_left hxt, ite_eq_right (by rw [hyf]; decide)] at h0
    have h1 : (sgn x : ℂ) * ζ ^ (k + exp x) = (sgn y : ℂ) * ζ ^ (D - exp y) := by
      linear_combination h0
    have hxs2 : (sgn x : ℂ) ^ 2 = 1 := by rcases hsgn_pm x with h | h <;> simp [h]
    have hmul : ζ ^ (k + exp x) = (sgn x : ℂ) * (sgn y : ℂ) * ζ ^ (D - exp y) := by
      have := congrArg ((sgn x : ℂ) * ·) h1
      calc ζ ^ (k + exp x) = (sgn x : ℂ) ^ 2 * ζ ^ (k + exp x) := by rw [hxs2, one_mul]
        _ = (sgn x : ℂ) * ((sgn x : ℂ) * ζ ^ (k + exp x)) := by ring
        _ = (sgn x : ℂ) * ((sgn y : ℂ) * ζ ^ (D - exp y)) := this
        _ = _ := by ring
    have hyD := hexp_le y
    have hexp : (k : ℤ) - (D : ℤ) + (exp x : ℤ) + (exp y : ℤ) =
        ((k + exp x : ℕ) : ℤ) - ((D - exp y : ℕ) : ℤ) := by omega
    rw [hexp, zpow_sub₀ hζ.ne_zero, zpow_natCast, zpow_natCast, hmul, Int.cast_mul]
    field_simp [pow_ne_zero (D - exp y) hζ.ne_zero]
  have hP_nonempty : P.Nonempty := by
    have h0 : (⟨0, by omega⟩ : Fin n) ∈ P.biUnion id := by rw [hP_union]; exact Finset.mem_univ _
    obtain ⟨S₀, hS₀, _⟩ := Finset.mem_biUnion.mp h0; exact ⟨S₀, hS₀⟩
  obtain ⟨S₀, hS₀⟩ := hP_nonempty
  obtain ⟨x₀, y₀, _, hx₀t, hy₀f, h0_pair⟩ := hpiece_pair S₀ hS₀
  set s : ℕ := exp x₀ + exp y₀
  set ε : ℤ := sgn x₀ * sgn y₀
  have hε_pm : ε = 1 ∨ ε = -1 := by
    dsimp only [ε]; rcases hsgn_pm x₀ with h1 | h1 <;> rcases hsgn_pm y₀ with h2 | h2 <;>
      simp [h1, h2]
  refine ⟨s, ε, hε_pm, fun S hS => ?_⟩
  obtain ⟨x, y, hSxy, hxt, hyf, hpair⟩ := hpiece_pair S hS
  have heq0 := hpair_eq x₀ y₀ hx₀t hy₀f h0_pair
  have heq1 := hpair_eq x y hxt hyf hpair
  have hs_eq : exp x + exp y = s := by
    by_contra hne
    have hdiv : ζ ^ (((exp x + exp y : ℕ) : ℤ) - (s : ℤ)) =
        ((sgn x * sgn y : ℤ) : ℂ) / (ε : ℂ) := by
      have hex : ((exp x + exp y : ℕ) : ℤ) - (s : ℤ) =
          ((k : ℤ) - (D : ℤ) + (exp x : ℤ) + (exp y : ℤ)) -
          ((k : ℤ) - (D : ℤ) + (exp x₀ : ℤ) + (exp y₀ : ℤ)) := by dsimp only [s]; push_cast; ring
      rw [hex, zpow_sub₀ hζ.ne_zero, heq1, heq0]
    have hsq1 : (((sgn x * sgn y : ℤ) : ℂ) / (ε : ℂ)) ^ 2 = 1 := by
      have h1 : ((sgn x * sgn y : ℤ) : ℂ) ^ 2 = 1 := by
        rcases hsgn_pm x with hx | hx <;> rcases hsgn_pm y with hy | hy <;> simp [hx, hy]
      have h2 : (ε : ℂ) ^ 2 = 1 := by rcases hε_pm with h | h <;> simp [h]
      rw [div_pow, h1, h2, div_one]
    have hs_le : s ≤ 2 * D := by have := hexp_le x₀; have := hexp_le y₀; omega
    have hxy_le : exp x + exp y ≤ 2 * D := by have := hexp_le x; have := hexp_le y; omega
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · set d := s - (exp x + exp y)
      have hz : ζ ^ (2 * d) = 1 := by
        have : (ζ ^ (-(d : ℤ))) ^ 2 = 1 := by
          rw [show -(d : ℤ) = ((exp x + exp y : ℕ) : ℤ) - (s : ℤ) by omega, hdiv, hsq1]
        rw [_root_.zpow_neg, zpow_natCast, inv_pow, inv_eq_one, ← pow_mul, mul_comm] at this
        exact this
      exact hno2 d (by omega) (by omega) hz
    · set d := exp x + exp y - s
      have hz : ζ ^ (2 * d) = 1 := by
        have : (ζ ^ (d : ℤ)) ^ 2 = 1 := by
          rw [show (d : ℤ) = ((exp x + exp y : ℕ) : ℤ) - (s : ℤ) by omega, hdiv, hsq1]
        rw [zpow_natCast, ← pow_mul, mul_comm] at this; exact this
      exact hno2 d (by omega) (by omega) hz
  have hε_eq : sgn x * sgn y = ε := by
    have hex_same : (k : ℤ) - (D : ℤ) + (exp x : ℤ) + (exp y : ℤ) =
        (k : ℤ) - (D : ℤ) + (exp x₀ : ℤ) + (exp y₀ : ℤ) := by
      have : exp x + exp y = exp x₀ + exp y₀ := hs_eq; omega
    have hC : ((sgn x * sgn y : ℤ) : ℂ) = (ε : ℂ) := by rw [← heq1, hex_same, heq0]
    exact_mod_cast hC
  exact ⟨x, y, hSxy, hxt, hyf, hs_eq, hε_eq⟩

/-- **Cyclotomic-root order bound via Mann's theorem (Gross–Hironaka–McMullen)**:
If `A ∈ ℤ[X]` has degree `D` (`A.coeff D ≠ 0`) and is not reciprocal or anti-reciprocal
(`A ≠ ± X^r * polyRev D A`), then every root of unity `ζ` solving `ζ^k * A(ζ) = (polyRev D A)(ζ)`
has order dividing either `d * primorial (2 * polyL1Norm A)` for some `1 ≤ d ≤ D`,
or `2 * d` for some `1 ≤ d ≤ 2 * D`. -/
theorem mann_cyclotomic_root_order_bound {D k : ℕ} {A : ℤ[X]} (hdeg : A.natDegree ≤ D)
    (hlead : A.coeff D ≠ 0)
    (hnotrec : ¬ ∃ (ε : ℤ) (r : ℕ), (ε = 1 ∨ ε = -1) ∧
      A = Polynomial.C ε * Polynomial.X ^ r * polyRev D A)
    {ζ : ℂ} (hζ : IsRootOfUnity ζ)
    (hroot : ζ ^ k * Polynomial.aeval ζ A = Polynomial.aeval ζ (polyRev D A)) :
    (∃ d : ℕ, 1 ≤ d ∧ d ≤ D ∧ ζ ^ (d * primorial (2 * polyL1Norm A)) = 1) ∨
    (∃ d : ℕ, 1 ≤ d ∧ d ≤ 2 * D ∧ ζ ^ (2 * d) = 1) := by
  classical
  by_contra hno
  push Not at hno
  rcases hno with ⟨hno1, hno2⟩
  -- Build the list of `L = polyL1Norm A` signed terms representing `A`
  let L := polyL1Norm A
  let sgnA : ℕ → ℤ := fun j => if 0 < A.coeff j then 1 else -1
  let terms : List (ℕ × ℤ) :=
    (List.range (D + 1)).flatMap fun j => List.replicate (A.coeff j).natAbs (j, sgnA j)
  have hterms_len : terms.length = L := by
    have hsum_range : ∀ n : ℕ,
        ((List.range n).flatMap fun j =>
          List.replicate (A.coeff j).natAbs (j, sgnA j)).length =
          ∑ j ∈ Finset.range n, (A.coeff j).natAbs := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [List.range_succ, List.flatMap_append, List.length_append, List.flatMap_singleton,
          List.length_replicate, Finset.sum_range_succ, ih]
    change terms.length = polyL1Norm A
    rw [polyL1Norm_eq_sum_range hdeg]
    exact hsum_range (D + 1)
  have hL_pos : 1 ≤ L := by
    change 1 ≤ polyL1Norm A
    rw [polyL1Norm_eq_sum_range hdeg]
    have hD_mem : D ∈ Finset.range (D + 1) := Finset.mem_range.mpr (Nat.lt_succ_self D)
    have h1 : 1 ≤ (A.coeff D).natAbs := Int.natAbs_pos.mpr hlead
    exact h1.trans (Finset.single_le_sum (f := fun j => (A.coeff j).natAbs)
      (fun _ _ => Nat.zero_le _) hD_mem)
  have h2dvd_prim : 2 ∣ primorial (2 * L) := two_dvd_primorial_of_two_le (by omega)
  have hneg1_prim : (-1 : ℂ) ^ primorial (2 * L) = 1 := by
    obtain ⟨t, ht⟩ := h2dvd_prim
    rw [ht, pow_mul, neg_one_sq, one_pow]
  have hterms_mem : ∀ p ∈ terms, p.1 ≤ D ∧ A.coeff p.1 ≠ 0 ∧ p.2 = sgnA p.1 := by
    intro p hp
    simp only [terms, List.mem_flatMap, List.mem_range, List.mem_replicate] at hp
    obtain ⟨j, hj, hne, rfl⟩ := hp
    exact ⟨Nat.lt_succ_iff.mp hj, Int.natAbs_ne_zero.mp hne, rfl⟩
  have hterms_count : ∀ j : ℕ, (terms.filter (fun p => p.1 == j)).length = (A.coeff j).natAbs := by
    intro j
    have hrec : ∀ n : ℕ,
        (((List.range n).flatMap fun i =>
            List.replicate (A.coeff i).natAbs (i, sgnA i)).filter (fun p => p.1 == j)).length =
          if j < n then (A.coeff j).natAbs else 0 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [List.range_succ, List.flatMap_append, List.filter_append, List.length_append,
          List.flatMap_singleton, ih]
        by_cases hjn : j = n
        · subst hjn
          have : (List.replicate (A.coeff j).natAbs (j, sgnA j)).filter (fun p => p.1 == j) =
              List.replicate (A.coeff j).natAbs (j, sgnA j) := by
            rw [List.filter_eq_self]; intro p hp
            rw [(List.mem_replicate.mp hp).2]; simp
          rw [this, List.length_replicate, ite_eq_right (lt_irrefl j),
            ite_eq_left (Nat.lt_succ_self j), zero_add]
        · have : (List.replicate (A.coeff n).natAbs (n, sgnA n)).filter
              (fun p => p.1 == j) = [] := by
            rw [List.filter_eq_nil_iff]; intro p hp
            rw [(List.mem_replicate.mp hp).2]; simp [Ne.symm hjn]
          rw [this, List.length_nil, add_zero]
          by_cases hlt : j < n
          · rw [ite_eq_left hlt, ite_eq_left (Nat.lt_succ_of_lt hlt)]
          · rw [ite_eq_right hlt, ite_eq_right (by omega)]
    rw [hrec (D + 1)]
    by_cases hj : j < D + 1
    · rw [ite_eq_left hj]
    · rw [ite_eq_right hj]
      have h0 : A.coeff j = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      simp [h0]
  -- Combine into an opaque `full : List (Bool × ℕ × ℤ)` of length `2 * L`
  obtain ⟨full, hfull_eq⟩ :
      ∃ full : List (Bool × ℕ × ℤ),
        full = terms.map (Prod.mk true) ++ terms.map (Prod.mk false) := ⟨_, rfl⟩
  have hfull_len : full.length = 2 * L := by
    rw [hfull_eq]; simp [hterms_len, two_mul]
  let w : Fin full.length → ℂ := fun i =>
    if (full[i]).1 then ((full[i]).2.2 : ℂ) * ζ ^ (k + (full[i]).2.1)
    else -((full[i]).2.2 : ℂ) * ζ ^ (D - (full[i]).2.1)
  have hfull_prop : ∀ i : Fin full.length,
      (full[i]).2.1 ≤ D ∧ A.coeff (full[i]).2.1 ≠ 0 ∧ (full[i]).2.2 = sgnA (full[i]).2.1 := by
    intro i
    have hmem : full[i] ∈ terms.map (Prod.mk true) ++ terms.map (Prod.mk false) :=
      hfull_eq ▸ List.getElem_mem i.isLt
    rw [List.mem_append, List.mem_map, List.mem_map] at hmem
    rcases hmem with ⟨p, hp, heq⟩ | ⟨p, hp, heq⟩ <;> · rw [← heq]; exact hterms_mem p hp
  have hsgn_cases : ∀ i : Fin full.length,
      ((full[i]).2.2 : ℂ) = 1 ∨ ((full[i]).2.2 : ℂ) = -1 := fun i => by
    have h2 := (hfull_prop i).2.2
    rw [h2]; dsimp only [sgnA]
    by_cases h : 0 < A.coeff (full[i]).2.1
    · left; rw [ite_eq_left h]; simp
    · right; rw [ite_eq_right h]; simp
  -- Verify `IsVanishingRootSum w`
  have hw_fin : ∀ i : Fin full.length, IsOfFinOrder (w i) := by
    intro i
    dsimp only [w]
    have hζf : IsOfFinOrder ζ := isOfFinOrder_of_isRootOfUnity hζ
    have hm1 : IsOfFinOrder (-1 : ℂ) :=
      isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by norm_num, by norm_num⟩
    by_cases hb : (full[i]).1 = true
    · rw [ite_eq_left hb]
      rcases hsgn_cases i with h1 | h1 <;> rw [h1]
      · rw [one_mul]; exact hζf.pow
      · exact hm1.mul hζf.pow
    · rw [ite_eq_right hb]
      rcases hsgn_cases i with h1 | h1 <;> rw [h1]
      · exact hm1.mul hζf.pow
      · rw [neg_neg, one_mul]; exact hζf.pow
  have hw_sum : ∑ i : Fin full.length, w i = 0 := by
    have hfin_list : ∑ i : Fin full.length, w i =
        (full.map fun e => if e.1 then (e.2.2 : ℂ) * ζ ^ (k + e.2.1)
          else -(e.2.2 : ℂ) * ζ ^ (D - e.2.1)).sum :=
      sum_fin_getElem_eq_list_sum full (fun e => if e.1 then (e.2.2 : ℂ) * ζ ^ (k + e.2.1)
        else -(e.2.2 : ℂ) * ζ ^ (D - e.2.1))
    rw [hfin_list, hfull_eq, List.map_append, List.sum_append, List.map_map, List.map_map]
    have hleft : (terms.map ((fun e : Bool × ℕ × ℤ =>
        if e.1 then (e.2.2 : ℂ) * ζ ^ (k + e.2.1) else -(e.2.2 : ℂ) * ζ ^ (D - e.2.1)) ∘
        Prod.mk true)).sum = ζ ^ k * Polynomial.aeval ζ A := by
      have h1 := list_flatMap_replicate_sum_eq (D := D) A (fun j => ζ ^ (k + j))
      change (terms.map fun p => (p.2 : ℂ) * ζ ^ (k + p.1)).sum = _
      rw [h1, Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hdeg), Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pow_add, zsmul_eq_mul]; ring
    have hright : (terms.map ((fun e : Bool × ℕ × ℤ =>
        if e.1 then (e.2.2 : ℂ) * ζ ^ (k + e.2.1) else -(e.2.2 : ℂ) * ζ ^ (D - e.2.1)) ∘
        Prod.mk false)).sum = -Polynomial.aeval ζ (polyRev D A) := by
      have h1 := list_flatMap_replicate_sum_eq (D := D) A (fun j => -(ζ ^ (D - j)))
      have h2 : (terms.map fun p => -(p.2 : ℂ) * ζ ^ (D - p.1)) =
          (terms.map fun p => (p.2 : ℂ) * -(ζ ^ (D - p.1))) :=
        List.map_congr_left fun p _ => by ring
      change (terms.map fun p => -(p.2 : ℂ) * ζ ^ (D - p.1)).sum = _
      rw [h2, h1, polyRev_def, map_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, eq_intCast]
      ring
    rw [hleft, hright, hroot, add_neg_cancel]
  -- Apply Mann's theorem via minimal-subsum partition!
  obtain ⟨P, hP_ne, hP_disj, hP_union, hP_min⟩ :=
    rootsOfUnity.isVanishingRootSum_iff_exists_partition.mp
      (rootsOfUnity.isVanishingRootSum_iff.mpr ⟨hw_fin, hw_sum⟩)
  obtain ⟨s, ε, hε_pm, hP_pair_all⟩ :=
    mann_uniform_pair_partition (D := D) (k := k) (L := L) hL_pos hζ hno1 hno2
      (fun i => (full[i]).1) (fun i => (full[i]).2.1) (fun i => (full[i]).2.2) w
      (fun i => rfl) (fun i => (hfull_prop i).1)
      (fun i j hij => by rw [(hfull_prop i).2.2, (hfull_prop j).2.2, hij])
      (fun i => by
        rcases hsgn_cases i with h | h
        · left; exact_mod_cast h
        · right; exact_mod_cast h)
      hfull_len hw_fin P hP_ne hP_union hP_min
  -- Count elements of `full` by `(b, j)`
  have hcount_full : ∀ (b : Bool) (j : ℕ),
      (Finset.univ.filter (fun i : Fin full.length => (full[i]).1 = b ∧ (full[i]).2.1 = j)).card =
        (A.coeff j).natAbs := by
    intro b j
    have hlist_filter : (full.filter (fun e => (e.1 == b) && (e.2.1 == j))).length =
        (A.coeff j).natAbs := by
      have hnil : (terms.filter (fun _ => false)) = [] :=
        List.filter_eq_nil_iff.mpr (fun _ _ => by simp)
      cases b with
      | true =>
        rw [hfull_eq]
        simp only [List.filter_append, List.length_append, List.filter_map, List.length_map,
          Function.comp_def, beq_self_eq_true, Bool.true_and, Bool.false_beq, Bool.not_true,
          Bool.false_and, hnil, List.length_nil, add_zero, hterms_count]
      | false =>
        rw [hfull_eq]
        simp only [List.filter_append, List.length_append, List.filter_map, List.length_map,
          Function.comp_def, beq_self_eq_true, Bool.true_and, Bool.true_beq, Bool.false_and,
          hnil, List.length_nil, zero_add, hterms_count]
    rw [← hlist_filter]
    have hcard_eq : ∀ (l : List (Bool × ℕ × ℤ)) (p : Bool × ℕ × ℤ → Bool),
        (Finset.univ.filter (fun i : Fin l.length => p l[i] = true)).card =
          (l.filter p).length := by
      intro l p
      induction l with
      | nil => simp
      | cons a tl ih =>
        rw [List.filter_cons]
        have hsplit : (Finset.univ.filter
            (fun i : Fin (a :: tl).length => p (a :: tl)[i] = true)).card =
            (if p a = true then 1 else 0) +
              (Finset.univ.filter (fun i : Fin tl.length => p tl[i] = true)).card := by
          simp only [List.length_cons, Fin.card_filter_univ_succ]
          have h0 : p (a :: tl)[(0 : Fin (tl.length + 1))] = p a := rfl
          have hs : ∀ i : Fin tl.length, p (a :: tl)[i.succ] = p tl[i] := fun _ => rfl
          simp only [h0, hs]
          split_ifs <;> omega
        rw [hsplit, ih]; cases hpa : p a <;> simp [add_comm]
    have h1 := hcard_eq full (fun e => (e.1 == b) && (e.2.1 == j))
    rw [← h1]
    congr 1
  have hcoeff_sym : ∀ j : ℕ, A.coeff j = if j ≤ s then ε * A.coeff (s - j) else 0 :=
    mann_coeff_sym_of_pair_partition (fun i => (full[i]).1) (fun i => (full[i]).2.1)
      (fun i => (full[i]).2.2) hε_pm (fun i => (hfull_prop i).2.2) hcount_full P hP_disj
      hP_union hP_pair_all
  -- Since `A.coeff D ≠ 0`, `D ≤ s`, so `r = s - D` gives `A = C ε * X ^ r * polyRev D A`!
  have hDs : D ≤ s := by
    by_contra hlt
    have := hcoeff_sym D
    rw [ite_eq_right hlt] at this
    exact hlead this
  apply hnotrec
  refine ⟨ε, s - D, hε_pm, ?_⟩
  ext j
  rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
  rw [hcoeff_sym j]
  by_cases hjs : j ≤ s
  · rw [ite_eq_left hjs]
    by_cases hge : s - D ≤ j
    · rw [ite_eq_left hge, coeff_polyRev_eq]
      have hleD : j - (s - D) ≤ D := by omega
      rw [ite_eq_left hleD]
      have hsub : D - (j - (s - D)) = s - j := by omega
      rw [hsub]
    · rw [ite_eq_right hge, mul_zero]
      have hgt : D < s - j := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg hgt), mul_zero]
  · rw [ite_eq_right hjs]
    have hge : s - D ≤ j := by omega
    rw [ite_eq_left hge, coeff_polyRev_eq]
    have hgtD : ¬ j - (s - D) ≤ D := by omega
    rw [ite_eq_right hgtD, mul_zero]

/-! ### 7. Kronecker–Weber Bridge and Reciprocal Characteristic Polynomial Factorization -/

/-- **Kronecker–Weber bridge**: Every algebraic integer `α : ℂ` whose generated extension
`ℚ(α)/ℚ` is abelian (`IsAbelianGalois ℚ ℚ⟮α⟯`) is a cyclotomic integer (`IsCyclotomicInt α`). -/
theorem isCyclotomicInt_of_isAbelianGalois {α : ℂ} (hint : IsIntegral ℤ α)
    (hab : IsAbelianGalois ℚ (IntermediateField.adjoin ℚ ({α} : Set ℂ))) :
    IsCyclotomicInt α := by
  let E := IntermediateField.adjoin ℚ ({α} : Set ℂ)
  have hfd : FiniteDimensional ℚ E :=
    IntermediateField.adjoin.finiteDimensional (hint.tower_top)
  have : NumberField E := { to_finiteDimensional := hfd }
  obtain ⟨n, hn, ⟨φ⟩⟩ := TauCeti.ClassFieldTheory.kroneckerWeber E
  have : NeZero n := ⟨hn⟩
  have : IsCyclotomicExtension {n} ℚ (CyclotomicField n ℚ) :=
    CyclotomicField.isCyclotomicExtension n ℚ
  have : IsCyclotomicExtension {n} ℚ (Complex.cyclotomicIntermediateField n) :=
    Complex.isCyclotomicExtension_cyclotomicIntermediateField n
  have : Polynomial.IsSplittingField ℚ (CyclotomicField n ℚ) (Polynomial.X ^ n - 1) :=
    IsCyclotomicExtension.isSplittingField_X_pow_sub_one n ℚ (CyclotomicField n ℚ)
  have : Polynomial.IsSplittingField ℚ (Complex.cyclotomicIntermediateField n)
      (Polynomial.X ^ n - 1) :=
    IsCyclotomicExtension.isSplittingField_X_pow_sub_one n ℚ
      (Complex.cyclotomicIntermediateField n)
  let ψ : CyclotomicField n ℚ →ₐ[ℚ] Complex.cyclotomicIntermediateField n :=
    ((Polynomial.IsSplittingField.algEquiv (CyclotomicField n ℚ)
        (Polynomial.X ^ n - 1 : ℚ[X])).trans
      (Polynomial.IsSplittingField.algEquiv (Complex.cyclotomicIntermediateField n)
        (Polynomial.X ^ n - 1 : ℚ[X])).symm).toAlgHom
  let τ : E →ₐ[ℚ] ℂ := (Complex.cyclotomicIntermediateField n).val.comp (ψ.comp φ)
  let αE : E := ⟨α, IntermediateField.mem_adjoin_simple_self ℚ α⟩
  let β : ℂ := τ αE
  have hβ_mem : β ∈ Complex.cyclotomicIntermediateField n := (ψ (φ αE)).2
  have hα_intQ : IsIntegral ℚ α := hint.tower_top
  have hβ_root : Polynomial.aeval β (minpoly ℚ α) = 0 := by
    have h1 : Polynomial.aeval αE (minpoly ℚ α) = 0 := by
      apply E.val.injective
      change E.val (Polynomial.aeval αE (minpoly ℚ α)) = E.val 0
      rw [← Polynomial.aeval_algHom_apply, map_zero]
      exact minpoly.aeval ℚ α
    rw [show β = τ αE from rfl, Polynomial.aeval_algHom_apply, h1, map_zero]
  have hmin_eq : minpoly ℚ β = minpoly ℚ α :=
    (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hα_intQ) hβ_root
      (minpoly.monic hα_intQ)).symm
  have hβ_alg : IsAlgebraic ℚ β := ⟨minpoly ℚ α, minpoly.ne_zero hα_intQ, hβ_root⟩
  have hα_conj : α ∈ conjFinset β := by
    rw [mem_conjFinset_iff hβ_alg, hmin_eq, Polynomial.mem_rootSet]
    exact ⟨minpoly.ne_zero hα_intQ, minpoly.aeval ℚ α⟩
  rw [← image_cyclotomicRingHom_eq_conjFinset hβ_mem, Finset.mem_image] at hα_conj
  obtain ⟨u, _, hu⟩ := hα_conj
  have hα_mem : α ∈ Complex.cyclotomicIntermediateField n := by
    rw [← hu, Complex.cyclotomicRingHom_apply,
      Complex.cyclotomicRingEquiv_coe n u ⟨β, hβ_mem⟩]
    exact (Complex.cyclotomicSubfieldAut n u ⟨β, hβ_mem⟩).2
  exact isCyclotomicInt_iff.mpr ⟨hint, n, Nat.pos_of_ne_zero hn, hα_mem⟩

/-- Contrapositive of the Kronecker–Weber bridge: if an algebraic integer `α : ℂ` is not a
cyclotomic integer, then `ℚ(α)/ℚ` is not an abelian Galois extension. -/
theorem not_isAbelianGalois_of_not_isCyclotomicInt {α : ℂ} (hint : IsIntegral ℤ α)
    (hnc : ¬ IsCyclotomicInt α) :
    ¬ IsAbelianGalois ℚ (IntermediateField.adjoin ℚ ({α} : Set ℂ)) :=
  fun hab => hnc (isCyclotomicInt_of_isAbelianGalois hint hab)

/-- Complex quadratic factorization of `extendRecipPoly Γ v m`:
`(extendRecipPoly Γ v m).map (Int.castRingHom ℂ) = ∏ i, (X^2 - λ_i X + 1)`. -/
theorem extendRecipPoly_map_complex {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (v : V) (m : ℕ) :
    (extendRecipPoly Γ v m).map (Int.castRingHom ℂ) =
      ∏ i : Fin (Fintype.card (V ⊕ Fin m)),
        (Polynomial.X ^ 2 -
          Polynomial.C (((extendGraph Γ v m).adjEigenvalues i : ℂ)) * Polynomial.X + 1) := by
  let P : ℂ[X] := (extendRecipPoly Γ v m).map (Int.castRingHom ℂ)
  let Q : ℂ[X] := ∏ i : Fin (Fintype.card (V ⊕ Fin m)),
    (Polynomial.X ^ 2 -
      Polynomial.C (((extendGraph Γ v m).adjEigenvalues i : ℂ)) * Polynomial.X + 1)
  have hchar : (extendCharpoly Γ v m).map (Int.castRingHom ℂ) =
      ∏ i : Fin (Fintype.card (V ⊕ Fin m)),
        (Polynomial.X - Polynomial.C (((extendGraph Γ v m).adjEigenvalues i : ℂ))) := by
    have hR := extendCharpoly_map_real Γ v m
    rw [SimpleGraph.charpoly_adjMatrix_real_eq_prod] at hR
    have hcomp : Int.castRingHom ℂ = Complex.ofRealHom.comp (Int.castRingHom ℝ) :=
      RingHom.ext_int _ _
    rw [hcomp, ← Polynomial.map_map, hR, Polynomial.map_prod]
    refine Finset.prod_congr rfl fun i _ => by simp
  have heval : ∀ t : ℂ, t ≠ 0 → P.eval t = Q.eval t := by
    intro t ht
    have hP : P.eval t = Polynomial.aeval t (extendRecipPoly Γ v m) := by
      simp [P, Polynomial.aeval_def, Polynomial.eval_map]
    rw [hP, extendRecipPoly_def,
      aeval_recipLift (by rw [extendCharpoly_natDegree]) ht]
    have hchar_eval : Polynomial.aeval (t + t⁻¹) (extendCharpoly Γ v m) =
        ∏ i : Fin (Fintype.card (V ⊕ Fin m)),
          ((t + t⁻¹) - ((extendGraph Γ v m).adjEigenvalues i : ℂ)) := by
      rw [← Polynomial.eval_map_algebraMap, show algebraMap ℤ ℂ = Int.castRingHom ℂ from rfl,
        hchar, Polynomial.eval_prod]
      refine Finset.prod_congr rfl fun i _ => by simp
    rw [hchar_eval]
    have hcard : Fintype.card V + m = Fintype.card (V ⊕ Fin m) := by simp
    rw [hcard, show t ^ Fintype.card (V ⊕ Fin m) = ∏ _i : Fin (Fintype.card (V ⊕ Fin m)), t by simp,
      ← Finset.prod_mul_distrib]
    rw [show Q.eval t = ∏ i : Fin (Fintype.card (V ⊕ Fin m)),
        (t ^ 2 - ((extendGraph Γ v m).adjEigenvalues i : ℂ) * t + 1) by
      simp [Q, Polynomial.eval_prod]]
    refine Finset.prod_congr rfl fun i _ => ?_
    field_simp [ht]
    ring
  by_contra hne
  have hsub_ne : P - Q ≠ 0 := sub_ne_zero.mpr hne
  have hinf : Set.Infinite {t : ℂ | t ≠ 0} := by
    have h := Set.infinite_univ.sdiff (Set.finite_singleton (0 : ℂ))
    simpa [Set.sdiff_eq, Set.compl_singleton_eq] using h
  have hsub_roots : {t : ℂ | t ≠ 0} ⊆ ((P - Q).roots.toFinset : Set ℂ) := by
    intro t ht
    simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hsub_ne,
      Polynomial.IsRoot, Polynomial.eval_sub, heval t ht, sub_self]
  exact hinf ((P - Q).roots.toFinset.finite_toSet.subset hsub_roots)

/-- The leading (`2 * |V|`-th) coefficient of `graphPolyA Γ v` is `1`. -/
theorem graphPolyA_coeff_top {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (v : V) :
    (graphPolyA Γ v).coeff (2 * Fintype.card V) = 1 := by
  have hF0_monic : ((extendRecipPoly Γ v 0).map (Int.castRingHom ℂ)).Monic ∧
      ((extendRecipPoly Γ v 0).map (Int.castRingHom ℂ)).natDegree = 2 * Fintype.card V := by
    rw [extendRecipPoly_map_complex]
    have hq_monic : ∀ i : Fin (Fintype.card (V ⊕ Fin 0)),
        (Polynomial.X ^ 2 -
          Polynomial.C (((extendGraph Γ v 0).adjEigenvalues i : ℂ)) * Polynomial.X + 1).Monic := by
      intro i
      have h1 : (Polynomial.X ^ 2 : ℂ[X]).Monic := Polynomial.monic_X_pow 2
      have hdeg1 : (Polynomial.C (((extendGraph Γ v 0).adjEigenvalues i : ℂ)) * Polynomial.X -
          1 : ℂ[X]).degree < (Polynomial.X ^ 2 : ℂ[X]).degree := by
        calc _ ≤ max (Polynomial.C (((extendGraph Γ v 0).adjEigenvalues i : ℂ)) *
                  Polynomial.X).degree (1 : ℂ[X]).degree := Polynomial.degree_sub_le _ _
          _ < (2 : WithBot ℕ) := by
            rw [max_lt_iff]
            refine ⟨(Polynomial.degree_C_mul_X_le _).trans_lt (by decide), by simp⟩
          _ = (Polynomial.X ^ 2 : ℂ[X]).degree := by simp
      have heq : Polynomial.X ^ 2 -
          Polynomial.C (((extendGraph Γ v 0).adjEigenvalues i : ℂ)) * Polynomial.X + 1 =
          Polynomial.X ^ 2 -
          (Polynomial.C (((extendGraph Γ v 0).adjEigenvalues i : ℂ)) * Polynomial.X - 1) := by ring
      rw [heq]
      exact h1.sub_of_left hdeg1
    have hq_deg : ∀ i : Fin (Fintype.card (V ⊕ Fin 0)),
        (Polynomial.X ^ 2 -
          Polynomial.C (((extendGraph Γ v 0).adjEigenvalues i : ℂ)) * Polynomial.X + 1).natDegree =
          2 := by
      intro i
      have heq : Polynomial.X ^ 2 -
          Polynomial.C (((extendGraph Γ v 0).adjEigenvalues i : ℂ)) * Polynomial.X + 1 =
          Polynomial.X ^ 2 -
          (Polynomial.C (((extendGraph Γ v 0).adjEigenvalues i : ℂ)) * Polynomial.X - 1) := by ring
      rw [heq]
      have hlt : (Polynomial.C (((extendGraph Γ v 0).adjEigenvalues i : ℂ)) * Polynomial.X -
          1 : ℂ[X]).natDegree < (Polynomial.X ^ 2 : ℂ[X]).natDegree := by
        rw [Polynomial.natDegree_X_pow]
        calc _ ≤ max (Polynomial.C (((extendGraph Γ v 0).adjEigenvalues i : ℂ)) *
                Polynomial.X).natDegree (1 : ℂ[X]).natDegree := Polynomial.natDegree_sub_le _ _
          _ ≤ max 1 0 := max_le_max ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)) (by simp)
          _ < 2 := by decide
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
    refine ⟨Polynomial.monic_prod_of_monic _ _ (fun i _ => hq_monic i), ?_⟩
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ => hq_monic i)]
    simp_rw [hq_deg]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.card_sum, Fintype.card_fin,
      Nat.add_zero, smul_eq_mul, mul_comm]
  have hF0_coeff : (extendRecipPoly Γ v 0).coeff (2 * Fintype.card V) = 1 := by
    have h1 : ((extendRecipPoly Γ v 0).map (Int.castRingHom ℂ)).coeff (2 * Fintype.card V) = 1 := by
      rw [← hF0_monic.2]; exact hF0_monic.1.leadingCoeff
    rw [Polynomial.coeff_map, eq_intCast] at h1
    exact_mod_cast h1
  have hF0_deg : (extendRecipPoly Γ v 0).natDegree ≤ 2 * Fintype.card V := by
    rw [extendRecipPoly_def, Nat.add_zero]
    exact natDegree_recipLift_le (Fintype.card V) (extendCharpoly Γ v 0)
  have hform := extendRecipPoly_formula Γ v 0
  have hcoeff := congrArg (fun p : ℤ[X] => p.coeff (2 * Fintype.card V + 2)) hform
  simp only [Nat.mul_zero, zero_add] at hcoeff
  have hLHS : ((Polynomial.X ^ 2 - 1) * extendRecipPoly Γ v 0).coeff (2 * Fintype.card V + 2) =
      (extendRecipPoly Γ v 0).coeff (2 * Fintype.card V) := by
    rw [sub_mul, one_mul, Polynomial.coeff_sub, Polynomial.coeff_X_pow_mul',
      ite_eq_left (by omega : 2 ≤ 2 * Fintype.card V + 2),
      show 2 * Fintype.card V + 2 - 2 = 2 * Fintype.card V by omega,
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : (extendRecipPoly Γ v 0).natDegree <
        2 * Fintype.card V + 2), sub_zero]
  have hRHS : (Polynomial.X ^ 2 * graphPolyA Γ v -
      polyRev (2 * Fintype.card V) (graphPolyA Γ v)).coeff (2 * Fintype.card V + 2) =
      (graphPolyA Γ v).coeff (2 * Fintype.card V) := by
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow_mul',
      ite_eq_left (by omega : 2 ≤ 2 * Fintype.card V + 2),
      show 2 * Fintype.card V + 2 - 2 = 2 * Fintype.card V by omega,
      Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt
        (natDegree_polyRev_le (2 * Fintype.card V) (graphPolyA Γ v)) (by omega)), sub_zero]
  rw [hLHS, hRHS, hF0_coeff] at hcoeff
  exact hcoeff.symm

end Papers.arxiv_1004_0665
