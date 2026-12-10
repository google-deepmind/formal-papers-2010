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

public import Papers.arxiv_1004_0665.Graph.Examples.Certificates

import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import PaperLib.Combinatorics.SpectralGraph.SpectralOperations

/-!
# Section 10: Base Graphs, Exact $A_i(t)$, and Allowed Cyclotomic Orders

This module builds the base-graph data for **Example 10.1.9 (`ex:threecases`)** and
**Corollary 10.1.10** of Calegari–Morrison–Snyder (arXiv:1004.0665v2) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

- Defines the three base graphs `gamma1 : SimpleGraph (Fin 7)`, `gamma2 : SimpleGraph (Fin 6)`,
  and `gamma3 : SimpleGraph (Fin 8)` with base vertex `v = 0`.
- Computes their exact polynomials $A_1(t), A_2(t), A_3(t)$ (`graphPolyA`) and exact quartic
  trace constants $K(\Gamma_1) = 2$, $K(\Gamma_2) = 4$, $K(\Gamma_3) = 8$ (`graphK`).
- Proves via Mann's theorem (`mann_cyclotomic_root_order_bound`) and kernel-verified modular
  order certificates (`GraphExampleData`) that every cyclotomic root $t$ of $F_{i,m}(t)$ has
  $\mathrm{ord}(t^2) \in \{1, 2, 3, 4, 8\}$ ($i=1$), $\{1, 2, 3, 4, 6\}$ ($i=2$), or
  $\{1, 2, 3, 4, 6, 8\}$ ($i=3$).
-/

public section

open scoped BigOperators ComplexConjugate Matrix Polynomial Real
open Complex Matrix Polynomial SimpleGraph

namespace Papers.arxiv_1004_0665

/-! ### 1. Concrete Base Graphs $\Gamma_1$, $\Gamma_2$, $\Gamma_3$ -/

/-- Base graph $\Gamma_1$ on `Fin 7`: two length-3 arms `0-1-2-3` and `0-4-5-6` from `v = 0`. -/
@[expose] def gamma1 : SimpleGraph (Fin 7) where
  Adj u v :=
    let p := (u.val, v.val)
    let q := (v.val, u.val)
    let E : List (ℕ × ℕ) := [(0, 1), (1, 2), (2, 3), (0, 4), (4, 5), (5, 6)]
    p ∈ E ∨ q ∈ E
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u => by fin_cases u <;> decide⟩

instance instDecidableRelGamma1 : DecidableRel gamma1.Adj :=
  fun _ _ => by dsimp [gamma1]; infer_instance

/-- Base graph $\Gamma_2$ on `Fin 6`: 6-cycle `0-1-2-3-5-4-0` with base vertex `v = 0`. -/
@[expose] def gamma2 : SimpleGraph (Fin 6) where
  Adj u v :=
    let p := (u.val, v.val)
    let q := (v.val, u.val)
    let E : List (ℕ × ℕ) := [(0, 1), (1, 2), (2, 3), (0, 4), (4, 5), (5, 3)]
    p ∈ E ∨ q ∈ E
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u => by fin_cases u <;> decide⟩

instance instDecidableRelGamma2 : DecidableRel gamma2.Adj :=
  fun _ _ => by dsimp [gamma2]; infer_instance

/-- Base graph $\Gamma_3$ on `Fin 8`: 6-cycle `0-1-2-3-5-4-0` plus tail `3-6-7`, base `v = 0`. -/
@[expose] def gamma3 : SimpleGraph (Fin 8) where
  Adj u v :=
    let p := (u.val, v.val)
    let q := (v.val, u.val)
    let E : List (ℕ × ℕ) := [(0, 1), (1, 2), (2, 3), (0, 4), (4, 5), (5, 3), (3, 6), (6, 7)]
    p ∈ E ∨ q ∈ E
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u => by fin_cases u <;> decide⟩

instance instDecidableRelGamma3 : DecidableRel gamma3.Adj :=
  fun _ _ => by dsimp [gamma3]; infer_instance

theorem gamma1_connected : gamma1.Connected := by
  refine ⟨fun u v => ?_⟩
  have h0 : ∀ w : Fin 7, gamma1.Reachable 0 w := by
    intro w
    fin_cases w
    · exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable (by decide)
    · exact (SimpleGraph.Adj.reachable (by decide : gamma1.Adj 0 1)).trans
        (SimpleGraph.Adj.reachable (by decide))
    · exact ((SimpleGraph.Adj.reachable (by decide : gamma1.Adj 0 1)).trans
        (SimpleGraph.Adj.reachable (by decide : gamma1.Adj 1 2))).trans
        (SimpleGraph.Adj.reachable (by decide))
    · exact SimpleGraph.Adj.reachable (by decide)
    · exact (SimpleGraph.Adj.reachable (by decide : gamma1.Adj 0 4)).trans
        (SimpleGraph.Adj.reachable (by decide))
    · exact ((SimpleGraph.Adj.reachable (by decide : gamma1.Adj 0 4)).trans
        (SimpleGraph.Adj.reachable (by decide : gamma1.Adj 4 5))).trans
        (SimpleGraph.Adj.reachable (by decide))
  exact (h0 u).symm.trans (h0 v)

theorem gamma2_connected : gamma2.Connected := by
  refine ⟨fun u v => ?_⟩
  have h0 : ∀ w : Fin 6, gamma2.Reachable 0 w := by
    intro w
    fin_cases w
    · exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable (by decide)
    · exact (SimpleGraph.Adj.reachable (by decide : gamma2.Adj 0 1)).trans
        (SimpleGraph.Adj.reachable (by decide))
    · exact ((SimpleGraph.Adj.reachable (by decide : gamma2.Adj 0 1)).trans
        (SimpleGraph.Adj.reachable (by decide : gamma2.Adj 1 2))).trans
        (SimpleGraph.Adj.reachable (by decide))
    · exact SimpleGraph.Adj.reachable (by decide)
    · exact (SimpleGraph.Adj.reachable (by decide : gamma2.Adj 0 4)).trans
        (SimpleGraph.Adj.reachable (by decide))
  exact (h0 u).symm.trans (h0 v)

theorem gamma3_connected : gamma3.Connected := by
  refine ⟨fun u v => ?_⟩
  have h0 : ∀ w : Fin 8, gamma3.Reachable 0 w := by
    intro w
    fin_cases w
    · exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable (by decide)
    · exact (SimpleGraph.Adj.reachable (by decide : gamma3.Adj 0 1)).trans
        (SimpleGraph.Adj.reachable (by decide))
    · exact ((SimpleGraph.Adj.reachable (by decide : gamma3.Adj 0 1)).trans
        (SimpleGraph.Adj.reachable (by decide : gamma3.Adj 1 2))).trans
        (SimpleGraph.Adj.reachable (by decide))
    · exact SimpleGraph.Adj.reachable (by decide)
    · exact (SimpleGraph.Adj.reachable (by decide : gamma3.Adj 0 4)).trans
        (SimpleGraph.Adj.reachable (by decide))
    · exact (((SimpleGraph.Adj.reachable (by decide : gamma3.Adj 0 1)).trans
        (SimpleGraph.Adj.reachable (by decide : gamma3.Adj 1 2))).trans
        (SimpleGraph.Adj.reachable (by decide : gamma3.Adj 2 3))).trans
        (SimpleGraph.Adj.reachable (by decide))
    · exact ((((SimpleGraph.Adj.reachable (by decide : gamma3.Adj 0 1)).trans
        (SimpleGraph.Adj.reachable (by decide : gamma3.Adj 1 2))).trans
        (SimpleGraph.Adj.reachable (by decide : gamma3.Adj 2 3))).trans
        (SimpleGraph.Adj.reachable (by decide : gamma3.Adj 3 6))).trans
        (SimpleGraph.Adj.reachable (by decide))
  exact (h0 u).symm.trans (h0 v)

theorem gamma1_isBipartite : gamma1.IsBipartite :=
  ⟨SimpleGraph.Coloring.mk (fun u : Fin 7 =>
    match u.val with | 0 | 2 | 5 => 0 | _ => 1)
    (fun {u v} h => by fin_cases u <;> fin_cases v <;> simp_all [gamma1])⟩

theorem gamma2_isBipartite : gamma2.IsBipartite :=
  ⟨SimpleGraph.Coloring.mk (fun u : Fin 6 =>
    match u.val with | 0 | 2 | 5 => 0 | _ => 1)
    (fun {u v} h => by fin_cases u <;> fin_cases v <;> simp_all [gamma2])⟩

theorem gamma3_isBipartite : gamma3.IsBipartite :=
  ⟨SimpleGraph.Coloring.mk (fun u : Fin 8 =>
    match u.val with | 0 | 2 | 5 | 6 => 0 | _ => 1)
    (fun {u v} h => by fin_cases u <;> fin_cases v <;> simp_all [gamma3])⟩

/-- Exact quartic trace constants $K(\Gamma_1) = 2$, $K(\Gamma_2) = 4$, $K(\Gamma_3) = 8$. -/
theorem graphK_gamma1 : graphK gamma1 0 = 2 := by
  decide +kernel

theorem graphK_gamma2 : graphK gamma2 0 = 4 := by
  decide +kernel

theorem graphK_gamma3 : graphK gamma3 0 = 8 := by
  decide +kernel

/-! ### 2. Exact Characteristic Polynomials, Deleted Spectral Bounds, and $A_1, A_2, A_3$ -/

private lemma pathGraph_charpoly_2 :
    ((pathGraph 2).adjMatrix ℤ).charpoly = Polynomial.X ^ 2 - 1 := by
  rw [SimpleGraph.charpoly_adjMatrix_pathGraph_add_two ℤ 0,
    SimpleGraph.charpoly_adjMatrix_pathGraph_one,
    SimpleGraph.charpoly_adjMatrix_pathGraph_zero]
  ring

private lemma pathGraph_charpoly_3 :
    ((pathGraph 3).adjMatrix ℤ).charpoly = Polynomial.X ^ 3 - 2 * Polynomial.X := by
  rw [SimpleGraph.charpoly_adjMatrix_pathGraph_add_two ℤ 1,
    pathGraph_charpoly_2, SimpleGraph.charpoly_adjMatrix_pathGraph_one]
  ring

private lemma pathGraph_charpoly_4 :
    ((pathGraph 4).adjMatrix ℤ).charpoly = Polynomial.X ^ 4 - 3 * Polynomial.X ^ 2 + 1 := by
  rw [SimpleGraph.charpoly_adjMatrix_pathGraph_add_two ℤ 2,
    pathGraph_charpoly_3, pathGraph_charpoly_2]
  ring

private lemma pathGraph_charpoly_5 :
    ((pathGraph 5).adjMatrix ℤ).charpoly =
      Polynomial.X ^ 5 - 4 * Polynomial.X ^ 3 + 3 * Polynomial.X := by
  rw [SimpleGraph.charpoly_adjMatrix_pathGraph_add_two ℤ 3,
    pathGraph_charpoly_4, pathGraph_charpoly_3]
  ring

private lemma pathGraph_charpoly_6 :
    ((pathGraph 6).adjMatrix ℤ).charpoly =
      Polynomial.X ^ 6 - 5 * Polynomial.X ^ 4 + 6 * Polynomial.X ^ 2 - 1 := by
  rw [SimpleGraph.charpoly_adjMatrix_pathGraph_add_two ℤ 4,
    pathGraph_charpoly_5, pathGraph_charpoly_4]
  ring

private lemma pathGraph_charpoly_7 :
    ((pathGraph 7).adjMatrix ℤ).charpoly =
      Polynomial.X ^ 7 - 6 * Polynomial.X ^ 5 + 10 * Polynomial.X ^ 3 - 4 * Polynomial.X := by
  rw [SimpleGraph.charpoly_adjMatrix_pathGraph_add_two ℤ 5,
    pathGraph_charpoly_6, pathGraph_charpoly_5]
  ring

private lemma extendCharpoly_eq_adjMatrix_charpoly {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (v : V) (m : ℕ) :
    extendCharpoly Γ v m = ((extendGraph Γ v m).adjMatrix ℤ).charpoly := by
  apply Polynomial.map_injective (Int.castRingHom ℝ) Int.cast_injective
  rw [extendCharpoly_map_real, ← Matrix.charpoly_map]
  congr 1; ext a b; simp [SimpleGraph.adjMatrix_apply]

private lemma extendCharpoly_zero_eq {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (v : V) :
    extendCharpoly Γ v 0 = (Γ.adjMatrix ℤ).charpoly := by
  rw [extendCharpoly_eq_adjMatrix_charpoly]
  let e : extendGraph Γ v 0 ≃g Γ :=
    { toFun := fun | .inl u => u | .inr i => Fin.elim0 i
      invFun := Sum.inl
      left_inv := fun | .inl _ => rfl | .inr i => Fin.elim0 i
      right_inv := fun _ => rfl
      map_rel_iff' := by
        intro x y
        cases x with
        | inl u => cases y with
          | inl w => simp [extendGraph_adj]
          | inr j => exact Fin.elim0 j
        | inr i => exact Fin.elim0 i }
  exact e.charpoly_adjMatrix_eq ℤ

private lemma charpoly_sum_eq_mul {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] :
    ((SimpleGraph.sum G H).adjMatrix ℤ).charpoly =
      (G.adjMatrix ℤ).charpoly * (H.adjMatrix ℤ).charpoly := by
  have hmat : (SimpleGraph.sum G H).adjMatrix ℤ =
      Matrix.fromBlocks (G.adjMatrix ℤ) 0 0 (H.adjMatrix ℤ) := by
    ext x y
    cases x <;> cases y <;> simp [SimpleGraph.adjMatrix_apply, SimpleGraph.sum_adj]
  rw [hmat, Matrix.charpoly_fromBlocks_zero₁₂]

private lemma adjSpectralRadius_le_two_of_charpoly_roots {W : Type*} [Fintype W] [DecidableEq W]
    [Nonempty W] (G : SimpleGraph W) [DecidableRel G.Adj]
    (hroots : ∀ x : ℝ, ((G.adjMatrix ℤ).charpoly.map (Int.castRingHom ℝ)).eval x = 0 → |x| ≤ 2) :
    G.adjSpectralRadius ≤ 2 := by
  have hpos : 0 < Fintype.card W := Fintype.card_pos
  have htop := SimpleGraph.adjSpectralRadius_eq_adjEigenvalues_zero G
  rw [htop]
  have hroot : (G.adjMatrix ℝ).charpoly.eval (G.adjEigenvalues ⟨0, hpos⟩) = 0 := by
    rw [SimpleGraph.charpoly_adjMatrix_real_eq_prod, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ ⟨0, hpos⟩) (by simp)
  have hmap : (G.adjMatrix ℤ).charpoly.map (Int.castRingHom ℝ) = (G.adjMatrix ℝ).charpoly := by
    rw [← Matrix.charpoly_map]; congr 1; ext a b; simp [SimpleGraph.adjMatrix_apply]
  rw [← hmap] at hroot
  exact (le_abs_self _).trans (hroots _ hroot)

/-- Exact `P_{1, 0}`, `Qdel_1`, `P_{1, 1}`, and `ρ(Γ_1 \ {0}) ≤ 2`. -/
private lemma gamma1_charpoly_0 :
    extendCharpoly gamma1 0 0 =
      Polynomial.X ^ 7 - 6 * Polynomial.X ^ 5 + 10 * Polynomial.X ^ 3 - 4 * Polynomial.X := by
  rw [extendCharpoly_zero_eq]
  -- `gamma1 ≃g pathGraph 7` via `![3, 4, 5, 6, 2, 1, 0]` (`3-2-1-0-4-5-6` → `0-1-2-3-4-5-6`).
  let f : Fin 7 → Fin 7 := ![3, 4, 5, 6, 2, 1, 0]
  let g : Fin 7 → Fin 7 := ![6, 5, 4, 0, 1, 2, 3]
  let e : gamma1 ≃g pathGraph 7 :=
    { toFun := f, invFun := g
      left_inv := fun u => by fin_cases u <;> decide
      right_inv := fun u => by fin_cases u <;> decide
      map_rel_iff' := fun {u v} => by fin_cases u <;> fin_cases v <;> decide }
  rw [e.charpoly_adjMatrix_eq ℤ, pathGraph_charpoly_7]

private lemma gamma1_deletedCharpoly :
    deletedCharpoly gamma1 0 = Polynomial.X ^ 6 - 4 * Polynomial.X ^ 4 + 4 * Polynomial.X ^ 2 := by
  -- `gamma1 \ {0} ≃g pathGraph 3 ⊕g pathGraph 3`.
  let toSum : {u : Fin 7 | u ≠ 0} → Fin 3 ⊕ Fin 3 := fun u =>
    match u.val.val with
    | 1 => Sum.inl 0 | 2 => Sum.inl 1 | 3 => Sum.inl 2
    | 4 => Sum.inr 0 | 5 => Sum.inr 1 | _ => Sum.inr 2
  let fromSum : Fin 3 ⊕ Fin 3 → {u : Fin 7 | u ≠ 0}
    | .inl 0 => ⟨1, by decide⟩ | .inl 1 => ⟨2, by decide⟩ | .inl 2 => ⟨3, by decide⟩
    | .inr 0 => ⟨4, by decide⟩ | .inr 1 => ⟨5, by decide⟩ | .inr 2 => ⟨6, by decide⟩
  let e : (gamma1.induce {u : Fin 7 | u ≠ 0}) ≃g SimpleGraph.sum (pathGraph 3) (pathGraph 3) :=
    { toFun := toSum, invFun := fromSum
      left_inv := fun ⟨u, hu⟩ => by
        change u ≠ 0 at hu -- unfold set membership predicate
        fin_cases u <;> first | exact absurd rfl hu | simp [toSum, fromSum]
      right_inv := fun x => by rcases x with i | i <;> fin_cases i <;> rfl
      map_rel_iff' := fun {x y} => by
        rcases x with ⟨u, hu⟩; rcases y with ⟨v, hv⟩
        change u ≠ 0 at hu; change v ≠ 0 at hv -- unfold set membership predicates
        fin_cases u <;> fin_cases v <;>
          first | exact absurd rfl hu | exact absurd rfl hv |
            simp [toSum, SimpleGraph.sum_adj, gamma1, pathGraph_adj] }
  rw [deletedCharpoly_def, e.charpoly_adjMatrix_eq ℤ, charpoly_sum_eq_mul, pathGraph_charpoly_3]
  ring

theorem gamma1_del_spectralRadius_le_two :
    (gamma1.induce {u : Fin 7 | u ≠ 0}).adjSpectralRadius ≤ 2 := by
  have : Nonempty {u : Fin 7 | u ≠ 0} := ⟨⟨1, by decide⟩⟩
  apply adjSpectralRadius_le_two_of_charpoly_roots
  intro x hx
  have hcp : ((gamma1.induce {u : Fin 7 | u ≠ 0}).adjMatrix ℤ).charpoly =
      Polynomial.X ^ 6 - 4 * Polynomial.X ^ 4 + 4 * Polynomial.X ^ 2 := by
    rw [← deletedCharpoly_def]; exact gamma1_deletedCharpoly
  rw [hcp] at hx
  have hx' : x ^ 2 * (x ^ 2 - 2) ^ 2 = 0 := by
    have h1 : x ^ 6 - 4 * x ^ 4 + 4 * x ^ 2 = 0 := by simpa using hx
    linarith
  have hsq : x ^ 2 ≤ 4 := by
    rcases mul_eq_zero.mp hx' with h0 | h2
    · rw [h0]; norm_num
    · have : x ^ 2 - 2 = 0 := sq_eq_zero_iff.mp h2
      linarith
  nlinarith [sq_abs x, abs_nonneg x]

/-- Exact `P_{2, 0}`, `Qdel_2`, `P_{2, 1}`, and `ρ(Γ_2 \ {0}) ≤ 2`. -/
private lemma gamma2_charpoly_0 :
    extendCharpoly gamma2 0 0 =
      Polynomial.X ^ 6 - 6 * Polynomial.X ^ 4 + 9 * Polynomial.X ^ 2 - 4 := by
  rw [extendCharpoly_zero_eq]
  apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
  have hAmap : (gamma2.adjMatrix ℤ).charpoly.map (Int.castRingHom ℚ) =
      (gamma2.adjMatrix ℚ).charpoly := by
    rw [← Matrix.charpoly_map]; congr 1; ext a b; simp [SimpleGraph.adjMatrix_apply]
  rw [hAmap]
  -- Explicit integer diagonalization `A * U = U * D` and `U * V6 = V6 * U = 6 • I`.
  let Uℤ : Matrix (Fin 6) (Fin 6) ℤ := Matrix.of
    ![![1, 1, 1, 0, 1, 0],
      ![1, -1, 1, 1, -1, 1],
      ![1, 1, 0, 1, 0, -1],
      ![1, -1, -1, 0, 1, 0],
      ![1, -1, 0, -1, 0, -1],
      ![1, 1, -1, -1, -1, 1]]
  let Vℤ : Matrix (Fin 6) (Fin 6) ℤ := Matrix.of
    ![![1, 1, 1, 1, 1, 1],
      ![1, -1, 1, -1, -1, 1],
      ![2, 1, -1, -2, 1, -1],
      ![-1, 1, 2, 1, -2, -1],
      ![2, -1, -1, 2, -1, -1],
      ![1, 1, -2, 1, -2, 1]]
  let Dℤ : Matrix (Fin 6) (Fin 6) ℤ := Matrix.diagonal ![2, -2, 1, 1, -1, -1]
  have hUVℤ : Uℤ * Vℤ = (6 : ℤ) • (1 : Matrix (Fin 6) (Fin 6) ℤ) := by decide +kernel
  have hVUℤ : Vℤ * Uℤ = (6 : ℤ) • (1 : Matrix (Fin 6) (Fin 6) ℤ) := by decide +kernel
  have hAUℤ : gamma2.adjMatrix ℤ * Uℤ = Uℤ * Dℤ := by decide +kernel
  let f : ℤ →+* ℚ := Int.castRingHom ℚ
  let U : Matrix (Fin 6) (Fin 6) ℚ := Uℤ.map f
  let V : Matrix (Fin 6) (Fin 6) ℚ := (1 / 6 : ℚ) • (Vℤ.map f)
  let D : Matrix (Fin 6) (Fin 6) ℚ := Matrix.diagonal ![2, -2, 1, 1, -1, -1]
  have hAeq : (gamma2.adjMatrix ℤ).map f = gamma2.adjMatrix ℚ := by
    ext a b; simp [f, SimpleGraph.adjMatrix_apply]
  have hDeq : Dℤ.map f = D := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [Dℤ, D, f]
  have hsm : ((6 : ℤ) • (1 : Matrix (Fin 6) (Fin 6) ℤ)).map f = (6 : ℚ) • 1 := by
    ext a b
    rw [Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp [f]
  have hUV : U * V = 1 := by
    have h := congrArg (fun M => M.map f) hUVℤ
    rw [Matrix.map_mul, hsm] at h
    calc
      U * V = (1 / 6 : ℚ) • (Uℤ.map f * Vℤ.map f) := by simp [U, V]
      _ = (1 / 6 : ℚ) • ((6 : ℚ) • (1 : Matrix (Fin 6) (Fin 6) ℚ)) := by rw [h]
      _ = 1 := by rw [smul_smul]; norm_num
  have hVU : V * U = 1 := by
    have h := congrArg (fun M => M.map f) hVUℤ
    rw [Matrix.map_mul, hsm] at h
    calc
      V * U = (1 / 6 : ℚ) • (Vℤ.map f * Uℤ.map f) := by simp [U, V]
      _ = (1 / 6 : ℚ) • ((6 : ℚ) • (1 : Matrix (Fin 6) (Fin 6) ℚ)) := by rw [h]
      _ = 1 := by rw [smul_smul]; norm_num
  have hAU : gamma2.adjMatrix ℚ * U = U * D := by
    have h := congrArg (fun M => M.map f) hAUℤ
    rw [Matrix.map_mul, Matrix.map_mul, hAeq, hDeq] at h
    exact h
  have hsim : gamma2.adjMatrix ℚ = U * D * V := by
    calc
      gamma2.adjMatrix ℚ = gamma2.adjMatrix ℚ * (U * V) := by rw [hUV, Matrix.mul_one]
      _ = (gamma2.adjMatrix ℚ * U) * V := by rw [Matrix.mul_assoc]
      _ = U * D * V := by rw [hAU]
  have hchar : (gamma2.adjMatrix ℚ).charpoly = D.charpoly := by
    rw [hsim, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hVU, Matrix.one_mul]
  rw [hchar, Matrix.charpoly_diagonal]
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one, Matrix.cons_val_zero,
    Matrix.cons_val_succ, map_neg, map_one, map_ofNat, Polynomial.map_sub, Polynomial.map_add,
    Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_ofNat]
  ring

private lemma gamma2_deletedCharpoly :
    deletedCharpoly gamma2 0 = Polynomial.X ^ 5 - 4 * Polynomial.X ^ 3 + 3 * Polynomial.X := by
  let toP : {u : Fin 6 | u ≠ 0} → Fin 5 := fun u =>
    match u.val.val with | 1 => 0 | 2 => 1 | 3 => 2 | 5 => 3 | _ => 4
  let fromP : Fin 5 → {u : Fin 6 | u ≠ 0}
    | 0 => ⟨1, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨3, by decide⟩
    | 3 => ⟨5, by decide⟩ | 4 => ⟨4, by decide⟩
  let e : (gamma2.induce {u : Fin 6 | u ≠ 0}) ≃g pathGraph 5 :=
    { toFun := toP, invFun := fromP
      left_inv := fun ⟨u, hu⟩ => by
        change u ≠ 0 at hu -- unfold set membership predicate
        fin_cases u <;> first | exact absurd rfl hu | simp [toP, fromP]
      right_inv := fun i => by fin_cases i <;> rfl
      map_rel_iff' := fun {x y} => by
        rcases x with ⟨u, hu⟩; rcases y with ⟨v, hv⟩
        change u ≠ 0 at hu; change v ≠ 0 at hv -- unfold set membership predicates
        fin_cases u <;> fin_cases v <;>
          first | exact absurd rfl hu | exact absurd rfl hv |
            simp [toP, gamma2, pathGraph_adj] }
  rw [deletedCharpoly_def, e.charpoly_adjMatrix_eq ℤ, pathGraph_charpoly_5]

theorem gamma2_del_spectralRadius_le_two :
    (gamma2.induce {u : Fin 6 | u ≠ 0}).adjSpectralRadius ≤ 2 := by
  have : Nonempty {u : Fin 6 | u ≠ 0} := ⟨⟨1, by decide⟩⟩
  apply adjSpectralRadius_le_two_of_charpoly_roots
  intro x hx
  have hcp : ((gamma2.induce {u : Fin 6 | u ≠ 0}).adjMatrix ℤ).charpoly =
      Polynomial.X ^ 5 - 4 * Polynomial.X ^ 3 + 3 * Polynomial.X := by
    rw [← deletedCharpoly_def]; exact gamma2_deletedCharpoly
  rw [hcp] at hx
  have hx' : x * (x ^ 2 - 1) * (x ^ 2 - 3) = 0 := by
    have h1 : x ^ 5 - 4 * x ^ 3 + 3 * x = 0 := by simpa using hx
    linarith
  have hsq : x ^ 2 ≤ 4 := by
    rcases mul_eq_zero.mp hx' with h01 | h3
    · rcases mul_eq_zero.mp h01 with h0 | h1
      · rw [h0]; norm_num
      · linarith
    · linarith
  nlinarith [sq_abs x, abs_nonneg x]

private lemma gamma2_charpoly_1 :
    extendCharpoly gamma2 0 1 =
      Polynomial.X ^ 7 - 7 * Polynomial.X ^ 5 + 13 * Polynomial.X ^ 3 - 7 * Polynomial.X := by
  rw [extendCharpoly_one, gamma2_charpoly_0, gamma2_deletedCharpoly]
  ring

private lemma gamma2_charpoly_2 :
    extendCharpoly gamma2 0 2 =
      Polynomial.X ^ 8 - 8 * Polynomial.X ^ 6 + 19 * Polynomial.X ^ 4 -
        16 * Polynomial.X ^ 2 + 4 := by
  rw [extendCharpoly_recurrence, gamma2_charpoly_1, gamma2_charpoly_0]
  ring

/-- Exact `P_{3, 0}`, `Qdel_3`, `P_{3, 1}`, and `ρ(Γ_3 \ {0}) ≤ 2`. -/
private lemma gamma3_charpoly_0 :
    extendCharpoly gamma3 0 0 =
      Polynomial.X ^ 8 - 8 * Polynomial.X ^ 6 + 19 * Polynomial.X ^ 4 -
        16 * Polynomial.X ^ 2 + 4 := by
  rw [extendCharpoly_zero_eq]
  -- `gamma3 ≃g extendGraph gamma2 0 2` (flipping `0 ↔ 3`, `1 ↔ 2`, `4 ↔ 5` on `C_6`).
  let toExt : Fin 8 → Fin 6 ⊕ Fin 2
    | 0 => Sum.inl 3 | 1 => Sum.inl 2 | 2 => Sum.inl 1 | 3 => Sum.inl 0
    | 4 => Sum.inl 5 | 5 => Sum.inl 4 | 6 => Sum.inr 0 | 7 => Sum.inr 1
  let fromExt : Fin 6 ⊕ Fin 2 → Fin 8
    | .inl 0 => 3 | .inl 1 => 2 | .inl 2 => 1 | .inl 3 => 0
    | .inl 4 => 5 | .inl 5 => 4 | .inr 0 => 6 | .inr 1 => 7
  let e : gamma3 ≃g extendGraph gamma2 0 2 :=
    { toFun := toExt, invFun := fromExt
      left_inv := fun u => by fin_cases u <;> rfl
      right_inv := fun x => by rcases x with u | u <;> fin_cases u <;> rfl
      map_rel_iff' := fun {u v} => by
        fin_cases u <;> fin_cases v <;>
          simp [toExt, gamma3, gamma2, extendGraph_adj] }
  rw [e.charpoly_adjMatrix_eq ℤ, ← extendCharpoly_eq_adjMatrix_charpoly, gamma2_charpoly_2]

private lemma gamma3_deletedCharpoly :
    deletedCharpoly gamma3 0 =
      Polynomial.X ^ 7 - 6 * Polynomial.X ^ 5 + 9 * Polynomial.X ^ 3 - 4 * Polynomial.X := by
  -- `gamma3 \ {0} ≃g extendGraph (pathGraph 5) ⟨2, _⟩ 2`!
  let toExt : {u : Fin 8 | u ≠ 0} → Fin 5 ⊕ Fin 2 := fun u =>
    match u.val.val with
    | 1 => Sum.inl 0 | 2 => Sum.inl 1 | 3 => Sum.inl 2
    | 5 => Sum.inl 3 | 4 => Sum.inl 4 | 6 => Sum.inr 0 | _ => Sum.inr 1
  let fromExt : Fin 5 ⊕ Fin 2 → {u : Fin 8 | u ≠ 0}
    | .inl 0 => ⟨1, by decide⟩ | .inl 1 => ⟨2, by decide⟩ | .inl 2 => ⟨3, by decide⟩
    | .inl 3 => ⟨5, by decide⟩ | .inl 4 => ⟨4, by decide⟩
    | .inr 0 => ⟨6, by decide⟩ | .inr 1 => ⟨7, by decide⟩
  let e : (gamma3.induce {u : Fin 8 | u ≠ 0}) ≃g extendGraph (pathGraph 5) 2 2 :=
    { toFun := toExt, invFun := fromExt
      left_inv := fun ⟨u, hu⟩ => by
        change u ≠ 0 at hu -- unfold set membership predicate
        fin_cases u <;> first | exact absurd rfl hu | simp [toExt, fromExt]
      right_inv := fun x => by rcases x with u | u <;> fin_cases u <;> rfl
      map_rel_iff' := fun {x y} => by
        rcases x with ⟨u, hu⟩; rcases y with ⟨v, hv⟩
        change u ≠ 0 at hu; change v ≠ 0 at hv -- unfold set membership predicates
        fin_cases u <;> fin_cases v <;>
          first | exact absurd rfl hu | exact absurd rfl hv |
            simp [toExt, gamma3, pathGraph_adj, extendGraph_adj] }
  have hp5_del : deletedCharpoly (pathGraph 5) 2 =
      Polynomial.X ^ 4 - 2 * Polynomial.X ^ 2 + 1 := by
    let toS : {u : Fin 5 | u ≠ 2} → Fin 2 ⊕ Fin 2 := fun u =>
      match u.val.val with | 0 => Sum.inl 0 | 1 => Sum.inl 1 | 3 => Sum.inr 0 | _ => Sum.inr 1
    let fromS : Fin 2 ⊕ Fin 2 → {u : Fin 5 | u ≠ 2}
      | .inl 0 => ⟨0, by decide⟩ | .inl 1 => ⟨1, by decide⟩
      | .inr 0 => ⟨3, by decide⟩ | .inr 1 => ⟨4, by decide⟩
    let e2 : ((pathGraph 5).induce {u : Fin 5 | u ≠ 2}) ≃g
        SimpleGraph.sum (pathGraph 2) (pathGraph 2) :=
      { toFun := toS, invFun := fromS
        left_inv := fun ⟨u, hu⟩ => by
          change u ≠ 2 at hu -- unfold set membership predicate
          fin_cases u <;> first | exact absurd rfl hu | simp [toS, fromS]
        right_inv := fun x => by rcases x with i | i <;> fin_cases i <;> rfl
        map_rel_iff' := fun {x y} => by
          rcases x with ⟨u, hu⟩; rcases y with ⟨v, hv⟩
          change u ≠ 2 at hu; change v ≠ 2 at hv -- unfold set membership predicates
          fin_cases u <;> fin_cases v <;>
            first | exact absurd rfl hu | exact absurd rfl hv |
              simp [toS, pathGraph_adj, SimpleGraph.sum_adj] }
    rw [deletedCharpoly_def, e2.charpoly_adjMatrix_eq ℤ, charpoly_sum_eq_mul, pathGraph_charpoly_2]
    ring
  have hp5_0 : extendCharpoly (pathGraph 5) 2 0 =
      Polynomial.X ^ 5 - 4 * Polynomial.X ^ 3 + 3 * Polynomial.X := by
    rw [extendCharpoly_zero_eq, pathGraph_charpoly_5]
  have hp5_1 : extendCharpoly (pathGraph 5) 2 1 =
      Polynomial.X ^ 6 - 5 * Polynomial.X ^ 4 + 5 * Polynomial.X ^ 2 - 1 := by
    rw [extendCharpoly_one, hp5_0, hp5_del]; ring
  have hp5_2 : extendCharpoly (pathGraph 5) 2 2 =
      Polynomial.X ^ 7 - 6 * Polynomial.X ^ 5 + 9 * Polynomial.X ^ 3 - 4 * Polynomial.X := by
    rw [extendCharpoly_recurrence, hp5_1, hp5_0]; ring
  rw [deletedCharpoly_def, e.charpoly_adjMatrix_eq ℤ, ← extendCharpoly_eq_adjMatrix_charpoly, hp5_2]

theorem gamma3_del_spectralRadius_le_two :
    (gamma3.induce {u : Fin 8 | u ≠ 0}).adjSpectralRadius ≤ 2 := by
  have : Nonempty {u : Fin 8 | u ≠ 0} := ⟨⟨1, by decide⟩⟩
  apply adjSpectralRadius_le_two_of_charpoly_roots
  intro x hx
  have hcp : ((gamma3.induce {u : Fin 8 | u ≠ 0}).adjMatrix ℤ).charpoly =
      Polynomial.X ^ 7 - 6 * Polynomial.X ^ 5 + 9 * Polynomial.X ^ 3 - 4 * Polynomial.X := by
    rw [← deletedCharpoly_def]; exact gamma3_deletedCharpoly
  rw [hcp] at hx
  have hx' : x * (x ^ 2 - 1) ^ 2 * (x ^ 2 - 4) = 0 := by
    have h1 : x ^ 7 - 6 * x ^ 5 + 9 * x ^ 3 - 4 * x = 0 := by simpa using hx
    linarith
  have hsq : x ^ 2 ≤ 4 := by
    rcases mul_eq_zero.mp hx' with h01 | h4
    · rcases mul_eq_zero.mp h01 with h0 | h1
      · rw [h0]; norm_num
      · have : x ^ 2 - 1 = 0 := sq_eq_zero_iff.mp h1
        linarith
    · linarith
  nlinarith [sq_abs x, abs_nonneg x]

/-- Unfolding equations for `listToPoly` (derived without exposing `listToPoly`). -/
theorem listToPoly_nil : listToPoly [] = 0 := by
  have h := listToPoly_polyAddList [] []
  -- Unfold `polyAddList [] [] = []`.
  change listToPoly [] = listToPoly [] + listToPoly [] at h
  have hsub := congrArg (fun p => p - listToPoly []) h
  simpa using hsub.symm

theorem listToPoly_cons (a : ℤ) (as : List ℤ) :
    listToPoly (a :: as) = Polynomial.C a + Polynomial.X * listToPoly as := by
  apply Polynomial.funext
  intro x
  rw [eval_listToPoly_cons]
  simp

private lemma graphExBase_listToPoly_comp_nil (p : ℤ[X]) :
    (listToPoly []).comp p = 0 := by
  rw [listToPoly_nil, Polynomial.zero_comp]

private lemma graphExBase_listToPoly_comp_cons (a : ℤ) (as : List ℤ) (p : ℤ[X]) :
    (listToPoly (a :: as)).comp p = Polynomial.C a + p * (listToPoly as).comp p := by
  rw [listToPoly_cons, Polynomial.add_comp, Polynomial.C_comp, Polynomial.mul_comp,
    Polynomial.X_comp]

/-- Exact $Q_{i, 0..3}$ polynomial identifications for `checkHenselQBatch_sound`. -/
theorem gamma1_Q_inits :
    (extendCharpoly gamma1 0 0 =
      Polynomial.X ^ ((Fintype.card (Fin 7) + 0) % 2) *
        (listToPoly q10Coeffs).comp (Polynomial.X ^ 2)) ∧
    (extendCharpoly gamma1 0 1 =
      Polynomial.X ^ ((Fintype.card (Fin 7) + 1) % 2) *
        (listToPoly q11Coeffs).comp (Polynomial.X ^ 2)) ∧
    (extendCharpoly gamma1 0 2 =
      Polynomial.X ^ ((Fintype.card (Fin 7) + 2) % 2) *
        (listToPoly q12Coeffs).comp (Polynomial.X ^ 2)) ∧
    (extendCharpoly gamma1 0 3 =
      Polynomial.X ^ ((Fintype.card (Fin 7) + 3) % 2) *
        (listToPoly q13Coeffs).comp (Polynomial.X ^ 2)) := by
  have h1 : extendCharpoly gamma1 0 1 =
      Polynomial.X ^ 8 - 7 * Polynomial.X ^ 6 + 14 * Polynomial.X ^ 4 - 8 * Polynomial.X ^ 2 := by
    rw [extendCharpoly_one, gamma1_charpoly_0, gamma1_deletedCharpoly]; ring
  have h2 : extendCharpoly gamma1 0 2 =
      Polynomial.X ^ 9 - 8 * Polynomial.X ^ 7 + 20 * Polynomial.X ^ 5 -
        18 * Polynomial.X ^ 3 + 4 * Polynomial.X := by
    rw [extendCharpoly_recurrence, h1, gamma1_charpoly_0]; ring
  have h3 : extendCharpoly gamma1 0 3 =
      Polynomial.X ^ 10 - 9 * Polynomial.X ^ 8 + 27 * Polynomial.X ^ 6 -
        32 * Polynomial.X ^ 4 + 12 * Polynomial.X ^ 2 := by
    rw [extendCharpoly_recurrence, h2, h1]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [gamma1_charpoly_0]
    simp only [q10Coeffs, Fintype.card_fin, graphExBase_listToPoly_comp_cons,
      graphExBase_listToPoly_comp_nil, map_one, map_neg, map_ofNat]
    ring
  · rw [h1]
    simp only [q11Coeffs, Fintype.card_fin, graphExBase_listToPoly_comp_cons,
      graphExBase_listToPoly_comp_nil, map_zero, map_one, map_neg, map_ofNat]
    ring
  · rw [h2]
    simp only [q12Coeffs, Fintype.card_fin, graphExBase_listToPoly_comp_cons,
      graphExBase_listToPoly_comp_nil, map_one, map_neg, map_ofNat]
    ring
  · rw [h3]
    simp only [q13Coeffs, Fintype.card_fin, graphExBase_listToPoly_comp_cons,
      graphExBase_listToPoly_comp_nil, map_zero, map_one, map_neg, map_ofNat]
    ring

theorem gamma2_Q_inits :
    (extendCharpoly gamma2 0 0 =
      Polynomial.X ^ ((Fintype.card (Fin 6) + 0) % 2) *
        (listToPoly q20Coeffs).comp (Polynomial.X ^ 2)) ∧
    (extendCharpoly gamma2 0 1 =
      Polynomial.X ^ ((Fintype.card (Fin 6) + 1) % 2) *
        (listToPoly q21Coeffs).comp (Polynomial.X ^ 2)) ∧
    (extendCharpoly gamma2 0 2 =
      Polynomial.X ^ ((Fintype.card (Fin 6) + 2) % 2) *
        (listToPoly q22Coeffs).comp (Polynomial.X ^ 2)) ∧
    (extendCharpoly gamma2 0 3 =
      Polynomial.X ^ ((Fintype.card (Fin 6) + 3) % 2) *
        (listToPoly q23Coeffs).comp (Polynomial.X ^ 2)) := by
  have h3 : extendCharpoly gamma2 0 3 =
      Polynomial.X ^ 9 - 9 * Polynomial.X ^ 7 + 26 * Polynomial.X ^ 5 -
        29 * Polynomial.X ^ 3 + 11 * Polynomial.X := by
    rw [extendCharpoly_recurrence, gamma2_charpoly_2, gamma2_charpoly_1]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [gamma2_charpoly_0]
    simp only [q20Coeffs, Fintype.card_fin, graphExBase_listToPoly_comp_cons,
      graphExBase_listToPoly_comp_nil, map_one, map_neg, map_ofNat]
    ring
  · rw [gamma2_charpoly_1]
    simp only [q21Coeffs, Fintype.card_fin, graphExBase_listToPoly_comp_cons,
      graphExBase_listToPoly_comp_nil, map_one, map_neg, map_ofNat]
    ring
  · rw [gamma2_charpoly_2]
    simp only [q22Coeffs, Fintype.card_fin, graphExBase_listToPoly_comp_cons,
      graphExBase_listToPoly_comp_nil, map_one, map_neg, map_ofNat]
    ring
  · rw [h3]
    simp only [q23Coeffs, Fintype.card_fin, graphExBase_listToPoly_comp_cons,
      graphExBase_listToPoly_comp_nil, map_one, map_neg, map_ofNat]
    ring

theorem gamma3_Q_inits :
    (extendCharpoly gamma3 0 0 =
      Polynomial.X ^ ((Fintype.card (Fin 8) + 0) % 2) *
        (listToPoly q30Coeffs).comp (Polynomial.X ^ 2)) ∧
    (extendCharpoly gamma3 0 1 =
      Polynomial.X ^ ((Fintype.card (Fin 8) + 1) % 2) *
        (listToPoly q31Coeffs).comp (Polynomial.X ^ 2)) ∧
    (extendCharpoly gamma3 0 2 =
      Polynomial.X ^ ((Fintype.card (Fin 8) + 2) % 2) *
        (listToPoly q32Coeffs).comp (Polynomial.X ^ 2)) ∧
    (extendCharpoly gamma3 0 3 =
      Polynomial.X ^ ((Fintype.card (Fin 8) + 3) % 2) *
        (listToPoly q33Coeffs).comp (Polynomial.X ^ 2)) := by
  have h1 : extendCharpoly gamma3 0 1 =
      Polynomial.X ^ 9 - 9 * Polynomial.X ^ 7 + 25 * Polynomial.X ^ 5 -
        25 * Polynomial.X ^ 3 + 8 * Polynomial.X := by
    rw [extendCharpoly_one, gamma3_charpoly_0, gamma3_deletedCharpoly]; ring
  have h2 : extendCharpoly gamma3 0 2 =
      Polynomial.X ^ 10 - 10 * Polynomial.X ^ 8 + 33 * Polynomial.X ^ 6 -
        44 * Polynomial.X ^ 4 + 24 * Polynomial.X ^ 2 - 4 := by
    rw [extendCharpoly_recurrence, h1, gamma3_charpoly_0]; ring
  have h3 : extendCharpoly gamma3 0 3 =
      Polynomial.X ^ 11 - 11 * Polynomial.X ^ 9 + 42 * Polynomial.X ^ 7 -
        69 * Polynomial.X ^ 5 + 49 * Polynomial.X ^ 3 - 12 * Polynomial.X := by
    rw [extendCharpoly_recurrence, h2, h1]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [gamma3_charpoly_0]
    simp only [q30Coeffs, Fintype.card_fin, graphExBase_listToPoly_comp_cons,
      graphExBase_listToPoly_comp_nil, map_one, map_neg, map_ofNat]
    ring
  · rw [h1]
    simp only [q31Coeffs, Fintype.card_fin, graphExBase_listToPoly_comp_cons,
      graphExBase_listToPoly_comp_nil, map_one, map_neg, map_ofNat]
    ring
  · rw [h2]
    simp only [q32Coeffs, Fintype.card_fin, graphExBase_listToPoly_comp_cons,
      graphExBase_listToPoly_comp_nil, map_one, map_neg, map_ofNat]
    ring
  · rw [h3]
    simp only [q33Coeffs, Fintype.card_fin, graphExBase_listToPoly_comp_cons,
      graphExBase_listToPoly_comp_nil, map_one, map_neg, map_ofNat]
    ring

/-- Exact polynomials $A_1(t)$, $A_2(t)$, $A_3(t)$ from Example 10.1.9. -/
theorem graphPolyA_gamma1 :
    graphPolyA gamma1 0 =
      Polynomial.X ^ 2 * (Polynomial.X ^ 2 + 1) * (Polynomial.X ^ 4 + 1) *
        (Polynomial.X ^ 6 - Polynomial.X ^ 4 - Polynomial.X ^ 2 - 1) := by
  apply intPoly_eq_of_aeval_rat_eq
  intro t ht
  have hdef : graphPolyA gamma1 0 =
      recipLift 7 (extendCharpoly gamma1 0 0) - recipLift 6 (deletedCharpoly gamma1 0) := by
    rw [graphPolyA_def, extendRecipPoly_def]; rfl
  rw [hdef, map_sub, aeval_recipLift (by rw [gamma1_charpoly_0]; compute_degree!) ht,
    aeval_recipLift (by rw [gamma1_deletedCharpoly]; compute_degree!) ht,
    gamma1_charpoly_0, gamma1_deletedCharpoly]
  simp only [map_sub, map_add, map_mul, map_pow, Polynomial.aeval_X, map_ofNat, map_one]
  field_simp [ht]
  ring

theorem graphPolyA_gamma2 :
    graphPolyA gamma2 0 =
      Polynomial.X ^ 2 * (Polynomial.X ^ 2 - Polynomial.X + 1) *
        (Polynomial.X ^ 2 + Polynomial.X + 1) *
        (Polynomial.X ^ 6 - 2 * Polynomial.X ^ 4 - 1) := by
  apply intPoly_eq_of_aeval_rat_eq
  intro t ht
  have hdef : graphPolyA gamma2 0 =
      recipLift 6 (extendCharpoly gamma2 0 0) - recipLift 5 (deletedCharpoly gamma2 0) := by
    rw [graphPolyA_def, extendRecipPoly_def]; rfl
  rw [hdef, map_sub, aeval_recipLift (by rw [gamma2_charpoly_0]; compute_degree!) ht,
    aeval_recipLift (by rw [gamma2_deletedCharpoly]; compute_degree!) ht,
    gamma2_charpoly_0, gamma2_deletedCharpoly]
  simp only [map_sub, map_add, map_mul, map_pow, Polynomial.aeval_X, map_ofNat, map_one]
  field_simp [ht]
  ring

theorem graphPolyA_gamma3 :
    graphPolyA gamma3 0 =
      Polynomial.X ^ 2 * (Polynomial.X ^ 2 - Polynomial.X + 1) *
        (Polynomial.X ^ 2 + Polynomial.X + 1) *
        (Polynomial.X ^ 10 - 2 * Polynomial.X ^ 8 - Polynomial.X ^ 6 - Polynomial.X ^ 4 - 1) := by
  apply intPoly_eq_of_aeval_rat_eq
  intro t ht
  have hdef : graphPolyA gamma3 0 =
      recipLift 8 (extendCharpoly gamma3 0 0) - recipLift 7 (deletedCharpoly gamma3 0) := by
    rw [graphPolyA_def, extendRecipPoly_def]; rfl
  rw [hdef, map_sub, aeval_recipLift (by rw [gamma3_charpoly_0]; compute_degree!) ht,
    aeval_recipLift (by rw [gamma3_deletedCharpoly]; compute_degree!) ht,
    gamma3_charpoly_0, gamma3_deletedCharpoly]
  simp only [map_sub, map_add, map_mul, map_pow, Polynomial.aeval_X, map_ofNat, map_one]
  field_simp [ht]
  ring

/-! ### 3. Factored Reciprocal Formulas, Allowed Orders, and Cyclotomic Multiplicity Bounds -/

theorem extendRecipPoly_formula_gamma1 (m : ℕ) :
    (Polynomial.X ^ 2 - 1) * extendRecipPoly gamma1 0 m =
      ((Polynomial.X + 1) * (Polynomial.X ^ 2 + 1) *
        (Polynomial.X ^ (m + 2) * listToPoly c1Coeffs -
          listToPoly c1RevCoeffs)).comp (Polynomial.X ^ 2) := by
  rw [extendRecipPoly_formula]
  apply intPoly_eq_of_aeval_rat_eq
  intro t ht
  have hdeg : (graphPolyA gamma1 0).natDegree ≤ 2 * Fintype.card (Fin 7) :=
    natDegree_graphPolyA_le gamma1 0
  rw [map_sub, map_mul, map_pow, aeval_polyRev hdeg ht, graphPolyA_gamma1, Polynomial.aeval_comp]
  simp only [c1Coeffs, c1RevCoeffs, listToPoly_nil, listToPoly_cons, map_sub, map_add, map_mul,
    map_pow, map_neg, Polynomial.aeval_X, map_one, map_zero, Fintype.card_fin]
  field_simp [ht]
  ring

theorem extendRecipPoly_formula_gamma2 (m : ℕ) :
    (Polynomial.X ^ 2 - 1) * extendRecipPoly gamma2 0 m =
      ((Polynomial.X ^ 2 + Polynomial.X + 1) *
        (Polynomial.X ^ (m + 2) * listToPoly c2Coeffs -
          listToPoly c2RevCoeffs)).comp (Polynomial.X ^ 2) := by
  rw [extendRecipPoly_formula]
  apply intPoly_eq_of_aeval_rat_eq
  intro t ht
  have hdeg : (graphPolyA gamma2 0).natDegree ≤ 2 * Fintype.card (Fin 6) :=
    natDegree_graphPolyA_le gamma2 0
  rw [map_sub, map_mul, map_pow, aeval_polyRev hdeg ht, graphPolyA_gamma2, Polynomial.aeval_comp]
  simp only [c2Coeffs, c2RevCoeffs, listToPoly_nil, listToPoly_cons, map_sub, map_add, map_mul,
    map_pow, map_neg, Polynomial.aeval_X, map_one, map_zero, map_ofNat, Fintype.card_fin]
  field_simp [ht]
  ring

theorem extendRecipPoly_formula_gamma3 (m : ℕ) :
    (Polynomial.X ^ 2 - 1) * extendRecipPoly gamma3 0 m =
      ((Polynomial.X ^ 2 + Polynomial.X + 1) *
        (Polynomial.X ^ (m + 2) * listToPoly c3Coeffs -
          listToPoly c3RevCoeffs)).comp (Polynomial.X ^ 2) := by
  rw [extendRecipPoly_formula]
  apply intPoly_eq_of_aeval_rat_eq
  intro t ht
  have hdeg : (graphPolyA gamma3 0).natDegree ≤ 2 * Fintype.card (Fin 8) :=
    natDegree_graphPolyA_le gamma3 0
  rw [map_sub, map_mul, map_pow, aeval_polyRev hdeg ht, graphPolyA_gamma3, Polynomial.aeval_comp]
  simp only [c3Coeffs, c3RevCoeffs, listToPoly_nil, listToPoly_cons, map_sub, map_add, map_mul,
    map_pow, map_neg, Polynomial.aeval_X, map_one, map_zero, map_ofNat, Fintype.card_fin]
  field_simp [ht]
  ring

/-- Helper: if `N ∣ d * M` where every prime factor of `M` and `d` is `≤ 13`, then every prime
factor of `N` lies in `[2, 3, 5, 7, 11, 13]`. -/
private lemma prime_factors_in_13_of_dvd {N M : ℕ} (hNM : N ∣ M)
    (hM : ∀ q : ℕ, q.Prime → q ∣ M → q ∈ ([2, 3, 5, 7, 11, 13] : List ℕ)) :
    ∀ q : ℕ, q.Prime → q ∣ N → q ∈ ([2, 3, 5, 7, 11, 13] : List ℕ) :=
  fun q hq hqN => hM q hq (dvd_trans hqN hNM)

private lemma prime_le_13_mem {q : ℕ} (hq : q.Prime) (hle : q ≤ 13) :
    q ∈ ([2, 3, 5, 7, 11, 13] : List ℕ) := by
  interval_cases q <;> first | decide | exact absurd hq (by decide)

/-- Helper: `primorial 8 = 210` and `primorial 12 = 2310`. -/
private lemma primorial_8_eq : primorial 8 = 210 := by
  unfold primorial
  decide

private lemma primorial_12_eq : primorial 12 = 2310 := by
  unfold primorial
  decide

/-- Helper: for any `N ∣ d * 210` (`1 ≤ d ≤ 3`), `N` can be written as `d1 * d2` with
`d1 ∈ divs210` and `d2 ∈ [1, 2, 3]`. -/
private lemma dvd_mul_210_decomp {N d : ℕ} (hd1 : 1 ≤ d) (hd3 : d ≤ 3) (hpos : 0 < N)
    (hdvd : N ∣ d * 210) :
    ∃ d1 ∈ divs210, ∃ d2 ∈ ([1, 2, 3] : List ℕ), N = d1 * d2 := by
  set g := Nat.gcd N 210
  have hg_dvd : g ∣ 210 := Nat.gcd_dvd_right N 210
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left 210 hpos
  have hg_mem : g ∈ divs210 := by
    have hle : g ≤ 210 := Nat.le_of_dvd (by omega) hg_dvd
    have : ∀ k : ℕ, k ≤ 210 → 0 < k → 210 % k = 0 → k ∈ divs210 := by decide +kernel
    exact this g hle hg_pos (Nat.mod_eq_zero_of_dvd hg_dvd)
  set d2 := N / g
  have hN_eq : N = g * d2 := (Nat.mul_div_cancel' (Nat.gcd_dvd_left N 210)).symm
  have hcop : Nat.Coprime d2 (210 / g) := by
    have := Nat.coprime_div_gcd_div_gcd hg_pos (m := N) (n := 210)
    exact this
  have hd2_dvd : d2 ∣ d := by
    have h1 : g * d2 ∣ g * (d * (210 / g)) := by
      rw [← hN_eq, ← mul_assoc, mul_comm g d, mul_assoc, Nat.mul_div_cancel' hg_dvd]
      exact hdvd
    have h2 : d2 ∣ d * (210 / g) := (mul_dvd_mul_iff_left (by omega)).mp h1
    exact hcop.dvd_of_dvd_mul_right h2
  have hd2_pos : 0 < d2 := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hN_eq; omega
  have hd2_le : d2 ≤ 3 := (Nat.le_of_dvd (by omega) hd2_dvd).trans hd3
  refine ⟨g, hg_mem, d2, ?_, hN_eq⟩
  interval_cases d2 <;> decide

private lemma dvd_mul_2310_decomp {N d : ℕ} (hd1 : 1 ≤ d) (hd5 : d ≤ 5) (hpos : 0 < N)
    (hdvd : N ∣ d * 2310) :
    ∃ d1 ∈ divs2310, ∃ d2 ∈ ([1, 2, 3, 4, 5] : List ℕ), N = d1 * d2 := by
  set g := Nat.gcd N 2310
  have hg_dvd : g ∣ 2310 := Nat.gcd_dvd_right N 2310
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left 2310 hpos
  have hg_mem : g ∈ divs2310 := by
    -- Every divisor of `2310 = 2*3*5*7*11` is a product of a subset of `{2,3,5,7,11}`.
    have hsub : ∀ a b c e f : Bool,
        ((if a then 2 else 1) * (if b then 3 else 1) * (if c then 5 else 1) *
          (if e then 7 else 1) * (if f then 11 else 1)) ∈ divs2310 := by decide
    have h2 : g % 2 = 0 ∨ g % 2 = 1 := by omega
    have hpow : ∀ q : ℕ, q.Prime → q ∣ 2310 → ¬ q ^ 2 ∣ 2310 := by
      intro q hq hd
      have hqle : q ≤ 11 := by
        by_contra hgt
        have hcop : Nat.Coprime q 2310 := by
          have : 2310 = 2 * 3 * 5 * 7 * 11 := by norm_num
          rw [this]
          refine (((hq.coprime_iff_not_dvd.mpr ?_).mul_right
            (hq.coprime_iff_not_dvd.mpr ?_)).mul_right
            (hq.coprime_iff_not_dvd.mpr ?_)).mul_right
            (hq.coprime_iff_not_dvd.mpr ?_) |>.mul_right (hq.coprime_iff_not_dvd.mpr ?_)
          all_goals intro h; have := Nat.le_of_dvd (by omega) h; omega
        exact hq.ne_one (Nat.eq_one_of_dvd_one (hcop.dvd_of_dvd_mul_left (by simpa using hd)))
      interval_cases q <;> first | decide | exact absurd hq (by decide)
    -- Simply factor out `{2, 3, 5, 7, 11}` from `g`:
    let a := decide (2 ∣ g); let b := decide (3 ∣ g); let c := decide (5 ∣ g)
    let e := decide (7 ∣ g); let f := decide (11 ∣ g)
    set prod := (if a then 2 else 1) * (if b then 3 else 1) * (if c then 5 else 1) *
      (if e then 7 else 1) * (if f then 11 else 1)
    have hEq : g = prod := by
      -- Both `g` and `prod` are positive squarefree divisors of `2310` with the same prime factors.
      apply Nat.dvd_antisymm
      · -- `g ∣ prod`: check `g / gcd g prod = 1` by prime factorization.
        by_contra hndvd
        have hgt1 : 1 < g / Nat.gcd g prod := by
          have hdvd_g := Nat.gcd_dvd_left g prod
          have hpos_q : 0 < g / Nat.gcd g prod :=
            Nat.div_pos (Nat.le_of_dvd hg_pos hdvd_g) (Nat.gcd_pos_of_pos_left prod hg_pos)
          by_contra hle
          have h1 : g / Nat.gcd g prod = 1 := by omega
          have heqg : Nat.gcd g prod = g := by
            have := Nat.mul_div_cancel' hdvd_g; rw [h1, mul_one] at this; exact this
          exact hndvd (heqg ▸ Nat.gcd_dvd_right g prod)
        obtain ⟨q, hq, hq_dvd⟩ := Nat.exists_prime_and_dvd (by omega : g / Nat.gcd g prod ≠ 1)
        have hq_dvd_g : q ∣ g := dvd_trans hq_dvd (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left g prod))
        have hq_dvd_2310 : q ∣ 2310 := dvd_trans hq_dvd_g hg_dvd
        have hq_mem : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 11 := by
          have hqle : q ≤ 11 := by
            by_contra hgt
            have : 2310 = 2 * 3 * 5 * 7 * 11 := by norm_num
            have hcop : Nat.Coprime q 2310 := by
              rw [this]
              refine (((hq.coprime_iff_not_dvd.mpr ?_).mul_right
                (hq.coprime_iff_not_dvd.mpr ?_)).mul_right
                (hq.coprime_iff_not_dvd.mpr ?_)).mul_right
                (hq.coprime_iff_not_dvd.mpr ?_) |>.mul_right (hq.coprime_iff_not_dvd.mpr ?_)
              all_goals intro h; have := Nat.le_of_dvd (by omega) h; omega
            exact hq.ne_one (Nat.eq_one_of_dvd_one
              (hcop.dvd_of_dvd_mul_left (by simpa using hq_dvd_2310)))
          interval_cases q <;> first | exact absurd hq (by decide) | simp
        have hq_dvd_prod : q ∣ prod := by
          rcases hq_mem with rfl | rfl | rfl | rfl | rfl
          · simp only [prod, a, hq_dvd_g, decide_true, ↓reduceIte]; exact dvd_mul_of_dvd_left
              (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right 2 _) _) _) _
          · simp only [prod, b, hq_dvd_g, decide_true, ↓reduceIte]; exact dvd_mul_of_dvd_left
              (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left 3 _) _) _) _
          · simp only [prod, c, hq_dvd_g, decide_true, ↓reduceIte]; exact dvd_mul_of_dvd_left
              (dvd_mul_of_dvd_left (dvd_mul_left 5 _) _) _
          · simp only [prod, e, hq_dvd_g, decide_true, ↓reduceIte]; exact dvd_mul_of_dvd_left
              (dvd_mul_left 7 _) _
          · simp only [prod, f, hq_dvd_g, decide_true, ↓reduceIte]; exact dvd_mul_left 11 _
        have hq_dvd_gcd : q ∣ Nat.gcd g prod := Nat.dvd_gcd hq_dvd_g hq_dvd_prod
        have hq2_dvd_g : q ^ 2 ∣ g := by
          rw [sq]
          have := mul_dvd_mul hq_dvd_gcd hq_dvd
          rwa [Nat.mul_div_cancel' (Nat.gcd_dvd_left g prod)] at this
        exact hpow q hq hq_dvd_2310 (dvd_trans hq2_dvd_g hg_dvd)
      · -- `prod ∣ g`: each pairwise coprime prime factor divides `g`.
        have h1 : (if a then 2 else 1) ∣ g := by by_cases h : 2 ∣ g <;> simp [a, h]
        have h2' : (if b then 3 else 1) ∣ g := by by_cases h : 3 ∣ g <;> simp [b, h]
        have h3 : (if c then 5 else 1) ∣ g := by by_cases h : 5 ∣ g <;> simp [c, h]
        have h4 : (if e then 7 else 1) ∣ g := by by_cases h : 7 ∣ g <;> simp [e, h]
        have h5 : (if f then 11 else 1) ∣ g := by by_cases h : 11 ∣ g <;> simp [f, h]
        have hcop12 : Nat.Coprime (if a then 2 else 1) (if b then 3 else 1) := by
          cases a <;> cases b <;> decide
        have h12 : (if a then 2 else 1) * (if b then 3 else 1) ∣ g :=
          hcop12.mul_dvd_of_dvd_of_dvd h1 h2'
        have hcop123 : Nat.Coprime ((if a then 2 else 1) * (if b then 3 else 1))
            (if c then 5 else 1) := by cases a <;> cases b <;> cases c <;> decide
        have h123 : (if a then 2 else 1) * (if b then 3 else 1) * (if c then 5 else 1) ∣ g :=
          hcop123.mul_dvd_of_dvd_of_dvd h12 h3
        have hcop1234 : Nat.Coprime ((if a then 2 else 1) * (if b then 3 else 1) *
            (if c then 5 else 1)) (if e then 7 else 1) := by
          cases a <;> cases b <;> cases c <;> cases e <;> decide
        have h1234 : (if a then 2 else 1) * (if b then 3 else 1) * (if c then 5 else 1) *
            (if e then 7 else 1) ∣ g := hcop1234.mul_dvd_of_dvd_of_dvd h123 h4
        have hcop12345 : Nat.Coprime ((if a then 2 else 1) * (if b then 3 else 1) *
            (if c then 5 else 1) * (if e then 7 else 1)) (if f then 11 else 1) := by
          cases a <;> cases b <;> cases c <;> cases e <;> cases f <;> decide
        exact hcop12345.mul_dvd_of_dvd_of_dvd h1234 h5
    rw [hEq]
    exact hsub a b c e f
  set d2 := N / g
  have hN_eq : N = g * d2 := (Nat.mul_div_cancel' (Nat.gcd_dvd_left N 2310)).symm
  have hcop : Nat.Coprime d2 (2310 / g) := Nat.coprime_div_gcd_div_gcd hg_pos (m := N) (n := 2310)
  have hd2_dvd : d2 ∣ d := by
    have h1 : g * d2 ∣ g * (d * (2310 / g)) := by
      rw [← hN_eq, ← mul_assoc, mul_comm g d, mul_assoc, Nat.mul_div_cancel' hg_dvd]
      exact hdvd
    exact hcop.dvd_of_dvd_mul_right ((mul_dvd_mul_iff_left (by omega)).mp h1)
  have hd2_pos : 0 < d2 := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hN_eq; omega
  have hd2_le : d2 ≤ 5 := (Nat.le_of_dvd (by omega) hd2_dvd).trans hd5
  refine ⟨g, hg_mem, d2, ?_, hN_eq⟩
  interval_cases d2 <;> decide

/-- Exact cyclotomic order classification for `C_1`, `C_2`, `C_3` via Mann's theorem +
`GraphExampleData` modular certificates! -/
theorem c1_allowed_orders {k : ℕ} {u : ℂ} (hu : IsRootOfUnity u)
    (hroot : u ^ k * Polynomial.aeval u (listToPoly c1Coeffs) =
      Polynomial.aeval u (listToPoly c1RevCoeffs)) :
    orderOf u ∈ ([1, 2, 3, 4, 8] : List ℕ) := by
  set C := listToPoly c1Coeffs
  have hC_eq : C = Polynomial.X ^ 3 - Polynomial.X ^ 2 - Polynomial.X - 1 := by
    simp only [C, c1Coeffs, listToPoly_nil, listToPoly_cons, map_neg, map_one]; ring
  have hCrev : polyRev 3 C = listToPoly c1RevCoeffs := by
    apply intPoly_eq_of_aeval_rat_eq; intro t ht
    rw [aeval_polyRev (by rw [hC_eq]; compute_degree!) ht, hC_eq]
    simp only [c1RevCoeffs, listToPoly_nil, listToPoly_cons, map_sub, map_add, map_mul, map_pow,
      map_neg, Polynomial.aeval_X, map_one, map_zero]
    field_simp [ht]; ring
  have hL1 : polyL1Norm C = 4 := by
    rw [polyL1Norm_eq_sum_range (D := 3) (by rw [hC_eq]; compute_degree!), hC_eq]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    norm_num [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]
  have hnotrec : ¬ ∃ (ε : ℤ) (r : ℕ), (ε = 1 ∨ ε = -1) ∧
      C = Polynomial.C ε * Polynomial.X ^ r * polyRev 3 C := by
    rintro ⟨ε, r, hε, heq⟩
    have h2 := congrArg (fun p : ℤ[X] => p.eval 2) heq
    have hC2 : C.eval 2 = 1 := by rw [hC_eq]; norm_num
    have hCr2 : (polyRev 3 C).eval 2 = -13 := by
      rw [hCrev]; simp [c1RevCoeffs, listToPoly_nil, listToPoly_cons]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      hC2, hCr2] at h2
    have hdvd : (13 : ℤ) ∣ 1 := ⟨-(ε * 2 ^ r), by linarith⟩
    omega
  have hord_pos : 0 < orderOf u := orderOf_pos_iff.mpr (isRootOfUnity_iff_isOfFinOrder.mp hu)
  have hprim : IsPrimitiveRoot u (orderOf u) := IsPrimitiveRoot.orderOf u
  have hmann := mann_cyclotomic_root_order_bound (D := 3) (k := k)
    (by rw [hC_eq]; compute_degree!)
    (by rw [hC_eq]; simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one])
    hnotrec hu (by rwa [hCrev])
  rw [hL1, show 2 * 4 = 8 by norm_num, primorial_8_eq] at hmann
  -- Show `orderOf u ∈ [1, 2, 3, 4, 8]` or has a cert in `orderCerts1` (which gives `False`)!
  set N := orderOf u
  have hcov : ([1, 2, 3, 4, 8].contains N) = true ∨
      (orderCerts1.any fun c => c.fst == N) = true := by
    rcases hmann with ⟨d, hd1, hd3, hpow⟩ | ⟨d, hd1, hd6, hpow⟩
    · have hN_dvd : N ∣ d * 210 := orderOf_dvd_of_pow_eq_one hpow
      obtain ⟨d1, hd1_mem, d2, hd2_mem, hN_eq⟩ := dvd_mul_210_decomp hd1 hd3 hord_pos hN_dvd
      have hall := List.all_eq_true.mp (List.all_eq_true.mp orderCerts1_cover_210 d2 hd2_mem)
        d1 hd1_mem
      rw [← hN_eq, Bool.or_eq_true] at hall
      exact hall
    · have hN_dvd : N ∣ 2 * d := orderOf_dvd_of_pow_eq_one hpow
      have hM_mem : 2 * d ∈ ([2, 4, 6, 8, 10, 12] : List ℕ) := by interval_cases d <;> decide
      have hN_mem : N ∈ (List.range (2 * d + 1)).filter (fun k => 0 < k && 2 * d % k == 0) := by
        rw [List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        exact ⟨Nat.lt_succ_of_le (Nat.le_of_dvd (by omega) hN_dvd), hord_pos,
          Nat.mod_eq_zero_of_dvd hN_dvd⟩
      have hall := List.all_eq_true.mp (List.all_eq_true.mp orderCerts1_cover_small (2 * d) hM_mem)
        N hN_mem
      rw [Bool.or_eq_true] at hall
      exact hall
  rcases hcov with hmem | hcert_ex
  · simpa [List.contains_iff_mem] using hmem
  · exfalso
    rw [List.any_eq_true] at hcert_ex
    obtain ⟨⟨N', p, r⟩, hc_mem, hNeq⟩ := hcert_ex
    have hN_eq : N' = N := beq_iff_eq.mp hNeq
    subst hN_eq
    have hc_valid := List.all_eq_true.mp orderCerts1_valid (N, p, r) hc_mem
    have hpf : ∀ q : ℕ, q.Prime → q ∣ N → q ∈ ([2, 3, 5, 7, 11, 13] : List ℕ) := by
      intro q hq hqN
      rcases hmann with ⟨d, hd1, hd3, hpow⟩ | ⟨d, hd1, hd6, hpow⟩
      · have hqM : q ∣ d * 210 := dvd_trans hqN (orderOf_dvd_of_pow_eq_one hpow)
        rcases hq.dvd_mul.mp hqM with hqd | hq210
        · exact prime_le_13_mem hq (le_trans (Nat.le_of_dvd (by omega) hqd) (by omega))
        · have : q ≤ 7 := by
            by_contra hgt
            have : 210 = 2 * 3 * 5 * 7 := by norm_num
            have hcop : Nat.Coprime q 210 := by
              rw [this]
              refine (((hq.coprime_iff_not_dvd.mpr ?_).mul_right
                (hq.coprime_iff_not_dvd.mpr ?_)).mul_right
                (hq.coprime_iff_not_dvd.mpr ?_)).mul_right (hq.coprime_iff_not_dvd.mpr ?_)
              all_goals intro h; have := Nat.le_of_dvd (by omega) h; omega
            exact hq.ne_one (Nat.eq_one_of_dvd_one
              (hcop.dvd_of_dvd_mul_left (by simpa using hq210)))
          exact prime_le_13_mem hq (by omega)
      · have hqM : q ∣ 2 * d := dvd_trans hqN (orderOf_dvd_of_pow_eq_one hpow)
        exact prime_le_13_mem hq (le_trans (Nat.le_of_dvd (by omega) hqM) (by omega))
    exact not_isPrimitiveRoot_of_checkOrderCert rfl hCrev hpf hc_valid hprim (by rwa [hCrev])

theorem c2_allowed_orders {k : ℕ} {u : ℂ} (hu : IsRootOfUnity u)
    (hroot : u ^ k * Polynomial.aeval u (listToPoly c2Coeffs) =
      Polynomial.aeval u (listToPoly c2RevCoeffs)) :
    orderOf u ∈ ([1, 2, 3, 4, 6] : List ℕ) := by
  set C := listToPoly c2Coeffs
  have hC_eq : C = Polynomial.X ^ 3 - 2 * Polynomial.X ^ 2 - 1 := by
    simp only [C, c2Coeffs, listToPoly_nil, listToPoly_cons, map_zero, map_neg, map_one,
      map_ofNat]
    ring
  have hCrev : polyRev 3 C = listToPoly c2RevCoeffs := by
    apply intPoly_eq_of_aeval_rat_eq; intro t ht
    rw [aeval_polyRev (by rw [hC_eq]; compute_degree!) ht, hC_eq]
    simp only [c2RevCoeffs, listToPoly_nil, listToPoly_cons, map_sub, map_add, map_mul, map_pow,
      map_neg, Polynomial.aeval_X, map_one, map_zero, map_ofNat]
    field_simp [ht]; ring
  have hL1 : polyL1Norm C = 4 := by
    rw [polyL1Norm_eq_sum_range (D := 3) (by rw [hC_eq]; compute_degree!), hC_eq]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    norm_num [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]
  have hnotrec : ¬ ∃ (ε : ℤ) (r : ℕ), (ε = 1 ∨ ε = -1) ∧
      C = Polynomial.C ε * Polynomial.X ^ r * polyRev 3 C := by
    rintro ⟨ε, r, hε, heq⟩
    have h2 := congrArg (fun p : ℤ[X] => p.eval 2) heq
    have hC2 : C.eval 2 = -1 := by rw [hC_eq]; norm_num
    have hCr2 : (polyRev 3 C).eval 2 = -11 := by
      rw [hCrev]; simp [c2RevCoeffs, listToPoly_nil, listToPoly_cons]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      hC2, hCr2] at h2
    have hdvd : (11 : ℤ) ∣ 1 := ⟨ε * 2 ^ r, by linarith⟩
    omega
  have hord_pos : 0 < orderOf u := orderOf_pos_iff.mpr (isRootOfUnity_iff_isOfFinOrder.mp hu)
  have hprim : IsPrimitiveRoot u (orderOf u) := IsPrimitiveRoot.orderOf u
  have hmann := mann_cyclotomic_root_order_bound (D := 3) (k := k)
    (by rw [hC_eq]; compute_degree!)
    (by rw [hC_eq]; simp [Polynomial.coeff_X_pow, Polynomial.coeff_one])
    hnotrec hu (by rwa [hCrev])
  rw [hL1, show 2 * 4 = 8 by norm_num, primorial_8_eq] at hmann
  set N := orderOf u
  have hcov : ([1, 2, 3, 4, 6].contains N) = true ∨
      (orderCerts2.any fun c => c.fst == N) = true := by
    rcases hmann with ⟨d, hd1, hd3, hpow⟩ | ⟨d, hd1, hd6, hpow⟩
    · have hN_dvd : N ∣ d * 210 := orderOf_dvd_of_pow_eq_one hpow
      obtain ⟨d1, hd1_mem, d2, hd2_mem, hN_eq⟩ := dvd_mul_210_decomp hd1 hd3 hord_pos hN_dvd
      have hall := List.all_eq_true.mp (List.all_eq_true.mp orderCerts2_cover_210 d2 hd2_mem)
        d1 hd1_mem
      rw [← hN_eq, Bool.or_eq_true] at hall
      exact hall
    · have hN_dvd : N ∣ 2 * d := orderOf_dvd_of_pow_eq_one hpow
      have hM_mem : 2 * d ∈ ([2, 4, 6, 8, 10, 12] : List ℕ) := by interval_cases d <;> decide
      have hN_mem : N ∈ (List.range (2 * d + 1)).filter (fun k => 0 < k && 2 * d % k == 0) := by
        rw [List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        exact ⟨Nat.lt_succ_of_le (Nat.le_of_dvd (by omega) hN_dvd), hord_pos,
          Nat.mod_eq_zero_of_dvd hN_dvd⟩
      have hall := List.all_eq_true.mp (List.all_eq_true.mp orderCerts2_cover_small (2 * d) hM_mem)
        N hN_mem
      rw [Bool.or_eq_true] at hall
      exact hall
  rcases hcov with hmem | hcert_ex
  · simpa [List.contains_iff_mem] using hmem
  · exfalso
    rw [List.any_eq_true] at hcert_ex
    obtain ⟨⟨N', p, r⟩, hc_mem, hNeq⟩ := hcert_ex
    have hN_eq : N' = N := beq_iff_eq.mp hNeq
    subst hN_eq
    have hc_valid := List.all_eq_true.mp orderCerts2_valid (N, p, r) hc_mem
    have hpf : ∀ q : ℕ, q.Prime → q ∣ N → q ∈ ([2, 3, 5, 7, 11, 13] : List ℕ) := by
      intro q hq hqN
      rcases hmann with ⟨d, hd1, hd3, hpow⟩ | ⟨d, hd1, hd6, hpow⟩
      · have hqM : q ∣ d * 210 := dvd_trans hqN (orderOf_dvd_of_pow_eq_one hpow)
        rcases hq.dvd_mul.mp hqM with hqd | hq210
        · exact prime_le_13_mem hq (le_trans (Nat.le_of_dvd (by omega) hqd) (by omega))
        · have : q ≤ 7 := by
            by_contra hgt
            have : 210 = 2 * 3 * 5 * 7 := by norm_num
            have hcop : Nat.Coprime q 210 := by
              rw [this]
              refine (((hq.coprime_iff_not_dvd.mpr ?_).mul_right
                (hq.coprime_iff_not_dvd.mpr ?_)).mul_right
                (hq.coprime_iff_not_dvd.mpr ?_)).mul_right (hq.coprime_iff_not_dvd.mpr ?_)
              all_goals intro h; have := Nat.le_of_dvd (by omega) h; omega
            exact hq.ne_one (Nat.eq_one_of_dvd_one
              (hcop.dvd_of_dvd_mul_left (by simpa using hq210)))
          exact prime_le_13_mem hq (by omega)
      · have hqM : q ∣ 2 * d := dvd_trans hqN (orderOf_dvd_of_pow_eq_one hpow)
        exact prime_le_13_mem hq (le_trans (Nat.le_of_dvd (by omega) hqM) (by omega))
    exact not_isPrimitiveRoot_of_checkOrderCert rfl hCrev hpf hc_valid hprim (by rwa [hCrev])

theorem c3_allowed_orders {k : ℕ} {u : ℂ} (hu : IsRootOfUnity u)
    (hroot : u ^ k * Polynomial.aeval u (listToPoly c3Coeffs) =
      Polynomial.aeval u (listToPoly c3RevCoeffs)) :
    orderOf u ∈ ([1, 2, 3, 4, 6, 8] : List ℕ) := by
  set C := listToPoly c3Coeffs
  have hC_eq : C = Polynomial.X ^ 5 - 2 * Polynomial.X ^ 4 - Polynomial.X ^ 3 -
      Polynomial.X ^ 2 - 1 := by
    simp only [C, c3Coeffs, listToPoly_nil, listToPoly_cons, map_zero, map_neg, map_one,
      map_ofNat]
    ring
  have hCrev : polyRev 5 C = listToPoly c3RevCoeffs := by
    apply intPoly_eq_of_aeval_rat_eq; intro t ht
    rw [aeval_polyRev (by rw [hC_eq]; compute_degree!) ht, hC_eq]
    simp only [c3RevCoeffs, listToPoly_nil, listToPoly_cons, map_sub, map_add, map_mul, map_pow,
      map_neg, Polynomial.aeval_X, map_one, map_zero, map_ofNat]
    field_simp [ht]; ring
  have hL1 : polyL1Norm C = 6 := by
    rw [polyL1Norm_eq_sum_range (D := 5) (by rw [hC_eq]; compute_degree!), hC_eq]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    norm_num [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]
  have hnotrec : ¬ ∃ (ε : ℤ) (r : ℕ), (ε = 1 ∨ ε = -1) ∧
      C = Polynomial.C ε * Polynomial.X ^ r * polyRev 5 C := by
    rintro ⟨ε, r, hε, heq⟩
    have h2 := congrArg (fun p : ℤ[X] => p.eval 2) heq
    have hC2 : C.eval 2 = -13 := by rw [hC_eq]; norm_num
    have hCr2 : (polyRev 5 C).eval 2 = -47 := by
      rw [hCrev]; simp [c3RevCoeffs, listToPoly_nil, listToPoly_cons]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      hC2, hCr2] at h2
    have hdvd : (47 : ℤ) ∣ 13 := ⟨ε * 2 ^ r, by linarith⟩
    omega
  have hord_pos : 0 < orderOf u := orderOf_pos_iff.mpr (isRootOfUnity_iff_isOfFinOrder.mp hu)
  have hprim : IsPrimitiveRoot u (orderOf u) := IsPrimitiveRoot.orderOf u
  have hmann := mann_cyclotomic_root_order_bound (D := 5) (k := k)
    (by rw [hC_eq]; compute_degree!)
    (by rw [hC_eq]; simp [Polynomial.coeff_X_pow, Polynomial.coeff_one])
    hnotrec hu (by rwa [hCrev])
  rw [hL1, show 2 * 6 = 12 by norm_num, primorial_12_eq] at hmann
  set N := orderOf u
  have hcov : ([1, 2, 3, 4, 6, 8].contains N) = true ∨
      (orderCerts3.any fun c => c.fst == N) = true := by
    rcases hmann with ⟨d, hd1, hd5, hpow⟩ | ⟨d, hd1, hd10, hpow⟩
    · have hN_dvd : N ∣ d * 2310 := orderOf_dvd_of_pow_eq_one hpow
      obtain ⟨d1, hd1_mem, d2, hd2_mem, hN_eq⟩ := dvd_mul_2310_decomp hd1 hd5 hord_pos hN_dvd
      have hall := List.all_eq_true.mp (List.all_eq_true.mp orderCerts3_cover_2310 d2 hd2_mem)
        d1 hd1_mem
      rw [← hN_eq, Bool.or_eq_true] at hall
      exact hall
    · have hN_dvd : N ∣ 2 * d := orderOf_dvd_of_pow_eq_one hpow
      have hM_mem : 2 * d ∈ ([2, 4, 6, 8, 10, 12, 14, 16, 18, 20] : List ℕ) := by
        interval_cases d <;> decide
      have hN_mem : N ∈ (List.range (2 * d + 1)).filter (fun k => 0 < k && 2 * d % k == 0) := by
        rw [List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        exact ⟨Nat.lt_succ_of_le (Nat.le_of_dvd (by omega) hN_dvd), hord_pos,
          Nat.mod_eq_zero_of_dvd hN_dvd⟩
      have hall := List.all_eq_true.mp (List.all_eq_true.mp orderCerts3_cover_small (2 * d) hM_mem)
        N hN_mem
      rw [Bool.or_eq_true] at hall
      exact hall
  rcases hcov with hmem | hcert_ex
  · simpa [List.contains_iff_mem] using hmem
  · exfalso
    rw [List.any_eq_true] at hcert_ex
    obtain ⟨⟨N', p, r⟩, hc_mem, hNeq⟩ := hcert_ex
    have hN_eq : N' = N := beq_iff_eq.mp hNeq
    subst hN_eq
    have hc_valid := List.all_eq_true.mp orderCerts3_valid (N, p, r) hc_mem
    have hpf : ∀ q : ℕ, q.Prime → q ∣ N → q ∈ ([2, 3, 5, 7, 11, 13] : List ℕ) := by
      intro q hq hqN
      rcases hmann with ⟨d, hd1, hd5, hpow⟩ | ⟨d, hd1, hd10, hpow⟩
      · have hqM : q ∣ d * 2310 := dvd_trans hqN (orderOf_dvd_of_pow_eq_one hpow)
        rcases hq.dvd_mul.mp hqM with hqd | hq2310
        · exact prime_le_13_mem hq (le_trans (Nat.le_of_dvd (by omega) hqd) (by omega))
        · have : q ≤ 11 := by
            by_contra hgt
            have : 2310 = 2 * 3 * 5 * 7 * 11 := by norm_num
            have hcop : Nat.Coprime q 2310 := by
              rw [this]
              refine ((((hq.coprime_iff_not_dvd.mpr ?_).mul_right
                (hq.coprime_iff_not_dvd.mpr ?_)).mul_right
                (hq.coprime_iff_not_dvd.mpr ?_)).mul_right
                (hq.coprime_iff_not_dvd.mpr ?_)).mul_right (hq.coprime_iff_not_dvd.mpr ?_)
              all_goals intro h; have := Nat.le_of_dvd (by omega) h; omega
            exact hq.ne_one (Nat.eq_one_of_dvd_one
              (hcop.dvd_of_dvd_mul_left (by simpa using hq2310)))
          exact prime_le_13_mem hq (by omega)
      · have hqM : q ∣ 2 * d := dvd_trans hqN (orderOf_dvd_of_pow_eq_one hpow)
        -- `q ∣ 2 * d` with `d ≤ 10`, so `q ≤ 10`!
        rcases hq.dvd_mul.mp hqM with hq2 | hqd
        · exact prime_le_13_mem hq (le_trans (Nat.le_of_dvd (by omega) hq2) (by omega))
        · exact prime_le_13_mem hq (le_trans (Nat.le_of_dvd (by omega) hqd) (by omega))
    exact not_isPrimitiveRoot_of_checkOrderCert rfl hCrev hpf hc_valid hprim (by rwa [hCrev])

/-- Translate `orderOf u ∈ [1, 2, 3, 4, 6, 8]` into `2 + u + u⁻¹ ∈ {0, 1, 2, 3, 4}` or
`(2 + u + u⁻¹)^2 - 4(2 + u + u⁻¹) + 2 = 0`. -/
private lemma sq_values_of_order_in {u : ℂ} (hu : IsRootOfUnity u)
    (hord : orderOf u ∈ ([1, 2, 3, 4, 6, 8] : List ℕ)) :
    2 + u + u⁻¹ = 0 ∨ 2 + u + u⁻¹ = 1 ∨ 2 + u + u⁻¹ = 2 ∨ 2 + u + u⁻¹ = 3 ∨
      2 + u + u⁻¹ = 4 ∨ (2 + u + u⁻¹) ^ 2 - 4 * (2 + u + u⁻¹) + 2 = 0 := by
  have hu0 : u ≠ 0 := hu.ne_zero
  have hprim : IsPrimitiveRoot u (orderOf u) := IsPrimitiveRoot.orderOf u
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hord
  rcases hord with h1 | h2 | h3 | h4 | h6 | h8
  · rw [h1] at hprim
    have : u = 1 := by simpa using hprim.pow_eq_one
    right; right; right; right; left; rw [this]; norm_num
  · rw [h2] at hprim
    have hsq : u ^ 2 = 1 := hprim.pow_eq_one
    have hne : u ≠ 1 := fun h => by have := hprim.ne_one (by omega); exact this h
    have : u = -1 := by
      have : (u - 1) * (u + 1) = 0 := by linear_combination hsq
      rcases mul_eq_zero.mp this with h | h
      · exact absurd (sub_eq_zero.mp h) hne
      · linear_combination h
    left; rw [this]; norm_num
  · rw [h3] at hprim
    have h3' : u ^ 3 = 1 := hprim.pow_eq_one
    have hne : u ≠ 1 := hprim.ne_one (by omega)
    have hcyc : u ^ 2 + u + 1 = 0 := by
      have : (u - 1) * (u ^ 2 + u + 1) = 0 := by linear_combination h3'
      exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hne)
    right; left; field_simp [hu0]; linear_combination hcyc
  · rw [h4] at hprim
    have h4' : u ^ 4 = 1 := hprim.pow_eq_one
    have hne2 : u ^ 2 ≠ 1 := fun h => by
      have := hprim.pow_ne_one_of_pos_of_lt (l := 2) (by omega) (by omega)
      exact this h
    have hcyc : u ^ 2 + 1 = 0 := by
      have : (u ^ 2 - 1) * (u ^ 2 + 1) = 0 := by linear_combination h4'
      exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hne2)
    right; right; left; field_simp [hu0]; linear_combination hcyc
  · rw [h6] at hprim
    have h6' : u ^ 6 = 1 := hprim.pow_eq_one
    have hne3 : u ^ 3 ≠ 1 := hprim.pow_ne_one_of_pos_of_lt (l := 3) (by omega) (by omega)
    have hne2 : u ^ 2 ≠ 1 := hprim.pow_ne_one_of_pos_of_lt (l := 2) (by omega) (by omega)
    have hu3 : u ^ 3 = -1 := by
      have : (u ^ 3 - 1) * (u ^ 3 + 1) = 0 := by linear_combination h6'
      linear_combination (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hne3)
    have hne_m1 : u ≠ -1 := fun h => hne2 (by rw [h]; norm_num)
    have hcyc : u ^ 2 - u + 1 = 0 := by
      have : (u + 1) * (u ^ 2 - u + 1) = 0 := by linear_combination hu3
      exact (mul_eq_zero.mp this).resolve_left (fun h => hne_m1 (by linear_combination h))
    right; right; right; left; field_simp [hu0]; linear_combination hcyc
  · rw [h8] at hprim
    have h8' : u ^ 8 = 1 := hprim.pow_eq_one
    have hne4 : u ^ 4 ≠ 1 := hprim.pow_ne_one_of_pos_of_lt (l := 4) (by omega) (by omega)
    have hcyc : u ^ 4 + 1 = 0 := by
      have : (u ^ 4 - 1) * (u ^ 4 + 1) = 0 := by linear_combination h8'
      exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hne4)
    right; right; right; right; right
    field_simp [hu0]
    linear_combination hcyc

/-- Every cyclotomic root `z` of `extendCharpoly gamma_i 0 m` satisfies the 6-value condition! -/
theorem gamma1_cyc_ord (m : ℕ) (z : ℂ) (hz : Polynomial.aeval z (extendCharpoly gamma1 0 m) = 0)
    (hcyc : ∃ ζ : ℂ, IsRootOfUnity ζ ∧ z ^ 2 = 2 + ζ + ζ⁻¹) :
    z ^ 2 = 0 ∨ z ^ 2 = 1 ∨ z ^ 2 = 2 ∨ z ^ 2 = 3 ∨ z ^ 2 = 4 ∨
      (z ^ 2) ^ 2 - 4 * (z ^ 2) + 2 = 0 := by
  obtain ⟨u, hu, hz2⟩ := hcyc
  obtain ⟨t, ht2⟩ := IsAlgClosed.exists_pow_nat_eq u (show 0 < 2 by omega)
  have ht0 : t ≠ 0 := fun h0 => hu.ne_zero (by rw [← ht2, h0]; norm_num)
  have ht_rou : IsRootOfUnity t := by
    rw [isRootOfUnity_iff] at hu ⊢
    obtain ⟨n, hn, hpow⟩ := hu
    exact ⟨2 * n, by omega, by rw [pow_mul, ht2, hpow]⟩
  have hsum_sq : (t + t⁻¹) ^ 2 = z ^ 2 := by
    rw [hz2, ← ht2]; field_simp [ht0]; ring
  have hFz : Polynomial.aeval t (extendRecipPoly gamma1 0 m) = 0 ∨
      Polynomial.aeval (-t) (extendRecipPoly gamma1 0 m) = 0 := by
    have hcases : t + t⁻¹ = z ∨ (-t) + (-t)⁻¹ = z := by
      have : (t + t⁻¹ - z) * (t + t⁻¹ + z) = 0 := by linear_combination hsum_sq
      rcases mul_eq_zero.mp this with h1 | h2
      · left; linear_combination h1
      · right; rw [inv_neg]; linear_combination -h2
    rcases hcases with h1 | h2
    · left
      rw [extendRecipPoly_def, aeval_recipLift (by rw [extendCharpoly_natDegree]) ht0, h1, hz,
        mul_zero]
    · right
      rw [extendRecipPoly_def,
        aeval_recipLift (by rw [extendCharpoly_natDegree]) (neg_ne_zero.mpr ht0),
        h2, hz, mul_zero]
  have hform : Polynomial.aeval u ((Polynomial.X + 1) * (Polynomial.X ^ 2 + 1) *
      (Polynomial.X ^ (m + 2) * listToPoly c1Coeffs - listToPoly c1RevCoeffs)) = 0 := by
    rcases hFz with hF | hF
    · have h := congrArg (Polynomial.aeval t) (extendRecipPoly_formula_gamma1 m)
      rw [map_mul, hF, mul_zero, Polynomial.aeval_comp] at h
      simpa [map_pow, Polynomial.aeval_X, ht2] using h.symm
    · have h := congrArg (Polynomial.aeval (-t)) (extendRecipPoly_formula_gamma1 m)
      rw [map_mul, hF, mul_zero, Polynomial.aeval_comp] at h
      have hnt2 : (-t) ^ 2 = u := by rw [neg_sq, ht2]
      simpa [map_pow, Polynomial.aeval_X, hnt2] using h.symm
  rw [map_mul, map_mul, mul_eq_zero, mul_eq_zero] at hform
  rw [hz2]
  rcases hform with (h1 | h2) | h3
  · left
    have hu1 : u = -1 := by
      simp only [map_add, Polynomial.aeval_X, map_one] at h1; linear_combination h1
    rw [hu1]; norm_num
  · right; right; left
    have hu2 : u ^ 2 + 1 = 0 := by
      simpa [map_add, map_pow, Polynomial.aeval_X, map_one] using h2
    field_simp [hu.ne_zero]; linear_combination hu2
  · have hroot : u ^ (m + 2) * Polynomial.aeval u (listToPoly c1Coeffs) =
        Polynomial.aeval u (listToPoly c1RevCoeffs) := by
      simp only [map_sub, map_mul, map_pow, Polynomial.aeval_X] at h3
      linear_combination h3
    have hord := c1_allowed_orders hu hroot
    exact sq_values_of_order_in hu
      (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hord ⊢; tauto)

theorem gamma2_cyc_ord (m : ℕ) (z : ℂ) (hz : Polynomial.aeval z (extendCharpoly gamma2 0 m) = 0)
    (hcyc : ∃ ζ : ℂ, IsRootOfUnity ζ ∧ z ^ 2 = 2 + ζ + ζ⁻¹) :
    z ^ 2 = 0 ∨ z ^ 2 = 1 ∨ z ^ 2 = 2 ∨ z ^ 2 = 3 ∨ z ^ 2 = 4 ∨
      (z ^ 2) ^ 2 - 4 * (z ^ 2) + 2 = 0 := by
  obtain ⟨u, hu, hz2⟩ := hcyc
  obtain ⟨t, ht2⟩ := IsAlgClosed.exists_pow_nat_eq u (show 0 < 2 by omega)
  have ht0 : t ≠ 0 := fun h0 => hu.ne_zero (by rw [← ht2, h0]; norm_num)
  have hsum_sq : (t + t⁻¹) ^ 2 = z ^ 2 := by
    rw [hz2, ← ht2]; field_simp [ht0]; ring
  have hFz : Polynomial.aeval t (extendRecipPoly gamma2 0 m) = 0 ∨
      Polynomial.aeval (-t) (extendRecipPoly gamma2 0 m) = 0 := by
    have hcases : t + t⁻¹ = z ∨ (-t) + (-t)⁻¹ = z := by
      have : (t + t⁻¹ - z) * (t + t⁻¹ + z) = 0 := by linear_combination hsum_sq
      rcases mul_eq_zero.mp this with h1 | h2
      · left; linear_combination h1
      · right; rw [inv_neg]; linear_combination -h2
    rcases hcases with h1 | h2
    · left
      rw [extendRecipPoly_def, aeval_recipLift (by rw [extendCharpoly_natDegree]) ht0, h1, hz,
        mul_zero]
    · right
      rw [extendRecipPoly_def,
        aeval_recipLift (by rw [extendCharpoly_natDegree]) (neg_ne_zero.mpr ht0),
        h2, hz, mul_zero]
  have hform : Polynomial.aeval u ((Polynomial.X ^ 2 + Polynomial.X + 1) *
      (Polynomial.X ^ (m + 2) * listToPoly c2Coeffs - listToPoly c2RevCoeffs)) = 0 := by
    rcases hFz with hF | hF
    · have h := congrArg (Polynomial.aeval t) (extendRecipPoly_formula_gamma2 m)
      rw [map_mul, hF, mul_zero, Polynomial.aeval_comp] at h
      simpa [map_pow, Polynomial.aeval_X, ht2] using h.symm
    · have h := congrArg (Polynomial.aeval (-t)) (extendRecipPoly_formula_gamma2 m)
      rw [map_mul, hF, mul_zero, Polynomial.aeval_comp] at h
      have hnt2 : (-t) ^ 2 = u := by rw [neg_sq, ht2]
      simpa [map_pow, Polynomial.aeval_X, hnt2] using h.symm
  rw [map_mul, mul_eq_zero] at hform
  rw [hz2]
  rcases hform with h1 | h2
  · right; left
    have hu3 : u ^ 2 + u + 1 = 0 := by
      simpa [map_add, map_pow, Polynomial.aeval_X, map_one] using h1
    field_simp [hu.ne_zero]; linear_combination hu3
  · have hroot : u ^ (m + 2) * Polynomial.aeval u (listToPoly c2Coeffs) =
        Polynomial.aeval u (listToPoly c2RevCoeffs) := by
      simp only [map_sub, map_mul, map_pow, Polynomial.aeval_X] at h2
      linear_combination h2
    have hord := c2_allowed_orders hu hroot
    exact sq_values_of_order_in hu
      (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hord ⊢; tauto)

theorem gamma3_cyc_ord (m : ℕ) (z : ℂ) (hz : Polynomial.aeval z (extendCharpoly gamma3 0 m) = 0)
    (hcyc : ∃ ζ : ℂ, IsRootOfUnity ζ ∧ z ^ 2 = 2 + ζ + ζ⁻¹) :
    z ^ 2 = 0 ∨ z ^ 2 = 1 ∨ z ^ 2 = 2 ∨ z ^ 2 = 3 ∨ z ^ 2 = 4 ∨
      (z ^ 2) ^ 2 - 4 * (z ^ 2) + 2 = 0 := by
  obtain ⟨u, hu, hz2⟩ := hcyc
  obtain ⟨t, ht2⟩ := IsAlgClosed.exists_pow_nat_eq u (show 0 < 2 by omega)
  have ht0 : t ≠ 0 := fun h0 => hu.ne_zero (by rw [← ht2, h0]; norm_num)
  have hsum_sq : (t + t⁻¹) ^ 2 = z ^ 2 := by
    rw [hz2, ← ht2]; field_simp [ht0]; ring
  have hFz : Polynomial.aeval t (extendRecipPoly gamma3 0 m) = 0 ∨
      Polynomial.aeval (-t) (extendRecipPoly gamma3 0 m) = 0 := by
    have hcases : t + t⁻¹ = z ∨ (-t) + (-t)⁻¹ = z := by
      have : (t + t⁻¹ - z) * (t + t⁻¹ + z) = 0 := by linear_combination hsum_sq
      rcases mul_eq_zero.mp this with h1 | h2
      · left; linear_combination h1
      · right; rw [inv_neg]; linear_combination -h2
    rcases hcases with h1 | h2
    · left
      rw [extendRecipPoly_def, aeval_recipLift (by rw [extendCharpoly_natDegree]) ht0, h1, hz,
        mul_zero]
    · right
      rw [extendRecipPoly_def,
        aeval_recipLift (by rw [extendCharpoly_natDegree]) (neg_ne_zero.mpr ht0),
        h2, hz, mul_zero]
  have hform : Polynomial.aeval u ((Polynomial.X ^ 2 + Polynomial.X + 1) *
      (Polynomial.X ^ (m + 2) * listToPoly c3Coeffs - listToPoly c3RevCoeffs)) = 0 := by
    rcases hFz with hF | hF
    · have h := congrArg (Polynomial.aeval t) (extendRecipPoly_formula_gamma3 m)
      rw [map_mul, hF, mul_zero, Polynomial.aeval_comp] at h
      simpa [map_pow, Polynomial.aeval_X, ht2] using h.symm
    · have h := congrArg (Polynomial.aeval (-t)) (extendRecipPoly_formula_gamma3 m)
      rw [map_mul, hF, mul_zero, Polynomial.aeval_comp] at h
      have hnt2 : (-t) ^ 2 = u := by rw [neg_sq, ht2]
      simpa [map_pow, Polynomial.aeval_X, hnt2] using h.symm
  rw [map_mul, mul_eq_zero] at hform
  rw [hz2]
  rcases hform with h1 | h2
  · right; left
    have hu3 : u ^ 2 + u + 1 = 0 := by
      simpa [map_add, map_pow, Polynomial.aeval_X, map_one] using h1
    field_simp [hu.ne_zero]; linear_combination hu3
  · have hroot : u ^ (m + 2) * Polynomial.aeval u (listToPoly c3Coeffs) =
        Polynomial.aeval u (listToPoly c3RevCoeffs) := by
      simp only [map_sub, map_mul, map_pow, Polynomial.aeval_X] at h2
      linear_combination h2
    exact sq_values_of_order_in hu (c3_allowed_orders hu hroot)

end Papers.arxiv_1004_0665
