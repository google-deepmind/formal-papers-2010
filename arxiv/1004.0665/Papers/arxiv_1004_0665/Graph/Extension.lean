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

public import Papers.arxiv_1004_0665.CyclotomicInteger.Basic
public import Papers.arxiv_1004_0665.CyclotomicInteger.Kronecker
public import PaperLib.Combinatorics.SpectralGraph.SmithGraphs
public import PaperLib.Combinatorics.SpectralGraph.InducedInterlacing
public import PaperLib.NumberTheory.Cyclotomic.MinimalVanishingSum
public import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.KroneckerWeber

import PaperLib.Combinatorics.SpectralGraph.SpectralOperations
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Topology.Compactness.Compact

/-!
# Attaching a path to a graph: characteristic polynomials and eigenvalue bounds

Let `Γ` be a finite simple graph with a chosen vertex `v`. Section 10 of Calegari, Morrison and
Snyder, *Cyclotomic integers, fusion categories, and subfactors* (arXiv:1004.0665v2), studies the
graphs `Γ_n` obtained by attaching a path (a "2-valent tree") to `Γ` at `v`. This file defines that
family, indexed by the number `m` of added vertices (so the paper's `n` is `|V| + m`), and proves
Lemma 10.1.1 and parts (1)-(3) of Lemma 10.1.2 about the characteristic polynomials
`P_n(x) = extendCharpoly Γ v m` and their eigenvalues.

## Main definitions

* `extendGraph Γ v m`: the graph on `V ⊕ Fin m` obtained from `Γ` by attaching a path with `m`
  vertices at `v`.
* `dynkinDGraph n`: the Dynkin diagram `D_n` on `Fin n`.
* `extendCharpoly Γ v m`: the characteristic polynomial `P_n(x) ∈ ℤ[X]` of `extendGraph Γ v m`.
* `deletedCharpoly Γ v`: the characteristic polynomial of `Γ` with the vertex `v` deleted.
* `recipLift N P`: the polynomial `t ^ N * P(t + t⁻¹)`, for `P` of degree at most `N`.
* `polyRev D A`: the polynomial `t ^ D * A(t⁻¹)`, for `A` of degree at most `D`.
* `extendRecipPoly Γ v m`: the polynomial `t ^ (|V| + m) * P_n(t + t⁻¹)`, which is `t ^ n` times
  the paper's Laurent polynomial `F_n(t)`.
* `graphPolyA Γ v`: the fixed polynomial `A(t)` of Lemma 10.1.1(3), normalised to lie in `ℤ[X]`.

## Main results

* `extendAdjMatrix_transpose`, `isReal_of_aeval_extendCharpoly_eq_zero`: the adjacency matrix is
  symmetric and every complex root of `P_n` is a real adjacency eigenvalue (Lemma 10.1.1(1)).
* `extendCharpoly_recurrence`: `P_{m+2} = X * P_{m+1} - P_m` (Lemma 10.1.1(2)), with base step
  `extendCharpoly_one`.
* `extendRecipPoly_formula`:
  `(X ^ 2 - 1) * F_m = X ^ (2 * m + 2) * A - polyRev (2 * |V|) A` (Lemma 10.1.1(3)).
* `extendGraph_interlacing`: the eigenvalues of `extendGraph Γ v m` interlace those of
  `extendGraph Γ v (m + 1)` (Lemma 10.1.2(1)).
* `card_eigenvalues_abs_gt_two_le`: at most `2 * |V|` eigenvalues of `extendGraph Γ v m` have
  absolute value greater than `2` (Lemma 10.1.2(2)).
* `adjSpectralRadius_extendGraph_strictMono`: for connected `Γ` the spectral radius of
  `extendGraph Γ v m` is strictly increasing in `m`.
* `adjSpectralRadius_extendGraph_le`: the spectral radius of `extendGraph Γ v m` is at most
  `|V| + 2` (Lemma 10.1.2(3)).

Lemma 10.1.2(4) is `exists_gap_gt_two` in `Graph/SpectralGap.lean`.

## Implementation notes

* The paper works with Laurent polynomials in `t`. Here denominators are cleared: with
  `F_m := extendRecipPoly Γ v m` and `A := graphPolyA Γ v` in `ℤ[X]`, the paper's identity
  `F_n(t) * (t - t⁻¹) = t ^ n * A(t) - t ^ (-n) * A(t⁻¹)` becomes `extendRecipPoly_formula`.
* `polyRev D A` agrees with Mathlib's `Polynomial.reflect D A` when `A.natDegree ≤ D`, which is
  the only case used. (For larger degree `polyRev` drops the coefficients above `D`, while
  `reflect` keeps them in place.)
* Lemma 10.1.2(2) is proved by interlacing against the attached path, an induced subgraph all
  of whose eigenvalues lie in `(-2, 2)`, not by Descartes' rule of signs as in the paper; this
  gives the explicit bound `2 * |V|`.
* Lemma 10.1.2(3) is proved by the maximum degree bound, not by convergence of the largest root
  of `F_n` to the largest root of `A`.

## References

* F. Calegari, S. Morrison, N. Snyder, *Cyclotomic integers, fusion categories, and subfactors*,
  Comm. Math. Phys. 303 (2011), Section 10.1.
-/

public section

open scoped BigOperators ComplexConjugate Matrix Polynomial Real
open Complex Matrix Polynomial SimpleGraph

namespace Papers.arxiv_1004_0665

/-! ### The extended graphs and the Dynkin diagrams `D_n` -/

/-- The graph `Γ_n` of Section 10 (with `n = |V| + m`): the simple graph on `V ⊕ Fin m` obtained
from `Γ` by attaching a path with `m` new vertices `inr 0, ..., inr (m - 1)` at the vertex `v`,
so that `inr 0` is adjacent to `inl v` and `inr i` to `inr (i + 1)`. -/
def extendGraph {V : Type*} (Γ : SimpleGraph V) (v : V) (m : ℕ) : SimpleGraph (V ⊕ Fin m) where
  Adj x y :=
    match x, y with
    | .inl u, .inl w => Γ.Adj u w
    | .inl u, .inr i => u = v ∧ i.val = 0
    | .inr i, .inl u => u = v ∧ i.val = 0
    | .inr i, .inr j => i.val + 1 = j.val ∨ j.val + 1 = i.val
  symm := ⟨fun x y h => by
    cases x <;> cases y <;> simp only at h ⊢
    · exact Γ.symm.symm _ _ h
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨fun x h => by
    cases x with
    | inl u => exact Γ.loopless.irrefl u h
    | inr i => simp only at h; omega⟩

lemma extendGraph_adj {V : Type*} (Γ : SimpleGraph V) (v : V) (m : ℕ) (x y : V ⊕ Fin m) :
    (extendGraph Γ v m).Adj x y ↔
      match x, y with
      | .inl u, .inl w => Γ.Adj u w
      | .inl u, .inr i => u = v ∧ i.val = 0
      | .inr i, .inl u => u = v ∧ i.val = 0
      | .inr i, .inr j => i.val + 1 = j.val ∨ j.val + 1 = i.val := by rfl

instance instDecidableRelExtendGraphAdj {V : Type*} [DecidableEq V] (Γ : SimpleGraph V)
    [DecidableRel Γ.Adj] (v : V) (m : ℕ) : DecidableRel (extendGraph Γ v m).Adj := by
  intro x y
  cases x with
  | inl u =>
    cases y with
    | inl w => exact inferInstanceAs (Decidable (Γ.Adj u w))
    | inr j => exact inferInstanceAs (Decidable (u = v ∧ j.val = 0))
  | inr i =>
    cases y with
    | inl w => exact inferInstanceAs (Decidable (w = v ∧ i.val = 0))
    | inr j => exact inferInstanceAs (Decidable (i.val + 1 = j.val ∨ j.val + 1 = i.val))

/-- The Dynkin diagram `D_n` on `Fin n` (intended for `n ≥ 4`): two leaves `0` and `1` attached
to `2`, and a path `2 - 3 - ... - (n - 1)`. -/
def dynkinDGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj u v :=
    ((u.val = 0 ∧ v.val = 2) ∨ (u.val = 1 ∧ v.val = 2) ∨
      (2 ≤ u.val ∧ u.val + 1 = v.val)) ∨
    ((v.val = 0 ∧ u.val = 2) ∨ (v.val = 1 ∧ u.val = 2) ∨
      (2 ≤ v.val ∧ v.val + 1 = u.val))
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u h => by
    rcases h with (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨_, h1⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨_, h1⟩) <;> omega⟩

lemma dynkinDGraph_adj (n : ℕ) (u v : Fin n) :
    (dynkinDGraph n).Adj u v ↔
      ((u.val = 0 ∧ v.val = 2) ∨ (u.val = 1 ∧ v.val = 2) ∨
        (2 ≤ u.val ∧ u.val + 1 = v.val)) ∨
      ((v.val = 0 ∧ u.val = 2) ∨ (v.val = 1 ∧ u.val = 2) ∨
        (2 ≤ v.val ∧ v.val + 1 = u.val)) := by rfl

instance instDecidableRelDynkinDGraphAdj (n : ℕ) : DecidableRel (dynkinDGraph n).Adj := by
  intro u v
  exact inferInstanceAs (Decidable
    (((u.val = 0 ∧ v.val = 2) ∨ (u.val = 1 ∧ v.val = 2) ∨
      (2 ≤ u.val ∧ u.val + 1 = v.val)) ∨
    ((v.val = 0 ∧ u.val = 2) ∨ (v.val = 1 ∧ u.val = 2) ∨
      (2 ≤ v.val ∧ v.val + 1 = u.val))))

/-- `extendGraph Γ v 0` is isomorphic to `Γ`. -/
def extendGraphZeroIso {V : Type*} (Γ : SimpleGraph V) (v : V) :
    extendGraph Γ v 0 ≃g Γ where
  toEquiv := Equiv.sumEmpty V (Fin 0)
  map_rel_iff' {x y} := by
    cases x with
    | inl u =>
      cases y with
      | inl w => rfl
      | inr j => exact Fin.elim0 j
    | inr i => exact Fin.elim0 i

/-- `extendGraph Γ v m` is an induced subgraph of `extendGraph Γ v (m + 1)`. -/
def extendGraphEmb {V : Type*} (Γ : SimpleGraph V) (v : V) (m : ℕ) :
    extendGraph Γ v m ↪g extendGraph Γ v (m + 1) where
  toFun := Sum.map id Fin.castSucc
  inj' := Sum.map_injective.mpr ⟨Function.injective_id, Fin.castSucc_injective m⟩
  map_rel_iff' {x y} := by
    cases x <;> cases y <;> rfl

/-- `Γ` is an induced subgraph of `extendGraph Γ v m`. -/
def baseEmbExtendGraph {V : Type*} (Γ : SimpleGraph V) (v : V) (m : ℕ) :
    Γ ↪g extendGraph Γ v m where
  toFun := Sum.inl
  inj' := Sum.inl_injective
  map_rel_iff' := Iff.rfl

/-- The attached path is an induced subgraph of `extendGraph Γ v m`. -/
def pathGraphEmbExtendGraph {V : Type*} (Γ : SimpleGraph V) (v : V) (m : ℕ) :
    pathGraph m ↪g extendGraph Γ v m where
  toFun := Sum.inr
  inj' := Sum.inr_injective
  map_rel_iff' {i j} := by
    -- Unfold `extendGraph.Adj` on `Sum.inr` vertices before rewriting by `pathGraph_adj`.
    change (i.val + 1 = j.val ∨ j.val + 1 = i.val) ↔ (pathGraph m).Adj i j
    rw [pathGraph_adj]

/-- Every vertex of the attached path is joined to `v` by a walk in `extendGraph Γ v m`. -/
lemma reachable_extendGraph_inr_inl {V : Type*} (Γ : SimpleGraph V) (v : V) (m : ℕ)
    (i : Fin m) : (extendGraph Γ v m).Reachable (.inr i) (.inl v) := by
  induction h : i.val generalizing i with
  | zero =>
    exact Adj.reachable (show (extendGraph Γ v m).Adj (.inr i) (.inl v) from ⟨rfl, h⟩)
  | succ k ih =>
    let j : Fin m := ⟨k, by omega⟩
    have hij : (extendGraph Γ v m).Adj (.inr i) (.inr j) := Or.inr (by simp [j, h])
    exact hij.reachable.trans (ih j rfl)

/-- If `Γ` is connected then so is `extendGraph Γ v m`. -/
lemma connected_extendGraph {V : Type*} {Γ : SimpleGraph V} (hΓ : Γ.Connected)
    (v : V) (m : ℕ) : (extendGraph Γ v m).Connected := by
  have hne : Nonempty (V ⊕ Fin m) := ⟨.inl v⟩
  refine ⟨fun x y => ?_⟩
  have hto : ∀ z : V ⊕ Fin m, (extendGraph Γ v m).Reachable z (.inl v) := by
    intro z
    cases z with
    | inl u =>
      obtain ⟨w⟩ := hΓ u v
      exact ⟨w.map (baseEmbExtendGraph Γ v m).toHom⟩
    | inr i => exact reachable_extendGraph_inr_inl Γ v m i
  exact (hto x).trans (hto y).symm

/-- The adjacency matrix `M_n` of `extendGraph Γ v m`, with integer entries. -/
def extendAdjMatrix {V : Type*} [DecidableEq V] (Γ : SimpleGraph V) [DecidableRel Γ.Adj]
    (v : V) (m : ℕ) : Matrix (V ⊕ Fin m) (V ⊕ Fin m) ℤ :=
  (extendGraph Γ v m).adjMatrix ℤ

/-- The characteristic polynomial `P_n(x) = det(x - M_n) ∈ ℤ[X]` of `extendGraph Γ v m`. -/
noncomputable def extendCharpoly {V : Type*} [Fintype V] [DecidableEq V] (Γ : SimpleGraph V)
    [DecidableRel Γ.Adj] (v : V) (m : ℕ) : ℤ[X] :=
  (extendAdjMatrix Γ v m).charpoly

/-- The characteristic polynomial in `ℤ[X]` of the graph `Γ` with the vertex `v` deleted. -/
noncomputable def deletedCharpoly {V : Type*} [Fintype V] [DecidableEq V] (Γ : SimpleGraph V)
    [DecidableRel Γ.Adj] (v : V) : ℤ[X] :=
  ((Γ.induce {u : V | u ≠ v}).adjMatrix ℤ).charpoly

lemma deletedCharpoly_def {V : Type*} [Fintype V] [DecidableEq V] (Γ : SimpleGraph V)
    [DecidableRel Γ.Adj] (v : V) :
    deletedCharpoly Γ v = ((Γ.induce {u : V | u ≠ v}).adjMatrix ℤ).charpoly := by rfl

lemma extendCharpoly_monic {V : Type*} [Fintype V] [DecidableEq V] (Γ : SimpleGraph V)
    [DecidableRel Γ.Adj] (v : V) (m : ℕ) : (extendCharpoly Γ v m).Monic :=
  Matrix.charpoly_monic _

/-- `P_n` has degree `n = |V| + m`. -/
lemma extendCharpoly_natDegree {V : Type*} [Fintype V] [DecidableEq V] (Γ : SimpleGraph V)
    [DecidableRel Γ.Adj] (v : V) (m : ℕ) :
    (extendCharpoly Γ v m).natDegree = Fintype.card V + m := by
  rw [extendCharpoly, Matrix.charpoly_natDegree_eq_dim, Fintype.card_sum, Fintype.card_fin]

lemma extendCharpoly_map_real {V : Type*} [Fintype V] [DecidableEq V] (Γ : SimpleGraph V)
    [DecidableRel Γ.Adj] (v : V) (m : ℕ) :
    (extendCharpoly Γ v m).map (Int.castRingHom ℝ) =
      ((extendGraph Γ v m).adjMatrix ℝ).charpoly := by
  rw [extendCharpoly, extendAdjMatrix, ← Matrix.charpoly_map]
  congr 1
  ext x y
  simp [SimpleGraph.adjMatrix_apply]

/-- Over `ℂ`, `P_n` is the product of `X - λ_i` over the adjacency eigenvalues `λ_i` of
`extendGraph Γ v m`. -/
lemma extendCharpoly_map_complex {V : Type*} [Fintype V] [DecidableEq V] (Γ : SimpleGraph V)
    [DecidableRel Γ.Adj] (v : V) (m : ℕ) :
    (extendCharpoly Γ v m).map (Int.castRingHom ℂ) =
      ∏ i : Fin (Fintype.card (V ⊕ Fin m)),
        (Polynomial.X - Polynomial.C ((extendGraph Γ v m).adjEigenvalues i : ℂ)) := by
  have hcomp : Int.castRingHom ℂ = Complex.ofRealHom.comp (Int.castRingHom ℝ) := by
    ext; simp
  rw [hcomp, ← Polynomial.map_map, extendCharpoly_map_real,
    SimpleGraph.charpoly_adjMatrix_real_eq_prod, Polynomial.map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp

/-! ### Lemma 10.1.1: real roots, the recurrence, and the polynomial `A(t)` -/

/-- **Lemma 10.1.1(1), first half.** The adjacency matrix of `extendGraph Γ v m` is symmetric. -/
lemma extendAdjMatrix_transpose {V : Type*} [DecidableEq V] (Γ : SimpleGraph V)
    [DecidableRel Γ.Adj] (v : V) (m : ℕ) :
    (extendAdjMatrix Γ v m).transpose = extendAdjMatrix Γ v m :=
  SimpleGraph.transpose_adjMatrix _

/-- **Lemma 10.1.1(1), second half.** Every complex root of `extendCharpoly Γ v m` is real: it
is one of the real adjacency eigenvalues of `extendGraph Γ v m`. -/
lemma isReal_of_aeval_extendCharpoly_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (v : V) (m : ℕ) {z : ℂ}
    (hz : Polynomial.aeval z (extendCharpoly Γ v m) = 0) :
    ∃ i : Fin (Fintype.card (V ⊕ Fin m)), z = ((extendGraph Γ v m).adjEigenvalues i : ℂ) := by
  have h0 : ((extendCharpoly Γ v m).map (Int.castRingHom ℂ)).eval z = 0 := by
    simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using hz
  rw [extendCharpoly_map_complex, Polynomial.eval_prod] at h0
  rw [Finset.prod_eq_zero_iff] at h0
  obtain ⟨i, _, hi⟩ := h0
  exact ⟨i, sub_eq_zero.mp (by simpa using hi)⟩

/-- The graph on `Option W` obtained from `G` by adding one new vertex `none`, adjacent only to
`w₀`. Its characteristic polynomial is computed in `charpoly_addLeafGraph`. -/
private def addLeafGraph {W : Type*} (G : SimpleGraph W) (w₀ : W) : SimpleGraph (Option W) where
  Adj x y :=
    match x, y with
    | none, none => False
    | none, some w => w = w₀
    | some w, none => w = w₀
    | some u, some w => G.Adj u w
  symm := ⟨fun x y h => by
    cases x <;> cases y <;> simp only at h ⊢
    · exact h
    · exact h
    · exact G.symm.symm _ _ h⟩
  loopless := ⟨fun x h => by
    cases x with
    | none => exact h
    | some u => exact G.loopless.irrefl u h⟩

private instance instDecidableRelAddLeafGraph {W : Type*} [DecidableEq W] (G : SimpleGraph W)
    [DecidableRel G.Adj] (w₀ : W) : DecidableRel (addLeafGraph G w₀).Adj := by
  intro x y
  cases x with
  | none =>
    cases y with
    | none => exact inferInstanceAs (Decidable False)
    | some w => exact inferInstanceAs (Decidable (w = w₀))
  | some u =>
    cases y with
    | none => exact inferInstanceAs (Decidable (u = w₀))
    | some w => exact inferInstanceAs (Decidable (G.Adj u w))

/-- Isomorphic graphs have the same characteristic polynomial. -/
private lemma charpoly_reindex_iso {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    (G.adjMatrix ℤ).charpoly = (H.adjMatrix ℤ).charpoly := by
  have hmat : G.adjMatrix ℤ = (H.adjMatrix ℤ).submatrix e e := by
    ext x y
    simp [SimpleGraph.adjMatrix_apply, e.map_rel_iff]
  rw [hmat]
  exact Matrix.charpoly_reindex e.toEquiv.symm (H.adjMatrix ℤ)

private def graphExt_addLeafVertexEquiv {W : Type*} [DecidableEq W] (w₀ : W) {n : ℕ}
    (eS : Fin n ≃ {w : W | w ≠ w₀}) : Fin (n + 1) ≃ W where
  toFun := Fin.cases w₀ (fun i => (eS i).val)
  invFun w := if hw : w = w₀ then 0 else (eS.symm ⟨w, hw⟩).succ
  left_inv k := by
    refine Fin.cases ?_ (fun i => ?_) k
    · simp
    · have hne : (eS i).val ≠ w₀ := (eS i).property
      simp [hne]
  right_inv w := by
    by_cases hw : w = w₀ <;> simp [hw]

private def graphExt_addLeafOptionEquiv {W : Type*} {n : ℕ} (eW : Fin (n + 1) ≃ W) :
    Fin (n + 2) ≃ Option W where
  toFun := Fin.cases none (fun i => some (eW i))
  invFun := Option.elim' 0 (fun w => (eW.symm w).succ)
  left_inv k := by
    refine Fin.cases ?_ (fun i => ?_) k <;> simp
  right_inv x := by
    cases x <;> simp

/-- Adding a leaf at `w₀` gives characteristic polynomial
`X * charpoly G - charpoly (G with w₀ deleted)`. -/
private lemma charpoly_addLeafGraph {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (w₀ : W) :
    ((addLeafGraph G w₀).adjMatrix ℤ).charpoly =
      Polynomial.X * (G.adjMatrix ℤ).charpoly -
        ((G.induce {w : W | w ≠ w₀}).adjMatrix ℤ).charpoly := by
  let S := {w : W | w ≠ w₀}
  let n := Fintype.card S
  let eS : Fin n ≃ S := (Fintype.equivFin S).symm
  let eW : Fin (n + 1) ≃ W := graphExt_addLeafVertexEquiv w₀ eS
  let eOpt : Fin (n + 2) ≃ Option W := graphExt_addLeafOptionEquiv eW
  -- Reindex `charmatrix` along `eOpt`
  let M : Matrix (Fin (n + 2)) (Fin (n + 2)) ℤ[X] :=
    (((addLeafGraph G w₀).adjMatrix ℤ).submatrix eOpt eOpt).charmatrix
  have hchar_lhs : ((addLeafGraph G w₀).adjMatrix ℤ).charpoly = M.det := by
    rw [← Matrix.charpoly_reindex eOpt.symm ((addLeafGraph G w₀).adjMatrix ℤ)]
    rfl
  -- Compute row 0 of M: M 0 0 = X, M 0 1 = -1, M 0 j = 0 for j ≥ 2
  have hM_apply : ∀ a b : Fin (n + 2),
      M a b = (if a = b then Polynomial.X else 0) -
        Polynomial.C (if (addLeafGraph G w₀).Adj (eOpt a) (eOpt b) then (1 : ℤ) else 0) := by
    intro a b
    simp only [M, Matrix.charmatrix, Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply]
    rfl
  have hM00 : M 0 0 = Polynomial.X := by
    rw [hM_apply]; simp [eOpt, graphExt_addLeafOptionEquiv, addLeafGraph]
  have he1 : eOpt (Fin.succ 0) = some w₀ := by
    -- Unfold `eOpt` at `Fin.succ 0` using `Fin.cases_succ`.
    change Fin.cases none (fun i => some (eW i)) (Fin.succ 0) = some w₀
    rw [Fin.cases_succ]; rfl
  have he0 : eOpt 0 = none := rfl
  have hM01 : M 0 (Fin.succ 0) = -1 := by
    rw [hM_apply, he0, he1]; simp [addLeafGraph]
  have hM0_gt : ∀ j : Fin (n + 1), j ≠ 0 → M 0 j.succ = 0 := by
    intro j hj
    obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.mpr hj
    have hne : (eS k).val ≠ w₀ := (eS k).property
    have hne0 : (0 : Fin (n + 2)) ≠ k.succ.succ := (Fin.succ_ne_zero _).symm
    rw [hM_apply]
    simp [hne0, eOpt, eW, graphExt_addLeafOptionEquiv, graphExt_addLeafVertexEquiv,
      addLeafGraph, hne]
  have hM10 : M (Fin.succ 0) 0 = -1 := by
    rw [hM_apply, he0, he1]; simp [addLeafGraph]
  have hM_gt0 : ∀ i : Fin (n + 1), i ≠ 0 → M i.succ 0 = 0 := by
    intro i hi
    obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.mpr hi
    have hne : (eS k).val ≠ w₀ := (eS k).property
    have hne0 : k.succ.succ ≠ (0 : Fin (n + 2)) := Fin.succ_ne_zero _
    rw [hM_apply]
    simp [hne0, eOpt, eW, graphExt_addLeafOptionEquiv, graphExt_addLeafVertexEquiv,
      addLeafGraph, hne]
  -- Expand det M along row 0
  rw [hchar_lhs, Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  have hsum_rest :
      ∑ j : Fin (n + 1), (-1 : ℤ[X]) ^ (j.succ : ℕ) * M 0 j.succ *
        (M.submatrix Fin.succ j.succ.succAbove).det =
      (-1 : ℤ[X]) ^ (1 : ℕ) * M 0 (Fin.succ 0) *
        (M.submatrix Fin.succ (Fin.succ 0).succAbove).det := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro j _ hj
      rw [hM0_gt j hj]; ring
    · simp
  rw [hsum_rest, hM00, hM01]
  -- Identify first minor with charpoly G
  have hminor1 : (M.submatrix Fin.succ (0 : Fin (n + 2)).succAbove).det =
      (G.adjMatrix ℤ).charpoly := by
    rw [← Matrix.charpoly_reindex eW.symm (G.adjMatrix ℤ)]
    congr 1
    ext i j
    rw [Matrix.submatrix_apply, Fin.succAbove_zero, hM_apply]
    simp only [Matrix.charmatrix, Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
      eOpt, graphExt_addLeafOptionEquiv, Fin.succ_inj]
    rfl
  -- Expand second minor along column 0
  let N : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ[X] :=
    M.submatrix Fin.succ (Fin.succ 0).succAbove
  have hN00 : N 0 0 = -1 := by
    simpa [N, Fin.succAbove_ne_zero_zero] using hM10
  have hN_gt0 : ∀ i : Fin n, N i.succ 0 = 0 := by
    intro i
    simpa [N, Fin.succAbove_ne_zero_zero] using hM_gt0 i.succ (Fin.succ_ne_zero i)
  have hdetN : N.det = -((G.induce S).adjMatrix ℤ).charpoly := by
    rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
    have hsumN : ∑ i : Fin n, (-1 : ℤ[X]) ^ (i.succ : ℕ) * N i.succ 0 *
        (N.submatrix i.succ.succAbove Fin.succ).det = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [hN_gt0 i]; ring
    rw [hsumN, add_zero, hN00]
    have hminor2 : (N.submatrix (0 : Fin (n + 1)).succAbove Fin.succ).det =
        ((G.induce S).adjMatrix ℤ).charpoly := by
      rw [← Matrix.charpoly_reindex eS.symm ((G.induce S).adjMatrix ℤ)]
      congr 1
      ext i j
      have hsucc1 : (Fin.succ (0 : Fin (n + 1))).succAbove j.succ = j.succ.succ := by
        rw [Fin.succAbove_of_le_castSucc]
        simp [Fin.le_def]
      rw [Matrix.submatrix_apply, Fin.succAbove_zero]
      dsimp only [N]
      rw [Matrix.submatrix_apply, hsucc1, hM_apply]
      simp only [Matrix.charmatrix, Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
        eOpt, eW, graphExt_addLeafOptionEquiv, graphExt_addLeafVertexEquiv, Fin.succ_inj]
      rfl
    rw [hminor2]; simp
  rw [hminor1]
  -- Simplify `(-1)^0` and expose `N.det` so `rw [hdetN]` applies.
  change (1 : ℤ[X]) * Polynomial.X * (G.adjMatrix ℤ).charpoly +
      (-1 : ℤ[X]) ^ 1 * (-1 : ℤ[X]) * N.det = _
  rw [hdetN]; ring

/-- Base step of the recurrence of Lemma 10.1.1(2):
`extendCharpoly Γ v 1 = X * extendCharpoly Γ v 0 - deletedCharpoly Γ v`. -/
theorem extendCharpoly_one {V : Type*} [Fintype V] [DecidableEq V] (Γ : SimpleGraph V)
    [DecidableRel Γ.Adj] (v : V) :
    extendCharpoly Γ v 1 =
      Polynomial.X * extendCharpoly Γ v 0 - deletedCharpoly Γ v := by
  let e1 : extendGraph Γ v 1 ≃g addLeafGraph Γ v :=
    { toFun := fun x => match x with | .inl u => some u | .inr _ => none
      invFun := fun x => match x with | some u => .inl u | none => .inr 0
      left_inv := fun x => by
        cases x with
        | inl u => rfl
        | inr i => simp [Fin.eq_zero i]
      right_inv := fun x => by cases x <;> rfl
      map_rel_iff' := fun {x y} => by
        cases x with
        | inl u =>
          cases y with
          | inl w => rfl
          | inr j => simp [extendGraph, addLeafGraph, Fin.eq_zero j]
        | inr i =>
          cases y with
          | inl w => simp [extendGraph, addLeafGraph, Fin.eq_zero i]
          | inr j =>
            simp [extendGraph, addLeafGraph, Fin.eq_zero i, Fin.eq_zero j] }
  rw [extendCharpoly, extendAdjMatrix, charpoly_reindex_iso e1, charpoly_addLeafGraph,
    extendCharpoly, extendAdjMatrix, charpoly_reindex_iso (extendGraphZeroIso Γ v),
    deletedCharpoly]

/-- **Lemma 10.1.1(2).** The characteristic polynomials of the graphs `extendGraph Γ v m` satisfy
the recurrence `P_{m+2}(x) = x * P_{m+1}(x) - P_m(x)`. -/
theorem extendCharpoly_recurrence {V : Type*} [Fintype V] [DecidableEq V] (Γ : SimpleGraph V)
    [DecidableRel Γ.Adj] (v : V) (m : ℕ) :
    extendCharpoly Γ v (m + 2) =
      Polynomial.X * extendCharpoly Γ v (m + 1) - extendCharpoly Γ v m := by
  let last : V ⊕ Fin (m + 1) := .inr ⟨m, Nat.lt_succ_self m⟩
  let eAdd : extendGraph Γ v (m + 2) ≃g addLeafGraph (extendGraph Γ v (m + 1)) last :=
    { toFun := fun x =>
        match x with
        | .inl u => some (.inl u)
        | .inr i =>
          if hi : i.val < m + 1 then some (.inr ⟨i.val, hi⟩) else none
      invFun := fun x =>
        match x with
        | none => .inr ⟨m + 1, Nat.lt_succ_self (m + 1)⟩
        | some (.inl u) => .inl u
        | some (.inr i) => .inr i.castSucc
      left_inv := fun x => by
        cases x with
        | inl u => rfl
        | inr i =>
          by_cases hi : i.val < m + 1
          · simp [hi]
          · simp only [hi, ↓reduceDIte]
            congr 1; ext; dsimp; omega
      right_inv := fun x => by
        cases x with
        | none => simp
        | some y =>
          cases y with
          | inl u => rfl
          | inr i => simp [i.isLt]
      map_rel_iff' := fun {x y} => by
        cases x with
        | inl u =>
          cases y with
          | inl w => rfl
          | inr j =>
            -- Unfold `eAdd.toFun` on `.inl u` and `.inr j` to expose the `if` branch.
            change (addLeafGraph (extendGraph Γ v (m + 1)) last).Adj (some (.inl u))
              (if hj : j.val < m + 1 then some (.inr ⟨j.val, hj⟩) else none) ↔ _
            split_ifs with hj
            · simp [extendGraph, addLeafGraph]
            · simp only [extendGraph, addLeafGraph, last, reduceCtorEq, false_iff]
              rintro ⟨_, hj0⟩; omega
        | inr i =>
          cases y with
          | inl w =>
            -- Unfold `eAdd.toFun` on `.inr i` and `.inl w` to expose the `if` branch.
            change (addLeafGraph (extendGraph Γ v (m + 1)) last).Adj
              (if hi : i.val < m + 1 then some (.inr ⟨i.val, hi⟩) else none) (some (.inl w)) ↔ _
            split_ifs with hi
            · simp [extendGraph, addLeafGraph]
            · simp only [extendGraph, addLeafGraph, last, reduceCtorEq, false_iff]
              rintro ⟨_, hi0⟩; omega
          | inr j =>
            -- Unfold `eAdd.toFun` on `.inr i` and `.inr j` to expose both `if` branches.
            change (addLeafGraph (extendGraph Γ v (m + 1)) last).Adj
              (if hi : i.val < m + 1 then some (.inr ⟨i.val, hi⟩) else none)
              (if hj : j.val < m + 1 then some (.inr ⟨j.val, hj⟩) else none) ↔ _
            split_ifs with hi hj
            · simp [extendGraph, addLeafGraph]
            · simp only [extendGraph, addLeafGraph, last, Sum.inr.injEq, Fin.ext_iff]
              omega
            · simp only [extendGraph, addLeafGraph, last, Sum.inr.injEq, Fin.ext_iff]
              omega
            · simp only [extendGraph, addLeafGraph, false_iff]
              have := i.isLt; have := j.isLt; omega }
  let eDel : (extendGraph Γ v (m + 1)).induce {x | x ≠ last} ≃g extendGraph Γ v m :=
    { toFun := fun x =>
        match hx : x.val with
        | .inl u => .inl u
        | .inr i =>
          .inr ⟨i.val, by
            have hne : x.val ≠ last := x.property
            rw [hx] at hne
            have : i.val ≠ m := fun h => hne (by simp [last, Fin.ext_iff, h])
            omega⟩
      invFun := fun y =>
        match y with
        | .inl u => ⟨.inl u, by simp [last]⟩
        | .inr i =>
          ⟨.inr i.castSucc, by
            simp only [Set.mem_ofPred_eq, ne_eq, last, Sum.inr.injEq, Fin.ext_iff,
              Fin.val_castSucc]; omega⟩
      left_inv := fun x => by
        rcases x with ⟨x, hx⟩
        cases x with
        | inl u => rfl
        | inr i => ext; rfl
      right_inv := fun y => by
        cases y with
        | inl u => rfl
        | inr i => rfl
      map_rel_iff' := fun {x y} => by
        rcases x with ⟨x, hx⟩
        rcases y with ⟨y, hy⟩
        cases x <;> cases y <;> simp [extendGraph] }
  rw [extendCharpoly, extendAdjMatrix, charpoly_reindex_iso eAdd, charpoly_addLeafGraph,
    charpoly_reindex_iso eDel]
  rfl

/-- The polynomial `recipLift N P = ∑ j ≤ N, c_j * t ^ (N - j) * (t ^ 2 + 1) ^ j`, where
`c_j = P.coeff j`. It satisfies `(recipLift N P)(t) = t ^ N * P(t + t⁻¹)` whenever
`P.natDegree ≤ N` (`aeval_recipLift`). -/
noncomputable def recipLift (N : ℕ) (P : ℤ[X]) : ℤ[X] :=
  ∑ j ∈ Finset.range (N + 1),
    Polynomial.C (P.coeff j) * Polynomial.X ^ (N - j) * (Polynomial.X ^ 2 + 1) ^ j

/-- The reversal of `A` relative to degree `D`: `polyRev D A = ∑ j ≤ D, a_j * X ^ (D - j)`. It
satisfies `(polyRev D A)(t) = t ^ D * A(t⁻¹)` whenever `A.natDegree ≤ D` (`aeval_polyRev`), and
in that case it equals Mathlib's `Polynomial.reflect D A` (`polyRev_eq_reflect`). -/
noncomputable def polyRev (D : ℕ) (A : ℤ[X]) : ℤ[X] :=
  ∑ j ∈ Finset.range (D + 1), Polynomial.C (A.coeff j) * Polynomial.X ^ (D - j)

lemma polyRev_def (D : ℕ) (A : ℤ[X]) :
    polyRev D A =
      ∑ j ∈ Finset.range (D + 1), Polynomial.C (A.coeff j) * Polynomial.X ^ (D - j) := by
  rfl

lemma polyRev_zero (D : ℕ) : polyRev D 0 = 0 := by
  simp [polyRev]

/-- The coefficients of `polyRev D A`. -/
lemma coeff_polyRev {D : ℕ} {A : ℤ[X]} (k : ℕ) :
    (polyRev D A).coeff k = if k ≤ D then A.coeff (D - k) else 0 := by
  rw [polyRev_def, ← Polynomial.lcoeff_apply, map_sum]; simp only [Polynomial.lcoeff_apply]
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

/-- For `A` of degree at most `D`, `polyRev D A` is Mathlib's `Polynomial.reflect D A`. In general
they differ: `polyRev D A` discards the coefficients of `A` above degree `D`, so that
`natDegree_polyRev_le` holds without a hypothesis on `A`. -/
lemma polyRev_eq_reflect {D : ℕ} {A : ℤ[X]} (hdeg : A.natDegree ≤ D) :
    polyRev D A = A.reflect D := by
  ext k
  rw [coeff_polyRev, Polynomial.coeff_reflect]
  split_ifs with hk
  · rw [Polynomial.revAt_le hk]
  · rw [Polynomial.revAt_eq_self_of_lt (by omega),
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]

/-- The `ℓ¹` norm `∑ j, |a_j|` of `A = ∑ j, a_j * X ^ j` in `ℤ[X]`, as a natural number. -/
def polyL1Norm (A : ℤ[X]) : ℕ :=
  ∑ j ∈ A.support, (A.coeff j).natAbs

lemma polyL1Norm_def (A : ℤ[X]) : polyL1Norm A = ∑ j ∈ A.support, (A.coeff j).natAbs := by rfl

lemma aeval_recipLift {K : Type*} [Field K] [Algebra ℤ K] {N : ℕ} {P : ℤ[X]}
    (hdeg : P.natDegree ≤ N) {t : K} (ht : t ≠ 0) :
    Polynomial.aeval t (recipLift N P) = t ^ N * Polynomial.aeval (t + t⁻¹) P := by
  rw [recipLift, map_sum, Polynomial.aeval_eq_sum_range' (n := N + 1) (Nat.lt_succ_of_le hdeg),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have h1 : t ^ 2 + 1 = t * (t + t⁻¹) := by field_simp
  simp only [map_mul, map_pow, map_add, map_one, Polynomial.aeval_C, Polynomial.aeval_X, h1,
    mul_pow, Algebra.smul_def]
  have hpow : t ^ (N - j) * t ^ j = t ^ N := by rw [← pow_add, Nat.sub_add_cancel hjN]
  calc
    algebraMap ℤ K (P.coeff j) * t ^ (N - j) * (t ^ j * (t + t⁻¹) ^ j)
        = algebraMap ℤ K (P.coeff j) * (t ^ (N - j) * t ^ j) * (t + t⁻¹) ^ j := by ring
    _ = algebraMap ℤ K (P.coeff j) * t ^ N * (t + t⁻¹) ^ j := by rw [hpow]
    _ = t ^ N * (algebraMap ℤ K (P.coeff j) * (t + t⁻¹) ^ j) := by ring

lemma aeval_polyRev {K : Type*} [Field K] [Algebra ℤ K] {D : ℕ} {A : ℤ[X]}
    (hdeg : A.natDegree ≤ D) {t : K} (ht : t ≠ 0) :
    Polynomial.aeval t (polyRev D A) = t ^ D * Polynomial.aeval t⁻¹ A := by
  rw [polyRev, map_sum, Polynomial.aeval_eq_sum_range' (n := D + 1) (Nat.lt_succ_of_le hdeg),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjD : j ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, Algebra.smul_def]
  have hpow : t ^ (D - j) = t ^ D * (t⁻¹) ^ j := by
    rw [inv_pow, ← div_eq_mul_inv, eq_div_iff (pow_ne_zero j ht), ← pow_add, Nat.sub_add_cancel hjD]
  rw [hpow]; ring

lemma natDegree_recipLift_le (N : ℕ) (P : ℤ[X]) : (recipLift N P).natDegree ≤ 2 * N := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
  have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have h1 : ((Polynomial.X ^ 2 + 1 : ℤ[X]) ^ j).natDegree ≤ 2 * j := by
    calc ((Polynomial.X ^ 2 + 1 : ℤ[X]) ^ j).natDegree
        ≤ j * (Polynomial.X ^ 2 + 1 : ℤ[X]).natDegree := Polynomial.natDegree_pow_le
      _ ≤ j * 2 := by
        gcongr
        exact (Polynomial.natDegree_add_le (Polynomial.X ^ 2 : ℤ[X]) 1).trans (by
          simp [Polynomial.natDegree_pow, Polynomial.natDegree_X])
      _ = 2 * j := by ring
  calc (Polynomial.C (P.coeff j) * Polynomial.X ^ (N - j) * (Polynomial.X ^ 2 + 1) ^ j).natDegree
      ≤ (Polynomial.C (P.coeff j) * Polynomial.X ^ (N - j)).natDegree +
          ((Polynomial.X ^ 2 + 1 : ℤ[X]) ^ j).natDegree := Polynomial.natDegree_mul_le
    _ ≤ ((Polynomial.C (P.coeff j)).natDegree + (Polynomial.X ^ (N - j) : ℤ[X]).natDegree) +
          2 * j := by gcongr; exact Polynomial.natDegree_mul_le
    _ ≤ (0 + (N - j)) + 2 * j := by simp
    _ ≤ 2 * N := by omega

lemma natDegree_polyRev_le (D : ℕ) (A : ℤ[X]) : (polyRev D A).natDegree ≤ D := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
  have hjD : j ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  calc (Polynomial.C (A.coeff j) * Polynomial.X ^ (D - j)).natDegree
      ≤ (Polynomial.C (A.coeff j)).natDegree + (Polynomial.X ^ (D - j) : ℤ[X]).natDegree :=
        Polynomial.natDegree_mul_le
    _ ≤ 0 + (D - j) := by simp
    _ ≤ D := by omega

/-- Two integer polynomials that agree at every nonzero rational are equal. -/
lemma intPoly_eq_of_aeval_rat_eq {P Q : ℤ[X]}
    (h : ∀ t : ℚ, t ≠ 0 → Polynomial.aeval t P = Polynomial.aeval t Q) : P = Q := by
  apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
  by_contra hne
  have hsub : P.map (Int.castRingHom ℚ) - Q.map (Int.castRingHom ℚ) ≠ 0 := sub_ne_zero.mpr hne
  have hinf : ({t : ℚ | t ≠ 0} : Set ℚ).Infinite := by
    convert Set.infinite_univ.sdiff (Set.finite_singleton (0 : ℚ)) using 1
    ext x; simp
  have hroots : ∀ t ∈ ({t : ℚ | t ≠ 0} : Set ℚ),
      t ∈ (P.map (Int.castRingHom ℚ) - Q.map (Int.castRingHom ℚ)).roots.toFinset := by
    intro t ht
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hsub, Polynomial.IsRoot.def,
      Polynomial.eval_sub]
    have ht' := h t ht
    simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, sub_eq_zero] using ht'
  exact hinf ((Finset.finite_toSet _).subset hroots)

/-- `recipLift N P` is self-reciprocal of degree `2 * N`. -/
lemma polyRev_recipLift {N : ℕ} {P : ℤ[X]} (hdeg : P.natDegree ≤ N) :
    polyRev (2 * N) (recipLift N P) = recipLift N P := by
  apply intPoly_eq_of_aeval_rat_eq
  intro t ht
  rw [aeval_polyRev (natDegree_recipLift_le N P) ht,
    aeval_recipLift hdeg (inv_ne_zero ht), aeval_recipLift hdeg ht, inv_inv, add_comm]
  have hpow : t ^ (2 * N) * (t⁻¹) ^ N = t ^ N := by
    rw [two_mul, pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ ht, one_pow, mul_one]
  calc
    t ^ (2 * N) * ((t⁻¹) ^ N * Polynomial.aeval (t + t⁻¹) P)
        = (t ^ (2 * N) * (t⁻¹) ^ N) * Polynomial.aeval (t + t⁻¹) P := by ring
    _ = t ^ N * Polynomial.aeval (t + t⁻¹) P := by rw [hpow]

/-- The polynomial `t ^ (|V| + m) * P_n(t + t⁻¹) ∈ ℤ[t]`, where `P_n = extendCharpoly Γ v m`. This
is the paper's Laurent polynomial `F_n(t) = P_n(t + t⁻¹)` with denominators cleared. -/
noncomputable def extendRecipPoly {V : Type*} [Fintype V] [DecidableEq V] (Γ : SimpleGraph V)
    [DecidableRel Γ.Adj] (v : V) (m : ℕ) : ℤ[X] :=
  recipLift (Fintype.card V + m) (extendCharpoly Γ v m)

lemma extendRecipPoly_def {V : Type*} [Fintype V] [DecidableEq V] (Γ : SimpleGraph V)
    [DecidableRel Γ.Adj] (v : V) (m : ℕ) :
    extendRecipPoly Γ v m = recipLift (Fintype.card V + m) (extendCharpoly Γ v m) := by rfl

/-- The fixed polynomial `A(t) ∈ ℤ[t]` of Lemma 10.1.1(3), with denominators cleared:
`A(t) = F_0(t) - t ^ (|V| - 1) * Q(t + t⁻¹)`, where `F_0 = extendRecipPoly Γ v 0` and
`Q = deletedCharpoly Γ v`. It has degree at most `2 * |V|` and controls every `F_m` through
`extendRecipPoly_formula`. -/
noncomputable def graphPolyA {V : Type*} [Fintype V] [DecidableEq V] (Γ : SimpleGraph V)
    [DecidableRel Γ.Adj] (v : V) : ℤ[X] :=
  extendRecipPoly Γ v 0 - recipLift (Fintype.card V - 1) (deletedCharpoly Γ v)

lemma graphPolyA_def {V : Type*} [Fintype V] [DecidableEq V] (Γ : SimpleGraph V)
    [DecidableRel Γ.Adj] (v : V) :
    graphPolyA Γ v =
      extendRecipPoly Γ v 0 - recipLift (Fintype.card V - 1) (deletedCharpoly Γ v) := by rfl

lemma deletedCharpoly_natDegree {V : Type*} [Fintype V] [DecidableEq V] (Γ : SimpleGraph V)
    [DecidableRel Γ.Adj] (v : V) :
    (deletedCharpoly Γ v).natDegree = Fintype.card V - 1 := by
  rw [deletedCharpoly, Matrix.charpoly_natDegree_eq_dim]
  have h1 : Fintype.card {u : V // u = v} = 1 := by
    rw [Fintype.card_eq_one_iff]
    exact ⟨⟨v, rfl⟩, fun ⟨u, hu⟩ => Subtype.ext hu⟩
  have h2 := Fintype.card_subtype_compl (fun u : V => u = v)
  have h3 : Fintype.card {u : V | u ≠ v} = Fintype.card {u : V // ¬ u = v} := rfl
  rw [h3, h2, h1]

lemma natDegree_graphPolyA_le {V : Type*} [Fintype V] [DecidableEq V] (Γ : SimpleGraph V)
    [DecidableRel Γ.Adj] (v : V) :
    (graphPolyA Γ v).natDegree ≤ 2 * Fintype.card V := by
  refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · simpa [extendRecipPoly] using natDegree_recipLift_le (Fintype.card V) (extendCharpoly Γ v 0)
  · exact (natDegree_recipLift_le (Fintype.card V - 1) (deletedCharpoly Γ v)).trans (by omega)

/-- **Lemma 10.1.1(3).** With `F_m = extendRecipPoly Γ v m` and `A = graphPolyA Γ v`,
`(X ^ 2 - 1) * F_m = X ^ (2 * m + 2) * A - polyRev (2 * |V|) A` for every `m`. This is the
paper's identity `F_n(t) * (t - t⁻¹) = t ^ n * A(t) - t ^ (-n) * A(t⁻¹)` with denominators
cleared. -/
theorem extendRecipPoly_formula {V : Type*} [Fintype V] [DecidableEq V] (Γ : SimpleGraph V)
    [DecidableRel Γ.Adj] (v : V) (m : ℕ) :
    (Polynomial.X ^ 2 - 1) * extendRecipPoly Γ v m =
      Polynomial.X ^ (2 * m + 2) * graphPolyA Γ v -
        polyRev (2 * Fintype.card V) (graphPolyA Γ v) := by
  have hd_pos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  have hArev : polyRev (2 * Fintype.card V) (graphPolyA Γ v) =
      extendRecipPoly Γ v 0 - Polynomial.X ^ 2 * recipLift (Fintype.card V - 1)
        (deletedCharpoly Γ v) := by
    apply intPoly_eq_of_aeval_rat_eq
    intro t ht
    rw [aeval_polyRev (natDegree_graphPolyA_le Γ v) ht, graphPolyA, map_sub, map_sub, map_mul,
      map_pow, Polynomial.aeval_X, extendRecipPoly, Nat.add_zero,
      aeval_recipLift (by rw [extendCharpoly_natDegree]; omega) (inv_ne_zero ht),
      aeval_recipLift (by rw [deletedCharpoly_natDegree]) (inv_ne_zero ht),
      aeval_recipLift (by rw [extendCharpoly_natDegree]; omega) ht,
      aeval_recipLift (by rw [deletedCharpoly_natDegree]) ht]
    simp only [inv_inv, add_comm (t⁻¹) t]
    have hp1 : t ^ (2 * Fintype.card V) * (t⁻¹) ^ Fintype.card V = t ^ Fintype.card V := by
      rw [two_mul, pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ ht, one_pow, mul_one]
    have hp2 : t ^ (2 * Fintype.card V) * (t⁻¹) ^ (Fintype.card V - 1) =
        t ^ 2 * t ^ (Fintype.card V - 1) := by
      have hexp : 2 * Fintype.card V = (2 + (Fintype.card V - 1)) + (Fintype.card V - 1) := by
        omega
      rw [hexp, pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ ht, one_pow, mul_one, pow_add]
    rw [mul_sub, ← mul_assoc, hp1, ← mul_assoc, hp2]; ring
  have hrec : ∀ k : ℕ,
      extendRecipPoly Γ v (k + 2) =
        (Polynomial.X ^ 2 + 1) * extendRecipPoly Γ v (k + 1) -
          Polynomial.X ^ 2 * extendRecipPoly Γ v k := by
    intro k
    apply intPoly_eq_of_aeval_rat_eq
    intro t ht
    simp only [extendRecipPoly, map_sub, map_mul, map_add, map_pow, map_one, Polynomial.aeval_X]
    rw [aeval_recipLift (by rw [extendCharpoly_natDegree]) ht,
      aeval_recipLift (by rw [extendCharpoly_natDegree]) ht,
      aeval_recipLift (by rw [extendCharpoly_natDegree]) ht,
      extendCharpoly_recurrence]
    simp only [map_sub, map_mul, Polynomial.aeval_X]
    have h1 : t ^ (Fintype.card V + (k + 2)) = t ^ (Fintype.card V + k) * t ^ 2 := by
      rw [← pow_add]; congr 1
    have h2 : t ^ (Fintype.card V + (k + 1)) = t ^ (Fintype.card V + k) * t := by
      rw [← pow_succ, Nat.add_assoc]
    rw [h1, h2]
    field_simp
  have h1 : extendRecipPoly Γ v 1 =
      (Polynomial.X ^ 2 + 1) * extendRecipPoly Γ v 0 -
        Polynomial.X ^ 2 * recipLift (Fintype.card V - 1) (deletedCharpoly Γ v) := by
    apply intPoly_eq_of_aeval_rat_eq
    intro t ht
    simp only [extendRecipPoly, map_sub, map_mul, map_add, map_pow, map_one, Polynomial.aeval_X]
    rw [aeval_recipLift (by rw [extendCharpoly_natDegree]) ht,
      aeval_recipLift (by rw [extendCharpoly_natDegree]) ht,
      aeval_recipLift (by rw [deletedCharpoly_natDegree]) ht,
      extendCharpoly_one]
    simp only [map_sub, map_mul, Polynomial.aeval_X]
    have hp1 : t ^ (Fintype.card V + 1) = t ^ (Fintype.card V - 1) * t ^ 2 := by
      rw [← pow_add]; congr 1; omega
    have hp0 : t ^ (Fintype.card V + 0) = t ^ (Fintype.card V - 1) * t := by
      rw [← pow_succ]; congr 1; omega
    rw [hp1, hp0]
    field_simp
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    match m with
    | 0 =>
      rw [hArev, graphPolyA]; ring
    | 1 =>
      rw [h1, hArev, graphPolyA]; ring
    | k + 2 =>
      have ih1 := ih (k + 1) (by omega)
      have ih0 := ih k (by omega)
      rw [hrec k]
      have hmul : (Polynomial.X ^ 2 - 1) *
          ((Polynomial.X ^ 2 + 1) * extendRecipPoly Γ v (k + 1) -
            Polynomial.X ^ 2 * extendRecipPoly Γ v k) =
          (Polynomial.X ^ 2 + 1) * ((Polynomial.X ^ 2 - 1) * extendRecipPoly Γ v (k + 1)) -
            Polynomial.X ^ 2 * ((Polynomial.X ^ 2 - 1) * extendRecipPoly Γ v k) := by ring
      rw [hmul, ih1, ih0]
      have hpow1 : 2 * (k + 1) + 2 = 2 * k + 4 := by omega
      have hpow2 : 2 * (k + 2) + 2 = 2 * k + 6 := by omega
      rw [hpow1, hpow2]
      ring

/-! ### Lemma 10.1.2(1)-(3): interlacing and bounds on the eigenvalues -/

/-- **Lemma 10.1.2(1).** Cauchy interlacing: writing `μ_i` for the eigenvalues of
`extendGraph Γ v m` and `λ_i` for those of `extendGraph Γ v (m + 1)`, both indexed by
`adjEigenvalues`, we have `λ_{i+1} ≤ μ_i ≤ λ_i` for every `i`. -/
theorem extendGraph_interlacing {V : Type*} [Fintype V] [DecidableEq V] (Γ : SimpleGraph V)
    [DecidableRel Γ.Adj] (v : V) (m : ℕ) (i : Fin (Fintype.card (V ⊕ Fin m))) :
    (extendGraph Γ v (m + 1)).adjEigenvalues
        ⟨i.val + 1, by
          have hi := i.isLt
          simp only [Fintype.card_sum, Fintype.card_fin] at hi ⊢; omega⟩ ≤
      (extendGraph Γ v m).adjEigenvalues i ∧
    (extendGraph Γ v m).adjEigenvalues i ≤
      (extendGraph Γ v (m + 1)).adjEigenvalues
        ⟨i.val, by
          have hi := i.isLt
          simp only [Fintype.card_sum, Fintype.card_fin] at hi ⊢; omega⟩ := by
  have hle := (extendGraphEmb Γ v m).adjEigenvalues_le i
  have hge := (extendGraphEmb Γ v m).le_adjEigenvalues i
  refine ⟨?_, ?_⟩
  · convert hge using 2
    ext; simp only [Fin.val_cast, Fin.val_addNat, Fintype.card_sum, Fintype.card_fin]; omega
  · convert hle using 2
    ext; rfl

/-- Every eigenvalue of the path graph `pathGraph m` lies in the open interval `(-2, 2)`. -/
lemma abs_adjEigenvalues_pathGraph_lt_two (m : ℕ) (i : Fin (Fintype.card (Fin m))) :
    |(pathGraph m).adjEigenvalues i| < 2 := by
  have h1 : (pathGraph m).adjEigenvalues i = pathAdjEigenvalue m (i.cast (Fintype.card_fin m)) := by
    simpa using adjEigenvalues_pathGraph_eq_pathAdjEigenvalue m (i.cast (Fintype.card_fin m))
  rw [h1, pathAdjEigenvalue_def]
  set θ : ℝ := (((i.cast (Fintype.card_fin m)).val : ℝ) + 1) * Real.pi / ((m : ℝ) + 1)
  have hi_pos : 0 < θ := by dsimp [θ]; positivity
  have hi_lt : θ < Real.pi := by
    dsimp [θ]
    rw [div_lt_iff₀ (by positivity)]
    have hlt : ((i.cast (Fintype.card_fin m)).val : ℝ) + 1 < (m : ℝ) + 1 := by
      have : i.val < m := by simpa using i.isLt
      exact_mod_cast Nat.succ_lt_succ this
    have hlt' : (i.val : ℝ) + 1 < (m : ℝ) + 1 := by simpa using hlt
    nlinarith [Real.pi_pos]
  have hcos_lt : |Real.cos θ| < 1 := by
    rw [abs_lt]
    have hlo : Real.cos Real.pi < Real.cos θ :=
      Real.strictAntiOn_cos ⟨hi_pos.le, hi_lt.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hi_lt
    have hhi : Real.cos θ < Real.cos 0 :=
      Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hi_pos.le, hi_lt.le⟩ hi_pos
    rw [Real.cos_pi] at hlo
    rw [Real.cos_zero] at hhi
    exact ⟨hlo, hhi⟩
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

/-- **Lemma 10.1.2(2).** For every `m`, at most `2 * |V|` eigenvalues `λ` of `extendGraph Γ v m`
(counted with multiplicity) satisfy `|λ| > 2`. The paper only asserts that the number is
bounded. -/
theorem card_eigenvalues_abs_gt_two_le {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (v : V) (m : ℕ) :
    (Finset.univ.filter (fun i : Fin (Fintype.card (V ⊕ Fin m)) =>
      2 < |(extendGraph Γ v m).adjEigenvalues i|)).card ≤ 2 * Fintype.card V := by
  set d := Fintype.card V
  set N := Fintype.card (V ⊕ Fin m)
  have hN : N = d + m := by simp [N, d, Fintype.card_sum]
  have hsubset : Finset.univ.filter (fun i : Fin N =>
      2 < |(extendGraph Γ v m).adjEigenvalues i|) ⊆
      Finset.univ.filter (fun i : Fin N => i.val < d ∨ m ≤ i.val) := by
    intro i hi
    rw [Finset.mem_filter] at hi ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    by_contra hmid
    push Not at hmid
    obtain ⟨hdi, him⟩ := hmid
    -- Since d ≤ i.val < m:
    -- Upper bound: i.val = (i.val - d) + d, so λ_i ≤ μ_{i.val - d} < 2
    have hupper : (extendGraph Γ v m).adjEigenvalues i < 2 := by
      let j : Fin (Fintype.card (Fin m)) := ⟨i.val - d, by rw [Fintype.card_fin]; omega⟩
      have hge := (pathGraphEmbExtendGraph Γ v m).le_adjEigenvalues j
      have hlt : (pathGraph m).adjEigenvalues j < 2 :=
        (abs_lt.mp (abs_adjEigenvalues_pathGraph_lt_two m j)).right
      have hge' : (extendGraph Γ v m).adjEigenvalues i ≤ (pathGraph m).adjEigenvalues j := by
        convert hge using 2
        ext
        simp only [j, Fin.val_cast, Fin.val_addNat, Fintype.card_sum, Fintype.card_fin]
        omega
      linarith
    -- Lower bound: i.val < m, so -2 < μ_{i.val} ≤ λ_i
    have hlower : -2 < (extendGraph Γ v m).adjEigenvalues i := by
      let j : Fin (Fintype.card (Fin m)) := ⟨i.val, by rw [Fintype.card_fin]; omega⟩
      have hle := (pathGraphEmbExtendGraph Γ v m).adjEigenvalues_le j
      have hgt : -2 < (pathGraph m).adjEigenvalues j :=
        (abs_lt.mp (abs_adjEigenvalues_pathGraph_lt_two m j)).left
      have hle' : (pathGraph m).adjEigenvalues j ≤ (extendGraph Γ v m).adjEigenvalues i := by
        convert hle using 2
        ext; rfl
      linarith
    exact not_lt_of_ge (abs_le.mpr ⟨hlower.le, hupper.le⟩) hi.right
  calc
    (Finset.univ.filter (fun i : Fin N => 2 < |(extendGraph Γ v m).adjEigenvalues i|)).card
        ≤ (Finset.univ.filter (fun i : Fin N => i.val < d ∨ m ≤ i.val)).card :=
      Finset.card_le_card hsubset
    _ ≤ (Finset.univ.filter (fun i : Fin N => i.val < d)).card +
        (Finset.univ.filter (fun i : Fin N => m ≤ i.val)).card := by
      rw [Finset.filter_or]
      exact Finset.card_union_le _ _
    _ ≤ d + d := by
      have hc1 : (Finset.univ.filter (fun i : Fin N => i.val < d)).card ≤ d := by
        calc (Finset.univ.filter (fun i : Fin N => i.val < d)).card
            = ((Finset.univ.filter (fun i : Fin N => i.val < d)).image Fin.val).card :=
              (Finset.card_image_of_injective _ Fin.val_injective).symm
          _ ≤ (Finset.range d).card := Finset.card_le_card (by
              intro x hx
              rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
              exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).right)
          _ = d := Finset.card_range d
      have hc2 : (Finset.univ.filter (fun i : Fin N => m ≤ i.val)).card ≤ d := by
        calc (Finset.univ.filter (fun i : Fin N => m ≤ i.val)).card
            = ((Finset.univ.filter (fun i : Fin N => m ≤ i.val)).image
                (fun i : Fin N => i.val - m)).card :=
              (Finset.card_image_of_injOn (fun a ha b hb hab => by
                have ha' := (Finset.mem_filter.mp ha).right
                have hb' := (Finset.mem_filter.mp hb).right
                ext; omega)).symm
          _ ≤ (Finset.range d).card := Finset.card_le_card (by
              intro x hx
              rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
              have hi' := (Finset.mem_filter.mp hi).right
              exact Finset.mem_range.mpr (by omega))
          _ = d := Finset.card_range d
      exact Nat.add_le_add hc1 hc2
    _ = 2 * d := by ring

/-- For connected `Γ`, the spectral radius of `extendGraph Γ v m` is strictly increasing in
`m`. -/
theorem adjSpectralRadius_extendGraph_strictMono {V : Type*} [Fintype V] [DecidableEq V]
    {Γ : SimpleGraph V} [DecidableRel Γ.Adj] (hΓ : Γ.Connected) (v : V) :
    StrictMono (fun m => (extendGraph Γ v m).adjSpectralRadius) := by
  refine strictMono_nat_of_lt_succ fun m => ?_
  have : Nonempty (V ⊕ Fin m) := ⟨.inl v⟩
  have hconn := connected_extendGraph hΓ v (m + 1)
  have hnot_bij : ¬ (Function.Bijective (extendGraphEmb Γ v m).toHom ∧
      ∀ u w, (extendGraph Γ v m).Adj u w ↔
        (extendGraph Γ v (m + 1)).Adj ((extendGraphEmb Γ v m).toHom u)
          ((extendGraphEmb Γ v m).toHom w)) := by
    rintro ⟨hbij, _⟩
    have hcard := Fintype.card_of_bijective hbij
    simp [Fintype.card_sum] at hcard
  exact hconn.adjSpectralRadius_lt_of_hom_injective_of_not_iso
    (extendGraphEmb Γ v m).toHom (extendGraphEmb Γ v m).injective hnot_bij

/-- **Lemma 10.1.2(3).** The largest eigenvalue of `extendGraph Γ v m` is bounded independently
of `m`: its spectral radius is at most `|V| + 2`, because the spectral radius is at most the
maximum degree. -/
theorem adjSpectralRadius_extendGraph_le {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (v : V) (m : ℕ) :
    (extendGraph Γ v m).adjSpectralRadius ≤ (Fintype.card V + 2 : ℝ) := by
  -- Every vertex has degree at most `|V| + 2`.
  have hdeg : ∀ x : V ⊕ Fin m, (extendGraph Γ v m).degree x ≤ Fintype.card V + 2 := by
    intro x
    cases x with
    | inl u =>
      have hsub : (extendGraph Γ v m).neighborFinset (.inl u) ⊆
          Finset.univ.image Sum.inl ∪ (if h : 0 < m then {Sum.inr ⟨0, h⟩} else ∅) := by
        intro y hy
        rw [SimpleGraph.mem_neighborFinset] at hy
        cases y with
        | inl w => exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ w))
        | inr j =>
          rcases hy with ⟨_, hj0⟩
          have hm : 0 < m := Nat.pos_of_ne_zero (by intro h; subst h; exact Fin.elim0 j)
          refine Finset.mem_union_right _ ?_
          simp only [hm, ↓reduceDIte, Finset.mem_singleton, Sum.inr.injEq, Fin.ext_iff]
          exact hj0
      calc (extendGraph Γ v m).degree (.inl u)
          = ((extendGraph Γ v m).neighborFinset (.inl u)).card := rfl
        _ ≤ (Finset.univ.image (Sum.inl : V → V ⊕ Fin m)).card +
            (if h : 0 < m then ({Sum.inr ⟨0, h⟩} : Finset (V ⊕ Fin m)) else ∅).card :=
          (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        _ ≤ Fintype.card V + 1 := by
          rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ]
          split_ifs <;> simp
        _ ≤ Fintype.card V + 2 := by omega
    | inr i =>
      have hsub : (extendGraph Γ v m).neighborFinset (.inr i) ⊆
          {Sum.inl v} ∪
          (if h : i.val + 1 < m then {Sum.inr ⟨i.val + 1, h⟩} else ∅) ∪
          (if h : 0 < i.val then {Sum.inr ⟨i.val - 1, by omega⟩} else ∅) := by
        intro y hy
        rw [SimpleGraph.mem_neighborFinset] at hy
        cases y with
        | inl w =>
          rcases hy with ⟨rfl, _⟩
          exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton_self _))
        | inr j =>
          rcases hy with h1 | h2
          · have hj : i.val + 1 < m := by omega
            refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
            simp only [hj, ↓reduceDIte, Finset.mem_singleton, Sum.inr.injEq, Fin.ext_iff]
            omega
          · have hi : 0 < i.val := by omega
            refine Finset.mem_union_right _ ?_
            simp only [hi, ↓reduceDIte, Finset.mem_singleton, Sum.inr.injEq, Fin.ext_iff]
            omega
      have hcard : ((extendGraph Γ v m).neighborFinset (.inr i)).card ≤ 3 := by
        calc ((extendGraph Γ v m).neighborFinset (.inr i)).card
            ≤ ({Sum.inl v} : Finset (V ⊕ Fin m)).card +
              (if h : i.val + 1 < m then ({Sum.inr ⟨i.val + 1, h⟩} : Finset (V ⊕ Fin m))
                else ∅).card +
              (if h : 0 < i.val then ({Sum.inr ⟨i.val - 1, by omega⟩} : Finset (V ⊕ Fin m))
                else ∅).card := by
              refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
              gcongr
              exact Finset.card_union_le _ _
          _ ≤ 1 + 1 + 1 := by split_ifs <;> simp
          _ = 3 := by norm_num
      have hv_pos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
      -- Unfold `SimpleGraph.degree` as the cardinality of `neighborFinset`.
      change ((extendGraph Γ v m).neighborFinset (.inr i)).card ≤ Fintype.card V + 2
      omega
  -- The spectral radius is at most the maximum degree.
  have hle_max := SimpleGraph.adjSpectralRadius_le_maxDegree (extendGraph Γ v m)
  have hmax : (extendGraph Γ v m).maxDegree ≤ Fintype.card V + 2 := by
    rw [SimpleGraph.maxDegree]
    cases h : (Finset.image (fun u => (extendGraph Γ v m).degree u) Finset.univ).max with
    | bot => simp
    | coe dmax =>
      simp only [WithBot.unbotD_coe]
      obtain ⟨u, _, hu⟩ := Finset.mem_image.mp (Finset.mem_of_max h)
      rw [← hu]
      exact hdeg u
  exact hle_max.trans (by exact_mod_cast hmax)

end Papers.arxiv_1004_0665
