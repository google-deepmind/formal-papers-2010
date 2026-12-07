module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. A. De Loera, C. Hillar, P. N. Malkin, M.
   Omar, "Recognizing Graph Theoretic Properties with Polynomial Ideals", arXiv:1002.4435,
   https://arxiv.org/abs/1002.4435. Original paper copyright (c) 2010 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Papers.arxiv_1002_4435.GraphAutomorphisms

import Mathlib.Analysis.Convex.Birkhoff
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.Data.Matrix.Block
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exactness and Non-Compactness of Disjoint Unions of Regular Compact Graphs (Section 4, Part 2)

Formalization of `ejc.tex:884-945` (`compactinsideexact`, Part 2) from J. A. De Loera, C. Hillar,
P. N. Malkin, and M. Omar, *"Recognizing Graph Theoretic Properties with Polynomial Ideals"*
(`arXiv:1002.4435v3`):

1. **Intertwining blocks (`const_colSum_rowSum_of_mul_adjMatrix`)**: any block `B` satisfying
   `B * A_{G₂} = A_{G₁} * B` between connected `k`-regular graphs has constant column sums and
   constant row sums related by `|V₁| * r = |V₂| * c`.
2. **Binary disjoint union `G₁ ⊕g G₂` (`ejc.tex:892-945`)**: explicit Tinhofer non-compactness
   witness whenever `G₁ ≇ G₂`, and the paper's extreme-point row-sum-`1` argument (`m = 2`,
   separating diagonal and off-diagonal blocks so the splitting applies even when `(1 - λ)⁻¹ A_P`
   is a single permutation matrix).
3. **General finite disjoint union `sigmaGraph G` (`ejc.tex:884-886`)**: direct
   isomorphism-class partition and Birkhoff decomposition bypassing the paper's incomplete
   induction sketch (`tinhoferIntHull_sigma_eq`, `isExactGraph_sigma`, `isCompactGraph_sigma_iff`),
   plus `tinhoferIntHull_sum_eq_of_not_iso`, `isExactGraph_sum`, and `isCompactGraph_sum_iff`.

Concrete compact, non-compact, and exact witnesses (`K_3`, `K_{2,2}`, `K_3 ⊕g C_4`, and the
Petersen graph) are separated into `Papers.arxiv_1002_4435.GraphAutomorphismsWitnesses`.

All declarations live in `namespace Papers.arxiv_1002_4435` under standard Lean axioms.
-/

public section

namespace Papers.arxiv_1002_4435

open scoped Matrix

/-! ### 1. Intertwining Blocks Between Connected Regular Graphs -/

section IntertwiningBlocks

/-- A connected `0`-regular finite simple graph has at most one vertex. -/
theorem subsingleton_of_connected_isRegularOfDegree_zero {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (hreg : G.IsRegularOfDegree 0) : Subsingleton V :=
  ⟨fun u v ↦ by
    by_contra huv
    exact SimpleGraph.not_reachable_of_left_degree_zero huv (hreg u) (hconn u v)⟩

/-- Any two connected `0`-regular finite simple graphs are isomorphic (both are `K_1`). -/
theorem iso_of_connected_isRegularOfDegree_zero {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (hconn₁ : G₁.Connected) (hconn₂ : G₂.Connected) (hreg₁ : G₁.IsRegularOfDegree 0)
    (hreg₂ : G₂.IsRegularOfDegree 0) : Nonempty (G₁ ≃g G₂) := by
  have : Nonempty V₁ := hconn₁.nonempty
  have : Nonempty V₂ := hconn₂.nonempty
  have : Subsingleton V₁ := subsingleton_of_connected_isRegularOfDegree_zero hconn₁ hreg₁
  have : Subsingleton V₂ := subsingleton_of_connected_isRegularOfDegree_zero hconn₂ hreg₂
  refine ⟨⟨⟨fun _ ↦ hconn₂.nonempty.some, fun _ ↦ hconn₁.nonempty.some,
    fun _ ↦ Subsingleton.elim _ _, fun _ ↦ Subsingleton.elim _ _⟩, fun {a b} ↦ ?_⟩⟩
  have hab : a = b := Subsingleton.elim a b
  subst hab; simp

private lemma colSum_const_of_mul_adjMatrix {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} [DecidableRel H₁.Adj] [DecidableRel H₂.Adj]
    {k : ℕ} (hc₂ : H₂.Connected) (hr₁ : H₁.IsRegularOfDegree k) (hr₂ : H₂.IsRegularOfDegree k)
    {C : Matrix W₁ W₂ ℝ} (hC : C * H₂.adjMatrix ℝ = H₁.adjMatrix ℝ * C)
    (j₁ j₂ : W₂) : (∑ i : W₁, C i j₁) = ∑ i : W₁, C i j₂ := by
  classical
  let colSum : W₂ → ℝ := fun j ↦ ∑ i : W₁, C i j
  have hlap : H₂.lapMatrix ℝ *ᵥ colSum = 0 := by
    ext j; rw [SimpleGraph.lapMatrix_mulVec_apply, Pi.zero_apply, hr₂ j]
    have hnb : ∑ l ∈ H₂.neighborFinset j, colSum l = ∑ i : W₁, (C * H₂.adjMatrix ℝ) i j := by
      simp only [colSum, Matrix.mul_apply, SimpleGraph.adjMatrix_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [H₂.neighborFinset_eq_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      simp only [H₂.adj_comm]; split_ifs <;> simp
    have hother : ∑ i : W₁, (H₁.adjMatrix ℝ * C) i j = (k : ℝ) * colSum j := by
      simp only [colSum, Matrix.mul_apply, SimpleGraph.adjMatrix_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hdeg : (∑ i : W₁, (if H₁.Adj i r then (1 : ℝ) else 0)) = k := by
        have h := H₁.degree_eq_sum_if_adj (R := ℝ) r; rw [hr₁ r] at h
        simp_rw [H₁.adj_comm]; exact h.symm
      rw [← Finset.sum_mul, hdeg, mul_comm]
    rw [hnb, hC, hother, sub_self]
  exact (SimpleGraph.lapMatrix_mulVec_eq_zero_iff_forall_reachable H₂).mp
    hlap j₁ j₂ (hc₂ j₁ j₂)

/-- If `G₁, G₂` are connected `k`-regular graphs and `B * A_{G₂} = A_{G₁} * B`, then all column
sums of `B` are equal, all row sums of `B` are equal, and `|V₁| * rowSum = |V₂| * colSum`. -/
theorem const_colSum_rowSum_of_mul_adjMatrix {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    {k : ℕ} (hconn₁ : G₁.Connected) (hconn₂ : G₂.Connected) (hreg₁ : G₁.IsRegularOfDegree k)
    (hreg₂ : G₂.IsRegularOfDegree k) {B : Matrix V₁ V₂ ℝ}
    (hcomm : B * G₂.adjMatrix ℝ = G₁.adjMatrix ℝ * B) :
    (∀ j₁ j₂ : V₂, (∑ i : V₁, B i j₁) = ∑ i : V₁, B i j₂) ∧
    (∀ i₁ i₂ : V₁, (∑ j : V₂, B i₁ j) = ∑ j : V₂, B i₂ j) ∧
    ∀ i : V₁, ∀ j : V₂,
      (Fintype.card V₁ : ℝ) * (∑ j' : V₂, B i j') =
        (Fintype.card V₂ : ℝ) * (∑ i' : V₁, B i' j) := by
  classical
  have hcol := colSum_const_of_mul_adjMatrix hconn₂ hreg₁ hreg₂ hcomm
  have hcommT : Bᵀ * G₁.adjMatrix ℝ = G₂.adjMatrix ℝ * Bᵀ := by
    have hT := congrArg Matrix.transpose hcomm
    rw [Matrix.transpose_mul, Matrix.transpose_mul, G₁.isSymm_adjMatrix.eq,
      G₂.isSymm_adjMatrix.eq] at hT
    exact hT.symm
  have hrow := colSum_const_of_mul_adjMatrix hconn₁ hreg₂ hreg₁ hcommT
  refine ⟨hcol, fun i₁ i₂ ↦ by simpa using hrow i₁ i₂, fun i j ↦ ?_⟩
  have htot : ∑ i' : V₁, ∑ j' : V₂, B i' j' = ∑ j' : V₂, ∑ i' : V₁, B i' j' := Finset.sum_comm
  have hlhs : ∑ i' : V₁, ∑ j' : V₂, B i' j' = (Fintype.card V₁ : ℝ) * ∑ j' : V₂, B i j' := by
    rw [Finset.sum_congr rfl (fun i' _ ↦ by simpa using hrow i' i), Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
  have hrhs : ∑ j' : V₂, ∑ i' : V₁, B i' j' = (Fintype.card V₂ : ℝ) * ∑ i' : V₁, B i' j := by
    rw [Finset.sum_congr rfl (fun j' _ ↦ hcol j' j), Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
  linarith

end IntertwiningBlocks

/-! ### 2. Binary Disjoint Unions `G₁ ⊕g G₂` (`ejc.tex:884-945`) -/

section BinarySum

private lemma sum_adjMatrix_eq {V₁ V₂ : Type*}
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    [DecidableRel (G₁ ⊕g G₂).Adj] :
    (G₁ ⊕g G₂).adjMatrix ℝ = Matrix.fromBlocks (G₁.adjMatrix ℝ) 0 0 (G₂.adjMatrix ℝ) := by
  ext (i | i) (j | j) <;> simp [Matrix.fromBlocks, SimpleGraph.adjMatrix_apply]

private lemma iso_of_sum_aut_inl_inr {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (hconn₁ : G₁.Connected) (hconn₂ : G₂.Connected) (φ : (G₁ ⊕g G₂) ≃g (G₁ ⊕g G₂))
    {u₀ : V₁} {v₀ : V₂} (hφ : φ (.inl u₀) = .inr v₀) : Nonempty (G₁ ≃g G₂) := by
  have h1 : ∀ u : V₁, ∃ v : V₂, φ (.inl u) = .inr v := fun u ↦ by
    have hr : (G₁ ⊕g G₂).Reachable (.inr v₀) (φ (.inl u)) :=
      hφ ▸ ((hconn₁ u₀ u).map SimpleGraph.Embedding.sumInl.toHom).map φ.toHom
    rcases h : φ (.inl u) with u' | v'
    · exfalso; exact SimpleGraph.not_reachable_sum_inl_inr u' v₀ (h ▸ hr).symm
    · exact ⟨v', rfl⟩
  have h2 : ∀ v : V₂, ∃ u : V₁, φ.symm (.inr v) = .inl u := fun v ↦ by
    have hsym : φ.symm (.inr v₀) = .inl u₀ := by simp [← hφ]
    have hr : (G₁ ⊕g G₂).Reachable (.inl u₀) (φ.symm (.inr v)) :=
      hsym ▸ ((hconn₂ v₀ v).map SimpleGraph.Embedding.sumInr.toHom).map φ.symm.toHom
    rcases h : φ.symm (.inr v) with u' | v'
    · exact ⟨u', rfl⟩
    · exfalso; exact SimpleGraph.not_reachable_sum_inl_inr u₀ v' (h ▸ hr)
  choose f hf using h1; choose g hg using h2
  let e : V₁ ≃ V₂ :=
    ⟨f, g, fun u ↦ Sum.inl_injective (by rw [← hg (f u), ← hf u, φ.symm_apply_apply]),
      fun v ↦ Sum.inr_injective (by rw [← hf (g v), ← hg v, φ.apply_symm_apply])⟩
  refine ⟨⟨e, fun {a b} ↦ ?_⟩⟩
  change G₂.Adj (f a) (f b) ↔ G₁.Adj a b
  rw [← SimpleGraph.sum_adj_inr, ← hf a, ← hf b, φ.map_rel_iff, SimpleGraph.sum_adj_inl]

/-- Any point in `tinhoferIntHull (G₁ ⊕g G₂)` has zero off-diagonal blocks when `G₁, G₂` are
connected and non-isomorphic. -/
theorem zeroLocus_sum_block_zero_of_not_iso {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel (G₁ ⊕g G₂).Adj] (hconn₁ : G₁.Connected) (hconn₂ : G₂.Connected)
    (hne : IsEmpty (G₁ ≃g G₂)) {P : ((V₁ ⊕ V₂) × (V₁ ⊕ V₂)) → ℝ}
    (hP : P ∈ tinhoferIntHull (G₁ ⊕g G₂)) :
    (∀ (i : V₁) (j : V₂), P (.inl i, .inr j) = 0) ∧
      (∀ (j : V₂) (i : V₁), P (.inr j, .inl i) = 0) := by
  classical
  rw [tinhoferIntHull_eq_convexHull_zeroLocus] at hP
  let S : Set (((V₁ ⊕ V₂) × (V₁ ⊕ V₂)) → ℝ) :=
    {Q | (∀ i j, Q (.inl i, .inr j) = 0) ∧ (∀ j i, Q (.inr j, .inl i) = 0)}
  have hS_conv : Convex ℝ S := fun x hx y hy a b _ _ _ ↦
    ⟨fun i j ↦ by simp [hx.1 i j, hy.1 i j], fun j i ↦ by simp [hx.2 j i, hy.2 j i]⟩
  refine convexHull_min (fun Q hQ ↦ ?_) hS_conv hP
  let φ := autG_encoding_prop (G₁ ⊕g G₂) ⟨Q, hQ⟩
  refine ⟨fun i j ↦ ?_, fun j i ↦ ?_⟩
  · have hmat := autG_encoding_prop_matrix_eq (G₁ ⊕g G₂) ⟨Q, hQ⟩ (.inl i) (.inr j)
    dsimp only at hmat; rw [hmat]
    simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
      Option.mem_def, Option.some.injEq, RelIso.coe_fn_toEquiv]
    split_ifs with hφ
    · exact hne.elim (iso_of_sum_aut_inl_inr hconn₁ hconn₂ φ hφ).some
    · rfl
  · have hmat := autG_encoding_prop_matrix_eq (G₁ ⊕g G₂) ⟨Q, hQ⟩ (.inr j) (.inl i)
    dsimp only at hmat; rw [hmat]
    simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
      Option.mem_def, Option.some.injEq, RelIso.coe_fn_toEquiv]
    split_ifs with hφ
    · exact hne.elim
        (iso_of_sum_aut_inl_inr hconn₁ hconn₂ φ.symm (φ.symm_apply_eq.mpr hφ.symm)).some
    · rfl

private lemma sum_adj_const_eq {W : Type*} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj]
    {k : ℕ} (hr : H.IsRegularOfDegree k) (α : ℝ) (w : W) :
    (∑ x : W, if H.Adj x w then α else 0) = α * k ∧
      (∑ x : W, if H.Adj w x then α else 0) = α * k := by
  have hdeg_r : (∑ x : W, if H.Adj w x then α else 0) = α * k := by
    have h := H.degree_eq_sum_if_adj (R := ℝ) w; rw [hr w] at h
    rw [show (∑ x : W, if H.Adj w x then α else 0) =
        α * ∑ x : W, if H.Adj w x then (1 : ℝ) else 0 by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_; split_ifs <;> ring, ← h]
  exact ⟨by simp_rw [H.adj_comm]; exact hdeg_r, hdeg_r⟩

/-- Explicit Tinhofer fractional witness proving `G₁ ⊕g G₂` is non-compact when `G₁, G₂` are
connected `k`-regular and non-isomorphic. -/
theorem not_isCompactGraph_sum_of_not_iso {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    [DecidableRel (G₁ ⊕g G₂).Adj] {k : ℕ} (hconn₁ : G₁.Connected) (hconn₂ : G₂.Connected)
    (hreg₁ : G₁.IsRegularOfDegree k) (hreg₂ : G₂.IsRegularOfDegree k)
    (hne : IsEmpty (G₁ ≃g G₂)) : ¬ IsCompactGraph (G₁ ⊕g G₂) := by
  classical
  let n₁ : ℝ := Fintype.card V₁; let n₂ : ℝ := Fintype.card V₂
  have hn₁ : 0 < n₁ := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr hconn₁.nonempty)
  have hn₂ : 0 < n₂ := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr hconn₂.nonempty)
  let α : ℝ := 1 / (n₁ + n₂)
  have hα_pos : 0 < α := by positivity
  have h1a : 1 - n₂ * α = n₁ / (n₁ + n₂) := by simp only [α]; field_simp; ring
  have h1b : 1 - n₁ * α = n₂ / (n₁ + n₂) := by simp only [α]; field_simp; ring
  let P : ((V₁ ⊕ V₂) × (V₁ ⊕ V₂)) → ℝ := fun p ↦ match p.1, p.2 with
    | .inl i, .inl i' => if i = i' then 1 - n₂ * α else 0
    | .inl _, .inr _ => α | .inr _, .inl _ => α
    | .inr j, .inr j' => if j = j' then 1 - n₁ * α else 0
  have hP_mem : P ∈ tinhoferPolytope (G₁ ⊕g G₂) := by
    rw [mem_tinhoferPolytope_iff]
    have hmat : Matrix.of (fun r c ↦ P (r, c)) =
        Matrix.fromBlocks ((1 - n₂ * α) • (1 : Matrix V₁ V₁ ℝ)) (Matrix.of fun _ _ ↦ α)
          (Matrix.of fun _ _ ↦ α) ((1 - n₁ * α) • (1 : Matrix V₂ V₂ ℝ)) := by
      ext (i | i) (j | j) <;> simp [P, Matrix.fromBlocks, Matrix.one_apply]
    refine ⟨?_, fun j ↦ ?_, fun i ↦ ?_, fun a b ↦ ?_⟩
    · rw [hmat, sum_adjMatrix_eq, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
      simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.smul_mul,
        Matrix.mul_smul, smul_zero, one_mul, mul_one]; congr 1
      · ext i j
        simp only [Matrix.mul_apply, Matrix.of_apply, SimpleGraph.adjMatrix_apply,
          mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul]
        rw [(sum_adj_const_eq G₂ hreg₂ α j).1, (sum_adj_const_eq G₁ hreg₁ α i).2]
      · ext j i
        simp only [Matrix.mul_apply, Matrix.of_apply, SimpleGraph.adjMatrix_apply,
          mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul]
        rw [(sum_adj_const_eq G₁ hreg₁ α i).1, (sum_adj_const_eq G₂ hreg₂ α j).2]
    · rcases j with j | j <;>
        simp [P, Fintype.sum_sum_type, Finset.sum_ite_eq', Finset.sum_const, nsmul_eq_mul, n₁, n₂]
    · rcases i with i | i <;>
        simp [P, Fintype.sum_sum_type, Finset.sum_ite_eq, Finset.sum_const, nsmul_eq_mul, n₁, n₂]
    · rcases a with a | a <;> rcases b with b | b
      · dsimp [P]; split_ifs
        · rw [h1a]; positivity
        · exact le_rfl
      · exact hα_pos.le
      · exact hα_pos.le
      · dsimp [P]; split_ifs
        · rw [h1b]; positivity
        · exact le_rfl
  intro hcomp; rw [isCompactGraph_iff] at hcomp
  obtain ⟨i₀⟩ := hconn₁.nonempty; obtain ⟨j₀⟩ := hconn₂.nonempty
  have h0 := (zeroLocus_sum_block_zero_of_not_iso G₁ G₂ hconn₁ hconn₂ hne (hcomp ▸ hP_mem)).1 i₀ j₀
  change α = 0 at h0; linarith

private noncomputable def blockDiagEmbed {V₁ V₂ : Type*} (qA : (V₁ × V₁) → ℝ)
    (qD : (V₂ × V₂) → ℝ) : ((V₁ ⊕ V₂) × (V₁ ⊕ V₂)) → ℝ := fun p ↦
  match p.1, p.2 with
  | .inl a, .inl b => qA (a, b)
  | .inr a, .inr b => qD (a, b)
  | _, _ => 0

private lemma blockDiagEmbed_mem_tinhoferIntHull {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    [DecidableRel (G₁ ⊕g G₂).Adj] {pA : (V₁ × V₁) → ℝ} {pD : (V₂ × V₂) → ℝ}
    (hpA : pA ∈ tinhoferIntHull G₁) (hpD : pD ∈ tinhoferIntHull G₂) :
    blockDiagEmbed pA pD ∈ tinhoferIntHull (G₁ ⊕g G₂) := by
  classical
  rw [tinhoferIntHull_eq_convexHull_zeroLocus] at hpA hpD ⊢
  have hzero_mem : ∀ qA ∈ MvPolynomial.zeroLocus ℝ (graphAutIdeal G₁),
      ∀ qD ∈ MvPolynomial.zeroLocus ℝ (graphAutIdeal G₂),
        blockDiagEmbed qA qD ∈ MvPolynomial.zeroLocus ℝ (graphAutIdeal (G₁ ⊕g G₂)) := by
    intro qA hqA qD hqD; rw [mem_zeroLocus_graphAutIdeal_iff] at hqA hqD ⊢
    have hm : Matrix.of (fun r c ↦ blockDiagEmbed qA qD (r, c)) =
        Matrix.fromBlocks (Matrix.of fun i j ↦ qA (i, j)) 0 0 (Matrix.of fun i j ↦ qD (i, j)) := by
      ext (i | i) (j | j) <;> rfl
    refine ⟨?_, fun j ↦ ?_, fun i ↦ ?_, fun i j ↦ ?_⟩
    · rw [hm, sum_adjMatrix_eq, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
      simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, hqA.1, hqD.1]
    · rcases j with j | j <;> simp [blockDiagEmbed, Fintype.sum_sum_type, hqA.2.1, hqD.2.1]
    · rcases i with i | i <;> simp [blockDiagEmbed, Fintype.sum_sum_type, hqA.2.2.1, hqD.2.2.1]
    · rcases i with i | i <;> rcases j with j | j
      · exact hqA.2.2.2 i j
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact hqD.2.2.2 i j
  have hfixD : ∀ qD ∈ MvPolynomial.zeroLocus ℝ (graphAutIdeal G₂),
      blockDiagEmbed pA qD ∈
        convexHull ℝ (MvPolynomial.zeroLocus ℝ (graphAutIdeal (G₁ ⊕g G₂))) := by
    intro qD hqD
    let L₁ : ((V₁ × V₁) → ℝ) →ᵃ[ℝ] (((V₁ ⊕ V₂) × (V₁ ⊕ V₂)) → ℝ) :=
      { toFun := fun qA ↦ blockDiagEmbed qA qD
        linear :=
          { toFun := fun qA ↦ blockDiagEmbed qA 0
            map_add' := fun _ _ ↦ by ext ⟨i | i, j | j⟩ <;> simp [blockDiagEmbed]
            map_smul' := fun _ _ ↦ by ext ⟨i | i, j | j⟩ <;> simp [blockDiagEmbed] }
        map_vadd' := fun p v ↦ by
          ext ⟨i | i, j | j⟩ <;> simp [blockDiagEmbed, vadd_eq_add, add_comm] }
    have hmem : L₁ pA ∈ convexHull ℝ (L₁ '' MvPolynomial.zeroLocus ℝ (graphAutIdeal G₁)) := by
      rw [← L₁.image_convexHull]; exact ⟨pA, hpA, rfl⟩
    refine convexHull_min ?_ (convex_convexHull ℝ _) hmem
    rintro _ ⟨qA, hqA, rfl⟩
    exact subset_convexHull ℝ _ (hzero_mem qA hqA qD hqD)
  let L₂ : ((V₂ × V₂) → ℝ) →ᵃ[ℝ] (((V₁ ⊕ V₂) × (V₁ ⊕ V₂)) → ℝ) :=
    { toFun := fun qD ↦ blockDiagEmbed pA qD
      linear :=
        { toFun := fun qD ↦ blockDiagEmbed 0 qD
          map_add' := fun _ _ ↦ by ext ⟨i | i, j | j⟩ <;> simp [blockDiagEmbed]
          map_smul' := fun _ _ ↦ by ext ⟨i | i, j | j⟩ <;> simp [blockDiagEmbed] }
      map_vadd' := fun p v ↦ by
        ext ⟨i | i, j | j⟩ <;> simp [blockDiagEmbed, vadd_eq_add, add_comm] }
  have hmem : L₂ pD ∈ convexHull ℝ (L₂ '' MvPolynomial.zeroLocus ℝ (graphAutIdeal G₂)) := by
    rw [← L₂.image_convexHull]; exact ⟨pD, hpD, rfl⟩
  refine convexHull_min ?_ (convex_convexHull ℝ _) hmem
  rintro _ ⟨qD, hqD, rfl⟩
  exact hfixD qD hqD

/-- **Theorem `compactinsideexact` (`m = 2`, `ejc.tex:911-945`)**: Every non-integer extreme
point of `tinhoferPolytope (G₁ ⊕g G₂)` (with `|V₁| ≤ |V₂|`, connected `k`-regular compact `G₁, G₂`)
has off-diagonal block row sums equal to `1`. Note: for `0 < λ < 1`, decomposing into diagonal
vs. off-diagonal feasible blocks avoids the edge case in `ejc.tex:943` where `(1 - λ)⁻¹ A_P`
could already be a single permutation matrix. -/
theorem sum_extremePoint_offDiag_rowSum_eq_one {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    [DecidableRel (G₁ ⊕g G₂).Adj] {k : ℕ} (hconn₁ : G₁.Connected) (hconn₂ : G₂.Connected)
    (hreg₁ : G₁.IsRegularOfDegree k) (hreg₂ : G₂.IsRegularOfDegree k)
    (hcomp₁ : IsCompactGraph G₁) (hcomp₂ : IsCompactGraph G₂)
    (hcard : Fintype.card V₁ ≤ Fintype.card V₂) {P : ((V₁ ⊕ V₂) × (V₁ ⊕ V₂)) → ℝ}
    (hP : P ∈ Set.extremePoints ℝ (tinhoferPolytope (G₁ ⊕g G₂)))
    (hnotInt : P ∉ intPoints ((V₁ ⊕ V₂) × (V₁ ⊕ V₂))) :
    ∀ i : V₁, ∑ j : V₂, P (.inl i, .inr j) = 1 := by
  classical
  let M : Matrix (V₁ ⊕ V₂) (V₁ ⊕ V₂) ℝ := Matrix.of fun r c ↦ P (r, c)
  let A := M.toBlocks₁₁; let B := M.toBlocks₁₂
  let C := M.toBlocks₂₁; let D := M.toBlocks₂₂
  have hPmem := mem_tinhoferPolytope_iff.mp hP.1
  have hblk : Matrix.fromBlocks A B C D *
      Matrix.fromBlocks (G₁.adjMatrix ℝ) 0 0 (G₂.adjMatrix ℝ) =
      Matrix.fromBlocks (G₁.adjMatrix ℝ) 0 0 (G₂.adjMatrix ℝ) *
        Matrix.fromBlocks A B C D := by
    rw [Matrix.fromBlocks_toBlocks M, ← sum_adjMatrix_eq]; exact hPmem.1
  simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    Matrix.fromBlocks_inj] at hblk
  rcases hblk with ⟨hAA, hBA, hCA, hDA⟩
  obtain ⟨_, _, hA_tot⟩ := const_colSum_rowSum_of_mul_adjMatrix hconn₁ hconn₁ hreg₁ hreg₁ hAA
  obtain ⟨hB_col, hB_row, hB_tot⟩ :=
    const_colSum_rowSum_of_mul_adjMatrix hconn₁ hconn₂ hreg₁ hreg₂ hBA
  obtain ⟨hC_col, hC_row, _⟩ := const_colSum_rowSum_of_mul_adjMatrix hconn₂ hconn₁ hreg₂ hreg₁ hCA
  obtain ⟨_, _, hD_tot⟩ := const_colSum_rowSum_of_mul_adjMatrix hconn₂ hconn₂ hreg₂ hreg₂ hDA
  obtain ⟨i₀⟩ := hconn₁.nonempty; obtain ⟨j₀⟩ := hconn₂.nonempty
  let n₁ : ℝ := Fintype.card V₁; let n₂ : ℝ := Fintype.card V₂
  have hn₁ : 0 < n₁ := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr hconn₁.nonempty)
  have hn₂ : 0 < n₂ := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr hconn₂.nonempty)
  have hn₁₂ : n₁ ≤ n₂ := Nat.cast_le.mpr hcard
  let rB : ℝ := ∑ j : V₂, B i₀ j; let cB : ℝ := ∑ i : V₁, B i j₀
  let rC : ℝ := ∑ i : V₁, C j₀ i; let cC : ℝ := ∑ j : V₂, C j i₀
  have hB_row' (i : V₁) : ∑ j : V₂, B i j = rB := hB_row i i₀
  have hB_col' (j : V₂) : ∑ i : V₁, B i j = cB := hB_col j j₀
  have hC_row' (j : V₂) : ∑ i : V₁, C j i = rC := hC_row j j₀
  have hC_col' (i : V₁) : ∑ j : V₂, C j i = cC := hC_col i i₀
  have hA_sum_row (i : V₁) : ∑ i' : V₁, A i i' = 1 - rB := by
    have hr := hPmem.2.2.1 (.inl i); rw [Fintype.sum_sum_type] at hr
    change (∑ i' : V₁, A i i') + ∑ j : V₂, B i j = 1 at hr; linarith [hB_row' i]
  have hA_sum_col (i : V₁) : ∑ i' : V₁, A i' i = 1 - cC := by
    have hc := hPmem.2.1 (.inl i); rw [Fintype.sum_sum_type] at hc
    change (∑ i' : V₁, A i' i) + ∑ j : V₂, C j i = 1 at hc; linarith [hC_col' i]
  have hD_sum_row (j : V₂) : ∑ j' : V₂, D j j' = 1 - rC := by
    have hr := hPmem.2.2.1 (.inr j); rw [Fintype.sum_sum_type] at hr
    change (∑ i : V₁, C j i) + ∑ j' : V₂, D j j' = 1 at hr; linarith [hC_row' j]
  have hD_sum_col (j : V₂) : ∑ j' : V₂, D j' j = 1 - cB := by
    have hc := hPmem.2.1 (.inr j); rw [Fintype.sum_sum_type] at hc
    change (∑ i : V₁, B i j) + ∑ j' : V₂, D j' j = 1 at hc; linarith [hB_col' j]
  have hcC_eq : cC = rB := by
    have h := hA_tot i₀ i₀; change n₁ * (∑ i' : V₁, A i₀ i') = n₁ * (∑ i' : V₁, A i' i₀) at h
    rw [hA_sum_row, hA_sum_col] at h; nlinarith
  have hrC_eq : rC = cB := by
    have h := hD_tot j₀ j₀; change n₂ * (∑ j' : V₂, D j₀ j') = n₂ * (∑ j' : V₂, D j' j₀) at h
    rw [hD_sum_row, hD_sum_col] at h; nlinarith
  have hcB_eq : cB = (n₁ / n₂) * rB := by
    have h := hB_tot i₀ j₀; change n₁ * rB = n₂ * cB at h; field_simp [hn₂.ne']; linarith
  have hrB_nn : 0 ≤ rB := Finset.sum_nonneg fun j _ ↦ hPmem.2.2.2 (.inl i₀) (.inr j)
  have hrB_le : rB ≤ 1 := by
    have hAnn : 0 ≤ ∑ i' : V₁, A i₀ i' :=
      Finset.sum_nonneg fun i' _ ↦ hPmem.2.2.2 (.inl i₀) (.inl i')
    linarith [hA_sum_row i₀]
  intro i; change ∑ j : V₂, B i j = 1; rw [hB_row' i]
  by_contra hrB_ne1
  have hrB_lt1 : rB < 1 := lt_of_le_of_ne hrB_le hrB_ne1
  rcases eq_or_lt_of_le hrB_nn with hrB0 | hrB_pos
  · have hcB0 : cB = 0 := by rw [hcB_eq, ← hrB0, mul_zero]
    have hB0 : ∀ r c, B r c = 0 := fun r c ↦
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ hPmem.2.2.2 (.inl r) (.inr j))).mp
        ((hB_row' r).trans hrB0.symm) c (Finset.mem_univ c)
    have hC0 : ∀ r c, C r c = 0 := fun r c ↦
      (Finset.sum_eq_zero_iff_of_nonneg (fun x _ ↦ hPmem.2.2.2 (.inr r) (.inl x))).mp
        ((hC_row' r).trans (hrC_eq.trans hcB0)) c (Finset.mem_univ c)
    let pA : (V₁ × V₁) → ℝ := fun p ↦ A p.1 p.2; let pD : (V₂ × V₂) → ℝ := fun p ↦ D p.1 p.2
    have hpA : pA ∈ tinhoferIntHull G₁ := by
      rw [← isCompactGraph_iff.mp hcomp₁, mem_tinhoferPolytope_iff]
      exact ⟨hAA, fun x ↦ by simpa [pA, hcC_eq, ← hrB0] using hA_sum_col x,
        fun x ↦ by simpa [pA, ← hrB0] using hA_sum_row x, fun x y ↦ hPmem.2.2.2 (.inl x) (.inl y)⟩
    have hpD : pD ∈ tinhoferIntHull G₂ := by
      rw [← isCompactGraph_iff.mp hcomp₂, mem_tinhoferPolytope_iff]
      exact ⟨hDA, fun x ↦ by simpa [pD, hcB0] using hD_sum_col x,
        fun x ↦ by simpa [pD, hrC_eq, hcB0] using hD_sum_row x,
        fun x y ↦ hPmem.2.2.2 (.inr x) (.inr y)⟩
    have hPeq : P = blockDiagEmbed pA pD := by
      ext ⟨r | r, c | c⟩ <;> [rfl; exact hB0 r c; exact hC0 r c; rfl]
    have hPint := hPeq ▸ blockDiagEmbed_mem_tinhoferIntHull hpA hpD
    rw [tinhoferIntHull_eq_convexHull] at hPint
    have hS := Set.inter_subset_left (s := tinhoferPolytope (G₁ ⊕g G₂))
      (t := intPoints ((V₁ ⊕ V₂) × (V₁ ⊕ V₂)))
    have hxExt : P ∈ Set.extremePoints ℝ (convexHull ℝ _) :=
      ⟨hPint, fun x₁ hx₁ x₂ hx₂ hopen ↦
        hP.2 (convexHull_min hS (convex_tinhoferPolytope _) hx₁)
          (convexHull_min hS (convex_tinhoferPolytope _) hx₂) hopen⟩
    exact hnotInt (extremePoints_convexHull_subset hxExt).2
  · have hcB_lt1 : cB < 1 := by have hn_le1 : n₁ / n₂ ≤ 1 := (div_le_one hn₂).mpr hn₁₂; nlinarith
    have h1rB_pos : 0 < 1 - rB := sub_pos.mpr hrB_lt1
    have h1cB_pos : 0 < 1 - cB := sub_pos.mpr hcB_lt1
    have hratio_nn : 0 ≤ 1 - n₁ / n₂ := sub_nonneg.mpr ((div_le_one hn₂).mpr hn₁₂)
    let M₀ : ((V₁ ⊕ V₂) × (V₁ ⊕ V₂)) → ℝ := fun p ↦ match p.1, p.2 with
      | .inl a, .inl b => (1 - rB)⁻¹ * A a b
      | .inr a, .inr b => (1 - cB)⁻¹ * D a b | _, _ => 0
    let M₁ : ((V₁ ⊕ V₂) × (V₁ ⊕ V₂)) → ℝ := fun p ↦ match p.1, p.2 with
      | .inl a, .inr b => rB⁻¹ * B a b | .inr a, .inl b => rB⁻¹ * C a b
      | .inr a, .inr b => ((1 - n₁ / n₂) / (1 - cB)) * D a b | .inl _, .inl _ => 0
    have hM₀_mem : M₀ ∈ tinhoferPolytope (G₁ ⊕g G₂) := by
      rw [mem_tinhoferPolytope_iff]
      have hm : Matrix.of (fun r c ↦ M₀ (r, c)) =
          Matrix.fromBlocks ((1 - rB)⁻¹ • A) 0 0 ((1 - cB)⁻¹ • D) := by
        ext (a | a) (b | b) <;> rfl
      refine ⟨?_, fun j ↦ ?_, fun i ↦ ?_, fun a b ↦ ?_⟩
      · rw [hm, sum_adjMatrix_eq, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
        simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.smul_mul,
          Matrix.mul_smul, smul_zero, hAA, hDA]
      · rcases j with j | j
        · simp only [M₀, Fintype.sum_sum_type, Finset.sum_const_zero, add_zero, ← Finset.mul_sum,
            hA_sum_col j, hcC_eq]
          exact inv_mul_cancel₀ h1rB_pos.ne'
        · simp only [M₀, Fintype.sum_sum_type, Finset.sum_const_zero, zero_add, ← Finset.mul_sum,
            hD_sum_col j]
          exact inv_mul_cancel₀ h1cB_pos.ne'
      · rcases i with i | i
        · simp only [M₀, Fintype.sum_sum_type, Finset.sum_const_zero, add_zero, ← Finset.mul_sum,
            hA_sum_row i]
          exact inv_mul_cancel₀ h1rB_pos.ne'
        · simp only [M₀, Fintype.sum_sum_type, Finset.sum_const_zero, zero_add, ← Finset.mul_sum,
            hD_sum_row i, hrC_eq]
          exact inv_mul_cancel₀ h1cB_pos.ne'
      · rcases a with a | a <;> rcases b with b | b
        · exact mul_nonneg (inv_nonneg.mpr h1rB_pos.le) (hPmem.2.2.2 (.inl a) (.inl b))
        · exact le_rfl
        · exact le_rfl
        · exact mul_nonneg (inv_nonneg.mpr h1cB_pos.le) (hPmem.2.2.2 (.inr a) (.inr b))
    have hM₁_mem : M₁ ∈ tinhoferPolytope (G₁ ⊕g G₂) := by
      rw [mem_tinhoferPolytope_iff]
      have hm : Matrix.of (fun r c ↦ M₁ (r, c)) = Matrix.fromBlocks 0 (rB⁻¹ • B) (rB⁻¹ • C)
          (((1 - n₁ / n₂) / (1 - cB)) • D) := by ext (a | a) (b | b) <;> rfl
      refine ⟨?_, fun j ↦ ?_, fun i ↦ ?_, fun a b ↦ ?_⟩
      · rw [hm, sum_adjMatrix_eq, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
        simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.smul_mul,
          Matrix.mul_smul, smul_zero, hBA, hCA, hDA]
      · rcases j with j | j
        · simp only [M₁, Fintype.sum_sum_type, Finset.sum_const_zero, zero_add, ← Finset.mul_sum,
            hC_col' j, hcC_eq]
          exact inv_mul_cancel₀ hrB_pos.ne'
        · simp only [M₁, Fintype.sum_sum_type, ← Finset.mul_sum, hB_col' j, hD_sum_col j]
          rw [div_mul_cancel₀ _ h1cB_pos.ne', hcB_eq]
          calc rB⁻¹ * (n₁ / n₂ * rB) + (1 - n₁ / n₂)
              = (rB⁻¹ * rB) * (n₁ / n₂) + (1 - n₁ / n₂) := by ring
            _ = 1 * (n₁ / n₂) + (1 - n₁ / n₂) := by rw [inv_mul_cancel₀ hrB_pos.ne']
            _ = 1 := by ring
      · rcases i with i | i
        · simp only [M₁, Fintype.sum_sum_type, Finset.sum_const_zero, zero_add, ← Finset.mul_sum,
            hB_row' i]
          exact inv_mul_cancel₀ hrB_pos.ne'
        · simp only [M₁, Fintype.sum_sum_type, ← Finset.mul_sum, hC_row' i, hD_sum_row i, hrC_eq]
          rw [div_mul_cancel₀ _ h1cB_pos.ne', hcB_eq]
          calc rB⁻¹ * (n₁ / n₂ * rB) + (1 - n₁ / n₂)
              = (rB⁻¹ * rB) * (n₁ / n₂) + (1 - n₁ / n₂) := by ring
            _ = 1 * (n₁ / n₂) + (1 - n₁ / n₂) := by rw [inv_mul_cancel₀ hrB_pos.ne']
            _ = 1 := by ring
      · rcases a with a | a <;> rcases b with b | b
        · exact le_rfl
        · exact mul_nonneg (inv_nonneg.mpr hrB_pos.le) (hPmem.2.2.2 (.inl a) (.inr b))
        · exact mul_nonneg (inv_nonneg.mpr hrB_pos.le) (hPmem.2.2.2 (.inr a) (.inl b))
        · exact mul_nonneg (div_nonneg hratio_nn h1cB_pos.le) (hPmem.2.2.2 (.inr a) (.inr b))
    have hcomb : (1 - rB) • M₀ + rB • M₁ = P := by
      ext ⟨a | a, b | b⟩
      · change (1 - rB) * ((1 - rB)⁻¹ * A a b) + rB * 0 = A a b
        rw [mul_zero, add_zero, ← mul_assoc, mul_inv_cancel₀ h1rB_pos.ne', one_mul]
      · change (1 - rB) * 0 + rB * (rB⁻¹ * B a b) = B a b
        rw [mul_zero, zero_add, ← mul_assoc, mul_inv_cancel₀ hrB_pos.ne', one_mul]
      · change (1 - rB) * 0 + rB * (rB⁻¹ * C a b) = C a b
        rw [mul_zero, zero_add, ← mul_assoc, mul_inv_cancel₀ hrB_pos.ne', one_mul]
      · change (1 - rB) * ((1 - cB)⁻¹ * D a b) + rB * (((1 - n₁ / n₂) / (1 - cB)) * D a b) =
            D a b
        have hnum : (1 - rB) + rB * (1 - n₁ / n₂) = 1 - cB := by rw [hcB_eq]; ring
        have hcoeff : (1 - rB) * (1 - cB)⁻¹ + rB * ((1 - n₁ / n₂) / (1 - cB)) = 1 := by
          calc (1 - rB) * (1 - cB)⁻¹ + rB * ((1 - n₁ / n₂) / (1 - cB))
              = ((1 - rB) + rB * (1 - n₁ / n₂)) * (1 - cB)⁻¹ := by ring
            _ = (1 - cB) * (1 - cB)⁻¹ := by rw [hnum]
            _ = 1 := mul_inv_cancel₀ h1cB_pos.ne'
        rw [← mul_assoc, ← mul_assoc, ← add_mul, hcoeff, one_mul]
    have heq := hP.2 hM₀_mem hM₁_mem ⟨1 - rB, rB, h1rB_pos, hrB_pos, sub_add_cancel 1 rB, hcomb⟩
    have hsum_eq := congrArg (fun Q : ((V₁ ⊕ V₂) × (V₁ ⊕ V₂)) → ℝ ↦ ∑ x : V₁, Q (.inl i₀, .inl x))
      heq
    have hsum0 : (∑ x : V₁, M₀ (.inl i₀, .inl x)) = 1 := by
      simp only [M₀, ← Finset.mul_sum, hA_sum_row i₀]; exact inv_mul_cancel₀ h1rB_pos.ne'
    have hsumP : (∑ x : V₁, P (.inl i₀, .inl x)) = 1 - rB := hA_sum_row i₀
    linarith

/-- **Displayed `\tilde{IP}_G` system (`ejc.tex:893-899`)**: for two connected compact
non-isomorphic finite graphs `G₁` and `G₂`, the integer hull `tinhoferIntHull (G₁ ⊕g G₂)` equals
the slice of `tinhoferPolytope (G₁ ⊕g G₂)` cut out by `∑ i, ∑ j, P (.inl i, .inr j) = 0`. -/
theorem tinhoferIntHull_sum_eq_of_not_iso {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] [DecidableRel (G₁ ⊕g G₂).Adj]
    (hconn₁ : G₁.Connected) (hconn₂ : G₂.Connected)
    (hcomp₁ : IsCompactGraph G₁) (hcomp₂ : IsCompactGraph G₂)
    (hne : IsEmpty (G₁ ≃g G₂)) :
    tinhoferIntHull (G₁ ⊕g G₂) =
      {P ∈ tinhoferPolytope (G₁ ⊕g G₂) |
        ∑ i : V₁, ∑ j : V₂, P (Sum.inl i, Sum.inr j) = 0} := by
  refine Set.Subset.antisymm (fun P hP ↦ ⟨tinhoferIntHull_subset_tinhoferPolytope _ hP, ?_⟩) ?_
  · have h0 := (zeroLocus_sum_block_zero_of_not_iso G₁ G₂ hconn₁ hconn₂ hne hP).1
    exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ h0 i j
  · rintro P ⟨hPmem, hBsum⟩
    have hP' := mem_tinhoferPolytope_iff.mp hPmem
    have hB0 : ∀ (i : V₁) (j : V₂), P (.inl i, .inr j) = 0 := fun i j ↦ by
      have hi : ∑ j' : V₂, P (.inl i, .inr j') = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun i' _ ↦
          Finset.sum_nonneg fun j' _ ↦ hP'.2.2.2 (.inl i') (.inr j')).mp hBsum i (Finset.mem_univ i)
      exact (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦ hP'.2.2.2 (.inl i) (.inr j')).mp hi j
        (Finset.mem_univ j)
    have hA_tot : ∑ i : V₁, ∑ i' : V₁, P (.inl i, .inl i') = (Fintype.card V₁ : ℝ) := by
      have hrows : ∑ i : V₁, ∑ x : V₁ ⊕ V₂, P (.inl i, x) = (Fintype.card V₁ : ℝ) := by
        simp [hP'.2.2.1]
      simp_rw [Fintype.sum_sum_type, Finset.sum_add_distrib] at hrows
      linarith
    have hCsum : ∑ i' : V₁, ∑ j : V₂, P (.inr j, .inl i') = 0 := by
      have hcols : ∑ i' : V₁, ∑ x : V₁ ⊕ V₂, P (x, .inl i') = (Fintype.card V₁ : ℝ) := by
        simp [hP'.2.1]
      simp_rw [Fintype.sum_sum_type, Finset.sum_add_distrib] at hcols
      rw [Finset.sum_comm] at hA_tot
      linarith
    have hC0 : ∀ (j : V₂) (i : V₁), P (.inr j, .inl i) = 0 := fun j i ↦ by
      have hi : ∑ j' : V₂, P (.inr j', .inl i) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun i' _ ↦
          Finset.sum_nonneg fun j' _ ↦ hP'.2.2.2 (.inr j') (.inl i')).mp hCsum i (Finset.mem_univ i)
      exact (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦ hP'.2.2.2 (.inr j') (.inl i)).mp hi j
        (Finset.mem_univ j)
    let pA : (V₁ × V₁) → ℝ := fun p ↦ P (.inl p.1, .inl p.2)
    let pD : (V₂ × V₂) → ℝ := fun p ↦ P (.inr p.1, .inr p.2)
    have hmat : Matrix.of (fun r c ↦ P (r, c)) =
        Matrix.fromBlocks (Matrix.of fun i j ↦ pA (i, j)) 0 0 (Matrix.of fun i j ↦ pD (i, j)) := by
      ext (i | i) (j | j) <;> simp [Matrix.fromBlocks, pA, pD, hB0, hC0]
    have hblk := hP'.1
    rw [hmat, sum_adjMatrix_eq, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply] at hblk
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.fromBlocks_inj] at hblk
    rcases hblk with ⟨hAA, _, _, hDD⟩
    have hpA : pA ∈ tinhoferIntHull G₁ := by
      rw [← isCompactGraph_iff.mp hcomp₁, mem_tinhoferPolytope_iff]
      refine ⟨hAA, fun j ↦ ?_, fun i ↦ ?_, fun i j ↦ hP'.2.2.2 (.inl i) (.inl j)⟩
      · simpa [pA, Fintype.sum_sum_type, hC0] using hP'.2.1 (.inl j)
      · simpa [pA, Fintype.sum_sum_type, hB0] using hP'.2.2.1 (.inl i)
    have hpD : pD ∈ tinhoferIntHull G₂ := by
      rw [← isCompactGraph_iff.mp hcomp₂, mem_tinhoferPolytope_iff]
      refine ⟨hDD, fun j ↦ ?_, fun i ↦ ?_, fun i j ↦ hP'.2.2.2 (.inr i) (.inr j)⟩
      · simpa [pD, Fintype.sum_sum_type, hB0] using hP'.2.1 (.inr j)
      · simpa [pD, Fintype.sum_sum_type, hC0] using hP'.2.2.1 (.inr i)
    have hPeq : P = blockDiagEmbed pA pD := by
      ext ⟨i | i, j | j⟩ <;> simp [blockDiagEmbed, pA, pD, hB0, hC0]
    exact hPeq ▸ blockDiagEmbed_mem_tinhoferIntHull hpA hpD

end BinarySum

/-! ### 3. Arbitrary Finite Disjoint Unions `sigmaGraph G` (`ejc.tex:884-886`) -/

section GeneralSigma

/-- Disjoint union of a family of simple graphs `G : ∀ i, SimpleGraph (V i)` on the sigma type
`Σ i, V i`. -/
def sigmaGraph {ι : Type*} {V : ι → Type*} (G : ∀ i, SimpleGraph (V i)) :
    SimpleGraph (Σ i, V i) where
  Adj x y := ∃ h : x.1 = y.1, (G y.1).Adj (h ▸ x.2) y.2
  symm := ⟨fun ⟨i, u⟩ ⟨j, v⟩ ⟨h, hadj⟩ ↦ by
    dsimp only at h
    subst h
    exact ⟨rfl, hadj.symm⟩⟩
  loopless := ⟨fun ⟨i, u⟩ ⟨_, hadj⟩ ↦ (G i).ne_of_adj hadj rfl⟩

/-- Definitional unfolding of adjacency in `sigmaGraph`. -/
lemma sigmaGraph_def {ι : Type*} {V : ι → Type*} (G : ∀ i, SimpleGraph (V i))
    (x y : Σ i, V i) :
    (sigmaGraph G).Adj x y = (∃ h : x.1 = y.1, (G y.1).Adj (h ▸ x.2) y.2) := by
  delta sigmaGraph; rfl

/-- Adjacency in `sigmaGraph G` between two vertices in the same component `i`. -/
@[simp]
theorem sigmaGraph_adj {ι : Type*} {V : ι → Type*} (G : ∀ i, SimpleGraph (V i)) {i : ι}
    (u v : V i) : (sigmaGraph G).Adj ⟨i, u⟩ ⟨i, v⟩ ↔ (G i).Adj u v := by
  constructor
  · rintro ⟨_, h⟩; exact h
  · exact fun h ↦ ⟨rfl, h⟩

/-- Adjacent vertices in `sigmaGraph G` lie in the same component. -/
theorem sigmaGraph_adj_fst_eq {ι : Type*} {V : ι → Type*} {G : ∀ i, SimpleGraph (V i)}
    {x y : Σ i, V i} (h : (sigmaGraph G).Adj x y) : x.1 = y.1 :=
  h.1

/-- Canonical graph homomorphism embedding component `G i` into `sigmaGraph G`. -/
def sigmaGraphHom {ι : Type*} {V : ι → Type*} (G : ∀ i, SimpleGraph (V i)) (i : ι) :
    G i →g sigmaGraph G where
  toFun u := ⟨i, u⟩
  map_rel' h := (sigmaGraph_adj G _ _).mpr h

/-- `sigmaGraphHom G i` is injective. -/
theorem sigmaGraphHom_injective {ι : Type*} {V : ι → Type*} (G : ∀ i, SimpleGraph (V i))
    (i : ι) : Function.Injective (sigmaGraphHom G i) :=
  fun _ _ h ↦ by simpa [sigmaGraphHom] using h

private lemma sum_pi_prod_mul {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] (w : ∀ i, A i → ℝ) (hw : ∀ i, ∑ a : A i, w i a = 1)
    (i₀ : ι) (g : A i₀ → ℝ) :
    ∑ f : (∀ i, A i), (∏ i, w i (f i)) * g (f i₀) = ∑ a : A i₀, w i₀ a * g a := by
  classical
  let F : ∀ i, A i → ℝ := fun i a ↦ if h : i = i₀ then w i a * g (h ▸ a) else w i a
  have hlhs : ∀ f : (∀ i, A i), (∏ i, w i (f i)) * g (f i₀) = ∏ i, F i (f i) := fun f ↦ by
    rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ w i (f i)) (Finset.mem_univ i₀),
      mul_right_comm, ← Finset.mul_prod_erase Finset.univ (fun i ↦ F i (f i)) (Finset.mem_univ i₀)]
    congr 1; · simp [F]
    · exact Finset.prod_congr rfl fun i hi ↦ by simp [F, Finset.ne_of_mem_erase hi]
  simp_rw [hlhs]
  rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum,
    ← Finset.mul_prod_erase Finset.univ (fun i ↦ ∑ a, F i a) (Finset.mem_univ i₀)]
  have h0 : ∑ a, F i₀ a = ∑ a, w i₀ a * g a := by simp [F]
  have h1 : ∏ i ∈ Finset.univ.erase i₀, ∑ a, F i a = 1 :=
    Finset.prod_eq_one fun i hi ↦ by simp [F, Finset.ne_of_mem_erase hi, hw i]
  rw [h0, h1, mul_one]

private lemma exists_convexCombo_of_mem_convexHull_range {α E : Type*} [Fintype α]
    [AddCommGroup E] [Module ℝ E] {f : α → E} {x : E} (hx : x ∈ convexHull ℝ (Set.range f)) :
    ∃ w : α → ℝ, (∀ a, 0 ≤ w a) ∧ (∑ a, w a = 1) ∧ ∑ a, w a • f a = x := by
  classical
  obtain ⟨κ, _, w, z, hw₀, hw₁, hz, rfl⟩ := mem_convexHull_iff_exists_fintype.mp hx
  choose g hg using hz
  refine ⟨fun a ↦ ∑ k ∈ Finset.univ.filter (fun k ↦ g k = a), w k,
    fun a ↦ Finset.sum_nonneg fun k _ ↦ hw₀ k, ?_, ?_⟩
  · rw [← hw₁]; exact Finset.sum_fiberwise Finset.univ g w
  · simp_rw [Finset.sum_smul]
    have h1 : ∀ a : α, ∑ k ∈ Finset.univ.filter (fun k ↦ g k = a), w k • f a =
        ∑ k ∈ Finset.univ.filter (fun k ↦ g k = a), w k • z k := fun a ↦
      Finset.sum_congr rfl fun k hk ↦ by rw [← (Finset.mem_filter.mp hk).2, hg k]
    simp_rw [h1]; exact Finset.sum_fiberwise Finset.univ g (fun k ↦ w k • z k)

private lemma sigma_reachable_fst_eq {ι : Type*} {V : ι → Type*} {G : ∀ i, SimpleGraph (V i)}
    {x y : Σ i, V i} (h : (sigmaGraph G).Reachable x y) : x.1 = y.1 := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => rfl
  | cons hadj _ ih => exact (sigmaGraph_adj_fst_eq hadj).trans ih

private noncomputable def sigmaComponentIso {ι : Type*} {V : ι → Type*}
    {G : ∀ i, SimpleGraph (V i)} (φ : sigmaGraph G ≃g sigmaGraph G)
    (i j : ι) (h1 : ∀ u : V i, (φ ⟨i, u⟩).1 = j)
    (h2 : ∀ v : V j, (φ.symm ⟨j, v⟩).1 = i) : G i ≃g G j := by
  let toFun : V i → V j := fun u ↦ cast (congrArg V (h1 u)) (φ ⟨i, u⟩).2
  let invFun : V j → V i := fun v ↦ cast (congrArg V (h2 v)) (φ.symm ⟨j, v⟩).2
  have hmk1 (u : V i) : (⟨j, toFun u⟩ : Σ k, V k) = φ ⟨i, u⟩ := by
    dsimp [toFun]
    exact Sigma.ext (h1 u).symm (cast_heq (congrArg V (h1 u)) (φ ⟨i, u⟩).2)
  have hmk2 (v : V j) : (⟨i, invFun v⟩ : Σ k, V k) = φ.symm ⟨j, v⟩ := by
    dsimp [invFun]
    exact Sigma.ext (h2 v).symm (cast_heq (congrArg V (h2 v)) (φ.symm ⟨j, v⟩).2)
  refine ⟨⟨toFun, invFun, fun u ↦ ?_, fun v ↦ ?_⟩, fun {a b} ↦ ?_⟩
  · apply sigmaGraphHom_injective G i
    change (⟨i, invFun (toFun u)⟩ : Σ k, V k) = ⟨i, u⟩; rw [hmk2, hmk1, φ.symm_apply_apply]
  · apply sigmaGraphHom_injective G j
    change (⟨j, toFun (invFun v)⟩ : Σ k, V k) = ⟨j, v⟩; rw [hmk1, hmk2, φ.apply_symm_apply]
  · change (G j).Adj (toFun a) (toFun b) ↔ (G i).Adj a b
    rw [← sigmaGraph_adj G a b, ← φ.map_rel_iff, ← hmk1 a, ← hmk1 b,
      sigmaGraph_adj G]

private lemma zeroLocus_sigma_block_zero_of_not_iso {ι : Type*} [Fintype ι]
    {V : ι → Type*} [∀ i, Fintype (V i)]
    {G : ∀ i, SimpleGraph (V i)} [DecidableRel (sigmaGraph G).Adj]
    (hconn : ∀ i, (G i).Connected) {P : ((Σ i, V i) × (Σ i, V i)) → ℝ}
    (hP : P ∈ tinhoferIntHull (sigmaGraph G))
    {i j : ι} (hne : IsEmpty (G i ≃g G j)) (u : V i) (v : V j) :
    P (⟨i, u⟩, ⟨j, v⟩) = 0 := by
  classical
  rw [tinhoferIntHull_eq_convexHull_zeroLocus] at hP
  let S : Set (((Σ i, V i) × (Σ i, V i)) → ℝ) :=
    {Q | ∀ i j, IsEmpty (G i ≃g G j) → ∀ (u : V i) (v : V j), Q (⟨i, u⟩, ⟨j, v⟩) = 0}
  have hS_conv : Convex ℝ S := fun x hx y hy a b _ _ _ r s hrs u' v' ↦ by
    simp [hx r s hrs u' v', hy r s hrs u' v']
  have hsub : MvPolynomial.zeroLocus ℝ (graphAutIdeal (sigmaGraph G)) ⊆ S := by
    intro Q hQ r s hrs u' v'
    let φ := autG_encoding_prop (sigmaGraph G) ⟨Q, hQ⟩
    have hmat := autG_encoding_prop_matrix_eq (sigmaGraph G) ⟨Q, hQ⟩ ⟨r, u'⟩ ⟨s, v'⟩
    dsimp only at hmat; rw [hmat]
    simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
      Option.mem_def, Option.some.injEq, RelIso.coe_fn_toEquiv]
    split_ifs with hφ
    · exfalso
      have hφ0 : φ ⟨r, u'⟩ = ⟨s, v'⟩ := hφ
      have hφ' : φ.symm ⟨s, v'⟩ = ⟨r, u'⟩ := by rw [← hφ0, φ.symm_apply_apply]
      have h1 : ∀ a : V r, (φ ⟨r, a⟩).1 = s := fun a ↦
        (sigma_reachable_fst_eq (hφ0 ▸ (((hconn r u' a).map
          (sigmaGraphHom G r)).map φ.toHom))).symm
      have h2 : ∀ b : V s, (φ.symm ⟨s, b⟩).1 = r := fun b ↦
        (sigma_reachable_fst_eq (hφ' ▸ (((hconn s v' b).map
          (sigmaGraphHom G s)).map φ.symm.toHom))).symm
      exact hrs.elim (sigmaComponentIso φ r s h1 h2)
    · rfl
  exact convexHull_min hsub hS_conv hP i j hne u v

private noncomputable def sigmaIsoSetoid {ι : Type*} {V : ι → Type*}
    (G : ∀ i, SimpleGraph (V i)) : Setoid ι where
  r i j := Nonempty (G i ≃g G j)
  iseqv :=
    ⟨fun _ ↦ ⟨SimpleGraph.Iso.refl⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩, fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩⟩

private noncomputable def sigmaCastIso {ι : Type*} {V : ι → Type*}
    {G : ∀ i, SimpleGraph (V i)} {i j : ι} (h : i = j) : G i ≃g G j := by
  subst h; exact SimpleGraph.Iso.refl

private lemma sigmaCastIso_trans {ι : Type*} {V : ι → Type*} {G : ∀ i, SimpleGraph (V i)}
    {a b c : ι} (h₁ : a = b) (h₂ : b = c) (h₃ : a = c) (v : V a) :
    sigmaCastIso (G := G) h₂ (sigmaCastIso (G := G) h₁ v) = sigmaCastIso (G := G) h₃ v := by
  subst h₁; subst h₂; rfl

/-- **Theorem `compactinsideexact` Part 2 (`ejc.tex:884-886`)**, explicit integer hull
for an arbitrary finite disjoint union `sigmaGraph G` of connected `k`-regular compact
graphs: `IP_{⊔ G_i}` equals `{P ∈ P_{⊔ G_i} | ∀ i j, G_i ≇ G_j → P_{i,j} = 0}`. -/
theorem tinhoferIntHull_sigma_eq {ι : Type*} [Fintype ι] {V : ι → Type*}
    [∀ i, Fintype (V i)] (G : ∀ i, SimpleGraph (V i))
    [∀ i, DecidableRel (G i).Adj] [DecidableRel (sigmaGraph G).Adj] {k : ℕ}
    (hconn : ∀ i, (G i).Connected) (hreg : ∀ i, (G i).IsRegularOfDegree k)
    (hcomp : ∀ i, IsCompactGraph (G i)) :
    tinhoferIntHull (sigmaGraph G) =
      {P ∈ tinhoferPolytope (sigmaGraph G) |
        ∀ i j : ι, IsEmpty (G i ≃g G j) → ∀ (u : V i) (v : V j), P (⟨i, u⟩, ⟨j, v⟩) = 0} := by
  classical
  refine Set.Subset.antisymm (fun P hP ↦ ⟨tinhoferIntHull_subset_tinhoferPolytope _ hP,
    fun i j hne u v ↦ zeroLocus_sigma_block_zero_of_not_iso hconn hP hne u v⟩) ?_
  intro P ⟨hPmem, hzero⟩
  rw [tinhoferIntHull_eq_convexHull_zeroLocus]
  let S := sigmaIsoSetoid G; let Q := Quotient S
  let rep : Q → ι := Quotient.out; let qmk : ι → Q := Quotient.mk S
  have hisoRep : ∀ i : ι, G i ≃g G (rep (qmk i)) :=
    fun i ↦ (Classical.choice (Quotient.exact (Quotient.out_eq (qmk i)))).symm
  let isoBetween : ∀ {i j : ι}, qmk i = qmk j → (G i ≃g G j) := fun {i j} hij ↦
    (hisoRep i).trans ((sigmaCastIso (congrArg rep hij)).trans (hisoRep j).symm)
  have hisoBetween_symm : ∀ {i j : ι} (h : qmk i = qmk j) (h' : qmk j = qmk i) (v : V j),
      isoBetween h ((isoBetween h') v) = v := fun {i j} h h' v ↦ by
    dsimp [isoBetween]
    simp only [RelIso.apply_symm_apply]
    rw [sigmaCastIso_trans (G := G) _ _ rfl]
    simp [sigmaCastIso]
  have hP' := mem_tinhoferPolytope_iff.mp hPmem
  let B (i j : ι) : Matrix (V i) (V j) ℝ := Matrix.of fun u v ↦ P (⟨i, u⟩, ⟨j, v⟩)
  have hB_comm (i j : ι) : B i j * (G j).adjMatrix ℝ = (G i).adjMatrix ℝ * B i j := by
    ext u v
    have hcomm := congrArg (fun M : Matrix (Σ l, V l) (Σ l, V l) ℝ ↦ M ⟨i, u⟩ ⟨j, v⟩) hP'.1
    simp only [Matrix.mul_apply, Matrix.of_apply, SimpleGraph.adjMatrix_apply,
      Fintype.sum_sigma] at hcomm
    have hlhs : (∑ x : ι, ∑ y : V x,
        P (⟨i, u⟩, ⟨x, y⟩) * if (sigmaGraph G).Adj ⟨x, y⟩ ⟨j, v⟩ then (1 : ℝ) else 0) =
        (B i j * (G j).adjMatrix ℝ) u v := by
      rw [Finset.sum_eq_single j]
      · simp only [B, Matrix.mul_apply, Matrix.of_apply, SimpleGraph.adjMatrix_apply,
          sigmaGraph_adj]
      · intro x _ hxj; exact Finset.sum_eq_zero fun y _ ↦ by
          have hna : ¬ (sigmaGraph G).Adj ⟨x, y⟩ ⟨j, v⟩ :=
            fun h ↦ hxj (sigmaGraph_adj_fst_eq h)
          simp [hna]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    have hrhs : (∑ x : ι, ∑ y : V x,
        (if (sigmaGraph G).Adj ⟨i, u⟩ ⟨x, y⟩ then (1 : ℝ) else 0) *
          P (⟨x, y⟩, ⟨j, v⟩)) = ((G i).adjMatrix ℝ * B i j) u v := by
      rw [Finset.sum_eq_single i]
      · simp only [B, Matrix.mul_apply, Matrix.of_apply, SimpleGraph.adjMatrix_apply,
          sigmaGraph_adj]
      · intro x _ hxi; exact Finset.sum_eq_zero fun y _ ↦ by
          have hna : ¬ (sigmaGraph G).Adj ⟨i, u⟩ ⟨x, y⟩ :=
            fun h ↦ hxi (sigmaGraph_adj_fst_eq h).symm
          simp [hna]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    linarith
  have hB_props (i j : ι) :=
    const_colSum_rowSum_of_mul_adjMatrix (hconn i) (hconn j) (hreg i) (hreg j) (hB_comm i j)
  let vBase (l : ι) : V l := (hconn l).nonempty.some
  let rSum (i j : ι) : ℝ := ∑ v : V j, B i j (vBase i) v
  let cSum (i j : ι) : ℝ := ∑ u : V i, B i j u (vBase j)
  have hrSum_eq (i j : ι) (u : V i) : ∑ v : V j, B i j u v = rSum i j :=
    (hB_props i j).2.1 u (vBase i)
  have hcSum_eq (i j : ι) (v : V j) : ∑ u : V i, B i j u v = cSum i j :=
    (hB_props i j).1 v (vBase j)
  have hrc_eq (i j : ι) (hq : qmk i = qmk j) : rSum i j = cSum i j := by
    obtain ⟨e⟩ := Quotient.exact hq
    have hcard : (Fintype.card (V i) : ℝ) = Fintype.card (V j) := by
      exact_mod_cast Fintype.card_congr e.toEquiv
    have hn : (0 : ℝ) < Fintype.card (V i) := by
      exact_mod_cast Fintype.card_pos_iff.mpr (hconn i).nonempty
    have htot := (hB_props i j).2.2 (vBase i) (vBase j)
    rw [← hcard] at htot; exact mul_left_cancel₀ hn.ne' htot
  have hzero_r (i j : ι) (hq : qmk i ≠ qmk j) : rSum i j = 0 :=
    Finset.sum_eq_zero fun v _ ↦ hzero i j ⟨fun e ↦ hq (Quotient.sound ⟨e⟩)⟩ _ v
  have hzero_c (i j : ι) (hq : qmk i ≠ qmk j) : cSum i j = 0 :=
    Finset.sum_eq_zero fun u _ ↦ hzero i j ⟨fun e ↦ hq (Quotient.sound ⟨e⟩)⟩ u _
  let ι_q (q : Q) := {i : ι // qmk i = q}
  let Λ (q : Q) : Matrix (ι_q q) (ι_q q) ℝ := Matrix.of fun a b ↦ rSum a.1 b.1
  have hΛ_ds (q : Q) : Λ q ∈ doublyStochastic ℝ (ι_q q) := by
    rw [mem_doublyStochastic_iff_sum]
    refine ⟨fun a b ↦ Finset.sum_nonneg fun v _ ↦ hP'.2.2.2 _ _, fun a ↦ ?_, fun b ↦ ?_⟩
    · have hrow := hP'.2.2.1 ⟨a.1, vBase a.1⟩; rw [Fintype.sum_sigma] at hrow
      have hsplit : ∑ j : ι, rSum a.1 j = ∑ b : ι_q q, Λ q a b := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j ↦ qmk j = q)]
        have hnot0 : ∑ j ∈ Finset.univ.filter (fun j ↦ ¬ qmk j = q), rSum a.1 j = 0 :=
          Finset.sum_eq_zero fun j hj ↦ hzero_r a.1 j (by
            rw [a.2]; exact Ne.symm (Finset.mem_filter.mp hj).2)
        rw [hnot0, add_zero]
        exact Finset.sum_bij (fun j hj ↦ ⟨j, (Finset.mem_filter.mp hj).2⟩)
          (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
          (fun b _ ↦ ⟨b.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, rfl⟩) (fun _ _ ↦ rfl)
      change ∑ j : ι, ∑ v : V j, B a.1 j (vBase a.1) v = 1 at hrow
      rw [← hsplit]; simpa [hrSum_eq] using hrow
    · have hcol := hP'.2.1 ⟨b.1, vBase b.1⟩; rw [Fintype.sum_sigma] at hcol
      have hsplit : ∑ i : ι, cSum i b.1 = ∑ a : ι_q q, Λ q a b := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ qmk i = q)]
        have hnot0 : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ qmk i = q), cSum i b.1 = 0 :=
          Finset.sum_eq_zero fun i hi ↦ hzero_c i b.1 (by
            rw [b.2]; exact (Finset.mem_filter.mp hi).2)
        rw [hnot0, add_zero]
        exact Finset.sum_bij (fun i hi ↦ ⟨i, (Finset.mem_filter.mp hi).2⟩)
          (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
          (fun a _ ↦ ⟨a.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩, rfl⟩)
          (fun a ha ↦ (hrc_eq a b.1 ((Finset.mem_filter.mp ha).2.trans b.2.symm)).symm)
      change ∑ i : ι, ∑ u : V i, B i b.1 u (vBase b.1) = 1 at hcol
      rw [← hsplit]; simpa [hcSum_eq] using hcol
  have hw_ex (q : Q) := exists_eq_sum_perm_of_mem_doublyStochastic (hΛ_ds q)
  let w_q (q : Q) : Equiv.Perm (ι_q q) → ℝ := (hw_ex q).choose
  have hw_nn (q : Q) (τ : Equiv.Perm (ι_q q)) : 0 ≤ w_q q τ := (hw_ex q).choose_spec.1 τ
  have hw_sum (q : Q) : ∑ τ : Equiv.Perm (ι_q q), w_q q τ = 1 := (hw_ex q).choose_spec.2.1
  have hw_eq (q : Q) (a b : ι_q q) :
      (∑ τ : Equiv.Perm (ι_q q), w_q q τ * Equiv.Perm.permMatrix ℝ τ a b) = rSum a.1 b.1 := by
    have h := congrArg (fun M : Matrix (ι_q q) (ι_q q) ℝ ↦ M a b) (hw_ex q).choose_spec.2.2
    simpa only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Λ, Matrix.of_apply] using h
  let normBlock (i j : ι) (hq : qmk i = qmk j) : (V (rep (qmk i)) × V (rep (qmk i))) → ℝ :=
    fun p ↦ (rSum i j)⁻¹ * B i j ((hisoRep i).symm p.1)
      ((isoBetween hq) ((hisoRep i).symm p.2))
  have hnorm_mem (i j : ι) (hq : qmk i = qmk j) (hr_pos : 0 < rSum i j) :
      normBlock i j hq ∈ tinhoferIntHull (G (rep (qmk i))) := by
    rw [← isCompactGraph_iff.mp (hcomp (rep (qmk i))), mem_tinhoferPolytope_iff]
    let e₁ : G i ≃g G (rep (qmk i)) := hisoRep i
    let e₂ : G j ≃g G (rep (qmk i)) := (isoBetween hq).symm.trans e₁
    have hnorm_eq (p : V (rep (qmk i)) × V (rep (qmk i))) :
        normBlock i j hq p = (rSum i j)⁻¹ * B i j (e₁.symm p.1) (e₂.symm p.2) := by
      simp [normBlock, e₁, e₂, RelIso.symm_trans_apply]
    refine ⟨Matrix.ext fun u v ↦ ?_, fun v ↦ ?_, fun u ↦ ?_, fun u v ↦ ?_⟩
    · simp only [Matrix.mul_apply, Matrix.of_apply, SimpleGraph.adjMatrix_apply, hnorm_eq]
      have hcomm := congrArg (fun M : Matrix (V i) (V j) ℝ ↦ M (e₁.symm u) (e₂.symm v))
        (hB_comm i j)
      simp only [Matrix.mul_apply, SimpleGraph.adjMatrix_apply] at hcomm
      have hl : (∑ x, (rSum i j)⁻¹ * B i j (e₁.symm u) (e₂.symm x) *
          if (G (rep (qmk i))).Adj x v then (1 : ℝ) else 0) =
          (rSum i j)⁻¹ * ∑ x : V j, B i j (e₁.symm u) x *
            if (G j).Adj x (e₂.symm v) then (1 : ℝ) else 0 := by
        rw [Finset.mul_sum]
        refine Fintype.sum_equiv e₂.symm.toEquiv _ _ fun x ↦ ?_
        have hadj : (G (rep (qmk i))).Adj x v ↔ (G j).Adj (e₂.symm x) (e₂.symm v) :=
          e₂.symm.map_rel_iff.symm
        simp only [RelIso.coe_fn_toEquiv, hadj, mul_assoc]
      have hr : (∑ x, (if (G (rep (qmk i))).Adj u x then (1 : ℝ) else 0) *
          ((rSum i j)⁻¹ * B i j (e₁.symm x) (e₂.symm v))) =
          (rSum i j)⁻¹ * ∑ x : V i, (if (G i).Adj (e₁.symm u) x then (1 : ℝ) else 0) *
            B i j x (e₂.symm v) := by
        rw [Finset.mul_sum]
        refine Fintype.sum_equiv e₁.symm.toEquiv _ _ fun x ↦ ?_
        have hadj : (G (rep (qmk i))).Adj u x ↔ (G i).Adj (e₁.symm u) (e₁.symm x) :=
          e₁.symm.map_rel_iff.symm
        simp only [RelIso.coe_fn_toEquiv, hadj]; ring
      rw [hl, hr, hcomm]
    · simp only [hnorm_eq, ← Finset.mul_sum]
      have hsum : ∑ x, B i j (e₁.symm x) (e₂.symm v) = ∑ x, B i j x (e₂.symm v) :=
        Fintype.sum_equiv e₁.symm.toEquiv _ _ fun _ ↦ rfl
      rw [hsum, hcSum_eq i j (e₂.symm v), ← hrc_eq i j hq]
      exact inv_mul_cancel₀ hr_pos.ne'
    · simp only [hnorm_eq, ← Finset.mul_sum]
      have hsum : ∑ x, B i j (e₁.symm u) (e₂.symm x) = ∑ x, B i j (e₁.symm u) x :=
        Fintype.sum_equiv e₂.symm.toEquiv _ _ fun _ ↦ rfl
      rw [hsum, hrSum_eq i j (e₁.symm u)]
      exact inv_mul_cancel₀ hr_pos.ne'
    · rw [hnorm_eq]; exact mul_nonneg (inv_nonneg.mpr hr_pos.le) (hP'.2.2.2 _ _)
  let Aut (i : ι) := G (rep (qmk i)) ≃g G (rep (qmk i))
  have : ∀ i, Finite (Aut i) := fun _ ↦ DFunLike.finite _
  let : ∀ i, Fintype (Aut i) := fun _ ↦ Fintype.ofFinite _
  let pt (i : ι) (γ : Aut i) : (V (rep (qmk i)) × V (rep (qmk i))) → ℝ :=
    fun p ↦ Equiv.Perm.permMatrix ℝ γ.toEquiv p.1 p.2
  have hc_ex : ∀ (i j : ι), ∃ c : Aut i → ℝ, (∀ γ, 0 ≤ c γ) ∧ (∑ γ, c γ = 1) ∧
      ∀ (hq : qmk i = qmk j), 0 < rSum i j →
        ∀ p, (∑ γ, c γ * pt i γ p) = normBlock i j hq p := by
    intro i j
    by_cases hq : qmk i = qmk j
    · by_cases hr : 0 < rSum i j
      · have hmem := hnorm_mem i j hq hr
        rw [tinhoferIntHull_eq_convexHull_zeroLocus] at hmem
        have himg : MvPolynomial.zeroLocus ℝ (graphAutIdeal (G (rep (qmk i)))) =
            Set.range (pt i) := by
          ext x; constructor
          · intro hx
            refine ⟨autG_encoding_prop (G (rep (qmk i))) ⟨x, hx⟩, funext fun ⟨a, b⟩ ↦ ?_⟩
            exact (autG_encoding_prop_matrix_eq (G (rep (qmk i))) ⟨x, hx⟩ a b).symm
          · rintro ⟨γ, rfl⟩
            have hm := ((autG_encoding_prop (G (rep (qmk i)))).symm γ).2
            convert hm using 1; ext ⟨a, b⟩
            exact (autG_encoding_prop_symm_apply (G (rep (qmk i))) γ a b).symm
        rw [himg] at hmem
        obtain ⟨c, hc0, hc1, hceq⟩ := exists_convexCombo_of_mem_convexHull_range hmem
        refine ⟨c, hc0, hc1, fun _ _ p ↦ ?_⟩
        have hp := congrFun hceq p
        simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hp
      · exact ⟨fun γ ↦ if γ = SimpleGraph.Iso.refl then 1 else 0,
          fun γ ↦ by dsimp; split_ifs <;> norm_num, by dsimp; simp,
          fun _ hr' ↦ absurd hr' hr⟩
    · exact ⟨fun γ ↦ if γ = SimpleGraph.Iso.refl then 1 else 0,
        fun γ ↦ by dsimp; split_ifs <;> norm_num, by dsimp; simp,
        fun hq' _ ↦ absurd hq' hq⟩
  let c : ∀ i j : ι, Aut i → ℝ := fun i j ↦ (hc_ex i j).choose
  have hc_nn (i j : ι) (γ : Aut i) : 0 ≤ c i j γ := (hc_ex i j).choose_spec.1 γ
  have hc_sum (i j : ι) : ∑ γ : Aut i, c i j γ = 1 := (hc_ex i j).choose_spec.2.1
  have hc_eq (i j : ι) (hq : qmk i = qmk j) (hr : 0 < rSum i j) (p) :
      ∑ γ : Aut i, c i j γ * pt i γ p = normBlock i j hq p :=
    (hc_ex i j).choose_spec.2.2 hq hr p
  let PermFam := ∀ q : Q, Equiv.Perm (ι_q q)
  let AutFam := ∀ i : ι, Aut i
  let τ (σ : PermFam) : Equiv.Perm ι :=
    { toFun := fun i ↦ (σ (qmk i) ⟨i, rfl⟩).1
      invFun := fun j ↦ ((σ (qmk j)).symm ⟨j, rfl⟩).1
      left_inv := fun i ↦ by
        dsimp only
        have hq : qmk (σ (qmk i) ⟨i, rfl⟩).1 = qmk i := (σ (qmk i) ⟨i, rfl⟩).2
        have hswap : ∀ (q' : Q) (hq' : q' = qmk i) (x : ι) (hx : qmk x = q'),
            ((σ q').symm ⟨x, hx⟩).1 = ((σ (qmk i)).symm ⟨x, hx.trans hq'⟩).1 := by
          intro q' hq'; subst hq'; exact fun _ _ ↦ rfl
        rw [hswap _ hq _ rfl]; exact congrArg Subtype.val ((σ (qmk i)).symm_apply_apply ⟨i, rfl⟩)
      right_inv := fun j ↦ by
        dsimp only
        have hq : qmk ((σ (qmk j)).symm ⟨j, rfl⟩).1 = qmk j := ((σ (qmk j)).symm ⟨j, rfl⟩).2
        have hswap : ∀ (q' : Q) (hq' : q' = qmk j) (x : ι) (hx : qmk x = q'),
            (σ q' ⟨x, hx⟩).1 = (σ (qmk j) ⟨x, hx.trans hq'⟩).1 := by
          intro q' hq'; subst hq'; exact fun _ _ ↦ rfl
        rw [hswap _ hq _ rfl]; exact congrArg Subtype.val ((σ (qmk j)).apply_symm_apply ⟨j, rfl⟩) }
  have hτ_qmk (σ : PermFam) (i : ι) : qmk (τ σ i) = qmk i := (σ (qmk i) ⟨i, rfl⟩).2
  have hτ_symm_qmk (σ : PermFam) (j : ι) : qmk ((τ σ).symm j) = qmk j :=
    ((σ (qmk j)).symm ⟨j, rfl⟩).2
  let Φ₁ (ψ : AutFam) : sigmaGraph G ≃g sigmaGraph G :=
    { toFun := fun ⟨i, u⟩ ↦ ⟨i, (hisoRep i).symm (ψ i (hisoRep i u))⟩
      invFun := fun ⟨i, u⟩ ↦ ⟨i, (hisoRep i).symm ((ψ i).symm (hisoRep i u))⟩
      left_inv := fun ⟨i, u⟩ ↦ by
        dsimp only [Aut]
        simp only [RelIso.apply_symm_apply, RelIso.symm_apply_apply]
      right_inv := fun ⟨i, u⟩ ↦ by
        dsimp only [Aut]
        simp only [RelIso.apply_symm_apply, RelIso.symm_apply_apply]
      map_rel_iff' := by
        rintro ⟨i, u⟩ ⟨j, v⟩
        dsimp only
        by_cases hij : i = j
        · subst hij
          change (sigmaGraph G).Adj
              ⟨i, (hisoRep i).symm (ψ i (hisoRep i u))⟩
              ⟨i, (hisoRep i).symm (ψ i (hisoRep i v))⟩ ↔
            (sigmaGraph G).Adj ⟨i, u⟩ ⟨i, v⟩
          rw [sigmaGraph_adj, sigmaGraph_adj, (hisoRep i).symm.map_rel_iff,
            (ψ i).map_rel_iff, (hisoRep i).map_rel_iff]
        · exact ⟨fun h ↦ absurd (sigmaGraph_adj_fst_eq h) hij,
            fun h ↦ absurd (sigmaGraph_adj_fst_eq h) hij⟩ }
  have hisoBetween_comp_heq : ∀ {a b c : ι} (hab : qmk a = qmk b) (hbc : qmk b = qmk c)
      (hc : c = a) (x : V a), HEq (isoBetween hbc (isoBetween hab x)) x := by
    intro a b c hab hbc hc x; subst hc; exact heq_of_eq (hisoBetween_symm hbc hab x)
  let Φ₂ (σ : PermFam) : sigmaGraph G ≃g sigmaGraph G :=
    { toFun := fun ⟨i, u⟩ ↦ ⟨τ σ i, isoBetween (hτ_qmk σ i).symm u⟩
      invFun := fun ⟨j, v⟩ ↦ ⟨(τ σ).symm j, isoBetween (hτ_symm_qmk σ j).symm v⟩
      left_inv := fun ⟨i, u⟩ ↦ by
        dsimp only
        exact Sigma.ext ((τ σ).symm_apply_apply i)
          (hisoBetween_comp_heq (hτ_qmk σ i).symm (hτ_symm_qmk σ (τ σ i)).symm
            ((τ σ).symm_apply_apply i) u)
      right_inv := fun ⟨j, v⟩ ↦ by
        dsimp only
        exact Sigma.ext ((τ σ).apply_symm_apply j)
          (hisoBetween_comp_heq (hτ_symm_qmk σ j).symm (hτ_qmk σ ((τ σ).symm j)).symm
            ((τ σ).apply_symm_apply j) v)
      map_rel_iff' := by
        rintro ⟨i, u⟩ ⟨j, v⟩
        dsimp only
        by_cases hij : i = j
        · subst hij
          change (sigmaGraph G).Adj
              ⟨τ σ i, isoBetween (hτ_qmk σ i).symm u⟩
              ⟨τ σ i, isoBetween (hτ_qmk σ i).symm v⟩ ↔
            (sigmaGraph G).Adj ⟨i, u⟩ ⟨i, v⟩
          rw [sigmaGraph_adj, sigmaGraph_adj,
            (isoBetween (hτ_qmk σ i).symm).map_rel_iff]
        · have hne : τ σ i ≠ τ σ j := fun h ↦ hij ((τ σ).injective h)
          exact ⟨fun h ↦ absurd (sigmaGraph_adj_fst_eq h) hne,
            fun h ↦ absurd (sigmaGraph_adj_fst_eq h) hij⟩ }
  let Φ (σ : PermFam) (ψ : AutFam) : sigmaGraph G ≃g sigmaGraph G :=
    (Φ₁ ψ).trans (Φ₂ σ)
  let W : (PermFam × AutFam) → ℝ :=
    fun p ↦ (∏ q : Q, w_q q (p.1 q)) * (∏ i : ι, c i (τ p.1 i) (p.2 i))
  let ptSig (p : PermFam × AutFam) : ((Σ i, V i) × (Σ i, V i)) → ℝ :=
    fun xy ↦ Equiv.Perm.permMatrix ℝ (Φ p.1 p.2).toEquiv xy.1 xy.2
  have hpt_mem : ∀ p, ptSig p ∈ MvPolynomial.zeroLocus ℝ (graphAutIdeal (sigmaGraph G)) :=
    fun p ↦ by
      have hm := ((autG_encoding_prop (sigmaGraph G)).symm (Φ p.1 p.2)).2
      convert hm using 1; ext ⟨a, b⟩
      exact (autG_encoding_prop_symm_apply (sigmaGraph G) (Φ p.1 p.2) a b).symm
  have hW_nn : ∀ p, 0 ≤ W p := fun p ↦ mul_nonneg (Finset.prod_nonneg fun q _ ↦ hw_nn q (p.1 q))
    (Finset.prod_nonneg fun i _ ↦ hc_nn i (τ p.1 i) (p.2 i))
  have hW_sum : ∑ p : PermFam × AutFam, W p = 1 := by
    rw [Fintype.sum_prod_type]
    have hinner (σ : PermFam) : ∑ ψ : AutFam, ∏ i : ι, c i (τ σ i) (ψ i) = 1 := by
      rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum]
      exact Finset.prod_eq_one fun i _ ↦ hc_sum i (τ σ i)
    simp_rw [W, ← Finset.mul_sum, hinner, mul_one]
    rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum]
    exact Finset.prod_eq_one fun q _ ↦ hw_sum q
  refine mem_convexHull_of_exists_fintype W ptSig hW_nn hW_sum hpt_mem ?_
  ext ⟨⟨i₀, u₀⟩, ⟨j₀, v₀⟩⟩
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ptSig, W]
  rw [Fintype.sum_prod_type]
  by_cases hq : qmk i₀ = qmk j₀
  · have hΦ_iff (σ : PermFam) (ψ : AutFam) :
        Φ σ ψ ⟨i₀, u₀⟩ = ⟨j₀, v₀⟩ ↔
          τ σ i₀ = j₀ ∧ ψ i₀ (hisoRep i₀ u₀) = hisoRep i₀ ((isoBetween hq).symm v₀) := by
      change (⟨τ σ i₀, isoBetween (hτ_qmk σ i₀).symm ((hisoRep i₀).symm (ψ i₀ (hisoRep i₀ u₀)))⟩ :
        Σ k, V k) = ⟨j₀, v₀⟩ ↔ _
      constructor
      · intro heq
        have hτ : τ σ i₀ = j₀ := congrArg Sigma.fst heq
        refine ⟨hτ, ?_⟩
        subst hτ
        have hv : isoBetween (hτ_qmk σ i₀).symm ((hisoRep i₀).symm (ψ i₀ (hisoRep i₀ u₀))) = v₀ :=
          eq_of_heq (Sigma.mk.inj heq).2
        have hv' := congrArg (isoBetween hq).symm hv
        rw [RelIso.symm_apply_apply] at hv'
        simpa only [RelIso.apply_symm_apply] using congrArg (hisoRep i₀) hv'
      · rintro ⟨hτ, hψ⟩; subst hτ
        refine Sigma.ext rfl (heq_of_eq ?_)
        dsimp only
        have hv : (hisoRep i₀).symm (ψ i₀ (hisoRep i₀ u₀)) = (isoBetween hq).symm v₀ := by
          simpa only [RelIso.symm_apply_apply] using congrArg (hisoRep i₀).symm hψ
        change isoBetween hq ((hisoRep i₀).symm (ψ i₀ (hisoRep i₀ u₀))) = v₀
        rw [hv, RelIso.apply_symm_apply]
    have hinner (σ : PermFam) :
        (∑ ψ : AutFam, ((∏ q, w_q q (σ q)) * ∏ i, c i (τ σ i) (ψ i)) *
          (Equiv.Perm.permMatrix ℝ (Φ σ ψ).toEquiv ⟨i₀, u₀⟩ ⟨j₀, v₀⟩)) =
        (∏ q, w_q q (σ q)) *
          if τ σ i₀ = j₀ then
            ∑ γ : Aut i₀, c i₀ j₀ γ *
              pt i₀ γ (hisoRep i₀ u₀, hisoRep i₀ ((isoBetween hq).symm v₀))
          else 0 := by
      simp_rw [mul_assoc, ← Finset.mul_sum]; congr 1
      by_cases hτ : τ σ i₀ = j₀
      · simp only [hτ, ↓reduceIte]
        have hterm : ∀ ψ : AutFam,
            Equiv.Perm.permMatrix ℝ (Φ σ ψ).toEquiv ⟨i₀, u₀⟩ ⟨j₀, v₀⟩ =
              pt i₀ (ψ i₀) (hisoRep i₀ u₀, hisoRep i₀ ((isoBetween hq).symm v₀)) := fun ψ ↦ by
          simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
            Option.mem_def, Option.some.injEq, RelIso.coe_fn_toEquiv, pt, hΦ_iff σ ψ, hτ, true_and]
        simp_rw [hterm]
        rw [sum_pi_prod_mul (fun i γ ↦ c i (τ σ i) γ) (fun i ↦ hc_sum i (τ σ i)) i₀
          (fun γ : Aut i₀ ↦ pt i₀ γ (hisoRep i₀ u₀, hisoRep i₀ ((isoBetween hq).symm v₀))), hτ]
      · simp only [hτ, ↓reduceIte]
        refine Finset.sum_eq_zero fun ψ _ ↦ ?_
        have hne : Φ σ ψ ⟨i₀, u₀⟩ ≠ ⟨j₀, v₀⟩ := fun h ↦ hτ ((hΦ_iff σ ψ).mp h).1
        simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, hne]
    simp_rw [hinner]
    let q₀ := qmk i₀
    let a₀ : ι_q q₀ := ⟨i₀, rfl⟩
    let b₀ : ι_q q₀ := ⟨j₀, hq.symm⟩
    have hτ_iff (σ : PermFam) : τ σ i₀ = j₀ ↔ σ q₀ a₀ = b₀ := by
      dsimp only [a₀, b₀]
      exact ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
    let val := ∑ γ : Aut i₀, c i₀ j₀ γ *
      pt i₀ γ (hisoRep i₀ u₀, hisoRep i₀ ((isoBetween hq).symm v₀))
    have houter : (∑ σ : PermFam, (∏ q, w_q q (σ q)) *
        (if τ σ i₀ = j₀ then val else 0)) =
        ∑ τ' : Equiv.Perm (ι_q q₀), w_q q₀ τ' * (if τ' a₀ = b₀ then val else 0) := by
      have hconv : ∀ σ : PermFam, (if τ σ i₀ = j₀ then val else 0) =
          (fun τ' : Equiv.Perm (ι_q q₀) ↦ if τ' a₀ = b₀ then val else 0) (σ q₀) :=
        fun σ ↦ by simp [hτ_iff σ]
      simp_rw [hconv]
      exact sum_pi_prod_mul w_q hw_sum q₀
        (fun τ' : Equiv.Perm (ι_q q₀) ↦ if τ' a₀ = b₀ then val else 0)
    rw [houter]
    have hsum_τ : (∑ τ' : Equiv.Perm (ι_q q₀), w_q q₀ τ' * (if τ' a₀ = b₀ then val else 0)) =
        rSum i₀ j₀ * val := by
      have hrewrite : ∀ τ' : Equiv.Perm (ι_q q₀),
          w_q q₀ τ' * (if τ' a₀ = b₀ then val else 0) =
            (w_q q₀ τ' * Equiv.Perm.permMatrix ℝ τ' a₀ b₀) * val := fun τ' ↦ by
        simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
          Option.mem_def, Option.some.injEq]
        split_ifs <;> ring
      simp_rw [hrewrite, ← Finset.sum_mul, hw_eq q₀ a₀ b₀]; rfl
    rw [hsum_τ]
    have hr_nn : 0 ≤ rSum i₀ j₀ := Finset.sum_nonneg fun v _ ↦ hP'.2.2.2 ⟨i₀, vBase i₀⟩ ⟨j₀, v⟩
    rcases eq_or_lt_of_le hr_nn with hr0 | hr_pos
    · have hr0' : ∑ v : V j₀, B i₀ j₀ u₀ v = 0 := by rw [hrSum_eq, ← hr0]
      have hB0 : B i₀ j₀ u₀ v₀ = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun v _ ↦ hP'.2.2.2 ⟨i₀, u₀⟩ ⟨j₀, v⟩)).mp hr0' v₀
          (Finset.mem_univ v₀)
      change rSum i₀ j₀ * val = B i₀ j₀ u₀ v₀
      rw [← hr0, zero_mul, hB0]
    · dsimp only [val]
      rw [hc_eq i₀ j₀ hq hr_pos]
      change rSum i₀ j₀ * ((rSum i₀ j₀)⁻¹ * B i₀ j₀ ((hisoRep i₀).symm (hisoRep i₀ u₀))
        ((isoBetween hq) ((hisoRep i₀).symm (hisoRep i₀ ((isoBetween hq).symm v₀))))) =
          P (⟨i₀, u₀⟩, ⟨j₀, v₀⟩)
      simp only [RelIso.symm_apply_apply, RelIso.apply_symm_apply]
      rw [← mul_assoc, mul_inv_cancel₀ hr_pos.ne', one_mul]; rfl
  · have hzero_entry : P (⟨i₀, u₀⟩, ⟨j₀, v₀⟩) = 0 :=
      hzero i₀ j₀ ⟨fun e ↦ hq (Quotient.sound ⟨e⟩)⟩ u₀ v₀
    rw [hzero_entry]
    refine Finset.sum_eq_zero fun σ _ ↦ Finset.sum_eq_zero fun ψ _ ↦ ?_
    have hne : Φ σ ψ ⟨i₀, u₀⟩ ≠ ⟨j₀, v₀⟩ := fun heq ↦ by
      have hfst : τ σ i₀ = j₀ := congrArg Sigma.fst heq
      exact hq ((hτ_qmk σ i₀).symm.trans (hfst ▸ rfl))
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, hne]

/-- **Theorem `compactinsideexact`, Part 2 (`ejc.tex:884-886`, general finite `m`)**:
Any finite disjoint union `sigmaGraph G` of connected `k`-regular compact graphs is
exact. -/
theorem isExactGraph_sigma {ι : Type*} [Fintype ι] {V : ι → Type*}
    [∀ i, Fintype (V i)] (G : ∀ i, SimpleGraph (V i))
    [∀ i, DecidableRel (G i).Adj] [DecidableRel (sigmaGraph G).Adj] {k : ℕ}
    (hconn : ∀ i, (G i).Connected) (hreg : ∀ i, (G i).IsRegularOfDegree k)
    (hcomp : ∀ i, IsCompactGraph (G i)) : IsExactGraph (sigmaGraph G) := by
  classical
  rw [isExactGraph_iff_isTwoLevel]
  refine Optimization.SumOfSquares.isTwoLevel_of_eq_affineSubspace_inter_unitCube ?_ ?_
  · intro P hP p; exact (mem_zeroLocus_graphAutIdeal_iff.mp hP).2.2.2 p.1 p.2
  · let L : AffineSubspace ℝ (((Σ i, V i) × (Σ i, V i)) → ℝ) :=
      { carrier := {P | P ∈ (tinhoferAffineSubspace (sigmaGraph G) : Set _) ∧
          ∀ i j : ι, IsEmpty (G i ≃g G j) → ∀ (u : V i) (v : V j), P (⟨i, u⟩, ⟨j, v⟩) = 0}
        smul_vsub_vadd_mem' := fun c p₁ p₂ p₃ hp₁ hp₂ hp₃ ↦
          ⟨(tinhoferAffineSubspace (sigmaGraph G)).smul_vsub_vadd_mem c
              hp₁.1 hp₂.1 hp₃.1,
            fun i j hne u v ↦ by
              simp only [vsub_eq_sub, vadd_eq_add, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
                smul_eq_mul, Set.mem_ofPred_eq] at hp₁ hp₂ hp₃ ⊢
              rw [hp₁.2 i j hne u v, hp₂.2 i j hne u v, hp₃.2 i j hne u v]
              ring⟩ }
    refine ⟨L, ?_⟩
    rw [← tinhoferIntHull_eq_convexHull_zeroLocus,
      tinhoferIntHull_sigma_eq G hconn hreg hcomp,
      tinhoferPolytope_eq_affineSubspace_inter_unitCube]
    ext P
    simp only [Set.mem_inter_iff, SetLike.mem_coe, L]
    exact ⟨fun ⟨⟨hP, hzero⟩, hcube⟩ ↦ ⟨⟨hP, hcube⟩, hzero⟩,
      fun ⟨⟨hP, hcube⟩, hzero⟩ ↦ ⟨⟨hP, hzero⟩, hcube⟩⟩

/-- **Theorem `compactinsideexact`, Part 2 compactness criterion (`ejc.tex:884-886`)**:
A finite disjoint union `sigmaGraph G` of connected `k`-regular compact graphs is compact
if and only if all components `G i` are pairwise isomorphic. -/
theorem isCompactGraph_sigma_iff {ι : Type*} [Fintype ι] {V : ι → Type*}
    [∀ i, Fintype (V i)] (G : ∀ i, SimpleGraph (V i))
    [∀ i, DecidableRel (G i).Adj] [DecidableRel (sigmaGraph G).Adj] {k : ℕ}
    (hconn : ∀ i, (G i).Connected) (hreg : ∀ i, (G i).IsRegularOfDegree k)
    (hcomp : ∀ i, IsCompactGraph (G i)) :
    IsCompactGraph (sigmaGraph G) ↔ ∀ i j : ι, Nonempty (G i ≃g G j) := by
  classical
  constructor
  · intro hcs i j
    by_contra hnot
    have hne : IsEmpty (G i ≃g G j) := ⟨fun e ↦ hnot ⟨e⟩⟩
    have hij : i ≠ j := fun heq ↦ hnot ⟨heq ▸ SimpleGraph.Iso.refl⟩
    let n₁ : ℝ := Fintype.card (V i); let n₂ : ℝ := Fintype.card (V j)
    have hn₁ : 0 < n₁ := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr (hconn i).nonempty)
    have hn₂ : 0 < n₂ := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr (hconn j).nonempty)
    let α : ℝ := 1 / (n₁ + n₂)
    have hα_pos : 0 < α := by positivity
    have h1a : 1 - n₂ * α = n₁ / (n₁ + n₂) := by simp only [α]; field_simp; ring
    have h1b : 1 - n₁ * α = n₂ / (n₁ + n₂) := by simp only [α]; field_simp; ring
    let P : ((Σ l, V l) × (Σ l, V l)) → ℝ := fun ⟨x, y⟩ ↦
      if x.1 = i ∧ y.1 = i then (if x = y then 1 - n₂ * α else 0)
      else if x.1 = i ∧ y.1 = j then α
      else if x.1 = j ∧ y.1 = i then α
      else if x.1 = j ∧ y.1 = j then (if x = y then 1 - n₁ * α else 0)
      else if x = y then 1 else 0
    have hP_mem : P ∈ tinhoferPolytope (sigmaGraph G) := by
      rw [mem_tinhoferPolytope_iff]
      have hdeg_r : ∀ (l : ι) (x : V l),
          (∑ y : V l, if (G l).Adj x y then α else 0) = α * k := fun l x ↦ by
        have h := (G l).degree_eq_sum_if_adj (R := ℝ) x; rw [hreg l x] at h
        rw [show (∑ y, if (G l).Adj x y then α else 0) =
            α * ∑ y, if (G l).Adj x y then (1 : ℝ) else 0 by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ ↦ by split_ifs <;> ring, ← h]
      have hdeg_l : ∀ (l : ι) (x : V l),
          (∑ y : V l, if (G l).Adj y x then α else 0) = α * k := fun l x ↦ by
        have h := (G l).degree_eq_sum_if_adj (R := ℝ) x; rw [hreg l x] at h
        rw [show (∑ y, if (G l).Adj y x then α else 0) =
            α * ∑ y, if (G l).Adj x y then (1 : ℝ) else 0 by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ ↦ ?_
          simp only [(G l).adj_comm]; split_ifs <;> ring, ← h]
      have hsum_ij : ∀ (f : ι → ℝ), (∀ l, l ≠ i → l ≠ j → f l = 0) →
          ∑ l : ι, f l = f i + f j := fun f hf ↦ by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
          Finset.sum_eq_zero fun l hl ↦
            hf l (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
              (Finset.mem_erase.mp hl).1, add_zero]
      refine ⟨Matrix.ext fun ⟨l₁, u⟩ ⟨l₂, v⟩ ↦ ?_, fun ⟨l₂, v⟩ ↦ ?_, fun ⟨l₁, u⟩ ↦ ?_,
          fun ⟨l₁, u⟩ ⟨l₂, v⟩ ↦ ?_⟩
      · simp only [Matrix.mul_apply, Matrix.of_apply, SimpleGraph.adjMatrix_apply,
          Fintype.sum_sigma]
        have hl : (∑ x : ι, ∑ y : V x, P (⟨l₁, u⟩, ⟨x, y⟩) *
            if (sigmaGraph G).Adj ⟨x, y⟩ ⟨l₂, v⟩ then (1 : ℝ) else 0) =
            ∑ y : V l₂, P (⟨l₁, u⟩, ⟨l₂, y⟩) * if (G l₂).Adj y v then (1 : ℝ) else 0 := by
          rw [Finset.sum_eq_single l₂]
          · simp [sigmaGraph_adj]
          · intro x _ hxl; exact Finset.sum_eq_zero fun y _ ↦ by
              have hna : ¬ (sigmaGraph G).Adj ⟨x, y⟩ ⟨l₂, v⟩ :=
                fun h ↦ hxl (sigmaGraph_adj_fst_eq h)
              simp [hna]
          · intro hl; exact absurd (Finset.mem_univ l₂) hl
        have hr : (∑ x : ι, ∑ y : V x, (if (sigmaGraph G).Adj ⟨l₁, u⟩ ⟨x, y⟩ then
            (1 : ℝ) else 0) * P (⟨x, y⟩, ⟨l₂, v⟩)) =
            ∑ y : V l₁, (if (G l₁).Adj u y then (1 : ℝ) else 0) * P (⟨l₁, y⟩, ⟨l₂, v⟩) := by
          rw [Finset.sum_eq_single l₁]
          · simp [sigmaGraph_adj]
          · intro x _ hxl; exact Finset.sum_eq_zero fun y _ ↦ by
              have hna : ¬ (sigmaGraph G).Adj ⟨l₁, u⟩ ⟨x, y⟩ :=
                fun h ↦ hxl (sigmaGraph_adj_fst_eq h).symm
              simp [hna]
          · intro hl; exact absurd (Finset.mem_univ l₁) hl
        rw [hl, hr]
        by_cases h1i : l₁ = i
        · subst l₁
          by_cases h2i : l₂ = i
          · subst l₂
            rw [Finset.sum_eq_single u (fun y _ hy ↦ by simp [P, hy.symm])
                (fun hu ↦ absurd (Finset.mem_univ u) hu),
              Finset.sum_eq_single v (fun y _ hy ↦ by simp [P, hy])
                (fun hv ↦ absurd (Finset.mem_univ v) hv)]
            simp [P]
          · by_cases h2j : l₂ = j
            · subst l₂
              simp [P, hij.symm, mul_ite, ite_mul, hdeg_l j v, hdeg_r i u]
            · simp [P, hij, h2i, Ne.symm h2i, h2j]
        · by_cases h1j : l₁ = j
          · subst l₁
            by_cases h2i : l₂ = i
            · subst l₂
              simp [P, hij, hij.symm, mul_ite, ite_mul, hdeg_l i v, hdeg_r j u]
            · by_cases h2j : l₂ = j
              · subst l₂
                rw [Finset.sum_eq_single u (fun y _ hy ↦ by simp [P, hij.symm, hy.symm])
                    (fun hu ↦ absurd (Finset.mem_univ u) hu),
                  Finset.sum_eq_single v (fun y _ hy ↦ by simp [P, hij.symm, hy])
                    (fun hv ↦ absurd (Finset.mem_univ v) hv)]
                simp [P, hij.symm]
              · simp [P, hij.symm, h2i, h2j, Ne.symm h2j]
          · by_cases h12 : l₁ = l₂
            · subst l₁
              rw [Finset.sum_eq_single u (fun y _ hy ↦ by simp [P, h1i, h1j, hy.symm])
                  (fun hu ↦ absurd (Finset.mem_univ u) hu),
                Finset.sum_eq_single v (fun y _ hy ↦ by simp [P, h1i, h1j, hy])
                  (fun hv ↦ absurd (Finset.mem_univ v) hv)]
              simp [P, h1i, h1j]
            · simp [P, h1i, h1j, h12]
      · rw [Fintype.sum_sigma]
        by_cases h2i : l₂ = i
        · subst l₂
          rw [hsum_ij _ fun l hli hlj ↦ Finset.sum_eq_zero fun u _ ↦ by
            simp [P, hli, hlj]]
          simp [P, hij, hij.symm, Finset.sum_const, nsmul_eq_mul, n₂]
        · by_cases h2j : l₂ = j
          · subst l₂
            rw [hsum_ij _ fun l hli hlj ↦ Finset.sum_eq_zero fun u _ ↦ by
              simp [P, hli, hlj, hij.symm]]
            simp [P, hij.symm, Finset.sum_const, nsmul_eq_mul, n₁]
          · rw [Finset.sum_eq_single l₂]
            · simp [P, h2i, h2j]
            · intro l _ hll; exact Finset.sum_eq_zero fun u _ ↦ by
                simp [P, h2i, h2j, hll]
            · intro hl; exact absurd (Finset.mem_univ l₂) hl
      · rw [Fintype.sum_sigma]
        by_cases h1i : l₁ = i
        · subst l₁
          rw [hsum_ij _ fun l hli hlj ↦ Finset.sum_eq_zero fun v _ ↦ by
            simp [P, hli, hlj, hli.symm, hij]]
          simp [P, hij.symm, Finset.sum_const, nsmul_eq_mul, n₂]
        · by_cases h1j : l₁ = j
          · subst l₁
            rw [hsum_ij _ fun l hli hlj ↦ Finset.sum_eq_zero fun v _ ↦ by
              simp [P, hli, hlj, hlj.symm, hij.symm]]
            simp [P, hij, hij.symm, Finset.sum_const, nsmul_eq_mul, n₁]
          · rw [Finset.sum_eq_single l₁]
            · simp [P, h1i, h1j]
            · intro l _ hll; exact Finset.sum_eq_zero fun v _ ↦ by
                simp [P, h1i, h1j, hll.symm]
            · intro hl; exact absurd (Finset.mem_univ l₁) hl
      · dsimp [P]; split_ifs <;> [rw [h1a]; exact le_rfl; exact hα_pos.le; exact hα_pos.le;
          rw [h1b]; exact le_rfl; exact zero_le_one; exact le_rfl] <;> positivity
    obtain ⟨u₀⟩ := (hconn i).nonempty; obtain ⟨v₀⟩ := (hconn j).nonempty
    have h0 := zeroLocus_sigma_block_zero_of_not_iso hconn ((isCompactGraph_iff.mp hcs) ▸ hP_mem)
      hne u₀ v₀
    dsimp [P] at h0; simp [hij.symm] at h0; linarith
  · intro hall
    rw [isCompactGraph_iff, tinhoferIntHull_sigma_eq G hconn hreg hcomp]
    ext P
    exact ⟨fun hP ↦ ⟨hP, fun i j hne _ _ ↦ hne.elim (hall i j).some⟩, fun hP ↦ hP.1⟩

universe u₁ u₂

private def boolSigmaV (V₁ : Type u₁) (V₂ : Type u₂) : Bool → Type (max u₁ u₂)
  | false => ULift.{u₁} V₂
  | true => ULift.{u₂} V₁

private def boolSigmaG {V₁ : Type u₁} {V₂ : Type u₂}
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) : ∀ b, SimpleGraph (boolSigmaV V₁ V₂ b)
  | false => G₂.comap ULift.down
  | true => G₁.comap ULift.down

private def sumIsoSigmaBool {V₁ : Type u₁} {V₂ : Type u₂}
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    (G₁ ⊕g G₂) ≃g sigmaGraph (boolSigmaG G₁ G₂) where
  toFun
    | .inl u => ⟨true, ⟨u⟩⟩
    | .inr v => ⟨false, ⟨v⟩⟩
  invFun
    | ⟨true, u⟩ => .inl u.down
    | ⟨false, v⟩ => .inr v.down
  left_inv
    | .inl _ => rfl
    | .inr _ => rfl
  right_inv
    | ⟨true, ⟨_⟩⟩ => rfl
    | ⟨false, ⟨_⟩⟩ => rfl
  map_rel_iff' := by
    rintro (u | v) (u' | v')
    · exact sigmaGraph_adj (boolSigmaG G₁ G₂) (i := true) (ULift.up u) (ULift.up u')
    · refine ⟨fun h ↦ Bool.noConfusion (sigmaGraph_adj_fst_eq h), fun h ↦ ?_⟩
      rw [SimpleGraph.sum_adj] at h; exact False.elim h
    · refine ⟨fun h ↦ Bool.noConfusion (sigmaGraph_adj_fst_eq h), fun h ↦ ?_⟩
      rw [SimpleGraph.sum_adj] at h; exact False.elim h
    · exact sigmaGraph_adj (boolSigmaG G₁ G₂) (i := false) (ULift.up v) (ULift.up v')

private def uliftComapIso {V : Type u₁} (G : SimpleGraph V) :
    G.comap (ULift.down : ULift.{u₂} V → V) ≃g G where
  toEquiv := Equiv.ulift
  map_rel_iff' := Iff.rfl

private lemma boolSigma_props {V₁ : Type u₁} {V₂ : Type u₂} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    [∀ b, Fintype (boolSigmaV V₁ V₂ b)] [∀ b, DecidableRel (boolSigmaG G₁ G₂ b).Adj]
    {k : ℕ} (hc₁ : G₁.Connected) (hc₂ : G₂.Connected)
    (hr₁ : G₁.IsRegularOfDegree k) (hr₂ : G₂.IsRegularOfDegree k)
    (hcp₁ : IsCompactGraph G₁) (hcp₂ : IsCompactGraph G₂) :
    (∀ b, (boolSigmaG G₁ G₂ b).Connected) ∧
    (∀ b, (boolSigmaG G₁ G₂ b).IsRegularOfDegree k) ∧
      (∀ b, IsCompactGraph (boolSigmaG G₁ G₂ b)) := by
  let eT : boolSigmaG G₁ G₂ true ≃g G₁ := uliftComapIso.{u₁, u₂} G₁
  let eF : boolSigmaG G₁ G₂ false ≃g G₂ := uliftComapIso.{u₂, u₁} G₂
  refine ⟨fun b ↦ ?_, fun b ↦ ?_, fun b ↦ ?_⟩
  · cases b
    · exact eF.symm.connected_iff.mp hc₂
    · exact eT.symm.connected_iff.mp hc₁
  · cases b
    · intro v; rw [← eF.degree_eq v]; exact hr₂ (eF v)
    · intro v; rw [← eT.degree_eq v]; exact hr₁ (eT v)
  · cases b
    · exact (isCompactGraph_iff_of_iso eF).mpr hcp₂
    · exact (isCompactGraph_iff_of_iso eT).mpr hcp₁

/-- **Theorem `compactinsideexact`, Part 2 (`m = 2`)**: for any two connected `k`-regular compact
graphs `G₁, G₂`, the disjoint union `G₁ ⊕g G₂` is always exact. -/
theorem isExactGraph_sum {V₁ : Type u₁} {V₂ : Type u₂} [Fintype V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] [DecidableRel (G₁ ⊕g G₂).Adj] {k : ℕ}
    (hconn₁ : G₁.Connected) (hconn₂ : G₂.Connected)
    (hreg₁ : G₁.IsRegularOfDegree k) (hreg₂ : G₂.IsRegularOfDegree k)
    (hcomp₁ : IsCompactGraph G₁) (hcomp₂ : IsCompactGraph G₂) : IsExactGraph (G₁ ⊕g G₂) := by
  let G := boolSigmaG G₁ G₂
  let : ∀ b, Fintype (boolSigmaV V₁ V₂ b)
    | false => (inferInstance : Fintype (ULift.{u₁} V₂))
    | true => (inferInstance : Fintype (ULift.{u₂} V₁))
  let : ∀ b, DecidableRel (G b).Adj := fun _ ↦ Classical.decRel _
  let : DecidableRel (sigmaGraph G).Adj := Classical.decRel _
  obtain ⟨hc, hr, hcp⟩ := boolSigma_props hconn₁ hconn₂ hreg₁ hreg₂ hcomp₁ hcomp₂
  exact (isExactGraph_iff_of_iso (sumIsoSigmaBool G₁ G₂)).mpr (isExactGraph_sigma G hc hr hcp)

/-- **Theorem `compactinsideexact`, Part 2 (`m = 2` compactness)**: `G₁ ⊕g G₂` is compact if
and only if `G₁ ≃g G₂`. -/
theorem isCompactGraph_sum_iff {V₁ : Type u₁} {V₂ : Type u₂} [Fintype V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] [DecidableRel (G₁ ⊕g G₂).Adj] {k : ℕ}
    (hconn₁ : G₁.Connected) (hconn₂ : G₂.Connected)
    (hreg₁ : G₁.IsRegularOfDegree k) (hreg₂ : G₂.IsRegularOfDegree k)
    (hcomp₁ : IsCompactGraph G₁) (hcomp₂ : IsCompactGraph G₂) :
    IsCompactGraph (G₁ ⊕g G₂) ↔ Nonempty (G₁ ≃g G₂) := by
  let G := boolSigmaG G₁ G₂
  let : ∀ b, Fintype (boolSigmaV V₁ V₂ b)
    | false => (inferInstance : Fintype (ULift.{u₁} V₂))
    | true => (inferInstance : Fintype (ULift.{u₂} V₁))
  let : ∀ b, DecidableRel (G b).Adj := fun _ ↦ Classical.decRel _
  let : DecidableRel (sigmaGraph G).Adj := Classical.decRel _
  obtain ⟨hc, hr, hcp⟩ := boolSigma_props hconn₁ hconn₂ hreg₁ hreg₂ hcomp₁ hcomp₂
  rw [isCompactGraph_iff_of_iso (sumIsoSigmaBool G₁ G₂), isCompactGraph_sigma_iff G hc hr hcp]
  let eT : boolSigmaG G₁ G₂ true ≃g G₁ := uliftComapIso.{u₁, u₂} G₁
  let eF : boolSigmaG G₁ G₂ false ≃g G₂ := uliftComapIso.{u₂, u₁} G₂
  refine ⟨fun h ↦ let ⟨e⟩ := h true false; ⟨eT.symm.trans (e.trans eF)⟩, fun ⟨e⟩ b₁ b₂ ↦ ?_⟩
  cases b₁ <;> cases b₂
  · exact ⟨SimpleGraph.Iso.refl⟩
  · exact ⟨eF.trans (e.symm.trans eT.symm)⟩
  · exact ⟨eT.trans (e.trans eF.symm)⟩
  · exact ⟨SimpleGraph.Iso.refl⟩

end GeneralSigma

end Papers.arxiv_1002_4435
