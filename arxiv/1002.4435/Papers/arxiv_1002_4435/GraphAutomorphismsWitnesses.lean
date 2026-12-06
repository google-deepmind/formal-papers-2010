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

public import PaperLib.Combinatorics.GraphMinor.Subdivision.Subcubic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Papers.arxiv_1002_4435.GraphAutomorphisms
public import Papers.arxiv_1002_4435.GraphAutomorphismsUnions

import Mathlib.Analysis.Convex.Birkhoff
import Mathlib.Data.Matrix.Block
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Concrete Compact, Exact, and Non-Compact Graph Witnesses (Section 4)

Formalization of concrete graph witnesses for Section 4 (`ejc.tex:805, 879`) from J. A. De Loera,
C. Hillar, P. N. Malkin, and M. Omar, *"Recognizing Graph Theoretic Properties with Polynomial
Ideals"* (`arXiv:1002.4435v1`):

1. **`isCompactGraph_top`**: every finite complete graph `(⊤ : SimpleGraph V)` is compact.
2. **`isCompactGraph_k22`**: the `4`-cycle `completeBipartiteGraph (Fin 2) (Fin 2)` is compact.
3. **`witness_k3_sum_c4`**: `K_3 ⊕g C_4` is exact yet not compact (`ejc.tex:879`).
4. **`not_isCompactGraph_petersenGraph`**: the Petersen graph is not compact (`ejc.tex:805`).

All declarations live in `namespace Papers.arxiv_1002_4435` under standard Lean axioms.
-/

public section

namespace Papers.arxiv_1002_4435

section Witnesses

/-- Local decidable adjacency for `completeBipartiteGraph V W`. -/
local instance instDecidableRelCompleteBipartiteAdj {V W : Type*} :
    DecidableRel (completeBipartiteGraph V W).Adj := fun u v ↦
  decidable_of_iff (u.isLeft = true ∧ v.isRight = true ∨ u.isRight = true ∧ v.isLeft = true)
    (Eq.to_iff (completeBipartiteGraph_adj V W u v).symm)

/-- Local decidable adjacency for the disjoint union `G₁ ⊕g G₂`. -/
local instance instDecidableRelSumAdj {V₁ V₂ : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] :
    DecidableRel (G₁ ⊕g G₂).Adj := fun u v ↦
  match u, v with
  | .inl u₁, .inl v₁ => decidable_of_iff (G₁.Adj u₁ v₁) SimpleGraph.sum_adj_inl.symm
  | .inr u₂, .inr v₂ => decidable_of_iff (G₂.Adj u₂ v₂) SimpleGraph.sum_adj_inr.symm
  | .inl _, .inr _ => isFalse (fun h ↦ by rw [SimpleGraph.sum_adj] at h; exact h)
  | .inr _, .inl _ => isFalse (fun h ↦ by rw [SimpleGraph.sum_adj] at h; exact h)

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

/-- Every complete graph `(⊤ : SimpleGraph V)` is compact by Birkhoff's theorem. -/
theorem isCompactGraph_top {V : Type*} [Fintype V] [DecidableEq V] :
    IsCompactGraph (⊤ : SimpleGraph V) := by
  classical
  rw [isCompactGraph_iff]
  refine Set.Subset.antisymm ?_ (tinhoferIntHull_subset_tinhoferPolytope (⊤ : SimpleGraph V))
  intro P hP; rw [mem_tinhoferPolytope_iff_doublyStochastic] at hP
  obtain ⟨w, hw_nn, hw_sum, hw_eq⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hP.1
  rw [tinhoferIntHull_eq_convexHull_zeroLocus]
  let pt : Equiv.Perm V → ((V × V) → ℝ) := fun σ p ↦ Equiv.Perm.permMatrix ℝ σ p.1 p.2
  have hpt_mem : ∀ σ : Equiv.Perm V,
      pt σ ∈ MvPolynomial.zeroLocus ℝ (graphAutIdeal (⊤ : SimpleGraph V)) := fun σ ↦ by
    let φ : (⊤ : SimpleGraph V) ≃g (⊤ : SimpleGraph V) :=
      ⟨σ, fun {a b} ↦ by simp [σ.injective.eq_iff]⟩
    have hm := ((autG_encoding_prop (⊤ : SimpleGraph V)).symm φ).2
    convert hm using 1; ext ⟨i, j⟩
    exact (autG_encoding_prop_symm_apply (⊤ : SimpleGraph V) φ i j).symm
  refine mem_convexHull_of_exists_fintype w pt hw_nn hw_sum hpt_mem ?_; ext ⟨i, j⟩
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, pt]
  have hij := congrArg (fun M : Matrix V V ℝ ↦ M i j) hw_eq
  simpa only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply] using hij

private def k22DiagIso (σ₁ σ₂ : Equiv.Perm (Fin 2)) :
    completeBipartiteGraph (Fin 2) (Fin 2) ≃g completeBipartiteGraph (Fin 2) (Fin 2) where
  toEquiv := Equiv.sumCongr σ₁ σ₂
  map_rel_iff' := by rintro (a | a) (b | b) <;> simp

private def k22SwapIso (σ₁ σ₂ : Equiv.Perm (Fin 2)) :
    completeBipartiteGraph (Fin 2) (Fin 2) ≃g completeBipartiteGraph (Fin 2) (Fin 2) where
  toEquiv := (Equiv.sumCongr σ₁ σ₂).trans (Equiv.sumComm (Fin 2) (Fin 2))
  map_rel_iff' := by rintro (a | a) (b | b) <;> simp

/-- The `4`-cycle `completeBipartiteGraph (Fin 2) (Fin 2)` is compact. -/
theorem isCompactGraph_k22 : IsCompactGraph (completeBipartiteGraph (Fin 2) (Fin 2)) := by
  classical
  let C₄ := completeBipartiteGraph (Fin 2) (Fin 2)
  rw [isCompactGraph_iff]
  refine Set.Subset.antisymm ?_ (tinhoferIntHull_subset_tinhoferPolytope C₄)
  intro P hP; have hP' := mem_tinhoferPolytope_iff.mp hP
  let M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ := Matrix.of fun r c ↦ P (r, c)
  let A := M.toBlocks₁₁; let B := M.toBlocks₁₂; let C := M.toBlocks₂₁; let D := M.toBlocks₂₂
  let J₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
  have hC4_adj : C₄.adjMatrix ℝ = Matrix.fromBlocks 0 J₂ J₂ 0 := by
    ext (i | i) (j | j) <;> simp [C₄, J₂, Matrix.fromBlocks, SimpleGraph.adjMatrix_apply]
  have hblk : Matrix.fromBlocks A B C D * Matrix.fromBlocks 0 J₂ J₂ 0 =
      Matrix.fromBlocks 0 J₂ J₂ 0 * Matrix.fromBlocks A B C D := by
    rw [Matrix.fromBlocks_toBlocks M, ← hC4_adj]; exact hP'.1
  simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    Matrix.fromBlocks_inj] at hblk
  rcases hblk with ⟨hBC, hAD, hDA, hCB⟩
  let lam : ℝ := B 0 0 + B 0 1
  have hB_row : ∀ i : Fin 2, B i 0 + B i 1 = lam := fun i ↦ by
    have hi := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℝ ↦ X i 0) hBC
    have h0 := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℝ ↦ X 0 0) hBC
    simp only [Matrix.mul_apply, J₂, Matrix.of_apply, mul_one, one_mul, Fin.sum_univ_two] at hi h0
    linarith
  have hC_col : ∀ j : Fin 2, C 0 j + C 1 j = lam := fun j ↦ by
    have hj := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℝ ↦ X 0 j) hBC
    have h0 := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℝ ↦ X 0 0) hBC
    simp only [Matrix.mul_apply, J₂, Matrix.of_apply, mul_one, one_mul, Fin.sum_univ_two] at hj h0
    linarith
  have hC_row : ∀ i : Fin 2, C i 0 + C i 1 = lam := fun i ↦ by
    have hi := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℝ ↦ X i 0) hCB
    have h0 := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℝ ↦ X 0 0) hCB
    have h1 := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℝ ↦ X 1 0) hCB
    simp only [Matrix.mul_apply, J₂, Matrix.of_apply, mul_one, one_mul,
      Fin.sum_univ_two] at hi h0 h1
    have hsum : (C 0 0 + C 0 1) + (C 1 0 + C 1 1) = (C 0 0 + C 1 0) + (C 0 1 + C 1 1) := by ring
    rw [hC_col 0, hC_col 1] at hsum; linarith
  have hB_col : ∀ j : Fin 2, B 0 j + B 1 j = lam := fun j ↦ by
    have hj := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℝ ↦ X 0 j) hCB
    simp only [Matrix.mul_apply, J₂, Matrix.of_apply, mul_one, one_mul, Fin.sum_univ_two] at hj
    linarith [hC_row 0]
  have hA_row : ∀ i : Fin 2, A i 0 + A i 1 = 1 - lam := fun i ↦ by
    have hr := hP'.2.2.1 (.inl i); simp only [Fintype.sum_sum_type, Fin.sum_univ_two] at hr
    change A i 0 + A i 1 + (B i 0 + B i 1) = 1 at hr; linarith [hB_row i]
  have hA_col : ∀ j : Fin 2, A 0 j + A 1 j = 1 - lam := fun j ↦ by
    have hc := hP'.2.1 (.inl j); simp only [Fintype.sum_sum_type, Fin.sum_univ_two] at hc
    change A 0 j + A 1 j + (C 0 j + C 1 j) = 1 at hc; linarith [hC_col j]
  have hD_row : ∀ i : Fin 2, D i 0 + D i 1 = 1 - lam := fun i ↦ by
    have hr := hP'.2.2.1 (.inr i); simp only [Fintype.sum_sum_type, Fin.sum_univ_two] at hr
    change (C i 0 + C i 1) + (D i 0 + D i 1) = 1 at hr; linarith [hC_row i]
  have hD_col : ∀ j : Fin 2, D 0 j + D 1 j = 1 - lam := fun j ↦ by
    have hc := hP'.2.1 (.inr j); simp only [Fintype.sum_sum_type, Fin.sum_univ_two] at hc
    change (B 0 j + B 1 j) + (D 0 j + D 1 j) = 1 at hc; linarith [hB_col j]
  have hlam_nn : 0 ≤ lam := add_nonneg (hP'.2.2.2 (.inl 0) (.inr 0)) (hP'.2.2.2 (.inl 0) (.inr 1))
  have h1lam_nn : 0 ≤ 1 - lam := by
    have := add_nonneg (hP'.2.2.2 (.inl 0) (.inl 0)) (hP'.2.2.2 (.inl 0) (.inl 1))
    change 0 ≤ A 0 0 + A 0 1 at this
    linarith [hA_row 0]
  let pOf (b : Bool) : Equiv.Perm (Fin 2) := if b then 1 else Equiv.swap (0 : Fin 2) 1
  let uX (X : Matrix (Fin 2) (Fin 2) ℝ) (s : ℝ) (b : Bool) : ℝ :=
    if s = 0 then (if b then 1 else 0) else (if b then X 0 0 / s else X 0 1 / s)
  have huX_nn (X : Matrix (Fin 2) (Fin 2) ℝ) (hX : ∀ i j, 0 ≤ X i j) (s : ℝ) (hs : 0 ≤ s) (b) :
      0 ≤ uX X s b := by
    dsimp [uX]; split_ifs <;> [exact zero_le_one; exact le_rfl;
      exact div_nonneg (hX 0 0) hs; exact div_nonneg (hX 0 1) hs]
  have huX_sum (X : Matrix (Fin 2) (Fin 2) ℝ) (s : ℝ) (hrow : X 0 0 + X 0 1 = s) :
      uX X s true + uX X s false = 1 := by
    dsimp [uX]; split_ifs with hs
    · norm_num
    · rw [← add_div, hrow, div_self hs]
  have huX_mat (X : Matrix (Fin 2) (Fin 2) ℝ) (hX : ∀ i j, 0 ≤ X i j) (s : ℝ)
      (hrow : ∀ i, X i 0 + X i 1 = s) (hcol : ∀ j, X 0 j + X 1 j = s) (i j : Fin 2) :
      s * (uX X s true * Equiv.Perm.permMatrix ℝ (pOf true) i j +
        uX X s false * Equiv.Perm.permMatrix ℝ (pOf false) i j) = X i j := by
    have h11 : X 1 1 = X 0 0 := by linarith [hrow 0, hrow 1, hcol 0]
    have h10 : X 1 0 = X 0 1 := by linarith [hrow 0, hcol 0]
    dsimp [uX, pOf]; by_cases hs : s = 0
    · subst hs
      have h00 : X 0 0 = 0 := by linarith [hX 0 0, hX 0 1, hrow 0]
      have h01 : X 0 1 = 0 := by linarith [hX 0 0, hX 0 1, hrow 0]
      have h10' : X 1 0 = 0 := by linarith [hX 1 0, hX 1 1, hrow 1]
      have h11' : X 1 1 = 0 := by linarith [hX 1 0, hX 1 1, hrow 1]
      simp only [zero_mul]
      fin_cases i <;> fin_cases j <;> simp [h00, h01, h10', h11']
    · simp only [hs, ite_false, Option.mem_def, Option.some.injEq]
      fin_cases i <;> fin_cases j <;> simp [h10, h11] <;> field_simp
  let idx := Bool × Bool × Bool
  let aut : idx → (C₄ ≃g C₄) := fun ⟨sw, b₁, b₂⟩ ↦
    if sw then k22SwapIso (pOf b₁) (pOf b₂) else k22DiagIso (pOf b₁) (pOf b₂)
  let pt : idx → ((Fin 2 ⊕ Fin 2) × (Fin 2 ⊕ Fin 2)) → ℝ :=
    fun k p ↦ Equiv.Perm.permMatrix ℝ (aut k).toEquiv p.1 p.2
  let w : idx → ℝ := fun ⟨sw, b₁, b₂⟩ ↦
    if sw then lam * uX B lam b₁ * uX C lam b₂
    else (1 - lam) * uX A (1 - lam) b₁ * uX D (1 - lam) b₂
  rw [tinhoferIntHull_eq_convexHull_zeroLocus]
  have hpt_mem : ∀ k : idx, pt k ∈ MvPolynomial.zeroLocus ℝ (graphAutIdeal C₄) := fun k ↦ by
    have hm := ((autG_encoding_prop C₄).symm (aut k)).2
    convert hm using 1; ext ⟨a, b⟩; exact (autG_encoding_prop_symm_apply C₄ (aut k) a b).symm
  have hw_nn : ∀ k : idx, 0 ≤ w k := fun ⟨sw, b₁, b₂⟩ ↦ by
    dsimp [w]; split_ifs
    · exact mul_nonneg (mul_nonneg hlam_nn (huX_nn B (fun i j ↦ hP'.2.2.2 _ _) lam hlam_nn b₁))
        (huX_nn C (fun i j ↦ hP'.2.2.2 _ _) lam hlam_nn b₂)
    · exact mul_nonneg (mul_nonneg h1lam_nn (huX_nn A (fun i j ↦ hP'.2.2.2 _ _) _ h1lam_nn b₁))
        (huX_nn D (fun i j ↦ hP'.2.2.2 _ _) _ h1lam_nn b₂)
  have hw_sum : ∑ k : idx, w k = 1 := by
    simp only [idx, Fintype.sum_prod_type, Fintype.sum_bool, w, ↓reduceIte, Bool.false_eq_true]
    have hA1 := huX_sum A (1 - lam) (hA_row 0); have hD1 := huX_sum D (1 - lam) (hD_row 0)
    have hB1 := huX_sum B lam (hB_row 0); have hC1 := huX_sum C lam (hC_row 0)
    trans lam * (uX B lam true + uX B lam false) * (uX C lam true + uX C lam false) +
        (1 - lam) * (uX A (1 - lam) true + uX A (1 - lam) false) *
          (uX D (1 - lam) true + uX D (1 - lam) false)
    · ring
    · rw [hA1, hD1, hB1, hC1]; ring
  refine mem_convexHull_of_exists_fintype w pt hw_nn hw_sum hpt_mem ?_
  ext ⟨a | a, b | b⟩
  · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, idx, Fintype.sum_prod_type,
      Fintype.sum_bool, pt, aut, w, ↓reduceIte, Bool.false_eq_true, k22DiagIso, k22SwapIso,
      Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def,
      Option.some.injEq, RelIso.coe_fn_toEquiv, RelIso.coe_fn_mk, Equiv.coe_trans,
      Function.comp_apply, Equiv.sumCongr_apply, Sum.map_inl, Equiv.sumComm_apply, Sum.swap_inl,
      reduceCtorEq, Sum.inl.injEq, mul_zero, zero_add]
    have h1 := huX_mat A (fun i j ↦ hP'.2.2.2 _ _) (1 - lam) hA_row hA_col a b
    have h2 := huX_sum D (1 - lam) (hD_row 0)
    simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
      Option.mem_def, Option.some.injEq] at h1
    change _ = A a b
    trans (1 - lam) *
        (uX A (1 - lam) true * (if pOf true a = b then 1 else 0) +
          uX A (1 - lam) false * (if pOf false a = b then 1 else 0)) *
        (uX D (1 - lam) true + uX D (1 - lam) false)
    · ring
    · rw [h1, h2, mul_one]
  · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, idx, Fintype.sum_prod_type,
      Fintype.sum_bool, pt, aut, w, ↓reduceIte, Bool.false_eq_true, k22DiagIso, k22SwapIso,
      Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def,
      Option.some.injEq, RelIso.coe_fn_toEquiv, RelIso.coe_fn_mk, Equiv.coe_trans,
      Function.comp_apply, Equiv.sumCongr_apply, Sum.map_inl, Equiv.sumComm_apply, Sum.swap_inl,
      reduceCtorEq, Sum.inr.injEq, mul_zero, add_zero]
    have h1 := huX_mat B (fun i j ↦ hP'.2.2.2 _ _) lam hB_row hB_col a b
    have h2 := huX_sum C lam (hC_row 0)
    simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
      Option.mem_def, Option.some.injEq] at h1
    change _ = B a b
    trans lam *
        (uX B lam true * (if pOf true a = b then 1 else 0) +
          uX B lam false * (if pOf false a = b then 1 else 0)) *
        (uX C lam true + uX C lam false)
    · ring
    · rw [h1, h2, mul_one]
  · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, idx, Fintype.sum_prod_type,
      Fintype.sum_bool, pt, aut, w, ↓reduceIte, Bool.false_eq_true, k22DiagIso, k22SwapIso,
      Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def,
      Option.some.injEq, RelIso.coe_fn_toEquiv, RelIso.coe_fn_mk, Equiv.coe_trans,
      Function.comp_apply, Equiv.sumCongr_apply, Sum.map_inr, Equiv.sumComm_apply, Sum.swap_inr,
      reduceCtorEq, Sum.inl.injEq, mul_zero, add_zero]
    have h1 := huX_mat C (fun i j ↦ hP'.2.2.2 _ _) lam hC_row hC_col a b
    have h2 := huX_sum B lam (hB_row 0)
    simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
      Option.mem_def, Option.some.injEq] at h1
    change _ = C a b
    trans lam *
        (uX C lam true * (if pOf true a = b then 1 else 0) +
          uX C lam false * (if pOf false a = b then 1 else 0)) *
        (uX B lam true + uX B lam false)
    · ring
    · rw [h1, h2, mul_one]
  · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, idx, Fintype.sum_prod_type,
      Fintype.sum_bool, pt, aut, w, ↓reduceIte, Bool.false_eq_true, k22DiagIso, k22SwapIso,
      Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def,
      Option.some.injEq, RelIso.coe_fn_toEquiv, RelIso.coe_fn_mk, Equiv.coe_trans,
      Function.comp_apply, Equiv.sumCongr_apply, Sum.map_inr, Equiv.sumComm_apply, Sum.swap_inr,
      reduceCtorEq, Sum.inr.injEq, mul_zero, zero_add]
    have h1 := huX_mat D (fun i j ↦ hP'.2.2.2 _ _) (1 - lam) hD_row hD_col a b
    have h2 := huX_sum A (1 - lam) (hA_row 0)
    simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
      Option.mem_def, Option.some.injEq] at h1
    change _ = D a b
    trans (1 - lam) *
        (uX D (1 - lam) true * (if pOf true a = b then 1 else 0) +
          uX D (1 - lam) false * (if pOf false a = b then 1 else 0)) *
        (uX A (1 - lam) true + uX A (1 - lam) false)
    · ring
    · rw [h1, h2, mul_one]

/-- **Strict inclusion witness (`ejc.tex:879`)**: `K_3 := (⊤ : SimpleGraph (Fin 3))` and
`C_4 := completeBipartiteGraph (Fin 2) (Fin 2)` are both connected `2`-regular compact graphs,
and `K_3 ⊕g C_4` is exact yet not compact. -/
theorem witness_k3_sum_c4 :
    let K₃ := (⊤ : SimpleGraph (Fin 3))
    let C₄ := completeBipartiteGraph (Fin 2) (Fin 2)
    IsCompactGraph K₃ ∧ IsCompactGraph C₄ ∧ IsExactGraph (K₃ ⊕g C₄) ∧
      ¬ IsCompactGraph (K₃ ⊕g C₄) := by
  intro K₃ C₄
  have hc₃ : K₃.Connected := SimpleGraph.connected_top
  have hr₃ : K₃.IsRegularOfDegree 2 := fun v ↦ by
    rw [← Nat.cast_id (K₃.degree v), K₃.degree_eq_sum_if_adj (R := ℕ)]
    fin_cases v <;> simp [K₃, Fin.sum_univ_three]
  have hc₄ : C₄.Connected := ⟨fun u v ↦ by
    rcases u with u | u <;> rcases v with v | v
    · exact (SimpleGraph.Adj.reachable (by simp [C₄])).trans
        (SimpleGraph.Adj.reachable (by simp [C₄] : C₄.Adj (.inr (0 : Fin 2)) (.inl v)))
    · exact SimpleGraph.Adj.reachable (by simp [C₄])
    · exact SimpleGraph.Adj.reachable (by simp [C₄])
    · exact (SimpleGraph.Adj.reachable (by simp [C₄])).trans
        (SimpleGraph.Adj.reachable (by simp [C₄] : C₄.Adj (.inl (0 : Fin 2)) (.inr v)))⟩
  have hr₄ : C₄.IsRegularOfDegree 2 := fun v ↦ by
    rw [← Nat.cast_id (C₄.degree v), C₄.degree_eq_sum_if_adj (R := ℕ)]
    rcases v with v | v <;> rw [Fintype.sum_sum_type] <;>
      simp only [C₄, completeBipartiteGraph_adj, Sum.isLeft_inl, Sum.isLeft_inr,
        Sum.isRight_inl, Sum.isRight_inr, Bool.false_eq_true, and_false, and_true,
        or_self, or_false, false_or, ↓reduceIte, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add]
  have hne : IsEmpty (K₃ ≃g C₄) := ⟨fun e ↦ by
    have := Fintype.card_congr e.toEquiv; norm_num at this⟩
  exact ⟨isCompactGraph_top, isCompactGraph_k22,
    isExactGraph_sum K₃ C₄ hc₃ hc₄ hr₃ hr₄ isCompactGraph_top isCompactGraph_k22,
    not_isCompactGraph_sum_of_not_iso K₃ C₄ hc₃ hc₄ hr₃ hr₄ hne⟩

private lemma petersenGraph_no_four_cycle :
    ¬ ∃ (a b c : Fin 5 × Bool),
      SimpleGraph.petersenGraph.Adj (0, false) a ∧
      SimpleGraph.petersenGraph.Adj (0, false) b ∧
      a ≠ b ∧ SimpleGraph.petersenGraph.Adj b c ∧
      SimpleGraph.petersenGraph.Adj a c ∧ c ≠ (0, false) := by
  decide

/-- **Non-compact witness (`ejc.tex:805`)**: the Petersen graph `SimpleGraph.petersenGraph` is
not compact (`P_G ≠ IP_G`), since `(1 / 3 : ℝ) • A_G ∈ P_G \ IP_G`. -/
theorem not_isCompactGraph_petersenGraph : ¬ IsCompactGraph SimpleGraph.petersenGraph := by
  classical
  let G := SimpleGraph.petersenGraph
  let P : ((Fin 5 × Bool) × (Fin 5 × Bool)) → ℝ := fun p ↦ if G.Adj p.1 p.2 then 1 / 3 else 0
  have hP_mem : P ∈ tinhoferPolytope G := by
    rw [mem_tinhoferPolytope_iff]
    have hmat : Matrix.of (fun i j ↦ P (i, j)) = (1 / 3 : ℝ) • G.adjMatrix ℝ := by
      ext i j; simp [P, SimpleGraph.adjMatrix_apply]
    refine ⟨?_, fun j ↦ ?_, fun i ↦ ?_, fun i j ↦ by dsimp [P]; split_ifs <;> norm_num⟩
    · rw [hmat, Matrix.smul_mul, Matrix.mul_smul]
    · have h := G.degree_eq_sum_if_adj (R := ℝ) j
      rw [SimpleGraph.isRegularOfDegree_petersenGraph j] at h
      calc ∑ i, P (i, j) = (1 / 3 : ℝ) * ∑ i, if G.Adj j i then (1 : ℝ) else 0 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp only [P, G.adj_comm]; split_ifs <;> ring
        _ = (1 / 3 : ℝ) * (3 : ℕ) := by rw [← h]
        _ = 1 := by norm_num
    · have h := G.degree_eq_sum_if_adj (R := ℝ) i
      rw [SimpleGraph.isRegularOfDegree_petersenGraph i] at h
      calc ∑ j, P (i, j) = (1 / 3 : ℝ) * ∑ j, if G.Adj i j then (1 : ℝ) else 0 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
            dsimp [P]; split_ifs <;> ring
        _ = (1 / 3 : ℝ) * (3 : ℕ) := by rw [← h]
        _ = 1 := by norm_num
  intro hcomp
  rw [isCompactGraph_iff, tinhoferIntHull_eq_convexHull_zeroLocus] at hcomp
  let Aut := G ≃g G
  have : Finite Aut := DFunLike.finite _
  let : Fintype Aut := Fintype.ofFinite _
  let pt : Aut → ((Fin 5 × Bool) × (Fin 5 × Bool)) → ℝ :=
    fun σ p ↦ Equiv.Perm.permMatrix ℝ σ.toEquiv p.1 p.2
  have himg : MvPolynomial.zeroLocus ℝ (graphAutIdeal G) = Set.range pt := by
    ext x; constructor
    · intro hx
      refine ⟨autG_encoding_prop G ⟨x, hx⟩, funext fun ⟨a, b⟩ ↦ ?_⟩
      exact (autG_encoding_prop_matrix_eq G ⟨x, hx⟩ a b).symm
    · rintro ⟨σ, rfl⟩
      have hm := ((autG_encoding_prop G).symm σ).2
      convert hm using 1; ext ⟨a, b⟩
      exact (autG_encoding_prop_symm_apply G σ a b).symm
  have hP_hull : P ∈ convexHull ℝ (Set.range pt) := by rw [← himg, ← hcomp]; exact hP_mem
  obtain ⟨w, hw₀, hw₁, hweq⟩ := exists_convexCombo_of_mem_convexHull_range hP_hull
  have hex : ∃ σ₀ : Aut, 0 < w σ₀ := by
    by_contra hno
    push Not at hno
    have hz : ∑ σ : Aut, w σ = 0 :=
      Finset.sum_eq_zero fun σ _ ↦ le_antisymm (hno σ) (hw₀ σ)
    linarith
  obtain ⟨σ₀, hσ₀⟩ := hex
  have hadj : ∀ v : Fin 5 × Bool, G.Adj v (σ₀ v) := fun v ↦ by
    have hval := congrFun hweq (v, σ₀ v)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hval
    have hterm_nn : ∀ σ : Aut, 0 ≤ w σ * pt σ (v, σ₀ v) := fun σ ↦ by
      refine mul_nonneg (hw₀ σ) ?_
      simp only [pt, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
        Option.mem_def, Option.some.injEq, RelIso.coe_fn_toEquiv]
      split_ifs <;> norm_num
    have hpt1 : pt σ₀ (v, σ₀ v) = 1 := by
      simp [pt, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
    have hle : w σ₀ ≤ P (v, σ₀ v) := by
      calc w σ₀ = w σ₀ * pt σ₀ (v, σ₀ v) := by rw [hpt1, mul_one]
        _ ≤ ∑ σ : Aut, w σ * pt σ (v, σ₀ v) :=
          Finset.single_le_sum (fun σ _ ↦ hterm_nn σ) (Finset.mem_univ σ₀)
        _ = P (v, σ₀ v) := hval
    by_contra hna
    have hp0 : P (v, σ₀ v) = 0 := ite_eq_right hna
    linarith
  let v₀ : Fin 5 × Bool := (0, false)
  let u := σ₀ v₀
  have hcard : 1 < ((G.neighborFinset v₀).erase u).card := by
    have hu_mem : u ∈ G.neighborFinset v₀ := (G.mem_neighborFinset v₀ u).mpr (hadj v₀)
    rw [Finset.card_erase_of_mem hu_mem, G.card_neighborFinset_eq_degree,
      SimpleGraph.isRegularOfDegree_petersenGraph v₀]
    decide
  obtain ⟨w₁, hw₁_mem, w₂, hw₂_mem, hw₁₂⟩ := Finset.one_lt_card.mp hcard
  have hw_pick : ∃ w ∈ (G.neighborFinset v₀).erase u, σ₀ w ≠ v₀ := by
    by_cases h1 : σ₀ w₁ = v₀
    · exact ⟨w₂, hw₂_mem, fun h2 ↦ hw₁₂ (σ₀.injective (h1.trans h2.symm))⟩
    · exact ⟨w₁, hw₁_mem, h1⟩
  obtain ⟨w, hw_mem, hw_ne⟩ := hw_pick
  have hne_uw : u ≠ w := (Finset.mem_erase.mp hw_mem).1.symm
  have hvw : G.Adj v₀ w := (G.mem_neighborFinset v₀ w).mp (Finset.mem_erase.mp hw_mem).2
  have huz : G.Adj u (σ₀ w) := σ₀.map_rel_iff.mpr hvw
  exact petersenGraph_no_four_cycle ⟨u, w, σ₀ w, hadj v₀, hvw, hne_uw, hadj w, huz, hw_ne⟩

end Witnesses

end Papers.arxiv_1002_4435
