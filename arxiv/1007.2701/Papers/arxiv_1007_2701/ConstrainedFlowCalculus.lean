module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kelei Tian, Jingsong He, Jipeng Cheng, Yi
   Cheng, "Additional symmetries of constrained CKP and BKP hierarchies", arXiv:1007.2701 (v1),
   https://arxiv.org/abs/1007.2701, DOI: https://doi.org/10.1007/s11425-010-4076-6. Original
   paper copyright (c) 2010 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1007_2701.RankOneFlowPowers

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Flow Calculus for Rank-One Constrained Lax Operators

This module develops the unified flow-evolution calculus on rank-one constrained Lax operators
`L = ∂ + ∑_{α ∈ ι} f_α ∂⁻¹ g_α` and their correction generators `Y_k` under standard Lean axioms.

## Main declarations

- `evalDiff_posPart_comm_rankOneLax`: action of `([B, L])_+` for purely differential `B`.
- `rankOneLaxIterEval_flow_B`, `rankOneLaxAdjIterEval_flow_B`, and
  `mapDerivation_rankOneY_of_flow_B`: invariance of `L^j(f_α)`, `(L^*)^j(g_α)`, and
  `δ Y_k = [B, Y_k]_-` along any commuting hierarchy flow `[B, L]_+ = 0`.
- `green_identity_rankOneLax`: Green's integration-by-parts identity relating `v L(u)` and
  `L^*(v) u`.
- `rankOneLaxIterEval_addSymm_flow` and `rankOneLaxAdjIterEval_addSymm_flow`: action of additional
  symmetry derivations `δ_k` on iterated Lax eigenfunctions `L^a(w)` and adjoint iterates
  `(L^*)^a(g_α)`.

## Source correspondence

- `main.tex` (`arXiv:1007.2701v1`): Sections 3 and 4 (flow
  commutation and wave-bracket steps of Theorems 3.2, 3.3, 4.2, and 4.3).

## Formalization Notes

None.
-/

public section

universe u

namespace Papers.arxiv_1007_2701

open Derivation.PseudoDiffOperator

section RankOneFlowCommutation

variable {A : Type u} [CommRing A] [Algebra ℚ A]

/-- `ℚ`-linearity of differential evaluation `evalDiff P`. -/
theorem evalDiff_map_smul (D : Derivation ℚ A A) (P : D.PseudoDiffOperator)
    (c : ℚ) (u : A) : evalDiff P (c • u) = c • evalDiff P u := by
  obtain ⟨N, hN⟩ := P.bddAbove
  rw [evalDiff_eq_of_bound hN (c • u), evalDiff_eq_of_bound hN u, Finset.smul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [iterDeriv_map_smul, mul_smul_comm]

/-- Formal adjoint of a rank-one Lax operator `(rankOneLax D f g)^* = -rankOneLax D g f`. -/
theorem rankOneLax_formalAdjoint (D : Derivation ℚ A A)
    {ι : Type*} [Fintype ι] (f g : ι → A) :
    formalAdjoint (rankOneLax D f g) = -rankOneLax D g f := by
  rw [rankOneLax_def, rankOneLax_def, formalAdjoint_add, formalAdjoint_del,
    formalAdjoint_finset_sum D]
  have hterm : ∀ α : ι, formalAdjoint (rankOneOp D (f α) (g α)) = -rankOneOp D (g α) (f α) :=
    fun α => rankOneOp_formalAdjoint D (f α) (g α)
  simp_rw [hterm, Finset.sum_neg_distrib]
  abel

/-- Action of a lifted derivation `mapDerivation hcomm` on a rank-one operator `u ∂⁻¹ v`. -/
theorem mapDerivation_rankOneOp (D : Derivation ℚ A A) {δ : Derivation ℚ A A}
    (hcomm : ∀ a : A, δ (D a) = D (δ a)) (u v : A) :
    mapDerivation hcomm (rankOneOp D u v) = rankOneOp D (δ u) v + rankOneOp D u (δ v) := by
  rw [rankOneOp_def, rankOneOp_def, rankOneOp_def, mapDerivation_mul, mapDerivation_mul,
    mapDerivation_ofCoeff, mapDerivation_ofCoeff, mapDerivation_delInv, mul_zero, add_zero]

/-- Action of the differential commutator `[B, L]_+` on `u : A` when `B_- = 0` and `g_α ∈ J`. -/
theorem evalDiff_posPart_comm_rankOneLax (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    (hintR : ∀ a : A, D (intOp a) = a)
    (J : Ideal A) (hJ_deriv : ∀ x ∈ J, D x ∈ J) (hJ_int : ∀ x ∈ J, intOp (D x) = x)
    {ι : Type*} [Fintype ι] (f g : ι → A) (hgJ : ∀ α : ι, g α ∈ J)
    {B : D.PseudoDiffOperator} (hB : negPart B = 0) (u : A) :
    evalDiff B (rankOneLaxEval D intOp f g u) - rankOneLaxEval D intOp f g (evalDiff B u) -
      ∑ α : ι, (evalDiff B (f α) * intOp (g α * u) -
        f α * intOp (evalDiff (formalAdjoint B) (g α) * u)) =
      evalDiff (posPart (B * rankOneLax D f g - rankOneLax D f g * B)) u := by
  classical
  have hsplit : B * rankOneLax D f g - rankOneLax D f g * B =
      (B * del D - del D * B) +
        ∑ α : ι, (B * rankOneOp D (f α) (g α) - rankOneOp D (f α) (g α) * B) := by
    rw [rankOneLax_def, mul_add, add_mul, Finset.mul_sum, Finset.sum_mul,
      add_sub_add_comm, ← Finset.sum_sub_distrib]
  have hdel_pos : posPart (B * del D - del D * B) = B * del D - del D * B := by
    have h := Derivation.PseudoDiffOperator.posPart_add_negPart (B * del D - del D * B)
    rw [negPart_sub, negPart_mul_of_negPart_eq_zero hB negPart_del,
      negPart_mul_of_negPart_eq_zero negPart_del hB, sub_self, add_zero] at h
    exact h
  have hev_del : evalDiff (posPart (B * del D - del D * B)) u =
      evalDiff B (D u) - D (evalDiff B u) := by
    rw [hdel_pos, evalDiff_sub, evalDiff_mul hB negPart_del, evalDiff_mul negPart_del hB,
      evalDiff_del, evalDiff_del]
  have hev_r1 : ∀ α : ι,
      evalDiff (posPart (B * rankOneOp D (f α) (g α) - rankOneOp D (f α) (g α) * B)) u =
      evalDiff B (f α * intOp (g α * u)) - evalDiff B (f α) * intOp (g α * u) -
        f α * (intOp (g α * evalDiff B u) - intOp (evalDiff (formalAdjoint B) (g α) * u)) := by
    intro α
    rw [posPart_sub, evalDiff_sub]
    have h1 := evalDiff_posPart_mul_rankOneOp D intOp hintR hB (f α) (g α) u
    have h2 := evalDiff_posPart_rankOneOp_mul D intOp J hJ_deriv hJ_int hB (f α) (g α) u (hgJ α)
    rw [eq_sub_of_add_eq h1, h2]
  rw [hsplit, posPart_add, posPart_finset_sum D, evalDiff_add, evalDiff_finset_sum D, hev_del]
  simp_rw [hev_r1, rankOneLaxEval_def, evalDiff_map_add]
  have hB_sum : evalDiff B (∑ α : ι, f α * intOp (g α * u)) =
      ∑ α : ι, evalDiff B (f α * intOp (g α * u)) := by
    induction (Finset.univ : Finset ι) using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      simpa only [zero_smul] using evalDiff_map_smul D B 0 (0 : A)
    | @insert x s hx ih =>
      rw [Finset.sum_insert hx, Finset.sum_insert hx, evalDiff_map_add, ih]
  rw [hB_sum]
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  abel

/-- Action of a commuting `B`-flow derivation `δ` on `rankOneLaxEval D intOp f g w`. -/
theorem rankOneLaxEval_flow_B (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    (hintR : ∀ a : A, D (intOp a) = a)
    (J : Ideal A) (hJ_deriv : ∀ x ∈ J, D x ∈ J) (hJ_int : ∀ x ∈ J, intOp (D x) = x)
    (hJ_intOp : ∀ x ∈ J, intOp x ∈ J)
    {δ : Derivation ℚ A A} (hcomm : ∀ a : A, δ (D a) = D (δ a))
    (hJ_δ : ∀ x ∈ J, δ x ∈ J)
    {ι : Type*} [Fintype ι] (f g : ι → A) (hgJ : ∀ α : ι, g α ∈ J)
    {B : D.PseudoDiffOperator} (hB : negPart B = 0)
    (hB_comm : posPart (B * rankOneLax D f g - rankOneLax D f g * B) = 0)
    (hδf : ∀ α : ι, δ (f α) = evalDiff B (f α))
    (hδg : ∀ α : ι, δ (g α) = -evalDiff (formalAdjoint B) (g α))
    {w : A} (hδw : δ w = evalDiff B w) :
    δ (rankOneLaxEval D intOp f g w) = evalDiff B (rankOneLaxEval D intOp f g w) := by
  have hev := evalDiff_posPart_comm_rankOneLax D intOp hintR J hJ_deriv hJ_int f g hgJ hB w
  rw [hB_comm, evalDiff_zero] at hev
  conv_lhs => rw [rankOneLaxEval_def, map_add, hcomm, hδw, map_sum]
  have hterm : ∀ α : ι,
      δ (f α * intOp (g α * w)) =
        f α * intOp (g α * evalDiff B w) +
          (evalDiff B (f α) * intOp (g α * w) -
            f α * intOp (evalDiff (formalAdjoint B) (g α) * w)) := fun α => by
    have hgwJ : g α * w ∈ J := J.mul_mem_right w (hgJ α)
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      deriv_comm_intOp_of_ideal D intOp hintR J hJ_int hJ_intOp hcomm hJ_δ hgwJ,
      Derivation.leibniz, smul_eq_mul, smul_eq_mul, hδf α, hδg α, hδw, mul_neg, map_add,
      map_neg, mul_add, mul_neg]
    ring
  simp_rw [hterm, Finset.sum_add_distrib]
  rw [← add_assoc, ← rankOneLaxEval_def]
  linear_combination -hev

/-- Action of a commuting `B`-flow derivation `δ` on iterated actions `L^j(w)`. -/
theorem rankOneLaxIterEval_flow_B (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    (hintR : ∀ a : A, D (intOp a) = a)
    (J : Ideal A) (hJ_deriv : ∀ x ∈ J, D x ∈ J) (hJ_int : ∀ x ∈ J, intOp (D x) = x)
    (hJ_intOp : ∀ x ∈ J, intOp x ∈ J)
    {δ : Derivation ℚ A A} (hcomm : ∀ a : A, δ (D a) = D (δ a))
    (hJ_δ : ∀ x ∈ J, δ x ∈ J)
    {ι : Type*} [Fintype ι] (f g : ι → A) (hgJ : ∀ α : ι, g α ∈ J)
    {B : D.PseudoDiffOperator} (hB : negPart B = 0)
    (hB_comm : posPart (B * rankOneLax D f g - rankOneLax D f g * B) = 0)
    (hδf : ∀ α : ι, δ (f α) = evalDiff B (f α))
    (hδg : ∀ α : ι, δ (g α) = -evalDiff (formalAdjoint B) (g α))
    (j : ℕ) {w : A} (hδw : δ w = evalDiff B w) :
    δ (rankOneLaxIterEval D intOp f g j w) =
      evalDiff B (rankOneLaxIterEval D intOp f g j w) := by
  induction j with
  | zero => simpa using hδw
  | succ j ih =>
    rw [rankOneLaxIterEval_succ]
    exact rankOneLaxEval_flow_B D intOp hintR J hJ_deriv hJ_int hJ_intOp hcomm hJ_δ f g hgJ
      hB hB_comm hδf hδg ih

/-- Symmetry between adjoint iterates `(L^*)^j(v)` and swapped forward iterates `L_swap^j(v)`. -/
theorem rankOneLaxAdjIterEval_eq_neg_one_pow_swap (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    {ι : Type*} [Fintype ι] (f g : ι → A) (j : ℕ) (v : A) :
    rankOneLaxAdjIterEval D intOp f g j v =
      (-1 : ℚ) ^ j • rankOneLaxIterEval D intOp g f j v := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [rankOneLaxAdjIterEval_succ, ih, rankOneLaxAdjEval_smul, rankOneLaxAdjEval_eq_neg_swap,
      rankOneLaxIterEval_succ, pow_succ, mul_neg_one, neg_smul, smul_neg]

/-- Action of a commuting `B`-flow derivation `δ` on adjoint iterated actions `(L^*)^j(v)`. -/
theorem rankOneLaxAdjIterEval_flow_B (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    (hintR : ∀ a : A, D (intOp a) = a)
    (J : Ideal A) (hJ_deriv : ∀ x ∈ J, D x ∈ J) (hJ_int : ∀ x ∈ J, intOp (D x) = x)
    (hJ_intOp : ∀ x ∈ J, intOp x ∈ J)
    {δ : Derivation ℚ A A} (hcomm : ∀ a : A, δ (D a) = D (δ a))
    (hJ_δ : ∀ x ∈ J, δ x ∈ J)
    {ι : Type*} [Fintype ι] (f g : ι → A) (hfJ : ∀ α : ι, f α ∈ J)
    {B : D.PseudoDiffOperator} (hB : negPart B = 0)
    (hB_comm : posPart (B * rankOneLax D f g - rankOneLax D f g * B) = 0)
    (hδf : ∀ α : ι, δ (f α) = evalDiff B (f α))
    (hδg : ∀ α : ι, δ (g α) = -evalDiff (formalAdjoint B) (g α))
    (j : ℕ) {v : A} (hδv : δ v = -evalDiff (formalAdjoint B) v) :
    δ (rankOneLaxAdjIterEval D intOp f g j v) =
      -evalDiff (formalAdjoint B) (rankOneLaxAdjIterEval D intOp f g j v) := by
  let B' := -formalAdjoint B
  have hB' : negPart B' = 0 := by
    dsimp only [B']
    rw [Derivation.PseudoDiffOperator.negPart_neg, ← formalAdjoint_negPart, hB,
      formalAdjoint_zero, neg_zero]
  have hB'_comm : posPart (B' * rankOneLax D g f - rankOneLax D g f * B') = 0 := by
    have hEq : B' * rankOneLax D g f - rankOneLax D g f * B' =
        -formalAdjoint (B * rankOneLax D f g - rankOneLax D f g * B) := by
      dsimp only [B']
      rw [formalAdjoint_sub, formalAdjoint_mul, formalAdjoint_mul, rankOneLax_formalAdjoint]
      simp only [neg_mul, mul_neg]
      abel
    rw [hEq, Derivation.PseudoDiffOperator.posPart_neg, ← formalAdjoint_posPart, hB_comm,
      formalAdjoint_zero, neg_zero]
  have hδg' : ∀ α : ι, δ (g α) = evalDiff B' (g α) := fun α => by
    dsimp only [B']; rw [evalDiff_neg, hδg α]
  have hδf' : ∀ α : ι, δ (f α) = -evalDiff (formalAdjoint B') (f α) := fun α => by
    dsimp only [B']; rw [formalAdjoint_neg, formalAdjoint_formalAdjoint, evalDiff_neg, neg_neg,
      hδf α]
  have hδv' : δ v = evalDiff B' v := by dsimp only [B']; rw [evalDiff_neg, hδv]
  have hflow := rankOneLaxIterEval_flow_B D intOp hintR J hJ_deriv hJ_int hJ_intOp hcomm hJ_δ
    g f hfJ hB' hB'_comm hδg' hδf' j hδv'
  rw [rankOneLaxAdjIterEval_eq_neg_one_pow_swap, δ.map_smul, hflow]
  dsimp only [B']
  rw [evalDiff_neg, evalDiff_map_smul, smul_neg]

/-- Evolution `δ Y_k = [B, Y_k]_-` along any commuting `B`-flow with `[B, L]_+ = 0`. -/
theorem mapDerivation_rankOneY_of_flow_B (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    (hintR : ∀ a : A, D (intOp a) = a)
    (J : Ideal A) (hJ_deriv : ∀ x ∈ J, D x ∈ J) (hJ_int : ∀ x ∈ J, intOp (D x) = x)
    (hJ_intOp : ∀ x ∈ J, intOp x ∈ J)
    {δ : Derivation ℚ A A} (hcomm : ∀ a : A, δ (D a) = D (δ a))
    (hJ_δ : ∀ x ∈ J, δ x ∈ J)
    {ι : Type*} [Fintype ι] (f g : ι → A) (hfJ : ∀ α : ι, f α ∈ J) (hgJ : ∀ α : ι, g α ∈ J)
    {B : D.PseudoDiffOperator} (hB : negPart B = 0)
    (hB_comm : posPart (B * rankOneLax D f g - rankOneLax D f g * B) = 0)
    (hδf : ∀ α : ι, δ (f α) = evalDiff B (f α))
    (hδg : ∀ α : ι, δ (g α) = -evalDiff (formalAdjoint B) (g α))
    (k : ℕ) :
    let fIter := fun j α => rankOneLaxIterEval D intOp f g j (f α)
    let gAdjIter := fun j α => rankOneLaxAdjIterEval D intOp f g j (g α)
    let Yk := rankOneYOperator D fIter gAdjIter k
    mapDerivation hcomm Yk = negPart (B * Yk - Yk * B) := by
  intro fIter gAdjIter Yk
  dsimp only [Yk]
  rw [rankOneYOperator_def]
  split_ifs with hk3
  · simp
  · rw [map_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, negPart_finset_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [map_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, negPart_finset_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [(mapDerivation hcomm).map_smul, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, ← smul_sub,
      negPart_smul, mapDerivation_rankOneOp]
    congr 1
    have hf := rankOneLaxIterEval_flow_B D intOp hintR J hJ_deriv hJ_int hJ_intOp hcomm hJ_δ
      f g hgJ hB hB_comm hδf hδg (k - 2 - j) (hδf α)
    have hg := rankOneLaxAdjIterEval_flow_B D intOp hintR J hJ_deriv hJ_int hJ_intOp hcomm hJ_δ
      f g hfJ hB hB_comm hδf hδg j (hδg α)
    have hf' : δ (fIter (k - 2 - j) α) = evalDiff B (fIter (k - 2 - j) α) := hf
    have hg' : δ (gAdjIter j α) = -evalDiff (formalAdjoint B) (gAdjIter j α) := hg
    rw [hf', hg']
    simp only [rankOneOp_def]
    rw [comm_diff_rankOne_negPart hB]
    simp only [← rankOneOp_def, rankOneOp_neg_right, sub_eq_add_neg]

end RankOneFlowCommutation

section RankOneAddSymm

variable {A : Type u} [CommRing A] [Algebra ℚ A]

private lemma rankOne_nested_intOp_ideal (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    (hintR : ∀ a : A, D (intOp a) = a)
    (J : Ideal A) (hJ_int : ∀ x ∈ J, intOp (D x) = x) (hJ_intOp : ∀ x ∈ J, intOp x ∈ J)
    {u v : A} (hu : u ∈ J) :
    intOp (u * intOp v) = intOp u * intOp v - intOp (intOp u * v) := by
  have hleib : D (intOp u * intOp v) = u * intOp v + intOp u * v := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hintR, hintR, mul_comm (intOp v), add_comm]
  exact eq_sub_of_add_eq
    (by rw [← intOp.map_add, ← hleib, hJ_int _ (J.mul_mem_right _ (hJ_intOp u hu))])

private lemma rankOneLaxIterEval_ideal (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    (J : Ideal A) (hJ_deriv : ∀ x ∈ J, D x ∈ J) {ι : Type*} [Fintype ι] (f g : ι → A)
    (hfJ : ∀ α : ι, f α ∈ J) (s : ℕ) {x : A} (hx : x ∈ J) :
    rankOneLaxIterEval D intOp f g s x ∈ J := by
  induction s with
  | zero => exact hx
  | succ s ih =>
    rw [rankOneLaxIterEval_succ, rankOneLaxEval_def]
    exact J.add_mem (hJ_deriv _ ih) (J.sum_mem fun α _ => J.mul_mem_right _ (hfJ α))

private lemma rankOneLaxAdjIterEval_ideal (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    (J : Ideal A) (hJ_deriv : ∀ x ∈ J, D x ∈ J) {ι : Type*} [Fintype ι] (f g : ι → A)
    (hgJ : ∀ α : ι, g α ∈ J) (s : ℕ) {v : A} (hv : v ∈ J) :
    rankOneLaxAdjIterEval D intOp f g s v ∈ J := by
  induction s with
  | zero => exact hv
  | succ s ih =>
    rw [rankOneLaxAdjIterEval_succ, rankOneLaxAdjEval_def]
    exact J.sub_mem (J.neg_mem (hJ_deriv _ ih)) (J.sum_mem fun α _ => J.mul_mem_right _ (hgJ α))

/-- Green's integration-by-parts identity for `L = rankOneLax D f g` when `v ∈ J`. -/
theorem green_identity_rankOneLax (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    (hintR : ∀ a : A, D (intOp a) = a)
    (J : Ideal A) (hJ_int : ∀ x ∈ J, intOp (D x) = x) (hJ_intOp : ∀ x ∈ J, intOp x ∈ J)
    {ι : Type*} [Fintype ι] (f g : ι → A) {v : A} (hvJ : v ∈ J) (u : A) :
    intOp (v * rankOneLaxEval D intOp f g u) - intOp (rankOneLaxAdjEval D intOp f g v * u) =
      v * u + ∑ α : ι, intOp (f α * v) * intOp (g α * u) := by
  rw [rankOneLaxEval_def, rankOneLaxAdjEval_def, mul_add, sub_mul, neg_mul,
    intOp.map_add, intOp.map_sub, intOp.map_neg]
  have hmain : intOp (v * D u) - -intOp (D v * u) = v * u := by
    have hleib : D (v * u) = v * D u + D v * u := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm u, add_comm]
    rw [sub_neg_eq_add, ← intOp.map_add, ← hleib, hJ_int _ (J.mul_mem_right u hvJ)]
  have hnest :
      intOp (v * ∑ α : ι, f α * intOp (g α * u)) -
        (-intOp ((∑ α : ι, g α * intOp (f α * v)) * u)) =
      ∑ α : ι, intOp (f α * v) * intOp (g α * u) := by
    rw [sub_neg_eq_add, Finset.mul_sum, Finset.sum_mul, map_sum, map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    have hfvJ : f α * v ∈ J := J.mul_mem_left (f α) hvJ
    have hleib : D (intOp (f α * v) * intOp (g α * u)) =
        (f α * v) * intOp (g α * u) + intOp (f α * v) * (g α * u) := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hintR, hintR, mul_comm (intOp (g α * u)),
        add_comm]
    have hi := hJ_int _ (J.mul_mem_right (intOp (g α * u)) (hJ_intOp _ hfvJ))
    rw [hleib, intOp.map_add] at hi
    rw [show v * (f α * intOp (g α * u)) = (f α * v) * intOp (g α * u) by ring,
      show g α * intOp (f α * v) * u = intOp (f α * v) * (g α * u) by ring, hi]
  linear_combination hmain + hnest

private lemma rankOneY_telescoping {M : Type*} [AddCommGroup M] [Module ℚ M]
    (T : ℕ → M) {k : ℕ} (hk : 3 ≤ k) :
    (∑ j ∈ Finset.range (k - 1),
      (2 * (j : ℚ) - ((k - 2 : ℕ) : ℚ)) • (T j - T (j + 1))) =
    (2 : ℚ) • (∑ j ∈ Finset.range k, T j) - (k : ℚ) • T 0 - (k : ℚ) • T (k - 1) := by
  have hk1 : k - 1 = (k - 2) + 1 := by omega
  simp_rw [smul_sub, Finset.sum_sub_distrib]
  have hshift1 :
      (∑ j ∈ Finset.range (k - 1), (2 * (j : ℚ) - ((k - 2 : ℕ) : ℚ)) • T (j + 1)) =
      (∑ j ∈ Finset.range (k - 2), (2 * (j : ℚ) - ((k - 2 : ℕ) : ℚ)) • T (j + 1)) +
        (2 * ((k - 2 : ℕ) : ℚ) - ((k - 2 : ℕ) : ℚ)) • T (k - 1) := by
    rw [hk1, Finset.sum_range_succ, show (k - 2) + 1 = k - 1 by omega]
  have hshift2 :
      (∑ j ∈ Finset.range (k - 1), (2 * (j : ℚ) - ((k - 2 : ℕ) : ℚ)) • T j) =
      (∑ j ∈ Finset.range (k - 2), (2 * ((j + 1 : ℕ) : ℚ) - ((k - 2 : ℕ) : ℚ)) • T (j + 1)) +
        (2 * ((0 : ℕ) : ℚ) - ((k - 2 : ℕ) : ℚ)) • T 0 := by
    rw [hk1, Finset.sum_range_succ']
  have hsumT : (∑ j ∈ Finset.range k, T j) =
      (∑ j ∈ Finset.range (k - 2), T (j + 1)) + T 0 + T (k - 1) := by
    calc
      ∑ j ∈ Finset.range k, T j
        = (∑ j ∈ Finset.range (k - 1), T j) + T (k - 1) := by
            rw [← Finset.sum_range_succ, Nat.sub_add_cancel (by omega)]
      _ = (∑ j ∈ Finset.range (k - 2), T (j + 1)) + T 0 + T (k - 1) := by
            rw [hk1, Finset.sum_range_succ']
  rw [hshift1, hshift2, hsumT, smul_add, smul_add, Finset.smul_sum]
  have hmid :
      (∑ j ∈ Finset.range (k - 2), (2 * ((j + 1 : ℕ) : ℚ) - ((k - 2 : ℕ) : ℚ)) • T (j + 1)) -
        (∑ j ∈ Finset.range (k - 2), (2 * (j : ℚ) - ((k - 2 : ℕ) : ℚ)) • T (j + 1)) =
      ∑ j ∈ Finset.range (k - 2), (2 : ℚ) • T (j + 1) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← sub_smul]
    congr 1
    push_cast
    ring
  have hcast_k : ((k - 2 : ℕ) : ℚ) = (k : ℚ) - 2 := by
    rw [Nat.cast_sub (by omega : 2 ≤ k)]
    push_cast
    ring
  rw [hcast_k] at hmid ⊢
  have h0 : (2 * ((0 : ℕ) : ℚ) - ((k : ℚ) - 2)) • T 0 = (2 : ℚ) • T 0 - (k : ℚ) • T 0 := by
    rw [← sub_smul]; congr 1; push_cast; ring
  have hlast : -((2 * ((k : ℚ) - 2) - ((k : ℚ) - 2)) • T (k - 1)) =
      (2 : ℚ) • T (k - 1) - (k : ℚ) • T (k - 1) := by
    rw [← neg_smul, ← sub_smul]; congr 1; ring
  calc
    ((∑ j ∈ Finset.range (k - 2), (2 * ((j + 1 : ℕ) : ℚ) - ((k : ℚ) - 2)) • T (j + 1)) +
        (2 * ((0 : ℕ) : ℚ) - ((k : ℚ) - 2)) • T 0) -
      ((∑ j ∈ Finset.range (k - 2), (2 * (j : ℚ) - ((k : ℚ) - 2)) • T (j + 1)) +
        (2 * ((k : ℚ) - 2) - ((k : ℚ) - 2)) • T (k - 1))
      = ((∑ j ∈ Finset.range (k - 2), (2 * ((j + 1 : ℕ) : ℚ) - ((k : ℚ) - 2)) • T (j + 1)) -
          (∑ j ∈ Finset.range (k - 2), (2 * (j : ℚ) - ((k : ℚ) - 2)) • T (j + 1))) +
          (2 * ((0 : ℕ) : ℚ) - ((k : ℚ) - 2)) • T 0 -
          (2 * ((k : ℚ) - 2) - ((k : ℚ) - 2)) • T (k - 1) := by abel
    _ = (∑ j ∈ Finset.range (k - 2), (2 : ℚ) • T (j + 1)) + ((2 : ℚ) • T 0 - (k : ℚ) • T 0) +
          ((2 : ℚ) • T (k - 1) - (k : ℚ) • T (k - 1)) := by
        rw [hmid, h0, sub_eq_add_neg _ ((2 * ((k : ℚ) - 2) - _) • T (k - 1)), hlast]
    _ = (∑ j ∈ Finset.range (k - 2), (2 : ℚ) • T (j + 1)) + (2 : ℚ) • T 0 +
          (2 : ℚ) • T (k - 1) - (k : ℚ) • T 0 - (k : ℚ) • T (k - 1) := by abel

/-- Single-step propagation of additional symmetry derivations along `L` (`k = 1` or `k ≥ 3`). -/
theorem rankOneLax_addSymm_step (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    (hintR : ∀ a : A, D (intOp a) = a)
    (J : Ideal A) (hJ_deriv : ∀ x ∈ J, D x ∈ J) (hJ_int : ∀ x ∈ J, intOp (D x) = x)
    (hJ_intOp : ∀ x ∈ J, intOp x ∈ J)
    {δk : Derivation ℚ A A} (hcomm : ∀ a : A, δk (D a) = D (δk a))
    (hJ_δ : ∀ x ∈ J, δk x ∈ J)
    {ι : Type*} [Fintype ι] (f g : ι → A)
    (hfJ : ∀ α : ι, f α ∈ J) (hgJ : ∀ α : ι, g α ∈ J)
    {k : ℕ} (hk : 1 ≤ k) (hk_cases : k = 1 ∨ 3 ≤ k)
    {Ak : D.PseudoDiffOperator}
    (hAk_comm : Ak * rankOneLax D f g - rankOneLax D f g * Ak = (-2 : ℚ) • rankOneLax D f g ^ k)
    (hδf : ∀ α : ι, δk (f α) =
      (k : ℚ) • rankOneLaxIterEval D intOp f g (k - 1) (f α) +
        rankOneYEval D intOp (fun j α => rankOneLaxIterEval D intOp f g j (f α))
          (fun j α => rankOneLaxAdjIterEval D intOp f g j (g α)) k (f α) +
        evalDiff (posPart Ak) (f α))
    (hδg : ∀ α : ι, δk (g α) =
      (k : ℚ) • rankOneLaxAdjIterEval D intOp f g (k - 1) (g α) -
        rankOneYAdjEval D intOp (fun j α => rankOneLaxIterEval D intOp f g j (f α))
          (fun j α => rankOneLaxAdjIterEval D intOp f g j (g α)) k (g α) -
        evalDiff (formalAdjoint (posPart Ak)) (g α))
    {u : A} {c : ℚ}
    (hδu : δk u =
      c • rankOneLaxIterEval D intOp f g (k - 1) u +
        rankOneYEval D intOp (fun j α => rankOneLaxIterEval D intOp f g j (f α))
          (fun j α => rankOneLaxAdjIterEval D intOp f g j (g α)) k u +
        evalDiff (posPart Ak) u) :
    let fIter := fun j α => rankOneLaxIterEval D intOp f g j (f α)
    let gAdjIter := fun j α => rankOneLaxAdjIterEval D intOp f g j (g α)
    δk (rankOneLaxEval D intOp f g u) =
      (c + 2) • rankOneLaxIterEval D intOp f g k u +
        rankOneYEval D intOp fIter gAdjIter k (rankOneLaxEval D intOp f g u) +
        evalDiff (posPart Ak) (rankOneLaxEval D intOp f g u) := by
  intro fIter gAdjIter
  let L := rankOneLax D f g
  let Kk := posPart Ak
  let Yk_ev : A → A := rankOneYEval D intOp fIter gAdjIter k
  let Yk_adj : A → A := rankOneYAdjEval D intOp fIter gAdjIter k
  have hKk_neg : negPart Kk = 0 := negPart_posPart Ak
  have hKk_comm_pos : posPart (Kk * L - L * Kk) = (-2 : ℚ) • posPart (L ^ k) := by
    have hsub : posPart (Kk - Ak) = 0 := by
      have h := Derivation.PseudoDiffOperator.posPart_add_negPart Ak
      have hsub_eq : posPart Ak - Ak = -negPart Ak := by
        calc
          posPart Ak - Ak = posPart Ak - (posPart Ak + negPart Ak) := by nth_rw 2 [← h]
          _ = -negPart Ak := by abel
      dsimp only [Kk]
      rw [hsub_eq, Derivation.PseudoDiffOperator.posPart_neg, posPart_negPart, neg_zero]
    have h0 := posPart_comm_negPart_del_eq_zero (rankOneLax_posPart D f g) hsub
    have hsplit : Kk * L - L * Kk = (Ak * L - L * Ak) + ((Kk - Ak) * L - L * (Kk - Ak)) := by
      noncomm_ring
    rw [hsplit, posPart_add, h0, add_zero, hAk_comm, posPart_smul]
  have hL_comm_ev := evalDiff_posPart_comm_rankOneLax D intOp hintR J hJ_deriv hJ_int
    f g hgJ hKk_neg u
  rw [hKk_comm_pos, evalDiff_smul] at hL_comm_ev
  have hpow_de := rankOneLax_pow_eval_and_negPart D intOp hintR J hJ_deriv hJ_int hJ_intOp
    f g hfJ hgJ hk
  have hpow_u := hpow_de.2.1 u
  have hδL_exp : δk (rankOneLaxEval D intOp f g u) =
      (c - (k : ℚ)) • rankOneLaxEval D intOp f g (rankOneLaxIterEval D intOp f g (k - 1) u) +
        (k : ℚ) • rankOneLaxEval D intOp f g (rankOneLaxIterEval D intOp f g (k - 1) u) +
        (D (Yk_ev u) + ∑ α : ι, f α * intOp (g α * Yk_ev u)) +
        (D (evalDiff Kk u) + ∑ α : ι, f α * intOp (g α * evalDiff Kk u)) +
        ∑ α : ι,
          ((k : ℚ) • (fIter (k - 1) α * intOp (g α * u)) +
            (k : ℚ) • (f α * intOp (gAdjIter (k - 1) α * u))) +
        ∑ α : ι, (Yk_ev (f α) * intOp (g α * u) - f α * intOp (Yk_adj (g α) * u)) +
        ∑ α : ι, (evalDiff Kk (f α) * intOp (g α * u) -
          f α * intOp (evalDiff (formalAdjoint Kk) (g α) * u)) := by
    have hδu' : δk u =
        c • rankOneLaxIterEval D intOp f g (k - 1) u + Yk_ev u + evalDiff Kk u := hδu
    have hsplit_u : δk u = (c - (k : ℚ)) • rankOneLaxIterEval D intOp f g (k - 1) u +
        (k : ℚ) • rankOneLaxIterEval D intOp f g (k - 1) u + Yk_ev u + evalDiff Kk u := by
      rw [hδu', ← add_smul]
      simp only [sub_add_cancel]
    have hD_part : D (δk u) =
        (c - (k : ℚ)) • D (rankOneLaxIterEval D intOp f g (k - 1) u) +
          (k : ℚ) • D (rankOneLaxIterEval D intOp f g (k - 1) u) +
          D (Yk_ev u) + D (evalDiff Kk u) := by
      rw [hsplit_u, map_add, map_add, map_add, D.map_smul, D.map_smul]
    have hsum_δ : ∀ α : ι,
        δk (f α * intOp (g α * u)) =
          (c - (k : ℚ)) • (f α * intOp (g α * rankOneLaxIterEval D intOp f g (k - 1) u)) +
          (k : ℚ) • (f α * intOp (g α * rankOneLaxIterEval D intOp f g (k - 1) u)) +
          f α * intOp (g α * Yk_ev u) +
          f α * intOp (g α * evalDiff Kk u) +
          ((k : ℚ) • (fIter (k - 1) α * intOp (g α * u)) +
            (k : ℚ) • (f α * intOp (gAdjIter (k - 1) α * u))) +
          (Yk_ev (f α) * intOp (g α * u) - f α * intOp (Yk_adj (g α) * u)) +
          (evalDiff Kk (f α) * intOp (g α * u) -
            f α * intOp (evalDiff (formalAdjoint Kk) (g α) * u)) := fun α => by
      have hguJ : g α * u ∈ J := J.mul_mem_right u (hgJ α)
      have hδf' : δk (f α) =
          (k : ℚ) • fIter (k - 1) α + Yk_ev (f α) + evalDiff Kk (f α) := hδf α
      have hδg' : δk (g α) =
          (k : ℚ) • gAdjIter (k - 1) α - Yk_adj (g α) - evalDiff (formalAdjoint Kk) (g α) := hδg α
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul,
        deriv_comm_intOp_of_ideal D intOp hintR J hJ_int hJ_intOp hcomm hJ_δ hguJ,
        Derivation.leibniz, smul_eq_mul, smul_eq_mul, hδf', hδg', hsplit_u]
      simp only [mul_add, mul_sub, mul_smul_comm, intOp.map_add, intOp.map_sub, intOp.map_smul]
      simp_rw [mul_comm u, mul_comm (intOp (g α * u))]
      abel
    rw [rankOneLaxEval_def, map_add, hcomm, hD_part, map_sum]
    simp_rw [hsum_δ, Finset.sum_add_distrib, ← Finset.smul_sum, rankOneLaxEval_def, smul_add]
    abel
  have hk_step : rankOneLaxEval D intOp f g (rankOneLaxIterEval D intOp f g (k - 1) u) =
      rankOneLaxIterEval D intOp f g k u := by
    rw [← rankOneLaxIterEval_succ, Nat.sub_add_cancel hk]
  have hY_comb :
      (D (Yk_ev u) + ∑ α : ι, f α * intOp (g α * Yk_ev u)) - Yk_ev (rankOneLaxEval D intOp f g u) +
        ∑ α : ι, ((k : ℚ) • (fIter (k - 1) α * intOp (g α * u)) +
          (k : ℚ) • (f α * intOp (gAdjIter (k - 1) α * u))) +
        ∑ α : ι, (Yk_ev (f α) * intOp (g α * u) - f α * intOp (Yk_adj (g α) * u)) +
        (2 : ℚ) • evalDiff (posPart (L ^ k)) u =
      (2 : ℚ) • rankOneLaxIterEval D intOp f g k u := by
    rcases hk_cases with rfl | hk3
    · have hY0 : ∀ x : A, Yk_ev x = 0 := fun x => by simp [Yk_ev, rankOneYEval_def]
      have hYa0 : ∀ x : A, Yk_adj x = 0 := fun x => by simp [Yk_adj, rankOneYAdjEval_def]
      dsimp only [fIter, gAdjIter]
      simp only [hY0, hYa0, map_zero, zero_mul, mul_zero, sub_self,
        Finset.sum_const_zero, add_zero, zero_add, Nat.sub_self, Nat.cast_one, one_smul,
        rankOneLaxIterEval_zero, rankOneLaxAdjIterEval_zero]
      dsimp only at hpow_u
      simp only [pow_one, Finset.range_one, Finset.sum_singleton, Nat.sub_self,
        rankOneLaxIterEval_zero, rankOneLaxAdjIterEval_zero] at hpow_u
      have hsub := congrArg (fun z => (2 : ℚ) • z) hpow_u
      dsimp only [L] at hsub ⊢
      simp only [smul_add, two_smul, pow_one] at hsub ⊢
      rw [Finset.sum_add_distrib, ← hsub]
      abel
    · have hYk_diff :
          D (Yk_ev u) + ∑ α : ι, f α * intOp (g α * Yk_ev u) -
            Yk_ev (rankOneLaxEval D intOp f g u) +
            ∑ α : ι, (Yk_ev (f α) * intOp (g α * u) - f α * intOp (Yk_adj (g α) * u)) =
          ∑ β : ι, ∑ j ∈ Finset.range (k - 1),
            (2 * (j : ℚ) - ((k - 2 : ℕ) : ℚ)) •
              (fIter (k - 1 - j) β * intOp (gAdjIter j β * u) -
                fIter (k - 1 - (j + 1)) β * intOp (gAdjIter (j + 1) β * u)) := by
        have hDY : D (Yk_ev u) =
            ∑ β : ι, ∑ j ∈ Finset.range (k - 1),
              (2 * (j : ℚ) - ((k - 2 : ℕ) : ℚ)) •
                (D (fIter (k - 2 - j) β) * intOp (gAdjIter j β * u) +
                  fIter (k - 2 - j) β * (gAdjIter j β * u)) := by
          dsimp only [Yk_ev]
          rw [rankOneYEval_def, ite_eq_right (by omega), map_sum]
          refine Finset.sum_congr rfl fun β _ => ?_
          rw [map_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [D.map_smul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hintR, add_comm]
          congr 1
          ring
        have hg_Y :
            (∑ α : ι, f α * intOp (g α * Yk_ev u)) - ∑ α : ι, f α * intOp (Yk_adj (g α) * u) =
            ∑ β : ι, ∑ j ∈ Finset.range (k - 1),
              (2 * (j : ℚ) - ((k - 2 : ℕ) : ℚ)) •
                ((∑ α : ι, f α * intOp (g α * fIter (k - 2 - j) β)) *
                  intOp (gAdjIter j β * u)) := by
          rw [← Finset.sum_sub_distrib]
          have hterm_α : ∀ α : ι,
              f α * intOp (g α * Yk_ev u) - f α * intOp (Yk_adj (g α) * u) =
              ∑ β : ι, ∑ j ∈ Finset.range (k - 1),
                (2 * (j : ℚ) - ((k - 2 : ℕ) : ℚ)) •
                  (f α * (intOp (g α * fIter (k - 2 - j) β) * intOp (gAdjIter j β * u))) := by
            intro α
            dsimp only [Yk_ev, Yk_adj]
            rw [rankOneYEval_def, rankOneYAdjEval_def, ite_eq_right (by omega),
              ite_eq_right (by omega), neg_mul, intOp.map_neg, mul_neg, sub_neg_eq_add,
              Finset.mul_sum, Finset.sum_mul, map_sum, map_sum, Finset.mul_sum, Finset.mul_sum,
              ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun β _ => ?_
            rw [Finset.mul_sum, Finset.sum_mul, map_sum, map_sum, Finset.mul_sum, Finset.mul_sum,
              ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            simp only [smul_mul_assoc, mul_smul_comm, intOp.map_smul, ← smul_add]
            congr 1
            have hfaJ : g α * fIter (k - 2 - j) β ∈ J :=
              J.mul_mem_left _ (rankOneLaxIterEval_ideal D intOp J hJ_deriv f g hfJ _ (hfJ β))
            have hn := rankOne_nested_intOp_ideal D intOp hintR J hJ_int hJ_intOp
              (v := gAdjIter j β * u) hfaJ
            rw [← mul_assoc (g α), hn, ← mul_assoc (intOp (g α * fIter (k - 2 - j) β)),
              mul_comm (gAdjIter j β) (intOp (fIter (k - 2 - j) β * g α)),
              mul_comm (fIter (k - 2 - j) β) (g α)]
            ring
          simp_rw [hterm_α]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun β _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.smul_sum, Finset.sum_mul]
          congr 1
          refine Finset.sum_congr rfl fun α _ => ?_
          ring
        have hY_Lu :
            -Yk_ev (rankOneLaxEval D intOp f g u) + ∑ α : ι, Yk_ev (f α) * intOp (g α * u) =
            ∑ β : ι, ∑ j ∈ Finset.range (k - 1),
              (2 * (j : ℚ) - ((k - 2 : ℕ) : ℚ)) •
                (fIter (k - 2 - j) β * (-intOp (gAdjIter j β * rankOneLaxEval D intOp f g u) +
                  ∑ α : ι, intOp (gAdjIter j β * f α) * intOp (g α * u))) := by
          dsimp only [Yk_ev]
          simp_rw [rankOneYEval_def, ite_eq_right (by omega : ¬ k < 3)]
          rw [← Finset.sum_neg_distrib]
          simp_rw [Finset.sum_mul]
          conv_lhs => arg 2; rw [Finset.sum_comm]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun β _ => ?_
          rw [← Finset.sum_neg_distrib]
          have hswap :
              (∑ α : ι, ∑ j ∈ Finset.range (k - 1),
                ((2 * (j : ℚ) - ((k - 2 : ℕ) : ℚ)) •
                  (fIter (k - 2 - j) β * intOp (gAdjIter j β * f α))) * intOp (g α * u)) =
              ∑ j ∈ Finset.range (k - 1),
                (2 * (j : ℚ) - ((k - 2 : ℕ) : ℚ)) •
                  (fIter (k - 2 - j) β *
                    ∑ α : ι, intOp (gAdjIter j β * f α) * intOp (g α * u)) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            simp_rw [smul_mul_assoc, ← Finset.smul_sum, mul_assoc, ← Finset.mul_sum]
          have hswap_all :
              (∑ j ∈ Finset.range (k - 1),
                  -((2 * (j : ℚ) - ((k - 2 : ℕ) : ℚ)) •
                    (fIter (k - 2 - j) β * intOp (gAdjIter j β * rankOneLaxEval D intOp f g u)))) +
                ∑ α : ι, ∑ j ∈ Finset.range (k - 1),
                  ((2 * (j : ℚ) - ((k - 2 : ℕ) : ℚ)) •
                    (fIter (k - 2 - j) β * intOp (gAdjIter j β * f α))) * intOp (g α * u) =
              ∑ j ∈ Finset.range (k - 1),
                (2 * (j : ℚ) - ((k - 2 : ℕ) : ℚ)) •
                  (fIter (k - 2 - j) β * (-intOp (gAdjIter j β * rankOneLaxEval D intOp f g u) +
                    ∑ α : ι, intOp (gAdjIter j β * f α) * intOp (g α * u))) := by
            rw [hswap, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [← smul_neg, ← smul_add, mul_add, mul_neg]
          exact hswap_all
        have hstep_comb : ∀ (β : ι) (j : ℕ), j ∈ Finset.range (k - 1) →
            (D (fIter (k - 2 - j) β) * intOp (gAdjIter j β * u) +
              fIter (k - 2 - j) β * (gAdjIter j β * u)) +
            (∑ α : ι, f α * intOp (g α * fIter (k - 2 - j) β)) * intOp (gAdjIter j β * u) +
            fIter (k - 2 - j) β * (-intOp (gAdjIter j β * rankOneLaxEval D intOp f g u) +
              ∑ α : ι, intOp (gAdjIter j β * f α) * intOp (g α * u)) =
            fIter (k - 1 - j) β * intOp (gAdjIter j β * u) -
              fIter (k - 1 - (j + 1)) β * intOp (gAdjIter (j + 1) β * u) := fun β j hj => by
          have hj_lt : j < k - 1 := Finset.mem_range.mp hj
          have hbJ : gAdjIter j β ∈ J :=
            rankOneLaxAdjIterEval_ideal D intOp J hJ_deriv f g hgJ j (hgJ β)
          have hgr := green_identity_rankOneLax D intOp hintR J hJ_int hJ_intOp f g hbJ u
          have hg_eq : gAdjIter j β * u - intOp (gAdjIter j β * rankOneLaxEval D intOp f g u) +
              ∑ α : ι, intOp (gAdjIter j β * f α) * intOp (g α * u) =
              -intOp (gAdjIter (j + 1) β * u) := by
            dsimp only [gAdjIter]
            rw [rankOneLaxAdjIterEval_succ]
            simp_rw [mul_comm (f _) (gAdjIter j β)] at hgr
            linear_combination -hgr
          have hidx1 : (k - 2 - j) + 1 = k - 1 - j := by omega
          have hidx2 : k - 2 - j = k - 1 - (j + 1) := by omega
          have hf_step : (D (fIter (k - 2 - j) β) +
              ∑ α : ι, f α * intOp (g α * fIter (k - 2 - j) β)) * intOp (gAdjIter j β * u) =
              fIter (k - 1 - j) β * intOp (gAdjIter j β * u) := by
            dsimp only [fIter]
            rw [← rankOneLaxEval_def, ← rankOneLaxIterEval_succ, hidx1]
          rw [← hf_step, hidx2]
          linear_combination fIter (k - 1 - (j + 1)) β * hg_eq
        calc
          D (Yk_ev u) + ∑ α : ι, f α * intOp (g α * Yk_ev u) -
              Yk_ev (rankOneLaxEval D intOp f g u) +
              ∑ α : ι, (Yk_ev (f α) * intOp (g α * u) - f α * intOp (Yk_adj (g α) * u))
            = (D (Yk_ev u)) +
                ((∑ α : ι, f α * intOp (g α * Yk_ev u)) - ∑ α : ι, f α * intOp (Yk_adj (g α) * u)) +
                (-Yk_ev (rankOneLaxEval D intOp f g u) +
                  ∑ α : ι, Yk_ev (f α) * intOp (g α * u)) := by
              simp only [Finset.sum_sub_distrib]; abel
          _ = ∑ β : ι, ∑ j ∈ Finset.range (k - 1),
                (2 * (j : ℚ) - ((k - 2 : ℕ) : ℚ)) •
                  (fIter (k - 1 - j) β * intOp (gAdjIter j β * u) -
                    fIter (k - 1 - (j + 1)) β * intOp (gAdjIter (j + 1) β * u)) := by
              rw [hDY, hg_Y, hY_Lu, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun β _ => ?_
              rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun j hj => ?_
              rw [← smul_add, ← smul_add]
              congr 1
              exact hstep_comb β j hj
      have htele :
          (∑ β : ι, ∑ j ∈ Finset.range (k - 1),
            (2 * (j : ℚ) - ((k - 2 : ℕ) : ℚ)) •
              (fIter (k - 1 - j) β * intOp (gAdjIter j β * u) -
                fIter (k - 1 - (j + 1)) β * intOp (gAdjIter (j + 1) β * u))) =
          (2 : ℚ) • (∑ β : ι, ∑ j ∈ Finset.range k,
              fIter (k - 1 - j) β * intOp (gAdjIter j β * u)) -
            (k : ℚ) • ∑ β : ι, fIter (k - 1) β * intOp (g β * u) -
            (k : ℚ) • ∑ β : ι, f β * intOp (gAdjIter (k - 1) β * u) := by
        simp_rw [rankOneY_telescoping _ hk3, Finset.sum_sub_distrib, ← Finset.smul_sum]
        simp [fIter, gAdjIter]
      have hrearr_Y :
          (D (Yk_ev u) + ∑ α : ι, f α * intOp (g α * Yk_ev u)) -
              Yk_ev (rankOneLaxEval D intOp f g u) +
            ∑ α : ι, ((k : ℚ) • (fIter (k - 1) α * intOp (g α * u)) +
              (k : ℚ) • (f α * intOp (gAdjIter (k - 1) α * u))) +
            ∑ α : ι, (Yk_ev (f α) * intOp (g α * u) - f α * intOp (Yk_adj (g α) * u)) +
            (2 : ℚ) • evalDiff (posPart (L ^ k)) u =
          (D (Yk_ev u) + ∑ α : ι, f α * intOp (g α * Yk_ev u) -
              Yk_ev (rankOneLaxEval D intOp f g u) +
              ∑ α : ι, (Yk_ev (f α) * intOp (g α * u) - f α * intOp (Yk_adj (g α) * u))) +
            (k : ℚ) • ∑ α : ι, fIter (k - 1) α * intOp (g α * u) +
            (k : ℚ) • ∑ α : ι, f α * intOp (gAdjIter (k - 1) α * u) +
            (2 : ℚ) • evalDiff (posPart (L ^ k)) u := by
        simp only [Finset.sum_add_distrib, ← Finset.smul_sum]
        abel
      rw [hrearr_Y, hYk_diff, htele]
      have hpow_2 := congrArg (fun z => (2 : ℚ) • z) hpow_u
      dsimp only [L] at hpow_2 ⊢
      dsimp only [fIter, gAdjIter]
      rw [smul_add] at hpow_2
      rw [← hpow_2]
      abel
  have hK_ev :
      (D (evalDiff Kk u) + ∑ α : ι, f α * intOp (g α * evalDiff Kk u)) +
        ∑ α : ι, (evalDiff Kk (f α) * intOp (g α * u) -
          f α * intOp (evalDiff (formalAdjoint Kk) (g α) * u)) =
      evalDiff Kk (rankOneLaxEval D intOp f g u) + (2 : ℚ) • evalDiff (posPart (L ^ k)) u := by
    have hL_ev : D (evalDiff Kk u) + ∑ α : ι, f α * intOp (g α * evalDiff Kk u) =
        rankOneLaxEval D intOp f g (evalDiff Kk u) := (rankOneLaxEval_def _ _ _ _ _).symm
    rw [hL_ev, ← sub_eq_zero]
    have hrew : rankOneLaxEval D intOp f g (evalDiff Kk u) +
          ∑ α : ι, (evalDiff Kk (f α) * intOp (g α * u) -
            f α * intOp (evalDiff (formalAdjoint Kk) (g α) * u)) -
          (evalDiff Kk (rankOneLaxEval D intOp f g u) + (2 : ℚ) • evalDiff (posPart (L ^ k)) u) =
        -(evalDiff Kk (rankOneLaxEval D intOp f g u) -
            rankOneLaxEval D intOp f g (evalDiff Kk u) -
            ∑ α : ι, (evalDiff Kk (f α) * intOp (g α * u) -
              f α * intOp (evalDiff (formalAdjoint Kk) (g α) * u)) -
            (-2 : ℚ) • evalDiff (posPart (L ^ k)) u) := by
      rw [neg_smul]; abel
    rw [hrew, sub_eq_zero.mpr hL_comm_ev, neg_zero]
  have hrearr_all :
      (c - (k : ℚ)) • rankOneLaxEval D intOp f g (rankOneLaxIterEval D intOp f g (k - 1) u) +
          (k : ℚ) • rankOneLaxEval D intOp f g (rankOneLaxIterEval D intOp f g (k - 1) u) +
          (D (Yk_ev u) + ∑ α : ι, f α * intOp (g α * Yk_ev u)) +
          (D (evalDiff Kk u) + ∑ α : ι, f α * intOp (g α * evalDiff Kk u)) +
          ∑ α : ι, ((k : ℚ) • (fIter (k - 1) α * intOp (g α * u)) +
            (k : ℚ) • (f α * intOp (gAdjIter (k - 1) α * u))) +
          ∑ α : ι, (Yk_ev (f α) * intOp (g α * u) - f α * intOp (Yk_adj (g α) * u)) +
          ∑ α : ι, (evalDiff Kk (f α) * intOp (g α * u) -
            f α * intOp (evalDiff (formalAdjoint Kk) (g α) * u)) =
        (c - (k : ℚ)) • rankOneLaxEval D intOp f g (rankOneLaxIterEval D intOp f g (k - 1) u) +
          (k : ℚ) • rankOneLaxEval D intOp f g (rankOneLaxIterEval D intOp f g (k - 1) u) +
          ((D (Yk_ev u) + ∑ α : ι, f α * intOp (g α * Yk_ev u)) -
              Yk_ev (rankOneLaxEval D intOp f g u) +
            ∑ α : ι, ((k : ℚ) • (fIter (k - 1) α * intOp (g α * u)) +
              (k : ℚ) • (f α * intOp (gAdjIter (k - 1) α * u))) +
            ∑ α : ι, (Yk_ev (f α) * intOp (g α * u) - f α * intOp (Yk_adj (g α) * u)) +
            (2 : ℚ) • evalDiff (posPart (L ^ k)) u) +
          ((D (evalDiff Kk u) + ∑ α : ι, f α * intOp (g α * evalDiff Kk u)) +
            ∑ α : ι, (evalDiff Kk (f α) * intOp (g α * u) -
              f α * intOp (evalDiff (formalAdjoint Kk) (g α) * u)) -
            (2 : ℚ) • evalDiff (posPart (L ^ k)) u) +
          Yk_ev (rankOneLaxEval D intOp f g u) := by
    abel
  rw [hδL_exp, hrearr_all, hY_comb, hK_ev, hk_step]
  module

/-- Iterated propagation of additional symmetry derivations along `L^a(w)`. -/
theorem rankOneLaxIterEval_addSymm_flow (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    (hintR : ∀ a : A, D (intOp a) = a)
    (J : Ideal A) (hJ_deriv : ∀ x ∈ J, D x ∈ J) (hJ_int : ∀ x ∈ J, intOp (D x) = x)
    (hJ_intOp : ∀ x ∈ J, intOp x ∈ J)
    {δk : Derivation ℚ A A} (hcomm : ∀ a : A, δk (D a) = D (δk a))
    (hJ_δ : ∀ x ∈ J, δk x ∈ J)
    {ι : Type*} [Fintype ι] (f g : ι → A)
    (hfJ : ∀ α : ι, f α ∈ J) (hgJ : ∀ α : ι, g α ∈ J)
    {k : ℕ} (hk : 1 ≤ k) (hk_cases : k = 1 ∨ 3 ≤ k)
    {Ak : D.PseudoDiffOperator}
    (hAk_comm : Ak * rankOneLax D f g - rankOneLax D f g * Ak = (-2 : ℚ) • rankOneLax D f g ^ k)
    (hδf : ∀ α : ι, δk (f α) =
      (k : ℚ) • rankOneLaxIterEval D intOp f g (k - 1) (f α) +
        rankOneYEval D intOp (fun j α => rankOneLaxIterEval D intOp f g j (f α))
          (fun j α => rankOneLaxAdjIterEval D intOp f g j (g α)) k (f α) +
        evalDiff (posPart Ak) (f α))
    (hδg : ∀ α : ι, δk (g α) =
      (k : ℚ) • rankOneLaxAdjIterEval D intOp f g (k - 1) (g α) -
        rankOneYAdjEval D intOp (fun j α => rankOneLaxIterEval D intOp f g j (f α))
          (fun j α => rankOneLaxAdjIterEval D intOp f g j (g α)) k (g α) -
        evalDiff (formalAdjoint (posPart Ak)) (g α))
    {w : A}
    (hδw : δk w =
      (k : ℚ) • rankOneLaxIterEval D intOp f g (k - 1) w +
        rankOneYEval D intOp (fun j α => rankOneLaxIterEval D intOp f g j (f α))
          (fun j α => rankOneLaxAdjIterEval D intOp f g j (g α)) k w +
        evalDiff (posPart Ak) w)
    (a : ℕ) :
    let fIter := fun j α => rankOneLaxIterEval D intOp f g j (f α)
    let gAdjIter := fun j α => rankOneLaxAdjIterEval D intOp f g j (g α)
    δk (rankOneLaxIterEval D intOp f g a w) =
      ((k + 2 * a : ℕ) : ℚ) • rankOneLaxIterEval D intOp f g (k - 1 + a) w +
        rankOneYEval D intOp fIter gAdjIter k (rankOneLaxIterEval D intOp f g a w) +
        evalDiff (posPart Ak) (rankOneLaxIterEval D intOp f g a w) := by
  intro fIter gAdjIter
  induction a with
  | zero => simpa using hδw
  | succ a ih =>
    rw [rankOneLaxIterEval_add_idx D intOp f g (k - 1) a w] at ih
    have hstep := rankOneLax_addSymm_step D intOp hintR J hJ_deriv hJ_int hJ_intOp hcomm hJ_δ
      f g hfJ hgJ hk hk_cases hAk_comm hδf hδg ih
    rw [rankOneLaxIterEval_succ]
    rw [← rankOneLaxIterEval_add_idx D intOp f g k a w,
      show k + a = k - 1 + (a + 1) by omega,
      show ((k + 2 * a : ℕ) : ℚ) + 2 = ((k + 2 * (a + 1) : ℕ) : ℚ) by push_cast; ring] at hstep
    exact hstep

private lemma rankOneYAdjEval_neg_eq_swap (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    {ι : Type*} [Fintype ι] (f g : ι → A) {k : ℕ} (hk : Odd k) (u : A) :
    -rankOneYAdjEval D intOp
        (fun j α => rankOneLaxIterEval D intOp f g j (f α))
        (fun j α => rankOneLaxAdjIterEval D intOp f g j (g α)) k u =
      rankOneYEval D intOp
        (fun j α => rankOneLaxIterEval D intOp g f j (g α))
        (fun j α => rankOneLaxAdjIterEval D intOp g f j (f α)) k u := by
  rw [rankOneYAdjEval_def, rankOneYEval_def]
  split_ifs with hk3
  · simp
  · have hk2_odd : Odd (k - 2) := by obtain ⟨t, rfl⟩ := hk; exact ⟨t - 1, by omega⟩
    have hk2_neg : (-1 : ℚ) ^ (k - 2) = -1 := hk2_odd.neg_one_pow
    rw [neg_neg]
    refine Finset.sum_congr rfl fun α _ => ?_
    have hrefl := Finset.sum_range_reflect (fun j =>
      (2 * (j : ℚ) - ((k - 2 : ℕ) : ℚ)) •
        (rankOneLaxIterEval D intOp g f (k - 2 - j) (g α) *
          intOp (rankOneLaxAdjIterEval D intOp g f j (f α) * u))) (k - 1)
    rw [← hrefl]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_lt : j < k - 1 := Finset.mem_range.mp hj
    have hidx1 : k - 1 - 1 - j = k - 2 - j := by omega
    have hidx2 : k - 2 - (k - 2 - j) = j := by omega
    have hpow : (-1 : ℚ) ^ j * (-1 : ℚ) ^ (k - 2 - j) = -1 := by
      rw [← pow_add, Nat.add_sub_of_le (by omega : j ≤ k - 2), hk2_neg]
    have hcoeff : 2 * ((k - 2 - j : ℕ) : ℚ) - ((k - 2 : ℕ) : ℚ) =
        -(2 * (j : ℚ) - ((k - 2 : ℕ) : ℚ)) := by
      rw [Nat.cast_sub (by omega : j ≤ k - 2)]; ring
    rw [hidx1, hidx2, hcoeff, rankOneLaxAdjIterEval_eq_neg_one_pow_swap D intOp f g j (g α),
      rankOneLaxAdjIterEval_eq_neg_one_pow_swap D intOp g f (k - 2 - j) (f α)]
    simp only [smul_mul_assoc, intOp.map_smul, mul_smul_comm, smul_smul]
    congr 1
    have hneg_pow : (-1 : ℚ) ^ j = -(-1 : ℚ) ^ (k - 2 - j) := by
      have hsq : (-1 : ℚ) ^ (k - 2 - j) * (-1 : ℚ) ^ (k - 2 - j) = 1 := by
        rw [← pow_add, ← two_mul, Even.neg_one_pow (even_two_mul _)]
      calc
        (-1 : ℚ) ^ j = (-1 : ℚ) ^ j * ((-1 : ℚ) ^ (k - 2 - j) * (-1 : ℚ) ^ (k - 2 - j)) := by
          rw [hsq, mul_one]
        _ = -(-1 : ℚ) ^ (k - 2 - j) := by rw [← mul_assoc, hpow]; ring
    rw [hneg_pow]
    ring

/-- Iterated propagation of additional symmetry derivations along adjoint iterates `(L^*)^a(g)`. -/
theorem rankOneLaxAdjIterEval_addSymm_flow (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    (hintR : ∀ a : A, D (intOp a) = a)
    (J : Ideal A) (hJ_deriv : ∀ x ∈ J, D x ∈ J) (hJ_int : ∀ x ∈ J, intOp (D x) = x)
    (hJ_intOp : ∀ x ∈ J, intOp x ∈ J)
    {δk : Derivation ℚ A A} (hcomm : ∀ a : A, δk (D a) = D (δk a))
    (hJ_δ : ∀ x ∈ J, δk x ∈ J)
    {ι : Type*} [Fintype ι] (f g : ι → A)
    (hfJ : ∀ α : ι, f α ∈ J) (hgJ : ∀ α : ι, g α ∈ J)
    {k : ℕ} (hk : Odd k)
    {Ak : D.PseudoDiffOperator}
    (hAk_comm : Ak * rankOneLax D f g - rankOneLax D f g * Ak = (-2 : ℚ) • rankOneLax D f g ^ k)
    (hδf : ∀ α : ι, δk (f α) =
      (k : ℚ) • rankOneLaxIterEval D intOp f g (k - 1) (f α) +
        rankOneYEval D intOp (fun j α => rankOneLaxIterEval D intOp f g j (f α))
          (fun j α => rankOneLaxAdjIterEval D intOp f g j (g α)) k (f α) +
        evalDiff (posPart Ak) (f α))
    (hδg : ∀ α : ι, δk (g α) =
      (k : ℚ) • rankOneLaxAdjIterEval D intOp f g (k - 1) (g α) -
        rankOneYAdjEval D intOp (fun j α => rankOneLaxIterEval D intOp f g j (f α))
          (fun j α => rankOneLaxAdjIterEval D intOp f g j (g α)) k (g α) -
        evalDiff (formalAdjoint (posPart Ak)) (g α))
    (α : ι) (a : ℕ) :
    let fIter := fun j β => rankOneLaxIterEval D intOp f g j (f β)
    let gAdjIter := fun j β => rankOneLaxAdjIterEval D intOp f g j (g β)
    δk (gAdjIter a α) =
      ((k + 2 * a : ℕ) : ℚ) • gAdjIter (k - 1 + a) α -
        rankOneYAdjEval D intOp fIter gAdjIter k (gAdjIter a α) -
        evalDiff (formalAdjoint (posPart Ak)) (gAdjIter a α) := by
  intro fIter gAdjIter
  let L := rankOneLax D f g
  let Lsw := rankOneLax D g f
  let Ak_sw := -formalAdjoint Ak
  have hk_cases : k = 1 ∨ 3 ≤ k := by obtain ⟨t, rfl⟩ := hk; omega
  have hAk_sw : Ak_sw * Lsw - Lsw * Ak_sw = (-2 : ℚ) • Lsw ^ k := by
    have hLadj : formalAdjoint L = -Lsw := rankOneLax_formalAdjoint D f g
    have hpow_neg : (-Lsw) ^ k = -(Lsw ^ k) := by
      rw [← neg_one_smul ℚ Lsw, smul_pow, hk.neg_one_pow, neg_one_smul]
    have hpow_adj_gen : ∀ n : ℕ, formalAdjoint (L ^ n) = (-Lsw) ^ n := fun n => by
      induction n with
      | zero => simp [formalAdjoint_one]
      | succ n ih => rw [pow_succ', pow_succ, formalAdjoint_mul, hLadj, ih]
    have h1 := congrArg formalAdjoint hAk_comm
    rw [formalAdjoint_sub, formalAdjoint_mul, formalAdjoint_mul, formalAdjoint_smul, hLadj,
      hpow_adj_gen k, hpow_neg] at h1
    have h1' := congrArg Neg.neg h1
    simp only [neg_mul, mul_neg, smul_neg, neg_neg] at h1'
    dsimp only [Ak_sw]
    simp only [neg_mul, mul_neg]
    rw [← h1']
    abel
  have hpos_Ak_sw : posPart Ak_sw = -formalAdjoint (posPart Ak) := by
    dsimp only [Ak_sw]; rw [Derivation.PseudoDiffOperator.posPart_neg, formalAdjoint_posPart]
  have hδg_sw : ∀ β : ι, δk (g β) =
      (k : ℚ) • rankOneLaxIterEval D intOp g f (k - 1) (g β) +
        rankOneYEval D intOp (fun j γ => rankOneLaxIterEval D intOp g f j (g γ))
          (fun j γ => rankOneLaxAdjIterEval D intOp g f j (f γ)) k (g β) +
        evalDiff (posPart Ak_sw) (g β) := fun β => by
    have hk1_even : Even (k - 1) := by obtain ⟨t, rfl⟩ := hk; exact ⟨t, by omega⟩
    rw [hδg β, hpos_Ak_sw, evalDiff_neg,
      ← rankOneYAdjEval_neg_eq_swap D intOp f g hk,
      rankOneLaxAdjIterEval_eq_neg_one_pow_swap D intOp f g (k - 1) (g β),
      hk1_even.neg_one_pow, one_smul]
    ring
  have hδf_sw : ∀ β : ι, δk (f β) =
      (k : ℚ) • rankOneLaxAdjIterEval D intOp g f (k - 1) (f β) -
        rankOneYAdjEval D intOp (fun j γ => rankOneLaxIterEval D intOp g f j (g γ))
          (fun j γ => rankOneLaxAdjIterEval D intOp g f j (f γ)) k (f β) -
        evalDiff (formalAdjoint (posPart Ak_sw)) (f β) := fun β => by
    have hk1_even : Even (k - 1) := by obtain ⟨t, rfl⟩ := hk; exact ⟨t, by omega⟩
    rw [hδf β, hpos_Ak_sw, formalAdjoint_neg, formalAdjoint_formalAdjoint, evalDiff_neg,
      ← rankOneYAdjEval_neg_eq_swap D intOp g f hk,
      rankOneLaxAdjIterEval_eq_neg_one_pow_swap D intOp g f (k - 1) (f β),
      hk1_even.neg_one_pow, one_smul, sub_neg_eq_add]
    ring
  have hflow := rankOneLaxIterEval_addSymm_flow D intOp hintR J hJ_deriv hJ_int hJ_intOp
    hcomm hJ_δ g f hgJ hfJ hk.pos hk_cases hAk_sw hδg_sw hδf_sw (hδg_sw α) a
  have hk1_neg : (-1 : ℚ) ^ (k - 1 + a) = (-1 : ℚ) ^ a := by
    have hk1_even : Even (k - 1) := by obtain ⟨t, rfl⟩ := hk; exact ⟨t, by omega⟩
    rw [pow_add, hk1_even.neg_one_pow, one_mul]
  dsimp only [gAdjIter]
  rw [rankOneLaxAdjIterEval_eq_neg_one_pow_swap, δk.map_smul, hflow,
    rankOneLaxAdjIterEval_eq_neg_one_pow_swap, hk1_neg, hpos_Ak_sw, evalDiff_neg]
  simp only [smul_add, smul_neg, smul_comm ((-1 : ℚ) ^ a) (((k + 2 * a : ℕ) : ℚ))]
  rw [← rankOneYAdjEval_neg_eq_swap D intOp f g hk, smul_neg, ← rankOneYAdjEval_smul,
    ← evalDiff_map_smul]
  abel

end RankOneAddSymm

end Papers.arxiv_1007_2701
