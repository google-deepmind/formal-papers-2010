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

public import Papers.arxiv_1007_2701.ConstrainedOperators

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Unified Rank-One Constrained Lax Power and Adjoint Evaluators

This module develops the unified iterated-action and power decomposition calculus for arbitrary
rank-one constrained Lax operators `L = ∂ + ∑_{α ∈ ι} f_α ∂⁻¹ g_α` over a differential
commutative `ℚ`-algebra `(A, D)` with antiderivative `intOp` and boundary ideal `J`.

## Main declarations

- `rankOneLaxEval`, `rankOneLaxAdjEval`, `rankOneLaxIterEval`, `rankOneLaxAdjIterEval`, and
  `rankOneYOperator` / `rankOneYEval` / `rankOneYAdjEval`.
- `posPart_negPart_mul_del`, `posPart_comm_negPart_del_eq_zero`, and
  `evalDiff_posPart_rankOneOp_mul`.
- `deriv_comm_intOp_of_ideal`: commutation of `D`-commuting `J`-preserving derivations with `intOp`.
- `rankOneLax_pow_eval_and_negPart`: simultaneous inductive characterization of `(L^k)_-`,
  `(L^k)_+(h)`, and `(L^k)_+^*(v)`.

## Source correspondence

- `main.tex` (`arXiv:1007.2701v1`): Sections 3 and 4
  (`\label{cCKPLKNEG}`, Lemmas 3.1 and 4.1, and power-iteration steps of Theorems 3.1–3.3 and
  4.1–4.3).

## Formalization notes

None.
-/

public section

universe u

namespace Papers.arxiv_1007_2701

open Derivation.PseudoDiffOperator

section RankOneEvaluators

variable {A : Type u} [CommRing A] [Algebra ℚ A]

/-- Action of `L = ∂ + ∑_{α ∈ ι} f_α ∂⁻¹ g_α` on `u : A` with respect to `intOp`. -/
@[expose] noncomputable def rankOneLaxEval (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    {ι : Type*} [Fintype ι] (f g : ι → A) (u : A) : A :=
  D u + ∑ α : ι, f α * intOp (g α * u)

/-- Unfolding lemma for `rankOneLaxEval`. -/
theorem rankOneLaxEval_def (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    {ι : Type*} [Fintype ι] (f g : ι → A) (u : A) :
    rankOneLaxEval D intOp f g u = D u + ∑ α : ι, f α * intOp (g α * u) := rfl

/-- Additivity of `rankOneLaxEval` in its input function. -/
theorem rankOneLaxEval_add (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    {ι : Type*} [Fintype ι] (f g : ι → A) (u₁ u₂ : A) :
    rankOneLaxEval D intOp f g (u₁ + u₂) =
      rankOneLaxEval D intOp f g u₁ + rankOneLaxEval D intOp f g u₂ := by
  simp only [rankOneLaxEval_def, map_add, mul_add, Finset.sum_add_distrib]
  abel

/-- `ℚ`-linearity of `rankOneLaxEval` in its input function. -/
theorem rankOneLaxEval_smul (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    {ι : Type*} [Fintype ι] (f g : ι → A) (c : ℚ) (u : A) :
    rankOneLaxEval D intOp f g (c • u) = c • rankOneLaxEval D intOp f g u := by
  simp only [rankOneLaxEval_def, D.map_smul, map_smul, mul_smul_comm, smul_add, Finset.smul_sum]

/-- Action of `L^* = -∂ - ∑_{α ∈ ι} g_α ∂⁻¹ f_α` on `v : A` with respect to `intOp`. -/
@[expose] noncomputable def rankOneLaxAdjEval (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    {ι : Type*} [Fintype ι] (f g : ι → A) (v : A) : A :=
  -D v - ∑ α : ι, g α * intOp (f α * v)

/-- Unfolding lemma for `rankOneLaxAdjEval`. -/
theorem rankOneLaxAdjEval_def (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    {ι : Type*} [Fintype ι] (f g : ι → A) (v : A) :
    rankOneLaxAdjEval D intOp f g v = -D v - ∑ α : ι, g α * intOp (f α * v) := rfl

/-- Symmetry relation `rankOneLaxAdjEval D intOp f g v = -rankOneLaxEval D intOp g f v`. -/
theorem rankOneLaxAdjEval_eq_neg_swap (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    {ι : Type*} [Fintype ι] (f g : ι → A) (v : A) :
    rankOneLaxAdjEval D intOp f g v = -rankOneLaxEval D intOp g f v := by
  rw [rankOneLaxAdjEval_def, rankOneLaxEval_def]; abel

/-- Additivity of `rankOneLaxAdjEval` in its input function. -/
theorem rankOneLaxAdjEval_add (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    {ι : Type*} [Fintype ι] (f g : ι → A) (v₁ v₂ : A) :
    rankOneLaxAdjEval D intOp f g (v₁ + v₂) =
      rankOneLaxAdjEval D intOp f g v₁ + rankOneLaxAdjEval D intOp f g v₂ := by
  simp only [rankOneLaxAdjEval_eq_neg_swap, rankOneLaxEval_add, neg_add]

/-- `ℚ`-linearity of `rankOneLaxAdjEval` in its input function. -/
theorem rankOneLaxAdjEval_smul (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    {ι : Type*} [Fintype ι] (f g : ι → A) (c : ℚ) (v : A) :
    rankOneLaxAdjEval D intOp f g (c • v) = c • rankOneLaxAdjEval D intOp f g v := by
  simp only [rankOneLaxAdjEval_eq_neg_swap, rankOneLaxEval_smul, smul_neg]

/-- Iterated action `L^n(u)` on `u : A`. -/
@[expose] noncomputable def rankOneLaxIterEval (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    {ι : Type*} [Fintype ι] (f g : ι → A) : ℕ → A → A
  | 0, u => u
  | n + 1, u => rankOneLaxEval D intOp f g (rankOneLaxIterEval D intOp f g n u)

@[simp] theorem rankOneLaxIterEval_zero (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    {ι : Type*} [Fintype ι] (f g : ι → A) (u : A) :
    rankOneLaxIterEval D intOp f g 0 u = u := rfl

@[simp] theorem rankOneLaxIterEval_succ (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    {ι : Type*} [Fintype ι] (f g : ι → A) (n : ℕ) (u : A) :
    rankOneLaxIterEval D intOp f g (n + 1) u =
      rankOneLaxEval D intOp f g (rankOneLaxIterEval D intOp f g n u) := rfl

theorem rankOneLaxIterEval_succ_right (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    {ι : Type*} [Fintype ι] (f g : ι → A) (n : ℕ) (u : A) :
    rankOneLaxIterEval D intOp f g (n + 1) u =
      rankOneLaxIterEval D intOp f g n (rankOneLaxEval D intOp f g u) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rankOneLaxIterEval_succ, ih, ← rankOneLaxIterEval_succ]

theorem rankOneLaxIterEval_add_idx (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    {ι : Type*} [Fintype ι] (f g : ι → A) (m n : ℕ) (u : A) :
    rankOneLaxIterEval D intOp f g (m + n) u =
      rankOneLaxIterEval D intOp f g m (rankOneLaxIterEval D intOp f g n u) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_add, rankOneLaxIterEval_succ, ih, rankOneLaxIterEval_succ]

theorem rankOneLaxIterEval_add (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    {ι : Type*} [Fintype ι] (f g : ι → A) (n : ℕ) (u₁ u₂ : A) :
    rankOneLaxIterEval D intOp f g n (u₁ + u₂) =
      rankOneLaxIterEval D intOp f g n u₁ + rankOneLaxIterEval D intOp f g n u₂ := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [rankOneLaxIterEval_succ, ih, rankOneLaxEval_add]

theorem rankOneLaxIterEval_smul (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    {ι : Type*} [Fintype ι] (f g : ι → A) (n : ℕ) (c : ℚ) (u : A) :
    rankOneLaxIterEval D intOp f g n (c • u) = c • rankOneLaxIterEval D intOp f g n u := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [rankOneLaxIterEval_succ, ih, rankOneLaxEval_smul]

theorem rankOneLaxIterEval_neg (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    {ι : Type*} [Fintype ι] (f g : ι → A) (n : ℕ) (u : A) :
    rankOneLaxIterEval D intOp f g n (-u) = -rankOneLaxIterEval D intOp f g n u := by
  simpa only [neg_one_smul] using rankOneLaxIterEval_smul D intOp f g n (-1 : ℚ) u

theorem rankOneLaxIterEval_sum {γ : Type*} (s : Finset γ) (D : Derivation ℚ A A)
    (intOp : A →ₗ[ℚ] A) {ι : Type*} [Fintype ι] (f g : ι → A) (n : ℕ) (h : γ → A) :
    rankOneLaxIterEval D intOp f g n (∑ x ∈ s, h x) =
      ∑ x ∈ s, rankOneLaxIterEval D intOp f g n (h x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty, zero_smul] using
      rankOneLaxIterEval_smul D intOp f g n (0 : ℚ) (0 : A)
  | @insert x t hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, rankOneLaxIterEval_add, ih]

/-- Iterated action `(L^*)^n(v)` on `v : A`. -/
@[expose] noncomputable def rankOneLaxAdjIterEval (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    {ι : Type*} [Fintype ι] (f g : ι → A) : ℕ → A → A
  | 0, v => v
  | n + 1, v => rankOneLaxAdjEval D intOp f g (rankOneLaxAdjIterEval D intOp f g n v)

@[simp] theorem rankOneLaxAdjIterEval_zero (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    {ι : Type*} [Fintype ι] (f g : ι → A) (v : A) :
    rankOneLaxAdjIterEval D intOp f g 0 v = v := rfl

@[simp] theorem rankOneLaxAdjIterEval_succ (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    {ι : Type*} [Fintype ι] (f g : ι → A) (n : ℕ) (v : A) :
    rankOneLaxAdjIterEval D intOp f g (n + 1) v =
      rankOneLaxAdjEval D intOp f g (rankOneLaxAdjIterEval D intOp f g n v) := rfl

theorem rankOneLaxAdjIterEval_succ_right (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    {ι : Type*} [Fintype ι] (f g : ι → A) (n : ℕ) (v : A) :
    rankOneLaxAdjIterEval D intOp f g (n + 1) v =
      rankOneLaxAdjIterEval D intOp f g n (rankOneLaxAdjEval D intOp f g v) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rankOneLaxAdjIterEval_succ, ih, ← rankOneLaxAdjIterEval_succ]

theorem rankOneLaxAdjIterEval_add (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    {ι : Type*} [Fintype ι] (f g : ι → A) (n : ℕ) (v₁ v₂ : A) :
    rankOneLaxAdjIterEval D intOp f g n (v₁ + v₂) =
      rankOneLaxAdjIterEval D intOp f g n v₁ + rankOneLaxAdjIterEval D intOp f g n v₂ := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [rankOneLaxAdjIterEval_succ, ih, rankOneLaxAdjEval_add]

theorem rankOneLaxAdjIterEval_smul (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    {ι : Type*} [Fintype ι] (f g : ι → A) (n : ℕ) (c : ℚ) (v : A) :
    rankOneLaxAdjIterEval D intOp f g n (c • v) =
      c • rankOneLaxAdjIterEval D intOp f g n v := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [rankOneLaxAdjIterEval_succ, ih, rankOneLaxAdjEval_smul]

theorem rankOneLaxAdjIterEval_sum {γ : Type*} (s : Finset γ) (D : Derivation ℚ A A)
    (intOp : A →ₗ[ℚ] A) {ι : Type*} [Fintype ι] (f g : ι → A) (n : ℕ) (h : γ → A) :
    rankOneLaxAdjIterEval D intOp f g n (∑ x ∈ s, h x) =
      ∑ x ∈ s, rankOneLaxAdjIterEval D intOp f g n (h x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty, zero_smul] using
      rankOneLaxAdjIterEval_smul D intOp f g n (0 : ℚ) (0 : A)
  | @insert x t hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, rankOneLaxAdjIterEval_add, ih]

/-- Unified correcting operator `Y_k` for rank-one constrained Lax operators. -/
@[expose] noncomputable def rankOneYOperator (D : Derivation ℚ A A)
    {ι : Type*} [Fintype ι] (fIter gAdjIter : ℕ → ι → A) (k : ℕ) : D.PseudoDiffOperator :=
  if k < 3 then 0
  else
    ∑ α : ι, ∑ j ∈ Finset.range (k - 1),
      (2 * (j : ℚ) - ((k - 2 : ℕ) : ℚ)) •
        rankOneOp D (fIter (k - 2 - j) α) (gAdjIter j α)

/-- Unfolding lemma for `rankOneYOperator`. -/
theorem rankOneYOperator_def (D : Derivation ℚ A A)
    {ι : Type*} [Fintype ι] (fIter gAdjIter : ℕ → ι → A) (k : ℕ) :
    rankOneYOperator D fIter gAdjIter k =
      if k < 3 then 0
      else
        ∑ α : ι, ∑ j ∈ Finset.range (k - 1),
          (2 * (j : ℚ) - ((k - 2 : ℕ) : ℚ)) •
            rankOneOp D (fIter (k - 2 - j) α) (gAdjIter j α) := rfl

/-- The positive part `(rankOneYOperator ...)_+` vanishes. -/
@[simp] theorem rankOneYOperator_posPart (D : Derivation ℚ A A)
    {ι : Type*} [Fintype ι] (fIter gAdjIter : ℕ → ι → A) (k : ℕ) :
    posPart (rankOneYOperator D fIter gAdjIter k) = 0 := by
  rw [rankOneYOperator_def]
  split_ifs
  · exact Derivation.PseudoDiffOperator.posPart_zero
  · rw [posPart_finset_sum D]
    refine Finset.sum_eq_zero fun α _ => ?_
    rw [posPart_finset_sum D]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [posPart_smul, rankOneOp_posPart, smul_zero]

/-- Action `Y_k(u)` on `u : A`. -/
@[expose] noncomputable def rankOneYEval (_ : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    {ι : Type*} [Fintype ι] (fIter gAdjIter : ℕ → ι → A) (k : ℕ) (u : A) : A :=
  if k < 3 then 0
  else
    ∑ α : ι, ∑ j ∈ Finset.range (k - 1),
      (2 * (j : ℚ) - ((k - 2 : ℕ) : ℚ)) •
        (fIter (k - 2 - j) α * intOp (gAdjIter j α * u))

/-- Unfolding lemma for `rankOneYEval`. -/
theorem rankOneYEval_def (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    {ι : Type*} [Fintype ι] (fIter gAdjIter : ℕ → ι → A) (k : ℕ) (u : A) :
    rankOneYEval D intOp fIter gAdjIter k u =
      if k < 3 then 0
      else
        ∑ α : ι, ∑ j ∈ Finset.range (k - 1),
          (2 * (j : ℚ) - ((k - 2 : ℕ) : ℚ)) •
            (fIter (k - 2 - j) α * intOp (gAdjIter j α * u)) := rfl

/-- `ℚ`-linearity of `rankOneYEval` in its input function. -/
theorem rankOneYEval_smul (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    {ι : Type*} [Fintype ι] (fIter gAdjIter : ℕ → ι → A) (k : ℕ) (c : ℚ) (u : A) :
    rankOneYEval D intOp fIter gAdjIter k (c • u) =
      c • rankOneYEval D intOp fIter gAdjIter k u := by
  rw [rankOneYEval_def, rankOneYEval_def]
  split_ifs
  · simp
  · simp only [Finset.smul_sum, mul_smul_comm, map_smul, smul_comm c]

/-- Additivity of `rankOneYEval` in its input function. -/
theorem rankOneYEval_add (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    {ι : Type*} [Fintype ι] (fIter gAdjIter : ℕ → ι → A) (k : ℕ) (u₁ u₂ : A) :
    rankOneYEval D intOp fIter gAdjIter k (u₁ + u₂) =
      rankOneYEval D intOp fIter gAdjIter k u₁ + rankOneYEval D intOp fIter gAdjIter k u₂ := by
  rw [rankOneYEval_def, rankOneYEval_def, rankOneYEval_def]
  split_ifs
  · simp
  · simp only [mul_add, map_add, smul_add, Finset.sum_add_distrib]

/-- Action `Y_k^*(v)` on `v : A`. -/
@[expose] noncomputable def rankOneYAdjEval (_ : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    {ι : Type*} [Fintype ι] (fIter gAdjIter : ℕ → ι → A) (k : ℕ) (v : A) : A :=
  if k < 3 then 0
  else
    -∑ α : ι, ∑ j ∈ Finset.range (k - 1),
      (2 * (j : ℚ) - ((k - 2 : ℕ) : ℚ)) •
        (gAdjIter j α * intOp (fIter (k - 2 - j) α * v))

/-- Unfolding lemma for `rankOneYAdjEval`. -/
theorem rankOneYAdjEval_def (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    {ι : Type*} [Fintype ι] (fIter gAdjIter : ℕ → ι → A) (k : ℕ) (v : A) :
    rankOneYAdjEval D intOp fIter gAdjIter k v =
      if k < 3 then 0
      else
        -∑ α : ι, ∑ j ∈ Finset.range (k - 1),
          (2 * (j : ℚ) - ((k - 2 : ℕ) : ℚ)) •
            (gAdjIter j α * intOp (fIter (k - 2 - j) α * v)) := rfl

/-- `ℚ`-linearity of `rankOneYAdjEval` in its input function. -/
theorem rankOneYAdjEval_smul (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    {ι : Type*} [Fintype ι] (fIter gAdjIter : ℕ → ι → A) (k : ℕ) (c : ℚ) (v : A) :
    rankOneYAdjEval D intOp fIter gAdjIter k (c • v) =
      c • rankOneYAdjEval D intOp fIter gAdjIter k v := by
  rw [rankOneYAdjEval_def, rankOneYAdjEval_def]
  split_ifs
  · simp
  · simp only [Finset.smul_sum, mul_smul_comm, map_smul, smul_neg, smul_comm c]

end RankOneEvaluators

section PosPartAndEvalDiff

variable {A : Type u} [CommRing A] [Algebra ℚ A]

/-- Positive part of `P_- * ∂` is multiplication by the residue `P_-.coeff (-1)`. -/
theorem posPart_negPart_mul_del {D : Derivation ℚ A A} (P : D.PseudoDiffOperator) :
    posPart (negPart P * del D) = ofCoeff D ((negPart P).coeff (-1)) := by
  have hneg_b : ∀ i : ℤ, (-1 : ℤ) < i → (negPart P).coeff i = 0 := fun i hi => by
    rw [coeff_negPart, ite_eq_right (by omega)]
  have hcoeff : (formalAdjoint (negPart P)).coeff (-1) = -(negPart P).coeff (-1) := by
    rw [coeff_formalAdjoint_eq hneg_b (-1)]
    have hr : ((-1 : ℤ) - (-1) + 1).toNat = 1 := by decide
    rw [hr, Finset.range_one, Finset.sum_singleton]
    simp only [Nat.cast_zero, add_zero, genBinom_zero, mul_one, iterDeriv_zero]
    rw [show (-1 : ℚ) ^ (-1 : ℤ) = -1 by norm_num, neg_smul, one_smul]
  have hadj : posPart (formalAdjoint (negPart P * del D)) =
      ofCoeff D ((negPart P).coeff (-1)) := by
    rw [formalAdjoint_mul, formalAdjoint_del, neg_mul,
      Derivation.PseudoDiffOperator.posPart_neg, formalAdjoint_negPart,
      posPart_del_mul_negPart, ← formalAdjoint_negPart, hcoeff, ofCoeff_neg, neg_neg]
  calc
    posPart (negPart P * del D)
      = formalAdjoint (formalAdjoint (posPart (negPart P * del D))) :=
        (formalAdjoint_formalAdjoint _).symm
    _ = formalAdjoint (posPart (formalAdjoint (negPart P * del D))) := by
        rw [formalAdjoint_posPart]
    _ = ofCoeff D ((negPart P).coeff (-1)) := by
        rw [hadj, formalAdjoint_ofCoeff]

/-- If `L_+ = ∂` and `P_+ = 0`, then `[P, L]_+ = 0`. -/
theorem posPart_comm_negPart_del_eq_zero {D : Derivation ℚ A A}
    {L P : D.PseudoDiffOperator} (hL : posPart L = del D) (hP : posPart P = 0) :
    posPart (P * L - L * P) = 0 := by
  have hL_eq : L = del D + negPart L := by
    have h := Derivation.PseudoDiffOperator.posPart_add_negPart L
    rw [hL] at h; exact h.symm
  have hP_eq : P = negPart P := by
    have h := Derivation.PseudoDiffOperator.posPart_add_negPart P
    rw [hP, zero_add] at h; exact h.symm
  have hmul : P * L - L * P =
      (negPart P * del D - del D * negPart P) +
        (negPart P * negPart L - negPart L * negPart P) := by
    conv_lhs => rw [hL_eq, hP_eq]
    noncomm_ring
  rw [hmul, posPart_add, posPart_sub, posPart_sub, posPart_negPart_mul_del,
    posPart_del_mul_negPart, sub_self, zero_add,
    posPart_mul_of_posPart_eq_zero (posPart_negPart _) (posPart_negPart _),
    posPart_mul_of_posPart_eq_zero (posPart_negPart _) (posPart_negPart _), sub_self]

/-- Any `D`-invariant ideal `J` is preserved by differential operators `evalDiff P`. -/
theorem evalDiff_mem_ideal (D : Derivation ℚ A A) (J : Ideal A)
    (hJ_deriv : ∀ x ∈ J, D x ∈ J) (P : D.PseudoDiffOperator) {x : A} (hx : x ∈ J) :
    evalDiff P x ∈ J := by
  have hiter : ∀ n : ℕ, iterDeriv D n x ∈ J := by
    intro n
    induction n with
    | zero => simpa using hx
    | succ n ih => rw [iterDeriv_succ]; exact hJ_deriv _ ih
  rw [evalDiff_eq_of_bound P.bddAbove.choose_spec x]
  exact J.sum_mem fun n _ => J.mul_mem_left _ (hiter n)

private lemma coeff_mul_del_of_coeff_zero {D : Derivation ℚ A A}
    (R : D.PseudoDiffOperator) (k : ℤ) :
    (R * del D).coeff k = R.coeff (k - 1) := by
  have hdel : del D = single D 1 1 := by ext i; simp [coeff_del, coeff_single]
  obtain ⟨NR, hNR⟩ := R.bddAbove
  have hNR' : ∀ i : ℤ, max NR (k - 1) < i → R.coeff i = 0 :=
    fun i hi => hNR i (lt_of_le_of_lt (le_max_left _ _) hi)
  rw [hdel, coeff_mul_eq (N₁ := max NR (k - 1)) (N₂ := 1) hNR'
    (fun l hl => by simp [ne_of_gt hl])]
  rw [Finset.sum_eq_single 0]
  · rw [Finset.sum_eq_single (k - 1)]
    · simp
    · intro i _ hne; rw [coeff_single]; split_ifs with h <;> [omega; simp]
    · intro hnot; exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, le_max_right _ _⟩) hnot
  · intro j _ hj0
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases h1 : k + (j : ℤ) - i = 1
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hj0
      have hiter : iterDeriv D j (1 : A) = 0 := by
        rw [hm, iterDeriv_succ]; clear hm hj0
        induction m with
        | zero => simp
        | succ m ihm => rw [iterDeriv_succ, ihm, map_zero]
      simp [h1, hiter]
    · simp [h1]
  · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot

private lemma diff_decomp_del_of_bound {D : Derivation ℚ A A} {K : D.PseudoDiffOperator}
    (hK : negPart K = 0) {d : ℕ} (hd : ∀ i : ℤ, ((d + 1 : ℕ) : ℤ) < i → K.coeff i = 0) :
    ∃ R : D.PseudoDiffOperator, negPart R = 0 ∧ (∀ i : ℤ, (d : ℤ) < i → R.coeff i = 0) ∧
      K = ofCoeff D (K.coeff 0) + R * del D := by
  let R : D.PseudoDiffOperator := {
    coeff := fun i => if 0 ≤ i then K.coeff (i + 1) else 0
    bddAbove := ⟨d, fun i hi => by
      split_ifs with h0
      · exact hd (i + 1) (by push_cast; omega)
      · rfl⟩
  }
  refine ⟨R, (negPart_eq_zero_iff R).mpr fun i hi => by simp [R, show ¬0 ≤ i by omega], ?_, ?_⟩
  · intro i hi; simp [R, show 0 ≤ i by omega, hd (i + 1) (by push_cast; omega)]
  · ext (k : ℤ)
    rw [coeff_add, coeff_ofCoeff, coeff_mul_del_of_coeff_zero]
    by_cases hk0 : k = 0
    · subst hk0; simp only [↓reduceIte, zero_sub, R]; rw [ite_eq_right (by omega), add_zero]
    · by_cases hk_pos : 0 < k
      · simp only [hk0, ↓reduceIte, zero_add, R]; rw [ite_eq_left (by omega), sub_add_cancel]
      · have hK0 : K.coeff k = 0 := (negPart_eq_zero_iff K).mp hK k (by omega)
        simp only [hk0, ↓reduceIte, zero_add, R]; rw [ite_eq_right (by omega), hK0]

private lemma evalDiff_posPart_rankOneOp_mul_aux (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    (J : Ideal A) (hJ_deriv : ∀ x ∈ J, D x ∈ J) (hJ_int : ∀ x ∈ J, intOp (D x) = x) :
    ∀ (d : ℕ) (B : D.PseudoDiffOperator), negPart B = 0 →
      (∀ i : ℤ, (d : ℤ) < i → B.coeff i = 0) → ∀ (a b u : A), b ∈ J →
        evalDiff (posPart (rankOneOp D a b * B)) u =
          a * (intOp (b * evalDiff B u) - intOp (evalDiff (formalAdjoint B) b * u)) := by
  have hof_pos : ∀ c u v : A, posPart (rankOneOp D u v * ofCoeff D c) = 0 := fun c u v => by
    have heq : rankOneOp D u v * ofCoeff D c = rankOneOp D u (v * c) := by
      simp only [rankOneOp_def, mul_assoc, ← ofCoeff_mul]
    rw [heq, rankOneOp_posPart]
  intro d
  induction d with
  | zero =>
    intro B hB hd a b u _
    have hB0 : B = ofCoeff D (B.coeff 0) := by
      ext (k : ℤ); rw [coeff_ofCoeff]
      by_cases hk0 : k = 0
      · subst hk0; simp
      · by_cases hk_pos : 0 < k
        · simp [hk0, hd k (by push_cast; omega)]
        · simp [hk0, (negPart_eq_zero_iff B).mp hB k (by omega)]
    rw [hB0, hof_pos, evalDiff_zero, formalAdjoint_ofCoeff, evalDiff_ofCoeff, evalDiff_ofCoeff]
    rw [show b * (B.coeff 0 * u) = (B.coeff 0 * b) * u by ring, sub_self, mul_zero]
  | succ d ih =>
    intro B hB hd a b u hbJ
    obtain ⟨R, hR, hdR, hdecomp⟩ := diff_decomp_del_of_bound (D := D) hB hd
    have hsplit : posPart (rankOneOp D a b * B) =
        posPart (rankOneOp D a b * R) * del D + ofCoeff D (a * evalDiff (formalAdjoint R) b) := by
      have h1 : rankOneOp D a b * R =
          posPart (rankOneOp D a b * R) + rankOneOp D a (evalDiff (formalAdjoint R) b) := by
        have h := (Derivation.PseudoDiffOperator.posPart_add_negPart (rankOneOp D a b * R)).symm
        rwa [negPart_rankOneOp_mul_diff D hR a b] at h
      have hpos_del : posPart (posPart (rankOneOp D a b * R) * del D) =
          posPart (rankOneOp D a b * R) * del D := by
        have h := Derivation.PseudoDiffOperator.posPart_add_negPart
          (posPart (rankOneOp D a b * R) * del D)
        rwa [negPart_mul_of_negPart_eq_zero (negPart_posPart _) negPart_del, add_zero] at h
      have hof_pos2 : posPart (ofCoeff D (a * evalDiff (formalAdjoint R) b)) =
          ofCoeff D (a * evalDiff (formalAdjoint R) b) := by
        have h := Derivation.PseudoDiffOperator.posPart_add_negPart
          (ofCoeff D (a * evalDiff (formalAdjoint R) b))
        rwa [negPart_ofCoeff_eq_zero, add_zero] at h
      conv_lhs => rw [hdecomp, mul_add, ← mul_assoc, h1, add_mul, rankOneOp_mul_del D]
      rw [posPart_add, posPart_add, posPart_sub, hof_pos, zero_add, hpos_del, hof_pos2,
        rankOneOp_posPart, sub_zero]
    have hAdjR_bJ : evalDiff (formalAdjoint R) b ∈ J :=
      evalDiff_mem_ideal D J hJ_deriv (formalAdjoint R) hbJ
    have hibp : evalDiff (formalAdjoint R) b * u =
        intOp (D (evalDiff (formalAdjoint R) b) * u) +
          intOp (evalDiff (formalAdjoint R) b * D u) := by
      have hleib : D (evalDiff (formalAdjoint R) b * u) =
          D (evalDiff (formalAdjoint R) b) * u + evalDiff (formalAdjoint R) b * D u := by
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm u, add_comm]
      rw [← map_add, ← hleib, hJ_int _ (J.mul_mem_right u hAdjR_bJ)]
    have hevB : evalDiff B u = B.coeff 0 * u + evalDiff R (D u) := by
      conv_lhs => rw [hdecomp]
      rw [evalDiff_add, evalDiff_ofCoeff, evalDiff_mul hR negPart_del, evalDiff_del]
    have hevAdjB : evalDiff (formalAdjoint B) b =
        B.coeff 0 * b - D (evalDiff (formalAdjoint R) b) := by
      have hR_adj : negPart (formalAdjoint R) = 0 := by
        rw [← formalAdjoint_negPart, hR, formalAdjoint_zero]
      have hnd : negPart (-del D) = 0 := by
        rw [Derivation.PseudoDiffOperator.negPart_neg, negPart_del, neg_zero]
      conv_lhs => rw [hdecomp]
      rw [formalAdjoint_add, formalAdjoint_ofCoeff, formalAdjoint_mul, formalAdjoint_del,
        evalDiff_add, evalDiff_ofCoeff, evalDiff_mul hnd hR_adj, evalDiff_neg, evalDiff_del]
      ring
    rw [hsplit, evalDiff_add, evalDiff_mul (negPart_posPart _) negPart_del, evalDiff_del,
      evalDiff_ofCoeff, ih R hR hdR a b (D u) hbJ, mul_assoc a (evalDiff (formalAdjoint R) b) u,
      hibp, hevB, hevAdjB]
    have hdiff : b * (B.coeff 0 * u + evalDiff R (D u)) =
        (B.coeff 0 * b - D (evalDiff (formalAdjoint R) b)) * u +
          (b * evalDiff R (D u) + D (evalDiff (formalAdjoint R) b) * u) := by ring
    rw [hdiff, map_add, map_add]
    ring

/-- Differential evaluation of `((a ∂⁻¹ b) * B)_+` on `u` when `negPart B = 0` and `b ∈ J`. -/
theorem evalDiff_posPart_rankOneOp_mul (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    (J : Ideal A) (hJ_deriv : ∀ x ∈ J, D x ∈ J) (hJ_int : ∀ x ∈ J, intOp (D x) = x)
    {B : D.PseudoDiffOperator} (hB : negPart B = 0) (a b u : A) (hbJ : b ∈ J) :
    evalDiff (posPart (rankOneOp D a b * B)) u =
      a * (intOp (b * evalDiff B u) - intOp (evalDiff (formalAdjoint B) b * u)) := by
  obtain ⟨N, hN⟩ := B.bddAbove
  refine evalDiff_posPart_rankOneOp_mul_aux D intOp J hJ_deriv hJ_int (max N 0).toNat B hB
    (fun i hi => hN i ?_) a b u hbJ
  have hmax : ((max N 0).toNat : ℤ) = max N 0 := Int.toNat_of_nonneg (le_max_right _ _)
  have hNle : N ≤ max N 0 := le_max_left _ _
  omega

/-- Any `D`-commuting derivation `δ` preserving `J` commutes with `intOp` on `J`. -/
theorem deriv_comm_intOp_of_ideal (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    (hintR : ∀ a : A, D (intOp a) = a)
    (J : Ideal A) (hJ_int : ∀ x ∈ J, intOp (D x) = x) (hJ_intOp : ∀ x ∈ J, intOp x ∈ J)
    {δ : Derivation ℚ A A} (hcomm : ∀ a : A, δ (D a) = D (δ a))
    (hJ_δ : ∀ x ∈ J, δ x ∈ J) {x : A} (hx : x ∈ J) :
    δ (intOp x) = intOp (δ x) := by
  calc
    δ (intOp x) = intOp (D (δ (intOp x))) := (hJ_int _ (hJ_δ _ (hJ_intOp x hx))).symm
    _ = intOp (δ (D (intOp x))) := by rw [hcomm]
    _ = intOp (δ x) := by rw [hintR]

end PosPartAndEvalDiff

section RankOnePowerDecomp

variable {A : Type u} [CommRing A] [Algebra ℚ A]

private lemma sum_rankOneOp_sum_right {D : Derivation ℚ A A} {γ κ : Type*}
    (s : Finset γ) (t : Finset κ) (f : γ → A) (g : γ → κ → A) :
    (∑ x ∈ t, ∑ i ∈ s, rankOneOp D (f i) (g i x)) =
      ∑ i ∈ s, rankOneOp D (f i) (∑ x ∈ t, g i x) := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => rankOneOp_finset_sum_right D t (f i) (g i)

private lemma rankOneLax_mul_rankOneOp_negPart (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    (hintR : ∀ a : A, D (intOp a) = a) {ι : Type*} [Fintype ι] (f g : ι → A) (a b : A) :
    negPart (rankOneLax D f g * rankOneOp D a b) =
      rankOneOp D (rankOneLaxEval D intOp f g a) b -
        ∑ α : ι, rankOneOp D (f α) (intOp (g α * a) * b) := by
  have hmain := negPart_rankOneLax_mul_rankOneOp D f g a b (fun α => intOp (g α * a))
    (fun α => hintR (g α * a))
  simpa only [rankOneLaxEval_def] using hmain

private lemma rankOneLaxIterEval_mem_ideal (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    (J : Ideal A) (hJ_deriv : ∀ x ∈ J, D x ∈ J) {ι : Type*} [Fintype ι] (f g : ι → A)
    (hfJ : ∀ α : ι, f α ∈ J) :
    ∀ (s : ℕ) (x : A), x ∈ J → rankOneLaxIterEval D intOp f g s x ∈ J := by
  intro s x hx
  induction s with
  | zero => exact hx
  | succ s ih =>
    rw [rankOneLaxIterEval_succ, rankOneLaxEval_def]
    exact J.add_mem (hJ_deriv _ ih) (J.sum_mem fun α _ => J.mul_mem_right _ (hfJ α))

private lemma rankOneLaxAdjIterEval_mem_ideal (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    (J : Ideal A) (hJ_deriv : ∀ x ∈ J, D x ∈ J) {ι : Type*} [Fintype ι] (f g : ι → A)
    (hgJ : ∀ α : ι, g α ∈ J) :
    ∀ (s : ℕ) (v : A), v ∈ J → rankOneLaxAdjIterEval D intOp f g s v ∈ J := by
  intro s v hv
  induction s with
  | zero => exact hv
  | succ s ih =>
    rw [rankOneLaxAdjIterEval_succ, rankOneLaxAdjEval_def]
    exact J.sub_mem (J.neg_mem (hJ_deriv _ ih))
      (J.sum_mem fun α _ => J.mul_mem_right _ (hgJ α))

private lemma rankOne_nested_intOp (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    (hintR : ∀ a : A, D (intOp a) = a)
    (J : Ideal A) (hJ_int : ∀ x ∈ J, intOp (D x) = x) (hJ_intOp : ∀ x ∈ J, intOp x ∈ J)
    {u v : A} (hu : u ∈ J) :
    intOp (u * intOp v) = intOp u * intOp v - intOp (intOp u * v) := by
  have hleib : D (intOp u * intOp v) = u * intOp v + intOp u * v := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hintR, hintR, mul_comm (intOp v), add_comm]
  exact eq_sub_of_add_eq
    (by rw [← map_add, ← hleib, hJ_int _ (J.mul_mem_right _ (hJ_intOp u hu))])

/-- Simultaneous unified power characterization for `L = rankOneLax D f g` (`k ≥ 1`):
1. `(L^k)_- = ∑ α, ∑ j < k, L^{k-1-j}(f α) ∂⁻¹ (L^*)^j(g α)`.
2. `L^k(h) = (L^k)_+(h) + ∑ α, ∑ j < k, L^{k-1-j}(f α) * intOp ((L^*)^j(g α) * h)`.
3. `(L^*)^k(v) = (L^k)_+^*(v) - ∑ α, ∑ j < k, intOp (v * L^{k-1-j}(f α)) * (L^*)^j(g α)`. -/
theorem rankOneLax_pow_eval_and_negPart (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    (hintR : ∀ a : A, D (intOp a) = a)
    (J : Ideal A) (hJ_deriv : ∀ x ∈ J, D x ∈ J) (hJ_int : ∀ x ∈ J, intOp (D x) = x)
    (hJ_intOp : ∀ x ∈ J, intOp x ∈ J)
    {ι : Type*} [Fintype ι] (f g : ι → A)
    (hfJ : ∀ α : ι, f α ∈ J) (hgJ : ∀ α : ι, g α ∈ J)
    {k : ℕ} (hk : 1 ≤ k) :
    let L := rankOneLax D f g
    let a : ℕ → ι → ℕ → A := fun n α j => rankOneLaxIterEval D intOp f g (n - 1 - j) (f α)
    let b : ι → ℕ → A := fun α j => rankOneLaxAdjIterEval D intOp f g j (g α)
    (negPart (L ^ k) = ∑ α : ι, ∑ j ∈ Finset.range k, rankOneOp D (a k α j) (b α j)) ∧
    (∀ h : A,
      evalDiff (posPart (L ^ k)) h + ∑ α : ι, ∑ j ∈ Finset.range k, a k α j * intOp (b α j * h) =
        rankOneLaxIterEval D intOp f g k h) ∧
    (∀ v : A,
      evalDiff (formalAdjoint (posPart (L ^ k))) v -
          ∑ α : ι, ∑ j ∈ Finset.range k, intOp (v * a k α j) * b α j =
        rankOneLaxAdjIterEval D intOp f g k v) := by
  intro L a b
  induction k, hk using Nat.le_induction with
  | base =>
    refine ⟨?_, ?_, ?_⟩
    · simp only [L, a, b, pow_one, rankOneLax_negPart, Finset.range_one, Finset.sum_singleton,
        Nat.sub_self, rankOneLaxIterEval_zero, rankOneLaxAdjIterEval_zero]
    · intro h
      have hp1 : posPart (L ^ 1) = del D := by simp [L, rankOneLax_posPart]
      rw [hp1, evalDiff_del]
      simp only [Finset.range_one, Finset.sum_singleton, Nat.sub_self, rankOneLaxIterEval_zero,
        rankOneLaxAdjIterEval_zero, rankOneLaxIterEval_succ, rankOneLaxEval_def, a, b]
    · intro v
      have hp1 : posPart (L ^ 1) = del D := by simp [L, rankOneLax_posPart]
      rw [hp1, formalAdjoint_del, evalDiff_neg, evalDiff_del]
      simp only [Finset.range_one, Finset.sum_singleton, Nat.sub_self, rankOneLaxIterEval_zero,
        rankOneLaxAdjIterEval_zero, rankOneLaxAdjIterEval_succ, rankOneLaxAdjEval_def, a, b]
      congr 1; exact Finset.sum_congr rfl fun α _ => by rw [mul_comm (g α), mul_comm v]
  | succ k _ ih =>
    obtain ⟨ih1, ih2, ih3⟩ := ih
    have hsplitL : L ^ (k + 1) = L * posPart (L ^ k) + L * negPart (L ^ k) := by
      rw [pow_succ', ← mul_add, Derivation.PseudoDiffOperator.posPart_add_negPart]
    have hsplitR : L ^ (k + 1) = posPart (L ^ k) * L + negPart (L ^ k) * L := by
      rw [pow_succ, ← add_mul, Derivation.PseudoDiffOperator.posPart_add_negPart]
    have hL_decomp : L = del D + negPart L := by
      have h := Derivation.PseudoDiffOperator.posPart_add_negPart L
      rw [rankOneLax_posPart] at h; exact h.symm
    have hneg_succ : negPart (L ^ (k + 1)) =
        ∑ α : ι, ∑ j ∈ Finset.range (k + 1), rankOneOp D (a (k + 1) α j) (b α j) := by
      let K := formalAdjoint (posPart (L ^ k))
      let tail : A → A := fun w => ∑ β : ι, ∑ j ∈ Finset.range k, intOp (w * a k β j) * b β j
      have hp1 : negPart (L * posPart (L ^ k)) =
          ∑ α : ι, rankOneOp D (f α) (evalDiff K (g α)) := by
        have hLm : L * posPart (L ^ k) = del D * posPart (L ^ k) + negPart L * posPart (L ^ k) := by
          conv_lhs => arg 1; rw [hL_decomp]
          rw [add_mul]
        rw [hLm, negPart_add,
          negPart_mul_of_negPart_eq_zero negPart_del (negPart_posPart _), zero_add,
          rankOneLax_negPart, Finset.sum_mul, negPart_finset_sum]
        exact Finset.sum_congr rfl fun α _ =>
          negPart_rankOneOp_mul_diff D (negPart_posPart (L ^ k)) (f α) (g α)
      have hp2 : negPart (L * negPart (L ^ k)) =
          (∑ α : ι, ∑ j ∈ Finset.range k, rankOneOp D (a (k + 1) α j) (b α j)) -
            ∑ α : ι, rankOneOp D (f α) (tail (g α)) := by
        rw [ih1, Finset.mul_sum, negPart_finset_sum]
        dsimp only [L]
        simp_rw [Finset.mul_sum, negPart_finset_sum,
          rankOneLax_mul_rankOneOp_negPart D intOp hintR f g, Finset.sum_sub_distrib]
        have hmain : (∑ β : ι, ∑ j ∈ Finset.range k,
              rankOneOp D (rankOneLaxEval D intOp f g (a k β j)) (b β j)) =
            ∑ β : ι, ∑ j ∈ Finset.range k, rankOneOp D (a (k + 1) β j) (b β j) :=
          Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun j hj => by
            have hj_lt : j < k := Finset.mem_range.mp hj
            rw [show a (k + 1) β j = rankOneLaxEval D intOp f g (a k β j) by
              simp only [a, show k + 1 - 1 - j = (k - 1 - j) + 1 by omega, rankOneLaxIterEval_succ]]
        have hswap : (∑ β : ι, ∑ j ∈ Finset.range k, ∑ α : ι,
              rankOneOp D (f α) (intOp (g α * a k β j) * b β j)) =
            ∑ α : ι, rankOneOp D (f α) (tail (g α)) := by
          have h1 : (∑ β : ι, ∑ j ∈ Finset.range k, ∑ α : ι,
                rankOneOp D (f α) (intOp (g α * a k β j) * b β j)) =
              ∑ β : ι, ∑ α : ι, ∑ j ∈ Finset.range k,
                rankOneOp D (f α) (intOp (g α * a k β j) * b β j) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          rw [h1, Finset.sum_comm]
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [← rankOneOp_finset_sum_right D Finset.univ]
          refine Finset.sum_congr rfl fun β _ => ?_
          rw [← rankOneOp_finset_sum_right D (Finset.range k)]
        rw [hmain, hswap]
      rw [hsplitL, negPart_add, hp1, hp2]
      have hlast : (∑ α : ι, rankOneOp D (f α) (evalDiff K (g α))) -
            ∑ α : ι, rankOneOp D (f α) (tail (g α)) =
          ∑ α : ι, rankOneOp D (a (k + 1) α k) (b α k) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [← rankOneOp_sub_right D, ih3 (g α)]
        simp [a, b]
      simp_rw [Finset.sum_range_succ]
      calc
        (∑ α : ι, rankOneOp D (f α) (evalDiff K (g α))) +
            ((∑ α : ι, ∑ j ∈ Finset.range k, rankOneOp D (a (k + 1) α j) (b α j)) -
              ∑ α : ι, rankOneOp D (f α) (tail (g α)))
          = (∑ α : ι, ∑ j ∈ Finset.range k, rankOneOp D (a (k + 1) α j) (b α j)) +
              ((∑ α : ι, rankOneOp D (f α) (evalDiff K (g α))) -
                ∑ α : ι, rankOneOp D (f α) (tail (g α))) := by abel
        _ = (∑ α : ι, ∑ j ∈ Finset.range k, rankOneOp D (a (k + 1) α j) (b α j)) +
              ∑ α : ι, rankOneOp D (a (k + 1) α k) (b α k) := by rw [hlast]
        _ = _ := by rw [← Finset.sum_add_distrib]
    refine ⟨hneg_succ, ?_, ?_⟩
    · intro h
      have hposR : posPart (L ^ (k + 1)) =
          posPart (L ^ k) * del D + ∑ α : ι, posPart (posPart (L ^ k) * rankOneOp D (f α) (g α)) +
            ofCoeff D ((negPart (L ^ k)).coeff (-1)) := by
        have hLm : posPart (L ^ k) * L + negPart (L ^ k) * L =
            posPart (L ^ k) * del D + posPart (L ^ k) * negPart L +
              (negPart (L ^ k) * del D + negPart (L ^ k) * negPart L) := by
          conv_lhs => arg 1; arg 2; rw [hL_decomp]
          conv_lhs => arg 2; arg 2; rw [hL_decomp]
          rw [mul_add, mul_add]
        have hpd : posPart (posPart (L ^ k) * del D) = posPart (L ^ k) * del D := by
          have h1 := Derivation.PseudoDiffOperator.posPart_add_negPart (posPart (L ^ k) * del D)
          rwa [negPart_mul_of_negPart_eq_zero (negPart_posPart _) negPart_del, add_zero] at h1
        have hnn : posPart (negPart (L ^ k) * negPart L) = 0 :=
          posPart_mul_of_posPart_eq_zero (posPart_negPart _) (posPart_negPart _)
        rw [hsplitR, hLm, posPart_add, posPart_add, posPart_add, hpd, posPart_negPart_mul_del, hnn,
          add_zero, rankOneLax_negPart, Finset.mul_sum, posPart_finset_sum D, add_assoc]
      have h1 : evalDiff (posPart (L ^ k) * del D) h =
          rankOneLaxIterEval D intOp f g k (D h) -
            ∑ β : ι, ∑ j ∈ Finset.range k, a k β j * intOp (b β j * D h) := by
        rw [evalDiff_mul (negPart_posPart _) negPart_del, evalDiff_del]
        exact eq_sub_of_add_eq (ih2 (D h))
      have h2 : ∑ α : ι, evalDiff (posPart (posPart (L ^ k) * rankOneOp D (f α) (g α))) h =
          ∑ α : ι, rankOneLaxIterEval D intOp f g k (f α * intOp (g α * h)) -
            ∑ α : ι, a (k + 1) α 0 * intOp (b α 0 * h) +
            ∑ β : ι, ∑ j ∈ Finset.range k,
              a k β j * intOp ((∑ α : ι, g α * intOp (f α * b β j)) * h) := by
        have hstep2 : ∀ α : ι,
            evalDiff (posPart (posPart (L ^ k) * rankOneOp D (f α) (g α))) h =
              rankOneLaxIterEval D intOp f g k (f α * intOp (g α * h)) -
                a (k + 1) α 0 * intOp (b α 0 * h) -
                ∑ β : ι, ∑ j ∈ Finset.range k,
                  a k β j * (intOp (b β j * (f α * intOp (g α * h))) -
                    intOp (b β j * f α) * intOp (g α * h)) := fun α => by
          have he := evalDiff_posPart_mul_rankOneOp D intOp hintR
            (negPart_posPart (L ^ k)) (f α) (g α) h
          have he1 := eq_sub_of_add_eq (ih2 (f α * intOp (g α * h)))
          have he2 := eq_sub_of_add_eq (ih2 (f α))
          have hsub : evalDiff (posPart (L ^ k)) (f α * intOp (g α * h)) -
              evalDiff (posPart (L ^ k)) (f α) * intOp (g α * h) =
              rankOneLaxIterEval D intOp f g k (f α * intOp (g α * h)) -
                rankOneLaxIterEval D intOp f g k (f α) * intOp (g α * h) -
                ∑ β : ι, ∑ j ∈ Finset.range k,
                  a k β j * (intOp (b β j * (f α * intOp (g α * h))) -
                    intOp (b β j * f α) * intOp (g α * h)) := by
            rw [he1, he2, sub_mul]
            simp only [Finset.sum_mul, mul_assoc]
            have hsum_eq :
                (∑ β : ι, ∑ j ∈ Finset.range k,
                  a k β j * intOp (b β j * (f α * intOp (g α * h)))) -
                (∑ β : ι, ∑ j ∈ Finset.range k,
                  a k β j * (intOp (b β j * f α) * intOp (g α * h))) =
                ∑ β : ι, ∑ j ∈ Finset.range k,
                  a k β j * (intOp (b β j * (f α * intOp (g α * h))) -
                    intOp (b β j * f α) * intOp (g α * h)) := by
              simp_rw [← Finset.sum_sub_distrib, mul_sub]
            rw [← hsum_eq]
            abel
          rw [eq_sub_of_add_eq he, hsub]
          simp [a, b]
        have hnest : ∀ α : ι, ∀ β : ι, ∀ j : ℕ,
            a k β j * (intOp (b β j * (f α * intOp (g α * h))) -
              intOp (b β j * f α) * intOp (g α * h)) =
            -(a k β j * intOp (g α * intOp (f α * b β j) * h)) := fun α β j => by
          have hbJ := rankOneLaxAdjIterEval_mem_ideal D intOp J hJ_deriv f g hgJ j (g β) (hgJ β)
          have hn := rankOne_nested_intOp D intOp hintR J hJ_int hJ_intOp (v := g α * h)
            (J.mul_mem_right (f α) hbJ)
          rw [← mul_assoc (b β j) (f α), hn, mul_comm (b β j) (f α),
            mul_left_comm (intOp (f α * b β j)) (g α) h, ← mul_assoc (g α)]
          ring
        simp only [hstep2, hnest, Finset.sum_neg_distrib, sub_neg_eq_add, Finset.sum_sub_distrib,
          Finset.sum_add_distrib]
        have hswap_nest :
            (∑ α : ι, ∑ β : ι, ∑ j ∈ Finset.range k,
              a k β j * intOp (g α * intOp (f α * b β j) * h)) =
            ∑ β : ι, ∑ j ∈ Finset.range k,
              a k β j * intOp ((∑ α : ι, g α * intOp (f α * b β j)) * h) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun β _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul, map_sum, Finset.mul_sum]
        rw [hswap_nest]
      have h3 : evalDiff (ofCoeff D ((negPart (L ^ k)).coeff (-1))) h =
          ∑ β : ι, ∑ j ∈ Finset.range k, a k β j * (b β j * h) := by
        rw [evalDiff_ofCoeff, ih1, coeff_finset_sum]
        simp_rw [coeff_finset_sum, coeff_rankOneOp_neg_one, Finset.sum_mul]
        exact Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun j _ => by ring
      have hibp : ∀ (β : ι) (j : ℕ),
          a k β j * (b β j * h) - a k β j * intOp (b β j * D h) +
            a k β j * intOp ((∑ α : ι, g α * intOp (f α * b β j)) * h) =
          -(a (k + 1) β (j + 1) * intOp (b β (j + 1) * h)) := fun β j => by
        have hbJ := rankOneLaxAdjIterEval_mem_ideal D intOp J hJ_deriv f g hgJ j (g β) (hgJ β)
        have hibp1 : b β j * h - intOp (b β j * D h) = intOp (D (b β j) * h) := by
          have hleib : D (b β j * h) = b β j * D h + D (b β j) * h := by
            rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm h]
          exact (eq_sub_of_add_eq'
            (by rw [← intOp.map_add, ← hleib, hJ_int _ (J.mul_mem_right h hbJ)])).symm
        have ha_shift : a (k + 1) β (j + 1) = a k β j := by
          exact congrArg (fun n => rankOneLaxIterEval D intOp f g n (f β)) (by omega)
        have hb_shift : b β (j + 1) = -D (b β j) - ∑ α : ι, g α * intOp (f α * b β j) := by
          simp only [b, rankOneLaxAdjIterEval_succ, rankOneLaxAdjEval_def]
        rw [ha_shift, hb_shift, ← mul_sub, hibp1, sub_eq_add_neg, add_mul, neg_mul, neg_mul,
          map_add, map_neg, map_neg]
        ring
      have hL_eval : rankOneLaxIterEval D intOp f g k (D h) +
            ∑ α : ι, rankOneLaxIterEval D intOp f g k (f α * intOp (g α * h)) =
          rankOneLaxIterEval D intOp f g (k + 1) h := by
        rw [← rankOneLaxIterEval_sum Finset.univ, ← rankOneLaxIterEval_add,
          ← rankOneLaxEval_def, ← rankOneLaxIterEval_succ_right]
      have hsucc_sum : ∀ β : ι,
          a (k + 1) β 0 * intOp (b β 0 * h) +
            ∑ j ∈ Finset.range k, a (k + 1) β (j + 1) * intOp (b β (j + 1) * h) =
          ∑ j ∈ Finset.range (k + 1), a (k + 1) β j * intOp (b β j * h) := fun β => by
        rw [Finset.sum_range_succ', add_comm]
      rw [hposR, evalDiff_add, evalDiff_add, evalDiff_finset_sum D, h1, h2, h3]
      have hcomb :
          (rankOneLaxIterEval D intOp f g k (D h) -
              ∑ β : ι, ∑ j ∈ Finset.range k, a k β j * intOp (b β j * D h)) +
            (∑ α : ι, rankOneLaxIterEval D intOp f g k (f α * intOp (g α * h)) -
              ∑ α : ι, a (k + 1) α 0 * intOp (b α 0 * h) +
              ∑ β : ι, ∑ j ∈ Finset.range k,
                a k β j * intOp ((∑ α : ι, g α * intOp (f α * b β j)) * h)) +
            ∑ β : ι, ∑ j ∈ Finset.range k, a k β j * (b β j * h) =
          (rankOneLaxIterEval D intOp f g k (D h) +
              ∑ α : ι, rankOneLaxIterEval D intOp f g k (f α * intOp (g α * h))) -
            (∑ β : ι, a (k + 1) β 0 * intOp (b β 0 * h) +
              ∑ β : ι, ∑ j ∈ Finset.range k, a (k + 1) β (j + 1) * intOp (b β (j + 1) * h)) := by
        have hibp_sum :
            (∑ β : ι, ∑ j ∈ Finset.range k, a k β j * (b β j * h)) -
              (∑ β : ι, ∑ j ∈ Finset.range k, a k β j * intOp (b β j * D h)) +
              (∑ β : ι, ∑ j ∈ Finset.range k,
                a k β j * intOp ((∑ α : ι, g α * intOp (f α * b β j)) * h)) =
            -∑ β : ι, ∑ j ∈ Finset.range k, a (k + 1) β (j + 1) * intOp (b β (j + 1) * h) := by
          simp_rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun β _ =>
            Finset.sum_congr rfl fun j _ => hibp β j
        linear_combination hibp_sum
      rw [hcomb, hL_eval, ← Finset.sum_add_distrib]
      simp_rw [hsucc_sum]
      abel
    · intro v
      let K := formalAdjoint (posPart (L ^ k))
      have hK_neg : negPart K = 0 := by
        rw [← formalAdjoint_negPart, negPart_posPart, formalAdjoint_zero]
      have hpos_split : posPart (L ^ (k + 1)) =
          del D * posPart (L ^ k) + posPart (negPart L * posPart (L ^ k)) +
            ofCoeff D ((negPart (L ^ k)).coeff (-1)) := by
        have hLm : L * posPart (L ^ k) + L * negPart (L ^ k) =
            del D * posPart (L ^ k) + negPart L * posPart (L ^ k) +
              (del D * negPart (L ^ k) + negPart L * negPart (L ^ k)) := by
          conv_lhs => arg 1; arg 1; rw [hL_decomp]
          conv_lhs => arg 2; arg 1; rw [hL_decomp]
          rw [add_mul, add_mul]
        have hdp : posPart (del D * posPart (L ^ k)) = del D * posPart (L ^ k) := by
          have h := Derivation.PseudoDiffOperator.posPart_add_negPart (del D * posPart (L ^ k))
          rwa [negPart_mul_of_negPart_eq_zero negPart_del (negPart_posPart _), add_zero] at h
        rw [hsplitL, hLm, posPart_add, posPart_add, posPart_add, hdp, posPart_del_mul_negPart D,
          posPart_mul_of_posPart_eq_zero (posPart_negPart _) (posPart_negPart _), add_zero]
      have hadj_pos : formalAdjoint (posPart (L ^ (k + 1))) =
          K * (-del D) + formalAdjoint (posPart (negPart L * posPart (L ^ k))) +
            ofCoeff D ((negPart (L ^ k)).coeff (-1)) := by
        rw [hpos_split, formalAdjoint_add, formalAdjoint_add, formalAdjoint_mul,
          formalAdjoint_del, formalAdjoint_ofCoeff]
      have hmid_adj : formalAdjoint (posPart (negPart L * posPart (L ^ k))) =
          ∑ α : ι, posPart (K * rankOneOp D (-g α) (f α)) := by
        rw [formalAdjoint_posPart, formalAdjoint_mul, rankOneLax_negPart,
          formalAdjoint_finset_sum D, Finset.mul_sum, posPart_finset_sum D]
        exact Finset.sum_congr rfl fun α _ => by
          rw [rankOneOp_formalAdjoint, rankOneOp_neg_left D]
      have hneg_ndel : negPart (-del D) = 0 := by
        rw [Derivation.PseudoDiffOperator.negPart_neg, negPart_del, neg_zero]
      rw [hadj_pos, hmid_adj, evalDiff_add, evalDiff_add, evalDiff_mul hK_neg hneg_ndel,
        evalDiff_neg, evalDiff_del, evalDiff_ofCoeff, evalDiff_finset_sum D]
      have hmid_eval : ∀ α : ι,
          evalDiff (posPart (K * rankOneOp D (-g α) (f α))) v =
            -evalDiff K (g α * intOp (f α * v)) + evalDiff K (g α) * intOp (f α * v) := by
        intro α
        have h := evalDiff_posPart_mul_rankOneOp D intOp hintR hK_neg (-g α) (f α) v
        rw [neg_mul, evalDiff_map_neg D, evalDiff_map_neg D] at h
        linear_combination h
      simp_rw [hmid_eval]
      have hcoeff_neg1 : (negPart (L ^ k)).coeff (-1) =
          ∑ β : ι, ∑ j ∈ Finset.range k, a k β j * b β j := by
        rw [ih1, coeff_finset_sum]
        exact Finset.sum_congr rfl fun β _ => by
          rw [coeff_finset_sum]
          exact Finset.sum_congr rfl fun j _ => coeff_rankOneOp_neg_one D _ _
      have hK_Dv : evalDiff K (-D v) =
          -rankOneLaxAdjIterEval D intOp f g k (D v) -
            ∑ β : ι, ∑ j ∈ Finset.range k, intOp (D v * a k β j) * b β j := by
        have h := ih3 (D v); rw [evalDiff_map_neg D]; linear_combination -h
      have hibp_sum :
          (negPart (L ^ k)).coeff (-1) * v -
            ∑ β : ι, ∑ j ∈ Finset.range k, intOp (D v * a k β j) * b β j =
          ∑ β : ι, ∑ j ∈ Finset.range k, intOp (v * D (a k β j)) * b β j := by
        rw [hcoeff_neg1, Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun β _ => ?_
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        have haJ := rankOneLaxIterEval_mem_ideal D intOp J hJ_deriv f g hfJ (k - 1 - j) (f β)
          (hfJ β)
        have hleib : D (v * a k β j) = D v * a k β j + v * D (a k β j) := by
          rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm (a k β j), add_comm]
        have hibp1 := eq_sub_of_add_eq'
          (by rw [← intOp.map_add, ← hleib, hJ_int _ (J.mul_mem_left v haJ)])
        rw [hibp1]; ring
      have hnested_sum : ∀ α : ι,
          (∑ β : ι, ∑ j ∈ Finset.range k,
            intOp (v * (f α * intOp (g α * a k β j))) * b β j) =
          intOp (f α * v) * (evalDiff K (g α) - rankOneLaxAdjIterEval D intOp f g k (g α)) -
            (evalDiff K (g α * intOp (f α * v)) -
              rankOneLaxAdjIterEval D intOp f g k (g α * intOp (f α * v))) := by
        intro α
        have hrew : ∀ (β : ι) (j : ℕ),
            intOp (v * (f α * intOp (g α * a k β j))) * b β j =
              intOp (f α * v) * (intOp (g α * a k β j) * b β j) -
                intOp ((g α * intOp (f α * v)) * a k β j) * b β j := fun β j => by
          rw [← mul_assoc, rankOne_nested_intOp D intOp hintR J hJ_int hJ_intOp
            (J.mul_mem_left v (hfJ α)), mul_comm v (f α),
            mul_left_comm (intOp (f α * v)) (g α) (a k β j), ← mul_assoc, sub_mul, mul_assoc]
        have hsub_ih : ∀ w : A,
            (∑ β : ι, ∑ j ∈ Finset.range k, intOp (w * a k β j) * b β j) =
              evalDiff K w - rankOneLaxAdjIterEval D intOp f g k w := fun w => by
          rw [← ih3 w]; ring
        have hsplit1 :
            (∑ β : ι, ∑ j ∈ Finset.range k,
              (intOp (f α * v) * (intOp (g α * a k β j) * b β j) -
                intOp ((g α * intOp (f α * v)) * a k β j) * b β j)) =
            (∑ β : ι, ∑ j ∈ Finset.range k,
                intOp (f α * v) * (intOp (g α * a k β j) * b β j)) -
              ∑ β : ι, ∑ j ∈ Finset.range k,
                intOp ((g α * intOp (f α * v)) * a k β j) * b β j := by
          simp only [Finset.sum_sub_distrib]
        simp_rw [hrew]
        rw [hsplit1]
        simp_rw [← Finset.mul_sum]
        rw [hsub_ih (g α), hsub_ih (g α * intOp (f α * v))]
      have hsplit_a :
          (∑ β : ι, ∑ j ∈ Finset.range k, intOp (v * a (k + 1) β j) * b β j) =
          (∑ β : ι, ∑ j ∈ Finset.range k, intOp (v * D (a k β j)) * b β j) +
            ∑ α : ι,
              (intOp (f α * v) * (evalDiff K (g α) - rankOneLaxAdjIterEval D intOp f g k (g α)) -
                (evalDiff K (g α * intOp (f α * v)) -
                  rankOneLaxAdjIterEval D intOp f g k (g α * intOp (f α * v)))) := by
        simp_rw [← hnested_sum]
        have hterm : ∀ (β : ι) (j : ℕ), j ∈ Finset.range k →
            intOp (v * a (k + 1) β j) * b β j =
              intOp (v * D (a k β j)) * b β j +
                ∑ α : ι, intOp (v * (f α * intOp (g α * a k β j))) * b β j := fun β j hj => by
          have hj_lt : j < k := Finset.mem_range.mp hj
          have ha1 : a (k + 1) β j = rankOneLaxEval D intOp f g (a k β j) := by
            simp only [a, show k + 1 - 1 - j = (k - 1 - j) + 1 by omega, rankOneLaxIterEval_succ]
          rw [ha1, rankOneLaxEval_def, mul_add, map_add, add_mul, Finset.mul_sum, map_sum,
            Finset.sum_mul]
        have hswap3 :
            (∑ β : ι, ∑ j ∈ Finset.range k, ∑ α : ι,
              intOp (v * (f α * intOp (g α * a k β j))) * b β j) =
            ∑ α : ι, ∑ β : ι, ∑ j ∈ Finset.range k,
              intOp (v * (f α * intOp (g α * a k β j))) * b β j := by
          calc
            (∑ β : ι, ∑ j ∈ Finset.range k, ∑ α : ι,
                intOp (v * (f α * intOp (g α * a k β j))) * b β j)
              = ∑ β : ι, ∑ α : ι, ∑ j ∈ Finset.range k,
                  intOp (v * (f α * intOp (g α * a k β j))) * b β j :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = _ := Finset.sum_comm
        calc
          ∑ β : ι, ∑ j ∈ Finset.range k, intOp (v * a (k + 1) β j) * b β j
            = ∑ β : ι, ∑ j ∈ Finset.range k, (intOp (v * D (a k β j)) * b β j +
                ∑ α : ι, intOp (v * (f α * intOp (g α * a k β j))) * b β j) :=
              Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun j hj => hterm β j hj
          _ = _ := by simp_rw [Finset.sum_add_distrib]; rw [hswap3]
      have hlast_sum :
          (∑ β : ι, intOp (v * a (k + 1) β k) * b β k) =
            ∑ α : ι, intOp (f α * v) * rankOneLaxAdjIterEval D intOp f g k (g α) := by
        refine Finset.sum_congr rfl fun β _ => ?_
        simp [a, b, mul_comm v]
      have hlin_k :
          -rankOneLaxAdjIterEval D intOp f g k (D v) -
              ∑ α : ι, rankOneLaxAdjIterEval D intOp f g k (g α * intOp (f α * v)) =
            rankOneLaxAdjIterEval D intOp f g (k + 1) v := by
        have hneg_dv : -rankOneLaxAdjIterEval D intOp f g k (D v) =
            rankOneLaxAdjIterEval D intOp f g k (-D v) := by
          simpa only [neg_one_smul] using
            (rankOneLaxAdjIterEval_smul D intOp f g k (-1 : ℚ) (D v)).symm
        have hneg_sum :
            -rankOneLaxAdjIterEval D intOp f g k (∑ α : ι, g α * intOp (f α * v)) =
              rankOneLaxAdjIterEval D intOp f g k (-∑ α : ι, g α * intOp (f α * v)) := by
          simpa only [neg_one_smul] using
            (rankOneLaxAdjIterEval_smul D intOp f g k (-1 : ℚ)
              (∑ α : ι, g α * intOp (f α * v))).symm
        rw [← rankOneLaxAdjIterEval_sum Finset.univ, sub_eq_add_neg, hneg_dv, hneg_sum,
          ← rankOneLaxAdjIterEval_add, ← sub_eq_add_neg, ← rankOneLaxAdjEval_def,
          ← rankOneLaxAdjIterEval_succ_right]
      have hsum_i :
          (∑ α : ι, (-evalDiff K (g α * intOp (f α * v)) + evalDiff K (g α) * intOp (f α * v))) -
            ∑ α : ι,
              (intOp (f α * v) * (evalDiff K (g α) - rankOneLaxAdjIterEval D intOp f g k (g α)) -
                (evalDiff K (g α * intOp (f α * v)) -
                  rankOneLaxAdjIterEval D intOp f g k (g α * intOp (f α * v)))) -
            ∑ α : ι, intOp (f α * v) * rankOneLaxAdjIterEval D intOp f g k (g α) =
          -∑ α : ι, rankOneLaxAdjIterEval D intOp f g k (g α * intOp (f α * v)) := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun α _ => ?_
        ring
      simp_rw [Finset.sum_add_distrib] at hsum_i
      simp_rw [Finset.sum_range_succ, Finset.sum_add_distrib]
      rw [hsplit_a, hlast_sum, hK_Dv]
      linear_combination hibp_sum + hsum_i + hlin_k

end RankOnePowerDecomp

end Papers.arxiv_1007_2701
