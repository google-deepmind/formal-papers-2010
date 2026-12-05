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
# Constrained CKP Lax Operator and Correction Operator

This module formalizes the constrained CKP (`cCKP`) Lax operator, its iterated actions on
eigenfunctions and adjoint eigenfunctions, and the additional symmetry correction operator `Y_k`
using standard Lean axioms.

## Main declarations

- `cckpLax`, `cckpLax_formalAdjoint`, `cckpLax_posPart`, `cckpLax_negPart`: constrained CKP Lax
  operator `L = ∂ + ∑_{i=1}^m (q_i ∂⁻¹ r_i + r_i ∂⁻¹ q_i)` and its skew-adjointness `L^* = -L`.
- `cckpLaxEval`, `cckpLaxAdjEval`, `cckpLaxIterEval`, `cckpLaxAdjIterEval`, and
  `cckpLax_pow_negPart`: explicit rank-one expansion of `(L^k)_-` for `k ≥ 1`.
- `cckpYOperator_constraint_of_flow` and `cckpYOperator_flow_preserves_reduction_of_skewAdjoint`:
  commutant relation `[-L, Y_k^* + Y_k] = 0` forced by CKP reduction preservation and its
  skew-adjointness sufficiency converse.
- `cckpYOperator`, `cckpYOperator_posPart`, `cckpYOperator_formalAdjoint`, and
  `cckpYOperator_formalAdjoint_eval`: construction of `Y_k` (`0` for `k < 3`) and `Y_k^* = -Y_k`
  for odd `k ≥ 1`.

## Source correspondence

- `main.tex` (`arXiv:1007.2701v1`): Section 3
  (eq. (3.1) through eq. (3.12), lines 405–548; eqs. (3.1)–(3.2), (3.5), (3.8),
  (3.11)–(3.13), and Lemmas 3.1–3.3).

## Formalization Notes

- Lemma 3.2 (`main.tex:478–502`): reduction preservation `δ_k^*(L^*) = -δ_k^* L` forces only the
  commutant identity `[-L, Y_k^* + Y_k] = 0`, not `Y_k^* = -Y_k` unconditionally (see
  `erratum_lemma32_ckp_counterexample` in `ExamplesAndErrata.lean` and
  `README.md#formalization-notes`).
-/

public section

universe u

namespace Papers.arxiv_1007_2701

open Derivation.PseudoDiffOperator

section ConstrainedCKPLax

variable {A : Type u} [CommRing A] [Algebra ℚ A]

/-! ### Constrained CKP Lax Operator -/

/-- Constrained CKP Lax operator `L = ∂ + ∑_{i=1}^m (q_i ∂⁻¹ r_i + r_i ∂⁻¹ q_i)`. -/
@[expose] noncomputable def cckpLax (D : Derivation ℚ A A) {m : ℕ} (q r : Fin m → A) :
    D.PseudoDiffOperator :=
  del D + ∑ i : Fin m, (rankOneOp D (q i) (r i) + rankOneOp D (r i) (q i))

/-- Unfolding lemma for `cckpLax`. -/
theorem cckpLax_def (D : Derivation ℚ A A) {m : ℕ} (q r : Fin m → A) :
    cckpLax D q r =
      del D + ∑ i : Fin m, (rankOneOp D (q i) (r i) + rankOneOp D (r i) (q i)) := rfl

/-- Identification of `cckpLax D q r` as a `2m`-term `rankOneLax` operator. -/
theorem cckpLax_eq_rankOneLax (D : Derivation ℚ A A) {m : ℕ} (q r : Fin m → A) :
    cckpLax D q r = rankOneLax D (Sum.elim q r) (Sum.elim r q) := by
  rw [cckpLax_def, rankOneLax_def]
  congr 1
  rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  simp only [Sum.elim_inl, Sum.elim_inr]

/-- CKP reduction property `L^* = -L` for `L = cckpLax D q r`. -/
theorem cckpLax_formalAdjoint (D : Derivation ℚ A A) {m : ℕ} (q r : Fin m → A) :
    formalAdjoint (cckpLax D q r) = -cckpLax D q r := by
  rw [cckpLax_def, formalAdjoint_add, formalAdjoint_del, formalAdjoint_finset_sum D]
  have hterm : ∀ i : Fin m,
      formalAdjoint (rankOneOp D (q i) (r i) + rankOneOp D (r i) (q i)) =
        -(rankOneOp D (q i) (r i) + rankOneOp D (r i) (q i)) := fun i => by
    rw [formalAdjoint_add, rankOneOp_formalAdjoint, rankOneOp_formalAdjoint]; abel
  simp_rw [hterm, Finset.sum_neg_distrib]; abel

/-- Differential part `(cckpLax D q r)_+ = ∂`. -/
@[simp] theorem cckpLax_posPart (D : Derivation ℚ A A) {m : ℕ} (q r : Fin m → A) :
    posPart (cckpLax D q r) = del D := by
  rw [cckpLax_eq_rankOneLax, rankOneLax_posPart]

/-- Negative part `(cckpLax D q r)_- = ∑_{i=1}^m (q_i ∂⁻¹ r_i + r_i ∂⁻¹ q_i)`. -/
@[simp] theorem cckpLax_negPart (D : Derivation ℚ A A) {m : ℕ} (q r : Fin m → A) :
    negPart (cckpLax D q r) =
      ∑ i : Fin m, (rankOneOp D (q i) (r i) + rankOneOp D (r i) (q i)) := by
  rw [cckpLax_eq_rankOneLax, rankOneLax_negPart, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  simp only [Sum.elim_inl, Sum.elim_inr]

/-! ### Antiderivative Evaluators for `L` and `L^*` -/

/-- Action of `L = ∂ + ∑_{i=1}^m (q_i ∂⁻¹ r_i + r_i ∂⁻¹ q_i)` on `f : A` with respect to an
antiderivative operator `intOp : A →ₗ[ℚ] A` (`D ∘ intOp = id`). -/
@[expose] noncomputable def cckpLaxEval (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    {m : ℕ} (q r : Fin m → A) (f : A) : A :=
  D f + ∑ i : Fin m, (q i * intOp (r i * f) + r i * intOp (q i * f))

/-- Unfolding lemma for `cckpLaxEval`. -/
theorem cckpLaxEval_def (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    {m : ℕ} (q r : Fin m → A) (f : A) :
    cckpLaxEval D intOp q r f =
      D f + ∑ i : Fin m, (q i * intOp (r i * f) + r i * intOp (q i * f)) := rfl

/-- Action of `L^* = -∂ - ∑_{i=1}^m (r_i ∂⁻¹ q_i + q_i ∂⁻¹ r_i)` on `g : A`. -/
@[expose] noncomputable def cckpLaxAdjEval (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    {m : ℕ} (q r : Fin m → A) (g : A) : A :=
  -D g - ∑ i : Fin m, (r i * intOp (q i * g) + q i * intOp (r i * g))

/-- Unfolding lemma for `cckpLaxAdjEval`. -/
theorem cckpLaxAdjEval_def (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    {m : ℕ} (q r : Fin m → A) (g : A) :
    cckpLaxAdjEval D intOp q r g =
      -D g - ∑ i : Fin m, (r i * intOp (q i * g) + q i * intOp (r i * g)) := rfl

private lemma cckpLaxAdjEval_eq_neg (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    {m : ℕ} (q r : Fin m → A) (g : A) :
    cckpLaxAdjEval D intOp q r g = -cckpLaxEval D intOp q r g := by
  rw [cckpLaxAdjEval_def, cckpLaxEval_def, neg_add, sub_eq_add_neg]
  congr 2
  exact Finset.sum_congr rfl fun i _ => by abel

/-- `ℚ`-linearity of `cckpLaxEval` in its input function. -/
theorem cckpLaxEval_smul (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    {m : ℕ} (q r : Fin m → A) (c : ℚ) (f : A) :
    cckpLaxEval D intOp q r (c • f) = c • cckpLaxEval D intOp q r f := by
  simp only [cckpLaxEval_def, D.map_smul, map_smul, mul_smul_comm, smul_add, Finset.smul_sum]

private lemma cckpLaxAdjEval_add (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    {m : ℕ} (q r : Fin m → A) (g₁ g₂ : A) :
    cckpLaxAdjEval D intOp q r (g₁ + g₂) =
      cckpLaxAdjEval D intOp q r g₁ + cckpLaxAdjEval D intOp q r g₂ := by
  simp only [cckpLaxAdjEval_def, map_add, mul_add, Finset.sum_add_distrib]; abel

private lemma cckpLaxAdjEval_smul (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    {m : ℕ} (q r : Fin m → A) (c : ℚ) (g : A) :
    cckpLaxAdjEval D intOp q r (c • g) = c • cckpLaxAdjEval D intOp q r g := by
  simp only [cckpLaxAdjEval_eq_neg, cckpLaxEval_def, D.map_smul, map_smul, mul_smul_comm,
    smul_add, Finset.smul_sum, smul_neg]

/-- Iterated action `L^n(f)` on `f : A`. -/
@[expose] noncomputable def cckpLaxIterEval (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    {m : ℕ} (q r : Fin m → A) : ℕ → A → A
  | 0, f => f
  | n + 1, f => cckpLaxEval D intOp q r (cckpLaxIterEval D intOp q r n f)

@[simp] theorem cckpLaxIterEval_zero (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    {m : ℕ} (q r : Fin m → A) (f : A) :
    cckpLaxIterEval D intOp q r 0 f = f := rfl

@[simp] theorem cckpLaxIterEval_succ (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    {m : ℕ} (q r : Fin m → A) (n : ℕ) (f : A) :
    cckpLaxIterEval D intOp q r (n + 1) f =
      cckpLaxEval D intOp q r (cckpLaxIterEval D intOp q r n f) := rfl

/-- Iterated action `(L^*)^n(g)` on `g : A`. -/
@[expose] noncomputable def cckpLaxAdjIterEval (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    {m : ℕ} (q r : Fin m → A) : ℕ → A → A
  | 0, g => g
  | n + 1, g => cckpLaxAdjEval D intOp q r (cckpLaxAdjIterEval D intOp q r n g)

@[simp] theorem cckpLaxAdjIterEval_zero (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    {m : ℕ} (q r : Fin m → A) (g : A) :
    cckpLaxAdjIterEval D intOp q r 0 g = g := rfl

@[simp] theorem cckpLaxAdjIterEval_succ (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    {m : ℕ} (q r : Fin m → A) (n : ℕ) (g : A) :
    cckpLaxAdjIterEval D intOp q r (n + 1) g =
      cckpLaxAdjEval D intOp q r (cckpLaxAdjIterEval D intOp q r n g) := rfl

/-- Adjoint iterates satisfy `(L^*)^n(g) = (-1)^n L^n(g)` under the CKP reduction. -/
theorem cckpLaxAdjIterEval_eq_neg_one_pow (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    {m : ℕ} (q r : Fin m → A) (n : ℕ) (g : A) :
    cckpLaxAdjIterEval D intOp q r n g =
      ((-1 : ℚ) ^ n) • cckpLaxIterEval D intOp q r n g := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [cckpLaxAdjIterEval_succ, ih, cckpLaxAdjEval_smul, cckpLaxAdjEval_eq_neg,
      cckpLaxIterEval_succ, pow_succ, mul_neg_one, neg_smul, smul_neg]

private lemma cckpLaxAdjIterEval_succ_right (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    {m : ℕ} (q r : Fin m → A) (n : ℕ) (g : A) :
    cckpLaxAdjIterEval D intOp q r (n + 1) g =
      cckpLaxAdjIterEval D intOp q r n (cckpLaxAdjEval D intOp q r g) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [cckpLaxAdjIterEval_succ, ih, cckpLaxAdjIterEval_succ]

private lemma cckpLaxAdjIterEval_add (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    {m : ℕ} (q r : Fin m → A) (n : ℕ) (g₁ g₂ : A) :
    cckpLaxAdjIterEval D intOp q r n (g₁ + g₂) =
      cckpLaxAdjIterEval D intOp q r n g₁ + cckpLaxAdjIterEval D intOp q r n g₂ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [cckpLaxAdjIterEval_succ, ih, cckpLaxAdjEval_add, cckpLaxAdjIterEval_succ,
      cckpLaxAdjIterEval_succ]

private lemma cckpLaxAdjIterEval_smul (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    {m : ℕ} (q r : Fin m → A) (n : ℕ) (c : ℚ) (g : A) :
    cckpLaxAdjIterEval D intOp q r n (c • g) = c • cckpLaxAdjIterEval D intOp q r n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [cckpLaxAdjIterEval_succ, ih, cckpLaxAdjEval_smul, cckpLaxAdjIterEval_succ]

/-! ### Additional Symmetry Correction Operator `Y_k` -/

/-- Additional symmetry correction operator `Y_k` for the constrained CKP hierarchy, defined by
`Y_k = ∑_{i=1}^m ∑_{j=0}^{k-2} (2j - (k - 2)) (L^{k-2-j}(q_i) ∂⁻¹ (L^*)^j(r_i) +
L^{k-2-j}(r_i) ∂⁻¹ (L^*)^j(q_i))` for `k ≥ 3` and `Y_k = 0` for `k < 3`. -/
@[expose] noncomputable def cckpYOperator (D : Derivation ℚ A A)
    {m : ℕ} (qIter rIter qAdjIter rAdjIter : ℕ → Fin m → A) (k : ℕ) :
    D.PseudoDiffOperator :=
  if k < 3 then 0
  else
    ∑ i : Fin m, ∑ j ∈ Finset.range (k - 1),
      (2 * (j : ℚ) - ((k - 2 : ℕ) : ℚ)) •
        (rankOneOp D (qIter (k - 2 - j) i) (rAdjIter j i) +
          rankOneOp D (rIter (k - 2 - j) i) (qAdjIter j i))

/-- Unfolding lemma for `cckpYOperator`. -/
theorem cckpYOperator_def (D : Derivation ℚ A A)
    {m : ℕ} (qIter rIter qAdjIter rAdjIter : ℕ → Fin m → A) (k : ℕ) :
    cckpYOperator D qIter rIter qAdjIter rAdjIter k =
      if k < 3 then 0
      else
        ∑ i : Fin m, ∑ j ∈ Finset.range (k - 1),
          (2 * (j : ℚ) - ((k - 2 : ℕ) : ℚ)) •
            (rankOneOp D (qIter (k - 2 - j) i) (rAdjIter j i) +
              rankOneOp D (rIter (k - 2 - j) i) (qAdjIter j i)) := rfl

/-- For `k < 3` (in particular `k = 1`), `Y_k = 0`. -/
theorem cckpYOperator_zero_of_lt_three (D : Derivation ℚ A A)
    {m : ℕ} (qIter rIter qAdjIter rAdjIter : ℕ → Fin m → A) {k : ℕ} (hk : k < 3) :
    cckpYOperator D qIter rIter qAdjIter rAdjIter k = 0 := by
  rw [cckpYOperator_def, ite_eq_left_iff.mpr (fun h => absurd hk h)]

/-- `Y_k` is purely negative: `(Y_k)_+ = 0`. -/
@[simp] theorem cckpYOperator_posPart (D : Derivation ℚ A A)
    {m : ℕ} (qIter rIter qAdjIter rAdjIter : ℕ → Fin m → A) (k : ℕ) :
    posPart (cckpYOperator D qIter rIter qAdjIter rAdjIter k) = 0 := by
  rw [cckpYOperator_def]
  split_ifs with hk
  · exact Derivation.PseudoDiffOperator.posPart_zero
  · rw [posPart_finset_sum D]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [posPart_finset_sum D]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [posPart_smul, posPart_add, rankOneOp_posPart, rankOneOp_posPart, add_zero, smul_zero]

/-- Action `Y_k(f)` on `f : A`. -/
@[expose] noncomputable def cckpYEval (_ : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    {m : ℕ} (qIter rIter qAdjIter rAdjIter : ℕ → Fin m → A) (k : ℕ) (f : A) : A :=
  if k < 3 then 0
  else
    ∑ i : Fin m, ∑ j ∈ Finset.range (k - 1),
      (2 * (j : ℚ) - ((k - 2 : ℕ) : ℚ)) •
        (qIter (k - 2 - j) i * intOp (rAdjIter j i * f) +
          rIter (k - 2 - j) i * intOp (qAdjIter j i * f))

/-- Unfolding lemma for `cckpYEval`. -/
theorem cckpYEval_def (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    {m : ℕ} (qIter rIter qAdjIter rAdjIter : ℕ → Fin m → A) (k : ℕ) (f : A) :
    cckpYEval D intOp qIter rIter qAdjIter rAdjIter k f =
      if k < 3 then 0
      else
        ∑ i : Fin m, ∑ j ∈ Finset.range (k - 1),
          (2 * (j : ℚ) - ((k - 2 : ℕ) : ℚ)) •
            (qIter (k - 2 - j) i * intOp (rAdjIter j i * f) +
              rIter (k - 2 - j) i * intOp (qAdjIter j i * f)) := rfl

/-- Action `Y_k^*(g)` on `g : A`. -/
@[expose] noncomputable def cckpYAdjEval (_ : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    {m : ℕ} (qIter rIter qAdjIter rAdjIter : ℕ → Fin m → A) (k : ℕ) (g : A) : A :=
  if k < 3 then 0
  else
    ∑ i : Fin m, ∑ j ∈ Finset.range (k - 1),
      (2 * (j : ℚ) - ((k - 2 : ℕ) : ℚ)) •
        (-rAdjIter j i * intOp (qIter (k - 2 - j) i * g) -
          qAdjIter j i * intOp (rIter (k - 2 - j) i * g))

/-- Unfolding lemma for `cckpYAdjEval`. -/
theorem cckpYAdjEval_def (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    {m : ℕ} (qIter rIter qAdjIter rAdjIter : ℕ → Fin m → A) (k : ℕ) (g : A) :
    cckpYAdjEval D intOp qIter rIter qAdjIter rAdjIter k g =
      if k < 3 then 0
      else
        ∑ i : Fin m, ∑ j ∈ Finset.range (k - 1),
          (2 * (j : ℚ) - ((k - 2 : ℕ) : ℚ)) •
            (-rAdjIter j i * intOp (qIter (k - 2 - j) i * g) -
              qAdjIter j i * intOp (rIter (k - 2 - j) i * g)) := rfl

/-! ### Power Expansion, Flow Constraint, and Skew-Adjointness of `Y_k` -/

private lemma cckpLax_mul_rankOneOp_negPart (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    (hintR : ∀ a : A, D (intOp a) = a) {m : ℕ} (q r : Fin m → A) (a b : A) :
    negPart (cckpLax D q r * rankOneOp D a b) =
      rankOneOp D (cckpLaxEval D intOp q r a) b -
        ∑ i : Fin m,
          (rankOneOp D (q i) (intOp (r i * a) * b) +
            rankOneOp D (r i) (intOp (q i * a) * b)) := by
  let f : Fin m ⊕ Fin m → A := Sum.elim q r
  let g : Fin m ⊕ Fin m → A := Sum.elim r q
  let U : Fin m ⊕ Fin m → A :=
    Sum.elim (fun i => intOp (r i * a)) (fun i => intOp (q i * a))
  have hU : ∀ α : Fin m ⊕ Fin m, D (U α) = g α * a := by
    intro α
    cases α with
    | inl i => exact hintR (r i * a)
    | inr i => exact hintR (q i * a)
  rw [cckpLax_eq_rankOneLax]
  have hmain := negPart_rankOneLax_mul_rankOneOp D f g a b U hU
  have hfU : D a + ∑ α : Fin m ⊕ Fin m, f α * U α = cckpLaxEval D intOp q r a := by
    rw [Fintype.sum_sum_type, cckpLaxEval_def, ← Finset.sum_add_distrib]
    simp only [f, U, Sum.elim_inl, Sum.elim_inr]
  have htail : ∑ α : Fin m ⊕ Fin m, rankOneOp D (f α) (U α * b) =
      ∑ i : Fin m,
        (rankOneOp D (q i) (intOp (r i * a) * b) +
          rankOneOp D (r i) (intOp (q i * a) * b)) := by
    rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    simp only [f, U, Sum.elim_inl, Sum.elim_inr]
  rw [hmain, hfU, htail]

private lemma sum_rankOneOp_sum_right {D : Derivation ℚ A A} {ι γ : Type*}
    (s : Finset ι) (t : Finset γ) (f : ι → A) (g : ι → γ → A) :
    (∑ x ∈ t, ∑ i ∈ s, rankOneOp D (f i) (g i x)) =
      ∑ i ∈ s, rankOneOp D (f i) (∑ x ∈ t, g i x) := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => rankOneOp_finset_sum_right D t (f i) (g i)

/-- Negative-part power expansion for `L = cckpLax D q r` and `k ≥ 1`:
`(L^k)_- = ∑_{i=1}^m ∑_{j=0}^{k-1} (L^{k-1-j}(q_i) ∂⁻¹ (L^*)^j(r_i) +
L^{k-1-j}(r_i) ∂⁻¹ (L^*)^j(q_i))`. -/
theorem cckpLax_pow_negPart (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    (hintR : ∀ a : A, D (intOp a) = a)
    (J : Ideal A) (hJ_deriv : ∀ x ∈ J, D x ∈ J) (hJ_int : ∀ x ∈ J, intOp (D x) = x)
    (hJ_intOp : ∀ x ∈ J, intOp x ∈ J)
    {m : ℕ} (q r : Fin m → A) (hqJ : ∀ i : Fin m, q i ∈ J) (hrJ : ∀ i : Fin m, r i ∈ J)
    {k : ℕ} (hk : 1 ≤ k) :
    negPart (cckpLax D q r ^ k) =
      ∑ i : Fin m, ∑ j ∈ Finset.range k,
        (rankOneOp D (cckpLaxIterEval D intOp q r (k - 1 - j) (q i))
            (cckpLaxAdjIterEval D intOp q r j (r i)) +
          rankOneOp D (cckpLaxIterEval D intOp q r (k - 1 - j) (r i))
            (cckpLaxAdjIterEval D intOp q r j (q i))) := by
  let L := cckpLax D q r
  let a : ℕ → Fin m → ℕ → A := fun n i j => cckpLaxIterEval D intOp q r (n - 1 - j) (q i)
  let b : Fin m → ℕ → A := fun i j => cckpLaxAdjIterEval D intOp q r j (r i)
  let a' : ℕ → Fin m → ℕ → A := fun n i j => cckpLaxIterEval D intOp q r (n - 1 - j) (r i)
  let b' : Fin m → ℕ → A := fun i j => cckpLaxAdjIterEval D intOp q r j (q i)
  have hIter_J : ∀ (s : ℕ) (x : A), x ∈ J → cckpLaxIterEval D intOp q r s x ∈ J := by
    intro s x hx
    induction s with
    | zero => exact hx
    | succ s ih =>
      rw [cckpLaxIterEval_succ, cckpLaxEval_def]
      exact J.add_mem (hJ_deriv _ ih)
        (J.sum_mem fun i _ => J.add_mem (J.mul_mem_right _ (hqJ i)) (J.mul_mem_right _ (hrJ i)))
  suffices hboth :
      (negPart (L ^ k) =
        ∑ i : Fin m, ∑ j ∈ Finset.range k,
          (rankOneOp D (a k i j) (b i j) + rankOneOp D (a' k i j) (b' i j))) ∧
      (∀ g : A,
        evalDiff (formalAdjoint (posPart (L ^ k))) g -
          ∑ s : Fin m, ∑ j ∈ Finset.range k,
            (intOp (g * a k s j) * b s j + intOp (g * a' k s j) * b' s j) =
        cckpLaxAdjIterEval D intOp q r k g) from hboth.1
  induction k, hk using Nat.le_induction with
  | base =>
    refine ⟨?_, ?_⟩
    · simp only [L, a, b, a', b', pow_one, cckpLax_negPart, Finset.range_one,
        Finset.sum_singleton, Nat.sub_self, cckpLaxIterEval_zero, cckpLaxAdjIterEval_zero]
    · intro g
      have hpos1 : posPart (L ^ 1) = del D := by simp only [L, pow_one, cckpLax_posPart]
      rw [hpos1, formalAdjoint_del, evalDiff_neg, evalDiff_del]
      simp only [Finset.range_one, Finset.sum_singleton, Nat.sub_self, cckpLaxIterEval_zero,
        cckpLaxAdjIterEval_zero, cckpLaxAdjIterEval_succ, cckpLaxAdjEval_def, a, b, a', b',
        mul_comm (q _), mul_comm (r _), sub_eq_add_neg]
  | succ k hk ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have hsplit : L ^ (k + 1) = L * posPart (L ^ k) + L * negPart (L ^ k) := by
      rw [pow_succ', ← mul_add, Derivation.PseudoDiffOperator.posPart_add_negPart]
    have hL_decomp : L = del D + negPart L := by
      have h := Derivation.PseudoDiffOperator.posPart_add_negPart L
      rw [cckpLax_posPart] at h; exact h.symm
    let K := formalAdjoint (posPart (L ^ k))
    let tail : (Fin m → A) → A := fun w =>
      ∑ s : Fin m, ∑ j ∈ Finset.range k,
        (intOp (w s * a k s j) * b s j + intOp (w s * a' k s j) * b' s j)
    have hpart1 : negPart (L * posPart (L ^ k)) =
        ∑ i : Fin m,
          (rankOneOp D (q i) (evalDiff K (r i)) + rankOneOp D (r i) (evalDiff K (q i))) := by
      have hLmul : L * posPart (L ^ k) = del D * posPart (L ^ k) + negPart L * posPart (L ^ k) := by
        conv_lhs => arg 1; rw [hL_decomp]
        rw [add_mul]
      rw [hLmul, negPart_add,
        negPart_mul_of_negPart_eq_zero negPart_del (negPart_posPart _), zero_add,
        cckpLax_negPart, Finset.sum_mul, negPart_finset_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [add_mul, negPart_add, negPart_rankOneOp_mul_diff D (negPart_posPart (L ^ k)),
        negPart_rankOneOp_mul_diff D (negPart_posPart (L ^ k))]
    have hpart2 : negPart (L * negPart (L ^ k)) =
        (∑ i : Fin m, ∑ j ∈ Finset.range k,
          (rankOneOp D (a (k + 1) i j) (b i j) + rankOneOp D (a' (k + 1) i j) (b' i j))) -
        ∑ i : Fin m,
          (rankOneOp D (q i) (tail fun _ => r i) + rankOneOp D (r i) (tail fun _ => q i)) := by
      rw [ih1, Finset.mul_sum, negPart_finset_sum]
      dsimp only [L]
      simp_rw [Finset.mul_sum, negPart_finset_sum, mul_add, negPart_add,
        cckpLax_mul_rankOneOp_negPart D intOp hintR q r]
      simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have hstep_idx : ∀ (i : Fin m) (j : ℕ), j ∈ Finset.range k →
          cckpLaxEval D intOp q r (a k i j) = a (k + 1) i j ∧
          cckpLaxEval D intOp q r (a' k i j) = a' (k + 1) i j := by
        intro i j hj
        have hj_lt : j < k := Finset.mem_range.mp hj
        have hidx : k + 1 - 1 - j = (k - 1 - j) + 1 := by omega
        simp only [a, a', hidx, cckpLaxIterEval_succ, and_self]
      have hmain1 :
          (∑ s : Fin m, ∑ j ∈ Finset.range k,
            rankOneOp D (cckpLaxEval D intOp q r (a k s j)) (b s j)) =
          ∑ s : Fin m, ∑ j ∈ Finset.range k, rankOneOp D (a (k + 1) s j) (b s j) :=
        Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun j hj => by
          rw [(hstep_idx s j hj).1]
      have hmain2 :
          (∑ s : Fin m, ∑ j ∈ Finset.range k,
            rankOneOp D (cckpLaxEval D intOp q r (a' k s j)) (b' s j)) =
          ∑ s : Fin m, ∑ j ∈ Finset.range k, rankOneOp D (a' (k + 1) s j) (b' s j) :=
        Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun j hj => by
          rw [(hstep_idx s j hj).2]
      have hswap_t : ∀ (f_l g_fac : Fin m → A),
          (∑ s : Fin m, ∑ j ∈ Finset.range k, ∑ i : Fin m,
            rankOneOp D (f_l i) (intOp (g_fac i * a k s j) * b s j)) +
          (∑ s : Fin m, ∑ j ∈ Finset.range k, ∑ i : Fin m,
            rankOneOp D (f_l i) (intOp (g_fac i * a' k s j) * b' s j)) =
          ∑ i : Fin m, rankOneOp D (f_l i) (tail fun _ => g_fac i) := by
        intro f_l g_fac
        simp_rw [sum_rankOneOp_sum_right Finset.univ (Finset.range k),
          sum_rankOneOp_sum_right Finset.univ Finset.univ, ← Finset.sum_add_distrib,
          ← rankOneOp_add_right D, ← Finset.sum_add_distrib]
        rfl
      rw [hmain1, hmain2, ← hswap_t q r, ← hswap_t r q]
      simp only [Finset.sum_add_distrib]
      abel
    have hneg_succ : negPart (L ^ (k + 1)) =
        ∑ i : Fin m, ∑ j ∈ Finset.range (k + 1),
          (rankOneOp D (a (k + 1) i j) (b i j) + rankOneOp D (a' (k + 1) i j) (b' i j)) := by
      rw [hsplit, negPart_add, hpart1, hpart2]
      have hlast :
          (∑ i : Fin m,
            (rankOneOp D (q i) (evalDiff K (r i)) + rankOneOp D (r i) (evalDiff K (q i)))) -
          (∑ i : Fin m,
            (rankOneOp D (q i) (tail fun _ => r i) + rankOneOp D (r i) (tail fun _ => q i))) =
          ∑ i : Fin m,
            (rankOneOp D (a (k + 1) i k) (b i k) + rankOneOp D (a' (k + 1) i k) (b' i k)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hr_eq : rankOneOp D (q i) (evalDiff K (r i)) -
            rankOneOp D (q i) (tail fun _ => r i) = rankOneOp D (a (k + 1) i k) (b i k) := by
          rw [← rankOneOp_sub_right D, ih2 (r i)]
          dsimp only [a, b]; rw [show k + 1 - 1 - k = 0 by omega, cckpLaxIterEval_zero]
        have hq_eq : rankOneOp D (r i) (evalDiff K (q i)) -
            rankOneOp D (r i) (tail fun _ => q i) = rankOneOp D (a' (k + 1) i k) (b' i k) := by
          rw [← rankOneOp_sub_right D, ih2 (q i)]
          dsimp only [a', b']; rw [show k + 1 - 1 - k = 0 by omega, cckpLaxIterEval_zero]
        rw [← hr_eq, ← hq_eq]
        abel
      simp_rw [Finset.sum_range_succ]
      have hgoal_eq :
          (∑ i : Fin m,
            (rankOneOp D (q i) (evalDiff K (r i)) + rankOneOp D (r i) (evalDiff K (q i)))) +
          ((∑ i : Fin m, ∑ j ∈ Finset.range k,
              (rankOneOp D (a (k + 1) i j) (b i j) + rankOneOp D (a' (k + 1) i j) (b' i j))) -
            ∑ i : Fin m,
              (rankOneOp D (q i) (tail fun _ => r i) + rankOneOp D (r i) (tail fun _ => q i))) =
          (∑ i : Fin m, ∑ j ∈ Finset.range k,
              (rankOneOp D (a (k + 1) i j) (b i j) + rankOneOp D (a' (k + 1) i j) (b' i j))) +
            ∑ i : Fin m,
              (rankOneOp D (a (k + 1) i k) (b i k) + rankOneOp D (a' (k + 1) i k) (b' i k)) := by
        rw [← hlast]; abel
      simpa only [Finset.sum_add_distrib] using hgoal_eq
    refine ⟨hneg_succ, ?_⟩
    intro g
    have hpos_split : posPart (L ^ (k + 1)) =
        del D * posPart (L ^ k) + posPart (negPart L * posPart (L ^ k)) +
          ofCoeff D ((negPart (L ^ k)).coeff (-1)) := by
      have hLmul : L * posPart (L ^ k) + L * negPart (L ^ k) =
          del D * posPart (L ^ k) + negPart L * posPart (L ^ k) +
            (del D * negPart (L ^ k) + negPart L * negPart (L ^ k)) := by
        conv_lhs => arg 1; arg 1; rw [hL_decomp]
        conv_lhs => arg 2; arg 1; rw [hL_decomp]
        rw [add_mul, add_mul]
      rw [hsplit, hLmul, posPart_add, posPart_add, posPart_add]
      have hdel_pos : posPart (del D * posPart (L ^ k)) = del D * posPart (L ^ k) := by
        have h := Derivation.PseudoDiffOperator.posPart_add_negPart (del D * posPart (L ^ k))
        rwa [negPart_mul_of_negPart_eq_zero negPart_del (negPart_posPart _), add_zero] at h
      have hLneg_Lneg : posPart (negPart L * negPart (L ^ k)) = 0 :=
        posPart_mul_of_posPart_eq_zero (posPart_negPart _) (posPart_negPart _)
      rw [hdel_pos, posPart_del_mul_negPart D, hLneg_Lneg, add_zero]
    have hK_neg : negPart K = 0 := by
      rw [← formalAdjoint_negPart, negPart_posPart, formalAdjoint_zero]
    have hadj_pos : formalAdjoint (posPart (L ^ (k + 1))) =
        K * (-del D) + formalAdjoint (posPart (negPart L * posPart (L ^ k))) +
          ofCoeff D ((negPart (L ^ k)).coeff (-1)) := by
      rw [hpos_split, formalAdjoint_add, formalAdjoint_add, formalAdjoint_mul,
        formalAdjoint_del, formalAdjoint_ofCoeff]
    have hmid_adj : formalAdjoint (posPart (negPart L * posPart (L ^ k))) =
        ∑ i : Fin m,
          (posPart (K * rankOneOp D (-r i) (q i)) +
            posPart (K * rankOneOp D (-q i) (r i))) := by
      rw [formalAdjoint_posPart, formalAdjoint_mul, cckpLax_negPart,
        formalAdjoint_finset_sum D, Finset.mul_sum, posPart_finset_sum D]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [formalAdjoint_add, rankOneOp_formalAdjoint, rankOneOp_formalAdjoint,
        rankOneOp_neg_left D, rankOneOp_neg_left D, mul_add, posPart_add]
    rw [hadj_pos, hmid_adj, evalDiff_add, evalDiff_add,
      evalDiff_mul hK_neg
        (by rw [Derivation.PseudoDiffOperator.negPart_neg, negPart_del, neg_zero]),
      evalDiff_neg, evalDiff_del, evalDiff_ofCoeff, evalDiff_finset_sum D]
    simp_rw [evalDiff_add]
    have hmid_eval : ∀ i : Fin m,
        evalDiff (posPart (K * rankOneOp D (-r i) (q i))) g +
          evalDiff (posPart (K * rankOneOp D (-q i) (r i))) g =
        (-evalDiff K (r i * intOp (q i * g)) + evalDiff K (r i) * intOp (q i * g)) +
          (-evalDiff K (q i * intOp (r i * g)) + evalDiff K (q i) * intOp (r i * g)) := by
      intro i
      have h1 := evalDiff_posPart_mul_rankOneOp D intOp hintR hK_neg (-r i) (q i) g
      have h2 := evalDiff_posPart_mul_rankOneOp D intOp hintR hK_neg (-q i) (r i) g
      rw [evalDiff_map_neg D, neg_mul, neg_mul, evalDiff_map_neg D] at h1 h2
      linear_combination h1 + h2
    simp_rw [hmid_eval]
    have hcoeff_neg1 : (negPart (L ^ k)).coeff (-1) =
        ∑ s : Fin m, ∑ j ∈ Finset.range k, (a k s j * b s j + a' k s j * b' s j) := by
      rw [ih1, coeff_finset_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [coeff_finset_sum]
      exact Finset.sum_congr rfl fun j _ => by
        rw [coeff_add, coeff_rankOneOp_neg_one D, coeff_rankOneOp_neg_one D]
    have hK_Dg : evalDiff K (-D g) =
        -cckpLaxAdjIterEval D intOp q r k (D g) -
          ∑ s : Fin m, ∑ j ∈ Finset.range k,
            (intOp (D g * a k s j) * b s j + intOp (D g * a' k s j) * b' s j) := by
      have h := ih2 (D g); rw [evalDiff_map_neg D]; linear_combination -h
    have hibp_sum :
        (negPart (L ^ k)).coeff (-1) * g -
          ∑ s : Fin m, ∑ j ∈ Finset.range k,
            (intOp (D g * a k s j) * b s j + intOp (D g * a' k s j) * b' s j) =
        ∑ s : Fin m, ∑ j ∈ Finset.range k,
          (intOp (g * D (a k s j)) * b s j + intOp (g * D (a' k s j)) * b' s j) := by
      rw [hcoeff_neg1, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hibp : ∀ (x : A), x ∈ J → intOp (D g * x) + intOp (g * D x) = g * x := fun x hx => by
        rw [← map_add, ← show D (g * x) = D g * x + g * D x by
          rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm x, add_comm],
          hJ_int _ (J.mul_mem_left g hx)]
      have h1' := eq_sub_of_add_eq' (hibp (a k s j) (hIter_J _ _ (hqJ s)))
      have h2' := eq_sub_of_add_eq' (hibp (a' k s j) (hIter_J _ _ (hrJ s)))
      rw [h1', h2']; ring
    have hnested_id : ∀ (u v : A), u ∈ J →
        intOp (u * intOp v) = intOp u * intOp v - intOp (intOp u * v) := by
      intro u v hu
      have h1 : intOp (u * intOp v) + intOp (intOp u * v) = intOp u * intOp v := by
        rw [← map_add, ← show D (intOp u * intOp v) = u * intOp v + intOp u * v by
          rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hintR, hintR, mul_comm (intOp v),
            add_comm],
          hJ_int _ (J.mul_mem_right _ (hJ_intOp u hu))]
      exact eq_sub_of_add_eq h1
    have hnested_sum : ∀ (w h_fac : Fin m → A), (∀ i, w i ∈ J) →
        (∑ s : Fin m, ∑ j ∈ Finset.range k, ∑ i : Fin m,
          (intOp (g * (w i * intOp (h_fac i * a k s j))) * b s j +
            intOp (g * (w i * intOp (h_fac i * a' k s j))) * b' s j)) =
        ∑ i : Fin m,
          (intOp (w i * g) * (evalDiff K (h_fac i) - cckpLaxAdjIterEval D intOp q r k (h_fac i)) -
            (evalDiff K (h_fac i * intOp (w i * g)) -
              cckpLaxAdjIterEval D intOp q r k (h_fac i * intOp (w i * g)))) := by
      intro w h_fac hw
      have hswap_inner :
          (∑ x : Fin m, ∑ j ∈ Finset.range k, ∑ i : Fin m,
            (intOp (g * (w i * intOp (h_fac i * a k x j))) * b x j +
              intOp (g * (w i * intOp (h_fac i * a' k x j))) * b' x j)) =
          ∑ x : Fin m, ∑ i : Fin m, ∑ j ∈ Finset.range k,
            (intOp (g * (w i * intOp (h_fac i * a k x j))) * b x j +
              intOp (g * (w i * intOp (h_fac i * a' k x j))) * b' x j) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      rw [hswap_inner, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hrew : ∀ x : A, intOp (g * (w i * intOp (h_fac i * x))) =
          intOp (w i * g) * intOp (h_fac i * x) - intOp ((h_fac i * intOp (w i * g)) * x) := by
        intro x; rw [← mul_assoc, hnested_id (g * w i) (h_fac i * x) (J.mul_mem_left g (hw i)),
          mul_comm g (w i), mul_left_comm (intOp (w i * g)) (h_fac i) x, ← mul_assoc]
      have hrew' : ∀ (x : Fin m) (j : ℕ),
          (intOp (w i * g) * intOp (h_fac i * a k x j) -
            intOp ((h_fac i * intOp (w i * g)) * a k x j)) * b x j +
          (intOp (w i * g) * intOp (h_fac i * a' k x j) -
            intOp ((h_fac i * intOp (w i * g)) * a' k x j)) * b' x j =
          intOp (w i * g) * (intOp (h_fac i * a k x j) * b x j +
            intOp (h_fac i * a' k x j) * b' x j) -
          (intOp ((h_fac i * intOp (w i * g)) * a k x j) * b x j +
            intOp ((h_fac i * intOp (w i * g)) * a' k x j) * b' x j) := fun _ _ => by ring
      have hsub_ih : ∀ u : A,
          (∑ s : Fin m, ∑ j ∈ Finset.range k,
            (intOp (u * a k s j) * b s j + intOp (u * a' k s j) * b' s j)) =
          evalDiff K u - cckpLaxAdjIterEval D intOp q r k u := fun u => by
        rw [← ih2 u]; ring
      simp_rw [hrew, hrew', Finset.sum_sub_distrib, ← Finset.mul_sum, hsub_ih]
    have hsplit_a :
        (∑ s : Fin m, ∑ j ∈ Finset.range k,
          (intOp (g * a (k + 1) s j) * b s j + intOp (g * a' (k + 1) s j) * b' s j)) =
        (∑ s : Fin m, ∑ j ∈ Finset.range k,
          (intOp (g * D (a k s j)) * b s j + intOp (g * D (a' k s j)) * b' s j)) +
        (∑ i : Fin m,
          (intOp (q i * g) * (evalDiff K (r i) - cckpLaxAdjIterEval D intOp q r k (r i)) -
            (evalDiff K (r i * intOp (q i * g)) -
              cckpLaxAdjIterEval D intOp q r k (r i * intOp (q i * g))))) +
        (∑ i : Fin m,
          (intOp (r i * g) * (evalDiff K (q i) - cckpLaxAdjIterEval D intOp q r k (q i)) -
            (evalDiff K (q i * intOp (r i * g)) -
              cckpLaxAdjIterEval D intOp q r k (q i * intOp (r i * g))))) := by
      have hterm : ∀ (s : Fin m) (j : ℕ), j ∈ Finset.range k →
          intOp (g * a (k + 1) s j) * b s j + intOp (g * a' (k + 1) s j) * b' s j =
          (intOp (g * D (a k s j)) * b s j + intOp (g * D (a' k s j)) * b' s j) +
            (∑ i : Fin m,
              (intOp (g * (q i * intOp (r i * a k s j))) * b s j +
                intOp (g * (q i * intOp (r i * a' k s j))) * b' s j)) +
            (∑ i : Fin m,
              (intOp (g * (r i * intOp (q i * a k s j))) * b s j +
                intOp (g * (r i * intOp (q i * a' k s j))) * b' s j)) := by
        intro s j hj
        have hj_lt : j < k := Finset.mem_range.mp hj
        have hidx : k + 1 - 1 - j = (k - 1 - j) + 1 := by omega
        have ha1 : a (k + 1) s j = cckpLaxEval D intOp q r (a k s j) := by
          simp only [a, hidx, cckpLaxIterEval_succ]
        have ha'1 : a' (k + 1) s j = cckpLaxEval D intOp q r (a' k s j) := by
          simp only [a', hidx, cckpLaxIterEval_succ]
        rw [ha1, ha'1, cckpLaxEval_def, cckpLaxEval_def, mul_add, mul_add, map_add, map_add,
          Finset.mul_sum, Finset.mul_sum, map_sum, map_sum, add_mul, add_mul, Finset.sum_mul,
          Finset.sum_mul]
        simp_rw [mul_add, map_add, add_mul, Finset.sum_add_distrib]
        abel
      have hcongr :
          (∑ s : Fin m, ∑ j ∈ Finset.range k,
            (intOp (g * a (k + 1) s j) * b s j + intOp (g * a' (k + 1) s j) * b' s j)) =
          (∑ s : Fin m, ∑ j ∈ Finset.range k,
            (intOp (g * D (a k s j)) * b s j + intOp (g * D (a' k s j)) * b' s j)) +
          (∑ s : Fin m, ∑ j ∈ Finset.range k, ∑ i : Fin m,
            (intOp (g * (q i * intOp (r i * a k s j))) * b s j +
              intOp (g * (q i * intOp (r i * a' k s j))) * b' s j)) +
          (∑ s : Fin m, ∑ j ∈ Finset.range k, ∑ i : Fin m,
            (intOp (g * (r i * intOp (q i * a k s j))) * b s j +
              intOp (g * (r i * intOp (q i * a' k s j))) * b' s j)) := by
        simp_rw [Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun j hj => hterm s j hj,
          Finset.sum_add_distrib]
      rw [hcongr, hnested_sum q r hqJ, hnested_sum r q hrJ]
    simp_rw [Finset.sum_range_succ, Finset.sum_add_distrib]
    have hsplit_a' :
        (∑ x : Fin m, ∑ j ∈ Finset.range k, intOp (g * a (k + 1) x j) * b x j) +
          (∑ x : Fin m, ∑ j ∈ Finset.range k, intOp (g * a' (k + 1) x j) * b' x j) =
        ∑ s : Fin m, ∑ j ∈ Finset.range k,
          (intOp (g * a (k + 1) s j) * b s j + intOp (g * a' (k + 1) s j) * b' s j) := by
      simp_rw [Finset.sum_add_distrib]
    rw [hsplit_a', hsplit_a]
    have hlast_k : ∀ s : Fin m,
        intOp (g * a (k + 1) s k) * b s k + intOp (g * a' (k + 1) s k) * b' s k =
        intOp (q s * g) * cckpLaxAdjIterEval D intOp q r k (r s) +
          intOp (r s * g) * cckpLaxAdjIterEval D intOp q r k (q s) := fun s => by
      simp [a, b, a', b', mul_comm g]
    have hlast_sum :
        (∑ x : Fin m, intOp (g * a (k + 1) x k) * b x k) +
          (∑ x : Fin m, intOp (g * a' (k + 1) x k) * b' x k) =
        ∑ s : Fin m,
          (intOp (q s * g) * cckpLaxAdjIterEval D intOp q r k (r s) +
            intOp (r s * g) * cckpLaxAdjIterEval D intOp q r k (q s)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun s _ => hlast_k s
    rw [hlast_sum, hK_Dg]
    have hsum_i :
        (∑ i : Fin m,
          ((-evalDiff K (r i * intOp (q i * g)) + evalDiff K (r i) * intOp (q i * g)) +
            (-evalDiff K (q i * intOp (r i * g)) + evalDiff K (q i) * intOp (r i * g)))) -
        (∑ i : Fin m,
          (intOp (q i * g) * (evalDiff K (r i) - cckpLaxAdjIterEval D intOp q r k (r i)) -
            (evalDiff K (r i * intOp (q i * g)) -
              cckpLaxAdjIterEval D intOp q r k (r i * intOp (q i * g))))) -
        (∑ i : Fin m,
          (intOp (r i * g) * (evalDiff K (q i) - cckpLaxAdjIterEval D intOp q r k (q i)) -
            (evalDiff K (q i * intOp (r i * g)) -
              cckpLaxAdjIterEval D intOp q r k (q i * intOp (r i * g))))) -
        (∑ s : Fin m,
          (intOp (q s * g) * cckpLaxAdjIterEval D intOp q r k (r s) +
            intOp (r s * g) * cckpLaxAdjIterEval D intOp q r k (q s))) =
        ∑ i : Fin m,
          (-cckpLaxAdjIterEval D intOp q r k (r i * intOp (q i * g)) -
            cckpLaxAdjIterEval D intOp q r k (q i * intOp (r i * g))) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hlin_k :
        -cckpLaxAdjIterEval D intOp q r k (D g) +
          ∑ i : Fin m,
            (-cckpLaxAdjIterEval D intOp q r k (r i * intOp (q i * g)) -
              cckpLaxAdjIterEval D intOp q r k (q i * intOp (r i * g))) =
        cckpLaxAdjIterEval D intOp q r k
          (-D g - ∑ i : Fin m, (r i * intOp (q i * g) + q i * intOp (r i * g))) := by
      have hneg_map : ∀ u : A,
          -cckpLaxAdjIterEval D intOp q r k u = cckpLaxAdjIterEval D intOp q r k (-u) := fun u => by
        simpa only [neg_one_smul] using (cckpLaxAdjIterEval_smul D intOp q r k (-1 : ℚ) u).symm
      have hsum_k : ∀ s : Finset (Fin m),
          (∑ i ∈ s, (-cckpLaxAdjIterEval D intOp q r k (r i * intOp (q i * g)) -
            cckpLaxAdjIterEval D intOp q r k (q i * intOp (r i * g)))) =
          cckpLaxAdjIterEval D intOp q r k
            (-∑ i ∈ s, (r i * intOp (q i * g) + q i * intOp (r i * g))) := by
        intro s; classical
        induction s using Finset.induction_on with
        | empty =>
          simpa only [Finset.sum_empty, neg_zero, zero_smul] using
            (cckpLaxAdjIterEval_smul D intOp q r k (0 : ℚ) (0 : A)).symm
        | @insert x t hx ih_t =>
          rw [Finset.sum_insert hx, Finset.sum_insert hx, ih_t, neg_add, sub_eq_add_neg,
            hneg_map, hneg_map, ← cckpLaxAdjIterEval_add, ← neg_add, ← cckpLaxAdjIterEval_add]
      rw [hneg_map, hsum_k Finset.univ, ← cckpLaxAdjIterEval_add, sub_eq_add_neg]
    rw [← cckpLaxAdjEval_def, ← cckpLaxAdjIterEval_succ_right] at hlin_k
    have hsum_i' :
        (∑ x : Fin m, (-evalDiff K (r x * intOp (q x * g)) + evalDiff K (r x) * intOp (q x * g))) +
          (∑ x : Fin m,
            (-evalDiff K (q x * intOp (r x * g)) + evalDiff K (q x) * intOp (r x * g))) -
        (∑ i : Fin m,
          (intOp (q i * g) * (evalDiff K (r i) - cckpLaxAdjIterEval D intOp q r k (r i)) -
            (evalDiff K (r i * intOp (q i * g)) -
              cckpLaxAdjIterEval D intOp q r k (r i * intOp (q i * g))))) -
        (∑ i : Fin m,
          (intOp (r i * g) * (evalDiff K (q i) - cckpLaxAdjIterEval D intOp q r k (q i)) -
            (evalDiff K (q i * intOp (r i * g)) -
              cckpLaxAdjIterEval D intOp q r k (q i * intOp (r i * g))))) -
        (∑ s : Fin m,
          (intOp (q s * g) * cckpLaxAdjIterEval D intOp q r k (r s) +
            intOp (r s * g) * cckpLaxAdjIterEval D intOp q r k (q s))) =
        ∑ i : Fin m,
          (-cckpLaxAdjIterEval D intOp q r k (r i * intOp (q i * g)) -
            cckpLaxAdjIterEval D intOp q r k (q i * intOp (r i * g))) := by
      rw [← Finset.sum_add_distrib]
      exact hsum_i
    rw [← hlin_k, ← hibp_sum, ← hsum_i']
    simp only [Finset.sum_add_distrib]
    abel

/-- Under the CKP reduction `L^* = -L` and `A^* = -A`, preserving the CKP reduction along the
additional symmetry flow `δstar L = [-(A)_- + Y, L]` forces the commutator relation
`[-L, Y^* + Y] = 0`. (Deducing `Y^* = -Y` from this commutator alone fails in general due to
nonzero negative-order operators in the commutant of `L`; sufficiency holds under `Y^* = -Y` via
`cckpYOperator_flow_preserves_reduction_of_skewAdjoint`.) -/
theorem cckpYOperator_constraint_of_flow
    {D : Derivation ℚ A A}
    {δstar : TauCeti.BimoduleDerivation ℚ D.PseudoDiffOperator D.PseudoDiffOperator}
    {L Ak Yk : D.PseudoDiffOperator}
    (hL : formalAdjoint L = -L)
    (hAk : formalAdjoint Ak = -Ak)
    (hLstar : δstar L = (-negPart Ak + Yk) * L - L * (-negPart Ak + Yk))
    (hδ_adj : δstar (formalAdjoint L) = formalAdjoint (δstar L))
    (hδL_adj : δstar (formalAdjoint L) = -δstar L) :
    (-L) * (formalAdjoint Yk + Yk) - (formalAdjoint Yk + Yk) * (-L) = 0 := by
  have hAk_neg : formalAdjoint (negPart Ak) = -negPart Ak := by
    rw [formalAdjoint_negPart, hAk, Derivation.PseudoDiffOperator.negPart_neg]
  have h1 : formalAdjoint (δstar L) =
      (-L) * (negPart Ak + formalAdjoint Yk) - (negPart Ak + formalAdjoint Yk) * (-L) := by
    rw [hLstar, formalAdjoint_sub, formalAdjoint_mul, formalAdjoint_mul, hL,
      formalAdjoint_add, formalAdjoint_neg, hAk_neg, neg_neg]
  have h2 : -δstar L = (-L) * (negPart Ak - Yk) - (negPart Ak - Yk) * (-L) := by
    rw [hLstar]; noncomm_ring
  have heq : (-L) * (negPart Ak + formalAdjoint Yk) - (negPart Ak + formalAdjoint Yk) * (-L) =
      (-L) * (negPart Ak - Yk) - (negPart Ak - Yk) * (-L) := by
    rw [← h1, ← hδ_adj, hδL_adj, h2]
  have halg : ((-L) * (negPart Ak + formalAdjoint Yk) - (negPart Ak + formalAdjoint Yk) * (-L)) -
      ((-L) * (negPart Ak - Yk) - (negPart Ak - Yk) * (-L)) =
      (-L) * (formalAdjoint Yk + Yk) - (formalAdjoint Yk + Yk) * (-L) := by noncomm_ring
  rw [← halg, sub_eq_zero.mpr heq]

/-- Sufficiency converse for CKP reduction preservation: if `L^* = -L`, `A^* = -A`, and
`Y^* = -Y`, then the additional symmetry flow `δstar L = [-(A)_- + Y, L]` preserves the CKP
reduction `δstar (L^*) = -δstar L`. -/
theorem cckpYOperator_flow_preserves_reduction_of_skewAdjoint
    {D : Derivation ℚ A A}
    {δstar : TauCeti.BimoduleDerivation ℚ D.PseudoDiffOperator D.PseudoDiffOperator}
    {L Ak Yk : D.PseudoDiffOperator}
    (hL : formalAdjoint L = -L)
    (hAk : formalAdjoint Ak = -Ak)
    (hYk : formalAdjoint Yk = -Yk)
    (hLstar : δstar L = (-negPart Ak + Yk) * L - L * (-negPart Ak + Yk))
    (hδ_adj : δstar (formalAdjoint L) = formalAdjoint (δstar L)) :
    δstar (formalAdjoint L) = -δstar L := by
  have hAk_neg : formalAdjoint (negPart Ak) = -negPart Ak := by
    rw [formalAdjoint_negPart, hAk, Derivation.PseudoDiffOperator.negPart_neg]
  rw [hδ_adj, hLstar, formalAdjoint_sub, formalAdjoint_mul, formalAdjoint_mul, hL,
    formalAdjoint_add, formalAdjoint_neg, hAk_neg, hYk]
  noncomm_ring

/-- For odd `k ≥ 1` and iterates satisfying `qAdjIter j i = (-1)^j • qIter j i` and
`rAdjIter j i = (-1)^j • rIter j i`, the correcting generator
`Y_k = cckpYOperator D qIter rIter qAdjIter rAdjIter k` satisfies `Y_k^* = -Y_k`. -/
theorem cckpYOperator_formalAdjoint (D : Derivation ℚ A A)
    {m : ℕ} (qIter rIter qAdjIter rAdjIter : ℕ → Fin m → A)
    (hqAdj : ∀ j : ℕ, ∀ i : Fin m, qAdjIter j i = ((-1 : ℚ) ^ j) • qIter j i)
    (hrAdj : ∀ j : ℕ, ∀ i : Fin m, rAdjIter j i = ((-1 : ℚ) ^ j) • rIter j i)
    {k : ℕ} (hk : Odd k) :
    formalAdjoint (cckpYOperator D qIter rIter qAdjIter rAdjIter k) =
      -cckpYOperator D qIter rIter qAdjIter rAdjIter k := by
  rw [cckpYOperator_def]
  split_ifs with hk3
  · simp
  · have hk2_odd : Odd (k - 2) := by obtain ⟨t, rfl⟩ := hk; exact ⟨t - 1, by omega⟩
    have hk2_neg : (-1 : ℚ) ^ (k - 2) = -1 := hk2_odd.neg_one_pow
    rw [formalAdjoint_finset_sum D, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [formalAdjoint_finset_sum D, ← Finset.sum_neg_distrib]
    have hstep : ∀ j ∈ Finset.range (k - 1),
        formalAdjoint ((2 * (j : ℚ) - ((k - 2 : ℕ) : ℚ)) •
          (rankOneOp D (qIter (k - 2 - j) i) (rAdjIter j i) +
            rankOneOp D (rIter (k - 2 - j) i) (qAdjIter j i))) =
        (2 * (j : ℚ) - ((k - 2 : ℕ) : ℚ)) •
          (rankOneOp D (rIter j i) (qAdjIter (k - 2 - j) i) +
            rankOneOp D (qIter j i) (rAdjIter (k - 2 - j) i)) := by
      intro j hj
      have hj_lt : j < k - 1 := Finset.mem_range.mp hj
      have hpow : (-1 : ℚ) ^ j * (-1 : ℚ) ^ (k - 2 - j) = -1 := by
        rw [← pow_add, Nat.add_sub_of_le (by omega : j ≤ k - 2), hk2_neg]
      rw [formalAdjoint_smul, formalAdjoint_add, rankOneOp_formalAdjoint, rankOneOp_formalAdjoint,
        hrAdj j i, hqAdj j i, hqAdj (k - 2 - j) i, hrAdj (k - 2 - j) i,
        rankOneOp_smul_left D, rankOneOp_smul_left D, rankOneOp_smul_right D,
        rankOneOp_smul_right D, ← neg_smul, ← neg_smul, ← smul_add, smul_smul]
      have hpow_j : ((-1 : ℚ) ^ j) * ((-1 : ℚ) ^ j) = 1 := by
        rw [← pow_add, ← two_mul, Even.neg_one_pow (even_two_mul j)]
      have hc : (2 * (j : ℚ) - ((k - 2 : ℕ) : ℚ)) * -((-1 : ℚ) ^ j) =
          (2 * (j : ℚ) - ((k - 2 : ℕ) : ℚ)) * (-1 : ℚ) ^ (k - 2 - j) := by
        have h1 : -((-1 : ℚ) ^ j) = (-1 : ℚ) ^ (k - 2 - j) := by
          calc
            -((-1 : ℚ) ^ j) = ((-1 : ℚ) ^ j * (-1 : ℚ) ^ (k - 2 - j)) * (-1 : ℚ) ^ j := by
              rw [hpow]; ring
            _ = (-1 : ℚ) ^ (k - 2 - j) * ((-1 : ℚ) ^ j * (-1 : ℚ) ^ j) := by ring
            _ = (-1 : ℚ) ^ (k - 2 - j) := by rw [hpow_j, mul_one]
        rw [h1]
      rw [hc, ← smul_add, smul_smul]
    rw [Finset.sum_congr rfl hstep]
    have hrefl := Finset.sum_range_reflect (fun j =>
      (2 * (j : ℚ) - ((k - 2 : ℕ) : ℚ)) •
        (rankOneOp D (rIter j i) (qAdjIter (k - 2 - j) i) +
          rankOneOp D (qIter j i) (rAdjIter (k - 2 - j) i))) (k - 1)
    rw [← hrefl]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_lt : j < k - 1 := Finset.mem_range.mp hj
    have hidx1 : k - 1 - 1 - j = k - 2 - j := by omega
    have hidx2 : k - 2 - (k - 2 - j) = j := by omega
    rw [hidx1, hidx2, Nat.cast_sub (by omega : j ≤ k - 2)]
    have hcoeff : 2 * (((k - 2 : ℕ) : ℚ) - (j : ℚ)) - ((k - 2 : ℕ) : ℚ) =
        -(2 * (j : ℚ) - ((k - 2 : ℕ) : ℚ)) := by ring
    rw [hcoeff, neg_smul]; congr 2
    exact add_comm _ _

/-- For odd `k ≥ 1`, the correcting operator `Y_k` formed from the iterated constrained CKP
actions `cckpLaxIterEval` and `cckpLaxAdjIterEval` unconditionally satisfies `Y_k^* = -Y_k`. -/
theorem cckpYOperator_formalAdjoint_eval (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    {m : ℕ} (q r : Fin m → A) {k : ℕ} (hk : Odd k) :
    let qIter := fun j i => cckpLaxIterEval D intOp q r j (q i)
    let rIter := fun j i => cckpLaxIterEval D intOp q r j (r i)
    let qAdjIter := fun j i => cckpLaxAdjIterEval D intOp q r j (q i)
    let rAdjIter := fun j i => cckpLaxAdjIterEval D intOp q r j (r i)
    formalAdjoint (cckpYOperator D qIter rIter qAdjIter rAdjIter k) =
      -cckpYOperator D qIter rIter qAdjIter rAdjIter k :=
  cckpYOperator_formalAdjoint D
    (fun j i => cckpLaxIterEval D intOp q r j (q i))
    (fun j i => cckpLaxIterEval D intOp q r j (r i))
    (fun j i => cckpLaxAdjIterEval D intOp q r j (q i))
    (fun j i => cckpLaxAdjIterEval D intOp q r j (r i))
    (fun j i => cckpLaxAdjIterEval_eq_neg_one_pow D intOp q r j (q i))
    (fun j i => cckpLaxAdjIterEval_eq_neg_one_pow D intOp q r j (r i)) hk

end ConstrainedCKPLax

end Papers.arxiv_1007_2701
