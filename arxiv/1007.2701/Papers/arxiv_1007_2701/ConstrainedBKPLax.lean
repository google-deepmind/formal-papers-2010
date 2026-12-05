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

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Constrained BKP Lax Operator and Correcting Generator

This module formalizes the constrained BKP (`cBKP`) Lax operator, its iterated actions on
eigenfunctions and adjoint eigenfunctions, and the additional symmetry correcting generator `Y_k`
using standard Lean axioms.

## Main declarations

- `cbkpLax`, `cbkpLax_posPart`, `cbkpLax_negPart`, `cbkpLax_formalAdjoint`: constrained BKP Lax
  operator `L = ∂ + ∑_{i=1}^m (q_i ∂⁻¹ r_{i,x} - r_i ∂⁻¹ q_{i,x})` and BKP reduction
  `L^* ∂ = -∂ L`.
- `cbkpLaxEval`, `cbkpLaxAdjEval`, `cbkpLaxIterEval`, `cbkpLaxAdjIterEval`, and
  `cbkpLax_pow_negPart`: negative-part power expansion of `(L^k)_-` for `k ≥ 1`.
- `cbkpYOperator_constraint_of_flow` and `cbkpYOperator_flow_preserves_reduction_of_bkpAdjoint`:
  commutant constraint `L^* (Y_k^* ∂ + ∂ Y_k) + (Y_k^* ∂ + ∂ Y_k) L = 0` forced by BKP
  reduction preservation and its sufficiency converse under `Y_k^* ∂ = -∂ Y_k`.
- `cbkpYOperator`, `cbkpYOperator_posPart`, and `cbkpYOperator_formalAdjoint`: construction of
  `Y_k` (`0` for `k < 3`) and BKP symmetry `Y_k^* ∂ = -∂ Y_k` for odd `k ≥ 1`.

## Source correspondence

- `main.tex` (`arXiv:1007.2701v1`): Section 4
  (eq. (4.1) through eq. (4.11) / Lemma 4.3, lines 690–811; eqs. (4.1)–(4.2),
  (4.6), (4.8)–(4.11), and Lemmas 4.1–4.3).

## Formalization Notes

- Lemma 4.2 (`main.tex:760–764`): BKP reduction preservation forces only the commutant equation
  `L^* (Y_k^* ∂ + ∂ Y_k) + (Y_k^* ∂ + ∂ Y_k) L = 0`, not `Y_k^* ∂ = -∂ Y_k` unconditionally (see
  `erratum_lemma42_bkp_counterexample` in `ExamplesAndErrata.lean` and
  `README.md#formalization-notes`).
- Minor typos in `main.tex:752` (generator index `M^m L^l` copied from eq. (2.23) instead of
  `M L^k`) and `main.tex:792` (stray minus inside `(-L^*)^{k-2-j}` in Lemma 4.3 intermediate step)
  are noted in `README.md#formalization-notes`.
-/

public section

universe u

namespace Papers.arxiv_1007_2701

open Derivation.PseudoDiffOperator

section CBKPLaxAndYOperator

variable {A : Type u} [CommRing A] [Algebra ℚ A]

private lemma intOp_mul_deriv (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    {u v : A} (huv : intOp (D (u * v)) = u * v) :
    intOp (u * D v) = u * v - intOp (D u * v) := by
  have hleib : D (u * v) = D u * v + u * D v := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm v, add_comm]
  exact eq_sub_of_add_eq' (by rw [← map_add, ← hleib, huv])

/-- Constrained BKP Lax operator `L = ∂ + ∑_{i=1}^m (q_i ∂⁻¹ r_{i,x} - r_i ∂⁻¹ q_{i,x})`. -/
@[expose] noncomputable def cbkpLax (D : Derivation ℚ A A) {m : ℕ} (q r : Fin m → A) :
    D.PseudoDiffOperator :=
  del D + ∑ i : Fin m, (rankOneOp D (q i) (D (r i)) - rankOneOp D (r i) (D (q i)))

/-- Unfolding lemma for `cbkpLax`. -/
theorem cbkpLax_def (D : Derivation ℚ A A) {m : ℕ} (q r : Fin m → A) :
    cbkpLax D q r =
      del D + ∑ i : Fin m, (rankOneOp D (q i) (D (r i)) - rankOneOp D (r i) (D (q i))) := rfl

/-- Identification of `cbkpLax` as a `2m`-term rank-one constrained Lax operator. -/
theorem cbkpLax_eq_rankOneLax (D : Derivation ℚ A A) {m : ℕ} (q r : Fin m → A) :
    cbkpLax D q r =
      rankOneLax D (Sum.elim q (fun i => -r i))
        (Sum.elim (fun i => D (r i)) (fun i => D (q i))) := by
  rw [← Derivation.PseudoDiffOperator.posPart_add_negPart (cbkpLax D q r),
    ← Derivation.PseudoDiffOperator.posPart_add_negPart (rankOneLax D _ _)]
  have hp : posPart (cbkpLax D q r) = del D := by
    have hsum : posPart (∑ i : Fin m,
        (rankOneOp D (q i) (D (r i)) - rankOneOp D (r i) (D (q i)))) = 0 := by
      rw [posPart_finset_sum D]
      exact Finset.sum_eq_zero fun i _ => by
        rw [posPart_sub, rankOneOp_posPart, rankOneOp_posPart, sub_self]
    rw [cbkpLax_def, posPart_add, posPart_del, hsum, add_zero]
  have hn : negPart (cbkpLax D q r) =
      ∑ i : Fin m, (rankOneOp D (q i) (D (r i)) - rankOneOp D (r i) (D (q i))) := by
    have h := Derivation.PseudoDiffOperator.posPart_add_negPart (cbkpLax D q r)
    rw [hp, cbkpLax_def] at h
    exact add_left_cancel h
  rw [hp, hn, rankOneLax_posPart, rankOneLax_negPart, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, rankOneOp_neg_left D, sub_eq_add_neg,
    Finset.sum_add_distrib]

/-- The differential part `(cbkpLax D q r)_+` is `∂`. -/
@[simp]
theorem cbkpLax_posPart (D : Derivation ℚ A A) {m : ℕ} (q r : Fin m → A) :
    posPart (cbkpLax D q r) = del D := by
  rw [cbkpLax_eq_rankOneLax D q r, rankOneLax_posPart]

/-- The negative part `(cbkpLax D q r)_-` is `∑_{i=1}^m (q_i ∂⁻¹ r_{i,x} - r_i ∂⁻¹ q_{i,x})`. -/
@[simp]
theorem cbkpLax_negPart (D : Derivation ℚ A A) {m : ℕ} (q r : Fin m → A) :
    negPart (cbkpLax D q r) =
      ∑ i : Fin m, (rankOneOp D (q i) (D (r i)) - rankOneOp D (r i) (D (q i))) := by
  have h := Derivation.PseudoDiffOperator.posPart_add_negPart (cbkpLax D q r)
  rw [cbkpLax_posPart, cbkpLax_def] at h
  exact add_left_cancel h

/-- BKP reduction condition `L^* ∂ = -∂ L` (equivalent to `L^* = -∂ L ∂⁻¹`) for the constrained BKP
Lax operator `L = cbkpLax D q r`. -/
theorem cbkpLax_formalAdjoint (D : Derivation ℚ A A) {m : ℕ} (q r : Fin m → A) :
    formalAdjoint (cbkpLax D q r) * del D = -del D * cbkpLax D q r := by
  rw [cbkpLax_def, formalAdjoint_add, formalAdjoint_del, formalAdjoint_finset_sum D, add_mul,
    Finset.sum_mul, mul_add, Finset.mul_sum, neg_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [formalAdjoint_sub, rankOneOp_formalAdjoint, rankOneOp_formalAdjoint, sub_neg_eq_add,
    add_mul, mul_sub]
  simp_rw [neg_mul, rankOneOp_mul_del D, del_mul_rankOneOp D, mul_comm (D (r i)) (q i),
    mul_comm (D (q i)) (r i)]
  abel

/-- Action of `L = ∂ + ∑_{i=1}^m (q_i ∂⁻¹ r_{i,x} - r_i ∂⁻¹ q_{i,x})` on `f : A` with respect to
an anti-derivation operator `intOp : A →ₗ[ℚ] A` (`D ∘ intOp = id`). -/
@[expose] noncomputable def cbkpLaxEval (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    {m : ℕ} (q r : Fin m → A) (f : A) : A :=
  D f + ∑ i : Fin m, (q i * intOp (D (r i) * f) - r i * intOp (D (q i) * f))

/-- Unfolding lemma for `cbkpLaxEval`. -/
theorem cbkpLaxEval_def (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    {m : ℕ} (q r : Fin m → A) (f : A) :
    cbkpLaxEval D intOp q r f =
      D f + ∑ i : Fin m, (q i * intOp (D (r i) * f) - r i * intOp (D (q i) * f)) := rfl

/-- `ℚ`-linearity of `cbkpLaxEval` in its input function. -/
theorem cbkpLaxEval_smul (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    {m : ℕ} (q r : Fin m → A) (c : ℚ) (f : A) :
    cbkpLaxEval D intOp q r (c • f) = c • cbkpLaxEval D intOp q r f := by
  simp only [cbkpLaxEval_def, D.map_smul, map_smul, mul_smul_comm, smul_add, smul_sub,
    Finset.smul_sum]

/-- Action of `L^* = -∂ + ∑_{i=1}^m (-r_{i,x} ∂⁻¹ q_i + q_{i,x} ∂⁻¹ r_i)` on `g : A`. -/
@[expose] noncomputable def cbkpLaxAdjEval (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    {m : ℕ} (q r : Fin m → A) (g : A) : A :=
  -D g + ∑ i : Fin m, (-D (r i) * intOp (q i * g) + D (q i) * intOp (r i * g))

/-- Unfolding lemma for `cbkpLaxAdjEval`. -/
theorem cbkpLaxAdjEval_def (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    {m : ℕ} (q r : Fin m → A) (g : A) :
    cbkpLaxAdjEval D intOp q r g =
      -D g + ∑ i : Fin m, (-D (r i) * intOp (q i * g) + D (q i) * intOp (r i * g)) := rfl

private lemma cbkpLaxAdjEval_add (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    {m : ℕ} (q r : Fin m → A) (g₁ g₂ : A) :
    cbkpLaxAdjEval D intOp q r (g₁ + g₂) =
      cbkpLaxAdjEval D intOp q r g₁ + cbkpLaxAdjEval D intOp q r g₂ := by
  simp only [cbkpLaxAdjEval_def, map_add, mul_add, Finset.sum_add_distrib]
  abel

private lemma cbkpLaxAdjEval_smul (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    {m : ℕ} (q r : Fin m → A) (c : ℚ) (g : A) :
    cbkpLaxAdjEval D intOp q r (c • g) = c • cbkpLaxAdjEval D intOp q r g := by
  simp only [cbkpLaxAdjEval_def, D.map_smul, map_smul, mul_smul_comm, smul_add, smul_neg,
    Finset.smul_sum]

/-- Iterated action `L^n(f)` on `f : A`. -/
@[expose] noncomputable def cbkpLaxIterEval (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    {m : ℕ} (q r : Fin m → A) : ℕ → A → A
  | 0, f => f
  | n + 1, f => cbkpLaxEval D intOp q r (cbkpLaxIterEval D intOp q r n f)

@[simp]
theorem cbkpLaxIterEval_zero (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    {m : ℕ} (q r : Fin m → A) (f : A) :
    cbkpLaxIterEval D intOp q r 0 f = f := rfl

@[simp]
theorem cbkpLaxIterEval_succ (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    {m : ℕ} (q r : Fin m → A) (n : ℕ) (f : A) :
    cbkpLaxIterEval D intOp q r (n + 1) f =
      cbkpLaxEval D intOp q r (cbkpLaxIterEval D intOp q r n f) := rfl

/-- Iterated action `(L^*)^n(g)` on `g : A`. -/
@[expose] noncomputable def cbkpLaxAdjIterEval (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    {m : ℕ} (q r : Fin m → A) : ℕ → A → A
  | 0, g => g
  | n + 1, g => cbkpLaxAdjEval D intOp q r (cbkpLaxAdjIterEval D intOp q r n g)

@[simp]
theorem cbkpLaxAdjIterEval_zero (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    {m : ℕ} (q r : Fin m → A) (g : A) :
    cbkpLaxAdjIterEval D intOp q r 0 g = g := rfl

@[simp]
theorem cbkpLaxAdjIterEval_succ (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    {m : ℕ} (q r : Fin m → A) (n : ℕ) (g : A) :
    cbkpLaxAdjIterEval D intOp q r (n + 1) g =
      cbkpLaxAdjEval D intOp q r (cbkpLaxAdjIterEval D intOp q r n g) := rfl

private lemma cbkpLaxAdjIterEval_succ_right (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    {m : ℕ} (q r : Fin m → A) (n : ℕ) (g : A) :
    cbkpLaxAdjIterEval D intOp q r (n + 1) g =
      cbkpLaxAdjIterEval D intOp q r n (cbkpLaxAdjEval D intOp q r g) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [cbkpLaxAdjIterEval_succ, ih, ← cbkpLaxAdjIterEval_succ]

private lemma cbkpLaxAdjIterEval_add (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    {m : ℕ} (q r : Fin m → A) (n : ℕ) (g₁ g₂ : A) :
    cbkpLaxAdjIterEval D intOp q r n (g₁ + g₂) =
      cbkpLaxAdjIterEval D intOp q r n g₁ + cbkpLaxAdjIterEval D intOp q r n g₂ := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [cbkpLaxAdjIterEval_succ, ih, cbkpLaxAdjEval_add]

private lemma cbkpLaxAdjIterEval_smul (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    {m : ℕ} (q r : Fin m → A) (n : ℕ) (c : ℚ) (g : A) :
    cbkpLaxAdjIterEval D intOp q r n (c • g) = c • cbkpLaxAdjIterEval D intOp q r n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [cbkpLaxAdjIterEval_succ, ih, cbkpLaxAdjEval_smul, ← cbkpLaxAdjIterEval_succ]

/-- Intertwining identity `(L^*)^j(D f) = (-1)^j D(L^j(f))` under boundary conditions on `q, r`. -/
theorem cbkpLaxAdjIterEval_deriv (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    (hintR : ∀ a : A, D (intOp a) = a) {m : ℕ} (q r : Fin m → A)
    (hq_bc : ∀ i : Fin m, ∀ f : A, intOp (D (q i * f)) = q i * f)
    (hr_bc : ∀ i : Fin m, ∀ f : A, intOp (D (r i * f)) = r i * f)
    (j : ℕ) (f : A) :
    cbkpLaxAdjIterEval D intOp q r j (D f) =
      ((-1 : ℚ) ^ j) • D (cbkpLaxIterEval D intOp q r j f) := by
  have hstep : ∀ u : A, cbkpLaxAdjEval D intOp q r (D u) = -D (cbkpLaxEval D intOp q r u) := by
    intro u
    simp only [cbkpLaxAdjEval_def, cbkpLaxEval_def, map_add, map_sum, map_sub,
      Derivation.leibniz, smul_eq_mul, hintR, neg_add, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [intOp_mul_deriv D intOp (hr_bc i u), intOp_mul_deriv D intOp (hq_bc i u)]
    ring
  induction j with
  | zero => simp
  | succ j ih =>
    rw [cbkpLaxAdjIterEval_succ, ih, cbkpLaxAdjEval_smul, hstep, cbkpLaxIterEval_succ, pow_succ,
      mul_neg_one, neg_smul, smul_neg]

/-- Correcting generator `Y_k` for the constrained BKP additional symmetry flows: `Y_k = 0` for
`k < 3`, and
`Y_k = ∑_{i=1}^m ∑_{j=0}^{k-2} (2j - (k-2)) (L^{k-2-j}(q_i) ∂⁻¹ (L^*)^j(r_{i,x}) -
L^{k-2-j}(r_i) ∂⁻¹ (L^*)^j(q_{i,x}))` for `k ≥ 3`. -/
@[expose] noncomputable def cbkpYOperator (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    {m : ℕ} (q r : Fin m → A) (k : ℕ) : D.PseudoDiffOperator :=
  if k < 3 then 0
  else
    ∑ i : Fin m, ∑ j ∈ Finset.range (k - 1),
      ((2 * (j : ℚ) - ((k - 2 : ℕ) : ℚ))) •
        (rankOneOp D (cbkpLaxIterEval D intOp q r (k - 2 - j) (q i))
            (cbkpLaxAdjIterEval D intOp q r j (D (r i))) -
          rankOneOp D (cbkpLaxIterEval D intOp q r (k - 2 - j) (r i))
            (cbkpLaxAdjIterEval D intOp q r j (D (q i))))

/-- Unfolding lemma for `cbkpYOperator`. -/
theorem cbkpYOperator_def (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    {m : ℕ} (q r : Fin m → A) (k : ℕ) :
    cbkpYOperator D intOp q r k =
      if k < 3 then 0
      else
        ∑ i : Fin m, ∑ j ∈ Finset.range (k - 1),
          ((2 * (j : ℚ) - ((k - 2 : ℕ) : ℚ))) •
            (rankOneOp D (cbkpLaxIterEval D intOp q r (k - 2 - j) (q i))
                (cbkpLaxAdjIterEval D intOp q r j (D (r i))) -
              rankOneOp D (cbkpLaxIterEval D intOp q r (k - 2 - j) (r i))
                (cbkpLaxAdjIterEval D intOp q r j (D (q i)))) := rfl

/-- The positive part `(Y_k)_+` vanishes for all `k`. -/
@[simp]
theorem cbkpYOperator_posPart (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    {m : ℕ} (q r : Fin m → A) (k : ℕ) :
    posPart (cbkpYOperator D intOp q r k) = 0 := by
  rw [cbkpYOperator_def]
  split_ifs
  · exact Derivation.PseudoDiffOperator.posPart_zero
  · rw [posPart_finset_sum D]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [posPart_finset_sum D]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [posPart_smul, posPart_sub, rankOneOp_posPart, rankOneOp_posPart, sub_self, smul_zero]

/-- Action `Y_k(f)` on `f : A`. -/
@[expose] noncomputable def cbkpYEval (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    {m : ℕ} (q r : Fin m → A) (k : ℕ) (f : A) : A :=
  if k < 3 then 0
  else
    ∑ i : Fin m, ∑ j ∈ Finset.range (k - 1),
      ((2 * (j : ℚ) - ((k - 2 : ℕ) : ℚ))) •
        (cbkpLaxIterEval D intOp q r (k - 2 - j) (q i) *
            intOp (cbkpLaxAdjIterEval D intOp q r j (D (r i)) * f) -
          cbkpLaxIterEval D intOp q r (k - 2 - j) (r i) *
            intOp (cbkpLaxAdjIterEval D intOp q r j (D (q i)) * f))

/-- Unfolding lemma for `cbkpYEval`. -/
theorem cbkpYEval_def (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    {m : ℕ} (q r : Fin m → A) (k : ℕ) (f : A) :
    cbkpYEval D intOp q r k f =
      if k < 3 then 0
      else
        ∑ i : Fin m, ∑ j ∈ Finset.range (k - 1),
          ((2 * (j : ℚ) - ((k - 2 : ℕ) : ℚ))) •
            (cbkpLaxIterEval D intOp q r (k - 2 - j) (q i) *
                intOp (cbkpLaxAdjIterEval D intOp q r j (D (r i)) * f) -
              cbkpLaxIterEval D intOp q r (k - 2 - j) (r i) *
                intOp (cbkpLaxAdjIterEval D intOp q r j (D (q i)) * f)) := rfl

/-- Action `Y_k^*(g)` on `g : A`. -/
@[expose] noncomputable def cbkpYAdjEval (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    {m : ℕ} (q r : Fin m → A) (k : ℕ) (g : A) : A :=
  if k < 3 then 0
  else
    ∑ i : Fin m, ∑ j ∈ Finset.range (k - 1),
      ((2 * (j : ℚ) - ((k - 2 : ℕ) : ℚ))) •
        (-cbkpLaxAdjIterEval D intOp q r j (D (r i)) *
            intOp (cbkpLaxIterEval D intOp q r (k - 2 - j) (q i) * g) +
          cbkpLaxAdjIterEval D intOp q r j (D (q i)) *
            intOp (cbkpLaxIterEval D intOp q r (k - 2 - j) (r i) * g))

/-- Unfolding lemma for `cbkpYAdjEval`. -/
theorem cbkpYAdjEval_def (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    {m : ℕ} (q r : Fin m → A) (k : ℕ) (g : A) :
    cbkpYAdjEval D intOp q r k g =
      if k < 3 then 0
      else
        ∑ i : Fin m, ∑ j ∈ Finset.range (k - 1),
          ((2 * (j : ℚ) - ((k - 2 : ℕ) : ℚ))) •
            (-cbkpLaxAdjIterEval D intOp q r j (D (r i)) *
                intOp (cbkpLaxIterEval D intOp q r (k - 2 - j) (q i) * g) +
              cbkpLaxAdjIterEval D intOp q r j (D (q i)) *
                intOp (cbkpLaxIterEval D intOp q r (k - 2 - j) (r i) * g)) := rfl

end CBKPLaxAndYOperator

section CBKPLaxLemmas

variable {A : Type u} [CommRing A] [Algebra ℚ A]

private lemma sum_sub_sum_swap {M : Type*} [AddCommGroup M] (m k : ℕ)
    (F G : Fin m → ℕ → Fin m → M) :
    (∑ s : Fin m, ∑ j ∈ Finset.range k, ∑ i : Fin m, F s j i) -
      (∑ s : Fin m, ∑ j ∈ Finset.range k, ∑ i : Fin m, G s j i) =
    ∑ i : Fin m, ∑ s : Fin m, ∑ j ∈ Finset.range k, (F s j i - G s j i) := by
  rw [← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib]
  calc
    ∑ s : Fin m, ∑ j ∈ Finset.range k, ∑ i : Fin m, (F s j i - G s j i)
      = ∑ s : Fin m, ∑ i : Fin m, ∑ j ∈ Finset.range k, (F s j i - G s j i) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ i : Fin m, ∑ s : Fin m, ∑ j ∈ Finset.range k, (F s j i - G s j i) :=
        Finset.sum_comm

private lemma cbkpLax_mul_rankOneOp_negPart (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    (hintR : ∀ a : A, D (intOp a) = a) {m : ℕ} (q r : Fin m → A) (a b : A) :
    negPart (cbkpLax D q r * rankOneOp D a b) =
      rankOneOp D (cbkpLaxEval D intOp q r a) b -
        ∑ i : Fin m,
          (rankOneOp D (q i) (intOp (D (r i) * a) * b) -
            rankOneOp D (r i) (intOp (D (q i) * a) * b)) := by
  let f : Fin m ⊕ Fin m → A := Sum.elim q (fun i => -r i)
  let g : Fin m ⊕ Fin m → A := Sum.elim (fun i => D (r i)) (fun i => D (q i))
  let U : Fin m ⊕ Fin m → A :=
    Sum.elim (fun i => intOp (D (r i) * a)) (fun i => intOp (D (q i) * a))
  have hU : ∀ α : Fin m ⊕ Fin m, D (U α) = g α * a := fun α => by
    cases α with | inl i => exact hintR _ | inr i => exact hintR _
  rw [cbkpLax_eq_rankOneLax D q r]
  have hmain := negPart_rankOneLax_mul_rankOneOp D f g a b U hU
  have hfU : D a + ∑ α : Fin m ⊕ Fin m, f α * U α = cbkpLaxEval D intOp q r a := by
    rw [Fintype.sum_sum_type]
    simp only [f, U, Sum.elim_inl, Sum.elim_inr, neg_mul, cbkpLaxEval_def, sub_eq_add_neg,
      Finset.sum_add_distrib]
  have htail : ∑ α : Fin m ⊕ Fin m, rankOneOp D (f α) (U α * b) =
      ∑ i : Fin m,
        (rankOneOp D (q i) (intOp (D (r i) * a) * b) -
          rankOneOp D (r i) (intOp (D (q i) * a) * b)) := by
    rw [Fintype.sum_sum_type]
    simp only [f, U, Sum.elim_inl, Sum.elim_inr, rankOneOp_neg_left D, sub_eq_add_neg,
      Finset.sum_add_distrib]
  rw [hmain, hfU, htail]

private lemma cbkpLax_pow_negPart_step (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    (hintR : ∀ a : A, D (intOp a) = a) {m : ℕ} (q r : Fin m → A) {k : ℕ}
    (u v u' v' u1 u1' : Fin m → ℕ → A)
    (hu_step : ∀ i : Fin m, ∀ j ∈ Finset.range k, cbkpLaxEval D intOp q r (u i j) = u1 i j)
    (hu'_step : ∀ i : Fin m, ∀ j ∈ Finset.range k, cbkpLaxEval D intOp q r (u' i j) = u1' i j)
    (hu_last : ∀ i : Fin m, u1 i k = q i)
    (hu'_last : ∀ i : Fin m, u1' i k = r i)
    (ih1 : negPart (cbkpLax D q r ^ k) =
      ∑ i : Fin m, ∑ j ∈ Finset.range k,
        (rankOneOp D (u i j) (v i j) - rankOneOp D (u' i j) (v' i j)))
    (ih2 : ∀ g : A,
      evalDiff (formalAdjoint (posPart (cbkpLax D q r ^ k))) g -
        ∑ s : Fin m, ∑ j ∈ Finset.range k,
          (intOp (g * u s j) * v s j - intOp (g * u' s j) * v' s j) =
      cbkpLaxAdjIterEval D intOp q r k g)
    (hv_last : ∀ i : Fin m, v i k = cbkpLaxAdjIterEval D intOp q r k (D (r i)))
    (hv'_last : ∀ i : Fin m, v' i k = cbkpLaxAdjIterEval D intOp q r k (D (q i))) :
    negPart (cbkpLax D q r ^ (k + 1)) =
      ∑ i : Fin m, ∑ j ∈ Finset.range (k + 1),
        (rankOneOp D (u1 i j) (v i j) - rankOneOp D (u1' i j) (v' i j)) := by
  let L := cbkpLax D q r
  have hsplit : L ^ (k + 1) = L * posPart (L ^ k) + L * negPart (L ^ k) := by
    rw [pow_succ', ← mul_add, Derivation.PseudoDiffOperator.posPart_add_negPart]
  have hL_decomp : L = del D + negPart L := by
    have h := Derivation.PseudoDiffOperator.posPart_add_negPart L; rw [cbkpLax_posPart] at h
    exact h.symm
  have hpart1 : negPart (L * posPart (L ^ k)) =
      ∑ i : Fin m,
        (rankOneOp D (q i) (evalDiff (formalAdjoint (posPart (L ^ k))) (D (r i))) -
          rankOneOp D (r i) (evalDiff (formalAdjoint (posPart (L ^ k))) (D (q i)))) := by
    have hLmul : L * posPart (L ^ k) = del D * posPart (L ^ k) + negPart L * posPart (L ^ k) := by
      conv_lhs => arg 1; rw [hL_decomp]
      rw [add_mul]
    rw [hLmul, negPart_add,
      negPart_mul_of_negPart_eq_zero negPart_del (negPart_posPart _), zero_add,
      cbkpLax_negPart, Finset.sum_mul, negPart_finset_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sub_mul, negPart_sub, negPart_rankOneOp_mul_diff D (negPart_posPart (L ^ k)),
      negPart_rankOneOp_mul_diff D (negPart_posPart (L ^ k))]
  have hpart2 : negPart (L * negPart (L ^ k)) =
      (∑ i : Fin m, ∑ j ∈ Finset.range k,
        (rankOneOp D (u1 i j) (v i j) - rankOneOp D (u1' i j) (v' i j))) -
      ∑ i : Fin m,
        (rankOneOp D (q i)
            (∑ s : Fin m, ∑ j ∈ Finset.range k,
              (intOp (D (r i) * u s j) * v s j - intOp (D (r i) * u' s j) * v' s j)) -
          rankOneOp D (r i)
            (∑ s : Fin m, ∑ j ∈ Finset.range k,
              (intOp (D (q i) * u s j) * v s j - intOp (D (q i) * u' s j) * v' s j))) := by
    rw [ih1]
    dsimp only [L]
    rw [Finset.mul_sum, negPart_finset_sum]
    have hterm_ij : ∀ i : Fin m,
        negPart (cbkpLax D q r * ∑ j ∈ Finset.range k,
          (rankOneOp D (u i j) (v i j) - rankOneOp D (u' i j) (v' i j))) =
        ∑ j ∈ Finset.range k,
          ((rankOneOp D (u1 i j) (v i j) -
            ∑ s : Fin m,
              (rankOneOp D (q s) (intOp (D (r s) * u i j) * v i j) -
                rankOneOp D (r s) (intOp (D (q s) * u i j) * v i j))) -
           (rankOneOp D (u1' i j) (v' i j) -
            ∑ s : Fin m,
              (rankOneOp D (q s) (intOp (D (r s) * u' i j) * v' i j) -
                rankOneOp D (r s) (intOp (D (q s) * u' i j) * v' i j)))) := fun i => by
      rw [Finset.mul_sum, negPart_finset_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [mul_sub, negPart_sub, cbkpLax_mul_rankOneOp_negPart D intOp hintR q r,
        cbkpLax_mul_rankOneOp_negPart D intOp hintR q r, hu_step i j hj, hu'_step i j hj]
    rw [Finset.sum_congr rfl fun i _ => hterm_ij i]
    simp only [Finset.sum_sub_distrib]
    have hsw1 := sum_sub_sum_swap m k
      (fun s j i => rankOneOp D (q i) (intOp (D (r i) * u s j) * v s j))
      (fun s j i => rankOneOp D (q i) (intOp (D (r i) * u' s j) * v' s j))
    have hsw2 := sum_sub_sum_swap m k
      (fun s j i => rankOneOp D (r i) (intOp (D (q i) * u s j) * v s j))
      (fun s j i => rankOneOp D (r i) (intOp (D (q i) * u' s j) * v' s j))
    have hsw1' :
        (∑ s : Fin m, ∑ j ∈ Finset.range k, ∑ i : Fin m,
          rankOneOp D (q i) (intOp (D (r i) * u s j) * v s j)) -
        (∑ s : Fin m, ∑ j ∈ Finset.range k, ∑ i : Fin m,
          rankOneOp D (q i) (intOp (D (r i) * u' s j) * v' s j)) =
        ∑ i : Fin m, rankOneOp D (q i)
          (∑ s : Fin m, ∑ j ∈ Finset.range k,
            (intOp (D (r i) * u s j) * v s j - intOp (D (r i) * u' s j) * v' s j)) := by
      rw [hsw1]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← rankOneOp_finset_sum_right D Finset.univ]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← rankOneOp_finset_sum_right D (Finset.range k)]
      exact Finset.sum_congr rfl fun j _ => (rankOneOp_sub_right D _ _ _).symm
    have hsw2' :
        (∑ s : Fin m, ∑ j ∈ Finset.range k, ∑ i : Fin m,
          rankOneOp D (r i) (intOp (D (q i) * u s j) * v s j)) -
        (∑ s : Fin m, ∑ j ∈ Finset.range k, ∑ i : Fin m,
          rankOneOp D (r i) (intOp (D (q i) * u' s j) * v' s j)) =
        ∑ i : Fin m, rankOneOp D (r i)
          (∑ s : Fin m, ∑ j ∈ Finset.range k,
            (intOp (D (q i) * u s j) * v s j - intOp (D (q i) * u' s j) * v' s j)) := by
      rw [hsw2]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← rankOneOp_finset_sum_right D Finset.univ]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← rankOneOp_finset_sum_right D (Finset.range k)]
      exact Finset.sum_congr rfl fun j _ => (rankOneOp_sub_right D _ _ _).symm
    have hrearr :
        (∑ x : Fin m, ∑ x_1 ∈ Finset.range k, rankOneOp D (u1 x x_1) (v x x_1) -
          (∑ x : Fin m, ∑ x_1 ∈ Finset.range k, ∑ x_2 : Fin m,
              rankOneOp D (q x_2) (intOp (D (r x_2) * u x x_1) * v x x_1) -
            ∑ x : Fin m, ∑ x_1 ∈ Finset.range k, ∑ x_2 : Fin m,
              rankOneOp D (r x_2) (intOp (D (q x_2) * u x x_1) * v x x_1))) -
        (∑ x : Fin m, ∑ x_1 ∈ Finset.range k, rankOneOp D (u1' x x_1) (v' x x_1) -
          (∑ x : Fin m, ∑ x_1 ∈ Finset.range k, ∑ x_2 : Fin m,
              rankOneOp D (q x_2) (intOp (D (r x_2) * u' x x_1) * v' x x_1) -
            ∑ x : Fin m, ∑ x_1 ∈ Finset.range k, ∑ x_2 : Fin m,
              rankOneOp D (r x_2) (intOp (D (q x_2) * u' x x_1) * v' x x_1))) =
        (∑ x : Fin m, ∑ x_1 ∈ Finset.range k,
            (rankOneOp D (u1 x x_1) (v x x_1) - rankOneOp D (u1' x x_1) (v' x x_1))) -
          (((∑ x : Fin m, ∑ x_1 ∈ Finset.range k, ∑ x_2 : Fin m,
                rankOneOp D (q x_2) (intOp (D (r x_2) * u x x_1) * v x x_1)) -
              (∑ x : Fin m, ∑ x_1 ∈ Finset.range k, ∑ x_2 : Fin m,
                rankOneOp D (q x_2) (intOp (D (r x_2) * u' x x_1) * v' x x_1))) -
            ((∑ x : Fin m, ∑ x_1 ∈ Finset.range k, ∑ x_2 : Fin m,
                rankOneOp D (r x_2) (intOp (D (q x_2) * u x x_1) * v x x_1)) -
              (∑ x : Fin m, ∑ x_1 ∈ Finset.range k, ∑ x_2 : Fin m,
                rankOneOp D (r x_2) (intOp (D (q x_2) * u' x x_1) * v' x x_1)))) := by
      simp only [Finset.sum_sub_distrib]; abel
    rw [hrearr, hsw1', hsw2']
    simp only [Finset.sum_sub_distrib]
  rw [hsplit, negPart_add, hpart1, hpart2]
  have hlast :
      (∑ i : Fin m,
        (rankOneOp D (q i) (evalDiff (formalAdjoint (posPart (L ^ k))) (D (r i))) -
          rankOneOp D (r i) (evalDiff (formalAdjoint (posPart (L ^ k))) (D (q i))))) -
      (∑ i : Fin m,
        (rankOneOp D (q i)
            (∑ s : Fin m, ∑ j ∈ Finset.range k,
              (intOp (D (r i) * u s j) * v s j - intOp (D (r i) * u' s j) * v' s j)) -
          rankOneOp D (r i)
            (∑ s : Fin m, ∑ j ∈ Finset.range k,
              (intOp (D (q i) * u s j) * v s j - intOp (D (q i) * u' s j) * v' s j)))) =
      ∑ i : Fin m, (rankOneOp D (u1 i k) (v i k) - rankOneOp D (u1' i k) (v' i k)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hr_eq :
        rankOneOp D (q i) (evalDiff (formalAdjoint (posPart (L ^ k))) (D (r i))) -
          rankOneOp D (q i)
            (∑ s : Fin m, ∑ j ∈ Finset.range k,
              (intOp (D (r i) * u s j) * v s j - intOp (D (r i) * u' s j) * v' s j)) =
        rankOneOp D (u1 i k) (v i k) := by
      rw [← rankOneOp_sub_right D, ih2 (D (r i)), hu_last i, hv_last i]
    have hq_eq :
        rankOneOp D (r i) (evalDiff (formalAdjoint (posPart (L ^ k))) (D (q i))) -
          rankOneOp D (r i)
            (∑ s : Fin m, ∑ j ∈ Finset.range k,
              (intOp (D (q i) * u s j) * v s j - intOp (D (q i) * u' s j) * v' s j)) =
        rankOneOp D (u1' i k) (v' i k) := by
      rw [← rankOneOp_sub_right D, ih2 (D (q i)), hu'_last i, hv'_last i]
    calc
      rankOneOp D (q i) (evalDiff (formalAdjoint (posPart (L ^ k))) (D (r i))) -
          rankOneOp D (r i) (evalDiff (formalAdjoint (posPart (L ^ k))) (D (q i))) -
        (rankOneOp D (q i)
            (∑ s : Fin m, ∑ j ∈ Finset.range k,
              (intOp (D (r i) * u s j) * v s j - intOp (D (r i) * u' s j) * v' s j)) -
          rankOneOp D (r i)
            (∑ s : Fin m, ∑ j ∈ Finset.range k,
              (intOp (D (q i) * u s j) * v s j - intOp (D (q i) * u' s j) * v' s j)))
        = (rankOneOp D (q i) (evalDiff (formalAdjoint (posPart (L ^ k))) (D (r i))) -
            rankOneOp D (q i)
              (∑ s : Fin m, ∑ j ∈ Finset.range k,
                (intOp (D (r i) * u s j) * v s j - intOp (D (r i) * u' s j) * v' s j))) -
          (rankOneOp D (r i) (evalDiff (formalAdjoint (posPart (L ^ k))) (D (q i))) -
            rankOneOp D (r i)
              (∑ s : Fin m, ∑ j ∈ Finset.range k,
                (intOp (D (q i) * u s j) * v s j - intOp (D (q i) * u' s j) * v' s j))) := by
          abel
      _ = rankOneOp D (u1 i k) (v i k) - rankOneOp D (u1' i k) (v' i k) := by
          rw [hr_eq, hq_eq]
  simp_rw [Finset.sum_range_succ]
  rw [Finset.sum_add_distrib]
  calc
    ∑ i : Fin m,
        (rankOneOp D (q i) (evalDiff (formalAdjoint (posPart (L ^ k))) (D (r i))) -
          rankOneOp D (r i) (evalDiff (formalAdjoint (posPart (L ^ k))) (D (q i)))) +
      ((∑ i : Fin m, ∑ j ∈ Finset.range k,
          (rankOneOp D (u1 i j) (v i j) - rankOneOp D (u1' i j) (v' i j))) -
        ∑ i : Fin m,
          (rankOneOp D (q i)
              (∑ s : Fin m, ∑ j ∈ Finset.range k,
                (intOp (D (r i) * u s j) * v s j - intOp (D (r i) * u' s j) * v' s j)) -
            rankOneOp D (r i)
              (∑ s : Fin m, ∑ j ∈ Finset.range k,
                (intOp (D (q i) * u s j) * v s j - intOp (D (q i) * u' s j) * v' s j))))
      = (∑ i : Fin m, ∑ j ∈ Finset.range k,
          (rankOneOp D (u1 i j) (v i j) - rankOneOp D (u1' i j) (v' i j))) +
        ((∑ i : Fin m,
            (rankOneOp D (q i) (evalDiff (formalAdjoint (posPart (L ^ k))) (D (r i))) -
              rankOneOp D (r i) (evalDiff (formalAdjoint (posPart (L ^ k))) (D (q i))))) -
          ∑ i : Fin m,
            (rankOneOp D (q i)
                (∑ s : Fin m, ∑ j ∈ Finset.range k,
                  (intOp (D (r i) * u s j) * v s j - intOp (D (r i) * u' s j) * v' s j)) -
              rankOneOp D (r i)
                (∑ s : Fin m, ∑ j ∈ Finset.range k,
                  (intOp (D (q i) * u s j) * v s j - intOp (D (q i) * u' s j) * v' s j)))) := by
        abel
    _ = _ := by rw [hlast]

private lemma cbkpLax_pow_adj_step (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    (hintR : ∀ a : A, D (intOp a) = a)
    (J : Ideal A) (hJ_deriv : ∀ x ∈ J, D x ∈ J) (hJ_int : ∀ x ∈ J, intOp (D x) = x)
    (hJ_intOp : ∀ x ∈ J, intOp x ∈ J)
    {m : ℕ} (q r : Fin m → A) (hqJ : ∀ i : Fin m, q i ∈ J) (hrJ : ∀ i : Fin m, r i ∈ J)
    {k : ℕ}
    (ih1 : negPart (cbkpLax D q r ^ k) =
      ∑ i : Fin m, ∑ j ∈ Finset.range k,
        (rankOneOp D (cbkpLaxIterEval D intOp q r (k - 1 - j) (q i))
            (cbkpLaxAdjIterEval D intOp q r j (D (r i))) -
          rankOneOp D (cbkpLaxIterEval D intOp q r (k - 1 - j) (r i))
            (cbkpLaxAdjIterEval D intOp q r j (D (q i)))))
    (ih2 : ∀ g : A,
      evalDiff (formalAdjoint (posPart (cbkpLax D q r ^ k))) g -
        ∑ s : Fin m, ∑ j ∈ Finset.range k,
          (intOp (g * cbkpLaxIterEval D intOp q r (k - 1 - j) (q s)) *
              cbkpLaxAdjIterEval D intOp q r j (D (r s)) -
            intOp (g * cbkpLaxIterEval D intOp q r (k - 1 - j) (r s)) *
              cbkpLaxAdjIterEval D intOp q r j (D (q s))) =
      cbkpLaxAdjIterEval D intOp q r k g) (g : A) :
    evalDiff (formalAdjoint (posPart (cbkpLax D q r ^ (k + 1)))) g -
      ∑ s : Fin m, ∑ j ∈ Finset.range (k + 1),
        (intOp (g * cbkpLaxIterEval D intOp q r (k + 1 - 1 - j) (q s)) *
            cbkpLaxAdjIterEval D intOp q r j (D (r s)) -
          intOp (g * cbkpLaxIterEval D intOp q r (k + 1 - 1 - j) (r s)) *
            cbkpLaxAdjIterEval D intOp q r j (D (q s))) =
    cbkpLaxAdjIterEval D intOp q r (k + 1) g := by
  let L := cbkpLax D q r
  let a : ℕ → Fin m → ℕ → A := fun n i j => cbkpLaxIterEval D intOp q r (n - 1 - j) (q i)
  let b : Fin m → ℕ → A := fun i j => cbkpLaxAdjIterEval D intOp q r j (D (r i))
  let a' : ℕ → Fin m → ℕ → A := fun n i j => cbkpLaxIterEval D intOp q r (n - 1 - j) (r i)
  let b' : Fin m → ℕ → A := fun i j => cbkpLaxAdjIterEval D intOp q r j (D (q i))
  have hIter_J : ∀ (s : ℕ) (x : A), x ∈ J → cbkpLaxIterEval D intOp q r s x ∈ J := fun s x hx => by
    induction s with
    | zero => exact hx
    | succ s ih =>
      rw [cbkpLaxIterEval_succ, cbkpLaxEval_def]
      exact J.add_mem (hJ_deriv _ ih) (J.sum_mem fun i _ =>
        J.sub_mem (J.mul_mem_right _ (hqJ i)) (J.mul_mem_right _ (hrJ i)))
  have hsplit : L ^ (k + 1) = L * posPart (L ^ k) + L * negPart (L ^ k) := by
    rw [pow_succ', ← mul_add, Derivation.PseudoDiffOperator.posPart_add_negPart]
  have hL_decomp : L = del D + negPart L := by
    have h := Derivation.PseudoDiffOperator.posPart_add_negPart L; rw [cbkpLax_posPart] at h
    exact h.symm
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
    rw [hdel_pos, posPart_del_mul_negPart D (L ^ k),
      posPart_mul_of_posPart_eq_zero (posPart_negPart _) (posPart_negPart _), add_zero]
  let K := formalAdjoint (posPart (L ^ k))
  have hK_neg : negPart K = 0 := by
    rw [← formalAdjoint_negPart, negPart_posPart, formalAdjoint_zero]
  have hadj_pos : formalAdjoint (posPart (L ^ (k + 1))) =
      K * (-del D) + formalAdjoint (posPart (negPart L * posPart (L ^ k))) +
        ofCoeff D ((negPart (L ^ k)).coeff (-1)) := by
    rw [hpos_split, formalAdjoint_add, formalAdjoint_add, formalAdjoint_mul,
      formalAdjoint_del, formalAdjoint_ofCoeff]
  have hmid_adj : formalAdjoint (posPart (negPart L * posPart (L ^ k))) =
      ∑ i : Fin m,
        (posPart (K * rankOneOp D (-D (r i)) (q i)) +
          posPart (K * rankOneOp D (D (q i)) (r i))) := by
    rw [formalAdjoint_posPart, formalAdjoint_mul, cbkpLax_negPart, formalAdjoint_finset_sum D,
      Finset.mul_sum, posPart_finset_sum D]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [formalAdjoint_sub, rankOneOp_formalAdjoint, rankOneOp_formalAdjoint, sub_neg_eq_add,
      ← rankOneOp_neg_left D, mul_add, posPart_add]
  have hneg_ndel : negPart (-del D) = 0 := by
    rw [Derivation.PseudoDiffOperator.negPart_neg, negPart_del, neg_zero]
  rw [hadj_pos, hmid_adj, evalDiff_add, evalDiff_add, evalDiff_mul hK_neg hneg_ndel,
    evalDiff_neg, evalDiff_del, evalDiff_ofCoeff, evalDiff_finset_sum D]
  simp_rw [evalDiff_add]
  have hmid_eval : ∀ i : Fin m,
      evalDiff (posPart (K * rankOneOp D (-D (r i)) (q i))) g +
        evalDiff (posPart (K * rankOneOp D (D (q i)) (r i))) g =
      (-evalDiff K (D (r i) * intOp (q i * g)) + evalDiff K (D (r i)) * intOp (q i * g)) +
        (evalDiff K (D (q i) * intOp (r i * g)) - evalDiff K (D (q i)) * intOp (r i * g)) := by
    intro i
    have h1 := evalDiff_posPart_mul_rankOneOp D intOp hintR hK_neg (-D (r i)) (q i) g
    have h2 := evalDiff_posPart_mul_rankOneOp D intOp hintR hK_neg (D (q i)) (r i) g
    rw [neg_mul, evalDiff_map_neg D, evalDiff_map_neg D] at h1
    linear_combination h1 + h2
  simp_rw [hmid_eval]
  have hcoeff_neg1 : (negPart (L ^ k)).coeff (-1) =
      ∑ s : Fin m, ∑ j ∈ Finset.range k, (a k s j * b s j - a' k s j * b' s j) := by
    rw [ih1, coeff_finset_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [coeff_finset_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [coeff_sub, coeff_rankOneOp_neg_one D, coeff_rankOneOp_neg_one D]
  have hK_Dg : evalDiff K (-D g) =
      -cbkpLaxAdjIterEval D intOp q r k (D g) -
        ∑ s : Fin m, ∑ j ∈ Finset.range k,
          (intOp (D g * a k s j) * b s j - intOp (D g * a' k s j) * b' s j) := by
    have h := ih2 (D g); rw [evalDiff_map_neg D]; linear_combination -h
  have hibp_sum :
      (negPart (L ^ k)).coeff (-1) * g -
        ∑ s : Fin m, ∑ j ∈ Finset.range k,
          (intOp (D g * a k s j) * b s j - intOp (D g * a' k s j) * b' s j) =
      ∑ s : Fin m, ∑ j ∈ Finset.range k,
        (intOp (g * D (a k s j)) * b s j - intOp (g * D (a' k s j)) * b' s j) := by
    rw [hcoeff_neg1, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [intOp_mul_deriv D intOp (hJ_int _ (J.mul_mem_left g (hIter_J _ _ (hqJ s)))),
      intOp_mul_deriv D intOp (hJ_int _ (J.mul_mem_left g (hIter_J _ _ (hrJ s))))]
    ring
  have hnested_id : ∀ (u v : A), u ∈ J →
      intOp (u * intOp v) = intOp u * intOp v - intOp (intOp u * v) := fun u v hu => by
    have hleib : D (intOp u * intOp v) = u * intOp v + intOp u * v := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hintR, hintR, mul_comm (intOp v),
        add_comm]
    exact eq_sub_of_add_eq
      (by rw [← map_add, ← hleib, hJ_int _ (J.mul_mem_right _ (hJ_intOp u hu))])
  have hnested_sum : ∀ (w : A) (hw : w ∈ J) (h_fac : A),
      (∑ s : Fin m, ∑ j ∈ Finset.range k,
        (intOp (g * (w * intOp (h_fac * a k s j))) * b s j -
          intOp (g * (w * intOp (h_fac * a' k s j))) * b' s j)) =
      intOp (w * g) * (evalDiff K h_fac - cbkpLaxAdjIterEval D intOp q r k h_fac) -
      (evalDiff K (h_fac * intOp (w * g)) -
        cbkpLaxAdjIterEval D intOp q r k (h_fac * intOp (w * g))) := by
    intro w hw h_fac
    have hrew : ∀ x : A,
        intOp (g * (w * intOp (h_fac * x))) =
          intOp (w * g) * intOp (h_fac * x) - intOp ((h_fac * intOp (w * g)) * x) := fun x => by
      rw [← mul_assoc, hnested_id (g * w) (h_fac * x) (J.mul_mem_left g hw), mul_comm g w,
        mul_left_comm (intOp (w * g)) h_fac x, ← mul_assoc]
    have hrew' : ∀ (s : Fin m) (j : ℕ),
        (intOp (w * g) * intOp (h_fac * a k s j) -
          intOp ((h_fac * intOp (w * g)) * a k s j)) * b s j -
        (intOp (w * g) * intOp (h_fac * a' k s j) -
          intOp ((h_fac * intOp (w * g)) * a' k s j)) * b' s j =
        intOp (w * g) * (intOp (h_fac * a k s j) * b s j -
          intOp (h_fac * a' k s j) * b' s j) -
        (intOp ((h_fac * intOp (w * g)) * a k s j) * b s j -
          intOp ((h_fac * intOp (w * g)) * a' k s j) * b' s j) := fun _ _ => by ring
    have hsub_ih : ∀ u : A,
        (∑ s : Fin m, ∑ j ∈ Finset.range k,
          (intOp (u * a k s j) * b s j - intOp (u * a' k s j) * b' s j)) =
        evalDiff K u - cbkpLaxAdjIterEval D intOp q r k u := fun u => by
      rw [← ih2 u]; ring
    simp_rw [hrew, hrew']
    have hsplit1 : (∑ s : Fin m, ∑ j ∈ Finset.range k,
        (intOp (w * g) * (intOp (h_fac * a k s j) * b s j - intOp (h_fac * a' k s j) * b' s j) -
          (intOp ((h_fac * intOp (w * g)) * a k s j) * b s j -
            intOp ((h_fac * intOp (w * g)) * a' k s j) * b' s j))) =
        (∑ s : Fin m, ∑ j ∈ Finset.range k,
          intOp (w * g) * (intOp (h_fac * a k s j) * b s j - intOp (h_fac * a' k s j) * b' s j)) -
        (∑ s : Fin m, ∑ j ∈ Finset.range k,
          (intOp ((h_fac * intOp (w * g)) * a k s j) * b s j -
            intOp ((h_fac * intOp (w * g)) * a' k s j) * b' s j)) := by
      simp only [Finset.sum_sub_distrib]
    rw [hsplit1]
    simp_rw [← Finset.mul_sum]
    rw [hsub_ih h_fac, hsub_ih (h_fac * intOp (w * g))]
  have hsplit_a :
      (∑ s : Fin m, ∑ j ∈ Finset.range k,
        (intOp (g * a (k + 1) s j) * b s j - intOp (g * a' (k + 1) s j) * b' s j)) =
      (∑ s : Fin m, ∑ j ∈ Finset.range k,
        (intOp (g * D (a k s j)) * b s j - intOp (g * D (a' k s j)) * b' s j)) +
      ∑ i : Fin m,
        (intOp (q i * g) *
          (evalDiff K (D (r i)) - cbkpLaxAdjIterEval D intOp q r k (D (r i))) -
          (evalDiff K (D (r i) * intOp (q i * g)) -
            cbkpLaxAdjIterEval D intOp q r k (D (r i) * intOp (q i * g)))) -
      ∑ i : Fin m,
        (intOp (r i * g) *
          (evalDiff K (D (q i)) - cbkpLaxAdjIterEval D intOp q r k (D (q i))) -
          (evalDiff K (D (q i) * intOp (r i * g)) -
            cbkpLaxAdjIterEval D intOp q r k (D (q i) * intOp (r i * g)))) := by
    simp_rw [← hnested_sum (q _) (hqJ _) (D (r _)), ← hnested_sum (r _) (hrJ _) (D (q _))]
    have hterm : ∀ (s : Fin m) (j : ℕ), j ∈ Finset.range k →
        intOp (g * a (k + 1) s j) * b s j - intOp (g * a' (k + 1) s j) * b' s j =
        (intOp (g * D (a k s j)) * b s j - intOp (g * D (a' k s j)) * b' s j) +
          ∑ i : Fin m,
            ((intOp (g * (q i * intOp (D (r i) * a k s j))) * b s j -
                intOp (g * (q i * intOp (D (r i) * a' k s j))) * b' s j) -
              (intOp (g * (r i * intOp (D (q i) * a k s j))) * b s j -
                intOp (g * (r i * intOp (D (q i) * a' k s j))) * b' s j)) := by
      intro s j hj
      have hj_lt : j < k := Finset.mem_range.mp hj
      have hidx : k + 1 - 1 - j = (k - 1 - j) + 1 := by omega
      have ha1 : a (k + 1) s j = cbkpLaxEval D intOp q r (a k s j) := by
        simp only [a, hidx, cbkpLaxIterEval_succ]
      have ha'1 : a' (k + 1) s j = cbkpLaxEval D intOp q r (a' k s j) := by
        simp only [a', hidx, cbkpLaxIterEval_succ]
      rw [ha1, ha'1, cbkpLaxEval_def, cbkpLaxEval_def]
      simp only [mul_add, mul_sub, map_add, map_sub, map_sum, Finset.mul_sum, add_mul,
        sub_mul, Finset.sum_mul, Finset.sum_sub_distrib]
      abel
    calc
      (∑ s : Fin m, ∑ j ∈ Finset.range k,
        (intOp (g * a (k + 1) s j) * b s j - intOp (g * a' (k + 1) s j) * b' s j))
        = ∑ s : Fin m, ∑ j ∈ Finset.range k,
            ((intOp (g * D (a k s j)) * b s j - intOp (g * D (a' k s j)) * b' s j) +
              ∑ i : Fin m,
                ((intOp (g * (q i * intOp (D (r i) * a k s j))) * b s j -
                    intOp (g * (q i * intOp (D (r i) * a' k s j))) * b' s j) -
                  (intOp (g * (r i * intOp (D (q i) * a k s j))) * b s j -
                    intOp (g * (r i * intOp (D (q i) * a' k s j))) * b' s j))) :=
          Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun j hj => hterm s j hj
      _ = _ := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
          have h1 := sum_sub_sum_swap m k
            (fun s j i => intOp (g * (q i * intOp (D (r i) * a k s j))) * b s j)
            (fun s j i => intOp (g * (q i * intOp (D (r i) * a' k s j))) * b' s j)
          have h2 := sum_sub_sum_swap m k
            (fun s j i => intOp (g * (r i * intOp (D (q i) * a k s j))) * b s j)
            (fun s j i => intOp (g * (r i * intOp (D (q i) * a' k s j))) * b' s j)
          simp only [Finset.sum_sub_distrib] at h1 h2
          linear_combination h1 - h2
  have hlast_k : ∀ s : Fin m,
      intOp (g * a (k + 1) s k) * b s k - intOp (g * a' (k + 1) s k) * b' s k =
      intOp (q s * g) * cbkpLaxAdjIterEval D intOp q r k (D (r s)) -
        intOp (r s * g) * cbkpLaxAdjIterEval D intOp q r k (D (q s)) := fun s => by
    simp [a, b, a', b', mul_comm g]
  simp_rw [Finset.sum_range_succ, Finset.sum_add_distrib]
  rw [hsplit_a, hK_Dg]
  have hlast_sum :
      (∑ s : Fin m,
        (intOp (g * a (k + 1) s k) * b s k - intOp (g * a' (k + 1) s k) * b' s k)) =
      ∑ s : Fin m,
        (intOp (q s * g) * cbkpLaxAdjIterEval D intOp q r k (D (r s)) -
          intOp (r s * g) * cbkpLaxAdjIterEval D intOp q r k (D (q s))) :=
    Finset.sum_congr rfl fun s _ => hlast_k s
  rw [hlast_sum]
  have hlin_k :
      -cbkpLaxAdjIterEval D intOp q r k (D g) +
        ∑ i : Fin m,
          (-cbkpLaxAdjIterEval D intOp q r k (D (r i) * intOp (q i * g)) +
            cbkpLaxAdjIterEval D intOp q r k (D (q i) * intOp (r i * g))) =
      cbkpLaxAdjIterEval D intOp q r k
        (-D g + ∑ i : Fin m, (-D (r i) * intOp (q i * g) + D (q i) * intOp (r i * g))) := by
    have hneg_dg : -cbkpLaxAdjIterEval D intOp q r k (D g) =
        cbkpLaxAdjIterEval D intOp q r k (-D g) := by
      have h := cbkpLaxAdjIterEval_smul D intOp q r k (-1 : ℚ) (D g)
      simpa only [neg_one_smul] using h.symm
    have hsum_k :
        (∑ i : Fin m,
          (-cbkpLaxAdjIterEval D intOp q r k (D (r i) * intOp (q i * g)) +
            cbkpLaxAdjIterEval D intOp q r k (D (q i) * intOp (r i * g)))) =
        cbkpLaxAdjIterEval D intOp q r k
          (∑ i : Fin m, (-D (r i) * intOp (q i * g) + D (q i) * intOp (r i * g))) := by
      induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
      | empty =>
        have h0 := cbkpLaxAdjIterEval_smul D intOp q r k (0 : ℚ) (0 : A)
        simpa only [Finset.sum_empty, zero_smul] using h0.symm
      | @insert x s hx ih_s =>
        rw [Finset.sum_insert hx, Finset.sum_insert hx, ih_s, cbkpLaxAdjIterEval_add]
        congr 1
        have hneg_x : -cbkpLaxAdjIterEval D intOp q r k (D (r x) * intOp (q x * g)) =
            cbkpLaxAdjIterEval D intOp q r k (-D (r x) * intOp (q x * g)) := by
          have h := cbkpLaxAdjIterEval_smul D intOp q r k (-1 : ℚ) (D (r x) * intOp (q x * g))
          simpa only [neg_one_smul, neg_mul] using h.symm
        rw [hneg_x, cbkpLaxAdjIterEval_add]
    rw [hneg_dg, hsum_k, cbkpLaxAdjIterEval_add]
  have hsum_i :
      (∑ i : Fin m,
        ((-evalDiff K (D (r i) * intOp (q i * g)) + evalDiff K (D (r i)) * intOp (q i * g)) +
          (evalDiff K (D (q i) * intOp (r i * g)) - evalDiff K (D (q i)) * intOp (r i * g)))) -
      (∑ i : Fin m,
        (intOp (q i * g) *
          (evalDiff K (D (r i)) - cbkpLaxAdjIterEval D intOp q r k (D (r i))) -
          (evalDiff K (D (r i) * intOp (q i * g)) -
            cbkpLaxAdjIterEval D intOp q r k (D (r i) * intOp (q i * g))))) +
      (∑ i : Fin m,
        (intOp (r i * g) *
          (evalDiff K (D (q i)) - cbkpLaxAdjIterEval D intOp q r k (D (q i))) -
          (evalDiff K (D (q i) * intOp (r i * g)) -
            cbkpLaxAdjIterEval D intOp q r k (D (q i) * intOp (r i * g))))) -
      (∑ s : Fin m,
        (intOp (q s * g) * cbkpLaxAdjIterEval D intOp q r k (D (r s)) -
          intOp (r s * g) * cbkpLaxAdjIterEval D intOp q r k (D (q s)))) =
      ∑ i : Fin m,
        (-cbkpLaxAdjIterEval D intOp q r k (D (r i) * intOp (q i * g)) +
          cbkpLaxAdjIterEval D intOp q r k (D (q i) * intOp (r i * g))) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_; ring
  have hgoal :
      (-cbkpLaxAdjIterEval D intOp q r k (D g) -
          ∑ s : Fin m, ∑ j ∈ Finset.range k,
            (intOp (D g * a k s j) * b s j - intOp (D g * a' k s j) * b' s j)) +
        (∑ i : Fin m,
          ((-evalDiff K (D (r i) * intOp (q i * g)) + evalDiff K (D (r i)) * intOp (q i * g)) +
            (evalDiff K (D (q i) * intOp (r i * g)) - evalDiff K (D (q i)) * intOp (r i * g)))) +
        (negPart (L ^ k)).coeff (-1) * g -
      ((∑ s : Fin m, ∑ j ∈ Finset.range k,
          (intOp (g * D (a k s j)) * b s j - intOp (g * D (a' k s j)) * b' s j)) +
        ∑ i : Fin m,
          (intOp (q i * g) *
            (evalDiff K (D (r i)) - cbkpLaxAdjIterEval D intOp q r k (D (r i))) -
            (evalDiff K (D (r i) * intOp (q i * g)) -
              cbkpLaxAdjIterEval D intOp q r k (D (r i) * intOp (q i * g)))) -
        ∑ i : Fin m,
          (intOp (r i * g) *
            (evalDiff K (D (q i)) - cbkpLaxAdjIterEval D intOp q r k (D (q i))) -
            (evalDiff K (D (q i) * intOp (r i * g)) -
              cbkpLaxAdjIterEval D intOp q r k (D (q i) * intOp (r i * g)))) +
        ∑ s : Fin m,
          (intOp (q s * g) * cbkpLaxAdjIterEval D intOp q r k (D (r s)) -
            intOp (r s * g) * cbkpLaxAdjIterEval D intOp q r k (D (q s)))) =
      cbkpLaxAdjIterEval D intOp q r k
        (-D g + ∑ i : Fin m, (-D (r i) * intOp (q i * g) + D (q i) * intOp (r i * g))) := by
    linear_combination hibp_sum + hsum_i + hlin_k
  conv_lhs at hgoal => arg 1; arg 1; arg 2; simp only [Finset.sum_add_distrib]
  rw [hgoal, ← cbkpLaxAdjEval_def, ← cbkpLaxAdjIterEval_succ_right]

/-- Negative-part power expansion for `L = cbkpLax D q r` and `k ≥ 1`:
`(L^k)_- = ∑_{i=1}^m ∑_{j=0}^{k-1} (L^{k-1-j}(q_i) ∂⁻¹ (L^*)^j(r_{i,x}) -
L^{k-1-j}(r_i) ∂⁻¹ (L^*)^j(q_{i,x}))`. -/
theorem cbkpLax_pow_negPart (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    (hintR : ∀ a : A, D (intOp a) = a)
    (J : Ideal A) (hJ_deriv : ∀ x ∈ J, D x ∈ J) (hJ_int : ∀ x ∈ J, intOp (D x) = x)
    (hJ_intOp : ∀ x ∈ J, intOp x ∈ J)
    {m : ℕ} (q r : Fin m → A) (hqJ : ∀ i : Fin m, q i ∈ J) (hrJ : ∀ i : Fin m, r i ∈ J)
    {k : ℕ} (hk : 1 ≤ k) :
    negPart (cbkpLax D q r ^ k) =
      ∑ i : Fin m, ∑ j ∈ Finset.range k,
        (rankOneOp D (cbkpLaxIterEval D intOp q r (k - 1 - j) (q i))
            (cbkpLaxAdjIterEval D intOp q r j (D (r i))) -
          rankOneOp D (cbkpLaxIterEval D intOp q r (k - 1 - j) (r i))
            (cbkpLaxAdjIterEval D intOp q r j (D (q i)))) := by
  suffices hboth :
      (negPart (cbkpLax D q r ^ k) =
        ∑ i : Fin m, ∑ j ∈ Finset.range k,
          (rankOneOp D (cbkpLaxIterEval D intOp q r (k - 1 - j) (q i))
              (cbkpLaxAdjIterEval D intOp q r j (D (r i))) -
            rankOneOp D (cbkpLaxIterEval D intOp q r (k - 1 - j) (r i))
              (cbkpLaxAdjIterEval D intOp q r j (D (q i))))) ∧
      (∀ g : A,
        evalDiff (formalAdjoint (posPart (cbkpLax D q r ^ k))) g -
          ∑ s : Fin m, ∑ j ∈ Finset.range k,
            (intOp (g * cbkpLaxIterEval D intOp q r (k - 1 - j) (q s)) *
                cbkpLaxAdjIterEval D intOp q r j (D (r s)) -
              intOp (g * cbkpLaxIterEval D intOp q r (k - 1 - j) (r s)) *
                cbkpLaxAdjIterEval D intOp q r j (D (q s))) =
        cbkpLaxAdjIterEval D intOp q r k g) from hboth.1
  induction k, hk using Nat.le_induction with
  | base =>
    refine ⟨by simp [cbkpLax_negPart], fun g => ?_⟩
    have hpos1 : posPart (cbkpLax D q r ^ 1) = del D := by simp
    rw [hpos1, formalAdjoint_del, evalDiff_neg, evalDiff_del]
    simp only [Finset.range_one, Finset.sum_singleton, Nat.sub_self, cbkpLaxIterEval_zero,
      cbkpLaxAdjIterEval_zero, cbkpLaxAdjIterEval_succ, cbkpLaxAdjEval_def]
    have hcomm : ∀ i : Fin m, intOp (g * q i) * D (r i) - intOp (g * r i) * D (q i) =
        -(-D (r i) * intOp (q i * g) + D (q i) * intOp (r i * g)) := fun i => by
      rw [mul_comm (q i) g, mul_comm (r i) g]; ring
    simp_rw [hcomm, Finset.sum_neg_distrib]; abel
  | succ k _ ih =>
    refine ⟨cbkpLax_pow_negPart_step D intOp hintR q r
      (fun i j => cbkpLaxIterEval D intOp q r (k - 1 - j) (q i))
      (fun i j => cbkpLaxAdjIterEval D intOp q r j (D (r i)))
      (fun i j => cbkpLaxIterEval D intOp q r (k - 1 - j) (r i))
      (fun i j => cbkpLaxAdjIterEval D intOp q r j (D (q i)))
      (fun i j => cbkpLaxIterEval D intOp q r (k + 1 - 1 - j) (q i))
      (fun i j => cbkpLaxIterEval D intOp q r (k + 1 - 1 - j) (r i))
      (fun i j hj => by
        have hlt := Finset.mem_range.mp hj
        rw [show k + 1 - 1 - j = (k - 1 - j) + 1 by omega, cbkpLaxIterEval_succ])
      (fun i j hj => by
        have hlt := Finset.mem_range.mp hj
        rw [show k + 1 - 1 - j = (k - 1 - j) + 1 by omega, cbkpLaxIterEval_succ])
      (fun i => by simp) (fun i => by simp) ih.1 ih.2 (fun _ => rfl) (fun _ => rfl),
      cbkpLax_pow_adj_step D intOp hintR J hJ_deriv hJ_int hJ_intOp q r hqJ hrJ ih.1 ih.2⟩

/-- Under the BKP reduction `L^* ∂ = -∂ L` and `(A_k)_-^* ∂ = -∂ (A_k)_-`, preserving the BKP
reduction along `δstar L = [-(A_k)_- + Y_k, L]` forces
`L^* (Y_k^* ∂ + ∂ Y_k) + (Y_k^* ∂ + ∂ Y_k) L = 0`. (Deducing `Y_k^* ∂ = -∂ Y_k` from this
identity alone fails in general due to nonzero negative-order operators in the commutant of `L`;
sufficiency holds under `Y_k^* ∂ = -∂ Y_k` via
`cbkpYOperator_flow_preserves_reduction_of_bkpAdjoint`.) -/
theorem cbkpYOperator_constraint_of_flow
    {D : Derivation ℚ A A}
    {δstar : TauCeti.BimoduleDerivation ℚ D.PseudoDiffOperator D.PseudoDiffOperator}
    {L Ak Yk : D.PseudoDiffOperator}
    (hL : formalAdjoint L * del D = -del D * L)
    (hAk_neg : formalAdjoint (negPart Ak) * del D = -del D * negPart Ak)
    (hLstar : δstar L = (-negPart Ak + Yk) * L - L * (-negPart Ak + Yk))
    (hδ_adj : δstar (formalAdjoint L) = formalAdjoint (δstar L))
    (hδL_adj : δstar (formalAdjoint L) * del D = -del D * δstar L) :
    formalAdjoint L * (formalAdjoint Yk * del D + del D * Yk) +
      (formalAdjoint Yk * del D + del D * Yk) * L = 0 := by
  let Gk := -negPart Ak + Yk
  let Ck := formalAdjoint Yk * del D + del D * Yk
  have hGk_del : formalAdjoint Gk * del D = Ck - del D * Gk := by
    dsimp only [Gk, Ck]
    rw [formalAdjoint_add, formalAdjoint_neg, add_mul, neg_mul, hAk_neg]
    noncomm_ring
  have hLstar' : δstar L = Gk * L - L * Gk := hLstar
  have hLstar_adj : formalAdjoint (δstar L) = formalAdjoint L * formalAdjoint Gk -
      formalAdjoint Gk * formalAdjoint L := by
    rw [hLstar', formalAdjoint_sub, formalAdjoint_mul, formalAdjoint_mul]
  have hclean : δstar (formalAdjoint L) * del D =
      (formalAdjoint L * Ck + Ck * L) - del D * δstar L := by
    rw [hδ_adj, hLstar_adj, hLstar', sub_mul, mul_assoc (formalAdjoint L), hGk_del,
      mul_assoc (formalAdjoint Gk), hL, neg_mul, mul_neg, ← mul_assoc (formalAdjoint Gk), hGk_del,
      mul_sub, sub_mul, ← mul_assoc (formalAdjoint L) (del D) Gk, hL]
    noncomm_ring
  rw [hδL_adj] at hclean
  have hsub : -del D * δstar L - (formalAdjoint L * Ck + Ck * L - del D * δstar L) = 0 :=
    sub_eq_zero.mpr hclean
  have hneg : -(formalAdjoint L * Ck + Ck * L) = 0 := by
    calc
      -(formalAdjoint L * Ck + Ck * L)
        = -del D * δstar L - (formalAdjoint L * Ck + Ck * L - del D * δstar L) := by
          simp only [neg_mul]; abel
      _ = 0 := hsub
  exact neg_eq_zero.mp hneg

/-- Sufficiency converse for BKP reduction preservation: if `L^* ∂ = -∂ L`,
`(A_k)_-^* ∂ = -∂ (A_k)_-`, and `Y_k^* ∂ = -∂ Y_k`, then the additional flow
`δstar L = [-(A_k)_- + Y_k, L]` preserves the BKP reduction `(δstar L^*) ∂ = -∂ (δstar L)`. -/
theorem cbkpYOperator_flow_preserves_reduction_of_bkpAdjoint
    {D : Derivation ℚ A A}
    {δstar : TauCeti.BimoduleDerivation ℚ D.PseudoDiffOperator D.PseudoDiffOperator}
    {L Ak Yk : D.PseudoDiffOperator}
    (hL : formalAdjoint L * del D = -del D * L)
    (hAk_neg : formalAdjoint (negPart Ak) * del D = -del D * negPart Ak)
    (hYk : formalAdjoint Yk * del D = -del D * Yk)
    (hLstar : δstar L = (-negPart Ak + Yk) * L - L * (-negPart Ak + Yk))
    (hδ_adj : δstar (formalAdjoint L) = formalAdjoint (δstar L)) :
    δstar (formalAdjoint L) * del D = -del D * δstar L := by
  let Gk := -negPart Ak + Yk
  have hGk_del : formalAdjoint Gk * del D = -del D * Gk := by
    dsimp only [Gk]
    rw [formalAdjoint_add, formalAdjoint_neg, add_mul, neg_mul, hAk_neg, hYk]
    noncomm_ring
  have hLstar' : δstar L = Gk * L - L * Gk := hLstar
  rw [hδ_adj, hLstar', formalAdjoint_sub, formalAdjoint_mul, formalAdjoint_mul, sub_mul,
    mul_assoc (formalAdjoint L), hGk_del, mul_assoc (formalAdjoint Gk), hL]
  simp only [neg_mul, mul_neg, ← mul_assoc, hL, hGk_del]
  noncomm_ring

private lemma cbkp_reflect_sum {R : Type*} {M : Type*} [AddCommGroup M] [Module ℚ M]
    (P P' : ℕ → R) {k : ℕ} (hk : Odd k) (hk3 : 3 ≤ k)
    (F : R → R → R → R → M) (hF_skew : ∀ a a' b b', F b b' a a' = -F a a' b b') :
    (∑ j ∈ Finset.range (k - 1),
      ((2 * (j : ℚ) - ((k - 2 : ℕ) : ℚ)) * (-1 : ℚ) ^ j) •
        F (P (k - 2 - j)) (P' (k - 2 - j)) (P j) (P' j)) = 0 := by
  have hk2_odd : Odd (k - 2) := by obtain ⟨t, rfl⟩ := hk; exact ⟨t - 1, by omega⟩
  have hk2_neg : (-1 : ℚ) ^ (k - 2) = -1 := hk2_odd.neg_one_pow
  set S := ∑ j ∈ Finset.range (k - 1),
    ((2 * (j : ℚ) - ((k - 2 : ℕ) : ℚ)) * (-1 : ℚ) ^ j) •
      F (P (k - 2 - j)) (P' (k - 2 - j)) (P j) (P' j)
  have hneg_self : S = -S := by
    dsimp only [S]
    conv_lhs => rw [← Finset.sum_range_reflect _ (k - 1)]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_lt : j < k - 1 := Finset.mem_range.mp hj
    have hidx1 : k - 1 - 1 - j = k - 2 - j := by omega
    have hidx2 : k - 2 - (k - 2 - j) = j := by omega
    have hpow_refl : (-1 : ℚ) ^ (k - 2 - j) = -((-1 : ℚ) ^ j) := by
      have heq : (-1 : ℚ) ^ (k - 2 - j) * (-1 : ℚ) ^ j = -1 := by
        rw [← pow_add, Nat.sub_add_cancel (by omega : j ≤ k - 2), hk2_neg]
      have hsq : (-1 : ℚ) ^ j * (-1 : ℚ) ^ j = 1 := by
        rw [← pow_add, ← two_mul, Even.neg_one_pow (even_two_mul j)]
      have h1 : (-1 : ℚ) ^ (k - 2 - j) * ((-1 : ℚ) ^ j * (-1 : ℚ) ^ j) = -((-1 : ℚ) ^ j) := by
        rw [← mul_assoc, heq]; ring
      rwa [hsq, mul_one] at h1
    have hcoeff_refl : 2 * ((k - 2 - j : ℕ) : ℚ) - ((k - 2 : ℕ) : ℚ) =
        -(2 * (j : ℚ) - ((k - 2 : ℕ) : ℚ)) := by
      rw [Nat.cast_sub (by omega : j ≤ k - 2)]; ring
    rw [hidx1, hidx2, hpow_refl, hcoeff_refl,
      hF_skew (P (k - 2 - j)) (P' (k - 2 - j)) (P j) (P' j), smul_neg]
    congr 2; ring
  have h2 : (2 : ℚ) • S = 0 := by
    calc (2 : ℚ) • S = S + S := two_smul ℚ S
      _ = S + -S := by conv_rhs => arg 2; rw [← hneg_self]
      _ = 0 := add_neg_cancel S
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

/-- Skew-symmetric index-reflection vanishing lemma for sums over `j ∈ Finset.range (k - 1)`
weighted by `(2j - (k - 2)) (-1)^j` when `k ≥ 3` is odd. -/
theorem cbkpYOperator_reflect_sum {M : Type*} [AddCommGroup M] [Module ℚ M]
    (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A) {m : ℕ} (q r : Fin m → A)
    {k : ℕ} (hk : Odd k) (hk3 : 3 ≤ k) (i : Fin m)
    (F : A → A → A → A → M) (hF_skew : ∀ a a' b b', F b b' a a' = -F a a' b b') :
    (∑ j ∈ Finset.range (k - 1),
      ((2 * (j : ℚ) - ((k - 2 : ℕ) : ℚ)) * (-1 : ℚ) ^ j) •
        F (cbkpLaxIterEval D intOp q r (k - 2 - j) (q i))
          (cbkpLaxIterEval D intOp q r (k - 2 - j) (r i))
          (cbkpLaxIterEval D intOp q r j (q i))
          (cbkpLaxIterEval D intOp q r j (r i))) = 0 :=
  cbkp_reflect_sum (fun n => cbkpLaxIterEval D intOp q r n (q i))
    (fun n => cbkpLaxIterEval D intOp q r n (r i)) hk hk3 F hF_skew

private lemma rankOneOp_adj_del_pair (D : Derivation ℚ A A) (a b : A) :
    formalAdjoint (rankOneOp D a b) * del D + del D * rankOneOp D a b =
      rankOneOp D b (D a) + rankOneOp D (D a) b := by
  rw [rankOneOp_formalAdjoint, neg_mul, rankOneOp_mul_del D, del_mul_rankOneOp D,
    mul_comm b a]
  abel

private lemma cbkpYOperator_formalAdjoint_abstract (D : Derivation ℚ A A)
    (P P' : ℕ → A) {k : ℕ} (hk : Odd k) (hk3 : 3 ≤ k) :
    formalAdjoint (∑ j ∈ Finset.range (k - 1),
      ((2 * (j : ℚ) - ((k - 2 : ℕ) : ℚ))) •
        (rankOneOp D (P (k - 2 - j)) (((-1 : ℚ) ^ j) • D (P' j)) -
          rankOneOp D (P' (k - 2 - j)) (((-1 : ℚ) ^ j) • D (P j)))) * del D =
    -del D * ∑ j ∈ Finset.range (k - 1),
      ((2 * (j : ℚ) - ((k - 2 : ℕ) : ℚ))) •
        (rankOneOp D (P (k - 2 - j)) (((-1 : ℚ) ^ j) • D (P' j)) -
          rankOneOp D (P' (k - 2 - j)) (((-1 : ℚ) ^ j) • D (P j))) := by
  refine eq_of_sub_eq_zero ?_
  rw [formalAdjoint_finset_sum D, Finset.sum_mul, neg_mul, Finset.mul_sum, sub_neg_eq_add,
    ← Finset.sum_add_distrib]
  have hterm : ∀ j ∈ Finset.range (k - 1),
      formalAdjoint (((2 * (j : ℚ) - ((k - 2 : ℕ) : ℚ))) •
        (rankOneOp D (P (k - 2 - j)) (((-1 : ℚ) ^ j) • D (P' j)) -
          rankOneOp D (P' (k - 2 - j)) (((-1 : ℚ) ^ j) • D (P j)))) * del D +
      del D * (((2 * (j : ℚ) - ((k - 2 : ℕ) : ℚ))) •
        (rankOneOp D (P (k - 2 - j)) (((-1 : ℚ) ^ j) • D (P' j)) -
          rankOneOp D (P' (k - 2 - j)) (((-1 : ℚ) ^ j) • D (P j)))) =
      (((2 * (j : ℚ) - ((k - 2 : ℕ) : ℚ)) * (-1 : ℚ) ^ j)) •
        ((rankOneOp D (D (P' j)) (D (P (k - 2 - j))) -
            rankOneOp D (D (P j)) (D (P' (k - 2 - j)))) +
          (rankOneOp D (D (P (k - 2 - j))) (D (P' j)) -
            rankOneOp D (D (P' (k - 2 - j))) (D (P j)))) := by
    intro j _
    rw [rankOneOp_smul_right D, rankOneOp_smul_right D, ← smul_sub, smul_smul,
      formalAdjoint_smul, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, ← smul_add,
      formalAdjoint_sub]
    congr 1
    rw [sub_mul, mul_sub]
    have h1 := rankOneOp_adj_del_pair D (P (k - 2 - j)) (D (P' j))
    have h2 := rankOneOp_adj_del_pair D (P' (k - 2 - j)) (D (P j))
    calc
      (formalAdjoint (rankOneOp D (P (k - 2 - j)) (D (P' j))) * del D -
          formalAdjoint (rankOneOp D (P' (k - 2 - j)) (D (P j))) * del D) +
        (del D * rankOneOp D (P (k - 2 - j)) (D (P' j)) -
          del D * rankOneOp D (P' (k - 2 - j)) (D (P j)))
        = (formalAdjoint (rankOneOp D (P (k - 2 - j)) (D (P' j))) * del D +
            del D * rankOneOp D (P (k - 2 - j)) (D (P' j))) -
          (formalAdjoint (rankOneOp D (P' (k - 2 - j)) (D (P j))) * del D +
            del D * rankOneOp D (P' (k - 2 - j)) (D (P j))) := by abel
      _ = _ := by rw [h1, h2]; abel
  rw [Finset.sum_congr rfl hterm]
  exact cbkp_reflect_sum P P' hk hk3
    (fun a a' b b' =>
      (rankOneOp D (D b') (D a) - rankOneOp D (D b) (D a')) +
        (rankOneOp D (D a) (D b') - rankOneOp D (D a') (D b)))
    (fun a a' b b' => by abel)

/-- For odd `k ≥ 1`, the correcting generator `Y_k = cbkpYOperator D intOp q r k` satisfies the
BKP reduction identity `Y_k^* ∂ = -∂ Y_k` (equivalent to `Y_k^* = -∂ Y_k ∂⁻¹`). -/
theorem cbkpYOperator_formalAdjoint (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    (hintR : ∀ a : A, D (intOp a) = a) {m : ℕ} (q r : Fin m → A)
    (hq_bc : ∀ i : Fin m, ∀ f : A, intOp (D (q i * f)) = q i * f)
    (hr_bc : ∀ i : Fin m, ∀ f : A, intOp (D (r i * f)) = r i * f)
    {k : ℕ} (hk : Odd k) :
    formalAdjoint (cbkpYOperator D intOp q r k) * del D =
      -del D * cbkpYOperator D intOp q r k := by
  rw [cbkpYOperator_def]
  split_ifs with hk3
  · simp
  · have hk3' : 3 ≤ k := by omega
    rw [formalAdjoint_finset_sum D, Finset.sum_mul, neg_mul, Finset.mul_sum,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← neg_mul]
    have hrew : ∀ j : ℕ,
        ((2 * (j : ℚ) - ((k - 2 : ℕ) : ℚ))) •
          (rankOneOp D (cbkpLaxIterEval D intOp q r (k - 2 - j) (q i))
              (cbkpLaxAdjIterEval D intOp q r j (D (r i))) -
            rankOneOp D (cbkpLaxIterEval D intOp q r (k - 2 - j) (r i))
              (cbkpLaxAdjIterEval D intOp q r j (D (q i)))) =
        ((2 * (j : ℚ) - ((k - 2 : ℕ) : ℚ))) •
          (rankOneOp D (cbkpLaxIterEval D intOp q r (k - 2 - j) (q i))
              (((-1 : ℚ) ^ j) • D (cbkpLaxIterEval D intOp q r j (r i))) -
            rankOneOp D (cbkpLaxIterEval D intOp q r (k - 2 - j) (r i))
              (((-1 : ℚ) ^ j) • D (cbkpLaxIterEval D intOp q r j (q i)))) := fun j => by
      rw [cbkpLaxAdjIterEval_deriv D intOp hintR q r hq_bc hr_bc,
        cbkpLaxAdjIterEval_deriv D intOp hintR q r hq_bc hr_bc]
    simp_rw [hrew]
    exact cbkpYOperator_formalAdjoint_abstract D
      (fun n => cbkpLaxIterEval D intOp q r n (q i))
      (fun n => cbkpLaxIterEval D intOp q r n (r i)) hk hk3'

end CBKPLaxLemmas

end Papers.arxiv_1007_2701
