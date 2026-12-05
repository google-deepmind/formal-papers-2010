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

public import Papers.arxiv_1007_2701.ConstrainedCKPLax
public import Papers.arxiv_1007_2701.ConstrainedCurvature

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Additional Symmetries of the Constrained CKP Hierarchy

This module formalizes the additional symmetry flows, eigenfunction variations, wave-operator
actions, flow commutativity, and centerless `W^{cC}_{1+∞}` Lie bracket for the constrained CKP
hierarchy using standard Lean axioms.

## Main declarations

- `cckp_orig_addSymm_negPart`: negative part `([-(A_{1,k})_-, L])_- = [(A_{1,k})_+, L]_- +
  2 (L^k)_-` of the uncorrected additional flow.
- `comm_rankOneSum_cckpLax_negPart`: negative-part commutator `[X, L]_-` for a finite rank-one
  operator `X` and `L = cckpLax D q r`.
- `comm_cckpYOperator_cckpLax_negPart`: explicit expansion of `[Y_k, L]_-` for odd `k ≥ 1`.
- `cckp_addSymm_eigenfunctions` and `cckp_addSymm_eigenfunctions_of_dressing`: consistent
  additional symmetry flows `∂_k^* q_i` and `∂_k^* r_i` for odd `k ≥ 1`.
- `cckp_addSymm_wave_action` and `cckp_addSymm_wave_action_converse`: wave-operator action
  `∂_k^* S = (-(A_{1,k})_- + Y_k) S` and its converse up to right constant dressing.
- `cckp_addSymm_comm_flows`: commutativity `[∂_k^*, ∂_{t_{2n+1}}] = 0` on wave operators.
- `cckp_addSymm_wave_bracket`: centerless `W^{cC}_{1+∞}` Lie bracket
  `[∂_k^*, ∂_l^*] S = -2(k - l) ∂_{k+l-1}^* S` for odd `k, l ≥ 1`.

## Source correspondence

- `main.tex` (`arXiv:1007.2701v1`): Section 3 (eq. (3.4), Lemma 3.4,
  eq. (3.14), Theorem 3.1 / eqs. (3.15)–(3.16), Corollary 3.1 / eq. (3.17), Theorem 3.2 /
  eq. (3.18), and Theorem 3.3, lines 421–686).

## Formalization Notes

None.
-/

public section

universe u

namespace Papers.arxiv_1007_2701

open Derivation.PseudoDiffOperator

section ConstrainedCKPSymmetries

variable {A : Type u} [CommRing A] [Algebra ℚ A]

/-- Negative part of the uncorrected constrained CKP flow bracket:
`([-(A_k)_-, L])_- = [(A_k)_+, L]_- + 2 (L^k)_-` whenever `[A_k, L] = -2 L^k`. -/
theorem cckp_orig_addSymm_negPart {D : Derivation ℚ A A} {L Ak : D.PseudoDiffOperator}
    {k : ℕ} (hAk_comm : Ak * L - L * Ak = (-2 : ℚ) • L ^ k) :
    negPart ((-negPart Ak) * L - L * (-negPart Ak)) =
      negPart (posPart Ak * L - L * posPart Ak) + (2 : ℚ) • negPart (L ^ k) := by
  have hAk_decomp : -negPart Ak = posPart Ak - Ak := by
    have h := Derivation.PseudoDiffOperator.posPart_add_negPart Ak
    calc
      -negPart Ak = (posPart Ak + negPart Ak) - Ak - negPart Ak := by rw [h, sub_self, zero_sub]
      _ = posPart Ak - Ak := by abel
  have hsplit : (-negPart Ak) * L - L * (-negPart Ak) =
      (posPart Ak * L - L * posPart Ak) - (Ak * L - L * Ak) := by
    rw [hAk_decomp]; noncomm_ring
  rw [hsplit, negPart_sub, hAk_comm, negPart_smul, neg_smul, sub_neg_eq_add]

private lemma sum_elim_cckpLaxEval (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    {m : ℕ} (q r : Fin m → A) (x : A) :
    D x + ∑ α : Fin m ⊕ Fin m,
        Sum.elim q r α * Sum.elim (fun i => intOp (x * r i)) (fun i => intOp (x * q i)) α =
      cckpLaxEval D intOp q r x := by
  rw [Fintype.sum_sum_type, cckpLaxEval_def, ← Finset.sum_add_distrib]
  simp only [Sum.elim_inl, Sum.elim_inr]
  simp_rw [mul_comm x]

private lemma sum_elim_cckpLaxAdjEval (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    {m : ℕ} (q r : Fin m → A) (y : A) :
    -D y - ∑ α : Fin m ⊕ Fin m,
        Sum.elim r q α * Sum.elim (fun i => intOp (y * q i)) (fun i => intOp (y * r i)) α =
      cckpLaxAdjEval D intOp q r y := by
  rw [Fintype.sum_sum_type, cckpLaxAdjEval_def, ← Finset.sum_add_distrib]
  simp only [Sum.elim_inl, Sum.elim_inr]
  simp_rw [mul_comm y]

private lemma sum_elim_rankOneOp_comm (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    {m : ℕ} (q r : Fin m → A) {κ : Type*} [Fintype κ] (M N : κ → A) :
    (∑ α : Fin m ⊕ Fin m,
      (rankOneOp D
          (∑ k : κ, M k * Sum.elim (fun i => intOp (N k * q i)) (fun i => intOp (N k * r i)) α)
          (Sum.elim r q α) -
        rankOneOp D (Sum.elim q r α)
          (-∑ k : κ, N k * Sum.elim (fun i => intOp (M k * r i)) (fun i => intOp (M k * q i)) α))) =
    ∑ i : Fin m,
      (rankOneOp D (∑ k : κ, M k * intOp (N k * q i)) (r i) +
        rankOneOp D (∑ k : κ, M k * intOp (N k * r i)) (q i) -
        rankOneOp D (q i) (-∑ k : κ, N k * intOp (M k * r i)) -
        rankOneOp D (r i) (-∑ k : κ, N k * intOp (M k * q i))) := by
  rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Sum.elim_inl, Sum.elim_inr]
  abel

/-- Rank-one commutator decomposition `[X, L]_-` for `L = cckpLax D q r` and
`X = ∑_{κ} M_κ ∂⁻¹ N_κ`:
`[X, L]_- = ∑_{κ} (-L(M_κ) ∂⁻¹ N_κ + M_κ ∂⁻¹ L^*(N_κ)) +
∑_{i=1}^m (X(q_i) ∂⁻¹ r_i + X(r_i) ∂⁻¹ q_i - q_i ∂⁻¹ X^*(r_i) - r_i ∂⁻¹ X^*(q_i))`. -/
theorem comm_rankOneSum_cckpLax_negPart (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    (hintR : ∀ a : A, D (intOp a) = a)
    {m : ℕ} (q r : Fin m → A)
    {κ : Type*} [Fintype κ] (M N : κ → A) :
    let L := cckpLax D q r
    let X := ∑ k : κ, rankOneOp D (M k) (N k)
    let X_eval : A → A := fun f => ∑ k : κ, M k * intOp (N k * f)
    let Xadj_eval : A → A := fun g => -∑ k : κ, N k * intOp (M k * g)
    negPart (X * L - L * X) =
      ∑ k : κ,
        (-rankOneOp D (cckpLaxEval D intOp q r (M k)) (N k) +
          rankOneOp D (M k) (cckpLaxAdjEval D intOp q r (N k))) +
      ∑ i : Fin m,
        (rankOneOp D (X_eval (q i)) (r i) + rankOneOp D (X_eval (r i)) (q i) -
          rankOneOp D (q i) (Xadj_eval (r i)) - rankOneOp D (r i) (Xadj_eval (q i))) := by
  intro L X X_eval Xadj_eval
  let Uf : κ → Fin m ⊕ Fin m → A := fun k =>
    Sum.elim (fun i => intOp (N k * q i)) (fun i => intOp (N k * r i))
  let Vg : κ → Fin m ⊕ Fin m → A := fun k =>
    Sum.elim (fun i => intOp (M k * r i)) (fun i => intOp (M k * q i))
  have hUf : ∀ k α, D (Uf k α) = N k * Sum.elim q r α := fun k α => by
    cases α with | inl i => exact hintR (N k * q i) | inr i => exact hintR (N k * r i)
  have hVg : ∀ k α, D (Vg k α) = M k * Sum.elim r q α := fun k α => by
    cases α with | inl i => exact hintR (M k * r i) | inr i => exact hintR (M k * q i)
  have hmain :=
    comm_rankOneSum_rankOneLax_negPart D (Sum.elim q r) (Sum.elim r q) M N Uf hUf Vg hVg
  dsimp only [Uf, Vg] at hmain
  change negPart (X * rankOneLax D (Sum.elim q r) (Sum.elim r q) -
      rankOneLax D (Sum.elim q r) (Sum.elim r q) * X) = _ at hmain
  rw [← cckpLax_eq_rankOneLax] at hmain
  dsimp only [X_eval, Xadj_eval]
  rw [hmain, sum_elim_rankOneOp_comm]
  refine congrArg (· + _) (Finset.sum_congr rfl fun k _ => ?_)
  rw [sum_elim_cckpLaxEval, sum_elim_cckpLaxAdjEval]

private lemma cckpYOperator_telescoping {M : Type*} [AddCommGroup M] [Module ℚ M]
    (T : ℕ → M) {k : ℕ} (hk : 3 ≤ k) :
    (∑ j ∈ Finset.range (k - 1),
      (2 * (j : ℚ) - ((k - 2 : ℕ) : ℚ)) • (-T j + T (j + 1))) =
    (-2 : ℚ) • (∑ j ∈ Finset.range k, T j) + (k : ℚ) • T 0 + (k : ℚ) • T (k - 1) := by
  have hk1 : k - 1 = (k - 2) + 1 := by omega
  have hk_eq : k = ((k - 2) + 1) + 1 := by omega
  simp_rw [smul_add, smul_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib]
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
    conv_lhs =>
      rw [hk_eq, Finset.sum_range_succ, Finset.sum_range_succ']
    rw [show (k - 2) + 1 = k - 1 by omega]
  rw [hshift1, hshift2, hsumT, smul_add, smul_add, Finset.smul_sum]
  have hmid :
      -(∑ j ∈ Finset.range (k - 2), (2 * ((j + 1 : ℕ) : ℚ) - ((k - 2 : ℕ) : ℚ)) • T (j + 1)) +
        (∑ j ∈ Finset.range (k - 2), (2 * (j : ℚ) - ((k - 2 : ℕ) : ℚ)) • T (j + 1)) =
      ∑ j ∈ Finset.range (k - 2), (-2 : ℚ) • T (j + 1) := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← neg_smul, ← add_smul]; congr 1; push_cast; ring
  have hcast_k : ((k - 2 : ℕ) : ℚ) = (k : ℚ) - 2 := by
    rw [Nat.cast_sub (by omega : 2 ≤ k)]; push_cast; ring
  have hcomb :
      -(∑ j ∈ Finset.range (k - 2), (2 * ((j + 1 : ℕ) : ℚ) - ((k - 2 : ℕ) : ℚ)) • T (j + 1) +
          (2 * ((0 : ℕ) : ℚ) - ((k - 2 : ℕ) : ℚ)) • T 0) +
        (∑ j ∈ Finset.range (k - 2), (2 * (j : ℚ) - ((k - 2 : ℕ) : ℚ)) • T (j + 1) +
          (2 * ((k - 2 : ℕ) : ℚ) - ((k - 2 : ℕ) : ℚ)) • T (k - 1)) =
      (-(∑ j ∈ Finset.range (k - 2), (2 * ((j + 1 : ℕ) : ℚ) - ((k - 2 : ℕ) : ℚ)) • T (j + 1)) +
          ∑ j ∈ Finset.range (k - 2), (2 * (j : ℚ) - ((k - 2 : ℕ) : ℚ)) • T (j + 1)) +
        -((2 * ((0 : ℕ) : ℚ) - ((k - 2 : ℕ) : ℚ)) • T 0) +
        (2 * ((k - 2 : ℕ) : ℚ) - ((k - 2 : ℕ) : ℚ)) • T (k - 1) := by abel
  rw [hcomb, hmid, hcast_k]
  have h0 : -((2 * ((0 : ℕ) : ℚ) - ((k : ℚ) - 2)) • T 0) = (-2 : ℚ) • T 0 + (k : ℚ) • T 0 := by
    rw [← neg_smul, ← add_smul]; congr 1; push_cast; ring
  have hlast : (2 * ((k : ℚ) - 2) - ((k : ℚ) - 2)) • T (k - 1) =
      (-2 : ℚ) • T (k - 1) + (k : ℚ) • T (k - 1) := by
    rw [← add_smul]; congr 1; ring
  rw [h0, hlast]; abel

private lemma comm_cckpYOperator_cckpLax_first_sum (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    {m : ℕ} (q r : Fin m → A) {k : ℕ} (hk : 3 ≤ k) :
    (∑ i : Fin m, ∑ j ∈ Finset.range (k - 1),
      (-rankOneOp D (cckpLaxEval D intOp q r
          ((2 * (j : ℚ) - ((k - 2 : ℕ) : ℚ)) •
            cckpLaxIterEval D intOp q r (k - 2 - j) (q i)))
          (cckpLaxAdjIterEval D intOp q r j (r i)) +
        rankOneOp D
          ((2 * (j : ℚ) - ((k - 2 : ℕ) : ℚ)) •
            cckpLaxIterEval D intOp q r (k - 2 - j) (q i))
          (cckpLaxAdjEval D intOp q r (cckpLaxAdjIterEval D intOp q r j (r i))) +
        (-rankOneOp D (cckpLaxEval D intOp q r
            ((2 * (j : ℚ) - ((k - 2 : ℕ) : ℚ)) •
              cckpLaxIterEval D intOp q r (k - 2 - j) (r i)))
            (cckpLaxAdjIterEval D intOp q r j (q i)) +
          rankOneOp D
            ((2 * (j : ℚ) - ((k - 2 : ℕ) : ℚ)) •
              cckpLaxIterEval D intOp q r (k - 2 - j) (r i))
            (cckpLaxAdjEval D intOp q r (cckpLaxAdjIterEval D intOp q r j (q i)))))) =
    (-2 : ℚ) • (∑ i : Fin m, ∑ j ∈ Finset.range k,
        (rankOneOp D (cckpLaxIterEval D intOp q r (k - 1 - j) (q i))
            (cckpLaxAdjIterEval D intOp q r j (r i)) +
          rankOneOp D (cckpLaxIterEval D intOp q r (k - 1 - j) (r i))
            (cckpLaxAdjIterEval D intOp q r j (q i)))) +
      (k : ℚ) • ∑ i : Fin m,
        (rankOneOp D (cckpLaxIterEval D intOp q r (k - 1) (q i)) (r i) +
          rankOneOp D (cckpLaxIterEval D intOp q r (k - 1) (r i)) (q i)) +
      (k : ℚ) • ∑ i : Fin m,
        (rankOneOp D (q i) (cckpLaxAdjIterEval D intOp q r (k - 1) (r i)) +
          rankOneOp D (r i) (cckpLaxAdjIterEval D intOp q r (k - 1) (q i))) := by
  rw [Finset.smul_sum, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  let T : ℕ → D.PseudoDiffOperator := fun j =>
    rankOneOp D (cckpLaxIterEval D intOp q r (k - 1 - j) (q i))
        (cckpLaxAdjIterEval D intOp q r j (r i)) +
      rankOneOp D (cckpLaxIterEval D intOp q r (k - 1 - j) (r i))
        (cckpLaxAdjIterEval D intOp q r j (q i))
  trans ∑ j ∈ Finset.range (k - 1), (2 * (j : ℚ) - ((k - 2 : ℕ) : ℚ)) • (-T j + T (j + 1))
  · refine Finset.sum_congr rfl fun j hj => ?_
    have hj_lt : j < k - 1 := Finset.mem_range.mp hj
    have hidx : (k - 2 - j) + 1 = k - 1 - j := by omega
    have hidx' : k - 2 - j = k - 1 - (j + 1) := by omega
    simp only [cckpLaxEval_smul, rankOneOp_smul_left D, ← cckpLaxIterEval_succ,
      ← cckpLaxAdjIterEval_succ, hidx]
    rw [hidx']
    dsimp only [T]
    module
  · rw [cckpYOperator_telescoping T hk]
    simp only [T, Nat.sub_zero, cckpLaxAdjIterEval_zero, Nat.sub_self, cckpLaxIterEval_zero]

/-- Explicit negative-part commutator `[Y_k, L]_-` for odd `k ≥ 1`:
`[Y_k, L]_- = -2 (L^k)_- + k ∑_{i=1}^m (L^{k-1}(q_i) ∂⁻¹ r_i + L^{k-1}(r_i) ∂⁻¹ q_i) +
k ∑_{i=1}^m (q_i ∂⁻¹ L^{*(k-1)}(r_i) + r_i ∂⁻¹ L^{*(k-1)}(q_i)) +
∑_{i=1}^m (Y_k(q_i) ∂⁻¹ r_i + Y_k(r_i) ∂⁻¹ q_i) -
∑_{i=1}^m (q_i ∂⁻¹ Y_k^*(r_i) + r_i ∂⁻¹ Y_k^*(q_i))`. -/
theorem comm_cckpYOperator_cckpLax_negPart (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    (hintR : ∀ a : A, D (intOp a) = a)
    (J : Ideal A) (hJ_deriv : ∀ x ∈ J, D x ∈ J) (hJ_int : ∀ x ∈ J, intOp (D x) = x)
    (hJ_intOp : ∀ x ∈ J, intOp x ∈ J)
    {m : ℕ} (q r : Fin m → A) (hqJ : ∀ i : Fin m, q i ∈ J) (hrJ : ∀ i : Fin m, r i ∈ J)
    {k : ℕ} (hk : Odd k) :
    let L := cckpLax D q r
    let qIter := fun j i => cckpLaxIterEval D intOp q r j (q i)
    let rIter := fun j i => cckpLaxIterEval D intOp q r j (r i)
    let qAdjIter := fun j i => cckpLaxAdjIterEval D intOp q r j (q i)
    let rAdjIter := fun j i => cckpLaxAdjIterEval D intOp q r j (r i)
    let Yk := cckpYOperator D qIter rIter qAdjIter rAdjIter k
    negPart (Yk * L - L * Yk) =
      (-2 : ℚ) • negPart (L ^ k) +
      (k : ℚ) • ∑ i : Fin m,
        (rankOneOp D (qIter (k - 1) i) (r i) + rankOneOp D (rIter (k - 1) i) (q i)) +
      (k : ℚ) • ∑ i : Fin m,
        (rankOneOp D (q i) (rAdjIter (k - 1) i) + rankOneOp D (r i) (qAdjIter (k - 1) i)) +
      ∑ i : Fin m,
        (rankOneOp D (cckpYEval D intOp qIter rIter qAdjIter rAdjIter k (q i)) (r i) +
          rankOneOp D (cckpYEval D intOp qIter rIter qAdjIter rAdjIter k (r i)) (q i)) -
      ∑ i : Fin m,
        (rankOneOp D (q i) (cckpYAdjEval D intOp qIter rIter qAdjIter rAdjIter k (r i)) +
          rankOneOp D (r i) (cckpYAdjEval D intOp qIter rIter qAdjIter rAdjIter k (q i))) := by
  intro L qIter rIter qAdjIter rAdjIter Yk
  by_cases hk3 : k < 3
  · have hk1 : k = 1 := by obtain ⟨t, rfl⟩ := hk; omega
    subst hk1
    have hY0 : Yk = 0 := cckpYOperator_zero_of_lt_three D qIter rIter qAdjIter rAdjIter (by omega)
    have hYe0 : ∀ f, cckpYEval D intOp qIter rIter qAdjIter rAdjIter 1 f = 0 := fun f => by
      rw [cckpYEval_def, ite_eq_left (by omega)]
    have hYae0 : ∀ g, cckpYAdjEval D intOp qIter rIter qAdjIter rAdjIter 1 g = 0 := fun g => by
      rw [cckpYAdjEval_def, ite_eq_left (by omega)]
    have hL1 : negPart (L ^ 1) =
        ∑ i : Fin m, (rankOneOp D (q i) (r i) + rankOneOp D (r i) (q i)) := by
      simp only [L, pow_one, cckpLax_negPart]
    have hq0 : ∀ i, qIter 0 i = q i := fun _ => rfl
    have hr0 : ∀ i, rIter 0 i = r i := fun _ => rfl
    have hqa0 : ∀ i, qAdjIter 0 i = q i := fun _ => rfl
    have hra0 : ∀ i, rAdjIter 0 i = r i := fun _ => rfl
    rw [hY0, zero_mul, mul_zero, sub_self, Derivation.PseudoDiffOperator.negPart_zero, hL1]
    simp only [hYe0, hYae0, Nat.sub_self, hq0, hr0, hqa0, hra0, Nat.cast_one, one_smul,
      rankOneOp_zero_left, rankOneOp_zero_right, add_zero, Finset.sum_const_zero, sub_zero]
    rw [Finset.smul_sum]
    simp only [smul_add, ← Finset.sum_add_distrib]
    exact (Finset.sum_eq_zero fun i _ => by module).symm
  · have hk_ge : 3 ≤ k := by omega
    let κ := (Fin m × Fin (k - 1)) ⊕ (Fin m × Fin (k - 1))
    let M : κ → A := Sum.elim
      (fun p => (2 * (p.2.1 : ℚ) - ((k - 2 : ℕ) : ℚ)) • qIter (k - 2 - p.2.1) p.1)
      (fun p => (2 * (p.2.1 : ℚ) - ((k - 2 : ℕ) : ℚ)) • rIter (k - 2 - p.2.1) p.1)
    let N : κ → A := Sum.elim (fun p => rAdjIter p.2.1 p.1) (fun p => qAdjIter p.2.1 p.1)
    have hsum_κ : ∀ {β : Type u} [AddCommMonoid β] (F : κ → β),
        (∑ x : κ, F x) =
          ∑ i : Fin m, ∑ j : Fin (k - 1), (F (Sum.inl (i, j)) + F (Sum.inr (i, j))) := by
      intro β _ F
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => (Finset.sum_add_distrib).symm
    have hYk_sum : Yk = ∑ x : κ, rankOneOp D (M x) (N x) := by
      dsimp only [Yk]
      rw [cckpYOperator_def, ite_eq_right hk3, hsum_κ]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [M, N, Sum.elim_inl, Sum.elim_inr]
      conv_lhs => rw [Finset.sum_range]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [rankOneOp_smul_left D, smul_add]
    have hX_eval : ∀ f : A,
        (∑ x : κ, M x * intOp (N x * f)) =
          cckpYEval D intOp qIter rIter qAdjIter rAdjIter k f := fun f => by
      rw [cckpYEval_def, ite_eq_right hk3, hsum_κ]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [M, N, Sum.elim_inl, Sum.elim_inr]
      conv_rhs => rw [Finset.sum_range]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [smul_mul_assoc, smul_add]
    have hXadj_eval : ∀ g : A,
        (-∑ x : κ, N x * intOp (M x * g)) =
          cckpYAdjEval D intOp qIter rIter qAdjIter rAdjIter k g := fun g => by
      rw [cckpYAdjEval_def, ite_eq_right hk3, hsum_κ, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [M, N, Sum.elim_inl, Sum.elim_inr]
      rw [← Finset.sum_neg_distrib]
      conv_rhs => rw [Finset.sum_range]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [smul_mul_assoc, map_smul, mul_smul_comm, neg_mul, neg_add, smul_add,
        smul_neg, sub_eq_add_neg]
    have hcomm := comm_rankOneSum_cckpLax_negPart D intOp hintR q r M N
    dsimp only at hcomm
    rw [← hYk_sum] at hcomm
    have hfirst :
        (∑ x : κ,
          (-rankOneOp D (cckpLaxEval D intOp q r (M x)) (N x) +
            rankOneOp D (M x) (cckpLaxAdjEval D intOp q r (N x)))) =
        (-2 : ℚ) • negPart (L ^ k) +
          (k : ℚ) • ∑ i : Fin m,
            (rankOneOp D (qIter (k - 1) i) (r i) + rankOneOp D (rIter (k - 1) i) (q i)) +
          (k : ℚ) • ∑ i : Fin m,
            (rankOneOp D (q i) (rAdjIter (k - 1) i) + rankOneOp D (r i) (qAdjIter (k - 1) i)) := by
      rw [cckpLax_pow_negPart D intOp hintR J hJ_deriv hJ_int hJ_intOp q r hqJ hrJ (by omega)]
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type,
        ← Finset.sum_add_distrib, ← comm_cckpYOperator_cckpLax_first_sum D intOp q r hk_ge]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      conv_rhs => rw [Finset.sum_range]
      rfl
    rw [hcomm, hfirst]
    simp_rw [hX_eval, hXadj_eval]
    simp only [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    abel

private lemma cckpYAdjEval_neg_eq (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    {m : ℕ} (q r : Fin m → A) {k : ℕ} (hk : Odd k) (f : A) :
    let qIter := fun j i => cckpLaxIterEval D intOp q r j (q i)
    let rIter := fun j i => cckpLaxIterEval D intOp q r j (r i)
    let qAdjIter := fun j i => cckpLaxAdjIterEval D intOp q r j (q i)
    let rAdjIter := fun j i => cckpLaxAdjIterEval D intOp q r j (r i)
    (-cckpYAdjEval D intOp qIter rIter qAdjIter rAdjIter k f) =
      cckpYEval D intOp qIter rIter qAdjIter rAdjIter k f := by
  intro qIter rIter qAdjIter rAdjIter
  rw [cckpYAdjEval_def, cckpYEval_def]
  split_ifs with hk3
  · simp
  · have hk2_odd : Odd (k - 2) := by obtain ⟨t, rfl⟩ := hk; exact ⟨t - 1, by omega⟩
    have hk2_neg : (-1 : ℚ) ^ (k - 2) = -1 := hk2_odd.neg_one_pow
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    have hstep : ∀ j ∈ Finset.range (k - 1),
        -((2 * (j : ℚ) - ((k - 2 : ℕ) : ℚ)) •
          (-rAdjIter j i * intOp (qIter (k - 2 - j) i * f) -
            qAdjIter j i * intOp (rIter (k - 2 - j) i * f))) =
        -(2 * (j : ℚ) - ((k - 2 : ℕ) : ℚ)) •
          (qIter j i * intOp (rAdjIter (k - 2 - j) i * f) +
            rIter j i * intOp (qAdjIter (k - 2 - j) i * f)) := by
      intro j hj
      have hj_lt : j < k - 1 := Finset.mem_range.mp hj
      have hpow : (-1 : ℚ) ^ j = -(-1 : ℚ) ^ (k - 2 - j) := by
        have hmul : (-1 : ℚ) ^ j * (-1 : ℚ) ^ (k - 2 - j) = -1 := by
          rw [← pow_add, Nat.add_sub_of_le (by omega : j ≤ k - 2), hk2_neg]
        have hsq : (-1 : ℚ) ^ (k - 2 - j) * (-1 : ℚ) ^ (k - 2 - j) = 1 := by
          rw [← pow_add, ← two_mul, pow_mul]; norm_num
        calc
          (-1 : ℚ) ^ j = ((-1 : ℚ) ^ j * (-1 : ℚ) ^ (k - 2 - j)) * (-1 : ℚ) ^ (k - 2 - j) := by
            rw [mul_assoc, hsq, mul_one]
          _ = -(-1 : ℚ) ^ (k - 2 - j) := by rw [hmul, neg_one_mul]
      dsimp only [qAdjIter, rAdjIter, qIter, rIter]
      rw [cckpLaxAdjIterEval_eq_neg_one_pow D intOp q r j (q i),
        cckpLaxAdjIterEval_eq_neg_one_pow D intOp q r j (r i),
        cckpLaxAdjIterEval_eq_neg_one_pow D intOp q r (k - 2 - j) (q i),
        cckpLaxAdjIterEval_eq_neg_one_pow D intOp q r (k - 2 - j) (r i)]
      simp only [neg_mul, smul_mul_assoc, map_smul, mul_smul_comm]
      have hneg : ∀ x y : A, -((-1 : ℚ) ^ j • x) - (-1 : ℚ) ^ j • y =
          -((-1 : ℚ) ^ j • (y + x)) := fun x y => by rw [smul_add]; abel
      rw [hneg, smul_neg, neg_neg, smul_smul, ← smul_add, smul_smul]
      congr 1; rw [hpow]; ring
    rw [Finset.sum_congr rfl hstep, ← Finset.sum_range_reflect _ (k - 1)]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_lt : j < k - 1 := Finset.mem_range.mp hj
    have hidx1 : k - 1 - 1 - j = k - 2 - j := by omega
    have hidx2 : k - 2 - (k - 2 - j) = j := by omega
    rw [hidx1, hidx2, Nat.cast_sub (by omega : j ≤ k - 2)]
    have hcoeff : -(2 * (((k - 2 : ℕ) : ℚ) - (j : ℚ)) - ((k - 2 : ℕ) : ℚ)) =
        2 * (j : ℚ) - ((k - 2 : ℕ) : ℚ) := by ring
    rw [hcoeff]

/-- Eigenfunction decomposition of the revised constrained CKP additional flow for odd `k ≥ 1`:
under `[A_k, L] = -2 L^k` and `(A_k)_+^* = -(A_k)_+`, the negative part
`([-(A_k)_- + Y_k, L])_-` equals
`∑_{i=1}^m (dq_i ∂⁻¹ r_i + dr_i ∂⁻¹ q_i + q_i ∂⁻¹ dr_i + r_i ∂⁻¹ dq_i)` with
- `dq_i = k L^{k-1}(q_i) + Y_k(q_i) + (A_k)_+(q_i)`,
- `dr_i = k L^{k-1}(r_i) + Y_k(r_i) + (A_k)_+(r_i)`,
matching the adjoint expressions `k (L^*)^{k-1}(f) - Y_k^*(f) - (A_k)_+^*(f)`. -/
theorem cckp_addSymm_eigenfunctions (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    (hintR : ∀ a : A, D (intOp a) = a)
    (J : Ideal A) (hJ_deriv : ∀ x ∈ J, D x ∈ J) (hJ_int : ∀ x ∈ J, intOp (D x) = x)
    (hJ_intOp : ∀ x ∈ J, intOp x ∈ J)
    {m : ℕ} (q r : Fin m → A) (hqJ : ∀ i : Fin m, q i ∈ J) (hrJ : ∀ i : Fin m, r i ∈ J)
    {k : ℕ} (hk : Odd k)
    {Ak : D.PseudoDiffOperator}
    (hAk_comm : Ak * cckpLax D q r - cckpLax D q r * Ak = (-2 : ℚ) • cckpLax D q r ^ k)
    (hAk_pos : formalAdjoint (posPart Ak) = -posPart Ak) :
    let L := cckpLax D q r
    let qIter := fun j i => cckpLaxIterEval D intOp q r j (q i)
    let rIter := fun j i => cckpLaxIterEval D intOp q r j (r i)
    let qAdjIter := fun j i => cckpLaxAdjIterEval D intOp q r j (q i)
    let rAdjIter := fun j i => cckpLaxAdjIterEval D intOp q r j (r i)
    let Yk := cckpYOperator D qIter rIter qAdjIter rAdjIter k
    let dq : Fin m → A := fun i =>
      (k : ℚ) • qIter (k - 1) i +
        cckpYEval D intOp qIter rIter qAdjIter rAdjIter k (q i) + evalDiff (posPart Ak) (q i)
    let dr : Fin m → A := fun i =>
      (k : ℚ) • rIter (k - 1) i +
        cckpYEval D intOp qIter rIter qAdjIter rAdjIter k (r i) + evalDiff (posPart Ak) (r i)
    negPart ((-negPart Ak + Yk) * L - L * (-negPart Ak + Yk)) =
      ∑ i : Fin m,
        (rankOneOp D (dq i) (r i) + rankOneOp D (dr i) (q i) +
          rankOneOp D (q i) (dr i) + rankOneOp D (r i) (dq i)) ∧
    ∀ i : Fin m,
      dq i = (k : ℚ) • qAdjIter (k - 1) i -
        cckpYAdjEval D intOp qIter rIter qAdjIter rAdjIter k (q i) -
        evalDiff (formalAdjoint (posPart Ak)) (q i) ∧
      dr i = (k : ℚ) • rAdjIter (k - 1) i -
        cckpYAdjEval D intOp qIter rIter qAdjIter rAdjIter k (r i) -
        evalDiff (formalAdjoint (posPart Ak)) (r i) := by
  intro L qIter rIter qAdjIter rAdjIter Yk dq dr
  have hk1_even : Even (k - 1) := by obtain ⟨t, rfl⟩ := hk; exact ⟨t, by omega⟩
  have hk1_pow : (-1 : ℚ) ^ (k - 1) = 1 := hk1_even.neg_one_pow
  have hYadj_eq := cckpYAdjEval_neg_eq D intOp q r hk
  have hq_adj : ∀ i : Fin m,
      cckpLaxAdjIterEval D intOp q r (k - 1) (q i) =
        cckpLaxIterEval D intOp q r (k - 1) (q i) := fun i => by
    rw [cckpLaxAdjIterEval_eq_neg_one_pow, hk1_pow, one_smul]
  have hr_adj : ∀ i : Fin m,
      cckpLaxAdjIterEval D intOp q r (k - 1) (r i) =
        cckpLaxIterEval D intOp q r (k - 1) (r i) := fun i => by
    rw [cckpLaxAdjIterEval_eq_neg_one_pow, hk1_pow, one_smul]
  refine ⟨?_, fun i => ⟨?_, ?_⟩⟩
  · have hAk_decomp : -negPart Ak = posPart Ak - Ak := by
      have h := Derivation.PseudoDiffOperator.posPart_add_negPart Ak
      calc
        -negPart Ak = (posPart Ak + negPart Ak) - Ak - negPart Ak := by rw [h, sub_self, zero_sub]
        _ = posPart Ak - Ak := by abel
    have hsplit : (-negPart Ak + Yk) * L - L * (-negPart Ak + Yk) =
        (posPart Ak * L - L * posPart Ak) - (Ak * L - L * Ak) + (Yk * L - L * Yk) := by
      rw [hAk_decomp]; noncomm_ring
    rw [hsplit, negPart_add, negPart_sub, hAk_comm, negPart_smul]
    have hAk_pos_comm : negPart (posPart Ak * L - L * posPart Ak) =
        ∑ i : Fin m,
          (rankOneOp D (evalDiff (posPart Ak) (q i)) (r i) +
            rankOneOp D (evalDiff (posPart Ak) (r i)) (q i) +
            rankOneOp D (q i) (evalDiff (posPart Ak) (r i)) +
            rankOneOp D (r i) (evalDiff (posPart Ak) (q i))) := by
      have hL_decomp : L = del D + negPart L := by
        have h := Derivation.PseudoDiffOperator.posPart_add_negPart L; rw [cckpLax_posPart] at h
        exact h.symm
      conv_lhs => rw [hL_decomp]
      have halg : posPart Ak * (del D + negPart L) - (del D + negPart L) * posPart Ak =
          (posPart Ak * del D - del D * posPart Ak) +
            (posPart Ak * negPart L - negPart L * posPart Ak) := by noncomm_ring
      rw [halg, negPart_add, negPart_sub,
        negPart_mul_of_negPart_eq_zero (negPart_posPart _) negPart_del,
        negPart_mul_of_negPart_eq_zero negPart_del (negPart_posPart _),
        sub_self, zero_add, cckpLax_negPart, Finset.mul_sum, Finset.sum_mul,
        ← Finset.sum_sub_distrib, negPart_finset_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hadd_alg :
          posPart Ak * (rankOneOp D (q i) (r i) + rankOneOp D (r i) (q i)) -
            (rankOneOp D (q i) (r i) + rankOneOp D (r i) (q i)) * posPart Ak =
          (posPart Ak * rankOneOp D (q i) (r i) - rankOneOp D (q i) (r i) * posPart Ak) +
            (posPart Ak * rankOneOp D (r i) (q i) - rankOneOp D (r i) (q i) * posPart Ak) := by
        noncomm_ring
      rw [hadd_alg, negPart_add]
      have h1 := comm_diff_rankOne_negPart (negPart_posPart Ak) (q i) (r i)
      have h2 := comm_diff_rankOne_negPart (negPart_posPart Ak) (r i) (q i)
      simp only [rankOneOp_def] at h1 h2 ⊢
      rw [h1, h2, hAk_pos, evalDiff_neg, evalDiff_neg, ofCoeff_neg, ofCoeff_neg, mul_neg, mul_neg,
        sub_neg_eq_add, sub_neg_eq_add]
      abel
    have hYk_comm := comm_cckpYOperator_cckpLax_negPart D intOp hintR J hJ_deriv hJ_int hJ_intOp
      q r hqJ hrJ hk
    dsimp only at hYk_comm
    rw [hAk_pos_comm, hYk_comm]
    have hcancel : ∀ (U V₁ V₂ V₃ V₄ X : D.PseudoDiffOperator),
        U - X + (X + V₁ + V₂ + V₃ - V₄) = U + V₁ + V₂ + V₃ - V₄ :=
      fun _ _ _ _ _ _ => by abel
    rw [hcancel]
    simp only [Finset.smul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hq_adj i, hr_adj i]
    dsimp only [dq, dr]
    simp only [rankOneOp_add_left D, rankOneOp_add_right D, rankOneOp_smul_left D,
      rankOneOp_smul_right D, smul_add, sub_eq_add_neg, neg_add, ← rankOneOp_neg_right D, hYadj_eq]
    abel
  · dsimp only [dq, qAdjIter, qIter]; rw [hq_adj i, hAk_pos, evalDiff_neg, sub_eq_add_neg,
      sub_eq_add_neg, hYadj_eq (q i), neg_neg]
  · dsimp only [dr, rAdjIter, rIter]; rw [hr_adj i, hAk_pos, evalDiff_neg, sub_eq_add_neg,
      sub_eq_add_neg, hYadj_eq (r i), neg_neg]

/-- Sato-dressed eigenfunction decomposition for constrained CKP: when
`L = kpDressedLax S = cckpLax D q r` and `M = orlovShulmanM S Γ` with `posPart S = 1`,
`[Γ, ∂] = -1`, and `M^* = M`, the CKP generator `A_{1,k} = ckpGenerator L M 1 k` satisfies
`[A_{1,k}, L] = -2 L^k` and `(A_{1,k})_+^* = -(A_{1,k})_+` for odd `k ≥ 1`, yielding the
corresponding additional symmetry flows via `cckp_addSymm_eigenfunctions`. -/
theorem cckp_addSymm_eigenfunctions_of_dressing (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    (hintR : ∀ a : A, D (intOp a) = a)
    (J : Ideal A) (hJ_deriv : ∀ x ∈ J, D x ∈ J) (hJ_int : ∀ x ∈ J, intOp (D x) = x)
    (hJ_intOp : ∀ x ∈ J, intOp x ∈ J)
    {m : ℕ} (q r : Fin m → A) (hqJ : ∀ i : Fin m, q i ∈ J) (hrJ : ∀ i : Fin m, r i ∈ J)
    {S Γ : D.PseudoDiffOperator} (hS : posPart S = 1) (hΓ : Γ * del D - del D * Γ = -1)
    (hL_eq : kpDressedLax S = cckpLax D q r)
    (hM_adj : formalAdjoint (orlovShulmanM S Γ) = orlovShulmanM S Γ)
    {k : ℕ} (hk : Odd k) :
    let L := cckpLax D q r
    let M := orlovShulmanM S Γ
    let Ak := ckpGenerator L M 1 k
    let iter (u : Fin m → A) (j : ℕ) (i : Fin m) := cckpLaxIterEval D intOp q r j (u i)
    let adjIter (u : Fin m → A) (j : ℕ) (i : Fin m) := cckpLaxAdjIterEval D intOp q r j (u i)
    let Yk := cckpYOperator D (iter q) (iter r) (adjIter q) (adjIter r) k
    let dq : Fin m → A := fun i =>
      (k : ℚ) • iter q (k - 1) i +
        cckpYEval D intOp (iter q) (iter r) (adjIter q) (adjIter r) k (q i) +
        evalDiff (posPart Ak) (q i)
    let dr : Fin m → A := fun i =>
      (k : ℚ) • iter r (k - 1) i +
        cckpYEval D intOp (iter q) (iter r) (adjIter q) (adjIter r) k (r i) +
        evalDiff (posPart Ak) (r i)
    negPart ((-negPart Ak + Yk) * L - L * (-negPart Ak + Yk)) =
      ∑ i : Fin m,
        (rankOneOp D (dq i) (r i) + rankOneOp D (dr i) (q i) +
          rankOneOp D (q i) (dr i) + rankOneOp D (r i) (dq i)) ∧
    ∀ i : Fin m,
      dq i = (k : ℚ) • adjIter q (k - 1) i -
        cckpYAdjEval D intOp (iter q) (iter r) (adjIter q) (adjIter r) k (q i) -
        evalDiff (formalAdjoint (posPart Ak)) (q i) ∧
      dr i = (k : ℚ) • adjIter r (k - 1) i -
        cckpYAdjEval D intOp (iter q) (iter r) (adjIter q) (adjIter r) k (r i) -
        evalDiff (formalAdjoint (posPart Ak)) (r i) := by
  intro L M Ak
  have hLM : L * M - M * L = 1 := by
    dsimp only [L, M]; rw [← hL_eq]; exact orlovShulman_comm_lax hS hΓ
  have hAk_comm : Ak * L - L * Ak = (-2 : ℚ) • L ^ k :=
    ckpGenerator_one_comm_lax hLM hk
  have hAk_pos : formalAdjoint (posPart Ak) = -posPart Ak :=
    ckpGenerator_posPart_formalAdjoint (cckpLax_formalAdjoint D q r) hM_adj 1 k
  exact cckp_addSymm_eigenfunctions D intOp hintR J hJ_deriv hJ_int hJ_intOp
    q r hqJ hrJ hk hAk_comm hAk_pos

/-- Wave-operator flow equivalence (forward direction): for `S = 1 + S_-` (`posPart S = 1`) and
`L = kpDressedLax S = S ∂ S⁻¹`, `δstar S = (-(A_k)_- + Y_k) S` implies the Lax flow
`δstar L = [-(A_k)_- + Y_k, L]`. -/
theorem cckp_addSymm_wave_action
    {D : Derivation ℚ A A}
    {δstar : TauCeti.BimoduleDerivation ℚ D.PseudoDiffOperator D.PseudoDiffOperator}
    (hδ_del : δstar (del D) = 0)
    {S Ak Yk : D.PseudoDiffOperator} (hS : posPart S = 1)
    (hSstar : δstar S = (-negPart Ak + Yk) * S) :
    δstar (kpDressedLax S) =
      (-negPart Ak + Yk) * kpDressedLax S - kpDressedLax S * (-negPart Ak + Yk) :=
  derivation_kpDressedLax hδ_del hS hSstar

/-- Converse wave-operator flow equivalence up to right constant dressing: for
`L = kpDressedLax S` with `posPart S = 1`, `δstar (del D) = 0`, and
`δstar (posPart S) = posPart (δstar S)`, the Lax flow `δstar L = [-(A_k)_- + Y_k, L]` implies
`δstar S = (-(A_k)_- + Y_k) S + S R` for a purely negative operator `R` (`posPart R = 0`) whose
conjugate `S R S⁻¹` commutes with `L`; under `R = 0`, `δstar S = (-(A_k)_- + Y_k) S`. -/
theorem cckp_addSymm_wave_action_converse
    {D : Derivation ℚ A A}
    {δstar : TauCeti.BimoduleDerivation ℚ D.PseudoDiffOperator D.PseudoDiffOperator}
    (hδ_del : δstar (del D) = 0)
    (hδ_pos : ∀ P : D.PseudoDiffOperator, δstar (posPart P) = posPart (δstar P))
    {S L Ak Yk : D.PseudoDiffOperator}
    (hL : L = kpDressedLax S) (hS : posPart S = 1) (hYk_pos : posPart Yk = 0)
    (hLstar : δstar L = (-negPart Ak + Yk) * L - L * (-negPart Ak + Yk)) :
    ∃ R : D.PseudoDiffOperator, posPart R = 0 ∧
      (S * R * dressingInv S) * L = L * (S * R * dressingInv S) ∧
      δstar S = (-negPart Ak + Yk) * S + S * R := by
  let Gk := -negPart Ak + Yk
  let W := δstar S - Gk * S
  let R := dressingInv S * W
  have hSinv_mul := dressingInv_mul hS
  have hmul_Sinv := mul_dressingInv hS
  have hSR : S * R = W := by dsimp only [R]; rw [← mul_assoc, hmul_Sinv, one_mul]
  have hδS : δstar S = Gk * S + S * R := by rw [hSR]; dsimp only [W]; abel
  have hGk_pos : posPart Gk = 0 := by
    simp [Gk, Derivation.PseudoDiffOperator.posPart_neg, posPart_negPart, hYk_pos]
  have hS_decomp : S = 1 + negPart S := by
    have h := Derivation.PseudoDiffOperator.posPart_add_negPart S; rw [hS] at h; exact h.symm
  have hδS_pos : posPart (δstar S) = 0 := by rw [← hδ_pos S, hS, δstar.map_one_eq_zero]
  have hGkS_pos : posPart (Gk * S) = 0 := by
    rw [hS_decomp, mul_add, mul_one, posPart_add, hGk_pos,
      posPart_mul_of_posPart_eq_zero hGk_pos (posPart_negPart _), add_zero]
  have hSinv_pos : posPart (dressingInv S) = 1 := by
    ext (i : ℤ)
    by_cases hi : 0 ≤ i
    · have hc := coeff_dressingInv_eq S i (by omega : (-i).toNat ≤ 0)
      simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero] at hc
      rw [coeff_posPart, ite_eq_left_iff.mpr (fun h => absurd hi h), hc]
    · rw [coeff_posPart, ite_eq_right_iff.mpr (fun h => absurd h hi),
        coeff_one, ite_eq_right_iff.mpr (fun h => absurd h (by omega))]
  have hSinv_decomp : dressingInv S = 1 + negPart (dressingInv S) := by
    have h := Derivation.PseudoDiffOperator.posPart_add_negPart (dressingInv S)
    rw [hSinv_pos] at h; exact h.symm
  have hW_pos : posPart W = 0 := by dsimp only [W]; rw [posPart_sub, hδS_pos, hGkS_pos, sub_self]
  have hR_pos : posPart R = 0 := by
    dsimp only [R]; rw [hSinv_decomp, add_mul, one_mul, posPart_add, hW_pos,
      posPart_mul_of_posPart_eq_zero (posPart_negPart _) hW_pos, add_zero]
  have hLstar2 : δstar L = (Gk + S * R * dressingInv S) * L - L * (Gk + S * R * dressingInv S) := by
    rw [hL]
    refine derivation_kpDressedLax hδ_del hS ?_
    rw [add_mul, mul_assoc (S * R), hSinv_mul, mul_one]; exact hδS
  have hdiff : (S * R * dressingInv S) * L - L * (S * R * dressingInv S) = 0 := by
    have h := hLstar2.symm.trans hLstar
    have halg : ((Gk + S * R * dressingInv S) * L - L * (Gk + S * R * dressingInv S)) -
        (Gk * L - L * Gk) =
        (S * R * dressingInv S) * L - L * (S * R * dressingInv S) := by noncomm_ring
    rw [← halg, h, sub_self]
  exact ⟨R, hR_pos, sub_eq_zero.mp hdiff, hδS⟩

private lemma cckpLaxEval_eq_rankOne (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    {m : ℕ} (q r : Fin m → A) (u : A) :
    cckpLaxEval D intOp q r u =
      rankOneLaxEval D intOp (Sum.elim q r) (Sum.elim r q) u := by
  rw [cckpLaxEval_def, rankOneLaxEval_def, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  simp only [Sum.elim_inl, Sum.elim_inr]

private lemma cckpLaxIterEval_eq_rankOne (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    {m : ℕ} (q r : Fin m → A) (j : ℕ) (u : A) :
    cckpLaxIterEval D intOp q r j u =
      rankOneLaxIterEval D intOp (Sum.elim q r) (Sum.elim r q) j u := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [cckpLaxIterEval_succ, rankOneLaxIterEval_succ, ih, cckpLaxEval_eq_rankOne]

private lemma cckpLaxAdjEval_eq_rankOne (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    {m : ℕ} (q r : Fin m → A) (v : A) :
    cckpLaxAdjEval D intOp q r v =
      rankOneLaxAdjEval D intOp (Sum.elim q r) (Sum.elim r q) v := by
  rw [cckpLaxAdjEval_def, rankOneLaxAdjEval_def, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  simp only [Sum.elim_inl, Sum.elim_inr]

private lemma cckpLaxAdjIterEval_eq_rankOne (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    {m : ℕ} (q r : Fin m → A) (j : ℕ) (v : A) :
    cckpLaxAdjIterEval D intOp q r j v =
      rankOneLaxAdjIterEval D intOp (Sum.elim q r) (Sum.elim r q) j v := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [cckpLaxAdjIterEval_succ, rankOneLaxAdjIterEval_succ, ih, cckpLaxAdjEval_eq_rankOne]

private lemma cckpYOperator_eq_rankOne (D : Derivation ℚ A A)
    {m : ℕ} (qIter rIter qAdjIter rAdjIter : ℕ → Fin m → A) (k : ℕ) :
    cckpYOperator D qIter rIter qAdjIter rAdjIter k =
      rankOneYOperator D (fun j => Sum.elim (qIter j) (rIter j))
        (fun j => Sum.elim (rAdjIter j) (qAdjIter j)) k := by
  rw [cckpYOperator_def, rankOneYOperator_def]
  split_ifs
  · rfl
  · rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Sum.elim_inl, Sum.elim_inr, smul_add]

private lemma cckpYEval_eq_rankOne (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    {m : ℕ} (qIter rIter qAdjIter rAdjIter : ℕ → Fin m → A) (k : ℕ) (f : A) :
    cckpYEval D intOp qIter rIter qAdjIter rAdjIter k f =
      rankOneYEval D intOp (fun j => Sum.elim (qIter j) (rIter j))
        (fun j => Sum.elim (rAdjIter j) (qAdjIter j)) k f := by
  rw [cckpYEval_def, rankOneYEval_def]
  split_ifs
  · rfl
  · rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Sum.elim_inl, Sum.elim_inr, smul_add]

private lemma cckpYAdjEval_eq_rankOne (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    {m : ℕ} (qIter rIter qAdjIter rAdjIter : ℕ → Fin m → A) (k : ℕ) (g : A) :
    cckpYAdjEval D intOp qIter rIter qAdjIter rAdjIter k g =
      rankOneYAdjEval D intOp (fun j => Sum.elim (qIter j) (rIter j))
        (fun j => Sum.elim (rAdjIter j) (qAdjIter j)) k g := by
  rw [cckpYAdjEval_def, rankOneYAdjEval_def]
  split_ifs
  · rfl
  · rw [Fintype.sum_sum_type, neg_add, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Sum.elim_inl, Sum.elim_inr, neg_mul, ← smul_neg, ← smul_add]
    congr 1; abel

private lemma derivation_ckpGenerator_one {D : Derivation ℚ A A}
    {δ : TauCeti.BimoduleDerivation ℚ D.PseudoDiffOperator D.PseudoDiffOperator}
    {L M G : D.PseudoDiffOperator}
    (hL : δ L = G * L - L * G) (hM : δ M = G * M - M * G) (r : ℕ) :
    δ (ckpGenerator L M 1 r) = G * ckpGenerator L M 1 r - ckpGenerator L M 1 r * G := by
  have hLr : δ (L ^ r) = G * L ^ r - L ^ r * G := by
    induction r with
    | zero => simp [δ.map_one_eq_zero]
    | succ r ih =>
      rw [pow_succ, δ.leibniz, smul_eq_mul, op_smul_eq_mul, ih, hL]
      noncomm_ring
  rw [ckpGenerator_def, pow_one, map_sub, δ.map_smul, δ.leibniz, δ.leibniz, hM, hLr]
  simp only [mul_sub, sub_mul, smul_eq_mul, op_smul_eq_mul,
    Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
  rw [sub_sub_sub_comm, ← smul_sub]
  congr 1
  · noncomm_ring
  · congr 1; noncomm_ring

private lemma sum_elim_cckpLaxIterEval (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    {m : ℕ} (q r : Fin m → A) :
    (fun j α => rankOneLaxIterEval D intOp (Sum.elim q r) (Sum.elim r q) j (Sum.elim q r α)) =
      fun j => Sum.elim (fun i => cckpLaxIterEval D intOp q r j (q i))
        (fun i => cckpLaxIterEval D intOp q r j (r i)) := by
  funext j α
  cases α with
  | inl i => exact (cckpLaxIterEval_eq_rankOne D intOp q r j (q i)).symm
  | inr i => exact (cckpLaxIterEval_eq_rankOne D intOp q r j (r i)).symm

private lemma sum_elim_cckpLaxAdjIterEval (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    {m : ℕ} (q r : Fin m → A) :
    (fun j α => rankOneLaxAdjIterEval D intOp (Sum.elim q r) (Sum.elim r q) j
        (Sum.elim r q α)) =
      fun j => Sum.elim (fun i => cckpLaxAdjIterEval D intOp q r j (r i))
        (fun i => cckpLaxAdjIterEval D intOp q r j (q i)) := by
  funext j α
  cases α with
  | inl i => exact (cckpLaxAdjIterEval_eq_rankOne D intOp q r j (r i)).symm
  | inr i => exact (cckpLaxAdjIterEval_eq_rankOne D intOp q r j (q i)).symm

private lemma cckp_rankOne_eigenfunction_flows (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    {m : ℕ} (q r : Fin m → A) {δ : Derivation ℚ A A} {Aop : D.PseudoDiffOperator}
    (hAop_pos : formalAdjoint (posPart Aop) = -posPart Aop) {k : ℕ} (hk : Odd k)
    (hδq : ∀ i : Fin m, δ (q i) = (k : ℚ) • cckpLaxIterEval D intOp q r (k - 1) (q i) +
      cckpYEval D intOp (fun j i => cckpLaxIterEval D intOp q r j (q i))
        (fun j i => cckpLaxIterEval D intOp q r j (r i))
        (fun j i => cckpLaxAdjIterEval D intOp q r j (q i))
        (fun j i => cckpLaxAdjIterEval D intOp q r j (r i)) k (q i) +
      evalDiff (posPart Aop) (q i))
    (hδr : ∀ i : Fin m, δ (r i) = (k : ℚ) • cckpLaxIterEval D intOp q r (k - 1) (r i) +
      cckpYEval D intOp (fun j i => cckpLaxIterEval D intOp q r j (q i))
        (fun j i => cckpLaxIterEval D intOp q r j (r i))
        (fun j i => cckpLaxAdjIterEval D intOp q r j (q i))
        (fun j i => cckpLaxAdjIterEval D intOp q r j (r i)) k (r i) +
      evalDiff (posPart Aop) (r i)) :
    (∀ α, δ (Sum.elim q r α) =
      (k : ℚ) • rankOneLaxIterEval D intOp (Sum.elim q r) (Sum.elim r q) (k - 1) (Sum.elim q r α) +
        rankOneYEval D intOp
          (fun j α => rankOneLaxIterEval D intOp (Sum.elim q r) (Sum.elim r q) j (Sum.elim q r α))
          (fun j α =>
            rankOneLaxAdjIterEval D intOp (Sum.elim q r) (Sum.elim r q) j (Sum.elim r q α))
          k (Sum.elim q r α) +
        evalDiff (posPart Aop) (Sum.elim q r α)) ∧
    (∀ α, δ (Sum.elim r q α) =
      (k : ℚ) •
        rankOneLaxAdjIterEval D intOp (Sum.elim q r) (Sum.elim r q) (k - 1) (Sum.elim r q α) -
        rankOneYAdjEval D intOp
          (fun j α => rankOneLaxIterEval D intOp (Sum.elim q r) (Sum.elim r q) j (Sum.elim q r α))
          (fun j α =>
            rankOneLaxAdjIterEval D intOp (Sum.elim q r) (Sum.elim r q) j (Sum.elim r q α))
          k (Sum.elim r q α) -
        evalDiff (formalAdjoint (posPart Aop)) (Sum.elim r q α)) := by
  have hk1_pow : (-1 : ℚ) ^ (k - 1) = 1 :=
    (show Even (k - 1) by obtain ⟨t, rfl⟩ := hk; exact ⟨t, by omega⟩).neg_one_pow
  refine ⟨fun α => ?_, fun α => ?_⟩
  · rw [sum_elim_cckpLaxIterEval, sum_elim_cckpLaxAdjIterEval, ← cckpYEval_eq_rankOne]
    cases α with
    | inl i => rw [← cckpLaxIterEval_eq_rankOne]; exact hδq i
    | inr i => rw [← cckpLaxIterEval_eq_rankOne]; exact hδr i
  · rw [sum_elim_cckpLaxIterEval, sum_elim_cckpLaxAdjIterEval, ← cckpYAdjEval_eq_rankOne,
      sub_eq_add_neg ((k : ℚ) • rankOneLaxAdjIterEval D intOp _ _ (k - 1) _),
      cckpYAdjEval_neg_eq D intOp q r hk, hAop_pos, evalDiff_neg, sub_neg_eq_add]
    cases α with
    | inl i =>
      rw [← cckpLaxAdjIterEval_eq_rankOne, cckpLaxAdjIterEval_eq_neg_one_pow, hk1_pow, one_smul]
      exact hδr i
    | inr i =>
      rw [← cckpLaxAdjIterEval_eq_rankOne, cckpLaxAdjIterEval_eq_neg_one_pow, hk1_pow, one_smul]
      exact hδq i

/-- Commutativity `[δstar, δt] S = 0` between any revised constrained CKP additional symmetry
flow and any hierarchy flow `∂_{t_{2n+1}}` on wave operators `S`. -/
theorem cckp_addSymm_comm_flows (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    (hintR : ∀ a : A, D (intOp a) = a)
    (J : Ideal A) (hJ_deriv : ∀ x ∈ J, D x ∈ J) (hJ_int : ∀ x ∈ J, intOp (D x) = x)
    (hJ_intOp : ∀ x ∈ J, intOp x ∈ J)
    {δstar δt : Derivation ℚ A A}
    (hcomm_star : ∀ a : A, δstar (D a) = D (δstar a))
    (hcomm_t : ∀ a : A, δt (D a) = D (δt a))
    (hJ_t : ∀ x ∈ J, δt x ∈ J)
    {m : ℕ} (q r : Fin m → A) (hqJ : ∀ i : Fin m, q i ∈ J) (hrJ : ∀ i : Fin m, r i ∈ J)
    {S Γ : D.PseudoDiffOperator} (hS : posPart S = 1)
    (hL_eq : kpDressedLax S = cckpLax D q r)
    {k n : ℕ}
    (hSt : mapDerivation hcomm_t S = -negPart (kpDressedLax S ^ (2 * n + 1)) * S)
    (hΓt : mapDerivation hcomm_t Γ = del D ^ (2 * n + 1) * Γ - Γ * del D ^ (2 * n + 1))
    (hSstar : mapDerivation hcomm_star S =
      (-negPart (ckpGenerator (kpDressedLax S) (orlovShulmanM S Γ) 1 k) +
        cckpYOperator D
          (fun j i => cckpLaxIterEval D intOp q r j (q i))
          (fun j i => cckpLaxIterEval D intOp q r j (r i))
          (fun j i => cckpLaxAdjIterEval D intOp q r j (q i))
          (fun j i => cckpLaxAdjIterEval D intOp q r j (r i)) k) * S)
    (hqt : ∀ i : Fin m, δt (q i) = evalDiff (posPart (kpDressedLax S ^ (2 * n + 1))) (q i))
    (hrt : ∀ i : Fin m, δt (r i) = evalDiff (posPart (kpDressedLax S ^ (2 * n + 1))) (r i)) :
    mapDerivation hcomm_star (mapDerivation hcomm_t S) -
      mapDerivation hcomm_t (mapDerivation hcomm_star S) = 0 := by
  let L := kpDressedLax S
  let M := orlovShulmanM S Γ
  let Ak := ckpGenerator L M 1 k
  let iter (u : Fin m → A) (j : ℕ) (i : Fin m) := cckpLaxIterEval D intOp q r j (u i)
  let adj (u : Fin m → A) (j : ℕ) (i : Fin m) := cckpLaxAdjIterEval D intOp q r j (u i)
  let Yk := cckpYOperator D (iter q) (iter r) (adj q) (adj r) k
  let B := posPart (L ^ (2 * n + 1))
  let f : Fin m ⊕ Fin m → A := Sum.elim q r
  let g : Fin m ⊕ Fin m → A := Sum.elim r q
  have hLt : mapDerivation hcomm_t L = B * L - L * B :=
    sato_implies_kpLax (mapDerivation_del hcomm_t) hS (2 * n + 1) hSt
  have hMt : mapDerivation hcomm_t M = B * M - M * B :=
    orlovShulman_flow hS (2 * n + 1) hSt hΓt
  have hAkt : mapDerivation hcomm_t Ak = B * Ak - Ak * B :=
    derivation_ckpGenerator_one hLt hMt k
  have hLstar : mapDerivation hcomm_star L = (-negPart Ak + Yk) * L - L * (-negPart Ak + Yk) :=
    derivation_kpDressedLax (mapDerivation_del hcomm_star) hS hSstar
  have hB_comm : posPart (B * rankOneLax D f g - rankOneLax D f g * B) = 0 := by
    rw [← cckpLax_eq_rankOneLax, ← hL_eq]
    exact posPart_lax_pow_comm_lax (kpDressedLax_posPart hS) (2 * n + 1)
  have hL_adj : formalAdjoint L = -L := by
    dsimp only [L]; rw [hL_eq]; exact cckpLax_formalAdjoint D q r
  have hBadj : formalAdjoint B = -B := by
    have hpow : ∀ s : ℕ, formalAdjoint (L ^ s) = (-1 : ℚ) ^ s • L ^ s := fun s => by
      induction s with
      | zero => simp [formalAdjoint_one]
      | succ s ih =>
        rw [pow_succ, formalAdjoint_mul, ih, hL_adj, pow_succ, Algebra.mul_smul_comm, neg_mul,
          mul_neg_one, neg_smul, smul_neg, (Commute.self_pow L s).eq]
    dsimp only [B]
    rw [formalAdjoint_posPart, hpow, Odd.neg_one_pow ⟨n, rfl⟩, neg_one_smul,
      Derivation.PseudoDiffOperator.posPart_neg]
  have hfJ : ∀ α, f α ∈ J := fun α => by cases α with | inl i => exact hqJ i | inr i => exact hrJ i
  have hgJ : ∀ α, g α ∈ J := fun α => by cases α with | inl i => exact hrJ i | inr i => exact hqJ i
  have hδf : ∀ α, δt (f α) = evalDiff B (f α) := fun α => by
    cases α with | inl i => exact hqt i | inr i => exact hrt i
  have hδg : ∀ α, δt (g α) = -evalDiff (formalAdjoint B) (g α) := fun α => by
    rw [hBadj, evalDiff_neg, neg_neg]
    cases α with | inl i => exact hrt i | inr i => exact hqt i
  have hYkt : mapDerivation hcomm_t Yk = negPart (B * Yk - Yk * B) := by
    have h := mapDerivation_rankOneY_of_flow_B D intOp hintR J hJ_deriv hJ_int hJ_intOp
      hcomm_t hJ_t f g hfJ hgJ (negPart_posPart _) hB_comm hδf hδg k
    dsimp only at h
    rw [sum_elim_cckpLaxIterEval, sum_elim_cckpLaxAdjIterEval, ← cckpYOperator_eq_rankOne] at h
    exact h
  exact addSymm_comm_lax_flows (fun P => mapDerivation_negPart hcomm_star P)
    (fun P => mapDerivation_negPart hcomm_t P)
    (cckpYOperator_posPart D _ _ _ _ k) hSt hSstar hLstar hAkt hYkt

/-- Centerless `W^{cC}_{1+∞}` Lie algebra bracket on wave operators `S` of the constrained CKP
hierarchy for odd `k, l ≥ 1`: `[δ_k, δ_l] S = -2(k - l) (-(A_{1, k+l-1})_- + Y_{k+l-1}) S`. -/
theorem cckp_addSymm_wave_bracket (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    (hintR : ∀ a : A, D (intOp a) = a)
    (J : Ideal A) (hJ_deriv : ∀ x ∈ J, D x ∈ J) (hJ_int : ∀ x ∈ J, intOp (D x) = x)
    (hJ_intOp : ∀ x ∈ J, intOp x ∈ J)
    {δk δl : Derivation ℚ A A}
    (hcomm_k : ∀ a : A, δk (D a) = D (δk a))
    (hcomm_l : ∀ a : A, δl (D a) = D (δl a))
    (hJ_δk : ∀ x ∈ J, δk x ∈ J) (hJ_δl : ∀ x ∈ J, δl x ∈ J)
    {m : ℕ} (q r : Fin m → A) (hqJ : ∀ i : Fin m, q i ∈ J) (hrJ : ∀ i : Fin m, r i ∈ J)
    {S Γ : D.PseudoDiffOperator} (hS : posPart S = 1)
    (hΓ : Γ * del D - del D * Γ = -1)
    (hL_eq : kpDressedLax S = cckpLax D q r)
    (hM_adj : formalAdjoint (orlovShulmanM S Γ) = orlovShulmanM S Γ)
    {k l : ℕ} (hk : Odd k) (hl : Odd l)
    (hSk : mapDerivation hcomm_k S =
      (-negPart (ckpGenerator (kpDressedLax S) (orlovShulmanM S Γ) 1 k) +
        cckpYOperator D
          (fun j i => cckpLaxIterEval D intOp q r j (q i))
          (fun j i => cckpLaxIterEval D intOp q r j (r i))
          (fun j i => cckpLaxAdjIterEval D intOp q r j (q i))
          (fun j i => cckpLaxAdjIterEval D intOp q r j (r i)) k) * S)
    (hSl : mapDerivation hcomm_l S =
      (-negPart (ckpGenerator (kpDressedLax S) (orlovShulmanM S Γ) 1 l) +
        cckpYOperator D
          (fun j i => cckpLaxIterEval D intOp q r j (q i))
          (fun j i => cckpLaxIterEval D intOp q r j (r i))
          (fun j i => cckpLaxAdjIterEval D intOp q r j (q i))
          (fun j i => cckpLaxAdjIterEval D intOp q r j (r i)) l) * S)
    (hΓk : mapDerivation hcomm_k Γ = 0)
    (hΓl : mapDerivation hcomm_l Γ = 0)
    (hδkq : ∀ i : Fin m, δk (q i) =
      (k : ℚ) • cckpLaxIterEval D intOp q r (k - 1) (q i) +
        cckpYEval D intOp
          (fun j i => cckpLaxIterEval D intOp q r j (q i))
          (fun j i => cckpLaxIterEval D intOp q r j (r i))
          (fun j i => cckpLaxAdjIterEval D intOp q r j (q i))
          (fun j i => cckpLaxAdjIterEval D intOp q r j (r i)) k (q i) +
        evalDiff (posPart (ckpGenerator (kpDressedLax S) (orlovShulmanM S Γ) 1 k)) (q i))
    (hδkr : ∀ i : Fin m, δk (r i) =
      (k : ℚ) • cckpLaxIterEval D intOp q r (k - 1) (r i) +
        cckpYEval D intOp
          (fun j i => cckpLaxIterEval D intOp q r j (q i))
          (fun j i => cckpLaxIterEval D intOp q r j (r i))
          (fun j i => cckpLaxAdjIterEval D intOp q r j (q i))
          (fun j i => cckpLaxAdjIterEval D intOp q r j (r i)) k (r i) +
        evalDiff (posPart (ckpGenerator (kpDressedLax S) (orlovShulmanM S Γ) 1 k)) (r i))
    (hδlq : ∀ i : Fin m, δl (q i) =
      (l : ℚ) • cckpLaxIterEval D intOp q r (l - 1) (q i) +
        cckpYEval D intOp
          (fun j i => cckpLaxIterEval D intOp q r j (q i))
          (fun j i => cckpLaxIterEval D intOp q r j (r i))
          (fun j i => cckpLaxAdjIterEval D intOp q r j (q i))
          (fun j i => cckpLaxAdjIterEval D intOp q r j (r i)) l (q i) +
        evalDiff (posPart (ckpGenerator (kpDressedLax S) (orlovShulmanM S Γ) 1 l)) (q i))
    (hδlr : ∀ i : Fin m, δl (r i) =
      (l : ℚ) • cckpLaxIterEval D intOp q r (l - 1) (r i) +
        cckpYEval D intOp
          (fun j i => cckpLaxIterEval D intOp q r j (q i))
          (fun j i => cckpLaxIterEval D intOp q r j (r i))
          (fun j i => cckpLaxAdjIterEval D intOp q r j (q i))
          (fun j i => cckpLaxAdjIterEval D intOp q r j (r i)) l (r i) +
        evalDiff (posPart (ckpGenerator (kpDressedLax S) (orlovShulmanM S Γ) 1 l)) (r i)) :
    mapDerivation hcomm_k (mapDerivation hcomm_l S) -
      mapDerivation hcomm_l (mapDerivation hcomm_k S) =
    (-2 * ((k : ℤ) - l) : ℚ) •
      ((-negPart (ckpGenerator (kpDressedLax S) (orlovShulmanM S Γ) 1 (k + l - 1)) +
        cckpYOperator D
          (fun j i => cckpLaxIterEval D intOp q r j (q i))
          (fun j i => cckpLaxIterEval D intOp q r j (r i))
          (fun j i => cckpLaxAdjIterEval D intOp q r j (q i))
          (fun j i => cckpLaxAdjIterEval D intOp q r j (r i)) (k + l - 1)) * S) := by
  let L := kpDressedLax S
  let M := orlovShulmanM S Γ
  let Ak := ckpGenerator L M 1 k
  let Al := ckpGenerator L M 1 l
  let iter (u : Fin m → A) (j : ℕ) (i : Fin m) := cckpLaxIterEval D intOp q r j (u i)
  let adj (u : Fin m → A) (j : ℕ) (i : Fin m) := cckpLaxAdjIterEval D intOp q r j (u i)
  let Yk := cckpYOperator D (iter q) (iter r) (adj q) (adj r) k
  let Yl := cckpYOperator D (iter q) (iter r) (adj q) (adj r) l
  let f : Fin m ⊕ Fin m → A := Sum.elim q r
  let g : Fin m ⊕ Fin m → A := Sum.elim r q
  have hLM : L * M - M * L = 1 := orlovShulman_comm_lax hS hΓ
  have hL_adj : formalAdjoint L = -L := by
    dsimp only [L]; rw [hL_eq]; exact cckpLax_formalAdjoint D q r
  have hAk_comm :
      Ak * rankOneLax D f g - rankOneLax D f g * Ak = (-2 : ℚ) • rankOneLax D f g ^ k := by
    rw [← cckpLax_eq_rankOneLax, ← hL_eq]; exact ckpGenerator_one_comm_lax hLM hk
  have hAl_comm :
      Al * rankOneLax D f g - rankOneLax D f g * Al = (-2 : ℚ) • rankOneLax D f g ^ l := by
    rw [← cckpLax_eq_rankOneLax, ← hL_eq]; exact ckpGenerator_one_comm_lax hLM hl
  have hAk_pos : formalAdjoint (posPart Ak) = -posPart Ak :=
    ckpGenerator_posPart_formalAdjoint hL_adj hM_adj 1 k
  have hAl_pos : formalAdjoint (posPart Al) = -posPart Al :=
    ckpGenerator_posPart_formalAdjoint hL_adj hM_adj 1 l
  have hLk : mapDerivation hcomm_k L = (-negPart Ak + Yk) * L - L * (-negPart Ak + Yk) :=
    derivation_kpDressedLax (mapDerivation_del hcomm_k) hS hSk
  have hMk : mapDerivation hcomm_k M = (-negPart Ak + Yk) * M - M * (-negPart Ak + Yk) :=
    derivation_orlovShulmanM hS hSk hΓk
  have hAk_Al : mapDerivation hcomm_k Al = (-negPart Ak + Yk) * Al - Al * (-negPart Ak + Yk) :=
    derivation_ckpGenerator_one hLk hMk l
  have hLl : mapDerivation hcomm_l L = (-negPart Al + Yl) * L - L * (-negPart Al + Yl) :=
    derivation_kpDressedLax (mapDerivation_del hcomm_l) hS hSl
  have hMl : mapDerivation hcomm_l M = (-negPart Al + Yl) * M - M * (-negPart Al + Yl) :=
    derivation_orlovShulmanM hS hSl hΓl
  have hAl_Ak : mapDerivation hcomm_l Ak = (-negPart Al + Yl) * Ak - Ak * (-negPart Al + Yl) :=
    derivation_ckpGenerator_one hLl hMl k
  have hfJ : ∀ α, f α ∈ J := fun α => by cases α with | inl i => exact hqJ i | inr i => exact hrJ i
  have hgJ : ∀ α, g α ∈ J := fun α => by cases α with | inl i => exact hrJ i | inr i => exact hqJ i
  obtain ⟨hδkf, hδkg⟩ := cckp_rankOne_eigenfunction_flows D intOp q r hAk_pos hk hδkq hδkr
  obtain ⟨hδlf, hδlg⟩ := cckp_rankOne_eigenfunction_flows D intOp q r hAl_pos hl hδlq hδlr
  have hYcurv := rankOneY_curvature D intOp hintR J hJ_deriv hJ_int hJ_intOp
    hcomm_k hcomm_l hJ_δk hJ_δl f g hfJ hgJ hk hl hAk_comm hAl_comm hδkf hδkg hδlf hδlg
  dsimp only at hYcurv
  rw [sum_elim_cckpLaxIterEval, sum_elim_cckpLaxAdjIterEval, ← cckpYOperator_eq_rankOne,
    ← cckpYOperator_eq_rankOne, ← cckpYOperator_eq_rankOne] at hYcurv
  exact addSymm_wave_bracket_of_generator_curv
    (fun P => mapDerivation_negPart hcomm_k P)
    (fun P => mapDerivation_negPart hcomm_l P)
    (ckpGenerator L M 1)
    (cckpYOperator_posPart D _ _ _ _ k)
    (cckpYOperator_posPart D _ _ _ _ l)
    (ckpGenerator_one_bracket hLM hk hl) hSk hSl hAk_Al hAl_Ak hYcurv

end ConstrainedCKPSymmetries

end Papers.arxiv_1007_2701
