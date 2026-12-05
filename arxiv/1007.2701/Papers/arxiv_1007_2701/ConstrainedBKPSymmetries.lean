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

public import Papers.arxiv_1007_2701.ConstrainedBKPLax
public import Papers.arxiv_1007_2701.ConstrainedCurvature

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Additional Symmetries of the Constrained BKP Hierarchy

This module formalizes the additional symmetry flows, eigenfunction variations, wave-operator
actions, flow commutativity, and centerless `W^{cB}_{1+∞}` Lie bracket for the constrained BKP
hierarchy using standard Lean axioms.

## Main declarations

- `cbkp_orig_addSymm_negPart`: negative-part projection for the uncorrected BKP flow.
- `comm_rankOneSum_cbkpLax_negPart`: rank-one commutator `[X, L]_-` with the cBKP Lax operator `L`.
- `comm_cbkpYOperator_cbkpLax_negPart`: explicit expansion of `[Y_k, L]_-` for odd `k ≥ 1`.
- `cbkp_addSymm_eigenfunctions`, `cbkp_addSymm_eigenfunctions_of_dressing`, and
  `cbkp_addSymm_deriv_compat`: consistent additional symmetry flows on `q_i, r_i` and
  compatibility with `q_{i,x}, r_{i,x}`.
- `cbkp_addSymm_wave_action` and `cbkp_addSymm_wave_action_converse`: wave-operator action
  `∂_k^* S = (-(A_{1,k})_- + Y_k) S` and its converse up to right constant dressing.
- `cbkp_addSymm_comm_flows`: commutativity `[∂_k^*, ∂_{t_{2n+1}}] = 0` on wave operators.
- `cbkp_addSymm_wave_bracket`: centerless `W^{cB}_{1+∞}` Lie bracket on wave operators.

## Source correspondence

- `main.tex` (`arXiv:1007.2701v1`): Section 4 (eq. (4.4), Lemma 4.4,
  `[Y_k, L]_-` display, Theorem 4.1 / eqs. (4.12)–(4.15), Remark 4.1, Corollary 4.1 / eq. (4.16),
  Theorem 4.2 / eq. (4.17), and Theorem 4.3, lines 703–712 and 819–914).

## Formalization Notes

- Unnumbered `[Y_k, L]_-` display (`main.tex:844`): printed outer minus sign on the `Y_k^*` tail
  is repaired to `+`, matching Lemma 4.4 (`main.tex:827–828`) and `main.tex:869–870`
  (`erratum_main844_yk_comm_counterexample` in `ExamplesAndErrata.lean`).
- Theorem 4.1 (`main.tex:848–875`, eqs. (4.12), (4.14), (4.15)): printed signs on `-(A_{1,k})_+`
  in eq. (4.12) and `-(L^*)^{k-1}` / `+(A_{1,k})_+^*` in eqs. (4.14)–(4.15) are repaired to match
  eq. (4.5) and Remark 4.1 (`erratum_thm41_eq41{2,4,5}_counterexample` in `ExamplesAndErrata.lean`).
- Generator index typo in `main.tex:708` (`M^m L^l` copied from eq. (2.23) instead of `M L^k`):
  see `README.md#formalization-notes`.
-/

public section

universe u

namespace Papers.arxiv_1007_2701

open Derivation.PseudoDiffOperator

section CBKPSymmetries

variable {A : Type u} [CommRing A] [Algebra ℚ A]

private lemma intOp_mul_deriv (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    {u v : A} (huv : intOp (D (u * v)) = u * v) :
    intOp (u * D v) = u * v - intOp (D u * v) := by
  have hleib : D (u * v) = D u * v + u * D v := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm v, add_comm]
  exact eq_sub_of_add_eq' (by rw [← map_add, ← hleib, huv])

/-- Rank-one commutator decomposition `[X, L]_-` for `L = cbkpLax D q r` and
`X = ∑_{κ} M_κ ∂⁻¹ N_κ`:
`[X, L]_- = ∑_{κ} (-L(M_κ) ∂⁻¹ N_κ + M_κ ∂⁻¹ L^*(N_κ)) + ∑_{i=1}^m (X(q_i) ∂⁻¹ r_{i,x} -
X(r_i) ∂⁻¹ q_{i,x} - q_i ∂⁻¹ X^*(r_{i,x}) + r_i ∂⁻¹ X^*(q_{i,x}))`. -/
theorem comm_rankOneSum_cbkpLax_negPart (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    (hintR : ∀ a : A, D (intOp a) = a)
    {m : ℕ} (q r : Fin m → A)
    {κ : Type*} [Fintype κ] (M N : κ → A) :
    let L := cbkpLax D q r
    let X := ∑ k : κ, rankOneOp D (M k) (N k)
    let X_eval : A → A := fun f => ∑ k : κ, M k * intOp (N k * f)
    let Xadj_eval : A → A := fun g => -∑ k : κ, N k * intOp (M k * g)
    negPart (X * L - L * X) =
      ∑ k : κ,
        (-rankOneOp D (cbkpLaxEval D intOp q r (M k)) (N k) +
          rankOneOp D (M k) (cbkpLaxAdjEval D intOp q r (N k))) +
      ∑ i : Fin m,
        (rankOneOp D (X_eval (q i)) (D (r i)) - rankOneOp D (X_eval (r i)) (D (q i)) -
          rankOneOp D (q i) (Xadj_eval (D (r i))) +
          rankOneOp D (r i) (Xadj_eval (D (q i)))) := by
  intro L X X_eval Xadj_eval
  let f : Fin m ⊕ Fin m → A := Sum.elim q (fun i => -r i)
  let g : Fin m ⊕ Fin m → A := Sum.elim (fun i => D (r i)) (fun i => D (q i))
  let Uf : κ → Fin m ⊕ Fin m → A := fun k α =>
    Sum.elim (fun i => intOp (N k * q i)) (fun i => -intOp (N k * r i)) α
  let Vg : κ → Fin m ⊕ Fin m → A := fun k α =>
    Sum.elim (fun i => intOp (M k * D (r i))) (fun i => intOp (M k * D (q i))) α
  have hmain := comm_rankOneSum_rankOneLax_negPart D f g M N Uf
    (fun k α => by
      cases α with
      | inl i => exact hintR _
      | inr i => dsimp [Uf, f]; rw [map_neg, hintR, mul_neg])
    Vg (fun k α => by cases α with | inl i => exact hintR _ | inr i => exact hintR _)
  dsimp only at hmain
  rw [← cbkpLax_eq_rankOneLax] at hmain
  have hLM : ∀ k : κ, D (M k) + ∑ α : Fin m ⊕ Fin m, f α * Vg k α =
      cbkpLaxEval D intOp q r (M k) := fun k => by
    rw [Fintype.sum_sum_type, cbkpLaxEval_def, ← Finset.sum_add_distrib]
    simp only [f, Vg, Sum.elim_inl, Sum.elim_inr, neg_mul, sub_eq_add_neg]
    exact congrArg (D (M k) + ·) (Finset.sum_congr rfl fun i _ => by simp_rw [mul_comm (M k)])
  have hLadjN : ∀ k : κ, -D (N k) - ∑ α : Fin m ⊕ Fin m, g α * Uf k α =
      cbkpLaxAdjEval D intOp q r (N k) := fun k => by
    rw [Fintype.sum_sum_type, cbkpLaxAdjEval_def, sub_eq_add_neg, neg_add,
      ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    simp only [g, Uf, Sum.elim_inl, Sum.elim_inr, mul_neg, neg_neg]
    exact congrArg (-D (N k) + ·)
      (Finset.sum_congr rfl fun i _ => by simp_rw [mul_comm (N k), neg_mul])
  have hsum2 :
      (∑ α : Fin m ⊕ Fin m,
        (rankOneOp D (∑ k : κ, M k * Uf k α) (g α) -
          rankOneOp D (f α) (-∑ k : κ, N k * Vg k α))) =
      ∑ i : Fin m,
        (rankOneOp D (X_eval (q i)) (D (r i)) - rankOneOp D (X_eval (r i)) (D (q i)) -
          rankOneOp D (q i) (Xadj_eval (D (r i))) +
          rankOneOp D (r i) (Xadj_eval (D (q i)))) := by
    rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [f, g, Uf, Vg, Sum.elim_inl, Sum.elim_inr, mul_neg, Finset.sum_neg_distrib,
      rankOneOp_neg_left D, X_eval, Xadj_eval]
    abel
  rw [hmain, hsum2]
  refine congrArg (· + _) (Finset.sum_congr rfl fun k _ => ?_)
  rw [hLM k, hLadjN k]

private lemma cbkpYOperator_telescoping {M : Type*} [AddCommGroup M] [Module ℚ M]
    (T : ℕ → M) {k : ℕ} (hk : 3 ≤ k) :
    (∑ j ∈ Finset.range (k - 1),
      ((2 * (j : ℚ) - ((k - 2 : ℕ) : ℚ))) • (-T j + T (j + 1))) =
    (-2 : ℚ) • (∑ j ∈ Finset.range k, T j) + (k : ℚ) • T 0 + (k : ℚ) • T (k - 1) := by
  let c : ℕ → ℚ := fun j => 2 * (j : ℚ) - ((k - 2 : ℕ) : ℚ)
  have hk1 : k - 1 = (k - 2) + 1 := by omega
  have hk_eq : k = ((k - 2) + 1) + 1 := by omega
  simp_rw [smul_add, smul_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  have hshift1 : (∑ j ∈ Finset.range (k - 1), c j • T (j + 1)) =
      (∑ j ∈ Finset.range (k - 2), c j • T (j + 1)) + c (k - 2) • T (k - 1) := by
    rw [hk1, Finset.sum_range_succ, show (k - 2) + 1 = k - 1 by omega]
  have hshift2 : (∑ j ∈ Finset.range (k - 1), c j • T j) =
      (∑ j ∈ Finset.range (k - 2), c (j + 1) • T (j + 1)) + c 0 • T 0 := by
    rw [hk1, Finset.sum_range_succ']
  have hsumT : (∑ j ∈ Finset.range k, T j) =
      (∑ j ∈ Finset.range (k - 2), T (j + 1)) + T 0 + T (k - 1) := by
    conv_lhs =>
      rw [hk_eq, Finset.sum_range_succ, Finset.sum_range_succ',
        show (k - 2) + 1 = k - 1 by omega]
  have hmid : -(∑ j ∈ Finset.range (k - 2), c (j + 1) • T (j + 1)) +
      (∑ j ∈ Finset.range (k - 2), c j • T (j + 1)) =
      ∑ j ∈ Finset.range (k - 2), (-2 : ℚ) • T (j + 1) := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [c]; rw [← neg_smul, ← add_smul]; congr 1; push_cast; ring
  have hcast_k : ((k - 2 : ℕ) : ℚ) = (k : ℚ) - 2 := by
    rw [Nat.cast_sub (by omega : 2 ≤ k)]; push_cast; ring
  change -(∑ j ∈ Finset.range (k - 1), c j • T j) +
      (∑ j ∈ Finset.range (k - 1), c j • T (j + 1)) = _
  rw [hshift1, hshift2, hsumT, smul_add, smul_add, Finset.smul_sum, neg_add]
  have hrearr : (-(∑ j ∈ Finset.range (k - 2), c (j + 1) • T (j + 1)) + -(c 0 • T 0)) +
      ((∑ j ∈ Finset.range (k - 2), c j • T (j + 1)) + c (k - 2) • T (k - 1)) =
      (-(∑ j ∈ Finset.range (k - 2), c (j + 1) • T (j + 1)) +
        ∑ j ∈ Finset.range (k - 2), c j • T (j + 1)) +
      (-(c 0 • T 0) + c (k - 2) • T (k - 1)) := by abel
  rw [hrearr, hmid]
  have h0 : -(c 0 • T 0) = (-2 : ℚ) • T 0 + (k : ℚ) • T 0 := by
    dsimp only [c]; rw [hcast_k, ← neg_smul, ← add_smul]; congr 1; push_cast; ring
  have hlast : c (k - 2) • T (k - 1) = (-2 : ℚ) • T (k - 1) + (k : ℚ) • T (k - 1) := by
    dsimp only [c]; rw [hcast_k, ← add_smul]; congr 1; ring
  rw [h0, hlast]; abel

private lemma cbkpYOperator_comm_diag_sum (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    {m : ℕ} (q r : Fin m → A) {k : ℕ} (hk3 : 3 ≤ k) (i : Fin m) :
    (∑ j ∈ Finset.range (k - 1),
      (-rankOneOp D (cbkpLaxEval D intOp q r
          (((2 * (j : ℚ) - ((k - 2 : ℕ) : ℚ))) •
            cbkpLaxIterEval D intOp q r (k - 2 - j) (q i)))
          (cbkpLaxAdjIterEval D intOp q r j (D (r i))) +
        rankOneOp D (((2 * (j : ℚ) - ((k - 2 : ℕ) : ℚ))) •
            cbkpLaxIterEval D intOp q r (k - 2 - j) (q i))
          (cbkpLaxAdjEval D intOp q r (cbkpLaxAdjIterEval D intOp q r j (D (r i)))))) +
    (∑ j ∈ Finset.range (k - 1),
      (-rankOneOp D (cbkpLaxEval D intOp q r
          (-((2 * (j : ℚ) - ((k - 2 : ℕ) : ℚ))) •
            cbkpLaxIterEval D intOp q r (k - 2 - j) (r i)))
          (cbkpLaxAdjIterEval D intOp q r j (D (q i))) +
        rankOneOp D (-((2 * (j : ℚ) - ((k - 2 : ℕ) : ℚ))) •
            cbkpLaxIterEval D intOp q r (k - 2 - j) (r i))
          (cbkpLaxAdjEval D intOp q r (cbkpLaxAdjIterEval D intOp q r j (D (q i)))))) =
    (-2 : ℚ) • ∑ j ∈ Finset.range k,
      (rankOneOp D (cbkpLaxIterEval D intOp q r (k - 1 - j) (q i))
          (cbkpLaxAdjIterEval D intOp q r j (D (r i))) -
        rankOneOp D (cbkpLaxIterEval D intOp q r (k - 1 - j) (r i))
          (cbkpLaxAdjIterEval D intOp q r j (D (q i)))) +
    (k : ℚ) •
      (rankOneOp D (cbkpLaxIterEval D intOp q r (k - 1) (q i)) (D (r i)) -
        rankOneOp D (cbkpLaxIterEval D intOp q r (k - 1) (r i)) (D (q i))) +
    (k : ℚ) •
      (rankOneOp D (q i) (cbkpLaxAdjIterEval D intOp q r (k - 1) (D (r i))) -
        rankOneOp D (r i) (cbkpLaxAdjIterEval D intOp q r (k - 1) (D (q i)))) := by
  let T : ℕ → D.PseudoDiffOperator := fun j =>
    rankOneOp D (cbkpLaxIterEval D intOp q r (k - 1 - j) (q i))
      (cbkpLaxAdjIterEval D intOp q r j (D (r i))) -
    rankOneOp D (cbkpLaxIterEval D intOp q r (k - 1 - j) (r i))
      (cbkpLaxAdjIterEval D intOp q r j (D (q i)))
  rw [← Finset.sum_add_distrib]
  have hterm : ∀ j ∈ Finset.range (k - 1),
      (-rankOneOp D (cbkpLaxEval D intOp q r
          (((2 * (j : ℚ) - ((k - 2 : ℕ) : ℚ))) •
            cbkpLaxIterEval D intOp q r (k - 2 - j) (q i)))
          (cbkpLaxAdjIterEval D intOp q r j (D (r i))) +
        rankOneOp D (((2 * (j : ℚ) - ((k - 2 : ℕ) : ℚ))) •
            cbkpLaxIterEval D intOp q r (k - 2 - j) (q i))
          (cbkpLaxAdjEval D intOp q r (cbkpLaxAdjIterEval D intOp q r j (D (r i))))) +
      (-rankOneOp D (cbkpLaxEval D intOp q r
          (-((2 * (j : ℚ) - ((k - 2 : ℕ) : ℚ))) •
            cbkpLaxIterEval D intOp q r (k - 2 - j) (r i)))
          (cbkpLaxAdjIterEval D intOp q r j (D (q i))) +
        rankOneOp D (-((2 * (j : ℚ) - ((k - 2 : ℕ) : ℚ))) •
            cbkpLaxIterEval D intOp q r (k - 2 - j) (r i))
          (cbkpLaxAdjEval D intOp q r (cbkpLaxAdjIterEval D intOp q r j (D (q i))))) =
      ((2 * (j : ℚ) - ((k - 2 : ℕ) : ℚ))) • (-T j + T (j + 1)) := fun j hj => by
    have hj_lt : j < k - 1 := Finset.mem_range.mp hj
    have hidx : (k - 2 - j) + 1 = k - 1 - j := by omega
    have hidx' : k - 2 - j = k - 1 - (j + 1) := by omega
    simp only [T, cbkpLaxEval_smul, rankOneOp_smul_left D, ← cbkpLaxIterEval_succ,
      ← cbkpLaxAdjIterEval_succ, hidx]
    rw [hidx']
    module
  rw [Finset.sum_congr rfl hterm, cbkpYOperator_telescoping T hk3]
  simp only [T, Nat.sub_zero, cbkpLaxAdjIterEval_zero, Nat.sub_self, cbkpLaxIterEval_zero]

/-- Negative-part commutator `[Y_k, L]_-` for `L = cbkpLax D q r` and `Y_k = cbkpYOperator` for
odd `k ≥ 1`, decomposing `negPart (Yk * L - L * Yk)` into `-2 (L^k)_-`, degree-`(k - 1)` endpoint
terms, and rank-one terms evaluated via `cbkpYEval` and `-cbkpYAdjEval`. -/
theorem comm_cbkpYOperator_cbkpLax_negPart (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    (hintR : ∀ a : A, D (intOp a) = a)
    (J : Ideal A) (hJ_deriv : ∀ x ∈ J, D x ∈ J) (hJ_int : ∀ x ∈ J, intOp (D x) = x)
    (hJ_intOp : ∀ x ∈ J, intOp x ∈ J)
    {m : ℕ} (q r : Fin m → A) (hqJ : ∀ i : Fin m, q i ∈ J) (hrJ : ∀ i : Fin m, r i ∈ J)
    {k : ℕ} (hk : Odd k) :
    let L := cbkpLax D q r
    let Yk := cbkpYOperator D intOp q r k
    negPart (Yk * L - L * Yk) =
      (-2 : ℚ) • negPart (L ^ k) +
      (k : ℚ) • ∑ i : Fin m,
        (rankOneOp D (cbkpLaxIterEval D intOp q r (k - 1) (q i)) (D (r i)) -
          rankOneOp D (cbkpLaxIterEval D intOp q r (k - 1) (r i)) (D (q i))) +
      (k : ℚ) • ∑ i : Fin m,
        (rankOneOp D (q i) (cbkpLaxAdjIterEval D intOp q r (k - 1) (D (r i))) -
          rankOneOp D (r i) (cbkpLaxAdjIterEval D intOp q r (k - 1) (D (q i)))) +
      ∑ i : Fin m,
        (rankOneOp D (cbkpYEval D intOp q r k (q i)) (D (r i)) -
          rankOneOp D (cbkpYEval D intOp q r k (r i)) (D (q i))) +
      ∑ i : Fin m,
        (rankOneOp D (q i) (-cbkpYAdjEval D intOp q r k (D (r i))) -
          rankOneOp D (r i) (-cbkpYAdjEval D intOp q r k (D (q i)))) := by
  intro L Yk
  by_cases hk3 : k < 3
  · have hk1 : k = 1 := by obtain ⟨t, rfl⟩ := hk; omega
    subst hk1
    have hY1 : Yk = 0 := by simp [Yk, cbkpYOperator_def]
    have hYe1 : ∀ f : A, cbkpYEval D intOp q r 1 f = 0 := fun _ => by simp [cbkpYEval_def]
    have hYa1 : ∀ g : A, cbkpYAdjEval D intOp q r 1 g = 0 := fun _ => by simp [cbkpYAdjEval_def]
    simp only [L, cbkpLax_negPart, hY1, hYe1, hYa1, zero_mul, mul_zero, sub_self,
      Derivation.PseudoDiffOperator.negPart_zero, pow_one, Nat.sub_self, cbkpLaxIterEval_zero,
      cbkpLaxAdjIterEval_zero, one_smul, neg_zero, rankOneOp_zero_left D,
      rankOneOp_zero_right D, Nat.cast_one, Finset.sum_const_zero, add_zero]
    rw [neg_smul, two_smul]; abel
  · have hk3' : 3 ≤ k := by omega
    let κ := Fin m × Fin (k - 1) ⊕ Fin m × Fin (k - 1)
    let M : κ → A := Sum.elim
      (fun p => ((2 * (p.2.1 : ℚ) - ((k - 2 : ℕ) : ℚ))) •
        cbkpLaxIterEval D intOp q r (k - 2 - p.2.1) (q p.1))
      (fun p => -((2 * (p.2.1 : ℚ) - ((k - 2 : ℕ) : ℚ))) •
        cbkpLaxIterEval D intOp q r (k - 2 - p.2.1) (r p.1))
    let N : κ → A := Sum.elim
      (fun p => cbkpLaxAdjIterEval D intOp q r p.2.1 (D (r p.1)))
      (fun p => cbkpLaxAdjIterEval D intOp q r p.2.1 (D (q p.1)))
    have hsum_κ : ∀ {β : Type u} [AddCommMonoid β]
        (F : (Fin m × Fin (k - 1)) ⊕ (Fin m × Fin (k - 1)) → β), (∑ p, F p) =
          ∑ i : Fin m, ∑ j : Fin (k - 1), (F (Sum.inl (i, j)) + F (Sum.inr (i, j))) := by
      intro β _ F
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => (Finset.sum_add_distrib).symm
    have hYk_sum : Yk = ∑ p : κ, rankOneOp D (M p) (N p) := by
      dsimp only [Yk, κ]
      rw [cbkpYOperator_def, ite_eq_right_iff.mpr (fun h => absurd h hk3), hsum_κ]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [M, N]; simp only [Sum.elim_inl, Sum.elim_inr]
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [neg_smul, rankOneOp_neg_left D, rankOneOp_smul_left D, sub_eq_add_neg,
        smul_add, smul_neg]
    have hcomm := comm_rankOneSum_cbkpLax_negPart D intOp hintR q r M N
    dsimp only at hcomm
    rw [← hYk_sum] at hcomm
    have hX_eval : ∀ f : A, (∑ p : κ, M p * intOp (N p * f)) = cbkpYEval D intOp q r k f :=
      fun f => by
      dsimp only [κ]
      rw [cbkpYEval_def, ite_eq_right_iff.mpr (fun h => absurd h hk3), hsum_κ]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [M, N]; simp only [Sum.elim_inl, Sum.elim_inr]
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [neg_smul, neg_mul, smul_mul_assoc, sub_eq_add_neg, smul_add, smul_neg]
    have hXadj_eval : ∀ g : A,
        (-∑ p : κ, N p * intOp (M p * g)) = cbkpYAdjEval D intOp q r k g := fun g => by
      dsimp only [κ]
      rw [cbkpYAdjEval_def, ite_eq_right_iff.mpr (fun h => absurd h hk3), hsum_κ,
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [M, N]; simp only [Sum.elim_inl, Sum.elim_inr]
      rw [← Finset.sum_neg_distrib, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [neg_smul, smul_mul_assoc, neg_mul, map_smul, map_neg, mul_smul_comm, mul_neg,
        neg_add, neg_neg, smul_add, smul_neg]
    have hfirst :
        (∑ p : κ,
          (-rankOneOp D (cbkpLaxEval D intOp q r (M p)) (N p) +
            rankOneOp D (M p) (cbkpLaxAdjEval D intOp q r (N p)))) =
        (-2 : ℚ) • negPart (L ^ k) +
        (k : ℚ) • ∑ i : Fin m,
          (rankOneOp D (cbkpLaxIterEval D intOp q r (k - 1) (q i)) (D (r i)) -
            rankOneOp D (cbkpLaxIterEval D intOp q r (k - 1) (r i)) (D (q i))) +
        (k : ℚ) • ∑ i : Fin m,
          (rankOneOp D (q i) (cbkpLaxAdjIterEval D intOp q r (k - 1) (D (r i))) -
            rankOneOp D (r i) (cbkpLaxAdjIterEval D intOp q r (k - 1) (D (q i)))) := by
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type,
        ← Finset.sum_add_distrib,
        cbkpLax_pow_negPart D intOp hintR J hJ_deriv hJ_int hJ_intOp q r hqJ hrJ (by omega),
        Finset.smul_sum, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [M, N, Sum.elim_inl, Sum.elim_inr]
      have hdiag := cbkpYOperator_comm_diag_sum D intOp q r hk3' i
      rw [← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range,
        ← Fin.sum_univ_eq_sum_range] at hdiag
      rw [← Fin.sum_univ_eq_sum_range]
      exact hdiag
    rw [hcomm, hfirst]
    simp_rw [hX_eval, hXadj_eval]
    rw [add_assoc ((-2 : ℚ) • negPart (L ^ k) + _ + _), ← Finset.sum_add_distrib]
    simp only [rankOneOp_neg_right D, sub_eq_add_neg, neg_neg, add_assoc]

/-- Helper: `[A_{1,k}, L] = -2 L^k` for `A_{1,k} = M L^k - (-1)^k L^{k-1} M L`, `[L, M] = 1`, and
`Odd k`. -/
theorem bkpGenerator_one_comm_lax {D : Derivation ℚ A A} {L M : D.PseudoDiffOperator}
    (hLM : L * M - M * L = 1) {k : ℕ} (hk : Odd k) :
    (M * L ^ k - (-1 : ℚ) ^ k • (L ^ (k - 1) * M * L)) * L -
      L * (M * L ^ k - (-1 : ℚ) ^ k • (L ^ (k - 1) * M * L)) = (-2 : ℚ) • L ^ k := by
  have hk_neg : (-1 : ℚ) ^ k = -1 := hk.neg_one_pow
  simp only [hk_neg, neg_smul, one_smul, sub_neg_eq_add]
  have hLk : L ^ (k - 1) * L = L ^ k := by rw [← pow_succ, Nat.sub_add_cancel hk.pos]
  have hML : M * L = L * M - 1 := eq_sub_of_add_eq (by rw [← hLM]; abel)
  have hrew : M * L ^ k + L ^ (k - 1) * M * L = M * L ^ k + L ^ k * M - L ^ (k - 1) := by
    calc
      M * L ^ k + L ^ (k - 1) * M * L = M * L ^ k + L ^ (k - 1) * (M * L) := by rw [mul_assoc]
      _ = M * L ^ k + L ^ (k - 1) * (L * M - 1) := by rw [hML]
      _ = M * L ^ k + (L ^ (k - 1) * L) * M - L ^ (k - 1) := by noncomm_ring
      _ = M * L ^ k + L ^ k * M - L ^ (k - 1) := by rw [hLk]
  rw [hrew]
  have hcomm_Lk : L ^ k * L = L * L ^ k := by rw [← pow_succ, ← pow_succ']
  have hcomm_Lkm : L ^ (k - 1) * L = L * L ^ (k - 1) := by rw [← pow_succ, ← pow_succ']
  have halg : (M * L ^ k + L ^ k * M - L ^ (k - 1)) * L -
      L * (M * L ^ k + L ^ k * M - L ^ (k - 1)) =
      -(L * M - M * L) * L ^ k - L ^ k * (L * M - M * L) +
        ((L ^ k * L - L * L ^ k) * M + M * (L ^ k * L - L * L ^ k) -
          (L ^ (k - 1) * L - L * L ^ (k - 1))) := by noncomm_ring
  rw [halg, hLM, hcomm_Lk, hcomm_Lkm]
  simp only [sub_self, mul_zero, zero_mul, add_zero, neg_mul, one_mul, mul_one]
  module

/-- Negative part of the uncorrected constrained BKP flow bracket:
`([-(A_k)_-, L])_- = [(A_k)_+, L]_- + 2 (L^k)_-` whenever `[A_k, L] = -2 L^k`. -/
theorem cbkp_orig_addSymm_negPart {D : Derivation ℚ A A} {L Ak : D.PseudoDiffOperator}
    {k : ℕ} (hAk_comm : Ak * L - L * Ak = (-2 : ℚ) • L ^ k) :
    negPart ((-negPart Ak) * L - L * (-negPart Ak)) =
      negPart (posPart Ak * L - L * posPart Ak) + (2 : ℚ) • negPart (L ^ k) := by
  have hAk_decomp : -negPart Ak = posPart Ak - Ak := eq_sub_of_add_eq <| by
    conv_lhs => rhs; rw [← Derivation.PseudoDiffOperator.posPart_add_negPart Ak]
    abel
  have hsplit : (-negPart Ak) * L - L * (-negPart Ak) =
      (posPart Ak * L - L * posPart Ak) - (Ak * L - L * Ak) := by
    rw [hAk_decomp]; noncomm_ring
  rw [hsplit, negPart_sub, hAk_comm, negPart_smul, neg_smul, sub_neg_eq_add]

/-- Eigenfunction decomposition of the revised constrained BKP additional flow for odd `k ≥ 1`:
under `[A_k, L] = -2 L^k`, the negative part `([-(A_k)_- + Y_k, L])_-` equals
`∑_{i=1}^m (dq_i ∂⁻¹ r_{i,x} - dr_i ∂⁻¹ q_{i,x} + q_i ∂⁻¹ drx_i - r_i ∂⁻¹ dqx_i)` with
- `dq_i = k L^{k-1}(q_i) + Y_k(q_i) + (A_k)_+(q_i)`,
- `dr_i = k L^{k-1}(r_i) + Y_k(r_i) + (A_k)_+(r_i)`,
- `dqx_i = k (L^*)^{k-1}(q_{i,x}) - Y_k^*(q_{i,x}) - (A_k)_+^*(q_{i,x})`,
- `drx_i = k (L^*)^{k-1}(r_{i,x}) - Y_k^*(r_{i,x}) - (A_k)_+^*(r_{i,x})`. -/
theorem cbkp_addSymm_eigenfunctions (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    (hintR : ∀ a : A, D (intOp a) = a)
    (J : Ideal A) (hJ_deriv : ∀ x ∈ J, D x ∈ J) (hJ_int : ∀ x ∈ J, intOp (D x) = x)
    (hJ_intOp : ∀ x ∈ J, intOp x ∈ J)
    {m : ℕ} (q r : Fin m → A) (hqJ : ∀ i : Fin m, q i ∈ J) (hrJ : ∀ i : Fin m, r i ∈ J)
    {k : ℕ} (hk : Odd k) {Ak : D.PseudoDiffOperator}
    (hAk_comm : Ak * cbkpLax D q r - cbkpLax D q r * Ak = (-2 : ℚ) • cbkpLax D q r ^ k) :
    let L := cbkpLax D q r
    let Yk := cbkpYOperator D intOp q r k
    let dq : Fin m → A := fun i =>
      (k : ℚ) • cbkpLaxIterEval D intOp q r (k - 1) (q i) +
        cbkpYEval D intOp q r k (q i) + evalDiff (posPart Ak) (q i)
    let dr : Fin m → A := fun i =>
      (k : ℚ) • cbkpLaxIterEval D intOp q r (k - 1) (r i) +
        cbkpYEval D intOp q r k (r i) + evalDiff (posPart Ak) (r i)
    let dqx : Fin m → A := fun i =>
      (k : ℚ) • cbkpLaxAdjIterEval D intOp q r (k - 1) (D (q i)) -
        cbkpYAdjEval D intOp q r k (D (q i)) - evalDiff (formalAdjoint (posPart Ak)) (D (q i))
    let drx : Fin m → A := fun i =>
      (k : ℚ) • cbkpLaxAdjIterEval D intOp q r (k - 1) (D (r i)) -
        cbkpYAdjEval D intOp q r k (D (r i)) - evalDiff (formalAdjoint (posPart Ak)) (D (r i))
    negPart ((-negPart Ak + Yk) * L - L * (-negPart Ak + Yk)) =
      ∑ i : Fin m,
        (rankOneOp D (dq i) (D (r i)) - rankOneOp D (dr i) (D (q i)) +
          rankOneOp D (q i) (drx i) - rankOneOp D (r i) (dqx i)) := by
  intro L Yk dq dr dqx drx
  have hAk_decomp : -negPart Ak = posPart Ak - Ak := eq_sub_of_add_eq <| by
    conv_lhs => rhs; rw [← Derivation.PseudoDiffOperator.posPart_add_negPart Ak]
    abel
  have hsplit : (-negPart Ak + Yk) * L - L * (-negPart Ak + Yk) =
      (posPart Ak * L - L * posPart Ak) - (Ak * L - L * Ak) + (Yk * L - L * Yk) := by
    rw [hAk_decomp]; noncomm_ring
  rw [hsplit, negPart_add, negPart_sub, hAk_comm, negPart_smul, neg_smul, sub_neg_eq_add]
  have hAk_pos_comm : negPart (posPart Ak * L - L * posPart Ak) =
      ∑ i : Fin m,
        (rankOneOp D (evalDiff (posPart Ak) (q i)) (D (r i)) -
          rankOneOp D (evalDiff (posPart Ak) (r i)) (D (q i)) -
          rankOneOp D (q i) (evalDiff (formalAdjoint (posPart Ak)) (D (r i))) +
          rankOneOp D (r i) (evalDiff (formalAdjoint (posPart Ak)) (D (q i)))) := by
    have hL_decomp : L = del D + negPart L := by
      have h := Derivation.PseudoDiffOperator.posPart_add_negPart L; rw [cbkpLax_posPart] at h
      exact h.symm
    conv_lhs => rw [hL_decomp]
    have halg : posPart Ak * (del D + negPart L) - (del D + negPart L) * posPart Ak =
        (posPart Ak * del D - del D * posPart Ak) +
          (posPart Ak * negPart L - negPart L * posPart Ak) := by noncomm_ring
    rw [halg, negPart_add, negPart_sub,
      negPart_mul_of_negPart_eq_zero (negPart_posPart _) negPart_del,
      negPart_mul_of_negPart_eq_zero negPart_del (negPart_posPart _),
      sub_self, zero_add, cbkpLax_negPart, Finset.mul_sum, Finset.sum_mul,
      ← Finset.sum_sub_distrib, negPart_finset_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsub_alg :
        posPart Ak * (rankOneOp D (q i) (D (r i)) - rankOneOp D (r i) (D (q i))) -
          (rankOneOp D (q i) (D (r i)) - rankOneOp D (r i) (D (q i))) * posPart Ak =
        (posPart Ak * rankOneOp D (q i) (D (r i)) - rankOneOp D (q i) (D (r i)) * posPart Ak) -
          (posPart Ak * rankOneOp D (r i) (D (q i)) -
            rankOneOp D (r i) (D (q i)) * posPart Ak) := by noncomm_ring
    rw [hsub_alg, negPart_sub]
    have h1 := comm_diff_rankOne_negPart (negPart_posPart Ak) (q i) (D (r i))
    have h2 := comm_diff_rankOne_negPart (negPart_posPart Ak) (r i) (D (q i))
    simp only [rankOneOp_def] at h1 h2 ⊢
    rw [h1, h2]; abel
  have hYk_comm := comm_cbkpYOperator_cbkpLax_negPart D intOp hintR J hJ_deriv hJ_int hJ_intOp
    q r hqJ hrJ hk
  dsimp only at hYk_comm
  have hcancel : ∀ X Y : D.PseudoDiffOperator, X + (2 : ℚ) • Y + (-2 : ℚ) • Y = X :=
    fun X Y => by module
  rw [hAk_pos_comm, hYk_comm]
  simp only [← add_assoc, hcancel, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only [dq, dr, dqx, drx]
  simp only [rankOneOp_add_left D, rankOneOp_sub_right D, rankOneOp_smul_left D,
    rankOneOp_smul_right D, rankOneOp_neg_right D, smul_sub]
  abel

/-- Sato-dressed eigenfunction decomposition for constrained BKP: under Sato dressing
`L = S ∂ S⁻¹ = cbkpLax D q r` with `S_+ = 1`, `[Γ, ∂] = -1`, and `M = S Γ S⁻¹`, the BKP
generator `Ak = bkpGenerator L M 1 k` satisfies `[Ak, L] = -2 L^k` for odd `k ≥ 1` and hence
yields the eigenfunction flow decomposition via `cbkp_addSymm_eigenfunctions`. -/
theorem cbkp_addSymm_eigenfunctions_of_dressing (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    (hintR : ∀ a : A, D (intOp a) = a)
    (J : Ideal A) (hJ_deriv : ∀ x ∈ J, D x ∈ J) (hJ_int : ∀ x ∈ J, intOp (D x) = x)
    (hJ_intOp : ∀ x ∈ J, intOp x ∈ J)
    {m : ℕ} (q r : Fin m → A) (hqJ : ∀ i : Fin m, q i ∈ J) (hrJ : ∀ i : Fin m, r i ∈ J)
    {S Γ : D.PseudoDiffOperator} (hS : posPart S = 1) (hΓ : Γ * del D - del D * Γ = -1)
    (hL_eq : kpDressedLax S = cbkpLax D q r) {k : ℕ} (hk : Odd k) :
    let L := cbkpLax D q r
    let M := orlovShulmanM S Γ
    let Ak := bkpGenerator L M 1 k
    let Yk := cbkpYOperator D intOp q r k
    let dq : Fin m → A := fun i =>
      (k : ℚ) • cbkpLaxIterEval D intOp q r (k - 1) (q i) +
        cbkpYEval D intOp q r k (q i) + evalDiff (posPart Ak) (q i)
    let dr : Fin m → A := fun i =>
      (k : ℚ) • cbkpLaxIterEval D intOp q r (k - 1) (r i) +
        cbkpYEval D intOp q r k (r i) + evalDiff (posPart Ak) (r i)
    let dqx : Fin m → A := fun i =>
      (k : ℚ) • cbkpLaxAdjIterEval D intOp q r (k - 1) (D (q i)) -
        cbkpYAdjEval D intOp q r k (D (q i)) - evalDiff (formalAdjoint (posPart Ak)) (D (q i))
    let drx : Fin m → A := fun i =>
      (k : ℚ) • cbkpLaxAdjIterEval D intOp q r (k - 1) (D (r i)) -
        cbkpYAdjEval D intOp q r k (D (r i)) - evalDiff (formalAdjoint (posPart Ak)) (D (r i))
    negPart ((-negPart Ak + Yk) * L - L * (-negPart Ak + Yk)) =
      ∑ i : Fin m,
        (rankOneOp D (dq i) (D (r i)) - rankOneOp D (dr i) (D (q i)) +
          rankOneOp D (q i) (drx i) - rankOneOp D (r i) (dqx i)) := by
  have hLM : cbkpLax D q r * orlovShulmanM S Γ - orlovShulmanM S Γ * cbkpLax D q r = 1 := by
    rw [← hL_eq]; exact orlovShulman_comm_lax hS hΓ
  have hAk_comm :
      bkpGenerator (cbkpLax D q r) (orlovShulmanM S Γ) 1 k * cbkpLax D q r -
        cbkpLax D q r * bkpGenerator (cbkpLax D q r) (orlovShulmanM S Γ) 1 k =
      (-2 : ℚ) • cbkpLax D q r ^ k := by
    rw [bkpGenerator_def, pow_one]; exact bkpGenerator_one_comm_lax hLM hk
  exact cbkp_addSymm_eigenfunctions D intOp hintR J hJ_deriv hJ_int hJ_intOp q r hqJ hrJ hk
    hAk_comm

private lemma cbkp_addSymm_deriv_compat_Y (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    (hintR : ∀ a : A, D (intOp a) = a) {m : ℕ} (q r : Fin m → A)
    (hq_bc : ∀ i : Fin m, ∀ f : A, intOp (D (q i * f)) = q i * f)
    (hr_bc : ∀ i : Fin m, ∀ f : A, intOp (D (r i * f)) = r i * f)
    {k : ℕ} (hk : Odd k) (f : A) (hf_q : ∀ x : A, intOp (D (x * f)) = x * f) :
    cbkpYAdjEval D intOp q r k (D f) = -D (cbkpYEval D intOp q r k f) := by
  rw [cbkpYAdjEval_def, cbkpYEval_def]
  split_ifs with hk3
  · simp
  · have hk3' : 3 ≤ k := by omega
    rw [map_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => eq_of_sub_eq_zero ?_
    rw [map_sum, sub_neg_eq_add, ← Finset.sum_add_distrib]
    have hstep : ∀ j ∈ Finset.range (k - 1),
        ((2 * (j : ℚ) - ((k - 2 : ℕ) : ℚ))) •
            (-cbkpLaxAdjIterEval D intOp q r j (D (r i)) *
                intOp (cbkpLaxIterEval D intOp q r (k - 2 - j) (q i) * D f) +
              cbkpLaxAdjIterEval D intOp q r j (D (q i)) *
                intOp (cbkpLaxIterEval D intOp q r (k - 2 - j) (r i) * D f)) +
          D (((2 * (j : ℚ) - ((k - 2 : ℕ) : ℚ))) •
            (cbkpLaxIterEval D intOp q r (k - 2 - j) (q i) *
                intOp (cbkpLaxAdjIterEval D intOp q r j (D (r i)) * f) -
              cbkpLaxIterEval D intOp q r (k - 2 - j) (r i) *
                intOp (cbkpLaxAdjIterEval D intOp q r j (D (q i)) * f))) =
        ((2 * (j : ℚ) - ((k - 2 : ℕ) : ℚ)) * (-1 : ℚ) ^ j) •
          (D (cbkpLaxIterEval D intOp q r j (r i)) *
              intOp (D (cbkpLaxIterEval D intOp q r (k - 2 - j) (q i)) * f) -
            D (cbkpLaxIterEval D intOp q r j (q i)) *
              intOp (D (cbkpLaxIterEval D intOp q r (k - 2 - j) (r i)) * f) +
            D (cbkpLaxIterEval D intOp q r (k - 2 - j) (q i)) *
              intOp (D (cbkpLaxIterEval D intOp q r j (r i)) * f) -
            D (cbkpLaxIterEval D intOp q r (k - 2 - j) (r i)) *
              intOp (D (cbkpLaxIterEval D intOp q r j (q i)) * f)) := fun j _ => by
      rw [D.map_smul, map_sub, Derivation.leibniz, Derivation.leibniz,
        smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hintR, hintR,
        cbkpLaxAdjIterEval_deriv D intOp hintR q r hq_bc hr_bc,
        cbkpLaxAdjIterEval_deriv D intOp hintR q r hq_bc hr_bc,
        intOp_mul_deriv D intOp (hf_q _), intOp_mul_deriv D intOp (hf_q _)]
      simp only [neg_mul, smul_mul_assoc, intOp.map_smul, mul_smul_comm, mul_sub,
        smul_add, smul_sub, smul_neg, smul_smul]
      simp only [← smul_neg, ← smul_sub, ← smul_add]; congr 1; ring
    rw [Finset.sum_congr rfl hstep]
    exact cbkpYOperator_reflect_sum D intOp q r hk hk3' i
      (fun a a' b b' =>
        D b' * intOp (D a * f) - D b * intOp (D a' * f) +
          D a * intOp (D b' * f) - D a' * intOp (D b * f))
      (fun a a' b b' => by ring)

/-- Derivative compatibility of the constrained BKP eigenfunction flows: under
`(A_k)_+^* ∂ = -∂ (A_k)_+`, the flows `dqx` and `drx` on `q_{i,x}, r_{i,x}` coincide with
`D(dq)` and `D(dr)` for odd `k ≥ 1`. -/
theorem cbkp_addSymm_deriv_compat (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    (hintR : ∀ a : A, D (intOp a) = a) {m : ℕ} (q r : Fin m → A)
    (hq_bc : ∀ i : Fin m, ∀ f : A, intOp (D (q i * f)) = q i * f)
    (hr_bc : ∀ i : Fin m, ∀ f : A, intOp (D (r i * f)) = r i * f)
    {Ak : D.PseudoDiffOperator}
    (hAk_pos : formalAdjoint (posPart Ak) * del D = -del D * posPart Ak)
    {k : ℕ} (hk : Odd k) (i : Fin m) :
    let dq := (k : ℚ) • cbkpLaxIterEval D intOp q r (k - 1) (q i) +
      cbkpYEval D intOp q r k (q i) + evalDiff (posPart Ak) (q i)
    let dr := (k : ℚ) • cbkpLaxIterEval D intOp q r (k - 1) (r i) +
      cbkpYEval D intOp q r k (r i) + evalDiff (posPart Ak) (r i)
    let dqx := (k : ℚ) • cbkpLaxAdjIterEval D intOp q r (k - 1) (D (q i)) -
      cbkpYAdjEval D intOp q r k (D (q i)) - evalDiff (formalAdjoint (posPart Ak)) (D (q i))
    let drx := (k : ℚ) • cbkpLaxAdjIterEval D intOp q r (k - 1) (D (r i)) -
      cbkpYAdjEval D intOp q r k (D (r i)) - evalDiff (formalAdjoint (posPart Ak)) (D (r i))
    dqx = D dq ∧ drx = D dr := by
  intro dq dr dqx drx
  have hAk_eval : ∀ f : A, evalDiff (formalAdjoint (posPart Ak)) (D f) =
      -D (evalDiff (posPart Ak) f) := fun f => by
    rw [← neg_neg (evalDiff (formalAdjoint (posPart Ak)) (D f)),
      evalDiff_bkp_comm_del (negPart_posPart Ak) hAk_pos f]
  have hk1_pow : (-1 : ℚ) ^ (k - 1) = 1 :=
    (show Even (k - 1) by obtain ⟨t, rfl⟩ := hk; exact ⟨t, by omega⟩).neg_one_pow
  have hpt : ∀ u : A, (∀ x : A, intOp (D (x * u)) = x * u) →
      (k : ℚ) • cbkpLaxAdjIterEval D intOp q r (k - 1) (D u) -
          cbkpYAdjEval D intOp q r k (D u) - evalDiff (formalAdjoint (posPart Ak)) (D u) =
        D ((k : ℚ) • cbkpLaxIterEval D intOp q r (k - 1) u +
          cbkpYEval D intOp q r k u + evalDiff (posPart Ak) u) := fun u hu => by
    rw [map_add, map_add, D.map_smul,
      cbkpLaxAdjIterEval_deriv D intOp hintR q r hq_bc hr_bc (k - 1) u, hk1_pow, one_smul,
      cbkp_addSymm_deriv_compat_Y D intOp hintR q r hq_bc hr_bc hk u hu, hAk_eval u]
    ring
  exact ⟨hpt (q i) (fun x => by rw [mul_comm]; exact hq_bc i x),
    hpt (r i) (fun x => by rw [mul_comm]; exact hr_bc i x)⟩

/-- Wave-operator flow equivalence (forward direction): for `S = 1 + S_-` (`posPart S = 1`) and
`L = kpDressedLax S = S ∂ S⁻¹`, `δstar S = (-(A_k)_- + Y_k) S` implies the Lax flow
`δstar L = [-(A_k)_- + Y_k, L]`. -/
theorem cbkp_addSymm_wave_action
    {D : Derivation ℚ A A}
    {δstar : TauCeti.BimoduleDerivation ℚ D.PseudoDiffOperator D.PseudoDiffOperator}
    (hδ_del : δstar (del D) = 0)
    {S Ak Yk : D.PseudoDiffOperator} (hS : posPart S = 1)
    (hSstar : δstar S = (-negPart Ak + Yk) * S) :
    δstar (kpDressedLax S) =
      (-negPart Ak + Yk) * kpDressedLax S - kpDressedLax S * (-negPart Ak + Yk) :=
  derivation_kpDressedLax hδ_del hS hSstar

/-- Converse wave-operator flow equivalence up to right constant dressing: for `L = S * ∂ * S⁻¹`
with `posPart S = 1`, `δstar (del D) = 0`, and `δstar (posPart S) = posPart (δstar S)`, the Lax
flow `δstar L = [-(A_k)_- + Y_k, L]` implies `δstar S = (-(A_k)_- + Y_k) S + S R` for a purely
negative operator `R` (`posPart R = 0`) commuting with `∂` (`R * ∂ = ∂ * R`); under `R = 0`,
`δstar S = (-(A_k)_- + Y_k) S`. -/
theorem cbkp_addSymm_wave_action_converse
    {D : Derivation ℚ A A}
    {δstar : TauCeti.BimoduleDerivation ℚ D.PseudoDiffOperator D.PseudoDiffOperator}
    (hδ_del : δstar (del D) = 0)
    (hδ_pos : ∀ P : D.PseudoDiffOperator, δstar (posPart P) = posPart (δstar P))
    {S L Ak Yk : D.PseudoDiffOperator}
    (hL : L = S * del D * dressingInv S) (hS : posPart S = 1) (hYk_pos : posPart Yk = 0)
    (hLstar : δstar L = (-negPart Ak + Yk) * L - L * (-negPart Ak + Yk)) :
    ∃ R : D.PseudoDiffOperator, posPart R = 0 ∧ R * del D = del D * R ∧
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
  have hkp_eq : kpDressedLax S = S * del D * dressingInv S := by
    simpa only [pow_one] using kpDressedLax_pow hS 1
  have hLstar2 : δstar (kpDressedLax S) =
      (Gk + S * R * dressingInv S) * kpDressedLax S -
        kpDressedLax S * (Gk + S * R * dressingInv S) := by
    refine derivation_kpDressedLax hδ_del hS ?_
    rw [add_mul, mul_assoc (S * R), hSinv_mul, mul_one]; exact hδS
  rw [hL, ← hkp_eq] at hLstar
  have hcomm_conj : (S * R * dressingInv S) * kpDressedLax S =
      kpDressedLax S * (S * R * dressingInv S) := sub_eq_zero.mp <| by
    have h := hLstar2.symm.trans hLstar
    have halg : ((Gk + S * R * dressingInv S) * kpDressedLax S -
        kpDressedLax S * (Gk + S * R * dressingInv S)) -
        (Gk * kpDressedLax S - kpDressedLax S * Gk) =
        (S * R * dressingInv S) * kpDressedLax S -
          kpDressedLax S * (S * R * dressingInv S) := by noncomm_ring
    rw [← halg, h, sub_self]
  have hconj_inv : ∀ X : D.PseudoDiffOperator, dressingInv S * (S * X * dressingInv S) * S = X :=
    fun X => by
      simp only [mul_assoc]
      rw [hSinv_mul, mul_one, ← mul_assoc (dressingInv S) S, hSinv_mul, one_mul]
  have hR_del : R * del D = del D * R := by
    have h1 : S * (R * del D) * dressingInv S = S * (del D * R) * dressingInv S := by
      calc S * (R * del D) * dressingInv S
          = (S * R * dressingInv S) * (S * del D * dressingInv S) := by
            simp only [mul_assoc]; rw [← mul_assoc (dressingInv S) S, hSinv_mul, one_mul]
        _ = (S * del D * dressingInv S) * (S * R * dressingInv S) := by
            rw [← hkp_eq]; exact hcomm_conj
        _ = S * (del D * R) * dressingInv S := by
            simp only [mul_assoc]; rw [← mul_assoc (dressingInv S) S, hSinv_mul, one_mul]
    calc R * del D = dressingInv S * (S * (R * del D) * dressingInv S) * S :=
          (hconj_inv _).symm
      _ = dressingInv S * (S * (del D * R) * dressingInv S) * S := by rw [h1]
      _ = del D * R := hconj_inv _
  exact ⟨R, hR_pos, hR_del, hδS⟩

private lemma cbkpLaxEval_eq_rankOne (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    {m : ℕ} (q r : Fin m → A) (u : A) :
    cbkpLaxEval D intOp q r u = rankOneLaxEval D intOp
      (Sum.elim q (fun i => -r i)) (Sum.elim (fun i => D (r i)) (fun i => D (q i))) u := by
  rw [cbkpLaxEval_def, rankOneLaxEval_def, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  simp only [Sum.elim_inl, Sum.elim_inr, neg_mul, sub_eq_add_neg]

private lemma cbkpLaxIterEval_eq_rankOne (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    {m : ℕ} (q r : Fin m → A) (j : ℕ) (u : A) :
    cbkpLaxIterEval D intOp q r j u = rankOneLaxIterEval D intOp
      (Sum.elim q (fun i => -r i)) (Sum.elim (fun i => D (r i)) (fun i => D (q i))) j u := by
  induction j with
  | zero => rfl
  | succ j ih => rw [cbkpLaxIterEval_succ, rankOneLaxIterEval_succ, ih, cbkpLaxEval_eq_rankOne]

private lemma cbkpLaxAdjEval_eq_rankOne (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    {m : ℕ} (q r : Fin m → A) (v : A) :
    cbkpLaxAdjEval D intOp q r v = rankOneLaxAdjEval D intOp
      (Sum.elim q (fun i => -r i)) (Sum.elim (fun i => D (r i)) (fun i => D (q i))) v := by
  rw [cbkpLaxAdjEval_def, rankOneLaxAdjEval_def, Fintype.sum_sum_type, sub_eq_add_neg, neg_add,
    ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  simp only [Sum.elim_inl, Sum.elim_inr, neg_mul, intOp.map_neg, mul_neg, neg_neg]

private lemma cbkpLaxAdjIterEval_eq_rankOne (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    {m : ℕ} (q r : Fin m → A) (j : ℕ) (v : A) :
    cbkpLaxAdjIterEval D intOp q r j v = rankOneLaxAdjIterEval D intOp
      (Sum.elim q (fun i => -r i)) (Sum.elim (fun i => D (r i)) (fun i => D (q i))) j v := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [cbkpLaxAdjIterEval_succ, rankOneLaxAdjIterEval_succ, ih, cbkpLaxAdjEval_eq_rankOne]

private lemma cbkp_rankOne_fIter_inl (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    {m : ℕ} (q r : Fin m → A) (j : ℕ) (i : Fin m) :
    rankOneLaxIterEval D intOp (Sum.elim q (fun i => -r i))
        (Sum.elim (fun i => D (r i)) (fun i => D (q i))) j
        (Sum.elim q (fun i => -r i) (Sum.inl i)) = cbkpLaxIterEval D intOp q r j (q i) := by
  rw [Sum.elim_inl, cbkpLaxIterEval_eq_rankOne]

private lemma cbkp_rankOne_fIter_inr (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    {m : ℕ} (q r : Fin m → A) (j : ℕ) (i : Fin m) :
    rankOneLaxIterEval D intOp (Sum.elim q (fun i => -r i))
        (Sum.elim (fun i => D (r i)) (fun i => D (q i))) j
        (Sum.elim q (fun i => -r i) (Sum.inr i)) = -cbkpLaxIterEval D intOp q r j (r i) := by
  rw [Sum.elim_inr, rankOneLaxIterEval_neg, cbkpLaxIterEval_eq_rankOne]

private lemma cbkp_rankOne_gAdjIter_inl (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    {m : ℕ} (q r : Fin m → A) (j : ℕ) (i : Fin m) :
    rankOneLaxAdjIterEval D intOp (Sum.elim q (fun i => -r i))
        (Sum.elim (fun i => D (r i)) (fun i => D (q i))) j
        (Sum.elim (fun i => D (r i)) (fun i => D (q i)) (Sum.inl i)) =
      cbkpLaxAdjIterEval D intOp q r j (D (r i)) := by
  rw [Sum.elim_inl, cbkpLaxAdjIterEval_eq_rankOne]

private lemma cbkp_rankOne_gAdjIter_inr (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    {m : ℕ} (q r : Fin m → A) (j : ℕ) (i : Fin m) :
    rankOneLaxAdjIterEval D intOp (Sum.elim q (fun i => -r i))
        (Sum.elim (fun i => D (r i)) (fun i => D (q i))) j
        (Sum.elim (fun i => D (r i)) (fun i => D (q i)) (Sum.inr i)) =
      cbkpLaxAdjIterEval D intOp q r j (D (q i)) := by
  rw [Sum.elim_inr, cbkpLaxAdjIterEval_eq_rankOne]

private lemma cbkpYOperator_eq_rankOne (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    {m : ℕ} (q r : Fin m → A) (k : ℕ) :
    let f := Sum.elim q (fun i => -r i)
    let g := Sum.elim (fun i => D (r i)) (fun i => D (q i))
    cbkpYOperator D intOp q r k =
      rankOneYOperator D (fun j α => rankOneLaxIterEval D intOp f g j (f α))
        (fun j α => rankOneLaxAdjIterEval D intOp f g j (g α)) k := by
  intro f g; rw [cbkpYOperator_def, rankOneYOperator_def]
  split_ifs
  · rfl
  · rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [cbkp_rankOne_fIter_inl, cbkp_rankOne_fIter_inr, cbkp_rankOne_gAdjIter_inl,
      cbkp_rankOne_gAdjIter_inr, rankOneOp_neg_left D, ← smul_add, ← sub_eq_add_neg]

private lemma cbkpYEval_eq_rankOne (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    {m : ℕ} (q r : Fin m → A) (k : ℕ) (u : A) :
    let f := Sum.elim q (fun i => -r i)
    let g := Sum.elim (fun i => D (r i)) (fun i => D (q i))
    cbkpYEval D intOp q r k u =
      rankOneYEval D intOp (fun j α => rankOneLaxIterEval D intOp f g j (f α))
        (fun j α => rankOneLaxAdjIterEval D intOp f g j (g α)) k u := by
  intro f g; rw [cbkpYEval_def, rankOneYEval_def]
  split_ifs
  · rfl
  · rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [cbkp_rankOne_fIter_inl, cbkp_rankOne_fIter_inr, cbkp_rankOne_gAdjIter_inl,
      cbkp_rankOne_gAdjIter_inr, neg_mul, ← smul_add, ← sub_eq_add_neg]

private lemma cbkpYAdjEval_eq_rankOne (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    {m : ℕ} (q r : Fin m → A) (k : ℕ) (v : A) :
    let f := Sum.elim q (fun i => -r i)
    let g := Sum.elim (fun i => D (r i)) (fun i => D (q i))
    cbkpYAdjEval D intOp q r k v =
      rankOneYAdjEval D intOp (fun j α => rankOneLaxIterEval D intOp f g j (f α))
        (fun j α => rankOneLaxAdjIterEval D intOp f g j (g α)) k v := by
  intro f g; rw [cbkpYAdjEval_def, rankOneYAdjEval_def]
  split_ifs
  · rfl
  · rw [Fintype.sum_sum_type, neg_add, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [f, g]
    simp only [cbkp_rankOne_fIter_inl, cbkp_rankOne_fIter_inr, cbkp_rankOne_gAdjIter_inl,
      cbkp_rankOne_gAdjIter_inr, neg_mul, intOp.map_neg, mul_neg, neg_neg, smul_add, smul_neg]

private lemma bimod_bkpGenerator_one {D : Derivation ℚ A A}
    (δ : TauCeti.BimoduleDerivation ℚ D.PseudoDiffOperator D.PseudoDiffOperator)
    {L M G : D.PseudoDiffOperator} (hL : δ L = G * L - L * G) (hM : δ M = G * M - M * G)
    (r : ℕ) :
    δ (bkpGenerator L M 1 r) = G * bkpGenerator L M 1 r - bkpGenerator L M 1 r * G := by
  have hleib : ∀ P Q : D.PseudoDiffOperator, δ (P * Q) = δ P * Q + P * δ Q := fun P Q => by
    rw [δ.leibniz]; simp [smul_eq_mul, add_comm]
  have hpow : ∀ n : ℕ, δ (L ^ n) = G * L ^ n - L ^ n * G := fun n => by
    induction n with
    | zero => simp [δ.map_one_eq_zero]
    | succ n ih => rw [pow_succ, hleib, ih, hL]; noncomm_ring
  have h1 : δ (M * L ^ r) = G * (M * L ^ r) - (M * L ^ r) * G := by
    rw [hleib, hM, hpow r]; noncomm_ring
  have h2 : δ (L ^ (r - 1) * M * L) = G * (L ^ (r - 1) * M * L) - (L ^ (r - 1) * M * L) * G := by
    rw [hleib, hleib, hpow (r - 1), hM, hL]; noncomm_ring
  rw [bkpGenerator_def, pow_one, map_sub, δ.map_smul, h1, h2]
  simp only [mul_sub, sub_mul, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_sub]; abel

/-- Commutativity `[δstar, δt] S = 0` between any revised constrained BKP additional symmetry
flow and any hierarchy flow `∂_{t_{2n+1}}` on wave operators `S`. -/
theorem cbkp_addSymm_comm_flows (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    (hintR : ∀ a : A, D (intOp a) = a)
    (J : Ideal A) (hJ_deriv : ∀ x ∈ J, D x ∈ J) (hJ_int : ∀ x ∈ J, intOp (D x) = x)
    (hJ_intOp : ∀ x ∈ J, intOp x ∈ J)
    {δstar δt : Derivation ℚ A A}
    (hcomm_star : ∀ a : A, δstar (D a) = D (δstar a))
    (hcomm_t : ∀ a : A, δt (D a) = D (δt a))
    (hJ_t : ∀ x ∈ J, δt x ∈ J)
    {m : ℕ} (q r : Fin m → A) (hqJ : ∀ i : Fin m, q i ∈ J) (hrJ : ∀ i : Fin m, r i ∈ J)
    {S Γ : D.PseudoDiffOperator} (hS : posPart S = 1) (hL_eq : kpDressedLax S = cbkpLax D q r)
    {k n : ℕ}
    (hSt : mapDerivation hcomm_t S = -negPart (kpDressedLax S ^ (2 * n + 1)) * S)
    (hΓt : mapDerivation hcomm_t Γ = del D ^ (2 * n + 1) * Γ - Γ * del D ^ (2 * n + 1))
    (hSstar : mapDerivation hcomm_star S =
      (-negPart (bkpGenerator (kpDressedLax S) (orlovShulmanM S Γ) 1 k) +
        cbkpYOperator D intOp q r k) * S)
    (hqt : ∀ i : Fin m, δt (q i) = evalDiff (posPart (kpDressedLax S ^ (2 * n + 1))) (q i))
    (hrt : ∀ i : Fin m, δt (r i) = evalDiff (posPart (kpDressedLax S ^ (2 * n + 1))) (r i)) :
    mapDerivation hcomm_star (mapDerivation hcomm_t S) -
      mapDerivation hcomm_t (mapDerivation hcomm_star S) = 0 := by
  let L := kpDressedLax S
  let M := orlovShulmanM S Γ
  let Ak := bkpGenerator L M 1 k
  let B := posPart (L ^ (2 * n + 1))
  let f := Sum.elim q (fun i => -r i)
  let g := Sum.elim (fun i => D (r i)) (fun i => D (q i))
  have hLstar : mapDerivation hcomm_star L =
      (-negPart Ak + cbkpYOperator D intOp q r k) * L -
        L * (-negPart Ak + cbkpYOperator D intOp q r k) :=
    derivation_kpDressedLax (mapDerivation_del hcomm_star) hS hSstar
  have hAkt : mapDerivation hcomm_t Ak = B * Ak - Ak * B := bimod_bkpGenerator_one
    (mapDerivation hcomm_t) (sato_implies_kpLax (mapDerivation_del hcomm_t) hS (2 * n + 1) hSt)
    (orlovShulman_flow hS (2 * n + 1) hSt hΓt) k
  have hB_comm : posPart (B * rankOneLax D f g - rankOneLax D f g * B) = 0 := by
    rw [← cbkpLax_eq_rankOneLax, ← hL_eq]
    exact posPart_lax_pow_comm_lax (kpDressedLax_posPart hS) (2 * n + 1)
  have hL_bkp : formalAdjoint L * del D = -del D * L := by
    dsimp only [L]; rw [hL_eq]; exact cbkpLax_formalAdjoint D q r
  have hB_bkp : formalAdjoint B * del D = -del D * B := bkp_posPart_formalAdjoint <| by
    have hodd : Odd (2 * n + 1) := ⟨n, rfl⟩
    simpa [hodd.neg_one_pow, neg_mul] using bkp_pow_formalAdjoint hL_bkp (2 * n + 1)
  have hfJ : ∀ α : Fin m ⊕ Fin m, f α ∈ J := fun
    | .inl i => hqJ i | .inr i => J.neg_mem (hrJ i)
  have hgJ : ∀ α : Fin m ⊕ Fin m, g α ∈ J := fun
    | .inl i => hJ_deriv _ (hrJ i) | .inr i => hJ_deriv _ (hqJ i)
  have hδf : ∀ α : Fin m ⊕ Fin m, δt (f α) = evalDiff B (f α) := fun
    | .inl i => hqt i
    | .inr i => by simp only [f, Sum.elim_inr, map_neg, evalDiff_map_neg D, hrt i]; rfl
  have hδg : ∀ α : Fin m ⊕ Fin m, δt (g α) = -evalDiff (formalAdjoint B) (g α) := fun
    | .inl i => by
      simp only [g, Sum.elim_inl, hcomm_t (r i), hrt i]
      exact (evalDiff_bkp_comm_del (negPart_posPart _) hB_bkp (r i)).symm
    | .inr i => by
      simp only [g, Sum.elim_inr, hcomm_t (q i), hqt i]
      exact (evalDiff_bkp_comm_del (negPart_posPart _) hB_bkp (q i)).symm
  have hYkt : mapDerivation hcomm_t (cbkpYOperator D intOp q r k) =
      negPart (B * cbkpYOperator D intOp q r k - cbkpYOperator D intOp q r k * B) := by
    rw [cbkpYOperator_eq_rankOne]
    exact mapDerivation_rankOneY_of_flow_B D intOp hintR J hJ_deriv hJ_int hJ_intOp
      hcomm_t hJ_t f g hfJ hgJ (negPart_posPart _) hB_comm hδf hδg k
  exact addSymm_comm_lax_flows (mapDerivation_negPart hcomm_star) (mapDerivation_negPart hcomm_t)
    (cbkpYOperator_posPart D intOp q r k) hSt hSstar hLstar hAkt hYkt

/-- Centerless `W^{cB}_{1+∞}` Lie algebra bracket on wave operators `S` of the constrained BKP
hierarchy for odd `k, l ≥ 1`: `[δ_k, δ_l] S = -2(k - l) (-(A_{1, k+l-1})_- + Y_{k+l-1}) S`. -/
theorem cbkp_addSymm_wave_bracket (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    (hintR : ∀ a : A, D (intOp a) = a)
    (J : Ideal A) (hJ_deriv : ∀ x ∈ J, D x ∈ J) (hJ_int : ∀ x ∈ J, intOp (D x) = x)
    (hJ_intOp : ∀ x ∈ J, intOp x ∈ J)
    {δk δl : Derivation ℚ A A}
    (hcomm_k : ∀ a : A, δk (D a) = D (δk a))
    (hcomm_l : ∀ a : A, δl (D a) = D (δl a))
    (hJ_δk : ∀ x ∈ J, δk x ∈ J)
    (hJ_δl : ∀ x ∈ J, δl x ∈ J)
    {m : ℕ} (q r : Fin m → A) (hqJ : ∀ i : Fin m, q i ∈ J) (hrJ : ∀ i : Fin m, r i ∈ J)
    {S Γ : D.PseudoDiffOperator} (hS : posPart S = 1) (hΓ : Γ * del D - del D * Γ = -1)
    (hL_eq : kpDressedLax S = cbkpLax D q r)
    (hM_adj : formalAdjoint (orlovShulmanM S Γ) =
      del D * kpDressedLaxInv S * orlovShulmanM S Γ * kpDressedLax S * delInv D)
    {k l : ℕ} (hk : Odd k) (hl : Odd l)
    (hSk : mapDerivation hcomm_k S =
      (-negPart (bkpGenerator (kpDressedLax S) (orlovShulmanM S Γ) 1 k) +
        cbkpYOperator D intOp q r k) * S)
    (hSl : mapDerivation hcomm_l S =
      (-negPart (bkpGenerator (kpDressedLax S) (orlovShulmanM S Γ) 1 l) +
        cbkpYOperator D intOp q r l) * S)
    (hΓk : mapDerivation hcomm_k Γ = 0)
    (hΓl : mapDerivation hcomm_l Γ = 0)
    (hδkq : ∀ i : Fin m, δk (q i) =
      (k : ℚ) • cbkpLaxIterEval D intOp q r (k - 1) (q i) +
        cbkpYEval D intOp q r k (q i) +
        evalDiff (posPart (bkpGenerator (kpDressedLax S) (orlovShulmanM S Γ) 1 k)) (q i))
    (hδkr : ∀ i : Fin m, δk (r i) =
      (k : ℚ) • cbkpLaxIterEval D intOp q r (k - 1) (r i) +
        cbkpYEval D intOp q r k (r i) +
        evalDiff (posPart (bkpGenerator (kpDressedLax S) (orlovShulmanM S Γ) 1 k)) (r i))
    (hδlq : ∀ i : Fin m, δl (q i) =
      (l : ℚ) • cbkpLaxIterEval D intOp q r (l - 1) (q i) +
        cbkpYEval D intOp q r l (q i) +
        evalDiff (posPart (bkpGenerator (kpDressedLax S) (orlovShulmanM S Γ) 1 l)) (q i))
    (hδlr : ∀ i : Fin m, δl (r i) =
      (l : ℚ) • cbkpLaxIterEval D intOp q r (l - 1) (r i) +
        cbkpYEval D intOp q r l (r i) +
        evalDiff (posPart (bkpGenerator (kpDressedLax S) (orlovShulmanM S Γ) 1 l)) (r i)) :
    mapDerivation hcomm_k (mapDerivation hcomm_l S) -
      mapDerivation hcomm_l (mapDerivation hcomm_k S) =
      (-2 * ((k : ℤ) - l) : ℚ) •
        ((-negPart (bkpGenerator (kpDressedLax S) (orlovShulmanM S Γ) 1 (k + l - 1)) +
            cbkpYOperator D intOp q r (k + l - 1)) * S) := by
  let L := kpDressedLax S
  let M := orlovShulmanM S Γ
  let Ak := bkpGenerator L M 1 k
  let Al := bkpGenerator L M 1 l
  let f := Sum.elim q (fun i => -r i)
  let g := Sum.elim (fun i => D (r i)) (fun i => D (q i))
  let fIter := fun j α => rankOneLaxIterEval D intOp f g j (f α)
  let gAdjIter := fun j α => rankOneLaxAdjIterEval D intOp f g j (g α)
  have hLM : L * M - M * L = 1 := orlovShulman_comm_lax hS hΓ
  have hLL1 : L * kpDressedLaxInv S = 1 := kpDressedLax_mul_inv hS
  have hLL2 : kpDressedLaxInv S * L = 1 := kpDressedLaxInv_mul hS
  have hL_bkp : formalAdjoint L * del D = -del D * L := by
    dsimp only [L]; rw [hL_eq]; exact cbkpLax_formalAdjoint D q r
  have hA_comm : ∀ {r_ord : ℕ}, Odd r_ord →
      bkpGenerator L M 1 r_ord * rankOneLax D f g - rankOneLax D f g * bkpGenerator L M 1 r_ord =
        (-2 : ℚ) • rankOneLax D f g ^ r_ord := fun hr => by
    rw [← cbkpLax_eq_rankOneLax, ← hL_eq, bkpGenerator_def, pow_one]
    exact bkpGenerator_one_comm_lax hLM hr
  have hAk_pos : formalAdjoint (posPart Ak) * del D = -del D * posPart Ak :=
    bkpGenerator_posPart_formalAdjoint hLL1 hLL2 hL_bkp hM_adj 1 hk.pos
  have hAl_pos : formalAdjoint (posPart Al) * del D = -del D * posPart Al :=
    bkpGenerator_posPart_formalAdjoint hLL1 hLL2 hL_bkp hM_adj 1 hl.pos
  have hAk_Al : mapDerivation hcomm_k Al =
      (-negPart Ak + cbkpYOperator D intOp q r k) * Al -
        Al * (-negPart Ak + cbkpYOperator D intOp q r k) :=
    bimod_bkpGenerator_one (mapDerivation hcomm_k)
      (derivation_kpDressedLax (mapDerivation_del hcomm_k) hS hSk)
      (derivation_orlovShulmanM hS hSk hΓk) l
  have hAl_Ak : mapDerivation hcomm_l Ak =
      (-negPart Al + cbkpYOperator D intOp q r l) * Ak -
        Ak * (-negPart Al + cbkpYOperator D intOp q r l) :=
    bimod_bkpGenerator_one (mapDerivation hcomm_l)
      (derivation_kpDressedLax (mapDerivation_del hcomm_l) hS hSl)
      (derivation_orlovShulmanM hS hSl hΓl) k
  have hfJ : ∀ α : Fin m ⊕ Fin m, f α ∈ J := fun
    | .inl i => hqJ i | .inr i => J.neg_mem (hrJ i)
  have hgJ : ∀ α : Fin m ⊕ Fin m, g α ∈ J := fun
    | .inl i => hJ_deriv _ (hrJ i) | .inr i => hJ_deriv _ (hqJ i)
  have hq_bc : ∀ i : Fin m, ∀ u : A, intOp (D (q i * u)) = q i * u :=
    fun i u => hJ_int _ (J.mul_mem_right u (hqJ i))
  have hr_bc : ∀ i : Fin m, ∀ u : A, intOp (D (r i * u)) = r i * u :=
    fun i u => hJ_int _ (J.mul_mem_right u (hrJ i))
  have hδf_step : ∀ (δ : Derivation ℚ A A) (r_ord : ℕ) (Ar : D.PseudoDiffOperator)
      (_ : ∀ i : Fin m, δ (q i) = (r_ord : ℚ) • cbkpLaxIterEval D intOp q r (r_ord - 1) (q i) +
        cbkpYEval D intOp q r r_ord (q i) + evalDiff (posPart Ar) (q i))
      (_ : ∀ i : Fin m, δ (r i) = (r_ord : ℚ) • cbkpLaxIterEval D intOp q r (r_ord - 1) (r i) +
        cbkpYEval D intOp q r r_ord (r i) + evalDiff (posPart Ar) (r i))
      (α : Fin m ⊕ Fin m),
      δ (f α) = (r_ord : ℚ) • rankOneLaxIterEval D intOp f g (r_ord - 1) (f α) +
        rankOneYEval D intOp fIter gAdjIter r_ord (f α) + evalDiff (posPart Ar) (f α) := by
    intro δ r_ord Ar hδq hδr α
    cases α with
    | inl i =>
      simp only [f, Sum.elim_inl]
      rw [hδq i, cbkpLaxIterEval_eq_rankOne, cbkpYEval_eq_rankOne]
    | inr i =>
      simp only [f, Sum.elim_inr]
      rw [map_neg, hδr i, rankOneLaxIterEval_neg, cbkpLaxIterEval_eq_rankOne,
        ← neg_one_smul ℚ (r i), rankOneYEval_smul, neg_one_smul, ← cbkpYEval_eq_rankOne,
        neg_one_smul, evalDiff_map_neg D, smul_neg]
      abel
  have hδg_step : ∀ (δ : Derivation ℚ A A) (hcomm : ∀ a : A, δ (D a) = D (δ a))
      {r_ord : ℕ} (hr_odd : Odd r_ord) {Ar : D.PseudoDiffOperator}
      (_ : formalAdjoint (posPart Ar) * del D = -del D * posPart Ar)
      (_ : ∀ i : Fin m, δ (q i) = (r_ord : ℚ) • cbkpLaxIterEval D intOp q r (r_ord - 1) (q i) +
        cbkpYEval D intOp q r r_ord (q i) + evalDiff (posPart Ar) (q i))
      (_ : ∀ i : Fin m, δ (r i) = (r_ord : ℚ) • cbkpLaxIterEval D intOp q r (r_ord - 1) (r i) +
        cbkpYEval D intOp q r r_ord (r i) + evalDiff (posPart Ar) (r i))
      (α : Fin m ⊕ Fin m),
      δ (g α) = (r_ord : ℚ) • rankOneLaxAdjIterEval D intOp f g (r_ord - 1) (g α) -
        rankOneYAdjEval D intOp fIter gAdjIter r_ord (g α) -
        evalDiff (formalAdjoint (posPart Ar)) (g α) := by
    intro δ hcomm r_ord hr_odd Ar hAr_pos hδq hδr α
    cases α with
    | inl i =>
      have hc := (cbkp_addSymm_deriv_compat D intOp hintR q r hq_bc hr_bc hAr_pos hr_odd i).2
      simp only [g, Sum.elim_inl, hcomm (r i), hδr i]
      rw [← hc, cbkpLaxAdjIterEval_eq_rankOne, cbkpYAdjEval_eq_rankOne]
    | inr i =>
      have hc := (cbkp_addSymm_deriv_compat D intOp hintR q r hq_bc hr_bc hAr_pos hr_odd i).1
      simp only [g, Sum.elim_inr, hcomm (q i), hδq i]
      rw [← hc, cbkpLaxAdjIterEval_eq_rankOne, cbkpYAdjEval_eq_rankOne]
  have hYcurv :
      (mapDerivation hcomm_k (cbkpYOperator D intOp q r l) -
          negPart (posPart Ak * cbkpYOperator D intOp q r l -
            cbkpYOperator D intOp q r l * posPart Ak)) -
        (mapDerivation hcomm_l (cbkpYOperator D intOp q r k) -
          negPart (posPart Al * cbkpYOperator D intOp q r k -
            cbkpYOperator D intOp q r k * posPart Al)) -
        (cbkpYOperator D intOp q r k * cbkpYOperator D intOp q r l -
          cbkpYOperator D intOp q r l * cbkpYOperator D intOp q r k) =
      (-2 * ((k : ℤ) - l) : ℚ) • cbkpYOperator D intOp q r (k + l - 1) := by
    have hc := rankOneY_curvature D intOp hintR J hJ_deriv hJ_int hJ_intOp hcomm_k hcomm_l
      hJ_δk hJ_δl f g hfJ hgJ hk hl (hA_comm hk) (hA_comm hl)
      (hδf_step δk k Ak hδkq hδkr) (hδg_step δk hcomm_k hk hAk_pos hδkq hδkr)
      (hδf_step δl l Al hδlq hδlr) (hδg_step δl hcomm_l hl hAl_pos hδlq hδlr)
    dsimp only at hc
    rwa [← cbkpYOperator_eq_rankOne D intOp q r k, ← cbkpYOperator_eq_rankOne D intOp q r l,
      ← cbkpYOperator_eq_rankOne D intOp q r (k + l - 1)] at hc
  exact addSymm_wave_bracket_of_generator_curv (mapDerivation_negPart hcomm_k)
    (mapDerivation_negPart hcomm_l) (bkpGenerator L M 1)
    (cbkpYOperator_posPart D intOp q r k) (cbkpYOperator_posPart D intOp q r l)
    (bkpGenerator_one_bracket hLM hk hl) hSk hSl hAk_Al hAl_Ak hYcurv

end CBKPSymmetries

end Papers.arxiv_1007_2701
