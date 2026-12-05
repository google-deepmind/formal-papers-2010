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

public import PaperLib.RingTheory.Derivation.DressingOperator

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# KP, CKP, BKP, and Constrained KP Hierarchy Background

This module formalizes the algebraic pseudo-differential operator machinery for KP, CKP, BKP, and
constrained KP (`cKP`) hierarchies under standard Lean axioms, establishing:
- Sato dressing `L = S ∂ S⁻¹`, Sato flows, Lax equations, and Zakharov–Shabat equations.
- Eigenfunction and adjoint eigenfunction compatibility with Zakharov–Shabat zero-curvature flows.
- Orlov–Shulman operator `M = S Γ S⁻¹`, canonical bracket `[L, M] = 1` (i.e. `[M, L] = -1`),
  evolution `δ_k M = [B_k, M]`, `δ_k (M^m L^n) = [B_k, M^m L^n]`, and the `m = 1` (`M L^k`)
  centerless `W_{1+∞}` additional symmetry bracket `w1Inf_wave_bracket` on wave operators.
- CKP (`L^* = -L`) and BKP (`L^* = -∂ L ∂⁻¹`) reductions, general additional symmetry generators
  `A_{m,l}`, their reduction constraints, and the `m = 1` centerless `W^C_{1+∞}` / `W^B_{1+∞}`
  Lie brackets `[A_{1,k}, A_{1,l}] = 2(k - l) A_{1, k+l-1}` for odd `k, l ≥ 1`.
- Constrained KP (`cKP`) Lax operator `ckpLax`, iterated evaluators, rank-one operator `rankOneOp`,
  and symmetry generator `ckpXOperator`.

Expository background on formal analytic KP wave/`τ`-function series (`[dkjm, dl1]`) and cited
literature cKP flow identities (`[aratyn1997]`) are outside the algebraic results proved later.

## Main declarations

- `kpDressedLax`, `kpDressedLaxInv`, `sato_implies_kpLax`, `sato_implies_zakharovShabat`,
  `zakharovShabat_compat_eigenfunction`, `zakharovShabat_compat_adjointEigenfunction`.
- `orlovShulmanM`, `orlovShulman_comm_lax`, `lax_pow_comm_orlovShulman`, `orlovShulman_flow`,
  `orlovShulman_pow_lax_pow_flow`, `w1Inf_wave_bracket`.
- `ckpGenerator`, `ckpGenerator_formalAdjoint`, `ckpGenerator_one_comm_lax`,
  `ckpGenerator_one_bracket`.
- `bkpGenerator`, `bkpGenerator_formalAdjoint`, `bkpGenerator_posPart_formalAdjoint`,
  `bkpGenerator_negPart_formalAdjoint`, `bkpGenerator_one_bracket`.
- `rankOneOp`, `ckpLax`, `ckpLaxEval`, `ckpLaxAdjEval`, `ckpLaxIterEval`, `ckpLaxAdjIterEval`,
  and `ckpXOperator`.

## Source correspondence

- `main.tex` (`arXiv:1007.2701v1`): Section 2
  (eq. (2.1) through eq. (2.30), lines 189–397), formalizing eqs. (2.1)–(2.4),
  (2.8)–(2.27), and the generator definition `X_{k-1}` (`ckpXOperator`, eq. (2.30),
  `main.tex:392–397`); in particular `ckpLax` corresponds to eq. (2.25) (`main.tex:359–361`) and
  `sato_implies_kpLax` covers eq. (2.26) (`main.tex:364–366`).
- Expository eqs. (2.5)–(2.7) (`main.tex:217–232`) and cited `[aratyn1997]`
  formulas eqs. (2.27)–(2.28), (2.31)–(2.32) (`main.tex:373–402`) are
  prior-literature motivation.

## Formalization Notes

- In eq. (2.25) (`main.tex:360`), the rank-one term in `L = ∂ + ∑ Φ_i ∂⁻¹ Ψ_i` prints
  `\partial^{-i}` rather than `\partial^{-1}` (`[aratyn1997]`; eq. (2.27)
  at `main.tex:374–375` uses `\partial^{-1}`). Formalized with `∂⁻¹` (see
  `README.md#formalization-notes`).
-/

public section

universe u

namespace Papers.arxiv_1007_2701

open Derivation.PseudoDiffOperator

private lemma bimod_leibniz {R : Type*} [Ring R] [Algebra ℚ R]
    (δ : TauCeti.BimoduleDerivation ℚ R R) (a b : R) :
    δ (a * b) = δ a * b + a * δ b := by
  rw [δ.leibniz]
  simp [smul_eq_mul, add_comm]

section DressingAndFlows

variable {A : Type u} [CommRing A] [Algebra ℚ A] {D : Derivation ℚ A A}

/-- Dressed KP Lax operator `L = S ∂ S⁻¹` for a dressing operator `S = 1 + S_-`. -/
@[expose] noncomputable def kpDressedLax (S : D.PseudoDiffOperator) : D.PseudoDiffOperator :=
  S * del D * dressingInv S

/-- Unfolding lemma for `kpDressedLax`. -/
theorem kpDressedLax_def (S : D.PseudoDiffOperator) :
    kpDressedLax S = S * del D * dressingInv S := rfl

/-- Formal inverse `L⁻¹ = S ∂⁻¹ S⁻¹` of a dressed Lax operator `L = S ∂ S⁻¹`. -/
@[expose] noncomputable def kpDressedLaxInv (S : D.PseudoDiffOperator) : D.PseudoDiffOperator :=
  S * delInv D * dressingInv S

/-- Unfolding lemma for `kpDressedLaxInv`. -/
theorem kpDressedLaxInv_def (S : D.PseudoDiffOperator) :
    kpDressedLaxInv S = S * delInv D * dressingInv S := rfl

/-- Right inverse relation `L * L⁻¹ = 1` for `L = S ∂ S⁻¹` and `S_+ = 1`. -/
theorem kpDressedLax_mul_inv {S : D.PseudoDiffOperator} (hS : posPart S = 1) :
    kpDressedLax S * kpDressedLaxInv S = 1 := by
  rw [kpDressedLax_def, kpDressedLaxInv_def]
  calc
    (S * del D * dressingInv S) * (S * delInv D * dressingInv S)
      = S * del D * (dressingInv S * S) * delInv D * dressingInv S := by simp only [mul_assoc]
    _ = S * (del D * delInv D) * dressingInv S := by
        rw [dressingInv_mul hS]; simp only [mul_one, mul_assoc]
    _ = 1 := by rw [del_mul_delInv, mul_one, mul_dressingInv hS]

/-- Left inverse relation `L⁻¹ * L = 1` for `L = S ∂ S⁻¹` and `S_+ = 1`. -/
theorem kpDressedLaxInv_mul {S : D.PseudoDiffOperator} (hS : posPart S = 1) :
    kpDressedLaxInv S * kpDressedLax S = 1 := by
  rw [kpDressedLax_def, kpDressedLaxInv_def]
  calc
    (S * delInv D * dressingInv S) * (S * del D * dressingInv S)
      = S * delInv D * (dressingInv S * S) * del D * dressingInv S := by simp only [mul_assoc]
    _ = S * (delInv D * del D) * dressingInv S := by
        rw [dressingInv_mul hS]; simp only [mul_one, mul_assoc]
    _ = 1 := by rw [delInv_mul_del, mul_one, mul_dressingInv hS]

/-- The differential part of `L = S ∂ S⁻¹` is `∂` whenever `S_+ = 1`. -/
theorem kpDressedLax_posPart {S : D.PseudoDiffOperator} (hS : posPart S = 1) :
    posPart (kpDressedLax S) = del D := by
  have hS_eq : S = 1 + negPart S := by
    have h := Derivation.PseudoDiffOperator.posPart_add_negPart S; rw [hS] at h; exact h.symm
  have hSinv_pos : posPart (dressingInv S) = 1 := by
    ext (i : ℤ)
    by_cases hi : 0 ≤ i
    · have h0 : (-i).toNat ≤ 0 := by omega
      have hc := coeff_dressingInv_eq S i h0
      simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero] at hc
      rw [coeff_posPart, ite_eq_left_iff.mpr (fun h => absurd hi h), hc]
    · have hne : i ≠ 0 := by omega
      rw [coeff_posPart, ite_eq_right_iff.mpr (fun h => absurd h hi),
        coeff_one, ite_eq_right_iff.mpr (fun h => absurd h hne)]
  have hSinv_eq : dressingInv S = 1 + negPart (dressingInv S) := by
    have h := Derivation.PseudoDiffOperator.posPart_add_negPart (dressingInv S)
    rw [hSinv_pos] at h
    exact h.symm
  have hexpand : kpDressedLax S =
      del D + (negPart S * del D + del D * negPart (dressingInv S) +
        negPart S * del D * negPart (dressingInv S)) := by
    unfold kpDressedLax
    calc
      S * del D * dressingInv S
        = (1 + negPart S) * del D * (1 + negPart (dressingInv S)) := by
          rw [← hS_eq, ← hSinv_eq]
      _ = del D + (negPart S * del D + del D * negPart (dressingInv S) +
            negPart S * del D * negPart (dressingInv S)) := by
          noncomm_ring
  rw [hexpand, posPart_add, posPart_del]
  have hneg_bdd : ∀ P : D.PseudoDiffOperator, ∀ r : ℤ, (-1 : ℤ) < r → (negPart P).coeff r = 0 := by
    intro P r hr
    rw [coeff_negPart, ite_eq_right_iff.mpr (fun h => by omega)]
  have hdel_bdd : ∀ r : ℤ, (1 : ℤ) < r → (del D).coeff r = 0 := by
    intro r hr
    rw [coeff_del, ite_eq_right_iff.mpr (fun h => by omega)]
  have h1_bdd : ∀ r : ℤ, (0 : ℤ) < r → (negPart S * del D).coeff r = 0 := fun r hr =>
    coeff_mul_eq_zero_of_gt (hneg_bdd S) hdel_bdd (by omega)
  have h2_bdd : ∀ r : ℤ, (0 : ℤ) < r → (del D * negPart (dressingInv S)).coeff r = 0 := fun r hr =>
    coeff_mul_eq_zero_of_gt hdel_bdd (hneg_bdd (dressingInv S)) (by omega)
  have h3_bdd : ∀ r : ℤ, (-1 : ℤ) < r →
      (negPart S * del D * negPart (dressingInv S)).coeff r = 0 := fun r hr =>
    coeff_mul_eq_zero_of_gt h1_bdd (hneg_bdd (dressingInv S)) (by omega)
  have hsum_pos : posPart (negPart S * del D + del D * negPart (dressingInv S) +
      negPart S * del D * negPart (dressingInv S)) = 0 := by
    ext (i : ℤ)
    by_cases hi : 0 ≤ i
    · rw [coeff_posPart, ite_eq_left_iff.mpr (fun h => absurd hi h), coeff_zero,
        coeff_add, coeff_add]
      rcases eq_or_lt_of_le hi with rfl | hpos
      · have hm := mul_dressingInv hS
        conv_lhs at hm => arg 1; rw [hS_eq]
        conv_lhs at hm => arg 2; rw [hSinv_eq]
        have hm1 := congrArg (fun X => X.coeff (-1)) hm
        simp only [add_mul, mul_add, mul_one, one_mul, coeff_add] at hm1
        have hp_neg1 : (negPart S * negPart (dressingInv S)).coeff (-1) = 0 :=
          coeff_mul_eq_zero_of_gt (hneg_bdd S) (hneg_bdd (dressingInv S)) (by omega)
        have hone1 : (1 : D.PseudoDiffOperator).coeff (-1) = 0 := by simp [coeff_one]
        rw [hone1, hp_neg1, zero_add, add_zero] at hm1
        have hc1 : (negPart S * del D).coeff 0 = (negPart S).coeff (-1) := by
          rw [coeff_mul_eq (hneg_bdd S) hdel_bdd 0]
          simp [coeff_del, genBinom_zero]
        have hc2 :
            (del D * negPart (dressingInv S)).coeff 0 = (negPart (dressingInv S)).coeff (-1) := by
          rw [coeff_mul_eq hdel_bdd (hneg_bdd (dressingInv S)) 0]
          simp [coeff_del, genBinom_zero]
        rw [hc1, hc2, h3_bdd 0 (by omega), hm1, add_zero]
      · rw [h1_bdd i hpos, h2_bdd i hpos, h3_bdd i (by omega), add_zero, add_zero]
    · simp [coeff_posPart, hi]
  rw [hsum_pos, add_zero]

/-- Powers of the dressed Lax operator satisfy `(S ∂ S⁻¹)^n = S ∂^n S⁻¹`. -/
theorem kpDressedLax_pow {S : D.PseudoDiffOperator} (hS : posPart S = 1) (n : ℕ) :
    kpDressedLax S ^ n = S * (del D ^ n) * dressingInv S := by
  induction n with
  | zero =>
    simp [kpDressedLax, mul_dressingInv hS]
  | succ n ih =>
    rw [pow_succ, ih, pow_succ]
    calc
      S * del D ^ n * dressingInv S * kpDressedLax S
        = S * del D ^ n * (dressingInv S * S) * del D * dressingInv S := by
          unfold kpDressedLax
          simp only [mul_assoc]
      _ = S * (del D ^ n * del D) * dressingInv S := by
          rw [dressingInv_mul hS]
          simp only [mul_one, mul_assoc]

/-- Any derivation `δ` of `D.PseudoDiffOperator` acting on `L = S ∂ S⁻¹` with `δ ∂ = 0` and
`δ S = G * S` satisfies the Lax equation `δ L = [G, L]`. -/
theorem derivation_kpDressedLax
    {δ : TauCeti.BimoduleDerivation ℚ D.PseudoDiffOperator D.PseudoDiffOperator}
    (hδ_del : δ (del D) = 0) {S G : D.PseudoDiffOperator} (hS : posPart S = 1)
    (hflow : δ S = G * S) :
    δ (kpDressedLax S) = G * kpDressedLax S - kpDressedLax S * G := by
  have hinv_id : δ (S * dressingInv S) = 0 := by
    rw [mul_dressingInv hS, δ.map_one_eq_zero]
  have hinv : δ (dressingInv S) = -dressingInv S * G := by
    rw [bimod_leibniz] at hinv_id
    have hmul : S * δ (dressingInv S) = -G := by
      rw [hflow, mul_assoc, mul_dressingInv hS, mul_one] at hinv_id
      calc
        S * δ (dressingInv S) = (G + S * δ (dressingInv S)) - G := by abel
        _ = 0 - G := by rw [hinv_id]
        _ = -G := zero_sub G
    calc
      δ (dressingInv S) = (dressingInv S * S) * δ (dressingInv S) := by
        rw [dressingInv_mul hS, one_mul]
      _ = dressingInv S * (S * δ (dressingInv S)) := by rw [mul_assoc]
      _ = -dressingInv S * G := by rw [hmul, mul_neg, neg_mul]
  unfold kpDressedLax
  rw [bimod_leibniz, bimod_leibniz, hδ_del, hflow, hinv]
  noncomm_ring

/-- Sato's flow `δ S = -(L^n)_- S` implies the KP Lax equation `δ L = [(L^n)_+, L]`. -/
theorem sato_implies_kpLax
    {δ : TauCeti.BimoduleDerivation ℚ D.PseudoDiffOperator D.PseudoDiffOperator}
    (hδ_del : δ (del D) = 0) {S : D.PseudoDiffOperator} (hS : posPart S = 1) (n : ℕ)
    (hsato : δ S = -negPart (kpDressedLax S ^ n) * S) :
    δ (kpDressedLax S) =
      posPart (kpDressedLax S ^ n) * kpDressedLax S -
        kpDressedLax S * posPart (kpDressedLax S ^ n) := by
  let L := kpDressedLax S
  have h1 := derivation_kpDressedLax hδ_del hS hsato
  have hcomm0 : L ^ n * L - L * L ^ n = 0 := by
    rw [← pow_succ, ← pow_succ', sub_self]
  calc
    δ L = -negPart (L ^ n) * L - L * (-negPart (L ^ n)) := h1
    _ = (posPart (L ^ n) - L ^ n) * L - L * (posPart (L ^ n) - L ^ n) := by
      have hneg : -negPart (L ^ n) = posPart (L ^ n) - L ^ n := by
        have h := Derivation.PseudoDiffOperator.posPart_add_negPart (L ^ n)
        calc
          -negPart (L ^ n) = (posPart (L ^ n) + negPart (L ^ n)) - L ^ n - negPart (L ^ n) := by
            rw [h, sub_self, zero_sub]
          _ = posPart (L ^ n) - L ^ n := by abel
      rw [hneg]
    _ = posPart (L ^ n) * L - L * posPart (L ^ n) - (L ^ n * L - L * L ^ n) := by
      noncomm_ring
    _ = posPart (L ^ n) * L - L * posPart (L ^ n) := by
      rw [hcomm0, sub_zero]

/-- Two KP Lax flows `δ_n L = [B_n, L]` and `δ_m L = [B_m, L]` with `B_k = (L^k)_+` satisfy the
Zakharov–Shabat zero-curvature equation `δ_n B_m - δ_m B_n + [B_m, B_n] = 0`. -/
theorem sato_implies_zakharovShabat
    {δn δm : TauCeti.BimoduleDerivation ℚ D.PseudoDiffOperator D.PseudoDiffOperator}
    (hpos_n : ∀ P, δn (posPart P) = posPart (δn P))
    (hpos_m : ∀ P, δm (posPart P) = posPart (δm P))
    {L : D.PseudoDiffOperator} {n m : ℕ}
    (hlax_n : δn L = posPart (L ^ n) * L - L * posPart (L ^ n))
    (hlax_m : δm L = posPart (L ^ m) * L - L * posPart (L ^ m)) :
    δn (posPart (L ^ m)) - δm (posPart (L ^ n)) +
      (posPart (L ^ m) * posPart (L ^ n) - posPart (L ^ n) * posPart (L ^ m)) = 0 := by
  have hpow : ∀ (δ : TauCeti.BimoduleDerivation ℚ D.PseudoDiffOperator D.PseudoDiffOperator)
      (B : D.PseudoDiffOperator),
      δ L = B * L - L * B → ∀ k : ℕ, δ (L ^ k) = B * L ^ k - L ^ k * B := by
    intro δ B hB k
    induction k with
    | zero => simp [δ.map_one_eq_zero]
    | succ k ih =>
      rw [pow_succ, bimod_leibniz, ih, hB]
      noncomm_ring
  let Bn := posPart (L ^ n)
  let Bm := posPart (L ^ m)
  let Z := δn Bm - δm Bn + (Bm * Bn - Bn * Bm)
  have hZ_neg : negPart Z = 0 := by
    have hBn_neg : negPart Bn = 0 := negPart_posPart _
    have hBm_neg : negPart Bm = 0 := negPart_posPart _
    have h1 : negPart (δn Bm) = 0 := by
      have hBm_eq : posPart Bm = Bm := posPart_posPart _
      calc
        negPart (δn Bm) = δn Bm - posPart (δn Bm) :=
          eq_sub_of_add_eq' (Derivation.PseudoDiffOperator.posPart_add_negPart _)
        _ = δn Bm - δn (posPart Bm) := by rw [← hpos_n]
        _ = 0 := by rw [hBm_eq, sub_self]
    have h2 : negPart (δm Bn) = 0 := by
      have hBn_eq : posPart Bn = Bn := posPart_posPart _
      calc
        negPart (δm Bn) = δm Bn - posPart (δm Bn) :=
          eq_sub_of_add_eq' (Derivation.PseudoDiffOperator.posPart_add_negPart _)
        _ = δm Bn - δm (posPart Bn) := by rw [← hpos_m]
        _ = 0 := by rw [hBn_eq, sub_self]
    simp only [Z, negPart_add, negPart_sub, h1, h2,
      negPart_mul_of_negPart_eq_zero hBm_neg hBn_neg,
      negPart_mul_of_negPart_eq_zero hBn_neg hBm_neg, sub_self, add_zero]
  have hZ_pos : posPart Z = 0 := by
    have hZ_eq : posPart Z = posPart (δn (L ^ m) - δm (L ^ n) + (Bm * Bn - Bn * Bm)) := by
      have h1 : posPart Z = Z := by
        have h := Derivation.PseudoDiffOperator.posPart_add_negPart Z
        rw [hZ_neg, add_zero] at h
        exact h
      have h2 : posPart (Bm * Bn - Bn * Bm) = Bm * Bn - Bn * Bm := by
        have h := Derivation.PseudoDiffOperator.posPart_add_negPart (Bm * Bn - Bn * Bm)
        have hneg : negPart (Bm * Bn - Bn * Bm) = 0 := by
          rw [negPart_sub,
            negPart_mul_of_negPart_eq_zero (negPart_posPart _) (negPart_posPart _),
            negPart_mul_of_negPart_eq_zero (negPart_posPart _) (negPart_posPart _), sub_self]
        rw [hneg, add_zero] at h
        exact h
      rw [h1, posPart_add, posPart_sub, h2]
      simp only [Z, Bm, Bn, hpos_n, hpos_m]
    rw [hZ_eq, hpow δn Bn hlax_n m, hpow δm Bm hlax_m n]
    have hAn : L ^ n = Bn + negPart (L ^ n) :=
      (Derivation.PseudoDiffOperator.posPart_add_negPart _).symm
    have hBm : L ^ m = Bm + negPart (L ^ m) :=
      (Derivation.PseudoDiffOperator.posPart_add_negPart _).symm
    have hcomm_pow : L ^ n * L ^ m = L ^ m * L ^ n := by
      rw [← pow_add, ← pow_add, Nat.add_comm]
    have halg : (Bn * L ^ m - L ^ m * Bn) - (Bm * L ^ n - L ^ n * Bm) + (Bm * Bn - Bn * Bm) =
        negPart (L ^ m) * negPart (L ^ n) - negPart (L ^ n) * negPart (L ^ m) := by
      have h1 : (Bn * (Bm + negPart (L ^ m)) - (Bm + negPart (L ^ m)) * Bn) -
          (Bm * (Bn + negPart (L ^ n)) - (Bn + negPart (L ^ n)) * Bm) + (Bm * Bn - Bn * Bm) =
          ((Bn + negPart (L ^ n)) * (Bm + negPart (L ^ m)) -
            (Bm + negPart (L ^ m)) * (Bn + negPart (L ^ n))) +
            (negPart (L ^ m) * negPart (L ^ n) - negPart (L ^ n) * negPart (L ^ m)) := by
        noncomm_ring
      rw [← hAn, ← hBm, hcomm_pow, sub_self, zero_add] at h1
      exact h1
    rw [halg, posPart_sub,
      posPart_mul_of_posPart_eq_zero (posPart_negPart _) (posPart_negPart _),
      posPart_mul_of_posPart_eq_zero (posPart_negPart _) (posPart_negPart _), sub_self]
  calc
    Z = posPart Z + negPart Z := (Derivation.PseudoDiffOperator.posPart_add_negPart Z).symm
    _ = 0 := by rw [hZ_pos, hZ_neg, add_zero]

/-- Eigenfunction compatibility `δ_n(B_m Φ) - δ_m(B_n Φ) = 0` under the Zakharov–Shabat
equation `δ_n B_m - δ_m B_n + [B_m, B_n] = 0`. -/
theorem zakharovShabat_compat_eigenfunction
    {δn δm : Derivation ℚ A A}
    (hcomm_n : ∀ a : A, δn (D a) = D (δn a))
    (hcomm_m : ∀ a : A, δm (D a) = D (δm a))
    {Bn Bm : D.PseudoDiffOperator}
    (hBn : negPart Bn = 0) (hBm : negPart Bm = 0)
    (hzs : mapDerivation hcomm_n Bm - mapDerivation hcomm_m Bn + (Bm * Bn - Bn * Bm) = 0)
    {Φ : A} (hΦn : δn Φ = evalDiff Bn Φ) (hΦm : δm Φ = evalDiff Bm Φ) :
    δn (evalDiff Bm Φ) - δm (evalDiff Bn Φ) = 0 := by
  have h_eval_δ : ∀ (δ : Derivation ℚ A A) (hc : ∀ a, δ (D a) = D (δ a))
      (P : D.PseudoDiffOperator) (f : A),
      δ (evalDiff P f) = evalDiff (mapDerivation hc P) f + evalDiff P (δ f) := by
    intro δ hc P f
    obtain ⟨N, hN⟩ := P.bddAbove
    have hδN : ∀ i, N < i → (mapDerivation hc P).coeff i = 0 := fun i hi => by
      rw [coeff_mapDerivation, hN i hi, map_zero]
    rw [evalDiff_eq_of_bound hN, evalDiff_eq_of_bound hδN, evalDiff_eq_of_bound hN,
      map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hiter : ∀ (m : ℕ) (a : A), δ (iterDeriv D m a) = iterDeriv D m (δ a) := by
      intro m a
      induction m with
      | zero => simp
      | succ m ihm => rw [iterDeriv_succ, hc, ihm, iterDeriv_succ]
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hiter, coeff_mapDerivation]
    ring
  rw [h_eval_δ δn hcomm_n Bm Φ, h_eval_δ δm hcomm_m Bn Φ, hΦn, hΦm,
    ← evalDiff_mul hBm hBn Φ, ← evalDiff_mul hBn hBm Φ]
  have hsum : evalDiff (mapDerivation hcomm_n Bm) Φ + evalDiff (Bm * Bn) Φ -
      (evalDiff (mapDerivation hcomm_m Bn) Φ + evalDiff (Bn * Bm) Φ) =
      evalDiff (mapDerivation hcomm_n Bm - mapDerivation hcomm_m Bn + (Bm * Bn - Bn * Bm)) Φ := by
    simp only [evalDiff_add, evalDiff_sub]
    ring
  rw [hsum, hzs, evalDiff_zero]

/-- Adjoint eigenfunction compatibility `δ_n(-B_m^* Ψ) - δ_m(-B_n^* Ψ) = 0` under the
Zakharov–Shabat equation `δ_n B_m - δ_m B_n + [B_m, B_n] = 0`. -/
theorem zakharovShabat_compat_adjointEigenfunction
    {δn δm : Derivation ℚ A A}
    (hcomm_n : ∀ a : A, δn (D a) = D (δn a))
    (hcomm_m : ∀ a : A, δm (D a) = D (δm a))
    {Bn Bm : D.PseudoDiffOperator}
    (hBn : negPart Bn = 0) (hBm : negPart Bm = 0)
    (hzs : mapDerivation hcomm_n Bm - mapDerivation hcomm_m Bn + (Bm * Bn - Bn * Bm) = 0)
    {Ψ : A}
    (hΨn : δn Ψ = -evalDiff (formalAdjoint Bn) Ψ)
    (hΨm : δm Ψ = -evalDiff (formalAdjoint Bm) Ψ) :
    δn (-evalDiff (formalAdjoint Bm) Ψ) - δm (-evalDiff (formalAdjoint Bn) Ψ) = 0 := by
  have h_eval_δ : ∀ (δ : Derivation ℚ A A) (hc : ∀ a, δ (D a) = D (δ a))
      (P : D.PseudoDiffOperator) (f : A),
      δ (evalDiff P f) = evalDiff (mapDerivation hc P) f + evalDiff P (δ f) := by
    intro δ hc P f
    obtain ⟨N, hN⟩ := P.bddAbove
    have hδN : ∀ i, N < i → (mapDerivation hc P).coeff i = 0 := fun i hi => by
      rw [coeff_mapDerivation, hN i hi, map_zero]
    rw [evalDiff_eq_of_bound hN, evalDiff_eq_of_bound hδN, evalDiff_eq_of_bound hN,
      map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hiter : ∀ (m : ℕ) (a : A), δ (iterDeriv D m a) = iterDeriv D m (δ a) := by
      intro m a
      induction m with
      | zero => simp
      | succ m ihm => rw [iterDeriv_succ, hc, ihm, iterDeriv_succ]
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hiter, coeff_mapDerivation]
    ring
  have heval_neg : ∀ (P : D.PseudoDiffOperator) (f : A), evalDiff P (-f) = -evalDiff P f := by
    intro P f
    obtain ⟨N, hN⟩ := P.bddAbove
    simp [evalDiff_eq_of_bound hN, Finset.sum_neg_distrib]
  have hBn_adj : negPart (formalAdjoint Bn) = 0 := by
    rw [← formalAdjoint_negPart, hBn, formalAdjoint_zero]
  have hBm_adj : negPart (formalAdjoint Bm) = 0 := by
    rw [← formalAdjoint_negPart, hBm, formalAdjoint_zero]
  rw [map_neg, map_neg, h_eval_δ δn hcomm_n (formalAdjoint Bm) Ψ,
    h_eval_δ δm hcomm_m (formalAdjoint Bn) Ψ, hΨn, hΨm, heval_neg, heval_neg,
    ← evalDiff_mul hBm_adj hBn_adj Ψ, ← evalDiff_mul hBn_adj hBm_adj Ψ,
    mapDerivation_formalAdjoint, mapDerivation_formalAdjoint]
  have hzs_adj : formalAdjoint (mapDerivation hcomm_n Bm - mapDerivation hcomm_m Bn +
      (Bm * Bn - Bn * Bm)) = 0 := by
    rw [hzs, formalAdjoint_zero]
  simp only [formalAdjoint_add, formalAdjoint_sub, formalAdjoint_mul] at hzs_adj
  have hsum : -(evalDiff (formalAdjoint (mapDerivation hcomm_n Bm)) Ψ +
        -evalDiff (formalAdjoint Bm * formalAdjoint Bn) Ψ) -
      -(evalDiff (formalAdjoint (mapDerivation hcomm_m Bn)) Ψ +
        -evalDiff (formalAdjoint Bn * formalAdjoint Bm) Ψ) =
      -evalDiff (formalAdjoint (mapDerivation hcomm_n Bm) -
        formalAdjoint (mapDerivation hcomm_m Bn) +
        (formalAdjoint Bn * formalAdjoint Bm - formalAdjoint Bm * formalAdjoint Bn)) Ψ := by
    simp only [evalDiff_add, evalDiff_sub]
    ring
  rw [hsum, hzs_adj, evalDiff_zero, neg_zero]

end DressingAndFlows

section OrlovShulmanAndReductions

variable {A : Type u} [CommRing A] [Algebra ℚ A] {D : Derivation ℚ A A}

/-- Orlov–Shulman operator `M = S Γ S⁻¹`. -/
@[expose] noncomputable def orlovShulmanM (S Γ : D.PseudoDiffOperator) : D.PseudoDiffOperator :=
  S * Γ * dressingInv S

/-- Unfolding lemma for `orlovShulmanM`. -/
theorem orlovShulmanM_def (S Γ : D.PseudoDiffOperator) :
    orlovShulmanM S Γ = S * Γ * dressingInv S := rfl

/-- Dressing `[Γ, ∂] = -1` yields `[M, L] = -1` (i.e. `L * M - M * L = 1`). -/
theorem orlovShulman_comm_lax {S Γ : D.PseudoDiffOperator} (hS : posPart S = 1)
    (hΓ : Γ * del D - del D * Γ = -1) :
    kpDressedLax S * orlovShulmanM S Γ - orlovShulmanM S Γ * kpDressedLax S = 1 := by
  have h1 : del D * Γ - Γ * del D = 1 := by
    have := congrArg Neg.neg hΓ
    simpa [neg_sub] using this
  unfold kpDressedLax orlovShulmanM
  calc
    (S * del D * dressingInv S) * (S * Γ * dressingInv S) -
        (S * Γ * dressingInv S) * (S * del D * dressingInv S)
      = S * del D * (dressingInv S * S) * Γ * dressingInv S -
          S * Γ * (dressingInv S * S) * del D * dressingInv S := by
        simp only [mul_assoc]
    _ = S * (del D * Γ - Γ * del D) * dressingInv S := by
        rw [dressingInv_mul hS]
        noncomm_ring
    _ = 1 := by
        rw [h1, mul_one, mul_dressingInv hS]

/-- Canonical bracket `[L, M] = 1` implies `[L^k, M] = k L^{k-1}` for `k ≥ 1`. -/
theorem lax_pow_comm_orlovShulman {L M : D.PseudoDiffOperator}
    (hLM : L * M - M * L = 1) (k : ℕ) :
    L ^ k * M - M * L ^ k = (k : ℚ) • L ^ (k - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero => simpa using hLM
    | succ k =>
      have hk : (k + 1 + 1 - 1) = k + 1 := rfl
      rw [hk, pow_succ L (k + 1)]
      calc
        (L ^ (k + 1) * L) * M - M * (L ^ (k + 1) * L)
          = L ^ (k + 1) * (L * M - M * L) + (L ^ (k + 1) * M - M * L ^ (k + 1)) * L := by
            noncomm_ring
        _ = L ^ (k + 1) + ((k + 1 : ℕ) : ℚ) • (L ^ k * L) := by
            rw [hLM, mul_one, ih, Algebra.smul_mul_assoc]
            rfl
        _ = (((k + 1 + 1 : ℕ) : ℚ)) • (L ^ (k + 1)) := by
            rw [← pow_succ L k, Nat.cast_add_one (k + 1), add_smul, one_smul, add_comm]

/-- Evolution of Orlov–Shulman operator `δ_k M = [B_k, M]` from `[δ_k - ∂^k, Γ] = 0` and Sato
flow `δ_k S = -(L^k)_- S`. -/
theorem orlovShulman_flow
    {δ : TauCeti.BimoduleDerivation ℚ D.PseudoDiffOperator D.PseudoDiffOperator}
    {S Γ : D.PseudoDiffOperator} (hS : posPart S = 1) (k : ℕ)
    (hsato : δ S = -negPart (kpDressedLax S ^ k) * S)
    (hΓ_flow : δ Γ = del D ^ k * Γ - Γ * del D ^ k) :
    δ (orlovShulmanM S Γ) =
      posPart (kpDressedLax S ^ k) * orlovShulmanM S Γ -
        orlovShulmanM S Γ * posPart (kpDressedLax S ^ k) := by
  let L := kpDressedLax S
  let M := orlovShulmanM S Γ
  have hinv_id : δ (S * dressingInv S) = 0 := by
    rw [mul_dressingInv hS, δ.map_one_eq_zero]
  have hinv : δ (dressingInv S) = dressingInv S * negPart (L ^ k) := by
    rw [bimod_leibniz] at hinv_id
    have hmul : S * δ (dressingInv S) = negPart (L ^ k) := by
      rw [hsato, mul_assoc, mul_dressingInv hS, mul_one] at hinv_id
      calc
        S * δ (dressingInv S) = (-negPart (L ^ k) + S * δ (dressingInv S)) + negPart (L ^ k) := by
          abel
        _ = 0 + negPart (L ^ k) := by rw [hinv_id]
        _ = negPart (L ^ k) := zero_add _
    calc
      δ (dressingInv S) = (dressingInv S * S) * δ (dressingInv S) := by
        rw [dressingInv_mul hS, one_mul]
      _ = dressingInv S * (S * δ (dressingInv S)) := by rw [mul_assoc]
      _ = dressingInv S * negPart (L ^ k) := by rw [hmul]
  have hLk : L ^ k = S * del D ^ k * dressingInv S := kpDressedLax_pow hS k
  have hconj : S * (del D ^ k * Γ - Γ * del D ^ k) * dressingInv S = L ^ k * M - M * L ^ k := by
    calc
      S * (del D ^ k * Γ - Γ * del D ^ k) * dressingInv S
        = S * del D ^ k * (dressingInv S * S) * Γ * dressingInv S -
            S * Γ * (dressingInv S * S) * del D ^ k * dressingInv S := by
          rw [dressingInv_mul hS]
          simp only [mul_sub, sub_mul, mul_assoc, mul_one]
      _ = (S * del D ^ k * dressingInv S) * (S * Γ * dressingInv S) -
            (S * Γ * dressingInv S) * (S * del D ^ k * dressingInv S) := by
          simp only [mul_assoc]
      _ = L ^ k * M - M * L ^ k := by rw [← hLk]; rfl
  unfold orlovShulmanM
  rw [bimod_leibniz, bimod_leibniz, hsato, hΓ_flow, hinv]
  calc
    (-negPart (kpDressedLax S ^ k) * S * Γ + S * (del D ^ k * Γ - Γ * del D ^ k)) * dressingInv S +
        S * Γ * (dressingInv S * negPart (L ^ k))
      = -negPart (L ^ k) * M + (L ^ k * M - M * L ^ k) + M * negPart (L ^ k) := by
        rw [add_mul, ← hconj]; simp only [L, M, orlovShulmanM, mul_assoc, neg_mul]
    _ = (L ^ k - negPart (L ^ k)) * M - M * (L ^ k - negPart (L ^ k)) := by
        noncomm_ring
    _ = posPart (L ^ k) * M - M * posPart (L ^ k) := by
        have hpos : L ^ k - negPart (L ^ k) = posPart (L ^ k) := by
          have h := Derivation.PseudoDiffOperator.posPart_add_negPart (L ^ k)
          calc
            L ^ k - negPart (L ^ k)
              = L ^ k - negPart (L ^ k) + (posPart (L ^ k) + negPart (L ^ k)) - L ^ k := by
              rw [h, add_sub_cancel_right]
            _ = posPart (L ^ k) := by abel
        rw [hpos]

/-- Evolution of monomials `δ_k (M^m L^n) = [B_k, M^m L^n]` under compatible Sato and
Orlov–Shulman flows. -/
theorem orlovShulman_pow_lax_pow_flow
    {δ : TauCeti.BimoduleDerivation ℚ D.PseudoDiffOperator D.PseudoDiffOperator}
    (hδ_del : δ (del D) = 0)
    {S Γ : D.PseudoDiffOperator} (hS : posPart S = 1) (k m n : ℕ)
    (hsato : δ S = -negPart (kpDressedLax S ^ k) * S)
    (hΓ_flow : δ Γ = del D ^ k * Γ - Γ * del D ^ k) :
    δ (orlovShulmanM S Γ ^ m * kpDressedLax S ^ n) =
      posPart (kpDressedLax S ^ k) * (orlovShulmanM S Γ ^ m * kpDressedLax S ^ n) -
        (orlovShulmanM S Γ ^ m * kpDressedLax S ^ n) * posPart (kpDressedLax S ^ k) := by
  let L := kpDressedLax S
  let M := orlovShulmanM S Γ
  let B := posPart (L ^ k)
  have hL : δ L = B * L - L * B := sato_implies_kpLax hδ_del hS k hsato
  have hM : δ M = B * M - M * B := orlovShulman_flow hS k hsato hΓ_flow
  have hpow : ∀ P : D.PseudoDiffOperator, δ P = B * P - P * B →
      ∀ r : ℕ, δ (P ^ r) = B * P ^ r - P ^ r * B := by
    intro P hP r
    induction r with
    | zero => simp [δ.map_one_eq_zero]
    | succ r ih => rw [pow_succ, bimod_leibniz, ih, hP]; noncomm_ring
  rw [bimod_leibniz, hpow M hM m, hpow L hL n]
  noncomm_ring

/-- Centerless `W_{1+∞}` Lie bracket on wave operators: if `δ^*_r S = -(M L^r)_- S` and
`δ^*_r` acts compatibly on `L` and `M`, then `[δ^*_k, δ^*_l] S = -(k - l) (-(M L^{k+l-1})_- S)`. -/
theorem w1Inf_wave_bracket
    {δk δl : TauCeti.BimoduleDerivation ℚ D.PseudoDiffOperator D.PseudoDiffOperator}
    (hneg_k : ∀ P, δk (negPart P) = negPart (δk P))
    (hneg_l : ∀ P, δl (negPart P) = negPart (δl P))
    {S L M : D.PseudoDiffOperator}
    (hLM : L * M - M * L = 1)
    {k l : ℕ} (hk_pos : 1 ≤ k) (hl_pos : 1 ≤ l)
    (hSk : δk S = -negPart (M * L ^ k) * S)
    (hSl : δl S = -negPart (M * L ^ l) * S)
    (hLk : δk L = -negPart (M * L ^ k) * L - L * (-negPart (M * L ^ k)))
    (hLl : δl L = -negPart (M * L ^ l) * L - L * (-negPart (M * L ^ l)))
    (hMk : δk M = -negPart (M * L ^ k) * M - M * (-negPart (M * L ^ k)))
    (hMl : δl M = -negPart (M * L ^ l) * M - M * (-negPart (M * L ^ l))) :
    δk (δl S) - δl (δk S) =
      (((l : ℤ) - k : ℤ) : ℚ) • (-negPart (M * L ^ (k + l - 1)) * S) := by
  have hinner : ∀ (δ : TauCeti.BimoduleDerivation ℚ D.PseudoDiffOperator D.PseudoDiffOperator)
      (G : D.PseudoDiffOperator),
      δ L = G * L - L * G → δ M = G * M - M * G →
      ∀ n : ℕ, δ (M * L ^ n) = G * (M * L ^ n) - (M * L ^ n) * G := by
    intro δ G hGL hGM n
    have hLn : δ (L ^ n) = G * L ^ n - L ^ n * G := by
      induction n with
      | zero => simp [δ.map_one_eq_zero]
      | succ n ih => rw [pow_succ, bimod_leibniz, ih, hGL]; noncomm_ring
    rw [bimod_leibniz, hGM, hLn]
    noncomm_ring
  let Ak := M * L ^ k
  let Al := M * L ^ l
  let Gk := -negPart Ak
  let Gl := -negPart Al
  have hcurv : δk Gl - δl Gk - (Gk * Gl - Gl * Gk) = -negPart (Al * Ak - Ak * Al) := by
    have h1 : δk Gl = -negPart (Gk * Al - Al * Gk) := by
      rw [show Gl = -negPart Al from rfl, map_neg, hneg_k, hinner δk Gk hLk hMk l]
    have h2 : δl Gk = -negPart (Gl * Ak - Ak * Gl) := by
      rw [show Gk = -negPart Ak from rfl, map_neg, hneg_l, hinner δl Gl hLl hMl k]
    have hneg_br : negPart (Gk * Gl - Gl * Gk) = Gk * Gl - Gl * Gk := by
      have hmul1 : negPart (Gk * Gl) = Gk * Gl := by
        have h := Derivation.PseudoDiffOperator.posPart_add_negPart (Gk * Gl)
        rw [posPart_mul_of_posPart_eq_zero
          (by simp [Gk, Derivation.PseudoDiffOperator.posPart_neg, posPart_negPart])
          (by simp [Gl, Derivation.PseudoDiffOperator.posPart_neg, posPart_negPart]), zero_add] at h
        exact h
      have hmul2 : negPart (Gl * Gk) = Gl * Gk := by
        have h := Derivation.PseudoDiffOperator.posPart_add_negPart (Gl * Gk)
        rw [posPart_mul_of_posPart_eq_zero
          (by simp [Gl, Derivation.PseudoDiffOperator.posPart_neg, posPart_negPart])
          (by simp [Gk, Derivation.PseudoDiffOperator.posPart_neg, posPart_negPart]), zero_add] at h
        exact h
      rw [negPart_sub, hmul1, hmul2]
    rw [h1, h2, ← hneg_br]
    have halg : -(Gk * Al - Al * Gk) - -(Gl * Ak - Ak * Gl) - (Gk * Gl - Gl * Gk) =
        -(Al * Ak - Ak * Al) + (posPart Al * posPart Ak - posPart Ak * posPart Al) := by
      have hAk' : posPart Ak = Ak - negPart Ak :=
        eq_sub_of_add_eq (Derivation.PseudoDiffOperator.posPart_add_negPart Ak)
      have hAl' : posPart Al = Al - negPart Al :=
        eq_sub_of_add_eq (Derivation.PseudoDiffOperator.posPart_add_negPart Al)
      dsimp only [Gk, Gl]
      rw [hAk', hAl']
      noncomm_ring
    have hlin : -negPart (Gk * Al - Al * Gk) - -negPart (Gl * Ak - Ak * Gl) -
        negPart (Gk * Gl - Gl * Gk) =
        negPart (-(Gk * Al - Al * Gk) - -(Gl * Ak - Ak * Gl) - (Gk * Gl - Gl * Gk)) := by
      simp only [negPart_sub, Derivation.PseudoDiffOperator.negPart_neg]
    have hpos_neg0 : negPart (posPart Al * posPart Ak - posPart Ak * posPart Al) = 0 := by
      rw [negPart_sub, negPart_mul_of_negPart_eq_zero (negPart_posPart _) (negPart_posPart _),
        negPart_mul_of_negPart_eq_zero (negPart_posPart _) (negPart_posPart _), sub_self]
    rw [hlin, halg, negPart_add, Derivation.PseudoDiffOperator.negPart_neg, hpos_neg0, add_zero]
  have hbr_M : Al * Ak - Ak * Al = (((l : ℤ) - k : ℤ) : ℚ) • (M * L ^ (k + l - 1)) := by
    have hck := lax_pow_comm_orlovShulman hLM k
    have hcl := lax_pow_comm_orlovShulman hLM l
    have hpow1 : L ^ (l - 1) * L ^ k = L ^ (k + l - 1) := by
      rw [← pow_add]; congr 1; omega
    have hpow2 : L ^ (k - 1) * L ^ l = L ^ (k + l - 1) := by
      rw [← pow_add]; congr 1; omega
    have hcomm_L : L ^ l * L ^ k = L ^ k * L ^ l := by
      rw [← pow_add, ← pow_add, Nat.add_comm]
    have halg_M : (M * L ^ l) * (M * L ^ k) - (M * L ^ k) * (M * L ^ l) =
        M * (L ^ l * M - M * L ^ l) * L ^ k - M * (L ^ k * M - M * L ^ k) * L ^ l := by
      calc
        (M * L ^ l) * (M * L ^ k) - (M * L ^ k) * (M * L ^ l)
          = (M * (L ^ l * M - M * L ^ l) * L ^ k - M * (L ^ k * M - M * L ^ k) * L ^ l) +
              M * M * (L ^ l * L ^ k - L ^ k * L ^ l) := by
            noncomm_ring
        _ = M * (L ^ l * M - M * L ^ l) * L ^ k - M * (L ^ k * M - M * L ^ k) * L ^ l := by
            rw [hcomm_L, sub_self, mul_zero, add_zero]
    calc
      (M * L ^ l) * (M * L ^ k) - (M * L ^ k) * (M * L ^ l)
        = M * (L ^ l * M - M * L ^ l) * L ^ k - M * (L ^ k * M - M * L ^ k) * L ^ l := halg_M
      _ = M * ((l : ℚ) • L ^ (l - 1)) * L ^ k - M * ((k : ℚ) • L ^ (k - 1)) * L ^ l := by
          rw [hcl, hck]
      _ = (l : ℚ) • (M * (L ^ (l - 1) * L ^ k)) - (k : ℚ) • (M * (L ^ (k - 1) * L ^ l)) := by
          simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_assoc]
      _ = (((l : ℤ) - k : ℤ) : ℚ) • (M * L ^ (k + l - 1)) := by
          rw [hpow1, hpow2, ← sub_smul]
          congr 1
          push_cast
          ring
  have hbr_neg : -negPart (Al * Ak - Ak * Al) =
      (((l : ℤ) - k : ℤ) : ℚ) • (-negPart (M * L ^ (k + l - 1))) := by
    rw [hbr_M, negPart_smul, smul_neg]
  have hS_step : δk (δl S) - δl (δk S) = (δk Gl - δl Gk - (Gk * Gl - Gl * Gk)) * S := by
    have hk_eval : δk (δl S) = δk Gl * S + Gl * (Gk * S) := by
      rw [show δl S = Gl * S from hSl, bimod_leibniz, show δk S = Gk * S from hSk]
    have hl_eval : δl (δk S) = δl Gk * S + Gk * (Gl * S) := by
      rw [show δk S = Gk * S from hSk, bimod_leibniz, show δl S = Gl * S from hSl]
    rw [hk_eval, hl_eval]
    noncomm_ring
  rw [hS_step, hcurv, hbr_neg, Algebra.smul_mul_assoc]

/-- Additional symmetry generator `A_{m,l} = M^m L^l - (-1)^l L^l M^m` of the CKP hierarchy. -/
@[expose] noncomputable def ckpGenerator (L M : D.PseudoDiffOperator) (m l : ℕ) :
    D.PseudoDiffOperator :=
  M ^ m * L ^ l - (-1 : ℚ) ^ l • (L ^ l * M ^ m)

/-- Unfolding lemma for `ckpGenerator`. -/
theorem ckpGenerator_def (L M : D.PseudoDiffOperator) (m l : ℕ) :
    ckpGenerator L M m l = M ^ m * L ^ l - (-1 : ℚ) ^ l • (L ^ l * M ^ m) := rfl

/-- Under the CKP reductions `L^* = -L` and `M^* = M`, `A_{m,l}^* = -A_{m,l}`. -/
theorem ckpGenerator_formalAdjoint {L M : D.PseudoDiffOperator}
    (hL : formalAdjoint L = -L) (hM : formalAdjoint M = M) (m l : ℕ) :
    formalAdjoint (ckpGenerator L M m l) = -ckpGenerator L M m l := by
  have hLpow : formalAdjoint (L ^ l) = (-1 : ℚ) ^ l • L ^ l := by
    induction l with
    | zero => simp [formalAdjoint_one]
    | succ l ih =>
      rw [pow_succ, formalAdjoint_mul, ih, hL, pow_succ]
      calc
        -L * ((-1 : ℚ) ^ l • L ^ l)
          = (-1 : ℚ) ^ l • (-(L * L ^ l)) := by
            rw [Algebra.mul_smul_comm, neg_mul]
        _ = ((-1 : ℚ) ^ l * -1) • (L ^ l * L) := by
            rw [mul_neg_one, neg_smul, smul_neg, (Commute.self_pow L l).eq]
  have hMpow : formalAdjoint (M ^ m) = M ^ m := by
    induction m with
    | zero => simp [formalAdjoint_one]
    | succ m ih => rw [pow_succ, formalAdjoint_mul, ih, hM, (Commute.self_pow M m).eq]
  rw [ckpGenerator_def, formalAdjoint_sub, formalAdjoint_mul, formalAdjoint_smul, formalAdjoint_mul,
    hLpow, hMpow, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, ← pow_add, ← two_mul,
    Even.neg_one_pow (even_two_mul l), one_smul]
  abel

/-- Under the CKP reductions `L^* = -L` and `M^* = M`, the differential part satisfies
`(A_{m,l})_+^* = -(A_{m,l})_+`. -/
theorem ckpGenerator_posPart_formalAdjoint {L M : D.PseudoDiffOperator}
    (hL : formalAdjoint L = -L) (hM : formalAdjoint M = M) (m l : ℕ) :
    formalAdjoint (posPart (ckpGenerator L M m l)) = -posPart (ckpGenerator L M m l) := by
  rw [formalAdjoint_posPart, ckpGenerator_formalAdjoint hL hM m l,
    Derivation.PseudoDiffOperator.posPart_neg]

/-- Canonical bracket `[L, M] = 1` implies `[A_{1,k}, L] = -2 L^k` for odd `k`. -/
theorem ckpGenerator_one_comm_lax {L M : D.PseudoDiffOperator}
    (hLM : L * M - M * L = 1) {k : ℕ} (hk : Odd k) :
    ckpGenerator L M 1 k * L - L * ckpGenerator L M 1 k = (-2 : ℚ) • L ^ k := by
  have hk_neg : (-1 : ℚ) ^ k = -1 := hk.neg_one_pow
  rw [ckpGenerator_def, pow_one, hk_neg, neg_smul, one_smul, sub_neg_eq_add]
  have hML : M * L - L * M = -1 := by
    have := congrArg Neg.neg hLM
    simpa [neg_sub] using this
  have hcomm_Lk : L ^ k * L = L * L ^ k := by rw [← pow_succ, ← pow_succ']
  have halg : (M * L ^ k + L ^ k * M) * L - L * (M * L ^ k + L ^ k * M) =
      (M * L - L * M) * L ^ k + L ^ k * (M * L - L * M) +
        (L ^ k * L - L * L ^ k) * M + M * (L ^ k * L - L * L ^ k) := by
    noncomm_ring
  rw [halg, hML, hcomm_Lk, sub_self, zero_mul, mul_zero, add_zero, add_zero, neg_mul, mul_neg,
    one_mul, mul_one, show (-2 : ℚ) = -(1 + 1) by norm_num, neg_smul, add_smul, one_smul,
    neg_add]

/-- Centerless `W^C_{1+∞}` Lie bracket `[A_{1,k}, A_{1,l}] = 2(k - l) A_{1, k+l-1}` for odd
`k, l ≥ 1`. -/
theorem ckpGenerator_one_bracket {L M : D.PseudoDiffOperator}
    (hLM : L * M - M * L = 1) {k l : ℕ} (hk : Odd k) (hl : Odd l) :
    ckpGenerator L M 1 k * ckpGenerator L M 1 l -
        ckpGenerator L M 1 l * ckpGenerator L M 1 k =
      (2 * ((k : ℤ) - l) : ℚ) • ckpGenerator L M 1 (k + l - 1) := by
  have hk_neg : (-1 : ℚ) ^ k = -1 := hk.neg_one_pow
  have hl_neg : (-1 : ℚ) ^ l = -1 := hl.neg_one_pow
  have hkl_odd : Odd (k + l - 1) := by
    obtain ⟨a, rfl⟩ := hk
    obtain ⟨b, rfl⟩ := hl
    refine ⟨a + b, by omega⟩
  have hkl_neg : (-1 : ℚ) ^ (k + l - 1) = -1 := hkl_odd.neg_one_pow
  have hrewrite : ∀ (n : ℕ), (-1 : ℚ) ^ n = -1 →
      ckpGenerator L M 1 n = (2 : ℚ) • (L ^ n * M) - (n : ℚ) • L ^ (n - 1) := by
    intro n hn
    unfold ckpGenerator
    rw [pow_one, hn, neg_smul, one_smul, sub_neg_eq_add]
    have hcomm := lax_pow_comm_orlovShulman hLM n
    have hML : M * L ^ n = L ^ n * M - (n : ℚ) • L ^ (n - 1) := by
      have : M * L ^ n + (n : ℚ) • L ^ (n - 1) = L ^ n * M := by
        rw [← hcomm]; abel
      exact eq_sub_of_add_eq this
    rw [hML, two_smul]
    abel
  rw [hrewrite k hk_neg, hrewrite l hl_neg, hrewrite (k + l - 1) hkl_neg]
  have hc_k : L ^ k * M - M * L ^ k = (k : ℚ) • L ^ (k - 1) := lax_pow_comm_orlovShulman hLM k
  have hc_l : L ^ l * M - M * L ^ l = (l : ℚ) • L ^ (l - 1) := lax_pow_comm_orlovShulman hLM l
  have hc_km : L ^ (k - 1) * M - M * L ^ (k - 1) = ((k - 1 : ℕ) : ℚ) • L ^ (k - 2) :=
    lax_pow_comm_orlovShulman hLM (k - 1)
  have hc_lm : L ^ (l - 1) * M - M * L ^ (l - 1) = ((l - 1 : ℕ) : ℚ) • L ^ (l - 2) :=
    lax_pow_comm_orlovShulman hLM (l - 1)
  have hk_pos : 1 ≤ k := hk.pos
  have hl_pos : 1 ≤ l := hl.pos
  have hp1 : L ^ (k - 1) * L ^ l = L ^ (k + l - 1) := by rw [← pow_add]; congr 1; omega
  have hp2 : L ^ (l - 1) * L ^ k = L ^ (k + l - 1) := by rw [← pow_add]; congr 1; omega
  have hp5 : L ^ (k - 1) * L ^ (l - 1) = L ^ (l - 1) * L ^ (k - 1) := by
    rw [← pow_add, ← pow_add, Nat.add_comm]
  have hbr1 : (L ^ k * M) * (L ^ l * M) - (L ^ l * M) * (L ^ k * M) =
      (((k : ℤ) - l : ℤ) : ℚ) • (L ^ (k + l - 1) * M) := by
    have hcomm_L : L ^ k * L ^ l = L ^ l * L ^ k := by
      rw [← pow_add, ← pow_add, Nat.add_comm]
    have halg1 : (L ^ k * M) * (L ^ l * M) - (L ^ l * M) * (L ^ k * M) =
        (L ^ k * M - M * L ^ k) * L ^ l * M - (L ^ l * M - M * L ^ l) * L ^ k * M := by
      calc
        (L ^ k * M) * (L ^ l * M) - (L ^ l * M) * (L ^ k * M)
          = (L ^ k * M - M * L ^ k) * L ^ l * M - (L ^ l * M - M * L ^ l) * L ^ k * M +
              M * (L ^ k * L ^ l - L ^ l * L ^ k) * M := by
            noncomm_ring
        _ = (L ^ k * M - M * L ^ k) * L ^ l * M - (L ^ l * M - M * L ^ l) * L ^ k * M := by
            rw [hcomm_L, sub_self, mul_zero, zero_mul, add_zero]
    calc
      (L ^ k * M) * (L ^ l * M) - (L ^ l * M) * (L ^ k * M)
        = (L ^ k * M - M * L ^ k) * L ^ l * M - (L ^ l * M - M * L ^ l) * L ^ k * M := halg1
      _ = ((k : ℚ) • (L ^ (k - 1) * L ^ l)) * M - ((l : ℚ) • (L ^ (l - 1) * L ^ k)) * M := by
          rw [hc_k, hc_l]
          simp only [Algebra.smul_mul_assoc, mul_assoc]
      _ = (((k : ℤ) - l : ℤ) : ℚ) • (L ^ (k + l - 1) * M) := by
          rw [hp1, hp2]
          push_cast
          rw [sub_smul, Algebra.smul_mul_assoc, Algebra.smul_mul_assoc]
  have hbr2 : (L ^ k * M) * L ^ (l - 1) - L ^ (l - 1) * (L ^ k * M) =
      -((l - 1 : ℕ) : ℚ) • L ^ (k + l - 2) := by
    by_cases hl1 : l = 1
    · simp [hl1]
    · have hl2 : 2 ≤ l := by omega
      have hp3 : L ^ k * L ^ (l - 2) = L ^ (k + l - 2) := by rw [← pow_add]; congr 1; omega
      have hcomm_L : L ^ k * L ^ (l - 1) = L ^ (l - 1) * L ^ k := by
        rw [← pow_add, ← pow_add, Nat.add_comm]
      have halg2 : (L ^ k * M) * L ^ (l - 1) - L ^ (l - 1) * (L ^ k * M) =
          -L ^ k * (L ^ (l - 1) * M - M * L ^ (l - 1)) := by
        calc
          (L ^ k * M) * L ^ (l - 1) - L ^ (l - 1) * (L ^ k * M)
            = L ^ k * (M * L ^ (l - 1)) - (L ^ (l - 1) * L ^ k) * M := by
              simp only [mul_assoc]
          _ = L ^ k * (M * L ^ (l - 1)) - L ^ k * (L ^ (l - 1) * M) := by
              rw [← hcomm_L, mul_assoc]
          _ = -L ^ k * (L ^ (l - 1) * M - M * L ^ (l - 1)) := by
              noncomm_ring
      rw [halg2, hc_lm, neg_mul, Algebra.mul_smul_comm, hp3, neg_smul]
  have hbr3 : L ^ (k - 1) * (L ^ l * M) - (L ^ l * M) * L ^ (k - 1) =
      ((k - 1 : ℕ) : ℚ) • L ^ (k + l - 2) := by
    by_cases hk1 : k = 1
    · simp [hk1]
    · have hk2 : 2 ≤ k := by omega
      have hp4 : L ^ (k - 2) * L ^ l = L ^ (k + l - 2) := by rw [← pow_add]; congr 1; omega
      have hcomm_L : L ^ (k - 1) * L ^ l = L ^ l * L ^ (k - 1) := by
        rw [← pow_add, ← pow_add, Nat.add_comm]
      have halg3 : L ^ (k - 1) * (L ^ l * M) - (L ^ l * M) * L ^ (k - 1) =
          (L ^ (k - 1) * M - M * L ^ (k - 1)) * L ^ l := by
        calc
          L ^ (k - 1) * (L ^ l * M) - (L ^ l * M) * L ^ (k - 1)
            = (L ^ (k - 1) * L ^ l) * M - L ^ l * (M * L ^ (k - 1)) := by
              simp only [mul_assoc]
          _ = L ^ l * (L ^ (k - 1) * M - M * L ^ (k - 1)) := by
              rw [hcomm_L, mul_assoc, mul_sub]
          _ = (L ^ (k - 1) * M - M * L ^ (k - 1)) * L ^ l := by
              rw [hc_km, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
                ← pow_add, ← pow_add, Nat.add_comm]
      rw [halg3, hc_km, Algebra.smul_mul_assoc, hp4]
  let Xk := L ^ k * M
  let Xl := L ^ l * M
  let Yk := L ^ (k - 1)
  let Yl := L ^ (l - 1)
  have hexpand : ((2 : ℚ) • Xk - (k : ℚ) • Yk) * ((2 : ℚ) • Xl - (l : ℚ) • Yl) -
      ((2 : ℚ) • Xl - (l : ℚ) • Yl) * ((2 : ℚ) • Xk - (k : ℚ) • Yk) =
      (4 : ℚ) • (Xk * Xl - Xl * Xk) - (2 * (l : ℚ)) • (Xk * Yl - Yl * Xk) -
        (2 * (k : ℚ)) • (Yk * Xl - Xl * Yk) + ((k : ℚ) * (l : ℚ)) • (Yk * Yl - Yl * Yk) := by
    rw [two_smul, two_smul]
    simp only [sub_mul, mul_sub, add_mul, mul_add, Algebra.smul_mul_assoc,
      Algebra.mul_smul_comm]
    module
  rw [hexpand]
  dsimp only [Xk, Xl, Yk, Yl]
  rw [hbr1, hbr2, hbr3, hp5, sub_self, smul_zero, add_zero]
  have hsub_idx : k + l - 1 - 1 = k + l - 2 := by omega
  rw [hsub_idx]
  have hcoeffA : (4 : ℚ) * (((k : ℤ) - l : ℤ) : ℚ) = (2 * ((k : ℤ) - l) : ℚ) * 2 := by
    push_cast; ring
  have hcoeffB : -(2 * (l : ℚ)) * -((l - 1 : ℕ) : ℚ) - (2 * (k : ℚ)) * ((k - 1 : ℕ) : ℚ) =
      -(2 * ((k : ℤ) - l) : ℚ) * ((k + l - 1 : ℕ) : ℚ) := by
    rw [Nat.cast_sub hk_pos, Nat.cast_sub hl_pos, Nat.cast_sub (by omega : 1 ≤ k + l)]
    push_cast
    ring
  simp only [smul_smul, smul_sub]
  rw [hcoeffA]
  have hcombine : -((2 * (l : ℚ)) * -((l - 1 : ℕ) : ℚ)) • L ^ (k + l - 2) +
      -((2 * (k : ℚ)) * ((k - 1 : ℕ) : ℚ)) • L ^ (k + l - 2) =
      (-(2 * ((k : ℤ) - l) : ℚ) * ((k + l - 1 : ℕ) : ℚ)) • L ^ (k + l - 2) := by
    rw [← add_smul, ← hcoeffB]
    module
  calc
    ((2 * ((k : ℤ) - l) : ℚ) * 2) • (L ^ (k + l - 1) * M) -
        ((2 * (l : ℚ)) * -((l - 1 : ℕ) : ℚ)) • L ^ (k + l - 2) -
        ((2 * (k : ℚ)) * ((k - 1 : ℕ) : ℚ)) • L ^ (k + l - 2)
      = ((2 * ((k : ℤ) - l) : ℚ) * 2) • (L ^ (k + l - 1) * M) +
          (-((2 * (l : ℚ)) * -((l - 1 : ℕ) : ℚ)) • L ^ (k + l - 2) +
            -((2 * (k : ℚ)) * ((k - 1 : ℕ) : ℚ)) • L ^ (k + l - 2)) := by
        module
    _ = ((2 * ((k : ℤ) - l) : ℚ) * 2) • (L ^ (k + l - 1) * M) +
          (-(2 * ((k : ℤ) - l) : ℚ) * ((k + l - 1 : ℕ) : ℚ)) • L ^ (k + l - 2) := by
        rw [hcombine]
    _ = ((2 * ((k : ℤ) - l) : ℚ) * 2) • (L ^ (k + l - 1) * M) -
          ((2 * ((k : ℤ) - l) : ℚ) * ((k + l - 1 : ℕ) : ℚ)) • L ^ (k + l - 2) := by
        rw [neg_mul, neg_smul, ← sub_eq_add_neg]

/-- For any purely negative operator `Q` (`posPart Q = 0`), `posPart (Q^* ∂ + ∂ Q) = 0`. -/
theorem bkp_posPart_add_del_eq_zero_of_posPart_eq_zero {Q : D.PseudoDiffOperator}
    (hQ : posPart Q = 0) :
    posPart (formalAdjoint Q * del D + del D * Q) = 0 := by
  have hQb : ∀ i : ℤ, (-1 : ℤ) < i → Q.coeff i = 0 := fun i hi =>
    (posPart_eq_zero_iff Q).mp hQ i (by omega)
  have hQadj_pos : posPart (formalAdjoint Q) = 0 := by
    rw [← formalAdjoint_posPart, hQ, formalAdjoint_zero]
  have hQadj_b : ∀ i : ℤ, (-1 : ℤ) < i → (formalAdjoint Q).coeff i = 0 := fun i hi =>
    (posPart_eq_zero_iff (formalAdjoint Q)).mp hQadj_pos i (by omega)
  have hdel_b : ∀ i : ℤ, (1 : ℤ) < i → (del D).coeff i = 0 := fun i hi => by
    rw [coeff_del, ite_eq_right (by omega)]
  have hc1 : (formalAdjoint Q * del D).coeff 0 = (formalAdjoint Q).coeff (-1) := by
    rw [coeff_mul_eq hQadj_b hdel_b 0]
    have hr : ((-1 : ℤ) + 1 - 0 + 1).toNat = 1 := by decide
    rw [hr, Finset.range_one, Finset.sum_singleton]
    simp only [genBinom_zero, iterDeriv_zero, one_smul]
    rw [Finset.sum_eq_single (-1)]
    · simp [coeff_del]
    · intro i hmem hi
      exfalso
      rw [Finset.mem_Icc] at hmem
      omega
    · intro hnot; exact absurd (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hnot
  have hc2 : (del D * Q).coeff 0 = Q.coeff (-1) := by
    rw [coeff_mul_eq hdel_b hQb 0]
    have hr : ((1 : ℤ) + (-1) - 0 + 1).toNat = 1 := by decide
    rw [hr, Finset.range_one, Finset.sum_singleton]
    simp only [genBinom_zero, iterDeriv_zero, one_smul]
    rw [Finset.sum_eq_single 1]
    · simp [coeff_del]
    · intro i _ hi; simp [coeff_del, hi]
    · intro hnot; exact absurd (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hnot
  have hQadj_neg1 : (formalAdjoint Q).coeff (-1) = -Q.coeff (-1) := by
    rw [coeff_formalAdjoint_eq hQb (-1)]
    have hr : ((-1 : ℤ) - (-1) + 1).toNat = 1 := by decide
    rw [hr, Finset.range_one, Finset.sum_singleton]
    simp only [Nat.cast_zero, add_zero, genBinom_zero, mul_one, iterDeriv_zero]
    rw [show (-1 : ℚ) ^ (-1 : ℤ) = -1 by norm_num, neg_smul, one_smul]
  rw [posPart_eq_zero_iff]
  intro i hi
  rw [coeff_add]
  rcases eq_or_lt_of_le hi with rfl | hpos
  · rw [hc1, hc2, hQadj_neg1, neg_add_cancel]
  · rw [coeff_mul_eq_zero_of_gt hQadj_b hdel_b (by omega),
      coeff_mul_eq_zero_of_gt hdel_b hQb (by omega), add_zero]

/-- If `P^* ∂ = -∂ P`, then the differential part preserves BKP reduction: `P_+^* ∂ = -∂ P_+`. -/
theorem bkp_posPart_formalAdjoint {P : D.PseudoDiffOperator}
    (hP : formalAdjoint P * del D = -del D * P) :
    formalAdjoint (posPart P) * del D = -del D * posPart P := by
  let Z := formalAdjoint (posPart P) * del D + del D * posPart P
  have hP_sum : formalAdjoint P * del D + del D * P = 0 := by
    rw [hP, neg_mul, neg_add_cancel]
  have hsplit : Z + (formalAdjoint (negPart P) * del D + del D * negPart P) = 0 := by
    have h1 : P = posPart P + negPart P :=
      (Derivation.PseudoDiffOperator.posPart_add_negPart P).symm
    calc
      Z + (formalAdjoint (negPart P) * del D + del D * negPart P)
        = formalAdjoint (posPart P + negPart P) * del D + del D * (posPart P + negPart P) := by
          rw [formalAdjoint_add, add_mul, mul_add]; dsimp only [Z]; abel
      _ = formalAdjoint P * del D + del D * P := by rw [← h1]
      _ = 0 := hP_sum
  have hZ_pos : posPart Z = 0 := by
    have hp := congrArg Derivation.PseudoDiffOperator.posPart hsplit
    rw [posPart_add, bkp_posPart_add_del_eq_zero_of_posPart_eq_zero (posPart_negPart P),
      add_zero, Derivation.PseudoDiffOperator.posPart_zero] at hp
    exact hp
  have hZ_neg : negPart Z = 0 := by
    have hPpos_adj : negPart (formalAdjoint (posPart P)) = 0 := by
      rw [← formalAdjoint_negPart, negPart_posPart, formalAdjoint_zero]
    dsimp only [Z]
    rw [negPart_add, negPart_mul_of_negPart_eq_zero hPpos_adj negPart_del,
      negPart_mul_of_negPart_eq_zero negPart_del (negPart_posPart P), add_zero]
  have hZ0 : Z = 0 := by
    rw [← Derivation.PseudoDiffOperator.posPart_add_negPart Z, hZ_pos, hZ_neg, add_zero]
  calc
    formalAdjoint (posPart P) * del D = -(del D * posPart P) := eq_neg_of_add_eq_zero_left hZ0
    _ = -del D * posPart P := by rw [neg_mul]

/-- If `P^* ∂ = -∂ P`, then the negative part preserves BKP reduction: `P_-^* ∂ = -∂ P_-`. -/
theorem bkp_negPart_formalAdjoint {P : D.PseudoDiffOperator}
    (hP : formalAdjoint P * del D = -del D * P) :
    formalAdjoint (negPart P) * del D = -del D * negPart P := by
  have hpos := bkp_posPart_formalAdjoint hP
  have h1 : P = posPart P + negPart P :=
    (Derivation.PseudoDiffOperator.posPart_add_negPart P).symm
  have hsplit : (formalAdjoint (posPart P) * del D + formalAdjoint (negPart P) * del D) =
      (-del D * posPart P) + (-del D * negPart P) := by
    calc
      formalAdjoint (posPart P) * del D + formalAdjoint (negPart P) * del D
        = formalAdjoint P * del D := by rw [← add_mul, ← formalAdjoint_add, ← h1]
      _ = -(del D * P) := by rw [hP, neg_mul]
      _ = -del D * (posPart P + negPart P) := by rw [← h1, neg_mul]
      _ = (-del D * posPart P) + (-del D * negPart P) := by rw [mul_add]
  rw [hpos] at hsplit
  exact add_left_cancel hsplit

/-- Powers of a BKP Lax operator (`L^* ∂ = -∂ L`) satisfy `(L^n)^* ∂ = (-1)^n ∂ L^n`. -/
theorem bkp_pow_formalAdjoint {L : D.PseudoDiffOperator}
    (hL : formalAdjoint L * del D = -del D * L) (n : ℕ) :
    formalAdjoint (L ^ n) * del D = (-1 : ℚ) ^ n • (del D * L ^ n) := by
  induction n with
  | zero => simp [formalAdjoint_one]
  | succ n ih =>
    rw [pow_succ, formalAdjoint_mul, mul_assoc, ih, Algebra.mul_smul_comm, ← mul_assoc, hL]
    calc
      (-1 : ℚ) ^ n • (-del D * L * L ^ n)
        = (-1 : ℚ) ^ n • (-(del D * (L ^ n * L))) := by
          rw [mul_assoc, neg_mul, (Commute.self_pow L n).eq]
      _ = (-1 : ℚ) ^ (n + 1) • (del D * (L ^ n * L)) := by
          rw [smul_neg, pow_succ, mul_neg_one, neg_smul]

/-- Additional symmetry generator `A_{m,l} = M^m L^l - (-1)^l L^{l-1} M^m L` of the BKP
hierarchy. -/
@[expose] noncomputable def bkpGenerator (L M : D.PseudoDiffOperator) (m l : ℕ) :
    D.PseudoDiffOperator :=
  M ^ m * L ^ l - (-1 : ℚ) ^ l • (L ^ (l - 1) * M ^ m * L)

/-- Unfolding lemma for `bkpGenerator`. -/
theorem bkpGenerator_def (L M : D.PseudoDiffOperator) (m l : ℕ) :
    bkpGenerator L M m l = M ^ m * L ^ l - (-1 : ℚ) ^ l • (L ^ (l - 1) * M ^ m * L) := rfl

/-- Under the BKP reductions `L^* = -∂ L ∂⁻¹` and `M^* = ∂ L⁻¹ M L ∂⁻¹`, the generator
`A_{m,l}` satisfies `A_{m,l}^* = -∂ A_{m,l} ∂⁻¹` for `l ≥ 1`. -/
theorem bkpGenerator_formalAdjoint {L L_inv M : D.PseudoDiffOperator}
    (hLL1 : L * L_inv = 1) (hLL2 : L_inv * L = 1)
    (hL : formalAdjoint L = -del D * L * delInv D)
    (hM : formalAdjoint M = del D * L_inv * M * L * delInv D)
    (m : ℕ) {l : ℕ} (hl : 1 ≤ l) :
    formalAdjoint (bkpGenerator L M m l) = -del D * bkpGenerator L M m l * delInv D := by
  have hLpow : ∀ n : ℕ, formalAdjoint (L ^ n) = (-1 : ℚ) ^ n • (del D * L ^ n * delInv D) := by
    intro n
    induction n with
    | zero => simp [formalAdjoint_one]
    | succ n ih =>
      rw [pow_succ, formalAdjoint_mul, ih, hL, pow_succ]
      have hprod : (-del D * L * delInv D) * (del D * L ^ n * delInv D) =
          -(del D * (L ^ n * L) * delInv D) := by
        calc
          (-del D * L * delInv D) * (del D * L ^ n * delInv D)
            = -(del D * (L * (delInv D * del D) * L ^ n) * delInv D) := by
              simp only [neg_mul, mul_assoc]
          _ = -(del D * (L ^ n * L) * delInv D) := by
              rw [delInv_mul_del, mul_one, (Commute.self_pow L n).eq]
      rw [Algebra.mul_smul_comm, hprod, mul_neg_one, neg_smul, smul_neg]
  have hMpow : formalAdjoint (M ^ m) = del D * L_inv * M ^ m * L * delInv D := by
    induction m with
    | zero =>
      simp only [pow_zero, formalAdjoint_one, mul_one]
      calc
        (1 : D.PseudoDiffOperator) = del D * (L_inv * L) * delInv D := by
          rw [hLL2, mul_one, del_mul_delInv]
        _ = del D * L_inv * L * delInv D := by simp only [mul_assoc]
    | succ m ih =>
      rw [pow_succ, formalAdjoint_mul, ih, hM]
      calc
        (del D * L_inv * M * L * delInv D) * (del D * L_inv * M ^ m * L * delInv D)
          = del D * L_inv * M * (L * (delInv D * del D) * L_inv) * M ^ m * L * delInv D := by
            simp only [mul_assoc]
        _ = del D * L_inv * (M * M ^ m) * L * delInv D := by
            rw [delInv_mul_del, mul_one, hLL1, mul_one]
            simp only [mul_assoc]
        _ = del D * L_inv * M ^ (m + 1) * L * delInv D := by
            rw [(Commute.self_pow M m).eq, ← pow_succ]
  have hLl : L ^ (l - 1) * L = L ^ l := by
    rw [← pow_succ, Nat.sub_add_cancel hl]
  have hcomm_inv : L ^ l * L_inv = L ^ (l - 1) := by
    calc
      L ^ l * L_inv = (L ^ (l - 1) * L) * L_inv := by rw [hLl]
      _ = L ^ (l - 1) * (L * L_inv) := by rw [mul_assoc]
      _ = L ^ (l - 1) := by rw [hLL1, mul_one]
  have hterm1 : formalAdjoint (M ^ m * L ^ l) =
      (-1 : ℚ) ^ l • (del D * (L ^ (l - 1) * M ^ m * L) * delInv D) := by
    rw [formalAdjoint_mul, hLpow l, hMpow, Algebra.smul_mul_assoc]
    congr 1
    calc
      (del D * L ^ l * delInv D) * (del D * L_inv * M ^ m * L * delInv D)
        = del D * (L ^ l * (delInv D * del D) * L_inv) * M ^ m * L * delInv D := by
          simp only [mul_assoc]
      _ = del D * (L ^ (l - 1) * M ^ m * L) * delInv D := by
          rw [delInv_mul_del, mul_one, hcomm_inv]; simp only [mul_assoc]
  have hterm2 : formalAdjoint (L ^ (l - 1) * M ^ m * L) =
      (-1 : ℚ) ^ l • (del D * (M ^ m * L ^ l) * delInv D) := by
    rw [formalAdjoint_mul, formalAdjoint_mul, hL, hMpow, hLpow (l - 1)]
    have hpow_sgn : -((-1 : ℚ) ^ (l - 1)) = (-1 : ℚ) ^ l := by
      have : (-1 : ℚ) ^ l = (-1 : ℚ) ^ (l - 1 + 1) := by congr 1; omega
      rw [this, pow_succ]
      ring
    have hcore : (-del D * L * delInv D) *
        ((del D * L_inv * M ^ m * L * delInv D) * (del D * L ^ (l - 1) * delInv D)) =
        -(del D * (M ^ m * L ^ l) * delInv D) := by
      calc
        (-del D * L * delInv D) *
            ((del D * L_inv * M ^ m * L * delInv D) * (del D * L ^ (l - 1) * delInv D))
          = -(del D * (L * (delInv D * del D) * L_inv) * M ^ m *
              (L * (delInv D * del D) * L ^ (l - 1)) * delInv D) := by
            simp only [neg_mul, mul_assoc]
        _ = -(del D * (M ^ m * L ^ l) * delInv D) := by
            rw [delInv_mul_del, mul_one, hLL1, mul_one, (Commute.self_pow L (l - 1)).eq, hLl]
            simp only [mul_assoc]
    rw [Algebra.mul_smul_comm, Algebra.mul_smul_comm, hcore, smul_neg, ← neg_smul, hpow_sgn]
  unfold bkpGenerator
  rw [formalAdjoint_sub, formalAdjoint_smul, hterm1, hterm2]
  have h1 : (-1 : ℚ) ^ l • ((-1 : ℚ) ^ l • (del D * (M ^ m * L ^ l) * delInv D)) =
      del D * (M ^ m * L ^ l) * delInv D := by
    rw [smul_smul, ← pow_add, ← two_mul, Even.neg_one_pow (even_two_mul l), one_smul]
  rw [h1]
  simp only [neg_mul, mul_sub, sub_mul, Algebra.mul_smul_comm,
    Algebra.smul_mul_assoc, mul_assoc]
  module

/-- Equivalence between `P^* = -∂ P ∂⁻¹` and `P^* ∂ = -∂ P`. -/
theorem bkp_formalAdjoint_eq_iff (P : D.PseudoDiffOperator) :
    formalAdjoint P = -del D * P * delInv D ↔ formalAdjoint P * del D = -del D * P := by
  constructor
  · intro h
    rw [h, mul_assoc (-del D * P), delInv_mul_del, mul_one]
  · intro h
    calc
      formalAdjoint P = formalAdjoint P * (del D * delInv D) := by rw [del_mul_delInv, mul_one]
      _ = (formalAdjoint P * del D) * delInv D := by rw [mul_assoc]
      _ = -del D * P * delInv D := by rw [h]

/-- Under the BKP reductions `L^* ∂ = -∂ L` and `M^* = ∂ L⁻¹ M L ∂⁻¹`, the differential part
satisfies `(A_{m,l})_+^* ∂ = -∂ (A_{m,l})_+` for `l ≥ 1`. -/
theorem bkpGenerator_posPart_formalAdjoint {L L_inv M : D.PseudoDiffOperator}
    (hLL1 : L * L_inv = 1) (hLL2 : L_inv * L = 1)
    (hL : formalAdjoint L * del D = -del D * L)
    (hM : formalAdjoint M = del D * L_inv * M * L * delInv D)
    (m : ℕ) {l : ℕ} (hl : 1 ≤ l) :
    formalAdjoint (posPart (bkpGenerator L M m l)) * del D =
      -del D * posPart (bkpGenerator L M m l) := by
  have hL' : formalAdjoint L = -del D * L * delInv D := (bkp_formalAdjoint_eq_iff L).mpr hL
  have hA : formalAdjoint (bkpGenerator L M m l) * del D = -del D * bkpGenerator L M m l :=
    (bkp_formalAdjoint_eq_iff _).mp (bkpGenerator_formalAdjoint hLL1 hLL2 hL' hM m hl)
  exact bkp_posPart_formalAdjoint hA

/-- Under the BKP reductions `L^* ∂ = -∂ L` and `M^* = ∂ L⁻¹ M L ∂⁻¹`, the negative part
satisfies `(A_{m,l})_-^* ∂ = -∂ (A_{m,l})_-` for `l ≥ 1`. -/
theorem bkpGenerator_negPart_formalAdjoint {L L_inv M : D.PseudoDiffOperator}
    (hLL1 : L * L_inv = 1) (hLL2 : L_inv * L = 1)
    (hL : formalAdjoint L * del D = -del D * L)
    (hM : formalAdjoint M = del D * L_inv * M * L * delInv D)
    (m : ℕ) {l : ℕ} (hl : 1 ≤ l) :
    formalAdjoint (negPart (bkpGenerator L M m l)) * del D =
      -del D * negPart (bkpGenerator L M m l) := by
  have hL' : formalAdjoint L = -del D * L * delInv D := (bkp_formalAdjoint_eq_iff L).mpr hL
  have hA : formalAdjoint (bkpGenerator L M m l) * del D = -del D * bkpGenerator L M m l :=
    (bkp_formalAdjoint_eq_iff _).mp (bkpGenerator_formalAdjoint hLL1 hLL2 hL' hM m hl)
  exact bkp_negPart_formalAdjoint hA

/-- Centerless `W^B_{1+∞}` Lie bracket `[A_{1,k}, A_{1,l}] = 2(k - l) A_{1, k+l-1}` for odd
`k, l ≥ 1`. -/
theorem bkpGenerator_one_bracket {L M : D.PseudoDiffOperator}
    (hLM : L * M - M * L = 1) {k l : ℕ} (hk : Odd k) (hl : Odd l) :
    bkpGenerator L M 1 k * bkpGenerator L M 1 l -
        bkpGenerator L M 1 l * bkpGenerator L M 1 k =
      (2 * ((k : ℤ) - l) : ℚ) • bkpGenerator L M 1 (k + l - 1) := by
  have hk_neg : (-1 : ℚ) ^ k = -1 := hk.neg_one_pow
  have hl_neg : (-1 : ℚ) ^ l = -1 := hl.neg_one_pow
  have hkl_odd : Odd (k + l - 1) := by
    obtain ⟨a, rfl⟩ := hk
    obtain ⟨b, rfl⟩ := hl
    refine ⟨a + b, by omega⟩
  have hkl_neg : (-1 : ℚ) ^ (k + l - 1) = -1 := hkl_odd.neg_one_pow
  have hrewrite : ∀ (n : ℕ), 1 ≤ n → (-1 : ℚ) ^ n = -1 →
      bkpGenerator L M 1 n = ckpGenerator L M 1 n - L ^ (n - 1) := by
    intro n hn hn_neg
    unfold bkpGenerator ckpGenerator
    simp only [pow_one, hn_neg, neg_smul, one_smul, sub_neg_eq_add]
    have hLn : L ^ (n - 1) * L = L ^ n := by
      rw [← pow_succ, Nat.sub_add_cancel hn]
    have hML : M * L = L * M - 1 := by
      have : M * L + 1 = L * M := by rw [← hLM]; abel
      exact eq_sub_of_add_eq this
    calc
      M * L ^ n + L ^ (n - 1) * M * L
        = M * L ^ n + L ^ (n - 1) * (M * L) := by rw [mul_assoc]
      _ = M * L ^ n + L ^ (n - 1) * (L * M - 1) := by rw [hML]
      _ = M * L ^ n + (L ^ (n - 1) * L) * M - L ^ (n - 1) := by noncomm_ring
      _ = M * L ^ n + L ^ n * M - L ^ (n - 1) := by rw [hLn]
  have hckp_pow : ∀ (n r : ℕ), (-1 : ℚ) ^ n = -1 →
      ckpGenerator L M 1 n * L ^ r - L ^ r * ckpGenerator L M 1 n =
        -((2 * (r : ℚ)) • L ^ (n + r - 1)) := by
    intro n r hn
    cases r with
    | zero => simp
    | succ r =>
      have hrew : ckpGenerator L M 1 n = (2 : ℚ) • (L ^ n * M) - (n : ℚ) • L ^ (n - 1) := by
        unfold ckpGenerator
        rw [pow_one, hn, neg_smul, one_smul, sub_neg_eq_add]
        have hcomm := lax_pow_comm_orlovShulman hLM n
        have hML : M * L ^ n = L ^ n * M - (n : ℚ) • L ^ (n - 1) := by
          have : M * L ^ n + (n : ℚ) • L ^ (n - 1) = L ^ n * M := by
            rw [← hcomm]; abel
          exact eq_sub_of_add_eq this
        rw [hML, two_smul]
        abel
      rw [hrew]
      have hc_r : L ^ (r + 1) * M - M * L ^ (r + 1) = ((r + 1 : ℕ) : ℚ) • L ^ r :=
        lax_pow_comm_orlovShulman hLM (r + 1)
      have hcomm_L : L ^ (n - 1) * L ^ (r + 1) = L ^ (r + 1) * L ^ (n - 1) := by
        rw [← pow_add, ← pow_add, Nat.add_comm]
      have hcomm_Ln : L ^ n * L ^ (r + 1) = L ^ (r + 1) * L ^ n := by
        rw [← pow_add, ← pow_add, Nat.add_comm]
      have hp : L ^ n * L ^ r = L ^ (n + (r + 1) - 1) := by
        rw [← pow_add]; congr 1
      have hexp : ((2 : ℚ) • (L ^ n * M) - (n : ℚ) • L ^ (n - 1)) * L ^ (r + 1) -
          L ^ (r + 1) * ((2 : ℚ) • (L ^ n * M) - (n : ℚ) • L ^ (n - 1)) =
          -(2 : ℚ) • (L ^ n * (L ^ (r + 1) * M - M * L ^ (r + 1))) +
            (2 : ℚ) • ((L ^ n * L ^ (r + 1) - L ^ (r + 1) * L ^ n) * M) -
            (n : ℚ) • (L ^ (n - 1) * L ^ (r + 1) - L ^ (r + 1) * L ^ (n - 1)) := by
        simp only [two_smul, neg_smul, sub_mul, mul_sub, add_mul, mul_add,
          Algebra.smul_mul_assoc, Algebra.mul_smul_comm, mul_assoc]
        module
      rw [hexp, hc_r, hcomm_Ln, hcomm_L, sub_self, sub_self, zero_mul, smul_zero, smul_zero,
        add_zero, sub_zero, Algebra.mul_smul_comm, hp, smul_smul, ← neg_smul]
      congr 1
      ring
  rw [hrewrite k hk.pos hk_neg, hrewrite l hl.pos hl_neg,
    hrewrite (k + l - 1) hkl_odd.pos hkl_neg]
  have hcomm_L : L ^ (k - 1) * L ^ (l - 1) = L ^ (l - 1) * L ^ (k - 1) := by
    rw [← pow_add, ← pow_add, Nat.add_comm]
  have hp_kl : k + (l - 1) - 1 = k + l - 2 := by
    have := hk.pos; have := hl.pos; omega
  have hp_lk : l + (k - 1) - 1 = k + l - 2 := by
    have := hk.pos; have := hl.pos; omega
  have hp_sub : k + l - 1 - 1 = k + l - 2 := by
    have := hk.pos; have := hl.pos; omega
  have hk_pos : 1 ≤ k := hk.pos
  have hl_pos : 1 ≤ l := hl.pos
  calc
    (ckpGenerator L M 1 k - L ^ (k - 1)) * (ckpGenerator L M 1 l - L ^ (l - 1)) -
        (ckpGenerator L M 1 l - L ^ (l - 1)) * (ckpGenerator L M 1 k - L ^ (k - 1))
      = (ckpGenerator L M 1 k * ckpGenerator L M 1 l -
            ckpGenerator L M 1 l * ckpGenerator L M 1 k) -
          (ckpGenerator L M 1 k * L ^ (l - 1) - L ^ (l - 1) * ckpGenerator L M 1 k) +
          (ckpGenerator L M 1 l * L ^ (k - 1) - L ^ (k - 1) * ckpGenerator L M 1 l) +
          (L ^ (k - 1) * L ^ (l - 1) - L ^ (l - 1) * L ^ (k - 1)) := by
        noncomm_ring
    _ = (2 * ((k : ℤ) - l) : ℚ) • (ckpGenerator L M 1 (k + l - 1) - L ^ (k + l - 1 - 1)) := by
        rw [ckpGenerator_one_bracket hLM hk hl, hckp_pow k (l - 1) hk_neg,
          hckp_pow l (k - 1) hl_neg, hcomm_L, sub_self, add_zero, hp_kl, hp_lk, hp_sub,
          sub_neg_eq_add, ← sub_eq_add_neg, smul_sub]
        have hscalar : (2 * ((l - 1 : ℕ) : ℚ)) • L ^ (k + l - 2) -
            (2 * ((k - 1 : ℕ) : ℚ)) • L ^ (k + l - 2) =
            -((2 * ((k : ℤ) - l) : ℚ) • L ^ (k + l - 2)) := by
          rw [← sub_smul, ← neg_smul]
          congr 1
          rw [Nat.cast_sub hk_pos, Nat.cast_sub hl_pos]
          push_cast
          ring
        calc
          (2 * ((k : ℤ) - l) : ℚ) • ckpGenerator L M 1 (k + l - 1) +
              (2 * ((l - 1 : ℕ) : ℚ)) • L ^ (k + l - 2) -
              (2 * ((k - 1 : ℕ) : ℚ)) • L ^ (k + l - 2)
            = (2 * ((k : ℤ) - l) : ℚ) • ckpGenerator L M 1 (k + l - 1) +
                ((2 * ((l - 1 : ℕ) : ℚ)) • L ^ (k + l - 2) -
                  (2 * ((k - 1 : ℕ) : ℚ)) • L ^ (k + l - 2)) := by abel_nf
          _ = (2 * ((k : ℤ) - l) : ℚ) • ckpGenerator L M 1 (k + l - 1) -
                (2 * ((k : ℤ) - l) : ℚ) • L ^ (k + l - 2) := by
              rw [hscalar, ← sub_eq_add_neg]

end OrlovShulmanAndReductions

section ConstrainedOperators

variable {A : Type u} [CommRing A] [Algebra ℚ A]

/-- Rank-one pseudo-differential operator `f ∂⁻¹ g`. -/
@[expose] noncomputable def rankOneOp (D : Derivation ℚ A A) (f g : A) : D.PseudoDiffOperator :=
  ofCoeff D f * delInv D * ofCoeff D g

/-- Unfolding lemma for `rankOneOp`. -/
theorem rankOneOp_def (D : Derivation ℚ A A) (f g : A) :
    rankOneOp D f g = ofCoeff D f * delInv D * ofCoeff D g := rfl

/-- Constrained KP Lax operator `L = ∂ + ∑_{i=1}^m Φ_i ∂⁻¹ Ψ_i`. -/
@[expose] noncomputable def ckpLax (D : Derivation ℚ A A) {m : ℕ} (Φ Ψ : Fin m → A) :
    D.PseudoDiffOperator :=
  del D + ∑ i : Fin m, rankOneOp D (Φ i) (Ψ i)

/-- Unfolding lemma for `ckpLax`. -/
theorem ckpLax_def (D : Derivation ℚ A A) {m : ℕ} (Φ Ψ : Fin m → A) :
    ckpLax D Φ Ψ = del D + ∑ i : Fin m, rankOneOp D (Φ i) (Ψ i) := rfl

/-- Action of `L = ∂ + ∑_{i=1}^m Φ_i ∂⁻¹ Ψ_i` on `u : A` via an antiderivative `intOp`. -/
@[expose] noncomputable def ckpLaxEval (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    {m : ℕ} (Φ Ψ : Fin m → A) (u : A) : A :=
  D u + ∑ i : Fin m, Φ i * intOp (Ψ i * u)

/-- Unfolding lemma for `ckpLaxEval`. -/
theorem ckpLaxEval_def (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    {m : ℕ} (Φ Ψ : Fin m → A) (u : A) :
    ckpLaxEval D intOp Φ Ψ u = D u + ∑ i : Fin m, Φ i * intOp (Ψ i * u) := rfl

/-- Action of `L^* = -∂ - ∑_{i=1}^m Ψ_i ∂⁻¹ Φ_i` on `v : A` via `intOp`. -/
@[expose] noncomputable def ckpLaxAdjEval (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    {m : ℕ} (Φ Ψ : Fin m → A) (v : A) : A :=
  -D v - ∑ i : Fin m, Ψ i * intOp (Φ i * v)

/-- Unfolding lemma for `ckpLaxAdjEval`. -/
theorem ckpLaxAdjEval_def (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    {m : ℕ} (Φ Ψ : Fin m → A) (v : A) :
    ckpLaxAdjEval D intOp Φ Ψ v = -D v - ∑ i : Fin m, Ψ i * intOp (Φ i * v) := rfl

/-- Iterated cKP Lax action `L^n(u)` with respect to `intOp`. -/
@[expose] noncomputable def ckpLaxIterEval (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    {m : ℕ} (Φ Ψ : Fin m → A) : ℕ → A → A
  | 0, u => u
  | n + 1, u => ckpLaxEval D intOp Φ Ψ (ckpLaxIterEval D intOp Φ Ψ n u)

/-- Base case `L^0(u) = u` for `ckpLaxIterEval`. -/
@[simp] theorem ckpLaxIterEval_zero (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    {m : ℕ} (Φ Ψ : Fin m → A) (u : A) :
    ckpLaxIterEval D intOp Φ Ψ 0 u = u := rfl

/-- Inductive step `L^{n+1}(u) = L(L^n(u))` for `ckpLaxIterEval`. -/
@[simp] theorem ckpLaxIterEval_succ (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    {m : ℕ} (Φ Ψ : Fin m → A) (n : ℕ) (u : A) :
    ckpLaxIterEval D intOp Φ Ψ (n + 1) u =
      ckpLaxEval D intOp Φ Ψ (ckpLaxIterEval D intOp Φ Ψ n u) := rfl

/-- Iterated cKP adjoint Lax action `(L^*)^n(v)` with respect to `intOp`. -/
@[expose] noncomputable def ckpLaxAdjIterEval (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    {m : ℕ} (Φ Ψ : Fin m → A) : ℕ → A → A
  | 0, v => v
  | n + 1, v => ckpLaxAdjEval D intOp Φ Ψ (ckpLaxAdjIterEval D intOp Φ Ψ n v)

/-- Base case `(L^*)^0(v) = v` for `ckpLaxAdjIterEval`. -/
@[simp] theorem ckpLaxAdjIterEval_zero (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    {m : ℕ} (Φ Ψ : Fin m → A) (v : A) :
    ckpLaxAdjIterEval D intOp Φ Ψ 0 v = v := rfl

/-- Inductive step `(L^*)^{n+1}(v) = L^*((L^*)^n(v))` for `ckpLaxAdjIterEval`. -/
@[simp] theorem ckpLaxAdjIterEval_succ (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    {m : ℕ} (Φ Ψ : Fin m → A) (n : ℕ) (v : A) :
    ckpLaxAdjIterEval D intOp Φ Ψ (n + 1) v =
      ckpLaxAdjEval D intOp Φ Ψ (ckpLaxAdjIterEval D intOp Φ Ψ n v) := rfl

/-- Constrained KP symmetry generator `X_{k-1} = ∑_{i=1}^m ∑_{j=0}^{k-2} (j - (k - 2) / 2)
L^{k-2-j}(Φ_i) ∂⁻¹ (L^*)^j(Ψ_i)` for `k ≥ 3` (and `0` for `k < 3`). -/
@[expose] noncomputable def ckpXOperator (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    {m : ℕ} (Φ Ψ : Fin m → A) (k : ℕ) : D.PseudoDiffOperator :=
  if k < 3 then 0
  else
    ∑ i : Fin m, ∑ j ∈ Finset.range (k - 1),
      ((j : ℚ) - ((k - 2 : ℕ) : ℚ) / 2) •
        rankOneOp D (ckpLaxIterEval D intOp Φ Ψ (k - 2 - j) (Φ i))
          (ckpLaxAdjIterEval D intOp Φ Ψ j (Ψ i))

/-- Unfolding lemma for `ckpXOperator`. -/
theorem ckpXOperator_def (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    {m : ℕ} (Φ Ψ : Fin m → A) (k : ℕ) :
    ckpXOperator D intOp Φ Ψ k =
      if k < 3 then 0
      else
        ∑ i : Fin m, ∑ j ∈ Finset.range (k - 1),
          ((j : ℚ) - ((k - 2 : ℕ) : ℚ) / 2) •
            rankOneOp D (ckpLaxIterEval D intOp Φ Ψ (k - 2 - j) (Φ i))
              (ckpLaxAdjIterEval D intOp Φ Ψ j (Ψ i)) := rfl

end ConstrainedOperators

end Papers.arxiv_1007_2701
