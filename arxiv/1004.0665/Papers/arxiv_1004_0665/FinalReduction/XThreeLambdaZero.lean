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


public import Papers.arxiv_1004_0665.FinalReduction.XTwoThree

import Papers.arxiv_1004_0665.Cyclotomic84.Field84
import Papers.arxiv_1004_0665.CyclotomicInteger.Kronecker
import Papers.arxiv_1004_0665.NormalizedTrace.Cassels
import Papers.arxiv_1004_0665.FinalReduction.Certificates
import Papers.arxiv_1004_0665.FinalReduction.CheckLambdaNeZero
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.ZMod.Units
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic.NormNum

/-!
# The final reduction at `p = 5`: the case `X = 3` with `λ = 0`

This file treats Section 8.3 of the paper: `β = γ + α ζ₅ + ᾱ ζ₅⁻¹` with `α, γ ∈ ℤ[ζ₈₄]` nonzero
and `γ` real.

## Main results

* `final_reduction_X3_lam0`: Section 8.3. If `house β < 76 / 33`, then `numRoots β ≤ 2` or `β` is
  one of the four exceptions of Corollary 4.2.12.

## Implementation notes

The proof follows the five subsections of Section 8.3, with fewer enumerations than the paper.

* Section 8.3.1 (`α = γ`): `β = 2 cos (π / 5) * γ`, and `house γ < 3 / 2` forces `γ` to be
  conjugate to `2 cos (2 π d / 84)` for a divisor `d` of `84`; the divisors `d ≤ 12` are excluded
  by a computation and the divisors `d ≥ 14` give `numRoots β ≤ 2`.
* Section 8.3.2 (`numRoots γ ≤ 2`, `numRoots α ≥ 3`, `α` not real): Cassels' identity gives
  `normTrace α < 9 / 4`, so `α = ζ₈₄^r (1 + ζ₇^i + ζ₇^j)` and `case832_house_gt` applies.
* Section 8.3.3 (`numRoots α ≥ 3`, `α` real): the paper enumerates; here two conjugates of `β`
  differ by `√5 σ(α)`, so `√5 * house α ≤ 2 * house β`, which contradicts the lower bound
  `house α > 2.188` for real elements of `ℚ(ζ₈₄)` with `numRoots α ≥ 3`.
* Section 8.3.4 (`numRoots γ ≤ 2`, `numRoots α ≤ 2`): `case834_house_gt`.
* Section 8.3.5 (`numRoots γ ≥ 3`): the paper enumerates; here `γ` is, up to sign, conjugate to
  `(√3 + √7) / 2` or `1 + 2 cos (2 π / 7)`, and the bounds
  `|σ(γ)| + 2 cos (2 π / 5) * |σ(α)| < 76 / 33` and `2 cos (π / 5) * |σ(α)| - |σ(γ)| < 76 / 33`
  for all automorphisms `σ` of `ℚ(ζ₈₄)` force `∏ σ, |σ(α)| < 1`, which is impossible for a
  nonzero algebraic integer.

Before Sections 8.3.2 to 8.3.5 the proof uses Lemma 5.1.1 to reduce to `normTrace β < 23 / 6`
(the alternatives `β² = 4` and `β² = 5` give the two outcomes of the theorem), and applies an
automorphism of `ℚ(ζ₈₄)` to bring `γ` to the form `ζ₈₄^l + ζ₈₄^(-l)` with `l ∣ 84`.
-/

public section

open scoped BigOperators ComplexConjugate Real Polynomial
open Complex Polynomial Finset

namespace Papers.arxiv_1004_0665

attribute [local instance] Complex.isCyclotomicExtension_cyclotomicIntermediateField

/-! ### Section 8.3.1: `α = γ` -/

/-- For `d ∈ {1, 2, 3, 4, 6, 7, 12}` and `γ = ζ₈₄^d + ζ₈₄^(-d)`, the number
`γ (1 + ζ₅ + ζ₅⁴)` has house greater than `76 / 33`. -/
private lemma check831_divs :
    ([1, 2, 3, 4, 6, 7, 12] : List ℕ).all (fun d =>
      let nd := neg84 d
      hasLargeConj420
        [(1, 5 * d % 420), (1, 5 * nd % 420),
         (1, (5 * d + 84) % 420), (1, (5 * nd + 84) % 420),
         (1, (5 * d + 336) % 420), (1, (5 * nd + 336) % 420)]) = true := by decide

/-- Section 8.3.1 for `γ` conjugate to `ζ₈₄^d + ζ₈₄^(-d)` with `d ∈ {14, 21, 28, 42, 84}`: then
`numRoots β ≤ 2`. -/
private lemma final_reduction_X3_lam0_eq_large_div {γ : ℂ} {v : (ZMod 84)ˣ} {k : Fin 84}
    (hγi : IsIntegral ℤ γ) (hγm : γ ∈ Complex.cyclotomicIntermediateField 84) (hγ0 : γ ≠ 0)
    (hγ_ho : house γ < 3 / 2)
    (hk_eq : γ = zeta 84 ^ k.val + star (zeta 84 ^ k.val))
    (hv : (v : ZMod 84).val * k.val % 84 = Nat.gcd k.val 84 % 84)
    {β : ℂ} (hβi : IsIntegral ℤ β) (hβm : β ∈ Complex.cyclotomicIntermediateField 420)
    (hβ' : Complex.cyclotomicRingHom 420 (crtUnit420 1 v) β =
      (zeta 84 ^ (Nat.gcd k.val 84 % 84) + zeta 84 ^ neg84 (Nat.gcd k.val 84 % 84)) *
        (1 + zeta 5 + zeta 5 ^ 4))
    (hd : Nat.gcd k.val 84 = 14 ∨ Nat.gcd k.val 84 = 21 ∨ Nat.gcd k.val 84 = 28 ∨
      Nat.gcd k.val 84 = 42 ∨ Nat.gcd k.val 84 = 84) :
    numRoots β ≤ 2 := by
  have hγ'_form : Complex.cyclotomicRingHom 84 v γ =
      zeta 84 ^ (Nat.gcd k.val 84 % 84) + zeta 84 ^ neg84 (Nat.gcd k.val 84 % 84) := by
    rw [hk_eq, map_add, ← cyclotomicRingHom_comm_star v
      (pow_mem zeta_mem_cyclotomicIntermediateField _), cyclotomicRingHom_zeta_pow,
      zeta_pow_mod, hv, ← zeta_pow_mod, star_zeta84_pow]
  rcases hd with h | h | h | h | h
  · -- d = 14: γ' = 1, β' = 1 + ζ_5 + ζ_5^4 = -(ζ_5^2 + ζ_5^3) has numRoots ≤ 2
    rw [← numRoots_cyclotomicRingHom (by norm_num : 0 < 420) (crtUnit420 1 v) hβi hβm, hβ', h]
    have h14 : zeta 84 ^ (14 % 84) + zeta 84 ^ neg84 (14 % 84) = 1 := by
      have h14' : zeta 84 ^ 14 = zeta 6 := by
        simpa using (zeta_mul_pow_left (a := 14) (b := 6) (by norm_num) (by norm_num))
      have h70 : zeta 84 ^ 70 = zeta 6 ^ 5 := by
        rw [show (70 : ℕ) = 14 * 5 by norm_num, pow_mul, h14']
      have hn14 : neg84 14 = 70 := by decide
      rw [show (14 : ℕ) % 84 = 14 by norm_num, hn14, h14', h70]
      have h3 : zeta 6 ^ 3 = -1 := by
        have := neg_one_eq_zeta_even 3 (by norm_num); simpa using this.symm
      have h2' : zeta 6 ^ 2 = zeta 3 := by
        simpa using (zeta_mul_pow_left (a := 2) (b := 3) (by norm_num) (by norm_num))
      have hz6_ne : zeta 6 + 1 ≠ 0 := by
        intro h0
        have hneg : zeta 6 = -1 := eq_neg_of_add_eq_zero_left h0
        have hsq1 : zeta 3 = 1 := by rw [← h2', hneg]; norm_num
        have hprim3 := isPrimitiveRoot_zeta (N := 3) (by norm_num)
        have hd := (hprim3.pow_eq_one_iff_dvd 1).mp (by simpa using hsq1)
        omega
      have hprod : (zeta 6 + 1) * (zeta 6 + zeta 6 ^ 5 - 1) = 0 := by
        linear_combination (zeta 6 ^ 3 + zeta 6 ^ 2 - 1) * h3
      exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left hz6_ne)
    rw [h14, one_mul]
    have hrew : 1 + zeta 5 + zeta 5 ^ 4 = -(zeta 5 ^ 2) + -(zeta 5 ^ 3) := by
      linear_combination zeta5_sum_zero
    rw [hrew]
    exact numRoots_le_two_of_add (isRootOfUnity_zeta_pow 5 (by norm_num) 2).neg
      (isRootOfUnity_zeta_pow 5 (by norm_num) 3).neg
  · -- d = 21: γ' = 0, impossible
    exfalso
    have hγ' : Complex.cyclotomicRingHom 84 v γ = 0 := by
      rw [hγ'_form, h]
      have hn21 : neg84 21 = 63 := by decide
      rw [show (21 : ℕ) % 84 = 21 by norm_num, hn21]
      calc zeta 84 ^ 21 + zeta 84 ^ 63 = zeta 84 ^ 21 * (1 + zeta 84 ^ 42) := by ring
        _ = 0 := by rw [zeta84_pow_42_eq_neg_one]; ring
    have h0 : γ = 0 := by
      have := congr_arg (Complex.cyclotomicRingHom 84 v⁻¹) hγ'
      rw [map_zero, ← cyclotomicRingHom_mul_apply v⁻¹ v hγm, inv_mul_cancel,
        cyclotomicRingHom_one_apply hγm] at this
      exact this
    exact hγ0 h0
  · -- d = 28: γ' = -1, β' = -(1 + ζ_5 + ζ_5^4) = ζ_5^2 + ζ_5^3 has numRoots ≤ 2
    rw [← numRoots_cyclotomicRingHom (by norm_num : 0 < 420) (crtUnit420 1 v) hβi hβm, hβ', h]
    have h28 : zeta 84 ^ (28 % 84) + zeta 84 ^ neg84 (28 % 84) = -1 := by
      have h28' : zeta 84 ^ 28 = zeta 3 := by
        simpa using (zeta_mul_pow_left (a := 28) (b := 3) (by norm_num) (by norm_num))
      have h56 : zeta 84 ^ 56 = zeta 3 ^ 2 := by
        rw [show (56 : ℕ) = 28 * 2 by norm_num, pow_mul, h28']
      have hn28 : neg84 28 = 56 := by decide
      rw [show (28 : ℕ) % 84 = 28 by norm_num, hn28, h28', h56]
      linear_combination zeta3_sq_add_zeta3_add_one
    rw [h28]
    have hrew : -1 * (1 + zeta 5 + zeta 5 ^ 4) = zeta 5 ^ 2 + zeta 5 ^ 3 := by
      linear_combination -zeta5_sum_zero
    rw [hrew]
    exact numRoots_le_two_of_add (isRootOfUnity_zeta_pow 5 (by norm_num) 2)
      (isRootOfUnity_zeta_pow 5 (by norm_num) 3)
  · -- d = 42: γ' = -2, house γ = 2 ≥ 3/2, contradiction
    exfalso
    have hγ' : Complex.cyclotomicRingHom 84 v γ = -2 := by
      rw [hγ'_form, h]
      have hn42 : neg84 42 = 42 := by decide
      rw [show (42 : ℕ) % 84 = 42 by norm_num, hn42, zeta84_pow_42_eq_neg_one]; ring
    have hho2 : house γ = 2 := by
      rw [← house_cyclotomicRingHom v (hγi.tower_top.isAlgebraic), hγ', house_neg_two]
    linarith
  · -- d = 84: γ' = 2, house γ = 2 ≥ 3/2, contradiction
    exfalso
    have hγ' : Complex.cyclotomicRingHom 84 v γ = 2 := by
      rw [hγ'_form, h]
      have hn0 : neg84 0 = 0 := by decide
      rw [show (84 : ℕ) % 84 = 0 by norm_num, hn0, pow_zero]; ring
    have hho2 : house γ = 2 := by
      rw [← house_cyclotomicRingHom v (hγi.tower_top.isAlgebraic), hγ', house_two]
    linarith

/-- **Section 8.3.1.** If `γ ∈ ℤ[ζ₈₄]` is real and nonzero and `β = γ (1 + ζ₅ + ζ₅⁴)` has
`house β < 76 / 33`, then `numRoots β ≤ 2`. -/
private lemma final_reduction_X3_lam0_eq {γ : ℂ} (hγi : IsIntegral ℤ γ)
    (hγm : γ ∈ Complex.cyclotomicIntermediateField 84) (hγr : star γ = γ) (hγ0 : γ ≠ 0)
    (hhouse : house (γ + γ * zeta 5 + star γ * zeta 5 ^ 4) < 76 / 33) :
    numRoots (γ + γ * zeta 5 + star γ * zeta 5 ^ 4) ≤ 2 := by
  set β := γ + γ * zeta 5 + star γ * zeta 5 ^ 4
  have hβ_eq : β = γ * (1 + zeta 5 + zeta 5 ^ 4) := by dsimp only [β]; rw [hγr]; ring
  have h154 : (1 + zeta 5 + zeta 5 ^ 4 : ℂ) = (((Real.sqrt 5 + 1) / 2 : ℝ) : ℂ) := by
    have hinv : (zeta 5)⁻¹ = zeta 5 ^ 4 := by
      apply inv_eq_of_mul_eq_one_right; rw [← pow_succ', zeta_pow_self]
    have h := zeta_pow_add_inv (N := 5) (by norm_num) 1
    simp only [pow_one, Nat.cast_one, mul_one, hinv, Nat.cast_ofNat, cos_two_pi_div_five] at h
    push_cast at h ⊢; linear_combination h
  have hβm : β ∈ Complex.cyclotomicIntermediateField 420 :=
    add_mem (add_mem (mem_420_of_mem_84 hγm) (mul_mem (mem_420_of_mem_84 hγm) zeta5_mem_420))
      (mul_mem (mem_420_of_mem_84 (star_mem_cyclotomicIntermediateField hγm))
        (pow_mem zeta5_mem_420 4))
  have hho_ge : ((Real.sqrt 5 + 1) / 2) * house γ ≤ house β := by
    rw [house_eq_sup_cyclotomic hγm]
    obtain ⟨v, _, hv⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun v : (ZMod 84)ˣ => ‖Complex.cyclotomicRingHom 84 v γ‖)
    rw [hv]
    have hconj : Complex.cyclotomicRingHom 420 (crtUnit420 1 v) β =
        Complex.cyclotomicRingHom 84 v γ * (((Real.sqrt 5 + 1) / 2 : ℝ) : ℂ) := by
      rw [hβ_eq, map_mul, cHom420_crt_apply_84 1 v hγm, map_add, map_add, map_one,
        cHom420_crt_zeta5, cHom420_crt_zeta5_pow]
      have h1v : ((1 : (ZMod 5)ˣ) : ZMod 5).val = 1 := by decide
      rw [h1v, pow_one, one_mul, h154]
    have hle : ‖Complex.cyclotomicRingHom 420 (crtUnit420 1 v) β‖ ≤ house β := by
      rw [house_eq_sup_cyclotomic hβm]
      exact Finset.le_sup' (fun u : (ZMod 420)ˣ => ‖Complex.cyclotomicRingHom 420 u β‖)
        (Finset.mem_univ _)
    rw [hconj, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity : (0 : ℝ) < (Real.sqrt 5 + 1) / 2)] at hle
    linarith
  have hs5 : (2236 / 1000 : ℝ) < Real.sqrt 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2236 / 1000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hγ_ho : house γ < 3 / 2 := by nlinarith [house_nonneg γ]
  have hγim : γ.im = 0 := by
    have h := congr_arg Complex.im hγr
    simp only [Complex.star_def, Complex.conj_im] at h; linarith
  have hγtr : IsTotallyReal γ := isTotallyReal_of_mem_cyclotomic_of_im_zero hγm hγim
  obtain ⟨ω, hω, hγ_w⟩ := exists_rootOfUnity_add_inv_of_house_le_two hγi hγtr (by linarith)
  have hγ_le2 : numRoots γ ≤ 2 := by
    rw [hγ_w]; exact numRoots_le_two_of_add hω hω.inv
  obtain ⟨k, hk_eq⟩ := exists_symm_zeta84_of_real_numRoots_le_two_mem_84 hγi hγm hγr hγ0 hγ_le2
  obtain ⟨v, hv⟩ := exists_unit_mul_eq_gcd_84 k
  set d := Nat.gcd k.val 84
  have hd_dvd : d ∣ 84 := Nat.gcd_dvd_right k.val 84
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right _ (by norm_num)
  have hγst_i : IsIntegral ℤ (star γ) := hγi.map (starRingEnd ℂ).toIntAlgHom
  have hβi : IsIntegral ℤ β :=
    (hγi.add (hγi.mul (isRootOfUnity_zeta (N := 5) (by norm_num)).isIntegral)).add
      (hγst_i.mul (isRootOfUnity_zeta_pow 5 (by norm_num) 4).isIntegral)
  have hβ' : Complex.cyclotomicRingHom 420 (crtUnit420 1 v) β =
      (zeta 84 ^ (d % 84) + zeta 84 ^ neg84 (d % 84)) * (1 + zeta 5 + zeta 5 ^ 4) := by
    rw [hβ_eq, map_mul, cHom420_crt_apply_84 1 v hγm, map_add, map_add, map_one,
      cHom420_crt_zeta5, cHom420_crt_zeta5_pow]
    have h1v : ((1 : (ZMod 5)ˣ) : ZMod 5).val = 1 := by decide
    rw [h1v, pow_one, one_mul, hk_eq, map_add, ← cyclotomicRingHom_comm_star v
      (pow_mem zeta_mem_cyclotomicIntermediateField _), cyclotomicRingHom_zeta_pow,
      zeta_pow_mod, hv, ← zeta_pow_mod, star_zeta84_pow]
  have hmem_d := divs84_mem hd_dvd hd_pos
  have hho_b' : house (Complex.cyclotomicRingHom 420 (crtUnit420 1 v) β) < 76 / 33 := by
    rw [house_cyclotomicRingHom _ (hβi.tower_top.isAlgebraic)]; exact hhouse
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem_d
  have hkill_d : ∀ d0 ∈ ([1, 2, 3, 4, 6, 7, 12] : List ℕ), d = d0 → False := by
    intro d0 hd0 heq
    have hchk := List.all_eq_true.mp check831_divs d0 hd0
    have hgt := house_gt_of_hasLargeConj420 _ (by simp) hchk
    have hd_lt : d0 < 84 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd0
      rcases hd0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    have heq_b : Complex.cyclotomicRingHom 420 (crtUnit420 1 v) β =
        evalTerms420
          [(1, 5 * d0 % 420), (1, 5 * neg84 d0 % 420),
           (1, (5 * d0 + 84) % 420), (1, (5 * neg84 d0 + 84) % 420),
           (1, (5 * d0 + 336) % 420), (1, (5 * neg84 d0 + 336) % 420)] := by
      rw [hβ', heq, Nat.mod_eq_of_lt hd_lt]
      have hz1 : ∀ a : ℕ, zeta 84 ^ a * zeta 5 = zeta 420 ^ ((5 * a + 84) % 420) := fun a => by
        simpa using zeta84_mul_zeta5_eq a 1
      simp only [evalTerms420_cons, evalTerms420_nil, Int.cast_one, one_mul, add_zero, mul_add,
        add_mul, mul_one, zeta84_mul_zeta5_eq, hz1]
      simp only [zeta84_eq_zeta420]; ring
    rw [heq_b] at hho_b'; linarith
  rcases hmem_d with h | h | h | h | h | h | h | h | h | h | h | h
  · exact False.elim (hkill_d 1 (by simp) h)
  · exact False.elim (hkill_d 2 (by simp) h)
  · exact False.elim (hkill_d 3 (by simp) h)
  · exact False.elim (hkill_d 4 (by simp) h)
  · exact False.elim (hkill_d 6 (by simp) h)
  · exact False.elim (hkill_d 7 (by simp) h)
  · exact False.elim (hkill_d 12 (by simp) h)
  · exact final_reduction_X3_lam0_eq_large_div hγi hγm hγ0 hγ_ho hk_eq hv hβi hβm hβ' (Or.inl h)
  · exact final_reduction_X3_lam0_eq_large_div hγi hγm hγ0 hγ_ho hk_eq hv hβi hβm hβ'
      (Or.inr (Or.inl h))
  · exact final_reduction_X3_lam0_eq_large_div hγi hγm hγ0 hγ_ho hk_eq hv hβi hβm hβ'
      (Or.inr (Or.inr (Or.inl h)))
  · exact final_reduction_X3_lam0_eq_large_div hγi hγm hγ0 hγ_ho hk_eq hv hβi hβm hβ'
      (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact final_reduction_X3_lam0_eq_large_div hγi hγm hγ0 hγ_ho hk_eq hv hβi hβm hβ'
      (Or.inr (Or.inr (Or.inr (Or.inr h))))

/-! ### Section 8.3.5: `numRoots γ ≥ 3` -/

private lemma prod_le_prod_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
          (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg (fun i hi => hf i (Finset.mem_insert_of_mem hi)))
      (le_trans (hf a (Finset.mem_insert_self a s)) (hfg a (Finset.mem_insert_self a s)))

private lemma filter_two_values_card {G : Type*} [Fintype G] (p : G → Prop) [DecidablePred p]
    (f : G → ℝ) (a b : ℝ) {total : ℝ} (hsum : ∑ g : G, f g = total)
    (h1 : ∀ g, p g → f g = a) (h2 : ∀ g, ¬ p g → f g = b) :
    ((Finset.univ.filter p).card : ℝ) * a +
      ((Fintype.card G - (Finset.univ.filter p).card : ℕ) : ℝ) * b = total := by
  have hsp := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset G) p f
  have hcard : (Finset.univ.filter p).card + (Finset.univ.filter (fun g => ¬ p g)).card =
      Fintype.card G := by
    have h1' := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset G) p (fun _ => (1 : ℕ))
    simpa [Finset.sum_const] using h1'
  have hc2 : (Finset.univ.filter (fun g => ¬ p g)).card =
      Fintype.card G - (Finset.univ.filter p).card := by omega
  rw [hsum] at hsp
  rw [Finset.sum_congr rfl (fun g hg => h1 g (Finset.mem_filter.mp hg).right),
    Finset.sum_congr rfl (fun g hg => h2 g (Finset.mem_filter.mp hg).right),
    Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, hc2] at hsp
  exact hsp

private lemma prod_lt_one_of_filter_bounds {G : Type*} [Fintype G] (p : G → Prop) [DecidablePred p]
    (f : G → ℝ) {k : ℕ} (A B : ℝ)
    (hf0 : ∀ g, 0 ≤ f g)
    (hcard : (Finset.univ.filter p).card = k)
    (hA : ∀ g, p g → f g ≤ A) (hB : ∀ g, ¬ p g → f g ≤ B)
    (hA0 : 0 ≤ A)
    (hnum : A ^ k * B ^ (Fintype.card G - k) < 1) :
    ∏ g : G, f g < 1 := by
  have hsp := Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset G) p f
  have hcard2 : (Finset.univ.filter (fun g => ¬ p g)).card = Fintype.card G - k := by
    have h1' := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset G) p (fun _ => (1 : ℕ))
    simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ] at h1'
    rw [hcard] at h1'
    omega
  have hp1 : ∏ g ∈ Finset.univ.filter p, f g ≤ A ^ k := by
    calc ∏ g ∈ Finset.univ.filter p, f g
        ≤ ∏ _g ∈ Finset.univ.filter p, A :=
          prod_le_prod_nonneg _ (fun g _ => hf0 g)
            (fun g hg => hA g (Finset.mem_filter.mp hg).right)
      _ = A ^ k := by rw [Finset.prod_const, hcard]
  have hp2 : ∏ g ∈ Finset.univ.filter (fun g => ¬ p g), f g ≤ B ^ (Fintype.card G - k) := by
    calc ∏ g ∈ Finset.univ.filter (fun g => ¬ p g), f g
        ≤ ∏ _g ∈ Finset.univ.filter (fun g => ¬ p g), B :=
          prod_le_prod_nonneg _ (fun g _ => hf0 g)
            (fun g hg => hB g (Finset.mem_filter.mp hg).right)
      _ = B ^ (Fintype.card G - k) := by rw [Finset.prod_const, hcard2]
  have h2p : 0 ≤ ∏ g ∈ Finset.univ.filter (fun g => ¬ p g), f g :=
    Finset.prod_nonneg (fun g _ => hf0 g)
  have hmul : (∏ g ∈ Finset.univ.filter p, f g) *
      (∏ g ∈ Finset.univ.filter (fun g => ¬ p g), f g) ≤ A ^ k * B ^ (Fintype.card G - k) :=
    mul_le_mul hp1 hp2 h2p (pow_nonneg hA0 k)
  rw [← hsp]; linarith

/-- The product of `|σ(α)|` over the automorphisms `σ` of `ℚ(ζ_n)` is at least `1` for a nonzero
algebraic integer `α ∈ ℚ(ζ_n)`. -/
private lemma prod_cHom_norm_ge_one {n : ℕ} [NeZero n] {α : ℂ} (hαi : IsIntegral ℤ α)
    (hαm : α ∈ Complex.cyclotomicIntermediateField n) (hα0 : α ≠ 0) :
    (1 : ℝ) ≤ ∏ u : (ZMod n)ˣ, ‖Complex.cyclotomicRingHom n u α‖ := by
  classical
  have hfib_card : ∀ z ∈ conjFinset α,
      (Finset.univ.filter (fun u : (ZMod n)ˣ => Complex.cyclotomicRingHom n u α = z)).card =
      (Finset.univ.filter (fun u : (ZMod n)ˣ => Complex.cyclotomicRingHom n u α = α)).card := by
    intro z hz
    rw [← image_cyclotomicRingHom_eq_conjFinset hαm, Finset.mem_image] at hz
    rcases hz with ⟨u0, -, rfl⟩
    refine Finset.card_bij (fun u _ => u0⁻¹ * u) ?_ ?_ ?_
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      rw [cyclotomicRingHom_mul_apply u0⁻¹ u hαm, hu, ← cyclotomicRingHom_mul_apply u0⁻¹ u0 hαm,
        inv_mul_cancel, cyclotomicRingHom_one_apply hαm]
    · intro u1 _ u2 _ h; exact mul_left_cancel h
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      refine ⟨u0 * v, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [cyclotomicRingHom_mul_apply u0 v hαm, hv]
  set k := (Finset.univ.filter (fun u : (ZMod n)ˣ => Complex.cyclotomicRingHom n u α = α)).card
  have hprod : ∏ u : (ZMod n)ˣ, ‖Complex.cyclotomicRingHom n u α‖ =
      (∏ z ∈ conjFinset α, ‖z‖) ^ k := by
    rw [← Finset.prod_fiberwise_of_maps_to (g := fun u : (ZMod n)ˣ =>
        Complex.cyclotomicRingHom n u α) (t := conjFinset α) (fun u _ => by
          rw [← image_cyclotomicRingHom_eq_conjFinset hαm]
          exact Finset.mem_image_of_mem _ (Finset.mem_univ u))]
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl (fun z hz => ?_)
    have hconst : ∀ u ∈ Finset.univ.filter (fun u : (ZMod n)ˣ =>
        Complex.cyclotomicRingHom n u α = z), ‖Complex.cyclotomicRingHom n u α‖ = ‖z‖ := by
      intro u hu; rw [(Finset.mem_filter.mp hu).right]
    rw [Finset.prod_congr rfl hconst, Finset.prod_const, hfib_card z hz]
  rw [hprod]
  exact one_le_pow₀ (prod_conjFinset_norm_ge_one hαi hα0)

private lemma card_fiber_cHom_mul {n : ℕ} [NeZero n] {γ : ℂ}
    (hγm : γ ∈ Complex.cyclotomicIntermediateField n) :
    ∀ z ∈ conjFinset γ,
      (conjFinset γ).card *
        (Finset.univ.filter (fun u : (ZMod n)ˣ => Complex.cyclotomicRingHom n u γ = z)).card =
      Fintype.card (ZMod n)ˣ := by
  classical
  have hfib_eq : ∀ z ∈ conjFinset γ,
      (Finset.univ.filter (fun u : (ZMod n)ˣ => Complex.cyclotomicRingHom n u γ = z)).card =
      (Finset.univ.filter (fun u : (ZMod n)ˣ => Complex.cyclotomicRingHom n u γ = γ)).card := by
    intro z hz
    rw [← image_cyclotomicRingHom_eq_conjFinset hγm, Finset.mem_image] at hz
    rcases hz with ⟨u0, -, rfl⟩
    refine Finset.card_bij (fun u _ => u0⁻¹ * u) ?_ (fun _ _ _ _ h => mul_left_cancel h) ?_
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      rw [cyclotomicRingHom_mul_apply u0⁻¹ u hγm, hu, ← cyclotomicRingHom_mul_apply u0⁻¹ u0 hγm,
        inv_mul_cancel, cyclotomicRingHom_one_apply hγm]
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      refine ⟨u0 * v, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [cyclotomicRingHom_mul_apply u0 v hγm, hv]
  have hsum_card := Finset.card_eq_sum_card_fiberwise (f := fun u : (ZMod n)ˣ =>
      Complex.cyclotomicRingHom n u γ) (s := Finset.univ) (t := conjFinset γ) (fun u _ => by
        rw [← image_cyclotomicRingHom_eq_conjFinset hγm]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ u))
  rw [Finset.card_univ, Finset.sum_congr rfl hfib_eq, Finset.sum_const, smul_eq_mul] at hsum_card
  intro z hz
  rw [hfib_eq z hz, ← hsum_card]

private lemma card_units_84_local : Fintype.card (ZMod 84)ˣ = 24 := by
  rw [ZMod.card_units_eq_totient]
  have h4 : Nat.totient 4 = 2 := by
    have := Nat.totient_prime_pow Nat.prime_two (by norm_num : 0 < 2); norm_num at this; exact this
  have h3 : Nat.totient 3 = 2 := Nat.totient_prime Nat.prime_three
  have h7 : Nat.totient 7 = 6 := Nat.totient_prime (by decide)
  have h12 : Nat.totient 12 = 4 := by
    have := Nat.totient_mul (by norm_num : Nat.Coprime 4 3); rw [h4, h3] at this; exact this
  have h84 : Nat.totient 84 = 24 := by
    have := Nat.totient_mul (by norm_num : Nat.Coprime 12 7); rw [h12, h7] at this; exact this
  exact h84

private lemma irreducible_exc1_poly :
    Irreducible ((Polynomial.X : ℚ[X]) ^ 4 - 5 * Polynomial.X ^ 2 + 1) := by
  set PZ : ℤ[X] := Polynomial.X ^ 4 - 5 * Polynomial.X ^ 2 + 1
  have hPZ_map : PZ.map (Int.castRingHom ℚ) =
      (Polynomial.X : ℚ[X]) ^ 4 - 5 * Polynomial.X ^ 2 + 1 := by simp [PZ]
  rw [← hPZ_map]
  have hPZ_monic : PZ.Monic := by
    have hdeg : PZ.natDegree = 4 := by dsimp only [PZ]; compute_degree!
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg]
    dsimp only [PZ]
    rw [show (5 : ℤ[X]) = Polynomial.C 5 from rfl]
    simp [Polynomial.coeff_X_pow, Polynomial.coeff_one]
  rw [← Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hPZ_monic.isPrimitive]
  have hint_unit : ∀ a b : ℤ, a * b = 1 → a = 1 ∨ a = -1 := fun a b h =>
    Int.isUnit_iff.mp (isUnit_iff_exists_inv.mpr ⟨b, h⟩)
  refine ⟨fun hu => ?_, fun f g hfg => ?_⟩
  · have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    have h4 : PZ.natDegree = 4 := by dsimp only [PZ]; compute_degree!
    omega
  · have h4 : PZ.natDegree = 4 := by dsimp only [PZ]; compute_degree!
    have hf0 : f ≠ 0 := fun h0 => by
      rw [h0, zero_mul] at hfg; have := congr_arg (Polynomial.eval 0) hfg; simp [PZ] at this
    have hg0 : g ≠ 0 := fun h0 => by
      rw [h0, mul_zero] at hfg; have := congr_arg (Polynomial.eval 0) hfg; simp [PZ] at this
    have hdeg_sum : f.natDegree + g.natDegree = 4 := by
      rw [← Polynomial.natDegree_mul hf0 hg0, ← hfg, h4]
    have hlead : f.leadingCoeff * g.leadingCoeff = 1 := by
      rw [← Polynomial.leadingCoeff_mul, ← hfg, hPZ_monic.leadingCoeff]
    have hconst : f.coeff 0 * g.coeff 0 = 1 := by
      have h0 := congr_arg (Polynomial.eval 0) hfg
      have hPZ0 : Polynomial.eval 0 PZ = 1 := by simp [PZ]
      rw [Polynomial.eval_mul, hPZ0, ← Polynomial.coeff_zero_eq_eval_zero,
        ← Polynomial.coeff_zero_eq_eval_zero] at h0
      exact h0.symm
    have hf_lc : f.leadingCoeff = 1 ∨ f.leadingCoeff = -1 := hint_unit _ _ hlead
    have hg_lc : g.leadingCoeff = f.leadingCoeff := by
      rcases hf_lc with h | h <;> rw [h] at hlead <;> linarith
    have hf_c0 : f.coeff 0 = 1 ∨ f.coeff 0 = -1 := hint_unit _ _ hconst
    have hg_c0 : g.coeff 0 = f.coeff 0 := by
      rcases hf_c0 with h | h <;> rw [h] at hconst <;> linarith
    by_cases hfd0 : f.natDegree = 0
    · left; rw [Polynomial.eq_C_of_natDegree_eq_zero hfd0]
      rcases hf_c0 with h0 | h0 <;> simp [h0]
    · by_cases hgd0 : g.natDegree = 0
      · right; rw [Polynomial.eq_C_of_natDegree_eq_zero hgd0]
        rw [hg_c0]; rcases hf_c0 with h0 | h0 <;> simp [h0]
      · exfalso
        have hlin_kill : ∀ p q : ℤ[X], PZ = p * q → p.natDegree = 1 →
            (p.leadingCoeff = 1 ∨ p.leadingCoeff = -1) →
            (p.coeff 0 = 1 ∨ p.coeff 0 = -1) → False := by
          intro p q hpq hp1 hpl hpc0
          have hp_eq :
              p = Polynomial.C p.leadingCoeff * Polynomial.X + Polynomial.C (p.coeff 0) := by
            ext n; rcases n with _ | _ | n
            · simp
            · rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X,
                Polynomial.coeff_C, Polynomial.leadingCoeff, hp1]; simp
            · rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X,
                Polynomial.coeff_C,
                Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < n + 2)]; simp
          have hrt : ∃ r : ℤ, (r = 1 ∨ r = -1) ∧ Polynomial.eval r PZ = 0 := by
            rcases hpl with hl | hl <;> rcases hpc0 with hc0 | hc0
            · refine ⟨-1, Or.inr rfl, ?_⟩; rw [hpq, Polynomial.eval_mul, hp_eq, hl, hc0]; simp
            · refine ⟨1, Or.inl rfl, ?_⟩; rw [hpq, Polynomial.eval_mul, hp_eq, hl, hc0]; simp
            · refine ⟨1, Or.inl rfl, ?_⟩; rw [hpq, Polynomial.eval_mul, hp_eq, hl, hc0]; simp
            · refine ⟨-1, Or.inr rfl, ?_⟩; rw [hpq, Polynomial.eval_mul, hp_eq, hl, hc0]; simp
          obtain ⟨r, hr | hr, h0⟩ := hrt <;> subst hr <;> simp [PZ] at h0
        by_cases hfd1 : f.natDegree = 1
        · exact hlin_kill f g hfg hfd1 hf_lc hf_c0
        · by_cases hgd1 : g.natDegree = 1
          · exact hlin_kill g f (by rw [mul_comm]; exact hfg) hgd1
              (hg_lc ▸ hf_lc) (hg_c0 ▸ hf_c0)
          · have hfd2 : f.natDegree = 2 := by omega
            have hgd2 : g.natDegree = 2 := by omega
            have hquad_eq : ∀ p : ℤ[X], p.natDegree = 2 →
                p = Polynomial.C p.leadingCoeff * Polynomial.X ^ 2 +
                  Polynomial.C (p.coeff 1) * Polynomial.X + Polynomial.C (p.coeff 0) := by
              intro p hp2
              ext n; rcases n with _ | _ | _ | n
              · simp
              · rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C_mul,
                  Polynomial.coeff_X_pow, Polynomial.coeff_C_mul, Polynomial.coeff_X,
                  Polynomial.coeff_C]; simp
              · rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C_mul,
                  Polynomial.coeff_X_pow, Polynomial.coeff_C_mul, Polynomial.coeff_X,
                  Polynomial.coeff_C, Polynomial.leadingCoeff, hp2]; simp
              · rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C_mul,
                  Polynomial.coeff_X_pow, Polynomial.coeff_C_mul, Polynomial.coeff_X,
                  Polynomial.coeff_C,
                  Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < n + 3)]; simp
            have he1 := congr_arg (Polynomial.eval 1) hfg
            have hem1 := congr_arg (Polynomial.eval (-1)) hfg
            have he2 := congr_arg (Polynomial.eval 2) hfg
            rw [hquad_eq f hfd2, hquad_eq g hgd2, hg_lc, hg_c0] at he1 hem1 he2
            simp only [PZ, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
              Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
              Polynomial.eval_one, Polynomial.eval_ofNat] at he1 hem1 he2
            have hnsq7 : f.coeff 1 ^ 2 ≠ 7 := fun h => by
              have hle : f.coeff 1 ≤ 2 ∨ 3 ≤ f.coeff 1 := by omega
              have hge : -2 ≤ f.coeff 1 ∨ f.coeff 1 ≤ -3 := by omega
              rcases hle with h1 | h1 <;> rcases hge with h2 | h2 <;> nlinarith only [h, h1, h2]
            have hnsq3 : f.coeff 1 ^ 2 ≠ 3 := fun h => by
              have hle : f.coeff 1 ≤ 1 ∨ 2 ≤ f.coeff 1 := by omega
              have hge : -1 ≤ f.coeff 1 ∨ f.coeff 1 ≤ -2 := by omega
              rcases hle with h1 | h1 <;> rcases hge with h2 | h2 <;> nlinarith only [h, h1, h2]
            rcases hf_lc with hfl | hfl <;> rcases hf_c0 with hfc | hfc <;>
              simp only [hfl, hfc] at he1 hem1 he2
            · have hg1 : g.coeff 1 = -f.coeff 1 := by linarith only [he1, hem1]
              rw [hg1] at he1; apply hnsq7; linear_combination he1
            · have hg1 : g.coeff 1 = -f.coeff 1 := by linarith only [he1, he2]
              rw [hg1] at he1; apply hnsq3; linear_combination he1
            · have hg1 : g.coeff 1 = -f.coeff 1 := by linarith only [he1, he2]
              rw [hg1] at he1; apply hnsq3; linear_combination he1
            · have hg1 : g.coeff 1 = -f.coeff 1 := by linarith only [he1, hem1]
              rw [hg1] at he1; apply hnsq7; linear_combination he1

private lemma irreducible_exc3_poly :
    Irreducible ((Polynomial.X : ℚ[X]) ^ 3 - 2 * Polynomial.X ^ 2 - Polynomial.X + 1) := by
  set PZ : ℤ[X] := Polynomial.X ^ 3 - 2 * Polynomial.X ^ 2 - Polynomial.X + 1
  have hmap : PZ.map (Int.castRingHom ℚ) =
      (Polynomial.X : ℚ[X]) ^ 3 - 2 * Polynomial.X ^ 2 - Polynomial.X + 1 := by simp [PZ]
  rw [← hmap]
  have hmon' : PZ.Monic := by
    have hdeg : PZ.natDegree = 3 := by dsimp only [PZ]; compute_degree!
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg]
    dsimp only [PZ]
    rw [show (2 : ℤ[X]) = Polynomial.C 2 from rfl]
    simp [Polynomial.coeff_X_pow, Polynomial.coeff_one, Polynomial.coeff_X]
  rw [← Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hmon'.isPrimitive]
  have hint_unit : ∀ a b : ℤ, a * b = 1 → a = 1 ∨ a = -1 := fun a b h =>
    Int.isUnit_iff.mp (isUnit_iff_exists_inv.mpr ⟨b, h⟩)
  refine ⟨fun hu => ?_, fun f g hfg => ?_⟩
  · have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    have h3' : PZ.natDegree = 3 := by dsimp only [PZ]; compute_degree!
    omega
  · have h3' : PZ.natDegree = 3 := by dsimp only [PZ]; compute_degree!
    have hf0 : f ≠ 0 := fun h0 => by
      rw [h0, zero_mul] at hfg; have := congr_arg (Polynomial.eval 0) hfg; simp [PZ] at this
    have hg0 : g ≠ 0 := fun h0 => by
      rw [h0, mul_zero] at hfg; have := congr_arg (Polynomial.eval 0) hfg; simp [PZ] at this
    have hsum : f.natDegree + g.natDegree = 3 := by
      rw [← Polynomial.natDegree_mul hf0 hg0, ← hfg, h3']
    have hlead : f.leadingCoeff * g.leadingCoeff = 1 := by
      rw [← Polynomial.leadingCoeff_mul, ← hfg, hmon'.leadingCoeff]
    have hconst : f.coeff 0 * g.coeff 0 = 1 := by
      have h0 := congr_arg (Polynomial.eval 0) hfg
      have hPZ0 : Polynomial.eval 0 PZ = 1 := by simp [PZ]
      rw [Polynomial.eval_mul, hPZ0, ← Polynomial.coeff_zero_eq_eval_zero,
        ← Polynomial.coeff_zero_eq_eval_zero] at h0
      exact h0.symm
    have hf_lc : f.leadingCoeff = 1 ∨ f.leadingCoeff = -1 := hint_unit _ _ hlead
    have hg_lc : g.leadingCoeff = f.leadingCoeff := by
      rcases hf_lc with h | h <;> rw [h] at hlead <;> linarith
    have hf_c0 : f.coeff 0 = 1 ∨ f.coeff 0 = -1 := hint_unit _ _ hconst
    have hg_c0 : g.coeff 0 = f.coeff 0 := by
      rcases hf_c0 with h | h <;> rw [h] at hconst <;> linarith
    by_cases hfd0 : f.natDegree = 0
    · left; rw [Polynomial.eq_C_of_natDegree_eq_zero hfd0]
      rcases hf_c0 with h0 | h0 <;> simp [h0]
    · by_cases hgd0 : g.natDegree = 0
      · right; rw [Polynomial.eq_C_of_natDegree_eq_zero hgd0]
        rw [hg_c0]; rcases hf_c0 with h0 | h0 <;> simp [h0]
      · exfalso
        have hlin_kill : ∀ p q : ℤ[X], PZ = p * q → p.natDegree = 1 →
            (p.leadingCoeff = 1 ∨ p.leadingCoeff = -1) →
            (p.coeff 0 = 1 ∨ p.coeff 0 = -1) → False := by
          intro p q hpq hp1 hpl hpc0
          have hp_eq :
              p = Polynomial.C p.leadingCoeff * Polynomial.X + Polynomial.C (p.coeff 0) := by
            ext n; rcases n with _ | _ | n
            · simp
            · rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X,
                Polynomial.coeff_C, Polynomial.leadingCoeff, hp1]; simp
            · rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X,
                Polynomial.coeff_C,
                Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < n + 2)]; simp
          have hrt : ∃ r : ℤ, (r = 1 ∨ r = -1) ∧ Polynomial.eval r PZ = 0 := by
            rcases hpl with hl | hl <;> rcases hpc0 with hc0 | hc0
            · refine ⟨-1, Or.inr rfl, ?_⟩; rw [hpq, Polynomial.eval_mul, hp_eq, hl, hc0]; simp
            · refine ⟨1, Or.inl rfl, ?_⟩; rw [hpq, Polynomial.eval_mul, hp_eq, hl, hc0]; simp
            · refine ⟨1, Or.inl rfl, ?_⟩; rw [hpq, Polynomial.eval_mul, hp_eq, hl, hc0]; simp
            · refine ⟨-1, Or.inr rfl, ?_⟩; rw [hpq, Polynomial.eval_mul, hp_eq, hl, hc0]; simp
          obtain ⟨r, hr | hr, h0⟩ := hrt <;> subst hr <;> simp [PZ] at h0
        have hlin : f.natDegree = 1 ∨ g.natDegree = 1 := by omega
        rcases hlin with hfd1 | hgd1
        · exact hlin_kill f g hfg hfd1 hf_lc hf_c0
        · exact hlin_kill g f (by rw [mul_comm]; exact hfg) hgd1 (hg_lc ▸ hf_lc) (hg_c0 ▸ hf_c0)

private lemma sec83_exc1_poly_aeval_zero :
    Polynomial.aeval (exc1 : ℂ) ((Polynomial.X : ℚ[X]) ^ 4 - 5 * Polynomial.X ^ 2 + 1) = 0 := by
  have hr : exc1 ^ 4 - 5 * exc1 ^ 2 + 1 = 0 := by
    rw [exc1_def]
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have h7 : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
    nlinarith
  have hc : (exc1 : ℂ) ^ 4 - 5 * (exc1 : ℂ) ^ 2 + 1 = 0 := by exact_mod_cast hr
  simp only [map_add, map_sub, map_mul, map_pow, Polynomial.aeval_X, map_ofNat, map_one]
  exact hc

/-- If `house (γ + α ζ₅ + ᾱ ζ₅⁴) < 76 / 33` with `γ` totally real, then for every automorphism
`σ` of `ℚ(ζ₈₄)` both `|σ(γ)| + (√5 - 1) / 2 * |σ(α)|` and `(√5 + 1) / 2 * |σ(α)| - |σ(γ)|` are
less than `76 / 33`. -/
private lemma sec83_gamma_ge3_bounds {γ α : ℂ} (hγi : IsIntegral ℤ γ)
    (hγm : γ ∈ Complex.cyclotomicIntermediateField 84) (hγtr : IsTotallyReal γ)
    (hαm : α ∈ Complex.cyclotomicIntermediateField 84)
    (hhouse : house (γ + α * zeta 5 + star α * zeta 5 ^ 4) < 76 / 33) :
    (∀ v : (ZMod 84)ˣ, ‖Complex.cyclotomicRingHom 84 v γ‖ +
        ((Real.sqrt 5 - 1) / 2) * ‖Complex.cyclotomicRingHom 84 v α‖ < 76 / 33) ∧
    (∀ v : (ZMod 84)ˣ, ((Real.sqrt 5 + 1) / 2) * ‖Complex.cyclotomicRingHom 84 v α‖ -
        ‖Complex.cyclotomicRingHom 84 v γ‖ < 76 / 33) := by
  set β := γ + α * zeta 5 + star α * zeta 5 ^ 4
  have hβm : β ∈ Complex.cyclotomicIntermediateField 420 :=
    add_mem (add_mem (mem_420_of_mem_84 hγm) (mul_mem (mem_420_of_mem_84 hαm) zeta5_mem_420))
      (mul_mem (mem_420_of_mem_84 (star_mem_cyclotomicIntermediateField hαm))
        (pow_mem zeta5_mem_420 4))
  have hγci : IsCyclotomicInt γ := isCyclotomicInt_iff.mpr ⟨hγi, 84, by norm_num, hγm⟩
  have hconj_eq : ∀ (k : (ZMod 5)ˣ) (v : (ZMod 84)ˣ),
      Complex.cyclotomicRingHom 420 (crtUnit420 k v) β =
        (((Complex.cyclotomicRingHom 84 v γ).re +
          2 * (Complex.cyclotomicRingHom 84 v α * zeta 5 ^ (k : ZMod 5).val).re : ℝ) : ℂ) := by
    intro k v
    dsimp only [β]
    rw [map_add, map_add, map_mul, map_mul, cHom420_crt_apply_84 k v hγm,
      cHom420_crt_apply_84 k v hαm,
      cHom420_crt_apply_84 k v (star_mem_cyclotomicIntermediateField hαm),
      cHom420_crt_zeta5, cHom420_crt_zeta5_pow, ← cyclotomicRingHom_comm_star v hαm]
    have h4 : zeta 5 ^ ((k : ZMod 5).val * 4) = star (zeta 5 ^ (k : ZMod 5).val) := by
      rw [star_pow, star_zeta]
      have hinv : (zeta 5)⁻¹ = zeta 5 ^ 4 := by
        apply inv_eq_of_mul_eq_one_right; rw [← pow_succ', zeta_pow_self]
      rw [hinv, ← pow_mul, mul_comm]
    have hγv_re : Complex.cyclotomicRingHom 84 v γ =
        (((Complex.cyclotomicRingHom 84 v γ).re : ℝ) : ℂ) := by
      have him : (Complex.cyclotomicRingHom 84 v γ).im = 0 :=
        hγtr.conj_im_eq_zero (cyclotomicRingHom_mem_rootSet v hγci.isAlgebraic)
      exact Complex.ext rfl (by rw [him]; simp)
    rw [h4, ← star_mul', Complex.star_def, add_assoc, Complex.add_conj]
    conv_lhs => arg 1; rw [hγv_re]
    push_cast; ring
  have hgv_norm : ∀ v : (ZMod 84)ˣ,
      ‖Complex.cyclotomicRingHom 84 v γ‖ = |(Complex.cyclotomicRingHom 84 v γ).re| := by
    intro v
    have him : (Complex.cyclotomicRingHom 84 v γ).im = 0 :=
      hγtr.conj_im_eq_zero (cyclotomicRingHom_mem_rootSet v hγci.isAlgebraic)
    have heq : Complex.cyclotomicRingHom 84 v γ =
        (((Complex.cyclotomicRingHom 84 v γ).re : ℝ) : ℂ) := Complex.ext rfl (by rw [him]; simp)
    rw [heq, Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_re]
  have hle_house : ∀ (k : (ZMod 5)ˣ) (v : (ZMod 84)ˣ),
      |(Complex.cyclotomicRingHom 84 v γ).re +
        2 * (Complex.cyclotomicRingHom 84 v α * zeta 5 ^ (k : ZMod 5).val).re| ≤ house β := by
    intro k v
    have hle : ‖Complex.cyclotomicRingHom 420 (crtUnit420 k v) β‖ ≤ house β := by
      rw [house_eq_sup_cyclotomic hβm]
      exact Finset.le_sup' (fun u : (ZMod 420)ˣ => ‖Complex.cyclotomicRingHom 420 u β‖)
        (Finset.mem_univ _)
    rwa [hconj_eq k v, Complex.norm_real, Real.norm_eq_abs] at hle
  have hs5 : (1 : ℝ) < Real.sqrt 5 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  refine ⟨fun v => ?_, fun v => ?_⟩
  · set g := (Complex.cyclotomicRingHom 84 v γ).re
    set a := Complex.cyclotomicRingHom 84 v α
    rw [hgv_norm v]
    have hnn : 0 ≤ ((Real.sqrt 5 - 1) / 2) * ‖a‖ := by positivity
    by_cases hg0 : 0 ≤ g
    · obtain ⟨k, hk⟩ := exists_k_re_mul_zeta5_ge a
      have hle := hle_house k v
      rw [abs_of_nonneg hg0]
      rw [abs_of_nonneg (by linarith)] at hle; linarith
    · push Not at hg0
      obtain ⟨k, hk⟩ := exists_k_re_mul_zeta5_ge (-a)
      have hk' : 2 * (a * zeta 5 ^ (k : ZMod 5).val).re ≤ -(((Real.sqrt 5 - 1) / 2) * ‖a‖) := by
        rw [norm_neg, neg_mul, neg_re] at hk; linarith
      have hle := hle_house k v
      rw [abs_of_neg hg0]
      rw [abs_of_nonpos (by linarith)] at hle; linarith
  · set g := (Complex.cyclotomicRingHom 84 v γ).re
    set a := Complex.cyclotomicRingHom 84 v α
    rw [hgv_norm v]
    obtain ⟨k, hk⟩ := exists_k_abs_re_mul_zeta5_ge a
    have hle := hle_house k v
    have htri := abs_sub_abs_le_abs_add (2 * (a * zeta 5 ^ (k : ZMod 5).val).re) g
    rw [add_comm] at htri; linarith

private lemma sec83_exc1_card_conjFinset_eq_four {γ : ℂ} (hγi : IsIntegral ℤ γ)
    (hγci : IsCyclotomicInt γ)
    (h1 : IsGaloisConjugate γ (exc1 : ℂ) ∨ IsGaloisConjugate (-γ) (exc1 : ℂ)) :
    (conjFinset (exc1 : ℂ)).card = 4 := by
  have he1a : IsAlgebraic ℚ (exc1 : ℂ) := by rcases h1 with hc | hc <;> exact hc.isAlgebraic_right
  rw [card_conjFinset he1a]
  set P : ℚ[X] := Polynomial.X ^ 4 - 5 * Polynomial.X ^ 2 + 1
  have hdvd : minpoly ℚ (exc1 : ℂ) ∣ P := minpoly.dvd ℚ _ sec83_exc1_poly_aeval_zero
  have hPne : P ≠ 0 := fun h0 => by
    have := congr_arg (Polynomial.eval 0) h0; simp [P] at this
  have hPdeg : P.natDegree = 4 := by dsimp only [P]; compute_degree!
  have hdeg_le : (minpoly ℚ (exc1 : ℂ)).natDegree ≤ 4 :=
    (Polynomial.natDegree_le_of_dvd hdvd hPne).trans (le_of_eq hPdeg)
  have hγ_eq_deg : (minpoly ℚ (exc1 : ℂ)).natDegree = (minpoly ℚ γ).natDegree := by
    rcases h1 with hc | hc
    · rw [(isGaloisConjugate_iff.mp hc).right]
    · rw [← (isGaloisConjugate_iff.mp hc).right, ← card_conjFinset hγci.isAlgebraic.neg,
        ← card_conjFinset hγci.isAlgebraic]
      refine Finset.card_bij (fun z _ => -z) ?_ (fun _ _ _ _ h => neg_inj.mp h) ?_
      · intro z hz
        rw [mem_conjFinset_iff hγci.isAlgebraic.neg,
          ← isGaloisConjugate_iff_mem_rootSet hγci.isAlgebraic.neg] at hz
        rw [mem_conjFinset_iff hγci.isAlgebraic,
          ← isGaloisConjugate_iff_mem_rootSet hγci.isAlgebraic]
        simpa using isGaloisConjugate_neg hz
      · intro z hz
        refine ⟨-z, ?_, neg_neg z⟩
        rw [mem_conjFinset_iff hγci.isAlgebraic,
          ← isGaloisConjugate_iff_mem_rootSet hγci.isAlgebraic] at hz
        rw [mem_conjFinset_iff hγci.isAlgebraic.neg,
          ← isGaloisConjugate_iff_mem_rootSet hγci.isAlgebraic.neg]
        exact isGaloisConjugate_neg hz
  have hdvd_γ : minpoly ℚ γ ∣ P := by
    rcases h1 with hc | hc
    · rwa [(isGaloisConjugate_iff.mp hc).right]
    · apply minpoly.dvd ℚ
      have h0 := Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero hdvd
        (by rw [← (isGaloisConjugate_iff.mp hc).right]; exact minpoly.aeval ℚ (-γ))
      simp only [P, map_add, map_sub, map_mul, map_pow, Polynomial.aeval_X, map_ofNat,
        map_one] at h0 ⊢
      linear_combination h0
  have hmin_ge4 : 4 ≤ (minpoly ℚ (exc1 : ℂ)).natDegree := by
    rw [hγ_eq_deg]
    by_contra hlt4; push Not at hlt4
    rcases irreducible_exc1_poly.dvd_iff.mp hdvd_γ with hu | ⟨u, hu⟩
    · have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      have hpos := minpoly.natDegree_pos (A := ℚ) hγi.tower_top
      omega
    · have hu0 : (u : ℚ[X]).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit u.isUnit
      have hdeg : (minpoly ℚ γ).natDegree = P.natDegree := by
        rw [← hu, Polynomial.natDegree_mul hPne u.ne_zero, hu0, add_zero]
      omega
  omega

private lemma sec83_exc1_normTrace_eq_five_halves {γ : ℂ} (hγi : IsIntegral ℤ γ)
    (hγci : IsCyclotomicInt γ)
    (h1 : IsGaloisConjugate γ (exc1 : ℂ) ∨ IsGaloisConjugate (-γ) (exc1 : ℂ)) :
    normTrace γ = 5 / 2 := by
  have he1a : IsAlgebraic ℚ (exc1 : ℂ) := by rcases h1 with hc | hc <;> exact hc.isAlgebraic_right
  have hcard4 := sec83_exc1_card_conjFinset_eq_four hγi hγci h1
  have hnt_eq : normTrace γ = normTrace (exc1 : ℂ) := by
    rcases h1 with hc | hc
    · exact normTrace_eq_of_isGaloisConjugate hc
    · rw [← normTrace_neg hγci]; exact normTrace_eq_of_isGaloisConjugate hc
  rw [hnt_eq, normTrace_of_isAlgebraic he1a, hcard4]
  have hroots : ∀ z ∈ conjFinset (exc1 : ℂ), z ^ 4 - 5 * z ^ 2 + 1 = 0 := by
    intro z hz
    rw [mem_conjFinset_iff he1a, mem_rootSet_of_ne (minpoly.ne_zero he1a.isIntegral)] at hz
    have h0 := Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero
      (minpoly.dvd ℚ _ sec83_exc1_poly_aeval_zero) hz
    simp only [map_add, map_sub, map_mul, map_pow, Polynomial.aeval_X, map_ofNat, map_one] at h0
    exact h0
  set r1 : ℂ := (exc1 : ℂ)
  set r2 : ℂ := -r1
  set r3 : ℂ := (((Real.sqrt 7 - Real.sqrt 3) / 2 : ℝ) : ℂ)
  set r4 : ℂ := -r3
  have h3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h7sq : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have h3p : (0 : ℝ) < Real.sqrt 3 := by positivity
  have h37 : Real.sqrt 3 < Real.sqrt 7 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsub : conjFinset (exc1 : ℂ) ⊆ {r1, r2, r3, r4} := by
    intro z hz
    have hq := hroots z hz
    have h21 : Real.sqrt 3 * Real.sqrt 7 = Real.sqrt 21 := by
      rw [← Real.sqrt_mul (by norm_num)]; norm_num
    have hr1 : r1 ^ 2 = (((5 + Real.sqrt 21) / 2 : ℝ) : ℂ) := by
      dsimp only [r1]; rw [exc1_def]
      exact_mod_cast (by nlinarith : ((Real.sqrt 3 + Real.sqrt 7) / 2) ^ 2 = (5 + Real.sqrt 21) / 2)
    have hr3 : r3 ^ 2 = (((5 - Real.sqrt 21) / 2 : ℝ) : ℂ) := by
      dsimp only [r3]
      exact_mod_cast (by nlinarith : ((Real.sqrt 7 - Real.sqrt 3) / 2) ^ 2 = (5 - Real.sqrt 21) / 2)
    have h21sq : (Real.sqrt 21 : ℂ) ^ 2 = 21 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 21)
    have hfac : (z - r1) * (z - r2) * (z - r3) * (z - r4) = z ^ 4 - 5 * z ^ 2 + 1 := by
      have hprod : r1 ^ 2 * r3 ^ 2 = 1 := by
        rw [hr1, hr3]; push_cast; linear_combination -h21sq / 4
      have hsum : r1 ^ 2 + r3 ^ 2 = 5 := by rw [hr1, hr3]; push_cast; ring
      dsimp only [r2, r4]; linear_combination -z ^ 2 * hsum + hprod
    rw [← hfac] at hq
    simp only [mul_eq_zero, sub_eq_zero] at hq
    simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have hcard_rhs : ({r1, r2, r3, r4} : Finset ℂ).card ≤ 4 :=
    (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
      ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
        ((Finset.card_insert_le _ _).trans (by simp)))))
  have hset_eq : conjFinset (exc1 : ℂ) = {r1, r2, r3, r4} :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hcard4]; exact hcard_rhs)
  have hre_ne : ∀ a b : ℝ, a ≠ b → (a : ℂ) ≠ (b : ℂ) := fun a b h heq =>
    h (by simpa using congr_arg Complex.re heq)
  have hdisj12 : r1 ≠ r2 := by
    dsimp only [r1, r2]; rw [exc1_def, ← Complex.ofReal_neg]; exact hre_ne _ _ (by linarith)
  have hdisj13 : r1 ≠ r3 := by
    dsimp only [r1, r3]; rw [exc1_def]; exact hre_ne _ _ (by linarith)
  have hdisj14 : r1 ≠ r4 := by
    dsimp only [r1, r4, r3]; rw [exc1_def, ← Complex.ofReal_neg]; exact hre_ne _ _ (by linarith)
  have hdisj23 : r2 ≠ r3 := by
    dsimp only [r2, r1, r3]; rw [exc1_def, ← Complex.ofReal_neg]; exact hre_ne _ _ (by linarith)
  have hdisj24 : r2 ≠ r4 := by
    dsimp only [r2, r1, r4, r3]; rw [exc1_def, ← Complex.ofReal_neg, ← Complex.ofReal_neg]
    exact hre_ne _ _ (by linarith)
  have hdisj34 : r3 ≠ r4 := by
    dsimp only [r3, r4]; rw [← Complex.ofReal_neg]; exact hre_ne _ _ (by linarith)
  rw [hset_eq, Finset.sum_insert (by simp [hdisj12, hdisj13, hdisj14]),
    Finset.sum_insert (by simp [hdisj23, hdisj24]),
    Finset.sum_insert (by simp [hdisj34]), Finset.sum_singleton]
  have hn1 : ‖r1‖ ^ 2 = (Real.sqrt 3 + Real.sqrt 7) ^ 2 / 4 := by
    dsimp only [r1]; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, exc1_def]; ring
  have hn2 : ‖r2‖ ^ 2 = (Real.sqrt 3 + Real.sqrt 7) ^ 2 / 4 := by
    dsimp only [r2]; rw [norm_neg, hn1]
  have hn3 : ‖r3‖ ^ 2 = (Real.sqrt 7 - Real.sqrt 3) ^ 2 / 4 := by
    dsimp only [r3]; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]; ring
  have hn4 : ‖r4‖ ^ 2 = (Real.sqrt 7 - Real.sqrt 3) ^ 2 / 4 := by
    dsimp only [r4]; rw [norm_neg, hn3]
  rw [hn1, hn2, hn3, hn4]; nlinarith only [h3sq, h7sq]

/-- Section 8.3.5 for `±γ` conjugate to `(√3 + √7) / 2`. -/
private lemma sec83_gamma_ge3_exc1_false {γ α : ℂ} (hγi : IsIntegral ℤ γ)
    (hγm : γ ∈ Complex.cyclotomicIntermediateField 84) (hγtr : IsTotallyReal γ)
    (hγci : IsCyclotomicInt γ)
    (hbound_plus : ∀ v : (ZMod 84)ˣ, ‖Complex.cyclotomicRingHom 84 v γ‖ +
      ((Real.sqrt 5 - 1) / 2) * ‖Complex.cyclotomicRingHom 84 v α‖ < 76 / 33)
    (hbound_minus : ∀ v : (ZMod 84)ˣ, ((Real.sqrt 5 + 1) / 2) * ‖Complex.cyclotomicRingHom 84 v α‖ -
      ‖Complex.cyclotomicRingHom 84 v γ‖ < 76 / 33)
    (hs5_lo : (2236 / 1000 : ℝ) < Real.sqrt 5)
    (hprod_ge : (1 : ℝ) ≤ ∏ u : (ZMod 84)ˣ, ‖Complex.cyclotomicRingHom 84 u α‖)
    (h1 : IsGaloisConjugate γ (exc1 : ℂ) ∨ IsGaloisConjugate (-γ) (exc1 : ℂ)) : False := by
  have hγ_poly : ∀ v : (ZMod 84)ˣ,
      ‖Complex.cyclotomicRingHom 84 v γ‖ ^ 4 -
      5 * ‖Complex.cyclotomicRingHom 84 v γ‖ ^ 2 + 1 = 0 := by
    intro v
    set P : ℚ[X] := Polynomial.X ^ 4 - 5 * Polynomial.X ^ 2 + 1
    have hγP : Polynomial.aeval γ P = 0 := by
      rcases h1 with hc | hc
      · have hdvd : minpoly ℚ γ ∣ P := by
          rw [(isGaloisConjugate_iff.mp hc).right]; exact minpoly.dvd ℚ _ sec83_exc1_poly_aeval_zero
        exact Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero hdvd (minpoly.aeval ℚ γ)
      · have hdvd : minpoly ℚ (-γ) ∣ P := by
          rw [(isGaloisConjugate_iff.mp hc).right]; exact minpoly.dvd ℚ _ sec83_exc1_poly_aeval_zero
        have h0 := Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero hdvd (minpoly.aeval ℚ (-γ))
        simp only [P, map_add, map_sub, map_mul, map_pow, Polynomial.aeval_X, map_ofNat,
          map_one] at h0 ⊢
        linear_combination h0
    have hvP : Polynomial.aeval (Complex.cyclotomicRingHom 84 v γ) P = 0 := by
      have hdvd := minpoly.dvd ℚ γ hγP
      have hmem_r := cyclotomicRingHom_mem_rootSet v hγci.isAlgebraic
      rw [mem_rootSet_of_ne (minpoly.ne_zero hγi.tower_top)] at hmem_r
      exact Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero hdvd hmem_r
    have him : (Complex.cyclotomicRingHom 84 v γ).im = 0 :=
      hγtr.conj_im_eq_zero (cyclotomicRingHom_mem_rootSet v hγci.isAlgebraic)
    set r := (Complex.cyclotomicRingHom 84 v γ).re
    have heq : Complex.cyclotomicRingHom 84 v γ = (r : ℂ) := Complex.ext rfl (by rw [him]; simp)
    rw [heq] at hvP ⊢
    rw [Complex.norm_real, Real.norm_eq_abs]
    have hrc : (r : ℂ) ^ 4 - 5 * (r : ℂ) ^ 2 + 1 = 0 := by
      simp only [P, map_add, map_sub, map_mul, map_pow, Polynomial.aeval_X, map_ofNat,
        map_one] at hvP
      exact hvP
    have hr : r ^ 4 - 5 * r ^ 2 + 1 = 0 := by exact_mod_cast hrc
    rw [show |r| ^ 4 = (|r| ^ 2) ^ 2 by ring, sq_abs]; linear_combination hr
  have hdich : ∀ v : (ZMod 84)ˣ,
      (2188 / 1000 : ℝ) < ‖Complex.cyclotomicRingHom 84 v γ‖ ∨
      ‖Complex.cyclotomicRingHom 84 v γ‖ < 457 / 1000 := by
    intro v
    set t := ‖Complex.cyclotomicRingHom 84 v γ‖
    have ht0 : 0 ≤ t := norm_nonneg _
    have hq' : (t ^ 2) ^ 2 - 5 * (t ^ 2) + 1 = 0 := by linear_combination hγ_poly v
    by_cases h1' : 1 ≤ t
    · left; by_contra hle; push Not at hle
      have hs1 : 1 ≤ t ^ 2 := by nlinarith only [h1']
      have hs2 : t ^ 2 ≤ (2188 / 1000 : ℝ) ^ 2 := by nlinarith only [hle, ht0]
      nlinarith only [hq', hs1, hs2]
    · right; push Not at h1'; by_contra hge; push Not at hge
      have hs1 : (457 / 1000 : ℝ) ^ 2 ≤ t ^ 2 := by nlinarith only [hge]
      have hs2 : t ^ 2 < 1 := by nlinarith only [h1', ht0]
      nlinarith only [hq', hs1, hs2]
  have hnt_exc1 := sec83_exc1_normTrace_eq_five_halves hγi hγci h1
  have hsum60 : ∑ v : (ZMod 84)ˣ, ‖Complex.cyclotomicRingHom 84 v γ‖ ^ 2 = 60 := by
    have havg := normTrace_eq_avg_cyclotomic (n := 84) hγm
    rw [hnt_exc1, card_units_84_local] at havg; push_cast at havg; linarith
  let p1 : (ZMod 84)ˣ → Prop := fun v => (2188 / 1000 : ℝ) < ‖Complex.cyclotomicRingHom 84 v γ‖
  have h21 : Real.sqrt 21 ^ 2 = 21 := Real.sq_sqrt (by norm_num)
  have h21p : (458 / 100 : ℝ) < Real.sqrt 21 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 458 / 100)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hS1_card : (Finset.univ.filter p1).card = 12 := by
    have hsplit := filter_two_values_card p1
      (fun v : (ZMod 84)ˣ => ‖Complex.cyclotomicRingHom 84 v γ‖ ^ 2)
      ((5 + Real.sqrt 21) / 2) ((5 - Real.sqrt 21) / 2) hsum60
      (fun v hv => by
        set s := ‖Complex.cyclotomicRingHom 84 v γ‖ ^ 2
        have hs_gt : (2188 / 1000 : ℝ) ^ 2 < s := by
          nlinarith only [hv, norm_nonneg (Complex.cyclotomicRingHom 84 v γ)]
        have hq' : s ^ 2 - 5 * s + 1 = 0 := by linear_combination hγ_poly v
        have hfac : (s - (5 + Real.sqrt 21) / 2) * (s - (5 - Real.sqrt 21) / 2) = 0 := by
          nlinarith only [hq', h21]
        rcases mul_eq_zero.mp hfac with h | h <;> linarith)
      (fun v hv => by
        have hlt : ‖Complex.cyclotomicRingHom 84 v γ‖ < 457 / 1000 := (hdich v).resolve_left hv
        set s := ‖Complex.cyclotomicRingHom 84 v γ‖ ^ 2
        have hs_lt : s < (457 / 1000 : ℝ) ^ 2 := by
          nlinarith only [hlt, norm_nonneg (Complex.cyclotomicRingHom 84 v γ)]
        have hq' : s ^ 2 - 5 * s + 1 = 0 := by linear_combination hγ_poly v
        have hfac : (s - (5 + Real.sqrt 21) / 2) * (s - (5 - Real.sqrt 21) / 2) = 0 := by
          nlinarith only [hq', h21]
        rcases mul_eq_zero.mp hfac with h | h <;> linarith)
    rw [card_units_84_local] at hsplit
    have hle24 : (Finset.univ.filter p1).card ≤ 24 :=
      (Finset.card_le_univ _).trans_eq card_units_84_local
    rw [Nat.cast_sub hle24] at hsplit; push_cast at hsplit
    have h21pos : (0 : ℝ) < Real.sqrt 21 := by positivity
    have hreal : ((Finset.univ.filter p1).card : ℝ) = 12 := by nlinarith only [hsplit, h21pos]
    exact_mod_cast hreal
  have hprod_lt : ∏ v : (ZMod 84)ˣ, ‖Complex.cyclotomicRingHom 84 v α‖ < 1 :=
    prod_lt_one_of_filter_bounds p1
      (fun v : (ZMod 84)ˣ => ‖Complex.cyclotomicRingHom 84 v α‖)
      (187 / 1000 : ℝ) (171 / 100 : ℝ)
      (fun _ => norm_nonneg _) hS1_card
      (fun v hv => by
        have hp := hbound_plus v
        nlinarith only [hp, hv, hs5_lo, norm_nonneg (Complex.cyclotomicRingHom 84 v α)])
      (fun v hv => by
        have hg : ‖Complex.cyclotomicRingHom 84 v γ‖ < 457 / 1000 := (hdich v).resolve_left hv
        have hm := hbound_minus v
        nlinarith only [hm, hg, hs5_lo, norm_nonneg (Complex.cyclotomicRingHom 84 v α)])
      (by norm_num) (by rw [card_units_84_local]; norm_num)
  linarith

private lemma sec83_exc3_unique_large_conj {γ : ℂ} (hγi : IsIntegral ℤ γ)
    (hγtr : IsTotallyReal γ) (hγci : IsCyclotomicInt γ)
    (hmin_e3 : minpoly ℚ (exc3 : ℂ) =
      (Polynomial.X : ℚ[X]) ^ 3 - 2 * Polynomial.X ^ 2 - Polynomial.X + 1)
    (h3 : IsGaloisConjugate γ (exc3 : ℂ) ∨ IsGaloisConjugate (-γ) (exc3 : ℂ)) :
    ∃ z0 ∈ conjFinset γ, (2246 / 1000 : ℝ) < ‖z0‖ ∧
      ∀ z ∈ conjFinset γ, z ≠ z0 → ‖z‖ < 81 / 100 := by
  set P3 : ℚ[X] := Polynomial.X ^ 3 - 2 * Polynomial.X ^ 2 - Polynomial.X + 1
  have hneg_e3_not_root : Polynomial.aeval (-(exc3 : ℂ)) P3 ≠ 0 := by
    intro h0
    simp only [P3, map_add, map_sub, map_mul, map_pow, Polynomial.aeval_X, map_ofNat, map_one] at h0
    have hr : (-exc3) ^ 3 - 2 * (-exc3) ^ 2 - (-exc3) + 1 = 0 := by exact_mod_cast h0
    nlinarith [exc3_cubic, exc3_gt_2246]
  have hnot_both : ¬ ((exc3 : ℂ) ∈ conjFinset γ ∧ -(exc3 : ℂ) ∈ conjFinset γ) := by
    rintro ⟨hp, hm⟩
    rcases h3 with hc | hc
    · apply hneg_e3_not_root
      rw [← hmin_e3, ← (isGaloisConjugate_iff.mp hc).right]
      exact (mem_rootSet_of_ne (minpoly.ne_zero hγi.tower_top)).mp
        ((mem_conjFinset_iff hγci.isAlgebraic).mp hm)
    · apply hneg_e3_not_root
      rw [← hmin_e3, ← (isGaloisConjugate_iff.mp hc).right]
      have h1 := isGaloisConjugate_neg
        ((isGaloisConjugate_iff_mem_rootSet hγci.isAlgebraic).mpr
          ((mem_conjFinset_iff hγci.isAlgebraic).mp hp))
      exact (mem_rootSet_of_ne (minpoly.ne_zero hγi.tower_top.neg)).mp h1.mem_rootSet
  have hex_z0 : (exc3 : ℂ) ∈ conjFinset γ ∨ (-(exc3 : ℂ)) ∈ conjFinset γ := by
    rcases h3 with hc | hc
    · left; exact (mem_conjFinset_iff hγci.isAlgebraic).mpr hc.mem_rootSet
    · right
      have h1 := isGaloisConjugate_neg hc
      rw [neg_neg] at h1
      exact (mem_conjFinset_iff hγci.isAlgebraic).mpr h1.mem_rootSet
  have hroot_dich : ∀ z ∈ conjFinset γ,
      (z = (exc3 : ℂ) ∨ z = -(exc3 : ℂ)) ∨ ‖z‖ < 81 / 100 := by
    intro z hz
    have him : z.im = 0 := hγtr.conj_im_eq_zero ((mem_conjFinset_iff hγci.isAlgebraic).mp hz)
    set r := z.re
    have hz_re : z = (r : ℂ) := Complex.ext rfl (by rw [him]; simp)
    have hP3_r : (r ^ 3 - 2 * r ^ 2 - r + 1 = 0) ∨
        ((-r) ^ 3 - 2 * (-r) ^ 2 - (-r) + 1 = 0) := by
      rcases h3 with hc | hc
      · left
        have h0 : Polynomial.aeval z P3 = 0 := by
          rw [← hmin_e3, ← (isGaloisConjugate_iff.mp hc).right]
          exact (mem_rootSet_of_ne (minpoly.ne_zero hγi.tower_top)).mp
            ((mem_conjFinset_iff hγci.isAlgebraic).mp hz)
        rw [hz_re] at h0
        simp only [P3, map_add, map_sub, map_mul, map_pow, Polynomial.aeval_X, map_ofNat,
          map_one] at h0
        exact_mod_cast h0
      · right
        have hneg_z : -z ∈ (minpoly ℚ (-γ)).rootSet ℂ := by
          rw [← isGaloisConjugate_iff_mem_rootSet hγci.isAlgebraic.neg]
          exact isGaloisConjugate_neg
            ((isGaloisConjugate_iff_mem_rootSet hγci.isAlgebraic).mpr
              ((mem_conjFinset_iff hγci.isAlgebraic).mp hz))
        have h0 : Polynomial.aeval (-z) P3 = 0 := by
          rw [← hmin_e3, ← (isGaloisConjugate_iff.mp hc).right]
          exact (mem_rootSet_of_ne (minpoly.ne_zero hγi.tower_top.neg)).mp hneg_z
        rw [hz_re] at h0
        simp only [P3, map_add, map_sub, map_mul, map_pow, Polynomial.aeval_X, map_ofNat,
          map_one] at h0
        exact_mod_cast h0
    have he3_unique : ∀ t : ℝ, t ^ 3 - 2 * t ^ 2 - t + 1 = 0 →
        (2246 / 1000 : ℝ) < t → t = exc3 := by
      intro t ht hgt
      have hsub : (t - exc3) * (t ^ 2 + (exc3 - 2) * t + (exc3 ^ 2 - 2 * exc3 - 1)) = 0 := by
        linear_combination ht - exc3_cubic
      rcases mul_eq_zero.mp hsub with h0 | hq
      · linarith
      · exfalso; nlinarith [exc3_gt_2246]
    rcases hP3_r with hpr | hpr
    · rcases cubic_exc3_roots_dichotomy hpr with hgt | hlt
      · left; left; rw [hz_re, he3_unique r hpr hgt]
      · right; rw [hz_re, Complex.norm_real, Real.norm_eq_abs]; exact hlt
    · rcases cubic_exc3_roots_dichotomy hpr with hgt | hlt
      · left; right
        have hr : r = -exc3 := by linarith [he3_unique (-r) hpr hgt]
        rw [hz_re, hr]; simp
      · right; rw [hz_re, Complex.norm_real, Real.norm_eq_abs]; simpa [abs_neg] using hlt
  rcases hex_z0 with hz0 | hz0
  · refine ⟨(exc3 : ℂ), hz0, ?_, fun z hz hne => ?_⟩
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [exc3_gt_2246])]
      exact exc3_gt_2246
    · rcases hroot_dich z hz with (rfl | rfl) | hlt
      · exact absurd rfl hne
      · exact absurd ⟨hz0, hz⟩ hnot_both
      · exact hlt
  · refine ⟨-(exc3 : ℂ), hz0, ?_, fun z hz hne => ?_⟩
    · rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [exc3_gt_2246])]
      exact exc3_gt_2246
    · rcases hroot_dich z hz with (rfl | rfl) | hlt
      · exact absurd ⟨hz, hz0⟩ hnot_both
      · exact absurd rfl hne
      · exact hlt

/-- Section 8.3.5 for `±γ` conjugate to `1 + 2 cos (2 π / 7)`. -/
private lemma sec83_gamma_ge3_exc3_false {γ α : ℂ} (hγi : IsIntegral ℤ γ)
    (hγm : γ ∈ Complex.cyclotomicIntermediateField 84) (hγtr : IsTotallyReal γ)
    (hγci : IsCyclotomicInt γ)
    (hbound_plus : ∀ v : (ZMod 84)ˣ, ‖Complex.cyclotomicRingHom 84 v γ‖ +
      ((Real.sqrt 5 - 1) / 2) * ‖Complex.cyclotomicRingHom 84 v α‖ < 76 / 33)
    (hbound_minus : ∀ v : (ZMod 84)ˣ, ((Real.sqrt 5 + 1) / 2) * ‖Complex.cyclotomicRingHom 84 v α‖ -
      ‖Complex.cyclotomicRingHom 84 v γ‖ < 76 / 33)
    (hs5_lo : (2236 / 1000 : ℝ) < Real.sqrt 5)
    (hprod_ge : (1 : ℝ) ≤ ∏ u : (ZMod 84)ˣ, ‖Complex.cyclotomicRingHom 84 u α‖)
    (h3 : IsGaloisConjugate γ (exc3 : ℂ) ∨ IsGaloisConjugate (-γ) (exc3 : ℂ)) : False := by
  set P3 : ℚ[X] := Polynomial.X ^ 3 - 2 * Polynomial.X ^ 2 - Polynomial.X + 1
  have hP3_exc3 : Polynomial.aeval (exc3 : ℂ) P3 = 0 := by
    have hc : (exc3 : ℂ) ^ 3 - 2 * (exc3 : ℂ) ^ 2 - (exc3 : ℂ) + 1 = 0 := by
      exact_mod_cast exc3_cubic
    simp only [P3, map_add, map_sub, map_mul, map_pow, Polynomial.aeval_X, map_ofNat, map_one]
    exact hc
  have hP3_monic : P3.Monic := by
    have hdeg : P3.natDegree = 3 := by dsimp only [P3]; compute_degree!
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg]
    dsimp only [P3]
    rw [show (2 : ℚ[X]) = Polynomial.C 2 from rfl]
    simp [Polynomial.coeff_X_pow, Polynomial.coeff_one, Polynomial.coeff_X]
  have hmin_e3 : minpoly ℚ (exc3 : ℂ) = P3 :=
    (minpoly.eq_of_irreducible_of_monic irreducible_exc3_poly hP3_exc3 hP3_monic).symm
  have hcard_γ : (conjFinset γ).card = 3 := by
    rw [card_conjFinset hγci.isAlgebraic]
    rcases h3 with hc | hc
    · rw [(isGaloisConjugate_iff.mp hc).right, hmin_e3]; dsimp only [P3]; compute_degree!
    · rw [← card_conjFinset hγci.isAlgebraic]
      have hneg_card : (conjFinset (-γ)).card = 3 := by
        rw [card_conjFinset hγci.isAlgebraic.neg, (isGaloisConjugate_iff.mp hc).right, hmin_e3]
        dsimp only [P3]; compute_degree!
      rw [← hneg_card]
      refine Finset.card_bij (fun z _ => -z) ?_ (fun _ _ _ _ h => neg_inj.mp h) ?_
      · intro z hz
        rw [mem_conjFinset_iff hγci.isAlgebraic,
          ← isGaloisConjugate_iff_mem_rootSet hγci.isAlgebraic] at hz
        rw [mem_conjFinset_iff hγci.isAlgebraic.neg,
          ← isGaloisConjugate_iff_mem_rootSet hγci.isAlgebraic.neg]
        exact isGaloisConjugate_neg hz
      · intro z hz
        refine ⟨-z, ?_, neg_neg z⟩
        rw [mem_conjFinset_iff hγci.isAlgebraic.neg,
          ← isGaloisConjugate_iff_mem_rootSet hγci.isAlgebraic.neg] at hz
        rw [mem_conjFinset_iff hγci.isAlgebraic,
          ← isGaloisConjugate_iff_mem_rootSet hγci.isAlgebraic]
        simpa using isGaloisConjugate_neg hz
  have hfib8 : ∀ z ∈ conjFinset γ,
      (Finset.univ.filter
        (fun u : (ZMod 84)ˣ => Complex.cyclotomicRingHom 84 u γ = z)).card = 8 := by
    intro z hz
    have hmul := card_fiber_cHom_mul hγm z hz
    rw [hcard_γ, card_units_84_local] at hmul; omega
  obtain ⟨z0, hz0_mem, hz0_gt, hrest_lt⟩ :=
    sec83_exc3_unique_large_conj hγi hγtr hγci hmin_e3 h3
  have hprod_lt : ∏ v : (ZMod 84)ˣ, ‖Complex.cyclotomicRingHom 84 v α‖ < 1 :=
    prod_lt_one_of_filter_bounds
      (fun v : (ZMod 84)ˣ => Complex.cyclotomicRingHom 84 v γ = z0)
      (fun v : (ZMod 84)ˣ => ‖Complex.cyclotomicRingHom 84 v α‖)
      (93 / 1000 : ℝ) (193 / 100 : ℝ)
      (fun _ => norm_nonneg _) (hfib8 z0 hz0_mem)
      (fun v hv => by
        have hp := hbound_plus v; rw [hv] at hp
        nlinarith only [hp, hz0_gt, hs5_lo, norm_nonneg (Complex.cyclotomicRingHom 84 v α)])
      (fun v hne => by
        have hmem_z : Complex.cyclotomicRingHom 84 v γ ∈ conjFinset γ :=
          (mem_conjFinset_iff hγci.isAlgebraic).mpr
            (cyclotomicRingHom_mem_rootSet v hγci.isAlgebraic)
        have hg := hrest_lt _ hmem_z hne
        have hm := hbound_minus v
        nlinarith only [hm, hg, hs5_lo, norm_nonneg (Complex.cyclotomicRingHom 84 v α)])
      (by norm_num) (by rw [card_units_84_local]; norm_num)
  linarith

/-- **Section 8.3.5.** There are no `α, γ ∈ ℤ[ζ₈₄]` with `γ` real, `numRoots γ ≥ 3`, `α ≠ 0` and
`house (γ + α ζ₅ + ᾱ ζ₅⁴) < 76 / 33`. -/
private lemma final_reduction_X3_lam0_gamma_ge3 {γ α : ℂ} (hγi : IsIntegral ℤ γ)
    (hγm : γ ∈ Complex.cyclotomicIntermediateField 84) (hγr : star γ = γ)
    (hγ3 : 3 ≤ numRoots γ) (hαi : IsIntegral ℤ α)
    (hαm : α ∈ Complex.cyclotomicIntermediateField 84) (hα0 : α ≠ 0)
    (hhouse : house (γ + α * zeta 5 + star α * zeta 5 ^ 4) < 76 / 33) : False := by
  have hγim : γ.im = 0 := by
    have h := congr_arg Complex.im hγr
    simp only [Complex.star_def, Complex.conj_im] at h; linarith
  have hγtr : IsTotallyReal γ := isTotallyReal_of_mem_cyclotomic_of_im_zero hγm hγim
  have hγci : IsCyclotomicInt γ := isCyclotomicInt_iff.mpr ⟨hγi, 84, by norm_num, hγm⟩
  obtain ⟨hbound_plus, hbound_minus⟩ := sec83_gamma_ge3_bounds hγi hγm hγtr hαm hhouse
  have hγ_ho : house γ < 76 / 33 := by
    rw [house_eq_sup_cyclotomic hγm]
    obtain ⟨v, _, hv⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun v : (ZMod 84)ˣ => ‖Complex.cyclotomicRingHom 84 v γ‖)
    rw [hv]
    have hpos : 0 < ((Real.sqrt 5 - 1) / 2) * ‖Complex.cyclotomicRingHom 84 v α‖ := by
      have hs5 : (1 : ℝ) < Real.sqrt 5 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      have hne_v : Complex.cyclotomicRingHom 84 v α ≠ 0 := by
        intro h0; apply hα0
        have := congr_arg (Complex.cyclotomicRingHom 84 v⁻¹) h0
        rw [map_zero, ← cyclotomicRingHom_mul_apply v⁻¹ v hαm, inv_mul_cancel,
          cyclotomicRingHom_one_apply hαm] at this
        exact this
      exact mul_pos (by linarith) (norm_pos_iff.mpr hne_v)
    linarith [hbound_plus v]
  have hs5_lo : (2236 / 1000 : ℝ) < Real.sqrt 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2236 / 1000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hprod_ge := prod_cHom_norm_ge_one hαi hαm hα0
  rcases field84_real_classification_of_house_lt hγci hγtr hγm hγ_ho with hle2 | h1 | h3
  · omega
  · exact sec83_gamma_ge3_exc1_false hγi hγm hγtr hγci hbound_plus hbound_minus hs5_lo hprod_ge h1
  · exact sec83_gamma_ge3_exc3_false hγi hγm hγtr hγci hbound_plus hbound_minus hs5_lo hprod_ge h3

/-! ### Sections 8.3.2 and 8.3.3, and the proof of Section 8.3 -/

/-- **Section 8.3.3.** There are no `α', γ' ∈ ℚ(ζ₈₄)` with `α'` a real algebraic integer,
`numRoots α' ≥ 3` and `house (γ' + α' ζ₅ + α' ζ₅⁴) < 76 / 33`. -/
private lemma final_reduction_X3_lam0_alpha_real_ge3 {γ' α' : ℂ}
    (hγ'm : γ' ∈ Complex.cyclotomicIntermediateField 84)
    (hα'i : IsIntegral ℤ α') (hα'm : α' ∈ Complex.cyclotomicIntermediateField 84)
    (hα3 : 3 ≤ numRoots α') (hαr : star α' = α')
    (hβ'm : γ' + α' * zeta 5 + star α' * zeta 5 ^ 4 ∈ Complex.cyclotomicIntermediateField 420)
    (hho' : house (γ' + α' * zeta 5 + star α' * zeta 5 ^ 4) < 76 / 33) : False := by
  have hα'im : α'.im = 0 := by
    have h := congr_arg Complex.im hαr
    simp only [Complex.star_def, Complex.conj_im] at h; linarith
  have hα'tr : IsTotallyReal α' := isTotallyReal_of_mem_cyclotomic_of_im_zero hα'm hα'im
  have hα'ci : IsCyclotomicInt α' := isCyclotomicInt_iff.mpr ⟨hα'i, 84, by norm_num, hα'm⟩
  have hho_α : (2188 / 1000 : ℝ) < house α' :=
    house_gt_of_three_le_numRoots_84 hα'ci hα'tr hα'm hα3
  set β' := γ' + α' * zeta 5 + star α' * zeta 5 ^ 4
  rw [house_eq_sup_cyclotomic hα'm] at hho_α
  obtain ⟨v, _, hv⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun v : (ZMod 84)ˣ => ‖Complex.cyclotomicRingHom 84 v α'‖)
  rw [hv] at hho_α
  let k2 : (ZMod 5)ˣ := ZMod.unitOfCoprime 2 (by norm_num)
  have hk2 : (k2 : ZMod 5).val = 2 := by rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast]
  have h1v : ((1 : (ZMod 5)ˣ) : ZMod 5).val = 1 := by decide
  have hdiff : Complex.cyclotomicRingHom 420 (crtUnit420 1 v) β' -
      Complex.cyclotomicRingHom 420 (crtUnit420 k2 v) β' =
      Complex.cyclotomicRingHom 84 v α' * ((Real.sqrt 5 : ℝ) : ℂ) := by
    have hβ'r : β' = γ' + α' * (zeta 5 + zeta 5 ^ 4) := by dsimp only [β']; rw [hαr]; ring
    rw [hβ'r, map_add, map_mul, map_add, cHom420_crt_apply_84 1 v hγ'm,
      cHom420_crt_apply_84 1 v hα'm, cHom420_crt_zeta5, cHom420_crt_zeta5_pow, h1v,
      map_add, map_mul, map_add, cHom420_crt_apply_84 k2 v hγ'm,
      cHom420_crt_apply_84 k2 v hα'm, cHom420_crt_zeta5, cHom420_crt_zeta5_pow, hk2]
    have h8 : zeta 5 ^ (2 * 4) = zeta 5 ^ 3 := by rw [zeta_pow_mod 5 8]
    rw [pow_one, one_mul, h8]
    have hs5c : zeta 5 + zeta 5 ^ 4 - (zeta 5 ^ 2 + zeta 5 ^ 3) = ((Real.sqrt 5 : ℝ) : ℂ) := by
      have hinv : (zeta 5)⁻¹ = zeta 5 ^ 4 := by
        apply inv_eq_of_mul_eq_one_right; rw [← pow_succ', zeta_pow_self]
      have h1 := zeta_pow_add_inv (N := 5) (by norm_num) 1
      simp only [pow_one, Nat.cast_one, mul_one, hinv, Nat.cast_ofNat, cos_two_pi_div_five] at h1
      have hsum := zeta5_sum_zero
      push_cast at h1 ⊢; linear_combination 2 * h1 - hsum
    linear_combination Complex.cyclotomicRingHom 84 v α' * hs5c
  have hle1 : ‖Complex.cyclotomicRingHom 420 (crtUnit420 1 v) β'‖ ≤ house β' := by
    rw [house_eq_sup_cyclotomic hβ'm]
    exact Finset.le_sup' (fun u : (ZMod 420)ˣ => ‖Complex.cyclotomicRingHom 420 u β'‖)
      (Finset.mem_univ _)
  have hle2 : ‖Complex.cyclotomicRingHom 420 (crtUnit420 k2 v) β'‖ ≤ house β' := by
    rw [house_eq_sup_cyclotomic hβ'm]
    exact Finset.le_sup' (fun u : (ZMod 420)ˣ => ‖Complex.cyclotomicRingHom 420 u β'‖)
      (Finset.mem_univ _)
  have hnorm_diff : Real.sqrt 5 * ‖Complex.cyclotomicRingHom 84 v α'‖ ≤ 2 * house β' := by
    have htri := norm_sub_le (Complex.cyclotomicRingHom 420 (crtUnit420 1 v) β')
      (Complex.cyclotomicRingHom 420 (crtUnit420 k2 v) β')
    rw [hdiff, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity : (0 : ℝ) < Real.sqrt 5)] at htri
    linarith
  have hs5 : (2236 / 1000 : ℝ) < Real.sqrt 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2236 / 1000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  nlinarith

/-- **Section 8.3.2.** There is no `β = γ' + α' ζ₅ + ᾱ' ζ₅⁴` with `house β < 76 / 33` and
`normTrace β < 23 / 6`, where `γ' = ζ₈₄^l + ζ₈₄^(-l) ≠ 0` with `l ∣ 84`, and `α' ∈ ℤ[ζ₈₄]` is
not real, has `numRoots α' ≥ 3`, and `α' ≠ γ'`. -/
private lemma final_reduction_X3_lam0_alpha_nonreal_ge3 {l : ℕ} {γ' α' : ℂ}
    (hl_dvd : l ∣ 84) (hl_pos : 0 < l)
    (hγ'i : IsIntegral ℤ γ') (hγ'm : γ' ∈ Complex.cyclotomicIntermediateField 84)
    (hγ'r : star γ' = γ') (hγ'0 : γ' ≠ 0)
    (hγ'_eq : γ' = zeta 84 ^ (l % 84) + star (zeta 84 ^ (l % 84)))
    (hα'i : IsIntegral ℤ α') (hα'm : α' ∈ Complex.cyclotomicIntermediateField 84)
    (hα'γ' : α' ≠ γ') (hα3 : 3 ≤ numRoots α') (hαr : star α' ≠ α')
    (hho' : house (γ' + α' * zeta 5 + star α' * zeta 5 ^ 4) < 76 / 33)
    (hM' : normTrace (γ' + α' * zeta 5 + star α' * zeta 5 ^ 4) < 23 / 6) : False := by
  have hcas := cassels_83_normTrace hγ'i hγ'm hγ'r hα'i hα'm
  have hαs_ne : α' - star α' ≠ 0 := sub_ne_zero.mpr (Ne.symm hαr)
  have hα'st_i : IsIntegral ℤ (star α') := hα'i.map (starRingEnd ℂ).toIntAlgHom
  have hM_as : 1 ≤ normTrace (α' - star α') :=
    one_le_normTrace_of_ne_zero (hα'i.sub hα'st_i) hαs_ne
  have hM_pair : (16 / 3 : ℝ) ≤ 2 * normTrace γ' + 2 * normTrace (α' - γ') := by
    have hγ'ci : IsCyclotomicInt γ' := isCyclotomicInt_iff.mpr ⟨hγ'i, 84, by norm_num, hγ'm⟩
    have hαγ'ci : IsCyclotomicInt (α' - γ') :=
      isCyclotomicInt_iff.mpr ⟨hα'i.sub hγ'i, 84, by norm_num, sub_mem hα'm hγ'm⟩
    by_cases hg1 : numRoots γ' ≤ 1
    · have hM_g : 1 ≤ normTrace γ' := one_le_normTrace_of_ne_zero hγ'i hγ'0
      have hαγ_ge2 : 2 ≤ numRoots (α' - γ') := by
        by_contra hlt2; push Not at hlt2
        have hadd := numRoots_add_le hαγ'ci hγ'ci
        rw [sub_add_cancel] at hadd; omega
      have hM_ag := five_thirds_le_normTrace_of_two_le_numRoots_84
        (hα'i.sub hγ'i) (sub_mem hα'm hγ'm) hαγ_ge2
      linarith
    · have hg2 : 2 ≤ numRoots γ' := by omega
      have hM_g := five_thirds_le_normTrace_of_two_le_numRoots_84 hγ'i hγ'm hg2
      have hM_ag := one_le_normTrace_of_ne_zero (hα'i.sub hγ'i) (sub_ne_zero.mpr hα'γ')
      linarith
  have hMα_lt : normTrace α' < 9 / 4 := by linarith
  obtain ⟨r, i, j, hi, hj, hij, hα'_eq, _⟩ := field84_eq_of_normTrace_lt_nine_fourths hα'i hα'm
      hMα_lt hα3
  have hgt := case832_house_gt l r i j hl_dvd hl_pos hi hj hij (hγ'_eq ▸ hγ'0)
    (hγ'_eq ▸ hα'_eq ▸ hα'γ') (hγ'_eq ▸ hα'_eq ▸ hM')
  rw [← hγ'_eq, ← hα'_eq] at hgt; linarith

/-- **Section 8.3 (`X = 3`, `p = 5`, `λ = 0`).** If `α, γ ∈ ℤ[ζ₈₄]` are nonzero with `γ` real,
and `β = γ + α ζ₅ + ᾱ ζ₅⁴` has `house β < 76 / 33`, then `numRoots β ≤ 2` or `β` is, up to sign
and Galois conjugacy, one of the four exceptional numbers of Corollary 4.2.12
(`ConjFourExceptions β`). -/
theorem final_reduction_X3_lam0 {γ α : ℂ} (hγi : IsIntegral ℤ γ)
    (hγm : γ ∈ Complex.cyclotomicIntermediateField 84) (hγr : star γ = γ) (hγ0 : γ ≠ 0)
    (hαi : IsIntegral ℤ α) (hαm : α ∈ Complex.cyclotomicIntermediateField 84) (hα0 : α ≠ 0)
    (hhouse : house (γ + α * zeta 5 + star α * zeta 5 ^ 4) < 76 / 33) :
    let β := γ + α * zeta 5 + star α * zeta 5 ^ 4
    numRoots β ≤ 2 ∨ ConjFourExceptions β := by
  set β := γ + α * zeta 5 + star α * zeta 5 ^ 4
  by_cases hαγ : α = γ
  · subst hαγ; exact Or.inl (final_reduction_X3_lam0_eq hγi hγm hγr hγ0 hhouse)
  have hαst_i : IsIntegral ℤ (star α) := hαi.map (starRingEnd ℂ).toIntAlgHom
  have hβi : IsIntegral ℤ β :=
    (hγi.add (hαi.mul (isRootOfUnity_zeta (N := 5) (by norm_num)).isIntegral)).add
      (hαst_i.mul (isRootOfUnity_zeta_pow 5 (by norm_num) 4).isIntegral)
  have hβm : β ∈ Complex.cyclotomicIntermediateField 420 :=
    add_mem (add_mem (mem_420_of_mem_84 hγm) (mul_mem (mem_420_of_mem_84 hαm) zeta5_mem_420))
      (mul_mem (mem_420_of_mem_84 (star_mem_cyclotomicIntermediateField hαm))
        (pow_mem zeta5_mem_420 4))
  have hβim : β.im = 0 := by
    have h4 : star (zeta 5) = zeta 5 ^ 4 := by
      rw [star_zeta]; apply inv_eq_of_mul_eq_one_right; rw [← pow_succ', zeta_pow_self]
    have hst : star β = β := by
      simp only [β, star_add, star_mul', star_pow, hγr, h4, star_star]
      have h16 : zeta 5 ^ (4 * 4) = zeta 5 := by rw [zeta_pow_mod 5 16]; simp
      rw [← pow_mul, h16]; ring
    have h := congr_arg Complex.im hst
    simp only [Complex.star_def, Complex.conj_im] at h; linarith
  have hβtr : IsTotallyReal β := isTotallyReal_of_mem_cyclotomic_of_im_zero hβm hβim
  have hβci : IsCyclotomicInt β := isCyclotomicInt_iff.mpr ⟨hβi, 420, by norm_num, hβm⟩
  rcases normTrace_lt_of_house_lt hβi hβtr hhouse with h4 | h5 | hM
  · left
    have hpm : β = 2 ∨ β = -2 :=
      sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [h4]; norm_num : β ^ 2 = (2 : ℂ) ^ 2)
    rcases hpm with h | h <;> rw [h]
    · simpa [one_add_one_eq_two] using numRoots_le_two_of_add isRootOfUnity_one isRootOfUnity_one
    · have : (-2 : ℂ) = (-1 : ℂ) + (-1 : ℂ) := by ring
      rw [this]; exact numRoots_le_two_of_add isRootOfUnity_neg_one isRootOfUnity_neg_one
  · right
    rw [conjFourExceptions_iff]; right; left
    have he2 : (exc2 : ℂ) ^ 2 = 5 := by
      rw [exc2_def]; exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (h5.trans he2.symm) with h | h
    · left; rw [h]; exact IsGaloisConjugate.refl (h ▸ hβci.isAlgebraic)
    · right; rw [h, neg_neg]; exact IsGaloisConjugate.refl (by
        have := hβci.isAlgebraic.neg; rwa [h, neg_neg] at this)
  · exfalso
    by_cases hγ3 : 3 ≤ numRoots γ
    · exact final_reduction_X3_lam0_gamma_ge3 hγi hγm hγr hγ3 hαi hαm hα0 hhouse
    have hγ2 : numRoots γ ≤ 2 := by omega
    obtain ⟨k0, hk0⟩ := exists_symm_zeta84_of_real_numRoots_le_two_mem_84 hγi hγm hγr hγ0 hγ2
    obtain ⟨v0, hv0⟩ := exists_unit_mul_eq_gcd_84 k0
    set l := Nat.gcd k0.val 84
    have hl_dvd : l ∣ 84 := Nat.gcd_dvd_right k0.val 84
    have hl_pos : 0 < l := Nat.gcd_pos_of_pos_right _ (by norm_num)
    set γ' := Complex.cyclotomicRingHom 84 v0 γ
    set α' := Complex.cyclotomicRingHom 84 v0 α
    have hγ'_eq : γ' = zeta 84 ^ (l % 84) + star (zeta 84 ^ (l % 84)) := by
      dsimp only [γ']
      rw [hk0, map_add, ← cyclotomicRingHom_comm_star v0
        (pow_mem zeta_mem_cyclotomicIntermediateField _), cyclotomicRingHom_zeta_pow,
        zeta_pow_mod, hv0, ← zeta_pow_mod]
    have hβ'_eq : Complex.cyclotomicRingHom 420 (crtUnit420 1 v0) β =
        γ' + α' * zeta 5 + star α' * zeta 5 ^ 4 := by
      dsimp only [β, γ', α']
      rw [map_add, map_add, map_mul, map_mul, cHom420_crt_apply_84 1 v0 hγm,
        cHom420_crt_apply_84 1 v0 hαm,
        cHom420_crt_apply_84 1 v0 (star_mem_cyclotomicIntermediateField hαm),
        cHom420_crt_zeta5, cHom420_crt_zeta5_pow, ← cyclotomicRingHom_comm_star v0 hαm]
      have h1v : ((1 : (ZMod 5)ˣ) : ZMod 5).val = 1 := by decide
      rw [h1v, pow_one, one_mul]
    have hho' : house (γ' + α' * zeta 5 + star α' * zeta 5 ^ 4) < 76 / 33 := by
      rw [← hβ'_eq, house_cyclotomicRingHom _ hβci.isAlgebraic]; exact hhouse
    have hM' : normTrace (γ' + α' * zeta 5 + star α' * zeta 5 ^ 4) < 23 / 6 := by
      rw [← hβ'_eq, normTrace_cyclotomicRingHom _ hβci.isAlgebraic]; exact hM
    have hγ'i : IsIntegral ℤ γ' := hγi.map (Complex.cyclotomicRingHom 84 v0).toIntAlgHom
    have hγ'm : γ' ∈ Complex.cyclotomicIntermediateField 84 := cyclotomicRingHom_mem v0 hγm
    have hγ'r : star γ' = γ' := by
      dsimp only [γ']; rw [cyclotomicRingHom_comm_star v0 hγm, hγr]
    have hα'i : IsIntegral ℤ α' := hαi.map (Complex.cyclotomicRingHom 84 v0).toIntAlgHom
    have hα'm : α' ∈ Complex.cyclotomicIntermediateField 84 := cyclotomicRingHom_mem v0 hαm
    have hγ'0 : γ' ≠ 0 := by
      intro h0; apply hγ0
      have := congr_arg (Complex.cyclotomicRingHom 84 v0⁻¹) h0
      rw [map_zero, ← cyclotomicRingHom_mul_apply v0⁻¹ v0 hγm, inv_mul_cancel,
        cyclotomicRingHom_one_apply hγm] at this
      exact this
    have hα'0 : α' ≠ 0 := by
      intro h0; apply hα0
      have := congr_arg (Complex.cyclotomicRingHom 84 v0⁻¹) h0
      rw [map_zero, ← cyclotomicRingHom_mul_apply v0⁻¹ v0 hαm, inv_mul_cancel,
        cyclotomicRingHom_one_apply hαm] at this
      exact this
    have hα'γ' : α' ≠ γ' := by
      intro heq; apply hαγ
      have := congr_arg (Complex.cyclotomicRingHom 84 v0⁻¹) heq
      rw [← cyclotomicRingHom_mul_apply v0⁻¹ v0 hαm, ← cyclotomicRingHom_mul_apply v0⁻¹ v0 hγm,
        inv_mul_cancel, cyclotomicRingHom_one_apply hαm, cyclotomicRingHom_one_apply hγm] at this
      exact this
    by_cases hα2 : numRoots α' ≤ 2
    · obtain ⟨i, j, hα'_eq⟩ := exists_two_zeta84_of_numRoots_le_two_mem_84 hα'i hα'm hα'0 hα2
      by_cases hij : i.val ≤ j.val
      · have hgt := case834_house_gt l i j hl_dvd hl_pos hij (hγ'_eq ▸ hγ'0) (hα'_eq ▸ hα'0)
          (hγ'_eq ▸ hα'_eq ▸ hα'γ') (hγ'_eq ▸ hα'_eq ▸ hM')
        rw [← hγ'_eq, ← hα'_eq] at hgt; linarith
      · have hji : j.val ≤ i.val := by omega
        have hα'_eq2 : α' = zeta 84 ^ j.val + zeta 84 ^ i.val := by rw [hα'_eq, add_comm]
        have hgt := case834_house_gt l j i hl_dvd hl_pos hji (hγ'_eq ▸ hγ'0) (hα'_eq2 ▸ hα'0)
          (hγ'_eq ▸ hα'_eq2 ▸ hα'γ') (hγ'_eq ▸ hα'_eq2 ▸ hM')
        rw [← hγ'_eq, ← hα'_eq2] at hgt; linarith
    · have hα3 : 3 ≤ numRoots α' := by omega
      by_cases hαr : star α' = α'
      · exact final_reduction_X3_lam0_alpha_real_ge3 hγ'm hα'i hα'm hα3 hαr
          (hβ'_eq ▸ cyclotomicRingHom_mem (crtUnit420 1 v0) hβm) hho'
      · exact final_reduction_X3_lam0_alpha_nonreal_ge3 hl_dvd hl_pos hγ'i hγ'm hγ'r hγ'0 hγ'_eq
          hα'i hα'm hα'γ' hα3 hαr hho' hM'

end Papers.arxiv_1004_0665
