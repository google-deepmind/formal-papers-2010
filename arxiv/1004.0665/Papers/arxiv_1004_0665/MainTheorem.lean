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

public import Papers.arxiv_1004_0665.NormalizedTrace.ConductorBound
public import Papers.arxiv_1004_0665.FinalReduction.XFour
public import Papers.arxiv_1004_0665.CyclotomicInteger.Kronecker

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.NormNum

/-!
# Real cyclotomic integers of small house

This file proves Theorem 1.0.5, the main arithmetic theorem of the paper. For an algebraic
integer `β`, `house β` is the largest absolute value of a Galois conjugate of `β`. The theorem
says that a real cyclotomic integer `β` with `house β < 76/33` has `house β = 2`, or
`house β = 2 cos(π/n)` for some `n ≥ 2`, or `house β` is one of five explicit numbers in the
interval `(2, 76/33)`.

The theorem is purely arithmetic. It does not involve fusion categories and has no hypothesis
beyond those stated; in particular it does not use `ENOCyclotomic`.

The proof assembles results from the rest of the development:

* if `β` is a sum of at most two roots of unity then `house β ≤ 2`;
* otherwise the conductor bound (Theorem 5.0.13, `conductor_dvd_420_or_isGaloisConjugate`) shows
  that `β ∈ ℚ(ζ_420)`, or `±β` is conjugate to `(1 + √13)/2` or to `(1 + √5)/√2`;
* the final reduction of Section 8 (`field420_real_classification_of_house_lt`) shows that a
  real `β ∈ ℚ(ζ_420)` with `house β < 76/33` is a sum of at most two roots of unity, or `±β` is
  conjugate to one of `(√7 + √3)/2`, `√5`, `1 + 2 cos(2π/7)`, `(1 + √5)/√2`;
* when `house β ≤ 2`, Kronecker's theorem (Example 2.0.4,
  `house_eq_two_or_two_cos_of_le_two`) gives `house β = 2` or `house β = 2 cos(π/n)`.

## Main definitions

* `exceptionalSmallHouses`: the set of the five exceptional values `(√7 + √3)/2`, `√5`,
  `1 + 2 cos(2π/7)`, `(1 + √5)/√2`, `(1 + √13)/2`.

## Main results

* `house_classification_of_lt`: Theorem 1.0.5. If `β` is a real cyclotomic integer with
  `house β < 76/33`, then `house β = 2`, or `house β = 2 cos(π/n)` for some `n ≥ 2`, or
  `house β ∈ exceptionalSmallHouses`.
* `house_mem_exceptionalSmallHouses`: the second half of Theorem 1.0.5. If
  `2 < house β < 76/33` then `house β ∈ exceptionalSmallHouses`.
* `isGaloisConjugate_exceptional_of_house_lt`: a refinement in terms of `β` itself. If
  `house β < 76/33` then `house β ≤ 2`, or `β` or `-β` is Galois conjugate to one of the five
  exceptional numbers.
* `one_add_sqrt_five_div_sqrt_two_eq_cos_sum`: the identity
  `(1 + √5)/√2 = 2 cos(π/20) + 2 cos(9π/20)` displayed in Theorem 1.0.1.

## Implementation notes

The first sentence of Theorem 1.0.5 as printed reads "if `house β ≤ 2` then
`house β = 2 cos(π/n)` for some integer `n`". The value `house β = 2` (for example `β = 2`) is
not of that form, so the Lean statement lists it as a separate case, as in Example 2.0.4.
-/

public section

open scoped Real
open Complex

namespace Papers.arxiv_1004_0665

/-! ### The five exceptional values -/

/-- The set of the five exceptional numbers of Theorems 1.0.1 and 1.0.5, all of which lie in the
interval `(2, 76/33)`: `(√7 + √3)/2`, `√5`, `1 + 2 cos(2π/7)`, `(1 + √5)/√2` and
`(1 + √13)/2`. -/
@[expose] noncomputable def exceptionalSmallHouses : Set ℝ :=
  { (Real.sqrt 7 + Real.sqrt 3) / 2,
    Real.sqrt 5,
    1 + 2 * Real.cos (2 * Real.pi / 7),
    (1 + Real.sqrt 5) / Real.sqrt 2,
    (1 + Real.sqrt 13) / 2 }

/-- The identity `(1 + √5)/√2 = 2 cos(π/20) + 2 cos(9π/20)` displayed in the statement of
Theorem 1.0.1. -/
lemma one_add_sqrt_five_div_sqrt_two_eq_cos_sum :
    (1 + Real.sqrt 5) / Real.sqrt 2 =
      2 * Real.cos (Real.pi / 20) + 2 * Real.cos (9 * Real.pi / 20) := by
  have hadd : Real.cos (Real.pi / 20) + Real.cos (9 * Real.pi / 20) =
      2 * Real.cos (Real.pi / 4) * Real.cos (Real.pi / 5) := by
    have h1 : Real.pi / 20 = Real.pi / 4 - Real.pi / 5 := by ring
    have h9 : 9 * Real.pi / 20 = Real.pi / 4 + Real.pi / 5 := by ring
    rw [h1, h9, Real.cos_sub, Real.cos_add]; ring
  have h2ne : Real.sqrt 2 ≠ 0 := by positivity
  have h2sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  calc (1 + Real.sqrt 5) / Real.sqrt 2
      = (1 + Real.sqrt 5) * Real.sqrt 2 / 2 := by field_simp [h2ne]; nlinarith
    _ = 2 * (2 * Real.cos (Real.pi / 4) * Real.cos (Real.pi / 5)) := by
        rw [Real.cos_pi_div_four, show Real.cos (Real.pi / 5) = (1 + Real.sqrt 5) / 4 by
          linarith [Real.cos_pi_div_five]]; ring
    _ = 2 * Real.cos (Real.pi / 20) + 2 * Real.cos (9 * Real.pi / 20) := by rw [← hadd]; ring

/-! ### Houses of the exceptional numbers

Each exceptional number is the largest of the absolute values of its Galois conjugates. -/

/-- `house ((√3 + √7)/2) = (√3 + √7)/2`: the conjugates are the roots of `X⁴ - 5X² + 1`. -/
private lemma house_exc1 : house (exc1 : ℂ) = exc1 := by
  have h1 : (exc1 : ℂ) = gamma7b := gamma7b_eq_exc1.symm
  have hci : IsCyclotomicInt (exc1 : ℂ) := by
    rw [h1, gamma7b_def]
    have h84 := isRootOfUnity_zeta (by norm_num : 0 < 84)
    exact (((IsCyclotomicInt.of_isRootOfUnity (h84.zpow (-9))).add
      (IsCyclotomicInt.of_isRootOfUnity (h84.zpow (-7)))).add
      (IsCyclotomicInt.of_isRootOfUnity (h84.zpow 3))).add
      (IsCyclotomicInt.of_isRootOfUnity (h84.zpow 27))
  have hpos : 0 ≤ exc1 := by rw [exc1_def]; positivity
  refine le_antisymm ?_ ?_
  · rw [house_le_iff hci.isAlgebraic]
    intro z hz
    -- `z` is a root of `P(X) = X^4 - 5 X^2 + 1 = (X^2 - (5 + √21)/2)(X^2 - (5 - √21)/2)`
    let P : Polynomial ℚ := Polynomial.X ^ 4 - 5 * Polynomial.X ^ 2 + 1
    have hP0 : Polynomial.aeval (exc1 : ℂ) P = 0 := by
      simp only [P, map_add, map_sub, map_mul, map_pow, map_ofNat, map_one, Polynomial.aeval_X]
      rw [exc1_def]; push_cast
      have h3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
        norm_cast; exact Real.sq_sqrt (by norm_num)
      have h7 : ((Real.sqrt 7 : ℝ) : ℂ) ^ 2 = 7 := by
        norm_cast; exact Real.sq_sqrt (by norm_num)
      have h34 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 4 = 9 := by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, h3]; norm_num
      have h74 : ((Real.sqrt 7 : ℝ) : ℂ) ^ 4 = 49 := by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, h7]; norm_num
      have h32 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 3 = 3 * (Real.sqrt 3 : ℂ) := by
        rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, pow_one, h3]
      have h72 : ((Real.sqrt 7 : ℝ) : ℂ) ^ 3 = 7 * (Real.sqrt 7 : ℂ) := by
        rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, pow_one, h7]
      ring_nf
      rw [h34, h74, h32, h72, h3, h7]; ring
    have hPz : Polynomial.aeval z P = 0 := by
      obtain ⟨q, hq⟩ := minpoly.dvd ℚ (exc1 : ℂ) hP0
      have hz0 : Polynomial.aeval z (minpoly ℚ (exc1 : ℂ)) = 0 :=
        (Polynomial.mem_rootSet_of_ne (minpoly.ne_zero hci.isAlgebraic.isIntegral)).mp hz
      rw [hq, map_mul, hz0, zero_mul]
    simp only [P, map_add, map_sub, map_mul, map_pow, map_ofNat, map_one, Polynomial.aeval_X] at hPz
    have hfac : (z ^ 2 - (((5 + Real.sqrt 21) / 2 : ℝ) : ℂ)) *
        (z ^ 2 - (((5 - Real.sqrt 21) / 2 : ℝ) : ℂ)) = 0 := by
      have h21 : ((Real.sqrt 21 : ℝ) : ℂ) ^ 2 = 21 := by
        norm_cast; exact Real.sq_sqrt (by norm_num)
      push_cast
      linear_combination hPz - (1 / 4 : ℂ) * h21
    have hsq_eq : exc1 ^ 2 = (5 + Real.sqrt 21) / 2 := by
      rw [exc1_def]
      have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have h7 : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
      have h21 : Real.sqrt 3 * Real.sqrt 7 = Real.sqrt 21 := by
        rw [← Real.sqrt_mul (by norm_num)]; norm_num
      nlinarith
    rcases mul_eq_zero.mp hfac with hz1 | hz2
    · have hzsq : z ^ 2 = (((5 + Real.sqrt 21) / 2 : ℝ) : ℂ) := sub_eq_zero.mp hz1
      have hnsq : ‖z‖ ^ 2 = (5 + Real.sqrt 21) / 2 := by
        rw [← norm_pow, hzsq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      nlinarith [norm_nonneg z]
    · have hzsq : z ^ 2 = (((5 - Real.sqrt 21) / 2 : ℝ) : ℂ) := sub_eq_zero.mp hz2
      have h21_lt : Real.sqrt 21 < 5 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
      have hnsq : ‖z‖ ^ 2 = (5 - Real.sqrt 21) / 2 := by
        rw [← norm_pow, hzsq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      have h21 : 0 ≤ Real.sqrt 21 := Real.sqrt_nonneg 21
      nlinarith [norm_nonneg z]
  · have hself := self_norm_le_house hci.isAlgebraic
    rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hpos] at hself

/-- `house √5 = √5`: the conjugates are `±√5`. -/
private lemma house_exc2 : house (exc2 : ℂ) = exc2 := by
  have hci : IsCyclotomicInt (exc2 : ℂ) := by
    have h := exc2_mem_CF420
    have hint : IsIntegral ℤ (exc2 : ℂ) := by
      refine ⟨Polynomial.X ^ 2 - 5, Polynomial.monic_X_pow_sub_C 5 (by norm_num), ?_⟩
      simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_ofNat, exc2_def]
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
    exact isCyclotomicInt_iff.mpr ⟨hint, 420, by norm_num, h⟩
  have hpos : 0 ≤ exc2 := by rw [exc2_def]; positivity
  refine le_antisymm ?_ ?_
  · rw [house_le_iff hci.isAlgebraic]
    intro z hz
    let P : Polynomial ℚ := Polynomial.X ^ 2 - 5
    have hP0 : Polynomial.aeval (exc2 : ℂ) P = 0 := by
      simp only [P, map_sub, map_pow, map_ofNat, Polynomial.aeval_X, exc2_def]
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
    obtain ⟨q, hq⟩ := minpoly.dvd ℚ (exc2 : ℂ) hP0
    have hz0 : Polynomial.aeval z (minpoly ℚ (exc2 : ℂ)) = 0 :=
      (Polynomial.mem_rootSet_of_ne (minpoly.ne_zero hci.isAlgebraic.isIntegral)).mp hz
    have hPz : Polynomial.aeval z P = 0 := by rw [hq, map_mul, hz0, zero_mul]
    simp only [P, map_sub, map_pow, Polynomial.aeval_X, map_ofNat] at hPz
    have hnsq : ‖z‖ ^ 2 = 5 := by
      rw [← norm_pow, sub_eq_zero.mp hPz]; norm_num
    rw [exc2_def]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), Real.sqrt_nonneg 5, norm_nonneg z]
  · have hself := self_norm_le_house hci.isAlgebraic
    rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hpos] at hself

/-- `house (1 + 2 cos(2π/7)) = 1 + 2 cos(2π/7)`: the conjugates are `1 + 2 cos(2πk/7)`,
`k = 1, 2, 3`. -/
private lemma house_exc3 : house (exc3 : ℂ) = exc3 := by
  have heq : (exc3 : ℂ) = 1 + zeta 7 + (zeta 7)⁻¹ := by
    rw [exc3_def, add_assoc, show zeta 7 = zeta 7 ^ 1 from (pow_one _).symm,
      zeta_pow_add_inv (by norm_num : 0 < 7) 1]
    norm_cast; ring_nf
  have hci : IsCyclotomicInt (exc3 : ℂ) := by
    rw [heq]
    exact (IsCyclotomicInt.one.add
      (IsCyclotomicInt.of_isRootOfUnity (isRootOfUnity_zeta (by norm_num : 0 < 7)))).add
      (IsCyclotomicInt.of_isRootOfUnity (isRootOfUnity_zeta (by norm_num : 0 < 7)).inv)
  have hmem7 : (exc3 : ℂ) ∈ Complex.cyclotomicIntermediateField 7 := by
    rw [heq]
    exact (Complex.cyclotomicIntermediateField 7).add_mem
      ((Complex.cyclotomicIntermediateField 7).add_mem
        (Complex.cyclotomicIntermediateField 7).one_mem
        (zeta_mem_cyclotomicIntermediateField (N := 7)))
      ((Complex.cyclotomicIntermediateField 7).inv_mem
        (zeta_mem_cyclotomicIntermediateField (N := 7)))
  have hpos : 0 ≤ exc3 := by
    rw [exc3_def]
    have : 0 < Real.cos (2 * Real.pi / 7) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    linarith
  refine le_antisymm ?_ ?_
  · rw [house_eq_sup_cyclotomic (n := 7) hmem7, Finset.sup'_le_iff]
    intro u _
    have hmap : Complex.cyclotomicRingHom 7 u (exc3 : ℂ) =
        ((1 + 2 * Real.cos (2 * Real.pi * ((u : ZMod 7).val : ℝ) / 7) : ℝ) : ℂ) := by
      rw [heq, map_add, map_add, map_one, map_inv₀,
        show zeta 7 = zeta 7 ^ 1 from (pow_one _).symm,
        cyclotomicRingHom_zeta_pow, mul_one, Nat.mod_eq_of_lt (ZMod.val_lt _),
        add_assoc, zeta_pow_add_inv (by norm_num : 0 < 7)]
      push_cast; ring
    rw [hmap, Complex.norm_real, Real.norm_eq_abs, exc3_def]
    have hne0 : (u : ZMod 7).val ≠ 0 := by
      intro h0
      have hu0 : (u : ZMod 7) = 0 := by rw [← ZMod.natCast_zmod_val (u : ZMod 7), h0]; simp
      have hmul : (u : ZMod 7) * (u⁻¹ : (ZMod 7)ˣ) = 1 := u.mul_inv
      rw [hu0, zero_mul] at hmul
      exact absurd (congrArg ZMod.val hmul) (by decide)
    have hlt7 : (u : ZMod 7).val < 7 := ZMod.val_lt _
    have hcos_pos : 0 < Real.cos (2 * Real.pi / 7) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hcos_lb : (0.5 : ℝ) < Real.cos (2 * Real.pi / 7) := by
      have hpi : Real.pi < 3.1416 := Real.pi_lt_d4
      have hsq : (2 * Real.pi / 7) ^ 2 < (0.9 : ℝ) ^ 2 := by nlinarith [Real.pi_pos]
      linarith [Real.one_sub_sq_div_two_le_cos (x := 2 * Real.pi / 7)]
    have hval : (u : ZMod 7).val = 1 ∨ (u : ZMod 7).val = 2 ∨ (u : ZMod 7).val = 3 ∨
        (u : ZMod 7).val = 4 ∨ (u : ZMod 7).val = 5 ∨ (u : ZMod 7).val = 6 := by omega
    rcases hval with h | h | h | h | h | h <;> rw [h] <;> push_cast
    · rw [show 2 * Real.pi * 1 / 7 = 2 * Real.pi / 7 by ring, abs_of_nonneg (by linarith)]
    · rw [show 2 * Real.pi * 2 / 7 = 4 * Real.pi / 7 by ring]
      have hneg : Real.cos (4 * Real.pi / 7) < 0 :=
        Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
      have hge : -1 ≤ Real.cos (4 * Real.pi / 7) := Real.neg_one_le_cos _
      rw [abs_le]; constructor <;> linarith
    · rw [show 2 * Real.pi * 3 / 7 = 6 * Real.pi / 7 by ring]
      have hneg : Real.cos (6 * Real.pi / 7) < 0 :=
        Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
      have hge : -1 ≤ Real.cos (6 * Real.pi / 7) := Real.neg_one_le_cos _
      rw [abs_le]; constructor <;> linarith
    · rw [show 2 * Real.pi * 4 / 7 = -(6 * Real.pi / 7) + 2 * Real.pi by ring,
        Real.cos_add_two_pi, Real.cos_neg]
      have hneg : Real.cos (6 * Real.pi / 7) < 0 :=
        Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
      have hge : -1 ≤ Real.cos (6 * Real.pi / 7) := Real.neg_one_le_cos _
      rw [abs_le]; constructor <;> linarith
    · rw [show 2 * Real.pi * 5 / 7 = -(4 * Real.pi / 7) + 2 * Real.pi by ring,
        Real.cos_add_two_pi, Real.cos_neg]
      have hneg : Real.cos (4 * Real.pi / 7) < 0 :=
        Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
      have hge : -1 ≤ Real.cos (4 * Real.pi / 7) := Real.neg_one_le_cos _
      rw [abs_le]; constructor <;> linarith
    · rw [show 2 * Real.pi * 6 / 7 = -(2 * Real.pi / 7) + 2 * Real.pi by ring,
        Real.cos_add_two_pi, Real.cos_neg, abs_of_nonneg (by linarith)]
  · have hself := self_norm_le_house hci.isAlgebraic
    rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hpos] at hself

/-- If `β` or `-β` is Galois conjugate to one of the four exceptional numbers other than
`(1 + √13)/2`, then `house β ∈ exceptionalSmallHouses`. -/
private lemma house_mem_exceptionalSmallHouses_of_conjFourExceptions {β : ℂ}
    (hβ : IsCyclotomicInt β)
    (he : ConjFourExceptions β) : house β ∈ exceptionalSmallHouses := by
  rw [conjFourExceptions_iff] at he
  simp only [exceptionalSmallHouses, Set.mem_insert_iff, Set.mem_singleton_iff]
  rcases he with (h1 | h1) | (h2 | h2) | (h3 | h3) | (h4 | h4)
  · left; rw [house_eq_of_isGaloisConjugate h1, house_exc1, exc1_def]; ring
  · left; rw [← house_neg hβ, house_eq_of_isGaloisConjugate h1, house_exc1, exc1_def]; ring
  · right; left; rw [house_eq_of_isGaloisConjugate h2, house_exc2, exc2_def]
  · right; left; rw [← house_neg hβ, house_eq_of_isGaloisConjugate h2, house_exc2, exc2_def]
  · right; right; left; rw [house_eq_of_isGaloisConjugate h3, house_exc3, exc3_def]
  · right; right; left; rw [← house_neg hβ, house_eq_of_isGaloisConjugate h3, house_exc3, exc3_def]
  · right; right; right; left; rw [house_eq_of_isGaloisConjugate h4, house_exc4, exc4_def]
  · right; right; right; left
    rw [← house_neg hβ, house_eq_of_isGaloisConjugate h4, house_exc4, exc4_def]

/-! ### Theorem 1.0.5 -/

/-- **Theorem 1.0.5**, in terms of `β` itself: if `β` is a real cyclotomic integer with
`house β < 76/33`, then either `house β ≤ 2`, or `β` or `-β` is Galois conjugate over `ℚ` to one
of the five exceptional numbers `(√3 + √7)/2`, `√5`, `1 + 2 cos(2π/7)`, `(1 + √5)/√2`
(these four are the case `ConjFourExceptions β`) or `(1 + √13)/2`.

This is more precise than the statement in the paper, which only identifies `house β`. -/
theorem isGaloisConjugate_exceptional_of_house_lt {β : ℂ} (hβ : IsCyclotomicInt β)
    (hreal : β.im = 0)
    (hhouse : house β < 76 / 33) :
    house β ≤ 2 ∨
    ConjFourExceptions β ∨
    IsGaloisConjugate β (((1 + Real.sqrt 13) / 2 : ℝ) : ℂ) ∨
    IsGaloisConjugate (-β) (((1 + Real.sqrt 13) / 2 : ℝ) : ℂ) := by
  obtain ⟨n, hn, hmem⟩ := hβ.exists_mem_cyclotomic
  have : NeZero n := ⟨hn.ne'⟩
  have htot : IsTotallyReal β := isTotallyReal_of_mem_cyclotomic_of_im_zero hmem hreal
  by_cases hle2 : numRoots β ≤ 2
  · left
    exact (house_le_numRoots hβ).trans (by exact_mod_cast hle2)
  have h3 : 3 ≤ numRoots β := by omega
  rcases conductor_dvd_420_or_isGaloisConjugate hβ htot hhouse h3 with h13 | h4 | h420
  · exact Or.inr (Or.inr h13)
  · right; left; rw [conjFourExceptions_iff]; exact Or.inr (Or.inr (Or.inr h4))
  · rcases field420_real_classification_of_house_lt hβ htot h420 hhouse with hle2' | hexc
    · omega
    · exact Or.inr (Or.inl hexc)

/-- **Theorem 1.0.5**, second half: if `β` is a real cyclotomic integer with
`2 < house β < 76/33`, then `house β` is one of the five numbers `(√7 + √3)/2`, `√5`,
`1 + 2 cos(2π/7)`, `(1 + √5)/√2`, `(1 + √13)/2`. -/
theorem house_mem_exceptionalSmallHouses {β : ℂ} (hβ : IsCyclotomicInt β) (hreal : β.im = 0)
    (hgt : 2 < house β) (hlt : house β < 76 / 33) : house β ∈ exceptionalSmallHouses := by
  rcases isGaloisConjugate_exceptional_of_house_lt hβ hreal hlt with hle2 | hexc | h13 | h13n
  · linarith
  · exact house_mem_exceptionalSmallHouses_of_conjFourExceptions hβ hexc
  · simp only [exceptionalSmallHouses, Set.mem_insert_iff, Set.mem_singleton_iff]
    right; right; right; right
    rw [house_eq_of_isGaloisConjugate h13, house_alpha13]
  · simp only [exceptionalSmallHouses, Set.mem_insert_iff, Set.mem_singleton_iff]
    right; right; right; right
    rw [← house_neg hβ, house_eq_of_isGaloisConjugate h13n, house_alpha13]

/-- **Theorem 1.0.5.** Let `β` be a real cyclotomic integer (a real algebraic integer lying in
some cyclotomic field `ℚ(ζ_N)`) with `house β < 76/33`. Then one of the following holds:

* `house β = 2`;
* `house β = 2 cos(π/n)` for some integer `n ≥ 2`;
* `house β` is one of the five numbers `(√7 + √3)/2`, `√5`, `1 + 2 cos(2π/7)`, `(1 + √5)/√2`,
  `(1 + √13)/2`.

The first two cases are the case `house β ≤ 2`. The paper's statement of that case omits the
value `house β = 2` (attained by `β = 2`), which is not of the form `2 cos(π/n)`. -/
theorem house_classification_of_lt {β : ℂ} (hβ : IsCyclotomicInt β) (hreal : β.im = 0)
    (hhouse : house β < 76 / 33) :
    house β = 2 ∨
    (∃ n : ℕ, 2 ≤ n ∧ house β = 2 * Real.cos (Real.pi / n)) ∨
    house β ∈ exceptionalSmallHouses := by
  by_cases hle2 : house β ≤ 2
  · rcases house_eq_two_or_two_cos_of_le_two hβ hreal hle2 with h2 | hcos
    · exact Or.inl h2
    · exact Or.inr (Or.inl hcos)
  · exact Or.inr (Or.inr (house_mem_exceptionalSmallHouses hβ hreal (lt_of_not_ge hle2) hhouse))

end Papers.arxiv_1004_0665
