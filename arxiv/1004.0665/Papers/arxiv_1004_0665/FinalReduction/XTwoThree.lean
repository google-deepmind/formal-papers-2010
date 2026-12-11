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


public import Papers.arxiv_1004_0665.Cyclotomic84.Real

import Papers.arxiv_1004_0665.Cyclotomic84.Field84
import Papers.arxiv_1004_0665.SmallSums.Classification
import Papers.arxiv_1004_0665.NormalizedTrace.Cassels
import Papers.arxiv_1004_0665.FinalReduction.Certificates
import Papers.arxiv_1004_0665.FinalReduction.CheckLambdaNeZero
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.ZMod.Units
import Mathlib.Tactic.NormNum

/-!
# The final reduction at `p = 5`: the cases `X = 2`, and `X = 3` with `λ ≠ 0`

This file treats Sections 8.2 and 8.4 of the paper. A real cyclotomic integer `β ∈ ℚ(ζ₄₂₀)` is
written as `∑ i, αᵢ ζ₅^i` with `αᵢ ∈ ℤ[ζ₈₄]`, `X` is the number of nonzero `αᵢ`, and `λ` is the
element of `ℚ(ζ₈₄)` with `conj αᵢ = α₋ᵢ + λ` for all `i` (Section 6). The file also proves the
elementary estimates on `Re (a ζ₅^k)` that Section 8 uses to bound `house β` from below.

## Main results

* `exists_k_abs_re_mul_zeta5_ge`: for every `a : ℂ` some primitive 5th root of unity `ζ` has
  `|a ζ + ā ζ⁻¹| ≥ 2 cos (π / 5) * ‖a‖`.
* `exists_k_re_mul_zeta5_ge`: for every `a : ℂ` some primitive 5th root of unity `ζ` has
  `a ζ + ā ζ⁻¹ ≥ 2 cos (2 π / 5) * ‖a‖`.
* `final_reduction_X2`: Section 8.2. If `α ∈ ℤ[ζ₈₄]` and `β = α ζ₅ + ᾱ ζ₅⁻¹` has
  `house β < 76 / 33`, then `numRoots β ≤ 2` or `β` is one of the four exceptions of
  Corollary 4.2.12.
* `final_reduction_X3_lam_ne0`: Section 8.4. If `α ∈ ℤ[ζ₈₄]` is not real, then
  `β = α + (α - ᾱ)(ζ₅ + ζ₅²)` has `house β ≥ 76 / 33`.

## Implementation notes

The paper proves Section 8.4 by enumerating all `α` with `numRoots α ≤ 3` together with three
exceptional families. Here the enumeration is reduced to `α` a root of unity and
`α = ζ₈₄^r (1 + ζ₇)` (`case84_one_house_gt`, `case84_two_house_gt`): averaging
`|Re σ(α)| + √(5 + 2 √5) * |Im σ(α)| ≤ house β` over the automorphisms `σ` of `ℚ(ζ₈₄)` gives
`normTrace α + (2 + √5) / 2 * normTrace (α - ᾱ) ≤ (house β)²`, which forces
`normTrace α < 11 / 6` as soon as `α - ᾱ` is not a root of unity. When `α - ᾱ` is a root of
unity it is `±I`, and the same pointwise bound gives `normTrace α < 1`, which is impossible.
-/

public section

open scoped BigOperators ComplexConjugate Real Polynomial
open Complex Polynomial Finset

namespace Papers.arxiv_1004_0665

attribute [local instance] Complex.isCyclotomicExtension_cyclotomicIntermediateField

/-! ### Trigonometric estimates for fifth roots of unity -/

lemma cos_two_pi_div_five : Real.cos (2 * Real.pi / 5) = (Real.sqrt 5 - 1) / 4 := by
  have h0 := congr_arg Complex.re zeta5_sum_zero
  simp only [add_re, one_re, re_zeta_pow (by norm_num : 0 < 5), zero_re] at h0
  have h1 : Real.cos (2 * Real.pi * 1 / 5) = Real.cos (2 * Real.pi / 5) := by ring_nf
  have h4 : Real.cos (2 * Real.pi * 4 / 5) = Real.cos (2 * Real.pi / 5) := by
    rw [show 2 * Real.pi * 4 / 5 = 2 * Real.pi - 2 * Real.pi / 5 by ring, Real.cos_two_pi_sub]
  have h2 : Real.cos (2 * Real.pi * 2 / 5) = 2 * Real.cos (2 * Real.pi / 5) ^ 2 - 1 := by
    rw [show 2 * Real.pi * 2 / 5 = 2 * (2 * Real.pi / 5) by ring, Real.cos_two_mul]
  have h3 : Real.cos (2 * Real.pi * 3 / 5) = 2 * Real.cos (2 * Real.pi / 5) ^ 2 - 1 := by
    rw [show 2 * Real.pi * 3 / 5 = 2 * Real.pi - 2 * (2 * Real.pi / 5) by ring,
      Real.cos_two_pi_sub, Real.cos_two_mul]
  have hquad : 4 * Real.cos (2 * Real.pi / 5) ^ 2 + 2 * Real.cos (2 * Real.pi / 5) - 1 = 0 := by
    simp only [Nat.cast_ofNat] at h0
    have h1' : (zeta 5).re = Real.cos (2 * Real.pi / 5) := by
      simpa using re_zeta_pow (N := 5) (by norm_num) 1
    rw [h1', h2, h3, h4] at h0; linarith
  have hpos : 0 < Real.cos (2 * Real.pi / 5) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs5 : 0 < Real.sqrt 5 := by positivity
  nlinarith

lemma cos_four_pi_div_five : Real.cos (4 * Real.pi / 5) = -(Real.sqrt 5 + 1) / 4 := by
  rw [show 4 * Real.pi / 5 = 2 * (2 * Real.pi / 5) by ring, Real.cos_two_mul, cos_two_pi_div_five]
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith

lemma sin_two_pi_div_five_sq :
    Real.sin (2 * Real.pi / 5) ^ 2 = (5 + Real.sqrt 5) / 8 := by
  have h := Real.sin_sq_add_cos_sq (2 * Real.pi / 5)
  rw [cos_two_pi_div_five] at h
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith

lemma sin_four_pi_div_five_sq :
    Real.sin (4 * Real.pi / 5) ^ 2 = (5 - Real.sqrt 5) / 8 := by
  have h := Real.sin_sq_add_cos_sq (4 * Real.pi / 5)
  rw [cos_four_pi_div_five] at h
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith

/-- For every `a : ℂ` there is a unit `k` modulo `5` with
`|a ζ₅^k + ā ζ₅^(-k)| = |2 Re (a ζ₅^k)| ≥ (√5 + 1) / 2 * ‖a‖`, where
`(√5 + 1) / 2 = 2 cos (π / 5)`. This is the estimate `house β ≥ 2 cos (π / 5) * house α` of
Section 8.2 for a single complex embedding. -/
lemma exists_k_abs_re_mul_zeta5_ge (a : ℂ) :
    ∃ k : (ZMod 5)ˣ,
      ((Real.sqrt 5 + 1) / 2) * ‖a‖ ≤ |2 * (a * zeta 5 ^ (k : ZMod 5).val).re| := by
  set x := a.re
  set y := a.im
  set c1 := Real.cos (2 * Real.pi / 5)
  set s1 := Real.sin (2 * Real.pi / 5)
  set c2 := Real.cos (4 * Real.pi / 5)
  set s2 := Real.sin (4 * Real.pi / 5)
  have hc1 : c1 = (Real.sqrt 5 - 1) / 4 := cos_two_pi_div_five
  have hc2 : c2 = -(Real.sqrt 5 + 1) / 4 := cos_four_pi_div_five
  have hs1sq : s1 ^ 2 = (5 + Real.sqrt 5) / 8 := sin_two_pi_div_five_sq
  have hs2sq : s2 ^ 2 = (5 - Real.sqrt 5) / 8 := sin_four_pi_div_five_sq
  have hs1p : 0 < s1 :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hs2p : 0 < s2 :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs5 : (2236 / 1000 : ℝ) < Real.sqrt 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2236 / 1000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hre_k : ∀ m : ℕ, (a * zeta 5 ^ m).re =
      x * Real.cos (2 * Real.pi * m / 5) - y * Real.sin (2 * Real.pi * m / 5) := fun m => by
    rw [Complex.mul_re, re_zeta_pow (by norm_num), im_zeta_pow (by norm_num)]
    simp [x, y]
  have hre1 : (a * zeta 5 ^ 1).re = x * c1 - y * s1 := by
    rw [hre_k 1]; simp only [Nat.cast_one, mul_one]; rfl
  have hre4 : (a * zeta 5 ^ 4).re = x * c1 + y * s1 := by
    rw [hre_k 4]
    have h4c : Real.cos (2 * Real.pi * 4 / 5) = c1 := by
      rw [show 2 * Real.pi * 4 / 5 = 2 * Real.pi - 2 * Real.pi / 5 by ring, Real.cos_two_pi_sub]
    have h4s : Real.sin (2 * Real.pi * 4 / 5) = -s1 := by
      rw [show 2 * Real.pi * 4 / 5 = 2 * Real.pi - 2 * Real.pi / 5 by ring, Real.sin_two_pi_sub]
    simp only [Nat.cast_ofNat, h4c, h4s]; ring
  have hre2 : (a * zeta 5 ^ 2).re = x * c2 - y * s2 := by
    rw [hre_k 2]; simp only [Nat.cast_ofNat]
    rw [show 2 * Real.pi * 2 / 5 = 4 * Real.pi / 5 by ring]
  have hre3 : (a * zeta 5 ^ 3).re = x * c2 + y * s2 := by
    rw [hre_k 3]
    have h3c : Real.cos (2 * Real.pi * 3 / 5) = c2 := by
      rw [show 2 * Real.pi * 3 / 5 = 2 * Real.pi - 4 * Real.pi / 5 by ring, Real.cos_two_pi_sub]
    have h3s : Real.sin (2 * Real.pi * 3 / 5) = -s2 := by
      rw [show 2 * Real.pi * 3 / 5 = 2 * Real.pi - 4 * Real.pi / 5 by ring, Real.sin_two_pi_sub]
    simp only [Nat.cast_ofNat, h3c, h3s]; ring
  have hmax_pair : ∀ u v : ℝ, |u| + |v| = max |u - v| |u + v| := fun u v => by
    rcases le_total 0 u with hu | hu <;> rcases le_total 0 v with hv | hv
    · rw [abs_of_nonneg hu, abs_of_nonneg hv,
        show |u + v| = u + v from abs_of_nonneg (by linarith),
        max_eq_right (abs_le.mpr ⟨by linarith, by linarith⟩)]
    · rw [abs_of_nonneg hu, abs_of_nonpos hv,
        show |u - v| = u - v from abs_of_nonneg (by linarith),
        max_eq_left (abs_le.mpr ⟨by linarith, by linarith⟩)]; ring
    · rw [abs_of_nonpos hu, abs_of_nonneg hv,
        show |u - v| = -(u - v) from abs_of_nonpos (by linarith),
        max_eq_left (abs_le.mpr ⟨by linarith, by linarith⟩)]; ring
    · rw [abs_of_nonpos hu, abs_of_nonpos hv,
        show |u + v| = -(u + v) from abs_of_nonpos (by linarith),
        max_eq_right (abs_le.mpr ⟨by linarith, by linarith⟩)]; ring
  have hnorm_sq : ‖a‖ ^ 2 = x ^ 2 + y ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hk_val : ∀ (m : ℕ) (hm : Nat.Coprime m 5), m < 5 →
      ((ZMod.unitOfCoprime m hm : ZMod 5).val) = m := fun m hm hlt => by
    rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  by_cases hxy : |y| ≤ |x|
  · have hbound : ((Real.sqrt 5 + 1) / 2) * ‖a‖ ≤ 2 * (|x * c2| + |y * s2|) := by
      have h1 : 0 ≤ 2 * (|x * c2| + |y * s2|) := by positivity
      have h2 : 0 ≤ ((Real.sqrt 5 + 1) / 2) * ‖a‖ := by positivity
      rw [← sq_le_sq₀ h2 h1, mul_pow, hnorm_sq]
      rw [abs_mul, abs_mul, abs_of_neg (by linarith : c2 < 0), abs_of_pos hs2p]
      have hxsq : |x| ^ 2 = x ^ 2 := sq_abs x
      have hysq : |y| ^ 2 = y ^ 2 := sq_abs y
      have hcs : (1 / 4 : ℝ) < (-c2) * s2 := by
        have hsq' : ((-c2) * s2) ^ 2 = (5 + Real.sqrt 5) / 32 := by
          rw [mul_pow, neg_sq, hc2, hs2sq]; nlinarith only [h5]
        have hp : 0 < (-c2) * s2 := mul_pos (by linarith) hs2p
        nlinarith only [hsq', hp, hs5]
      have hxy' : |y| ^ 2 ≤ |x| * |y| := by nlinarith only [hxy, abs_nonneg y]
      have h4c2 : 4 * (-c2) ^ 2 = ((Real.sqrt 5 + 1) / 2) ^ 2 := by rw [hc2]; ring
      have h4s2 : 4 * s2 ^ 2 = (5 - Real.sqrt 5) / 2 := by rw [hs2sq]; ring
      have hlhs : ((Real.sqrt 5 + 1) / 2) ^ 2 = (3 + Real.sqrt 5) / 2 := by nlinarith only [h5]
      have hs5_hi : Real.sqrt 5 < 3 := by nlinarith only [h5, hs5]
      nlinarith only [hxsq, hysq, hcs, hxy', h4c2, h4s2, hlhs, hs5_hi, sq_nonneg |y|]
    rw [hmax_pair (x * c2) (y * s2)] at hbound
    rcases le_total |x * c2 - y * s2| |x * c2 + y * s2| with hle | hle
    · refine ⟨ZMod.unitOfCoprime 3 (by norm_num), ?_⟩
      rw [hk_val 3 _ (by norm_num), hre3, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      rw [max_eq_right hle] at hbound; linarith
    · refine ⟨ZMod.unitOfCoprime 2 (by norm_num), ?_⟩
      rw [hk_val 2 _ (by norm_num), hre2, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      rw [max_eq_left hle] at hbound; linarith
  · push Not at hxy
    have hbound : ((Real.sqrt 5 + 1) / 2) * ‖a‖ ≤ 2 * (|x * c1| + |y * s1|) := by
      have h1 : 0 ≤ 2 * (|x * c1| + |y * s1|) := by positivity
      have h2 : 0 ≤ ((Real.sqrt 5 + 1) / 2) * ‖a‖ := by positivity
      rw [← sq_le_sq₀ h2 h1, mul_pow, hnorm_sq]
      rw [abs_mul, abs_mul, abs_of_pos (by linarith : 0 < c1), abs_of_pos hs1p]
      have hxsq : |x| ^ 2 = x ^ 2 := sq_abs x
      have hysq : |y| ^ 2 = y ^ 2 := sq_abs y
      have hcs : (1 / 5 : ℝ) < c1 * s1 := by
        have hsq' : (c1 * s1) ^ 2 = (5 - Real.sqrt 5) / 32 := by
          rw [mul_pow, hc1, hs1sq]; nlinarith only [h5]
        have hp : 0 < c1 * s1 := mul_pos (by linarith) hs1p
        have hs5_hi : Real.sqrt 5 < 23 / 10 := by nlinarith only [h5, hs5]
        nlinarith only [hsq', hp, hs5_hi]
      have hxy1 : |x| ^ 2 ≤ |x| * |y| := by nlinarith only [hxy, abs_nonneg x]
      have hxy2 : |x| ^ 2 ≤ |y| ^ 2 := by nlinarith only [hxy, abs_nonneg x, abs_nonneg y]
      have h4c1 : 4 * c1 ^ 2 = (3 - Real.sqrt 5) / 2 := by rw [hc1]; nlinarith only [h5]
      have h4s1 : 4 * s1 ^ 2 = (5 + Real.sqrt 5) / 2 := by rw [hs1sq]; ring
      have hlhs : ((Real.sqrt 5 + 1) / 2) ^ 2 = (3 + Real.sqrt 5) / 2 := by nlinarith only [h5]
      have hs5_hi : Real.sqrt 5 < 23 / 10 := by nlinarith only [h5, hs5]
      nlinarith only [hxsq, hysq, hcs, hxy1, hxy2, h4c1, h4s1, hlhs, hs5_hi, sq_nonneg |x|]
    rw [hmax_pair (x * c1) (y * s1)] at hbound
    rcases le_total |x * c1 - y * s1| |x * c1 + y * s1| with hle | hle
    · refine ⟨ZMod.unitOfCoprime 4 (by norm_num), ?_⟩
      rw [hk_val 4 _ (by norm_num), hre4, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      rw [max_eq_right hle] at hbound; linarith
    · refine ⟨ZMod.unitOfCoprime 1 (by norm_num), ?_⟩
      rw [hk_val 1 _ (by norm_num), hre1, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      rw [max_eq_left hle] at hbound; linarith

/-- For every `a : ℂ` there is a unit `k` modulo `5` with
`a ζ₅^k + ā ζ₅^(-k) = 2 Re (a ζ₅^k) ≥ (√5 - 1) / 2 * ‖a‖`, where
`(√5 - 1) / 2 = 2 cos (2 π / 5)`. This is the signed variant of `exists_k_abs_re_mul_zeta5_ge`,
used in Section 8.3.5 to choose a conjugate of `ζ₅` with `ζ α + ζ⁻¹ ᾱ > 0`. -/
lemma exists_k_re_mul_zeta5_ge (a : ℂ) :
    ∃ k : (ZMod 5)ˣ,
      ((Real.sqrt 5 - 1) / 2) * ‖a‖ ≤ 2 * (a * zeta 5 ^ (k : ZMod 5).val).re := by
  set x := a.re
  set y := a.im
  set c1 := Real.cos (2 * Real.pi / 5)
  set s1 := Real.sin (2 * Real.pi / 5)
  set c2 := Real.cos (4 * Real.pi / 5)
  set s2 := Real.sin (4 * Real.pi / 5)
  have hc1 : c1 = (Real.sqrt 5 - 1) / 4 := cos_two_pi_div_five
  have hc2 : c2 = -(Real.sqrt 5 + 1) / 4 := cos_four_pi_div_five
  have hs1sq : s1 ^ 2 = (5 + Real.sqrt 5) / 8 := sin_two_pi_div_five_sq
  have hs2sq : s2 ^ 2 = (5 - Real.sqrt 5) / 8 := sin_four_pi_div_five_sq
  have hs1p : 0 < s1 :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hs2p : 0 < s2 :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs5 : (2236 / 1000 : ℝ) < Real.sqrt 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2236 / 1000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hre_k : ∀ m : ℕ, (a * zeta 5 ^ m).re =
      x * Real.cos (2 * Real.pi * m / 5) - y * Real.sin (2 * Real.pi * m / 5) := fun m => by
    rw [Complex.mul_re, re_zeta_pow (by norm_num), im_zeta_pow (by norm_num)]
    simp [x, y]
  have hre1 : (a * zeta 5 ^ 1).re = x * c1 - y * s1 := by
    rw [hre_k 1]; simp only [Nat.cast_one, mul_one]; rfl
  have hre4 : (a * zeta 5 ^ 4).re = x * c1 + y * s1 := by
    rw [hre_k 4]
    have h4c : Real.cos (2 * Real.pi * 4 / 5) = c1 := by
      rw [show 2 * Real.pi * 4 / 5 = 2 * Real.pi - 2 * Real.pi / 5 by ring, Real.cos_two_pi_sub]
    have h4s : Real.sin (2 * Real.pi * 4 / 5) = -s1 := by
      rw [show 2 * Real.pi * 4 / 5 = 2 * Real.pi - 2 * Real.pi / 5 by ring, Real.sin_two_pi_sub]
    simp only [Nat.cast_ofNat, h4c, h4s]; ring
  have hre2 : (a * zeta 5 ^ 2).re = x * c2 - y * s2 := by
    rw [hre_k 2]; simp only [Nat.cast_ofNat]
    rw [show 2 * Real.pi * 2 / 5 = 4 * Real.pi / 5 by ring]
  have hre3 : (a * zeta 5 ^ 3).re = x * c2 + y * s2 := by
    rw [hre_k 3]
    have h3c : Real.cos (2 * Real.pi * 3 / 5) = c2 := by
      rw [show 2 * Real.pi * 3 / 5 = 2 * Real.pi - 4 * Real.pi / 5 by ring, Real.cos_two_pi_sub]
    have h3s : Real.sin (2 * Real.pi * 3 / 5) = -s2 := by
      rw [show 2 * Real.pi * 3 / 5 = 2 * Real.pi - 4 * Real.pi / 5 by ring, Real.sin_two_pi_sub]
    simp only [Nat.cast_ofNat, h3c, h3s]; ring
  have hnorm_sq : ‖a‖ ^ 2 = x ^ 2 + y ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hk_val : ∀ (m : ℕ) (hm : Nat.Coprime m 5), m < 5 →
      ((ZMod.unitOfCoprime m hm : ZMod 5).val) = m := fun m hm hlt => by
    rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  by_cases hx : 0 ≤ x
  · have hbound : ((Real.sqrt 5 - 1) / 2) * ‖a‖ ≤ 2 * (x * c1 + |y| * s1) := by
      have hc1p : 0 < c1 := by linarith
      have h1 : 0 ≤ 2 * (x * c1 + |y| * s1) := by positivity
      have h2 : 0 ≤ ((Real.sqrt 5 - 1) / 2) * ‖a‖ := by
        have : 0 < (Real.sqrt 5 - 1) / 2 := by linarith
        positivity
      rw [← sq_le_sq₀ h2 h1, mul_pow, hnorm_sq]
      have hysq : |y| ^ 2 = y ^ 2 := sq_abs y
      have h4c1 : 4 * c1 ^ 2 = ((Real.sqrt 5 - 1) / 2) ^ 2 := by rw [hc1]; ring
      have h4s1 : ((Real.sqrt 5 - 1) / 2) ^ 2 ≤ 4 * s1 ^ 2 := by
        rw [hs1sq]; nlinarith only [h5, hs5]
      have hcross : 0 ≤ 8 * (x * c1) * (|y| * s1) := by positivity
      nlinarith only [h4c1, h4s1, hysq, hcross, sq_nonneg x, sq_nonneg y]
    rcases le_total 0 y with hy | hy
    · refine ⟨ZMod.unitOfCoprime 4 (by norm_num), ?_⟩
      rw [hk_val 4 _ (by norm_num), hre4, ← abs_of_nonneg hy]; exact hbound
    · refine ⟨ZMod.unitOfCoprime 1 (by norm_num), ?_⟩
      rw [hk_val 1 _ (by norm_num), hre1]
      have habs : |y| = -y := abs_of_nonpos hy
      rw [habs] at hbound; linarith
  · push Not at hx
    have hbound : ((Real.sqrt 5 - 1) / 2) * ‖a‖ ≤ 2 * (x * c2 + |y| * s2) := by
      have hxc2 : 0 ≤ x * c2 := mul_nonneg_of_nonpos_of_nonpos hx.le (by linarith)
      have h1 : 0 ≤ 2 * (x * c2 + |y| * s2) := by positivity
      have h2 : 0 ≤ ((Real.sqrt 5 - 1) / 2) * ‖a‖ := by
        have : 0 < (Real.sqrt 5 - 1) / 2 := by linarith
        positivity
      rw [← sq_le_sq₀ h2 h1, mul_pow, hnorm_sq]
      have hysq : |y| ^ 2 = y ^ 2 := sq_abs y
      have h4c2 : ((Real.sqrt 5 - 1) / 2) ^ 2 ≤ 4 * c2 ^ 2 := by
        rw [hc2]; nlinarith only [h5, hs5]
      have h4s2 : ((Real.sqrt 5 - 1) / 2) ^ 2 ≤ 4 * s2 ^ 2 := by
        rw [hs2sq]; nlinarith only [h5, hs5]
      have hcross : 0 ≤ 8 * (x * c2) * (|y| * s2) := by positivity
      nlinarith only [h4c2, h4s2, hysq, hcross, sq_nonneg x, sq_nonneg y]
    rcases le_total 0 y with hy | hy
    · refine ⟨ZMod.unitOfCoprime 3 (by norm_num), ?_⟩
      rw [hk_val 3 _ (by norm_num), hre3, ← abs_of_nonneg hy]; exact hbound
    · refine ⟨ZMod.unitOfCoprime 2 (by norm_num), ?_⟩
      rw [hk_val 2 _ (by norm_num), hre2]
      have habs : |y| = -y := abs_of_nonpos hy
      rw [habs] at hbound; linarith

/-! ### Section 8.2: the case `X = 2`, `p = 5` -/

/-- **Section 8.2 (`X = 2`, `p = 5`).** If `α ∈ ℤ[ζ₈₄]` and `β = α ζ₅ + ᾱ ζ₅⁴` has
`house β < 76 / 33`, then `numRoots β ≤ 2` or `β` is, up to sign and Galois conjugacy, one of the
four exceptional numbers of Corollary 4.2.12 (`ConjFourExceptions β`). The paper stops at
`numRoots β ≤ 4` and then appeals to Corollary 4.2.12; here that appeal is part of the
statement. -/
theorem final_reduction_X2 {α : ℂ} (hαi : IsIntegral ℤ α)
    (hαm : α ∈ Complex.cyclotomicIntermediateField 84)
    (hhouse : house (α * zeta 5 + star α * zeta 5 ^ 4) < 76 / 33) :
    let β := α * zeta 5 + star α * zeta 5 ^ 4
    numRoots β ≤ 2 ∨ ConjFourExceptions β := by
  set β := α * zeta 5 + star α * zeta 5 ^ 4
  have hαst_i : IsIntegral ℤ (star α) := hαi.map (starRingEnd ℂ).toIntAlgHom
  have hβi : IsIntegral ℤ β :=
    (hαi.mul (isRootOfUnity_zeta (N := 5) (by norm_num)).isIntegral).add
      (hαst_i.mul (isRootOfUnity_zeta_pow 5 (by norm_num) 4).isIntegral)
  have hβm : β ∈ Complex.cyclotomicIntermediateField 420 :=
    add_mem (mul_mem (mem_420_of_mem_84 hαm) zeta5_mem_420)
      (mul_mem (mem_420_of_mem_84 (star_mem_cyclotomicIntermediateField hαm))
        (pow_mem zeta5_mem_420 4))
  have hβci : IsCyclotomicInt β := isCyclotomicInt_iff.mpr ⟨hβi, 420, by norm_num, hβm⟩
  have hβim : β.im = 0 := by
    have h4 : star (zeta 5) = zeta 5 ^ 4 := by
      rw [star_zeta]; apply inv_eq_of_mul_eq_one_right
      rw [← pow_succ', zeta_pow_self]
    have hst : star β = β := by
      simp only [β, star_add, star_mul', star_pow, h4, star_star]
      have h16 : zeta 5 ^ (4 * 4) = zeta 5 := by
        rw [zeta_pow_mod 5 16]; simp
      rw [← pow_mul, h16]; ring
    have := congr_arg Complex.im hst
    rw [Complex.star_def, Complex.conj_im] at this
    linarith
  have hβtr : IsTotallyReal β := isTotallyReal_of_mem_cyclotomic_of_im_zero hβm hβim
  have hαci : IsCyclotomicInt α := isCyclotomicInt_iff.mpr ⟨hαi, 84, by norm_num, hαm⟩
  by_cases hle2 : numRoots α ≤ 2
  · by_cases hβ2 : numRoots β ≤ 2
    · exact Or.inl hβ2
    have hβ3 : 3 ≤ numRoots β := by omega
    have hβ5 : numRoots β ≤ 5 := by
      have h1 : numRoots (α * zeta 5) = numRoots α := by
        rw [mul_comm]
        exact numRoots_mul_rootOfUnity hαci (isRootOfUnity_zeta (N := 5) (by norm_num))
      have h2 : numRoots (star α * zeta 5 ^ 4) = numRoots α := by
        rw [mul_comm, numRoots_mul_rootOfUnity hαci.star
          (isRootOfUnity_zeta_pow 5 (by norm_num) 4), numRoots_star hαci]
      have hadd := numRoots_add_le
        (hαci.mul (IsCyclotomicInt.of_isRootOfUnity
          (isRootOfUnity_zeta (N := 5) (by norm_num))))
        (hαci.star.mul (IsCyclotomicInt.of_isRootOfUnity
          (isRootOfUnity_zeta_pow 5 (by norm_num) 4)))
      dsimp only [β]
      omega
    exact Or.inr ((conjFourExceptions_or_le_house hβci hβtr hβ3 hβ5).resolve_right
        (not_le.mpr hhouse))
  · exfalso
    have hα3 : 3 ≤ numRoots α := by omega
    have hho_bound : ((Real.sqrt 5 + 1) / 2) * house α ≤ house β := by
      rw [house_eq_sup_cyclotomic hαm]
      obtain ⟨v, _, hv⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun v : (ZMod 84)ˣ => ‖Complex.cyclotomicRingHom 84 v α‖)
      rw [hv]
      obtain ⟨k, hk⟩ := exists_k_abs_re_mul_zeta5_ge (Complex.cyclotomicRingHom 84 v α)
      have hconj_val : Complex.cyclotomicRingHom 420 (crtUnit420 k v) β =
          ((2 * (Complex.cyclotomicRingHom 84 v α * zeta 5 ^ (k : ZMod 5).val).re : ℝ) : ℂ) := by
        dsimp only [β]
        rw [map_add, map_mul, map_mul, cHom420_crt_apply_84 k v hαm,
          cHom420_crt_apply_84 k v (star_mem_cyclotomicIntermediateField hαm),
          cHom420_crt_zeta5, cHom420_crt_zeta5_pow, ← cyclotomicRingHom_comm_star v hαm]
        have h4 : zeta 5 ^ ((k : ZMod 5).val * 4) = star (zeta 5 ^ (k : ZMod 5).val) := by
          rw [star_pow, star_zeta]
          have hinv : (zeta 5)⁻¹ = zeta 5 ^ 4 := by
            apply inv_eq_of_mul_eq_one_right; rw [← pow_succ', zeta_pow_self]
          rw [hinv, ← pow_mul, mul_comm]
        rw [h4, ← star_mul', Complex.star_def, Complex.add_conj]
      have hle_ho : ‖Complex.cyclotomicRingHom 420 (crtUnit420 k v) β‖ ≤ house β := by
        rw [house_eq_sup_cyclotomic hβm]
        exact Finset.le_sup' (fun u : (ZMod 420)ˣ => ‖Complex.cyclotomicRingHom 420 u β‖)
          (Finset.mem_univ _)
      rw [hconj_val, Complex.norm_real, Real.norm_eq_abs] at hle_ho
      linarith
    have hs5 : (2236 / 1000 : ℝ) < Real.sqrt 5 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2236 / 1000)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hho_lt : house α < 3 / 2 := by nlinarith [house_nonneg α]
    have hM_lt : normTrace α < 9 / 4 := by
      have hle := normTrace_le_house_sq hαci.isAlgebraic
      have h0 : 0 ≤ house α := house_nonneg α
      nlinarith
    obtain ⟨r, i, j, hi, hj, hij, hα_eq, _⟩ := field84_eq_of_normTrace_lt_nine_fourths hαi hαm
        hM_lt hα3
    have hgt := case82_house_gt r i j hi hj hij
    rw [← hα_eq] at hgt
    linarith

/-! ### Section 8.4: the case `X = 3`, `p = 5`, `λ ≠ 0` -/

private lemma r84Nat_eq_twenty_dvd_12 (d : Fin 84) (h : r84Nat d.val = 20) :
    12 ∣ d.val ∧ d.val ≠ 0 := by
  have hfin : ∀ x : Fin 84, r84Nat x.val = 20 → 12 ∣ x.val ∧ x.val ≠ 0 := by decide
  exact hfin d h

private lemma exists_unit_84_mul_12 (k : Fin 7) (hk : k ≠ 0) :
    ∃ v : (ZMod 84)ˣ, ((v : ZMod 84).val * (12 * k.val)) % 84 = 12 := by
  let us : List ℕ := [1, 5, 11, 13, 17, 19, 23, 25, 29, 31, 37, 41,
    43, 47, 53, 55, 59, 61, 65, 67, 71, 73, 79, 83]
  have hcop : ∀ n ∈ us, Nat.Coprime n 84 ∧ n < 84 := by decide
  have hex : ∀ x : Fin 7, x ≠ 0 → us.any (fun n => n * (12 * x.val) % 84 == 12) = true := by
    decide
  obtain ⟨n, hn_mem, hn_eq⟩ := List.any_eq_true.mp (hex k hk)
  obtain ⟨hnc, hnlt⟩ := hcop n hn_mem
  refine ⟨ZMod.unitOfCoprime n hnc, ?_⟩
  rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast, Nat.mod_eq_of_lt hnlt]
  exact beq_iff_eq.mp hn_eq

private lemma finalReductionCases_sub_star_eq (a : ℂ) :
    a - star a = ((2 * a.im : ℝ) : ℂ) * Complex.I := by
  apply Complex.ext
  · simp only [Complex.sub_re, Complex.star_def, Complex.conj_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  · simp only [Complex.sub_im, Complex.star_def, Complex.conj_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring

private lemma finalReductionCases_zeta5_sums :
    zeta 5 + zeta 5 ^ 2 = ((-1 / 2 : ℝ) : ℂ) +
      ((Real.sqrt (5 + 2 * Real.sqrt 5) / 2 : ℝ) : ℂ) * Complex.I ∧
    zeta 5 ^ 4 + zeta 5 ^ 3 = ((-1 / 2 : ℝ) : ℂ) -
      ((Real.sqrt (5 + 2 * Real.sqrt 5) / 2 : ℝ) : ℂ) * Complex.I := by
  set C := Real.sqrt (5 + 2 * Real.sqrt 5)
  have hC_sq : C ^ 2 = 5 + 2 * Real.sqrt 5 := Real.sq_sqrt (by positivity)
  have h5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsin_sum : Real.sin (2 * Real.pi / 5) + Real.sin (4 * Real.pi / 5) = C / 2 := by
    have hs1sq := sin_two_pi_div_five_sq
    have hs2sq := sin_four_pi_div_five_sq
    have hs1p : 0 < Real.sin (2 * Real.pi / 5) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    have hs2p : 0 < Real.sin (4 * Real.pi / 5) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    have hprod_sq : (Real.sin (2 * Real.pi / 5) * Real.sin (4 * Real.pi / 5)) ^ 2 =
        (Real.sqrt 5 / 4) ^ 2 := by
      rw [mul_pow, hs1sq, hs2sq]; nlinarith
    have hprod : Real.sin (2 * Real.pi / 5) * Real.sin (4 * Real.pi / 5) = Real.sqrt 5 / 4 := by
      have hp1 : 0 ≤ Real.sin (2 * Real.pi / 5) * Real.sin (4 * Real.pi / 5) := by positivity
      have hp2 : 0 ≤ Real.sqrt 5 / 4 := by positivity
      nlinarith
    have hsq : (Real.sin (2 * Real.pi / 5) + Real.sin (4 * Real.pi / 5)) ^ 2 = (C / 2) ^ 2 := by
      rw [add_sq, mul_assoc, hprod, hs1sq, hs2sq, div_pow, hC_sq]; ring
    have hp1 : 0 ≤ Real.sin (2 * Real.pi / 5) + Real.sin (4 * Real.pi / 5) := by positivity
    have hp2 : 0 ≤ C / 2 := by positivity
    nlinarith
  have hz5_12 : zeta 5 + zeta 5 ^ 2 = ((-1 / 2 : ℝ) : ℂ) + ((C / 2 : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext
    · simp only [add_re, mul_re, I_re, I_im, ofReal_re, ofReal_im, mul_zero, mul_one, sub_zero,
        add_zero]
      have h1 : (zeta 5).re = Real.cos (2 * Real.pi / 5) := by
        simpa using re_zeta_pow (N := 5) (by norm_num) 1
      have h2 : (zeta 5 ^ 2).re = Real.cos (4 * Real.pi / 5) := by
        have := re_zeta_pow (N := 5) (by norm_num) 2; convert this using 2; ring
      rw [h1, h2, cos_two_pi_div_five, cos_four_pi_div_five]; ring
    · simp only [add_im, mul_im, I_re, I_im, ofReal_re, ofReal_im, mul_zero, mul_one, add_zero,
        zero_add]
      have h1 : (zeta 5).im = Real.sin (2 * Real.pi / 5) := by
        simpa using im_zeta_pow (N := 5) (by norm_num) 1
      have h2 : (zeta 5 ^ 2).im = Real.sin (4 * Real.pi / 5) := by
        have := im_zeta_pow (N := 5) (by norm_num) 2; convert this using 2; ring
      rw [h1, h2, hsin_sum]
  have hz5_43 : zeta 5 ^ 4 + zeta 5 ^ 3 = ((-1 / 2 : ℝ) : ℂ) - ((C / 2 : ℝ) : ℂ) * Complex.I := by
    have h4 : star (zeta 5) = zeta 5 ^ 4 := by
      rw [star_zeta]; apply inv_eq_of_mul_eq_one_right; rw [← pow_succ', zeta_pow_self]
    have h3 : star (zeta 5 ^ 2) = zeta 5 ^ 3 := by
      rw [star_pow, h4, ← pow_mul, zeta_pow_mod 5 8]
    have hst := congr_arg star hz5_12
    rw [star_add, h4, h3, star_add, star_mul', Complex.star_def, Complex.conj_I,
      Complex.conj_ofReal, Complex.conj_ofReal] at hst
    linear_combination hst
  exact ⟨hz5_12, hz5_43⟩

/-- For each automorphism `σ` of `ℚ(ζ₈₄)`,
`|Re σ(α)| + √(5 + 2 √5) * |Im σ(α)| ≤ house (α + (α - ᾱ)(ζ₅ + ζ₅²))`. -/
private lemma finalReductionCases_X3_pointwise_bound {α : ℂ}
    (hαm : α ∈ Complex.cyclotomicIntermediateField 84) (v : (ZMod 84)ˣ) :
    |(Complex.cyclotomicRingHom 84 v α).re| +
      Real.sqrt (5 + 2 * Real.sqrt 5) * |(Complex.cyclotomicRingHom 84 v α).im| ≤
      house (α + (α - star α) * (zeta 5 + zeta 5 ^ 2)) := by
  set β := α + (α - star α) * (zeta 5 + zeta 5 ^ 2)
  set C := Real.sqrt (5 + 2 * Real.sqrt 5)
  have hβm : β ∈ Complex.cyclotomicIntermediateField 420 :=
    add_mem (mem_420_of_mem_84 hαm)
      (mul_mem (sub_mem (mem_420_of_mem_84 hαm)
        (mem_420_of_mem_84 (star_mem_cyclotomicIntermediateField hαm)))
        (add_mem zeta5_mem_420 (pow_mem zeta5_mem_420 2)))
  obtain ⟨hz5_12, hz5_43⟩ := finalReductionCases_zeta5_sums
  set a := Complex.cyclotomicRingHom 84 v α
  have ha_def : Complex.cyclotomicRingHom 84 v α = a := rfl
  have hasub : a - star a = ((2 * a.im : ℝ) : ℂ) * Complex.I :=
    finalReductionCases_sub_star_eq a
  have ha_eq : a = (a.re : ℂ) + (a.im : ℂ) * Complex.I := (Complex.re_add_im a).symm
  let k4 : (ZMod 5)ˣ := ZMod.unitOfCoprime 4 (by norm_num)
  have hk4 : (k4 : ZMod 5).val = 4 := by
    rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast]
  have h1v : ((1 : (ZMod 5)ˣ) : ZMod 5).val = 1 := by decide
  have hconj1 : Complex.cyclotomicRingHom 420 (crtUnit420 1 v) β =
      ((a.re - C * a.im : ℝ) : ℂ) := by
    dsimp only [β]
    rw [map_add, map_mul, map_sub, map_add, cHom420_crt_apply_84 1 v hαm,
      cHom420_crt_apply_84 1 v (star_mem_cyclotomicIntermediateField hαm),
      cHom420_crt_zeta5, cHom420_crt_zeta5_pow, h1v, pow_one, one_mul,
      ← cyclotomicRingHom_comm_star v hαm, ha_def, hasub, hz5_12]
    conv_lhs => arg 1; rw [ha_eq]
    push_cast; linear_combination ((a.im : ℂ) * C) * Complex.I_sq
  have hconj4 : Complex.cyclotomicRingHom 420 (crtUnit420 k4 v) β =
      ((a.re + C * a.im : ℝ) : ℂ) := by
    dsimp only [β]
    rw [map_add, map_mul, map_sub, map_add, cHom420_crt_apply_84 k4 v hαm,
      cHom420_crt_apply_84 k4 v (star_mem_cyclotomicIntermediateField hαm),
      cHom420_crt_zeta5, cHom420_crt_zeta5_pow, hk4]
    have h8 : zeta 5 ^ (4 * 2) = zeta 5 ^ 3 := by rw [zeta_pow_mod 5 8]
    rw [h8, ← cyclotomicRingHom_comm_star v hαm, ha_def, hasub, hz5_43]
    conv_lhs => arg 1; rw [ha_eq]
    push_cast; linear_combination -((a.im : ℂ) * C) * Complex.I_sq
  have hle1 : |a.re - C * a.im| ≤ house β := by
    have h := Finset.le_sup' (fun u : (ZMod 420)ˣ => ‖Complex.cyclotomicRingHom 420 u β‖)
      (Finset.mem_univ (crtUnit420 1 v))
    rw [← house_eq_sup_cyclotomic hβm, hconj1, Complex.norm_real, Real.norm_eq_abs] at h
    exact h
  have hle4 : |a.re + C * a.im| ≤ house β := by
    have h := Finset.le_sup' (fun u : (ZMod 420)ˣ => ‖Complex.cyclotomicRingHom 420 u β‖)
      (Finset.mem_univ (crtUnit420 k4 v))
    rw [← house_eq_sup_cyclotomic hβm, hconj4, Complex.norm_real, Real.norm_eq_abs] at h
    exact h
  have hmax : |a.re| + |C * a.im| = max |a.re - C * a.im| |a.re + C * a.im| := by
    rcases le_total 0 a.re with hu | hu <;> rcases le_total 0 (C * a.im) with hv | hv
    · rw [abs_of_nonneg hu, abs_of_nonneg hv,
        show |a.re + C * a.im| = a.re + C * a.im from abs_of_nonneg (by linarith),
        max_eq_right (abs_le.mpr ⟨by linarith, by linarith⟩)]
    · rw [abs_of_nonneg hu, abs_of_nonpos hv,
        show |a.re - C * a.im| = a.re - C * a.im from abs_of_nonneg (by linarith),
        max_eq_left (abs_le.mpr ⟨by linarith, by linarith⟩)]; ring
    · rw [abs_of_nonpos hu, abs_of_nonneg hv,
        show |a.re - C * a.im| = -(a.re - C * a.im) from abs_of_nonpos (by linarith),
        max_eq_left (abs_le.mpr ⟨by linarith, by linarith⟩)]; ring
    · rw [abs_of_nonpos hu, abs_of_nonpos hv,
        show |a.re + C * a.im| = -(a.re + C * a.im) from abs_of_nonpos (by linarith),
        max_eq_right (abs_le.mpr ⟨by linarith, by linarith⟩)]; ring
  have hC_pos : 0 < C := Real.sqrt_pos.mpr (by positivity)
  rw [abs_mul, abs_of_pos hC_pos] at hmax
  rw [hmax]; exact max_le hle1 hle4

/-- Section 8.4 when `α - ᾱ` is a root of unity. -/
private lemma finalReductionCases_X3_lam_le_one_contra {α : ℂ} (hαi : IsIntegral ℤ α)
    (hαm : α ∈ Complex.cyclotomicIntermediateField 84) (hαr : α ≠ star α)
    (hhouse : house (α + (α - star α) * (zeta 5 + zeta 5 ^ 2)) < 76 / 33)
    (hlam1 : numRoots (α - star α) ≤ 1) : False := by
  set β := α + (α - star α) * (zeta 5 + zeta 5 ^ 2)
  set C := Real.sqrt (5 + 2 * Real.sqrt 5)
  have hα0 : α ≠ 0 := fun h0 => hαr (by rw [h0, star_zero])
  have hs5_lo : (2236 / 1000 : ℝ) < Real.sqrt 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2236 / 1000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hC_lo : (3077 / 1000 : ℝ) < C := by
    have : (3077 / 1000 : ℝ) ^ 2 < 5 + 2 * Real.sqrt 5 := by nlinarith
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3077 / 1000)]
    exact Real.sqrt_lt_sqrt (by norm_num) this
  have hlam_i : IsIntegral ℤ (α - star α) := hαi.sub (hαi.map (starRingEnd ℂ).toIntAlgHom)
  have hlam_m : α - star α ∈ Complex.cyclotomicIntermediateField 84 :=
    sub_mem hαm (star_mem_cyclotomicIntermediateField hαm)
  have hlam_ci : IsCyclotomicInt (α - star α) :=
    isCyclotomicInt_iff.mpr ⟨hlam_i, 84, by norm_num, hlam_m⟩
  have hlam_eq1 : numRoots (α - star α) = 1 := by
    have := numRoots_pos_of_ne_zero hlam_ci (sub_ne_zero.mpr hαr); omega
  have hru : IsRootOfUnity (α - star α) := (numRoots_eq_one_iff hlam_ci).mp hlam_eq1
  have hpmI : α - star α = Complex.I ∨ α - star α = -Complex.I := by
    have hre : (α - star α).re = 0 := by simp
    have hnorm : ‖α - star α‖ = 1 := by
      obtain ⟨n, hn, hpow⟩ := isRootOfUnity_iff.mp hru
      have : ‖α - star α‖ ^ n = 1 := by rw [← norm_pow, hpow, norm_one]
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn.ne').mp this
    have him_sq : (α - star α).im ^ 2 = 1 := by
      have h1 : Complex.normSq (α - star α) = ‖α - star α‖ ^ 2 := Complex.normSq_eq_norm_sq _
      rw [Complex.normSq_apply, hnorm, hre] at h1; nlinarith only [h1]
    rcases sq_eq_one_iff.mp him_sq with hi | hi
    · left; exact Complex.ext (by rw [hre]; simp) (by rw [hi]; simp)
    · right; exact Complex.ext (by rw [hre]; simp) (by rw [hi]; simp)
  have hlt1 : ∀ v : (ZMod 84)ˣ, ‖Complex.cyclotomicRingHom 84 v α‖ ^ 2 < 1 := by
    intro v
    set a := Complex.cyclotomicRingHom 84 v α
    have haim : |a.im| = 1 / 2 := by
      have h1 : a - star a = Complex.cyclotomicRingHom 84 v (α - star α) := by
        rw [map_sub, cyclotomicRingHom_comm_star v hαm]
      have hI_sq : (Complex.cyclotomicRingHom 84 v (α - star α)) ^ 2 = -1 := by
        rw [← map_pow]
        rcases hpmI with h | h <;> rw [h] <;> simp [Complex.I_sq]
      have hnorm1 : ‖a - star a‖ = 1 := by
        rw [h1]
        have hns : ‖Complex.cyclotomicRingHom 84 v (α - star α)‖ ^ 2 = 1 := by
          rw [← norm_pow, hI_sq, norm_neg, norm_one]
        nlinarith only [hns, norm_nonneg (Complex.cyclotomicRingHom 84 v (α - star α))]
      rw [finalReductionCases_sub_star_eq a, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hnorm1
      linarith
    have hre_lt : |a.re| < 77 / 100 := by
      have h1 := finalReductionCases_X3_pointwise_bound hαm v
      rw [haim] at h1
      nlinarith only [h1, hC_lo, hhouse]
    have hnsq : ‖a‖ ^ 2 = a.re ^ 2 + a.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    rw [hnsq, ← sq_abs a.re, ← sq_abs a.im, haim]
    nlinarith only [hre_lt, abs_nonneg a.re]
  have hM_lt1 : normTrace α < 1 := by
    have hcard84 : Fintype.card (ZMod 84)ˣ = 24 := by
      rw [ZMod.card_units_eq_totient]; decide
    rw [normTrace_eq_avg_cyclotomic (n := 84) hαm, hcard84]
    have hsum : ∑ v : (ZMod 84)ˣ, ‖Complex.cyclotomicRingHom 84 v α‖ ^ 2 < 24 := by
      calc ∑ v : (ZMod 84)ˣ, ‖Complex.cyclotomicRingHom 84 v α‖ ^ 2
          < ∑ _v : (ZMod 84)ˣ, (1 : ℝ) :=
            Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun v _ => hlt1 v)
        _ = 24 := by simp [hcard84]
    linarith
  linarith [one_le_normTrace_of_ne_zero hαi hα0]

/-- `normTrace α + (2 + √5) / 2 * normTrace (α - ᾱ) ≤ (house (α + (α - ᾱ)(ζ₅ + ζ₅²)))²`, by
averaging the square of `finalReductionCases_X3_pointwise_bound` over `σ`. -/
private lemma finalReductionCases_X3_avg_ineq {α : ℂ}
    (hαm : α ∈ Complex.cyclotomicIntermediateField 84) :
    normTrace α + ((2 + Real.sqrt 5) / 2) * normTrace (α - star α) ≤
      house (α + (α - star α) * (zeta 5 + zeta 5 ^ 2)) ^ 2 := by
  set β := α + (α - star α) * (zeta 5 + zeta 5 ^ 2)
  set C := Real.sqrt (5 + 2 * Real.sqrt 5)
  have hC_sq : C ^ 2 = 5 + 2 * Real.sqrt 5 := Real.sq_sqrt (by positivity)
  have hlam_m : α - star α ∈ Complex.cyclotomicIntermediateField 84 :=
    sub_mem hαm (star_mem_cyclotomicIntermediateField hαm)
  have hcard84 : Fintype.card (ZMod 84)ˣ = 24 := by
    rw [ZMod.card_units_eq_totient]; decide
  rw [normTrace_eq_avg_cyclotomic (n := 84) hαm,
    normTrace_eq_avg_cyclotomic (n := 84) hlam_m, hcard84]
  have hpt_sq : ∀ v : (ZMod 84)ˣ,
      ‖Complex.cyclotomicRingHom 84 v α‖ ^ 2 +
      ((2 + Real.sqrt 5) / 2) * ‖Complex.cyclotomicRingHom 84 v (α - star α)‖ ^ 2 ≤
      house β ^ 2 := by
    intro v
    set a := Complex.cyclotomicRingHom 84 v α
    have h1 : Complex.cyclotomicRingHom 84 v (α - star α) = a - star a := by
      rw [map_sub, cyclotomicRingHom_comm_star v hαm]
    rw [h1]
    have hna : ‖a‖ ^ 2 = a.re ^ 2 + a.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hnas : ‖a - star a‖ ^ 2 = 4 * a.im ^ 2 := by
      rw [finalReductionCases_sub_star_eq a, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, sq_abs]; ring
    rw [hna, hnas]
    have hptv := finalReductionCases_X3_pointwise_bound hαm v
    have h0 : 0 ≤ |a.re| + C * |a.im| := by positivity
    have hsq := sq_le_sq₀ h0 (house_nonneg β) |>.mpr hptv
    rw [add_sq, sq_abs, mul_pow, hC_sq, sq_abs] at hsq
    have hcross : 0 ≤ 2 * |a.re| * (C * |a.im|) := by positivity
    nlinarith only [hsq, hcross]
  have hsum : ∑ v : (ZMod 84)ˣ, (‖Complex.cyclotomicRingHom 84 v α‖ ^ 2 +
      ((2 + Real.sqrt 5) / 2) * ‖Complex.cyclotomicRingHom 84 v (α - star α)‖ ^ 2) ≤
      24 * house β ^ 2 := by
    calc _ ≤ ∑ _v : (ZMod 84)ˣ, house β ^ 2 := Finset.sum_le_sum (fun v _ => hpt_sq v)
      _ = 24 * house β ^ 2 := by simp [hcard84]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  norm_num at hsum ⊢; linarith

/-- Section 8.4 when `numRoots α = 2` and `normTrace α < 11 / 6`, so that `α` is a root of unity
times a Galois conjugate of `1 + ζ₇`. -/
private lemma finalReductionCases_X3_numRoots_two_contra {α : ℂ} (hαi : IsIntegral ℤ α)
    (hαm : α ∈ Complex.cyclotomicIntermediateField 84) (hαr : α ≠ star α)
    (hhouse : house (α + (α - star α) * (zeta 5 + zeta 5 ^ 2)) < 76 / 33)
    (h2 : numRoots α = 2) (hMα_lt : normTrace α < 11 / 6) : False := by
  set β := α + (α - star α) * (zeta 5 + zeta 5 ^ 2)
  have hα0 : α ≠ 0 := fun h0 => hαr (by rw [h0, star_zero])
  have hM_53 : normTrace α = 5 / 3 := by
    rcases field84_normTrace_of_numRoots_eq_two hαi hαm h2 with h | h | h <;> linarith
  obtain ⟨a, b, hα_ab⟩ := exists_two_zeta84_of_numRoots_le_two_mem_84 hαi hαm hα0 h2.le
  have h24 := twenty_four_mul_normTrace_evalTerms84 [(1, a.val), (1, b.val)] (by simp)
  have heval : evalTerms84 [(1, a.val), (1, b.val)] = α := by
    rw [hα_ab]; simp [evalTerms84_cons, evalTerms84_nil]
  rw [heval, hM_53, ← m24TwoNat_eq a.val b.val b.isLt] at h24
  have hr20 : r84Nat ((a.val + 84 - b.val) % 84) = 20 := by
    have hm40 : m24TwoNat a.val b.val = 40 := by
      have : ((m24TwoNat a.val b.val : ℕ) : ℝ) = 40 := by
        rw [← Int.cast_natCast, ← h24]; norm_num
      exact_mod_cast this
    rw [m24TwoNat] at hm40
    have hmod : r84Nat ((a.val + 84 - b.val) % 84) = r84Nat (a.val + 84 - b.val) := by
      have h4 : (a.val + 84 - b.val) % 84 % 4 = (a.val + 84 - b.val) % 4 := by omega
      have h3 : (a.val + 84 - b.val) % 84 % 3 = (a.val + 84 - b.val) % 3 := by omega
      have h7 : (a.val + 84 - b.val) % 84 % 7 = (a.val + 84 - b.val) % 7 := by omega
      simp only [r84Nat, h4, h3, h7]
    rw [hmod]; omega
  obtain ⟨hd12, hne0⟩ := r84Nat_eq_twenty_dvd_12
    ⟨(a.val + 84 - b.val) % 84, Nat.mod_lt _ (by norm_num)⟩ hr20
  obtain ⟨k_nat, hk_eq⟩ := hd12
  dsimp only at hk_eq hne0
  have hk_lt7 : k_nat < 7 := by
    have : (a.val + 84 - b.val) % 84 < 84 := Nat.mod_lt _ (by norm_num)
    omega
  have hk_ne0 : k_nat ≠ 0 := by omega
  let k : Fin 7 := ⟨k_nat, hk_lt7⟩
  have ha_mod : a.val = (b.val + 12 * k.val) % 84 := by
    have := a.isLt; have := b.isLt; dsimp only [k]; omega
  have hα_prod : α = zeta 84 ^ b.val * (1 + zeta 7 ^ k.val) := by
    rw [hα_ab, ha_mod, ← zeta_pow_mod, pow_add, zeta7_eq_zeta84, ← zeta_pow_mod]
    ring
  obtain ⟨v, hv⟩ := exists_unit_84_mul_12 k (fun h0 => hk_ne0 (congr_arg Fin.val h0))
  set r' : Fin 84 := ⟨((v : ZMod 84).val * b.val) % 84, Nat.mod_lt _ (by norm_num)⟩
  have hα'_eq : Complex.cyclotomicRingHom 84 v α = zeta 84 ^ r'.val * (1 + zeta 7) := by
    rw [hα_prod, map_mul, map_add, map_one, cyclotomicRingHom_zeta_pow, zeta_pow_mod]
    have hz7 : Complex.cyclotomicRingHom 84 v (zeta 7 ^ k.val) = zeta 7 := by
      rw [zeta7_eq_zeta84, cyclotomicRingHom_zeta_pow, zeta_pow_mod]
      have hmod : ((v : ZMod 84).val * (12 * k.val % 84)) % 84 = 12 := by
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, hv]
      rw [hmod]
      have h12 := zeta7_eq_zeta84 1
      simp only [pow_one, mul_one, show (12 : ℕ) % 84 = 12 by norm_num] at h12
      exact h12.symm
    rw [hz7]
  have hβ'_eq : Complex.cyclotomicRingHom 420 (crtUnit420 1 v) β =
      (zeta 84 ^ r'.val * (1 + zeta 7)) +
      ((zeta 84 ^ r'.val * (1 + zeta 7)) - star (zeta 84 ^ r'.val * (1 + zeta 7))) *
        (zeta 5 + zeta 5 ^ 2) := by
    dsimp only [β]
    rw [map_add, map_mul, map_sub, map_add, cHom420_crt_apply_84 1 v hαm,
      cHom420_crt_apply_84 1 v (star_mem_cyclotomicIntermediateField hαm),
      cHom420_crt_zeta5, cHom420_crt_zeta5_pow, ← cyclotomicRingHom_comm_star v hαm, hα'_eq]
    have h1v : ((1 : (ZMod 5)ˣ) : ZMod 5).val = 1 := by decide
    rw [h1v, pow_one, one_mul]
  have hα'_ne : zeta 84 ^ r'.val * (1 + zeta 7) ≠ star (zeta 84 ^ r'.val * (1 + zeta 7)) := by
    rw [← hα'_eq, cyclotomicRingHom_comm_star v hαm]
    intro heq; apply hαr
    have := congr_arg (Complex.cyclotomicRingHom 84 v⁻¹) heq
    rw [← cyclotomicRingHom_mul_apply v⁻¹ v hαm,
      ← cyclotomicRingHom_mul_apply v⁻¹ v (star_mem_cyclotomicIntermediateField hαm),
      inv_mul_cancel, cyclotomicRingHom_one_apply hαm,
      cyclotomicRingHom_one_apply (star_mem_cyclotomicIntermediateField hαm)] at this
    exact this
  have hgt := case84_two_house_gt r' hα'_ne
  dsimp only at hgt
  have hβi : IsIntegral ℤ β :=
    hαi.add ((hαi.sub (hαi.map (starRingEnd ℂ).toIntAlgHom)).mul
      ((isRootOfUnity_zeta (N := 5) (by norm_num)).isIntegral.add
        (isRootOfUnity_zeta_pow 5 (by norm_num) 2).isIntegral))
  rw [← hβ'_eq, house_cyclotomicRingHom _ hβi.tower_top.isAlgebraic] at hgt
  linarith

/-- **Section 8.4 (`X = 3`, `p = 5`, `λ ≠ 0`).** There is no `α ∈ ℤ[ζ₈₄]` with `α ≠ ᾱ` such
that `β = α + (α - ᾱ)(ζ₅ + ζ₅²)` has `house β < 76 / 33`. -/
theorem final_reduction_X3_lam_ne0 {α : ℂ} (hαi : IsIntegral ℤ α)
    (hαm : α ∈ Complex.cyclotomicIntermediateField 84) (hαr : α ≠ star α)
    (hhouse : house (α + (α - star α) * (zeta 5 + zeta 5 ^ 2)) < 76 / 33) : False := by
  set β := α + (α - star α) * (zeta 5 + zeta 5 ^ 2)
  have hα0 : α ≠ 0 := fun h0 => hαr (by rw [h0, star_zero])
  have hs5_lo : (2236 / 1000 : ℝ) < Real.sqrt 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2236 / 1000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hlam_i : IsIntegral ℤ (α - star α) := hαi.sub (hαi.map (starRingEnd ℂ).toIntAlgHom)
  have hlam_m : α - star α ∈ Complex.cyclotomicIntermediateField 84 :=
    sub_mem hαm (star_mem_cyclotomicIntermediateField hαm)
  by_cases hlam1 : numRoots (α - star α) ≤ 1
  · exact finalReductionCases_X3_lam_le_one_contra hαi hαm hαr hhouse hlam1
  · have hlam2 : 2 ≤ numRoots (α - star α) := by omega
    have hM_lam : (5 / 3 : ℝ) ≤ normTrace (α - star α) :=
      five_thirds_le_normTrace_of_two_le_numRoots_84 hlam_i hlam_m hlam2
    have havg_ineq := finalReductionCases_X3_avg_ineq hαm
    have hMα_lt : normTrace α < 11 / 6 := by
      have hho_sq : house β ^ 2 < (76 / 33 : ℝ) ^ 2 := by
        nlinarith only [hhouse, house_nonneg β]
      nlinarith only [havg_ineq, hM_lam, hs5_lo, hho_sq]
    have hαci : IsCyclotomicInt α := isCyclotomicInt_iff.mpr ⟨hαi, 84, by norm_num, hαm⟩
    have hα_le2 : numRoots α ≤ 2 := by
      by_contra h3; push Not at h3
      linarith [two_le_normTrace_of_three_le_numRoots_84 hαi hαm h3]
    have hα_pos : 0 < numRoots α := numRoots_pos_of_ne_zero hαci hα0
    have h12 : numRoots α = 1 ∨ numRoots α = 2 := by omega
    rcases h12 with h1 | h2
    · obtain ⟨r, rfl⟩ :=
        exists_zeta84_of_isRootOfUnity_mem_84 ((numRoots_eq_one_iff hαci).mp h1) hαm
      have hi1 : zeta 84 ^ r.val - star (zeta 84 ^ r.val) ≠ Complex.I := by
        intro heq; apply hlam1
        have hru : IsRootOfUnity Complex.I :=
          isRootOfUnity_iff.mpr ⟨4, by norm_num, by simp [Complex.I_pow_four]⟩
        rw [heq]; exact ((numRoots_eq_one_iff (IsCyclotomicInt.of_isRootOfUnity hru)).mpr hru).le
      have hi2 : zeta 84 ^ r.val - star (zeta 84 ^ r.val) ≠ -Complex.I := by
        intro heq; apply hlam1
        have hru : IsRootOfUnity (-Complex.I) := isRootOfUnity_iff.mpr ⟨4, by norm_num, by
          rw [neg_pow]; norm_num [Complex.I_pow_four]⟩
        rw [heq]; exact ((numRoots_eq_one_iff (IsCyclotomicInt.of_isRootOfUnity hru)).mpr hru).le
      linarith [case84_one_house_gt r hαr hi1 hi2]
    · exact finalReductionCases_X3_numRoots_two_contra hαi hαm hαr hhouse h2 hMα_lt

end Papers.arxiv_1004_0665
