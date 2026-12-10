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

public import Papers.arxiv_1004_0665.VanishingSums.RealFiveRoots

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum

/-!
# The exceptional numbers of Theorem 4.2.10 and their houses

This file prepares the proofs of Theorem 4.2.10 and Corollary 4.2.12 of Calegari, Morrison,
Snyder, *Cyclotomic integers, fusion categories, and subfactors* (arXiv:1004.0665v2). It defines
the ten real numbers listed in Theorem 4.2.10, identifies some of them with the sums of roots of
unity that occur in Lemma 4.1.3, shows that the other exceptional Galois orbits of Lemma 4.1.3
have house larger than `4 cos(2π/7)`, treats sums of the form `±(1 + ω + ω⁻¹)`, and deduces the
conclusion of Corollary 4.2.12 from that of Theorem 4.2.10.

## Main definitions

* `exc1`, ..., `exc10`: the ten real numbers of Theorem 4.2.10, in increasing order, from
  `(√3 + √7)/2 ≈ 2.1889` to `2 cos(11π/42) + 2 cos(13π/42) ≈ 2.4870`.
* `ConjTenExceptions β`: `β` or `-β` is Galois conjugate to one of `exc1`, ..., `exc10`.
* `ConjFourExceptions β`: `β` or `-β` is Galois conjugate to one of `exc1`, ..., `exc4`, the
  numbers of Corollary 4.2.12.

## Main results

* `gamma7b_eq_exc1`: `ζ₈₄⁻⁹ + ζ₈₄⁻⁷ + ζ₈₄³ + ζ₈₄²⁷ = (√3 + √7)/2`.
* `eta3_eq_exc7`: `ζ₁₂ + ζ₂₀ + ζ₂₀¹⁷ = 2 cos(π/30) + 2 cos(13π/30)`.
* `house_gamma7a_gt`, `house_one_add_eta3_gt`, `house_one_add_gamma7a_gt`,
  `house_one_add_gamma7b_gt`, `house_gamma8d_gt`, `house_gamma8e_gt`, and the variants for the
  negatives: the remaining exceptional numbers of items (7) and (8) of Lemma 4.1.3 have house
  larger than `4 cos(2π/7)`.
* `one_add_rootOfUnity_add_inv_classification`: if `β = ±(1 + ω + ω⁻¹)` has `numRoots β = 3`,
  then `4 cos(2π/7) ≤ house β` or `ConjTenExceptions β` (item (3) of Lemma 4.1.3, as needed for
  Theorem 4.2.10).
* `conjFourExceptions_or_le_house_of_cases`: the conclusion of Theorem 4.2.10 implies that of
  Corollary 4.2.12 when `numRoots β ≥ 3`.

## Implementation notes

The paper states the third alternative of Theorem 4.2.10 as "a conjugate of `β` is one of the
following numbers". The hypotheses are invariant under `β ↦ -β`, but the list is not (`1 + √2`
and `1 + 2 cos(2π/7)` are not conjugate to their negatives), so `ConjTenExceptions` and
`ConjFourExceptions` allow `β` or `-β`.
-/

public section

open scoped BigOperators ComplexConjugate Real
open Complex

namespace Papers.arxiv_1004_0665

/-! ### The ten exceptional real numbers of Theorem 4.2.10 -/

/-- First exceptional real number of Theorem 4.2.10: `(√3 + √7) / 2`. -/
noncomputable def exc1 : ℝ := (Real.sqrt 3 + Real.sqrt 7) / 2

/-- Second exceptional real number of Theorem 4.2.10: `√5`. -/
noncomputable def exc2 : ℝ := Real.sqrt 5

/-- Third exceptional real number of Theorem 4.2.10: `1 + 2 cos(2π/7)`. -/
noncomputable def exc3 : ℝ := 1 + 2 * Real.cos (2 * Real.pi / 7)

/-- Fourth exceptional real number of Theorem 4.2.10: `(1 + √5) / √2`. -/
noncomputable def exc4 : ℝ := (1 + Real.sqrt 5) / Real.sqrt 2

/-- Fifth exceptional real number of Theorem 4.2.10: `1 + 2 cos(4π/13) + 2 cos(6π/13)`. -/
noncomputable def exc5 : ℝ := 1 + 2 * Real.cos (4 * Real.pi / 13) + 2 * Real.cos (6 * Real.pi / 13)

/-- Sixth exceptional real number of Theorem 4.2.10: `1 + 2 cos(2π/11) + 2 cos(6π/11)`. -/
noncomputable def exc6 : ℝ := 1 + 2 * Real.cos (2 * Real.pi / 11) + 2 * Real.cos (6 * Real.pi / 11)

/-- Seventh exceptional real number of Theorem 4.2.10: `2 cos(π/30) + 2 cos(13π/30)`. -/
noncomputable def exc7 : ℝ := 2 * Real.cos (Real.pi / 30) + 2 * Real.cos (13 * Real.pi / 30)

/-- Eighth exceptional real number of Theorem 4.2.10: `1 + √2`. -/
noncomputable def exc8 : ℝ := 1 + Real.sqrt 2

/-- Ninth exceptional real number of Theorem 4.2.10: `√6`. -/
noncomputable def exc9 : ℝ := Real.sqrt 6

/-- Tenth exceptional real number of Theorem 4.2.10: `2 cos(11π/42) + 2 cos(13π/42)`. -/
noncomputable def exc10 : ℝ := 2 * Real.cos (11 * Real.pi / 42) + 2 * Real.cos (13 * Real.pi / 42)

lemma exc1_def : exc1 = (Real.sqrt 3 + Real.sqrt 7) / 2 := by rfl

lemma exc2_def : exc2 = Real.sqrt 5 := by rfl

lemma exc3_def : exc3 = 1 + 2 * Real.cos (2 * Real.pi / 7) := by rfl

lemma exc4_def : exc4 = (1 + Real.sqrt 5) / Real.sqrt 2 := by rfl

lemma exc5_def : exc5 = 1 + 2 * Real.cos (4 * Real.pi / 13) + 2 * Real.cos (6 * Real.pi / 13) := by
  rfl

lemma exc6_def : exc6 = 1 + 2 * Real.cos (2 * Real.pi / 11) + 2 * Real.cos (6 * Real.pi / 11) := by
  rfl

lemma exc7_def : exc7 = 2 * Real.cos (Real.pi / 30) + 2 * Real.cos (13 * Real.pi / 30) := by rfl

lemma exc8_def : exc8 = 1 + Real.sqrt 2 := by rfl

lemma exc9_def : exc9 = Real.sqrt 6 := by rfl

lemma exc10_def : exc10 = 2 * Real.cos (11 * Real.pi / 42) + 2 * Real.cos (13 * Real.pi / 42) := by
  rfl

/-- `β` or `-β` is Galois conjugate to one of the ten exceptional real numbers `exc1`, ...,
`exc10` of Theorem 4.2.10. The paper's wording ("a conjugate of `β` is one of ...") has no sign;
the sign is needed for the orbits that are not stable under negation, such as those of
`-(1 + √2)` and `-(1 + 2 cos(2π/7))`. -/
def ConjTenExceptions (β : ℂ) : Prop :=
  let eqOrNeg (x : ℝ) : Prop := IsGaloisConjugate β (x : ℂ) ∨ IsGaloisConjugate (-β) (x : ℂ)
  eqOrNeg exc1 ∨ eqOrNeg exc2 ∨ eqOrNeg exc3 ∨ eqOrNeg exc4 ∨ eqOrNeg exc5 ∨
  eqOrNeg exc6 ∨ eqOrNeg exc7 ∨ eqOrNeg exc8 ∨ eqOrNeg exc9 ∨ eqOrNeg exc10

/-- Unfolding of `ConjTenExceptions` as a disjunction of twenty conjugacy statements. -/
lemma conjTenExceptions_iff (β : ℂ) : ConjTenExceptions β ↔
    (IsGaloisConjugate β (exc1 : ℂ) ∨ IsGaloisConjugate (-β) (exc1 : ℂ)) ∨
    (IsGaloisConjugate β (exc2 : ℂ) ∨ IsGaloisConjugate (-β) (exc2 : ℂ)) ∨
    (IsGaloisConjugate β (exc3 : ℂ) ∨ IsGaloisConjugate (-β) (exc3 : ℂ)) ∨
    (IsGaloisConjugate β (exc4 : ℂ) ∨ IsGaloisConjugate (-β) (exc4 : ℂ)) ∨
    (IsGaloisConjugate β (exc5 : ℂ) ∨ IsGaloisConjugate (-β) (exc5 : ℂ)) ∨
    (IsGaloisConjugate β (exc6 : ℂ) ∨ IsGaloisConjugate (-β) (exc6 : ℂ)) ∨
    (IsGaloisConjugate β (exc7 : ℂ) ∨ IsGaloisConjugate (-β) (exc7 : ℂ)) ∨
    (IsGaloisConjugate β (exc8 : ℂ) ∨ IsGaloisConjugate (-β) (exc8 : ℂ)) ∨
    (IsGaloisConjugate β (exc9 : ℂ) ∨ IsGaloisConjugate (-β) (exc9 : ℂ)) ∨
    (IsGaloisConjugate β (exc10 : ℂ) ∨ IsGaloisConjugate (-β) (exc10 : ℂ)) := by
  rfl

/-! ### Real and imaginary parts of `zeta N ^ k`, and numerical bounds -/

/-- The real part of `zeta N ^ k` is `cos (2πk/N)`. -/
lemma re_zeta_pow {N : ℕ} (hN : 0 < N) (k : ℕ) :
    (zeta N ^ k).re = Real.cos (2 * Real.pi * k / N) := by
  rw [zeta_def_of_ne_zero hN.ne', ← Complex.exp_nat_mul]
  have hexp : (k : ℂ) * (2 * Real.pi * Complex.I / (N : ℕ)) =
      ((2 * Real.pi * k / N : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [hexp, Complex.exp_ofReal_mul_I_re]

/-- The imaginary part of `zeta N ^ k` is `sin (2πk/N)`. -/
lemma im_zeta_pow {N : ℕ} (hN : 0 < N) (k : ℕ) :
    (zeta N ^ k).im = Real.sin (2 * Real.pi * k / N) := by
  rw [zeta_def_of_ne_zero hN.ne', ← Complex.exp_nat_mul]
  have hexp : (k : ℂ) * (2 * Real.pi * Complex.I / (N : ℕ)) =
      ((2 * Real.pi * k / N : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [hexp, Complex.exp_ofReal_mul_I_im]

/-- `ζ_N^k + ζ_N^{-k} = 2 cos (2πk/N)`. -/
lemma zeta_pow_add_inv {N : ℕ} (hN : 0 < N) (k : ℕ) :
    zeta N ^ k + (zeta N ^ k)⁻¹ = ((2 * Real.cos (2 * Real.pi * k / N) : ℝ) : ℂ) := by
  have hinv : (zeta N ^ k)⁻¹ = starRingEnd ℂ (zeta N ^ k) :=
    (isRootOfUnity_zeta_pow N hN k).star_eq_inv.symm
  rw [hinv]
  apply Complex.ext
  · rw [Complex.add_re, Complex.conj_re, Complex.ofReal_re, re_zeta_pow hN k]; ring
  · rw [Complex.add_im, Complex.conj_im, Complex.ofReal_im, add_neg_cancel]

/-- The numerical bound `4 cos(2π/7) < 2.502`. -/
lemma four_cos_two_pi_div_seven_lt : 4 * Real.cos (2 * Real.pi / 7) < 2.502 := by
  have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_lt : Real.pi < 3.1416 := Real.pi_lt_d4
  have hx0 : (0 : ℝ) ≤ Real.pi / 7 := by positivity
  have hx1 : (Real.pi / 7 : ℝ) ≤ 1 := by linarith
  have hb := Real.cos_bound (x := Real.pi / 7) (by rw [abs_of_nonneg hx0]; exact hx1)
  rw [abs_le, abs_of_nonneg hx0] at hb
  have hx_ge : (0.4487 : ℝ) < Real.pi / 7 := by linarith
  have hx_le : (Real.pi / 7 : ℝ) < 0.4489 := by linarith
  have hx2_ge : (0.4487 : ℝ) ^ 2 < (Real.pi / 7) ^ 2 := by nlinarith
  have hx4_le : (Real.pi / 7) ^ 4 < (0.4489 : ℝ) ^ 4 := by
    have h2 : (Real.pi / 7) ^ 2 < (0.4489 : ℝ) ^ 2 := by nlinarith
    nlinarith [sq_nonneg (Real.pi / 7)]
  have hcos_lt : Real.cos (Real.pi / 7) < 0.9015 := by linarith [hb.right]
  have hcos_nonneg : 0 ≤ Real.cos (Real.pi / 7) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hdup : Real.cos (2 * Real.pi / 7) = 2 * Real.cos (Real.pi / 7) ^ 2 - 1 := by
    rw [show 2 * Real.pi / 7 = 2 * (Real.pi / 7) by ring, Real.cos_two_mul]
  rw [hdup]
  nlinarith

/-- The threshold `76/33` of Corollary 4.2.12 is smaller than the threshold `4 cos(2π/7)` of
Theorem 4.2.10. -/
lemma seventy_six_div_thirty_three_lt_four_cos :
    (76 / 33 : ℝ) < 4 * Real.cos (2 * Real.pi / 7) := by
  have hpi : Real.pi < 3.1416 := Real.pi_lt_d4
  have hpi0 : (0 : ℝ) < Real.pi := Real.pi_pos
  have hlb : 1 - (2 * Real.pi / 7) ^ 2 / 2 ≤ Real.cos (2 * Real.pi / 7) :=
    Real.one_sub_sq_div_two_le_cos
  -- Note: `1 - (2π/7)^2/2 ≈ 0.597`, `4 * 0.597 = 2.388 > 2.30303 = 76/33`
  nlinarith [sq_nonneg (2 * Real.pi / 7)]

/-! ### Closed forms for `gamma7b`, `eta3` and `exc8` -/

/-- The number `ζ₈₄⁻⁹ + ζ₈₄⁻⁷ + ζ₈₄³ + ζ₈₄²⁷` of Lemma 4.1.3, item (7b), equals `(√3 + √7)/2`. -/
lemma gamma7b_eq_exc1 : gamma7b = (exc1 : ℂ) := by
  rw [gamma7b_def, exc1_def]
  have hz77 : zeta 84 ^ (-7 : ℤ) = ((Real.sqrt 3 / 2 : ℝ) : ℂ) - ((1 / 2 : ℝ) : ℂ) * Complex.I := by
    rw [zeta_zpow_eq_pow (by norm_num)]
    have h77 : zeta 84 ^ ((-7 : ℤ) % (84 : ℕ)).toNat = zeta 84 ^ 77 := by norm_num
    rw [h77]
    apply Complex.ext
    · simp only [re_zeta_pow (by norm_num : 0 < 84) 77, Complex.sub_re, Complex.ofReal_re,
        Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one,
        sub_self, sub_zero]
      have harg : 2 * Real.pi * (77 : ℕ) / (84 : ℕ) = -(Real.pi / 6) + 2 * Real.pi := by
        push_cast; ring
      rw [harg, Real.cos_add_two_pi, Real.cos_neg, Real.cos_pi_div_six]
    · simp only [im_zeta_pow (by norm_num : 0 < 84) 77, Complex.sub_im, Complex.ofReal_im,
        Complex.mul_im, Complex.I_im, mul_one, Complex.ofReal_re, Complex.I_re, mul_zero,
        add_zero, zero_sub]
      have harg : 2 * Real.pi * (77 : ℕ) / (84 : ℕ) = -(Real.pi / 6) + 2 * Real.pi := by
        push_cast; ring
      rw [harg, Real.sin_add_two_pi, Real.sin_neg, Real.sin_pi_div_six]
  -- Gauss sum `g = ζ_7 + ζ_7^2 + ζ_7^4`: `g^2 + g + 2 = 0` and `g.im > 0`, so `g = (-1 + i√7)/2`.
  let g : ℂ := zeta 7 + zeta 7 ^ 2 + zeta 7 ^ 4
  have hg_eq : zeta 84 ^ (-9 : ℤ) + zeta 84 ^ (3 : ℤ) + zeta 84 ^ (27 : ℤ) = (-Complex.I) * g := by
    have hz4 : zeta 4 = Complex.I := by
      rw [zeta_def_of_ne_zero (by norm_num)]
      have harg : 2 * Real.pi * Complex.I / (4 : ℕ) = (Real.pi / 2 : ℝ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.exp_ofReal_mul_I, Real.cos_pi_div_two, Real.sin_pi_div_two]
      simp
    have h4_84 : zeta 4 = zeta 84 ^ 21 :=
      zeta_eq_zeta_mul_pow (d := 4) (k := 21) (by norm_num) (by norm_num)
    have h7_84 : zeta 7 = zeta 84 ^ 12 :=
      zeta_eq_zeta_mul_pow (d := 7) (k := 12) (by norm_num) (by norm_num)
    have hmI : -Complex.I = zeta 84 ^ 63 := by
      have hm1 : (-1 : ℂ) = zeta 84 ^ 42 := neg_one_eq_zeta_even 42 (by norm_num)
      calc -Complex.I = (-1 : ℂ) * zeta 4 := by rw [hz4]; ring
        _ = zeta 84 ^ 42 * zeta 84 ^ 21 := by rw [hm1, h4_84]
        _ = zeta 84 ^ 63 := by rw [zeta_mul_zeta_pow]
    rw [zeta_zpow_eq_pow (by norm_num), zeta_zpow_eq_pow (by norm_num),
      zeta_zpow_eq_pow (by norm_num)]
    have hpow : zeta 84 ^ ((-9 : ℤ) % (84 : ℕ)).toNat + zeta 84 ^ ((3 : ℤ) % (84 : ℕ)).toNat +
        zeta 84 ^ ((27 : ℤ) % (84 : ℕ)).toNat =
        zeta 84 ^ 75 + zeta 84 ^ 3 + zeta 84 ^ 27 := by norm_num
    rw [hpow]
    dsimp only [g]
    rw [mul_add, mul_add, hmI, h7_84]
    simp only [← pow_mul, zeta_mul_zeta_pow]
  have hg_quad : (2 * g + 1) ^ 2 = -7 := by
    have h7 : 1 + zeta 7 + zeta 7 ^ 2 + zeta 7 ^ 3 + zeta 7 ^ 4 +
        zeta 7 ^ 5 + zeta 7 ^ 6 = 0 := by
      have h1 : (zeta 7 - 1) * (1 + zeta 7 + zeta 7 ^ 2 + zeta 7 ^ 3 + zeta 7 ^ 4 +
          zeta 7 ^ 5 + zeta 7 ^ 6) = zeta 7 ^ 7 - 1 := by ring
      rw [zeta_pow_self, sub_self] at h1
      have hne : zeta 7 ≠ 1 := by
        intro h; have := (isPrimitiveRoot_zeta (by norm_num : 0 < 7)).dvd_of_pow_eq_one 1
          (by simpa using h); norm_num at this
      exact (mul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr hne)
    have h8 : zeta 7 ^ 8 = zeta 7 := by rw [zeta_pow_mod]; norm_num
    dsimp only [g]
    calc (2 * (zeta 7 + zeta 7 ^ 2 + zeta 7 ^ 4) + 1) ^ 2
        = 4 * (zeta 7 ^ 2 + zeta 7 ^ 4 + zeta 7 ^ 8 +
            2 * (zeta 7 ^ 3 + zeta 7 ^ 5 + zeta 7 ^ 6)) +
          4 * (zeta 7 + zeta 7 ^ 2 + zeta 7 ^ 4) + 1 := by ring
      _ = 8 * (1 + zeta 7 + zeta 7 ^ 2 + zeta 7 ^ 3 + zeta 7 ^ 4 +
            zeta 7 ^ 5 + zeta 7 ^ 6) - 7 := by rw [h8]; ring
      _ = -7 := by rw [h7]; ring
  have hg_im_pos : 0 < g.im := by
    dsimp only [g]
    have h1 : (zeta 7).im = Real.sin (2 * Real.pi / 7) := by
      simpa using im_zeta_pow (by norm_num : 0 < 7) 1
    have h2 : (zeta 7 ^ 2).im = Real.sin (4 * Real.pi / 7) := by
      have := im_zeta_pow (by norm_num : 0 < 7) 2
      convert this using 2; push_cast; ring
    have h4 : (zeta 7 ^ 4).im = -Real.sin (Real.pi / 7) := by
      have := im_zeta_pow (by norm_num : 0 < 7) 4
      have harg : 2 * Real.pi * (4 : ℕ) / (7 : ℕ) = Real.pi / 7 + Real.pi := by push_cast; ring
      rw [harg, Real.sin_add_pi] at this
      exact this
    simp only [Complex.add_im, h1, h2, h4]
    have hpi : 0 < Real.pi := Real.pi_pos
    have hs1 : 0 < Real.sin (2 * Real.pi / 7) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hs2 : Real.sin (Real.pi / 7) < Real.sin (4 * Real.pi / 7) := by
      have h3 : Real.sin (4 * Real.pi / 7) = Real.sin (3 * Real.pi / 7) := by
        rw [← Real.sin_pi_sub]; congr 1; ring
      rw [h3]
      exact Real.strictMonoOn_sin
        ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
    linarith
  have h2g : 2 * g + 1 = ((Real.sqrt 7 : ℝ) : ℂ) * Complex.I := by
    have hsq : (2 * g + 1) ^ 2 = (((Real.sqrt 7 : ℝ) : ℂ) * Complex.I) ^ 2 := by
      rw [hg_quad, mul_pow, Complex.I_sq, ← Complex.ofReal_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7)]
      norm_num
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
    · exact h
    · exfalso
      have him := congr_arg Complex.im h
      simp only [Complex.add_im, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, zero_mul,
        add_zero, Complex.one_im, Complex.neg_im, Complex.ofReal_re, Complex.I_im, mul_one,
        Complex.ofReal_im, Complex.I_re, mul_zero] at him
      have hsq7 : 0 ≤ Real.sqrt 7 := Real.sqrt_nonneg 7
      linarith
  have hg_val : (-Complex.I) * g = ((Real.sqrt 7 / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.I := by
    have hmul := congr_arg (fun z => (-Complex.I) * z) h2g
    have h1 : (-Complex.I) * (2 * g + 1) = 2 * ((-Complex.I) * g) - Complex.I := by ring
    have h2 : (-Complex.I) * (((Real.sqrt 7 : ℝ) : ℂ) * Complex.I) = ((Real.sqrt 7 : ℝ) : ℂ) := by
      calc (-Complex.I) * (((Real.sqrt 7 : ℝ) : ℂ) * Complex.I)
          = -((Real.sqrt 7 : ℝ) : ℂ) * (Complex.I ^ 2) := by ring
        _ = ((Real.sqrt 7 : ℝ) : ℂ) := by rw [Complex.I_sq]; ring
    rw [h1, h2] at hmul
    push_cast
    linear_combination hmul / 2
  have hrearr : zeta 84 ^ (-9 : ℤ) + zeta 84 ^ (-7 : ℤ) + zeta 84 ^ (3 : ℤ) + zeta 84 ^ (27 : ℤ) =
      (zeta 84 ^ (-9 : ℤ) + zeta 84 ^ (3 : ℤ) + zeta 84 ^ (27 : ℤ)) + zeta 84 ^ (-7 : ℤ) := by
    ring
  rw [hrearr, hg_eq, hg_val, hz77]
  push_cast; ring

/-- The number `ζ₁₂ + ζ₂₀ + ζ₂₀¹⁷` of Lemma 4.1.3, item (6), equals
`2 cos(π/30) + 2 cos(13π/30)`. -/
lemma eta3_eq_exc7 : eta3 = (exc7 : ℂ) := by
  rw [eta3_def, exc7_def]
  have h12 : zeta 12 = zeta 60 ^ 5 :=
    zeta_eq_zeta_mul_pow (d := 12) (k := 5) (by norm_num) (by norm_num)
  have h20 : zeta 20 = zeta 60 ^ 3 :=
    zeta_eq_zeta_mul_pow (d := 20) (k := 3) (by norm_num) (by norm_num)
  have hz6 : zeta 60 ^ 10 + zeta 60 ^ 50 = 1 := by
    have h3 : 1 + zeta 3 + zeta 3 ^ 2 = 0 := by
      have h1 : (zeta 3 - 1) * (1 + zeta 3 + zeta 3 ^ 2) = zeta 3 ^ 3 - 1 := by ring
      rw [zeta_pow_self, sub_self] at h1
      have hne : zeta 3 ≠ 1 := by
        intro h; have := (isPrimitiveRoot_zeta (by norm_num : 0 < 3)).dvd_of_pow_eq_one 1
          (by simpa using h); norm_num at this
      exact (mul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr hne)
    have hm1 : (-1 : ℂ) = zeta 60 ^ 30 := neg_one_eq_zeta_even 30 (by norm_num)
    have h3_1 : zeta 3 = zeta 60 ^ 20 :=
      zeta_eq_zeta_mul_pow (d := 3) (k := 20) (by norm_num) (by norm_num)
    have h10 : zeta 60 ^ 10 = -(zeta 3 ^ 2) := by
      calc zeta 60 ^ 10 = zeta 60 ^ 70 := by conv_rhs => rw [zeta_pow_mod]
        _ = zeta 60 ^ 30 * zeta 60 ^ 40 := by ring
        _ = -(zeta 3 ^ 2) := by rw [← hm1, h3_1, ← pow_mul]; ring
    have h50 : zeta 60 ^ 50 = -(zeta 3) := by
      calc zeta 60 ^ 50 = zeta 60 ^ 30 * zeta 60 ^ 20 := by ring
        _ = -(zeta 3) := by rw [← hm1, ← h3_1]; ring
    rw [h10, h50]; linear_combination -h3
  have hz5 : 1 + zeta 60 ^ 12 + zeta 60 ^ 24 + zeta 60 ^ 36 + zeta 60 ^ 48 = 0 := by
    have h5 : 1 + zeta 5 + zeta 5 ^ 2 + zeta 5 ^ 3 + zeta 5 ^ 4 = 0 := by
      have h1 : (zeta 5 - 1) * (1 + zeta 5 + zeta 5 ^ 2 + zeta 5 ^ 3 + zeta 5 ^ 4) =
          zeta 5 ^ 5 - 1 := by ring
      rw [zeta_pow_self, sub_self] at h1
      have hne : zeta 5 ≠ 1 := by
        intro h; have := (isPrimitiveRoot_zeta (by norm_num : 0 < 5)).dvd_of_pow_eq_one 1
          (by simpa using h); norm_num at this
      exact (mul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr hne)
    have h5_60 : zeta 5 = zeta 60 ^ 12 :=
      zeta_eq_zeta_mul_pow (d := 5) (k := 12) (by norm_num) (by norm_num)
    rw [h5_60] at h5
    simpa only [← pow_mul] using h5
  have hm1 : (-1 : ℂ) = zeta 60 ^ 30 := neg_one_eq_zeta_even 30 (by norm_num)
  have hsum : zeta 60 ^ 5 + zeta 60 ^ 3 + zeta 60 ^ 51 =
      zeta 60 ^ 1 + zeta 60 ^ 59 + zeta 60 ^ 13 + zeta 60 ^ 47 := by
    have h3 : zeta 60 ^ 3 = zeta 60 ^ 13 + zeta 60 ^ 53 := by
      calc zeta 60 ^ 3 = zeta 60 ^ 3 * (zeta 60 ^ 10 + zeta 60 ^ 50) := by rw [hz6, mul_one]
        _ = zeta 60 ^ 3 * zeta 60 ^ 10 + zeta 60 ^ 3 * zeta 60 ^ 50 := by ring
        _ = zeta 60 ^ 13 + zeta 60 ^ 53 := by simp only [zeta_mul_zeta_pow]
    have h51 : zeta 60 ^ 51 = zeta 60 ^ 1 + zeta 60 ^ 41 := by
      calc zeta 60 ^ 51 = zeta 60 ^ 51 * (zeta 60 ^ 10 + zeta 60 ^ 50) := by rw [hz6, mul_one]
        _ = zeta 60 ^ 51 * zeta 60 ^ 10 + zeta 60 ^ 51 * zeta 60 ^ 50 := by ring
        _ = zeta 60 ^ 1 + zeta 60 ^ 41 := by simp only [zeta_mul_zeta_pow]
    have hcyc : zeta 60 ^ 5 + zeta 60 ^ 17 + zeta 60 ^ 29 + zeta 60 ^ 41 + zeta 60 ^ 53 = 0 := by
      have := congr_arg (zeta 60 ^ 5 * ·) hz5
      rw [mul_zero] at this
      simpa only [mul_add, mul_one, zeta_mul_zeta_pow] using this
    have h47 : -(zeta 60 ^ 17) = zeta 60 ^ 47 := by
      calc -(zeta 60 ^ 17) = zeta 60 ^ 30 * zeta 60 ^ 17 := by rw [← hm1]; ring
        _ = zeta 60 ^ 47 := zeta_mul_zeta_pow
    have h59 : -(zeta 60 ^ 29) = zeta 60 ^ 59 := by
      calc -(zeta 60 ^ 29) = zeta 60 ^ 30 * zeta 60 ^ 29 := by rw [← hm1]; ring
        _ = zeta 60 ^ 59 := zeta_mul_zeta_pow
    rw [h3, h51]
    linear_combination hcyc + h47 + h59
  have hcos1 : zeta 60 ^ 1 + zeta 60 ^ 59 = ((2 * Real.cos (Real.pi / 30) : ℝ) : ℂ) := by
    have hinv : (zeta 60 ^ 1)⁻¹ = zeta 60 ^ 59 :=
      eq_inv_of_mul_eq_one_right (by rw [← pow_add, zeta_pow_self]) |>.symm
    rw [← hinv, zeta_pow_add_inv (by norm_num : 0 < 60) 1]
    congr 3; push_cast; ring
  have hcos13 : zeta 60 ^ 13 + zeta 60 ^ 47 = ((2 * Real.cos (13 * Real.pi / 30) : ℝ) : ℂ) := by
    have hinv : (zeta 60 ^ 13)⁻¹ = zeta 60 ^ 47 :=
      eq_inv_of_mul_eq_one_right (by rw [← pow_add, zeta_pow_self]) |>.symm
    rw [← hinv, zeta_pow_add_inv (by norm_num : 0 < 60) 13]
    congr 3; push_cast; ring
  calc zeta 12 + zeta 20 + zeta 20 ^ 17
      = zeta 60 ^ 5 + zeta 60 ^ 3 + zeta 60 ^ 51 := by rw [h12, h20, ← pow_mul]
    _ = (zeta 60 ^ 1 + zeta 60 ^ 59) + (zeta 60 ^ 13 + zeta 60 ^ 47) := by
        rw [hsum]; ring
    _ = _ := by rw [hcos1, hcos13]; push_cast; ring

/-- `1 + √2 = 1 + ζ₈ + ζ₈⁻¹`. -/
lemma exc8_eq_one_add_zeta8 : (exc8 : ℂ) = 1 + zeta 8 + (zeta 8)⁻¹ := by
  rw [exc8_def]
  have h1 : zeta 8 + (zeta 8)⁻¹ = ((Real.sqrt 2 : ℝ) : ℂ) := by
    have h := zeta_pow_add_inv (by norm_num : 0 < 8) 1
    rw [pow_one] at h
    rw [h]
    have harg : 2 * Real.pi * (1 : ℕ) / (8 : ℕ) = Real.pi / 4 := by push_cast; ring
    rw [harg, Real.cos_pi_div_four]
    congr 1; ring
  rw [add_assoc, h1]; push_cast; ring

/-! ### Exceptional orbits of Lemma 4.1.3 with house larger than `4 cos(2π/7)` -/

private lemma re_zeta84_pow (k : ℕ) :
    (zeta 84 ^ k).re = Real.cos (2 * Real.pi * k / 84) :=
  re_zeta_pow (by norm_num : 0 < 84) k

private lemma re_zeta60_pow (k : ℕ) :
    (zeta 60 ^ k).re = Real.cos (2 * Real.pi * k / 60) :=
  re_zeta_pow (by norm_num : 0 < 60) k

/-- The house of `1 + η₃`, with `η₃ = ζ₁₂ + ζ₂₀ + ζ₂₀¹⁷` (Lemma 4.1.3, item (7c)),
is larger than `4 cos(2π/7)`. -/
lemma house_one_add_eta3_gt : 4 * Real.cos (2 * Real.pi / 7) < house (1 + eta3) := by
  have h60 : 1 + eta3 = 1 + zeta 60 ^ 5 + zeta 60 ^ 3 + zeta 60 ^ 51 := by
    rw [eta3_def]
    have h12 : zeta 12 = zeta 60 ^ 5 :=
      zeta_eq_zeta_mul_pow (d := 12) (k := 5) (by norm_num) (by norm_num)
    have h20 : zeta 20 = zeta 60 ^ 3 :=
      zeta_eq_zeta_mul_pow (d := 20) (k := 3) (by norm_num) (by norm_num)
    rw [h12, h20, ← pow_mul]; ring
  have halg : IsAlgebraic ℚ (1 + eta3) := by
    rw [h60]
    exact (((IsCyclotomicInt.one.add (isCyclotomicInt_zeta_pow 60 (by norm_num) 5)).add
      (isCyclotomicInt_zeta_pow 60 (by norm_num) 3)).add
      (isCyclotomicInt_zeta_pow 60 (by norm_num) 51)).isAlgebraic
  have hle : (1 + eta3).re ≤ house (1 + eta3) :=
    (Complex.re_le_norm _).trans (self_norm_le_house halg)
  have hre : (1 + eta3).re = 1 + Real.cos (Real.pi / 6) + Real.cos (Real.pi / 10) +
      Real.cos (3 * Real.pi / 10) := by
    rw [h60]
    simp only [Complex.add_re, Complex.one_re, re_zeta60_pow]
    have h5 : Real.cos (2 * Real.pi * (5 : ℕ) / 60) = Real.cos (Real.pi / 6) := by
      congr 1; push_cast; ring
    have h3 : Real.cos (2 * Real.pi * (3 : ℕ) / 60) = Real.cos (Real.pi / 10) := by
      congr 1; push_cast; ring
    have h51 : Real.cos (2 * Real.pi * (51 : ℕ) / 60) = Real.cos (3 * Real.pi / 10) := by
      have : 2 * Real.pi * (51 : ℕ) / 60 = -(3 * Real.pi / 10) + 2 * Real.pi := by push_cast; ring
      rw [this, Real.cos_add_two_pi, Real.cos_neg]
    rw [h5, h3, h51]
  have hcos_lb : ∀ x : ℝ, 1 - x ^ 2 / 2 ≤ Real.cos x := fun x => Real.one_sub_sq_div_two_le_cos
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hc1 : (0.8 : ℝ) < Real.cos (Real.pi / 6) := by nlinarith [hcos_lb (Real.pi / 6)]
  have hc2 : (0.9 : ℝ) < Real.cos (Real.pi / 10) := by nlinarith [hcos_lb (Real.pi / 10)]
  have hc3 : (0.5 : ℝ) < Real.cos (3 * Real.pi / 10) := by nlinarith [hcos_lb (3 * Real.pi / 10)]
  linarith [four_cos_two_pi_div_seven_lt]

/-- The house of `-(1 + η₃)`, with `η₃ = ζ₁₂ + ζ₂₀ + ζ₂₀¹⁷`, is larger than `4 cos(2π/7)`. -/
lemma house_neg_one_add_eta3_gt : 4 * Real.cos (2 * Real.pi / 7) < house (-(1 + eta3)) := by
  have hci : IsCyclotomicInt (1 + eta3) := by
    rw [eta3_def]
    exact IsCyclotomicInt.one.add
      (((IsCyclotomicInt.of_isRootOfUnity (isRootOfUnity_zeta (N := 12) (by norm_num))).add
        (IsCyclotomicInt.of_isRootOfUnity (isRootOfUnity_zeta (N := 20) (by norm_num)))).add
        (IsCyclotomicInt.of_isRootOfUnity (isRootOfUnity_zeta_pow 20 (by norm_num) 17)))
  rw [house_neg hci]
  exact house_one_add_eta3_gt

/-- The house of `ζ₈₄⁻⁹ + ζ₈₄⁻⁷ + ζ₈₄³ + ζ₈₄¹⁵` (Lemma 4.1.3, item (7a))
is larger than `4 cos(2π/7)`. -/
lemma house_gamma7a_gt : 4 * Real.cos (2 * Real.pi / 7) < house gamma7a := by
  have h84 : gamma7a = zeta 84 ^ 75 + zeta 84 ^ 77 + zeta 84 ^ 3 + zeta 84 ^ 15 := by
    rw [gamma7a_def, zeta_zpow_eq_pow (by norm_num), zeta_zpow_eq_pow (by norm_num),
      zeta_zpow_eq_pow (by norm_num), zeta_zpow_eq_pow (by norm_num)]
    norm_num
  have halg : IsAlgebraic ℚ gamma7a := by
    rw [h84]
    exact ((((isCyclotomicInt_zeta_pow 84 (by norm_num) 75).add
      (isCyclotomicInt_zeta_pow 84 (by norm_num) 77)).add
      (isCyclotomicInt_zeta_pow 84 (by norm_num) 3)).add
      (isCyclotomicInt_zeta_pow 84 (by norm_num) 15)).isAlgebraic
  have hle : gamma7a.re ≤ house gamma7a := (Complex.re_le_norm _).trans (self_norm_le_house halg)
  have hre : gamma7a.re = Real.cos (3 * Real.pi / 14) + Real.cos (Real.pi / 6) +
      Real.cos (Real.pi / 14) + Real.cos (5 * Real.pi / 14) := by
    rw [h84]
    simp only [Complex.add_re, re_zeta84_pow]
    have h75 : Real.cos (2 * Real.pi * (75 : ℕ) / 84) = Real.cos (3 * Real.pi / 14) := by
      have : 2 * Real.pi * (75 : ℕ) / 84 = -(3 * Real.pi / 14) + 2 * Real.pi := by push_cast; ring
      rw [this, Real.cos_add_two_pi, Real.cos_neg]
    have h77 : Real.cos (2 * Real.pi * (77 : ℕ) / 84) = Real.cos (Real.pi / 6) := by
      have : 2 * Real.pi * (77 : ℕ) / 84 = -(Real.pi / 6) + 2 * Real.pi := by push_cast; ring
      rw [this, Real.cos_add_two_pi, Real.cos_neg]
    have h3 : Real.cos (2 * Real.pi * (3 : ℕ) / 84) = Real.cos (Real.pi / 14) := by
      congr 1; push_cast; ring
    have h15 : Real.cos (2 * Real.pi * (15 : ℕ) / 84) = Real.cos (5 * Real.pi / 14) := by
      congr 1; push_cast; ring
    rw [h75, h77, h3, h15]
  have hcos_lb : ∀ x : ℝ, 1 - x ^ 2 / 2 ≤ Real.cos x := fun x => Real.one_sub_sq_div_two_le_cos
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hc1 : (0.77 : ℝ) < Real.cos (3 * Real.pi / 14) := by nlinarith [hcos_lb (3 * Real.pi / 14)]
  have hc2 : (0.85 : ℝ) < Real.cos (Real.pi / 6) := by nlinarith [hcos_lb (Real.pi / 6)]
  have hc3 : (0.95 : ℝ) < Real.cos (Real.pi / 14) := by nlinarith [hcos_lb (Real.pi / 14)]
  have hc4 : (0 : ℝ) < Real.cos (5 * Real.pi / 14) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  linarith [four_cos_two_pi_div_seven_lt]

/-- The house of `1 + gamma7a` (Lemma 4.1.3, item (8b)) is larger than `4 cos(2π/7)`. -/
lemma house_one_add_gamma7a_gt : 4 * Real.cos (2 * Real.pi / 7) < house (1 + gamma7a) := by
  have h84 : gamma7a = zeta 84 ^ 75 + zeta 84 ^ 77 + zeta 84 ^ 3 + zeta 84 ^ 15 := by
    rw [gamma7a_def, zeta_zpow_eq_pow (by norm_num), zeta_zpow_eq_pow (by norm_num),
      zeta_zpow_eq_pow (by norm_num), zeta_zpow_eq_pow (by norm_num)]
    norm_num
  have halg : IsAlgebraic ℚ (1 + gamma7a) := by
    rw [h84]
    exact (IsCyclotomicInt.one.add ((((isCyclotomicInt_zeta_pow 84 (by norm_num) 75).add
      (isCyclotomicInt_zeta_pow 84 (by norm_num) 77)).add
      (isCyclotomicInt_zeta_pow 84 (by norm_num) 3)).add
      (isCyclotomicInt_zeta_pow 84 (by norm_num) 15))).isAlgebraic
  have hle : (1 + gamma7a).re ≤ house (1 + gamma7a) :=
    (Complex.re_le_norm _).trans (self_norm_le_house halg)
  have hre : (1 + gamma7a).re = 1 + Real.cos (3 * Real.pi / 14) + Real.cos (Real.pi / 6) +
      Real.cos (Real.pi / 14) + Real.cos (5 * Real.pi / 14) := by
    rw [h84]
    simp only [Complex.add_re, Complex.one_re, re_zeta84_pow]
    have h75 : Real.cos (2 * Real.pi * (75 : ℕ) / 84) = Real.cos (3 * Real.pi / 14) := by
      have : 2 * Real.pi * (75 : ℕ) / 84 = -(3 * Real.pi / 14) + 2 * Real.pi := by push_cast; ring
      rw [this, Real.cos_add_two_pi, Real.cos_neg]
    have h77 : Real.cos (2 * Real.pi * (77 : ℕ) / 84) = Real.cos (Real.pi / 6) := by
      have : 2 * Real.pi * (77 : ℕ) / 84 = -(Real.pi / 6) + 2 * Real.pi := by push_cast; ring
      rw [this, Real.cos_add_two_pi, Real.cos_neg]
    have h3 : Real.cos (2 * Real.pi * (3 : ℕ) / 84) = Real.cos (Real.pi / 14) := by
      congr 1; push_cast; ring
    have h15 : Real.cos (2 * Real.pi * (15 : ℕ) / 84) = Real.cos (5 * Real.pi / 14) := by
      congr 1; push_cast; ring
    rw [h75, h77, h3, h15]; ring
  have hcos_lb : ∀ x : ℝ, 1 - x ^ 2 / 2 ≤ Real.cos x := fun x => Real.one_sub_sq_div_two_le_cos
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hc1 : (0.7 : ℝ) < Real.cos (3 * Real.pi / 14) := by nlinarith [hcos_lb (3 * Real.pi / 14)]
  have hc2 : (0.8 : ℝ) < Real.cos (Real.pi / 6) := by nlinarith [hcos_lb (Real.pi / 6)]
  have hc3 : (0.9 : ℝ) < Real.cos (Real.pi / 14) := by nlinarith [hcos_lb (Real.pi / 14)]
  have hc4 : (0 : ℝ) < Real.cos (5 * Real.pi / 14) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  linarith [four_cos_two_pi_div_seven_lt]

/-- The house of `-(1 + gamma7a)` is larger than `4 cos(2π/7)`. -/
lemma house_neg_one_add_gamma7a_gt : 4 * Real.cos (2 * Real.pi / 7) < house (-(1 + gamma7a)) := by
  have h84 : gamma7a = zeta 84 ^ 75 + zeta 84 ^ 77 + zeta 84 ^ 3 + zeta 84 ^ 15 := by
    rw [gamma7a_def, zeta_zpow_eq_pow (by norm_num), zeta_zpow_eq_pow (by norm_num),
      zeta_zpow_eq_pow (by norm_num), zeta_zpow_eq_pow (by norm_num)]
    norm_num
  have hci : IsCyclotomicInt (1 + gamma7a) := by
    rw [h84]
    exact IsCyclotomicInt.one.add ((((isCyclotomicInt_zeta_pow 84 (by norm_num) 75).add
      (isCyclotomicInt_zeta_pow 84 (by norm_num) 77)).add
      (isCyclotomicInt_zeta_pow 84 (by norm_num) 3)).add
      (isCyclotomicInt_zeta_pow 84 (by norm_num) 15))
  rw [house_neg hci]
  exact house_one_add_gamma7a_gt

/-- The house of `1 + gamma7b = 1 + (√3 + √7)/2` (Lemma 4.1.3, item (8c))
is larger than `4 cos(2π/7)`. -/
lemma house_one_add_gamma7b_gt : 4 * Real.cos (2 * Real.pi / 7) < house (1 + gamma7b) := by
  have h84 : gamma7b = zeta 84 ^ 75 + zeta 84 ^ 77 + zeta 84 ^ 3 + zeta 84 ^ 27 := by
    rw [gamma7b_def, zeta_zpow_eq_pow (by norm_num), zeta_zpow_eq_pow (by norm_num),
      zeta_zpow_eq_pow (by norm_num), zeta_zpow_eq_pow (by norm_num)]
    norm_num
  have halg : IsAlgebraic ℚ (1 + gamma7b) := by
    rw [h84]
    exact (IsCyclotomicInt.one.add ((((isCyclotomicInt_zeta_pow 84 (by norm_num) 75).add
      (isCyclotomicInt_zeta_pow 84 (by norm_num) 77)).add
      (isCyclotomicInt_zeta_pow 84 (by norm_num) 3)).add
      (isCyclotomicInt_zeta_pow 84 (by norm_num) 27))).isAlgebraic
  have hle : (1 + gamma7b).re ≤ house (1 + gamma7b) :=
    (Complex.re_le_norm _).trans (self_norm_le_house halg)
  have hre : (1 + gamma7b).re = 1 + (Real.sqrt 3 + Real.sqrt 7) / 2 := by
    rw [gamma7b_eq_exc1, exc1_def]
    simp only [Complex.add_re, Complex.one_re, Complex.ofReal_re]
  have hs3 : (1.7 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs7 : (2.6 : ℝ) < Real.sqrt 7 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  linarith [four_cos_two_pi_div_seven_lt]

/-- The house of `-(1 + gamma7b)` is larger than `4 cos(2π/7)`. -/
lemma house_neg_one_add_gamma7b_gt : 4 * Real.cos (2 * Real.pi / 7) < house (-(1 + gamma7b)) := by
  have h84 : gamma7b = zeta 84 ^ 75 + zeta 84 ^ 77 + zeta 84 ^ 3 + zeta 84 ^ 27 := by
    rw [gamma7b_def, zeta_zpow_eq_pow (by norm_num), zeta_zpow_eq_pow (by norm_num),
      zeta_zpow_eq_pow (by norm_num), zeta_zpow_eq_pow (by norm_num)]
    norm_num
  have hci : IsCyclotomicInt (1 + gamma7b) := by
    rw [h84]
    exact IsCyclotomicInt.one.add ((((isCyclotomicInt_zeta_pow 84 (by norm_num) 75).add
      (isCyclotomicInt_zeta_pow 84 (by norm_num) 77)).add
      (isCyclotomicInt_zeta_pow 84 (by norm_num) 3)).add
      (isCyclotomicInt_zeta_pow 84 (by norm_num) 27))
  rw [house_neg hci]
  exact house_one_add_gamma7b_gt

/-- The house of `ζ₈₄⁻⁹ + ζ₈₄⁻⁷ + ζ₈₄ + ζ₈₄³ + ζ₈₄¹³` (Lemma 4.1.3, item (8d))
is larger than `4 cos(2π/7)`. -/
lemma house_gamma8d_gt : 4 * Real.cos (2 * Real.pi / 7) < house gamma8d := by
  have h84 : gamma8d =
      zeta 84 ^ 75 + zeta 84 ^ 77 + zeta 84 ^ 1 + zeta 84 ^ 3 + zeta 84 ^ 13 := by
    rw [gamma8d_def, zeta_zpow_eq_pow (by norm_num), zeta_zpow_eq_pow (by norm_num),
      zeta_zpow_eq_pow (by norm_num), zeta_zpow_eq_pow (by norm_num), pow_one]
    norm_num
  have halg : IsAlgebraic ℚ gamma8d := by
    rw [h84]
    exact (((((isCyclotomicInt_zeta_pow 84 (by norm_num) 75).add
      (isCyclotomicInt_zeta_pow 84 (by norm_num) 77)).add
      (isCyclotomicInt_zeta_pow 84 (by norm_num) 1)).add
      (isCyclotomicInt_zeta_pow 84 (by norm_num) 3)).add
      (isCyclotomicInt_zeta_pow 84 (by norm_num) 13)).isAlgebraic
  have hle : gamma8d.re ≤ house gamma8d := (Complex.re_le_norm _).trans (self_norm_le_house halg)
  have hre : gamma8d.re = Real.cos (3 * Real.pi / 14) + Real.cos (Real.pi / 6) +
      Real.cos (Real.pi / 42) + Real.cos (Real.pi / 14) + Real.cos (13 * Real.pi / 42) := by
    rw [h84]
    simp only [Complex.add_re, re_zeta84_pow]
    have h75 : Real.cos (2 * Real.pi * (75 : ℕ) / 84) = Real.cos (3 * Real.pi / 14) := by
      have : 2 * Real.pi * (75 : ℕ) / 84 = -(3 * Real.pi / 14) + 2 * Real.pi := by push_cast; ring
      rw [this, Real.cos_add_two_pi, Real.cos_neg]
    have h77 : Real.cos (2 * Real.pi * (77 : ℕ) / 84) = Real.cos (Real.pi / 6) := by
      have : 2 * Real.pi * (77 : ℕ) / 84 = -(Real.pi / 6) + 2 * Real.pi := by push_cast; ring
      rw [this, Real.cos_add_two_pi, Real.cos_neg]
    have h1 : Real.cos (2 * Real.pi * (1 : ℕ) / 84) = Real.cos (Real.pi / 42) := by
      congr 1; push_cast; ring
    have h3 : Real.cos (2 * Real.pi * (3 : ℕ) / 84) = Real.cos (Real.pi / 14) := by
      congr 1; push_cast; ring
    have h13 : Real.cos (2 * Real.pi * (13 : ℕ) / 84) = Real.cos (13 * Real.pi / 42) := by
      congr 1; push_cast; ring
    rw [h75, h77, h1, h3, h13]
  have hcos_lb : ∀ x : ℝ, 1 - x ^ 2 / 2 ≤ Real.cos x := fun x => Real.one_sub_sq_div_two_le_cos
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hc1 : (0.7 : ℝ) < Real.cos (3 * Real.pi / 14) := by nlinarith [hcos_lb (3 * Real.pi / 14)]
  have hc2 : (0.8 : ℝ) < Real.cos (Real.pi / 6) := by nlinarith [hcos_lb (Real.pi / 6)]
  have hc3 : (0.9 : ℝ) < Real.cos (Real.pi / 42) := by nlinarith [hcos_lb (Real.pi / 42)]
  have hc4 : (0.9 : ℝ) < Real.cos (Real.pi / 14) := by nlinarith [hcos_lb (Real.pi / 14)]
  have hc5 : (0 : ℝ) < Real.cos (13 * Real.pi / 42) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  linarith [four_cos_two_pi_div_seven_lt]

/-- The house of `ζ₈₄⁻⁹ + ζ₈₄⁻⁷ + ζ₈₄¹⁵ + ζ₈₄²⁵ + ζ₈₄⁷³` (Lemma 4.1.3, item (8e))
is larger than `4 cos(2π/7)`. -/
lemma house_gamma8e_gt : 4 * Real.cos (2 * Real.pi / 7) < house gamma8e := by
  have h84 : gamma8e =
      zeta 84 ^ 75 + zeta 84 ^ 77 + zeta 84 ^ 15 + zeta 84 ^ 25 + zeta 84 ^ 73 := by
    rw [gamma8e_def, zeta_zpow_eq_pow (by norm_num), zeta_zpow_eq_pow (by norm_num),
      zeta_zpow_eq_pow (by norm_num), zeta_zpow_eq_pow (by norm_num),
      zeta_zpow_eq_pow (by norm_num)]
    norm_num
  have halg : IsAlgebraic ℚ gamma8e := by
    rw [h84]
    exact (((((isCyclotomicInt_zeta_pow 84 (by norm_num) 75).add
      (isCyclotomicInt_zeta_pow 84 (by norm_num) 77)).add
      (isCyclotomicInt_zeta_pow 84 (by norm_num) 15)).add
      (isCyclotomicInt_zeta_pow 84 (by norm_num) 25)).add
      (isCyclotomicInt_zeta_pow 84 (by norm_num) 73)).isAlgebraic
  -- Witness conjugate at `u = 47 ∈ (ZMod 84)ˣ`: exponents `[81, 7, 33, 83, 71]`
  -- `re = cos(π/14) + cos(π/6) - cos(3π/14) + cos(π/42) + cos(13π/42) ≈ +2.6196 > 2.53`
  let u : (ZMod 84)ˣ := ZMod.unitOfCoprime 47 (by decide)
  have hle_house : ‖Complex.cyclotomicRingHom 84 u gamma8e‖ ≤ house gamma8e :=
    norm_le_house halg (cyclotomicRingHom_mem_rootSet u halg)
  have hre_le : (Complex.cyclotomicRingHom 84 u gamma8e).re ≤
      ‖Complex.cyclotomicRingHom 84 u gamma8e‖ := Complex.re_le_norm _
  have hre_eq : (Complex.cyclotomicRingHom 84 u gamma8e).re =
      Real.cos (Real.pi / 14) + Real.cos (Real.pi / 6) - Real.cos (3 * Real.pi / 14) +
      Real.cos (Real.pi / 42) + Real.cos (13 * Real.pi / 42) := by
    rw [h84, map_add, map_add, map_add, map_add, cyclotomicRingHom_zeta_pow,
      cyclotomicRingHom_zeta_pow, cyclotomicRingHom_zeta_pow, cyclotomicRingHom_zeta_pow,
      cyclotomicRingHom_zeta_pow]
    have hu : (u : ZMod 84).val = 47 := by decide
    rw [hu]
    simp only [Complex.add_re, Nat.reduceMul, Nat.reduceMod, re_zeta84_pow]
    have h81 : Real.cos (2 * Real.pi * (81 : ℕ) / 84) = Real.cos (Real.pi / 14) := by
      have : 2 * Real.pi * (81 : ℕ) / 84 = -(Real.pi / 14) + 2 * Real.pi := by push_cast; ring
      rw [this, Real.cos_add_two_pi, Real.cos_neg]
    have h7 : Real.cos (2 * Real.pi * (7 : ℕ) / 84) = Real.cos (Real.pi / 6) := by
      congr 1; push_cast; ring
    have h33 : Real.cos (2 * Real.pi * (33 : ℕ) / 84) = -Real.cos (3 * Real.pi / 14) := by
      have : 2 * Real.pi * (33 : ℕ) / 84 = Real.pi - 3 * Real.pi / 14 := by push_cast; ring
      rw [this, Real.cos_pi_sub]
    have h83 : Real.cos (2 * Real.pi * (83 : ℕ) / 84) = Real.cos (Real.pi / 42) := by
      have : 2 * Real.pi * (83 : ℕ) / 84 = -(Real.pi / 42) + 2 * Real.pi := by push_cast; ring
      rw [this, Real.cos_add_two_pi, Real.cos_neg]
    have h71 : Real.cos (2 * Real.pi * (71 : ℕ) / 84) = Real.cos (13 * Real.pi / 42) := by
      have : 2 * Real.pi * (71 : ℕ) / 84 = -(13 * Real.pi / 42) + 2 * Real.pi := by push_cast; ring
      rw [this, Real.cos_add_two_pi, Real.cos_neg]
    rw [h81, h7, h33, h83, h71]; ring
  have hcos_lb : ∀ x : ℝ, 1 - x ^ 2 / 2 ≤ Real.cos x := fun x => Real.one_sub_sq_div_two_le_cos
  have hpi_lt : Real.pi < 3.1416 := Real.pi_lt_d4
  have hpi_gt : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hc1 : (0.97 : ℝ) < Real.cos (Real.pi / 14) := by nlinarith [hcos_lb (Real.pi / 14)]
  have hc2 : (0.86 : ℝ) < Real.cos (Real.pi / 6) := by
    rw [Real.cos_pi_div_six]
    have : (1.72 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith
  have hc3 : Real.cos (3 * Real.pi / 14) < 0.79 := by
    have hx0 : (0 : ℝ) ≤ 3 * Real.pi / 14 := by positivity
    have hx1 : (3 * Real.pi / 14 : ℝ) ≤ 1 := by linarith
    have hb := Real.cos_bound (x := 3 * Real.pi / 14) (by rw [abs_of_nonneg hx0]; exact hx1)
    rw [abs_le, abs_of_nonneg hx0] at hb
    have hx_ge : (0.673 : ℝ) < 3 * Real.pi / 14 := by linarith
    have hx_le : (3 * Real.pi / 14 : ℝ) < 0.674 := by linarith
    have hx2_ge : (0.673 : ℝ) ^ 2 < (3 * Real.pi / 14) ^ 2 := by nlinarith
    have hx4_le : (3 * Real.pi / 14) ^ 4 < (0.674 : ℝ) ^ 4 := by
      have h2 : (3 * Real.pi / 14) ^ 2 < (0.674 : ℝ) ^ 2 := by nlinarith
      nlinarith [sq_nonneg (3 * Real.pi / 14)]
    linarith [hb.right]
  have hc4 : (0.99 : ℝ) < Real.cos (Real.pi / 42) := by nlinarith [hcos_lb (Real.pi / 42)]
  have hc5 : (0.52 : ℝ) < Real.cos (13 * Real.pi / 42) := by nlinarith [hcos_lb (13 * Real.pi / 42)]
  linarith [four_cos_two_pi_div_seven_lt]

/-! ### Item (3) of Lemma 4.1.3: `β = ±(ω + ω⁻¹ + 1)` with `numRoots β = 3` -/

/-- For a root of unity `ω` of order `N`, `ω + ω⁻¹ + 1` is Galois conjugate to
`ζ_N + ζ_N⁻¹ + 1`. -/
private lemma isGaloisConjugate_one_add_rootOfUnity_std {ω : ℂ} (hω : IsRootOfUnity ω) :
    IsGaloisConjugate (ω + ω⁻¹ + 1) (zeta (orderOf ω) + (zeta (orderOf ω))⁻¹ + 1) := by
  have hci_pos : IsCyclotomicInt (ω + ω⁻¹ + 1) :=
    ((IsCyclotomicInt.of_isRootOfUnity hω).add
      (IsCyclotomicInt.of_isRootOfUnity hω.inv)).add IsCyclotomicInt.one
  have hfin : IsOfFinOrder ω := isRootOfUnity_iff_isOfFinOrder.mp hω
  let N : ℕ := orderOf ω
  have hN_pos : 0 < N := orderOf_pos_iff.mpr hfin
  have : NeZero N := ⟨hN_pos.ne'⟩
  obtain ⟨a, ha_cop, hω_eq⟩ : ∃ a : ℕ, Nat.Coprime a N ∧ ω = zeta N ^ a := by
    have hpow : ω ^ N = 1 := pow_orderOf_eq_one ω
    obtain ⟨k, _, hk⟩ := (isPrimitiveRoot_zeta hN_pos).eq_pow_of_pow_eq_one hpow
    refine ⟨k, ?_, hk.symm⟩
    by_cases hk0 : k = 0
    · subst hk0; rw [pow_zero] at hk; subst hk
      have hN1 : N = 1 := by simp [N]
      simp [hN1]
    · have hord_z : orderOf (zeta N) = N := (isPrimitiveRoot_zeta hN_pos).eq_orderOf.symm
      have hord' : N = N / Nat.gcd N k := by
        calc N = orderOf ω := rfl
          _ = orderOf (zeta N ^ k) := by rw [← hk]
          _ = N / Nat.gcd N k := by rw [orderOf_pow' (zeta N) hk0, hord_z]
      have hgcd1 : Nat.gcd N k = 1 := by
        have hdvd := Nat.gcd_dvd_left N k
        have hpos : 0 < Nat.gcd N k := Nat.gcd_pos_of_pos_left k hN_pos
        have hmul := Nat.div_mul_cancel hdvd
        rw [← hord'] at hmul
        nlinarith
      exact (Nat.coprime_iff_gcd_eq_one.mpr hgcd1).symm
  let u : (ZMod N)ˣ := ZMod.unitOfCoprime a ha_cop
  have hcop_inv : Nat.Coprime ((u⁻¹ : (ZMod N)ˣ) : ZMod N).val N := by
    have hunit : IsUnit ((((u⁻¹ : (ZMod N)ˣ) : ZMod N).val : ZMod N)) := by
      rw [ZMod.natCast_zmod_val]; exact (u⁻¹).isUnit
    exact (ZMod.isUnit_iff_coprime _ _).mp hunit
  refine isGaloisConjugate_of_unit (N := N) ((u⁻¹ : (ZMod N)ˣ) : ZMod N).val hcop_inv
    hci_pos.isAlgebraic ?_
  have hunit_eq : ZMod.unitOfCoprime ((u⁻¹ : (ZMod N)ˣ) : ZMod N).val hcop_inv = u⁻¹ := by
    ext; simp [ZMod.unitOfCoprime]
  rw [hunit_eq, hω_eq, map_add, map_add, map_inv₀, map_one, cyclotomicRingHom_zeta_pow]
  have hmul1 : ((u⁻¹ : (ZMod N)ˣ) : ZMod N).val * a % N = 1 % N := by
    have h1 : ((((u⁻¹ : (ZMod N)ˣ) : ZMod N).val * a : ℕ) : ZMod N) = ((1 : ℕ) : ZMod N) := by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val, Nat.cast_one]
      have ha_u : (a : ZMod N) = (u : ZMod N) := by simp [u, ZMod.unitOfCoprime]
      rw [ha_u, ← Units.val_mul, inv_mul_cancel, Units.val_one]
    have h2 := congr_arg ZMod.val h1
    simpa only [ZMod.val_natCast] using h2
  rw [hmul1, ← zeta_pow_mod, pow_one, ← hω_eq]

/-- For `N ≥ 9`, the house of `ζ_N + ζ_N⁻¹ + 1` is at least `4 cos(2π/7)`. -/
private lemma house_one_add_zeta_ge_of_ge_nine {N : ℕ} (hN9 : 9 ≤ N)
    (halg : IsAlgebraic ℚ (zeta N + (zeta N)⁻¹ + 1)) :
    4 * Real.cos (2 * Real.pi / 7) ≤ house (zeta N + (zeta N)⁻¹ + 1) := by
  have hN_pos : 0 < N := by omega
  have hval : zeta N + (zeta N)⁻¹ + 1 = ((1 + 2 * Real.cos (2 * Real.pi / N) : ℝ) : ℂ) := by
    have h := zeta_pow_add_inv hN_pos 1
    rw [pow_one] at h
    rw [h]
    have harg : 2 * Real.pi * (1 : ℕ) / N = 2 * Real.pi / N := by push_cast; ring
    rw [harg]; push_cast; ring
  have hle : (zeta N + (zeta N)⁻¹ + 1).re ≤ house (zeta N + (zeta N)⁻¹ + 1) :=
    (Complex.re_le_norm _).trans (self_norm_le_house halg)
  have hre_val : (zeta N + (zeta N)⁻¹ + 1).re = 1 + 2 * Real.cos (2 * Real.pi / N) := by
    rw [hval, Complex.ofReal_re]
  have hN_real : (9 : ℝ) ≤ N := by exact_mod_cast hN9
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi_lt : Real.pi < 3.1416 := Real.pi_lt_d4
  have hdiv_le : 2 * Real.pi / N ≤ 2 * Real.pi / 9 :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) hN_real
  have hcos_mono : Real.cos (2 * Real.pi / 9) ≤ Real.cos (2 * Real.pi / N) :=
    Real.strictAntiOn_cos.antitoneOn
      ⟨by positivity, by linarith⟩ ⟨by positivity, by linarith⟩ hdiv_le
  have hlb9 : (0.9389 : ℝ) < Real.cos (Real.pi / 9) := by
    have h := Real.one_sub_sq_div_two_le_cos (x := Real.pi / 9)
    nlinarith [sq_nonneg (Real.pi / 9)]
  have hdup9 : Real.cos (2 * Real.pi / 9) = 2 * Real.cos (Real.pi / 9) ^ 2 - 1 := by
    rw [show 2 * Real.pi / 9 = 2 * (Real.pi / 9) by ring, Real.cos_two_mul]
  have hcos9_gt : (0.763 : ℝ) < Real.cos (2 * Real.pi / 9) := by
    rw [hdup9]; nlinarith
  linarith [four_cos_two_pi_div_seven_lt]

/-- If `ω` has order `2`, `3`, `4`, `5` or `6`, then `ω + ω⁻¹ + 1` is a sum of at most two roots
of unity. -/
private lemma numRoots_one_add_le_two_of_small_order {ω : ℂ} (hω : IsRootOfUnity ω)
    (hcases : orderOf ω = 2 ∨ orderOf ω = 3 ∨ orderOf ω = 4 ∨ orderOf ω = 5 ∨ orderOf ω = 6) :
    numRoots (ω + ω⁻¹ + 1) ≤ 2 := by
  rcases hcases with hN | hN | hN | hN | hN
  · have h2 : ω ^ 2 = 1 := hN ▸ pow_orderOf_eq_one ω
    have hne1 : ω ≠ 1 := by
      intro h1; have : orderOf ω = 1 := by simp [h1]
      omega
    have hfac : (ω - 1) * (ω + 1) = ω ^ 2 - 1 := by ring
    rw [h2, sub_self] at hfac
    have hωm1 : ω = -1 := by
      linear_combination (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne1)
    have heq : ω + ω⁻¹ + 1 = -1 := by rw [hωm1]; norm_num
    rw [heq]
    exact (numRoots_le_of_sum ![-1] (fun i => by fin_cases i; exact isRootOfUnity_neg_one)
      (by simp)).trans (by norm_num)
  · have hsum0 : ω + ω⁻¹ + 1 = 0 := by
      have h3 : ω ^ 3 = 1 := hN ▸ pow_orderOf_eq_one ω
      have hne1 : ω ≠ 1 := by
        intro h1; have : orderOf ω = 1 := by simp [h1]
        omega
      have hfac : (ω - 1) * (ω ^ 2 + ω + 1) = ω ^ 3 - 1 := by ring
      rw [h3, sub_self] at hfac
      have h0 := (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne1)
      have hinv : ω⁻¹ = ω ^ 2 :=
        (eq_inv_of_mul_eq_one_right (by rw [← pow_succ', h3])).symm
      rw [hinv]; linear_combination h0
    rw [hsum0, numRoots_zero]; omega
  · have hsum1 : ω + ω⁻¹ + 1 = 1 := by
      have h4 : ω ^ 4 = 1 := hN ▸ pow_orderOf_eq_one ω
      have h2 : ω ^ 2 ≠ 1 := by
        intro h
        have hdvd : orderOf ω ∣ 2 := orderOf_dvd_of_pow_eq_one h
        rw [hN] at hdvd; norm_num at hdvd
      have hfac : (ω ^ 2 - 1) * (ω ^ 2 + 1) = ω ^ 4 - 1 := by ring
      rw [h4, sub_self] at hfac
      have h0 := (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr h2)
      have hinv : ω⁻¹ = -ω :=
        (eq_inv_of_mul_eq_one_right (by linear_combination -h0)).symm
      rw [hinv]; ring
    rw [hsum1]
    exact (numRoots_le_of_sum ![1] (fun i => by fin_cases i; exact isRootOfUnity_one)
      (by simp)).trans (by norm_num)
  · have h5 : ω ^ 5 = 1 := hN ▸ pow_orderOf_eq_one ω
    have hne1 : ω ≠ 1 := by
      intro h1; have : orderOf ω = 1 := by simp [h1]
      omega
    have hfac : (ω - 1) * (1 + ω + ω ^ 2 + ω ^ 3 + ω ^ 4) = ω ^ 5 - 1 := by ring
    rw [h5, sub_self] at hfac
    have h0 := (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne1)
    have hinv : ω⁻¹ = ω ^ 4 :=
      (eq_inv_of_mul_eq_one_right (by rw [← pow_succ', h5])).symm
    have heq : ω + ω⁻¹ + 1 = -(ω ^ 2) + -(ω ^ 3) := by
      rw [hinv]; linear_combination h0
    exact numRoots_le_of_sum ![-(ω ^ 2), -(ω ^ 3)]
      (fun i => by fin_cases i <;> [exact (hω.pow 2).neg; exact (hω.pow 3).neg])
      (by rw [Fin.sum_univ_two]; exact heq.symm)
  · have h6 : ω ^ 6 = 1 := hN ▸ pow_orderOf_eq_one ω
    have h3 : ω ^ 3 ≠ 1 := by
      intro h; have hdvd : orderOf ω ∣ 3 := orderOf_dvd_of_pow_eq_one h
      rw [hN] at hdvd; norm_num at hdvd
    have hfac1 : (ω ^ 3 - 1) * (ω ^ 3 + 1) = ω ^ 6 - 1 := by ring
    rw [h6, sub_self] at hfac1
    have h3m : ω ^ 3 = -1 := by
      linear_combination (mul_eq_zero.mp hfac1).resolve_left (sub_ne_zero.mpr h3)
    have hne_m1 : ω ≠ -1 := by
      intro h; have h2 : ω ^ 2 = 1 := by rw [h]; norm_num
      have hdvd : orderOf ω ∣ 2 := orderOf_dvd_of_pow_eq_one h2
      rw [hN] at hdvd; norm_num at hdvd
    have hfac2 : (ω + 1) * (ω ^ 2 - ω + 1) = ω ^ 3 + 1 := by ring
    rw [h3m, neg_add_cancel] at hfac2
    have h0 := (mul_eq_zero.mp hfac2).resolve_left
      (by intro h; apply hne_m1; linear_combination h)
    have hinv : ω⁻¹ = -(ω ^ 2) :=
      (eq_inv_of_mul_eq_one_right (by calc ω * -(ω ^ 2) = -(ω ^ 3) := by ring
        _ = 1 := by rw [h3m]; norm_num)).symm
    have heq : ω + ω⁻¹ + 1 = 1 + 1 := by rw [hinv]; linear_combination -h0
    exact numRoots_le_of_sum ![1, 1] (fun i => by fin_cases i <;> exact isRootOfUnity_one)
      (by rw [Fin.sum_univ_two]; exact heq.symm)

/-- Theorem 4.2.10 for item (3) of Lemma 4.1.3: if `numRoots β = 3` and `β = ±(ω + ω⁻¹ + 1)`
for a root of unity `ω`, then `4 cos(2π/7) ≤ house β` or `ConjTenExceptions β`. In the second
case `ω` has order `7` or `8` and `β` or `-β` is conjugate to `1 + 2 cos(2π/7)` or `1 + √2`. -/
theorem one_add_rootOfUnity_add_inv_classification {β ω : ℂ} (hω : IsRootOfUnity ω)
    (hnum : numRoots β = 3)
    (hβ : β = ω + ω⁻¹ + 1 ∨ β = -(ω + ω⁻¹ + 1)) :
    4 * Real.cos (2 * Real.pi / 7) ≤ house β ∨ ConjTenExceptions β := by
  have hci_pos : IsCyclotomicInt (ω + ω⁻¹ + 1) :=
    ((IsCyclotomicInt.of_isRootOfUnity hω).add
      (IsCyclotomicInt.of_isRootOfUnity hω.inv)).add IsCyclotomicInt.one
  have hnum_pos : numRoots (ω + ω⁻¹ + 1) = 3 := by
    rcases hβ with rfl | rfl
    · exact hnum
    · rwa [numRoots_neg hci_pos] at hnum
  have hhouse_eq : house β = house (ω + ω⁻¹ + 1) := by
    rcases hβ with rfl | rfl
    · rfl
    · exact house_neg hci_pos
  let N : ℕ := orderOf ω
  have hN_pos : 0 < N := orderOf_pos_iff.mpr (isRootOfUnity_iff_isOfFinOrder.mp hω)
  have hconj_std : IsGaloisConjugate (ω + ω⁻¹ + 1) (zeta N + (zeta N)⁻¹ + 1) :=
    isGaloisConjugate_one_add_rootOfUnity_std hω
  by_cases hN1 : N = 1
  · left
    rw [hhouse_eq, house_eq_of_isGaloisConjugate hconj_std, hN1]
    have hz1 : zeta 1 = 1 := by simpa using zeta_pow_self 1
    have h3 : zeta 1 + (zeta 1)⁻¹ + 1 = (3 : ℂ) := by rw [hz1]; norm_num
    rw [h3]
    have h3alg : IsAlgebraic ℚ (3 : ℂ) := isAlgebraic_natCast 3
    have hle : ‖(3 : ℂ)‖ ≤ house (3 : ℂ) := self_norm_le_house h3alg
    norm_num at hle
    linarith [four_cos_two_pi_div_seven_lt]
  by_cases hN7 : N = 7
  · right
    have hval : zeta 7 + (zeta 7)⁻¹ + 1 = (exc3 : ℂ) := by
      rw [exc3_def]
      have h := zeta_pow_add_inv (by norm_num : 0 < 7) 1
      rw [pow_one] at h
      rw [h]
      have harg : 2 * Real.pi * (1 : ℕ) / (7 : ℕ) = 2 * Real.pi / 7 := by push_cast; ring
      rw [harg]; push_cast; ring
    rw [hN7, hval] at hconj_std
    right; right; left
    rcases hβ with rfl | rfl
    · exact Or.inl hconj_std
    · exact Or.inr (by simpa using hconj_std)
  by_cases hN8 : N = 8
  · right
    have hval : zeta 8 + (zeta 8)⁻¹ + 1 = (exc8 : ℂ) := by
      rw [exc8_eq_one_add_zeta8]; ring
    rw [hN8, hval] at hconj_std
    right; right; right; right; right; right; right; left
    rcases hβ with rfl | rfl
    · exact Or.inl hconj_std
    · exact Or.inr (by simpa using hconj_std)
  by_cases hN9 : 9 ≤ N
  · left
    rw [hhouse_eq, house_eq_of_isGaloisConjugate hconj_std]
    exact house_one_add_zeta_ge_of_ge_nine hN9 hconj_std.isAlgebraic_right
  · exfalso
    have hcases : N = 2 ∨ N = 3 ∨ N = 4 ∨ N = 5 ∨ N = 6 := by omega
    have hle2 := numRoots_one_add_le_two_of_small_order hω hcases
    omega

/-! ### The bound `76/33` for `exc5`, ..., `exc10` and the deduction of Corollary 4.2.12 -/

/-- `76/33 ≤ 1 + 2 cos(4π/13) + 2 cos(6π/13)`. -/
lemma exc5_ge_76_div_33 : (76 / 33 : ℝ) ≤ exc5 := by
  rw [exc5_def]
  have hpi_lt : Real.pi < 3.1416 := Real.pi_lt_d4
  have hpi_gt : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hcos_lb : ∀ x : ℝ, 1 - x ^ 2 / 2 ≤ Real.cos x := fun x => Real.one_sub_sq_div_two_le_cos
  -- `cos(4π/13) = 2 cos²(2π/13) - 1`, `cos(2π/13) ≥ 1 - (2π/13)²/2 > 0.883` ⇒ `cos(4π/13) > 0.559`
  have hc2 : (0.883 : ℝ) < Real.cos (2 * Real.pi / 13) := by
    have h2 : (2 * Real.pi / 13) ^ 2 < (0.4834 : ℝ) ^ 2 := by nlinarith
    linarith [hcos_lb (2 * Real.pi / 13)]
  have hc4 : (0.559 : ℝ) < Real.cos (4 * Real.pi / 13) := by
    rw [show 4 * Real.pi / 13 = 2 * (2 * Real.pi / 13) by ring, Real.cos_two_mul]
    nlinarith
  -- `cos(6π/13) = sin(π/26) > 0.11`, so `1 + 2*0.559 + 2*0.11 = 2.338 > 76/33`
  have hs6 : (0.11 : ℝ) < Real.cos (6 * Real.pi / 13) := by
    rw [show 6 * Real.pi / 13 = Real.pi / 2 - Real.pi / 26 by ring, Real.cos_pi_div_two_sub]
    have hx0 : (0 : ℝ) ≤ Real.pi / 26 := by positivity
    have hx1 : (Real.pi / 26 : ℝ) ≤ 1 := by linarith
    have hb := Real.sin_bound (x := Real.pi / 26) (by rw [abs_of_nonneg hx0]; exact hx1)
    rw [abs_le, abs_of_nonneg hx0] at hb
    have hx_ge : (0.12 : ℝ) < Real.pi / 26 := by linarith
    have hx_le : (Real.pi / 26 : ℝ) < 0.121 := by linarith
    have hx3_le : (Real.pi / 26) ^ 3 < (0.121 : ℝ) ^ 3 := by
      have h2 : (Real.pi / 26) ^ 2 < (0.121 : ℝ) ^ 2 := by nlinarith
      nlinarith [sq_nonneg (Real.pi / 26)]
    have hx5_le : (Real.pi / 26) ^ 5 < (0.121 : ℝ) ^ 5 := by
      have h2 : (Real.pi / 26) ^ 2 < (0.121 : ℝ) ^ 2 := by nlinarith
      nlinarith [sq_nonneg (Real.pi / 26), sq_nonneg ((Real.pi / 26) ^ 2)]
    linarith [hb.left]
  linarith

/-- `76/33 ≤ 1 + 2 cos(2π/11) + 2 cos(6π/11)`. -/
lemma exc6_ge_76_div_33 : (76 / 33 : ℝ) ≤ exc6 := by
  rw [exc6_def]
  have hpi_lt : Real.pi < 3.1416 := Real.pi_lt_d4
  have hpi_gt : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hcos_lb : ∀ x : ℝ, 1 - x ^ 2 / 2 ≤ Real.cos x := fun x => Real.one_sub_sq_div_two_le_cos
  -- `cos(2π/11) ≥ 1 - (2π/11)²/2 > 0.836`
  -- `cos(6π/11) = -sin(π/22)`, and `sin(π/22) ≤ π/22 < 0.143`
  -- `1 + 2 * 0.836 - 2 * 0.143 = 2.386 > 2.304 > 76/33`
  have hc2 : (0.836 : ℝ) < Real.cos (2 * Real.pi / 11) := by
    nlinarith [hcos_lb (2 * Real.pi / 11)]
  have hc6 : -(0.143 : ℝ) < Real.cos (6 * Real.pi / 11) := by
    rw [show 6 * Real.pi / 11 = Real.pi / 22 + Real.pi / 2 by ring, Real.cos_add_pi_div_two]
    have hs : Real.sin (Real.pi / 22) ≤ Real.pi / 22 := Real.sin_le (by positivity)
    linarith
  linarith

/-- `76/33 ≤ 2 cos(π/30) + 2 cos(13π/30)`. -/
lemma exc7_ge_76_div_33 : (76 / 33 : ℝ) ≤ exc7 := by
  rw [exc7_def]
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  have hpi_gt : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hcos_lb : ∀ x : ℝ, 1 - x ^ 2 / 2 ≤ Real.cos x := fun x => Real.one_sub_sq_div_two_le_cos
  -- `cos(π/30) > 0.99`, `cos(13π/30) = sin(π/15) > 0.20` ⇒ `2*(0.99 + 0.20) = 2.38 > 76/33`
  have hc1 : (0.99 : ℝ) < Real.cos (Real.pi / 30) := by nlinarith [hcos_lb (Real.pi / 30)]
  have hc13 : (0.20 : ℝ) < Real.cos (13 * Real.pi / 30) := by
    rw [show 13 * Real.pi / 30 = Real.pi / 2 - Real.pi / 15 by ring, Real.cos_pi_div_two_sub]
    have hx0 : (0 : ℝ) ≤ Real.pi / 15 := by positivity
    have hx1 : (Real.pi / 15 : ℝ) ≤ 1 := by linarith
    have hb := Real.sin_bound (x := Real.pi / 15) (by rw [abs_of_nonneg hx0]; exact hx1)
    rw [abs_le, abs_of_nonneg hx0] at hb
    have hx_ge : (0.209 : ℝ) < Real.pi / 15 := by linarith
    have hx_le : (Real.pi / 15 : ℝ) < 0.211 := by linarith
    have hx3_le : (Real.pi / 15) ^ 3 < (0.211 : ℝ) ^ 3 := by
      have h2 : (Real.pi / 15) ^ 2 < (0.211 : ℝ) ^ 2 := by nlinarith
      nlinarith [sq_nonneg (Real.pi / 15)]
    have hx5_le : (Real.pi / 15) ^ 5 < (0.211 : ℝ) ^ 5 := by
      have h2 : (Real.pi / 15) ^ 2 < (0.211 : ℝ) ^ 2 := by nlinarith
      nlinarith [sq_nonneg (Real.pi / 15), sq_nonneg ((Real.pi / 15) ^ 2)]
    linarith [hb.left]
  linarith

/-- `76/33 ≤ 1 + √2`. -/
lemma exc8_ge_76_div_33 : (76 / 33 : ℝ) ≤ exc8 := by
  rw [exc8_def]
  have hs2 : (1.4 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  linarith

/-- `76/33 ≤ √6`. -/
lemma exc9_ge_76_div_33 : (76 / 33 : ℝ) ≤ exc9 := by
  rw [exc9_def]
  have hs6 : (2.4 : ℝ) < Real.sqrt 6 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  linarith

/-- `76/33 ≤ 2 cos(11π/42) + 2 cos(13π/42)`. -/
lemma exc10_ge_76_div_33 : (76 / 33 : ℝ) ≤ exc10 := by
  rw [exc10_def]
  have hpi_lt : Real.pi < 3.1416 := Real.pi_lt_d4
  have hpi_gt : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hcos_lb : ∀ x : ℝ, 1 - x ^ 2 / 2 ≤ Real.cos x := fun x => Real.one_sub_sq_div_two_le_cos
  -- `cos(11π/42) > 1 - (11π/42)²/2 > 0.66`, `cos(13π/42) > 1 - (13π/42)²/2 > 0.52`
  -- `2 * (0.66 + 0.52) = 2.36 > 76/33`
  have hc11 : (0.66 : ℝ) < Real.cos (11 * Real.pi / 42) := by
    nlinarith [hcos_lb (11 * Real.pi / 42)]
  have hc13 : (0.52 : ℝ) < Real.cos (13 * Real.pi / 42) := by
    nlinarith [hcos_lb (13 * Real.pi / 42)]
  linarith

/-- `β` or `-β` is Galois conjugate to one of the four numbers `(√3 + √7)/2`, `√5`,
`1 + 2 cos(2π/7)`, `(1 + √5)/√2` of Corollary 4.2.12 (`exc1`, ..., `exc4`). The paper's wording
has no sign; it is needed for `-(1 + 2 cos(2π/7))`. -/
def ConjFourExceptions (β : ℂ) : Prop :=
  let eqOrNeg (x : ℝ) : Prop := IsGaloisConjugate β (x : ℂ) ∨ IsGaloisConjugate (-β) (x : ℂ)
  eqOrNeg exc1 ∨ eqOrNeg exc2 ∨ eqOrNeg exc3 ∨ eqOrNeg exc4

/-- Unfolding of `ConjFourExceptions` as a disjunction of eight conjugacy statements. -/
lemma conjFourExceptions_iff (β : ℂ) : ConjFourExceptions β ↔
    (IsGaloisConjugate β (exc1 : ℂ) ∨ IsGaloisConjugate (-β) (exc1 : ℂ)) ∨
    (IsGaloisConjugate β (exc2 : ℂ) ∨ IsGaloisConjugate (-β) (exc2 : ℂ)) ∨
    (IsGaloisConjugate β (exc3 : ℂ) ∨ IsGaloisConjugate (-β) (exc3 : ℂ)) ∨
    (IsGaloisConjugate β (exc4 : ℂ) ∨ IsGaloisConjugate (-β) (exc4 : ℂ)) := by
  rfl

/-- Corollary 4.2.12 from the conclusion of Theorem 4.2.10: if a cyclotomic integer `β` with
`numRoots β ≥ 3` satisfies `numRoots β ≤ 2`, `4 cos(2π/7) ≤ house β` or `ConjTenExceptions β`,
then `ConjFourExceptions β` or `76/33 ≤ house β`. -/
lemma conjFourExceptions_or_le_house_of_cases {β : ℂ} (hβ : IsCyclotomicInt β) (h3 : 3 ≤ numRoots β)
    (huse : numRoots β ≤ 2 ∨ 4 * Real.cos (2 * Real.pi / 7) ≤ house β ∨ ConjTenExceptions β) :
    ConjFourExceptions β ∨ (76 / 33 : ℝ) ≤ house β := by
  have hge_of_conj : ∀ {x : ℝ}, (76 / 33 : ℝ) ≤ x →
      (IsGaloisConjugate β (x : ℂ) ∨ IsGaloisConjugate (-β) (x : ℂ)) →
      (76 / 33 : ℝ) ≤ house β := by
    intro x hx hconj
    have hx_le : x ≤ house (x : ℂ) := by
      have halg : IsAlgebraic ℚ (x : ℂ) := by
        rcases hconj with h | h <;> exact h.isAlgebraic_right
      have h1 := self_norm_le_house halg
      have h2 : x ≤ ‖(x : ℂ)‖ := by rw [Complex.norm_real]; exact le_abs_self x
      exact h2.trans h1
    rcases hconj with h | h
    · rw [house_eq_of_isGaloisConjugate h]; linarith
    · rw [← house_neg hβ, house_eq_of_isGaloisConjugate h]; linarith
  rcases huse with hle2 | h4cos | hexc
  · omega
  · exact Or.inr (le_trans (le_of_lt seventy_six_div_thirty_three_lt_four_cos) h4cos)
  · rcases hexc with h1 | h2 | h3' | h4 | h5 | h6 | h7 | h8 | h9 | h10
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr (Or.inl h2))
    · exact Or.inl (Or.inr (Or.inr (Or.inl h3')))
    · exact Or.inl (Or.inr (Or.inr (Or.inr h4)))
    · exact Or.inr (hge_of_conj exc5_ge_76_div_33 h5)
    · exact Or.inr (hge_of_conj exc6_ge_76_div_33 h6)
    · exact Or.inr (hge_of_conj exc7_ge_76_div_33 h7)
    · exact Or.inr (hge_of_conj exc8_ge_76_div_33 h8)
    · exact Or.inr (hge_of_conj exc9_ge_76_div_33 h9)
    · exact Or.inr (hge_of_conj exc10_ge_76_div_33 h10)

end Papers.arxiv_1004_0665
