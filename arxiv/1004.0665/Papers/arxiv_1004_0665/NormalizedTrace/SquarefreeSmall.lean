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

public import Papers.arxiv_1004_0665.NormalizedTrace.PrimePower

import Mathlib.Analysis.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.NumberTheory.Real.Irrational

/-!
# A prime `p ≥ 11` exactly dividing the conductor: at most four nonzero coefficients

This file begins the case analysis of Section 6 of Calegari, Morrison, Snyder, *Cyclotomic
integers, fusion categories, and subfactors* (arXiv:1004.0665v2). There `N = p * M` with `p ∤ M`,
a real cyclotomic integer `β ∈ ℚ(ζ_N)` is written as `β = ∑ i : Fin p, α i * ζ_p ^ i` with
`α i ∈ ℚ(ζ_M)`, and `X` denotes the number of nonzero `α i`. The file treats `X = 2`
(Section 6.2), `X = 3` (Section 6.3) and `X = 4` (Section 6.5) for `p ≥ 11` and `λ = 0`, and
provides the trigonometric estimates and the explicit computations at `p = 11` and `p = 13`
used in Sections 6.6 and 6.7.

## Main results

* `exists_unit_cos_ge`: the pigeonhole step of Sections 6.2 and 6.3. For every angle `φ` there is
  `r ∈ {1, ..., p - 1}` with `cos (φ + 2π r / p) ≥ cos (2π / p)`.
* `house_alpha13`: `house ((1 + √13) / 2) = (1 + √13) / 2`.
* `exists_conj_S4_p11`: for `p = 11`, a sum `ζ ^ i₁ + ζ ^ (-i₁) + ζ ^ i₂ + ζ ^ (-i₂)` has a
  conjugate at least `1.35` and a conjugate at most `-1.35` (used in Section 6.6).
* `p13_six_term_classification`: for `p = 13`, a sum `S₆` of three pairs `ζ ^ i + ζ ^ (-i)` has
  `house S₆ ≥ 76 / 33` unless `-S₆` is conjugate to `(1 + √13) / 2` (used in Section 6.7).
* `exists_two_pairs_of_card_four`, `exists_zero_two_pairs_of_card_five`,
  `exists_three_pairs_of_card_six`: when `star (α i) = α (-i)`, a support of size `4`, `5`, `6`
  has the form `{±i₁, ±i₂}`, `{0, ±i₁, ±i₂}`, `{±i₁, ±i₂, ±i₃}`.
* `cassels_ordered_pair_bound`: the form of Equation (1) of Section 6.4 used in the case
  analysis, `(p - X) * S + D ≤ (p - 1) * normTrace β` when `S ≤ ∑ i, normTrace (α i)` and there
  are at least `2 * D` ordered pairs of distinct nonzero coefficients.
* `squarefree_conductor_X2`, `squarefree_conductor_X3`, `squarefree_conductor_X4`: the cases
  `X = 2`, `X = 3`, `X = 4` are impossible for `p ≥ 11`.

## Implementation notes

As in `NormalizedTrace/PrimePower.lean`, the case lemmas assume `6 ≤ numRoots β` where the paper
appeals to Corollary 4.2.12 for sums of at most five roots of unity, and they take the reality
condition in the form `star (α i) = α (-i)` (that is, `λ = 0`, which Lemma 6.0.1 and Lemma 6.4.2
justify for small `X`). Section 6.2 of the paper covers `p ≥ 7`; only `p ≥ 11` is needed and
proved here.
-/

public section

open scoped BigOperators ComplexConjugate Real
open Complex Finset

namespace Papers.arxiv_1004_0665

attribute [local instance] Complex.isCyclotomicExtension_cyclotomicIntermediateField

/-! ### The pigeonhole step and cosine bounds for `p = 11` and `p = 13` -/

/-- For any integer `p ≥ 3` and any angle `φ : ℝ`, there exists `r ∈ {1, ..., p - 1}` such that
`cos(2π / p) ≤ cos(φ + 2π r / p)`. -/
lemma exists_unit_cos_ge {p : ℕ} (hp : 3 ≤ p) (φ : ℝ) :
    ∃ r : ℕ, 1 ≤ r ∧ r < p ∧
      Real.cos (2 * Real.pi / p) ≤ Real.cos (φ + 2 * Real.pi * r / p) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hp_pos : (0 : ℝ) < p := by positivity
  set t := φ / (2 * Real.pi)
  set x := t - ⌊t⌋
  have hx0 : 0 ≤ x := Int.fract_nonneg t
  have hx1 : x < 1 := Int.fract_lt_one t
  have hφ_eq : ∀ r : ℕ, φ + 2 * Real.pi * r / p =
      2 * Real.pi * (x + (r : ℝ) / p) + (⌊t⌋ : ℝ) * (2 * Real.pi) := fun r => by
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    simp only [x, t]; field_simp; ring
  have hcos_shift : ∀ (r : ℕ) (m : ℤ),
      Real.cos (φ + 2 * Real.pi * r / p) =
        Real.cos (2 * Real.pi * (x + (r : ℝ) / p - m)) := fun r m => by
    rw [hφ_eq r]
    have hper : 2 * Real.pi * (x + (r : ℝ) / p) + (⌊t⌋ : ℝ) * (2 * Real.pi) =
        2 * Real.pi * (x + (r : ℝ) / p - m) + ((⌊t⌋ + m : ℤ) : ℝ) * (2 * Real.pi) := by
      push_cast; ring
    rw [hper, Real.cos_add_int_mul_two_pi]
  have hcos_of_abs : ∀ (r : ℕ) (m : ℤ), |x + (r : ℝ) / p - m| ≤ 1 / (p : ℝ) →
      Real.cos (2 * Real.pi / p) ≤ Real.cos (φ + 2 * Real.pi * r / p) := by
    intro r m habs
    rw [hcos_shift r m]
    have harg : |2 * Real.pi * (x + (r : ℝ) / p - m)| ≤ 2 * Real.pi / p := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
      calc 2 * Real.pi * |x + (r : ℝ) / p - m|
          ≤ 2 * Real.pi * (1 / (p : ℝ)) := by gcongr
        _ = 2 * Real.pi / p := by ring
    have hle_pi : 2 * Real.pi / p ≤ Real.pi := by
      rw [div_le_iff₀ hp_pos]
      have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hp
      nlinarith
    have hanti := Real.strictAntiOn_cos.antitoneOn
      ⟨abs_nonneg _, le_trans harg hle_pi⟩ ⟨by positivity, hle_pi⟩ harg
    rwa [Real.cos_abs] at hanti
  by_cases hx_zero : x = 0
  · refine ⟨1, le_refl 1, by omega, hcos_of_abs 1 0 ?_⟩
    simp [hx_zero]
  · have hx_pos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hx_zero)
    have hpx_pos : 0 < (p : ℝ) * (1 - x) := by nlinarith
    have hpx_lt : (p : ℝ) * (1 - x) < p := by nlinarith
    set n := ⌊(p : ℝ) * (1 - x)⌋₊
    have hn_le : (n : ℝ) ≤ (p : ℝ) * (1 - x) := Nat.floor_le hpx_pos.le
    have hn_lt : (p : ℝ) * (1 - x) < (n : ℝ) + 1 := Nat.lt_floor_add_one _
    have hn_lt_p : n < p := by exact_mod_cast (lt_of_le_of_lt hn_le hpx_lt)
    by_cases hn0 : n = 0
    · refine ⟨1, le_refl 1, by omega, hcos_of_abs 1 1 ?_⟩
      rw [hn0] at hn_lt
      have h1 : (p : ℝ) * (1 - x) < 1 := by simpa using hn_lt
      have hrew : x + (1 : ℕ) / (p : ℝ) - (1 : ℤ) = ((p : ℝ) * (x - 1) + 1) / (p : ℝ) := by
        push_cast; field_simp; ring
      rw [abs_le, hrew]
      constructor
      · rw [← neg_div]; exact div_le_div_of_nonneg_right (by linarith) hp_pos.le
      · exact div_le_div_of_nonneg_right (by nlinarith) hp_pos.le
    · refine ⟨n, Nat.pos_of_ne_zero hn0, hn_lt_p, hcos_of_abs n 1 ?_⟩
      have hrew : x + (n : ℝ) / (p : ℝ) - (1 : ℤ) = ((p : ℝ) * (x - 1) + (n : ℝ)) / (p : ℝ) := by
        push_cast; field_simp; ring
      rw [abs_le, hrew]
      constructor
      · rw [← neg_div]; exact div_le_div_of_nonneg_right (by linarith) hp_pos.le
      · exact div_le_div_of_nonneg_right (by linarith) hp_pos.le

/-- `cos (2π / 11) ≥ 0.836`. -/
lemma cos_two_pi_div_11_ge : (836 / 1000 : ℝ) ≤ Real.cos (2 * Real.pi / 11) := by
  have hpi : Real.pi < 3.1416 := Real.pi_lt_d4
  have hpi0 : 0 < Real.pi := Real.pi_pos
  have hlb := Real.one_sub_sq_div_two_le_cos (x := 2 * Real.pi / 11)
  nlinarith [sq_nonneg (2 * Real.pi / 11)]

/-- A lower bound for `sin x` on `[0, 1]`, from `Real.sin_bound`. -/
private lemma sin_ge_of_unit {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x - x ^ 3 / 6 - x ^ 5 / 100 ≤ Real.sin x := by
  have hb := Real.sin_bound (x := x) (by rw [abs_of_nonneg hx0]; exact hx1)
  rw [abs_le, abs_of_nonneg hx0] at hb
  linarith [hb.left]

/-- Rational bounds on `2 cos (2π k / 11)` for `k = 1, ..., 5`. -/
private lemma cos11_bounds :
    (167 / 100 : ℝ) ≤ 2 * Real.cos (2 * Real.pi / 11) ∧
    (78 / 100 : ℝ) ≤ 2 * Real.cos (2 * Real.pi * 2 / 11) ∧
    (-29 / 100 : ℝ) ≤ 2 * Real.cos (2 * Real.pi * 3 / 11) ∧
    2 * Real.cos (2 * Real.pi * 3 / 11) ≤ -28 / 100 ∧
    2 * Real.cos (2 * Real.pi * 4 / 11) ≤ -126 / 100 ∧
    2 * Real.cos (2 * Real.pi * 5 / 11) ≤ -191 / 100 := by
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < 3.1416 := Real.pi_lt_d4
  have hc1 : (836 / 1000 : ℝ) ≤ Real.cos (2 * Real.pi / 11) := cos_two_pi_div_11_ge
  have hc2 : (39 / 100 : ℝ) ≤ Real.cos (2 * Real.pi * 2 / 11) := by
    have hdup : Real.cos (2 * Real.pi * 2 / 11) =
        2 * Real.cos (2 * Real.pi / 11) ^ 2 - 1 := by
      rw [show 2 * Real.pi * 2 / 11 = 2 * (2 * Real.pi / 11) by ring, Real.cos_two_mul]
    rw [hdup]; nlinarith
  have hc3_eq : Real.cos (2 * Real.pi * 3 / 11) = -Real.sin (Real.pi / 22) := by
    rw [show 2 * Real.pi * 3 / 11 = Real.pi / 22 + Real.pi / 2 by ring, Real.cos_add_pi_div_two]
  have hx30 : 0 ≤ Real.pi / 22 := by positivity
  have hx31 : Real.pi / 22 ≤ 1 := by linarith
  have hc3_lo : (-29 / 200 : ℝ) ≤ Real.cos (2 * Real.pi * 3 / 11) := by
    rw [hc3_eq]; linarith [Real.sin_le hx30]
  have hc3_hi : Real.cos (2 * Real.pi * 3 / 11) ≤ -28 / 200 := by
    rw [hc3_eq]
    have hs := sin_ge_of_unit hx30 hx31
    have hx3_hi : Real.pi / 22 < 15 / 100 := by linarith
    have hx3_lo : (1427 / 10000 : ℝ) < Real.pi / 22 := by linarith
    have hpow3 : (Real.pi / 22) ^ 3 < (15 / 100 : ℝ) ^ 3 :=
      pow_lt_pow_left₀ hx3_hi hx30 (by norm_num)
    have hpow5 : (Real.pi / 22) ^ 5 < (15 / 100 : ℝ) ^ 5 :=
      pow_lt_pow_left₀ hx3_hi hx30 (by norm_num)
    linarith
  have hc4_hi : Real.cos (2 * Real.pi * 4 / 11) ≤ -63 / 100 := by
    have heq : Real.cos (2 * Real.pi * 4 / 11) = -Real.cos (3 * Real.pi / 11) := by
      rw [show 2 * Real.pi * 4 / 11 = Real.pi - 3 * Real.pi / 11 by ring, Real.cos_pi_sub]
    rw [heq]
    have hlb := Real.one_sub_sq_div_two_le_cos (x := 3 * Real.pi / 11)
    nlinarith [sq_nonneg (3 * Real.pi / 11)]
  have hc5_hi : Real.cos (2 * Real.pi * 5 / 11) ≤ -955 / 1000 := by
    have heq : Real.cos (2 * Real.pi * 5 / 11) = -Real.cos (Real.pi / 11) := by
      rw [show 2 * Real.pi * 5 / 11 = Real.pi - Real.pi / 11 by ring, Real.cos_pi_sub]
    rw [heq]
    have hlb := Real.one_sub_sq_div_two_le_cos (x := Real.pi / 11)
    nlinarith [sq_nonneg (Real.pi / 11)]
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- Rational bounds on `2 cos (2π k / 13)` for `k = 1, ..., 6`. -/
private lemma cos13_bounds :
    (176 / 100 : ℝ) ≤ 2 * Real.cos (2 * Real.pi / 13) ∧
    (108 / 100 : ℝ) ≤ 2 * Real.cos (2 * Real.pi * 2 / 13) ∧
    (24 / 100 : ℝ) ≤ 2 * Real.cos (2 * Real.pi * 3 / 13) ∧
    2 * Real.cos (2 * Real.pi * 3 / 13) ≤ 25 / 100 ∧
    2 * Real.cos (2 * Real.pi * 4 / 13) ≤ -70 / 100 ∧
    2 * Real.cos (2 * Real.pi * 5 / 13) ≤ -147 / 100 ∧
    2 * Real.cos (2 * Real.pi * 6 / 13) ≤ -194 / 100 := by
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < 3.1416 := Real.pi_lt_d4
  have hc1 : (88 / 100 : ℝ) ≤ Real.cos (2 * Real.pi / 13) := by
    have hlb := Real.one_sub_sq_div_two_le_cos (x := 2 * Real.pi / 13)
    nlinarith [sq_nonneg (2 * Real.pi / 13)]
  have hc2 : (54 / 100 : ℝ) ≤ Real.cos (2 * Real.pi * 2 / 13) := by
    have hdup : Real.cos (2 * Real.pi * 2 / 13) =
        2 * Real.cos (2 * Real.pi / 13) ^ 2 - 1 := by
      rw [show 2 * Real.pi * 2 / 13 = 2 * (2 * Real.pi / 13) by ring, Real.cos_two_mul]
    rw [hdup]; nlinarith
  have hc3_eq : Real.cos (2 * Real.pi * 3 / 13) = Real.sin (Real.pi / 26) := by
    rw [show 2 * Real.pi * 3 / 13 = Real.pi / 2 - Real.pi / 26 by ring, Real.cos_pi_div_two_sub]
  have hx30 : 0 ≤ Real.pi / 26 := by positivity
  have hx31 : Real.pi / 26 ≤ 1 := by linarith
  have hc3_lo : (12 / 100 : ℝ) ≤ Real.cos (2 * Real.pi * 3 / 13) := by
    rw [hc3_eq]
    have hs := sin_ge_of_unit hx30 hx31
    have hhi : Real.pi / 26 < 13 / 100 := by linarith
    have hlo : (1208 / 10000 : ℝ) < Real.pi / 26 := by linarith
    have h3 : (Real.pi / 26) ^ 3 < (13 / 100 : ℝ) ^ 3 := pow_lt_pow_left₀ hhi hx30 (by norm_num)
    have h5 : (Real.pi / 26) ^ 5 < (13 / 100 : ℝ) ^ 5 := pow_lt_pow_left₀ hhi hx30 (by norm_num)
    linarith
  have hc3_hi : Real.cos (2 * Real.pi * 3 / 13) ≤ 125 / 1000 := by
    rw [hc3_eq]; linarith [Real.sin_le hx30]
  have hc4_hi : Real.cos (2 * Real.pi * 4 / 13) ≤ -35 / 100 := by
    have heq : Real.cos (2 * Real.pi * 4 / 13) = -Real.sin (3 * Real.pi / 26) := by
      rw [show 2 * Real.pi * 4 / 13 = 3 * Real.pi / 26 + Real.pi / 2 by ring,
        Real.cos_add_pi_div_two]
    rw [heq]
    have hx40 : 0 ≤ 3 * Real.pi / 26 := by positivity
    have hx41 : 3 * Real.pi / 26 ≤ 1 := by linarith
    have hs := sin_ge_of_unit hx40 hx41
    have hhi : 3 * Real.pi / 26 < 37 / 100 := by linarith
    have hlo : (3624 / 10000 : ℝ) < 3 * Real.pi / 26 := by linarith
    have h3 : (3 * Real.pi / 26) ^ 3 < (37 / 100 : ℝ) ^ 3 :=
      pow_lt_pow_left₀ hhi hx40 (by norm_num)
    have h5 : (3 * Real.pi / 26) ^ 5 < (37 / 100 : ℝ) ^ 5 :=
      pow_lt_pow_left₀ hhi hx40 (by norm_num)
    linarith
  have hc5_hi : Real.cos (2 * Real.pi * 5 / 13) ≤ -735 / 1000 := by
    have heq : Real.cos (2 * Real.pi * 5 / 13) = -Real.cos (3 * Real.pi / 13) := by
      rw [show 2 * Real.pi * 5 / 13 = Real.pi - 3 * Real.pi / 13 by ring, Real.cos_pi_sub]
    rw [heq]
    have hlb := Real.one_sub_sq_div_two_le_cos (x := 3 * Real.pi / 13)
    nlinarith [sq_nonneg (3 * Real.pi / 13)]
  have hc6_hi : Real.cos (2 * Real.pi * 6 / 13) ≤ -97 / 100 := by
    have heq : Real.cos (2 * Real.pi * 6 / 13) = -Real.cos (Real.pi / 13) := by
      rw [show 2 * Real.pi * 6 / 13 = Real.pi - Real.pi / 13 by ring, Real.cos_pi_sub]
    rw [heq]
    have hlb := Real.one_sub_sq_div_two_le_cos (x := Real.pi / 13)
    nlinarith [sq_nonneg (Real.pi / 13)]
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-! ### Sums of pairs `ζ ^ i + ζ ^ (-i)` for `p = 11` and `p = 13` -/

/-- `house ((1 + √13) / 2) = (1 + √13) / 2`. -/
lemma house_alpha13 :
    house ((((1 + Real.sqrt 13) / 2 : ℝ) : ℂ)) = (1 + Real.sqrt 13) / 2 := by
  set a : ℝ := (1 + Real.sqrt 13) / 2
  have hsq13 : Real.sqrt 13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  have hP : Polynomial.aeval (a : ℂ) (Polynomial.X ^ 2 - Polynomial.X - 3 : Polynomial ℚ) = 0 := by
    simp only [map_sub, map_pow, map_ofNat, Polynomial.aeval_X]
    exact_mod_cast (by show a ^ 2 - a - 3 = 0; simp only [a]; nlinarith : a ^ 2 - a - 3 = 0)
  have hPne : (Polynomial.X ^ 2 - Polynomial.X - 3 : Polynomial ℚ) ≠ 0 := by
    intro h0
    have := congrArg (fun p : Polynomial ℚ => p.coeff 2) h0
    simp [Polynomial.coeff_X] at this
  have halg : IsAlgebraic ℚ (a : ℂ) := ⟨_, hPne, hP⟩
  have ha_pos : 0 ≤ a := by simp only [a]; positivity
  apply le_antisymm
  · rw [house_le_iff halg]
    intro z hz
    have hdvd := minpoly.dvd ℚ (a : ℂ) hP
    rcases hdvd with ⟨q, hq⟩
    have hz0 : z ^ 2 - z - 3 = 0 := by
      have hroot : Polynomial.aeval z (minpoly ℚ (a : ℂ)) = 0 :=
        (Polynomial.mem_rootSet.mp hz).right
      have := congrArg (Polynomial.aeval z) hq
      simp only [map_sub, map_mul, map_pow, map_ofNat, Polynomial.aeval_X,
        hroot, zero_mul] at this
      exact this
    have hfac : (z - (a : ℂ)) * (z - (((1 - Real.sqrt 13) / 2 : ℝ) : ℂ)) = 0 := by
      have : (z - (a : ℂ)) * (z - (((1 - Real.sqrt 13) / 2 : ℝ) : ℂ)) = z ^ 2 - z - 3 := by
        simp only [a]; push_cast
        have h13c : ((Real.sqrt 13 : ℝ) : ℂ) ^ 2 = 13 := by exact_mod_cast hsq13
        linear_combination -h13c / 4
      rw [this, hz0]
    rcases mul_eq_zero.mp hfac with h1 | h2
    · have : z = (a : ℂ) := sub_eq_zero.mp h1
      rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha_pos]
    · have : z = (((1 - Real.sqrt 13) / 2 : ℝ) : ℂ) := sub_eq_zero.mp h2
      rw [this, Complex.norm_real, Real.norm_eq_abs]
      have h13ge : (1 : ℝ) ≤ Real.sqrt 13 := by
        rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
      rw [abs_of_nonpos (by linarith)]
      simp only [a]; linarith
  · have h := self_norm_le_house halg
    simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha_pos] using h

/-- Any complex root `z` of `X^2 - X - 3 = 0` is Galois conjugate to `(1 + √13) / 2`. -/
private lemma isGaloisConjugate_alpha13_of_quad {z : ℂ} (hz : z ^ 2 - z - 3 = 0) :
    IsGaloisConjugate z ((((1 + Real.sqrt 13) / 2 : ℝ) : ℂ)) := by
  set a : ℝ := (1 + Real.sqrt 13) / 2
  set P : Polynomial ℚ := Polynomial.X ^ 2 - Polynomial.X - 3
  have hsq13 : Real.sqrt 13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  have hPa : Polynomial.aeval (a : ℂ) P = 0 := by
    simp only [P, map_sub, map_pow, map_ofNat, Polynomial.aeval_X]
    exact_mod_cast (by show a ^ 2 - a - 3 = 0; simp only [a]; nlinarith : a ^ 2 - a - 3 = 0)
  have hPz : Polynomial.aeval z P = 0 := by
    simpa [P, map_sub, map_pow, map_ofNat, Polynomial.aeval_X] using hz
  have hdeg1 : (Polynomial.X ^ 2 - Polynomial.X : Polynomial ℚ).degree = 2 := by
    rw [Polynomial.degree_sub_eq_left_of_degree_lt (by simp [Polynomial.degree_X])]; simp
  have hC3 : ((3 : Polynomial ℚ)).degree <
      (Polynomial.X ^ 2 - Polynomial.X : Polynomial ℚ).degree := by
    rw [hdeg1, show (3 : Polynomial ℚ) = Polynomial.C 3 from rfl]
    exact lt_trans Polynomial.degree_C_lt (by decide)
  have hPmonic : P.Monic := by
    simp only [P]
    exact ((Polynomial.monic_X_pow 2).sub_of_left (by simp [Polynomial.degree_X])).sub_of_left hC3
  have hPdeg : P.natDegree = 2 := by
    have h2 : P.degree = 2 := by
      simp only [P]; rw [Polynomial.degree_sub_eq_left_of_degree_lt hC3]; exact hdeg1
    exact Polynomial.natDegree_eq_of_degree_eq_some h2
  have hPne : P ≠ 0 := hPmonic.ne_zero
  have hirr : Irreducible P := by
    refine ⟨fun hu => by have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega, ?_⟩
    intro q r hqr
    by_contra hnot
    push Not at hnot
    have hq0 : q ≠ 0 := fun h => hPne (by rw [hqr, h, zero_mul])
    have hr0 : r ≠ 0 := fun h => hPne (by rw [hqr, h, mul_zero])
    have hqpos : 0 < q.natDegree := by
      by_contra h; push Not at h
      have h0 : q.natDegree = 0 := Nat.le_zero.mp h
      exact hnot.left (Polynomial.isUnit_iff_degree_eq_zero.mpr
        (by rw [Polynomial.degree_eq_natDegree hq0, h0]; rfl))
    have hrpos : 0 < r.natDegree := by
      by_contra h; push Not at h
      have h0 : r.natDegree = 0 := Nat.le_zero.mp h
      exact hnot.right (Polynomial.isUnit_iff_degree_eq_zero.mpr
        (by rw [Polynomial.degree_eq_natDegree hr0, h0]; rfl))
    have hsum : q.natDegree + r.natDegree = 2 := by
      rw [← Polynomial.natDegree_mul hq0 hr0, ← hqr, hPdeg]
    have hq1 : q.natDegree = 1 := by omega
    have hq_eq : q = Polynomial.C (q.coeff 1) * Polynomial.X + Polynomial.C (q.coeff 0) :=
      Polynomial.eq_X_add_C_of_natDegree_le_one (by omega)
    have hlc_ne : q.coeff 1 ≠ 0 := by
      have := Polynomial.leadingCoeff_ne_zero.mpr hq0
      rwa [Polynomial.leadingCoeff, hq1] at this
    set root : ℚ := -(q.coeff 0) / (q.coeff 1)
    have hq_root : q.eval root = 0 := by
      rw [hq_eq]; simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, root]; field_simp; ring
    have hP_root : P.eval root = 0 := by rw [hqr, Polynomial.eval_mul, hq_root, zero_mul]
    have hr' : root ^ 2 - root - 3 = 0 := by simpa [P] using hP_root
    have hsq : (2 * root - 1) ^ 2 = 13 := by linear_combination 4 * hr'
    have h13irr : Irrational (Real.sqrt 13) := by
      have h13 : Irrational (Real.sqrt ((13 : ℕ) : ℝ)) := by
        rw [irrational_sqrt_natCast_iff]
        intro ⟨k, hk⟩
        have hk4 : k ≤ 3 := by nlinarith
        interval_cases k <;> omega
      simpa using h13
    have hrat : Real.sqrt 13 = (|2 * root - 1| : ℚ) := by
      have hsqR : ((|2 * root - 1| : ℚ) : ℝ) ^ 2 = 13 := by
        rw [← Rat.cast_pow, sq_abs, hsq]; norm_num
      have hnn : (0 : ℝ) ≤ ((|2 * root - 1| : ℚ) : ℝ) := by exact_mod_cast abs_nonneg (2 * root - 1)
      rw [← Real.sqrt_sq hnn, hsqR]
    exact h13irr ⟨|2 * root - 1|, hrat.symm⟩
  have hmin_a : minpoly ℚ (a : ℂ) = P :=
    (minpoly.eq_of_irreducible_of_monic hirr hPa hPmonic).symm
  have hmin_z : minpoly ℚ z = P :=
    (minpoly.eq_of_irreducible_of_monic hirr hPz hPmonic).symm
  exact isGaloisConjugate_iff.mpr ⟨⟨P, hPne, hPz⟩, hmin_z.trans hmin_a.symm⟩

/-- The sum `S = ζ + ζ ^ 12 + ζ ^ 3 + ζ ^ 10 + ζ ^ 4 + ζ ^ 9` over the quadratic residues modulo
`13`, with `ζ = ζ_13`, satisfies `(-S) ^ 2 - (-S) - 3 = 0`, so `-S` is Galois conjugate to
`(1 + √13) / 2`. -/
private lemma isGaloisConjugate_neg_qr13 :
    let ζ := zeta 13
    IsGaloisConjugate (-(ζ ^ 1 + ζ ^ 12 + ζ ^ 3 + ζ ^ 10 + ζ ^ 4 + ζ ^ 9))
      ((((1 + Real.sqrt 13) / 2 : ℝ) : ℂ)) := by
  intro ζ
  apply isGaloisConjugate_alpha13_of_quad
  have hprim : IsPrimitiveRoot ζ 13 := isPrimitiveRoot_zeta (by norm_num)
  have h13 : ζ ^ 13 = 1 := hprim.pow_eq_one
  have hsum : ∑ i ∈ Finset.range 13, ζ ^ i = 0 :=
    hprim.geom_sum_eq_zero (by norm_num)
  have hsum_exp : 1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 + ζ ^ 5 + ζ ^ 6 + ζ ^ 7 + ζ ^ 8 + ζ ^ 9 +
      ζ ^ 10 + ζ ^ 11 + ζ ^ 12 = 0 := by
    simpa [Finset.sum_range_succ, pow_zero, pow_one] using hsum
  have hred : ∀ k : ℕ, ζ ^ (k + 13) = ζ ^ k := fun k => by rw [pow_add, h13, mul_one]
  set S := ζ ^ 1 + ζ ^ 12 + ζ ^ 3 + ζ ^ 10 + ζ ^ 4 + ζ ^ 9
  have hS2 : S ^ 2 + S - 3 = 0 := by
    have h14 : ζ ^ 14 = ζ := by simpa using hred 1
    have h15 : ζ ^ 15 = ζ ^ 2 := by simpa using hred 2
    have h16 : ζ ^ 16 = ζ ^ 3 := by simpa using hred 3
    have h18 : ζ ^ 18 = ζ ^ 5 := by simpa using hred 5
    have h19 : ζ ^ 19 = ζ ^ 6 := by simpa using hred 6
    have h20 : ζ ^ 20 = ζ ^ 7 := by simpa using hred 7
    have h21 : ζ ^ 21 = ζ ^ 8 := by simpa using hred 8
    have h22 : ζ ^ 22 = ζ ^ 9 := by simpa using hred 9
    have h24 : ζ ^ 24 = ζ ^ 11 := by simpa using hred 11
    have h1 : S ^ 2 + S - 3 =
        6 * (ζ ^ 13 - 1) + 2 * (ζ ^ 14 - ζ) + 2 * (ζ ^ 15 - ζ ^ 2) + 2 * (ζ ^ 16 - ζ ^ 3) +
        (ζ ^ 18 - ζ ^ 5) + 2 * (ζ ^ 19 - ζ ^ 6) + (ζ ^ 20 - ζ ^ 7) + 2 * (ζ ^ 21 - ζ ^ 8) +
        2 * (ζ ^ 22 - ζ ^ 9) + (ζ ^ 24 - ζ ^ 11) +
        3 * (1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 + ζ ^ 5 + ζ ^ 6 + ζ ^ 7 + ζ ^ 8 + ζ ^ 9 +
          ζ ^ 10 + ζ ^ 11 + ζ ^ 12) := by
      simp only [S]; ring
    rw [h1, h13, h14, h15, h16, h18, h19, h20, h21, h22, h24, hsum_exp]
    ring
  linear_combination hS2

/-- `ζ_p ^ i + ζ_p ^ (-i) = 2 cos (2π i / p)` for `i : Fin p`. -/
private lemma zeta_fin_add_neg {p : ℕ} [NeZero p] (i : Fin p) :
    zeta p ^ (i : ℕ) + zeta p ^ ((-i : Fin p) : ℕ) =
      ((2 * Real.cos (2 * Real.pi * (i : ℕ) / p) : ℝ) : ℂ) := by
  have hp : 0 < p := NeZero.pos p
  have hneg : zeta p ^ ((-i : Fin p) : ℕ) = (zeta p ^ (i : ℕ))⁻¹ := by
    have hsum : zeta p ^ (i : ℕ) * zeta p ^ ((-i : Fin p) : ℕ) = 1 := by
      rw [← pow_add]
      have hdvd : p ∣ (i : ℕ) + ((-i : Fin p) : ℕ) := by
        have h0 : ((i + (-i) : Fin p) : ℕ) = 0 := by simp
        rw [Fin.val_add] at h0
        exact Nat.dvd_of_mod_eq_zero h0
      rcases hdvd with ⟨c, hc⟩
      rw [hc, pow_mul, zeta_pow_self, one_pow]
    exact eq_inv_of_mul_eq_one_right hsum
  rw [hneg]
  exact zeta_pow_add_inv hp i.val

/-- `cHom p k (ζ_p ^ i + ζ_p ^ (-i)) = 2 cos (2π (k * i) / p)` for `i : Fin p`. -/
private lemma cHom_zeta_pair {p : ℕ} [NeZero p] (k : (ZMod p)ˣ) (i : Fin p) :
    cHom p k (zeta p ^ (i : ℕ) + zeta p ^ ((-i : Fin p) : ℕ)) =
      ((2 * Real.cos (2 * Real.pi * (((k : ZMod p) * ((i : ℕ) : ZMod p)).val : ℕ) / p) : ℝ) :
        ℂ) := by
  have hζp : zeta p ^ p = 1 := zeta_pow_self p
  rw [map_add, map_pow, map_pow, Complex.cyclotomicRingHom_apply_of_pow_eq_one k hζp,
    ← pow_mul, ← pow_mul]
  set j : Fin p := ⟨((k : ZMod p) * ((i : ℕ) : ZMod p)).val, ZMod.val_lt _⟩
  have h1 : zeta p ^ ((k : ZMod p).val * (i : ℕ)) = zeta p ^ (j : ℕ) := by
    have hmod : (k : ZMod p).val * (i : ℕ) ≡ (j : ℕ) [MOD p] := by
      rw [← ZMod.natCast_eq_natCast_iff]
      simp [j]
    rw [Nat.ModEq] at hmod
    rw [← Nat.div_add_mod ((k : ZMod p).val * (i : ℕ)) p, pow_add, pow_mul, hζp, one_pow, one_mul,
      hmod, Nat.mod_eq_of_lt j.isLt]
  have h2 : zeta p ^ ((k : ZMod p).val * ((-i : Fin p) : ℕ)) = zeta p ^ ((-j : Fin p) : ℕ) := by
    have hmod : (k : ZMod p).val * ((-i : Fin p) : ℕ) ≡ ((-j : Fin p) : ℕ) [MOD p] := by
      rw [← ZMod.natCast_eq_natCast_iff]
      have hni : (((-i : Fin p) : ℕ) : ZMod p) = -((i : ℕ) : ZMod p) := by
        have h0 : ((i + (-i) : Fin p) : ℕ) = 0 := by simp
        have h1' : (((i : ℕ) + ((-i : Fin p) : ℕ) : ℕ) : ZMod p) = 0 := by
          rw [← ZMod.natCast_mod, ← Fin.val_add, h0, Nat.cast_zero]
        push_cast at h1'
        exact eq_neg_of_add_eq_zero_right h1'
      have hnj : (((-j : Fin p) : ℕ) : ZMod p) = -((j : ℕ) : ZMod p) := by
        have h0 : ((j + (-j) : Fin p) : ℕ) = 0 := by simp
        have h1' : (((j : ℕ) + ((-j : Fin p) : ℕ) : ℕ) : ZMod p) = 0 := by
          rw [← ZMod.natCast_mod, ← Fin.val_add, h0, Nat.cast_zero]
        push_cast at h1'
        exact eq_neg_of_add_eq_zero_right h1'
      rw [Nat.cast_mul, ZMod.natCast_zmod_val, hni, hnj]
      simp [j]
    rw [Nat.ModEq] at hmod
    rw [← Nat.div_add_mod ((k : ZMod p).val * ((-i : Fin p) : ℕ)) p, pow_add, pow_mul, hζp,
      one_pow, one_mul, hmod, Nat.mod_eq_of_lt (-j).isLt]
  rw [h1, h2, zeta_fin_add_neg j]

/-- The representative in `{0, ..., 5}` of `±x` for `x : ZMod 11`. -/
private def fold11 (x : ZMod 11) : ℕ := if x.val ≤ 5 then x.val else 11 - x.val

/-- The representative in `{0, ..., 6}` of `±x` for `x : ZMod 13`. -/
private def fold13 (x : ZMod 13) : ℕ := if x.val ≤ 6 then x.val else 13 - x.val

private lemma fold11_eq_one_iff : ∀ x : ZMod 11, fold11 x = 1 → x = 1 ∨ x = -1 := by decide

private lemma fold11_pos_orbit : ∀ x : ZMod 11, x ≠ 0 → fold11 x ≠ 1 →
    ∃ a : (ZMod 11)ˣ,
      (fold11 (a : ZMod 11) = 1 ∧ fold11 ((a : ZMod 11) * x) = 2) ∨
      (fold11 (a : ZMod 11) = 2 ∧ fold11 ((a : ZMod 11) * x) = 1) ∨
      (fold11 (a : ZMod 11) = 1 ∧ fold11 ((a : ZMod 11) * x) = 3) ∨
      (fold11 (a : ZMod 11) = 3 ∧ fold11 ((a : ZMod 11) * x) = 1) := by decide

private lemma fold11_neg_orbit : ∀ x : ZMod 11, x ≠ 0 → fold11 x ≠ 1 →
    ∃ a : (ZMod 11)ˣ,
      (fold11 (a : ZMod 11) = 3 ∧ fold11 ((a : ZMod 11) * x) = 5) ∨
      (fold11 (a : ZMod 11) = 5 ∧ fold11 ((a : ZMod 11) * x) = 3) ∨
      (fold11 (a : ZMod 11) = 4 ∧ fold11 ((a : ZMod 11) * x) = 5) ∨
      (fold11 (a : ZMod 11) = 5 ∧ fold11 ((a : ZMod 11) * x) = 4) := by decide

private lemma fold13_eq_iff : ∀ a b : ZMod 13, fold13 a = fold13 b → a = b ∨ a = -b := by decide

private lemma fold13_one : fold13 1 = 1 := by decide

private lemma fold13_pos_lt : ∀ x : ZMod 13, x ≠ 0 → 0 < fold13 x ∧ fold13 x < 13 := by decide

private lemma fold13_nonqr_orbit : ∀ (x y : ZMod 13), x ≠ 0 → y ≠ 0 →
    fold13 x ≠ 1 → fold13 y ≠ 1 → fold13 x ≠ fold13 y →
    ¬ ((fold13 x = 3 ∧ fold13 y = 4) ∨ (fold13 x = 4 ∧ fold13 y = 3)) →
    ∃ a : (ZMod 13)ˣ,
      ({fold13 (a : ZMod 13), fold13 ((a : ZMod 13) * x), fold13 ((a : ZMod 13) * y)} :
        Finset ℕ) = {1, 2, 3} ∨
      ({fold13 (a : ZMod 13), fold13 ((a : ZMod 13) * x), fold13 ((a : ZMod 13) * y)} :
        Finset ℕ) = {3, 5, 6} ∨
      ({fold13 (a : ZMod 13), fold13 ((a : ZMod 13) * x), fold13 ((a : ZMod 13) * y)} :
        Finset ℕ) = {4, 5, 6} := by decide

/-- For `p = 11` and two distinct pairs `{i₁, -i₁}`, `{i₂, -i₂}` of nonzero residues modulo `11`,
the sum `S₄ = ζ ^ i₁ + ζ ^ (-i₁) + ζ ^ i₂ + ζ ^ (-i₂)` has a Galois conjugate `≥ 135 / 100` and a
Galois conjugate `≤ -135 / 100`. This is the computation at `p = 11` in Section 6.6, where the
paper records the bound `2 cos (2π / 11) + 6 cos (3π / 11) = 1.397...`. -/
lemma exists_conj_S4_p11 {i₁ i₂ : Fin 11}
    (hi₁ : i₁ ≠ 0) (hi₂ : i₂ ≠ 0) (hne1 : i₁ ≠ i₂) (hne2 : i₁ ≠ -i₂) :
    let ζ := zeta 11
    let S₄ := ζ ^ (i₁ : ℕ) + ζ ^ ((-i₁ : Fin 11) : ℕ) + ζ ^ (i₂ : ℕ) + ζ ^ ((-i₂ : Fin 11) : ℕ)
    (∃ k : (ZMod 11)ˣ, (135 / 100 : ℝ) ≤ (Complex.cyclotomicRingHom 11 k S₄).re) ∧
    (∃ k : (ZMod 11)ˣ, (Complex.cyclotomicRingHom 11 k S₄).re ≤ -(135 / 100 : ℝ)) := by
  intro ζ S₄
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  have hcos := cos11_bounds
  have hcos_fold : ∀ x : ZMod 11,
      Real.cos (2 * Real.pi * (x.val : ℕ) / (11 : ℕ)) =
        Real.cos (2 * Real.pi * (fold11 x : ℕ) / 11) := fun x => by
    simp only [fold11, Nat.cast_ofNat]
    split_ifs with hle
    · rfl
    · have hlt : x.val < 11 := ZMod.val_lt x
      have hsub : 2 * Real.pi * ((11 - x.val : ℕ) : ℝ) / 11 =
          2 * Real.pi - 2 * Real.pi * (x.val : ℝ) / 11 := by
        rw [Nat.cast_sub hlt.le]; push_cast; ring
      rw [hsub, Real.cos_two_pi_sub]
  have hi1_ne : ((i₁ : ℕ) : ZMod 11) ≠ 0 := by
    intro h
    exact hi₁ (Fin.ext (by
      simpa [ZMod.val_natCast, Nat.mod_eq_of_lt i₁.isLt] using congrArg ZMod.val h))
  let u₁ : (ZMod 11)ˣ := Units.mk0 ((i₁ : ℕ) : ZMod 11) hi1_ne
  have hu₁_inv : ((u₁⁻¹ : (ZMod 11)ˣ) : ZMod 11) * ((i₁ : ℕ) : ZMod 11) = 1 := by
    rw [show ((i₁ : ℕ) : ZMod 11) = (u₁ : ZMod 11) from rfl, ← Units.val_mul, inv_mul_cancel,
      Units.val_one]
  set r : ZMod 11 := (u₁⁻¹ : (ZMod 11)ˣ) * ((i₂ : ℕ) : ZMod 11)
  have hr_ne0 : r ≠ 0 := by
    intro h0
    have hm : ((i₂ : ℕ) : ZMod 11) = 0 := by
      have := congrArg (fun t => (u₁ : ZMod 11) * t) h0
      simp only [r, ← mul_assoc, Units.mul_inv, one_mul, mul_zero] at this
      exact this
    exact hi₂ (Fin.ext (by
      simpa [ZMod.val_natCast, Nat.mod_eq_of_lt i₂.isLt] using congrArg ZMod.val hm))
  have hf_ne1 : fold11 r ≠ 1 := by
    intro hf1
    rcases fold11_eq_one_iff r hf1 with h | h
    · have hm : ((i₂ : ℕ) : ZMod 11) = ((i₁ : ℕ) : ZMod 11) := by
        have := congrArg (fun t => (u₁ : ZMod 11) * t) h
        simp only [r, ← mul_assoc, Units.mul_inv, one_mul, mul_one] at this
        exact this
      exact hne1 (Fin.ext (by
        simpa [ZMod.val_natCast, Nat.mod_eq_of_lt i₁.isLt, Nat.mod_eq_of_lt i₂.isLt] using
          congrArg ZMod.val hm.symm))
    · have hm : ((i₂ : ℕ) : ZMod 11) = -((i₁ : ℕ) : ZMod 11) := by
        have := congrArg (fun t => (u₁ : ZMod 11) * t) h
        simp only [r, ← mul_assoc, Units.mul_inv, one_mul, mul_neg, mul_one] at this
        exact this
      have h0 : ((i₁ : ℕ) : ZMod 11) + ((i₂ : ℕ) : ZMod 11) = 0 := by rw [hm]; ring
      have hmod : (i₁.val + i₂.val) % 11 = 0 := by
        have := congrArg ZMod.val h0
        simpa [ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt i₁.isLt,
          Nat.mod_eq_of_lt i₂.isLt] using this
      exact hne2 (Fin.ext (by
        have hny : ((-i₂ : Fin 11) : ℕ) = (11 - i₂.val) % 11 := rfl
        rw [hny]; omega))
  have hpick : ∀ (a : (ZMod 11)ˣ),
      (cHom 11 (a * u₁⁻¹) S₄).re =
        2 * Real.cos (2 * Real.pi * (fold11 (a : ZMod 11) : ℕ) / 11) +
        2 * Real.cos (2 * Real.pi * (fold11 ((a : ZMod 11) * r) : ℕ) / 11) := fun a => by
    have hS4 : S₄ = (ζ ^ (i₁ : ℕ) + ζ ^ ((-i₁ : Fin 11) : ℕ)) +
        (ζ ^ (i₂ : ℕ) + ζ ^ ((-i₂ : Fin 11) : ℕ)) := by simp only [S₄]; ring
    have h1' : ((a * u₁⁻¹ : (ZMod 11)ˣ) : ZMod 11) * ((i₁ : ℕ) : ZMod 11) = (a : ZMod 11) := by
      rw [Units.val_mul, mul_assoc, hu₁_inv, mul_one]
    have h2' : ((a * u₁⁻¹ : (ZMod 11)ˣ) : ZMod 11) * ((i₂ : ℕ) : ZMod 11) =
        (a : ZMod 11) * r := by rw [Units.val_mul, mul_assoc]
    rw [hS4, map_add, cHom_zeta_pair, cHom_zeta_pair, h1', h2']
    simp only [Complex.add_re, Complex.ofReal_re]
    rw [hcos_fold (a : ZMod 11), hcos_fold ((a : ZMod 11) * r)]
  obtain ⟨hc1, hc2, hc3l, hc3u, hc4, hc5⟩ := hcos
  constructor
  · rcases fold11_pos_orbit r hr_ne0 hf_ne1 with
      ⟨a, ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · refine ⟨a * u₁⁻¹, ?_⟩; rw [hpick a, h1, h2]; norm_num; linarith
    · refine ⟨a * u₁⁻¹, ?_⟩; rw [hpick a, h1, h2]; norm_num; linarith
    · refine ⟨a * u₁⁻¹, ?_⟩; rw [hpick a, h1, h2]; norm_num; linarith
    · refine ⟨a * u₁⁻¹, ?_⟩; rw [hpick a, h1, h2]; norm_num; linarith
  · rcases fold11_neg_orbit r hr_ne0 hf_ne1 with
      ⟨a, ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · refine ⟨a * u₁⁻¹, ?_⟩; rw [hpick a, h1, h2]; norm_num; linarith
    · refine ⟨a * u₁⁻¹, ?_⟩; rw [hpick a, h1, h2]; norm_num; linarith
    · refine ⟨a * u₁⁻¹, ?_⟩; rw [hpick a, h1, h2]; norm_num; linarith
    · refine ⟨a * u₁⁻¹, ?_⟩; rw [hpick a, h1, h2]; norm_num; linarith

private lemma p13_cos_fold (x : ZMod 13) :
    Real.cos (2 * Real.pi * (x.val : ℕ) / (13 : ℕ)) =
      Real.cos (2 * Real.pi * (fold13 x : ℕ) / 13) := by
  simp only [fold13, Nat.cast_ofNat]
  split_ifs with hle
  · rfl
  · have hlt : x.val < 13 := ZMod.val_lt x
    have hsub : 2 * Real.pi * ((13 - x.val : ℕ) : ℝ) / 13 =
        2 * Real.pi - 2 * Real.pi * (x.val : ℝ) / 13 := by
      rw [Nat.cast_sub hlt.le]; push_cast; ring
    rw [hsub, Real.cos_two_pi_sub]

private lemma p13_fold_ne_of_ne_pm (u₁ : (ZMod 13)ˣ) (x y : Fin 13) (hxy : x ≠ y)
    (hxny : x ≠ -y) :
    fold13 ((u₁⁻¹ : (ZMod 13)ˣ) * ((x : ℕ) : ZMod 13)) ≠
      fold13 ((u₁⁻¹ : (ZMod 13)ˣ) * ((y : ℕ) : ZMod 13)) := by
  intro heq
  set ux : ZMod 13 := (u₁⁻¹ : (ZMod 13)ˣ) * ((x : ℕ) : ZMod 13)
  set uy : ZMod 13 := (u₁⁻¹ : (ZMod 13)ˣ) * ((y : ℕ) : ZMod 13)
  rcases fold13_eq_iff ux uy heq with h | h
  · have hm : ((x : ℕ) : ZMod 13) = ((y : ℕ) : ZMod 13) := by
      have := congrArg (fun t => (u₁ : ZMod 13) * t) h
      simp only [ux, uy, ← mul_assoc, Units.mul_inv, one_mul] at this
      exact this
    exact hxy (Fin.ext (by
      simpa [ZMod.val_natCast, Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt] using
        congrArg ZMod.val hm))
  · have hm : ((x : ℕ) : ZMod 13) = -((y : ℕ) : ZMod 13) := by
      have := congrArg (fun t => (u₁ : ZMod 13) * t) h
      simp only [ux, uy, mul_neg, ← mul_assoc, Units.mul_inv, one_mul] at this
      exact this
    have h0 : ((x : ℕ) : ZMod 13) + ((y : ℕ) : ZMod 13) = 0 := by rw [hm]; ring
    have hmod : (x.val + y.val) % 13 = 0 := by
      have := congrArg ZMod.val h0
      simpa [ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt]
        using this
    exact hxny (Fin.ext (by
      have hny : ((-y : Fin 13) : ℕ) = (13 - y.val) % 13 := rfl
      rw [hny]; omega))

private lemma p13_nonqr_cos_abs_ge {r₂ r₃ : ZMod 13} (hr2 : r₂ ≠ 0) (hr3 : r₃ ≠ 0)
    (hf2 : fold13 r₂ ≠ 1) (hf3 : fold13 r₃ ≠ 1) (hf23 : fold13 r₂ ≠ fold13 r₃)
    (hqr : ¬((fold13 r₂ = 3 ∧ fold13 r₃ = 4) ∨ (fold13 r₂ = 4 ∧ fold13 r₃ = 3))) :
    ∃ a : (ZMod 13)ˣ, (76 / 33 : ℝ) ≤
      |2 * Real.cos (2 * Real.pi * (fold13 (a : ZMod 13) : ℕ) / 13) +
       2 * Real.cos (2 * Real.pi * (fold13 ((a : ZMod 13) * r₂) : ℕ) / 13) +
       2 * Real.cos (2 * Real.pi * (fold13 ((a : ZMod 13) * r₃) : ℕ) / 13)| := by
  obtain ⟨hc1, hc2, hc3l, hc3u, hc4, hc5, hc6⟩ := cos13_bounds
  rcases fold13_nonqr_orbit r₂ r₃ hr2 hr3 hf2 hf3 hf23 hqr with ⟨a, ha⟩
  refine ⟨a, ?_⟩
  set f1 := fold13 (a : ZMod 13)
  set f2 := fold13 ((a : ZMod 13) * r₂)
  set f3 := fold13 ((a : ZMod 13) * r₃)
  have hdisj : f1 ≠ f2 ∧ f1 ≠ f3 ∧ f2 ≠ f3 := by
    have hcard3 : ({f1, f2, f3} : Finset ℕ).card = 3 := by
      rcases ha with h | h | h <;> rw [h] <;> decide
    refine ⟨?_, ?_, ?_⟩
    · intro hxy; rw [hxy] at hcard3
      have : ({f2, f2, f3} : Finset ℕ) = {f2, f3} := by ext; simp
      rw [this] at hcard3; have := Finset.card_le_two (a := f2) (b := f3); omega
    · intro hxz; rw [hxz] at hcard3
      have : ({f3, f2, f3} : Finset ℕ) = {f3, f2} := by ext; simp [or_comm]
      rw [this] at hcard3; have := Finset.card_le_two (a := f3) (b := f2); omega
    · intro hyz; rw [hyz] at hcard3
      have : ({f1, f3, f3} : Finset ℕ) = {f1, f3} := by ext; simp
      rw [this] at hcard3; have := Finset.card_le_two (a := f1) (b := f3); omega
  rcases hdisj with ⟨hd12, hd13, hd23⟩
  have hsum_eq : ∀ g : ℕ → ℝ, g f1 + g f2 + g f3 = ∑ t ∈ ({f1, f2, f3} : Finset ℕ), g t := fun g =>
    by rw [Finset.sum_insert (by simp [hd12, hd13]), Finset.sum_pair hd23]; ring
  rw [hsum_eq (fun t => 2 * Real.cos (2 * Real.pi * (t : ℕ) / 13))]
  rcases ha with h | h | h <;> rw [h, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  · rw [abs_of_nonneg (by norm_num; linarith)]; norm_num; linarith
  · rw [abs_of_nonpos (by norm_num; linarith)]; norm_num; linarith
  · rw [abs_of_nonpos (by norm_num; linarith)]; norm_num; linarith

/-- For `p = 13` and three distinct pairs `{±i₁}`, `{±i₂}`, `{±i₃}` of nonzero residues modulo
`13`, the sum `S₆ = ∑ m, (ζ ^ i_m + ζ ^ (-i_m))` either has `house S₆ ≥ 76 / 33`, or `-S₆` is
Galois conjugate to `(1 + √13) / 2`. This is the computation at `p = 13` in Section 6.7. -/
lemma p13_six_term_classification {i₁ i₂ i₃ : Fin 13}
    (h1 : i₁ ≠ 0) (h2 : i₂ ≠ 0) (h3 : i₃ ≠ 0)
    (h12 : i₁ ≠ i₂) (h12n : i₁ ≠ -i₂)
    (h13 : i₁ ≠ i₃) (h13n : i₁ ≠ -i₃)
    (h23 : i₂ ≠ i₃) (h23n : i₂ ≠ -i₃) :
    let ζ := zeta 13
    let S₆ := (ζ ^ (i₁ : ℕ) + ζ ^ ((-i₁ : Fin 13) : ℕ)) +
              (ζ ^ (i₂ : ℕ) + ζ ^ ((-i₂ : Fin 13) : ℕ)) +
              (ζ ^ (i₃ : ℕ) + ζ ^ ((-i₃ : Fin 13) : ℕ))
    (76 / 33 : ℝ) ≤ house S₆ ∨
      IsGaloisConjugate (-S₆) ((((1 + Real.sqrt 13) / 2 : ℝ) : ℂ)) := by
  intro ζ S₆
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  have hS6_alg : IsAlgebraic ℚ S₆ := by
    have hz : IsRootOfUnity ζ := isRootOfUnity_zeta (by norm_num)
    exact ((((IsCyclotomicInt.of_isRootOfUnity (hz.pow _)).add
      (IsCyclotomicInt.of_isRootOfUnity (hz.pow _))).add
      ((IsCyclotomicInt.of_isRootOfUnity (hz.pow _)).add
      (IsCyclotomicInt.of_isRootOfUnity (hz.pow _)))).add
      ((IsCyclotomicInt.of_isRootOfUnity (hz.pow _)).add
      (IsCyclotomicInt.of_isRootOfUnity (hz.pow _)))).isAlgebraic
  have hi1_ne : ((i₁ : ℕ) : ZMod 13) ≠ 0 := by
    intro h
    exact h1 (Fin.ext (by
      simpa [ZMod.val_natCast, Nat.mod_eq_of_lt i₁.isLt] using congrArg ZMod.val h))
  let u₁ : (ZMod 13)ˣ := Units.mk0 ((i₁ : ℕ) : ZMod 13) hi1_ne
  have hu₁_inv : ((u₁⁻¹ : (ZMod 13)ˣ) : ZMod 13) * ((i₁ : ℕ) : ZMod 13) = 1 := by
    rw [show ((i₁ : ℕ) : ZMod 13) = (u₁ : ZMod 13) from rfl, ← Units.val_mul, inv_mul_cancel,
      Units.val_one]
  set r₂ : ZMod 13 := (u₁⁻¹ : (ZMod 13)ˣ) * ((i₂ : ℕ) : ZMod 13)
  set r₃ : ZMod 13 := (u₁⁻¹ : (ZMod 13)ˣ) * ((i₃ : ℕ) : ZMod 13)
  have hpick : ∀ (a : (ZMod 13)ˣ),
      (cHom 13 (a * u₁⁻¹) S₆).re =
        2 * Real.cos (2 * Real.pi * (fold13 (a : ZMod 13) : ℕ) / 13) +
        2 * Real.cos (2 * Real.pi * (fold13 ((a : ZMod 13) * r₂) : ℕ) / 13) +
        2 * Real.cos (2 * Real.pi * (fold13 ((a : ZMod 13) * r₃) : ℕ) / 13) := fun a => by
    have h1' : ((a * u₁⁻¹ : (ZMod 13)ˣ) : ZMod 13) * ((i₁ : ℕ) : ZMod 13) = (a : ZMod 13) := by
      rw [Units.val_mul, mul_assoc, hu₁_inv, mul_one]
    have h2' : ((a * u₁⁻¹ : (ZMod 13)ˣ) : ZMod 13) * ((i₂ : ℕ) : ZMod 13) =
        (a : ZMod 13) * r₂ := by rw [Units.val_mul, mul_assoc]
    have h3' : ((a * u₁⁻¹ : (ZMod 13)ˣ) : ZMod 13) * ((i₃ : ℕ) : ZMod 13) =
        (a : ZMod 13) * r₃ := by rw [Units.val_mul, mul_assoc]
    dsimp only [S₆]
    rw [map_add, map_add, cHom_zeta_pair, cHom_zeta_pair, cHom_zeta_pair, h1', h2', h3']
    simp only [Complex.add_re, Complex.ofReal_re]
    rw [p13_cos_fold (a : ZMod 13), p13_cos_fold ((a : ZMod 13) * r₂),
      p13_cos_fold ((a : ZMod 13) * r₃)]
  have hf1 : fold13 ((u₁⁻¹ : (ZMod 13)ˣ) * ((i₁ : ℕ) : ZMod 13)) = 1 := by
    rw [hu₁_inv]; exact fold13_one
  have hr2_ne0 : r₂ ≠ 0 := by
    intro h0
    have hm : ((i₂ : ℕ) : ZMod 13) = 0 := by
      have := congrArg (fun t => (u₁ : ZMod 13) * t) h0
      simp only [r₂, ← mul_assoc, Units.mul_inv, one_mul, mul_zero] at this; exact this
    exact h2 (Fin.ext (by
      simpa [ZMod.val_natCast, Nat.mod_eq_of_lt i₂.isLt] using congrArg ZMod.val hm))
  have hr3_ne0 : r₃ ≠ 0 := by
    intro h0
    have hm : ((i₃ : ℕ) : ZMod 13) = 0 := by
      have := congrArg (fun t => (u₁ : ZMod 13) * t) h0
      simp only [r₃, ← mul_assoc, Units.mul_inv, one_mul, mul_zero] at this; exact this
    exact h3 (Fin.ext (by
      simpa [ZMod.val_natCast, Nat.mod_eq_of_lt i₃.isLt] using congrArg ZMod.val hm))
  have hf2_ne1 : fold13 r₂ ≠ 1 := hf1 ▸ (p13_fold_ne_of_ne_pm u₁ i₁ i₂ h12 h12n).symm
  have hf3_ne1 : fold13 r₃ ≠ 1 := hf1 ▸ (p13_fold_ne_of_ne_pm u₁ i₁ i₃ h13 h13n).symm
  have hf23 : fold13 r₂ ≠ fold13 r₃ := p13_fold_ne_of_ne_pm u₁ i₂ i₃ h23 h23n
  by_cases hqr : (fold13 r₂ = 3 ∧ fold13 r₃ = 4) ∨ (fold13 r₂ = 4 ∧ fold13 r₃ = 3)
  · right
    have hneg_conj : IsGaloisConjugate (-S₆) (-(cHom 13 u₁⁻¹ S₆)) := by
      simpa [map_neg] using isGaloisConjugate_cyclotomicRingHom u₁⁻¹ hS6_alg.neg
    have heq_qr : cHom 13 u₁⁻¹ S₆ = ζ ^ 1 + ζ ^ 12 + ζ ^ 3 + ζ ^ 10 + ζ ^ 4 + ζ ^ 9 := by
      have hpair_nz : ∀ x : ZMod 13, x ≠ 0 →
          ((2 * Real.cos (2 * Real.pi * (x.val : ℕ) / (13 : ℕ)) : ℝ) : ℂ) =
            ζ ^ (fold13 x) + ζ ^ (13 - fold13 x) := fun x hx => by
        rw [p13_cos_fold x]
        have hfpos := fold13_pos_lt x hx
        set j : Fin 13 := ⟨fold13 x, hfpos.right⟩
        have h1' := zeta_fin_add_neg j
        have hneg_j : ((-j : Fin 13) : ℕ) = 13 - fold13 x := by
          -- Unfold `Fin 13` negation modulo `13`
          change (13 - fold13 x) % 13 = 13 - fold13 x
          exact Nat.mod_eq_of_lt (by omega)
        rw [hneg_j] at h1'; simpa using h1'.symm
      dsimp only [S₆]
      rw [map_add, map_add, cHom_zeta_pair, cHom_zeta_pair, cHom_zeta_pair, hu₁_inv,
        hpair_nz 1 one_ne_zero, hpair_nz r₂ hr2_ne0, hpair_nz r₃ hr3_ne0, fold13_one]
      rcases hqr with ⟨h2e, h3e⟩ | ⟨h2e, h3e⟩ <;> rw [h2e, h3e] <;> ring
    rw [heq_qr] at hneg_conj
    exact hneg_conj.trans isGaloisConjugate_neg_qr13
  · left
    obtain ⟨a, ha⟩ := p13_nonqr_cos_abs_ge hr2_ne0 hr3_ne0 hf2_ne1 hf3_ne1 hf23 hqr
    calc (76 / 33 : ℝ) ≤ |(cHom 13 (a * u₁⁻¹) S₆).re| := by rw [hpick a]; exact ha
      _ ≤ ‖cHom 13 (a * u₁⁻¹) S₆‖ := Complex.abs_re_le_norm _
      _ ≤ house S₆ := norm_le_house hS6_alg (cyclotomicRingHom_mem_rootSet _ hS6_alg)

/-! ### Symmetric supports and the pair-counting form of Equation (1) -/

/-- For an odd prime `p`, a nonzero `i : Fin p` satisfies `i ≠ -i`. -/
lemma neg_ne_self_of_odd_prime {p : ℕ} [NeZero p] (hp : p.Prime) (hp2 : p ≠ 2) {i : Fin p}
    (hi : i ≠ 0) : i ≠ -i := by
  intro heq
  have h2i : (i : ℕ) + (i : ℕ) = p := by
    have hneg : ((-i : Fin p) : ℕ) = p - (i : ℕ) := by
      -- Unfold `Fin p` negation modulo `p`
      change (p - (i : ℕ)) % p = p - (i : ℕ)
      exact Nat.mod_eq_of_lt (by
        have := i.isLt; have := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hi); omega)
    have hval := congrArg Fin.val heq
    rw [hneg] at hval; omega
  have h2dvd : 2 ∣ p := ⟨i.val, by omega⟩
  exact hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2dvd).symm

/-- A negation-invariant subset `S ⊆ Fin p` (`p` odd prime) with `0 ∉ S` has even cardinality. -/
lemma card_even_of_symm_not_mem_zero {p : ℕ} [NeZero p] (hp : p.Prime) (hp2 : p ≠ 2)
    {S : Finset (Fin p)} (hsymm : ∀ x ∈ S, -x ∈ S) (h0 : (0 : Fin p) ∉ S) : Even S.card := by
  set Spos := S.filter (fun i : Fin p => (i : ℕ) < p - (i : ℕ))
  have hdisj : Disjoint Spos (Spos.image (-·)) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    rcases Finset.mem_image.mp hx2 with ⟨y, hy, rfl⟩
    have h1 := (Finset.mem_filter.mp hx1).right; have h2 := (Finset.mem_filter.mp hy).right
    have hy0 : y ≠ 0 := fun h => h0 (h ▸ (Finset.mem_filter.mp hy).left)
    have hny : ((-y : Fin p) : ℕ) = p - (y : ℕ) := by
      -- Unfold `Fin p` negation modulo `p`
      change (p - (y : ℕ)) % p = p - (y : ℕ)
      exact Nat.mod_eq_of_lt (by have := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hy0); omega)
    rw [hny] at h1; omega
  have hunion : S = Spos ∪ Spos.image (-·) := by
    ext x; constructor
    · intro hx
      have hx0 : x ≠ 0 := fun h => h0 (h ▸ hx)
      have hne := neg_ne_self_of_odd_prime hp hp2 hx0
      have hnx_val : ((-x : Fin p) : ℕ) = p - (x : ℕ) := by
        -- Unfold `Fin p` negation modulo `p`
        change (p - (x : ℕ)) % p = p - (x : ℕ)
        exact Nat.mod_eq_of_lt (by have := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hx0); omega)
      have hx_ne : (x : ℕ) ≠ p - (x : ℕ) := fun h => hne (Fin.ext (by omega))
      by_cases hlt : (x : ℕ) < p - (x : ℕ)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, hlt⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨-x, Finset.mem_filter.mpr ⟨hsymm x hx, by rw [hnx_val]; omega⟩, neg_neg x⟩)
    · intro hx; rcases Finset.mem_union.mp hx with h | h
      · exact (Finset.mem_filter.mp h).left
      · rcases Finset.mem_image.mp h with ⟨y, hy, rfl⟩
        exact hsymm y (Finset.mem_filter.mp hy).left
  rw [hunion, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ neg_injective]
  exact ⟨Spos.card, rfl⟩

/-- The sum `∑ i : Fin p, α i * ζ ^ i` may be restricted to the indices with `α i ≠ 0`. -/
lemma sum_eq_sum_nzFin {p : ℕ} (α : Fin p → ℂ) (ζ : ℂ) :
    ∑ i : Fin p, α i * ζ ^ (i : ℕ) =
      ∑ i ∈ Finset.univ.filter (fun i => α i ≠ 0), α i * ζ ^ (i : ℕ) := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with h
  · rfl
  · push Not at h; simp [h]

/-- A consequence of Equation (1) of Section 6.4 (`cassels_eq_one`). Let `p ∤ M`,
`β = ∑ i : Fin p, α i * ζ_p ^ i` with integral `α i ∈ ℚ(ζ_M)`, and let `X` be the number of nonzero
`α i`. If `S ≤ ∑ i, normTrace (α i)` and there are at least `2 * D` ordered pairs `(i, j)` of
nonzero coefficients with `α i ≠ α j`, then `(p - X) * S + D ≤ (p - 1) * normTrace β`. -/
lemma cassels_ordered_pair_bound {p M : ℕ} (hp : p.Prime) (hM : 0 < M) (hndvd : ¬ p ∣ M)
    {α : Fin p → ℂ} (hα : ∀ i, IsIntegral ℤ (α i) ∧ α i ∈ Complex.cyclotomicIntermediateField M)
    {β : ℂ} (hβsum : β = ∑ i : Fin p, α i * zeta p ^ (i : ℕ))
    {S_M D : ℝ} (hSM : S_M ≤ ∑ i ∈ Finset.univ.filter (fun i => α i ≠ 0), normTrace (α i))
    (hD : 2 * D ≤ ∑ i ∈ Finset.univ.filter (fun i => α i ≠ 0),
      ∑ j ∈ Finset.univ.filter (fun i => α i ≠ 0), (if α i ≠ α j then (1 : ℝ) else 0)) :
    ((p - (Finset.univ.filter (fun i => α i ≠ 0)).card : ℕ) : ℝ) * S_M + D ≤
      ((p - 1 : ℕ) : ℝ) * normTrace β := by
  have hci : ∀ i : Fin p, IsCyclotomicInt (α i) := fun i =>
    isCyclotomicInt_iff.mpr ⟨(hα i).left, M, hM, (hα i).right⟩
  have hceq1 := cassels_eq_one hp hM hndvd (isPrimitiveRoot_zeta hp.pos) hα
  rw [← hβsum] at hceq1
  have hdiff_lb : ∑ i ∈ nzFin α, ∑ j ∈ nzFin α, (if α i ≠ α j then (1 : ℝ) else 0) ≤
      ∑ i ∈ nzFin α, ∑ j ∈ nzFin α, normTrace (α i - α j) := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    split_ifs with hne
    · exact one_le_normTrace_of_ne_zero ((hα i).left.sub (hα j).left) (sub_ne_zero.mpr hne)
    · exact normTrace_nonneg _
  have hsym_eq : ∑ i ∈ nzFin α, ∑ j ∈ nzFin α, normTrace (α i - α j) =
      2 * ∑ i ∈ nzFin α, ∑ j ∈ (nzFin α).filter (i < ·), normTrace (α i - α j) := by
    have hcomm : ∀ i j : Fin p, normTrace (α j - α i) = normTrace (α i - α j) := fun i j => by
      rw [show α j - α i = -(α i - α j) by ring, normTrace_neg ((hci i).sub (hci j))]
    have hsplit : ∀ i ∈ nzFin α, ∑ j ∈ nzFin α, normTrace (α i - α j) =
        ∑ j ∈ (nzFin α).filter (i < ·), normTrace (α i - α j) +
        ∑ j ∈ (nzFin α).filter (· < i), normTrace (α i - α j) := fun i hi => by
      have hdisj : Disjoint ((nzFin α).filter (i < ·)) ((nzFin α).filter (· < i)) := by
        rw [Finset.disjoint_left]; intro j hj1 hj2
        exact lt_asymm (Finset.mem_filter.mp hj1).right (Finset.mem_filter.mp hj2).right
      have hsub : (nzFin α).filter (i < ·) ∪ (nzFin α).filter (· < i) = (nzFin α).erase i := by
        ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro (⟨hj, hlt⟩ | ⟨hj, hlt⟩)
          · exact ⟨hlt.ne', hj⟩
          · exact ⟨hlt.ne, hj⟩
        · rintro ⟨hne, hj⟩
          rcases lt_or_gt_of_ne hne with hlt | hlt
          · exact Or.inr ⟨hj, hlt⟩
          · exact Or.inl ⟨hj, hlt⟩
      rw [← Finset.sum_union hdisj, hsub,
        ← Finset.add_sum_erase (nzFin α) (fun j => normTrace (α i - α j)) hi,
        sub_self, normTrace_zero, zero_add]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    have hswap : ∑ i ∈ nzFin α, ∑ j ∈ (nzFin α).filter (· < i), normTrace (α i - α j) =
        ∑ i ∈ nzFin α, ∑ j ∈ (nzFin α).filter (i < ·), normTrace (α i - α j) := by
      have h1 : ∀ i : Fin p, ∑ j ∈ (nzFin α).filter (· < i), normTrace (α i - α j) =
          ∑ j ∈ nzFin α, if j < i then normTrace (α i - α j) else 0 :=
        fun _ => Finset.sum_filter _ _
      have h2 : ∀ i : Fin p, ∑ j ∈ (nzFin α).filter (i < ·), normTrace (α i - α j) =
          ∑ j ∈ nzFin α, if i < j then normTrace (α i - α j) else 0 :=
        fun _ => Finset.sum_filter _ _
      simp_rw [h1, h2]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      split_ifs with h
      · exact hcomm i j
      · rfl
    linarith
  have hp_nn : (0 : ℝ) ≤ ((p - (nzFin α).card : ℕ) : ℝ) := by positivity
  nlinarith

/-- If `star (α i) = α (-i)` and exactly four `α i` are nonzero, the support is
`{i₁, -i₁, i₂, -i₂}` with `i₁, i₂` nonzero and `i₁ ≠ ±i₂`. -/
lemma exists_two_pairs_of_card_four {p : ℕ} [NeZero p] (hp : p.Prime) (hp2 : p ≠ 2)
    {α : Fin p → ℂ} (hstar : ∀ i, star (α i) = α (-i))
    (hX : (Finset.univ.filter (fun i => α i ≠ 0)).card = 4) :
    ∃ i₁ i₂ : Fin p, i₁ ≠ 0 ∧ i₂ ≠ 0 ∧ i₁ ≠ -i₁ ∧ i₂ ≠ -i₂ ∧ i₁ ≠ i₂ ∧ i₁ ≠ -i₂ ∧
      Finset.univ.filter (fun i => α i ≠ 0) = {i₁, -i₁, i₂, -i₂} := by
  have hsymm : ∀ x ∈ nzFin α, -x ∈ nzFin α := fun x hx => by
    simp only [nzFin, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rw [← hstar x]; exact star_ne_zero.mpr hx
  have h0not : (0 : Fin p) ∉ nzFin α := by
    intro h0
    have hev := card_even_of_symm_not_mem_zero hp hp2 (S := (nzFin α).erase 0)
      (fun x hx => Finset.mem_erase.mpr
        ⟨fun h => (Finset.mem_erase.mp hx).left (neg_eq_zero.mp h),
         hsymm x (Finset.mem_erase.mp hx).right⟩)
      (Finset.notMem_erase 0 _)
    rw [Finset.card_erase_of_mem h0, hX] at hev
    rcases hev with ⟨r, hr⟩; omega
  obtain ⟨i₁, hi₁⟩ := Finset.card_pos.mp
    (by rw [show (nzFin α).card = 4 from hX]; norm_num : 0 < (nzFin α).card)
  have hi₁0 : i₁ ≠ 0 := fun h => h0not (h ▸ hi₁)
  have h1pm : i₁ ≠ -i₁ := neg_ne_self_of_odd_prime hp hp2 hi₁0
  have hni₁ : -i₁ ∈ nzFin α := hsymm i₁ hi₁
  have hsub1 : ({i₁, -i₁} : Finset (Fin p)) ⊆ nzFin α := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hrem_pos : 0 < (nzFin α \ {i₁, -i₁}).card := by
    rw [Finset.card_sdiff_of_subset hsub1, Finset.card_pair h1pm, hX]; norm_num
  obtain ⟨i₂, hi₂_diff⟩ := Finset.card_pos.mp hrem_pos
  have hi₂ : i₂ ∈ nzFin α := (Finset.mem_sdiff.mp hi₂_diff).left
  have hi₂_not : i₂ ∉ ({i₁, -i₁} : Finset (Fin p)) := (Finset.mem_sdiff.mp hi₂_diff).right
  have hi₂0 : i₂ ≠ 0 := fun h => h0not (h ▸ hi₂)
  have h2pm : i₂ ≠ -i₂ := neg_ne_self_of_odd_prime hp hp2 hi₂0
  have h12 : i₁ ≠ i₂ := fun h => hi₂_not (by simp [h])
  have h12n : i₁ ≠ -i₂ := fun h => hi₂_not (by simp [h])
  have hni₂ : -i₂ ∈ nzFin α := hsymm i₂ hi₂
  have hsub2 : ({i₁, -i₁, i₂, -i₂} : Finset (Fin p)) ⊆ nzFin α := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have hcard4 : ({i₁, -i₁, i₂, -i₂} : Finset (Fin p)).card = 4 := by
    have hni1_i2 : -i₁ ≠ i₂ := fun h => h12n (by rw [← neg_neg i₁, h])
    have hni1_ni2 : -i₁ ≠ -i₂ := fun h => h12 (neg_injective h)
    rw [Finset.card_insert_of_notMem (by simp [h1pm, h12, h12n]),
      Finset.card_insert_of_notMem (by simp [hni1_i2, hni1_ni2]),
      Finset.card_pair h2pm]
  exact ⟨i₁, i₂, hi₁0, hi₂0, h1pm, h2pm, h12, h12n,
    (Finset.eq_of_subset_of_card_le hsub2 (by rw [hcard4, hX])).symm⟩

/-- If `star (α i) = α (-i)` and exactly five `α i` are nonzero, the support is
`{0, i₁, -i₁, i₂, -i₂}` with `i₁, i₂` nonzero and `i₁ ≠ ±i₂`. -/
lemma exists_zero_two_pairs_of_card_five {p : ℕ} [NeZero p] (hp : p.Prime) (hp2 : p ≠ 2)
    {α : Fin p → ℂ} (hstar : ∀ i, star (α i) = α (-i))
    (hX : (Finset.univ.filter (fun i => α i ≠ 0)).card = 5) :
    ∃ i₁ i₂ : Fin p, i₁ ≠ 0 ∧ i₂ ≠ 0 ∧ i₁ ≠ -i₁ ∧ i₂ ≠ -i₂ ∧ i₁ ≠ i₂ ∧ i₁ ≠ -i₂ ∧
      Finset.univ.filter (fun i => α i ≠ 0) = {0, i₁, -i₁, i₂, -i₂} := by
  have hsymm : ∀ x ∈ nzFin α, -x ∈ nzFin α := fun x hx => by
    simp only [nzFin, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rw [← hstar x]; exact star_ne_zero.mpr hx
  have h0in : (0 : Fin p) ∈ nzFin α := by
    by_contra h0not
    have hev := card_even_of_symm_not_mem_zero hp hp2 hsymm h0not
    rw [hX] at hev; rcases hev with ⟨r, hr⟩; omega
  set α' : Fin p → ℂ := fun i => if i = 0 then 0 else α i
  have hstar' : ∀ i, star (α' i) = α' (-i) := fun i => by
    simp only [α']; by_cases h : i = 0
    · simp [h]
    · have hn : -i ≠ 0 := fun h0 => h (neg_eq_zero.mp h0)
      rw [ite_eq_right_iff.mpr (fun hh => (h hh).elim),
        ite_eq_right_iff.mpr (fun hh => (hn hh).elim), hstar i]
  have hnz' : nzFin α' = (nzFin α).erase 0 := by
    ext i; simp only [nzFin, α', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    by_cases h : i = 0 <;> simp [h]
  have hX4 : (nzFin α').card = 4 := by rw [hnz', Finset.card_erase_of_mem h0in, hX]
  obtain ⟨i₁, i₂, hi₁0, hi₂0, h1pm, h2pm, h12, h12n, hSnz'⟩ :=
    exists_two_pairs_of_card_four hp hp2 hstar' hX4
  exact ⟨i₁, i₂, hi₁0, hi₂0, h1pm, h2pm, h12, h12n, by
    -- Fold `Finset.univ.filter (fun i => α i ≠ 0)` as `nzFin α`
    change nzFin α = _
    rw [← Finset.insert_erase h0in, ← hnz']; exact congrArg (insert 0) hSnz'⟩

/-- If `star (α i) = α (-i)` and exactly six `α i` are nonzero, the support is
`{i₁, -i₁, i₂, -i₂, i₃, -i₃}` with the `i_m` nonzero and pairwise distinct up to sign. -/
lemma exists_three_pairs_of_card_six {p : ℕ} [NeZero p] (hp : p.Prime) (hp2 : p ≠ 2)
    {α : Fin p → ℂ} (hstar : ∀ i, star (α i) = α (-i))
    (hX : (Finset.univ.filter (fun i => α i ≠ 0)).card = 6) :
    ∃ i₁ i₂ i₃ : Fin p, i₁ ≠ 0 ∧ i₂ ≠ 0 ∧ i₃ ≠ 0 ∧
      i₁ ≠ -i₁ ∧ i₂ ≠ -i₂ ∧ i₃ ≠ -i₃ ∧
      i₁ ≠ i₂ ∧ i₁ ≠ -i₂ ∧ i₁ ≠ i₃ ∧ i₁ ≠ -i₃ ∧ i₂ ≠ i₃ ∧ i₂ ≠ -i₃ ∧
      Finset.univ.filter (fun i => α i ≠ 0) = {i₁, -i₁, i₂, -i₂, i₃, -i₃} := by
  have hsymm : ∀ x ∈ nzFin α, -x ∈ nzFin α := fun x hx => by
    simp only [nzFin, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rw [← hstar x]; exact star_ne_zero.mpr hx
  have h0not : (0 : Fin p) ∉ nzFin α := by
    intro h0
    have hev := card_even_of_symm_not_mem_zero hp hp2 (S := (nzFin α).erase 0)
      (fun x hx => Finset.mem_erase.mpr
        ⟨fun h => (Finset.mem_erase.mp hx).left (neg_eq_zero.mp h),
         hsymm x (Finset.mem_erase.mp hx).right⟩)
      (Finset.notMem_erase 0 _)
    rw [Finset.card_erase_of_mem h0, hX] at hev
    rcases hev with ⟨r, hr⟩; omega
  obtain ⟨i₁, hi₁⟩ := Finset.card_pos.mp
    (by rw [show (nzFin α).card = 6 from hX]; norm_num : 0 < (nzFin α).card)
  have hi₁0 : i₁ ≠ 0 := fun h => h0not (h ▸ hi₁)
  have h1pm : i₁ ≠ -i₁ := neg_ne_self_of_odd_prime hp hp2 hi₁0
  have hni₁ : -i₁ ∈ nzFin α := hsymm i₁ hi₁
  set α' : Fin p → ℂ := fun i => if i = i₁ ∨ i = -i₁ then 0 else α i
  have hstar' : ∀ i, star (α' i) = α' (-i) := fun i => by
    simp only [α']
    by_cases h : i = i₁ ∨ i = -i₁
    · have hn : -i = i₁ ∨ -i = -i₁ := by rcases h with rfl | rfl <;> simp
      rw [ite_eq_left_iff.mpr (fun hh => (hh h).elim),
        ite_eq_left_iff.mpr (fun hh => (hh hn).elim), star_zero]
    · have hn : ¬ (-i = i₁ ∨ -i = -i₁) := by
        rintro (h1 | h1)
        · exact h (Or.inr (by rw [← neg_neg i, h1]))
        · exact h (Or.inl (neg_injective h1))
      rw [ite_eq_right_iff.mpr (fun hh => (h hh).elim),
        ite_eq_right_iff.mpr (fun hh => (hn hh).elim), hstar i]
  have hsub1 : ({i₁, -i₁} : Finset (Fin p)) ⊆ nzFin α := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hnz' : nzFin α' = nzFin α \ {i₁, -i₁} := by
    ext i; simp only [nzFin, α', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
      Finset.mem_insert, Finset.mem_singleton]
    by_cases h : i = i₁ ∨ i = -i₁ <;> simp [h]
  have hX4 : (nzFin α').card = 4 := by
    rw [hnz', Finset.card_sdiff_of_subset hsub1, Finset.card_pair h1pm, hX]
  obtain ⟨i₂, i₃, hi₂0, hi₃0, h2pm, h3pm, h23, h23n, hSnz'⟩ :=
    exists_two_pairs_of_card_four hp hp2 hstar' hX4
  have hi₂_in' : i₂ ∈ nzFin α' := by dsimp only [nzFin]; rw [hSnz']; simp
  have hi₃_in' : i₃ ∈ nzFin α' := by dsimp only [nzFin]; rw [hSnz']; simp
  have hi₂_not : i₂ ∉ ({i₁, -i₁} : Finset (Fin p)) := (Finset.mem_sdiff.mp (hnz' ▸ hi₂_in')).right
  have hi₃_not : i₃ ∉ ({i₁, -i₁} : Finset (Fin p)) := (Finset.mem_sdiff.mp (hnz' ▸ hi₃_in')).right
  have h12 : i₁ ≠ i₂ := fun h => hi₂_not (by simp [h])
  have h12n : i₁ ≠ -i₂ := fun h => hi₂_not (by simp [h])
  have h13 : i₁ ≠ i₃ := fun h => hi₃_not (by simp [h])
  have h13n : i₁ ≠ -i₃ := fun h => hi₃_not (by simp [h])
  have hSnz : nzFin α = {i₁, -i₁, i₂, -i₂, i₃, -i₃} := by
    ext x
    by_cases hx : x ∈ ({i₁, -i₁} : Finset (Fin p))
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx with rfl | rfl <;> simp [hi₁, hni₁]
    · have hiff : x ∈ nzFin α ↔ x ∈ Finset.univ.filter (fun i => α' i ≠ 0) := by
        -- Fold filter predicate as `nzFin α'`
        change x ∈ nzFin α ↔ x ∈ nzFin α'
        rw [hnz', Finset.mem_sdiff]; simp [hx]
      rw [hiff, hSnz']; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
  exact ⟨i₁, i₂, i₃, hi₁0, hi₂0, hi₃0, h1pm, h2pm, h3pm, h12, h12n, h13, h13n, h23, h23n, hSnz⟩

/-! ### Sections 6.2, 6.3 and 6.5: the cases `X = 2`, `X = 3`, `X = 4` -/

/-- `Re (z * ζ_p ^ r + star z * ζ_p ^ (-r)) = 2 * ‖z‖ * cos (arg z + 2π r / p)`. -/
private lemma two_re_mul_zeta_pow {p : ℕ} (hp : 0 < p) (z : ℂ) (r : ℕ) :
    (z * zeta p ^ r + star z * (zeta p ^ r)⁻¹).re =
      2 * ‖z‖ * Real.cos (Complex.arg z + 2 * Real.pi * r / p) := by
  have hstar_inv : star (zeta p ^ r) = (zeta p ^ r)⁻¹ := by
    rw [star_pow, star_zeta, inv_pow]
  have hre : (z * zeta p ^ r + star z * (zeta p ^ r)⁻¹).re = 2 * (z * zeta p ^ r).re := by
    rw [← hstar_inv, ← star_mul', Complex.add_re, Complex.star_def, Complex.conj_re]; ring
  rw [hre]
  have hzr : z * zeta p ^ r =
      ((‖z‖ : ℝ) : ℂ) * Complex.exp (((Complex.arg z + 2 * Real.pi * r / p : ℝ) : ℂ) * I) := by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I z]
    rw [zeta_def_of_ne_zero hp.ne', ← Complex.exp_nat_mul, mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  rw [hzr, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, mul_zero, sub_zero, mul_one, add_zero]
  ring

/-- For `p` prime, `i₀ : Fin p` nonzero and `1 ≤ r < p`, there is a unit `k : (ZMod p)ˣ` with
`k * i₀ ≡ r` modulo `p`. -/
private lemma exists_unit_mul_val_eq {p : ℕ} [NeZero p] (hp : p.Prime) {i₀ : Fin p} (hi₀ : i₀ ≠ 0)
    {r : ℕ} (hr1 : 1 ≤ r) (hrp : r < p) :
    ∃ k : (ZMod p)ˣ, ((k : ZMod p).val * (i₀ : ℕ)) % p = r := by
  have : Fact p.Prime := ⟨hp⟩
  have hi_ne : ((i₀ : ℕ) : ZMod p) ≠ 0 := by
    intro h
    have := congrArg ZMod.val h
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt i₀.isLt, ZMod.val_zero] at this
    exact hi₀ (Fin.ext this)
  have hr_ne : (r : ZMod p) ≠ 0 := by
    intro h
    have := congrArg ZMod.val h
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hrp, ZMod.val_zero] at this
    omega
  let ui : (ZMod p)ˣ := Units.mk0 ((i₀ : ℕ) : ZMod p) hi_ne
  let ur : (ZMod p)ˣ := Units.mk0 (r : ZMod p) hr_ne
  have hui : ((ui⁻¹ : (ZMod p)ˣ) : ZMod p) * ((i₀ : ℕ) : ZMod p) = 1 := by
    rw [show ((i₀ : ℕ) : ZMod p) = (ui : ZMod p) from rfl, ← Units.val_mul, inv_mul_cancel,
      Units.val_one]
  refine ⟨ur * ui⁻¹, ?_⟩
  have hmul : (((ur * ui⁻¹ : (ZMod p)ˣ) : ZMod p) * ((i₀ : ℕ) : ZMod p)) = (r : ZMod p) := by
    rw [Units.val_mul, mul_assoc, hui, mul_one]; rfl
  have hv := congrArg ZMod.val hmul
  rw [ZMod.val_mul, ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt i₀.isLt,
    Nat.mod_eq_of_lt hrp] at hv
  exact hv

/-- **Section 6.2** (`X = 2`). Let `p ≥ 11` be a prime not dividing `M` and let
`β = ∑ i : Fin p, α i * ζ_p ^ i` be a cyclotomic integer with `6 ≤ numRoots β` and
`house β < 76 / 33`, where the `α i` are algebraic integers in `ℚ(ζ_M)` with
`star (α i) = α (-i)`. Then it is impossible that exactly two `α i` are nonzero. (The paper
treats `p ≥ 7`.) -/
lemma squarefree_conductor_X2 {p M : ℕ} (hp : p.Prime) (hp11 : 11 ≤ p) (hM : 0 < M)
    (hndvd : ¬ p ∣ M)
    {β : ℂ} (hβ : IsCyclotomicInt β) (hnum : 6 ≤ numRoots β) (hhouse : house β < 76 / 33)
    {α : Fin p → ℂ} (hα : ∀ i, IsIntegral ℤ (α i) ∧ α i ∈ Complex.cyclotomicIntermediateField M)
    (hβsum : β = ∑ i : Fin p, α i * zeta p ^ (i : ℕ))
    (hstar : ∀ i, star (α i) = α (-i))
    (hX : (Finset.univ.filter (fun i => α i ≠ 0)).card = 2) : False := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero M := ⟨hM.ne'⟩
  have : NeZero (p * M) := ⟨(mul_pos hp.pos hM).ne'⟩
  have hp2 : p ≠ 2 := by omega
  have hsymm : ∀ x ∈ nzFin α, -x ∈ nzFin α := fun x hx => by
    simp only [nzFin, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rw [← hstar x]; exact star_ne_zero.mpr hx
  have h0not : (0 : Fin p) ∉ nzFin α := by
    intro h0
    have hev := card_even_of_symm_not_mem_zero hp hp2 (S := (nzFin α).erase 0)
      (fun x hx => Finset.mem_erase.mpr
        ⟨fun h => (Finset.mem_erase.mp hx).left (neg_eq_zero.mp h),
         hsymm x (Finset.mem_erase.mp hx).right⟩)
      (Finset.notMem_erase 0 _)
    rw [Finset.card_erase_of_mem h0, hX] at hev
    rcases hev with ⟨r, hr⟩; omega
  obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp
    (by rw [show (nzFin α).card = 2 from hX]; norm_num : 0 < (nzFin α).card)
  have hi₀_ne0 : i₀ ≠ 0 := fun h => h0not (h ▸ hi₀)
  have hne_pm : i₀ ≠ -i₀ := neg_ne_self_of_odd_prime hp hp2 hi₀_ne0
  have hni₀ : -i₀ ∈ nzFin α := hsymm i₀ hi₀
  have hSnz : nzFin α = {i₀, -i₀} :=
    (Finset.eq_of_subset_of_card_le
      (fun x hx => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption)
      (by rw [Finset.card_pair hne_pm, hX])).symm
  set a := α i₀
  have ha_ci : IsCyclotomicInt a := isCyclotomicInt_iff.mpr ⟨(hα i₀).left, M, hM, (hα i₀).right⟩
  have hζroot : IsRootOfUnity (zeta p) := isRootOfUnity_zeta hp.pos
  have hβpair : β = a * zeta p ^ (i₀ : ℕ) + star a * zeta p ^ ((-i₀ : Fin p) : ℕ) := by
    rw [hβsum, sum_eq_sum_nzFin]
    -- Fold `Finset.univ.filter (fun i => α i ≠ 0)` as `nzFin α`
    change ∑ i ∈ nzFin α, α i * zeta p ^ (i : ℕ) = _
    rw [hSnz, Finset.sum_pair hne_pm, ← hstar i₀]
  have ha_num : 3 ≤ numRoots a := by
    by_contra hlt; push Not at hlt
    have h1 : numRoots (a * zeta p ^ (i₀ : ℕ)) = numRoots a := by
      rw [mul_comm]; exact numRoots_mul_rootOfUnity ha_ci (hζroot.pow _)
    have h2 : numRoots (star a * zeta p ^ ((-i₀ : Fin p) : ℕ)) = numRoots a := by
      rw [mul_comm, numRoots_mul_rootOfUnity ha_ci.star_conj (hζroot.pow _), numRoots_star ha_ci]
    have hle : numRoots β ≤ numRoots (a * zeta p ^ (i₀ : ℕ)) +
        numRoots (star a * zeta p ^ ((-i₀ : Fin p) : ℕ)) := by
      rw [hβpair]
      exact numRoots_add_le (ha_ci.mul (.of_isRootOfUnity (hζroot.pow _)))
        (ha_ci.star_conj.mul (.of_isRootOfUnity (hζroot.pow _)))
    omega
  have hMa : 2 ≤ normTrace a := two_le_normTrace_of_three_le_numRoots ha_ci ha_num
  obtain ⟨v, hv⟩ := exists_cyclotomicRingHom_norm_sq_ge_normTrace (hα i₀).right
  set a' := cHom M v a
  have ha'_ge : Real.sqrt 2 ≤ ‖a'‖ := by
    rw [Real.sqrt_le_left (norm_nonneg _)]; exact le_trans hMa hv
  obtain ⟨r, hr1, hrp, hcos_r⟩ := exists_unit_cos_ge (by omega : 3 ≤ p) (Complex.arg a')
  obtain ⟨k, hk⟩ := exists_unit_mul_val_eq hp hi₀_ne0 hr1 hrp
  set u := (unitsCrtEquiv hp hndvd).symm (k, v)
  have hconj : cHom (p * M) u β = a' * zeta p ^ r + star a' * (zeta p ^ r)⁻¹ := by
    rw [hβsum, crt_cyclotomicRingHom_apply_sum hp hndvd (isPrimitiveRoot_zeta hp.pos)
      (fun i => (hα i).right) k v]
    have hsum_f : ∑ i : Fin p, cHom M v (α i) * zeta p ^ ((k : ZMod p).val * (i : ℕ)) =
        ∑ i ∈ nzFin α, cHom M v (α i) * zeta p ^ ((k : ZMod p).val * (i : ℕ)) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs with h
      · rfl
      · push Not at h; simp [h]
    rw [hsum_f, hSnz, Finset.sum_pair hne_pm, ← hstar i₀,
      ← cyclotomicRingHom_comm_star v (hα i₀).right]
    have hpow1 : zeta p ^ ((k : ZMod p).val * (i₀ : ℕ)) = zeta p ^ r := by
      rw [← Nat.div_add_mod ((k : ZMod p).val * (i₀ : ℕ)) p, pow_add, pow_mul, zeta_pow_self,
        one_pow, one_mul, hk]
    have hpow2 : zeta p ^ ((k : ZMod p).val * ((-i₀ : Fin p) : ℕ)) = (zeta p ^ r)⁻¹ := by
      apply eq_inv_of_mul_eq_one_right
      rw [← hpow1, ← pow_add, ← mul_add]
      have hdvd : p ∣ (i₀ : ℕ) + ((-i₀ : Fin p) : ℕ) := by
        have h0 : ((i₀ + (-i₀) : Fin p) : ℕ) = 0 := by simp
        rw [Fin.val_add] at h0; exact Nat.dvd_of_mod_eq_zero h0
      rcases hdvd with ⟨c, hc⟩
      rw [hc, ← mul_assoc, mul_comm _ p, mul_assoc, pow_mul, zeta_pow_self, one_pow]
    rw [hpow1, hpow2]
  have hcos_p11 : Real.cos (2 * Real.pi / 11) ≤ Real.cos (2 * Real.pi / p) := by
    have hpi : 0 < Real.pi := Real.pi_pos
    have hp11R : (11 : ℝ) ≤ p := by exact_mod_cast hp11
    have hle : 2 * Real.pi / p ≤ 2 * Real.pi / 11 := by gcongr
    exact Real.strictAntiOn_cos.antitoneOn
      ⟨by positivity, by nlinarith⟩ ⟨by positivity, by nlinarith⟩ hle
  have hre_ge : 2 * Real.sqrt 2 * (836 / 1000 : ℝ) ≤ (cHom (p * M) u β).re := by
    rw [hconj, two_re_mul_zeta_pow hp.pos]
    have hcos_ge : (836 / 1000 : ℝ) ≤ Real.cos (Complex.arg a' + 2 * Real.pi * r / p) :=
      le_trans cos_two_pi_div_11_ge (le_trans hcos_p11 hcos_r)
    nlinarith [norm_nonneg a', Real.sqrt_nonneg 2]
  have hnorm_ge : 2 * Real.sqrt 2 * (836 / 1000 : ℝ) ≤ house β := by
    calc 2 * Real.sqrt 2 * (836 / 1000 : ℝ) ≤ (cHom (p * M) u β).re := hre_ge
      _ ≤ |(cHom (p * M) u β).re| := le_abs_self _
      _ ≤ ‖cHom (p * M) u β‖ := Complex.abs_re_le_norm _
      _ ≤ house β := norm_le_house hβ.isAlgebraic (cyclotomicRingHom_mem_rootSet u hβ.isAlgebraic)
  have hsqrt2_gt : (1414 / 1000 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  linarith

/-- If `star (α i) = α (-i)` and exactly three `α i` are nonzero, the support is `{0, i₀, -i₀}`
with `i₀ ≠ 0`. -/
private lemma squarefree_conductor_X3_support {p : ℕ} [NeZero p] (hp : p.Prime) (hp2 : p ≠ 2)
    {α : Fin p → ℂ} (hstar : ∀ i, star (α i) = α (-i))
    (hX : (Finset.univ.filter (fun i => α i ≠ 0)).card = 3) :
    ∃ i₀ : Fin p, i₀ ≠ 0 ∧ i₀ ≠ -i₀ ∧ -i₀ ≠ 0 ∧ α i₀ ≠ 0 ∧ α 0 ≠ 0 ∧
      nzFin α = {0, i₀, -i₀} := by
  have hsymm : ∀ x ∈ nzFin α, -x ∈ nzFin α := fun x hx => by
    simp only [nzFin, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rw [← hstar x]; exact star_ne_zero.mpr hx
  have h0in : (0 : Fin p) ∈ nzFin α := by
    by_contra h0not
    have hev := card_even_of_symm_not_mem_zero hp hp2 hsymm h0not
    rw [hX] at hev; rcases hev with ⟨r, hr⟩; omega
  obtain ⟨i₀, hi₀_er⟩ := Finset.card_pos.mp
    (by rw [Finset.card_erase_of_mem h0in, hX]; norm_num : 0 < ((nzFin α).erase 0).card)
  have hi₀_ne0 : i₀ ≠ 0 := (Finset.mem_erase.mp hi₀_er).left
  have hi₀ : i₀ ∈ nzFin α := (Finset.mem_erase.mp hi₀_er).right
  have hni₀ : -i₀ ∈ nzFin α := hsymm i₀ hi₀
  have hne_pm : i₀ ≠ -i₀ := neg_ne_self_of_odd_prime hp hp2 hi₀_ne0
  have hne_n0 : -i₀ ≠ 0 := fun h => hi₀_ne0 (neg_eq_zero.mp h)
  have hSnz : nzFin α = {0, i₀, -i₀} :=
    (Finset.eq_of_subset_of_card_le
      (fun x hx => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption)
      (by
        rw [Finset.card_insert_of_notMem (by simp [hi₀_ne0.symm, hne_n0.symm]),
          Finset.card_pair hne_pm, hX])).symm
  exact ⟨i₀, hi₀_ne0, hne_pm, hne_n0, (Finset.mem_filter.mp hi₀).right,
    (Finset.mem_filter.mp h0in).right, hSnz⟩

/-- **Section 6.3** (`X = 3`). Let `p ≥ 11` be a prime not dividing `M` and let
`β = ∑ i : Fin p, α i * ζ_p ^ i` be a cyclotomic integer with `house β < 76 / 33`, where the `α i`
are algebraic integers in `ℚ(ζ_M)` with `star (α i) = α (-i)`. Then it is impossible that exactly
three `α i` are nonzero. -/
lemma squarefree_conductor_X3 {p M : ℕ} (hp : p.Prime) (hp11 : 11 ≤ p) (hM : 0 < M)
    (hndvd : ¬ p ∣ M)
    {β : ℂ} (hβ : IsCyclotomicInt β) (hhouse : house β < 76 / 33)
    {α : Fin p → ℂ} (hα : ∀ i, IsIntegral ℤ (α i) ∧ α i ∈ Complex.cyclotomicIntermediateField M)
    (hβsum : β = ∑ i : Fin p, α i * zeta p ^ (i : ℕ))
    (hstar : ∀ i, star (α i) = α (-i))
    (hX : (Finset.univ.filter (fun i => α i ≠ 0)).card = 3) : False := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero M := ⟨hM.ne'⟩
  have : NeZero (p * M) := ⟨(mul_pos hp.pos hM).ne'⟩
  obtain ⟨i₀, hi₀_ne0, hne_pm, hne_n0, hane, hgne, hSnz⟩ :=
    squarefree_conductor_X3_support hp (by omega) hstar hX
  set a := α i₀
  set g := α 0
  have hg_star : star g = g := by simpa using hstar 0
  have hag_M : 1 ≤ normTrace (a * g) :=
    one_le_normTrace_of_ne_zero ((hα i₀).left.mul (hα 0).left) (mul_ne_zero hane hgne)
  obtain ⟨v, hv⟩ :=
    exists_cyclotomicRingHom_norm_sq_ge_normTrace (mul_mem (hα i₀).right (hα 0).right)
  set a' := cHom M v a
  set g' := cHom M v g
  have hag'_ge : 1 ≤ ‖a'‖ * ‖g'‖ := by
    have hsq : 1 ≤ ‖a' * g'‖ ^ 2 := by
      have : cHom M v (a * g) = a' * g' := map_mul _ _ _
      rw [← this]; exact le_trans hag_M hv
    rw [norm_mul] at hsq
    nlinarith [mul_nonneg (norm_nonneg a') (norm_nonneg g')]
  have hg'_im : g'.im = 0 := by
    have hstar' : star g' = g' := by
      dsimp only [g', cHom]
      rw [cyclotomicRingHom_comm_star v (hα 0).right, hg_star]
    have := congrArg Complex.im hstar'
    rw [Complex.star_def, Complex.conj_im] at this; linarith
  set s : ℝ := if 0 ≤ g'.re then 1 else -1
  have hs_abs : |s| = 1 := by simp only [s]; split_ifs <;> norm_num
  have hsg'_re : s * g'.re = ‖g'‖ := by
    have hng : ‖g'‖ = |g'.re| := by rw [← Complex.re_add_im g', hg'_im]; simp
    rw [hng]; simp only [s]; split_ifs with h
    · rw [abs_of_nonneg h]; ring
    · rw [abs_of_neg (lt_of_not_ge h)]; ring
  obtain ⟨r, hr1, hrp, hcos_r⟩ := exists_unit_cos_ge (by omega : 3 ≤ p) (Complex.arg ((s : ℂ) * a'))
  obtain ⟨k, hk⟩ := exists_unit_mul_val_eq hp hi₀_ne0 hr1 hrp
  set u := (unitsCrtEquiv hp hndvd).symm (k, v)
  have hconj : cHom (p * M) u β = g' + (a' * zeta p ^ r + star a' * (zeta p ^ r)⁻¹) := by
    rw [hβsum, crt_cyclotomicRingHom_apply_sum hp hndvd (isPrimitiveRoot_zeta hp.pos)
      (fun i => (hα i).right) k v]
    have hsum_f : ∑ i : Fin p, cHom M v (α i) * zeta p ^ ((k : ZMod p).val * (i : ℕ)) =
        ∑ i ∈ nzFin α, cHom M v (α i) * zeta p ^ ((k : ZMod p).val * (i : ℕ)) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs with h
      · rfl
      · push Not at h; simp [h]
    rw [hsum_f, hSnz, Finset.sum_insert (by simp [hi₀_ne0.symm, hne_n0.symm]),
      Finset.sum_pair hne_pm, ← hstar i₀, ← cyclotomicRingHom_comm_star v (hα i₀).right]
    have hpow0 : zeta p ^ ((k : ZMod p).val * ((0 : Fin p) : ℕ)) = 1 := by simp
    have hpow1 : zeta p ^ ((k : ZMod p).val * (i₀ : ℕ)) = zeta p ^ r := by
      rw [← Nat.div_add_mod ((k : ZMod p).val * (i₀ : ℕ)) p, pow_add, pow_mul, zeta_pow_self,
        one_pow, one_mul, hk]
    have hpow2 : zeta p ^ ((k : ZMod p).val * ((-i₀ : Fin p) : ℕ)) = (zeta p ^ r)⁻¹ := by
      apply eq_inv_of_mul_eq_one_right
      rw [← hpow1, ← pow_add, ← mul_add]
      have hdvd : p ∣ (i₀ : ℕ) + ((-i₀ : Fin p) : ℕ) := by
        have h0 : ((i₀ + (-i₀) : Fin p) : ℕ) = 0 := by simp
        rw [Fin.val_add] at h0; exact Nat.dvd_of_mod_eq_zero h0
      rcases hdvd with ⟨c, hc⟩
      rw [hc, ← mul_assoc, mul_comm _ p, mul_assoc, pow_mul, zeta_pow_self, one_pow]
    rw [hpow0, hpow1, hpow2, mul_one]
  have hs_conj : ((s : ℂ) * cHom (p * M) u β).re =
      ‖g'‖ + 2 * ‖a'‖ * Real.cos (Complex.arg ((s : ℂ) * a') + 2 * Real.pi * r / p) := by
    have h1 : (s : ℂ) * cHom (p * M) u β = (s : ℂ) * g' +
        (((s : ℂ) * a') * zeta p ^ r + star ((s : ℂ) * a') * (zeta p ^ r)⁻¹) := by
      rw [hconj, star_mul, Complex.star_def, Complex.conj_ofReal]; ring
    rw [h1, Complex.add_re, two_re_mul_zeta_pow hp.pos]
    have hnorm_sa : ‖(s : ℂ) * a'‖ = ‖a'‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hs_abs, one_mul]
    rw [hnorm_sa]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hsg'_re]
  have hcos_ge : (836 / 1000 : ℝ) ≤
      Real.cos (Complex.arg ((s : ℂ) * a') + 2 * Real.pi * r / p) := by
    have hcos_p11 : Real.cos (2 * Real.pi / 11) ≤ Real.cos (2 * Real.pi / p) := by
      have hpi : 0 < Real.pi := Real.pi_pos
      have hp11R : (11 : ℝ) ≤ p := by exact_mod_cast hp11
      have hle : 2 * Real.pi / p ≤ 2 * Real.pi / 11 := by gcongr
      exact Real.strictAntiOn_cos.antitoneOn
        ⟨by positivity, by nlinarith⟩ ⟨by positivity, by nlinarith⟩ hle
    exact le_trans cos_two_pi_div_11_ge (le_trans hcos_p11 hcos_r)
  have hval_ge : ‖g'‖ + 2 * ‖a'‖ * (836 / 1000 : ℝ) ≤ house β := by
    calc ‖g'‖ + 2 * ‖a'‖ * (836 / 1000 : ℝ)
        ≤ ((s : ℂ) * cHom (p * M) u β).re := by rw [hs_conj]; nlinarith [norm_nonneg a']
      _ ≤ |((s : ℂ) * cHom (p * M) u β).re| := le_abs_self _
      _ ≤ ‖(s : ℂ) * cHom (p * M) u β‖ := Complex.abs_re_le_norm _
      _ = ‖cHom (p * M) u β‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hs_abs, one_mul]
      _ ≤ house β := norm_le_house hβ.isAlgebraic (cyclotomicRingHom_mem_rootSet u hβ.isAlgebraic)
  have hsq : (76 / 33 : ℝ) ^ 2 < (‖g'‖ + 2 * ‖a'‖ * (836 / 1000 : ℝ)) ^ 2 := by
    have hamgm : 8 * (836 / 1000 : ℝ) * (‖a'‖ * ‖g'‖) ≤
        (‖g'‖ + 2 * ‖a'‖ * (836 / 1000 : ℝ)) ^ 2 := by
      nlinarith [sq_nonneg (‖g'‖ - 2 * ‖a'‖ * (836 / 1000 : ℝ))]
    nlinarith
  nlinarith [house_nonneg β, norm_nonneg a', norm_nonneg g']

/-- **Section 6.5** (`X = 4`). Let `p ≥ 11` be a prime not dividing `M` and let
`β = ∑ i : Fin p, α i * ζ_p ^ i` satisfy `6 ≤ numRoots β` and `normTrace β < 23 / 6`, where the
`α i` are algebraic integers in `ℚ(ζ_M)` with `star (α i) = α (-i)`. Then it is impossible that
exactly four `α i` are nonzero. -/
lemma squarefree_conductor_X4 {p M : ℕ} (hp : p.Prime) (hp11 : 11 ≤ p) (hM : 0 < M)
    (hndvd : ¬ p ∣ M)
    {β : ℂ} (hnum : 6 ≤ numRoots β) (hMlt : normTrace β < 23 / 6)
    {α : Fin p → ℂ} (hα : ∀ i, IsIntegral ℤ (α i) ∧ α i ∈ Complex.cyclotomicIntermediateField M)
    (hβsum : β = ∑ i : Fin p, α i * zeta p ^ (i : ℕ))
    (hstar : ∀ i, star (α i) = α (-i))
    (hX : (Finset.univ.filter (fun i => α i ≠ 0)).card = 4) : False := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hp2 : p ≠ 2 := by omega
  obtain ⟨i₁, i₂, _, _, h1pm, h2pm, h12, h12n, hSnz⟩ :=
    exists_two_pairs_of_card_four hp hp2 hstar hX
  have hni1_ne_i2 : -i₁ ≠ i₂ := fun h => h12n (by rw [← neg_neg i₁, h])
  have hni1_ne_ni2 : -i₁ ≠ -i₂ := fun h => h12 (neg_injective h)
  have hζroot : IsRootOfUnity (zeta p) := isRootOfUnity_zeta hp.pos
  have hci : ∀ i : Fin p, IsCyclotomicInt (α i) := fun i =>
    isCyclotomicInt_iff.mpr ⟨(hα i).left, M, hM, (hα i).right⟩
  have hge2 : 2 ≤ numRoots (α i₁) ∨ 2 ≤ numRoots (α i₂) := by
    by_contra h; push Not at h
    have hle_sum : ∀ s : Finset (Fin p),
        numRoots (∑ i ∈ s, α i * zeta p ^ (i : ℕ)) ≤ ∑ i ∈ s, numRoots (α i) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [numRoots_zero]
      | @insert x s hx ih =>
        rw [Finset.sum_insert hx, Finset.sum_insert hx]
        have h1 : IsCyclotomicInt (α x * zeta p ^ (x : ℕ)) :=
          (hci x).mul (.of_isRootOfUnity (hζroot.pow _))
        have h2 : IsCyclotomicInt (∑ i ∈ s, α i * zeta p ^ (i : ℕ)) := by
          clear ih hx
          induction s using Finset.induction_on with
          | empty => simpa using IsCyclotomicInt.zero
          | @insert y t hy iht =>
            rw [Finset.sum_insert hy]
            exact ((hci y).mul (.of_isRootOfUnity (hζroot.pow _))).add iht
        have hnr : numRoots (α x * zeta p ^ (x : ℕ)) = numRoots (α x) := by
          rw [mul_comm]; exact numRoots_mul_rootOfUnity (hci x) (hζroot.pow _)
        have := numRoots_add_le h1 h2; omega
    have h4 := hle_sum (nzFin α)
    rw [← sum_eq_sum_nzFin, ← hβsum] at h4
    dsimp only [nzFin] at h4
    rw [hSnz, Finset.sum_insert (by simp [h1pm, h12, h12n]),
      Finset.sum_insert (by simp [hni1_ne_i2, hni1_ne_ni2]),
      Finset.sum_pair h2pm, ← hstar i₁, ← hstar i₂,
      numRoots_star (hci i₁), numRoots_star (hci i₂)] at h4
    omega
  have hmain : ∀ j₁ j₂ : Fin p, j₁ ≠ -j₁ → j₂ ≠ -j₂ → j₁ ≠ j₂ → j₁ ≠ -j₂ →
      nzFin α = {j₁, -j₁, j₂, -j₂} → 2 ≤ numRoots (α j₁) → False := by
    intro j₁ j₂ h1p h2p h12' h12n' hSnz' hnum1
    have hnj1_ne_j2 : -j₁ ≠ j₂ := fun h => h12n' (by rw [← neg_neg j₁, h])
    have hnj1_ne_nj2 : -j₁ ≠ -j₂ := fun h => h12' (neg_injective h)
    have hM1 : 3 / 2 ≤ normTrace (α j₁) := three_halves_le_normTrace_of_two_le_numRoots (hci j₁)
        hnum1
    have hj₂_mem : j₂ ∈ nzFin α := by rw [hSnz']; simp
    have hj₂_nz : α j₂ ≠ 0 := (Finset.mem_filter.mp hj₂_mem).right
    have hM2 : 1 ≤ normTrace (α j₂) := one_le_normTrace_of_ne_zero (hα j₂).left hj₂_nz
    have hSM_eq : ∑ i ∈ nzFin α, normTrace (α i) =
        2 * normTrace (α j₁) + 2 * normTrace (α j₂) := by
      rw [hSnz', Finset.sum_insert (by simp [h1p, h12', h12n']),
        Finset.sum_insert (by simp [hnj1_ne_j2, hnj1_ne_nj2]),
        Finset.sum_pair h2p, ← hstar j₁, ← hstar j₂,
        normTrace_star (hci j₁), normTrace_star (hci j₂)]; ring
    have hpR : (11 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp11
    have hp4_cast : ((p - 4 : ℕ) : ℝ) = (p : ℝ) - 4 := by rw [Nat.cast_sub (by omega)]; norm_num
    have hp1_cast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
    by_cases hsame : α j₂ = α j₁ ∨ α j₂ = star (α j₁)
    · have hM2' : 3 / 2 ≤ normTrace (α j₂) := by
        rcases hsame with h | h
        · rwa [h]
        · rw [h, normTrace_star (hci j₁)]; exact hM1
      have hbd := cassels_ordered_pair_bound hp hM hndvd hα hβsum (S_M := 6) (D := 0)
        (by linarith) (by
          have : 0 ≤ ∑ i ∈ nzFin α, ∑ j ∈ nzFin α, (if α i ≠ α j then (1 : ℝ) else 0) :=
            Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
          linarith)
      rw [hX, hp4_cast, hp1_cast] at hbd; nlinarith
    · push Not at hsame
      have hne_12 : α j₁ ≠ α j₂ := hsame.left.symm
      have hne_1n2 : α j₁ ≠ star (α j₂) := fun h => hsame.right (by rw [h, star_star])
      have hne_n12 : star (α j₁) ≠ α j₂ := hsame.right.symm
      have hne_n1n2 : star (α j₁) ≠ star (α j₂) := fun h => hsame.left (star_injective h.symm)
      have hD8 : (8 : ℝ) ≤ ∑ i ∈ nzFin α, ∑ j ∈ nzFin α, (if α i ≠ α j then (1 : ℝ) else 0) := by
        have hsum_exp : ∀ f : Fin p → ℝ,
            ∑ i ∈ nzFin α, f i = f j₁ + f (-j₁) + f j₂ + f (-j₂) := fun f => by
          rw [hSnz', Finset.sum_insert (by simp [h1p, h12', h12n']),
            Finset.sum_insert (by simp [hnj1_ne_j2, hnj1_ne_nj2]), Finset.sum_pair h2p]; ring
        rw [hsum_exp]; simp_rw [hsum_exp, ← hstar j₁, ← hstar j₂]
        have hnn : ∀ P : Prop, [Decidable P] → (0 : ℝ) ≤ if P then 1 else 0 := fun P _ => by
          split_ifs <;> norm_num
        simp only [hne_12, hne_1n2, hne_n12, hne_n1n2, hne_12.symm, hne_1n2.symm, hne_n12.symm,
          hne_n1n2.symm, ne_eq, not_false_eq_true, not_true_eq_false, ↓reduceIte]
        linarith [hnn (¬ α j₁ = star (α j₁)), hnn (¬ star (α j₁) = α j₁),
          hnn (¬ α j₂ = star (α j₂)), hnn (¬ star (α j₂) = α j₂)]
      have hbd := cassels_ordered_pair_bound hp hM hndvd hα hβsum (S_M := 5) (D := 4)
        (by linarith) (by linarith)
      rw [hX, hp4_cast, hp1_cast] at hbd; nlinarith
  rcases hge2 with h1 | h2
  · exact hmain i₁ i₂ h1pm h2pm h12 h12n hSnz h1
  · have hSnz_swap : nzFin α = {i₂, -i₂, i₁, -i₁} := by
      dsimp only [nzFin]
      rw [hSnz]; ext x; simp [or_comm, or_left_comm, or_assoc]
    exact hmain i₂ i₁ h2pm h1pm h12.symm (fun h => h12n (by rw [← neg_neg i₁, ← h])) hSnz_swap h2

end Papers.arxiv_1004_0665
