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

public import Papers.arxiv_1004_0665.SmallSums.Classification
public import Papers.arxiv_1004_0665.VanishingSums.RealFiveRoots
public import Papers.arxiv_1004_0665.Graph.Heights

import Papers.arxiv_1004_0665.Cyclotomic84.Real
import Papers.arxiv_1004_0665.NormalizedTrace.Basic
import Papers.arxiv_1004_0665.NormalizedTrace.PrimePower
import Papers.arxiv_1004_0665.SmallSums.Estimates
import Papers.arxiv_1004_0665.VanishingSums.Classification
import Papers.arxiv_1004_0665.VanishingSums.RealSums
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.NormNum

/-!
# Counterexamples to printed statements

This module collects explicit witnesses for the places where the printed text of
Calegari, Morrison, Snyder (arXiv:1004.0665v2) differs slightly from the statement that is
proved elsewhere in this formalization. Each witness satisfies the hypotheses of the printed
statement and violates its literal conclusion; none of them affects the main theorems of the
paper, whose sharp forms are proved in the neighbouring modules.

## Main results

- `neg_exc3_isCyclotomicInt_isTotallyReal_numRoots_house`,
  `not_isGaloisConjugate_neg_exc3_of_one_le`: the number `-(1 + 2 cos(2π/7))` is a totally real
  cyclotomic integer with `numRoots = 3` and house below `76/33`, and it is not Galois conjugate
  to any real number `≥ 1`.
- `not_forall_isGaloisConjugate_four_or_le_house`: Corollary 4.2.12 as printed (without
  "up to sign") is false.
- `not_forall_numRoots_le_two_or_le_house_or_isGaloisConjugate_ten`: Theorem 4.2.10 as printed
  (without "up to sign") is false.
- `fourZeta_232_conjugates_nonpos`, `not_forall_fourZeta_exists_positive_conjugate`:
  Theorem 4.2.6 as printed (with a positive conjugate in the third alternative) is false at
  `N = 232`, `(a, b) = (116, 1)`.
- `numRoots_exc4`: `numRoots ((1 + √5)/√2) = 4`.
- `gamma10a1_not_printed_sporadic`, `gamma10a2_not_printed_sporadic`: partial witnesses that the
  two real five-root orbits found in the proof of Lemma 4.1.3 are missing from item (8) of its
  printed statement (see the docstrings for exactly which printed forms are excluded).
- `doubleK5_fixed_root_not_isRootOfUnity_natDegree_algIntHeight`: for `K₅` glued to `K₅` at a
  vertex, the number `ρ = (3 + √5)/2` is a root of every `extendRecipPoly`, is not a root of
  unity, has degree `2` over `ℚ`, and has height `log ((3 + √5)/2) / 2 > 0`, independently of
  the extension length (sharpness of the hypothesis in Lemmas 11.1.2 and 11.1.3).
-/

public section

open scoped BigOperators ComplexConjugate Real Polynomial
open Complex Polynomial

namespace Papers.arxiv_1004_0665

/-! ### 1. Conjugates and polynomial relations -/

/-- A rational polynomial vanishing at `β` vanishes at every Galois conjugate of `β`. -/
private lemma aeval_eq_zero_of_mem_rootSet_minpoly {β z : ℂ} (P : ℚ[X]) (hP : aeval β P = 0)
    (hz : z ∈ (minpoly ℚ β).rootSet ℂ) : aeval z P = 0 := by
  obtain ⟨q, hq⟩ := minpoly.dvd ℚ β hP
  rw [hq, map_mul, (mem_rootSet.mp hz).right, zero_mul]

/-- If `z` is a Galois conjugate of `γ`, then `P(z)` is a Galois conjugate of `P(γ)` for every
rational polynomial `P`. -/
private lemma aeval_mem_rootSet_minpoly_aeval {γ z : ℂ} (P : ℚ[X])
    (hs : IsAlgebraic ℚ (aeval γ P)) (hz : z ∈ (minpoly ℚ γ).rootSet ℂ) :
    aeval z P ∈ (minpoly ℚ (aeval γ P)).rootSet ℂ := by
  have h0 : aeval γ ((minpoly ℚ (aeval γ P)).comp P) = 0 := by
    rw [aeval_comp]; exact minpoly.aeval ℚ _
  have h1 := aeval_eq_zero_of_mem_rootSet_minpoly _ h0 hz
  rw [aeval_comp] at h1
  exact mem_rootSet.mpr ⟨minpoly.ne_zero hs.isIntegral, h1⟩

private lemma numRoots_add_inv_le_two {ω : ℂ} (hω : IsRootOfUnity ω) :
    numRoots (ω + ω⁻¹) ≤ 2 :=
  numRoots_le_of_sum ![ω, ω⁻¹] (fun i => by fin_cases i <;> [exact hω; exact hω.inv])
    (by simp)

/-! ### 2. Corollary 4.2.12 and Theorem 4.2.10: the missing "up to sign" -/

private lemma exc3_eq_one_add_zeta7 :
    (exc3 : ℂ) = 1 + (zeta 7 ^ 1 + (zeta 7 ^ 1)⁻¹) := by
  have h := zeta_pow_add_inv (N := 7) (by norm_num) 1
  have harg : (2 * Real.pi * ((1 : ℕ) : ℝ) / ((7 : ℕ) : ℝ)) = 2 * Real.pi / 7 := by
    push_cast; ring
  rw [harg] at h
  rw [h, exc3_def]; push_cast; ring

private lemma isCyclotomicInt_exc3 : IsCyclotomicInt (exc3 : ℂ) := by
  rw [exc3_eq_one_add_zeta7]
  have hz := isRootOfUnity_zeta_pow 7 (by norm_num) 1
  exact IsCyclotomicInt.one.add
    ((IsCyclotomicInt.of_isRootOfUnity hz).add (IsCyclotomicInt.of_isRootOfUnity hz.inv))

/-- Every Galois conjugate of `-(1 + 2 cos(2π/7))` is a root of `X³ + 2X² - X - 1`. -/
private lemma neg_exc3_cubic_of_mem_rootSet {z : ℂ}
    (hz : z ∈ (minpoly ℚ (-(exc3 : ℂ))).rootSet ℂ) : z ^ 3 + 2 * z ^ 2 - z - 1 = 0 := by
  have hc : ((exc3 : ℝ) : ℂ) ^ 3 - 2 * (exc3 : ℂ) ^ 2 - (exc3 : ℂ) + 1 = 0 := by
    exact_mod_cast exc3_cubic
  have hP : aeval (-(exc3 : ℂ)) (X ^ 3 + 2 * X ^ 2 - X - 1 : ℚ[X]) = 0 := by
    simp only [map_sub, map_add, map_mul, map_pow, aeval_X, map_one, map_ofNat]
    linear_combination -hc
  have h := aeval_eq_zero_of_mem_rootSet_minpoly _ hP hz
  simp only [map_sub, map_add, map_mul, map_pow, aeval_X, map_one, map_ofNat] at h
  exact h

/-- **Corollary 4.2.12 and Theorem 4.2.10, witness for the missing "up to sign"**: the number
`-(1 + 2 cos(2π/7))` is not Galois conjugate to any real number `e ≥ 1`. In particular it is
not Galois conjugate to any of the ten positive exceptional numbers listed in Theorem 4.2.10. -/
theorem not_isGaloisConjugate_neg_exc3_of_one_le {e : ℝ} (he : 1 ≤ e) :
    ¬ IsGaloisConjugate (-(exc3 : ℂ)) (e : ℂ) := by
  intro h
  have h0 := neg_exc3_cubic_of_mem_rootSet h.mem_rootSet
  have hr : e ^ 3 + 2 * e ^ 2 - e - 1 = 0 := by exact_mod_cast h0
  nlinarith [mul_nonneg (sub_nonneg.mpr he) (sq_nonneg e),
    mul_nonneg (sub_nonneg.mpr he) (zero_le_one.trans he)]

/-- **Corollary 4.2.12 and Theorem 4.2.10, witness for the missing "up to sign"**: the number
`β = -(1 + 2 cos(2π/7))` is a totally real cyclotomic integer with `numRoots β = 3` and
`house β < 76/33` (so also `house β < 4 cos(2π/7)`). -/
theorem neg_exc3_isCyclotomicInt_isTotallyReal_numRoots_house :
    IsCyclotomicInt (-(exc3 : ℂ)) ∧ IsTotallyReal (-(exc3 : ℂ)) ∧
      numRoots (-(exc3 : ℂ)) = 3 ∧ house (-(exc3 : ℂ)) < 76 / 33 := by
  have hci : IsCyclotomicInt (-(exc3 : ℂ)) := isCyclotomicInt_exc3.neg
  have htr : IsTotallyReal (-(exc3 : ℂ)) :=
    isTotallyReal_of_mem_cyclotomic_of_im_zero (n := 420) (neg_mem exc3_mem_CF420) (by simp)
  have hhouse : house (-(exc3 : ℂ)) < 76 / 33 := by
    obtain ⟨z, hz, hzn⟩ := exists_conjugate_norm_eq_house hci.isAlgebraic
    have him : z.im = 0 := htr.conj_im_eq_zero hz
    have hzR : z = (z.re : ℂ) := Complex.ext rfl (by simp [him])
    have h0 := neg_exc3_cubic_of_mem_rootSet hz
    rw [hzR] at h0
    have hr : z.re ^ 3 + 2 * z.re ^ 2 - z.re - 1 = 0 := by exact_mod_cast h0
    rw [← hzn, norm_eq_abs_re_of_im_eq_zero him, abs_lt]
    constructor
    · by_contra hlt
      have hy : 0 ≤ -z.re - 76 / 33 := by linarith [not_lt.mp hlt]
      have hq : 0 ≤ z.re ^ 2 - 10 / 33 * z.re - 329 / 1089 := by nlinarith
      nlinarith [mul_nonneg hy hq]
    · by_contra hlt
      have hy : 0 ≤ z.re - 76 / 33 := by linarith [not_lt.mp hlt]
      nlinarith [mul_nonneg hy (sq_nonneg z.re), mul_nonneg hy hy]
  have hle : numRoots (-(exc3 : ℂ)) ≤ 3 := by
    rw [numRoots_neg isCyclotomicInt_exc3, exc3_eq_one_add_zeta7]
    have hz := isRootOfUnity_zeta_pow 7 (by norm_num) 1
    exact numRoots_le_of_sum ![1, zeta 7 ^ 1, (zeta 7 ^ 1)⁻¹]
      (fun i => by fin_cases i <;> [exact isRootOfUnity_one; exact hz; exact hz.inv])
      (by simp [Fin.sum_univ_three, add_assoc])
  have hge : 3 ≤ numRoots (-(exc3 : ℂ)) := by
    have h1 : ‖(-(exc3 : ℂ))‖ ≤ house (-(exc3 : ℂ)) := self_norm_le_house hci.isAlgebraic
    have h2 := house_le_numRoots hci
    have h3 : ‖(-(exc3 : ℂ))‖ = |exc3| := by rw [norm_neg, Complex.norm_real, Real.norm_eq_abs]
    have h4 : (2 : ℝ) < numRoots (-(exc3 : ℂ)) := by
      linarith [exc3_gt_2246, le_abs_self exc3]
    exact_mod_cast h4
  exact ⟨hci, htr, le_antisymm hle hge, hhouse⟩

private lemma one_le_exc1 : 1 ≤ exc1 := by linarith [exc1_gt_2188]

private lemma one_le_exc2 : 1 ≤ exc2 := by
  rw [exc2_def]; exact Real.one_le_sqrt.mpr (by norm_num)

private lemma one_le_exc3 : 1 ≤ exc3 := by linarith [exc3_gt_2246]

private lemma one_lt_exc4 : 1 < exc4 := by
  rw [exc4_def, lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
  have h2 : Real.sqrt 2 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have h5 : 2 ≤ Real.sqrt 5 := by
    rw [Real.le_sqrt' (by norm_num)]; norm_num
  linarith

/-- **Corollary 4.2.12 as printed is false without "up to sign"**: the printed statement reads
"a real cyclotomic integer `β` with `3 ≤ 𝒩(β) ≤ 5` is conjugate to `(√3 + √7)/2`, `√5`,
`1 + 2 cos(2π/7)` or `(1 + √5)/√2`, or satisfies `house β ≥ 76/33`". The witness is
`β = -(1 + 2 cos(2π/7))`, whose house is about `2.247 < 76/33`. The sharp form, with `±β` in
place of `β`, is `conjFourExceptions_or_le_house`. -/
theorem not_forall_isGaloisConjugate_four_or_le_house :
    ¬ ∀ β : ℂ, IsCyclotomicInt β → IsTotallyReal β → 3 ≤ numRoots β → numRoots β ≤ 5 →
      IsGaloisConjugate β (exc1 : ℂ) ∨ IsGaloisConjugate β (exc2 : ℂ) ∨
        IsGaloisConjugate β (exc3 : ℂ) ∨ IsGaloisConjugate β (exc4 : ℂ) ∨
        (76 / 33 : ℝ) ≤ house β := by
  intro h
  obtain ⟨hci, htr, hnum, hhouse⟩ := neg_exc3_isCyclotomicInt_isTotallyReal_numRoots_house
  rcases h _ hci htr hnum.ge (by omega) with h1 | h1 | h1 | h1 | h1
  · exact not_isGaloisConjugate_neg_exc3_of_one_le one_le_exc1 h1
  · exact not_isGaloisConjugate_neg_exc3_of_one_le one_le_exc2 h1
  · exact not_isGaloisConjugate_neg_exc3_of_one_le one_le_exc3 h1
  · exact not_isGaloisConjugate_neg_exc3_of_one_le one_lt_exc4.le h1
  · linarith

/-- **Theorem 4.2.10 as printed is false without "up to sign"**: the printed statement reads
"a totally real `β` with `𝒩(β) ≤ 5` is a sum of at most two roots of unity, or satisfies
`house β ≥ 4 cos(2π/7)`, or has a conjugate among the ten listed positive numbers". The witness
is `β = -(1 + 2 cos(2π/7))`, with `𝒩(β) = 3` and house about `2.247`. The sharp form, with
`±β` in place of `β`, is `real_numRoots_le_five_classification`. -/
theorem not_forall_numRoots_le_two_or_le_house_or_isGaloisConjugate_ten :
    ¬ ∀ β : ℂ, IsCyclotomicInt β → IsTotallyReal β → numRoots β ≤ 5 →
      numRoots β ≤ 2 ∨ 4 * Real.cos (2 * Real.pi / 7) ≤ house β ∨
        IsGaloisConjugate β (exc1 : ℂ) ∨ IsGaloisConjugate β (exc2 : ℂ) ∨
        IsGaloisConjugate β (exc3 : ℂ) ∨ IsGaloisConjugate β (exc4 : ℂ) ∨
        IsGaloisConjugate β (exc5 : ℂ) ∨ IsGaloisConjugate β (exc6 : ℂ) ∨
        IsGaloisConjugate β (exc7 : ℂ) ∨ IsGaloisConjugate β (exc8 : ℂ) ∨
        IsGaloisConjugate β (exc9 : ℂ) ∨ IsGaloisConjugate β (exc10 : ℂ) := by
  intro h
  obtain ⟨hci, htr, hnum, hhouse⟩ := neg_exc3_isCyclotomicInt_isTotallyReal_numRoots_house
  have key : ∀ e : ℝ, 76 / 33 ≤ e → ¬ IsGaloisConjugate (-(exc3 : ℂ)) (e : ℂ) := fun e he =>
    not_isGaloisConjugate_neg_exc3_of_one_le (by linarith)
  rcases h _ hci htr (by omega) with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1
  · omega
  · linarith [seventy_six_div_thirty_three_lt_four_cos]
  · exact not_isGaloisConjugate_neg_exc3_of_one_le one_le_exc1 h1
  · exact not_isGaloisConjugate_neg_exc3_of_one_le one_le_exc2 h1
  · exact not_isGaloisConjugate_neg_exc3_of_one_le one_le_exc3 h1
  · exact not_isGaloisConjugate_neg_exc3_of_one_le one_lt_exc4.le h1
  · exact key _ seventy_six_div_thirty_three_le_exc5 h1
  · exact key _ seventy_six_div_thirty_three_le_exc6 h1
  · exact key _ seventy_six_div_thirty_three_le_exc7 h1
  · exact key _ seventy_six_div_thirty_three_le_exc8 h1
  · exact key _ seventy_six_div_thirty_three_le_exc9 h1
  · exact key _ seventy_six_div_thirty_three_le_exc10 h1

/-! ### 3. Theorem 4.2.6: the positive conjugate -/

private lemma zeta232_pow_116 : zeta 232 ^ 116 = -1 :=
  (neg_one_eq_zeta_even 116 (by norm_num)).symm

private lemma fourZeta232_eq :
    zeta 232 ^ (116 : ℤ) + zeta 232 ^ (-116 : ℤ) + zeta 232 ^ (1 : ℤ) + zeta 232 ^ (-1 : ℤ) =
      -2 + (zeta 232 ^ 1 + (zeta 232 ^ 1)⁻¹) := by
  have h1 : zeta 232 ^ (116 : ℤ) = -1 := by exact_mod_cast zeta232_pow_116
  have h2 : zeta 232 ^ (-116 : ℤ) = -1 := by rw [zpow_neg, h1]; norm_num
  rw [h1, h2, zpow_one, zpow_neg_one, pow_one]; ring

private lemma isCyclotomicInt_fourZeta232 :
    IsCyclotomicInt (-2 + (zeta 232 ^ 1 + (zeta 232 ^ 1)⁻¹)) := by
  have hz := isRootOfUnity_zeta_pow 232 (by norm_num) 1
  have h2 : IsCyclotomicInt (-2 : ℂ) := by
    have := (IsCyclotomicInt.one.add IsCyclotomicInt.one).neg
    convert this using 1; norm_num
  exact h2.add ((IsCyclotomicInt.of_isRootOfUnity hz).add (IsCyclotomicInt.of_isRootOfUnity hz.inv))

private lemma fourZeta232_mem :
    -2 + (zeta 232 ^ 1 + (zeta 232 ^ 1)⁻¹) ∈ Complex.cyclotomicIntermediateField 232 := by
  have hz : zeta 232 ^ 1 ∈ Complex.cyclotomicIntermediateField 232 :=
    pow_mem zeta_mem_cyclotomicIntermediateField 1
  have h2 : (-2 : ℂ) ∈ Complex.cyclotomicIntermediateField 232 := by
    have := neg_mem (add_mem (one_mem (Complex.cyclotomicIntermediateField 232))
      (one_mem (Complex.cyclotomicIntermediateField 232)))
    convert this using 1; norm_num
  exact add_mem h2 (add_mem hz (inv_mem hz))

/-- Every image of `-2 + ζ₂₃₂ + ζ₂₃₂⁻¹` under a cyclotomic automorphism is `-2 + 2 cos t`. -/
private lemma cyclotomicRingHom_fourZeta232 (u : (ZMod 232)ˣ) :
    Complex.cyclotomicRingHom 232 u (-2 + (zeta 232 ^ 1 + (zeta 232 ^ 1)⁻¹)) =
      ((-2 + 2 * Real.cos (2 * Real.pi * (((u : ZMod 232).val * 1 % 232 : ℕ) : ℝ) /
        ((232 : ℕ) : ℝ)) : ℝ) : ℂ) := by
  rw [map_add, map_add, map_inv₀, cyclotomicRingHom_zeta_pow, map_neg, map_ofNat,
    zeta_pow_add_inv (by norm_num)]
  push_cast; ring

/-- **Theorem 4.2.6, witness for the third alternative**: for `N = 232` and `(a, b) = (116, 1)`
the number `β = ζ^a + ζ^{-a} + ζ^b + ζ^{-b} = -2 + ζ₂₃₂ + ζ₂₃₂⁻¹` satisfies the hypotheses of the
printed theorem (`N > 230`, `N ≠ 330, 390`, `gcd(a, b) = 1`), is not a sum of at most two roots
of unity, is not Galois conjugate to `(1 + √5)/√2` or `√6`, and every Galois conjugate of `β`
is a real number `≤ 0`. So `β` has no positive conjugate at all. -/
theorem fourZeta_232_conjugates_nonpos :
    let β := zeta 232 ^ (116 : ℤ) + zeta 232 ^ (-116 : ℤ) + zeta 232 ^ (1 : ℤ) +
      zeta 232 ^ (-1 : ℤ)
    Int.gcd 116 1 = 1 ∧ 3 ≤ numRoots β ∧
      ¬ IsGaloisConjugate β (((1 : ℂ) + Real.sqrt 5) / Real.sqrt 2) ∧
      ¬ IsGaloisConjugate β (Real.sqrt 6) ∧
      ∀ z ∈ (minpoly ℚ β).rootSet ℂ, z.im = 0 ∧ z.re ≤ 0 := by
  intro β
  have hβ : β = -2 + (zeta 232 ^ 1 + (zeta 232 ^ 1)⁻¹) := fourZeta232_eq
  have hci : IsCyclotomicInt β := hβ ▸ isCyclotomicInt_fourZeta232
  have hconj : ∀ z ∈ (minpoly ℚ β).rootSet ℂ, z.im = 0 ∧ z.re ≤ 0 := by
    intro z hz
    rw [hβ] at hz
    obtain ⟨u, hu⟩ := exists_cyclotomicRingHom_eq_of_mem_rootSet fourZeta232_mem
      isCyclotomicInt_fourZeta232.isAlgebraic hz
    rw [cyclotomicRingHom_fourZeta232] at hu
    rw [← hu]
    refine ⟨Complex.ofReal_im _, ?_⟩
    rw [Complex.ofReal_re]
    linarith [Real.cos_le_one (2 * Real.pi * (((u : ZMod 232).val * 1 % 232 : ℕ) : ℝ) /
      ((232 : ℕ) : ℝ))]
  have hnum : 3 ≤ numRoots β := by
    let u : (ZMod 232)ˣ := ZMod.unitOfCoprime 115 (by decide)
    have hu : (u : ZMod 232).val = 115 := by decide
    have hle : ‖Complex.cyclotomicRingHom 232 u β‖ ≤ house β :=
      norm_le_house hci.isAlgebraic (cyclotomicRingHom_mem_rootSet u hci.isAlgebraic)
    rw [hβ, cyclotomicRingHom_fourZeta232, hu, Complex.norm_real, Real.norm_eq_abs] at hle
    have harg : (2 * Real.pi * (((115 * 1 % 232 : ℕ) : ℕ) : ℝ) / ((232 : ℕ) : ℝ)) =
        Real.pi - Real.pi / 116 := by
      push_cast; ring
    rw [harg, Real.cos_pi_sub] at hle
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    have hcos : (1 / 2 : ℝ) < Real.cos (Real.pi / 116) := by
      nlinarith [Real.one_sub_sq_div_two_le_cos (x := Real.pi / 116), Real.pi_pos]
    have h3 : (3 : ℝ) < house (-2 + (zeta 232 ^ 1 + (zeta 232 ^ 1)⁻¹)) := by
      have := neg_abs_le (-2 + 2 * -Real.cos (Real.pi / 116))
      linarith
    have h4 : (3 : ℝ) < numRoots β := by
      rw [hβ]; exact h3.trans_le (house_le_numRoots isCyclotomicInt_fourZeta232)
    exact_mod_cast h4.le
  refine ⟨by decide, hnum, fun h => ?_, fun h => ?_, hconj⟩
  · have he : (((1 : ℂ) + Real.sqrt 5) / Real.sqrt 2) = ((exc4 : ℝ) : ℂ) := by
      rw [exc4_def]; push_cast; rfl
    rw [he] at h
    have := (hconj _ h.mem_rootSet).right
    rw [Complex.ofReal_re] at this
    linarith [one_lt_exc4]
  · have := (hconj _ h.mem_rootSet).right
    rw [Complex.ofReal_re] at this
    linarith [Real.sqrt_pos.mpr (show (0 : ℝ) < 6 by norm_num)]

/-- **Theorem 4.2.6 as printed is false**: the third alternative of the printed statement asks
for a positive conjugate of `β` larger than `4 cos(2π/7)`. This fails at `N = 232`,
`(a, b) = (116, 1)`, where every conjugate of `β` is `≤ 0`. The sharp form, with `|z|` in place
of `z`, is `fourZeta_classification`; the house bound drawn from it in the paper is unaffected. -/
theorem not_forall_fourZeta_exists_positive_conjugate :
    ¬ ∀ (N : ℕ) (a b : ℤ), 230 < N → N ≠ 330 → N ≠ 390 → Int.gcd a b = 1 →
      let β := zeta N ^ a + zeta N ^ (-a) + zeta N ^ b + zeta N ^ (-b)
      numRoots β ≤ 2 ∨ IsGaloisConjugate β (((1 : ℂ) + Real.sqrt 5) / Real.sqrt 2) ∨
        IsGaloisConjugate β (Real.sqrt 6) ∨
        ∃ z ∈ (minpoly ℚ β).rootSet ℂ, z.im = 0 ∧ 4 * Real.cos (2 * Real.pi / 7) < z.re := by
  intro h
  obtain ⟨-, h3, h4, h6, hconj⟩ := fourZeta_232_conjugates_nonpos
  rcases h 232 116 1 (by norm_num) (by norm_num) (by norm_num) (by decide) with
    h1 | h1 | h1 | ⟨z, hz, -, hpos⟩
  · omega
  · exact h4 h1
  · exact h6 h1
  · linarith [(hconj z hz).right, seventy_six_div_thirty_three_lt_four_cos]

/-! ### 4. Theorem 5.0.13: the exceptional number `(1 + √5)/√2` has `𝒩 = 4` -/

/-- The automorphism `ζ₄₀ ↦ ζ₄₀²¹ = -ζ₄₀` sends `(1 + √5)/√2` to its negative. -/
private lemma cyclotomicRingHom_exc4 :
    Complex.cyclotomicRingHom 40 (ZMod.unitOfCoprime 21 (by decide)) (exc4 : ℂ) =
      -(exc4 : ℂ) := by
  have hu : ((ZMod.unitOfCoprime 21 (by decide) : (ZMod 40)ˣ) : ZMod 40).val = 21 := by decide
  have hm1 : (-1 : ℂ) = zeta 40 ^ 20 := neg_one_eq_zeta_even 20 (by norm_num)
  have h21 : zeta 40 ^ 21 = -zeta 40 ^ 1 := by rw [pow_succ, ← hm1]; ring
  have h29 : zeta 40 ^ 29 = -zeta 40 ^ 9 := by
    rw [show 29 = 20 + 9 from rfl, pow_add, ← hm1]; ring
  rw [exc4_eq_sum_zeta40]
  simp only [map_add, map_inv₀, cyclotomicRingHom_zeta_pow, hu, Nat.reduceMul, Nat.reduceMod,
    h21, h29, inv_neg]
  ring

/-- **Theorem 5.0.13, exceptional number**: `𝒩((1 + √5)/√2) = 4`. The upper bound is the
expression `ζ₄₀ + ζ₄₀⁻¹ + ζ₄₀⁹ + ζ₄₀⁻⁹`; the lower bound uses Lemma 4.1.3, whose two cases with
`𝒩 = 3` are excluded by the conjugate `-(1 + √5)/√2` and by the house of
`ζ₁₂ + ζ₂₀ + ζ₂₀¹⁷`. -/
theorem numRoots_exc4 : numRoots (exc4 : ℂ) = 4 := by
  obtain ⟨hci, htr, hhouse, h3, -, -⟩ := exc4_counterexample_printed_conductor_bound
  have hpos : 1 < exc4 := one_lt_exc4
  have h4 : numRoots (exc4 : ℂ) ≤ 4 := by
    have hz1 := isRootOfUnity_zeta_pow 40 (by norm_num) 1
    have hz9 := isRootOfUnity_zeta_pow 40 (by norm_num) 9
    exact numRoots_le_of_sum ![zeta 40 ^ 1, (zeta 40 ^ 1)⁻¹, zeta 40 ^ 9, (zeta 40 ^ 9)⁻¹]
      (fun i => by fin_cases i <;> [exact hz1; exact hz1.inv; exact hz9; exact hz9.inv])
      (by rw [exc4_eq_sum_zeta40]; simp [Fin.sum_univ_four])
  by_contra hne
  have hnum : numRoots (exc4 : ℂ) = 3 := by omega
  have hne0 : (exc4 : ℂ) ≠ 0 := by
    exact_mod_cast (zero_lt_one.trans hpos).ne'
  have hcases := real_numRoots_le_five_cases hci hne0 (Complex.ofReal_im _) (by omega)
  rw [realFiveRootCases_iff] at hcases
  -- The conjugate `-exc4 - 1` of `exc4 - 1` has modulus larger than `2`.
  have hbig : ∀ ω : ℂ, IsRootOfUnity ω → (exc4 : ℂ) - 1 ≠ ω + ω⁻¹ := by
    intro ω hω heq
    have hs : IsCyclotomicInt ((exc4 : ℂ) - 1) := hci.sub IsCyclotomicInt.one
    have hmem := cyclotomicRingHom_mem_rootSet (n := 40) (ZMod.unitOfCoprime 21 (by decide))
      hs.isAlgebraic
    rw [map_sub, map_one, cyclotomicRingHom_exc4] at hmem
    have h1 := norm_le_house hs.isAlgebraic hmem
    have h2 := house_le_numRoots hs
    have h3 : (numRoots ((exc4 : ℂ) - 1) : ℝ) ≤ 2 := by
      rw [heq]; exact_mod_cast numRoots_add_inv_le_two hω
    have h4 : ‖(-(exc4 : ℂ) - 1)‖ = exc4 + 1 := by
      have : (-(exc4 : ℂ) - 1) = ((-(exc4 + 1) : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (by linarith)]
    linarith
  rcases hcases with h | h | h | h | h | h | h | h
  · omega
  · omega
  · obtain ⟨-, ω, hω, hform | hform⟩ := h
    · exact hbig ω hω (by rw [hform]; ring)
    · have hsum : ω + ω⁻¹ = ((-(exc4 + 1) : ℝ) : ℂ) := by
        push_cast; linear_combination hform
      have hnorm : ‖ω + ω⁻¹‖ ≤ 2 := by
        calc ‖ω + ω⁻¹‖ ≤ ‖ω‖ + ‖ω⁻¹‖ := norm_add_le _ _
          _ = 2 := by rw [hω.norm_eq_one, hω.inv.norm_eq_one]; norm_num
      rw [hsum, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (by linarith)] at hnorm
      linarith
  · omega
  · omega
  · obtain ⟨-, hconj⟩ := h
    have h1 := house_eq_of_isGaloisConjugate hconj
    rw [eta3_eq_exc7] at h1
    have h2 : ‖((exc7 : ℝ) : ℂ)‖ ≤ house ((exc7 : ℝ) : ℂ) :=
      self_norm_le_house (eta3_eq_exc7 ▸ hconj.isAlgebraic_right)
    rw [Complex.norm_real, Real.norm_eq_abs] at h2
    linarith [seventy_six_div_thirty_three_le_exc7, le_abs_self exc7]
  · omega
  · omega

/-! ### 5. Lemma 4.1.3 item (8): the two orbits from the ten-term vanishing sum -/

private lemma gamma10a1_eq_zeta420 :
    gamma10a1 = zeta 420 ^ 165 + zeta 420 ^ 225 + zeta 420 ^ 285 + zeta 420 ^ 399 +
      zeta 420 ^ 63 := by
  rw [gamma10a1_def]
  have hz4 : zeta 4 = zeta 420 ^ 105 :=
    zeta_eq_zeta_mul_pow (d := 4) (k := 105) (by norm_num) (by norm_num)
  have hz7 : zeta 7 = zeta 420 ^ 60 :=
    zeta_eq_zeta_mul_pow (d := 7) (k := 60) (by norm_num) (by norm_num)
  have hz5 : zeta 5 = zeta 420 ^ 84 :=
    zeta_eq_zeta_mul_pow (d := 5) (k := 84) (by norm_num) (by norm_num)
  have hm1 : (-1 : ℂ) = zeta 420 ^ 210 := neg_one_eq_zeta_even 210 (by norm_num)
  calc zeta 4 * (zeta 7 + zeta 7 ^ 2 + zeta 7 ^ 3 - zeta 5 - zeta 5 ^ 2)
      = zeta 4 * zeta 7 + zeta 4 * zeta 7 ^ 2 + zeta 4 * zeta 7 ^ 3 +
        (zeta 4 * (-1) * zeta 5) + (zeta 4 * (-1) * zeta 5 ^ 2) := by ring
    _ = _ := by simp only [hz4, hz7, hz5, hm1, ← pow_mul, zeta_mul_zeta_pow]

private lemma gamma10a2_eq_zeta420 :
    gamma10a2 = zeta 420 ^ 165 + zeta 420 ^ 225 + zeta 420 ^ 345 + zeta 420 ^ 399 +
      zeta 420 ^ 63 := by
  rw [gamma10a2_def]
  have hz4 : zeta 4 = zeta 420 ^ 105 :=
    zeta_eq_zeta_mul_pow (d := 4) (k := 105) (by norm_num) (by norm_num)
  have hz7 : zeta 7 = zeta 420 ^ 60 :=
    zeta_eq_zeta_mul_pow (d := 7) (k := 60) (by norm_num) (by norm_num)
  have hz5 : zeta 5 = zeta 420 ^ 84 :=
    zeta_eq_zeta_mul_pow (d := 5) (k := 84) (by norm_num) (by norm_num)
  have hm1 : (-1 : ℂ) = zeta 420 ^ 210 := neg_one_eq_zeta_even 210 (by norm_num)
  calc zeta 4 * (zeta 7 + zeta 7 ^ 2 + zeta 7 ^ 4 - zeta 5 - zeta 5 ^ 2)
      = zeta 4 * zeta 7 + zeta 4 * zeta 7 ^ 2 + zeta 4 * zeta 7 ^ 4 +
        (zeta 4 * (-1) * zeta 5) + (zeta 4 * (-1) * zeta 5 ^ 2) := by ring
    _ = _ := by simp only [hz4, hz7, hz5, hm1, ← pow_mul, zeta_mul_zeta_pow]

private lemma re_zeta420_pow_of_eq (k : ℕ) {x : ℝ} (h : 2 * Real.pi * (k : ℝ) / 420 = x) :
    (zeta 420 ^ k).re = Real.cos x := by
  rw [re_zeta_pow (by norm_num : 0 < 420) k, ← h, Nat.cast_ofNat]

private lemma re_zeta420_pow_165 : (zeta 420 ^ 165).re = -Real.cos (3 * Real.pi / 14) := by
  rw [re_zeta420_pow_of_eq 165 (x := Real.pi - 3 * Real.pi / 14) (by push_cast; ring),
    Real.cos_pi_sub]

private lemma re_zeta420_pow_225 : (zeta 420 ^ 225).re = -Real.cos (Real.pi / 14) := by
  rw [re_zeta420_pow_of_eq 225 (x := Real.pi / 14 + Real.pi) (by push_cast; ring),
    Real.cos_add_pi]

private lemma re_zeta420_pow_285 : (zeta 420 ^ 285).re = -Real.cos (5 * Real.pi / 14) := by
  rw [re_zeta420_pow_of_eq 285 (x := 5 * Real.pi / 14 + Real.pi) (by push_cast; ring),
    Real.cos_add_pi]

private lemma re_zeta420_pow_345 : (zeta 420 ^ 345).re = Real.cos (5 * Real.pi / 14) := by
  rw [re_zeta420_pow_of_eq 345 (x := 2 * Real.pi - 5 * Real.pi / 14) (by push_cast; ring),
    Real.cos_two_pi_sub]

private lemma re_zeta420_pow_45 : (zeta 420 ^ 45).re = Real.cos (3 * Real.pi / 14) :=
  re_zeta420_pow_of_eq 45 (by push_cast; ring)

private lemma re_zeta420_pow_405 : (zeta 420 ^ 405).re = Real.cos (Real.pi / 14) := by
  rw [re_zeta420_pow_of_eq 405 (x := 2 * Real.pi - Real.pi / 14) (by push_cast; ring),
    Real.cos_two_pi_sub]

private lemma re_zeta420_pow_399 : (zeta 420 ^ 399).re = Real.cos (Real.pi / 10) := by
  rw [re_zeta420_pow_of_eq 399 (x := 2 * Real.pi - Real.pi / 10) (by push_cast; ring),
    Real.cos_two_pi_sub]

private lemma re_zeta420_pow_63 : (zeta 420 ^ 63).re = Real.cos (3 * Real.pi / 10) :=
  re_zeta420_pow_of_eq 63 (by push_cast; ring)

private lemma re_zeta420_pow_231 : (zeta 420 ^ 231).re = -Real.cos (Real.pi / 10) := by
  rw [re_zeta420_pow_of_eq 231 (x := Real.pi / 10 + Real.pi) (by push_cast; ring),
    Real.cos_add_pi]

private lemma re_zeta420_pow_147 : (zeta 420 ^ 147).re = -Real.cos (3 * Real.pi / 10) := by
  rw [re_zeta420_pow_of_eq 147 (x := Real.pi - 3 * Real.pi / 10) (by push_cast; ring),
    Real.cos_pi_sub]

/-- Numerical bounds for the five cosines appearing in the conjugates of `gamma10a1` and
`gamma10a2`. -/
private lemma cos_bounds_gamma10a :
    7 / 10 < Real.cos (3 * Real.pi / 14) ∧ 9 / 10 < Real.cos (Real.pi / 14) ∧
      0 < Real.cos (5 * Real.pi / 14) ∧ 9 / 10 < Real.cos (Real.pi / 10) ∧
      1 / 2 < Real.cos (3 * Real.pi / 10) := by
  have hcos_lb : ∀ x : ℝ, 1 - x ^ 2 / 2 ≤ Real.cos x := fun x => Real.one_sub_sq_div_two_le_cos
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  refine ⟨?_, ?_, Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩, ?_, ?_⟩
  · nlinarith [hcos_lb (3 * Real.pi / 14)]
  · nlinarith [hcos_lb (Real.pi / 14)]
  · nlinarith [hcos_lb (Real.pi / 10)]
  · nlinarith [hcos_lb (3 * Real.pi / 10)]

private lemma cyclotomicRingHom_420_sum_five (u : (ZMod 420)ˣ) {v : ℕ}
    (hv : (u : ZMod 420).val = v) (a b c d e : ℕ) :
    Complex.cyclotomicRingHom 420 u
        (zeta 420 ^ a + zeta 420 ^ b + zeta 420 ^ c + zeta 420 ^ d + zeta 420 ^ e) =
      zeta 420 ^ (v * a % 420) + zeta 420 ^ (v * b % 420) + zeta 420 ^ (v * c % 420) +
        zeta 420 ^ (v * d % 420) + zeta 420 ^ (v * e % 420) := by
  simp only [map_add, cyclotomicRingHom_zeta_pow, hv]

private lemma val_unitOfCoprime_169 :
    ((ZMod.unitOfCoprime 169 (by decide) : (ZMod 420)ˣ) : ZMod 420).val = 169 := by decide

private lemma val_unitOfCoprime_181 :
    ((ZMod.unitOfCoprime 181 (by decide) : (ZMod 420)ˣ) : ZMod 420).val = 181 := by decide

private lemma val_unitOfCoprime_211 :
    ((ZMod.unitOfCoprime 211 (by decide) : (ZMod 420)ˣ) : ZMod 420).val = 211 := by decide

/-- `gamma10a1 ∉ ℚ(ζ₈₄)`: the automorphism `ζ₄₂₀ ↦ ζ₄₂₀¹⁶⁹` fixes `ℚ(ζ₈₄)` and moves it. -/
private lemma gamma10a1_not_mem_84 : gamma10a1 ∉ Complex.cyclotomicIntermediateField 84 := by
  intro hmem
  have hfix := cyclotomicRingHom_eq_self_of_mod_one (M := 84) (N := 420) (by norm_num)
    (ZMod.unitOfCoprime 169 (by decide)) (by rw [val_unitOfCoprime_169]; decide) hmem
  rw [gamma10a1_eq_zeta420, cyclotomicRingHom_420_sum_five _ val_unitOfCoprime_169] at hfix
  have hre := congrArg Complex.re hfix
  simp only [Nat.reduceMul, Nat.reduceMod, Complex.add_re, re_zeta420_pow_165,
    re_zeta420_pow_225, re_zeta420_pow_285, re_zeta420_pow_399, re_zeta420_pow_63,
    re_zeta420_pow_231, re_zeta420_pow_147] at hre
  obtain ⟨-, -, -, hd, he⟩ := cos_bounds_gamma10a
  linarith

/-- `gamma10a2 ∉ ℚ(ζ₈₄)`: the automorphism `ζ₄₂₀ ↦ ζ₄₂₀¹⁶⁹` fixes `ℚ(ζ₈₄)` and moves it. -/
private lemma gamma10a2_not_mem_84 : gamma10a2 ∉ Complex.cyclotomicIntermediateField 84 := by
  intro hmem
  have hfix := cyclotomicRingHom_eq_self_of_mod_one (M := 84) (N := 420) (by norm_num)
    (ZMod.unitOfCoprime 169 (by decide)) (by rw [val_unitOfCoprime_169]; decide) hmem
  rw [gamma10a2_eq_zeta420, cyclotomicRingHom_420_sum_five _ val_unitOfCoprime_169] at hfix
  have hre := congrArg Complex.re hfix
  simp only [Nat.reduceMul, Nat.reduceMod, Complex.add_re, re_zeta420_pow_165,
    re_zeta420_pow_225, re_zeta420_pow_345, re_zeta420_pow_399, re_zeta420_pow_63,
    re_zeta420_pow_231, re_zeta420_pow_147] at hre
  obtain ⟨-, -, -, hd, he⟩ := cos_bounds_gamma10a
  linarith

/-- The real part of the image of `gamma10a1` under `ζ₄₂₀ ↦ ζ₄₂₀¹⁸¹`, about `3.7295`. -/
private lemma re_cyclotomicRingHom_181_gamma10a1 :
    (Complex.cyclotomicRingHom 420 (ZMod.unitOfCoprime 181 (by decide)) gamma10a1).re =
      Real.cos (3 * Real.pi / 14) + Real.cos (Real.pi / 14) + Real.cos (5 * Real.pi / 14) +
        Real.cos (Real.pi / 10) + Real.cos (3 * Real.pi / 10) := by
  rw [gamma10a1_eq_zeta420, cyclotomicRingHom_420_sum_five _ val_unitOfCoprime_181]
  simp only [Nat.reduceMul, Nat.reduceMod, Complex.add_re, re_zeta420_pow_45,
    re_zeta420_pow_405, re_zeta420_pow_345, re_zeta420_pow_399, re_zeta420_pow_63]

/-- The real part of the image of `gamma10a2` under `ζ₄₂₀ ↦ ζ₄₂₀¹⁸¹`, about `2.8617`. -/
private lemma re_cyclotomicRingHom_181_gamma10a2 :
    (Complex.cyclotomicRingHom 420 (ZMod.unitOfCoprime 181 (by decide)) gamma10a2).re =
      Real.cos (3 * Real.pi / 14) + Real.cos (Real.pi / 14) + -Real.cos (5 * Real.pi / 14) +
        Real.cos (Real.pi / 10) + Real.cos (3 * Real.pi / 10) := by
  rw [gamma10a2_eq_zeta420, cyclotomicRingHom_420_sum_five _ val_unitOfCoprime_181]
  simp only [Nat.reduceMul, Nat.reduceMod, Complex.add_re, re_zeta420_pow_45,
    re_zeta420_pow_405, re_zeta420_pow_285, re_zeta420_pow_399, re_zeta420_pow_63]

/-- `gamma10a1 ∉ ℚ(ζ₆₀)`: the automorphism `ζ₄₂₀ ↦ ζ₄₂₀¹⁸¹` fixes `ℚ(ζ₆₀)` and moves it. -/
private lemma gamma10a1_not_mem_60 : gamma10a1 ∉ Complex.cyclotomicIntermediateField 60 := by
  intro hmem
  have hfix := cyclotomicRingHom_eq_self_of_mod_one (M := 60) (N := 420) (by norm_num)
    (ZMod.unitOfCoprime 181 (by decide)) (by rw [val_unitOfCoprime_181]; decide) hmem
  have hre := congrArg Complex.re hfix
  rw [re_cyclotomicRingHom_181_gamma10a1, gamma10a1_eq_zeta420] at hre
  simp only [Complex.add_re, re_zeta420_pow_165, re_zeta420_pow_225, re_zeta420_pow_285,
    re_zeta420_pow_399, re_zeta420_pow_63] at hre
  obtain ⟨ha, hb, hc, -, -⟩ := cos_bounds_gamma10a
  linarith

/-- `gamma10a2 ∉ ℚ(ζ₆₀)`: the automorphism `ζ₄₂₀ ↦ ζ₄₂₀¹⁸¹` fixes `ℚ(ζ₆₀)` and moves it. -/
private lemma gamma10a2_not_mem_60 : gamma10a2 ∉ Complex.cyclotomicIntermediateField 60 := by
  intro hmem
  have hfix := cyclotomicRingHom_eq_self_of_mod_one (M := 60) (N := 420) (by norm_num)
    (ZMod.unitOfCoprime 181 (by decide)) (by rw [val_unitOfCoprime_181]; decide) hmem
  have hre := congrArg Complex.re hfix
  rw [re_cyclotomicRingHom_181_gamma10a2, gamma10a2_eq_zeta420] at hre
  simp only [Complex.add_re, re_zeta420_pow_165, re_zeta420_pow_225, re_zeta420_pow_345,
    re_zeta420_pow_399, re_zeta420_pow_63] at hre
  obtain ⟨ha, hb, -, -, -⟩ := cos_bounds_gamma10a
  linarith [Real.cos_le_one (5 * Real.pi / 14)]

private lemma zeta420_pow_add_210 (k : ℕ) : zeta 420 ^ (k + 210) = -zeta 420 ^ k := by
  rw [pow_add, ← neg_one_eq_zeta_even 210 (by norm_num)]; ring

/-- The automorphism `ζ₄₂₀ ↦ ζ₄₂₀²¹¹` (which sends `ζ₄ ↦ -ζ₄` and fixes `ζ₇`, `ζ₅`) sends
`gamma10a1` to `-gamma10a1`. -/
private lemma cyclotomicRingHom_211_gamma10a1 :
    Complex.cyclotomicRingHom 420 (ZMod.unitOfCoprime 211 (by decide)) gamma10a1 =
      -gamma10a1 := by
  rw [gamma10a1_eq_zeta420, cyclotomicRingHom_420_sum_five _ val_unitOfCoprime_211]
  simp only [Nat.reduceMul, Nat.reduceMod]
  rw [(zeta420_pow_add_210 165 : zeta 420 ^ 375 = _),
    (zeta420_pow_add_210 15 : zeta 420 ^ 225 = _),
    (zeta420_pow_add_210 75 : zeta 420 ^ 285 = _),
    (zeta420_pow_add_210 189 : zeta 420 ^ 399 = _),
    (zeta420_pow_add_210 63 : zeta 420 ^ 273 = _)]
  ring

/-- The automorphism `ζ₄₂₀ ↦ ζ₄₂₀²¹¹` sends `gamma10a2` to `-gamma10a2`. -/
private lemma cyclotomicRingHom_211_gamma10a2 :
    Complex.cyclotomicRingHom 420 (ZMod.unitOfCoprime 211 (by decide)) gamma10a2 =
      -gamma10a2 := by
  rw [gamma10a2_eq_zeta420, cyclotomicRingHom_420_sum_five _ val_unitOfCoprime_211]
  simp only [Nat.reduceMul, Nat.reduceMod]
  rw [(zeta420_pow_add_210 165 : zeta 420 ^ 375 = _),
    (zeta420_pow_add_210 15 : zeta 420 ^ 225 = _),
    (zeta420_pow_add_210 135 : zeta 420 ^ 345 = _),
    (zeta420_pow_add_210 189 : zeta 420 ^ 399 = _),
    (zeta420_pow_add_210 63 : zeta 420 ^ 273 = _)]
  ring

/-- If some cyclotomic automorphism sends `γ` to `-γ`, the set of conjugates of `γ` is
symmetric under `z ↦ -z`. -/
private lemma neg_mem_rootSet_minpoly_of_cyclotomicRingHom_eq_neg {n : ℕ} [NeZero n]
    (u : (ZMod n)ˣ) {γ z : ℂ} (hγ : IsAlgebraic ℚ γ)
    (hu : Complex.cyclotomicRingHom n u γ = -γ) (hz : z ∈ (minpoly ℚ γ).rootSet ℂ) :
    -z ∈ (minpoly ℚ γ).rootSet ℂ := by
  have hconj := isGaloisConjugate_cyclotomicRingHom u hγ
  rw [hu] at hconj
  have hmin := (isGaloisConjugate_iff.mp hconj).right
  have hP : aeval γ (-X : ℚ[X]) = -γ := by simp
  have hm := aeval_mem_rootSet_minpoly_aeval (-X : ℚ[X]) (by rw [hP]; exact hγ.neg) hz
  rw [hP, ← hmin] at hm
  simpa using hm

/-- If `γ` has conjugates `z` and `-z` with `k < 1 + Re z`, then `γ` is not of the form
`±(1 + s)` with `s` a sum of at most `k` roots of unity. -/
private lemma ne_one_add_of_conjugates {γ z : ℂ} {k : ℕ}
    (hz : z ∈ (minpoly ℚ γ).rootSet ℂ) (hnz : -z ∈ (minpoly ℚ γ).rootSet ℂ)
    (hre : (k : ℝ) < 1 + z.re) {s : ℂ} (hs : IsCyclotomicInt s) (hnum : numRoots s ≤ k) :
    γ ≠ 1 + s ∧ γ ≠ -(1 + s) := by
  have hhouse : house s ≤ k := (house_le_numRoots hs).trans (by exact_mod_cast hnum)
  have hre' : (-z - 1).re = -(1 + z.re) := by
    rw [Complex.sub_re, Complex.neg_re, Complex.one_re]; ring
  have hnorm : (k : ℝ) < ‖-z - 1‖ := by
    have h1 := Complex.abs_re_le_norm (-z - 1)
    rw [hre', abs_neg] at h1
    linarith [le_abs_self (1 + z.re)]
  constructor
  · intro h
    have hP : aeval γ (X - C 1 : ℚ[X]) = s := by
      simp only [map_sub, aeval_X, map_one]; rw [h]; ring
    have hm := aeval_mem_rootSet_minpoly_aeval (X - C 1 : ℚ[X])
      (by rw [hP]; exact hs.isAlgebraic) hnz
    rw [hP] at hm
    have hw : aeval (-z) (X - C 1 : ℚ[X]) = -z - 1 := by simp
    rw [hw] at hm
    linarith [norm_le_house hs.isAlgebraic hm]
  · intro h
    have hP : aeval γ (-X - C 1 : ℚ[X]) = s := by
      simp only [map_sub, map_neg, aeval_X, map_one]; rw [h]; ring
    have hm := aeval_mem_rootSet_minpoly_aeval (-X - C 1 : ℚ[X])
      (by rw [hP]; exact hs.isAlgebraic) hz
    rw [hP] at hm
    have hw : aeval z (-X - C 1 : ℚ[X]) = -z - 1 := by simp
    rw [hw] at hm
    linarith [norm_le_house hs.isAlgebraic hm]

private lemma eta3_mem_60 : eta3 ∈ Complex.cyclotomicIntermediateField 60 := by
  have h12 : zeta 12 ∈ Complex.cyclotomicIntermediateField 60 :=
    Complex.mem_cyclotomicIntermediateField_of_pow_eq_one (by
      rw [show 60 = 12 * 5 from rfl, pow_mul, zeta_pow_self, one_pow])
  have h20 : zeta 20 ∈ Complex.cyclotomicIntermediateField 60 :=
    Complex.mem_cyclotomicIntermediateField_of_pow_eq_one (by
      rw [show 60 = 20 * 3 from rfl, pow_mul, zeta_pow_self, one_pow])
  rw [eta3_def]
  exact add_mem (add_mem h12 h20) (pow_mem h20 17)

private lemma zeta84_zpow_mem (k : ℤ) :
    zeta 84 ^ k ∈ Complex.cyclotomicIntermediateField 84 :=
  zpow_mem zeta_mem_cyclotomicIntermediateField k

private lemma gamma7a_mem_84 : gamma7a ∈ Complex.cyclotomicIntermediateField 84 := by
  rw [gamma7a_def]
  exact add_mem (add_mem (add_mem (zeta84_zpow_mem _) (zeta84_zpow_mem _)) (zeta84_zpow_mem _))
    (zeta84_zpow_mem _)

private lemma gamma7b_mem_84 : gamma7b ∈ Complex.cyclotomicIntermediateField 84 := by
  rw [gamma7b_def]
  exact add_mem (add_mem (add_mem (zeta84_zpow_mem _) (zeta84_zpow_mem _)) (zeta84_zpow_mem _))
    (zeta84_zpow_mem _)

private lemma gamma8d_mem_84 : gamma8d ∈ Complex.cyclotomicIntermediateField 84 := by
  rw [gamma8d_def]
  exact add_mem (add_mem (add_mem (add_mem (zeta84_zpow_mem _) (zeta84_zpow_mem _))
    zeta_mem_cyclotomicIntermediateField) (zeta84_zpow_mem _)) (zeta84_zpow_mem _)

private lemma gamma8e_mem_84 : gamma8e ∈ Complex.cyclotomicIntermediateField 84 := by
  rw [gamma8e_def]
  exact add_mem (add_mem (add_mem (add_mem (zeta84_zpow_mem _) (zeta84_zpow_mem _))
    (zeta84_zpow_mem _)) (zeta84_zpow_mem _)) (zeta84_zpow_mem _)

/-- A number outside `ℚ(ζ₈₄)` and `ℚ(ζ₆₀)` is not Galois conjugate, up to sign, to any of the
sporadic numbers printed in items (6), (7) and (8b) to (8e) of Lemma 4.1.3. -/
private lemma not_isGaloisConjugate_printed_sporadic {γ : ℂ}
    (h84 : γ ∉ Complex.cyclotomicIntermediateField 84)
    (h60 : γ ∉ Complex.cyclotomicIntermediateField 60) :
    ∀ x ∈ ({eta3, gamma7a, gamma7b, 1 + eta3, 1 + gamma7a, 1 + gamma7b, gamma8d,
        gamma8e} : Set ℂ), ¬ IsGaloisConjugate γ x ∧ ¬ IsGaloisConjugate (-γ) x := by
  have key : ∀ (N : ℕ) [NeZero N], γ ∉ Complex.cyclotomicIntermediateField N →
      ∀ x ∈ Complex.cyclotomicIntermediateField N,
        ¬ IsGaloisConjugate γ x ∧ ¬ IsGaloisConjugate (-γ) x := fun N _ hN x hx =>
    ⟨fun h => hN (mem_cyclotomic_of_isGaloisConjugate h hx), fun h => hN (by
      simpa using neg_mem (mem_cyclotomic_of_isGaloisConjugate h hx))⟩
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact key 60 h60 _ eta3_mem_60
  · exact key 84 h84 _ gamma7a_mem_84
  · exact key 84 h84 _ gamma7b_mem_84
  · exact key 60 h60 _ (add_mem (one_mem _) eta3_mem_60)
  · exact key 84 h84 _ (add_mem (one_mem _) gamma7a_mem_84)
  · exact key 84 h84 _ (add_mem (one_mem _) gamma7b_mem_84)
  · exact key 84 h84 _ gamma8d_mem_84
  · exact key 84 h84 _ gamma8e_mem_84

/-- **Lemma 4.1.3 item (8), first omitted orbit (partial witness)**: the number
`gamma10a1 = ζ₄ (ζ₇ + ζ₇² + ζ₇³ - ζ₅ - ζ₅²)`, which the paper's own proof of Lemma 4.1.3 derives
from the ten-term vanishing sum, is a nonzero real cyclotomic integer with
`4 ≤ 𝒩(gamma10a1) ≤ 5`. It is not Galois conjugate, up to sign, to any of the sporadic numbers
printed in items (6), (7a) to (7c) and (8b) to (8e), and it is not of the form `±(1 + s)` with
`s` a sum of at most four roots of unity. Together with `4 ≤ 𝒩` this excludes the printed items
(1), (2), (3), (5), (6), (7) and (8b) to (8e). The two remaining printed families, item (4)
(`ζ^a + ζ^{-a} + ζ^b + ζ^{-b}`) and item (8a) (`ζ₁₂ + ζ₂₀ + ζ₂₀¹⁷ + ζ^a + ζ^{-a}`), are not
excluded by this theorem. -/
theorem gamma10a1_not_printed_sporadic :
    IsCyclotomicInt gamma10a1 ∧ gamma10a1.im = 0 ∧ gamma10a1 ≠ 0 ∧
      4 ≤ numRoots gamma10a1 ∧ numRoots gamma10a1 ≤ 5 ∧
      (∀ x ∈ ({eta3, gamma7a, gamma7b, 1 + eta3, 1 + gamma7a, 1 + gamma7b, gamma8d,
        gamma8e} : Set ℂ), ¬ IsGaloisConjugate gamma10a1 x ∧
          ¬ IsGaloisConjugate (-gamma10a1) x) ∧
      ∀ s : ℂ, IsCyclotomicInt s → numRoots s ≤ 4 →
        gamma10a1 ≠ 1 + s ∧ gamma10a1 ≠ -(1 + s) := by
  obtain ⟨hci, him, hle, -⟩ := gamma10a1_real_and_house_gt
  obtain ⟨ha, hb, hc, hd, he⟩ := cos_bounds_gamma10a
  have hz := cyclotomicRingHom_mem_rootSet (n := 420) (ZMod.unitOfCoprime 181 (by decide))
    hci.isAlgebraic
  have hnz := neg_mem_rootSet_minpoly_of_cyclotomicRingHom_eq_neg _ hci.isAlgebraic
    cyclotomicRingHom_211_gamma10a1 hz
  have hre : (3 : ℝ) < (Complex.cyclotomicRingHom 420 (ZMod.unitOfCoprime 181 (by decide))
      gamma10a1).re := by
    rw [re_cyclotomicRingHom_181_gamma10a1]; linarith
  have hge : 4 ≤ numRoots gamma10a1 := by
    have h1 := norm_le_house hci.isAlgebraic hz
    have h2 := house_le_numRoots hci
    have h3 : (3 : ℝ) < numRoots gamma10a1 := by
      linarith [Complex.re_le_norm (Complex.cyclotomicRingHom 420
        (ZMod.unitOfCoprime 181 (by decide)) gamma10a1)]
    exact_mod_cast h3
  refine ⟨hci, him, fun h0 => ?_, hge, hle,
    not_isGaloisConjugate_printed_sporadic gamma10a1_not_mem_84 gamma10a1_not_mem_60,
    fun s hs hnum => ne_one_add_of_conjugates (k := 4) hz hnz (by push_cast; linarith) hs hnum⟩
  rw [h0, numRoots_zero] at hge
  omega

/-- **Lemma 4.1.3 item (8), second omitted orbit (partial witness)**: the number
`gamma10a2 = ζ₄ (ζ₇ + ζ₇² + ζ₇⁴ - ζ₅ - ζ₅²)`, which the paper's own proof of Lemma 4.1.3 derives
from the ten-term vanishing sum, is a nonzero real cyclotomic integer with
`3 ≤ 𝒩(gamma10a2) ≤ 5`. It is not Galois conjugate, up to sign, to any of the sporadic numbers
printed in items (6), (7a) to (7c) and (8b) to (8e), and it is not of the form `±(1 + s)` with
`s` a sum of at most two roots of unity. Together with `3 ≤ 𝒩` this excludes the printed items
(1), (2), (3), (6), (7) and (8b) to (8e). The three remaining printed families, item (4)
(`ζ^a + ζ^{-a} + ζ^b + ζ^{-b}`), item (5) (`ζ^a + ζ^{-a} + ζ^b + ζ^{-b} + 1`) and item (8a)
(`ζ₁₂ + ζ₂₀ + ζ₂₀¹⁷ + ζ^a + ζ^{-a}`), are not excluded by this theorem. -/
theorem gamma10a2_not_printed_sporadic :
    IsCyclotomicInt gamma10a2 ∧ gamma10a2.im = 0 ∧ gamma10a2 ≠ 0 ∧
      3 ≤ numRoots gamma10a2 ∧ numRoots gamma10a2 ≤ 5 ∧
      (∀ x ∈ ({eta3, gamma7a, gamma7b, 1 + eta3, 1 + gamma7a, 1 + gamma7b, gamma8d,
        gamma8e} : Set ℂ), ¬ IsGaloisConjugate gamma10a2 x ∧
          ¬ IsGaloisConjugate (-gamma10a2) x) ∧
      ∀ s : ℂ, IsCyclotomicInt s → numRoots s ≤ 2 →
        gamma10a2 ≠ 1 + s ∧ gamma10a2 ≠ -(1 + s) := by
  obtain ⟨hci, him, hle, -⟩ := gamma10a2_real_and_house_gt
  obtain ⟨ha, hb, hc, hd, he⟩ := cos_bounds_gamma10a
  have hc1 := Real.cos_le_one (5 * Real.pi / 14)
  have hz := cyclotomicRingHom_mem_rootSet (n := 420) (ZMod.unitOfCoprime 181 (by decide))
    hci.isAlgebraic
  have hnz := neg_mem_rootSet_minpoly_of_cyclotomicRingHom_eq_neg _ hci.isAlgebraic
    cyclotomicRingHom_211_gamma10a2 hz
  have hre : (2 : ℝ) < (Complex.cyclotomicRingHom 420 (ZMod.unitOfCoprime 181 (by decide))
      gamma10a2).re := by
    rw [re_cyclotomicRingHom_181_gamma10a2]; linarith
  have hge : 3 ≤ numRoots gamma10a2 := by
    have h1 := norm_le_house hci.isAlgebraic hz
    have h2 := house_le_numRoots hci
    have h3 : (2 : ℝ) < numRoots gamma10a2 := by
      linarith [Complex.re_le_norm (Complex.cyclotomicRingHom 420
        (ZMod.unitOfCoprime 181 (by decide)) gamma10a2)]
    exact_mod_cast h3
  refine ⟨hci, him, fun h0 => ?_, hge, hle,
    not_isGaloisConjugate_printed_sporadic gamma10a2_not_mem_84 gamma10a2_not_mem_60,
    fun s hs hnum => ne_one_add_of_conjugates (k := 2) hz hnz (by push_cast; linarith) hs hnum⟩
  rw [h0, numRoots_zero] at hge
  omega

/-! ### 6. Section 11: the fixed eigenvalue `3` of `K₅` glued to `K₅` -/

/-- The polynomial `X² - 3X + 1` vanishes at `(3 ± √5)/2`. -/
private lemma aeval_sq_sub_three_mul_add_one {x : ℝ} (hx : x ^ 2 - 3 * x + 1 = 0) :
    aeval (x : ℂ) (X ^ 2 - C 3 * X + C 1 : ℚ[X]) = 0 := by
  have hc : ((x : ℝ) : ℂ) ^ 2 - 3 * (x : ℂ) + 1 = 0 := by exact_mod_cast hx
  simpa using hc

private lemma natDegree_sq_sub_three_mul_add_one :
    (X ^ 2 - C 3 * X + C 1 : ℚ[X]).natDegree = 2 := by compute_degree!

private lemma monic_sq_sub_three_mul_add_one : (X ^ 2 - C 3 * X + C 1 : ℚ[X]).Monic := by
  monicity!

/-- **Section 11 sharpness witness, degree**: `ρ = (3 + √5)/2`, the root of `t + 1/t = 3`, has
minimal polynomial `X² - 3X + 1` over `ℚ`. -/
theorem minpoly_three_add_sqrt_five_div_two :
    minpoly ℚ (((3 + Real.sqrt 5) / 2 : ℝ) : ℂ) = X ^ 2 - C 3 * X + C 1 := by
  set r : ℝ := (3 + Real.sqrt 5) / 2 with hr
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hroot : aeval (r : ℂ) (X ^ 2 - C 3 * X + C 1 : ℚ[X]) = 0 :=
    aeval_sq_sub_three_mul_add_one (by rw [hr]; nlinarith)
  have hint : IsIntegral ℚ (r : ℂ) := ⟨_, monic_sq_sub_three_mul_add_one, hroot⟩
  have hdvd := minpoly.dvd ℚ (r : ℂ) hroot
  refine (Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint)
    monic_sq_sub_three_mul_add_one hdvd ?_).symm
  rw [natDegree_sq_sub_three_mul_add_one]
  have hpos := minpoly.natDegree_pos hint
  have hne1 : (minpoly ℚ (r : ℂ)).natDegree ≠ 1 := by
    intro h1
    obtain ⟨q, hq⟩ := minpoly.natDegree_eq_one_iff.mp h1
    have hq' : (q : ℝ) = r := by
      have : ((q : ℝ) : ℂ) = (r : ℂ) := by simpa using hq
      exact_mod_cast this
    have hirr : Irrational (Real.sqrt 5) := by
      simpa using Nat.Prime.irrational_sqrt Nat.prime_five
    exact hirr ⟨2 * q - 3, by push_cast; rw [hq', hr]; ring⟩
  omega

/-- **Section 11 sharpness witness**: for `Γ = K₅` glued to `K₅` at a vertex, the number
`ρ = (3 + √5)/2` (the root of `t + 1/t = 3`, where `3` is the eigenvalue of every extension
from `doubleK5_fixed_eigenvalue_three`) is a root of `extendRecipPoly Γ v m` for every `m`, is
not a root of unity, has degree `2` over `ℚ`, and has height `log ((3 + √5)/2) / 2 > 0`. None of
these quantities depends on `m`, so the degree and height bounds of Lemmas 11.1.2 and 11.1.3
need the hypothesis `A(ρ) ≠ 0` that the formal statements carry. -/
theorem doubleK5_fixed_root_not_isRootOfUnity_natDegree_algIntHeight (m : ℕ) :
    aeval (((3 + Real.sqrt 5) / 2 : ℝ) : ℂ) (extendRecipPoly doubleK5Graph 0 m) = 0 ∧
      ¬ IsRootOfUnity (((3 + Real.sqrt 5) / 2 : ℝ) : ℂ) ∧
      (minpoly ℚ (((3 + Real.sqrt 5) / 2 : ℝ) : ℂ)).natDegree = 2 ∧
      algIntHeight (((3 + Real.sqrt 5) / 2 : ℝ) : ℂ) = Real.log ((3 + Real.sqrt 5) / 2) / 2 ∧
      0 < Real.log ((3 + Real.sqrt 5) / 2) / 2 := by
  have hmin := minpoly_three_add_sqrt_five_div_two
  set r : ℝ := (3 + Real.sqrt 5) / 2 with hr
  set r' : ℝ := (3 - Real.sqrt 5) / 2 with hr'
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5lo : 2 < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h5hi : Real.sqrt 5 < 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hr1 : 1 < r := by rw [hr]; linarith
  have hr'0 : 0 < r' := by rw [hr']; linarith
  have hr'1 : r' < 1 := by rw [hr']; linarith
  have halg : IsAlgebraic ℚ (r : ℂ) :=
    ⟨_, monic_sq_sub_three_mul_add_one.ne_zero,
      aeval_sq_sub_three_mul_add_one (by rw [hr]; nlinarith)⟩
  have hdeg : (minpoly ℚ (r : ℂ)).natDegree = 2 := by
    rw [hmin, natDegree_sq_sub_three_mul_add_one]
  have hmem' : (r' : ℂ) ∈ conjFinset (r : ℂ) := by
    rw [mem_conjFinset_iff halg, hmin]
    exact mem_rootSet.mpr ⟨monic_sq_sub_three_mul_add_one.ne_zero,
      aeval_sq_sub_three_mul_add_one (by rw [hr']; nlinarith)⟩
  have hne : (r : ℂ) ≠ (r' : ℂ) := by
    intro h
    have : r = r' := by exact_mod_cast h
    linarith
  have hconj : conjFinset (r : ℂ) = {(r : ℂ), (r' : ℂ)} := by
    symm
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact self_mem_conjFinset halg
      · rw [Finset.mem_singleton.mp hx]; exact hmem'
    · rw [card_conjFinset halg, hdeg, Finset.card_pair hne]
  have hlog : 0 < Real.log r := Real.log_pos hr1
  refine ⟨(doubleK5_fixed_eigenvalue_three m).right.left, fun hroot => ?_, hdeg, ?_, by linarith⟩
  · have := hroot.norm_eq_one
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)] at this
    linarith
  · rw [algIntHeight_eq_div, hconj, Finset.sum_pair hne, Finset.card_pair hne,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (by linarith), abs_of_pos hr'0, max_eq_left hr1.le, max_eq_right hr'1.le,
      Real.log_one, add_zero]
    norm_num

end Papers.arxiv_1004_0665
