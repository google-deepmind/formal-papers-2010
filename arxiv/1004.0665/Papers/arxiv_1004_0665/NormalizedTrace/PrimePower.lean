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

public import Papers.arxiv_1004_0665.NormalizedTrace.Cassels
public import Papers.arxiv_1004_0665.SmallSums.Classification

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic

/-!
# The conductor is not divisible by `p ^ 2`, except for `4`

This file treats the case `p ^ 2 ∣ N` of Section 5 of Calegari, Morrison, Snyder, *Cyclotomic
integers, fusion categories, and subfactors* (arXiv:1004.0665v2), namely Sections 5.3 to 5.6
(the cases `X = 1`, `X = 2`, `X = 3`, `X ≥ 4`, where `X` is the number of nonzero coefficients
in the expansion of Section 5.2). The conclusion is that if `N` is the least conductor of a real
cyclotomic integer `β` with `normTrace β < 23 / 6` and `p ^ 2 ∣ N`, then `p = 2` and `4` exactly
divides `N`.

It also collects facts about the field `ℚ(ζ_420)` needed for Theorem 5.0.13, including the
observation that `(1 + √5) / √2` does not lie in it.

## Main definitions

* `unitsCrtEquiv`: the Chinese remainder isomorphism `(ZMod (p * M))ˣ ≃* (ZMod p)ˣ × (ZMod M)ˣ`
  for a prime `p ∤ M`.

## Main results

* `mem_cyclotomic_of_isGaloisConjugate`, `cyclotomicIntermediateField_two_mul_le`: `ℚ(ζ_N)` is
  closed under Galois conjugation, and `ℚ(ζ_{2M}) = ℚ(ζ_M)` for odd `M`.
* `crt_cyclotomicRingHom_apply_sum`, `crt_cyclotomicRingHom_apply_left_right`: the action of the
  automorphism of `ℚ(ζ_{pM})` with components `(k, v)` on `ℚ(ζ_p)`, on `ℚ(ζ_M)`, and on
  expansions `∑ i, α i * ζ ^ i`.
* `exc1_mem_CF420`, `exc2_mem_CF420`, `exc3_mem_CF420`, `exc4_not_mem_CF420`: of the four
  exceptional numbers `(√3 + √7) / 2`, `√5`, `1 + 2 cos (2π / 7)`, `(1 + √5) / √2`, the first
  three lie in `ℚ(ζ_420)` and the last does not.
* `exc4_counterexample_literal_firstbound`: `(1 + √5) / √2` satisfies the hypotheses of
  Theorem 5.0.13 as printed but neither of its conclusions.
* `prime_pow_conductor_eq_four`: Sections 5.3 to 5.6. If `β` is a totally real cyclotomic integer
  with `6 ≤ numRoots β` and `normTrace β < 23 / 6`, and `N` is the least `N` with `β ∈ ℚ(ζ_N)`,
  then `p ^ m ∣ N` with `p` prime and `m ≥ 2` implies `p = 2` and `m = 2`.

## Implementation notes

The paper works under the standing hypotheses `house β < 76 / 33` and `3 ≤ numRoots β`, and
disposes of sub-cases in which `β` turns out to be a sum of at most five roots of unity by
appealing to Corollary 4.2.12. Here `prime_pow_conductor_eq_four` instead assumes
`6 ≤ numRoots β` (so those sub-cases are contradictory) and `normTrace β < 23 / 6` (the
conclusion of Lemma 5.1.1); the range `3 ≤ numRoots β ≤ 5` is handled separately in the proof of
Theorem 5.0.13 in `NormalizedTrace/ConductorBound.lean`.
-/

public section

open scoped BigOperators ComplexConjugate Real
open Complex Finset

namespace Papers.arxiv_1004_0665

attribute [local instance] Complex.isCyclotomicExtension_cyclotomicIntermediateField

/-! ### Cyclotomic field membership, Galois conjugates, and the Chinese remainder theorem -/

/-- Any Galois conjugate of an element of `ℚ(ζ_N)` also lies in `ℚ(ζ_N)`. -/
lemma mem_cyclotomic_of_isGaloisConjugate {N : ℕ} [NeZero N] {α β : ℂ}
    (hconj : IsGaloisConjugate β α) (hα : α ∈ Complex.cyclotomicIntermediateField N) :
    β ∈ Complex.cyclotomicIntermediateField N := by
  have hβmem : β ∈ conjFinset α := by
    rw [mem_conjFinset_iff hconj.isAlgebraic_right]
    exact hconj.symm.mem_rootSet
  rw [← image_cyclotomicRingHom_eq_conjFinset hα] at hβmem
  rcases Finset.mem_image.mp hβmem with ⟨u, _, rfl⟩
  rw [Complex.cyclotomicRingHom_apply]
  have hcoe := Complex.cyclotomicRingEquiv_coe N u ⟨α, hα⟩
  rw [hcoe]
  exact (Complex.cyclotomicSubfieldAut N u ⟨α, hα⟩).property

/-- For odd `M > 0`, `ℚ(ζ_{2M}) ≤ ℚ(ζ_M)` (so the two fields are equal). -/
lemma cyclotomicIntermediateField_two_mul_le {M : ℕ} (hM : 0 < M) (hodd : Odd M) :
    Complex.cyclotomicIntermediateField (2 * M) ≤ Complex.cyclotomicIntermediateField M := by
  have : NeZero M := ⟨hM.ne'⟩
  rw [Complex.cyclotomicIntermediateField_le_iff]
  intro z _ hz
  have h1 : z ^ M = 1 ∨ z ^ M = -1 := by
    have hsq : (z ^ M) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm]; exact hz
    exact sq_eq_one_iff.mp hsq
  rcases h1 with h1 | h1
  · exact Complex.mem_cyclotomicIntermediateField_of_pow_eq_one h1
  · have hneg : (-z) ^ M = 1 := by
      rw [neg_pow, hodd.neg_one_pow, h1]; ring
    have hmem : -z ∈ CF M := Complex.mem_cyclotomicIntermediateField_of_pow_eq_one hneg
    simpa using (CF M).neg_mem hmem

/-- The Chinese remainder isomorphism `(ZMod (p * M))ˣ ≃* (ZMod p)ˣ × (ZMod M)ˣ` for a prime `p`
not dividing `M`. -/
noncomputable def unitsCrtEquiv {p M : ℕ} (hp : p.Prime) (hndvd : ¬ p ∣ M) :
    (ZMod (p * M))ˣ ≃* (ZMod p)ˣ × (ZMod M)ˣ :=
  (Units.mapEquiv (ZMod.chineseRemainder (hp.coprime_iff_not_dvd.mpr hndvd)).toMulEquiv).trans
    MulEquiv.prodUnits

/-- For a prime `p ∤ M`, the automorphism of `ℚ(ζ_{pM})` with components `(k, v)` under
`unitsCrtEquiv` sends `∑ i : Fin p, α i * ζ ^ i`, where `α i ∈ ℚ(ζ_M)` and `ζ` is a primitive
`p`-th root of unity, to `∑ i, cHom M v (α i) * ζ ^ (k * i)`. -/
lemma crt_cyclotomicRingHom_apply_sum {p M : ℕ} [NeZero p] [NeZero M] [NeZero (p * M)]
    (hp : p.Prime) (hndvd : ¬ p ∣ M) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p) {α : Fin p → ℂ}
    (hα : ∀ i, α i ∈ Complex.cyclotomicIntermediateField M)
    (k : (ZMod p)ˣ) (v : (ZMod M)ˣ) :
    Complex.cyclotomicRingHom (p * M) ((unitsCrtEquiv hp hndvd).symm (k, v))
      (∑ i : Fin p, α i * ζ ^ (i : ℕ)) =
      ∑ i : Fin p, Complex.cyclotomicRingHom M v (α i) * ζ ^ ((k : ZMod p).val * (i : ℕ)) := by
  set u := (unitsCrtEquiv hp hndvd).symm (k, v)
  have hap : ZMod.chineseRemainder (hp.coprime_iff_not_dvd.mpr hndvd) (u : ZMod (p * M)) =
      ((k : ZMod p), (v : ZMod M)) := by
    have h := (unitsCrtEquiv hp hndvd).apply_symm_apply (k, v)
    exact Prod.ext (congrArg (fun x => (x.fst : ZMod p)) h)
      (congrArg (fun x => (x.snd : ZMod M)) h)
  rw [← ZMod.natCast_zmod_val (u : ZMod (p * M)), map_natCast] at hap
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_pow,
    cyclotomicRingHom_eq_of_dvd (dvd_mul_left M p) u v
      ((ZMod.natCast_eq_natCast_iff ..).mp (by
        simpa [ZMod.natCast_zmod_val] using congrArg Prod.snd hap)) (hα i),
    cyclotomicRingHom_eq_of_dvd (dvd_mul_right p M) u k
      ((ZMod.natCast_eq_natCast_iff ..).mp (by
        simpa [ZMod.natCast_zmod_val] using congrArg Prod.fst hap))
      (Complex.mem_cyclotomicIntermediateField_of_pow_eq_one hζ.pow_eq_one),
    Complex.cyclotomicRingHom_apply_of_pow_eq_one k hζ.pow_eq_one, ← pow_mul]

/-- For a prime `p ∤ M`, the automorphism of `ℚ(ζ_{pM})` with components `(k, v)` under
`unitsCrtEquiv` restricts to `cHom M v` on `ℚ(ζ_M)` and to `cHom p k` on `ℚ(ζ_p)`. -/
lemma crt_cyclotomicRingHom_apply_left_right {p M : ℕ} [NeZero p] [NeZero M] [NeZero (p * M)]
    (hp : p.Prime) (hndvd : ¬ p ∣ M) (k : (ZMod p)ˣ) (v : (ZMod M)ˣ)
    {x y : ℂ} (hx : x ∈ Complex.cyclotomicIntermediateField M)
    (hy : y ∈ Complex.cyclotomicIntermediateField p) :
    Complex.cyclotomicRingHom (p * M) ((unitsCrtEquiv hp hndvd).symm (k, v)) x =
      Complex.cyclotomicRingHom M v x ∧
    Complex.cyclotomicRingHom (p * M) ((unitsCrtEquiv hp hndvd).symm (k, v)) y =
      Complex.cyclotomicRingHom p k y := by
  set u := (unitsCrtEquiv hp hndvd).symm (k, v)
  have hap : ZMod.chineseRemainder (hp.coprime_iff_not_dvd.mpr hndvd) (u : ZMod (p * M)) =
      ((k : ZMod p), (v : ZMod M)) := by
    have h := (unitsCrtEquiv hp hndvd).apply_symm_apply (k, v)
    exact Prod.ext (congrArg (fun x => (x.fst : ZMod p)) h)
      (congrArg (fun x => (x.snd : ZMod M)) h)
  rw [← ZMod.natCast_zmod_val (u : ZMod (p * M)), map_natCast] at hap
  exact ⟨cyclotomicRingHom_eq_of_dvd (dvd_mul_left M p) u v
      ((ZMod.natCast_eq_natCast_iff ..).mp (by
        simpa [ZMod.natCast_zmod_val] using congrArg Prod.snd hap)) hx,
    cyclotomicRingHom_eq_of_dvd (dvd_mul_right p M) u k
      ((ZMod.natCast_eq_natCast_iff ..).mp (by
        simpa [ZMod.natCast_zmod_val] using congrArg Prod.fst hap)) hy⟩

/-- Every `x ∈ ℚ(ζ_M)` has a Galois conjugate `cHom M v x` with `normTrace x ≤ ‖cHom M v x‖ ^ 2`
(the maximum is at least the average). -/
lemma exists_cyclotomicRingHom_norm_sq_ge_normTrace {M : ℕ} [NeZero M] {x : ℂ}
    (hx : x ∈ Complex.cyclotomicIntermediateField M) :
    ∃ v : (ZMod M)ˣ, normTrace x ≤ ‖Complex.cyclotomicRingHom M v x‖ ^ 2 := by
  by_contra h
  push Not at h
  have hcard_pos : (0 : ℝ) < (Fintype.card (ZMod M)ˣ : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := (ZMod M)ˣ)
  have hsum : ∑ v : (ZMod M)ˣ, ‖cHom M v x‖ ^ 2 <
      ∑ _v : (ZMod M)ˣ, normTrace x :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun v _ => h v)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  have havg := normTrace_eq_avg_cyclotomic hx
  have hmul : normTrace x * (Fintype.card (ZMod M)ˣ : ℝ) =
      ∑ v : (ZMod M)ˣ, ‖cHom M v x‖ ^ 2 := by
    rw [havg, div_mul_cancel₀ _ hcard_pos.ne']
  linarith

/-! ### The four exceptional numbers and `ℚ(ζ_420)` -/

/-- `exc1 = (√3 + √7) / 2` lies in `ℚ(ζ_420)`. -/
lemma exc1_mem_CF420 : (exc1 : ℂ) ∈ Complex.cyclotomicIntermediateField 420 := by
  have : NeZero 84 := ⟨by norm_num⟩
  have h84 : (exc1 : ℂ) ∈ CF 84 := by
    rw [← gamma7b_eq_exc1, gamma7b_def]
    have hz : zeta 84 ∈ CF 84 := zeta_mem_cyclotomicIntermediateField
    exact add_mem (add_mem (add_mem (zpow_mem hz _) (zpow_mem hz _)) (zpow_mem hz _))
      (zpow_mem hz _)
  exact Complex.cyclotomicIntermediateField_le_of_dvd (by norm_num) (by norm_num : 84 ∣ 420) h84

/-- `exc2 = √5 = 1 + 2 (ζ_5 + ζ_5⁻¹)` lies in `ℚ(ζ_420)`. -/
lemma exc2_mem_CF420 : (exc2 : ℂ) ∈ Complex.cyclotomicIntermediateField 420 := by
  have : NeZero 5 := ⟨by norm_num⟩
  have h5 : (exc2 : ℂ) = 1 + 2 * (zeta 5 + (zeta 5)⁻¹) := by
    have hcos := zeta_pow_add_inv (by norm_num : 0 < 5) 1
    simp only [pow_one, Nat.cast_one, mul_one] at hcos
    rw [exc2_def, hcos]
    norm_cast
    have h2pi5 : Real.cos (2 * Real.pi / 5) = (Real.sqrt 5 - 1) / 4 := by
      have := Real.cos_pi_div_five
      have hsub : 2 * Real.pi / 5 = 2 * (Real.pi / 5) := by ring
      rw [hsub, Real.cos_two_mul, this]
      have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
      nlinarith
    rw [h2pi5]; ring
  have hmem5 : (exc2 : ℂ) ∈ CF 5 := by
    rw [h5]
    have hz : zeta 5 ∈ CF 5 := zeta_mem_cyclotomicIntermediateField
    exact add_mem (one_mem _) (mul_mem (ofNat_mem _ 2) (add_mem hz (inv_mem hz)))
  exact Complex.cyclotomicIntermediateField_le_of_dvd (by norm_num) (by norm_num : 5 ∣ 420) hmem5

/-- `exc3 = 1 + 2 cos(2π/7)` lies in `ℚ(ζ_420)`. -/
lemma exc3_mem_CF420 : (exc3 : ℂ) ∈ Complex.cyclotomicIntermediateField 420 := by
  have : NeZero 7 := ⟨by norm_num⟩
  have h7 : (exc3 : ℂ) = 1 + (zeta 7 + (zeta 7)⁻¹) := by
    have hcos := zeta_pow_add_inv (by norm_num : 0 < 7) 1
    simp only [pow_one, Nat.cast_one, mul_one] at hcos
    rw [exc3_def, hcos]; push_cast; ring
  have hmem7 : (exc3 : ℂ) ∈ CF 7 := by
    rw [h7]
    have hz : zeta 7 ∈ CF 7 := zeta_mem_cyclotomicIntermediateField
    exact add_mem (one_mem _) (add_mem hz (inv_mem hz))
  exact Complex.cyclotomicIntermediateField_le_of_dvd (by norm_num) (by norm_num : 7 ∣ 420) hmem7

/-- `exc4 = (1 + √5) / √2 = ζ_40 + ζ_40⁻¹ + ζ_40 ^ 9 + ζ_40 ^ (-9)`, a sum of four roots of unity
in `ℚ(ζ_40)`. -/
lemma exc4_eq_sum_zeta40 :
    (exc4 : ℂ) = zeta 40 ^ 1 + (zeta 40 ^ 1)⁻¹ + zeta 40 ^ 9 + (zeta 40 ^ 9)⁻¹ := by
  have hc1 := zeta_pow_add_inv (by norm_num : 0 < 40) 1
  have hc9 := zeta_pow_add_inv (by norm_num : 0 < 40) 9
  rw [add_assoc (zeta 40 ^ 1 + (zeta 40 ^ 1)⁻¹), hc1, hc9, exc4_def]
  norm_cast
  have hsum : 2 * Real.cos (2 * Real.pi * 1 / 40) + 2 * Real.cos (2 * Real.pi * 9 / 40) =
      4 * Real.cos (Real.pi / 4) * Real.cos (Real.pi / 5) := by
    have h := Real.cos_add_cos (2 * Real.pi * 9 / 40) (2 * Real.pi * 1 / 40)
    have h1 : (2 * Real.pi * 9 / 40 + 2 * Real.pi * 1 / 40) / 2 = Real.pi / 4 := by ring
    have h2 : (2 * Real.pi * 9 / 40 - 2 * Real.pi * 1 / 40) / 2 = Real.pi / 5 := by ring
    rw [h1, h2] at h; linarith
  rw [hsum, Real.cos_pi_div_four, Real.cos_pi_div_five]
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  field_simp
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- The house of `exc4 = (1 + √5) / √2` is `exc4` itself. -/
lemma house_exc4 : house (exc4 : ℂ) = exc4 := by
  have hci : IsCyclotomicInt (exc4 : ℂ) := by
    rw [exc4_eq_sum_zeta40]
    have hz : IsRootOfUnity (zeta 40) := isRootOfUnity_zeta (by norm_num)
    exact (((IsCyclotomicInt.of_isRootOfUnity (hz.pow 1)).add
      (IsCyclotomicInt.of_isRootOfUnity (hz.pow 1).inv)).add
      (IsCyclotomicInt.of_isRootOfUnity (hz.pow 9))).add
      (IsCyclotomicInt.of_isRootOfUnity (hz.pow 9).inv)
  have halg : IsAlgebraic ℚ (exc4 : ℂ) := hci.isAlgebraic
  have hpos : 0 ≤ exc4 := by rw [exc4_def]; positivity
  apply le_antisymm
  · rw [house_le_iff halg]
    intro z hz
    have hP : Polynomial.aeval (exc4 : ℂ)
        ((Polynomial.X ^ 4 - 6 * Polynomial.X ^ 2 + 4 : Polynomial ℚ)) = 0 := by
      simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, Polynomial.aeval_X]
      norm_cast
      rw [exc4_def]
      have h2 : Real.sqrt 2 ≠ 0 := by positivity
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
      field_simp
      nlinarith
    have hdvd : minpoly ℚ (exc4 : ℂ) ∣
        (Polynomial.X ^ 4 - 6 * Polynomial.X ^ 2 + 4 : Polynomial ℚ) :=
      minpoly.dvd ℚ (exc4 : ℂ) hP
    have hz0 : z ^ 4 - 6 * z ^ 2 + 4 = 0 := by
      have hroot : Polynomial.aeval z (minpoly ℚ (exc4 : ℂ)) = 0 :=
        (Polynomial.mem_rootSet.mp hz).right
      rcases hdvd with ⟨q, hq⟩
      have := congrArg (Polynomial.aeval z) hq
      simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, Polynomial.aeval_X,
        hroot, zero_mul] at this
      exact this
    have hsq_eq : (z ^ 2 - 3) ^ 2 = 5 := by linear_combination hz0
    have hnorm : ‖z ^ 2 - 3‖ ^ 2 = 5 := by
      have := congrArg (fun w : ℂ => ‖w‖) hsq_eq
      simp only [norm_pow, Complex.norm_ofNat] at this
      exact this
    have htri : ‖z‖ ^ 2 - 3 ≤ ‖z ^ 2 - 3‖ := by
      have h1 := norm_sub_norm_le (z ^ 2) (3 : ℂ)
      simpa [norm_pow, Complex.norm_ofNat] using h1
    have hle5 : ‖z ^ 2 - 3‖ ≤ Real.sqrt 5 := by
      rw [← Real.sqrt_sq (norm_nonneg _), hnorm]
    have hsq_le : ‖z‖ ^ 2 ≤ exc4 ^ 2 := by
      rw [exc4_def, div_pow, Real.sq_sqrt (by norm_num)]
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
    nlinarith [norm_nonneg z]
  · have h := self_norm_le_house halg
    simpa [Complex.norm_real, abs_of_nonneg hpos] using h

/-- `exc4 = (1 + √5) / √2` does not lie in `ℚ(ζ_420)`: otherwise `√2 ∈ ℚ(ζ_420)`, which would
force `ζ_8 = (1 + i) / √2 ∈ ℚ(ζ_420)`, hence `ℚ(ζ_840) ≤ ℚ(ζ_420)` and
`φ(840) = 192 ≤ 96 = φ(420)`. -/
lemma exc4_not_mem_CF420 : (exc4 : ℂ) ∉ Complex.cyclotomicIntermediateField 420 := by
  intro hmem
  have : NeZero 420 := ⟨by norm_num⟩
  have : NeZero 840 := ⟨by norm_num⟩
  have : NeZero 105 := ⟨by norm_num⟩
  have h5mem : ((Real.sqrt 5 : ℝ) : ℂ) ∈ CF 420 := by
    simpa [exc2_def] using exc2_mem_CF420
  have h15mem : ((1 + Real.sqrt 5 : ℝ) : ℂ) ∈ CF 420 := by
    push_cast; exact add_mem (one_mem _) h5mem
  have hne : (exc4 : ℂ) ≠ 0 := by
    rw [exc4_def]; exact_mod_cast (by positivity : (0 : ℝ) < (1 + Real.sqrt 5) / Real.sqrt 2).ne'
  have hsqrt2 : ((Real.sqrt 2 : ℝ) : ℂ) ∈ CF 420 := by
    have heq : ((Real.sqrt 2 : ℝ) : ℂ) = ((1 + Real.sqrt 5 : ℝ) : ℂ) / (exc4 : ℂ) := by
      rw [exc4_def]
      have h2 : Real.sqrt 2 ≠ 0 := by positivity
      have h15 : (1 + Real.sqrt 5 : ℝ) ≠ 0 := by positivity
      exact_mod_cast
        (by field_simp : Real.sqrt 2 = (1 + Real.sqrt 5) / ((1 + Real.sqrt 5) / Real.sqrt 2))
    rw [heq]
    exact div_mem h15mem hmem
  have hI : Complex.I ∈ CF 420 := by
    have hI4 : Complex.I ^ 420 = 1 := by
      have : (420 : ℕ) = 4 * 105 := by norm_num
      rw [this, pow_mul, Complex.I_pow_four, one_pow]
    exact Complex.mem_cyclotomicIntermediateField_of_pow_eq_one hI4
  have hzeta8 : zeta 8 ∈ CF 420 := by
    have hz8_eq : zeta 8 = (1 + Complex.I) / ((Real.sqrt 2 : ℝ) : ℂ) := by
      rw [zeta_def_of_ne_zero (by norm_num)]
      have harg : (2 * Real.pi * Complex.I / ((8 : ℕ) : ℂ)) =
          ((Real.pi / 4 : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.ext_iff]
      have h2 : Real.sqrt 2 ≠ 0 := by positivity
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      constructor
      · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, Complex.div_ofReal_re, Complex.one_re,
          Real.cos_pi_div_four, mul_zero, zero_mul, sub_zero, add_zero]
        field_simp; linarith
      · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
          Complex.I_re, Complex.I_im, Complex.div_ofReal_im, Complex.one_im,
          Real.sin_pi_div_four, mul_one, zero_mul, add_zero, zero_add]
        field_simp; linarith
    rw [hz8_eq]
    exact div_mem (add_mem (one_mem _) hI) hsqrt2
  have hzeta105 : zeta 105 ∈ CF 420 :=
    Complex.cyclotomicIntermediateField_le_of_dvd (by norm_num) (by norm_num : 105 ∣ 420)
      zeta_mem_cyclotomicIntermediateField
  have hzeta840 : zeta 840 ∈ CF 420 := by
    have hfac : zeta 840 = zeta 8 * (zeta 105 ^ 13)⁻¹ := by
      rw [zeta_def_of_ne_zero (by norm_num), zeta_def_of_ne_zero (by norm_num),
        zeta_def_of_ne_zero (by norm_num), ← Complex.exp_nat_mul, ← Complex.exp_neg,
        ← Complex.exp_add]
      congr 1; push_cast; ring
    rw [hfac]
    exact mul_mem hzeta8 (inv_mem (pow_mem hzeta105 13))
  have hle : CF 840 ≤ CF 420 := by
    rw [Complex.cyclotomicIntermediateField_le_iff]
    intro z _ hz
    have hprim : IsPrimitiveRoot (zeta 840) 840 := isPrimitiveRoot_zeta (by norm_num)
    obtain ⟨k, _, rfl⟩ := hprim.eq_pow_of_pow_eq_one hz
    exact pow_mem hzeta840 k
  have : Module.Finite ℚ (CF 420) := IsCyclotomicExtension.finiteDimensional {420} ℚ (CF 420)
  have hfin840 : Module.finrank ℚ (CF 840) = (840 : ℕ).totient :=
    IsCyclotomicExtension.finrank (CF 840) (Polynomial.cyclotomic.irreducible_rat (by norm_num))
  have hfin420 : Module.finrank ℚ (CF 420) = (420 : ℕ).totient :=
    IsCyclotomicExtension.finrank (CF 420) (Polynomial.cyclotomic.irreducible_rat (by norm_num))
  have hmono : Module.finrank ℚ (CF 840) ≤ Module.finrank ℚ (CF 420) :=
    Submodule.finrank_mono (show (CF 840).toSubmodule ≤ (CF 420).toSubmodule from hle)
  rw [hfin840, hfin420] at hmono
  have ht840 : (840 : ℕ).totient = 4 * (105 : ℕ).totient := by
    have h840 : (840 : ℕ) = 8 * 105 := by norm_num
    have ht8 : (8 : ℕ).totient = 4 := by decide
    rw [h840, Nat.totient_mul (by norm_num : Nat.Coprime 8 105), ht8]
  have ht420 : (420 : ℕ).totient = 2 * (105 : ℕ).totient := by
    have h420 : (420 : ℕ) = 4 * 105 := by norm_num
    have ht4 : (4 : ℕ).totient = 2 := by decide
    rw [h420, Nat.totient_mul (by norm_num : Nat.Coprime 4 105), ht4]
  have hpos105 : 0 < (105 : ℕ).totient := Nat.totient_pos.mpr (by norm_num)
  omega

/-- A counterexample to **Theorem 5.0.13** as printed. The number `exc4 = (1 + √5) / √2` is a real
cyclotomic integer with `house exc4 < 76 / 33` and `3 ≤ numRoots exc4`, but
`house exc4 ≠ (1 + √13) / 2` and `exc4 ∉ ℚ(ζ_420)` (it lies in `ℚ(ζ_40)`). The repaired statement
`conductor_dvd_420_or_house_eq` adds `house β = (1 + √5) / √2` as a third alternative. -/
theorem exc4_counterexample_literal_firstbound :
    IsCyclotomicInt (exc4 : ℂ) ∧ IsTotallyReal (exc4 : ℂ) ∧
    house (exc4 : ℂ) < 76 / 33 ∧ 3 ≤ numRoots (exc4 : ℂ) ∧
    house (exc4 : ℂ) ≠ (1 + Real.sqrt 13) / 2 ∧
    (exc4 : ℂ) ∉ Complex.cyclotomicIntermediateField 420 := by
  have : NeZero 40 := ⟨by norm_num⟩
  have hci : IsCyclotomicInt (exc4 : ℂ) := by
    rw [exc4_eq_sum_zeta40]
    have hz : IsRootOfUnity (zeta 40) := isRootOfUnity_zeta (by norm_num)
    exact (((IsCyclotomicInt.of_isRootOfUnity (hz.pow 1)).add
      (IsCyclotomicInt.of_isRootOfUnity (hz.pow 1).inv)).add
      (IsCyclotomicInt.of_isRootOfUnity (hz.pow 9))).add
      (IsCyclotomicInt.of_isRootOfUnity (hz.pow 9).inv)
  have hmem40 : (exc4 : ℂ) ∈ CF 40 := by
    rw [exc4_eq_sum_zeta40]
    have hz : zeta 40 ∈ CF 40 := zeta_mem_cyclotomicIntermediateField
    exact add_mem (add_mem (add_mem (pow_mem hz 1) (inv_mem (pow_mem hz 1))) (pow_mem hz 9))
      (inv_mem (pow_mem hz 9))
  have hreal : IsTotallyReal (exc4 : ℂ) :=
    isTotallyReal_of_mem_cyclotomic_of_im_zero hmem40 (Complex.ofReal_im exc4)
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq13 : Real.sqrt 13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  have hlt : exc4 < 76 / 33 := by
    rw [exc4_def]
    have h2pos : 0 < Real.sqrt 2 := by positivity
    rw [div_lt_iff₀ h2pos]
    have h5lt : Real.sqrt 5 < 22361 / 10000 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have h2gt : (14142 / 10000 : ℝ) < Real.sqrt 2 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    nlinarith
  have hgt2 : (2 : ℝ) < exc4 := by
    rw [exc4_def]
    have h2pos : 0 < Real.sqrt 2 := by positivity
    rw [lt_div_iff₀ h2pos]
    have h5gt : (2236 / 1000 : ℝ) < Real.sqrt 5 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    have h2lt : Real.sqrt 2 < 1415 / 1000 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    nlinarith
  have hnum3 : 3 ≤ numRoots (exc4 : ℂ) := by
    have hle : house (exc4 : ℂ) ≤ (numRoots (exc4 : ℂ) : ℝ) := house_le_numRoots hci
    rw [house_exc4] at hle
    have : (2 : ℝ) < (numRoots (exc4 : ℂ) : ℝ) := lt_of_lt_of_le hgt2 hle
    exact_mod_cast Nat.succ_le_of_lt (by exact_mod_cast this)
  have hne13 : house (exc4 : ℂ) ≠ (1 + Real.sqrt 13) / 2 := by
    rw [house_exc4, exc4_def]
    intro heq
    have h5lt : Real.sqrt 5 < 2237 / 1000 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have h2gt : (1414 / 1000 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have h13gt : (3605 / 1000 : ℝ) < Real.sqrt 13 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have h2pos : 0 < Real.sqrt 2 := by positivity
    have h1 : (1 + Real.sqrt 5) / Real.sqrt 2 < 229 / 100 := by
      rw [div_lt_iff₀ h2pos]; nlinarith
    linarith
  exact ⟨hci, hreal, by rwa [house_exc4], hnum3, hne13, exc4_not_mem_CF420⟩

/-- If `ConjFourExceptions β` holds (`β` or `-β` is Galois conjugate to one of `exc1`, ..., `exc4`),
then either `β` or `-β` is Galois conjugate to `exc4 = (1 + √5) / √2`, or `β ∈ ℚ(ζ_420)`. -/
lemma mem_CF420_or_exc4_of_conjFourExceptions {β : ℂ} (h : ConjFourExceptions β) :
    (IsGaloisConjugate β (exc4 : ℂ) ∨ IsGaloisConjugate (-β) (exc4 : ℂ)) ∨
    β ∈ Complex.cyclotomicIntermediateField 420 := by
  have : NeZero 420 := ⟨by norm_num⟩
  have hmem_of_pm : ∀ {x : ℂ}, x ∈ CF 420 →
      (IsGaloisConjugate β x ∨ IsGaloisConjugate (-β) x) → β ∈ CF 420 := fun hx hpm => by
    rcases hpm with h1 | h1
    · exact mem_cyclotomic_of_isGaloisConjugate h1 hx
    · have hneg := mem_cyclotomic_of_isGaloisConjugate h1 hx
      simpa using (CF 420).neg_mem hneg
  rw [conjFourExceptions_iff] at h
  rcases h with h1 | h2 | h3 | h4
  · exact Or.inr (hmem_of_pm exc1_mem_CF420 h1)
  · exact Or.inr (hmem_of_pm exc2_mem_CF420 h2)
  · exact Or.inr (hmem_of_pm exc3_mem_CF420 h3)
  · exact Or.inl h4

/-! ### Sections 5.3 to 5.6: `p ^ 2 ∣ N` implies `p = 2` and `4 ∥ N` -/

/-- Section 5.4 (`X = 2`): it is impossible that `β = a * ζ ^ i + star a * ζ ^ (-i)` with
`normTrace β = normTrace a + normTrace (star a) < 23 / 6` and `6 ≤ numRoots β`. -/
private lemma case2_X2_contradiction {β a ζ : ℂ} {i : ℤ}
    (ha : IsCyclotomicInt a) (hζ : IsRootOfUnity ζ) (hnum : 6 ≤ numRoots β)
    (hMlt : normTrace β < 23 / 6)
    (hβ : β = a * ζ ^ i + star a * ζ ^ (-i))
    (hM : normTrace β = normTrace a + normTrace (star a)) : False := by
  by_cases h2 : numRoots a ≤ 2
  · have h1 : numRoots (a * ζ ^ i) = numRoots a := by
      rw [mul_comm]; exact numRoots_mul_rootOfUnity ha (hζ.zpow i)
    have h2' : numRoots (star a * ζ ^ (-i)) = numRoots a := by
      rw [mul_comm, numRoots_mul_rootOfUnity ha.star_conj (hζ.zpow (-i)), numRoots_star ha]
    have hle : numRoots β ≤ numRoots (a * ζ ^ i) + numRoots (star a * ζ ^ (-i)) := by
      rw [hβ]
      exact numRoots_add_le (ha.mul (.of_isRootOfUnity (hζ.zpow i)))
        (ha.star_conj.mul (.of_isRootOfUnity (hζ.zpow (-i))))
    omega
  · have h3 : 3 ≤ numRoots a := by omega
    have hMa : 2 ≤ normTrace a := two_le_normTrace_of_three_le_numRoots ha h3
    rw [normTrace_star ha] at hM
    linarith

/-- Section 5.5 (`X = 3`): it is impossible that `β = a * ζ ^ i + star a * ζ ^ (-i) + g * ζ ^ j`
with `a ≠ 0`, `g ≠ 0`, `normTrace β = normTrace a + normTrace (star a) + normTrace g < 23 / 6`
and `6 ≤ numRoots β`. -/
private lemma case2_X3_contradiction {β a g ζ : ℂ} {i j : ℤ}
    (ha : IsCyclotomicInt a) (hg : IsCyclotomicInt g) (hζ : IsRootOfUnity ζ)
    (hane : a ≠ 0) (hgne : g ≠ 0) (hnum : 6 ≤ numRoots β) (hMlt : normTrace β < 23 / 6)
    (hβ : β = a * ζ ^ i + star a * ζ ^ (-i) + g * ζ ^ j)
    (hM : normTrace β = normTrace a + normTrace (star a) + normTrace g) : False := by
  have hMa1 : 1 ≤ normTrace a := one_le_normTrace_of_ne_zero ha.isIntegral hane
  have hMg1 : 1 ≤ normTrace g := one_le_normTrace_of_ne_zero hg.isIntegral hgne
  rw [normTrace_star ha] at hM
  by_cases ha2 : 2 ≤ numRoots a
  · have hMa : 3 / 2 ≤ normTrace a := three_halves_le_normTrace_of_two_le_numRoots ha ha2
    linarith
  · by_cases hg3 : 3 ≤ numRoots g
    · have hMg : 2 ≤ normTrace g := two_le_normTrace_of_three_le_numRoots hg hg3
      linarith
    · have h1 : numRoots (a * ζ ^ i) = numRoots a := by
        rw [mul_comm]; exact numRoots_mul_rootOfUnity ha (hζ.zpow i)
      have h2 : numRoots (star a * ζ ^ (-i)) = numRoots a := by
        rw [mul_comm, numRoots_mul_rootOfUnity ha.star_conj (hζ.zpow (-i)), numRoots_star ha]
      have h3 : numRoots (g * ζ ^ j) = numRoots g := by
        rw [mul_comm]; exact numRoots_mul_rootOfUnity hg (hζ.zpow j)
      have hci1 : IsCyclotomicInt (a * ζ ^ i) := ha.mul (.of_isRootOfUnity (hζ.zpow i))
      have hci2 : IsCyclotomicInt (star a * ζ ^ (-i)) :=
        ha.star_conj.mul (.of_isRootOfUnity (hζ.zpow (-i)))
      have hci3 : IsCyclotomicInt (g * ζ ^ j) := hg.mul (.of_isRootOfUnity (hζ.zpow j))
      have hle : numRoots β ≤ numRoots (a * ζ ^ i) + numRoots (star a * ζ ^ (-i)) +
          numRoots (g * ζ ^ j) := by
        rw [hβ]
        calc numRoots (a * ζ ^ i + star a * ζ ^ (-i) + g * ζ ^ j)
            ≤ numRoots (a * ζ ^ i + star a * ζ ^ (-i)) + numRoots (g * ζ ^ j) :=
              numRoots_add_le (hci1.add hci2) hci3
          _ ≤ numRoots (a * ζ ^ i) + numRoots (star a * ζ ^ (-i)) + numRoots (g * ζ ^ j) :=
              Nat.add_le_add_right (numRoots_add_le hci1 hci2) _
      omega

/-- Section 5.6 (`X ≥ 4`): if `normTrace β = ∑ i ∈ S, normTrace (α i) < 23 / 6` with integral
`α i`, then at most three of the `α i` are nonzero. -/
private lemma case2_card_le_three {S : Finset ℤ} {α : ℤ → ℂ} {β : ℂ}
    (hint : ∀ i ∈ S, IsIntegral ℤ (α i)) (hM : normTrace β = ∑ i ∈ S, normTrace (α i))
    (hMlt : normTrace β < 23 / 6) : (S.filter (fun i => α i ≠ 0)).card ≤ 3 := by
  set Snz := S.filter (fun i => α i ≠ 0)
  have hle : (Snz.card : ℝ) ≤ ∑ i ∈ Snz, normTrace (α i) := by
    calc (Snz.card : ℝ) = ∑ _i ∈ Snz, (1 : ℝ) := by simp
      _ ≤ ∑ i ∈ Snz, normTrace (α i) :=
          Finset.sum_le_sum fun i hi =>
            one_le_normTrace_of_ne_zero (hint i (Finset.mem_filter.mp hi).left)
              (Finset.mem_filter.mp hi).right
  have hsum_eq : ∑ i ∈ S, normTrace (α i) = ∑ i ∈ Snz, normTrace (α i) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with h
    · rfl
    · push Not at h; rw [h, normTrace_zero]
  have hlt4 : (Snz.card : ℝ) < 4 := by linarith
  exact Nat.lt_succ_iff.mp (by exact_mod_cast hlt4)

/-- Common part of Sections 5.4 and 5.5: a contradiction once there are at most three nonzero
coefficients and an index `i₁ ≠ -i₁` with `α i₁ ≠ 0` and `star (α i₁) = α (-i₁)`. -/
private lemma case2_pair_contradiction {β ζ : ℂ} {M : ℕ} {S : Finset ℤ} {α : ℤ → ℂ} {i₁ : ℤ}
    (hM_pos : 0 < M) (hζroot : IsRootOfUnity ζ) (hnum : 6 ≤ numRoots β)
    (hMlt : normTrace β < 23 / 6)
    (hα : ∀ i ∈ S, IsIntegral ℤ (α i) ∧ α i ∈ Complex.cyclotomicIntermediateField M)
    (hβsum : β = ∑ i ∈ S, α i * ζ ^ i)
    (hM_eq : normTrace β = ∑ i ∈ S, normTrace (α i))
    (hcard_le : (S.filter (fun i => α i ≠ 0)).card ≤ 3)
    (hi₁_mem : i₁ ∈ S.filter (fun i => α i ≠ 0)) (hni₁S : -i₁ ∈ S)
    (hstar1 : star (α i₁) = α (-i₁)) (hne_pm : i₁ ≠ -i₁) : False := by
  set Snz := S.filter (fun i => α i ≠ 0)
  have hi₁S : i₁ ∈ S := (Finset.mem_filter.mp hi₁_mem).left
  have hni₁_mem : -i₁ ∈ Snz :=
    Finset.mem_filter.mpr ⟨hni₁S, hstar1 ▸ star_ne_zero.mpr (Finset.mem_filter.mp hi₁_mem).right⟩
  have hpair_sub : ({i₁, -i₁} : Finset ℤ) ⊆ Snz := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have h2le : 2 ≤ Snz.card := by
    calc 2 = ({i₁, -i₁} : Finset ℤ).card := (Finset.card_pair hne_pm).symm
      _ ≤ Snz.card := Finset.card_le_card hpair_sub
  have hsum_nz_β : β = ∑ i ∈ Snz, α i * ζ ^ i := by
    rw [hβsum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with h
    · rfl
    · push Not at h; simp [h]
  have hsum_nz_M : normTrace β = ∑ i ∈ Snz, normTrace (α i) := by
    rw [hM_eq, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with h
    · rfl
    · push Not at h; rw [h, normTrace_zero]
  have ha1 : IsCyclotomicInt (α i₁) :=
    isCyclotomicInt_iff.mpr ⟨(hα i₁ hi₁S).left, M, hM_pos, (hα i₁ hi₁S).right⟩
  have hcard_cases : Snz.card = 2 ∨ Snz.card = 3 := by omega
  rcases hcard_cases with h2 | h3
  · have hSnz_eq : Snz = {i₁, -i₁} :=
      (Finset.eq_of_subset_of_card_le hpair_sub (by rw [Finset.card_pair hne_pm, h2])).symm
    rw [hSnz_eq, Finset.sum_pair hne_pm, ← hstar1] at hsum_nz_β hsum_nz_M
    exact case2_X2_contradiction ha1 hζroot hnum hMlt hsum_nz_β hsum_nz_M
  · have hdiff_card : (Snz \ {i₁, -i₁}).card = 1 := by
      rw [Finset.card_sdiff_of_subset hpair_sub, Finset.card_pair hne_pm, h3]
    rcases Finset.card_eq_one.mp hdiff_card with ⟨j₀, hj₀_eq⟩
    have hj₀_mem : j₀ ∈ Snz \ {i₁, -i₁} := hj₀_eq ▸ Finset.mem_singleton_self j₀
    have hj₀_nz : j₀ ∈ Snz := (Finset.mem_sdiff.mp hj₀_mem).left
    have hj₀_not : j₀ ∉ ({i₁, -i₁} : Finset ℤ) := (Finset.mem_sdiff.mp hj₀_mem).right
    have hSnz_eq : Snz = insert j₀ {i₁, -i₁} := by
      ext x
      by_cases hx : x ∈ ({i₁, -i₁} : Finset ℤ)
      · simp [hx, hpair_sub hx]
      · constructor
        · intro hxs
          have : x ∈ Snz \ {i₁, -i₁} := Finset.mem_sdiff.mpr ⟨hxs, hx⟩
          rw [hj₀_eq, Finset.mem_singleton] at this
          simp [this]
        · intro hxi
          simp only [Finset.mem_insert, hx, or_false] at hxi
          exact hxi ▸ hj₀_nz
    rw [hSnz_eq, Finset.sum_insert hj₀_not, Finset.sum_pair hne_pm, ← hstar1]
      at hsum_nz_β hsum_nz_M
    have hg : IsCyclotomicInt (α j₀) :=
      isCyclotomicInt_iff.mpr
        ⟨(hα j₀ (Finset.mem_filter.mp hj₀_nz).left).left, M, hM_pos,
         (hα j₀ (Finset.mem_filter.mp hj₀_nz).left).right⟩
    exact case2_X3_contradiction (i := i₁) (j := j₀) ha1 hg hζroot
      (Finset.mem_filter.mp hi₁_mem).right (Finset.mem_filter.mp hj₀_nz).right hnum hMlt
      (by rw [hsum_nz_β]; ring) (by rw [hsum_nz_M]; ring)

/-- `p = 2` branch of `prime_pow_conductor_eq_four`: rules out `2 ^ k ∥ N` with `k ≥ 3`. -/
private lemma prime_pow_conductor_p2_lt_three {β : ℂ} {N k M : ℕ}
    (hβ : IsCyclotomicInt β) (hreal : IsTotallyReal β) (hnum : 6 ≤ numRoots β)
    (hMlt : normTrace β < 23 / 6) (hN_mem : β ∈ Complex.cyclotomicIntermediateField N)
    (hN_min : ∀ N' : ℕ, 0 < N' → N' < N → β ∉ Complex.cyclotomicIntermediateField N')
    (hk2 : 2 ≤ k) (hM_pos : 0 < M) (hqM : 2 ^ (k - 1) * M = N)
    (hpM : 2 ∣ M) (hp2M : ¬ 2 ^ 2 ∣ M) : k = 2 := by
  by_contra hk_ne
  have hk3 : 3 ≤ k := by omega
  have hpk_pos : 0 < 2 ^ k := pow_pos (by norm_num) k
  set ζ := zeta (2 ^ k)
  have hζprim : IsPrimitiveRoot ζ (2 ^ k) := isPrimitiveRoot_zeta hpk_pos
  have hζroot : IsRootOfUnity ζ := isRootOfUnity_zeta hpk_pos
  have hq_eq_2h : 2 ^ (k - 1) = 2 * 2 ^ (k - 2) := by
    rw [← pow_succ', show k - 2 + 1 = k - 1 by omega]
  set S : Finset ℤ := Finset.Icc (-((2 ^ (k - 2) : ℤ) - 1)) (2 ^ (k - 2) : ℤ)
  have hS_inj : ∀ i ∈ S, ∀ j ∈ S, ((2 ^ (k - 1) : ℕ) : ℤ) ∣ (i - j) → i = j := by
    intro i hi j hj hd
    simp only [S, Finset.mem_Icc] at hi hj
    rcases hd with ⟨t, ht⟩
    have hqZ : ((2 ^ (k - 1) : ℕ) : ℤ) = 2 * (2 ^ (k - 2) : ℤ) := by exact_mod_cast hq_eq_2h
    rw [hqZ] at ht
    have hpos : (0 : ℤ) < (2 ^ (k - 2) : ℤ) := by positivity
    have ht0 : t = 0 := by nlinarith
    subst ht0; omega
  have hS_rep : ∀ x : ℤ, ∃ i ∈ S, ((2 ^ (k - 1) : ℕ) : ℤ) ∣ (x - i) := by
    intro x
    have hq_pos : (0 : ℤ) < ((2 ^ (k - 1) : ℕ) : ℤ) := by positivity
    have hqZ : ((2 ^ (k - 1) : ℕ) : ℤ) = 2 * (2 ^ (k - 2) : ℤ) := by exact_mod_cast hq_eq_2h
    set r := x % ((2 ^ (k - 1) : ℕ) : ℤ)
    have hr0 : 0 ≤ r := Int.emod_nonneg x hq_pos.ne'
    have hrl : r < ((2 ^ (k - 1) : ℕ) : ℤ) := Int.emod_lt_of_pos x hq_pos
    have hdm := Int.mul_ediv_add_emod x ((2 ^ (k - 1) : ℕ) : ℤ)
    by_cases hle : r ≤ (2 ^ (k - 2) : ℤ)
    · exact ⟨r, Finset.mem_Icc.mpr ⟨by omega, hle⟩, ⟨x / ((2 ^ (k - 1) : ℕ) : ℤ), by omega⟩⟩
    · exact ⟨r - ((2 ^ (k - 1) : ℕ) : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
        ⟨x / ((2 ^ (k - 1) : ℕ) : ℤ) + 1, by ring_nf; omega⟩⟩
  obtain ⟨α, hα, hβsum⟩ := exists_cyclotomic_decomp_case2 Nat.prime_two hk2 hM_pos hpM hp2M hζprim
    hS_rep hβ.isIntegral (hqM.symm ▸ hN_mem)
  have hreal_sum : (∑ i ∈ S, α i * ζ ^ i).im = 0 := hβsum ▸ hreal.im_eq_zero
  have htwo := cyclotomic_decomp_real_two hk2 hM_pos hpM (by simpa using hp2M) hζprim
    (fun i hi => (hα i hi).right) hreal_sum
  have hM_eq : normTrace β = ∑ i ∈ S, normTrace (α i) := by
    rw [hβsum]
    exact normTrace_sum_mul_pow_of_sq_dvd Nat.prime_two hk2 hM_pos hpM hp2M hζprim hS_inj
      (fun i hi => (hα i hi).right)
  set Snz := S.filter (fun i => α i ≠ 0)
  have hcard_le : Snz.card ≤ 3 := case2_card_le_three (fun i hi => (hα i hi).left) hM_eq hMlt
  by_cases hsub : ∀ i ∈ Snz, i = 0 ∨ i = (2 ^ (k - 2) : ℤ)
  · have h2M_pos : 0 < 2 * M := by omega
    have h2M_lt_N : 2 * M < N := by
      rw [← hqM]
      have h4q : 4 ≤ 2 ^ (k - 1) := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      nlinarith
    have : NeZero (2 * M) := ⟨h2M_pos.ne'⟩
    have hζh_mem : ζ ^ (2 ^ (k - 2) : ℤ) ∈ CF (2 * M) := by
      apply Complex.mem_cyclotomicIntermediateField_of_pow_eq_one
      rcases hpM with ⟨m0, hm0⟩
      have h4dvd : 4 ∣ 2 * M := ⟨m0, by linarith⟩
      rcases h4dvd with ⟨c, hc⟩
      rw [hc, pow_mul]
      have h4 : (ζ ^ (2 ^ (k - 2) : ℤ)) ^ 4 = 1 := by
        rw [← zpow_natCast, ← zpow_mul]
        have hexp : (2 ^ (k - 2) : ℤ) * (4 : ℕ) = ((2 ^ k : ℕ) : ℤ) := by
          have : 2 ^ (k - 2) * 4 = 2 ^ k := by
            rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add, Nat.sub_add_cancel (by omega)]
          exact_mod_cast this
        rw [hexp, zpow_natCast]
        exact hζprim.pow_eq_one
      rw [h4, one_pow]
    have hβ_mem_2M : β ∈ CF (2 * M) := by
      rw [hβsum]
      have hsum_nz : ∑ i ∈ S, α i * ζ ^ i = ∑ i ∈ Snz, α i * ζ ^ i := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs with h
        · rfl
        · push Not at h; simp [h]
      rw [hsum_nz]
      refine sum_mem fun i hi => mul_mem ?_ ?_
      · exact Complex.cyclotomicIntermediateField_le_of_dvd h2M_pos.ne' (dvd_mul_left M 2)
          (hα i (Finset.mem_filter.mp hi).left).right
      · rcases hsub i hi with rfl | rfl
        · simp
        · exact hζh_mem
    exact hN_min (2 * M) h2M_pos h2M_lt_N hβ_mem_2M
  · push Not at hsub
    rcases hsub with ⟨i₀, hi₀_mem, hi₀_ne0, hi₀_neh⟩
    have hi₀S : i₀ ∈ S := (Finset.mem_filter.mp hi₀_mem).left
    have hi₀_lt : i₀ < (2 ^ (k - 2) : ℤ) := by have := (Finset.mem_Icc.mp hi₀S).right; omega
    have hneg_i₀S : -i₀ ∈ S := by simp only [S, Finset.mem_Icc] at hi₀S ⊢; omega
    have hneg_i₀_nz : α (-i₀) ≠ 0 := by
      rw [← htwo.left i₀ hi₀S hi₀_lt]
      exact star_ne_zero.mpr (Finset.mem_filter.mp hi₀_mem).right
    have hpair : ∃ i₁ ∈ Snz, 0 < i₁ ∧ i₁ < (2 ^ (k - 2) : ℤ) := by
      by_cases hpos : 0 < i₀
      · exact ⟨i₀, hi₀_mem, hpos, hi₀_lt⟩
      · refine ⟨-i₀, Finset.mem_filter.mpr ⟨hneg_i₀S, hneg_i₀_nz⟩, by omega, ?_⟩
        have := (Finset.mem_Icc.mp hi₀S).left; omega
    rcases hpair with ⟨i₁, hi₁_mem, hi₁_pos, hi₁_lt⟩
    have hi₁S : i₁ ∈ S := (Finset.mem_filter.mp hi₁_mem).left
    have hni₁S : -i₁ ∈ S := by simp only [S, Finset.mem_Icc] at hi₁S ⊢; omega
    exact case2_pair_contradiction hM_pos hζroot hnum hMlt hα hβsum hM_eq hcard_le
      hi₁_mem hni₁S (htwo.left i₁ hi₁S hi₁_lt) (by omega)

/-- Odd-prime branch of `prime_pow_conductor_eq_four`: rules out `p ^ k ∥ N` with odd `p` and
`k ≥ 2`. -/
private lemma prime_pow_conductor_odd_false {β : ℂ} {N p k M : ℕ}
    (hβ : IsCyclotomicInt β) (hreal : IsTotallyReal β) (hnum : 6 ≤ numRoots β)
    (hMlt : normTrace β < 23 / 6) (hN_mem : β ∈ Complex.cyclotomicIntermediateField N)
    (hN_min : ∀ N' : ℕ, 0 < N' → N' < N → β ∉ Complex.cyclotomicIntermediateField N')
    (hp : p.Prime) (hp2 : p ≠ 2) (hk2 : 2 ≤ k) (hM_pos : 0 < M) (hM_lt_N : M < N)
    (hqM : p ^ (k - 1) * M = N) (hpM : p ∣ M) (hp2M : ¬ p ^ 2 ∣ M) : False := by
  have hpk_pos : 0 < p ^ k := pow_pos hp.pos k
  set ζ := zeta (p ^ k)
  have hζprim : IsPrimitiveRoot ζ (p ^ k) := isPrimitiveRoot_zeta hpk_pos
  have hζroot : IsRootOfUnity ζ := isRootOfUnity_zeta hpk_pos
  have hq_odd : Odd (p ^ (k - 1)) := (hp.odd_of_ne_two hp2).pow
  set h : ℕ := (p ^ (k - 1) - 1) / 2
  have hq_eq : p ^ (k - 1) = 2 * h + 1 := by rcases hq_odd with ⟨r, hr⟩; omega
  set S : Finset ℤ := Finset.Icc (-(h : ℤ)) (h : ℤ)
  have hS_symm : ∀ i ∈ S, -i ∈ S := by
    intro i hi; simp only [S, Finset.mem_Icc] at hi ⊢; omega
  have hS_inj : ∀ i ∈ S, ∀ j ∈ S, ((p ^ (k - 1) : ℕ) : ℤ) ∣ (i - j) → i = j := by
    intro i hi j hj hd
    simp only [S, Finset.mem_Icc] at hi hj
    rcases hd with ⟨t, ht⟩
    have hqZ : ((p ^ (k - 1) : ℕ) : ℤ) = 2 * (h : ℤ) + 1 := by exact_mod_cast hq_eq
    rw [hqZ] at ht
    have ht0 : t = 0 := by nlinarith
    subst ht0; omega
  have hS_rep : ∀ x : ℤ, ∃ i ∈ S, ((p ^ (k - 1) : ℕ) : ℤ) ∣ (x - i) := by
    intro x
    have hq_pos : (0 : ℤ) < ((p ^ (k - 1) : ℕ) : ℤ) := by
      exact_mod_cast pow_pos hp.pos (k - 1)
    have hqZ : ((p ^ (k - 1) : ℕ) : ℤ) = 2 * (h : ℤ) + 1 := by exact_mod_cast hq_eq
    set r := x % ((p ^ (k - 1) : ℕ) : ℤ)
    have hr0 : 0 ≤ r := Int.emod_nonneg x hq_pos.ne'
    have hrl : r < ((p ^ (k - 1) : ℕ) : ℤ) := Int.emod_lt_of_pos x hq_pos
    have hdm := Int.mul_ediv_add_emod x ((p ^ (k - 1) : ℕ) : ℤ)
    by_cases hle : r ≤ (h : ℤ)
    · exact ⟨r, Finset.mem_Icc.mpr ⟨by omega, hle⟩, ⟨x / ((p ^ (k - 1) : ℕ) : ℤ), by omega⟩⟩
    · exact ⟨r - ((p ^ (k - 1) : ℕ) : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
        ⟨x / ((p ^ (k - 1) : ℕ) : ℤ) + 1, by ring_nf; omega⟩⟩
  obtain ⟨α, hα, hβsum⟩ := exists_cyclotomic_decomp_case2 hp hk2 hM_pos hpM hp2M hζprim hS_rep
    hβ.isIntegral (hqM.symm ▸ hN_mem)
  have hreal_sum : (∑ i ∈ S, α i * ζ ^ i).im = 0 := hβsum ▸ hreal.im_eq_zero
  have hstar := cyclotomic_decomp_real_odd hp hk2 hM_pos hpM hp2M hζprim hS_symm hS_inj
    (fun i hi => (hα i hi).right) hreal_sum
  have hM_eq : normTrace β = ∑ i ∈ S, normTrace (α i) := by
    rw [hβsum]
    exact normTrace_sum_mul_pow_of_sq_dvd hp hk2 hM_pos hpM hp2M hζprim hS_inj
        (fun i hi => (hα i hi).right)
  set Snz := S.filter (fun i => α i ≠ 0)
  have hcard_le : Snz.card ≤ 3 := case2_card_le_three (fun i hi => (hα i hi).left) hM_eq hMlt
  by_cases hsub0 : ∀ i ∈ Snz, i = 0
  · have hsum_nz_β : β = ∑ i ∈ Snz, α i * ζ ^ i := by
      rw [hβsum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs with h
      · rfl
      · push Not at h; simp [h]
    have hβM : β ∈ CF M := by
      rw [hsum_nz_β]
      refine sum_mem fun i hi => ?_
      have hi0 := hsub0 i hi
      subst hi0
      simpa using (hα 0 (Finset.mem_filter.mp hi).left).right
    exact hN_min M hM_pos hM_lt_N hβM
  · push Not at hsub0
    rcases hsub0 with ⟨i₀, hi₀_mem, hi₀_ne0⟩
    have hi₀S : i₀ ∈ S := (Finset.mem_filter.mp hi₀_mem).left
    exact case2_pair_contradiction hM_pos hζroot hnum hMlt hα hβsum hM_eq hcard_le
      hi₀_mem (hS_symm i₀ hi₀S) (hstar i₀ hi₀S) (by omega)

/-- **Sections 5.3 to 5.6.** Let `β` be a totally real cyclotomic integer with `6 ≤ numRoots β`
and `normTrace β < 23 / 6`, and let `N > 0` be minimal with `β ∈ ℚ(ζ_N)`. If `p` is prime, `m ≥ 2`
and `p ^ m ∣ N`, then `p = 2` and `m = 2`.

The paper assumes `3 ≤ numRoots β` and `house β < 76 / 33` and uses Corollary 4.2.12 when `β` is
a sum of at most five roots of unity; here that range is excluded by hypothesis, and
`normTrace β < 23 / 6` is the conclusion of Lemma 5.1.1. -/
theorem prime_pow_conductor_eq_four {β : ℂ} {N : ℕ} (hβ : IsCyclotomicInt β)
    (hreal : IsTotallyReal β) (hnum : 6 ≤ numRoots β) (hMlt : normTrace β < 23 / 6)
    (hN_pos : 0 < N) (hN_mem : β ∈ Complex.cyclotomicIntermediateField N)
    (hN_min : ∀ N' : ℕ, 0 < N' → N' < N → β ∉ Complex.cyclotomicIntermediateField N')
    {p m : ℕ} (hp : p.Prime) (hm : 2 ≤ m) (hdvd : p ^ m ∣ N) : p = 2 ∧ m = 2 := by
  set k := N.factorization p
  have hk_ge_m : m ≤ k := (hp.pow_dvd_iff_le_factorization hN_pos.ne').mp hdvd
  have hk2 : 2 ≤ k := le_trans hm hk_ge_m
  have hpk_dvd : p ^ k ∣ N := Nat.ordProj_dvd N p
  have hpk1_ndvd : ¬ p ^ (k + 1) ∣ N := fun h => by
    have := (hp.pow_dvd_iff_le_factorization hN_pos.ne').mp h
    omega
  set q := p ^ (k - 1)
  set M := N / q
  have hq_dvd_N : q ∣ N := dvd_trans (pow_dvd_pow p (Nat.sub_le k 1)) hpk_dvd
  have hqM : q * M = N := Nat.mul_div_cancel' hq_dvd_N
  have hM_pos : 0 < M := by
    by_contra h0; push Not at h0
    have : M = 0 := Nat.le_zero.mp h0
    rw [this, mul_zero] at hqM; omega
  have hpM : p ∣ M := by
    have : p ^ k = q * p := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    rw [this] at hpk_dvd
    rcases hpk_dvd with ⟨c, hc⟩
    rw [← hqM, mul_assoc] at hc
    exact ⟨c, Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) hc⟩
  have hp2M : ¬ p ^ 2 ∣ M := by
    intro h
    have : q * p ^ 2 ∣ q * M := mul_dvd_mul_left q h
    rw [hqM, ← pow_add, show k - 1 + 2 = k + 1 by omega] at this
    exact hpk1_ndvd this
  have hq_ge : p ≤ q := by
    calc p = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ (k - 1) := Nat.pow_le_pow_right hp.pos (by omega)
  have hM_lt_N : M < N := by
    rw [← hqM]; exact lt_mul_of_one_lt_left hM_pos (lt_of_lt_of_le hp.one_lt hq_ge)
  by_cases hp2 : p = 2
  · subst hp2
    have hk2_eq := prime_pow_conductor_p2_lt_three hβ hreal hnum hMlt hN_mem hN_min hk2 hM_pos
      hqM hpM hp2M
    exact ⟨rfl, by omega⟩
  · exact False.elim (prime_pow_conductor_odd_false hβ hreal hnum hMlt hN_mem hN_min hp hp2
      hk2 hM_pos hM_lt_N hqM hpM hp2M)

end Papers.arxiv_1004_0665
