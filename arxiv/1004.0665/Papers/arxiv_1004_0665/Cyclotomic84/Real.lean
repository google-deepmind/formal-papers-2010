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


public import Papers.arxiv_1004_0665.SmallSums.Houses

import Papers.arxiv_1004_0665.Cyclotomic84.Field84
import Papers.arxiv_1004_0665.SmallSums.Classification
import Papers.arxiv_1004_0665.NormalizedTrace.Cassels
import Papers.arxiv_1004_0665.FinalReduction.Certificates
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.ZMod.Units
import Mathlib.Tactic.NormNum

/-!
# Real integers of `ℚ(ζ₈₄)` with small house

This file proves Corollary 7.0.10 of Calegari, Morrison, Snyder, *Cyclotomic integers, fusion
categories, and subfactors* (arXiv:1004.0665v2), which closes Section 7: a real integer `β` of
`ℚ(ζ₈₄)` with `house β < 76 / 33` either is a sum of at most two roots of unity or is, up to
sign, conjugate to `(√3 + √7) / 2` or `1 + 2 cos (2π / 7)`. It also collects facts about
`ℚ(ζ₈₄)` and about the Galois action on `ℚ(ζ₄₂₀) = ℚ(ζ₅, ζ₈₄)` that are used in the final
reductions of Section 8.

## Main definitions

* `unitsCrt420`: the Chinese remainder isomorphism `(ZMod 420)ˣ ≃* (ZMod 5)ˣ × (ZMod 84)ˣ`.
* `crtUnit420 k v`: the unit of `ZMod 420` that is `k` modulo `5` and `v` modulo `84`; the
  corresponding automorphism of `ℚ(ζ₄₂₀)` acts as `k` on `ζ₅` and as `v` on `ℚ(ζ₈₄)`
  (`cHom420_crt_zeta5`, `cHom420_crt_apply_84`).

## Main results

* `field84_real_classification_of_house_lt`: Corollary 7.0.10.
* `house_gt_of_three_le_numRoots_84`: a totally real integer of `ℚ(ζ₈₄)` with `numRoots α ≥ 3`
  has `house α > 2.188`.
* `sq_ne_five_of_mem_84`: `√5 ∉ ℚ(ζ₈₄)`.
* `exists_zeta84_of_isRootOfUnity_mem_84`: every root of unity in `ℚ(ζ₈₄)` is a power of `ζ₈₄`.
* `exists_two_zeta84_of_numRoots_le_two_mem_84`: a nonzero integer of `ℚ(ζ₈₄)` with
  `numRoots α ≤ 2` is `ζ₈₄ ^ a + ζ₈₄ ^ b`.
* `exists_symm_zeta84_of_real_numRoots_le_two_mem_84`: if moreover it is real, it is
  `ζ₈₄ ^ k + conj (ζ₈₄ ^ k)`.
* `normTrace_lt_nine_fourths_of_lt_seven_thirds_84`: no integer of `ℚ(ζ₈₄)` has normalized trace
  in `[9 / 4, 7 / 3)`.

## Implementation notes

"Real" is expressed as `IsTotallyReal β`; for elements of an abelian extension of `ℚ` the two
notions agree. The corollary is stated for `β` up to sign, which the paper leaves implicit.
-/

public section

open scoped BigOperators ComplexConjugate Real Polynomial
open Complex Polynomial Finset

namespace Papers.arxiv_1004_0665

attribute [local instance] Complex.isCyclotomicExtension_cyclotomicIntermediateField

/-! ### Galois automorphisms of `ℚ(ζ₄₂₀)` and conjugacy lemmas -/

/-- The Chinese remainder isomorphism `(ZMod 420)ˣ ≃* (ZMod 5)ˣ × (ZMod 84)ˣ`. -/
noncomputable def unitsCrt420 : (ZMod 420)ˣ ≃* (ZMod 5)ˣ × (ZMod 84)ˣ :=
  (Units.mapEquiv (ZMod.chineseRemainder (by norm_num : Nat.Coprime 5 84)).toMulEquiv).trans
    MulEquiv.prodUnits

/-- The unit of `ZMod 420` congruent to `k` modulo `5` and to `v` modulo `84`. The corresponding
automorphism of `ℚ(ζ₄₂₀)` acts as `k` on `ζ₅` and as `v` on `ℚ(ζ₈₄)`. -/
noncomputable def crtUnit420 (k : (ZMod 5)ˣ) (v : (ZMod 84)ˣ) : (ZMod 420)ˣ :=
  unitsCrt420.symm (k, v)

lemma crtUnit420_mod_five (k : (ZMod 5)ˣ) (v : (ZMod 84)ˣ) :
    ((crtUnit420 k v : ZMod 420).val) ≡ (k : ZMod 5).val [MOD 5] := by
  have h1 : ((((crtUnit420 k v : ZMod 420).val : ℕ) : ZMod 5)) = (k : ZMod 5) := by
    have h := congr_arg (fun p => (p.fst : ZMod 5)) (unitsCrt420.apply_symm_apply (k, v))
    have hlhs : (unitsCrt420 (crtUnit420 k v)).fst.val =
        (((crtUnit420 k v : ZMod 420).val : ℕ) : ZMod 5) := by
      -- Unfold `unitsCrt420` via `ZMod.chineseRemainder` on the first component.
      change (ZMod.chineseRemainder (by norm_num : Nat.Coprime 5 84)
        (crtUnit420 k v : ZMod 420)).fst = _
      rw [ZMod.chineseRemainder, RingEquiv.coe_mk, Equiv.coe_fn_mk, ZMod.castHom_apply,
        ZMod.cast_eq_val]
      simp
    exact hlhs.symm.trans h
  rw [← ZMod.natCast_eq_natCast_iff]
  simpa [ZMod.natCast_zmod_val] using h1

lemma crtUnit420_mod_84 (k : (ZMod 5)ˣ) (v : (ZMod 84)ˣ) :
    ((crtUnit420 k v : ZMod 420).val) ≡ (v : ZMod 84).val [MOD 84] := by
  have h2 : ((((crtUnit420 k v : ZMod 420).val : ℕ) : ZMod 84)) = (v : ZMod 84) := by
    have h := congr_arg (fun p => (p.snd : ZMod 84)) (unitsCrt420.apply_symm_apply (k, v))
    have hlhs : (unitsCrt420 (crtUnit420 k v)).snd.val =
        (((crtUnit420 k v : ZMod 420).val : ℕ) : ZMod 84) := by
      -- Unfold `unitsCrt420` via `ZMod.chineseRemainder` on the second component.
      change (ZMod.chineseRemainder (by norm_num : Nat.Coprime 5 84)
        (crtUnit420 k v : ZMod 420)).snd = _
      rw [ZMod.chineseRemainder, RingEquiv.coe_mk, Equiv.coe_fn_mk, ZMod.castHom_apply,
        ZMod.cast_eq_val]
      simp
    exact hlhs.symm.trans h
  rw [← ZMod.natCast_eq_natCast_iff]
  simpa [ZMod.natCast_zmod_val] using h2

/-- The automorphism of `ℚ(ζ₄₂₀)` attached to `crtUnit420 k v` restricts to the automorphism of
`ℚ(ζ₈₄)` attached to `v`. -/
lemma cHom420_crt_apply_84 (k : (ZMod 5)ˣ) (v : (ZMod 84)ˣ) {x : ℂ}
    (hx : x ∈ Complex.cyclotomicIntermediateField 84) :
    Complex.cyclotomicRingHom 420 (crtUnit420 k v) x = Complex.cyclotomicRingHom 84 v x :=
  cyclotomicRingHom_eq_of_dvd (by norm_num : 84 ∣ 420) (crtUnit420 k v) v
    (crtUnit420_mod_84 k v) hx

/-- The automorphism of `ℚ(ζ₄₂₀)` attached to `crtUnit420 k v` sends `ζ₅ ^ m` to
`ζ₅ ^ (k * m)`. -/
lemma cHom420_crt_zeta5_pow (k : (ZMod 5)ˣ) (v : (ZMod 84)ˣ) (m : ℕ) :
    Complex.cyclotomicRingHom 420 (crtUnit420 k v) (zeta 5 ^ m) =
      zeta 5 ^ ((k : ZMod 5).val * m) := by
  have h5m : zeta 5 ^ m ∈ Complex.cyclotomicIntermediateField 5 :=
    pow_mem zeta_mem_cyclotomicIntermediateField m
  rw [cyclotomicRingHom_eq_of_dvd (by norm_num : 5 ∣ 420) (crtUnit420 k v) k
    (crtUnit420_mod_five k v) h5m, cyclotomicRingHom_zeta_pow, ← zeta_pow_mod]

lemma cHom420_crt_zeta5 (k : (ZMod 5)ˣ) (v : (ZMod 84)ˣ) :
    Complex.cyclotomicRingHom 420 (crtUnit420 k v) (zeta 5) = zeta 5 ^ (k : ZMod 5).val := by
  simpa using cHom420_crt_zeta5_pow k v 1

lemma mem_420_of_mem_84 {x : ℂ} (hx : x ∈ Complex.cyclotomicIntermediateField 84) :
    x ∈ Complex.cyclotomicIntermediateField 420 :=
  Complex.cyclotomicIntermediateField_le_of_dvd (n := 420) (m := 84) (by norm_num)
    ⟨5, by norm_num⟩ hx

lemma zeta5_mem_420 : zeta 5 ∈ Complex.cyclotomicIntermediateField 420 :=
  Complex.cyclotomicIntermediateField_le_of_dvd (n := 420) (m := 5) (by norm_num)
    ⟨84, by norm_num⟩ zeta_mem_cyclotomicIntermediateField

lemma cHom_mem_cyclotomic {N : ℕ} [NeZero N] (u : (ZMod N)ˣ) {x : ℂ}
    (hx : x ∈ Complex.cyclotomicIntermediateField N) :
    Complex.cyclotomicRingHom N u x ∈ Complex.cyclotomicIntermediateField N := by
  rw [Complex.cyclotomicRingHom_apply, Complex.cyclotomicRingEquiv_coe N u ⟨x, hx⟩]
  exact (Complex.cyclotomicSubfieldAut N u ⟨x, hx⟩).property

lemma cHom_one_apply {N : ℕ} [NeZero N] {x : ℂ}
    (hx : x ∈ Complex.cyclotomicIntermediateField N) :
    Complex.cyclotomicRingHom N 1 x = x := by
  rw [Complex.cyclotomicRingHom_apply, Complex.cyclotomicRingEquiv_coe N 1 ⟨x, hx⟩]
  simp [Complex.cyclotomicSubfieldAut]

/-- A ring endomorphism of `ℂ` does not increase `numRoots` of a cyclotomic integer. -/
lemma numRoots_map_le (f : ℂ →+* ℂ) {β : ℂ} (hβ : IsCyclotomicInt β) :
    numRoots (f β) ≤ numRoots β := by
  obtain ⟨g, hg, hsum⟩ := numRoots_mem_of_isCyclotomicInt hβ
  refine numRoots_le_of_eq_sum (fun i => f (g i)) (fun i => ?_) ?_
  · obtain ⟨n, hn, hpow⟩ := isRootOfUnity_iff.mp (hg i)
    exact isRootOfUnity_iff.mpr ⟨n, hn, by rw [← map_pow, hpow, map_one]⟩
  · conv_lhs => rw [hsum]
    rw [map_sum]

/-- Cyclotomic automorphisms preserve the house. -/
lemma cHom_preserves_house {N : ℕ} [NeZero N] (u : (ZMod N)ˣ) {β : ℂ}
    (hβ : IsAlgebraic ℚ β) : house (Complex.cyclotomicRingHom N u β) = house β :=
  (house_eq_of_isGaloisConjugate (isGaloisConjugate_cyclotomicRingHom u hβ)).symm

/-- Cyclotomic automorphisms preserve the normalized trace. -/
lemma cHom_preserves_normTrace {N : ℕ} [NeZero N] (u : (ZMod N)ˣ) {β : ℂ}
    (hβ : IsAlgebraic ℚ β) : normTrace (Complex.cyclotomicRingHom N u β) = normTrace β :=
  (normTrace_eq_of_isGaloisConjugate (isGaloisConjugate_cyclotomicRingHom u hβ)).symm

/-- Cyclotomic automorphisms of `ℚ(ζ_N)` preserve `numRoots` of integers of `ℚ(ζ_N)`. -/
lemma cHom_preserves_numRoots {N : ℕ} [NeZero N] (hN : 0 < N) (u : (ZMod N)ˣ) {β : ℂ}
    (hint : IsIntegral ℤ β) (hmem : β ∈ Complex.cyclotomicIntermediateField N) :
    numRoots (Complex.cyclotomicRingHom N u β) = numRoots β := by
  rw [Complex.cyclotomicRingHom_apply]
  exact numRoots_map_ringEquiv (isCyclotomicInt_iff.mpr ⟨hint, N, hN, hmem⟩)
    (Complex.cyclotomicRingEquiv N u)

/-- If `α` is Galois conjugate to `β`, then `-α` is Galois conjugate to `-β`. -/
lemma isGaloisConjugate_neg_local {α β : ℂ} (h : IsGaloisConjugate α β) :
    IsGaloisConjugate (-α) (-β) := by
  obtain ⟨hα0, hmp⟩ := isGaloisConjugate_iff.mp h
  have hα : IsAlgebraic ℚ (-α) := hα0.neg
  refine isGaloisConjugate_iff.mpr ⟨hα, ?_⟩
  have hmem : -β ∈ (minpoly ℚ (-α)).rootSet ℂ := by
    rw [mem_rootSet_of_ne (minpoly.ne_zero hα.isIntegral)]
    have hcomp : Polynomial.aeval α ((minpoly ℚ (-α)).comp (-Polynomial.X)) = 0 := by
      rw [Polynomial.aeval_comp, Polynomial.aeval_neg, Polynomial.aeval_X, minpoly.aeval]
    have hdvd : minpoly ℚ α ∣ (minpoly ℚ (-α)).comp (-Polynomial.X) := minpoly.dvd ℚ α hcomp
    rw [hmp] at hdvd
    have h0 : Polynomial.aeval β ((minpoly ℚ (-α)).comp (-Polynomial.X)) = 0 :=
      Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero hdvd (minpoly.aeval ℚ β)
    simpa [Polynomial.aeval_comp] using h0
  exact (isGaloisConjugate_iff.mp ((isGaloisConjugate_iff_mem_rootSet hα).mpr hmem)).right

/-- `ConjFourExceptions` is invariant under Galois conjugation. -/
lemma conjFourExceptions_of_isGaloisConjugate {α β : ℂ} (h : IsGaloisConjugate α β)
    (he : ConjFourExceptions β) : ConjFourExceptions α := by
  rw [conjFourExceptions_iff] at he ⊢
  have hneg := isGaloisConjugate_neg_local h
  rcases he with (h1 | h1) | (h1 | h1) | (h1 | h1) | (h1 | h1)
  · exact Or.inl (Or.inl (h.trans h1))
  · exact Or.inl (Or.inr (hneg.trans h1))
  · exact Or.inr (Or.inl (Or.inl (h.trans h1)))
  · exact Or.inr (Or.inl (Or.inr (hneg.trans h1)))
  · exact Or.inr (Or.inr (Or.inl (Or.inl (h.trans h1))))
  · exact Or.inr (Or.inr (Or.inl (Or.inr (hneg.trans h1))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (h.trans h1))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (hneg.trans h1))))

lemma conjFourExceptions_neg_iff (β : ℂ) : ConjFourExceptions (-β) ↔ ConjFourExceptions β := by
  simp only [conjFourExceptions_iff, neg_neg, or_comm]

/-- For every `a : Fin 84` there is a unit `u` of `ZMod 84` with `u * a ≡ gcd a 84 [MOD 84]`. -/
lemma exists_unit_mul_eq_gcd_84 (a : Fin 84) :
    ∃ u : (ZMod 84)ˣ, ((u : ZMod 84).val * a.val) % 84 = Nat.gcd a.val 84 % 84 := by
  let us : List ℕ := [1, 5, 11, 13, 17, 19, 23, 25, 29, 31, 37, 41,
    43, 47, 53, 55, 59, 61, 65, 67, 71, 73, 79, 83]
  have hcop : ∀ n ∈ us, Nat.Coprime n 84 ∧ n < 84 := by decide
  have hex : ∀ x : Fin 84, us.any (fun n => n * x.val % 84 == Nat.gcd x.val 84 % 84) = true := by
    decide
  obtain ⟨n, hn_mem, hn_eq⟩ := List.any_eq_true.mp (hex a)
  obtain ⟨hnc, hnlt⟩ := hcop n hn_mem
  refine ⟨ZMod.unitOfCoprime n hnc, ?_⟩
  rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast, Nat.mod_eq_of_lt hnlt]
  exact beq_iff_eq.mp hn_eq

lemma zeta84_pow_42_cases : zeta 84 ^ 42 = -1 := by
  have := neg_one_eq_zeta_even 42 (by norm_num); simpa using this.symm

lemma zeta5_sum_zero : 1 + zeta 5 + zeta 5 ^ 2 + zeta 5 ^ 3 + zeta 5 ^ 4 = 0 := by
  have h := sum_zeta_prime_eq_zero (by decide : Nat.Prime 5)
  simp only [Fin.sum_univ_five, Fin.val_zero, Fin.val_one, pow_zero, pow_one] at h
  simpa [add_assoc] using h

/-- `√5 ∉ ℚ(ζ₈₄)`: no `z ∈ ℚ(ζ₈₄)` satisfies `z ^ 2 = 5`. -/
lemma sq_ne_five_of_mem_84 {z : ℂ} (hz : z ∈ Complex.cyclotomicIntermediateField 84) :
    z ^ 2 ≠ 5 := by
  intro hsq
  set w : ℂ := 2 * (zeta 5 + zeta 5 ^ 4) + 1
  have hw_sq : w ^ 2 = 5 := by
    have h5 := zeta_pow_self 5
    have h0 := zeta5_sum_zero
    dsimp only [w]
    linear_combination (4 * zeta 5 ^ 3 + 8) * h5 + 4 * h0
  have hzw : z = w ∨ z = -w := sq_eq_sq_iff_eq_or_eq_neg.mp (hsq.trans hw_sq.symm)
  let k2 : (ZMod 5)ˣ := ZMod.unitOfCoprime 2 (by norm_num)
  have hk2_val : (k2 : ZMod 5).val = 2 := by
    rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast]
  set σ := Complex.cyclotomicRingHom 420 (crtUnit420 k2 1)
  have hσz : σ z = z := by
    dsimp only [σ]; rw [cHom420_crt_apply_84 k2 1 hz, cHom_one_apply hz]
  have hσw : σ w = -w := by
    dsimp only [σ, w]
    rw [map_add, map_mul, map_add, map_ofNat, map_one, cHom420_crt_zeta5, cHom420_crt_zeta5_pow,
      hk2_val]
    have h8 : zeta 5 ^ (2 * 4) = zeta 5 ^ 3 := by
      rw [zeta_pow_mod 5 8]
    rw [h8]
    linear_combination 2 * zeta5_sum_zero
  have hneg : z = -z := by
    rcases hzw with rfl | rfl
    · exact hσz.symm.trans hσw
    · rw [map_neg, hσw] at hσz; exact hσz.symm
  have hz0 : z = 0 := by
    have : (2 : ℂ) * z = 0 := by linear_combination hneg
    exact (mul_eq_zero.mp this).resolve_left (by norm_num)
  rw [hz0] at hsq; norm_num at hsq

private lemma not_conj_exc2_of_mem_84 {β : ℂ} (hmem : β ∈ Complex.cyclotomicIntermediateField 84) :
    ¬ (IsGaloisConjugate β (exc2 : ℂ) ∨ IsGaloisConjugate (-β) (exc2 : ℂ)) := by
  have he2 : (exc2 : ℂ) ^ 2 = 5 := by
    rw [exc2_def]; exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have hkill : ∀ x : ℂ, x ∈ Complex.cyclotomicIntermediateField 84 →
      ¬ IsGaloisConjugate x (exc2 : ℂ) := by
    intro x hx hconj
    have hP : Polynomial.aeval (exc2 : ℂ) ((Polynomial.X : ℚ[X]) ^ 2 - 5) = 0 := by
      simp only [map_sub, map_pow, Polynomial.aeval_X, map_ofNat, he2, sub_self]
    have hdvd : minpoly ℚ (exc2 : ℂ) ∣ (Polynomial.X : ℚ[X]) ^ 2 - 5 := minpoly.dvd ℚ _ hP
    rw [← (isGaloisConjugate_iff.mp hconj).right] at hdvd
    have hx0 : Polynomial.aeval x ((Polynomial.X : ℚ[X]) ^ 2 - 5) = 0 :=
      Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero hdvd (minpoly.aeval ℚ x)
    simp only [map_sub, map_pow, Polynomial.aeval_X, map_ofNat] at hx0
    exact sq_ne_five_of_mem_84 hx (sub_eq_zero.mp hx0)
  rintro (h | h)
  · exact hkill β hmem h
  · exact hkill (-β) (neg_mem hmem) h

private lemma not_conj_exc4_of_mem_84 {β : ℂ} (hmem : β ∈ Complex.cyclotomicIntermediateField 84) :
    ¬ (IsGaloisConjugate β (exc4 : ℂ) ∨ IsGaloisConjugate (-β) (exc4 : ℂ)) := by
  have he4 : ((exc4 : ℂ) ^ 2 - 3) ^ 2 = 5 := by
    rw [exc4_def]
    have hreal : (((1 + Real.sqrt 5) / Real.sqrt 2) ^ 2 - 3) ^ 2 = 5 := by
      have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
      have h2ne : Real.sqrt 2 ≠ 0 := by positivity
      field_simp [h2ne]; nlinarith
    exact_mod_cast hreal
  have hkill : ∀ x : ℂ, x ∈ Complex.cyclotomicIntermediateField 84 →
      ¬ IsGaloisConjugate x (exc4 : ℂ) := by
    intro x hx hconj
    set P : ℚ[X] := (Polynomial.X ^ 2 - 3) ^ 2 - 5
    have hP : Polynomial.aeval (exc4 : ℂ) P = 0 := by
      simp only [P, map_sub, map_pow, Polynomial.aeval_X, map_ofNat, he4, sub_self]
    have hdvd : minpoly ℚ (exc4 : ℂ) ∣ P := minpoly.dvd ℚ _ hP
    rw [← (isGaloisConjugate_iff.mp hconj).right] at hdvd
    have hx0 : Polynomial.aeval x P = 0 :=
      Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero hdvd (minpoly.aeval ℚ x)
    simp only [P, map_sub, map_pow, Polynomial.aeval_X, map_ofNat] at hx0
    have hmem2 : x ^ 2 - 3 ∈ Complex.cyclotomicIntermediateField 84 :=
      sub_mem (pow_mem hx 2) (by exact_mod_cast intCast_mem_cyclotomic 84 3)
    exact sq_ne_five_of_mem_84 hmem2 (sub_eq_zero.mp hx0)
  rintro (h | h)
  · exact hkill β hmem h
  · exact hkill (-β) (neg_mem hmem) h

/-! ### Corollary 7.0.10 and a lower bound for the house when `numRoots α ≥ 3` -/

/-- **Corollary 7.0.10.** Let `β` be a totally real cyclotomic integer in `ℚ(ζ₈₄)` with
`house β < 76 / 33`. Then `numRoots β ≤ 2`, or one of `β`, `-β` is Galois conjugate to
`exc1 = (√3 + √7) / 2` or to `exc3 = 1 + 2 cos (2π / 7)`. The paper does not mention the sign,
which is needed (for instance for `β = -(1 + 2 cos (2π / 7))`). -/
theorem field84_real_classification_of_house_lt {β : ℂ} (hβ : IsCyclotomicInt β)
    (hreal : IsTotallyReal β)
    (hmem : β ∈ Complex.cyclotomicIntermediateField 84) (hhouse : house β < 76 / 33) :
    numRoots β ≤ 2 ∨
    (IsGaloisConjugate β (exc1 : ℂ) ∨ IsGaloisConjugate (-β) (exc1 : ℂ)) ∨
    (IsGaloisConjugate β (exc3 : ℂ) ∨ IsGaloisConjugate (-β) (exc3 : ℂ)) := by
  by_cases h2 : numRoots β ≤ 2
  · exact Or.inl h2
  have h3 : 3 ≤ numRoots β := by omega
  rcases normTrace_lt_of_house_lt hβ.isIntegral hreal hhouse with h4 | h5 | hM
  · exfalso
    have hpm : β = 2 ∨ β = -2 := by
      have : β ^ 2 = (2 : ℂ) ^ 2 := by rw [h4]; norm_num
      exact sq_eq_sq_iff_eq_or_eq_neg.mp this
    rcases hpm with rfl | rfl
    · have : numRoots (2 : ℂ) ≤ 2 := by
        simpa [one_add_one_eq_two] using numRoots_le_two_of_add isRootOfUnity_one isRootOfUnity_one
      omega
    · have : numRoots (-2 : ℂ) ≤ 2 := by
        have hneg : (-2 : ℂ) = (-1 : ℂ) + (-1 : ℂ) := by ring
        rw [hneg]
        exact numRoots_le_two_of_add isRootOfUnity_neg_one isRootOfUnity_neg_one
      omega
  · exact False.elim (sq_ne_five_of_mem_84 hmem h5)
  · have h5le : numRoots β ≤ 5 :=
      (field84_normTrace_ge_or_numRoots_le_five hβ.isIntegral hmem).resolve_left (not_le.mpr hM)
    have hcu : ConjFourExceptions β :=
      (conjFourExceptions_or_le_house hβ hreal h3 h5le).resolve_right (not_le.mpr hhouse)
    rw [conjFourExceptions_iff] at hcu
    rcases hcu with h1 | h2' | h3' | h4'
    · exact Or.inr (Or.inl h1)
    · exact False.elim (not_conj_exc2_of_mem_84 hmem h2')
    · exact Or.inr (Or.inr h3')
    · exact False.elim (not_conj_exc4_of_mem_84 hmem h4')

/-- `(√3 + √7) / 2 > 2.188`. -/
lemma exc1_gt_2188 : (2188 / 1000 : ℝ) < exc1 := by
  rw [exc1_def]
  have h3 : (1732 / 1000 : ℝ) < Real.sqrt 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1732 / 1000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h7 : (2645 / 1000 : ℝ) < Real.sqrt 7 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2645 / 1000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

/-- `1 + 2 cos (2π / 7)` is a root of `x ^ 3 - 2 * x ^ 2 - x + 1`. -/
lemma exc3_cubic : (exc3 : ℝ) ^ 3 - 2 * exc3 ^ 2 - exc3 + 1 = 0 := by
  have h7 : 1 + zeta 7 + zeta 7 ^ 2 + zeta 7 ^ 3 + zeta 7 ^ 4 + zeta 7 ^ 5 + zeta 7 ^ 6 = 0 := by
    have h := sum_zeta_prime_eq_zero (by decide : Nat.Prime 7)
    simp only [Fin.sum_univ_seven, Fin.val_zero, Fin.val_one, pow_zero, pow_one] at h
    simpa [add_assoc] using h
  have hinv : (zeta 7)⁻¹ = zeta 7 ^ 6 := by
    apply inv_eq_of_mul_eq_one_right
    rw [← pow_succ', zeta_pow_self]
  have he3c : (exc3 : ℂ) = 1 + zeta 7 + zeta 7 ^ 6 := by
    have h1 := zeta_pow_add_inv (N := 7) (by norm_num) 1
    simp only [pow_one, Nat.cast_one, mul_one, hinv] at h1
    rw [exc3_def, Complex.ofReal_add, Complex.ofReal_one]
    have h1' : zeta 7 + zeta 7 ^ 6 = ((2 * Real.cos (2 * Real.pi / 7) : ℝ) : ℂ) := by
      simpa using h1
    rw [← h1']; ring
  have hpoly : (exc3 : ℂ) ^ 3 - 2 * (exc3 : ℂ) ^ 2 - (exc3 : ℂ) + 1 = 0 := by
    rw [he3c]
    have hz7 : zeta 7 ^ 7 = 1 := zeta_pow_self 7
    linear_combination (zeta 7 ^ 11 + 3 * zeta 7 ^ 6 + zeta 7 ^ 5 + zeta 7 ^ 4 +
      3 * zeta 7 + 2) * hz7 + h7
  exact_mod_cast hpoly

/-- Every real root of `x ^ 3 - 2 * x ^ 2 - x + 1` is either larger than `2.246` or of absolute
value less than `0.81`. -/
lemma cubic_exc3_roots_dichotomy {x : ℝ} (h : x ^ 3 - 2 * x ^ 2 - x + 1 = 0) :
    (2246 / 1000 : ℝ) < x ∨ |x| < 81 / 100 := by
  by_cases hgt : (2 : ℝ) < x
  · left
    by_contra hle; push Not at hle
    have hval : x ^ 3 - 2 * x ^ 2 - x + 1 < 0 := by
      have hf : x ^ 3 - 2 * x ^ 2 - x + 1 =
          (x - 2246 / 1000) * (x ^ 2 + (246 / 1000) * x - 447484 / 1000000) -
          5049064 / 1000000000 := by ring
      have hpos : 0 < x ^ 2 + (246 / 1000 : ℝ) * x - 447484 / 1000000 := by nlinarith
      nlinarith
    linarith
  · right
    push Not at hgt
    rw [abs_lt]
    constructor
    · by_contra hle; push Not at hle
      have hf : x ^ 3 - 2 * x ^ 2 - x + 1 =
          (x + 81 / 100) * (x ^ 2 - (281 / 100) * x + 12761 / 10000) - 33641 / 1000000 := by ring
      have hpos : 0 < x ^ 2 - (281 / 100 : ℝ) * x + 12761 / 10000 := by nlinarith
      nlinarith
    · by_contra hge; push Not at hge
      have hval : x ^ 3 - 2 * x ^ 2 - x + 1 < 0 := by
        have h1 : x ^ 3 - 2 * x ^ 2 - x + 1 = (x - 2) * (x ^ 2 - 1) - 1 := by ring
        by_cases hx1 : 1 ≤ x
        · have hsq : 0 ≤ x ^ 2 - 1 := by nlinarith
          have hmul : (x - 2) * (x ^ 2 - 1) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hsq
          linarith
        · push Not at hx1
          have h2 : x ^ 3 - 2 * x ^ 2 - x + 1 =
              (x - 81 / 100) * (x ^ 2 - (119 / 100) * x - 19639 / 10000) - 590759 / 1000000 := by
            ring
          have hneg : x ^ 2 - (119 / 100 : ℝ) * x - 19639 / 10000 < 0 := by nlinarith
          nlinarith
      linarith

/-- `1 + 2 cos (2π / 7) > 2.246`. -/
lemma exc3_gt_2246 : (2246 / 1000 : ℝ) < exc3 := by
  have hgt2 : (2 : ℝ) < exc3 := by
    rw [exc3_def]
    have hlt : 2 * Real.pi / 7 < Real.pi / 3 := by linarith [Real.pi_pos]
    have hcos : Real.cos (Real.pi / 3) < Real.cos (2 * Real.pi / 7) :=
      Real.strictAntiOn_cos ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hlt
    rw [Real.cos_pi_div_three] at hcos
    linarith
  rcases cubic_exc3_roots_dichotomy exc3_cubic with h | h
  · exact h
  · exfalso; rw [abs_lt] at h; linarith

/-- A totally real cyclotomic integer `α` in `ℚ(ζ₈₄)` with `numRoots α ≥ 3` has
`house α > 2.188`. This combines Corollary 7.0.10 with the values of the two exceptions. -/
lemma house_gt_of_three_le_numRoots_84 {α : ℂ} (hα : IsCyclotomicInt α) (hreal : IsTotallyReal α)
    (hmem : α ∈ Complex.cyclotomicIntermediateField 84) (h3 : 3 ≤ numRoots α) :
    (2188 / 1000 : ℝ) < house α := by
  by_cases hh : house α < 76 / 33
  · rcases field84_real_classification_of_house_lt hα hreal hmem hh with hle2 | (h1 | h1) |
        (h3' | h3')
    · omega
    · rw [house_eq_of_isGaloisConjugate h1]
      have hge := self_norm_le_house h1.isAlgebraic_right
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [exc1_gt_2188])] at hge
      linarith [exc1_gt_2188]
    · rw [← house_neg hα, house_eq_of_isGaloisConjugate h1]
      have hge := self_norm_le_house h1.isAlgebraic_right
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [exc1_gt_2188])] at hge
      linarith [exc1_gt_2188]
    · rw [house_eq_of_isGaloisConjugate h3']
      have hge := self_norm_le_house h3'.isAlgebraic_right
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [exc3_gt_2246])] at hge
      linarith [exc3_gt_2246]
    · rw [← house_neg hα, house_eq_of_isGaloisConjugate h3']
      have hge := self_norm_le_house h3'.isAlgebraic_right
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [exc3_gt_2246])] at hge
      linarith [exc3_gt_2246]
  · push Not at hh; linarith

/-! ### Roots of unity and sums of two roots of unity in `ℚ(ζ₈₄)` -/

private lemma exists_unit_mod_84_prime_pow {N p e a : ℕ} (hN : 0 < N) (h84N : 84 ∣ N)
    (hp : p.Prime) (_he : 0 < e) (hpe : p ^ e ∣ N) (hcop : Nat.Coprime a p)
    (h84a : a ≡ 1 [MOD p ^ (Nat.factorization 84 p)]) :
    ∃ u : (ZMod N)ˣ, (u : ZMod N).val ≡ 1 [MOD 84] ∧ (u : ZMod N).val ≡ a [MOD p ^ e] ∧
      ∀ d : ℕ, d ∣ N → Nat.Coprime d p → (u : ZMod N).val ≡ 1 [MOD d] := by
  set v := N.factorization p
  have hv_ge : e ≤ v := by
    have h1 := (hp.pow_dvd_iff_le_factorization hN.ne').mp hpe
    exact h1
  have hpv_dvd : p ^ v ∣ N := Nat.ordProj_dvd N p
  set M' := N / p ^ v
  have hN_eq : p ^ v * M' = N := Nat.mul_div_cancel' hpv_dvd
  have hM'_ndvd : ¬ p ∣ M' := by
    intro hpd
    have h1 : p ^ (v + 1) ∣ N := by
      rw [← hN_eq, pow_succ]; exact mul_dvd_mul_left (p ^ v) hpd
    have := (hp.pow_dvd_iff_le_factorization hN.ne').mp h1
    omega
  have hcop_pvM : Nat.Coprime (p ^ v) M' :=
    (hp.coprime_iff_not_dvd.mpr hM'_ndvd).pow_left v
  rcases Nat.chineseRemainder hcop_pvM a 1 with ⟨cr, hcr_pv, hcr_M'⟩
  have hcop_cr : Nat.Coprime cr N := by
    rw [← hN_eq]
    refine Nat.Coprime.mul_right ?_ ?_
    · rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, hcr_pv, ← Nat.gcd_rec, Nat.gcd_comm]
      exact hcop.pow_right v
    · rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, hcr_M', ← Nat.gcd_rec, Nat.gcd_comm]
      exact Nat.coprime_one_left M'
  have : NeZero N := ⟨hN.ne'⟩
  have hu_mod : ((ZMod.unitOfCoprime cr hcop_cr : ZMod N).val) ≡ cr [MOD N] := by
    rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast]
    exact Nat.mod_modEq cr N
  have hx_pv : ((ZMod.unitOfCoprime cr hcop_cr : ZMod N).val) ≡ a [MOD p ^ v] :=
    (hu_mod.of_dvd hpv_dvd).trans hcr_pv
  have hx_M' : ((ZMod.unitOfCoprime cr hcop_cr : ZMod N).val) ≡ 1 [MOD M'] :=
    (hu_mod.of_dvd ⟨p ^ v, by rw [mul_comm, hN_eq]⟩).trans hcr_M'
  refine ⟨ZMod.unitOfCoprime cr hcop_cr, ?_, hx_pv.of_dvd (Nat.pow_dvd_pow p hv_ge), ?_⟩
  · set g := p ^ (Nat.factorization 84 p)
    set h := 84 / g
    have hg_dvd : g ∣ 84 := Nat.ordProj_dvd 84 p
    have h84_eq : g * h = 84 := Nat.mul_div_cancel' hg_dvd
    have hh_ndvd : ¬ p ∣ h := by
      intro hpd
      have hpow_dvd : p ^ (Nat.factorization 84 p + 1) ∣ 84 := by
        calc p ^ (Nat.factorization 84 p + 1) = g * p := by rw [pow_succ]
          _ ∣ g * h := mul_dvd_mul_left g hpd
          _ = 84 := h84_eq
      have := (hp.pow_dvd_iff_le_factorization (by norm_num)).mp hpow_dvd
      omega
    have hcop_gh : Nat.Coprime g h := (hp.coprime_iff_not_dvd.mpr hh_ndvd).pow_left _
    have hg_le : Nat.factorization 84 p ≤ v :=
      (hp.pow_dvd_iff_le_factorization hN.ne').mp (hg_dvd.trans h84N)
    have hmod_g : ((ZMod.unitOfCoprime cr hcop_cr : ZMod N).val) ≡ 1 [MOD g] :=
      (hx_pv.of_dvd (Nat.pow_dvd_pow p hg_le)).trans h84a
    have hh_dvd_M' : h ∣ M' := by
      have hhN : h ∣ p ^ v * M' := hN_eq.symm ▸ (dvd_trans ⟨g, by rw [mul_comm, h84_eq]⟩ h84N)
      exact ((hp.coprime_iff_not_dvd.mpr hh_ndvd).symm.pow_right v).dvd_of_dvd_mul_left hhN
    have hmod_h : ((ZMod.unitOfCoprime cr hcop_cr : ZMod N).val) ≡ 1 [MOD h] :=
      hx_M'.of_dvd hh_dvd_M'
    rw [← h84_eq]
    exact (Nat.modEq_and_modEq_iff_modEq_mul hcop_gh).mp ⟨hmod_g, hmod_h⟩
  · intro d hd hd_cop
    have hd_M' : d ∣ M' :=
      (hd_cop.pow_right v).dvd_of_dvd_mul_left (hN_eq.symm ▸ hd)
    exact hx_M'.of_dvd hd_M'

private lemma pow_eq_one_iff_dvd_of_min {ω : ℂ} {m : ℕ} (hm : 0 < m) (hpow : ω ^ m = 1)
    (hmin : ∀ k, 0 < k → k < m → ω ^ k ≠ 1) (n : ℕ) : ω ^ n = 1 ↔ m ∣ n := by
  constructor
  · intro hn
    have hrem : ω ^ (n % m) = 1 := by
      have hdiv := Nat.div_add_mod n m
      have h1 : ω ^ (m * (n / m) + n % m) = 1 := by rwa [hdiv]
      rw [pow_add, pow_mul, hpow, one_pow, one_mul] at h1
      exact h1
    by_contra hndvd
    have hpos : 0 < n % m := Nat.pos_of_ne_zero (fun h0 => hndvd (Nat.dvd_of_mod_eq_zero h0))
    exact hmin (n % m) hpos (Nat.mod_lt n hm) hrem
  · rintro ⟨k, rfl⟩
    rw [pow_mul, hpow, one_pow]

private lemma cHom_root_pow {N m : ℕ} [NeZero N] (u : (ZMod N)ˣ) {ω : ℂ}
    (_hm : 0 < m) (hmN : m ∣ N) (hpow : ω ^ m = 1) :
    Complex.cyclotomicRingHom N u ω = ω ^ (u : ZMod N).val := by
  have hωN : ω ^ N = 1 := by
    obtain ⟨c, rfl⟩ := hmN; rw [pow_mul, hpow, one_pow]
  have hprim := Complex.isPrimitiveRoot_exp N (NeZero.ne N)
  obtain ⟨k, hk, hω_eq⟩ := hprim.eq_pow_of_pow_eq_one hωN
  rw [← hω_eq]
  have hzeta : Complex.exp (2 * Real.pi * Complex.I / N) = zeta N :=
    (zeta_def_of_ne_zero (NeZero.ne N)).symm
  rw [hzeta, cyclotomicRingHom_zeta_pow, ← zeta_pow_mod, ← pow_mul, mul_comm]

/-- Every root of unity in `ℚ(ζ₈₄)` is a power of `ζ₈₄`. -/
theorem exists_zeta84_of_isRootOfUnity_mem_84 {ω : ℂ} (hω : IsRootOfUnity ω)
    (hmem : ω ∈ Complex.cyclotomicIntermediateField 84) :
    ∃ k : Fin 84, ω = zeta 84 ^ k.val := by
  classical
  have hω_ex : ∃ n : ℕ, 0 < n ∧ ω ^ n = 1 := isRootOfUnity_iff.mp hω
  set m := Nat.find hω_ex
  obtain ⟨hm_pos, hm_pow⟩ : 0 < m ∧ ω ^ m = 1 := Nat.find_spec hω_ex
  have hm_min : ∀ k, 0 < k → k < m → ω ^ k ≠ 1 := fun k hk hlt h1 =>
    Nat.find_min hω_ex hlt ⟨hk, h1⟩
  set N := 84 * m
  have hN_pos : 0 < N := by positivity
  have : NeZero N := ⟨hN_pos.ne'⟩
  have hmN : m ∣ N := ⟨84, mul_comm 84 m⟩
  have hfix : ∀ u : (ZMod N)ˣ, (u : ZMod N).val ≡ 1 [MOD 84] → (u : ZMod N).val ≡ 1 [MOD m] := by
    intro u hu
    have h1 := cyclotomicRingHom_eq_self_of_mod_one (by exact ⟨m, rfl⟩ : 84 ∣ N) u hu hmem
    rw [cHom_root_pow u hm_pos hmN hm_pow] at h1
    have hpos : 0 < (u : ZMod N).val := by
      by_contra h0; push Not at h0
      have hv0 : (u : ZMod N).val = 0 := by omega
      have : (0 : ℕ) ≡ 1 [MOD 84] := hv0 ▸ hu
      rw [Nat.ModEq] at this; norm_num at this
    have hsub : ω ^ ((u : ZMod N).val - 1) = 1 := by
      have hne : ω ≠ 0 := fun h0 => by rw [h0, zero_pow hm_pos.ne'] at hm_pow; norm_num at hm_pow
      apply mul_left_cancel₀ hne
      rw [mul_one, ← pow_succ', Nat.sub_add_cancel hpos, h1]
    have hdvd : m ∣ (u : ZMod N).val - 1 :=
      (pow_eq_one_iff_dvd_of_min hm_pos hm_pow hm_min _).mp hsub
    exact ((Nat.modEq_iff_dvd' hpos).mpr hdvd).symm
  have hm_dvd : m ∣ 84 := by
    rw [← Nat.factorization_le_iff_dvd hm_pos.ne' (by norm_num)]
    intro p
    by_cases hp : p.Prime
    · by_cases hp2 : p = 2
      · subst hp2
        have h84_2 : (84 : ℕ).factorization 2 = 2 := by
          have : (84 : ℕ) = 2 ^ 2 * 21 := by norm_num
          rw [this, Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
            Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
            Nat.factorization_eq_zero_of_not_dvd (by norm_num : ¬ 2 ∣ 21)]
        rw [h84_2]
        by_contra hgt; push Not at hgt
        have h8m : 2 ^ 3 ∣ m := (Nat.prime_two.pow_dvd_iff_le_factorization hm_pos.ne').mpr hgt
        obtain ⟨u, hu84, hu8, _⟩ := exists_unit_mod_84_prime_pow hN_pos ⟨m, rfl⟩ Nat.prime_two
          (by norm_num) (h8m.trans hmN) (by norm_num : Nat.Coprime 5 2)
          (by rw [h84_2]; norm_num [Nat.ModEq])
        have h1 := (hfix u hu84).of_dvd h8m
        have h51 : (5 : ℕ) ≡ 1 [MOD 8] := hu8.symm.trans h1
        rw [Nat.ModEq] at h51; norm_num at h51
      · by_cases hp3 : p = 3
        · subst hp3
          have h84_3 : (84 : ℕ).factorization 3 = 1 := by
            have : (84 : ℕ) = 3 ^ 1 * 28 := by norm_num
            rw [this, Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
              Nat.Prime.factorization_pow Nat.prime_three, Finsupp.single_eq_same,
              Nat.factorization_eq_zero_of_not_dvd (by norm_num : ¬ 3 ∣ 28)]
          rw [h84_3]
          by_contra hgt; push Not at hgt
          have h9m : 3 ^ 2 ∣ m := (Nat.prime_three.pow_dvd_iff_le_factorization hm_pos.ne').mpr hgt
          obtain ⟨u, hu84, hu9, _⟩ := exists_unit_mod_84_prime_pow hN_pos ⟨m, rfl⟩ Nat.prime_three
            (by norm_num) (h9m.trans hmN) (by norm_num : Nat.Coprime 4 3)
            (by rw [h84_3]; norm_num [Nat.ModEq])
          have h1 := (hfix u hu84).of_dvd h9m
          have h41 : (4 : ℕ) ≡ 1 [MOD 9] := hu9.symm.trans h1
          rw [Nat.ModEq] at h41; norm_num at h41
        · by_cases hp7 : p = 7
          · subst hp7
            have hp7' : Nat.Prime 7 := by decide
            have h84_7 : (84 : ℕ).factorization 7 = 1 := by
              have : (84 : ℕ) = 7 ^ 1 * 12 := by norm_num
              rw [this, Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
                Nat.Prime.factorization_pow hp7', Finsupp.single_eq_same,
                Nat.factorization_eq_zero_of_not_dvd (by norm_num : ¬ 7 ∣ 12)]
            rw [h84_7]
            by_contra hgt; push Not at hgt
            have h49m : 7 ^ 2 ∣ m := (hp7'.pow_dvd_iff_le_factorization hm_pos.ne').mpr hgt
            obtain ⟨u, hu84, hu49, _⟩ := exists_unit_mod_84_prime_pow hN_pos ⟨m, rfl⟩ hp7'
              (by norm_num) (h49m.trans hmN) (by norm_num : Nat.Coprime 8 7)
              (by rw [h84_7]; norm_num [Nat.ModEq])
            have h1 := (hfix u hu84).of_dvd h49m
            have h81 : (8 : ℕ) ≡ 1 [MOD 49] := hu49.symm.trans h1
            rw [Nat.ModEq] at h81; norm_num at h81
          · have hndvd84 : ¬ p ∣ 84 := by
              intro hpd
              have h84f : (84 : ℕ) = 2 * 2 * 3 * 7 := by norm_num
              rw [h84f] at hpd
              rcases hp.dvd_mul.mp hpd with h1 | h7
              · rcases hp.dvd_mul.mp h1 with h2 | h3
                · rcases hp.dvd_mul.mp h2 with h | h
                  · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
                  · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
                · exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h3)
              · exact hp7 ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h7)
            have h84_p : (84 : ℕ).factorization p = 0 :=
              Nat.factorization_eq_zero_of_not_dvd hndvd84
            rw [h84_p]
            by_contra hgt; push Not at hgt
            have hpm : p ^ 1 ∣ m := (hp.pow_dvd_iff_le_factorization hm_pos.ne').mpr hgt
            have hcop2p : Nat.Coprime 2 p :=
              (hp.coprime_iff_not_dvd.mpr (fun h => hp2
                ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))).symm
            obtain ⟨u, hu84, hup, _⟩ := exists_unit_mod_84_prime_pow hN_pos ⟨m, rfl⟩ hp
              (by norm_num) (hpm.trans hmN) hcop2p
              (by rw [h84_p, pow_zero]; exact Nat.modEq_one)
            have h1 := (hfix u hu84).of_dvd hpm
            have h21 : (2 : ℕ) ≡ 1 [MOD p] := by simpa using hup.symm.trans h1
            have hp1 : p ∣ 1 := by
              simpa using (Nat.modEq_iff_dvd' (by norm_num : 1 ≤ 2)).mp h21.symm
            exact hp.not_dvd_one hp1
    · rw [Nat.factorization_eq_zero_of_not_prime m hp]; exact Nat.zero_le _
  have hω84 : ω ^ 84 = 1 := by
    obtain ⟨c, hc⟩ := hm_dvd; rw [hc, pow_mul, hm_pow, one_pow]
  have hprim := Complex.isPrimitiveRoot_exp 84 (by norm_num)
  obtain ⟨k, hk, hω_eq⟩ := hprim.eq_pow_of_pow_eq_one hω84
  exact ⟨⟨k, hk⟩, by rw [← hω_eq, zeta_def_of_ne_zero (by norm_num)]⟩

private lemma unit_circle_sum_unique {a b w : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hw : ‖w‖ = 1) (hw2 : ‖a + b - w‖ = 1) (hne : a + b ≠ 0) : w = a ∨ w = b := by
  have hsq : ∀ z : ℂ, ‖z‖ = 1 → z * star z = 1 := by
    intro z hz
    have h := Complex.normSq_eq_norm_sq z
    rw [hz, one_pow] at h
    have h2 : z * star z = (Complex.normSq z : ℂ) := by rw [Complex.star_def, Complex.mul_conj]
    rw [h2, h, Complex.ofReal_one]
  have ha1 := hsq a ha
  have hb1 := hsq b hb
  have hw1 := hsq w hw
  have hsub1 := hsq (a + b - w) hw2
  have hprod : (w - a) * (w - b) * star (a + b) = 0 := by
    rw [star_sub, star_add] at hsub1
    rw [star_add]
    linear_combination -w * hsub1 + (w - a - b) * hw1 + a * hb1 + b * ha1
  rcases mul_eq_zero.mp hprod with hwa | hs
  · rcases mul_eq_zero.mp hwa with h1 | h2
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (sub_eq_zero.mp h2)
  · exact False.elim (hne (by simpa using congr_arg star hs))

private lemma field84_zeta84_14_add_70 : zeta 84 ^ 14 + zeta 84 ^ 70 = 1 := by
  have h14 : zeta 84 ^ 14 = zeta 6 := by
    simpa using (zeta_mul_pow_left_field (a := 14) (b := 6) (by norm_num) (by norm_num))
  have h70 : zeta 84 ^ 70 = zeta 6 ^ 5 := by
    rw [show (70 : ℕ) = 14 * 5 by norm_num, pow_mul, h14]
  rw [h14, h70]
  have h3 : zeta 6 ^ 3 = -1 := by
    have := neg_one_eq_zeta_even 3 (by norm_num); simpa using this.symm
  have h2' : zeta 6 ^ 2 = zeta 3 := by
    simpa using (zeta_mul_pow_left_field (a := 2) (b := 3) (by norm_num) (by norm_num))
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

private lemma field84_dvd_168_of_sq_fix {N m₁ : ℕ} (hN_pos : 0 < N)
    (h84N : 84 ∣ N) (hm₁_pos : 0 < m₁) (hm₁N : m₁ ∣ N)
    (hsq_fix : ∀ u : (ZMod N)ˣ, (u : ZMod N).val ≡ 1 [MOD 84] →
      (u : ZMod N).val ^ 2 ≡ 1 [MOD m₁]) : m₁ ∣ 168 := by
  rw [← Nat.factorization_le_iff_dvd hm₁_pos.ne' (by norm_num)]
  intro p
  by_cases hp : p.Prime
  · by_cases hp2 : p = 2
    · subst hp2
      have h168_2 : (168 : ℕ).factorization 2 = 3 := by
        have : (168 : ℕ) = 2 ^ 3 * 21 := by norm_num
        rw [this, Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
          Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
          Nat.factorization_eq_zero_of_not_dvd (by norm_num : ¬ 2 ∣ 21)]
      have h84_2 : (84 : ℕ).factorization 2 = 2 := by
        have : (84 : ℕ) = 2 ^ 2 * 21 := by norm_num
        rw [this, Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
          Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
          Nat.factorization_eq_zero_of_not_dvd (by norm_num : ¬ 2 ∣ 21)]
      rw [h168_2]
      by_contra hgt; push Not at hgt
      have h16m : 2 ^ 4 ∣ m₁ :=
        (Nat.prime_two.pow_dvd_iff_le_factorization hm₁_pos.ne').mpr hgt
      obtain ⟨u, hu84, hu16, _⟩ := exists_unit_mod_84_prime_pow hN_pos h84N Nat.prime_two
        (by norm_num) (h16m.trans hm₁N) (by norm_num : Nat.Coprime 5 2)
        (by rw [h84_2]; norm_num [Nat.ModEq])
      have h1 := (hsq_fix u hu84).of_dvd h16m
      have h25 : (5 ^ 2 : ℕ) ≡ 1 [MOD 16] := (hu16.pow 2).symm.trans h1
      rw [Nat.ModEq] at h25; norm_num at h25
    · by_cases hp3 : p = 3
      · subst hp3
        have h168_3 : (168 : ℕ).factorization 3 = 1 := by
          have : (168 : ℕ) = 3 ^ 1 * 56 := by norm_num
          rw [this, Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
            Nat.Prime.factorization_pow Nat.prime_three, Finsupp.single_eq_same,
            Nat.factorization_eq_zero_of_not_dvd (by norm_num : ¬ 3 ∣ 56)]
        have h84_3 : (84 : ℕ).factorization 3 = 1 := by
          have : (84 : ℕ) = 3 ^ 1 * 28 := by norm_num
          rw [this, Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
            Nat.Prime.factorization_pow Nat.prime_three, Finsupp.single_eq_same,
            Nat.factorization_eq_zero_of_not_dvd (by norm_num : ¬ 3 ∣ 28)]
        rw [h168_3]
        by_contra hgt; push Not at hgt
        have h9m : 3 ^ 2 ∣ m₁ :=
          (Nat.prime_three.pow_dvd_iff_le_factorization hm₁_pos.ne').mpr hgt
        obtain ⟨u, hu84, hu9, _⟩ := exists_unit_mod_84_prime_pow hN_pos h84N Nat.prime_three
          (by norm_num) (h9m.trans hm₁N) (by norm_num : Nat.Coprime 4 3)
          (by rw [h84_3]; norm_num [Nat.ModEq])
        have h1 := (hsq_fix u hu84).of_dvd h9m
        have h16 : (4 ^ 2 : ℕ) ≡ 1 [MOD 9] := (hu9.pow 2).symm.trans h1
        rw [Nat.ModEq] at h16; norm_num at h16
      · by_cases hp7 : p = 7
        · subst hp7
          have hp7' : Nat.Prime 7 := by decide
          have h168_7 : (168 : ℕ).factorization 7 = 1 := by
            have : (168 : ℕ) = 7 ^ 1 * 24 := by norm_num
            rw [this, Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
              Nat.Prime.factorization_pow hp7', Finsupp.single_eq_same,
              Nat.factorization_eq_zero_of_not_dvd (by norm_num : ¬ 7 ∣ 24)]
          have h84_7 : (84 : ℕ).factorization 7 = 1 := by
            have : (84 : ℕ) = 7 ^ 1 * 12 := by norm_num
            rw [this, Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
              Nat.Prime.factorization_pow hp7', Finsupp.single_eq_same,
              Nat.factorization_eq_zero_of_not_dvd (by norm_num : ¬ 7 ∣ 12)]
          rw [h168_7]
          by_contra hgt; push Not at hgt
          have h49m : 7 ^ 2 ∣ m₁ := (hp7'.pow_dvd_iff_le_factorization hm₁_pos.ne').mpr hgt
          obtain ⟨u, hu84, hu49, _⟩ := exists_unit_mod_84_prime_pow hN_pos h84N hp7'
            (by norm_num) (h49m.trans hm₁N) (by norm_num : Nat.Coprime 8 7)
            (by rw [h84_7]; norm_num [Nat.ModEq])
          have h1 := (hsq_fix u hu84).of_dvd h49m
          have h64 : (8 ^ 2 : ℕ) ≡ 1 [MOD 49] := (hu49.pow 2).symm.trans h1
          rw [Nat.ModEq] at h64; norm_num at h64
        · have hndvd : ¬ p ∣ 168 := by
            intro hpd
            have h168f : (168 : ℕ) = 2 * 2 * 2 * 3 * 7 := by norm_num
            rw [h168f] at hpd
            rcases hp.dvd_mul.mp hpd with h1 | h7
            · rcases hp.dvd_mul.mp h1 with h2 | h3
              · rcases hp.dvd_mul.mp h2 with h4 | h5
                · rcases hp.dvd_mul.mp h4 with h | h
                  · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
                  · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
                · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h5)
              · exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h3)
            · exact hp7 ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h7)
          have hndvd84 : ¬ p ∣ 84 := fun h => hndvd (h.trans ⟨2, by norm_num⟩)
          rw [Nat.factorization_eq_zero_of_not_dvd hndvd]
          by_contra hgt; push Not at hgt
          have hpm : p ^ 1 ∣ m₁ := (hp.pow_dvd_iff_le_factorization hm₁_pos.ne').mpr hgt
          have hcop2p : Nat.Coprime 2 p :=
            (hp.coprime_iff_not_dvd.mpr (fun h => hp2
              ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))).symm
          obtain ⟨u, hu84, hup, _⟩ := exists_unit_mod_84_prime_pow hN_pos h84N hp
            (by norm_num) (hpm.trans hm₁N) hcop2p
            (by rw [Nat.factorization_eq_zero_of_not_dvd hndvd84, pow_zero]
                exact Nat.modEq_one)
          have h1 := (hsq_fix u hu84).of_dvd hpm
          have h41 : (2 ^ 2 : ℕ) ≡ 1 [MOD p] := by simpa using (hup.pow 2).symm.trans h1
          have hp3' : p ∣ 3 := by
            simpa using (Nat.modEq_iff_dvd' (by norm_num : 1 ≤ 4)).mp h41.symm
          exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hp3')
  · rw [Nat.factorization_eq_zero_of_not_prime m₁ hp]; exact Nat.zero_le _

private lemma field84_not_eight_dvd_order {N m₁ : ℕ} {ω₁ ω₂ : ℂ}
    (hN_pos : 0 < N) (h84N : 84 ∣ N) (hm₁_pos : 0 < m₁) (hm₁N : m₁ ∣ N)
    (hm₁_pow : ω₁ ^ m₁ = 1) (hm₁_min : ∀ k, 0 < k → k < m₁ → ω₁ ^ k ≠ 1)
    (hne : ω₁ + ω₂ ≠ 0)
    (hact : ∀ u : (ZMod N)ˣ, (u : ZMod N).val ≡ 1 [MOD 84] →
      ω₁ ^ (u : ZMod N).val = ω₁ ∨ ω₁ ^ (u : ZMod N).val = ω₂)
    (hm₁_168 : m₁ ∣ 168) : ¬ 8 ∣ m₁ := by
  intro h8
  obtain ⟨d, hd_eq⟩ := h8
  have hd_dvd : d ∣ 21 := by
    obtain ⟨c, hc⟩ := hm₁_168
    exact ⟨c, by rw [hd_eq] at hc; linarith⟩
  have hd_odd : Nat.Coprime d 2 := by
    have : Nat.Coprime 21 2 := by norm_num
    exact this.coprime_dvd_left hd_dvd
  have h84_2 : (84 : ℕ).factorization 2 = 2 := by
    have : (84 : ℕ) = 2 ^ 2 * 21 := by norm_num
    rw [this, Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd (by norm_num : ¬ 2 ∣ 21)]
  have h8N : 2 ^ 3 ∣ N := dvd_trans ⟨d, by simpa using hd_eq⟩ hm₁N
  obtain ⟨u, hu84, hu8, hud⟩ := exists_unit_mod_84_prime_pow hN_pos h84N Nat.prime_two
    (by norm_num : 0 < 3) h8N (by norm_num : Nat.Coprime 5 2)
    (by rw [h84_2]; norm_num [Nat.ModEq])
  have hu_d : (u : ZMod N).val ≡ 1 [MOD d] :=
    hud d (by rw [hd_eq] at hm₁N; exact dvd_trans ⟨8, by ring⟩ hm₁N) hd_odd
  have hcop_8d : Nat.Coprime 8 d := by
    simpa using (hd_odd.symm.pow_left 3)
  have hmod_m1 : (u : ZMod N).val ≡ 1 + 4 * d [MOD m₁] := by
    rw [hd_eq]
    refine (Nat.modEq_and_modEq_iff_modEq_mul hcop_8d).mp ⟨?_, ?_⟩
    · have hd_odd_mod : d % 2 = 1 := by
        have hnd2 : ¬ 2 ∣ d := fun h => by
          have h1 := Nat.dvd_gcd h (dvd_refl 2)
          rw [hd_odd.gcd_eq_one] at h1; omega
        omega
      have hu8' : (u : ZMod N).val ≡ 5 [MOD 8] := by simpa using hu8
      exact hu8'.trans (by rw [Nat.ModEq]; omega)
    · exact hu_d.trans (by rw [Nat.ModEq]; simp [Nat.add_mod])
  have hhalf : ω₁ ^ (4 * d) = -1 := by
    have hsq' : (ω₁ ^ (4 * d)) ^ 2 = 1 := by
      rw [← pow_mul, show 4 * d * 2 = m₁ by omega, hm₁_pow]
    rcases sq_eq_one_iff.mp hsq' with hpos1 | hneg1
    · exfalso
      have hdpos : 0 < d := by omega
      exact hm₁_min (4 * d) (by omega) (by omega) hpos1
    · exact hneg1
  have hpow_neg : ω₁ ^ (u : ZMod N).val = -ω₁ := by
    have h1 : ω₁ ^ (u : ZMod N).val = ω₁ ^ (1 + 4 * d) := by
      have hmod' : ∀ a b, a ≡ b [MOD m₁] → ω₁ ^ a = ω₁ ^ b := by
        intro a b hab
        rw [show ω₁ ^ a = ω₁ ^ (a % m₁) by
          have := Nat.div_add_mod a m₁
          conv_lhs => rw [← this, pow_add, pow_mul, hm₁_pow, one_pow, one_mul]]
        rw [show ω₁ ^ b = ω₁ ^ (b % m₁) by
          have := Nat.div_add_mod b m₁
          conv_lhs => rw [← this, pow_add, pow_mul, hm₁_pow, one_pow, one_mul]]
        rw [hab]
      exact hmod' _ _ hmod_m1
    rw [h1, pow_add, pow_one, hhalf]; ring
  rcases hact u hu84 with hsame | hswap
  · rw [hpow_neg] at hsame
    have h0 : ω₁ = 0 := by
      have : (2 : ℂ) * ω₁ = 0 := by linear_combination -hsame
      exact (mul_eq_zero.mp this).resolve_left (by norm_num)
    rw [h0, zero_pow hm₁_pos.ne'] at hm₁_pow; norm_num at hm₁_pow
  · rw [hpow_neg] at hswap
    exact hne (by rw [← hswap]; ring)

/-- Every nonzero algebraic integer `α` of `ℚ(ζ₈₄)` with `numRoots α ≤ 2` can be written as
`ζ₈₄ ^ a + ζ₈₄ ^ b`: the two roots of unity can be chosen in `ℚ(ζ₈₄)`. -/
theorem exists_two_zeta84_of_numRoots_le_two_mem_84 {α : ℂ} (hint : IsIntegral ℤ α)
    (hmem : α ∈ Complex.cyclotomicIntermediateField 84) (hne : α ≠ 0) (hle : numRoots α ≤ 2) :
    ∃ a b : Fin 84, α = zeta 84 ^ a.val + zeta 84 ^ b.val := by
  have hα : IsCyclotomicInt α := isCyclotomicInt_iff.mpr ⟨hint, 84, by norm_num, hmem⟩
  have hpos : 0 < numRoots α := numRoots_pos_of_ne_zero hα hne
  have hcases : numRoots α = 1 ∨ numRoots α = 2 := by omega
  rcases hcases with h1 | h2
  · have hru : IsRootOfUnity α := (numRoots_eq_one_iff hα).mp h1
    obtain ⟨r, rfl⟩ := exists_zeta84_of_isRootOfUnity_mem_84 hru hmem
    refine ⟨⟨(r.val + 14) % 84, Nat.mod_lt _ (by norm_num)⟩,
      ⟨(r.val + 70) % 84, Nat.mod_lt _ (by norm_num)⟩, ?_⟩
    simp only [← zeta_pow_mod, pow_add]
    linear_combination -zeta 84 ^ r.val * field84_zeta84_14_add_70
  · obtain ⟨f, hf, hsum⟩ := numRoots_mem_of_isCyclotomicInt hα
    let f' : Fin 2 → ℂ := fun i => f (i.cast h2.symm)
    set ω₁ := f' 0
    set ω₂ := f' 1
    have hα_eq : α = ω₁ + ω₂ := by
      have hsum' : α = ∑ i : Fin 2, f' i := by
        rw [hsum]
        exact (Finset.sum_equiv (Fin.castOrderIso h2.symm).toEquiv
          (fun _ => by simp) (fun _ _ => rfl)).symm
      rw [hsum', Fin.sum_univ_two]
    have hω₁ : IsRootOfUnity ω₁ := hf _
    have hω₂ : IsRootOfUnity ω₂ := hf _
    classical
    have hω₁_ex : ∃ n : ℕ, 0 < n ∧ ω₁ ^ n = 1 := isRootOfUnity_iff.mp hω₁
    set m₁ := Nat.find hω₁_ex
    obtain ⟨hm₁_pos, hm₁_pow⟩ : 0 < m₁ ∧ ω₁ ^ m₁ = 1 := Nat.find_spec hω₁_ex
    have hm₁_min : ∀ k, 0 < k → k < m₁ → ω₁ ^ k ≠ 1 := fun k hk hlt h1 =>
      Nat.find_min hω₁_ex hlt ⟨hk, h1⟩
    obtain ⟨m₂, hm₂_pos, hm₂_pow⟩ := isRootOfUnity_iff.mp hω₂
    set N := 84 * m₁ * m₂
    have hN_pos : 0 < N := by positivity
    have : NeZero N := ⟨hN_pos.ne'⟩
    have hm₁N : m₁ ∣ N := ⟨84 * m₂, by ring⟩
    have hm₂N : m₂ ∣ N := ⟨84 * m₁, by ring⟩
    have h84N : 84 ∣ N := ⟨m₁ * m₂, by ring⟩
    have hnorm1 : ∀ z : ℂ, IsRootOfUnity z → ‖z‖ = 1 := fun z hz => by
      obtain ⟨n, hn, hzn⟩ := isRootOfUnity_iff.mp hz
      have : ‖z‖ ^ n = 1 := by rw [← norm_pow, hzn, norm_one]
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg z) hn.ne').mp this
    have hact : ∀ u : (ZMod N)ˣ, (u : ZMod N).val ≡ 1 [MOD 84] →
        ω₁ ^ (u : ZMod N).val = ω₁ ∨ ω₁ ^ (u : ZMod N).val = ω₂ := by
      intro u hu
      have hfix : Complex.cyclotomicRingHom N u α = α :=
        cyclotomicRingHom_eq_self_of_mod_one h84N u hu hmem
      rw [hα_eq, map_add, cHom_root_pow u hm₁_pos hm₁N hm₁_pow,
        cHom_root_pow u hm₂_pos hm₂N hm₂_pow] at hfix
      have hsub : ω₁ + ω₂ - ω₁ ^ (u : ZMod N).val = ω₂ ^ (u : ZMod N).val := by
        linear_combination -hfix
      refine unit_circle_sum_unique (hnorm1 ω₁ hω₁) (hnorm1 ω₂ hω₂) ?_ ?_ (hα_eq ▸ hne)
      · rw [norm_pow, hnorm1 ω₁ hω₁, one_pow]
      · rw [hsub, norm_pow, hnorm1 ω₂ hω₂, one_pow]
    have hsq_fix : ∀ u : (ZMod N)ˣ, (u : ZMod N).val ≡ 1 [MOD 84] →
        (u : ZMod N).val ^ 2 ≡ 1 [MOD m₁] := by
      intro u hu
      have hω1_sq : ω₁ ^ ((u : ZMod N).val ^ 2) = ω₁ := by
        have h1 := cyclotomicRingHom_eq_self_of_mod_one h84N u hu hmem
        rcases hact u hu with h | h
        · rw [sq, pow_mul, h, h]
        · have hσ2 : ω₂ ^ (u : ZMod N).val = ω₁ := by
            rw [hα_eq, map_add, cHom_root_pow u hm₁_pos hm₁N hm₁_pow,
              cHom_root_pow u hm₂_pos hm₂N hm₂_pow, h] at h1
            linear_combination h1
          rw [sq, pow_mul, h, hσ2]
      have hpos : 0 < (u : ZMod N).val ^ 2 := by
        have hpos1 : 0 < (u : ZMod N).val := by
          by_contra h0; push Not at h0
          have hv0 : (u : ZMod N).val = 0 := by omega
          have : (0 : ℕ) ≡ 1 [MOD 84] := hv0 ▸ hu
          rw [Nat.ModEq] at this; norm_num at this
        positivity
      have hsub : ω₁ ^ ((u : ZMod N).val ^ 2 - 1) = 1 := by
        have hne1 : ω₁ ≠ 0 := fun h0 => by
          rw [h0, zero_pow hm₁_pos.ne'] at hm₁_pow; norm_num at hm₁_pow
        apply mul_left_cancel₀ hne1
        rw [mul_one, ← pow_succ', Nat.sub_add_cancel hpos, hω1_sq]
      exact ((Nat.modEq_iff_dvd' hpos).mpr
        ((pow_eq_one_iff_dvd_of_min hm₁_pos hm₁_pow hm₁_min _).mp hsub)).symm
    have hm₁_168 : m₁ ∣ 168 :=
      field84_dvd_168_of_sq_fix hN_pos h84N hm₁_pos hm₁N hsq_fix
    have hnot8 : ¬ 8 ∣ m₁ :=
      field84_not_eight_dvd_order hN_pos h84N hm₁_pos hm₁N hm₁_pow hm₁_min (hα_eq ▸ hne) hact
        hm₁_168
    have hm₁_dvd : m₁ ∣ 84 := by
      obtain ⟨c, hc⟩ := hm₁_168
      have hc_even : 2 ∣ c := by
        by_contra hodd
        have hcop8c : Nat.Coprime 8 c := by
          have h2c : Nat.Coprime 2 c := Nat.prime_two.coprime_iff_not_dvd.mpr hodd
          simpa using h2c.pow_left 3
        have h8_168 : 8 ∣ m₁ * c := by rw [← hc]; norm_num
        exact hnot8 (hcop8c.dvd_of_dvd_mul_right h8_168)
      obtain ⟨k, rfl⟩ := hc_even
      exact ⟨k, by linarith⟩
    have hω₁_84 : ω₁ ^ 84 = 1 := by
      obtain ⟨c, hc⟩ := hm₁_dvd; rw [hc, pow_mul, hm₁_pow, one_pow]
    have hprim := Complex.isPrimitiveRoot_exp 84 (by norm_num)
    obtain ⟨a, ha, hω₁_eq⟩ := hprim.eq_pow_of_pow_eq_one hω₁_84
    have hω₁_z : ω₁ = zeta 84 ^ a := by rw [← hω₁_eq, zeta_def_of_ne_zero (by norm_num)]
    have hω₂_mem : ω₂ ∈ Complex.cyclotomicIntermediateField 84 := by
      have : ω₂ = α - zeta 84 ^ a := by rw [hα_eq, hω₁_z]; ring
      rw [this]; exact sub_mem hmem (pow_mem zeta_mem_cyclotomicIntermediateField a)
    obtain ⟨b, hb⟩ := exists_zeta84_of_isRootOfUnity_mem_84 hω₂ hω₂_mem
    exact ⟨⟨a, ha⟩, b, by rw [hα_eq, hω₁_z, hb]⟩

/-- Every nonzero real algebraic integer `γ` of `ℚ(ζ₈₄)` with `numRoots γ ≤ 2` has the form
`ζ₈₄ ^ k + conj (ζ₈₄ ^ k)`. -/
theorem exists_symm_zeta84_of_real_numRoots_le_two_mem_84 {γ : ℂ} (hint : IsIntegral ℤ γ)
    (hmem : γ ∈ Complex.cyclotomicIntermediateField 84) (hreal : star γ = γ) (hne : γ ≠ 0)
    (hle : numRoots γ ≤ 2) :
    ∃ k : Fin 84, γ = zeta 84 ^ k.val + star (zeta 84 ^ k.val) := by
  obtain ⟨a, b, rfl⟩ := exists_two_zeta84_of_numRoots_le_two_mem_84 hint hmem hne hle
  have hst : star (zeta 84 ^ a.val) + star (zeta 84 ^ b.val) =
      zeta 84 ^ a.val + zeta 84 ^ b.val := by simpa [star_add] using hreal
  have hsub : zeta 84 ^ a.val + zeta 84 ^ b.val - star (zeta 84 ^ a.val) =
      star (zeta 84 ^ b.val) := by linear_combination -hst
  have hnorm : ∀ n : ℕ, ‖zeta 84 ^ n‖ = 1 := fun n => by simp [norm_zeta]
  have hcases := unit_circle_sum_unique (hnorm a.val) (hnorm b.val)
    (by rw [norm_star, hnorm a.val]) (by rw [hsub, norm_star, hnorm b.val]) hne
  rcases hcases with ha_real | hab
  · have hb_real : star (zeta 84 ^ b.val) = zeta 84 ^ b.val := by linear_combination hst - ha_real
    have hpm : ∀ z : ℂ, ‖z‖ = 1 → star z = z → z = 1 ∨ z = -1 := by
      intro z hz hzr
      have him : z.im = 0 := by
        have := congr_arg Complex.im hzr
        simp only [Complex.star_def, Complex.conj_im] at this
        linarith
      have hsq : z.re ^ 2 = 1 := by
        have h1 : Complex.normSq z = ‖z‖ ^ 2 := Complex.normSq_eq_norm_sq z
        rw [Complex.normSq_apply, hz, him] at h1; nlinarith
      rcases sq_eq_one_iff.mp hsq with hr | hr
      · left; exact Complex.ext hr (by simpa using him)
      · right; exact Complex.ext hr (by simpa using him)
    rcases hpm _ (hnorm a.val) ha_real with ha1 | ha1 <;>
    rcases hpm _ (hnorm b.val) hb_real with hb1 | hb1
    · refine ⟨⟨0, by norm_num⟩, ?_⟩; rw [ha1, hb1]; simp
    · exfalso; exact hne (by rw [ha1, hb1]; ring)
    · exfalso; exact hne (by rw [ha1, hb1]; ring)
    · refine ⟨⟨42, by norm_num⟩, ?_⟩
      rw [ha1, hb1, zeta84_pow_42_cases, star_neg, star_one]
  · exact ⟨a, by rw [hab]⟩

private lemma exists_int_three_mul_normTrace_7 {w : ℂ} (hint : IsIntegral ℤ w)
    (hmem : w ∈ Complex.cyclotomicIntermediateField 7) :
    ∃ n : ℤ, 3 * normTrace w = (n : ℝ) := by
  have hmem' : w ∈ Complex.cyclotomicIntermediateField (7 * 1) := by simpa using hmem
  obtain ⟨α, hα, hsum⟩ := exists_cyclotomic_decomp_coprime (by decide : Nat.Prime 7)
    (by norm_num : 0 < 1) (by norm_num : ¬ 7 ∣ 1)
    (Complex.isPrimitiveRoot_exp 7 (by norm_num)) hint hmem'
  have hb_ex : ∀ i : Fin 7, ∃ b : ℤ, α i = (b : ℂ) := fun i =>
    exists_int_of_mem_cyclotomic_one (hα i).left (hα i).right
  choose b hb using hb_ex
  have hw_eq : w = ∑ r : Fin 7, (b r : ℂ) * zeta 7 ^ r.val := by
    rw [hsum]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [hb r, zeta_def_of_ne_zero (by norm_num)]
  have h12 := normTrace_sum_zeta7 b
  rw [← hw_eq] at h12
  have heven : 4 ∣ ∑ r : Fin 7, ∑ s : Fin 7, (b r - b s) ^ 2 := by
    have hexp : ∑ r : Fin 7, ∑ s : Fin 7, (b r - b s) ^ 2 =
        2 * (7 * (∑ r : Fin 7, b r ^ 2) - (∑ r : Fin 7, b r) ^ 2) := by
      simp_rw [sub_sq]
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      have hcross : ∑ r : Fin 7, ∑ s : Fin 7, 2 * b r * b s =
          2 * (∑ r : Fin 7, b r) ^ 2 := by
        rw [sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun r _ => ?_)
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun s _ => by ring)
      rw [hcross, ← Finset.mul_sum]
      ring
    rw [hexp]
    have h2 : (2 : ℤ) ∣ 7 * (∑ r : Fin 7, b r ^ 2) - (∑ r : Fin 7, b r) ^ 2 := by
      have hsq_mod : ∀ x : ℤ, x ^ 2 % 2 = x % 2 := fun x => by
        rcases Int.emod_two_eq_zero_or_one x with h | h <;> simp [sq, Int.mul_emod, h]
      have hsum_mod : (∑ r : Fin 7, b r ^ 2) % 2 = (∑ r : Fin 7, b r) % 2 := by
        have : ∀ s : Finset (Fin 7), (∑ r ∈ s, b r ^ 2) % 2 = (∑ r ∈ s, b r) % 2 := by
          intro s; induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha, Int.add_emod, hsq_mod, ih,
              ← Int.add_emod]
        exact this Finset.univ
      rw [Int.dvd_iff_emod_eq_zero]
      have h1 := hsq_mod (∑ r : Fin 7, b r)
      omega
    obtain ⟨k, hk⟩ := h2
    exact ⟨k, by linarith⟩
  obtain ⟨n, hn⟩ := heven
  refine ⟨n, ?_⟩
  have hreal : (12 : ℝ) * normTrace w = (4 * n : ℝ) := by
    rw [h12]; exact_mod_cast hn
  linarith

/-- An algebraic integer `α` of `ℚ(ζ₈₄)` with `normTrace α < 7 / 3` satisfies
`normTrace α < 9 / 4`, so that Lemma 7.0.7 applies to it. -/
theorem normTrace_lt_nine_fourths_of_lt_seven_thirds_84 {α : ℂ} (hint : IsIntegral ℤ α)
    (hmem : α ∈ Complex.cyclotomicIntermediateField 84) (hM : normTrace α < 7 / 3) :
    normTrace α < 9 / 4 := by
  obtain ⟨γ, δ, hγi, hγm, hδi, hδm, _, hMsum⟩ := exists_decomp_84 hint hmem
  have h21_to_84 : ∀ x : ℂ, x ∈ Complex.cyclotomicIntermediateField 21 →
      x ∈ Complex.cyclotomicIntermediateField 84 := fun x hx =>
    Complex.cyclotomicIntermediateField_le_of_dvd (n := 84) (m := 21) (by norm_num)
      ⟨4, by norm_num⟩ hx
  by_cases hγ0 : γ = 0
  · rw [hγ0, normTrace_zero, zero_add] at hMsum
    have hmem' : δ ∈ Complex.cyclotomicIntermediateField (3 * 7) := by simpa using hδm
    obtain ⟨c, hc, hsum⟩ := exists_cyclotomic_decomp_coprime Nat.prime_three
      (by norm_num : 0 < 7) (by norm_num : ¬ 3 ∣ 7)
      (Complex.isPrimitiveRoot_exp 3 (by norm_num)) hδi hmem'
    have hδ_eq : δ = (c 0 - c 2) + (c 1 - c 2) * zeta 3 := by
      have hz3 := zeta3_sq_add_zeta3_add_one
      rw [hsum, Fin.sum_univ_three, ← zeta_def_of_ne_zero (by norm_num : (3 : ℕ) ≠ 0)]
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
      linear_combination c 2 * hz3
    have h2M := normTrace_add_mul_zeta3 ((hc 0).left.sub (hc 2).left)
      (sub_mem (hc 0).right (hc 2).right)
      ((hc 1).left.sub (hc 2).left) (sub_mem (hc 1).right (hc 2).right)
    rw [← hδ_eq] at h2M
    obtain ⟨n1, hn1⟩ := exists_int_three_mul_normTrace_7 ((hc 0).left.sub (hc 2).left)
      (sub_mem (hc 0).right (hc 2).right)
    obtain ⟨n2, hn2⟩ := exists_int_three_mul_normTrace_7 ((hc 1).left.sub (hc 2).left)
      (sub_mem (hc 1).right (hc 2).right)
    obtain ⟨n3, hn3⟩ := exists_int_three_mul_normTrace_7
      (((hc 0).left.sub (hc 2).left).sub ((hc 1).left.sub (hc 2).left))
      (sub_mem (sub_mem (hc 0).right (hc 2).right) (sub_mem (hc 1).right (hc 2).right))
    have h6 : 6 * normTrace α = ((n1 + n2 + n3 : ℤ) : ℝ) := by push_cast; linarith
    have hlt14 : n1 + n2 + n3 < 14 := by
      have : ((n1 + n2 + n3 : ℤ) : ℝ) < 14 := by linarith
      exact_mod_cast this
    have hle13 : ((n1 + n2 + n3 : ℤ) : ℝ) ≤ 13 := by
      exact_mod_cast (show n1 + n2 + n3 ≤ 13 by omega)
    linarith
  · by_cases hδ0 : δ = 0
    · rw [hδ0, normTrace_zero, add_zero] at hMsum
      have hmem' : γ ∈ Complex.cyclotomicIntermediateField (3 * 7) := by simpa using hγm
      obtain ⟨c, hc, hsum⟩ := exists_cyclotomic_decomp_coprime Nat.prime_three
        (by norm_num : 0 < 7) (by norm_num : ¬ 3 ∣ 7)
        (Complex.isPrimitiveRoot_exp 3 (by norm_num)) hγi hmem'
      have hγ_eq : γ = (c 0 - c 2) + (c 1 - c 2) * zeta 3 := by
        have hz3 := zeta3_sq_add_zeta3_add_one
        rw [hsum, Fin.sum_univ_three, ← zeta_def_of_ne_zero (by norm_num : (3 : ℕ) ≠ 0)]
        simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
        linear_combination c 2 * hz3
      have h2M := normTrace_add_mul_zeta3 ((hc 0).left.sub (hc 2).left)
        (sub_mem (hc 0).right (hc 2).right)
        ((hc 1).left.sub (hc 2).left) (sub_mem (hc 1).right (hc 2).right)
      rw [← hγ_eq] at h2M
      obtain ⟨n1, hn1⟩ := exists_int_three_mul_normTrace_7 ((hc 0).left.sub (hc 2).left)
        (sub_mem (hc 0).right (hc 2).right)
      obtain ⟨n2, hn2⟩ := exists_int_three_mul_normTrace_7 ((hc 1).left.sub (hc 2).left)
        (sub_mem (hc 1).right (hc 2).right)
      obtain ⟨n3, hn3⟩ := exists_int_three_mul_normTrace_7
        (((hc 0).left.sub (hc 2).left).sub ((hc 1).left.sub (hc 2).left))
        (sub_mem (sub_mem (hc 0).right (hc 2).right) (sub_mem (hc 1).right (hc 2).right))
      have h6 : 6 * normTrace α = ((n1 + n2 + n3 : ℤ) : ℝ) := by push_cast; linarith
      have hlt14 : n1 + n2 + n3 < 14 := by
        have : ((n1 + n2 + n3 : ℤ) : ℝ) < 14 := by linarith
        exact_mod_cast this
      have hle13 : ((n1 + n2 + n3 : ℤ) : ℝ) ≤ 13 := by
        exact_mod_cast (show n1 + n2 + n3 ≤ 13 by omega)
      linarith
    · have hγ1 := one_le_normTrace_of_ne_zero hγi hγ0
      have hδ1 := one_le_normTrace_of_ne_zero hδi hδ0
      have hγlt : normTrace γ < 5 / 3 := by linarith
      have hδlt : normTrace δ < 5 / 3 := by linarith
      have hγn : numRoots γ ≤ 1 := by
        by_contra h2; push Not at h2
        linarith [five_thirds_le_normTrace_of_two_le_numRoots_84 hγi (h21_to_84 γ hγm) h2]
      have hδn : numRoots δ ≤ 1 := by
        by_contra h2; push Not at h2
        linarith [five_thirds_le_normTrace_of_two_le_numRoots_84 hδi (h21_to_84 δ hδm) h2]
      have hγci : IsCyclotomicInt γ := isCyclotomicInt_iff.mpr ⟨hγi, 21, by norm_num, hγm⟩
      have hδci : IsCyclotomicInt δ := isCyclotomicInt_iff.mpr ⟨hδi, 21, by norm_num, hδm⟩
      have hγ1' : numRoots γ = 1 := by have := numRoots_pos_of_ne_zero hγci hγ0; omega
      have hδ1' : numRoots δ = 1 := by have := numRoots_pos_of_ne_zero hδci hδ0; omega
      have hMγ := normTrace_rootOfUnity ((numRoots_eq_one_iff hγci).mp hγ1')
      have hMδ := normTrace_rootOfUnity ((numRoots_eq_one_iff hδci).mp hδ1')
      linarith

end Papers.arxiv_1004_0665
