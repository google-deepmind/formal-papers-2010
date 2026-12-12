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

public import Papers.arxiv_1004_0665.VanishingSums.Classification

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum

/-!
# Real sums of at most five roots of unity: exceptional values, 6-term and 8-term cases

This file starts the proof of Lemma 4.1.3 of Calegari, Morrison, Snyder (arXiv:1004.0665v2),
which describes the nonzero real cyclotomic integers `β` with `numRoots β ≤ 5`. If
`β = ∑ i, ξ i` is real, with `ξ i` roots of unity, then `∑ i, ξ i + ∑ i, -(ξ i)⁻¹ = 0` is a
vanishing sum with an even number of terms, at most `10`. When this sum is primitive, Theorem
4.1.2 identifies it, after multiplying by a root of unity `ρ`, with one of eleven explicit sums,
and the map `x ↦ -ρ² x⁻¹` pairs up the terms of that sum.

Here we define the exceptional numbers appearing in the statement of the lemma, prove general
facts about such pairings, and treat the cases where the vanishing sum has `6` or `8` terms. The
10-term cases are in `VanishingSums/RealTenTerm.lean`, and Lemma 4.1.3 itself
(`real_numRoots_le_five_cases`) is in `VanishingSums/RealFiveRoots.lean`.

## Main definitions

* `eta3`: `ζ₁₂ + ζ₂₀ + ζ₂₀¹⁷`, item (6) of Lemma 4.1.3.
* `gamma7a`, `gamma7b`: the numbers of items (7a) and (7b).
* `gamma8d`, `gamma8e`: the numbers of items (8d) and (8e).
* `gamma10a1`, `gamma10a2`: representatives of the two Galois orbits that the paper's proof
  obtains from the 10-term sum `vanishingSum10a`. They do not appear in the paper's statement of
  the lemma.

## Main results

* `isGaloisConjugate_eta3_neg`, `isGaloisConjugate_gamma7a_neg`, `isGaloisConjugate_gamma7b_neg`,
  `isGaloisConjugate_gamma8d_neg`, `isGaloisConjugate_gamma8e_neg`: each exceptional number is
  Galois conjugate to its negative.
* `multiset_pairing_choice`: if the terms `ρ * ξ i` and `-(ρ * (ξ i)⁻¹)` together form `k`
  pairs of mutually inverse numbers, then `∑ i, ρ * ξ i` picks one number from each pair.
* `real_case_vanishingSum6`: in the 6-term case `β` is Galois conjugate to `eta3`.
* `real_case_vanishingSum8a`: in the 8-term case `vanishingSum8a`, `β` is Galois conjugate to
  `gamma7a` or `gamma7b`.
* `real_case_fiveCosetSplit`: in the 8-term five-coset-split case, `β` has the form
  `ω₁ + ω₁⁻¹ + ω₂ + ω₂⁻¹`.
-/

public section

open scoped BigOperators ComplexConjugate Polynomial
open Complex

namespace Papers.arxiv_1004_0665

/-! ### The exceptional real cyclotomic integers of Lemma 4.1.3 -/

/-- `ζ₁₂ + ζ₂₀ + ζ₂₀¹⁷`, the number of item (6) of Lemma 4.1.3 (called `η` in the paper's
proof). -/
noncomputable def eta3 : ℂ := zeta 12 + zeta 20 + zeta 20 ^ 17

lemma eta3_def : eta3 = zeta 12 + zeta 20 + zeta 20 ^ 17 := by rfl

/-- `ζ₈₄⁻⁹ + ζ₈₄⁻⁷ + ζ₈₄³ + ζ₈₄¹⁵`, the number of item (7a) of Lemma 4.1.3. -/
noncomputable def gamma7a : ℂ :=
  zeta 84 ^ (-9 : ℤ) + zeta 84 ^ (-7 : ℤ) + zeta 84 ^ (3 : ℤ) + zeta 84 ^ (15 : ℤ)

lemma gamma7a_def : gamma7a =
    zeta 84 ^ (-9 : ℤ) + zeta 84 ^ (-7 : ℤ) + zeta 84 ^ (3 : ℤ) + zeta 84 ^ (15 : ℤ) := by rfl

/-- `ζ₈₄⁻⁹ + ζ₈₄⁻⁷ + ζ₈₄³ + ζ₈₄²⁷`, the number of item (7b) of Lemma 4.1.3. The paper notes that
it equals `(√3 + √7) / 2`. -/
noncomputable def gamma7b : ℂ :=
  zeta 84 ^ (-9 : ℤ) + zeta 84 ^ (-7 : ℤ) + zeta 84 ^ (3 : ℤ) + zeta 84 ^ (27 : ℤ)

lemma gamma7b_def : gamma7b =
    zeta 84 ^ (-9 : ℤ) + zeta 84 ^ (-7 : ℤ) + zeta 84 ^ (3 : ℤ) + zeta 84 ^ (27 : ℤ) := by rfl

/-- `ζ₈₄⁻⁹ + ζ₈₄⁻⁷ + ζ₈₄ + ζ₈₄³ + ζ₈₄¹³`, the number of item (8d) of Lemma 4.1.3. -/
noncomputable def gamma8d : ℂ :=
  zeta 84 ^ (-9 : ℤ) + zeta 84 ^ (-7 : ℤ) + zeta 84 + zeta 84 ^ (3 : ℤ) + zeta 84 ^ (13 : ℤ)

lemma gamma8d_def : gamma8d =
    zeta 84 ^ (-9 : ℤ) + zeta 84 ^ (-7 : ℤ) + zeta 84 + zeta 84 ^ (3 : ℤ) + zeta 84 ^ (13 : ℤ) := by
  rfl

/-- `ζ₈₄⁻⁹ + ζ₈₄⁻⁷ + ζ₈₄¹⁵ + ζ₈₄²⁵ + ζ₈₄⁷³`, the number of item (8e) of Lemma 4.1.3. -/
noncomputable def gamma8e : ℂ :=
  zeta 84 ^ (-9 : ℤ) + zeta 84 ^ (-7 : ℤ) + zeta 84 ^ (15 : ℤ) +
    zeta 84 ^ (25 : ℤ) + zeta 84 ^ (73 : ℤ)

lemma gamma8e_def : gamma8e =
    zeta 84 ^ (-9 : ℤ) + zeta 84 ^ (-7 : ℤ) + zeta 84 ^ (15 : ℤ) +
      zeta 84 ^ (25 : ℤ) + zeta 84 ^ (73 : ℤ) := by rfl

/-- `ζ₄ (ζ₇ + ζ₇² + ζ₇³ - ζ₅ - ζ₅²)`. The paper's proof of Lemma 4.1.3 shows that the 10-term sum
`vanishingSum10a` leads to the numbers `ζ₄^{±1} (ζ₇^{±1} + ζ₇^{±2} + ζ₇^{±3} - ζ₅^{±1} - ζ₅^{±2})`,
which form two Galois orbits; this is a representative of the orbit for which the paper reports
house `3.7294849…`. The paper's statement of the lemma does not list these orbits, whereas
`RealFiveRootCases` does. The value of the house is not proved here; see
`gamma10a1_real_and_house_gt` for what is proved about this number. -/
noncomputable def gamma10a1 : ℂ :=
  zeta 4 * (zeta 7 + zeta 7 ^ 2 + zeta 7 ^ 3 - zeta 5 - zeta 5 ^ 2)

lemma gamma10a1_def : gamma10a1 =
    zeta 4 * (zeta 7 + zeta 7 ^ 2 + zeta 7 ^ 3 - zeta 5 - zeta 5 ^ 2) := by rfl

/-- `ζ₄ (ζ₇ + ζ₇² + ζ₇⁴ - ζ₅ - ζ₅²)`, a representative of the second Galois orbit arising from
`vanishingSum10a` in the paper's proof of Lemma 4.1.3 (see `gamma10a1`), for which the paper
reports house `2.861717…`. The value of the house is not proved here; see
`gamma10a2_real_and_house_gt` for what is proved about this number. -/
noncomputable def gamma10a2 : ℂ :=
  zeta 4 * (zeta 7 + zeta 7 ^ 2 + zeta 7 ^ 4 - zeta 5 - zeta 5 ^ 2)

lemma gamma10a2_def : gamma10a2 =
    zeta 4 * (zeta 7 + zeta 7 ^ 2 + zeta 7 ^ 4 - zeta 5 - zeta 5 ^ 2) := by rfl

/-- A finite sum of cyclotomic integers is a cyclotomic integer. -/
lemma IsCyclotomicInt.sum {ι : Type*} (s : Finset ι) {f : ι → ℂ}
    (hf : ∀ i ∈ s, IsCyclotomicInt (f i)) : IsCyclotomicInt (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsCyclotomicInt.zero
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-! ### Galois conjugacy of the exceptional numbers with their negatives -/

/-- Negation preserves Galois conjugacy. -/
lemma isGaloisConjugate_neg {α β : ℂ} (h : IsGaloisConjugate α β) :
    IsGaloisConjugate (-α) (-β) := by
  rcases isGaloisConjugate_iff.mp h with ⟨hα, hmp⟩
  have hna : IsAlgebraic ℚ (-α) := hα.neg
  have hroot : Polynomial.aeval (-β) (minpoly ℚ (-α)) = 0 := by
    let p : ℚ[X] := minpoly ℚ (-α)
    have hpα : Polynomial.aeval α (p.comp (-Polynomial.X)) = 0 := by
      rw [Polynomial.aeval_comp, map_neg, Polynomial.aeval_X]
      exact minpoly.aeval ℚ (-α)
    have hdvd : minpoly ℚ α ∣ p.comp (-Polynomial.X) := minpoly.dvd ℚ α hpα
    rw [hmp] at hdvd
    rcases hdvd with ⟨q, hq⟩
    have hqβ := congr_arg (Polynomial.aeval β) hq
    rw [map_mul, minpoly.aeval, zero_mul, Polynomial.aeval_comp, map_neg, Polynomial.aeval_X] at hqβ
    exact hqβ
  exact (isGaloisConjugate_iff_mem_rootSet hna).mpr
    ((Polynomial.mem_rootSet_of_ne (minpoly.ne_zero hna.isIntegral)).mpr hroot)

/-- Adding `1` preserves Galois conjugacy. -/
lemma isGaloisConjugate_one_add {α β : ℂ} (h : IsGaloisConjugate α β) :
    IsGaloisConjugate (1 + α) (1 + β) := by
  rcases isGaloisConjugate_iff.mp h with ⟨hα, hmp⟩
  have h1a : IsAlgebraic ℚ (1 + α) := isAlgebraic_one.add hα
  have hroot : Polynomial.aeval (1 + β) (minpoly ℚ (1 + α)) = 0 := by
    let p : ℚ[X] := minpoly ℚ (1 + α)
    have hpα : Polynomial.aeval α (p.comp (1 + Polynomial.X)) = 0 := by
      rw [Polynomial.aeval_comp, map_add, map_one, Polynomial.aeval_X]
      exact minpoly.aeval ℚ (1 + α)
    have hdvd : minpoly ℚ α ∣ p.comp (1 + Polynomial.X) := minpoly.dvd ℚ α hpα
    rw [hmp] at hdvd
    rcases hdvd with ⟨q, hq⟩
    have hqβ := congr_arg (Polynomial.aeval β) hq
    rw [map_mul, minpoly.aeval, zero_mul, Polynomial.aeval_comp, map_add, map_one,
      Polynomial.aeval_X] at hqβ
    exact hqβ
  exact (isGaloisConjugate_iff_mem_rootSet h1a).mpr
    ((Polynomial.mem_rootSet_of_ne (minpoly.ne_zero h1a.isIntegral)).mpr hroot)

/-- Powers of `zeta N` are cyclotomic integers. -/
lemma isCyclotomicInt_zeta_pow (N : ℕ) (hN : 0 < N) (a : ℕ) :
    IsCyclotomicInt (zeta N ^ a) :=
  IsCyclotomicInt.of_isRootOfUnity (isRootOfUnity_zeta_pow N hN a)

/-- If the Galois automorphism of `ℚ(ζ_N)` attached to a unit `a` of `ZMod N` sends an algebraic
number `x` to `y`, then `x` and `y` are Galois conjugate. -/
lemma isGaloisConjugate_of_unit {N : ℕ} [NeZero N] (a : ℕ) (hcop : Nat.Coprime a N)
    {x y : ℂ} (hx : IsAlgebraic ℚ x)
    (heq : Complex.cyclotomicRingHom N (ZMod.unitOfCoprime a hcop) x = y) :
    IsGaloisConjugate x y := by
  rw [← heq]
  exact isGaloisConjugate_cyclotomicRingHom (ZMod.unitOfCoprime a hcop) hx

/-- `eta3` is Galois conjugate to `-eta3` (via `u = 31` in `(ZMod 60)ˣ`). -/
lemma isGaloisConjugate_eta3_neg : IsGaloisConjugate eta3 (-eta3) := by
  have heta_eq : eta3 = zeta 60 ^ 5 + zeta 60 ^ 3 + zeta 60 ^ 51 := by
    unfold eta3
    rw [zeta_pow_eq_zeta_mul (d := 20) (k := 3) (a := 17) (by norm_num) (by norm_num),
      zeta_eq_zeta_mul_pow (d := 12) (k := 5) (by norm_num) (by norm_num),
      zeta_eq_zeta_mul_pow (d := 20) (k := 3) (by norm_num) (by norm_num)]
  have halg : IsAlgebraic ℚ eta3 := by
    rw [heta_eq]
    exact (((isCyclotomicInt_zeta_pow 60 (by norm_num) 5).add
      (isCyclotomicInt_zeta_pow 60 (by norm_num) 3)).add
      (isCyclotomicInt_zeta_pow 60 (by norm_num) 51)).isAlgebraic
  refine isGaloisConjugate_of_unit (N := 60) 31 (by decide) halg ?_
  rw [heta_eq, map_add, map_add, cyclotomicRingHom_zeta_pow, cyclotomicRingHom_zeta_pow,
    cyclotomicRingHom_zeta_pow]
  have hu : ((ZMod.unitOfCoprime 31 (by decide : Nat.Coprime 31 60) : ZMod 60)).val = 31 := by
    decide
  rw [hu]
  have hm1 : (-1 : ℂ) = zeta 60 ^ 30 := neg_one_eq_zeta_even 30 (by norm_num)
  have hneg : ∀ k : ℕ, -(zeta 60 ^ k) = zeta 60 ^ ((30 + k) % 60) := fun k => by
    calc -(zeta 60 ^ k) = (-1 : ℂ) * zeta 60 ^ k := by ring
      _ = zeta 60 ^ 30 * zeta 60 ^ k := by rw [hm1]
      _ = zeta 60 ^ ((30 + k) % 60) := zeta_mul_zeta_pow
  rw [neg_add, neg_add, hneg 5, hneg 3, hneg 51]

/-- `gamma7a` is Galois conjugate to `-gamma7a` (via `u = 43` in `(ZMod 84)ˣ`). -/
lemma isGaloisConjugate_gamma7a_neg : IsGaloisConjugate gamma7a (-gamma7a) := by
  have h7a_eq : gamma7a = zeta 84 ^ 75 + zeta 84 ^ 77 + zeta 84 ^ 3 + zeta 84 ^ 15 := by
    unfold gamma7a
    rw [zeta_zpow_eq_pow (by norm_num), zeta_zpow_eq_pow (by norm_num),
      zeta_zpow_eq_pow (by norm_num), zeta_zpow_eq_pow (by norm_num)]
    norm_num
  have halg : IsAlgebraic ℚ gamma7a := by
    rw [h7a_eq]
    exact ((((isCyclotomicInt_zeta_pow 84 (by norm_num) 75).add
      (isCyclotomicInt_zeta_pow 84 (by norm_num) 77)).add
      (isCyclotomicInt_zeta_pow 84 (by norm_num) 3)).add
      (isCyclotomicInt_zeta_pow 84 (by norm_num) 15)).isAlgebraic
  refine isGaloisConjugate_of_unit (N := 84) 43 (by decide) halg ?_
  rw [h7a_eq, map_add, map_add, map_add, cyclotomicRingHom_zeta_pow, cyclotomicRingHom_zeta_pow,
    cyclotomicRingHom_zeta_pow, cyclotomicRingHom_zeta_pow]
  have hu : ((ZMod.unitOfCoprime 43 (by decide : Nat.Coprime 43 84) : ZMod 84)).val = 43 := by
    decide
  rw [hu]
  have hm1 : (-1 : ℂ) = zeta 84 ^ 42 := neg_one_eq_zeta_even 42 (by norm_num)
  have hneg : ∀ k : ℕ, -(zeta 84 ^ k) = zeta 84 ^ ((42 + k) % 84) := fun k => by
    calc -(zeta 84 ^ k) = (-1 : ℂ) * zeta 84 ^ k := by ring
      _ = zeta 84 ^ 42 * zeta 84 ^ k := by rw [hm1]
      _ = zeta 84 ^ ((42 + k) % 84) := zeta_mul_zeta_pow
  rw [neg_add, neg_add, neg_add, hneg 75, hneg 77, hneg 3, hneg 15]

/-- `gamma7b` is Galois conjugate to `-gamma7b` (via `u = 43` in `(ZMod 84)ˣ`). -/
lemma isGaloisConjugate_gamma7b_neg : IsGaloisConjugate gamma7b (-gamma7b) := by
  have h7b_eq : gamma7b = zeta 84 ^ 75 + zeta 84 ^ 77 + zeta 84 ^ 3 + zeta 84 ^ 27 := by
    unfold gamma7b
    rw [zeta_zpow_eq_pow (by norm_num), zeta_zpow_eq_pow (by norm_num),
      zeta_zpow_eq_pow (by norm_num), zeta_zpow_eq_pow (by norm_num)]
    norm_num
  have halg : IsAlgebraic ℚ gamma7b := by
    rw [h7b_eq]
    exact ((((isCyclotomicInt_zeta_pow 84 (by norm_num) 75).add
      (isCyclotomicInt_zeta_pow 84 (by norm_num) 77)).add
      (isCyclotomicInt_zeta_pow 84 (by norm_num) 3)).add
      (isCyclotomicInt_zeta_pow 84 (by norm_num) 27)).isAlgebraic
  refine isGaloisConjugate_of_unit (N := 84) 43 (by decide) halg ?_
  rw [h7b_eq, map_add, map_add, map_add, cyclotomicRingHom_zeta_pow, cyclotomicRingHom_zeta_pow,
    cyclotomicRingHom_zeta_pow, cyclotomicRingHom_zeta_pow]
  have hu : ((ZMod.unitOfCoprime 43 (by decide : Nat.Coprime 43 84) : ZMod 84)).val = 43 := by
    decide
  rw [hu]
  have hm1 : (-1 : ℂ) = zeta 84 ^ 42 := neg_one_eq_zeta_even 42 (by norm_num)
  have hneg : ∀ k : ℕ, -(zeta 84 ^ k) = zeta 84 ^ ((42 + k) % 84) := fun k => by
    calc -(zeta 84 ^ k) = (-1 : ℂ) * zeta 84 ^ k := by ring
      _ = zeta 84 ^ 42 * zeta 84 ^ k := by rw [hm1]
      _ = zeta 84 ^ ((42 + k) % 84) := zeta_mul_zeta_pow
  rw [neg_add, neg_add, neg_add, hneg 75, hneg 77, hneg 3, hneg 27]

/-- `gamma8d` is Galois conjugate to `-gamma8d` (via `u = 43` in `(ZMod 84)ˣ`). -/
lemma isGaloisConjugate_gamma8d_neg : IsGaloisConjugate gamma8d (-gamma8d) := by
  have h8d_eq : gamma8d =
      zeta 84 ^ 75 + zeta 84 ^ 77 + zeta 84 ^ 1 + zeta 84 ^ 3 + zeta 84 ^ 13 := by
    unfold gamma8d
    rw [zeta_zpow_eq_pow (by norm_num), zeta_zpow_eq_pow (by norm_num),
      zeta_zpow_eq_pow (by norm_num), zeta_zpow_eq_pow (by norm_num), pow_one]
    norm_num
  have halg : IsAlgebraic ℚ gamma8d := by
    rw [h8d_eq]
    exact (((((isCyclotomicInt_zeta_pow 84 (by norm_num) 75).add
      (isCyclotomicInt_zeta_pow 84 (by norm_num) 77)).add
      (isCyclotomicInt_zeta_pow 84 (by norm_num) 1)).add
      (isCyclotomicInt_zeta_pow 84 (by norm_num) 3)).add
      (isCyclotomicInt_zeta_pow 84 (by norm_num) 13)).isAlgebraic
  refine isGaloisConjugate_of_unit (N := 84) 43 (by decide) halg ?_
  rw [h8d_eq, map_add, map_add, map_add, map_add, cyclotomicRingHom_zeta_pow,
    cyclotomicRingHom_zeta_pow, cyclotomicRingHom_zeta_pow, cyclotomicRingHom_zeta_pow,
    cyclotomicRingHom_zeta_pow]
  have hu : ((ZMod.unitOfCoprime 43 (by decide : Nat.Coprime 43 84) : ZMod 84)).val = 43 := by
    decide
  rw [hu]
  have hm1 : (-1 : ℂ) = zeta 84 ^ 42 := neg_one_eq_zeta_even 42 (by norm_num)
  have hneg : ∀ k : ℕ, -(zeta 84 ^ k) = zeta 84 ^ ((42 + k) % 84) := fun k => by
    calc -(zeta 84 ^ k) = (-1 : ℂ) * zeta 84 ^ k := by ring
      _ = zeta 84 ^ 42 * zeta 84 ^ k := by rw [hm1]
      _ = zeta 84 ^ ((42 + k) % 84) := zeta_mul_zeta_pow
  rw [neg_add, neg_add, neg_add, neg_add, hneg 75, hneg 77, hneg 1, hneg 3, hneg 13]

/-- `gamma8e` is Galois conjugate to `-gamma8e` (via `u = 43` in `(ZMod 84)ˣ`). -/
lemma isGaloisConjugate_gamma8e_neg : IsGaloisConjugate gamma8e (-gamma8e) := by
  have h8e_eq : gamma8e =
      zeta 84 ^ 75 + zeta 84 ^ 77 + zeta 84 ^ 15 + zeta 84 ^ 25 + zeta 84 ^ 73 := by
    unfold gamma8e
    rw [zeta_zpow_eq_pow (by norm_num), zeta_zpow_eq_pow (by norm_num),
      zeta_zpow_eq_pow (by norm_num), zeta_zpow_eq_pow (by norm_num),
      zeta_zpow_eq_pow (by norm_num)]
    norm_num
  have halg : IsAlgebraic ℚ gamma8e := by
    rw [h8e_eq]
    exact (((((isCyclotomicInt_zeta_pow 84 (by norm_num) 75).add
      (isCyclotomicInt_zeta_pow 84 (by norm_num) 77)).add
      (isCyclotomicInt_zeta_pow 84 (by norm_num) 15)).add
      (isCyclotomicInt_zeta_pow 84 (by norm_num) 25)).add
      (isCyclotomicInt_zeta_pow 84 (by norm_num) 73)).isAlgebraic
  refine isGaloisConjugate_of_unit (N := 84) 43 (by decide) halg ?_
  rw [h8e_eq, map_add, map_add, map_add, map_add, cyclotomicRingHom_zeta_pow,
    cyclotomicRingHom_zeta_pow, cyclotomicRingHom_zeta_pow, cyclotomicRingHom_zeta_pow,
    cyclotomicRingHom_zeta_pow]
  have hu : ((ZMod.unitOfCoprime 43 (by decide : Nat.Coprime 43 84) : ZMod 84)).val = 43 := by
    decide
  rw [hu]
  have hm1 : (-1 : ℂ) = zeta 84 ^ 42 := neg_one_eq_zeta_even 42 (by norm_num)
  have hneg : ∀ k : ℕ, -(zeta 84 ^ k) = zeta 84 ^ ((42 + k) % 84) := fun k => by
    calc -(zeta 84 ^ k) = (-1 : ℂ) * zeta 84 ^ k := by ring
      _ = zeta 84 ^ 42 * zeta 84 ^ k := by rw [hm1]
      _ = zeta 84 ^ ((42 + k) % 84) := zeta_mul_zeta_pow
  rw [neg_add, neg_add, neg_add, neg_add, hneg 75, hneg 77, hneg 15, hneg 25, hneg 73]

/-! ### Pairing the terms `ρ * ξ i` with the terms `-(ρ * (ξ i)⁻¹)` -/

/-- Let `ξ i`, `i : Fin k`, be roots of unity and let `-ρ² = 1`. Suppose that the multiset of the
`2k` numbers `ρ * ξ i` and `-(ρ * (ξ i)⁻¹)` is the multiset of entries of `k` pairs
`(pairs j).fst`, `(pairs j).snd` with `(pairs j).fst * (pairs j).snd = 1`, all `2k` entries being
distinct. Then `∑ i, ρ * ξ i` is a sum of one entry from each pair. -/
lemma multiset_pairing_choice {k : ℕ} {ξ : Fin k → ℂ} {ρ : ℂ}
    (hξ : ∀ i, IsRootOfUnity (ξ i)) (hρsq : -(ρ ^ 2) = 1)
    {pairs : Fin k → ℂ × ℂ}
    (hprod : ∀ j, (pairs j).fst * (pairs j).snd = 1)
    (hnodup : ((Finset.univ.val.map fun j => (pairs j).fst) +
      (Finset.univ.val.map fun j => (pairs j).snd)).Nodup)
    (hm : (Finset.univ.val.map fun i => ρ * ξ i) +
          (Finset.univ.val.map fun i => -(ρ * (ξ i)⁻¹)) =
          (Finset.univ.val.map fun j => (pairs j).fst) +
          (Finset.univ.val.map fun j => (pairs j).snd)) :
    ∃ s : Fin k → Bool,
      ∑ i : Fin k, ρ * ξ i = ∑ j : Fin k, if s j then (pairs j).fst else (pairs j).snd := by
  classical
  let A : Multiset ℂ := Finset.univ.val.map fun i => ρ * ξ i
  let B : Multiset ℂ := Finset.univ.val.map fun i => -(ρ * (ξ i)⁻¹)
  let P : Multiset ℂ := (Finset.univ.val.map fun j => (pairs j).fst) +
    (Finset.univ.val.map fun j => (pairs j).snd)
  have hAB : A + B = P := hm
  have hmem_inv : ∀ z : ℂ, z ∈ A ↔ z⁻¹ ∈ B := by
    intro z
    simp only [A, B, Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      refine ⟨i, ?_⟩
      have h1 : (ρ * ξ i) * (-(ρ * (ξ i)⁻¹)) = 1 := by
        calc (ρ * ξ i) * (-(ρ * (ξ i)⁻¹)) = (-(ρ ^ 2)) * (ξ i * (ξ i)⁻¹) := by ring
          _ = 1 * 1 := by rw [hρsq, mul_inv_cancel₀ (hξ i).ne_zero]
          _ = 1 := mul_one 1
      exact eq_inv_of_mul_eq_one_right h1
    · rintro ⟨i, hi⟩
      refine ⟨i, ?_⟩
      have h1 : (-(ρ * (ξ i)⁻¹)) * (ρ * ξ i) = 1 := by
        calc (-(ρ * (ξ i)⁻¹)) * (ρ * ξ i) = (-(ρ ^ 2)) * ((ξ i)⁻¹ * ξ i) := by ring
          _ = 1 * 1 := by rw [hρsq, inv_mul_cancel₀ (hξ i).ne_zero]
          _ = 1 := mul_one 1
      have h2 : (-(ρ * (ξ i)⁻¹))⁻¹ = ρ * ξ i := (eq_inv_of_mul_eq_one_right h1).symm
      rw [← h2, hi, inv_inv]
  have hchoose : ∀ j : Fin k,
      ((pairs j).fst ∈ A ∧ (pairs j).snd ∉ A) ∨ ((pairs j).snd ∈ A ∧ (pairs j).fst ∉ A) := by
    intro j
    have h1P : (pairs j).fst ∈ P :=
      Multiset.mem_add.mpr (Or.inl (Multiset.mem_map_of_mem _ (Finset.mem_univ j)))
    have hinv_eq : (pairs j).snd = ((pairs j).fst)⁻¹ := eq_inv_of_mul_eq_one_right (hprod j)
    have hcount2 : Multiset.count (pairs j).snd P = 1 := by
      have h2P : (pairs j).snd ∈ P :=
        Multiset.mem_add.mpr (Or.inr (Multiset.mem_map_of_mem _ (Finset.mem_univ j)))
      exact (Multiset.nodup_iff_count_eq_one.mp hnodup) _ h2P
    have hcount1 : Multiset.count (pairs j).fst P = 1 :=
      (Multiset.nodup_iff_count_eq_one.mp hnodup) _ h1P
    rw [← hAB, Multiset.mem_add] at h1P
    rcases h1P with h1A | h1B
    · left
      refine ⟨h1A, fun h2A => ?_⟩
      have h2B : (pairs j).snd ∈ B := by rw [hinv_eq]; exact (hmem_inv _).mp h1A
      have hge1 : 1 ≤ Multiset.count (pairs j).snd A := Multiset.count_pos.mpr h2A
      have hge2 : 1 ≤ Multiset.count (pairs j).snd B := Multiset.count_pos.mpr h2B
      rw [← hAB, Multiset.count_add] at hcount2
      omega
    · right
      have h2A : (pairs j).snd ∈ A := by
        have : ((pairs j).snd)⁻¹ ∈ B := by rw [hinv_eq, inv_inv]; exact h1B
        exact (hmem_inv _).mpr this
      refine ⟨h2A, fun h1A => ?_⟩
      have hge1 : 1 ≤ Multiset.count (pairs j).fst A := Multiset.count_pos.mpr h1A
      have hge2 : 1 ≤ Multiset.count (pairs j).fst B := Multiset.count_pos.mpr h1B
      rw [← hAB, Multiset.count_add] at hcount1
      omega
  let s : Fin k → Bool := fun j => decide ((pairs j).fst ∈ A)
  refine ⟨s, ?_⟩
  let Q : Multiset ℂ := Finset.univ.val.map fun j => if s j then (pairs j).fst else (pairs j).snd
  have hAQ : A = Q := by
    have hQ_sub : Q ≤ P := by
      rw [Multiset.le_iff_count]
      intro z
      simp only [Q, P, Multiset.count_add, Multiset.count_map, eq_comm (a := z)]
      -- view `Multiset.card (Finset.univ.val.filter _)` as `(Finset.univ.filter _).card`
      change (Finset.univ.filter fun x =>
          (if s x = true then (pairs x).fst else (pairs x).snd) = z).card ≤
        (Finset.univ.filter fun x => (pairs x).fst = z).card +
        (Finset.univ.filter fun x => (pairs x).snd = z).card
      rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum; intro j _
      by_cases hs : s j = true <;> simp [hs]
    have hQ_nodup : Q.Nodup := Multiset.nodup_of_le hQ_sub hnodup
    have hQ_le_A : Q ≤ A := by
      rw [Multiset.le_iff_subset hQ_nodup]
      intro z hz
      simp only [Q, Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and] at hz
      rcases hz with ⟨j, rfl⟩
      dsimp only [s]
      by_cases h1 : (pairs j).fst ∈ A
      · simp [h1]
      · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact ((hchoose j).resolve_left fun h => h1 h.left).left
    have hcard_eq : Q.card = A.card := by simp [Q, A]
    exact (Multiset.eq_of_le_of_card_le hQ_le_A hcard_eq.ge).symm
  have hsum := congr_arg Multiset.sum hAQ
  simpa [A, Q, Finset.sum] using hsum

/-- The multiset `S` of the numbers `ρ * ξ i` and `-(ρ * (ξ i)⁻¹)` is stable under
`x ↦ -ρ² * x⁻¹`. -/
lemma mul_inv_mem_of_pairing {k : ℕ} {ξ : Fin k → ℂ} {ρ : ℂ}
    (hξ : ∀ i, IsRootOfUnity (ξ i)) (hρ : IsRootOfUnity ρ) {S : Multiset ℂ}
    (hm : (Finset.univ.val.map fun i => ρ * ξ i) +
          (Finset.univ.val.map fun i => -(ρ * (ξ i)⁻¹)) = S)
    {x : ℂ} (hx : x ∈ S) :
    (-(ρ ^ 2)) * x⁻¹ ∈ S := by
  rw [← hm, Multiset.mem_add] at hx ⊢
  simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and] at hx ⊢
  rcases hx with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · right; refine ⟨i, ?_⟩; field_simp [hρ.ne_zero, (hξ i).ne_zero]
  · left; refine ⟨i, ?_⟩; field_simp [hρ.ne_zero, (hξ i).ne_zero]

/-- The product of the `2k` numbers `ρ * ξ i` and `-(ρ * (ξ i)⁻¹)`, `i : Fin k`, is
`(-ρ²) ^ k`. -/
lemma prod_eq_of_pairing {k : ℕ} {ξ : Fin k → ℂ} {ρ : ℂ}
    (hξ : ∀ i, IsRootOfUnity (ξ i)) {S : Multiset ℂ}
    (hm : (Finset.univ.val.map fun i => ρ * ξ i) +
          (Finset.univ.val.map fun i => -(ρ * (ξ i)⁻¹)) = S) :
    S.prod = (-(ρ ^ 2)) ^ k := by
  rw [← hm, Multiset.prod_add]
  -- rewrite `Multiset.prod` on `Finset.univ.val` as `Finset.prod`
  change (∏ i : Fin k, ρ * ξ i) * (∏ i : Fin k, -(ρ * (ξ i)⁻¹)) = (-(ρ ^ 2)) ^ k
  rw [← Finset.prod_mul_distrib]
  calc ∏ i : Fin k, (ρ * ξ i) * (-(ρ * (ξ i)⁻¹))
      = ∏ _i : Fin k, (-(ρ ^ 2)) := by
          apply Finset.prod_congr rfl; intro i _
          calc (ρ * ξ i) * (-(ρ * (ξ i)⁻¹)) = (-(ρ ^ 2)) * (ξ i * (ξ i)⁻¹) := by ring
            _ = -(ρ ^ 2) := by rw [mul_inv_cancel₀ (hξ i).ne_zero, mul_one]
    _ = (-(ρ ^ 2)) ^ k := by simp

/-- If `-ρ² = 1`, then `ρ⁻¹ = ζ₄` or `ρ⁻¹ = -ζ₄`. -/
lemma inv_eq_pm_zeta4 {ρ : ℂ} (hρsq : -(ρ ^ 2) = 1) :
    ρ⁻¹ = zeta 4 ∨ ρ⁻¹ = -(zeta 4) := by
  have hz4 : zeta 4 ^ 2 = -1 := by
    have h1 : zeta 4 ^ 2 = zeta 4 ^ (2 : ℕ) := rfl
    rw [zeta_def_of_ne_zero (by norm_num), ← Complex.exp_nat_mul]
    have h2 : (2 : ℕ) * (2 * Real.pi * Complex.I / (4 : ℕ)) = Real.pi * Complex.I := by
      push_cast; ring
    rw [h2, Complex.exp_pi_mul_I]
  have hne : ρ ≠ 0 := by intro h0; rw [h0] at hρsq; norm_num at hρsq
  have hinv_sq : (ρ⁻¹) ^ 2 = zeta 4 ^ 2 := by
    rw [inv_pow, hz4]
    have : ρ ^ 2 = -1 := by linear_combination -hρsq
    rw [this]; norm_num
  exact sq_eq_sq_iff_eq_or_eq_neg.mp hinv_sq

/-- Distinct exponents below `N` give distinct powers of `zeta N`. -/
lemma nodup_map_zeta_pow {N : ℕ} (hN : 0 < N) {l : List ℕ}
    (hl : l.Nodup) (hlt : ∀ a ∈ l, a < N) :
    (l.map fun a => zeta N ^ a).Nodup := by
  rw [List.nodup_map_iff_inj_on hl]
  intro a ha b hb heq
  exact (isPrimitiveRoot_zeta hN).pow_inj (hlt a ha) (hlt b hb) heq

/-- If `-ρ² = 1` and the multiset `S` of the numbers `ρ * ξ i` and `-(ρ * (ξ i)⁻¹)` has no
repeated element, then `1 ∉ S`. -/
lemma one_not_mem_of_pairing_nodup {k : ℕ} {ξ : Fin k → ℂ} {ρ : ℂ}
    (hξ : ∀ i, IsRootOfUnity (ξ i)) (hρsq : -(ρ ^ 2) = 1) {S : Multiset ℂ}
    (hnodup : S.Nodup)
    (hm : (Finset.univ.val.map fun i => ρ * ξ i) +
          (Finset.univ.val.map fun i => -(ρ * (ξ i)⁻¹)) = S) :
    (1 : ℂ) ∉ S := by
  intro h1
  have hcount : Multiset.count (1 : ℂ) S = 1 := (Multiset.nodup_iff_count_eq_one.mp hnodup) 1 h1
  rw [← hm, Multiset.mem_add] at h1
  have hboth : (1 : ℂ) ∈ (Finset.univ.val.map fun i => ρ * ξ i) ∧
      (1 : ℂ) ∈ (Finset.univ.val.map fun i => -(ρ * (ξ i)⁻¹)) := by
    simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and] at h1 ⊢
    rcases h1 with ⟨i, hi⟩ | ⟨i, hi⟩
    · refine ⟨⟨i, hi⟩, ⟨i, ?_⟩⟩
      have hmul : (ρ * ξ i) * (-(ρ * (ξ i)⁻¹)) = 1 := by
        calc (ρ * ξ i) * (-(ρ * (ξ i)⁻¹)) = (-(ρ ^ 2)) * (ξ i * (ξ i)⁻¹) := by ring
          _ = 1 := by rw [hρsq, mul_inv_cancel₀ (hξ i).ne_zero, mul_one]
      rwa [hi, one_mul] at hmul
    · refine ⟨⟨i, ?_⟩, ⟨i, hi⟩⟩
      have hmul : (ρ * ξ i) * (-(ρ * (ξ i)⁻¹)) = 1 := by
        calc (ρ * ξ i) * (-(ρ * (ξ i)⁻¹)) = (-(ρ ^ 2)) * (ξ i * (ξ i)⁻¹) := by ring
          _ = 1 := by rw [hρsq, mul_inv_cancel₀ (hξ i).ne_zero, mul_one]
      rwa [hi, mul_one] at hmul
  have hc1 : 1 ≤ Multiset.count (1 : ℂ) (Finset.univ.val.map fun i => ρ * ξ i) :=
    Multiset.count_pos.mpr hboth.left
  have hc2 : 1 ≤ Multiset.count (1 : ℂ) (Finset.univ.val.map fun i => -(ρ * (ξ i)⁻¹)) :=
    Multiset.count_pos.mpr hboth.right
  rw [← hm, Multiset.count_add] at hcount
  omega

/-- If `β` is a sum of `m` roots of unity then `numRoots β ≤ m`. This is `numRoots_le_of_eq_sum`
with the equation reversed. -/
lemma numRoots_le_of_sum {β : ℂ} {m : ℕ} (f : Fin m → ℂ)
    (hf : ∀ i, IsRootOfUnity (f i)) (hsum : ∑ i, f i = β) : numRoots β ≤ m :=
  numRoots_le_of_eq_sum f hf hsum.symm

/-! ### The 6-term case and the 8-term cases -/

/-- If the numbers `ρ * ξ i` and `-(ρ * (ξ i)⁻¹)`, `i : Fin 3`, are the terms of `vanishingSum6`,
then `-ρ² = 1`. -/
private lemma realSum_vanishingSum6_neg_sq_eq_one {ξ : Fin 3 → ℂ} (hξ : ∀ i, IsRootOfUnity (ξ i))
    {ρ : ℂ} (hρ : IsRootOfUnity ρ)
    (hm : (Finset.univ.val.map fun i => ρ * ξ i) +
          (Finset.univ.val.map fun i => -(ρ * (ξ i)⁻¹)) =
          ↑([zeta 6, zeta 6 ^ 5, zeta 5, zeta 5 ^ 2, zeta 5 ^ 3, zeta 5 ^ 4] : List ℂ)) :
    -(ρ ^ 2) = 1 := by
  have hc3 : (-(ρ ^ 2)) ^ 3 = 1 := by
    have hp := prod_eq_of_pairing hξ hm
    rw [Multiset.prod_coe] at hp
    simp only [List.prod_cons, List.prod_nil, mul_one] at hp
    have h1 : zeta 6 * (zeta 6 ^ 5 * (zeta 5 * (zeta 5 ^ 2 * (zeta 5 ^ 3 * zeta 5 ^ 4)))) = 1 := by
      calc zeta 6 * (zeta 6 ^ 5 * (zeta 5 * (zeta 5 ^ 2 * (zeta 5 ^ 3 * zeta 5 ^ 4))))
          = zeta 6 ^ 6 * (zeta 5 ^ 5) ^ 2 := by ring
        _ = 1 := by rw [zeta_pow_self, zeta_pow_self]; ring
    exact hp.symm.trans h1
  have hmem : (-(ρ ^ 2)) * (zeta 5)⁻¹ ∈
      (↑([zeta 6, zeta 6 ^ 5, zeta 5, zeta 5 ^ 2, zeta 5 ^ 3, zeta 5 ^ 4] : List ℂ) :
        Multiset ℂ) :=
    mul_inv_mem_of_pairing hξ hρ hm (by simp)
  simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hmem
  have h5_to_1' : ∀ y : ℂ, y ^ 5 = 1 → (-(ρ ^ 2)) * (zeta 5)⁻¹ = y → -(ρ ^ 2) = 1 := by
    intro y hy5 hy
    have hc_eq : -(ρ ^ 2) = y * zeta 5 := by
      have := congr_arg (· * zeta 5) hy
      simpa [mul_assoc, inv_mul_cancel₀ (zeta_ne_zero 5)] using this
    have hc5 : (-(ρ ^ 2)) ^ 5 = 1 := by rw [hc_eq, mul_pow, hy5, zeta_pow_self, one_mul]
    have hc6 : (-(ρ ^ 2)) ^ 6 = 1 := by
      calc (-(ρ ^ 2)) ^ 6 = ((-(ρ ^ 2)) ^ 3) ^ 2 := by ring
        _ = 1 := by rw [hc3, one_pow]
    have h1 : (-(ρ ^ 2)) ^ 5 * (-(ρ ^ 2)) = (-(ρ ^ 2)) ^ 6 := by ring
    rw [hc5, one_mul, hc6] at h1; exact h1
  have h6_imp : ∀ y : ℂ, y ^ 3 = -1 → (-(ρ ^ 2)) * (zeta 5)⁻¹ = y → False := by
    intro y hy3 hy
    have hc_eq : -(ρ ^ 2) = y * zeta 5 := by
      have := congr_arg (· * zeta 5) hy
      simpa [mul_assoc, inv_mul_cancel₀ (zeta_ne_zero 5)] using this
    have h1 : (y * zeta 5) ^ 3 = 1 := hc_eq ▸ hc3
    rw [mul_pow, hy3] at h1
    have h2 : zeta 5 ^ 3 = -1 := by linear_combination -h1
    have h3 : (zeta 5 ^ 3) ^ 5 = (-1 : ℂ) ^ 5 := congr_arg (· ^ 5) h2
    rw [← pow_mul, show 3 * 5 = 5 * 3 from rfl, pow_mul, zeta_pow_self, one_pow] at h3
    norm_num at h3
  have hz6_3 : zeta 6 ^ 3 = -1 := (neg_one_eq_zeta_even 3 (by norm_num)).symm
  have hz65_3 : (zeta 6 ^ 5) ^ 3 = -1 := by
    calc (zeta 6 ^ 5) ^ 3 = (zeta 6 ^ 6) ^ 2 * zeta 6 ^ 3 := by ring
      _ = -1 := by rw [zeta_pow_self, one_pow, one_mul, hz6_3]
  rcases hmem with h | h | h | h | h | h
  · exact absurd h (fun h' => h6_imp _ hz6_3 h')
  · exact absurd h (fun h' => h6_imp _ hz65_3 h')
  · exact h5_to_1' _ (zeta_pow_self 5) h
  · exact h5_to_1' _ (by rw [← pow_mul, mul_comm, pow_mul, zeta_pow_self, one_pow]) h
  · exact h5_to_1' _ (by rw [← pow_mul, mul_comm, pow_mul, zeta_pow_self, one_pow]) h
  · exact h5_to_1' _ (by rw [← pow_mul, mul_comm, pow_mul, zeta_pow_self, one_pow]) h

/-- Each of the eight numbers `ζ₄ (ζ₆^{±1} + ζ₅^{±1} + ζ₅^{±2})` is Galois conjugate to `eta3`. -/
private lemma realSum_vanishingSum6_sign_choices_conj (b0 b1 b2 : Bool) :
    IsGaloisConjugate (zeta 4 * ((if b0 then zeta 6 else zeta 6 ^ 5) +
      (if b1 then zeta 5 else zeta 5 ^ 4) + (if b2 then zeta 5 ^ 2 else zeta 5 ^ 3))) eta3 := by
  have hz4 : zeta 4 = zeta 60 ^ 15 :=
    zeta_eq_zeta_mul_pow (d := 4) (k := 15) (by norm_num) (by norm_num)
  have hz6 : zeta 6 = zeta 60 ^ 10 :=
    zeta_eq_zeta_mul_pow (d := 6) (k := 10) (by norm_num) (by norm_num)
  have hz5 : ∀ a : ℕ, zeta 5 ^ a = zeta 60 ^ (12 * a) := fun a =>
    zeta_pow_eq_zeta_mul (d := 5) (k := 12) (a := a) (by norm_num) (by norm_num)
  have heta60 : eta3 = zeta 60 ^ 5 + zeta 60 ^ 3 + zeta 60 ^ 51 := by
    unfold eta3
    rw [zeta_pow_eq_zeta_mul (d := 20) (k := 3) (a := 17) (by norm_num) (by norm_num),
      zeta_eq_zeta_mul_pow (d := 12) (k := 5) (by norm_num) (by norm_num),
      zeta_eq_zeta_mul_pow (d := 20) (k := 3) (by norm_num) (by norm_num)]
  have hcheck : ∀ (a b c u : ℕ) (hcop : Nat.Coprime u 60),
      (u * a % 60 = 5 ∧ ((u * b % 60 = 3 ∧ u * c % 60 = 51) ∨
        (u * b % 60 = 51 ∧ u * c % 60 = 3))) →
      IsGaloisConjugate (zeta 60 ^ a + zeta 60 ^ b + zeta 60 ^ c) eta3 := by
    intro a b c u hcop hcond
    have halg : IsAlgebraic ℚ (zeta 60 ^ a + zeta 60 ^ b + zeta 60 ^ c) :=
      (((isCyclotomicInt_zeta_pow 60 (by norm_num) a).add
        (isCyclotomicInt_zeta_pow 60 (by norm_num) b)).add
        (isCyclotomicInt_zeta_pow 60 (by norm_num) c)).isAlgebraic
    refine isGaloisConjugate_of_unit (N := 60) u hcop halg ?_
    rw [map_add, map_add, cyclotomicRingHom_zeta_pow, cyclotomicRingHom_zeta_pow,
      cyclotomicRingHom_zeta_pow, heta60]
    have hu : ((ZMod.unitOfCoprime u hcop : ZMod 60)).val = u % 60 := by
      simp [ZMod.unitOfCoprime, ZMod.val_natCast]
    rw [hu, Nat.mod_mul_mod, Nat.mod_mul_mod, Nat.mod_mul_mod]
    rcases hcond with ⟨ha, ⟨hb, hc⟩ | ⟨hb, hc⟩⟩
    · rw [ha, hb, hc]
    · rw [ha, hb, hc]; ring
  have hsimp : zeta 4 * ((if b0 then zeta 6 else zeta 6 ^ 5) +
      (if b1 then zeta 5 else zeta 5 ^ 4) + (if b2 then zeta 5 ^ 2 else zeta 5 ^ 3)) =
      zeta 60 ^ ((15 + if b0 then 10 else 50) % 60) +
      zeta 60 ^ ((15 + if b1 then 12 else 48) % 60) +
      zeta 60 ^ ((15 + if b2 then 24 else 36) % 60) := by
    have hz51 : zeta 5 = zeta 60 ^ 12 := by simpa using hz5 1
    rw [mul_add, mul_add, hz4]
    cases b0 <;> cases b1 <;> cases b2 <;>
      simp only [↓reduceIte, Bool.false_eq_true, hz6, hz51, ← pow_mul, zeta_mul_zeta_pow]
  rw [hsimp]
  cases b0 <;> cases b1 <;> cases b2
  · exact hcheck _ _ _ 1 (by decide) (by decide)
  · exact hcheck _ _ _ 37 (by decide) (by decide)
  · exact hcheck _ _ _ 13 (by decide) (by decide)
  · exact hcheck _ _ _ 49 (by decide) (by decide)
  · exact hcheck _ _ _ 41 (by decide) (by decide)
  · exact hcheck _ _ _ 17 (by decide) (by decide)
  · exact hcheck _ _ _ 53 (by decide) (by decide)
  · exact hcheck _ _ _ 29 (by decide) (by decide)

/-- The 6-term case of Lemma 4.1.3. Let `ξ i`, `i : Fin 3`, be roots of unity such that, for some
root of unity `ρ`, the six numbers `ρ * ξ i` and `-(ρ * (ξ i)⁻¹)` are the terms of
`vanishingSum6`. Then `∑ i, ξ i` is Galois conjugate to `eta3`. -/
lemma real_case_vanishingSum6 {ξ : Fin 3 → ℂ} (hξ : ∀ i, IsRootOfUnity (ξ i))
    {ρ : ℂ} (hρ : IsRootOfUnity ρ)
    (hm : (Finset.univ.val.map fun i => ρ * ξ i) +
          (Finset.univ.val.map fun i => -(ρ * (ξ i)⁻¹)) =
          Finset.univ.val.map vanishingSum6) :
    IsGaloisConjugate (∑ i, ξ i) eta3 := by
  have hfin6 : (Finset.univ : Finset (Fin 6)).val = ↑([0, 1, 2, 3, 4, 5] : List (Fin 6)) := by
    decide
  have hS_list : Finset.univ.val.map vanishingSum6 =
      ↑([zeta 6, zeta 6 ^ 5, zeta 5, zeta 5 ^ 2, zeta 5 ^ 3, zeta 5 ^ 4] : List ℂ) := by
    rw [hfin6, vanishingSum6_eq]; simp
  rw [hS_list] at hm
  have hc1 : -(ρ ^ 2) = 1 := realSum_vanishingSum6_neg_sq_eq_one hξ hρ hm
  let pairs : Fin 3 → ℂ × ℂ :=
    ![(zeta 6, zeta 6 ^ 5), (zeta 5, zeta 5 ^ 4), (zeta 5 ^ 2, zeta 5 ^ 3)]
  have hprod : ∀ j : Fin 3, (pairs j).fst * (pairs j).snd = 1 := by
    intro j; fin_cases j
    · -- evaluate `pairs 0`
      change zeta 6 * zeta 6 ^ 5 = 1; rw [← pow_succ', zeta_pow_self]
    · -- evaluate `pairs 1`
      change zeta 5 * zeta 5 ^ 4 = 1; rw [← pow_succ', zeta_pow_self]
    · -- evaluate `pairs 2`
      change zeta 5 ^ 2 * zeta 5 ^ 3 = 1; rw [← pow_add, zeta_pow_self]
  have hP_eq : (Finset.univ.val.map fun j : Fin 3 => (pairs j).fst) +
      (Finset.univ.val.map fun j : Fin 3 => (pairs j).snd) =
      ↑([zeta 6, zeta 6 ^ 5, zeta 5, zeta 5 ^ 2, zeta 5 ^ 3, zeta 5 ^ 4] : List ℂ) := by
    have hfin3 : (Finset.univ : Finset (Fin 3)).val = ↑([0, 1, 2] : List (Fin 3)) := by decide
    rw [hfin3]
    simp only [Multiset.map_coe, List.map_cons, List.map_nil, pairs, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    ext z; simp only [Multiset.count_add, Multiset.coe_count, List.count_cons, List.count_nil]; ring
  have hnodup : ((Finset.univ.val.map fun j : Fin 3 => (pairs j).fst) +
      (Finset.univ.val.map fun j : Fin 3 => (pairs j).snd)).Nodup := by
    rw [hP_eq]
    have h6_30 : ∀ a : ℕ, zeta 6 ^ a = zeta 30 ^ (5 * a) := fun a =>
      zeta_pow_eq_zeta_mul (d := 6) (k := 5) (a := a) (by norm_num) (by norm_num)
    have h5_30 : ∀ a : ℕ, zeta 5 ^ a = zeta 30 ^ (6 * a) := fun a =>
      zeta_pow_eq_zeta_mul (d := 5) (k := 6) (a := a) (by norm_num) (by norm_num)
    have hconv : ([zeta 6, zeta 6 ^ 5, zeta 5, zeta 5 ^ 2, zeta 5 ^ 3, zeta 5 ^ 4] : List ℂ) =
        ([5, 25, 6, 12, 18, 24] : List ℕ).map (fun a => zeta 30 ^ a) := by
      simp only [List.map_cons, List.map_nil]
      rw [h6_30 5, h5_30 2, h5_30 3, h5_30 4,
        (by simpa using h6_30 1 : zeta 6 = zeta 30 ^ 5),
        (by simpa using h5_30 1 : zeta 5 = zeta 30 ^ 6)]
    rw [hconv, Multiset.coe_nodup]
    exact nodup_map_zeta_pow (N := 30) (by norm_num) (by decide) (by decide)
  obtain ⟨s, hs⟩ := multiset_pairing_choice hξ hc1 hprod hnodup (hm.trans hP_eq.symm)
  have hβ_eq : ∑ i : Fin 3, ξ i =
      ρ⁻¹ * ∑ j : Fin 3, if s j then (pairs j).fst else (pairs j).snd := by
    rw [← hs, ← Finset.mul_sum, ← mul_assoc, inv_mul_cancel₀ hρ.ne_zero, one_mul]
  rw [hβ_eq, Fin.sum_univ_three]
  -- evaluate `pairs` on `0, 1, 2 : Fin 3`
  change IsGaloisConjugate (ρ⁻¹ * ((if s 0 then zeta 6 else zeta 6 ^ 5) +
    (if s 1 then zeta 5 else zeta 5 ^ 4) + (if s 2 then zeta 5 ^ 2 else zeta 5 ^ 3))) eta3
  rcases inv_eq_pm_zeta4 hc1 with hρ4 | hρ4
  · rw [hρ4]; exact realSum_vanishingSum6_sign_choices_conj (s 0) (s 1) (s 2)
  · rw [hρ4, neg_mul]
    exact (isGaloisConjugate_neg (realSum_vanishingSum6_sign_choices_conj (s 0) (s 1) (s 2))).trans
      isGaloisConjugate_eta3_neg.symm

/-- If the numbers `ρ * ξ i` and `-(ρ * (ξ i)⁻¹)`, `i : Fin 4`, are the terms of `vanishingSum8a`,
then `-ρ² = 1`. -/
private lemma realSum_vanishingSum8a_neg_sq_eq_one {ξ : Fin 4 → ℂ} (hξ : ∀ i, IsRootOfUnity (ξ i))
    {ρ : ℂ} (hρ : IsRootOfUnity ρ)
    (hm : (Finset.univ.val.map fun i => ρ * ξ i) +
          (Finset.univ.val.map fun i => -(ρ * (ξ i)⁻¹)) =
          ↑([zeta 6, zeta 6 ^ 5, zeta 7, zeta 7 ^ 2, zeta 7 ^ 3,
             zeta 7 ^ 4, zeta 7 ^ 5, zeta 7 ^ 6] : List ℂ)) :
    -(ρ ^ 2) = 1 := by
  have hc4 : (-(ρ ^ 2)) ^ 4 = 1 := by
    have hp := prod_eq_of_pairing hξ hm
    rw [Multiset.prod_coe] at hp
    simp only [List.prod_cons, List.prod_nil, mul_one] at hp
    have h1 : zeta 6 * (zeta 6 ^ 5 * (zeta 7 * (zeta 7 ^ 2 * (zeta 7 ^ 3 *
        (zeta 7 ^ 4 * (zeta 7 ^ 5 * zeta 7 ^ 6)))))) = 1 := by
      calc zeta 6 * (zeta 6 ^ 5 * (zeta 7 * (zeta 7 ^ 2 * (zeta 7 ^ 3 *
              (zeta 7 ^ 4 * (zeta 7 ^ 5 * zeta 7 ^ 6))))))
          = zeta 6 ^ 6 * (zeta 7 ^ 7) ^ 3 := by ring
        _ = 1 := by rw [zeta_pow_self, zeta_pow_self]; ring
    exact hp.symm.trans h1
  have hmem : (-(ρ ^ 2)) * (zeta 7)⁻¹ ∈
      (↑([zeta 6, zeta 6 ^ 5, zeta 7, zeta 7 ^ 2, zeta 7 ^ 3,
          zeta 7 ^ 4, zeta 7 ^ 5, zeta 7 ^ 6] : List ℂ) : Multiset ℂ) :=
    mul_inv_mem_of_pairing hξ hρ hm (by simp)
  simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hmem
  have h7_to_1 : ∀ y : ℂ, y ^ 7 = 1 → (-(ρ ^ 2)) * (zeta 7)⁻¹ = y → -(ρ ^ 2) = 1 := by
    intro y hy7 hy
    have hc_eq : -(ρ ^ 2) = y * zeta 7 := by
      have := congr_arg (· * zeta 7) hy
      simpa [mul_assoc, inv_mul_cancel₀ (zeta_ne_zero 7)] using this
    have hc7 : (-(ρ ^ 2)) ^ 7 = 1 := by rw [hc_eq, mul_pow, hy7, zeta_pow_self, one_mul]
    have hc8 : (-(ρ ^ 2)) ^ 8 = 1 := by
      calc (-(ρ ^ 2)) ^ 8 = ((-(ρ ^ 2)) ^ 4) ^ 2 := by ring
        _ = 1 := by rw [hc4, one_pow]
    have h1 : (-(ρ ^ 2)) ^ 7 * (-(ρ ^ 2)) = (-(ρ ^ 2)) ^ 8 := by ring
    rw [hc7, one_mul, hc8] at h1; exact h1
  have h6_imp : ∀ y : ℂ, y ^ 6 = 1 → (-(ρ ^ 2)) * (zeta 7)⁻¹ = y → False := by
    intro y hy6 hy
    have hc_eq : -(ρ ^ 2) = y * zeta 7 := by
      have := congr_arg (· * zeta 7) hy
      simpa [mul_assoc, inv_mul_cancel₀ (zeta_ne_zero 7)] using this
    have h1 : (y * zeta 7) ^ 12 = 1 := by
      calc (y * zeta 7) ^ 12 = ((-(ρ ^ 2)) ^ 4) ^ 3 := by rw [hc_eq]; ring
        _ = 1 := by rw [hc4, one_pow]
    rw [mul_pow, show y ^ 12 = (y ^ 6) ^ 2 by ring, hy6, one_pow, one_mul] at h1
    have hdvd := (isPrimitiveRoot_zeta (by norm_num : 0 < 7)).dvd_of_pow_eq_one 12 h1
    norm_num at hdvd
  have hz65 : (zeta 6 ^ 5) ^ 6 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, zeta_pow_self, one_pow]
  rcases hmem with h | h | h | h | h | h | h | h
  · exact absurd h (h6_imp _ (zeta_pow_self 6))
  · exact absurd h (h6_imp _ hz65)
  · exact h7_to_1 _ (zeta_pow_self 7) h
  · exact h7_to_1 _ (by rw [← pow_mul, mul_comm, pow_mul, zeta_pow_self, one_pow]) h
  · exact h7_to_1 _ (by rw [← pow_mul, mul_comm, pow_mul, zeta_pow_self, one_pow]) h
  · exact h7_to_1 _ (by rw [← pow_mul, mul_comm, pow_mul, zeta_pow_self, one_pow]) h
  · exact h7_to_1 _ (by rw [← pow_mul, mul_comm, pow_mul, zeta_pow_self, one_pow]) h
  · exact h7_to_1 _ (by rw [← pow_mul, mul_comm, pow_mul, zeta_pow_self, one_pow]) h

/-- Two sums of four powers of `ζ₈₄` are Galois conjugate if multiplying the exponents of the first
by a unit `u` modulo `84` gives the exponents of the second. -/
private lemma realSum_zeta84_four_sum_conj (e0 e1 e2 e3 t0 t1 t2 t3 u : ℕ) (hcop : Nat.Coprime u 84)
    (hm_eq : ([u * e0 % 84, u * e1 % 84, u * e2 % 84, u * e3 % 84] : Multiset ℕ) =
      ↑([t0, t1, t2, t3] : List ℕ)) :
    IsGaloisConjugate (zeta 84 ^ e0 + zeta 84 ^ e1 + zeta 84 ^ e2 + zeta 84 ^ e3)
      (zeta 84 ^ t0 + zeta 84 ^ t1 + zeta 84 ^ t2 + zeta 84 ^ t3) := by
  have halg : IsAlgebraic ℚ (zeta 84 ^ e0 + zeta 84 ^ e1 + zeta 84 ^ e2 + zeta 84 ^ e3) :=
    ((((isCyclotomicInt_zeta_pow 84 (by norm_num) e0).add
      (isCyclotomicInt_zeta_pow 84 (by norm_num) e1)).add
      (isCyclotomicInt_zeta_pow 84 (by norm_num) e2)).add
      (isCyclotomicInt_zeta_pow 84 (by norm_num) e3)).isAlgebraic
  refine isGaloisConjugate_of_unit (N := 84) u hcop halg ?_
  rw [map_add, map_add, map_add, cyclotomicRingHom_zeta_pow, cyclotomicRingHom_zeta_pow,
    cyclotomicRingHom_zeta_pow, cyclotomicRingHom_zeta_pow]
  have hu : ((ZMod.unitOfCoprime u hcop : ZMod 84)).val = u % 84 := by
    simp [ZMod.unitOfCoprime, ZMod.val_natCast]
  rw [hu, Nat.mod_mul_mod, Nat.mod_mul_mod, Nat.mod_mul_mod, Nat.mod_mul_mod]
  have hsum := congr_arg (fun m : Multiset ℕ => (m.map fun k => zeta 84 ^ k).sum) hm_eq
  simpa only [Multiset.map_coe, List.map_cons, List.map_nil, Multiset.sum_coe,
    List.sum_cons, List.sum_nil, add_zero, add_assoc] using hsum

/-- Each of the sixteen numbers `ζ₄ (ζ₆^{±1} + ζ₇^{±1} + ζ₇^{±2} + ζ₇^{±3})` is Galois conjugate to
`gamma7a` or to `gamma7b`. -/
private lemma realSum_vanishingSum8a_sign_choices_conj (b0 b1 b2 b3 : Bool) :
    IsGaloisConjugate (zeta 4 * ((if b0 then zeta 6 else zeta 6 ^ 5) +
      (if b1 then zeta 7 else zeta 7 ^ 6) + (if b2 then zeta 7 ^ 2 else zeta 7 ^ 5) +
      (if b3 then zeta 7 ^ 3 else zeta 7 ^ 4))) gamma7a ∨
    IsGaloisConjugate (zeta 4 * ((if b0 then zeta 6 else zeta 6 ^ 5) +
      (if b1 then zeta 7 else zeta 7 ^ 6) + (if b2 then zeta 7 ^ 2 else zeta 7 ^ 5) +
      (if b3 then zeta 7 ^ 3 else zeta 7 ^ 4))) gamma7b := by
  have hz4 : zeta 4 = zeta 84 ^ 21 :=
    zeta_eq_zeta_mul_pow (d := 4) (k := 21) (by norm_num) (by norm_num)
  have hz6 : zeta 6 = zeta 84 ^ 14 :=
    zeta_eq_zeta_mul_pow (d := 6) (k := 14) (by norm_num) (by norm_num)
  have hz7 : ∀ a : ℕ, zeta 7 ^ a = zeta 84 ^ (12 * a) := fun a =>
    zeta_pow_eq_zeta_mul (d := 7) (k := 12) (a := a) (by norm_num) (by norm_num)
  have h7a_84 : gamma7a = zeta 84 ^ 75 + zeta 84 ^ 77 + zeta 84 ^ 3 + zeta 84 ^ 15 := by
    unfold gamma7a
    rw [zeta_zpow_eq_pow (by norm_num), zeta_zpow_eq_pow (by norm_num),
      zeta_zpow_eq_pow (by norm_num), zeta_zpow_eq_pow (by norm_num)]
    norm_num
  have h7b_84 : gamma7b = zeta 84 ^ 75 + zeta 84 ^ 77 + zeta 84 ^ 3 + zeta 84 ^ 27 := by
    unfold gamma7b
    rw [zeta_zpow_eq_pow (by norm_num), zeta_zpow_eq_pow (by norm_num),
      zeta_zpow_eq_pow (by norm_num), zeta_zpow_eq_pow (by norm_num)]
    norm_num
  have h4 : ∀ (b2 b3 : Bool),
      IsGaloisConjugate (zeta 84 ^ 35 + zeta 84 ^ 33 +
        zeta 84 ^ ((21 + if b2 then 24 else 60) % 84) +
        zeta 84 ^ ((21 + if b3 then 36 else 48) % 84)) gamma7a ∨
      IsGaloisConjugate (zeta 84 ^ 35 + zeta 84 ^ 33 +
        zeta 84 ^ ((21 + if b2 then 24 else 60) % 84) +
        zeta 84 ^ ((21 + if b3 then 36 else 48) % 84)) gamma7b := by
    intro b2 b3
    rw [h7a_84, h7b_84]
    cases b2 <;> cases b3
    · left; exact realSum_zeta84_four_sum_conj _ _ _ _ _ _ _ _ 79 (by decide) (by decide)
    · left; exact realSum_zeta84_four_sum_conj _ _ _ _ _ _ _ _ 31 (by decide) (by decide)
    · right; exact realSum_zeta84_four_sum_conj _ _ _ _ _ _ _ _ 43 (by decide) (by decide)
    · left; exact realSum_zeta84_four_sum_conj _ _ _ _ _ _ _ _ 43 (by decide) (by decide)
  have hsimp : zeta 4 * ((if b0 then zeta 6 else zeta 6 ^ 5) +
      (if b1 then zeta 7 else zeta 7 ^ 6) + (if b2 then zeta 7 ^ 2 else zeta 7 ^ 5) +
      (if b3 then zeta 7 ^ 3 else zeta 7 ^ 4)) =
      zeta 84 ^ ((21 + if b0 then 14 else 70) % 84) +
      zeta 84 ^ ((21 + if b1 then 12 else 72) % 84) +
      zeta 84 ^ ((21 + if b2 then 24 else 60) % 84) +
      zeta 84 ^ ((21 + if b3 then 36 else 48) % 84) := by
    have hz71 : zeta 7 = zeta 84 ^ 12 := by simpa using hz7 1
    rw [mul_add, mul_add, mul_add, hz4]
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
      simp only [↓reduceIte, Bool.false_eq_true, hz6, hz71, ← pow_mul, zeta_mul_zeta_pow]
  rw [hsimp]
  have hstep1 : ∀ (b1' b2' b3' : Bool),
      IsGaloisConjugate (zeta 84 ^ 35 +
        zeta 84 ^ ((21 + if b1' then 12 else 72) % 84) +
        zeta 84 ^ ((21 + if b2' then 24 else 60) % 84) +
        zeta 84 ^ ((21 + if b3' then 36 else 48) % 84)) gamma7a ∨
      IsGaloisConjugate (zeta 84 ^ 35 +
        zeta 84 ^ ((21 + if b1' then 12 else 72) % 84) +
        zeta 84 ^ ((21 + if b2' then 24 else 60) % 84) +
        zeta 84 ^ ((21 + if b3' then 36 else 48) % 84)) gamma7b := by
    intro b1' b2' b3'
    cases b1'
    · have hconj : IsGaloisConjugate
          (zeta 84 ^ 35 + zeta 84 ^ ((21 + 72) % 84) +
            zeta 84 ^ ((21 + if b2' then 24 else 60) % 84) +
            zeta 84 ^ ((21 + if b3' then 36 else 48) % 84))
          (zeta 84 ^ 35 + zeta 84 ^ 33 +
            zeta 84 ^ ((21 + if !b2' then 24 else 60) % 84) +
            zeta 84 ^ ((21 + if !b3' then 36 else 48) % 84)) := by
        cases b2' <;> cases b3' <;>
          exact realSum_zeta84_four_sum_conj _ _ _ _ _ _ _ _ 13 (by decide) (by decide)
      rcases h4 (!b2') (!b3') with h | h
      · exact Or.inl (hconj.trans h)
      · exact Or.inr (hconj.trans h)
    · exact h4 b2' b3'
  cases b0
  · have hconj : IsGaloisConjugate
        (zeta 84 ^ ((21 + 70) % 84) +
          zeta 84 ^ ((21 + if b1 then 12 else 72) % 84) +
          zeta 84 ^ ((21 + if b2 then 24 else 60) % 84) +
          zeta 84 ^ ((21 + if b3 then 36 else 48) % 84))
        (zeta 84 ^ 35 +
          zeta 84 ^ ((21 + if b1 then 12 else 72) % 84) +
          zeta 84 ^ ((21 + if b2 then 24 else 60) % 84) +
          zeta 84 ^ ((21 + if b3 then 36 else 48) % 84)) := by
      cases b1 <;> cases b2 <;> cases b3 <;>
        exact realSum_zeta84_four_sum_conj _ _ _ _ _ _ _ _ 29 (by decide) (by decide)
    rcases hstep1 b1 b2 b3 with h | h
    · exact Or.inl (hconj.trans h)
    · exact Or.inr (hconj.trans h)
  · exact hstep1 b1 b2 b3

/-- The first 8-term case of Lemma 4.1.3. Let `ξ i`, `i : Fin 4`, be roots of unity such that, for
some root of unity `ρ`, the eight numbers `ρ * ξ i` and `-(ρ * (ξ i)⁻¹)` are the terms of
`vanishingSum8a`. Then `∑ i, ξ i` is Galois conjugate to `gamma7a` or to `gamma7b`. -/
lemma real_case_vanishingSum8a {ξ : Fin 4 → ℂ} (hξ : ∀ i, IsRootOfUnity (ξ i))
    {ρ : ℂ} (hρ : IsRootOfUnity ρ)
    (hm : (Finset.univ.val.map fun i => ρ * ξ i) +
          (Finset.univ.val.map fun i => -(ρ * (ξ i)⁻¹)) =
          Finset.univ.val.map vanishingSum8a) :
    IsGaloisConjugate (∑ i, ξ i) gamma7a ∨ IsGaloisConjugate (∑ i, ξ i) gamma7b := by
  have hfin8 : (Finset.univ : Finset (Fin 8)).val =
      ↑([0, 1, 2, 3, 4, 5, 6, 7] : List (Fin 8)) := by decide
  have hS_list : Finset.univ.val.map vanishingSum8a =
      ↑([zeta 6, zeta 6 ^ 5, zeta 7, zeta 7 ^ 2, zeta 7 ^ 3,
         zeta 7 ^ 4, zeta 7 ^ 5, zeta 7 ^ 6] : List ℂ) := by
    rw [hfin8, vanishingSum8a_eq]; simp
  rw [hS_list] at hm
  have hc1 : -(ρ ^ 2) = 1 := realSum_vanishingSum8a_neg_sq_eq_one hξ hρ hm
  let pairs : Fin 4 → ℂ × ℂ :=
    ![(zeta 6, zeta 6 ^ 5), (zeta 7, zeta 7 ^ 6), (zeta 7 ^ 2, zeta 7 ^ 5),
      (zeta 7 ^ 3, zeta 7 ^ 4)]
  have hprod : ∀ j : Fin 4, (pairs j).fst * (pairs j).snd = 1 := by
    intro j; fin_cases j
    · -- evaluate `pairs 0`
      change zeta 6 * zeta 6 ^ 5 = 1; rw [← pow_succ', zeta_pow_self]
    · -- evaluate `pairs 1`
      change zeta 7 * zeta 7 ^ 6 = 1; rw [← pow_succ', zeta_pow_self]
    · -- evaluate `pairs 2`
      change zeta 7 ^ 2 * zeta 7 ^ 5 = 1; rw [← pow_add, zeta_pow_self]
    · -- evaluate `pairs 3`
      change zeta 7 ^ 3 * zeta 7 ^ 4 = 1; rw [← pow_add, zeta_pow_self]
  have hP_eq : (Finset.univ.val.map fun j : Fin 4 => (pairs j).fst) +
      (Finset.univ.val.map fun j : Fin 4 => (pairs j).snd) =
      ↑([zeta 6, zeta 6 ^ 5, zeta 7, zeta 7 ^ 2, zeta 7 ^ 3,
         zeta 7 ^ 4, zeta 7 ^ 5, zeta 7 ^ 6] : List ℂ) := by
    have hfin4 : (Finset.univ : Finset (Fin 4)).val = ↑([0, 1, 2, 3] : List (Fin 4)) := by decide
    rw [hfin4]
    simp only [Multiset.map_coe, List.map_cons, List.map_nil, pairs, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    ext z; simp only [Multiset.count_add, Multiset.coe_count, List.count_cons, List.count_nil]; ring
  have hnodup : ((Finset.univ.val.map fun j : Fin 4 => (pairs j).fst) +
      (Finset.univ.val.map fun j : Fin 4 => (pairs j).snd)).Nodup := by
    rw [hP_eq]
    have h6_42 : ∀ a : ℕ, zeta 6 ^ a = zeta 42 ^ (7 * a) := fun a =>
      zeta_pow_eq_zeta_mul (d := 6) (k := 7) (a := a) (by norm_num) (by norm_num)
    have h7_42 : ∀ a : ℕ, zeta 7 ^ a = zeta 42 ^ (6 * a) := fun a =>
      zeta_pow_eq_zeta_mul (d := 7) (k := 6) (a := a) (by norm_num) (by norm_num)
    have hconv : ([zeta 6, zeta 6 ^ 5, zeta 7, zeta 7 ^ 2, zeta 7 ^ 3,
        zeta 7 ^ 4, zeta 7 ^ 5, zeta 7 ^ 6] : List ℂ) =
        ([7, 35, 6, 12, 18, 24, 30, 36] : List ℕ).map (fun a => zeta 42 ^ a) := by
      simp only [List.map_cons, List.map_nil]
      rw [h6_42 5, h7_42 2, h7_42 3, h7_42 4, h7_42 5, h7_42 6,
        (by simpa using h6_42 1 : zeta 6 = zeta 42 ^ 7),
        (by simpa using h7_42 1 : zeta 7 = zeta 42 ^ 6)]
    rw [hconv, Multiset.coe_nodup]
    exact nodup_map_zeta_pow (N := 42) (by norm_num) (by decide) (by decide)
  obtain ⟨s, hs⟩ := multiset_pairing_choice hξ hc1 hprod hnodup (hm.trans hP_eq.symm)
  have hβ_eq : ∑ i : Fin 4, ξ i =
      ρ⁻¹ * ∑ j : Fin 4, if s j then (pairs j).fst else (pairs j).snd := by
    rw [← hs, ← Finset.mul_sum, ← mul_assoc, inv_mul_cancel₀ hρ.ne_zero, one_mul]
  rw [hβ_eq, Fin.sum_univ_four]
  -- evaluate `pairs` on `0, 1, 2, 3 : Fin 4`
  change IsGaloisConjugate (ρ⁻¹ * ((if s 0 then zeta 6 else zeta 6 ^ 5) +
    (if s 1 then zeta 7 else zeta 7 ^ 6) + (if s 2 then zeta 7 ^ 2 else zeta 7 ^ 5) +
    (if s 3 then zeta 7 ^ 3 else zeta 7 ^ 4))) gamma7a ∨
    IsGaloisConjugate (ρ⁻¹ * ((if s 0 then zeta 6 else zeta 6 ^ 5) +
    (if s 1 then zeta 7 else zeta 7 ^ 6) + (if s 2 then zeta 7 ^ 2 else zeta 7 ^ 5) +
    (if s 3 then zeta 7 ^ 3 else zeta 7 ^ 4))) gamma7b
  rcases inv_eq_pm_zeta4 hc1 with hρ4 | hρ4
  · rw [hρ4]; exact realSum_vanishingSum8a_sign_choices_conj (s 0) (s 1) (s 2) (s 3)
  · rw [hρ4, neg_mul]
    rcases realSum_vanishingSum8a_sign_choices_conj (s 0) (s 1) (s 2) (s 3) with h | h
    · exact Or.inl ((isGaloisConjugate_neg h).trans isGaloisConjugate_gamma7a_neg.symm)
    · exact Or.inr ((isGaloisConjugate_neg h).trans isGaloisConjugate_gamma7b_neg.symm)

private lemma realSum_zeta6_add_pow_five : zeta 6 + zeta 6 ^ 5 = 1 := by
  have h3 : 1 + zeta 3 + zeta 3 ^ 2 = 0 := by
    have h1 : (zeta 3 - 1) * (1 + zeta 3 + zeta 3 ^ 2) = zeta 3 ^ 3 - 1 := by ring
    rw [zeta_pow_self, sub_self] at h1
    have hne : zeta 3 ≠ 1 := by
      intro h
      have hdvd := (isPrimitiveRoot_zeta (by norm_num : 0 < 3)).dvd_of_pow_eq_one 1
        (by simpa using h)
      norm_num at hdvd
    exact (mul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr hne)
  have hz6_1 : zeta 6 = -(zeta 3 ^ 2) := by
    have hm1 : (-1 : ℂ) = zeta 6 ^ 3 := neg_one_eq_zeta_even 3 (by norm_num)
    have h36 : zeta 3 ^ 2 = zeta 6 ^ 4 :=
      zeta_pow_eq_zeta_mul (d := 3) (k := 2) (a := 2) (by norm_num) (by norm_num)
    calc zeta 6 = zeta 6 ^ 7 := by rw [zeta_pow_mod]; norm_num
      _ = zeta 6 ^ 3 * zeta 6 ^ 4 := by ring
      _ = -(zeta 3 ^ 2) := by rw [← hm1, ← h36]; ring
  have hz6_5 : zeta 6 ^ 5 = -(zeta 3) := by
    have hm1 : (-1 : ℂ) = zeta 6 ^ 3 := neg_one_eq_zeta_even 3 (by norm_num)
    have h36 : zeta 3 = zeta 6 ^ 2 :=
      zeta_eq_zeta_mul_pow (d := 3) (k := 2) (by norm_num) (by norm_num)
    calc zeta 6 ^ 5 = zeta 6 ^ 3 * zeta 6 ^ 2 := by ring
      _ = -(zeta 3) := by rw [← hm1, ← h36]; ring
  rw [hz6_5, hz6_1]; linear_combination -h3

private lemma realSum_zeta5_sum_zero :
    1 + zeta 5 + zeta 5 ^ 2 + zeta 5 ^ 3 + zeta 5 ^ 4 = 0 := by
  have h1 : (zeta 5 - 1) * (1 + zeta 5 + zeta 5 ^ 2 + zeta 5 ^ 3 + zeta 5 ^ 4) =
      zeta 5 ^ 5 - 1 := by ring
  rw [zeta_pow_self, sub_self] at h1
  have hne : zeta 5 ≠ 1 := by
    intro h
    have hdvd := (isPrimitiveRoot_zeta (by norm_num : 0 < 5)).dvd_of_pow_eq_one 1
      (by simpa using h)
    norm_num at hdvd
  exact (mul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr hne)

private lemma realSum_fiveCosetSplit_shift_D {ξ : Fin 4 → ℂ} {D : Finset (Fin 5)} {ρ : ℂ}
    (hρ : IsRootOfUnity ρ)
    (hm : (Finset.univ.val.map fun i => ρ * ξ i) +
          (Finset.univ.val.map fun i => -(ρ * (ξ i)⁻¹)) =
          (D.val.map fun a => zeta 5 ^ a.val * zeta 6) +
          (D.val.map fun a => zeta 5 ^ a.val * zeta 6 ^ 5) +
          ((Finset.univ \ D).val.map fun a => zeta 5 ^ a.val)) :
    ∃ (ρ' : ℂ) (D' : Finset (Fin 5)), IsRootOfUnity ρ' ∧
      (D' = {0, 1, 4} ∨ D' = {0, 2, 3}) ∧
      (Finset.univ.val.map fun i => ρ' * ξ i) +
      (Finset.univ.val.map fun i => -(ρ' * (ξ i)⁻¹)) =
      (D'.val.map fun a => zeta 5 ^ a.val * zeta 6) +
      (D'.val.map fun a => zeta 5 ^ a.val * zeta 6 ^ 5) +
      ((Finset.univ \ D').val.map fun a => zeta 5 ^ a.val) := by
  have hD3 : D.card = 3 := by
    have hcard := congr_arg Multiset.card hm
    simp only [Multiset.card_add, Multiset.card_map, Finset.card_val, Finset.card_univ,
      Fintype.card_fin] at hcard
    have hsdiff : (Finset.univ \ D).card = 5 - D.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ D), Finset.card_univ, Fintype.card_fin]
    have hle : D.card ≤ 5 := by simpa using Finset.card_le_univ D
    omega
  let c : Fin 5 := (3 : Fin 5) * ∑ a ∈ D, a
  let D' : Finset (Fin 5) := D.image (c + ·)
  let ρ' : ℂ := zeta 5 ^ c.val * ρ
  have hρ' : IsRootOfUnity ρ' := (isRootOfUnity_zeta_pow 5 (by norm_num) _).mul hρ
  have hm' : (Finset.univ.val.map fun i => ρ' * ξ i) +
      (Finset.univ.val.map fun i => -(ρ' * (ξ i)⁻¹)) =
      (D'.val.map fun a => zeta 5 ^ a.val * zeta 6) +
      (D'.val.map fun a => zeta 5 ^ a.val * zeta 6 ^ 5) +
      ((Finset.univ \ D').val.map fun a => zeta 5 ^ a.val) := by
    have hinj : Function.Injective (fun a : Fin 5 => c + a) := add_right_injective c
    have hmul := congr_arg (Multiset.map (fun z : ℂ => zeta 5 ^ c.val * z)) hm
    simp only [Multiset.map_add, Multiset.map_map, Function.comp_def] at hmul
    have hlhs : (Finset.univ.val.map fun i => ρ' * ξ i) +
        (Finset.univ.val.map fun i => -(ρ' * (ξ i)⁻¹)) =
        (Finset.univ.val.map fun i => zeta 5 ^ c.val * (ρ * ξ i)) +
        (Finset.univ.val.map fun i => zeta 5 ^ c.val * -(ρ * (ξ i)⁻¹)) := by
      congr 1
      · apply Multiset.map_congr rfl; intro i _; dsimp only [ρ']; ring
      · apply Multiset.map_congr rfl; intro i _; dsimp only [ρ']; ring
    rw [hlhs, hmul]
    have hsdiff : Finset.univ \ D' = (Finset.univ \ D).image (c + ·) := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, D', Finset.mem_image]
      constructor
      · intro hx; exact ⟨x - c, fun hD => hx ⟨x - c, hD, add_sub_cancel c x⟩, add_sub_cancel c x⟩
      · rintro ⟨a, ha, rfl⟩ ⟨b, hb, hcb⟩; exact ha (hinj hcb ▸ hb)
    have hsh : ∀ a : Fin 5, zeta 5 ^ c.val * zeta 5 ^ a.val = zeta 5 ^ (c + a).val := fun a => by
      rw [← pow_add, zeta_pow_mod, Fin.val_add]
    have h1 : (D.val.map fun a => zeta 5 ^ c.val * (zeta 5 ^ a.val * zeta 6)) =
        (D'.val.map fun a => zeta 5 ^ a.val * zeta 6) := by
      rw [Finset.image_val_of_injOn (fun _ _ _ _ h => hinj h), Multiset.map_map]
      apply Multiset.map_congr rfl; intro a _; dsimp only [Function.comp_def]
      rw [← mul_assoc, hsh]
    have h2 : (D.val.map fun a => zeta 5 ^ c.val * (zeta 5 ^ a.val * zeta 6 ^ 5)) =
        (D'.val.map fun a => zeta 5 ^ a.val * zeta 6 ^ 5) := by
      rw [Finset.image_val_of_injOn (fun _ _ _ _ h => hinj h), Multiset.map_map]
      apply Multiset.map_congr rfl; intro a _; dsimp only [Function.comp_def]
      rw [← mul_assoc, hsh]
    have h3 : ((Finset.univ \ D).val.map fun a => zeta 5 ^ c.val * zeta 5 ^ a.val) =
        ((Finset.univ \ D').val.map fun a => zeta 5 ^ a.val) := by
      rw [hsdiff, Finset.image_val_of_injOn (fun _ _ _ _ h => hinj h), Multiset.map_map]
      apply Multiset.map_congr rfl; intro a _; exact hsh a
    rw [h1, h2, h3]
  have hD'3 : D'.card = 3 := by
    rw [Finset.card_image_of_injective _ (add_right_injective c), hD3]
  have hD'_sum : ∑ a ∈ D', a = 0 := by
    have hsum : ∑ a ∈ D', a = ∑ a ∈ D, (c + a) :=
      Finset.sum_image (fun _ _ _ _ h => add_right_injective c h)
    rw [hsum, Finset.sum_add_distrib, Finset.sum_const, hD3]
    dsimp only [c]
    generalize hS : (∑ a ∈ D, a) = S
    fin_cases S <;> decide
  have hD'_cases : D' = {0, 1, 4} ∨ D' = {0, 2, 3} := by
    obtain ⟨a, b, d, hab, had, hbd, hEq⟩ := Finset.card_eq_three.mp hD'3
    rw [hEq] at hD'_sum ⊢
    rw [Finset.sum_insert (by simp [hab, had]), Finset.sum_insert (by simp [hbd]),
      Finset.sum_singleton] at hD'_sum
    have htri : ∀ x y z : Fin 5, x ≠ y → x ≠ z → y ≠ z → x + (y + z) = 0 →
        ({x, y, z} : Finset (Fin 5)) = {0, 1, 4} ∨
        ({x, y, z} : Finset (Fin 5)) = {0, 2, 3} := by decide
    exact htri a b d hab had hbd hD'_sum
  exact ⟨ρ', D', hρ', hD'_cases, hm'⟩

private lemma realSum_fiveCosetSplit_neg_sq_eq_one {ξ : Fin 4 → ℂ} (hξ : ∀ i, IsRootOfUnity (ξ i))
    {ρ' : ℂ} (hρ' : IsRootOfUnity ρ') {a x : ℕ} (hax : (a = 2 ∧ x = 1) ∨ (a = 1 ∧ x = 2))
    (hmS : (Finset.univ.val.map fun i => ρ' * ξ i) +
      (Finset.univ.val.map fun i => -(ρ' * (ξ i)⁻¹)) =
      ↑([zeta 5 ^ a, zeta 5 ^ (5 - a), zeta 6, zeta 6 ^ 5,
         zeta 5 ^ x * zeta 6, zeta 5 ^ (5 - x) * zeta 6 ^ 5,
         zeta 5 ^ (5 - x) * zeta 6, zeta 5 ^ x * zeta 6 ^ 5] : List ℂ)) :
    -(ρ' ^ 2) = 1 := by
  have hc4 : (-(ρ' ^ 2)) ^ 4 = 1 := by
    have hp := prod_eq_of_pairing hξ hmS
    rw [Multiset.prod_coe] at hp
    simp only [List.prod_cons, List.prod_nil, mul_one] at hp
    have h1 : zeta 5 ^ a * (zeta 5 ^ (5 - a) * (zeta 6 * (zeta 6 ^ 5 *
        (zeta 5 ^ x * zeta 6 * (zeta 5 ^ (5 - x) * zeta 6 ^ 5 *
          (zeta 5 ^ (5 - x) * zeta 6 * (zeta 5 ^ x * zeta 6 ^ 5))))))) = 1 := by
      rcases hax with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · calc zeta 5 ^ 2 * (zeta 5 ^ 3 * (zeta 6 * (zeta 6 ^ 5 *
              (zeta 5 ^ 1 * zeta 6 * (zeta 5 ^ 4 * zeta 6 ^ 5 *
                (zeta 5 ^ 4 * zeta 6 * (zeta 5 ^ 1 * zeta 6 ^ 5)))))))
            = (zeta 5 ^ 5) ^ 3 * (zeta 6 ^ 6) ^ 3 := by ring
          _ = 1 := by rw [zeta_pow_self, zeta_pow_self]; ring
      · calc zeta 5 ^ 1 * (zeta 5 ^ 4 * (zeta 6 * (zeta 6 ^ 5 *
              (zeta 5 ^ 2 * zeta 6 * (zeta 5 ^ 3 * zeta 6 ^ 5 *
                (zeta 5 ^ 3 * zeta 6 * (zeta 5 ^ 2 * zeta 6 ^ 5)))))))
            = (zeta 5 ^ 5) ^ 3 * (zeta 6 ^ 6) ^ 3 := by ring
          _ = 1 := by rw [zeta_pow_self, zeta_pow_self]; ring
    exact hp.symm.trans h1
  have hmem : (-(ρ' ^ 2)) * (zeta 5 ^ a)⁻¹ ∈
      (↑([zeta 5 ^ a, zeta 5 ^ (5 - a), zeta 6, zeta 6 ^ 5,
         zeta 5 ^ x * zeta 6, zeta 5 ^ (5 - x) * zeta 6 ^ 5,
         zeta 5 ^ (5 - x) * zeta 6, zeta 5 ^ x * zeta 6 ^ 5] : List ℂ) : Multiset ℂ) :=
    mul_inv_mem_of_pairing hξ hρ' hmS (by simp)
  have hc30 : (-(ρ' ^ 2)) ^ 30 = 1 := by
    have hy30 : ∀ y ∈ ([zeta 5 ^ a, zeta 5 ^ (5 - a), zeta 6, zeta 6 ^ 5,
         zeta 5 ^ x * zeta 6, zeta 5 ^ (5 - x) * zeta 6 ^ 5,
         zeta 5 ^ (5 - x) * zeta 6, zeta 5 ^ x * zeta 6 ^ 5] : List ℂ), y ^ 30 = 1 := by
      intro y hy
      have h5 : ∀ k : ℕ, (zeta 5 ^ k) ^ 30 = 1 := fun k => by
        rw [← pow_mul, show k * 30 = 5 * (6 * k) by ring, pow_mul, zeta_pow_self, one_pow]
      have h6 : ∀ k : ℕ, (zeta 6 ^ k) ^ 30 = 1 := fun k => by
        rw [← pow_mul, show k * 30 = 6 * (5 * k) by ring, pow_mul, zeta_pow_self, one_pow]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [mul_pow, h5, h6, show zeta 6 ^ 30 = 1 by simpa using h6 1]
    have h1 := hy30 _ (Multiset.mem_coe.mp hmem)
    have hc_eq : -(ρ' ^ 2) = (-(ρ' ^ 2) * (zeta 5 ^ a)⁻¹) * zeta 5 ^ a := by
      rw [mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ (zeta_ne_zero 5)), mul_one]
    rw [hc_eq, mul_pow, h1, one_mul, ← pow_mul, show a * 30 = 5 * (6 * a) by ring,
      pow_mul, zeta_pow_self, one_pow]
  have hc2 : (-(ρ' ^ 2)) ^ 2 = 1 := by
    have h32 : (-(ρ' ^ 2)) ^ 32 = 1 := by
      calc (-(ρ' ^ 2)) ^ 32 = ((-(ρ' ^ 2)) ^ 4) ^ 8 := by ring
        _ = 1 := by rw [hc4, one_pow]
    have h1 : (-(ρ' ^ 2)) ^ 30 * (-(ρ' ^ 2)) ^ 2 = (-(ρ' ^ 2)) ^ 32 := by ring
    rw [hc30, one_mul, h32] at h1; exact h1
  rcases sq_eq_one_iff.mp hc2 with h1 | hm1
  · exact h1
  · exfalso
    rw [hm1] at hmem
    have h5_eq : ((-1 : ℂ) * (zeta 5 ^ a)⁻¹) ^ 5 = -1 := by
      rw [mul_pow, inv_pow, ← pow_mul, mul_comm a 5, pow_mul, zeta_pow_self, one_pow, inv_one,
        mul_one]
      norm_num
    have h5_ne : ∀ y ∈ ([zeta 5 ^ a, zeta 5 ^ (5 - a), zeta 6, zeta 6 ^ 5,
         zeta 5 ^ x * zeta 6, zeta 5 ^ (5 - x) * zeta 6 ^ 5,
         zeta 5 ^ (5 - x) * zeta 6, zeta 5 ^ x * zeta 6 ^ 5] : List ℂ), y ^ 5 ≠ -1 := by
      intro y hy
      have h5 : ∀ k : ℕ, (zeta 5 ^ k) ^ 5 = 1 := fun k => by
        rw [← pow_mul, mul_comm, pow_mul, zeta_pow_self, one_pow]
      have hz65_ne : zeta 6 ^ 5 ≠ -1 := fun h => by
        have h6 : (zeta 6 ^ 5) ^ 2 = 1 := by rw [h]; norm_num
        rw [← pow_mul] at h6
        have hdvd := (isPrimitiveRoot_zeta (by norm_num : 0 < 6)).dvd_of_pow_eq_one 10 h6
        norm_num at hdvd
      have hz6_ne : zeta 6 ≠ -1 := fun h => by
        have h6 : zeta 6 ^ 2 = 1 := by rw [h]; norm_num
        have hdvd := (isPrimitiveRoot_zeta (by norm_num : 0 < 6)).dvd_of_pow_eq_one 2 h6
        norm_num at hdvd
      have hz6_25 : (zeta 6 ^ 5) ^ 5 = zeta 6 := by rw [← pow_mul, zeta_pow_mod]; norm_num
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [h5]; norm_num
      · rw [h5]; norm_num
      · exact hz65_ne
      · rw [hz6_25]; exact hz6_ne
      · rw [mul_pow, h5, one_mul]; exact hz65_ne
      · rw [mul_pow, h5, one_mul, hz6_25]; exact hz6_ne
      · rw [mul_pow, h5, one_mul]; exact hz65_ne
      · rw [mul_pow, h5, one_mul, hz6_25]; exact hz6_ne
    exact h5_ne _ (Multiset.mem_coe.mp hmem) h5_eq

private lemma realSum_fiveCosetSplit_pairing_choice {ξ : Fin 4 → ℂ} (hξ : ∀ i, IsRootOfUnity (ξ i))
    {ρ' : ℂ} (hρ' : IsRootOfUnity ρ') (hc1 : -(ρ' ^ 2) = 1)
    {a x : ℕ} (hax : (a = 2 ∧ x = 1) ∨ (a = 1 ∧ x = 2))
    (hmS : (Finset.univ.val.map fun i => ρ' * ξ i) +
      (Finset.univ.val.map fun i => -(ρ' * (ξ i)⁻¹)) =
      ↑([zeta 5 ^ a, zeta 5 ^ (5 - a), zeta 6, zeta 6 ^ 5,
         zeta 5 ^ x * zeta 6, zeta 5 ^ (5 - x) * zeta 6 ^ 5,
         zeta 5 ^ (5 - x) * zeta 6, zeta 5 ^ x * zeta 6 ^ 5] : List ℂ)) :
    ∃ b0 b1 b2 b3 : Bool,
      ∑ i : Fin 4, ξ i = ρ'⁻¹ * ((if b0 then zeta 5 ^ a else zeta 5 ^ (5 - a)) +
        (if b1 then zeta 6 else zeta 6 ^ 5) +
        (if b2 then zeta 5 ^ x * zeta 6 else zeta 5 ^ (5 - x) * zeta 6 ^ 5) +
        (if b3 then zeta 5 ^ (5 - x) * zeta 6 else zeta 5 ^ x * zeta 6 ^ 5)) := by
  let pairs : Fin 4 → ℂ × ℂ :=
    ![(zeta 5 ^ a, zeta 5 ^ (5 - a)), (zeta 6, zeta 6 ^ 5),
      (zeta 5 ^ x * zeta 6, zeta 5 ^ (5 - x) * zeta 6 ^ 5),
      (zeta 5 ^ (5 - x) * zeta 6, zeta 5 ^ x * zeta 6 ^ 5)]
  have hprod : ∀ j : Fin 4, (pairs j).fst * (pairs j).snd = 1 := by
    intro j
    rcases hax with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_cases j <;>
      simp only [pairs, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    · rw [← pow_add]; exact zeta_pow_self 5
    · rw [← pow_succ']; exact zeta_pow_self 6
    · calc zeta 5 ^ 1 * zeta 6 * (zeta 5 ^ 4 * zeta 6 ^ 5) = zeta 5 ^ 5 * zeta 6 ^ 6 := by ring
        _ = 1 := by rw [zeta_pow_self, zeta_pow_self, mul_one]
    · calc zeta 5 ^ 4 * zeta 6 * (zeta 5 ^ 1 * zeta 6 ^ 5) = zeta 5 ^ 5 * zeta 6 ^ 6 := by ring
        _ = 1 := by rw [zeta_pow_self, zeta_pow_self, mul_one]
    · rw [← pow_add]; exact zeta_pow_self 5
    · rw [← pow_succ']; exact zeta_pow_self 6
    · calc zeta 5 ^ 2 * zeta 6 * (zeta 5 ^ 3 * zeta 6 ^ 5) = zeta 5 ^ 5 * zeta 6 ^ 6 := by ring
        _ = 1 := by rw [zeta_pow_self, zeta_pow_self, mul_one]
    · calc zeta 5 ^ 3 * zeta 6 * (zeta 5 ^ 2 * zeta 6 ^ 5) = zeta 5 ^ 5 * zeta 6 ^ 6 := by ring
        _ = 1 := by rw [zeta_pow_self, zeta_pow_self, mul_one]
  have hP_eq : (Finset.univ.val.map fun j : Fin 4 => (pairs j).fst) +
      (Finset.univ.val.map fun j : Fin 4 => (pairs j).snd) =
      ↑([zeta 5 ^ a, zeta 5 ^ (5 - a), zeta 6, zeta 6 ^ 5,
         zeta 5 ^ x * zeta 6, zeta 5 ^ (5 - x) * zeta 6 ^ 5,
         zeta 5 ^ (5 - x) * zeta 6, zeta 5 ^ x * zeta 6 ^ 5] : List ℂ) := by
    have hfin4 : (Finset.univ : Finset (Fin 4)).val = ↑([0, 1, 2, 3] : List (Fin 4)) := by decide
    rw [hfin4]
    simp only [Multiset.map_coe, List.map_cons, List.map_nil, pairs, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    ext z; simp only [Multiset.count_add, Multiset.coe_count, List.count_cons, List.count_nil]; ring
  have hnodup : ((Finset.univ.val.map fun j : Fin 4 => (pairs j).fst) +
      (Finset.univ.val.map fun j : Fin 4 => (pairs j).snd)).Nodup := by
    rw [hP_eq]
    have h5_30 : ∀ k : ℕ, zeta 5 ^ k = zeta 30 ^ (6 * k) := fun k =>
      zeta_pow_eq_zeta_mul (d := 5) (k := 6) (a := k) (by norm_num) (by norm_num)
    have h6_30 : ∀ k : ℕ, zeta 6 ^ k = zeta 30 ^ (5 * k) := fun k =>
      zeta_pow_eq_zeta_mul (d := 6) (k := 5) (a := k) (by norm_num) (by norm_num)
    rcases hax with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hconv : ([zeta 5 ^ 2, zeta 5 ^ 3, zeta 6, zeta 6 ^ 5,
          zeta 5 ^ 1 * zeta 6, zeta 5 ^ 4 * zeta 6 ^ 5,
          zeta 5 ^ 4 * zeta 6, zeta 5 ^ 1 * zeta 6 ^ 5] : List ℂ) =
          ([12, 18, 5, 25, 11, 19, 29, 1] : List ℕ).map (fun k => zeta 30 ^ k) := by
        simp only [List.map_cons, List.map_nil]
        rw [h6_30 5]
        simp only [h5_30, show zeta 6 = zeta 30 ^ 5 by simpa using h6_30 1, zeta_mul_zeta_pow]
      rw [hconv, Multiset.coe_nodup]
      exact nodup_map_zeta_pow (N := 30) (by norm_num) (by decide) (by decide)
    · have hconv : ([zeta 5 ^ 1, zeta 5 ^ 4, zeta 6, zeta 6 ^ 5,
          zeta 5 ^ 2 * zeta 6, zeta 5 ^ 3 * zeta 6 ^ 5,
          zeta 5 ^ 3 * zeta 6, zeta 5 ^ 2 * zeta 6 ^ 5] : List ℂ) =
          ([6, 24, 5, 25, 17, 13, 23, 7] : List ℕ).map (fun k => zeta 30 ^ k) := by
        simp only [List.map_cons, List.map_nil]
        rw [h6_30 5]
        simp only [h5_30, show zeta 6 = zeta 30 ^ 5 by simpa using h6_30 1, zeta_mul_zeta_pow]
      rw [hconv, Multiset.coe_nodup]
      exact nodup_map_zeta_pow (N := 30) (by norm_num) (by decide) (by decide)
  obtain ⟨s, hs⟩ := multiset_pairing_choice hξ hc1 hprod hnodup (hmS.trans hP_eq.symm)
  refine ⟨s 0, s 1, s 2, s 3, ?_⟩
  have hβ_eq : ∑ i : Fin 4, ξ i =
      ρ'⁻¹ * ∑ j : Fin 4, if s j then (pairs j).fst else (pairs j).snd := by
    rw [← hs, ← Finset.mul_sum, ← mul_assoc, inv_mul_cancel₀ hρ'.ne_zero, one_mul]
  rw [hβ_eq, Fin.sum_univ_four]
  rfl

private lemma realSum_fiveCosetSplit_collapse3 {β ρ'inv u : ℂ} (hnum : numRoots β = 4)
    (hρ'inv : IsRootOfUnity ρ'inv) (hu : IsRootOfUnity u) (b1 : Bool) (k : ℕ)
    (hcol : β = ρ'inv * u + ρ'inv * (if b1 then zeta 6 else zeta 6 ^ 5) +
      ρ'inv * zeta 5 ^ k) : False := by
  have hle3 : numRoots β ≤ 3 :=
    numRoots_le_of_sum
      ![ρ'inv * u, ρ'inv * (if b1 then zeta 6 else zeta 6 ^ 5), ρ'inv * zeta 5 ^ k]
      (fun i => by
        fin_cases i
        · exact hρ'inv.mul hu
        · cases b1
          · exact hρ'inv.mul (isRootOfUnity_zeta_pow 6 (by norm_num) 5)
          · exact hρ'inv.mul (isRootOfUnity_zeta (by norm_num))
        · exact hρ'inv.mul (isRootOfUnity_zeta_pow 5 (by norm_num) _))
      (by rw [Fin.sum_univ_three]; exact hcol.symm)
  omega

private lemma realSum_fiveCosetSplit_resolve_signs {β ρ' : ℂ} (hnum : numRoots β = 4)
    (hρ' : IsRootOfUnity ρ') (hc1 : -(ρ' ^ 2) = 1)
    {a x : ℕ} (hax : (a = 2 ∧ x = 1) ∨ (a = 1 ∧ x = 2)) (b0 b1 b2 b3 : Bool)
    (hβ_eq : β = ρ'⁻¹ * ((if b0 then zeta 5 ^ a else zeta 5 ^ (5 - a)) +
      (if b1 then zeta 6 else zeta 6 ^ 5) +
      (if b2 then zeta 5 ^ x * zeta 6 else zeta 5 ^ (5 - x) * zeta 6 ^ 5) +
      (if b3 then zeta 5 ^ (5 - x) * zeta 6 else zeta 5 ^ x * zeta 6 ^ 5))) :
    ∃ (ω₁ ω₂ : ℂ), IsRootOfUnity ω₁ ∧ IsRootOfUnity ω₂ ∧
      β = ω₁ + ω₁⁻¹ + ω₂ + ω₂⁻¹ := by
  have hz6_add : zeta 6 + zeta 6 ^ 5 = 1 := realSum_zeta6_add_pow_five
  have hz5_sum : 1 + zeta 5 ^ x + zeta 5 ^ (5 - x) + zeta 5 ^ a + zeta 5 ^ (5 - a) = 0 := by
    rcases hax with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linear_combination realSum_zeta5_sum_zero
  have hρ'inv : IsRootOfUnity ρ'⁻¹ := hρ'.inv
  let u : ℂ := if b0 then zeta 5 ^ a else zeta 5 ^ (5 - a)
  let u' : ℂ := if b0 then zeta 5 ^ (5 - a) else zeta 5 ^ a
  have hu_root : IsRootOfUnity u := by
    dsimp only [u]; split_ifs <;> exact isRootOfUnity_zeta_pow 5 (by norm_num) _
  have hu'_root : IsRootOfUnity u' := by
    dsimp only [u']; split_ifs <;> exact isRootOfUnity_zeta_pow 5 (by norm_num) _
  have hu_inv : u * u' = 1 := by
    dsimp only [u, u']
    rcases hax with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases b0 <;>
      simp only [↓reduceIte, Bool.false_eq_true, ← pow_add] <;> exact zeta_pow_self 5
  have hu_sum : 1 + zeta 5 ^ x + zeta 5 ^ (5 - x) = -(u + u') := by
    dsimp only [u, u']
    cases b0 <;> simp only [↓reduceIte, Bool.false_eq_true] <;> linear_combination hz5_sum
  have hpair_inv : ∀ z : ℂ, z ≠ 0 → -(ρ'⁻¹ * z⁻¹) = (ρ'⁻¹ * z)⁻¹ := by
    intro z hz
    have hmul : (ρ'⁻¹ * z) * (-(ρ'⁻¹ * z⁻¹)) = 1 := by
      have hinv2 : -(ρ'⁻¹ ^ 2) = 1 := by
        rw [inv_pow]
        have hsq : ρ' ^ 2 = -1 := by linear_combination -hc1
        rw [hsq]; norm_num
      calc (ρ'⁻¹ * z) * (-(ρ'⁻¹ * z⁻¹)) = (-(ρ'⁻¹ ^ 2)) * (z * z⁻¹) := by ring
        _ = 1 := by rw [hinv2, mul_inv_cancel₀ hz, mul_one]
    exact eq_inv_of_mul_eq_one_right hmul
  cases b2 <;> cases b3
  · cases b1
    · exfalso
      have hcol : β = ρ'⁻¹ * (u * zeta 6) + (-(ρ'⁻¹ * (u' * zeta 6 ^ 5))) := by
        rw [hβ_eq]; simp only [Bool.false_eq_true, ↓reduceIte]
        -- fold the `if b0` term as `u`
        change ρ'⁻¹ * (u + zeta 6 ^ 5 + zeta 5 ^ (5 - x) * zeta 6 ^ 5 +
            zeta 5 ^ x * zeta 6 ^ 5) = _
        linear_combination ρ'⁻¹ * zeta 6 ^ 5 * hu_sum - ρ'⁻¹ * u * hz6_add
      have hle2 : numRoots β ≤ 2 :=
        numRoots_le_of_sum ![ρ'⁻¹ * (u * zeta 6), -(ρ'⁻¹ * (u' * zeta 6 ^ 5))]
          (fun i => by
            fin_cases i
            · exact hρ'inv.mul (hu_root.mul (isRootOfUnity_zeta (by norm_num)))
            · exact (hρ'inv.mul (hu'_root.mul (isRootOfUnity_zeta_pow 6 (by norm_num) 5))).neg)
          (by rw [Fin.sum_univ_two]; exact hcol.symm)
      omega
    · refine ⟨ρ'⁻¹ * zeta 6, ρ'⁻¹ * (u * zeta 6),
        hρ'inv.mul (isRootOfUnity_zeta (by norm_num)),
        hρ'inv.mul (hu_root.mul (isRootOfUnity_zeta (by norm_num))), ?_⟩
      have hz6_inv : (zeta 6)⁻¹ = zeta 6 ^ 5 :=
        (eq_inv_of_mul_eq_one_right (by rw [← pow_succ', zeta_pow_self])).symm
      have huz_inv : (u * zeta 6)⁻¹ = u' * zeta 6 ^ 5 := by
        rw [mul_inv, eq_inv_of_mul_eq_one_right hu_inv, hz6_inv]
      rw [← hpair_inv (zeta 6) (zeta_ne_zero 6), hz6_inv,
        ← hpair_inv (u * zeta 6) (mul_ne_zero hu_root.ne_zero (zeta_ne_zero 6)), huz_inv, hβ_eq]
      simp only [↓reduceIte, Bool.false_eq_true]
      -- fold the `if b0` term as `u`
      change ρ'⁻¹ * (u + zeta 6 + zeta 5 ^ (5 - x) * zeta 6 ^ 5 + zeta 5 ^ x * zeta 6 ^ 5) = _
      linear_combination ρ'⁻¹ * zeta 6 ^ 5 * hu_sum - ρ'⁻¹ * u * hz6_add
  · exact absurd (by
      rw [hβ_eq]; simp only [↓reduceIte, Bool.false_eq_true]
      -- fold the `if b0` term as `u`
      change ρ'⁻¹ * (u + (if b1 then zeta 6 else zeta 6 ^ 5) +
          zeta 5 ^ (5 - x) * zeta 6 ^ 5 + zeta 5 ^ (5 - x) * zeta 6) = _
      linear_combination ρ'⁻¹ * zeta 5 ^ (5 - x) * hz6_add)
      (realSum_fiveCosetSplit_collapse3 hnum hρ'inv hu_root b1 (5 - x))
  · exact absurd (by
      rw [hβ_eq]; simp only [↓reduceIte, Bool.false_eq_true]
      -- fold the `if b0` term as `u`
      change ρ'⁻¹ * (u + (if b1 then zeta 6 else zeta 6 ^ 5) +
          zeta 5 ^ x * zeta 6 + zeta 5 ^ x * zeta 6 ^ 5) = _
      linear_combination ρ'⁻¹ * zeta 5 ^ x * hz6_add)
      (realSum_fiveCosetSplit_collapse3 hnum hρ'inv hu_root b1 x)
  · cases b1
    · refine ⟨ρ'⁻¹ * zeta 6 ^ 5, ρ'⁻¹ * (u * zeta 6 ^ 5),
        hρ'inv.mul (isRootOfUnity_zeta_pow 6 (by norm_num) 5),
        hρ'inv.mul (hu_root.mul (isRootOfUnity_zeta_pow 6 (by norm_num) 5)), ?_⟩
      have hz65_inv : (zeta 6 ^ 5)⁻¹ = zeta 6 :=
        (eq_inv_of_mul_eq_one_right (by rw [← pow_succ, zeta_pow_self])).symm
      have huz_inv : (u * zeta 6 ^ 5)⁻¹ = u' * zeta 6 := by
        rw [mul_inv, eq_inv_of_mul_eq_one_right hu_inv, hz65_inv]
      rw [← hpair_inv (zeta 6 ^ 5) (pow_ne_zero _ (zeta_ne_zero 6)), hz65_inv,
        ← hpair_inv (u * zeta 6 ^ 5)
          (mul_ne_zero hu_root.ne_zero (pow_ne_zero _ (zeta_ne_zero 6))),
        huz_inv, hβ_eq]
      simp only [↓reduceIte, Bool.false_eq_true]
      -- fold the `if b0` term as `u`
      change ρ'⁻¹ * (u + zeta 6 ^ 5 + zeta 5 ^ x * zeta 6 + zeta 5 ^ (5 - x) * zeta 6) = _
      linear_combination ρ'⁻¹ * zeta 6 * hu_sum - ρ'⁻¹ * u * hz6_add
    · exfalso
      have hcol : β = ρ'⁻¹ * (u * zeta 6 ^ 5) + (-(ρ'⁻¹ * (u' * zeta 6))) := by
        rw [hβ_eq]; simp only [↓reduceIte]
        -- fold the `if b0` term as `u`
        change ρ'⁻¹ * (u + zeta 6 + zeta 5 ^ x * zeta 6 + zeta 5 ^ (5 - x) * zeta 6) = _
        linear_combination ρ'⁻¹ * zeta 6 * hu_sum - ρ'⁻¹ * u * hz6_add
      have hle2 : numRoots β ≤ 2 :=
        numRoots_le_of_sum ![ρ'⁻¹ * (u * zeta 6 ^ 5), -(ρ'⁻¹ * (u' * zeta 6))]
          (fun i => by
            fin_cases i
            · exact hρ'inv.mul (hu_root.mul (isRootOfUnity_zeta_pow 6 (by norm_num) 5))
            · exact (hρ'inv.mul (hu'_root.mul (isRootOfUnity_zeta (by norm_num)))).neg)
          (by rw [Fin.sum_univ_two]; exact hcol.symm)
      omega

/-- The remaining 8-term case of Lemma 4.1.3. Let `ξ i`, `i : Fin 4`, be roots of unity with
`numRoots (∑ i, ξ i) = 4` such that, for some root of unity `ρ`, the eight numbers `ρ * ξ i` and
`-(ρ * (ξ i)⁻¹)` are the terms of a five-coset split. Then `∑ i, ξ i = ω₁ + ω₁⁻¹ + ω₂ + ω₂⁻¹` for
some roots of unity `ω₁`, `ω₂`, which is item (4) of the lemma.

The paper argues instead that no `β` gives rise to this vanishing sum. The conclusion here is
what the proof of `real_numRoots_le_five_cases` needs. -/
lemma real_case_fiveCosetSplit {ξ : Fin 4 → ℂ} (hξ : ∀ i, IsRootOfUnity (ξ i))
    (hnum : numRoots (∑ i, ξ i) = 4)
    {D : Finset (Fin 5)} {ρ : ℂ} (hρ : IsRootOfUnity ρ)
    (hm : (Finset.univ.val.map fun i => ρ * ξ i) +
          (Finset.univ.val.map fun i => -(ρ * (ξ i)⁻¹)) =
          (D.val.map fun a => zeta 5 ^ a.val * zeta 6) +
          (D.val.map fun a => zeta 5 ^ a.val * zeta 6 ^ 5) +
          ((Finset.univ \ D).val.map fun a => zeta 5 ^ a.val)) :
    ∃ (ω₁ ω₂ : ℂ), IsRootOfUnity ω₁ ∧ IsRootOfUnity ω₂ ∧
      ∑ i, ξ i = ω₁ + ω₁⁻¹ + ω₂ + ω₂⁻¹ := by
  obtain ⟨ρ', D', hρ', hD'_cases, hm'⟩ := realSum_fiveCosetSplit_shift_D hρ hm
  have hhandle : ∀ (a x : ℕ), (a = 2 ∧ x = 1) ∨ (a = 1 ∧ x = 2) →
      (Finset.univ.val.map fun i => ρ' * ξ i) +
      (Finset.univ.val.map fun i => -(ρ' * (ξ i)⁻¹)) =
      ↑([zeta 5 ^ a, zeta 5 ^ (5 - a), zeta 6, zeta 6 ^ 5,
         zeta 5 ^ x * zeta 6, zeta 5 ^ (5 - x) * zeta 6 ^ 5,
         zeta 5 ^ (5 - x) * zeta 6, zeta 5 ^ x * zeta 6 ^ 5] : List ℂ) →
      ∃ (ω₁ ω₂ : ℂ), IsRootOfUnity ω₁ ∧ IsRootOfUnity ω₂ ∧
        ∑ i, ξ i = ω₁ + ω₁⁻¹ + ω₂ + ω₂⁻¹ := by
    intro a x hax hmS
    have hc1 := realSum_fiveCosetSplit_neg_sq_eq_one hξ hρ' hax hmS
    obtain ⟨b0, b1, b2, b3, hβ_eq⟩ := realSum_fiveCosetSplit_pairing_choice hξ hρ' hc1 hax hmS
    exact realSum_fiveCosetSplit_resolve_signs hnum hρ' hc1 hax b0 b1 b2 b3 hβ_eq
  rcases hD'_cases with hD1 | hD2
  · apply hhandle 2 1 (Or.inl ⟨rfl, rfl⟩)
    rw [hD1] at hm'
    have h1 : ({0, 1, 4} : Finset (Fin 5)).val = ↑([0, 1, 4] : List (Fin 5)) := by decide
    have h2 : (Finset.univ \ ({0, 1, 4} : Finset (Fin 5))).val =
        ↑([2, 3] : List (Fin 5)) := by decide
    rw [hm', h1, h2]
    simp only [Multiset.map_coe, List.map_cons, List.map_nil, Fin.val_zero, pow_zero, one_mul,
      Fin.val_one, Fin.val_two]
    ext z; simp only [Multiset.count_add, Multiset.coe_count, List.count_cons, List.count_nil]
    norm_num; ring
  · apply hhandle 1 2 (Or.inr ⟨rfl, rfl⟩)
    rw [hD2] at hm'
    have h1 : ({0, 2, 3} : Finset (Fin 5)).val = ↑([0, 2, 3] : List (Fin 5)) := by decide
    have h2 : (Finset.univ \ ({0, 2, 3} : Finset (Fin 5))).val =
        ↑([1, 4] : List (Fin 5)) := by decide
    rw [hm', h1, h2]
    simp only [Multiset.map_coe, List.map_cons, List.map_nil, Fin.val_zero, pow_zero, one_mul,
      Fin.val_one, Fin.val_two]
    ext z; simp only [Multiset.count_add, Multiset.coe_count, List.count_cons, List.count_nil]
    norm_num; ring

end Papers.arxiv_1004_0665
