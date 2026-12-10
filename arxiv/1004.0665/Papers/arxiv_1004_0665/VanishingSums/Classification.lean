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

public import Papers.arxiv_1004_0665.VanishingSums.Minimal

import Mathlib.Data.Finset.Card
import Mathlib.NumberTheory.Primorial
import Mathlib.Tactic.NormNum

/-!
# Classification of minimal vanishing sums of even length at most `10`

Theorem 4.1.2 of Calegari, Morrison, Snyder (arXiv:1004.0665v2), due to Conway and Jones and to
Poonen and Rubinstein, lists the primitive vanishing sums of roots of unity with an even number
of terms, at most `10`. This file defines the eleven sums of that list and proves that every
minimal vanishing sum of even length at most `10` is one of them, up to multiplication by a root
of unity and permutation of the terms.

## Main definitions

* `vanishingSum2`, `vanishingSum6`, `vanishingSum8a`, `vanishingSum8b`, `vanishingSum8c`,
  `vanishingSum10a`, `vanishingSum10b`, `vanishingSum10c`, `vanishingSum10d`, `vanishingSum10e`,
  `vanishingSum10f`: the eleven sums, as tuples `Fin n → ℂ`.

## Main results

* `minimalVanishing_even_le_ten_classification`: a minimal vanishing sum of even length
  `0 < n ≤ 10` is `EqUpToRotPerm` to one of the eleven sums (Theorem 4.1.2).
* `minimalVanishing_even_le_ten_cosetSplit`: the same classification with the 8-term and 10-term
  families expressed through `IsFiveCosetSplit` and `IsSevenCosetSplit`; this is the form used in
  the proof of Lemma 4.1.3.
* `printed_vanishingSum8b_not_minimal`, `printed_vanishingSum8c_not_minimal`: the second and
  third 8-term sums as printed in the paper are not minimal.
* `fiveCosetSplit_translate`, `sevenCosetSplit_translate`: rotating a coset split by a power of
  `ζ₅`, respectively `ζ₇`, translates the set of doubled residues.

## Implementation notes

* The second and third 8-term sums printed in Theorem 4.1.2 of the paper,
  `ζ₆ + ζ₆⁵ + ζ₃₀⁴ + ζ₃₀¹⁰ + ζ₃₀¹¹ + ζ₃₀¹⁷ + ζ₃₀²³ + ζ₃₀²⁴` and
  `ζ₆ + ζ₆⁵ + ζ₃₀ + ζ₃₀² + ζ₃₀¹² + ζ₃₀¹³ + ζ₃₀¹⁹ + ζ₃₀²⁰`, each contain a pair of terms summing to
  zero (`ζ₆⁵ + ζ₃₀¹⁰ = 0` and `ζ₆ + ζ₃₀²⁰ = 0`), so they are not primitive. `vanishingSum8b` and
  `vanishingSum8c` are corrected sums: they are the two sums, up to rotation, of the shape
  `ζ₅^a₁ + ζ₅^a₂ - ζ₅^a₃ (ζ₃ + ζ₃²) - ζ₅^a₄ (ζ₃ + ζ₃²) - ζ₅^a₅ (ζ₃ + ζ₃²)` that the paper itself
  uses for these two sums in its proof of Lemma 4.1.3.
* This file proves that the list is exhaustive. That each of the eleven sums is a minimal
  vanishing sum is proved separately, in `VanishingSums/Primitive.lean`.
* The proof rotates the sum so that all terms are `210`th roots of unity (Mann's theorem, with
  `primorial 10 = 210`), descends along the prime `7` using
  `minimalVanishing_prime_coset_descent`, and then uses the results on `30`th roots of unity
  from `VanishingSums/Minimal.lean`.
-/

public section

open scoped BigOperators ComplexConjugate
open Complex

namespace Papers.arxiv_1004_0665

/-! ### Arithmetic of powers of `zeta N` -/

/-- Exponents of `zeta N` may be reduced modulo `N`. -/
lemma zeta_pow_mod (N : ℕ) (k : ℕ) : zeta N ^ k = zeta N ^ (k % N) := by
  by_cases hN : N = 0
  · subst hN; simp
  · conv_lhs => rw [← Nat.mod_add_div k N]
    rw [pow_add, pow_mul, zeta_pow_self, one_pow, mul_one]

/-- `ζ_d = ζ_{dk} ^ k`. -/
lemma zeta_eq_zeta_mul_pow {d k : ℕ} (hd : 0 < d) (hk : 0 < k) :
    zeta d = zeta (d * k) ^ k := by
  rw [zeta_def_of_ne_zero hd.ne', zeta_def_of_ne_zero (Nat.mul_pos hd hk).ne',
    ← Complex.exp_nat_mul]
  congr 1
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  push_cast
  field_simp [hk0]

/-- `ζ_d ^ a = ζ_{dk} ^ (k * a)`. -/
lemma zeta_pow_eq_zeta_mul {d k a : ℕ} (hd : 0 < d) (hk : 0 < k) :
    zeta d ^ a = zeta (d * k) ^ (k * a) := by
  rw [zeta_eq_zeta_mul_pow hd hk, ← pow_mul]

/-- Product of two powers of `zeta N`, with the exponent reduced modulo `N`. -/
lemma zeta_mul_zeta_pow {N a b : ℕ} :
    zeta N ^ a * zeta N ^ b = zeta N ^ ((a + b) % N) := by
  rw [← pow_add, zeta_pow_mod]

/-- `-1 = ζ_{2m} ^ m`. -/
lemma neg_one_eq_zeta_even (m : ℕ) (hm : 0 < m) : (-1 : ℂ) = zeta (2 * m) ^ m := by
  rw [zeta_def_of_ne_zero (by omega), ← Complex.exp_nat_mul]
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hexp : (m : ℂ) * (2 * Real.pi * Complex.I / ((2 * m : ℕ) : ℂ)) = Real.pi * Complex.I := by
    push_cast; field_simp [hm0]
  rw [hexp, Complex.exp_pi_mul_I]

/-- An integer power of `zeta N` as a natural power with exponent in `[0, N)`. -/
lemma zeta_zpow_eq_pow {N : ℕ} (hN : 0 < N) (z : ℤ) :
    zeta N ^ z = zeta N ^ (z % (N : ℤ)).toNat := by
  have hdiv : z % (N : ℤ) + (N : ℤ) * (z / (N : ℤ)) = z := Int.emod_add_mul_ediv z (N : ℤ)
  have hnn : 0 ≤ z % (N : ℤ) := Int.emod_nonneg z (Int.natCast_ne_zero.mpr hN.ne')
  have h1 : zeta N ^ z = zeta N ^ (z % (N : ℤ)) * (zeta N ^ (N : ℤ)) ^ (z / (N : ℤ)) := by
    rw [← zpow_mul, ← zpow_add₀ (zeta_ne_zero N), hdiv]
  rw [zpow_natCast, zeta_pow_self, one_zpow, mul_one] at h1
  rw [h1, ← zpow_natCast, Int.toNat_of_nonneg hnn]

/-- The Galois automorphism of `ℚ(ζ_N)` attached to `u : (ZMod N)ˣ` sends `ζ_N ^ a` to
`ζ_N ^ (u * a)`. -/
lemma cyclotomicRingHom_zeta_pow {N : ℕ} [NeZero N] (u : (ZMod N)ˣ) (a : ℕ) :
    Complex.cyclotomicRingHom N u (zeta N ^ a) = zeta N ^ ((u : ZMod N).val * a % N) := by
  have hmem : zeta N ∈ Complex.cyclotomicIntermediateField N :=
    Complex.mem_cyclotomicIntermediateField_of_pow_eq_one (zeta_pow_self N)
  have happ := Complex.cyclotomicSubfieldAut_apply_of_pow_eq_one u
    (x := ⟨zeta N, hmem⟩) (by ext; exact zeta_pow_self N)
  have h1 : Complex.cyclotomicRingHom N u (zeta N) = zeta N ^ (u : ZMod N).val := by
    rw [Complex.cyclotomicRingHom_apply, Complex.cyclotomicRingEquiv_coe _ u ⟨zeta N, hmem⟩]
    exact congr_arg Subtype.val happ
  rw [map_pow, h1, ← pow_mul, zeta_pow_mod]

lemma isRootOfUnity_zeta_pow (N : ℕ) (hN : 0 < N) (a : ℕ) : IsRootOfUnity (zeta N ^ a) :=
  (isRootOfUnity_zeta hN).pow a

lemma isRootOfUnity_zeta_zpow (N : ℕ) (hN : 0 < N) (z : ℤ) : IsRootOfUnity (zeta N ^ z) := by
  rw [zeta_zpow_eq_pow hN]; exact isRootOfUnity_zeta_pow N hN _

/-! ### The eleven sums of Theorem 4.1.2 -/

/-- The 2-term sum `1 + (-1) = 0` of Theorem 4.1.2. -/
@[expose] noncomputable def vanishingSum2 : Fin 2 → ℂ := ![1, -1]

/-- The 6-term sum `ζ₆ + ζ₆⁵ + ζ₅ + ζ₅² + ζ₅³ + ζ₅⁴ = 0` of Theorem 4.1.2. -/
@[expose] noncomputable def vanishingSum6 : Fin 6 → ℂ :=
  ![zeta 6, zeta 6 ^ 5, zeta 5, zeta 5 ^ 2, zeta 5 ^ 3, zeta 5 ^ 4]

lemma vanishingSum6_eq : vanishingSum6 =
    ![zeta 6, zeta 6 ^ 5, zeta 5, zeta 5 ^ 2, zeta 5 ^ 3, zeta 5 ^ 4] := by
  rfl

/-- The first 8-term sum `ζ₆ + ζ₆⁵ + ζ₇ + ζ₇² + ζ₇³ + ζ₇⁴ + ζ₇⁵ + ζ₇⁶ = 0` of
Theorem 4.1.2. -/
@[expose] noncomputable def vanishingSum8a : Fin 8 → ℂ :=
  ![zeta 6, zeta 6 ^ 5, zeta 7, zeta 7 ^ 2, zeta 7 ^ 3, zeta 7 ^ 4, zeta 7 ^ 5, zeta 7 ^ 6]

lemma vanishingSum8a_eq : vanishingSum8a =
    ![zeta 6, zeta 6 ^ 5, zeta 7, zeta 7 ^ 2, zeta 7 ^ 3, zeta 7 ^ 4, zeta 7 ^ 5, zeta 7 ^ 6] := by
  rfl

/-- The second 8-term sum of Theorem 4.1.2, in corrected form:
`(ζ₆ + ζ₆⁵) + ζ₅ (ζ₆ + ζ₆⁵) + ζ₅² (ζ₆ + ζ₆⁵) + ζ₅³ + ζ₅⁴ = 0`, the five-coset split with doubled
residues `D = {0, 1, 2}`. The 8-term sums of `30`th roots of unity printed in the paper are not
minimal (`printed_vanishingSum8b_not_minimal`, `printed_vanishingSum8c_not_minimal`); this sum
and `vanishingSum8c` replace them. -/
@[expose] noncomputable def vanishingSum8b : Fin 8 → ℂ :=
  ![zeta 6, zeta 6 ^ 5, zeta 5 * zeta 6, zeta 5 * zeta 6 ^ 5,
    zeta 5 ^ 2 * zeta 6, zeta 5 ^ 2 * zeta 6 ^ 5, zeta 5 ^ 3, zeta 5 ^ 4]

/-- The third 8-term sum of Theorem 4.1.2, in corrected form:
`(ζ₆ + ζ₆⁵) + ζ₅ (ζ₆ + ζ₆⁵) + ζ₅² + ζ₅³ (ζ₆ + ζ₆⁵) + ζ₅⁴ = 0`, the five-coset split with doubled
residues `D = {0, 1, 3}`. See `vanishingSum8b` for how this differs from the sum printed in the
paper. -/
@[expose] noncomputable def vanishingSum8c : Fin 8 → ℂ :=
  ![zeta 6, zeta 6 ^ 5, zeta 5 * zeta 6, zeta 5 * zeta 6 ^ 5,
    zeta 5 ^ 2, zeta 5 ^ 3 * zeta 6, zeta 5 ^ 3 * zeta 6 ^ 5, zeta 5 ^ 4]

/-- The first 10-term sum
`ζ₇ + ζ₇² + ζ₇³ + ζ₇⁴ + ζ₇⁵ + ζ₇⁶ + ζ₁₀ + ζ₁₀³ + ζ₁₀⁷ + ζ₁₀⁹ = 0` of Theorem 4.1.2. -/
@[expose] noncomputable def vanishingSum10a : Fin 10 → ℂ :=
  ![zeta 7, zeta 7 ^ 2, zeta 7 ^ 3, zeta 7 ^ 4, zeta 7 ^ 5, zeta 7 ^ 6,
    zeta 10, zeta 10 ^ 3, zeta 10 ^ 7, zeta 10 ^ 9]

lemma vanishingSum10a_eq : vanishingSum10a =
    ![zeta 7, zeta 7 ^ 2, zeta 7 ^ 3, zeta 7 ^ 4, zeta 7 ^ 5, zeta 7 ^ 6,
      zeta 10, zeta 10 ^ 3, zeta 10 ^ 7, zeta 10 ^ 9] := by rfl

/-- The second 10-term sum
`1 + ζ₃ + ζ₇ + ζ₇² + ζ₂₁¹⁰ + ζ₂₁¹³ + ζ₄₂ + ζ₄₂²⁵ + ζ₄₂³¹ + ζ₄₂³⁷ = 0`
of Theorem 4.1.2. Up to rotation it is the seven-coset split with doubled residues
`D = {0, 1, 2}`. -/
@[expose] noncomputable def vanishingSum10b : Fin 10 → ℂ :=
  ![1, zeta 3, zeta 7, zeta 7 ^ 2, zeta 21 ^ 10, zeta 21 ^ 13,
    zeta 42, zeta 42 ^ 25, zeta 42 ^ 31, zeta 42 ^ 37]

/-- The third 10-term sum
`1 + ζ₃ + ζ₇ + ζ₇³ + ζ₂₁¹⁰ + ζ₂₁¹⁶ + ζ₄₂ + ζ₄₂¹⁹ + ζ₄₂³¹ + ζ₄₂³⁷ = 0`
of Theorem 4.1.2. Up to rotation it is the seven-coset split with doubled residues
`D = {0, 1, 3}`. -/
@[expose] noncomputable def vanishingSum10c : Fin 10 → ℂ :=
  ![1, zeta 3, zeta 7, zeta 7 ^ 3, zeta 21 ^ 10, zeta 21 ^ 16,
    zeta 42, zeta 42 ^ 19, zeta 42 ^ 31, zeta 42 ^ 37]

/-- The fourth 10-term sum
`1 + ζ₃ + ζ₇ + ζ₇⁴ + ζ₂₁¹⁰ + ζ₂₁¹⁹ + ζ₄₂ + ζ₄₂¹⁹ + ζ₄₂²⁵ + ζ₄₂³⁷ = 0`
of Theorem 4.1.2. Up to rotation it is the seven-coset split with doubled residues
`D = {0, 1, 4}`. -/
@[expose] noncomputable def vanishingSum10d : Fin 10 → ℂ :=
  ![1, zeta 3, zeta 7, zeta 7 ^ 4, zeta 21 ^ 10, zeta 21 ^ 19,
    zeta 42, zeta 42 ^ 19, zeta 42 ^ 25, zeta 42 ^ 37]

/-- The fifth 10-term sum
`1 + ζ₃ + ζ₇ + ζ₇⁵ + ζ₂₁ + ζ₂₁¹⁰ + ζ₄₂ + ζ₄₂¹⁹ + ζ₄₂²⁵ + ζ₄₂³¹ = 0`
of Theorem 4.1.2. Up to rotation it is the seven-coset split with doubled residues
`D = {0, 1, 5}`. -/
@[expose] noncomputable def vanishingSum10e : Fin 10 → ℂ :=
  ![1, zeta 3, zeta 7, zeta 7 ^ 5, zeta 21, zeta 21 ^ 10,
    zeta 42, zeta 42 ^ 19, zeta 42 ^ 25, zeta 42 ^ 31]

/-- The sixth 10-term sum
`1 + ζ₃ + ζ₇² + ζ₇⁴ + ζ₂₁¹³ + ζ₂₁¹⁹ + ζ₄₂ + ζ₄₂¹³ + ζ₄₂²⁵ + ζ₄₂³⁷ = 0`
of Theorem 4.1.2. Up to rotation it is the seven-coset split with doubled residues
`D = {0, 2, 4}`. -/
@[expose] noncomputable def vanishingSum10f : Fin 10 → ℂ :=
  ![1, zeta 3, zeta 7 ^ 2, zeta 7 ^ 4, zeta 21 ^ 13, zeta 21 ^ 19,
    zeta 42, zeta 42 ^ 13, zeta 42 ^ 25, zeta 42 ^ 37]

/-! ### The 8-term sums of `30`th roots of unity printed in the paper -/

/-- The second 8-term sum as printed in Theorem 4.1.2 of the paper,
`ζ₆ + ζ₆⁵ + ζ₃₀⁴ + ζ₃₀¹⁰ + ζ₃₀¹¹ + ζ₃₀¹⁷ + ζ₃₀²³ + ζ₃₀²⁴`, is not a minimal vanishing sum: its
terms `ζ₆⁵ = ζ₃₀²⁵` and `ζ₃₀¹⁰` already sum to zero. The corrected sum is `vanishingSum8b`. -/
theorem printed_vanishingSum8b_not_minimal :
    ¬ rootsOfUnity.IsMinimalVanishingRootSum
      ![zeta 6, zeta 6 ^ 5, zeta 30 ^ 4, zeta 30 ^ 10, zeta 30 ^ 11, zeta 30 ^ 17,
        zeta 30 ^ 23, zeta 30 ^ 24] := by
  intro hmin
  have hsub : ∑ i ∈ ({(1 : Fin 8), 3} : Finset (Fin 8)),
      ![zeta 6, zeta 6 ^ 5, zeta 30 ^ 4, zeta 30 ^ 10, zeta 30 ^ 11, zeta 30 ^ 17,
        zeta 30 ^ 23, zeta 30 ^ 24] i = 0 := by
    rw [Finset.sum_pair (by decide)]
    -- Evaluate the 8-tuple entries at indices 1 and 3.
    change zeta 6 ^ 5 + zeta 30 ^ 10 = 0
    have h1 : zeta 6 ^ 5 = zeta 30 ^ 25 := by
      simpa using zeta_pow_eq_zeta_mul (d := 6) (k := 5) (a := 5) (by norm_num) (by norm_num)
    have hneg : (-1 : ℂ) = zeta 30 ^ 15 := neg_one_eq_zeta_even 15 (by norm_num)
    rw [h1]
    calc zeta 30 ^ 25 + zeta 30 ^ 10 = zeta 30 ^ 10 * (zeta 30 ^ 15 + 1) := by ring
      _ = zeta 30 ^ 10 * (-1 + 1) := by rw [← hneg]
      _ = 0 := by ring
  have huniv := hmin.eq_univ_of_sum_eq_zero (Finset.insert_nonempty 1 {3}) hsub
  have h0 : (0 : Fin 8) ∈ ({(1 : Fin 8), 3} : Finset (Fin 8)) := by
    rw [huniv]; exact Finset.mem_univ 0
  revert h0; decide

/-- The third 8-term sum as printed in Theorem 4.1.2 of the paper,
`ζ₆ + ζ₆⁵ + ζ₃₀ + ζ₃₀² + ζ₃₀¹² + ζ₃₀¹³ + ζ₃₀¹⁹ + ζ₃₀²⁰`, is not a minimal vanishing sum: its
terms `ζ₆ = ζ₃₀⁵` and `ζ₃₀²⁰` already sum to zero. The corrected sum is `vanishingSum8c`. -/
theorem printed_vanishingSum8c_not_minimal :
    ¬ rootsOfUnity.IsMinimalVanishingRootSum
      ![zeta 6, zeta 6 ^ 5, zeta 30, zeta 30 ^ 2, zeta 30 ^ 12, zeta 30 ^ 13,
        zeta 30 ^ 19, zeta 30 ^ 20] := by
  intro hmin
  have hsub : ∑ i ∈ ({(0 : Fin 8), 7} : Finset (Fin 8)),
      ![zeta 6, zeta 6 ^ 5, zeta 30, zeta 30 ^ 2, zeta 30 ^ 12, zeta 30 ^ 13,
        zeta 30 ^ 19, zeta 30 ^ 20] i = 0 := by
    rw [Finset.sum_pair (by decide)]
    -- Evaluate the 8-tuple entries at indices 0 and 7.
    change zeta 6 + zeta 30 ^ 20 = 0
    have h1 : zeta 6 = zeta 30 ^ 5 :=
      zeta_eq_zeta_mul_pow (d := 6) (k := 5) (by norm_num) (by norm_num)
    have hneg : (-1 : ℂ) = zeta 30 ^ 15 := neg_one_eq_zeta_even 15 (by norm_num)
    rw [h1]
    calc zeta 30 ^ 5 + zeta 30 ^ 20 = zeta 30 ^ 5 * (1 + zeta 30 ^ 15) := by ring
      _ = zeta 30 ^ 5 * (1 + -1) := by rw [← hneg]
      _ = 0 := by ring
  have huniv := hmin.eq_univ_of_sum_eq_zero (Finset.insert_nonempty 0 {7}) hsub
  have h1 : (1 : Fin 8) ∈ ({(0 : Fin 8), 7} : Finset (Fin 8)) := by
    rw [huniv]; exact Finset.mem_univ 1
  revert h1; decide

/-! ### Coset splits up to translation of the doubled residues -/

private lemma fin_pow_shift {p : ℕ} (a c : Fin p) :
    zeta p ^ c.val * zeta p ^ a.val = zeta p ^ (c + a).val := by
  rw [← pow_add, zeta_pow_mod, Fin.val_add]

/-- Multiplying a five-coset split with doubled residues `D` by `ζ₅ ^ c` gives the five-coset
split with doubled residues `c + D`. -/
lemma fiveCosetSplit_translate {n : ℕ} {ξ : Fin n → ℂ} {D : Finset (Fin 5)} {ρ : ℂ}
    (hm : (Finset.univ.val.map fun i => ρ * ξ i) =
      (D.val.map fun a => zeta 5 ^ a.val * zeta 6) +
      (D.val.map fun a => zeta 5 ^ a.val * zeta 6 ^ 5) +
      ((Finset.univ \ D).val.map fun a => zeta 5 ^ a.val))
    (c : Fin 5) :
    (Finset.univ.val.map fun i => (zeta 5 ^ c.val * ρ) * ξ i) =
      ((D.image (c + ·)).val.map fun a => zeta 5 ^ a.val * zeta 6) +
      ((D.image (c + ·)).val.map fun a => zeta 5 ^ a.val * zeta 6 ^ 5) +
      ((Finset.univ \ D.image (c + ·)).val.map fun a => zeta 5 ^ a.val) := by
  have hinj : Function.Injective (fun a : Fin 5 => c + a) := add_right_injective c
  have hmul := congr_arg (Multiset.map (fun z : ℂ => zeta 5 ^ c.val * z)) hm
  simp only [Multiset.map_add, Multiset.map_map, Function.comp_def] at hmul
  have hlhs : (Finset.univ.val.map fun i => (zeta 5 ^ c.val * ρ) * ξ i) =
      (Finset.univ.val.map fun i => zeta 5 ^ c.val * (ρ * ξ i)) := by
    apply Multiset.map_congr rfl; intro i _; ring
  rw [hlhs, hmul]
  have hmap_img : ∀ (S : Finset (Fin 5)) (g : ℂ → ℂ)
      (hg : ∀ a : Fin 5, zeta 5 ^ c.val * (zeta 5 ^ a.val * g 1) = zeta 5 ^ (c + a).val * g 1),
      (S.val.map fun a => zeta 5 ^ c.val * (zeta 5 ^ a.val * g 1)) =
      ((S.image (c + ·)).val.map fun a => zeta 5 ^ a.val * g 1) := by
    intro S g hg
    rw [Finset.image_val_of_injOn (fun _ _ _ _ h => hinj h), Multiset.map_map]
    apply Multiset.map_congr rfl; intro a _; exact hg a
  have hsdiff : Finset.univ \ D.image (c + ·) = (Finset.univ \ D).image (c + ·) := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hx
      refine ⟨x - c, fun hD => hx ⟨x - c, hD, add_sub_cancel c x⟩, add_sub_cancel c x⟩
    · rintro ⟨a, ha, rfl⟩ ⟨b, hb, hcb⟩
      exact ha (hinj hcb ▸ hb)
  have h1 : (D.val.map fun a => zeta 5 ^ c.val * (zeta 5 ^ a.val * zeta 6)) =
      ((D.image (c + ·)).val.map fun a => zeta 5 ^ a.val * zeta 6) :=
    hmap_img D (fun _ => zeta 6) (fun a => by rw [← mul_assoc, fin_pow_shift])
  have h2 : (D.val.map fun a => zeta 5 ^ c.val * (zeta 5 ^ a.val * zeta 6 ^ 5)) =
      ((D.image (c + ·)).val.map fun a => zeta 5 ^ a.val * zeta 6 ^ 5) :=
    hmap_img D (fun _ => zeta 6 ^ 5) (fun a => by rw [← mul_assoc, fin_pow_shift])
  have h3 : ((Finset.univ \ D).val.map fun a => zeta 5 ^ c.val * zeta 5 ^ a.val) =
      ((Finset.univ \ D.image (c + ·)).val.map fun a => zeta 5 ^ a.val) := by
    rw [hsdiff, Finset.image_val_of_injOn (fun _ _ _ _ h => hinj h), Multiset.map_map]
    apply Multiset.map_congr rfl; intro a _; exact fin_pow_shift a c
  rw [h1, h2, h3]

/-- Multiplying a seven-coset split with doubled residues `D` by `ζ₇ ^ c` gives the seven-coset
split with doubled residues `c + D`. -/
lemma sevenCosetSplit_translate {n : ℕ} {ξ : Fin n → ℂ} {D : Finset (Fin 7)} {ρ : ℂ}
    (hm : (Finset.univ.val.map fun i => ρ * ξ i) =
      (D.val.map fun a => zeta 7 ^ a.val * zeta 6) +
      (D.val.map fun a => zeta 7 ^ a.val * zeta 6 ^ 5) +
      ((Finset.univ \ D).val.map fun a => zeta 7 ^ a.val))
    (c : Fin 7) :
    (Finset.univ.val.map fun i => (zeta 7 ^ c.val * ρ) * ξ i) =
      ((D.image (c + ·)).val.map fun a => zeta 7 ^ a.val * zeta 6) +
      ((D.image (c + ·)).val.map fun a => zeta 7 ^ a.val * zeta 6 ^ 5) +
      ((Finset.univ \ D.image (c + ·)).val.map fun a => zeta 7 ^ a.val) := by
  have hinj : Function.Injective (fun a : Fin 7 => c + a) := add_right_injective c
  have hmul := congr_arg (Multiset.map (fun z : ℂ => zeta 7 ^ c.val * z)) hm
  simp only [Multiset.map_add, Multiset.map_map, Function.comp_def] at hmul
  have hlhs : (Finset.univ.val.map fun i => (zeta 7 ^ c.val * ρ) * ξ i) =
      (Finset.univ.val.map fun i => zeta 7 ^ c.val * (ρ * ξ i)) := by
    apply Multiset.map_congr rfl; intro i _; ring
  rw [hlhs, hmul]
  have hsdiff : Finset.univ \ D.image (c + ·) = (Finset.univ \ D).image (c + ·) := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hx
      refine ⟨x - c, fun hD => hx ⟨x - c, hD, add_sub_cancel c x⟩, add_sub_cancel c x⟩
    · rintro ⟨a, ha, rfl⟩ ⟨b, hb, hcb⟩
      exact ha (hinj hcb ▸ hb)
  have h1 : (D.val.map fun a => zeta 7 ^ c.val * (zeta 7 ^ a.val * zeta 6)) =
      ((D.image (c + ·)).val.map fun a => zeta 7 ^ a.val * zeta 6) := by
    rw [Finset.image_val_of_injOn (fun _ _ _ _ h => hinj h), Multiset.map_map]
    apply Multiset.map_congr rfl; intro a _
    dsimp only [Function.comp_def]; rw [← mul_assoc, fin_pow_shift]
  have h2 : (D.val.map fun a => zeta 7 ^ c.val * (zeta 7 ^ a.val * zeta 6 ^ 5)) =
      ((D.image (c + ·)).val.map fun a => zeta 7 ^ a.val * zeta 6 ^ 5) := by
    rw [Finset.image_val_of_injOn (fun _ _ _ _ h => hinj h), Multiset.map_map]
    apply Multiset.map_congr rfl; intro a _
    dsimp only [Function.comp_def]; rw [← mul_assoc, fin_pow_shift]
  have h3 : ((Finset.univ \ D).val.map fun a => zeta 7 ^ c.val * zeta 7 ^ a.val) =
      ((Finset.univ \ D.image (c + ·)).val.map fun a => zeta 7 ^ a.val) := by
    rw [hsdiff, Finset.image_val_of_injOn (fun _ _ _ _ h => hinj h), Multiset.map_map]
    apply Multiset.map_congr rfl; intro a _
    dsimp only [Function.comp_def]; exact fin_pow_shift a c
  rw [h1, h2, h3]

/-- Every 3-element subset of `Fin 5` is a translate of `{0, 1, 2}` or `{0, 1, 3}`. -/
private lemma fin5_card3_orbit (D : Finset (Fin 5)) (hD : D.card = 3) :
    ∃ c : Fin 5, D.image (c + ·) = {0, 1, 2} ∨ D.image (c + ·) = {0, 1, 3} := by
  obtain ⟨a, b, d, hab, had, hbd, rfl⟩ := Finset.card_eq_three.mp hD
  have hpair : ∀ x y : Fin 5, x ≠ 0 → y ≠ 0 → x ≠ y →
      ∃ c : Fin 5,
        ({0, x, y} : Finset (Fin 5)).image (c + ·) = {0, 1, 2} ∨
        ({0, x, y} : Finset (Fin 5)).image (c + ·) = {0, 1, 3} := by decide
  obtain ⟨c, hc⟩ := hpair (b - a) (d - a) (sub_ne_zero.mpr hab.symm)
    (sub_ne_zero.mpr had.symm) (fun h => hbd (by have := congr_arg (· + a) h; simpa using this))
  refine ⟨c - a, ?_⟩
  have him : ({a, b, d} : Finset (Fin 5)).image ((c - a) + ·) =
      ({0, b - a, d - a} : Finset (Fin 5)).image (c + ·) := by
    simp only [Finset.image_insert, Finset.image_singleton]
    congr 1; · abel
    congr 1; · abel
    · congr 1; abel
  rwa [him]

/-- Every 3-element subset of `Fin 7` is a translate of `{0, 1, 2}`, `{0, 1, 3}`, `{0, 1, 4}`,
`{0, 1, 5}` or `{0, 2, 4}`. -/
private lemma fin7_card3_orbit (D : Finset (Fin 7)) (hD : D.card = 3) :
    ∃ c : Fin 7,
      D.image (c + ·) = {0, 1, 2} ∨ D.image (c + ·) = {0, 1, 3} ∨
      D.image (c + ·) = {0, 1, 4} ∨ D.image (c + ·) = {0, 1, 5} ∨
      D.image (c + ·) = {0, 2, 4} := by
  obtain ⟨a, b, d, hab, had, hbd, rfl⟩ := Finset.card_eq_three.mp hD
  have hpair : ∀ x y : Fin 7, x ≠ 0 → y ≠ 0 → x ≠ y →
      ∃ c : Fin 7,
        ({0, x, y} : Finset (Fin 7)).image (c + ·) = {0, 1, 2} ∨
        ({0, x, y} : Finset (Fin 7)).image (c + ·) = {0, 1, 3} ∨
        ({0, x, y} : Finset (Fin 7)).image (c + ·) = {0, 1, 4} ∨
        ({0, x, y} : Finset (Fin 7)).image (c + ·) = {0, 1, 5} ∨
        ({0, x, y} : Finset (Fin 7)).image (c + ·) = {0, 2, 4} := by decide
  obtain ⟨c, hc⟩ := hpair (b - a) (d - a) (sub_ne_zero.mpr hab.symm)
    (sub_ne_zero.mpr had.symm) (fun h => hbd (by have := congr_arg (· + a) h; simpa using this))
  refine ⟨c - a, ?_⟩
  have him : ({a, b, d} : Finset (Fin 7)).image ((c - a) + ·) =
      ({0, b - a, d - a} : Finset (Fin 7)).image (c + ·) := by
    simp only [Finset.image_insert, Finset.image_singleton]
    congr 1; · abel
    congr 1; · abel
    · congr 1; abel
  rwa [him]

/-- A five-coset split with `6` terms is `vanishingSum6` up to rotation and permutation. -/
private lemma fiveCosetSplit_eq_vanishingSum6 {n : ℕ} {ξ : Fin n → ℂ} (hn : n = 6)
    (h : IsFiveCosetSplit ξ) : EqUpToRotPerm ξ vanishingSum6 := by
  rcases isFiveCosetSplit_iff.mp h with ⟨D, ρ, hρ, hm⟩
  have hD1 : D.card = 1 := by
    have hcard := congr_arg Multiset.card hm
    simp only [Multiset.card_map, Multiset.card_add, Finset.card_val, Finset.card_univ,
      Fintype.card_fin] at hcard
    have hsdiff : (Finset.univ \ D).card = 5 - D.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ D), Finset.card_univ, Fintype.card_fin]
    have hle : D.card ≤ 5 := by simpa using Finset.card_le_univ D
    omega
  obtain ⟨a₀, rfl⟩ := Finset.card_eq_one.mp hD1
  have htr := fiveCosetSplit_translate hm (-a₀)
  have himg : ({a₀} : Finset (Fin 5)).image (-a₀ + ·) = {0} := by
    ext x; simp
  rw [himg] at htr
  apply eqUpToRotPerm_of_multiset ((isRootOfUnity_zeta_pow 5 (by norm_num) _).mul hρ)
  rw [htr]
  have hDval : ({0} : Finset (Fin 5)).val = ↑([0] : List (Fin 5)) := by decide
  have hsdiff : (Finset.univ \ ({0} : Finset (Fin 5))).val =
      ↑([1, 2, 3, 4] : List (Fin 5)) := by decide
  have hfin6 : (Finset.univ : Finset (Fin 6)).val =
      ↑([0, 1, 2, 3, 4, 5] : List (Fin 6)) := by decide
  rw [hDval, hsdiff, hfin6]
  simp only [Multiset.map_coe, List.map_cons, List.map_nil, Fin.val_zero, pow_zero, one_mul,
    Fin.val_one, pow_one, Fin.val_two, vanishingSum6,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ext z
  simp only [Multiset.count_add, Multiset.coe_count, List.count_cons, List.count_nil]
  norm_num; ring

/-- A five-coset split with `8` terms is `vanishingSum8b` or `vanishingSum8c` up to rotation and
permutation. -/
private lemma fiveCosetSplit_eq_vanishingSum8 {n : ℕ} {ξ : Fin n → ℂ} (hn : n = 8)
    (h : IsFiveCosetSplit ξ) : EqUpToRotPerm ξ vanishingSum8b ∨ EqUpToRotPerm ξ vanishingSum8c := by
  rcases isFiveCosetSplit_iff.mp h with ⟨D, ρ, hρ, hm⟩
  have hD3 : D.card = 3 := by
    have hcard := congr_arg Multiset.card hm
    simp only [Multiset.card_map, Multiset.card_add, Finset.card_val, Finset.card_univ,
      Fintype.card_fin] at hcard
    have hsdiff : (Finset.univ \ D).card = 5 - D.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ D), Finset.card_univ, Fintype.card_fin]
    have hle : D.card ≤ 5 := by simpa using Finset.card_le_univ D
    omega
  obtain ⟨c, hc | hc⟩ := fin5_card3_orbit D hD3
  · left
    have htr := fiveCosetSplit_translate hm c
    rw [hc] at htr
    apply eqUpToRotPerm_of_multiset ((isRootOfUnity_zeta_pow 5 (by norm_num) _).mul hρ)
    rw [htr]
    have hDval : ({0, 1, 2} : Finset (Fin 5)).val = ↑([0, 1, 2] : List (Fin 5)) := by decide
    have hSval : (Finset.univ \ ({0, 1, 2} : Finset (Fin 5))).val =
        ↑([3, 4] : List (Fin 5)) := by decide
    have hfin8 : (Finset.univ : Finset (Fin 8)).val =
        ↑([0, 1, 2, 3, 4, 5, 6, 7] : List (Fin 8)) := by decide
    rw [hDval, hSval, hfin8]
    simp only [Multiset.map_coe, List.map_cons, List.map_nil, Fin.val_zero, pow_zero, one_mul,
      Fin.val_one, pow_one, Fin.val_two, vanishingSum8b,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ext z
    simp only [Multiset.count_add, Multiset.coe_count, List.count_cons, List.count_nil]
    norm_num; ring
  · right
    have htr := fiveCosetSplit_translate hm c
    rw [hc] at htr
    apply eqUpToRotPerm_of_multiset ((isRootOfUnity_zeta_pow 5 (by norm_num) _).mul hρ)
    rw [htr]
    have hDval : ({0, 1, 3} : Finset (Fin 5)).val = ↑([0, 1, 3] : List (Fin 5)) := by decide
    have hSval : (Finset.univ \ ({0, 1, 3} : Finset (Fin 5))).val =
        ↑([2, 4] : List (Fin 5)) := by decide
    have hfin8 : (Finset.univ : Finset (Fin 8)).val =
        ↑([0, 1, 2, 3, 4, 5, 6, 7] : List (Fin 8)) := by decide
    rw [hDval, hSval, hfin8]
    simp only [Multiset.map_coe, List.map_cons, List.map_nil, Fin.val_zero, pow_zero, one_mul,
      Fin.val_one, pow_one, Fin.val_two, vanishingSum8c,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ext z
    simp only [Multiset.count_add, Multiset.coe_count, List.count_cons, List.count_nil]
    norm_num; ring

/-- The terms of a seven-coset split with doubled residues `D`, written as powers of `ζ₄₂`:
`ζ₇ ^ a * ζ₆ = ζ₄₂ ^ (6 a + 7)`, `ζ₇ ^ a * ζ₆⁵ = ζ₄₂ ^ (6 a + 35)` and `ζ₇ ^ a = ζ₄₂ ^ (6 a)`. -/
private lemma sevenCosetSplit_multiset_42 (D : Finset (Fin 7)) :
    (D.val.map fun a => zeta 7 ^ a.val * zeta 6) +
    (D.val.map fun a => zeta 7 ^ a.val * zeta 6 ^ 5) +
    ((Finset.univ \ D).val.map fun a => zeta 7 ^ a.val) =
    (D.val.map fun a => zeta 42 ^ ((6 * a.val + 7) % 42)) +
    (D.val.map fun a => zeta 42 ^ ((6 * a.val + 35) % 42)) +
    ((Finset.univ \ D).val.map fun a => zeta 42 ^ ((6 * a.val) % 42)) := by
  have h7 : ∀ a : ℕ, zeta 7 ^ a = zeta 42 ^ (6 * a) := fun a =>
    zeta_pow_eq_zeta_mul (d := 7) (k := 6) (a := a) (by norm_num) (by norm_num)
  have h6 : ∀ b : ℕ, zeta 6 ^ b = zeta 42 ^ (7 * b) := fun b =>
    zeta_pow_eq_zeta_mul (d := 6) (k := 7) (a := b) (by norm_num) (by norm_num)
  congr 1
  · congr 1
    · apply Multiset.map_congr rfl; intro a _
      rw [h7 a.val, show zeta 6 = zeta 42 ^ 7 by simpa using h6 1, zeta_mul_zeta_pow]
    · apply Multiset.map_congr rfl; intro a _
      rw [h7 a.val, h6 5, zeta_mul_zeta_pow]
  · apply Multiset.map_congr rfl; intro a _
    rw [h7 a.val, zeta_pow_mod]

/-- A seven-coset split with `10` terms is one of `vanishingSum10b`, …, `vanishingSum10f` up to
rotation and permutation. -/
private lemma sevenCosetSplit_eq_vanishingSum10 {n : ℕ} {ξ : Fin n → ℂ} (hn : n = 10)
    (h : IsSevenCosetSplit ξ) :
    EqUpToRotPerm ξ vanishingSum10b ∨ EqUpToRotPerm ξ vanishingSum10c ∨
    EqUpToRotPerm ξ vanishingSum10d ∨ EqUpToRotPerm ξ vanishingSum10e ∨
    EqUpToRotPerm ξ vanishingSum10f := by
  rcases isSevenCosetSplit_iff.mp h with ⟨D, ρ, hρ, hm⟩
  have hD3 : D.card = 3 := by
    have hcard := congr_arg Multiset.card hm
    simp only [Multiset.card_map, Multiset.card_add, Finset.card_val, Finset.card_univ,
      Fintype.card_fin] at hcard
    have hsdiff : (Finset.univ \ D).card = 7 - D.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ D), Finset.card_univ, Fintype.card_fin]
    have hle : D.card ≤ 7 := by simpa using Finset.card_le_univ D
    omega
  have hm_1 : zeta 42 ^ 35 * (1 : ℂ) = zeta 42 ^ 35 := mul_one _
  have hm_3 : zeta 42 ^ 35 * zeta 3 = zeta 42 ^ 7 := by
    rw [zeta_eq_zeta_mul_pow (d := 3) (k := 14) (by norm_num) (by norm_num), zeta_mul_zeta_pow]
  have hm_7_1 : zeta 42 ^ 35 * zeta 7 = zeta 42 ^ 41 := by
    rw [zeta_eq_zeta_mul_pow (d := 7) (k := 6) (by norm_num) (by norm_num), zeta_mul_zeta_pow]
  have hm_7 : ∀ a : ℕ, zeta 42 ^ 35 * zeta 7 ^ a = zeta 42 ^ ((35 + 6 * a) % 42) := fun a => by
    rw [zeta_pow_eq_zeta_mul (d := 7) (k := 6) (a := a) (by norm_num) (by norm_num),
      zeta_mul_zeta_pow]
  have hm_21_1 : zeta 42 ^ 35 * zeta 21 = zeta 42 ^ 37 := by
    rw [zeta_eq_zeta_mul_pow (d := 21) (k := 2) (by norm_num) (by norm_num), zeta_mul_zeta_pow]
  have hm_21 : ∀ a : ℕ, zeta 42 ^ 35 * zeta 21 ^ a = zeta 42 ^ ((35 + 2 * a) % 42) := fun a => by
    rw [zeta_pow_eq_zeta_mul (d := 21) (k := 2) (a := a) (by norm_num) (by norm_num),
      zeta_mul_zeta_pow]
  have hm_42_1 : zeta 42 ^ 35 * zeta 42 = zeta 42 ^ 36 := by
    rw [show zeta 42 ^ 35 * zeta 42 = zeta 42 ^ 35 * zeta 42 ^ 1 by simp, zeta_mul_zeta_pow]
  have hm_42 : ∀ a : ℕ, zeta 42 ^ 35 * zeta 42 ^ a = zeta 42 ^ ((35 + a) % 42) := fun _ =>
    zeta_mul_zeta_pow
  have hrot_eq : ∀ (η : Fin 10 → ℂ) (D0 : Finset (Fin 7)) (c : Fin 7),
      D.image (c + ·) = D0 →
      (Finset.univ.val.map fun i : Fin 10 => zeta 42 ^ 35 * η i) =
        (D0.val.map fun a => zeta 42 ^ ((6 * a.val + 7) % 42)) +
        (D0.val.map fun a => zeta 42 ^ ((6 * a.val + 35) % 42)) +
        ((Finset.univ \ D0).val.map fun a => zeta 42 ^ ((6 * a.val) % 42)) →
      EqUpToRotPerm ξ η := by
    intro η D0 c hDc hη
    have htr := sevenCosetSplit_translate hm c
    rw [hDc, sevenCosetSplit_multiset_42 D0, ← hη] at htr
    have hinv := congr_arg (Multiset.map (fun z : ℂ => (zeta 42 ^ 35)⁻¹ * z)) htr
    simp only [Multiset.map_map, Function.comp_def, ← mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero _ (zeta_ne_zero 42)), one_mul] at hinv
    have hρ' : IsRootOfUnity ((zeta 42 ^ 35)⁻¹ * (zeta 7 ^ c.val * ρ)) :=
      ((isRootOfUnity_zeta_pow 42 (by norm_num) 35).inv).mul
        ((isRootOfUnity_zeta_pow 7 (by norm_num) c.val).mul hρ)
    exact eqUpToRotPerm_of_multiset hρ' (by simpa only [mul_assoc] using hinv)
  have hfin10 : (Finset.univ : Finset (Fin 10)).val =
      ↑([0, 1, 2, 3, 4, 5, 6, 7, 8, 9] : List (Fin 10)) := by decide
  obtain ⟨c, hc | hc | hc | hc | hc⟩ := fin7_card3_orbit D hD3
  · left
    refine hrot_eq vanishingSum10b {0, 1, 2} c hc ?_
    have hDval : ({0, 1, 2} : Finset (Fin 7)).val = ↑([0, 1, 2] : List (Fin 7)) := by decide
    have hSval : (Finset.univ \ ({0, 1, 2} : Finset (Fin 7))).val =
        ↑([3, 4, 5, 6] : List (Fin 7)) := by decide
    rw [hfin10, hDval, hSval]
    simp only [Multiset.map_coe, List.map_cons, List.map_nil, vanishingSum10b, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, hm_1, hm_3, hm_7_1, hm_7, hm_21, hm_42_1, hm_42,
      Fin.val_zero, Fin.val_one, Fin.val_two]
    ext z
    simp only [Multiset.count_add, Multiset.coe_count, List.count_cons, List.count_nil]
    norm_num; ring
  · right; left
    refine hrot_eq vanishingSum10c {0, 1, 3} c hc ?_
    have hDval : ({0, 1, 3} : Finset (Fin 7)).val = ↑([0, 1, 3] : List (Fin 7)) := by decide
    have hSval : (Finset.univ \ ({0, 1, 3} : Finset (Fin 7))).val =
        ↑([2, 4, 5, 6] : List (Fin 7)) := by decide
    rw [hfin10, hDval, hSval]
    simp only [Multiset.map_coe, List.map_cons, List.map_nil, vanishingSum10c, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, hm_1, hm_3, hm_7_1, hm_7, hm_21, hm_42_1, hm_42,
      Fin.val_zero, Fin.val_one, Fin.val_two]
    ext z
    simp only [Multiset.count_add, Multiset.coe_count, List.count_cons, List.count_nil]
    norm_num; ring
  · right; right; left
    refine hrot_eq vanishingSum10d {0, 1, 4} c hc ?_
    have hDval : ({0, 1, 4} : Finset (Fin 7)).val = ↑([0, 1, 4] : List (Fin 7)) := by decide
    have hSval : (Finset.univ \ ({0, 1, 4} : Finset (Fin 7))).val =
        ↑([2, 3, 5, 6] : List (Fin 7)) := by decide
    rw [hfin10, hDval, hSval]
    simp only [Multiset.map_coe, List.map_cons, List.map_nil, vanishingSum10d, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, hm_1, hm_3, hm_7_1, hm_7, hm_21, hm_42_1, hm_42,
      Fin.val_zero, Fin.val_one, Fin.val_two]
    ext z
    simp only [Multiset.count_add, Multiset.coe_count, List.count_cons, List.count_nil]
    norm_num; ring
  · right; right; right; left
    refine hrot_eq vanishingSum10e {0, 1, 5} c hc ?_
    have hDval : ({0, 1, 5} : Finset (Fin 7)).val = ↑([0, 1, 5] : List (Fin 7)) := by decide
    have hSval : (Finset.univ \ ({0, 1, 5} : Finset (Fin 7))).val =
        ↑([2, 3, 4, 6] : List (Fin 7)) := by decide
    rw [hfin10, hDval, hSval]
    simp only [Multiset.map_coe, List.map_cons, List.map_nil, vanishingSum10e, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, hm_1, hm_3, hm_7_1, hm_7, hm_21_1, hm_21, hm_42_1,
      hm_42, Fin.val_zero, Fin.val_one, Fin.val_two]
    ext z
    simp only [Multiset.count_add, Multiset.coe_count, List.count_cons, List.count_nil]
    norm_num; ring
  · right; right; right; right
    refine hrot_eq vanishingSum10f {0, 2, 4} c hc ?_
    have hDval : ({0, 2, 4} : Finset (Fin 7)).val = ↑([0, 2, 4] : List (Fin 7)) := by decide
    have hSval : (Finset.univ \ ({0, 2, 4} : Finset (Fin 7))).val =
        ↑([1, 3, 5, 6] : List (Fin 7)) := by decide
    rw [hfin10, hDval, hSval]
    simp only [Multiset.map_coe, List.map_cons, List.map_nil, vanishingSum10f, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, hm_1, hm_3, hm_7, hm_21, hm_42_1, hm_42,
      Fin.val_zero, Fin.val_one, Fin.val_two]
    ext z
    simp only [Multiset.count_add, Multiset.coe_count, List.count_cons, List.count_nil]
    norm_num; ring

/-! ### Theorem 4.1.2: minimal vanishing sums of even length at most `10` -/

private abbrev vscFiber {n : ℕ} (r : Fin n → Fin 7) (a : Fin 7) : Finset (Fin n) :=
  Finset.univ.filter fun i => r i = a

private lemma vsc_shift_erase_fin7 (a₁ : Fin 7) :
    ((Finset.univ.erase a₁).val.map fun a : Fin 7 => zeta 7 ^ (-a₁).val * zeta 7 ^ a.val) =
      (Finset.univ.erase (0 : Fin 7)).val.map fun b : Fin 7 => zeta 7 ^ b.val := by
  let e : Fin 7 ≃ Fin 7 := Equiv.addLeft (-a₁)
  have he_apply : ∀ a : Fin 7, e a = -a₁ + a := fun _ => rfl
  have him : (Finset.univ.erase a₁).image e = Finset.univ.erase (0 : Fin 7) := by
    ext b; simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true, he_apply]
    constructor
    · rintro ⟨a, ha, rfl⟩; intro h0
      exact ha (by have := congr_arg (a₁ + ·) h0; simpa using this)
    · intro hb; refine ⟨a₁ + b, ?_, by abel⟩
      intro h; exact hb (by have := congr_arg (-a₁ + ·) h; simpa using this)
  rw [← him, Finset.image_val_of_injOn (fun _ _ _ _ h => e.injective h), Multiset.map_map]
  apply Multiset.map_congr rfl; intro a _
  dsimp only [Function.comp_def]; rw [he_apply]
  exact fin_pow_shift a (-a₁)

private lemma vsc_univ_fin7_cons (a₁ : Fin 7) :
    (Finset.univ : Finset (Fin 7)).val = a₁ ::ₘ (Finset.univ.erase a₁).val := by
  have h1 : Finset.univ = insert a₁ (Finset.univ.erase a₁) :=
    (Finset.insert_erase (Finset.mem_univ a₁)).symm
  conv_lhs => rw [h1]
  exact Finset.insert_val_of_notMem (Finset.notMem_erase a₁ _)

private lemma vsc_classify_seven_fiber {n : ℕ} {η : Fin n → ℂ} {r : Fin n → Fin 7}
    {w : Fin n → ℂ} (hη_min : rootsOfUnity.IsMinimalVanishingRootSum η)
    (hspec : ∀ i, w i ^ 30 = 1 ∧ η i = zeta 7 ^ (r i).val * w i)
    (hfull : ∀ a : Fin 7, (vscFiber r a).Nonempty)
    (heq : ∀ a b : Fin 7, ∑ i ∈ vscFiber r a, w i = ∑ i ∈ vscFiber r b, w i)
    (hcard_le4 : ∀ a : Fin 7, (vscFiber r a).card ≤ 4)
    {a₀ : Fin 7} {i₀ : Fin n} (hi₀_eq : vscFiber r a₀ = {i₀}) :
    ∀ a : Fin 7,
      ((vscFiber r a).card = 1 ∧ (vscFiber r a).val.map (fun i => (w i₀)⁻¹ * w i) = {1}) ∨
      ((vscFiber r a).card = 2 ∧
        (vscFiber r a).val.map (fun i => (w i₀)⁻¹ * w i) = {zeta 6, zeta 6 ^ 5}) ∨
      ((vscFiber r a).card = 4 ∧ (vscFiber r a).val.map (fun i => (w i₀)⁻¹ * w i) =
        {-(zeta 5), -(zeta 5 ^ 2), -(zeta 5 ^ 3), -(zeta 5 ^ 4)}) := by
  let α := w i₀
  have hα_pow : α ^ 30 = 1 := (hspec i₀).left
  have hα_root : IsRootOfUnity α := isRootOfUnity_iff.mpr ⟨30, by norm_num, hα_pow⟩
  have hno_van : ∀ (a : Fin 7) (s : Finset (Fin n)), s ⊆ vscFiber r a → s.Nonempty →
      ∑ i ∈ s, w i ≠ 0 := by
    intro a s hs hs_ne h0
    have hη0 : ∑ i ∈ s, η i = 0 := by
      have : ∑ i ∈ s, η i = zeta 7 ^ a.val * ∑ i ∈ s, w i := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i hi
        rw [(hspec i).right, (Finset.mem_filter.mp (hs hi)).right]
      rw [this, h0, mul_zero]
    have huniv := hη_min.eq_univ_of_sum_eq_zero hs_ne hη0
    obtain ⟨b, hba⟩ : ∃ b : Fin 7, b ≠ a := by
      fin_cases a
      · exact ⟨1, by decide⟩
      · exact ⟨0, by decide⟩
      · exact ⟨0, by decide⟩
      · exact ⟨0, by decide⟩
      · exact ⟨0, by decide⟩
      · exact ⟨0, by decide⟩
      · exact ⟨0, by decide⟩
    obtain ⟨j, hj⟩ := hfull b
    have hjs : j ∈ s := by rw [huniv]; exact Finset.mem_univ j
    exact hba ((Finset.mem_filter.mp hj).right.symm.trans (Finset.mem_filter.mp (hs hjs)).right)
  intro a
  let e : Fin (vscFiber r a).card ≃ { i : Fin n // i ∈ vscFiber r a } :=
    (vscFiber r a).equivFin.symm
  let wa : Fin (vscFiber r a).card → ℂ := fun j => α⁻¹ * w (e j).val
  have hwa_pow : ∀ j, wa j ^ 30 = 1 := fun j => by
    rw [mul_pow, inv_pow, hα_pow, inv_one, one_mul]; exact (hspec (e j).val).left
  have hwa_sum : ∑ j, wa j = 1 := by
    have hα_sum : ∑ i ∈ vscFiber r a, α⁻¹ * w i = 1 := by
      have heq_a : ∑ i ∈ vscFiber r a, w i = ∑ i ∈ vscFiber r a₀, w i := heq a a₀
      rw [← Finset.mul_sum, heq_a, hi₀_eq, Finset.sum_singleton]
      exact inv_mul_cancel₀ hα_root.ne_zero
    rw [← hα_sum]
    refine Finset.sum_bij (fun j _ => (e j).val) (fun j _ => (e j).property)
      (fun j₁ _ j₂ _ h => e.injective (Subtype.ext h))
      (fun i hi => ⟨e.symm ⟨i, hi⟩, Finset.mem_univ _, by simp⟩) (fun _ _ => rfl)
  have hwa_novan : ∀ s : Finset (Fin (vscFiber r a).card), s.Nonempty → ∑ j ∈ s, wa j ≠ 0 := by
    intro s hs h0
    let s' : Finset (Fin n) := s.image (fun j => (e j).val)
    have hs'_sub : s' ⊆ vscFiber r a := fun i hi => by
      rcases Finset.mem_image.mp hi with ⟨j, _, rfl⟩; exact (e j).property
    have hs'_sum : ∑ i ∈ s', w i = 0 := by
      have h1 : α⁻¹ * ∑ i ∈ s', w i = 0 := by
        rw [Finset.mul_sum, Finset.sum_image (fun j₁ _ j₂ _ h => e.injective (Subtype.ext h))]
        exact h0
      exact (mul_eq_zero.mp h1).resolve_left (inv_ne_zero hα_root.ne_zero)
    exact hno_van a s' hs'_sub (hs.image _) hs'_sum
  have hval_eq : (vscFiber r a).val.map (fun i => α⁻¹ * w i) = Finset.univ.val.map wa := by
    have he_val : Finset.univ.val.map (fun j => (e j).val) = (vscFiber r a).val := by
      have h1 : Finset.univ.image (fun j => (e j).val) = vscFiber r a := by
        ext i; simp only [Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨fun ⟨j, hj⟩ => hj ▸ (e j).property, fun hi => ⟨e.symm ⟨i, hi⟩, by simp⟩⟩
      conv_rhs => rw [← h1]
      exact (Finset.image_val_of_injOn (fun j₁ _ j₂ _ h => e.injective (Subtype.ext h))).symm
    rw [← he_val, Multiset.map_map]; rfl
  rcases sum_pow_thirty_eq_one_cases (hcard_le4 a) hwa_pow hwa_sum hwa_novan with
    ⟨hc1, h1⟩ | ⟨hc2, h2⟩ | ⟨hc4, h4⟩
  · left; refine ⟨hc1, ?_⟩
    rw [hval_eq]
    have hwa1 : wa = fun _ => 1 := funext h1
    rw [hwa1]
    have hcard1 : (Finset.univ : Finset (Fin (vscFiber r a).card)).val.card = 1 := by simp [hc1]
    obtain ⟨j, hj⟩ := Multiset.card_eq_one.mp hcard1
    rw [hj, Multiset.map_singleton]
  · right; left; exact ⟨hc2, hval_eq.trans h2⟩
  · right; right; exact ⟨hc4, hval_eq.trans h4⟩

private lemma vsc_seven_case_8a {n : ℕ} {η : Fin n → ℂ} {r : Fin n → Fin 7} {w : Fin n → ℂ}
    {α : ℂ} (hα_root : IsRootOfUnity α)
    (hpart_η : (Finset.univ : Finset (Fin n)).val.map (fun i => α⁻¹ * η i) =
      (Finset.univ : Finset (Fin 7)).val.bind (fun a =>
        ((vscFiber r a).val.map fun i => α⁻¹ * w i).map (fun z => zeta 7 ^ a.val * z)))
    (hfiber_cls : ∀ a : Fin 7,
      ((vscFiber r a).card = 1 ∧ (vscFiber r a).val.map (fun i => α⁻¹ * w i) = {1}) ∨
      ((vscFiber r a).card = 2 ∧
        (vscFiber r a).val.map (fun i => α⁻¹ * w i) = {zeta 6, zeta 6 ^ 5}) ∨
      ((vscFiber r a).card = 4 ∧ (vscFiber r a).val.map (fun i => α⁻¹ * w i) =
        {-(zeta 5), -(zeta 5 ^ 2), -(zeta 5 ^ 3), -(zeta 5 ^ 4)}))
    (hD4_0 : (Finset.univ.filter fun a : Fin 7 => (vscFiber r a).card = 4).card = 0)
    (hD2_1 : (Finset.univ.filter fun a : Fin 7 => (vscFiber r a).card = 2).card = 1) :
    EqUpToRotPerm η vanishingSum8a := by
  obtain ⟨a₁, ha₁_eq⟩ := Finset.card_eq_one.mp hD2_1
  have hfiber_val : ∀ a : Fin 7,
      ((vscFiber r a).val.map fun i => α⁻¹ * w i).map (fun z => zeta 7 ^ a.val * z) =
        if a = a₁ then {zeta 7 ^ a.val * zeta 6, zeta 7 ^ a.val * zeta 6 ^ 5}
        else {zeta 7 ^ a.val} := by
    intro a
    by_cases ha : a = a₁
    · subst ha
      have hmem2 : a ∈ Finset.univ.filter (fun b : Fin 7 => (vscFiber r b).card = 2) :=
        ha₁_eq ▸ Finset.mem_singleton_self a
      have hc2 : (vscFiber r a).card = 2 := (Finset.mem_filter.mp hmem2).right
      have hcls := (hfiber_cls a).resolve_left (fun h => by omega) |>.resolve_right
        (fun h => by omega)
      rw [hcls.right]; simp
    · have hnot2 : a ∉ Finset.univ.filter (fun b : Fin 7 => (vscFiber r b).card = 2) := by
        rw [ha₁_eq]; simpa using ha
      have hnot4 : a ∉ Finset.univ.filter (fun b : Fin 7 => (vscFiber r b).card = 4) := by
        rw [Finset.card_eq_zero.mp hD4_0]; simp
      have hc1 := (hfiber_cls a).resolve_right (fun h => by
        rcases h with ⟨h2, _⟩ | ⟨h4, _⟩
        · exact hnot2 (Finset.mem_filter.mpr ⟨Finset.mem_univ a, h2⟩)
        · exact hnot4 (Finset.mem_filter.mpr ⟨Finset.mem_univ a, h4⟩))
      rw [hc1.right]; simp [ha]
  rw [Multiset.bind_congr (fun a _ => hfiber_val a), vsc_univ_fin7_cons a₁,
    Multiset.cons_bind] at hpart_η
  simp only [↓reduceIte] at hpart_η
  have herase_bind : (Finset.univ.erase a₁).val.bind (fun a =>
      if a = a₁ then {zeta 7 ^ a.val * zeta 6, zeta 7 ^ a.val * zeta 6 ^ 5}
      else {zeta 7 ^ a.val}) = (Finset.univ.erase a₁).val.map (fun a => zeta 7 ^ a.val) := by
    have hcon : (Finset.univ.erase a₁).val.bind (fun a =>
        if a = a₁ then {zeta 7 ^ a.val * zeta 6, zeta 7 ^ a.val * zeta 6 ^ 5}
        else {zeta 7 ^ a.val}) =
        (Finset.univ.erase a₁).val.bind (fun a => {zeta 7 ^ a.val}) := by
      apply Multiset.bind_congr; intro a ha
      have hne : a ≠ a₁ := (Finset.mem_erase.mp (show a ∈ Finset.univ.erase a₁ from ha)).left
      simp [hne]
    rw [hcon, Multiset.bind_singleton]
  rw [herase_bind] at hpart_η
  have hmul := congr_arg (Multiset.map (fun z : ℂ => zeta 7 ^ (-a₁).val * z)) hpart_η
  simp only [Multiset.map_add, Multiset.map_map, Function.comp_def,
    Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton] at hmul
  have ha1_zero : zeta 7 ^ (-a₁).val * zeta 7 ^ a₁.val = 1 := by
    rw [fin_pow_shift, neg_add_cancel, Fin.val_zero, pow_zero]
  simp only [← mul_assoc, ha1_zero, one_mul, vsc_shift_erase_fin7 a₁] at hmul
  have herase0 : (Finset.univ.erase (0 : Fin 7)).val =
      ↑([1, 2, 3, 4, 5, 6] : List (Fin 7)) := by decide
  have hfin8 : (Finset.univ : Finset (Fin 8)).val =
      ↑([0, 1, 2, 3, 4, 5, 6, 7] : List (Fin 8)) := by decide
  refine eqUpToRotPerm_of_multiset
    ((isRootOfUnity_zeta_pow 7 (by norm_num) (-a₁).val).mul hα_root.inv) ?_
  have hpair : (zeta 6 ::ₘ {zeta 6 ^ 5} : Multiset ℂ) = ↑([zeta 6, zeta 6 ^ 5] : List ℂ) := rfl
  rw [hmul, hpair, herase0, hfin8]
  simp only [Multiset.map_coe, List.map_cons, List.map_nil, Fin.val_one, pow_one, Fin.val_two,
    vanishingSum8a, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ext z
  simp only [Multiset.count_add, Multiset.coe_count, List.count_cons, List.count_nil]
  norm_num; ring

private lemma vsc_seven_case_10a {n : ℕ} {η : Fin n → ℂ} {r : Fin n → Fin 7} {w : Fin n → ℂ}
    {α : ℂ} (hα_root : IsRootOfUnity α)
    (hpart_η : (Finset.univ : Finset (Fin n)).val.map (fun i => α⁻¹ * η i) =
      (Finset.univ : Finset (Fin 7)).val.bind (fun a =>
        ((vscFiber r a).val.map fun i => α⁻¹ * w i).map (fun z => zeta 7 ^ a.val * z)))
    (hfiber_cls : ∀ a : Fin 7,
      ((vscFiber r a).card = 1 ∧ (vscFiber r a).val.map (fun i => α⁻¹ * w i) = {1}) ∨
      ((vscFiber r a).card = 2 ∧
        (vscFiber r a).val.map (fun i => α⁻¹ * w i) = {zeta 6, zeta 6 ^ 5}) ∨
      ((vscFiber r a).card = 4 ∧ (vscFiber r a).val.map (fun i => α⁻¹ * w i) =
        {-(zeta 5), -(zeta 5 ^ 2), -(zeta 5 ^ 3), -(zeta 5 ^ 4)}))
    (hD4_1 : (Finset.univ.filter fun a : Fin 7 => (vscFiber r a).card = 4).card = 1)
    (hD2_0 : (Finset.univ.filter fun a : Fin 7 => (vscFiber r a).card = 2).card = 0) :
    EqUpToRotPerm η vanishingSum10a := by
  obtain ⟨a₁, ha₁_eq⟩ := Finset.card_eq_one.mp hD4_1
  have hfiber_val : ∀ a : Fin 7,
      ((vscFiber r a).val.map fun i => α⁻¹ * w i).map (fun z => zeta 7 ^ a.val * z) =
        if a = a₁ then
          {zeta 7 ^ a.val * -(zeta 5), zeta 7 ^ a.val * -(zeta 5 ^ 2),
           zeta 7 ^ a.val * -(zeta 5 ^ 3), zeta 7 ^ a.val * -(zeta 5 ^ 4)}
        else {zeta 7 ^ a.val} := by
    intro a
    by_cases ha : a = a₁
    · subst ha
      have hmem4 : a ∈ Finset.univ.filter (fun b : Fin 7 => (vscFiber r b).card = 4) :=
        ha₁_eq ▸ Finset.mem_singleton_self a
      have hc4 : (vscFiber r a).card = 4 := (Finset.mem_filter.mp hmem4).right
      have hcls := (hfiber_cls a).resolve_left (fun h => by omega) |>.resolve_left
        (fun h => by omega)
      rw [hcls.right]; simp
    · have hnot4 : a ∉ Finset.univ.filter (fun b : Fin 7 => (vscFiber r b).card = 4) := by
        rw [ha₁_eq]; simpa using ha
      have hnot2 : a ∉ Finset.univ.filter (fun b : Fin 7 => (vscFiber r b).card = 2) := by
        rw [Finset.card_eq_zero.mp hD2_0]; simp
      have hc1 := (hfiber_cls a).resolve_right (fun h => by
        rcases h with ⟨h2, _⟩ | ⟨h4, _⟩
        · exact hnot2 (Finset.mem_filter.mpr ⟨Finset.mem_univ a, h2⟩)
        · exact hnot4 (Finset.mem_filter.mpr ⟨Finset.mem_univ a, h4⟩))
      rw [hc1.right]; simp [ha]
  rw [Multiset.bind_congr (fun a _ => hfiber_val a), vsc_univ_fin7_cons a₁,
    Multiset.cons_bind] at hpart_η
  simp only [↓reduceIte] at hpart_η
  have herase_bind : (Finset.univ.erase a₁).val.bind (fun a =>
      if a = a₁ then
        {zeta 7 ^ a.val * -(zeta 5), zeta 7 ^ a.val * -(zeta 5 ^ 2),
         zeta 7 ^ a.val * -(zeta 5 ^ 3), zeta 7 ^ a.val * -(zeta 5 ^ 4)}
      else {zeta 7 ^ a.val}) =
      (Finset.univ.erase a₁).val.map (fun a => zeta 7 ^ a.val) := by
    have hcon : (Finset.univ.erase a₁).val.bind (fun a =>
        if a = a₁ then
          {zeta 7 ^ a.val * -(zeta 5), zeta 7 ^ a.val * -(zeta 5 ^ 2),
           zeta 7 ^ a.val * -(zeta 5 ^ 3), zeta 7 ^ a.val * -(zeta 5 ^ 4)}
        else {zeta 7 ^ a.val}) =
        (Finset.univ.erase a₁).val.bind (fun a => {zeta 7 ^ a.val}) := by
      apply Multiset.bind_congr; intro a ha
      have hne : a ≠ a₁ := (Finset.mem_erase.mp (show a ∈ Finset.univ.erase a₁ from ha)).left
      simp [hne]
    rw [hcon, Multiset.bind_singleton]
  rw [herase_bind] at hpart_η
  have hmul := congr_arg (Multiset.map (fun z : ℂ => zeta 7 ^ (-a₁).val * z)) hpart_η
  simp only [Multiset.map_add, Multiset.map_map, Function.comp_def,
    Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton] at hmul
  have ha1_zero : zeta 7 ^ (-a₁).val * zeta 7 ^ a₁.val = 1 := by
    rw [fin_pow_shift, neg_add_cancel, Fin.val_zero, pow_zero]
  have hneg_z5 : ∀ k : ℕ, -(zeta 5 ^ k) = zeta 10 ^ ((5 + 2 * k) % 10) := fun k => by
    have hm1 : (-1 : ℂ) = zeta 10 ^ 5 := neg_one_eq_zeta_even 5 (by norm_num)
    have hz5 : zeta 5 ^ k = zeta 10 ^ (2 * k) :=
      zeta_pow_eq_zeta_mul (d := 5) (k := 2) (a := k) (by norm_num) (by norm_num)
    calc -(zeta 5 ^ k) = (-1 : ℂ) * zeta 5 ^ k := by ring
      _ = zeta 10 ^ 5 * zeta 10 ^ (2 * k) := by rw [hm1, hz5]
      _ = zeta 10 ^ ((5 + 2 * k) % 10) := zeta_mul_zeta_pow
  have hn1 : -(zeta 5) = zeta 10 ^ 7 := by simpa using hneg_z5 1
  have hn2 : -(zeta 5 ^ 2) = zeta 10 ^ 9 := by simpa using hneg_z5 2
  have hn3 : -(zeta 5 ^ 3) = zeta 10 := by simpa using hneg_z5 3
  have hn4 : -(zeta 5 ^ 4) = zeta 10 ^ 3 := by simpa using hneg_z5 4
  simp only [← mul_assoc, ha1_zero, one_mul, vsc_shift_erase_fin7 a₁, hn1, hn2, hn3, hn4] at hmul
  have herase0 : (Finset.univ.erase (0 : Fin 7)).val =
      ↑([1, 2, 3, 4, 5, 6] : List (Fin 7)) := by decide
  have hfin10 : (Finset.univ : Finset (Fin 10)).val =
      ↑([0, 1, 2, 3, 4, 5, 6, 7, 8, 9] : List (Fin 10)) := by decide
  refine eqUpToRotPerm_of_multiset
    ((isRootOfUnity_zeta_pow 7 (by norm_num) (-a₁).val).mul hα_root.inv) ?_
  have hquad : (zeta 10 ^ 7 ::ₘ zeta 10 ^ 9 ::ₘ zeta 10 ::ₘ {zeta 10 ^ 3} : Multiset ℂ) =
      ↑([zeta 10 ^ 7, zeta 10 ^ 9, zeta 10, zeta 10 ^ 3] : List ℂ) := rfl
  rw [hmul, hquad, herase0, hfin10]
  simp only [Multiset.map_coe, List.map_cons, List.map_nil, Fin.val_one, pow_one, Fin.val_two,
    vanishingSum10a, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ext z
  simp only [Multiset.count_add, Multiset.coe_count, List.count_cons, List.count_nil]
  norm_num; ring

private lemma vsc_seven_case_split {n : ℕ} {ξ : Fin n → ℂ} {ρ₀ α : ℂ} {r : Fin n → Fin 7}
    {w : Fin n → ℂ} (hρ₀ : IsRootOfUnity ρ₀) (hα_root : IsRootOfUnity α)
    (hpart_η : (Finset.univ : Finset (Fin n)).val.map (fun i => α⁻¹ * (ρ₀ * ξ i)) =
      (Finset.univ : Finset (Fin 7)).val.bind (fun a =>
        ((vscFiber r a).val.map fun i => α⁻¹ * w i).map (fun z => zeta 7 ^ a.val * z)))
    (hfiber_cls : ∀ a : Fin 7,
      ((vscFiber r a).card = 1 ∧ (vscFiber r a).val.map (fun i => α⁻¹ * w i) = {1}) ∨
      ((vscFiber r a).card = 2 ∧
        (vscFiber r a).val.map (fun i => α⁻¹ * w i) = {zeta 6, zeta 6 ^ 5}) ∨
      ((vscFiber r a).card = 4 ∧ (vscFiber r a).val.map (fun i => α⁻¹ * w i) =
        {-(zeta 5), -(zeta 5 ^ 2), -(zeta 5 ^ 3), -(zeta 5 ^ 4)}))
    (hD4_0 : (Finset.univ.filter fun a : Fin 7 => (vscFiber r a).card = 4).card = 0) :
    IsSevenCosetSplit ξ := by
  let D2 : Finset (Fin 7) := Finset.univ.filter fun a => (vscFiber r a).card = 2
  refine isSevenCosetSplit_iff.mpr ⟨D2, α⁻¹ * ρ₀, hα_root.inv.mul hρ₀, ?_⟩
  have hlhs : (Finset.univ.val.map fun i => (α⁻¹ * ρ₀) * ξ i) =
      (Finset.univ.val.map fun i => α⁻¹ * (ρ₀ * ξ i)) := by
    apply Multiset.map_congr rfl; intro i _; ring
  rw [hlhs, hpart_η]
  have hfiber_val : ∀ a : Fin 7,
      ((vscFiber r a).val.map fun i => α⁻¹ * w i).map (fun z => zeta 7 ^ a.val * z) =
        if a ∈ D2 then {zeta 7 ^ a.val * zeta 6, zeta 7 ^ a.val * zeta 6 ^ 5}
        else {zeta 7 ^ a.val} := by
    intro a
    by_cases ha : a ∈ D2
    · have hc2 : (vscFiber r a).card = 2 := (Finset.mem_filter.mp ha).right
      have hcls := (hfiber_cls a).resolve_left (fun h => by omega) |>.resolve_right
        (fun h => by omega)
      rw [hcls.right]; simp [ha]
    · have hnot4 : a ∉ Finset.univ.filter (fun b : Fin 7 => (vscFiber r b).card = 4) := by
        rw [Finset.card_eq_zero.mp hD4_0]; simp
      have hc1 := (hfiber_cls a).resolve_right (fun h => by
        rcases h with ⟨h2, _⟩ | ⟨h4, _⟩
        · exact ha (Finset.mem_filter.mpr ⟨Finset.mem_univ a, h2⟩)
        · exact hnot4 (Finset.mem_filter.mpr ⟨Finset.mem_univ a, h4⟩))
      rw [hc1.right]; simp [ha]
  rw [Multiset.bind_congr (fun a _ => hfiber_val a)]
  have huniv_split : (Finset.univ : Finset (Fin 7)).val = D2.val + (Finset.univ \ D2).val := by
    have h1 : D2.disjUnion (Finset.univ \ D2) Finset.disjoint_sdiff = Finset.univ := by ext a; simp
    conv_lhs => rw [← h1]
    exact Finset.disjUnion_val _ _ _
  rw [huniv_split, Multiset.add_bind]
  have hb1 : D2.val.bind (fun a => if a ∈ D2 then
          {zeta 7 ^ a.val * zeta 6, zeta 7 ^ a.val * zeta 6 ^ 5}
        else {zeta 7 ^ a.val}) =
      (D2.val.map fun a => zeta 7 ^ a.val * zeta 6) +
      (D2.val.map fun a => zeta 7 ^ a.val * zeta 6 ^ 5) := by
    have hcon : D2.val.bind (fun a => if a ∈ D2 then
            {zeta 7 ^ a.val * zeta 6, zeta 7 ^ a.val * zeta 6 ^ 5}
          else {zeta 7 ^ a.val}) =
        D2.val.bind (fun a => {zeta 7 ^ a.val * zeta 6} + {zeta 7 ^ a.val * zeta 6 ^ 5}) := by
      apply Multiset.bind_congr; intro a ha
      simp only [Finset.mem_def.mpr ha, ↓reduceIte]; rfl
    rw [hcon, Multiset.bind_add, Multiset.bind_singleton, Multiset.bind_singleton]
  have hb2 : (Finset.univ \ D2).val.bind (fun a => if a ∈ D2 then
          {zeta 7 ^ a.val * zeta 6, zeta 7 ^ a.val * zeta 6 ^ 5}
        else {zeta 7 ^ a.val}) =
      (Finset.univ \ D2).val.map fun a => zeta 7 ^ a.val := by
    have hcon : (Finset.univ \ D2).val.bind (fun a => if a ∈ D2 then
            {zeta 7 ^ a.val * zeta 6, zeta 7 ^ a.val * zeta 6 ^ 5}
          else {zeta 7 ^ a.val}) =
        (Finset.univ \ D2).val.bind (fun a => {zeta 7 ^ a.val}) := by
      apply Multiset.bind_congr; intro a ha
      simp only [(Finset.mem_sdiff.mp (show a ∈ Finset.univ \ D2 from ha)).right, ↓reduceIte]
    rw [hcon, Multiset.bind_singleton]
  rw [hb1, hb2]

private lemma vsc_single_seven_coset {n : ℕ} {ξ : Fin n → ℂ} {ρ₀ : ℂ} {r : Fin n → Fin 7}
    {w : Fin n → ℂ} (hρ₀ : IsRootOfUnity ρ₀)
    (hη_min : rootsOfUnity.IsMinimalVanishingRootSum (fun i => ρ₀ * ξ i))
    (hn0 : 0 < n) (hn10 : n ≤ 10) (heven : Even n)
    (hspec : ∀ i, w i ^ 30 = 1 ∧ ρ₀ * ξ i = zeta 7 ^ (r i).val * w i)
    (hsingle : ∀ i j, r i = r j) :
    (n = 2 ∧ EqUpToRotPerm ξ vanishingSum2) ∨
    (n = 6 ∧ EqUpToRotPerm ξ vanishingSum6) ∨
    (n = 8 ∧ (EqUpToRotPerm ξ vanishingSum8a ∨ IsFiveCosetSplit ξ)) ∨
    (n = 10 ∧ (EqUpToRotPerm ξ vanishingSum10a ∨ IsSevenCosetSplit ξ)) := by
  let r₀ := r ⟨0, hn0⟩
  let ρ₁ : ℂ := (zeta 7 ^ r₀.val)⁻¹
  have hρ₁ : IsRootOfUnity ρ₁ := (isRootOfUnity_zeta_pow 7 (by norm_num) _).inv
  have hmin30 : rootsOfUnity.IsMinimalVanishingRootSum (fun i => ρ₁ * (ρ₀ * ξ i)) :=
    hη_min.mul_left (isRootOfUnity_iff_isOfFinOrder.mp hρ₁)
  have hpow30 : ∀ i, (ρ₁ * (ρ₀ * ξ i)) ^ 30 = 1 := fun i => by
    have hr : r i = r₀ := hsingle i ⟨0, hn0⟩
    have h1 : ρ₁ * (ρ₀ * ξ i) = w i := by
      rw [(hspec i).right, hr, ← mul_assoc,
        inv_mul_cancel₀ (pow_ne_zero _ (zeta_ne_zero 7)), one_mul]
    rw [h1]; exact (hspec i).left
  have hback' : ∀ {m : ℕ} {τ : Fin m → ℂ},
      EqUpToRotPerm (fun i => ρ₁ * (ρ₀ * ξ i)) τ → EqUpToRotPerm ξ τ := by
    intro m τ h
    rcases eqUpToRotPerm_iff.mp h with ⟨ρ₂, σ, hρ₂, hσ⟩
    exact eqUpToRotPerm_iff.mpr ⟨ρ₂ * (ρ₁ * ρ₀), σ, hρ₂.mul (hρ₁.mul hρ₀),
      fun i => by rw [mul_assoc, mul_assoc]; exact hσ i⟩
  rcases minimalVanishing_pow_thirty_cases hmin30 hpow30 hn0 hn10 with
    ⟨hn2, h2⟩ | ⟨hn3, _⟩ | ⟨hn5, hn9, hsplit5⟩
  · exact Or.inl ⟨hn2, hback' h2⟩
  · rcases heven with ⟨k, hk⟩; omega
  · have hsplit5_ξ : IsFiveCosetSplit ξ := by
      rcases isFiveCosetSplit_iff.mp hsplit5 with ⟨D, ρ₂, hρ₂, hm⟩
      refine isFiveCosetSplit_iff.mpr ⟨D, ρ₂ * (ρ₁ * ρ₀), hρ₂.mul (hρ₁.mul hρ₀), ?_⟩
      convert hm using 1
      apply Multiset.map_congr rfl; intro i _; ring
    rcases heven with ⟨k, hk⟩
    have h68 : n = 6 ∨ n = 8 := by omega
    rcases h68 with hn6 | hn8
    · exact Or.inr (Or.inl ⟨hn6, fiveCosetSplit_eq_vanishingSum6 hn6 hsplit5_ξ⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨hn8, Or.inr hsplit5_ξ⟩))

/-- Structural form of Theorem 4.1.2. A minimal vanishing sum `ξ` of roots of unity of even length
`0 < n ≤ 10` satisfies one of:
* `n = 2` and `ξ` is `vanishingSum2` up to rotation and permutation;
* `n = 6` and `ξ` is `vanishingSum6` up to rotation and permutation;
* `n = 8` and `ξ` is `vanishingSum8a` up to rotation and permutation, or `IsFiveCosetSplit ξ`;
* `n = 10` and `ξ` is `vanishingSum10a` up to rotation and permutation, or `IsSevenCosetSplit ξ`.

The coset-split form of the last two cases is the one used in the proof of Lemma 4.1.3. -/
theorem minimalVanishing_even_le_ten_cosetSplit {n : ℕ} {ξ : Fin n → ℂ}
    (hmin : rootsOfUnity.IsMinimalVanishingRootSum ξ)
    (hn0 : 0 < n) (hn10 : n ≤ 10) (heven : Even n) :
    (n = 2 ∧ EqUpToRotPerm ξ vanishingSum2) ∨
    (n = 6 ∧ EqUpToRotPerm ξ vanishingSum6) ∨
    (n = 8 ∧ (EqUpToRotPerm ξ vanishingSum8a ∨ IsFiveCosetSplit ξ)) ∨
    (n = 10 ∧ (EqUpToRotPerm ξ vanishingSum10a ∨ IsSevenCosetSplit ξ)) := by
  -- Step 1: Rotate by Mann's theorem so all entries are `primorial n`-th roots, hence 210th roots.
  obtain ⟨ρ₀, hρ₀_fin, _, hpow_prim⟩ := rootsOfUnity.exists_rotation_pow_primorial_eq_one hmin
  have hρ₀ : IsRootOfUnity ρ₀ := isRootOfUnity_iff_isOfFinOrder.mpr hρ₀_fin
  have hdiv210 : primorial n ∣ 210 := by
    have hle : primorial n ∣ primorial 10 := primorial_dvd_primorial hn10
    have h10 : primorial 10 = 210 := by decide
    rwa [h10] at hle
  let η : Fin n → ℂ := fun i => ρ₀ * ξ i
  have hη_min : rootsOfUnity.IsMinimalVanishingRootSum η := hmin.mul_left hρ₀_fin
  have hη_210 : ∀ i, η i ^ 210 = 1 := fun i => by
    rcases hdiv210 with ⟨q, hq⟩
    rw [hq, pow_mul, hpow_prim i, one_pow]
  have hback : ∀ {m : ℕ} {τ : Fin m → ℂ}, EqUpToRotPerm η τ → EqUpToRotPerm ξ τ := by
    intro m τ h
    rcases eqUpToRotPerm_iff.mp h with ⟨ρ₁, σ, hρ₁, hσ⟩
    exact eqUpToRotPerm_iff.mpr ⟨ρ₁ * ρ₀, σ, hρ₁.mul hρ₀, fun i => by rw [mul_assoc]; exact hσ i⟩
  -- Step 2: Prime-coset descent for `p = 7, M = 30`.
  obtain ⟨r, w, hspec, hsingle | ⟨hfull, heq⟩⟩ :=
    minimalVanishing_prime_coset_descent (p := 7) (M := 30) (by decide) (by norm_num) (by decide)
      hη_min (by simpa using hη_210)
  · exact vsc_single_seven_coset hρ₀ hη_min hn0 hn10 heven hspec hsingle
  · -- All 7 fibers nonempty and have equal nonzero sum.
    have hcard_sum : ∑ a : Fin 7, (vscFiber r a).card = n := by
      have h1 := Finset.card_eq_sum_card_fiberwise (f := r) (s := Finset.univ) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)
      simpa [vscFiber] using h1.symm
    have hcard_pos : ∀ a : Fin 7, 1 ≤ (vscFiber r a).card := fun a =>
      Finset.one_le_card.mpr (hfull a)
    have hn7 : 7 ≤ n := by
      calc 7 = ∑ _a : Fin 7, 1 := by simp
        _ ≤ ∑ a : Fin 7, (vscFiber r a).card := Finset.sum_le_sum fun a _ => hcard_pos a
        _ = n := hcard_sum
    have hcard_le4 : ∀ a : Fin 7, (vscFiber r a).card ≤ 4 := fun a => by
      have hrest : 6 ≤ ∑ b ∈ Finset.univ.erase a, (vscFiber r b).card := by
        calc 6 = ∑ _b ∈ Finset.univ.erase a, 1 := by simp
          _ ≤ ∑ b ∈ Finset.univ.erase a, (vscFiber r b).card :=
              Finset.sum_le_sum fun b _ => hcard_pos b
      have htot := Finset.add_sum_erase Finset.univ (fun b => (vscFiber r b).card)
        (Finset.mem_univ a)
      omega
    have hex1 : ∃ a₀ : Fin 7, (vscFiber r a₀).card = 1 := by
      by_contra hno; push Not at hno
      have hge2 : ∀ a : Fin 7, 2 ≤ (vscFiber r a).card := fun a => by
        have := hcard_pos a; have := hno a; omega
      have h14 : 14 ≤ ∑ a : Fin 7, (vscFiber r a).card := by
        calc 14 = ∑ _a : Fin 7, 2 := by simp
          _ ≤ ∑ a : Fin 7, (vscFiber r a).card := Finset.sum_le_sum fun a _ => hge2 a
      omega
    rcases hex1 with ⟨a₀, ha₀⟩
    obtain ⟨i₀, hi₀_eq⟩ := Finset.card_eq_one.mp ha₀
    let α := w i₀
    have hα_root : IsRootOfUnity α := isRootOfUnity_iff.mpr ⟨30, by norm_num, (hspec i₀).left⟩
    have hfiber_cls := vsc_classify_seven_fiber hη_min hspec hfull heq hcard_le4 hi₀_eq
    set D2 : Finset (Fin 7) := Finset.univ.filter fun a => (vscFiber r a).card = 2
    set D4 : Finset (Fin 7) := Finset.univ.filter fun a => (vscFiber r a).card = 4
    have hcard_eq : n = 7 + D2.card + 3 * D4.card := by
      rw [← hcard_sum]
      have hterm : ∀ a : Fin 7, (vscFiber r a).card =
          1 + (if a ∈ D2 then 1 else 0) + (if a ∈ D4 then 3 else 0) := fun a => by
        rcases hfiber_cls a with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> simp [D2, D4, h]
      calc ∑ a : Fin 7, (vscFiber r a).card
          = ∑ a : Fin 7, (1 + (if a ∈ D2 then 1 else 0) + (if a ∈ D4 then 3 else 0)) :=
              Finset.sum_congr rfl fun a _ => hterm a
        _ = 7 + D2.card + 3 * D4.card := by simp [Finset.sum_add_distrib, mul_comm]
    have hpart_η : (Finset.univ : Finset (Fin n)).val.map (fun i => α⁻¹ * η i) =
        (Finset.univ : Finset (Fin 7)).val.bind (fun a =>
          ((vscFiber r a).val.map fun i => α⁻¹ * w i).map (fun z => zeta 7 ^ a.val * z)) := by
      have hpart : (Finset.univ : Finset (Fin n)).val =
          (Finset.univ : Finset (Fin 7)).val.bind (fun a => (vscFiber r a).val) := by
        have hbi : (Finset.univ : Finset (Fin n)) =
            Finset.univ.disjiUnion (vscFiber r) (fun a _ b _ hab => by
              -- Unfold `PairwiseDisjoint` into `Disjoint` on fibers.
              change Disjoint (vscFiber r a) (vscFiber r b)
              rw [Finset.disjoint_left]; intro i hia hib
              exact hab ((Finset.mem_filter.mp hia).right.symm.trans
                (Finset.mem_filter.mp hib).right)) := by
          ext i; simp
        rw [hbi]; exact Finset.disjiUnion_val _ _ _
      rw [hpart, Multiset.map_bind]
      apply Multiset.bind_congr; intro a _; rw [Multiset.map_map]
      apply Multiset.map_congr rfl; intro i hi
      have hria : r i = a := (Finset.mem_filter.mp (show i ∈ vscFiber r a from hi)).right
      dsimp only [Function.comp_def]; rw [(hspec i).right, hria]; ring
    rcases heven with ⟨k, hk⟩
    have h810 : n = 8 ∨ n = 10 := by omega
    rcases h810 with hn8 | hn10'
    · have hD4_0 : D4.card = 0 := by omega
      have hD2_1 : D2.card = 1 := by omega
      exact Or.inr (Or.inr (Or.inl ⟨hn8, Or.inl (hback (vsc_seven_case_8a hα_root hpart_η
        hfiber_cls hD4_0 hD2_1))⟩))
    · have hsplit10 : (D4.card = 1 ∧ D2.card = 0) ∨ (D4.card = 0 ∧ D2.card = 3) := by omega
      rcases hsplit10 with ⟨hD4_1, hD2_0⟩ | ⟨hD4_0, _⟩
      · exact Or.inr (Or.inr (Or.inr ⟨hn10', Or.inl (hback (vsc_seven_case_10a hα_root hpart_η
          hfiber_cls hD4_1 hD2_0))⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨hn10', Or.inr (vsc_seven_case_split hρ₀ hα_root hpart_η
          hfiber_cls hD4_0)⟩))

/-- **Theorem 4.1.2** (Conway, Jones; Poonen, Rubinstein). Every primitive vanishing sum of roots
of unity of even length `0 < n ≤ 10` is, up to multiplication by a root of unity and permutation
of the terms, one of the following eleven sums:
* `n = 2`: `vanishingSum2`;
* `n = 6`: `vanishingSum6`;
* `n = 8`: `vanishingSum8a`, `vanishingSum8b` or `vanishingSum8c`;
* `n = 10`: `vanishingSum10a`, `vanishingSum10b`, `vanishingSum10c`, `vanishingSum10d`,
  `vanishingSum10e` or `vanishingSum10f`.

In particular `n = 4` does not occur (see also `not_minimalVanishing_four`). The sums
`vanishingSum8b` and `vanishingSum8c` are corrected versions of the two 8-term sums of `30`th
roots of unity printed in the paper, which are not primitive. This theorem only asserts that the
list is exhaustive. -/
theorem minimalVanishing_even_le_ten_classification {n : ℕ} {ξ : Fin n → ℂ}
    (hmin : rootsOfUnity.IsMinimalVanishingRootSum ξ)
    (hn0 : 0 < n) (hn10 : n ≤ 10) (heven : Even n) :
    (n = 2 ∧ EqUpToRotPerm ξ vanishingSum2) ∨
    (n = 6 ∧ EqUpToRotPerm ξ vanishingSum6) ∨
    (n = 8 ∧ (EqUpToRotPerm ξ vanishingSum8a ∨ EqUpToRotPerm ξ vanishingSum8b ∨
      EqUpToRotPerm ξ vanishingSum8c)) ∨
    (n = 10 ∧ (EqUpToRotPerm ξ vanishingSum10a ∨ EqUpToRotPerm ξ vanishingSum10b ∨
      EqUpToRotPerm ξ vanishingSum10c ∨ EqUpToRotPerm ξ vanishingSum10d ∨
      EqUpToRotPerm ξ vanishingSum10e ∨ EqUpToRotPerm ξ vanishingSum10f)) := by
  rcases minimalVanishing_even_le_ten_cosetSplit hmin hn0 hn10 heven with
    h2 | h6 | ⟨hn8, h8a | h8s⟩ | ⟨hn10', h10a | h10s⟩
  · exact Or.inl h2
  · exact Or.inr (Or.inl h6)
  · exact Or.inr (Or.inr (Or.inl ⟨hn8, Or.inl h8a⟩))
  · rcases fiveCosetSplit_eq_vanishingSum8 hn8 h8s with h8b | h8c
    · exact Or.inr (Or.inr (Or.inl ⟨hn8, Or.inr (Or.inl h8b)⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨hn8, Or.inr (Or.inr h8c)⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨hn10', Or.inl h10a⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨hn10', Or.inr (sevenCosetSplit_eq_vanishingSum10 hn10' h10s)⟩))

end Papers.arxiv_1004_0665
