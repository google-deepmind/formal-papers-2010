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

public import Papers.arxiv_1004_0665.CyclotomicInteger.Basic

import Papers.arxiv_1004_0665.NormalizedTrace.Cassels
import Papers.arxiv_1004_0665.Cyclotomic84.Field7
import Papers.arxiv_1004_0665.SmallSums.Houses
import Papers.arxiv_1004_0665.VanishingSums.Classification
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.NormNum

/-!
# Computable normalized traces and house lower bounds in `ℚ(ζ₄₂₀)`

Section 8 of the paper ("Final reductions", the prime `p = 5`) relies on computer enumerations of
sums of roots of unity in `ℚ(ζ₈₄)` and `ℚ(ζ₄₂₀)`. This file provides the computable functions used
to carry out those enumerations by `decide`, with their soundness proofs, and the instances of
Cassels' identity (equation (1) of Section 5 of the paper) used in Section 8.

## Main definitions

* `evalTerms84`, `evalTerms420`: the complex number represented by a list of `(sign, exponent)`
  pairs, as a signed sum of 84th, respectively 420th, roots of unity.
* `m24`: the integer `24 * normTrace (evalTerms84 terms)`, computed from the table `r84` of
  Ramanujan sums modulo `84`. `m24Two`, `m24Diff22` and the `ℕ`-valued `m24TwoNat`, `m24ThreeNat`,
  `m24Diff22Nat` are special cases that reduce faster.
* `cos420`: a table of `10000 * cos (2 * π * k / 420)` rounded to integers.
* `hasLargeConj420`: a check that some Galois conjugate of `evalTerms420 terms` has real part of
  absolute value at least `2.31`, allowing for the rounding error of `cos420`.
* `allRangeTree`: a bounded universal quantifier over a range of natural numbers, defined by
  binary splitting so that the kernel evaluates it efficiently.

## Main results

* `twenty_four_mul_normTrace_evalTerms84`: `24 * normTrace (evalTerms84 terms) = m24 terms`.
* `evalTerms84_eq_zero_iff`: `evalTerms84 terms = 0 ↔ m24 terms = 0`.
* `abs_cos420_sub_cos_le`: `cos420 k / 10000` is within `1 / 1000` of `cos (2 * π * k / 420)`.
* `house_gt_of_hasLargeConj420`: if `hasLargeConj420 terms = true` then
  `house (evalTerms420 terms) > 76 / 33`.
* `cassels_83_normTrace`: Cassels' identity for `β = γ + α ζ₅ + ᾱ ζ₅⁻¹` (Section 8.3).
* `cassels_85_lam_ne_zero`: Cassels' identity for `β = α + λ ζ₅ + θ ζ₅² + γ ζ₅³`, with
  `λ = α - ᾱ` and `θ = γ̄ + λ` (Section 8.5). The displayed formula in the paper has
  `2 * normTrace λ` where the correct expression is `normTrace λ + normTrace (θ - γ)`.
* `cassels_85_lam_zero`: Cassels' identity for `β = α ζ₅ + ᾱ ζ₅⁻¹ + γ ζ₅² + γ̄ ζ₅⁻²`
  (Section 8.6, despite the name).

## Implementation notes

The `Bool`-valued functions avoid typeclass-driven decidability and well-founded recursion, so
that `decide` can evaluate them in the kernel. The cosine table is verified against the Taylor
polynomials of `cos` of degrees `6` and `8`, using the rational enclosure
`3.141592 < π < 3.141593`.
-/

public section

open scoped BigOperators ComplexConjugate Real ArithmeticFunction.Moebius
open Complex

namespace Papers.arxiv_1004_0665

attribute [local instance] Complex.isCyclotomicExtension_cyclotomicIntermediateField

/-! ### Boolean predicates on `ℤ` and a bounded range quantifier -/

/-- `a ≥ 0` as a `Bool`, by matching on the constructor of `a : ℤ`. -/
@[expose] def intNonneg : ℤ → Bool
  | .ofNat _ => true
  | .negSucc _ => false

/-- `b ≤ a` as a `Bool`, via `intNonneg (a - b)`. -/
@[expose] def intGe (a b : ℤ) : Bool := intNonneg (a - b)

/-- `a = 0` as a `Bool`, by matching on the constructor of `a : ℤ`. -/
@[expose] def intEqZero : ℤ → Bool
  | .ofNat 0 => true
  | _ => false

lemma intGe_eq_true (a b : ℤ) : intGe a b = true ↔ b ≤ a := by
  simp only [intGe]
  cases h : a - b with
  | ofNat n =>
    have hn : (0 : ℤ) ≤ Int.ofNat n := Int.natCast_nonneg n
    simp only [intNonneg, true_iff]; linarith
  | negSucc n =>
    have hn : Int.negSucc n < 0 := Int.negSucc_lt_zero n
    simp only [intNonneg, Bool.false_eq_true, false_iff, not_le]; linarith

lemma intGe_eq_false (a b : ℤ) : intGe a b = false ↔ a < b := by
  have h := intGe_eq_true a b
  cases hg : intGe a b <;> simp_all

lemma intEqZero_eq_true (a : ℤ) : intEqZero a = true ↔ a = 0 := by
  cases a with
  | ofNat n =>
    cases n with
    | zero => exact ⟨fun _ => rfl, fun _ => rfl⟩
    | succ k =>
      refine ⟨fun h => ?_, fun h => ?_⟩
      · exact False.elim (Bool.noConfusion h)
      · exact absurd h (Int.natCast_ne_zero.mpr (Nat.succ_ne_zero k))
  | negSucc n =>
    refine ⟨fun h => ?_, fun h => ?_⟩
    · exact False.elim (Bool.noConfusion h)
    · exact absurd h (Int.negSucc_lt_zero n).ne

lemma intEqZero_eq_false (a : ℤ) : intEqZero a = false ↔ a ≠ 0 := by
  have h := intEqZero_eq_true a
  cases hz : intEqZero a <;> simp_all

/-- `allRangeTree hi p lo depth` checks `p x` for every `x` with `lo ≤ x < lo + 2 ^ depth` and
`x < hi`, by binary splitting on `depth`. -/
@[expose] def allRangeTree (hi : ℕ) (p : ℕ → Bool) (lo : ℕ) : ℕ → Bool
  | 0 => match Nat.blt lo hi with | true => p lo | false => true
  | depth + 1 =>
    match Nat.ble hi lo with
    | true => true
    | false => allRangeTree hi p lo depth && allRangeTree hi p (lo + 2 ^ depth) depth

/-- If `allRangeTree hi p lo depth = true` then `p x = true` for all `x` in the range checked. -/
lemma allRangeTree_sound {hi : ℕ} {p : ℕ → Bool} {lo depth x : ℕ}
    (h : allRangeTree hi p lo depth = true) (hlo : lo ≤ x) (hhi : x < lo + 2 ^ depth)
    (hx : x < hi) : p x = true := by
  induction depth generalizing lo with
  | zero =>
    simp only [allRangeTree] at h
    have hxeq : x = lo := by omega
    subst hxeq
    have hblt : Nat.blt x hi = true := Nat.blt_eq.mpr hx
    simpa [hblt] using h
  | succ d ih =>
    simp only [allRangeTree] at h
    have hble : Nat.ble hi lo = false := by
      cases hb : Nat.ble hi lo
      · rfl
      · exfalso; have := Nat.le_of_ble_eq_true hb; omega
    simp only [hble, Bool.and_eq_true] at h
    by_cases hmid : x < lo + 2 ^ d
    · exact ih h.left hlo hmid
    · exact ih h.right (by omega) (by rw [Nat.pow_succ] at hhi; omega)

/-- Negation modulo `84`: the representative of `-a` in `[0, 84)`. -/
@[expose] def neg84 (a : ℕ) : ℕ := (84 - a % 84) % 84

/-! ### The Ramanujan sums modulo `84` and the normalized trace evaluator `m24` -/

/-- The value `24 * μ(m) / φ(m)` with `m = 84 / gcd(2 * h, 84)`, for `0 ≤ h ≤ 21`, as a lookup
table. -/
@[expose] def r84Half (h : ℕ) : ℤ :=
  if h ≤ 10 then
    if h ≤ 5 then
      if h ≤ 2 then (if h == 0 then 24 else if h == 1 then -2 else 2)
      else (if h == 3 then 4 else if h == 4 then 2 else -2)
    else
      if h ≤ 8 then (if h == 6 then -4 else if h == 7 then 12 else 2)
      else (if h == 9 then 4 else 2)
  else
    if h ≤ 16 then
      if h ≤ 13 then (if h == 11 then -2 else if h == 12 then -4 else -2)
      else (if h == 14 then -12 else if h == 15 then 4 else 2)
    else
      if h ≤ 19 then (if h == 17 then -2 else if h == 18 then -4 else -2)
      else (if h == 20 then 2 else -24)

/-- The Ramanujan sum `∑ u : (ZMod 84)ˣ, ζ₈₄ ^ (u * d)`, which equals `24 * μ(m) / φ(m)` with
`m = 84 / gcd(d, 84)`. -/
@[expose] def r84 (d : ℕ) : ℤ :=
  let m := d % 84
  if m % 2 == 1 then 0
  else
    let h := m / 2
    r84Half (if h ≤ 21 then h else 42 - h)

/-- The signed sum `∑ s * ζ₈₄ ^ e` of 84th roots of unity over a list of `(s, e)` pairs. -/
noncomputable def evalTerms84 (terms : List (ℤ × ℕ)) : ℂ :=
  (terms.map (fun p => (p.fst : ℂ) * zeta 84 ^ p.snd)).sum

lemma evalTerms84_nil : evalTerms84 [] = 0 := by simp [evalTerms84]

lemma evalTerms84_cons (p : ℤ × ℕ) (tl : List (ℤ × ℕ)) :
    evalTerms84 (p :: tl) = (p.fst : ℂ) * zeta 84 ^ p.snd + evalTerms84 tl := by
  simp [evalTerms84]

/-- The cross terms `∑ 2 * s * s' * r84 (e - e')` of `(s, e)` against the pairs `(s', e')` of
a list, as they appear in `m24`. -/
@[expose] def m24Pairs (s : ℤ) (e : ℕ) : List (ℤ × ℕ) → ℤ
  | [] => 0
  | (s', e') :: rest =>
    2 * s * s' * r84 (e + 84 - e' % 84) + m24Pairs s e rest

/-- The integer `24 * normTrace (evalTerms84 terms)`, valid when all signs are `±1`
(see `twenty_four_mul_normTrace_evalTerms84`). -/
@[expose] def m24 : List (ℤ × ℕ) → ℤ
  | [] => 0
  | (s, e) :: rest => 24 + m24Pairs s e rest + m24 rest

/-- `24 * normTrace (ζ₈₄^a + ζ₈₄^b)`, a special case of `m24` (see `m24Two_eq_m24`). -/
@[expose] def m24Two (a b : ℕ) : ℤ :=
  48 + 2 * r84 (a + 84 - b % 84)

/-- `24 * normTrace ((ζ₈₄^a + ζ₈₄^b) - (ζ₈₄^c + ζ₈₄^d))`, a special case of `m24`
(see `m24Diff22_eq_m24`). -/
@[expose] def m24Diff22 (a b c d : ℕ) : ℤ :=
  m24Two a b + m24Two c d -
    2 * (r84 (a + 84 - c % 84) + r84 (a + 84 - d % 84) +
      r84 (b + 84 - c % 84) + r84 (b + 84 - d % 84))

private lemma card_units_zmod_84 : Fintype.card (ZMod 84)ˣ = 24 := by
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

private lemma r84_mod (d : ℕ) : r84 (d % 84) = r84 d := by
  simp [r84]

private lemma r84_eq_moebius (d : ℕ) :
    (r84 d : ℝ) = 24 * (μ (84 / Nat.gcd d 84) : ℝ) / ((84 / Nat.gcd d 84).totient : ℝ) := by
  have hgcd : Nat.gcd d 84 = Nat.gcd (d % 84) 84 := by
    rw [Nat.gcd_comm, ← Nat.gcd_rec, Nat.gcd_comm]
  rw [← r84_mod, hgcd]
  set m := d % 84
  have hm : m < 84 := Nat.mod_lt _ (by norm_num)
  have hg_cases : Nat.gcd m 84 ∈ ({1, 2, 3, 4, 6, 7, 12, 14, 21, 28, 42, 84} : Finset ℕ) := by
    have hfin : ∀ x : Fin 84,
        Nat.gcd x.val 84 ∈ ({1, 2, 3, 4, 6, 7, 12, 14, 21, 28, 42, 84} : Finset ℕ) := by decide
    exact hfin ⟨m, hm⟩
  have hr_eq : ∀ x : Fin 84,
      r84 x.val = match Nat.gcd x.val 84 with
        | 84 => 24 | 42 => -24 | 28 => -12 | 14 => 12 | 12 => -4
        | 6 => 4 | 4 => 2 | 2 => -2 | _ => 0 := by decide
  have hval := hr_eq ⟨m, hm⟩
  have hmu84 : μ 84 = 0 := by
    rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree]
    intro hsf; exact absurd (hsf 2 (by norm_num)) (by norm_num)
  have hmu28 : μ 28 = 0 := by
    rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree]
    intro hsf; exact absurd (hsf 2 (by norm_num)) (by norm_num)
  have hmu12 : μ 12 = 0 := by
    rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree]
    intro hsf; exact absurd (hsf 2 (by norm_num)) (by norm_num)
  have hmu4 : μ 4 = 0 := by
    rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree]
    intro hsf; exact absurd (hsf 2 (by norm_num)) (by norm_num)
  have hmu2 : μ 2 = -1 := ArithmeticFunction.moebius_apply_prime Nat.prime_two
  have hmu3 : μ 3 = -1 := ArithmeticFunction.moebius_apply_prime Nat.prime_three
  have hmu7 : μ 7 = -1 := ArithmeticFunction.moebius_apply_prime (by decide)
  have hmu6 : μ 6 = 1 := by
    have h := ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (m := 2) (n := 3)
      (by norm_num)
    simp only [hmu2, hmu3] at h; norm_num at h; exact h
  have hmu14 : μ 14 = 1 := by
    have h := ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (m := 2) (n := 7)
      (by norm_num)
    simp only [hmu2, hmu7] at h; norm_num at h; exact h
  have hmu21 : μ 21 = 1 := by
    have h := ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (m := 3) (n := 7)
      (by norm_num)
    simp only [hmu3, hmu7] at h; norm_num at h; exact h
  have hmu42 : μ 42 = -1 := by
    have h := ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (m := 6) (n := 7)
      (by norm_num)
    simp only [hmu6, hmu7] at h; norm_num at h; exact h
  have ht2 : Nat.totient 2 = 1 := Nat.totient_two
  have ht3 : Nat.totient 3 = 2 := Nat.totient_prime Nat.prime_three
  have ht7 : Nat.totient 7 = 6 := Nat.totient_prime (by decide)
  have ht6 : Nat.totient 6 = 2 := by
    have := Nat.totient_mul (by norm_num : Nat.Coprime 2 3); rw [ht2, ht3] at this; exact this
  have ht14 : Nat.totient 14 = 6 := by
    have := Nat.totient_mul (by norm_num : Nat.Coprime 2 7); rw [ht2, ht7] at this; exact this
  have ht21 : Nat.totient 21 = 12 := by
    have := Nat.totient_mul (by norm_num : Nat.Coprime 3 7); rw [ht3, ht7] at this; exact this
  have ht42 : Nat.totient 42 = 12 := by
    have := Nat.totient_mul (by norm_num : Nat.Coprime 6 7); rw [ht6, ht7] at this; exact this
  simp only [Finset.mem_insert, Finset.mem_singleton] at hg_cases
  rcases hg_cases with h | h | h | h | h | h | h | h | h | h | h | h <;>
    simp only [h, hval] <;>
    norm_num [hmu84, hmu42, hmu28, hmu21, hmu14, hmu12, hmu7, hmu6, hmu4, hmu3, hmu2,
      ht42, ht21, ht14, ht7, ht6, ht3, ht2]

private lemma sum_re_zeta84_eq_r84 (d : ℕ) :
    ∑ u : (ZMod 84)ˣ, (Complex.cyclotomicRingHom 84 u (zeta 84 ^ d)).re = (r84 d : ℝ) := by
  have h84 : (0 : ℕ) < 84 := by norm_num
  have hcard : (Fintype.card (ZMod 84)ˣ : ℝ) = 24 := by exact_mod_cast card_units_zmod_84
  have hmem : (1 + zeta 84 ^ d : ℂ) ∈ Complex.cyclotomicIntermediateField 84 :=
    add_mem (one_mem _) (pow_mem zeta_mem_cyclotomicIntermediateField d)
  have havg := normTrace_eq_avg_cyclotomic (n := 84) hmem
  rw [hcard] at havg
  have hnorm_sq : ∀ u : (ZMod 84)ˣ,
      ‖Complex.cyclotomicRingHom 84 u (1 + zeta 84 ^ d)‖ ^ 2 =
        2 + 2 * (Complex.cyclotomicRingHom 84 u (zeta 84 ^ d)).re := by
    intro u
    rw [map_add, map_one]
    set w := Complex.cyclotomicRingHom 84 u (zeta 84 ^ d)
    have hw_norm : ‖w‖ = 1 := by
      dsimp only [w]; rw [cyclotomicRingHom_zeta_pow]; simp [norm_zeta]
    have hw_sq : w.re ^ 2 + w.im ^ 2 = 1 := by
      have h1 : Complex.normSq w = ‖w‖ ^ 2 := Complex.normSq_eq_norm_sq w
      rw [Complex.normSq_apply, hw_norm] at h1
      nlinarith
    have h1 : ‖(1 : ℂ) + w‖ ^ 2 = Complex.normSq (1 + w) := (Complex.normSq_eq_norm_sq _).symm
    rw [h1, Complex.normSq_apply]
    simp only [add_re, one_re, add_im, one_im, zero_add]
    nlinarith
  have hsum : ∑ u : (ZMod 84)ˣ, ‖Complex.cyclotomicRingHom 84 u (1 + zeta 84 ^ d)‖ ^ 2 =
      48 + 2 * ∑ u : (ZMod 84)ˣ, (Complex.cyclotomicRingHom 84 u (zeta 84 ^ d)).re := by
    simp_rw [hnorm_sq, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.mul_sum]
    rw [hcard]; ring
  set g := Nat.gcd d 84
  set m := 84 / g
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right d h84
  have hg_dvd : g ∣ 84 := Nat.gcd_dvd_right d 84
  have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd h84 hg_dvd) hg_pos
  have hgm : m * g = 84 := by rw [mul_comm]; exact Nat.mul_div_cancel' hg_dvd
  set k := d / g
  have hdk : g * k = d := Nat.mul_div_cancel' (Nat.gcd_dvd_left d 84)
  have hk_cop : Nat.Coprime k m := Nat.coprime_div_gcd_div_gcd hg_pos
  have hz_eq : zeta 84 ^ d = zeta m ^ k := by
    have h1 := zeta_pow_eq_zeta_mul (d := m) (k := g) (a := k) hm_pos hg_pos
    rw [hgm, hdk] at h1
    exact h1.symm
  have : NeZero m := ⟨hm_pos.ne'⟩
  let u0 : (ZMod m)ˣ := ZMod.unitOfCoprime k hk_cop
  have hu_apply : Complex.cyclotomicRingHom m u0 (1 + zeta m) = 1 + zeta 84 ^ d := by
    have hval : (u0 : ZMod m).val = k % m := by
      dsimp only [u0]; rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast]
    rw [map_add, map_one, ← pow_one (zeta m), cyclotomicRingHom_zeta_pow, mul_one,
      ← zeta_pow_mod m _, hval, ← zeta_pow_mod m k, hz_eq]
  have halg_m : IsAlgebraic ℚ (1 + zeta m) :=
    (IsCyclotomicInt.one.add
      (IsCyclotomicInt.of_isRootOfUnity (isRootOfUnity_zeta hm_pos))).isAlgebraic
  have hconj : IsGaloisConjugate (1 + zeta 84 ^ d) (1 + zeta m) := by
    rw [← hu_apply]; exact (isGaloisConjugate_cyclotomicRingHom u0 halg_m).symm
  have hnt : normTrace (1 + zeta 84 ^ d) = 2 * (1 + (μ m : ℝ) / (m.totient : ℝ)) := by
    rw [normTrace_eq_of_isGaloisConjugate hconj, normTrace_one_add_zeta hm_pos]
  rw [hnt, hsum] at havg
  have hlin : ∑ u : (ZMod 84)ˣ, (Complex.cyclotomicRingHom 84 u (zeta 84 ^ d)).re =
      24 * (μ m : ℝ) / (m.totient : ℝ) := by
    have hmul : 24 * (2 * (1 + (μ m : ℝ) / (m.totient : ℝ))) =
        48 + 2 * ∑ u : (ZMod 84)ˣ, (Complex.cyclotomicRingHom 84 u (zeta 84 ^ d)).re := by
      linarith
    have hrhs : 24 * (2 * (1 + (μ m : ℝ) / (m.totient : ℝ))) =
        48 + 2 * (24 * (μ m : ℝ) / (m.totient : ℝ)) := by ring
    linarith
  rw [hlin, r84_eq_moebius]

private lemma sum_zeta84_eq_r84 (d : ℕ) :
    ∑ u : (ZMod 84)ˣ, Complex.cyclotomicRingHom 84 u (zeta 84 ^ d) = (r84 d : ℂ) := by
  have hconj : star (∑ u : (ZMod 84)ˣ, Complex.cyclotomicRingHom 84 u (zeta 84 ^ d)) =
      ∑ u : (ZMod 84)ˣ, Complex.cyclotomicRingHom 84 u (zeta 84 ^ d) := by
    rw [star_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft (-1 : (ZMod 84)ˣ)) _ _ (fun u => ?_)
    have h84 : (0 : ℕ) < 84 := by norm_num
    rw [cyclotomicRingHom_zeta_pow, cyclotomicRingHom_zeta_pow]
    have hstar : star (zeta 84 ^ ((u : ZMod 84).val * d % 84)) =
        zeta 84 ^ ((84 - ((u : ZMod 84).val * d % 84)) % 84) := by
      rw [star_pow, star_zeta]
      have h1 : (zeta 84)⁻¹ = zeta 84 ^ (83 : ℕ) := by
        apply inv_eq_of_mul_eq_one_right
        rw [← pow_succ', zeta_pow_self]
      rw [h1, ← pow_mul, zeta_pow_mod]
      congr 1
      have hlt : (u : ZMod 84).val * d % 84 < 84 := Nat.mod_lt _ h84
      omega
    rw [hstar]
    congr 1
    -- Unfold `neg84` on the LHS and rewrite the negated unit action on the RHS
    change (84 - (u : ZMod 84).val * d % 84) % 84 =
      ((((-1 : (ZMod 84)ˣ) * u : (ZMod 84)ˣ) : ZMod 84).val * d) % 84
    have hu : (((-1 : (ZMod 84)ˣ) * u : (ZMod 84)ˣ) : ZMod 84).val =
        (84 - (u : ZMod 84).val) % 84 := by
      have : (((-1 : (ZMod 84)ˣ) * u : (ZMod 84)ˣ) : ZMod 84) = -(u : ZMod 84) := by simp
      rw [this, ZMod.neg_val]
      split_ifs with h0
      · simp [h0]
      · have hlt : (u : ZMod 84).val < 84 := ZMod.val_lt _
        have hpos : 0 < (u : ZMod 84).val :=
          Nat.pos_of_ne_zero (fun hv => h0 ((ZMod.val_eq_zero _).mp hv))
        rw [Nat.mod_eq_of_lt (by omega)]
    rw [hu]
    have hlt : (u : ZMod 84).val < 84 := ZMod.val_lt _
    have hmod1 : (84 - (u : ZMod 84).val) % 84 * d % 84 =
        ((84 - (u : ZMod 84).val) * d) % 84 := by
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    rw [hmod1]
    have hadd : (84 - (u : ZMod 84).val) * d + (u : ZMod 84).val * d = 84 * d := by
      rw [← add_mul, Nat.sub_add_cancel hlt.le]
    omega
  apply Complex.ext
  · simp only [Complex.intCast_re]
    rw [← sum_re_zeta84_eq_r84 d]
    simp [Complex.re_sum]
  · simp only [Complex.intCast_im]
    have him : (∑ u : (ZMod 84)ˣ, Complex.cyclotomicRingHom 84 u (zeta 84 ^ d)).im =
        -(∑ u : (ZMod 84)ˣ, Complex.cyclotomicRingHom 84 u (zeta 84 ^ d)).im := by
      have h := congr_arg Complex.im hconj
      rw [Complex.star_def, Complex.conj_im] at h
      linarith
    linarith

/-- `evalTerms84 terms` lies in `ℚ(ζ₈₄)`. -/
lemma evalTerms84_mem (terms : List (ℤ × ℕ)) :
    evalTerms84 terms ∈ Complex.cyclotomicIntermediateField 84 := by
  induction terms with
  | nil => simp [evalTerms84]
  | cons p rest ih =>
    simp only [evalTerms84, List.map_cons, List.sum_cons]
    exact add_mem (mul_mem (intCast_mem_cyclotomic 84 p.fst)
      (pow_mem zeta_mem_cyclotomicIntermediateField _)) ih

/-- `evalTerms84 terms` is an algebraic integer. -/
lemma evalTerms84_isIntegral (terms : List (ℤ × ℕ)) :
    IsIntegral ℤ (evalTerms84 terms) := by
  induction terms with
  | nil => simp [evalTerms84, isIntegral_zero]
  | cons p rest ih =>
    simp only [evalTerms84, List.map_cons, List.sum_cons]
    exact (IsIntegral.mul (isIntegral_intCast p.fst)
      ((isRootOfUnity_zeta_pow 84 (by norm_num) p.snd).isIntegral)).add ih

private lemma m24Pairs_sound (s : ℤ) (e : ℕ) (rest : List (ℤ × ℕ)) :
    ∑ u : (ZMod 84)ˣ,
      (Complex.cyclotomicRingHom 84 u ((s : ℂ) * zeta 84 ^ e) *
        star (Complex.cyclotomicRingHom 84 u (evalTerms84 rest)) +
      star (Complex.cyclotomicRingHom 84 u ((s : ℂ) * zeta 84 ^ e)) *
        Complex.cyclotomicRingHom 84 u (evalTerms84 rest)) =
    (m24Pairs s e rest : ℂ) := by
  induction rest with
  | nil => simp [evalTerms84, m24Pairs]
  | cons p tl ih =>
    rcases p with ⟨ps, pe⟩
    simp only [evalTerms84_cons, m24Pairs, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
    have hsplit : ∀ u : (ZMod 84)ˣ,
        Complex.cyclotomicRingHom 84 u ((s : ℂ) * zeta 84 ^ e) *
          star (Complex.cyclotomicRingHom 84 u ((ps : ℂ) * zeta 84 ^ pe + evalTerms84 tl)) +
        star (Complex.cyclotomicRingHom 84 u ((s : ℂ) * zeta 84 ^ e)) *
          Complex.cyclotomicRingHom 84 u ((ps : ℂ) * zeta 84 ^ pe + evalTerms84 tl) =
        (Complex.cyclotomicRingHom 84 u ((s : ℂ) * zeta 84 ^ e) *
          star (Complex.cyclotomicRingHom 84 u ((ps : ℂ) * zeta 84 ^ pe)) +
        star (Complex.cyclotomicRingHom 84 u ((s : ℂ) * zeta 84 ^ e)) *
          Complex.cyclotomicRingHom 84 u ((ps : ℂ) * zeta 84 ^ pe)) +
        (Complex.cyclotomicRingHom 84 u ((s : ℂ) * zeta 84 ^ e) *
          star (Complex.cyclotomicRingHom 84 u (evalTerms84 tl)) +
        star (Complex.cyclotomicRingHom 84 u ((s : ℂ) * zeta 84 ^ e)) *
          Complex.cyclotomicRingHom 84 u (evalTerms84 tl)) := by
      intro u; simp only [map_add, star_add]; ring
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, ih, add_left_inj]
    have hpair : ∀ u : (ZMod 84)ˣ,
        Complex.cyclotomicRingHom 84 u ((s : ℂ) * zeta 84 ^ e) *
          star (Complex.cyclotomicRingHom 84 u ((ps : ℂ) * zeta 84 ^ pe)) =
        (s : ℂ) * (ps : ℂ) * Complex.cyclotomicRingHom 84 u (zeta 84 ^ (e + 84 - pe % 84)) := by
      intro u
      simp only [map_mul, map_intCast, star_mul', star_intCast]
      have hz : Complex.cyclotomicRingHom 84 u (zeta 84 ^ e) *
          star (Complex.cyclotomicRingHom 84 u (zeta 84 ^ pe)) =
          Complex.cyclotomicRingHom 84 u (zeta 84 ^ (e + 84 - pe % 84)) := by
        rw [cyclotomicRingHom_zeta_pow, cyclotomicRingHom_zeta_pow, cyclotomicRingHom_zeta_pow]
        have hst : star (zeta 84 ^ ((u : ZMod 84).val * pe % 84)) =
            zeta 84 ^ (84 - ((u : ZMod 84).val * pe % 84)) := by
          rw [star_pow, star_zeta]
          have h1 : (zeta 84)⁻¹ ^ ((u : ZMod 84).val * pe % 84) *
              zeta 84 ^ ((u : ZMod 84).val * pe % 84) = 1 := by
            rw [← mul_pow, inv_mul_cancel₀ (zeta_ne_zero 84), one_pow]
          have h2 : zeta 84 ^ (84 - ((u : ZMod 84).val * pe % 84)) *
              zeta 84 ^ ((u : ZMod 84).val * pe % 84) = 1 := by
            rw [← pow_add, Nat.sub_add_cancel (Nat.mod_lt _ (by norm_num)).le, zeta_pow_self]
          exact mul_right_cancel₀ (pow_ne_zero _ (zeta_ne_zero 84)) (h1.trans h2.symm)
        rw [hst, ← pow_add, zeta_pow_mod]
        refine congrArg (zeta 84 ^ ·) ?_
        set uv := (u : ZMod 84).val
        have hp_lt : pe % 84 < 84 := Nat.mod_lt _ (by norm_num)
        have hadd : uv * (e + 84 - pe % 84) + uv * (pe % 84) = uv * e + uv * 84 := by
          rw [← mul_add, Nat.sub_add_cancel (by omega : pe % 84 ≤ e + 84), mul_add]
        have hmod_p : uv * (pe % 84) % 84 = uv * pe % 84 := by
          rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
        omega
      linear_combination (s : ℂ) * (ps : ℂ) * hz
    have hpair2 : ∀ u : (ZMod 84)ˣ,
        star (Complex.cyclotomicRingHom 84 u ((s : ℂ) * zeta 84 ^ e)) *
          Complex.cyclotomicRingHom 84 u ((ps : ℂ) * zeta 84 ^ pe) =
        star (Complex.cyclotomicRingHom 84 u ((s : ℂ) * zeta 84 ^ e) *
          star (Complex.cyclotomicRingHom 84 u ((ps : ℂ) * zeta 84 ^ pe))) := by
      intro u; simp [mul_comm]
    simp_rw [hpair2, hpair]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← star_sum, ← Finset.mul_sum,
      sum_zeta84_eq_r84]
    simp only [star_mul', star_intCast]
    ring

/-- Soundness of `m24`: if all signs in `terms` are `±1`, then
`24 * normTrace (evalTerms84 terms) = m24 terms`. -/
theorem twenty_four_mul_normTrace_evalTerms84 (terms : List (ℤ × ℕ))
    (hs : ∀ p ∈ terms, p.fst = 1 ∨ p.fst = -1) :
    24 * normTrace (evalTerms84 terms) = (m24 terms : ℝ) := by
  have hmem := evalTerms84_mem terms
  have havg := normTrace_eq_avg_cyclotomic (n := 84) hmem
  have hcard : (Fintype.card (ZMod 84)ˣ : ℝ) = 24 := by exact_mod_cast card_units_zmod_84
  rw [hcard] at havg
  have hgoal : (∑ u : (ZMod 84)ˣ,
      ((‖Complex.cyclotomicRingHom 84 u (evalTerms84 terms)‖ ^ 2 : ℝ) : ℂ)) = (m24 terms : ℂ) := by
    clear hmem havg
    have hnsq : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
      intro z; rw [← Complex.normSq_eq_norm_sq, Complex.star_def, Complex.mul_conj]
    simp_rw [hnsq]
    induction terms with
    | nil => simp [evalTerms84, m24]
    | cons p rest ih =>
      rcases p with ⟨ps, pe⟩
      have hp : ps = 1 ∨ ps = -1 := hs (ps, pe) (by simp)
      have hrest : ∀ q ∈ rest, q.fst = 1 ∨ q.fst = -1 := fun q hq => hs q (by simp [hq])
      simp only [evalTerms84_cons, m24, Int.cast_add, Int.cast_ofNat]
      have hexp : ∀ u : (ZMod 84)ˣ,
          Complex.cyclotomicRingHom 84 u ((ps : ℂ) * zeta 84 ^ pe + evalTerms84 rest) *
            star (Complex.cyclotomicRingHom 84 u ((ps : ℂ) * zeta 84 ^ pe + evalTerms84 rest)) =
          1 +
          (Complex.cyclotomicRingHom 84 u ((ps : ℂ) * zeta 84 ^ pe) *
            star (Complex.cyclotomicRingHom 84 u (evalTerms84 rest)) +
          star (Complex.cyclotomicRingHom 84 u ((ps : ℂ) * zeta 84 ^ pe)) *
            Complex.cyclotomicRingHom 84 u (evalTerms84 rest)) +
          Complex.cyclotomicRingHom 84 u (evalTerms84 rest) *
            star (Complex.cyclotomicRingHom 84 u (evalTerms84 rest)) := by
        intro u
        have h1 : Complex.cyclotomicRingHom 84 u ((ps : ℂ) * zeta 84 ^ pe) *
            star (Complex.cyclotomicRingHom 84 u ((ps : ℂ) * zeta 84 ^ pe)) = 1 := by
          rw [← hnsq]
          simp only [map_mul, map_intCast, cyclotomicRingHom_zeta_pow, norm_mul, norm_pow,
            norm_zeta, one_pow, mul_one]
          rcases hp with h | h <;> simp [h]
        simp only [map_add, star_add]
        linear_combination h1
      simp_rw [hexp]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, mul_one, m24Pairs_sound ps pe rest, ih hrest]
      have h24 : (Fintype.card (ZMod 84)ˣ : ℂ) = 24 := by exact_mod_cast card_units_zmod_84
      rw [h24]
  have hre := congr_arg Complex.re hgoal
  simp only [Complex.re_sum, Complex.ofReal_re, Complex.intCast_re] at hre
  rw [havg, mul_div_cancel₀ _ (by norm_num : (24 : ℝ) ≠ 0), hre]

/-- A signed sum of 84th roots of unity with signs `±1` vanishes if and only if `m24` of its
list of terms is zero. -/
theorem evalTerms84_eq_zero_iff (terms : List (ℤ × ℕ))
    (hs : ∀ p ∈ terms, p.fst = 1 ∨ p.fst = -1) :
    evalTerms84 terms = 0 ↔ m24 terms = 0 := by
  have hnt := twenty_four_mul_normTrace_evalTerms84 terms hs
  rw [← normTrace_eq_zero_iff (evalTerms84_isIntegral terms)]
  constructor
  · intro h
    have : (m24 terms : ℝ) = 0 := by linarith
    exact_mod_cast this
  · intro h
    rw [h, Int.cast_zero] at hnt
    linarith

lemma m24Two_eq_m24 (a b : ℕ) : m24Two a b = m24 [(1, a), (1, b)] := by
  simp only [m24Two, m24, m24Pairs]; ring

lemma m24Diff22_eq_m24 (a b c d : ℕ) :
    m24Diff22 a b c d = m24 [(1, a), (1, b), (-1, c), (-1, d)] := by
  simp only [m24Diff22, m24Two, m24, m24Pairs]; ring

/-- The shifted Ramanujan sum `r84 d + 24`, a natural number in `[0, 48]`, computed from the
residues of `d` modulo `4`, `3` and `7` (see `r84Nat_eq`). -/
@[expose] def r84Nat (d : ℕ) : ℕ :=
  match d % 4 with
  | 0 =>
    match d % 3 with
    | 0 => match d % 7 with | 0 => 48 | _ => 20
    | _ => match d % 7 with | 0 => 12 | _ => 26
  | 2 =>
    match d % 3 with
    | 0 => match d % 7 with | 0 => 0 | _ => 28
    | _ => match d % 7 with | 0 => 36 | _ => 22
  | _ => 24

/-- `24 * normTrace (ζ₈₄^a + ζ₈₄^b)` as a natural number, for `b < 84`
(see `m24TwoNat_eq`). -/
@[expose] def m24TwoNat (a b : ℕ) : ℕ :=
  2 * r84Nat (a + 84 - b)

/-- `24 * normTrace (ζ₈₄^a + ζ₈₄^b + ζ₈₄^c)` as a natural number, for `b, c < 84`
(see `m24ThreeNat_eq`). -/
@[expose] def m24ThreeNat (a b c : ℕ) : ℕ :=
  2 * (r84Nat (a + 84 - b) + r84Nat (a + 84 - c) + r84Nat (b + 84 - c)) - 72

/-- `24 * normTrace ((ζ₈₄^a + ζ₈₄^b) - (ζ₈₄^c + ζ₈₄^d))` as a natural number, for
`b, c, d < 84` (see `m24Diff22Nat_eq`). -/
@[expose] def m24Diff22Nat (a b c d : ℕ) : ℕ :=
  192 + 2 * (r84Nat (a + 84 - b) + r84Nat (c + 84 - d)) -
    2 * (r84Nat (a + 84 - c) + r84Nat (a + 84 - d) +
      r84Nat (b + 84 - c) + r84Nat (b + 84 - d))

private lemma r84Nat_mod (d : ℕ) : r84Nat (d % 84) = r84Nat d := by
  have h4 : d % 84 % 4 = d % 4 := by omega
  have h3 : d % 84 % 3 = d % 3 := by omega
  have h7 : d % 84 % 7 = d % 7 := by omega
  simp only [r84Nat, h4, h3, h7]

lemma r84Nat_eq (d : ℕ) : (r84Nat d : ℤ) = r84 d + 24 := by
  rw [← r84Nat_mod, ← r84_mod]
  have hfin : ∀ x : Fin 84, (r84Nat x.val : ℤ) = r84 x.val + 24 := by decide
  exact hfin ⟨d % 84, Nat.mod_lt _ (by norm_num)⟩

/-- `m24 terms` is nonnegative when all signs are `±1`. -/
lemma m24_nonneg (terms : List (ℤ × ℕ)) (hs : ∀ p ∈ terms, p.fst = 1 ∨ p.fst = -1) :
    0 ≤ m24 terms := by
  have hnt := twenty_four_mul_normTrace_evalTerms84 terms hs
  have h0 : (0 : ℝ) ≤ (m24 terms : ℝ) := by
    rw [← hnt]; linarith [normTrace_nonneg (evalTerms84 terms)]
  exact_mod_cast h0

lemma m24TwoNat_eq (a b : ℕ) (hb : b < 84) :
    (m24TwoNat a b : ℤ) = m24 [(1, a), (1, b)] := by
  rw [← m24Two_eq_m24, m24Two, m24TwoNat, Nat.mod_eq_of_lt hb]
  push_cast; rw [r84Nat_eq]; ring

lemma m24ThreeNat_eq (a b c : ℕ) (hb : b < 84) (hc : c < 84) :
    (m24ThreeNat a b c : ℤ) = m24 [(1, a), (1, b), (1, c)] := by
  have h0 := m24_nonneg [(1, a), (1, b), (1, c)] (by simp)
  have hm : m24 [(1, a), (1, b), (1, c)] =
      72 + 2 * (r84 (a + 84 - b) + r84 (a + 84 - c) + r84 (b + 84 - c)) := by
    simp only [m24, m24Pairs, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hc]; ring
  have hle : 72 ≤ 2 * (r84Nat (a + 84 - b) + r84Nat (a + 84 - c) + r84Nat (b + 84 - c)) := by
    have hz : (72 : ℤ) ≤
        ((2 * (r84Nat (a + 84 - b) + r84Nat (a + 84 - c) + r84Nat (b + 84 - c)) : ℕ) : ℤ) := by
      push_cast; rw [r84Nat_eq, r84Nat_eq, r84Nat_eq]; linarith
    exact_mod_cast hz
  rw [m24ThreeNat, Nat.cast_sub hle, hm]
  push_cast; rw [r84Nat_eq, r84Nat_eq, r84Nat_eq]; ring

lemma m24Diff22Nat_eq (a b c d : ℕ) (hb : b < 84) (hc : c < 84) (hd : d < 84) :
    (m24Diff22Nat a b c d : ℤ) = m24 [(1, a), (1, b), (-1, c), (-1, d)] := by
  have h0 := m24_nonneg [(1, a), (1, b), (-1, c), (-1, d)] (by simp)
  have hm : m24 [(1, a), (1, b), (-1, c), (-1, d)] =
      96 + 2 * (r84 (a + 84 - b) + r84 (c + 84 - d) -
        r84 (a + 84 - c) - r84 (a + 84 - d) - r84 (b + 84 - c) - r84 (b + 84 - d)) := by
    rw [← m24Diff22_eq_m24, m24Diff22, m24Two, m24Two,
      Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hd]
    ring
  have hle : 2 * (r84Nat (a + 84 - c) + r84Nat (a + 84 - d) +
      r84Nat (b + 84 - c) + r84Nat (b + 84 - d)) ≤
      192 + 2 * (r84Nat (a + 84 - b) + r84Nat (c + 84 - d)) := by
    have hz : ((2 * (r84Nat (a + 84 - c) + r84Nat (a + 84 - d) +
        r84Nat (b + 84 - c) + r84Nat (b + 84 - d)) : ℕ) : ℤ) ≤
        ((192 + 2 * (r84Nat (a + 84 - b) + r84Nat (c + 84 - d)) : ℕ) : ℤ) := by
      push_cast; rw [r84Nat_eq, r84Nat_eq, r84Nat_eq, r84Nat_eq, r84Nat_eq, r84Nat_eq]; linarith
    exact_mod_cast hz
  rw [m24Diff22Nat, Nat.cast_sub hle, hm]
  push_cast; rw [r84Nat_eq, r84Nat_eq, r84Nat_eq, r84Nat_eq, r84Nat_eq, r84Nat_eq]; ring

/-! ### The integer cosine table `cos420` and its error bound -/

/-- `10000 * cos (π * m / 210)` rounded to an integer, for `0 ≤ m ≤ 105`, as a lookup table
arranged as a binary search tree. -/
@[expose] def cos420Q1 (m : ℕ) : ℤ :=
  if m ≤ 52 then
    if m ≤ 26 then
      if m ≤ 13 then
        if m ≤ 6 then
          if m ≤ 3 then
            if m ≤ 1 then (if m == 0 then 10000 else 9999)
            else (if m == 2 then 9996 else 9990)
          else
            if m == 4 then 9982 else if m == 5 then 9972 else 9960
        else
          if m ≤ 10 then
            if m ≤ 8 then (if m == 7 then 9945 else 9928)
            else (if m == 9 then 9909 else 9888)
          else
            if m == 11 then 9865 else if m == 12 then 9839 else 9811
      else
        if m ≤ 20 then
          if m ≤ 17 then
            if m ≤ 15 then (if m == 14 then 9781 else 9749)
            else (if m == 16 then 9715 else 9678)
          else
            if m == 18 then 9640 else if m == 19 then 9599 else 9556
        else
          if m ≤ 23 then
            if m == 21 then 9511 else if m == 22 then 9463 else 9414
          else
            if m == 24 then 9362 else if m == 25 then 9309 else 9253
    else
      if m ≤ 39 then
        if m ≤ 33 then
          if m ≤ 30 then
            if m ≤ 28 then (if m == 27 then 9195 else 9135)
            else (if m == 29 then 9074 else 9010)
          else
            if m == 31 then 8944 else if m == 32 then 8876 else 8806
        else
          if m ≤ 36 then
            if m == 34 then 8734 else if m == 35 then 8660 else 8584
          else
            if m == 37 then 8507 else if m == 38 then 8427 else 8346
      else
        if m ≤ 46 then
          if m ≤ 43 then
            if m ≤ 41 then (if m == 40 then 8262 else 8177)
            else (if m == 42 then 8090 else 8001)
          else
            if m == 44 then 7911 else if m == 45 then 7818 else 7724
        else
          if m ≤ 49 then
            if m == 47 then 7628 else if m == 48 then 7531 else 7431
          else
            if m == 50 then 7331 else if m == 51 then 7228 else 7124
  else
    if m ≤ 79 then
      if m ≤ 66 then
        if m ≤ 59 then
          if m ≤ 56 then
            if m ≤ 54 then (if m == 53 then 7018 else 6911)
            else (if m == 55 then 6802 else 6691)
          else
            if m == 57 then 6579 else if m == 58 then 6466 else 6351
        else
          if m ≤ 63 then
            if m ≤ 61 then (if m == 60 then 6235 else 6117)
            else (if m == 62 then 5998 else 5878)
          else
            if m == 64 then 5756 else if m == 65 then 5633 else 5509
      else
        if m ≤ 73 then
          if m ≤ 70 then
            if m ≤ 68 then (if m == 67 then 5384 else 5257)
            else (if m == 69 then 5129 else 5000)
          else
            if m == 71 then 4870 else if m == 72 then 4739 else 4606
        else
          if m ≤ 76 then
            if m == 74 then 4473 else if m == 75 then 4339 else 4204
          else
            if m == 77 then 4067 else if m == 78 then 3930 else 3792
    else
      if m ≤ 92 then
        if m ≤ 86 then
          if m ≤ 83 then
            if m ≤ 81 then (if m == 80 then 3653 else 3514)
            else (if m == 82 then 3373 else 3232)
          else
            if m == 84 then 3090 else if m == 85 then 2948 else 2804
        else
          if m ≤ 89 then
            if m == 87 then 2660 else if m == 88 then 2516 else 2371
          else
            if m == 90 then 2225 else if m == 91 then 2079 else 1933
      else
        if m ≤ 99 then
          if m ≤ 96 then
            if m ≤ 94 then (if m == 93 then 1786 else 1638)
            else (if m == 95 then 1490 else 1342)
          else
            if m == 97 then 1194 else if m == 98 then 1045 else 896
        else
          if m ≤ 102 then
            if m == 100 then 747 else if m == 101 then 598 else 449
          else
            if m == 103 then 299 else if m == 104 then 150 else 0

/-- `10000 * cos (2 * π * k / 420)` rounded to an integer, for any `k : ℕ`, reduced to
`cos420Q1` by the symmetries of the cosine. -/
@[expose] def cos420 (k : ℕ) : ℤ :=
  let r := k % 420
  let s := if r ≤ 210 then r else 420 - r
  if s ≤ 105 then cos420Q1 s else -cos420Q1 (210 - s)

private lemma nonneg_of_deriv_nonneg_zero {f f' : ℝ → ℝ} (h0 : 0 ≤ f 0)
    (hd : ∀ x, HasDerivAt f (f' x) x) (hpos : ∀ x, 0 ≤ x → 0 ≤ f' x) :
    ∀ x, 0 ≤ x → 0 ≤ f x := by
  intro x hx
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun y _ => (hd y).differentiableAt.continuousAt.continuousWithinAt)
      (fun y _ => (hd y).differentiableAt.differentiableWithinAt)
      (fun y hy => by rw [(hd y).deriv]; exact hpos y (le_of_lt (by simpa using hy)))
  exact h0.trans (hmono (Set.mem_Ici.mpr le_rfl) hx hx)

private lemma hasDerivAt_pow_div (n : ℕ) (c : ℝ) (u : ℝ) :
    HasDerivAt (fun x : ℝ => x ^ (n + 1) / c) (((n + 1 : ℕ) : ℝ) * u ^ n / c) u := by
  simpa [Nat.add_sub_cancel] using (hasDerivAt_pow (n + 1) u).div_const c

private lemma cos_taylor_bounds {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ Real.cos x ∧
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 := by
  have h1 : ∀ t, 0 ≤ t → Real.sin t ≤ t := fun t ht => by
    have := nonneg_of_deriv_nonneg_zero (f := fun u => u - Real.sin u)
      (f' := fun u => 1 - Real.cos u) (by norm_num)
      (fun u => (hasDerivAt_id u).sub (Real.hasDerivAt_sin u))
      (fun u _ => by linarith [Real.cos_le_one u]) t ht
    linarith
  have h2 : ∀ t, 0 ≤ t → 1 - t ^ 2 / 2 ≤ Real.cos t := fun t ht => by
    have := nonneg_of_deriv_nonneg_zero (f := fun u => Real.cos u - (1 - u ^ 2 / 2))
      (f' := fun u => u - Real.sin u) (by norm_num)
      (fun u => by
        have hd := (Real.hasDerivAt_cos u).sub
          ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_pow_div 1 2 u))
        convert hd using 1; norm_num; ring)
      (fun u hu => by linarith [h1 u hu]) t ht
    linarith
  have h3 : ∀ t, 0 ≤ t → t - t ^ 3 / 6 ≤ Real.sin t := fun t ht => by
    have := nonneg_of_deriv_nonneg_zero (f := fun u => Real.sin u - (u - u ^ 3 / 6))
      (f' := fun u => Real.cos u - (1 - u ^ 2 / 2)) (by norm_num)
      (fun u => by
        have hd := (Real.hasDerivAt_sin u).sub
          ((hasDerivAt_id' u).sub (hasDerivAt_pow_div 2 6 u))
        convert hd using 1; norm_num; ring)
      (fun u hu => by linarith [h2 u hu]) t ht
    linarith
  have h4 : ∀ t, 0 ≤ t → Real.cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 := fun t ht => by
    have := nonneg_of_deriv_nonneg_zero (f := fun u => (1 - u ^ 2 / 2 + u ^ 4 / 24) - Real.cos u)
      (f' := fun u => Real.sin u - (u - u ^ 3 / 6)) (by norm_num)
      (fun u => by
        have hd := (((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_pow_div 1 2 u)).add
          (hasDerivAt_pow_div 3 24 u)).sub (Real.hasDerivAt_cos u)
        convert hd using 1; norm_num; ring)
      (fun u hu => by linarith [h3 u hu]) t ht
    linarith
  have h5 : ∀ t, 0 ≤ t → Real.sin t ≤ t - t ^ 3 / 6 + t ^ 5 / 120 := fun t ht => by
    have := nonneg_of_deriv_nonneg_zero (f := fun u => (u - u ^ 3 / 6 + u ^ 5 / 120) - Real.sin u)
      (f' := fun u => (1 - u ^ 2 / 2 + u ^ 4 / 24) - Real.cos u) (by norm_num)
      (fun u => by
        have hd := (((hasDerivAt_id' u).sub (hasDerivAt_pow_div 2 6 u)).add
          (hasDerivAt_pow_div 4 120 u)).sub (Real.hasDerivAt_sin u)
        convert hd using 1; norm_num; ring)
      (fun u hu => by linarith [h4 u hu]) t ht
    linarith
  have h6 : ∀ t, 0 ≤ t → 1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 ≤ Real.cos t := fun t ht => by
    have := nonneg_of_deriv_nonneg_zero
      (f := fun u => Real.cos u - (1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720))
      (f' := fun u => (u - u ^ 3 / 6 + u ^ 5 / 120) - Real.sin u) (by norm_num)
      (fun u => by
        have hd := (Real.hasDerivAt_cos u).sub
          ((((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_pow_div 1 2 u)).add
            (hasDerivAt_pow_div 3 24 u)).sub (hasDerivAt_pow_div 5 720 u))
        convert hd using 1; norm_num; ring)
      (fun u hu => by linarith [h5 u hu]) t ht
    linarith
  have h7 : ∀ t, 0 ≤ t → t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 ≤ Real.sin t := fun t ht => by
    have := nonneg_of_deriv_nonneg_zero
      (f := fun u => Real.sin u - (u - u ^ 3 / 6 + u ^ 5 / 120 - u ^ 7 / 5040))
      (f' := fun u => Real.cos u - (1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720)) (by norm_num)
      (fun u => by
        have hd := (Real.hasDerivAt_sin u).sub
          ((((hasDerivAt_id' u).sub (hasDerivAt_pow_div 2 6 u)).add
            (hasDerivAt_pow_div 4 120 u)).sub (hasDerivAt_pow_div 6 5040 u))
        convert hd using 1; norm_num; ring)
      (fun u hu => by linarith [h6 u hu]) t ht
    linarith
  have h8 : ∀ t, 0 ≤ t → Real.cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 :=
    fun t ht => by
      have := nonneg_of_deriv_nonneg_zero
        (f := fun u => (1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720 + u ^ 8 / 40320) - Real.cos u)
        (f' := fun u => Real.sin u - (u - u ^ 3 / 6 + u ^ 5 / 120 - u ^ 7 / 5040)) (by norm_num)
        (fun u => by
          have hd := (((((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_pow_div 1 2 u)).add
            (hasDerivAt_pow_div 3 24 u)).sub (hasDerivAt_pow_div 5 720 u)).add
            (hasDerivAt_pow_div 7 40320 u)).sub (Real.hasDerivAt_cos u)
          convert hd using 1; norm_num; ring)
        (fun u hu => by linarith [h7 u hu]) t ht
      linarith
  exact ⟨h6 x hx, h8 x hx⟩

private def p6Num (m : ℕ) : ℤ :=
  let D : ℤ := 4746
  let q : ℤ := 71 * (m : ℤ)
  40320 * D ^ 8 - 20160 * q ^ 2 * D ^ 6 + 1680 * q ^ 4 * D ^ 4 - 56 * q ^ 6 * D ^ 2

private def p8Num (m : ℕ) : ℤ :=
  p6Num m + (71 * (m : ℤ)) ^ 8

private def cos420Q1TaylorCheck (m : ℕ) : Bool :=
  let lhs : ℤ := 10 * cos420Q1 m * 40320 * (4746 : ℤ) ^ 8
  let tol : ℤ := 95 * 40320 * (4746 : ℤ) ^ 8
  intGe tol (lhs - 100000 * p6Num m) && intGe tol (100000 * p6Num m - lhs) &&
  intGe tol (lhs - 100000 * p8Num m) && intGe tol (100000 * p8Num m - lhs)

private lemma cos420Q1TaylorCheck_all :
    allRangeTree 106 cos420Q1TaylorCheck 0 7 = true := by decide

private lemma abs_cos420Q1_sub_cos_le {m : ℕ} (hm : m ≤ 105) :
    |(cos420Q1 m : ℝ) / 10000 - Real.cos (Real.pi * (m : ℝ) / 210)| ≤ 1 / 1000 := by
  have hchk := allRangeTree_sound cos420Q1TaylorCheck_all (Nat.zero_le m) (by omega) (by omega)
  simp only [cos420Q1TaylorCheck, Bool.and_eq_true, intGe_eq_true] at hchk
  set D : ℝ := 4746
  set q : ℝ := 71 * (m : ℝ)
  set x : ℝ := q / D
  have hDpos : (0 : ℝ) < D := by norm_num [D]
  have hx0 : 0 ≤ x := by positivity
  have htay := cos_taylor_bounds hx0
  set P6 : ℝ := 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720
  set P8 : ℝ := P6 + x ^ 8 / 40320
  have hden : (0 : ℝ) < 100000 * (40320 * D ^ 8) := by positivity
  have hP6_eq : 100000 * (40320 * D ^ 8 * P6) = ((100000 * p6Num m : ℤ) : ℝ) := by
    simp only [p6Num, P6, x, q, D]; push_cast; field_simp; ring
  have hP8_eq : 100000 * (40320 * D ^ 8 * P8) = ((100000 * p8Num m : ℤ) : ℝ) := by
    simp only [p8Num, p6Num, P8, P6, x, q, D]; push_cast; field_simp; ring
  have h1a : ((10 * cos420Q1 m * 40320 * (4746 : ℤ) ^ 8 - 100000 * p6Num m : ℤ) : ℝ) ≤
      ((95 * 40320 * (4746 : ℤ) ^ 8 : ℤ) : ℝ) := by exact_mod_cast hchk.left.left.left
  have h1b : ((100000 * p6Num m - 10 * cos420Q1 m * 40320 * (4746 : ℤ) ^ 8 : ℤ) : ℝ) ≤
      ((95 * 40320 * (4746 : ℤ) ^ 8 : ℤ) : ℝ) := by exact_mod_cast hchk.left.left.right
  have h2a : ((10 * cos420Q1 m * 40320 * (4746 : ℤ) ^ 8 - 100000 * p8Num m : ℤ) : ℝ) ≤
      ((95 * 40320 * (4746 : ℤ) ^ 8 : ℤ) : ℝ) := by exact_mod_cast hchk.left.right
  have h2b : ((100000 * p8Num m - 10 * cos420Q1 m * 40320 * (4746 : ℤ) ^ 8 : ℤ) : ℝ) ≤
      ((95 * 40320 * (4746 : ℤ) ^ 8 : ℤ) : ℝ) := by exact_mod_cast hchk.right
  have htol : ((95 * 40320 * (4746 : ℤ) ^ 8 : ℤ) : ℝ) =
      100000 * (40320 * D ^ 8) * (95 / 100000) := by push_cast; simp only [D]; ring
  have hchk1 : |(cos420Q1 m : ℝ) / 10000 - P6| ≤ 95 / 100000 := by
    rw [abs_le]
    have hrew1 : ((10 * cos420Q1 m * 40320 * (4746 : ℤ) ^ 8 - 100000 * p6Num m : ℤ) : ℝ) =
        100000 * (40320 * D ^ 8) * ((cos420Q1 m : ℝ) / 10000 - P6) := by
      rw [Int.cast_sub, ← hP6_eq]; push_cast; simp only [D]; ring
    have hrew2 : ((100000 * p6Num m - 10 * cos420Q1 m * 40320 * (4746 : ℤ) ^ 8 : ℤ) : ℝ) =
        100000 * (40320 * D ^ 8) * (P6 - (cos420Q1 m : ℝ) / 10000) := by
      rw [Int.cast_sub, ← hP6_eq]; push_cast; simp only [D]; ring
    rw [hrew1, htol] at h1a; rw [hrew2, htol] at h1b
    have ha := le_of_mul_le_mul_left h1a hden
    have hb := le_of_mul_le_mul_left h1b hden
    constructor <;> linarith
  have hchk2 : |(cos420Q1 m : ℝ) / 10000 - P8| ≤ 95 / 100000 := by
    rw [abs_le]
    have hrew1 : ((10 * cos420Q1 m * 40320 * (4746 : ℤ) ^ 8 - 100000 * p8Num m : ℤ) : ℝ) =
        100000 * (40320 * D ^ 8) * ((cos420Q1 m : ℝ) / 10000 - P8) := by
      rw [Int.cast_sub, ← hP8_eq]; push_cast; simp only [D]; ring
    have hrew2 : ((100000 * p8Num m - 10 * cos420Q1 m * 40320 * (4746 : ℤ) ^ 8 : ℤ) : ℝ) =
        100000 * (40320 * D ^ 8) * (P8 - (cos420Q1 m : ℝ) / 10000) := by
      rw [Int.cast_sub, ← hP8_eq]; push_cast; simp only [D]; ring
    rw [hrew1, htol] at h2a; rw [hrew2, htol] at h2b
    have ha := le_of_mul_le_mul_left h2a hden
    have hb := le_of_mul_le_mul_left h2b hden
    constructor <;> linarith
  have hcos_x : |(cos420Q1 m : ℝ) / 10000 - Real.cos x| ≤ 95 / 100000 := by
    rw [abs_le] at hchk1 hchk2 ⊢
    constructor <;> linarith [htay.left, htay.right]
  have hpi : |Real.pi - 355 / 113| ≤ 1 / 100000 := by
    rw [abs_le]; constructor <;> linarith [Real.pi_gt_d6, Real.pi_lt_d6]
  have hlip : |Real.cos x - Real.cos (Real.pi * (m : ℝ) / 210)| ≤ 5 / 100000 := by
    have h1 := Real.abs_cos_sub_cos_le x (Real.pi * (m : ℝ) / 210)
    have hdiff : x - Real.pi * (m : ℝ) / 210 = -((Real.pi - 355 / 113) * ((m : ℝ) / 210)) := by
      simp only [x, q, D]; ring
    rw [hdiff, abs_neg, abs_mul] at h1
    have hm_le : |(m : ℝ) / 210| ≤ 1 / 2 := by
      rw [abs_of_nonneg (by positivity)]
      have hm' : (m : ℝ) ≤ 105 := by exact_mod_cast hm
      linarith
    have hmul : |Real.pi - 355 / 113| * |(m : ℝ) / 210| ≤ (1 / 100000) * (1 / 2) :=
      mul_le_mul hpi hm_le (abs_nonneg _) (by norm_num)
    linarith
  have htri := abs_add_le ((cos420Q1 m : ℝ) / 10000 - Real.cos x)
    (Real.cos x - Real.cos (Real.pi * (m : ℝ) / 210))
  have hsub : ((cos420Q1 m : ℝ) / 10000 - Real.cos x) +
      (Real.cos x - Real.cos (Real.pi * (m : ℝ) / 210)) =
      (cos420Q1 m : ℝ) / 10000 - Real.cos (Real.pi * (m : ℝ) / 210) := by ring
  rw [hsub] at htri
  linarith

/-- Error bound for `cos420`: `|cos420 k / 10000 - cos (2 * π * k / 420)| ≤ 1 / 1000` for
every `k : ℕ`. -/
theorem abs_cos420_sub_cos_le (k : ℕ) :
    |(cos420 k : ℝ) / 10000 - Real.cos (2 * Real.pi * (k : ℝ) / 420)| ≤ 1 / 1000 := by
  set r := k % 420
  have hr_lt : r < 420 := Nat.mod_lt k (by norm_num)
  have hcos_mod : Real.cos (2 * Real.pi * (k : ℝ) / 420) =
      Real.cos (2 * Real.pi * (r : ℝ) / 420) := by
    have hk : (k : ℝ) = (k / 420 : ℕ) * 420 + (r : ℝ) := by
      have hdiv : 420 * (k / 420) + r = k := Nat.div_add_mod k 420
      have hcast : ((420 * (k / 420) + r : ℕ) : ℝ) = (k : ℝ) := by exact_mod_cast hdiv
      push_cast at hcast; linarith
    have harg : 2 * Real.pi * (k : ℝ) / 420 =
        2 * Real.pi * (r : ℝ) / 420 + (k / 420 : ℕ) * (2 * Real.pi) := by
      rw [hk]; ring
    rw [harg, Real.cos_add_nat_mul_two_pi]
  rw [hcos_mod]
  simp only [cos420]
  -- Zeta-reduce let-bindings inside `cos420` after unfolding
  change |((if (if r ≤ 210 then r else 420 - r) ≤ 105 then
      cos420Q1 (if r ≤ 210 then r else 420 - r)
    else -cos420Q1 (210 - (if r ≤ 210 then r else 420 - r)) : ℤ) : ℝ) / 10000 -
    Real.cos (2 * Real.pi * (r : ℝ) / 420)| ≤ 1 / 1000
  have hsym : Real.cos (2 * Real.pi * (r : ℝ) / 420) =
      Real.cos (Real.pi * ((if r ≤ 210 then r else 420 - r : ℕ) : ℝ) / 210) := by
    split_ifs with h
    · congr 1; ring
    · have hr2 : r ≤ 420 := hr_lt.le
      have hcast : ((420 - r : ℕ) : ℝ) = 420 - (r : ℝ) := Nat.cast_sub hr2
      rw [hcast]
      have harg : Real.pi * (420 - (r : ℝ)) / 210 = 2 * Real.pi - 2 * Real.pi * (r : ℝ) / 420 := by
        ring
      rw [harg, Real.cos_two_pi_sub]
  rw [hsym]
  set s := if r ≤ 210 then r else 420 - r
  have hs_le : s ≤ 210 := by
    dsimp [s]; split_ifs <;> omega
  split_ifs with h
  · exact abs_cos420Q1_sub_cos_le h
  · have h210 : 210 - s ≤ 105 := by omega
    have hcast : ((210 - s : ℕ) : ℝ) = 210 - (s : ℝ) := Nat.cast_sub hs_le
    have hcos_s : Real.cos (Real.pi * (s : ℝ) / 210) =
        -Real.cos (Real.pi * ((210 - s : ℕ) : ℝ) / 210) := by
      rw [hcast]
      have harg : Real.pi * (210 - (s : ℝ)) / 210 = Real.pi - Real.pi * (s : ℝ) / 210 := by ring
      rw [harg, Real.cos_pi_sub, neg_neg]
    rw [hcos_s, Int.cast_neg, neg_div]
    have hrew : -((cos420Q1 (210 - s) : ℝ) / 10000) -
        -Real.cos (Real.pi * ((210 - s : ℕ) : ℝ) / 210) =
        -((cos420Q1 (210 - s) : ℝ) / 10000 -
          Real.cos (Real.pi * ((210 - s : ℕ) : ℝ) / 210)) := by ring
    rw [hrew, abs_neg]
    exact abs_cos420Q1_sub_cos_le h210

/-! ### The house lower bound `hasLargeConj420` and its soundness -/

/-- The signed sum `∑ s * ζ₄₂₀ ^ e` of 420th roots of unity over a list of `(s, e)` pairs. -/
noncomputable def evalTerms420 (terms : List (ℤ × ℕ)) : ℂ :=
  (terms.map (fun p => (p.fst : ℂ) * zeta 420 ^ p.snd)).sum

lemma evalTerms420_nil : evalTerms420 [] = 0 := by simp [evalTerms420]

lemma evalTerms420_cons (p : ℤ × ℕ) (rest : List (ℤ × ℕ)) :
    evalTerms420 (p :: rest) = (p.fst : ℂ) * zeta 420 ^ p.snd + evalTerms420 rest := by
  simp [evalTerms420]

/-- The 48 integers in `[1, 209]` coprime to `420`: representatives of `(ℤ/420ℤ)ˣ` modulo
`±1`. -/
@[expose] def units420Half : List ℕ :=
  [1, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67,
   71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 121, 127, 131,
   137, 139, 143, 149, 151, 157, 163, 167, 169, 173, 179, 181, 187,
   191, 193, 197, 199, 209]

/-- An integer approximation to `10000 * Re (σ_u (evalTerms420 terms))`, where `σ_u` is the
automorphism `ζ₄₂₀ ↦ ζ₄₂₀ ^ u`, computed from `cos420`. -/
@[expose] def evalCos420 (u : ℕ) : List (ℤ × ℕ) → ℤ
  | [] => 0
  | (s, e) :: rest => s * cos420 (u * e % 420) + evalCos420 u rest

/-- Checks whether `|evalCos420 u terms| ≥ thr` for some `u` in the list `us`. -/
@[expose] def anyUnitLarge420 (thr : ℕ) (terms : List (ℤ × ℕ)) : List ℕ → Bool
  | [] => false
  | u :: rest =>
    if Nat.ble thr (evalCos420 u terms).natAbs then true
    else anyUnitLarge420 thr terms rest

/-- Checks whether `|evalCos420 u terms| ≥ 23100 + 10 * terms.length` for some
`u ∈ units420Half`. Since each term of `evalCos420` is within `10` of its true value, this
gives `|Re (σ_u β)| ≥ 2.31 > 76 / 33` for `β = evalTerms420 terms`. -/
@[expose] def hasLargeConj420 (terms : List (ℤ × ℕ)) : Bool :=
  anyUnitLarge420 (23100 + 10 * terms.length) terms units420Half

private lemma units420Half_coprime :
    ∀ u ∈ units420Half, Nat.Coprime u 420 := by decide

private lemma anyUnitLarge420_sound {thr : ℕ} {terms : List (ℤ × ℕ)} {us : List ℕ}
    (h : anyUnitLarge420 thr terms us = true) :
    ∃ u ∈ us, thr ≤ (evalCos420 u terms).natAbs := by
  induction us with
  | nil => simp [anyUnitLarge420] at h
  | cons u rest ih =>
    simp only [anyUnitLarge420] at h
    split_ifs at h with hle
    · exact ⟨u, by simp, Nat.le_of_ble_eq_true hle⟩
    · obtain ⟨v, hv, hge⟩ := ih h
      exact ⟨v, by simp [hv], hge⟩

private lemma evalTerms420_mem (terms : List (ℤ × ℕ)) :
    evalTerms420 terms ∈ Complex.cyclotomicIntermediateField 420 := by
  induction terms with
  | nil => simp [evalTerms420]
  | cons p rest ih =>
    simp only [evalTerms420, List.map_cons, List.sum_cons]
    exact add_mem (mul_mem (intCast_mem_cyclotomic 420 p.fst)
      (pow_mem zeta_mem_cyclotomicIntermediateField _)) ih

private lemma evalCos420_approx (u : ℕ) (hu : Nat.Coprime u 420) (terms : List (ℤ × ℕ))
    (hs : ∀ p ∈ terms, p.fst = 1 ∨ p.fst = -1) :
    |(evalCos420 u terms : ℝ) / 10000 -
      (Complex.cyclotomicRingHom 420 (ZMod.unitOfCoprime u hu) (evalTerms420 terms)).re| ≤
      (terms.length : ℝ) / 1000 := by
  induction terms with
  | nil => simp [evalCos420, evalTerms420]
  | cons p rest ih =>
    rcases p with ⟨ps, pe⟩
    have hp : ps = 1 ∨ ps = -1 := hs (ps, pe) (by simp)
    have hrest : ∀ q ∈ rest, q.fst = 1 ∨ q.fst = -1 := fun q hq => hs q (by simp [hq])
    simp only [evalCos420, evalTerms420_cons, List.length_cons,
      map_add, map_mul, map_intCast, add_re, Int.cast_add, Int.cast_mul, Nat.cast_add,
      Nat.cast_one]
    have hterm : |((ps : ℝ) * (cos420 (u * pe % 420) : ℝ)) / 10000 -
        ((ps : ℂ) * Complex.cyclotomicRingHom 420 (ZMod.unitOfCoprime u hu)
          (zeta 420 ^ pe)).re| ≤ 1 / 1000 := by
      rw [cyclotomicRingHom_zeta_pow]
      have hval : ((ZMod.unitOfCoprime u hu : (ZMod 420)ˣ) : ZMod 420).val = u % 420 := by
        rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast]
      rw [hval]
      have hmod : u % 420 * pe % 420 = u * pe % 420 := by
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      rw [hmod]
      have hre : ((ps : ℂ) * zeta 420 ^ (u * pe % 420)).re =
          (ps : ℝ) * Real.cos (2 * Real.pi * ((u * pe % 420 : ℕ) : ℝ) / 420) := by
        rw [Complex.mul_re, Complex.intCast_re, Complex.intCast_im, zero_mul, sub_zero,
          re_zeta_pow (by norm_num : 0 < 420)]
        push_cast; rfl
      rw [hre]
      have hfac : ((ps : ℝ) * (cos420 (u * pe % 420) : ℝ)) / 10000 -
          (ps : ℝ) * Real.cos (2 * Real.pi * ((u * pe % 420 : ℕ) : ℝ) / 420) =
          (ps : ℝ) * ((cos420 (u * pe % 420) : ℝ) / 10000 -
            Real.cos (2 * Real.pi * ((u * pe % 420 : ℕ) : ℝ) / 420)) := by ring
      rw [hfac, abs_mul]
      have hp1 : |(ps : ℝ)| = 1 := by rcases hp with h | h <;> simp [h]
      rw [hp1, one_mul]
      exact abs_cos420_sub_cos_le (u * pe % 420)
    have hsplit : ((ps : ℝ) * (cos420 (u * pe % 420) : ℝ) + (evalCos420 u rest : ℝ)) / 10000 -
        (((ps : ℂ) * Complex.cyclotomicRingHom 420 (ZMod.unitOfCoprime u hu)
          (zeta 420 ^ pe)).re +
          (Complex.cyclotomicRingHom 420 (ZMod.unitOfCoprime u hu) (evalTerms420 rest)).re) =
        (((ps : ℝ) * (cos420 (u * pe % 420) : ℝ)) / 10000 -
          ((ps : ℂ) * Complex.cyclotomicRingHom 420 (ZMod.unitOfCoprime u hu)
            (zeta 420 ^ pe)).re) +
        ((evalCos420 u rest : ℝ) / 10000 -
          (Complex.cyclotomicRingHom 420 (ZMod.unitOfCoprime u hu) (evalTerms420 rest)).re) := by
      ring
    rw [hsplit]
    have hih := ih hrest
    exact (abs_add_le _ _).trans (by linarith)

/-- Soundness of `hasLargeConj420`: if all signs in `terms` are `±1` and
`hasLargeConj420 terms = true`, then `76 / 33 < house (evalTerms420 terms)`. -/
theorem house_gt_of_hasLargeConj420 (terms : List (ℤ × ℕ))
    (hs : ∀ p ∈ terms, p.fst = 1 ∨ p.fst = -1) (h : hasLargeConj420 terms = true) :
    (76 / 33 : ℝ) < house (evalTerms420 terms) := by
  obtain ⟨u, hu_mem, hu_ge⟩ := anyUnitLarge420_sound h
  have hcop : Nat.Coprime u 420 := units420Half_coprime u hu_mem
  have happ := evalCos420_approx u hcop terms hs
  set z := Complex.cyclotomicRingHom 420 (ZMod.unitOfCoprime u hcop) (evalTerms420 terms)
  have hge_real : (23100 + 10 * (terms.length : ℝ)) ≤ |(evalCos420 u terms : ℝ)| := by
    have hnat : ((23100 + 10 * terms.length : ℕ) : ℝ) ≤ ((evalCos420 u terms).natAbs : ℝ) := by
      exact_mod_cast hu_ge
    have habs : ((evalCos420 u terms).natAbs : ℝ) = |(evalCos420 u terms : ℝ)| := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    rw [habs] at hnat
    push_cast at hnat
    exact hnat
  have hre_ge : (231 / 100 : ℝ) ≤ |z.re| := by
    have h1 : (231 / 100 : ℝ) + (terms.length : ℝ) / 1000 ≤
        |(evalCos420 u terms : ℝ) / 10000| := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 10000)]
      linarith
    have h2 : |(evalCos420 u terms : ℝ) / 10000| - |z.re| ≤
        |(evalCos420 u terms : ℝ) / 10000 - z.re| := abs_sub_abs_le_abs_sub _ _
    linarith
  have hnorm_le : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
  have hhouse_ge : ‖z‖ ≤ house (evalTerms420 terms) := by
    rw [house_eq_sup_cyclotomic (evalTerms420_mem terms)]
    exact Finset.le_sup' (f := fun v : (ZMod 420)ˣ =>
      ‖Complex.cyclotomicRingHom 420 v (evalTerms420 terms)‖) (Finset.mem_univ _)
  linarith

/-! ### Conversions between `ζ₅`, `ζ₇`, `ζ₈₄` and `ζ₄₂₀` -/

/-- `ζ₈₄^a * ζ₅^b = ζ₄₂₀^((5 * a + 84 * b) % 420)`. -/
lemma zeta84_mul_zeta5_eq (a b : ℕ) :
    zeta 84 ^ a * zeta 5 ^ b = zeta 420 ^ ((5 * a + 84 * b) % 420) := by
  have h84 : zeta 84 ^ a = zeta 420 ^ (5 * a) := by
    have := zeta_pow_eq_zeta_mul (d := 84) (k := 5) (a := a) (by norm_num) (by norm_num)
    simpa using this
  have h5 : zeta 5 ^ b = zeta 420 ^ (84 * b) := by
    have := zeta_pow_eq_zeta_mul (d := 5) (k := 84) (a := b) (by norm_num) (by norm_num)
    simpa using this
  rw [h84, h5, zeta_mul_zeta_pow]

/-- `ζ₈₄^a = ζ₄₂₀^(5 * a % 420)`. -/
lemma zeta84_eq_zeta420 (a : ℕ) :
    zeta 84 ^ a = zeta 420 ^ (5 * a % 420) := by
  have h := zeta84_mul_zeta5_eq a 0
  simpa using h

/-- `ζ₇^a = ζ₈₄^(12 * a % 84)`. -/
lemma zeta7_eq_zeta84 (a : ℕ) :
    zeta 7 ^ a = zeta 84 ^ (12 * a % 84) := by
  have h := zeta_pow_eq_zeta_mul (d := 7) (k := 12) (a := a) (by norm_num) (by norm_num)
  rw [h, zeta_pow_mod]

/-- The complex conjugate of `ζ₈₄^a` is `ζ₈₄^(neg84 a)`. -/
lemma star_zeta84_pow (a : ℕ) :
    star (zeta 84 ^ a) = zeta 84 ^ neg84 a := by
  rw [zeta_pow_mod 84 a, star_pow, star_zeta]
  have hlt : a % 84 < 84 := Nat.mod_lt a (by norm_num)
  have h1 : (zeta 84)⁻¹ ^ (a % 84) * zeta 84 ^ (a % 84) = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ (zeta_ne_zero 84), one_pow]
  have h2 : zeta 84 ^ neg84 a * zeta 84 ^ (a % 84) = 1 := by
    rw [← pow_add, zeta_pow_mod]
    have : (neg84 a + a % 84) % 84 = 0 := by simp only [neg84]; omega
    rw [this, pow_zero]
  exact mul_right_cancel₀ (pow_ne_zero _ (zeta_ne_zero 84)) (h1.trans h2.symm)

lemma zeta84_pow_21_eq_I : zeta 84 ^ 21 = Complex.I := by
  have h := zeta_pow_eq_zeta_mul (d := 4) (k := 21) (a := 1) (by norm_num) (by norm_num)
  simp only [pow_one, mul_one] at h
  rw [show zeta 84 ^ 21 = zeta 4 from h.symm, zeta_def_of_ne_zero (by norm_num : (4 : ℕ) ≠ 0)]
  have harg : (2 * (Real.pi : ℂ) * Complex.I / ((4 : ℕ) : ℂ)) =
      ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.exp_mul_I]
  simp

/-- Every positive divisor of `84` belongs to the explicit list of its twelve divisors. -/
lemma divs84_mem {d : ℕ} (hd : d ∣ 84) (hd0 : 0 < d) :
    d ∈ ([1, 2, 3, 4, 6, 7, 12, 14, 21, 28, 42, 84] : List ℕ) := by
  have hle : d ≤ 84 := Nat.le_of_dvd (by norm_num) hd
  have hfin : ∀ x : Fin 85, (0 < x.val ∧ x.val ∣ 84) →
      x.val ∈ ([1, 2, 3, 4, 6, 7, 12, 14, 21, 28, 42, 84] : List ℕ) := by decide
  exact hfin ⟨d, by omega⟩ ⟨hd0, hd⟩

/-! ### Cassels' identity for the configurations of Section 8

For `β = ∑ i, c i * ζ₅ ^ i` with `c i ∈ ℤ[ζ₈₄]`, Cassels' identity (`cassels_eq_one_lt`) reads
`4 * normTrace β = ∑ i < j, normTrace (c i - c j)`. The theorems below evaluate the right-hand
side for the shapes of `β` occurring in Sections 8.3, 8.5 and 8.6. -/

private lemma sum_fin5_lt (g : Fin 5 → Fin 5 → ℝ) :
    ∑ i : Fin 5, ∑ j ∈ Finset.univ.filter (i < ·), g i j =
      g 0 1 + g 0 2 + g 0 3 + g 0 4 +
      g 1 2 + g 1 3 + g 1 4 +
      g 2 3 + g 2 4 + g 3 4 := by
  rw [Fin.sum_univ_five]
  have hf0 : Finset.univ.filter ((0 : Fin 5) < ·) = {1, 2, 3, 4} := by decide
  have hf1 : Finset.univ.filter ((1 : Fin 5) < ·) = {2, 3, 4} := by decide
  have hf2 : Finset.univ.filter ((2 : Fin 5) < ·) = {3, 4} := by decide
  have hf3 : Finset.univ.filter ((3 : Fin 5) < ·) = {4} := by decide
  have hf4 : Finset.univ.filter ((4 : Fin 5) < ·) = ∅ := by decide
  rw [hf0, hf1, hf2, hf3, hf4]
  simp only [Finset.sum_insert (by decide : (1 : Fin 5) ∉ ({2, 3, 4} : Finset (Fin 5))),
    Finset.sum_insert (by decide : (2 : Fin 5) ∉ ({3, 4} : Finset (Fin 5))),
    Finset.sum_insert (by decide : (3 : Fin 5) ∉ ({4} : Finset (Fin 5))),
    Finset.sum_singleton, Finset.sum_empty]
  ring

/-- **Section 8.3, Cassels' identity for `X = 3`, `λ = 0`.** For `α, γ ∈ ℤ[ζ₈₄]` with `γ` real
and `β = γ + α ζ₅ + ᾱ ζ₅⁴`,
`4 * normTrace β = 4 * normTrace α + 2 * normTrace γ + 2 * normTrace (α - γ) +
normTrace (α - ᾱ)`. -/
theorem cassels_83_normTrace {γ α : ℂ} (hγi : IsIntegral ℤ γ)
    (hγm : γ ∈ Complex.cyclotomicIntermediateField 84) (hγr : star γ = γ)
    (hαi : IsIntegral ℤ α) (hαm : α ∈ Complex.cyclotomicIntermediateField 84) :
    4 * normTrace (γ + α * zeta 5 + star α * zeta 5 ^ 4) =
      4 * normTrace α + 2 * normTrace γ + 2 * normTrace (α - γ) + normTrace (α - star α) := by
  have hαci : IsCyclotomicInt α := isCyclotomicInt_iff.mpr ⟨hαi, 84, by norm_num, hαm⟩
  have hγci : IsCyclotomicInt γ := isCyclotomicInt_iff.mpr ⟨hγi, 84, by norm_num, hγm⟩
  let f : Fin 5 → ℂ := ![γ, α, 0, 0, star α]
  have hf_mem : ∀ k : Fin 5, IsIntegral ℤ (f k) ∧ f k ∈ Complex.cyclotomicIntermediateField 84 := by
    intro k
    fin_cases k
    · exact ⟨hγi, hγm⟩
    · exact ⟨hαi, hαm⟩
    · exact ⟨isIntegral_zero, zero_mem _⟩
    · exact ⟨isIntegral_zero, zero_mem _⟩
    · exact ⟨hαci.star_conj.isIntegral, star_mem_cyclotomicIntermediateField hαm⟩
  have hsum : ∑ k : Fin 5, f k * zeta 5 ^ (k : ℕ) = γ + α * zeta 5 + star α * zeta 5 ^ 4 := by
    rw [Fin.sum_univ_five]; simp [f]
  have heq := cassels_eq_one_lt (p := 5) (M := 84) (by decide) (by norm_num) (by norm_num)
    (isPrimitiveRoot_zeta (by norm_num : 0 < 5)) hf_mem
  rw [hsum, sum_fin5_lt] at heq
  have h5 : ((5 - 1 : ℕ) : ℝ) = 4 := by norm_num
  rw [h5] at heq
  simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, sub_zero, zero_sub]
    at heq
  have h1 : normTrace (γ - α) = normTrace (α - γ) := by
    rw [show γ - α = -(α - γ) by ring, normTrace_neg (hαci.sub hγci)]
  have h2 : normTrace (γ - star α) = normTrace (α - γ) := by
    rw [show γ - star α = -star (α - γ) by simp [hγr], normTrace_neg (hαci.sub hγci).star_conj,
      normTrace_star (hαci.sub hγci)]
  have h3 : normTrace (-star α) = normTrace α := by
    rw [normTrace_neg hαci.star_conj, normTrace_star hαci]
  rw [h1, h2, h3, normTrace_zero] at heq
  linarith

/-- **Section 8.5, Cassels' identity for `X = 4`, `λ ≠ 0`.** For `α, γ ∈ ℤ[ζ₈₄]`, `λ = α - ᾱ`,
`θ = γ̄ + λ` and `β = α + λ ζ₅ + θ ζ₅² + γ ζ₅³`,
`4 * normTrace β = 2 * normTrace α + 2 * normTrace γ + 2 * normTrace (α - γ) + 2 * normTrace θ +
normTrace λ + normTrace (θ - γ)`.

This corrects the formula displayed in the paper, which has `2 * normTrace λ` in place of
`normTrace λ + normTrace (θ - γ)`: the difference `c₂ - c₃ = θ - γ` of the coefficients of `ζ₅²`
and `ζ₅³` is recorded there as `α - ᾱ`. (The statement does not use `λ ≠ 0`.) -/
theorem cassels_85_lam_ne_zero {α γ : ℂ} (hαi : IsIntegral ℤ α)
    (hαm : α ∈ Complex.cyclotomicIntermediateField 84) (hγi : IsIntegral ℤ γ)
    (hγm : γ ∈ Complex.cyclotomicIntermediateField 84) :
    let lam := α - star α
    let θ := star γ + lam
    4 * normTrace (α + lam * zeta 5 + θ * zeta 5 ^ 2 + γ * zeta 5 ^ 3) =
      2 * normTrace α + 2 * normTrace γ + 2 * normTrace (α - γ) + 2 * normTrace θ +
      normTrace lam + normTrace (θ - γ) := by
  intro lam θ
  have hαci : IsCyclotomicInt α := isCyclotomicInt_iff.mpr ⟨hαi, 84, by norm_num, hαm⟩
  have hγci : IsCyclotomicInt γ := isCyclotomicInt_iff.mpr ⟨hγi, 84, by norm_num, hγm⟩
  have hlam_i : IsIntegral ℤ lam := hαi.sub hαci.star_conj.isIntegral
  have hlam_m : lam ∈ Complex.cyclotomicIntermediateField 84 :=
    sub_mem hαm (star_mem_cyclotomicIntermediateField hαm)
  have hθ_i : IsIntegral ℤ θ := hγci.star_conj.isIntegral.add hlam_i
  have hθ_m : θ ∈ Complex.cyclotomicIntermediateField 84 :=
    add_mem (star_mem_cyclotomicIntermediateField hγm) hlam_m
  let f : Fin 5 → ℂ := ![α, lam, θ, γ, 0]
  have hf_mem : ∀ k : Fin 5, IsIntegral ℤ (f k) ∧ f k ∈ Complex.cyclotomicIntermediateField 84 := by
    intro k
    fin_cases k
    · exact ⟨hαi, hαm⟩
    · exact ⟨hlam_i, hlam_m⟩
    · exact ⟨hθ_i, hθ_m⟩
    · exact ⟨hγi, hγm⟩
    · exact ⟨isIntegral_zero, zero_mem _⟩
  have hsum : ∑ k : Fin 5, f k * zeta 5 ^ (k : ℕ) =
      α + lam * zeta 5 + θ * zeta 5 ^ 2 + γ * zeta 5 ^ 3 := by
    rw [Fin.sum_univ_five]; simp [f]
  have heq := cassels_eq_one_lt (p := 5) (M := 84) (by decide) (by norm_num) (by norm_num)
    (isPrimitiveRoot_zeta (by norm_num : 0 < 5)) hf_mem
  rw [hsum, sum_fin5_lt] at heq
  have h5 : ((5 - 1 : ℕ) : ℝ) = 4 := by norm_num
  rw [h5] at heq
  simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, sub_zero] at heq
  have h1 : normTrace (α - lam) = normTrace α := by
    rw [show α - lam = star α by simp [lam], normTrace_star hαci]
  have h2 : normTrace (α - θ) = normTrace (α - γ) := by
    rw [show α - θ = star (α - γ) by simp only [θ, lam, star_sub]; ring,
      normTrace_star (hαci.sub hγci)]
  have h3 : normTrace (lam - θ) = normTrace γ := by
    rw [show lam - θ = -star γ by simp [θ], normTrace_neg hγci.star_conj, normTrace_star hγci]
  have hθci : IsCyclotomicInt θ := isCyclotomicInt_iff.mpr ⟨hθ_i, 84, by norm_num, hθ_m⟩
  have h4 : normTrace (lam - γ) = normTrace θ := by
    rw [show lam - γ = -star θ by simp only [θ, lam, star_add, star_sub, star_star]; ring,
      normTrace_neg hθci.star_conj, normTrace_star hθci]
  rw [h1, h2, h3, h4] at heq
  linarith

/-- **Section 8.6, Cassels' identity for `X = 4`, `λ = 0`.** For `α, γ ∈ ℤ[ζ₈₄]` and
`β = α ζ₅ + ᾱ ζ₅⁴ + γ ζ₅² + γ̄ ζ₅³`,
`4 * normTrace β = 2 * normTrace α + 2 * normTrace γ + 2 * normTrace (α - γ) +
2 * normTrace (α - γ̄) + normTrace (α - ᾱ) + normTrace (γ - γ̄)`. -/
theorem cassels_85_lam_zero {α γ : ℂ} (hαi : IsIntegral ℤ α)
    (hαm : α ∈ Complex.cyclotomicIntermediateField 84) (hγi : IsIntegral ℤ γ)
    (hγm : γ ∈ Complex.cyclotomicIntermediateField 84) :
    4 * normTrace (α * zeta 5 + star α * zeta 5 ^ 4 + γ * zeta 5 ^ 2 + star γ * zeta 5 ^ 3) =
      2 * normTrace α + 2 * normTrace γ + 2 * normTrace (α - γ) + 2 * normTrace (α - star γ) +
      normTrace (α - star α) + normTrace (γ - star γ) := by
  have hαci : IsCyclotomicInt α := isCyclotomicInt_iff.mpr ⟨hαi, 84, by norm_num, hαm⟩
  have hγci : IsCyclotomicInt γ := isCyclotomicInt_iff.mpr ⟨hγi, 84, by norm_num, hγm⟩
  let f : Fin 5 → ℂ := ![0, α, γ, star γ, star α]
  have hf_mem : ∀ k : Fin 5, IsIntegral ℤ (f k) ∧ f k ∈ Complex.cyclotomicIntermediateField 84 := by
    intro k
    fin_cases k
    · exact ⟨isIntegral_zero, zero_mem _⟩
    · exact ⟨hαi, hαm⟩
    · exact ⟨hγi, hγm⟩
    · exact ⟨hγci.star_conj.isIntegral, star_mem_cyclotomicIntermediateField hγm⟩
    · exact ⟨hαci.star_conj.isIntegral, star_mem_cyclotomicIntermediateField hαm⟩
  have hsum : ∑ k : Fin 5, f k * zeta 5 ^ (k : ℕ) =
      α * zeta 5 + star α * zeta 5 ^ 4 + γ * zeta 5 ^ 2 + star γ * zeta 5 ^ 3 := by
    rw [Fin.sum_univ_five]
    simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.val_zero,
      Fin.val_one, Fin.val_two, Fin.isValue, pow_zero, pow_one, zero_mul, zero_add]
    have h3 : ((3 : Fin 5) : ℕ) = 3 := rfl
    have h4 : ((4 : Fin 5) : ℕ) = 4 := rfl
    rw [h3, h4]; ring
  have heq := cassels_eq_one_lt (p := 5) (M := 84) (by decide) (by norm_num) (by norm_num)
    (isPrimitiveRoot_zeta (by norm_num : 0 < 5)) hf_mem
  rw [hsum, sum_fin5_lt] at heq
  have h5 : ((5 - 1 : ℕ) : ℝ) = 4 := by norm_num
  rw [h5] at heq
  simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_sub] at heq
  have h1 : normTrace (-α) = normTrace α := normTrace_neg hαci
  have h2 : normTrace (-γ) = normTrace γ := normTrace_neg hγci
  have h3 : normTrace (-star γ) = normTrace γ := by
    rw [normTrace_neg hγci.star_conj, normTrace_star hγci]
  have h4 : normTrace (-star α) = normTrace α := by
    rw [normTrace_neg hαci.star_conj, normTrace_star hαci]
  have h5' : normTrace (γ - star α) = normTrace (α - star γ) := by
    rw [show γ - star α = -star (α - star γ) by simp,
      normTrace_neg (hαci.sub hγci.star_conj).star_conj,
      normTrace_star (hαci.sub hγci.star_conj)]
  have h6 : normTrace (star γ - star α) = normTrace (α - γ) := by
    rw [show star γ - star α = -star (α - γ) by simp, normTrace_neg (hαci.sub hγci).star_conj,
      normTrace_star (hαci.sub hγci)]
  rw [h1, h2, h3, h4, h5', h6] at heq
  linarith

/-! ### Further auxiliary lemmas -/

/-- `ζ₈₄^a * ζ₅ = ζ₄₂₀^((5 * a + 84) % 420)`. -/
lemma zeta84_mul_zeta5_one (a : ℕ) :
    zeta 84 ^ a * zeta 5 = zeta 420 ^ ((5 * a + 84) % 420) := by
  simpa using zeta84_mul_zeta5_eq a 1

/-- `Nat.beq a b = false` when `a ≠ b`. -/
lemma natBeq_false {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  cases hb : Nat.beq a b
  · rfl
  · exfalso; exact h (Nat.eq_of_beq_eq_true hb)

/-- `Nat.ble a b = false` when `b < a`. -/
lemma natBle_false {a b : ℕ} (h : b < a) : Nat.ble a b = false := by
  cases hb : Nat.ble a b
  · rfl
  · exfalso; have := Nat.le_of_ble_eq_true hb; omega

/-- `neg84 a < 84`. -/
lemma neg84_lt (a : ℕ) : neg84 a < 84 := Nat.mod_lt _ (by norm_num)

/-- `ζ₈₄^42 = -1`. -/
lemma zeta84_pow_42 : zeta 84 ^ 42 = -1 := by
  have := neg_one_eq_zeta_even 42 (by norm_num); simpa using this.symm

end Papers.arxiv_1004_0665
