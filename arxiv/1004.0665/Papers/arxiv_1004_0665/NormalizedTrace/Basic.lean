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

import PaperLib.NumberTheory.ArithmeticFunction.Carmichael
import PaperLib.NumberTheory.Cyclotomic.RamanujanSum
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.RingTheory.Norm.Basic
import Mathlib.RingTheory.Norm.Defs
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The normalized trace: the house bound and Cassels' decompositions

This file develops the basic tools for the normalized trace `normTrace β` (the paper's `ℳ(β)`,
the average of `|σ β| ^ 2` over the Galois conjugates `σ β`) that are used in Sections 5 and 6 of
Calegari, Morrison, Snyder, *Cyclotomic integers, fusion categories, and subfactors*
(arXiv:1004.0665v2).

Following Cassels, write `N = q * M` and expand `β ∈ ℚ(ζ_N)` as `β = ∑ i, α i * ζ ^ i` with
coefficients `α i ∈ ℚ(ζ_M)`. The file proves existence and uniqueness of such expansions, the
reality conditions on the coefficients, and the formulas expressing `normTrace β` through the
`normTrace (α i)`, both when `p ^ 2 ∣ N` (Section 5.2) and when the prime `p` exactly divides
`N` (Section 6 and its interlude, Section 6.4).

## Main definitions

* `CF`, `cHom`: abbreviations for the cyclotomic field `ℚ(ζ_n) ⊆ ℂ` and for the endomorphism
  of `ℂ` extending the automorphism `ζ_n ↦ ζ_n ^ u` of `ℚ(ζ_n)`.
* `nzFin`, `freqFin`: the support of a tuple `Fin p → ℂ`, and the number of indices at which it
  takes a given value.
* `unitsCrtEquiv`: the Chinese remainder isomorphism `(ZMod (p * M))ˣ ≃* (ZMod p)ˣ × (ZMod M)ˣ`
  for a prime `p ∤ M`.

## Main results

* `normTrace_lt_of_house_lt`: **Lemma 5.1.1**. A totally real algebraic integer `β` with
  `house β < 76 / 33` has `β ^ 2 = 4`, `β ^ 2 = 5` or `normTrace β < 23 / 6`.
* `cyclotomicRingHom_eq_of_dvd`, `cyclotomicRingHom_mul_apply`, `cyclotomicRingHom_comm_star`:
  restriction, composition and compatibility with complex conjugation of the automorphisms
  `cHom N u` on `ℚ(ζ_N)`.
* `exists_cyclotomic_decomp_of_prime_pow_dvd`, `cyclotomic_decomp_unique`,
  `cyclotomic_decomp_real_odd`,
  `cyclotomic_decomp_real_two`: the expansion of Section 5.2 exists, is unique, and for real `β`
  satisfies `star (α i) = α (-i)` (with the stated modification at `i = 2 ^ (m - 2)` when
  `p = 2`).
* `normTrace_sum_mul_pow_of_sq_dvd`: **Lemma 5.2.1**, `normTrace β = ∑ i, normTrace (α i)` when
  `p ^ 2 ∣ N`. The general form is `normTrace_sum_mul_zpow_of_primeFactors_dvd`.
* `exists_cyclotomic_decomp_coprime`, `cyclotomic_decomp_coprime_unique`,
  `cyclotomic_decomp_coprime_real`: when `p ∤ M` the expansion exists, is unique up to adding a
  common constant to all coefficients, and for real `β` there is `λ ∈ ℚ(ζ_M)` with
  `star (α i) = α (-i) + λ`.
* `cassels_eq_one`, `cassels_eq_two`: Equations (1) and (2) of Section 6.4.
* `shift_properties_of_star_eq_neg_add`: **Lemma 6.0.1**.
* `sum_sub_const_mul_pow_primitiveRoot`: **Lemma 6.4.1**.

## Implementation notes

* In Section 5.2 the index set is an arbitrary `S : Finset ℤ` whose elements are pairwise
  incongruent modulo `p ^ (m - 1)`. In Section 6 the coefficients are indexed by `Fin p`, with
  `ζ ^ (i : ℕ)` in place of the paper's symmetric range `-(p - 1) / 2, ..., (p - 1) / 2`; the
  paper's `α_{-i}` is `α (-i)` with negation taken in `Fin p`.
* The inequality `Θ(x) > 0` on `[0, (76 / 33) ^ 2]` in the proof of Lemma 5.1.1 is the private
  `theta_pos`. It is proved on eight subintervals, on each of which the logarithms are bounded
  above by linear functions and the resulting bound is compared with rational bounds for
  `exp (k / 4)` (`theta_cert`, `exp_quarter_bounds`).

## References

* F. Calegari, S. Morrison, N. Snyder, *Cyclotomic integers, fusion categories, and subfactors*,
  arXiv:1004.0665v2, Sections 5 and 6.
* J. W. S. Cassels, *On a conjecture of R. M. Robinson about sums of roots of unity*,
  J. Reine Angew. Math. 238 (1969).
-/

public section

open scoped BigOperators ComplexConjugate Real Polynomial ArithmeticFunction.Moebius
open Complex Polynomial Finset

namespace Papers.arxiv_1004_0665

attribute [local instance] Complex.isCyclotomicExtension_cyclotomicIntermediateField

/-- `CF n` is the cyclotomic field `ℚ(ζ_n)`, as an intermediate field of `ℂ / ℚ`. -/
noncomputable abbrev CF := Complex.cyclotomicIntermediateField

/-- `cHom n u`, for `u : (ZMod n)ˣ`, is a ring endomorphism of `ℂ` that restricts to the
automorphism of `ℚ(ζ_n)` sending each `n`-th root of unity `z` to `z ^ u.val`. -/
noncomputable abbrev cHom := Complex.cyclotomicRingHom

/-- `nzFin f` is the support of `f : Fin p → ℂ`: the finset of indices `i` with `f i ≠ 0`. Its
cardinality is the paper's `X`. -/
noncomputable abbrev nzFin {p : ℕ} (f : Fin p → ℂ) := univ.filter (fun i => f i ≠ 0)

/-- `freqFin f v` is the number of indices `i : Fin p` with `f i = v`. -/
noncomputable abbrev freqFin {p : ℕ} (f : Fin p → ℂ) (v : ℂ) := (univ.filter (f · = v)).card

/-- An algebraic integer lying in `ℚ(ζ_M)`, `M > 0`, is a cyclotomic integer. -/
lemma isCyclotomicInt_of_mem_cyclotomicField {M : ℕ} (hM : 0 < M) {x : ℂ}
    (hx : IsIntegral ℤ x ∧ x ∈ cyclotomicIntermediateField M) :
    IsCyclotomicInt x := isCyclotomicInt_iff.mpr ⟨hx.left, M, hM, hx.right⟩

/-! ### Lemma 5.1.1: `house β < 76 / 33` forces `normTrace β < 23 / 6` -/

/-- `‖z‖ ^ 2 = z * star z` in `ℂ`. -/
lemma norm_sq_coe_eq_mul_star (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
  rw [← normSq_eq_norm_sq, Complex.star_def, mul_conj]

/-- Ring homomorphisms commute with evaluation of integer polynomials. -/
lemma map_aeval_intPoly {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x : R)
    (P : ℤ[X]) : f (aeval x P) = aeval (f x) P := by
  simp only [aeval_def]; rw [hom_eval₂, RingHom.ext_int (f.comp (algebraMap ℤ R)) _]

private lemma isIntegral_subtype {K : IntermediateField ℚ ℂ} {x : ℂ} (hx : x ∈ K)
    (hint : IsIntegral ℤ x) : IsIntegral ℤ (⟨x, hx⟩ : K) := by
  rcases hint with ⟨q, hqm, hq0⟩; refine ⟨q, hqm, K.val.injective ?_⟩
  simpa [aeval_def, map_zero] using (map_aeval_intPoly K.val.toRingHom ⟨x, hx⟩ q).trans hq0

/-- If `β` is an algebraic integer and `P ∈ ℤ[X]` with `P(β) ≠ 0`, then the product of `|P(z)|`
over the conjugates `z` of `β` is at least `1` (it is the absolute value of a nonzero integer
norm). -/
private lemma prod_conjFinset_aeval_norm_ge_one {β : ℂ} (hint : IsIntegral ℤ β)
    (P : ℤ[X]) (hne : aeval β P ≠ 0) : 1 ≤ ∏ z ∈ conjFinset β, ‖aeval z P‖ := by
  have hβ : IsAlgebraic ℚ β := hint.tower_top.isAlgebraic; have hβQ := hβ.isIntegral
  let K := IntermediateField.adjoin ℚ ({β} : Set ℂ)
  have : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional hβQ
  let pb := IntermediateField.adjoin.powerBasis hβQ
  let βK : K := IntermediateField.AdjoinSimple.gen ℚ β; let γK : K := aeval βK P
  have hγK_int : IsIntegral ℤ γK := by
    rw [show γK = aeval βK P from rfl, aeval_eq_sum_range]
    exact IsIntegral.sum _ fun i _ => by simpa [zsmul_eq_mul] using
      (isIntegral_algebraMap (x := P.coeff i)).mul ((isIntegral_subtype βK.property hint).pow i)
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_norm ℚ hγK_int)
  have hm_ne : m ≠ 0 := fun h => (Algebra.norm_ne_zero_iff.mpr fun (h0 : γK = 0) => hne
    ((map_aeval_intPoly K.val.toRingHom βK P).symm.trans (by
      rw [show aeval βK P = γK from rfl, h0, map_zero]))) (by rw [← hm, h, map_zero])
  have hbij : ∏ σ : K →ₐ[ℚ] ℂ, ‖σ γK‖ = ∏ z ∈ conjFinset β, ‖aeval z P‖ :=
    prod_bij (fun (σ : K →ₐ[ℚ] ℂ) _ => σ βK) (fun σ _ => by
      rw [mem_conjFinset_iff hβ, mem_rootSet]; refine ⟨minpoly.ne_zero hβQ, ?_⟩
      rw [aeval_algHom_apply σ βK (minpoly ℚ β), show aeval βK (minpoly ℚ β) = 0 from
        K.val.injective (by
          change K.val (aeval βK (minpoly ℚ β)) = K.val 0 -- view Subtype.val as K.val
          rw [map_zero, ← aeval_algHom_apply K.val βK]; exact minpoly.aeval ℚ β), map_zero])
      (fun _ _ _ _ heq => pb.algHom_ext (by
        simpa [pb, IntermediateField.adjoin.powerBasis_gen] using heq))
      (fun z hz => by
        have hr : aeval z (minpoly ℚ pb.gen) = 0 := by
          rw [IntermediateField.adjoin.powerBasis_gen,
            (minpoly.algHom_eq K.val K.val.injective βK).symm]
          exact (mem_rootSet.mp ((mem_conjFinset_iff hβ).mp hz)).right
        exact ⟨pb.lift z hr, mem_univ _, by
          simpa [pb, IntermediateField.adjoin.powerBasis_gen, βK] using pb.lift_gen z hr⟩)
      (fun σ _ => by congr 1; exact map_aeval_intPoly σ.toRingHom βK P)
  rw [← hbij, ← norm_prod, ← Algebra.norm_eq_prod_embeddings ℚ ℂ γK, ← hm,
    (by simp : (algebraMap ℚ ℂ) ((algebraMap ℤ ℚ) m) = (m : ℂ)), Complex.norm_intCast]
  exact_mod_cast Int.one_le_abs hm_ne

/-- Rational lower and upper bounds for `exp (k / 4)`, `k : ℕ`. -/
private lemma exp_quarter_bounds (k : ℕ) :
    (5459 / 100 : ℝ) ^ (k / 16) * (878 / 323 : ℝ) ^ ((k % 16) / 4) * (321 / 250 : ℝ) ^ (k % 4) ≤
      Real.exp ((k : ℝ) / 4) ∧ Real.exp ((k : ℝ) / 4) ≤
      (5461 / 100 : ℝ) ^ (k / 16) * (193 / 71 : ℝ) ^ ((k % 16) / 4) * (113 / 88 : ℝ) ^ (k % 4) := by
  have he1l : (878 / 323 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he1u : Real.exp 1 < (193 / 71 : ℝ) := by linarith [Real.exp_one_lt_d9]
  have he4l : (5459 / 100 : ℝ) < Real.exp 4 :=
    lt_of_lt_of_le (by norm_num : (5459 / 100 : ℝ) < (878 / 323) ^ 4) (by
      simpa [← Real.exp_nat_mul] using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 878/323) he1l.le 4)
  have he4u : Real.exp 4 < (5461 / 100 : ℝ) := lt_of_le_of_lt
    (by simpa [← Real.exp_nat_mul] using pow_le_pow_left₀ (Real.exp_pos _).le he1u.le 4)
    (by norm_num : (193/71 : ℝ)^4 < 5461/100)
  have hp : (Real.exp (1 / 4 : ℝ)) ^ (4 : ℕ) = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
  have heql : (321 / 250 : ℝ) < Real.exp (1 / 4 : ℝ) :=
    lt_of_pow_lt_pow_left₀ 4 (Real.exp_pos _).le (by rw [hp]; linarith [Real.exp_one_gt_d9])
  have hequ : Real.exp (1 / 4 : ℝ) < (113 / 88 : ℝ) :=
    lt_of_pow_lt_pow_left₀ 4 (by norm_num) (by rw [hp]; linarith [Real.exp_one_lt_d9])
  have hd : (k : ℝ) = 16 * ((k / 16 : ℕ) : ℝ) + 4 * (((k % 16) / 4 : ℕ) : ℝ) + ((k % 4 : ℕ) : ℝ) :=
    by exact_mod_cast (by omega : k = 16 * (k / 16) + 4 * ((k % 16) / 4) + k % 4)
  rw [show (k : ℝ) / 4 = ((k / 16 : ℕ) : ℝ) * 4 + (((k % 16) / 4 : ℕ) : ℝ) * 1 +
      ((k % 4 : ℕ) : ℝ) * (1 / 4) by linarith, Real.exp_add, Real.exp_add, Real.exp_nat_mul,
    Real.exp_nat_mul, Real.exp_nat_mul]; exact ⟨by gcongr, by gcongr⟩

/-- The function `Θ(x) = 120 (23/6 - x) - (36 log |x - 4| + 160 log |x - 5| + 9 log |x - 3| +
2 log |x² - 7x + 9|)` from the proof of Lemma 5.1.1. -/
private noncomputable def thetaAux (x : ℝ) : ℝ :=
  120 * (23 / 6 - x) - (36 * Real.log |x - 4| + 160 * Real.log |x - 5| +
    9 * Real.log |x - 3| + 2 * Real.log |x ^ 2 - 7 * x + 9|)

/-- The linear function of `y` that appears when the logarithms `log |y - 4|`, `log |y - 5|`,
`log |y - 3|` in `thetaAux` are bounded using `log t ≤ t / u - 1 + log u` and linear upper bounds
`m * y + c` for the absolute values (the constants `log u` are accounted for separately). -/
private noncomputable def thetaLin (u4 u5 u3 m4 c4 m5 c5 m3 c3 y : ℝ) : ℝ :=
  120 * (23 / 6 - y) - (36 * ((m4 * y + c4) / u4 - 1) + 160 * ((m5 * y + c5) / u5 - 1) +
    9 * ((m3 * y + c3) / u3 - 1))

/-- Certificate for `0 < thetaAux x` on an interval `[a, b]`: the numerical side conditions are
discharged by `norm_num`. -/
private lemma theta_cert {x a b : ℝ} (hax : a ≤ x) (hxb : x ≤ b)
    (hh : x ≠ 4 ∧ x ≠ 5 ∧ x ≠ 3 ∧ x ^ 2 - 7 * x + 9 ≠ 0) (u4 u5 u3 Bq m4 c4 m5 c5 m3 c3 : ℝ)
    (neg : Bool) (k : ℕ)
    (hpow : if neg then u4 ^ 36 * u5 ^ 160 * u3 ^ 9 * Bq ^ 2 * ((5461 / 100 : ℝ) ^ (k / 16) *
        (193 / 71 : ℝ) ^ ((k % 16) / 4) * (113 / 88 : ℝ) ^ (k % 4)) < 1
      else u4 ^ 36 * u5 ^ 160 * u3 ^ 9 * Bq ^ 2 < (5459 / 100 : ℝ) ^ (k / 16) *
        (878 / 323 : ℝ) ^ ((k % 16) / 4) * (321 / 250 : ℝ) ^ (k % 4) := by norm_num)
    (ha : (|a - 4| ≤ m4 * a + c4 ∧ |b - 4| ≤ m4 * b + c4) ∧
      (|a - 5| ≤ m5 * a + c5 ∧ |b - 5| ≤ m5 * b + c5) ∧
      (|a - 3| ≤ m3 * a + c3 ∧ |b - 3| ≤ m3 * b + c3) ∧
      (a ^ 2 - 7 * a + 9 ≤ Bq ∧ b ^ 2 - 7 * b + 9 ≤ Bq) ∧
      (13 / 4 ≤ Bq ∨ b ≤ 7 / 2 ∧ -Bq ≤ b ^ 2 - 7 * b + 9 ∨ 7 / 2 ≤ a ∧ -Bq ≤ a ^ 2 - 7 * a + 9) ∧
      0 < u4 ∧ 0 < u5 ∧ 0 < u3 ∧ 0 < Bq := by norm_num)
    (hL : (if neg then -((k : ℝ) / 4) else (k : ℝ) / 4) ≤ thetaLin u4 u5 u3 m4 c4 m5 c5 m3 c3 a ∧
      (if neg then -((k : ℝ) / 4) else (k : ℝ) / 4) ≤ thetaLin u4 u5 u3 m4 c4 m5 c5 m3 c3 b := by
      unfold thetaLin; norm_num) : 0 < thetaAux x := by
  rcases ha with ⟨ha4, ha5, ha3, hqhi, hqlo, hu4, hu5, hu3, hBq⟩; rcases hL with ⟨hLa, hLb⟩
  set M : ℝ := if neg then -((k : ℝ) / 4) else (k : ℝ) / 4
  have hpow' : u4 ^ 36 * u5 ^ 160 * u3 ^ 9 * Bq ^ 2 < Real.exp M := by
    cases neg <;> simp only [M, Bool.false_eq_true, ↓reduceIte] at hpow ⊢
    · exact lt_of_lt_of_le hpow (exp_quarter_bounds k).left
    · rw [Real.exp_neg, inv_eq_one_div, lt_div_iff₀ (Real.exp_pos _)]
      exact (mul_le_mul_of_nonneg_left (exp_quarter_bounds k).right (by positivity)).trans_lt hpow
  have hll : ∀ {c m d u : ℝ}, x ≠ c → 0 < u → |a - c| ≤ m * a + d ∧ |b - c| ≤ m * b + d →
      Real.log |x - c| ≤ (m * x + d) / u - 1 + Real.log u := fun {c m d u} hne hu ⟨ha, hb⟩ => by
    have hx : |x - c| ≤ m * x + d := by
      rw [abs_le] at ha hb ⊢; constructor
      · by_cases h : 0 ≤ m + 1 <;> nlinarith only [hax, hxb, ha.left, hb.left, h]
      · by_cases h : 0 ≤ 1 - m <;> nlinarith only [hax, hxb, ha.right, hb.right, h]
    have h1 := Real.log_le_sub_one_of_pos (div_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) hu)
    rw [Real.log_div (abs_ne_zero.mpr (sub_ne_zero.mpr hne)) hu.ne'] at h1
    linarith [div_le_div_of_nonneg_right hx hu.le]
  rcases hh with ⟨h4, h5, h3, hq⟩
  have hl4 := hll h4 hu4 ha4; have hl5 := hll h5 hu5 ha5; have hl3 := hll h3 hu3 ha3
  have hlq : Real.log |x ^ 2 - 7 * x + 9| ≤ Real.log Bq := by
    refine Real.log_le_log (abs_pos.mpr hq) (abs_le.mpr ⟨?_, ?_⟩)
    · rcases hqlo with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · nlinarith only [h, sq_nonneg (x - 7 / 2)]
      · nlinarith only [hxb, h1, h2]
      · nlinarith only [hax, h1, h2]
    · have hmul := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hax) (sub_nonpos.mpr hxb)
      by_cases h : 0 ≤ a + b - 7 <;> nlinarith only [hax, hxb, hqhi.left, hqhi.right, h, hmul]
  have hlp : 36 * Real.log u4 + 160 * Real.log u5 + 9 * Real.log u3 + 2 * Real.log Bq < M := by
    have hlt := Real.log_lt_log (by positivity) hpow'
    rw [Real.log_exp, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow] at hlt; push_cast at hlt; linarith
  have hLx : M ≤ thetaLin u4 u5 u3 m4 c4 m5 c5 m3 c3 x := by
    set sl := -120 - (36 * (m4 / u4) + 160 * (m5 / u5) + 9 * (m3 / u3))
    set ic := 120 * (23 / 6) - (36 * (c4 / u4 - 1) + 160 * (c5 / u5 - 1) + 9 * (c3 / u3 - 1))
    have hf : ∀ y, thetaLin u4 u5 u3 m4 c4 m5 c5 m3 c3 y = sl * y + ic := fun y => by
      simp only [thetaLin, sl, ic]; ring
    rw [hf a] at hLa; rw [hf b] at hLb; rw [hf x]
    by_cases hsl : 0 ≤ sl <;> nlinarith only [hax, hxb, hLa, hLb, hsl]
  unfold thetaAux; unfold thetaLin at hLx; linarith only [hl4, hl5, hl3, hlq, hlp, hLx]

/-- `Θ(x) > 0` on `[0, 663 / 125] ⊇ [0, (76 / 33) ^ 2]` away from the singularities. -/
private lemma theta_pos {x : ℝ} (hx0 : 0 ≤ x) (hhi : x ≤ 663 / 125)
    (h4 : x ≠ 4) (h5 : x ≠ 5) (h3 : x ≠ 3) (hq : x ^ 2 - 7 * x + 9 ≠ 0) : 0 < thetaAux x := by
  have hh := And.intro h4 (And.intro h5 (And.intro h3 hq))
  by_cases h1 : x ≤ 23 / 10
  · exact theta_cert hx0 h1 hh (43/20) (63/20) (23/20) 9 (-1) 4 (-1) 5 (-1) 3 false 871
  push Not at h1; by_cases h2 : x ≤ 3
  · exact theta_cert h1.le h2 hh (27/20) (47/20) (7/20) 3 (-1) 4 (-1) 5 (-1) 3 false 567
  push Not at h2; by_cases h3' : x ≤ 67 / 20
  · exact theta_cert h2.le h3' hh (7/10) (17/10) (3/10) (13/4) (-1) 4 (-1) 5 1 (-3) false 255
  push Not at h3'; by_cases h4' : x ≤ 37 / 10
  · exact theta_cert h3'.le h4' hh (3/5) (8/5) (2/5) (13/4) (-1) 4 (-1) 5 1 (-3) false 204
  push Not at h4'; by_cases h5' : x ≤ 89 / 20
  · exact theta_cert h4'.le h5' hh (9/20) (23/20) (17/20) (13/4) 0 (9/20) (-1) 5 1 (-3) true 14
  push Not at h5'; by_cases h6' : x ≤ 5
  · exact theta_cert h5'.le h6' hh (11/20) (9/20) (31/20) (47/20) 1 (-4) (-1) 5 1 (-3) true 410
  push Not at h6'; by_cases h7 : x ≤ 529 / 100
  · exact theta_cert h6'.le h7 hh (5/4) (1/4) (9/4) 1 1 (-4) 1 (-5) 1 (-3) true 807
  push Not at h7
  exact theta_cert h7.le hhi hh (13/10) (3/10) (23/10) (1/20) 1 (-4) 1 (-5) 1 (-3) true 715

/-- A totally real algebraic integer root of `x² ∓ x - 3` (a conjugate of `±(1 + √13) / 2`) has
normalized trace `7 / 2`. -/
private lemma normTrace_of_quad_pm_three {β : ℂ} (hint : IsIntegral ℤ β) (htr : IsTotallyReal β)
    (s : ℤ) (hs : s = 1 ∨ s = -1) (hquad : β ^ 2 - (s : ℂ) * β - 3 = 0) : normTrace β = 7 / 2 := by
  have hβ := htr.isAlgebraic; let P : ℚ[X] := X ^ 2 - C (s : ℚ) * X - C 3
  have hdvd : minpoly ℚ β ∣ P := minpoly.dvd ℚ β (by simp [P, hquad])
  have hsub : conjFinset β ⊆ {β, (s : ℂ) - β} := fun z hz => by
    rcases hdvd with ⟨q, hq⟩
    have hr : z ^ 2 - (s : ℂ) * z - 3 = 0 := by
      simpa [P, (mem_rootSet.mp ((mem_conjFinset_iff hβ).mp hz)).right] using congrArg (aeval z) hq
    rcases mul_eq_zero.mp (show (z - β) * (z - ((s : ℂ) - β)) = 0 by linear_combination hr - hquad)
      with h1 | h2 <;> simp [sub_eq_zero.mp ‹_›]
  have hcard_ge : 2 ≤ (conjFinset β).card := by
    rw [card_conjFinset hβ]; by_contra hlt
    have hdeg1 : (minpoly ℚ β).natDegree = 1 := by
      have := minpoly.natDegree_pos hβ.isIntegral; omega
    have hdegZ : (minpoly ℤ β).natDegree = 1 := by
      have h := congr_arg natDegree (minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint)
      rwa [natDegree_map_eq_of_injective (algebraMap ℤ ℚ).injective_int, hdeg1, eq_comm] at h
    have hmonZ := minpoly.monic hint
    have heq := eq_X_add_C_of_degree_le_one (p := minpoly ℤ β)
      (by rw [degree_eq_natDegree hmonZ.ne_zero, hdegZ]; exact le_refl _)
    rw [show (minpoly ℤ β).coeff 1 = 1 from hdegZ ▸ hmonZ.coeff_natDegree, map_one, one_mul] at heq
    have hroot := minpoly.aeval ℤ β; rw [heq, map_add, aeval_X, aeval_C] at hroot
    set m : ℤ := -((minpoly ℤ β).coeff 0)
    have hZ : m ^ 2 - s * m - 3 = 0 := by
      rw [show β = (m : ℂ) by rw [Int.cast_neg]; exact eq_neg_of_add_eq_zero_left hroot] at hquad
      exact_mod_cast hquad
    have ⟨_, _⟩ : -2 ≤ m ∧ m ≤ 2 := by rcases hs with rfl | rfl <;> constructor <;> nlinarith
    rcases hs with rfl | rfl <;> interval_cases m <;> norm_num at hZ
  have hne : β ≠ (s : ℂ) - β := fun heq => by
    have : (conjFinset β).card ≤ 1 := (card_le_card (t := {β}) fun z hz => by
      have := hsub hz; rw [← heq] at this; simpa using this).trans (by simp)
    omega
  have him := htr.im_eq_zero
  have hre : β.re ^ 2 - (s : ℝ) * β.re - 3 = 0 := ofReal_eq_zero.mp (by
    push_cast; rwa [← show β = (β.re : ℂ) from Complex.ext rfl (by simp [him])])
  rw [normTrace_of_isAlgebraic hβ,
    eq_of_subset_of_card_le hsub (by rw [card_pair hne]; exact hcard_ge),
    sum_pair hne, card_pair hne,
    (by rw [← normSq_eq_norm_sq, normSq_apply, him]; ring : ‖β‖ ^ 2 = β.re ^ 2),
    (by rw [← normSq_eq_norm_sq, normSq_apply, sub_re, sub_im, intCast_re, intCast_im, him]; ring
      : ‖(s : ℂ) - β‖ ^ 2 = ((s : ℝ) - β.re) ^ 2)]
  rcases hs with rfl | rfl <;> push_cast at hre ⊢ <;> nlinarith

/-- **Lemma 5.1.1.** If `β` is a totally real algebraic integer with `house β < 76 / 33`, then
`β ^ 2 = 4`, or `β ^ 2 = 5`, or `normTrace β < 23 / 6`. -/
theorem normTrace_lt_of_house_lt {β : ℂ} (hint : IsIntegral ℤ β) (htr : IsTotallyReal β)
    (hhouse : house β < 76 / 33) : β ^ 2 = 4 ∨ β ^ 2 = 5 ∨ normTrace β < 23 / 6 := by
  by_cases h4 : β ^ 2 = 4; · exact Or.inl h4
  by_cases h5 : β ^ 2 = 5; · exact Or.inr (Or.inl h5)
  right; right; have hβ := htr.isAlgebraic
  by_cases h3 : β ^ 2 = 3
  · rw [normTrace_of_isAlgebraic hβ]
    have ⟨q, hq⟩ : minpoly ℚ β ∣ (X ^ 2 - 3 : ℚ[X]) := minpoly.dvd ℚ β (by simp [h3, map_ofNat])
    rw [show ∑ z ∈ conjFinset β, ‖z‖ ^ 2 = ∑ _z ∈ conjFinset β, (3 : ℝ) from
      sum_congr rfl fun z hz => by
        simpa [sub_eq_zero.mp (by
          simpa [map_ofNat, (mem_rootSet.mp ((mem_conjFinset_iff hβ).mp hz)).right]
            using congr_arg (aeval z) hq)] using (norm_pow z 2).symm,
      sum_const, nsmul_eq_mul,
      mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (conjFinset_nonempty hβ).card_pos.ne')]; norm_num
  by_cases hq : β ^ 4 - 7 * β ^ 2 + 9 = 0
  · rcases mul_eq_zero.mp (show (β ^ 2 - β - 3) * (β ^ 2 + β - 3) = 0 by linear_combination hq)
      with h1 | h2
    · linarith [normTrace_of_quad_pm_three hint htr 1 (Or.inl rfl) (by simpa using h1)]
    · linarith [normTrace_of_quad_pm_three hint htr (-1) (Or.inr rfl)
        (by push_cast; linear_combination h2)]
  by_contra hge; push Not at hge
  have hsum_neg : ∑ z ∈ conjFinset β, (23 / 6 - ‖z‖ ^ 2) ≤ 0 := by
    rw [normTrace_of_isAlgebraic hβ,
      le_div_iff₀ (Nat.cast_pos.mpr (conjFinset_nonempty hβ).card_pos)] at hge
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_comm]; linarith
  have hreal_sq : ∀ z ∈ conjFinset β, z = (z.re : ℂ) ∧ ‖z‖ ^ 2 = z.re ^ 2 := fun z hz => by
    have him := htr.conj_im_eq_zero ((mem_conjFinset_iff hβ).mp hz)
    exact ⟨Complex.ext rfl (by simp [him]), by rw [← normSq_eq_norm_sq, normSq_apply, him]; ring⟩
  have hpoly : ∀ (P : ℤ[X]) (f : ℝ → ℝ), aeval β P ≠ 0 →
      (∀ z ∈ conjFinset β, aeval z P = (f (‖z‖ ^ 2) : ℂ)) →
      (∀ z ∈ conjFinset β, f (‖z‖ ^ 2) ≠ 0) ∧
      0 ≤ ∑ z ∈ conjFinset β, Real.log |f (‖z‖ ^ 2)| := fun P f hPne hf => by
    have hne : ∀ z ∈ conjFinset β, f (‖z‖ ^ 2) ≠ 0 := fun z hz h0 => by
      have hdvd := minpoly.dvd ℚ z (show aeval z (P.map (algebraMap ℤ ℚ)) = 0 by
        rw [aeval_map_algebraMap, hf z hz, h0, ofReal_zero])
      rw [← (isGaloisConjugate_iff.mp
        ((isGaloisConjugate_iff_mem_rootSet hβ).mpr ((mem_conjFinset_iff hβ).mp hz))).right] at hdvd
      rcases hdvd with ⟨q, hqP⟩
      exact hPne (by rw [← aeval_map_algebraMap ℚ, hqP, map_mul, minpoly.aeval, zero_mul])
    refine ⟨hne, by
      have hlog := Real.log_nonneg (show 1 ≤ ∏ z ∈ conjFinset β, |f (‖z‖ ^ 2)| by
        rw [← prod_congr rfl fun z hz => show ‖aeval z P‖ = |f (‖z‖ ^ 2)| by
          rw [hf z hz, Complex.norm_real, Real.norm_eq_abs]]
        exact prod_conjFinset_aeval_norm_ge_one hint P hPne)
      rwa [Real.log_prod fun z hz => abs_ne_zero.mpr (hne z hz)] at hlog⟩
  have hsub : ∀ (c : ℤ), β ^ 2 ≠ (c : ℂ) → (∀ z ∈ conjFinset β, ‖z‖ ^ 2 ≠ (c : ℝ)) ∧
      0 ≤ ∑ z ∈ conjFinset β, Real.log |‖z‖ ^ 2 - (c : ℝ)| := fun c hc => by
    obtain ⟨hne, hlg⟩ := hpoly (X ^ 2 - C c) (· - (c : ℝ)) (by simpa [sub_eq_zero] using hc)
      fun z hz => by
        rcases hreal_sq z hz with ⟨hz_eq, hns⟩
        rw [map_sub, map_pow, aeval_X, aeval_C, eq_intCast, hns, hz_eq, ofReal_re]; push_cast; ring
    exact ⟨fun z hz => sub_ne_zero.mp (hne z hz), hlg⟩
  obtain ⟨hne4, hlg4⟩ := hsub 4 (by simpa using h4)
  obtain ⟨hne5, hlg5⟩ := hsub 5 (by simpa using h5)
  obtain ⟨hne3, hlg3⟩ := hsub 3 (by simpa using h3)
  obtain ⟨hneq, hlgq⟩ := hpoly (X ^ 4 - 7 * X ^ 2 + 9) (fun x => x ^ 2 - 7 * x + 9)
    (by simp [map_ofNat, hq]) fun z hz => by
      rcases hreal_sq z hz with ⟨hz_eq, hns⟩
      rw [map_add, map_sub, map_mul, map_pow, map_pow, aeval_X, map_ofNat, map_ofNat, hns, hz_eq,
        ofReal_re]; push_cast; ring
  have hsum_theta_pos : 0 < ∑ z ∈ conjFinset β, thetaAux (‖z‖ ^ 2) :=
    sum_pos (fun z hz => theta_pos (sq_nonneg _) (by
        have := pow_le_pow_left₀ (norm_nonneg z)
          ((norm_le_house hβ ((mem_conjFinset_iff hβ).mp hz)).trans hhouse.le) 2
        linarith [show (76 / 33 : ℝ) ^ 2 ≤ 663 / 125 by norm_num])
      (by simpa using hne4 z hz) (by simpa using hne5 z hz) (by simpa using hne3 z hz)
      (hneq z hz)) (conjFinset_nonempty hβ)
  simp only [thetaAux, sum_sub_distrib, sum_add_distrib, ← mul_sum] at hsum_theta_pos
  rw [sum_sub_distrib] at hsum_neg; simp only [Int.cast_ofNat] at hlg4 hlg5 hlg3; linarith

/-! ### Galois restriction, character orthogonality, and Lemma 5.2.1 -/

/-- The automorphism `cHom N u` preserves `ℚ(ζ_N)`. -/
lemma cyclotomicRingHom_mem {N : ℕ} [NeZero N] (u : (ZMod N)ˣ) {x : ℂ}
    (hx : x ∈ cyclotomicIntermediateField N) :
    cyclotomicRingHom N u x ∈ cyclotomicIntermediateField N := by
  rw [cyclotomicRingHom_apply, cyclotomicRingEquiv_coe N u ⟨x, hx⟩]
  exact (cyclotomicSubfieldAut N u ⟨x, hx⟩).property

/-- `cHom N 1` is the identity on `ℚ(ζ_N)`. -/
lemma cyclotomicRingHom_one_apply {N : ℕ} [NeZero N] {x : ℂ}
    (hx : x ∈ cyclotomicIntermediateField N) : cyclotomicRingHom N 1 x = x := by
  rw [cyclotomicRingHom_apply, cyclotomicRingEquiv_coe N 1 ⟨x, hx⟩]; simp [cyclotomicSubfieldAut]

private lemma pow_eq_pow_of_modEq_local {n a b : ℕ} {z : ℂ} (h : a ≡ b [MOD n])
    (hz : z ^ n = 1) : z ^ a = z ^ b := by
  have h1 : ∀ k : ℕ, z ^ k = z ^ (k % n) := fun k => by
    conv_lhs => rw [← Nat.div_add_mod k n]; rw [pow_add, pow_mul, hz, one_pow, one_mul]
  rw [h1 a, h1 b, h]

/-- If `M ∣ N` and `u : (ZMod N)ˣ`, `v : (ZMod M)ˣ` agree modulo `M`, then `cHom N u` and
`cHom M v` agree on `ℚ(ζ_M)`. -/
lemma cyclotomicRingHom_eq_of_dvd {M N : ℕ} [NeZero M] [NeZero N] (hdvd : M ∣ N)
    (u : (ZMod N)ˣ) (v : (ZMod M)ˣ) (hmod : (u : ZMod N).val ≡ (v : ZMod M).val [MOD M])
    {x : ℂ} (hx : x ∈ cyclotomicIntermediateField M) :
    cyclotomicRingHom N u x = cyclotomicRingHom M v x := by
  let S : IntermediateField ℚ ℂ :=
    { carrier := {y : ℂ | cHom N u y = cHom M v y}
      add_mem' := fun ha hb => by change _ = _; rw [map_add, map_add, ha, hb]
      mul_mem' := fun ha hb => by change _ = _; rw [map_mul, map_mul, ha, hb]
      zero_mem' := by simp
      one_mem' := by simp
      inv_mem' := fun {a} ha => by change _ = _; rw [map_inv₀, map_inv₀, ha]
      algebraMap_mem' := fun _ => by simp }
  exact (cyclotomicIntermediateField_le_iff (F := S).mpr fun z _ hzM => by
    have hzN : z ^ N = 1 := by rcases hdvd with ⟨k, rfl⟩; rw [pow_mul, hzM, one_pow]
    change cHom N u z = cHom M v z -- unfold S carrier membership
    rw [cyclotomicRingHom_apply_of_pow_eq_one u hzN, cyclotomicRingHom_apply_of_pow_eq_one v hzM]
    exact pow_eq_pow_of_modEq_local hmod hzM) hx

/-- If `M ∣ N` and `u ≡ 1` modulo `M`, then `cHom N u` fixes `ℚ(ζ_M)` pointwise. -/
lemma cyclotomicRingHom_eq_self_of_mod_one {M N : ℕ} [NeZero M] [NeZero N] (hdvd : M ∣ N)
    (u : (ZMod N)ˣ) (hmod : (u : ZMod N).val ≡ 1 [MOD M])
    {x : ℂ} (hx : x ∈ cyclotomicIntermediateField M) : cyclotomicRingHom N u x = x := by
  have hval : ((1 : (ZMod M)ˣ) : ZMod M).val ≡ 1 [MOD M] := by
    rw [← ZMod.natCast_eq_natCast_iff]; simp
  rw [cyclotomicRingHom_eq_of_dvd hdvd u 1 (hmod.trans hval.symm) hx]; exact
      cyclotomicRingHom_one_apply hx

/-- On `ℚ(ζ_N)`, `cHom N (u₁ * u₂)` is the composition of `cHom N u₁` and `cHom N u₂`. -/
lemma cyclotomicRingHom_mul_apply {N : ℕ} [NeZero N] (u₁ u₂ : (ZMod N)ˣ)
    {x : ℂ} (hx : x ∈ cyclotomicIntermediateField N) :
    cyclotomicRingHom N (u₁ * u₂) x = cyclotomicRingHom N u₁ (cyclotomicRingHom N u₂ x) := by
  have hmem₂ := cyclotomicRingHom_mem u₂ hx
  rw [cyclotomicRingHom_apply, cyclotomicRingEquiv_coe N (u₁ * u₂) ⟨x, hx⟩,
    cyclotomicRingHom_apply, cyclotomicRingEquiv_coe N u₁ ⟨cHom N u₂ x, hmem₂⟩]
  have hsub : (⟨cHom N u₂ x, hmem₂⟩ : CF N) = cyclotomicSubfieldAut N u₂ ⟨x, hx⟩ :=
    Subtype.ext (show cHom N u₂ x = _ by
      rw [cyclotomicRingHom_apply]; exact cyclotomicRingEquiv_coe N u₂ ⟨x, hx⟩)
  rw [hsub, show cyclotomicSubfieldAut N (u₁ * u₂) =
      cyclotomicSubfieldAut N u₁ * cyclotomicSubfieldAut N u₂ from
    map_mul (cyclotomicGalEquivUnitsZMod N).symm u₁ u₂]; rfl

/-- On `ℚ(ζ_N)`, the automorphisms `cHom N u` commute with complex conjugation. -/
lemma cyclotomicRingHom_comm_star {N : ℕ} [NeZero N] (u : (ZMod N)ˣ)
    {x : ℂ} (hx : x ∈ cyclotomicIntermediateField N) :
    star (cyclotomicRingHom N u x) = cyclotomicRingHom N u (star x) := by
  rw [← cyclotomicRingHom_neg_one_eq_star hx, ← cyclotomicRingHom_neg_one_eq_star
      (cyclotomicRingHom_mem u hx),
    ← cyclotomicRingHom_mul_apply (-1) u hx, ← cyclotomicRingHom_mul_apply u (-1) hx, mul_comm]

/-- Orthogonality: for `ξ` a primitive `q`-th root of unity, `∑ t < q, ξ ^ (t * d)` is `q` if
`q ∣ d` and `0` otherwise. -/
private lemma sum_zpow_primitive_root {q : ℕ} {ξ : ℂ} (hξ : IsPrimitiveRoot ξ q) (d : ℤ) :
    ∑ t : Fin q, ξ ^ ((t.val : ℤ) * d) = if (q : ℤ) ∣ d then (q : ℂ) else 0 := by
  simp_rw [show ∀ t : Fin q, ξ ^ ((t.val : ℤ) * d) = (ξ ^ d) ^ t.val from
    fun t => by rw [mul_comm, zpow_mul, zpow_natCast]]
  have h1_iff : ξ ^ d = 1 ↔ (q : ℤ) ∣ d := hξ.zpow_eq_one_iff_dvd d; split_ifs with hdvd
  · rw [h1_iff.mpr hdvd]; simp
  · have hpow : (ξ ^ d) ^ q = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hξ.pow_eq_one, one_zpow]
    have hmul := geom_sum_mul (ξ ^ d) q; rw [hpow, sub_self] at hmul
    rw [Fin.sum_univ_eq_sum_range (fun t => (ξ ^ d) ^ t) q,
      (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr (mt h1_iff.mp hdvd))]

private lemma dft_inversion {q : ℕ} (hq : 0 < q) {ξ : ℂ} (hξ : IsPrimitiveRoot ξ q)
    {S : Finset ℤ} (hS : ∀ i ∈ S, ∀ j ∈ S, (q : ℤ) ∣ (i - j) → i = j)
    (c : ℤ → ℂ) {i₀ : ℤ} (hi₀ : i₀ ∈ S) :
    ∑ t : Fin q, ξ ^ (-((t.val : ℤ) * i₀)) * (∑ i ∈ S, c i * ξ ^ ((t.val : ℤ) * i)) =
      (q : ℂ) * c i₀ := by
  simp_rw [mul_sum]; rw [sum_comm]
  trans ∑ i ∈ S, c i * ∑ t : Fin q, ξ ^ ((t.val : ℤ) * (i - i₀))
  · refine sum_congr rfl fun i _ => ?_; rw [mul_sum]; refine sum_congr rfl fun t _ => ?_
    rw [show ξ ^ ((t.val : ℤ) * (i - i₀)) = ξ ^ (-((t.val : ℤ) * i₀)) * ξ ^ ((t.val : ℤ) * i) by
      rw [← zpow_add₀ (hξ.ne_zero hq.ne')]; congr 1; ring]; ring
  rw [sum_eq_single i₀ (fun i hi hne => by
      rw [sum_zpow_primitive_root hξ (i - i₀)]
      simp [show ¬ (q : ℤ) ∣ (i - i₀) from fun hd => hne (hS i hi i₀ hi₀ hd)])
    (fun h => absurd hi₀ h), sub_self, sum_zpow_primitive_root hξ 0]
  simp only [dvd_zero, ↓reduceIte]; ring

private lemma sum_norm_sq_dft {q : ℕ} (hq : 0 < q) {ξ : ℂ} (hξ : IsPrimitiveRoot ξ q)
    {S : Finset ℤ} (hS : ∀ i ∈ S, ∀ j ∈ S, (q : ℤ) ∣ (i - j) → i = j) (c : ℤ → ℂ) :
    ∑ t : Fin q, ‖∑ i ∈ S, c i * ξ ^ ((t.val : ℤ) * i)‖ ^ 2 = (q : ℝ) * ∑ i ∈ S, ‖c i‖ ^ 2 := by
  have hξr : IsRootOfUnity ξ := isRootOfUnity_iff.mpr ⟨q, hq, hξ.pow_eq_one⟩; apply ofReal_injective
  simp only [ofReal_sum, ofReal_mul, ofReal_natCast, norm_sq_coe_eq_mul_star, star_sum, sum_mul,
    mul_sum, star_mul', star_zpow₀, hξr.star_eq_inv, inv_zpow, ← zpow_neg]; rw [sum_comm]
  trans ∑ j ∈ S, ∑ i ∈ S, c i * star (c j) * ∑ t : Fin q, ξ ^ ((t.val : ℤ) * (i - j))
  · refine sum_congr rfl fun j _ => ?_; rw [sum_comm]; refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]; refine sum_congr rfl fun t _ => ?_
    rw [show ξ ^ ((t.val : ℤ) * (i - j)) = ξ ^ ((t.val : ℤ) * i) * ξ ^ (-((t.val : ℤ) * j)) by
      rw [← zpow_add₀ hξr.ne_zero]; congr 1; ring]; ring
  rw [sum_comm]; refine sum_congr rfl fun i hi => ?_
  rw [sum_eq_single i (fun j hj hji => by
      rw [sum_zpow_primitive_root hξ (i - j)]
      simp [show ¬ (q : ℤ) ∣ (i - j) from fun hd => hji (hS i hi j hj hd).symm])
    (fun h => absurd hi h), sub_self, sum_zpow_primitive_root hξ 0]
  simp only [dvd_zero, ↓reduceIte]; ring

private lemma not_dvd_fin_sub {p : ℕ} {i j : Fin p} (hne : i ≠ j) :
    ¬ (p : ℤ) ∣ ((i.val : ℤ) - (j.val : ℤ)) := fun ⟨c, hc⟩ => by
  have : (i.val : ℤ) < p ∧ (j.val : ℤ) < p := ⟨Nat.cast_lt.mpr i.isLt, Nat.cast_lt.mpr j.isLt⟩
  have : (i.val : ℤ) - (j.val : ℤ) = 0 := by rw [hc, (by nlinarith : c = 0), mul_zero]
  exact hne (Fin.ext (by omega))

private def finCastSet (p : ℕ) : Finset ℤ := univ.image (fun i : Fin p => (i.val : ℤ))

private def finExt {p : ℕ} (f : Fin p → ℂ) (k : ℤ) : ℂ :=
  if h : 0 ≤ k ∧ k.toNat < p then f ⟨k.toNat, h.right⟩ else 0

private lemma finExt_val {p : ℕ} (f : Fin p → ℂ) (i : Fin p) : finExt f (i.val : ℤ) = f i := by
  simp [finExt, i.isLt]

private lemma sum_finCastSet {α : Type*} [AddCommMonoid α] {p : ℕ} (g : ℤ → α) :
    ∑ i ∈ finCastSet p, g i = ∑ i : Fin p, g (i.val : ℤ) :=
  sum_image fun _ _ _ _ h => Fin.ext (Int.ofNat.inj h)

private lemma finCastSet_inj (p : ℕ) :
    ∀ i ∈ finCastSet p, ∀ j ∈ finCastSet p, (p : ℤ) ∣ (i - j) → i = j := fun i hi j hj hd => by
  rcases mem_image.mp hi with ⟨a, _, rfl⟩; rcases mem_image.mp hj with ⟨b, _, rfl⟩
  exact not_not.mp fun hne =>
    not_dvd_fin_sub (fun h => hne (congr_arg (fun x : Fin p => (x.val : ℤ)) h)) hd

private lemma coprime_one_add_mul {q M : ℕ} (hprime : ∀ r : ℕ, r.Prime → r ∣ q → r ∣ M) (t : ℕ) :
    Nat.Coprime (1 + t * M) (q * M) := by
  rw [Nat.coprime_mul_iff_right]; refine ⟨?_, by rw [Nat.coprime_comm]; simp [add_comm]⟩
  by_contra hnot; obtain ⟨r, hrp, hr1, hrq⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnot
  exact hrp.not_dvd_one ((Nat.dvd_add_left (dvd_mul_of_dvd_right (hprime r hrp hrq) t)).mp hr1)

private lemma totient_mul_of_prime_dvd {q M : ℕ} (hM : 0 < M)
    (hprime : ∀ r : ℕ, r.Prime → r ∣ q → r ∣ M) : (q * M).totient = q * M.totient := by
  rw [mul_comm q M, mul_comm q M.totient]
  exact Nat.totient_mul_of_primeFactors_subset fun r hr => by
    rw [Nat.mem_primeFactors] at hr ⊢; exact ⟨hr.left, hprime r hr.left hr.right.left, hM.ne'⟩

private def case2_ker {q M : ℕ} (hprime : ∀ r : ℕ, r.Prime → r ∣ q → r ∣ M)
    (t : Fin q) : (ZMod (q * M))ˣ :=
  ZMod.unitOfCoprime (1 + t.val * M) (coprime_one_add_mul hprime t.val)

private lemma case2_ker_modEq {q M : ℕ} [NeZero (q * M)]
    (hprime : ∀ r : ℕ, r.Prime → r ∣ q → r ∣ M) (t : Fin q) :
    (case2_ker hprime t : ZMod (q * M)).val ≡ 1 + t.val * M [MOD q * M] ∧
    (case2_ker hprime t : ZMod (q * M)).val ≡ 1 [MOD M] := by
  have hN : (case2_ker hprime t : ZMod (q * M)).val ≡ 1 + t.val * M [MOD q * M] := by
    rw [← ZMod.natCast_eq_natCast_iff]; simp [case2_ker, ZMod.coe_unitOfCoprime]
  exact ⟨hN, (hN.of_dvd (dvd_mul_left M q)).trans (by rw [Nat.ModEq, Nat.add_mul_mod_self_right])⟩

private lemma case2_ker_apply_sum {q M : ℕ} [NeZero M] [NeZero (q * M)]
    (hprime : ∀ r : ℕ, r.Prime → r ∣ q → r ∣ M) {ζ : ℂ} (hζN : ζ ^ (q * M) = 1)
    {S : Finset ℤ} {α : ℤ → ℂ} (hα : ∀ i ∈ S, α i ∈ CF M) (t : Fin q) :
    cHom (q * M) (case2_ker hprime t) (∑ i ∈ S, α i * ζ ^ i) =
      ∑ i ∈ S, α i * ζ ^ i * (ζ ^ M) ^ ((t.val : ℤ) * i) := by
  obtain ⟨hN, hM⟩ := case2_ker_modEq hprime t; rw [map_sum]; refine sum_congr rfl fun i hi => ?_
  rw [map_mul, cyclotomicRingHom_eq_self_of_mod_one (dvd_mul_left M q) _ hM (hα i hi), map_zpow₀,
    cyclotomicRingHom_apply_of_modEq _ hζN hN, pow_add, pow_one, mul_zpow,
    show (ζ ^ (t.val * M)) ^ i = (ζ ^ M) ^ ((t.val : ℤ) * i) by -- rewrite zpow exponent
      rw [mul_comm t.val M, pow_mul, ← zpow_natCast (ζ ^ M), ← zpow_mul], mul_assoc]

private lemma case2_setup {p m M : ℕ} (hp : p.Prime) (hm : 2 ≤ m)
    (hpM : p ∣ M) (hp2M : ¬ p ^ 2 ∣ M) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (p ^ m)) :
    (∀ r : ℕ, r.Prime → r ∣ p ^ (m - 1) → r ∣ M) ∧
    ζ ^ (p ^ (m - 1) * M) = 1 ∧ IsPrimitiveRoot (ζ ^ M) (p ^ (m - 1)) := by
  rcases hpM with ⟨M', rfl⟩
  have hm_eq : p ^ m = p * p ^ (m - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  refine ⟨fun r hrp hrd => (Nat.prime_dvd_prime_iff_eq hrp hp).mp (hrp.dvd_of_dvd_pow hrd) ▸
      dvd_mul_right p M', by
    rw [show p ^ (m - 1) * (p * M') = p ^ m * M' by rw [hm_eq]; ring, pow_mul, hζ.pow_eq_one,
      one_pow], ?_⟩
  have h1 := hζ.pow_of_dvd hp.ne_zero (by rw [hm_eq]; exact dvd_mul_right p _)
  rw [hm_eq, Nat.mul_div_cancel_left _ hp.pos] at h1; rw [pow_mul]; exact h1.pow_of_coprime M'
    ((hp.coprime_iff_not_dvd.mpr fun ⟨k, hk⟩ => hp2M ⟨k, by rw [hk]; ring⟩).symm.pow_right _)

/-- Uniqueness of the expansion `β = ∑ i ∈ S, α i * ζ ^ i` with `α i ∈ ℚ(ζ_M)`, when every prime
factor of `q` divides `M`, `ζ ^ M` is a primitive `q`-th root of unity, and the elements of `S`
are pairwise incongruent modulo `q` (Section 5.2). -/
theorem cyclotomic_decomp_unique {q M : ℕ} (hq : 0 < q) (hM : 0 < M)
    (hprime : ∀ r : ℕ, r.Prime → r ∣ q → r ∣ M)
    {ζ : ℂ} (hζN : ζ ^ (q * M) = 1) (hζprim : IsPrimitiveRoot (ζ ^ M) q)
    {S : Finset ℤ} (hS_inj : ∀ i ∈ S, ∀ j ∈ S, (q : ℤ) ∣ (i - j) → i = j)
    {α γ : ℤ → ℂ} (hα : ∀ i ∈ S, α i ∈ cyclotomicIntermediateField M)
    (hγ : ∀ i ∈ S, γ i ∈ cyclotomicIntermediateField M)
    (heq : ∑ i ∈ S, α i * ζ ^ i = ∑ i ∈ S, γ i * ζ ^ i) : ∀ i ∈ S, α i = γ i := by
  have hNpos := Nat.mul_pos hq hM; have : NeZero M := ⟨hM.ne'⟩; have : NeZero (q * M) := ⟨hNpos.ne'⟩
  have hζ_ne : ζ ≠ 0 := fun h0 => zero_ne_one (by rwa [h0, zero_pow hNpos.ne'] at hζN)
  have hdiff : ∑ i ∈ S, (α i - γ i) * ζ ^ i = 0 := by
    simp_rw [sub_mul, sum_sub_distrib, heq, sub_self]
  intro i₀ hi₀; have hinv := dft_inversion hq hζprim hS_inj (fun i => (α i - γ i) * ζ ^ i) hi₀
  rw [sum_eq_zero fun t _ => by
      rw [← case2_ker_apply_sum hprime hζN (fun i hi => sub_mem (hα i hi) (hγ i hi)) t, hdiff,
        map_zero, mul_zero]] at hinv
  exact sub_eq_zero.mp <| ((mul_eq_zero.mp hinv.symm).resolve_left (Nat.cast_ne_zero.mpr hq.ne') |>
    mul_eq_zero.mp).resolve_right (zpow_ne_zero i₀ hζ_ne)

/-- General form of **Lemma 5.2.1**: if every prime factor of `q` divides `M`, `ζ ^ (q * M) = 1`,
`ζ ^ M` is a primitive `q`-th root of unity, the elements of `S` are pairwise incongruent modulo
`q`, and `α i ∈ ℚ(ζ_M)`, then `normTrace (∑ i ∈ S, α i * ζ ^ i) = ∑ i ∈ S, normTrace (α i)`. -/
theorem normTrace_sum_mul_zpow_of_primeFactors_dvd {q M : ℕ} (hq : 0 < q) (hM : 0 < M)
    (hprime : ∀ r : ℕ, r.Prime → r ∣ q → r ∣ M)
    {ζ : ℂ} (hζN : ζ ^ (q * M) = 1) (hζprim : IsPrimitiveRoot (ζ ^ M) q)
    {S : Finset ℤ} (hS_inj : ∀ i ∈ S, ∀ j ∈ S, (q : ℤ) ∣ (i - j) → i = j)
    {α : ℤ → ℂ} (hα : ∀ i ∈ S, α i ∈ cyclotomicIntermediateField M) :
    normTrace (∑ i ∈ S, α i * ζ ^ i) = ∑ i ∈ S, normTrace (α i) := by
  have hNpos := Nat.mul_pos hq hM; have : NeZero M := ⟨hM.ne'⟩; have : NeZero (q * M) := ⟨hNpos.ne'⟩
  have hβ_mem : (∑ i ∈ S, α i * ζ ^ i) ∈ CF (q * M) := sum_mem fun i hi =>
    mul_mem (cyclotomicIntermediateField_le_of_dvd hNpos.ne' (dvd_mul_left M q) (hα i hi))
      (zpow_mem (mem_cyclotomicIntermediateField_of_pow_eq_one hζN) i)
  rw [normTrace_eq_avg_cyclotomic hβ_mem]
  let lift : (ZMod M)ˣ → (ZMod (q * M))ˣ := fun v =>
    ZMod.unitOfCoprime (v : ZMod M).val (Nat.coprime_mul_iff_right.mpr ⟨by
      by_contra hnot; obtain ⟨r, hrp, hr1, hrq⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnot
      exact hrp.not_dvd_one ((ZMod.val_coe_unit_coprime v).gcd_eq_one ▸
        Nat.dvd_gcd hr1 (hprime r hrp hrq)), ZMod.val_coe_unit_coprime v⟩)
  have hlift : ∀ v : (ZMod M)ˣ, (lift v : ZMod (q * M)).val = (v : ZMod M).val := fun v => by
    simpa only [lift, ZMod.coe_unitOfCoprime] using
      ZMod.val_natCast_of_lt (lt_of_lt_of_le (ZMod.val_lt _) (Nat.le_mul_of_pos_left M hq))
  let e : (ZMod M)ˣ × Fin q → (ZMod (q * M))ˣ := fun ⟨v, t⟩ => lift v * case2_ker hprime t
  have he_bij : Function.Bijective e := (Fintype.bijective_iff_injective_and_card e).mpr ⟨by
    rintro ⟨v₁, t₁⟩ ⟨v₂, t₂⟩ heq
    have hv_eq : v₁ = v₂ := Units.ext (by
      simpa [e, lift, case2_ker, ZMod.coe_unitOfCoprime, map_mul, map_add] using congr_arg
        (fun u : (ZMod (q * M))ˣ => ZMod.castHom (dvd_mul_left M q) (ZMod M) u) heq)
    subst hv_eq; have hkt : case2_ker hprime t₁ = case2_ker hprime t₂ := mul_left_cancel heq
    have hm := (case2_ker_modEq hprime t₁).left.symm.trans (hkt ▸ (case2_ker_modEq hprime t₂).left)
    rcases Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr hm) with ⟨k, hk⟩
    exact Prod.ext rfl (not_not.mp fun hne => not_dvd_fin_sub (Ne.symm hne)
      ⟨k, mul_right_cancel₀ (Nat.cast_ne_zero.mpr hM.ne')
        (by push_cast at hk; linear_combination hk)⟩), by
    rw [Fintype.card_prod, Fintype.card_fin, ZMod.card_units_eq_totient,
      ZMod.card_units_eq_totient, totient_mul_of_prime_dvd hM hprime, mul_comm]⟩
  have hinner : ∀ v : (ZMod M)ˣ,
      ∑ t : Fin q, ‖cHom (q * M) (e (v, t)) (∑ i ∈ S, α i * ζ ^ i)‖ ^ 2 =
        (q : ℝ) * ∑ i ∈ S, ‖cHom M v (α i)‖ ^ 2 := fun v => by
    set w := cHom (q * M) (lift v) ζ
    rw [sum_congr rfl fun t _ => by
        rw [cyclotomicRingHom_mul_apply (lift v) (case2_ker hprime t) hβ_mem,
          case2_ker_apply_sum hprime hζN hα t, map_sum, sum_congr rfl fun i hi => by
            rw [map_mul, map_mul, map_zpow₀, map_zpow₀, map_pow,
              cyclotomicRingHom_eq_of_dvd (dvd_mul_left M q) (lift v) v
                (by rw [hlift v]) (hα i hi)]],
      sum_norm_sq_dft hq ((map_pow (cHom (q * M) (lift v)) ζ M) ▸
        hζprim.map_of_injective (cHom (q * M) (lift v)).injective) hS_inj
        (fun i => cHom M v (α i) * w ^ i)]
    have hw_root : IsRootOfUnity w :=
      isRootOfUnity_iff.mpr ⟨q * M, hNpos, by rw [← map_pow, hζN, map_one]⟩
    congr 1; exact sum_congr rfl fun i _ => by rw [norm_mul, (hw_root.zpow i).norm_eq_one, mul_one]
  rw [show ∑ u : (ZMod (q * M))ˣ, ‖cHom (q * M) u (∑ i ∈ S, α i * ζ ^ i)‖ ^ 2 =
      ∑ v : (ZMod M)ˣ, ∑ t : Fin q, ‖cHom (q * M) (e (v, t)) (∑ i ∈ S, α i * ζ ^ i)‖ ^ 2 by
    rw [← Fintype.sum_prod_type']; exact (Fintype.sum_bijective e he_bij _ _ fun _ => rfl).symm]
  simp_rw [hinner, ← mul_sum]; rw [sum_comm, ZMod.card_units_eq_totient,
    totient_mul_of_prime_dvd hM hprime, Nat.cast_mul, ← ZMod.card_units_eq_totient,
    mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr hq.ne'), sum_div]
  exact sum_congr rfl fun i hi => (normTrace_eq_avg_cyclotomic (hα i hi)).symm

/-- **Lemma 5.2.1.** Let `p` be prime, `m ≥ 2`, `p` exactly dividing `M`, `ζ` a primitive
`p ^ m`-th root of unity, and `S` a set of integers pairwise incongruent modulo `p ^ (m - 1)`.
If `α i ∈ ℚ(ζ_M)` for `i ∈ S`, then
`normTrace (∑ i ∈ S, α i * ζ ^ i) = ∑ i ∈ S, normTrace (α i)`. -/
theorem normTrace_sum_mul_pow_of_sq_dvd {p m M : ℕ} (hp : p.Prime) (hm : 2 ≤ m) (hM : 0 < M)
    (hpM : p ∣ M) (hp2M : ¬ p ^ 2 ∣ M) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (p ^ m))
    {S : Finset ℤ} (hS_inj : ∀ i ∈ S, ∀ j ∈ S, ((p ^ (m - 1) : ℕ) : ℤ) ∣ (i - j) → i = j)
    {α : ℤ → ℂ} (hα : ∀ i ∈ S, α i ∈ cyclotomicIntermediateField M) :
    normTrace (∑ i ∈ S, α i * ζ ^ i) = ∑ i ∈ S, normTrace (α i) := by
  obtain ⟨hprime, hζN, hζprim⟩ := case2_setup hp hm hpM hp2M hζ
  exact normTrace_sum_mul_zpow_of_primeFactors_dvd (pow_pos hp.pos _) hM hprime hζN hζprim hS_inj hα

/-- A one-step variant of **Lemma 5.2.1**: if the prime `p` divides `M` and `α i ∈ ℚ(ζ_M)`,
then `normTrace (∑ i : Fin p, α i * ζ_{pM} ^ i) = ∑ i, normTrace (α i)`. -/
theorem normTrace_sum_mul_zeta_pow_of_dvd {p M : ℕ} (hp : p.Prime) (hM : 0 < M) (hpM : p ∣ M)
    {α : Fin p → ℂ} (hα : ∀ i : Fin p, α i ∈ cyclotomicIntermediateField M) :
    normTrace (∑ i : Fin p, α i * zeta (p * M) ^ (i : ℕ)) = ∑ i : Fin p, normTrace (α i) := by
  have hζprim : IsPrimitiveRoot (zeta (p * M) ^ M) p := by
    have h1 := (isPrimitiveRoot_zeta (Nat.mul_pos hp.pos hM)).pow_of_dvd hM.ne' (dvd_mul_left M p)
    rwa [Nat.mul_div_cancel _ hM] at h1
  rw [← (sum_finCastSet (fun i => finExt α i * zeta (p * M) ^ i)).trans
      (sum_congr rfl fun a _ => by rw [finExt_val, zpow_natCast]),
    ← (sum_finCastSet (fun i => normTrace (finExt α i))).trans
      (sum_congr rfl fun a _ => by rw [finExt_val])]
  exact normTrace_sum_mul_zpow_of_primeFactors_dvd hp.pos hM
    (fun r hrp hrd => by rwa [(Nat.prime_dvd_prime_iff_eq hrp hp).mp hrd])
    (zeta_pow_self (p * M)) hζprim (finCastSet_inj p)
    fun i hi => by rcases mem_image.mp hi with ⟨a, _, rfl⟩; rw [finExt_val]; exact hα a

/-- Every algebraic integer in `ℚ(ζ_n)` is an integer polynomial in `ζ_n`. -/
lemma exists_intPoly_aeval_zeta_eq {n : ℕ} (hn : 0 < n) {β : ℂ} (hint : IsIntegral ℤ β)
    (hmem : β ∈ cyclotomicIntermediateField n) : ∃ P : ℤ[X], β = aeval (zeta n) P := by
  have : NeZero n := ⟨hn.ne'⟩; let K := CF n
  let ζK : K := ⟨zeta n, zeta_mem_cyclotomicIntermediateField⟩
  have hprimK : IsPrimitiveRoot ζK n := IsPrimitiveRoot.of_map_of_injective
    (show IsPrimitiveRoot (K.val ζK) n from isPrimitiveRoot_zeta hn) K.val.injective
  have hIC := IsCyclotomicExtension.Rat.isIntegralClosure_adjoin_singleton (n := n) (K := K) hprimK
  obtain ⟨y, hy⟩ := hIC.isIntegral_iff.mp (isIntegral_subtype hmem hint)
  rcases (show (y : K) ∈ (aeval ζK : ℤ[X] →ₐ[ℤ] K).range by
    rw [← Algebra.adjoin_singleton_eq_range_aeval ℤ ζK]; exact y.property) with ⟨P, hP⟩
  exact ⟨P, ((congr_arg Subtype.val (hP.trans hy)).symm).trans
      (map_aeval_intPoly K.val.toRingHom ζK P)⟩

private lemma exists_integral_decomp_of_zeta_factor {q M : ℕ} (hq : 0 < q) (hM : 0 < M)
    {ζ : ℂ} (hζN : ζ ^ (q * M) = 1) {w : ℂ} (hwM : w ^ M = 1) {r : ℤ}
    (hfac : zeta (q * M) = w * ζ ^ r) {S : Finset ℤ} (hS_rep : ∀ k : ℤ, ∃ i ∈ S, (q : ℤ) ∣ (k - i))
    {β : ℂ} (hint : IsIntegral ℤ β) (hmem : β ∈ CF (q * M)) :
    ∃ α : ℤ → ℂ, (∀ i ∈ S, IsIntegral ℤ (α i) ∧ α i ∈ CF M) ∧ β = ∑ i ∈ S, α i * ζ ^ i := by
  have hNpos := Nat.mul_pos hq hM; have : NeZero M := ⟨hM.ne'⟩
  have hζ_ne : ζ ≠ 0 := fun h0 => zero_ne_one (by rwa [h0, zero_pow hNpos.ne'] at hζN)
  obtain ⟨P, hP⟩ := exists_intPoly_aeval_zeta_eq hNpos hint hmem
  choose rep hrep_mem hrep_dvd using fun k : ℕ => hS_rep ((k : ℤ) * r)
  choose quot hquot using fun k : ℕ => hrep_dvd k
  have hζqM : (ζ ^ q) ^ M = 1 := by rw [← pow_mul, hζN]
  let cf : ℕ → ℂ := fun k => (P.coeff k : ℂ) * w ^ k * (ζ ^ q) ^ (quot k)
  refine ⟨fun i => ∑ k ∈ (range (P.natDegree + 1)).filter (fun k => rep k = i), cf k,
    fun i _ => ⟨IsIntegral.sum _ fun k _ => ((isIntegral_algebraMap (x := P.coeff k)).mul
        ((isRootOfUnity_iff.mpr ⟨M, hM, hwM⟩).pow k).isIntegral).mul
        ((isRootOfUnity_iff.mpr ⟨M, hM, hζqM⟩).zpow _).isIntegral,
      sum_mem fun k _ => mul_mem (mul_mem (by simp)
        (pow_mem (mem_cyclotomicIntermediateField_of_pow_eq_one hwM) k))
        (zpow_mem (mem_cyclotomicIntermediateField_of_pow_eq_one hζqM) (quot k))⟩, ?_⟩
  rw [hP, aeval_eq_sum_range, sum_congr rfl fun k _ => show P.coeff k • zeta (q * M) ^ k =
      cf k * ζ ^ (rep k) by
    rw [zsmul_eq_mul, hfac, mul_pow, show (ζ ^ r) ^ k = (ζ ^ q) ^ (quot k) * ζ ^ (rep k) by
      rw [← zpow_natCast (ζ ^ r), ← zpow_mul, ← zpow_natCast ζ q, ← zpow_mul, ← zpow_add₀ hζ_ne]
      congr 1; linarith [hquot k]]; simp only [cf]; ring,
    ← sum_fiberwise_of_maps_to (g := rep) (t := S) (fun k _ => hrep_mem k)]
  exact sum_congr rfl fun i _ => by
    rw [sum_mul]; exact sum_congr rfl fun k hk => by rw [(mem_filter.mp hk).right]

private lemma bezout_zeta_factor {A B M q : ℕ} (hA : 0 < A) (hcop : Nat.Coprime A B)
    (hN : q * M = A * B) (hBM : B ∣ M) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ A) :
    ∃ (w : ℂ) (r : ℕ), w ^ M = 1 ∧ zeta (q * M) = w * ζ ^ (r : ℤ) := by
  have : NeZero A := ⟨hA.ne'⟩
  have hbez := Nat.gcd_eq_gcd_ab A B; rw [hcop.gcd_eq_one, Nat.cast_one] at hbez
  let a := Nat.gcdA A B; let b := Nat.gcdB A B; let zN := zeta (q * M)
  have hwM : (zN ^ ((A : ℤ) * a)) ^ M = 1 := by
    rcases hBM with ⟨c, hc⟩
    rw [← zpow_natCast, ← zpow_mul, show (A : ℤ) * a * (M : ℤ) = ((q * M : ℕ) : ℤ) * (a * c) by
      rw [hN, hc]; push_cast; ring, zpow_mul, zpow_natCast, zeta_pow_self, one_zpow]
  have huA : (zN ^ ((B : ℤ) * b)) ^ A = 1 := by
    rw [← zpow_natCast, ← zpow_mul, show (B : ℤ) * b * (A : ℤ) = ((q * M : ℕ) : ℤ) * b by
      rw [hN]; push_cast; ring, zpow_mul, zpow_natCast, zeta_pow_self, one_zpow]
  obtain ⟨r, _, hr⟩ := hζ.eq_pow_of_pow_eq_one huA
  exact ⟨zN ^ ((A : ℤ) * a), r, hwM, (show zN = zN ^ ((A : ℤ) * a) * zN ^ ((B : ℤ) * b) by
    rw [← zpow_add₀ (zeta_ne_zero _), ← hbez, zpow_one]).trans (by rw [zpow_natCast, hr])⟩

private lemma exists_fin_decomp_of_zeta_factor {p M : ℕ} (hp : p.Prime) (hM : 0 < M)
    {ζ : ℂ} (hζN : ζ ^ (p * M) = 1) {w : ℂ} (hwM : w ^ M = 1) {r : ℤ}
    (hfac : zeta (p * M) = w * ζ ^ r) {β : ℂ} (hint : IsIntegral ℤ β) (hmem : β ∈ CF (p * M)) :
    ∃ α : Fin p → ℂ, (∀ i : Fin p, IsIntegral ℤ (α i) ∧ α i ∈ CF M) ∧
      β = ∑ i : Fin p, α i * ζ ^ (i : ℕ) := by
  have hrep : ∀ k : ℤ, ∃ i ∈ finCastSet p, (p : ℤ) ∣ (k - i) := fun k => by
    have h0 := Int.emod_nonneg k (Nat.cast_ne_zero.mpr hp.ne_zero)
    have hlt : (k % (p : ℤ)).toNat < p := by
      have := Int.emod_lt_of_pos k (Nat.cast_pos.mpr hp.pos); omega
    refine ⟨((k % (p : ℤ)).toNat : ℤ), mem_image.mpr ⟨⟨_, hlt⟩, mem_univ _, rfl⟩, ?_⟩
    rw [Int.toNat_of_nonneg h0]; exact ⟨k / (p : ℤ), by linarith [Int.mul_ediv_add_emod k (p : ℤ)]⟩
  obtain ⟨α', hα', hβ⟩ :=
    exists_integral_decomp_of_zeta_factor hp.pos hM hζN hwM hfac hrep hint hmem
  exact ⟨fun i => α' (i.val : ℤ), fun i => hα' _ (mem_image.mpr ⟨i, mem_univ i, rfl⟩),
    by rw [hβ, sum_finCastSet]; exact sum_congr rfl fun i _ => by simp⟩

/-- For `p` prime, every algebraic integer `β ∈ ℚ(ζ_{pM})` can be written as
`∑ i : Fin p, α i * ζ_{pM} ^ i` with each `α i` an algebraic integer in `ℚ(ζ_M)`. -/
theorem exists_cyclotomic_decomp_step {p M : ℕ} (hp : p.Prime) (hM : 0 < M)
    {β : ℂ} (hint : IsIntegral ℤ β) (hmem : β ∈ cyclotomicIntermediateField (p * M)) :
    ∃ α : Fin p → ℂ, (∀ i : Fin p, IsIntegral ℤ (α i) ∧ α i ∈ cyclotomicIntermediateField M) ∧
      β = ∑ i : Fin p, α i * zeta (p * M) ^ (i : ℕ) :=
  exists_fin_decomp_of_zeta_factor hp hM (zeta_pow_self _) (one_pow M) (r := 1) (by simp) hint hmem

/-- Existence of the expansion of Section 5.2: with `p` exactly dividing `M`, `m ≥ 2`,
`N = p ^ (m - 1) * M`, `ζ` a primitive `p ^ m`-th root of unity and `S` a set of integers meeting
every residue class modulo `p ^ (m - 1)`, every algebraic integer `β ∈ ℚ(ζ_N)` is
`∑ i ∈ S, α i * ζ ^ i` with each `α i` an algebraic integer in `ℚ(ζ_M)`. -/
theorem exists_cyclotomic_decomp_of_prime_pow_dvd {p m M : ℕ} (hp : p.Prime) (hm : 2 ≤ m)
    (hM : 0 < M)
    (hpM : p ∣ M) (hp2M : ¬ p ^ 2 ∣ M) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (p ^ m))
    {S : Finset ℤ} (hS_rep : ∀ k : ℤ, ∃ i ∈ S, ((p ^ (m - 1) : ℕ) : ℤ) ∣ (k - i))
    {β : ℂ} (hint : IsIntegral ℤ β) (hmem : β ∈ cyclotomicIntermediateField (p ^ (m - 1) * M)) :
    ∃ α : ℤ → ℂ, (∀ i ∈ S, IsIntegral ℤ (α i) ∧ α i ∈ cyclotomicIntermediateField M) ∧
      β = ∑ i ∈ S, α i * ζ ^ i := by
  obtain ⟨_, hζN, _⟩ := case2_setup hp hm hpM hp2M hζ; rcases hpM with ⟨M', rfl⟩
  obtain ⟨w, r, hwM, hfac⟩ := bezout_zeta_factor (pow_pos hp.pos _)
    ((hp.coprime_iff_not_dvd.mpr fun ⟨k, hk⟩ => hp2M ⟨k, by rw [hk]; ring⟩).pow_left m)
    (show p ^ (m - 1) * (p * M') = p ^ m * M' by
      rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel (by omega)]) (dvd_mul_left M' p) hζ
  exact exists_integral_decomp_of_zeta_factor (pow_pos hp.pos _) hM hζN hwM hfac hS_rep hint hmem

/-- Reality condition of Section 5.2: if `S = -S` and `∑ i ∈ S, α i * ζ ^ i` is real, then
`star (α i) = α (-i)` for all `i ∈ S`. The paper states this for odd `p`, where a symmetric set
of representatives exists; the statement here holds for any prime `p`. -/
theorem cyclotomic_decomp_real_odd {p m M : ℕ} (hp : p.Prime) (hm : 2 ≤ m) (hM : 0 < M)
    (hpM : p ∣ M) (hp2M : ¬ p ^ 2 ∣ M) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (p ^ m))
    {S : Finset ℤ} (hS_symm : ∀ i ∈ S, -i ∈ S)
    (hS_inj : ∀ i ∈ S, ∀ j ∈ S, ((p ^ (m - 1) : ℕ) : ℤ) ∣ (i - j) → i = j)
    {α : ℤ → ℂ} (hα : ∀ i ∈ S, α i ∈ cyclotomicIntermediateField M)
    (hreal : (∑ i ∈ S, α i * ζ ^ i).im = 0) : ∀ i ∈ S, star (α i) = α (-i) := by
  obtain ⟨hprime, hζN, hζprim⟩ := case2_setup hp hm hpM hp2M hζ
  have hζ_root : IsRootOfUnity ζ := isRootOfUnity_iff.mpr ⟨p ^ m, pow_pos hp.pos _, hζ.pow_eq_one⟩
  have huniq := cyclotomic_decomp_unique (pow_pos hp.pos _) hM hprime hζN hζprim hS_inj
    (fun i hi => star_mem_cyclotomicIntermediateField (hα (-i) (hS_symm i hi))) hα (by
      rw [← show star (∑ i ∈ S, α i * ζ ^ i) = ∑ i ∈ S, α i * ζ ^ i from conj_eq_iff_im.mpr hreal,
        star_sum]
      exact sum_bij (fun i _ => -i) (fun i hi => hS_symm i hi) (fun _ _ _ _ h => neg_inj.mp h)
        (fun j hj => ⟨-j, hS_symm j hj, neg_neg j⟩) fun i _ => by
          rw [star_mul', star_zpow₀, hζ_root.star_eq_inv, inv_zpow, zpow_neg, inv_inv, mul_comm])
  intro i hi; simpa [neg_neg] using huniq (-i) (hS_symm i hi)

/-- Reality condition of Section 5.2 for `p = 2`: with index set
`S = {-(2 ^ (m - 2) - 1), ..., 2 ^ (m - 2)}`, if `∑ i ∈ S, α i * ζ ^ i` is real then
`star (α i) = α (-i)` for `i < 2 ^ (m - 2)`, and `ζ ^ (2 ^ (m - 2)) * α (2 ^ (m - 2))` is
real. -/
theorem cyclotomic_decomp_real_two {m M : ℕ} (hm : 2 ≤ m) (hM : 0 < M)
    (h2M : 2 ∣ M) (h4M : ¬ 4 ∣ M) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 ^ m)) {α : ℤ → ℂ}
    (hα : ∀ i ∈ Icc (-((2 ^ (m - 2) : ℤ) - 1)) (2 ^ (m - 2) : ℤ),
      α i ∈ cyclotomicIntermediateField M)
    (hreal : (∑ i ∈ Icc (-((2 ^ (m - 2) : ℤ) - 1)) (2 ^ (m - 2) : ℤ), α i * ζ ^ i).im = 0) :
    (∀ i ∈ Icc (-((2 ^ (m - 2) : ℤ) - 1)) (2 ^ (m - 2) : ℤ),
      i < 2 ^ (m - 2) → star (α i) = α (-i)) ∧
    star (ζ ^ (2 ^ (m - 2) : ℤ) * α (2 ^ (m - 2) : ℤ)) =
      ζ ^ (2 ^ (m - 2) : ℤ) * α (2 ^ (m - 2) : ℤ) := by
  set H : ℤ := (2 ^ (m - 2) : ℤ); set S : Finset ℤ := Icc (-(H - 1)) H
  have hH_pos : 0 < H := by positivity
  have hq_eq : ((2 ^ (m - 1) : ℕ) : ℤ) = 2 * H := by
    rw [show m - 1 = (m - 2) + 1 by omega, pow_succ]; push_cast [H]; ring
  obtain ⟨hprime, hζN, hζprim⟩ := case2_setup Nat.prime_two hm h2M (by simpa using h4M) hζ
  have hS_inj : ∀ i ∈ S, ∀ j ∈ S, ((2 ^ (m - 1) : ℕ) : ℤ) ∣ (i - j) → i = j :=
    fun i hi j hj ⟨k, hk⟩ => by
      rw [hq_eq] at hk; simp only [S, mem_Icc] at hi hj
      have : i - j = 0 := by rw [hk, (by nlinarith : k = 0), mul_zero]
      omega
  have hζ_root : IsRootOfUnity ζ :=
    isRootOfUnity_iff.mpr ⟨2 ^ m, pow_pos (by norm_num) _, hζ.pow_eq_one⟩
  have hζ_half : ζ ^ (2 * H) = -1 := by
    rw [← hq_eq, zpow_natCast]; exact (sq_eq_one_iff.mp (by
      rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel (by omega), hζ.pow_eq_one])).resolve_left
      fun heq => by
        have := Nat.le_of_dvd (pow_pos (by norm_num) _) (hζ.dvd_of_pow_eq_one _ heq)
        have := Nat.pow_lt_pow_right (by norm_num : 1 < 2) (by omega : m - 1 < m); omega
  have hζH_star : star (ζ ^ H) = -(ζ ^ H) := by
    rw [star_zpow₀, hζ_root.star_eq_inv, inv_zpow, ← zpow_neg]
    have hmul : ζ ^ (-H) * ζ ^ (2 * H) = ζ ^ H := by rw [← zpow_add₀ hζ_root.ne_zero]; congr 1; ring
    rw [hζ_half] at hmul; linear_combination -hmul
  let γ : ℤ → ℂ := fun i => if i = H then -star (α H) else star (α (-i))
  have hH_mem : H ∈ S := by simp only [S, mem_Icc]; omega
  have huniq := cyclotomic_decomp_unique (pow_pos (by norm_num) _) hM hprime hζN hζprim hS_inj
    (α := γ) (γ := α) (fun i hi => by
      simp only [γ]; split_ifs with hiH
      · exact neg_mem (star_mem_cyclotomicIntermediateField (hα H hH_mem))
      · exact star_mem_cyclotomicIntermediateField
          (hα (-i) (by simp only [S, mem_Icc] at hi ⊢; omega))) hα (by
      rw [← show star (∑ i ∈ S, α i * ζ ^ i) = ∑ i ∈ S, α i * ζ ^ i from conj_eq_iff_im.mpr hreal,
        star_sum, ← add_sum_erase _ _ hH_mem, ← add_sum_erase _ _ hH_mem]
      congr 1; · simp only [γ, ↓reduceIte, star_mul', hζH_star]; ring
      · exact sum_bij (fun i _ => -i)
          (fun i hi => by simp only [mem_erase, S, mem_Icc] at hi ⊢; omega)
          (fun _ _ _ _ h => neg_inj.mp h)
          (fun j hj => ⟨-j, by simp only [mem_erase, S, mem_Icc] at hj ⊢; omega, neg_neg j⟩)
          fun i hi => by
            simp only [γ, (mem_erase.mp hi).left, ↓reduceIte]
            rw [star_mul', star_zpow₀, hζ_root.star_eq_inv, inv_zpow, zpow_neg, inv_inv, mul_comm])
  refine ⟨fun i hi hlt => ?_, ?_⟩
  · simpa [γ, show -i ≠ H by simp only [S, mem_Icc] at hi; omega, neg_neg] using
      huniq (-i) (by simp only [S, mem_Icc] at hi ⊢; omega)
  · have h := huniq H hH_mem; simp only [γ, ↓reduceIte] at h
    rw [star_mul', hζH_star, show star (α H) = -(α H) by linear_combination -h]; ring

/-! ### The case `p ∤ M`: expansions, Equations (1) and (2), Lemmas 6.0.1 and 6.4.1 -/

/-- Existence of the expansion of Section 6: if the prime `p` does not divide `M` and `ζ` is a
primitive `p`-th root of unity, every algebraic integer `β ∈ ℚ(ζ_{pM})` is
`∑ i : Fin p, α i * ζ ^ i` with each `α i` an algebraic integer in `ℚ(ζ_M)`. -/
theorem exists_cyclotomic_decomp_coprime {p M : ℕ} (hp : p.Prime) (hM : 0 < M) (hndvd : ¬ p ∣ M)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p) {β : ℂ} (hint : IsIntegral ℤ β)
    (hmem : β ∈ cyclotomicIntermediateField (p * M)) :
    ∃ α : Fin p → ℂ, (∀ i : Fin p, IsIntegral ℤ (α i) ∧ α i ∈ cyclotomicIntermediateField M) ∧
      β = ∑ i : Fin p, α i * ζ ^ (i : ℕ) := by
  obtain ⟨w, r, hwM, hfac⟩ :=
    bezout_zeta_factor hp.pos (hp.coprime_iff_not_dvd.mpr hndvd) rfl (dvd_refl M) hζ
  exact exists_fin_decomp_of_zeta_factor hp hM (by simp [pow_mul, hζ.pow_eq_one]) hwM hfac hint hmem

/-- The Chinese remainder isomorphism `(ZMod (p * M))ˣ ≃* (ZMod p)ˣ × (ZMod M)ˣ` for a prime
`p ∤ M`. -/
@[expose] noncomputable def unitsCrtEquiv {p M : ℕ} (hp : p.Prime) (hndvd : ¬ p ∣ M) :
    (ZMod (p * M))ˣ ≃* (ZMod p)ˣ × (ZMod M)ˣ :=
  (Units.mapEquiv (ZMod.chineseRemainder (hp.coprime_iff_not_dvd.mpr hndvd)).toMulEquiv).trans
    MulEquiv.prodUnits

/-- The automorphism of `ℚ(ζ_{pM})` with components `(k, v)` sends `∑ i, α i * ζ ^ i` to
`∑ i, cHom M v (α i) * ζ ^ (k * i)`. -/
lemma crt_cyclotomicRingHom_apply_sum {p M : ℕ} [NeZero p] [NeZero M] [NeZero (p * M)]
    (hp : p.Prime)
    (hndvd : ¬ p ∣ M) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p) {α : Fin p → ℂ} (hα : ∀ i, α i ∈ CF M)
    (k : (ZMod p)ˣ) (v : (ZMod M)ˣ) :
    cHom (p * M) ((unitsCrtEquiv hp hndvd).symm (k, v)) (∑ i : Fin p, α i * ζ ^ (i : ℕ)) =
      ∑ i : Fin p, cHom M v (α i) * ζ ^ ((k : ZMod p).val * (i : ℕ)) := by
  set u := (unitsCrtEquiv hp hndvd).symm (k, v)
  have hap : ZMod.chineseRemainder (hp.coprime_iff_not_dvd.mpr hndvd) (u : ZMod (p * M)) =
      ((k : ZMod p), (v : ZMod M)) := by
    have h := (unitsCrtEquiv hp hndvd).apply_symm_apply (k, v)
    exact Prod.ext (congrArg (fun x => (x.fst : ZMod p)) h) (congrArg (fun x => (x.snd : ZMod M)) h)
  rw [← ZMod.natCast_zmod_val (u : ZMod (p * M)), map_natCast] at hap; rw [map_sum]
  exact sum_congr rfl fun i _ => by
    rw [map_mul, map_pow, cyclotomicRingHom_eq_of_dvd (dvd_mul_left M p) u v
        ((ZMod.natCast_eq_natCast_iff ..).mp (by
          simpa [ZMod.natCast_zmod_val] using congr_arg Prod.snd hap)) (hα i),
      cyclotomicRingHom_eq_of_dvd (dvd_mul_right p M) u k
        ((ZMod.natCast_eq_natCast_iff ..).mp (by
          simpa [ZMod.natCast_zmod_val] using congr_arg Prod.fst hap))
        (mem_cyclotomicIntermediateField_of_pow_eq_one hζ.pow_eq_one),
      cyclotomicRingHom_apply_of_pow_eq_one k hζ.pow_eq_one, ← pow_mul]

/-- The expansion of Section 6 is unique up to a constant: if `p ∤ M` and
`∑ i, α i * ζ ^ i = ∑ i, γ i * ζ ^ i` with all `α i, γ i ∈ ℚ(ζ_M)`, then there is `c ∈ ℚ(ζ_M)`
with `α i = γ i + c` for all `i`. -/
theorem cyclotomic_decomp_coprime_unique {p M : ℕ} (hp : p.Prime) (hM : 0 < M) (hndvd : ¬ p ∣ M)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p) {α γ : Fin p → ℂ}
    (hα : ∀ i : Fin p, α i ∈ cyclotomicIntermediateField M)
    (hγ : ∀ i : Fin p, γ i ∈ cyclotomicIntermediateField M)
    (heq : ∑ i : Fin p, α i * ζ ^ (i : ℕ) = ∑ i : Fin p, γ i * ζ ^ (i : ℕ)) :
    ∃ c ∈ cyclotomicIntermediateField M, ∀ i : Fin p, α i = γ i + c := by
  have : NeZero p := ⟨hp.ne_zero⟩; have : NeZero M := ⟨hM.ne'⟩
  have : NeZero (p * M) := ⟨(Nat.mul_pos hp.pos hM).ne'⟩
  let d : Fin p → ℂ := fun i => α i - γ i
  have hd_mem : ∀ i : Fin p, d i ∈ CF M := fun i => sub_mem (hα i) (hγ i)
  have hd_sum : ∑ i : Fin p, d i * ζ ^ (i : ℕ) = 0 := by
    simp_rw [d, sub_mul, sum_sub_distrib, heq, sub_self]
  have hsum_nz : ∀ t : Fin p, t.val ≠ 0 → ∑ i : Fin p, d i * ζ ^ (t.val * i.val) = 0 :=
    fun t ht0 => by
    let k : (ZMod p)ˣ := ZMod.unitOfCoprime t.val ((hp.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero ht0) t.isLt)).symm)
    have h0 : ∑ i : Fin p, cHom M 1 (d i) * ζ ^ ((k : ZMod p).val * (i : ℕ)) = 0 :=
      (crt_cyclotomicRingHom_apply_sum hp hndvd hζ hd_mem k 1).symm.trans (by rw [hd_sum, map_zero])
    rw [← h0, ← show (k : ZMod p).val = t.val by
        simp only [k, ZMod.coe_unitOfCoprime]; exact ZMod.val_natCast_of_lt t.isLt]
    exact sum_congr rfl fun i _ => by rw [cyclotomicRingHom_one_apply (hd_mem i)]
  have hd_const : ∀ j : Fin p, (p : ℂ) * d j = ∑ i : Fin p, d i := fun j => by
    have hinv := dft_inversion hp.pos hζ (finCastSet_inj p) (finExt d)
      (mem_image.mpr ⟨j, mem_univ j, rfl⟩)
    rw [finExt_val] at hinv; rw [← hinv, sum_eq_single (⟨0, hp.pos⟩ : Fin p) (fun t _ ht => by
        rw [sum_finCastSet, show ∑ i : Fin p, finExt d (i.val : ℤ) * ζ ^ ((t.val : ℤ) * i.val) =
            ∑ i : Fin p, d i * ζ ^ (t.val * i.val) from sum_congr rfl fun a _ => by
              rw [finExt_val, ← Nat.cast_mul, zpow_natCast],
          hsum_nz t (fun h => ht (Fin.ext h)), mul_zero]) (fun h => absurd (mem_univ _) h)]
    simp only [Nat.cast_zero, zero_mul, neg_zero, zpow_zero, one_mul, mul_one, sum_finCastSet]
    exact sum_congr rfl fun a _ => finExt_val d a
  let i₀ : Fin p := ⟨0, hp.pos⟩; exact ⟨d i₀, hd_mem i₀, fun i => eq_add_of_sub_eq' <|
    mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero) ((hd_const i).trans (hd_const i₀).symm)⟩

/-- Symmetric form of **Equation (1)** of Section 6.4: for `p ∤ M`, `α i ∈ ℚ(ζ_M)` and
`β = ∑ i : Fin p, α i * ζ ^ i`,
`(p - 1) * normTrace β = (∑ i, ∑ j, normTrace (α i - α j)) / 2`. -/
theorem cassels_eq_one_symm {p M : ℕ} (hp : p.Prime) (hM : 0 < M) (hndvd : ¬ p ∣ M)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p)
    {α : Fin p → ℂ} (hα : ∀ i : Fin p, α i ∈ cyclotomicIntermediateField M) :
    ((p - 1 : ℕ) : ℝ) * normTrace (∑ i : Fin p, α i * ζ ^ (i : ℕ)) =
      (∑ i : Fin p, ∑ j : Fin p, normTrace (α i - α j)) / 2 := by
  have hNpos := Nat.mul_pos hp.pos hM
  have : Fact p.Prime := ⟨hp⟩; have : NeZero M := ⟨hM.ne'⟩; have : NeZero (p * M) := ⟨hNpos.ne'⟩
  have hβ_mem : (∑ i : Fin p, α i * ζ ^ (i : ℕ)) ∈ CF (p * M) := sum_mem fun i _ =>
    mul_mem (cyclotomicIntermediateField_le_of_dvd hNpos.ne' (dvd_mul_left M p) (hα i))
      (pow_mem (mem_cyclotomicIntermediateField_of_pow_eq_one (by rw [pow_mul, hζ.pow_eq_one,
        one_pow])) _)
  let e := unitsCrtEquiv hp hndvd
  rw [normTrace_eq_avg_cyclotomic hβ_mem, show (Fintype.card (ZMod (p * M))ˣ : ℝ) =
      ((p - 1 : ℕ) : ℝ) * (Fintype.card (ZMod M)ˣ : ℝ) by
      rw [show Fintype.card (ZMod (p * M))ˣ = Fintype.card (ZMod p)ˣ * Fintype.card (ZMod M)ˣ by
        rw [← Fintype.card_prod]; exact Fintype.card_congr e.toEquiv, ZMod.card_units_eq_totient,
        Nat.totient_prime hp]; push_cast; rfl,
    ← mul_div_assoc, mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr (Nat.sub_ne_zero_of_lt hp.one_lt))]
  have hinner : ∀ a : Fin p → ℂ,
      ∑ k : (ZMod p)ˣ, ‖∑ i : Fin p, a i * ζ ^ ((k : ZMod p).val * (i : ℕ))‖ ^ 2 =
        (∑ i : Fin p, ∑ j : Fin p, ‖a i - a j‖ ^ 2) / 2 := fun a => by
    have hparseval : ∑ t : Fin p, ‖∑ i : Fin p, a i * ζ ^ (t.val * i.val)‖ ^ 2 =
        (p : ℝ) * ∑ i : Fin p, ‖a i‖ ^ 2 := by
      have hp' := sum_norm_sq_dft hp.pos hζ (finCastSet_inj p) (finExt a)
      simp_rw [sum_finCastSet, finExt_val, ← Nat.cast_mul, zpow_natCast] at hp'; exact hp'
    have hsplit0 : ∑ t : Fin p, ‖∑ i : Fin p, a i * ζ ^ (t.val * i.val)‖ ^ 2 =
        ‖∑ i : Fin p, a i‖ ^ 2 +
        ∑ k : (ZMod p)ˣ, ‖∑ i : Fin p, a i * ζ ^ ((k : ZMod p).val * (i : ℕ))‖ ^ 2 := by
      rw [← add_sum_erase _ _ (mem_univ (⟨0, hp.pos⟩ : Fin p))]; congr 1; · simp
      refine sum_bij (fun (t : Fin p) ht => ZMod.unitOfCoprime t.val ((hp.coprime_iff_not_dvd.mpr
          (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero fun h => (mem_erase.mp ht).left (Fin.ext h))
            t.isLt)).symm)) (fun _ _ => mem_univ _)
        (fun t₁ _ t₂ _ heq => Fin.ext (by
          simpa only [ZMod.coe_unitOfCoprime, ZMod.val_natCast_of_lt t₁.isLt,
            ZMod.val_natCast_of_lt t₂.isLt] using
            congr_arg (fun u : (ZMod p)ˣ => (u : ZMod p).val) heq))
        (fun k _ => ⟨⟨(k : ZMod p).val, ZMod.val_lt _⟩, mem_erase.mpr ⟨fun h => k.ne_zero (by
          rw [← ZMod.natCast_zmod_val (k : ZMod p),
            (show (k : ZMod p).val = 0 from congr_arg Fin.val h), Nat.cast_zero]),
          mem_univ _⟩, by ext; simp [ZMod.coe_unitOfCoprime]⟩)
        (fun t _ => by simp only [ZMod.coe_unitOfCoprime, ZMod.val_natCast_of_lt t.isLt])
    have hlagrange : ∑ i : Fin p, ∑ j : Fin p, ‖a i - a j‖ ^ 2 =
        2 * ((p : ℝ) * ∑ i : Fin p, ‖a i‖ ^ 2 - ‖∑ i : Fin p, a i‖ ^ 2) := by
      apply ofReal_injective; simp only [ofReal_sum, ofReal_mul, ofReal_sub, ofReal_natCast,
        ofReal_ofNat, norm_sq_coe_eq_mul_star, star_sub, star_sum]
      simp_rw [show ∀ i j : Fin p, (a i - a j) * (star (a i) - star (a j)) =
          a i * star (a i) - a i * star (a j) - a j * star (a i) + a j * star (a j) from
        fun _ _ => by ring, sum_add_distrib, sum_sub_distrib, sum_const, card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← mul_sum, ← sum_mul, ← mul_sum]; ring
    linarith
  rw [show ∑ u : (ZMod (p * M))ˣ, ‖cHom (p * M) u (∑ i : Fin p, α i * ζ ^ (i : ℕ))‖ ^ 2 =
      ∑ v : (ZMod M)ˣ, ∑ k : (ZMod p)ˣ,
        ‖∑ i : Fin p, cHom M v (α i) * ζ ^ ((k : ZMod p).val * (i : ℕ))‖ ^ 2 by
      rw [sum_comm, ← Fintype.sum_prod_type']
      exact (Fintype.sum_bijective e.symm e.symm.bijective _ _ fun ⟨k, v⟩ => by
        rw [crt_cyclotomicRingHom_apply_sum hp hndvd hζ hα k v]).symm]
  simp_rw [hinner]; rw [← sum_div, sum_comm, show (∑ i : Fin p, ∑ v : (ZMod M)ˣ, ∑ j : Fin p,
        ‖cHom M v (α i) - cHom M v (α j)‖ ^ 2) =
      ∑ i : Fin p, ∑ j : Fin p, ∑ v : (ZMod M)ˣ, ‖cHom M v (α i - α j)‖ ^ 2 from
      sum_congr rfl fun i _ => (sum_comm).trans
        (sum_congr rfl fun j _ => sum_congr rfl fun v _ => by rw [map_sub]),
    div_right_comm, sum_div]; congr 1
  exact sum_congr rfl fun i _ => (sum_div ..).trans <|
    sum_congr rfl fun j _ => (normTrace_eq_avg_cyclotomic (sub_mem (hα i) (hα j))).symm

private lemma normTrace_sub_comm {M : ℕ} (hM : 0 < M) {x y : ℂ}
    (hx : IsIntegral ℤ x ∧ x ∈ CF M) (hy : IsIntegral ℤ y ∧ y ∈ CF M) :
    normTrace (y - x) = normTrace (x - y) := by
  simpa [neg_sub] using
    normTrace_neg (isCyclotomicInt_iff.mpr ⟨hx.left.sub hy.left, M, hM, sub_mem hx.right hy.right⟩)

private lemma sum_double_eq_two_mul_sum_lt {ι : Type*} [LinearOrder ι] (s : Finset ι)
    (f : ι → ι → ℝ) (hsym : ∀ i ∈ s, ∀ j ∈ s, f j i = f i j) (hdiag : ∀ i ∈ s, f i i = 0) :
    ∑ i ∈ s, ∑ j ∈ s, f i j = 2 * ∑ i ∈ s, ∑ j ∈ s.filter (i < ·), f i j := by
  have hsplit : ∑ i ∈ s, ∑ j ∈ s, f i j =
      (∑ i ∈ s, ∑ j ∈ s.filter (i < ·), f i j) + (∑ i ∈ s, ∑ j ∈ s.filter (· < i), f i j) := by
    rw [← sum_add_distrib]; refine sum_congr rfl fun i hi => ?_
    rw [← sum_union (disjoint_filter.mpr fun _ _ h1 h2 => lt_asymm h1 h2)]
    exact (sum_subset (union_subset (filter_subset _ _) (filter_subset _ _)) fun j hj hnot => by
      simp only [mem_union, mem_filter, hj, true_and, not_or, not_lt] at hnot
      rw [le_antisymm hnot.right hnot.left, hdiag j hj]).symm
  have hgt : ∑ i ∈ s, ∑ j ∈ s.filter (· < i), f i j = ∑ i ∈ s, ∑ j ∈ s.filter (i < ·), f i j := by
    simp_rw [sum_filter]; rw [sum_comm]
    exact sum_congr rfl fun i hi => sum_congr rfl fun j hj => by
      split_ifs <;> [exact hsym i hi j hj; rfl]
  linarith

/-- The number of ordered pairs `(i, j)` in `s` with `g i ≠ g j` is `|s|²` minus the sum of the
squares of the fibre sizes of `g`. -/
lemma sum_ne_eq_sq_sub_sum_fiber_sq {ι α : Type*} [DecidableEq α]
    (s : Finset ι) (g : ι → α) :
    ∑ i ∈ s, ∑ j ∈ s, (if g i ≠ g j then (1 : ℝ) else 0) =
      (s.card : ℝ) ^ 2 - ∑ v ∈ s.image g, ((s.filter (fun i => g i = v)).card : ℝ) ^ 2 := by
  have h1 : ∀ i ∈ s, ∑ j ∈ s, (if g i ≠ g j then (1 : ℝ) else 0) =
      (s.card : ℝ) - ((s.filter (fun j => g j = g i)).card : ℝ) := fun i _ => by
    have hcompl : ∑ j ∈ s, (if g i ≠ g j then (1 : ℝ) else 0) +
        ∑ j ∈ s, (if g j = g i then (1 : ℝ) else 0) = (s.card : ℝ) := by
      rw [← sum_add_distrib, show ∑ j ∈ s, ((if g i ≠ g j then (1 : ℝ) else 0) +
          if g j = g i then 1 else 0) = ∑ _j ∈ s, (1 : ℝ) from
        sum_congr rfl fun j _ => by by_cases he : g j = g i <;> simp [he, Ne.symm]]; simp
    have heq : ∑ j ∈ s, (if g j = g i then (1 : ℝ) else 0) =
        ((s.filter (fun j => g j = g i)).card : ℝ) := by rw [← sum_filter]; simp
    linarith
  rw [sum_congr rfl h1, sum_sub_distrib, sum_const, nsmul_eq_mul, ← sq]; congr 1
  rw [← sum_fiberwise_of_maps_to (g := g) (t := s.image g) (fun i hi => mem_image_of_mem g hi)]
  exact sum_congr rfl fun v _ =>
    (sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).right]).trans
      (by rw [sum_const, nsmul_eq_mul, ← sq])

/-- **Equation (1)** of Section 6.4 as a sum over pairs `i < j`:
`(p - 1) * normTrace β = ∑ i, ∑ j > i, normTrace (α i - α j)`. -/
theorem cassels_eq_one_lt {p M : ℕ} (hp : p.Prime) (hM : 0 < M) (hndvd : ¬ p ∣ M)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p) {α : Fin p → ℂ}
    (hα : ∀ i : Fin p, IsIntegral ℤ (α i) ∧ α i ∈ cyclotomicIntermediateField M) :
    ((p - 1 : ℕ) : ℝ) * normTrace (∑ i : Fin p, α i * ζ ^ (i : ℕ)) =
      ∑ i : Fin p, ∑ j ∈ univ.filter (i < ·), normTrace (α i - α j) := by
  rw [cassels_eq_one_symm hp hM hndvd hζ (fun i => (hα i).right),
    sum_double_eq_two_mul_sum_lt univ (fun i j => normTrace (α i - α j))
      (fun i _ j _ => normTrace_sub_comm hM (hα i) (hα j))
      (fun i _ => by rw [sub_self, normTrace_zero])]; ring

/-- **Equation (1)** of Section 6.4 (Cassels' Equation 3.9). Let `p ∤ M`, let the `α i` be
algebraic integers in `ℚ(ζ_M)`, `β = ∑ i : Fin p, α i * ζ ^ i`, and let `X` be the number of
nonzero `α i`. Then
`(p - 1) * normTrace β = (p - X) * ∑ i, normTrace (α i) + ∑ i < j, normTrace (α i - α j)`,
both sums running over the indices with `α i ≠ 0` (and `α j ≠ 0`). -/
theorem cassels_eq_one {p M : ℕ} (hp : p.Prime) (hM : 0 < M) (hndvd : ¬ p ∣ M)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p) {α : Fin p → ℂ}
    (hα : ∀ i : Fin p, IsIntegral ℤ (α i) ∧ α i ∈ cyclotomicIntermediateField M) :
    let Snz := univ.filter (fun i : Fin p => α i ≠ 0)
    ((p - 1 : ℕ) : ℝ) * normTrace (∑ i : Fin p, α i * ζ ^ (i : ℕ)) =
      ((p - Snz.card : ℕ) : ℝ) * (∑ i ∈ Snz, normTrace (α i)) +
      ∑ i ∈ Snz, ∑ j ∈ Snz.filter (i < ·), normTrace (α i - α j) := by
  intro Snz; rw [cassels_eq_one_symm hp hM hndvd hζ (fun i => (hα i).right)]
  set Sz := univ.filter (fun i : Fin p => α i = 0)
  have hpart : ∀ f : Fin p → ℝ, ∑ i : Fin p, f i = (∑ i ∈ Snz, f i) + (∑ i ∈ Sz, f i) := fun f => by
    simpa [Snz, Sz] using (sum_filter_add_sum_filter_not univ (fun i : Fin p => α i ≠ 0) f).symm
  have hSz_card : Sz.card = p - Snz.card := by
    have h1 := card_filter_add_card_filter_not (s := univ) (p := fun i : Fin p => α i ≠ 0)
    simp only [card_univ, Fintype.card_fin, not_not] at h1; dsimp only [Snz, Sz]; omega
  have hfull : ∑ i : Fin p, ∑ j : Fin p, normTrace (α i - α j) =
      2 * ((Sz.card : ℝ) * ∑ i ∈ Snz, normTrace (α i)) +
      ∑ i ∈ Snz, ∑ j ∈ Snz, normTrace (α i - α j) := by
    rw [hpart]; simp_rw [hpart (fun j => normTrace (α _ - α j)), sum_add_distrib]
    have hzz : ∑ i ∈ Sz, ∑ j ∈ Sz, normTrace (α i - α j) = 0 :=
      sum_eq_zero fun i hi => sum_eq_zero fun j hj => by
        rw [(mem_filter.mp hi).right, (mem_filter.mp hj).right, sub_self, normTrace_zero]
    have hnz : ∑ i ∈ Snz, ∑ j ∈ Sz, normTrace (α i - α j) =
        (Sz.card : ℝ) * ∑ i ∈ Snz, normTrace (α i) := by
      rw [mul_sum]; refine sum_congr rfl fun i _ => ?_
      rw [sum_congr rfl fun j hj => by rw [(mem_filter.mp hj).right, sub_zero]]; simp
    have hzn : ∑ i ∈ Sz, ∑ j ∈ Snz, normTrace (α i - α j) =
        (Sz.card : ℝ) * ∑ i ∈ Snz, normTrace (α i) := by
      rw [sum_comm, mul_sum]; refine sum_congr rfl fun j _ => ?_
      rw [sum_congr rfl fun i hi => by
        rw [(mem_filter.mp hi).right, zero_sub, normTrace_neg
            (isCyclotomicInt_of_mem_cyclotomicField hM (hα j))]]; simp
    rw [hzz, hnz, hzn]; ring
  rw [hfull, sum_double_eq_two_mul_sum_lt Snz (fun i j => normTrace (α i - α j))
    (fun i _ j _ => normTrace_sub_comm hM (hα i) (hα j))
    (fun i _ => by rw [sub_self, normTrace_zero]), hSz_card]; ring

/-- **Equation (2)** of Section 6.4. In the setting of `cassels_eq_one`, if the value `v` is taken
by `X_v` of the nonzero `α i`, then
`(p - X) * ∑ i, normTrace (α i) + (X ^ 2 - ∑ v, X_v ^ 2) / 2 ≤ (p - 1) * normTrace β`. -/
theorem cassels_eq_two {p M : ℕ} (hp : p.Prime) (hM : 0 < M) (hndvd : ¬ p ∣ M)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p) {α : Fin p → ℂ}
    (hα : ∀ i : Fin p, IsIntegral ℤ (α i) ∧ α i ∈ cyclotomicIntermediateField M) :
    let Snz := univ.filter (fun i : Fin p => α i ≠ 0)
    ((p - Snz.card : ℕ) : ℝ) * (∑ i ∈ Snz, normTrace (α i)) +
      ((Snz.card : ℝ) ^ 2 -
        ∑ v ∈ Snz.image α, ((Snz.filter (fun i => α i = v)).card : ℝ) ^ 2) / 2 ≤
      ((p - 1 : ℕ) : ℝ) * normTrace (∑ i : Fin p, α i * ζ ^ (i : ℕ)) := by
  intro Snz; rw [cassels_eq_one hp hM hndvd hζ hα]
  have : ∑ i ∈ Snz, ∑ j ∈ Snz, (if α i ≠ α j then (1 : ℝ) else 0) ≤
      ∑ i ∈ Snz, ∑ j ∈ Snz, normTrace (α i - α j) := sum_le_sum fun i _ => sum_le_sum fun j _ => by
      split_ifs with hne <;> [exact one_le_normTrace_of_ne_zero ((hα i).left.sub (hα j).left)
        (sub_ne_zero.mpr hne); exact normTrace_nonneg _]
  rw [sum_ne_eq_sq_sub_sum_fiber_sq Snz α, sum_double_eq_two_mul_sum_lt Snz
    (fun i j => normTrace (α i - α j)) (fun i _ j _ => normTrace_sub_comm hM (hα i) (hα j))
    (fun i _ => by rw [sub_self, normTrace_zero])] at this; linarith

/-- Reality condition of Section 6: if `p ∤ M`, `α i ∈ ℚ(ζ_M)` and `∑ i : Fin p, α i * ζ ^ i` is
real, then there is `λ ∈ ℚ(ζ_M)` with `star (α i) = α (-i) + λ` for all `i`. -/
theorem cyclotomic_decomp_coprime_real {p M : ℕ} (hp : p.Prime) (hM : 0 < M) (hndvd : ¬ p ∣ M)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p) {α : Fin p → ℂ}
    (hα : ∀ i : Fin p, α i ∈ cyclotomicIntermediateField M)
    (hreal : (∑ i : Fin p, α i * ζ ^ (i : ℕ)).im = 0) :
    ∃ lam ∈ cyclotomicIntermediateField M, ∀ i : Fin p, star (α i) = α (-i) + lam := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hstar_pow : ∀ i : Fin p, star (ζ ^ (i : ℕ)) = ζ ^ ((-i : Fin p) : ℕ) := fun i => by
    rw [star_pow, (isRootOfUnity_iff.mpr ⟨p, hp.pos, hζ.pow_eq_one⟩).star_eq_inv, inv_pow]
    have hne : ζ ^ (i : ℕ) ≠ 0 := pow_ne_zero _ (hζ.ne_zero hp.ne_zero)
    refine mul_right_cancel₀ hne ((inv_mul_cancel₀ hne).trans ?_)
    rw [← pow_add]; by_cases hi0 : i = 0; · subst hi0; simp
    · simp [Fin.val_neg, hi0, Nat.sub_add_cancel i.isLt.le, hζ.pow_eq_one]
  obtain ⟨lam, hlam_mem, hlam⟩ := cyclotomic_decomp_coprime_unique hp hM hndvd hζ
    (fun j => star_mem_cyclotomicIntermediateField (hα (-j))) hα (by
      rw [← show star (∑ i : Fin p, α i * ζ ^ (i : ℕ)) = ∑ i : Fin p, α i * ζ ^ (i : ℕ) from
        conj_eq_iff_im.mpr hreal, star_sum]
      exact sum_bij (fun j _ => -j) (fun _ _ => mem_univ _) (fun _ _ _ _ h => neg_inj.mp h)
        (fun i _ => ⟨-i, mem_univ _, neg_neg i⟩) fun j _ => by
          rw [star_mul', hstar_pow (-j), neg_neg, mul_comm])
  exact ⟨lam, hlam_mem, fun i => by simpa [neg_neg] using hlam (-i)⟩

/-- **Lemma 6.0.1.** Suppose `star (α i) = α (-i) + λ` for all `i : Fin p`. Then
`star λ = -λ`; if `λ ≠ 0` then at least `(p + 1) / 2` of the `α i` are nonzero; and if `λ` is a
root of unity then `λ = ±I`. -/
theorem shift_properties_of_star_eq_neg_add {p : ℕ} (hp : p.Prime) (_hp2 : p ≠ 2)
    {α : Fin p → ℂ} {lam : ℂ} (hbal : ∀ i : Fin p, star (α i) = α (-i) + lam) :
    let Snz := univ.filter (fun i : Fin p => α i ≠ 0)
    star lam = -lam ∧ (lam ≠ 0 → (p + 1) / 2 ≤ Snz.card) ∧
    (IsRootOfUnity lam → lam = I ∨ lam = -I) := by
  have : NeZero p := ⟨hp.ne_zero⟩; intro Snz
  have hstar_lam : star lam = -lam := by
    have h0 := hbal 0; rw [neg_zero] at h0
    have h0' := congr_arg star h0; rw [star_star, star_add, h0] at h0'; linear_combination -h0'
  refine ⟨hstar_lam, fun hne => ?_, fun hroot => ?_⟩
  · have hcover : Snz ∪ Snz.image (fun i : Fin p => -i) = univ := by
      ext i; simp only [mem_union, mem_image, mem_filter, mem_univ, true_and, iff_true, Snz]
      by_cases hi : α i ≠ 0; · exact Or.inl hi
      · right; push Not at hi; exact ⟨-i, fun hni => hne (by
          have h := hbal i; rw [hi, hni, star_zero, zero_add] at h; exact h.symm), neg_neg i⟩
    have hα0 : α 0 ≠ 0 := fun h0 =>
      hne (by have h := hbal 0; rw [neg_zero, h0, star_zero, zero_add] at h; exact h.symm)
    have hcard_ui := card_union_add_card_inter Snz (Snz.image (fun i : Fin p => -i))
    rw [card_image_of_injective Snz neg_injective, hcover, card_univ, Fintype.card_fin] at hcard_ui
    have : 1 ≤ (Snz ∩ Snz.image (fun i : Fin p => -i)).card := card_pos.mpr ⟨0, by simp [Snz, hα0]⟩
    omega
  · have hre : lam.re = 0 := by
      have h := congrArg re hstar_lam; rw [Complex.star_def, conj_re, neg_re] at h; linarith
    have hsq : lam.im ^ 2 = 1 := by
      have h1 : ‖lam‖ ^ 2 = 1 := by rw [hroot.norm_eq_one]; norm_num
      rw [← normSq_eq_norm_sq, normSq_apply, hre] at h1; linarith
    rcases sq_eq_one_iff.mp hsq with h | h <;> [left; right] <;>
      exact Complex.ext (by simp [hre]) (by simp [h])

/-- **Lemma 6.4.1.** Subtracting a constant `c` from every coefficient does not change
`∑ i : Fin p, α i * ζ ^ i`, and the new tuple has exactly `p - Y` nonzero entries, where `Y` is
the number of `i` with `α i = c`. -/
theorem sum_sub_const_mul_pow_primitiveRoot {p : ℕ} (hp : p.Prime) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ p)
    (α : Fin p → ℂ) (c : ℂ) :
    ∑ i : Fin p, (α i - c) * ζ ^ (i : ℕ) = ∑ i : Fin p, α i * ζ ^ (i : ℕ) ∧
    (univ.filter (fun i : Fin p => α i - c ≠ 0)).card =
      p - (univ.filter (fun i : Fin p => α i = c)).card := by
  constructor
  · have hnd : ¬ (p : ℤ) ∣ 1 := fun hd => by
      have := Int.le_of_dvd zero_lt_one hd; have : (2 : ℤ) ≤ p := Nat.ofNat_le_cast.mpr hp.two_le
      omega
    have hsum_zeta : ∑ i : Fin p, ζ ^ (i : ℕ) = 0 := by
      simpa [hnd] using sum_zpow_primitive_root hζ 1
    simp_rw [sub_mul, sum_sub_distrib, ← mul_sum, hsum_zeta, mul_zero, sub_zero]
  · have h1 := card_filter_add_card_filter_not (s := univ) (p := fun i : Fin p => α i - c ≠ 0)
    simp only [card_univ, Fintype.card_fin, not_not, sub_eq_zero] at h1; omega

end Papers.arxiv_1004_0665
