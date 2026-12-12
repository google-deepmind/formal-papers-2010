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

public import PaperLib.NumberTheory.Cyclotomic.NormSquare
public import PaperLib.NumberTheory.Cyclotomic.PrimeAutomorphism
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Cyclotomic integers, the house, and the normalized trace

This file sets up the objects of Section 2 ("Definitions and preliminaries") of Calegari,
Morrison, Snyder, *Cyclotomic integers, fusion categories, and subfactors* (arXiv:1004.0665v2):
the roots of unity `ζ_N = exp(2πi/N)`, cyclotomic integers, and the three invariants
`numRoots β` (the paper's `𝒩(β)`), `house β` and `normTrace β` (the paper's `ℳ(β)`). It proves
the inequalities `house β ≤ numRoots β` and `1 ≤ normTrace β ≤ house β ^ 2` stated after
Remark 2.0.3, and expresses `house` and `normTrace` of an element of `ℚ(ζ_n)` through the action
of `(ℤ/nℤ)ˣ`.

## Main definitions

* `zeta N`: the root of unity `ζ_N = exp(2πi/N)`.
* `IsRootOfUnity z`: some positive power of `z : ℂ` is `1`.
* `IsCyclotomicInt β`: `β` is an algebraic integer lying in `ℚ(ζ_n)` for some `n ≥ 1`.
* `numRoots β`: the least number of roots of unity with sum `β` (Definition 2.0.1).
* `IsGaloisConjugate α β`, `conjFinset β`: conjugacy over `ℚ`, and the finite set of complex
  conjugates of `β`.
* `IsTotallyReal β`: `β` is algebraic and all its conjugates are real.
* `house β`: the largest absolute value of a conjugate of `β` (Definition 2.0.2).
* `normTrace β`: the average of `|σ β|²` over the conjugates `σ β` of `β` (Definition 2.0.2).

## Main results

* `isCyclotomicInt_iff_exists_sum_rootsOfUnity`: the cyclotomic integers are exactly the finite
  sums of roots of unity.
* `house_le_numRoots`: `house β ≤ numRoots β` for a cyclotomic integer `β` (Section 2).
* `normTrace_le_house_sq`: `normTrace β ≤ house β ^ 2` (Section 2).
* `one_le_normTrace_of_ne_zero`: `1 ≤ normTrace β` for a nonzero algebraic integer `β`
  (Section 2).
* `image_cyclotomicRingHom_eq_conjFinset`: the conjugates of `β ∈ ℚ(ζ_n)` are the images of `β`
  under `(ℤ/nℤ)ˣ`.
* `house_eq_sup_cyclotomic`, `normTrace_eq_avg_cyclotomic`: for `β ∈ ℚ(ζ_n)`, `house β` is the
  maximum, and `normTrace β` the average, over `u : (ℤ/nℤ)ˣ` of `|σ_u β|` and `|σ_u β|²`
  respectively (compare Remark 2.0.3).
* `isTotallyReal_of_mem_cyclotomic_of_im_zero`: a real element of `ℚ(ζ_n)` is totally real.
* `numRoots_mul_rootOfUnity`, `house_mul_rootOfUnity`, `normTrace_mul_rootOfUnity`: the three
  invariants of a cyclotomic integer do not change under multiplication by a root of unity.
* `house_cyclotomicRingHom`, `normTrace_cyclotomicRingHom`, `numRoots_cyclotomicRingHom`: the
  three invariants do not change under the action of `(ℤ/Nℤ)ˣ`.
* `normTrace_int`: `normTrace a = a ^ 2` for a rational integer `a`.
* `sum_zeta_prime_eq_zero`: for a prime `p`, the `p`th roots of unity sum to zero.
* `zeta_pow_mod`, `zeta_eq_zeta_mul_pow`, `zeta_mul_pow_left`, `zeta_zpow_eq_pow`: arithmetic of
  powers of `zeta N`: reduction of exponents modulo `N` and change of the order `N`.

## Implementation notes

All notions are predicates and functions on `ℂ`. The paper defines `numRoots` only for cyclotomic
integers and `house`, `normTrace` only for algebraic integers; here `numRoots β = 0` when `β` is
not a sum of roots of unity, and `house β = normTrace β = 0` when `β` is not algebraic over `ℚ`.
The automorphism `σ_u` of `ℚ(ζ_n)` attached to `u : (ℤ/nℤ)ˣ` is used through
`Complex.cyclotomicRingHom n u : ℂ →+* ℂ`, an extension of `σ_u` to `ℂ`.
-/

public section

open scoped BigOperators ComplexConjugate Real Polynomial ArithmeticFunction.Moebius
open Complex Polynomial

namespace Papers.arxiv_1004_0665

attribute [local instance] Complex.isCyclotomicExtension_cyclotomicIntermediateField

/-! ### The roots of unity `ζ_N` -/

/-- The `N`-th root of unity `ζ_N = exp(2πi/N)` fixed in Section 2 of the paper (with the
convention `zeta 0 = 1`). -/
noncomputable def zeta (N : ℕ) : ℂ :=
  if N = 0 then 1 else Complex.exp (2 * Real.pi * Complex.I / (N : ℂ))

lemma zeta_def_of_ne_zero {N : ℕ} (hN : N ≠ 0) :
    zeta N = Complex.exp (2 * Real.pi * Complex.I / (N : ℂ)) := by
  simp [zeta, hN]

/-- For `N > 0`, `zeta N` is a primitive `N`-th root of unity. -/
lemma isPrimitiveRoot_zeta {N : ℕ} (hN : 0 < N) : IsPrimitiveRoot (zeta N) N := by
  rw [zeta_def_of_ne_zero hN.ne']
  exact Complex.isPrimitiveRoot_exp N hN.ne'

lemma zeta_pow_self (N : ℕ) : zeta N ^ N = 1 := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp [zeta]
  · exact (isPrimitiveRoot_zeta (Nat.pos_of_ne_zero hN)).pow_eq_one

lemma norm_zeta (N : ℕ) : ‖zeta N‖ = 1 := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp [zeta]
  · exact (isPrimitiveRoot_zeta (Nat.pos_of_ne_zero hN)).norm'_eq_one hN

lemma zeta_ne_zero (N : ℕ) : zeta N ≠ 0 := by
  intro h
  have h1 := norm_zeta N
  rw [h, norm_zero] at h1
  norm_num at h1

lemma star_zeta (N : ℕ) : star (zeta N) = (zeta N)⁻¹ := by
  have hnorm : ‖zeta N‖ = 1 := norm_zeta N
  have hmul : zeta N * star (zeta N) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]
    norm_num
  exact eq_inv_of_mul_eq_one_right hmul

/-- `ζ_N ^ k + ζ_N ^ (-k) = 2 cos(2πk/N)`. -/
lemma zeta_add_inv_eq_two_cos {N : ℕ} (hN : 0 < N) (k : ℤ) :
    zeta N ^ k + zeta N ^ (-k) = (2 * Real.cos (2 * Real.pi * k / N) : ℂ) := by
  rw [zeta_def_of_ne_zero hN.ne']
  set θ : ℝ := 2 * Real.pi * (k : ℝ) / (N : ℝ)
  have h1 : Complex.exp (2 * Real.pi * Complex.I / (N : ℂ)) ^ k =
      Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [← Complex.exp_int_mul]; congr 1; push_cast [θ]; ring
  have h2 : Complex.exp (2 * Real.pi * Complex.I / (N : ℂ)) ^ (-k) =
      Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_int_mul]; congr 1; push_cast [θ]; ring
  rw [h1, h2, Complex.exp_mul_I, Complex.exp_mul_I]
  rw [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos]
  push_cast
  ring

/-- `zeta N` lies in `ℚ(ζ_N)`. -/
lemma zeta_mem_cyclotomicIntermediateField {N : ℕ} [NeZero N] :
    zeta N ∈ Complex.cyclotomicIntermediateField N :=
  Complex.mem_cyclotomicIntermediateField_of_pow_eq_one (zeta_pow_self N)

/-! ### Roots of unity and cyclotomic integers -/

/-- A complex number is a root of unity if some positive integer power equals `1`. -/
def IsRootOfUnity (z : ℂ) : Prop :=
  ∃ n : ℕ, 0 < n ∧ z ^ n = 1

lemma isRootOfUnity_iff {z : ℂ} : IsRootOfUnity z ↔ ∃ n : ℕ, 0 < n ∧ z ^ n = 1 := Iff.rfl

/-- `IsRootOfUnity z` says that `z` has finite multiplicative order. -/
lemma isRootOfUnity_iff_isOfFinOrder {z : ℂ} : IsRootOfUnity z ↔ IsOfFinOrder z :=
  isOfFinOrder_iff_pow_eq_one.symm

lemma isRootOfUnity_one : IsRootOfUnity 1 := ⟨1, Nat.one_pos, one_pow 1⟩

lemma isRootOfUnity_neg_one : IsRootOfUnity (-1) := ⟨2, by norm_num, by norm_num⟩

lemma isRootOfUnity_zeta {N : ℕ} (hN : 0 < N) : IsRootOfUnity (zeta N) :=
  ⟨N, hN, zeta_pow_self N⟩

lemma IsRootOfUnity.ne_zero {z : ℂ} (hz : IsRootOfUnity z) : z ≠ 0 := by
  rcases hz with ⟨n, hn, hpow⟩
  intro h0
  rw [h0, zero_pow hn.ne'] at hpow
  exact zero_ne_one hpow

/-- A root of unity has absolute value `1`. -/
lemma IsRootOfUnity.norm_eq_one {z : ℂ} (hz : IsRootOfUnity z) : ‖z‖ = 1 := by
  rcases hz with ⟨n, hn, hpow⟩
  have h1 : ‖z‖ ^ n = 1 := by rw [← norm_pow, hpow, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg z) hn.ne').mp h1

/-- The complex conjugate of a root of unity is its inverse. -/
lemma IsRootOfUnity.star_eq_inv {z : ℂ} (hz : IsRootOfUnity z) : star z = z⁻¹ := by
  have hmul : z * star z = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz.norm_eq_one]
    norm_num
  exact eq_inv_of_mul_eq_one_right hmul

lemma IsRootOfUnity.mul {x y : ℂ} (hx : IsRootOfUnity x) (hy : IsRootOfUnity y) :
    IsRootOfUnity (x * y) := by
  rcases hx with ⟨m, hm, hxm⟩
  rcases hy with ⟨n, hn, hyn⟩
  refine ⟨m * n, Nat.mul_pos hm hn, ?_⟩
  rw [mul_pow, pow_mul, hxm, one_pow, one_mul, mul_comm, pow_mul, hyn, one_pow]

lemma IsRootOfUnity.neg {z : ℂ} (hz : IsRootOfUnity z) : IsRootOfUnity (-z) := by
  simpa using isRootOfUnity_neg_one.mul hz

lemma IsRootOfUnity.inv {z : ℂ} (hz : IsRootOfUnity z) : IsRootOfUnity z⁻¹ := by
  rcases hz with ⟨n, hn, hpow⟩
  exact ⟨n, hn, by rw [inv_pow, hpow, inv_one]⟩

protected lemma IsRootOfUnity.star {z : ℂ} (hz : IsRootOfUnity z) : IsRootOfUnity (star z) := by
  rw [hz.star_eq_inv]; exact hz.inv

lemma IsRootOfUnity.pow {z : ℂ} (hz : IsRootOfUnity z) (k : ℕ) : IsRootOfUnity (z ^ k) := by
  rcases hz with ⟨n, hn, hpow⟩
  exact ⟨n, hn, by rw [← pow_mul, mul_comm, pow_mul, hpow, one_pow]⟩

lemma IsRootOfUnity.zpow {z : ℂ} (hz : IsRootOfUnity z) (k : ℤ) : IsRootOfUnity (z ^ k) := by
  cases k with
  | ofNat m => simpa using hz.pow m
  | negSucc m =>
    rw [zpow_negSucc]
    exact (hz.pow (m + 1)).inv

/-- A root of unity is an algebraic integer. -/
lemma IsRootOfUnity.isIntegral {z : ℂ} (hz : IsRootOfUnity z) : IsIntegral ℤ z := by
  rcases hz with ⟨n, hn, hpow⟩
  refine ⟨Polynomial.X ^ n - 1, Polynomial.monic_X_pow_sub_C 1 hn.ne', ?_⟩
  simp [hpow]

/-- Ring endomorphisms of `ℂ` preserve roots of unity. -/
lemma IsRootOfUnity.map_ringHom {z : ℂ} (hz : IsRootOfUnity z) (f : ℂ →+* ℂ) :
    IsRootOfUnity (f z) := by
  rcases hz with ⟨n, hn, hpow⟩
  exact ⟨n, hn, by rw [← map_pow, hpow, map_one]⟩

private lemma list_sum_eq_fin_sum (l : List ℂ) :
    ∑ j : Fin l.length, l.get j = l.sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    -- unfold `List.length` and `List.sum` on `a :: t`
    change ∑ j : Fin (t.length + 1), (a :: t).get j = a + t.sum
    rw [Fin.sum_univ_succ]
    simp

private lemma list_sum_flatMap {α : Type*} (l : List α) (f : α → List ℂ) :
    (l.flatMap f).sum = (l.map (fun a => (f a).sum)).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [List.flatMap_cons, List.sum_append, ih]

/-- A complex number is a **cyclotomic integer** if it is an algebraic integer lying in
`ℚ(ζ_n)` for some `n ≥ 1`. -/
def IsCyclotomicInt (β : ℂ) : Prop :=
  IsIntegral ℤ β ∧ ∃ n : ℕ, 0 < n ∧ β ∈ Complex.cyclotomicIntermediateField n

lemma isCyclotomicInt_iff {β : ℂ} :
    IsCyclotomicInt β ↔
      IsIntegral ℤ β ∧ ∃ n : ℕ, 0 < n ∧ β ∈ Complex.cyclotomicIntermediateField n := Iff.rfl

lemma IsCyclotomicInt.isIntegral {β : ℂ} (hβ : IsCyclotomicInt β) : IsIntegral ℤ β := hβ.1

lemma IsCyclotomicInt.exists_mem_cyclotomic {β : ℂ} (hβ : IsCyclotomicInt β) :
    ∃ n : ℕ, 0 < n ∧ β ∈ Complex.cyclotomicIntermediateField n := hβ.2

/-- A finite sum of roots of unity is a cyclotomic integer. -/
lemma isCyclotomicInt_of_eq_sum_rootsOfUnity {β : ℂ} {k : ℕ} (f : Fin k → ℂ)
    (hf : ∀ i, IsRootOfUnity (f i)) (hβ : β = ∑ i, f i) : IsCyclotomicInt β := by
  subst hβ
  refine ⟨IsIntegral.sum _ fun i _ ↦ (hf i).isIntegral, ?_⟩
  choose n hn hpow using hf
  let N := ∏ i : Fin k, n i
  have hN : 0 < N := Finset.prod_pos fun i _ ↦ hn i
  have : NeZero N := ⟨hN.ne'⟩
  refine ⟨N, hN, sum_mem fun i _ ↦ ?_⟩
  have hdvd : n i ∣ N := Finset.dvd_prod_of_mem n (Finset.mem_univ i)
  rcases hdvd with ⟨m, hm⟩
  have hpowN : f i ^ N = 1 := by rw [hm, pow_mul, hpow i, one_pow]
  exact Complex.mem_cyclotomicIntermediateField_of_pow_eq_one hpowN

/-- A complex number is a cyclotomic integer if and only if it is a finite sum of roots of unity.
The forward direction uses that the ring of integers of `ℚ(ζ_n)` is `ℤ[ζ_n]`. -/
lemma isCyclotomicInt_iff_exists_sum_rootsOfUnity (β : ℂ) :
    IsCyclotomicInt β ↔
      ∃ (k : ℕ) (f : Fin k → ℂ), (∀ i, IsRootOfUnity (f i)) ∧ β = ∑ i, f i := by
  constructor
  · rintro ⟨hint, n, hn, hmem⟩
    have : NeZero n := ⟨hn.ne'⟩
    let K := Complex.cyclotomicIntermediateField n
    let βK : K := ⟨β, hmem⟩
    have hintK : IsIntegral ℤ βK := by
      rcases hint with ⟨p, hpm, hp0⟩
      refine ⟨p, hpm, ?_⟩
      apply K.val.injective
      rw [map_zero]
      have hcomp : K.val.toRingHom.comp (algebraMap ℤ K) = algebraMap ℤ ℂ :=
        RingHom.ext_int _ _
      have hmap : K.val.toRingHom (Polynomial.eval₂ (algebraMap ℤ K) βK p) =
          Polynomial.eval₂ (algebraMap ℤ ℂ) β p := by
        rw [Polynomial.hom_eval₂, hcomp]; rfl
      simpa [Polynomial.aeval_def] using hmap.trans hp0
    let ζK : K := ⟨zeta n, zeta_mem_cyclotomicIntermediateField⟩
    have hprimK : IsPrimitiveRoot ζK n := by
      have hprimC : IsPrimitiveRoot (K.val ζK) n := isPrimitiveRoot_zeta hn
      exact IsPrimitiveRoot.of_map_of_injective hprimC K.val.injective
    have hIC := IsCyclotomicExtension.Rat.isIntegralClosure_adjoin_singleton (n := n) (K := K)
      hprimK
    obtain ⟨y, hy⟩ := hIC.isIntegral_iff.mp hintK
    have hy_mem : (y : K) ∈ (Algebra.adjoin ℤ ({ζK} : Set K) : Set K) := y.property
    have hrange : (Algebra.adjoin ℤ ({ζK} : Set K) : Subalgebra ℤ K) =
        (Polynomial.aeval ζK : ℤ[X] →ₐ[ℤ] K).range :=
      Algebra.adjoin_singleton_eq_range_aeval ℤ ζK
    have hy_range : (y : K) ∈ (Polynomial.aeval ζK : ℤ[X] →ₐ[ℤ] K).range := by
      rwa [← hrange]
    rcases hy_range with ⟨p, hp⟩
    have hβ_eq : β = ∑ i ∈ p.support, (p.coeff i : ℂ) * zeta n ^ i := by
      have hval : K.val (Polynomial.aeval ζK p) = β := by
        have h1 : Polynomial.aeval ζK p = βK := hp.trans hy
        exact congr_arg Subtype.val h1
      rw [← hval, Polynomial.aeval_eq_sum_range, map_sum]
      symm
      have hsub : p.support ⊆ Finset.range (p.natDegree + 1) := fun i hi =>
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_mem_supp i hi))
      rw [Finset.sum_subset hsub]
      · apply Finset.sum_congr rfl
        intro i _
        simp [ζK, zsmul_eq_mul]
      · intro i _ hi
        rw [Polynomial.notMem_support_iff.mp hi]
        simp
    let terms : List ℂ :=
      p.support.toList.flatMap fun i =>
        List.replicate (p.coeff i).natAbs
          (if 0 ≤ p.coeff i then zeta n ^ i else -(zeta n ^ i))
    refine ⟨terms.length, fun j => terms.get j, fun j => ?_, ?_⟩
    · dsimp only
      have hj := List.get_mem terms j
      rw [List.mem_flatMap] at hj
      rcases hj with ⟨i, _, hrep⟩
      rw [List.mem_replicate] at hrep
      rw [hrep.right]
      split_ifs
      · exact (isRootOfUnity_zeta hn).pow i
      · exact ((isRootOfUnity_zeta hn).pow i).neg
    · rw [list_sum_eq_fin_sum, list_sum_flatMap, hβ_eq, ← Finset.sum_map_toList]
      congr 1
      apply List.map_congr_left
      intro i _
      rw [List.sum_replicate, nsmul_eq_mul]
      split_ifs with h0
      · have hc : ((p.coeff i).natAbs : ℂ) = (p.coeff i : ℂ) := by
          rw [← Int.cast_natCast, Int.natAbs_of_nonneg h0]
        rw [hc]
      · have hlt : p.coeff i < 0 := lt_of_not_ge h0
        have hc : ((p.coeff i).natAbs : ℂ) = -(p.coeff i : ℂ) := by
          rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonpos hlt.le, Int.cast_neg]
        rw [hc]; ring
  · rintro ⟨k, f, hf, hβ⟩
    exact isCyclotomicInt_of_eq_sum_rootsOfUnity f hf hβ

lemma IsCyclotomicInt.isAlgebraic {β : ℂ} (hβ : IsCyclotomicInt β) : IsAlgebraic ℚ β :=
  hβ.1.tower_top.isAlgebraic

lemma IsCyclotomicInt.zero : IsCyclotomicInt 0 :=
  ⟨isIntegral_zero, 1, Nat.one_pos, zero_mem _⟩

lemma IsCyclotomicInt.one : IsCyclotomicInt 1 :=
  ⟨isIntegral_one, 1, Nat.one_pos, one_mem _⟩

/-- A root of unity is a cyclotomic integer. -/
lemma IsCyclotomicInt.of_isRootOfUnity {z : ℂ} (hz : IsRootOfUnity z) : IsCyclotomicInt z := by
  refine ⟨hz.isIntegral, ?_⟩
  rcases hz with ⟨n, hn, hpow⟩
  have : NeZero n := ⟨hn.ne'⟩
  exact ⟨n, hn, Complex.mem_cyclotomicIntermediateField_of_pow_eq_one hpow⟩

lemma IsCyclotomicInt.add {α β : ℂ} (hα : IsCyclotomicInt α) (hβ : IsCyclotomicInt β) :
    IsCyclotomicInt (α + β) := by
  rcases hα with ⟨ha, m, hm, hma⟩
  rcases hβ with ⟨hb, n, hn, hnb⟩
  refine ⟨ha.add hb, m * n, Nat.mul_pos hm hn, ?_⟩
  exact add_mem
    (Complex.cyclotomicIntermediateField_le_of_dvd (Nat.mul_pos hm hn).ne' (dvd_mul_right m n) hma)
    (Complex.cyclotomicIntermediateField_le_of_dvd (Nat.mul_pos hm hn).ne' (dvd_mul_left n m) hnb)

lemma IsCyclotomicInt.neg {β : ℂ} (hβ : IsCyclotomicInt β) : IsCyclotomicInt (-β) := by
  rcases hβ with ⟨hb, n, hn, hnb⟩
  exact ⟨hb.neg, n, hn, neg_mem hnb⟩

lemma IsCyclotomicInt.sub {α β : ℂ} (hα : IsCyclotomicInt α) (hβ : IsCyclotomicInt β) :
    IsCyclotomicInt (α - β) := by
  simpa [sub_eq_add_neg] using hα.add hβ.neg

lemma IsCyclotomicInt.mul {α β : ℂ} (hα : IsCyclotomicInt α) (hβ : IsCyclotomicInt β) :
    IsCyclotomicInt (α * β) := by
  rcases hα with ⟨ha, m, hm, hma⟩
  rcases hβ with ⟨hb, n, hn, hnb⟩
  refine ⟨ha.mul hb, m * n, Nat.mul_pos hm hn, ?_⟩
  exact mul_mem
    (Complex.cyclotomicIntermediateField_le_of_dvd (Nat.mul_pos hm hn).ne' (dvd_mul_right m n) hma)
    (Complex.cyclotomicIntermediateField_le_of_dvd (Nat.mul_pos hm hn).ne' (dvd_mul_left n m) hnb)

/-- The complex conjugate of a cyclotomic integer is a cyclotomic integer. -/
protected lemma IsCyclotomicInt.star {β : ℂ} (hβ : IsCyclotomicInt β) :
    IsCyclotomicInt (star β) := by
  obtain ⟨k, f, hf, rfl⟩ := (isCyclotomicInt_iff_exists_sum_rootsOfUnity β).mp hβ
  exact isCyclotomicInt_of_eq_sum_rootsOfUnity (fun i => star (f i))
    (fun i => (hf i).star) (map_sum (starRingEnd ℂ) _ _)

/-! ### The number of roots of unity needed to write `β` -/

/-- **Definition 2.0.1.** `numRoots β` (the paper's `𝒩(β)`) is the least `k` such that `β` is
a sum of `k` roots of unity. It is `0` if `β` is not a cyclotomic integer. -/
noncomputable def numRoots (β : ℂ) : ℕ :=
  sInf { k : ℕ | ∃ f : Fin k → ℂ, (∀ i, IsRootOfUnity (f i)) ∧ β = ∑ i, f i }

/-- A cyclotomic integer `β` is a sum of exactly `numRoots β` roots of unity. -/
lemma numRoots_mem_of_isCyclotomicInt {β : ℂ} (hβ : IsCyclotomicInt β) :
    ∃ f : Fin (numRoots β) → ℂ, (∀ i, IsRootOfUnity (f i)) ∧ β = ∑ i, f i := by
  obtain ⟨k, f, hf, hsum⟩ := (isCyclotomicInt_iff_exists_sum_rootsOfUnity β).mp hβ
  exact Nat.sInf_mem (s := { k : ℕ | ∃ f : Fin k → ℂ, (∀ i, IsRootOfUnity (f i)) ∧ β = ∑ i, f i })
    ⟨k, f, hf, hsum⟩

/-- If `β` is a sum of `k` roots of unity, then `numRoots β ≤ k`. -/
lemma numRoots_le_of_eq_sum {β : ℂ} {k : ℕ} (f : Fin k → ℂ)
    (hf : ∀ i, IsRootOfUnity (f i)) (hβ : β = ∑ i, f i) : numRoots β ≤ k :=
  Nat.sInf_le ⟨f, hf, hβ⟩

lemma numRoots_zero : numRoots 0 = 0 := by
  apply Nat.eq_zero_of_le_zero
  exact numRoots_le_of_eq_sum Fin.elim0 (fun i => i.elim0) (by simp)

/-- For a cyclotomic integer `β`, `numRoots β = 0` if and only if `β = 0`. -/
lemma numRoots_eq_zero_iff {β : ℂ} (hβ : IsCyclotomicInt β) : numRoots β = 0 ↔ β = 0 := by
  constructor
  · intro h
    obtain ⟨f, _, hf⟩ := numRoots_mem_of_isCyclotomicInt hβ
    have h0 : ∑ i : Fin (numRoots β), f i = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      exact absurd i.isLt (by omega)
    exact hf.trans h0
  · rintro rfl; exact numRoots_zero

lemma numRoots_pos_of_ne_zero {β : ℂ} (hβ : IsCyclotomicInt β) (hne : β ≠ 0) :
    0 < numRoots β :=
  Nat.pos_of_ne_zero (mt (numRoots_eq_zero_iff hβ).mp hne)

/-- For a cyclotomic integer `β`, `numRoots β = 1` if and only if `β` is a root of unity. -/
lemma numRoots_eq_one_iff {β : ℂ} (hβ : IsCyclotomicInt β) :
    numRoots β = 1 ↔ IsRootOfUnity β := by
  constructor
  · intro h
    obtain ⟨f, hf, hsum⟩ := numRoots_mem_of_isCyclotomicInt hβ
    have hsum' : ∑ i : Fin (numRoots β), f i = f ⟨0, by omega⟩ := by
      have : (Finset.univ : Finset (Fin (numRoots β))) = {⟨0, by omega⟩} := by
        ext i; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        ext; omega
      rw [this, Finset.sum_singleton]
    rw [hsum, hsum']
    exact hf _
  · intro hroot
    have hle : numRoots β ≤ 1 :=
      numRoots_le_of_eq_sum (fun _ : Fin 1 => β) (fun _ => hroot) (by simp)
    have hpos : 0 < numRoots β := numRoots_pos_of_ne_zero hβ hroot.ne_zero
    omega

/-- `numRoots` is subadditive on cyclotomic integers. -/
lemma numRoots_add_le {α β : ℂ} (hα : IsCyclotomicInt α) (hβ : IsCyclotomicInt β) :
    numRoots (α + β) ≤ numRoots α + numRoots β := by
  obtain ⟨f, hf, hsumf⟩ := numRoots_mem_of_isCyclotomicInt hα
  obtain ⟨g, hg, hsumg⟩ := numRoots_mem_of_isCyclotomicInt hβ
  refine numRoots_le_of_eq_sum (Fin.append f g) (fun i => ?_) ?_
  · refine Fin.addCases (fun a => ?_) (fun b => ?_) i
    · simpa using hf a
    · simpa using hg b
  · rw [Fin.sum_univ_add]
    simp [hsumf, hsumg]

/-- `numRoots` of a cyclotomic integer is invariant under multiplication by a root of unity. -/
lemma numRoots_mul_rootOfUnity {β ξ : ℂ} (hβ : IsCyclotomicInt β) (hξ : IsRootOfUnity ξ) :
    numRoots (ξ * β) = numRoots β := by
  have hle : ∀ {x u : ℂ}, IsCyclotomicInt x → IsRootOfUnity u →
      numRoots (u * x) ≤ numRoots x := by
    intro x u hx hu
    obtain ⟨f, hf, hsum⟩ := numRoots_mem_of_isCyclotomicInt hx
    refine numRoots_le_of_eq_sum (fun i => u * f i) (fun i => hu.mul (hf i)) ?_
    rw [← Finset.mul_sum]
    exact congr_arg (u * ·) hsum
  have hξβ : IsCyclotomicInt (ξ * β) := (IsCyclotomicInt.of_isRootOfUnity hξ).mul hβ
  apply le_antisymm (hle hβ hξ)
  have h1 := hle hξβ hξ.inv
  rwa [← mul_assoc, inv_mul_cancel₀ hξ.ne_zero, one_mul] at h1

lemma numRoots_neg {β : ℂ} (hβ : IsCyclotomicInt β) : numRoots (-β) = numRoots β := by
  simpa using numRoots_mul_rootOfUnity hβ isRootOfUnity_neg_one

/-- `numRoots` of a cyclotomic integer is invariant under complex conjugation. -/
lemma numRoots_star {β : ℂ} (hβ : IsCyclotomicInt β) : numRoots (star β) = numRoots β := by
  have hle : ∀ {x : ℂ}, IsCyclotomicInt x → numRoots (star x) ≤ numRoots x := by
    intro x hx
    obtain ⟨f, hf, hsum⟩ := numRoots_mem_of_isCyclotomicInt hx
    refine numRoots_le_of_eq_sum (fun i => star (f i)) (fun i => (hf i).star) ?_
    rw [← star_sum]
    exact congr_arg star hsum
  apply le_antisymm (hle hβ)
  simpa [star_star] using hle hβ.star

/-- `numRoots` of a cyclotomic integer is invariant under every ring automorphism of `ℂ`. -/
lemma numRoots_map_ringEquiv {β : ℂ} (hβ : IsCyclotomicInt β) (σ : ℂ ≃+* ℂ) :
    numRoots (σ β) = numRoots β := by
  have hle : ∀ {x : ℂ} (τ : ℂ ≃+* ℂ), IsCyclotomicInt x → numRoots (τ x) ≤ numRoots x := by
    intro x τ hx
    obtain ⟨f, hf, hsum⟩ := numRoots_mem_of_isCyclotomicInt hx
    refine numRoots_le_of_eq_sum (fun i => τ (f i)) (fun i => (hf i).map_ringHom τ.toRingHom) ?_
    rw [← map_sum]
    exact congr_arg τ hsum
  have hσβ : IsCyclotomicInt (σ β) := by
    obtain ⟨f, hf, hsum⟩ := numRoots_mem_of_isCyclotomicInt hβ
    exact isCyclotomicInt_of_eq_sum_rootsOfUnity (fun i => σ (f i))
      (fun i => (hf i).map_ringHom σ.toRingHom) (by rw [← map_sum]; exact congr_arg σ hsum)
  apply le_antisymm (hle σ hβ)
  simpa using hle σ.symm hσβ

/-! ### Galois conjugates, house, and normalized trace -/

/-- Two complex numbers are Galois conjugate over `ℚ` if they are algebraic over `ℚ` with the
same minimal polynomial. -/
def IsGaloisConjugate (α β : ℂ) : Prop :=
  IsAlgebraic ℚ α ∧ minpoly ℚ α = minpoly ℚ β

lemma isGaloisConjugate_iff {α β : ℂ} :
    IsGaloisConjugate α β ↔ IsAlgebraic ℚ α ∧ minpoly ℚ α = minpoly ℚ β := Iff.rfl

/-- If `α` and `β` are Galois conjugate, then `β` is algebraic (as `α` is, by definition). -/
lemma IsGaloisConjugate.isAlgebraic_right {α β : ℂ} (h : IsGaloisConjugate α β) :
    IsAlgebraic ℚ β := by
  by_contra hnb
  have h0 : minpoly ℚ β = 0 := minpoly.eq_zero (fun hi => hnb hi.isAlgebraic)
  exact minpoly.ne_zero h.left.isIntegral (h.right.trans h0)

lemma IsGaloisConjugate.symm {α β : ℂ} (h : IsGaloisConjugate α β) : IsGaloisConjugate β α :=
  ⟨h.isAlgebraic_right, h.right.symm⟩

lemma IsGaloisConjugate.refl {α : ℂ} (hα : IsAlgebraic ℚ α) : IsGaloisConjugate α α :=
  ⟨hα, rfl⟩

lemma IsGaloisConjugate.trans {α β γ : ℂ} (h1 : IsGaloisConjugate α β)
    (h2 : IsGaloisConjugate β γ) : IsGaloisConjugate α γ :=
  ⟨h1.left, h1.right.trans h2.right⟩

lemma IsGaloisConjugate.mem_rootSet {α β : ℂ} (h : IsGaloisConjugate α β) :
    β ∈ (minpoly ℚ α).rootSet ℂ := by
  rw [h.right, Polynomial.mem_rootSet]
  exact ⟨minpoly.ne_zero h.isAlgebraic_right.isIntegral, minpoly.aeval ℚ β⟩

/-- For algebraic `α`, the Galois conjugates of `α` are the complex roots of its minimal
polynomial over `ℚ`. -/
lemma isGaloisConjugate_iff_mem_rootSet {α β : ℂ} (hα : IsAlgebraic ℚ α) :
    IsGaloisConjugate α β ↔ β ∈ (minpoly ℚ α).rootSet ℂ := by
  constructor
  · exact IsGaloisConjugate.mem_rootSet
  · intro hmem
    rw [Polynomial.mem_rootSet] at hmem
    refine ⟨hα, ?_⟩
    have hirr : Irreducible (minpoly ℚ α) := minpoly.irreducible hα.isIntegral
    have hdvd : minpoly ℚ β ∣ minpoly ℚ α := minpoly.dvd ℚ β hmem.right
    have hβ_int : IsIntegral ℚ β := ⟨minpoly ℚ α, minpoly.monic hα.isIntegral, hmem.right⟩
    have hmon1 : (minpoly ℚ α).Monic := minpoly.monic hα.isIntegral
    have hmon2 : (minpoly ℚ β).Monic := minpoly.monic hβ_int
    rcases hirr.dvd_iff.mp hdvd with hunit | hassoc
    · exact absurd hunit (minpoly.irreducible hβ_int).not_isUnit
    · exact Polynomial.eq_of_monic_of_associated hmon1 hmon2 hassoc

/-- A complex number is **totally real** if it is algebraic over `ℚ` and all of its Galois
conjugates over `ℚ` are real. -/
def IsTotallyReal (β : ℂ) : Prop :=
  IsAlgebraic ℚ β ∧ ∀ z ∈ (minpoly ℚ β).rootSet ℂ, z.im = 0

lemma isTotallyReal_iff {β : ℂ} :
    IsTotallyReal β ↔ IsAlgebraic ℚ β ∧ ∀ z ∈ (minpoly ℚ β).rootSet ℂ, z.im = 0 := Iff.rfl

lemma IsTotallyReal.isAlgebraic {β : ℂ} (h : IsTotallyReal β) : IsAlgebraic ℚ β := h.left

lemma IsTotallyReal.conj_im_eq_zero {β z : ℂ} (h : IsTotallyReal β)
    (hz : z ∈ (minpoly ℚ β).rootSet ℂ) : z.im = 0 := h.right z hz

/-- A totally real number is real. -/
lemma IsTotallyReal.im_eq_zero {β : ℂ} (h : IsTotallyReal β) : β.im = 0 :=
  h.right β ((isGaloisConjugate_iff_mem_rootSet h.left).mp (IsGaloisConjugate.refl h.left))

/-- The finite set of complex Galois conjugates of `β`: the complex roots of the minimal
polynomial of `β` over `ℚ` (empty if `β` is not algebraic). -/
noncomputable def conjFinset (β : ℂ) : Finset ℂ :=
  ((minpoly ℚ β).map (algebraMap ℚ ℂ)).roots.toFinset

/-- For algebraic `β`, `conjFinset β` is the set of complex roots of the minimal polynomial of
`β` over `ℚ`. -/
lemma mem_conjFinset_iff {β z : ℂ} (hβ : IsAlgebraic ℚ β) :
    z ∈ conjFinset β ↔ z ∈ (minpoly ℚ β).rootSet ℂ := by
  have hne : minpoly ℚ β ≠ 0 := minpoly.ne_zero hβ.isIntegral
  have hne' : (minpoly ℚ β).map (algebraMap ℚ ℂ) ≠ 0 := Polynomial.map_ne_zero hne
  rw [conjFinset, Multiset.mem_toFinset, Polynomial.mem_roots hne', Polynomial.IsRoot.def,
    ← Polynomial.eval₂_eq_eval_map, ← Polynomial.aeval_def, Polynomial.mem_rootSet]
  simp [hne]

lemma self_mem_conjFinset {β : ℂ} (hβ : IsAlgebraic ℚ β) : β ∈ conjFinset β := by
  rw [mem_conjFinset_iff hβ]
  exact (isGaloisConjugate_iff_mem_rootSet hβ).mp (IsGaloisConjugate.refl hβ)

lemma conjFinset_nonempty {β : ℂ} (hβ : IsAlgebraic ℚ β) : (conjFinset β).Nonempty :=
  ⟨β, self_mem_conjFinset hβ⟩

/-- The number of Galois conjugates of an algebraic number is the degree of its minimal
polynomial. -/
lemma card_conjFinset {β : ℂ} (hβ : IsAlgebraic ℚ β) :
    (conjFinset β).card = (minpoly ℚ β).natDegree := by
  have hsep : ((minpoly ℚ β).map (algebraMap ℚ ℂ)).Separable :=
    (minpoly.irreducible hβ.isIntegral).separable.map
  have hnodup : ((minpoly ℚ β).map (algebraMap ℚ ℂ)).roots.Nodup :=
    Polynomial.nodup_roots hsep
  have hcard_roots : ((minpoly ℚ β).map (algebraMap ℚ ℂ)).roots.card =
      ((minpoly ℚ β).map (algebraMap ℚ ℂ)).natDegree :=
    (IsAlgClosed.splits _).natDegree_eq_card_roots.symm
  rw [conjFinset, Multiset.toFinset_card_of_nodup hnodup, hcard_roots,
    Polynomial.natDegree_map]

/-- **Definition 2.0.2.** The **house** of an algebraic number `β : ℂ`: the maximum of the
absolute values of its Galois conjugates over `ℚ` (and `0` if `β` is not algebraic). -/
noncomputable def house (β : ℂ) : ℝ :=
  open Classical in
  if h : IsAlgebraic ℚ β then
    (conjFinset β).sup' (conjFinset_nonempty h) (fun z => ‖z‖)
  else 0

/-- **Definition 2.0.2.** The **normalized trace** of an algebraic number `β : ℂ` (the paper's
`ℳ(β)`): the average of `|z|²` over the Galois conjugates `z` of `β` over `ℚ` (and `0` if `β`
is not algebraic). -/
noncomputable def normTrace (β : ℂ) : ℝ :=
  open Classical in
  if IsAlgebraic ℚ β then
    (∑ z ∈ conjFinset β, ‖z‖ ^ 2) / ((conjFinset β).card : ℝ)
  else 0

lemma house_of_isAlgebraic {β : ℂ} (hβ : IsAlgebraic ℚ β) :
    house β = (conjFinset β).sup' (conjFinset_nonempty hβ) (fun z => ‖z‖) := by
  simp [house, hβ]

lemma normTrace_of_isAlgebraic {β : ℂ} (hβ : IsAlgebraic ℚ β) :
    normTrace β = (∑ z ∈ conjFinset β, ‖z‖ ^ 2) / ((conjFinset β).card : ℝ) := by
  simp [normTrace, hβ]

lemma house_nonneg (β : ℂ) : 0 ≤ house β := by
  by_cases h : IsAlgebraic ℚ β
  · rw [house_of_isAlgebraic h]
    exact le_trans (norm_nonneg β)
      (Finset.le_sup' (f := fun z : ℂ => ‖z‖) (self_mem_conjFinset h))
  · simp [house, h]

/-- Every Galois conjugate of `β` has absolute value at most `house β`. -/
lemma norm_le_house {β z : ℂ} (hβ : IsAlgebraic ℚ β) (hz : z ∈ (minpoly ℚ β).rootSet ℂ) :
    ‖z‖ ≤ house β := by
  rw [house_of_isAlgebraic hβ]
  exact Finset.le_sup' (f := fun w : ℂ => ‖w‖) ((mem_conjFinset_iff hβ).mpr hz)

lemma self_norm_le_house {β : ℂ} (hβ : IsAlgebraic ℚ β) : ‖β‖ ≤ house β :=
  norm_le_house hβ ((isGaloisConjugate_iff_mem_rootSet hβ).mp (IsGaloisConjugate.refl hβ))

/-- `house β ≤ B` if and only if every Galois conjugate of `β` has absolute value at most `B`. -/
lemma house_le_iff {β : ℂ} (hβ : IsAlgebraic ℚ β) {B : ℝ} :
    house β ≤ B ↔ ∀ z ∈ (minpoly ℚ β).rootSet ℂ, ‖z‖ ≤ B := by
  rw [house_of_isAlgebraic hβ, Finset.sup'_le_iff]
  constructor
  · intro h z hz; exact h z ((mem_conjFinset_iff hβ).mpr hz)
  · intro h z hz; exact h z ((mem_conjFinset_iff hβ).mp hz)

/-- The house is attained by some Galois conjugate. -/
lemma exists_conjugate_norm_eq_house {β : ℂ} (hβ : IsAlgebraic ℚ β) :
    ∃ z ∈ (minpoly ℚ β).rootSet ℂ, ‖z‖ = house β := by
  obtain ⟨z, hz, hmax⟩ := Finset.exists_mem_eq_sup' (conjFinset_nonempty hβ) (fun w : ℂ => ‖w‖)
  exact ⟨z, (mem_conjFinset_iff hβ).mp hz, by rw [house_of_isAlgebraic hβ, hmax]⟩

lemma normTrace_nonneg (β : ℂ) : 0 ≤ normTrace β := by
  by_cases h : IsAlgebraic ℚ β
  · rw [normTrace_of_isAlgebraic h]
    exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
  · simp [normTrace, h]

/-- The inequality `normTrace β ≤ house β ^ 2` of Section 2: an average of the `|z|²` is at most
their maximum. -/
lemma normTrace_le_house_sq {β : ℂ} (hβ : IsAlgebraic ℚ β) :
    normTrace β ≤ house β ^ 2 := by
  rw [normTrace_of_isAlgebraic hβ]
  have hcard_pos : (0 : ℝ) < ((conjFinset β).card : ℝ) := by
    exact_mod_cast (conjFinset_nonempty hβ).card_pos
  rw [div_le_iff₀ hcard_pos]
  calc
    ∑ z ∈ conjFinset β, ‖z‖ ^ 2
        ≤ ∑ _z ∈ conjFinset β, house β ^ 2 := by
          apply Finset.sum_le_sum
          intro z hz
          have hle := norm_le_house hβ ((mem_conjFinset_iff hβ).mp hz)
          exact pow_le_pow_left₀ (norm_nonneg z) hle 2
    _ = house β ^ 2 * ((conjFinset β).card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Galois conjugate numbers have the same house. -/
lemma house_eq_of_isGaloisConjugate {α β : ℂ} (h : IsGaloisConjugate α β) :
    house α = house β := by
  rw [house_of_isAlgebraic h.left, house_of_isAlgebraic h.isAlgebraic_right]
  have hset : conjFinset α = conjFinset β := by simp [conjFinset, h.right]
  simp [hset]

/-- Galois conjugate numbers have the same normalized trace. -/
lemma normTrace_eq_of_isGaloisConjugate {α β : ℂ} (h : IsGaloisConjugate α β) :
    normTrace α = normTrace β := by
  rw [normTrace_of_isAlgebraic h.left, normTrace_of_isAlgebraic h.isAlgebraic_right]
  have hset : conjFinset α = conjFinset β := by simp [conjFinset, h.right]
  simp [hset]

lemma house_zero : house 0 = 0 := by
  have h0 : IsAlgebraic ℚ (0 : ℂ) := isIntegral_zero.isAlgebraic
  apply le_antisymm _ (house_nonneg 0)
  rw [house_le_iff h0]
  intro z hz
  rw [minpoly.zero, Polynomial.mem_rootSet] at hz
  have : z = 0 := by simpa using hz.right
  simp [this]

lemma normTrace_zero : normTrace 0 = 0 := by
  have h0 : IsAlgebraic ℚ (0 : ℂ) := isIntegral_zero.isAlgebraic
  apply le_antisymm _ (normTrace_nonneg 0)
  calc normTrace 0 ≤ house 0 ^ 2 := normTrace_le_house_sq h0
    _ = 0 := by simp [house_zero]

private lemma norm_multiset_prod_complex (s : Multiset ℂ) :
    ‖s.prod‖ = (s.map (fun z : ℂ => ‖z‖)).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih => simp [ih]

private lemma finset_prod_rpow_eq {ι : Type*} (s : Finset ι) (f : ι → ℝ) (p : ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∏ i ∈ s, f i ^ p = (∏ i ∈ s, f i) ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.prod_insert hat,
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]
    rw [Real.mul_rpow (hf a (Finset.mem_insert_self a t))
      (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))]

/-- The product of the absolute values of the conjugates of a nonzero algebraic integer `β` (the
absolute value of the norm of `β` from `ℚ(β)` to `ℚ`) is at least `1`. -/
lemma prod_conjFinset_norm_ge_one {β : ℂ} (hint : IsIntegral ℤ β) (hne : β ≠ 0) :
    1 ≤ ∏ z ∈ conjFinset β, ‖z‖ := by
  have hβ : IsAlgebraic ℚ β := hint.tower_top.isAlgebraic
  have hmin : minpoly ℚ β = (minpoly ℤ β).map (algebraMap ℤ ℚ) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint
  have hmap : (minpoly ℚ β).map (algebraMap ℚ ℂ) = (minpoly ℤ β).map (algebraMap ℤ ℂ) := by
    rw [hmin, Polynomial.map_map]; rfl
  have hmon : ((minpoly ℚ β).map (algebraMap ℚ ℂ)).Monic :=
    (minpoly.monic hβ.isIntegral).map _
  have hsplit : ((minpoly ℚ β).map (algebraMap ℚ ℂ)).Splits :=
    IsAlgClosed.splits _
  have hprod_eq : ((minpoly ℚ β).map (algebraMap ℚ ℂ)).eval 0 =
      (-1) ^ ((minpoly ℚ β).map (algebraMap ℚ ℂ)).natDegree *
      ((minpoly ℚ β).map (algebraMap ℚ ℂ)).roots.prod := by
    have hp := hsplit.eq_prod_roots_of_monic hmon
    have hev := congr_arg (Polynomial.eval 0) hp
    simp only [Polynomial.eval_multiset_prod, Multiset.map_map, Function.comp_def,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, zero_sub] at hev
    rw [hev]
    have hneg : (((minpoly ℚ β).map (algebraMap ℚ ℂ)).roots.map (fun a => -a)).prod =
        (-1 : ℂ) ^ ((minpoly ℚ β).map (algebraMap ℚ ℂ)).roots.card *
        ((minpoly ℚ β).map (algebraMap ℚ ℂ)).roots.prod := by
      have : (fun a : ℂ => -a) = (fun a : ℂ => (-1 : ℂ) * a) := by ext a; ring
      rw [this, Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate,
        Multiset.map_id']
    rw [hneg, hsplit.natDegree_eq_card_roots]
  have hnodup : ((minpoly ℚ β).map (algebraMap ℚ ℂ)).roots.Nodup :=
    Polynomial.nodup_roots ((minpoly.irreducible hβ.isIntegral).separable.map)
  have hfinprod : ∏ z ∈ conjFinset β, ‖z‖ =
      ‖((minpoly ℚ β).map (algebraMap ℚ ℂ)).roots.prod‖ := by
    rw [conjFinset, Finset.prod_eq_multiset_prod, Multiset.toFinset_val,
      Multiset.dedup_eq_self.mpr hnodup, norm_multiset_prod_complex]
  rw [hfinprod]
  have hnorm_eval : ‖((minpoly ℚ β).map (algebraMap ℚ ℂ)).eval 0‖ =
      ‖((minpoly ℚ β).map (algebraMap ℚ ℂ)).roots.prod‖ := by
    rw [hprod_eq, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  rw [← hnorm_eval, hmap, Polynomial.eval_map, Polynomial.eval₂_at_zero]
  have hc0 : (minpoly ℤ β).coeff 0 ≠ 0 := by
    intro h0
    have hroot0 : Polynomial.IsRoot (minpoly ℤ β) 0 := by
      rw [Polynomial.IsRoot.def, ← Polynomial.coeff_zero_eq_eval_zero]; exact h0
    have hX : Polynomial.X ∣ minpoly ℤ β := by
      simpa using Polynomial.dvd_iff_isRoot.mpr hroot0
    have hirr : Irreducible (minpoly ℤ β) := minpoly.irreducible hint
    rcases hirr.dvd_iff.mp hX with hunit | hassoc
    · exact Polynomial.not_isUnit_X hunit
    · have hXeq : minpoly ℤ β = Polynomial.X :=
        Polynomial.eq_of_monic_of_associated (minpoly.monic hint) Polynomial.monic_X hassoc
      have hβ0 : Polynomial.aeval β (minpoly ℤ β) = 0 := minpoly.aeval ℤ β
      rw [hXeq] at hβ0
      exact hne (by simpa using hβ0)
  have h1 : (1 : ℤ) ≤ |(minpoly ℤ β).coeff 0| := Int.one_le_abs hc0
  have hcast : ‖(algebraMap ℤ ℂ) ((minpoly ℤ β).coeff 0)‖ = (|(minpoly ℤ β).coeff 0| : ℝ) := by
    simp
  rw [hcast]
  exact_mod_cast h1

/-- The inequality `1 ≤ normTrace β` of Section 2 for a nonzero algebraic integer `β`, by the
inequality of arithmetic and geometric means applied to `prod_conjFinset_norm_ge_one`. -/
lemma one_le_normTrace_of_ne_zero {β : ℂ} (hint : IsIntegral ℤ β) (hne : β ≠ 0) :
    1 ≤ normTrace β := by
  have hβ : IsAlgebraic ℚ β := hint.tower_top.isAlgebraic
  rw [normTrace_of_isAlgebraic hβ]
  have hcard_pos : (0 : ℝ) < ((conjFinset β).card : ℝ) := by
    exact_mod_cast (conjFinset_nonempty hβ).card_pos
  have hprod : 1 ≤ ∏ z ∈ conjFinset β, ‖z‖ ^ 2 := by
    rw [Finset.prod_pow]
    have h1 := prod_conjFinset_norm_ge_one hint hne
    nlinarith
  have hamgm := Real.geom_mean_le_arith_mean_weighted (conjFinset β)
    (fun _ => ((conjFinset β).card : ℝ)⁻¹) (fun z => ‖z‖ ^ 2)
    (fun _ _ => inv_nonneg.mpr hcard_pos.le)
    (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard_pos.ne'])
    (fun _ _ => sq_nonneg _)
  have hgeom : 1 ≤ ∏ z ∈ conjFinset β, (‖z‖ ^ 2) ^ ((conjFinset β).card : ℝ)⁻¹ := by
    rw [finset_prod_rpow_eq (conjFinset β) (fun z => ‖z‖ ^ 2) _ (fun _ _ => sq_nonneg _)]
    exact Real.one_le_rpow hprod (inv_nonneg.mpr hcard_pos.le)
  calc (1 : ℝ) ≤ ∏ z ∈ conjFinset β, (‖z‖ ^ 2) ^ ((conjFinset β).card : ℝ)⁻¹ := hgeom
    _ ≤ ∑ z ∈ conjFinset β, ((conjFinset β).card : ℝ)⁻¹ * ‖z‖ ^ 2 := hamgm
    _ = (∑ z ∈ conjFinset β, ‖z‖ ^ 2) / ((conjFinset β).card : ℝ) := by
      rw [← Finset.mul_sum, div_eq_inv_mul]

/-- For an algebraic integer `β`, `normTrace β = 0` if and only if `β = 0`. -/
lemma normTrace_eq_zero_iff {β : ℂ} (hint : IsIntegral ℤ β) : normTrace β = 0 ↔ β = 0 := by
  constructor
  · intro h
    by_contra hne
    have h1 := one_le_normTrace_of_ne_zero hint hne
    linarith
  · rintro rfl; exact normTrace_zero

/-! ### Conjugates of elements of `ℚ(ζ_n)` via `(ℤ/nℤ)ˣ` -/

/-- The image of an algebraic number `β` under `Complex.cyclotomicRingHom n u` is a root of the
minimal polynomial of `β` over `ℚ`. -/
lemma cyclotomicRingHom_mem_rootSet {n : ℕ} [NeZero n] (u : (ZMod n)ˣ) {β : ℂ}
    (hβ : IsAlgebraic ℚ β) :
    Complex.cyclotomicRingHom n u β ∈ (minpoly ℚ β).rootSet ℂ := by
  rw [Polynomial.mem_rootSet]
  refine ⟨minpoly.ne_zero hβ.isIntegral, ?_⟩
  have hmap : Polynomial.aeval (Complex.cyclotomicRingHom n u β) (minpoly ℚ β) =
      Complex.cyclotomicRingHom n u (Polynomial.aeval β (minpoly ℚ β)) := by
    rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂]
    congr 1
    ext q
    simp
  rw [hmap, minpoly.aeval, map_zero]

/-- An algebraic number `β` is Galois conjugate to its image under
`Complex.cyclotomicRingHom n u`. -/
lemma isGaloisConjugate_cyclotomicRingHom {n : ℕ} [NeZero n] (u : (ZMod n)ˣ) {β : ℂ}
    (hβ : IsAlgebraic ℚ β) :
    IsGaloisConjugate β (Complex.cyclotomicRingHom n u β) :=
  (isGaloisConjugate_iff_mem_rootSet hβ).mpr (cyclotomicRingHom_mem_rootSet u hβ)

/-- Any complex root of the minimal polynomial over `ℚ` of an element of `ℚ(ζ_n)` also lies in
`ℚ(ζ_n)` (by normality of `ℚ(ζ_n)/ℚ`). -/
lemma mem_cyclotomic_of_mem_rootSet {n : ℕ} {β z : ℂ}
    (hmem : β ∈ Complex.cyclotomicIntermediateField n) (hz : z ∈ (minpoly ℚ β).rootSet ℂ) :
    z ∈ Complex.cyclotomicIntermediateField n := by
  let K := Complex.cyclotomicIntermediateField n
  have : FiniteDimensional ℚ K := IsCyclotomicExtension.finiteDimensional {n} ℚ K
  have hgal : IsGalois ℚ K := IsCyclotomicExtension.isGalois {n} ℚ K
  have hnormal : Normal ℚ K := hgal.to_normal
  have hβ : IsAlgebraic ℚ β :=
    (Algebra.IsIntegral.isIntegral (⟨β, hmem⟩ : K)).map K.val |>.isAlgebraic
  have hminK : minpoly ℚ (⟨β, hmem⟩ : K) = minpoly ℚ β :=
    (minpoly.algHom_eq K.val K.val.injective ⟨β, hmem⟩).symm
  have hsplitK : ((minpoly ℚ (⟨β, hmem⟩ : K)).map (algebraMap ℚ K)).Splits := hnormal.splits _
  rw [hminK] at hsplitK
  have hcardC : ((minpoly ℚ β).map (algebraMap ℚ ℂ)).roots.card = (minpoly ℚ β).natDegree := by
    have := (IsAlgClosed.splits ((minpoly ℚ β).map (algebraMap ℚ ℂ))).natDegree_eq_card_roots
    rw [Polynomial.natDegree_map] at this
    exact this.symm
  have hcardK : ((minpoly ℚ β).map (algebraMap ℚ K)).roots.card = (minpoly ℚ β).natDegree := by
    have := hsplitK.natDegree_eq_card_roots
    rw [Polynomial.natDegree_map] at this
    exact this.symm
  have hmap_roots : (((minpoly ℚ β).map (algebraMap ℚ K)).roots.map K.val) =
      ((minpoly ℚ β).map (algebraMap ℚ ℂ)).roots := by
    have hsub : (((minpoly ℚ β).map (algebraMap ℚ K)).roots.map K.val) ≤
        ((minpoly ℚ β).map (algebraMap ℚ ℂ)).roots := by
      have hcomp : (minpoly ℚ β).map (algebraMap ℚ ℂ) =
          ((minpoly ℚ β).map (algebraMap ℚ K)).map K.val := by
        rw [Polynomial.map_map]; rfl
      rw [hcomp]
      exact Polynomial.map_roots_le
        (Polynomial.map_ne_zero (Polynomial.map_ne_zero (minpoly.ne_zero hβ.isIntegral)))
    exact Multiset.eq_of_le_of_card_le hsub (by simp [hcardK, hcardC])
  have hzroot : z ∈ ((minpoly ℚ β).map (algebraMap ℚ ℂ)).roots := by
    rw [Polynomial.mem_roots (Polynomial.map_ne_zero (minpoly.ne_zero hβ.isIntegral)),
      Polynomial.IsRoot.def, ← Polynomial.eval₂_eq_eval_map]
    exact (Polynomial.mem_rootSet.mp hz).right
  rw [← hmap_roots, Multiset.mem_map] at hzroot
  rcases hzroot with ⟨w, _, rfl⟩
  exact w.property

/-- The Galois conjugates of `β ∈ ℚ(ζ_n)` are exactly the images `σ_u β` for `u : (ℤ/nℤ)ˣ`. -/
lemma image_cyclotomicRingHom_eq_conjFinset {n : ℕ} [NeZero n] {β : ℂ}
    (hmem : β ∈ Complex.cyclotomicIntermediateField n) :
    Finset.univ.image (fun u : (ZMod n)ˣ => Complex.cyclotomicRingHom n u β) = conjFinset β := by
  let K := Complex.cyclotomicIntermediateField n
  have : FiniteDimensional ℚ K := IsCyclotomicExtension.finiteDimensional {n} ℚ K
  have hgal : IsGalois ℚ K := IsCyclotomicExtension.isGalois {n} ℚ K
  have : Normal ℚ K := hgal.to_normal
  have hβ : IsAlgebraic ℚ β :=
    (Algebra.IsIntegral.isIntegral (⟨β, hmem⟩ : K)).map K.val |>.isAlgebraic
  ext z
  simp only [Finset.mem_image, Finset.mem_univ, true_and, mem_conjFinset_iff hβ]
  constructor
  · rintro ⟨u, rfl⟩
    exact cyclotomicRingHom_mem_rootSet u hβ
  · intro hz
    have hmemz : z ∈ K := mem_cyclotomic_of_mem_rootSet hmem hz
    have hminK : minpoly ℚ (⟨β, hmem⟩ : K) = minpoly ℚ β :=
      (minpoly.algHom_eq K.val K.val.injective ⟨β, hmem⟩).symm
    have hrootK : Polynomial.aeval (⟨z, hmemz⟩ : K) (minpoly ℚ (⟨β, hmem⟩ : K)) = 0 := by
      apply K.val.injective
      rw [map_zero, hminK]
      have hmap : K.val.toRingHom (Polynomial.eval₂ (algebraMap ℚ K) ⟨z, hmemz⟩ (minpoly ℚ β)) =
          Polynomial.eval₂ (algebraMap ℚ ℂ) z (minpoly ℚ β) := by
        rw [Polynomial.hom_eval₂]; rfl
      have hrootC : Polynomial.eval₂ (algebraMap ℚ ℂ) z (minpoly ℚ β) = 0 :=
        (Polynomial.mem_rootSet.mp hz).right
      simpa [Polynomial.aeval_def] using hmap.trans hrootC
    have hβK_alg : IsAlgebraic ℚ (⟨β, hmem⟩ : K) :=
      (Algebra.IsIntegral.isIntegral (⟨β, hmem⟩ : K)).isAlgebraic
    obtain ⟨σ, hσ⟩ := minpoly.exists_algEquiv_of_root' hβK_alg hrootK
    refine ⟨Complex.cyclotomicGalEquivUnitsZMod n σ, ?_⟩
    have hσ_eq : Complex.cyclotomicSubfieldAut n (Complex.cyclotomicGalEquivUnitsZMod n σ) = σ :=
      Complex.cyclotomicSubfieldAut_cyclotomicGalEquivUnitsZMod n σ
    have hcoe : Complex.cyclotomicRingHom n (Complex.cyclotomicGalEquivUnitsZMod n σ) β =
        (Complex.cyclotomicSubfieldAut n (Complex.cyclotomicGalEquivUnitsZMod n σ) ⟨β, hmem⟩ : ℂ) :=
      Complex.cyclotomicRingEquiv_coe n _ ⟨β, hmem⟩
    rw [hcoe, hσ_eq, hσ]

/-- A real element of `ℚ(ζ_n)` is totally real, because complex conjugation is central in the
(abelian) Galois group of `ℚ(ζ_n)` over `ℚ`. -/
lemma isTotallyReal_of_mem_cyclotomic_of_im_zero {n : ℕ} [NeZero n] {β : ℂ}
    (hmem : β ∈ Complex.cyclotomicIntermediateField n) (him : β.im = 0) :
    IsTotallyReal β := by
  let K := Complex.cyclotomicIntermediateField n
  have : FiniteDimensional ℚ K := IsCyclotomicExtension.finiteDimensional {n} ℚ K
  have hβ : IsAlgebraic ℚ β :=
    (Algebra.IsIntegral.isIntegral (⟨β, hmem⟩ : K)).map K.val |>.isAlgebraic
  refine ⟨hβ, fun z hz => ?_⟩
  have hmem_im : z ∈ Finset.univ.image (fun u : (ZMod n)ˣ => Complex.cyclotomicRingHom n u β) := by
    rw [image_cyclotomicRingHom_eq_conjFinset hmem]
    exact (mem_conjFinset_iff hβ).mpr hz
  rcases Finset.mem_image.mp hmem_im with ⟨u, -, rfl⟩
  have hstarβ : star β = β := Complex.conj_eq_iff_im.mpr him
  have hmemz : Complex.cyclotomicRingHom n u β ∈ K := by
    rw [Complex.cyclotomicRingHom_apply, Complex.cyclotomicRingEquiv_coe n u ⟨β, hmem⟩]
    exact (Complex.cyclotomicSubfieldAut n u ⟨β, hmem⟩).property
  have hstar : star (Complex.cyclotomicRingHom n u β) = Complex.cyclotomicRingHom n u β := by
    have hnegz : (Complex.cyclotomicSubfieldAut n (-1)
        ⟨Complex.cyclotomicRingHom n u β, hmemz⟩ : ℂ) =
        star (Complex.cyclotomicRingHom n u β) :=
      Complex.coe_cyclotomicSubfieldAut_neg_one n ⟨Complex.cyclotomicRingHom n u β, hmemz⟩
    rw [← hnegz]
    have hsub_eq : (⟨Complex.cyclotomicRingHom n u β, hmemz⟩ : K) =
        Complex.cyclotomicSubfieldAut n u ⟨β, hmem⟩ := by
      ext; exact Complex.cyclotomicRingEquiv_coe n u ⟨β, hmem⟩
    rw [hsub_eq]
    have hcomm : Complex.cyclotomicSubfieldAut n (-1)
        (Complex.cyclotomicSubfieldAut n u ⟨β, hmem⟩) =
        Complex.cyclotomicSubfieldAut n u
        (Complex.cyclotomicSubfieldAut n (-1) ⟨β, hmem⟩) := by
      have h1 : Complex.cyclotomicSubfieldAut n (-1) * Complex.cyclotomicSubfieldAut n u =
          Complex.cyclotomicSubfieldAut n u * Complex.cyclotomicSubfieldAut n (-1) := by
        simp only [Complex.cyclotomicSubfieldAut, ← map_mul, mul_comm]
      exact congr_arg (fun e => e ⟨β, hmem⟩) h1
    rw [hcomm]
    have hfix : Complex.cyclotomicSubfieldAut n (-1) ⟨β, hmem⟩ = ⟨β, hmem⟩ := by
      ext
      have := Complex.coe_cyclotomicSubfieldAut_neg_one n ⟨β, hmem⟩
      rw [hstarβ] at this
      exact this
    rw [hfix]
    exact (Complex.cyclotomicRingEquiv_coe n u ⟨β, hmem⟩).symm
  exact Complex.conj_eq_iff_im.mp hstar

/-- For `β ∈ ℚ(ζ_n)`, `house β` is the maximum of `|σ_u β|` over `u : (ℤ/nℤ)ˣ`. -/
lemma house_eq_sup_cyclotomic {n : ℕ} [NeZero n] {β : ℂ}
    (hmem : β ∈ Complex.cyclotomicIntermediateField n) :
    house β = Finset.univ.sup' Finset.univ_nonempty
      (fun u : (ZMod n)ˣ => ‖Complex.cyclotomicRingHom n u β‖) := by
  let K := Complex.cyclotomicIntermediateField n
  have : FiniteDimensional ℚ K := IsCyclotomicExtension.finiteDimensional {n} ℚ K
  have hβ : IsAlgebraic ℚ β :=
    (Algebra.IsIntegral.isIntegral (⟨β, hmem⟩ : K)).map K.val |>.isAlgebraic
  rw [house_of_isAlgebraic hβ]
  have him : conjFinset β =
      Finset.univ.image (fun u : (ZMod n)ˣ => Complex.cyclotomicRingHom n u β) :=
    (image_cyclotomicRingHom_eq_conjFinset hmem).symm
  apply le_antisymm
  · rw [Finset.sup'_le_iff]
    intro z hz
    rw [him, Finset.mem_image] at hz
    rcases hz with ⟨u, -, rfl⟩
    exact Finset.le_sup' (f := fun u : (ZMod n)ˣ => ‖Complex.cyclotomicRingHom n u β‖)
      (Finset.mem_univ u)
  · rw [Finset.sup'_le_iff]
    intro u _
    have hmemz : Complex.cyclotomicRingHom n u β ∈ conjFinset β := by
      rw [him]; exact Finset.mem_image_of_mem _ (Finset.mem_univ u)
    exact Finset.le_sup' (f := fun z : ℂ => ‖z‖) hmemz

/-- For `β ∈ ℚ(ζ_n)`, `normTrace β` is the average of `|σ_u β|²` over `u : (ℤ/nℤ)ˣ`: the average
over the conjugates of `β` may be taken over the whole Galois group (compare Remark 2.0.3). -/
lemma normTrace_eq_avg_cyclotomic {n : ℕ} [NeZero n] {β : ℂ}
    (hmem : β ∈ Complex.cyclotomicIntermediateField n) :
    normTrace β = (∑ u : (ZMod n)ˣ, ‖Complex.cyclotomicRingHom n u β‖ ^ 2) /
      (Fintype.card (ZMod n)ˣ : ℝ) := by
  let K := Complex.cyclotomicIntermediateField n
  have : FiniteDimensional ℚ K := IsCyclotomicExtension.finiteDimensional {n} ℚ K
  have hβ : IsAlgebraic ℚ β :=
    (Algebra.IsIntegral.isIntegral (⟨β, hmem⟩ : K)).map K.val |>.isAlgebraic
  rw [normTrace_of_isAlgebraic hβ]
  let f : (ZMod n)ˣ → ℂ := fun u => Complex.cyclotomicRingHom n u β
  have hf_coe : ∀ u : (ZMod n)ˣ, f u = (Complex.cyclotomicSubfieldAut n u ⟨β, hmem⟩ : ℂ) :=
    fun u => Complex.cyclotomicRingEquiv_coe n u ⟨β, hmem⟩
  let stab : Finset (ZMod n)ˣ := Finset.univ.filter (fun u => f u = β)
  have hfiber_card : ∀ z ∈ conjFinset β,
      (Finset.univ.filter (fun u => f u = z)).card = stab.card := by
    intro z hz
    rw [← image_cyclotomicRingHom_eq_conjFinset hmem, Finset.mem_image] at hz
    rcases hz with ⟨u₀, -, rfl⟩
    refine Finset.card_bij (fun u _ => u₀⁻¹ * u) ?_ ?_ ?_
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, stab] at hu ⊢
      have h1 : Complex.cyclotomicSubfieldAut n u ⟨β, hmem⟩ =
          Complex.cyclotomicSubfieldAut n u₀ ⟨β, hmem⟩ := by
        ext; rw [← hf_coe u, ← hf_coe u₀]; exact hu
      have h2 : Complex.cyclotomicSubfieldAut n (u₀⁻¹ * u) ⟨β, hmem⟩ = ⟨β, hmem⟩ := by
        simp only [Complex.cyclotomicSubfieldAut, map_mul, map_inv, AlgEquiv.mul_apply]
        -- rewrite group inverse as `AlgEquiv.symm` and fold `cyclotomicSubfieldAut`
        change ((Complex.cyclotomicGalEquivUnitsZMod n).symm u₀).symm
          (Complex.cyclotomicSubfieldAut n u ⟨β, hmem⟩) = ⟨β, hmem⟩
        rw [h1]
        exact ((Complex.cyclotomicGalEquivUnitsZMod n).symm u₀).symm_apply_apply _
      rw [hf_coe, h2]
    · intro u₁ _ u₂ _ heq
      exact mul_left_cancel heq
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, stab] at hv
      refine ⟨u₀ * v, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have h1 : Complex.cyclotomicSubfieldAut n v ⟨β, hmem⟩ = ⟨β, hmem⟩ := by
        ext; rw [← hf_coe v]; exact hv
      have h2 : Complex.cyclotomicSubfieldAut n (u₀ * v) ⟨β, hmem⟩ =
          Complex.cyclotomicSubfieldAut n u₀ ⟨β, hmem⟩ := by
        have hmul : Complex.cyclotomicSubfieldAut n (u₀ * v) =
            Complex.cyclotomicSubfieldAut n u₀ * Complex.cyclotomicSubfieldAut n v :=
          map_mul _ u₀ v
        rw [hmul, AlgEquiv.mul_apply, h1]
      rw [hf_coe (u₀ * v), h2, ← hf_coe u₀]
  have hstab_pos : 0 < stab.card := Finset.card_pos.mpr ⟨1, by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, stab]
    rw [hf_coe 1]
    simp [Complex.cyclotomicSubfieldAut]⟩
  have hsum_eq : ∑ u : (ZMod n)ˣ, ‖f u‖ ^ 2 =
      (stab.card : ℝ) * ∑ z ∈ conjFinset β, ‖z‖ ^ 2 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := f) (t := conjFinset β)
      (fun u _ => by
        rw [← image_cyclotomicRingHom_eq_conjFinset hmem]
        exact Finset.mem_image_of_mem f (Finset.mem_univ u))]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z hz
    calc ∑ u ∈ Finset.univ.filter (fun u => f u = z), ‖f u‖ ^ 2
        = ∑ _u ∈ Finset.univ.filter (fun u => f u = z), ‖z‖ ^ 2 := by
          apply Finset.sum_congr rfl
          intro u hu
          rw [(Finset.mem_filter.mp hu).right]
      _ = ((Finset.univ.filter (fun u => f u = z)).card : ℝ) * ‖z‖ ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = (stab.card : ℝ) * ‖z‖ ^ 2 := by rw [hfiber_card z hz]
  have hcard_eq : (Fintype.card (ZMod n)ˣ : ℝ) =
      (stab.card : ℝ) * ((conjFinset β).card : ℝ) := by
    have h1 := Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ) (t := conjFinset β)
      (fun u _ => by
        rw [← image_cyclotomicRingHom_eq_conjFinset hmem]
        exact Finset.mem_image_of_mem f (Finset.mem_univ u))
    have h2 : ∑ z ∈ conjFinset β, (Finset.univ.filter (fun u => f u = z)).card =
        (conjFinset β).card * stab.card := by
      calc ∑ z ∈ conjFinset β, (Finset.univ.filter (fun u => f u = z)).card
          = ∑ _z ∈ conjFinset β, stab.card := Finset.sum_congr rfl (fun z hz => hfiber_card z hz)
        _ = (conjFinset β).card * stab.card := by rw [Finset.sum_const, smul_eq_mul]
    rw [Finset.card_univ] at h1
    rw [h1, h2, mul_comm]
    push_cast; rfl
  have hstab_ne : (stab.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hstab_pos.ne'
  rw [hsum_eq, hcard_eq, mul_div_mul_left _ _ hstab_ne]

/-! ### Comparison with `numRoots` and invariance under roots of unity -/

/-- The inequality `house β ≤ numRoots β` of Section 2 for a cyclotomic integer `β`, by the
triangle inequality applied to each conjugate. -/
lemma house_le_numRoots {β : ℂ} (hβ : IsCyclotomicInt β) : house β ≤ (numRoots β : ℝ) := by
  rw [house_le_iff hβ.isAlgebraic]
  intro z hz
  obtain ⟨f, hf, hsum⟩ := numRoots_mem_of_isCyclotomicInt hβ
  rcases hβ.2 with ⟨n, hn, _⟩
  choose m hm hpow using hf
  let N := n * ∏ i : Fin (numRoots β), m i
  have hN : 0 < N := Nat.mul_pos hn (Finset.prod_pos fun i _ => hm i)
  have : NeZero N := ⟨hN.ne'⟩
  have hmemN : β ∈ Complex.cyclotomicIntermediateField N := by
    rw [hsum]
    refine sum_mem fun i _ => ?_
    have hdvd : m i ∣ N :=
      dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem m (Finset.mem_univ i)) n
    rcases hdvd with ⟨r, hr⟩
    exact Complex.mem_cyclotomicIntermediateField_of_pow_eq_one
      (by rw [hr, pow_mul, hpow i, one_pow])
  have hz' : z ∈ Finset.univ.image (fun u : (ZMod N)ˣ => Complex.cyclotomicRingHom N u β) := by
    rw [image_cyclotomicRingHom_eq_conjFinset hmemN]
    exact (mem_conjFinset_iff hβ.isAlgebraic).mpr hz
  rcases Finset.mem_image.mp hz' with ⟨u, -, rfl⟩
  have hmap : Complex.cyclotomicRingHom N u β =
      ∑ i : Fin (numRoots β), Complex.cyclotomicRingHom N u (f i) :=
    (congr_arg (Complex.cyclotomicRingHom N u) hsum).trans (map_sum _ _ _)
  rw [hmap]
  calc ‖∑ i : Fin (numRoots β), Complex.cyclotomicRingHom N u (f i)‖
      ≤ ∑ i : Fin (numRoots β), ‖Complex.cyclotomicRingHom N u (f i)‖ := norm_sum_le _ _
    _ = ∑ _i : Fin (numRoots β), (1 : ℝ) := by
        apply Finset.sum_congr rfl
        intro i _
        exact (IsRootOfUnity.map_ringHom ⟨m i, hm i, hpow i⟩ _).norm_eq_one
    _ = (numRoots β : ℝ) := by simp

/-- `normTrace` of a cyclotomic integer is invariant under multiplication by a root of unity. -/
lemma normTrace_mul_rootOfUnity {β ξ : ℂ} (hβ : IsCyclotomicInt β) (hξ : IsRootOfUnity ξ) :
    normTrace (ξ * β) = normTrace β := by
  rcases hβ.2 with ⟨n, hn, hmem⟩
  rcases hξ with ⟨m, hm, hpow⟩
  let N := n * m
  have hN : 0 < N := Nat.mul_pos hn hm
  have : NeZero N := ⟨hN.ne'⟩
  have hmem_β : β ∈ Complex.cyclotomicIntermediateField N :=
    Complex.cyclotomicIntermediateField_le_of_dvd hN.ne' (dvd_mul_right n m) hmem
  have hmem_ξ : ξ ∈ Complex.cyclotomicIntermediateField N :=
    Complex.mem_cyclotomicIntermediateField_of_pow_eq_one
      (by rw [show N = n * m from rfl, mul_comm, pow_mul, hpow, one_pow])
  have hmem_mul : ξ * β ∈ Complex.cyclotomicIntermediateField N := mul_mem hmem_ξ hmem_β
  rw [normTrace_eq_avg_cyclotomic hmem_mul, normTrace_eq_avg_cyclotomic hmem_β]
  congr 1
  apply Finset.sum_congr rfl
  intro u _
  rw [map_mul, norm_mul, (IsRootOfUnity.map_ringHom ⟨m, hm, hpow⟩ _).norm_eq_one, one_mul]

/-- `house` of a cyclotomic integer is invariant under multiplication by a root of unity. -/
lemma house_mul_rootOfUnity {β ξ : ℂ} (hβ : IsCyclotomicInt β) (hξ : IsRootOfUnity ξ) :
    house (ξ * β) = house β := by
  rcases hβ.2 with ⟨n, hn, hmem⟩
  rcases hξ with ⟨m, hm, hpow⟩
  let N := n * m
  have hN : 0 < N := Nat.mul_pos hn hm
  have : NeZero N := ⟨hN.ne'⟩
  have hmem_β : β ∈ Complex.cyclotomicIntermediateField N :=
    Complex.cyclotomicIntermediateField_le_of_dvd hN.ne' (dvd_mul_right n m) hmem
  have hmem_ξ : ξ ∈ Complex.cyclotomicIntermediateField N :=
    Complex.mem_cyclotomicIntermediateField_of_pow_eq_one
      (by rw [show N = n * m from rfl, mul_comm, pow_mul, hpow, one_pow])
  have hmem_mul : ξ * β ∈ Complex.cyclotomicIntermediateField N := mul_mem hmem_ξ hmem_β
  rw [house_eq_sup_cyclotomic hmem_mul, house_eq_sup_cyclotomic hmem_β]
  congr 1
  ext u
  rw [map_mul, norm_mul, (IsRootOfUnity.map_ringHom ⟨m, hm, hpow⟩ _).norm_eq_one, one_mul]

lemma normTrace_neg {β : ℂ} (hβ : IsCyclotomicInt β) : normTrace (-β) = normTrace β := by
  simpa using normTrace_mul_rootOfUnity hβ isRootOfUnity_neg_one

lemma house_neg {β : ℂ} (hβ : IsCyclotomicInt β) : house (-β) = house β := by
  simpa using house_mul_rootOfUnity hβ isRootOfUnity_neg_one

/-- `normTrace` of a cyclotomic integer is invariant under complex conjugation. -/
lemma normTrace_star {β : ℂ} (hβ : IsCyclotomicInt β) :
    normTrace (star β) = normTrace β := by
  rcases hβ.2 with ⟨n, hn, hmem⟩
  have : NeZero n := ⟨hn.ne'⟩
  have hconj : star β = Complex.cyclotomicRingHom n (-1) β := by
    rw [Complex.cyclotomicRingHom_apply, Complex.cyclotomicRingEquiv_coe n (-1) ⟨β, hmem⟩]
    exact (Complex.coe_cyclotomicSubfieldAut_neg_one n ⟨β, hmem⟩).symm
  rw [hconj]
  exact (normTrace_eq_of_isGaloisConjugate
    (isGaloisConjugate_cyclotomicRingHom (-1) hβ.isAlgebraic)).symm

/-- `house` of a cyclotomic integer is invariant under complex conjugation. -/
lemma house_star {β : ℂ} (hβ : IsCyclotomicInt β) : house (star β) = house β := by
  rcases hβ.2 with ⟨n, hn, hmem⟩
  have : NeZero n := ⟨hn.ne'⟩
  have hconj : star β = Complex.cyclotomicRingHom n (-1) β := by
    rw [Complex.cyclotomicRingHom_apply, Complex.cyclotomicRingEquiv_coe n (-1) ⟨β, hmem⟩]
    exact (Complex.coe_cyclotomicSubfieldAut_neg_one n ⟨β, hmem⟩).symm
  rw [hconj]
  exact (house_eq_of_isGaloisConjugate
    (isGaloisConjugate_cyclotomicRingHom (-1) hβ.isAlgebraic)).symm

/-- A root of unity has normalized trace `1`. -/
lemma normTrace_rootOfUnity {ξ : ℂ} (hξ : IsRootOfUnity ξ) : normTrace ξ = 1 := by
  have h1 : normTrace (ξ * 1) = normTrace 1 := normTrace_mul_rootOfUnity IsCyclotomicInt.one hξ
  rw [mul_one] at h1
  rw [h1]
  have hmem : (1 : ℂ) ∈ Complex.cyclotomicIntermediateField 1 := one_mem _
  rw [normTrace_eq_avg_cyclotomic hmem]
  simp

/-- A root of unity has house `1`. -/
lemma house_rootOfUnity {ξ : ℂ} (hξ : IsRootOfUnity ξ) : house ξ = 1 := by
  have h1 : house (ξ * 1) = house 1 := house_mul_rootOfUnity IsCyclotomicInt.one hξ
  rw [mul_one] at h1
  rw [h1]
  have hmem : (1 : ℂ) ∈ Complex.cyclotomicIntermediateField 1 := one_mem _
  rw [house_eq_sup_cyclotomic hmem]
  simp

lemma house_two : house (2 : ℂ) = 2 := by
  have hmem : (2 : ℂ) ∈ Complex.cyclotomicIntermediateField 1 := by
    have h1 := add_mem (one_mem (Complex.cyclotomicIntermediateField 1)) (one_mem _)
    rwa [one_add_one_eq_two] at h1
  rw [house_eq_sup_cyclotomic hmem]
  have h2 : ∀ u : (ZMod 1)ˣ, ‖Complex.cyclotomicRingHom 1 u 2‖ = 2 := by
    intro u; rw [map_ofNat]; norm_num
  apply le_antisymm
  · rw [Finset.sup'_le_iff]; intro u _; rw [h2 u]
  · rw [← h2 1]; exact Finset.le_sup' (f := fun u : (ZMod 1)ˣ =>
      ‖Complex.cyclotomicRingHom 1 u 2‖) (Finset.mem_univ 1)

lemma house_neg_two : house (-2 : ℂ) = 2 := by
  have h2 : IsCyclotomicInt (2 : ℂ) := by
    simpa [one_add_one_eq_two] using IsCyclotomicInt.one.add IsCyclotomicInt.one
  rw [house_neg h2, house_two]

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

lemma isRootOfUnity_zeta_pow (N : ℕ) (hN : 0 < N) (a : ℕ) : IsRootOfUnity (zeta N ^ a) :=
  (isRootOfUnity_zeta hN).pow a

lemma isRootOfUnity_zeta_zpow (N : ℕ) (hN : 0 < N) (z : ℤ) : IsRootOfUnity (zeta N ^ z) := by
  rw [zeta_zpow_eq_pow hN]; exact isRootOfUnity_zeta_pow N hN _

/-- `ζ_{ab} ^ a = ζ_b`. -/
lemma zeta_mul_pow_left {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    zeta (a * b) ^ a = zeta b := by
  have hab : a * b ≠ 0 := (Nat.mul_pos ha hb).ne'
  rw [zeta_def_of_ne_zero hab, zeta_def_of_ne_zero hb.ne', ← Complex.exp_nat_mul]
  congr 1
  push_cast
  have haC : (a : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  field_simp

/-- Product of two powers of `zeta N` with exponents in `Fin N`. -/
lemma zeta_pow_add_fin {N : ℕ} (a b : Fin N) :
    zeta N ^ a.val * zeta N ^ b.val = zeta N ^ (a + b).val := by
  rw [← pow_add, zeta_pow_mod, Fin.val_add]

/-! ### Further lemmas on cyclotomic fields, `zeta N` and `numRoots` -/

/-- The cyclotomic field of conductor `1` is `ℚ`. -/
lemma cyclotomicIntermediateField_one_eq_bot :
    Complex.cyclotomicIntermediateField 1 = ⊥ := by
  apply le_antisymm _ bot_le
  rw [Complex.cyclotomicIntermediateField_le_iff]
  intro z _ hz
  rw [pow_one] at hz
  rw [hz]
  exact one_mem _

/-- An algebraic integer lying in `ℚ` is a rational integer. -/
lemma exists_int_of_mem_cyclotomic_one {x : ℂ} (hint : IsIntegral ℤ x)
    (hmem : x ∈ Complex.cyclotomicIntermediateField 1) : ∃ a : ℤ, x = (a : ℂ) := by
  rw [cyclotomicIntermediateField_one_eq_bot, IntermediateField.mem_bot] at hmem
  rcases hmem with ⟨q, rfl⟩
  have hintq : IsIntegral ℤ q := by
    rcases hint with ⟨p, hpm, hp0⟩
    refine ⟨p, hpm, ?_⟩
    apply (algebraMap ℚ ℂ).injective
    rw [map_zero]
    have hcomp : (algebraMap ℚ ℂ).comp (algebraMap ℤ ℚ) = algebraMap ℤ ℂ := RingHom.ext_int _ _
    have hmap : algebraMap ℚ ℂ (Polynomial.eval₂ (algebraMap ℤ ℚ) q p) =
        Polynomial.eval₂ (algebraMap ℤ ℂ) (algebraMap ℚ ℂ q) p := by
      rw [Polynomial.hom_eval₂, hcomp]
    simpa [Polynomial.aeval_def] using hmap.trans hp0
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp hintq
  exact ⟨a, by rw [← ha]; rfl⟩

lemma intCast_mem_cyclotomic (N : ℕ) (a : ℤ) :
    (a : ℂ) ∈ Complex.cyclotomicIntermediateField N := by
  have : (a : ℂ) = algebraMap ℚ ℂ (a : ℚ) := by simp
  rw [this]
  exact IntermediateField.algebraMap_mem _ _

/-- The normalized trace of a rational integer `a` is `a ^ 2`. -/
lemma normTrace_int (a : ℤ) : normTrace (a : ℂ) = (a : ℝ) ^ 2 := by
  have hmem : (a : ℂ) ∈ Complex.cyclotomicIntermediateField 1 := intCast_mem_cyclotomic 1 a
  rw [normTrace_eq_avg_cyclotomic (n := 1) hmem]
  have hcard : Fintype.card (ZMod 1)ˣ = 1 := by decide
  rw [hcard, Nat.cast_one, div_one]
  have huniv : (Finset.univ : Finset (ZMod 1)ˣ) = {1} := by decide
  rw [huniv, Finset.sum_singleton, map_intCast, Complex.norm_intCast, sq_abs]

lemma zeta_pow_neg_fin {N : ℕ} [NeZero N] (a : Fin N) :
    zeta N ^ (-a).val * zeta N ^ a.val = 1 := by
  rw [zeta_pow_add_fin, neg_add_cancel, Fin.val_zero, pow_zero]

/-- For a prime `p`, the `p`th roots of unity sum to zero. -/
lemma sum_zeta_prime_eq_zero {p : ℕ} (hp : p.Prime) :
    ∑ r : Fin p, zeta p ^ r.val = 0 := by
  have hprim : IsPrimitiveRoot (zeta p) p := isPrimitiveRoot_zeta hp.pos
  have h1 : zeta p ≠ 1 := by
    intro h
    have := hprim.pow_eq_one_iff_dvd 1
    rw [pow_one] at this
    have hdvd : p ∣ 1 := this.mp h
    exact hp.ne_one (Nat.dvd_one.mp hdvd)
  have hgeom : (zeta p - 1) * ∑ r : Fin p, zeta p ^ r.val = zeta p ^ p - 1 := by
    rw [Fin.sum_univ_eq_sum_range (fun k => zeta p ^ k)]
    have := geom_sum_mul (zeta p) p
    rw [mul_comm] at this
    exact this
  rw [zeta_pow_self p, sub_self] at hgeom
  exact (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr h1)

lemma zeta3_sq_add_zeta3_add_one : zeta 3 ^ 2 + zeta 3 + 1 = 0 := by
  have h := sum_zeta_prime_eq_zero Nat.prime_three
  rw [Fin.sum_univ_three] at h
  simp only [Fin.val_zero, pow_zero, Fin.val_one, pow_one, Fin.val_two] at h
  linear_combination h

/-- An algebraic integer in `ℚ(ζ_N)` is a cyclotomic integer. -/
lemma isCyclotomicInt_of_mem {N : ℕ} (hN : 0 < N) {x : ℂ}
    (hint : IsIntegral ℤ x) (hmem : x ∈ Complex.cyclotomicIntermediateField N) :
    IsCyclotomicInt x :=
  isCyclotomicInt_iff.mpr ⟨hint, N, hN, hmem⟩

lemma isRootOfUnity_pm_zeta {N : ℕ} (hN : 0 < N) {ε : ℂ} (hε : ε = 1 ∨ ε = -1)
    (r : Fin N) : IsRootOfUnity (ε * zeta N ^ r.val) := by
  have hεr : IsRootOfUnity ε := by
    rcases hε with rfl | rfl
    · exact isRootOfUnity_one
    · exact isRootOfUnity_neg_one
  exact hεr.mul ((isRootOfUnity_zeta hN).pow r.val)

/-- A sum of two roots of unity has `numRoots` at most `2`; the next three lemmas are the
analogues for three, four and five roots of unity. -/
lemma numRoots_le_two_of_add {a b : ℂ} (ha : IsRootOfUnity a) (hb : IsRootOfUnity b) :
    numRoots (a + b) ≤ 2 :=
  numRoots_le_of_eq_sum ![a, b] (fun i => by fin_cases i <;> assumption)
    (by rw [Fin.sum_univ_two]; rfl)

lemma numRoots_le_three_of_add {a b c : ℂ}
    (ha : IsRootOfUnity a) (hb : IsRootOfUnity b) (hc : IsRootOfUnity c) :
    numRoots (a + b + c) ≤ 3 :=
  numRoots_le_of_eq_sum ![a, b, c] (fun i => by fin_cases i <;> assumption)
    (by rw [Fin.sum_univ_three]; simp [add_assoc])

lemma numRoots_le_four_of_add {a b c d : ℂ}
    (ha : IsRootOfUnity a) (hb : IsRootOfUnity b) (hc : IsRootOfUnity c) (hd : IsRootOfUnity d) :
    numRoots (a + b + c + d) ≤ 4 :=
  numRoots_le_of_eq_sum ![a, b, c, d] (fun i => by fin_cases i <;> assumption)
    (by rw [Fin.sum_univ_four]; simp [add_assoc])

lemma numRoots_le_five_of_add {a b c d e : ℂ}
    (ha : IsRootOfUnity a) (hb : IsRootOfUnity b) (hc : IsRootOfUnity c)
    (hd : IsRootOfUnity d) (he : IsRootOfUnity e) :
    numRoots (a + b + c + d + e) ≤ 5 :=
  numRoots_le_of_eq_sum ![a, b, c, d, e] (fun i => by fin_cases i <;> assumption)
    (by rw [Fin.sum_univ_five]; simp [add_assoc])

/-! ### The action of `(ℤ/Nℤ)ˣ` on `ℚ(ζ_N)` and the three invariants -/

/-- The automorphism `cyclotomicRingHom N u` preserves `ℚ(ζ_N)`. -/
lemma cyclotomicRingHom_mem {N : ℕ} [NeZero N] (u : (ZMod N)ˣ) {x : ℂ}
    (hx : x ∈ cyclotomicIntermediateField N) :
    cyclotomicRingHom N u x ∈ cyclotomicIntermediateField N := by
  rw [cyclotomicRingHom_apply, cyclotomicRingEquiv_coe N u ⟨x, hx⟩]
  exact (cyclotomicSubfieldAut N u ⟨x, hx⟩).property

/-- `cyclotomicRingHom N 1` is the identity on `ℚ(ζ_N)`. -/
lemma cyclotomicRingHom_one_apply {N : ℕ} [NeZero N] {x : ℂ}
    (hx : x ∈ cyclotomicIntermediateField N) : cyclotomicRingHom N 1 x = x := by
  rw [cyclotomicRingHom_apply, cyclotomicRingEquiv_coe N 1 ⟨x, hx⟩]; simp [cyclotomicSubfieldAut]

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
lemma house_cyclotomicRingHom {N : ℕ} [NeZero N] (u : (ZMod N)ˣ) {β : ℂ}
    (hβ : IsAlgebraic ℚ β) : house (Complex.cyclotomicRingHom N u β) = house β :=
  (house_eq_of_isGaloisConjugate (isGaloisConjugate_cyclotomicRingHom u hβ)).symm

/-- Cyclotomic automorphisms preserve the normalized trace. -/
lemma normTrace_cyclotomicRingHom {N : ℕ} [NeZero N] (u : (ZMod N)ˣ) {β : ℂ}
    (hβ : IsAlgebraic ℚ β) : normTrace (Complex.cyclotomicRingHom N u β) = normTrace β :=
  (normTrace_eq_of_isGaloisConjugate (isGaloisConjugate_cyclotomicRingHom u hβ)).symm

/-- Cyclotomic automorphisms of `ℚ(ζ_N)` preserve `numRoots` of integers of `ℚ(ζ_N)`. -/
lemma numRoots_cyclotomicRingHom {N : ℕ} [NeZero N] (hN : 0 < N) (u : (ZMod N)ˣ) {β : ℂ}
    (hint : IsIntegral ℤ β) (hmem : β ∈ Complex.cyclotomicIntermediateField N) :
    numRoots (Complex.cyclotomicRingHom N u β) = numRoots β := by
  rw [Complex.cyclotomicRingHom_apply]
  exact numRoots_map_ringEquiv (isCyclotomicInt_iff.mpr ⟨hint, N, hN, hmem⟩)
    (Complex.cyclotomicRingEquiv N u)

end Papers.arxiv_1004_0665
