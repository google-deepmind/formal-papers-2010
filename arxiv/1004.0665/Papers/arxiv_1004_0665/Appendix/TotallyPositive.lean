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
public import PaperLib.CategoryTheory.Monoidal.FusionCategory
public import TauCeti.CategoryTheory.Semisimple.FrobeniusPerron
public import Mathlib.Data.ZMod.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FinCases

/-!
# Totally positive algebraic integers summing to `(15 + 3√21)/2`

This file contains the elementary number theory used in Appendix A of the paper (by Victor
Ostrik), which constructs a fusion category with an object of dimension `(√3 + √7)/2`. Nothing
here involves categories, and everything is proved outright, with no hypotheses beyond those
stated.

In the appendix, the squared dimensions of the simple objects outside a pointed subcategory are
totally positive algebraic integers `α` with `house α = α`, and they sum to `(15 + 3√21)/2`.
Lemma A.4.2 lists the three ways of writing `(15 + 3√21)/2` as such a sum, and the text after it
excludes two of them because the dimensions involved would not span a ring.

## Main definitions

* `IsTotallyPosMax α`: `α` is a totally real algebraic integer, all of whose Galois conjugates
  are positive, with `house α = α`.

## Main results

* `dim_G2_level3_eq`: the identity
  `147 / (64 sin(π/21) sin(4π/21) sin(5π/21) sin(π/7) sin(2π/7) sin(3π/7))² = 3 ((7 + √21)/2)²`
  from the proof of Proposition A.4.1.
* `totallyPositive_decomposition_classification`: Lemma A.4.2. A multiset of numbers satisfying
  `IsTotallyPosMax` with sum `(15 + 3√21)/2` is one of `{(15 + 3√21)/2}`,
  `{(5 + √21)/2, 5 + √21}`, `{(5 + √21)/2, (5 + √21)/2, (5 + √21)/2}`.
* `isTotallyPosMax_of_mem_decomposition`: conversely, each of these three multisets consists of
  numbers satisfying `IsTotallyPosMax` and has sum `(15 + 3√21)/2`.
* `ostrik_decom_case2_not_closed`, `ostrik_decom_case3_not_closed`: with `d = (√3 + √7)/2`, the
  number `d²` does not lie in `ℤ + ℤ d + ℤ √(5 + √21)`, nor in `ℤ + ℤ d`. These are the
  non-closure statements made after Lemma A.4.2 for its second and third decompositions.

## Implementation notes

The proof of Lemma A.4.2, which the paper leaves to the reader, goes as follows. A Galois
automorphism fixing `√21` fixes the sum, and it cannot increase any summand since each summand is
its own largest conjugate; hence it fixes every summand, so all summands lie in `ℚ(√21)`. An
algebraic integer of `ℚ(√21)` is `(a + b√21)/2` with `a ≡ b mod 2`, it satisfies
`IsTotallyPosMax` exactly when `0 ≤ b` and `b√21 < a`, and a short case analysis on the
`b`-coordinates, which are positive and sum to `3`, finishes the proof.
-/

public section

open scoped BigOperators ComplexConjugate Real Polynomial
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Complex Polynomial TauCeti
  PaperLib.CategoryTheory
open IntermediateField (adjoin normalClosure le_normalClosure subset_adjoin fixedField)
open SimpleClasses (classOf)
open SplitK0 (simpleBasis)
open Finset (univ filter mem_univ mem_filter mem_insert sum_congr sum_pair sum_insert sum_singleton
  sum_filter sum_mul mul_sum sum_add_distrib card_eq_three card_eq_one card_le_card
  card_union_of_disjoint sum_subset subset_univ single_le_sum mem_erase mem_sdiff)
open Multiset (mem_map mem_cons map_cons map_singleton sum_cons sum_nonneg exists_cons_of_mem)
open Finsupp (single_eq_same single_eq_of_ne single_apply)

namespace Papers.arxiv_1004_0665

/-! ### Square-root and trigonometric identities -/

lemma sq_sqrt_three : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

lemma sq_sqrt_seven : √7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)

lemma sq_sqrt_twentyOne : √21 ^ 2 = 21 := Real.sq_sqrt (by norm_num)

lemma sqrt_three_pos : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)

lemma sqrt_seven_pos : (0 : ℝ) < √7 := Real.sqrt_pos.mpr (by norm_num)

lemma sqrt_twentyOne_pos : (0 : ℝ) < √21 := Real.sqrt_pos.mpr (by norm_num)

lemma sqrt_three_mul_sqrt_seven : √3 * √7 = √21 := by rw [← Real.sqrt_mul (by norm_num)]; norm_num

/-- `√((15 + 3√21)/2) = (3 + √21)/2`. -/
lemma sqrt_fifteen_add_three_sqrt_21 : √((15 + 3 * √21) / 2) = (3 + √21) / 2 := by
  rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)]; nlinarith [sq_sqrt_twentyOne]

/-- `√((5 + √21)/2) = (√3 + √7)/2`. -/
lemma sqrt_five_add_sqrt_21 : √((5 + √21) / 2) = (√3 + √7) / 2 := by
  rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)]; nlinarith
      [sqrt_three_mul_sqrt_seven, sq_sqrt_three, sq_sqrt_seven]

/-- Product-to-sum formula for a product of three sines. -/
private lemma sin_triple_prod_eq (a b c : ℝ) : 4 * Real.sin a * Real.sin b * Real.sin c =
    Real.sin (a + b - c) + Real.sin (a - b + c) + Real.sin (-a + b + c) - Real.sin (a + b + c) := by
  simp only [Real.sin_add, Real.sin_sub, Real.cos_add, Real.cos_sub, Real.sin_neg, Real.cos_neg]
  ring

/-- The trigonometric identity in the proof of Proposition A.4.1:
`147 / (64 sin(π/21) sin(4π/21) sin(5π/21) sin(π/7) sin(2π/7) sin(3π/7))² = 3 ((7 + √21)/2)²`.

In the paper the left-hand side is the global dimension of the modular category attached to the
affine Lie algebra of type `G₂` at level `3`. Only the numerical identity is proved here; that
category is not formalized. -/
theorem dim_G2_level3_eq :
    147 / (64 * Real.sin (π / 21) * Real.sin (4 * π / 21) * Real.sin (5 * π / 21) *
      Real.sin (π / 7) * Real.sin (2 * π / 7) * Real.sin (3 * π / 7)) ^ 2 =
      3 * ((7 + √21) / 2) ^ 2 := by
  set t : ℝ := π / 7; have hpi := Real.pi_pos
  have hps (a b : ℝ) : 2 * Real.sin a * Real.cos b = Real.sin (a + b) + Real.sin (a - b) :=
    (by rw [Real.sin_add, Real.sin_sub]; ring)
  have hss (a b : ℝ) : 2 * Real.sin a * Real.sin b = Real.cos (a - b) - Real.cos (a + b) :=
    (by rw [Real.cos_sub, Real.cos_add]; ring)
  have hc1 : Real.cos (6 * t) = -Real.cos t :=
    (by rw [show 6 * t = π - t by simp only [t]; ring, Real.cos_pi_sub])
  have hcos_sum : Real.cos (2 * t) + Real.cos (4 * t) + Real.cos (6 * t) = -1 / 2 := by
    have := Real.sin_pos_of_pos_of_lt_pi (x := t) (by positivity) (by simp only [t]; linarith)
    have h1 := hps t (2 * t); have h2 := hps t (4 * t); have h3 := hps t (6 * t)
    rw [show t + 2 * t = 3 * t by ring, show t - 2 * t = -t by ring, Real.sin_neg] at h1
    rw [show t + 4 * t = 5 * t by ring, show t - 4 * t = -(3 * t) by ring, Real.sin_neg] at h2
    rw [show t + 6 * t = π by simp only [t]; ring, show t - 6 * t = -(5 * t) by ring, Real.sin_pi,
      Real.sin_neg] at h3; nlinarith
  have hS : Real.sin (2 * t) + Real.sin (4 * t) - Real.sin t = √7 / 2 := by
    have hsq (x : ℝ) : 2 * Real.sin x ^ 2 = 1 - Real.cos (2 * x) := by
      have := hss x x; rw [sub_self, Real.cos_zero, ← two_mul, mul_assoc, ← sq] at this; exact this
    have h1 := hsq t; have h2 := hsq (2 * t); have h4 := hsq (4 * t)
    rw [show 2 * (2 * t) = 4 * t by ring] at h2
    rw [show 2 * (4 * t) = 2 * π - 6 * t by simp only [t]; ring, Real.cos_two_pi_sub] at h4
    have x1 := hss (4 * t) (2 * t); have x2 := hss (2 * t) t; have x3 := hss (4 * t) t
    rw [show 4 * t - 2 * t = 2 * t by ring, show 4 * t + 2 * t = 6 * t by ring] at x1
    rw [show 2 * t - t = t by ring, show 2 * t + t = 3 * t by ring] at x2
    rw [show 4 * t - t = 3 * t by ring, show 4 * t + t = π - 2 * t by simp only [t]; ring,
      Real.cos_pi_sub] at x3
    have := Real.sin_pos_of_pos_of_lt_pi (x := 4 * t) (by positivity) (by simp only [t]; linarith)
    have := Real.sin_lt_sin_of_lt_of_le_pi_div_two (x := t) (y := 2 * t)
      (by simp only [t]; linarith) (by simp only [t]; linarith) (by simp only [t]; linarith)
    have : (Real.sin (2 * t) + Real.sin (4 * t) - Real.sin t) ^ 2 = 7 / 4 := (by nlinarith)
    nlinarith [sq_sqrt_seven, sqrt_seven_pos]
  have h7prod : 8 * Real.sin t * Real.sin (2 * t) * Real.sin (3 * t) = √7 := by
    have hprod := sin_triple_prod_eq t (2 * t) (3 * t)
    rw [show t + 2 * t - 3 * t = 0 by ring, show t - 2 * t + 3 * t = 2 * t by ring,
      show -t + 2 * t + 3 * t = 4 * t by ring, -- simplify angle multiples of t
      show t + 2 * t + 3 * t = π - t by simp only [t]; ring, -- 6t = π - t
      Real.sin_zero, zero_add, Real.sin_pi_sub] at hprod; linarith
  have h21prod :
      8 * Real.sin (π / 21) * Real.sin (4 * π / 21) * Real.sin (5 * π / 21) = (√7 - √3) / 2 := by
    have hprod := sin_triple_prod_eq (π / 21) (4 * π / 21) (5 * π / 21)
    have hsub (θ : ℝ) : Real.sin (2 * π / 3 - θ) = √3 / 2 * Real.cos θ + 1 / 2 * Real.sin θ := by
      rw [Real.sin_sub, show 2 * π / 3 = π - π / 3 by ring, Real.sin_pi_sub, Real.cos_pi_sub,
        Real.sin_pi_div_three, Real.cos_pi_div_three]; ring
    rw [show π / 21 + 4 * π / 21 - 5 * π / 21 = 0 by ring, -- t = π / 7
      show π / 21 - 4 * π / 21 + 5 * π / 21 = 2 * π / 3 - 4 * t by simp only [t]; ring, -- 2π/21
      show -(π / 21) + 4 * π / 21 + 5 * π / 21 = 2 * π / 3 - 2 * t by simp only [t]; ring, -- 8π/21
      show π / 21 + 4 * π / 21 + 5 * π / 21 = π - (2 * π / 3 - t) by simp only [t]; ring,
      Real.sin_zero, zero_add, Real.sin_pi_sub, hsub, hsub, hsub] at hprod
    linear_combination 2 * hprod + √3 * (hcos_sum - hc1) + hS
  have hP : 64 * Real.sin (π / 21) * Real.sin (4 * π / 21) * Real.sin (5 * π / 21) *
      Real.sin (π / 7) * Real.sin (2 * π / 7) * Real.sin (3 * π / 7) = (7 - √21) / 2 := by
    have hm := congr_arg₂ (· * ·) h21prod h7prod; simp only [t] at hm
    rw [show 2 * π / 7 = 2 * (π / 7) by ring, show 3 * π / 7 = 3 * (π / 7) by ring]
    nlinarith [sqrt_three_mul_sqrt_seven, sq_sqrt_seven]
  rw [hP, div_eq_iff (by have : √21 < 7 :=
      (by nlinarith [sq_sqrt_twentyOne, sqrt_twentyOne_pos]); positivity)]
  nlinarith [sq_sqrt_twentyOne]

/-! ### Lemma A.4.2: decompositions of `(15 + 3√21)/2` -/

/-- `α : ℂ` is a totally positive algebraic integer equal to its own house: `α` is an algebraic
integer, all of its Galois conjugates are real with positive real part, and `house α = α.re`
(so `α` is the largest of its conjugates). These are the summands allowed in Lemma A.4.2. -/
def IsTotallyPosMax (α : ℂ) : Prop :=
  IsIntegral ℤ α ∧ IsTotallyReal α ∧ (∀ z ∈ (minpoly ℚ α).rootSet ℂ, 0 < z.re) ∧ house α = α.re

private lemma sq_s21_C : ((√21 : ℂ)) ^ 2 = 21 := by rw [← ofReal_pow, sq_sqrt_twentyOne]; norm_num

private lemma irrational_sqrt_of_sq_bounds {n m : ℕ} (h1 : m * m < n) (h2 : n < (m + 1) * (m + 1)) :
    Irrational √n :=
  irrational_sqrt_natCast_iff.mpr fun ⟨k, hk⟩ => by rcases le_or_gt k m with h | h <;> nlinarith

private lemma rat_sq_ne_of_irrational {r : ℚ} {N : ℕ} (hirr : Irrational √N) : r ^ 2 ≠ N := fun h =>
  (sq_eq_sq_iff_eq_or_eq_neg.mp
    (by rw [Real.sq_sqrt (Nat.cast_nonneg N)]; exact_mod_cast h : (r : ℝ) ^ 2 = √N ^ 2)).elim
    (fun hp => hirr ⟨r, hp⟩) (fun hn => hirr ⟨-r, by push_cast; linarith⟩)

private lemma irrational_sqrt_21 : Irrational √21 :=
  irrational_sqrt_of_sq_bounds (m := 4) (by norm_num) (by norm_num)

/-- `1` and `√21` are linearly independent over `ℚ`: if `q₁ + r₁√21 = q₂ + r₂√21` with rational
coefficients then `q₁ = q₂` and `r₁ = r₂`. -/
lemma rat_linear_indep_sqrt_21 {q₁ r₁ q₂ r₂ : ℚ}
    (h : (q₁ : ℝ) + (r₁ : ℝ) * √21 = (q₂ : ℝ) + (r₂ : ℝ) * √21) : q₁ = q₂ ∧ r₁ = r₂ := by
  by_cases hr : r₁ = r₂
  · subst hr; exact ⟨Rat.cast_injective (by linarith : (q₁ : ℝ) = q₂), rfl⟩
  · have hne : (r₁ : ℝ) - r₂ ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hr)
    exact (irrational_sqrt_21
      ⟨(q₂ - q₁) / (r₁ - r₂), by push_cast; rw [div_eq_iff hne]; linarith⟩).elim

private lemma monic_quad_poly {R : Type*} [CommRing R] [Nontrivial R] (b c : R) :
    (X ^ 2 - C b * X + C c).Monic ∧ (X ^ 2 - C b * X + C c).natDegree = 2 := by
  have hd : (X ^ 2 - C b * X + C c).natDegree = 2 := (by compute_degree!)
  exact ⟨by rw [Monic, leadingCoeff, hd]; simp, hd⟩

/-- For rational `q` and `r ≠ 0`, the minimal polynomial of `q + r√21` over `ℚ` is
`X² - 2qX + (q² - 21r²)`. -/
private lemma minpoly_quadratic_21 {q r : ℚ} (hr : r ≠ 0) :
    minpoly ℚ ((q : ℂ) + (r : ℂ) * (√21 : ℂ)) = X ^ 2 - C (2 * q) * X + C (q ^ 2 - 21 * r ^ 2) := by
  set α : ℂ := (q : ℂ) + (r : ℂ) * (√21 : ℂ)
  set P : ℚ[X] := X ^ 2 - C (2 * q) * X + C (q ^ 2 - 21 * r ^ 2)
  obtain ⟨hP_mon, hP_deg⟩ := monic_quad_poly (2 * q) (q ^ 2 - 21 * r ^ 2)
  have hP_eval : aeval α P = 0 := by
    simp only [P, α, map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C, eq_ratCast]
    push_cast; linear_combination (r : ℂ) ^ 2 * sq_s21_C
  have hα_int : IsIntegral ℚ α := ⟨P, hP_mon, hP_eval⟩
  have hmin_ge : 2 ≤ (minpoly ℚ α).natDegree := by
    by_contra hlt; have h1 : (minpoly ℚ α).natDegree = 1 :=
      (by have := minpoly.natDegree_pos hα_int; omega)
    have hlin := eq_X_add_C_of_natDegree_le_one (le_of_eq h1)
    rw [show (minpoly ℚ α).coeff 1 = 1 by
      rw [← h1, ← leadingCoeff, (minpoly.monic hα_int).leadingCoeff], map_one, one_mul] at hlin
    have h0 := minpoly.aeval ℚ α; rw [hlin, map_add, aeval_X, aeval_C, eq_ratCast] at h0
    have hre := congr_arg Complex.re h0
    simp only [α, add_re, mul_re, ofReal_re, ofReal_im, ratCast_re, ratCast_im, mul_zero, sub_zero,
      zero_re] at hre
    exact hr (rat_linear_indep_sqrt_21 (q₁ := q + (minpoly ℚ α).coeff 0) (r₁ := r) (q₂ := 0)
      (r₂ := 0) (by push_cast; linarith)).right
  rcases minpoly.dvd ℚ α hP_eval with ⟨Q, hQ⟩
  have hQd0 : Q.natDegree = 0 := by
    have := natDegree_mul (minpoly.ne_zero hα_int) (show Q ≠ 0 from fun h0 =>
      hP_mon.ne_zero (by change P = 0; rw [hQ, h0, mul_zero])); rw [← hQ, hP_deg] at this; omega
  rw [eq_C_of_natDegree_eq_zero hQd0] at hQ; have h1 := congr_arg leadingCoeff hQ
  rw [hP_mon.leadingCoeff, leadingCoeff_mul, (minpoly.monic hα_int).leadingCoeff, one_mul,
    leadingCoeff_C] at h1; rw [hQ, ← h1, map_one, mul_one]

/-- The elements of `ℚ(√21)` are the numbers `q + r√21` with `q, r` rational. -/
private lemma mem_adjoin_sqrt_21_iff (α : ℂ) :
    α ∈ adjoin ℚ ({(√21 : ℂ)} : Set ℂ) ↔ ∃ q r : ℚ, α = (q : ℂ) + (r : ℂ) * (√21 : ℂ) := by
  refine ⟨fun hα => ?_, fun ⟨q, r, h⟩ => h ▸ add_mem (algebraMap_mem _ q)
    (mul_mem (algebraMap_mem _ r) (subset_adjoin ℚ _ (Set.mem_singleton _)))⟩
  let pb := adjoin.powerBasis (⟨X ^ 2 - C 21, monic_X_pow_sub_C 21 (by norm_num), by
    rw [eval₂_sub, eval₂_X_pow, eval₂_C, eq_ratCast, Rat.cast_ofNat, sq_s21_C]; norm_num⟩ :
    IsIntegral ℚ (√21 : ℂ))
  have hdim : pb.dim = 2 := by
    change (minpoly ℚ (√21 : ℂ)).natDegree = 2 -- unfold pb.dim
    rw [show minpoly ℚ (√21 : ℂ) = X ^ 2 - C 0 * X + C (-21) by
      simpa using minpoly_quadratic_21 (q := 0) (r := 1) one_ne_zero]
    exact (monic_quad_poly 0 _).right
  have hval := pb.basis.sum_repr ⟨α, hα⟩
  rw [← Fintype.sum_equiv (finCongr hdim.symm) _ _ (fun _ => rfl), Fin.sum_univ_two] at hval
  exact ⟨pb.basis.repr ⟨α, hα⟩ (finCongr hdim.symm 0), pb.basis.repr ⟨α, hα⟩ (finCongr hdim.symm 1),
    by simpa [Algebra.smul_def, pow_zero, pow_one, mul_one,
        show (pb.gen : ℂ) = √21 from rfl] using (congr_arg Subtype.val hval).symm⟩

/-- An algebraic integer of the form `q + r√21` with `q, r` rational equals `(a + b√21)/2` for
integers `a ≡ b mod 2`. -/
private lemma ring_of_integers_sqrt_21 {q r : ℚ}
    (hint : IsIntegral ℤ ((q : ℂ) + (r : ℂ) * (√21 : ℂ))) :
    ∃ a b : ℤ, Even (a - b) ∧
      ((q : ℂ) + (r : ℂ) * (√21 : ℂ)) = ((a : ℂ) + (b : ℂ) * (√21 : ℂ)) / 2 := by
  by_cases hr : r = 0
  · subst hr; obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp
      ((isIntegral_algebraMap_iff (A := ℚ) (B := ℂ)).mp (by simpa using hint))
    exact ⟨2 * m, 0, ⟨m, by ring⟩, by have : (m : ℚ) = q := hm; simp [← this]⟩
  · have hgauss := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint
    rw [minpoly_quadratic_21 hr] at hgauss
    set f : ℤ[X] := minpoly ℤ ((q : ℂ) + (r : ℂ) * (√21 : ℂ))
    have hc (k : ℕ) := congr_arg (fun p : ℚ[X] => p.coeff k) hgauss
    have hc1 : (f.coeff 1 : ℚ) = -(2 * q) := by
      have h := hc 1; simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C,
        coeff_map, eq_intCast] at h; norm_num at h; linarith
    have hc0 : (f.coeff 0 : ℚ) = q ^ 2 - 21 * r ^ 2 := by
      have h := hc 0; simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C,
        coeff_map, eq_intCast] at h; norm_num at h; linarith
    set a : ℤ := -f.coeff 1; have ha : (a : ℚ) = 2 * q := (by simp [a, hc1]); set s : ℚ := 2 * r
    have hs_den : s.den = 1 := by
      have hmulZ : (21 : ℤ) * s.num ^ 2 = (a ^ 2 - 4 * f.coeff 0) * (s.den : ℤ) ^ 2 := by
        have hrat : (21 : ℚ) * ((s.num : ℚ) / s.den) ^ 2 = ((a ^ 2 - 4 * f.coeff 0 : ℤ) : ℚ) :=
          (by rw [Rat.num_div_den]; push_cast; rw [ha, hc0]; ring)
        exact_mod_cast (by field_simp [Nat.cast_ne_zero.mpr s.den_nz] at hrat; linarith :
          (21 : ℚ) * (s.num : ℚ) ^ 2 = ((a ^ 2 - 4 * f.coeff 0 : ℤ) : ℚ) * (s.den : ℚ) ^ 2)
      have hcop : IsCoprime ((s.den : ℤ) ^ 2) (s.num ^ 2) := ((Int.isCoprime_iff_nat_coprime.mpr
        (by rw [Int.natAbs_natCast]; exact s.reduced.symm)).pow_left).pow_right
      have hdvd : s.den ^ 2 ∣ 21 := by exact_mod_cast
        (hcop.dvd_of_dvd_mul_right ⟨a ^ 2 - 4 * f.coeff 0, by linarith⟩ : (s.den : ℤ) ^ 2 ∣ 21)
      have := Nat.le_of_dvd (by norm_num) hdvd; have := s.pos; have : s.den ≤ 4 := (by nlinarith)
      interval_cases h : s.den <;> first | rfl | norm_num [h] at hdvd
    set b : ℤ := s.num
    have hb : (b : ℚ) = 2 * r := (by have := Rat.num_div_den s; rw [hs_den] at this; simpa [b, s])
    have heven : Even (a - b) := by
      have h4 : (4 : ℤ) * f.coeff 0 = a ^ 2 - 21 * b ^ 2 := by exact_mod_cast (by
        push_cast; rw [ha, hb, hc0]; ring :
          ((4 * f.coeff 0 : ℤ) : ℚ) = ((a ^ 2 - 21 * b ^ 2 : ℤ) : ℚ))
      refine Int.even_iff.mpr ?_
      rcases Int.emod_two_eq_zero_or_one a with ha2 | ha2 <;>
        rcases Int.emod_two_eq_zero_or_one b with hb2 | hb2 <;>
        have h0 : (a ^ 2 - 21 * b ^ 2) % 2 = 0 := (by omega) <;>
        simp [sq, Int.sub_emod, Int.mul_emod, ha2, hb2] at h0 ⊢
    exact ⟨a, b, heven, by
      rw [show (q : ℂ) = (a : ℂ) / 2 by exact_mod_cast (by linarith : (q : ℚ) = a / 2), -- cast
        show (r : ℂ) = (b : ℂ) / 2 by exact_mod_cast (by linarith : (r : ℚ) = b / 2)]; ring⟩

private lemma norm_eq_re_of_im_zero {z : ℂ} (him : z.im = 0) (hpos : 0 < z.re) : ‖z‖ = z.re := by
  conv_lhs => rw [show z = (z.re : ℂ) from Complex.ext (ofReal_re z.re).symm (by simpa)]
  rw [norm_real, Real.norm_of_nonneg hpos.le]

/-- A criterion for `IsTotallyPosMax`: a real positive algebraic integer `α`, all of whose
Galois conjugates `z` are real and positive with `‖z‖ ≤ α`, satisfies `IsTotallyPosMax`. -/
lemma isTotallyPosMax_of_roots {α : ℂ} (hint : IsIntegral ℤ α) (him : α.im = 0)
    (hpos : 0 < α.re)
    (hroots : ∀ z ∈ (minpoly ℚ α).rootSet ℂ, z.im = 0 ∧ 0 < z.re ∧ ‖z‖ ≤ α.re) :
    IsTotallyPosMax α := by
  have halg := (hint.tower_top : IsIntegral ℚ α).isAlgebraic
  refine ⟨hint, isTotallyReal_iff.mpr ⟨halg, fun z hz => (hroots z hz).left⟩,
    fun z hz => (hroots z hz).right.left, le_antisymm
      (by rw [house_le_iff halg]; exact fun z hz => (hroots z hz).right.right)
      (by rw [← norm_eq_re_of_im_zero him hpos]; exact self_norm_le_house halg)⟩

/-- For integers `a ≡ b mod 2`, the number `(a + b√21)/2` satisfies `IsTotallyPosMax` if and only
if `0 ≤ b` and `b√21 < a`. -/
private lemma isTotallyPosMax_quadratic_21_iff {a b : ℤ} (heven : Even (a - b)) :
    IsTotallyPosMax (((a : ℂ) + (b : ℂ) * (√21 : ℂ)) / 2) ↔ 0 ≤ b ∧ (b : ℝ) * √21 < a := by
  set α : ℂ := ((a : ℂ) + (b : ℂ) * (√21 : ℂ)) / 2
  set α' : ℂ := ((a : ℂ) - (b : ℂ) * (√21 : ℂ)) / 2
  have hint_α : IsIntegral ℤ α := by
    rcases heven with ⟨k, hk⟩; have hab : a = b + 2 * k := (by omega)
    refine ⟨X ^ 2 - C a * X + C (k ^ 2 + k * b - 5 * b ^ 2), (monic_quad_poly a _).left, ?_⟩
    simp only [eval₂_add, eval₂_sub, eval₂_X_pow, eval₂_mul, eval₂_C, eval₂_X]
    simp only [α, hab, eq_intCast]; push_cast; linear_combination (b : ℂ) ^ 2 * sq_s21_C / 4
  have hα_re : α.re = ((a : ℝ) + b * √21) / 2 := (by simp [α])
  have hα'_re : α'.re = ((a : ℝ) - b * √21) / 2 := (by simp [α'])
  have hα_im : α.im = 0 := (by simp [α]); have hα'_im : α'.im = 0 := (by simp [α'])
  by_cases hb0 : b = 0
  · subst hb0; rcases heven with ⟨k, hk⟩; have ha : a = 2 * k := (by omega)
    have hα_eq : α = (k : ℂ) := (by simp [α, ha])
    have hroots (z : ℂ) : z ∈ (minpoly ℚ α).rootSet ℂ ↔ z = k := by
      rw [show minpoly ℚ α = X - C (k : ℚ) by
        rw [hα_eq]; exact minpoly.eq_X_sub_C_of_algebraMap_inj _ (algebraMap ℚ ℂ).injective,
        mem_rootSet]
      exact ⟨fun ⟨_, h⟩ => sub_eq_zero.mp (by simpa using h),
        fun hz => ⟨X_sub_C_ne_zero _, by simp [hz]⟩⟩
    refine ⟨fun ⟨_, _, hpos, _⟩ => ⟨le_refl 0, by
      have : (0 : ℝ) < k := (by simpa using hpos k ((hroots _).mpr rfl))
      rw [ha]; push_cast; linarith⟩, fun ⟨_, hlt⟩ => ?_⟩
    have hkR : (0 : ℝ) < k := (by rw [ha] at hlt; push_cast at hlt; linarith)
    have hkZ : 0 < k := (by exact_mod_cast hkR)
    exact isTotallyPosMax_of_roots hint_α hα_im (by rw [hα_eq]; simpa) fun z hz => by
      rw [(hroots z).mp hz, hα_eq]; exact ⟨by simp, by simpa, by simp [abs_of_pos hkR]⟩
  · have hr_ne : ((b : ℚ) / 2) ≠ 0 := fun h =>
      hb0 (by exact_mod_cast (div_eq_zero_iff.mp h).resolve_right (by norm_num))
    have hmin : minpoly ℚ α = X ^ 2 - C (a : ℚ) * X + C (((a : ℚ) ^ 2 - 21 * b ^ 2) / 4) := by
      rw [show α = (((a : ℚ) / 2 : ℚ) : ℂ) + (((b : ℚ) / 2 : ℚ) : ℂ) * (√21 : ℂ) by
          simp only [α]; push_cast; ring, minpoly_quadratic_21 hr_ne,
        show 2 * ((a : ℚ) / 2) = a by ring, -- clear /2 in coefficients
        show ((a : ℚ) / 2) ^ 2 - 21 * ((b : ℚ) / 2) ^ 2 = ((a : ℚ) ^ 2 - 21 * b ^ 2) / 4 by ring]
    have hroots (z : ℂ) : z ∈ (minpoly ℚ α).rootSet ℂ ↔ z = α ∨ z = α' := by
      rw [hmin, mem_rootSet]; have hne0 := hmin ▸ minpoly.ne_zero hint_α.tower_top
      simp only [hne0, ne_eq, not_false_eq_true, true_and, map_add, map_sub, map_mul, map_pow,
        aeval_X, aeval_C, eq_ratCast]
      rw [show z ^ 2 - ((a : ℚ) : ℂ) * z + (((a : ℚ) ^ 2 - 21 * b ^ 2) / 4 : ℚ) =
          (z - α) * (z - α') by
        simp only [α, α']; push_cast; linear_combination ((b : ℂ) ^ 2 * sq_s21_C) / 4,
        mul_eq_zero, sub_eq_zero, sub_eq_zero]
    refine ⟨fun ⟨_, _, hpos, hhouse⟩ => ?_, fun ⟨hb_nn, hlt⟩ => ?_⟩
    · have h2 := hpos α' ((hroots α').mpr (Or.inr rfl))
      have hle := norm_le_house hint_α.tower_top.isAlgebraic ((hroots α').mpr (Or.inr rfl))
      rw [norm_eq_re_of_im_zero hα'_im h2, hhouse, hα_re, hα'_re] at hle; rw [hα'_re] at h2
      exact ⟨by exact_mod_cast (by nlinarith [sqrt_twentyOne_pos] : (0 : ℝ) ≤ b), by linarith⟩
    · have hbR : (0 : ℝ) ≤ b := (by exact_mod_cast hb_nn)
      have hα_pos : 0 < α.re := (by rw [hα_re]; nlinarith [sqrt_twentyOne_pos])
      have hα'_pos : 0 < α'.re := (by rw [hα'_re]; linarith)
      exact isTotallyPosMax_of_roots hint_α hα_im hα_pos fun z hz => by
        rcases (hroots z).mp hz with rfl | rfl
        · exact ⟨hα_im, hα_pos, (norm_eq_re_of_im_zero hα_im hα_pos).le⟩
        · exact ⟨hα'_im, hα'_pos, by
            rw [norm_eq_re_of_im_zero hα'_im hα'_pos, hα'_re, hα_re]; nlinarith
                [sqrt_twentyOne_pos]⟩

private lemma multiset_eq_zero_of_sum_zero {M : Type*} [AddCommMonoid M] [PartialOrder M]
    [IsOrderedAddMonoid M] {T : Multiset M} (hnn : ∀ x ∈ T, 0 ≤ x) (h0 : T.sum = 0) :
    ∀ x ∈ T, x = 0 := fun x hx => by
  obtain ⟨U, rfl⟩ := exists_cons_of_mem hx; rw [sum_cons] at h0
  exact le_antisymm (h0 ▸ le_add_of_nonneg_right (sum_nonneg fun y hy =>
    hnn y (mem_cons.mpr (Or.inr hy)))) (hnn x (Multiset.mem_cons_self _ _))

private lemma multiset_le_sum_map {α M : Type*} [AddCommMonoid M] [PartialOrder M]
    [IsOrderedAddMonoid M] {T : Multiset α} {f : α → M} (hnn : ∀ x ∈ T, 0 ≤ f x) {a : α}
    (ha : a ∈ T) : f a ≤ (T.map f).sum := by
  obtain ⟨U, hU⟩ := exists_cons_of_mem ha; rw [hU, map_cons, sum_cons]
  exact le_add_of_nonneg_right (sum_nonneg fun r hr => by
    rcases mem_map.mp hr with ⟨x, hx, rfl⟩; exact hnn x (hU ▸ mem_cons.mpr (Or.inr hx)))

private lemma multiset_sum_lin {α R : Type*} [CommRing R] (T : Multiset α) (f g : α → R) (u v : R) :
    (T.map (fun x => u * f x + v * g x)).sum = u * (T.map f).sum + v * (T.map g).sum := by
  induction T using Multiset.induction_on with
  | empty => simp | cons x t ih => simp only [map_cons, sum_cons, ih]; ring

private lemma multiset_sum_cast {α R : Type*} [CommRing R] (T : Multiset α) (f : α → ℤ) :
    (T.map (fun x => (f x : R))).sum = ((T.map f).sum : R) := by
  rw [show (fun x => (f x : R)) = (Int.castRingHom R) ∘ f from rfl, ← Multiset.map_map,
    ← map_multiset_sum]; rfl

/-- The normal closure in `ℂ` of the field generated over `ℚ` by a finite set `s` of algebraic
numbers is a finite Galois extension of `ℚ` containing `s`. -/
lemma normalClosure_adjoin_galois (s : Set ℂ) [Finite s]
    (hint : ∀ x ∈ s, IsIntegral ℚ x) : let L := normalClosure ℚ (adjoin ℚ s) ℂ
    FiniteDimensional ℚ L ∧ Normal ℚ L ∧ IsGalois ℚ L ∧ ∀ x ∈ s, x ∈ L := by
  let L := normalClosure ℚ (adjoin ℚ s) ℂ
  have _ : FiniteDimensional ℚ (adjoin ℚ s) := IntermediateField.finiteDimensional_adjoin hint
  have _ : FiniteDimensional ℚ L := normalClosure.is_finiteDimensional _ _ _
  have _ : Normal ℚ L := ((Algebra.IsAlgebraic.of_finite ℚ _).isNormalClosure_normalClosure
    fun _ ↦ IsAlgClosed.splits _).normal
  have _ : Algebra.IsSeparable ℚ L := Algebra.IsSeparable.of_integral _ _
  exact ⟨inferInstance, inferInstance, ⟨⟩, fun x hx => le_normalClosure _ (subset_adjoin ℚ s hx)⟩

/-- If a multiset of numbers satisfying `IsTotallyPosMax` has sum `(15 + 3√21)/2`, then each of
them lies in `ℚ(√21)`: an automorphism fixing `√21` fixes the sum and cannot increase any
summand, so it fixes every summand. -/
private lemma ostrik_galois_mem_quad21 (S : Multiset ℂ) (hS : ∀ α ∈ S, IsTotallyPosMax α)
    (hsum : S.sum = (15 + 3 * (√21 : ℂ)) / 2) :
    ∀ α ∈ S, α ∈ adjoin ℚ ({(√21 : ℂ)} : Set ℂ) := by
  classical
  let s : Set ℂ := insert (√21 : ℂ) (S.toFinset : Set ℂ)
  have _ : Finite s := (S.toFinset.finite_toSet.insert _).to_subtype
  obtain ⟨_, _, _, hmemS⟩ := normalClosure_adjoin_galois s fun x hx =>
    (Set.mem_insert_iff.mp hx).elim (· ▸ ⟨X ^ 2 - C 21, monic_X_pow_sub_C 21 (by norm_num), by
      rw [eval₂_sub, eval₂_X_pow, eval₂_C, eq_ratCast, Rat.cast_ofNat, sq_s21_C]; norm_num⟩)
      fun hxS => (hS x (Multiset.mem_toFinset.mp hxS)).left.tower_top
  let L : IntermediateField ℚ ℂ := normalClosure ℚ (adjoin ℚ s) ℂ
  have hmem_L (α : ℂ) (hα : α ∈ S) : α ∈ L :=
    hmemS α (Set.mem_insert_of_mem _ (Multiset.mem_toFinset.mpr hα))
  let rL : L := ⟨(√21 : ℂ), hmemS _ (Set.mem_insert _ _)⟩
  let M : IntermediateField ℚ L := adjoin ℚ ({rL} : Set L)
  have hfix (α : ℂ) (hα : α ∈ S) : (⟨α, hmem_L α hα⟩ : L) ∈ fixedField M.fixingSubgroup := by
    intro σ; let τ : L ≃ₐ[ℚ] L := σ
    have hτ_r : τ rL = rL := σ.property ⟨rL, subset_adjoin ℚ _ (Set.mem_singleton _)⟩
    set S' : Multiset L := S.attach.map (fun x => ⟨x.val, hmem_L x.val x.property⟩)
    have hS'_val : S'.map L.val = S := by
      simpa only [S', Multiset.map_map, Function.comp_def, IntermediateField.coe_val] using
        Multiset.attach_map_val S
    have hroot (x : L) (hx : x.val ∈ S) : L.val (τ x) ∈ (minpoly ℚ x.val).rootSet ℂ :=
      mem_rootSet.mpr ⟨minpoly.ne_zero (hS x.val hx).left.tower_top, by
        rw [aeval_algHom_apply L.val, aeval_algHom_apply τ,
          show aeval x (minpoly ℚ x.val) = 0 from L.val.injective <| by
            change L.val (aeval x (minpoly ℚ x.val)) = L.val 0 -- coe_val
            rw [map_zero, ← aeval_algHom_apply L.val]; exact minpoly.aeval ℚ x.val,
          map_zero, map_zero]⟩
    have hle (x : L) (hx : x ∈ S') : (L.val (τ x)).re ≤ x.val.re := by
      have hxS : x.val ∈ S := hS'_val ▸ Multiset.mem_map_of_mem L.val hx; have hr := hroot x hxS
      obtain ⟨hxi, hxr, hxp, hxh⟩ := hS x.val hxS
      rw [← norm_eq_re_of_im_zero (hxr.conj_im_eq_zero hr) (hxp _ hr), ← hxh]
      exact norm_le_house hxi.tower_top.isAlgebraic hr
    have hdiff0 : (S'.map (fun x => x.val.re - (L.val (τ x)).re)).sum = 0 := by
      have hsub (T : Multiset L) : (T.map (fun x => x.val.re - (L.val (τ x)).re)).sum =
          (L.val T.sum).re - (L.val (τ T.sum)).re := by
        induction T using Multiset.induction_on with
        | empty => simp | cons a t ih =>
          simp only [map_cons, sum_cons, map_add, add_re, ih]; change _ = (a.val.re + _) - _; ring
      rw [hsub, show S'.sum = (15 + 3 * rL) / 2 from L.val.injective <| by
        change L.val S'.sum = L.val ((15 + 3 * rL) / 2) -- coe_val
        rw [map_multiset_sum, hS'_val, hsum, map_div₀, map_add, map_mul]; rfl,
        show τ ((15 + 3 * rL) / 2) = (15 + 3 * rL) / 2 by -- τ fixes rL
          simp only [map_div₀, map_add, map_mul, map_ofNat, hτ_r], sub_self]
    let αL : L := ⟨α, hmem_L α hα⟩
    have hre_eq : (L.val (τ αL)).re = α.re := by
      have h0 := multiset_eq_zero_of_sum_zero (fun r hr => by
        rcases mem_map.mp hr with ⟨x, hx, rfl⟩; linarith [hle x hx]) hdiff0 _
        (mem_map.mpr ⟨αL, mem_map.mpr ⟨⟨α, hα⟩, Multiset.mem_attach _ _, rfl⟩, rfl⟩)
      change α.re - (L.val (τ αL)).re = 0 at h0; linarith -- unfold αL
    exact L.val.injective (Complex.ext hre_eq (by
      change (L.val (τ αL)).im = α.im -- unfold αL
      rw [(hS α hα).right.left.conj_im_eq_zero (hroot αL hα), (hS α hα).right.left.im_eq_zero]))
  intro α hα
  have hmap : M.map L.val ≤ adjoin ℚ ({(√21 : ℂ)} : Set ℂ) :=
    IntermediateField.map_le_iff_le_comap.mpr <| IntermediateField.adjoin_le_iff.mpr fun x hx =>
      (Set.mem_singleton_iff.mp hx) ▸ subset_adjoin ℚ _ (Set.mem_singleton _)
  exact hmap ⟨⟨α, hmem_L α hα⟩,
    by rw [← IsGalois.fixedField_fixingSubgroup M]; exact hfix α hα, rfl⟩

/-- A multiset of positive integers with sum `3` is `{3}`, `{1, 2}` or `{1, 1, 1}`. -/
private lemma multiset_pos_sum_three {B : Multiset ℤ} (hpos : ∀ k ∈ B, 1 ≤ k) (hsum : B.sum = 3) :
    B = {3} ∨ B = {1, 2} ∨ B = {1, 1, 1} := by
  induction B using Quot.inductionOn with
  | h l =>
    simp only [Multiset.quot_mk_to_coe'', Multiset.mem_coe, Multiset.sum_coe] at hpos hsum ⊢
    match l with
    | [] => simp at hsum
    | [a] => simp only [List.sum_cons, List.sum_nil, add_zero] at hsum; subst hsum; exact Or.inl rfl
    | [a, b] =>
      have := hpos a (by simp); have := hpos b (by simp); simp at hsum
      rcases (by omega : (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [Or.inr (Or.inl rfl), Or.inr (Or.inl (Multiset.cons_swap 2 1 0))]
    | [a, b, c] =>
      have := hpos a (by simp); have := hpos b (by simp); have := hpos c (by simp); simp at hsum
      rcases (by omega : a = 1 ∧ b = 1 ∧ c = 1) with ⟨rfl, rfl, rfl⟩; exact Or.inr (Or.inr rfl)
    | a :: b :: c :: d :: t =>
      have := hpos a (by simp); have := hpos b (by simp)
      have := hpos c (by simp); have := hpos d (by simp)
      have : 0 ≤ t.sum := List.sum_nonneg fun x hx => by linarith [hpos x (by simp [hx])]
      simp only [List.sum_cons] at hsum; omega

/-- **Lemma A.4.2.** If a multiset `S` of totally positive algebraic integers, each equal to its
own house (`IsTotallyPosMax`), has sum `(15 + 3√21)/2`, then `S` is one of

1. `{(15 + 3√21)/2}`,
2. `{(5 + √21)/2, 5 + √21}`,
3. `{(5 + √21)/2, (5 + √21)/2, (5 + √21)/2}`.

That each of the three does occur is `isTotallyPosMax_of_mem_decomposition`. -/
theorem totallyPositive_decomposition_classification (S : Multiset ℂ)
    (hS : ∀ α ∈ S, IsTotallyPosMax α)
    (hsum : S.sum = (15 + 3 * (√21 : ℂ)) / 2) :
    S = {(15 + 3 * (√21 : ℂ)) / 2} ∨ S = {(5 + (√21 : ℂ)) / 2, 5 + (√21 : ℂ)} ∨
    S = {(5 + (√21 : ℂ)) / 2, (5 + (√21 : ℂ)) / 2, (5 + (√21 : ℂ)) / 2} := by
  classical
  have hmemQ (α : ℂ) (hα : α ∈ S) : ∃ a b : ℤ, Even (a - b) ∧ 0 ≤ b ∧ (b : ℝ) * √21 < a ∧
      α = ((a : ℂ) + (b : ℂ) * (√21 : ℂ)) / 2 := by
    obtain ⟨q, r, hqr⟩ := (mem_adjoin_sqrt_21_iff α).mp (ostrik_galois_mem_quad21 S hS hsum α hα)
    obtain ⟨a, b, heven, hab⟩ := ring_of_integers_sqrt_21 (hqr ▸ (hS α hα).left)
    have hc := (isTotallyPosMax_quadratic_21_iff heven).mp ((hqr.trans hab) ▸ hS α hα)
    exact ⟨a, b, heven, hc.left, hc.right, hqr.trans hab⟩
  let aFn : ℂ → ℤ := fun α => if h : α ∈ S then (hmemQ α h).choose else 0
  let bFn : ℂ → ℤ := fun α => if h : α ∈ S then (hmemQ α h).choose_spec.choose else 0
  have hprop (α : ℂ) (hα : α ∈ S) : Even (aFn α - bFn α) ∧ 0 ≤ bFn α ∧ (bFn α : ℝ) * √21 < aFn α ∧
      α = ((aFn α : ℂ) + (bFn α : ℂ) * (√21 : ℂ)) / 2 :=
    (by simp only [aFn, bFn, hα, ↓reduceDIte]; exact (hmemQ α hα).choose_spec.choose_spec)
  have hab_sums : (S.map aFn).sum = 15 ∧ (S.map bFn).sum = 3 := by
    have h1 : S.sum = (((S.map aFn).sum : ℂ) + ((S.map bFn).sum : ℂ) * (√21 : ℂ)) / 2 := by
      rw [show S.sum = (S.map (fun x => (1 / 2 : ℂ) * aFn x + ((√21 : ℂ) / 2) * bFn x)).sum by
        conv_lhs => rw [← Multiset.map_id' S]
        exact congr_arg Multiset.sum (Multiset.map_congr rfl fun α hα => by
          conv_lhs => rw [(hprop α hα).right.right.right]
          ring), multiset_sum_lin, multiset_sum_cast, multiset_sum_cast]; ring
    set A : ℤ := (S.map aFn).sum; set B : ℤ := (S.map bFn).sum; rw [hsum] at h1
    have hre := congr_arg Complex.re h1
    simp only [div_ofNat_re, add_re, mul_re, ofReal_re, ofReal_im, intCast_re, intCast_im,
      re_ofNat, mul_zero, sub_zero] at hre
    have h := rat_linear_indep_sqrt_21 (q₁ := A) (r₁ := B) (q₂ := 15) (r₂ := 3)
      (by push_cast; linarith)
    exact ⟨by exact_mod_cast h.left, by exact_mod_cast h.right⟩
  have hb_pos (α : ℂ) (hα : α ∈ S) : 1 ≤ bFn α := by
    by_contra hlt; have hb0 : bFn α = 0 := (by linarith [(hprop α hα).right.left])
    have ha_ge2 : (2 : ℝ) ≤ aFn α := by
      rcases (by simpa [hb0] using (hprop α hα).left : Even (aFn α)) with ⟨k, hk⟩
      have : 0 < aFn α := (by simpa [hb0] using (hprop α hα).right.right.left)
      exact_mod_cast (by omega : (2 : ℤ) ≤ aFn α)
    have hle := multiset_le_sum_map (f := fun x => (1 : ℝ) * aFn x + (-√21) * bFn x)
      (fun x hx => by linarith [(hprop x hx).right.right.left]) hα
    rw [multiset_sum_lin, multiset_sum_cast, multiset_sum_cast, hab_sums.left, hab_sums.right,
      hb0, Int.cast_zero, mul_zero, add_zero, one_mul] at hle
    push_cast at hle; nlinarith [sq_sqrt_twentyOne, sqrt_twentyOne_pos]
  have ha_ge_5b (α : ℂ) (hα : α ∈ S) : 5 * bFn α ≤ aFn α := by
    obtain ⟨he, -, hlt, -⟩ := hprop α hα; have hb1 := hb_pos α hα; rcases he with ⟨k, hk⟩
    have hb3 : bFn α ≤ 3 :=
      hab_sums.right ▸ multiset_le_sum_map (f := bFn) (fun x hx => (hprop x hx).right.left) hα
    have hbd (m : ℤ) (hm : (m : ℝ) < (bFn α : ℝ) * √21) : m < aFn α :=
      (by exact_mod_cast lt_trans hm hlt)
    rcases (by omega : bFn α = 1 ∨ bFn α = 2 ∨ bFn α = 3) with hb | hb | hb
    · have := hbd 4 (by rw [hb]; push_cast; nlinarith
          [sq_sqrt_twentyOne, sqrt_twentyOne_pos]); omega
    · have := hbd 9 (by rw [hb]; push_cast; nlinarith
          [sq_sqrt_twentyOne, sqrt_twentyOne_pos]); omega
    · have := hbd 13 (by rw [hb]; push_cast; nlinarith
          [sq_sqrt_twentyOne, sqrt_twentyOne_pos]); omega
  have ha_eq_5b (α : ℂ) (hα : α ∈ S) : aFn α = 5 * bFn α := by
    have h0 := multiset_eq_zero_of_sum_zero (T := S.map (fun x => (1 : ℤ) * aFn x + (-5) * bFn x))
      (fun r hr => by rcases mem_map.mp hr with ⟨x, hx, rfl⟩; linarith [ha_ge_5b x hx])
      (by rw [multiset_sum_lin S aFn bFn 1 (-5), hab_sums.left, hab_sums.right]; norm_num)
      _ (mem_map.mpr ⟨α, hα, rfl⟩); omega
  have hS_eq : S = (S.map bFn).map (fun k : ℤ => (k : ℂ) * ((5 + (√21 : ℂ)) / 2)) := by
    rw [Multiset.map_map]; conv_lhs => rw [← Multiset.map_id' S]
    refine Multiset.map_congr rfl fun α hα => ?_; change α = (bFn α : ℂ) * ((5 + (√21 : ℂ)) / 2)
    conv_lhs => rw [(hprop α hα).right.right.right, ha_eq_5b α hα]
    push_cast; ring
  rw [hS_eq]
  rcases multiset_pos_sum_three (fun k hk => by
    rcases mem_map.mp hk with ⟨x, hx, rfl⟩; exact hb_pos x hx) hab_sums.right with h1 | h2 | h3
  · rw [h1, map_singleton]; left; congr 1; push_cast; ring
  · rw [h2]; right; left
    simp only [Multiset.insert_eq_cons, map_cons, map_singleton, Int.cast_one, one_mul]
    congr 2; push_cast; ring
  · rw [h3]; right; right; simp

/-- The converse half of **Lemma A.4.2**: each of the multisets `{(15 + 3√21)/2}`,
`{(5 + √21)/2, 5 + √21}` and `{(5 + √21)/2, (5 + √21)/2, (5 + √21)/2}` consists of numbers
satisfying `IsTotallyPosMax` and has sum `(15 + 3√21)/2`. -/
theorem isTotallyPosMax_of_mem_decomposition :
    let α1 : ℂ := (5 + (√21 : ℂ)) / 2; let α2 : ℂ := 5 + (√21 : ℂ)
    let α3 : ℂ := (15 + 3 * (√21 : ℂ)) / 2
    ((∀ α ∈ ({α3} : Multiset ℂ), IsTotallyPosMax α) ∧ ({α3} : Multiset ℂ).sum = α3) ∧
    ((∀ α ∈ ({α1, α2} : Multiset ℂ), IsTotallyPosMax α) ∧ ({α1, α2} : Multiset ℂ).sum = α3) ∧
    ((∀ α ∈ ({α1, α1, α1} : Multiset ℂ), IsTotallyPosMax α) ∧
      ({α1, α1, α1} : Multiset ℂ).sum = α3) := by
  have hk (b : ℤ) (hb : 0 < b) :
      IsTotallyPosMax ((((5 * b : ℤ) : ℂ) + (b : ℂ) * (√21 : ℂ)) / 2) :=
    (isTotallyPosMax_quadratic_21_iff ⟨2 * b, by omega⟩).mpr ⟨hb.le, by
      have : (0 : ℝ) < b := (by exact_mod_cast hb); push_cast; nlinarith
          [sq_sqrt_twentyOne, sqrt_twentyOne_pos]⟩
  have h1 : IsTotallyPosMax ((5 + (√21 : ℂ)) / 2) := (by simpa using hk 1 (by omega))
  have h2 : IsTotallyPosMax (5 + (√21 : ℂ)) := (by convert hk 2 (by omega) using 1; push_cast; ring)
  have h3 : IsTotallyPosMax ((15 + 3 * (√21 : ℂ)) / 2) := (by simpa using hk 3 (by omega))
  exact ⟨⟨by simp [h3], by simp⟩, ⟨by simp [h1, h2], by rw [Multiset.sum_pair]; ring⟩,
    ⟨by simp [h1], by simp only [Multiset.insert_eq_cons, sum_cons, Multiset.sum_singleton]; ring⟩⟩

/-! ### Non-closure under multiplication

In decompositions (2) and (3) of Lemma A.4.2 the dimensions would be
`d = √((5 + √21)/2) = (√3 + √7)/2` and, in case (2), also `√(5 + √21)`. The paper observes that
the subgroup of `ℂ` generated by `1` and these dimensions is not closed under multiplication. -/

/-- Decomposition (2) of Lemma A.4.2 does not give a ring: with `d = (√3 + √7)/2`, the square
`d²` is not an integer combination of `1`, `d` and `√(5 + √21)`. -/
theorem ostrik_decom_case2_not_closed :
    ¬ ∃ k m n : ℤ, ((√3 + √7) / 2) ^ 2 =
      (k : ℝ) + (m : ℝ) * ((√3 + √7) / 2) + (n : ℝ) * √(5 + √21) := by
  rintro ⟨k, m, n, h⟩
  rw [show √(5 + √21) = √2 * ((√3 + √7) / 2) by
    rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)]
    nlinarith [sqrt_three_mul_sqrt_seven, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), sq_sqrt_three,
        sq_sqrt_seven]] at h
  set c : ℤ := 5 - 2 * k; set u : ℝ := √3 + √7
  have hu2 : u ^ 2 = 10 + 2 * √21 :=
      (by simp only [u]; nlinarith [sqrt_three_mul_sqrt_seven, sq_sqrt_three, sq_sqrt_seven])
  have hA : (c : ℝ) + √21 = ((m : ℝ) + (n : ℝ) * √2) * u :=
    (by simp only [c, u]; push_cast; nlinarith
        [sqrt_three_mul_sqrt_seven, sq_sqrt_three, sq_sqrt_seven])
  by_cases hm0 : m = 0
  · subst hm0
    have hsq := rat_linear_indep_sqrt_21 (q₁ := c ^ 2 + 21) (r₁ := 2 * c)
      (q₂ := 20 * n ^ 2) (r₂ := 4 * n ^ 2) (by
        have h0 : ((c : ℝ) + √21) ^ 2 = (n : ℝ) ^ 2 * √2 ^ 2 * u ^ 2 :=
          (by rw [show (c : ℝ) + √21 = (n : ℝ) * √2 * u by simpa using hA]; ring)
        rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), hu2] at h0; push_cast; nlinarith
            [sq_sqrt_twentyOne])
    have : 2 * c = 4 * n ^ 2 := (by exact_mod_cast hsq.right); omega
  · have hlin : (c : ℝ) + √21 - (m : ℝ) * u = (n : ℝ) * √2 * u := (by linarith)
    set P : ℚ := (c : ℚ) ^ 2 + 21 + 10 * ((m : ℚ) ^ 2 - 2 * (n : ℚ) ^ 2)
    set Q : ℚ := 2 * (c : ℚ) + 2 * ((m : ℚ) ^ 2 - 2 * (n : ℚ) ^ 2)
    have hAu : 2 * (m : ℝ) * ((c : ℝ) + √21) * u = (P : ℝ) + (Q : ℝ) * √21 := by
      simp only [P, Q]; push_cast
      linear_combination -(congr_arg (· ^ 2) hlin) + ((m : ℝ) ^ 2 - 2 * (n : ℝ) ^ 2) * hu2 -
        (n : ℝ) ^ 2 * u ^ 2 * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2) + sq_sqrt_twentyOne
    have hden_ne : (2 * (m : ℚ) * ((c : ℚ) ^ 2 - 21)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast hm0))
        (sub_ne_zero.mpr (rat_sq_ne_of_irrational (N := 21) irrational_sqrt_21))
    have hdenR : (2 * (m : ℝ) * ((c : ℝ) ^ 2 - 21)) ≠ 0 := (by exact_mod_cast hden_ne)
    set p : ℚ := (P * (c : ℚ) - 21 * Q) / (2 * (m : ℚ) * ((c : ℚ) ^ 2 - 21))
    set q : ℚ := (Q * (c : ℚ) - P) / (2 * (m : ℚ) * ((c : ℚ) ^ 2 - 21))
    have hu_quad : u = (p : ℝ) + (q : ℝ) * √21 := mul_left_cancel₀ hdenR <| by
      linear_combination congr_arg (fun x : ℝ => ((c : ℝ) - √21) * x) hAu +
        2 * (m : ℝ) * u * sq_sqrt_twentyOne - (Q : ℝ) * sq_sqrt_twentyOne -
        (by simp only [p]; push_cast; exact mul_div_cancel₀ _ hdenR :
          (2 * (m : ℝ) * ((c : ℝ) ^ 2 - 21)) * p = (P : ℝ) * c - 21 * Q) -
        (by simp only [q]; push_cast; exact mul_div_cancel₀ _ hdenR :
          (2 * (m : ℝ) * ((c : ℝ) ^ 2 - 21)) * q = (Q : ℝ) * c - P) * √21
    have hpq := rat_linear_indep_sqrt_21 (q₁ := p ^ 2 + 21 * q ^ 2) (r₁ := 2 * p * q)
      (q₂ := 10) (r₂ := 2) (by
        have : u ^ 2 = ((p : ℝ) + (q : ℝ) * √21) ^ 2 := (by rw [hu_quad])
        push_cast; linear_combination -this + hu2 - (q : ℝ) ^ 2 * sq_sqrt_twentyOne)
    have hp0 : p ≠ 0 := fun h0 => by rw [h0] at hpq; norm_num at hpq
    rcases mul_eq_zero.mp (by
      have h1 := hpq.left; rw [show q = 1 / p by field_simp [hp0]; linarith [hpq.right]] at h1
      field_simp [pow_ne_zero 2 hp0] at h1; linarith : (p ^ 2 - 3) * (p ^ 2 - 7) = 0) with h | h
    exacts [rat_sq_ne_of_irrational (N := 3) (irrational_sqrt_of_sq_bounds (m := 1)
      (by norm_num) (by norm_num)) (sub_eq_zero.mp h),
      rat_sq_ne_of_irrational (N := 7) (irrational_sqrt_of_sq_bounds (m := 2)
      (by norm_num) (by norm_num)) (sub_eq_zero.mp h)]

/-- Decomposition (3) of Lemma A.4.2 does not give a ring: with `d = (√3 + √7)/2`, the square
`d²` is not an integer combination of `1` and `d`. -/
theorem ostrik_decom_case3_not_closed :
    ¬ ∃ k m : ℤ, ((√3 + √7) / 2) ^ 2 = (k : ℝ) + (m : ℝ) * ((√3 + √7) / 2) :=
  fun ⟨k, m, h⟩ => ostrik_decom_case2_not_closed ⟨k, m, 0, by simpa using h⟩

end Papers.arxiv_1004_0665
