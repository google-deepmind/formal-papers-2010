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
public import Papers.arxiv_1004_0665.NormalizedTrace.Basic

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
# Cassels' lemmas on the normalized trace

This file proves the lower bounds of Cassels for the normalized trace `normTrace α` (the paper's
`ℳ(α)`) of a cyclotomic integer in terms of `numRoots α` (the paper's `𝒩(α)`, the least number of
roots of unity with sum `α`), which Calegari, Morrison, Snyder, *Cyclotomic integers, fusion
categories, and subfactors* (arXiv:1004.0665v2) quote in Section 5.1 and use throughout
Sections 5 to 9. It also contains Lemma 6.4.2, an exact formula for `normTrace (1 + ζ_n)`, and
the rationality of `normTrace` on cyclotomic integers.

## Main results

* `exists_majority_coeff_of_normTrace_lt`: the Corollary to Cassels' Lemma 1. If `p` is an odd
  prime not dividing `M` and `β = ∑ i : Fin p, α i * ζ ^ i` with `α i ∈ ℚ(ζ_M)` integral has
  `normTrace β < (p + 3) / 4`, then at least `(p + 1) / 2` of the `α i` are equal.
* `exists_decomp_card_support_le_of_thirteen_le`: **Lemma 6.4.2**. For `p ≥ 13`, a real `β` with
  `normTrace β < 23 / 6` has an expansion with at most `(p - 1) / 2` nonzero coefficients and
  `λ = 0`.
* `three_halves_le_normTrace_of_two_le_numRoots`: Cassels' Lemma 2 (Lemma 5.1.3 of the paper),
  `2 ≤ numRoots α → 3 / 2 ≤ normTrace α`.
* `two_le_normTrace_of_three_le_numRoots`: Cassels' Lemma 3 (Lemma 5.1.4 of the paper),
  `3 ≤ numRoots α → 2 ≤ normTrace α`.
* `normTrace_one_add_zeta`: `normTrace (1 + ζ_n) = 2 * (1 + μ n / φ n)`.
* `normTrace_mul_deg_mem_int`, `normTrace_mem_rat`: for a cyclotomic integer `β`,
  `deg β * normTrace β` is an integer, so `normTrace β` is rational (Remark 2.0.3).

## Implementation notes

The paper cites Cassels' Lemmas 2 and 3 without proof. Here they are proved by strong induction on
the conductor `N` of a cyclotomic field containing `α` (the private `cassels_strong_ind`), using
Lemma 5.2.1 when `N` is not squarefree and Equation (1) of Section 6.4 at the largest prime factor
of `N` otherwise; the base case `N ∣ 6` is `normTrace_ge_three_of_mem_cyclotomic_six`.

## References

* F. Calegari, S. Morrison, N. Snyder, *Cyclotomic integers, fusion categories, and subfactors*,
  arXiv:1004.0665v2.
* J. W. S. Cassels, *On a conjecture of R. M. Robinson about sums of roots of unity*,
  J. Reine Angew. Math. 238 (1969), Lemmas 1 to 3.
-/

public section

open scoped BigOperators ComplexConjugate Real Polynomial ArithmeticFunction.Moebius
open Complex Polynomial Finset

namespace Papers.arxiv_1004_0665

attribute [local instance] Complex.isCyclotomicExtension_cyclotomicIntermediateField

/-! ### Cassels' Lemma 1 and Lemma 6.4.2 -/

/-- If natural numbers `f x ≤ k` sum to `2 * k + 1`, then `∑ x, f x ^ 2 ≤ 2 * k ^ 2 + 1`. -/
private lemma sum_sq_le_two_mul_sq_add_one {ι : Type*} (s : Finset ι) (f : ι → ℕ) (k : ℕ)
    (hsum : ∑ x ∈ s, f x = 2 * k + 1) (hle : ∀ x ∈ s, f x ≤ k) :
    ∑ x ∈ s, f x ^ 2 ≤ 2 * k ^ 2 + 1 := by
  classical
  by_cases hk1 : k ≤ 1
  · have h1 : k = 1 := by
      by_contra h; have hk0 : k = 0 := by omega
      rw [hk0, sum_eq_zero fun x hx => Nat.le_zero.mp (hk0 ▸ hle x hx)] at hsum; omega
    subst h1; rw [show ∑ x ∈ s, f x ^ 2 = ∑ x ∈ s, f x from sum_congr rfl fun x hx => by
      have := hle x hx; interval_cases f x <;> norm_num, hsum]; norm_num
  set Sk := s.filter (fun x => f x = k); set Slt := s.filter (fun x => f x ≠ k)
  set R := ∑ x ∈ Slt, f x
  have hpart : Sk.card * k + R = 2 * k + 1 := by
    have h1 := sum_filter_add_sum_filter_not s (fun x => f x = k) f
    rwa [hsum, sum_congr rfl fun x hx => (mem_filter.mp hx).right, sum_const, smul_eq_mul] at h1
  have hdiff : ∑ x ∈ s, f x ^ 2 + ∑ x ∈ s, f x * (k - f x) = k * (2 * k + 1) := by
    rw [← sum_add_distrib, ← hsum, mul_sum]; exact sum_congr rfl fun x hx => by
      have := hle x hx; rw [sq, ← mul_add, Nat.add_sub_of_le this, mul_comm]
  have hge : k - 1 ≤ ∑ x ∈ Slt, f x * (k - f x) := by
    by_cases h2 : Sk.card = 2
    · have hR1 : R = 1 := by rw [h2] at hpart; omega
      have h1 : R * (k - 1) ≤ ∑ x ∈ Slt, f x * (k - f x) := by
        rw [sum_mul]; exact sum_le_sum fun x hx => Nat.mul_le_mul_left _ (by
          have : f x ≤ R := single_le_sum (fun _ _ => Nat.zero_le _) hx; omega)
      rwa [hR1, one_mul] at h1
    · have hR : k + 1 ≤ R := by
        have : Sk.card ≤ 2 := by nlinarith
        nlinarith [show Sk.card ≤ 1 by omega]
      exact le_trans (by omega : k - 1 ≤ R) (le_trans (by simp [R] : R ≤ ∑ x ∈ Slt, f x * 1)
        (sum_le_sum fun x hx => Nat.mul_le_mul_left _ (by
          have := hle x (mem_filter.mp hx).left; have := (mem_filter.mp hx).right; omega)))
  have := hge.trans (sum_le_sum_of_subset (filter_subset _ _))
  have : 2 * k ^ 2 + k = k * (2 * k + 1) := by ring
  omega

/-- **Corollary to Cassels' Lemma 1.** Let `p` be an odd prime not dividing `M`, `ζ` a primitive
`p`-th root of unity, and `β = ∑ i : Fin p, α i * ζ ^ i` with each `α i` an algebraic integer in
`ℚ(ζ_M)`. If `normTrace β < (p + 3) / 4`, then at least `(p + 1) / 2` of the `α i` are equal to
a common value `c`. -/
theorem exists_majority_coeff_of_normTrace_lt {p M : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hM : 0 < M)
    (hndvd : ¬ p ∣ M)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p) {α : Fin p → ℂ}
    (hα : ∀ i : Fin p, IsIntegral ℤ (α i) ∧ α i ∈ cyclotomicIntermediateField M)
    (hsmall : normTrace (∑ i : Fin p, α i * ζ ^ (i : ℕ)) < ((p : ℝ) + 3) / 4) :
    ∃ c ∈ cyclotomicIntermediateField M, IsIntegral ℤ c ∧
      (p + 1) / 2 ≤ (univ.filter (fun i : Fin p => α i = c)).card := by
  by_contra hno; push Not at hno; have hp_odd := hp.eq_two_or_odd.resolve_left hp2
  set k := (p - 1) / 2; have hp_eq : p = 2 * k + 1 := by omega
  let S := univ.image α; let f : ℂ → ℕ := fun v => (univ.filter (fun i : Fin p => α i = v)).card
  have hf_sum : ∑ v ∈ S, f v = 2 * k + 1 := by
    have h := card_eq_sum_card_fiberwise (f := α) (s := univ) (t := S)
      (fun i _ => mem_image_of_mem α (mem_univ i))
    simp only [card_univ, Fintype.card_fin] at h; rw [← h, hp_eq]
  have hsq_le : ∑ v ∈ S, f v ^ 2 ≤ 2 * k ^ 2 + 1 :=
    sum_sq_le_two_mul_sq_add_one S f k hf_sum fun v hv => by
      rcases mem_image.mp hv with ⟨i₀, _, rfl⟩
      have hlt : f (α i₀) < (p + 1) / 2 := hno (α i₀) (hα i₀).right (hα i₀).left; omega
  have hge : ((p : ℝ) ^ 2 - ∑ v ∈ S, (f v : ℝ) ^ 2) / 2 ≤
      ((p - 1 : ℕ) : ℝ) * normTrace (∑ i : Fin p, α i * ζ ^ (i : ℕ)) := by
    rw [cassels_eq_one_symm hp hM hndvd hζ (fun i => (hα i).right)]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    have h1 : ∑ i : Fin p, ∑ j : Fin p, (if α i ≠ α j then (1 : ℝ) else 0) ≤
        ∑ i : Fin p, ∑ j : Fin p, normTrace (α i - α j) :=
      sum_le_sum fun i _ => sum_le_sum fun j _ => by
        split_ifs with hne <;> [exact one_le_normTrace_of_ne_zero ((hα i).left.sub (hα j).left)
          (sub_ne_zero.mpr hne); exact normTrace_nonneg _]
    have h2 := sum_ne_eq_sq_sub_sum_fiber_sq (univ : Finset (Fin p)) α
    simp only [card_univ, Fintype.card_fin] at h2; linarith
  have : ∑ v ∈ S, (f v : ℝ) ^ 2 ≤ 2 * (k : ℝ) ^ 2 + 1 := by exact_mod_cast hsq_le
  have : (p : ℝ) = 2 * (k : ℝ) + 1 := by exact_mod_cast hp_eq
  have : ((p - 1 : ℕ) : ℝ) = 2 * (k : ℝ) := by exact_mod_cast (by omega : p - 1 = 2 * k)
  have : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by have := hp.two_le; omega); nlinarith

/-- **Lemma 6.4.2.** Let `p ≥ 13` be a prime not dividing `M`, and let
`β = ∑ i : Fin p, α i * ζ ^ i` be real with each `α i` an algebraic integer in `ℚ(ζ_M)` and
`normTrace β < 23 / 6`. Then `β` has another such expansion with coefficients `α' i`, at most
`(p - 1) / 2` of which are nonzero, satisfying `star (α' i) = α' (-i)` (that is, `λ = 0`). -/
theorem exists_decomp_card_support_le_of_thirteen_le {p M : ℕ} (hp : p.Prime) (hp13 : 13 ≤ p)
    (hM : 0 < M) (hndvd : ¬ p ∣ M)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p) {α : Fin p → ℂ}
    (hα : ∀ i : Fin p, IsIntegral ℤ (α i) ∧ α i ∈ cyclotomicIntermediateField M)
    (hreal : (∑ i : Fin p, α i * ζ ^ (i : ℕ)).im = 0)
    (hsmall : normTrace (∑ i : Fin p, α i * ζ ^ (i : ℕ)) < 23 / 6) :
    ∃ α' : Fin p → ℂ, (∀ i : Fin p, IsIntegral ℤ (α' i) ∧ α' i ∈ cyclotomicIntermediateField M) ∧
      ∑ i : Fin p, α' i * ζ ^ (i : ℕ) = ∑ i : Fin p, α i * ζ ^ (i : ℕ) ∧
      (univ.filter (fun i : Fin p => α' i ≠ 0)).card ≤ (p - 1) / 2 ∧
      ∀ i : Fin p, star (α' i) = α' (-i) := by
  have : NeZero p := ⟨hp.ne_zero⟩; have hp2 : p ≠ 2 := by omega
  have hp_odd := hp.eq_two_or_odd.resolve_left hp2
  obtain ⟨c, hc_mem, hc_int, hfreq⟩ := exists_majority_coeff_of_normTrace_lt hp hp2 hM hndvd hζ hα
    (by have : (13 : ℝ) ≤ (p : ℝ) := Nat.ofNat_le_cast.mpr hp13; linarith)
  let α' : Fin p → ℂ := fun i => α i - c
  have hα' : ∀ i : Fin p, IsIntegral ℤ (α' i) ∧ α' i ∈ CF M :=
    fun i => ⟨(hα i).left.sub hc_int, sub_mem (hα i).right hc_mem⟩
  obtain ⟨hsum_eq, hcard_eq⟩ := sum_sub_const_mul_pow_primitiveRoot hp hζ α c
  obtain ⟨lam, _, hbal⟩ := cyclotomic_decomp_coprime_real hp hM hndvd hζ (fun i => (hα' i).right)
    (by rw [hsum_eq]; exact hreal)
  have hX_le : (univ.filter (fun i : Fin p => α' i ≠ 0)).card ≤ (p - 1) / 2 := by
    rw [hcard_eq]; omega
  have hlam0 : lam = 0 := by
    by_contra hne; have := (shift_properties_of_star_eq_neg_add hp hp2 hbal).right.left hne; omega
  exact ⟨α', hα', hsum_eq, hX_le, fun i => by rw [hbal i, hlam0, add_zero]⟩

/-! ### Cassels' Lemmas 2 and 3 -/

/-- Base case: an algebraic integer `α ∈ ℚ(ζ_6)` with `2 ≤ numRoots α` has `3 ≤ normTrace α`. -/
private lemma normTrace_ge_three_of_mem_cyclotomic_six {α : ℂ}
    (hint : IsIntegral ℤ α) (hmem : α ∈ CF 6) (hnum : 2 ≤ numRoots α) : 3 ≤ normTrace α := by
  have h6 : 0 < 6 := by norm_num
  have : NeZero 6 := ⟨by norm_num⟩; let ζ6 := zeta 6
  obtain ⟨P, hα_eq⟩ := exists_intPoly_aeval_zeta_eq h6 hint hmem
  have hζ6_val : ζ6 = (1 / 2 : ℝ) + (Real.sqrt 3 / 2 : ℝ) * I := by
    rw [show ζ6 = exp (2 * Real.pi * I / 6) from zeta_def_of_ne_zero (by norm_num),
      (by push_cast; ring : (2 : ℂ) * Real.pi * I / 6 = ((Real.pi / 3 : ℝ) : ℂ) * I),
      exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_three, Real.sin_pi_div_three]
  have hζ6_sq : ζ6 ^ 2 = ζ6 - 1 := by
    have h3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by norm_cast; exact Real.sq_sqrt (by norm_num)
    rw [hζ6_val]; push_cast; linear_combination (1 / 4 : ℂ) * I ^ 2 * h3 + (3 / 4 : ℂ) * I_sq
  have ⟨a, b, hα_eq_ab⟩ : ∃ a b : ℤ, α = (a : ℂ) + (b : ℂ) * ζ6 := by
    rw [hα_eq]; refine Polynomial.induction_on' P (fun _ _ ⟨a₁, b₁, h1⟩ ⟨a₂, b₂, h2⟩ =>
      ⟨a₁ + a₂, b₁ + b₂, by rw [map_add, h1, h2]; push_cast; ring⟩) fun n c => ?_
    have hex : ∀ k : ℕ, ∃ a b : ℤ, ζ6 ^ k = (a : ℂ) + (b : ℂ) * ζ6 := fun k => by
      induction k with
      | zero => exact ⟨1, 0, by simp⟩
      | succ k ih => rcases ih with ⟨a, b, hk⟩; exact ⟨-b, a + b, by
          rw [pow_succ, hk, add_mul, mul_assoc, ← sq, hζ6_sq]; push_cast; ring⟩
    rcases hex n with ⟨a, b, hn⟩
    exact ⟨c * a, c * b, by simp only [aeval_monomial, eq_intCast]; change (c : ℂ) * ζ6 ^ n = _
                            rw [hn]; push_cast; ring⟩
  have hnt_eq : normTrace α = ((a ^ 2 + a * b + b ^ 2 : ℤ) : ℝ) := by
    have h6u : ∀ u : (ZMod 6)ˣ, u = 1 ∨ u = -1 := by decide
    rw [normTrace_eq_avg_cyclotomic hmem,
      sum_congr rfl fun u _ => show ‖cHom 6 u α‖ ^ 2 = ‖α‖ ^ 2 by
        rcases h6u u with rfl | rfl <;>
          [rw [cyclotomicRingHom_one_apply hmem]; rw
              [cyclotomicRingHom_neg_one_eq_star hmem, norm_star]],
      sum_const, card_univ, nsmul_eq_mul,
      mul_div_cancel_left₀ _ (by rw [ZMod.card_units_eq_totient]; norm_num),
      hα_eq_ab, hζ6_val, ← normSq_eq_norm_sq, normSq_apply]
    simp only [add_re, intCast_re, mul_re, ofReal_re, I_re, mul_zero, sub_zero, intCast_im,
      zero_mul, add_im, ofReal_im, mul_im, I_im, mul_one, add_zero, zero_add]
    push_cast; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  rw [hnt_eq]; set q : ℤ := a ^ 2 + a * b + b ^ 2
  have h4q : 4 * q = (2 * a + b) ^ 2 + 3 * b ^ 2 := by simp only [q]; ring
  by_contra hlt; push Not at hlt
  have hq_le : q ≤ 2 := Int.lt_add_one_iff.mp (by exact_mod_cast (by linarith : (q : ℝ) < 3))
  have hζ6_3 : ζ6 ^ 3 = -1 := by linear_combination (ζ6 + 1) * hζ6_sq
  have hζ6_2 : (ζ6 - 1) ^ 6 = 1 := by
    rw [← hζ6_sq]; linear_combination (ζ6 ^ 9 - ζ6 ^ 6 + ζ6 ^ 3 - 1) * hζ6_3
  have hnot_ru : α ^ 6 ≠ 1 := fun h1 =>
    absurd ((numRoots_eq_one_iff (isCyclotomicInt_of_mem_cyclotomicField h6 ⟨hint, hmem⟩)).mpr
        (isRootOfUnity_iff.mpr ⟨6, h6, h1⟩))
      (by omega)
  have ⟨_, _⟩ : -1 ≤ b ∧ b ≤ 1 := by constructor <;> nlinarith
  have ⟨_, _⟩ : -2 ≤ a ∧ a ≤ 2 := by constructor <;> nlinarith
  interval_cases b <;> interval_cases a <;>
    first | omega | (refine hnot_ru ?_; rw [hα_eq_ab]; push_cast; norm_num; done)
          | (refine hnot_ru ?_; rw [hα_eq_ab]; push_cast; linear_combination hζ6_2)
          | (refine hnot_ru ?_; rw [hα_eq_ab]; push_cast; linear_combination (ζ6 ^ 3 - 1) * hζ6_3)
          | (rw [(by rw [hα_eq_ab]; simp : α = 0), numRoots_zero] at hnum; omega)

private lemma dvd_six_of_sf {n : ℕ} (hsf : Squarefree n) (h : ∀ q, q.Prime → q ∣ n → q ≤ 3) :
    n ∣ 6 := by
  simpa [Nat.prod_primeFactors_of_squarefree hsf] using
    prod_dvd_prod_of_subset n.primeFactors {2, 3} id fun q hq => by
      have ⟨hqp, hqd, _⟩ := Nat.mem_primeFactors.mp hq
      have := h q hqp hqd; have := hqp.two_le; simp only [mem_insert, mem_singleton]; omega

/-- Induction scheme for lower bounds `k ≤ numRoots α → B ≤ normTrace α` on cyclotomic integers,
by strong induction on the conductor: it suffices to establish the bound `B ≤ 3` in the step
`N = p * M` with `p ∣ M` (`hstep_sq`) and in the step with `M` squarefree and `p ≥ 5` its largest
prime factor, after subtracting a most frequent coefficient (`hstep_cop`). -/
private lemma cassels_strong_ind (k : ℕ) (hk : 2 ≤ k) (B : ℝ) (hB3 : B ≤ 3)
    (hstep_sq : ∀ {p M : ℕ}, p.Prime → 0 < M → p ∣ M → ∀ {γ : Fin p → ℂ},
      (∀ i, IsIntegral ℤ (γ i) ∧ γ i ∈ CF M) →
      k ≤ numRoots (∑ i : Fin p, γ i * zeta (p * M) ^ (i : ℕ)) →
      2 ≤ (nzFin γ).card → B ≤ ∑ i : Fin p, normTrace (γ i))
    (hstep_cop : ∀ {p M : ℕ}, p.Prime → 5 ≤ p → 0 < M → ¬ p ∣ M →
      Squarefree M → (∀ q, q.Prime → q ∣ M → q ≤ p) → ∀ {γ₀ : Fin p → ℂ} {i_c : Fin p},
      let γ : Fin p → ℂ := fun i => γ₀ i - γ₀ i_c
      (∀ i, IsIntegral ℤ (γ₀ i) ∧ γ₀ i ∈ CF M) → (∀ i, IsIntegral ℤ (γ i) ∧ γ i ∈ CF M) →
      (∀ v, freqFin γ₀ v ≤ freqFin γ₀ (γ₀ i_c)) → (nzFin γ).card = p - freqFin γ₀ (γ₀ i_c) →
      ∑ i : Fin p, γ i * zeta p ^ (i : ℕ) = ∑ i : Fin p, γ₀ i * zeta p ^ (i : ℕ) →
      1 ≤ freqFin γ₀ (γ₀ i_c) → k ≤ numRoots (∑ i : Fin p, γ i * zeta p ^ (i : ℕ)) →
      2 ≤ (nzFin γ).card → B ≤ normTrace (∑ i : Fin p, γ i * zeta p ^ (i : ℕ))) :
    ∀ {α : ℂ}, IsCyclotomicInt α → k ≤ numRoots α → B ≤ normTrace α := by
  suffices h : ∀ N : ℕ, 0 < N → ∀ β : ℂ, IsIntegral ℤ β → β ∈ CF N → k ≤ numRoots β →
      B ≤ normTrace β by
    intro α hα hnum; rcases hα.exists_mem_cyclotomic with ⟨N, hN, hmem⟩
    exact h N hN α hα.isIntegral hmem hnum
  intro N; induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro hN β hint hmem hnum
    have hβ_ne : β ≠ 0 := fun h0 => by rw [h0, numRoots_zero] at hnum; omega
    have hred : ∀ {p M : ℕ} (hM : 0 < M) (hMlt : M < N) {γ : Fin p → ℂ} {ζ : ℂ},
        IsRootOfUnity ζ → (∀ i, IsIntegral ℤ (γ i) ∧ γ i ∈ CF M) →
        β = ∑ i : Fin p, γ i * ζ ^ (i : ℕ) →
        (2 ≤ (nzFin γ).card → B ≤ normTrace β) → B ≤ normTrace β :=
      fun {p M} hM hMlt {γ ζ} hζ hγ hβ_eq hge2 => by
      by_cases hX2 : 2 ≤ (nzFin γ).card; · exact hge2 hX2
      rcases eq_empty_or_nonempty (nzFin γ) with hemp | ⟨i₀, hi₀⟩
      · exact absurd (hβ_eq.trans (sum_eq_zero fun i _ => by
          have hnot : i ∉ nzFin γ := hemp ▸ notMem_empty i
          simp only [nzFin, mem_filter, mem_univ, true_and, not_not] at hnot
          rw [hnot, zero_mul])) hβ_ne
      · have hse : β = ζ ^ (i₀ : ℕ) * γ i₀ := hβ_eq.trans (by
          rw [sum_eq_single i₀ (fun j _ hne => by
            have : j ∉ nzFin γ := fun hj =>
              hne (card_le_one.mp (by omega : (nzFin γ).card ≤ 1) j hj i₀ hi₀)
            simp only [nzFin, mem_filter, mem_univ, true_and, not_not] at this; rw [this, zero_mul])
            (fun h => absurd (mem_univ i₀) h), mul_comm])
        have hci := isCyclotomicInt_of_mem_cyclotomicField hM (hγ i₀); rw
            [hse, normTrace_mul_rootOfUnity hci (hζ.pow i₀.val)]
        exact ih M hMlt hM (γ i₀) (hγ i₀).left (hγ i₀).right
          (by rwa [hse, numRoots_mul_rootOfUnity hci (hζ.pow i₀.val)] at hnum)
    by_cases h6 : N ∣ 6
    · linarith [normTrace_ge_three_of_mem_cyclotomic_six hint
        (cyclotomicIntermediateField_le_of_dvd (by norm_num) h6 hmem) (by omega)]
    by_cases hsq : ∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ N
    · rcases hsq with ⟨p, hp, r, hr⟩; let M := p * r
      have hN_eq : N = p * M := by simp only [M]; linarith
      have hM : 0 < M := Nat.pos_of_mul_pos_left (hN_eq ▸ hN)
      obtain ⟨γ, hγ, hβ_eq⟩ := exists_cyclotomic_decomp_step hp hM hint (hN_eq ▸ hmem)
      exact hred hM (hN_eq ▸ lt_mul_of_one_lt_left hM hp.one_lt)
        (isRootOfUnity_zeta (Nat.mul_pos hp.pos hM)) hγ hβ_eq fun hX2 => by
          rw [hβ_eq, normTrace_sum_mul_zeta_pow_of_dvd hp hM (dvd_mul_right p r)
              (fun i => (hγ i).right)]
          exact hstep_sq hp hM (dvd_mul_right p r) hγ (hβ_eq ▸ hnum) hX2
    · push Not at hsq
      have hsf : Squarefree N := Nat.squarefree_iff_prime_squarefree.mpr fun r hr hr2 =>
        hsq r hr (by simpa [sq] using hr2)
      obtain ⟨p, hp_mem, hp_max⟩ := exists_max_image N.primeFactors id (by
        obtain ⟨q, hq, hqd⟩ :=
          Nat.exists_prime_and_dvd (n := N) (fun h => h6 (by rw [h]; exact one_dvd 6))
        exact ⟨q, Nat.mem_primeFactors.mpr ⟨hq, hqd, hN.ne'⟩⟩)
      rcases Nat.mem_primeFactors.mp hp_mem with ⟨hp_pr, hp_dvd, _⟩
      have hp5 : 5 ≤ p := by
        by_contra hlt; apply h6; refine dvd_six_of_sf hsf fun q hqp hqN => ?_
        have : q ≠ 4 := fun h => absurd (h ▸ hqp) (by decide)
        have hle : q ≤ p := hp_max q (Nat.mem_primeFactors.mpr ⟨hqp, hqN, hN.ne'⟩); omega
      rcases hp_dvd with ⟨M, hN_eq⟩; have hM : 0 < M := Nat.pos_of_mul_pos_left (hN_eq ▸ hN)
      have hndvd : ¬ p ∣ M := fun ⟨r, hr⟩ => hsq p hp_pr ⟨r, by rw [hN_eq, hr]; ring⟩
      obtain ⟨γ₀, hγ₀, hβ_eq0⟩ := exists_cyclotomic_decomp_coprime hp_pr hM hndvd
        (isPrimitiveRoot_zeta hp_pr.pos) hint (hN_eq ▸ hmem)
      have : Nonempty (Fin p) := ⟨⟨0, hp_pr.pos⟩⟩
      obtain ⟨c, hcS, hcmax⟩ :=
        exists_max_image (univ.image γ₀) (freqFin γ₀) (univ_nonempty.image γ₀)
      rcases mem_image.mp hcS with ⟨i_c, _, rfl⟩
      have hmax : ∀ v, freqFin γ₀ v ≤ freqFin γ₀ (γ₀ i_c) := fun v => by
        by_cases hv : v ∈ univ.image γ₀; · exact hcmax v hv
        · rw [freqFin, filter_eq_empty_iff.mpr fun i _ h => hv (mem_image.mpr ⟨i, mem_univ i, h⟩)]
          simp
      let γ : Fin p → ℂ := fun i => γ₀ i - γ₀ i_c
      have hγ : ∀ i, IsIntegral ℤ (γ i) ∧ γ i ∈ CF M :=
        fun i => ⟨(hγ₀ i).left.sub (hγ₀ i_c).left, sub_mem (hγ₀ i).right (hγ₀ i_c).right⟩
      obtain ⟨hsum_eq, hcard_eq⟩ :=
        sum_sub_const_mul_pow_primitiveRoot hp_pr (isPrimitiveRoot_zeta hp_pr.pos) γ₀ (γ₀ i_c)
      have hβ_eq : β = ∑ i : Fin p, γ i * zeta p ^ (i : ℕ) := hβ_eq0.trans hsum_eq.symm
      exact hred hM (hN_eq ▸ lt_mul_of_one_lt_left hM hp_pr.one_lt)
        (isRootOfUnity_zeta hp_pr.pos) hγ hβ_eq fun hX2 => by
          rw [hβ_eq]; exact hstep_cop hp_pr hp5 hM hndvd
            (hsf.squarefree_of_dvd (hN_eq ▸ dvd_mul_left M p))
            (fun q hqp hqM => hp_max q (Nat.mem_primeFactors.mpr
              ⟨hqp, dvd_trans hqM (hN_eq ▸ dvd_mul_left M p), hN.ne'⟩))
            hγ₀ hγ hmax hcard_eq hsum_eq (card_pos.mpr ⟨i_c, by simp⟩) (hβ_eq ▸ hnum) hX2

private lemma card_le_sum_normTrace {p : ℕ} {γ : Fin p → ℂ} (hγ : ∀ i, IsIntegral ℤ (γ i)) :
    ((nzFin γ).card : ℝ) ≤ ∑ i ∈ nzFin γ, normTrace (γ i) :=
  (by simp : ((nzFin γ).card : ℝ) = ∑ _i ∈ nzFin γ, (1 : ℝ)).trans_le <|
    sum_le_sum fun i hi => one_le_normTrace_of_ne_zero (hγ i) (mem_filter.mp hi).right

private lemma two_nz_sum_normTrace_ge {p M : ℕ} (hM : 0 < M) {γ : Fin p → ℂ} {ζ : ℂ}
    (hζ : IsRootOfUnity ζ) (hγ : ∀ i : Fin p, IsIntegral ℤ (γ i) ∧ γ i ∈ CF M)
    (hnum : 3 ≤ numRoots (∑ i : Fin p, γ i * ζ ^ (i : ℕ))) (h2 : (nzFin γ).card = 2)
    {B : ℝ} (hB : ∀ i : Fin p, 2 ≤ numRoots (γ i) → B ≤ normTrace (γ i)) :
    1 + B ≤ ∑ i ∈ nzFin γ, normTrace (γ i) := by
  obtain ⟨i₁, i₂, hne12, hpair⟩ := card_eq_two.mp h2
  have htwo : ∑ i : Fin p, γ i * ζ ^ (i : ℕ) = ζ ^ i₁.val * γ i₁ + ζ ^ i₂.val * γ i₂ := by
    rw [← sum_subset (subset_univ (nzFin γ)) (fun j _ hj => by
        simp only [nzFin, mem_filter, mem_univ, true_and, not_not] at hj; rw [hj, zero_mul]),
      hpair, sum_pair hne12, mul_comm (γ i₁), mul_comm (γ i₂)]
  have hle : numRoots (∑ i : Fin p, γ i * ζ ^ (i : ℕ)) ≤ numRoots (γ i₁) + numRoots (γ i₂) := by
    rw [htwo]
    have h := numRoots_add_le ((IsCyclotomicInt.of_isRootOfUnity (hζ.pow i₁.val)).mul
      (isCyclotomicInt_of_mem_cyclotomicField hM (hγ i₁)))
          ((IsCyclotomicInt.of_isRootOfUnity (hζ.pow i₂.val)).mul
      (isCyclotomicInt_of_mem_cyclotomicField hM (hγ i₂)))
    rwa [numRoots_mul_rootOfUnity (isCyclotomicInt_of_mem_cyclotomicField hM (hγ i₁))
        (hζ.pow i₁.val),
      numRoots_mul_rootOfUnity (isCyclotomicInt_of_mem_cyclotomicField hM (hγ i₂)) (hζ.pow i₂.val)]
          at h
  have hnt1 := one_le_normTrace_of_ne_zero (hγ i₁).left
    (mem_filter.mp (show i₁ ∈ nzFin γ by rw [hpair]; simp)).right
  have hnt2 := one_le_normTrace_of_ne_zero (hγ i₂).left
    (mem_filter.mp (show i₂ ∈ nzFin γ by rw [hpair]; simp)).right
  rw [hpair, sum_pair hne12]
  by_cases h1 : 2 ≤ numRoots (γ i₁) <;> [linarith [hB i₁ h1]; linarith [hB i₂ (by omega)]]

private lemma cassels_eq_one_le {p M : ℕ} (hp : p.Prime) (hM : 0 < M) (hndvd : ¬ p ∣ M)
    {γ : Fin p → ℂ} (hγ : ∀ i, IsIntegral ℤ (γ i) ∧ γ i ∈ CF M) :
    ((p - (nzFin γ).card : ℕ) : ℝ) * (∑ i ∈ nzFin γ, normTrace (γ i)) ≤
      ((p - 1 : ℕ) : ℝ) * normTrace (∑ i : Fin p, γ i * zeta p ^ (i : ℕ)) := by
  have h := cassels_eq_one hp hM hndvd (isPrimitiveRoot_zeta hp.pos) hγ; dsimp only at h
  have hrem : (0 : ℝ) ≤ ∑ i ∈ nzFin γ, ∑ j ∈ (nzFin γ).filter (i < ·), normTrace (γ i - γ j) :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => normTrace_nonneg _
  simp only [nzFin] at hrem ⊢; linarith

private lemma normTrace_ge_half_p_of_max_freq_one {p M : ℕ} (hp : p.Prime) (hM : 0 < M)
    (hndvd : ¬ p ∣ M) {γ₀ : Fin p → ℂ} {i_c : Fin p}
    (hγ₀ : ∀ i : Fin p, IsIntegral ℤ (γ₀ i) ∧ γ₀ i ∈ CF M) (hmax1 : ∀ v, freqFin γ₀ v ≤ 1) :
    (p : ℝ) / 2 ≤ normTrace (∑ i : Fin p, (γ₀ i - γ₀ i_c) * zeta p ^ (i : ℕ)) := by
  let γ : Fin p → ℂ := fun i => γ₀ i - γ₀ i_c
  have hinj : Function.Injective γ := fun i j heq => by
    by_contra hne
    have : 2 ≤ freqFin γ₀ (γ₀ i) := (card_pair hne).symm.trans_le (card_le_card fun r hr => by
      simp only [mem_insert, mem_singleton] at hr
      rcases hr with rfl | rfl <;> simp [sub_left_inj.mp heq])
    linarith [hmax1 (γ₀ i)]
  have hsym := cassels_eq_one_symm hp hM hndvd (isPrimitiveRoot_zeta hp.pos)
    (fun i => sub_mem (hγ₀ i).right (hγ₀ i_c).right)
  have hge : (p : ℝ) * ((p - 1 : ℕ) : ℝ) ≤ ∑ i : Fin p, ∑ j : Fin p, normTrace (γ i - γ j) :=
    (by simp : (p : ℝ) * ((p - 1 : ℕ) : ℝ) = ∑ _i : Fin p, ((p - 1 : ℕ) : ℝ)).trans_le <|
      sum_le_sum fun i _ => ((by simp [card_erase_of_mem (mem_univ i)] : ((p - 1 : ℕ) : ℝ) =
          ∑ _j ∈ univ.erase i, (1 : ℝ)).trans_le (sum_le_sum fun j hj => one_le_normTrace_of_ne_zero
          (((hγ₀ i).left.sub (hγ₀ i_c).left).sub ((hγ₀ j).left.sub (hγ₀ i_c).left))
          (sub_ne_zero.mpr fun he => (mem_erase.mp hj).left (hinj he).symm))).trans
        (sum_le_univ_sum_of_nonneg fun _ => normTrace_nonneg _)
  have : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hp.one_lt); nlinarith

/-- **Cassels' Lemma 2** (Lemma 5.1.3 of the paper). A cyclotomic integer `α` with
`2 ≤ numRoots α`, that is, one which is neither zero nor a root of unity, has
`3 / 2 ≤ normTrace α`. -/
theorem three_halves_le_normTrace_of_two_le_numRoots {α : ℂ} (hα : IsCyclotomicInt α)
    (hnum : 2 ≤ numRoots α) :
    3 / 2 ≤ normTrace α := by
  refine cassels_strong_ind 2 (le_refl 2) (3 / 2) (by norm_num) ?_ ?_ hα hnum
  · intro p M _ _ _ γ hγ _ hX2
    have := (card_le_sum_normTrace fun i => (hγ i).left).trans
      (sum_le_univ_sum_of_nonneg fun _ => normTrace_nonneg _)
    have : (2 : ℝ) ≤ ((nzFin γ).card : ℝ) := Nat.ofNat_le_cast.mpr hX2; linarith
  · intro p M hp hp5 hM hndvd _ _ γ₀ i_c γ hγ₀ hγ hcmax hcard_eq _ hY_pos _ hX2
    by_cases hX_max : (nzFin γ).card = p - 1
    · have hY1 : freqFin γ₀ (γ₀ i_c) = 1 := by omega
      have := normTrace_ge_half_p_of_max_freq_one hp hM hndvd (i_c := i_c) hγ₀
        (fun v => hY1 ▸ hcmax v)
      have : (5 : ℝ) ≤ (p : ℝ) := Nat.ofNat_le_cast.mpr hp5; linarith
    · have h1 := (mul_le_mul_of_nonneg_left (card_le_sum_normTrace fun i => (hγ i).left)
        (Nat.cast_nonneg (p - (nzFin γ).card))).trans (cassels_eq_one_le hp hM hndvd hγ)
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one] at h1
      have : (2 : ℝ) ≤ ((nzFin γ).card : ℝ) := Nat.ofNat_le_cast.mpr hX2
      have : (5 : ℝ) ≤ (p : ℝ) := Nat.ofNat_le_cast.mpr hp5
      have : ((nzFin γ).card : ℝ) + 2 ≤ (p : ℝ) := by exact_mod_cast (by omega : _ + 2 ≤ p)
      nlinarith

/-- **Cassels' Lemma 3** (Lemma 5.1.4 of the paper). A cyclotomic integer `α` with
`3 ≤ numRoots α` has `2 ≤ normTrace α`. -/
theorem two_le_normTrace_of_three_le_numRoots {α : ℂ} (hα : IsCyclotomicInt α)
    (hnum : 3 ≤ numRoots α) :
    2 ≤ normTrace α := by
  refine cassels_strong_ind 3 (by norm_num) 2 (by norm_num) ?_ ?_ hα hnum
  · intro p M hp hM _ γ hγ hnum hX2
    by_cases h2 : (nzFin γ).card = 2
    · linarith [(two_nz_sum_normTrace_ge hM (isRootOfUnity_zeta (Nat.mul_pos hp.pos hM)) hγ hnum h2
          (B := 3 / 2) fun i hi => three_halves_le_normTrace_of_two_le_numRoots
              (isCyclotomicInt_of_mem_cyclotomicField hM (hγ i)) hi).trans
        (sum_le_univ_sum_of_nonneg fun _ => normTrace_nonneg _)]
    · have := (card_le_sum_normTrace fun i => (hγ i).left).trans
        (sum_le_univ_sum_of_nonneg fun _ => normTrace_nonneg _)
      have : (3 : ℝ) ≤ ((nzFin γ).card : ℝ) := Nat.ofNat_le_cast.mpr (by omega); linarith
  · intro p M hp hp5 hM hndvd hM_sf hpmax γ₀ i_c γ hγ₀ hγ hcmax hcard_eq hsum_eq hY_pos hnum hX2
    by_contra hlt2; push Not at hlt2; have hle1 := cassels_eq_one_le hp hM hndvd hγ
    by_cases hp7 : 7 ≤ p
    · obtain ⟨c₁, _, _, hfreq₁⟩ := exists_majority_coeff_of_normTrace_lt hp (by omega) hM hndvd
        (isPrimitiveRoot_zeta hp.pos) hγ₀ (by
          rw [← hsum_eq]; have : (7 : ℝ) ≤ (p : ℝ) := Nat.ofNat_le_cast.mpr hp7; linarith)
      have hY_ge : (p + 1) / 2 ≤ freqFin γ₀ (γ₀ i_c) := hfreq₁.trans (hcmax c₁)
      have hp7R : (7 : ℝ) ≤ (p : ℝ) := Nat.ofNat_le_cast.mpr hp7
      rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_sub (by omega : (nzFin γ).card ≤ p),
        Nat.cast_one] at hle1
      by_cases h2 : (nzFin γ).card = 2
      · have hsum_ge := two_nz_sum_normTrace_ge hM (isRootOfUnity_zeta hp.pos) hγ hnum h2
          (B := 3 / 2) fun i hi => three_halves_le_normTrace_of_two_le_numRoots
              (isCyclotomicInt_of_mem_cyclotomicField hM (hγ i)) hi
        rw [h2] at hle1; norm_num at hle1; nlinarith
      · have h3R : (3 : ℝ) ≤ ((nzFin γ).card : ℝ) := Nat.ofNat_le_cast.mpr (by omega)
        have hhiR : ((nzFin γ).card : ℝ) + 3 ≤ (p : ℝ) := by exact_mod_cast (by omega : _ + 3 ≤ p)
        have := mul_le_mul_of_nonneg_left (card_le_sum_normTrace fun i => (hγ i).left)
          (show (0 : ℝ) ≤ (p : ℝ) - ((nzFin γ).card : ℝ) by linarith); nlinarith
    · have hp_eq5 : p = 5 := by have : p ≠ 6 := fun h => absurd (h ▸ hp) (by decide); omega
      subst hp_eq5
      have hM_dvd6 : M ∣ 6 := dvd_six_of_sf hM_sf fun q hqp hqM => by
        have : q ≠ 4 := fun h => absurd (h ▸ hqp) (by decide)
        have := hpmax q hqp hqM; have : q ≠ 5 := fun h => hndvd (h ▸ hqM); omega
      rcases (by omega : (nzFin γ).card = 2 ∨ (nzFin γ).card = 3 ∨ (nzFin γ).card = 4)
        with h2 | h3 | h4
      · have hsum_ge := two_nz_sum_normTrace_ge hM (isRootOfUnity_zeta hp.pos) hγ hnum h2 (B := 3)
          fun i hi => normTrace_ge_three_of_mem_cyclotomic_six (hγ i).left
            (cyclotomicIntermediateField_le_of_dvd (by norm_num) hM_dvd6 (hγ i).right) hi
        rw [h2] at hle1; norm_num at hle1; linarith
      · have heq2 := cassels_eq_two hp hM hndvd (isPrimitiveRoot_zeta hp.pos) hγ; dsimp only at heq2
        have hsum_ge : 3 ≤ ∑ i ∈ nzFin γ, normTrace (γ i) := by
          have h := card_le_sum_normTrace fun i => (hγ i).left; rw [h3] at h; norm_num at h; exact h
        let f : ℂ → ℕ := fun v => ((nzFin γ).filter (fun i => γ i = v)).card
        have hf_sum : ∑ v ∈ (nzFin γ).image γ, f v = 3 := h3 ▸
          (card_eq_sum_card_fiberwise (f := γ) (s := nzFin γ) (t := (nzFin γ).image γ)
            fun i hi => mem_image_of_mem γ hi).symm
        have hf_bnd : ∀ v ∈ (nzFin γ).image γ, 1 ≤ f v ∧ f v ≤ 2 := fun v hv => by
          rcases mem_image.mp hv with ⟨i, hi, rfl⟩
          exact ⟨card_pos.mpr ⟨i, mem_filter.mpr ⟨hi, rfl⟩⟩, (card_le_card fun j hj => by
            simp only [nzFin, mem_filter, mem_univ, true_and, γ] at hj ⊢
            exact eq_add_of_sub_eq hj.right).trans ((hcmax _).trans (by omega))⟩
        have hfib_sqR : ∑ v ∈ (nzFin γ).image γ, (f v : ℝ) ^ 2 ≤ 5 := by
          have hle := sum_le_sum fun v hv => (hf_bnd v hv).right; rw [hf_sum, sum_const] at hle
          have hid : ∑ v ∈ (nzFin γ).image γ, (f v ^ 2 + 2) = ∑ v ∈ (nzFin γ).image γ, 3 * f v :=
            sum_congr rfl fun v hv => by rcases hf_bnd v hv with ⟨_, _⟩; interval_cases f v <;> rfl
          rw [sum_add_distrib, sum_const, ← mul_sum, hf_sum] at hid
          exact_mod_cast (by simp only [smul_eq_mul] at hle hid; omega :
            ∑ v ∈ (nzFin γ).image γ, f v ^ 2 ≤ 5)
        simp only [nzFin, f] at h3 hsum_ge hfib_sqR; rw [h3] at heq2; norm_num at heq2; linarith
      · have hY1 : freqFin γ₀ (γ₀ i_c) = 1 := by omega
        have hge := normTrace_ge_half_p_of_max_freq_one hp hM hndvd (i_c := i_c) hγ₀
          (fun v => hY1 ▸ hcmax v); norm_num at hge; linarith

/-! ### The normalized trace of `1 + ζ_n` -/

/-- For `n ≥ 1`, `normTrace (1 + ζ_n) = 2 * (1 + μ n / φ n)`, where `μ` is the Möbius function and
`φ` is Euler's totient function. -/
theorem normTrace_one_add_zeta {n : ℕ} (hn : 0 < n) :
    normTrace (1 + zeta n) = 2 * (1 + (μ n : ℝ) / (n.totient : ℝ)) := by
  have : NeZero n := ⟨hn.ne'⟩
  have hmem : 1 + zeta n ∈ CF n := add_mem (one_mem _) zeta_mem_cyclotomicIntermediateField
  rw [normTrace_eq_avg_cyclotomic hmem, ZMod.card_units_eq_totient]
  have hram : ∑ u : (ZMod n)ˣ, zeta n ^ (u : ZMod n).val = (μ n : ℂ) := by
    by_cases hn1 : n = 1
    · subst hn1; simp [show zeta 1 = 1 by simpa using zeta_pow_self 1]
    rw [← PaperLib.Complex.ramanujanExpSum_one_right n, PaperLib.Complex.ramanujanExpSum_def]
    refine sum_bij (fun (u : (ZMod n)ˣ) _ => (u : ZMod n).val)
      (fun u _ => mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_ne_zero fun h0 => hn1 (by
        have hcop := ZMod.val_coe_unit_coprime u; rwa [h0, Nat.coprime_zero_left] at hcop),
        (ZMod.val_lt _).le⟩, ZMod.val_coe_unit_coprime u⟩)
      (fun _ _ _ _ h => Units.ext (ZMod.val_injective n h)) (fun a ha => by
        rcases mem_filter.mp ha with ⟨haI, hcop⟩
        refine ⟨ZMod.unitOfCoprime a hcop, mem_univ _, ?_⟩; simp only [ZMod.coe_unitOfCoprime]
        exact ZMod.val_natCast_of_lt (lt_of_le_of_ne (mem_Icc.mp haI).right fun he =>
          hn1 (by subst he; exact (Nat.coprime_self a).mp hcop)))
      (fun u _ => by rw [zeta_def_of_ne_zero hn.ne', mul_one])
  have hsum_sq : ∑ u : (ZMod n)ˣ, ‖cHom n u (1 + zeta n)‖ ^ 2 =
      2 * (n.totient : ℝ) + 2 * (μ n : ℝ) := by
    apply ofReal_injective; simp only [ofReal_sum, ofReal_add, ofReal_mul, ofReal_ofNat,
      ofReal_natCast, ofReal_intCast]
    rw [sum_congr rfl fun u _ => show ((‖cHom n u (1 + zeta n)‖ ^ 2 : ℝ) : ℂ) =
        2 + zeta n ^ (u : ZMod n).val + star (zeta n ^ (u : ZMod n).val) by
      rw [map_add, map_one, cyclotomicRingHom_apply_of_pow_eq_one u (zeta_pow_self n)]
      have hw : zeta n ^ (u : ZMod n).val * star (zeta n ^ (u : ZMod n).val) = 1 := by
        rw [← norm_sq_coe_eq_mul_star, norm_pow, norm_zeta, one_pow]; norm_num
      rw [norm_sq_coe_eq_mul_star, star_add, star_one]; linear_combination hw]
    simp_rw [sum_add_distrib, sum_const, card_univ, ZMod.card_units_eq_totient,
      nsmul_eq_mul, ← star_sum, hram]; rw [Complex.star_def, map_intCast]; ring
  have : (n.totient : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hn).ne'
  rw [hsum_sq]; field_simp

/-! ### Rationality of the normalized trace (Remark 2.0.3) -/

/-- For a cyclotomic integer `β` with `d` Galois conjugates, `d * normTrace β` is an integer. -/
theorem normTrace_mul_deg_mem_int {β : ℂ} (hβ : IsCyclotomicInt β) :
    ∃ m : ℤ, ((conjFinset β).card : ℝ) * normTrace β = (m : ℝ) := by
  rcases hβ.exists_mem_cyclotomic with ⟨n, hn, hmem⟩; have : NeZero n := ⟨hn.ne'⟩
  rw [normTrace_of_isAlgebraic hβ.isAlgebraic,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (conjFinset_nonempty hβ.isAlgebraic).card_pos.ne')]
  let K := CF n
  have hconj_mem : ∀ z ∈ conjFinset β, z ∈ K := fun z hz =>
    let ⟨u, _, hu⟩ := mem_image.mp (image_cyclotomicRingHom_eq_conjFinset hmem ▸ hz)
    hu ▸ cyclotomicRingHom_mem u hmem
  have hconj_int : ∀ z ∈ conjFinset β, IsIntegral ℤ z := fun z hz => ⟨minpoly ℤ β,
    minpoly.monic hβ.isIntegral, by
    have hrootQ : aeval z (minpoly ℚ β) = 0 := by
      rw [(isGaloisConjugate_iff.mp ((isGaloisConjugate_iff_mem_rootSet hβ.isAlgebraic).mpr
        ((mem_conjFinset_iff hβ.isAlgebraic).mp hz))).right]; exact minpoly.aeval ℚ z
    rwa [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hβ.isIntegral, aeval_def, eval₂_map,
      RingHom.ext_int ((algebraMap ℚ ℂ).comp (algebraMap ℤ ℚ)) (algebraMap ℤ ℂ)] at hrootQ⟩
  let S : ℂ := ∑ z ∈ conjFinset β, z * star z
  have hS_mem : S ∈ K := sum_mem fun z hz =>
    mul_mem (hconj_mem z hz) (star_mem_cyclotomicIntermediateField (hconj_mem z hz))
  have hS_int : IsIntegral ℤ S := IsIntegral.sum _ fun z hz => (hconj_int z hz).mul
    (IsCyclotomicInt.star_conj
        (isCyclotomicInt_of_mem_cyclotomicField hn ⟨hconj_int z hz, hconj_mem z hz⟩)).isIntegral
  have : FiniteDimensional ℚ K := IsCyclotomicExtension.finiteDimensional {n} ℚ K
  have : IsGalois ℚ K := IsCyclotomicExtension.isGalois {n} ℚ K
  have hS_bot : (⟨S, hS_mem⟩ : K) ∈ (⊥ : IntermediateField ℚ K) := by
    rw [← IsGalois.fixedField_top (F := ℚ) (E := K)]; rintro ⟨σ, _⟩
    let u := cyclotomicGalEquivUnitsZMod n σ; apply Subtype.ext; change (σ ⟨S, hS_mem⟩ : ℂ) = S
    rw [show (σ ⟨S, hS_mem⟩ : ℂ) = ∑ z ∈ conjFinset β, cHom n u (z * star z) by
      rw [← map_sum, ← show S = ∑ z ∈ conjFinset β, z * star z from rfl, cyclotomicRingHom_apply,
        cyclotomicRingEquiv_coe n u ⟨S, hS_mem⟩, cyclotomicSubfieldAut_cyclotomicGalEquivUnitsZMod]]
    refine sum_bij (fun z _ => cHom n u z) (fun z hz => by
        rcases mem_image.mp (image_cyclotomicRingHom_eq_conjFinset hmem ▸ hz) with ⟨v, -, rfl⟩
        exact image_cyclotomicRingHom_eq_conjFinset hmem ▸ mem_image.mpr
          ⟨u * v, mem_univ _, cyclotomicRingHom_mul_apply u v hmem⟩)
      (fun _ _ _ _ heq => (cHom n u).injective heq) (fun w hw => by
        rcases mem_image.mp (image_cyclotomicRingHom_eq_conjFinset hmem ▸ hw) with ⟨v, -, rfl⟩
        exact ⟨cHom n (u⁻¹ * v) β, image_cyclotomicRingHom_eq_conjFinset hmem ▸
          mem_image_of_mem _ (mem_univ _), by
            rw [← cyclotomicRingHom_mul_apply u _ hmem, ← mul_assoc, mul_inv_cancel, one_mul]⟩)
      (fun z hz => by rw [map_mul, cyclotomicRingHom_comm_star u (hconj_mem z hz)])
  rcases IntermediateField.mem_bot.mp hS_bot with ⟨q, hq⟩
  have hSq : S = (q : ℂ) := by simpa using (congr_arg Subtype.val hq).symm
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp (show IsIntegral ℤ q from by
    rcases hS_int with ⟨P, hPm, hP0⟩; refine ⟨P, hPm, (algebraMap ℚ ℂ).injective ?_⟩
    rw [map_zero, ← aeval_def]
    exact (map_aeval_intPoly (algebraMap ℚ ℂ) q P).trans (by simpa [aeval_def, hSq] using hP0))
  exact ⟨m, ofReal_injective (by
    simp only [ofReal_sum, norm_sq_coe_eq_mul_star, ofReal_intCast]; simpa [S, ← hm] using hSq)⟩

/-- **Remark 2.0.3**, for cyclotomic integers: `normTrace β` is a rational number. -/
theorem normTrace_mem_rat {β : ℂ} (hβ : IsCyclotomicInt β) : ∃ q : ℚ, normTrace β = (q : ℝ) := by
  obtain ⟨m, hm⟩ := normTrace_mul_deg_mem_int hβ
  refine ⟨(m : ℚ) / ((conjFinset β).card : ℚ), by push_cast; rw [eq_div_iff
    (Nat.cast_ne_zero.mpr (conjFinset_nonempty hβ.isAlgebraic).card_pos.ne'), mul_comm]; exact hm⟩

end Papers.arxiv_1004_0665
