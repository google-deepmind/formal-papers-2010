module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gelio Alves, Yi-Kuo Yu, "Combining
   independent, arbitrarily weighted P-values: a new solution to an old problem using a novel
   expansion with controllable accuracy", arXiv:1011.6627, https://arxiv.org/abs/1011.6627.
   Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1011_6627.ClusterMoments
public import Mathlib.Algebra.Order.Antidiag.Pi
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Algebra.Order.Antidiag.Nat
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Sym.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fourier-Pole Generating Identities and Complete Homogeneous Symmetric Coefficients

This module formalizes the complex Fourier-pole exponential generating identities in terms of the
within-cluster deviation moments `Y_{k;g}` (Eqs. (27), (29), (30)) and the complete homogeneous
symmetric expansion coefficients `clusterSymCoeff` together with their generating series (over both
`ℝ` and `ℂ`), binomial magnitude bounds, Newton–Girard recurrence, and zero-mean moment identities
through fourth order.

## Main declarations

* `summable_clusterMomentY_div_pow`, `prod_inv_add_I_mul_eq_exp_tsum_clusterMomentY`,
  `summable_clusterMomentY_div_pow_ofReal`, `prod_inv_add_I_mul_eq_exp_tsum_clusterMomentY_ofReal`,
  `summable_multi_cluster_clusterMomentY`, `prod_prod_inv_add_I_mul_eq_exp_tsum_clusterMomentY`,
  `tsum_multi_cluster_clusterMomentY_eq_tsum_add_two`,
  `prod_prod_inv_add_I_mul_eq_exp_tsum_add_two`: single-cluster and multi-cluster complex
  Fourier-pole generating identities and zero-mean `g ≥ 2` reduction.
* `clusterSymCoeff`, `clusterSymCoeff_def`, `clusterSymCoeff_zero`,
  `clusterSymCoeff_eq_zero_of_forall_zero`: degree-`d` complete homogeneous symmetric polynomials
  in negated cluster deviations `-η j`.
* `hasSum_clusterSymCoeff_mul_pow`, `hasSum_clusterSymCoeff_mul_pow_complex`,
  `hasSum_choose_mul_pow_of_lt_one`, `abs_clusterSymCoeff_le`, `mul_clusterSymCoeff_eq_sum_Icc`,
  `clusterSymCoeff_one_of_sum_eq_zero`, `clusterSymCoeff_two_of_sum_eq_zero`,
  `clusterSymCoeff_three_of_sum_eq_zero`, `clusterSymCoeff_four_of_sum_eq_zero`: rational
  generating series, binomial magnitude bounds, Newton–Girard recurrence, and zero-mean closed
  forms through fourth order.

## Source correspondence

Anchored to `Stat_corr_arXiv.tex` (`arXiv:1011.6627v1`), Section 5,
lines 509–573:

* Eq. (27): `prod_inv_add_I_mul_eq_exp_tsum_clusterMomentY`.
* Eqs. (29) and (30): `prod_prod_inv_add_I_mul_eq_exp_tsum_clusterMomentY` and
  `prod_prod_inv_add_I_mul_eq_exp_tsum_add_two`.
* Symmetric-polynomial expansion coefficients for Eq. (32): `clusterSymCoeff`,
  `hasSum_clusterSymCoeff_mul_pow`, `hasSum_clusterSymCoeff_mul_pow_complex`,
  `abs_clusterSymCoeff_le`, `mul_clusterSymCoeff_eq_sum_Icc`, and
  `clusterSymCoeff_{one,two,three,four}_of_sum_eq_zero`.
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology

namespace Papers.arxiv_1011_6627

/-! ### 1. Complex Fourier-pole generating identities -/

section FourierPoleGenerating

private lemma hasSum_single_pole {q : ℂ} {r ηj : ℝ}
    (hq : q + Complex.I * r ≠ 0) (hηj : ‖(ηj : ℂ)‖ < ‖q + Complex.I * r‖) :
    HasSum (fun g : ℕ ↦
        (if g = 0 then (0 : ℂ)
         else (((-ηj) ^ g / (g : ℝ) : ℝ) : ℂ) * Complex.I ^ g / (q + Complex.I * r) ^ g))
      (-Complex.log (1 - (-Complex.I * ηj) / (q + Complex.I * r))) := by
  let w : ℂ := q + Complex.I * r
  let z : ℂ := (-Complex.I * ηj) / w
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hq
  have hz : ‖z‖ < 1 := by
    simp only [z, norm_div, norm_mul, norm_neg, Complex.norm_I, one_mul]
    exact (div_lt_one hw_pos).mpr hηj
  refine (Complex.hasSum_taylorSeries_neg_log hz).congr_fun fun g ↦ ?_
  rcases eq_or_ne g 0 with rfl | hg
  · simp
  · simp only [hg, ↓reduceIte, z, w, div_pow]
    have hpow : (-Complex.I * (ηj : ℂ)) ^ g = (((-ηj) ^ g : ℝ) : ℂ) * Complex.I ^ g := by
      rw [show -Complex.I * (ηj : ℂ) = ((-ηj : ℝ) : ℂ) * Complex.I by push_cast; ring, mul_pow]
      push_cast
      rfl
    rw [hpow]
    push_cast
    ring

private lemma hasSum_clusterMomentY_div_pow {n : ℕ} {q : ℂ} {r : ℝ} {η : Fin n → ℝ}
    (hq : q + Complex.I * r ≠ 0) (hη : ∀ j, ‖(η j : ℂ)‖ < ‖q + Complex.I * r‖) :
    HasSum (fun g : ℕ ↦ (clusterMomentY η g : ℂ) * Complex.I ^ g / (q + Complex.I * r) ^ g)
      (∑ j : Fin n, -Complex.log (1 - (-Complex.I * η j) / (q + Complex.I * r))) := by
  have hsum := hasSum_sum (s := (Finset.univ : Finset (Fin n)))
    fun j _ ↦ hasSum_single_pole hq (hη j)
  refine hsum.congr_fun fun g ↦ ?_
  rcases eq_or_ne g 0 with rfl | hg
  · simp
  · rw [clusterMomentY_of_pos η (Nat.pos_of_ne_zero hg)]
    push_cast
    simp only [Finset.sum_mul, div_eq_mul_inv, hg, ↓reduceIte]

/-- Summability of the single-cluster Fourier-pole moment series
`∑' g, Y_{k;g} * I ^ g / (q + I * r) ^ g` whenever every deviation satisfies
`‖(η j : ℂ)‖ < ‖q + I * r‖`. -/
theorem summable_clusterMomentY_div_pow {n : ℕ} {q : ℂ} {r : ℝ} {η : Fin n → ℝ}
    (hq : q + Complex.I * r ≠ 0) (hη : ∀ j, ‖(η j : ℂ)‖ < ‖q + Complex.I * r‖) :
    Summable (fun g : ℕ ↦ (clusterMomentY η g : ℂ) * Complex.I ^ g / (q + Complex.I * r) ^ g) :=
  (hasSum_clusterMomentY_div_pow hq hη).summable

/-- Single-cluster complex Fourier-pole generating identity:
`∏ j, (q + I * (r + η j))⁻¹ = (q + I * r)⁻¹ ^ n * exp (∑' g, Y_{k;g} * I ^ g / (q + I * r) ^ g)`. -/
theorem prod_inv_add_I_mul_eq_exp_tsum_clusterMomentY {n : ℕ} {q : ℂ} {r : ℝ} {η : Fin n → ℝ}
    (hq : q + Complex.I * r ≠ 0) (hη : ∀ j, ‖(η j : ℂ)‖ < ‖q + Complex.I * r‖) :
    (∏ j : Fin n, (1 / (q + Complex.I * ((r : ℂ) + η j)))) =
      (1 / (q + Complex.I * r) ^ n) *
        Complex.exp (∑' g : ℕ,
          (clusterMomentY η g : ℂ) * Complex.I ^ g / (q + Complex.I * r) ^ g) := by
  let w : ℂ := q + Complex.I * r
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hq
  rw [(hasSum_clusterMomentY_div_pow hq hη).tsum_eq, Complex.exp_sum]
  have hpow : (1 / w ^ n) = ∏ _j : Fin n, (1 / w) := by
    simp [one_div]
  change (∏ j : Fin n, (1 / (q + Complex.I * ((r : ℂ) + η j)))) =
    (1 / w ^ n) * ∏ j : Fin n, Complex.exp (-Complex.log (1 - (-Complex.I * η j) / w))
  rw [hpow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  let z : ℂ := (-Complex.I * η j) / w
  have hz : ‖z‖ < 1 := by
    simp only [z, norm_div, norm_mul, norm_neg, Complex.norm_I, one_mul]
    exact (div_lt_one hw_pos).mpr (hη j)
  have h1z : 1 - z ≠ 0 := by
    intro h0
    have h1 : z = 1 := (sub_eq_zero.mp h0).symm
    rw [h1, norm_one] at hz
    exact lt_irrefl _ hz
  change 1 / (q + Complex.I * ((r : ℂ) + η j)) = (1 / w) * Complex.exp (-Complex.log (1 - z))
  rw [Complex.exp_neg, Complex.exp_log h1z]
  have hden : q + Complex.I * ((r : ℂ) + η j) = w * (1 - z) := by
    simp only [w, z]
    field_simp [hq]
    ring
  rw [hden, one_div, one_div, mul_inv]

private lemma norm_ofReal_lt_norm_add_I_mul {q r d : ℝ} (hr : 0 < r) (hd : |d| < r) :
    ‖(d : ℂ)‖ < ‖(q : ℂ) + Complex.I * r‖ := by
  rw [Complex.norm_real, Real.norm_eq_abs]
  have him : ((q : ℂ) + Complex.I * r).im = r := by simp
  have hle : r ≤ ‖(q : ℂ) + Complex.I * r‖ := by
    have := Complex.abs_im_le_norm ((q : ℂ) + Complex.I * r)
    rwa [him, abs_of_pos hr] at this
  exact hd.trans_le hle

private lemma add_I_mul_ne_zero_of_pos {q r : ℝ} (hr : 0 < r) :
    (q : ℂ) + Complex.I * r ≠ 0 := by
  intro h
  have him : ((q : ℂ) + Complex.I * r).im = r := by simp
  rw [h, Complex.zero_im] at him
  exact hr.ne' him.symm

/-- Real-frequency summability specialization: when `q ∈ ℝ`, `r > 0`, and `|η j| < r` for every
`j`, the single-cluster Fourier-pole series is summable. -/
theorem summable_clusterMomentY_div_pow_ofReal {n : ℕ} (q : ℝ) {r : ℝ} {η : Fin n → ℝ}
    (hr : 0 < r) (hη : ∀ j, |η j| < r) :
    Summable (fun g : ℕ ↦
      (clusterMomentY η g : ℂ) * Complex.I ^ g / ((q : ℂ) + Complex.I * r) ^ g) :=
  summable_clusterMomentY_div_pow (add_I_mul_ne_zero_of_pos hr)
    fun j ↦ norm_ofReal_lt_norm_add_I_mul hr (hη j)

/-- Real-frequency single-cluster Fourier-pole identity for `q ∈ ℝ`, `r > 0`, and `|η j| < r`. -/
theorem prod_inv_add_I_mul_eq_exp_tsum_clusterMomentY_ofReal {n : ℕ} (q : ℝ) {r : ℝ}
    {η : Fin n → ℝ} (hr : 0 < r) (hη : ∀ j, |η j| < r) :
    (∏ j : Fin n, (1 / ((q : ℂ) + Complex.I * ((r : ℂ) + η j)))) =
      (1 / ((q : ℂ) + Complex.I * r) ^ n) *
        Complex.exp (∑' g : ℕ,
          (clusterMomentY η g : ℂ) * Complex.I ^ g / ((q : ℂ) + Complex.I * r) ^ g) :=
  prod_inv_add_I_mul_eq_exp_tsum_clusterMomentY (add_I_mul_ne_zero_of_pos hr)
    fun j ↦ norm_ofReal_lt_norm_add_I_mul hr (hη j)

/-- Summability of the multi-cluster Fourier-pole moment series across a finite index type `κ` of
clusters. -/
theorem summable_multi_cluster_clusterMomentY {κ : Type*} [Fintype κ] {n : κ → ℕ} {q : ℂ}
    {r : κ → ℝ} {η : ∀ k, Fin (n k) → ℝ}
    (hq : ∀ k, q + Complex.I * r k ≠ 0)
    (hη : ∀ k j, ‖(η k j : ℂ)‖ < ‖q + Complex.I * r k‖) :
    Summable (fun g : ℕ ↦
      Complex.I ^ g * ∑ k : κ, (clusterMomentY (η k) g : ℂ) / (q + Complex.I * r k) ^ g) := by
  have hsum := summable_sum (s := (Finset.univ : Finset κ))
    fun k _ ↦ summable_clusterMomentY_div_pow (hq k) (hη k)
  refine hsum.congr fun g ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Multi-cluster Fourier-pole product identity factoring the baseline cluster poles
`∏ k, (q + I * r k)⁻¹ ^ n k` from the exponential moment series. -/
theorem prod_prod_inv_add_I_mul_eq_exp_tsum_clusterMomentY {κ : Type*} [Fintype κ] {n : κ → ℕ}
    {q : ℂ} {r : κ → ℝ} {η : ∀ k, Fin (n k) → ℝ}
    (hq : ∀ k, q + Complex.I * r k ≠ 0)
    (hη : ∀ k j, ‖(η k j : ℂ)‖ < ‖q + Complex.I * r k‖) :
    (∏ k : κ, ∏ j : Fin (n k), (1 / (q + Complex.I * ((r k : ℂ) + η k j)))) =
      (∏ k : κ, 1 / (q + Complex.I * r k) ^ n k) *
        Complex.exp (∑' g : ℕ,
          Complex.I ^ g * ∑ k : κ, (clusterMomentY (η k) g : ℂ) / (q + Complex.I * r k) ^ g) := by
  have hprod :
      (∏ k : κ, ∏ j : Fin (n k), (1 / (q + Complex.I * ((r k : ℂ) + η k j)))) =
        ∏ k : κ, ((1 / (q + Complex.I * r k) ^ n k) *
          Complex.exp (∑' g : ℕ,
            (clusterMomentY (η k) g : ℂ) * Complex.I ^ g / (q + Complex.I * r k) ^ g)) :=
    Finset.prod_congr rfl fun k _ ↦ prod_inv_add_I_mul_eq_exp_tsum_clusterMomentY (hq k) (hη k)
  rw [hprod, Finset.prod_mul_distrib, ← Complex.exp_sum,
    ← Summable.tsum_finsetSum fun k _ ↦ summable_clusterMomentY_div_pow (hq k) (hη k)]
  have hfun :
      (fun g : ℕ ↦ ∑ k : κ,
        (clusterMomentY (η k) g : ℂ) * Complex.I ^ g / (q + Complex.I * r k) ^ g) =
      fun g : ℕ ↦
        Complex.I ^ g * ∑ k : κ, (clusterMomentY (η k) g : ℂ) / (q + Complex.I * r k) ^ g := by
    ext g
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hfun]

/-- When every cluster's deviations sum to zero (`∑ j, η k j = 0`), both the `g = 0` and `g = 1`
terms in the multi-cluster moment series vanish, shifting the series to start at `g = 2`. -/
theorem tsum_multi_cluster_clusterMomentY_eq_tsum_add_two {κ : Type*} [Fintype κ] {n : κ → ℕ}
    {q : ℂ} {r : κ → ℝ} {η : ∀ k, Fin (n k) → ℝ}
    (hq : ∀ k, q + Complex.I * r k ≠ 0)
    (hη : ∀ k j, ‖(η k j : ℂ)‖ < ‖q + Complex.I * r k‖)
    (hsum : ∀ k, ∑ j : Fin (n k), η k j = 0) :
    (∑' g : ℕ,
        Complex.I ^ g * ∑ k : κ, (clusterMomentY (η k) g : ℂ) / (q + Complex.I * r k) ^ g) =
      ∑' g : ℕ,
        Complex.I ^ (g + 2) *
          ∑ k : κ, (clusterMomentY (η k) (g + 2) : ℂ) / (q + Complex.I * r k) ^ (g + 2) := by
  let f : ℕ → ℂ := fun g ↦
    Complex.I ^ g * ∑ k : κ, (clusterMomentY (η k) g : ℂ) / (q + Complex.I * r k) ^ g
  have hf : HasSum f (∑' g, f g) := (summable_multi_cluster_clusterMomentY hq hη).hasSum
  have hshift := (hasSum_nat_add_iff' 2 (f := f)).mpr hf
  have hf0 : f 0 = 0 := by simp [f]
  have hf1 : f 1 = 0 := by
    have hy1 : ∀ k, clusterMomentY (η k) 1 = 0 := fun k ↦ clusterMomentY_one_eq_zero (hsum k)
    simp only [f, pow_one, hy1, Complex.ofReal_zero, zero_div, Finset.sum_const_zero, mul_zero]
  have hrange : ∑ i ∈ Finset.range 2, f i = 0 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one, hf0, hf1, add_zero]
  rw [hrange, sub_zero] at hshift
  exact hshift.tsum_eq.symm

/-- Zero-mean multi-cluster Fourier-pole product identity starting at quadratic order `g = 2`. -/
theorem prod_prod_inv_add_I_mul_eq_exp_tsum_add_two {κ : Type*} [Fintype κ] {n : κ → ℕ}
    {q : ℂ} {r : κ → ℝ} {η : ∀ k, Fin (n k) → ℝ}
    (hq : ∀ k, q + Complex.I * r k ≠ 0)
    (hη : ∀ k j, ‖(η k j : ℂ)‖ < ‖q + Complex.I * r k‖)
    (hsum : ∀ k, ∑ j : Fin (n k), η k j = 0) :
    (∏ k : κ, ∏ j : Fin (n k), (1 / (q + Complex.I * ((r k : ℂ) + η k j)))) =
      (∏ k : κ, 1 / (q + Complex.I * r k) ^ n k) *
        Complex.exp (∑' g : ℕ,
          Complex.I ^ (g + 2) *
            ∑ k : κ, (clusterMomentY (η k) (g + 2) : ℂ) / (q + Complex.I * r k) ^ (g + 2)) := by
  rw [prod_prod_inv_add_I_mul_eq_exp_tsum_clusterMomentY hq hη,
    tsum_multi_cluster_clusterMomentY_eq_tsum_add_two hq hη hsum]

end FourierPoleGenerating

/-! ### 2. Complete homogeneous symmetric coefficients and Newton–Girard moment formulas -/

section ClusterSymCoeff

/-- Degree-`d` complete homogeneous symmetric polynomial in the negated cluster deviations `-η j`,
given by `∑ g ∈ piAntidiag d, ∏ j, (-η j) ^ g j`. -/
def clusterSymCoeff {n : ℕ} (η : Fin n → ℝ) (d : ℕ) : ℝ :=
  ∑ g ∈ (Finset.univ : Finset (Fin n)).piAntidiag d, ∏ j : Fin n, (-η j) ^ g j

/-- Unfolding theorem for `clusterSymCoeff`. -/
theorem clusterSymCoeff_def {n : ℕ} (η : Fin n → ℝ) (d : ℕ) :
    clusterSymCoeff η d =
      ∑ g ∈ (Finset.univ : Finset (Fin n)).piAntidiag d, ∏ j : Fin n, (-η j) ^ g j :=
  rfl

@[simp, grind =]
theorem clusterSymCoeff_zero {n : ℕ} (η : Fin n → ℝ) : clusterSymCoeff η 0 = 1 := by
  simp [clusterSymCoeff_def]

/-- When all cluster deviations vanish, every positive-degree symmetric coefficient
`clusterSymCoeff η d` (`d ≥ 1`) vanishes. -/
theorem clusterSymCoeff_eq_zero_of_forall_zero {n d : ℕ} {η : Fin n → ℝ}
    (hη : ∀ j, η j = 0) (hd : 1 ≤ d) :
    clusterSymCoeff η d = 0 := by
  rw [clusterSymCoeff_def]
  refine Finset.sum_eq_zero fun g hg ↦ ?_
  have hsum : ∑ j : Fin n, g j = d := (Finset.mem_piAntidiag.mp hg).1
  have hex : ∃ j : Fin n, g j ≠ 0 := by
    by_contra h
    push Not at h
    have h0 : ∑ j : Fin n, g j = 0 := Finset.sum_eq_zero fun j _ ↦ h j
    omega
  rcases hex with ⟨j₀, hj₀⟩
  exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hη j₀, zero_pow hj₀])

private lemma piAntidiag_succ_sum {R : Type*} [CommRing R] {n : ℕ} (a : Fin (n + 1) → R)
    (d : ℕ) :
    (∑ g ∈ (Finset.univ : Finset (Fin (n + 1))).piAntidiag d, ∏ j : Fin (n + 1), a j ^ g j) =
      ∑ kl ∈ Finset.antidiagonal d,
        a 0 ^ kl.1 *
          ∑ g' ∈ (Finset.univ : Finset (Fin n)).piAntidiag kl.2, ∏ i : Fin n, a i.succ ^ g' i := by
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_sigma (s := Finset.antidiagonal d)
    (t := fun kl ↦ (Finset.univ : Finset (Fin n)).piAntidiag kl.2)
    (f := fun p ↦ a 0 ^ p.1.1 * ∏ i : Fin n, a i.succ ^ p.2 i)]
  refine Finset.sum_bij'
    (fun g _ ↦ ⟨(g 0, ∑ i : Fin n, g i.succ), Fin.tail g⟩)
    (fun p _ ↦ Fin.cons p.1.1 p.2)
    ?hi ?hj ?left_inv ?right_inv ?val_eq
  · intro g hg
    have hsum : ∑ j : Fin (n + 1), g j = d := (Finset.mem_piAntidiag.mp hg).1
    rw [Fin.sum_univ_succ] at hsum
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_piAntidiag,
      Finset.mem_univ, implies_true, and_true, hsum, true_and]
    rfl
  · intro p hp
    rcases p with ⟨⟨k, l⟩, g'⟩
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_piAntidiag,
      Finset.mem_univ, implies_true, and_true] at hp ⊢
    rw [Fin.sum_univ_succ]
    simp [hp.1, hp.2]
  · intro g _
    exact Fin.cons_self_tail g
  · rintro ⟨⟨k, l⟩, g'⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_piAntidiag,
      Finset.mem_univ, implies_true, and_true] at hp
    refine Sigma.ext ?_ (heq_of_eq ?_)
    · ext
      · rfl
      · simpa [Fin.cons] using hp.2
    · ext i
      rfl
  · intro g _
    rw [Fin.prod_univ_succ]
    rfl

private lemma hasSum_and_summable_norm_piAntidiag {R : Type*} [NormedField R] [CompleteSpace R] :
    ∀ (n : ℕ) (a : Fin n → R), (∀ j, ‖a j‖ < 1) →
      HasSum (fun d : ℕ ↦
          ∑ g ∈ (Finset.univ : Finset (Fin n)).piAntidiag d, ∏ j : Fin n, a j ^ g j)
        (∏ j : Fin n, (1 - a j)⁻¹) ∧
      Summable (fun d : ℕ ↦
        ‖∑ g ∈ (Finset.univ : Finset (Fin n)).piAntidiag d, ∏ j : Fin n, a j ^ g j‖)
  | 0, a, _ => by
    have hfun : ∀ d : ℕ,
        (∑ g ∈ (Finset.univ : Finset (Fin 0)).piAntidiag d, ∏ j : Fin 0, a j ^ g j) =
          if d = 0 then (1 : R) else 0 := by
      intro d
      rcases eq_or_ne d 0 with rfl | hd
      · simp
      · have hempty : (Finset.univ : Finset (Fin 0)) = ∅ := rfl
        rw [hempty]
        simp [Finset.piAntidiag_empty_of_ne_zero hd, hd]
    simp_rw [hfun]
    refine ⟨?_, ?_⟩
    · simpa using hasSum_ite_eq (0 : ℕ) (1 : R)
    · have hnorm : ∀ d : ℕ, ‖if d = 0 then (1 : R) else 0‖ = if d = 0 then (1 : ℝ) else 0 := by
        intro d
        split_ifs <;> simp
      simp_rw [hnorm]
      exact (hasSum_ite_eq (0 : ℕ) (1 : ℝ)).summable
  | n + 1, a, ha => by
    obtain ⟨hsum_tail, hnorm_tail⟩ :=
      hasSum_and_summable_norm_piAntidiag n (Fin.tail a) (fun i ↦ ha i.succ)
    let f : ℕ → R := fun k ↦ a 0 ^ k
    let h : ℕ → R := fun l ↦
      ∑ g' ∈ (Finset.univ : Finset (Fin n)).piAntidiag l, ∏ i : Fin n, a i.succ ^ g' i
    have hf_hasSum : HasSum f (1 - a 0)⁻¹ := hasSum_geometric_of_norm_lt_one (ha 0)
    have hf_norm : Summable (fun k ↦ ‖f k‖) := by
      simpa [f, norm_pow] using summable_geometric_of_lt_one (norm_nonneg (a 0)) (ha 0)
    have hconv_norm : Summable (fun d ↦ ‖∑ kl ∈ Finset.antidiagonal d, f kl.1 * h kl.2‖) :=
      summable_norm_sum_mul_antidiagonal_of_summable_norm hf_norm hnorm_tail
    simp_rw [piAntidiag_succ_sum a]
    refine ⟨?_, hconv_norm⟩
    have htsum := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf_norm hnorm_tail
    rw [hf_hasSum.tsum_eq, hsum_tail.tsum_eq] at htsum
    have hprod_succ : (1 - a 0)⁻¹ * (∏ j : Fin n, (1 - Fin.tail a j)⁻¹) =
        ∏ j : Fin (n + 1), (1 - a j)⁻¹ :=
      (Fin.prod_univ_succ (fun j ↦ (1 - a j)⁻¹)).symm
    rw [hprod_succ] at htsum
    exact htsum ▸ hconv_norm.of_norm.hasSum

/-- Rational generating function of `clusterSymCoeff` over `ℝ`: whenever `|η j * x| < 1` for
every `j`, `∑' d, clusterSymCoeff η d * x ^ d = ∏ j, (1 + η j * x)⁻¹`. -/
theorem hasSum_clusterSymCoeff_mul_pow {n : ℕ} {η : Fin n → ℝ} {x : ℝ}
    (hx : ∀ j, |η j * x| < 1) :
    HasSum (fun d : ℕ ↦ clusterSymCoeff η d * x ^ d) (∏ j : Fin n, (1 + η j * x)⁻¹) := by
  let a : Fin n → ℝ := fun j ↦ -η j * x
  have ha : ∀ j, ‖a j‖ < 1 := by
    intro j
    simpa [a, Real.norm_eq_abs, neg_mul, abs_neg] using hx j
  have hmain := (hasSum_and_summable_norm_piAntidiag n a ha).1
  have hprod_eq : (∏ j : Fin n, (1 - a j)⁻¹) = ∏ j : Fin n, (1 + η j * x)⁻¹ := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp [a, sub_neg_eq_add]
  rw [← hprod_eq]
  refine hmain.congr_fun fun d ↦ ?_
  rw [clusterSymCoeff_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun g hg ↦ ?_
  have hsum : ∑ j : Fin n, g j = d := (Finset.mem_piAntidiag.mp hg).1
  have hxpow : x ^ d = ∏ j : Fin n, x ^ g j := by
    rw [← hsum, ← Finset.prod_pow_eq_pow_sum]
  rw [hxpow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  exact (mul_pow (-η j) x (g j)).symm

/-- Complex rational generating function of `clusterSymCoeff`: whenever `‖(η j : ℂ) * z‖ < 1` for
every `j`, `∑' d, (clusterSymCoeff η d : ℂ) * z ^ d = ∏ j, (1 + η j * z)⁻¹`. -/
theorem hasSum_clusterSymCoeff_mul_pow_complex {n : ℕ} {η : Fin n → ℝ} {z : ℂ}
    (hz : ∀ j, ‖(η j : ℂ) * z‖ < 1) :
    HasSum (fun d : ℕ ↦ (clusterSymCoeff η d : ℂ) * z ^ d)
      (∏ j : Fin n, (1 + (η j : ℂ) * z)⁻¹) := by
  let a : Fin n → ℂ := fun j ↦ -(η j : ℂ) * z
  have ha : ∀ j, ‖a j‖ < 1 := fun j ↦ by simpa [a, neg_mul, norm_neg] using hz j
  have hmain := (hasSum_and_summable_norm_piAntidiag n a ha).1
  have hprod_eq : (∏ j : Fin n, (1 - a j)⁻¹) = ∏ j : Fin n, (1 + (η j : ℂ) * z)⁻¹ := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp [a, sub_neg_eq_add]
  rw [← hprod_eq]
  refine hmain.congr_fun fun d ↦ ?_
  rw [clusterSymCoeff_def]
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun g hg ↦ ?_
  have hsum : ∑ j : Fin n, g j = d := (Finset.mem_piAntidiag.mp hg).1
  have hzpow : z ^ d = ∏ j : Fin n, z ^ g j := by
    rw [← hsum, ← Finset.prod_pow_eq_pow_sum]
  rw [hzpow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  exact (mul_pow (-(η j : ℂ)) z (g j)).symm

/-- Negative binomial power series for `0 < n` and `|x| < 1`:
`∑' d, choose (n - 1 + d) d * x ^ d = (1 - x)⁻¹ ^ n`. -/
theorem hasSum_choose_mul_pow_of_lt_one {n : ℕ} (hn : 0 < n) {x : ℝ} (hx : |x| < 1) :
    HasSum (fun d : ℕ ↦ (Nat.choose (n - 1 + d) d : ℝ) * x ^ d) ((1 - x)⁻¹ ^ n) := by
  have ha : ∀ _ : Fin n, ‖x‖ < 1 := fun _ ↦ by rwa [Real.norm_eq_abs]
  have hmain := (hasSum_and_summable_norm_piAntidiag n (fun _ ↦ x) ha).1
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hmain
  refine hmain.congr_fun fun d ↦ ?_
  have hcard :
      ((Finset.univ : Finset (Fin n)).piAntidiag d).card = Nat.choose (n - 1 + d) d := by
    rw [← Finset.map_sym_eq_piAntidiag, Finset.card_map, Finset.sym_univ, Finset.card_univ,
      Sym.card_sym_eq_choose, Fintype.card_fin]
    congr 1; omega
  have hterm : ∀ g ∈ (Finset.univ : Finset (Fin n)).piAntidiag d,
      (∏ _ : Fin n, x ^ g _) = x ^ d := fun g hg ↦ by
    rw [Finset.prod_pow_eq_pow_sum, (Finset.mem_piAntidiag.mp hg).1]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, hcard, nsmul_eq_mul]

/-- Uniform binomial magnitude bound on `clusterSymCoeff`: if `n ≥ 1` and `|η j| ≤ δ` for every
`j`, then `|clusterSymCoeff η d| ≤ choose (n - 1 + d) d * δ ^ d`. -/
theorem abs_clusterSymCoeff_le {n d : ℕ} {η : Fin n → ℝ} {δ : ℝ}
    (hn : 0 < n) (hη : ∀ j, |η j| ≤ δ) :
    |clusterSymCoeff η d| ≤ (Nat.choose (n - 1 + d) d : ℝ) * δ ^ d := by
  have hcard :
      ((Finset.univ : Finset (Fin n)).piAntidiag d).card = Nat.choose (n - 1 + d) d := by
    rw [← Finset.map_sym_eq_piAntidiag, Finset.card_map, Finset.sym_univ, Finset.card_univ,
      Sym.card_sym_eq_choose, Fintype.card_fin]
    congr 1
    omega
  rw [clusterSymCoeff_def]
  calc
    |∑ g ∈ (Finset.univ : Finset (Fin n)).piAntidiag d, ∏ j : Fin n, (-η j) ^ g j|
        ≤ ∑ g ∈ (Finset.univ : Finset (Fin n)).piAntidiag d, |∏ j : Fin n, (-η j) ^ g j| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _g ∈ (Finset.univ : Finset (Fin n)).piAntidiag d, δ ^ d := by
      refine Finset.sum_le_sum fun g hg ↦ ?_
      have hsum : ∑ j : Fin n, g j = d := (Finset.mem_piAntidiag.mp hg).1
      rw [Finset.abs_prod]
      have hle : (∏ j : Fin n, |(-η j) ^ g j|) ≤ ∏ j : Fin n, δ ^ g j := by
        refine Finset.prod_le_prod₀ (fun j _ ↦ abs_nonneg _) fun j _ ↦ ?_
        rw [abs_pow, abs_neg]
        exact pow_le_pow_left₀ (abs_nonneg _) (hη j) (g j)
      exact hle.trans_eq (by rw [Finset.prod_pow_eq_pow_sum, hsum])
    _ = (Nat.choose (n - 1 + d) d : ℝ) * δ ^ d := by
      simp [hcard]

/-- Newton–Girard recurrence expressing `d * clusterSymCoeff η d` in terms of the deviation moments
`clusterMomentY η s` and lower-degree symmetric coefficients. -/
theorem mul_clusterSymCoeff_eq_sum_Icc {n d : ℕ} (η : Fin n → ℝ) :
    (d : ℝ) * clusterSymCoeff η d =
      ∑ s ∈ Finset.Icc 1 d, (s : ℝ) * clusterMomentY η s * clusterSymCoeff η (d - s) := by
  let a : Fin n → ℝ := fun j ↦ -η j
  have hpow_sum : ∀ s ∈ Finset.Icc 1 d,
      (s : ℝ) * clusterMomentY η s = ∑ i : Fin n, a i ^ s := by
    intro s hs
    have hs_pos : 0 < s := (Finset.mem_Icc.mp hs).1
    have hs_ne : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs_pos.ne'
    rw [clusterMomentY_of_pos η hs_pos, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [a]
    exact mul_div_cancel₀ _ hs_ne
  have hrhs_step :
      (∑ s ∈ Finset.Icc 1 d, (s : ℝ) * clusterMomentY η s * clusterSymCoeff η (d - s)) =
        ∑ i : Fin n, ∑ s ∈ Finset.Icc 1 d,
          ∑ g' ∈ (Finset.univ : Finset (Fin n)).piAntidiag (d - s),
            a i ^ s * ∏ j : Fin n, a j ^ g' j := by
    calc
      (∑ s ∈ Finset.Icc 1 d, (s : ℝ) * clusterMomentY η s * clusterSymCoeff η (d - s))
          = ∑ s ∈ Finset.Icc 1 d, (∑ i : Fin n, a i ^ s) * clusterSymCoeff η (d - s) := by
            refine Finset.sum_congr rfl fun s hs ↦ by rw [hpow_sum s hs]
      _ = ∑ s ∈ Finset.Icc 1 d, ∑ i : Fin n, a i ^ s * clusterSymCoeff η (d - s) := by
            refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_mul _ _ _
      _ = ∑ i : Fin n, ∑ s ∈ Finset.Icc 1 d, a i ^ s * clusterSymCoeff η (d - s) :=
            Finset.sum_comm
      _ = ∑ i : Fin n, ∑ s ∈ Finset.Icc 1 d,
            ∑ g' ∈ (Finset.univ : Finset (Fin n)).piAntidiag (d - s),
              a i ^ s * ∏ j : Fin n, a j ^ g' j := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
            rw [clusterSymCoeff_def, Finset.mul_sum]
  rw [hrhs_step]
  have hbij_coord : ∀ i : Fin n,
      (∑ s ∈ Finset.Icc 1 d,
          ∑ g' ∈ (Finset.univ : Finset (Fin n)).piAntidiag (d - s),
            a i ^ s * ∏ j : Fin n, a j ^ g' j) =
        ∑ g ∈ (Finset.univ : Finset (Fin n)).piAntidiag d,
          (g i : ℝ) * ∏ j : Fin n, a j ^ g j := by
    intro i
    rw [← Finset.sum_sigma (s := Finset.Icc 1 d)
      (t := fun s ↦ (Finset.univ : Finset (Fin n)).piAntidiag (d - s))
      (f := fun p ↦ a i ^ p.1 * ∏ j : Fin n, a j ^ p.2 j)]
    have htarget :
        (∑ g ∈ (Finset.univ : Finset (Fin n)).piAntidiag d,
            (g i : ℝ) * ∏ j : Fin n, a j ^ g j) =
          ∑ p ∈ ((Finset.univ : Finset (Fin n)).piAntidiag d).sigma
              (fun g ↦ Finset.Icc 1 (g i)),
            ∏ j : Fin n, a j ^ p.1 j := by
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      simp [Nat.card_Icc]
    rw [htarget]
    refine Finset.sum_bij'
      (fun p _ ↦ ⟨fun j ↦ p.2 j + if j = i then p.1 else 0, p.1⟩)
      (fun q _ ↦ ⟨q.2, fun j ↦ q.1 j - if j = i then q.2 else 0⟩)
      ?hi ?hj ?left_inv ?right_inv ?val_eq
    · rintro ⟨s, g'⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_piAntidiag, Finset.mem_univ,
        implies_true, and_true] at hp ⊢
      have hsum_add : (∑ j : Fin n, (g' j + if j = i then s else 0)) = d := by
        rw [Finset.sum_add_distrib, hp.2]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        omega
      exact ⟨hsum_add, hp.1.1, by simp⟩
    · rintro ⟨g, s⟩ hq
      simp only [Finset.mem_sigma, Finset.mem_piAntidiag, Finset.mem_univ, implies_true,
        and_true, Finset.mem_Icc] at hq ⊢
      have hgi_le : g i ≤ d := by
        rw [← hq.1]
        exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      have hpart :
          ∀ j : Fin n, (g j - if j = i then s else 0) + (if j = i then s else 0) = g j := by
        intro j
        split_ifs with hji
        · subst hji; omega
        · simp
      have hsum_sub : (∑ j : Fin n, (g j - if j = i then s else 0)) + s = d := by
        have h := Finset.sum_congr (s₁ := Finset.univ) rfl fun j _ ↦ hpart j
        rw [Finset.sum_add_distrib] at h
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hq.1] at h
        exact h
      exact ⟨⟨hq.2.1, hq.2.2.trans hgi_le⟩, by omega⟩
    · rintro ⟨s, g'⟩ _
      refine Sigma.ext rfl (heq_of_eq ?_)
      ext j
      dsimp only
      split_ifs <;> omega
    · rintro ⟨g, s⟩ hq
      simp only [Finset.mem_sigma, Finset.mem_Icc] at hq
      ext j
      · dsimp only
        split_ifs with hji
        · subst hji; omega
        · simp
      · rfl
    · rintro ⟨s, g'⟩ _
      have hpow : (∏ j : Fin n, a j ^ (g' j + if j = i then s else 0)) =
          (∏ j : Fin n, a j ^ g' j) * ∏ j : Fin n, a j ^ (if j = i then s else 0) := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun j _ ↦ pow_add _ _ _
      have hite : (∏ j : Fin n, a j ^ (if j = i then s else 0)) = a i ^ s := by
        have hfn : (fun j : Fin n ↦ a j ^ (if j = i then s else 0)) =
            fun j ↦ if j = i then a i ^ s else 1 := by
          ext j
          split_ifs with hji
          · subst hji; rfl
          · simp
        rw [Finset.prod_congr rfl fun j _ ↦ congrFun hfn j]
        simp
      rw [hpow, hite, mul_comm]
  simp_rw [hbij_coord]
  rw [Finset.sum_comm, clusterSymCoeff_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g hg ↦ ?_
  have hsum : ∑ i : Fin n, g i = d := (Finset.mem_piAntidiag.mp hg).1
  rw [← Finset.sum_mul, ← Nat.cast_sum, hsum]

/-- For centered deviations (`∑ j, η j = 0`), the first symmetric coefficient vanishes:
`clusterSymCoeff η 1 = 0`. -/
theorem clusterSymCoeff_one_of_sum_eq_zero {n : ℕ} {η : Fin n → ℝ}
    (hsum : ∑ j : Fin n, η j = 0) :
    clusterSymCoeff η 1 = 0 := by
  have h := mul_clusterSymCoeff_eq_sum_Icc (d := 1) η
  have hIcc : Finset.Icc 1 1 = {1} := rfl
  rw [hIcc, Finset.sum_singleton, clusterMomentY_one_eq_zero hsum] at h
  push_cast at h
  linarith

/-- For centered deviations (`∑ j, η j = 0`), the second symmetric coefficient equals
`clusterMomentY η 2`. -/
theorem clusterSymCoeff_two_of_sum_eq_zero {n : ℕ} {η : Fin n → ℝ}
    (hsum : ∑ j : Fin n, η j = 0) :
    clusterSymCoeff η 2 = clusterMomentY η 2 := by
  have h := mul_clusterSymCoeff_eq_sum_Icc (d := 2) η
  have hIcc : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  rw [hIcc, Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)),
    Finset.sum_singleton, show 2 - 2 = 0 from rfl, clusterSymCoeff_zero,
    clusterMomentY_one_eq_zero hsum] at h
  push_cast at h
  linarith

/-- For centered deviations (`∑ j, η j = 0`), the third symmetric coefficient equals
`clusterMomentY η 3`. -/
theorem clusterSymCoeff_three_of_sum_eq_zero {n : ℕ} {η : Fin n → ℝ}
    (hsum : ∑ j : Fin n, η j = 0) :
    clusterSymCoeff η 3 = clusterMomentY η 3 := by
  have h := mul_clusterSymCoeff_eq_sum_Icc (d := 3) η
  have hIcc : Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) := by decide
  rw [hIcc, Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
    Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3} : Finset ℕ)), Finset.sum_singleton,
    show 3 - 1 = 2 from rfl, show 3 - 2 = 1 from rfl, show 3 - 3 = 0 from rfl,
    clusterSymCoeff_one_of_sum_eq_zero hsum, clusterSymCoeff_zero,
    clusterMomentY_one_eq_zero hsum] at h
  push_cast at h
  linarith

/-- For centered deviations (`∑ j, η j = 0`), the fourth symmetric coefficient equals
`clusterMomentY η 4 + clusterMomentY η 2 ^ 2 / 2`. -/
theorem clusterSymCoeff_four_of_sum_eq_zero {n : ℕ} {η : Fin n → ℝ}
    (hsum : ∑ j : Fin n, η j = 0) :
    clusterSymCoeff η 4 = clusterMomentY η 4 + clusterMomentY η 2 ^ 2 / 2 := by
  have h := mul_clusterSymCoeff_eq_sum_Icc (d := 4) η
  have hIcc : Finset.Icc 1 4 = ({1, 2, 3, 4} : Finset ℕ) := by decide
  rw [hIcc, Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3, 4} : Finset ℕ)),
    Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 4} : Finset ℕ)),
    Finset.sum_insert (by decide : (3 : ℕ) ∉ ({4} : Finset ℕ)), Finset.sum_singleton,
    show 4 - 2 = 2 from rfl, show 4 - 3 = 1 from rfl, show 4 - 4 = 0 from rfl,
    clusterSymCoeff_one_of_sum_eq_zero hsum, clusterSymCoeff_two_of_sum_eq_zero hsum,
    clusterSymCoeff_zero, clusterMomentY_one_eq_zero hsum] at h
  push_cast at h
  linarith

end ClusterSymCoeff

end Papers.arxiv_1011_6627

end
