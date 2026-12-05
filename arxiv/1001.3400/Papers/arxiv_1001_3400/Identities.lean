module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yilmaz Simsek, Mehmet Acikgoz, "A New
   Generating Function of (q-) Bernstein Type Polynomials and their Interpolation Function",
   arXiv:1001.3400 (v1), https://arxiv.org/abs/1001.3400, DOI:
   https://doi.org/10.1155/2010/769095. Original paper copyright (c) 2010 the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.BernoulliPolynomial.HigherOrderBernoulli
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.RingTheory.PowerSeries.Basic
public import Papers.arxiv_1001_3400.Basic

import PaperLib.Combinatorics.Enumerative.StirlingGenerating
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.NumberTheory.Bernoulli

/-!
# Identities Relating ($q$-) Bernstein Type, Higher-Order Bernoulli, Stirling, and Hermite
Polynomials

This module formalizes Section 4 (and the Hermite generating function Eq. (2.6) and Cauchy-type
integral of Section 2) of Yilmaz Simsek and Mehmet Acikgoz, *A New Generating Function of (q-)
Bernstein Type Polynomials and their Interpolation Function* (`arXiv:1001.3400v1`), using the
canonical shared carriers `higherOrderBernoulliFun`, `PowerSeries.higherOrderBernoulliPoly`,
`Nat.stirlingSecond`, and `PowerSeries.stirlingSecondPow`, together with the physicists' Hermite
polynomials `Papers.arxiv_1001_3400.physicistsHermite`.

## Main declarations

- `Papers.arxiv_1001_3400.qBernsteinPowerSeries`, and
  `Papers.arxiv_1001_3400.qBernsteinPowerSeries_eq_stirlingSecondPow_mul_higherOrderBernoulliPoly`
  (generating series and factorization): formal exponential generating series of
  $Y_n(k; x; q)$ and its factorization as the product of the Stirling and higher-order Bernoulli
  generating series
- `Papers.arxiv_1001_3400.qBernsteinType_eq_sum_higherOrderBernoulli_mul_stirlingSecond`:
  Section 4, Theorem 2 expressing $Y_n(k; x; q)$ in terms of higher-order Bernoulli polynomials
  $\mathcal{B}_j^{(k)}([1-x]_q)$ and second kind Stirling numbers $S(n-j, k)$
- (Section 4, Corollary 2)
  `Papers.arxiv_1001_3400.qBracket_pow_mul_sum_range_higherOrderBernoulli_stirlingSecond_eq_zero`:
  vanishing of the truncated double sum over $0 \le m < k$
- `Papers.arxiv_1001_3400.physicistsHermite`,
  `Papers.arxiv_1001_3400.aeval_physicistsHermite_eq_sum_range_div`,
  `Papers.arxiv_1001_3400.hasSum_physicistsHermite_div_factorial`,
  `Papers.arxiv_1001_3400.hasSum_physicistsHermite_div_factorial_complex`,
  `Papers.arxiv_1001_3400.circleIntegral_physicistsHermite`:
  physicists' Hermite polynomials $H_n(X) \in \mathbb{Z}[X]$, explicit sum evaluation,
  real and complex exponential generating series
  $\sum_{n=0}^{\infty} H_n(z) t^n / n! = e^{2zt - t^2}$ (Eq. (2.6)) and Cauchy-type circle
  integral $H_n(z) = \frac{n!}{2\pi i} \oint_{|t|=R} e^{2zt - t^2} \frac{dt}{t^{n+1}}$
- `Papers.arxiv_1001_3400.hasSum_sum_choose_physicistsHermite_eq_exp`,
  `Papers.arxiv_1001_3400.hasSum_qBernsteinType_two_pow_div_factorial`,
  `Papers.arxiv_1001_3400.sum_physicistsHermite_eq_qBernsteinType`,
  `Papers.arxiv_1001_3400.physicistsHermite_qBracket_one_sub_eq_sum_qBernsteinType`,
  `Papers.arxiv_1001_3400.physicistsHermite_one_sub_eq_sum_classicalBernstein`:
  Cauchy-product identity for $e^{2zt}$ (Eq. (4.2)) and repaired Section 4, Theorem 3 identities
  relating physicists' Hermite polynomials and ($q$-) Bernstein type polynomials

## Source correspondence

- `main.tex` (`arXiv:1001.3400v1`), Section 2 (Eq. (2.6) and Cauchy-type integral, lines 271–278)
  and Section 4 (Theorem 2, Eq. (4.1), Corollary 2, Theorem 3, Eq. (4.2)); see
  `README.md#formalization-notes` for details on Section 4, Theorem 3 and the Section 4 heading.
-/

public section

namespace Papers.arxiv_1001_3400

open Finset PowerSeries
open scoped PowerSeries

/-! ### 1. Higher-order Bernoulli and second kind Stirling identities (Sec. 4, Thm 2 & Cor 2) -/

section HigherOrderBernoulliStirling

/-- Formal exponential generating series $\sum_{n=0}^{\infty} Y_n(k; x; q) \frac{X^n}{n!}$ in
$\mathbb{R}\llbracket X \rrbracket$. -/
noncomputable def qBernsteinPowerSeries (k : ℕ) (q x : ℝ) : ℝ⟦X⟧ :=
  PowerSeries.mk fun n ↦ qBernsteinType n k q x / (n.factorial : ℝ)

/-- Definitional unfolding of `qBernsteinPowerSeries`. -/
theorem qBernsteinPowerSeries_def (k : ℕ) (q x : ℝ) :
    qBernsteinPowerSeries k q x =
      PowerSeries.mk fun n ↦ qBernsteinType n k q x / (n.factorial : ℝ) := by
  rw [qBernsteinPowerSeries]

/-- Coefficient extraction for `qBernsteinPowerSeries`. -/
@[simp]
theorem coeff_qBernsteinPowerSeries (k : ℕ) (q x : ℝ) (n : ℕ) :
    PowerSeries.coeff n (qBernsteinPowerSeries k q x) =
      qBernsteinType n k q x / (n.factorial : ℝ) := by
  rw [qBernsteinPowerSeries_def, PowerSeries.coeff_mk]

/-- Closed form of the formal generating series:
$\sum_{n=0}^{\infty} Y_n(k; x; q) \frac{X^n}{n!} = \frac{([x]_q X)^k}{k!} \exp([1-x]_q X)$. -/
theorem qBernsteinPowerSeries_eq_pow_mul_rescale_exp (k : ℕ) (q x : ℝ) :
    qBernsteinPowerSeries k q x =
      PowerSeries.C ((Real.qBracket q x) ^ k / (k.factorial : ℝ)) * PowerSeries.X ^ k *
        PowerSeries.rescale (Real.qBracket q (1 - x)) (PowerSeries.exp ℝ) := by
  ext n
  rw [coeff_qBernsteinPowerSeries, mul_assoc, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_X_pow_mul']
  split_ifs with hkn
  · rw [PowerSeries.coeff_rescale, PowerSeries.coeff_exp, qBernsteinType_def]
    have hch : (n.choose k : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ) =
        (n.factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
    have hk0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hnk0 : ((n - k).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
    have hn0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    simp only [map_div₀, map_one, map_natCast]
    field_simp [hk0, hnk0, hn0]
    linear_combination (Real.qBracket q x ^ k * Real.qBracket q (1 - x) ^ (n - k)) * hch
  · have hlt : n < k := Nat.lt_of_not_ge hkn
    rw [qBernsteinType_eq_zero_of_lt hlt, zero_div, mul_zero]

/-- Generating-series factorization from Section 4, Theorem 2 (proof lines 504–510):
$\sum_{n=0}^{\infty} Y_n(k; x; q) \frac{X^n}{n!} =
[x]_q^k \, F_S(X, k) \, F^{(k)}([1-x]_q, X)$. -/
theorem qBernsteinPowerSeries_eq_stirlingSecondPow_mul_higherOrderBernoulliPoly
    (k : ℕ) (q x : ℝ) :
    qBernsteinPowerSeries k q x =
      PowerSeries.C ((Real.qBracket q x) ^ k) * PowerSeries.stirlingSecondPow ℝ k *
        PowerSeries.higherOrderBernoulliPoly k (Real.qBracket q (1 - x)) := by
  rw [qBernsteinPowerSeries_eq_pow_mul_rescale_exp,
    PowerSeries.stirlingSecondPow_eq_inv_factorial_smul_exp_sub_one_pow,
    PowerSeries.higherOrderBernoulliPoly_eq_pow_mul_rescale_exp]
  have hcancel :
      (PowerSeries.exp ℝ - 1) ^ k * bernoulliPowerSeries ℝ ^ k = PowerSeries.X ^ k := by
    rw [← mul_pow, mul_comm, bernoulliPowerSeries_mul_exp_sub_one]
  have hC : PowerSeries.C ((Real.qBracket q x) ^ k / (k.factorial : ℝ)) =
      PowerSeries.C ((Real.qBracket q x) ^ k) *
        PowerSeries.C (algebraMap ℚ ℝ (1 / (k.factorial : ℚ))) := by
    rw [← map_mul]; congr 1; simp [div_eq_mul_inv]
  rw [hC, Algebra.smul_def, PowerSeries.algebraMap_eq]
  calc
    PowerSeries.C ((Real.qBracket q x) ^ k) *
        PowerSeries.C (algebraMap ℚ ℝ (1 / (k.factorial : ℚ))) * PowerSeries.X ^ k *
        PowerSeries.rescale (Real.qBracket q (1 - x)) (PowerSeries.exp ℝ)
      = PowerSeries.C ((Real.qBracket q x) ^ k) *
          (PowerSeries.C (algebraMap ℚ ℝ (1 / (k.factorial : ℚ))) *
            ((PowerSeries.exp ℝ - 1) ^ k * bernoulliPowerSeries ℝ ^ k)) *
          PowerSeries.rescale (Real.qBracket q (1 - x)) (PowerSeries.exp ℝ) := by
        rw [hcancel]; ring
    _ = PowerSeries.C ((Real.qBracket q x) ^ k) *
          (PowerSeries.C (algebraMap ℚ ℝ (1 / (k.factorial : ℚ))) * (PowerSeries.exp ℝ - 1) ^ k) *
          (bernoulliPowerSeries ℝ ^ k *
            PowerSeries.rescale (Real.qBracket q (1 - x)) (PowerSeries.exp ℝ)) := by
        ring

/-- Section 4, Theorem 2 (lines 488–530):
$Y_n(k; x; q) = [x]_q^k \sum_{j=0}^n \binom{n}{j} \mathcal{B}_j^{(k)}([1-x]_q) S(n-j, k)$,
proved for all $n, k \in \mathbb{N}$ and $q, x \in \mathbb{R}$. -/
theorem qBernsteinType_eq_sum_higherOrderBernoulli_mul_stirlingSecond (n k : ℕ) (q x : ℝ) :
    qBernsteinType n k q x =
      (Real.qBracket q x) ^ k *
        ∑ j ∈ Finset.range (n + 1),
          (n.choose j : ℝ) * higherOrderBernoulliFun k j (Real.qBracket q (1 - x)) *
            (Nat.stirlingSecond (n - j) k : ℝ) := by
  have hcoeff := congrArg (PowerSeries.coeff n)
    (qBernsteinPowerSeries_eq_stirlingSecondPow_mul_higherOrderBernoulliPoly k q x)
  rw [coeff_qBernsteinPowerSeries, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hcoeff
  have hn0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hmul : qBernsteinType n k q x = (n.factorial : ℝ) *
      ((Real.qBracket q x) ^ k *
        ∑ i ∈ Finset.range (n + 1),
          PowerSeries.coeff i (PowerSeries.stirlingSecondPow ℝ k) *
            PowerSeries.coeff (n - i)
              (PowerSeries.higherOrderBernoulliPoly k (Real.qBracket q (1 - x)))) := by
    field_simp [hn0] at hcoeff ⊢
    linarith
  rw [hmul, ← mul_assoc, mul_comm (n.factorial : ℝ), mul_assoc, Finset.mul_sum]
  congr 1
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hsub1 : n + 1 - 1 - j = n - j := by omega
  have hsub2 : n - (n - j) = j := Nat.sub_sub_self hjn
  rw [hsub1, hsub2, PowerSeries.coeff_stirlingSecondPow,
    PowerSeries.coeff_higherOrderBernoulliPoly, ← higherOrderBernoulliFun_def]
  simp only [map_div₀, map_natCast, Rat.smul_def, Rat.cast_inv, Rat.cast_natCast]
  have hch : (n.choose j : ℝ) * (j.factorial : ℝ) * ((n - j).factorial : ℝ) =
      (n.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjn
  have hj0 : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hnj0 : ((n - j).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - j))
  field_simp [hj0, hnj0]
  linear_combination (higherOrderBernoulliFun k j (Real.qBracket q (1 - x)) *
    (Nat.stirlingSecond (n - j) k : ℝ)) * (-hch)

/-- Per-degree vanishing in Eq. (4.1) (Section 4, line 521): for $m < k$, every term in the
Cauchy-product coefficient vanishes since $m - j < k$. -/
theorem sum_higherOrderBernoulli_mul_stirlingSecond_div_factorial_eq_zero_of_lt
    {m k : ℕ} (h : m < k) (q x : ℝ) :
    (∑ j ∈ Finset.range (m + 1),
      higherOrderBernoulliFun k j (Real.qBracket q (1 - x)) *
        (Nat.stirlingSecond (m - j) k : ℝ) /
        ((j.factorial : ℝ) * ((m - j).factorial : ℝ))) = 0 := by
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hlt : m - j < k := lt_of_le_of_lt (Nat.sub_le m j) h
  rw [Nat.stirlingSecond_eq_zero_of_lt hlt, Nat.cast_zero, mul_zero, zero_div]

/-- Section 4, Corollary 2 (lines 543–550):
$[x]_q^k \sum_{m=0}^{k-1} \sum_{j=0}^m \frac{\mathcal{B}_j^{(k)}([1-x]_q) S(m-j, k)}{j!(m-j)!}
= 0$. -/
theorem qBracket_pow_mul_sum_range_higherOrderBernoulli_stirlingSecond_eq_zero
    (k : ℕ) (q x : ℝ) :
    (Real.qBracket q x) ^ k *
      ∑ m ∈ Finset.range k, ∑ j ∈ Finset.range (m + 1),
        higherOrderBernoulliFun k j (Real.qBracket q (1 - x)) *
          (Nat.stirlingSecond (m - j) k : ℝ) /
          ((j.factorial : ℝ) * ((m - j).factorial : ℝ)) = 0 := by
  have hzero : ∀ m ∈ Finset.range k,
      (∑ j ∈ Finset.range (m + 1),
        higherOrderBernoulliFun k j (Real.qBracket q (1 - x)) *
          (Nat.stirlingSecond (m - j) k : ℝ) /
          ((j.factorial : ℝ) * ((m - j).factorial : ℝ))) = 0 :=
    fun m hm ↦ sum_higherOrderBernoulli_mul_stirlingSecond_div_factorial_eq_zero_of_lt
      (Finset.mem_range.mp hm) q x
  rw [Finset.sum_eq_zero hzero, mul_zero]

end HigherOrderBernoulliStirling

/-! ### 2. Physicists' Hermite generating function and Bernstein identities (Sec. 4, Thm 3) -/

section HermiteIdentities

private lemma choose_mul_choose_mul_factorial_mul (n r : ℕ) (hr : 2 * r ≤ n) :
    (n.choose r * (n - r).choose r * r.factorial) * (r.factorial * (n - 2 * r).factorial) =
      n.factorial := by
  have h1 : n.choose r * r.factorial * (n - r).factorial = n.factorial :=
    Nat.choose_mul_factorial_mul_factorial (by omega)
  have h2 : (n - r).choose r * r.factorial * (n - r - r).factorial = (n - r).factorial :=
    Nat.choose_mul_factorial_mul_factorial (by omega)
  have hsub : n - r - r = n - 2 * r := by omega
  rw [hsub] at h2
  calc
    n.choose r * (n - r).choose r * r.factorial * (r.factorial * (n - 2 * r).factorial)
      = n.choose r * r.factorial * ((n - r).choose r * r.factorial * (n - 2 * r).factorial) := by
          ring
    _ = n.choose r * r.factorial * (n - r).factorial := by rw [h2]
    _ = n.factorial := h1

/-- Physicists' Hermite polynomials $H_n(X) \in \mathbb{Z}[X]$, given by
$H_n(X) = \sum_{r=0}^{\lfloor n/2 \rfloor} (-1)^r \frac{n!}{r!(n-2r)!} (2X)^{n-2r}$. -/
noncomputable def physicistsHermite (n : ℕ) : Polynomial ℤ :=
  ∑ r ∈ Finset.range (n / 2 + 1),
    (-1 : Polynomial ℤ) ^ r *
      ((n.choose r * (n - r).choose r * r.factorial : ℕ) : Polynomial ℤ) *
      (2 * Polynomial.X) ^ (n - 2 * r)

/-- Definitional unfolding of `physicistsHermite`. -/
theorem physicistsHermite_def (n : ℕ) :
    physicistsHermite n =
      ∑ r ∈ Finset.range (n / 2 + 1),
        (-1 : Polynomial ℤ) ^ r *
          ((n.choose r * (n - r).choose r * r.factorial : ℕ) : Polynomial ℤ) *
          (2 * Polynomial.X) ^ (n - 2 * r) := by
  rw [physicistsHermite]

/-- Base case $H_0(X) = 1$. -/
@[simp]
theorem physicistsHermite_zero : physicistsHermite 0 = 1 := by
  rw [physicistsHermite, show (0 : ℕ) / 2 + 1 = 1 by decide]
  simp

/-- Linear case $H_1(X) = 2 X$. -/
@[simp]
theorem physicistsHermite_one : physicistsHermite 1 = 2 * Polynomial.X := by
  rw [physicistsHermite, show (1 : ℕ) / 2 + 1 = 1 by decide]
  simp

/-- Explicit evaluation of physicists' Hermite polynomials over any characteristic-zero field:
$H_n(z) = \sum_{r=0}^{\lfloor n/2 \rfloor} (-1)^r \frac{n!}{r!(n-2r)!} (2z)^{n-2r}$. -/
theorem aeval_physicistsHermite_eq_sum_range_div {K : Type*} [Field K] [CharZero K]
    (n : ℕ) (z : K) :
    Polynomial.aeval z (physicistsHermite n) =
      ∑ r ∈ Finset.range (n / 2 + 1),
        (-1 : K) ^ r * ((n.factorial : K) / ((r.factorial : K) * ((n - 2 * r).factorial : K))) *
          (2 * z) ^ (n - 2 * r) := by
  rw [physicistsHermite, map_sum]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hr2 : 2 * r ≤ n := by
    have := Finset.mem_range.mp hr
    omega
  rw [map_mul, map_mul, map_pow, map_neg, map_one, map_natCast, map_pow, map_mul,
    map_ofNat, Polynomial.aeval_X]
  have hnat : ((n.choose r * (n - r).choose r * r.factorial : ℕ) : K) *
      ((r.factorial : K) * ((n - 2 * r).factorial : K)) = (n.factorial : K) := by
    rw [← Nat.cast_mul, ← Nat.cast_mul, choose_mul_choose_mul_factorial_mul n r hr2]
  have hden : (r.factorial : K) * ((n - 2 * r).factorial : K) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - 2 * r)))
  rw [(eq_div_iff hden).mpr hnat]

/-- Formal power series $\exp(a X^2) = \sum_{r=0}^{\infty} \frac{a^r}{r!} X^{2r}$ in
$\mathbb{R}\llbracket X \rrbracket$. -/
private noncomputable def evenExpSeries (a : ℝ) : ℝ⟦X⟧ :=
  PowerSeries.mk fun m ↦ if Even m then a ^ (m / 2) / ((m / 2).factorial : ℝ) else 0

private lemma coeff_evenExpSeries (a : ℝ) (m : ℕ) :
    PowerSeries.coeff m (evenExpSeries a) =
      if Even m then a ^ (m / 2) / ((m / 2).factorial : ℝ) else 0 := by
  rw [evenExpSeries, PowerSeries.coeff_mk]

private lemma evenExpSeries_zero : evenExpSeries 0 = 1 := by
  ext m
  rw [coeff_evenExpSeries, PowerSeries.coeff_one]
  cases m with
  | zero => simp
  | succ k =>
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    split_ifs with hev
    · have hpos : (k + 1) / 2 ≠ 0 := by
        obtain ⟨t, ht⟩ := hev
        omega
      rw [zero_pow hpos, zero_div]
    · rfl

private lemma evenExpSeries_mul (a b : ℝ) :
    evenExpSeries a * evenExpSeries b = evenExpSeries (a + b) := by
  ext m
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    coeff_evenExpSeries]
  simp_rw [coeff_evenExpSeries]
  by_cases hev : Even m
  · simp only [hev, ↓reduceIte]
    obtain ⟨r, hr⟩ := hev
    have hm : m = 2 * r := by omega
    subst hm
    rw [Nat.mul_div_right r two_pos]
    have hsum : (∑ i ∈ Finset.range (2 * r + 1),
        (if Even i then a ^ (i / 2) / ((i / 2).factorial : ℝ) else 0) *
          (if Even (2 * r - i) then b ^ ((2 * r - i) / 2) / (((2 * r - i) / 2).factorial : ℝ)
            else 0)) =
        ∑ j ∈ Finset.range (r + 1),
          (a ^ j / (j.factorial : ℝ)) * (b ^ (r - j) / ((r - j).factorial : ℝ)) := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (2 * r + 1)) Even]
      have hodd : ∑ i ∈ (Finset.range (2 * r + 1)).filter (fun i ↦ ¬ Even i),
          (if Even i then a ^ (i / 2) / ((i / 2).factorial : ℝ) else 0) *
            (if Even (2 * r - i) then b ^ ((2 * r - i) / 2) / (((2 * r - i) / 2).factorial : ℝ)
              else 0) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          have hi' := (Finset.mem_filter.mp hi).2
          simp only [hi', ↓reduceIte, zero_mul]
      rw [hodd, add_zero]
      refine Finset.sum_bij (fun i _ ↦ i / 2) ?_ ?_ ?_ ?_
      · intro i hi
        have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
        rw [Finset.mem_range]; omega
      · intro i1 hi1 i2 hi2 heq
        obtain ⟨t1, ht1⟩ := (Finset.mem_filter.mp hi1).2
        obtain ⟨t2, ht2⟩ := (Finset.mem_filter.mp hi2).2
        omega
      · intro j hj
        have hjr := Finset.mem_range.mp hj
        refine ⟨2 * j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨j, by omega⟩⟩, ?_⟩
        exact Nat.mul_div_right j two_pos
      · intro i hi
        have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
        obtain ⟨t, ht⟩ := (Finset.mem_filter.mp hi).2
        have hi2 : i = 2 * t := by omega
        have hevi : Even i := ⟨t, ht⟩
        have hevsub : Even (2 * r - i) := ⟨r - t, by omega⟩
        simp only [hevi, hevsub, ↓reduceIte]
        have hd1 : i / 2 = t := by omega
        have hd2 : (2 * r - i) / 2 = r - t := by omega
        rw [hd1, hd2]
    rw [hsum]
    have hpow := add_pow a b r
    have hr0 : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
    rw [hpow, Finset.sum_div]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hch : (r.choose j : ℝ) * (j.factorial : ℝ) * ((r - j).factorial : ℝ) =
        (r.factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjr
    have hj0 : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    have hrj0 : ((r - j).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (r - j))
    field_simp [hr0, hj0, hrj0]
    linear_combination (a ^ j * b ^ (r - j)) * (-hch)
  · simp only [hev, ↓reduceIte]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    by_cases hei : Even i
    · have hnot : ¬ Even (m - i) := by
        intro hsub
        obtain ⟨t1, ht1⟩ := hei
        obtain ⟨t2, ht2⟩ := hsub
        exact hev ⟨t1 + t2, by omega⟩
      simp only [hnot, ↓reduceIte, mul_zero]
    · simp only [hei, ↓reduceIte, zero_mul]

/-- Formal exponential generating series of the physicists' Hermite polynomials
$\sum_{n=0}^{\infty} H_n(z) \frac{X^n}{n!}$. -/
noncomputable def physicistsHermitePowerSeries (z : ℝ) : ℝ⟦X⟧ :=
  PowerSeries.mk fun n ↦ Polynomial.aeval z (physicistsHermite n) / (n.factorial : ℝ)

/-- Definitional unfolding of `physicistsHermitePowerSeries`. -/
theorem physicistsHermitePowerSeries_def (z : ℝ) :
    physicistsHermitePowerSeries z =
      PowerSeries.mk fun n ↦
        Polynomial.aeval z (physicistsHermite n) / (n.factorial : ℝ) := by
  rw [physicistsHermitePowerSeries]

/-- Coefficient extraction for `physicistsHermitePowerSeries`. -/
@[simp]
theorem coeff_physicistsHermitePowerSeries (z : ℝ) (n : ℕ) :
    PowerSeries.coeff n (physicistsHermitePowerSeries z) =
      Polynomial.aeval z (physicistsHermite n) / (n.factorial : ℝ) := by
  rw [physicistsHermitePowerSeries_def, PowerSeries.coeff_mk]

private lemma physicistsHermitePowerSeries_eq_rescale_exp_mul_evenExp (z : ℝ) :
    physicistsHermitePowerSeries z =
      PowerSeries.rescale (2 * z) (PowerSeries.exp ℝ) * evenExpSeries (-1) := by
  ext n
  rw [coeff_physicistsHermitePowerSeries, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp_rw [PowerSeries.coeff_rescale, PowerSeries.coeff_exp, coeff_evenExpSeries,
    Nat.succ_eq_add_one]
  rw [← Finset.sum_range_reflect]
  have hclean : (∑ j ∈ Finset.range (n + 1),
      ((2 * z) ^ (n + 1 - 1 - j) *
          algebraMap ℚ ℝ (1 / (((n + 1 - 1 - j).factorial : ℕ) : ℚ))) *
        (if Even (n - (n + 1 - 1 - j)) then
          (-1 : ℝ) ^ ((n - (n + 1 - 1 - j)) / 2) /
            (((n - (n + 1 - 1 - j)) / 2).factorial : ℝ)
          else 0)) =
      ∑ j ∈ Finset.range (n + 1),
        ((2 * z) ^ (n - j) / ((n - j).factorial : ℝ)) *
          (if Even j then (-1 : ℝ) ^ (j / 2) / ((j / 2).factorial : ℝ) else 0) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have h1 : n + 1 - 1 - j = n - j := by omega
    have h2 : n - (n - j) = j := Nat.sub_sub_self hjn
    rw [h1, h2]
    simp only [map_div₀, map_one, map_natCast]
    rw [mul_one_div]
  rw [hclean, ← Finset.sum_filter_add_sum_filter_not (Finset.range (n + 1)) Even]
  have hodd : ∑ j ∈ (Finset.range (n + 1)).filter (fun j ↦ ¬ Even j),
      ((2 * z) ^ (n - j) / ((n - j).factorial : ℝ)) *
        (if Even j then (-1 : ℝ) ^ (j / 2) / ((j / 2).factorial : ℝ) else 0) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      have hj' := (Finset.mem_filter.mp hj).2
      simp only [hj', ↓reduceIte, mul_zero]
  rw [hodd, add_zero, aeval_physicistsHermite_eq_sum_range_div, Finset.sum_div]
  symm
  refine Finset.sum_bij (fun j _ ↦ j / 2) ?_ ?_ ?_ ?_
  · intro j hj
    have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    rw [Finset.mem_range]; omega
  · intro j1 hj1 j2 hj2 heq
    obtain ⟨t1, ht1⟩ := (Finset.mem_filter.mp hj1).2
    obtain ⟨t2, ht2⟩ := (Finset.mem_filter.mp hj2).2
    omega
  · intro r hr
    have hrn := Finset.mem_range.mp hr
    refine ⟨2 * r, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨r, by omega⟩⟩, ?_⟩
    exact Nat.mul_div_right r two_pos
  · intro j hj
    obtain ⟨t, ht⟩ := (Finset.mem_filter.mp hj).2
    have hj2 : j = 2 * t := by omega
    have hd : j / 2 = t := by omega
    have hevj : Even j := ⟨t, ht⟩
    have hn0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have ht0 : (t.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero t)
    have hnt0 : (((n - 2 * t).factorial : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - 2 * t))
    simp only [hevj, ↓reduceIte]
    rw [hd, hj2]
    field_simp [hn0, ht0, hnt0]

private lemma physicistsHermite_div_factorial_cauchy_eq (z t : ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range (n + 1),
      ((2 * z * t) ^ i / (i.factorial : ℝ)) *
        ((if Even (n - i) then
            (-1 : ℝ) ^ ((n - i) / 2) / (((n - i) / 2).factorial : ℝ)
          else 0) * t ^ (n - i))) =
      Polynomial.aeval z (physicistsHermite n) * t ^ n / (n.factorial : ℝ) := by
  have hcoeff := congrArg (PowerSeries.coeff n)
    (physicistsHermitePowerSeries_eq_rescale_exp_mul_evenExp z)
  rw [coeff_physicistsHermitePowerSeries, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hcoeff
  have hscale : Polynomial.aeval z (physicistsHermite n) * t ^ n / (n.factorial : ℝ) =
      (Polynomial.aeval z (physicistsHermite n) / (n.factorial : ℝ)) * t ^ n := by ring
  rw [hscale, hcoeff, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [PowerSeries.coeff_rescale, PowerSeries.coeff_exp, coeff_evenExpSeries]
  simp only [map_div₀, map_one, map_natCast]
  have hpowt : t ^ n = t ^ i * t ^ (n - i) := by rw [← pow_add, Nat.add_sub_of_le hin]
  rw [hpowt, mul_pow]
  ring

private lemma summable_norm_two_mul_mul_div_factorial (z t : ℝ) :
    Summable (fun n : ℕ ↦ ‖(2 * z * t) ^ n / (n.factorial : ℝ)‖) := by
  have hexp_abs : HasSum (fun n : ℕ ↦ (|2 * z * t|) ^ n / (n.factorial : ℝ))
      (Real.exp |2 * z * t|) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp |2 * z * t|
  exact hexp_abs.summable.congr fun n ↦ by
    rw [Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast]

private lemma summable_norm_evenExp_neg_one (t : ℝ) :
    Summable (fun m : ℕ ↦
      ‖(if Even m then (-1 : ℝ) ^ (m / 2) / ((m / 2).factorial : ℝ) else 0) * t ^ m‖) := by
  have hexp_abs : HasSum (fun r : ℕ ↦ (t ^ 2) ^ r / (r.factorial : ℝ))
      (Real.exp (t ^ 2)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (t ^ 2)
  have hinj : Function.Injective (fun r : ℕ ↦ 2 * r) := fun a b h ↦ by
    dsimp at h; omega
  have hzero : ∀ m ∉ Set.range (fun r : ℕ ↦ 2 * r),
      ‖(if Even m then (-1 : ℝ) ^ (m / 2) / ((m / 2).factorial : ℝ) else 0) * t ^ m‖ = 0 := by
    intro m hm
    have hnot : ¬ Even m := by
      intro ⟨r, hr⟩
      exact hm ⟨r, show 2 * r = m by omega⟩
    simp [hnot]
  rw [← hinj.summable_iff hzero]
  exact hexp_abs.summable.congr fun r ↦ by
    have hev : Even (2 * r) := ⟨r, by omega⟩
    dsimp
    simp only [hev, ↓reduceIte]
    rw [Nat.mul_div_right r two_pos, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
      Nat.abs_cast, abs_pow, pow_mul, sq_abs]
    ring

private lemma summable_norm_physicistsHermite_div_factorial (z t : ℝ) :
    Summable (fun n : ℕ ↦
      ‖Polynomial.aeval z (physicistsHermite n) * t ^ n / (n.factorial : ℝ)‖) := by
  have hs := summable_norm_sum_mul_range_of_summable_norm
    (summable_norm_two_mul_mul_div_factorial z t) (summable_norm_evenExp_neg_one t)
  exact hs.congr fun n ↦ by rw [physicistsHermite_div_factorial_cauchy_eq]

/-- Analytic exponential generating series for physicists' Hermite polynomials (Section 2,
Eq. (2.6), line 273): $\sum_{n=0}^{\infty} H_n(z) \frac{t^n}{n!} = e^{2zt - t^2}$. -/
theorem hasSum_physicistsHermite_div_factorial (z t : ℝ) :
    HasSum (fun n : ℕ ↦ Polynomial.aeval z (physicistsHermite n) * t ^ n /
        (n.factorial : ℝ))
      (Real.exp (2 * z * t - t ^ 2)) := by
  have hs1 : HasSum (fun n : ℕ ↦ (2 * z * t) ^ n / (n.factorial : ℝ))
      (Real.exp (2 * z * t)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (2 * z * t)
  have hs2 : HasSum (fun m : ℕ ↦
      (if Even m then (-1 : ℝ) ^ (m / 2) / ((m / 2).factorial : ℝ) else 0) * t ^ m)
      (Real.exp (-(t ^ 2))) := by
    have hexp : HasSum (fun r : ℕ ↦ (-(t ^ 2)) ^ r / (r.factorial : ℝ))
        (Real.exp (-(t ^ 2))) := by
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp (-(t ^ 2))
    have hinj : Function.Injective (fun r : ℕ ↦ 2 * r) := fun a b h ↦ by
      dsimp at h; omega
    have hzero : ∀ m ∉ Set.range (fun r : ℕ ↦ 2 * r),
        (if Even m then (-1 : ℝ) ^ (m / 2) / ((m / 2).factorial : ℝ) else 0) * t ^ m = 0 := by
      intro m hm
      have hnot : ¬ Even m := by
        intro ⟨r, hr⟩
        exact hm ⟨r, show 2 * r = m by omega⟩
      simp [hnot]
    rw [← hinj.hasSum_iff hzero]
    refine hexp.congr_fun fun r ↦ ?_
    have hev : Even (2 * r) := ⟨r, by omega⟩
    dsimp
    simp only [hev, ↓reduceIte]
    rw [Nat.mul_div_right r two_pos, neg_pow (t ^ 2) r, ← pow_mul]
    ring
  have hprod := hasSum_sum_range_mul_of_summable_norm
    (summable_norm_two_mul_mul_div_factorial z t) (summable_norm_evenExp_neg_one t)
  rw [hs1.tsum_eq, hs2.tsum_eq, ← Real.exp_add, ← sub_eq_add_neg] at hprod
  exact hprod.congr_fun fun n ↦ (physicistsHermite_div_factorial_cauchy_eq z t n).symm

private lemma physicistsHermite_div_factorial_cauchy_eq_field {K : Type*} [Field K] [CharZero K]
    (z t : K) (n : ℕ) :
    (∑ i ∈ Finset.range (n + 1),
      ((2 * z * t) ^ i / (i.factorial : K)) *
        ((if Even (n - i) then
            (-1 : K) ^ ((n - i) / 2) / (((n - i) / 2).factorial : K)
          else 0) * t ^ (n - i))) =
      Polynomial.aeval z (physicistsHermite n) * t ^ n / (n.factorial : K) := by
  rw [← Finset.sum_range_reflect]
  have hclean :
      (∑ i ∈ Finset.range (n + 1),
        ((2 * z * t) ^ (n + 1 - 1 - i) / (((n + 1 - 1 - i).factorial : ℕ) : K)) *
          ((if Even (n - (n + 1 - 1 - i)) then
              (-1 : K) ^ ((n - (n + 1 - 1 - i)) / 2) /
                (((n - (n + 1 - 1 - i)) / 2).factorial : K)
            else 0) * t ^ (n - (n + 1 - 1 - i)))) =
      ∑ j ∈ Finset.range (n + 1),
        ((2 * z * t) ^ (n - j) / ((n - j).factorial : K)) *
          ((if Even j then (-1 : K) ^ (j / 2) / ((j / 2).factorial : K) else 0) * t ^ j) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [show n + 1 - 1 - j = n - j by omega, Nat.sub_sub_self hjn]
  rw [hclean, ← Finset.sum_filter_add_sum_filter_not (Finset.range (n + 1)) Even]
  have hodd :
      ∑ j ∈ (Finset.range (n + 1)).filter (fun j ↦ ¬ Even j),
        ((2 * z * t) ^ (n - j) / ((n - j).factorial : K)) *
          ((if Even j then (-1 : K) ^ (j / 2) / ((j / 2).factorial : K) else 0) * t ^ j) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      have hj' := (Finset.mem_filter.mp hj).2
      simp only [hj', ↓reduceIte, zero_mul, mul_zero]
  rw [hodd, add_zero, aeval_physicistsHermite_eq_sum_range_div, Finset.sum_mul,
    Finset.sum_div]
  refine Finset.sum_bij (fun j _ ↦ j / 2) ?_ ?_ ?_ ?_
  · intro j hj
    have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    rw [Finset.mem_range]; omega
  · intro j1 hj1 j2 hj2 heq
    obtain ⟨t1, ht1⟩ := (Finset.mem_filter.mp hj1).2
    obtain ⟨t2, ht2⟩ := (Finset.mem_filter.mp hj2).2
    omega
  · intro r hr
    have hrn := Finset.mem_range.mp hr
    refine ⟨2 * r, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨r, by omega⟩⟩, ?_⟩
    exact Nat.mul_div_right r two_pos
  · intro j hj
    obtain ⟨m, hm⟩ := (Finset.mem_filter.mp hj).2
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)
    have hj2 : j = 2 * m := by omega
    have hd : j / 2 = m := by omega
    have hevj : Even j := ⟨m, hm⟩
    have hn0 : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hm0 : (m.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hnm0 : (((n - 2 * m).factorial : ℕ) : K) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - 2 * m))
    have hpow : t ^ (n - 2 * m) * t ^ (2 * m) = t ^ n := by
      rw [← pow_add]; congr 1; omega
    simp only [hevj, ↓reduceIte]
    rw [hd, hj2]
    calc
      ((2 * z * t) ^ (n - 2 * m) / ((n - 2 * m).factorial : K)) *
          ((-1 : K) ^ m / (m.factorial : K) * t ^ (2 * m))
        = (-1 : K) ^ m * (n.factorial : K) / ((m.factorial : K) * ((n - 2 * m).factorial : K)) *
            (2 * z) ^ (n - 2 * m) * (t ^ (n - 2 * m) * t ^ (2 * m)) / (n.factorial : K) := by
          rw [mul_pow]
          field_simp [hn0, hm0, hnm0]
      _ = (-1 : K) ^ m * ((n.factorial : K) / ((m.factorial : K) * ((n - 2 * m).factorial : K))) *
            (2 * z) ^ (n - 2 * m) * t ^ n / (n.factorial : K) := by
          rw [hpow]
          ring

private lemma summable_norm_two_mul_mul_div_factorial_complex (z t : ℂ) :
    Summable (fun n : ℕ ↦ ‖(2 * z * t) ^ n / (n.factorial : ℂ)‖) := by
  have hexp_abs : HasSum (fun n : ℕ ↦ ‖2 * z * t‖ ^ n / (n.factorial : ℝ))
      (Real.exp ‖2 * z * t‖) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp ‖2 * z * t‖
  exact hexp_abs.summable.congr fun n ↦ by
    rw [norm_div, norm_pow, Complex.norm_natCast]

private lemma summable_norm_evenExp_neg_one_complex (t : ℂ) :
    Summable (fun m : ℕ ↦
      ‖(if Even m then (-1 : ℂ) ^ (m / 2) / ((m / 2).factorial : ℂ) else 0) * t ^ m‖) := by
  have hexp_abs : HasSum (fun r : ℕ ↦ (‖t‖ ^ 2) ^ r / (r.factorial : ℝ))
      (Real.exp (‖t‖ ^ 2)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (‖t‖ ^ 2)
  have hinj : Function.Injective (fun r : ℕ ↦ 2 * r) := fun a b h ↦ by
    dsimp at h; omega
  have hzero : ∀ m ∉ Set.range (fun r : ℕ ↦ 2 * r),
      ‖(if Even m then (-1 : ℂ) ^ (m / 2) / ((m / 2).factorial : ℂ) else 0) * t ^ m‖ = 0 := by
    intro m hm
    have hnot : ¬ Even m := fun ⟨r, hr⟩ ↦ hm ⟨r, show 2 * r = m by omega⟩
    simp [hnot]
  rw [← hinj.summable_iff hzero]
  exact hexp_abs.summable.congr fun r ↦ by
    have hev : Even (2 * r) := ⟨r, by omega⟩
    dsimp
    simp only [hev, ↓reduceIte]
    rw [Nat.mul_div_right r two_pos, norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow,
      Complex.norm_natCast, norm_pow, pow_mul]
    ring

/-- Analytic exponential generating series for physicists' Hermite polynomials over $\mathbb{C}$
(Section 2, Eq. (2.6), lines 271–274):
$\sum_{n=0}^{\infty} H_n(z) \frac{t^n}{n!} = e^{2zt - t^2}$. -/
theorem hasSum_physicistsHermite_div_factorial_complex (z t : ℂ) :
    HasSum
      (fun n : ℕ ↦ Polynomial.aeval z (physicistsHermite n) * t ^ n /
        (n.factorial : ℂ))
      (Complex.exp (2 * z * t - t ^ 2)) := by
  have hs1 : HasSum (fun n : ℕ ↦ (2 * z * t) ^ n / (n.factorial : ℂ))
      (Complex.exp (2 * z * t)) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.expSeries_div_hasSum_exp (2 * z * t)
  have hs2 : HasSum (fun m : ℕ ↦
      (if Even m then (-1 : ℂ) ^ (m / 2) / ((m / 2).factorial : ℂ) else 0) * t ^ m)
      (Complex.exp (-(t ^ 2))) := by
    have hexp : HasSum (fun r : ℕ ↦ (-(t ^ 2)) ^ r / (r.factorial : ℂ))
        (Complex.exp (-(t ^ 2))) := by
      rw [Complex.exp_eq_exp_ℂ]
      exact NormedSpace.expSeries_div_hasSum_exp (-(t ^ 2))
    have hinj : Function.Injective (fun r : ℕ ↦ 2 * r) := fun a b h ↦ by
      dsimp at h; omega
    have hzero : ∀ m ∉ Set.range (fun r : ℕ ↦ 2 * r),
        (if Even m then (-1 : ℂ) ^ (m / 2) / ((m / 2).factorial : ℂ) else 0) * t ^ m = 0 := by
      intro m hm
      have hnot : ¬ Even m := fun ⟨r, hr⟩ ↦ hm ⟨r, show 2 * r = m by omega⟩
      simp [hnot]
    rw [← hinj.hasSum_iff hzero]
    refine hexp.congr_fun fun r ↦ ?_
    have hev : Even (2 * r) := ⟨r, by omega⟩
    dsimp
    simp only [hev, ↓reduceIte]
    rw [Nat.mul_div_right r two_pos, neg_pow (t ^ 2) r, ← pow_mul]
    ring
  have hprod := hasSum_sum_range_mul_of_summable_norm
    (summable_norm_two_mul_mul_div_factorial_complex z t)
    (summable_norm_evenExp_neg_one_complex t)
  rw [hs1.tsum_eq, hs2.tsum_eq, ← Complex.exp_add, ← sub_eq_add_neg] at hprod
  exact hprod.congr_fun fun n ↦ (physicistsHermite_div_factorial_cauchy_eq_field z t n).symm

/-- Cauchy-type integral formula for physicists' Hermite polynomials (Section 2, lines 276–278):
$H_n(z) = \frac{n!}{2\pi i} \oint_{|t|=R} e^{2zt - t^2} \frac{dt}{t^{n+1}}$ for any $R > 0$. -/
theorem circleIntegral_physicistsHermite (n : ℕ) (z : ℂ) {R : ℝ} (hR : 0 < R) :
    ((n.factorial : ℂ) / (2 * Real.pi * Complex.I)) *
      (∮ t in C(0, R), Complex.exp (2 * z * t - t ^ 2) / t ^ (n + 1)) =
      Polynomial.aeval z (physicistsHermite n) := by
  let f : ℂ → ℂ := fun t ↦ Complex.exp (2 * z * t - t ^ 2)
  have hf : Differentiable ℂ f := by
    have hpoly : Differentiable ℂ (fun t : ℂ ↦ 2 * z * t - t ^ 2) :=
      (differentiable_id.const_mul (2 * z)).sub (differentiable_id.pow 2)
    exact Complex.differentiable_exp.comp hpoly
  have hcauchy := hf.differentiableOn.circleIntegral_one_div_sub_center_pow_smul (c := 0) hR n
  have hint :
      (∮ t in C(0, R), Complex.exp (2 * z * t - t ^ 2) / t ^ (n + 1)) =
        (2 * Real.pi * Complex.I / (n.factorial : ℂ)) * iteratedDeriv n f 0 := by
    simpa [f, sub_zero, smul_eq_mul, one_div, div_eq_mul_inv, mul_comm] using hcauchy
  let c₁ : ℕ → ℂ := fun k ↦ (k.factorial : ℂ)⁻¹ * iteratedDeriv k f 0
  let c₂ : ℕ → ℂ := fun k ↦
    Polynomial.aeval z (physicistsHermite k) / (k.factorial : ℂ)
  let p₁ : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ c₁
  let p₂ : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ c₂
  have hp₁ : HasFPowerSeriesAt f p₁ 0 := by
    rw [hasFPowerSeriesAt_iff]
    refine Filter.Eventually.of_forall fun t ↦ ?_
    simpa [p₁, c₁, FormalMultilinearSeries.coeff_ofScalars, sub_zero, zero_add, smul_eq_mul,
      mul_left_comm, mul_assoc] using Complex.hasSum_taylorSeries_of_entire hf 0 t
  have hp₂ : HasFPowerSeriesAt f p₂ 0 := by
    rw [hasFPowerSeriesAt_iff]
    refine Filter.Eventually.of_forall fun t ↦ ?_
    simpa [p₂, c₂, f, FormalMultilinearSeries.coeff_ofScalars, zero_add, smul_eq_mul,
      div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
      hasSum_physicistsHermite_div_factorial_complex z t
  have hpeq : p₁ = p₂ := hp₁.eq_formalMultilinearSeries hp₂
  have hceq : c₁ = c₂ := FormalMultilinearSeries.ofScalars_series_injective ℂ ℂ hpeq
  have hc_n := congrFun hceq n
  have hn0 : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hderiv : iteratedDeriv n f 0 = Polynomial.aeval z (physicistsHermite n) := by
    dsimp [c₁, c₂] at hc_n
    calc
      iteratedDeriv n f 0 = (n.factorial : ℂ) * ((n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0) := by
          rw [mul_inv_cancel_left₀ hn0]
      _ = (n.factorial : ℂ) *
            (Polynomial.aeval z (physicistsHermite n) / (n.factorial : ℂ)) := by
          rw [hc_n]
      _ = Polynomial.aeval z (physicistsHermite n) := mul_div_cancel₀ _ hn0
  rw [hint, hderiv]
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  field_simp [hn0, hpi]

/-- Analytic Cauchy-product identity for the exponential function:
$\sum_{n=0}^{\infty} \left(\sum_{j=0}^{n} \binom{n}{j} H_j(z) t^{2n-j}\right) \frac{1}{n!} =
e^{2zt}$. -/
theorem hasSum_sum_choose_physicistsHermite_eq_exp (z t : ℝ) :
    HasSum
      (fun n : ℕ ↦
        (∑ j ∈ Finset.range (n + 1),
          (n.choose j : ℝ) * Polynomial.aeval z (physicistsHermite j) *
            t ^ (2 * n - j)) /
          (n.factorial : ℝ))
      (Real.exp (2 * z * t)) := by
  have hs1 : HasSum (fun r : ℕ ↦ (t ^ 2) ^ r / (r.factorial : ℝ)) (Real.exp (t ^ 2)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (t ^ 2)
  have hs2 := hasSum_physicistsHermite_div_factorial z t
  have hnorm1 : Summable (fun r : ℕ ↦ ‖(t ^ 2) ^ r / (r.factorial : ℝ)‖) :=
    hs1.summable.congr fun r ↦
      (Real.norm_of_nonneg
        (div_nonneg (pow_nonneg (sq_nonneg t) r) (Nat.cast_nonneg r.factorial))).symm
  have hnorm2 := summable_norm_physicistsHermite_div_factorial z t
  have hprod := hasSum_sum_range_mul_of_summable_norm hnorm2 hnorm1
  rw [hs2.tsum_eq, hs1.tsum_eq, ← Real.exp_add, sub_add_cancel] at hprod
  refine hprod.congr_fun fun n ↦ ?_
  symm
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hch : (n.choose j : ℝ) * (j.factorial : ℝ) * ((n - j).factorial : ℝ) =
      (n.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjn
  have hj0 : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hnj0 : ((n - j).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - j))
  have hn0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hpow : t ^ j * (t ^ 2) ^ (n - j) = t ^ (2 * n - j) := by
    rw [← pow_mul, ← pow_add]
    congr 1
    omega
  calc
    (Polynomial.aeval z (physicistsHermite j) * t ^ j / (j.factorial : ℝ)) *
        ((t ^ 2) ^ (n - j) / ((n - j).factorial : ℝ))
      = Polynomial.aeval z (physicistsHermite j) * (t ^ j * (t ^ 2) ^ (n - j)) *
          (1 / ((j.factorial : ℝ) * ((n - j).factorial : ℝ))) := by ring
    _ = Polynomial.aeval z (physicistsHermite j) * t ^ (2 * n - j) *
          ((n.choose j : ℝ) / (n.factorial : ℝ)) := by
        rw [hpow]
        congr 1
        field_simp [hj0, hnj0, hn0]
        linear_combination -hch
    _ = (n.choose j : ℝ) * Polynomial.aeval z (physicistsHermite j) *
          t ^ (2 * n - j) / (n.factorial : ℝ) := by ring

/-- Exact Hermite-to-monomial inversion (from $e^{2zt} = e^{t^2} \cdot e^{2zt - t^2}$):
$\sum_{r=0}^{\lfloor n/2 \rfloor} \frac{n!}{r!(n-2r)!} H_{n-2r}(z) = (2z)^n$. -/
theorem sum_physicistsHermite_eq_pow (n : ℕ) (z : ℝ) :
    (∑ r ∈ Finset.range (n / 2 + 1),
      ((n.factorial : ℝ) / ((r.factorial : ℝ) * ((n - 2 * r).factorial : ℝ))) *
        Polynomial.aeval z (physicistsHermite (n - 2 * r))) = (2 * z) ^ n := by
  have hid : physicistsHermitePowerSeries z * evenExpSeries 1 =
      PowerSeries.rescale (2 * z) (PowerSeries.exp ℝ) := by
    rw [physicistsHermitePowerSeries_eq_rescale_exp_mul_evenExp, mul_assoc, evenExpSeries_mul,
      neg_add_cancel, evenExpSeries_zero, mul_one]
  have hcoeff := congrArg (PowerSeries.coeff n) hid
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    PowerSeries.coeff_rescale, PowerSeries.coeff_exp] at hcoeff
  simp only [coeff_physicistsHermitePowerSeries, coeff_evenExpSeries, map_div₀, map_one,
    map_natCast] at hcoeff
  have hn0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hmul : (n.factorial : ℝ) * (∑ i ∈ Finset.range (n + 1),
      (Polynomial.aeval z (physicistsHermite i) / (i.factorial : ℝ)) *
        (if Even (n - i) then (1 : ℝ) ^ ((n - i) / 2) / (((n - i) / 2).factorial : ℝ) else 0)) =
      (2 * z) ^ n := by
    rw [hcoeff]
    field_simp [hn0]
  rw [← hmul, Finset.mul_sum]
  conv_rhs => rw [← Finset.sum_range_reflect]
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (n + 1)) Even]
  have hodd : ∑ i ∈ (Finset.range (n + 1)).filter (fun i ↦ ¬ Even i),
      (n.factorial : ℝ) *
        ((Polynomial.aeval z (physicistsHermite (n + 1 - 1 - i)) /
            (((n + 1 - 1 - i).factorial : ℕ) : ℝ)) *
          (if Even (n - (n + 1 - 1 - i)) then
            (1 : ℝ) ^ ((n - (n + 1 - 1 - i)) / 2) / (((n - (n + 1 - 1 - i)) / 2).factorial : ℝ)
            else 0)) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
      have hsub : n - (n + 1 - 1 - i) = i := by omega
      have hi' := (Finset.mem_filter.mp hi).2
      simp only [hsub, hi', ↓reduceIte, mul_zero]
  rw [hodd, add_zero]
  symm
  refine Finset.sum_bij (fun i _ ↦ i / 2) ?_ ?_ ?_ ?_
  · intro i hi
    have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    rw [Finset.mem_range]; omega
  · intro i1 hi1 i2 hi2 heq
    obtain ⟨t1, ht1⟩ := (Finset.mem_filter.mp hi1).2
    obtain ⟨t2, ht2⟩ := (Finset.mem_filter.mp hi2).2
    omega
  · intro r hr
    have hrn := Finset.mem_range.mp hr
    refine ⟨2 * r, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨r, by omega⟩⟩, ?_⟩
    exact Nat.mul_div_right r two_pos
  · intro i hi
    have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
    obtain ⟨t, ht⟩ := (Finset.mem_filter.mp hi).2
    have hi2 : i = 2 * t := by omega
    have hsub1 : n - (n + 1 - 1 - i) = i := by omega
    have hsub2 : n + 1 - 1 - i = n - 2 * t := by omega
    have hd : i / 2 = t := by omega
    have hevi : Even i := ⟨t, ht⟩
    rw [hsub1, hsub2, hd]
    simp only [hevi, ↓reduceIte, one_pow]
    ring

private lemma choose_add_div_add_factorial (m k : ℕ) :
    ((m + k).choose k : ℝ) / ((m + k).factorial : ℝ) =
      1 / ((k.factorial : ℝ) * (m.factorial : ℝ)) := by
  have hch : ((m + k).choose k : ℝ) * (k.factorial : ℝ) * (m.factorial : ℝ) =
      ((m + k).factorial : ℝ) := by
    have hnat := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left k m)
    rw [Nat.add_sub_cancel] at hnat
    exact_mod_cast hnat
  have hk0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hm0 : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hmk0 : ((m + k).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + k))
  rw [div_eq_div_iff hmk0 (mul_ne_zero hk0 hm0)]
  linarith

/-- Exponential generating-function identity for $e^{2[1-y]_q t}$ in terms of $Y_{n+k}(k; y; q)$
(Section 4, proof line 582 with $[y]_q$ and $[1-y]_q$ restored). -/
theorem hasSum_qBernsteinType_two_pow_div_factorial (k : ℕ) {q y : ℝ}
    (hy : Real.qBracket q y ≠ 0) (t : ℝ) :
    HasSum (fun n : ℕ ↦ ((k.factorial : ℝ) / (Real.qBracket q y) ^ k) *
        (2 ^ n * qBernsteinType (n + k) k q y * t ^ n / ((n + k).factorial : ℝ)))
      (Real.exp (2 * Real.qBracket q (1 - y) * t)) := by
  have hexp : HasSum (fun n : ℕ ↦ (2 * Real.qBracket q (1 - y) * t) ^ n / (n.factorial : ℝ))
      (Real.exp (2 * Real.qBracket q (1 - y) * t)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (2 * Real.qBracket q (1 - y) * t)
  refine hexp.congr_fun fun n ↦ ?_
  rw [qBernsteinType_add]
  have hk0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hyk : (Real.qBracket q y) ^ k ≠ 0 := pow_ne_zero k hy
  have hfac := choose_add_div_add_factorial n k
  symm
  calc
    (2 * Real.qBracket q (1 - y) * t) ^ n / (n.factorial : ℝ)
      = ((k.factorial : ℝ) / (Real.qBracket q y) ^ k) *
          (2 ^ n * (Real.qBracket q y) ^ k * (Real.qBracket q (1 - y)) ^ n * t ^ n) *
          (1 / ((k.factorial : ℝ) * (n.factorial : ℝ))) := by
        rw [mul_pow, mul_pow]
        field_simp [hk0, hyk]
    _ = ((k.factorial : ℝ) / (Real.qBracket q y) ^ k) *
          (2 ^ n * (((n + k).choose k : ℝ) * (Real.qBracket q y) ^ k *
            (Real.qBracket q (1 - y)) ^ n) * t ^ n / ((n + k).factorial : ℝ)) := by
        rw [← hfac]; ring

/-- Specialization of `hasSum_qBernsteinType_two_pow_div_factorial` at $t = 1$, evaluating the
infinite series $\frac{k!}{[y]_q^k} \sum_{n=0}^{\infty} Y_{n+k}(k; y; q) \frac{2^n}{(n+k)!} =
e^{2[1-y]_q}$. -/
theorem hasSum_qBernsteinType_two_pow_at_one (k : ℕ) {q y : ℝ} (hy : Real.qBracket q y ≠ 0) :
    HasSum (fun n : ℕ ↦ ((k.factorial : ℝ) / (Real.qBracket q y) ^ k) *
        (qBernsteinType (n + k) k q y * 2 ^ n / ((n + k).factorial : ℝ)))
      (Real.exp (2 * Real.qBracket q (1 - y))) := by
  have h := hasSum_qBernsteinType_two_pow_div_factorial k hy 1
  rw [mul_one] at h
  exact h.congr_fun fun n ↦ by rw [one_pow, mul_one, mul_comm (2 ^ n)]

/-- Repaired Section 4, Theorem 3 (forward identity from proof lines 560–588):
$\sum_{r=0}^{\lfloor n/2 \rfloor} \frac{n!}{r!(n-2r)!} H_{n-2r}([1-y]_q) =
\frac{n! \, k! \, 2^n}{(n+k)! \, [y]_q^k} Y_{n+k}(k; y; q)$. -/
theorem sum_physicistsHermite_eq_qBernsteinType (n k : ℕ) {q y : ℝ}
    (hy : Real.qBracket q y ≠ 0) :
    (∑ r ∈ Finset.range (n / 2 + 1),
      ((n.factorial : ℝ) / ((r.factorial : ℝ) * ((n - 2 * r).factorial : ℝ))) *
        Polynomial.aeval (Real.qBracket q (1 - y)) (physicistsHermite (n - 2 * r))) =
    ((n.factorial : ℝ) * (k.factorial : ℝ) * 2 ^ n /
        (((n + k).factorial : ℝ) * (Real.qBracket q y) ^ k)) *
      qBernsteinType (n + k) k q y := by
  rw [sum_physicistsHermite_eq_pow, qBernsteinType_add]
  have hyk : (Real.qBracket q y) ^ k ≠ 0 := pow_ne_zero k hy
  have hfac := choose_add_div_add_factorial n k
  calc
    (2 * Real.qBracket q (1 - y)) ^ n
      = (n.factorial : ℝ) * (k.factorial : ℝ) * 2 ^ n / (Real.qBracket q y) ^ k *
          ((Real.qBracket q y) ^ k * (Real.qBracket q (1 - y)) ^ n) *
          (1 / ((k.factorial : ℝ) * (n.factorial : ℝ))) := by
        have hk0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        have hn0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
        rw [mul_pow]
        field_simp [hk0, hn0, hyk]
    _ = ((n.factorial : ℝ) * (k.factorial : ℝ) * 2 ^ n /
          (((n + k).factorial : ℝ) * (Real.qBracket q y) ^ k)) *
          (((n + k).choose k : ℝ) * (Real.qBracket q y) ^ k * (Real.qBracket q (1 - y)) ^ n) := by
        rw [← hfac]; ring

/-- Repaired Section 4, Theorem 3 (inverted explicit formula for $H_n([1-y]_q)$):
$H_n([1-y]_q) = \frac{n! \, k!}{[y]_q^k} \sum_{r=0}^{\lfloor n/2 \rfloor}
\frac{(-1)^r \, 2^{n-2r}}{r! \, (n - 2r + k)!} Y_{n - 2r + k}(k; y; q)$. -/
theorem physicistsHermite_qBracket_one_sub_eq_sum_qBernsteinType (n k : ℕ) {q y : ℝ}
    (hy : Real.qBracket q y ≠ 0) :
    Polynomial.aeval (Real.qBracket q (1 - y)) (physicistsHermite n) =
      ((n.factorial : ℝ) * (k.factorial : ℝ) / (Real.qBracket q y) ^ k) *
        ∑ r ∈ Finset.range (n / 2 + 1),
          ((-1 : ℝ) ^ r * 2 ^ (n - 2 * r) /
              ((r.factorial : ℝ) * (((n - 2 * r + k).factorial : ℕ) : ℝ))) *
            qBernsteinType (n - 2 * r + k) k q y := by
  rw [aeval_physicistsHermite_eq_sum_range_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [qBernsteinType_add]
  have hr0 : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  have hmr0 : (((n - 2 * r).factorial : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - 2 * r))
  have hk0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hyk : (Real.qBracket q y) ^ k ≠ 0 := pow_ne_zero k hy
  have hfac := choose_add_div_add_factorial (n - 2 * r) k
  calc
    (-1 : ℝ) ^ r * ((n.factorial : ℝ) / ((r.factorial : ℝ) * ((n - 2 * r).factorial : ℝ))) *
        (2 * Real.qBracket q (1 - y)) ^ (n - 2 * r)
      = ((n.factorial : ℝ) * (k.factorial : ℝ) / (Real.qBracket q y) ^ k) *
          (((-1 : ℝ) ^ r * 2 ^ (n - 2 * r) / (r.factorial : ℝ)) *
            ((Real.qBracket q y) ^ k * (Real.qBracket q (1 - y)) ^ (n - 2 * r)) *
            (1 / ((k.factorial : ℝ) * ((n - 2 * r).factorial : ℝ)))) := by
        rw [mul_pow]
        field_simp [hr0, hmr0, hk0, hyk]
    _ = ((n.factorial : ℝ) * (k.factorial : ℝ) / (Real.qBracket q y) ^ k) *
          (((-1 : ℝ) ^ r * 2 ^ (n - 2 * r) /
              ((r.factorial : ℝ) * (((n - 2 * r + k).factorial : ℕ) : ℝ))) *
            (((n - 2 * r + k).choose k : ℝ) * (Real.qBracket q y) ^ k *
              (Real.qBracket q (1 - y)) ^ (n - 2 * r))) := by
        rw [← hfac]; ring

/-- Classical $q = 1$ specialization of the repaired Section 4, Theorem 3:
$H_n(1 - y) = \frac{n! \, k!}{y^k} \sum_{r=0}^{\lfloor n/2 \rfloor}
\frac{(-1)^r \, 2^{n-2r}}{r! \, (n - 2r + k)!} B_{k, n - 2r + k}(y)$ for $y \ne 0$. -/
theorem physicistsHermite_one_sub_eq_sum_classicalBernstein (n k : ℕ) {y : ℝ} (hy : y ≠ 0) :
    Polynomial.aeval (1 - y) (physicistsHermite n) =
      ((n.factorial : ℝ) * (k.factorial : ℝ) / y ^ k) *
        ∑ r ∈ Finset.range (n / 2 + 1),
          ((-1 : ℝ) ^ r * 2 ^ (n - 2 * r) /
              ((r.factorial : ℝ) * (((n - 2 * r + k).factorial : ℕ) : ℝ))) *
            classicalBernstein (n - 2 * r + k) k y := by
  have hyq : Real.qBracket 1 y ≠ 0 := by simpa [Real.qBracket_one_left] using hy
  simpa only [Real.qBracket_one_left, qBernsteinType_one_left] using
    physicistsHermite_qBracket_one_sub_eq_sum_qBernsteinType n k hyq

end HermiteIdentities

end Papers.arxiv_1001_3400
