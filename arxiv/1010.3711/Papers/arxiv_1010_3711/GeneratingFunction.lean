module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yilmaz Simsek, "Construction a new
   generating function of Bernstein type polynomials", arXiv:1010.3711 (v1),
   https://arxiv.org/abs/1010.3711, DOI: https://doi.org/10.1016/j.amc.2011.01.074. Original
   paper copyright (c) 2010 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Polynomial.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Papers.arxiv_1010_3711.Defs

import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Generating Function, Explicit Formula, and Bernstein-Type Operator

This module formalizes Section 2 of Yilmaz Simsek, *Construction a new generating function of
Bernstein type polynomials* (`arXiv:1010.3711v1`), establishing:
- the explicit closed form of $\mathfrak{S}_n(bs, x)$ (Theorem 1) and vanishing for $n < bs$,
- the complex exponential generating function series $\mathcal{F}(t, b, s : x) =
  \sum_{n=0}^{\infty} \mathfrak{S}_n(bs, x) t^n / n!$,
- the $s = 1$ reduction to the classical Bernstein polynomials `bernsteinPolynomial` / `bernstein`
  (Remarks 1),
- a compiling counterexample to the printed binomial-shift Corollary together with the repaired
  forward and backward binomial-shift identities,
- the partition-of-unity property of $\mathfrak{g}_n(j, x)$, identification of the operator
  $\mathbb{S}_n$ with Mathlib's `bernsteinApproximation`, and the evaluation $\mathbb{S}_n(x) = x$.

## Main declarations

- `Papers.arxiv_1010_3711.simsekPoly_eq_zero_of_lt`,
  `Papers.arxiv_1010_3711.simsekPoly_explicit`,
  `Papers.arxiv_1010_3711.simsekPoly_explicit_pos`,
  `Papers.arxiv_1010_3711.simsekPoly_eq_scale_bernsteinPolynomial`,
  `Papers.arxiv_1010_3711.simsekPolyShift_eq_scale_bernsteinInt`:
  closed-form expressions and canonical Bernstein polynomial bridges (Theorem 1)
- `Papers.arxiv_1010_3711.hasSum_shiftedGeneratingFun`,
  `Papers.arxiv_1010_3711.hasSum_generatingFun`:
  complex analytic exponential generating function expansion (Eq. (2.1))
- `Papers.arxiv_1010_3711.generatingFun_s_one`, `Papers.arxiv_1010_3711.simsekPoly_s_one`,
  `Papers.arxiv_1010_3711.simsekPoly_s_one_eq_bernstein`,
  `Papers.arxiv_1010_3711.hasSum_generatingFun_s_one`:
  classical $s = 1$ Bernstein specialization (Remarks 1)
- `Papers.arxiv_1010_3711.corollary_printed_counterexample`,
  `Papers.arxiv_1010_3711.simsekPoly_binomial_shift_add`,
  `Papers.arxiv_1010_3711.simsekPoly_binomial_shift_sub`:
  disproof of the printed Corollary 1 and repaired binomial-shift identities
- `Papers.arxiv_1010_3711.simsekNormalizedPoly_eq_bernsteinPolynomial`,
  `Papers.arxiv_1010_3711.simsekNormalizedBasis_eq_bernsteinPolynomial`,
  `Papers.arxiv_1010_3711.sum_simsekNormalizedBasis`,
  `Papers.arxiv_1010_3711.simsekBernsteinOperator_eq_bernsteinApproximation`,
  `Papers.arxiv_1010_3711.simsekBernsteinOperator_id_eq_sum_shifted`,
  `Papers.arxiv_1010_3711.simsekBernsteinOperator_id`:
  normalized basis $\mathfrak{g}_n$ and Bernstein-type operator $\mathbb{S}_n$ (Eq. (2.2))

## Source correspondence

- `main.tex` (`arXiv:1010.3711v1`), Section 2:
  - `main.tex:150-154` (Eq. (2.1)): `hasSum_generatingFun`, `simsekPoly_eq_zero_of_lt`
  - `main.tex:156-163` (first Remark 1): `generatingFun_s_one`, `hasSum_generatingFun_s_one`
  - `main.tex:168-179` (Theorem 1): `simsekPoly_explicit`, `simsekPoly_explicit_pos`
  - `main.tex:181-193` (second Remark 1): `simsekPoly_s_one`, `simsekPoly_s_one_eq_bernstein`
  - `main.tex:197-212` (Corollary 1): `corollary_printed_counterexample`,
    `simsekPoly_binomial_shift_add`, `simsekPoly_binomial_shift_sub`
  - `main.tex:214-242` (Eq. (2.2)): `simsekNormalizedPoly_eq_bernsteinPolynomial`,
    `sum_simsekNormalizedBasis`, `simsekBernsteinOperator_eq_bernsteinApproximation`,
    `simsekBernsteinOperator_id_eq_sum_shifted`, `simsekBernsteinOperator_id`

## Formalization notes

The printed Corollary 1 (`main.tex:197-212`) states
$\binom{n}{bs}\mathfrak{S}_{n-bs}(bs;x) = \binom{n+bs}{n}\mathfrak{S}_n(bs;x)$, which fails at
$b = s = 1, n = 2, x = 1/2$ (`corollary_printed_counterexample`). The amended shift identities
include the missing factor $(1 - x)^{bs}$ (`simsekPoly_binomial_shift_add`,
`simsekPoly_binomial_shift_sub`); see `Papers/arxiv_1010_3711/README.md`
(`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_1010_3711

open Finset

/-! ### 1. Coefficient extraction and closed-form formula -/

private lemma coeff_shiftedGeneratingPowerSeries_nat (b s k n : ℕ) (x : ℝ) :
    PowerSeries.coeff n (shiftedGeneratingPowerSeries b s (k : ℤ) x) =
      if k ≤ n then
        (2 : ℝ) ^ ((b : ℤ) * (1 - (s : ℤ))) * x ^ k / (k.factorial : ℝ) *
          ((1 - x) ^ (n - k) / ((n - k).factorial : ℝ))
      else 0 := by
  rw [shiftedGeneratingPowerSeries_natCast, mul_assoc, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_X_pow_mul']
  split_ifs with hkn
  · rw [PowerSeries.coeff_rescale, PowerSeries.coeff_exp, Algebra.algebraMap_eq_smul_one,
      Rat.smul_def]
    push_cast
    ring
  · rw [mul_zero]

/-- For $n < k$, the index-shifted Bernstein-type polynomial $\mathfrak{S}_n^{(b,s)}(k, x)$
vanishes identically. -/
theorem simsekPolyShift_eq_zero_of_lt {n b s k : ℕ} (h : n < k) (x : ℝ) :
    simsekPolyShift n b s (k : ℤ) x = 0 := by
  rw [simsekPolyShift_def, coeff_shiftedGeneratingPowerSeries_nat,
    ite_eq_right (not_le.mpr h), mul_zero]

/-- For $n < bs$, the Bernstein-type polynomial $\mathfrak{S}_n(bs, x)$ vanishes identically. -/
theorem simsekPoly_eq_zero_of_lt {n b s : ℕ} (h : n < b * s) (x : ℝ) :
    simsekPoly n b s x = 0 := by
  rw [← simsekPolyShift_mul, ← Nat.cast_mul]
  exact simsekPolyShift_eq_zero_of_lt h x

/-- Explicit closed form of the index-shifted Bernstein-type polynomial
$\mathfrak{S}_n^{(b,s)}(k, x)$ for $k \le n$. -/
theorem simsekPolyShift_explicit {n b s k : ℕ} (h : k ≤ n) (x : ℝ) :
    simsekPolyShift n b s (k : ℤ) x =
      (n.choose k : ℝ) * (x ^ k * (1 - x) ^ (n - k) / (2 : ℝ) ^ ((b : ℤ) * ((s : ℤ) - 1))) := by
  rw [simsekPolyShift_def, coeff_shiftedGeneratingPowerSeries_nat, ite_eq_left h]
  have hch : (n.choose k : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ) = (n.factorial : ℝ) :=
    mod_cast Nat.choose_mul_factorial_mul_factorial h
  have hk0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hnk0 : ((n - k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
  have h2ne : (2 : ℝ) ≠ 0 := by norm_num
  have h2pow : (2 : ℝ) ^ ((b : ℤ) * (1 - (s : ℤ))) =
      ((2 : ℝ) ^ ((b : ℤ) * ((s : ℤ) - 1)))⁻¹ := by
    rw [← zpow_neg]
    congr 1
    ring
  rw [h2pow, ← hch]
  have h2z : (2 : ℝ) ^ ((b : ℤ) * ((s : ℤ) - 1)) ≠ 0 := zpow_ne_zero _ h2ne
  field_simp [hk0, hnk0, h2z]

/-- Explicit closed form of $\mathfrak{S}_n(bs, x)$ for $n \ge bs$:
$\mathfrak{S}_n(bs, x) = \binom{n}{bs} \frac{x^{bs}(1 - x)^{n - bs}}{2^{b(s-1)}}$. -/
theorem simsekPoly_explicit {b n s : ℕ} (h : b * s ≤ n) (x : ℝ) :
    simsekPoly n b s x =
      (n.choose (b * s) : ℝ) *
        (x ^ (b * s) * (1 - x) ^ (n - b * s) / (2 : ℝ) ^ ((b : ℤ) * ((s : ℤ) - 1))) := by
  rw [← simsekPolyShift_mul, ← Nat.cast_mul]
  exact simsekPolyShift_explicit h x

/-- Natural-exponent closed form of $\mathfrak{S}_n(bs, x)$ for $s \ge 1$ and $n \ge bs$:
$\mathfrak{S}_n(bs, x) = \binom{n}{bs} \frac{x^{bs}(1 - x)^{n - bs}}{2^{b(s-1)}}$. -/
theorem simsekPoly_explicit_pos {b n s : ℕ} (hs : 1 ≤ s) (h : b * s ≤ n) (x : ℝ) :
    simsekPoly n b s x =
      (n.choose (b * s) : ℝ) *
        (x ^ (b * s) * (1 - x) ^ (n - b * s) / (2 : ℝ) ^ (b * (s - 1))) := by
  rw [simsekPoly_explicit h x]
  have hexp : ((b : ℤ) * ((s : ℤ) - 1)) = ((b * (s - 1) : ℕ) : ℤ) := by
    rw [Nat.cast_mul, Nat.cast_sub hs, Nat.cast_one]
  rw [hexp, zpow_natCast]

/-- Canonical bridge expressing `simsekPolyShift` as a constant multiple of the integer-indexed
Bernstein polynomial `Polynomial.bernsteinInt`. -/
theorem simsekPolyShift_eq_scale_bernsteinInt (n b s : ℕ) (k : ℤ) (x : ℝ) :
    simsekPolyShift n b s k x =
      (2 : ℝ) ^ ((b : ℤ) * (1 - (s : ℤ))) * (Polynomial.bernsteinInt ℝ n k).eval x := by
  by_cases hk : k < 0
  · rw [simsekPolyShift_of_neg n b s hk, Polynomial.bernsteinInt_of_neg ℝ n hk,
      Polynomial.eval_zero, mul_zero]
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hk)
    rw [Polynomial.bernsteinInt_natCast]
    by_cases hmn : m ≤ n
    · rw [simsekPolyShift_explicit hmn x, bernsteinPolynomial, Polynomial.eval_mul,
        Polynomial.eval_mul, Polynomial.eval_natCast, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X]
      have h2pow : (2 : ℝ) ^ ((b : ℤ) * (1 - (s : ℤ))) =
          ((2 : ℝ) ^ ((b : ℤ) * ((s : ℤ) - 1)))⁻¹ := by
        rw [← zpow_neg]; congr 1; ring
      rw [h2pow]
      ring
    · have hlt : n < m := not_le.mp hmn
      rw [simsekPolyShift_eq_zero_of_lt hlt, bernsteinPolynomial.eq_zero_of_lt ℝ hlt,
        Polynomial.eval_zero, mul_zero]

/-- Canonical bridge expressing `simsekPoly` as a constant multiple of Mathlib's
`bernsteinPolynomial`. -/
theorem simsekPoly_eq_scale_bernsteinPolynomial (n b s : ℕ) (x : ℝ) :
    simsekPoly n b s x =
      (2 : ℝ) ^ ((b : ℤ) * (1 - (s : ℤ))) * (bernsteinPolynomial ℝ n (b * s)).eval x := by
  rw [← simsekPolyShift_mul, ← Nat.cast_mul, simsekPolyShift_eq_scale_bernsteinInt,
    Polynomial.bernsteinInt_natCast]

/-! ### 2. Complex exponential generating function expansion -/

/-- Complex exponential generating function expansion for the index-shifted polynomials
$\mathfrak{S}_n^{(b,s)}(k, x)$:
$\sum_{n=0}^{\infty} \mathfrak{S}_n^{(b,s)}(k, x) \frac{t^n}{n!} = \mathcal{F}_{b,s}(t, k; x)$. -/
theorem hasSum_shiftedGeneratingFun (t : ℂ) (b s : ℕ) (k : ℤ) (x : ℝ) :
    HasSum (fun n : ℕ ↦ (simsekPolyShift n b s k x : ℂ) * t ^ n / (n.factorial : ℂ))
      (shiftedGeneratingFun t b s k x) := by
  by_cases hk : k < 0
  · simp [simsekPolyShift_of_neg, shiftedGeneratingFun_of_neg, hk, hasSum_zero]
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hk)
    rw [shiftedGeneratingFun_natCast]
    have hexp : HasSum (fun j : ℕ ↦ (t * (1 - (x : ℂ))) ^ j / (j.factorial : ℂ))
        (Complex.exp (t * (1 - (x : ℂ)))) := by
      simpa [Complex.exp_eq_exp_ℂ] using
        NormedSpace.expSeries_div_hasSum_exp (t * (1 - (x : ℂ)))
    set c : ℂ := (2 : ℂ) ^ ((b : ℤ) * (1 - (s : ℤ))) * (x : ℂ) ^ m * t ^ m / (m.factorial : ℂ)
    have hmul : HasSum
        (fun j : ℕ ↦ c * ((t * (1 - (x : ℂ))) ^ j / (j.factorial : ℂ)))
        (c * Complex.exp (t * (1 - (x : ℂ)))) := hexp.mul_left c
    have htarget : c * Complex.exp (t * (1 - (x : ℂ))) =
        (2 : ℂ) ^ ((b : ℤ) * (1 - (s : ℤ))) * (x : ℂ) ^ m * t ^ m *
          Complex.exp (t * (1 - (x : ℂ))) / (m.factorial : ℂ) := by
      simp only [c]; ring
    rw [← htarget]
    rw [← hasSum_nat_add_iff' m]
    have hinit : ∑ i ∈ Finset.range m,
        (simsekPolyShift i b s (m : ℤ) x : ℂ) * t ^ i / (i.factorial : ℂ) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [simsekPolyShift_eq_zero_of_lt (Finset.mem_range.mp hi)]
      simp
    rw [hinit, sub_zero]
    refine hmul.congr_fun fun j ↦ ?_
    have hle : m ≤ j + m := Nat.le_add_left m j
    rw [simsekPolyShift_explicit hle x, Nat.add_sub_cancel]
    have hch : ((j + m).choose m : ℂ) * (m.factorial : ℂ) * (j.factorial : ℂ) =
        ((j + m).factorial : ℂ) := by
      have := Nat.choose_mul_factorial_mul_factorial hle
      rw [Nat.add_sub_cancel] at this
      exact mod_cast this
    have h2ne : (2 : ℂ) ≠ 0 := by norm_num
    have h2inv : ((2 : ℂ) ^ ((b : ℤ) * ((s : ℤ) - 1)))⁻¹ =
        (2 : ℂ) ^ ((b : ℤ) * (1 - (s : ℤ))) := by
      rw [← zpow_neg]; congr 1; ring
    have hm0 : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hj0 : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    have hjm0 : ((j + m).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (j + m))
    have h2z : (2 : ℂ) ^ ((b : ℤ) * ((s : ℤ) - 1)) ≠ 0 := zpow_ne_zero _ h2ne
    simp only [c]
    push_cast
    rw [mul_pow, pow_add, ← h2inv]
    field_simp [hm0, hj0, hjm0, h2z]
    rw [← hch]
    ring

/-- Complex exponential generating function expansion for the Bernstein-type polynomials
$\mathfrak{S}_n(bs, x)$:
$\sum_{n=0}^{\infty} \mathfrak{S}_n(bs, x) \frac{t^n}{n!} = \mathcal{F}(t, b, s : x)$. -/
theorem hasSum_generatingFun (t : ℂ) (b s : ℕ) (x : ℝ) :
    HasSum (fun n : ℕ ↦ (simsekPoly n b s x : ℂ) * t ^ n / (n.factorial : ℂ))
      (generatingFun t b s x) := by
  have h := hasSum_shiftedGeneratingFun t b s ((b * s : ℕ) : ℤ) x
  rw [shiftedGeneratingFun_mul] at h
  refine h.congr_fun fun n ↦ ?_
  rw [Nat.cast_mul, simsekPolyShift_mul]

/-! ### 3. Reduction to classical Bernstein polynomials at $s = 1$ -/

/-- At $s = 1$, the generating function $\mathcal{F}(t, b, 1 : x)$ reduces to the classical
Bernstein generating function $\frac{(xt)^b e^{t(1-x)}}{b!}$. -/
theorem generatingFun_s_one (t : ℂ) (b : ℕ) (x : ℝ) :
    generatingFun t b 1 x =
      ((x : ℂ) * t) ^ b * Complex.exp (t * (1 - (x : ℂ))) / (b.factorial : ℂ) := by
  rw [generatingFun_def, mul_one, mul_pow, div_pow]
  have h2 : (2 : ℂ) ^ b ≠ 0 := pow_ne_zero b (by norm_num)
  field_simp [h2]

/-- At $s = 1$, $\mathfrak{S}_n(b, x)$ equals the classical Bernstein basis polynomial
`bernsteinPolynomial ℝ n b` evaluated at $x$. -/
theorem simsekPoly_s_one (n b : ℕ) (x : ℝ) :
    simsekPoly n b 1 x = (bernsteinPolynomial ℝ n b).eval x := by
  rw [simsekPoly_eq_scale_bernsteinPolynomial, mul_one]
  norm_num

/-- On the unit interval $I = [0, 1]$, $\mathfrak{S}_n(b, x)$ coincides with Mathlib's continuous
Bernstein basis function `bernstein n b x`. -/
theorem simsekPoly_s_one_eq_bernstein (n b : ℕ) (x : unitInterval) :
    simsekPoly n b 1 (x : ℝ) = bernstein n b x := by
  rw [simsekPoly_s_one, bernstein_apply, bernsteinPolynomial, Polynomial.eval_mul,
    Polynomial.eval_mul, Polynomial.eval_natCast, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X]

/-- Classical Bernstein exponential generating function obtained at $s = 1$ from
`hasSum_generatingFun`. -/
theorem hasSum_generatingFun_s_one (t : ℂ) (b : ℕ) (x : ℝ) :
    HasSum
      (fun n : ℕ ↦ (((bernsteinPolynomial ℝ n b).eval x : ℝ) : ℂ) * t ^ n / (n.factorial : ℂ))
      (((x : ℂ) * t) ^ b * Complex.exp (t * (1 - (x : ℂ))) / (b.factorial : ℂ)) := by
  have h := hasSum_generatingFun t b 1 x
  rw [generatingFun_s_one] at h
  refine h.congr_fun fun n ↦ ?_
  rw [simsekPoly_s_one]

/-! ### 4. Binomial-shift counterexample and repaired identities -/

/-- Counterexample to the unscaled binomial-shift identity
$\binom{n}{bs}\mathfrak{S}_{n-bs}(bs; x) = \binom{n+bs}{n}\mathfrak{S}_n(bs; x)$: at $b = s = 1$,
$n = 2 \ge bs$, and $x = 1/2 \in [0, 1]$, the left-hand side equals $1$ whereas the right-hand
side equals $3/2$. -/
theorem corollary_printed_counterexample :
    ((2 : ℕ).choose (1 * 1) : ℝ) * simsekPoly (2 - 1 * 1) 1 1 (1 / 2) ≠
      ((2 + 1 * 1).choose 2 : ℝ) * simsekPoly 2 1 1 (1 / 2) := by
  rw [simsekPoly_explicit (by decide : 1 * 1 ≤ 2 - 1 * 1),
    simsekPoly_explicit (by decide : 1 * 1 ≤ 2)]
  norm_num

/-- Forward binomial-shift identity for $\mathfrak{S}_n(bs, x)$:
$\binom{n}{bs}\mathfrak{S}_{n + bs}(bs, x) = \binom{n + bs}{n}(1 - x)^{bs}\mathfrak{S}_n(bs, x)$
for all $b, n, s \in \mathbb{N}$ and $x \in \mathbb{R}$. -/
theorem simsekPoly_binomial_shift_add (b n s : ℕ) (x : ℝ) :
    (n.choose (b * s) : ℝ) * simsekPoly (n + b * s) b s x =
      ((n + b * s).choose n : ℝ) * (1 - x) ^ (b * s) * simsekPoly n b s x := by
  by_cases h : b * s ≤ n
  · rw [simsekPoly_explicit (Nat.le_add_left (b * s) n) x, simsekPoly_explicit h x,
      Nat.add_sub_cancel, Nat.choose_symm_add]
    have hpow : (1 - x) ^ n = (1 - x) ^ (b * s) * (1 - x) ^ (n - b * s) := by
      rw [← pow_add, Nat.add_sub_of_le h]
    rw [hpow]
    ring
  · have hlt : n < b * s := not_le.mp h
    rw [Nat.choose_eq_zero_of_lt hlt, simsekPoly_eq_zero_of_lt hlt]
    simp

/-- Backward binomial-shift identity for $\mathfrak{S}_n(bs, x)$: for $n \ge bs$,
$\binom{n}{bs}(1 - x)^{bs}\mathfrak{S}_{n - bs}(bs, x) =
\binom{n - bs}{bs}\mathfrak{S}_n(bs, x)$. -/
theorem simsekPoly_binomial_shift_sub {b n s : ℕ} (h : b * s ≤ n) (x : ℝ) :
    (n.choose (b * s) : ℝ) * (1 - x) ^ (b * s) * simsekPoly (n - b * s) b s x =
      ((n - b * s).choose (b * s) : ℝ) * simsekPoly n b s x := by
  have hadd := simsekPoly_binomial_shift_add b (n - b * s) s x
  rw [Nat.sub_add_cancel h, Nat.choose_symm h] at hadd
  linarith

/-! ### 5. Normalized polynomials $\mathfrak{g}_n$ and Bernstein-type operator $\mathbb{S}_n$ -/

/-- The normalized Bernstein-type polynomial
$\mathfrak{g}_n(bs, x) = 2^{b(s-1)}\mathfrak{S}_n(bs, x)$
equals the classical Bernstein basis polynomial $B_n(bs, x)$. -/
theorem simsekNormalizedPoly_eq_bernsteinPolynomial (n b s : ℕ) (x : ℝ) :
    simsekNormalizedPoly n b s x = (bernsteinPolynomial ℝ n (b * s)).eval x := by
  rw [simsekNormalizedPoly_def, simsekPoly_eq_scale_bernsteinPolynomial, ← mul_assoc]
  have h2 : (2 : ℝ) ≠ 0 := by norm_num
  rw [← zpow_add₀ h2]
  have hexp : (b : ℤ) * ((s : ℤ) - 1) + (b : ℤ) * (1 - (s : ℤ)) = 0 := by ring
  rw [hexp, zpow_zero, one_mul]

/-- The single-index normalized polynomial $\mathfrak{g}_n(j, x)$ coincides with
`(bernsteinPolynomial ℝ n j).eval x`. -/
theorem simsekNormalizedBasis_eq_bernsteinPolynomial (n j : ℕ) (x : ℝ) :
    simsekNormalizedBasis n j x = (bernsteinPolynomial ℝ n j).eval x := by
  rw [simsekNormalizedBasis_def, simsekNormalizedPoly_eq_bernsteinPolynomial, mul_one]

/-- The normalized polynomial $\mathfrak{g}_n(bs, x)$ depends only on the product $j = bs$. -/
theorem simsekNormalizedPoly_eq_basis (n b s : ℕ) (x : ℝ) :
    simsekNormalizedPoly n b s x = simsekNormalizedBasis n (b * s) x := by
  rw [simsekNormalizedPoly_eq_bernsteinPolynomial, simsekNormalizedBasis_eq_bernsteinPolynomial]

/-- Partition of unity for the normalized Bernstein-type polynomials:
$\sum_{j=0}^n \mathfrak{g}_n(j, x) = 1$. -/
theorem sum_simsekNormalizedBasis (n : ℕ) (x : ℝ) :
    ∑ j ∈ Finset.range (n + 1), simsekNormalizedBasis n j x = 1 := by
  simp_rw [simsekNormalizedBasis_eq_bernsteinPolynomial, ← Polynomial.coe_evalRingHom]
  rw [← map_sum, bernsteinPolynomial.sum, map_one]

/-- For $n \ge 1$ and $f \in C([0, 1], \mathbb{R})$, the unified Bernstein-type operator
$\mathbb{S}_n$ agrees with Mathlib's `bernsteinApproximation`. -/
theorem simsekBernsteinOperator_eq_bernsteinApproximation {n : ℕ} (hn : n ≠ 0)
    (f : C(unitInterval, ℝ)) (x : unitInterval) :
    simsekBernsteinOperator n
        (fun t ↦ if h : t ∈ Set.Icc (0 : ℝ) 1 then f ⟨t, h⟩ else 0) (x : ℝ) =
      bernsteinApproximation n f x := by
  rw [simsekBernsteinOperator_def, bernsteinApproximation.apply, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hle : (k : ℕ) ≤ n := Nat.lt_succ_iff.mp k.isLt
  have hmem : ((k : ℕ) : ℝ) / (n : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · positivity
    · exact (div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))).mpr (Nat.cast_le.mpr hle)
  have hz : (⟨((k : ℕ) : ℝ) / (n : ℝ), hmem⟩ : unitInterval) = bernstein.z k := by
    ext
    simp [bernstein.z]
  rw [dite_eq_left hmem, hz, simsekNormalizedBasis_eq_bernsteinPolynomial, smul_eq_mul, mul_comm,
    bernstein_apply, bernsteinPolynomial, Polynomial.eval_mul, Polynomial.eval_mul,
    Polynomial.eval_natCast, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_pow,
    Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X]

/-- Evaluating $\mathbb{S}_n$ on the identity function yields the shifted Bernstein sum
$\mathbb{S}_n(\mathrm{id})(x) = x \sum_{j=0}^n \mathfrak{g}_{n-1}(j - 1, x)$ for $n \ge 1$. -/
theorem simsekBernsteinOperator_id_eq_sum_shifted {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    simsekBernsteinOperator n (fun t ↦ t) x =
      x * ∑ j ∈ Finset.range (n + 1),
        (Polynomial.bernsteinInt ℝ (n - 1) ((j : ℤ) - 1)).eval x := by
  rw [simsekBernsteinOperator_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rcases j with _ | j
  · simp [Polynomial.bernsteinInt_of_neg]
  · have hsub : (((j + 1 : ℕ) : ℤ) - 1) = (j : ℤ) := by push_cast; ring
    rw [hsub, Polynomial.bernsteinInt_natCast, simsekNormalizedBasis_eq_bernsteinPolynomial]
    have hmul := congrArg (Polynomial.eval x)
      (Polynomial.mul_X_bernsteinPolynomial ℝ (n - 1) j)
    have hn_eq : n - 1 + 1 = n := Nat.sub_add_cancel hn
    rw [hn_eq] at hmul
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_natCast,
      Polynomial.eval_one, Polynomial.eval_X] at hmul
    have hncast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
      have : (n - 1 : ℕ) + 1 = n := hn_eq
      exact_mod_cast this
    rw [hncast] at hmul
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hmul' : (j + 1 : ℝ) * (bernsteinPolynomial ℝ n (j + 1)).eval x =
        (n : ℝ) * x * (bernsteinPolynomial ℝ (n - 1) j).eval x := hmul.symm
    push_cast
    calc
      ((j : ℝ) + 1) / (n : ℝ) * (bernsteinPolynomial ℝ n (j + 1)).eval x
        = (((j : ℝ) + 1) * (bernsteinPolynomial ℝ n (j + 1)).eval x) / (n : ℝ) := by ring
      _ = ((n : ℝ) * x * (bernsteinPolynomial ℝ (n - 1) j).eval x) / (n : ℝ) := by rw [hmul']
      _ = x * (bernsteinPolynomial ℝ (n - 1) j).eval x := by field_simp [hn0]

/-- The unified Bernstein-type operator reproduces linear functions:
$\mathbb{S}_n(\mathrm{id})(x) = x$ for every $n \ge 1$. -/
theorem simsekBernsteinOperator_id {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    simsekBernsteinOperator n (fun t ↦ t) x = x := by
  rw [simsekBernsteinOperator_id_eq_sum_shifted hn x, Finset.sum_range_succ']
  have hzero : (Polynomial.bernsteinInt ℝ (n - 1) (((0 : ℕ) : ℤ) - 1)).eval x = 0 := by
    rw [Nat.cast_zero, zero_sub, Polynomial.bernsteinInt_of_neg ℝ (n - 1) (by decide),
      Polynomial.eval_zero]
  rw [hzero, add_zero]
  have hsum : ∑ k ∈ Finset.range n,
      (Polynomial.bernsteinInt ℝ (n - 1) (((k + 1 : ℕ) : ℤ) - 1)).eval x = 1 := by
    have heq : ∑ k ∈ Finset.range n,
        (Polynomial.bernsteinInt ℝ (n - 1) (((k + 1 : ℕ) : ℤ) - 1)).eval x =
        ∑ k ∈ Finset.range (n - 1 + 1), (bernsteinPolynomial ℝ (n - 1) k).eval x := by
      rw [Nat.sub_add_cancel hn]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hsub : (((k + 1 : ℕ) : ℤ) - 1) = (k : ℤ) := by push_cast; ring
      rw [hsub, Polynomial.bernsteinInt_natCast]
    rw [heq]
    simp_rw [← Polynomial.coe_evalRingHom]
    rw [← map_sum, bernsteinPolynomial.sum, map_one]
  rw [hsum, mul_one]

end Papers.arxiv_1010_3711

end
