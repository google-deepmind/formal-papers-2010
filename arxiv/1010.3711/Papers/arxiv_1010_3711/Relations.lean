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
public import PaperLib.Combinatorics.Enumerative.StirlingGenerating
public import PaperLib.NumberTheory.BernoulliPolynomial.HigherOrderBernoulli
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Papers.arxiv_1010_3711.Defs
public import Papers.arxiv_1010_3711.GeneratingFunction

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.NumberTheory.Bernoulli

/-!
# Fundamental Relations of the Bernstein-Type Polynomials

This module formalizes Section 3 of Yilmaz Simsek, *Construction a new generating function of
Bernstein type polynomials* (`arXiv:1010.3711v1`), establishing:
- the partial derivative with respect to $x$ of the generating function and the derivative
  identity for $\mathfrak{S}_n(bs, x)$, together with a counterexample to the printed index typo
  and a witness that $\mathfrak{S}_n(bs, x)$ depends on the pair $(b, s)$ rather than only $bs$,
- the partial derivative with respect to $t$ of the generating function and the Pascal-type
  recurrence relation for $\mathfrak{S}_n(bs, x)$, together with integer-degree ($m = 0$) and
  positive-parameter ($b = 1, s = 2, n = 2$) boundary/notation counterexamples,
- the $s = 1$ reduction to the classical Bernstein recurrence and derivative formulas,
- the umbral/formal power series inversion identity, its alternating binomial sum relations, and a
  counterexample to the printed lower summation limit $j = bs + 1$,
- the generating series factorization and convolution identity expressing $\mathfrak{S}_n(bs, x)$
  in terms of Stirling numbers of the second kind and higher-order Bernoulli polynomials,
- the iterated derivative formula and Cauchy circle integral representation of
  $\mathfrak{S}_n(bs, x)$, together with a counterexample to the printed extra $1/\Gamma(bs+1)$
  factor.

## Main declarations

- `Papers.arxiv_1010_3711.hasDerivAt_shiftedGeneratingFun_x`,
  `Papers.arxiv_1010_3711.hasDerivAt_generatingFun_x`,
  `Papers.arxiv_1010_3711.hasDerivAt_simsekPolyShift`,
  `Papers.arxiv_1010_3711.hasDerivAt_simsekPoly`,
  `Papers.arxiv_1010_3711.deriv_simsekPoly`,
  `Papers.arxiv_1010_3711.theorem2_printed_counterexample`,
  `Papers.arxiv_1010_3711.simsekPoly_depends_on_pair_not_product`:
  $x$-differentiation of the generating function and derivative formula (Theorem 2, Eq. (3.1))
- `Papers.arxiv_1010_3711.hasDerivAt_shiftedGeneratingFun_t`,
  `Papers.arxiv_1010_3711.hasDerivAt_generatingFun_t`,
  `Papers.arxiv_1010_3711.simsekPolyShift_recurrence`,
  `Papers.arxiv_1010_3711.simsekPoly_recurrence`,
  `Papers.arxiv_1010_3711.simsekPoly_recurrence_pos`,
  `Papers.arxiv_1010_3711.theorem3_zero_counterexample`,
  `Papers.arxiv_1010_3711.theorem3_unshifted_counterexample`:
  $t$-differentiation and recurrence relation (Theorem 3, Eq. (3.2))
- `Papers.arxiv_1010_3711.bernstein_recurrence_of_s_one`,
  `Papers.arxiv_1010_3711.bernstein_deriv_of_s_one`:
  classical $s = 1$ Bernstein recurrence and derivative specializations (Remark 3)
- `Papers.arxiv_1010_3711.exp_neg_mul_generatingPowerSeries`,
  `Papers.arxiv_1010_3711.sum_choose_alternating_simsekPoly_eq`,
  `Papers.arxiv_1010_3711.sum_choose_alternating_simsekPoly_eq_zero`,
  `Papers.arxiv_1010_3711.theorem4_printed_counterexample`:
  umbral power series inversion and alternating binomial sums (Theorem 4)
- `Papers.arxiv_1010_3711.generatingPowerSeries_eq_mul_stirling_higherOrderBernoulli`,
  `Papers.arxiv_1010_3711.simsekPoly_eq_sum_stirlingSecond_higherOrderBernoulli`:
  Stirling--higher-order Bernoulli factorization and convolution formula (Theorem 5)
- `Papers.arxiv_1010_3711.simsekPoly_eq_iteratedDeriv_generatingFun`,
  `Papers.arxiv_1010_3711.simsekPoly_eq_circleIntegral`,
  `Papers.arxiv_1010_3711.contour_printed_counterexample`:
  iterated derivative extraction and Cauchy contour integral representation

## Source correspondence

- `main.tex` (`arXiv:1010.3711v1`), Section 3 (`main.tex:244-381`):
  - `main.tex:250-274` (Theorem 2, Eq. (3.1)): derivative identity and counterexamples
  - `main.tex:276-286` (Theorem 3, Eq. (3.2)): recurrence relation and boundary/notation
    counterexamples
  - `main.tex:288-297`: Remark 3
  - `main.tex:299-326`: Theorem 4 and counterexample
  - `main.tex:328-371`: Theorem 5
  - `main.tex:373-380`: Cauchy contour integral representation and counterexample

## Formalization notes

Four printed discrepancies in Section 3 are documented in `Papers/arxiv_1010_3711/README.md`
(`## Formalization Notes`) and witnessed by compiling counterexamples here:
1. Theorem 2, Eq. (3.1) prints $\mathfrak{S}_n(bs, x)$ instead of $\mathfrak{S}_{n-1}(bs, x)$
   (`theorem2_printed_counterexample`).
2. Theorem 3, Eq. (3.2) requires $n \ge 1$ when $b, n, s$ are relaxed to $\mathbb{N}$
   (`theorem3_zero_counterexample`, stated on `simsekPolyInt` with zero $\mathbb{N}$-underflow),
   and requires keeping the scaling factor $2^{b(1-s)}$ fixed on $\mathfrak{S}_{n-1}(bs - 1, x)$
   (`theorem3_unshifted_counterexample`).
3. Theorem 4 prints the lower limit $j = bs + 1$ instead of $j = bs$ for $n > bs$
   (`theorem4_printed_counterexample`).
4. The contour integral prints an extraneous factor $1 / \Gamma(k + 1)$ with $k = bs$
   (`contour_printed_counterexample`).
-/

public section

namespace Papers.arxiv_1010_3711

open Finset

/-! ### 1. Derivative formulas -/

private lemma hasDerivAt_ofReal_id (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (y : ℂ)) (1 : ℂ) x := by
  have h := Complex.ofRealCLM.hasDerivAt (x := x)
  have heq : (⇑Complex.ofRealCLM : ℝ → ℂ) = fun y : ℝ ↦ (y : ℂ) := by
    ext y
    exact Complex.ofRealCLM_apply y
  rw [heq] at h
  simpa using h

private lemma hasDerivAt_ofReal_comp_mul_sub (t : ℂ) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Complex.exp (t * (1 - (y : ℂ))))
      (-t * Complex.exp (t * (1 - (x : ℂ)))) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ (y : ℂ)) (1 : ℂ) x := hasDerivAt_ofReal_id x
  have h2 : HasDerivAt (fun y : ℝ ↦ t * (1 - (y : ℂ))) (-t) x := by
    have hsub : HasDerivAt (fun y : ℝ ↦ (1 : ℂ) - (y : ℂ)) (-1 : ℂ) x := by
      simpa using (hasDerivAt_const x (1 : ℂ)).fun_sub h1
    simpa using hsub.const_mul t
  have hexp : HasDerivAt (fun y : ℝ ↦ Complex.exp (t * (1 - (y : ℂ))))
      (Complex.exp (t * (1 - (x : ℂ))) * (-t)) x :=
    (Complex.hasDerivAt_exp (t * (1 - (x : ℂ)))).comp x h2
  simpa [mul_comm] using hexp

/-- Partial derivative with respect to $x$ of the index-shifted generating function
$\mathcal{F}_{b,s}(t, k; x)$. -/
theorem hasDerivAt_shiftedGeneratingFun_x (t : ℂ) (b s : ℕ) (k : ℤ) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ shiftedGeneratingFun t b s k y)
      (t * (shiftedGeneratingFun t b s (k - 1) x - shiftedGeneratingFun t b s k x)) x := by
  by_cases hk : k < 0
  · have hk1 : k - 1 < 0 := by omega
    have hfun : (fun y : ℝ ↦ shiftedGeneratingFun t b s k y) = fun _ ↦ (0 : ℂ) := by
      ext y
      exact shiftedGeneratingFun_of_neg t b s hk y
    rw [hfun, shiftedGeneratingFun_of_neg t b s hk1 x, shiftedGeneratingFun_of_neg t b s hk x]
    simpa using hasDerivAt_const x (0 : ℂ)
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hk)
    have hfun : (fun y : ℝ ↦ shiftedGeneratingFun t b s (m : ℤ) y) =
        fun y : ℝ ↦
          ((2 : ℂ) ^ ((b : ℤ) * (1 - (s : ℤ))) * t ^ m / (m.factorial : ℂ)) *
            ((y : ℂ) ^ m * Complex.exp (t * (1 - (y : ℂ)))) := by
      ext y
      rw [shiftedGeneratingFun_natCast]
      ring
    rw [hfun]
    have hof : HasDerivAt (fun y : ℝ ↦ (y : ℂ)) (1 : ℂ) x := hasDerivAt_ofReal_id x
    have hexp := hasDerivAt_ofReal_comp_mul_sub t x
    rcases m with _ | m
    · have hneg : ((0 : ℕ) : ℤ) - 1 < 0 := by omega
      have h0 :
          (fun y : ℝ ↦
            ((2 : ℂ) ^ ((b : ℤ) * (1 - (s : ℤ))) * t ^ 0 / ((0 : ℕ).factorial : ℂ)) *
              ((y : ℂ) ^ 0 * Complex.exp (t * (1 - (y : ℂ))))) =
            fun y : ℝ ↦
              ((2 : ℂ) ^ ((b : ℤ) * (1 - (s : ℤ))) * t ^ 0 / ((0 : ℕ).factorial : ℂ)) *
                Complex.exp (t * (1 - (y : ℂ))) := by
        ext y
        simp
      rw [h0]
      have hd := hexp.const_mul
        ((2 : ℂ) ^ ((b : ℤ) * (1 - (s : ℤ))) * t ^ 0 / ((0 : ℕ).factorial : ℂ))
      convert hd using 1
      rw [shiftedGeneratingFun_of_neg t b s hneg x, shiftedGeneratingFun_natCast]
      simp
      ring
    · have hpow : HasDerivAt (fun y : ℝ ↦ (y : ℂ) ^ (m + 1))
          (((m + 1 : ℕ) : ℂ) * (x : ℂ) ^ m) x := by
        simpa using hof.fun_pow (m + 1)
      have hprod := hpow.fun_mul hexp
      have hd := hprod.const_mul
        ((2 : ℂ) ^ ((b : ℤ) * (1 - (s : ℤ))) * t ^ (m + 1) / ((m + 1).factorial : ℂ))
      convert hd using 1
      have hsub : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by push_cast; ring
      rw [hsub, shiftedGeneratingFun_natCast, shiftedGeneratingFun_natCast]
      have hm1 : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      have hfac : (((m + 1).factorial : ℕ) : ℂ) = ((m + 1 : ℕ) : ℂ) * (m.factorial : ℂ) := by
        exact_mod_cast Nat.factorial_succ m
      have hmf : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      rw [hfac, pow_succ]
      field_simp [hm1, hmf]
      ring

/-- Partial derivative with respect to $x$ of the generating function $\mathcal{F}(t, b, s : x)$.
-/
theorem hasDerivAt_generatingFun_x (t : ℂ) (b s : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ generatingFun t b s y)
      (t * (shiftedGeneratingFun t b s ((b : ℤ) * (s : ℤ) - 1) x - generatingFun t b s x)) x := by
  have hfun : (fun y : ℝ ↦ generatingFun t b s y) =
      fun y : ℝ ↦ shiftedGeneratingFun t b s ((b * s : ℕ) : ℤ) y := by
    ext y
    exact (shiftedGeneratingFun_mul t b s y).symm
  rw [hfun]
  have hd := hasDerivAt_shiftedGeneratingFun_x t b s ((b * s : ℕ) : ℤ) x
  rw [shiftedGeneratingFun_mul, Nat.cast_mul] at hd
  simpa [Nat.cast_mul] using hd

/-- Derivative of the index-shifted Bernstein-type polynomial $\mathfrak{S}_n^{(b,s)}(k, x)$ with
respect to $x$. -/
theorem hasDerivAt_simsekPolyShift (n b s : ℕ) (k : ℤ) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ simsekPolyShift n b s k y)
      ((n : ℝ) * (simsekPolyShift (n - 1) b s (k - 1) x - simsekPolyShift (n - 1) b s k x))
      x := by
  have hfun : (fun y : ℝ ↦ simsekPolyShift n b s k y) =
      fun y : ℝ ↦
        (2 : ℝ) ^ ((b : ℤ) * (1 - (s : ℤ))) * (Polynomial.bernsteinInt ℝ n k).eval y := by
    ext y
    exact simsekPolyShift_eq_scale_bernsteinInt n b s k y
  rw [hfun]
  have hd : HasDerivAt
      (fun y : ℝ ↦ (2 : ℝ) ^ ((b : ℤ) * (1 - (s : ℤ))) * (Polynomial.bernsteinInt ℝ n k).eval y)
      ((2 : ℝ) ^ ((b : ℤ) * (1 - (s : ℤ))) *
        (Polynomial.bernsteinInt ℝ n k).derivative.eval x) x :=
    (Polynomial.hasDerivAt (Polynomial.bernsteinInt ℝ n k) x).const_mul _
  convert hd using 1
  rw [Polynomial.derivative_bernsteinInt, Polynomial.eval_mul, Polynomial.eval_natCast,
    Polynomial.eval_sub, simsekPolyShift_eq_scale_bernsteinInt,
    simsekPolyShift_eq_scale_bernsteinInt]
  ring

/-- Derivative of the Bernstein-type polynomial $\mathfrak{S}_n(bs, x)$ with respect to $x$. -/
theorem hasDerivAt_simsekPoly (n b s : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ simsekPoly n b s y)
      ((n : ℝ) *
        (simsekPolyShift (n - 1) b s ((b : ℤ) * (s : ℤ) - 1) x -
          simsekPoly (n - 1) b s x)) x := by
  have hfun : (fun y : ℝ ↦ simsekPoly n b s y) =
      fun y : ℝ ↦ simsekPolyShift n b s ((b : ℤ) * (s : ℤ)) y := by
    ext y
    exact (simsekPolyShift_mul n b s y).symm
  rw [hfun]
  simpa [simsekPolyShift_mul] using hasDerivAt_simsekPolyShift n b s ((b : ℤ) * (s : ℤ)) x

/-- Explicit `deriv` form of the derivative identity for $\mathfrak{S}_n(bs, x)$. -/
theorem deriv_simsekPoly (n b s : ℕ) (x : ℝ) :
    deriv (fun y : ℝ ↦ simsekPoly n b s y) x =
      (n : ℝ) *
        (simsekPolyShift (n - 1) b s ((b : ℤ) * (s : ℤ) - 1) x - simsekPoly (n - 1) b s x) :=
  (hasDerivAt_simsekPoly n b s x).deriv

/-- Counterexample showing that the printed derivative identity with $\mathfrak{S}_n(bs, x)$ in
the second term instead of $\mathfrak{S}_{n-1}(bs, x)$ fails at $n = 2, b = s = 1, x = 1$. -/
theorem theorem2_printed_counterexample :
    deriv (fun y : ℝ ↦ simsekPoly 2 1 1 y) 1 ≠
      (2 : ℝ) *
        (simsekPolyShift (2 - 1) 1 1 ((1 : ℤ) * 1 - 1) 1 - simsekPoly 2 1 1 1) := by
  rw [deriv_simsekPoly]
  have h0 : simsekPolyShift (2 - 1) 1 1 (((1 : ℕ) : ℤ) * ((1 : ℕ) : ℤ) - 1) 1 = 0 := by
    have hsub : (((1 : ℕ) : ℤ) * ((1 : ℕ) : ℤ) - 1) = ((0 : ℕ) : ℤ) := by norm_num
    rw [hsub, simsekPolyShift_explicit (by decide : 0 ≤ 2 - 1)]
    norm_num
  have h0' : simsekPolyShift (2 - 1) 1 1 ((1 : ℤ) * 1 - 1) 1 = 0 := by
    simpa using h0
  rw [h0, h0', simsekPoly_explicit (by decide : 1 * 1 ≤ 2 - 1),
    simsekPoly_explicit (by decide : 1 * 1 ≤ 2)]
  norm_num

/-- The polynomial $\mathfrak{S}_n(bs, x)$ depends on the individual parameters $(b, s)$ and not
merely on their product $bs$, witnessed by $(b, s) = (2, 3)$ versus $(3, 2)$ at $n = 6, x = 1$. -/
theorem simsekPoly_depends_on_pair_not_product :
    simsekPoly 6 2 3 1 ≠ simsekPoly 6 3 2 1 := by
  rw [simsekPoly_explicit (by decide : 2 * 3 ≤ 6),
    simsekPoly_explicit (by decide : 3 * 2 ≤ 6)]
  norm_num

/-! ### 2. Recurrence relations (Theorem 3, Eq. (3.2)) -/

/-- Partial derivative with respect to $t$ of the index-shifted generating function
$\mathcal{F}_{b,s}(t, k; x)$. -/
theorem hasDerivAt_shiftedGeneratingFun_t (t : ℂ) (b s : ℕ) (k : ℤ) (x : ℝ) :
    HasDerivAt (fun u : ℂ ↦ shiftedGeneratingFun u b s k x)
      ((x : ℂ) * shiftedGeneratingFun t b s (k - 1) x +
        (1 - (x : ℂ)) * shiftedGeneratingFun t b s k x) t := by
  by_cases hk : k < 0
  · have hk1 : k - 1 < 0 := by omega
    have hfun : (fun u : ℂ ↦ shiftedGeneratingFun u b s k x) = fun _ ↦ (0 : ℂ) := by
      ext u
      exact shiftedGeneratingFun_of_neg u b s hk x
    rw [hfun, shiftedGeneratingFun_of_neg t b s hk1 x, shiftedGeneratingFun_of_neg t b s hk x]
    simpa using hasDerivAt_const t (0 : ℂ)
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hk)
    have hfun : (fun u : ℂ ↦ shiftedGeneratingFun u b s (m : ℤ) x) =
        fun u : ℂ ↦
          ((2 : ℂ) ^ ((b : ℤ) * (1 - (s : ℤ))) * (x : ℂ) ^ m / (m.factorial : ℂ)) *
            (u ^ m * Complex.exp (u * (1 - (x : ℂ)))) := by
      ext u
      rw [shiftedGeneratingFun_natCast]
      ring
    rw [hfun]
    have hexp : HasDerivAt (fun u : ℂ ↦ Complex.exp (u * (1 - (x : ℂ))))
        ((1 - (x : ℂ)) * Complex.exp (t * (1 - (x : ℂ)))) t := by
      have hlin : HasDerivAt (fun u : ℂ ↦ u * (1 - (x : ℂ))) (1 - (x : ℂ)) t := by
        simpa using (hasDerivAt_id t).mul_const (1 - (x : ℂ))
      have hcexp : HasDerivAt (fun u : ℂ ↦ Complex.exp (u * (1 - (x : ℂ))))
          (Complex.exp (t * (1 - (x : ℂ))) * (1 - (x : ℂ))) t :=
        (Complex.hasDerivAt_exp (t * (1 - (x : ℂ)))).comp t hlin
      simpa [mul_comm] using hcexp
    rcases m with _ | m
    · have hneg : ((0 : ℕ) : ℤ) - 1 < 0 := by omega
      have h0 :
          (fun u : ℂ ↦
            ((2 : ℂ) ^ ((b : ℤ) * (1 - (s : ℤ))) * (x : ℂ) ^ 0 / ((0 : ℕ).factorial : ℂ)) *
              (u ^ 0 * Complex.exp (u * (1 - (x : ℂ))))) =
            fun u : ℂ ↦
              ((2 : ℂ) ^ ((b : ℤ) * (1 - (s : ℤ))) * (x : ℂ) ^ 0 / ((0 : ℕ).factorial : ℂ)) *
                Complex.exp (u * (1 - (x : ℂ))) := by
        ext u
        simp
      rw [h0]
      have hd := hexp.const_mul
        ((2 : ℂ) ^ ((b : ℤ) * (1 - (s : ℤ))) * (x : ℂ) ^ 0 / ((0 : ℕ).factorial : ℂ))
      convert hd using 1
      rw [shiftedGeneratingFun_of_neg t b s hneg x, shiftedGeneratingFun_natCast]
      simp
      ring
    · have hpow : HasDerivAt (fun u : ℂ ↦ u ^ (m + 1)) (((m + 1 : ℕ) : ℂ) * t ^ m) t := by
        simpa using (hasDerivAt_id t).fun_pow (m + 1)
      have hprod := hpow.fun_mul hexp
      have hd := hprod.const_mul
        ((2 : ℂ) ^ ((b : ℤ) * (1 - (s : ℤ))) * (x : ℂ) ^ (m + 1) / ((m + 1).factorial : ℂ))
      convert hd using 1
      have hsub : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by push_cast; ring
      rw [hsub, shiftedGeneratingFun_natCast, shiftedGeneratingFun_natCast]
      have hm1 : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      have hfac : (((m + 1).factorial : ℕ) : ℂ) = ((m + 1 : ℕ) : ℂ) * (m.factorial : ℂ) := by
        exact_mod_cast Nat.factorial_succ m
      have hmf : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      rw [hfac, pow_succ]
      field_simp [hm1, hmf]

/-- Partial derivative with respect to $t$ of the generating function $\mathcal{F}(t, b, s : x)$.
-/
theorem hasDerivAt_generatingFun_t (t : ℂ) (b s : ℕ) (x : ℝ) :
    HasDerivAt (fun u : ℂ ↦ generatingFun u b s x)
      ((x : ℂ) * shiftedGeneratingFun t b s ((b : ℤ) * (s : ℤ) - 1) x +
        (1 - (x : ℂ)) * generatingFun t b s x) t := by
  have hfun : (fun u : ℂ ↦ generatingFun u b s x) =
      fun u : ℂ ↦ shiftedGeneratingFun u b s ((b * s : ℕ) : ℤ) x := by
    ext u
    exact (shiftedGeneratingFun_mul u b s x).symm
  rw [hfun]
  have hd := hasDerivAt_shiftedGeneratingFun_t t b s ((b * s : ℕ) : ℤ) x
  rw [shiftedGeneratingFun_mul, Nat.cast_mul] at hd
  simpa [Nat.cast_mul] using hd

/-- Pascal-type recurrence relation for the index-shifted Bernstein-type polynomials
$\mathfrak{S}_n^{(b,s)}(k, x)$ for $n \ge 1$. -/
theorem simsekPolyShift_recurrence {n : ℕ} (hn : 1 ≤ n) (b s : ℕ) (k : ℤ) (x : ℝ) :
    simsekPolyShift n b s k x =
      x * simsekPolyShift (n - 1) b s (k - 1) x + (1 - x) * simsekPolyShift (n - 1) b s k x := by
  rw [simsekPolyShift_eq_scale_bernsteinInt, simsekPolyShift_eq_scale_bernsteinInt,
    simsekPolyShift_eq_scale_bernsteinInt, Polynomial.bernsteinInt_eq_pascal ℝ hn k]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
    Polynomial.eval_X]
  ring

/-- Pascal-type recurrence relation for $\mathfrak{S}_n(bs, x)$ for every $n \ge 1$. -/
theorem simsekPoly_recurrence {n : ℕ} (hn : 1 ≤ n) (b s : ℕ) (x : ℝ) :
    simsekPoly n b s x =
      x * simsekPolyShift (n - 1) b s ((b : ℤ) * (s : ℤ) - 1) x +
        (1 - x) * simsekPoly (n - 1) b s x := by
  have h := simsekPolyShift_recurrence hn b s ((b : ℤ) * (s : ℤ)) x
  simpa [simsekPolyShift_mul] using h

/-- Positive-parameter form of the recurrence relation: if $b \ge 1$, $s \ge 1$, and $bs \le n$,
then $n \ge 1$ and the recurrence holds. -/
theorem simsekPoly_recurrence_pos {b n s : ℕ} (hb : 1 ≤ b) (hs : 1 ≤ s) (h : b * s ≤ n) (x : ℝ) :
    simsekPoly n b s x =
      x * simsekPolyShift (n - 1) b s ((b : ℤ) * (s : ℤ) - 1) x +
        (1 - x) * simsekPoly (n - 1) b s x :=
  simsekPoly_recurrence (le_trans (Nat.mul_pos hb hs) h) b s x

/-- Boundary counterexample on the integer-degree zero-extension `simsekPolyInt`: at $m = 0$ and
$b = s = 0$ (where $m \ge bs$ holds), the left-hand side equals $1$ whereas both degree-$(-1)$
terms on the right-hand side vanish for every $x \in \mathbb{R}$. -/
theorem theorem3_zero_counterexample (x : ℝ) :
    simsekPolyInt 0 0 0 0 x ≠
      x * simsekPolyInt (0 - 1) 0 0 (0 - 1) x + (1 - x) * simsekPolyInt (0 - 1) 0 0 0 x := by
  have hm : (0 : ℤ) - 1 < 0 := by norm_num
  have h0 : (0 : ℤ) = ((0 : ℕ) : ℤ) := rfl
  rw [simsekPolyInt_of_neg hm, simsekPolyInt_of_neg hm, h0, simsekPolyInt_natCast,
    simsekPolyShift_explicit (by decide : 0 ≤ 0)]
  norm_num

/-- Positive-parameter counterexample showing that in the recurrence at $b = 1, s = 2, n = 2,
x = 1/2$, the shifted term $\mathfrak{S}_{n-1}^{(b,s)}(bs - 1, x)$ cannot be replaced by the
unshifted polynomial $\mathfrak{S}_1(1 \cdot 1, 1/2)$ (which drops the scaling factor
$2^{b(1-s)} = 1/2$, giving $1/4 \ne 1/8$). -/
theorem theorem3_unshifted_counterexample :
    simsekPoly 2 1 2 (1 / 2) ≠
      (1 / 2 : ℝ) * simsekPoly 1 1 1 (1 / 2) + (1 - 1 / 2) * simsekPoly 1 1 2 (1 / 2) := by
  rw [simsekPoly_explicit (by decide : 1 * 2 ≤ 2), simsekPoly_explicit (by decide : 1 * 1 ≤ 1),
    simsekPoly_eq_zero_of_lt (by decide : 1 < 1 * 2)]
  norm_num

/-! ### 3. Reduction to classical Bernstein identities at $s = 1$ -/

/-- Setting $s = 1$ in the recurrence relation recovers the classical Pascal recurrence of the
Bernstein basis polynomials. -/
theorem bernstein_recurrence_of_s_one {n : ℕ} (hn : 1 ≤ n) (b : ℕ) (x : ℝ) :
    (bernsteinPolynomial ℝ n b).eval x =
      (1 - x) * (bernsteinPolynomial ℝ (n - 1) b).eval x +
        x * (Polynomial.bernsteinInt ℝ (n - 1) ((b : ℤ) - 1)).eval x := by
  have h := simsekPoly_recurrence hn b 1 x
  rw [simsekPoly_s_one, simsekPoly_s_one, simsekPolyShift_eq_scale_bernsteinInt] at h
  have hscale : (2 : ℝ) ^ ((b : ℤ) * (1 - ((1 : ℕ) : ℤ))) = 1 := by norm_num
  have hidx : (b : ℤ) * ((1 : ℕ) : ℤ) - 1 = (b : ℤ) - 1 := by ring
  rw [hscale, one_mul, hidx] at h
  linarith

/-- Setting $s = 1$ in the derivative identity recovers the classical derivative formula for the
Bernstein basis polynomials. -/
theorem bernstein_deriv_of_s_one (n j : ℕ) (x : ℝ) :
    deriv (fun y : ℝ ↦ (bernsteinPolynomial ℝ n j).eval y) x =
      (n : ℝ) *
        ((Polynomial.bernsteinInt ℝ (n - 1) ((j : ℤ) - 1)).eval x -
          (bernsteinPolynomial ℝ (n - 1) j).eval x) := by
  have hfun : (fun y : ℝ ↦ (bernsteinPolynomial ℝ n j).eval y) =
      fun y : ℝ ↦ simsekPoly n j 1 y := by
    ext y
    exact (simsekPoly_s_one n j y).symm
  rw [hfun, deriv_simsekPoly, simsekPoly_s_one, simsekPolyShift_eq_scale_bernsteinInt]
  have hscale : (2 : ℝ) ^ ((j : ℤ) * (1 - ((1 : ℕ) : ℤ))) = 1 := by norm_num
  have hidx : (j : ℤ) * ((1 : ℕ) : ℤ) - 1 = (j : ℤ) - 1 := by ring
  rw [hscale, one_mul, hidx]

/-! ### 4. Umbral inversion and alternating binomial sums (Theorem 4) -/

/-- Formal power series form of the umbral inversion identity: multiplying `generatingPowerSeries`
by $\exp(-(1 - x) X)$ isolates the single monomial term at degree $bs$. -/
theorem exp_neg_mul_generatingPowerSeries (b s : ℕ) (x : ℝ) :
    PowerSeries.rescale (-(1 - x)) (PowerSeries.exp ℝ) * generatingPowerSeries b s x =
      PowerSeries.C
        ((2 : ℝ) ^ ((b : ℤ) * (1 - (s : ℤ))) * x ^ (b * s) / ((b * s).factorial : ℝ)) *
        PowerSeries.X ^ (b * s) := by
  rw [← shiftedGeneratingPowerSeries_mul, shiftedGeneratingPowerSeries_natCast]
  have hexp :
      PowerSeries.rescale (-(1 - x)) (PowerSeries.exp ℝ) *
          PowerSeries.rescale (1 - x) (PowerSeries.exp ℝ) = 1 := by
    rw [PowerSeries.exp_mul_exp_eq_exp_add, neg_add_cancel]
    simp [PowerSeries.rescale_zero, PowerSeries.constantCoeff_exp]
  calc
    PowerSeries.rescale (-(1 - x)) (PowerSeries.exp ℝ) *
        (PowerSeries.C
          ((2 : ℝ) ^ ((b : ℤ) * (1 - (s : ℤ))) * x ^ (b * s) / ((b * s).factorial : ℝ)) *
          PowerSeries.X ^ (b * s) * PowerSeries.rescale (1 - x) (PowerSeries.exp ℝ))
      = PowerSeries.C
          ((2 : ℝ) ^ ((b : ℤ) * (1 - (s : ℤ))) * x ^ (b * s) / ((b * s).factorial : ℝ)) *
          PowerSeries.X ^ (b * s) *
          (PowerSeries.rescale (-(1 - x)) (PowerSeries.exp ℝ) *
            PowerSeries.rescale (1 - x) (PowerSeries.exp ℝ)) := by ring
    _ = PowerSeries.C
          ((2 : ℝ) ^ ((b : ℤ) * (1 - (s : ℤ))) * x ^ (b * s) / ((b * s).factorial : ℝ)) *
          PowerSeries.X ^ (b * s) := by rw [hexp, mul_one]

private lemma factorial_mul_coeff_exp_neg_mul_generatingPowerSeries (n b s : ℕ) (x : ℝ) :
    (n.factorial : ℝ) *
        PowerSeries.coeff n
          (PowerSeries.rescale (-(1 - x)) (PowerSeries.exp ℝ) * generatingPowerSeries b s x) =
      ∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℝ) * (-1 : ℝ) ^ (n - j) * (1 - x) ^ (n - j) * simsekPoly j b s x := by
  rw [mul_comm (PowerSeries.rescale (-(1 - x)) (PowerSeries.exp ℝ)), PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun j k ↦
        PowerSeries.coeff j (generatingPowerSeries b s x) *
          PowerSeries.coeff k (PowerSeries.rescale (-(1 - x)) (PowerSeries.exp ℝ))),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hj0 : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hnj0 : ((n - j).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - j))
  have hch : (n.choose j : ℝ) * (j.factorial : ℝ) * ((n - j).factorial : ℝ) = (n.factorial : ℝ) :=
    mod_cast Nat.choose_mul_factorial_mul_factorial hjn
  have hS : PowerSeries.coeff j (generatingPowerSeries b s x) =
      simsekPoly j b s x / (j.factorial : ℝ) := by
    rw [simsekPoly_def]
    field_simp [hj0]
  have hexp : PowerSeries.coeff (n - j) (PowerSeries.rescale (-(1 - x)) (PowerSeries.exp ℝ)) =
      (-1 : ℝ) ^ (n - j) * (1 - x) ^ (n - j) / ((n - j).factorial : ℝ) := by
    rw [PowerSeries.coeff_rescale, PowerSeries.coeff_exp, Algebra.algebraMap_eq_smul_one,
      Rat.smul_def, neg_eq_neg_one_mul, mul_pow]
    push_cast
    ring
  rw [hS, hexp, ← hch]
  field_simp [hj0, hnj0]

/-- Alternating binomial sum identity at degree $n = bs$:
$2^{b(1-s)} x^{bs} = \sum_{j=0}^{bs} \binom{bs}{j} (-1)^{bs-j} (1 - x)^{bs-j}
\mathfrak{S}_j(bs, x)$. -/
theorem sum_choose_alternating_simsekPoly_eq (b s : ℕ) (x : ℝ) :
    (2 : ℝ) ^ ((b : ℤ) * (1 - (s : ℤ))) * x ^ (b * s) =
      ∑ j ∈ Finset.range (b * s + 1),
        ((b * s).choose j : ℝ) * (-1 : ℝ) ^ (b * s - j) * (1 - x) ^ (b * s - j) *
          simsekPoly j b s x := by
  rw [← factorial_mul_coeff_exp_neg_mul_generatingPowerSeries (b * s) b s x,
    exp_neg_mul_generatingPowerSeries, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_self,
    mul_one]
  have hbs0 : ((b * s).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (b * s))
  field_simp [hbs0]

/-- Repaired alternating binomial sum vanishing identity for $n > bs$: the sum from $j = bs$ to
$n$ vanishes identically. -/
theorem sum_choose_alternating_simsekPoly_eq_zero {b n s : ℕ} (h : b * s < n) (x : ℝ) :
    ∑ j ∈ Finset.Icc (b * s) n,
      (n.choose j : ℝ) * (-1 : ℝ) ^ (n - j) * (1 - x) ^ (n - j) * simsekPoly j b s x = 0 := by
  have hrange :
      ∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℝ) * (-1 : ℝ) ^ (n - j) * (1 - x) ^ (n - j) * simsekPoly j b s x = 0 := by
    rw [← factorial_mul_coeff_exp_neg_mul_generatingPowerSeries n b s x,
      exp_neg_mul_generatingPowerSeries, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    have hne : n ≠ b * s := ne_of_gt h
    simp [hne]
  rw [← hrange]
  refine Finset.sum_subset ?_ ?_
  · intro j hj
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hj).2)
  · intro j hj hjnot
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hlt : j < b * s := by
      by_contra hle
      exact hjnot (Finset.mem_Icc.mpr ⟨not_lt.mp hle, hjn⟩)
    rw [simsekPoly_eq_zero_of_lt hlt x, mul_zero]

/-- Counterexample showing that dropping the $j = bs$ term (summing over $j \in [bs + 1, n]$)
breaks the vanishing identity: at $b = s = 1, n = 2, x = 1/2$, the sum equals $1/2 \ne 0$. -/
theorem theorem4_printed_counterexample :
    ∑ j ∈ Finset.Icc (1 * 1 + 1) 2,
      ((2 : ℕ).choose j : ℝ) * (-1 : ℝ) ^ (2 - j) * (1 - 1 / 2) ^ (2 - j) *
        simsekPoly j 1 1 (1 / 2) ≠ 0 := by
  have hIcc : Finset.Icc (1 * 1 + 1) 2 = {2} := by decide
  rw [hIcc, Finset.sum_singleton, simsekPoly_explicit (by decide : 1 * 1 ≤ 2)]
  norm_num

/-! ### 5. Relation with Stirling numbers and higher-order Bernoulli polynomials (Theorem 5) -/

/-- Formal generating series factorization expressing `generatingPowerSeries` as a product of the
Stirling second-kind power series and the higher-order Bernoulli polynomial generating series. -/
theorem generatingPowerSeries_eq_mul_stirling_higherOrderBernoulli (b s : ℕ) (x : ℝ) :
    generatingPowerSeries b s x =
      PowerSeries.C ((2 : ℝ) ^ ((b : ℤ) * (1 - (s : ℤ))) * x ^ (b * s)) *
        (PowerSeries.stirlingSecondPow ℝ (b * s) *
          PowerSeries.higherOrderBernoulliPoly (b * s) (1 - x)) := by
  rw [← shiftedGeneratingPowerSeries_mul, shiftedGeneratingPowerSeries_natCast,
    PowerSeries.stirlingSecondPow_eq_inv_factorial_smul_exp_sub_one_pow,
    PowerSeries.higherOrderBernoulliPoly_eq_pow_mul_rescale_exp]
  have hsmul :
      algebraMap ℚ ℝ (1 / ((b * s).factorial : ℚ)) • (PowerSeries.exp ℝ - 1) ^ (b * s) =
        PowerSeries.C (1 / ((b * s).factorial : ℝ)) * (PowerSeries.exp ℝ - 1) ^ (b * s) := by
    ext n
    simp [PowerSeries.coeff_C_mul]
  rw [hsmul]
  have hX :
      (PowerSeries.exp ℝ - 1) ^ (b * s) * bernoulliPowerSeries ℝ ^ (b * s) =
        PowerSeries.X ^ (b * s) := by
    rw [← mul_pow, mul_comm, bernoulliPowerSeries_mul_exp_sub_one]
  calc
    PowerSeries.C
        ((2 : ℝ) ^ ((b : ℤ) * (1 - (s : ℤ))) * x ^ (b * s) / ((b * s).factorial : ℝ)) *
        PowerSeries.X ^ (b * s) * PowerSeries.rescale (1 - x) (PowerSeries.exp ℝ)
      = PowerSeries.C ((2 : ℝ) ^ ((b : ℤ) * (1 - (s : ℤ))) * x ^ (b * s)) *
          PowerSeries.C (1 / ((b * s).factorial : ℝ)) *
          ((PowerSeries.exp ℝ - 1) ^ (b * s) * bernoulliPowerSeries ℝ ^ (b * s)) *
          PowerSeries.rescale (1 - x) (PowerSeries.exp ℝ) := by
        rw [hX, ← map_mul]
        congr 2
        congr 1
        ring
    _ = PowerSeries.C ((2 : ℝ) ^ ((b : ℤ) * (1 - (s : ℤ))) * x ^ (b * s)) *
          (PowerSeries.C (1 / ((b * s).factorial : ℝ)) * (PowerSeries.exp ℝ - 1) ^ (b * s) *
            (bernoulliPowerSeries ℝ ^ (b * s) *
              PowerSeries.rescale (1 - x) (PowerSeries.exp ℝ))) := by ring

/-- Convolution identity expressing $\mathfrak{S}_n(bs, x)$ in terms of Stirling numbers of the
second kind and higher-order Bernoulli polynomials. -/
theorem simsekPoly_eq_sum_stirlingSecond_higherOrderBernoulli (b n s : ℕ) (x : ℝ) :
    simsekPoly n b s x =
      (2 : ℝ) ^ ((b : ℤ) * (1 - (s : ℤ))) * x ^ (b * s) *
        ∑ j ∈ Finset.range (n + 1),
          (n.choose j : ℝ) * (Nat.stirlingSecond j (b * s) : ℝ) *
            higherOrderBernoulliFun (b * s) (n - j) (1 - x) := by
  rw [simsekPoly_def, generatingPowerSeries_eq_mul_stirling_higherOrderBernoulli,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun j k ↦
        PowerSeries.coeff j (PowerSeries.stirlingSecondPow ℝ (b * s)) *
          PowerSeries.coeff k (PowerSeries.higherOrderBernoulliPoly (b * s) (1 - x)))]
  rw [mul_left_comm, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hj0 : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hnj0 : ((n - j).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - j))
  have hch : (n.choose j : ℝ) * (j.factorial : ℝ) * ((n - j).factorial : ℝ) = (n.factorial : ℝ) :=
    mod_cast Nat.choose_mul_factorial_mul_factorial hjn
  rw [PowerSeries.coeff_stirlingSecondPow, PowerSeries.coeff_higherOrderBernoulliPoly,
    ← higherOrderBernoulliFun_def, Rat.smul_def, map_div₀, map_natCast, map_natCast]
  push_cast
  rw [← hch]
  field_simp [hj0, hnj0]

/-! ### 6. Iterated derivative and Cauchy contour integral representation -/

private lemma contDiff_shiftedGeneratingFun_t (b s : ℕ) (k : ℤ) (x : ℝ) :
    ContDiff ℂ (⊤ : ℕ∞) (fun u : ℂ ↦ shiftedGeneratingFun u b s k x) := by
  by_cases hk : k < 0
  · have hfun : (fun u : ℂ ↦ shiftedGeneratingFun u b s k x) = fun _ ↦ (0 : ℂ) := by
      ext u
      exact shiftedGeneratingFun_of_neg u b s hk x
    rw [hfun]
    exact contDiff_const
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hk)
    have hfun : (fun u : ℂ ↦ shiftedGeneratingFun u b s (m : ℤ) x) =
        fun u : ℂ ↦
          ((2 : ℂ) ^ ((b : ℤ) * (1 - (s : ℤ))) * (x : ℂ) ^ m / (m.factorial : ℂ)) *
            (u ^ m * Complex.exp (u * (1 - (x : ℂ)))) := by
      ext u
      rw [shiftedGeneratingFun_natCast]
      ring
    rw [hfun]
    refine contDiff_const.mul ((contDiff_id.pow m).mul ?_)
    exact Complex.contDiff_exp.comp (contDiff_id.mul contDiff_const)

private lemma simsekPolyShift_eq_iteratedDeriv_shiftedGeneratingFun (n b s : ℕ) (k : ℤ) (x : ℝ) :
    (simsekPolyShift n b s k x : ℂ) =
      iteratedDeriv n (fun z : ℂ ↦ shiftedGeneratingFun z b s k x) 0 := by
  induction n generalizing k with
  | zero =>
    rw [iteratedDeriv_zero]
    by_cases hk : k < 0
    · rw [simsekPolyShift_of_neg 0 b s hk x, shiftedGeneratingFun_of_neg 0 b s hk x,
        Complex.ofReal_zero]
    · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hk)
      rcases m with _ | m
      · rw [simsekPolyShift_explicit (by decide : 0 ≤ 0) x, shiftedGeneratingFun_natCast]
        have h2 : (2 : ℂ) ^ ((b : ℤ) * (1 - (s : ℤ))) =
            ((2 : ℂ) ^ ((b : ℤ) * ((s : ℤ) - 1)))⁻¹ := by
          rw [← zpow_neg]; congr 1; ring
        simp [h2]
      · rw [simsekPolyShift_eq_zero_of_lt (Nat.succ_pos m) x, shiftedGeneratingFun_natCast]
        simp
  | succ n ih =>
    rw [iteratedDeriv_succ']
    have hderiv : deriv (fun z : ℂ ↦ shiftedGeneratingFun z b s k x) =
        (fun z : ℂ ↦ (x : ℂ) * shiftedGeneratingFun z b s (k - 1) x) +
          (fun z : ℂ ↦ (1 - (x : ℂ)) * shiftedGeneratingFun z b s k x) := by
      ext z
      exact (hasDerivAt_shiftedGeneratingFun_t z b s k x).deriv
    rw [hderiv]
    have hcd1 : ContDiffAt ℂ n (fun z : ℂ ↦ (x : ℂ) * shiftedGeneratingFun z b s (k - 1) x) 0 :=
      (contDiff_const.mul (contDiff_shiftedGeneratingFun_t b s (k - 1) x)).contDiffAt.of_le
        (by exact_mod_cast le_top)
    have hcd2 : ContDiffAt ℂ n (fun z : ℂ ↦ (1 - (x : ℂ)) * shiftedGeneratingFun z b s k x) 0 :=
      (contDiff_const.mul (contDiff_shiftedGeneratingFun_t b s k x)).contDiffAt.of_le
        (by exact_mod_cast le_top)
    rw [iteratedDeriv_add hcd1 hcd2, iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field,
      ← ih (k - 1), ← ih k, simsekPolyShift_recurrence (Nat.succ_le_succ (Nat.zero_le n)) b s k x]
    simp

/-- The $n$-th Bernstein-type polynomial $\mathfrak{S}_n(bs, x)$ is the $n$-th complex derivative
at $z = 0$ of the generating function $\mathcal{F}(z, b, s : x)$. -/
theorem simsekPoly_eq_iteratedDeriv_generatingFun (n b s : ℕ) (x : ℝ) :
    (simsekPoly n b s x : ℂ) = iteratedDeriv n (fun z : ℂ ↦ generatingFun z b s x) 0 := by
  have hfun : (fun z : ℂ ↦ generatingFun z b s x) =
      fun z : ℂ ↦ shiftedGeneratingFun z b s ((b * s : ℕ) : ℤ) x := by
    ext z
    exact (shiftedGeneratingFun_mul z b s x).symm
  rw [hfun, ← simsekPolyShift_eq_iteratedDeriv_shiftedGeneratingFun, Nat.cast_mul,
    simsekPolyShift_mul]

/-- Repaired Cauchy circle integral representation of $\mathfrak{S}_n(bs, x)$ for any radius
$R > 0$:
$\mathfrak{S}_n(bs, x) = \frac{\Gamma(n + 1)}{2 \pi i} \oint_{|z| = R}
\mathcal{F}(z, b, s : x) \frac{dz}{z^{n+1}}$. -/
theorem simsekPoly_eq_circleIntegral (n b s : ℕ) (x : ℝ) {R : ℝ} (hR : 0 < R) :
    (simsekPoly n b s x : ℂ) =
      Complex.Gamma ((n : ℂ) + 1) *
        ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          ∮ z in C((0 : ℂ), R), generatingFun z b s x / z ^ (n + 1)) := by
  have hdiff : DifferentiableOn ℂ (fun z : ℂ ↦ generatingFun z b s x)
      (Metric.closedBall (0 : ℂ) R) :=
    fun z _ ↦ (hasDerivAt_generatingFun_t z b s x).differentiableAt.differentiableWithinAt
  have hcauchy := hdiff.circleIntegral_one_div_sub_center_pow_smul hR n
  have hint :
      (∮ z in C((0 : ℂ), R), (1 / (z - (0 : ℂ)) ^ (n + 1)) • generatingFun z b s x) =
        ∮ z in C((0 : ℂ), R), generatingFun z b s x / z ^ (n + 1) := by
    refine circleIntegral.integral_congr hR.le fun z _ ↦ ?_
    simp [smul_eq_mul, div_eq_mul_inv, mul_comm]
  rw [hint] at hcauchy
  rw [simsekPoly_eq_iteratedDeriv_generatingFun, Complex.Gamma_nat_eq_factorial, hcauchy]
  have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (by norm_num) ?_) Complex.I_ne_zero
    exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hn0 : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  simp only [smul_eq_mul]
  field_simp [h2piI, hn0]

/-- Counterexample showing that the printed contour integral formula with an extra
$1 / \Gamma(bs + 1)$ factor fails for every radius $R > 0$ at $n = 2, b = 1, s = 2, x = 1$. -/
theorem contour_printed_counterexample {R : ℝ} (hR : 0 < R) :
    (simsekPoly 2 1 2 1 : ℂ) ≠
      Complex.Gamma ((2 : ℂ) + 1) / Complex.Gamma (((1 * 2 : ℕ) : ℂ) + 1) *
        ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          ∮ z in C((0 : ℂ), R), generatingFun z 1 2 1 / z ^ (2 + 1)) := by
  have hci := simsekPoly_eq_circleIntegral 2 1 2 1 hR
  rw [Nat.cast_ofNat] at hci
  have hval : simsekPoly 2 1 2 1 = (1 / 2 : ℝ) := by
    rw [simsekPoly_explicit (by decide : 1 * 2 ≤ 2)]
    norm_num
  have hgam : Complex.Gamma (((1 * 2 : ℕ) : ℂ) + 1) = (2 : ℂ) := by
    rw [Complex.Gamma_nat_eq_factorial]
    norm_num
  have hrhs :
      Complex.Gamma ((2 : ℂ) + 1) / Complex.Gamma (((1 * 2 : ℕ) : ℂ) + 1) *
          ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
            ∮ z in C((0 : ℂ), R), generatingFun z 1 2 1 / z ^ (2 + 1)) =
        (simsekPoly 2 1 2 1 : ℂ) / (2 : ℂ) := by
    rw [hgam, div_mul_eq_mul_div, ← hci]
  rw [hrhs, hval]
  norm_num

end Papers.arxiv_1010_3711

end
