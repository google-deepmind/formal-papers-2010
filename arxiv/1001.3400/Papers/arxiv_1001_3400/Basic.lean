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

public import PaperLib.NumberTheory.BernoulliPolynomial.QGenocchi
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.RingTheory.Polynomial.Bernstein
public import Mathlib.Topology.Algebra.InfiniteSum.Real

import PaperLib.Combinatorics.Enumerative.StirlingGenerating
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Generating Function and Properties of ($q$-) Bernstein Type Polynomials

This module formalizes Sections 2 and 3 of Yilmaz Simsek and Mehmet Acikgoz,
*A New Generating Function of (q-) Bernstein Type Polynomials and their Interpolation Function*
(`arXiv:1001.3400v1`), building directly on Mathlib's classical Bernstein polynomials
(`bernsteinPolynomial`, `bernstein`, `bernsteinApproximation`) and `Real.qBracket`.

## Main declarations

- `Papers.arxiv_1001_3400.classicalBernstein`,
  `Papers.arxiv_1001_3400.classicalBernsteinOp`:
  real evaluation of Mathlib's `bernsteinPolynomial` and the classical Bernstein operator,
  together with recurrence, derivative, and uniform approximation bridges
- `Papers.arxiv_1001_3400.qBernsteinType`,
  `Papers.arxiv_1001_3400.qBernsteinTypeOp`:
  ($q$-) Bernstein type basis polynomials $Y_n(k; x; q) = \binom{n}{k} [x]_q^k [1-x]_q^{n-k}$
  and operator $\mathbb{Y}_n f(x)$
- `Papers.arxiv_1001_3400.qBernsteinGenFun`,
  `Papers.arxiv_1001_3400.hasSum_qBernsteinType_div_factorial`,
  `Papers.arxiv_1001_3400.qBernsteinGenFun_eq_tsum`:
  the exponential generating function $F_{k,q}(t, x) = \frac{([x]_q t)^k}{k!} \exp([1-x]_q t)$
  and its double-series expansion in terms of Stirling numbers of the second kind
- `Papers.arxiv_1001_3400.qBernsteinType_eq_tsum`,
  `Papers.arxiv_1001_3400.qBernsteinType_eq_tsum_nested`:
  series formula for $Y_n(k; x; q)$ (Section 3, Theorem 1, Eq. (3.3), with inner binomial index
  repaired)
- `Papers.arxiv_1001_3400.sum_choose_neg_qBracket_pow_mul_qBernsteinType`:
  umbral recurrence relation from Eq. (3.5)
- `Papers.arxiv_1001_3400.qBracket_add_paper` (`qBracket_add_paper`),
  `Papers.arxiv_1001_3400.qBracket_neg_paper`,
  `Papers.arxiv_1001_3400.qBracket_one_sub_eq_one_sub_mul`:
  $q$-bracket addition, negation, and complementary identities from Section 3
- `Papers.arxiv_1001_3400.qBernsteinType_add_eq_sum`:
  binomial expansion of $Y_{n+k}(k; x; q)$ (Section 3, Corollary 1, with $\binom{n}{j}$ repaired)
- `Papers.arxiv_1001_3400.tendsto_qBernsteinType_one`,
  `Papers.arxiv_1001_3400.hasDerivAt_qBernsteinGenFun_one_succ`,
  `Papers.arxiv_1001_3400.hasDerivAt_qBernsteinType_one`:
  classical limit $q \to 1$ and generating-function derivative identity at $q = 1$

## Source correspondence

- `main.tex` (`arXiv:1001.3400v1`), Section 2 (Eqs. (2.1), (2.2), (2.3)) and Section 3
  (Eqs. (3.1), (3.2), (3.3), (3.4), (3.5), Theorem 1, Corollary 1, Remark 1); see
  `README.md#formalization-notes` for details on repaired formulas.
-/

public section

namespace Papers.arxiv_1001_3400

open Finset Filter Topology
open scoped unitInterval

/-! ### 1. Classical Bernstein polynomials and preliminaries (Section 2) -/

section ClassicalBernstein

/-- Real evaluation $B_{k,n}(x) = \binom{n}{k} x^k (1-x)^{n-k}$ of Mathlib's
`bernsteinPolynomial ℝ n k`. -/
noncomputable def classicalBernstein (n k : ℕ) (x : ℝ) : ℝ :=
  (bernsteinPolynomial ℝ n k).eval x

/-- Definitional unfolding of `classicalBernstein`. -/
theorem classicalBernstein_def (n k : ℕ) (x : ℝ) :
    classicalBernstein n k x = (bernsteinPolynomial ℝ n k).eval x := by
  rw [classicalBernstein]

/-- Explicit binomial formula $B_{k,n}(x) = \binom{n}{k} x^k (1-x)^{n-k}$. -/
@[grind =]
theorem classicalBernstein_eq_choose (n k : ℕ) (x : ℝ) :
    classicalBernstein n k x = (n.choose k : ℝ) * x ^ k * (1 - x) ^ (n - k) := by
  simp [classicalBernstein_def, bernsteinPolynomial]

/-- Vanishing $B_{k,n}(x) = 0$ for $k > n$. -/
@[simp]
theorem classicalBernstein_eq_zero_of_lt {n k : ℕ} (h : n < k) (x : ℝ) :
    classicalBernstein n k x = 0 := by
  rw [classicalBernstein_def, bernsteinPolynomial.eq_zero_of_lt ℝ h, Polynomial.eval_zero]

/-- On $x \in [0, 1]$, `classicalBernstein n k x` coincides with Mathlib's `bernstein n k x`. -/
theorem classicalBernstein_eq_bernstein (n k : ℕ) (x : I) :
    classicalBernstein n k x = bernstein n k x := by
  rw [classicalBernstein_eq_choose, bernstein_apply]

/-- Recursive identity $B_{k+1, n+1}(x) = (1-x) B_{k+1, n}(x) + x B_{k, n}(x)$. -/
theorem classicalBernstein_succ_succ (n k : ℕ) (x : ℝ) :
    classicalBernstein (n + 1) (k + 1) x =
      (1 - x) * classicalBernstein n (k + 1) x + x * classicalBernstein n k x := by
  simp only [classicalBernstein_eq_choose]
  by_cases hkn : k + 1 ≤ n
  · have hsub1 : n + 1 - (k + 1) = n - k := Nat.succ_sub_succ n k
    have hsub2 : n - k = (n - (k + 1)) + 1 := by omega
    rw [hsub1, Nat.choose_succ_succ, Nat.cast_add, hsub2, pow_succ (1 - x), pow_succ x]
    ring
  · push Not at hkn
    by_cases hlt : n < k
    · have h1 : n + 1 < k + 1 := Nat.succ_lt_succ hlt
      rw [Nat.choose_eq_zero_of_lt h1, Nat.choose_eq_zero_of_lt hkn,
        Nat.choose_eq_zero_of_lt hlt]
      simp
    · have heq : k = n := by omega
      subst heq
      rw [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self k)]
      simp [pow_succ']

/-- Derivative formula $\frac{d}{dx} B_{k+1, n+1}(x) = (n+1)(B_{k, n}(x) - B_{k+1, n}(x))$. -/
theorem hasDerivAt_classicalBernstein_succ_succ (n k : ℕ) (x : ℝ) :
    HasDerivAt (fun t ↦ classicalBernstein (n + 1) (k + 1) t)
      ((n + 1 : ℝ) * (classicalBernstein n k x - classicalBernstein n (k + 1) x)) x := by
  have hd := (bernsteinPolynomial ℝ (n + 1) (k + 1)).hasDerivAt x
  rw [bernsteinPolynomial.derivative_succ_aux] at hd
  simp only [classicalBernstein_def, Polynomial.eval_mul, Polynomial.eval_sub,
    Polynomial.eval_add, Polynomial.eval_natCast, Polynomial.eval_one] at hd ⊢
  exact hd

/-- Boundary derivative formula $\frac{d}{dx} B_{0, n+1}(x) = -(n+1) B_{0, n}(x)$. -/
theorem hasDerivAt_classicalBernstein_zero (n : ℕ) (x : ℝ) :
    HasDerivAt (fun t ↦ classicalBernstein (n + 1) 0 t)
      (-((n + 1 : ℝ) * classicalBernstein n 0 x)) x := by
  have hfn : (fun t ↦ classicalBernstein (n + 1) 0 t) = fun t ↦ (1 - t) ^ (n + 1) := by
    ext t; simp [classicalBernstein_eq_choose]
  rw [hfn, classicalBernstein_eq_choose]
  have hsub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
  have hd := hsub.pow (n + 1)
  convert hd using 1
  simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, Nat.sub_zero,
    Nat.add_sub_cancel, Nat.cast_add]
  ring

/-- Classical Bernstein operator $\mathbb{B}_n f(x) = \sum_{j=0}^n f(j/n) B_{j,n}(x)$. -/
noncomputable def classicalBernsteinOp (n : ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1), f ((j : ℝ) / (n : ℝ)) * classicalBernstein n j x

/-- Definitional unfolding of `classicalBernsteinOp`. -/
theorem classicalBernsteinOp_def (n : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    classicalBernsteinOp n f x =
      ∑ j ∈ Finset.range (n + 1), f ((j : ℝ) / (n : ℝ)) * classicalBernstein n j x := by
  rw [classicalBernsteinOp]

/-- On $x \in [0, 1]$, `classicalBernsteinOp` agrees with Mathlib's `bernsteinApproximation`. -/
theorem classicalBernsteinOp_eq_bernsteinApproximation (n : ℕ) (f : C(I, ℝ)) (x : I) :
    classicalBernsteinOp n (Function.extend Subtype.val f 0) x =
      bernsteinApproximation n f x := by
  rw [classicalBernsteinOp_def, bernsteinApproximation.apply, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hz : ((bernstein.z j : I) : ℝ) = (j : ℝ) / (n : ℝ) := rfl
  rw [← hz, Subtype.val_injective.extend_apply, classicalBernstein_eq_bernstein, smul_eq_mul,
    mul_comm]

/-- Uniform convergence of the classical Bernstein operator on $[0, 1]$ (Section 2, line 191). -/
theorem tendsto_classicalBernsteinOp_uniform (f : C(I, ℝ)) :
    TendstoUniformly (fun n (x : I) ↦ classicalBernsteinOp n (Function.extend Subtype.val f 0) x)
      f atTop := by
  have hcongr : (fun n (x : I) ↦ classicalBernsteinOp n (Function.extend Subtype.val f 0) x) =
      fun n (x : I) ↦ bernsteinApproximation n f x := by
    ext n x; exact classicalBernsteinOp_eq_bernsteinApproximation n f x
  rw [hcongr]
  exact ContinuousMap.tendsto_iff_tendstoUniformly.mp (bernsteinApproximation_uniform f)

end ClassicalBernstein

/-! ### 2. ($q$-) Bernstein type polynomials and generating function (Section 3) -/

section QBernsteinType

/-- The ($q$-) Bernstein type polynomial
$Y_n(k; x; q) = \binom{n}{k} [x]_q^k [1-x]_q^{n-k}$ built on `Real.qBracket`. -/
noncomputable def qBernsteinType (n k : ℕ) (q x : ℝ) : ℝ :=
  (n.choose k : ℝ) * (Real.qBracket q x) ^ k * (Real.qBracket q (1 - x)) ^ (n - k)

/-- Definitional unfolding of `qBernsteinType`. -/
theorem qBernsteinType_def (n k : ℕ) (q x : ℝ) :
    qBernsteinType n k q x =
      (n.choose k : ℝ) * (Real.qBracket q x) ^ k * (Real.qBracket q (1 - x)) ^ (n - k) := by
  rw [qBernsteinType]

/-- Specialization $Y_n(k; x; 1) = B_{k,n}(x)$ at $q = 1$. -/
@[simp, grind =]
theorem qBernsteinType_one_left (n k : ℕ) (x : ℝ) :
    qBernsteinType n k 1 x = classicalBernstein n k x := by
  simp [qBernsteinType_def, classicalBernstein_eq_choose]

/-- Vanishing $Y_n(k; x; q) = 0$ for $n < k$. -/
@[simp]
theorem qBernsteinType_eq_zero_of_lt {n k : ℕ} (h : n < k) (q x : ℝ) :
    qBernsteinType n k q x = 0 := by
  simp [qBernsteinType_def, Nat.choose_eq_zero_of_lt h]

/-- Shifted index form $Y_{n+k}(k; x; q) = \binom{n+k}{k} [x]_q^k [1-x]_q^n$. -/
theorem qBernsteinType_add (n k : ℕ) (q x : ℝ) :
    qBernsteinType (n + k) k q x =
      ((n + k).choose k : ℝ) * (Real.qBracket q x) ^ k * (Real.qBracket q (1 - x)) ^ n := by
  simp [qBernsteinType_def]

/-- Base case $Y_n(0; x; q) = [1-x]_q^n$. -/
@[simp]
theorem qBernsteinType_zero_right (n : ℕ) (q x : ℝ) :
    qBernsteinType n 0 q x = (Real.qBracket q (1 - x)) ^ n := by
  simp [qBernsteinType_def]

/-- Diagonal case $Y_n(n; x; q) = [x]_q^n$. -/
@[simp]
theorem qBernsteinType_self (n : ℕ) (q x : ℝ) :
    qBernsteinType n n q x = (Real.qBracket q x) ^ n := by
  simp [qBernsteinType_def]

/-- Generating function $F_{k,q}(t, x) = \frac{([x]_q t)^k}{k!} \exp([1-x]_q t)$ of the
($q$-) Bernstein type polynomials. -/
noncomputable def qBernsteinGenFun (k : ℕ) (q t x : ℝ) : ℝ :=
  ((Real.qBracket q x * t) ^ k / (k.factorial : ℝ)) * Real.exp (Real.qBracket q (1 - x) * t)

/-- Definitional unfolding of `qBernsteinGenFun`. -/
theorem qBernsteinGenFun_def (k : ℕ) (q t x : ℝ) :
    qBernsteinGenFun k q t x =
      ((Real.qBracket q x * t) ^ k / (k.factorial : ℝ)) *
        Real.exp (Real.qBracket q (1 - x) * t) := by
  rw [qBernsteinGenFun]

private lemma choose_mul_factorial_div_add_factorial (n k : ℕ) :
    ((n + k).choose k : ℝ) / ((n + k).factorial : ℝ) =
      1 / ((k.factorial : ℝ) * (n.factorial : ℝ)) := by
  have hch : ((n + k).choose k : ℝ) * (k.factorial : ℝ) * (n.factorial : ℝ) =
      ((n + k).factorial : ℝ) := by
    have hnat := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left k n)
    rw [Nat.add_sub_cancel] at hnat
    exact_mod_cast hnat
  have hk0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hn0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hnk0 : ((n + k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + k))
  field_simp [hk0, hn0, hnk0]
  linarith

/-- Exponential generating series identity
$\sum_{n=0}^{\infty} Y_{n+k}(k; x; q) \frac{t^{n+k}}{(n+k)!} = F_{k,q}(t, x)$. -/
theorem hasSum_qBernsteinType_add_div_factorial (k : ℕ) (q t x : ℝ) :
    HasSum (fun n : ℕ ↦ qBernsteinType (n + k) k q x * t ^ (n + k) / ((n + k).factorial : ℝ))
      (qBernsteinGenFun k q t x) := by
  have hexp : HasSum (fun n : ℕ ↦ (Real.qBracket q (1 - x) * t) ^ n / (n.factorial : ℝ))
      (Real.exp (Real.qBracket q (1 - x) * t)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (Real.qBracket q (1 - x) * t)
  have hmul := hexp.mul_left ((Real.qBracket q x * t) ^ k / (k.factorial : ℝ))
  refine hmul.congr_fun fun n ↦ ?_
  rw [qBernsteinType_add]
  have hfac := choose_mul_factorial_div_add_factorial n k
  calc
    ((n + k).choose k : ℝ) * (Real.qBracket q x) ^ k * (Real.qBracket q (1 - x)) ^ n *
        t ^ (n + k) / ((n + k).factorial : ℝ)
      = ((Real.qBracket q x) ^ k * (Real.qBracket q (1 - x)) ^ n * t ^ (n + k)) *
          (((n + k).choose k : ℝ) / ((n + k).factorial : ℝ)) := by ring
    _ = ((Real.qBracket q x) ^ k * (Real.qBracket q (1 - x)) ^ n * t ^ (n + k)) *
          (1 / ((k.factorial : ℝ) * (n.factorial : ℝ))) := by rw [hfac]
    _ = ((Real.qBracket q x * t) ^ k / (k.factorial : ℝ)) *
          ((Real.qBracket q (1 - x) * t) ^ n / (n.factorial : ℝ)) := by
        rw [mul_pow, mul_pow, pow_add t n k]; ring

/-- Full-range exponential generating series identity
$\sum_{n=0}^{\infty} Y_n(k; x; q) \frac{t^n}{n!} = F_{k,q}(t, x)$ (terms with $n < k$ vanish). -/
theorem hasSum_qBernsteinType_div_factorial (k : ℕ) (q t x : ℝ) :
    HasSum (fun n : ℕ ↦ qBernsteinType n k q x * t ^ n / (n.factorial : ℝ))
      (qBernsteinGenFun k q t x) := by
  rw [← hasSum_nat_add_iff' k]
  have h0 : ∑ i ∈ Finset.range k, qBernsteinType i k q x * t ^ i / (i.factorial : ℝ) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [qBernsteinType_eq_zero_of_lt (Finset.mem_range.mp hi), zero_mul, zero_div]
  rw [h0, sub_zero]
  exact hasSum_qBernsteinType_add_div_factorial k q t x

private lemma ring_choose_neg_natCast {k : ℕ} (hk : 1 ≤ k) (l : ℕ) :
    Ring.choose (-(k : ℝ)) l = (-1 : ℝ) ^ l * (((k + l - 1).choose l : ℝ)) := by
  have heq : (k : ℝ) + (l : ℝ) - 1 = ((k + l - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
  rw [Ring.choose_neg, heq, Ring.choose_natCast, Int.negOnePow_def, Units.smul_def,
    zpow_natCast, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, zsmul_eq_mul]
  simp

private lemma hasSum_choose_add_sub_one_mul_pow (k : ℕ) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    HasSum (fun l : ℕ ↦ (((k + l - 1).choose l : ℝ) * q ^ l)) ((1 - q) ^ (-(k : ℝ))) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hzero : (fun l : ℕ ↦ (((0 + l - 1).choose l : ℝ) * q ^ l)) =
        fun l : ℕ ↦ if l = 0 then (1 : ℝ) else 0 := by
      ext l
      cases l with
      | zero => simp
      | succ m => simp
    rw [hzero, Nat.cast_zero, neg_zero, Real.rpow_zero]
    exact hasSum_ite_eq 0 (1 : ℝ)
  · have hnegq : |(-q : ℝ)| < 1 := by
      rw [abs_neg, abs_of_pos hq0]; exact hq1
    have hbin := Real.hasSum_choose_mul_pow (-(k : ℝ)) hnegq
    have hsub : 1 + -q = 1 - q := (sub_eq_add_neg 1 q).symm
    rw [hsub] at hbin
    refine hbin.congr_fun fun l ↦ ?_
    rw [ring_choose_neg_natCast hk l, neg_pow q l]
    have h2 : (-1 : ℝ) ^ l * (-1 : ℝ) ^ l = 1 := by rw [← mul_pow]; norm_num
    calc
      (((k + l - 1).choose l : ℝ) * q ^ l)
        = ((-1 : ℝ) ^ l * (-1 : ℝ) ^ l) * (((k + l - 1).choose l : ℝ) * q ^ l) := by
          rw [h2, one_mul]
      _ = (-1 : ℝ) ^ l * ↑((k + l - 1).choose l) * ((-1 : ℝ) ^ l * q ^ l) := by ring

private lemma tsum_stirlingSecond_mul_log_rpow_div_factorial (k : ℕ) {q : ℝ} (hq : 0 < q)
    (x : ℝ) :
    (∑' m : ℕ, (Nat.stirlingSecond m k : ℝ) * (x * Real.log q) ^ m / (m.factorial : ℝ)) =
      (-1 : ℝ) ^ k * (1 - q ^ x) ^ k / (k.factorial : ℝ) := by
  have hs := (Real.hasSum_stirlingSecond_div_factorial k (x * Real.log q)).tsum_eq
  rw [hs]
  have hexp : Real.exp (x * Real.log q) = q ^ x := by
    rw [mul_comm, Real.rpow_def_of_pos hq]
  rw [hexp]
  have hpow : (q ^ x - 1) ^ k = (-1 : ℝ) ^ k * (1 - q ^ x) ^ k := by
    have : q ^ x - 1 = (-1 : ℝ) * (1 - q ^ x) := by ring
    rw [this, mul_pow]
  rw [hpow]

/-- Double-series identity for the generating function $F_{k,q}(t, x)$ (Eq. (3.1)) for all
$k \in \mathbb{N}$ and $0 < q < 1$. -/
theorem qBernsteinGenFun_eq_tsum (k : ℕ) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (t x : ℝ) :
    qBernsteinGenFun k q t x =
      (-1 : ℝ) ^ k * t ^ k * Real.exp (Real.qBracket q (1 - x) * t) *
        (∑' m : ℕ, (Nat.stirlingSecond m k : ℝ) * (x * Real.log q) ^ m / (m.factorial : ℝ)) *
        (∑' l : ℕ, (((k + l - 1).choose l : ℝ) * q ^ l)) := by
  rw [qBernsteinGenFun_def, tsum_stirlingSecond_mul_log_rpow_div_factorial k hq0 x,
    (hasSum_choose_add_sub_one_mul_pow k hq0 hq1).tsum_eq]
  have hqne1 : q ≠ 1 := hq1.ne
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hqne1.symm
  have h1qpos : 0 < 1 - q := sub_pos.mpr hq1
  rw [Real.qBracket_def, ite_eq_right hqne1, mul_pow, div_pow, Real.rpow_neg h1qpos.le,
    Real.rpow_natCast]
  have hsign : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
  have hk0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  calc
    (1 - q ^ x) ^ k / (1 - q) ^ k * t ^ k / (k.factorial : ℝ) *
        Real.exp (Real.qBracket q (1 - x) * t)
      = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) * ((1 - q ^ x) ^ k / (1 - q) ^ k * t ^ k /
          (k.factorial : ℝ) * Real.exp (Real.qBracket q (1 - x) * t)) := by
        rw [hsign, one_mul]
    _ = (-1 : ℝ) ^ k * t ^ k * Real.exp (Real.qBracket q (1 - x) * t) *
          ((-1 : ℝ) ^ k * (1 - q ^ x) ^ k / (k.factorial : ℝ)) * ((1 - q) ^ k)⁻¹ := by
        field_simp [h1q, hk0]

/-- Series representation of $Y_n(k; x; q)$ (Section 3, Theorem 1, Eq. (3.3), with the inner
binomial index repaired to $\binom{n-k}{j}$). -/
theorem qBernsteinType_eq_tsum (n k : ℕ) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (x : ℝ) :
    qBernsteinType n k q x =
      (n.choose k : ℝ) * ((-1 : ℝ) ^ k * (k.factorial : ℝ) / (1 - q) ^ (n - k)) *
        ((∑' m : ℕ, (Nat.stirlingSecond m k : ℝ) * (x * Real.log q) ^ m / (m.factorial : ℝ)) *
         (∑' l : ℕ, (((k + l - 1).choose l : ℝ) * q ^ l)) *
         (∑ j ∈ Finset.range (n - k + 1),
           ((n - k).choose j : ℝ) * (-1 : ℝ) ^ j * q ^ ((j : ℝ) * (1 - x)))) := by
  have hqne1 : q ≠ 1 := hq1.ne
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hqne1.symm
  have h1qpos : 0 < 1 - q := sub_pos.mpr hq1
  have hk0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hbin :
      (∑ j ∈ Finset.range (n - k + 1),
        ((n - k).choose j : ℝ) * (-1 : ℝ) ^ j * q ^ ((j : ℝ) * (1 - x))) =
      (1 - q ^ (1 - x)) ^ (n - k) := by
    have hb := add_pow (-q ^ (1 - x)) 1 (n - k)
    rw [neg_add_eq_sub] at hb
    rw [hb]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [neg_pow (q ^ (1 - x)) j, ← Real.rpow_mul_natCast hq0.le, mul_comm (1 - x) (j : ℝ),
      one_pow (n - k - j)]
    ring
  simp only [qBernsteinType_def, Real.qBracket_def, ite_eq_right hqne1]
  rw [tsum_stirlingSecond_mul_log_rpow_div_factorial k hq0 x,
    (hasSum_choose_add_sub_one_mul_pow k hq0 hq1).tsum_eq, hbin,
    Real.rpow_neg h1qpos.le, Real.rpow_natCast, div_pow, div_pow]
  have hsign : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
  calc
    (n.choose k : ℝ) * ((1 - q ^ x) ^ k / (1 - q) ^ k) *
        ((1 - q ^ (1 - x)) ^ (n - k) / (1 - q) ^ (n - k))
      = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) * ((n.choose k : ℝ) * ((1 - q ^ x) ^ k / (1 - q) ^ k) *
          ((1 - q ^ (1 - x)) ^ (n - k) / (1 - q) ^ (n - k))) := by
        rw [hsign, one_mul]
    _ = (n.choose k : ℝ) * ((-1 : ℝ) ^ k * (k.factorial : ℝ) / (1 - q) ^ (n - k)) *
          ((-1 : ℝ) ^ k * (1 - q ^ x) ^ k / (k.factorial : ℝ) * ((1 - q) ^ k)⁻¹ *
            (1 - q ^ (1 - x)) ^ (n - k)) := by
        field_simp [h1q, hk0]

/-- Nested iterated-sum form of Section 3, Theorem 1 (Eq. (3.3)), combining $q^l$ and
$q^{j(1-x)}$ into $q^{l + j(1-x)}$ inside the sum. -/
theorem qBernsteinType_eq_tsum_nested (n k : ℕ) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (x : ℝ) :
    qBernsteinType n k q x =
      (n.choose k : ℝ) * ((-1 : ℝ) ^ k * (k.factorial : ℝ) / (1 - q) ^ (n - k)) *
        ∑' m : ℕ, ∑' l : ℕ, ∑ j ∈ Finset.range (n - k + 1),
          (((k + l - 1).choose l : ℝ) * ((n - k).choose j : ℝ) * (-1 : ℝ) ^ j *
            q ^ ((l : ℝ) + (j : ℝ) * (1 - x)) * (Nat.stirlingSecond m k : ℝ) *
            (x * Real.log q) ^ m / (m.factorial : ℝ)) := by
  rw [qBernsteinType_eq_tsum n k hq0 hq1 x]
  congr 1
  set S_j : ℝ := ∑ j ∈ Finset.range (n - k + 1),
      ((n - k).choose j : ℝ) * (-1 : ℝ) ^ j * q ^ ((j : ℝ) * (1 - x))
  have hinner : ∀ m l : ℕ,
      (∑ j ∈ Finset.range (n - k + 1),
        (((k + l - 1).choose l : ℝ) * ((n - k).choose j : ℝ) * (-1 : ℝ) ^ j *
          q ^ ((l : ℝ) + (j : ℝ) * (1 - x)) * (Nat.stirlingSecond m k : ℝ) *
          (x * Real.log q) ^ m / (m.factorial : ℝ))) =
      ((Nat.stirlingSecond m k : ℝ) * (x * Real.log q) ^ m / (m.factorial : ℝ)) *
        ((((k + l - 1).choose l : ℝ) * q ^ l) * S_j) := by
    intro m l
    simp only [S_j, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Real.rpow_add hq0, Real.rpow_natCast]
    ring
  simp_rw [hinner, tsum_mul_left, tsum_mul_right]
  ring

/-- Umbral cancellation identity $F_{k,q}(t, x) \exp(-[1-x]_q t) = \frac{([x]_q t)^k}{k!}$
(Section 3, Eq. (3.5), lines 386–394). -/
theorem qBernsteinGenFun_mul_exp_neg (k : ℕ) (q t x : ℝ) :
    qBernsteinGenFun k q t x * Real.exp (-(Real.qBracket q (1 - x) * t)) =
      (Real.qBracket q x * t) ^ k / (k.factorial : ℝ) := by
  rw [qBernsteinGenFun_def, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

/-- Explicit umbral recurrence for $Y_n(k; x; q)$ (Section 3, lines 392–396):
$\sum_{j=0}^n \binom{n}{j} (-[1-x]_q)^{n-j} Y_j(k; x; q) = \delta_{n, k} [x]_q^k$. -/
theorem sum_choose_neg_qBracket_pow_mul_qBernsteinType (n k : ℕ) (q x : ℝ) :
    (∑ j ∈ Finset.range (n + 1),
      (n.choose j : ℝ) * (-(Real.qBracket q (1 - x))) ^ (n - j) * qBernsteinType j k q x) =
    if n = k then (Real.qBracket q x) ^ k else 0 := by
  by_cases hkn : k ≤ n
  · have hsum :
        (∑ j ∈ Finset.range (n + 1),
          (n.choose j : ℝ) * (-(Real.qBracket q (1 - x))) ^ (n - j) * qBernsteinType j k q x) =
        ∑ r ∈ Finset.range (n - k + 1),
          (n.choose (k + r) : ℝ) * (-(Real.qBracket q (1 - x))) ^ (n - (k + r)) *
            qBernsteinType (k + r) k q x := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (n + 1)) (fun j ↦ k ≤ j)]
      have hlt : ∑ j ∈ (Finset.range (n + 1)).filter (fun j ↦ ¬ k ≤ j),
          (n.choose j : ℝ) * (-(Real.qBracket q (1 - x))) ^ (n - j) * qBernsteinType j k q x = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          have hjk : j < k := Nat.lt_of_not_ge (Finset.mem_filter.mp hj).2
          rw [qBernsteinType_eq_zero_of_lt hjk, mul_zero]
      rw [hlt, add_zero]
      refine Finset.sum_bij (fun j _ ↦ j - k) ?_ ?_ ?_ ?_
      · intro j hj
        have hj1 := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
        have hj2 := (Finset.mem_filter.mp hj).2
        rw [Finset.mem_range]; omega
      · intro j1 hj1 j2 hj2 heq
        have h1 := (Finset.mem_filter.mp hj1).2
        have h2 := (Finset.mem_filter.mp hj2).2
        omega
      · intro r hr
        refine ⟨k + r, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, Nat.le_add_right k r⟩, ?_⟩
        · have := Finset.mem_range.mp hr; omega
        · exact Nat.add_sub_cancel_left k r
      · intro j hj
        have hjk := (Finset.mem_filter.mp hj).2
        rw [Nat.add_sub_of_le hjk]
    rw [hsum]
    have hterm : ∀ r ∈ Finset.range (n - k + 1),
        (n.choose (k + r) : ℝ) * (-(Real.qBracket q (1 - x))) ^ (n - (k + r)) *
          qBernsteinType (k + r) k q x =
        (n.choose k : ℝ) * (Real.qBracket q x) ^ k *
          (((n - k).choose r : ℝ) * (Real.qBracket q (1 - x)) ^ r *
            (-(Real.qBracket q (1 - x))) ^ (n - k - r)) := by
      intro r hr
      have hrle : r ≤ n - k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hch : n.choose (k + r) * (k + r).choose k = n.choose k * (n - k).choose r := by
        have h1 := @Nat.choose_mul n (k + r) k (Nat.le_add_right k r)
        have h2 : k + r - k = r := Nat.add_sub_cancel_left k r
        rw [h2] at h1
        exact h1
      have hchR : (n.choose (k + r) : ℝ) * ((k + r).choose k : ℝ) =
          (n.choose k : ℝ) * ((n - k).choose r : ℝ) := by exact_mod_cast hch
      rw [qBernsteinType_def, Nat.add_sub_cancel_left, Nat.sub_add_eq]
      calc
        (n.choose (k + r) : ℝ) * (-Real.qBracket q (1 - x)) ^ (n - k - r) *
            (((k + r).choose k : ℝ) * (Real.qBracket q x) ^ k *
              (Real.qBracket q (1 - x)) ^ r)
          = ((n.choose (k + r) : ℝ) * ((k + r).choose k : ℝ)) * (Real.qBracket q x) ^ k *
              ((Real.qBracket q (1 - x)) ^ r * (-Real.qBracket q (1 - x)) ^ (n - k - r)) := by ring
        _ = (n.choose k : ℝ) * (Real.qBracket q x) ^ k *
              (((n - k).choose r : ℝ) * (Real.qBracket q (1 - x)) ^ r *
                (-Real.qBracket q (1 - x)) ^ (n - k - r)) := by rw [hchR]; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hbin : (∑ r ∈ Finset.range (n - k + 1),
        ((n - k).choose r : ℝ) * (Real.qBracket q (1 - x)) ^ r *
          (-Real.qBracket q (1 - x)) ^ (n - k - r)) =
        (Real.qBracket q (1 - x) + (-Real.qBracket q (1 - x))) ^ (n - k) := by
      rw [add_pow]
      refine Finset.sum_congr rfl fun r _ ↦ by ring
    rw [hbin, add_neg_cancel]
    by_cases hnk : n = k
    · subst hnk; simp
    · have hpos : n - k ≠ 0 := by omega
      rw [zero_pow hpos, mul_zero, ite_eq_right hnk]
  · have hlt : n < k := Nat.lt_of_not_ge hkn
    rw [ite_eq_right (Nat.ne_of_lt hlt)]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjk : j < k := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hlt
    rw [qBernsteinType_eq_zero_of_lt hjk, mul_zero]

/-- Addition identity $[u + v]_q = [u]_q + q^u [v]_q$ for $q > 0$. -/
theorem qBracket_add_paper {q : ℝ} (hq : 0 < q) (u v : ℝ) :
    Real.qBracket q (u + v) = Real.qBracket q u + q ^ u * Real.qBracket q v :=
  Real.qBracket_add hq u v

/-- Negation identity $[-u]_q = -q^{-u} [u]_q$ for $q > 0$ (repairing the exponent sign on
line 404 of the source). -/
theorem qBracket_neg_paper {q : ℝ} (hq : 0 < q) (u : ℝ) :
    Real.qBracket q (-u) = -(q ^ (-u)) * Real.qBracket q u := by
  by_cases hq1 : q = 1
  · subst hq1; simp
  · have h1q : (1 : ℝ) - q ≠ 0 := sub_ne_zero.mpr (Ne.symm hq1)
    simp only [Real.qBracket_def, hq1, ↓reduceIte]
    rw [Real.rpow_neg hq.le]
    field_simp [hq.ne', h1q]
    ring

/-- Complementary $q$-bracket relation $[1 - x]_q = 1 - q^{1-x} [x]_q$ for $q > 0$. -/
theorem qBracket_one_sub_eq_one_sub_mul {q : ℝ} (hq : 0 < q) (x : ℝ) :
    Real.qBracket q (1 - x) = 1 - q ^ (1 - x) * Real.qBracket q x := by
  have h1 := Real.qBracket_add hq (1 - x) x
  have hsub : 1 - x + x = 1 := sub_add_cancel 1 x
  rw [hsub, Real.qBracket_one] at h1
  linarith

/-- Binomial expansion of $Y_{n+k}(k; x; q)$ (Section 3, Corollary 1, with the
binomial coefficient $\binom{n}{j}$ restored). -/
theorem qBernsteinType_add_eq_sum {q : ℝ} (hq : 0 < q) (n k : ℕ) (x : ℝ) :
    qBernsteinType (n + k) k q x =
      ((n + k).choose k : ℝ) *
        ∑ j ∈ Finset.range (n + 1),
          (n.choose j : ℝ) * (-1 : ℝ) ^ j * q ^ ((j : ℝ) * (1 - x)) *
            (Real.qBracket q x) ^ (j + k) := by
  rw [qBernsteinType_add, qBracket_one_sub_eq_one_sub_mul hq x]
  have hb := add_pow (-(q ^ (1 - x) * Real.qBracket q x)) 1 n
  rw [neg_add_eq_sub] at hb
  rw [hb, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [neg_pow, mul_pow, ← Real.rpow_mul_natCast hq.le, mul_comm (1 - x) (j : ℝ), one_pow (n - j),
    pow_add (Real.qBracket q x) j k]
  ring

private lemma tendsto_qBracket_one (x : ℝ) :
    Tendsto (fun q : ℝ ↦ Real.qBracket q x) (nhds 1) (nhds x) := by
  have hd : HasDerivAt (fun q : ℝ ↦ q ^ x) (x * (1 : ℝ) ^ (x - 1)) 1 :=
    Real.hasDerivAt_rpow_const (Or.inl one_ne_zero)
  rw [Real.one_rpow, mul_one] at hd
  have hslope := hd.tendsto_slope
  have hpunct : Tendsto (fun q : ℝ ↦ Real.qBracket q x) (nhdsWithin 1 {1}ᶜ) (nhds x) := by
    refine hslope.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with q (hq : q ≠ 1)
    rw [Real.qBracket_def, ite_eq_right hq, slope_def_field, Real.one_rpow]
    have hq1 : q - 1 ≠ 0 := sub_ne_zero.mpr hq
    have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq.symm
    field_simp [hq1, h1q]
    ring
  have hsing : Tendsto (fun q : ℝ ↦ Real.qBracket q x) (nhdsWithin 1 {1}) (nhds x) := by
    rw [nhdsWithin_singleton, tendsto_pure_left]
    intro s hs
    simpa [Real.qBracket_one_left] using mem_of_mem_nhds hs
  have huniv : nhds (1 : ℝ) = nhdsWithin 1 ({1}ᶜ ∪ {1}) := by simp
  rw [huniv, nhdsWithin_union]
  exact hpunct.sup hsing

/-- Classical limit $\lim_{q \to 1} Y_n(k; x; q) = B_{k,n}(x)$. -/
theorem tendsto_qBernsteinType_one (n k : ℕ) (x : ℝ) :
    Tendsto (fun q : ℝ ↦ qBernsteinType n k q x) (nhds 1) (nhds (classicalBernstein n k x)) := by
  rw [classicalBernstein_eq_choose]
  have hfn : (fun q : ℝ ↦ qBernsteinType n k q x) =
      fun q ↦ (n.choose k : ℝ) * (Real.qBracket q x) ^ k * (Real.qBracket q (1 - x)) ^ (n - k) := by
    ext q; exact qBernsteinType_def n k q x
  rw [hfn]
  exact ((tendsto_const_nhds.mul ((tendsto_qBracket_one x).pow k)).mul
    ((tendsto_qBracket_one (1 - x)).pow (n - k)))

/-- Remark 1 shifted-index limit $\lim_{q \to 1} Y_{n+k}(k; x; q) = B_{k, n+k}(x)$. -/
theorem tendsto_qBernsteinType_add_one (n k : ℕ) (x : ℝ) :
    Tendsto (fun q : ℝ ↦ qBernsteinType (n + k) k q x) (nhds 1)
      (nhds (classicalBernstein (n + k) k x)) :=
  tendsto_qBernsteinType_one (n + k) k x

/-- Classical limit $\lim_{q \to 1} F_{k,q}(t, x) = F_{k,1}(t, x)$ (Section 3, line 340). -/
theorem tendsto_qBernsteinGenFun_one (k : ℕ) (t x : ℝ) :
    Tendsto (fun q : ℝ ↦ qBernsteinGenFun k q t x) (nhds 1) (nhds (qBernsteinGenFun k 1 t x)) := by
  have hfn : (fun q : ℝ ↦ qBernsteinGenFun k q t x) =
      fun q ↦ ((Real.qBracket q x * t) ^ k / (k.factorial : ℝ)) *
        Real.exp (Real.qBracket q (1 - x) * t) := by
    ext q; exact qBernsteinGenFun_def k q t x
  rw [hfn, qBernsteinGenFun_def, Real.qBracket_one_left, Real.qBracket_one_left]
  exact ((((tendsto_qBracket_one x).mul tendsto_const_nhds).pow k).div_const _).mul
    (Real.continuous_exp.continuousAt.tendsto.comp
      ((tendsto_qBracket_one (1 - x)).mul tendsto_const_nhds))

/-- Generating-function $x$-derivative identity at $q = 1$ (Section 3, lines 456–462):
$\frac{\partial}{\partial x} F_{k+1, 1}(t, x) = t (F_{k, 1}(t, x) - F_{k+1, 1}(t, x))$. -/
theorem hasDerivAt_qBernsteinGenFun_one_succ (k : ℕ) (t x : ℝ) :
    HasDerivAt (fun u ↦ qBernsteinGenFun (k + 1) 1 t u)
      (t * (qBernsteinGenFun k 1 t x - qBernsteinGenFun (k + 1) 1 t x)) x := by
  have hfn : (fun u ↦ qBernsteinGenFun (k + 1) 1 t u) =
      fun u ↦ ((u * t) ^ (k + 1) / (((k + 1).factorial : ℕ) : ℝ)) * Real.exp ((1 - u) * t) := by
    ext u; simp [qBernsteinGenFun_def]
  rw [hfn]
  have hd1 : HasDerivAt (fun u : ℝ ↦ (u * t) ^ (k + 1) / (((k + 1).factorial : ℕ) : ℝ))
      ((((k + 1 : ℕ) : ℝ) * (x * t) ^ k * t) / (((k + 1).factorial : ℕ) : ℝ)) x := by
    have hmul : HasDerivAt (fun u : ℝ ↦ u * t) t x := by
      simpa using (hasDerivAt_id x).mul_const t
    simpa [Nat.add_sub_cancel] using (hmul.pow (k + 1)).div_const (((k + 1).factorial : ℕ) : ℝ)
  have hd2 : HasDerivAt (fun u : ℝ ↦ Real.exp ((1 - u) * t))
      (Real.exp ((1 - x) * t) * (-t)) x := by
    have hsub : HasDerivAt (fun u : ℝ ↦ (1 - u) * t) (-t) x := by
      simpa using ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).mul_const t
    exact hsub.exp
  have hprod := hd1.mul hd2
  convert hprod using 1
  simp only [qBernsteinGenFun_def, Real.qBracket_one_left, Nat.factorial_succ, Nat.cast_mul]
  have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp [hk1, hkf]
  ring

/-- Boundary generating-function $x$-derivative identity at $q = 1$, $k = 0$:
$\frac{\partial}{\partial x} F_{0, 1}(t, x) = -t F_{0, 1}(t, x)$. -/
theorem hasDerivAt_qBernsteinGenFun_one_zero (t x : ℝ) :
    HasDerivAt (fun u ↦ qBernsteinGenFun 0 1 t u) (-(t * qBernsteinGenFun 0 1 t x)) x := by
  have hfn : (fun u ↦ qBernsteinGenFun 0 1 t u) = fun u ↦ Real.exp ((1 - u) * t) := by
    ext u; simp [qBernsteinGenFun_def]
  rw [hfn, qBernsteinGenFun_def]
  have hsub : HasDerivAt (fun u : ℝ ↦ (1 - u) * t) (-t) x := by
    simpa using ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).mul_const t
  convert hsub.exp using 1
  simp [Real.qBracket_one_left]
  ring

/-- Derivative identity at $q = 1$:
$\frac{d}{dx} Y_{n+1}(k+1; x; 1) = (n+1)(Y_n(k; x; 1) - Y_n(k+1; x; 1))$. -/
theorem hasDerivAt_qBernsteinType_one (n k : ℕ) (x : ℝ) :
    HasDerivAt (fun t ↦ qBernsteinType (n + 1) (k + 1) 1 t)
      ((n + 1 : ℝ) * (qBernsteinType n k 1 x - qBernsteinType n (k + 1) 1 x)) x := by
  simpa only [qBernsteinType_one_left] using hasDerivAt_classicalBernstein_succ_succ n k x

/-- Boundary derivative identity at $q = 1$, $k = 0$:
$\frac{d}{dx} Y_{n+1}(0; x; 1) = -(n+1) Y_n(0; x; 1)$. -/
theorem hasDerivAt_qBernsteinType_one_zero (n : ℕ) (x : ℝ) :
    HasDerivAt (fun t ↦ qBernsteinType (n + 1) 0 1 t)
      (-((n + 1 : ℝ) * qBernsteinType n 0 1 x)) x := by
  simpa only [qBernsteinType_one_left] using hasDerivAt_classicalBernstein_zero n x

/-- ($q$-) Bernstein type operator
$\mathbb{Y}_n f(x) = \sum_{j=0}^n f([j]_q / [n]_q) Y_n(j; x; q)$. -/
noncomputable def qBernsteinTypeOp (n : ℕ) (q : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1),
    f (Real.qBracket q j / Real.qBracket q n) * qBernsteinType n j q x

/-- Definitional unfolding of `qBernsteinTypeOp`. -/
theorem qBernsteinTypeOp_def (n : ℕ) (q : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    qBernsteinTypeOp n q f x =
      ∑ j ∈ Finset.range (n + 1),
        f (Real.qBracket q j / Real.qBracket q n) * qBernsteinType n j q x := by
  rw [qBernsteinTypeOp]

/-- At $q = 1$, `qBernsteinTypeOp` reduces to the classical Bernstein operator. -/
@[simp, grind =]
theorem qBernsteinTypeOp_one_left (n : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    qBernsteinTypeOp n 1 f x = classicalBernsteinOp n f x := by
  simp [qBernsteinTypeOp_def, classicalBernsteinOp_def]

end QBernsteinType

end Papers.arxiv_1001_3400
