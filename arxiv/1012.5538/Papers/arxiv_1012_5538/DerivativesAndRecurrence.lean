module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yilmaz Simsek, "Generating functions for
   the Bernstein polynomials: A unified approach to deriving identities for the Bernstein basis
   functions", arXiv:1012.5538 (v1), https://arxiv.org/abs/1012.5538. Original paper copyright
   (c) 2010 Yilmaz Simsek, licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original author is implied. See README.md.
-/

public import Mathlib.Data.Nat.Choose.Multinomial
public import Papers.arxiv_1012_5538.Defs

import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Higher-Order Derivatives and Recurrence Relations for Generalized Bernstein Basis Functions

Higher-order spatial and parameter derivatives of `simsekGenFun`, higher-order spatial derivatives
and first-derivative formulas for `simsekBernstein`, `Polynomial.intervalBernstein`, and
`bernsteinPolynomial`, and convolution-type and two-term recurrence relations from Yilmaz Simsek,
*Generating functions for the Bernstein polynomials: A unified approach to deriving identities for
the Bernstein basis functions* (`arXiv:1012.5538v1`).

## Main declarations

- `Papers.arxiv_1012_5538.iteratedDeriv_x_simsekGenFun`: higher-order $x$-derivative of
  `simsekGenFun`.
- `Papers.arxiv_1012_5538.iteratedDeriv_simsekBernstein_eval`,
  `Papers.arxiv_1012_5538.iteratedDeriv_simsekBernstein`: higher-order $x$-derivative of
  `simsekBernstein` in multinomial form.
- `Papers.arxiv_1012_5538.iteratedDeriv_bernsteinPolynomial_multinomial`,
  `Papers.arxiv_1012_5538.exists_iteratedDeriv_bernsteinPolynomial_typo_ne`,
  `Papers.arxiv_1012_5538.iteratedDeriv_bernsteinPolynomial_choose`: higher-order derivatives of
  `bernsteinPolynomial` on $[0, 1]$, counterexample to the $\binom{n}{j}$ typo, and repaired
  formula with $\binom{l}{j}$.
- `Papers.arxiv_1012_5538.deriv_simsekBernstein_eval`,
  `Papers.arxiv_1012_5538.deriv_simsekBernstein`,
  `Papers.arxiv_1012_5538.deriv_intervalBernstein`,
  `Papers.arxiv_1012_5538.deriv_eval_bernsteinPolynomial`: first-derivative formulas for
  `simsekBernstein`, `Polynomial.intervalBernstein`, and `bernsteinPolynomial`.
- `Papers.arxiv_1012_5538.iteratedDeriv_t_simsekGenFun`: higher-order $t$-derivative of
  `simsekGenFun`.
- `Papers.arxiv_1012_5538.simsekBernstein_eq_sum_recur_eval`,
  `Papers.arxiv_1012_5538.simsekBernstein_eq_sum_recur`,
  `Papers.arxiv_1012_5538.eval_bernsteinPolynomial_eq_sum_recur`: degree-splitting sum identities
  for `simsekBernstein` and `bernsteinPolynomial`.
- `Papers.arxiv_1012_5538.simsekBernstein_recurrence`,
  `Papers.arxiv_1012_5538.simsekGenFun_recurrence_pde`,
  `Papers.arxiv_1012_5538.eval_bernsteinPolynomial_recurrence`: two-term recurrence relation and
  corresponding generating-function series identity.

## Source correspondence

From `arXiv:1012.5538v1`:
- Section 2.3 (Theorem 4, Theorem 5, Remark 10, Corollary 1, Remarks 11–12):
  `iteratedDeriv_x_simsekGenFun`, `iteratedDeriv_simsekBernstein`,
  `iteratedDeriv_bernsteinPolynomial_multinomial`, `iteratedDeriv_bernsteinPolynomial_choose`,
  `deriv_simsekBernstein`, `deriv_intervalBernstein`, `deriv_eval_bernsteinPolynomial`.
- Section 2.4 (Theorem 6, Theorem 7, Remark 13, Corollary 2 / Eq. (2.15), Remarks 14–15):
  `iteratedDeriv_t_simsekGenFun`, `simsekBernstein_eq_sum_recur`,
  `eval_bernsteinPolynomial_eq_sum_recur`, `simsekBernstein_recurrence`,
  `simsekGenFun_recurrence_pde`, `eval_bernsteinPolynomial_recurrence`.

## Formalization notes

- Remark 10 after Theorem 5 (`arXiv:1012.5538v1`): displays $\binom{n}{j}$ in place of
  $\binom{l}{j}$ in the binomial form of $\frac{d^l B_k^n(x)}{dx^l}$; witnessed by
  `exists_iteratedDeriv_bernsteinPolynomial_typo_ne` (`n = 2`, `k = 1`, `l = 1`, `x = 0`) and
  repaired in `iteratedDeriv_bernsteinPolynomial_choose`.
- Index bounds `l ≤ n` on Theorem 5 and Remark 10, `v ≤ n` on Theorem 7 and Remark 13, and
  `1 ≤ n` on Corollary 2 (Eq. (2.15)) and Remark 15 are made explicit so `n - l`, `n - v`, and
  `n - 1` do not truncate below zero.
-/

@[expose] public section

namespace Papers.«arxiv_1012_5538»

section SpatialDerivatives

private lemma contDiff_ofReal_sub_pow (a : ℝ) (k : ℕ) :
    ContDiff ℝ ⊤ (fun x : ℝ ↦ ((x - a : ℝ) : ℂ) ^ k) :=
  (Complex.ofRealCLM.contDiff.comp (contDiff_id.sub contDiff_const)).pow k

private lemma contDiff_cexp_sub_mul (b : ℝ) (t : ℂ) :
    ContDiff ℝ ⊤ (fun x : ℝ ↦ Complex.exp (((b - x : ℝ) : ℂ) * t)) :=
  ((Complex.ofRealCLM.contDiff.comp (contDiff_const.sub contDiff_id)).mul contDiff_const).cexp

private lemma iteratedDeriv_ofReal_sub_pow (a : ℝ) (k j : ℕ) (x₀ : ℝ) :
    iteratedDeriv j (fun x : ℝ ↦ ((x - a : ℝ) : ℂ) ^ k) x₀ =
      (k.descFactorial j : ℂ) * ((x₀ - a : ℝ) : ℂ) ^ (k - j) := by
  induction j generalizing k with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ']
    cases k with
    | zero =>
      have hderiv : deriv (fun x : ℝ ↦ ((x - a : ℝ) : ℂ) ^ 0) = fun _ ↦ 0 := by
        ext x
        simp
      rw [hderiv, iteratedDeriv_fun_const_zero]
      simp
    | succ k =>
      have hderiv :
          deriv (fun x : ℝ ↦ ((x - a : ℝ) : ℂ) ^ (k + 1)) =
            fun x : ℝ ↦ ((k + 1 : ℕ) : ℂ) * ((x - a : ℝ) : ℂ) ^ k := by
        ext x
        have hlin : HasDerivAt (fun y : ℝ ↦ ((y - a : ℝ) : ℂ)) (1 : ℂ) x := by
          convert (Complex.ofRealCLM.hasDerivAt (x := x - a)).scomp x
            ((hasDerivAt_id x).sub_const a) using 1
          · ext y; simp
          · simp
        have hpow := hlin.pow (k + 1)
        simp only [Nat.add_sub_cancel, mul_one] at hpow
        exact hpow.deriv
      rw [hderiv, iteratedDeriv_const_mul_field, ih k, Nat.succ_descFactorial_succ,
        Nat.succ_sub_succ_eq_sub, Nat.cast_mul, mul_assoc]

private lemma iteratedDeriv_cexp_sub_mul (b : ℝ) (t : ℂ) (n : ℕ) (x₀ : ℝ) :
    iteratedDeriv n (fun x : ℝ ↦ Complex.exp (((b - x : ℝ) : ℂ) * t)) x₀ =
      (-t) ^ n * Complex.exp (((b - x₀ : ℝ) : ℂ) * t) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ']
    have hderiv :
        deriv (fun x : ℝ ↦ Complex.exp (((b - x : ℝ) : ℂ) * t)) =
          fun x : ℝ ↦ (-t) * Complex.exp (((b - x : ℝ) : ℂ) * t) := by
      ext x
      have hsub : HasDerivAt (fun y : ℝ ↦ ((b - y : ℝ) : ℂ)) (-1 : ℂ) x := by
        convert (Complex.ofRealCLM.hasDerivAt (x := b - x)).scomp x
          ((hasDerivAt_id x).const_sub b) using 1
        · ext y; simp
        · simp
      have hexp := (hsub.mul_const t).cexp
      rw [hexp.deriv, neg_one_mul, mul_comm]
    rw [hderiv, iteratedDeriv_const_mul_field, ih, ← mul_assoc, ← pow_succ']

private lemma descFactorial_div_factorial_eq {k j : ℕ} (hjk : j ≤ k) :
    (k.descFactorial j : ℂ) / (k.factorial : ℂ) = 1 / ((k - j).factorial : ℂ) := by
  have hkfac : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hkj_fac : ((k - j).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hkdesc : (k.descFactorial j : ℂ) * ((k - j).factorial : ℂ) = (k.factorial : ℂ) := by
    exact_mod_cast (by rw [mul_comm]; exact Nat.factorial_mul_descFactorial hjk)
  rw [div_eq_div_iff hkfac hkj_fac, one_mul, hkdesc]

private lemma ofReal_sub_zpow_eq {a b : ℝ} (hab : a < b) (j : ℕ) (m : ℤ) :
    ((b - a : ℝ) : ℂ) ^ m = ((b - a : ℝ) : ℂ) ^ j * ((b - a : ℝ) : ℂ) ^ (m - j) := by
  have hba_ne : ((b - a : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hab.ne')
  rw [← zpow_natCast ((b - a : ℝ) : ℂ) j, ← zpow_add₀ hba_ne]
  congr 1
  omega

/-- Higher-order spatial derivative of `simsekGenFun` with respect to $x$:
$\frac{\partial^l}{\partial x^l} f_{\mathbb{Y}, k}(x_0, t; a, b, m) =
\sum_{j=0}^l \binom{l}{j} (-1)^{l-j} \frac{t^l}{(b - a)^j}
f_{\mathbb{Y}, k - j}(x_0, t; a, b, m - j)$ for $0 \le a < b$. -/
theorem iteratedDeriv_x_simsekGenFun {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (k : ℕ) (m : ℤ)
    (l : ℕ) (t : ℂ) (x₀ : ℝ) :
    iteratedDeriv l (fun x : ℝ ↦ simsekGenFun (k : ℤ) x t a b m) x₀ =
      ∑ j ∈ Finset.range (l + 1),
        (l.choose j : ℂ) * (-1 : ℂ) ^ (l - j) * (t ^ l / ((b - a : ℝ) : ℂ) ^ j) *
          simsekGenFun ((k : ℤ) - j) x₀ t a b (m - j) := by
  let c : ℂ := t ^ k / (((b - a : ℝ) : ℂ) ^ m * (k.factorial : ℂ))
  have hfn :
      (fun x : ℝ ↦ simsekGenFun (k : ℤ) x t a b m) =
        fun x : ℝ ↦
          c * (((x - a : ℝ) : ℂ) ^ k * Complex.exp (((b - x : ℝ) : ℂ) * t)) := by
    ext x
    rw [simsekGenFun_eq_closedForm ha hab k m x t]
    dsimp [c]
    ring
  rw [hfn, iteratedDeriv_const_mul_field]
  have hmul :=
    iteratedDeriv_fun_mul
      ((contDiff_ofReal_sub_pow a k).contDiffAt (x := x₀) |>.of_le le_top)
      ((contDiff_cexp_sub_mul b t).contDiffAt (x := x₀) |>.of_le le_top) (n := l)
  rw [hmul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjl : j ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [iteratedDeriv_ofReal_sub_pow, iteratedDeriv_cexp_sub_mul]
  by_cases hjk : j ≤ k
  · have hkj_int : (k : ℤ) - (j : ℤ) = ((k - j : ℕ) : ℤ) := by omega
    rw [hkj_int, simsekGenFun_eq_closedForm ha hab (k - j) (m - j) x₀ t]
    have hdesc_div := descFactorial_div_factorial_eq hjk
    have hba_pow := ofReal_sub_zpow_eq hab j m
    have ht_pow : t ^ k * t ^ (l - j) = t ^ l * t ^ (k - j) := by
      rw [← pow_add, ← pow_add, show k + (l - j) = l + (k - j) by omega]
    have hneg_pow : (-t) ^ (l - j) = (-1 : ℂ) ^ (l - j) * t ^ (l - j) := by
      rw [← neg_one_mul t, mul_pow]
    dsimp [c]
    rw [hneg_pow, hba_pow]
    calc
      t ^ k / (((b - a : ℝ) : ℂ) ^ j * ((b - a : ℝ) : ℂ) ^ (m - j) * (k.factorial : ℂ)) *
          ((l.choose j : ℂ) * ((k.descFactorial j : ℂ) * ((x₀ - a : ℝ) : ℂ) ^ (k - j)) *
            ((-1 : ℂ) ^ (l - j) * t ^ (l - j) * Complex.exp (((b - x₀ : ℝ) : ℂ) * t)))
          = (l.choose j : ℂ) * (-1 : ℂ) ^ (l - j) *
              ((t ^ k * t ^ (l - j)) / ((b - a : ℝ) : ℂ) ^ j) *
              (((x₀ - a : ℝ) : ℂ) ^ (k - j) * Complex.exp (((b - x₀ : ℝ) : ℂ) * t) /
                ((b - a : ℝ) : ℂ) ^ (m - j)) *
              ((k.descFactorial j : ℂ) / (k.factorial : ℂ)) := by ring
      _ = (l.choose j : ℂ) * (-1 : ℂ) ^ (l - j) *
            ((t ^ l * t ^ (k - j)) / ((b - a : ℝ) : ℂ) ^ j) *
            (((x₀ - a : ℝ) : ℂ) ^ (k - j) * Complex.exp (((b - x₀ : ℝ) : ℂ) * t) /
              ((b - a : ℝ) : ℂ) ^ (m - j)) *
            (1 / ((k - j).factorial : ℂ)) := by rw [ht_pow, hdesc_div]
      _ = (l.choose j : ℂ) * (-1 : ℂ) ^ (l - j) * (t ^ l / ((b - a : ℝ) : ℂ) ^ j) *
            (t ^ (k - j) * ((x₀ - a : ℝ) : ℂ) ^ (k - j) *
              Complex.exp (((b - x₀ : ℝ) : ℂ) * t) /
              (((b - a : ℝ) : ℂ) ^ (m - j) * ((k - j).factorial : ℂ))) := by ring
  · have hlt : k < j := Nat.lt_of_not_ge hjk
    rw [Nat.descFactorial_eq_zero_iff_lt.mpr hlt, simsekGenFun_of_neg (by omega : (k : ℤ) - j < 0)]
    simp

private lemma multinomial_three_mul_factorial {n l j : ℕ} (hln : l ≤ n) (hjl : j ≤ l) :
    Nat.multinomial Finset.univ ![n - l, l - j, j] * l.factorial =
      (n.factorial / (n - l).factorial) * l.choose j := by
  have hspec := Nat.multinomial_spec Finset.univ ![n - l, l - j, j]
  rw [Fin.prod_univ_three, Fin.sum_univ_three] at hspec
  dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hspec
  have hsum : n - l + (l - j) + j = n := by omega
  rw [hsum] at hspec
  have hch : l.choose j * j.factorial * (l - j).factorial = l.factorial :=
    Nat.choose_mul_factorial_mul_factorial hjl
  have hdvd : (n - l).factorial ∣ n.factorial := Nat.factorial_dvd_factorial (by omega)
  apply Nat.mul_left_cancel (Nat.factorial_pos (n - l))
  calc
    (n - l).factorial * (Nat.multinomial Finset.univ ![n - l, l - j, j] * l.factorial)
        = (n - l).factorial *
            (Nat.multinomial Finset.univ ![n - l, l - j, j] *
              (l.choose j * j.factorial * (l - j).factorial)) := by rw [hch]
    _ = ((n - l).factorial * (l - j).factorial * j.factorial *
            Nat.multinomial Finset.univ ![n - l, l - j, j]) * l.choose j := by ring
    _ = n.factorial * l.choose j := by rw [hspec]
    _ = ((n - l).factorial * (n.factorial / (n - l).factorial)) * l.choose j := by
          rw [Nat.mul_div_cancel' hdvd]
    _ = (n - l).factorial * ((n.factorial / (n - l).factorial) * l.choose j) := by ring

private lemma cast_multinomial_three_mul_factorial {n l j : ℕ} (hln : l ≤ n) (hjl : j ≤ l) :
    (Nat.multinomial Finset.univ ![n - l, l - j, j] : ℝ) * (l.factorial : ℝ) =
      ((n.factorial : ℝ) / ((n - l).factorial : ℝ)) * (l.choose j : ℝ) := by
  have hnat := congrArg (Nat.cast (R := ℝ)) (multinomial_three_mul_factorial hln hjl)
  have hdvd : (n - l).factorial ∣ n.factorial := Nat.factorial_dvd_factorial (by omega)
  have hne : ((n - l).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  push_cast at hnat
  rwa [Nat.cast_div hdvd hne] at hnat

private lemma simsekBernstein_eq_of_params {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≠ b)
    {m : ℕ} (hm : 1 ≤ m) {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Icc a b) {k n : ℕ} (hkn : k ≤ n)
    (x : ℝ) :
    simsekBernstein (k : ℤ) n x a b (m : ℤ) =
      (n.choose k : ℝ) * (x - a) ^ k * (b - x) ^ (n - k) / (b - a) ^ m := by
  have hab_lt : a < b := lt_of_le_of_ne (hx₀.1.trans hx₀.2) hab
  have hb_ne : b ≠ 0 :=
    (lt_of_le_of_ne hb fun h0b ↦ hab (le_antisymm (hx₀.1.trans hx₀.2) (h0b ▸ ha))).ne'
  have hkfac : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  let c : ℂ := ((x - a : ℝ) : ℂ) ^ k / (((b - a : ℝ) : ℂ) ^ m * (k.factorial : ℂ))
  have hgen : ∀ t : ℂ, simsekGenFun (k : ℤ) x t a b (m : ℤ) =
      c * (t ^ k * Complex.exp (((b - x : ℝ) : ℂ) * t)) := fun t ↦ by
    rw [simsekGenFun_natCast_eq_tsum k x t a b hm]
    have hinner : ∀ j : ℕ,
        ∑ l ∈ Finset.range (k + 1),
          ((j + m - 1).choose j : ℂ) * (-1 : ℂ) ^ (k - l) *
            (t ^ k * (x : ℂ) ^ l * (a : ℂ) ^ (j + k - l) *
              (b : ℂ) ^ (-((m : ℤ) + j)) * Complex.exp (((b - x : ℝ) : ℂ) * t)) /
            ((l.factorial : ℂ) * ((k - l).factorial : ℂ)) =
          (((j + m - 1).choose j : ℂ) * (a : ℂ) ^ j * (b : ℂ) ^ (-((m : ℤ) + j))) *
            (t ^ k * ((x - a : ℝ) : ℂ) ^ k * Complex.exp (((b - x : ℝ) : ℂ) * t) /
              (k.factorial : ℂ)) := fun j ↦ by
      have hterm : ∀ l ∈ Finset.range (k + 1),
          ((j + m - 1).choose j : ℂ) * (-1 : ℂ) ^ (k - l) *
            (t ^ k * (x : ℂ) ^ l * (a : ℂ) ^ (j + k - l) *
              (b : ℂ) ^ (-((m : ℤ) + j)) * Complex.exp (((b - x : ℝ) : ℂ) * t)) /
            ((l.factorial : ℂ) * ((k - l).factorial : ℂ)) =
          (((j + m - 1).choose j : ℂ) * (a : ℂ) ^ j * (b : ℂ) ^ (-((m : ℤ) + j)) *
            (t ^ k * Complex.exp (((b - x : ℝ) : ℂ) * t) / (k.factorial : ℂ))) *
            ((x : ℂ) ^ l * (-(a : ℂ)) ^ (k - l) * (k.choose l : ℂ)) := fun l hl ↦ by
        have hlk : l ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
        have hfac_ne : (l.factorial : ℂ) * ((k - l).factorial : ℂ) ≠ 0 :=
          mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
            (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
        have hch : (k.choose l : ℂ) * ((l.factorial : ℂ) * ((k - l).factorial : ℂ)) =
            (k.factorial : ℂ) := by
          exact_mod_cast (by
            rw [← mul_assoc]
            exact Nat.choose_mul_factorial_mul_factorial hlk)
        have hdiv : (1 : ℂ) / ((l.factorial : ℂ) * ((k - l).factorial : ℂ)) =
            (k.choose l : ℂ) / (k.factorial : ℂ) := by
          rw [div_eq_div_iff hfac_ne hkfac, one_mul, hch]
        have hpow_a : (a : ℂ) ^ (j + k - l) = (a : ℂ) ^ j * (a : ℂ) ^ (k - l) := by
          rw [Nat.add_sub_assoc hlk, pow_add]
        have hpow_neg : (-1 : ℂ) ^ (k - l) * (a : ℂ) ^ (k - l) = (-(a : ℂ)) ^ (k - l) := by
          rw [← mul_pow, neg_one_mul]
        rw [hpow_a, div_eq_mul_inv, ← one_div, hdiv, ← hpow_neg]
        ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← add_pow (x : ℂ) (-(a : ℂ)) k,
        ← sub_eq_add_neg, ← Complex.ofReal_sub]
      ring
    simp_rw [hinner]
    have hreal := hasSum_negBinomial_div_pow ha hab_lt hm
    have hmap := hreal.map Complex.ofRealCLM Complex.ofRealCLM.continuous
    dsimp only [Function.comp_def] at hmap
    have hfun :
        (fun j : ℕ ↦
          Complex.ofRealCLM (((j + m - 1).choose j : ℝ) * a ^ j * b ^ (-((m : ℤ) + j)))) =
          fun j : ℕ ↦
            ((j + m - 1).choose j : ℂ) * (a : ℂ) ^ j * (b : ℂ) ^ (-((m : ℤ) + j)) := by
      ext j
      simp [Complex.ofReal_zpow]
    have hlim :
        Complex.ofRealCLM (1 / (b ^ m * (1 - a / b) ^ m)) = 1 / ((b - a : ℝ) : ℂ) ^ m := by
      have hmul : b ^ m * (1 - a / b) ^ m = (b - a) ^ m := by
        rw [← mul_pow, mul_sub, mul_one, mul_div_cancel₀ _ hb_ne]
      simp [hmul]
    rw [hfun, hlim] at hmap
    have hfull := hmap.mul_right
      (t ^ k * ((x - a : ℝ) : ℂ) ^ k * Complex.exp (((b - x : ℝ) : ℂ) * t) / (k.factorial : ℂ))
    rw [hfull.tsum_eq]
    dsimp [c]
    ring
  rw [simsekBernstein_def, funext hgen, iteratedDeriv_const_mul_field]
  have hf1 : ContDiffAt ℂ n (fun t : ℂ ↦ t ^ k) 0 := (contDiff_id.pow k).contDiffAt
  have hf2 : ContDiffAt ℂ n (fun t : ℂ ↦ Complex.exp (((b - x : ℝ) : ℂ) * t)) 0 :=
    (contDiff_const.mul contDiff_id).cexp.contDiffAt
  rw [iteratedDeriv_fun_mul hf1 hf2]
  have hterm : ∀ i : ℕ,
      (n.choose i : ℂ) * iteratedDeriv i (fun t : ℂ ↦ t ^ k) 0 *
          iteratedDeriv (n - i) (fun t : ℂ ↦ Complex.exp (((b - x : ℝ) : ℂ) * t)) 0 =
        if i = k then (n.choose k : ℂ) * (k.factorial : ℂ) * ((b - x : ℝ) : ℂ) ^ (n - k)
        else 0 := fun i ↦ by
    rw [iteratedDeriv_fun_pow_zero, iteratedDeriv_cexp_const_mul]
    simp only [mul_zero, Complex.exp_zero, mul_one]
    split_ifs with hik
    · subst hik
      rfl
    · simp
  simp_rw [hterm]
  rw [Finset.sum_ite_eq']
  have hmem : k ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hkn)
  have hba_ne_c : ((b - a : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hab_lt.ne')
  simp only [hmem, ↓reduceIte]
  have hprod :
      c * ((n.choose k : ℂ) * (k.factorial : ℂ) * ((b - x : ℝ) : ℂ) ^ (n - k)) =
        (((n.choose k : ℝ) * (x - a) ^ k * (b - x) ^ (n - k) / (b - a) ^ m : ℝ) : ℂ) := by
    dsimp [c]
    rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_natCast,
      Complex.ofReal_pow, Complex.ofReal_pow, Complex.ofReal_pow]
    field_simp [hkfac, hba_ne_c]
  rw [hprod, Complex.ofReal_re]

private lemma simsekBernstein_m_sub_one {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (k : ℤ) (n : ℕ)
    (m : ℤ) (x : ℝ) :
    simsekBernstein k n x a b m = simsekBernstein k n x a b (m - 1) / (b - a) := by
  have hba_ne : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  rw [simsekBernstein_eq_zpow_mul_bernsteinInt ha hab k n m x,
    simsekBernstein_eq_zpow_mul_bernsteinInt ha hab k n (m - 1) x]
  have hz : (b - a) ^ ((n : ℤ) - m) = (b - a) ^ ((n : ℤ) - (m - 1)) / (b - a) := by
    rw [div_eq_mul_inv, ← zpow_neg_one, ← zpow_add₀ hba_ne]
    congr 1
    ring
  rw [hz]
  ring

private lemma iteratedDeriv_simsek_poly {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (m : ℤ)
    {k l n : ℕ} (hkn : k ≤ n) (hln : l ≤ n) (x₀ : ℝ) :
    iteratedDeriv l
        (fun x : ℝ ↦ ((n.choose k : ℝ) * (b - a) ^ (-m)) * ((x - a) ^ k * (b - x) ^ (n - k)))
        x₀ =
      ∑ j ∈ Finset.range (l + 1),
        (-1 : ℝ) ^ (l - j) * (Nat.multinomial Finset.univ ![n - l, l - j, j] : ℝ) *
          (l.factorial : ℝ) / (b - a) ^ j *
          simsekBernstein ((k : ℤ) - j) (n - l) x₀ a b (m - j) := by
  have hba_ne : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  rw [iteratedDeriv_const_mul_field]
  have hf1 : ContDiffAt ℝ l (fun x : ℝ ↦ (x - a) ^ k) x₀ :=
    ((contDiff_id.sub contDiff_const).pow k).contDiffAt
  have hf2 : ContDiffAt ℝ l (fun x : ℝ ↦ (b - x) ^ (n - k)) x₀ :=
    ((contDiff_const.sub contDiff_id).pow (n - k)).contDiffAt
  rw [iteratedDeriv_fun_mul hf1 hf2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjl : j ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hdx :
      iteratedDeriv j (fun x : ℝ ↦ (x - a) ^ k) x₀ =
        (k.descFactorial j : ℝ) * (x₀ - a) ^ (k - j) := by
    rw [show (fun x : ℝ ↦ (x - a) ^ k) = fun x ↦ ((x - a) : ℝ) ^ k from rfl,
      iteratedDeriv_comp_sub_const j (fun y : ℝ ↦ y ^ k) a]
    dsimp only
    rw [iteratedDeriv_pow]
  have hdbx :
      iteratedDeriv (l - j) (fun x : ℝ ↦ (b - x) ^ (n - k)) x₀ =
        (-1 : ℝ) ^ (l - j) * ((n - k).descFactorial (l - j) : ℝ) *
          (b - x₀) ^ (n - k - (l - j)) := by
    rw [iteratedDeriv_comp_const_sub (l - j) (fun y : ℝ ↦ y ^ (n - k)) b]
    dsimp only
    rw [smul_eq_mul, iteratedDeriv_pow]
    ring
  rw [hdx, hdbx]
  by_cases hjk : j ≤ k
  · have hkj_int : (k : ℤ) - (j : ℤ) = ((k - j : ℕ) : ℤ) := by omega
    by_cases hlj_nk : l - j ≤ n - k
    · have hkj_nl : k - j ≤ n - l := by omega
      have hsub_eq : n - k - (l - j) = n - l - (k - j) := by omega
      rw [hkj_int, simsekBernstein_eq_eval ha hab (k - j) (n - l) (m - j) x₀, hsub_eq]
      have hnat_fac :
          n.choose k * k.descFactorial j * (n - k).descFactorial (l - j) =
            (n.factorial / (n - l).factorial) * (n - l).choose (k - j) := by
        have h1 := Nat.factorial_mul_descFactorial hjk
        have h2 := Nat.factorial_mul_descFactorial hlj_nk
        have h3 := Nat.choose_mul_factorial_mul_factorial hkn
        have h4 := Nat.choose_mul_factorial_mul_factorial hkj_nl
        have hdvd : (n - l).factorial ∣ n.factorial := Nat.factorial_dvd_factorial (by omega)
        apply Nat.mul_left_cancel
          (Nat.mul_pos (Nat.factorial_pos (k - j)) (Nat.factorial_pos (n - l - (k - j))))
        calc
          (k - j).factorial * (n - l - (k - j)).factorial *
              (n.choose k * k.descFactorial j * (n - k).descFactorial (l - j))
              = n.choose k * ((k - j).factorial * k.descFactorial j) *
                  ((n - l - (k - j)).factorial * (n - k).descFactorial (l - j)) := by ring
          _ = n.choose k * k.factorial * (n - k).factorial := by
                rw [h1]
                rw [← hsub_eq, h2]
          _ = n.factorial := by rw [← h3]
          _ = (n - l).factorial * (n.factorial / (n - l).factorial) :=
                (Nat.mul_div_cancel' hdvd).symm
          _ = ((n - l).choose (k - j) * (k - j).factorial * (n - l - (k - j)).factorial) *
                (n.factorial / (n - l).factorial) := by rw [h4]
          _ = (k - j).factorial * (n - l - (k - j)).factorial *
                ((n.factorial / (n - l).factorial) * (n - l).choose (k - j)) := by ring
      have hreal_fac :
          (n.choose k : ℝ) * (k.descFactorial j : ℝ) * ((n - k).descFactorial (l - j) : ℝ) =
            ((n.factorial : ℝ) / ((n - l).factorial : ℝ)) *
              ((n - l).choose (k - j) : ℝ) := by
        have hcast := congrArg (Nat.cast (R := ℝ)) hnat_fac
        have hdvd : (n - l).factorial ∣ n.factorial := Nat.factorial_dvd_factorial (by omega)
        have hne : ((n - l).factorial : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        push_cast at hcast
        rwa [Nat.cast_div hdvd hne] at hcast
      have hba_zpow : (b - a) ^ (-m) = (b - a) ^ (-(m - (j : ℤ))) / (b - a) ^ j := by
        rw [div_eq_mul_inv, ← zpow_natCast (b - a) j, ← zpow_neg, ← zpow_add₀ hba_ne]
        congr 1
        ring
      calc
        (n.choose k : ℝ) * (b - a) ^ (-m) *
            ((l.choose j : ℝ) * ((k.descFactorial j : ℝ) * (x₀ - a) ^ (k - j)) *
              ((-1 : ℝ) ^ (l - j) * ((n - k).descFactorial (l - j) : ℝ) *
                (b - x₀) ^ (n - l - (k - j))))
            = (-1 : ℝ) ^ (l - j) * (l.choose j : ℝ) *
                ((n.choose k : ℝ) * (k.descFactorial j : ℝ) *
                  ((n - k).descFactorial (l - j) : ℝ)) *
                (b - a) ^ (-m) * (x₀ - a) ^ (k - j) * (b - x₀) ^ (n - l - (k - j)) := by ring
        _ = (-1 : ℝ) ^ (l - j) *
              (((n.factorial : ℝ) / ((n - l).factorial : ℝ)) * (l.choose j : ℝ)) *
              ((b - a) ^ (-(m - (j : ℤ))) / (b - a) ^ j) *
              ((n - l).choose (k - j) : ℝ) * (x₀ - a) ^ (k - j) *
              (b - x₀) ^ (n - l - (k - j)) := by
            rw [hreal_fac, hba_zpow]
            ring
        _ = (-1 : ℝ) ^ (l - j) *
              ((Nat.multinomial Finset.univ ![n - l, l - j, j] : ℝ) * (l.factorial : ℝ)) /
              (b - a) ^ j *
              (((n - l).choose (k - j) : ℝ) * (x₀ - a) ^ (k - j) *
                (b - x₀) ^ (n - l - (k - j)) * (b - a) ^ (-(m - (j : ℤ)))) := by
            rw [← cast_multinomial_three_mul_factorial hln hjl]
            ring
        _ = _ := by ring
    · have hlt : n - k < l - j := Nat.lt_of_not_ge hlj_nk
      rw [Nat.descFactorial_eq_zero_iff_lt.mpr hlt, hkj_int,
        simsekBernstein_eq_of_lt ha hab (by omega : n - l < k - j)]
      simp
  · have hlt : k < j := Nat.lt_of_not_ge hjk
    rw [Nat.descFactorial_eq_zero_iff_lt.mpr hlt,
      simsekBernstein_of_neg (by omega : (k : ℤ) - j < 0)]
    simp

/-- Higher-order spatial derivative of `simsekBernstein` for all $0 \le a < b$, $m \in \mathbb{Z}$,
$k, l, n \in \mathbb{N}$ with $l \le n$, and $x_0 \in \mathbb{R}$. -/
theorem iteratedDeriv_simsekBernstein_eval {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (m : ℤ)
    (k l n : ℕ) (hln : l ≤ n) (x₀ : ℝ) :
    iteratedDeriv l (fun x : ℝ ↦ simsekBernstein (k : ℤ) n x a b m) x₀ =
      ∑ j ∈ Finset.range (l + 1),
        (-1 : ℝ) ^ (l - j) * (Nat.multinomial Finset.univ ![n - l, l - j, j] : ℝ) *
          (l.factorial : ℝ) / (b - a) ^ j *
          simsekBernstein ((k : ℤ) - j) (n - l) x₀ a b (m - j) := by
  by_cases hkn : k ≤ n
  · have hfn :
        (fun x : ℝ ↦ simsekBernstein (k : ℤ) n x a b m) =
          fun x : ℝ ↦ ((n.choose k : ℝ) * (b - a) ^ (-m)) * ((x - a) ^ k * (b - x) ^ (n - k)) := by
      ext x
      rw [simsekBernstein_eq_eval ha hab k n m x]
      ring
    rw [hfn]
    exact iteratedDeriv_simsek_poly ha hab m hkn hln x₀
  · have hlt : n < k := Nat.lt_of_not_ge hkn
    have hfn : (fun x : ℝ ↦ simsekBernstein (k : ℤ) n x a b m) = fun _ ↦ 0 := by
      ext x
      exact simsekBernstein_eq_of_lt ha hab hlt m x
    rw [hfn, iteratedDeriv_fun_const_zero]
    symm
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjl : j ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    by_cases hjk : j ≤ k
    · have hkj_int : (k : ℤ) - (j : ℤ) = ((k - j : ℕ) : ℤ) := by omega
      rw [hkj_int, simsekBernstein_eq_of_lt ha hab (by omega : n - l < k - j), mul_zero]
    · rw [simsekBernstein_of_neg (by omega : (k : ℤ) - j < 0), mul_zero]

/-- Higher-order spatial derivative of `simsekBernstein` under the interval hypotheses $0 \le a$,
$0 \le b$, $a \ne b$, $m \ge 1$, $x_0 \in [a, b]$, $k \le n$, and $l \le n$. -/
theorem iteratedDeriv_simsekBernstein {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≠ b)
    {m : ℕ} (hm : 1 ≤ m) {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Icc a b) {k l n : ℕ} (hkn : k ≤ n)
    (hln : l ≤ n) :
    iteratedDeriv l (fun x : ℝ ↦ simsekBernstein (k : ℤ) n x a b (m : ℤ)) x₀ =
      ∑ j ∈ Finset.range (l + 1),
        (-1 : ℝ) ^ (l - j) * (Nat.multinomial Finset.univ ![n - l, l - j, j] : ℝ) *
          (l.factorial : ℝ) / (b - a) ^ j *
          simsekBernstein ((k : ℤ) - j) (n - l) x₀ a b ((m : ℤ) - j) := by
  have hab_lt : a < b := lt_of_le_of_ne (hx₀.1.trans hx₀.2) hab
  have hfn :
      (fun x : ℝ ↦ simsekBernstein (k : ℤ) n x a b (m : ℤ)) =
        fun x : ℝ ↦
          ((n.choose k : ℝ) * (b - a) ^ (-(m : ℤ))) * ((x - a) ^ k * (b - x) ^ (n - k)) := by
    ext x
    rw [simsekBernstein_eq_of_params ha hb hab hm hx₀ hkn x, zpow_neg, zpow_natCast, div_eq_mul_inv]
    ring
  rw [hfn]
  exact iteratedDeriv_simsek_poly ha hab_lt (m : ℤ) hkn hln x₀

/-- Higher-order derivative of `bernsteinPolynomial ℝ n k` on $[0, 1]$ in multinomial form for
$l \le n$. -/
theorem iteratedDeriv_bernsteinPolynomial_multinomial (k l n : ℕ) (hln : l ≤ n) (x₀ : ℝ) :
    iteratedDeriv l (fun x : ℝ ↦ (bernsteinPolynomial ℝ n k).eval x) x₀ =
      ∑ j ∈ Finset.range (l + 1),
        (-1 : ℝ) ^ (l - j) * (Nat.multinomial Finset.univ ![n - l, l - j, j] : ℝ) *
          (l.factorial : ℝ) * (Polynomial.bernsteinInt ℝ (n - l) ((k : ℤ) - j)).eval x₀ := by
  have hfn :
      (fun x : ℝ ↦ (bernsteinPolynomial ℝ n k).eval x) =
        fun x : ℝ ↦ simsekBernstein (k : ℤ) n x 0 1 (n : ℤ) := by
    ext x
    exact (simsekBernstein_zero_one_eq_bernsteinPolynomial k n x (n : ℤ)).symm
  rw [hfn, iteratedDeriv_simsekBernstein_eval le_rfl zero_lt_one (n : ℤ) k l n hln x₀]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [simsekBernstein_eq_zpow_mul_bernsteinInt le_rfl zero_lt_one]
  simp

/-- Higher-order derivative of `bernsteinPolynomial ℝ n k` on $[0, 1]$ in binomial form with
$\binom{l}{j}$ for $l \le n$. -/
theorem iteratedDeriv_bernsteinPolynomial_choose (k l n : ℕ) (hln : l ≤ n) (x₀ : ℝ) :
    iteratedDeriv l (fun x : ℝ ↦ (bernsteinPolynomial ℝ n k).eval x) x₀ =
      (n.factorial : ℝ) / ((n - l).factorial : ℝ) *
        ∑ j ∈ Finset.range (l + 1),
          (-1 : ℝ) ^ (l - j) * (l.choose j : ℝ) *
            (Polynomial.bernsteinInt ℝ (n - l) ((k : ℤ) - j)).eval x₀ := by
  rw [iteratedDeriv_bernsteinPolynomial_multinomial k l n hln x₀, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjl : j ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [mul_assoc ((-1 : ℝ) ^ (l - j)), cast_multinomial_three_mul_factorial hln hjl]
  ring

/-- Counterexample showing the discrepancy $\binom{n}{j}$ in place of $\binom{l}{j}$ in the
binomial higher-derivative remark, evaluated at $n = 2$, $k = 1$, $l = 1$, $x_0 = 0$. -/
theorem exists_iteratedDeriv_bernsteinPolynomial_typo_ne :
    ∃ (k l n : ℕ) (x₀ : ℝ), k ≤ n ∧ l ≤ n ∧ x₀ ∈ Set.Icc (0 : ℝ) 1 ∧
      iteratedDeriv l (fun x : ℝ ↦ (bernsteinPolynomial ℝ n k).eval x) x₀ ≠
        (n.factorial : ℝ) / ((n - l).factorial : ℝ) *
          ∑ j ∈ Finset.range (l + 1),
            (-1 : ℝ) ^ (l - j) * (n.choose j : ℝ) *
              (Polynomial.bernsteinInt ℝ (n - l) ((k : ℤ) - j)).eval x₀ := by
  refine ⟨1, 1, 2, 0, by norm_num, by norm_num, ⟨le_rfl, zero_le_one⟩, ?_⟩
  rw [iteratedDeriv_bernsteinPolynomial_choose 1 1 2 (by norm_num) 0]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero, sub_zero,
    Nat.cast_one, show (2 - 1 : ℕ) = 1 by norm_num,
    show (1 : ℤ) - (1 : ℤ) = ((0 : ℕ) : ℤ) by norm_num,
    Polynomial.bernsteinInt_zero_right, bernsteinPolynomial.eval_at_0]
  norm_num

/-- General first spatial derivative of `simsekBernstein` for all $0 \le a < b$,
$m, k \in \mathbb{Z}$, $n \in \mathbb{N}$, and $x_0 \in \mathbb{R}$. -/
theorem deriv_simsekBernstein_eval {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (m k : ℤ) (n : ℕ)
    (x₀ : ℝ) :
    deriv (fun x : ℝ ↦ simsekBernstein k n x a b m) x₀ =
      (n : ℝ) *
        ((simsekBernstein (k - 1) (n - 1) x₀ a b (m - 1) -
          simsekBernstein k (n - 1) x₀ a b (m - 1)) / (b - a)) := by
  have hfn :
      (fun x : ℝ ↦ simsekBernstein k n x a b m) =
        fun x : ℝ ↦
          (b - a) ^ ((n : ℤ) - m) *
            (Polynomial.bernsteinInt ℝ n k).eval ((x - a) / (b - a)) := by
    ext x
    exact simsekBernstein_eq_zpow_mul_bernsteinInt ha hab k n m x
  have hlin : HasDerivAt (fun x : ℝ ↦ (x - a) / (b - a)) (1 / (b - a)) x₀ := by
    simpa using ((hasDerivAt_id x₀).sub_const a).div_const (b - a)
  have hcomp :
      HasDerivAt
        (fun x : ℝ ↦
          (b - a) ^ ((n : ℤ) - m) *
            (Polynomial.bernsteinInt ℝ n k).eval ((x - a) / (b - a)))
        ((b - a) ^ ((n : ℤ) - m) *
          ((Polynomial.bernsteinInt ℝ n k).derivative.eval ((x₀ - a) / (b - a)) *
            (1 / (b - a))))
        x₀ :=
    (((Polynomial.bernsteinInt ℝ n k).hasDerivAt ((x₀ - a) / (b - a))).comp x₀ hlin).const_mul _
  rw [hfn, hcomp.deriv, Polynomial.derivative_bernsteinInt]
  simp only [Polynomial.eval_mul, Polynomial.eval_natCast, Polynomial.eval_sub]
  cases n with
  | zero => simp
  | succ n' =>
    have hexp : ((n' + 1 : ℕ) : ℤ) - m = ((n' : ℕ) : ℤ) - (m - 1) := by omega
    rw [Nat.add_sub_cancel, hexp]
    rw [simsekBernstein_eq_zpow_mul_bernsteinInt ha hab (k - 1) n' (m - 1) x₀,
      simsekBernstein_eq_zpow_mul_bernsteinInt ha hab k n' (m - 1) x₀]
    ring

/-- First spatial derivative of `simsekBernstein` under the interval hypotheses $0 \le a$,
$0 \le b$, $a \ne b$, $m \ge 1$, $x_0 \in [a, b]$, and $k \le n$. -/
theorem deriv_simsekBernstein {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≠ b) {m : ℕ}
    (hm : 1 ≤ m) {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Icc a b) {k n : ℕ} (hkn : k ≤ n) :
    deriv (fun x : ℝ ↦ simsekBernstein (k : ℤ) n x a b (m : ℤ)) x₀ =
      (n : ℝ) *
        ((simsekBernstein ((k : ℤ) - 1) (n - 1) x₀ a b ((m : ℤ) - 1) -
          simsekBernstein (k : ℤ) (n - 1) x₀ a b ((m : ℤ) - 1)) / (b - a)) := by
  have hab_lt : a < b := lt_of_le_of_ne (hx₀.1.trans hx₀.2) hab
  cases n with
  | zero =>
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hkn
    have hconst :
        (fun x : ℝ ↦ simsekBernstein (k : ℤ) 0 x a b (m : ℤ)) = fun _ ↦ 1 / (b - a) ^ m := by
      ext x
      rw [simsekBernstein_eq_of_params ha hb hab hm hx₀ hkn x]
      simp [hk0]
    rw [hconst, deriv_const]
    simp
  | succ n' =>
    have h1 :
        deriv (fun x : ℝ ↦ simsekBernstein (k : ℤ) (n' + 1) x a b (m : ℤ)) x₀ =
          iteratedDeriv 1 (fun x : ℝ ↦ simsekBernstein (k : ℤ) (n' + 1) x a b (m : ℤ)) x₀ := by
      rw [iteratedDeriv_one]
    rw [h1, iteratedDeriv_simsekBernstein ha hb hab hm hx₀ hkn (Nat.succ_pos n'),
      Finset.sum_range_succ, Finset.sum_range_one]
    have hmult0 : Nat.multinomial Finset.univ ![n' + 1 - 1, 1 - 0, 0] = n' + 1 := by
      rw [Nat.add_sub_cancel, Nat.sub_zero, Nat.multinomial_univ_three, Nat.factorial_one,
        Nat.factorial_zero, mul_one, mul_one, Nat.factorial_succ]
      exact Nat.mul_div_cancel _ (Nat.factorial_pos n')
    have hmult1 : Nat.multinomial Finset.univ ![n' + 1 - 1, 1 - 1, 1] = n' + 1 := by
      rw [Nat.add_sub_cancel, Nat.sub_self, Nat.multinomial_univ_three, Nat.factorial_zero,
        Nat.factorial_one, mul_one, mul_one, Nat.factorial_succ]
      exact Nat.mul_div_cancel _ (Nat.factorial_pos n')
    simp only [Nat.cast_zero, sub_zero, Nat.cast_one, Nat.factorial_one, pow_zero, pow_one,
      mul_one, div_one, hmult0, hmult1]
    rw [Nat.add_sub_cancel, simsekBernstein_m_sub_one ha hab_lt (k : ℤ) n' (m : ℤ) x₀]
    push_cast
    ring

/-- First spatial derivative of `Polynomial.intervalBernstein` for $a < b$. -/
theorem deriv_intervalBernstein {a b : ℝ} (hab : a < b) (k n : ℕ) (x₀ : ℝ) :
    deriv (fun x : ℝ ↦ Polynomial.intervalBernstein a b n k x) x₀ =
      (n : ℝ) *
        (((Polynomial.bernsteinInt ℝ (n - 1) ((k : ℤ) - 1)).eval ((x₀ - a) / (b - a)) -
          Polynomial.intervalBernstein a b (n - 1) k x₀) / (b - a)) := by
  have h0b : (0 : ℝ) < b - a := sub_pos.mpr hab
  have hfn :
      (fun x : ℝ ↦ Polynomial.intervalBernstein a b n k x) =
        fun x : ℝ ↦ simsekBernstein (k : ℤ) n (x - a) 0 (b - a) (n : ℤ) := by
    ext x
    rw [simsekBernstein_eq_intervalBernstein le_rfl h0b, Polynomial.intervalBernstein_def,
      Polynomial.intervalBernstein_def, sub_zero, sub_zero]
  rw [hfn, deriv_comp_sub_const (fun y : ℝ ↦ simsekBernstein (k : ℤ) n y 0 (b - a) (n : ℤ)) a]
  rw [deriv_simsekBernstein_eval le_rfl h0b (n : ℤ) (k : ℤ) n (x₀ - a)]
  cases n with
  | zero => simp
  | succ n' =>
    have hexp : ((n' + 1 : ℕ) : ℤ) - 1 = (n' : ℤ) := by omega
    rw [Nat.add_sub_cancel, hexp]
    rw [simsekBernstein_eq_zpow_mul_bernsteinInt le_rfl h0b,
      simsekBernstein_eq_zpow_mul_bernsteinInt le_rfl h0b]
    simp only [sub_zero, sub_self, zpow_zero, one_mul, Polynomial.bernsteinInt_natCast,
      ← Polynomial.intervalBernstein_def]

/-- First derivative of `bernsteinPolynomial ℝ n k` evaluated at $x_0 \in \mathbb{R}$. -/
theorem deriv_eval_bernsteinPolynomial (k n : ℕ) (x₀ : ℝ) :
    deriv (fun x : ℝ ↦ (bernsteinPolynomial ℝ n k).eval x) x₀ =
      (n : ℝ) *
        ((Polynomial.bernsteinInt ℝ (n - 1) ((k : ℤ) - 1)).eval x₀ -
          (bernsteinPolynomial ℝ (n - 1) k).eval x₀) := by
  have h := deriv_intervalBernstein zero_lt_one k n x₀
  simpa [Polynomial.intervalBernstein_def] using h

end SpatialDerivatives

section ParameterDerivativesAndRecurrence

private lemma contDiff_simsekGenFun_t {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (k m : ℤ) (x : ℝ) :
    ContDiff ℂ ⊤ (fun t : ℂ ↦ simsekGenFun k x t a b m) := by
  rcases lt_or_ge k 0 with hk | hk
  · simp [simsekGenFun_of_neg hk, contDiff_const]
  · obtain ⟨k', rfl⟩ := Int.eq_ofNat_of_zero_le hk
    have hfn :
        (fun t : ℂ ↦ simsekGenFun (k' : ℤ) x t a b m) =
          fun t : ℂ ↦
            t ^ k' * ((x - a : ℝ) : ℂ) ^ k' * Complex.exp (((b - x : ℝ) : ℂ) * t) /
              (((b - a : ℝ) : ℂ) ^ m * (k'.factorial : ℂ)) := by
      ext t
      exact simsekGenFun_eq_closedForm ha hab k' m x t
    rw [hfn]
    exact ((((contDiff_id.pow k').mul contDiff_const).mul
      (contDiff_const.mul contDiff_id).cexp).div_const _)

/-- Higher-order derivative of `simsekGenFun` with respect to $t$:
$\frac{\partial^v}{\partial t^v} f_{\mathbb{Y}, k}(x, t_0; a, b, m) =
\sum_{j=0}^v (b - a)^{v - j} \mathbb{Y}_j^v(x; a, b, v)
f_{\mathbb{Y}, k - j}(x, t_0; a, b, m - j)$ for $0 \le a < b$. -/
theorem iteratedDeriv_t_simsekGenFun {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (k : ℕ) (m : ℤ)
    (v : ℕ) (x : ℝ) (t₀ : ℂ) :
    iteratedDeriv v (fun t : ℂ ↦ simsekGenFun (k : ℤ) x t a b m) t₀ =
      ∑ j ∈ Finset.range (v + 1),
        (((b - a) ^ (v - j) * simsekBernstein (j : ℤ) v x a b (v : ℤ) : ℝ) : ℂ) *
          simsekGenFun ((k : ℤ) - j) x t₀ a b (m - j) := by
  have hba_ne_r : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  let c : ℂ := ((x - a : ℝ) : ℂ) ^ k / (((b - a : ℝ) : ℂ) ^ m * (k.factorial : ℂ))
  have hfn :
      (fun t : ℂ ↦ simsekGenFun (k : ℤ) x t a b m) =
        fun t : ℂ ↦ c * (t ^ k * Complex.exp (((b - x : ℝ) : ℂ) * t)) := by
    ext t
    rw [simsekGenFun_eq_closedForm ha hab k m x t]
    dsimp [c]
    ring
  rw [hfn, iteratedDeriv_const_mul_field]
  have hf1 : ContDiffAt ℂ v (fun t : ℂ ↦ t ^ k) t₀ := (contDiff_id.pow k).contDiffAt
  have hf2 : ContDiffAt ℂ v (fun t : ℂ ↦ Complex.exp (((b - x : ℝ) : ℂ) * t)) t₀ :=
    (contDiff_const.mul contDiff_id).cexp.contDiffAt
  rw [iteratedDeriv_fun_mul hf1 hf2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjv : j ≤ v := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [iteratedDeriv_pow, iteratedDeriv_cexp_const_mul]
  by_cases hjk : j ≤ k
  · have hkj_int : (k : ℤ) - (j : ℤ) = ((k - j : ℕ) : ℤ) := by omega
    rw [hkj_int, simsekGenFun_eq_closedForm ha hab (k - j) (m - j) x t₀,
      simsekBernstein_eq_eval ha hab j v (v : ℤ) x]
    have hdesc_div := descFactorial_div_factorial_eq hjk
    have hxa_pow :
        ((x - a : ℝ) : ℂ) ^ k = ((x - a : ℝ) : ℂ) ^ j * ((x - a : ℝ) : ℂ) ^ (k - j) := by
      rw [← pow_add, Nat.add_sub_of_le hjk]
    have hba_zpow_r : (b - a) ^ (v - j) * (b - a) ^ (-(v : ℤ)) = ((b - a) ^ j)⁻¹ := by
      rw [← zpow_natCast (b - a) (v - j), ← zpow_add₀ hba_ne_r, ← zpow_natCast (b - a) j,
        ← zpow_neg]
      congr 1
      omega
    have hba_pow := ofReal_sub_zpow_eq hab j m
    have hcoeff_cast :
        (((b - a) ^ (v - j) * ((v.choose j : ℝ) * (x - a) ^ j * (b - x) ^ (v - j) *
            (b - a) ^ (-(v : ℤ))) : ℝ) : ℂ) =
          (v.choose j : ℂ) * ((x - a : ℝ) : ℂ) ^ j * ((b - x : ℝ) : ℂ) ^ (v - j) /
            ((b - a : ℝ) : ℂ) ^ j := by
      have hreal :
          (b - a) ^ (v - j) * ((v.choose j : ℝ) * (x - a) ^ j * (b - x) ^ (v - j) *
              (b - a) ^ (-(v : ℤ))) =
            (v.choose j : ℝ) * (x - a) ^ j * (b - x) ^ (v - j) / (b - a) ^ j := by
        rw [show (b - a) ^ (v - j) * ((v.choose j : ℝ) * (x - a) ^ j * (b - x) ^ (v - j) *
              (b - a) ^ (-(v : ℤ))) =
            (v.choose j : ℝ) * (x - a) ^ j * (b - x) ^ (v - j) *
              ((b - a) ^ (v - j) * (b - a) ^ (-(v : ℤ))) by ring,
          hba_zpow_r, div_eq_mul_inv]
      rw [hreal]
      push_cast
      ring
    rw [hcoeff_cast]
    dsimp [c]
    rw [hxa_pow, hba_pow]
    calc
      ((x - a : ℝ) : ℂ) ^ j * ((x - a : ℝ) : ℂ) ^ (k - j) /
          (((b - a : ℝ) : ℂ) ^ j * ((b - a : ℝ) : ℂ) ^ (m - j) * (k.factorial : ℂ)) *
          ((v.choose j : ℂ) * ((k.descFactorial j : ℂ) * t₀ ^ (k - j)) *
            (((b - x : ℝ) : ℂ) ^ (v - j) * Complex.exp (((b - x : ℝ) : ℂ) * t₀)))
          = (v.choose j : ℂ) * ((x - a : ℝ) : ℂ) ^ j * ((b - x : ℝ) : ℂ) ^ (v - j) /
              ((b - a : ℝ) : ℂ) ^ j *
              (t₀ ^ (k - j) * ((x - a : ℝ) : ℂ) ^ (k - j) *
                Complex.exp (((b - x : ℝ) : ℂ) * t₀) / ((b - a : ℝ) : ℂ) ^ (m - j)) *
              ((k.descFactorial j : ℂ) / (k.factorial : ℂ)) := by ring
      _ = (v.choose j : ℂ) * ((x - a : ℝ) : ℂ) ^ j * ((b - x : ℝ) : ℂ) ^ (v - j) /
            ((b - a : ℝ) : ℂ) ^ j *
            (t₀ ^ (k - j) * ((x - a : ℝ) : ℂ) ^ (k - j) *
              Complex.exp (((b - x : ℝ) : ℂ) * t₀) / ((b - a : ℝ) : ℂ) ^ (m - j)) *
            (1 / ((k - j).factorial : ℂ)) := by rw [hdesc_div]
      _ = _ := by ring
  · have hlt : k < j := Nat.lt_of_not_ge hjk
    rw [Nat.descFactorial_eq_zero_iff_lt.mpr hlt, simsekGenFun_of_neg (by omega : (k : ℤ) - j < 0)]
    simp

/-- General degree-splitting sum identity for `simsekBernstein` for all $0 \le a < b$,
$m \in \mathbb{Z}$, $k, v, n \in \mathbb{N}$ with $v \le n$, and $x \in \mathbb{R}$. -/
theorem simsekBernstein_eq_sum_recur_eval {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (m : ℤ)
    (k v n : ℕ) (hvn : v ≤ n) (x : ℝ) :
    simsekBernstein (k : ℤ) n x a b m =
      ∑ j ∈ Finset.range (v + 1),
        (b - a) ^ (v - j) * simsekBernstein (j : ℤ) v x a b (v : ℤ) *
          simsekBernstein ((k : ℤ) - j) (n - v) x a b (m - j) := by
  rw [simsekBernstein_def]
  conv_lhs => rw [← Nat.sub_add_cancel hvn]
  rw [iteratedDeriv_eq_iterate, Function.iterate_add, Function.comp_apply,
    ← iteratedDeriv_eq_iterate, ← iteratedDeriv_eq_iterate]
  have hfun :
      iteratedDeriv v (fun t : ℂ ↦ simsekGenFun (k : ℤ) x t a b m) =
        fun t : ℂ ↦
          ∑ j ∈ Finset.range (v + 1),
            (((b - a) ^ (v - j) * simsekBernstein (j : ℤ) v x a b (v : ℤ) : ℝ) : ℂ) *
              simsekGenFun ((k : ℤ) - j) x t a b (m - j) :=
    funext fun t ↦ iteratedDeriv_t_simsekGenFun ha hab k m v x t
  rw [hfun, iteratedDeriv_fun_sum]
  · simp_rw [iteratedDeriv_const_mul_field, Complex.re_sum, Complex.re_ofReal_mul,
      ← simsekBernstein_def]
  · intro j _
    exact (contDiff_const.mul
      (contDiff_simsekGenFun_t ha hab ((k : ℤ) - j) (m - j) x)).contDiffAt.of_le le_top

/-- Degree-splitting sum identity for `simsekBernstein` under the interval hypotheses $0 \le a$,
$0 \le b$, $a \ne b$, $m \ge 1$, $x \in [a, b]$, $k \le n$, and $v \le n$. -/
theorem simsekBernstein_eq_sum_recur {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≠ b)
    {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : x ∈ Set.Icc a b) {k v n : ℕ} (hkn : k ≤ n)
    (hvn : v ≤ n) :
    simsekBernstein (k : ℤ) n x a b (m : ℤ) =
      ∑ j ∈ Finset.range (v + 1),
        (b - a) ^ (v - j) * simsekBernstein (j : ℤ) v x a b (v : ℤ) *
          simsekBernstein ((k : ℤ) - j) (n - v) x a b ((m : ℤ) - j) := by
  have hab_lt : a < b := lt_of_le_of_ne (hx.1.trans hx.2) hab
  have hba_ne : b - a ≠ 0 := sub_ne_zero.mpr hab_lt.ne'
  rw [simsekBernstein_eq ha hb hab hm hx hkn]
  let w : ℝ := (x - a) ^ k * (b - x) ^ (n - k) / (b - a) ^ m
  have hterm : ∀ j ∈ Finset.range (v + 1),
      (b - a) ^ (v - j) * simsekBernstein (j : ℤ) v x a b (v : ℤ) *
          simsekBernstein ((k : ℤ) - j) (n - v) x a b ((m : ℤ) - j) =
        ((if j ≤ k then (v.choose j : ℝ) * ((n - v).choose (k - j) : ℝ) else 0) * w) := by
    intro j hj
    have hjv : j ≤ v := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    by_cases hjk : j ≤ k
    · have hkj_int : (k : ℤ) - (j : ℤ) = ((k - j : ℕ) : ℤ) := by omega
      simp only [hjk, ↓reduceIte]
      rw [hkj_int, simsekBernstein_eq_eval ha hab_lt j v (v : ℤ) x,
        simsekBernstein_eq_eval ha hab_lt (k - j) (n - v) ((m : ℤ) - j) x]
      by_cases hkj_nv : k - j ≤ n - v
      · have hxa : (x - a) ^ j * (x - a) ^ (k - j) = (x - a) ^ k := by
          rw [← pow_add, Nat.add_sub_of_le hjk]
        have hbx : (b - x) ^ (v - j) * (b - x) ^ (n - v - (k - j)) = (b - x) ^ (n - k) := by
          rw [← pow_add, show v - j + (n - v - (k - j)) = n - k by omega]
        have hba :
            (b - a) ^ (v - j) * (b - a) ^ (-(v : ℤ)) * (b - a) ^ (-((m : ℤ) - j)) =
              ((b - a) ^ m)⁻¹ := by
          rw [← zpow_natCast (b - a) (v - j), ← zpow_add₀ hba_ne, ← zpow_add₀ hba_ne,
            ← zpow_natCast (b - a) m, ← zpow_neg]
          congr 1
          rw [Nat.cast_sub hjv]
          ring
        dsimp [w]
        calc
          (b - a) ^ (v - j) *
              ((v.choose j : ℝ) * (x - a) ^ j * (b - x) ^ (v - j) * (b - a) ^ (-(v : ℤ))) *
              (((n - v).choose (k - j) : ℝ) * (x - a) ^ (k - j) *
                (b - x) ^ (n - v - (k - j)) * (b - a) ^ (-((m : ℤ) - j)))
              = (v.choose j : ℝ) * ((n - v).choose (k - j) : ℝ) *
                  ((x - a) ^ j * (x - a) ^ (k - j)) *
                  ((b - x) ^ (v - j) * (b - x) ^ (n - v - (k - j))) *
                  ((b - a) ^ (v - j) * (b - a) ^ (-(v : ℤ)) *
                    (b - a) ^ (-((m : ℤ) - j))) := by ring
          _ = (v.choose j : ℝ) * ((n - v).choose (k - j) : ℝ) * (x - a) ^ k * (b - x) ^ (n - k) *
                ((b - a) ^ m)⁻¹ := by rw [hxa, hbx, hba]
          _ = _ := by rw [div_eq_mul_inv]; ring
      · have hlt : n - v < k - j := Nat.lt_of_not_ge hkj_nv
        rw [Nat.choose_eq_zero_of_lt hlt]
        simp
    · simp only [hjk, ↓reduceIte, simsekBernstein_of_neg (by omega : (k : ℤ) - j < 0)]
      simp
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
  have hvand := congrArg (Nat.cast (R := ℝ)) (Nat.add_choose_eq v (n - v) k)
  rw [Nat.add_sub_of_le hvn, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hvand
  push_cast at hvand
  have hsum_eq :
      ∑ j ∈ Finset.range (v + 1),
          (if j ≤ k then (v.choose j : ℝ) * ((n - v).choose (k - j) : ℝ) else 0) =
        ∑ j ∈ Finset.range (k + 1), (v.choose j : ℝ) * ((n - v).choose (k - j) : ℝ) := by
    rw [← Finset.sum_filter]
    have hfilt :
        (Finset.range (v + 1)).filter (fun j ↦ j ≤ k) = Finset.range (min v k + 1) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [hfilt]
    rcases le_or_gt v k with hvk | hkv
    · rw [min_eq_left hvk]
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun j hj hnot ↦ ?_
      simp only [Finset.mem_range] at hj hnot
      rw [Nat.choose_eq_zero_of_lt (by omega : v < j)]
      simp
    · rw [min_eq_right hkv.le]
  rw [hsum_eq, ← hvand]
  dsimp [w]
  ring

/-- Degree-splitting sum identity for `bernsteinPolynomial` on $[0, 1]$ for $v \le n$. -/
theorem eval_bernsteinPolynomial_eq_sum_recur (k v n : ℕ) (hvn : v ≤ n) (x : ℝ) :
    (bernsteinPolynomial ℝ n k).eval x =
      ∑ j ∈ Finset.range (v + 1),
        (bernsteinPolynomial ℝ v j).eval x *
          (Polynomial.bernsteinInt ℝ (n - v) ((k : ℤ) - j)).eval x := by
  have h := simsekBernstein_eq_sum_recur_eval le_rfl zero_lt_one (n : ℤ) k v n hvn x
  rw [simsekBernstein_zero_one_eq_bernsteinPolynomial] at h
  rw [h]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [simsekBernstein_zero_one_eq_bernsteinPolynomial,
    simsekBernstein_eq_zpow_mul_bernsteinInt le_rfl zero_lt_one]
  simp

private lemma simsekBernstein_sum_range_two {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (m : ℤ)
    (k n : ℕ) (x : ℝ) :
    ∑ j ∈ Finset.range 2,
        (b - a) ^ (1 - j) * simsekBernstein (j : ℤ) 1 x a b (1 : ℤ) *
          simsekBernstein ((k : ℤ) - j) (n - 1) x a b (m - j) =
      ((x - a) / (b - a)) * simsekBernstein ((k : ℤ) - 1) (n - 1) x a b (m - 1) +
        ((b - x) / (b - a)) * simsekBernstein (k : ℤ) (n - 1) x a b (m - 1) := by
  have hba_ne : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  have h0 := simsekBernstein_eq_eval ha hab 0 1 1 x
  have h1 := simsekBernstein_eq_eval ha hab 1 1 1 x
  simp only [Nat.cast_zero, Nat.cast_one, Nat.choose_zero_right, one_mul, pow_zero, Nat.sub_zero,
    pow_one, Nat.choose_self, Nat.sub_self, zpow_neg, zpow_one] at h0 h1
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.cast_zero, sub_zero, Nat.cast_one, Nat.sub_zero, Nat.sub_self, pow_zero,
    pow_one, one_mul]
  rw [h0, h1, simsekBernstein_m_sub_one ha hab (k : ℤ) (n - 1) m x]
  field_simp [hba_ne]
  ring

private lemma simsekBernstein_recurrence_eval {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (m : ℤ)
    (k n : ℕ) (hn : 1 ≤ n) (x : ℝ) :
    simsekBernstein (k : ℤ) n x a b m =
      ((x - a) / (b - a)) * simsekBernstein ((k : ℤ) - 1) (n - 1) x a b (m - 1) +
        ((b - x) / (b - a)) * simsekBernstein (k : ℤ) (n - 1) x a b (m - 1) := by
  rw [simsekBernstein_eq_sum_recur_eval ha hab m k 1 n hn x]
  exact simsekBernstein_sum_range_two ha hab m k n x

/-- Two-term recurrence relation for `simsekBernstein` under the interval hypotheses $0 \le a$,
$0 \le b$, $a \ne b$, $m \ge 1$, $x \in [a, b]$, $k \le n$, and $1 \le n$. -/
theorem simsekBernstein_recurrence {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≠ b)
    {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : x ∈ Set.Icc a b) {k n : ℕ} (hkn : k ≤ n)
    (hn : 1 ≤ n) :
    simsekBernstein (k : ℤ) n x a b (m : ℤ) =
      ((x - a) / (b - a)) * simsekBernstein ((k : ℤ) - 1) (n - 1) x a b ((m : ℤ) - 1) +
        ((b - x) / (b - a)) * simsekBernstein (k : ℤ) (n - 1) x a b ((m : ℤ) - 1) := by
  have hab_lt : a < b := lt_of_le_of_ne (hx.1.trans hx.2) hab
  rw [simsekBernstein_eq_sum_recur ha hb hab hm hx hkn hn]
  exact simsekBernstein_sum_range_two ha hab_lt (m : ℤ) k n x

/-- Exponential generating series form of the two-term recurrence for `simsekGenFun` for
$0 \le a < b$. -/
theorem simsekGenFun_recurrence_pde {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (k : ℕ) (m : ℤ)
    (x : ℝ) (t : ℂ) :
    HasSum
      (fun n : ℕ ↦ (simsekBernstein (k : ℤ) (n + 1) x a b m : ℂ) * t ^ n / (n.factorial : ℂ))
      (((x - a : ℝ) / (b - a : ℝ) : ℂ) * simsekGenFun ((k : ℤ) - 1) x t a b (m - 1) +
        ((b - x : ℝ) / (b - a : ℝ) : ℂ) * simsekGenFun (k : ℤ) x t a b (m - 1)) := by
  have hs1 := (hasSum_simsekGenFun ha hab ((k : ℤ) - 1) (m - 1) x t).mul_left
    ((x - a : ℝ) / (b - a : ℝ) : ℂ)
  have hs2 := (hasSum_simsekGenFun ha hab (k : ℤ) (m - 1) x t).mul_left
    ((b - x : ℝ) / (b - a : ℝ) : ℂ)
  refine (hs1.add hs2).congr_fun fun n ↦ ?_
  have hrec := simsekBernstein_recurrence_eval ha hab m k (n + 1) (Nat.succ_pos n) x
  rw [Nat.add_sub_cancel] at hrec
  rw [hrec]
  push_cast
  ring

/-- Two-term recurrence relation for `bernsteinPolynomial` on $[0, 1]$ when $1 \le n$. -/
theorem eval_bernsteinPolynomial_recurrence (k n : ℕ) (hn : 1 ≤ n) (x : ℝ) :
    (bernsteinPolynomial ℝ n k).eval x =
      (1 - x) * (bernsteinPolynomial ℝ (n - 1) k).eval x +
        x * (Polynomial.bernsteinInt ℝ (n - 1) ((k : ℤ) - 1)).eval x := by
  have h := simsekBernstein_recurrence_eval le_rfl zero_lt_one (n : ℤ) k n hn x
  rw [simsekBernstein_zero_one_eq_bernsteinPolynomial,
    simsekBernstein_eq_zpow_mul_bernsteinInt le_rfl zero_lt_one,
    simsekBernstein_eq_zpow_mul_bernsteinInt le_rfl zero_lt_one] at h
  simp only [sub_zero, one_zpow, one_mul, div_one, Polynomial.bernsteinInt_natCast] at h
  rw [h]
  ring

end ParameterDerivativesAndRecurrence

end Papers.«arxiv_1012_5538»
