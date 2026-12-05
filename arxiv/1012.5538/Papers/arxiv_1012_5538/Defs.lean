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

public import PaperLib.Analysis.Polynomial.Bernstein
public import Mathlib.RingTheory.Binomial

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Data.Nat.Choose.Multinomial

/-!
# Generalized Bernstein Generating Functions and Basis Functions

Formalization of the generalized Bernstein generating function `simsekGenFun`, the generalized
Bernstein basis functions `simsekBernstein`, closed-form evaluations, exponential power-series
expansions, bivariate Bernstein polynomials, and elementary properties from Yilmaz Simsek,
*Generating functions for the Bernstein polynomials: A unified approach to deriving identities for
the Bernstein basis functions* (`arXiv:1012.5538v1`).

## Main declarations

- `Papers.arxiv_1012_5538.simsekGenFun`, `Papers.arxiv_1012_5538.simsekGenFun_def`,
  `Papers.arxiv_1012_5538.simsekGenFun_of_neg`,
  `Papers.arxiv_1012_5538.simsekGenFun_natCast_eq_tsum`,
  `Papers.arxiv_1012_5538.simsekGenFun_eq_closedForm`,
  `Papers.arxiv_1012_5538.simsekGenFun_eq_closedForm_of_mem_Icc`,
  `Papers.arxiv_1012_5538.simsekGenFun_zero_one`: generalized Bernstein generating function and
  its closed forms.
- `Papers.arxiv_1012_5538.exists_negBinomial_typo_ne`,
  `Papers.arxiv_1012_5538.hasSum_negBinomial_div_pow`: negative-binomial series repair and
  counterexample to the stray $1 / b^m$ factor.
- `Papers.arxiv_1012_5538.simsekBernstein`, `Papers.arxiv_1012_5538.simsekBernstein_def`,
  `Papers.arxiv_1012_5538.simsekBernstein_of_neg`,
  `Papers.arxiv_1012_5538.hasSum_simsekGenFun`, `Papers.arxiv_1012_5538.simsekBernstein_eq`,
  `Papers.arxiv_1012_5538.simsekBernstein_eq_of_lt`,
  `Papers.arxiv_1012_5538.simsekBernstein_eq_eval`,
  `Papers.arxiv_1012_5538.simsekBernstein_eq_zpow_mul_bernsteinInt`,
  `Papers.arxiv_1012_5538.simsekBernstein_eq_intervalBernstein`,
  `Papers.arxiv_1012_5538.simsekBernstein_zero_one_eq_bernsteinPolynomial`: generalized Bernstein
  basis functions, Taylor expansion, closed-form evaluation, and bridges to
  `Polynomial.bernsteinInt`, `Polynomial.intervalBernstein`, and `bernsteinPolynomial`.
- `Papers.arxiv_1012_5538.hasSum_sum_simsekBernstein_mul_pow`,
  `Papers.arxiv_1012_5538.sum_simsekBernstein_mul_pow`,
  `Papers.arxiv_1012_5538.sum_bernsteinPolynomial_mul_pow`,
  `Papers.arxiv_1012_5538.sum_bernsteinPolynomial_mul_exp`,
  `Papers.arxiv_1012_5538.exists_bernsteinPolynomial_mul_exp_typo_ne`,
  `Papers.arxiv_1012_5538.bivariateBernstein`, `Papers.arxiv_1012_5538.bivariateBernstein_def`,
  `Papers.arxiv_1012_5538.sum_bivariateBernstein_mul_pow`,
  `Papers.arxiv_1012_5538.sum_bivariateBernstein_mul_exp`: univariate and bivariate polynomial and
  exponential generating identities.
- `Papers.arxiv_1012_5538.simsekBernstein_nonneg`, `Papers.arxiv_1012_5538.simsekBernstein_symm`,
  `Papers.arxiv_1012_5538.simsekBernstein_int_symm`,
  `Papers.arxiv_1012_5538.exists_simsekBernstein_left_ne_one`,
  `Papers.arxiv_1012_5538.exists_simsekBernstein_right_ne_one`,
  `Papers.arxiv_1012_5538.simsekBernstein_left`, `Papers.arxiv_1012_5538.simsekBernstein_right`,
  `Papers.arxiv_1012_5538.simsekBernstein_left_eq_ite`,
  `Papers.arxiv_1012_5538.simsekBernstein_right_eq_ite`,
  `Papers.arxiv_1012_5538.sum_neg_one_pow_mul_simsekBernstein`,
  `Papers.arxiv_1012_5538.simsekPoly`, `Papers.arxiv_1012_5538.simsekPoly_def`,
  `Papers.arxiv_1012_5538.simsekPoly_zero_one`: nonnegativity, symmetry, repaired corner values,
  alternating sum, and generalized Bernstein polynomials.

## Source correspondence

From `arXiv:1012.5538v1`:
- Section 1 (Definition 1, Eq. (1.1)): `simsekGenFun`, `simsekBernstein`, `hasSum_simsekGenFun`.
- Section 2.1 (Eq. (2.1), Eq. (2.2), Remark 1): `hasSum_negBinomial_div_pow`,
  `simsekGenFun_eq_closedForm`, `simsekGenFun_eq_closedForm_of_mem_Icc`, `simsekGenFun_zero_one`.
- Section 2.1 (Theorem 1, Eq. (2.3), Eq. (2.4), Remarks 2–4): `simsekBernstein_eq`,
  `simsekBernstein_eq_of_lt`, `simsekBernstein_eq_eval`, `simsekBernstein_eq_zpow_mul_bernsteinInt`,
  `simsekBernstein_eq_intervalBernstein`, `simsekBernstein_zero_one_eq_bernsteinPolynomial`.
- Section 2.1 (Eq. (2.5), Eq. (2.6), Remark 5):
  `hasSum_sum_simsekBernstein_mul_pow`, `sum_simsekBernstein_mul_pow`,
  `sum_bernsteinPolynomial_mul_pow`, `sum_bernsteinPolynomial_mul_exp`, `bivariateBernstein`,
  `sum_bivariateBernstein_mul_pow`, `sum_bivariateBernstein_mul_exp`.
- Section 2.1 (Eqs. (2.7)–(2.11), Remark 6, Eq. (2.12), Remark 7):
  `simsekBernstein_nonneg`, `simsekBernstein_symm`, `simsekBernstein_left`,
  `simsekBernstein_right`, `simsekBernstein_left_eq_ite`, `simsekBernstein_right_eq_ite`,
  `sum_neg_one_pow_mul_simsekBernstein`, `simsekPoly`, `simsekPoly_zero_one`.

## Formalization notes

- Eq. (2.1) (`arXiv:1012.5538v1`): displays a superfluous `1 / b ^ m` factor on the
  right-hand side; witnessed by `exists_negBinomial_typo_ne` (`a = 0`, `b = 2`, `m = 1`) and
  repaired in `hasSum_negBinomial_div_pow`.
- Remark 5 after Eq. (2.6) (`arXiv:1012.5538v1`): writes `((1 - x) + t e ^ y) ^ n` with
  stray `t` in place of `x`; witnessed by `exists_bernsteinPolynomial_mul_exp_typo_ne` and
  repaired in `sum_bernsteinPolynomial_mul_exp`.
- Eqs. (2.9)–(2.10) (`arXiv:1012.5538v1`): state corner values `1` at `k = 0`
  (respectively `k = n`) for general `m`, whereas the value is `(b - a) ^ (n - m)` (`1` when
  `m = n`); witnessed by `exists_simsekBernstein_left_ne_one` and
  `exists_simsekBernstein_right_ne_one`, and repaired in `simsekBernstein_left`,
  `simsekBernstein_right`, `simsekBernstein_left_eq_ite`, and `simsekBernstein_right_eq_ite`.
-/

@[expose] public section

namespace Papers.«arxiv_1012_5538»

section GeneratingFunction

/-- Generalized Bernstein generating function $f_{\mathbb{Y}, k}(x, t; a, b, m)$, defined by
the double series for $k \ge 0$ and extended by $0$ for $k < 0$. -/
noncomputable def simsekGenFun (k : ℤ) (x : ℝ) (t : ℂ) (a b : ℝ) (m : ℤ) : ℂ :=
  if 0 ≤ k then
    ∑' j : ℕ, ∑ l ∈ Finset.range (k.toNat + 1),
      Ring.choose ((m : ℂ) + j - 1) j * (-1 : ℂ) ^ (k.toNat - l) *
        (t ^ k.toNat * (x : ℂ) ^ l * (a : ℂ) ^ (j + k.toNat - l) *
          (b : ℂ) ^ (-((m : ℤ) + j)) * Complex.exp (((b - x : ℝ) : ℂ) * t)) /
        ((l.factorial : ℂ) * ((k.toNat - l).factorial : ℂ))
  else 0

/-- Definitional unfolding of `Papers.arxiv_1012_5538.simsekGenFun`. -/
lemma simsekGenFun_def (k : ℤ) (x : ℝ) (t : ℂ) (a b : ℝ) (m : ℤ) :
    simsekGenFun k x t a b m =
      if 0 ≤ k then
        ∑' j : ℕ, ∑ l ∈ Finset.range (k.toNat + 1),
          Ring.choose ((m : ℂ) + j - 1) j * (-1 : ℂ) ^ (k.toNat - l) *
            (t ^ k.toNat * (x : ℂ) ^ l * (a : ℂ) ^ (j + k.toNat - l) *
              (b : ℂ) ^ (-((m : ℤ) + j)) * Complex.exp (((b - x : ℝ) : ℂ) * t)) /
            ((l.factorial : ℂ) * ((k.toNat - l).factorial : ℂ))
      else 0 := rfl

/-- For negative indices $k < 0$, `simsekGenFun` vanishes identically. -/
@[simp, grind =]
theorem simsekGenFun_of_neg {k : ℤ} (hk : k < 0) (x : ℝ) (t : ℂ) (a b : ℝ) (m : ℤ) :
    simsekGenFun k x t a b m = 0 := by
  simp [simsekGenFun_def, hk.not_ge]

/-- On nonnegative integer indices $k \in \mathbb{N}$ and positive integer parameters $m \ge 1$,
the generalized binomial coefficient in `simsekGenFun` simplifies to `Nat.choose (j + m - 1) j`. -/
theorem simsekGenFun_natCast_eq_tsum (k : ℕ) (x : ℝ) (t : ℂ) (a b : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    simsekGenFun (k : ℤ) x t a b (m : ℤ) =
      ∑' j : ℕ, ∑ l ∈ Finset.range (k + 1),
        ((j + m - 1).choose j : ℂ) * (-1 : ℂ) ^ (k - l) *
          (t ^ k * (x : ℂ) ^ l * (a : ℂ) ^ (j + k - l) *
            (b : ℂ) ^ (-((m : ℤ) + j)) * Complex.exp (((b - x : ℝ) : ℂ) * t)) /
          ((l.factorial : ℂ) * ((k - l).factorial : ℂ)) := by
  have hk0 : (0 : ℤ) ≤ (k : ℤ) := Int.natCast_nonneg k
  rw [simsekGenFun_def]
  simp only [hk0, ↓reduceIte, Int.toNat_natCast]
  refine tsum_congr fun j ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  have hcast : ((m : ℤ) : ℂ) + (j : ℂ) - 1 = (((j + m - 1 : ℕ)) : ℂ) := by
    rw [Int.cast_natCast, Nat.cast_sub (by omega : 1 ≤ j + m), Nat.cast_add, Nat.cast_one]
    ring
  rw [hcast, Ring.choose_natCast]

private lemma sum_range_simsekGenFun_inner_gen (coeff : ℕ → ℂ) (k j : ℕ) (x : ℝ) (t : ℂ)
    (a b : ℝ) (m : ℤ) :
    ∑ l ∈ Finset.range (k + 1),
        coeff j * (-1 : ℂ) ^ (k - l) *
          (t ^ k * (x : ℂ) ^ l * (a : ℂ) ^ (j + k - l) *
            (b : ℂ) ^ (-((m : ℤ) + j)) * Complex.exp (((b - x : ℝ) : ℂ) * t)) /
          ((l.factorial : ℂ) * ((k - l).factorial : ℂ)) =
      coeff j * (a : ℂ) ^ j * (b : ℂ) ^ (-((m : ℤ) + j)) *
        (t ^ k * ((x - a : ℝ) : ℂ) ^ k * Complex.exp (((b - x : ℝ) : ℂ) * t) /
          (k.factorial : ℂ)) := by
  have hkfac : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hterm : ∀ l ∈ Finset.range (k + 1),
      coeff j * (-1 : ℂ) ^ (k - l) *
          (t ^ k * (x : ℂ) ^ l * (a : ℂ) ^ (j + k - l) *
            (b : ℂ) ^ (-((m : ℤ) + j)) * Complex.exp (((b - x : ℝ) : ℂ) * t)) /
          ((l.factorial : ℂ) * ((k - l).factorial : ℂ)) =
        (coeff j * (a : ℂ) ^ j * (b : ℂ) ^ (-((m : ℤ) + j)) *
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
    rw [hpow_a, div_eq_mul_inv, ← one_div, hdiv]
    calc
      coeff j * (-1 : ℂ) ^ (k - l) *
          (t ^ k * (x : ℂ) ^ l * ((a : ℂ) ^ j * (a : ℂ) ^ (k - l)) *
            (b : ℂ) ^ (-((m : ℤ) + j)) * Complex.exp (((b - x : ℝ) : ℂ) * t)) *
          ((k.choose l : ℂ) / (k.factorial : ℂ))
          = (coeff j * (a : ℂ) ^ j * (b : ℂ) ^ (-((m : ℤ) + j)) *
              (t ^ k * Complex.exp (((b - x : ℝ) : ℂ) * t) / (k.factorial : ℂ))) *
              ((x : ℂ) ^ l * ((-1 : ℂ) ^ (k - l) * (a : ℂ) ^ (k - l)) * (k.choose l : ℂ)) := by
            ring
      _ = _ := by rw [hpow_neg]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← add_pow (x : ℂ) (-(a : ℂ)) k,
    ← sub_eq_add_neg, ← Complex.ofReal_sub]
  ring

/-- Counterexample showing the extra $1 / b^m$ factor in the negative-binomial identity when
evaluated at $a = 0$, $b = 2$, $m = 1$. -/
theorem exists_negBinomial_typo_ne :
    ∃ (a b : ℝ) (m : ℕ), 0 ≤ a ∧ a < b ∧ 1 ≤ m ∧
      1 / (b ^ m * (1 - a / b) ^ m) ≠
        (1 / b ^ m) *
          ∑' j : ℕ, ((j + m - 1).choose j : ℝ) * a ^ j * b ^ (-((m : ℤ) + j)) := by
  refine ⟨0, 2, 1, le_rfl, by norm_num, le_rfl, ?_⟩
  have hsingle :
      (∑' j : ℕ, ((j + 1 - 1).choose j : ℝ) * (0 : ℝ) ^ j * (2 : ℝ) ^ (-(((1 : ℕ) : ℤ) + j))) =
        ((0 + 1 - 1).choose 0 : ℝ) * (0 : ℝ) ^ 0 * (2 : ℝ) ^ (-(((1 : ℕ) : ℤ) + (0 : ℕ))) := by
    refine tsum_eq_single 0 fun j hj ↦ ?_
    simp [hj]
  rw [hsingle]
  norm_num

/-- Sharp negative-binomial series expansion of $1 / (b^m (1 - a/b)^m)$ for $0 \le a < b$ and
$m \ge 1$. -/
theorem hasSum_negBinomial_div_pow {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) {m : ℕ} (hm : 1 ≤ m) :
    HasSum (fun j : ℕ ↦ ((j + m - 1).choose j : ℝ) * a ^ j * b ^ (-((m : ℤ) + j)))
      (1 / (b ^ m * (1 - a / b) ^ m)) := by
  have hb_pos : 0 < b := ha.trans_lt hab
  have hb_ne : b ≠ 0 := hb_pos.ne'
  let m' : ℕ := m - 1
  have hm_eq : m' + 1 = m := Nat.sub_add_cancel hm
  have hball := Real.one_div_sub_pow_hasFPowerSeriesOnBall_zero m' hb_ne
  have ha_ball : (0 : ℝ) + a ∈ Metric.eball (0 : ℝ) ‖b‖ₑ := by
    rw [zero_add, Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs,
      Real.eNorm_eq_ofReal_abs, abs_of_nonneg ha, abs_of_pos hb_pos]
    exact (ENNReal.ofReal_lt_ofReal_iff hb_pos).mpr hab
  have hs := hball.hasSum ha_ball
  simp_rw [zero_add] at hs
  have hfun : (fun j : ℕ ↦ (FormalMultilinearSeries.ofScalars ℝ
      (fun n : ℕ ↦ (b ^ (n + m' + 1))⁻¹ * ↑((m' + n).choose m')) j) fun _ ↦ a) =
      fun j : ℕ ↦ ((j + m - 1).choose j : ℝ) * a ^ j * b ^ (-((m : ℤ) + j)) := by
    ext j
    rw [FormalMultilinearSeries.ofScalars_apply_eq]
    have hch : (m' + j).choose m' = (j + m - 1).choose j := by
      rw [Nat.choose_symm_add, add_comm m' j, show j + m' = j + m - 1 by omega]
    have hpow : (b ^ (j + m' + 1))⁻¹ = b ^ (-((m : ℤ) + j)) := by
      rw [show j + m' + 1 = m + j by omega, zpow_neg, ← Nat.cast_add, zpow_natCast]
    rw [hch, hpow, smul_eq_mul]
    ring
  have hlim : 1 / (b - a) ^ (m' + 1) = 1 / (b ^ m * (1 - a / b) ^ m) := by
    rw [hm_eq, ← mul_pow, mul_sub, mul_one, mul_div_cancel₀ _ hb_ne]
  rwa [hfun, hlim] at hs

/-- Closed-form expression for `simsekGenFun` for all $0 \le a < b$, $k \in \mathbb{N}$,
$m \in \mathbb{Z}$, $x \in \mathbb{R}$, and $t \in \mathbb{C}$. -/
theorem simsekGenFun_eq_closedForm {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (k : ℕ) (m : ℤ)
    (x : ℝ) (t : ℂ) :
    simsekGenFun (k : ℤ) x t a b m =
      t ^ k * ((x - a : ℝ) : ℂ) ^ k * Complex.exp (((b - x : ℝ) : ℂ) * t) /
        (((b - a : ℝ) : ℂ) ^ m * (k.factorial : ℂ)) := by
  have hb_pos : 0 < b := ha.trans_lt hab
  have hb_ne : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb_pos.ne'
  have hk0 : (0 : ℤ) ≤ (k : ℤ) := Int.natCast_nonneg k
  rw [simsekGenFun_def]
  simp only [hk0, ↓reduceIte, Int.toNat_natCast]
  simp_rw [sum_range_simsekGenFun_inner_gen (fun j ↦ Ring.choose ((m : ℂ) + j - 1) j)]
  let z : ℂ := (a : ℂ) / (b : ℂ)
  have hz_ball : (0 : ℂ) + z ∈ Metric.eball (0 : ℂ) 1 := by
    rw [zero_add, Metric.mem_eball, edist_zero_right]
    have hnorm : ‖z‖ < 1 := by
      have hz_real : z = (((a / b : ℝ)) : ℂ) := by simp [z]
      rw [hz_real, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (div_nonneg ha hb_pos.le)]
      exact (div_lt_one hb_pos).mpr hab
    exact ENNReal.coe_lt_one_iff.mpr hnorm
  have hpow_series := (Complex.one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero (m : ℂ)).hasSum
    hz_ball
  simp_rw [zero_add] at hpow_series
  have hpow_series' :
      HasSum
        (fun j : ℕ ↦ Ring.choose ((m : ℂ) + j - 1) j * (a : ℂ) ^ j * (b : ℂ) ^ (-((m : ℤ) + j)))
        (1 / ((b - a : ℝ) : ℂ) ^ m) := by
    have hmul := hpow_series.mul_right ((b : ℂ) ^ (-m))
    have hfun : (fun i : ℕ ↦ (FormalMultilinearSeries.ofScalars ℂ
        (fun n ↦ Ring.choose ((m : ℂ) + n - 1) n) i) (fun _ ↦ z) * (b : ℂ) ^ (-m)) =
        fun j : ℕ ↦ Ring.choose ((m : ℂ) + j - 1) j * (a : ℂ) ^ j *
          (b : ℂ) ^ (-((m : ℤ) + j)) := by
      ext j
      rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
      have hzpow : (b : ℂ) ^ (-(j : ℤ)) * (b : ℂ) ^ (-m) = (b : ℂ) ^ (-((m : ℤ) + j)) := by
        rw [← zpow_add₀ hb_ne]
        congr 1
        ring
      have hzp : z ^ j = (a : ℂ) ^ j * (b : ℂ) ^ (-(j : ℤ)) := by
        simp [z, div_eq_mul_inv, mul_pow, zpow_neg, zpow_natCast]
      rw [hzp]
      calc
        Ring.choose ((m : ℂ) + j - 1) j * ((a : ℂ) ^ j * (b : ℂ) ^ (-(j : ℤ))) * (b : ℂ) ^ (-m)
            = Ring.choose ((m : ℂ) + j - 1) j * (a : ℂ) ^ j *
                ((b : ℂ) ^ (-(j : ℤ)) * (b : ℂ) ^ (-m)) := by ring
        _ = _ := by rw [hzpow]
    have hlim : 1 / (1 - z) ^ (m : ℂ) * (b : ℂ) ^ (-m) = 1 / ((b - a : ℝ) : ℂ) ^ m := by
      rw [Complex.cpow_intCast, zpow_neg, one_div, one_div, ← mul_inv, ← mul_zpow]
      congr 2
      rw [Complex.ofReal_sub]
      dsimp [z]
      rw [sub_mul, one_mul, div_mul_cancel₀ _ hb_ne]
    rwa [hfun, hlim] at hmul
  have hfull := hpow_series'.mul_right
    (t ^ k * ((x - a : ℝ) : ℂ) ^ k * Complex.exp (((b - x : ℝ) : ℂ) * t) / (k.factorial : ℂ))
  rw [hfull.tsum_eq]
  ring

/-- Closed-form expression for `simsekGenFun` under the interval hypotheses $0 \le a$, $0 \le b$,
$a \ne b$, $m \ge 1$, and $x \in [a, b]$. -/
theorem simsekGenFun_eq_closedForm_of_mem_Icc {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≠ b)
    {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : x ∈ Set.Icc a b) (k : ℕ) (t : ℂ) :
    simsekGenFun (k : ℤ) x t a b (m : ℤ) =
      t ^ k * ((x - a : ℝ) : ℂ) ^ k * Complex.exp (((b - x : ℝ) : ℂ) * t) /
        (((b - a : ℝ) : ℂ) ^ m * (k.factorial : ℂ)) := by
  have hab_lt : a < b := lt_of_le_of_ne (hx.1.trans hx.2) hab
  have hb_ne : b ≠ 0 :=
    (lt_of_le_of_ne hb fun h0b ↦ hab (le_antisymm (hx.1.trans hx.2) (h0b ▸ ha))).ne'
  rw [simsekGenFun_natCast_eq_tsum k x t a b hm]
  simp_rw [sum_range_simsekGenFun_inner_gen (fun j ↦ ((j + m - 1).choose j : ℂ))]
  have hreal := hasSum_negBinomial_div_pow ha hab_lt hm
  have hcomplex :
      HasSum
        (fun j : ℕ ↦ ((j + m - 1).choose j : ℂ) * (a : ℂ) ^ j * (b : ℂ) ^ (-((m : ℤ) + j)))
        (1 / ((b - a : ℝ) : ℂ) ^ m) := by
    have hmap := hreal.map Complex.ofRealCLM Complex.ofRealCLM.continuous
    dsimp only [Function.comp_def] at hmap
    have hfun :
        (fun j : ℕ ↦
            Complex.ofRealCLM (((j + m - 1).choose j : ℝ) * a ^ j * b ^ (-((m : ℤ) + j)))) =
          fun j : ℕ ↦ ((j + m - 1).choose j : ℂ) * (a : ℂ) ^ j * (b : ℂ) ^ (-((m : ℤ) + j)) := by
      ext j
      simp [Complex.ofReal_zpow]
    have hlim : Complex.ofRealCLM (1 / (b ^ m * (1 - a / b) ^ m)) = 1 / ((b - a : ℝ) : ℂ) ^ m := by
      have hmul : b ^ m * (1 - a / b) ^ m = (b - a) ^ m := by
        rw [← mul_pow, mul_sub, mul_one, mul_div_cancel₀ _ hb_ne]
      simp [hmul]
    rwa [hfun, hlim] at hmap
  have hfull := hcomplex.mul_right
    (t ^ k * ((x - a : ℝ) : ℂ) ^ k * Complex.exp (((b - x : ℝ) : ℂ) * t) / (k.factorial : ℂ))
  rw [hfull.tsum_eq]
  ring

/-- Specialization of `simsekGenFun` to the standard unit interval $[0, 1]$ ($a = 0, b = 1$),
independent of $m \in \mathbb{Z}$. -/
theorem simsekGenFun_zero_one (k : ℕ) (x : ℝ) (t : ℂ) (m : ℤ) :
    simsekGenFun (k : ℤ) x t 0 1 m =
      ((x : ℂ) * t) ^ k * Complex.exp (((1 - x : ℝ) : ℂ) * t) / (k.factorial : ℂ) := by
  rw [simsekGenFun_eq_closedForm le_rfl zero_lt_one k m x t]
  simp [mul_pow, mul_comm ((x : ℂ) ^ k)]

end GeneratingFunction

section BasisFunctions

/-- Generalized Bernstein basis function $\mathbb{Y}_k^n(x; a, b, m)$, defined as the real part
of the $n$-th Taylor coefficient derivative $\left.\frac{\partial^n}{\partial t^n}
f_{\mathbb{Y}, k}(x, t; a, b, m)\right|_{t = 0}$. -/
noncomputable def simsekBernstein (k : ℤ) (n : ℕ) (x a b : ℝ) (m : ℤ) : ℝ :=
  (iteratedDeriv n (fun t : ℂ ↦ simsekGenFun k x t a b m) 0).re

/-- Definitional unfolding of `Papers.arxiv_1012_5538.simsekBernstein`. -/
lemma simsekBernstein_def (k : ℤ) (n : ℕ) (x a b : ℝ) (m : ℤ) :
    simsekBernstein k n x a b m =
      (iteratedDeriv n (fun t : ℂ ↦ simsekGenFun k x t a b m) 0).re := rfl

/-- For negative indices $k < 0$, `simsekBernstein` vanishes identically. -/
@[simp, grind =]
theorem simsekBernstein_of_neg {k : ℤ} (hk : k < 0) (n : ℕ) (x a b : ℝ) (m : ℤ) :
    simsekBernstein k n x a b m = 0 := by
  simp [simsekBernstein_def, simsekGenFun_of_neg hk]

private lemma iteratedDeriv_pow_mul_cexp_zero (k n : ℕ) (w : ℂ) :
    iteratedDeriv n (fun t : ℂ ↦ t ^ k * Complex.exp (w * t)) 0 =
      if k ≤ n then (n.choose k : ℂ) * (k.factorial : ℂ) * w ^ (n - k) else 0 := by
  have hmul : iteratedDeriv n (fun t : ℂ ↦ t ^ k * Complex.exp (w * t)) 0 =
      ∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℂ) * iteratedDeriv i (fun t : ℂ ↦ t ^ k) 0 *
          iteratedDeriv (n - i) (fun t : ℂ ↦ Complex.exp (w * t)) 0 := by
    simpa [Pi.mul_def] using
      iteratedDeriv_fun_mul (𝕜 := ℂ) (n := n) (f := fun t : ℂ ↦ t ^ k)
        (g := fun t : ℂ ↦ Complex.exp (w * t)) (x := (0 : ℂ)) (by fun_prop) (by fun_prop)
  have hterm : ∀ i : ℕ,
      (n.choose i : ℂ) * iteratedDeriv i (fun t : ℂ ↦ t ^ k) 0 *
          iteratedDeriv (n - i) (fun t : ℂ ↦ Complex.exp (w * t)) 0 =
        if i = k then (n.choose k : ℂ) * (k.factorial : ℂ) * w ^ (n - k) else 0 := fun i ↦ by
    rw [iteratedDeriv_fun_pow_zero, iteratedDeriv_cexp_const_mul]
    simp only [mul_zero, Complex.exp_zero, mul_one]
    split_ifs with hik
    · subst hik; rfl
    · simp
  rw [hmul]
  simp_rw [hterm]
  rw [Finset.sum_ite_eq']
  by_cases hkn : k ≤ n
  · have hmem : k ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hkn)
    simp [hkn, hmem]
  · have hnot : k ∉ Finset.range (n + 1) := by
      rw [Finset.mem_range]
      omega
    simp [hkn, hnot]

/-- General closed-form evaluation of `simsekBernstein` for all $0 \le a < b$,
$k, n \in \mathbb{N}$, $m \in \mathbb{Z}$, and $x \in \mathbb{R}$. -/
theorem simsekBernstein_eq_eval {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (k n : ℕ) (m : ℤ)
    (x : ℝ) :
    simsekBernstein (k : ℤ) n x a b m =
      (n.choose k : ℝ) * (x - a) ^ k * (b - x) ^ (n - k) * (b - a) ^ (-m) := by
  let c : ℂ := ((x - a : ℝ) : ℂ) ^ k / (((b - a : ℝ) : ℂ) ^ m * (k.factorial : ℂ))
  let w : ℂ := ((b - x : ℝ) : ℂ)
  have hfn : (fun t : ℂ ↦ simsekGenFun (k : ℤ) x t a b m) =
      fun t : ℂ ↦ c * (t ^ k * Complex.exp (w * t)) := by
    ext t
    rw [simsekGenFun_eq_closedForm ha hab k m x t]
    dsimp [c, w]
    ring
  rw [simsekBernstein_def, hfn, iteratedDeriv_const_mul_field, iteratedDeriv_pow_mul_cexp_zero]
  by_cases hkn : k ≤ n
  · simp only [hkn, ↓reduceIte]
    have hkfac : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hprod : c * ((n.choose k : ℂ) * (k.factorial : ℂ) * w ^ (n - k)) =
        (((n.choose k : ℝ) * (x - a) ^ k * (b - x) ^ (n - k) * (b - a) ^ (-m) : ℝ) : ℂ) := by
      dsimp [c, w]
      rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_natCast,
        Complex.ofReal_pow, Complex.ofReal_pow, Complex.ofReal_zpow, zpow_neg]
      field_simp [hkfac]
    rw [hprod, Complex.ofReal_re]
  · simp only [hkn, ↓reduceIte, mul_zero, Complex.zero_re]
    rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hkn)]
    simp

/-- Out-of-range vanishing of `simsekBernstein` when $n < k$. -/
theorem simsekBernstein_eq_of_lt {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) {k n : ℕ} (hnk : n < k)
    (m : ℤ) (x : ℝ) :
    simsekBernstein (k : ℤ) n x a b m = 0 := by
  rw [simsekBernstein_eq_eval ha hab k n m x, Nat.choose_eq_zero_of_lt hnk]
  simp

/-- Closed-form evaluation of `simsekBernstein` under the interval hypotheses $0 \le a$, $0 \le b$,
$a \ne b$, $m \ge 1$, $x \in [a, b]$, and $k \le n$. -/
theorem simsekBernstein_eq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≠ b) {m : ℕ}
    (hm : 1 ≤ m) {x : ℝ} (hx : x ∈ Set.Icc a b) {k n : ℕ} (hkn : k ≤ n) :
    simsekBernstein (k : ℤ) n x a b (m : ℤ) =
      (n.choose k : ℝ) * (x - a) ^ k * (b - x) ^ (n - k) / (b - a) ^ m := by
  let c : ℂ := ((x - a : ℝ) : ℂ) ^ k / (((b - a : ℝ) : ℂ) ^ m * (k.factorial : ℂ))
  let w : ℂ := ((b - x : ℝ) : ℂ)
  have hfn : (fun t : ℂ ↦ simsekGenFun (k : ℤ) x t a b (m : ℤ)) =
      fun t : ℂ ↦ c * (t ^ k * Complex.exp (w * t)) := by
    ext t
    rw [simsekGenFun_eq_closedForm_of_mem_Icc ha hb hab hm hx k t]
    dsimp [c, w]
    ring
  rw [simsekBernstein_def, hfn, iteratedDeriv_const_mul_field, iteratedDeriv_pow_mul_cexp_zero]
  simp only [hkn, ↓reduceIte]
  have hkfac : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hprod : c * ((n.choose k : ℂ) * (k.factorial : ℂ) * w ^ (n - k)) =
      (((n.choose k : ℝ) * (x - a) ^ k * (b - x) ^ (n - k) / (b - a) ^ m : ℝ) : ℂ) := by
    dsimp [c, w]
    rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_natCast,
      Complex.ofReal_pow, Complex.ofReal_pow, Complex.ofReal_pow]
    field_simp [hkfac]
  rw [hprod, Complex.ofReal_re]

/-- Exponential power-series expansion of `simsekGenFun` in terms of `simsekBernstein` for all
$0 \le a < b$, $k, m \in \mathbb{Z}$, $x \in \mathbb{R}$, and $t \in \mathbb{C}$. -/
theorem hasSum_simsekGenFun {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (k m : ℤ) (x : ℝ) (t : ℂ) :
    HasSum (fun n : ℕ ↦ (simsekBernstein k n x a b m : ℂ) * t ^ n / (n.factorial : ℂ))
      (simsekGenFun k x t a b m) := by
  rcases lt_or_ge k 0 with hk | hk
  · simp [simsekGenFun_of_neg hk, simsekBernstein_of_neg hk, hasSum_zero]
  · obtain ⟨k', rfl⟩ := Int.eq_ofNat_of_zero_le hk
    have hexp : HasSum (fun r : ℕ ↦ (((b - x : ℝ) : ℂ) * t) ^ r / (r.factorial : ℂ))
        (Complex.exp (((b - x : ℝ) : ℂ) * t)) := by
      rw [Complex.exp_eq_exp_ℂ]
      exact NormedSpace.expSeries_div_hasSum_exp (((b - x : ℝ) : ℂ) * t)
    let c : ℂ :=
      t ^ k' * ((x - a : ℝ) : ℂ) ^ k' / (((b - a : ℝ) : ℂ) ^ m * (k'.factorial : ℂ))
    have hmul := hexp.mul_left c
    have hlim : c * Complex.exp (((b - x : ℝ) : ℂ) * t) = simsekGenFun (k' : ℤ) x t a b m := by
      rw [simsekGenFun_eq_closedForm ha hab k' m x t]
      dsimp [c]
      ring
    rw [hlim] at hmul
    rw [← hasSum_nat_add_iff' k']
    have hpre : ∑ i ∈ Finset.range k',
        (simsekBernstein (k' : ℤ) i x a b m : ℂ) * t ^ i / (i.factorial : ℂ) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [simsekBernstein_eq_of_lt ha hab (Finset.mem_range.mp hi)]
      simp
    rw [hpre, sub_zero]
    refine hmul.congr_fun fun r ↦ ?_
    rw [simsekBernstein_eq_eval ha hab k' (r + k') m x, Nat.add_sub_cancel]
    have hkfac : (k'.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k')
    have hrfac : (r.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
    have hch : ((r + k').choose k' : ℂ) * ((k'.factorial : ℂ) * (r.factorial : ℂ)) =
        ((r + k').factorial : ℂ) := by
      exact_mod_cast (by
        have hc := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left k' r)
        rw [Nat.add_sub_cancel, mul_assoc] at hc
        exact hc)
    have hchoose_div : ((r + k').choose k' : ℂ) / ((r + k').factorial : ℂ) =
        1 / ((k'.factorial : ℂ) * (r.factorial : ℂ)) := by
      have hrkfac : ((r + k').factorial : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (r + k'))
      rw [div_eq_div_iff hrkfac (mul_ne_zero hkfac hrfac), one_mul, hch]
    dsimp [c]
    rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_natCast,
      Complex.ofReal_pow, Complex.ofReal_pow, Complex.ofReal_zpow, zpow_neg]
    have hfactor1 :
        t ^ k' * ((x - a : ℝ) : ℂ) ^ k' / (((b - a : ℝ) : ℂ) ^ m * (k'.factorial : ℂ)) *
            ((((b - x : ℝ) : ℂ) * t) ^ r / (r.factorial : ℂ)) =
          ((x - a : ℝ) : ℂ) ^ k' * ((b - x : ℝ) : ℂ) ^ r * (((b - a : ℝ) : ℂ) ^ m)⁻¹ *
              t ^ (r + k') * (1 / ((k'.factorial : ℂ) * (r.factorial : ℂ))) := by
      rw [mul_pow, pow_add t r k']
      ring
    have hfactor2 :
        ((r + k').choose k' : ℂ) * ((x - a : ℝ) : ℂ) ^ k' * ((b - x : ℝ) : ℂ) ^ r *
            (((b - a : ℝ) : ℂ) ^ m)⁻¹ * t ^ (r + k') / ((r + k').factorial : ℂ) =
          ((x - a : ℝ) : ℂ) ^ k' * ((b - x : ℝ) : ℂ) ^ r * (((b - a : ℝ) : ℂ) ^ m)⁻¹ *
              t ^ (r + k') * (((r + k').choose k' : ℂ) / ((r + k').factorial : ℂ)) := by
      ring
    rw [hfactor1, hfactor2, hchoose_div]

/-- Bridge between `simsekBernstein` and `Polynomial.bernsteinInt` for all $k, m \in \mathbb{Z}$,
$n \in \mathbb{N}$, $0 \le a < b$, and $x \in \mathbb{R}$. -/
theorem simsekBernstein_eq_zpow_mul_bernsteinInt {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (k : ℤ) (n : ℕ) (m : ℤ) (x : ℝ) :
    simsekBernstein k n x a b m =
      (b - a) ^ ((n : ℤ) - m) * (Polynomial.bernsteinInt ℝ n k).eval ((x - a) / (b - a)) := by
  rcases lt_or_ge k 0 with hk | hk
  · rw [simsekBernstein_of_neg hk, Polynomial.bernsteinInt_of_neg ℝ n hk, Polynomial.eval_zero,
      mul_zero]
  · obtain ⟨k', rfl⟩ := Int.eq_ofNat_of_zero_le hk
    rw [simsekBernstein_eq_eval ha hab k' n m x, Polynomial.bernsteinInt_natCast,
      ← Polynomial.intervalBernstein_def, Polynomial.intervalBernstein_apply hab]
    have hba_ne : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
    have hzpow : (b - a) ^ ((n : ℤ) - m) / (b - a) ^ n = (b - a) ^ (-m) := by
      rw [div_eq_mul_inv, ← zpow_natCast (b - a) n, ← zpow_neg, ← zpow_add₀ hba_ne]
      congr 1
      ring
    calc
      (n.choose k' : ℝ) * (x - a) ^ k' * (b - x) ^ (n - k') * (b - a) ^ (-m)
          = ((n.choose k' : ℝ) * (x - a) ^ k' * (b - x) ^ (n - k')) *
              ((b - a) ^ ((n : ℤ) - m) / (b - a) ^ n) := by rw [hzpow]
      _ = (b - a) ^ ((n : ℤ) - m) *
            ((n.choose k' : ℝ) * (x - a) ^ k' * (b - x) ^ (n - k') / (b - a) ^ n) := by ring

/-- When $m = n$, `simsekBernstein` equals `Polynomial.intervalBernstein` for $0 \le a < b$. -/
theorem simsekBernstein_eq_intervalBernstein {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (n k : ℕ) (x : ℝ) :
    simsekBernstein (k : ℤ) n x a b (n : ℤ) = Polynomial.intervalBernstein a b n k x := by
  rw [simsekBernstein_eq_zpow_mul_bernsteinInt ha hab (k : ℤ) n (n : ℤ) x,
    Polynomial.bernsteinInt_natCast, ← Polynomial.intervalBernstein_def, sub_self, zpow_zero,
    one_mul]

/-- On the unit interval ($a = 0, b = 1$), `simsekBernstein` agrees with `bernsteinPolynomial`
evaluated at $x$ for every $m \in \mathbb{Z}$. -/
theorem simsekBernstein_zero_one_eq_bernsteinPolynomial (k n : ℕ) (x : ℝ) (m : ℤ) :
    simsekBernstein (k : ℤ) n x 0 1 m = (bernsteinPolynomial ℝ n k).eval x := by
  rw [simsekBernstein_eq_zpow_mul_bernsteinInt le_rfl zero_lt_one (k : ℤ) n m x,
    Polynomial.bernsteinInt_natCast]
  simp

end BasisFunctions

section GeneratingIdentities

/-- Polynomial generating identity for `simsekBernstein` with $m = n$ on $[a, b]$. -/
theorem sum_simsekBernstein_mul_pow {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (n : ℕ) (x t : ℝ) :
    ∑ k ∈ Finset.range (n + 1), simsekBernstein (k : ℤ) n x a b (n : ℤ) * t ^ k =
      ((b - x) / (b - a) + t * ((x - a) / (b - a))) ^ n := by
  have hterm : ∀ k ∈ Finset.range (n + 1),
      simsekBernstein (k : ℤ) n x a b (n : ℤ) * t ^ k =
        (t * ((x - a) / (b - a))) ^ k * ((b - x) / (b - a)) ^ (n - k) * (n.choose k : ℝ) := by
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [simsekBernstein_eq_intervalBernstein ha hab n k x, Polynomial.intervalBernstein_apply hab]
    have hpow : (b - a) ^ k * (b - a) ^ (n - k) = (b - a) ^ n := by
      rw [← pow_add, Nat.add_sub_of_le hkn]
    rw [mul_pow, div_pow, div_pow]
    calc
      (n.choose k : ℝ) * (x - a) ^ k * (b - x) ^ (n - k) / (b - a) ^ n * t ^ k
          = (n.choose k : ℝ) * (t ^ k * (x - a) ^ k) * (b - x) ^ (n - k) /
              ((b - a) ^ k * (b - a) ^ (n - k)) := by rw [hpow]; ring
      _ = _ := by ring
  rw [Finset.sum_congr rfl hterm, ← add_pow (t * ((x - a) / (b - a))) ((b - x) / (b - a)) n,
    add_comm]

/-- Exponential generating function identity for `simsekBernstein` with $m = n$, derived from the
series of $\exp(z ((b - x)/(b - a) + t (x - a)/(b - a)))$. -/
theorem hasSum_sum_simsekBernstein_mul_pow {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (x t z : ℝ) :
    HasSum
      (fun n : ℕ ↦
        (∑ k ∈ Finset.range (n + 1), simsekBernstein (k : ℤ) n x a b (n : ℤ) * t ^ k) * z ^ n /
          (n.factorial : ℝ))
      (Real.exp (z * ((b - x) / (b - a) + t * ((x - a) / (b - a))))) := by
  have hexp :
      HasSum
        (fun n : ℕ ↦
          (z * ((b - x) / (b - a) + t * ((x - a) / (b - a)))) ^ n / (n.factorial : ℝ))
        (Real.exp (z * ((b - x) / (b - a) + t * ((x - a) / (b - a))))) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp _
  refine hexp.congr_fun fun n ↦ ?_
  rw [sum_simsekBernstein_mul_pow ha hab n x t, mul_pow, mul_comm (z ^ n)]

/-- Polynomial generating identity for classical Bernstein polynomials on $[0, 1]$. -/
theorem sum_bernsteinPolynomial_mul_pow (n : ℕ) (x t : ℝ) :
    ∑ k ∈ Finset.range (n + 1), (bernsteinPolynomial ℝ n k).eval x * t ^ k =
      ((1 - x) + t * x) ^ n := by
  have h := sum_simsekBernstein_mul_pow le_rfl zero_lt_one n x t
  simpa [simsekBernstein_zero_one_eq_bernsteinPolynomial] using h

/-- Exponential generating identity for classical Bernstein polynomials on $[0, 1]$. -/
theorem sum_bernsteinPolynomial_mul_exp (n : ℕ) (x y : ℝ) :
    ∑ k ∈ Finset.range (n + 1), (bernsteinPolynomial ℝ n k).eval x * Real.exp (k * y) =
      ((1 - x) + x * Real.exp y) ^ n := by
  have h := sum_bernsteinPolynomial_mul_pow n x (Real.exp y)
  simpa [← Real.exp_nat_mul, mul_comm (Real.exp y) x] using h

/-- Counterexample showing the stray variable `t` in the remark's exponential generating formula
$\sum_{k=0}^n B_k^n(x) e^{k y} = ((1 - x) + t e^y)^n$. -/
theorem exists_bernsteinPolynomial_mul_exp_typo_ne :
    ∃ (n : ℕ) (x y t : ℝ), x ∈ Set.Icc 0 1 ∧
      ∑ k ∈ Finset.range (n + 1), (bernsteinPolynomial ℝ n k).eval x * Real.exp (k * y) ≠
        ((1 - x) + t * Real.exp y) ^ n := by
  refine ⟨1, 1, 0, 0, ⟨zero_le_one, le_rfl⟩, ?_⟩
  rw [sum_bernsteinPolynomial_mul_exp]
  norm_num

/-- Bivariate Bernstein basis function $B_{i, j, k}^n(s, t) = \frac{n!}{i! j! k!} s^i t^j
(1 - s - t)^k$. -/
noncomputable def bivariateBernstein (n i j k : ℕ) (s t : ℝ) : ℝ :=
  (n.factorial : ℝ) / ((i.factorial : ℝ) * (j.factorial : ℝ) * (k.factorial : ℝ)) *
    s ^ i * t ^ j * (1 - s - t) ^ k

/-- Definitional unfolding of `Papers.arxiv_1012_5538.bivariateBernstein`. -/
lemma bivariateBernstein_def (n i j k : ℕ) (s t : ℝ) :
    bivariateBernstein n i j k s t =
      (n.factorial : ℝ) / ((i.factorial : ℝ) * (j.factorial : ℝ) * (k.factorial : ℝ)) *
        s ^ i * t ^ j * (1 - s - t) ^ k := rfl

/-- Polynomial generating identity for bivariate Bernstein basis functions over triples
$i + j + k = n$. -/
theorem sum_bivariateBernstein_mul_pow (n : ℕ) (s t x y : ℝ) :
    ∑ ijk ∈ Finset.Nat.antidiagonalTuple 3 n,
        bivariateBernstein n (ijk 0) (ijk 1) (ijk 2) s t * x ^ ijk 0 * y ^ ijk 1 =
      ((1 - s - t) + s * x + t * y) ^ n := by
  let v : Fin 3 → ℝ := ![s * x, t * y, 1 - s - t]
  have hsum_v : ∑ r : Fin 3, v r = (1 - s - t) + s * x + t * y := by
    rw [Fin.sum_univ_three]
    dsimp [v]
    ring
  rw [← hsum_v, Finset.sum_pow_eq_sum_piAntidiag, Finset.piAntidiag_univ_fin_eq_antidiagonalTuple]
  refine Finset.sum_congr rfl fun ijk hijk ↦ ?_
  have hsum_ijk : ijk 0 + ijk 1 + ijk 2 = n := by
    rw [← Fin.sum_univ_three ijk]
    exact Finset.Nat.mem_antidiagonalTuple.mp hijk
  have hspec : (ijk 0).factorial * (ijk 1).factorial * (ijk 2).factorial *
      Nat.multinomial Finset.univ ijk = n.factorial := by
    have hs := Nat.multinomial_spec Finset.univ ijk
    rw [Fin.prod_univ_three, Fin.sum_univ_three, hsum_ijk] at hs
    exact hs
  have hfac_ne :
      ((ijk 0).factorial : ℝ) * ((ijk 1).factorial : ℝ) * ((ijk 2).factorial : ℝ) ≠ 0 := by
    positivity
  have hmult : (Nat.multinomial Finset.univ ijk : ℝ) =
      (n.factorial : ℝ) /
        (((ijk 0).factorial : ℝ) * ((ijk 1).factorial : ℝ) * ((ijk 2).factorial : ℝ)) := by
    rw [eq_div_iff hfac_ne]
    exact_mod_cast (by
      rw [mul_comm]
      exact hspec)
  have hprod :
      ∏ r : Fin 3, v r ^ ijk r = (s * x) ^ ijk 0 * (t * y) ^ ijk 1 * (1 - s - t) ^ ijk 2 := by
    rw [Fin.prod_univ_three]
    rfl
  rw [bivariateBernstein_def, hmult, hprod, mul_pow, mul_pow]
  ring

/-- Exponential generating identity for bivariate Bernstein basis functions over triples
$i + j + k = n$. -/
theorem sum_bivariateBernstein_mul_exp (n : ℕ) (s t x y : ℝ) :
    ∑ ijk ∈ Finset.Nat.antidiagonalTuple 3 n,
        bivariateBernstein n (ijk 0) (ijk 1) (ijk 2) s t *
          Real.exp ((ijk 0 : ℝ) * x) * Real.exp ((ijk 1 : ℝ) * y) =
      ((1 - s - t) + s * Real.exp x + t * Real.exp y) ^ n := by
  have h := sum_bivariateBernstein_mul_pow n s t (Real.exp x) (Real.exp y)
  simpa only [← Real.exp_nat_mul] using h

end GeneratingIdentities

section Properties

/-- Nonnegativity of `simsekBernstein k n x a b m` for $0 \le a < b$ and $x \in [a, b]$. -/
theorem simsekBernstein_nonneg {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (k : ℤ) (n : ℕ)
    {x : ℝ} (hx : x ∈ Set.Icc a b) (m : ℤ) :
    0 ≤ simsekBernstein k n x a b m := by
  rcases lt_or_ge k 0 with hk | hk
  · rw [simsekBernstein_of_neg hk]
  · obtain ⟨k', rfl⟩ := Int.eq_ofNat_of_zero_le hk
    rw [simsekBernstein_eq_eval ha hab k' n m x]
    have hxa : 0 ≤ x - a := sub_nonneg.mpr hx.1
    have hbx : 0 ≤ b - x := sub_nonneg.mpr hx.2
    have hba : 0 < b - a := sub_pos.mpr hab
    positivity

/-- Reflection symmetry $\mathbb{Y}_k^n(x; a, b, m) = \mathbb{Y}_{n - k}^n(b + a - x; a, b, m)$
for $0 \le a < b$ and $k \le n$. -/
theorem simsekBernstein_symm {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) {k n : ℕ} (hkn : k ≤ n)
    (x : ℝ) (m : ℤ) :
    simsekBernstein (k : ℤ) n x a b m =
      simsekBernstein ((n - k : ℕ) : ℤ) n (b + a - x) a b m := by
  rw [simsekBernstein_eq_eval ha hab k n m x,
    simsekBernstein_eq_eval ha hab (n - k) n m (b + a - x), Nat.choose_symm hkn,
    Nat.sub_sub_self hkn]
  have h1 : b + a - x - a = b - x := by ring
  have h2 : b - (b + a - x) = x - a := by ring
  rw [h1, h2]
  ring

/-- Integer-indexed reflection symmetry $\mathbb{Y}_k^n(x; a, b, m) =
\mathbb{Y}_{n - k}^n(b + a - x; a, b, m)$ for all $k \in \mathbb{Z}$. -/
theorem simsekBernstein_int_symm {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (k : ℤ) (n : ℕ)
    (x : ℝ) (m : ℤ) :
    simsekBernstein k n x a b m = simsekBernstein ((n : ℤ) - k) n (b + a - x) a b m := by
  rcases lt_or_ge k 0 with hk | hk
  · rw [simsekBernstein_of_neg hk,
      show (n : ℤ) - k = (((n + (-k).toNat : ℕ)) : ℤ) by omega,
      simsekBernstein_eq_of_lt ha hab (by omega : n < n + (-k).toNat)]
  · obtain ⟨k', rfl⟩ := Int.eq_ofNat_of_zero_le hk
    by_cases hkn : k' ≤ n
    · rw [show (n : ℤ) - (k' : ℤ) = ((n - k' : ℕ) : ℤ) by omega]
      exact simsekBernstein_symm ha hab hkn x m
    · have hlt : n < k' := Nat.lt_of_not_ge hkn
      rw [simsekBernstein_eq_of_lt ha hab hlt,
        simsekBernstein_of_neg (by omega : (n : ℤ) - (k' : ℤ) < 0)]

/-- Counterexample witnessing that the left corner value $\mathbb{Y}_0^n(a; a, b, m)$ need not
equal $1$ when $m \ne n$ (evaluated at $a = 0, b = 2, n = 2, k = 0, m = 1$). -/
theorem exists_simsekBernstein_left_ne_one :
    ∃ (a b : ℝ) (n k m : ℕ), 0 ≤ a ∧ a < b ∧ 1 ≤ m ∧ k ≤ n ∧ k = 0 ∧
      simsekBernstein (k : ℤ) n a a b (m : ℤ) ≠ 1 := by
  refine ⟨0, 2, 2, 0, 1, le_rfl, by norm_num, le_rfl, by omega, rfl, ?_⟩
  rw [simsekBernstein_eq_eval le_rfl (by norm_num : (0 : ℝ) < 2) 0 2 ((1 : ℕ) : ℤ) 0]
  norm_num

/-- Counterexample witnessing that the right corner value $\mathbb{Y}_n^n(b; a, b, m)$ need not
equal $1$ when $m \ne n$ (evaluated at $a = 0, b = 2, n = 2, k = 2, m = 1$). -/
theorem exists_simsekBernstein_right_ne_one :
    ∃ (a b : ℝ) (n k m : ℕ), 0 ≤ a ∧ a < b ∧ 1 ≤ m ∧ k ≤ n ∧ k = n ∧
      simsekBernstein (k : ℤ) n b a b (m : ℤ) ≠ 1 := by
  refine ⟨0, 2, 2, 2, 1, le_rfl, by norm_num, le_rfl, le_rfl, rfl, ?_⟩
  rw [simsekBernstein_eq_eval le_rfl (by norm_num : (0 : ℝ) < 2) 2 2 ((1 : ℕ) : ℤ) 2]
  norm_num

/-- Corrected left-endpoint value $\mathbb{Y}_k^n(a; a, b, m)$ for $0 \le a < b$. -/
theorem simsekBernstein_left {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (k n : ℕ) (m : ℤ) :
    simsekBernstein (k : ℤ) n a a b m = if k = 0 then (b - a) ^ ((n : ℤ) - m) else 0 := by
  rw [simsekBernstein_eq_zpow_mul_bernsteinInt ha hab (k : ℤ) n m a,
    Polynomial.bernsteinInt_natCast, sub_self, zero_div, bernsteinPolynomial.eval_at_0]
  split_ifs <;> simp

/-- Corrected right-endpoint value $\mathbb{Y}_k^n(b; a, b, m)$ for $0 \le a < b$. -/
theorem simsekBernstein_right {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (k n : ℕ) (m : ℤ) :
    simsekBernstein (k : ℤ) n b a b m = if k = n then (b - a) ^ ((n : ℤ) - m) else 0 := by
  have hba : (b - a) / (b - a) = 1 := div_self (sub_ne_zero.mpr hab.ne')
  rw [simsekBernstein_eq_zpow_mul_bernsteinInt ha hab (k : ℤ) n m b,
    Polynomial.bernsteinInt_natCast, hba, bernsteinPolynomial.eval_at_1]
  split_ifs <;> simp

/-- Left-endpoint Kronecker delta value $\mathbb{Y}_k^n(a; a, b, n)$ when $m = n$. -/
theorem simsekBernstein_left_eq_ite {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (k n : ℕ) :
    simsekBernstein (k : ℤ) n a a b (n : ℤ) = if k = 0 then 1 else 0 := by
  rw [simsekBernstein_left ha hab k n (n : ℤ), sub_self, zpow_zero]

/-- Right-endpoint Kronecker delta value $\mathbb{Y}_k^n(b; a, b, n)$ when $m = n$. -/
theorem simsekBernstein_right_eq_ite {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (k n : ℕ) :
    simsekBernstein (k : ℤ) n b a b (n : ℤ) = if k = n then 1 else 0 := by
  rw [simsekBernstein_right ha hab k n (n : ℤ), sub_self, zpow_zero]

/-- Alternating sum identity for `simsekBernstein` with $m = n$. -/
theorem sum_neg_one_pow_mul_simsekBernstein {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (n : ℕ) (x : ℝ) :
    ∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k * simsekBernstein (k : ℤ) n x a b (n : ℤ) =
      ((a + b - 2 * x) / (b - a)) ^ n := by
  have h := sum_simsekBernstein_mul_pow ha hab n x (-1)
  have hcomm :
      (∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k * simsekBernstein (k : ℤ) n x a b (n : ℤ)) =
        ∑ k ∈ Finset.range (n + 1), simsekBernstein (k : ℤ) n x a b (n : ℤ) * (-1 : ℝ) ^ k :=
    Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  rw [hcomm, h]
  congr 1
  ring

/-- Generalized Bernstein polynomial $\mathcal{P}(x, a, b, m) =
\sum_{k = 0}^n c_k \mathbb{Y}_k^n(x; a, b, m)$. -/
noncomputable def simsekPoly (n : ℕ) (c : ℕ → ℝ) (x a b : ℝ) (m : ℤ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), c k * simsekBernstein (k : ℤ) n x a b m

/-- Definitional unfolding of `Papers.arxiv_1012_5538.simsekPoly`. -/
lemma simsekPoly_def (n : ℕ) (c : ℕ → ℝ) (x a b : ℝ) (m : ℤ) :
    simsekPoly n c x a b m =
      ∑ k ∈ Finset.range (n + 1), c k * simsekBernstein (k : ℤ) n x a b m := rfl

/-- Specialization of `simsekPoly` to $a = 0, b = 1$ in terms of `bernsteinPolynomial`. -/
theorem simsekPoly_zero_one (n : ℕ) (c : ℕ → ℝ) (x : ℝ) (m : ℤ) :
    simsekPoly n c x 0 1 m =
      ∑ k ∈ Finset.range (n + 1), c k * (bernsteinPolynomial ℝ n k).eval x := by
  simp_rw [simsekPoly_def, simsekBernstein_zero_one_eq_bernsteinPolynomial]

end Properties

end Papers.«arxiv_1012_5538»
