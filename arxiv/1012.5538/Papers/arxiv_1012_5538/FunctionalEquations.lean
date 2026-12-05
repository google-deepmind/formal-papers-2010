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

public import Papers.arxiv_1012_5538.Defs

/-!
# Functional Equations, Subdivision, Power Multiplication, and Degree Elevation

Formalization of functional equations for the generalized Bernstein generating function
`simsekGenFun`, multiplicative addition and affine subdivision identities for `simsekBernstein` and
`bernsteinPolynomial`, multiplication and division by powers of `(x - a) / (b - a)` and
`(b - x) / (b - a)`, and degree elevation for `simsekPoly`, following Yilmaz Simsek,
*Generating functions for the Bernstein polynomials: A unified approach to deriving identities for
the Bernstein basis functions* (`arXiv:1012.5538v1`).

## Main declarations

- `Papers.arxiv_1012_5538.simsekGenFun_mul_simsekGenFun`,
  `Papers.arxiv_1012_5538.simsekBernstein_add_eq_sum`,
  `Papers.arxiv_1012_5538.bernsteinPolynomial_add_eq_sum`: product functional equation and
  multiplicative addition identity for generalized and classical Bernstein basis functions.
- `Papers.arxiv_1012_5538.exists_subdivision_genFun_ne`,
  `Papers.arxiv_1012_5538.exists_subdivision_theorem3_ne`,
  `Papers.arxiv_1012_5538.simsekGenFun_affineSubdiv`,
  `Papers.arxiv_1012_5538.simsekBernstein_affineSubdiv`,
  `Papers.arxiv_1012_5538.bernsteinPolynomial_eval_mul`,
  `Papers.arxiv_1012_5538.bernsteinPolynomial_eval_one_sub_mul_add`,
  `Papers.arxiv_1012_5538.bernsteinPolynomial_eval_convex_comb`: subdivision functional equation,
  affine subdivision repair, counterexamples to the unrescaled formulas, and classical subdivision
  identities.
- `Papers.arxiv_1012_5538.exists_mul_pow_genFun_typo_ne`,
  `Papers.arxiv_1012_5538.pow_mul_simsekGenFun`,
  `Papers.arxiv_1012_5538.pow_div_sub_mul_simsekBernstein`,
  `Papers.arxiv_1012_5538.div_sub_mul_simsekBernstein`,
  `Papers.arxiv_1012_5538.X_mul_eval_bernsteinPolynomial`,
  `Papers.arxiv_1012_5538.pow_sub_div_mul_simsekBernstein`,
  `Papers.arxiv_1012_5538.sub_div_mul_simsekBernstein`,
  `Papers.arxiv_1012_5538.pow_div_sub_mul_simsekPoly`,
  `Papers.arxiv_1012_5538.pow_sub_div_mul_simsekPoly`,
  `Papers.arxiv_1012_5538.simsekGenFun_div_pow_sub`,
  `Papers.arxiv_1012_5538.simsekBernstein_div_pow_sub`,
  `Papers.arxiv_1012_5538.simsekBernstein_div_pow_sub_right`,
  `Papers.arxiv_1012_5538.exists_simsekPoly_div_ne_of_coeff_ne_zero`,
  `Papers.arxiv_1012_5538.exists_simsekPoly_div_right_ne_of_coeff_ne_zero`,
  `Papers.arxiv_1012_5538.simsekPoly_div_pow_sub`,
  `Papers.arxiv_1012_5538.simsekPoly_div_pow_sub_right`: multiplication and division by powers of
  `(x - a) / (b - a)` and `(b - x) / (b - a)`, together with vanishing-coefficient counterexamples
  and repaired polynomial division identities.
- `Papers.arxiv_1012_5538.simsekBernstein_degree_elevation`,
  `Papers.arxiv_1012_5538.exists_simsekPoly_degree_elevation_sum_range_ne`,
  `Papers.arxiv_1012_5538.simsekPoly_degree_elevation`: basis and polynomial degree elevation with
  counterexample to the truncated summation range and repaired formula.

## Source correspondence

From `arXiv:1012.5538v1`:
- Section 2.1 (Theorem 2): `simsekGenFun_mul_simsekGenFun`, `simsekBernstein_add_eq_sum`,
  `bernsteinPolynomial_add_eq_sum`.
- Section 2.2 (Eq. (2.13), Theorem 3, Eq. (2.14), Remarks 8–9):
  `simsekGenFun_affineSubdiv`, `simsekBernstein_affineSubdiv`, `bernsteinPolynomial_eval_mul`,
  `bernsteinPolynomial_eval_one_sub_mul_add`, `bernsteinPolynomial_eval_convex_comb`.
- Section 2.5 (Eqs. (2.16)–(2.22), Remark 16): `pow_mul_simsekGenFun`,
  `pow_div_sub_mul_simsekBernstein`, `div_sub_mul_simsekBernstein`,
  `X_mul_eval_bernsteinPolynomial`, `pow_sub_div_mul_simsekBernstein`,
  `sub_div_mul_simsekBernstein`, `pow_div_sub_mul_simsekPoly`, `pow_sub_div_mul_simsekPoly`,
  `simsekGenFun_div_pow_sub`, `simsekBernstein_div_pow_sub`,
  `simsekBernstein_div_pow_sub_right`, `simsekPoly_div_pow_sub`, `simsekPoly_div_pow_sub_right`.
- Section 2.6 (Eq. (2.23), Remark 17): `simsekBernstein_degree_elevation`,
  `simsekPoly_degree_elevation`.

## Formalization notes

- Section 2.2 (Eq. (2.13), `arXiv:1012.5538v1`): evaluates `f_{\mathbb{Y}, j}` at `x y`
  rather than `a + (x - a)(y - a)/(b - a)` and omits a `b - a` factor in the exponential
  exponent `t (b - y) / (b - a)`; witnessed by `exists_subdivision_genFun_ne` and repaired in
  `simsekGenFun_affineSubdiv`.
- Section 2.2 (Theorem 3, `arXiv:1012.5538v1`): evaluates at `x y` and uses parameter
  `m = n - k` in the second factor rather than `m = n`; witnessed by
  `exists_subdivision_theorem3_ne` and repaired in `simsekBernstein_affineSubdiv`.
- Section 2.5 (unnumbered functional equation before Eq. (2.16), `arXiv:1012.5538v1`):
  writes `f_{\mathbb{Y}, k}(x, t; a, b, n)` on the right-hand side instead of
  `f_{\mathbb{Y}, k + d}(x, t; a, b, n + d)` (with `t ≠ 0`); witnessed by
  `exists_mul_pow_genFun_typo_ne` and repaired in `pow_mul_simsekGenFun`.
- Section 2.5 (unnumbered division functional equation before Eq. (2.21),
  `arXiv:1012.5538v1`): contains the typographical index `(k - f)!` in place of `(k - j)!`;
  repaired in `simsekGenFun_div_pow_sub`.
- Section 2.5 (Eqs. (2.21)–(2.22), `arXiv:1012.5538v1`): omit the vanishing
  coefficient hypotheses `c_k = 0` for `k < j` (respectively `n - j < k ≤ n`); witnessed by
  `exists_simsekPoly_div_ne_of_coeff_ne_zero` and
  `exists_simsekPoly_div_right_ne_of_coeff_ne_zero`, and repaired in `simsekPoly_div_pow_sub` and
  `simsekPoly_div_pow_sub_right`.
- Section 2.6 (Eq. (2.23), `arXiv:1012.5538v1`): sums up to `k = n` instead of `k = n + 1`;
  witnessed by `exists_simsekPoly_degree_elevation_sum_range_ne` and repaired in
  `simsekPoly_degree_elevation`.
-/

@[expose] public section

namespace Papers.«arxiv_1012_5538»

section Helpers

private lemma cauchy_prod_coeff_eq {f g : ℂ → ℂ} {a b c : ℕ → ℂ}
    (hf : ∀ t : ℂ, HasSum (fun n ↦ a n * t ^ n) (f t))
    (hg : ∀ t : ℂ, HasSum (fun n ↦ b n * t ^ n) (g t))
    (hfg : ∀ t : ℂ, HasSum (fun n ↦ c n * t ^ n) (f t * g t)) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), a j * b (n - j) = c n := by
  let pa := FormalMultilinearSeries.ofScalars ℂ a
  let pb := FormalMultilinearSeries.ofScalars ℂ b
  let pc := FormalMultilinearSeries.ofScalars ℂ c
  let d : ℕ → ℂ := fun m ↦ ∑ j ∈ Finset.range (m + 1), a j * b (m - j)
  let pab := FormalMultilinearSeries.ofScalars ℂ d
  have hpa : HasFPowerSeriesAt f pa 0 := hasFPowerSeriesAt_iff.mpr <|
    Filter.Eventually.of_forall fun t ↦ by
      simpa [pa, FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul, mul_comm (t ^ _)] using hf t
  have hpb : HasFPowerSeriesAt g pb 0 := hasFPowerSeriesAt_iff.mpr <|
    Filter.Eventually.of_forall fun t ↦ by
      simpa [pb, FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul, mul_comm (t ^ _)] using hg t
  have hpc : HasFPowerSeriesAt (fun t ↦ f t * g t) pc 0 := hasFPowerSeriesAt_iff.mpr <|
    Filter.Eventually.of_forall fun t ↦ by
      simpa [pc, FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul, mul_comm (t ^ _)] using hfg t
  obtain ⟨r₁, hr₁⟩ := hpa
  obtain ⟨r₂, hr₂⟩ := hpb
  have hnhds : Metric.eball (0 : ℂ) r₁ ∩ Metric.eball (0 : ℂ) r₂ ∈ nhds (0 : ℂ) :=
    Filter.inter_mem (Metric.eball_mem_nhds 0 hr₁.r_pos) (Metric.eball_mem_nhds 0 hr₂.r_pos)
  have hpab : HasFPowerSeriesAt (fun t ↦ f t * g t) pab 0 := by
    refine hasFPowerSeriesAt_iff.mpr (Filter.eventually_of_mem hnhds fun t ht ↦ ?_)
    have ht1 : t ∈ Metric.eball (0 : ℂ) pa.radius :=
      lt_of_lt_of_le (Metric.mem_eball.mp ht.1) hr₁.r_le
    have ht2 : t ∈ Metric.eball (0 : ℂ) pb.radius :=
      lt_of_lt_of_le (Metric.mem_eball.mp ht.2) hr₂.r_le
    have hsa : Summable fun m : ℕ ↦ ‖a m * t ^ m‖ := by
      simpa [pa, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm (a _)] using
        pa.summable_norm_apply ht1
    have hsb : Summable fun m : ℕ ↦ ‖b m * t ^ m‖ := by
      simpa [pb, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm (b _)] using
        pb.summable_norm_apply ht2
    have hprod := hasSum_sum_range_mul_of_summable_norm hsa hsb
    rw [(hf t).tsum_eq, (hg t).tsum_eq] at hprod
    rw [zero_add]
    refine hprod.congr_fun fun m ↦ ?_
    simp only [pab, FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul, d]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    calc
      t ^ m * (a j * b (m - j))
          = (t ^ j * t ^ (m - j)) * (a j * b (m - j)) := by rw [← pow_add, Nat.add_sub_of_le hjm]
      _ = a j * t ^ j * (b (m - j) * t ^ (m - j)) := by ring
  have heq : pab = pc := hpab.eq_formalMultilinearSeries hpc
  exact congrArg (fun fn ↦ fn n) (FormalMultilinearSeries.ofScalars_series_injective ℂ ℂ heq)

private lemma factorial_ne_zero_real (k : ℕ) : (k.factorial : ℝ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)

private lemma choose_factorial_mul_factorial_eq {k n : ℕ} (hkn : k ≤ n) :
    (n.choose k : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ) = (n.factorial : ℝ) := by
  exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn

private lemma choose_eq_factorial_div_real {k n : ℕ} (hkn : k ≤ n) :
    (n.choose k : ℝ) = (n.factorial : ℝ) / ((k.factorial : ℝ) * ((n - k).factorial : ℝ)) := by
  rw [eq_div_iff (mul_ne_zero (factorial_ne_zero_real k) (factorial_ne_zero_real (n - k))),
    ← mul_assoc, choose_factorial_mul_factorial_eq hkn]

end Helpers

section ProductFunctionalEquation

/-- Product functional equation for `simsekGenFun` at parameter pairs `(k₁, m₁)` and `(k₂, m₂)`
for all $0 \le a < b$, $x \in \mathbb{R}$, and $t \in \mathbb{C}$. -/
theorem simsekGenFun_mul_simsekGenFun {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (k₁ k₂ : ℕ)
    (m₁ m₂ : ℤ) (x : ℝ) (t : ℂ) :
    simsekGenFun (k₁ : ℤ) x t a b m₁ * simsekGenFun (k₂ : ℤ) x t a b m₂ =
      (((k₁ + k₂).choose k₁ : ℂ) / (2 : ℂ) ^ (k₁ + k₂)) *
        simsekGenFun ((k₁ + k₂ : ℕ) : ℤ) x (2 * t) a b (m₁ + m₂) := by
  rw [simsekGenFun_eq_closedForm ha hab k₁ m₁ x t,
    simsekGenFun_eq_closedForm ha hab k₂ m₂ x t,
    simsekGenFun_eq_closedForm ha hab (k₁ + k₂) (m₁ + m₂) x (2 * t)]
  have hba : ((b - a : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hab.ne')
  have hk₁ : (k₁.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k₁)
  have hk₂ : (k₂.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k₂)
  have hk₁₂ : ((k₁ + k₂).factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k₁ + k₂))
  have h2 : (2 : ℂ) ^ (k₁ + k₂) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hch : ((k₁ + k₂).choose k₁ : ℂ) * ((k₁.factorial : ℂ) * (k₂.factorial : ℂ)) =
      ((k₁ + k₂).factorial : ℂ) := by
    exact_mod_cast (by
      have hc := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right k₁ k₂)
      rw [Nat.add_sub_cancel_left, mul_assoc] at hc
      exact hc)
  have hzpow : ((b - a : ℝ) : ℂ) ^ m₁ * ((b - a : ℝ) : ℂ) ^ m₂ =
      ((b - a : ℝ) : ℂ) ^ (m₁ + m₂) := (zpow_add₀ hba m₁ m₂).symm
  rw [show ((b - x : ℝ) : ℂ) * (2 * t) = (((b - x : ℝ) : ℂ) * t) + (((b - x : ℝ) : ℂ) * t) by ring,
    Complex.exp_add, mul_pow, pow_add t k₁ k₂, pow_add ((x - a : ℝ) : ℂ) k₁ k₂]
  field_simp [h2, hk₁, hk₂, hk₁₂, hba]
  rw [← hzpow, ← hch]
  ring

/-- Multiplicative convolution identity for `simsekBernstein` at index `k₁ + k₂` and parameter
`m₁ + m₂`, valid for all $0 \le a < b$, $k_1, k_2, n \in \mathbb{N}$, $m_1, m_2 \in \mathbb{Z}$,
and $x \in \mathbb{R}$. -/
theorem simsekBernstein_add_eq_sum {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (k₁ k₂ n : ℕ)
    (m₁ m₂ : ℤ) (x : ℝ) :
    simsekBernstein ((k₁ + k₂ : ℕ) : ℤ) n x a b (m₁ + m₂) =
      (2 : ℝ) ^ ((k₁ + k₂ : ℤ) - n) *
          ((k₁.factorial * k₂.factorial : ℝ) / ((k₁ + k₂).factorial : ℝ)) *
        ∑ j ∈ Finset.range (n + 1),
          (n.choose j : ℝ) * simsekBernstein (k₁ : ℤ) j x a b m₁ *
            simsekBernstein (k₂ : ℤ) (n - j) x a b m₂ := by
  let coeff1R : ℕ → ℝ := fun j ↦ simsekBernstein (k₁ : ℤ) j x a b m₁ / (j.factorial : ℝ)
  let coeff2R : ℕ → ℝ := fun j ↦ simsekBernstein (k₂ : ℤ) j x a b m₂ / (j.factorial : ℝ)
  let cscaleR : ℝ := ((k₁ + k₂).choose k₁ : ℝ) / (2 : ℝ) ^ (k₁ + k₂)
  let coeff12R : ℕ → ℝ := fun m ↦
    cscaleR * simsekBernstein ((k₁ + k₂ : ℕ) : ℤ) m x a b (m₁ + m₂) * (2 : ℝ) ^ m /
      (m.factorial : ℝ)
  let coeff1 : ℕ → ℂ := fun j ↦ (coeff1R j : ℂ)
  let coeff2 : ℕ → ℂ := fun j ↦ (coeff2R j : ℂ)
  let coeff12 : ℕ → ℂ := fun m ↦ (coeff12R m : ℂ)
  have hf : ∀ t : ℂ, HasSum (fun j ↦ coeff1 j * t ^ j)
      (simsekGenFun (k₁ : ℤ) x t a b m₁) := fun t ↦ by
    simpa [coeff1, coeff1R, div_mul_eq_mul_div] using hasSum_simsekGenFun ha hab (k₁ : ℤ) m₁ x t
  have hg : ∀ t : ℂ, HasSum (fun j ↦ coeff2 j * t ^ j)
      (simsekGenFun (k₂ : ℤ) x t a b m₂) := fun t ↦ by
    simpa [coeff2, coeff2R, div_mul_eq_mul_div] using hasSum_simsekGenFun ha hab (k₂ : ℤ) m₂ x t
  have hfg : ∀ t : ℂ, HasSum (fun m ↦ coeff12 m * t ^ m)
      (simsekGenFun (k₁ : ℤ) x t a b m₁ * simsekGenFun (k₂ : ℤ) x t a b m₂) := fun t ↦ by
    rw [simsekGenFun_mul_simsekGenFun ha hab k₁ k₂ m₁ m₂ x t]
    have hmul := (hasSum_simsekGenFun ha hab ((k₁ + k₂ : ℕ) : ℤ) (m₁ + m₂) x (2 * t)).mul_left
      (cscaleR : ℂ)
    have hscale_c : (cscaleR : ℂ) = ((k₁ + k₂).choose k₁ : ℂ) / (2 : ℂ) ^ (k₁ + k₂) := by
      simp [cscaleR]
    rw [← hscale_c]
    refine hmul.congr_fun fun m ↦ ?_
    simp only [coeff12, coeff12R, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_natCast, Complex.ofReal_ofNat]
    rw [mul_pow]
    ring
  have hcoeff := congrArg Complex.re (cauchy_prod_coeff_eq hf hg hfg n)
  have hre_lhs :
      (∑ j ∈ Finset.range (n + 1), coeff1 j * coeff2 (n - j)).re =
        ∑ j ∈ Finset.range (n + 1), coeff1R j * coeff2R (n - j) := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [coeff1, coeff2, ← Complex.ofReal_mul]
  have hre_rhs : (coeff12 n).re = coeff12R n := by simp [coeff12]
  rw [hre_lhs, hre_rhs] at hcoeff
  have hsum_eq :
      ∑ j ∈ Finset.range (n + 1), coeff1R j * coeff2R (n - j) =
        (∑ j ∈ Finset.range (n + 1),
          (n.choose j : ℝ) * simsekBernstein (k₁ : ℤ) j x a b m₁ *
            simsekBernstein (k₂ : ℤ) (n - j) x a b m₂) / (n.factorial : ℝ) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hch := choose_factorial_mul_factorial_eq (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    dsimp [coeff1R, coeff2R]
    field_simp [factorial_ne_zero_real j, factorial_ne_zero_real (n - j),
      factorial_ne_zero_real n]
    rw [← hch]
    ring
  rw [hsum_eq] at hcoeff
  have hscale :
      ((∑ j ∈ Finset.range (n + 1),
          (n.choose j : ℝ) * simsekBernstein (k₁ : ℤ) j x a b m₁ *
            simsekBernstein (k₂ : ℤ) (n - j) x a b m₂)) =
        cscaleR * simsekBernstein ((k₁ + k₂ : ℕ) : ℤ) n x a b (m₁ + m₂) * (2 : ℝ) ^ n :=
    (div_left_inj₀ (factorial_ne_zero_real n)).mp hcoeff
  have hch12 : ((k₁ + k₂).choose k₁ : ℝ) * (k₁.factorial : ℝ) * (k₂.factorial : ℝ) =
      ((k₁ + k₂).factorial : ℝ) := by
    simpa [Nat.add_sub_cancel_left] using
      choose_factorial_mul_factorial_eq (Nat.le_add_right k₁ k₂)
  have hch_ne : ((k₁ + k₂).choose k₁ : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_right k₁ k₂)).ne'
  have hzpow2 : (2 : ℝ) ^ ((k₁ + k₂ : ℤ) - n) = (2 : ℝ) ^ (k₁ + k₂) / (2 : ℝ) ^ n := by
    rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), ← Nat.cast_add, zpow_natCast, zpow_natCast]
  rw [hscale, hzpow2]
  dsimp [cscaleR]
  field_simp [factorial_ne_zero_real k₁, factorial_ne_zero_real k₂,
    factorial_ne_zero_real (k₁ + k₂), hch_ne]
  rw [← hch12]
  ring

/-- Multiplicative convolution identity for classical Bernstein polynomials on `[0, 1]`. -/
theorem bernsteinPolynomial_add_eq_sum (k₁ k₂ n : ℕ) (x : ℝ) :
    (bernsteinPolynomial ℝ n (k₁ + k₂)).eval x =
      (2 : ℝ) ^ ((k₁ + k₂ : ℤ) - n) *
          ((k₁.factorial * k₂.factorial : ℝ) / ((k₁ + k₂).factorial : ℝ)) *
        ∑ j ∈ Finset.range (n + 1),
          (n.choose j : ℝ) * (bernsteinPolynomial ℝ j k₁).eval x *
            (bernsteinPolynomial ℝ (n - j) k₂).eval x := by
  have h := simsekBernstein_add_eq_sum le_rfl zero_lt_one k₁ k₂ n 0 0 x
  simp_rw [simsekBernstein_zero_one_eq_bernsteinPolynomial] at h
  exact h

end ProductFunctionalEquation

section Subdivision

/-- Counterexample showing the unrescaled subdivision generating-function equation fails at
`a = 0, b = 2, x = 1, y = 1, j = 1, n = 1, t = 1`. -/
theorem exists_subdivision_genFun_ne :
    ∃ (a b x y : ℝ) (j n : ℕ) (t : ℂ),
      0 ≤ a ∧ a < b ∧ 1 ≤ n ∧ j ≤ n ∧
        x ∈ Set.Icc a b ∧ y ∈ Set.Icc a b ∧ x * y ∈ Set.Icc a b ∧
        simsekGenFun (j : ℤ) (x * y) t a b (n : ℤ) ≠
          simsekGenFun (j : ℤ) x (t * (((y - a) / (b - a) : ℝ) : ℂ)) a b (n : ℤ) *
            Complex.exp (t * (((b - y) / (b - a) : ℝ) : ℂ)) := by
  refine ⟨0, 2, 1, 1, 1, 1, 1, le_rfl, by norm_num, le_rfl, le_rfl,
    ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ?_⟩
  rw [simsekGenFun_eq_closedForm le_rfl (by norm_num : (0 : ℝ) < 2) 1 ((1 : ℕ) : ℤ) (1 * 1) 1,
    simsekGenFun_eq_closedForm le_rfl (by norm_num : (0 : ℝ) < 2) 1 ((1 : ℕ) : ℤ) 1
      (1 * (((1 - 0) / (2 - 0) : ℝ) : ℂ))]
  intro h
  norm_num at h
  have h' : Complex.exp 1 / 2 = Complex.exp (1 / 2) * Complex.exp (1 / 2) / 4 := by
    linear_combination h
  rw [← Complex.exp_add] at h'
  norm_num at h'
  have hexp : Complex.exp (1 : ℂ) ≠ 0 := Complex.exp_ne_zero 1
  have hzero : Complex.exp (1 : ℂ) * (1 / 2 - 1 / 4) = 0 := by linear_combination h'
  rcases mul_eq_zero.mp hzero with h0 | h0
  · exact hexp h0
  · norm_num at h0

/-- Counterexample showing the unrescaled subdivision basis identity fails at
`a = 0, b = 2, x = 1, y = 1, j = 0, n = 1`. -/
theorem exists_subdivision_theorem3_ne :
    ∃ (a b x y : ℝ) (j n : ℕ),
      0 ≤ a ∧ a < b ∧ 1 ≤ n ∧ j ≤ n ∧
        x ∈ Set.Icc a b ∧ y ∈ Set.Icc a b ∧ x * y ∈ Set.Icc a b ∧
        simsekBernstein (j : ℤ) n (x * y) a b (n : ℤ) ≠
          ∑ k ∈ Finset.Icc j n,
            simsekBernstein (j : ℤ) k x a b (k : ℤ) *
              simsekBernstein (k : ℤ) n y a b ((n - k : ℕ) : ℤ) := by
  refine ⟨0, 2, 1, 1, 0, 1, le_rfl, by norm_num, le_rfl, Nat.zero_le 1,
    ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ?_⟩
  simp only [Finset.sum_Icc_succ_top (Nat.zero_le 1), Finset.Icc_self, Finset.sum_singleton,
    Nat.zero_add, Nat.sub_zero, Nat.sub_self]
  simp only [simsekBernstein_eq_eval le_rfl (by norm_num : (0 : ℝ) < 2)]
  norm_num

/-- Affine subdivision functional equation for `simsekGenFun` at the affine combination
`a + (x - a) * (y - a) / (b - a)` for all $0 \le a < b$, $j \in \mathbb{N}$, $m \in \mathbb{Z}$,
$x, y \in \mathbb{R}$, and $t \in \mathbb{C}$. -/
theorem simsekGenFun_affineSubdiv {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (j : ℕ) (m : ℤ)
    (x y : ℝ) (t : ℂ) :
    simsekGenFun (j : ℤ) (a + (x - a) * (y - a) / (b - a)) t a b m =
      simsekGenFun (j : ℤ) x (t * (((y - a) / (b - a) : ℝ) : ℂ)) a b m *
        Complex.exp (((b - y : ℝ) : ℂ) * t) := by
  have hba_real : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  rw [simsekGenFun_eq_closedForm ha hab j m (a + (x - a) * (y - a) / (b - a)) t,
    simsekGenFun_eq_closedForm ha hab j m x (t * (((y - a) / (b - a) : ℝ) : ℂ))]
  have h1 : ((a + (x - a) * (y - a) / (b - a) - a : ℝ) : ℂ) =
      ((x - a : ℝ) : ℂ) * (((y - a) / (b - a) : ℝ) : ℂ) := by
    push_cast
    ring
  have h2 : (b - (a + (x - a) * (y - a) / (b - a))) =
      (b - x) * ((y - a) / (b - a)) + (b - y) := by
    field_simp [hba_real]
    ring
  have hexp : Complex.exp (((b - (a + (x - a) * (y - a) / (b - a)) : ℝ) : ℂ) * t) =
      Complex.exp (((b - x : ℝ) : ℂ) * (t * (((y - a) / (b - a) : ℝ) : ℂ))) *
        Complex.exp (((b - y : ℝ) : ℂ) * t) := by
    rw [h2, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [h1, mul_pow, mul_pow, hexp]
  ring

/-- Affine subdivision identity for `simsekBernstein` with $m = n$ on $[a, b]$, proved from
`simsekGenFun_affineSubdiv` via power-series Cauchy convolution. -/
theorem simsekBernstein_affineSubdiv {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) {j n : ℕ}
    (hjn : j ≤ n) (x y : ℝ) :
    simsekBernstein (j : ℤ) n (a + (x - a) * (y - a) / (b - a)) a b (n : ℤ) =
      ∑ k ∈ Finset.Icc j n,
        simsekBernstein (j : ℤ) k x a b (k : ℤ) * simsekBernstein (k : ℤ) n y a b (n : ℤ) := by
  let z : ℝ := a + (x - a) * (y - a) / (b - a)
  let u : ℝ := (y - a) / (b - a)
  let coeffLR : ℕ → ℝ := fun k ↦
    simsekBernstein (j : ℤ) k x a b (n : ℤ) * u ^ k / (k.factorial : ℝ)
  let coeffRR : ℕ → ℝ := fun k ↦ (b - y) ^ k / (k.factorial : ℝ)
  let coeffZR : ℕ → ℝ := fun m ↦ simsekBernstein (j : ℤ) m z a b (n : ℤ) / (m.factorial : ℝ)
  let coeffL : ℕ → ℂ := fun k ↦ (coeffLR k : ℂ)
  let coeffR : ℕ → ℂ := fun k ↦ (coeffRR k : ℂ)
  let coeffZ : ℕ → ℂ := fun m ↦ (coeffZR m : ℂ)
  have hf : ∀ t : ℂ, HasSum (fun k ↦ coeffL k * t ^ k)
      (simsekGenFun (j : ℤ) x (t * (u : ℂ)) a b (n : ℤ)) := fun t ↦ by
    have hs := hasSum_simsekGenFun ha hab (j : ℤ) (n : ℤ) x (t * (u : ℂ))
    refine hs.congr_fun fun k ↦ ?_
    simp only [coeffL, coeffLR, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_natCast]
    rw [mul_pow]
    ring
  have hg : ∀ t : ℂ, HasSum (fun k ↦ coeffR k * t ^ k)
      (Complex.exp (((b - y : ℝ) : ℂ) * t)) := fun t ↦ by
    have hexp : HasSum (fun k : ℕ ↦ (((b - y : ℝ) : ℂ) * t) ^ k / (k.factorial : ℂ))
        (Complex.exp (((b - y : ℝ) : ℂ) * t)) := by
      rw [Complex.exp_eq_exp_ℂ]
      exact NormedSpace.expSeries_div_hasSum_exp (((b - y : ℝ) : ℂ) * t)
    refine hexp.congr_fun fun k ↦ ?_
    simp only [coeffR, coeffRR, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast]
    rw [mul_pow]
    ring
  have hfg : ∀ t : ℂ, HasSum (fun m ↦ coeffZ m * t ^ m)
      (simsekGenFun (j : ℤ) x (t * (u : ℂ)) a b (n : ℤ) *
        Complex.exp (((b - y : ℝ) : ℂ) * t)) := fun t ↦ by
    rw [← simsekGenFun_affineSubdiv ha hab j (n : ℤ) x y t]
    simpa [coeffZ, coeffZR, z, div_mul_eq_mul_div] using
      hasSum_simsekGenFun ha hab (j : ℤ) (n : ℤ) z t
  have hcoeff := congrArg Complex.re (cauchy_prod_coeff_eq hf hg hfg n)
  have hre_lhs :
      (∑ k ∈ Finset.range (n + 1), coeffL k * coeffR (n - k)).re =
        ∑ k ∈ Finset.range (n + 1), coeffLR k * coeffRR (n - k) := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [coeffL, coeffR, ← Complex.ofReal_mul]
  have hre_rhs : (coeffZ n).re = coeffZR n := by simp [coeffZ]
  rw [hre_lhs, hre_rhs] at hcoeff
  have hsum :
      simsekBernstein (j : ℤ) n z a b (n : ℤ) =
        ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℝ) * simsekBernstein (j : ℤ) k x a b (n : ℤ) * u ^ k *
            (b - y) ^ (n - k) := by
    have hmul := congrArg (· * (n.factorial : ℝ)) hcoeff.symm
    dsimp [coeffZR] at hmul
    rw [div_mul_cancel₀ _ (factorial_ne_zero_real n), Finset.sum_mul] at hmul
    rw [hmul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hch := choose_factorial_mul_factorial_eq (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    dsimp [coeffLR, coeffRR]
    field_simp [factorial_ne_zero_real k, factorial_ne_zero_real (n - k)]
    rw [← hch]
    ring
  rw [hsum]
  have hsub :
      ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℝ) * simsekBernstein (j : ℤ) k x a b (n : ℤ) * u ^ k *
            (b - y) ^ (n - k) =
        ∑ k ∈ Finset.Icc j n,
          (n.choose k : ℝ) * simsekBernstein (j : ℤ) k x a b (n : ℤ) * u ^ k *
            (b - y) ^ (n - k) := by
    rw [← Finset.sum_range_add_sum_Ico _ (show j ≤ n + 1 from Nat.le_succ_of_le hjn),
      Finset.Ico_add_one_right_eq_Icc]
    have hpre : ∑ k ∈ Finset.range j,
        (n.choose k : ℝ) * simsekBernstein (j : ℤ) k x a b (n : ℤ) * u ^ k *
          (b - y) ^ (n - k) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [simsekBernstein_eq_of_lt ha hab (Finset.mem_range.mp hk)]
      ring
    rw [hpre, zero_add]
  rw [hsub]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hba_ne : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  rw [simsekBernstein_eq_eval ha hab j k (k : ℤ) x,
    simsekBernstein_eq_eval ha hab j k (n : ℤ) x,
    simsekBernstein_eq_eval ha hab k n (n : ℤ) y]
  simp only [u, zpow_neg, zpow_natCast, div_pow]
  field_simp [hba_ne]

/-- Classical multiplicative subdivision property for `bernsteinPolynomial` on `[0, 1]`. -/
theorem bernsteinPolynomial_eval_mul {j n : ℕ} (hjn : j ≤ n) (x y : ℝ) :
    (bernsteinPolynomial ℝ n j).eval (x * y) =
      ∑ k ∈ Finset.Icc j n,
        (bernsteinPolynomial ℝ k j).eval x * (bernsteinPolynomial ℝ n k).eval y := by
  have h := simsekBernstein_affineSubdiv le_rfl zero_lt_one hjn x y
  simp_rw [simsekBernstein_zero_one_eq_bernsteinPolynomial] at h
  simpa using h

/-- Complementary affine subdivision property for `bernsteinPolynomial` at `(1 - y) * x + y`. -/
theorem bernsteinPolynomial_eval_one_sub_mul_add {j n : ℕ} (hjn : j ≤ n) (x y : ℝ) :
    (bernsteinPolynomial ℝ n j).eval ((1 - y) * x + y) =
      ∑ k ∈ Finset.range (j + 1),
        (bernsteinPolynomial ℝ (n - k) (j - k)).eval x * (bernsteinPolynomial ℝ n k).eval y := by
  have hsub : 1 - ((1 - y) * x + y) = (1 - x) * (1 - y) := by ring
  rw [← Polynomial.bernsteinPolynomial_eval_one_sub (n := n) (k := j) hjn ((1 - y) * x + y),
    hsub, bernsteinPolynomial_eval_mul (Nat.sub_le n j) (1 - x) (1 - y)]
  refine Finset.sum_bij (fun l _ ↦ n - l) (fun l hl ↦ ?_) (fun l₁ hl₁ l₂ hl₂ h ↦ ?_)
    (fun k hk ↦ ?_) (fun l hl ↦ ?_)
  · have hl_mem := Finset.mem_Icc.mp hl
    exact Finset.mem_range.mpr (by omega)
  · have hl₁_mem := Finset.mem_Icc.mp hl₁
    have hl₂_mem := Finset.mem_Icc.mp hl₂
    omega
  · have hk_mem : k ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact ⟨n - k, Finset.mem_Icc.mpr ⟨by omega, Nat.sub_le n k⟩, by omega⟩
  · have hl_mem := Finset.mem_Icc.mp hl
    have h1 : l - (n - j) = j - (n - l) := by omega
    have h2 : (bernsteinPolynomial ℝ l (l - (n - j))).eval x =
        (bernsteinPolynomial ℝ l (n - j)).eval (1 - x) := by
      have hflip := Polynomial.bernsteinPolynomial_eval_one_sub (n := l) (k := n - j) hl_mem.1
        (1 - x)
      simpa [sub_sub_cancel] using hflip
    have h3 : (bernsteinPolynomial ℝ n (n - l)).eval y =
        (bernsteinPolynomial ℝ n l).eval (1 - y) := by
      have hflip := Polynomial.bernsteinPolynomial_eval_one_sub (n := n) (k := l) hl_mem.2 (1 - y)
      simpa [sub_sub_cancel] using hflip
    rw [← h2, ← h3, Nat.sub_sub_self hl_mem.2, h1]

/-- General convex-combination subdivision property for `bernsteinPolynomial` at
`(1 - y) * x + y * z`. -/
theorem bernsteinPolynomial_eval_convex_comb (j n : ℕ) (x y z : ℝ) :
    (bernsteinPolynomial ℝ n j).eval ((1 - y) * x + y * z) =
      ∑ k ∈ Finset.range (n + 1),
        (∑ pq ∈ Finset.antidiagonal j,
          (bernsteinPolynomial ℝ (n - k) pq.1).eval x *
            (bernsteinPolynomial ℝ k pq.2).eval z) *
          (bernsteinPolynomial ℝ n k).eval y := by
  let gen : ℝ → Polynomial ℝ := fun u ↦ Polynomial.C (1 - u) + Polynomial.C u * Polynomial.X
  have hgen_pow : ∀ (m : ℕ) (u : ℝ),
      gen u ^ m = ∑ i ∈ Finset.range (m + 1),
        Polynomial.C ((bernsteinPolynomial ℝ m i).eval u) * Polynomial.X ^ i := by
    intro m u
    dsimp [gen]
    rw [add_comm, add_pow]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [_root_.bernsteinPolynomial, Polynomial.eval_mul, Polynomial.eval_mul,
      Polynomial.eval_natCast, Polynomial.eval_pow, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_one, Polynomial.eval_X, mul_pow, ← Polynomial.C_pow, ← Polynomial.C_pow,
      ← Polynomial.C_eq_natCast]
    simp only [Polynomial.C_mul]
    ring
  have hcoeff_gen : ∀ (m : ℕ) (u : ℝ) (r : ℕ),
      (∑ i ∈ Finset.range (m + 1),
          Polynomial.C ((bernsteinPolynomial ℝ m i).eval u) * Polynomial.X ^ i).coeff r =
        (bernsteinPolynomial ℝ m r).eval u := by
    intro m u r
    rw [Polynomial.finsetSum_coeff]
    simp_rw [Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
    split_ifs with hrm
    · rfl
    · have hlt : m < r := by
        rw [Finset.mem_range] at hrm
        omega
      rw [_root_.bernsteinPolynomial.eq_zero_of_lt ℝ hlt, Polynomial.eval_zero]
  have hconvex : gen ((1 - y) * x + y * z) =
      Polynomial.C (1 - y) * gen x + Polynomial.C y * gen z := by
    dsimp [gen]
    simp only [map_sub, map_add, map_mul, map_one]
    ring
  have hpoly :
      gen ((1 - y) * x + y * z) ^ n =
        ∑ k ∈ Finset.range (n + 1),
          Polynomial.C ((bernsteinPolynomial ℝ n k).eval y) * (gen x ^ (n - k) * gen z ^ k) := by
    rw [hconvex, add_comm, add_pow]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [_root_.bernsteinPolynomial, Polynomial.eval_mul, Polynomial.eval_mul,
      Polynomial.eval_natCast, Polynomial.eval_pow, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_one, Polynomial.eval_X, mul_pow, mul_pow, ← Polynomial.C_pow,
      ← Polynomial.C_pow, ← Polynomial.C_eq_natCast]
    simp only [Polynomial.C_mul]
    ring
  have hcoeff := congrArg (fun p : Polynomial ℝ ↦ p.coeff j) hpoly
  rw [hgen_pow n ((1 - y) * x + y * z), hcoeff_gen n ((1 - y) * x + y * z) j,
    Polynomial.finsetSum_coeff] at hcoeff
  rw [hcoeff]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.coeff_C_mul, hgen_pow (n - k) x, hgen_pow k z, Polynomial.coeff_mul,
    mul_comm ((bernsteinPolynomial ℝ n k).eval y)]
  congr 1
  refine Finset.sum_congr rfl fun pq _ ↦ ?_
  rw [hcoeff_gen (n - k) x pq.1, hcoeff_gen k z pq.2]

end Subdivision

section MultiplicationAndDivision

/-- Counterexample showing the misprinted multiplication functional equation with `f_{Y, k}`
instead of `f_{Y, k + d}` fails at `a = 0, b = 1, x = 1/2, k = 0, n = 1, d = 1, t = 1`. -/
theorem exists_mul_pow_genFun_typo_ne :
    ∃ (a b x : ℝ) (k n d : ℕ) (t : ℂ),
      0 ≤ a ∧ a < b ∧ 1 ≤ n ∧ k ≤ n ∧ 1 ≤ d ∧ x ∈ Set.Icc a b ∧ t ≠ 0 ∧
        (((x - a) / (b - a) : ℝ) : ℂ) ^ d * simsekGenFun (k : ℤ) x t a b (n : ℤ) ≠
          (((k + d).factorial : ℂ) / ((k.factorial : ℂ) * t ^ d)) *
            simsekGenFun (k : ℤ) x t a b (n : ℤ) := by
  refine ⟨0, 1, 1 / 2, 0, 1, 1, 1, le_rfl, zero_lt_one, le_rfl, Nat.zero_le 1, le_rfl,
    ⟨by norm_num, by norm_num⟩, one_ne_zero, ?_⟩
  rw [simsekGenFun_zero_one 0 (1 / 2) 1 ((1 : ℕ) : ℤ)]
  intro h
  norm_num at h

/-- Multiplication functional equation for `simsekGenFun` by `((x - a) / (b - a)) ^ d` when
$0 \le a < b$ and $t \ne 0$. -/
theorem pow_mul_simsekGenFun {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (k d : ℕ) (n : ℤ)
    (x : ℝ) {t : ℂ} (ht : t ≠ 0) :
    (((x - a) / (b - a) : ℝ) : ℂ) ^ d * simsekGenFun (k : ℤ) x t a b n =
      (((k + d).factorial : ℂ) / ((k.factorial : ℂ) * t ^ d)) *
        simsekGenFun ((k + d : ℕ) : ℤ) x t a b (n + d) := by
  rw [simsekGenFun_eq_closedForm ha hab k n x t,
    simsekGenFun_eq_closedForm ha hab (k + d) (n + d) x t]
  have hba : ((b - a : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hab.ne')
  have hk : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hkd : ((k + d).factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k + d))
  have htd : t ^ d ≠ 0 := pow_ne_zero d ht
  have hzpow : ((b - a : ℝ) : ℂ) ^ (n + (d : ℤ)) =
      ((b - a : ℝ) : ℂ) ^ n * ((b - a : ℝ) : ℂ) ^ d := by
    rw [zpow_add₀ hba, zpow_natCast]
  rw [Complex.ofReal_div, div_pow, pow_add t k d, pow_add ((x - a : ℝ) : ℂ) k d, hzpow]
  field_simp [hba, hk, hkd, htd]

/-- Multiplication of `simsekBernstein k n x a b n` by `((x - a) / (b - a)) ^ d`. -/
theorem pow_div_sub_mul_simsekBernstein {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (k n d : ℕ)
    (x : ℝ) :
    ((x - a) / (b - a)) ^ d * simsekBernstein (k : ℤ) n x a b (n : ℤ) =
      ((n.factorial * (k + d).factorial : ℝ) /
          ((k.factorial : ℝ) * ((n + d).factorial : ℝ))) *
        simsekBernstein ((k + d : ℕ) : ℤ) (n + d) x a b ((n + d : ℕ) : ℤ) := by
  by_cases hkn : k ≤ n
  · rw [simsekBernstein_eq_eval ha hab k n (n : ℤ) x,
      simsekBernstein_eq_eval ha hab (k + d) (n + d) ((n + d : ℕ) : ℤ) x,
      Nat.add_sub_add_right]
    have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
    have hch1 := choose_eq_factorial_div_real hkn
    have hch2 : ((n + d).choose (k + d) : ℝ) =
        ((n + d).factorial : ℝ) / (((k + d).factorial : ℝ) * ((n - k).factorial : ℝ)) := by
      simpa [Nat.add_sub_add_right] using choose_eq_factorial_div_real (Nat.add_le_add_right hkn d)
    rw [hch1, hch2, div_pow, pow_add (x - a) k d, zpow_neg, zpow_neg,
      zpow_natCast, zpow_natCast, pow_add (b - a) n d]
    field_simp [hba, factorial_ne_zero_real k, factorial_ne_zero_real n,
      factorial_ne_zero_real (n - k), factorial_ne_zero_real (k + d),
      factorial_ne_zero_real (n + d)]
  · have hlt : n < k := Nat.lt_of_not_ge hkn
    rw [simsekBernstein_eq_of_lt ha hab hlt,
      simsekBernstein_eq_of_lt ha hab (Nat.add_lt_add_right hlt d), mul_zero, mul_zero]

/-- Degree-$1$ multiplication of `simsekBernstein k n x a b n` by `(x - a) / (b - a)`. -/
theorem div_sub_mul_simsekBernstein {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (k n : ℕ) (x : ℝ) :
    ((x - a) / (b - a)) * simsekBernstein (k : ℤ) n x a b (n : ℤ) =
      (((k : ℝ) + 1) / ((n : ℝ) + 1)) *
        simsekBernstein ((k + 1 : ℕ) : ℤ) (n + 1) x a b ((n + 1 : ℕ) : ℤ) := by
  have h := pow_div_sub_mul_simsekBernstein ha hab k n 1 x
  have hcoeff :
      ((n.factorial * (k + 1).factorial : ℝ) / ((k.factorial : ℝ) * ((n + 1).factorial : ℝ))) =
        ((k : ℝ) + 1) / ((n : ℝ) + 1) := by
    have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    rw [Nat.factorial_succ k, Nat.factorial_succ n]
    push_cast
    field_simp [factorial_ne_zero_real k, factorial_ne_zero_real n, hn1]
  simpa [pow_one, hcoeff] using h

/-- Multiplication of `(bernsteinPolynomial ℝ n k).eval x` by `x`. -/
theorem X_mul_eval_bernsteinPolynomial (k n : ℕ) (x : ℝ) :
    x * (bernsteinPolynomial ℝ n k).eval x =
      (((k : ℝ) + 1) / ((n : ℝ) + 1)) * (bernsteinPolynomial ℝ (n + 1) (k + 1)).eval x := by
  have h := div_sub_mul_simsekBernstein le_rfl zero_lt_one k n x
  simp_rw [simsekBernstein_zero_one_eq_bernsteinPolynomial] at h
  simpa using h

/-- Multiplication of `simsekBernstein k n x a b n` by `((b - x) / (b - a)) ^ d` for `k ≤ n`. -/
theorem pow_sub_div_mul_simsekBernstein {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) {k n : ℕ}
    (hkn : k ≤ n) (d : ℕ) (x : ℝ) :
    ((b - x) / (b - a)) ^ d * simsekBernstein (k : ℤ) n x a b (n : ℤ) =
      ((n.factorial * (n + d - k).factorial : ℝ) /
          (((n + d).factorial : ℝ) * ((n - k).factorial : ℝ))) *
        simsekBernstein (k : ℤ) (n + d) x a b ((n + d : ℕ) : ℤ) := by
  rw [simsekBernstein_eq_eval ha hab k n (n : ℤ) x,
    simsekBernstein_eq_eval ha hab k (n + d) ((n + d : ℕ) : ℤ) x]
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  have hch1 := choose_eq_factorial_div_real hkn
  have hch2 := choose_eq_factorial_div_real (le_trans hkn (Nat.le_add_right n d))
  have hsub : n + d - k = d + (n - k) := by omega
  rw [hch1, hch2, div_pow, hsub, pow_add (b - x) d (n - k), zpow_neg, zpow_neg, zpow_natCast,
    zpow_natCast, pow_add (b - a) n d]
  field_simp [hba, factorial_ne_zero_real k, factorial_ne_zero_real n,
    factorial_ne_zero_real (n - k), factorial_ne_zero_real (d + (n - k)),
    factorial_ne_zero_real (n + d)]

/-- Degree-$1$ multiplication of `simsekBernstein k n x a b n` by `(b - x) / (b - a)` for
`k ≤ n`. -/
theorem sub_div_mul_simsekBernstein {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) {k n : ℕ}
    (hkn : k ≤ n) (x : ℝ) :
    ((b - x) / (b - a)) * simsekBernstein (k : ℤ) n x a b (n : ℤ) =
      (((n : ℝ) + 1 - k) / ((n : ℝ) + 1)) *
        simsekBernstein (k : ℤ) (n + 1) x a b ((n + 1 : ℕ) : ℤ) := by
  have h := pow_sub_div_mul_simsekBernstein ha hab hkn 1 x
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hsub : n + 1 - k = (n - k) + 1 := by omega
  have hcoeff :
      ((n.factorial * (n + 1 - k).factorial : ℝ) /
          (((n + 1).factorial : ℝ) * ((n - k).factorial : ℝ))) =
        ((n : ℝ) + 1 - k) / ((n : ℝ) + 1) := by
    rw [hsub, Nat.factorial_succ (n - k), Nat.factorial_succ n]
    push_cast
    rw [Nat.cast_sub hkn]
    field_simp [factorial_ne_zero_real (n - k), factorial_ne_zero_real n, hn1]
    ring
  simpa [pow_one, hcoeff] using h

/-- Multiplication of `simsekPoly n c x a b n` by `((x - a) / (b - a)) ^ d`. -/
theorem pow_div_sub_mul_simsekPoly {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (n d : ℕ)
    (c : ℕ → ℝ) (x : ℝ) :
    ((x - a) / (b - a)) ^ d * simsekPoly n c x a b (n : ℤ) =
      ∑ k ∈ Finset.range (n + 1),
        c k * ((n.factorial * (k + d).factorial : ℝ) /
            ((k.factorial : ℝ) * ((n + d).factorial : ℝ))) *
          simsekBernstein ((k + d : ℕ) : ℤ) (n + d) x a b ((n + d : ℕ) : ℤ) := by
  rw [simsekPoly_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_left_comm, pow_div_sub_mul_simsekBernstein ha hab k n d x, mul_assoc]

/-- Multiplication of `simsekPoly n c x a b n` by `((b - x) / (b - a)) ^ d`. -/
theorem pow_sub_div_mul_simsekPoly {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (n d : ℕ)
    (c : ℕ → ℝ) (x : ℝ) :
    ((b - x) / (b - a)) ^ d * simsekPoly n c x a b (n : ℤ) =
      ∑ k ∈ Finset.range (n + 1),
        c k * ((n.factorial * (n + d - k).factorial : ℝ) /
            (((n + d).factorial : ℝ) * ((n - k).factorial : ℝ))) *
          simsekBernstein (k : ℤ) (n + d) x a b ((n + d : ℕ) : ℤ) := by
  rw [simsekPoly_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [mul_left_comm, pow_sub_div_mul_simsekBernstein ha hab hkn d x, mul_assoc]

/-- Division functional equation for `simsekGenFun` by `((x - a) / (b - a)) ^ j` when
$0 \le a < b$, $j \le k$, and $x \ne a$. -/
theorem simsekGenFun_div_pow_sub {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) {j k : ℕ} (hjk : j ≤ k)
    (n : ℤ) {x : ℝ} (hxa : x ≠ a) (t : ℂ) :
    simsekGenFun (k : ℤ) x t a b n / (((x - a) / (b - a) : ℝ) : ℂ) ^ j =
      (((k - j).factorial : ℂ) * t ^ j / (k.factorial : ℂ)) *
        simsekGenFun ((k - j : ℕ) : ℤ) x t a b (n - j) := by
  rw [simsekGenFun_eq_closedForm ha hab k n x t,
    simsekGenFun_eq_closedForm ha hab (k - j) (n - j) x t]
  have hxa_c : ((x - a : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hxa)
  have hba_c : ((b - a : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hab.ne')
  have hkf : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hkjf : ((k - j).factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - j))
  have ht_pow : t ^ k = t ^ j * t ^ (k - j) := by
    rw [← pow_add, Nat.add_sub_of_le hjk]
  have hxa_pow : ((x - a : ℝ) : ℂ) ^ k = ((x - a : ℝ) : ℂ) ^ j * ((x - a : ℝ) : ℂ) ^ (k - j) := by
    rw [← pow_add, Nat.add_sub_of_le hjk]
  have hzpow : ((b - a : ℝ) : ℂ) ^ (n - (j : ℤ)) =
      ((b - a : ℝ) : ℂ) ^ n / ((b - a : ℝ) : ℂ) ^ j := by
    rw [zpow_sub₀ hba_c, zpow_natCast]
  rw [Complex.ofReal_div, div_pow, ht_pow, hxa_pow, hzpow]
  field_simp [hxa_c, hba_c, hkf, hkjf]

/-- Division of `simsekBernstein k n x a b n` by `((x - a) / (b - a)) ^ j` for `j ≤ k ≤ n` and
`x ≠ a`. -/
theorem simsekBernstein_div_pow_sub {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) {j k n : ℕ}
    (hjk : j ≤ k) (hkn : k ≤ n) {x : ℝ} (hxa : x ≠ a) :
    simsekBernstein (k : ℤ) n x a b (n : ℤ) / ((x - a) / (b - a)) ^ j =
      ((n.factorial * (k - j).factorial : ℝ) /
          ((k.factorial : ℝ) * ((n - j).factorial : ℝ))) *
        simsekBernstein ((k - j : ℕ) : ℤ) (n - j) x a b ((n - j : ℕ) : ℤ) := by
  have hfrac_nz : ((x - a) / (b - a)) ^ j ≠ 0 :=
    pow_ne_zero j (div_ne_zero (sub_ne_zero.mpr hxa) (sub_ne_zero.mpr hab.ne'))
  rw [div_eq_iff hfrac_nz]
  have hmul := pow_div_sub_mul_simsekBernstein ha hab (k - j) (n - j) j x
  rw [Nat.sub_add_cancel hjk, Nat.sub_add_cancel (le_trans hjk hkn)] at hmul
  have hmul' := congrArg
    (((n.factorial * (k - j).factorial : ℝ) / ((k.factorial : ℝ) * ((n - j).factorial : ℝ))) * ·)
    hmul
  have hrhs :
      ((n.factorial * (k - j).factorial : ℝ) / ((k.factorial : ℝ) * ((n - j).factorial : ℝ))) *
          (((n - j).factorial * k.factorial : ℝ) / (((k - j).factorial : ℝ) * (n.factorial : ℝ)) *
            simsekBernstein (k : ℤ) n x a b (n : ℤ)) =
        simsekBernstein (k : ℤ) n x a b (n : ℤ) := by
    field_simp [factorial_ne_zero_real k, factorial_ne_zero_real n,
      factorial_ne_zero_real (k - j), factorial_ne_zero_real (n - j)]
  exact (hrhs.symm.trans hmul'.symm).trans (by ring)

/-- Division of `simsekBernstein k n x a b n` by `((b - x) / (b - a)) ^ j` for `j ≤ n - k`,
`k ≤ n`, and `x ≠ b`. -/
theorem simsekBernstein_div_pow_sub_right {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) {j k n : ℕ}
    (hjnk : j ≤ n - k) (hkn : k ≤ n) {x : ℝ} (hxb : x ≠ b) :
    simsekBernstein (k : ℤ) n x a b (n : ℤ) / ((b - x) / (b - a)) ^ j =
      ((n.factorial * (n - j - k).factorial : ℝ) /
          (((n - k).factorial : ℝ) * ((n - j).factorial : ℝ))) *
        simsekBernstein (k : ℤ) (n - j) x a b ((n - j : ℕ) : ℤ) := by
  have hfrac_nz : ((b - x) / (b - a)) ^ j ≠ 0 :=
    pow_ne_zero j (div_ne_zero (sub_ne_zero.mpr hxb.symm) (sub_ne_zero.mpr hab.ne'))
  rw [div_eq_iff hfrac_nz]
  have hmul := pow_sub_div_mul_simsekBernstein ha hab (by omega : k ≤ n - j) j x
  rw [Nat.sub_add_cancel (by omega : j ≤ n)] at hmul
  have hmul' := congrArg
    (((n.factorial * (n - j - k).factorial : ℝ) /
      (((n - k).factorial : ℝ) * ((n - j).factorial : ℝ))) * ·)
    hmul
  have hrhs :
      ((n.factorial * (n - j - k).factorial : ℝ) /
          (((n - k).factorial : ℝ) * ((n - j).factorial : ℝ))) *
          (((n - j).factorial * (n - k).factorial : ℝ) /
            ((n.factorial : ℝ) * ((n - j - k).factorial : ℝ)) *
            simsekBernstein (k : ℤ) n x a b (n : ℤ)) =
        simsekBernstein (k : ℤ) n x a b (n : ℤ) := by
    field_simp [factorial_ne_zero_real (n - j), factorial_ne_zero_real n,
      factorial_ne_zero_real (n - k), factorial_ne_zero_real (n - j - k)]
  exact (hrhs.symm.trans hmul'.symm).trans (by ring)

/-- Counterexample showing left division of `simsekPoly` by `((x - a) / (b - a)) ^ j` fails
without vanishing lower coefficients `c k = 0` for `k < j`. -/
theorem exists_simsekPoly_div_ne_of_coeff_ne_zero :
    ∃ (a b : ℝ) (j n : ℕ) (c : ℕ → ℝ) (x : ℝ),
      0 ≤ a ∧ a < b ∧ 1 ≤ j ∧ j ≤ n ∧ x ∈ Set.Icc a b ∧ x ≠ a ∧
        simsekPoly n c x a b (n : ℤ) / ((x - a) / (b - a)) ^ j ≠
          ∑ k ∈ Finset.Icc j n,
            c k * ((n.factorial * (k - j).factorial : ℝ) /
                ((k.factorial : ℝ) * ((n - j).factorial : ℝ))) *
              simsekBernstein ((k - j : ℕ) : ℤ) (n - j) x a b ((n - j : ℕ) : ℤ) := by
  refine ⟨0, 1, 1, 1, (fun k ↦ if k = 0 then 1 else 0), 1 / 2, le_rfl, zero_lt_one, le_rfl,
    le_rfl, ⟨by norm_num, by norm_num⟩, by norm_num, ?_⟩
  rw [simsekPoly_zero_one, Finset.Icc_self, Finset.sum_singleton, Finset.sum_range_succ,
    Finset.sum_range_one]
  simp only [pow_one, ↓reduceIte, one_ne_zero]
  rw [simsekBernstein_zero_one_eq_bernsteinPolynomial]
  simp only [_root_.bernsteinPolynomial, Polynomial.eval_mul, Polynomial.eval_natCast,
    Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X]
  norm_num

/-- Counterexample showing right division of `simsekPoly` by `((b - x) / (b - a)) ^ j` fails
without vanishing upper coefficients `c k = 0` for `n - j < k ≤ n`. -/
theorem exists_simsekPoly_div_right_ne_of_coeff_ne_zero :
    ∃ (a b : ℝ) (j n : ℕ) (c : ℕ → ℝ) (x : ℝ),
      0 ≤ a ∧ a < b ∧ 1 ≤ j ∧ j ≤ n ∧ x ∈ Set.Icc a b ∧ x ≠ b ∧
        simsekPoly n c x a b (n : ℤ) / ((b - x) / (b - a)) ^ j ≠
          ∑ k ∈ Finset.range (n - j + 1),
            c k * ((n.factorial * (n - j - k).factorial : ℝ) /
                (((n - k).factorial : ℝ) * ((n - j).factorial : ℝ))) *
              simsekBernstein (k : ℤ) (n - j) x a b ((n - j : ℕ) : ℤ) := by
  refine ⟨0, 1, 1, 1, (fun k ↦ if k = 1 then 1 else 0), 1 / 2, le_rfl, zero_lt_one, le_rfl,
    le_rfl, ⟨by norm_num, by norm_num⟩, by norm_num, ?_⟩
  rw [simsekPoly_zero_one, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [↓reduceIte, Nat.zero_ne_one, one_mul, pow_one]
  simp only [_root_.bernsteinPolynomial, Polynomial.eval_mul, Polynomial.eval_natCast,
    Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X]
  norm_num

/-- Repaired left division formula for `simsekPoly` by `((x - a) / (b - a)) ^ j` under the
vanishing-coefficient hypothesis `∀ k < j, c k = 0`. -/
theorem simsekPoly_div_pow_sub {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) {j n : ℕ} (hjn : j ≤ n)
    (c : ℕ → ℝ) (hc : ∀ k < j, c k = 0) {x : ℝ} (hxa : x ≠ a) :
    simsekPoly n c x a b (n : ℤ) / ((x - a) / (b - a)) ^ j =
      ∑ k ∈ Finset.Icc j n,
        c k * ((n.factorial * (k - j).factorial : ℝ) /
            ((k.factorial : ℝ) * ((n - j).factorial : ℝ))) *
          simsekBernstein ((k - j : ℕ) : ℤ) (n - j) x a b ((n - j : ℕ) : ℤ) := by
  rw [simsekPoly_def, Finset.sum_div]
  have hsub :
      ∑ k ∈ Finset.range (n + 1),
          c k * simsekBernstein (k : ℤ) n x a b (n : ℤ) / ((x - a) / (b - a)) ^ j =
        ∑ k ∈ Finset.Icc j n,
          c k * simsekBernstein (k : ℤ) n x a b (n : ℤ) / ((x - a) / (b - a)) ^ j := by
    rw [← Finset.sum_range_add_sum_Ico _ (show j ≤ n + 1 from Nat.le_succ_of_le hjn),
      Finset.Ico_add_one_right_eq_Icc]
    have hpre : ∑ k ∈ Finset.range j,
        c k * simsekBernstein (k : ℤ) n x a b (n : ℤ) / ((x - a) / (b - a)) ^ j = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [hc k (Finset.mem_range.mp hk), zero_mul, zero_div]
    rw [hpre, zero_add]
  rw [hsub]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hmem := Finset.mem_Icc.mp hk
  rw [mul_div_assoc, simsekBernstein_div_pow_sub ha hab hmem.1 hmem.2 hxa, mul_assoc]

/-- Repaired right division formula for `simsekPoly` by `((b - x) / (b - a)) ^ j` under the
vanishing-coefficient hypothesis `∀ k, n - j < k → k ≤ n → c k = 0`. -/
theorem simsekPoly_div_pow_sub_right {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) {j n : ℕ} (hjn : j ≤ n)
    (c : ℕ → ℝ) (hc : ∀ k, n - j < k → k ≤ n → c k = 0) {x : ℝ} (hxb : x ≠ b) :
    simsekPoly n c x a b (n : ℤ) / ((b - x) / (b - a)) ^ j =
      ∑ k ∈ Finset.range (n - j + 1),
        c k * ((n.factorial * (n - j - k).factorial : ℝ) /
            (((n - k).factorial : ℝ) * ((n - j).factorial : ℝ))) *
          simsekBernstein (k : ℤ) (n - j) x a b ((n - j : ℕ) : ℤ) := by
  rw [simsekPoly_def, Finset.sum_div]
  have hsub :
      ∑ k ∈ Finset.range (n + 1),
          c k * simsekBernstein (k : ℤ) n x a b (n : ℤ) / ((b - x) / (b - a)) ^ j =
        ∑ k ∈ Finset.range (n - j + 1),
          c k * simsekBernstein (k : ℤ) n x a b (n : ℤ) / ((b - x) / (b - a)) ^ j := by
    symm
    refine Finset.sum_subset (fun k hk ↦ Finset.mem_range.mpr (by
      have hlt := Finset.mem_range.mp hk; omega)) (fun k hk hnot ↦ ?_)
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hgt : n - j < k := by
      rw [Finset.mem_range] at hnot
      omega
    rw [hc k hgt hkn, zero_mul, zero_div]
  rw [hsub]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le : k ≤ n - j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hjnk : j ≤ n - k := by omega
  have hkn : k ≤ n := by omega
  rw [mul_div_assoc, simsekBernstein_div_pow_sub_right ha hab hjnk hkn hxb, mul_assoc]

end MultiplicationAndDivision

section DegreeElevation

/-- Degree elevation formula for the generalized Bernstein basis functions `simsekBernstein`
with $m = n$ and $k \le n$. -/
theorem simsekBernstein_degree_elevation {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) {k n : ℕ}
    (hkn : k ≤ n) (x : ℝ) :
    simsekBernstein (k : ℤ) n x a b (n : ℤ) =
      (((k : ℝ) + 1) / ((n : ℝ) + 1)) *
          simsekBernstein ((k + 1 : ℕ) : ℤ) (n + 1) x a b ((n + 1 : ℕ) : ℤ) +
        (((n : ℝ) + 1 - k) / ((n : ℝ) + 1)) *
          simsekBernstein (k : ℤ) (n + 1) x a b ((n + 1 : ℕ) : ℤ) := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  have hone : (x - a) / (b - a) + (b - x) / (b - a) = 1 := by
    field_simp [hba]
    ring
  calc
    simsekBernstein (k : ℤ) n x a b (n : ℤ)
        = ((x - a) / (b - a) + (b - x) / (b - a)) *
            simsekBernstein (k : ℤ) n x a b (n : ℤ) := by rw [hone, one_mul]
    _ = ((x - a) / (b - a)) * simsekBernstein (k : ℤ) n x a b (n : ℤ) +
          ((b - x) / (b - a)) * simsekBernstein (k : ℤ) n x a b (n : ℤ) := by ring
    _ = _ := by
        rw [div_sub_mul_simsekBernstein ha hab k n x, sub_div_mul_simsekBernstein ha hab hkn x]

/-- Counterexample showing the degree elevation polynomial sum truncated at `k = n` rather than
`k = n + 1` fails at `a = 0, b = 1, n = 1, x = 1, c k = if k = 1 then 1 else 0`. -/
theorem exists_simsekPoly_degree_elevation_sum_range_ne :
    ∃ (a b : ℝ) (n : ℕ) (c : ℕ → ℝ) (x : ℝ),
      0 ≤ a ∧ a < b ∧ 1 ≤ n ∧ x ∈ Set.Icc a b ∧
        simsekPoly n c x a b (n : ℤ) ≠
          ∑ k ∈ Finset.range (n + 1),
            ((if k = 0 then 0 else (k : ℝ) / ((n : ℝ) + 1) * c (k - 1)) +
              (((n + 1 - k : ℕ) : ℝ) / ((n : ℝ) + 1)) * c k) *
              simsekBernstein (k : ℤ) (n + 1) x a b ((n + 1 : ℕ) : ℤ) := by
  refine ⟨0, 1, 1, (fun k ↦ if k = 1 then 1 else 0), 1, le_rfl, zero_lt_one, le_rfl,
    ⟨zero_le_one, le_rfl⟩, ?_⟩
  rw [simsekPoly_zero_one]
  simp only [simsekBernstein_zero_one_eq_bernsteinPolynomial, Finset.sum_range_succ]
  simp [_root_.bernsteinPolynomial.eval_at_1]

/-- Repaired degree elevation identity for `simsekPoly`, expressing `simsekPoly n c x a b n`
as a degree-`(n + 1)` Bernstein combination over `Finset.range (n + 2)`. -/
theorem simsekPoly_degree_elevation {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (n : ℕ)
    (c : ℕ → ℝ) (x : ℝ) :
    simsekPoly n c x a b (n : ℤ) =
      ∑ k ∈ Finset.range (n + 2),
        ((if k = 0 then 0 else (k : ℝ) / ((n : ℝ) + 1) * c (k - 1)) +
          (if k ≤ n then (((n + 1 - k : ℕ) : ℝ) / ((n : ℝ) + 1)) * c k else 0)) *
          simsekBernstein (k : ℤ) (n + 1) x a b ((n + 1 : ℕ) : ℤ) := by
  let termL : ℕ → ℝ := fun k ↦
    (if k = 0 then 0 else (k : ℝ) / ((n : ℝ) + 1) * c (k - 1)) *
      simsekBernstein (k : ℤ) (n + 1) x a b ((n + 1 : ℕ) : ℤ)
  let termR : ℕ → ℝ := fun k ↦
    (if k ≤ n then (((n + 1 - k : ℕ) : ℝ) / ((n : ℝ) + 1)) * c k else 0) *
      simsekBernstein (k : ℤ) (n + 1) x a b ((n + 1 : ℕ) : ℤ)
  have hsplit :
      (∑ k ∈ Finset.range (n + 2),
          ((if k = 0 then 0 else (k : ℝ) / ((n : ℝ) + 1) * c (k - 1)) +
            (if k ≤ n then (((n + 1 - k : ℕ) : ℝ) / ((n : ℝ) + 1)) * c k else 0)) *
            simsekBernstein (k : ℤ) (n + 1) x a b ((n + 1 : ℕ) : ℤ)) =
        (∑ k ∈ Finset.range (n + 2), termL k) + (∑ k ∈ Finset.range (n + 2), termR k) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp [termL, termR]
    ring
  have hsumL :
      ∑ k ∈ Finset.range (n + 2), termL k =
        ∑ k ∈ Finset.range (n + 1),
          c k * (((k : ℝ) + 1) / ((n : ℝ) + 1) *
            simsekBernstein ((k + 1 : ℕ) : ℤ) (n + 1) x a b ((n + 1 : ℕ) : ℤ)) := by
    rw [Finset.sum_range_succ', show termL 0 = 0 by simp [termL], add_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [termL, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    ring
  have hsumR :
      ∑ k ∈ Finset.range (n + 2), termR k =
        ∑ k ∈ Finset.range (n + 1),
          c k * (((n : ℝ) + 1 - k) / ((n : ℝ) + 1) *
            simsekBernstein (k : ℤ) (n + 1) x a b ((n + 1 : ℕ) : ℤ)) := by
    rw [Finset.sum_range_succ, show termR (n + 1) = 0 by simp [termR], add_zero]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simp only [termR, hkn, ↓reduceIte]
    rw [Nat.cast_sub (by omega : k ≤ n + 1), Nat.cast_add, Nat.cast_one]
    ring
  rw [hsplit, hsumL, hsumR, ← Finset.sum_add_distrib, simsekPoly_def]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [simsekBernstein_degree_elevation ha hab hkn x]
  ring

end DegreeElevation

end Papers.«arxiv_1012_5538»
