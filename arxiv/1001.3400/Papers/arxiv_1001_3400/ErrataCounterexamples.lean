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

public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.RingTheory.PowerSeries.Exp
public import Papers.arxiv_1001_3400.Applications
public import Papers.arxiv_1001_3400.Basic
public import Papers.arxiv_1001_3400.Identities
public import Papers.arxiv_1001_3400.Interpolation

/-!
# Counterexamples to Compiled Source Discrepancies in `arXiv:1001.3400v1`

This module formalizes concrete counterexamples on canonical carriers — satisfying all standing
and local hypotheses of Yilmaz Simsek and Mehmet Acikgoz (`arXiv:1001.3400v1`) — for each
discrepancy documented in `README.md#formalization-notes`.

## Main declarations

- `Papers.arxiv_1001_3400.erratum_binomial_mean_nt_counterexample`:
  disproof of the printed $E\{y_n(x)\} = nt$ in Section 2 (line 222) at $n = 1, x = 1/2, t = 0$
- `Papers.arxiv_1001_3400.erratum_higherOrderBernoulli_var_counterexample`:
  disproof of the mixed variable $e^{tx}$ vs. $\mathcal{B}_n^{(v)}(z)$ in Section 2, Eq. (2.4)
  (line 237) at $v = 1, z = 1, x = 0$
- `Papers.arxiv_1001_3400.erratum_bernoulli_missing_zero_counterexample`:
  disproof of the omitted $n = 0$ term in Section 2 (line 249) at $x = 0$
- `Papers.arxiv_1001_3400.erratum_thm1_inner_choose_counterexample`:
  disproof of the printed inner binomial $\binom{n-k}{k}$ in Section 3, Theorem 1, Eq. (3.3)
  (line 361) at $n = 3, k = 2, q = 1/2, x = 1/2$
- `Papers.arxiv_1001_3400.erratum_qBracket_neg_counterexample`:
  disproof of the printed $[-u]_q = -q^u [u]_q$ in Section 3 (line 404) at $q = 1/2, u = 1$
- `Papers.arxiv_1001_3400.erratum_cor1_missing_choose_counterexample`:
  disproof of the missing $\binom{n}{j}$ in Section 3, Corollary 1 (line 416) and
  Remark 1 (line 428) at $n = 2, k = 1, q = 1/2, x = 1/2$
- `Papers.arxiv_1001_3400.erratum_thm3_hermite_counterexample`,
  `Papers.arxiv_1001_3400.erratum_thm3_hermite_classical_counterexample`,
  `Papers.arxiv_1001_3400.thm3_hermite_disproof`,
  `Papers.arxiv_1001_3400.thm3_standing_hypotheses_nonempty`:
  concrete counterexamples ($q = 1/2$ and $q = 1$), universal disproof under all standing and
  local hypotheses, and joint-satisfiability non-vacuity witness for Section 4, Theorem 3
  (lines 552–558)
- `Papers.arxiv_1001_3400.erratum_interp_neg_nat_prefactor_counterexample`:
  disproof of the printed prefactor $(1-q)^{-n}$ in Section 5 (line 640) at
  $n = 1, k = 1, q = 1/2, x = 1/2$
- `Papers.arxiv_1001_3400.erratum_remark3_missing_choose_counterexample`:
  disproof of the intermediate step $S(-n, k; x) = \frac{(-1)^k n!}{(n+k)!} x^k (1-x)^n$ in
  Section 5, Remark 3 (line 661) at $n = 1, k = 1, x = 1/2$

## Source correspondence

- `main.tex` (`arXiv:1001.3400v1`), lines 222, 237, 249, 361, 404, 416, 428, 552–558, 640, and
  661; companion notes in `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_1001_3400

open Finset

/-- Erratum (Section 2, unnumbered display, line 222): at $n = 1, x = 1/2, t = 0$ (satisfying
$n > 0$ and $0 < x < 1$), $E\{y_1(1/2)\} = 1 \cdot (1/2) = 1/2 \ne 0 = 1 \cdot t$, disproving the
printed $E\{y_n(x)\} = nt$. -/
theorem erratum_binomial_mean_nt_counterexample :
    let n : ℕ := 1
    let x : ℝ := 1 / 2
    let t : ℝ := 0
    (0 < n ∧ 0 < x ∧ x < 1) ∧
    ∃ (hx : x ∈ Set.Icc (0 : ℝ) 1),
      ∑ j : Fin (n + 1), (j : ℝ) * ((ProbabilityTheory.binomial n ⟨x, hx⟩).toPMF j).toReal ≠
        (n : ℝ) * t := by
  refine ⟨by norm_num, ⟨by norm_num, by norm_num⟩, ?_⟩
  rw [binomial_expectation 1 ⟨1 / 2, ⟨by norm_num, by norm_num⟩⟩]
  norm_num

/-- Erratum (Section 2, Eq. (2.4), line 237): at $v = 1, z = 1, x = 0$, the coefficient of
$t^1$ in $e^{tx} (t / (e^t - 1))^v$ is $B_1 = -1/2$, whereas $\mathcal{B}_1^{(1)}(1) / 1! = 1/2$,
disproving the mixed variables $e^{tx}$ and $\mathcal{B}_n^{(v)}(z)$. -/
theorem erratum_higherOrderBernoulli_var_counterexample :
    let v : ℕ := 1
    let z : ℝ := 1
    let x : ℝ := 0
    PowerSeries.coeff 1
        (PowerSeries.rescale x (PowerSeries.exp ℝ) * bernoulliPowerSeries ℝ ^ v) ≠
      higherOrderBernoulliFun v 1 z / ((1 : ℕ).factorial : ℝ) := by
  dsimp only
  rw [PowerSeries.rescale_zero_apply, PowerSeries.constantCoeff_exp, map_one, one_mul, pow_one,
    bernoulliPowerSeries, PowerSeries.coeff_mk, higherOrderBernoulliFun_def,
    Polynomial.higherOrderBernoulli_one_right]
  simp [bernoulli_one]
  norm_num

/-- Erratum (Section 2, unnumbered display, line 249): at $x = 0$, the generating series
$\frac{t e^{tx}}{e^t - 1} = \sum_{n=0}^{\infty} B_n(x) \frac{t^n}{n!}$ has constant term
$B_0(0) = 1 \ne 0$, disproving the printed lower summation limit $n = 1$. -/
theorem erratum_bernoulli_missing_zero_counterexample :
    let x : ℝ := 0
    PowerSeries.coeff 0
        (bernoulliPowerSeries ℝ * PowerSeries.rescale x (PowerSeries.exp ℝ)) ≠ 0 := by
  dsimp only
  rw [PowerSeries.rescale_zero_apply, PowerSeries.constantCoeff_exp, map_one, mul_one,
    bernoulliPowerSeries, PowerSeries.coeff_mk]
  simp [bernoulli_zero]

private lemma qBracket_half_half_pos : 0 < Real.qBracket (1 / 2 : ℝ) (1 / 2 : ℝ) := by
  rw [Real.qBracket_def, ite_eq_right (by norm_num : (1 / 2 : ℝ) ≠ 1)]
  have hlt : ((1 / 2 : ℝ) ^ (1 / 2 : ℝ)) < 1 :=
    Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
  exact div_pos (sub_pos.mpr hlt) (by norm_num)

private lemma half_lt_qBracket_half_half :
    (1 / 2 : ℝ) < Real.qBracket (1 / 2 : ℝ) (1 / 2 : ℝ) := by
  rw [Real.qBracket_def, ite_eq_right (by norm_num : (1 / 2 : ℝ) ≠ 1)]
  have hpow : (1 / 2 : ℝ) ^ (1 / 2 : ℝ) < 3 / 4 := by
    have hsq : ((1 / 2 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 < (3 / 4 : ℝ) ^ 2 := by
      rw [← Real.rpow_natCast ((1 / 2 : ℝ) ^ (1 / 2 : ℝ)) 2,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      norm_num
    have hnonneg : 0 ≤ (1 / 2 : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (by norm_num) _
    nlinarith
  have hdiv :
      (1 - (1 / 2 : ℝ) ^ (1 / 2 : ℝ)) / (1 - 1 / 2) = 2 * (1 - (1 / 2 : ℝ) ^ (1 / 2 : ℝ)) := by
    ring
  rw [hdiv]
  linarith

/-- Erratum 1 (Section 3, Theorem 1, Eq. (3.3), line 361): at $n = 3, k = 2, q = 1/2,
x = 1/2$ (satisfying $n > 0$, $k \le n$, $0 < q < 1$, $0 < x < 1$), the printed inner binomial
$\binom{n-k}{k} = \binom{1}{2} = 0$ forces the printed right-hand side to vanish, whereas
$Y_3(2; 1/2; 1/2) > 0$. -/
theorem erratum_thm1_inner_choose_counterexample :
    let n : ℕ := 3
    let k : ℕ := 2
    let q : ℝ := 1 / 2
    let x : ℝ := 1 / 2
    (0 < n ∧ k ≤ n ∧ 0 < q ∧ q < 1 ∧ 0 < x ∧ x < 1) ∧
    qBernsteinType n k q x ≠
      (n.choose k : ℝ) * ((-1 : ℝ) ^ k * (k.factorial : ℝ) / (1 - q) ^ (n - k)) *
        ((∑' m : ℕ, (Nat.stirlingSecond m k : ℝ) * (x * Real.log q) ^ m / (m.factorial : ℝ)) *
         (∑' l : ℕ, (((k + l - 1).choose l : ℝ) * q ^ l)) *
         (∑ j ∈ Finset.range (n - k + 1),
           ((n - k).choose k : ℝ) * (-1 : ℝ) ^ j * q ^ ((j : ℝ) * (1 - x)))) := by
  refine ⟨by norm_num, ?_⟩
  have hzero : (∑ j ∈ Finset.range (3 - 2 + 1),
      (((3 - 2).choose 2 : ℕ) : ℝ) * (-1 : ℝ) ^ j *
        (1 / 2 : ℝ) ^ ((j : ℝ) * (1 - (1 / 2 : ℝ)))) = 0 := by
    simp
  rw [hzero, mul_zero, mul_zero]
  have hpos : 0 < qBernsteinType 3 2 (1 / 2 : ℝ) (1 / 2 : ℝ) := by
    rw [qBernsteinType_def]
    have h1sub : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [h1sub]
    have hq := qBracket_half_half_pos
    have hch : ((3 : ℕ).choose 2 : ℝ) = 3 := by norm_num
    rw [hch]
    positivity
  exact hpos.ne'

/-- Erratum 2 (Section 3, unnumbered display, line 404): at $q = 1/2 \in (0, 1)$ and $u = 1$,
$[-1]_{1/2} = -2 \ne -1/2 = -(1/2)^1 [1]_{1/2}$, disproving $[-u]_q = -q^u [u]_q$. -/
theorem erratum_qBracket_neg_counterexample :
    let q : ℝ := 1 / 2
    let u : ℝ := 1
    (0 < q ∧ q < 1) ∧
    Real.qBracket q (-u) ≠ -(q ^ u) * Real.qBracket q u := by
  refine ⟨by norm_num, ?_⟩
  rw [Real.qBracket_def, ite_eq_right (by norm_num : (1 / 2 : ℝ) ≠ 1), Real.qBracket_one]
  norm_num

/-- Erratum 3 (Section 3, Corollary 1, line 416, and Remark 1, line 428): at
$n = 2, k = 1, q = 1/2, x = 1/2$ (satisfying $n > 0$, $k \le n$, $0 < q < 1$, $0 < x < 1$),
omitting $\binom{n}{j}$ produces a strictly larger right-hand side than $Y_3(1; 1/2; 1/2)$. -/
theorem erratum_cor1_missing_choose_counterexample :
    let n : ℕ := 2
    let k : ℕ := 1
    let q : ℝ := 1 / 2
    let x : ℝ := 1 / 2
    (0 < n ∧ k ≤ n ∧ 0 < q ∧ q < 1 ∧ 0 < x ∧ x < 1) ∧
    qBernsteinType (n + k) k q x ≠
      ((n + k).choose k : ℝ) *
        ∑ j ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ j * q ^ ((j : ℝ) * (1 - x)) * (Real.qBracket q x) ^ (j + k) := by
  refine ⟨by norm_num, ?_⟩
  rw [qBernsteinType_add_eq_sum (by norm_num : (0 : ℝ) < 1 / 2)]
  intro heq
  have hch : (((2 + 1).choose 1 : ℕ) : ℝ) = 3 := by norm_num
  rw [hch] at heq
  have hcancel :
      (∑ j ∈ Finset.range 3,
        ((2 : ℕ).choose j : ℝ) * (-1 : ℝ) ^ j * (1 / 2 : ℝ) ^ ((j : ℝ) * (1 - (1 / 2 : ℝ))) *
          (Real.qBracket (1 / 2 : ℝ) (1 / 2 : ℝ)) ^ (j + 1)) =
      (∑ j ∈ Finset.range 3,
        (-1 : ℝ) ^ j * (1 / 2 : ℝ) ^ ((j : ℝ) * (1 - (1 / 2 : ℝ))) *
          (Real.qBracket (1 / 2 : ℝ) (1 / 2 : ℝ)) ^ (j + 1)) := by
    linarith
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hcancel
  norm_num at hcancel
  exact qBracket_half_half_pos.ne' hcancel

/-- Erratum 4a (Section 4, Theorem 3, lines 552–558): at $n = 1, k = 1, q = 1/2, y = 1/2$
(satisfying $n > 0$, $k \le n$, $0 < q < 1$, $0 < y < 1$), $H_1(1 - 1/2) = 1$, whereas the
printed infinite series evaluates to $2 [1/2]_{1/2} \exp(2 [1/2]_{1/2}) > 1$. -/
theorem erratum_thm3_hermite_counterexample :
    let n : ℕ := 1
    let k : ℕ := 1
    let q : ℝ := 1 / 2
    let y : ℝ := 1 / 2
    (0 < n ∧ k ≤ n ∧ 0 < q ∧ q < 1 ∧ 0 < y ∧ y < 1) ∧
    Polynomial.aeval (1 - y) (physicistsHermite n) ≠
      ((k.factorial : ℝ) / y ^ k) *
        ∑' m : ℕ, qBernsteinType (m + k) k q y * 2 ^ m / ((m + k).factorial : ℝ) := by
  refine ⟨by norm_num, ?_⟩
  have hlhs : Polynomial.aeval (1 - (1 / 2 : ℝ)) (physicistsHermite 1) = 1 := by
    rw [physicistsHermite_one]
    simp only [map_mul, map_ofNat, Polynomial.aeval_X]
    norm_num
  have hqpos : 0 < Real.qBracket (1 / 2 : ℝ) (1 / 2 : ℝ) := qBracket_half_half_pos
  have hsum := (hasSum_qBernsteinType_two_pow_at_one 1 hqpos.ne').tsum_eq
  rw [tsum_mul_left] at hsum
  have htsum : (∑' m : ℕ, qBernsteinType (m + 1) 1 (1 / 2 : ℝ) (1 / 2 : ℝ) * 2 ^ m /
        (((m + 1).factorial : ℕ) : ℝ)) =
      Real.qBracket (1 / 2 : ℝ) (1 / 2 : ℝ) *
        Real.exp (2 * Real.qBracket (1 / 2 : ℝ) (1 / 2 : ℝ)) := by
    have h1sub : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [h1sub, Nat.factorial_one, Nat.cast_one, pow_one, one_div] at hsum
    calc
      (∑' m : ℕ, qBernsteinType (m + 1) 1 (1 / 2 : ℝ) (1 / 2 : ℝ) * 2 ^ m /
          (((m + 1).factorial : ℕ) : ℝ))
        = Real.qBracket (1 / 2 : ℝ) (1 / 2 : ℝ) *
            ((Real.qBracket (1 / 2 : ℝ) (1 / 2 : ℝ))⁻¹ *
              ∑' m : ℕ, qBernsteinType (m + 1) 1 (1 / 2 : ℝ) (1 / 2 : ℝ) * 2 ^ m /
                (((m + 1).factorial : ℕ) : ℝ)) := by
          rw [mul_inv_cancel_left₀ hqpos.ne']
      _ = Real.qBracket (1 / 2 : ℝ) (1 / 2 : ℝ) *
            Real.exp (2 * Real.qBracket (1 / 2 : ℝ) (1 / 2 : ℝ)) := by rw [hsum]
  rw [hlhs, htsum]
  have hgt : 1 < (((1 : ℕ).factorial : ℝ) / (1 / 2 : ℝ) ^ 1) *
      (Real.qBracket (1 / 2 : ℝ) (1 / 2 : ℝ) *
        Real.exp (2 * Real.qBracket (1 / 2 : ℝ) (1 / 2 : ℝ))) := by
    have ha : (1 / 2 : ℝ) < Real.qBracket (1 / 2 : ℝ) (1 / 2 : ℝ) := half_lt_qBracket_half_half
    have hexp : 1 < Real.exp (2 * Real.qBracket (1 / 2 : ℝ) (1 / 2 : ℝ)) :=
      Real.one_lt_exp_iff.mpr (by linarith)
    have hpref : (((1 : ℕ).factorial : ℝ) / (1 / 2 : ℝ) ^ 1) = 2 := by norm_num
    rw [hpref]
    nlinarith
  exact hgt.ne

/-- Erratum 4b (Section 4, Theorem 3, classical $q = 1$ specialization): even at $q = 1$ with
$n = 1, k = 1, y = 1/2$, $H_1(1/2) = 1 \ne e$. -/
theorem erratum_thm3_hermite_classical_counterexample :
    let n : ℕ := 1
    let k : ℕ := 1
    let y : ℝ := 1 / 2
    (0 < n ∧ k ≤ n ∧ 0 < y ∧ y < 1) ∧
    Polynomial.aeval (1 - y) (physicistsHermite n) ≠
      ((k.factorial : ℝ) / y ^ k) *
        ∑' m : ℕ, qBernsteinType (m + k) k 1 y * 2 ^ m / ((m + k).factorial : ℝ) := by
  refine ⟨by norm_num, ?_⟩
  have hlhs : Polynomial.aeval (1 - (1 / 2 : ℝ)) (physicistsHermite 1) = 1 := by
    rw [physicistsHermite_one]
    simp only [map_mul, map_ofNat, Polynomial.aeval_X]
    norm_num
  have hsum := (hasSum_qBernsteinType_two_pow_at_one 1 (q := 1) (y := (1 / 2 : ℝ))
    (by simp)).tsum_eq
  rw [tsum_mul_left] at hsum
  simp only [Real.qBracket_one_left] at hsum
  rw [hlhs, hsum]
  have hgt : 1 < Real.exp (2 * (1 - (1 / 2 : ℝ))) := Real.one_lt_exp_iff.mpr (by norm_num)
  exact hgt.ne

/-- Universal disproof of the printed Section 4, Theorem 3 (lines 552–558) under all standing and
local hypotheses ($n > 0$, $k \le n$, $0 < q < 1$, $|q| < 1$, $y \in [0, 1]$, $0 < y < 1$). -/
theorem thm3_hermite_disproof :
    ¬ ∀ (n k : ℕ) (q y : ℝ),
      0 < n → k ≤ n → 0 < q → q < 1 → |q| < 1 → y ∈ Set.Icc (0 : ℝ) 1 → 0 < y → y < 1 →
        Polynomial.aeval (1 - y) (physicistsHermite n) =
          ((k.factorial : ℝ) / y ^ k) *
            ∑' m : ℕ, qBernsteinType (m + k) k q y * 2 ^ m / ((m + k).factorial : ℝ) := by
  intro h
  obtain ⟨_, hne⟩ := erratum_thm3_hermite_counterexample
  exact hne (h 1 1 (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num))

/-- Joint-satisfiability non-vacuity witness for the standing and local hypotheses of
`thm3_hermite_disproof`. -/
theorem thm3_standing_hypotheses_nonempty :
    ∃ (n k : ℕ) (q y : ℝ),
      0 < n ∧ k ≤ n ∧ 0 < q ∧ q < 1 ∧ |q| < 1 ∧ y ∈ Set.Icc (0 : ℝ) 1 ∧ 0 < y ∧ y < 1 :=
  ⟨1, 1, 1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩

/-- Erratum 5 (Section 5, unnumbered display, line 640): at $n = 1, k = 1, q = 1/2, x = 1/2$
(satisfying $n > 0$, $k \le n$, $0 < q < 1$, $0 < x < 1$), replacing $(1-q)^{-(n+k)}$ by
$(1-q)^{-n}$ scales the series by $1 - q = 1/2 \ne 1$ while $S_{1/2}(-1, 1; 1/2) \ne 0$. -/
theorem erratum_interp_neg_nat_prefactor_counterexample :
    let n : ℕ := 1
    let k : ℕ := 1
    let q : ℝ := 1 / 2
    let x : ℝ := 1 / 2
    (0 < n ∧ k ≤ n ∧ 0 < q ∧ q < 1 ∧ 0 < x ∧ x < 1) ∧
    qBernsteinInterp q (-(n : ℂ)) k x ≠
      (((1 - q : ℝ) : ℂ) ^ n)⁻¹ *
        (∑' m : ℕ, (Nat.stirlingSecond m k : ℂ) * ((x * Real.log q : ℝ) : ℂ) ^ m /
          (m.factorial : ℂ)) *
        (∑' l : ℕ, Ring.choose (-(n : ℂ) + (l : ℂ) - 1) l *
          ((q ^ ((l : ℝ) * (1 - x)) : ℝ) : ℂ)) := by
  refine ⟨by norm_num, ?_⟩
  have htrue := qBernsteinInterp_neg_nat_eq_tsum (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (1 / 2 : ℝ) < 1) 1 1
  intro heq
  set S_m : ℂ := ∑' m : ℕ, (Nat.stirlingSecond m 1 : ℂ) *
      (((1 / 2 : ℝ) * Real.log (1 / 2 : ℝ) : ℝ) : ℂ) ^ m / (m.factorial : ℂ)
  set S_l : ℂ := ∑' l : ℕ, Ring.choose (-(1 : ℂ) + (l : ℂ) - 1) l *
      (((1 / 2 : ℝ) ^ ((l : ℝ) * (1 - (1 / 2 : ℝ))) : ℝ) : ℂ)
  have htrue' : qBernsteinInterp (1 / 2 : ℝ) (-(1 : ℂ)) 1 (1 / 2 : ℝ) =
      ((((1 - (1 / 2 : ℝ) : ℝ) : ℂ) ^ (1 + 1))⁻¹ * S_m * S_l) := by
    simpa [S_m, S_l] using htrue
  have hrel : (((1 - (1 / 2 : ℝ) : ℝ) : ℂ) ^ 1)⁻¹ * S_m * S_l =
      ((1 - (1 / 2 : ℝ) : ℝ) : ℂ) *
        ((((1 - (1 / 2 : ℝ) : ℝ) : ℂ) ^ (1 + 1))⁻¹ * S_m * S_l) := by
    norm_num
    ring
  have hscaled : qBernsteinInterp (1 / 2 : ℝ) (-(1 : ℂ)) 1 (1 / 2 : ℝ) =
      ((1 - (1 / 2 : ℝ) : ℝ) : ℂ) * qBernsteinInterp (1 / 2 : ℝ) (-(1 : ℂ)) 1 (1 / 2 : ℝ) := by
    calc
      qBernsteinInterp (1 / 2 : ℝ) (-(1 : ℂ)) 1 (1 / 2 : ℝ)
        = (((1 - (1 / 2 : ℝ) : ℝ) : ℂ) ^ 1)⁻¹ * S_m * S_l := by simpa [S_m, S_l] using heq
      _ = ((1 - (1 / 2 : ℝ) : ℝ) : ℂ) *
            ((((1 - (1 / 2 : ℝ) : ℝ) : ℂ) ^ (1 + 1))⁻¹ * S_m * S_l) := hrel
      _ = ((1 - (1 / 2 : ℝ) : ℝ) : ℂ) *
            qBernsteinInterp (1 / 2 : ℝ) (-(1 : ℂ)) 1 (1 / 2 : ℝ) := by
          rw [← htrue']
  have hne0 : qBernsteinInterp (1 / 2 : ℝ) (-(1 : ℂ)) 1 (1 / 2 : ℝ) ≠ 0 := by
    rw [qBernsteinInterp_def, neg_neg, Complex.cpow_one,
      show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
    have hq : Real.qBracket (1 / 2 : ℝ) (1 / 2 : ℝ) ≠ 0 := qBracket_half_half_pos.ne'
    simp only [Nat.factorial_one, Nat.cast_one, pow_one, div_one, ne_eq, mul_eq_zero,
      neg_eq_zero, one_ne_zero, false_or, Complex.ofReal_eq_zero, or_self]
    exact hq
  have hhalf_eq_one : ((1 - (1 / 2 : ℝ) : ℝ) : ℂ) = 1 :=
    mul_right_cancel₀ hne0 (by rw [one_mul]; exact hscaled.symm)
  norm_num at hhalf_eq_one

/-- Erratum 6 (Section 5, Remark 3, line 661): at $n = 1, k = 1, x = 1/2$ (satisfying $n > 0$,
$k \le n$, $0 < x < 1$), $S(-1, 1; 1/2) = -1/4$, whereas the intermediate printed expression
$\frac{(-1)^1 1!}{2!} (1/2)^1 (1 - 1/2)^1 = -1/8$ omits $\binom{n+k}{k} = 2$. -/
theorem erratum_remark3_missing_choose_counterexample :
    let n : ℕ := 1
    let k : ℕ := 1
    let x : ℝ := 1 / 2
    (0 < n ∧ k ≤ n ∧ 0 < x ∧ x < 1) ∧
    classicalBernsteinInterp (-(n : ℂ)) k x ≠
      ((-1 : ℂ) ^ k * (n.factorial : ℂ) / ((n + k).factorial : ℂ)) *
        (x : ℂ) ^ k * ((1 - x : ℝ) : ℂ) ^ n := by
  refine ⟨by norm_num, ?_⟩
  rw [classicalBernsteinInterp_def]
  simp only [Nat.cast_one, neg_neg, Complex.cpow_one, Nat.factorial_one, pow_one, div_one]
  norm_num

end Papers.arxiv_1001_3400
