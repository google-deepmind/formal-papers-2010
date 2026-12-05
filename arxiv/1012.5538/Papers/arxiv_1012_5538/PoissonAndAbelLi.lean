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

public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Papers.arxiv_1012_5538.Defs

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Probability.Distributions.Poisson.PoissonLimitThm

/-!
# Binomial Distribution, Poisson Limit, and Abel–Li Pointwise Orthogonality

Formalization of Section 3 of Yilmaz Simsek, *Generating functions for the Bernstein polynomials:
A unified approach to deriving identities for the Bernstein basis functions* (`arXiv:1012.5538v1`),
covering the probabilistic interpretation via the binomial distribution, mean and variance, the
Poisson limit, Abel–Li pointwise orthogonality for polynomial and analytic generating systems, and
sharp pointwise orthogonality identities for generalized Bernstein and Szasz–Mirakjan basis
functions together with counterexamples and repairs for the source examples.

## Main declarations

- `Papers.arxiv_1012_5538.simsekBernstein_eq_binomial_real_singleton`,
  `Papers.arxiv_1012_5538.sum_simsekBernstein_eq_one`,
  `Papers.arxiv_1012_5538.sum_mul_simsekBernstein`,
  `Papers.arxiv_1012_5538.variance_simsekBernstein`,
  `Papers.arxiv_1012_5538.tendsto_simsekBernstein_poisson`,
  `Papers.arxiv_1012_5538.tendsto_simsekBernstein_poissonMeasure`: binomial probability mass
  function bridge, partition of unity, first moment, variance, and Poisson limit theorem.
- `Papers.arxiv_1012_5538.abelLi_orthogonality_of_finite`,
  `Papers.arxiv_1012_5538.abelLi_orthogonality_of_analytic`: finite-support and analytic Abel–Li
  pointwise orthogonality theorems.
- `Papers.arxiv_1012_5538.exists_example1_simsekWeight_ne`,
  `Papers.arxiv_1012_5538.exists_example1_genFun_ne`,
  `Papers.arxiv_1012_5538.abelLiWeightBernstein`,
  `Papers.arxiv_1012_5538.abelLiWeightBernstein_def`,
  `Papers.arxiv_1012_5538.simsekBernstein_generating_abelLi_eq`,
  `Papers.arxiv_1012_5538.abelLi_pointwise_orthogonality_simsekBernstein`,
  `Papers.arxiv_1012_5538.abelLi_pointwise_orthogonality_simsekBernstein_of_le`: counterexamples to
  the weight and generating identity stated in the first source example, and the sharp
  Jetter–Stöckler / Abel–Li pointwise orthogonality theorem for `simsekBernstein`.
- `Papers.arxiv_1012_5538.szaszMirakjanBasis`, `Papers.arxiv_1012_5538.szaszMirakjanBasis_def`,
  `Papers.arxiv_1012_5538.szaszMirakjanGenFun`, `Papers.arxiv_1012_5538.szaszMirakjanGenFun_def`,
  `Papers.arxiv_1012_5538.hasSum_szaszMirakjanGenFun`,
  `Papers.arxiv_1012_5538.exists_example2_unscaledWeight_ne`,
  `Papers.arxiv_1012_5538.abelLiWeightSzasz`, `Papers.arxiv_1012_5538.abelLiWeightSzasz_def`,
  `Papers.arxiv_1012_5538.szaszMirakjanGenFun_abelLi_eq`,
  `Papers.arxiv_1012_5538.abelLi_pointwise_orthogonality_szaszMirakjan`,
  `Papers.arxiv_1012_5538.abelLi_pointwise_orthogonality_szaszMirakjan_zero_one`: generalized
  Szasz–Mirakjan basis functions, generating function, counterexample to the unscaled weight in the
  second source example, and sharp pointwise orthogonality for all `a ≠ b` and on `[0, 1]`.

## Source correspondence

From `arXiv:1012.5538v1`, Section 3:
- Eq. (3.1), Remark 18, unnumbered partition of unity, mean, and variance:
  `simsekBernstein_eq_binomial_real_singleton`, `sum_simsekBernstein_eq_one`,
  `sum_mul_simsekBernstein`, `variance_simsekBernstein`.
- Eq. (3.2): `tendsto_simsekBernstein_poisson`, `tendsto_simsekBernstein_poissonMeasure`.
- Proposition 1: `abelLi_orthogonality_of_finite`, `abelLi_orthogonality_of_analytic`.
- Example 1 (Bernstein pointwise orthogonality): `exists_example1_simsekWeight_ne`,
  `exists_example1_genFun_ne`, `abelLiWeightBernstein`, `simsekBernstein_generating_abelLi_eq`,
  `abelLi_pointwise_orthogonality_simsekBernstein`,
  `abelLi_pointwise_orthogonality_simsekBernstein_of_le`.
- Example 2 and Remark 19 (generalized Szasz–Mirakjan basis functions): `szaszMirakjanBasis`,
  `szaszMirakjanGenFun`, `hasSum_szaszMirakjanGenFun`, `exists_example2_unscaledWeight_ne`,
  `abelLiWeightSzasz`, `szaszMirakjanGenFun_abelLi_eq`,
  `abelLi_pointwise_orthogonality_szaszMirakjan`,
  `abelLi_pointwise_orthogonality_szaszMirakjan_zero_one`.

## Formalization notes

- Section 3, Example 1 (`arXiv:1012.5538v1`): writes exponents `k` instead of `i` in `f_i`, uses
  the exponential degree generating function `f_{\mathbb{Y}, k}(x, t; a, b, n)` in place of the
  polynomial generating function `((b - x)/(b - a) + t (x - a)/(b - a))^n`, and states the weight
  `w_r = \mathbb{Y}_r^n(x; a, b, n)` in place of
  `((n - r)! / (n! r!)) (x - a)^r (b - x)^r`. Witnessed by `exists_example1_simsekWeight_ne` and
  `exists_example1_genFun_ne`, and repaired in `abelLiWeightBernstein`,
  `simsekBernstein_generating_abelLi_eq`, and `abelLi_pointwise_orthogonality_simsekBernstein`.
- Section 3, Example 2 (`arXiv:1012.5538v1`): omits the `(b - a)^(2k)` scaling factor in the
  weight `w_k`, writing `((x - a)/(b - a))^k / (n^k k!)` instead of
  `(x - a)^k (b - a)^k / (n^k k!)`, and writes `f_i ... f_i` in place of `f_i ... f_j` in the
  orthogonality display. Witnessed by `exists_example2_unscaledWeight_ne` for `a = 0, b = 2`, and
  repaired in `abelLiWeightSzasz`, `szaszMirakjanGenFun_abelLi_eq`, and
  `abelLi_pointwise_orthogonality_szaszMirakjan`.
-/

@[expose] public section

namespace Papers.«arxiv_1012_5538»

open Filter MeasureTheory ProbabilityTheory
open scoped Topology unitInterval NNReal

section BinomialAndPoisson

/-- On $[a, b]$ with $0 \le a < b$, the degree-$n$ generalized Bernstein basis function with $m = n$
equals the singleton probability mass of the binomial distribution with success probability
$(x - a) / (b - a)$. -/
theorem simsekBernstein_eq_binomial_real_singleton {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    {x : ℝ} (hx : x ∈ Set.Icc a b) (n k : ℕ) :
    simsekBernstein (k : ℤ) n x a b (n : ℤ) =
      (ProbabilityTheory.binomial n
        ⟨(x - a) / (b - a), div_nonneg (sub_nonneg.mpr hx.1) (sub_pos.mpr hab).le,
          (div_le_one (sub_pos.mpr hab)).mpr (sub_le_sub_right hx.2 a)⟩).real {k} := by
  rw [simsekBernstein_eq_intervalBernstein ha hab n k x, Polynomial.intervalBernstein_apply hab,
    ProbabilityTheory.binomial_real_singleton]
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  by_cases hkn : k ≤ n
  · have h1 : 1 - (x - a) / (b - a) = (b - x) / (b - a) := by field_simp [hba]; ring
    have hpow : (b - a) ^ k * (b - a) ^ (n - k) = (b - a) ^ n := by
      rw [← pow_add, Nat.add_sub_of_le hkn]
    simp only [h1, div_pow]; field_simp [hba]; rw [← hpow]; ring
  · simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hkn)]

/-- Partition-of-unity identity $\sum_{k=0}^n \mathbb{Y}_k^n(x; a, b, n) = 1$ for $0 \le a < b$.
-/
theorem sum_simsekBernstein_eq_one {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (n : ℕ) (x : ℝ) :
    ∑ k ∈ Finset.range (n + 1), simsekBernstein (k : ℤ) n x a b (n : ℤ) = 1 := by
  simp_rw [simsekBernstein_eq_intervalBernstein ha hab n _ x, Polynomial.sum_intervalBernstein]

/-- First moment (expectation) $\sum_{k=0}^n k \mathbb{Y}_k^n(x; a, b, n) = n \frac{x - a}{b - a}$
for $0 \le a < b$. -/
theorem sum_mul_simsekBernstein {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (n : ℕ) (x : ℝ) :
    ∑ k ∈ Finset.range (n + 1), (k : ℝ) * simsekBernstein (k : ℤ) n x a b (n : ℤ) =
      n * ((x - a) / (b - a)) := by
  have heval := congrArg (Polynomial.eval ((x - a) / (b - a))) (bernsteinPolynomial.sum_smul ℝ n)
  simp only [nsmul_eq_mul, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_natCast, Polynomial.eval_X] at heval
  simpa only [simsekBernstein_eq_intervalBernstein ha hab n _ x,
    Polynomial.intervalBernstein_def] using heval

/-- Variance identity
$\sum_{k=0}^n k^2 \mathbb{Y}_k^n(x; a, b, n) - \mu^2 = \frac{n (x - a)(b - x)}{(b - a)^2}$
with $\mu = n \frac{x - a}{b - a}$ for $0 \le a < b$. -/
theorem variance_simsekBernstein {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (n : ℕ) (x : ℝ) :
    ∑ k ∈ Finset.range (n + 1), (k : ℝ) ^ 2 * simsekBernstein (k : ℤ) n x a b (n : ℤ) -
        (n * ((x - a) / (b - a))) ^ 2 =
      n * (x - a) * (b - x) / (b - a) ^ 2 := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  let p : ℝ := (x - a) / (b - a)
  have hvar := congrArg (Polynomial.eval p) (bernsteinPolynomial.variance ℝ n)
  simp only [nsmul_eq_mul, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_one] at hvar
  have hterm : ∀ k ∈ Finset.range (n + 1),
      ((n : ℝ) * p - (k : ℝ)) ^ 2 * (bernsteinPolynomial ℝ n k).eval p =
        (n * p) ^ 2 * simsekBernstein (k : ℤ) n x a b (n : ℤ) -
          2 * (n * p) * ((k : ℝ) * simsekBernstein (k : ℤ) n x a b (n : ℤ)) +
          (k : ℝ) ^ 2 * simsekBernstein (k : ℤ) n x a b (n : ℤ) := fun k _ ↦ by
    rw [simsekBernstein_eq_intervalBernstein ha hab n k x, Polynomial.intervalBernstein_def]
    dsimp [p]; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, sum_simsekBernstein_eq_one ha hab n x,
    sum_mul_simsekBernstein ha hab n x] at hvar
  have hlhs :
      ∑ k ∈ Finset.range (n + 1), (k : ℝ) ^ 2 * simsekBernstein (k : ℤ) n x a b (n : ℤ) -
          (n * p) ^ 2 =
        (n : ℝ) * p * (1 - p) := by linarith [hvar]
  rw [hlhs]; dsimp [p]; field_simp [hba]; ring

/-- Poisson limit theorem for generalized Bernstein basis functions: as $n \to \infty$,
$\mathbb{Y}_k^n\left(\frac{b - a}{n} \mu + a; a, b, n\right) \to \frac{\mu^k e^{-\mu}}{k!}$
for all $0 \le a < b$, $\mu \in \mathbb{R}$, and $k \in \mathbb{N}$. -/
theorem tendsto_simsekBernstein_poisson {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (μ : ℝ) (k : ℕ) :
    Tendsto (fun n : ℕ ↦ simsekBernstein (k : ℤ) n ((b - a) / n * μ + a) a b (n : ℤ))
      atTop (𝓝 (μ ^ k * Real.exp (-μ) / (k.factorial : ℝ))) := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  let p : ℕ → ℝ := fun n ↦ μ / n
  have hp_mul : Tendsto (fun n : ℕ ↦ (n : ℝ) * p n) atTop (𝓝 μ) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp [p]; rw [mul_div_cancel₀ _ hn0]
  have hlim := ProbabilityTheory.tendsto_choose_mul_pow_of_tendsto_mul_atTop k hp_mul
  have hfn :
      (fun n : ℕ ↦ (n.choose k : ℝ) * p n ^ k * (1 - p n) ^ (n - k)) =
        fun n : ℕ ↦ simsekBernstein (k : ℤ) n ((b - a) / n * μ + a) a b (n : ℤ) := by
    ext n
    rw [simsekBernstein_eq_intervalBernstein ha hab n k _, Polynomial.intervalBernstein_def]
    have harg : ((b - a) / (n : ℝ) * μ + a - a) / (b - a) = p n := by
      dsimp [p]; rw [add_sub_cancel_right]
      by_cases hn : (n : ℝ) = 0
      · simp [hn]
      · field_simp [hba, hn]
    rw [harg]; simp [bernsteinPolynomial]
  rw [hfn] at hlim
  rwa [mul_comm (μ ^ k) (Real.exp (-μ))]

/-- Poisson limit theorem for generalized Bernstein basis functions with $\mu \ge 0$, expressed
in terms of `ProbabilityTheory.poissonMeasure`. -/
theorem tendsto_simsekBernstein_poissonMeasure {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    {μ : ℝ} (hμ : 0 ≤ μ) (k : ℕ) :
    Tendsto (fun n : ℕ ↦ simsekBernstein (k : ℤ) n ((b - a) / n * μ + a) a b (n : ℤ))
      atTop (𝓝 ((ProbabilityTheory.poissonMeasure (NNReal.mk μ hμ)).real {k})) := by
  rw [ProbabilityTheory.poissonMeasure_real_singleton (NNReal.mk μ hμ) k]
  simpa only [NNReal.coe_mk, mul_comm (Real.exp (-μ)) (μ ^ k)] using
    tendsto_simsekBernstein_poisson ha hab μ k

end BinomialAndPoisson

section AbelLiOrthogonality

/-- Finite-support (polynomial) version of Abel–Li pointwise orthogonality: if
$A_t(x) = \sum_{n=0}^N f_n(x) t^n$ with $f_n = 0$ for $n > N$, each $f_n$ is $C^K$ at $x_0$, and
$\sum_{k=0}^K w_k \mathcal{D}^k A_t(x_0) \mathcal{D}^k A_z(x_0) = A_{tz}(x_0)$ for all
$t, z \in \mathbb{R}$, then
$\sum_{k=0}^K w_k \mathcal{D}^k f_i(x_0) \mathcal{D}^k f_j(x_0) = \delta_{i, j} f_i(x_0)$. -/
theorem abelLi_orthogonality_of_finite {f : ℕ → ℝ → ℝ} {w : ℕ → ℝ} {A : ℝ → ℝ → ℝ}
    {N K : ℕ} {x₀ : ℝ}
    (hf_supp : ∀ n > N, f n = 0)
    (hf_smooth : ∀ n ≤ N, ContDiffAt ℝ K (f n) x₀)
    (hA : ∀ t x : ℝ, A t x = ∑ n ∈ Finset.range (N + 1), f n x * t ^ n)
    (h_abelLi : ∀ t z : ℝ,
      ∑ k ∈ Finset.range (K + 1), w k * iteratedDeriv k (A t) x₀ * iteratedDeriv k (A z) x₀ =
        A (t * z) x₀) :
    ∀ i j : ℕ,
      ∑ k ∈ Finset.range (K + 1),
          w k * iteratedDeriv k (f i) x₀ * iteratedDeriv k (f j) x₀ =
        if i = j then f i x₀ else 0 := by
  have hderiv_A : ∀ k ≤ K, ∀ t : ℝ,
      iteratedDeriv k (A t) x₀ = ∑ n ∈ Finset.range (N + 1), iteratedDeriv k (f n) x₀ * t ^ n :=
    fun k hk t ↦ by
      rw [show A t = fun x ↦ ∑ n ∈ Finset.range (N + 1), f n x * t ^ n from funext (hA t),
        iteratedDeriv_fun_sum fun n hn ↦
          ((hf_smooth n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))).of_le
            (by exact_mod_cast hk)).mul contDiffAt_const]
      exact Finset.sum_congr rfl fun n _ ↦ iteratedDeriv_mul_const_field (f n) (t ^ n)
  let c : ℕ → ℕ → ℝ := fun i j ↦
    ∑ k ∈ Finset.range (K + 1), w k * iteratedDeriv k (f i) x₀ * iteratedDeriv k (f j) x₀
  have hpoly_tz : ∀ t z : ℝ,
      ∑ i ∈ Finset.range (N + 1), (∑ j ∈ Finset.range (N + 1), c i j * z ^ j) * t ^ i =
        ∑ i ∈ Finset.range (N + 1), (f i x₀ * z ^ i) * t ^ i := fun t z ↦ by
    have hsub : ∀ k ∈ Finset.range (K + 1),
        w k * iteratedDeriv k (A t) x₀ * iteratedDeriv k (A z) x₀ =
          ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
            (w k * iteratedDeriv k (f i) x₀ * iteratedDeriv k (f j) x₀) * z ^ j * t ^ i :=
      fun k hk ↦ by
        rw [hderiv_A k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) t,
          hderiv_A k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) z]
        simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have hcalc :
        ∑ k ∈ Finset.range (K + 1), w k * iteratedDeriv k (A t) x₀ * iteratedDeriv k (A z) x₀ =
          ∑ i ∈ Finset.range (N + 1), (∑ j ∈ Finset.range (N + 1), c i j * z ^ j) * t ^ i := by
      rw [Finset.sum_congr rfl hsub, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by simp only [c, Finset.sum_mul]
    rw [← hcalc, h_abelLi t z, hA (t * z) x₀]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_pow]; ring
  have hcoeff_t : ∀ i ∈ Finset.range (N + 1), ∀ z : ℝ,
      ∑ j ∈ Finset.range (N + 1), c i j * z ^ j = f i x₀ * z ^ i := fun i hi z ↦ by
    let P : Polynomial ℝ := ∑ r ∈ Finset.range (N + 1),
      Polynomial.C (∑ j ∈ Finset.range (N + 1), c r j * z ^ j) * Polynomial.X ^ r
    let Q : Polynomial ℝ :=
      ∑ r ∈ Finset.range (N + 1), Polynomial.C (f r x₀ * z ^ r) * Polynomial.X ^ r
    have hPQ : P = Q := Polynomial.funext fun t ↦ by
      simpa only [P, Q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X] using hpoly_tz t z
    have hc_eq := congrArg (fun p : Polynomial ℝ ↦ p.coeff i) hPQ
    simp only [P, Q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, hi, ↓reduceIte] at hc_eq
    exact hc_eq
  have hinner : ∀ i ≤ N, ∀ j ≤ N, c i j = if i = j then f i x₀ else 0 := fun i hi j hj ↦ by
    let P : Polynomial ℝ :=
      ∑ r ∈ Finset.range (N + 1), Polynomial.C (c i r) * Polynomial.X ^ r
    let Q : Polynomial ℝ := Polynomial.C (f i x₀) * Polynomial.X ^ i
    have hPQ : P = Q := Polynomial.funext fun z ↦ by
      simpa only [P, Q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X] using
        hcoeff_t i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)) z
    have hc_eq := congrArg (fun p : Polynomial ℝ ↦ p.coeff j) hPQ
    simp only [P, Q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_range.mpr (Nat.lt_succ_of_le hj), ↓reduceIte] at hc_eq
    simpa only [eq_comm] using hc_eq
  intro i j
  by_cases hi : i ≤ N
  · by_cases hj : j ≤ N
    · exact hinner i hi j hj
    · have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
      simp [hf_supp j (Nat.lt_of_not_ge hj), hij]
  · simp [hf_supp i (Nat.lt_of_not_ge hi)]

private lemma iteratedDeriv_tsum_ball {f : ℕ → ℝ → ℝ} {x₀ δ r t : ℝ} (hδ : 0 < δ)
    (hf_smooth : ∀ n, ContDiffOn ℝ ⊤ (f n) (Metric.ball x₀ δ))
    (hbound : ∀ k : ℕ, ∃ v : ℕ → ℝ, Summable v ∧
      ∀ n, ∀ y ∈ Metric.ball x₀ δ, ‖iteratedDeriv k (f n) y‖ * (r / 2) ^ n ≤ v n)
    (ht : |t| ≤ r / 2) :
    (∀ k : ℕ, ∀ y ∈ Metric.ball x₀ δ, Summable (fun n ↦ iteratedDeriv k (f n) y * t ^ n)) ∧
      (∀ k : ℕ, ∀ y ∈ Metric.ball x₀ δ,
        iteratedDeriv k (fun z ↦ ∑' n, f n z * t ^ n) y =
          ∑' n, iteratedDeriv k (f n) y * t ^ n) := by
  let s : Set ℝ := Metric.ball x₀ δ
  have hsum : ∀ k : ℕ, ∀ y ∈ s, Summable (fun n ↦ iteratedDeriv k (f n) y * t ^ n) := by
    intro k y hy
    obtain ⟨v, hv_sum, hv_bd⟩ := hbound k
    refine Summable.of_norm_bounded hv_sum fun n ↦ ?_
    simp only [norm_mul, norm_pow, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg t) ht n)
      (abs_nonneg _)).trans (by simpa only [Real.norm_eq_abs] using hv_bd n y hy)
  have hhasDeriv_step : ∀ k : ℕ, ∀ y ∈ s,
      HasDerivAt (fun z ↦ ∑' n, iteratedDeriv k (f n) z * t ^ n)
        (∑' n, iteratedDeriv (k + 1) (f n) y * t ^ n) y := by
    intro k y hy
    obtain ⟨v, hv_sum, hv_bd⟩ := hbound (k + 1)
    refine hasDerivAt_tsum_of_isPreconnected
      (g := fun n z ↦ iteratedDeriv k (f n) z * t ^ n)
      (g' := fun n z ↦ iteratedDeriv (k + 1) (f n) z * t ^ n)
      hv_sum Metric.isOpen_ball (convex_ball x₀ δ).isPreconnected ?_ ?_
      (Metric.mem_ball_self hδ) (hsum k x₀ (Metric.mem_ball_self hδ)) hy
    · intro n z hz
      have hdiff_within : DifferentiableWithinAt ℝ (iteratedDerivWithin k (f n) s) s z :=
        (hf_smooth n).differentiableOn_iteratedDerivWithin
          (WithTop.coe_lt_top (k : ℕ∞)) Metric.isOpen_ball.uniqueDiffOn z hz
      have heq_nhds : iteratedDerivWithin k (f n) s =ᶠ[𝓝 z] iteratedDeriv k (f n) :=
        Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hz) fun w hw ↦
          iteratedDerivWithin_of_isOpen Metric.isOpen_ball hw
      have hdiff_at : DifferentiableAt ℝ (iteratedDeriv k (f n)) z :=
        (hdiff_within.differentiableAt (Metric.isOpen_ball.mem_nhds hz)).congr_of_eventuallyEq
          heq_nhds.symm
      exact (by rw [iteratedDeriv_succ]; exact hdiff_at.hasDerivAt :
        HasDerivAt (iteratedDeriv k (f n)) (iteratedDeriv (k + 1) (f n) z) z).mul_const (t ^ n)
    · intro n z hz
      simp only [norm_mul, norm_pow, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg t) ht n)
        (abs_nonneg _)).trans (by simpa only [Real.norm_eq_abs] using hv_bd n z hz)
  refine ⟨hsum, fun k ↦ ?_⟩
  induction k with
  | zero => intro y _; simp only [iteratedDeriv_zero]
  | succ k ih =>
    intro y hy
    rw [iteratedDeriv_succ]
    have heq_nhds :
        iteratedDeriv k (fun z ↦ ∑' n, f n z * t ^ n) =ᶠ[𝓝 y]
          fun z ↦ ∑' n, iteratedDeriv k (f n) z * t ^ n :=
      Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hy) fun z hz ↦ ih z hz
    rw [heq_nhds.deriv_eq]
    exact (hhasDeriv_step k y hy).deriv

private lemma abelLi_fubini_hasSum {f : ℕ → ℝ → ℝ} {w : ℕ → ℝ} {A : ℝ → ℝ → ℝ}
    {x₀ δ r t z : ℝ} (hδ : 0 < δ) (hr : 0 < r)
    (hf_smooth : ∀ n, ContDiffOn ℝ ⊤ (f n) (Metric.ball x₀ δ))
    (hA : ∀ τ ∈ Metric.ball (0 : ℝ) r, ∀ y ∈ Metric.ball x₀ δ,
      HasSum (fun n ↦ f n y * τ ^ n) (A τ y))
    (hbound : ∀ k : ℕ, ∃ v : ℕ → ℝ, Summable v ∧
      ∀ n, ∀ y ∈ Metric.ball x₀ δ, ‖iteratedDeriv k (f n) y‖ * (r / 2) ^ n ≤ v n)
    (hFubini : Summable (fun p : ℕ × ℕ × ℕ ↦
      ‖w p.1‖ * (‖iteratedDeriv p.1 (f p.2.1) x₀‖ * (r / 2) ^ p.2.1) *
        (‖iteratedDeriv p.1 (f p.2.2) x₀‖ * (r / 2) ^ p.2.2)))
    (h_abelLi : HasSum (fun k ↦ w k * iteratedDeriv k (A t) x₀ * iteratedDeriv k (A z) x₀)
      (A (t * z) x₀))
    (ht : |t| ≤ r / 2) (hz : |z| ≤ r / 2) :
    HasSum
      (fun i ↦ t ^ i • ∑' j,
        (∑' k, w k * iteratedDeriv k (f i) x₀ * iteratedDeriv k (f j) x₀) * z ^ j)
      (A (t * z) x₀) := by
  have hx₀ : x₀ ∈ Metric.ball x₀ δ := Metric.mem_ball_self hδ
  let c : ℕ → ℕ → ℝ := fun i j ↦
    ∑' k, w k * iteratedDeriv k (f i) x₀ * iteratedDeriv k (f j) x₀
  let F : ℕ × ℕ × ℕ → ℝ := fun p ↦
    w p.1 * (iteratedDeriv p.1 (f p.2.1) x₀ * t ^ p.2.1) *
      (iteratedDeriv p.1 (f p.2.2) x₀ * z ^ p.2.2)
  have hF : Summable F := by
    refine Summable.of_norm_bounded hFubini fun p ↦ ?_
    simp only [F, norm_mul, norm_pow, Real.norm_eq_abs]
    have h1 : |iteratedDeriv p.1 (f p.2.1) x₀| * |t| ^ p.2.1 ≤
        |iteratedDeriv p.1 (f p.2.1) x₀| * (r / 2) ^ p.2.1 := by gcongr
    have h2 : |iteratedDeriv p.1 (f p.2.2) x₀| * |z| ^ p.2.2 ≤
        |iteratedDeriv p.1 (f p.2.2) x₀| * (r / 2) ^ p.2.2 := by gcongr
    gcongr
  let e : (ℕ × ℕ) × ℕ ≃ ℕ × ℕ × ℕ :=
    { toFun := fun q ↦ (q.2, q.1), invFun := fun p ↦ (p.2, p.1),
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl, right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
  have hFe : Summable (F ∘ e) := (e.summable_iff).2 hF
  have hderiv_A_eq : ∀ τ : ℝ, |τ| ≤ r / 2 → ∀ k : ℕ,
      iteratedDeriv k (A τ) x₀ = ∑' n, iteratedDeriv k (f n) x₀ * τ ^ n := fun τ hτ k ↦ by
    have hτ_ball : τ ∈ Metric.ball (0 : ℝ) r := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]; linarith
    have hEqOn : Set.EqOn (A τ) (fun y ↦ ∑' n, f n y * τ ^ n) (Metric.ball x₀ δ) :=
      fun y hy ↦ (hA τ hτ_ball y hy).tsum_eq.symm
    rw [hEqOn.iteratedDeriv_of_isOpen Metric.isOpen_ball k hx₀]
    exact (iteratedDeriv_tsum_ball hδ hf_smooth hbound hτ).2 k x₀ hx₀
  have hnorm_sum : ∀ τ : ℝ, |τ| ≤ r / 2 → ∀ k : ℕ,
      Summable (fun n ↦ ‖iteratedDeriv k (f n) x₀ * τ ^ n‖) := fun τ hτ k ↦ by
    obtain ⟨v, hv_sum, hv_bd⟩ := hbound k
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hv_sum
    simp only [norm_mul, norm_pow, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg τ) hτ n)
      (abs_nonneg _)).trans (by simpa only [Real.norm_eq_abs] using hv_bd n x₀ hx₀)
  have h_eq1 :
      ∑' k : ℕ, w k * iteratedDeriv k (A t) x₀ * iteratedDeriv k (A z) x₀ =
        ∑' p : ℕ × ℕ × ℕ, F p := by
    simp_rw [show ∀ k : ℕ, w k * iteratedDeriv k (A t) x₀ * iteratedDeriv k (A z) x₀ =
        ∑' ij : ℕ × ℕ, F (k, ij) from fun k ↦ by
      rw [hderiv_A_eq t ht k, hderiv_A_eq z hz k, mul_assoc,
        tsum_mul_tsum_of_summable_norm (hnorm_sum t ht k) (hnorm_sum z hz k), ← tsum_mul_left]
      exact tsum_congr fun ij ↦ by dsimp [F]; ring]
    exact hF.tsum_prod.symm
  have h_eq2 : ∑' p : ℕ × ℕ × ℕ, F p = ∑' i : ℕ, ∑' j : ℕ, ∑' k : ℕ, F (k, (i, j)) := by
    have h1 : ∑' p : ℕ × ℕ × ℕ, F p = ∑' q : (ℕ × ℕ) × ℕ, (F ∘ e) q := (e.tsum_eq F).symm
    rw [h1, hFe.tsum_prod, hFe.prod.tsum_prod]; rfl
  have h_inner : ∀ i j : ℕ, (∑' k : ℕ, F (k, (i, j))) = c i j * z ^ j * t ^ i := fun i j ↦ by
    rw [show (fun k : ℕ ↦ F (k, (i, j))) =
        fun k : ℕ ↦ (w k * iteratedDeriv k (f i) x₀ * iteratedDeriv k (f j) x₀) *
          (z ^ j * t ^ i) from funext fun k ↦ by dsimp [F]; ring, tsum_mul_right]
    dsimp [c]; ring
  have hlim_eq : A (t * z) x₀ = ∑' i : ℕ, t ^ i • ∑' j, c i j * z ^ j := by
    rw [← h_abelLi.tsum_eq, h_eq1, h_eq2]
    exact tsum_congr fun i ↦ by simp_rw [h_inner, tsum_mul_right, smul_eq_mul, mul_comm (t ^ i)]
  have hFe_prod : Summable (fun i : ℕ ↦ ∑' j : ℕ, ∑' k : ℕ, F (k, (i, j))) := hFe.prod.prod
  have hsummable_i : Summable (fun i : ℕ ↦ t ^ i • ∑' j, c i j * z ^ j) :=
    hFe_prod.congr fun i ↦ by simp_rw [h_inner, tsum_mul_right, smul_eq_mul, mul_comm (t ^ i)]
  exact hlim_eq ▸ hsummable_i.hasSum

/-- Analytic infinite-series version of Abel–Li pointwise orthogonality: under uniform derivative
majorants on a ball around `x₀` and joint Fubini summability, if
$A_t(y) = \sum_{n=0}^\infty f_n(y) t^n$ satisfies the Abel–Li identity
$\sum_{k=0}^\infty w_k \mathcal{D}^k A_t(x_0) \mathcal{D}^k A_z(x_0) = A_{tz}(x_0)$ for
$|t|, |z| < \min(r/2, 1)$, then
$\sum_{k=0}^\infty w_k \mathcal{D}^k f_i(x_0) \mathcal{D}^k f_j(x_0) = \delta_{i, j} f_i(x_0)$. -/
theorem abelLi_orthogonality_of_analytic {f : ℕ → ℝ → ℝ} {w : ℕ → ℝ} {A : ℝ → ℝ → ℝ}
    {x₀ δ r : ℝ} (hδ : 0 < δ) (hr : 0 < r)
    (hf_smooth : ∀ n, ContDiffOn ℝ ⊤ (f n) (Metric.ball x₀ δ))
    (hA : ∀ t ∈ Metric.ball (0 : ℝ) r, ∀ y ∈ Metric.ball x₀ δ,
      HasSum (fun n ↦ f n y * t ^ n) (A t y))
    (hbound : ∀ k : ℕ, ∃ v : ℕ → ℝ, Summable v ∧
      ∀ n, ∀ y ∈ Metric.ball x₀ δ, ‖iteratedDeriv k (f n) y‖ * (r / 2) ^ n ≤ v n)
    (hFubini : Summable (fun p : ℕ × ℕ × ℕ ↦
      ‖w p.1‖ * (‖iteratedDeriv p.1 (f p.2.1) x₀‖ * (r / 2) ^ p.2.1) *
        (‖iteratedDeriv p.1 (f p.2.2) x₀‖ * (r / 2) ^ p.2.2)))
    (h_abelLi : ∀ t z : ℝ, |t| < min (r / 2) 1 → |z| < min (r / 2) 1 →
      HasSum (fun k ↦ w k * iteratedDeriv k (A t) x₀ * iteratedDeriv k (A z) x₀)
        (A (t * z) x₀)) :
    ∀ i j : ℕ,
      HasSum (fun k ↦ w k * iteratedDeriv k (f i) x₀ * iteratedDeriv k (f j) x₀)
        (if i = j then f i x₀ else 0) := by
  have hx₀ : x₀ ∈ Metric.ball x₀ δ := Metric.mem_ball_self hδ
  have hr2_pos : 0 < r / 2 := half_pos hr
  have hR_pos : 0 < min (r / 2) 1 := lt_min hr2_pos zero_lt_one
  have hk_sum : ∀ i j : ℕ,
      Summable (fun k ↦ w k * iteratedDeriv k (f i) x₀ * iteratedDeriv k (f j) x₀) := fun i j ↦ by
    have hcomp := hFubini.comp_injective (fun k₁ k₂ h ↦ (Prod.ext_iff.mp h).1 :
      Function.Injective (fun k : ℕ ↦ (k, (i, j))))
    have hpow_ne : (r / 2) ^ i * (r / 2) ^ j ≠ 0 := by positivity
    refine Summable.of_norm_bounded (hcomp.mul_left (((r / 2) ^ i * (r / 2) ^ j)⁻¹)) fun k ↦ ?_
    simp only [Function.comp_def, norm_mul]
    exact le_of_eq (by field_simp [hpow_ne])
  let c : ℕ → ℕ → ℝ := fun i j ↦
    ∑' k, w k * iteratedDeriv k (f i) x₀ * iteratedDeriv k (f j) x₀
  have h_coeff_i : ∀ i : ℕ, ∀ z : ℝ, |z| < min (r / 2) 1 →
      ∑' j, c i j * z ^ j = f i x₀ * z ^ i := fun i z hz ↦ by
    let p₁ := FormalMultilinearSeries.ofScalars ℝ (fun i ↦ ∑' j, c i j * z ^ j)
    let p₂ := FormalMultilinearSeries.ofScalars ℝ (fun i ↦ f i x₀ * z ^ i)
    have hp₁ : HasFPowerSeriesAt (fun t ↦ A (t * z) x₀) p₁ 0 :=
      hasFPowerSeriesAt_iff.mpr (Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hR_pos)
        fun t ht ↦ by
          rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
          simpa only [zero_add, FormalMultilinearSeries.coeff_ofScalars, p₁] using
            abelLi_fubini_hasSum hδ hr hf_smooth hA hbound hFubini (h_abelLi t z ht hz)
              (ht.trans_le (min_le_left _ _)).le (hz.trans_le (min_le_left _ _)).le)
    have hp₂ : HasFPowerSeriesAt (fun t ↦ A (t * z) x₀) p₂ 0 :=
      hasFPowerSeriesAt_iff.mpr (Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hR_pos)
        fun t ht ↦ by
          rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
          have htz : t * z ∈ Metric.ball (0 : ℝ) r := by
            rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_mul]
            nlinarith [ht.trans_le (min_le_left _ _), hz.trans_le (min_le_right _ _),
              abs_nonneg t, abs_nonneg z]
          simpa only [zero_add, FormalMultilinearSeries.coeff_ofScalars, p₂, smul_eq_mul, mul_pow,
            mul_left_comm, mul_assoc] using hA (t * z) htz x₀ hx₀)
    exact congrFun ((FormalMultilinearSeries.ofScalars_series_eq_iff ℝ _ _).mp
      (hp₁.eq_formalMultilinearSeries hp₂)) i
  intro i j
  have hc_eq : c i j = if i = j then f i x₀ else 0 := by
    let q₁ := FormalMultilinearSeries.ofScalars ℝ (fun j ↦ c i j)
    let q₂ := FormalMultilinearSeries.ofScalars ℝ (fun j ↦ if i = j then f i x₀ else 0)
    have hq₁ : HasFPowerSeriesAt (fun z ↦ f i x₀ * z ^ i) q₁ 0 :=
      hasFPowerSeriesAt_iff.mpr (Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hR_pos)
        fun z hz ↦ by
          rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hz
          have hz' : |z| ≤ r / 2 := (hz.trans_le (min_le_left _ _)).le
          let Fz : ℕ × ℕ × ℕ → ℝ := fun p ↦
            w p.1 * (iteratedDeriv p.1 (f p.2.1) x₀ * (r / 2) ^ p.2.1) *
              (iteratedDeriv p.1 (f p.2.2) x₀ * z ^ p.2.2)
          have hFz : Summable Fz := by
            refine Summable.of_norm_bounded hFubini fun p ↦ ?_
            simp only [Fz, norm_mul, norm_pow, Real.norm_eq_abs, abs_of_pos hr2_pos]
            have h2 : |iteratedDeriv p.1 (f p.2.2) x₀| * |z| ^ p.2.2 ≤
                |iteratedDeriv p.1 (f p.2.2) x₀| * (r / 2) ^ p.2.2 := by gcongr
            gcongr
          let e : (ℕ × ℕ) × ℕ ≃ ℕ × ℕ × ℕ :=
            { toFun := fun q ↦ (q.2, q.1), invFun := fun p ↦ (p.2, p.1),
              left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl, right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
          have hFz_i : Summable (fun j : ℕ ↦ ∑' k : ℕ, Fz (k, (i, j))) :=
            ((e.summable_iff).2 hFz).prod.comp_injective (fun j₁ j₂ h ↦ (Prod.ext_iff.mp h).2)
          have hsum_j : Summable (fun j ↦ z ^ j • c i j) := by
            refine (hFz_i.mul_left (((r / 2) ^ i)⁻¹)).congr fun j ↦ ?_
            rw [show (fun k : ℕ ↦ Fz (k, (i, j))) =
                fun k : ℕ ↦ (w k * iteratedDeriv k (f i) x₀ * iteratedDeriv k (f j) x₀) *
                  ((r / 2) ^ i * z ^ j) from funext fun k ↦ by dsimp [Fz]; ring,
              tsum_mul_right, smul_eq_mul]
            dsimp [c]; field_simp [pow_ne_zero i hr2_pos.ne']
          simpa only [zero_add, FormalMultilinearSeries.coeff_ofScalars, q₁,
            ← h_coeff_i i z hz, smul_eq_mul, mul_comm (z ^ _)] using hsum_j.hasSum)
    have hq₂ : HasFPowerSeriesAt (fun z ↦ f i x₀ * z ^ i) q₂ 0 :=
      hasFPowerSeriesAt_iff.mpr (Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hR_pos)
        fun z _ ↦ by
          simp only [zero_add, FormalMultilinearSeries.coeff_ofScalars, q₂, smul_eq_mul,
            mul_ite, mul_zero]
          exact (hasSum_ite_eq' i (f i x₀ * z ^ i)).congr_fun fun n ↦ by
            split_ifs with h <;> simp_all [mul_comm])
    exact congrFun ((FormalMultilinearSeries.ofScalars_series_eq_iff ℝ _ _).mp
      (hq₁.eq_formalMultilinearSeries hq₂)) j
  exact hc_eq ▸ (hk_sum i j).hasSum

end AbelLiOrthogonality

section Example1Bernstein

/-- Counterexample showing that substituting the Bernstein basis function itself as the weight
$w_r = \mathbb{Y}_r^n(x; a, b, n)$ violates the pointwise orthogonality relation (witnessed at
$a = 0, b = 1, n = 1, x = 1/2, i = 0, j = 0$, giving $5/8 \ne 1/2$). -/
theorem exists_example1_simsekWeight_ne :
    ∃ (a b : ℝ) (n : ℕ) (x : ℝ) (i j : ℕ),
      0 ≤ a ∧ a < b ∧ x ∈ Set.Icc a b ∧ i ≤ n ∧ j ≤ n ∧
        ∑ r ∈ Finset.range (n + 1),
            simsekBernstein (r : ℤ) n x a b (n : ℤ) *
              iteratedDeriv r (fun y ↦ simsekBernstein (i : ℤ) n y a b (n : ℤ)) x *
              iteratedDeriv r (fun y ↦ simsekBernstein (j : ℤ) n y a b (n : ℤ)) x ≠
          if i = j then simsekBernstein (i : ℤ) n x a b (n : ℤ) else 0 := by
  refine ⟨0, 1, 1, 1 / 2, 0, 0, le_rfl, zero_lt_one, ⟨by norm_num, by norm_num⟩,
    by omega, by omega, ?_⟩
  have h0 : (fun y : ℝ ↦ simsekBernstein 0 1 y 0 1 1) = fun y : ℝ ↦ 1 - y := funext fun y ↦ by
    have h := simsekBernstein_eq_eval le_rfl zero_lt_one 0 1 1 y; norm_num at h; exact h
  have h0_pt : simsekBernstein 0 1 (1 / 2) 0 1 1 = 1 / 2 := by
    rw [congrFun h0 (1 / 2)]; norm_num
  have h1 : simsekBernstein 1 1 (1 / 2) 0 1 1 = 1 / 2 := by
    have h := simsekBernstein_eq_eval le_rfl zero_lt_one 1 1 1 (1 / 2); norm_num at h; exact h
  have hderiv1 : iteratedDeriv 1 (fun y : ℝ ↦ 1 - y) (1 / 2) = -1 := by
    have hd : HasDerivAt (fun y : ℝ ↦ 1 - y) (0 - 1 : ℝ) (1 / 2) :=
      (hasDerivAt_const (1 / 2 : ℝ) (1 : ℝ)).fun_sub (hasDerivAt_id (1 / 2 : ℝ))
    rw [iteratedDeriv_one, hd.deriv]; norm_num
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.cast_zero, Nat.cast_one, ↓reduceIte, iteratedDeriv_zero]
  rw [h0, h0_pt, h1, hderiv1]; norm_num

/-- Counterexample showing that the exponential degree generating function
$f_{\mathbb{Y}, k}(x, t; a, b, n)$ does not satisfy the Abel–Li generating identity with weight
$w_r = \mathbb{Y}_r^n(x; a, b, n)$ (witnessed at $a = 0, b = 1, n = 1, k = 0, x = 1/2, t = 1,
z = 1$, giving $e \ne e^{1/2}$). -/
theorem exists_example1_genFun_ne :
    ∃ (a b : ℝ) (n k : ℕ) (x : ℝ) (t z : ℂ),
      0 ≤ a ∧ a < b ∧ 1 ≤ n ∧ x ∈ Set.Icc a b ∧
        ∑ r ∈ Finset.range (n + 1),
            (simsekBernstein (r : ℤ) n x a b (n : ℤ) : ℂ) *
              iteratedDeriv r (fun y : ℝ ↦ simsekGenFun (k : ℤ) y t a b (n : ℤ)) x *
              iteratedDeriv r (fun y : ℝ ↦ simsekGenFun (k : ℤ) y z a b (n : ℤ)) x ≠
          simsekGenFun (k : ℤ) x (t * z) a b (n : ℤ) := by
  refine ⟨0, 1, 1, 0, 1 / 2, 1, 1, le_rfl, zero_lt_one, le_rfl, ⟨by norm_num, by norm_num⟩, ?_⟩
  have hgen : (fun y : ℝ ↦ simsekGenFun 0 y 1 0 1 1) =
      fun y : ℝ ↦ Complex.exp (1 - (y : ℂ)) := funext fun y ↦ by
    have h := simsekGenFun_zero_one 0 y 1 1; norm_num at h; exact h
  have hgen_pt : simsekGenFun 0 (1 / 2) 1 0 1 1 = Complex.exp ((1 / 2 : ℝ) : ℂ) := by
    rw [congrFun hgen (1 / 2)]; norm_num
  have hw0 : simsekBernstein 0 1 (1 / 2) 0 1 1 = 1 / 2 := by
    have h := simsekBernstein_eq_eval le_rfl zero_lt_one 0 1 1 (1 / 2); norm_num at h; exact h
  have hw1 : simsekBernstein 1 1 (1 / 2) 0 1 1 = 1 / 2 := by
    have h := simsekBernstein_eq_eval le_rfl zero_lt_one 1 1 1 (1 / 2); norm_num at h; exact h
  have hd1 : iteratedDeriv 1 (fun y : ℝ ↦ Complex.exp (1 - (y : ℂ))) (1 / 2) =
      -Complex.exp ((1 / 2 : ℝ) : ℂ) := by
    have hinner : HasDerivAt (fun y : ℝ ↦ 1 - (y : ℂ)) (-1 : ℂ) (1 / 2) := by
      simpa using ((hasDerivAt_const (1 / 2 : ℝ) (1 : ℝ)).fun_sub
        (hasDerivAt_id (1 / 2 : ℝ))).ofReal_comp
    rw [iteratedDeriv_one, hinner.cexp.deriv]; norm_num
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.cast_zero, Nat.cast_one, mul_one, iteratedDeriv_zero]
  rw [hgen, hgen_pt, hw0, hw1, hd1]
  intro heq
  have hre := congrArg Complex.re heq
  have hsq : Complex.exp ((1 / 2 : ℝ) : ℂ) * Complex.exp ((1 / 2 : ℝ) : ℂ) =
      Complex.exp ((1 : ℝ) : ℂ) := by rw [← Complex.exp_add]; norm_num
  rw [show (((1 / 2 : ℝ) : ℂ) * Complex.exp ((1 / 2 : ℝ) : ℂ) * Complex.exp ((1 / 2 : ℝ) : ℂ) +
        ((1 / 2 : ℝ) : ℂ) * (-Complex.exp ((1 / 2 : ℝ) : ℂ)) *
          (-Complex.exp ((1 / 2 : ℝ) : ℂ))).re = Real.exp 1 by
      rw [show ((1 / 2 : ℝ) : ℂ) * Complex.exp ((1 / 2 : ℝ) : ℂ) * Complex.exp ((1 / 2 : ℝ) : ℂ) +
            ((1 / 2 : ℝ) : ℂ) * (-Complex.exp ((1 / 2 : ℝ) : ℂ)) *
              (-Complex.exp ((1 / 2 : ℝ) : ℂ)) =
          Complex.exp ((1 / 2 : ℝ) : ℂ) * Complex.exp ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
        hsq, ← Complex.ofReal_exp, Complex.ofReal_re],
    ← Complex.ofReal_exp, Complex.ofReal_re] at hre
  exact absurd hre (Real.exp_lt_exp.mpr (by norm_num : (1 / 2 : ℝ) < 1)).ne'

/-- Sharp Jetter–Stöckler / Abel–Li pointwise orthogonality weight for the degree-$n$ generalized
Bernstein basis on $[a, b]$, given for $r \le n$ by
$\frac{(n - r)!}{n!\, r!} (x - a)^r (b - x)^r$ and extended by $0$ for $r > n$. -/
noncomputable def abelLiWeightBernstein (n r : ℕ) (x a b : ℝ) : ℝ :=
  if r ≤ n then
    ((n - r).factorial : ℝ) / ((n.factorial : ℝ) * (r.factorial : ℝ)) *
      (x - a) ^ r * (b - x) ^ r
  else 0

/-- Definitional unfolding of `Papers.arxiv_1012_5538.abelLiWeightBernstein`. -/
lemma abelLiWeightBernstein_def (n r : ℕ) (x a b : ℝ) :
    abelLiWeightBernstein n r x a b =
      if r ≤ n then
        ((n - r).factorial : ℝ) / ((n.factorial : ℝ) * (r.factorial : ℝ)) *
          (x - a) ^ r * (b - x) ^ r
      else 0 := rfl

private lemma iteratedDeriv_affine_pow (n r : ℕ) (u c x : ℝ) :
    iteratedDeriv r (fun y : ℝ ↦ (u + c * (y - x)) ^ n) x =
      if r ≤ n then (n.choose r : ℝ) * (r.factorial : ℝ) * u ^ (n - r) * c ^ r else 0 := by
  have hexp : (fun y : ℝ ↦ (u + c * (y - x)) ^ n) = fun y : ℝ ↦ ∑ j ∈ Finset.range (n + 1),
      ((n.choose j : ℝ) * u ^ (n - j) * c ^ j) * (y - x) ^ j := by
    ext y; rw [add_comm u (c * (y - x)), add_pow]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_pow]; ring
  rw [hexp, iteratedDeriv_fun_sum (fun j _ ↦ by fun_prop)]
  simp_rw [show ∀ j : ℕ,
      iteratedDeriv r (fun y : ℝ ↦ ((n.choose j : ℝ) * u ^ (n - j) * c ^ j) * (y - x) ^ j) x =
        if j = r then (n.choose r : ℝ) * (r.factorial : ℝ) * u ^ (n - r) * c ^ r else 0 from
    fun j ↦ by
      rw [iteratedDeriv_const_mul_field,
        congrFun (iteratedDeriv_comp_sub_const r (fun y : ℝ ↦ y ^ j) x) x,
        iteratedDeriv_pow, sub_self]
      rcases lt_trichotomy j r with hlt | rfl | hgt
      · simp [Nat.descFactorial_eq_zero_iff_lt.mpr hlt, hlt.ne]
      · simp [Nat.descFactorial_self]; ring
      · simp [zero_pow (Nat.sub_ne_zero_of_lt hgt), hgt.ne'],
    Finset.sum_ite_eq']
  by_cases hrn : r ≤ n
  · simp [hrn, Finset.mem_range.mpr (Nat.lt_succ_of_le hrn)]
  · simp [hrn, show r ∉ Finset.range (n + 1) by rw [Finset.mem_range]; omega]

/-- Generating function Abel–Li identity for the degree-$n$ polynomial generating function of
`simsekBernstein` on $[a, b]$ with $a < b$ and weight `abelLiWeightBernstein`. -/
theorem simsekBernstein_generating_abelLi_eq {a b : ℝ} (hab : a < b) (n : ℕ) (x t z : ℝ) :
    ∑ r ∈ Finset.range (n + 1),
        abelLiWeightBernstein n r x a b *
          iteratedDeriv r (fun y ↦ ((b - y) / (b - a) + t * ((y - a) / (b - a))) ^ n) x *
          iteratedDeriv r (fun y ↦ ((b - y) / (b - a) + z * ((y - a) / (b - a))) ^ n) x =
      ((b - x) / (b - a) + (t * z) * ((x - a) / (b - a))) ^ n := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  let ut : ℝ := (b - x) / (b - a) + t * ((x - a) / (b - a))
  let uz : ℝ := (b - x) / (b - a) + z * ((x - a) / (b - a))
  let ct : ℝ := (t - 1) / (b - a)
  let cz : ℝ := (z - 1) / (b - a)
  have hft : (fun y : ℝ ↦ ((b - y) / (b - a) + t * ((y - a) / (b - a))) ^ n) =
      fun y : ℝ ↦ (ut + ct * (y - x)) ^ n := by
    ext y; congr 1; dsimp [ut, ct]; field_simp [hba]; ring
  have hfz : (fun y : ℝ ↦ ((b - y) / (b - a) + z * ((y - a) / (b - a))) ^ n) =
      fun y : ℝ ↦ (uz + cz * (y - x)) ^ n := by
    ext y; congr 1; dsimp [uz, cz]; field_simp [hba]; ring
  rw [hft, hfz]
  let P : ℝ := (x - a) * (b - x) * (t - 1) * (z - 1) / (b - a) ^ 2
  have hterm : ∀ r ∈ Finset.range (n + 1),
      abelLiWeightBernstein n r x a b *
          iteratedDeriv r (fun y : ℝ ↦ (ut + ct * (y - x)) ^ n) x *
          iteratedDeriv r (fun y : ℝ ↦ (uz + cz * (y - x)) ^ n) x =
        P ^ r * (ut * uz) ^ (n - r) * (n.choose r : ℝ) := by
    intro r hr
    have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [abelLiWeightBernstein_def, iteratedDeriv_affine_pow, iteratedDeriv_affine_pow]
    simp only [hrn, ↓reduceIte]
    have hch : (n.choose r : ℝ) * (((n - r).factorial : ℝ) * (r.factorial : ℝ)) =
        (n.factorial : ℝ) := by
      exact_mod_cast (by
        rw [mul_comm (n - r).factorial, ← mul_assoc]
        exact Nat.choose_mul_factorial_mul_factorial hrn)
    have hcoeff :
        ((n - r).factorial : ℝ) / ((n.factorial : ℝ) * (r.factorial : ℝ)) *
            ((n.choose r : ℝ) * (r.factorial : ℝ)) * ((n.choose r : ℝ) * (r.factorial : ℝ)) =
          (n.choose r : ℝ) := by
      have h1 : (n.choose r : ℝ) * (r.factorial : ℝ) =
          (n.factorial : ℝ) / ((n - r).factorial : ℝ) := by
        rw [eq_div_iff (by positivity)]; linarith [hch]
      rw [h1]; field_simp [Nat.factorial_ne_zero]; linarith [hch]
    have hpow_P : ((x - a) * (b - x) * ct * cz) ^ r = P ^ r := by
      dsimp [P, ct, cz]; congr 1; field_simp [hba]
    calc
      ((n - r).factorial : ℝ) / ((n.factorial : ℝ) * (r.factorial : ℝ)) *
            (x - a) ^ r * (b - x) ^ r *
            ((n.choose r : ℝ) * (r.factorial : ℝ) * ut ^ (n - r) * ct ^ r) *
            ((n.choose r : ℝ) * (r.factorial : ℝ) * uz ^ (n - r) * cz ^ r)
          = (((n - r).factorial : ℝ) / ((n.factorial : ℝ) * (r.factorial : ℝ)) *
              ((n.choose r : ℝ) * (r.factorial : ℝ)) * ((n.choose r : ℝ) * (r.factorial : ℝ))) *
              ((x - a) * (b - x) * ct * cz) ^ r * (ut * uz) ^ (n - r) := by
            simp only [mul_pow]; ring
      _ = P ^ r * (ut * uz) ^ (n - r) * (n.choose r : ℝ) := by rw [hcoeff, hpow_P]; ring
  rw [Finset.sum_congr rfl hterm, ← add_pow P (ut * uz) n]
  congr 1; dsimp [P, ut, uz]; field_simp [hba]; ring

/-- Sharp Abel–Li pointwise orthogonality relation for the truncated degree-$n$ generalized
Bernstein basis functions on $[a, b]$ with weight `abelLiWeightBernstein`. -/
theorem abelLi_pointwise_orthogonality_simsekBernstein {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (n i j : ℕ) (x : ℝ) :
    ∑ r ∈ Finset.range (n + 1),
        abelLiWeightBernstein n r x a b *
          iteratedDeriv r (fun y ↦ if i ≤ n then simsekBernstein (i : ℤ) n y a b (n : ℤ) else 0)
            x *
          iteratedDeriv r (fun y ↦ if j ≤ n then simsekBernstein (j : ℤ) n y a b (n : ℤ) else 0)
            x =
      if i = j then (if i ≤ n then simsekBernstein (i : ℤ) n x a b (n : ℤ) else 0) else 0 := by
  let f : ℕ → ℝ → ℝ := fun k y ↦ if k ≤ n then simsekBernstein (k : ℤ) n y a b (n : ℤ) else 0
  let w : ℕ → ℝ := fun r ↦ abelLiWeightBernstein n r x a b
  let A : ℝ → ℝ → ℝ := fun t y ↦ ((b - y) / (b - a) + t * ((y - a) / (b - a))) ^ n
  refine abelLi_orthogonality_of_finite (N := n) (K := n) (x₀ := x) (f := f) (w := w) (A := A)
    ?_ ?_ ?_ ?_ i j
  · intro k hk; ext y; simp [f, Nat.not_le_of_gt hk]
  · intro k hk
    have hfn : f k = fun y ↦
        (n.choose k : ℝ) * (y - a) ^ k * (b - y) ^ (n - k) * (b - a) ^ (-(n : ℤ)) := by
      ext y; dsimp [f]; simp [hk, simsekBernstein_eq_eval ha hab k n (n : ℤ) y]
    rw [hfn]; fun_prop
  · intro t y
    dsimp [A, f]; rw [← sum_simsekBernstein_mul_pow ha hab n y t]
    exact Finset.sum_congr rfl fun k hk ↦ by simp [Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)]
  · intro t z; exact simsekBernstein_generating_abelLi_eq hab n x t z

/-- Clean in-range form of Abel–Li pointwise orthogonality for `simsekBernstein` when
$i \le n$ and $j \le n$. -/
theorem abelLi_pointwise_orthogonality_simsekBernstein_of_le {a b : ℝ} (ha : 0 ≤ a)
    (hab : a < b) {n i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) (x : ℝ) :
    ∑ r ∈ Finset.range (n + 1),
        abelLiWeightBernstein n r x a b *
          iteratedDeriv r (fun y ↦ simsekBernstein (i : ℤ) n y a b (n : ℤ)) x *
          iteratedDeriv r (fun y ↦ simsekBernstein (j : ℤ) n y a b (n : ℤ)) x =
      if i = j then simsekBernstein (i : ℤ) n x a b (n : ℤ) else 0 := by
  have h := abelLi_pointwise_orthogonality_simsekBernstein ha hab n i j x
  simpa only [hi, hj, ↓reduceIte] using h

end Example1Bernstein

section Example2SzaszMirakjan

/-- Generalized Szasz–Mirakjan basis function
$f_i(x, n; a, b) = \frac{\left(n \frac{x - a}{b - a}\right)^i e^{-n \frac{x - a}{b - a}}}{i!}$.
-/
noncomputable def szaszMirakjanBasis (i n : ℕ) (a b x : ℝ) : ℝ :=
  ((n : ℝ) * ((x - a) / (b - a))) ^ i * Real.exp (-((n : ℝ) * ((x - a) / (b - a)))) /
    (i.factorial : ℝ)

/-- Definitional unfolding of `Papers.arxiv_1012_5538.szaszMirakjanBasis`. -/
lemma szaszMirakjanBasis_def (i n : ℕ) (a b x : ℝ) :
    szaszMirakjanBasis i n a b x =
      ((n : ℝ) * ((x - a) / (b - a))) ^ i * Real.exp (-((n : ℝ) * ((x - a) / (b - a)))) /
        (i.factorial : ℝ) := rfl

/-- Generating function $A_t(x) = \exp\left((t - 1) n \frac{x - a}{b - a}\right)$ for the
generalized Szasz–Mirakjan basis functions. -/
noncomputable def szaszMirakjanGenFun (n : ℕ) (a b t x : ℝ) : ℝ :=
  Real.exp ((t - 1) * (n : ℝ) * ((x - a) / (b - a)))

/-- Definitional unfolding of `Papers.arxiv_1012_5538.szaszMirakjanGenFun`. -/
lemma szaszMirakjanGenFun_def (n : ℕ) (a b t x : ℝ) :
    szaszMirakjanGenFun n a b t x = Real.exp ((t - 1) * (n : ℝ) * ((x - a) / (b - a))) := rfl

/-- Generating power-series expansion
$\sum_{i=0}^\infty f_i(x, n; a, b) t^i = \exp\left((t - 1) n \frac{x - a}{b - a}\right)$. -/
theorem hasSum_szaszMirakjanGenFun (n : ℕ) (a b t x : ℝ) :
    HasSum (fun i : ℕ ↦ szaszMirakjanBasis i n a b x * t ^ i) (szaszMirakjanGenFun n a b t x) := by
  let u : ℝ := (n : ℝ) * ((x - a) / (b - a))
  have hexp : HasSum (fun i : ℕ ↦ (u * t) ^ i / (i.factorial : ℝ)) (Real.exp (u * t)) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp (u * t)
  have hmul := hexp.mul_left (Real.exp (-u))
  rw [show Real.exp (-u) * Real.exp (u * t) = szaszMirakjanGenFun n a b t x by
    rw [szaszMirakjanGenFun_def, ← Real.exp_add]; congr 1; dsimp [u]; ring] at hmul
  refine hmul.congr_fun fun i ↦ ?_
  rw [szaszMirakjanBasis_def]
  change (u ^ i * Real.exp (-u) / (i.factorial : ℝ)) * t ^ i =
    Real.exp (-u) * ((u * t) ^ i / (i.factorial : ℝ))
  dsimp only [u]; rw [mul_pow, mul_pow, mul_pow]; ring

/-- Counterexample showing that the unscaled weight
$\frac{((x - a)/(b - a))^k}{n^k k!}$ fails the generalized Szasz–Mirakjan pointwise orthogonality
relation when $b - a \ne \pm 1$ (witnessed at $a = 0, b = 2, n = 1, i = 0, j = 0, x = 1$, where
the series sums to $e^{-7/8} \ne e^{-1/2}$). -/
theorem exists_example2_unscaledWeight_ne :
    ∃ (a b : ℝ) (n i j : ℕ) (x : ℝ),
      0 ≤ a ∧ 0 ≤ b ∧ a ≠ b ∧ 1 ≤ n ∧ x ∈ Set.Icc a b ∧
        ¬ HasSum
            (fun k : ℕ ↦
              ((x - a) / (b - a)) ^ k / ((n : ℝ) ^ k * (k.factorial : ℝ)) *
                iteratedDeriv k (szaszMirakjanBasis i n a b) x *
                iteratedDeriv k (szaszMirakjanBasis j n a b) x)
            (if i = j then szaszMirakjanBasis i n a b x else 0) := by
  refine ⟨0, 2, 1, 0, 0, 1, le_rfl, by norm_num, by norm_num, le_rfl,
    ⟨by norm_num, by norm_num⟩, ?_⟩
  have hfn : szaszMirakjanBasis 0 1 0 2 = fun y : ℝ ↦ Real.exp ((-1 / 2 : ℝ) * y) := by
    ext y; rw [szaszMirakjanBasis_def]; norm_num; ring_nf
  have hderiv : ∀ k : ℕ,
      iteratedDeriv k (szaszMirakjanBasis 0 1 0 2) 1 = (-1 / 2 : ℝ) ^ k * Real.exp (-1 / 2) :=
    fun k ↦ by rw [hfn, iteratedDeriv_exp_const_mul]; norm_num
  have hbase : szaszMirakjanBasis 0 1 0 2 1 = Real.exp (-1 / 2) := by rw [hfn]; norm_num
  have hmul := (Real.exp_eq_exp_ℝ ▸
    NormedSpace.expSeries_div_hasSum_exp (1 / 8 : ℝ)).mul_left (Real.exp (-1))
  rw [show Real.exp (-1) * Real.exp (1 / 8) = Real.exp (-7 / 8) by
    rw [← Real.exp_add]; norm_num] at hmul
  have hsum : HasSum
      (fun k : ℕ ↦ ((1 - (0 : ℝ)) / (2 - 0)) ^ k / (((1 : ℕ) : ℝ) ^ k * (k.factorial : ℝ)) *
        iteratedDeriv k (szaszMirakjanBasis 0 1 0 2) 1 *
        iteratedDeriv k (szaszMirakjanBasis 0 1 0 2) 1) (Real.exp (-7 / 8)) := by
    refine hmul.congr_fun fun k ↦ ?_
    rw [hderiv k]
    have hexp_sq : Real.exp (-1 / 2) * Real.exp (-1 / 2) = Real.exp (-1) := by
      rw [← Real.exp_add]; norm_num
    have hpow8 : (1 / 2 : ℝ) ^ k * (-1 / 2 : ℝ) ^ k * (-1 / 2 : ℝ) ^ k = (1 / 8 : ℝ) ^ k := by
      rw [← mul_pow, ← mul_pow]; norm_num
    calc
      ((1 - (0 : ℝ)) / (2 - 0)) ^ k / (((1 : ℕ) : ℝ) ^ k * (k.factorial : ℝ)) *
            ((-1 / 2 : ℝ) ^ k * Real.exp (-1 / 2)) *
            ((-1 / 2 : ℝ) ^ k * Real.exp (-1 / 2))
          = (Real.exp (-1 / 2) * Real.exp (-1 / 2)) *
              (((1 / 2 : ℝ) ^ k * (-1 / 2 : ℝ) ^ k * (-1 / 2 : ℝ) ^ k) / (k.factorial : ℝ)) := by
            norm_num; ring
      _ = Real.exp (-1) * ((1 / 8 : ℝ) ^ k / (k.factorial : ℝ)) := by rw [hexp_sq, hpow8]
  intro hbad
  simp only [↓reduceIte, hbase] at hbad
  exact absurd (Real.exp_injective (hsum.unique hbad)) (by norm_num)

/-- Sharp Abel–Li pointwise orthogonality weight for the generalized Szasz–Mirakjan basis
functions on $[a, b]$, given by $\frac{(x - a)^k (b - a)^k}{n^k k!}$. -/
noncomputable def abelLiWeightSzasz (n k : ℕ) (x a b : ℝ) : ℝ :=
  (x - a) ^ k * (b - a) ^ k / ((n : ℝ) ^ k * (k.factorial : ℝ))

/-- Definitional unfolding of `Papers.arxiv_1012_5538.abelLiWeightSzasz`. -/
lemma abelLiWeightSzasz_def (n k : ℕ) (x a b : ℝ) :
    abelLiWeightSzasz n k x a b =
      (x - a) ^ k * (b - a) ^ k / ((n : ℝ) ^ k * (k.factorial : ℝ)) := rfl

private lemma iteratedDeriv_szaszMirakjanGenFun {a b : ℝ} (hab : a ≠ b) (n k : ℕ) (t x : ℝ) :
    iteratedDeriv k (szaszMirakjanGenFun n a b t) x =
      ((t - 1) * (n : ℝ) / (b - a)) ^ k * szaszMirakjanGenFun n a b t x := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  let c : ℝ := (t - 1) * (n : ℝ) / (b - a)
  have hfn : szaszMirakjanGenFun n a b t =
      fun y : ℝ ↦ Real.exp (-c * a) * Real.exp (c * y) := by
    ext y; rw [szaszMirakjanGenFun_def, ← Real.exp_add]; congr 1; dsimp [c]; field_simp [hba]; ring
  rw [hfn, iteratedDeriv_const_mul_field, iteratedDeriv_exp_const_mul]
  have hval : Real.exp (-c * a) * Real.exp (c * x) = szaszMirakjanGenFun n a b t x := by
    simpa only using (congrFun hfn x).symm
  rw [show Real.exp (-c * a) * (c ^ k * Real.exp (c * x)) =
      c ^ k * (Real.exp (-c * a) * Real.exp (c * x)) by ring, hval, ← hfn]

/-- Generating function Abel–Li identity for `szaszMirakjanGenFun` with weight
`abelLiWeightSzasz` for all $a \ne b$ and $n \ge 1$. -/
theorem szaszMirakjanGenFun_abelLi_eq {a b : ℝ} (hab : a ≠ b) {n : ℕ} (hn : 1 ≤ n)
    (t z x : ℝ) :
    HasSum
      (fun k : ℕ ↦
        abelLiWeightSzasz n k x a b *
          iteratedDeriv k (szaszMirakjanGenFun n a b t) x *
          iteratedDeriv k (szaszMirakjanGenFun n a b z) x)
      (szaszMirakjanGenFun n a b (t * z) x) := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let rarg : ℝ := (t - 1) * (z - 1) * (n : ℝ) * ((x - a) / (b - a))
  have hexp : HasSum (fun k : ℕ ↦ rarg ^ k / (k.factorial : ℝ)) (Real.exp rarg) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp rarg
  have hmul := hexp.mul_right (szaszMirakjanGenFun n a b t x * szaszMirakjanGenFun n a b z x)
  rw [show Real.exp rarg * (szaszMirakjanGenFun n a b t x * szaszMirakjanGenFun n a b z x) =
      szaszMirakjanGenFun n a b (t * z) x by
    simp only [szaszMirakjanGenFun_def, ← Real.exp_add]; congr 1; dsimp [rarg]; ring] at hmul
  refine hmul.congr_fun fun k ↦ ?_
  rw [abelLiWeightSzasz_def, iteratedDeriv_szaszMirakjanGenFun hab n k t x,
    iteratedDeriv_szaszMirakjanGenFun hab n k z x]
  have hpow :
      (x - a) ^ k * (b - a) ^ k / (n : ℝ) ^ k *
          ((t - 1) * (n : ℝ) / (b - a)) ^ k * ((z - 1) * (n : ℝ) / (b - a)) ^ k =
        rarg ^ k := by dsimp [rarg]; simp only [div_pow, mul_pow]; field_simp [hba, hn0]
  rw [← hpow]; ring

private lemma szaszMirakjanBasis_iteratedDeriv_bound (a b : ℝ) (n : ℕ) (x₀ R : ℝ) (k : ℕ) :
    let c : ℝ := (n : ℝ) / (b - a)
    let M : ℝ := |c| * (R + |x₀ - a|)
    let v : ℕ → ℝ := fun i ↦
      ∑ m ∈ Finset.range (k + 1),
        (k.choose m : ℝ) * |c| ^ k * Real.exp M *
          (if m ≤ i then M ^ (i - m) / ((i - m).factorial : ℝ) else 0)
    Summable v ∧
      (∑' i, v i = (2 * |c|) ^ k * Real.exp (2 * M)) ∧
      (∀ i, ∀ y, ‖y - x₀‖ ≤ R → ‖iteratedDeriv k (szaszMirakjanBasis i n a b) y‖ ≤ v i) := by
  intro c M v
  have hsingle_sum : ∀ m : ℕ,
      HasSum (fun i : ℕ ↦ if m ≤ i then M ^ (i - m) / ((i - m).factorial : ℝ) else 0)
        (Real.exp M) := fun m ↦ by
    rw [← hasSum_nat_add_iff' m, Finset.sum_eq_zero fun j hj ↦ by
        simp [Nat.not_le_of_gt (Finset.mem_range.mp hj)], sub_zero]
    exact (Real.exp_eq_exp_ℝ ▸ NormedSpace.expSeries_div_hasSum_exp M).congr_fun fun j ↦ by
      simp [Nat.le_add_left m j]
  have hv_hasSum : HasSum v ((2 * |c|) ^ k * Real.exp (2 * M)) := by
    have hsum_all := hasSum_sum fun m (_ : m ∈ Finset.range (k + 1)) ↦
      (hsingle_sum m).mul_left ((k.choose m : ℝ) * |c| ^ k * Real.exp M)
    have hlim :
        (∑ m ∈ Finset.range (k + 1), (k.choose m : ℝ) * |c| ^ k * Real.exp M * Real.exp M) =
          (2 * |c|) ^ k * Real.exp (2 * M) := by
      have hfactor : ∀ m ∈ Finset.range (k + 1),
          (k.choose m : ℝ) * |c| ^ k * Real.exp M * Real.exp M =
            (k.choose m : ℝ) * (|c| ^ k * Real.exp (2 * M)) := fun m _ ↦ by
        rw [mul_assoc _ (Real.exp M) (Real.exp M), ← Real.exp_add, ← two_mul]; ring
      rw [Finset.sum_congr rfl hfactor, ← Finset.sum_mul,
        show (∑ m ∈ Finset.range (k + 1), (k.choose m : ℝ)) = (2 : ℝ) ^ k by
          exact_mod_cast Nat.sum_range_choose k, mul_pow]
      ring
    rwa [hlim] at hsum_all
  refine ⟨hv_hasSum.summable, hv_hasSum.tsum_eq, fun i y hyR ↦ ?_⟩
  have hfn : szaszMirakjanBasis i n a b =
      fun z : ℝ ↦ ((c * (z - a)) ^ i / (i.factorial : ℝ)) *
        (Real.exp (c * a) * Real.exp (-c * z)) := by
    ext z; rw [szaszMirakjanBasis_def, ← Real.exp_add,
      show c * (z - a) = (n : ℝ) * ((z - a) / (b - a)) by dsimp [c]; ring,
      show c * a + -c * z = -((n : ℝ) * ((z - a) / (b - a))) by dsimp [c]; ring]; ring
  rw [hfn, iteratedDeriv_fun_mul (by fun_prop) (by fun_prop)]
  have hpow_deriv : ∀ m : ℕ,
      iteratedDeriv m (fun z : ℝ ↦ (c * (z - a)) ^ i / (i.factorial : ℝ)) y =
        c ^ m * (if m ≤ i then (c * (y - a)) ^ (i - m) / ((i - m).factorial : ℝ) else 0) :=
    fun m ↦ by
      rw [show (fun z : ℝ ↦ (c * (z - a)) ^ i / (i.factorial : ℝ)) =
          fun z : ℝ ↦ (c ^ i / (i.factorial : ℝ)) * (z - a) ^ i from funext fun z ↦ by
            rw [mul_pow]; ring,
        iteratedDeriv_const_mul_field,
        congrFun (iteratedDeriv_comp_sub_const m (fun z : ℝ ↦ z ^ i) a) y, iteratedDeriv_pow]
      by_cases hmi : m ≤ i
      · simp only [hmi, ↓reduceIte]
        have hdesc : (i.descFactorial m : ℝ) * ((i - m).factorial : ℝ) = (i.factorial : ℝ) := by
          exact_mod_cast (by
            rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm m.factorial (i.choose m)]
            exact Nat.choose_mul_factorial_mul_factorial hmi)
        have hdiv : (i.descFactorial m : ℝ) / (i.factorial : ℝ) =
            1 / ((i - m).factorial : ℝ) := by
          rw [div_eq_div_iff (by positivity) (by positivity), one_mul, hdesc]
        rw [mul_pow, show c ^ i = c ^ m * c ^ (i - m) by rw [← pow_add, Nat.add_sub_of_le hmi],
          show c ^ m * c ^ (i - m) / (i.factorial : ℝ) *
              ((i.descFactorial m : ℝ) * (y - a) ^ (i - m)) =
            c ^ m * (c ^ (i - m) * (y - a) ^ (i - m)) *
              ((i.descFactorial m : ℝ) / (i.factorial : ℝ)) by ring, hdiv]
        ring
      · simp [hmi, Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_of_not_ge hmi)]
  have hexp_deriv : ∀ m : ℕ,
      iteratedDeriv m (fun z : ℝ ↦ Real.exp (c * a) * Real.exp (-c * z)) y =
        (-c) ^ m * Real.exp (-c * (y - a)) := fun m ↦ by
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_exp_const_mul, mul_comm (Real.exp (c * a)),
      mul_assoc, ← Real.exp_add]; congr 2; ring
  have hM_bound : |c * (y - a)| ≤ M := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((show |y - a| = |(y - x₀) + (x₀ - a)| by ring_nf) ▸
      (abs_add_le _ _).trans (add_le_add (by simpa [Real.norm_eq_abs] using hyR) le_rfl))
      (abs_nonneg c)
  have hM_nn : 0 ≤ M := (abs_nonneg _).trans hM_bound
  have hexp_bound : Real.exp (-c * (y - a)) ≤ Real.exp M := by
    have hneg : -c * (y - a) ≤ |c * (y - a)| := by
      rw [← abs_neg, show -(c * (y - a)) = -c * (y - a) by ring]; exact le_abs_self _
    exact Real.exp_le_exp.mpr (hneg.trans hM_bound)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm ↦ ?_)
  rw [hpow_deriv m, hexp_deriv (k - m)]
  have hmk : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  rw [norm_mul, norm_mul, norm_natCast, norm_mul, norm_pow, norm_mul, norm_pow, norm_neg,
    Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hsplit_bd :
      ‖if m ≤ i then (c * (y - a)) ^ (i - m) / ((i - m).factorial : ℝ) else 0‖ ≤
        if m ≤ i then M ^ (i - m) / ((i - m).factorial : ℝ) else 0 := by
    split_ifs with hmi
    · rw [norm_div, norm_pow, Real.norm_eq_abs, Real.norm_natCast]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hM_bound _) (by positivity)
    · simp
  have hsplit_nn : 0 ≤ if m ≤ i then M ^ (i - m) / ((i - m).factorial : ℝ) else 0 := by
    split_ifs <;> positivity
  have hc_pow : |c| ^ m * |c| ^ (k - m) = |c| ^ k := by rw [← pow_add, Nat.add_sub_of_le hmk]
  calc
    (k.choose m : ℝ) * (|c| ^ m * ‖if m ≤ i then (c * (y - a)) ^ (i - m) / ((i - m).factorial : ℝ)
        else 0‖) * (|c| ^ (k - m) * Real.exp (-c * (y - a)))
        ≤ (k.choose m : ℝ) * (|c| ^ m * (if m ≤ i then M ^ (i - m) / ((i - m).factorial : ℝ)
            else 0)) * (|c| ^ (k - m) * Real.exp M) := by gcongr
    _ = (k.choose m : ℝ) * |c| ^ k * Real.exp M *
          (if m ≤ i then M ^ (i - m) / ((i - m).factorial : ℝ) else 0) := by
          rw [← hc_pow]; ring

private lemma szaszMirakjan_fubini_summable (a b : ℝ) (n : ℕ) (x : ℝ) :
    Summable (fun p : ℕ × ℕ × ℕ ↦
      ‖abelLiWeightSzasz n p.1 x a b‖ *
        (‖iteratedDeriv p.1 (szaszMirakjanBasis p.2.1 n a b) x‖ * ((2 : ℝ) / 2) ^ p.2.1) *
        (‖iteratedDeriv p.1 (szaszMirakjanBasis p.2.2 n a b) x‖ * ((2 : ℝ) / 2) ^ p.2.2)) := by
  let c : ℝ := (n : ℝ) / (b - a)
  let M₀ : ℝ := |c| * (0 + |x - a|)
  let a0 : ℕ → ℕ → ℝ := fun k m ↦
    ∑ s ∈ Finset.range (k + 1),
      (k.choose s : ℝ) * |c| ^ k * Real.exp M₀ *
        (if s ≤ m then M₀ ^ (m - s) / ((m - s).factorial : ℝ) else 0)
  let G : ℕ × ℕ × ℕ → ℝ := fun p ↦ ‖abelLiWeightSzasz n p.1 x a b‖ * a0 p.1 p.2.1 * a0 p.1 p.2.2
  have ha_nn : ∀ k m, 0 ≤ a0 k m := fun k m ↦
    Finset.sum_nonneg fun s _ ↦ by split_ifs <;> positivity
  have hG_nonneg : ∀ p : ℕ × ℕ × ℕ, 0 ≤ G p := fun p ↦
    mul_nonneg (mul_nonneg (norm_nonneg _) (ha_nn p.1 p.2.1)) (ha_nn p.1 p.2.2)
  have hG_sum : Summable G := by
    rw [summable_prod_of_nonneg hG_nonneg]
    refine ⟨fun k ↦ ((Summable.mul_of_nonneg (szaszMirakjanBasis_iteratedDeriv_bound a b n x 0 k).1
        (szaszMirakjanBasis_iteratedDeriv_bound a b n x 0 k).1 (ha_nn k) (ha_nn k)).mul_left
        ‖abelLiWeightSzasz n k x a b‖).congr fun ij ↦ by dsimp [G]; ring, ?_⟩
    let A₀ : ℝ := |x - a| * |b - a| * (4 * c ^ 2) / (n : ℝ)
    refine Summable.of_nonneg_of_le (fun k ↦ tsum_nonneg fun ij ↦ hG_nonneg (k, ij)) (fun k ↦ ?_)
      ((Real.exp_eq_exp_ℝ ▸ NormedSpace.expSeries_div_hasSum_exp A₀).summable.mul_left
        (Real.exp (4 * M₀)))
    have hbd := szaszMirakjanBasis_iteratedDeriv_bound a b n x 0 k
    have h_tsum_ij :
        (∑' ij : ℕ × ℕ, G (k, ij)) =
          ‖abelLiWeightSzasz n k x a b‖ * ((2 * |c|) ^ k * Real.exp (2 * M₀)) ^ 2 := by
      rw [show (fun ij : ℕ × ℕ ↦ G (k, ij)) =
          fun ij : ℕ × ℕ ↦ ‖abelLiWeightSzasz n k x a b‖ * (a0 k ij.1 * a0 k ij.2) from
            funext fun ij ↦ by dsimp [G]; ring, tsum_mul_left,
        ← tsum_mul_tsum_of_summable_norm
          (hbd.1.congr fun m ↦ (Real.norm_of_nonneg (ha_nn k m)).symm)
          (hbd.1.congr fun m ↦ (Real.norm_of_nonneg (ha_nn k m)).symm), hbd.2.1, sq]
    have hw_norm :
        ‖abelLiWeightSzasz n k x a b‖ =
          |x - a| ^ k * |b - a| ^ k / ((n : ℝ) ^ k * (k.factorial : ℝ)) := by
      rw [abelLiWeightSzasz_def, Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_pow, abs_pow,
        abs_pow, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n),
        abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k.factorial)]
    have hexp4 : Real.exp (2 * M₀) ^ 2 = Real.exp (4 * M₀) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have hpow_A : |x - a| ^ k * |b - a| ^ k / (n : ℝ) ^ k * ((2 * |c|) ^ k) ^ 2 = A₀ ^ k := by
      dsimp [A₀]
      rw [← pow_mul, mul_comm k 2, pow_mul, mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num, sq_abs]
      simp only [div_pow, mul_pow]; ring
    rw [h_tsum_ij, hw_norm]
    exact le_of_eq (by
      rw [show |x - a| ^ k * |b - a| ^ k / ((n : ℝ) ^ k * (k.factorial : ℝ)) *
            ((2 * |c|) ^ k * Real.exp (2 * M₀)) ^ 2 =
          Real.exp (2 * M₀) ^ 2 * ((|x - a| ^ k * |b - a| ^ k / (n : ℝ) ^ k *
            ((2 * |c|) ^ k) ^ 2) / (k.factorial : ℝ)) by ring, hexp4, hpow_A])
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun p ↦ ?_) hG_sum
  have hbd := szaszMirakjanBasis_iteratedDeriv_bound a b n x 0 p.1
  have h1 := Real.norm_eq_abs _ ▸ hbd.2.2 p.2.1 x (by simp)
  have h2 := Real.norm_eq_abs _ ▸ hbd.2.2 p.2.2 x (by simp)
  simp only [show (2 : ℝ) / 2 = 1 by norm_num, one_pow, mul_one]; dsimp [G]; gcongr

/-- Sharp Abel–Li pointwise orthogonality relation for the generalized Szasz–Mirakjan basis
functions `szaszMirakjanBasis` with weight `abelLiWeightSzasz` for all $a \ne b$, $n \ge 1$,
and $x \in \mathbb{R}$. -/
theorem abelLi_pointwise_orthogonality_szaszMirakjan {a b : ℝ} (hab : a ≠ b) {n : ℕ}
    (hn : 1 ≤ n) (i j : ℕ) (x : ℝ) :
    HasSum
      (fun k : ℕ ↦
        abelLiWeightSzasz n k x a b *
          iteratedDeriv k (szaszMirakjanBasis i n a b) x *
          iteratedDeriv k (szaszMirakjanBasis j n a b) x)
      (if i = j then szaszMirakjanBasis i n a b x else 0) := by
  let f : ℕ → ℝ → ℝ := fun m y ↦ szaszMirakjanBasis m n a b y
  let w : ℕ → ℝ := fun k ↦ abelLiWeightSzasz n k x a b
  let A : ℝ → ℝ → ℝ := fun t y ↦ szaszMirakjanGenFun n a b t y
  refine abelLi_orthogonality_of_analytic (f := f) (w := w) (A := A) (x₀ := x) (δ := 1) (r := 2)
    zero_lt_one zero_lt_two ?_ ?_ ?_ (szaszMirakjan_fubini_summable a b n x) ?_ i j
  · intro m
    dsimp only [f]
    have hfun : szaszMirakjanBasis m n a b =
        fun y : ℝ ↦
          ((n : ℝ) * ((y - a) / (b - a))) ^ m * Real.exp (-((n : ℝ) * ((y - a) / (b - a)))) /
            (m.factorial : ℝ) := funext (szaszMirakjanBasis_def m n a b)
    exact (by rw [hfun]; fun_prop : ContDiff ℝ ⊤ (szaszMirakjanBasis m n a b)).contDiffOn
  · intro t _ y _
    exact hasSum_szaszMirakjanGenFun n a b t y
  · intro k
    have hbd := szaszMirakjanBasis_iteratedDeriv_bound a b n x 1 k
    refine ⟨_, hbd.1, fun m y hy ↦ ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at hy
    simpa only [show (2 : ℝ) / 2 = 1 by norm_num, one_pow, mul_one] using hbd.2.2 m y hy.le
  · intro t z _ _
    exact szaszMirakjanGenFun_abelLi_eq hab hn t z x

/-- Specialization of `abelLi_pointwise_orthogonality_szaszMirakjan` to the standard unit interval
`[0, 1]` ($a = 0, b = 1$). -/
theorem abelLi_pointwise_orthogonality_szaszMirakjan_zero_one {n : ℕ} (hn : 1 ≤ n)
    (i j : ℕ) (x : ℝ) :
    HasSum
      (fun k : ℕ ↦
        x ^ k / ((n : ℝ) ^ k * (k.factorial : ℝ)) *
          iteratedDeriv k (szaszMirakjanBasis i n 0 1) x *
          iteratedDeriv k (szaszMirakjanBasis j n 0 1) x)
      (if i = j then szaszMirakjanBasis i n 0 1 x else 0) := by
  have h := abelLi_pointwise_orthogonality_szaszMirakjan (zero_ne_one' ℝ) hn i j x
  simpa only [abelLiWeightSzasz_def, sub_zero, one_pow, mul_one] using h

end Example2SzaszMirakjan

end Papers.«arxiv_1012_5538»
