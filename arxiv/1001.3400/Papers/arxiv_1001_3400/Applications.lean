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
public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Papers.arxiv_1001_3400.Basic

import PaperLib.Probability.Distributions.BernsteinMixture
import Mathlib.Analysis.Convex.Jensen

/-!
# Probabilistic, Analytic, and Approximation Properties of ($q$-) Bernstein Polynomials

This module formalizes the remaining Section 2 preliminaries (boundary recursion, complex
uniform convergence, Beta-density normalization, and binomial distribution moments), the
Section 3 classical series and node-localization completions, and the Section 6 Phillips
$q$-Bernstein shape-preserving and convexity monotonicity properties from Yilmaz Simsek and
Mehmet Acikgoz, *A New Generating Function of (q-) Bernstein Type Polynomials and their
Interpolation Function* (`arXiv:1001.3400v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1001_3400.classicalBernstein_succ_zero`,
  `Papers.arxiv_1001_3400.classicalBernsteinOpComplex`,
  `Papers.arxiv_1001_3400.tendsto_classicalBernsteinOpComplex_uniform`:
  boundary recurrence $B_{0,n+1}(x) = (1-x) B_{0,n}(x)$ and uniform convergence of the complex
  Bernstein operator on $[0, 1]$
- `Papers.arxiv_1001_3400.mul_classicalBernstein_eq_betaPDFReal`,
  `Papers.arxiv_1001_3400.intervalIntegral_mul_classicalBernstein_eq_one`:
  Beta-density identification $(n+1) B_{j,n}(x) = \beta(j+1, n+1-j)(x)$ on $(0, 1)$ and unit
  integral over $[0, 1]$
- `Papers.arxiv_1001_3400.binomial_toPMF_toReal_eq_classicalBernstein`,
  `Papers.arxiv_1001_3400.classicalBernsteinOp_eq_binomial_expectation`,
  `Papers.arxiv_1001_3400.classicalBernsteinOp_eq_integral_binomial`,
  `Papers.arxiv_1001_3400.binomial_expectation`,
  `Papers.arxiv_1001_3400.integral_binomial_id`,
  `Papers.arxiv_1001_3400.binomial_variance`,
  `Papers.arxiv_1001_3400.variance_binomial_id`:
  identities connecting `classicalBernstein` and `classicalBernsteinOp` to Mathlib's
  `ProbabilityTheory.binomial` distribution, its expectation $nx$, and variance $nx(1-x)$
- `Papers.arxiv_1001_3400.hasSum_classicalBernstein_div_factorial`,
  `Papers.arxiv_1001_3400.qBracket_div_qBracket_mem_Icc`:
  $q = 1$ generating series for $B_{k,n}(x)$ and unit-interval membership of nodes
  $[j]_q / [n]_q \in [0, 1]$
- `Papers.arxiv_1001_3400.phillipsQBernsteinBasis`,
  `Papers.arxiv_1001_3400.phillipsQBernstein`,
  `Papers.arxiv_1001_3400.phillipsQBernsteinBasis_nonneg`,
  `Papers.arxiv_1001_3400.sum_phillipsQBernsteinBasis`,
  `Papers.arxiv_1001_3400.sum_qBracket_div_mul_phillipsQBernsteinBasis`,
  `Papers.arxiv_1001_3400.le_phillipsQBernstein_of_convexOn`,
  `Papers.arxiv_1001_3400.phillipsQBernstein_antitone`:
  Phillips $q$-Bernstein basis and operator, partition of unity, linear precision, and
  Oruc–Tuncer one-sided and monotone approximation inequalities for convex functions

## Source correspondence

- `main.tex` (`arXiv:1001.3400v1`):
  - Section 2 (lines 191–232): complex uniform convergence, boundary recurrence, Beta density,
    and binomial expectation/variance identities
  - Section 3 (lines 340, 478): classical generating series and $q$-Bernstein-type nodes
  - Section 6 (lines 690–718): Phillips $q$-Bernstein operator $\beta_n(f, x)$, convexity
    monotonicity $\beta_n(f, x) \le \beta_{n-1}(f, x)$, and one-sided bound $\beta_n f \ge f$
    (under the tacit requirement $n \ge 1$ for well-defined nodes $[r]_q / [n]_q$; see
    `README.md#formalization-notes`)
-/

public section

namespace Papers.arxiv_1001_3400

open Finset Filter MeasureTheory ProbabilityTheory Topology
open scoped unitInterval

/-! ### 1. Section 2 remaining preliminaries -/

section ClassicalPreliminaries

/-- Boundary case $B_{0, n+1}(x) = (1 - x) B_{0, n}(x)$ of the classical Bernstein recurrence
(Section 2, line 198). -/
theorem classicalBernstein_succ_zero (n : ℕ) (x : ℝ) :
    classicalBernstein (n + 1) 0 x = (1 - x) * classicalBernstein n 0 x := by
  simp [classicalBernstein_eq_choose, pow_succ']

/-- Complex classical Bernstein operator
$\mathbb{B}_n f(x) = \sum_{j=0}^n f(j/n) B_{j,n}(x)$ for $f : \mathbb{R} \to \mathbb{C}$. -/
noncomputable def classicalBernsteinOpComplex (n : ℕ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∑ j ∈ Finset.range (n + 1), f ((j : ℝ) / (n : ℝ)) * (classicalBernstein n j x : ℂ)

/-- Unapplied definitional unfolding of `classicalBernsteinOpComplex`. -/
theorem classicalBernsteinOpComplex_def (n : ℕ) (f : ℝ → ℂ) :
    classicalBernsteinOpComplex n f = fun x ↦
      ∑ j ∈ Finset.range (n + 1), f ((j : ℝ) / (n : ℝ)) * (classicalBernstein n j x : ℂ) := by
  ext x; rw [classicalBernsteinOpComplex]

/-- Pointwise evaluation of `classicalBernsteinOpComplex`. -/
@[simp]
theorem classicalBernsteinOpComplex_apply (n : ℕ) (f : ℝ → ℂ) (x : ℝ) :
    classicalBernsteinOpComplex n f x =
      ∑ j ∈ Finset.range (n + 1), f ((j : ℝ) / (n : ℝ)) * (classicalBernstein n j x : ℂ) := by
  rw [classicalBernsteinOpComplex]

private lemma extend_re_eq (f : C(I, ℂ)) (t : ℝ) :
    (Function.extend Subtype.val f 0 t).re =
      Function.extend Subtype.val
        (⟨fun x : I ↦ (f x).re, Complex.continuous_re.comp f.continuous⟩ : C(I, ℝ)) 0 t := by
  by_cases ht : t ∈ I
  · lift t to I using ht
    rw [Subtype.val_injective.extend_apply, Subtype.val_injective.extend_apply]
    rfl
  · rw [Function.extend_apply' _ _ _ (by rintro ⟨x, rfl⟩; exact ht x.2),
      Function.extend_apply' _ _ _ (by rintro ⟨x, rfl⟩; exact ht x.2)]
    simp

private lemma extend_im_eq (f : C(I, ℂ)) (t : ℝ) :
    (Function.extend Subtype.val f 0 t).im =
      Function.extend Subtype.val
        (⟨fun x : I ↦ (f x).im, Complex.continuous_im.comp f.continuous⟩ : C(I, ℝ)) 0 t := by
  by_cases ht : t ∈ I
  · lift t to I using ht
    rw [Subtype.val_injective.extend_apply, Subtype.val_injective.extend_apply]
    rfl
  · rw [Function.extend_apply' _ _ _ (by rintro ⟨x, rfl⟩; exact ht x.2),
      Function.extend_apply' _ _ _ (by rintro ⟨x, rfl⟩; exact ht x.2)]
    simp

/-- Uniform convergence of the complex classical Bernstein operator $\mathbb{B}_n f$ to $f$ on
$[0, 1]$ for $f \in C([0, 1], \mathbb{C})$ (Section 2, line 191). -/
theorem tendsto_classicalBernsteinOpComplex_uniform (f : C(I, ℂ)) :
    TendstoUniformly
      (fun n (x : I) ↦ classicalBernsteinOpComplex n (Function.extend Subtype.val f 0) x)
      f atTop := by
  let fRe : C(I, ℝ) := ⟨fun x : I ↦ (f x).re, Complex.continuous_re.comp f.continuous⟩
  let fIm : C(I, ℝ) := ⟨fun x : I ↦ (f x).im, Complex.continuous_im.comp f.continuous⟩
  have hre : TendstoUniformly
      (fun n (x : I) ↦ classicalBernsteinOp n (Function.extend Subtype.val fRe 0) x)
      fRe atTop := tendsto_classicalBernsteinOp_uniform fRe
  have him : TendstoUniformly
      (fun n (x : I) ↦ classicalBernsteinOp n (Function.extend Subtype.val fIm 0) x)
      fIm atTop := tendsto_classicalBernsteinOp_uniform fIm
  rw [Metric.tendstoUniformly_iff] at hre him ⊢
  intro ε hε
  filter_upwards [hre (ε / 2) (half_pos hε), him (ε / 2) (half_pos hε)] with n hnRe hnIm x
  have hReVal :
      (classicalBernsteinOpComplex n (Function.extend Subtype.val f 0) x).re =
        classicalBernsteinOp n (Function.extend Subtype.val fRe 0) x := by
    rw [classicalBernsteinOpComplex_apply, classicalBernsteinOp_def, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, extend_re_eq]
  have hImVal :
      (classicalBernsteinOpComplex n (Function.extend Subtype.val f 0) x).im =
        classicalBernsteinOp n (Function.extend Subtype.val fIm 0) x := by
    rw [classicalBernsteinOpComplex_apply, classicalBernsteinOp_def, Complex.im_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add, extend_im_eq]
  have hdist : dist (classicalBernsteinOpComplex n (Function.extend Subtype.val f 0) x) (f x) ≤
      dist (fRe x) (classicalBernsteinOp n (Function.extend Subtype.val fRe 0) x) +
        dist (fIm x) (classicalBernsteinOp n (Function.extend Subtype.val fIm 0) x) := by
    rw [Complex.dist_eq, Real.dist_eq, Real.dist_eq, abs_sub_comm (fRe x), abs_sub_comm (fIm x)]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_eq ?_
    rw [Complex.sub_re, Complex.sub_im, hReVal, hImVal]
    rfl
  rw [dist_comm] at hdist
  exact hdist.trans_lt ((add_lt_add (hnRe x) (hnIm x)).trans_eq (add_halves ε))

private lemma mul_classicalBernstein_eq_bernsteinBetaPDFReal (n j : ℕ) (x : ℝ) :
    (n + 1 : ℝ) * classicalBernstein n j x = ProbabilityTheory.bernsteinBetaPDFReal n j x := by
  rw [ProbabilityTheory.bernsteinBetaPDFReal_eq_mul_eval_bernsteinPolynomial,
    classicalBernstein_def]

/-- Beta density identification $(n + 1) B_{j, n}(x) = \mathrm{beta}(j + 1, n + 1 - j)(x)$ on
$(0, 1)$ for $j \le n$ (Section 2, lines 215–218). -/
theorem mul_classicalBernstein_eq_betaPDFReal {n j : ℕ} (hj : j ≤ n) {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    (n + 1 : ℝ) * classicalBernstein n j x =
      ProbabilityTheory.betaPDFReal ((j : ℝ) + 1) ((n : ℝ) - (j : ℝ) + 1) x := by
  rw [mul_classicalBernstein_eq_bernsteinBetaPDFReal]
  exact ProbabilityTheory.bernsteinBetaPDFReal_eq_betaPDFReal hj hx

/-- Unit-interval integral normalization $\int_0^1 (n + 1) B_{j, n}(x)\, dx = 1$ for $j \le n$
(Section 2, lines 215–218). -/
theorem intervalIntegral_mul_classicalBernstein_eq_one {n j : ℕ} (hj : j ≤ n) :
    ∫ x in (0 : ℝ)..1, (n + 1 : ℝ) * classicalBernstein n j x = 1 := by
  simp_rw [mul_classicalBernstein_eq_bernsteinBetaPDFReal]
  exact ProbabilityTheory.integral_bernsteinBetaPDFReal_eq_one hj

/-- Singleton probability mass of Mathlib's `ProbabilityTheory.binomial n x` equals
$B_{j, n}(x)$ for all $x \in [0, 1]$ and $j \in \mathbb{N}$ (Section 2, lines 220–231). -/
theorem binomial_real_singleton_eq_classicalBernstein (n j : ℕ) (x : I) :
    (ProbabilityTheory.binomial n x).real {j} = classicalBernstein n j x := by
  rw [ProbabilityTheory.binomial_real_singleton, classicalBernstein_eq_choose]

/-- `PMF` evaluation of `(ProbabilityTheory.binomial n x).toPMF` converted to $\mathbb{R}$
equals $B_{j, n}(x)$ for all $x \in [0, 1]$ and $j \in \mathbb{N}$ (Section 2, lines 220–231). -/
theorem binomial_toPMF_toReal_eq_classicalBernstein (n : ℕ) (x : I) (j : ℕ) :
    ((ProbabilityTheory.binomial n x).toPMF j).toReal = classicalBernstein n j x := by
  rw [MeasureTheory.Measure.toPMF_apply, ← MeasureTheory.measureReal_def,
    binomial_real_singleton_eq_classicalBernstein]

/-- Probabilistic representation $\mathbb{B}_n f(x) = E[f(y_n(x)/n)]$ in terms of the binomial
`PMF` `(ProbabilityTheory.binomial n x).toPMF` (Section 2, line 230). -/
theorem classicalBernsteinOp_eq_binomial_expectation (n : ℕ) (f : ℝ → ℝ) (x : I) :
    classicalBernsteinOp n f x =
      ∑ j : Fin (n + 1),
        f ((j : ℝ) / (n : ℝ)) * ((ProbabilityTheory.binomial n x).toPMF j).toReal := by
  rw [classicalBernsteinOp_def, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [binomial_toPMF_toReal_eq_classicalBernstein]

/-- Integral representation $\mathbb{B}_n f(x) = \int f(k/n)\, d\mathrm{Bin}(n, x)(k)$
(Section 2, line 230). -/
theorem classicalBernsteinOp_eq_integral_binomial (n : ℕ) (f : ℝ → ℝ) (x : I) :
    classicalBernsteinOp n f x =
      ∫ k, f ((k : ℝ) / (n : ℝ)) ∂(ProbabilityTheory.binomial n x) := by
  rw [ProbabilityTheory.integral_binomial, classicalBernsteinOp_def, ← Nat.range_succ_eq_Iic]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_eq_mul, mul_comm, classicalBernstein_eq_choose]

private lemma sum_range_natCast_mul_classicalBernstein (n : ℕ) (x : ℝ) :
    ∑ j ∈ Finset.range (n + 1), (j : ℝ) * classicalBernstein n j x = (n : ℝ) * x := by
  have h := congrArg (Polynomial.eval x) (bernsteinPolynomial.sum_smul ℝ n)
  simp only [nsmul_eq_mul, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_natCast, Polynomial.eval_X, ← classicalBernstein_def] at h
  exact h

/-- Expectation $E\{y_n(x)\} = nx$ of a binomial $b(n, x)$ random variable via its `PMF`
(Section 2, line 222, where the source prints $nt$ as a typographical error for $nx$). -/
theorem binomial_expectation (n : ℕ) (x : I) :
    ∑ j : Fin (n + 1), (j : ℝ) * ((ProbabilityTheory.binomial n x).toPMF j).toReal =
      (n : ℝ) * (x : ℝ) := by
  simp_rw [binomial_toPMF_toReal_eq_classicalBernstein]
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ (j : ℝ) * classicalBernstein n j x)]
  exact sum_range_natCast_mul_classicalBernstein n x

/-- Measure-theoretic expectation $\int k\, d\mathrm{Bin}(n, x)(k) = nx$ (Section 2, line 222,
where the source prints $nt$ as a typographical error for $nx$). -/
theorem integral_binomial_id (n : ℕ) (x : I) :
    ∫ k, (k : ℝ) ∂(ProbabilityTheory.binomial n x) = (n : ℝ) * (x : ℝ) := by
  rw [ProbabilityTheory.integral_binomial, ← Nat.range_succ_eq_Iic]
  have h := sum_range_natCast_mul_classicalBernstein n x
  refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans h
  rw [smul_eq_mul, mul_comm, classicalBernstein_eq_choose]

private lemma sum_range_sub_sq_mul_classicalBernstein (n : ℕ) (x : ℝ) :
    ∑ j ∈ Finset.range (n + 1), ((j : ℝ) - (n : ℝ) * x) ^ 2 * classicalBernstein n j x =
      (n : ℝ) * x * (1 - x) := by
  have h := congrArg (Polynomial.eval x) (bernsteinPolynomial.variance ℝ n)
  simp only [nsmul_eq_mul, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_sub, Polynomial.eval_natCast, Polynomial.eval_one, Polynomial.eval_X,
    ← classicalBernstein_def] at h
  refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans h
  congr 1
  ring

/-- Variance $E\{(y_n(x) - nx)^2\} = nx(1 - x)$ of a binomial $b(n, x)$ random variable via its
`PMF` (Section 2, line 226). -/
theorem binomial_variance (n : ℕ) (x : I) :
    ∑ j : Fin (n + 1),
        ((j : ℝ) - (n : ℝ) * (x : ℝ)) ^ 2 * ((ProbabilityTheory.binomial n x).toPMF j).toReal =
      (n : ℝ) * (x : ℝ) * (1 - (x : ℝ)) := by
  simp_rw [binomial_toPMF_toReal_eq_classicalBernstein]
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ ((j : ℝ) - (n : ℝ) * (x : ℝ)) ^ 2 *
    classicalBernstein n j x)]
  exact sum_range_sub_sq_mul_classicalBernstein n x

/-- Integral form of the binomial variance $\int (k - nx)^2\, d\mathrm{Bin}(n, x)(k) = nx(1 - x)$
(Section 2, line 226). -/
theorem integral_binomial_sq_sub_mean (n : ℕ) (x : I) :
    ∫ k, ((k : ℝ) - (n : ℝ) * (x : ℝ)) ^ 2 ∂(ProbabilityTheory.binomial n x) =
      (n : ℝ) * (x : ℝ) * (1 - (x : ℝ)) := by
  rw [ProbabilityTheory.integral_binomial, ← Nat.range_succ_eq_Iic]
  have h := sum_range_sub_sq_mul_classicalBernstein n x
  refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans h
  rw [smul_eq_mul, mul_comm, classicalBernstein_eq_choose]

/-- Variance $\mathrm{Var}[\mathrm{id}; \mathrm{Bin}(n, x)] = nx(1 - x)$ (Section 2, line 226). -/
theorem variance_binomial_id (n : ℕ) (x : I) :
    ProbabilityTheory.variance (fun k : ℕ ↦ (k : ℝ)) (ProbabilityTheory.binomial n x) =
      (n : ℝ) * (x : ℝ) * (1 - (x : ℝ)) := by
  rw [ProbabilityTheory.variance_eq_integral AEMeasurable.of_discrete, integral_binomial_id]
  exact integral_binomial_sq_sub_mean n x

end ClassicalPreliminaries

/-! ### 2. Section 3 minor completions -/

section Section3Completions

/-- Exponential generating series $F_{k,1}(t, x) = \sum_{n=0}^{\infty} B_{k,n}(x) t^n / n!$
at $q = 1$ (Section 3, line 340). -/
theorem hasSum_classicalBernstein_div_factorial (k : ℕ) (t x : ℝ) :
    HasSum (fun n : ℕ ↦ classicalBernstein n k x * t ^ n / (n.factorial : ℝ))
      (qBernsteinGenFun k 1 t x) := by
  simpa only [qBernsteinType_one_left] using hasSum_qBernsteinType_div_factorial k 1 t x

private lemma qBracket_natCast_eq_qInt {q : ℝ} (hq : 0 ≤ q) (k : ℕ) :
    Real.qBracket q (k : ℝ) = QAnalogue.qInt q k := by
  by_cases hq1 : q = 1
  · subst hq1; simp
  · have h1q : (1 : ℝ) - q ≠ 0 := sub_ne_zero.mpr (Ne.symm hq1)
    rw [Real.qBracket_def, ite_eq_right hq1, Real.rpow_natCast, div_eq_iff h1q, mul_comm]
    exact (QAnalogue.one_sub_mul_qInt q k).symm

private lemma qInt_pos_of_nonneg {q : ℝ} (hq : 0 ≤ q) {n : ℕ} (hn : 1 ≤ n) :
    0 < QAnalogue.qInt q n := by
  rw [QAnalogue.qInt_def]
  have hle : (1 : ℝ) ≤ ∑ i ∈ Finset.range n, q ^ i := by
    simpa only [pow_zero] using
      Finset.single_le_sum (fun i _ ↦ pow_nonneg hq i) (Finset.mem_range.mpr hn)
  linarith

private lemma qInt_le_qInt_of_le {q : ℝ} (hq : 0 ≤ q) {j n : ℕ} (hjn : j ≤ n) :
    QAnalogue.qInt q j ≤ QAnalogue.qInt q n := by
  rw [QAnalogue.qInt_def, QAnalogue.qInt_def]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hjn)
    fun i _ _ ↦ pow_nonneg hq i

/-- The sampling nodes $[j]_q / [n]_q$ of the ($q$-) Bernstein type operator lie in $[0, 1]$
for all $q > 0$ and $0 \le j \le n$ with $1 \le n$ (Section 3, line 478). -/
theorem qBracket_div_qBracket_mem_Icc {q : ℝ} (hq : 0 < q) {j n : ℕ} (hjn : j ≤ n)
    (hn : 1 ≤ n) :
    Real.qBracket q j / Real.qBracket q n ∈ Set.Icc (0 : ℝ) 1 := by
  rw [qBracket_natCast_eq_qInt hq.le j, qBracket_natCast_eq_qInt hq.le n]
  have hden : 0 < QAnalogue.qInt q n := qInt_pos_of_nonneg hq.le hn
  have hnum0 : 0 ≤ QAnalogue.qInt q j := by
    rw [QAnalogue.qInt_def]
    exact Finset.sum_nonneg fun i _ ↦ pow_nonneg hq.le i
  exact ⟨div_nonneg hnum0 hden.le, div_le_one_of_le₀ (qInt_le_qInt_of_le hq.le hjn) hden.le⟩

end Section3Completions

/-! ### 3. Section 6 Phillips $q$-Bernstein shape-preserving and monotonicity properties -/

section PhillipsQBernstein

/-- Phillips $q$-Bernstein basis polynomial
$p_{n, r}(q; x) = \binom{n}{r}_q x^r \prod_{s=0}^{n-r-1} (1 - q^s x)$ (Section 6, line 698). -/
noncomputable def phillipsQBernsteinBasis (n r : ℕ) (q x : ℝ) : ℝ :=
  QAnalogue.qBinom q n r * x ^ r * ∏ s ∈ Finset.range (n - r), (1 - q ^ s * x)

/-- Unapplied definitional unfolding of `phillipsQBernsteinBasis`. -/
theorem phillipsQBernsteinBasis_def (n r : ℕ) (q : ℝ) :
    phillipsQBernsteinBasis n r q = fun x ↦
      QAnalogue.qBinom q n r * x ^ r * ∏ s ∈ Finset.range (n - r), (1 - q ^ s * x) := by
  ext x; rw [phillipsQBernsteinBasis]

/-- Pointwise evaluation of `phillipsQBernsteinBasis`. -/
@[simp]
theorem phillipsQBernsteinBasis_apply (n r : ℕ) (q x : ℝ) :
    phillipsQBernsteinBasis n r q x =
      QAnalogue.qBinom q n r * x ^ r * ∏ s ∈ Finset.range (n - r), (1 - q ^ s * x) := by
  rw [phillipsQBernsteinBasis]

/-- Classical specialization $p_{n, r}(1; x) = B_{r, n}(x)$ at $q = 1$. -/
theorem phillipsQBernsteinBasis_one_left (n r : ℕ) (x : ℝ) :
    phillipsQBernsteinBasis n r 1 x = classicalBernstein n r x := by
  simp [phillipsQBernsteinBasis_apply, classicalBernstein_eq_choose]

/-- Vanishing $p_{n, r}(q; x) = 0$ for $r > n$. -/
theorem phillipsQBernsteinBasis_eq_zero_of_lt {n r : ℕ} (h : n < r) (q x : ℝ) :
    phillipsQBernsteinBasis n r q x = 0 := by
  simp [phillipsQBernsteinBasis_apply, QAnalogue.qBinom_eq_zero_of_lt q h]

/-- Phillips $q$-Bernstein polynomial operator
$\beta_n(f, x) = \sum_{r=0}^n f([r]_q / [n]_q)\, p_{n, r}(q; x)$ (Section 6, line 698). -/
noncomputable def phillipsQBernstein (n : ℕ) (q : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ r ∈ Finset.range (n + 1),
    f (Real.qBracket q r / Real.qBracket q n) * phillipsQBernsteinBasis n r q x

/-- Unapplied definitional unfolding of `phillipsQBernstein`. -/
theorem phillipsQBernstein_def (n : ℕ) (q : ℝ) (f : ℝ → ℝ) :
    phillipsQBernstein n q f = fun x ↦
      ∑ r ∈ Finset.range (n + 1),
        f (Real.qBracket q r / Real.qBracket q n) * phillipsQBernsteinBasis n r q x := by
  ext x; rw [phillipsQBernstein]

/-- Pointwise evaluation of `phillipsQBernstein`. -/
@[simp]
theorem phillipsQBernstein_apply (n : ℕ) (q : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    phillipsQBernstein n q f x =
      ∑ r ∈ Finset.range (n + 1),
        f (Real.qBracket q r / Real.qBracket q n) * phillipsQBernsteinBasis n r q x := by
  rw [phillipsQBernstein]

/-- Classical specialization $\beta_n(f, x)|_{q=1} = \mathbb{B}_n f(x)$ at $q = 1$. -/
theorem phillipsQBernstein_one_left (n : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    phillipsQBernstein n 1 f x = classicalBernsteinOp n f x := by
  simp only [phillipsQBernstein_apply, classicalBernsteinOp_def, Real.qBracket_one_left]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [phillipsQBernsteinBasis_one_left]

private lemma qBinom_nonneg {q : ℝ} (hq : 0 ≤ q) (n r : ℕ) :
    0 ≤ QAnalogue.qBinom q n r := by
  induction n generalizing r with
  | zero => cases r with
    | zero => simp
    | succ r => simp
  | succ n ih => cases r with
    | zero => simp
    | succ r =>
      rw [QAnalogue.qBinom_succ_succ]
      exact add_nonneg (mul_nonneg (pow_nonneg hq _) (ih (r + 1))) (ih r)

/-- Ratio formula $\binom{n}{r}_q = \frac{\prod_{i=0}^{r-1} [n-i]_q}{[r]_q!}$ for $q > 0$ and
$r \le n$ (Section 6, line 708). -/
theorem qBinom_eq_prod_qBracket_div_qFactorial {q : ℝ} (hq : 0 < q) {n r : ℕ} (hrn : r ≤ n) :
    QAnalogue.qBinom q n r =
      (∏ i ∈ Finset.range r, Real.qBracket q ((n - i : ℕ) : ℝ)) / QAnalogue.qFactorial q r := by
  have hfac : QAnalogue.qBinom q n r * QAnalogue.qFactorial q r =
      ∏ i ∈ Finset.range r, QAnalogue.qInt q (n - i) := by
    induction r with
    | zero => simp
    | succ r ih =>
      have hr : r ≤ n := Nat.le_of_succ_le hrn
      have ih' := ih hr
      have hsub : n - r = (n - (r + 1)) + 1 := by omega
      have hmul : QAnalogue.qBinom q n (r + 1) * QAnalogue.qInt q (r + 1) =
          QAnalogue.qInt q (n - r) * QAnalogue.qBinom q n r := by
        have hm := QAnalogue.qBinom_mul_qFactorial_mul_qFactorial q hrn
        have hm0 := QAnalogue.qBinom_mul_qFactorial_mul_qFactorial q hr
        have hf0 : QAnalogue.qFactorial q r ≠ 0 := by
          rw [QAnalogue.qFactorial_def]
          exact Finset.prod_ne_zero_iff.mpr fun i _ ↦
            (qInt_pos_of_nonneg hq.le (Nat.succ_pos i)).ne'
        have hf1 : QAnalogue.qFactorial q (n - (r + 1)) ≠ 0 := by
          rw [QAnalogue.qFactorial_def]
          exact Finset.prod_ne_zero_iff.mpr fun i _ ↦
            (qInt_pos_of_nonneg hq.le (Nat.succ_pos i)).ne'
        rw [QAnalogue.qFactorial_succ] at hm
        rw [hsub, QAnalogue.qFactorial_succ, ← hsub] at hm0
        have heq :
            (QAnalogue.qBinom q n (r + 1) * QAnalogue.qInt q (r + 1)) *
                (QAnalogue.qFactorial q r * QAnalogue.qFactorial q (n - (r + 1))) =
              (QAnalogue.qInt q (n - r) * QAnalogue.qBinom q n r) *
                (QAnalogue.qFactorial q r * QAnalogue.qFactorial q (n - (r + 1))) := by
          calc
            (QAnalogue.qBinom q n (r + 1) * QAnalogue.qInt q (r + 1)) *
                (QAnalogue.qFactorial q r * QAnalogue.qFactorial q (n - (r + 1)))
              = QAnalogue.qBinom q n (r + 1) *
                  (QAnalogue.qFactorial q r * QAnalogue.qInt q (r + 1)) *
                  QAnalogue.qFactorial q (n - (r + 1)) := by ring
            _ = QAnalogue.qFactorial q n := hm
            _ = QAnalogue.qBinom q n r * QAnalogue.qFactorial q r *
                  (QAnalogue.qFactorial q (n - (r + 1)) * QAnalogue.qInt q (n - r)) := hm0.symm
            _ = (QAnalogue.qInt q (n - r) * QAnalogue.qBinom q n r) *
                  (QAnalogue.qFactorial q r * QAnalogue.qFactorial q (n - (r + 1))) := by ring
        exact mul_right_cancel₀ (mul_ne_zero hf0 hf1) heq
      rw [QAnalogue.qFactorial_succ, Finset.prod_range_succ, ← ih']
      calc
        QAnalogue.qBinom q n (r + 1) * (QAnalogue.qFactorial q r * QAnalogue.qInt q (r + 1))
          = (QAnalogue.qBinom q n (r + 1) * QAnalogue.qInt q (r + 1)) *
              QAnalogue.qFactorial q r := by ring
        _ = (QAnalogue.qInt q (n - r) * QAnalogue.qBinom q n r) * QAnalogue.qFactorial q r := by
            rw [hmul]
        _ = QAnalogue.qBinom q n r * QAnalogue.qFactorial q r *
              QAnalogue.qInt q (n - r) := by ring
  have hfr : QAnalogue.qFactorial q r ≠ 0 := by
    rw [QAnalogue.qFactorial_def]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦
      (qInt_pos_of_nonneg hq.le (Nat.succ_pos i)).ne'
  rw [eq_div_iff hfr, hfac]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [qBracket_natCast_eq_qInt hq.le]

/-- Nonnegativity $p_{n, r}(q; x) \ge 0$ for $0 \le q \le 1$ and $x \in [0, 1]$. -/
theorem phillipsQBernsteinBasis_nonneg {n r : ℕ} {q x : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ phillipsQBernsteinBasis n r q x := by
  rw [phillipsQBernsteinBasis_apply]
  refine mul_nonneg (mul_nonneg (qBinom_nonneg hq0 n r) (pow_nonneg hx.1 r)) ?_
  refine Finset.prod_nonneg fun s _ ↦ sub_nonneg.mpr ?_
  have hqs : q ^ s ≤ 1 := pow_le_one₀ hq0 hq1
  calc
    q ^ s * x ≤ 1 * x := mul_le_mul_of_nonneg_right hqs hx.1
    _ = x := one_mul x
    _ ≤ 1 := hx.2

private lemma phillipsQBernsteinBasis_succ_zero (n : ℕ) (q x : ℝ) :
    phillipsQBernsteinBasis (n + 1) 0 q x =
      (1 - q ^ n * x) * phillipsQBernsteinBasis n 0 q x := by
  simp only [phillipsQBernsteinBasis_apply, QAnalogue.qBinom_zero_right, pow_zero, one_mul,
    Nat.sub_zero, Finset.prod_range_succ]
  ring

private lemma phillipsQBernsteinBasis_succ_self (n : ℕ) (q x : ℝ) :
    phillipsQBernsteinBasis (n + 1) (n + 1) q x =
      q ^ (n - n) * x * phillipsQBernsteinBasis n n q x := by
  simp only [phillipsQBernsteinBasis_apply, QAnalogue.qBinom_self, one_mul, Nat.sub_self,
    Finset.range_zero, Finset.prod_empty, mul_one, pow_zero, pow_succ]
  ring

private lemma phillipsQBernsteinBasis_succ_succ_of_lt {n k : ℕ} (hk : k < n) (q x : ℝ) :
    phillipsQBernsteinBasis (n + 1) (k + 1) q x =
      (1 - q ^ (n - (k + 1)) * x) * phillipsQBernsteinBasis n (k + 1) q x +
        q ^ (n - k) * x * phillipsQBernsteinBasis n k q x := by
  have hsub1 : n + 1 - (k + 1) = n - k := Nat.succ_sub_succ n k
  have hsub2 : n - k = (n - (k + 1)) + 1 := by omega
  simp only [phillipsQBernsteinBasis_apply, QAnalogue.qBinom_succ_succ', hsub1]
  rw [add_mul, add_mul]
  congr 1
  · rw [hsub2, Finset.prod_range_succ]
    ring
  · rw [pow_succ']
    ring

/-- Partition of unity $\sum_{r=0}^n p_{n, r}(q; x) = 1$ for all $n \in \mathbb{N}$ and
$q, x \in \mathbb{R}$. -/
theorem sum_phillipsQBernsteinBasis (n : ℕ) (q x : ℝ) :
    ∑ r ∈ Finset.range (n + 1), phillipsQBernsteinBasis n r q x = 1 := by
  induction n with
  | zero => simp [phillipsQBernsteinBasis_apply]
  | succ n ih =>
    let A : ℕ → ℝ := fun r ↦ (1 - q ^ (n - r) * x) * phillipsQBernsteinBasis n r q x
    let B : ℕ → ℝ := fun r ↦ q ^ (n - r) * x * phillipsQBernsteinBasis n r q x
    have hsplit : ∑ r ∈ Finset.range (n + 1), (A r + B r) = 1 := by
      rw [← ih]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp only [A, B]
      ring
    rw [Finset.sum_range_succ, Finset.sum_range_succ', phillipsQBernsteinBasis_succ_zero,
      phillipsQBernsteinBasis_succ_self]
    have hmid :
        ∑ k ∈ Finset.range n, phillipsQBernsteinBasis (n + 1) (k + 1) q x =
          ∑ k ∈ Finset.range n, (A (k + 1) + B k) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      exact phillipsQBernsteinBasis_succ_succ_of_lt (Finset.mem_range.mp hk) q x
    rw [hmid, Finset.sum_add_distrib]
    have hA : (∑ k ∈ Finset.range n, A (k + 1)) + A 0 = ∑ r ∈ Finset.range (n + 1), A r :=
      (Finset.sum_range_succ' A n).symm
    have hB : (∑ k ∈ Finset.range n, B k) + B n = ∑ r ∈ Finset.range (n + 1), B r :=
      (Finset.sum_range_succ B n).symm
    have hAB : (∑ r ∈ Finset.range (n + 1), A r) + (∑ r ∈ Finset.range (n + 1), B r) = 1 := by
      rw [← Finset.sum_add_distrib]
      exact hsplit
    change (∑ k ∈ Finset.range n, A (k + 1)) + (∑ k ∈ Finset.range n, B k) + A 0 + B n = 1
    linarith [hA, hB, hAB]

/-- Linear precision $\sum_{r=0}^n ([r]_q / [n]_q) p_{n, r}(q; x) = x$ for $n \ge 1$ and
$q > 0$. -/
theorem sum_qBracket_div_mul_phillipsQBernsteinBasis {n : ℕ} (hn : 1 ≤ n) {q : ℝ} (hq : 0 < q)
    (x : ℝ) :
    ∑ r ∈ Finset.range (n + 1),
        (Real.qBracket q r / Real.qBracket q n) * phillipsQBernsteinBasis n r q x = x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [Finset.sum_range_succ', Nat.cast_zero, Real.qBracket_zero, zero_div, zero_mul, add_zero]
  have hden : QAnalogue.qInt q (m + 1) ≠ 0 := (qInt_pos_of_nonneg hq.le (Nat.succ_pos m)).ne'
  have hterm : ∀ k ∈ Finset.range (m + 1),
      (Real.qBracket q ((k + 1 : ℕ) : ℝ) / Real.qBracket q ((m + 1 : ℕ) : ℝ)) *
          phillipsQBernsteinBasis (m + 1) (k + 1) q x =
        x * phillipsQBernsteinBasis m k q x := by
    intro k _
    rw [qBracket_natCast_eq_qInt hq.le (k + 1), qBracket_natCast_eq_qInt hq.le (m + 1),
      phillipsQBernsteinBasis_apply, phillipsQBernsteinBasis_apply, Nat.succ_sub_succ]
    have habs : QAnalogue.qBinom q (m + 1) (k + 1) * QAnalogue.qInt q (k + 1) =
        QAnalogue.qInt q (m + 1) * QAnalogue.qBinom q m k :=
      QAnalogue.qBinom_succ_mul_qInt q m k
    calc
      (QAnalogue.qInt q (k + 1) / QAnalogue.qInt q (m + 1)) *
          (QAnalogue.qBinom q (m + 1) (k + 1) * x ^ (k + 1) *
            ∏ s ∈ Finset.range (m - k), (1 - q ^ s * x))
        = (QAnalogue.qBinom q (m + 1) (k + 1) * QAnalogue.qInt q (k + 1)) /
            QAnalogue.qInt q (m + 1) *
            (x ^ (k + 1) * ∏ s ∈ Finset.range (m - k), (1 - q ^ s * x)) := by ring
      _ = (QAnalogue.qInt q (m + 1) * QAnalogue.qBinom q m k) / QAnalogue.qInt q (m + 1) *
            (x ^ (k + 1) * ∏ s ∈ Finset.range (m - k), (1 - q ^ s * x)) := by rw [habs]
      _ = QAnalogue.qBinom q m k * (x * x ^ k * ∏ s ∈ Finset.range (m - k), (1 - q ^ s * x)) := by
          rw [mul_div_cancel_left₀ _ hden, pow_succ']
      _ = x * (QAnalogue.qBinom q m k * x ^ k * ∏ s ∈ Finset.range (m - k), (1 - q ^ s * x)) := by
          ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_phillipsQBernsteinBasis, mul_one]

/-- One-sided convex approximation bound $f(x) \le \beta_n(f, x)$ for convex $f$ on $[0, 1]$,
$n \ge 1$, and $0 < q \le 1$ (Section 6, line 716). -/
theorem le_phillipsQBernstein_of_convexOn {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) f)
    {n : ℕ} (hn : 1 ≤ n) {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    f x ≤ phillipsQBernstein n q f x := by
  have hj := hf.map_sum_le
    (t := Finset.range (n + 1))
    (w := fun r ↦ phillipsQBernsteinBasis n r q x)
    (p := fun r ↦ Real.qBracket q r / Real.qBracket q n)
    (fun r _ ↦ phillipsQBernsteinBasis_nonneg hq0.le hq1 hx)
    (sum_phillipsQBernsteinBasis n q x)
    (fun r hr ↦
      qBracket_div_qBracket_mem_Icc hq0 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)) hn)
  simp only [smul_eq_mul] at hj
  have harg : ∑ r ∈ Finset.range (n + 1),
      phillipsQBernsteinBasis n r q x * (Real.qBracket q r / Real.qBracket q n) = x := by
    calc
      ∑ r ∈ Finset.range (n + 1),
          phillipsQBernsteinBasis n r q x * (Real.qBracket q r / Real.qBracket q n)
        = ∑ r ∈ Finset.range (n + 1),
            (Real.qBracket q r / Real.qBracket q n) * phillipsQBernsteinBasis n r q x := by
          refine Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
      _ = x := sum_qBracket_div_mul_phillipsQBernsteinBasis hn hq0 x
  rw [harg] at hj
  refine hj.trans_eq ?_
  rw [phillipsQBernstein_apply]
  exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _

/-- Monotonicity of Phillips $q$-Bernstein approximations $\beta_n(f, x) \le \beta_{n-1}(f, x)$
for convex functions $f$ on $[0, 1]$, $n \ge 2$, and $0 < q \le 1$ (Section 6, line 694;
Oruc–Tuncer). -/
theorem phillipsQBernstein_antitone {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) f)
    {n : ℕ} (hn : 2 ≤ n) {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    phillipsQBernstein n q f x ≤ phillipsQBernstein (n - 1) q f x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hm : 1 ≤ m := by omega
  rw [Nat.succ_sub_one, Nat.succ_eq_add_one]
  let A : ℕ → ℝ := fun r ↦ (1 - q ^ (m - r) * x) * phillipsQBernsteinBasis m r q x
  let B : ℕ → ℝ := fun r ↦ q ^ (m - r) * x * phillipsQBernsteinBasis m r q x
  have hdenM : QAnalogue.qInt q m ≠ 0 := (qInt_pos_of_nonneg hq0.le hm).ne'
  have hdenS : QAnalogue.qInt q (m + 1) ≠ 0 := (qInt_pos_of_nonneg hq0.le (Nat.succ_pos m)).ne'
  have hqM : Real.qBracket q (m : ℝ) ≠ 0 := by
    rw [qBracket_natCast_eq_qInt hq0.le m]; exact hdenM
  have hqS : Real.qBracket q ((m + 1 : ℕ) : ℝ) ≠ 0 := by
    rw [qBracket_natCast_eq_qInt hq0.le (m + 1)]; exact hdenS
  have hmid : ∀ k ∈ Finset.range m,
      f (Real.qBracket q ((k + 1 : ℕ) : ℝ) / Real.qBracket q ((m + 1 : ℕ) : ℝ)) *
          phillipsQBernsteinBasis (m + 1) (k + 1) q x ≤
        B k * f (Real.qBracket q (k : ℝ) / Real.qBracket q (m : ℝ)) +
          A (k + 1) * f (Real.qBracket q ((k + 1 : ℕ) : ℝ) / Real.qBracket q (m : ℝ)) := by
    intro k hkMem
    have hk : k < m := Finset.mem_range.mp hkMem
    have hsub1 : (m - k) + (k + 1) = m + 1 := by omega
    have hsub2 : (m - k) + k = m := by omega
    have hsub3 : m - k = (m - (k + 1)) + 1 := by omega
    let lam : ℝ := q ^ (m - k) * QAnalogue.qInt q (k + 1) / QAnalogue.qInt q (m + 1)
    let mu : ℝ := QAnalogue.qInt q (m - k) / QAnalogue.qInt q (m + 1)
    have hlam0 : 0 ≤ lam := by
      have h1 : 0 ≤ QAnalogue.qInt q (k + 1) := (qInt_pos_of_nonneg hq0.le (Nat.succ_pos k)).le
      exact div_nonneg (mul_nonneg (pow_nonneg hq0.le _) h1)
        (qInt_pos_of_nonneg hq0.le (by omega)).le
    have hmu0 : 0 ≤ mu :=
      div_nonneg (qInt_pos_of_nonneg hq0.le (by omega)).le
        (qInt_pos_of_nonneg hq0.le (by omega)).le
    have hsum : lam + mu = 1 := by
      have hadd := QAnalogue.qInt_add q (m - k) (k + 1)
      rw [hsub1] at hadd
      dsimp only [lam, mu]
      rw [← add_div, div_eq_one_iff_eq hdenS]
      linarith
    have hp1 : Real.qBracket q (k : ℝ) / Real.qBracket q (m : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
      qBracket_div_qBracket_mem_Icc hq0 (Nat.le_of_lt hk) hm
    have hp2 : Real.qBracket q ((k + 1 : ℕ) : ℝ) / Real.qBracket q (m : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
      qBracket_div_qBracket_mem_Icc hq0 hk hm
    have hpt :
        lam • (Real.qBracket q (k : ℝ) / Real.qBracket q (m : ℝ)) +
            mu • (Real.qBracket q ((k + 1 : ℕ) : ℝ) / Real.qBracket q (m : ℝ)) =
          Real.qBracket q ((k + 1 : ℕ) : ℝ) / Real.qBracket q ((m + 1 : ℕ) : ℝ) := by
      simp only [smul_eq_mul, qBracket_natCast_eq_qInt hq0.le]
      have hadd := QAnalogue.qInt_add q (m - k) k
      rw [hsub2] at hadd
      dsimp only [lam, mu]
      calc
        q ^ (m - k) * QAnalogue.qInt q (k + 1) / QAnalogue.qInt q (m + 1) *
              (QAnalogue.qInt q k / QAnalogue.qInt q m) +
            QAnalogue.qInt q (m - k) / QAnalogue.qInt q (m + 1) *
              (QAnalogue.qInt q (k + 1) / QAnalogue.qInt q m)
          = QAnalogue.qInt q (k + 1) *
              (QAnalogue.qInt q (m - k) + q ^ (m - k) * QAnalogue.qInt q k) /
              (QAnalogue.qInt q (m + 1) * QAnalogue.qInt q m) := by ring
        _ = QAnalogue.qInt q (k + 1) * QAnalogue.qInt q m /
              (QAnalogue.qInt q (m + 1) * QAnalogue.qInt q m) := by rw [← hadd]
        _ = QAnalogue.qInt q (k + 1) / QAnalogue.qInt q (m + 1) := by
            field_simp [hdenM, hdenS]
    have hcvx := hf.2 hp1 hp2 hlam0 hmu0 hsum
    rw [hpt] at hcvx
    simp only [smul_eq_mul] at hcvx
    have hbp : 0 ≤ phillipsQBernsteinBasis (m + 1) (k + 1) q x :=
      phillipsQBernsteinBasis_nonneg hq0.le hq1 hx
    have hmul := mul_le_mul_of_nonneg_right hcvx hbp
    have hleft : lam * phillipsQBernsteinBasis (m + 1) (k + 1) q x = B k := by
      dsimp only [lam, B]
      rw [phillipsQBernsteinBasis_apply, phillipsQBernsteinBasis_apply, Nat.succ_sub_succ]
      have habs := QAnalogue.qBinom_succ_mul_qInt q m k
      calc
        q ^ (m - k) * QAnalogue.qInt q (k + 1) / QAnalogue.qInt q (m + 1) *
            (QAnalogue.qBinom q (m + 1) (k + 1) * x ^ (k + 1) *
              ∏ s ∈ Finset.range (m - k), (1 - q ^ s * x))
          = q ^ (m - k) * (QAnalogue.qBinom q (m + 1) (k + 1) * QAnalogue.qInt q (k + 1)) /
              QAnalogue.qInt q (m + 1) *
              (x ^ (k + 1) * ∏ s ∈ Finset.range (m - k), (1 - q ^ s * x)) := by ring
        _ = q ^ (m - k) * (QAnalogue.qInt q (m + 1) * QAnalogue.qBinom q m k) /
              QAnalogue.qInt q (m + 1) *
              (x ^ (k + 1) * ∏ s ∈ Finset.range (m - k), (1 - q ^ s * x)) := by rw [habs]
        _ = q ^ (m - k) * QAnalogue.qBinom q m k *
              (x * x ^ k * ∏ s ∈ Finset.range (m - k), (1 - q ^ s * x)) := by
            rw [mul_comm (QAnalogue.qInt q (m + 1)), mul_assoc (q ^ (m - k)),
              mul_div_assoc, mul_div_cancel_right₀ _ hdenS, pow_succ']
            ring
        _ = q ^ (m - k) * x *
              (QAnalogue.qBinom q m k * x ^ k * ∏ s ∈ Finset.range (m - k), (1 - q ^ s * x)) := by
            ring
    have hright : mu * phillipsQBernsteinBasis (m + 1) (k + 1) q x = A (k + 1) := by
      dsimp only [mu, A]
      rw [phillipsQBernsteinBasis_apply, phillipsQBernsteinBasis_apply, Nat.succ_sub_succ]
      have habs := QAnalogue.qBinom_mul_qInt_sub q m (k + 1)
      rw [Nat.succ_sub_succ] at habs
      calc
        QAnalogue.qInt q (m - k) / QAnalogue.qInt q (m + 1) *
            (QAnalogue.qBinom q (m + 1) (k + 1) * x ^ (k + 1) *
              ∏ s ∈ Finset.range (m - k), (1 - q ^ s * x))
          = (QAnalogue.qBinom q (m + 1) (k + 1) * QAnalogue.qInt q (m - k)) /
              QAnalogue.qInt q (m + 1) *
              (x ^ (k + 1) * ∏ s ∈ Finset.range (m - k), (1 - q ^ s * x)) := by ring
        _ = (QAnalogue.qInt q (m + 1) * QAnalogue.qBinom q m (k + 1)) /
              QAnalogue.qInt q (m + 1) *
              (x ^ (k + 1) * ∏ s ∈ Finset.range (m - k), (1 - q ^ s * x)) := by rw [habs]
        _ = QAnalogue.qBinom q m (k + 1) * x ^ (k + 1) *
              ((∏ s ∈ Finset.range (m - (k + 1)), (1 - q ^ s * x)) *
                (1 - q ^ (m - (k + 1)) * x)) := by
            rw [mul_div_cancel_left₀ _ hdenS, hsub3, Finset.prod_range_succ, mul_assoc]
        _ = (1 - q ^ (m - (k + 1)) * x) *
              (QAnalogue.qBinom q m (k + 1) * x ^ (k + 1) *
                ∏ s ∈ Finset.range (m - (k + 1)), (1 - q ^ s * x)) := by ring
    calc
      f (Real.qBracket q ((k + 1 : ℕ) : ℝ) / Real.qBracket q ((m + 1 : ℕ) : ℝ)) *
          phillipsQBernsteinBasis (m + 1) (k + 1) q x
        ≤ (lam * f (Real.qBracket q (k : ℝ) / Real.qBracket q (m : ℝ)) +
              mu * f (Real.qBracket q ((k + 1 : ℕ) : ℝ) / Real.qBracket q (m : ℝ))) *
            phillipsQBernsteinBasis (m + 1) (k + 1) q x := hmul
      _ = (lam * phillipsQBernsteinBasis (m + 1) (k + 1) q x) *
              f (Real.qBracket q (k : ℝ) / Real.qBracket q (m : ℝ)) +
            (mu * phillipsQBernsteinBasis (m + 1) (k + 1) q x) *
              f (Real.qBracket q ((k + 1 : ℕ) : ℝ) / Real.qBracket q (m : ℝ)) := by ring
      _ = B k * f (Real.qBracket q (k : ℝ) / Real.qBracket q (m : ℝ)) +
            A (k + 1) * f (Real.qBracket q ((k + 1 : ℕ) : ℝ) / Real.qBracket q (m : ℝ)) := by
          rw [hleft, hright]
  have h0 :
      f (Real.qBracket q ((0 : ℕ) : ℝ) / Real.qBracket q ((m + 1 : ℕ) : ℝ)) *
          phillipsQBernsteinBasis (m + 1) 0 q x =
        A 0 * f (Real.qBracket q ((0 : ℕ) : ℝ) / Real.qBracket q (m : ℝ)) := by
    dsimp only [A]
    rw [Nat.cast_zero, Real.qBracket_zero, zero_div, zero_div,
      phillipsQBernsteinBasis_succ_zero, Nat.sub_zero]
    ring
  have hlast :
      f (Real.qBracket q ((m + 1 : ℕ) : ℝ) / Real.qBracket q ((m + 1 : ℕ) : ℝ)) *
          phillipsQBernsteinBasis (m + 1) (m + 1) q x =
        B m * f (Real.qBracket q (m : ℝ) / Real.qBracket q (m : ℝ)) := by
    dsimp only [B]
    rw [div_self hqS, div_self hqM, phillipsQBernsteinBasis_succ_self]
    ring
  rw [phillipsQBernstein_apply, phillipsQBernstein_apply,
    Finset.sum_range_succ, Finset.sum_range_succ']
  have hsum_mid :
      ∑ k ∈ Finset.range m,
          f (Real.qBracket q ((k + 1 : ℕ) : ℝ) / Real.qBracket q ((m + 1 : ℕ) : ℝ)) *
            phillipsQBernsteinBasis (m + 1) (k + 1) q x ≤
        ∑ k ∈ Finset.range m,
          (B k * f (Real.qBracket q (k : ℝ) / Real.qBracket q (m : ℝ)) +
            A (k + 1) * f (Real.qBracket q ((k + 1 : ℕ) : ℝ) / Real.qBracket q (m : ℝ))) :=
    Finset.sum_le_sum hmid
  have hrhs :
      ∑ r ∈ Finset.range (m + 1),
          f (Real.qBracket q (r : ℝ) / Real.qBracket q (m : ℝ)) *
            phillipsQBernsteinBasis m r q x =
        A 0 * f (Real.qBracket q ((0 : ℕ) : ℝ) / Real.qBracket q (m : ℝ)) +
          (∑ k ∈ Finset.range m,
            (B k * f (Real.qBracket q (k : ℝ) / Real.qBracket q (m : ℝ)) +
              A (k + 1) * f (Real.qBracket q ((k + 1 : ℕ) : ℝ) / Real.qBracket q (m : ℝ)))) +
          B m * f (Real.qBracket q (m : ℝ) / Real.qBracket q (m : ℝ)) := by
    have hAB : ∀ r : ℕ,
        f (Real.qBracket q (r : ℝ) / Real.qBracket q (m : ℝ)) * phillipsQBernsteinBasis m r q x =
          A r * f (Real.qBracket q (r : ℝ) / Real.qBracket q (m : ℝ)) +
            B r * f (Real.qBracket q (r : ℝ) / Real.qBracket q (m : ℝ)) := fun r ↦ by
      simp only [A, B]; ring
    simp_rw [hAB, Finset.sum_add_distrib]
    rw [Finset.sum_range_succ'
        (fun r ↦ A r * f (Real.qBracket q (r : ℝ) / Real.qBracket q (m : ℝ))) m,
      Finset.sum_range_succ
        (fun r ↦ B r * f (Real.qBracket q (r : ℝ) / Real.qBracket q (m : ℝ))) m]
    ring
  rw [hrhs, h0, hlast]
  linarith

end PhillipsQBernstein

end Papers.arxiv_1001_3400
