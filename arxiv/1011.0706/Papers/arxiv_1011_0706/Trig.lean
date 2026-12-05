module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexandru Popa, "Uniform Model of Geometric Spaces", arXiv:1011.0706v1,
https://arxiv.org/abs/1011.0706v1. Original paper copyright (c) 2010 Alexandru Popa, licensed under
CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import TauCeti.Analysis.SpecialFunctions.Trigonometric.Curvature.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Generalized Cayley-Klein Trigonometric Functions

This module formalizes the curvature-parametrized trigonometric power series $C(k, x)$, $S(k, x)$,
and $T(k, x) = S(k, x) / C(k, x)$ for arbitrary real curvature parameter $k \in \mathbb{R}$ and
argument $x \in \mathbb{R}$, proves their unconditional summability and agreement with the
constant-curvature model functions `TauCeti.curvatureCosine` and `TauCeti.curvatureSine`, records
their specializations at $k \in \{1, 0, -1\}$ (`cos`/`sin`/`tan`, `1`/`x`/`x`, and
`cosh`/`sinh`/`tanh`), and establishes the generalized Pythagorean and angle-addition/subtraction
identities.

## Main declarations

* `Papers.arxiv_1011_0706.ckCosSeries`: power-series generalized cosine
  $\sum_{i=0}^\infty (-k)^i x^{2i} / (2i)!$.
* `Papers.arxiv_1011_0706.ckSinSeries`: power-series generalized sine
  $\sum_{i=0}^\infty (-k)^i x^{2i+1} / (2i+1)!$.
* `Papers.arxiv_1011_0706.ckTanSeries`: power-series generalized tangent `ckSinSeries k x /
  ckCosSeries k x`.
* `Papers.arxiv_1011_0706.ckTan`: generalized tangent
  `TauCeti.curvatureSine k x / TauCeti.curvatureCosine k x`.
* `Papers.arxiv_1011_0706.hasSum_curvatureCosine`,
  `Papers.arxiv_1011_0706.hasSum_curvatureSine`,
  `Papers.arxiv_1011_0706.summable_ckCosSeries`, `Papers.arxiv_1011_0706.summable_ckSinSeries`,
  `Papers.arxiv_1011_0706.hasSum_ckCosSeries`, `Papers.arxiv_1011_0706.hasSum_ckSinSeries`:
  unconditional convergence of
  the generalized cosine and sine power series for all $k, x \in \mathbb{R}$.
* `Papers.arxiv_1011_0706.ckCosSeries_eq_curvatureCosine`,
  `Papers.arxiv_1011_0706.ckSinSeries_eq_curvatureSine`,
  `Papers.arxiv_1011_0706.ckTanSeries_eq_ckTan`: equivalence between the power-series
  definitions and
  `TauCeti.curvatureCosine`, `TauCeti.curvatureSine`, and `ckTan`.
* `Papers.arxiv_1011_0706.ckCosSeries_one`, `Papers.arxiv_1011_0706.ckCosSeries_zero`,
  `Papers.arxiv_1011_0706.ckCosSeries_neg_one`, `Papers.arxiv_1011_0706.ckSinSeries_one`,
  `Papers.arxiv_1011_0706.ckSinSeries_zero`, `Papers.arxiv_1011_0706.ckSinSeries_neg_one`,
  `Papers.arxiv_1011_0706.ckTan_one`,
  `Papers.arxiv_1011_0706.ckTan_zero`, `Papers.arxiv_1011_0706.ckTan_neg_one`,
  `Papers.arxiv_1011_0706.curvatureCosine_one`,
  `Papers.arxiv_1011_0706.curvatureCosine_zero`,
  `Papers.arxiv_1011_0706.curvatureCosine_neg_one`,
  `Papers.arxiv_1011_0706.curvatureSine_one`, `Papers.arxiv_1011_0706.curvatureSine_zero`,
  `Papers.arxiv_1011_0706.curvatureSine_neg_one`: elliptic ($k = 1$), parabolic ($k = 0$), and
  hyperbolic
  ($k = -1$) specializations.
* `Papers.arxiv_1011_0706.ckCos_sq_add_mul_ckSin_sq`,
  `Papers.arxiv_1011_0706.one_add_mul_ckTan_sq`,
  `Papers.arxiv_1011_0706.curvatureCosine_sq_eq`,
  `Papers.arxiv_1011_0706.curvatureSine_sq_eq`: generalized Pythagorean
  and secant-tangent identities.
* `Papers.arxiv_1011_0706.curvatureCosine_add`, `Papers.arxiv_1011_0706.curvatureSine_add`,
  `Papers.arxiv_1011_0706.curvatureCosine_sub`, `Papers.arxiv_1011_0706.curvatureSine_sub`,
  `Papers.arxiv_1011_0706.ckTan_neg`,
  `Papers.arxiv_1011_0706.ckTan_add`, `Papers.arxiv_1011_0706.ckTan_sub`: parity, addition,
  and subtraction formulas.
* `Papers.arxiv_1011_0706.hasDerivAt_ckTan`, `Papers.arxiv_1011_0706.deriv_ckTan`: derivative
  of `ckTan` on its regular
  domain.

## Source correspondence

* Section 1, Equations (5)–(7) (`main.tex`, lines 94–99): `Papers.arxiv_1011_0706.ckCosSeries`,
  `Papers.arxiv_1011_0706.ckSinSeries`, `Papers.arxiv_1011_0706.ckTanSeries`,
  `Papers.arxiv_1011_0706.ckTan`,
  `Papers.arxiv_1011_0706.ckCosSeries_eq_curvatureCosine`,
  `Papers.arxiv_1011_0706.ckSinSeries_eq_curvatureSine`,
  `Papers.arxiv_1011_0706.ckTanSeries_eq_ckTan`.
* Section 1, piecewise formulas for $k \in \{1, 0, -1\}$ (`main.tex`, lines 100–120):
  `Papers.arxiv_1011_0706.ckCosSeries_one`, `Papers.arxiv_1011_0706.ckCosSeries_zero`,
  `Papers.arxiv_1011_0706.ckCosSeries_neg_one`,
  `Papers.arxiv_1011_0706.ckSinSeries_one`, `Papers.arxiv_1011_0706.ckSinSeries_zero`,
  `Papers.arxiv_1011_0706.ckSinSeries_neg_one`,
  `Papers.arxiv_1011_0706.ckTan_one`, `Papers.arxiv_1011_0706.ckTan_zero`,
  `Papers.arxiv_1011_0706.ckTan_neg_one`.
-/

public section

noncomputable section

namespace Papers.arxiv_1011_0706

/-! ### Power-series definitions -/

/-- Power-series generalized cosine $\sum_{i=0}^\infty (-k)^i x^{2i} / (2i)!$ for real curvature
parameter `k` and argument `x`. -/
def ckCosSeries (k x : ℝ) : ℝ :=
  ∑' i : ℕ, (-k) ^ i * x ^ (2 * i) / ((2 * i).factorial : ℝ)

/-- Power-series generalized sine $\sum_{i=0}^\infty (-k)^i x^{2i+1} / (2i+1)!$ for real curvature
parameter `k` and argument `x`. -/
def ckSinSeries (k x : ℝ) : ℝ :=
  ∑' i : ℕ, (-k) ^ i * x ^ (2 * i + 1) / ((2 * i + 1).factorial : ℝ)

/-- Power-series generalized tangent `ckSinSeries k x / ckCosSeries k x`. -/
def ckTanSeries (k x : ℝ) : ℝ :=
  ckSinSeries k x / ckCosSeries k x

/-- Generalized tangent defined as the ratio of `TauCeti.curvatureSine` to
`TauCeti.curvatureCosine`. -/
def ckTan (k x : ℝ) : ℝ :=
  TauCeti.curvatureSine k x / TauCeti.curvatureCosine k x

/-- Explicit power-series expansion of `ckCosSeries`. -/
theorem ckCosSeries_def (k x : ℝ) :
    ckCosSeries k x = ∑' i : ℕ, (-k) ^ i * x ^ (2 * i) / ((2 * i).factorial : ℝ) := by
  rfl

/-- Explicit power-series expansion of `ckSinSeries`. -/
theorem ckSinSeries_def (k x : ℝ) :
    ckSinSeries k x = ∑' i : ℕ, (-k) ^ i * x ^ (2 * i + 1) / ((2 * i + 1).factorial : ℝ) := by
  rfl

/-- Explicit quotient formula for `ckTanSeries`. -/
theorem ckTanSeries_def (k x : ℝ) :
    ckTanSeries k x = ckSinSeries k x / ckCosSeries k x := by
  rfl

/-- Explicit quotient formula for `ckTan`. -/
theorem ckTan_def (k x : ℝ) :
    ckTan k x = TauCeti.curvatureSine k x / TauCeti.curvatureCosine k x := by
  rfl

/-! ### Convergence and equivalence with constant-curvature model functions -/

private lemma cos_term_of_nonneg {a : ℝ} (ha : 0 ≤ a) (x : ℝ) (i : ℕ) :
    (√a * x) ^ (2 * i) = a ^ i * x ^ (2 * i) := by
  rw [mul_pow, pow_mul, Real.sq_sqrt ha]

private lemma sin_term_of_pos {a : ℝ} (ha : 0 < a) (x : ℝ) (i : ℕ) :
    (√a * x) ^ (2 * i + 1) / ((2 * i + 1).factorial : ℝ) / √a =
      a ^ i * x ^ (2 * i + 1) / ((2 * i + 1).factorial : ℝ) := by
  have hs : √a ≠ 0 := (Real.sqrt_pos.2 ha).ne'
  rw [mul_pow, pow_succ, pow_mul, Real.sq_sqrt ha.le]
  field_simp [hs]

/-- For every real curvature parameter `k` and argument `x`, the generalized cosine series sums to
`TauCeti.curvatureCosine k x`. -/
theorem hasSum_curvatureCosine (k x : ℝ) :
    HasSum (fun i : ℕ ↦ (-k) ^ i * x ^ (2 * i) / ((2 * i).factorial : ℝ))
      (TauCeti.curvatureCosine k x) := by
  rcases lt_trichotomy 0 k with hk | rfl | hk
  · rw [TauCeti.curvatureCosine_of_pos hk]
    refine (Real.hasSum_cos (√k * x)).congr_fun fun i ↦ ?_
    rw [cos_term_of_nonneg hk.le, ← mul_assoc, ← mul_pow, neg_one_mul]
  · rw [TauCeti.curvatureCosine_zero_left]
    simpa using hasSum_single
      (f := fun i : ℕ ↦ (-(0 : ℝ)) ^ i * x ^ (2 * i) / ((2 * i).factorial : ℝ)) 0
      fun i hi ↦ by simp [zero_pow hi]
  · rw [TauCeti.curvatureCosine_of_neg hk]
    refine (Real.hasSum_cosh (√(-k) * x)).congr_fun fun i ↦ ?_
    rw [cos_term_of_nonneg (neg_nonneg.2 hk.le)]

/-- For every real curvature parameter `k` and argument `x`, the generalized sine series sums to
`TauCeti.curvatureSine k x`. -/
theorem hasSum_curvatureSine (k x : ℝ) :
    HasSum (fun i : ℕ ↦ (-k) ^ i * x ^ (2 * i + 1) / ((2 * i + 1).factorial : ℝ))
      (TauCeti.curvatureSine k x) := by
  rcases lt_trichotomy 0 k with hk | rfl | hk
  · rw [TauCeti.curvatureSine_of_pos hk]
    refine ((Real.hasSum_sin (√k * x)).div_const (√k)).congr_fun fun i ↦ ?_
    symm
    rw [mul_div_assoc, mul_div_assoc, sin_term_of_pos hk x i, ← mul_div_assoc, ← mul_assoc,
      ← mul_pow, neg_one_mul]
  · rw [TauCeti.curvatureSine_zero_left]
    simpa using hasSum_single
      (f := fun i : ℕ ↦ (-(0 : ℝ)) ^ i * x ^ (2 * i + 1) / ((2 * i + 1).factorial : ℝ)) 0
      fun i hi ↦ by simp [zero_pow hi]
  · rw [TauCeti.curvatureSine_of_neg hk]
    refine ((Real.hasSum_sinh (√(-k) * x)).div_const (√(-k))).congr_fun fun i ↦ ?_
    exact (sin_term_of_pos (neg_pos.2 hk) x i).symm

/-- The generalized cosine power series is unconditionally summable for all `k x : ℝ`. -/
theorem summable_ckCosSeries (k x : ℝ) :
    Summable (fun i : ℕ ↦ (-k) ^ i * x ^ (2 * i) / ((2 * i).factorial : ℝ)) :=
  (hasSum_curvatureCosine k x).summable

/-- The generalized sine power series is unconditionally summable for all `k x : ℝ`. -/
theorem summable_ckSinSeries (k x : ℝ) :
    Summable (fun i : ℕ ↦ (-k) ^ i * x ^ (2 * i + 1) / ((2 * i + 1).factorial : ℝ)) :=
  (hasSum_curvatureSine k x).summable

/-- The power-series generalized cosine agrees with `TauCeti.curvatureCosine` for all `k x : ℝ`. -/
theorem ckCosSeries_eq_curvatureCosine (k x : ℝ) :
    ckCosSeries k x = TauCeti.curvatureCosine k x :=
  (hasSum_curvatureCosine k x).tsum_eq

/-- The power-series generalized sine agrees with `TauCeti.curvatureSine` for all `k x : ℝ`. -/
theorem ckSinSeries_eq_curvatureSine (k x : ℝ) :
    ckSinSeries k x = TauCeti.curvatureSine k x :=
  (hasSum_curvatureSine k x).tsum_eq

/-- The generalized cosine power series has sum `ckCosSeries k x` for all `k x : ℝ`. -/
theorem hasSum_ckCosSeries (k x : ℝ) :
    HasSum (fun i : ℕ ↦ (-k) ^ i * x ^ (2 * i) / ((2 * i).factorial : ℝ)) (ckCosSeries k x) :=
  ckCosSeries_eq_curvatureCosine k x ▸ hasSum_curvatureCosine k x

/-- The generalized sine power series has sum `ckSinSeries k x` for all `k x : ℝ`. -/
theorem hasSum_ckSinSeries (k x : ℝ) :
    HasSum (fun i : ℕ ↦ (-k) ^ i * x ^ (2 * i + 1) / ((2 * i + 1).factorial : ℝ))
      (ckSinSeries k x) :=
  ckSinSeries_eq_curvatureSine k x ▸ hasSum_curvatureSine k x

/-- The power-series generalized tangent agrees with `ckTan` for all `k x : ℝ`. -/
theorem ckTanSeries_eq_ckTan (k x : ℝ) :
    ckTanSeries k x = ckTan k x := by
  rw [ckTanSeries_def, ckTan_def, ckCosSeries_eq_curvatureCosine, ckSinSeries_eq_curvatureSine]

/-! ### Piecewise specializations at `k = 1, 0, -1` -/

/-- At curvature `k = 1`, `TauCeti.curvatureCosine 1 x` equals `Real.cos x`. -/
theorem curvatureCosine_one (x : ℝ) : TauCeti.curvatureCosine 1 x = Real.cos x := by
  rw [TauCeti.curvatureCosine_of_pos one_pos, Real.sqrt_one, one_mul]

/-- At curvature `k = 0`, `TauCeti.curvatureCosine 0 x` equals `1`. -/
theorem curvatureCosine_zero (x : ℝ) : TauCeti.curvatureCosine 0 x = 1 :=
  TauCeti.curvatureCosine_zero_left x

/-- At curvature `k = -1`, `TauCeti.curvatureCosine (-1) x` equals `Real.cosh x`. -/
theorem curvatureCosine_neg_one (x : ℝ) : TauCeti.curvatureCosine (-1) x = Real.cosh x := by
  rw [TauCeti.curvatureCosine_of_neg neg_one_lt_zero, neg_neg, Real.sqrt_one, one_mul]

/-- At curvature `k = 1`, `TauCeti.curvatureSine 1 x` equals `Real.sin x`. -/
theorem curvatureSine_one (x : ℝ) : TauCeti.curvatureSine 1 x = Real.sin x := by
  rw [TauCeti.curvatureSine_of_pos one_pos, Real.sqrt_one, one_mul, div_one]

/-- At curvature `k = 0`, `TauCeti.curvatureSine 0 x` equals `x`. -/
theorem curvatureSine_zero (x : ℝ) : TauCeti.curvatureSine 0 x = x :=
  TauCeti.curvatureSine_zero_left x

/-- At curvature `k = -1`, `TauCeti.curvatureSine (-1) x` equals `Real.sinh x`. -/
theorem curvatureSine_neg_one (x : ℝ) : TauCeti.curvatureSine (-1) x = Real.sinh x := by
  rw [TauCeti.curvatureSine_of_neg neg_one_lt_zero, neg_neg, Real.sqrt_one, one_mul, div_one]

scoped[Papers.arxiv_1011_0706] attribute [simp, grind =]
  curvatureCosine_one curvatureCosine_neg_one curvatureSine_one curvatureSine_neg_one

/-- At curvature `k = 1`, `ckCosSeries 1 x` equals `Real.cos x`. -/
@[simp, grind =]
theorem ckCosSeries_one (x : ℝ) : ckCosSeries 1 x = Real.cos x := by
  rw [ckCosSeries_eq_curvatureCosine, curvatureCosine_one]

/-- At curvature `k = 0`, `ckCosSeries 0 x` equals `1`. -/
@[simp, grind =]
theorem ckCosSeries_zero (x : ℝ) : ckCosSeries 0 x = 1 := by
  rw [ckCosSeries_eq_curvatureCosine, TauCeti.curvatureCosine_zero_left]

/-- At curvature `k = -1`, `ckCosSeries (-1) x` equals `Real.cosh x`. -/
@[simp, grind =]
theorem ckCosSeries_neg_one (x : ℝ) : ckCosSeries (-1) x = Real.cosh x := by
  rw [ckCosSeries_eq_curvatureCosine, curvatureCosine_neg_one]

/-- At curvature `k = 1`, `ckSinSeries 1 x` equals `Real.sin x`. -/
@[simp, grind =]
theorem ckSinSeries_one (x : ℝ) : ckSinSeries 1 x = Real.sin x := by
  rw [ckSinSeries_eq_curvatureSine, curvatureSine_one]

/-- At curvature `k = 0`, `ckSinSeries 0 x` equals `x`. -/
@[simp, grind =]
theorem ckSinSeries_zero (x : ℝ) : ckSinSeries 0 x = x := by
  rw [ckSinSeries_eq_curvatureSine, TauCeti.curvatureSine_zero_left]

/-- At curvature `k = -1`, `ckSinSeries (-1) x` equals `Real.sinh x`. -/
@[simp, grind =]
theorem ckSinSeries_neg_one (x : ℝ) : ckSinSeries (-1) x = Real.sinh x := by
  rw [ckSinSeries_eq_curvatureSine, curvatureSine_neg_one]

/-- At curvature `k = 1`, `ckTan 1 x` equals `Real.tan x`. -/
@[simp, grind =]
theorem ckTan_one (x : ℝ) : ckTan 1 x = Real.tan x := by
  rw [ckTan_def, curvatureSine_one, curvatureCosine_one, Real.tan_eq_sin_div_cos]

/-- At curvature `k = 0`, `ckTan 0 x` equals `x`. -/
@[simp, grind =]
theorem ckTan_zero (x : ℝ) : ckTan 0 x = x := by
  rw [ckTan_def, TauCeti.curvatureSine_zero_left, TauCeti.curvatureCosine_zero_left, div_one]

/-- At curvature `k = -1`, `ckTan (-1) x` equals `Real.tanh x`. -/
@[simp, grind =]
theorem ckTan_neg_one (x : ℝ) : ckTan (-1) x = Real.tanh x := by
  rw [ckTan_def, curvatureSine_neg_one, curvatureCosine_neg_one, Real.tanh_eq_sinh_div_cosh]

/-- In positive curvature `0 < k`, `ckTan k x` is the rescaled tangent `Real.tan (√k * x) / √k`. -/
theorem ckTan_of_pos {k : ℝ} (hk : 0 < k) (x : ℝ) :
    ckTan k x = Real.tan (√k * x) / √k := by
  rw [ckTan_def, TauCeti.curvatureSine_of_pos hk, TauCeti.curvatureCosine_of_pos hk,
    Real.tan_eq_sin_div_cos, div_right_comm]

/-- In negative curvature `k < 0`, `ckTan k x` is the rescaled hyperbolic tangent
`Real.tanh (√(-k) * x) / √(-k)`. -/
theorem ckTan_of_neg {k : ℝ} (hk : k < 0) (x : ℝ) :
    ckTan k x = Real.tanh (√(-k) * x) / √(-k) := by
  rw [ckTan_def, TauCeti.curvatureSine_of_neg hk, TauCeti.curvatureCosine_of_neg hk,
    Real.tanh_eq_sinh_div_cosh, div_right_comm]

/-- At `x = 0`, `ckCosSeries k 0 = 1`. -/
@[simp, grind =]
theorem ckCosSeries_zero_right (k : ℝ) : ckCosSeries k 0 = 1 := by
  rw [ckCosSeries_eq_curvatureCosine, TauCeti.curvatureCosine_zero_right]

/-- At `x = 0`, `ckSinSeries k 0 = 0`. -/
@[simp, grind =]
theorem ckSinSeries_zero_right (k : ℝ) : ckSinSeries k 0 = 0 := by
  rw [ckSinSeries_eq_curvatureSine, TauCeti.curvatureSine_zero_right]

/-- At `x = 0`, `ckTan k 0 = 0`. -/
@[simp, grind =]
theorem ckTan_zero_right (k : ℝ) : ckTan k 0 = 0 := by
  rw [ckTan_def, TauCeti.curvatureSine_zero_right, zero_div]

/-- At `x = 0`, `ckTanSeries k 0 = 0`. -/
@[simp, grind =]
theorem ckTanSeries_zero_right (k : ℝ) : ckTanSeries k 0 = 0 := by
  rw [ckTanSeries_eq_ckTan, ckTan_zero_right]

/-- At curvature `k = 1`, `ckTanSeries 1 x` equals `Real.tan x`. -/
@[simp, grind =]
theorem ckTanSeries_one (x : ℝ) : ckTanSeries 1 x = Real.tan x := by
  rw [ckTanSeries_eq_ckTan, ckTan_one]

/-- At curvature `k = 0`, `ckTanSeries 0 x` equals `x`. -/
@[simp, grind =]
theorem ckTanSeries_zero (x : ℝ) : ckTanSeries 0 x = x := by
  rw [ckTanSeries_eq_ckTan, ckTan_zero]

/-- At curvature `k = -1`, `ckTanSeries (-1) x` equals `Real.tanh x`. -/
@[simp, grind =]
theorem ckTanSeries_neg_one (x : ℝ) : ckTanSeries (-1) x = Real.tanh x := by
  rw [ckTanSeries_eq_ckTan, ckTan_neg_one]

/-! ### Generalized Pythagorean, parity, and addition identities -/

/-- Evenness of `ckCosSeries` in the angle/distance argument. -/
@[simp, grind =]
theorem ckCosSeries_neg (k x : ℝ) : ckCosSeries k (-x) = ckCosSeries k x := by
  rw [ckCosSeries_eq_curvatureCosine, ckCosSeries_eq_curvatureCosine,
    TauCeti.curvatureCosine_neg]

/-- Oddness of `ckSinSeries` in the angle/distance argument. -/
@[simp, grind =]
theorem ckSinSeries_neg (k x : ℝ) : ckSinSeries k (-x) = -ckSinSeries k x := by
  rw [ckSinSeries_eq_curvatureSine, ckSinSeries_eq_curvatureSine,
    TauCeti.curvatureSine_neg]

/-- Oddness of `ckTan` in the angle/distance argument. -/
@[simp, grind =]
theorem ckTan_neg (k x : ℝ) : ckTan k (-x) = -ckTan k x := by
  rw [ckTan_def, ckTan_def, TauCeti.curvatureSine_neg, TauCeti.curvatureCosine_neg, neg_div]

/-- Oddness of `ckTanSeries` in the angle/distance argument. -/
@[simp, grind =]
theorem ckTanSeries_neg (k x : ℝ) : ckTanSeries k (-x) = -ckTanSeries k x := by
  rw [ckTanSeries_eq_ckTan, ckTanSeries_eq_ckTan, ckTan_neg]

/-- Generalized Pythagorean identity $C(k, x)^2 + k S(k, x)^2 = 1$ for all `k x : ℝ`. -/
theorem ckCos_sq_add_mul_ckSin_sq (k x : ℝ) :
    TauCeti.curvatureCosine k x ^ 2 + k * TauCeti.curvatureSine k x ^ 2 = 1 :=
  TauCeti.curvatureCosine_sq_add_mul_curvatureSine_sq k x

/-- Generalized secant-tangent identity $1 + k T(k, x)^2 = C(k, x)^{-2}$ wherever
`TauCeti.curvatureCosine k x ≠ 0`. -/
theorem one_add_mul_ckTan_sq {k x : ℝ} (hc : TauCeti.curvatureCosine k x ≠ 0) :
    1 + k * ckTan k x ^ 2 = (TauCeti.curvatureCosine k x ^ 2)⁻¹ := by
  rw [ckTan_def, div_pow]
  have hc2 : TauCeti.curvatureCosine k x ^ 2 ≠ 0 := pow_ne_zero 2 hc
  rw [← one_div]
  field_simp [hc2]
  exact ckCos_sq_add_mul_ckSin_sq k x

/-- Expression of $C(k, x)^2$ in terms of $T(k, x)^2$ wherever
`TauCeti.curvatureCosine k x ≠ 0`. -/
theorem curvatureCosine_sq_eq {k x : ℝ} (hc : TauCeti.curvatureCosine k x ≠ 0) :
    TauCeti.curvatureCosine k x ^ 2 = (1 + k * ckTan k x ^ 2)⁻¹ := by
  rw [one_add_mul_ckTan_sq hc, inv_inv]

/-- Expression of $S(k, x)^2$ in terms of $T(k, x)^2$ wherever
`TauCeti.curvatureCosine k x ≠ 0`. -/
theorem curvatureSine_sq_eq {k x : ℝ} (hc : TauCeti.curvatureCosine k x ≠ 0) :
    TauCeti.curvatureSine k x ^ 2 = ckTan k x ^ 2 / (1 + k * ckTan k x ^ 2) := by
  have htan : TauCeti.curvatureSine k x = ckTan k x * TauCeti.curvatureCosine k x := by
    rw [ckTan_def, div_mul_cancel₀ _ hc]
  rw [htan, mul_pow, curvatureCosine_sq_eq hc, div_eq_mul_inv]

/-- Generalized cosine addition formula
$C(k, x + y) = C(k, x) C(k, y) - k S(k, x) S(k, y)$ for all `k x y : ℝ`. -/
theorem curvatureCosine_add (k x y : ℝ) :
    TauCeti.curvatureCosine k (x + y) =
      TauCeti.curvatureCosine k x * TauCeti.curvatureCosine k y -
        k * TauCeti.curvatureSine k x * TauCeti.curvatureSine k y := by
  rcases lt_trichotomy 0 k with hk | rfl | hk
  · rw [TauCeti.curvatureCosine_of_pos hk, TauCeti.curvatureCosine_of_pos hk,
      TauCeti.curvatureCosine_of_pos hk, TauCeti.curvatureSine_of_pos hk,
      TauCeti.curvatureSine_of_pos hk, mul_add, Real.cos_add]
    have hs : √k ≠ 0 := (Real.sqrt_pos.2 hk).ne'
    have hsq : √k ^ 2 = k := Real.sq_sqrt hk.le
    field_simp [hs]
    linear_combination -Real.sin (√k * x) * Real.sin (√k * y) * hsq
  · simp
  · rw [TauCeti.curvatureCosine_of_neg hk, TauCeti.curvatureCosine_of_neg hk,
      TauCeti.curvatureCosine_of_neg hk, TauCeti.curvatureSine_of_neg hk,
      TauCeti.curvatureSine_of_neg hk, mul_add, Real.cosh_add]
    have hs : √(-k) ≠ 0 := (Real.sqrt_pos.2 (neg_pos.2 hk)).ne'
    have hsq : √(-k) ^ 2 = -k := Real.sq_sqrt (neg_nonneg.2 hk.le)
    field_simp [hs]
    linear_combination Real.sinh (√(-k) * x) * Real.sinh (√(-k) * y) * hsq

/-- Generalized sine addition formula
$S(k, x + y) = S(k, x) C(k, y) + C(k, x) S(k, y)$ for all `k x y : ℝ`. -/
theorem curvatureSine_add (k x y : ℝ) :
    TauCeti.curvatureSine k (x + y) =
      TauCeti.curvatureSine k x * TauCeti.curvatureCosine k y +
        TauCeti.curvatureCosine k x * TauCeti.curvatureSine k y := by
  rcases lt_trichotomy 0 k with hk | rfl | hk
  · rw [TauCeti.curvatureSine_of_pos hk, TauCeti.curvatureSine_of_pos hk,
      TauCeti.curvatureSine_of_pos hk, TauCeti.curvatureCosine_of_pos hk,
      TauCeti.curvatureCosine_of_pos hk, mul_add, Real.sin_add]
    ring
  · simp [mul_one, one_mul]
  · rw [TauCeti.curvatureSine_of_neg hk, TauCeti.curvatureSine_of_neg hk,
      TauCeti.curvatureSine_of_neg hk, TauCeti.curvatureCosine_of_neg hk,
      TauCeti.curvatureCosine_of_neg hk, mul_add, Real.sinh_add]
    ring

/-- Generalized cosine subtraction formula
$C(k, x - y) = C(k, x) C(k, y) + k S(k, x) S(k, y)$ for all `k x y : ℝ`. -/
theorem curvatureCosine_sub (k x y : ℝ) :
    TauCeti.curvatureCosine k (x - y) =
      TauCeti.curvatureCosine k x * TauCeti.curvatureCosine k y +
        k * TauCeti.curvatureSine k x * TauCeti.curvatureSine k y := by
  rw [sub_eq_add_neg, curvatureCosine_add, TauCeti.curvatureCosine_neg, TauCeti.curvatureSine_neg]
  ring

/-- Generalized sine subtraction formula
$S(k, x - y) = S(k, x) C(k, y) - C(k, x) S(k, y)$ for all `k x y : ℝ`. -/
theorem curvatureSine_sub (k x y : ℝ) :
    TauCeti.curvatureSine k (x - y) =
      TauCeti.curvatureSine k x * TauCeti.curvatureCosine k y -
        TauCeti.curvatureCosine k x * TauCeti.curvatureSine k y := by
  rw [sub_eq_add_neg, curvatureSine_add, TauCeti.curvatureCosine_neg, TauCeti.curvatureSine_neg]
  ring

/-- Generalized tangent addition formula wherever `TauCeti.curvatureCosine k x ≠ 0` and
`TauCeti.curvatureCosine k y ≠ 0`. -/
theorem ckTan_add {k x y : ℝ} (hx : TauCeti.curvatureCosine k x ≠ 0)
    (hy : TauCeti.curvatureCosine k y ≠ 0) :
    ckTan k (x + y) = (ckTan k x + ckTan k y) / (1 - k * ckTan k x * ckTan k y) := by
  rw [ckTan_def, curvatureSine_add, curvatureCosine_add, ckTan_def, ckTan_def]
  have hxy : TauCeti.curvatureCosine k x * TauCeti.curvatureCosine k y ≠ 0 := mul_ne_zero hx hy
  have hnum :
      TauCeti.curvatureSine k x * TauCeti.curvatureCosine k y +
        TauCeti.curvatureCosine k x * TauCeti.curvatureSine k y =
      (TauCeti.curvatureSine k x / TauCeti.curvatureCosine k x +
        TauCeti.curvatureSine k y / TauCeti.curvatureCosine k y) *
        (TauCeti.curvatureCosine k x * TauCeti.curvatureCosine k y) := by
    field_simp
  have hden :
      TauCeti.curvatureCosine k x * TauCeti.curvatureCosine k y -
        k * TauCeti.curvatureSine k x * TauCeti.curvatureSine k y =
      (1 - k * (TauCeti.curvatureSine k x / TauCeti.curvatureCosine k x) *
        (TauCeti.curvatureSine k y / TauCeti.curvatureCosine k y)) *
        (TauCeti.curvatureCosine k x * TauCeti.curvatureCosine k y) := by
    field_simp
  rw [hnum, hden, mul_div_mul_right _ _ hxy]

/-- Generalized tangent subtraction formula wherever `TauCeti.curvatureCosine k x ≠ 0` and
`TauCeti.curvatureCosine k y ≠ 0`. -/
theorem ckTan_sub {k x y : ℝ} (hx : TauCeti.curvatureCosine k x ≠ 0)
    (hy : TauCeti.curvatureCosine k y ≠ 0) :
    ckTan k (x - y) = (ckTan k x - ckTan k y) / (1 + k * ckTan k x * ckTan k y) := by
  rw [sub_eq_add_neg, ckTan_add hx (by rwa [TauCeti.curvatureCosine_neg]), ckTan_neg]
  ring

/-- Derivative of `ckTan k` wherever `TauCeti.curvatureCosine k x ≠ 0`. -/
theorem hasDerivAt_ckTan {k x : ℝ} (hc : TauCeti.curvatureCosine k x ≠ 0) :
    HasDerivAt (ckTan k) ((TauCeti.curvatureCosine k x ^ 2)⁻¹) x := by
  have hfun : ckTan k = fun t ↦ TauCeti.curvatureSine k t / TauCeti.curvatureCosine k t := by
    ext t
    exact ckTan_def k t
  rw [hfun]
  refine ((TauCeti.hasDerivAt_curvatureSine k x).div
    (TauCeti.hasDerivAt_curvatureCosine k x) hc).congr_deriv ?_
  have hc2 : TauCeti.curvatureCosine k x ^ 2 ≠ 0 := pow_ne_zero 2 hc
  rw [← one_div]
  field_simp [hc2]
  linear_combination ckCos_sq_add_mul_ckSin_sq k x

/-- Ordinary derivative of `ckTan k` wherever `TauCeti.curvatureCosine k x ≠ 0`. -/
@[simp]
theorem deriv_ckTan {k x : ℝ} (hc : TauCeti.curvatureCosine k x ≠ 0) :
    deriv (ckTan k) x = (TauCeti.curvatureCosine k x ^ 2)⁻¹ :=
  (hasDerivAt_ckTan hc).deriv

end Papers.arxiv_1011_0706
