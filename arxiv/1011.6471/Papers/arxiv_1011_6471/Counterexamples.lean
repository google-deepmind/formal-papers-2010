module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Kai Yang and Chenhong Zhu,
"From Uniform Continuity to Absolute Continuity", arXiv:1011.6471 (v1),
https://arxiv.org/abs/1011.6471. Original paper copyright (c) 2010 the author(s),
licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
without warranties (Sections 5–6; see
https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_1011_6471.Defs
public import TauCeti.Analysis.SpecialFunctions.CantorFunction

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Counterexamples for Uniform Continuity, Piecewise Convexity, and Absolute Continuity

This module formalizes the two sharp counterexamples accompanying the main theorem that uniformly
continuous piecewise convex real functions are absolutely continuous:

1. **Failure of the converse (`quadSinInv`)**: the damped oscillatory function
   $f(x) = x^2 \sin(1/x)$ for $x \neq 0$ with $f(0) = 0$ is everywhere differentiable on
   $\mathbb{R}$ with bounded derivative $|f'(x)| \le 3$ on $[0, 1]$, hence $3$-Lipschitz,
   absolutely continuous, and uniformly continuous on $[0, 1]$, yet fails to be piecewise convex
   (or concave) on $[0, 1]$ because it oscillates infinitely often in every right neighborhood
   $[0, b_1]$ of $0$.
2. **Necessity of piecewise convexity (`TauCeti.cantorFunction`)**: the Cantor–Lebesgue function is
   monotone and uniformly continuous on $[0, 1]$ (and globally uniformly continuous on
   $\mathbb{R}$), yet is not absolutely continuous on $[0, 1]$.

## Main declarations

- `quadSinInv`, `quadSinInv_def`, `quadSinInv_zero`, `quadSinInv_of_ne_zero`,
  `quadSinInv_eq_mul_sin`: definition and evaluation API for $f(x) = x^2 \sin(1/x)$ with
  $f(0) = 0$.
- `hasDerivAt_quadSinInv_zero`, `hasDerivAt_quadSinInv_of_ne_zero`,
  `lipschitzOnWith_quadSinInv_Icc`, `absolutelyContinuousOnInterval_quadSinInv`,
  `absolutelyContinuousOn_quadSinInv_Icc`, `uniformContinuousOn_quadSinInv_Icc`: differentiability,
  $3$-Lipschitz continuity, absolute continuity, and uniform continuity of `quadSinInv` on $[0, 1]$.
- `not_isPiecewiseConvexOn_quadSinInv_Icc`,
  `exists_absolutelyContinuousOn_and_not_isPiecewiseConvexOn`: refutation of piecewise convexity for
  `quadSinInv` on $[0, 1]$ and existential refutation of the converse implication.
- `uniformContinuousOn_cantorFunction_Icc`, `uniformContinuous_cantorFunction`,
  `not_absolutelyContinuousOn_cantorFunction_Icc`,
  `exists_uniformContinuousOn_and_not_absolutelyContinuousOn`: uniform continuity and failure of
  absolute continuity for the Cantor–Lebesgue function on $[0, 1]$.

## Source correspondence

- Converse counterexample $f(x) = x^2 \sin(1/x)$ on $[0, 1]$ with $f(0) = 0$ in the Remark after
  Theorem 1 (`From_Uniform_Continuity_to_Absolute_Continuity.tex`, lines 92–94):
  `quadSinInv`, `absolutelyContinuousOn_quadSinInv_Icc`, `not_isPiecewiseConvexOn_quadSinInv_Icc`,
  `exists_absolutelyContinuousOn_and_not_isPiecewiseConvexOn`.
- Cantor function counterexample in the Remark after Theorem 1
  (`From_Uniform_Continuity_to_Absolute_Continuity.tex`, lines 94–96):
  `uniformContinuousOn_cantorFunction_Icc`, `uniformContinuous_cantorFunction`,
  `not_absolutelyContinuousOn_cantorFunction_Icc`,
  `exists_uniformContinuousOn_and_not_absolutelyContinuousOn`.

## Implementation notes

- `quadSinInv` explicitly branches on `x = 0` (`if x = 0 then 0 else x ^ 2 * Real.sin (1 / x)`) so
  that division by zero is never evaluated in its definition, matching the explicit specification
  $f(0) = 0$ in the source text.
-/

public section

namespace Papers.arxiv_1011_6471

open Set Filter
open scoped Topology NNReal

/-! ### Damped oscillatory counterexample to the converse -/

/-- The damped oscillatory function `f(x) = x ^ 2 * sin(1 / x)` for `x ≠ 0` with `f(0) = 0`, which
is Lipschitz continuous (and therefore absolutely continuous and uniformly continuous) on `[0, 1]`
but not piecewise convex on `[0, 1]`. -/
noncomputable def quadSinInv (x : ℝ) : ℝ :=
  if x = 0 then 0 else x ^ 2 * Real.sin (1 / x)

/-- Definitional expansion of `quadSinInv`. -/
theorem quadSinInv_def (x : ℝ) :
    quadSinInv x = if x = 0 then 0 else x ^ 2 * Real.sin (1 / x) := by
  rfl

@[simp, grind =]
theorem quadSinInv_zero : quadSinInv 0 = 0 := by
  simp [quadSinInv]

/-- For `x ≠ 0`, `quadSinInv x` equals `x ^ 2 * Real.sin (1 / x)`. -/
theorem quadSinInv_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    quadSinInv x = x ^ 2 * Real.sin (1 / x) := by
  simp [quadSinInv, hx]

/-- Algebraic expression `quadSinInv x = x ^ 2 * Real.sin (1 / x)` valid for every real `x`
(since `0 ^ 2 = 0` at `x = 0`). -/
theorem quadSinInv_eq_mul_sin (x : ℝ) :
    quadSinInv x = x ^ 2 * Real.sin (1 / x) := by
  by_cases hx : x = 0
  · simp [hx]
  · exact quadSinInv_of_ne_zero hx

/-- `quadSinInv` has derivative `0` at `0`, since `|t⁻¹ * quadSinInv t| = |t * sin(1 / t)| ≤ |t|`
for `t ≠ 0`. -/
theorem hasDerivAt_quadSinInv_zero : HasDerivAt quadSinInv 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero, tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (tendsto_norm_zero.mono_left nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
  rw [zero_add, quadSinInv_zero, sub_zero, quadSinInv_of_ne_zero ht, smul_eq_mul,
    show t⁻¹ * (t ^ 2 * Real.sin (1 / t)) = t * Real.sin (1 / t) by field_simp,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg t) (Real.abs_sin_le_one _)

/-- At any `x ≠ 0`, `quadSinInv` is differentiable with derivative
`2 * x * Real.sin (1 / x) - Real.cos (1 / x)`. -/
theorem hasDerivAt_quadSinInv_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt quadSinInv (2 * x * Real.sin (1 / x) - Real.cos (1 / x)) x := by
  have hpow : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by
    simpa only [sq, id_eq, one_mul, mul_one, ← two_mul] using
      (hasDerivAt_id x).fun_mul (hasDerivAt_id x)
  have hsin : HasDerivAt (fun y : ℝ ↦ Real.sin y⁻¹) (Real.cos x⁻¹ * -(x ^ 2)⁻¹) x :=
    (Real.hasDerivAt_sin x⁻¹).comp x (hasDerivAt_inv hx)
  have hmul : HasDerivAt (fun y : ℝ ↦ y ^ 2 * Real.sin y⁻¹)
      (2 * x * Real.sin (1 / x) - Real.cos (1 / x)) x := by
    convert hpow.mul hsin using 1
    rw [one_div]
    field_simp
    ring
  refine hmul.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds hx] with y hy
  rw [quadSinInv_of_ne_zero hy, one_div]

/-- `quadSinInv` is `3`-Lipschitz on `[0, 1]`, since its derivative is bounded in magnitude by
`2 * |x| + 1 ≤ 3` on `[0, 1]`. -/
theorem lipschitzOnWith_quadSinInv_Icc : LipschitzOnWith 3 quadSinInv (Icc 0 1) := by
  let f' : ℝ → ℝ := fun x ↦ if x = 0 then 0 else 2 * x * Real.sin (1 / x) - Real.cos (1 / x)
  refine (convex_Icc (0 : ℝ) 1).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
    (f' := f') (fun x _ ↦ ?_) (fun x hx ↦ ?_)
  · by_cases hx0 : x = 0
    · subst hx0
      simpa [f'] using hasDerivAt_quadSinInv_zero.hasDerivWithinAt
    · simpa [f', hx0] using (hasDerivAt_quadSinInv_of_ne_zero hx0).hasDerivWithinAt
  · rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_ofNat, Real.norm_eq_abs]
    by_cases hx0 : x = 0
    · simp [f', hx0]
    · simp only [f', hx0, ↓reduceIte]
      have hx_abs : |x| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
      calc
        |2 * x * Real.sin (1 / x) - Real.cos (1 / x)|
            ≤ |2 * x * Real.sin (1 / x)| + |Real.cos (1 / x)| := abs_sub _ _
        _ = 2 * |x| * |Real.sin (1 / x)| + |Real.cos (1 / x)| := by
              rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        _ ≤ 2 * 1 * 1 + 1 := by
              gcongr
              · exact Real.abs_sin_le_one _
              · exact Real.abs_cos_le_one _
        _ = 3 := by norm_num

/-- `quadSinInv` is absolutely continuous on the interval `[0, 1]` in Mathlib's interval sense. -/
theorem absolutelyContinuousOnInterval_quadSinInv :
    AbsolutelyContinuousOnInterval quadSinInv 0 1 :=
  (absolutelyContinuousOn_Icc_iff zero_le_one).mp
    (absolutelyContinuousOn_of_lipschitzOnWith lipschitzOnWith_quadSinInv_Icc)

/-- `quadSinInv` is absolutely continuous on `[0, 1]`. -/
theorem absolutelyContinuousOn_quadSinInv_Icc :
    AbsolutelyContinuousOn quadSinInv (Icc 0 1) :=
  absolutelyContinuousOn_of_lipschitzOnWith lipschitzOnWith_quadSinInv_Icc

/-- `quadSinInv` is uniformly continuous on `[0, 1]`. -/
theorem uniformContinuousOn_quadSinInv_Icc :
    UniformContinuousOn quadSinInv (Icc 0 1) :=
  absolutelyContinuousOn_quadSinInv_Icc.uniformContinuousOn

/-- `quadSinInv` is not piecewise convex on `[0, 1]`: in every right neighborhood `[0, b₁]` of `0`
it exhibits both strict local maxima and strict local minima between consecutive zeros, violating
both convexity and concavity on the first partition subinterval. -/
theorem not_isPiecewiseConvexOn_quadSinInv_Icc :
    ¬ IsPiecewiseConvexOn quadSinInv (Icc 0 1) := by
  intro h
  obtain ⟨N, hN, P, hP, hP0, _, hpiece⟩ := (isPiecewiseConvexOn_Icc_iff zero_lt_one).mp h
  let i₀ : Fin N := ⟨0, hN⟩
  have hi₀_cast : P i₀.castSucc = 0 := hP0
  let b₁ : ℝ := P i₀.succ
  have hb₁ : 0 < b₁ := by
    rw [← hi₀_cast]
    exact hP i₀.castSucc_lt_succ
  have h0 : ConcaveOn ℝ (Icc 0 b₁) quadSinInv ∨ ConvexOn ℝ (Icc 0 b₁) quadSinInv := by
    simpa only [hi₀_cast] using hpiece i₀
  have hpi : 0 < Real.pi := Real.pi_pos
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / (2 * Real.pi * b₁))
  let u₁ : ℝ := (Real.pi + 2 * Real.pi) + (k : ℝ) * (2 * Real.pi)
  let u₂ : ℝ := (Real.pi / 2 + 2 * Real.pi) + (k : ℝ) * (2 * Real.pi)
  let u₃ : ℝ := 2 * Real.pi + (k : ℝ) * (2 * Real.pi)
  let u₄ : ℝ := (Real.pi / 2 + Real.pi) + (k : ℝ) * (2 * Real.pi)
  let u₅ : ℝ := Real.pi + (k : ℝ) * (2 * Real.pi)
  have hu₅_pos : 0 < u₅ := by positivity
  have hu₅₄ : u₅ < u₄ := by dsimp only [u₅, u₄]; linarith
  have hu₄₃ : u₄ < u₃ := by dsimp only [u₄, u₃]; linarith
  have hu₃₂ : u₃ < u₂ := by dsimp only [u₃, u₂]; linarith
  have hu₂₁ : u₂ < u₁ := by dsimp only [u₂, u₁]; linarith
  have hu₄_pos : 0 < u₄ := hu₅_pos.trans hu₅₄
  have hu₃_pos : 0 < u₃ := hu₄_pos.trans hu₄₃
  have hu₂_pos : 0 < u₂ := hu₃_pos.trans hu₃₂
  have hu₁_pos : 0 < u₁ := hu₂_pos.trans hu₂₁
  let t₁ : ℝ := u₁⁻¹
  let t₂ : ℝ := u₂⁻¹
  let t₃ : ℝ := u₃⁻¹
  let t₄ : ℝ := u₄⁻¹
  let t₅ : ℝ := u₅⁻¹
  have ht₁_pos : 0 < t₁ := inv_pos.mpr hu₁_pos
  have ht₁₂ : t₁ < t₂ := (inv_lt_inv₀ hu₁_pos hu₂_pos).mpr hu₂₁
  have ht₂₃ : t₂ < t₃ := (inv_lt_inv₀ hu₂_pos hu₃_pos).mpr hu₃₂
  have ht₃₄ : t₃ < t₄ := (inv_lt_inv₀ hu₃_pos hu₄_pos).mpr hu₄₃
  have ht₄₅ : t₄ < t₅ := (inv_lt_inv₀ hu₄_pos hu₅_pos).mpr hu₅₄
  have ht₂_pos : 0 < t₂ := ht₁_pos.trans ht₁₂
  have ht₃_pos : 0 < t₃ := ht₂_pos.trans ht₂₃
  have ht₄_pos : 0 < t₄ := ht₃_pos.trans ht₃₄
  have ht₅_pos : 0 < t₅ := ht₄_pos.trans ht₄₅
  have ht₅_lt_b₁ : t₅ < b₁ := by
    have hk' : 1 < (k : ℝ) * (2 * Real.pi * b₁) := (div_lt_iff₀ (by positivity)).mp hk
    rw [show t₅ = 1 / u₅ from one_div u₅ ▸ rfl, div_lt_iff₀ hu₅_pos]
    dsimp only [u₅]
    nlinarith [mul_pos hb₁ hpi]
  have ht₁_mem : t₁ ∈ Icc 0 b₁ :=
    ⟨ht₁_pos.le, (ht₁₂.trans (ht₂₃.trans (ht₃₄.trans (ht₄₅.trans ht₅_lt_b₁)))).le⟩
  have ht₃_mem : t₃ ∈ Icc 0 b₁ :=
    ⟨ht₃_pos.le, (ht₃₄.trans (ht₄₅.trans ht₅_lt_b₁)).le⟩
  have ht₅_mem : t₅ ∈ Icc 0 b₁ := ⟨ht₅_pos.le, ht₅_lt_b₁.le⟩
  have hft₁ : quadSinInv t₁ = 0 := by
    rw [quadSinInv_of_ne_zero ht₁_pos.ne', one_div, inv_inv]
    dsimp only [u₁]
    rw [Real.sin_add_nat_mul_two_pi, Real.sin_add_two_pi, Real.sin_pi, mul_zero]
  have hft₂ : quadSinInv t₂ = t₂ ^ 2 := by
    rw [quadSinInv_of_ne_zero ht₂_pos.ne', one_div, inv_inv]
    dsimp only [u₂]
    rw [Real.sin_add_nat_mul_two_pi, Real.sin_add_two_pi, Real.sin_pi_div_two, mul_one]
  have hft₃ : quadSinInv t₃ = 0 := by
    rw [quadSinInv_of_ne_zero ht₃_pos.ne', one_div, inv_inv]
    dsimp only [u₃]
    rw [Real.sin_add_nat_mul_two_pi, Real.sin_two_pi, mul_zero]
  have hft₄ : quadSinInv t₄ = -(t₄ ^ 2) := by
    rw [quadSinInv_of_ne_zero ht₄_pos.ne', one_div, inv_inv]
    dsimp only [u₄]
    rw [Real.sin_add_nat_mul_two_pi, Real.sin_add_pi, Real.sin_pi_div_two, mul_neg, mul_one]
  have hft₅ : quadSinInv t₅ = 0 := by
    rw [quadSinInv_of_ne_zero ht₅_pos.ne', one_div, inv_inv]
    dsimp only [u₅]
    rw [Real.sin_add_nat_mul_two_pi, Real.sin_pi, mul_zero]
  rcases h0 with hconc | hconv
  · have hslope := hconc.slope_anti_adjacent ht₃_mem ht₅_mem ht₃₄ ht₄₅
    rw [hft₃, hft₄, hft₅, sub_neg_eq_add, zero_add, sub_zero] at hslope
    have hlhs : 0 < t₄ ^ 2 / (t₅ - t₄) := div_pos (sq_pos_of_pos ht₄_pos) (sub_pos.mpr ht₄₅)
    have hrhs : -(t₄ ^ 2) / (t₄ - t₃) < 0 :=
      div_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_pos ht₄_pos)) (sub_pos.mpr ht₃₄)
    linarith
  · have hslope := hconv.slope_mono_adjacent ht₁_mem ht₃_mem ht₁₂ ht₂₃
    rw [hft₁, hft₂, hft₃, sub_zero, zero_sub] at hslope
    have hlhs : 0 < t₂ ^ 2 / (t₂ - t₁) := div_pos (sq_pos_of_pos ht₂_pos) (sub_pos.mpr ht₁₂)
    have hrhs : -(t₂ ^ 2) / (t₃ - t₂) < 0 :=
      div_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_pos ht₂_pos)) (sub_pos.mpr ht₂₃)
    linarith

/-- There exists a function on `[0, 1]` that is uniformly continuous and absolutely continuous on
`[0, 1]` yet not piecewise convex on `[0, 1]`, showing that the converse implication fails. -/
theorem exists_absolutelyContinuousOn_and_not_isPiecewiseConvexOn :
    ∃ f : ℝ → ℝ, UniformContinuousOn f (Icc 0 1) ∧
      AbsolutelyContinuousOn f (Icc 0 1) ∧ ¬ IsPiecewiseConvexOn f (Icc 0 1) :=
  ⟨quadSinInv, uniformContinuousOn_quadSinInv_Icc, absolutelyContinuousOn_quadSinInv_Icc,
    not_isPiecewiseConvexOn_quadSinInv_Icc⟩

/-! ### Cantor–Lebesgue counterexample without piecewise convexity -/

/-- The Cantor–Lebesgue function is uniformly continuous on `[0, 1]`. -/
theorem uniformContinuousOn_cantorFunction_Icc :
    UniformContinuousOn TauCeti.cantorFunction (Icc 0 1) :=
  isCompact_Icc.uniformContinuousOn_of_continuous TauCeti.continuous_cantorFunction.continuousOn

/-- The Cantor–Lebesgue function is globally uniformly continuous on `ℝ`, since it agrees with its
composition with the `1`-Lipschitz clamping retraction onto `[0, 1]`. -/
theorem uniformContinuous_cantorFunction : UniformContinuous TauCeti.cantorFunction := by
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  obtain ⟨δ, hδ, huc⟩ :=
    Metric.uniformContinuousOn_iff.mp uniformContinuousOn_cantorFunction_Icc ε hε
  refine ⟨δ, hδ, fun x y hxy ↦ ?_⟩
  let c : ℝ → ℝ := fun t ↦ max 0 (min 1 t)
  have hc_mem : ∀ t, c t ∈ Icc (0 : ℝ) 1 :=
    fun t ↦ ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 t)⟩
  have hc_eq : ∀ t, TauCeti.cantorFunction (c t) = TauCeti.cantorFunction t := fun t ↦ by
    rcases le_or_gt t 0 with ht0 | ht0
    · have hct : c t = 0 := max_eq_left (min_le_of_right_le ht0)
      rw [hct, TauCeti.cantorFunction_zero, TauCeti.cantorFunction_of_nonpos ht0]
    · rcases le_or_gt 1 t with ht1 | ht1
      · have hct : c t = 1 := by simp [c, min_eq_left ht1]
        rw [hct, TauCeti.cantorFunction_one, TauCeti.cantorFunction_of_one_le ht1]
      · have hct : c t = t := by simp [c, min_eq_right ht1.le, max_eq_right ht0.le]
        rw [hct]
  have hmin : |min 1 x - min 1 y| ≤ |x - y| := by
    rw [abs_le]
    rcases min_cases 1 x with ⟨_, _⟩ | ⟨_, _⟩ <;>
      rcases min_cases 1 y with ⟨_, _⟩ | ⟨_, _⟩ <;>
      constructor <;> linarith [le_abs_self (x - y), neg_le_abs (x - y)]
  have hc_dist : dist (c x) (c y) ≤ dist x y := by
    simp only [c, Real.dist_eq]
    refine le_trans ?_ hmin
    rw [abs_le]
    rcases max_cases 0 (min 1 x) with ⟨_, _⟩ | ⟨_, _⟩ <;>
      rcases max_cases 0 (min 1 y) with ⟨_, _⟩ | ⟨_, _⟩ <;>
      constructor <;> linarith [le_abs_self (min 1 x - min 1 y), neg_le_abs (min 1 x - min 1 y)]
  rw [← hc_eq x, ← hc_eq y]
  exact huc (c x) (hc_mem x) (c y) (hc_mem y) (lt_of_le_of_lt hc_dist hxy)

/-- The Cantor–Lebesgue function is not absolutely continuous on `[0, 1]`. -/
theorem not_absolutelyContinuousOn_cantorFunction_Icc :
    ¬ AbsolutelyContinuousOn TauCeti.cantorFunction (Icc 0 1) := by
  rw [absolutelyContinuousOn_Icc_iff zero_le_one]
  exact TauCeti.not_absolutelyContinuousOnInterval_cantorFunction

/-- There exists a function on `[0, 1]` that is uniformly continuous and monotone on `[0, 1]` yet
not absolutely continuous on `[0, 1]`. -/
theorem exists_uniformContinuousOn_and_not_absolutelyContinuousOn :
    ∃ f : ℝ → ℝ, UniformContinuousOn f (Icc 0 1) ∧
      MonotoneOn f (Icc 0 1) ∧ ¬ AbsolutelyContinuousOn f (Icc 0 1) :=
  ⟨TauCeti.cantorFunction, uniformContinuousOn_cantorFunction_Icc,
    TauCeti.monotone_cantorFunction.monotoneOn _,
    not_absolutelyContinuousOn_cantorFunction_Icc⟩

end Papers.arxiv_1011_6471

end
