module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Kai Yang and Chenhong Zhu,
"From Uniform Continuity to Absolute Continuity", arXiv:1011.6471 (v2),
https://arxiv.org/abs/1011.6471. Original paper copyright (c) 2010 the author(s),
licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
without warranties (Sections 5–6; see
https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.Algebra.Ring.Real

import Mathlib.Analysis.Convex.Extrema
import TauCeti.Analysis.Convex.FourPoint

/-!
# Chord Increment Magnitude, Secant Slope Bounds, and Convex Monotonicity Splitting

This file develops the chord-increment and convexity tools used to prove that uniformly continuous
piecewise convex real functions are absolutely continuous:

1. The absolute chord increment `chordAbsDiff f σ x = |f (x + σ) - f x|` and its basic algebraic
   properties.
2. Secant slope comparisons across shifted intervals `[x, x + σ]`, `[x, y + σ]`, and `[y, y + σ]`
   together with monotonicity of fixed-step differences `f (x + σ) - f x` for convex and concave
   functions.
3. Monotonicity or antitonicity of `chordAbsDiff f σ` on `{x ∈ I | x + σ ∈ I}` for functions `f`
   that are monotone or antitone and convex or concave on `I`, both for fixed `σ > 0` and
   uniformly across all `σ > 0`.
4. Splitting any continuous convex or concave function `f` on a convex set `J ⊆ ℝ` that is neither
   monotone nor antitone on `J` at an interior global extremum `c ∈ J` into two opposite-variance
   monotone pieces `J ∩ Iic c` and `J ∩ Ici c`.

## Main declarations

* `chordAbsDiff`: the absolute chord increment `|f (x + σ) - f x|`.
* `chordAbsDiff_def`, `chordAbsDiff_apply`, `chordAbsDiff_zero`, `chordAbsDiff_neg_left`,
  `chordAbsDiff_nonneg`: evaluation and basic algebraic API for `chordAbsDiff`.
* `chord_slope_le_right_slope_of_concaveOn`, `left_slope_le_chord_slope_of_concaveOn`,
  `right_slope_le_chord_slope_of_convexOn`, `chord_slope_le_left_slope_of_convexOn`: secant slope
  inequalities comparing `[x, x + σ]` and `[y, y + σ]` against `[x, y + σ]`.
* `sub_le_sub_of_convexOn`, `sub_le_sub_of_concaveOn`: monotonicity of `x ↦ f (x + σ) - f x` on a
  convex set for `σ ≥ 0`.
* `antitoneOn_chordAbsDiff_of_monotoneOn_of_concaveOn`,
  `monotoneOn_chordAbsDiff_of_monotoneOn_of_convexOn`,
  `monotoneOn_chordAbsDiff_of_antitoneOn_of_concaveOn`,
  `antitoneOn_chordAbsDiff_of_antitoneOn_of_convexOn`: the four explicit variance cases for
  `chordAbsDiff f σ` on `{x ∈ I | x + σ ∈ I}`.
* `monotoneOn_or_antitoneOn_chordAbsDiff`,
  `forall_monotoneOn_or_forall_antitoneOn_chordAbsDiff`: disjunction forms for fixed `σ > 0` and
  uniformly over all `σ > 0`.
* `antitoneOn_and_monotoneOn_of_convexOn_of_isMinOn`: splitting a convex function at a global
  minimizer `c ∈ J` into `AntitoneOn f (J ∩ Iic c)` and `MonotoneOn f (J ∩ Ici c)`.
* `exists_split_antitoneOn_monotoneOn_of_convexOn`,
  `exists_split_monotoneOn_antitoneOn_of_concaveOn`: trichotomy between global monotonicity on `J`
  and two-piece monotonicity splitting at some `c ∈ J` for continuous convex or concave functions.

## Source correspondence

* `chordAbsDiff` corresponds to $G_\sigma(x) = |f(x + \sigma) - f(x)|$ in Lemma 1.
* `chord_slope_le_right_slope_of_concaveOn` and `left_slope_le_chord_slope_of_concaveOn`
  correspond to Eqs. (2) and (3), derived from the concavity inequality Eq. (1) in the proof of
  Lemma 1.
* `monotoneOn_or_antitoneOn_chordAbsDiff` and
  `forall_monotoneOn_or_forall_antitoneOn_chordAbsDiff` correspond to Lemma 1.
* `exists_split_antitoneOn_monotoneOn_of_convexOn` and
  `exists_split_monotoneOn_antitoneOn_of_concaveOn` formalize the subinterval monotonicity
  splitting argument at the beginning of the proof of Theorem 1.

## Implementation notes

* Because Lean functions `f : ℝ → ℝ` are total, the domain of $G_\sigma(x) = |f(x + \sigma) - f(x)|$
  for $f$ defined on $I$ is expressed explicitly as `{x ∈ I | x + σ ∈ I}`.
* Splitting a non-monotone convex or concave function on an interval `J` into two monotone pieces
  sharing an endpoint `c ∈ J` (`J ∩ Iic c` and `J ∩ Ici c`) takes `ContinuousOn f J`, which holds
  in the paper under the ambient uniform-continuity hypothesis.
-/

public section

namespace Papers.arxiv_1011_6471

open Set
open scoped Topology

/-! ### Chord increment magnitude -/

/-- For a real function `f : ℝ → ℝ` and step `σ : ℝ`, `chordAbsDiff f σ x` is the absolute chord
increment `|f (x + σ) - f x|`. -/
@[expose]
def chordAbsDiff (f : ℝ → ℝ) (σ x : ℝ) : ℝ :=
  |f (x + σ) - f x|

/-- Unfolded formula for `chordAbsDiff`. -/
theorem chordAbsDiff_def (f : ℝ → ℝ) (σ x : ℝ) :
    chordAbsDiff f σ x = |f (x + σ) - f x| :=
  rfl

/-- Pointwise evaluation of `chordAbsDiff`. -/
@[simp, grind =]
theorem chordAbsDiff_apply (f : ℝ → ℝ) (σ x : ℝ) :
    chordAbsDiff f σ x = |f (x + σ) - f x| :=
  rfl

/-- At zero shift `σ = 0`, `chordAbsDiff f 0` is identically zero. -/
@[simp]
theorem chordAbsDiff_zero (f : ℝ → ℝ) :
    chordAbsDiff f 0 = 0 := by
  ext x
  simp

/-- Negating the underlying function leaves `chordAbsDiff` unchanged. -/
theorem chordAbsDiff_neg_left (f : ℝ → ℝ) (σ x : ℝ) :
    chordAbsDiff (-f) σ x = chordAbsDiff f σ x := by
  rw [chordAbsDiff_apply, chordAbsDiff_apply, Pi.neg_apply, Pi.neg_apply,
    neg_sub_neg, abs_sub_comm]

/-- The chord increment magnitude `chordAbsDiff f σ x` is always nonnegative. -/
theorem chordAbsDiff_nonneg (f : ℝ → ℝ) (σ x : ℝ) :
    0 ≤ chordAbsDiff f σ x :=
  abs_nonneg _

/-! ### Secant slope inequalities and fixed-step difference monotonicity -/

/-- For a convex function `f` on `I`, when `x ∈ I`, `y + σ ∈ I`, `x < y`, and `0 < σ`, the secant
slope on `[x, x + σ]` is at most the secant slope on `[x, y + σ]`. -/
theorem right_slope_le_chord_slope_of_convexOn {f : ℝ → ℝ} {I : Set ℝ} {x y σ : ℝ}
    (hf : ConvexOn ℝ I f) (hx : x ∈ I) (hyσ : y + σ ∈ I) (hxy : x < y) (hσ : 0 < σ) :
    (f (x + σ) - f x) / σ ≤ (f (y + σ) - f x) / (y - x + σ) := by
  have h := hf.secant_mono_aux2 hx hyσ (lt_add_of_pos_right x hσ)
    ((add_lt_add_iff_right σ).mpr hxy)
  convert h using 2 <;> ring

/-- For a convex function `f` on `I`, when `x ∈ I`, `y + σ ∈ I`, `x < y`, and `0 < σ`, the secant
slope on `[x, y + σ]` is at most the secant slope on `[y, y + σ]`. -/
theorem chord_slope_le_left_slope_of_convexOn {f : ℝ → ℝ} {I : Set ℝ} {x y σ : ℝ}
    (hf : ConvexOn ℝ I f) (hx : x ∈ I) (hyσ : y + σ ∈ I) (hxy : x < y) (hσ : 0 < σ) :
    (f (y + σ) - f x) / (y - x + σ) ≤ (f (y + σ) - f y) / σ := by
  have h := hf.secant_mono_aux3 hx hyσ hxy (lt_add_of_pos_right y hσ)
  convert h using 2 <;> ring

/-- For a concave function `f` on `I`, when `x ∈ I`, `y + σ ∈ I`, `x < y`, and `0 < σ`, the secant
slope on `[x, y + σ]` is at most the secant slope on `[x, x + σ]`. -/
theorem chord_slope_le_right_slope_of_concaveOn {f : ℝ → ℝ} {I : Set ℝ} {x y σ : ℝ}
    (hf : ConcaveOn ℝ I f) (hx : x ∈ I) (hyσ : y + σ ∈ I) (hxy : x < y) (hσ : 0 < σ) :
    (f (y + σ) - f x) / (y - x + σ) ≤ (f (x + σ) - f x) / σ := by
  have h := right_slope_le_chord_slope_of_convexOn hf.neg hx hyσ hxy hσ
  simp only [Pi.neg_apply] at h
  linear_combination h

/-- For a concave function `f` on `I`, when `x ∈ I`, `y + σ ∈ I`, `x < y`, and `0 < σ`, the secant
slope on `[y, y + σ]` is at most the secant slope on `[x, y + σ]`. -/
theorem left_slope_le_chord_slope_of_concaveOn {f : ℝ → ℝ} {I : Set ℝ} {x y σ : ℝ}
    (hf : ConcaveOn ℝ I f) (hx : x ∈ I) (hyσ : y + σ ∈ I) (hxy : x < y) (hσ : 0 < σ) :
    (f (y + σ) - f y) / σ ≤ (f (y + σ) - f x) / (y - x + σ) := by
  have h := chord_slope_le_left_slope_of_convexOn hf.neg hx hyσ hxy hσ
  simp only [Pi.neg_apply] at h
  linear_combination h

/-- For a convex function `f` on `I`, the forward difference `f (x + σ) - f x` is nondecreasing in
`x` whenever `x ∈ I`, `y + σ ∈ I`, `x ≤ y`, and `0 ≤ σ`. -/
theorem sub_le_sub_of_convexOn {f : ℝ → ℝ} {I : Set ℝ} {x y σ : ℝ}
    (hf : ConvexOn ℝ I f) (hx : x ∈ I) (hyσ : y + σ ∈ I) (hxy : x ≤ y) (hσ : 0 ≤ σ) :
    f (x + σ) - f x ≤ f (y + σ) - f y := by
  have h := TauCeti.add_le_add_of_convexOn_of_add_eq (a := x + σ) (b := y) hf hx hyσ
    (le_add_of_nonneg_right hσ) ((add_le_add_iff_right σ).mpr hxy) (by ring)
  linarith

/-- For a concave function `f` on `I`, the forward difference `f (x + σ) - f x` is nonincreasing
in `x` whenever `x ∈ I`, `y + σ ∈ I`, `x ≤ y`, and `0 ≤ σ`. -/
theorem sub_le_sub_of_concaveOn {f : ℝ → ℝ} {I : Set ℝ} {x y σ : ℝ}
    (hf : ConcaveOn ℝ I f) (hx : x ∈ I) (hyσ : y + σ ∈ I) (hxy : x ≤ y) (hσ : 0 ≤ σ) :
    f (y + σ) - f y ≤ f (x + σ) - f x := by
  have h := sub_le_sub_of_convexOn hf.neg hx hyσ hxy hσ
  simp only [Pi.neg_apply] at h
  linarith

/-! ### Monotonicity of `chordAbsDiff` for monotone convex or concave functions -/

/-- If `f` is monotone and concave on `I`, then for any `σ > 0`, `chordAbsDiff f σ` is antitone on
`{x ∈ I | x + σ ∈ I}`. -/
theorem antitoneOn_chordAbsDiff_of_monotoneOn_of_concaveOn {f : ℝ → ℝ} {I : Set ℝ} {σ : ℝ}
    (hmono : MonotoneOn f I) (hconc : ConcaveOn ℝ I f) (hσ : 0 < σ) :
    AntitoneOn (chordAbsDiff f σ) {x ∈ I | x + σ ∈ I} := by
  intro x hx y hy hxy
  have hx_le : x ≤ x + σ := le_add_of_nonneg_right hσ.le
  have hy_le : y ≤ y + σ := le_add_of_nonneg_right hσ.le
  rw [chordAbsDiff_apply, chordAbsDiff_apply,
    abs_of_nonneg (sub_nonneg.mpr (hmono hx.1 hx.2 hx_le)),
    abs_of_nonneg (sub_nonneg.mpr (hmono hy.1 hy.2 hy_le))]
  exact sub_le_sub_of_concaveOn hconc hx.1 hy.2 hxy hσ.le

/-- If `f` is monotone and convex on `I`, then for any `σ > 0`, `chordAbsDiff f σ` is monotone on
`{x ∈ I | x + σ ∈ I}`. -/
theorem monotoneOn_chordAbsDiff_of_monotoneOn_of_convexOn {f : ℝ → ℝ} {I : Set ℝ} {σ : ℝ}
    (hmono : MonotoneOn f I) (hconv : ConvexOn ℝ I f) (hσ : 0 < σ) :
    MonotoneOn (chordAbsDiff f σ) {x ∈ I | x + σ ∈ I} := by
  intro x hx y hy hxy
  have hx_le : x ≤ x + σ := le_add_of_nonneg_right hσ.le
  have hy_le : y ≤ y + σ := le_add_of_nonneg_right hσ.le
  rw [chordAbsDiff_apply, chordAbsDiff_apply,
    abs_of_nonneg (sub_nonneg.mpr (hmono hx.1 hx.2 hx_le)),
    abs_of_nonneg (sub_nonneg.mpr (hmono hy.1 hy.2 hy_le))]
  exact sub_le_sub_of_convexOn hconv hx.1 hy.2 hxy hσ.le

/-- If `f` is antitone and concave on `I`, then for any `σ > 0`, `chordAbsDiff f σ` is monotone on
`{x ∈ I | x + σ ∈ I}`. -/
theorem monotoneOn_chordAbsDiff_of_antitoneOn_of_concaveOn {f : ℝ → ℝ} {I : Set ℝ} {σ : ℝ}
    (hanti : AntitoneOn f I) (hconc : ConcaveOn ℝ I f) (hσ : 0 < σ) :
    MonotoneOn (chordAbsDiff f σ) {x ∈ I | x + σ ∈ I} := by
  have h : MonotoneOn (chordAbsDiff (-f) σ) {x ∈ I | x + σ ∈ I} :=
    monotoneOn_chordAbsDiff_of_monotoneOn_of_convexOn hanti.neg hconc.neg hσ
  rwa [funext (chordAbsDiff_neg_left f σ)] at h

/-- If `f` is antitone and convex on `I`, then for any `σ > 0`, `chordAbsDiff f σ` is antitone on
`{x ∈ I | x + σ ∈ I}`. -/
theorem antitoneOn_chordAbsDiff_of_antitoneOn_of_convexOn {f : ℝ → ℝ} {I : Set ℝ} {σ : ℝ}
    (hanti : AntitoneOn f I) (hconv : ConvexOn ℝ I f) (hσ : 0 < σ) :
    AntitoneOn (chordAbsDiff f σ) {x ∈ I | x + σ ∈ I} := by
  have h : AntitoneOn (chordAbsDiff (-f) σ) {x ∈ I | x + σ ∈ I} :=
    antitoneOn_chordAbsDiff_of_monotoneOn_of_concaveOn hanti.neg hconv.neg hσ
  rwa [funext (chordAbsDiff_neg_left f σ)] at h

/-- If `f` is monotone or antitone and concave or convex on `I`, then either `chordAbsDiff f σ` is
monotone on `{x ∈ I | x + σ ∈ I}` for every `σ > 0`, or `chordAbsDiff f σ` is antitone on
`{x ∈ I | x + σ ∈ I}` for every `σ > 0`. -/
theorem forall_monotoneOn_or_forall_antitoneOn_chordAbsDiff {f : ℝ → ℝ} {I : Set ℝ}
    (hmono : MonotoneOn f I ∨ AntitoneOn f I)
    (hconv : ConcaveOn ℝ I f ∨ ConvexOn ℝ I f) :
    (∀ ⦃σ : ℝ⦄, 0 < σ → MonotoneOn (chordAbsDiff f σ) {x ∈ I | x + σ ∈ I}) ∨
      (∀ ⦃σ : ℝ⦄, 0 < σ → AntitoneOn (chordAbsDiff f σ) {x ∈ I | x + σ ∈ I}) := by
  rcases hmono with hf | hf <;> rcases hconv with hc | hc
  · exact Or.inr fun _ hσ ↦ antitoneOn_chordAbsDiff_of_monotoneOn_of_concaveOn hf hc hσ
  · exact Or.inl fun _ hσ ↦ monotoneOn_chordAbsDiff_of_monotoneOn_of_convexOn hf hc hσ
  · exact Or.inl fun _ hσ ↦ monotoneOn_chordAbsDiff_of_antitoneOn_of_concaveOn hf hc hσ
  · exact Or.inr fun _ hσ ↦ antitoneOn_chordAbsDiff_of_antitoneOn_of_convexOn hf hc hσ

/-- If `f` is monotone or antitone and concave or convex on `I`, then for every `σ > 0`,
`chordAbsDiff f σ` is monotone or antitone on `{x ∈ I | x + σ ∈ I}`. -/
theorem monotoneOn_or_antitoneOn_chordAbsDiff {f : ℝ → ℝ} {I : Set ℝ} {σ : ℝ}
    (hmono : MonotoneOn f I ∨ AntitoneOn f I)
    (hconv : ConcaveOn ℝ I f ∨ ConvexOn ℝ I f) (hσ : 0 < σ) :
    MonotoneOn (chordAbsDiff f σ) {x ∈ I | x + σ ∈ I} ∨
      AntitoneOn (chordAbsDiff f σ) {x ∈ I | x + σ ∈ I} :=
  (forall_monotoneOn_or_forall_antitoneOn_chordAbsDiff hmono hconv).imp (· hσ) (· hσ)

/-! ### Monotonicity splitting of continuous convex or concave functions -/

/-- If `f` is convex on `J` and attains its minimum on `J` at `c ∈ J`, then `f` is antitone on
`J ∩ Iic c` and monotone on `J ∩ Ici c`. -/
theorem antitoneOn_and_monotoneOn_of_convexOn_of_isMinOn {f : ℝ → ℝ} {J : Set ℝ} {c : ℝ}
    (hconv : ConvexOn ℝ J f) (hc : c ∈ J) (hmin : IsMinOn f J c) :
    AntitoneOn f (J ∩ Iic c) ∧ MonotoneOn f (J ∩ Ici c) := by
  constructor
  · intro x hx y hy hxy
    rcases eq_or_lt_of_le hxy with rfl | hxy_lt
    · exact le_rfl
    rcases eq_or_lt_of_le hy.2 with rfl | hyc
    · exact hmin hx.1
    · have hslope := hconv.slope_mono_adjacent hx.1 hc hxy_lt hyc
      have hrhs : (f c - f y) / (c - y) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hmin hy.1)) (sub_pos.mpr hyc).le
      have hmul := mul_le_mul_of_nonneg_right (hslope.trans hrhs) (sub_pos.mpr hxy_lt).le
      rw [div_mul_cancel₀ _ (sub_pos.mpr hxy_lt).ne', zero_mul] at hmul
      linarith
  · intro x hx y hy hxy
    rcases eq_or_lt_of_le hxy with rfl | hxy_lt
    · exact le_rfl
    rcases eq_or_lt_of_le hx.2 with rfl | hcx
    · exact hmin hy.1
    · have hslope := hconv.slope_mono_adjacent hc hy.1 hcx hxy_lt
      have hlhs : 0 ≤ (f x - f c) / (x - c) :=
        div_nonneg (sub_nonneg.mpr (hmin hx.1)) (sub_pos.mpr hcx).le
      have hmul := mul_le_mul_of_nonneg_right (hlhs.trans hslope) (sub_pos.mpr hxy_lt).le
      rw [zero_mul, div_mul_cancel₀ _ (sub_pos.mpr hxy_lt).ne'] at hmul
      linarith

private lemma lt_of_convexOn_of_le_of_lt {f : ℝ → ℝ} {J : Set ℝ} (hconv : ConvexOn ℝ J f)
    {x y z M : ℝ} (hx : x ∈ J) (hz : z ∈ J) (hxy : x < y) (hyz : y < z)
    (hfx : f x ≤ M) (hfz : f z < M) : f y < M := by
  have hsec := hconv.secant_mono_aux1 hx hz hxy hyz
  have h1 : (z - y) * f x ≤ (z - y) * M :=
    mul_le_mul_of_nonneg_left hfx (sub_pos.mpr hyz).le
  have h2 : (y - x) * f z < (y - x) * M :=
    mul_lt_mul_of_pos_left hfz (sub_pos.mpr hxy)
  have htot : (z - x) * f y < (z - x) * M := by linarith
  exact lt_of_mul_lt_mul_left htot (sub_pos.mpr (hxy.trans hyz)).le

private lemma exists_dip_of_not_monotoneOn_of_not_antitoneOn {f : ℝ → ℝ} {J : Set ℝ}
    (hconv : ConvexOn ℝ J f) (hmono : ¬ MonotoneOn f J) (hanti : ¬ AntitoneOn f J) :
    ∃ a ∈ J, ∃ m ∈ J, ∃ b ∈ J, a < m ∧ m < b ∧ f m < f a ∧ f m < f b := by
  unfold MonotoneOn at hmono
  unfold AntitoneOn at hanti
  push Not at hmono hanti
  rcases hmono with ⟨p, hp, q, hq, hpq_le, hfpq⟩
  rcases hanti with ⟨u, hu, v, hv, huv_le, hfuv⟩
  have hpq : p < q := lt_of_le_of_ne hpq_le fun h ↦ by subst h; exact lt_irrefl _ hfpq
  have huv : u < v := lt_of_le_of_ne huv_le fun h ↦ by subst h; exact lt_irrefl _ hfuv
  rcases le_or_gt u p with hup_le | hpu
  · have hfp_le_fu : f p ≤ f u := by
      rcases eq_or_lt_of_le hup_le with rfl | hup
      · exact le_rfl
      · by_contra! hfu_lt_fp
        exact lt_irrefl _ (lt_of_convexOn_of_le_of_lt hconv hu hq hup hpq hfu_lt_fp.le hfpq)
    have hfq_lt_fv : f q < f v := hfpq.trans (hfp_le_fu.trans_lt hfuv)
    rcases lt_or_ge q v with hqv | hvq_le
    · exact ⟨p, hp, q, hq, v, hv, hpq, hqv, hfpq, hfq_lt_fv⟩
    · exfalso
      have hvq : v < q := lt_of_le_of_ne hvq_le fun h ↦ by subst h; exact lt_irrefl _ hfq_lt_fv
      rcases lt_trichotomy v p with hvp | rfl | hpv
      · exact lt_irrefl _
          (lt_of_convexOn_of_le_of_lt hconv hu hp huv hvp hfuv.le (hfp_le_fu.trans_lt hfuv))
      · exact lt_irrefl _ (hfp_le_fu.trans_lt hfuv)
      · exact lt_irrefl _
          (lt_of_convexOn_of_le_of_lt hconv hp hq hpv hvq (hfp_le_fu.trans_lt hfuv).le hfq_lt_fv)
  · rcases lt_or_ge u q with huq | hqu
    · have hfu_lt_fp : f u < f p := lt_of_convexOn_of_le_of_lt hconv hp hq hpu huq le_rfl hfpq
      exact ⟨p, hp, u, hu, v, hv, hpu, huv, hfu_lt_fp, hfuv⟩
    · rcases le_or_gt (f q) (f u) with hfq_le_fu | hfu_lt_fq
      · exact ⟨p, hp, q, hq, v, hv, hpq, hqu.trans_lt huv, hfpq, hfq_le_fu.trans_lt hfuv⟩
      · exact ⟨p, hp, u, hu, v, hv, hpu, huv, hfu_lt_fq.trans hfpq, hfuv⟩

/-- Every continuous convex function `f` on a set `J ⊆ ℝ` is either monotone or antitone on `J`, or
splits at some `c ∈ J` so that `f` is antitone on `J ∩ Iic c` and monotone on `J ∩ Ici c`. -/
theorem exists_split_antitoneOn_monotoneOn_of_convexOn {f : ℝ → ℝ} {J : Set ℝ}
    (hcont : ContinuousOn f J) (hconv : ConvexOn ℝ J f) :
    (MonotoneOn f J ∨ AntitoneOn f J) ∨
      ∃ c ∈ J, AntitoneOn f (J ∩ Iic c) ∧ MonotoneOn f (J ∩ Ici c) := by
  by_cases hmono : MonotoneOn f J
  · exact Or.inl (Or.inl hmono)
  by_cases hanti : AntitoneOn f J
  · exact Or.inl (Or.inr hanti)
  obtain ⟨a, ha, m, _, b, hb, ham, hmb, hfma, hfmb⟩ :=
    exists_dip_of_not_monotoneOn_of_not_antitoneOn hconv hmono hanti
  have hIcc : Icc a b ⊆ J := hconv.1.ordConnected.out ha hb
  obtain ⟨c, hcIcc, hc_min_Icc⟩ :=
    isCompact_Icc.exists_isMinOn ⟨m, ham.le, hmb.le⟩ (hcont.mono hIcc)
  have hfc_le_fm : f c ≤ f m := hc_min_Icc ⟨ham.le, hmb.le⟩
  have hac : a < c := lt_of_le_of_ne hcIcc.1 fun h ↦ by
    subst h
    exact lt_irrefl _ (hfc_le_fm.trans_lt hfma)
  have hcb : c < b := lt_of_le_of_ne hcIcc.2 fun h ↦ by
    subst h
    exact lt_irrefl _ (hfc_le_fm.trans_lt hfmb)
  have hc_loc : IsLocalMinOn f J c :=
    Filter.eventually_of_mem (nhdsWithin_le_nhds (Ioo_mem_nhds hac hcb)) fun _ hx ↦
      hc_min_Icc (Ioo_subset_Icc_self hx)
  have hcJ : c ∈ J := hIcc hcIcc
  have hc_min : IsMinOn f J c := IsMinOn.of_isLocalMinOn_of_convexOn hcJ hc_loc hconv
  exact Or.inr ⟨c, hcJ, antitoneOn_and_monotoneOn_of_convexOn_of_isMinOn hconv hcJ hc_min⟩

/-- Every continuous concave function `f` on a set `J ⊆ ℝ` is either monotone or antitone on `J`,
or splits at some `c ∈ J` so that `f` is monotone on `J ∩ Iic c` and antitone on `J ∩ Ici c`. -/
theorem exists_split_monotoneOn_antitoneOn_of_concaveOn {f : ℝ → ℝ} {J : Set ℝ}
    (hcont : ContinuousOn f J) (hconc : ConcaveOn ℝ J f) :
    (MonotoneOn f J ∨ AntitoneOn f J) ∨
      ∃ c ∈ J, MonotoneOn f (J ∩ Iic c) ∧ AntitoneOn f (J ∩ Ici c) := by
  rcases exists_split_antitoneOn_monotoneOn_of_convexOn hcont.neg hconc.neg with
    (hmono_neg | hanti_neg) | ⟨c, hcJ, hleft, hright⟩
  · refine Or.inl (Or.inr ?_)
    simpa only [Pi.neg_apply, neg_neg] using hmono_neg.neg
  · refine Or.inl (Or.inl ?_)
    simpa only [Pi.neg_apply, neg_neg] using hanti_neg.neg
  · refine Or.inr ⟨c, hcJ, ?_, ?_⟩
    · simpa only [Pi.neg_apply, neg_neg] using hleft.neg
    · simpa only [Pi.neg_apply, neg_neg] using hright.neg

end Papers.arxiv_1011_6471

end
