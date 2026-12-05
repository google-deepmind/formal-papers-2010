module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cristian Constantin Lalescu (C.C. Lalescu),
   "Patterns in the sine map bifurcation diagram", arXiv:1011.6552v1 (2010-11-30),
   https://arxiv.org/abs/1011.6552. Original paper copyright (c) 2010 Cristian Constantin
   Lalescu, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see Sections 5-6 at https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import PaperLib.Dynamics.IntervalMap.TentLogistic

/-!
# Sine Map Bifurcation Diagram: Logistic Preliminaries, Skew Maps, and Pattern Curves

This module establishes the foundational definitions and algebraic/order-theoretic API for the
dynamical systems studied in C. C. Lalescu, *Patterns in the sine map bifurcation diagram*
(`arXiv:1011.6552v1`):

1. **Logistic map preliminaries (Section 1)**: fixed points `0` and `1 - 1 / r`, explicit
   period-`2` orbits for `3 < r ≤ 4`, and positive minimal periods for `Dynamics.logisticMap 4`,
   reusing `Dynamics.logisticMap` from `PaperLib.Dynamics.IntervalMap.TentLogistic`.
2. **Sine map, skew fiber map, and `psi` (Sections 2 and 5)**: the 1D family
   `sineMap r x = r * Real.sin x`, the general 2D skew-product map
   `skewFiberMap f (x, y) = (x, x * f y)`, and its specialization `psi = skewFiberMap Real.sin`.
3. **Invariant limit sets and pattern curves (Sections 2–5)**: the iterate images
   `fiberIterateSet f n`, the descending intersection limit `fiberInvariantLimit f`, the sine
   bifurcation diagram `sineBifurcationSet`, the curve families `fiberPatternCurves f n` and
   `patternCurves n`, and the signed operators `thetaPlus`, `thetaMinus`, `psiPlus`, `psiMinus`,
   `psiYPlus`, and `psiYMinus`.
4. **Core algebraic and limit lemmas**: fiberwise iteration formulas, reflection helpers `reflX`
   and `reflY` with odd-function commutation laws, antitonicity and set-theoretic
   `limsup`/`liminf` characterizations of `fiberInvariantLimit`, pattern curve images at `n = 0, 1`,
   and containment of all periodic points in `fiberInvariantLimit`.

## Main declarations

- `Papers.«arxiv-1011.6552».logisticMap_isFixedPt_zero`,
  `Papers.«arxiv-1011.6552».logisticMap_isFixedPt_one_sub_inv`,
  `Papers.«arxiv-1011.6552».one_sub_inv_mem_unitInterval`,
  `Papers.«arxiv-1011.6552».logisticMap_exists_isPeriodicPt_two`,
  `Papers.«arxiv-1011.6552».logisticMap_full_exists_minimalPeriod`.
- `Papers.«arxiv-1011.6552».sineMap`, `Papers.«arxiv-1011.6552».skewFiberMap`,
  `Papers.«arxiv-1011.6552».psi`.
- `Papers.«arxiv-1011.6552».fiberIterateSet`, `Papers.«arxiv-1011.6552».fiberInvariantLimit`,
  `Papers.«arxiv-1011.6552».sineBifurcationSet`, `Papers.«arxiv-1011.6552».fiberPatternCurves`,
  `Papers.«arxiv-1011.6552».patternCurves`.
- `Papers.«arxiv-1011.6552».thetaPlus`, `Papers.«arxiv-1011.6552».thetaMinus`,
  `Papers.«arxiv-1011.6552».psiPlus`, `Papers.«arxiv-1011.6552».psiMinus`,
  `Papers.«arxiv-1011.6552».psiYPlus`, `Papers.«arxiv-1011.6552».psiYMinus`.
- `Papers.«arxiv-1011.6552».reflX`, `Papers.«arxiv-1011.6552».reflY`,
  `Papers.«arxiv-1011.6552».iterate_skewFiberMap`, `Papers.«arxiv-1011.6552».iterate_psi`,
  `Papers.«arxiv-1011.6552».limsup_fiberIterateSet_eq`,
  `Papers.«arxiv-1011.6552».liminf_fiberIterateSet_eq`,
  `Papers.«arxiv-1011.6552».patternCurves_one_eq_graphs`,
  `Papers.«arxiv-1011.6552».periodicPts_skewFiberMap_subset_fiberInvariantLimit`.

## Source correspondence

- `sinemap.tex` (`arXiv:1011.6552v1`):
  - Section 1 (Introduction, Eq. (1)): `logisticMap_isFixedPt_zero`,
    `logisticMap_isFixedPt_one_sub_inv`, `one_sub_inv_mem_unitInterval`,
    `logisticMap_exists_isPeriodicPt_two`, `logisticMap_full_exists_minimalPeriod`.
  - Section 2 (Sine map, Eqs. (2)–(4)): `sineMap`, `psi`, `sineBifurcationSet`,
    `limsup_fiberIterateSet_eq`, `liminf_fiberIterateSet_eq`.
  - Section 3 (Patterns, Eqs. (5)–(6)): `patternCurves`, `patternCurves_one_eq_graphs`,
    `fiberPatternCurves_zero`, `mem_fiberPatternCurves_zero_iff`.
  - Section 4 (Exact results, Eqs. (7)–(12)): `psiPlus`, `psiMinus`, `psiYPlus`, `psiYMinus`,
    `patternCurves_eq_iterate_image`, `isPeriodicPt_psi_mem_sineBifurcationSet`.
  - Section 5 (Generalization, Eqs. (13)–(15)): `skewFiberMap`, `fiberIterateSet`,
    `fiberInvariantLimit`, `thetaPlus`, `thetaMinus`, `fiberPatternCurves`,
    `fiberPatternCurves_eq_iterate_image`, `periodicPts_skewFiberMap_subset_fiberInvariantLimit`.
-/

public section

namespace Papers.arxiv_1011_6552

section LogisticPreliminaries

/-- `0` is a fixed point of `Dynamics.logisticMap r` for every parameter `r : ℝ`. -/
theorem logisticMap_isFixedPt_zero (r : ℝ) :
    Function.IsFixedPt (Dynamics.logisticMap r) 0 := by
  rw [Function.IsFixedPt, Dynamics.logisticMap_zero]

/-- For every nonzero parameter `r : ℝ`, `1 - 1 / r` is a fixed point of
`Dynamics.logisticMap r`. -/
theorem logisticMap_isFixedPt_one_sub_inv {r : ℝ} (hr : r ≠ 0) :
    Function.IsFixedPt (Dynamics.logisticMap r) (1 - 1 / r) := by
  rw [Function.IsFixedPt, Dynamics.logisticMap_apply]
  field_simp
  ring

/-- For `1 ≤ r`, the nontrivial fixed point `1 - 1 / r` lies in `[0, 1]`. -/
theorem one_sub_inv_mem_unitInterval {r : ℝ} (hr : 1 ≤ r) :
    (1 - 1 / r : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr
  refine ⟨sub_nonneg.mpr (div_le_one_of_le₀ hr hr_pos.le), ?_⟩
  exact sub_le_self 1 (div_nonneg zero_le_one hr_pos.le)

/-- For `3 < r ≤ 4`, the logistic map `Dynamics.logisticMap r` has a point `x ∈ [0, 1]` of
minimal period `2`. -/
theorem logisticMap_exists_isPeriodicPt_two {r : ℝ} (hr3 : 3 < r) (hr4 : r ≤ 4) :
    ∃ x ∈ Set.Icc (0 : ℝ) 1, Function.minimalPeriod (Dynamics.logisticMap r) x = 2 := by
  set d : ℝ := (r + 1) * (r - 3)
  set s : ℝ := Real.sqrt d
  set x : ℝ := (r + 1 + s) / (2 * r)
  set y : ℝ := (r + 1 - s) / (2 * r)
  have hr_pos : 0 < r := by linarith
  have hd_pos : 0 < d := mul_pos (by linarith) (by linarith)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hd_pos
  have hs_sq : s ^ 2 = (r + 1) * (r - 3) := Real.sq_sqrt hd_pos.le
  have hrm1_sq : d < (r - 1) ^ 2 := by
    dsimp only [d]
    nlinarith
  have hs_lt : s < r - 1 := by
    have h1 : s < Real.sqrt ((r - 1) ^ 2) := Real.sqrt_lt_sqrt hd_pos.le hrm1_sq
    rwa [Real.sqrt_sq (by linarith)] at h1
  have hy_mem : y ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨div_nonneg (by linarith) (by linarith), ?_⟩
    rw [div_le_one (by linarith)]
    linarith
  have hLx : Dynamics.logisticMap r x = y := by
    rw [Dynamics.logisticMap_apply]
    dsimp only [x, y]
    field_simp
    linear_combination -1 * hs_sq
  have hLy : Dynamics.logisticMap r y = x := by
    rw [Dynamics.logisticMap_apply]
    dsimp only [x, y]
    field_simp
    linear_combination -1 * hs_sq
  have hx_mem : x ∈ Set.Icc (0 : ℝ) 1 :=
    hLy ▸ Dynamics.mapsTo_logisticMap_unitInterval hr_pos.le hr4 hy_mem
  have hper2 : Function.IsPeriodicPt (Dynamics.logisticMap r) 2 x := by
    rw [Function.IsPeriodicPt, Function.IsFixedPt, Function.iterate_succ_apply',
      Function.iterate_one, hLx, hLy]
  have hne1 : ¬ Function.IsFixedPt (Dynamics.logisticMap r) x := by
    rw [Function.IsFixedPt, hLx]
    dsimp only [x, y]
    have hxy : y < x := by
      rw [div_lt_div_iff_of_pos_right (by linarith)]
      linarith
    exact hxy.ne
  have hdvd : Function.minimalPeriod (Dynamics.logisticMap r) x ∣ 2 := hper2.minimalPeriod_dvd
  have hpos : 0 < Function.minimalPeriod (Dynamics.logisticMap r) x :=
    hper2.minimalPeriod_pos (by decide)
  have hle : Function.minimalPeriod (Dynamics.logisticMap r) x ≤ 2 :=
    hper2.minimalPeriod_le (by decide)
  have hmp_ne1 : Function.minimalPeriod (Dynamics.logisticMap r) x ≠ 1 := by
    rwa [Ne, Function.minimalPeriod_eq_one_iff_isFixedPt]
  exact ⟨x, hx_mem, by omega⟩

/-- At `r = 4`, `Dynamics.logisticMap 4` has a point `x ∈ [0, 1]` of minimal period `n` for
every `n ≥ 1`. -/
theorem logisticMap_full_exists_minimalPeriod {n : ℕ} (hn : 1 ≤ n) :
    ∃ x ∈ Set.Icc (0 : ℝ) 1, Function.minimalPeriod (Dynamics.logisticMap 4) x = n := by
  rw [← Dynamics.fullLogisticMap_def]
  exact Dynamics.exists_mem_unitInterval_minimalPeriod_fullLogisticMap hn

end LogisticPreliminaries

section CoreMaps

/-- The one-dimensional sine map `ξ_r(x) = r * Real.sin x`. -/
@[expose] noncomputable def sineMap (r x : ℝ) : ℝ :=
  r * Real.sin x

/-- Definitional characterization of `Papers.«arxiv-1011.6552».sineMap`. -/
theorem sineMap_def (r : ℝ) :
    sineMap r = fun x ↦ r * Real.sin x := rfl

/-- Pointwise evaluation of `Papers.«arxiv-1011.6552».sineMap`. -/
@[simp, grind =]
theorem sineMap_apply (r x : ℝ) :
    sineMap r x = r * Real.sin x := rfl

/-- Negating the parameter negates the output of `sineMap`. -/
theorem sineMap_neg_param (r x : ℝ) :
    sineMap (-r) x = -sineMap r x := by
  rw [sineMap_apply, sineMap_apply]
  ring

/-- Negating the argument negates the output of `sineMap`. -/
theorem sineMap_neg_arg (r x : ℝ) :
    sineMap r (-x) = -sineMap r x := by
  rw [sineMap_apply, sineMap_apply, Real.sin_neg]
  ring

/-- Simultaneously negating parameter and argument leaves `sineMap` invariant. -/
theorem sineMap_neg_neg (r x : ℝ) :
    sineMap (-r) (-x) = sineMap r x := by
  rw [sineMap_neg_param, sineMap_neg_arg, neg_neg]

/-- For every parameter `r : ℝ`, `sineMap r` is continuous on `ℝ`. -/
theorem continuous_sineMap (r : ℝ) : Continuous (sineMap r) := by
  rw [sineMap_def]
  fun_prop

/-- The two-dimensional skew fiber map `θ(x, y) = (x, x * f y)` associated to `f : ℝ → ℝ`. -/
@[expose] def skewFiberMap (f : ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1, p.1 * f p.2)

/-- Definitional characterization of `Papers.«arxiv-1011.6552».skewFiberMap`. -/
theorem skewFiberMap_def (f : ℝ → ℝ) :
    skewFiberMap f = fun p ↦ (p.1, p.1 * f p.2) := rfl

/-- Pointwise evaluation of `Papers.«arxiv-1011.6552».skewFiberMap`. -/
@[simp, grind =]
theorem skewFiberMap_apply (f : ℝ → ℝ) (p : ℝ × ℝ) :
    skewFiberMap f p = (p.1, p.1 * f p.2) := rfl

/-- First coordinate of `skewFiberMap`. -/
@[simp]
theorem fst_skewFiberMap (f : ℝ → ℝ) (p : ℝ × ℝ) :
    (skewFiberMap f p).1 = p.1 := rfl

/-- Second coordinate of `skewFiberMap`. -/
@[simp]
theorem snd_skewFiberMap (f : ℝ → ℝ) (p : ℝ × ℝ) :
    (skewFiberMap f p).2 = p.1 * f p.2 := rfl

/-- If `f : ℝ → ℝ` is continuous, then `skewFiberMap f` is continuous on `ℝ × ℝ`. -/
theorem continuous_skewFiberMap {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (skewFiberMap f) := by
  rw [skewFiberMap_def]
  fun_prop

/-- The two-dimensional sine skew map `ψ(x, y) = (x, x * Real.sin y)`. -/
@[expose] noncomputable def psi : ℝ × ℝ → ℝ × ℝ :=
  skewFiberMap Real.sin

/-- Definitional characterization of `Papers.«arxiv-1011.6552».psi`. -/
theorem psi_def : psi = skewFiberMap Real.sin := rfl

/-- Pointwise evaluation of `Papers.«arxiv-1011.6552».psi`. -/
@[simp, grind =]
theorem psi_apply (p : ℝ × ℝ) :
    psi p = (p.1, p.1 * Real.sin p.2) := rfl

/-- First coordinate of `psi`. -/
@[simp]
theorem fst_psi (p : ℝ × ℝ) :
    (psi p).1 = p.1 := rfl

/-- Second coordinate of `psi`. -/
@[simp]
theorem snd_psi (p : ℝ × ℝ) :
    (psi p).2 = p.1 * Real.sin p.2 := rfl

/-- The second coordinate of `psi p` equals `sineMap p.1 p.2`. -/
theorem snd_psi_eq_sineMap (p : ℝ × ℝ) :
    (psi p).2 = sineMap p.1 p.2 := rfl

/-- `psi` is continuous on `ℝ × ℝ`. -/
theorem continuous_psi : Continuous psi :=
  continuous_skewFiberMap Real.continuous_sin

end CoreMaps

section InvariantSetsAndCurves

/-- The `n`-th iterate image `(skewFiberMap f)^[n] '' Set.univ` of `ℝ²`. -/
@[expose] def fiberIterateSet (f : ℝ → ℝ) (n : ℕ) : Set (ℝ × ℝ) :=
  (skewFiberMap f)^[n] '' Set.univ

/-- Definitional characterization of `Papers.«arxiv-1011.6552».fiberIterateSet`. -/
theorem fiberIterateSet_def (f : ℝ → ℝ) (n : ℕ) :
    fiberIterateSet f n = (skewFiberMap f)^[n] '' Set.univ := rfl

/-- Membership characterization for `Papers.«arxiv-1011.6552».fiberIterateSet`. -/
@[simp, grind =]
theorem mem_fiberIterateSet_iff (f : ℝ → ℝ) (n : ℕ) (p : ℝ × ℝ) :
    p ∈ fiberIterateSet f n ↔ ∃ q : ℝ × ℝ, (skewFiberMap f)^[n] q = p := by
  rw [fiberIterateSet_def]
  simp only [Set.mem_image, Set.mem_univ, true_and]

/-- The invariant limit set `⋂ n : ℕ, fiberIterateSet f n` of `skewFiberMap f`. -/
@[expose] def fiberInvariantLimit (f : ℝ → ℝ) : Set (ℝ × ℝ) :=
  ⋂ n : ℕ, fiberIterateSet f n

/-- Definitional characterization of `Papers.«arxiv-1011.6552».fiberInvariantLimit`. -/
theorem fiberInvariantLimit_def (f : ℝ → ℝ) :
    fiberInvariantLimit f = ⋂ n : ℕ, fiberIterateSet f n := rfl

/-- Membership characterization for `Papers.«arxiv-1011.6552».fiberInvariantLimit`. -/
@[simp, grind =]
theorem mem_fiberInvariantLimit_iff (f : ℝ → ℝ) (p : ℝ × ℝ) :
    p ∈ fiberInvariantLimit f ↔ ∀ n : ℕ, p ∈ fiberIterateSet f n := by
  rw [fiberInvariantLimit_def, Set.mem_iInter]

/-- The sine map bifurcation diagram `ℬ = ⋂ n : ℕ, ψ^[n] '' Set.univ`. -/
@[expose] noncomputable def sineBifurcationSet : Set (ℝ × ℝ) :=
  fiberInvariantLimit Real.sin

/-- Definitional characterization of `Papers.«arxiv-1011.6552».sineBifurcationSet`. -/
theorem sineBifurcationSet_def :
    sineBifurcationSet = fiberInvariantLimit Real.sin := rfl

/-- Membership characterization for `Papers.«arxiv-1011.6552».sineBifurcationSet`. -/
@[simp, grind =]
theorem mem_sineBifurcationSet_iff (p : ℝ × ℝ) :
    p ∈ sineBifurcationSet ↔ p ∈ fiberInvariantLimit Real.sin := Iff.rfl

/-- The `n`-th generalized pattern curve pair `D^(n) = {θ^[n](±x, x) | x ∈ ℝ}`. -/
@[expose] def fiberPatternCurves (f : ℝ → ℝ) (n : ℕ) : Set (ℝ × ℝ) :=
  {p | ∃ x : ℝ, p = (skewFiberMap f)^[n] (x, x) ∨ p = (skewFiberMap f)^[n] (-x, x)}

/-- Definitional characterization of `Papers.«arxiv-1011.6552».fiberPatternCurves`. -/
theorem fiberPatternCurves_def (f : ℝ → ℝ) (n : ℕ) :
    fiberPatternCurves f n =
      {p | ∃ x : ℝ, p = (skewFiberMap f)^[n] (x, x) ∨ p = (skewFiberMap f)^[n] (-x, x)} := rfl

/-- Membership characterization for `Papers.«arxiv-1011.6552».fiberPatternCurves`. -/
@[simp, grind =]
theorem mem_fiberPatternCurves_iff (f : ℝ → ℝ) (n : ℕ) (p : ℝ × ℝ) :
    p ∈ fiberPatternCurves f n ↔
      ∃ x : ℝ, p = (skewFiberMap f)^[n] (x, x) ∨ p = (skewFiberMap f)^[n] (-x, x) := Iff.rfl

/-- The `n`-th sine-map pattern curve pair `C^(n) = {ψ^[n](±x, x) | x ∈ ℝ}`. -/
@[expose] noncomputable def patternCurves (n : ℕ) : Set (ℝ × ℝ) :=
  fiberPatternCurves Real.sin n

/-- Definitional characterization of `Papers.«arxiv-1011.6552».patternCurves`. -/
theorem patternCurves_def (n : ℕ) :
    patternCurves n = fiberPatternCurves Real.sin n := rfl

/-- Membership characterization for `Papers.«arxiv-1011.6552».patternCurves`. -/
@[simp, grind =]
theorem mem_patternCurves_iff (n : ℕ) (p : ℝ × ℝ) :
    p ∈ patternCurves n ↔ p ∈ fiberPatternCurves Real.sin n := Iff.rfl

end InvariantSetsAndCurves

section SignedOperators

/-- Positive-sign `n`-th iterate `θ_+^n(x, y) = θ^n(x, y)`. -/
@[expose] def thetaPlus (f : ℝ → ℝ) (n : ℕ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (skewFiberMap f)^[n] (p.1, p.2)

/-- Definitional characterization of `Papers.«arxiv-1011.6552».thetaPlus`. -/
theorem thetaPlus_def (f : ℝ → ℝ) (n : ℕ) :
    thetaPlus f n = fun p ↦ (skewFiberMap f)^[n] (p.1, p.2) := rfl

/-- Pointwise evaluation of `Papers.«arxiv-1011.6552».thetaPlus`. -/
@[simp, grind =]
theorem thetaPlus_apply (f : ℝ → ℝ) (n : ℕ) (p : ℝ × ℝ) :
    thetaPlus f n p = (skewFiberMap f)^[n] p := rfl

/-- Negative-sign `n`-th iterate `θ_-^n(x, y) = θ^n(-x, y)`. -/
@[expose] def thetaMinus (f : ℝ → ℝ) (n : ℕ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (skewFiberMap f)^[n] (-p.1, p.2)

/-- Definitional characterization of `Papers.«arxiv-1011.6552».thetaMinus`. -/
theorem thetaMinus_def (f : ℝ → ℝ) (n : ℕ) :
    thetaMinus f n = fun p ↦ (skewFiberMap f)^[n] (-p.1, p.2) := rfl

/-- Pointwise evaluation of `Papers.«arxiv-1011.6552».thetaMinus`. -/
@[simp, grind =]
theorem thetaMinus_apply (f : ℝ → ℝ) (n : ℕ) (p : ℝ × ℝ) :
    thetaMinus f n p = (skewFiberMap f)^[n] (-p.1, p.2) := rfl

/-- Positive-sign `n`-th iterate `ψ_+^n(x, y) = ψ^n(x, y)`. -/
@[expose] noncomputable def psiPlus (n : ℕ) (p : ℝ × ℝ) : ℝ × ℝ :=
  thetaPlus Real.sin n p

/-- Definitional characterization of `Papers.«arxiv-1011.6552».psiPlus`. -/
theorem psiPlus_def (n : ℕ) :
    psiPlus n = thetaPlus Real.sin n := rfl

/-- Pointwise evaluation of `Papers.«arxiv-1011.6552».psiPlus`. -/
@[simp, grind =]
theorem psiPlus_apply (n : ℕ) (p : ℝ × ℝ) :
    psiPlus n p = psi^[n] p := rfl

/-- Negative-sign `n`-th iterate `ψ_-^n(x, y) = ψ^n(-x, y)`. -/
@[expose] noncomputable def psiMinus (n : ℕ) (p : ℝ × ℝ) : ℝ × ℝ :=
  thetaMinus Real.sin n p

/-- Definitional characterization of `Papers.«arxiv-1011.6552».psiMinus`. -/
theorem psiMinus_def (n : ℕ) :
    psiMinus n = thetaMinus Real.sin n := rfl

/-- Pointwise evaluation of `Papers.«arxiv-1011.6552».psiMinus`. -/
@[simp, grind =]
theorem psiMinus_apply (n : ℕ) (p : ℝ × ℝ) :
    psiMinus n p = psi^[n] (-p.1, p.2) := rfl

/-- Vertical positive-branch `n`-th iterate `(x, y) ↦ ψ^n(x, y)`. -/
@[expose] noncomputable def psiYPlus (n : ℕ) (p : ℝ × ℝ) : ℝ × ℝ :=
  psi^[n] (p.1, p.2)

/-- Definitional characterization of `Papers.«arxiv-1011.6552».psiYPlus`. -/
theorem psiYPlus_def (n : ℕ) :
    psiYPlus n = fun p ↦ psi^[n] (p.1, p.2) := rfl

/-- Pointwise evaluation of `Papers.«arxiv-1011.6552».psiYPlus`. -/
@[simp, grind =]
theorem psiYPlus_apply (n : ℕ) (p : ℝ × ℝ) :
    psiYPlus n p = psi^[n] p := rfl

/-- Vertical negative-branch `n`-th iterate `(x, y) ↦ ψ^n(x, -y)`. -/
@[expose] noncomputable def psiYMinus (n : ℕ) (p : ℝ × ℝ) : ℝ × ℝ :=
  psi^[n] (p.1, -p.2)

/-- Definitional characterization of `Papers.«arxiv-1011.6552».psiYMinus`. -/
theorem psiYMinus_def (n : ℕ) :
    psiYMinus n = fun p ↦ psi^[n] (p.1, -p.2) := rfl

/-- Pointwise evaluation of `Papers.«arxiv-1011.6552».psiYMinus`. -/
@[simp, grind =]
theorem psiYMinus_apply (n : ℕ) (p : ℝ × ℝ) :
    psiYMinus n p = psi^[n] (p.1, -p.2) := rfl

end SignedOperators

section FiberIterationAndSymmetries

/-- Explicit fiberwise formula for the `n`-th iterate of `skewFiberMap f`. -/
theorem iterate_skewFiberMap (f : ℝ → ℝ) (n : ℕ) (x y : ℝ) :
    (skewFiberMap f)^[n] (x, y) = (x, (fun z ↦ x * f z)^[n] y) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, skewFiberMap_apply]

/-- The first coordinate is invariant under all iterates of `skewFiberMap f`. -/
@[simp]
theorem fst_iterate_skewFiberMap (f : ℝ → ℝ) (n : ℕ) (p : ℝ × ℝ) :
    ((skewFiberMap f)^[n] p).1 = p.1 := by
  rcases p with ⟨x, y⟩
  rw [iterate_skewFiberMap]

/-- Second coordinate of the `n`-th iterate of `skewFiberMap f`. -/
theorem snd_iterate_skewFiberMap (f : ℝ → ℝ) (n : ℕ) (p : ℝ × ℝ) :
    ((skewFiberMap f)^[n] p).2 = (fun z ↦ p.1 * f z)^[n] p.2 := by
  rcases p with ⟨x, y⟩
  rw [iterate_skewFiberMap]

/-- Explicit fiberwise formula for the `n`-th iterate of `psi`. -/
theorem iterate_psi (n : ℕ) (x y : ℝ) :
    psi^[n] (x, y) = (x, (sineMap x)^[n] y) := by
  rw [psi_def, iterate_skewFiberMap, sineMap_def]

/-- The first coordinate is invariant under all iterates of `psi`. -/
@[simp]
theorem fst_iterate_psi (n : ℕ) (p : ℝ × ℝ) :
    (psi^[n] p).1 = p.1 :=
  fst_iterate_skewFiberMap Real.sin n p

/-- Reflection across the horizontal axis `(x, y) ↦ (x, -y)`. -/
@[expose] def reflY (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1, -p.2)

/-- Definitional characterization of `Papers.«arxiv-1011.6552».reflY`. -/
theorem reflY_def :
    reflY = fun p ↦ (p.1, -p.2) := rfl

/-- Pointwise evaluation of `Papers.«arxiv-1011.6552».reflY`. -/
@[simp, grind =]
theorem reflY_apply (p : ℝ × ℝ) :
    reflY p = (p.1, -p.2) := rfl

/-- `reflY` is an involution on `ℝ × ℝ`. -/
theorem reflY_involutive : Function.Involutive reflY := by
  intro p
  ext <;> simp

/-- Applying `reflY` twice yields the identity. -/
theorem reflY_reflY (p : ℝ × ℝ) :
    reflY (reflY p) = p :=
  reflY_involutive p

/-- Reflection across the vertical axis `(x, y) ↦ (-x, y)`. -/
@[expose] def reflX (p : ℝ × ℝ) : ℝ × ℝ :=
  (-p.1, p.2)

/-- Definitional characterization of `Papers.«arxiv-1011.6552».reflX`. -/
theorem reflX_def :
    reflX = fun p ↦ (-p.1, p.2) := rfl

/-- Pointwise evaluation of `Papers.«arxiv-1011.6552».reflX`. -/
@[simp, grind =]
theorem reflX_apply (p : ℝ × ℝ) :
    reflX p = (-p.1, p.2) := rfl

/-- `reflX` is an involution on `ℝ × ℝ`. -/
theorem reflX_involutive : Function.Involutive reflX := by
  intro p
  ext <;> simp

/-- Applying `reflX` twice yields the identity. -/
theorem reflX_reflX (p : ℝ × ℝ) :
    reflX (reflX p) = p :=
  reflX_involutive p

/-- Composing `reflX` and `reflY` negates both coordinates. -/
theorem reflX_reflY (p : ℝ × ℝ) :
    reflX (reflY p) = -p := by
  ext <;> simp

/-- Composing `reflY` and `reflX` negates both coordinates. -/
theorem reflY_reflX (p : ℝ × ℝ) :
    reflY (reflX p) = -p := by
  ext <;> simp

/-- For an odd function `f`, `skewFiberMap f` commutes with `reflY`. -/
theorem skewFiberMap_reflY_of_odd {f : ℝ → ℝ} (hf : Function.Odd f) (p : ℝ × ℝ) :
    skewFiberMap f (reflY p) = reflY (skewFiberMap f p) := by
  ext
  · simp
  · simp [hf p.2]

/-- For an odd function `f`, every iterate of `skewFiberMap f` commutes with `reflY`. -/
theorem iterate_skewFiberMap_reflY_of_odd {f : ℝ → ℝ} (hf : Function.Odd f) (n : ℕ)
    (p : ℝ × ℝ) :
    (skewFiberMap f)^[n] (reflY p) = reflY ((skewFiberMap f)^[n] p) := by
  have hsc : Function.Semiconj reflY (skewFiberMap f) (skewFiberMap f) :=
    fun q ↦ (skewFiberMap_reflY_of_odd hf q).symm
  exact (hsc.iterate_right n p).symm

/-- `psi` commutes with `reflY`. -/
theorem psi_reflY (p : ℝ × ℝ) :
    psi (reflY p) = reflY (psi p) :=
  skewFiberMap_reflY_of_odd Real.sin_neg p

/-- Every iterate of `psi` commutes with `reflY`. -/
theorem iterate_psi_reflY (n : ℕ) (p : ℝ × ℝ) :
    psi^[n] (reflY p) = reflY (psi^[n] p) :=
  iterate_skewFiberMap_reflY_of_odd Real.sin_neg n p

/-- `psiYMinus n p` equals `reflY (psi^[n] p)`. -/
theorem psiYMinus_eq_reflY_iterate (n : ℕ) (p : ℝ × ℝ) :
    psiYMinus n p = reflY (psi^[n] p) := by
  rw [psiYMinus_apply, ← reflY_apply p, iterate_psi_reflY]

/-- Reflection `reflX` flips the sign of `skewFiberMap f` for any `f : ℝ → ℝ`. -/
theorem skewFiberMap_reflX (f : ℝ → ℝ) (p : ℝ × ℝ) :
    skewFiberMap f (reflX p) = -(skewFiberMap f p) := by
  ext <;> simp

/-- For an odd function `f`, `skewFiberMap f (-p) = reflX (skewFiberMap f p)`. -/
theorem skewFiberMap_reflX_neg_of_odd {f : ℝ → ℝ} (hf : Function.Odd f) (p : ℝ × ℝ) :
    skewFiberMap f (-p) = reflX (skewFiberMap f p) := by
  ext
  · simp
  · simp [hf p.2]

/-- Coordinate form of `skewFiberMap_reflX_neg_of_odd`: for odd `f`,
`skewFiberMap f (-x, -y) = (-x, x * f y)`. -/
theorem skewFiberMap_neg_neg_of_odd {f : ℝ → ℝ} (hf : Function.Odd f) (x y : ℝ) :
    skewFiberMap f (-x, -y) = (-x, x * f y) := by
  simpa [reflX_apply] using skewFiberMap_reflX_neg_of_odd hf (x, y)

/-- For an odd function `f`, `reflX` commutes with `(skewFiberMap f)^[2]`. -/
theorem iterate_two_skewFiberMap_reflX_of_odd {f : ℝ → ℝ} (hf : Function.Odd f) (p : ℝ × ℝ) :
    (skewFiberMap f)^[2] (reflX p) = reflX ((skewFiberMap f)^[2] p) := by
  rw [Function.iterate_succ_apply', Function.iterate_one, Function.iterate_succ_apply',
    Function.iterate_one, skewFiberMap_reflX, skewFiberMap_reflX_neg_of_odd hf]

/-- For an odd function `f` and even `n`, `(skewFiberMap f)^[n]` commutes with `reflX`. -/
theorem iterate_skewFiberMap_reflX_of_even {f : ℝ → ℝ} (hf : Function.Odd f) {n : ℕ}
    (hn : Even n) (p : ℝ × ℝ) :
    (skewFiberMap f)^[n] (reflX p) = reflX ((skewFiberMap f)^[n] p) := by
  rcases hn with ⟨k, rfl⟩
  induction k generalizing p with
  | zero => simp
  | succ m ih =>
    have hadd : m + 1 + (m + 1) = (m + m) + 2 := by omega
    rw [hadd, Function.iterate_add_apply, iterate_two_skewFiberMap_reflX_of_odd hf, ih,
      ← Function.iterate_add_apply]

/-- For an odd function `f` and odd `n`,
`(skewFiberMap f)^[n] (reflX p) = -((skewFiberMap f)^[n] p)`. -/
theorem iterate_skewFiberMap_reflX_of_odd {f : ℝ → ℝ} (hf : Function.Odd f) {n : ℕ}
    (hn : Odd n) (p : ℝ × ℝ) :
    (skewFiberMap f)^[n] (reflX p) = -((skewFiberMap f)^[n] p) := by
  rcases hn with ⟨k, rfl⟩
  rw [← Nat.succ_eq_add_one, Function.iterate_succ_apply', Function.iterate_succ_apply',
    iterate_skewFiberMap_reflX_of_even hf (even_two_mul k), skewFiberMap_reflX]

/-- `psiMinus n p` equals `psi^[n] (reflX p)`. -/
theorem psiMinus_eq_iterate_reflX (n : ℕ) (p : ℝ × ℝ) :
    psiMinus n p = psi^[n] (reflX p) := rfl

/-- `reflX` flips the sign of `psi`. -/
theorem psi_reflX (p : ℝ × ℝ) :
    psi (reflX p) = -(psi p) :=
  skewFiberMap_reflX Real.sin p

/-- Negating both coordinates conjugates `psi` by `reflX`. -/
theorem psi_neg (p : ℝ × ℝ) :
    psi (-p) = reflX (psi p) :=
  skewFiberMap_reflX_neg_of_odd Real.sin_neg p

/-- For even `n`, `psi^[n]` commutes with `reflX`. -/
theorem iterate_psi_reflX_of_even {n : ℕ} (hn : Even n) (p : ℝ × ℝ) :
    psi^[n] (reflX p) = reflX (psi^[n] p) :=
  iterate_skewFiberMap_reflX_of_even Real.sin_neg hn p

/-- For odd `n`, `psi^[n] (reflX p) = -(psi^[n] p)`. -/
theorem iterate_psi_reflX_of_odd {n : ℕ} (hn : Odd n) (p : ℝ × ℝ) :
    psi^[n] (reflX p) = -(psi^[n] p) :=
  iterate_skewFiberMap_reflX_of_odd Real.sin_neg hn p

end FiberIterationAndSymmetries

section LimitsAndPatternCurves

/-- At `n = 0`, `fiberIterateSet f 0 = Set.univ`. -/
theorem fiberIterateSet_zero (f : ℝ → ℝ) :
    fiberIterateSet f 0 = Set.univ := by
  rw [fiberIterateSet_def, Function.iterate_zero, Set.image_id]

/-- The iterate sets descend step-by-step: `fiberIterateSet f (n + 1) ⊆ fiberIterateSet f n`. -/
theorem fiberIterateSet_succ_subset (f : ℝ → ℝ) (n : ℕ) :
    fiberIterateSet f (n + 1) ⊆ fiberIterateSet f n := by
  intro p hp
  rw [mem_fiberIterateSet_iff] at hp ⊢
  obtain ⟨q, rfl⟩ := hp
  refine ⟨skewFiberMap f q, ?_⟩
  rw [Function.iterate_succ_apply]

/-- The sequence `n ↦ fiberIterateSet f n` is antitone with respect to set inclusion. -/
theorem antitone_fiberIterateSet (f : ℝ → ℝ) :
    Antitone (fiberIterateSet f) :=
  antitone_nat_of_succ_le (fiberIterateSet_succ_subset f)

/-- If `m ≤ n`, then `fiberIterateSet f n ⊆ fiberIterateSet f m`. -/
theorem fiberIterateSet_subset_of_le (f : ℝ → ℝ) {m n : ℕ} (h : m ≤ n) :
    fiberIterateSet f n ⊆ fiberIterateSet f m :=
  antitone_fiberIterateSet f h

/-- The set-theoretic `limsup` of `fiberIterateSet f` equals `fiberInvariantLimit f`. -/
theorem limsup_fiberIterateSet_eq (f : ℝ → ℝ) :
    Filter.limsup (fiberIterateSet f) Filter.atTop = fiberInvariantLimit f := by
  ext p
  rw [Filter.mem_limsup_iff_frequently_mem, Filter.frequently_atTop, mem_fiberInvariantLimit_iff]
  constructor
  · intro hp N
    obtain ⟨n, hn, hpn⟩ := hp N
    exact fiberIterateSet_subset_of_le f hn hpn
  · intro hp N
    exact ⟨N, le_rfl, hp N⟩

/-- The set-theoretic `liminf` of `fiberIterateSet f` equals `fiberInvariantLimit f`. -/
theorem liminf_fiberIterateSet_eq (f : ℝ → ℝ) :
    Filter.liminf (fiberIterateSet f) Filter.atTop = fiberInvariantLimit f := by
  ext p
  rw [Filter.mem_liminf_iff_eventually_mem, Filter.eventually_atTop, mem_fiberInvariantLimit_iff]
  constructor
  · intro ⟨N, hN⟩ m
    exact fiberIterateSet_subset_of_le f (le_max_left m N) (hN (max m N) (le_max_right m N))
  · intro hp
    exact ⟨0, fun n _ ↦ hp n⟩

/-- At `n = 0`, `fiberPatternCurves f 0` is the union of the two diagonals `{(x, x), (-x, x)}`. -/
theorem fiberPatternCurves_zero (f : ℝ → ℝ) :
    fiberPatternCurves f 0 = {p : ℝ × ℝ | ∃ x : ℝ, p = (x, x) ∨ p = (-x, x)} := by
  ext p
  simp [mem_fiberPatternCurves_iff]

/-- Pointwise coordinate characterization of `fiberPatternCurves f 0`. -/
theorem mem_fiberPatternCurves_zero_iff (f : ℝ → ℝ) (p : ℝ × ℝ) :
    p ∈ fiberPatternCurves f 0 ↔ p.2 = p.1 ∨ p.2 = -p.1 := by
  rw [mem_fiberPatternCurves_iff]
  constructor
  · rintro ⟨x, rfl | rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (neg_neg x).symm
  · rintro (h | h)
    · refine ⟨p.1, Or.inl ?_⟩
      ext <;> simp [h]
    · refine ⟨-p.1, Or.inr ?_⟩
      ext <;> simp [h]

/-- `fiberPatternCurves f n` is the `n`-th iterate image of `fiberPatternCurves f 0`. -/
theorem fiberPatternCurves_eq_iterate_image (f : ℝ → ℝ) (n : ℕ) :
    fiberPatternCurves f n = (skewFiberMap f)^[n] '' fiberPatternCurves f 0 := by
  ext p
  rw [mem_fiberPatternCurves_iff, Set.mem_image]
  constructor
  · rintro ⟨x, rfl | rfl⟩
    · exact ⟨(x, x), (mem_fiberPatternCurves_zero_iff f (x, x)).2 (Or.inl rfl), rfl⟩
    · exact ⟨(-x, x), (mem_fiberPatternCurves_zero_iff f (-x, x)).2
        (Or.inr (neg_neg x).symm), rfl⟩
  · rintro ⟨q, hq, rfl⟩
    rw [mem_fiberPatternCurves_iff] at hq
    obtain ⟨x, rfl | rfl⟩ := hq
    · exact ⟨x, Or.inl rfl⟩
    · exact ⟨x, Or.inr rfl⟩

/-- `patternCurves n` is the `n`-th `psi`-iterate image of `patternCurves 0`. -/
theorem patternCurves_eq_iterate_image (n : ℕ) :
    patternCurves n = psi^[n] '' patternCurves 0 := by
  rw [patternCurves_def, patternCurves_def, psi_def]
  exact fiberPatternCurves_eq_iterate_image Real.sin n

/-- At `n = 1`, `patternCurves 1` consists of the graphs of `r ↦ r * Real.sin r` and
`r ↦ -(r * Real.sin r)`. -/
theorem patternCurves_one_eq_graphs :
    patternCurves 1 =
      {p : ℝ × ℝ | ∃ r : ℝ, p = (r, r * Real.sin r) ∨ p = (r, -(r * Real.sin r))} := by
  ext p
  rw [mem_patternCurves_iff, mem_fiberPatternCurves_iff]
  constructor
  · rintro ⟨x, rfl | rfl⟩
    · refine ⟨x, Or.inl ?_⟩
      simp
    · refine ⟨-x, Or.inr ?_⟩
      simp [Real.sin_neg]
  · rintro ⟨r, rfl | rfl⟩
    · refine ⟨r, Or.inl ?_⟩
      simp
    · refine ⟨-r, Or.inr ?_⟩
      simp [Real.sin_neg]

/-- Every pattern curve `fiberPatternCurves f n` lies inside `fiberIterateSet f n`. -/
theorem fiberPatternCurves_subset_fiberIterateSet (f : ℝ → ℝ) (n : ℕ) :
    fiberPatternCurves f n ⊆ fiberIterateSet f n := by
  rw [fiberPatternCurves_eq_iterate_image, fiberIterateSet_def]
  exact Set.image_mono (Set.subset_univ _)

/-- Fixed-first-coordinate characterization of `fiberPatternCurves f n`: `(a, b)` lies on
`fiberPatternCurves f n` iff it equals `(skewFiberMap f)^[n] (a, a)` or
`(skewFiberMap f)^[n] (a, -a)`. -/
theorem mem_fiberPatternCurves_pair_iff (f : ℝ → ℝ) (n : ℕ) (a b : ℝ) :
    (a, b) ∈ fiberPatternCurves f n ↔
      (a, b) = (skewFiberMap f)^[n] (a, a) ∨ (a, b) = (skewFiberMap f)^[n] (a, -a) := by
  rw [mem_fiberPatternCurves_iff]
  constructor
  · rintro ⟨x, h | h⟩
    · have ha : a = x := by
        simpa [fst_iterate_skewFiberMap] using congrArg Prod.fst h
      exact Or.inl (ha ▸ h)
    · have ha : a = -x := by
        simpa [fst_iterate_skewFiberMap] using congrArg Prod.fst h
      have hx : x = -a := by linarith
      rw [hx, neg_neg] at h
      exact Or.inr h
  · rintro (h | h)
    · exact ⟨a, Or.inl h⟩
    · refine ⟨-a, Or.inr ?_⟩
      rw [neg_neg]
      exact h

/-- Fixed-first-coordinate characterization of `patternCurves n` in terms of `psiYPlus` and
`psiYMinus`. -/
theorem mem_patternCurves_pair_iff (n : ℕ) (a b : ℝ) :
    (a, b) ∈ patternCurves n ↔
      (a, b) = psiYPlus n (a, a) ∨ (a, b) = psiYMinus n (a, a) := by
  rw [mem_patternCurves_iff, mem_fiberPatternCurves_pair_iff]
  simp [psiYPlus_apply, psiYMinus_apply, psi_def]

/-- Every periodic point of `skewFiberMap f` belongs to `fiberInvariantLimit f`. -/
theorem periodicPts_skewFiberMap_subset_fiberInvariantLimit (f : ℝ → ℝ) :
    Function.periodicPts (skewFiberMap f) ⊆ fiberInvariantLimit f := by
  intro q hq
  rw [Function.mem_periodicPts] at hq
  obtain ⟨p, hp, hper⟩ := hq
  rw [mem_fiberInvariantLimit_iff]
  intro n
  have hmul : Function.IsPeriodicPt (skewFiberMap f) (n * p) q := by
    rw [mul_comm]
    exact hper.mul_const n
  refine fiberIterateSet_subset_of_le f (Nat.le_mul_of_pos_right n hp) ?_
  rw [mem_fiberIterateSet_iff]
  exact ⟨q, hmul.eq⟩

/-- Any point of `ℝ × ℝ` with a positive period under `skewFiberMap f` lies in
`fiberInvariantLimit f`. -/
theorem isPeriodicPt_mem_fiberInvariantLimit {f : ℝ → ℝ} {p : ℕ} {q : ℝ × ℝ}
    (hp : 0 < p) (hq : Function.IsPeriodicPt (skewFiberMap f) p q) :
    q ∈ fiberInvariantLimit f :=
  periodicPts_skewFiberMap_subset_fiberInvariantLimit f (Function.mk_mem_periodicPts hp hq)

/-- Any point of `ℝ × ℝ` with a positive period under `psi` lies in `sineBifurcationSet`. -/
theorem isPeriodicPt_psi_mem_sineBifurcationSet {p : ℕ} {q : ℝ × ℝ}
    (hp : 0 < p) (hq : Function.IsPeriodicPt psi p q) :
    q ∈ sineBifurcationSet :=
  isPeriodicPt_mem_fiberInvariantLimit hp hq

end LimitsAndPatternCurves

end Papers.arxiv_1011_6552
