module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandre J. Chorin, Matthias Morzfeld,
   Xuemin Tu, "Implicit particle filters for data assimilation", arXiv:1005.4002 (v1),
   https://arxiv.org/abs/1005.4002. Original paper copyright (c) 2010 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_1005_4002.Framework

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# `$U$`-Shaped Potentials and Safeguarded Branch Solvers (Algorithm B)

This module formalizes Section 3's Algorithm (B) for scalar `$U$`-shaped potentials
`F(X) - F(z) = ξ² / 2` under standard Lean axioms:

* Sufficient convexity-coercivity criteria (`isUShapedScalar_of_strictConvexOn_coercive`) and a
  smooth non-convex `$U$`-shaped benchmark `F(x) = x² + (6 / 5) * sin(x)²`
  (`smooth_isUShapedScalar_not_convex_sinSq`, `exists_smooth_isUShapedScalar_not_convex`).
* Canonical two-branch implicit-sampling map `uShapedImplicitMap`, its strict monotonicity,
  bijectivity, continuity on `ℝ`, implicit differentiation away from `0`
  (`hasDerivAt_uShapedImplicitMap`), and exact `IsImplicitSampleMapScalar` verification on `{0}ᶜ`
  (`isImplicitSampleMapScalar_uShapedImplicitMap`).
* Safeguarded non-leaping branch-clamping Newton iteration (`clampedBranchStep`,
  `guardedNewtonStep`, `guardedNewtonIter`), proving single-step and all-iterate branch invariance
  (`guardedNewtonIter_same_branch`) and spurious-free fixed-point characterization
  (`guardedNewtonStep_fixedPoint_iff`).

## Source correspondence

* `CMT10.tex` (`arXiv:1005.4002v1`), Section 3, Algorithm (B) for
  `$U$`-shaped potentials and non-leaping branch root iteration (lines 338–362).
-/

public section

noncomputable section

open Function MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal RealInnerProductSpace Matrix Topology

namespace Papers.arxiv_1005_4002

/-! ### Section 3: Algorithm (B) — `$U$`-Shaped Functions, Bijection & Guarded Iteration -/

section AlgorithmB

/-- Any continuous, strictly convex, coercive scalar potential `F : ℝ → ℝ` attaining its global
minimum at `z` is `$U$`-shaped about `z`. -/
theorem isUShapedScalar_of_strictConvexOn_coercive {F : ℝ → ℝ} {z : ℝ}
    (hCont : Continuous F) (hConv : StrictConvexOn ℝ Set.univ F)
    (hMin : IsMinOn F Set.univ z) (hBot : Tendsto F atBot atTop)
    (hTop : Tendsto F atTop atTop) : IsUShapedScalar F z := by
  have hStrictGt : ∀ x ≠ z, F z < F x := fun x hxNe ↦ by
    have hMid := hConv.2 (mem_univ z) (mem_univ x) hxNe.symm
      (by positivity : (0 : ℝ) < 1 / 2) (by positivity : (0 : ℝ) < 1 / 2) (by norm_num)
    have hMinMid : F z ≤ F ((1 / 2 : ℝ) • z + (1 / 2 : ℝ) • x) := hMin (mem_univ _)
    simp only [smul_eq_mul] at hMid hMinMid
    linarith
  rw [isUShapedScalar_iff]
  refine ⟨hCont, ?_, ?_, hBot, hTop⟩
  · intro x hx y hy hxy
    rcases eq_or_lt_of_le hy with rfl | hyz
    · exact hStrictGt x hxy.ne
    · have hzx : 0 < z - x := sub_pos.mpr (hxy.trans hyz)
      let t : ℝ := (z - y) / (z - x)
      have ht0 : 0 < t := div_pos (sub_pos.mpr hyz) hzx
      have ht1 : 0 < 1 - t := by
        dsimp [t]; rw [one_sub_div hzx.ne']; exact div_pos (by linarith) hzx
      have hComb : t • x + (1 - t) • z = y := by
        simp only [t, smul_eq_mul]; field_simp [hzx.ne']; ring
      have hIne := hConv.2 (mem_univ x) (mem_univ z) (hxy.trans hyz).ne ht0 ht1 (by ring)
      rw [hComb] at hIne
      simp only [smul_eq_mul] at hIne
      have hMinY : F z ≤ F y := hMin (mem_univ y)
      have hStep : F y < t * F x + (1 - t) * F y :=
        lt_of_lt_of_le hIne (add_le_add_right (mul_le_mul_of_nonneg_left hMinY ht1.le) _)
      have htLt : t * F y < t * F x := by linarith
      exact lt_of_mul_lt_mul_left htLt ht0.le
  · intro x hx y hy hxy
    rcases eq_or_lt_of_le hx with rfl | hzx
    · exact hStrictGt y hxy.ne'
    · have hyz : 0 < y - z := sub_pos.mpr (hzx.trans hxy)
      let t : ℝ := (x - z) / (y - z)
      have ht0 : 0 < t := div_pos (sub_pos.mpr hzx) hyz
      have ht1 : 0 < 1 - t := by
        dsimp [t]; rw [one_sub_div hyz.ne']; exact div_pos (by linarith) hyz
      have hComb : (1 - t) • z + t • y = x := by
        simp only [t, smul_eq_mul]; field_simp [hyz.ne']; ring
      have hIne := hConv.2 (mem_univ z) (mem_univ y) (hzx.trans hxy).ne ht1 ht0 (by ring)
      rw [hComb] at hIne
      simp only [smul_eq_mul] at hIne
      have hMinX : F z ≤ F x := hMin (mem_univ x)
      have hStep : F x < (1 - t) * F x + t * F y :=
        lt_of_lt_of_le hIne (add_le_add_left (mul_le_mul_of_nonneg_left hMinX ht1.le) _)
      have htLt : t * F x < t * F y := by linarith
      exact lt_of_mul_lt_mul_left htLt ht0.le

/-- Smooth non-convex `$U$`-shaped benchmark `F(x) = x² + (6 / 5) * sin(x)²`: `F` is `C^∞`,
`$U$`-shaped about `0`, and not convex on `ℝ`. -/
theorem smooth_isUShapedScalar_not_convex_sinSq :
    let F : ℝ → ℝ := fun x ↦ x ^ 2 + (6 / 5 : ℝ) * Real.sin x ^ 2
    ContDiff ℝ ⊤ F ∧ IsUShapedScalar F 0 ∧ ¬ ConvexOn ℝ Set.univ F := by
  dsimp only
  let F : ℝ → ℝ := fun x ↦ x ^ 2 + (6 / 5 : ℝ) * Real.sin x ^ 2
  have hSmooth : ContDiff ℝ ⊤ F := by dsimp [F]; fun_prop
  have hCont : Continuous F := hSmooth.continuous
  have hDeriv : ∀ x : ℝ, HasDerivAt F (2 * x + (6 / 5 : ℝ) * Real.sin (2 * x)) x := fun x ↦ by
    have hd1 : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by
      have h := (hasDerivAt_id x).pow 2
      simp only [id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one] at h
      exact h
    have hd2 : HasDerivAt (fun y : ℝ ↦ (6 / 5 : ℝ) * Real.sin y ^ 2)
        ((6 / 5 : ℝ) * Real.sin (2 * x)) x := by
      convert (((Real.hasDerivAt_sin x).pow 2).const_mul (6 / 5 : ℝ)) using 1
      rw [Real.sin_two_mul]; ring
    exact hd1.add hd2
  have hDerivPos : ∀ x > 0, 0 < deriv F x := fun x hx ↦ by
    rw [(hDeriv x).deriv]
    rcases le_or_gt x (Real.pi / 2) with hle | hgt
    · have hSinNonneg : 0 ≤ Real.sin (2 * x) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      linarith
    · have hPi : 3 < Real.pi := Real.pi_gt_three
      have hSinGe : -1 ≤ Real.sin (2 * x) := Real.neg_one_le_sin (2 * x)
      linarith
  have hMono : StrictMonoOn F (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) hCont.continuousOn fun x hx ↦ ?_
    rw [interior_Ici] at hx
    exact hDerivPos x hx
  have hEven : ∀ x : ℝ, F (-x) = F x := fun x ↦ by
    dsimp [F]; rw [Real.sin_neg]; ring
  have hAnti : StrictAntiOn F (Set.Iic 0) := fun x hx y hy hxy ↦ by
    have hlt : -y < -x := neg_lt_neg hxy
    have hCalcEq := hMono (neg_nonneg.mpr hy) (neg_nonneg.mpr hx) hlt
    rwa [hEven y, hEven x] at hCalcEq
  have hTop : Tendsto F atTop atTop := by
    refine tendsto_atTop_mono (f := fun x : ℝ ↦ x ^ 2) (fun x ↦ ?_)
      (tendsto_pow_atTop (by decide : 2 ≠ 0))
    dsimp [F]; linarith [sq_nonneg (Real.sin x)]
  have hBot : Tendsto F atBot atTop := by
    have hComp : F = F ∘ Neg.neg := funext fun x ↦ (hEven x).symm
    rw [hComp]
    exact hTop.comp tendsto_neg_atBot_atTop
  have hNotConv : ¬ ConvexOn ℝ Set.univ F := by
    intro hConv
    have hMid := hConv.2 (mem_univ (Real.pi / 3)) (mem_univ (2 * Real.pi / 3))
      (by positivity : (0 : ℝ) ≤ 1 / 2) (by positivity : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hComb : (1 / 2 : ℝ) • (Real.pi / 3) + (1 / 2 : ℝ) • (2 * Real.pi / 3) = Real.pi / 2 := by
      simp only [smul_eq_mul]; ring
    rw [hComb] at hMid
    simp only [smul_eq_mul, F] at hMid
    have hSin2 : Real.sin (2 * Real.pi / 3) = Real.sin (Real.pi / 3) := by
      have hSub : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
      rw [hSub, Real.sin_pi_sub]
    rw [hSin2, Real.sin_pi_div_three, Real.sin_pi_div_two] at hMid
    have hSq3 : (√3 / 2 : ℝ) ^ 2 = 3 / 4 := by
      rw [div_pow, Real.sq_sqrt (by positivity)]; norm_num
    rw [hSq3] at hMid
    have hPiPos : 0 < Real.pi := Real.pi_pos
    have hPiLt : Real.pi < 3.15 := Real.pi_lt_d2
    nlinarith
  exact ⟨hSmooth, (isUShapedScalar_iff F 0).mpr ⟨hCont, hAnti, hMono, hBot, hTop⟩, hNotConv⟩

/-- Existence of a `C^∞` scalar function that is `$U$`-shaped about `0` without being convex on `ℝ`.
-/
theorem exists_smooth_isUShapedScalar_not_convex :
    ∃ F : ℝ → ℝ, ContDiff ℝ ⊤ F ∧ IsUShapedScalar F 0 ∧ ¬ ConvexOn ℝ Set.univ F :=
  ⟨fun x ↦ x ^ 2 + (6 / 5 : ℝ) * Real.sin x ^ 2, smooth_isUShapedScalar_not_convex_sinSq⟩

/-- Existence and uniqueness on the right branch `(z, +∞)` for a `$U$`-shaped function `F` when
`0 < ξ`. -/
theorem existsUnique_Ioi_of_isUShapedScalar {F : ℝ → ℝ} {z ξ : ℝ} (hF : IsUShapedScalar F z)
    (hξ : 0 < ξ) : ∃! x : ℝ, z < x ∧ F x - F z = ξ ^ 2 / 2 := by
  obtain ⟨hCont, _, hMono, _, hTop⟩ := (isUShapedScalar_iff F z).mp hF
  have hrPos : 0 < ξ ^ 2 / 2 := by positivity
  obtain ⟨M₀, hM₀⟩ := (tendsto_atTop.mp hTop (F z + ξ ^ 2 / 2)).exists_forall_of_atTop
  let M : ℝ := max (z + 1) M₀
  have hzM : z ≤ M := by dsimp [M]; linarith [le_max_left (z + 1) M₀]
  have hFM : F z + ξ ^ 2 / 2 ≤ F M := hM₀ M (le_max_right (z + 1) M₀)
  obtain ⟨x, hxIcc, hxEq⟩ := intermediate_value_Icc hzM hCont.continuousOn
    ⟨by linarith, hFM⟩
  have hxGt : z < x := lt_of_le_of_ne hxIcc.1 fun hEq ↦ by rw [← hEq] at hxEq; linarith
  refine ⟨x, ⟨hxGt, by linarith⟩, fun y ⟨hyGt, hyEq⟩ ↦ ?_⟩
  have hEqF : F y = F x := by linarith
  exact hMono.injOn hyGt.le hxGt.le hEqF

/-- Existence and uniqueness on the left branch `(-∞, z)` for a `$U$`-shaped function `F` when
`ξ < 0`. -/
theorem existsUnique_Iio_of_isUShapedScalar {F : ℝ → ℝ} {z ξ : ℝ} (hF : IsUShapedScalar F z)
    (hξ : ξ < 0) : ∃! x : ℝ, x < z ∧ F x - F z = ξ ^ 2 / 2 := by
  obtain ⟨hCont, hAnti, _, hBot, _⟩ := (isUShapedScalar_iff F z).mp hF
  have hrPos : 0 < ξ ^ 2 / 2 := by have := sq_pos_of_ne_zero hξ.ne; positivity
  obtain ⟨L₀, hL₀⟩ := (tendsto_atTop.mp hBot (F z + ξ ^ 2 / 2)).exists_forall_of_atBot
  let L : ℝ := min (z - 1) L₀
  have hLz : L ≤ z := by dsimp [L]; linarith [min_le_left (z - 1) L₀]
  have hFL : F z + ξ ^ 2 / 2 ≤ F L := hL₀ L (min_le_right (z - 1) L₀)
  obtain ⟨x, hxIcc, hxEq⟩ := intermediate_value_Icc' hLz hCont.continuousOn
    ⟨by linarith, hFL⟩
  have hxLt : x < z := lt_of_le_of_ne hxIcc.2 fun hEq ↦ by rw [hEq] at hxEq; linarith
  refine ⟨x, ⟨hxLt, by linarith⟩, fun y ⟨hyLt, hyEq⟩ ↦ ?_⟩
  have hEqF : F y = F x := by linarith
  exact hAnti.injOn hyLt.le hxLt.le hEqF

/-- Canonical two-branch implicit-sampling map `X : ℝ → ℝ` associated to a scalar `$U$`-shaped
function `F` with minimum at `z`, mapping `0 ↦ z`, `(0, +∞) → (z, +∞)`, and `(-∞, 0) → (-∞, z)`
so that `F(X(ξ)) - F(z) = ξ² / 2`. -/
def uShapedImplicitMap (F : ℝ → ℝ) (z : ℝ) (hF : IsUShapedScalar F z) (ξ : ℝ) : ℝ :=
  if hpos : 0 < ξ then (existsUnique_Ioi_of_isUShapedScalar hF hpos).choose
  else if hneg : ξ < 0 then (existsUnique_Iio_of_isUShapedScalar hF hneg).choose
  else z

theorem uShapedImplicitMap_def (F : ℝ → ℝ) (z : ℝ) (hF : IsUShapedScalar F z) (ξ : ℝ) :
    uShapedImplicitMap F z hF ξ =
      if hpos : 0 < ξ then (existsUnique_Ioi_of_isUShapedScalar hF hpos).choose
      else if hneg : ξ < 0 then (existsUnique_Iio_of_isUShapedScalar hF hneg).choose
      else z := by rfl

/-- At `ξ = 0`, `uShapedImplicitMap` maps to the unique global minimizer `z`. -/
@[simp, grind =]
theorem uShapedImplicitMap_zero (F : ℝ → ℝ) (z : ℝ) (hF : IsUShapedScalar F z) :
    uShapedImplicitMap F z hF 0 = z := by
  simp [uShapedImplicitMap_def]

private lemma uShapedImplicitMap_pos_spec {F : ℝ → ℝ} {z ξ : ℝ} (hF : IsUShapedScalar F z)
    (hξ : 0 < ξ) :
    z < uShapedImplicitMap F z hF ξ ∧ F (uShapedImplicitMap F z hF ξ) - F z = ξ ^ 2 / 2 := by
  simp only [uShapedImplicitMap_def, hξ, ↓reduceDIte]
  exact (existsUnique_Ioi_of_isUShapedScalar hF hξ).choose_spec.1

private lemma uShapedImplicitMap_neg_spec {F : ℝ → ℝ} {z ξ : ℝ} (hF : IsUShapedScalar F z)
    (hξ : ξ < 0) :
    uShapedImplicitMap F z hF ξ < z ∧ F (uShapedImplicitMap F z hF ξ) - F z = ξ ^ 2 / 2 := by
  have hNotPos : ¬ 0 < ξ := not_lt.mpr hξ.le
  simp only [uShapedImplicitMap_def, hNotPos, hξ, ↓reduceDIte]
  exact (existsUnique_Iio_of_isUShapedScalar hF hξ).choose_spec.1

/-- Right-branch sign characterization: `z < uShapedImplicitMap F z hF ξ ↔ 0 < ξ`. -/
@[simp, grind =]
theorem uShapedImplicitMap_gt_iff (F : ℝ → ℝ) (z : ℝ) (hF : IsUShapedScalar F z) (ξ : ℝ) :
    z < uShapedImplicitMap F z hF ξ ↔ 0 < ξ := by
  rcases lt_trichotomy ξ 0 with hneg | rfl | hpos
  · exact ⟨fun hgt ↦ absurd hgt (not_lt.mpr (uShapedImplicitMap_neg_spec hF hneg).1.le),
      fun hgt ↦ absurd hgt (not_lt.mpr hneg.le)⟩
  · simp
  · exact ⟨fun _ ↦ hpos, fun _ ↦ (uShapedImplicitMap_pos_spec hF hpos).1⟩

/-- Left-branch sign characterization: `uShapedImplicitMap F z hF ξ < z ↔ ξ < 0`. -/
@[simp, grind =]
theorem uShapedImplicitMap_lt_iff (F : ℝ → ℝ) (z : ℝ) (hF : IsUShapedScalar F z) (ξ : ℝ) :
    uShapedImplicitMap F z hF ξ < z ↔ ξ < 0 := by
  rcases lt_trichotomy ξ 0 with hneg | rfl | hpos
  · exact ⟨fun _ ↦ hneg, fun _ ↦ (uShapedImplicitMap_neg_spec hF hneg).1⟩
  · simp
  · exact ⟨fun hlt ↦ absurd hlt (not_lt.mpr (uShapedImplicitMap_pos_spec hF hpos).1.le),
      fun hlt ↦ absurd hlt (not_lt.mpr hpos.le)⟩

/-- Exact algebraic level-set identity `F(uShapedImplicitMap F z hF ξ) - F(z) = ξ² / 2` for all
`ξ ∈ ℝ`. -/
theorem uShapedImplicitMap_solves (F : ℝ → ℝ) (z : ℝ) (hF : IsUShapedScalar F z) (ξ : ℝ) :
    F (uShapedImplicitMap F z hF ξ) - F z = ξ ^ 2 / 2 := by
  rcases lt_trichotomy ξ 0 with hneg | rfl | hpos
  · exact (uShapedImplicitMap_neg_spec hF hneg).2
  · simp
  · exact (uShapedImplicitMap_pos_spec hF hpos).2

private def uShapedSignedSqrt (F : ℝ → ℝ) (z x : ℝ) : ℝ :=
  if z ≤ x then √(2 * (F x - F z)) else -√(2 * (F x - F z))

private lemma strictMono_uShapedSignedSqrt {F : ℝ → ℝ} {z : ℝ} (hF : IsUShapedScalar F z) :
    StrictMono (uShapedSignedSqrt F z) := by
  obtain ⟨_, hAnti, hMono, _, _⟩ := (isUShapedScalar_iff F z).mp hF
  intro x y hxy
  dsimp [uShapedSignedSqrt]
  split_ifs with hzx hzy hzy
  · have hMinX : F z ≤ F x := hF.isMinOn_univ (mem_univ x)
    have hNonneg : 0 ≤ 2 * (F x - F z) := by linarith
    have hFxy : F x < F y := hMono hzx hzy hxy
    have hLt : 2 * (F x - F z) < 2 * (F y - F z) := by linarith
    exact Real.sqrt_lt_sqrt hNonneg hLt
  · linarith
  · have hxLt : x < z := not_le.mp hzx
    have hFzLt : F z < F x := hF.strict_gt_of_ne hxLt.ne
    have hxPos : 0 < √(2 * (F x - F z)) := Real.sqrt_pos.mpr (by linarith)
    have hyNonneg : 0 ≤ √(2 * (F y - F z)) := Real.sqrt_nonneg _
    linarith
  · have hxLt : x < z := not_le.mp hzx
    have hyLt : y < z := not_le.mp hzy
    have hMinY : F z ≤ F y := hF.isMinOn_univ (mem_univ y)
    have hNonneg : 0 ≤ 2 * (F y - F z) := by linarith
    have hFyx : F y < F x := hAnti hxLt.le hyLt.le hxy
    have hLt : 2 * (F y - F z) < 2 * (F x - F z) := by linarith
    exact neg_lt_neg (Real.sqrt_lt_sqrt hNonneg hLt)

private lemma leftInverse_uShapedSignedSqrt {F : ℝ → ℝ} {z : ℝ} (hF : IsUShapedScalar F z) :
    Function.LeftInverse (uShapedSignedSqrt F z) (uShapedImplicitMap F z hF) := by
  intro ξ
  dsimp [uShapedSignedSqrt]
  have hSol := uShapedImplicitMap_solves F z hF ξ
  have hTwo : 2 * (F (uShapedImplicitMap F z hF ξ) - F z) = ξ ^ 2 := by linarith
  rcases lt_trichotomy ξ 0 with hneg | rfl | hpos
  · have hLt : uShapedImplicitMap F z hF ξ < z := (uShapedImplicitMap_lt_iff F z hF ξ).mpr hneg
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hLt),
      hTwo, Real.sqrt_sq_eq_abs, abs_of_neg hneg, neg_neg]
  · simp
  · have hGt : z < uShapedImplicitMap F z hF ξ := (uShapedImplicitMap_gt_iff F z hF ξ).mpr hpos
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hGt.le h, hTwo, Real.sqrt_sq hpos.le]

/-- `uShapedImplicitMap` is strictly monotone on `ℝ`. -/
theorem strictMono_uShapedImplicitMap {F : ℝ → ℝ} {z : ℝ} (hF : IsUShapedScalar F z) :
    StrictMono (uShapedImplicitMap F z hF) := by
  intro ξ₁ ξ₂ hlt
  by_contra hNotLt
  have hLe : uShapedImplicitMap F z hF ξ₂ ≤ uShapedImplicitMap F z hF ξ₁ := not_lt.mp hNotLt
  have hApply := (strictMono_uShapedSignedSqrt hF).monotone hLe
  rw [leftInverse_uShapedSignedSqrt hF ξ₁, leftInverse_uShapedSignedSqrt hF ξ₂] at hApply
  linarith

/-- `uShapedImplicitMap` is a global bijection between `ℝ` and `ℝ`. -/
theorem bijective_uShapedImplicitMap {F : ℝ → ℝ} {z : ℝ} (hF : IsUShapedScalar F z) :
    Function.Bijective (uShapedImplicitMap F z hF) := by
  refine ⟨(strictMono_uShapedImplicitMap hF).injective, fun x ↦ ⟨uShapedSignedSqrt F z x, ?_⟩⟩
  exact (strictMono_uShapedSignedSqrt hF).injective
    (leftInverse_uShapedSignedSqrt hF (uShapedSignedSqrt F z x))

/-- `uShapedImplicitMap` is continuous on all of `ℝ`. -/
theorem continuous_uShapedImplicitMap {F : ℝ → ℝ} {z : ℝ} (hF : IsUShapedScalar F z) :
    Continuous (uShapedImplicitMap F z hF) :=
  (strictMono_uShapedImplicitMap hF).monotone.continuous_of_surjective
    (bijective_uShapedImplicitMap hF).surjective

/-- Implicit differentiation of `uShapedImplicitMap` away from `0`: when `F` is differentiable on
`ℝ` and `deriv F x ≠ 0` for all `x ≠ z`, `uShapedImplicitMap` has derivative
`ξ / deriv F (uShapedImplicitMap F z hF ξ)` at every `ξ ≠ 0`. -/
theorem hasDerivAt_uShapedImplicitMap {F : ℝ → ℝ} {z : ℝ} (hF : IsUShapedScalar F z)
    (hDiff : Differentiable ℝ F) (hDerivNe : ∀ x ≠ z, deriv F x ≠ 0)
    {ξ : ℝ} (hξ : ξ ≠ 0) :
    HasDerivAt (uShapedImplicitMap F z hF)
      (ξ / deriv F (uShapedImplicitMap F z hF ξ)) ξ := by
  let X := uShapedImplicitMap F z hF
  have hXCont : ContinuousAt X ξ := (continuous_uShapedImplicitMap hF).continuousAt
  have hSol : 2 * (F (X ξ) - F z) = ξ ^ 2 := by
    linarith [uShapedImplicitMap_solves F z hF ξ]
  have hTwoPos : 0 < 2 * (F (X ξ) - F z) := by rw [hSol]; exact sq_pos_of_ne_zero hξ
  have hXNe : X ξ ≠ z := by
    intro hEq
    have := (bijective_uShapedImplicitMap hF).injective
      (hEq.trans (uShapedImplicitMap_zero F z hF).symm)
    exact hξ this
  have hF'Ne : deriv F (X ξ) ≠ 0 := hDerivNe (X ξ) hXNe
  have hInner : HasDerivAt (fun y ↦ 2 * (F y - F z)) (2 * deriv F (X ξ)) (X ξ) := by
    simpa using ((hDiff (X ξ)).hasDerivAt.sub_const (F z)).const_mul 2
  have hSqrtDeriv : HasDerivAt (fun y ↦ √(2 * (F y - F z)))
      (deriv F (X ξ) / √(2 * (F (X ξ) - F z))) (X ξ) :=
    (hInner.sqrt hTwoPos.ne').congr_deriv
      (mul_div_mul_left (deriv F (X ξ)) (√(2 * (F (X ξ) - F z))) two_ne_zero)
  have hInvDeriv : HasDerivAt (uShapedSignedSqrt F z) (deriv F (X ξ) / ξ) (X ξ) := by
    rcases lt_or_gt_of_ne hξ with hneg | hpos
    · have hLt : X ξ < z := (uShapedImplicitMap_lt_iff F z hF ξ).mpr hneg
      have hEv : uShapedSignedSqrt F z =ᶠ[𝓝 (X ξ)] fun y ↦ -√(2 * (F y - F z)) := by
        filter_upwards [Iio_mem_nhds hLt] with y hy
        exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hy)
      have hSqrtVal : √(2 * (F (X ξ) - F z)) = -ξ := by
        rw [hSol, Real.sqrt_sq_eq_abs, abs_of_neg hneg]
      refine (hSqrtDeriv.neg.congr_of_eventuallyEq hEv).congr_deriv ?_
      rw [hSqrtVal, div_neg, neg_neg]
    · have hGt : z < X ξ := (uShapedImplicitMap_gt_iff F z hF ξ).mpr hpos
      have hEv : uShapedSignedSqrt F z =ᶠ[𝓝 (X ξ)] fun y ↦ √(2 * (F y - F z)) := by
        filter_upwards [Ioi_mem_nhds hGt] with y hy
        exact ite_eq_left_iff.mpr fun h ↦ absurd hy.le h
      have hSqrtVal : √(2 * (F (X ξ) - F z)) = ξ := by
        rw [hSol, Real.sqrt_sq hpos.le]
      refine (hSqrtDeriv.congr_of_eventuallyEq hEv).congr_deriv ?_
      rw [hSqrtVal]
  have hSlopeNe : deriv F (X ξ) / ξ ≠ 0 := div_ne_zero hF'Ne hξ
  have hInv := HasDerivAt.of_local_left_inverse hXCont hInvDeriv hSlopeNe
    (Eventually.of_forall (leftInverse_uShapedSignedSqrt hF))
  simpa only [inv_div] using hInv

/-- Bridge to `IsImplicitSampleMapScalar`: when `F` is `$U$`-shaped about `z`, differentiable on
`ℝ`, and satisfies `deriv F x ≠ 0` for all `x ≠ z`, `uShapedImplicitMap F z hF` is an exact scalar
implicit-sampling map on `{0}ᶜ` with constant offset `F z`. -/
theorem isImplicitSampleMapScalar_uShapedImplicitMap {F : ℝ → ℝ} {z : ℝ}
    (hF : IsUShapedScalar F z) (hDiff : Differentiable ℝ F)
    (hDerivNe : ∀ x ≠ z, deriv F x ≠ 0) :
    IsImplicitSampleMapScalar F (fun _ ↦ F z) (uShapedImplicitMap F z hF) ({0} : Set ℝ)ᶜ := by
  let X := uShapedImplicitMap F z hF
  have hBij := bijective_uShapedImplicitMap hF
  rw [isImplicitSampleMapScalar_iff]
  refine ⟨isOpen_compl_singleton, ?_, ?_, hBij.injective.injOn, ?_, ?_⟩
  · rw [compl_compl]; exact measure_singleton 0
  · have hImg : (X '' ({0} : Set ℝ)ᶜ)ᶜ = {z} := by
      ext y; simp only [mem_compl_iff, mem_image, mem_singleton_iff]
      constructor
      · intro hNot
        obtain ⟨ξ, rfl⟩ := hBij.surjective y
        by_cases hξ : ξ = 0
        · subst hξ; exact uShapedImplicitMap_zero F z hF
        · exact absurd ⟨ξ, hξ, rfl⟩ hNot
      · rintro hy ⟨ξ, hξ, hEq⟩
        rw [hy] at hEq
        exact hξ (hBij.injective (hEq.trans (uShapedImplicitMap_zero F z hF).symm))
    rw [hImg]; exact measure_singleton z
  · intro ξ hξ
    exact (hasDerivAt_uShapedImplicitMap hF hDiff hDerivNe hξ).differentiableAt
  · intro ξ _
    exact uShapedImplicitMap_solves F z hF ξ

/-- Safeguarded branch-clamping wrapper around a candidate root-finder step `xProp`: accepts
`xProp` whenever `(xProp - z) * ξ > 0` (preserving the strict sign of `X - z`), and otherwise pulls
back to the branch-interior midpoint `(xCurr + z) / 2` so iterates never leap over `z`. -/
def clampedBranchStep (z ξ xCurr xProp : ℝ) : ℝ :=
  if 0 < (xProp - z) * ξ then xProp else (xCurr + z) / 2

theorem clampedBranchStep_def (z ξ xCurr xProp : ℝ) :
    clampedBranchStep z ξ xCurr xProp =
      if 0 < (xProp - z) * ξ then xProp else (xCurr + z) / 2 := by rfl

@[simp, grind =]
theorem clampedBranchStep_apply (z ξ xCurr xProp : ℝ) :
    clampedBranchStep z ξ xCurr xProp =
      if 0 < (xProp - z) * ξ then xProp else (xCurr + z) / 2 := by rfl

/-- Branch-preservation property of `clampedBranchStep`: whenever `(xCurr - z) * ξ > 0`, the next
iterate satisfies `(clampedBranchStep z ξ xCurr xProp - z) * ξ > 0`. -/
theorem clampedBranchStep_same_branch {z ξ xCurr : ℝ} (hBranch : 0 < (xCurr - z) * ξ)
    (xProp : ℝ) : 0 < (clampedBranchStep z ξ xCurr xProp - z) * ξ := by
  rw [clampedBranchStep_apply]
  split_ifs with hProp
  · exact hProp
  · have hEq : ((xCurr + z) / 2 - z) * ξ = (xCurr - z) * ξ / 2 := by ring
    rw [hEq]; linarith

/-- Safeguarded non-leaping Newton step for solving `F(X) - F(z) - ξ² / 2 = 0` on the branch of
`z` matching the sign of `ξ`. -/
def guardedNewtonStep (F : ℝ → ℝ) (z ξ xCurr : ℝ) : ℝ :=
  clampedBranchStep z ξ xCurr (xCurr - (F xCurr - F z - ξ ^ 2 / 2) / deriv F xCurr)

theorem guardedNewtonStep_def (F : ℝ → ℝ) (z ξ : ℝ) :
    guardedNewtonStep F z ξ = fun xCurr ↦
      clampedBranchStep z ξ xCurr (xCurr - (F xCurr - F z - ξ ^ 2 / 2) / deriv F xCurr) := by rfl

@[simp, grind =]
theorem guardedNewtonStep_apply (F : ℝ → ℝ) (z ξ xCurr : ℝ) :
    guardedNewtonStep F z ξ xCurr =
      clampedBranchStep z ξ xCurr (xCurr - (F xCurr - F z - ξ ^ 2 / 2) / deriv F xCurr) := by rfl

/-- Iterated non-leaping Newton sequence `X^j` starting at `X^0 = x₀` on the branch
`(x₀ - z) * ξ > 0`. -/
def guardedNewtonIter (F : ℝ → ℝ) (z ξ x₀ : ℝ) : ℕ → ℝ
  | 0 => x₀
  | j + 1 => guardedNewtonStep F z ξ (guardedNewtonIter F z ξ x₀ j)

@[simp, grind =]
theorem guardedNewtonIter_zero (F : ℝ → ℝ) (z ξ x₀ : ℝ) :
    guardedNewtonIter F z ξ x₀ 0 = x₀ := by rfl

@[simp, grind =]
theorem guardedNewtonIter_succ (F : ℝ → ℝ) (z ξ x₀ : ℝ) (j : ℕ) :
    guardedNewtonIter F z ξ x₀ (j + 1) =
      guardedNewtonStep F z ξ (guardedNewtonIter F z ξ x₀ j) := by rfl

/-- Single-step branch invariance for `guardedNewtonStep`: `(X^{j+1} - z) * ξ > 0` whenever
`(X^j - z) * ξ > 0`. -/
theorem guardedNewtonStep_same_branch (F : ℝ → ℝ) {z ξ xCurr : ℝ}
    (hBranch : 0 < (xCurr - z) * ξ) :
    0 < (guardedNewtonStep F z ξ xCurr - z) * ξ :=
  clampedBranchStep_same_branch hBranch _

/-- Global non-leaping invariant for `guardedNewtonIter`: starting from any `x₀` with
`(x₀ - z) * ξ > 0`, every iterate `X^j` stays strictly on the same branch of `z` and never leaps
across the minimum `z`. -/
theorem guardedNewtonIter_same_branch (F : ℝ → ℝ) {z ξ x₀ : ℝ}
    (hBranch₀ : 0 < (x₀ - z) * ξ) (j : ℕ) :
    0 < (guardedNewtonIter F z ξ x₀ j - z) * ξ ∧ guardedNewtonIter F z ξ x₀ j ≠ z := by
  have hPos : 0 < (guardedNewtonIter F z ξ x₀ j - z) * ξ := by
    induction j with
    | zero => simpa using hBranch₀
    | succ k ih => simpa using guardedNewtonStep_same_branch F ih
  refine ⟨hPos, fun hEq ↦ ?_⟩
  rw [hEq, sub_self, zero_mul] at hPos
  exact lt_irrefl 0 hPos

/-- Spurious-free fixed-point characterization of `guardedNewtonStep`: for any `$U$`-shaped
function `F` and point `x` on the branch `(x - z) * ξ > 0` with `deriv F x ≠ 0`, `x` is a fixed
point of `guardedNewtonStep F z ξ` if and only if `x` is the exact root
`uShapedImplicitMap F z hF ξ`. -/
theorem guardedNewtonStep_fixedPoint_iff {F : ℝ → ℝ} {z ξ x : ℝ}
    (hF : IsUShapedScalar F z) (hBranch : 0 < (x - z) * ξ) (hDerivNe : deriv F x ≠ 0) :
    guardedNewtonStep F z ξ x = x ↔ x = uShapedImplicitMap F z hF ξ := by
  constructor
  · intro hFP
    rw [guardedNewtonStep_apply, clampedBranchStep_apply] at hFP
    split_ifs at hFP with hAccept
    · have hZeroDiv : (F x - F z - ξ ^ 2 / 2) / deriv F x = 0 := by linarith
      have hSol : F x - F z = ξ ^ 2 / 2 := by
        have := (div_eq_zero_iff.mp hZeroDiv).resolve_right hDerivNe
        linarith
      have hξNe : ξ ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hBranch; exact lt_irrefl 0 hBranch
      rcases lt_or_gt_of_ne hξNe with hneg | hpos
      · have hxLt : x < z := by nlinarith
        exact (existsUnique_Iio_of_isUShapedScalar hF hneg).unique ⟨hxLt, hSol⟩
          (uShapedImplicitMap_neg_spec hF hneg)
      · have hxGt : z < x := by nlinarith
        exact (existsUnique_Ioi_of_isUShapedScalar hF hpos).unique ⟨hxGt, hSol⟩
          (uShapedImplicitMap_pos_spec hF hpos)
    · have hEqZ : x = z := by linarith
      rw [hEqZ, sub_self, zero_mul] at hBranch
      exact absurd hBranch (lt_irrefl 0)
  · rintro rfl
    have hSol := uShapedImplicitMap_solves F z hF ξ
    rw [guardedNewtonStep_apply, clampedBranchStep_apply, hSol, sub_self, zero_div, sub_zero,
      ite_eq_left_iff.mpr fun h ↦ absurd hBranch h]

end AlgorithmB

end Papers.arxiv_1005_4002
