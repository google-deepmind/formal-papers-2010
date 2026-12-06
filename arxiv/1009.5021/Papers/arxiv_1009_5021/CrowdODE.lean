module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Jean-Yves Le Boudec, "The Stationary Behaviour of Fluid
Limits of Reversible Processes is Concentrated on Stationary Points",
arXiv:1009.5021v4 (updated 2022-06-27; post-publication version of Networks and
Heterogeneous Media 8(2), 2014, pp. 529-540, http://dx.doi.org/10.3934/nhm.2013.8.529),
https://arxiv.org/abs/1009.5021. Original paper copyright (c) 2010 Jean-Yves Le Boudec,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import PaperLib.Analysis.ODE.BoundedLipschitzFlow
public import Papers.arxiv_1009_5021.CrowdModel

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.Gronwall

/-!
# Crowd Dynamics Fluid ODE and Global Semi-Flow on the Probability Simplex

Constructs the limiting crowd dynamics vector field Eq. (21) on `Simplex V`, its clamped globally
bounded Lipschitz extension on `V → ℝ`, global existence and uniqueness via
`ODE.boundedLipschitzFlow`, forward invariance of `Simplex V`, and the continuous semi-flow
`crowdFlow` for Section 5 of Jean-Yves Le Boudec's paper *The Stationary Behaviour of Fluid Limits
of Reversible Processes is Concentrated on Stationary Points* (`arXiv:1009.5021v4`).

## Main declarations

- `Papers.arxiv_1009_5021.crowdDrift`, `Papers.arxiv_1009_5021.crowdDrift_apply`,
  `Papers.arxiv_1009_5021.sum_crowdDrift_eq_zero`: limiting vector field
  `V(y)_i = -y_i e^{-s y_i} + ∑_j y_j e^{-s y_j} Q_{j, i}`.
- `Papers.arxiv_1009_5021.crowdClampedDrift`,
  `Papers.arxiv_1009_5021.crowdClampedDrift_eq_crowdDrift`,
  `Papers.arxiv_1009_5021.lipschitzWith_crowdClampedDrift`,
  `Papers.arxiv_1009_5021.norm_crowdClampedDrift_le`: globally bounded, globally Lipschitz
  extension matching `crowdDrift` on `[0, 1]^V`.
- `Papers.arxiv_1009_5021.crowdFlow`, `Papers.arxiv_1009_5021.crowdFlow_zero`,
  `Papers.arxiv_1009_5021.crowdFlow_add`,
  `Papers.arxiv_1009_5021.isContinuousSemigroup_crowdFlow`,
  `Papers.arxiv_1009_5021.hasDerivAt_crowdFlow_val`,
  `Papers.arxiv_1009_5021.hasDerivWithinAt_crowdFlow_val`,
  `Papers.arxiv_1009_5021.hasDerivAt_crowdFlow_coord`,
  `Papers.arxiv_1009_5021.dist_crowdFlow_le`,
  `Papers.arxiv_1009_5021.norm_crowdFlow_sub_le`,
  `Papers.arxiv_1009_5021.eq_crowdFlow_of_hasDerivWithinAt`: global continuous semi-flow on
  `Simplex V`.

## Source correspondence

Corresponds to `ex.tex` (Section 5):
- Eqs. (20)--(21) and Theorem 4 semi-flow setup (lines 66--75, 122--123): `crowdDrift`,
  `crowdFlow`, `isContinuousSemigroup_crowdFlow`, `hasDerivAt_crowdFlow_coord`,
  `eq_crowdFlow_of_hasDerivWithinAt`.
-/

public section

namespace Papers.arxiv_1009_5021

open Filter TopologicalSpace
open scoped NNReal Topology

section CrowdODE

variable {V : Type*} [Fintype V]

/-- Limiting drift vector field `V(y)` of the crowd dynamics ODE:
`V(y)_i = -y_i exp(-s y_i) + ∑_j y_j exp(-s y_j) Q_{j, i}`. -/
noncomputable def crowdDrift (G : SimpleGraph V) (s : ℝ) (y : V → ℝ) (i : V) : ℝ :=
  -(y i * Real.exp (-s * y i)) + ∑ j : V, y j * Real.exp (-s * y j) * routingMatrix G j i

/-- Coordinate formula for `crowdDrift`. -/
theorem crowdDrift_apply (G : SimpleGraph V) (s : ℝ) (y : V → ℝ) (i : V) :
    crowdDrift G s y i =
      -(y i * Real.exp (-s * y i)) + ∑ j : V, y j * Real.exp (-s * y j) * routingMatrix G j i := by
  rfl

/-- Coordinate sum of `crowdDrift G s y` vanishes whenever `G` is connected on a nontrivial vertex
set. -/
theorem sum_crowdDrift_eq_zero [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected) (s : ℝ)
    (y : V → ℝ) : ∑ i : V, crowdDrift G s y i = 0 := by
  dsimp only [crowdDrift]
  rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_comm]
  have hsum :
      ∑ j : V, ∑ i : V, y j * Real.exp (-s * y j) * routingMatrix G j i =
        ∑ j : V, y j * Real.exp (-s * y j) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.mul_sum, sum_routingMatrix_row hG j, mul_one]
  rw [hsum, neg_add_cancel]

private def clampUnit (u : ℝ) : ℝ := max 0 (min 1 u)

private lemma clampUnit_nonneg (u : ℝ) : 0 ≤ clampUnit u := le_max_left _ _

private lemma clampUnit_le_one (u : ℝ) : clampUnit u ≤ 1 := max_le zero_le_one (min_le_left _ _)

private lemma clampUnit_eq_self {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) : clampUnit u = u := by
  dsimp only [clampUnit]
  rw [min_eq_right hu1, max_eq_right hu0]

private lemma abs_clampUnit_sub_le (u v : ℝ) : |clampUnit u - clampUnit v| ≤ |u - v| := by
  dsimp only [clampUnit]
  rcases le_total u 1 with hu1 | hu1 <;> rcases le_total v 1 with hv1 | hv1
  · rw [min_eq_right hu1, min_eq_right hv1]
    rcases le_total 0 u with hu0 | hu0 <;> rcases le_total 0 v with hv0 | hv0
    · rw [max_eq_right hu0, max_eq_right hv0]
    · rw [max_eq_right hu0, max_eq_left hv0, sub_zero, abs_of_nonneg hu0,
        abs_of_nonneg (by linarith)]
      linarith
    · rw [max_eq_left hu0, max_eq_right hv0, zero_sub, abs_neg, abs_of_nonneg hv0,
        abs_of_nonpos (by linarith)]
      linarith
    · rw [max_eq_left hu0, max_eq_left hv0, sub_self, abs_zero]
      exact abs_nonneg _
  · rw [min_eq_right hu1, min_eq_left hv1, max_eq_right zero_le_one]
    rcases le_total 0 u with hu0 | hu0
    · rw [max_eq_right hu0, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith
    · rw [max_eq_left hu0, zero_sub, abs_neg, abs_one, abs_of_nonpos (by linarith)]
      linarith
  · rw [min_eq_left hu1, min_eq_right hv1, max_eq_right zero_le_one]
    rcases le_total 0 v with hv0 | hv0
    · rw [max_eq_right hv0, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
    · rw [max_eq_left hv0, sub_zero, abs_one, abs_of_nonneg (by linarith)]
      linarith
  · rw [min_eq_left hu1, min_eq_left hv1, max_eq_right zero_le_one, sub_self, abs_zero]
    exact abs_nonneg _

/-- Clamped drift field on `V → ℝ`, matching `crowdDrift G s` on `[0, 1]^V` while being
globally Lipschitz and uniformly bounded on all of `V → ℝ`. -/
noncomputable def crowdClampedDrift (G : SimpleGraph V) (s : ℝ) (y : V → ℝ) (i : V) :
    ℝ :=
  crowdDrift G s (fun j ↦ clampUnit (y j)) i

/-- `crowdClampedDrift` agrees with `crowdDrift` whenever all coordinates lie in `[0, 1]`. -/
theorem crowdClampedDrift_eq_crowdDrift (G : SimpleGraph V) (s : ℝ) {y : V → ℝ}
    (hy0 : ∀ i, 0 ≤ y i) (hy1 : ∀ i, y i ≤ 1) :
    crowdClampedDrift G s y = crowdDrift G s y := by
  ext i
  dsimp only [crowdClampedDrift]
  congr 1 with j
  exact clampUnit_eq_self (hy0 j) (hy1 j)

/-- Coordinate sum of `crowdClampedDrift G s y` vanishes on any connected nontrivial graph. -/
theorem sum_crowdClampedDrift_eq_zero [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected)
    (s : ℝ) (y : V → ℝ) : ∑ i : V, crowdClampedDrift G s y i = 0 := by
  dsimp only [crowdClampedDrift]
  exact sum_crowdDrift_eq_zero hG s (fun j ↦ clampUnit (y j))

private lemma abs_mul_exp_sub_mul_exp_le {s : ℝ} (hs : 0 ≤ s) {u v : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    |u * Real.exp (-s * u) - v * Real.exp (-s * v)| ≤ (1 + s) * |u - v| := by
  let g : ℝ → ℝ := fun x ↦ x * Real.exp (-s * x)
  have hderiv : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt g ((1 - s * x) * Real.exp (-s * x)) (Set.Icc (0 : ℝ) 1) x := by
    intro x _
    have hexp : HasDerivAt (fun t ↦ Real.exp (-s * t)) (Real.exp (-s * x) * (-s)) x := by
      simpa using ((hasDerivAt_id' x).const_mul (-s)).exp
    have hmul := (hasDerivAt_id' x).fun_mul hexp
    have heq : 1 * Real.exp (-s * x) + x * (Real.exp (-s * x) * (-s)) =
        (1 - s * x) * Real.exp (-s * x) := by ring
    rw [heq] at hmul
    exact hmul.hasDerivWithinAt
  have hbound : ∀ x ∈ Set.Icc (0 : ℝ) 1, ‖(1 - s * x) * Real.exp (-s * x)‖ ≤ 1 + s := by
    intro x hx
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have h1 : |1 - s * x| ≤ 1 + s := by
      calc |1 - s * x| ≤ |(1 : ℝ)| + |s * x| := abs_sub _ _
        _ = 1 + s * x := by rw [abs_one, abs_of_nonneg (mul_nonneg hs hx.1)]
        _ ≤ 1 + s * 1 := by gcongr; exact hx.2
        _ = 1 + s := by rw [mul_one]
    have h2 : Real.exp (-s * x) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [hx.1])
    calc |1 - s * x| * Real.exp (-s * x) ≤ (1 + s) * 1 :=
          mul_le_mul h1 h2 (Real.exp_pos _).le (by linarith)
      _ = 1 + s := mul_one _
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
    (convex_Icc (0 : ℝ) 1) ⟨hv0, hv1⟩ ⟨hu0, hu1⟩
  simpa only [g, Real.norm_eq_abs] using hmv

/-- Global Lipschitz bound for `crowdClampedDrift G s` with respect to the sup norm on `V → ℝ`. -/
theorem lipschitzWith_crowdClampedDrift (G : SimpleGraph V) {s : ℝ} (hs : 0 ≤ s) :
    LipschitzWith (⟨(1 + (Fintype.card V : ℝ)) * (1 + s), by positivity⟩ : ℝ≥0)
      (crowdClampedDrift G s) := by
  refine LipschitzWith.of_dist_le_mul fun y z ↦ ?_
  change dist (crowdClampedDrift G s y) (crowdClampedDrift G s z) ≤
    ((1 + (Fintype.card V : ℝ)) * (1 + s)) * dist y z
  rw [dist_pi_le_iff (by positivity)]
  intro i
  rw [Real.dist_eq]
  let φ (u : ℝ) : ℝ := u * Real.exp (-s * u)
  have hdiff : ∀ j : V, |φ (clampUnit (y j)) - φ (clampUnit (z j))| ≤ (1 + s) * dist y z := by
    intro j
    calc |φ (clampUnit (y j)) - φ (clampUnit (z j))|
        ≤ (1 + s) * |clampUnit (y j) - clampUnit (z j)| :=
          abs_mul_exp_sub_mul_exp_le hs (clampUnit_nonneg _) (clampUnit_le_one _)
            (clampUnit_nonneg _) (clampUnit_le_one _)
      _ ≤ (1 + s) * |y j - z j| :=
          mul_le_mul_of_nonneg_left (abs_clampUnit_sub_le (y j) (z j)) (by positivity)
      _ ≤ (1 + s) * dist y z := by
          gcongr
          rw [← Real.dist_eq]
          exact dist_le_pi_dist y z j
  have hcoord :
      crowdClampedDrift G s y i - crowdClampedDrift G s z i =
        -(φ (clampUnit (y i)) - φ (clampUnit (z i))) +
          ∑ j : V, (φ (clampUnit (y j)) - φ (clampUnit (z j))) * routingMatrix G j i := by
    have hsum_diff :
        ∑ j : V, φ (clampUnit (y j)) * routingMatrix G j i -
          ∑ j : V, φ (clampUnit (z j)) * routingMatrix G j i =
          ∑ j : V, (φ (clampUnit (y j)) - φ (clampUnit (z j))) * routingMatrix G j i := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    calc crowdClampedDrift G s y i - crowdClampedDrift G s z i
        = -(φ (clampUnit (y i))) + ∑ j : V, φ (clampUnit (y j)) * routingMatrix G j i -
            (-(φ (clampUnit (z i))) + ∑ j : V, φ (clampUnit (z j)) * routingMatrix G j i) := rfl
      _ = -(φ (clampUnit (y i)) - φ (clampUnit (z i))) +
            (∑ j : V, φ (clampUnit (y j)) * routingMatrix G j i -
              ∑ j : V, φ (clampUnit (z j)) * routingMatrix G j i) := by ring
      _ = -(φ (clampUnit (y i)) - φ (clampUnit (z i))) +
            ∑ j : V, (φ (clampUnit (y j)) - φ (clampUnit (z j))) * routingMatrix G j i := by
          rw [hsum_diff]
  rw [hcoord]
  calc |-(φ (clampUnit (y i)) - φ (clampUnit (z i))) +
          ∑ j : V, (φ (clampUnit (y j)) - φ (clampUnit (z j))) * routingMatrix G j i|
      ≤ |-(φ (clampUnit (y i)) - φ (clampUnit (z i)))| +
          |∑ j : V, (φ (clampUnit (y j)) - φ (clampUnit (z j))) * routingMatrix G j i| :=
          abs_add_le _ _
    _ ≤ (1 + s) * dist y z +
          ∑ j : V, |(φ (clampUnit (y j)) - φ (clampUnit (z j))) * routingMatrix G j i| := by
          rw [abs_neg]
          exact add_le_add (hdiff i) (Finset.abs_sum_le_sum_abs _ _)
    _ = (1 + s) * dist y z +
          ∑ j : V, |φ (clampUnit (y j)) - φ (clampUnit (z j))| * routingMatrix G j i := by
          congr 1
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (routingMatrix_nonneg G j i)]
    _ ≤ (1 + s) * dist y z + ∑ _j : V, ((1 + s) * dist y z) * 1 := by
          refine add_le_add le_rfl (Finset.sum_le_sum fun j _ ↦ ?_)
          exact mul_le_mul (hdiff j) (routingMatrix_le_one G j i)
            (routingMatrix_nonneg G j i) (by positivity)
    _ = ((1 + (Fintype.card V : ℝ)) * (1 + s)) * dist y z := by
          simp only [mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring

/-- Uniform sup-norm bound `‖crowdClampedDrift G s y‖ ≤ 1 + card V` when `0 ≤ s`. -/
theorem norm_crowdClampedDrift_le (G : SimpleGraph V) {s : ℝ} (hs : 0 ≤ s) (y : V → ℝ) :
    ‖crowdClampedDrift G s y‖ ≤ 1 + (Fintype.card V : ℝ) := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [Real.norm_eq_abs]
  have hterm : ∀ j : V, |clampUnit (y j) * Real.exp (-s * clampUnit (y j))| ≤ 1 := by
    intro j
    rw [abs_mul, abs_of_nonneg (clampUnit_nonneg _), abs_of_pos (Real.exp_pos _)]
    have hexp : Real.exp (-s * clampUnit (y j)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [clampUnit_nonneg (y j)])
    calc clampUnit (y j) * Real.exp (-s * clampUnit (y j))
        ≤ 1 * 1 := mul_le_mul (clampUnit_le_one _) hexp (Real.exp_pos _).le zero_le_one
      _ = 1 := one_mul 1
  dsimp only [crowdClampedDrift, crowdDrift]
  calc |-(clampUnit (y i) * Real.exp (-s * clampUnit (y i))) +
          ∑ j : V, clampUnit (y j) * Real.exp (-s * clampUnit (y j)) * routingMatrix G j i|
      ≤ |-(clampUnit (y i) * Real.exp (-s * clampUnit (y i)))| +
          |∑ j : V, clampUnit (y j) * Real.exp (-s * clampUnit (y j)) * routingMatrix G j i| :=
          abs_add_le _ _
    _ ≤ 1 + ∑ j : V, |clampUnit (y j) * Real.exp (-s * clampUnit (y j)) * routingMatrix G j i| := by
          rw [abs_neg]
          exact add_le_add (hterm i) (Finset.abs_sum_le_sum_abs _ _)
    _ = 1 + ∑ j : V, |clampUnit (y j) * Real.exp (-s * clampUnit (y j))| * routingMatrix G j i := by
          congr 1
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (routingMatrix_nonneg G j i)]
    _ ≤ 1 + ∑ _j : V, (1 : ℝ) * 1 := by
        refine add_le_add le_rfl (Finset.sum_le_sum fun j _ ↦ ?_)
        exact mul_le_mul (hterm j) (routingMatrix_le_one G j i)
          (routingMatrix_nonneg G j i) zero_le_one
    _ = 1 + (Fintype.card V : ℝ) := by simp

private lemma crowdClampedDrift_lip_cond (G : SimpleGraph V) {s : ℝ} (hs : 0 ≤ s) :
    ∀ x : V → ℝ, ∃ r > 0, ∃ L : ℝ≥0,
      LipschitzOnWith L (crowdClampedDrift G s) (Metric.ball x r) :=
  fun _ ↦ ⟨1, zero_lt_one, _, (lipschitzWith_crowdClampedDrift G hs).lipschitzOnWith⟩

private lemma crowdClampedDrift_bdd_cond (G : SimpleGraph V) {s : ℝ} (hs : 0 ≤ s) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : V → ℝ, ‖crowdClampedDrift G s x‖ ≤ M :=
  ⟨1 + (Fintype.card V : ℝ), by positivity, norm_crowdClampedDrift_le G hs⟩

private noncomputable def crowdAmbientFlow (G : SimpleGraph V) {s : ℝ} (hs : 0 ≤ s) :
    (V → ℝ) → ℝ → (V → ℝ) :=
  ODE.boundedLipschitzFlow (crowdClampedDrift G s)
    (crowdClampedDrift_lip_cond G hs) (crowdClampedDrift_bdd_cond G hs)

private lemma crowdAmbientFlow_zero (G : SimpleGraph V) {s : ℝ} (hs : 0 ≤ s) (y : V → ℝ) :
    crowdAmbientFlow G hs y 0 = y :=
  ODE.boundedLipschitzFlow_zero _ _ _ y

private lemma crowdAmbientFlow_add (G : SimpleGraph V) {s : ℝ} (hs : 0 ≤ s) (y : V → ℝ)
    (t₁ t₂ : ℝ) :
    crowdAmbientFlow G hs y (t₁ + t₂) =
      crowdAmbientFlow G hs (crowdAmbientFlow G hs y t₁) t₂ :=
  ODE.boundedLipschitzFlow_add _ _ _ y t₁ t₂

private lemma hasDerivAt_crowdAmbientFlow (G : SimpleGraph V) {s : ℝ} (hs : 0 ≤ s) (y : V → ℝ)
    (t : ℝ) :
    HasDerivAt (crowdAmbientFlow G hs y)
      (crowdClampedDrift G s (crowdAmbientFlow G hs y t)) t :=
  ODE.hasDerivAt_boundedLipschitzFlow _ _ _ y t

private lemma continuous_crowdAmbientFlow (G : SimpleGraph V) {s : ℝ} (hs : 0 ≤ s) :
    Continuous (fun p : (V → ℝ) × ℝ ↦ crowdAmbientFlow G hs p.1 p.2) :=
  ODE.continuous_boundedLipschitzFlow _ _ _

private lemma hasDerivAt_min_zero_sq (a : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (min 0 x) ^ 2) (2 * min 0 a) a := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hquad (u v : ℝ) :
      0 ≤ (min 0 v) ^ 2 - (min 0 u) ^ 2 - (v - u) * (2 * min 0 u) ∧
      (min 0 v) ^ 2 - (min 0 u) ^ 2 - (v - u) * (2 * min 0 u) ≤ (v - u) ^ 2 := by
    rcases le_total u 0 with hu | hu <;> rcases le_total v 0 with hv | hv
    · rw [min_eq_right hu, min_eq_right hv]
      have hid : v ^ 2 - u ^ 2 - (v - u) * (2 * u) = (v - u) ^ 2 := by ring
      rw [hid]
      exact ⟨sq_nonneg _, le_rfl⟩
    · rw [min_eq_right hu, min_eq_left hv]
      constructor <;> nlinarith [sq_nonneg u, sq_nonneg v]
    · rw [min_eq_left hu, min_eq_right hv]
      constructor <;> nlinarith [sq_nonneg u, sq_nonneg v]
    · rw [min_eq_left hu, min_eq_left hv]
      constructor <;> nlinarith [sq_nonneg (v - u)]
  have hnorm : Tendsto (fun t : ℝ ↦
      |(t⁻¹ * ((min 0 (a + t)) ^ 2 - (min 0 a) ^ 2)) - 2 * min 0 a|) (𝓝[≠] 0) (𝓝 0) := by
    refine squeeze_zero' (g := fun t : ℝ ↦ |t|) (Eventually.of_forall fun _ ↦ abs_nonneg _)
      (eventually_nhdsWithin_of_forall fun t ht0 ↦ ?_) ?_
    · have ht0' : t ≠ 0 := ht0
      have heq : t⁻¹ * ((min 0 (a + t)) ^ 2 - (min 0 a) ^ 2) - 2 * min 0 a =
          t⁻¹ * ((min 0 (a + t)) ^ 2 - (min 0 a) ^ 2 -
            ((a + t) - a) * (2 * min 0 a)) := by
        field_simp [ht0']
        ring
      have hp := hquad a (a + t)
      rw [heq, abs_mul, abs_inv]
      calc |t|⁻¹ * |(min 0 (a + t)) ^ 2 - (min 0 a) ^ 2 - (a + t - a) * (2 * min 0 a)|
          = |t|⁻¹ * ((min 0 (a + t)) ^ 2 - (min 0 a) ^ 2 - (a + t - a) * (2 * min 0 a)) := by
            rw [abs_of_nonneg hp.1]
        _ ≤ |t|⁻¹ * ((a + t - a) ^ 2) :=
            mul_le_mul_of_nonneg_left hp.2 (inv_nonneg.mpr (abs_nonneg _))
        _ = |t| := by
            rw [add_sub_cancel_left, ← sq_abs, sq, ← mul_assoc,
              inv_mul_cancel₀ (abs_ne_zero.mpr ht0'), one_mul]
    · simpa using (continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Real.norm_eq_abs, slope_def_module, vadd_eq_add, smul_eq_mul] using hnorm

private lemma crowdAmbientFlow_nonneg {G : SimpleGraph V}
    {s : ℝ} (hs : 0 ≤ s) {y : V → ℝ} (hy0 : ∀ i, 0 ≤ y i) {t : ℝ} (ht : 0 ≤ t) (i : V) :
    0 ≤ crowdAmbientFlow G hs y t i := by
  let x : ℝ → V → ℝ := crowdAmbientFlow G hs y
  let N (r : ℝ) : ℝ := ∑ j : V, (min 0 (x r j)) ^ 2
  have hx_deriv (r : ℝ) (j : V) :
      HasDerivAt (fun u ↦ x u j) (crowdClampedDrift G s (x r) j) r :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) j).hasFDerivAt.comp_hasDerivAt r
      (hasDerivAt_crowdAmbientFlow G hs y r)
  have hN_deriv (r : ℝ) :
      HasDerivAt N (∑ j : V, 2 * min 0 (x r j) * crowdClampedDrift G s (x r) j) r :=
    HasDerivAt.fun_sum fun j _ ↦ by
      simpa only [Function.comp_def] using
        (hasDerivAt_min_zero_sq (x r j)).comp r (hx_deriv r j)
  have hN_noninc (r : ℝ) :
      ∑ j : V, 2 * min 0 (x r j) * crowdClampedDrift G s (x r) j ≤ 0 := by
    refine Finset.sum_nonpos fun j _ ↦ ?_
    by_cases hj : x r j ≤ 0
    · have hclamp0 : clampUnit (x r j) = 0 := by
        dsimp only [clampUnit]
        rw [min_eq_right (hj.trans zero_le_one), max_eq_left hj]
      have hdrift_nn : 0 ≤ crowdClampedDrift G s (x r) j := by
        dsimp only [crowdClampedDrift, crowdDrift]
        rw [hclamp0, zero_mul, neg_zero, zero_add]
        exact Finset.sum_nonneg fun k _ ↦ mul_nonneg
          (mul_nonneg (clampUnit_nonneg _) (Real.exp_pos _).le) (routingMatrix_nonneg G k j)
      have hmin_np : 2 * min 0 (x r j) ≤ 0 := by linarith [min_le_left (0 : ℝ) (x r j)]
      exact mul_nonpos_of_nonpos_of_nonneg hmin_np hdrift_nn
    · have hmin_eq : min 0 (x r j) = 0 := min_eq_left (le_of_not_ge hj)
      rw [hmin_eq, mul_zero, zero_mul]
  have hN_anti : Antitone N :=
    antitone_of_deriv_nonpos (fun r ↦ (hN_deriv r).differentiableAt)
      (fun r ↦ by rw [(hN_deriv r).deriv]; exact hN_noninc r)
  have hN0 : N 0 = 0 := by
    dsimp only [N]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hj0 : 0 ≤ x 0 j := by simpa [x, crowdAmbientFlow_zero] using hy0 j
    rw [min_eq_left hj0]
    norm_num
  have hNt_le : N t ≤ 0 := hN0 ▸ hN_anti ht
  have hNt_nn : 0 ≤ N t := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hNt0 : N t = 0 := le_antisymm hNt_le hNt_nn
  have hi_sq : (min 0 (x t i)) ^ 2 = 0 := by
    have hle : (min 0 (x t i)) ^ 2 ≤ N t := by
      dsimp only [N]
      exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (min 0 (x t j))) (Finset.mem_univ i)
    exact le_antisymm (hle.trans_eq hNt0) (sq_nonneg _)
  have hmin0 : min 0 (x t i) = 0 := sq_eq_zero_iff.mp hi_sq
  exact min_eq_left_iff.mp hmin0

private lemma crowdAmbientFlow_sum_eq_one [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected)
    {s : ℝ} (hs : 0 ≤ s) {y : V → ℝ} (hsum : ∑ i : V, y i = 1) (t : ℝ) :
    ∑ i : V, crowdAmbientFlow G hs y t i = 1 := by
  let S : ℝ → ℝ := fun r ↦ ∑ i : V, crowdAmbientFlow G hs y r i
  have hS_deriv (r : ℝ) : HasDerivAt S 0 r := by
    have hs_deriv :
        HasDerivAt S (∑ i : V, crowdClampedDrift G s (crowdAmbientFlow G hs y r) i) r :=
      HasDerivAt.fun_sum fun i _ ↦
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt r
          (hasDerivAt_crowdAmbientFlow G hs y r)
    rwa [sum_crowdClampedDrift_eq_zero hG s] at hs_deriv
  have hconst := is_const_of_deriv_eq_zero (fun r ↦ (hS_deriv r).differentiableAt)
    (fun r ↦ (hS_deriv r).deriv) t 0
  have hS0 : S 0 = 1 := by simp only [S, crowdAmbientFlow_zero, hsum]
  exact hconst.trans hS0

/-- Global continuous semi-flow `crowdFlow hG hs : ℝ → Simplex V → Simplex V` generated by
`crowdDrift G s`, clamping negative times to `max t 0` so it forms a
`Dynamics.Semigroup.IsContinuousSemigroup` on `Simplex V`. -/
noncomputable def crowdFlow [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected)
    {s : ℝ} (hs : 0 ≤ s) (t : ℝ) (y : Simplex V) : Simplex V :=
  ⟨crowdAmbientFlow G hs y.1 (max t 0),
    fun i ↦ crowdAmbientFlow_nonneg hs y.2.1 (le_max_right t 0) i,
    crowdAmbientFlow_sum_eq_one hG hs y.2.2 (max t 0)⟩

private lemma crowdFlow_val [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected) {s : ℝ}
    (hs : 0 ≤ s) {t : ℝ} (ht : 0 ≤ t) (y : Simplex V) :
    (crowdFlow hG hs t y).1 = crowdAmbientFlow G hs y.1 t := by
  dsimp only [crowdFlow]
  rw [max_eq_left ht]

@[simp]
theorem crowdFlow_zero [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected) {s : ℝ} (hs : 0 ≤ s)
    (y : Simplex V) : crowdFlow hG hs 0 y = y := by
  ext i
  rw [crowdFlow_val hG hs le_rfl y, crowdAmbientFlow_zero]

/-- Semigroup property `crowdFlow hG hs (t₁ + t₂) y = crowdFlow hG hs t₂ (crowdFlow hG hs t₁ y)`
for nonnegative times `t₁, t₂ ≥ 0`. -/
theorem crowdFlow_add [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected) {s : ℝ} (hs : 0 ≤ s)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (y : Simplex V) :
    crowdFlow hG hs (t₁ + t₂) y = crowdFlow hG hs t₂ (crowdFlow hG hs t₁ y) := by
  ext i
  rw [crowdFlow_val hG hs (add_nonneg ht₁ ht₂) y, crowdFlow_val hG hs ht₂,
    crowdFlow_val hG hs ht₁, crowdAmbientFlow_add]

/-- `crowdFlow hG hs` is a space-continuous dynamical semigroup on `Simplex V`. -/
theorem isContinuousSemigroup_crowdFlow [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected)
    {s : ℝ} (hs : 0 ≤ s) :
    Dynamics.Semigroup.IsContinuousSemigroup (crowdFlow hG hs) := by
  refine ⟨fun y ↦ crowdFlow_zero hG hs y,
    fun t₁ t₂ ht₁ ht₂ y ↦ ?_,
    fun t _ ↦ Continuous.subtype_mk
      ((continuous_crowdAmbientFlow G hs).comp (continuous_subtype_val.prodMk continuous_const)) _⟩
  rw [add_comm t₁ t₂]
  exact crowdFlow_add hG hs ht₂ ht₁ y

/-- Continuity of the ambient trajectory `r ↦ (crowdFlow hG hs r y₀).1` in time `r : ℝ`. -/
theorem continuous_crowdFlow_time [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected)
    {s : ℝ} (hs : 0 ≤ s) (y₀ : Simplex V) :
    Continuous (fun r : ℝ ↦ (crowdFlow hG hs r y₀).1) :=
  (continuous_crowdAmbientFlow G hs).comp
    (continuous_const.prodMk (continuous_id.max continuous_const))

/-- Time derivative of `r ↦ (crowdFlow hG hs r y₀).1` at any positive time `t > 0` equals
`crowdDrift G s (crowdFlow hG hs t y₀).1`. -/
theorem hasDerivAt_crowdFlow_val [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected) {s : ℝ}
    (hs : 0 ≤ s) (y₀ : Simplex V) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun r ↦ (crowdFlow hG hs r y₀).1)
      (crowdDrift G s (crowdFlow hG hs t y₀).1) t := by
  have hev : (fun r ↦ (crowdFlow hG hs r y₀).1) =ᶠ[𝓝 t] crowdAmbientFlow G hs y₀.1 := by
    filter_upwards [Ioi_mem_nhds ht] with r hr
    exact crowdFlow_val hG hs hr.le y₀
  have hderiv := (hasDerivAt_crowdAmbientFlow G hs y₀.1 t).congr_of_eventuallyEq hev
  have hclamp :
      crowdClampedDrift G s (crowdAmbientFlow G hs y₀.1 t) =
        crowdDrift G s (crowdFlow hG hs t y₀).1 := by
    rw [← crowdFlow_val hG hs ht.le y₀]
    exact crowdClampedDrift_eq_crowdDrift G s (crowdFlow hG hs t y₀).2.1
      (simplex_le_one V (crowdFlow hG hs t y₀))
  rwa [hclamp] at hderiv

/-- Right-hand time derivative of `r ↦ (crowdFlow hG hs r y₀).1` on `Set.Ici t` at any `t ≥ 0`
equals `crowdDrift G s (crowdFlow hG hs t y₀).1`. -/
theorem hasDerivWithinAt_crowdFlow_val [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected)
    {s : ℝ} (hs : 0 ≤ s) (y₀ : Simplex V) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun r ↦ (crowdFlow hG hs r y₀).1)
      (crowdDrift G s (crowdFlow hG hs t y₀).1) (Set.Ici t) t := by
  have hev : (fun r ↦ (crowdFlow hG hs r y₀).1) =ᶠ[𝓝[Set.Ici t] t]
      crowdAmbientFlow G hs y₀.1 := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact crowdFlow_val hG hs (ht.trans hr) y₀
  have hderiv := ((hasDerivAt_crowdAmbientFlow G hs y₀.1 t).hasDerivWithinAt).congr_of_eventuallyEq
    hev (crowdFlow_val hG hs ht y₀)
  have hclamp :
      crowdClampedDrift G s (crowdAmbientFlow G hs y₀.1 t) =
        crowdDrift G s (crowdFlow hG hs t y₀).1 := by
    rw [← crowdFlow_val hG hs ht y₀]
    exact crowdClampedDrift_eq_crowdDrift G s (crowdFlow hG hs t y₀).2.1
      (simplex_le_one V (crowdFlow hG hs t y₀))
  rwa [hclamp] at hderiv

/-- Coordinatewise ODE identity `d/dt (crowdFlow hG hs t y₀)_i = crowdDrift G s (crowdFlow ...) i`
for all `t > 0`. -/
theorem hasDerivAt_crowdFlow_coord [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected)
    {s : ℝ} (hs : 0 ≤ s) (y₀ : Simplex V) {t : ℝ} (ht : 0 < t) (i : V) :
    HasDerivAt (fun r ↦ (crowdFlow hG hs r y₀).1 i)
      (crowdDrift G s (crowdFlow hG hs t y₀).1 i) t :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_crowdFlow_val hG hs y₀ ht)

/-- Coordinatewise right-hand ODE identity on `Set.Ici t` for all `t ≥ 0`. -/
theorem hasDerivWithinAt_crowdFlow_coord [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected)
    {s : ℝ} (hs : 0 ≤ s) (y₀ : Simplex V) {t : ℝ} (ht : 0 ≤ t) (i : V) :
    HasDerivWithinAt (fun r ↦ (crowdFlow hG hs r y₀).1 i)
      (crowdDrift G s (crowdFlow hG hs t y₀).1 i) (Set.Ici t) t :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) i).hasFDerivAt.comp_hasDerivWithinAt t
    (hasDerivWithinAt_crowdFlow_val hG hs y₀ ht)

/-- Gronwall stability bound between two `crowdFlow` trajectories starting at `y₁, y₂ : Simplex V`
at time `t ≥ 0`. -/
theorem dist_crowdFlow_le [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected) {s : ℝ}
    (hs : 0 ≤ s) (y₁ y₂ : Simplex V) {t : ℝ} (ht : 0 ≤ t) :
    dist (crowdFlow hG hs t y₁) (crowdFlow hG hs t y₂) ≤
      dist y₁ y₂ * Real.exp ((1 + (Fintype.card V : ℝ)) * (1 + s) * t) := by
  have hv : ∀ _ : ℝ,
      LipschitzWith ⟨(1 + (Fintype.card V : ℝ)) * (1 + s), by positivity⟩ (crowdClampedDrift G s) :=
    fun _ ↦ lipschitzWith_crowdClampedDrift G hs
  have h1 : ContinuousOn (crowdAmbientFlow G hs y₁.1) (Set.Icc 0 t) :=
    ((continuous_crowdAmbientFlow G hs).comp (continuous_const.prodMk continuous_id)).continuousOn
  have h2 : ContinuousOn (crowdAmbientFlow G hs y₂.1) (Set.Icc 0 t) :=
    ((continuous_crowdAmbientFlow G hs).comp (continuous_const.prodMk continuous_id)).continuousOn
  have hd1 : ∀ r ∈ Set.Ico 0 t,
      HasDerivWithinAt (crowdAmbientFlow G hs y₁.1)
        (crowdClampedDrift G s (crowdAmbientFlow G hs y₁.1 r)) (Set.Ici r) r :=
    fun r _ ↦ (hasDerivAt_crowdAmbientFlow G hs y₁.1 r).hasDerivWithinAt
  have hd2 : ∀ r ∈ Set.Ico 0 t,
      HasDerivWithinAt (crowdAmbientFlow G hs y₂.1)
        (crowdClampedDrift G s (crowdAmbientFlow G hs y₂.1 r)) (Set.Ici r) r :=
    fun r _ ↦ (hasDerivAt_crowdAmbientFlow G hs y₂.1 r).hasDerivWithinAt
  have hgron := dist_le_of_trajectories_ODE hv h1 hd1 h2 hd2
    (by simp only [crowdAmbientFlow_zero]; exact le_rfl) t ⟨ht, le_rfl⟩
  rw [Subtype.dist_eq, Subtype.dist_eq, crowdFlow_val hG hs ht, crowdFlow_val hG hs ht]
  refine hgron.trans_eq ?_
  congr 2
  rw [sub_zero]
  rfl

/-- Time-Lipschitz increment bound for `crowdFlow hG hs` for `t₁, t₂ ≥ 0`. -/
theorem norm_crowdFlow_sub_le [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected) {s : ℝ}
    (hs : 0 ≤ s) (y₀ : Simplex V) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) :
    ‖(crowdFlow hG hs t₁ y₀).1 - (crowdFlow hG hs t₂ y₀).1‖ ≤
      (1 + (Fintype.card V : ℝ)) * |t₁ - t₂| := by
  rw [crowdFlow_val hG hs ht₁, crowdFlow_val hG hs ht₂]
  exact ODE.norm_boundedLipschitzFlow_sub_le (crowdClampedDrift G s)
    (crowdClampedDrift_lip_cond G hs) (crowdClampedDrift_bdd_cond G hs)
    (norm_crowdClampedDrift_le G hs) y₀.1 t₂ t₁

/-- Cauchy-Lipschitz uniqueness on `Simplex V`: any continuous trajectory `y : ℝ → Simplex V` on
`[0, T]` with right derivative `crowdDrift G s (y t).1` on `[0, T)` agrees with
`crowdFlow hG hs · (y 0)` throughout `[0, T]`. -/
theorem eq_crowdFlow_of_hasDerivWithinAt [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected)
    {s : ℝ} (hs : 0 ≤ s) {y : ℝ → Simplex V} {T : ℝ}
    (hy_cont : ContinuousOn (fun t ↦ (y t).1) (Set.Icc 0 T))
    (hy_deriv : ∀ t ∈ Set.Ico 0 T,
      HasDerivWithinAt (fun r ↦ (y r).1) (crowdDrift G s (y t).1) (Set.Ici t) t)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    y t = crowdFlow hG hs t (y 0) := by
  ext i
  let L : ℝ≥0 := ⟨(1 + (Fintype.card V : ℝ)) * (1 + s), by positivity⟩
  have hv : ∀ _ : ℝ, LipschitzWith L (crowdClampedDrift G s) :=
    fun _ ↦ lipschitzWith_crowdClampedDrift G hs
  have hy_clamp : ∀ r ∈ Set.Ico 0 T,
      HasDerivWithinAt (fun u ↦ (y u).1)
        (crowdClampedDrift G s (y r).1) (Set.Ici r) r := fun r hr ↦ by
    rw [crowdClampedDrift_eq_crowdDrift G s (y r).2.1 (simplex_le_one V (y r))]
    exact hy_deriv r hr
  have hf : ContinuousOn (crowdAmbientFlow G hs (y 0).1) (Set.Icc 0 T) :=
    ((continuous_crowdAmbientFlow G hs).comp (continuous_const.prodMk continuous_id)).continuousOn
  have hfd : ∀ r ∈ Set.Ico 0 T,
      HasDerivWithinAt (crowdAmbientFlow G hs (y 0).1)
        (crowdClampedDrift G s (crowdAmbientFlow G hs (y 0).1 r)) (Set.Ici r) r :=
    fun r _ ↦ (hasDerivAt_crowdAmbientFlow G hs (y 0).1 r).hasDerivWithinAt
  have hdist := dist_le_of_trajectories_ODE hv hy_cont hy_clamp hf hfd
    (by simp only [crowdAmbientFlow_zero, dist_self]; exact le_rfl) t ht
  rw [zero_mul, dist_le_zero] at hdist
  have hval := congrFun hdist i
  rwa [crowdFlow_val hG hs ht.1 (y 0)]

end CrowdODE

end Papers.arxiv_1009_5021
