module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: T. Hoheisel, C. Kanzow, B. S. Mordukhovich,
   H. Phan, "Generalized Newton's Method based on Graphical Derivatives", arXiv:1009.0410v1,
   https://arxiv.org/abs/1009.0410v1. Original paper copyright (c) 2010 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1009_0410.GraphicalDerivatives
public import Papers.arxiv_1009_0410.ThibaultRegularity

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue

/-!
# Semismoothness Equivalence and Nonsmooth Examples for Generalized Newton Methods

This module formalizes the semismoothness characterizations and the planar non-Lipschitz bijective
Newton example of Hoheisel, Kanzow, Mordukhovich, and Phan (`arXiv:1009.0410v1`, Section 4) under
standard Lean axioms:

1. **Semismoothness and Clarke–Newton Taylor approximation**:
   - Facchinei–Pang directional Clarke-Jacobian limit `HasSemismoothJacobianLimitAt`, its
     sequential characterization, and full neighborhood-differentiable semismoothness
     `IsSemismoothAt`;
   - Pang–Qi Clarke–Newton Taylor-approximation property `HasClarkeNewtonApproxAt` and its origin
     shift characterization;
   - Qi–Sun directional differentiability theorem
     `hasRightDirDerivAt_of_hasSemismoothJacobianLimitAt` showing that local Lipschitz continuity
     and the directional Clarke-Jacobian limit imply right directional differentiability at the
     reference point with matching directional limit;
   - Pang–Qi / Facchinei–Pang equivalences
     `hasSemismoothJacobianLimitAt_iff_hasClarkeNewtonApproxAt` and
     `isSemismoothAt_iff_hasClarkeNewtonApproxAt`, together with the canonical bridges
     `isSemismoothWrtAt_clarkeJacobian_iff` and
     `isSemismoothAt_iff_isSemismoothWrtAt_clarkeJacobian` to `Optimization.IsSemismoothWrtAt`.
2. **Planar non-Lipschitz bijective Newton example (`nonLipBijectionMap`)**:
   - The map $H(x_0, x_1) = (x_1 \sqrt{|x_0| + |x_1|^3}, x_0)$ on `EuclideanSpace ℝ (Fin 2)` is a
     continuous global bijection fixing `0` that fails `LocallyLipschitzAt` at `0` (with unbounded
     difference quotients between $(t^3, t)$ and $(0, t)$ as $t \downarrow 0$), yet admits an
     exact singleton restrictive graphical derivative in the radial Newton direction `0 - x`
     satisfying a uniform $O(\|x\| \sqrt{\|x\| + \|x\|^3}) = o(\|x\|)$ Newton-approximation bound.

## Main declarations

- `Papers.arxiv_1009_0410.HasSemismoothJacobianLimitAt`,
  `Papers.arxiv_1009_0410.hasSemismoothJacobianLimitAt_iff_seq`,
  `Papers.arxiv_1009_0410.IsSemismoothAt`,
  `Papers.arxiv_1009_0410.HasClarkeNewtonApproxAt`,
  `Papers.arxiv_1009_0410.hasClarkeNewtonApproxAt_iff_nhds_zero`,
  `Papers.arxiv_1009_0410.hasRightDirDerivAt_of_hasSemismoothJacobianLimitAt`,
  `Papers.arxiv_1009_0410.hasSemismoothJacobianLimitAt_iff_hasClarkeNewtonApproxAt`,
  `Papers.arxiv_1009_0410.isSemismoothAt_iff_hasClarkeNewtonApproxAt`,
  `Papers.arxiv_1009_0410.IsSemismoothAt.hasClarkeNewtonApproxAt`,
  `Papers.arxiv_1009_0410.isSemismoothWrtAt_clarkeJacobian_iff`,
  `Papers.arxiv_1009_0410.isSemismoothAt_iff_isSemismoothWrtAt_clarkeJacobian`.
- `Papers.arxiv_1009_0410.nonLipBijectionMap`,
  `Papers.arxiv_1009_0410.continuous_nonLipBijectionMap`,
  `Papers.arxiv_1009_0410.injective_nonLipBijectionMap`,
  `Papers.arxiv_1009_0410.bijective_nonLipBijectionMap`,
  `Papers.arxiv_1009_0410.not_locallyLipschitzAt_nonLipBijectionMap_zero`,
  `Papers.arxiv_1009_0410.nonLipBijectionRadialDeriv`,
  `Papers.arxiv_1009_0410.restrGraphicalDeriv_nonLipBijectionMap_neg_eq_singleton`,
  `Papers.arxiv_1009_0410.norm_nonLipBijectionMap_newton_approx_le`,
  `Papers.arxiv_1009_0410.eventually_norm_nonLipBijectionMap_newton_approx_le`.

## Source correspondence

Anchored to `hkmp10.tex` (Section 4, lines 1210–1237, 1316–1320,
and 1331–1385):
- Equations (4.12) and (4.13): `HasSemismoothJacobianLimitAt`,
  `IsSemismoothAt`, `HasClarkeNewtonApproxAt`,
  `hasRightDirDerivAt_of_hasSemismoothJacobianLimitAt`,
  `hasSemismoothJacobianLimitAt_iff_hasClarkeNewtonApproxAt`,
  `isSemismoothAt_iff_hasClarkeNewtonApproxAt`,
  `isSemismoothWrtAt_clarkeJacobian_iff`,
  `isSemismoothAt_iff_isSemismoothWrtAt_clarkeJacobian`.
- `Example 4.10` (equation (4.15)): `nonLipBijectionMap`,
  `continuous_nonLipBijectionMap`, `injective_nonLipBijectionMap`,
  `bijective_nonLipBijectionMap`, `not_locallyLipschitzAt_nonLipBijectionMap_zero`,
  `restrGraphicalDeriv_nonLipBijectionMap_neg_eq_singleton`,
  `norm_nonLipBijectionMap_newton_approx_le`,
  `eventually_norm_nonLipBijectionMap_newton_approx_le`.
-/

public section

open Filter Set
open scoped Topology NNReal Pointwise

namespace Papers.arxiv_1009_0410

/-! ### Part 1: Semismoothness and Clarke–Newton Taylor Approximation -/

section SemismoothTheory

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Directional Clarke-Jacobian limit condition at `xBar`: for every direction `z : E`, there
exists `L : F` such that `A h → L` uniformly over `A ∈ clarkeJacobian H (xBar + t • h)` as
`h → z` and `t ↓ 0`. -/
def HasSemismoothJacobianLimitAt (H : E → F) (xBar : E) : Prop :=
  ∀ z : E, ∃ L : F, ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ),
    ∀ t : ℝ, 0 < t → t < δ → ∀ h : E, ‖h - z‖ < δ →
      ∀ A ∈ VariationalAnalysis.clarkeJacobian H (xBar + t • h), ‖A h - L‖ < ε

/-- Definitional unfolding of `HasSemismoothJacobianLimitAt`. -/
theorem hasSemismoothJacobianLimitAt_def (H : E → F) (xBar : E) :
    HasSemismoothJacobianLimitAt H xBar =
      (∀ z : E, ∃ L : F, ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ),
        ∀ t : ℝ, 0 < t → t < δ → ∀ h : E, ‖h - z‖ < δ →
          ∀ A ∈ VariationalAnalysis.clarkeJacobian H (xBar + t • h), ‖A h - L‖ < ε) := by rfl

/-- Logical characterization unfolding `HasSemismoothJacobianLimitAt`. -/
@[simp, grind =]
theorem hasSemismoothJacobianLimitAt_iff {H : E → F} {xBar : E} :
    HasSemismoothJacobianLimitAt H xBar ↔
      ∀ z : E, ∃ L : F, ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ),
        ∀ t : ℝ, 0 < t → t < δ → ∀ h : E, ‖h - z‖ < δ →
          ∀ A ∈ VariationalAnalysis.clarkeJacobian H (xBar + t • h), ‖A h - L‖ < ε := by rfl

/-- Sequential characterization of `HasSemismoothJacobianLimitAt`: along every sequence
`tSeq k > 0` with `tSeq k → 0`, `hSeq k → z`, and
`ASeq k ∈ clarkeJacobian H (xBar + tSeq k • hSeq k)`, the evaluations `ASeq k (hSeq k)` converge
to a common limit `L`. -/
theorem hasSemismoothJacobianLimitAt_iff_seq {H : E → F} {xBar : E} :
    HasSemismoothJacobianLimitAt H xBar ↔
      ∀ z : E, ∃ L : F, ∀ (tSeq : ℕ → ℝ) (hSeq : ℕ → E) (ASeq : ℕ → E →L[ℝ] F),
        (∀ k, 0 < tSeq k) → Tendsto tSeq atTop (𝓝 0) → Tendsto hSeq atTop (𝓝 z) →
        (∀ k, ASeq k ∈ VariationalAnalysis.clarkeJacobian H (xBar + tSeq k • hSeq k)) →
        Tendsto (fun k ↦ ASeq k (hSeq k)) atTop (𝓝 L) := by
  refine forall_congr' fun z ↦ exists_congr fun L ↦ ⟨fun hL tSeq hSeq ASeq htPos htLim hhLim hA ↦
    Metric.tendsto_atTop.mpr fun ε hε ↦ ?_, fun hSeqLim ε hε ↦ ?_⟩
  · obtain ⟨δ, hδ, hB⟩ := hL ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      ((htLim.eventually (Iio_mem_nhds hδ)).and
        (hhLim.eventually (Metric.ball_mem_nhds z hδ)))
    refine ⟨N, fun k hk ↦ ?_⟩
    obtain ⟨htk, hhk⟩ := hN k hk
    rw [dist_eq_norm]
    exact hB (tSeq k) (htPos k) htk (hSeq k)
      (by simpa [dist_eq_norm] using Metric.mem_ball.mp hhk) (ASeq k) (hA k)
  · by_contra hno
    push Not at hno
    have hex : ∀ k : ℕ, ∃ (t : ℝ) (h : E) (A : E →L[ℝ] F),
        0 < t ∧ t < ((k : ℝ) + 1)⁻¹ ∧ ‖h - z‖ < ((k : ℝ) + 1)⁻¹ ∧
        A ∈ VariationalAnalysis.clarkeJacobian H (xBar + t • h) ∧ ε ≤ ‖A h - L‖ := fun k ↦ by
      obtain ⟨t, ht0, htk, h, hhk, A, hA, hge⟩ := hno (((k : ℝ) + 1)⁻¹) (by positivity)
      exact ⟨t, h, A, ht0, htk, hhk, hA, hge⟩
    choose tSeq hSeq ASeq htPos htLt hhLt hA hGe using hex
    have hinv0 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) := by
      simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have htLim : Tendsto tSeq atTop (𝓝 0) :=
      squeeze_zero (fun k ↦ (htPos k).le) (fun k ↦ (htLt k).le) hinv0
    have hhLim : Tendsto hSeq atTop (𝓝 z) :=
      tendsto_iff_norm_sub_tendsto_zero.mpr
        (squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ (hhLt k).le) hinv0)
    have hALim := hSeqLim tSeq hSeq ASeq htPos htLim hhLim hA
    obtain ⟨k, hk⟩ := (hALim.eventually (Metric.ball_mem_nhds L hε)).exists
    have hk' : ‖ASeq k (hSeq k) - L‖ < ε := by simpa [Metric.mem_ball, dist_eq_norm] using hk
    exact (hGe k).not_gt hk'

/-- Semismoothness of `H : E → F` at `xBar`: `H` is locally Lipschitz at `xBar`, right
directionally differentiable on a neighborhood of `xBar`, and satisfies
`HasSemismoothJacobianLimitAt H xBar`. -/
def IsSemismoothAt (H : E → F) (xBar : E) : Prop :=
  VariationalAnalysis.LocallyLipschitzAt H xBar ∧
    (∀ᶠ x in 𝓝 xBar, ∃ D, Optimization.HasRightDirDerivAt H D x) ∧
    HasSemismoothJacobianLimitAt H xBar

/-- Definitional unfolding of `IsSemismoothAt`. -/
theorem isSemismoothAt_def (H : E → F) (xBar : E) :
    IsSemismoothAt H xBar =
      (VariationalAnalysis.LocallyLipschitzAt H xBar ∧
        (∀ᶠ x in 𝓝 xBar, ∃ D, Optimization.HasRightDirDerivAt H D x) ∧
        HasSemismoothJacobianLimitAt H xBar) := by rfl

/-- Logical characterization unfolding `IsSemismoothAt`. -/
@[simp, grind =]
theorem isSemismoothAt_iff {H : E → F} {xBar : E} :
    IsSemismoothAt H xBar ↔
      VariationalAnalysis.LocallyLipschitzAt H xBar ∧
        (∀ᶠ x in 𝓝 xBar, ∃ D, Optimization.HasRightDirDerivAt H D x) ∧
        HasSemismoothJacobianLimitAt H xBar := by rfl

/-- Clarke–Newton Taylor-approximation property at `xBar`:
`‖H x - H xBar - A (x - xBar)‖ = o(‖x - xBar‖)` uniformly over `A ∈ clarkeJacobian H x` as
`x → xBar`. -/
def HasClarkeNewtonApproxAt (H : E → F) (xBar : E) : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ x in 𝓝 xBar,
    ∀ A ∈ VariationalAnalysis.clarkeJacobian H x, ‖H x - H xBar - A (x - xBar)‖ ≤ ε * ‖x - xBar‖

/-- Definitional unfolding of `HasClarkeNewtonApproxAt`. -/
theorem hasClarkeNewtonApproxAt_def (H : E → F) (xBar : E) :
    HasClarkeNewtonApproxAt H xBar =
      (∀ ε > (0 : ℝ), ∀ᶠ x in 𝓝 xBar,
        ∀ A ∈ VariationalAnalysis.clarkeJacobian H x,
          ‖H x - H xBar - A (x - xBar)‖ ≤ ε * ‖x - xBar‖) := by rfl

/-- Logical characterization unfolding `HasClarkeNewtonApproxAt`. -/
@[simp, grind =]
theorem hasClarkeNewtonApproxAt_iff {H : E → F} {xBar : E} :
    HasClarkeNewtonApproxAt H xBar ↔
      ∀ ε > (0 : ℝ), ∀ᶠ x in 𝓝 xBar,
        ∀ A ∈ VariationalAnalysis.clarkeJacobian H x,
          ‖H x - H xBar - A (x - xBar)‖ ≤ ε * ‖x - xBar‖ := by rfl

/-- Origin-shift characterization of `HasClarkeNewtonApproxAt`:
`‖H (xBar + z) - H xBar - A z‖ ≤ ε * ‖z‖` eventually for `z ∈ 𝓝 0` and all
`A ∈ clarkeJacobian H (xBar + z)`. -/
theorem hasClarkeNewtonApproxAt_iff_nhds_zero {H : E → F} {xBar : E} :
    HasClarkeNewtonApproxAt H xBar ↔
      ∀ ε > (0 : ℝ), ∀ᶠ z in 𝓝 (0 : E),
        ∀ A ∈ VariationalAnalysis.clarkeJacobian H (xBar + z),
          ‖H (xBar + z) - H xBar - A z‖ ≤ ε * ‖z‖ := by
  refine forall₂_congr fun ε _ ↦ ⟨fun hx ↦ ?_, fun hz ↦ ?_⟩
  · have hadd : Tendsto (fun z : E ↦ xBar + z) (𝓝 (0 : E)) (𝓝 xBar) := by
      simpa using (tendsto_const_nhds (x := xBar)).add (tendsto_id : Tendsto id (𝓝 (0 : E)) (𝓝 0))
    exact (hadd.eventually hx).mono fun z hz' A hA ↦ by
      simpa [add_sub_cancel_left] using hz' A hA
  · have hsub : Tendsto (fun x : E ↦ x - xBar) (𝓝 xBar) (𝓝 (0 : E)) := by
      simpa using (tendsto_id : Tendsto id (𝓝 xBar) (𝓝 xBar)).sub_const xBar
    exact (hsub.eventually hz).mono fun x hx' A hA ↦ by
      simpa [add_sub_cancel] using hx' A (by simpa [add_sub_cancel] using hA)

/-- **Qi–Sun Directional Differentiability Theorem**: on finite-dimensional real normed spaces, if
`H : E → F` is locally Lipschitz at `xBar` and satisfies `HasSemismoothJacobianLimitAt H xBar`,
then `H` has a right directional derivative `D` at `xBar` (without assuming directional
differentiability on a neighborhood of `xBar`), and for every direction `z : E` the directional
Clarke-Jacobian limit equals `D z`. -/
theorem hasRightDirDerivAt_of_hasSemismoothJacobianLimitAt
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {H : E → F} {xBar : E} (hLip : VariationalAnalysis.LocallyLipschitzAt H xBar)
    (hLim : HasSemismoothJacobianLimitAt H xBar) :
    ∃ D : E → F, Optimization.HasRightDirDerivAt H D xBar ∧
      ∀ z : E, ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ),
        ∀ t : ℝ, 0 < t → t < δ → ∀ h : E, ‖h - z‖ < δ →
          ∀ A ∈ VariationalAnalysis.clarkeJacobian H (xBar + t • h), ‖A h - D z‖ < ε := by
  classical
  choose D hD using hLim
  refine ⟨D, fun z ↦ ?_, hD⟩
  by_cases hz : z = 0
  · subst hz
    have hD0 : D 0 = 0 := by
      by_contra hne
      have hpos : 0 < ‖D 0‖ := norm_pos_iff.mpr hne
      obtain ⟨δ, hδ, hB⟩ := hD 0 (‖D 0‖ / 2) (half_pos hpos)
      obtain ⟨_, r, hr, hlipB⟩ := hLip.exists_ball_lipschitzOnWith
      let t : ℝ := min (δ / 2) (r / 2)
      have ht0 : 0 < t := lt_min (half_pos hδ) (half_pos hr)
      have htδ : t < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
      have hxBarMem : Metric.ball xBar r ∈ 𝓝 (xBar + t • (0 : E)) := by
        rw [smul_zero, add_zero]; exact Metric.ball_mem_nhds xBar hr
      obtain ⟨A, hA⟩ := VariationalAnalysis.nonempty_clarkeJacobian hxBarMem hlipB
      have hlt := hB t ht0 htδ 0 (by simp [hδ]) A hA
      rw [map_zero, zero_sub, norm_neg] at hlt
      linarith
    rw [hD0]
    exact tendsto_const_nhds.congr fun t ↦ by simp
  · obtain ⟨K, r, hr, hlipB⟩ := hLip.exists_ball_lipschitzOnWith
    by_contra hnot
    rw [Metric.tendsto_nhdsWithin_nhds] at hnot
    push Not at hnot
    obtain ⟨ε₀, hε₀, hbad⟩ := hnot
    have hex : ∀ k : ℕ, ∃ t : ℝ, 0 < t ∧ t < min ((r / 2) / ‖z‖) (((k : ℝ) + 1)⁻¹) ∧
        ε₀ ≤ ‖t⁻¹ • (H (xBar + t • z) - H xBar) - D z‖ := fun k ↦ by
      have hδk : 0 < min ((r / 2) / ‖z‖) (((k : ℝ) + 1)⁻¹) :=
        lt_min (div_pos (half_pos hr) (norm_pos_iff.mpr hz)) (by positivity)
      obtain ⟨t, htPos, htDist, htGe⟩ := hbad _ hδk
      have htk : t < min ((r / 2) / ‖z‖) (((k : ℝ) + 1)⁻¹) := by
        simpa [Real.dist_eq, abs_of_pos htPos] using htDist
      exact ⟨t, htPos, htk, by simpa [dist_eq_norm] using htGe⟩
    choose tSeq htPos htLt hGe using hex
    have hinv0 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) := by
      simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have htLim : Tendsto tSeq atTop (𝓝 0) :=
      squeeze_zero (fun k ↦ (htPos k).le) (fun k ↦ (htLt k).le.trans (min_le_right _ _)) hinv0
    let qSeq : ℕ → F := fun k ↦ (tSeq k)⁻¹ • (H (xBar + tSeq k • z) - H xBar)
    have hxtBall : ∀ k, xBar + tSeq k • z ∈ Metric.ball xBar r := fun k ↦ by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (htPos k).le]
      have h1 : tSeq k < (r / 2) / ‖z‖ := (htLt k).trans_le (min_le_left _ _)
      have h2 : tSeq k * ‖z‖ < r / 2 := (lt_div_iff₀ (norm_pos_iff.mpr hz)).mp h1
      linarith
    have hqBound : ∀ k, qSeq k ∈ Metric.closedBall (0 : F) ((K : ℝ) * ‖z‖) := fun k ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      dsimp only [qSeq]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (htPos k).le)]
      have hl := hlipB.dist_le_mul _ (hxtBall k) xBar (Metric.mem_ball_self hr)
      rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (htPos k).le] at hl
      calc (tSeq k)⁻¹ * ‖H (xBar + tSeq k • z) - H xBar‖
          ≤ (tSeq k)⁻¹ * ((K : ℝ) * (tSeq k * ‖z‖)) :=
            mul_le_mul_of_nonneg_left hl (inv_nonneg.mpr (htPos k).le)
        _ = (K : ℝ) * ‖z‖ := by field_simp [(htPos k).ne']
    obtain ⟨w, _, φ, hφ, hqLim⟩ :=
      (isCompact_closedBall (0 : F) ((K : ℝ) * ‖z‖)).tendsto_subseq hqBound
    have hwNe : w ≠ D z := by
      intro hEq
      have hqDz : Tendsto (fun k ↦ qSeq (φ k)) atTop (𝓝 (D z)) := hEq ▸ hqLim
      have h0 : Tendsto (fun k ↦ ‖qSeq (φ k) - D z‖) atTop (𝓝 0) :=
        tendsto_iff_norm_sub_tendsto_zero.mp hqDz
      have hle : ε₀ ≤ 0 :=
        le_of_tendsto_of_tendsto' tendsto_const_nhds h0 fun k ↦ hGe (φ k)
      linarith
    obtain ⟨ξ, α, hlt, hgt⟩ := geometric_hahn_banach_closed_point
      (convex_singleton (D z)) isClosed_singleton (mt mem_singleton_iff.mp hwNe)
    have hξDz : ξ (D z) < α := hlt (D z) (mem_singleton (D z))
    have hstep : ∀ k : ℕ, ∃ s : ℝ, 0 < s ∧ s < tSeq (φ k) ∧
        ∃ A ∈ VariationalAnalysis.clarkeJacobian H (xBar + s • z),
          ξ (qSeq (φ k)) = ξ (A z) := fun k ↦ by
      set tk := tSeq (φ k)
      have htk : 0 < tk := htPos (φ k)
      have hxNe : xBar ≠ xBar + tk • z := fun heq ↦
        hz ((smul_eq_zero.mp (by simpa using sub_eq_zero.mpr heq.symm)).resolve_left htk.ne')
      have hsegLip : ∀ p ∈ segment ℝ xBar (xBar + tk • z),
          VariationalAnalysis.IsLocallyLipschitzAt (ξ ∘ H) p := fun p hp ↦ by
        have hpB : p ∈ Metric.ball xBar r :=
          (convex_ball xBar r).segment_subset (Metric.mem_ball_self hr) (hxtBall (φ k)) hp
        exact VariationalAnalysis.locallyLipschitzAt_iff_isLocallyLipschitzAt.mp <|
          (ξ.lipschitzWith.locallyLipschitzAt (H p)).comp
            (hlipB.locallyLipschitzAt (Metric.isOpen_ball.mem_nhds hpB))
      obtain ⟨p, hpOpen, ζ, hζ, hmv⟩ :=
        VariationalAnalysis.exists_mem_openSegment_clarkeSubdiff_eq hxNe hsegLip
      have hpB : p ∈ Metric.ball xBar r :=
        (convex_ball xBar r).segment_subset (Metric.mem_ball_self hr) (hxtBall (φ k))
          (openSegment_subset_segment ℝ _ _ hpOpen)
      rw [VariationalAnalysis.clarkeSubdiff_comp_eq_of_hasStrictFDerivAt
        (Metric.isOpen_ball.mem_nhds hpB) hlipB (ξ.hasStrictFDerivAt (x := H p))] at hζ
      obtain ⟨A, hA, rfl⟩ := hζ
      rcases hpOpen with ⟨a, b, ha, hb, hab, rfl⟩
      let s : ℝ := b * tk
      have hs0 : 0 < s := mul_pos hb htk
      have hsLt : s < tk := by
        dsimp only [s]; nlinarith
      have hpEq : a • xBar + b • (xBar + tk • z) = xBar + s • z := by
        rw [smul_add, ← add_assoc, ← add_smul, hab, one_smul, smul_smul]
      rw [hpEq] at hA
      refine ⟨s, hs0, hsLt, A, hA, ?_⟩
      change ξ (H (xBar + tk • z)) - ξ (H xBar) = (ξ.comp A) (xBar + tk • z - xBar) at hmv
      rw [add_sub_cancel_left, ContinuousLinearMap.comp_apply, map_smul, map_smul, smul_eq_mul]
        at hmv
      dsimp only [qSeq]
      rw [map_smul, map_sub, smul_eq_mul, hmv, inv_mul_cancel_left₀ htk.ne']
    choose sSeq hsPos hsLt ASeq hAMem hξEq using hstep
    have hsLim : Tendsto sSeq atTop (𝓝 0) :=
      squeeze_zero (fun k ↦ (hsPos k).le) (fun k ↦ (hsLt k).le) (htLim.comp hφ.tendsto_atTop)
    have hAzLim : Tendsto (fun k ↦ ASeq k z) atTop (𝓝 (D z)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨δ, hδ, hB⟩ := hD z ε hε
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hsLim.eventually (Iio_mem_nhds hδ))
      refine ⟨N, fun k hk ↦ ?_⟩
      rw [dist_eq_norm]
      exact hB (sSeq k) (hsPos k) (hN k hk) z (by simp [hδ]) (ASeq k) (hAMem k)
    have hξLim1 : Tendsto (fun k ↦ ξ (qSeq (φ k))) atTop (𝓝 (ξ w)) :=
      (ξ.continuous.tendsto w).comp hqLim
    have hξLim2 : Tendsto (fun k ↦ ξ (qSeq (φ k))) atTop (𝓝 (ξ (D z))) :=
      ((ξ.continuous.tendsto (D z)).comp hAzLim).congr fun k ↦ (hξEq k).symm
    have hξwEq : ξ w = ξ (D z) := tendsto_nhds_unique hξLim1 hξLim2
    linarith

/-- **Pang–Qi / Facchinei–Pang Equivalence**: for a map `H : E → F` between finite-dimensional
real normed spaces that is locally Lipschitz at `xBar`, `HasSemismoothJacobianLimitAt H xBar`
holds if and only if `H` is right directionally differentiable at `xBar` and satisfies
`HasClarkeNewtonApproxAt H xBar`. -/
theorem hasSemismoothJacobianLimitAt_iff_hasClarkeNewtonApproxAt
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {H : E → F} {xBar : E} (hLip : VariationalAnalysis.LocallyLipschitzAt H xBar) :
    HasSemismoothJacobianLimitAt H xBar ↔
      (∃ D, Optimization.HasRightDirDerivAt H D xBar) ∧ HasClarkeNewtonApproxAt H xBar := by
  constructor
  · intro hLim
    obtain ⟨D, hD, hDBound⟩ := hasRightDirDerivAt_of_hasSemismoothJacobianLimitAt hLip hLim
    refine ⟨⟨D, hD⟩, hasClarkeNewtonApproxAt_iff_nhds_zero.mpr fun ε hε ↦ ?_⟩
    obtain ⟨K, U, hU, hLipOn⟩ := hLip
    have hDlip : LipschitzWith K D := hD.lipschitzWith hU hLipOn
    have hShapiro := hD.eventually_norm_sub_le hU hLipOn (half_pos hε)
    suffices hAj : ∀ᶠ z in 𝓝 (0 : E),
        ∀ A ∈ VariationalAnalysis.clarkeJacobian H (xBar + z),
          ‖A z - D z‖ ≤ (ε / 2) * ‖z‖ by
      filter_upwards [hShapiro, hAj] with z hz1 hz2 A hA
      have htri : ‖H (xBar + z) - H xBar - A z‖ ≤
          ‖H (xBar + z) - H xBar - D z‖ + ‖D z - A z‖ := by
        calc ‖H (xBar + z) - H xBar - A z‖
            = ‖(H (xBar + z) - H xBar - D z) + (D z - A z)‖ := by abel_nf
          _ ≤ ‖H (xBar + z) - H xBar - D z‖ + ‖D z - A z‖ := norm_add_le _ _
      rw [norm_sub_rev (D z) (A z)] at htri
      linarith [hz2 A hA]
    by_contra hnot
    have hfail : ∀ k : ℕ, ∃ z ∈ Metric.ball (0 : E) (((k : ℝ) + 1)⁻¹),
        ∃ A ∈ VariationalAnalysis.clarkeJacobian H (xBar + z),
          (ε / 2) * ‖z‖ < ‖A z - D z‖ := fun k ↦ by
      by_contra hall; push Not at hall
      exact hnot (Filter.mem_of_superset (Metric.ball_mem_nhds 0 (by positivity)) hall)
    choose zSeq hzBall ASeq hAMem hGt using hfail
    have hzNe : ∀ k, zSeq k ≠ 0 := fun k h0 ↦ by
      have hk := hGt k; simp [h0, hD.map_zero] at hk
    let tSeq : ℕ → ℝ := fun k ↦ ‖zSeq k‖
    have htPos : ∀ k, 0 < tSeq k := fun k ↦ norm_pos_iff.mpr (hzNe k)
    let uSeq : ℕ → E := fun k ↦ (tSeq k)⁻¹ • zSeq k
    have huSph : ∀ k, uSeq k ∈ Metric.sphere (0 : E) 1 := fun k ↦ by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (htPos k).le), inv_mul_cancel₀ (htPos k).ne']
    obtain ⟨u₀, _, φ, hφ, huLim⟩ := (isCompact_sphere (0 : E) 1).tendsto_subseq huSph
    have hinv0 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) := by
      simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have hzLim : Tendsto zSeq atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr <|
        squeeze_zero (fun _ ↦ norm_nonneg _)
          (fun k ↦ by
            simpa [dist_zero_right] using (Metric.mem_ball.mp (hzBall k)).le) hinv0
    have htLim : Tendsto (fun k ↦ tSeq (φ k)) atTop (𝓝 0) :=
      (by simpa [tSeq] using hzLim.norm : Tendsto tSeq atTop (𝓝 0)).comp hφ.tendsto_atTop
    have hAuLim : Tendsto (fun k ↦ ASeq (φ k) (uSeq (φ k))) atTop (𝓝 (D u₀)) := by
      rw [Metric.tendsto_atTop]
      intro η hη
      obtain ⟨δ, hδ, hB⟩ := hDBound u₀ η hη
      obtain ⟨N, hN⟩ := eventually_atTop.mp
        ((htLim.eventually (Iio_mem_nhds hδ)).and
          (huLim.eventually (Metric.ball_mem_nhds u₀ hδ)))
      refine ⟨N, fun k hk ↦ ?_⟩
      obtain ⟨htk, huk⟩ := hN k hk
      rw [dist_eq_norm]
      have hzDecomp : xBar + tSeq (φ k) • uSeq (φ k) = xBar + zSeq (φ k) := by
        dsimp only [uSeq]
        rw [smul_inv_smul₀ (htPos (φ k)).ne']
      exact hB (tSeq (φ k)) (htPos (φ k)) htk (uSeq (φ k))
        (by simpa [dist_eq_norm] using Metric.mem_ball.mp huk) (ASeq (φ k))
        (hzDecomp.symm ▸ hAMem (φ k))
    have hDuLim : Tendsto (fun k ↦ D (uSeq (φ k))) atTop (𝓝 (D u₀)) :=
      (hDlip.continuous.tendsto u₀).comp huLim
    have hDiffZero :
        Tendsto (fun k ↦ ‖ASeq (φ k) (uSeq (φ k)) - D (uSeq (φ k))‖) atTop (𝓝 0) := by
      simpa using (hAuLim.sub hDuLim).norm
    have hLower : ∀ k, ε / 2 < ‖ASeq (φ k) (uSeq (φ k)) - D (uSeq (φ k))‖ := fun k ↦ by
      have htk : 0 < tSeq (φ k) := htPos (φ k)
      have h1 : ASeq (φ k) (zSeq (φ k)) - D (zSeq (φ k)) =
          tSeq (φ k) • (ASeq (φ k) (uSeq (φ k)) - D (uSeq (φ k))) := by
        have hzEq : zSeq (φ k) = tSeq (φ k) • uSeq (φ k) := by
          dsimp only [uSeq]; rw [smul_inv_smul₀ htk.ne']
        conv_lhs => rw [hzEq, map_smul, hD.map_smul_nonneg htk.le, ← smul_sub]
      have hgt := hGt (φ k)
      rw [h1, norm_smul, Real.norm_of_nonneg htk.le] at hgt
      change (ε / 2) * tSeq (φ k) < tSeq (φ k) * ‖ASeq (φ k) (uSeq (φ k)) - D (uSeq (φ k))‖ at hgt
      nlinarith
    have hle : ε / 2 ≤ 0 :=
      le_of_tendsto_of_tendsto' tendsto_const_nhds hDiffZero fun k ↦ (hLower k).le
    linarith
  · rintro ⟨⟨D, hD⟩, hApprox⟩ z
    obtain ⟨K, U, hU, hLipOn⟩ := hLip
    have hDlip : LipschitzWith K D := hD.lipschitzWith hU hLipOn
    refine ⟨D z, fun ε hε ↦ ?_⟩
    let η : ℝ := ε / (4 * (‖z‖ + 1))
    have hη : 0 < η := div_pos hε (by positivity)
    have hShapiro := hD.eventually_norm_sub_le hU hLipOn hη
    have hCN := (hasClarkeNewtonApproxAt_iff_nhds_zero.mp hApprox) η hη
    obtain ⟨r₀, hr₀, hBall⟩ := Metric.mem_nhds_iff.mp (hShapiro.and hCN)
    let δ : ℝ := min 1 (min (r₀ / (‖z‖ + 2)) (ε / (2 * ((K : ℝ) + 1))))
    have hδ : 0 < δ :=
      lt_min zero_lt_one (lt_min (div_pos hr₀ (by positivity)) (div_pos hε (by positivity)))
    refine ⟨δ, hδ, fun t ht0 htδ h hhz A hA ↦ ?_⟩
    have hδ1 : δ ≤ 1 := min_le_left _ _
    have hhNorm : ‖h‖ < ‖z‖ + 1 := by
      have h1 := norm_le_insert' h z
      linarith
    have hthBall : t • h ∈ Metric.ball (0 : E) r₀ := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht0.le]
      have ht_r : t < r₀ / (‖z‖ + 2) := htδ.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      have hmul : t * (‖z‖ + 2) < r₀ := (lt_div_iff₀ (by positivity)).mp ht_r
      nlinarith
    obtain ⟨hSh, hCl⟩ := hBall hthBall
    have hClA := hCl A hA
    rw [map_smul] at hClA
    rw [hD.map_smul_nonneg ht0.le] at hSh
    have hDiff_t : t * ‖A h - D h‖ ≤ 2 * η * (t * ‖h‖) := by
      have h1 : ‖t • (A h - D h)‖ ≤
          ‖H (xBar + t • h) - H xBar - t • D h‖ + ‖H (xBar + t • h) - H xBar - t • A h‖ := by
        calc ‖t • (A h - D h)‖
            = ‖(H (xBar + t • h) - H xBar - t • D h) -
                (H (xBar + t • h) - H xBar - t • A h)‖ := by
              rw [smul_sub]; abel_nf
          _ ≤ _ := norm_sub_le _ _
      rw [norm_smul, Real.norm_of_nonneg ht0.le] at h1
      rw [norm_smul, Real.norm_of_nonneg ht0.le] at hSh hClA
      linarith
    have hAhDh : ‖A h - D h‖ < ε / 2 := by
      have hle : ‖A h - D h‖ ≤ 2 * η * ‖h‖ :=
        le_of_mul_le_mul_left (by linarith : t * ‖A h - D h‖ ≤ t * (2 * η * ‖h‖)) ht0
      calc ‖A h - D h‖ ≤ 2 * η * ‖h‖ := hle
        _ < 2 * η * (‖z‖ + 1) := mul_lt_mul_of_pos_left hhNorm (by positivity)
        _ = ε / 2 := by
            dsimp only [η]; field_simp; ring
    have hDhDz : ‖D h - D z‖ < ε / 2 := by
      have hl := hDlip.dist_le_mul h z
      rw [dist_eq_norm, dist_eq_norm] at hl
      have hhz_k : ‖h - z‖ < ε / (2 * ((K : ℝ) + 1)) :=
        hhz.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      calc ‖D h - D z‖ ≤ (K : ℝ) * ‖h - z‖ := hl
        _ ≤ ((K : ℝ) + 1) * ‖h - z‖ := by nlinarith [norm_nonneg (h - z)]
        _ < ((K : ℝ) + 1) * (ε / (2 * ((K : ℝ) + 1))) :=
            mul_lt_mul_of_pos_left hhz_k (by positivity)
        _ = ε / 2 := by field_simp
    calc ‖A h - D z‖ = ‖(A h - D h) + (D h - D z)‖ := by abel_nf
      _ ≤ ‖A h - D h‖ + ‖D h - D z‖ := norm_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add hAhDh hDhDz
      _ = ε := add_halves ε

/-- Characterization of `IsSemismoothAt` via `HasClarkeNewtonApproxAt` on finite-dimensional real
normed spaces: for locally Lipschitz mappings that are right directionally differentiable around
`xBar`, semismoothness at `xBar` is equivalent to `HasClarkeNewtonApproxAt H xBar`. -/
theorem isSemismoothAt_iff_hasClarkeNewtonApproxAt
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {H : E → F} {xBar : E} :
    IsSemismoothAt H xBar ↔
      VariationalAnalysis.LocallyLipschitzAt H xBar ∧
        (∀ᶠ x in 𝓝 xBar, ∃ D, Optimization.HasRightDirDerivAt H D x) ∧
        HasClarkeNewtonApproxAt H xBar := by
  rw [isSemismoothAt_iff]
  refine and_congr_right fun hLip ↦ and_congr_right fun hDir ↦ ?_
  rw [hasSemismoothJacobianLimitAt_iff_hasClarkeNewtonApproxAt hLip]
  exact and_iff_right hDir.self_of_nhds

/-- Every semismooth map at `xBar` between finite-dimensional real normed spaces satisfies
`HasClarkeNewtonApproxAt H xBar`. -/
theorem IsSemismoothAt.hasClarkeNewtonApproxAt
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {H : E → F} {xBar : E} (h : IsSemismoothAt H xBar) :
    HasClarkeNewtonApproxAt H xBar :=
  (isSemismoothAt_iff_hasClarkeNewtonApproxAt.mp h).2.2

/-- Bridge between canonical multifunction-relative semismoothness
`Optimization.IsSemismoothWrtAt` wrt `VariationalAnalysis.clarkeJacobian H` and pointwise Qi–Sun
semismoothness (`LocallyLipschitzAt H xBar ∧ HasSemismoothJacobianLimitAt H xBar`) on
finite-dimensional real normed spaces. -/
theorem isSemismoothWrtAt_clarkeJacobian_iff
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {H : E → F} {xBar : E} :
    Optimization.IsSemismoothWrtAt H (VariationalAnalysis.clarkeJacobian H) xBar ↔
      VariationalAnalysis.LocallyLipschitzAt H xBar ∧ HasSemismoothJacobianLimitAt H xBar := by
  constructor
  · rw [Optimization.isSemismoothWrtAt_iff]
    rintro ⟨⟨K, U, hU, hLipOn⟩, _, hDir, hApprox⟩
    have hLip : VariationalAnalysis.LocallyLipschitzAt H xBar :=
      VariationalAnalysis.locallyLipschitzAt_iff.mpr ⟨K, U, hU, hLipOn⟩
    exact ⟨hLip, (hasSemismoothJacobianLimitAt_iff_hasClarkeNewtonApproxAt hLip).mpr
      ⟨hDir, hasClarkeNewtonApproxAt_iff_nhds_zero.mpr hApprox⟩⟩
  · rintro ⟨hLip, hLim⟩
    obtain ⟨K, U, hU, hLipOn⟩ := VariationalAnalysis.locallyLipschitzAt_iff.mp hLip
    obtain ⟨hDir, hApprox⟩ :=
      (hasSemismoothJacobianLimitAt_iff_hasClarkeNewtonApproxAt hLip).mp hLim
    exact Optimization.isSemismoothWrtAt_iff.mpr
      ⟨⟨K, U, hU, hLipOn⟩, Optimization.isCompactUSCAt_clarkeJacobian hU hLipOn, hDir,
        hasClarkeNewtonApproxAt_iff_nhds_zero.mp hApprox⟩

/-- Characterization of neighborhood-differentiable Facchinei–Pang semismoothness `IsSemismoothAt`
in terms of local right directional differentiability around `xBar` and canonical
`Optimization.IsSemismoothWrtAt` wrt `VariationalAnalysis.clarkeJacobian H`. -/
theorem isSemismoothAt_iff_isSemismoothWrtAt_clarkeJacobian
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {H : E → F} {xBar : E} :
    IsSemismoothAt H xBar ↔
      (∀ᶠ x in 𝓝 xBar, ∃ D, Optimization.HasRightDirDerivAt H D x) ∧
        Optimization.IsSemismoothWrtAt H (VariationalAnalysis.clarkeJacobian H) xBar := by
  rw [isSemismoothAt_iff, isSemismoothWrtAt_clarkeJacobian_iff, and_left_comm]

end SemismoothTheory

/-! ### Part 2: Non-Lipschitz Bijection Satisfying the Radial Newton Bound -/

section NonLipBijectionExample

/-- Planar continuous bijection `H(x₀, x₁) = (x₁ √(|x₀| + |x₁|³), x₀)` on
`EuclideanSpace ℝ (Fin 2)` that fails local Lipschitz continuity around `0` yet satisfies an
`o(‖x‖)` radial Newton-approximation bound via its restrictive graphical derivative. -/
noncomputable def nonLipBijectionMap (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x 1 * Real.sqrt (|x 0| + |x 1| ^ 3), x 0]

/-- Definitional unfolding of `nonLipBijectionMap`. -/
theorem nonLipBijectionMap_def (x : EuclideanSpace ℝ (Fin 2)) :
    nonLipBijectionMap x = WithLp.toLp 2 ![x 1 * Real.sqrt (|x 0| + |x 1| ^ 3), x 0] := by rfl

/-- First coordinate of `nonLipBijectionMap`. -/
@[simp, grind =]
theorem nonLipBijectionMap_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    nonLipBijectionMap x 0 = x 1 * Real.sqrt (|x 0| + |x 1| ^ 3) := by rfl

/-- Second coordinate of `nonLipBijectionMap`. -/
@[simp, grind =]
theorem nonLipBijectionMap_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    nonLipBijectionMap x 1 = x 0 := by rfl

/-- `nonLipBijectionMap` fixes the origin. -/
@[simp]
theorem nonLipBijectionMap_zero : nonLipBijectionMap 0 = 0 := by
  ext i; fin_cases i <;> simp [nonLipBijectionMap]

private lemma euclidean2_coord_le_norm (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    |x i| ≤ ‖x‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i

/-- `nonLipBijectionMap` is continuous on `EuclideanSpace ℝ (Fin 2)`. -/
theorem continuous_nonLipBijectionMap : Continuous nonLipBijectionMap := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact (PiLp.continuous_apply 2 _ 1).mul
      (((PiLp.continuous_apply 2 _ 0).abs.add
        ((PiLp.continuous_apply 2 _ 1).abs.pow 3)).sqrt)
  · exact PiLp.continuous_apply 2 _ 0

private lemma strictMono_mul_sqrt_add_abs_cube {c : ℝ} (hc : 0 ≤ c) :
    StrictMono (fun t : ℝ ↦ t * Real.sqrt (c + |t| ^ 3)) := by
  have hpos : ∀ {t : ℝ}, 0 < t → 0 < t * Real.sqrt (c + |t| ^ 3) := fun ht ↦
    mul_pos ht (Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos hc (pow_pos (abs_pos.mpr ht.ne') 3)))
  have hmono_nonneg : ∀ {a b : ℝ}, 0 ≤ a → a < b →
      a * Real.sqrt (c + |a| ^ 3) < b * Real.sqrt (c + |b| ^ 3) := by
    intro a b ha hab
    have hb : 0 < b := ha.trans_lt hab
    rcases ha.eq_or_lt with rfl | ha_pos
    · simpa using hpos hb
    · have hpow : |a| ^ 3 ≤ |b| ^ 3 := by
        rw [abs_of_pos ha_pos, abs_of_pos hb]
        exact pow_le_pow_left₀ ha_pos.le hab.le 3
      have hsq : Real.sqrt (c + |a| ^ 3) ≤ Real.sqrt (c + |b| ^ 3) :=
        Real.sqrt_le_sqrt (by linarith [hpow])
      have hsq_pos : 0 < Real.sqrt (c + |b| ^ 3) :=
        Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos hc (pow_pos (abs_pos.mpr hb.ne') 3))
      calc a * Real.sqrt (c + |a| ^ 3) ≤ a * Real.sqrt (c + |b| ^ 3) :=
            mul_le_mul_of_nonneg_left hsq ha_pos.le
        _ < b * Real.sqrt (c + |b| ^ 3) := mul_lt_mul_of_pos_right hab hsq_pos
  intro a b hab
  rcases lt_trichotomy a 0 with ha_neg | rfl | ha_pos
  · rcases lt_trichotomy b 0 with hb_neg | rfl | hb_pos
    · have h1 := hmono_nonneg (neg_nonneg.mpr hb_neg.le) (neg_lt_neg hab)
      simpa [abs_neg] using neg_lt_neg h1
    · have h1 := hpos (neg_pos.mpr ha_neg)
      simpa [abs_neg] using neg_neg_of_pos h1
    · exact (by simpa [abs_neg] using neg_neg_of_pos (hpos (neg_pos.mpr ha_neg)) :
        a * Real.sqrt (c + |a| ^ 3) < 0).trans (hpos hb_pos)
  · simpa using hpos hab
  · exact hmono_nonneg ha_pos.le hab

/-- `nonLipBijectionMap` is globally injective on `EuclideanSpace ℝ (Fin 2)`. -/
theorem injective_nonLipBijectionMap : Function.Injective nonLipBijectionMap := by
  intro x y hxy
  have hx0 : x 0 = y 0 := by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hxy
  have hx1_eq : x 1 * Real.sqrt (|x 0| + |x 1| ^ 3) = y 1 * Real.sqrt (|x 0| + |y 1| ^ 3) := by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hxy
    simpa [hx0] using h0
  have hx1 : x 1 = y 1 :=
    (strictMono_mul_sqrt_add_abs_cube (abs_nonneg (x 0))).injective hx1_eq
  ext i; fin_cases i
  · exact hx0
  · exact hx1

/-- `nonLipBijectionMap` is globally bijective on `EuclideanSpace ℝ (Fin 2)`. -/
theorem bijective_nonLipBijectionMap : Function.Bijective nonLipBijectionMap := by
  refine ⟨injective_nonLipBijectionMap, fun y ↦ ?_⟩
  let c : ℝ := |y 1|
  have hc : 0 ≤ c := abs_nonneg _
  let φ : ℝ → ℝ := fun t ↦ t * Real.sqrt (c + |t| ^ 3)
  have hφ_cont : Continuous φ :=
    continuous_id.mul ((continuous_const.add (continuous_abs.pow 3)).sqrt)
  let M : ℝ := |y 0| + 1
  have hM_pos : 1 ≤ M := by dsimp only [M]; linarith [abs_nonneg (y 0)]
  have hM_sqrt : 1 ≤ Real.sqrt (c + |M| ^ 3) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    have hM3 : 1 ≤ |M| ^ 3 := by
      rw [abs_of_nonneg (by positivity)]
      exact one_le_pow₀ hM_pos
    linarith
  have h_upper : y 0 ≤ φ M := by
    dsimp only [φ]
    calc y 0 ≤ |y 0| := le_abs_self _
      _ ≤ M := by dsimp only [M]; linarith
      _ = M * 1 := (mul_one M).symm
      _ ≤ M * Real.sqrt (c + |M| ^ 3) := mul_le_mul_of_nonneg_left hM_sqrt (by positivity)
  have h_lower : φ (-M) ≤ y 0 := by
    have hodd : φ (-M) = -φ M := by simp [φ, abs_neg]
    rw [hodd]
    have hneg : -M ≤ y 0 := by
      have h1 : -|y 0| ≤ y 0 := neg_abs_le _
      dsimp only [M]; linarith
    have hM_le : M ≤ φ M := by
      dsimp only [φ]
      calc M = M * 1 := (mul_one M).symm
        _ ≤ M * Real.sqrt (c + |M| ^ 3) := mul_le_mul_of_nonneg_left hM_sqrt (by positivity)
    linarith
  have hmem : y 0 ∈ Set.Icc (φ (-M)) (φ M) := ⟨h_lower, h_upper⟩
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc (by linarith : -M ≤ M) hφ_cont.continuousOn hmem
  refine ⟨WithLp.toLp 2 ![y 1, t], ?_⟩
  ext i; fin_cases i
  · simpa [nonLipBijectionMap, φ, c] using ht
  · simp [nonLipBijectionMap]

/-- `nonLipBijectionMap` is not locally Lipschitz around `0`: comparing `(t^3, t)` and `(0, t)` as
`t ↓ 0` yields difference-quotient ratio `(√2 - 1) / √t → +∞`. -/
theorem not_locallyLipschitzAt_nonLipBijectionMap_zero :
    ¬ VariationalAnalysis.LocallyLipschitzAt nonLipBijectionMap 0 := by
  intro hLip
  obtain ⟨K, r, hr, hLipB⟩ := hLip.exists_ball_lipschitzOnWith
  have hsqrt2 : (1 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt zero_le_one]; norm_num
  have hpos_num : 0 < Real.sqrt 2 - 1 := sub_pos.mpr hsqrt2
  let δ : ℝ := min 1 (min (r / 3) (((Real.sqrt 2 - 1) / ((K : ℝ) + 1)) ^ 2))
  have hδ : 0 < δ :=
    lt_min zero_lt_one (lt_min (by positivity) (sq_pos_of_pos (div_pos hpos_num (by positivity))))
  let t : ℝ := δ / 2
  have ht : 0 < t := half_pos hδ
  have ht_lt_δ : t < δ := half_lt_self hδ
  have ht_le_1 : t ≤ 1 := ht_lt_δ.le.trans (min_le_left _ _)
  have ht_lt_r3 : t < r / 3 := ht_lt_δ.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![t ^ 3, t]
  let q : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, t]
  have hp_ball : p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r := by
    rw [Metric.mem_ball, dist_zero_right, EuclideanSpace.norm_eq]
    rw [Fin.sum_univ_two]
    simp only [p, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs]
    have ht3 : t ^ 3 ≤ t := pow_le_of_le_one ht.le ht_le_1 (by norm_num)
    have hsq : |t ^ 3| ^ 2 + |t| ^ 2 ≤ (2 * t) ^ 2 := by
      rw [sq_abs, sq_abs]; nlinarith [ht3, pow_nonneg ht.le 3]
    calc Real.sqrt (|t ^ 3| ^ 2 + |t| ^ 2) ≤ Real.sqrt ((2 * t) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = 2 * t := Real.sqrt_sq (by positivity)
      _ < r := by linarith
  have hq_ball : q ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r := by
    rw [Metric.mem_ball, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [q, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs,
      abs_zero, sq_abs, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
    rw [Real.sqrt_sq ht.le]
    linarith
  have hpq_norm : ‖p - q‖ = t ^ 3 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [p, q, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      sub_zero, sub_self, Real.norm_eq_abs, abs_zero, sq_abs, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero]
    exact Real.sqrt_sq (by positivity)
  have hHpq_ge : (Real.sqrt 2 - 1) * (t ^ 2 * Real.sqrt t) ≤
      ‖nonLipBijectionMap p - nonLipBijectionMap q‖ := by
    have hcoord := euclidean2_coord_le_norm (nonLipBijectionMap p - nonLipBijectionMap q) 0
    have hval : (nonLipBijectionMap p - nonLipBijectionMap q) 0 =
        (Real.sqrt 2 - 1) * (t ^ 2 * Real.sqrt t) := by
      simp only [PiLp.sub_apply, nonLipBijectionMap_apply_zero, p, q,
        Matrix.cons_val_zero, Matrix.cons_val_one, abs_of_pos ht, abs_of_pos (pow_pos ht 3),
        abs_zero, zero_add]
      have h2t3 : t ^ 3 + t ^ 3 = 2 * (t ^ 2 * t) := by ring
      have ht3_eq : t ^ 3 = t ^ 2 * t := by ring
      rw [h2t3, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
        Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht.le]
      conv_lhs => rhs; rw [ht3_eq, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht.le]
      ring
    rw [hval, abs_of_pos (mul_pos hpos_num (by positivity))] at hcoord
    exact hcoord
  have hlip_ineq := hLipB.dist_le_mul p hp_ball q hq_ball
  rw [dist_eq_norm, dist_eq_norm, hpq_norm] at hlip_ineq
  have hcomb : (Real.sqrt 2 - 1) * (t ^ 2 * Real.sqrt t) ≤ (K : ℝ) * t ^ 3 :=
    hHpq_ge.trans hlip_ineq
  have hsqrtt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have ht3_split : t ^ 3 = (t ^ 2 * Real.sqrt t) * Real.sqrt t := by
    calc t ^ 3 = t ^ 2 * (Real.sqrt t * Real.sqrt t) := by rw [Real.mul_self_sqrt ht.le]; ring
      _ = (t ^ 2 * Real.sqrt t) * Real.sqrt t := by ring
  have hcomb' :
      (t ^ 2 * Real.sqrt t) * (Real.sqrt 2 - 1) ≤
        (t ^ 2 * Real.sqrt t) * ((K : ℝ) * Real.sqrt t) := by
    calc (t ^ 2 * Real.sqrt t) * (Real.sqrt 2 - 1)
        = (Real.sqrt 2 - 1) * (t ^ 2 * Real.sqrt t) := by ring
      _ ≤ (K : ℝ) * t ^ 3 := hcomb
      _ = (t ^ 2 * Real.sqrt t) * ((K : ℝ) * Real.sqrt t) := by rw [ht3_split]; ring
  have hdiv : Real.sqrt 2 - 1 ≤ (K : ℝ) * Real.sqrt t :=
    le_of_mul_le_mul_left hcomb' (by positivity : 0 < t ^ 2 * Real.sqrt t)
  have ht_lt_sq : t < ((Real.sqrt 2 - 1) / ((K : ℝ) + 1)) ^ 2 :=
    ht_lt_δ.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hsqrtt_lt : Real.sqrt t < (Real.sqrt 2 - 1) / ((K : ℝ) + 1) := by
    calc Real.sqrt t < Real.sqrt (((Real.sqrt 2 - 1) / ((K : ℝ) + 1)) ^ 2) :=
          Real.sqrt_lt_sqrt ht.le ht_lt_sq
      _ = (Real.sqrt 2 - 1) / ((K : ℝ) + 1) := Real.sqrt_sq (by positivity)
  have hstrict : (K : ℝ) * Real.sqrt t < Real.sqrt 2 - 1 := by
    calc (K : ℝ) * Real.sqrt t ≤ ((K : ℝ) + 1) * Real.sqrt t := by nlinarith
      _ < ((K : ℝ) + 1) * ((Real.sqrt 2 - 1) / ((K : ℝ) + 1)) :=
          mul_lt_mul_of_pos_left hsqrtt_lt (by positivity)
      _ = Real.sqrt 2 - 1 := mul_div_cancel₀ _ (by positivity)
  linarith

/-- Explicit radial directional derivative vector of `nonLipBijectionMap` at `x` in the Newton
direction `0 - x = -x`. -/
noncomputable def nonLipBijectionRadialDeriv (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  if x = 0 then 0
  else
    let S := Real.sqrt (|x 0| + |x 1| ^ 3)
    WithLp.toLp 2 ![-(x 1 * S + x 1 * (|x 0| + 3 * |x 1| ^ 3) / (2 * S)), -x 0]

/-- Definitional unfolding of `nonLipBijectionRadialDeriv`. -/
theorem nonLipBijectionRadialDeriv_def (x : EuclideanSpace ℝ (Fin 2)) :
    nonLipBijectionRadialDeriv x =
      if x = 0 then 0
      else
        let S := Real.sqrt (|x 0| + |x 1| ^ 3)
        WithLp.toLp 2 ![-(x 1 * S + x 1 * (|x 0| + 3 * |x 1| ^ 3) / (2 * S)), -x 0] := by rfl

/-- `nonLipBijectionRadialDeriv` vanishes at the origin. -/
@[simp, grind =]
theorem nonLipBijectionRadialDeriv_zero : nonLipBijectionRadialDeriv 0 = 0 := by
  simp [nonLipBijectionRadialDeriv]

private lemma hasRightDeriv_nonLipBijection_ray (x : EuclideanSpace ℝ (Fin 2)) :
    Tendsto (fun t : ℝ ↦ t⁻¹ • (nonLipBijectionMap (x + t • (0 - x)) - nonLipBijectionMap x))
      (𝓝[>] (0 : ℝ)) (𝓝 (nonLipBijectionRadialDeriv x)) := by
  by_cases hx : x = 0
  · subst hx
    simp
  · have hsum_pos : 0 < |x 0| + |x 1| ^ 3 := by
      by_contra hle
      have h0 : |x 0| = 0 := by nlinarith [abs_nonneg (x 0), pow_nonneg (abs_nonneg (x 1)) 3]
      have h1 : |x 1| ^ 3 = 0 := by nlinarith [abs_nonneg (x 0), pow_nonneg (abs_nonneg (x 1)) 3]
      have hx0 : x 0 = 0 := abs_eq_zero.mp h0
      have hx1 : x 1 = 0 := abs_eq_zero.mp ((pow_eq_zero_iff (by norm_num)).mp h1)
      apply hx
      ext i; fin_cases i
      · exact hx0
      · exact hx1
    set S : ℝ := Real.sqrt (|x 0| + |x 1| ^ 3)
    have hS_pos : 0 < S := Real.sqrt_pos.mpr hsum_pos
    let g : ℝ → ℝ := fun t ↦ (1 - t) * x 1 * Real.sqrt ((1 - t) * |x 0| + (1 - t) ^ 3 * |x 1| ^ 3)
    have hd_inner : HasDerivAt (fun t : ℝ ↦ (1 - t) * |x 0| + (1 - t) ^ 3 * |x 1| ^ 3)
        (-(|x 0| + 3 * |x 1| ^ 3)) 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) 0 :=
        ((hasDerivAt_id (0 : ℝ)).const_sub (1 : ℝ)).congr_deriv (by ring)
      have h2 : HasDerivAt (fun t : ℝ ↦ (1 - t) * |x 0|) (-1 * |x 0|) 0 := h1.mul_const |x 0|
      have h3 : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ 3) (-3) 0 :=
        (h1.pow 3).congr_deriv (by ring)
      have h4 : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ 3 * |x 1| ^ 3) (-3 * |x 1| ^ 3) 0 :=
        h3.mul_const (|x 1| ^ 3)
      exact (h2.add h4).congr_deriv (by ring)
    have hd_sqrt : HasDerivAt
        (fun t : ℝ ↦ Real.sqrt ((1 - t) * |x 0| + (1 - t) ^ 3 * |x 1| ^ 3))
        (-(|x 0| + 3 * |x 1| ^ 3) / (2 * S)) 0 := by
      have hpos0 : (1 - (0 : ℝ)) * |x 0| + (1 - (0 : ℝ)) ^ 3 * |x 1| ^ 3 ≠ 0 := by
        simpa using hsum_pos.ne'
      have hc := (Real.hasDerivAt_sqrt hpos0).comp (0 : ℝ) hd_inner
      refine hc.congr_deriv ?_
      simp [S]; ring
    have hd_lin : HasDerivAt (fun t : ℝ ↦ (1 - t) * x 1) (-x 1) 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) 0 :=
        ((hasDerivAt_id (0 : ℝ)).const_sub (1 : ℝ)).congr_deriv (by ring)
      exact (h1.mul_const (x 1)).congr_deriv (by ring)
    have hd_g : HasDerivAt g (-(x 1 * S + x 1 * (|x 0| + 3 * |x 1| ^ 3) / (2 * S))) 0 := by
      have hm := hd_lin.mul hd_sqrt
      refine hm.congr_deriv ?_
      have hg0 : Real.sqrt ((1 - (0 : ℝ)) * |x 0| + (1 - (0 : ℝ)) ^ 3 * |x 1| ^ 3) = S := by
        simp [S]
      rw [hg0]
      simp only [sub_zero, one_mul]
      ring
    have hslope_g : Tendsto (fun t : ℝ ↦ t⁻¹ * (g t - g 0)) (𝓝[>] (0 : ℝ))
        (𝓝 (-(x 1 * S + x 1 * (|x 0| + 3 * |x 1| ^ 3) / (2 * S)))) := by
      have hs := (hasDerivAt_iff_tendsto_slope.mp hd_g).mono_left
        (nhdsWithin_mono 0 (s := Set.Ioi 0) (t := {0}ᶜ) fun _ ht ↦ ne_of_gt ht)
      exact hs.congr fun t ↦ by simp [slope_def_field, div_eq_inv_mul]
    have hg0_eq : g 0 = nonLipBijectionMap x 0 := by
      simp [g]
    have hray_eq : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
        nonLipBijectionMap (x + t • (0 - x)) 0 = g t ∧
        nonLipBijectionMap (x + t • (0 - x)) 1 = (1 - t) * x 0 := by
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)] with t (_ : 0 < t) (ht1 : t < 1)
      have h1mt : 0 < 1 - t := sub_pos.mpr ht1
      have hpt : ∀ i : Fin 2, (x + t • (0 - x)) i = (1 - t) * x i := fun i ↦ by
        simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply, smul_eq_mul]
        ring
      refine ⟨?_, ?_⟩
      · rw [nonLipBijectionMap_apply_zero, hpt 0, hpt 1, abs_mul, abs_mul,
          abs_of_pos h1mt, mul_pow]
      · rw [nonLipBijectionMap_apply_one, hpt 0]
    have hderiv_def : nonLipBijectionRadialDeriv x =
        WithLp.toLp 2 ![-(x 1 * S + x 1 * (|x 0| + 3 * |x 1| ^ 3) / (2 * S)), -x 0] := by
      simp [nonLipBijectionRadialDeriv, hx, S]
    rw [hderiv_def]
    have hpi : Tendsto (fun t : ℝ ↦ ![t⁻¹ * (g t - g 0), -x 0]) (𝓝[>] (0 : ℝ))
        (𝓝 ![-(x 1 * S + x 1 * (|x 0| + 3 * |x 1| ^ 3) / (2 * S)), -x 0]) := by
      refine tendsto_pi_nhds.mpr fun i ↦ ?_
      fin_cases i
      · simpa [Matrix.cons_val_zero] using hslope_g
      · simp [Matrix.cons_val_one]
    refine (((PiLp.continuous_toLp 2 _).tendsto _).comp hpi).congr' ?_
    filter_upwards [self_mem_nhdsWithin, hray_eq] with t (ht0 : 0 < t) ⟨hr0, hr1⟩
    ext i; fin_cases i
    · change t⁻¹ * (g t - g 0) =
        t⁻¹ * (nonLipBijectionMap (x + t • (0 - x)) 0 - nonLipBijectionMap x 0)
      rw [hr0, hg0_eq]
    · change -x 0 = t⁻¹ * (nonLipBijectionMap (x + t • (0 - x)) 1 - nonLipBijectionMap x 1)
      rw [hr1, nonLipBijectionMap_apply_one]
      have hsub : (1 - t) * x 0 - x 0 = t * (-x 0) := by ring
      rw [hsub, inv_mul_cancel_left₀ ht0.ne']

/-- For every `x : EuclideanSpace ℝ (Fin 2)`, the restrictive graphical derivative of
`nonLipBijectionMap` at `(x, nonLipBijectionMap x)` in the radial Newton direction `0 - x` is the
singleton `{nonLipBijectionRadialDeriv x}`. -/
theorem restrGraphicalDeriv_nonLipBijectionMap_neg_eq_singleton (x : EuclideanSpace ℝ (Fin 2)) :
    restrGraphicalDeriv (fun u ↦ {nonLipBijectionMap u}) x (nonLipBijectionMap x) (0 - x) =
      {nonLipBijectionRadialDeriv x} := by
  ext w
  rw [mem_restrGraphicalDeriv_iff_secant, mem_singleton_iff]
  have hlim := hasRightDeriv_nonLipBijection_ray x
  constructor
  · rintro ⟨tSeq, ySeq, htPos, htLim, hyMem, hSec⟩
    have htGT : Tendsto tSeq atTop (𝓝[>] (0 : ℝ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within tSeq htLim (.of_forall htPos)
    have hLimRay : Tendsto (fun k ↦ (tSeq k)⁻¹ • (ySeq k - nonLipBijectionMap x)) atTop
        (𝓝 (nonLipBijectionRadialDeriv x)) :=
      (hlim.comp htGT).congr fun k ↦ by
        dsimp only [Function.comp_apply]
        rw [mem_singleton_iff.mp (hyMem k)]
    exact tendsto_nhds_unique hSec hLimRay
  · rintro rfl
    have htPos : ∀ k : ℕ, (0 : ℝ) < 1 / ((k : ℝ) + 1) := fun _ ↦ by positivity
    have htGT : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝[>] (0 : ℝ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        tendsto_one_div_add_atTop_nhds_zero_nat (.of_forall htPos)
    exact ⟨fun k ↦ 1 / ((k : ℝ) + 1),
      fun k ↦ nonLipBijectionMap (x + (1 / ((k : ℝ) + 1)) • (0 - x)),
      htPos, tendsto_one_div_add_atTop_nhds_zero_nat, fun _ ↦ rfl, hlim.comp htGT⟩

/-- Quantitative radial Newton-approximation bound for `nonLipBijectionMap` valid at every
`x : EuclideanSpace ℝ (Fin 2)` without sign case splits:
`‖nonLipBijectionMap x - nonLipBijectionMap 0 + v‖ ≤ (3 / 2) * ‖x‖ * √(‖x‖ + ‖x‖³)`. -/
theorem norm_nonLipBijectionMap_newton_approx_le (x : EuclideanSpace ℝ (Fin 2))
    {v : EuclideanSpace ℝ (Fin 2)}
    (hv : v ∈ restrGraphicalDeriv (fun u ↦ {nonLipBijectionMap u}) x (nonLipBijectionMap x)
      (0 - x)) :
    ‖nonLipBijectionMap x - nonLipBijectionMap 0 + v‖ ≤
      (3 / 2 : ℝ) * ‖x‖ * Real.sqrt (‖x‖ + ‖x‖ ^ 3) := by
  rw [restrGraphicalDeriv_nonLipBijectionMap_neg_eq_singleton, mem_singleton_iff] at hv
  subst hv
  rw [nonLipBijectionMap_zero, sub_zero]
  by_cases hx : x = 0
  · subst hx; simp
  · have hsum_pos : 0 < |x 0| + |x 1| ^ 3 := by
      by_contra hle
      have h0 : |x 0| = 0 := by nlinarith [abs_nonneg (x 0), pow_nonneg (abs_nonneg (x 1)) 3]
      have h1 : |x 1| ^ 3 = 0 := by nlinarith [abs_nonneg (x 0), pow_nonneg (abs_nonneg (x 1)) 3]
      apply hx
      ext i; fin_cases i
      · exact abs_eq_zero.mp h0
      · exact abs_eq_zero.mp ((pow_eq_zero_iff (by norm_num)).mp h1)
    set S : ℝ := Real.sqrt (|x 0| + |x 1| ^ 3)
    have hS_pos : 0 < S := Real.sqrt_pos.mpr hsum_pos
    have hvec : nonLipBijectionMap x + nonLipBijectionRadialDeriv x =
        WithLp.toLp 2 ![-x 1 * (|x 0| + 3 * |x 1| ^ 3) / (2 * S), 0] := by
      ext i; fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, PiLp.add_apply, nonLipBijectionMap_apply_zero,
          nonLipBijectionRadialDeriv, hx, ↓reduceIte, Matrix.cons_val_zero]
        change x 1 * S + -(x 1 * S + x 1 * (|x 0| + 3 * |x 1| ^ 3) / (2 * S)) =
          -x 1 * (|x 0| + 3 * |x 1| ^ 3) / (2 * S)
        ring
      · simp [nonLipBijectionRadialDeriv, hx]
    rw [hvec, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs,
      abs_zero, sq_abs, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
      Real.sqrt_sq_eq_abs]
    have habs_eq : |-x 1 * (|x 0| + 3 * |x 1| ^ 3) / (2 * S)| =
        |x 1| * ((|x 0| + 3 * |x 1| ^ 3) / (2 * S)) := by
      rw [abs_div, abs_mul, abs_neg,
        abs_of_pos (by linarith [hsum_pos, pow_nonneg (abs_nonneg (x 1)) 3] :
          0 < |x 0| + 3 * |x 1| ^ 3),
        abs_of_pos (by positivity : 0 < 2 * S), mul_div_assoc]
    rw [habs_eq]
    have hnum_le : |x 0| + 3 * |x 1| ^ 3 ≤ 3 * (|x 0| + |x 1| ^ 3) := by
      linarith [abs_nonneg (x 0)]
    have hdiv_le : (|x 0| + 3 * |x 1| ^ 3) / (2 * S) ≤ (3 / 2 : ℝ) * S := by
      rw [div_le_iff₀ (by positivity : 0 < 2 * S)]
      have hS2 : S * S = |x 0| + |x 1| ^ 3 := Real.mul_self_sqrt hsum_pos.le
      nlinarith
    have hx1_le : |x 1| ≤ ‖x‖ := euclidean2_coord_le_norm x 1
    have hx0_le : |x 0| ≤ ‖x‖ := euclidean2_coord_le_norm x 0
    have hS_le : S ≤ Real.sqrt (‖x‖ + ‖x‖ ^ 3) := by
      refine Real.sqrt_le_sqrt (add_le_add hx0_le ?_)
      exact pow_le_pow_left₀ (abs_nonneg _) hx1_le 3
    calc |x 1| * ((|x 0| + 3 * |x 1| ^ 3) / (2 * S))
        ≤ ‖x‖ * ((3 / 2 : ℝ) * S) :=
          mul_le_mul hx1_le hdiv_le (by positivity) (norm_nonneg x)
      _ = (3 / 2 : ℝ) * ‖x‖ * S := by ring
      _ ≤ (3 / 2 : ℝ) * ‖x‖ * Real.sqrt (‖x‖ + ‖x‖ ^ 3) :=
          mul_le_mul_of_nonneg_left hS_le (by positivity)

/-- `o(‖x‖)` Newton-approximation property of `nonLipBijectionMap` at `0` in terms of its
restrictive graphical derivative. -/
theorem eventually_norm_nonLipBijectionMap_newton_approx_le :
    ∀ ε > (0 : ℝ), ∀ᶠ x in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)),
      ∀ v ∈ restrGraphicalDeriv (fun u ↦ {nonLipBijectionMap u}) x (nonLipBijectionMap x) (0 - x),
        ‖nonLipBijectionMap x - nonLipBijectionMap 0 + v‖ ≤ ε * ‖x‖ := by
  intro ε hε
  have hcont : Continuous (fun r : ℝ ↦ (3 / 2 : ℝ) * Real.sqrt (r + r ^ 3)) :=
    continuous_const.mul ((continuous_id.add (continuous_id.pow 3)).sqrt)
  have hlim : Tendsto (fun x : EuclideanSpace ℝ (Fin 2) ↦
      (3 / 2 : ℝ) * Real.sqrt (‖x‖ + ‖x‖ ^ 3)) (𝓝 0) (𝓝 0) := by
    have hnorm0 : Tendsto (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖) (𝓝 0) (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mp tendsto_id
    have h0 : (3 / 2 : ℝ) * Real.sqrt ((0 : ℝ) + (0 : ℝ) ^ 3) = 0 := by simp
    exact h0 ▸ ((hcont.tendsto 0).comp hnorm0)
  filter_upwards [hlim.eventually (Iio_mem_nhds hε)] with x hx v hv
  calc ‖nonLipBijectionMap x - nonLipBijectionMap 0 + v‖
      ≤ (3 / 2 : ℝ) * ‖x‖ * Real.sqrt (‖x‖ + ‖x‖ ^ 3) :=
        norm_nonLipBijectionMap_newton_approx_le x hv
    _ = ((3 / 2 : ℝ) * Real.sqrt (‖x‖ + ‖x‖ ^ 3)) * ‖x‖ := by ring
    _ ≤ ε * ‖x‖ := mul_le_mul_of_nonneg_right hx.le (norm_nonneg x)

end NonLipBijectionExample

end Papers.arxiv_1009_0410
