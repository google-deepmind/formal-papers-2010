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

public import Papers.arxiv_1009_0410.DyadicPiecewiseExample
public import Papers.arxiv_1009_0410.GeneralizedNewton
public import Papers.arxiv_1009_0410.GraphicalDerivatives
public import Papers.arxiv_1009_0410.SemismoothExamples
public import Papers.arxiv_1009_0410.ThibaultRegularity

/-!
# Sufficient Conditions for `(H1)` and `(H2)`, Semismoothness Equivalence, and Examples

This module completes the formalization of Section 4 of Hoheisel, Kanzow, Mordukhovich, and Phan
(`arXiv:1009.0410v1`, lines 1002–1468) under standard Lean axioms:

1. **Sufficient conditions for `(H1)` via metric regularity and Thibault derivatives**:
   - `satisfiesH1_of_isMetricallyRegularAt` and `satisfiesH1_of_ker_coderivative_eq_zero`:
     metric regularity (equivalently trivial limiting coderivative kernel), directional
     boundedness, and local injectivity around `xBar` imply `(H1)` with zero remainder;
   - `satisfiesH1_of_zero_notMem_thibaultDeriv`, `satisfiesH1_of_hasMaximalRankClarkeJacobian`,
     and `satisfiesH1_of_forall_clarkeJacobian_det_ne_zero`: local Lipschitz continuity together
     with trivial Thibault kernel (or maximal-rank / nonsingular Clarke generalized Jacobian)
     implies `(H1)`.
2. **Semismoothness implies `(H2)` and Bouligand/Clarke Taylor-approximation equivalence**:
   - `satisfiesH2_of_hasClarkeNewtonApproxAt`, `satisfiesH2_of_isSemismoothAt`, and
     `satisfiesH2_of_isSemismoothWrtAt_clarkeJacobian`: semismoothness and the Pang–Qi
     Clarke–Newton Taylor-approximation property imply `(H2)` on finite-dimensional real normed
     spaces;
   - `HasBouligandNewtonApproxAt`, `hasBouligandNewtonApproxAt_of_satisfiesH2`,
     `hasClarkeNewtonApproxAt_iff_hasBouligandNewtonApproxAt`,
     `satisfiesH2_iff_hasClarkeNewtonApproxAt_of_locallyLipschitzAt`, and
     `satisfiesH2_iff_hasBouligandNewtonApproxAt_of_locallyLipschitzAt`: for locally Lipschitz
     maps between finite-dimensional real normed spaces, `(H2)` is equivalent to both the Clarke
     and Bouligand uniform Taylor-approximation conditions even without directional
     differentiability.
3. **Full `(H1)`/`(H2)` and local superlinear convergence bridges for Examples 4.10 and 4.11**:
   - `satisfiesH2_nonLipBijectionMap_zero` and `example_4_10_nonLipBijectionMap` for the planar
     non-Lipschitz bijection `nonLipBijectionMap`;
   - `satisfiesH1_dyadicOscPiecewiseFun_zero`, `satisfiesH2_dyadicOscPiecewiseFun_zero`,
     `dyadicOscPiecewiseFun_local_superlinear_convergence`,
     `not_isSemismoothAt_dyadicOscPiecewiseFun_zero`, and `example_4_11_dyadicOscPiecewiseFun`
     for the non-semismooth dyadic piecewise-linear oscillatory map `dyadicOscPiecewiseFun`.

## Main declarations (in `Papers.arxiv_1009_0410`)

- `satisfiesH1_of_isMetricallyRegularAt`, `satisfiesH1_of_ker_coderivative_eq_zero`,
  `satisfiesH1_of_zero_notMem_thibaultDeriv`, `satisfiesH1_of_hasMaximalRankClarkeJacobian`,
  `satisfiesH1_of_forall_clarkeJacobian_det_ne_zero`.
- `satisfiesH2_of_hasClarkeNewtonApproxAt`, `satisfiesH2_of_isSemismoothAt`,
  `satisfiesH2_of_isSemismoothWrtAt_clarkeJacobian`.
- `HasBouligandNewtonApproxAt`, `hasBouligandNewtonApproxAt_def`,
  `hasBouligandNewtonApproxAt_iff`, `hasBouligandNewtonApproxAt_of_hasClarkeNewtonApproxAt`,
  `hasBouligandNewtonApproxAt_of_satisfiesH2`,
  `hasClarkeNewtonApproxAt_iff_hasBouligandNewtonApproxAt`,
  `satisfiesH2_iff_hasClarkeNewtonApproxAt_of_locallyLipschitzAt`,
  `satisfiesH2_iff_hasBouligandNewtonApproxAt_of_locallyLipschitzAt`.
- `satisfiesH2_nonLipBijectionMap_zero`, `example_4_10_nonLipBijectionMap`,
  `satisfiesH1_dyadicOscPiecewiseFun_zero`, `satisfiesH2_dyadicOscPiecewiseFun_zero`,
  `dyadicOscPiecewiseFun_local_superlinear_convergence`,
  `not_isSemismoothAt_dyadicOscPiecewiseFun_zero`, `example_4_11_dyadicOscPiecewiseFun`.

## Source correspondence

Anchored to `hkmp10.tex` (Section 4, lines 1002–1468):
- `Proposition 4.4`: `satisfiesH1_of_isMetricallyRegularAt`,
  `satisfiesH1_of_ker_coderivative_eq_zero`.
- `Corollary 4.5`: `satisfiesH1_of_zero_notMem_thibaultDeriv`,
  `satisfiesH1_of_hasMaximalRankClarkeJacobian`,
  `satisfiesH1_of_forall_clarkeJacobian_det_ne_zero`.
- `Proposition 4.8`: `satisfiesH2_of_hasClarkeNewtonApproxAt`,
  `satisfiesH2_of_isSemismoothAt`, `satisfiesH2_of_isSemismoothWrtAt_clarkeJacobian`.
- `Proposition 4.9` (equation (4.14)): `HasBouligandNewtonApproxAt`,
  `hasBouligandNewtonApproxAt_of_satisfiesH2`,
  `hasClarkeNewtonApproxAt_iff_hasBouligandNewtonApproxAt`,
  `satisfiesH2_iff_hasClarkeNewtonApproxAt_of_locallyLipschitzAt`,
  `satisfiesH2_iff_hasBouligandNewtonApproxAt_of_locallyLipschitzAt`.
- `Example 4.10`: `satisfiesH2_nonLipBijectionMap_zero`,
  `example_4_10_nonLipBijectionMap`.
- `Example 4.11`: `satisfiesH1_dyadicOscPiecewiseFun_zero`,
  `satisfiesH2_dyadicOscPiecewiseFun_zero`, `dyadicOscPiecewiseFun_local_superlinear_convergence`,
  `not_isSemismoothAt_dyadicOscPiecewiseFun_zero`, `example_4_11_dyadicOscPiecewiseFun`.
-/

public section

open Filter Set Asymptotics
open scoped Topology Pointwise NNReal

namespace Papers.arxiv_1009_0410

/-! ### Part 1: Assumption `(H1)` from Metric Regularity and Thibault Regularity -/

section SufficientH1

/-- **Proposition 4.4 (assumption `(H1)` from metric regularity)**: if `H : E → E` on a proper
real normed space `E` is continuous at `xBar`, metrically regular around `xBar`, directionally
bounded around `xBar`, and locally injective around `xBar`, then `SatisfiesH1 H xBar` holds (with
constant `μ⁻¹` and zero remainder). -/
theorem satisfiesH1_of_isMetricallyRegularAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {H : E → E} {xBar : E} (hCont : ContinuousAt H xBar)
    (hReg : VariationalAnalysis.IsMetricallyRegularAt H xBar)
    (hDirBd : IsDirectionallyBoundedAround H xBar) (hInj : ∃ U ∈ 𝓝 xBar, Set.InjOn H U) :
    SatisfiesH1 H xBar := by
  obtain ⟨μ, hμPos, U_mr, hU_mr, V_mr, hV_mr, hMR⟩ := hReg
  obtain ⟨U_inj, hU_inj, hInjOn⟩ := hInj
  obtain ⟨δ, hδPos, hδBall⟩ := Metric.mem_nhds_iff.mp hV_mr
  let U_db : Set E := {x | ∀ z : E, ∃ M : ℝ,
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖t⁻¹ • (H (x + t • z) - H x)‖ ≤ M}
  have hU_db : U_db ∈ 𝓝 xBar := isDirectionallyBoundedAround_iff.mp hDirBd
  let W : Set E := interior (U_mr ∩ U_inj)
  have hW_open : IsOpen W := isOpen_interior
  have hW_nhds : W ∈ 𝓝 xBar := interior_mem_nhds.mpr (inter_mem hU_mr hU_inj)
  have hPre : H ⁻¹' Metric.ball (H xBar) δ ∈ 𝓝 xBar :=
    hCont.preimage_mem_nhds (Metric.ball_mem_nhds (H xBar) hδPos)
  let U : Set E := W ∩ (H ⁻¹' Metric.ball (H xBar) δ) ∩ U_db
  rw [satisfiesH1_iff]
  refine ⟨μ⁻¹, inv_pos.mpr hμPos, U, inter_mem (inter_mem hW_nhds hPre) hU_db,
    Set.univ, Filter.univ_mem, fun _ ↦ (0 : ℝ), Asymptotics.isLittleO_zero _ _, ?_⟩
  rintro x ⟨⟨hxW, hxBall⟩, hxDB⟩ z - d hd
  rw [newtonDirSet_eq_inv_secant, mem_ofPred_eq] at hd
  obtain ⟨tSeq, hSeq, uSeq, htPos, htLim, hhLim, huEq, hdLim⟩ := hd
  obtain ⟨M, hM⟩ := hxDB z
  have htGT : Tendsto tSeq atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within tSeq htLim
      (Eventually.of_forall htPos)
  let qSeq : ℕ → E := fun k ↦ (tSeq k)⁻¹ • (H (x + tSeq k • z) - H x)
  have hqBd : ∀ᶠ k in atTop, ‖qSeq k‖ ≤ max M 0 :=
    (htGT.eventually hM).mono fun k hk ↦ hk.trans (le_max_left M 0)
  have hxzLim : Tendsto (fun k ↦ x + tSeq k • z) atTop (𝓝 x) := by
    simpa using tendsto_const_nhds.add (htLim.smul_const z)
  have hTargetLim : Tendsto (fun k ↦ H x + tSeq k • hSeq k) atTop (𝓝 (H x)) := by
    simpa using tendsto_const_nhds.add (htLim.smul hhLim)
  have huDiffLim : Tendsto (fun k ↦ uSeq k - x) atTop (𝓝 0) := by
    have hmul : Tendsto (fun k ↦ tSeq k • ((tSeq k)⁻¹ • (uSeq k - x))) atTop (𝓝 ((0 : ℝ) • d)) :=
      htLim.smul hdLim
    rw [zero_smul] at hmul
    exact hmul.congr fun k ↦ by
      rw [smul_smul, mul_inv_cancel₀ (htPos k).ne', one_smul]
  have huLim : Tendsto uSeq atTop (𝓝 x) := by
    simpa using huDiffLim.add_const x
  obtain ⟨rW, hrW, hrWSub⟩ := Metric.mem_nhds_iff.mp (hW_open.mem_nhds hxW)
  have hStepEv : ∀ᶠ k in atTop,
      ‖(tSeq k)⁻¹ • (uSeq k - x) - z‖ ≤ μ * ‖qSeq k - hSeq k‖ := by
    have hBallOpen : IsOpen (Metric.ball (H xBar) δ) := Metric.isOpen_ball
    let B : ℝ := μ * (max M 0 + (‖H x‖ + 1))
    have hBNonneg : 0 ≤ B := by positivity
    have hDistDiff : Tendsto (fun k ↦ tSeq k * B) atTop (𝓝 0) := by
      simpa [zero_mul] using htLim.mul_const B
    have hEv := (hxzLim.eventually (Metric.ball_mem_nhds x (half_pos hrW))).and
      ((hTargetLim.eventually (hBallOpen.mem_nhds hxBall)).and
        ((huLim.eventually (hW_open.mem_nhds hxW)).and
          ((hqBd.and (hhLim.eventually (Metric.ball_mem_nhds (-H x) zero_lt_one))).and
            (hDistDiff.eventually (Iio_mem_nhds (half_pos hrW))))))
    refine hEv.mono fun k ⟨hxzHalf, hTB, huW, ⟨hqLe, hhBall⟩, htBLt⟩ ↦ ?_
    have hxzW : x + tSeq k • z ∈ W :=
      hrWSub (Metric.mem_ball.mpr ((Metric.mem_ball.mp hxzHalf).trans (half_lt_self hrW)))
    obtain ⟨u', hu'Eq, hu'Bound⟩ :=
      hMR (x + tSeq k • z) (interior_subset hxzW).1 (H x + tSeq k • hSeq k) (hδBall hTB)
    have hhNorm : ‖hSeq k‖ ≤ ‖H x‖ + 1 := by
      have h1 : ‖hSeq k - (-H x)‖ < 1 := by
        simpa [Metric.mem_ball, dist_eq_norm] using hhBall
      have h2 := norm_le_insert' (hSeq k) (-H x)
      rw [norm_neg] at h2
      linarith
    have hRhsEq : ‖(H x + tSeq k • hSeq k) - H (x + tSeq k • z)‖ =
        tSeq k * ‖qSeq k - hSeq k‖ := by
      have hvec : (H x + tSeq k • hSeq k) - H (x + tSeq k • z) =
          -(tSeq k • (qSeq k - hSeq k)) := by
        dsimp only [qSeq]
        rw [smul_sub, smul_smul, mul_inv_cancel₀ (htPos k).ne', one_smul]
        abel
      rw [hvec, norm_neg, norm_smul, Real.norm_of_nonneg (htPos k).le]
    have hu'Close : ‖u' - (x + tSeq k • z)‖ ≤ tSeq k * B := by
      calc ‖u' - (x + tSeq k • z)‖
          ≤ μ * ‖(H x + tSeq k • hSeq k) - H (x + tSeq k • z)‖ := hu'Bound
        _ = μ * (tSeq k * ‖qSeq k - hSeq k‖) := by rw [hRhsEq]
        _ ≤ μ * (tSeq k * (‖qSeq k‖ + ‖hSeq k‖)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (htPos k).le) hμPos.le
        _ ≤ μ * (tSeq k * (max M 0 + (‖H x‖ + 1))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (add_le_add hqLe hhNorm) (htPos k).le) hμPos.le
        _ = tSeq k * B := by dsimp only [B]; ring
    have hu'W : u' ∈ W := by
      apply hrWSub
      rw [Metric.mem_ball, dist_eq_norm]
      have hxzDist : ‖x + tSeq k • z - x‖ < rW / 2 := by
        simpa [Metric.mem_ball, dist_eq_norm] using hxzHalf
      have htri : ‖u' - x‖ ≤ ‖u' - (x + tSeq k • z)‖ + ‖x + tSeq k • z - x‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      linarith
    have huEq' : u' = uSeq k :=
      hInjOn (interior_subset hu'W).2 (interior_subset huW).2 (hu'Eq.trans (huEq k).symm)
    rw [huEq', hRhsEq] at hu'Bound
    have hSecVec : (tSeq k)⁻¹ • (uSeq k - x) - z =
        (tSeq k)⁻¹ • (uSeq k - (x + tSeq k • z)) := by
      rw [smul_sub, smul_sub, smul_add, smul_smul, inv_mul_cancel₀ (htPos k).ne', one_smul]
      abel
    rw [hSecVec, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (htPos k).le)]
    calc (tSeq k)⁻¹ * ‖uSeq k - (x + tSeq k • z)‖
        ≤ (tSeq k)⁻¹ * (μ * (tSeq k * ‖qSeq k - hSeq k‖)) :=
          mul_le_mul_of_nonneg_left hu'Bound (inv_nonneg.mpr (htPos k).le)
      _ = μ * ‖qSeq k - hSeq k‖ := by field_simp [(htPos k).ne']
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hqBd.and hStepEv)
  let t' : ℕ → ℝ := fun j ↦ tSeq (j + N₀)
  let h' : ℕ → E := fun j ↦ hSeq (j + N₀)
  let u' : ℕ → E := fun j ↦ uSeq (j + N₀)
  let q' : ℕ → E := fun j ↦ qSeq (j + N₀)
  have hqBall : ∀ j : ℕ, q' j ∈ Metric.closedBall (0 : E) (max M 0) := fun j ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hN₀ (j + N₀) (Nat.le_add_left N₀ j)).1
  obtain ⟨w, -, φ, hφ, hwLim⟩ := (isCompact_closedBall (0 : E) (max M 0)).isSeqCompact hqBall
  refine ⟨w, mem_restrGraphicalDeriv_iff_secant.mpr
    ⟨t' ∘ φ, fun j ↦ H (x + t' (φ j) • z), fun j ↦ htPos (φ j + N₀),
      (htLim.comp (tendsto_add_atTop_nat N₀)).comp hφ.tendsto_atTop, fun _ ↦ rfl, hwLim⟩, ?_⟩
  have hLhsLim : Tendsto (fun j ↦ ‖(t' (φ j))⁻¹ • (u' (φ j) - x) - z‖) atTop (𝓝 ‖d - z‖) :=
    (((hdLim.comp (tendsto_add_atTop_nat N₀)).comp hφ.tendsto_atTop).sub_const z).norm
  have hRhsLim : Tendsto (fun j ↦ μ * ‖q' (φ j) - h' (φ j)‖) atTop (𝓝 (μ * ‖w + H x‖)) := by
    have hDiff : Tendsto (fun j ↦ q' (φ j) - h' (φ j)) atTop (𝓝 (w - (-H x))) :=
      hwLim.sub ((hhLim.comp (tendsto_add_atTop_nat N₀)).comp hφ.tendsto_atTop)
    rw [sub_neg_eq_add] at hDiff
    exact hDiff.norm.const_mul μ
  have hLe : ‖d - z‖ ≤ μ * ‖w + H x‖ :=
    le_of_tendsto_of_tendsto' hLhsLim hRhsLim fun j ↦
      (hN₀ (φ j + N₀) (Nat.le_add_left N₀ (φ j))).2
  rw [add_zero, inv_mul_le_iff₀ hμPos]
  exact hLe

/-- **Proposition 4.4 (coderivative kernel formulation)**: on a finite-dimensional real inner
product space `E`, if `H : E → E` is continuous, directionally bounded around `xBar`, locally
injective around `xBar`, and satisfies `ker D*H(xBar) = {0}`, then `SatisfiesH1 H xBar` holds. -/
theorem satisfiesH1_of_ker_coderivative_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {H : E → E} (hCont : Continuous H) {xBar : E}
    (hDirBd : IsDirectionallyBoundedAround H xBar) (hInj : ∃ U ∈ 𝓝 xBar, Set.InjOn H U)
    (hKer : ∀ z : E,
      (0 : E) ∈ VariationalAnalysis.innerLimitingCoderivative (fun x ↦ {H x}) xBar (H xBar) z →
        z = 0) :
    SatisfiesH1 H xBar :=
  satisfiesH1_of_isMetricallyRegularAt hCont.continuousAt
    ((isMetricallyRegularAt_iff_ker_coderivative_eq_zero hCont xBar).mpr hKer) hDirBd hInj

/-- **Corollary 4.5 (sufficient condition for `(H1)` via Thibault's derivative)**: if `H : E → E`
on a finite-dimensional real normed space `E` is locally Lipschitz at `xBar` and
`0 ∉ thibaultDeriv H xBar z` for every nonzero `z`, then `SatisfiesH1 H xBar` holds. -/
theorem satisfiesH1_of_zero_notMem_thibaultDeriv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : E → E} {xBar : E}
    (hLip : VariationalAnalysis.LocallyLipschitzAt H xBar)
    (hthib : ∀ z : E, z ≠ 0 → (0 : E) ∉ thibaultDeriv H xBar z) :
    SatisfiesH1 H xBar :=
  satisfiesH1_of_isMetricallyRegularAt hLip.continuousAt
    (isMetricallyRegularAt_of_zero_notMem_thibaultDeriv hLip hthib)
    (isDirectionallyBoundedAround_of_locallyLipschitzAt hLip)
    (exists_nhds_injOn_of_zero_notMem_thibaultDeriv hLip hthib)

/-- **Corollary 4.5 (maximal-rank Clarke Jacobian criterion)**: if `H : E → E` on a
finite-dimensional real normed space `E` is locally Lipschitz at `xBar` and has maximal-rank
Clarke generalized Jacobian at `xBar`, then `SatisfiesH1 H xBar` holds. -/
theorem satisfiesH1_of_hasMaximalRankClarkeJacobian {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : E → E} {xBar : E}
    (hLip : VariationalAnalysis.LocallyLipschitzAt H xBar)
    (hmax : VariationalAnalysis.HasMaximalRankClarkeJacobian H xBar) :
    SatisfiesH1 H xBar :=
  satisfiesH1_of_zero_notMem_thibaultDeriv hLip
    fun _ hz ↦ zero_notMem_thibaultDeriv_of_hasMaximalRankClarkeJacobian hLip hmax hz

/-- **Corollary 4.5 (determinant nonsingularity criterion)**: if `H : E → E` on a
finite-dimensional real normed space `E` is locally Lipschitz at `xBar` and `A.det ≠ 0` for every
`A ∈ clarkeJacobian H xBar`, then `SatisfiesH1 H xBar` holds. -/
theorem satisfiesH1_of_forall_clarkeJacobian_det_ne_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : E → E} {xBar : E}
    (hLip : VariationalAnalysis.LocallyLipschitzAt H xBar)
    (hdet : ∀ A ∈ VariationalAnalysis.clarkeJacobian H xBar, A.det ≠ 0) :
    SatisfiesH1 H xBar :=
  satisfiesH1_of_hasMaximalRankClarkeJacobian hLip
    (VariationalAnalysis.hasMaximalRankClarkeJacobian_iff_forall_det_ne_zero.mpr hdet)

end SufficientH1

/-! ### Part 2: Semismoothness Implies `(H2)` and Bouligand/Clarke Equivalences -/

section SufficientAndEquivH2

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Bouligand–Newton Taylor-approximation property at `xBar` (equation (4.14)):
`‖H x - H xBar - A (x - xBar)‖ = o(‖x - xBar‖)` uniformly over `A ∈ bouligandJacobian H x` as
`x → xBar`. -/
def HasBouligandNewtonApproxAt (H : E → F) (xBar : E) : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ x in 𝓝 xBar,
    ∀ A ∈ VariationalAnalysis.bouligandJacobian H x,
      ‖H x - H xBar - A (x - xBar)‖ ≤ ε * ‖x - xBar‖

/-- Definitional unfolding of `HasBouligandNewtonApproxAt`. -/
theorem hasBouligandNewtonApproxAt_def (H : E → F) (xBar : E) :
    HasBouligandNewtonApproxAt H xBar =
      (∀ ε > (0 : ℝ), ∀ᶠ x in 𝓝 xBar,
        ∀ A ∈ VariationalAnalysis.bouligandJacobian H x,
          ‖H x - H xBar - A (x - xBar)‖ ≤ ε * ‖x - xBar‖) := by rfl

/-- Logical characterization unfolding `HasBouligandNewtonApproxAt`. -/
@[simp, grind =]
theorem hasBouligandNewtonApproxAt_iff {H : E → F} {xBar : E} :
    HasBouligandNewtonApproxAt H xBar ↔
      ∀ ε > (0 : ℝ), ∀ᶠ x in 𝓝 xBar,
        ∀ A ∈ VariationalAnalysis.bouligandJacobian H x,
          ‖H x - H xBar - A (x - xBar)‖ ≤ ε * ‖x - xBar‖ := by rfl

/-- The Clarke–Newton Taylor-approximation condition implies the Bouligand–Newton
Taylor-approximation condition (`bouligandJacobian H x ⊆ clarkeJacobian H x`). -/
theorem hasBouligandNewtonApproxAt_of_hasClarkeNewtonApproxAt {H : E → F} {xBar : E}
    (hC : HasClarkeNewtonApproxAt H xBar) :
    HasBouligandNewtonApproxAt H xBar := by
  rw [hasBouligandNewtonApproxAt_iff]
  intro ε hε
  exact ((hasClarkeNewtonApproxAt_iff.mp hC) ε hε).mono fun x hx A hA ↦
    hx A (VariationalAnalysis.bouligandJacobian_subset_clarkeJacobian H x hA)

/-- Equivalence between `HasClarkeNewtonApproxAt` and `HasBouligandNewtonApproxAt` via convexity
of the uniform Taylor residual bound on
`clarkeJacobian H x = convexHull ℝ (bouligandJacobian H x)`. -/
theorem hasClarkeNewtonApproxAt_iff_hasBouligandNewtonApproxAt {H : E → F} {xBar : E} :
    HasClarkeNewtonApproxAt H xBar ↔ HasBouligandNewtonApproxAt H xBar := by
  refine ⟨hasBouligandNewtonApproxAt_of_hasClarkeNewtonApproxAt, fun hB ↦ ?_⟩
  rw [hasClarkeNewtonApproxAt_iff]
  intro ε hε
  refine ((hasBouligandNewtonApproxAt_iff.mp hB) ε hε).mono fun x hxA ↦ ?_
  let S : Set (E →L[ℝ] F) :=
    {A : E →L[ℝ] F | ‖H x - H xBar - A (x - xBar)‖ ≤ ε * ‖x - xBar‖}
  have hConv : Convex ℝ S := by
    intro A₁ hA₁ A₂ hA₂ a b ha hb hab
    dsimp only [S, mem_ofPred_eq] at hA₁ hA₂
    change ‖H x - H xBar - (a • A₁ + b • A₂) (x - xBar)‖ ≤ ε * ‖x - xBar‖
    have hsplit : H x - H xBar - (a • A₁ + b • A₂) (x - xBar) =
        a • (H x - H xBar - A₁ (x - xBar)) + b • (H x - H xBar - A₂ (x - xBar)) := by
      have h1 : (a + b) • (H x - H xBar) = H x - H xBar := by rw [hab, one_smul]
      conv_lhs => rw [← h1, add_smul]
      simp only [add_apply, smul_apply, smul_sub]
      abel
    rw [hsplit]
    calc ‖a • (H x - H xBar - A₁ (x - xBar)) + b • (H x - H xBar - A₂ (x - xBar))‖
        ≤ ‖a • (H x - H xBar - A₁ (x - xBar))‖ + ‖b • (H x - H xBar - A₂ (x - xBar))‖ :=
          norm_add_le _ _
      _ = a * ‖H x - H xBar - A₁ (x - xBar)‖ + b * ‖H x - H xBar - A₂ (x - xBar)‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ ≤ a * (ε * ‖x - xBar‖) + b * (ε * ‖x - xBar‖) := by gcongr
      _ = (a + b) * (ε * ‖x - xBar‖) := by ring
      _ = ε * ‖x - xBar‖ := by rw [hab, one_mul]
  exact convexHull_min (fun A hA ↦ hxA A hA) hConv

/-- **Proposition 4.8 (Clarke Taylor approximation implies `(H2)`)**: on finite-dimensional real
normed spaces, if `H : E → F` is locally Lipschitz at `xBar` and satisfies
`HasClarkeNewtonApproxAt H xBar`, then `SatisfiesH2 H xBar` holds. -/
theorem satisfiesH2_of_hasClarkeNewtonApproxAt
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {H : E → F} {xBar : E} (hLip : VariationalAnalysis.LocallyLipschitzAt H xBar)
    (hApprox : HasClarkeNewtonApproxAt H xBar) :
    SatisfiesH2 H xBar := by
  obtain ⟨K, U, hU, hLipOn⟩ := hLip
  rw [satisfiesH2_iff]
  intro ε hε
  filter_upwards [interior_mem_nhds.mpr hU,
    (hasClarkeNewtonApproxAt_iff.mp hApprox) ε hε] with x hxInt hxApprox v hv
  have hLipX : VariationalAnalysis.LocallyLipschitzAt H x :=
    ⟨K, U, Filter.mem_of_superset (isOpen_interior.mem_nhds hxInt) interior_subset, hLipOn⟩
  have hvGraph :
      v ∈ VariationalAnalysis.graphicalDeriv (fun u ↦ {H u}) x (H x) (xBar - x) :=
    restrGraphicalDeriv_subset_graphicalDeriv _ _ _ _ hv
  obtain ⟨A, hA, hAv⟩ :=
    graphicalDeriv_singleton_subset_clarkeJacobian_apply hLipX (xBar - x) hvGraph
  dsimp only at hAv
  have hEq : H x - H xBar + v = H x - H xBar - A (x - xBar) := by
    have hNeg : A (xBar - x) = -A (x - xBar) := by rw [← neg_sub, map_neg]
    rw [← hAv, hNeg, ← sub_eq_add_neg]
  rw [hEq]
  exact hxApprox A hA

/-- **Proposition 4.8 (semismoothness implies `(H2)`)**: if `H : E → F` between finite-dimensional
real normed spaces is semismooth at `xBar`, then `SatisfiesH2 H xBar` holds. -/
theorem satisfiesH2_of_isSemismoothAt
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {H : E → F} {xBar : E} (h : IsSemismoothAt H xBar) :
    SatisfiesH2 H xBar :=
  satisfiesH2_of_hasClarkeNewtonApproxAt (isSemismoothAt_iff.mp h).1 h.hasClarkeNewtonApproxAt

/-- **Proposition 4.8 (canonical Clarke-Jacobian semismoothness implies `(H2)`)**: if `H : E → F`
between finite-dimensional real normed spaces satisfies
`Optimization.IsSemismoothWrtAt H (VariationalAnalysis.clarkeJacobian H) xBar`, then
`SatisfiesH2 H xBar` holds. -/
theorem satisfiesH2_of_isSemismoothWrtAt_clarkeJacobian
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {H : E → F} {xBar : E}
    (h : Optimization.IsSemismoothWrtAt H (VariationalAnalysis.clarkeJacobian H) xBar) :
    SatisfiesH2 H xBar := by
  obtain ⟨hLip, hLim⟩ := isSemismoothWrtAt_clarkeJacobian_iff.mp h
  exact satisfiesH2_of_hasClarkeNewtonApproxAt hLip
    ((hasSemismoothJacobianLimitAt_iff_hasClarkeNewtonApproxAt hLip).mp hLim).2

/-- **Proposition 4.9 (`(H2)` implies Bouligand–Newton Taylor approximation (4.14))**:
for a locally Lipschitz map `H : E → F` around `xBar`, `SatisfiesH2 H xBar` implies
`HasBouligandNewtonApproxAt H xBar`. -/
theorem hasBouligandNewtonApproxAt_of_satisfiesH2 {H : E → F} {xBar : E}
    (hLip : VariationalAnalysis.LocallyLipschitzAt H xBar) (hH2 : SatisfiesH2 H xBar) :
    HasBouligandNewtonApproxAt H xBar := by
  obtain ⟨K, U_lip, hU_lip, hLipOn⟩ := hLip
  rw [hasBouligandNewtonApproxAt_iff]
  intro ε hε
  let W : Set E := interior U_lip
  have hW_open : IsOpen W := isOpen_interior
  let U_H2 : Set E :=
    {y | ∀ v ∈ restrGraphicalDeriv (fun z ↦ {H z}) y (H y) (xBar - y),
      ‖H y - H xBar + v‖ ≤ (ε / 2) * ‖y - xBar‖}
  have hU_H2 : U_H2 ∈ 𝓝 xBar := (satisfiesH2_iff.mp hH2) (ε / 2) (half_pos hε)
  filter_upwards [interior_mem_nhds.mpr hU_lip, interior_mem_nhds.mpr hU_H2] with
    x hxW hxH2 A hA
  obtain ⟨u, huLim, huDiff, hfLim⟩ := VariationalAnalysis.mem_bouligandJacobian_iff.mp hA
  have hContX : ContinuousAt H x :=
    hLipOn.continuousOn.continuousAt
      (Filter.mem_of_superset (hW_open.mem_nhds hxW) interior_subset)
  have hHuLim : Tendsto (fun k ↦ H (u k)) atTop (𝓝 (H x)) := hContX.tendsto.comp huLim
  have hSubLim : Tendsto (fun k ↦ u k - xBar) atTop (𝓝 (x - xBar)) := huLim.sub_const xBar
  have hApplyLim :
      Tendsto (fun k ↦ fderiv ℝ H (u k) (u k - xBar)) atTop (𝓝 (A (x - xBar))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    obtain ⟨B, hB⟩ := hfLim.norm.isBoundedUnder_le
    have hBound : ∀ᶠ k in atTop,
        ‖fderiv ℝ H (u k) (u k - xBar) - A (x - xBar)‖ ≤
          B * ‖u k - x‖ + ‖fderiv ℝ H (u k) - A‖ * ‖x - xBar‖ := by
      filter_upwards [hB] with k hkB
      have hkB' : ‖fderiv ℝ H (u k)‖ ≤ B := hkB
      have hdecomp : fderiv ℝ H (u k) (u k - xBar) - A (x - xBar) =
          fderiv ℝ H (u k) (u k - x) + (fderiv ℝ H (u k) - A) (x - xBar) := by
        have h1 : u k - xBar = (u k - x) + (x - xBar) := by abel
        rw [h1, map_add, sub_apply]
        abel
      rw [hdecomp]
      calc ‖fderiv ℝ H (u k) (u k - x) + (fderiv ℝ H (u k) - A) (x - xBar)‖
          ≤ ‖fderiv ℝ H (u k) (u k - x)‖ + ‖(fderiv ℝ H (u k) - A) (x - xBar)‖ :=
            norm_add_le _ _
        _ ≤ ‖fderiv ℝ H (u k)‖ * ‖u k - x‖ + ‖fderiv ℝ H (u k) - A‖ * ‖x - xBar‖ :=
            add_le_add (ContinuousLinearMap.le_opNorm _ _) (ContinuousLinearMap.le_opNorm _ _)
        _ ≤ B * ‖u k - x‖ + ‖fderiv ℝ H (u k) - A‖ * ‖x - xBar‖ := by gcongr
    have hRhsLim :
        Tendsto (fun k ↦ B * ‖u k - x‖ + ‖fderiv ℝ H (u k) - A‖ * ‖x - xBar‖) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k ↦ B * ‖u k - x‖) atTop (𝓝 0) := by
        simpa [mul_zero] using (tendsto_iff_norm_sub_tendsto_zero.mp huLim).const_mul B
      have h2 : Tendsto (fun k ↦ ‖fderiv ℝ H (u k) - A‖ * ‖x - xBar‖) atTop (𝓝 0) := by
        simpa [zero_mul] using
          (tendsto_iff_norm_sub_tendsto_zero.mp hfLim).mul_const ‖x - xBar‖
      simpa using h1.add h2
    exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hBound hRhsLim
  have hLhsLim :
      Tendsto (fun k ↦ ‖H (u k) - H xBar - fderiv ℝ H (u k) (u k - xBar)‖) atTop
        (𝓝 ‖H x - H xBar - A (x - xBar)‖) :=
    ((hHuLim.sub_const (H xBar)).sub hApplyLim).norm
  have hEpsLim :
      Tendsto (fun k ↦ (ε / 2) * ‖u k - xBar‖) atTop (𝓝 ((ε / 2) * ‖x - xBar‖)) :=
    hSubLim.norm.const_mul (ε / 2)
  have hEv : ∀ᶠ k in atTop,
      ‖H (u k) - H xBar - fderiv ℝ H (u k) (u k - xBar)‖ ≤ (ε / 2) * ‖u k - xBar‖ := by
    filter_upwards [huLim.eventually (isOpen_interior.mem_nhds hxH2)] with k hukH2
    have hvMem :
        fderiv ℝ H (u k) (xBar - u k) ∈
          restrGraphicalDeriv (fun z ↦ {H z}) (u k) (H (u k)) (xBar - u k) := by
      rw [restrGraphicalDeriv_singleton_eq_of_hasFDerivAt (huDiff k).hasFDerivAt (xBar - u k),
        mem_singleton_iff]
    have hNeg : fderiv ℝ H (u k) (xBar - u k) = -fderiv ℝ H (u k) (u k - xBar) := by
      rw [← neg_sub, map_neg]
    have hBound := (interior_subset hukH2) (fderiv ℝ H (u k) (xBar - u k)) hvMem
    rwa [hNeg, ← sub_eq_add_neg] at hBound
  have hLimLe : ‖H x - H xBar - A (x - xBar)‖ ≤ (ε / 2) * ‖x - xBar‖ :=
    le_of_tendsto_of_tendsto hLhsLim hEpsLim hEv
  calc ‖H x - H xBar - A (x - xBar)‖
      ≤ (ε / 2) * ‖x - xBar‖ := hLimLe
    _ ≤ ε * ‖x - xBar‖ := by nlinarith [norm_nonneg (x - xBar)]

/-- **Proposition 4.9 (equivalence of `(H2)` and equation (4.14))**: for a locally Lipschitz map
`H : E → F` between finite-dimensional real normed spaces, `SatisfiesH2 H xBar` is equivalent to
the Bouligand–Newton Taylor-approximation property `HasBouligandNewtonApproxAt H xBar`. -/
theorem satisfiesH2_iff_hasBouligandNewtonApproxAt_of_locallyLipschitzAt
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {H : E → F} {xBar : E} (hLip : VariationalAnalysis.LocallyLipschitzAt H xBar) :
    SatisfiesH2 H xBar ↔ HasBouligandNewtonApproxAt H xBar :=
  ⟨hasBouligandNewtonApproxAt_of_satisfiesH2 hLip, fun hB ↦
    satisfiesH2_of_hasClarkeNewtonApproxAt hLip
      (hasClarkeNewtonApproxAt_iff_hasBouligandNewtonApproxAt.mpr hB)⟩

/-- **Proposition 4.9 (equivalence of `(H2)` and equation (4.13))**: for a locally
Lipschitz map `H : E → F` between finite-dimensional real normed spaces, `SatisfiesH2 H xBar` is
equivalent to the Clarke–Newton Taylor-approximation property `HasClarkeNewtonApproxAt H xBar`.
-/
theorem satisfiesH2_iff_hasClarkeNewtonApproxAt_of_locallyLipschitzAt
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {H : E → F} {xBar : E} (hLip : VariationalAnalysis.LocallyLipschitzAt H xBar) :
    SatisfiesH2 H xBar ↔ HasClarkeNewtonApproxAt H xBar :=
  (satisfiesH2_iff_hasBouligandNewtonApproxAt_of_locallyLipschitzAt hLip).trans
    hasClarkeNewtonApproxAt_iff_hasBouligandNewtonApproxAt.symm

end SufficientAndEquivH2

/-! ### Part 3: Example 4.10 — Non-Lipschitz Bijection Satisfying `(H2)` -/

section Example4_10

/-- **Example 4.10**: `nonLipBijectionMap` satisfies `(H2)` at `0` despite failing local
Lipschitz continuity around `0`. -/
theorem satisfiesH2_nonLipBijectionMap_zero : SatisfiesH2 nonLipBijectionMap 0 := by
  rw [satisfiesH2_iff]
  intro ε hε
  simpa [sub_zero] using eventually_norm_nonLipBijectionMap_newton_approx_le ε hε

/-- **Example 4.10**: `nonLipBijectionMap` is a continuous global bijection
on `EuclideanSpace ℝ (Fin 2)` fixing `0` that is not locally Lipschitz around `0` yet satisfies
`(H2)` at `0`. -/
theorem example_4_10_nonLipBijectionMap :
    Continuous nonLipBijectionMap ∧
      Function.Bijective nonLipBijectionMap ∧
      nonLipBijectionMap 0 = 0 ∧
      ¬ VariationalAnalysis.LocallyLipschitzAt nonLipBijectionMap 0 ∧
      SatisfiesH2 nonLipBijectionMap 0 :=
  ⟨continuous_nonLipBijectionMap, bijective_nonLipBijectionMap, nonLipBijectionMap_zero,
    not_locallyLipschitzAt_nonLipBijectionMap_zero, satisfiesH2_nonLipBijectionMap_zero⟩

end Example4_10

/-! ### Part 4: Example 4.11 — Non-Semismooth Bi-Lipschitz Map Satisfying `(H1)` and `(H2)` -/

section Example4_11

/-- **Example 4.11**: `dyadicOscPiecewiseFun` satisfies `(H1)` at `0` (via Proposition 4.4 and
the coderivative metric-regularity criterion). -/
theorem satisfiesH1_dyadicOscPiecewiseFun_zero : SatisfiesH1 dyadicOscPiecewiseFun 0 := by
  refine satisfiesH1_of_ker_coderivative_eq_zero continuous_dyadicOscPiecewiseFun
    isDirectionallyBoundedAround_dyadicOscPiecewiseFun_zero
    ⟨Set.univ, Filter.univ_mem, strictMono_dyadicOscPiecewiseFun.injective.injOn⟩
    fun z hz ↦ ?_
  rw [dyadicOscPiecewiseFun_zero] at hz
  exact ker_coderivative_dyadicOscPiecewiseFun_zero hz

/-- **Example 4.11**: `dyadicOscPiecewiseFun` satisfies `(H2)` at `0`. -/
theorem satisfiesH2_dyadicOscPiecewiseFun_zero : SatisfiesH2 dyadicOscPiecewiseFun 0 := by
  rw [satisfiesH2_iff]
  intro ε hε
  simpa [Real.norm_eq_abs, sub_zero] using
    eventually_abs_dyadicOscPiecewiseFun_newton_approx_le ε hε

/-- **Example 4.11 (local superlinear convergence)**: the generalized Newton method for
`dyadicOscPiecewiseFun` converges locally superlinearly to `0` on some closed ball around `0`. -/
theorem dyadicOscPiecewiseFun_local_superlinear_convergence :
    ∃ ε > (0 : ℝ),
      (∀ x ∈ Metric.closedBall (0 : ℝ) ε, (newtonDirSet dyadicOscPiecewiseFun x).Nonempty) ∧
      ∀ x0 ∈ Metric.closedBall (0 : ℝ) ε,
        (∃ xSeq : ℕ → ℝ, xSeq 0 = x0 ∧ IsGeneralizedNewtonSeq dyadicOscPiecewiseFun xSeq) ∧
        ∀ xSeq : ℕ → ℝ, xSeq 0 = x0 → IsGeneralizedNewtonSeq dyadicOscPiecewiseFun xSeq →
          (∀ k : ℕ, xSeq k ∈ Metric.closedBall (0 : ℝ) ε) ∧
          (∀ k : ℕ, ‖xSeq (k + 1)‖ ≤ (1 / 2 : ℝ) * ‖xSeq k‖) ∧
          Tendsto xSeq atTop (𝓝 0) ∧
          (fun k ↦ xSeq (k + 1)) =o[atTop] xSeq := by
  simpa only [sub_zero] using local_superlinear_convergence dyadicOscPiecewiseFun_zero
    continuous_dyadicOscPiecewiseFun.continuousAt
    isMetricallyRegularAt_dyadicOscPiecewiseFun_zero
    satisfiesH1_dyadicOscPiecewiseFun_zero
    satisfiesH2_dyadicOscPiecewiseFun_zero

/-- **Example 4.11**: `dyadicOscPiecewiseFun` is not semismooth at `0` because it fails right
directional differentiability on every neighborhood of `0`. -/
theorem not_isSemismoothAt_dyadicOscPiecewiseFun_zero :
    ¬ IsSemismoothAt dyadicOscPiecewiseFun 0 := fun h ↦
  not_eventually_hasRightDirDerivAt_dyadicOscPiecewiseFun_zero (isSemismoothAt_iff.mp h).2.1

/-- **Example 4.11**: `dyadicOscPiecewiseFun` is globally bijective and locally
Lipschitz at `0`, is metrically regular with trivial limiting coderivative kernel at `0`,
satisfies both `(H1)` and `(H2)` (yielding local superlinear convergence of the generalized
Newton method), and yet has multivalued graphical derivative `[1 - 2^{-k}, 1]` at every `2^{-k}`
(`k ≥ 1`) so it is not semismooth at `0`. -/
theorem example_4_11_dyadicOscPiecewiseFun :
    VariationalAnalysis.LocallyLipschitzAt dyadicOscPiecewiseFun 0 ∧
      VariationalAnalysis.IsMetricallyRegularAt dyadicOscPiecewiseFun 0 ∧
      Function.Bijective dyadicOscPiecewiseFun ∧
      (∀ z : ℝ,
        (0 : ℝ) ∈ VariationalAnalysis.innerLimitingCoderivative
          (fun x ↦ {dyadicOscPiecewiseFun x}) 0 0 z → z = 0) ∧
      SatisfiesH1 dyadicOscPiecewiseFun 0 ∧
      SatisfiesH2 dyadicOscPiecewiseFun 0 ∧
      ¬ IsSemismoothAt dyadicOscPiecewiseFun 0 ∧
      (∀ {k : ℕ}, 1 ≤ k →
        VariationalAnalysis.graphicalDeriv (fun u ↦ {dyadicOscPiecewiseFun u})
          ((1 / 2 : ℝ) ^ k) (dyadicOscPiecewiseFun ((1 / 2 : ℝ) ^ k)) 1 =
          Set.Icc (1 - (1 / 2 : ℝ) ^ k) 1) ∧
      (∃ ε > (0 : ℝ),
        (∀ x ∈ Metric.closedBall (0 : ℝ) ε, (newtonDirSet dyadicOscPiecewiseFun x).Nonempty) ∧
        ∀ x0 ∈ Metric.closedBall (0 : ℝ) ε,
          (∃ xSeq : ℕ → ℝ, xSeq 0 = x0 ∧ IsGeneralizedNewtonSeq dyadicOscPiecewiseFun xSeq) ∧
          ∀ xSeq : ℕ → ℝ, xSeq 0 = x0 → IsGeneralizedNewtonSeq dyadicOscPiecewiseFun xSeq →
            (∀ k : ℕ, xSeq k ∈ Metric.closedBall (0 : ℝ) ε) ∧
            (∀ k : ℕ, ‖xSeq (k + 1)‖ ≤ (1 / 2 : ℝ) * ‖xSeq k‖) ∧
            Tendsto xSeq atTop (𝓝 0) ∧
            (fun k ↦ xSeq (k + 1)) =o[atTop] xSeq) :=
  ⟨locallyLipschitzAt_dyadicOscPiecewiseFun_zero,
    isMetricallyRegularAt_dyadicOscPiecewiseFun_zero,
    bijective_dyadicOscPiecewiseFun,
    fun _ hz ↦ ker_coderivative_dyadicOscPiecewiseFun_zero hz,
    satisfiesH1_dyadicOscPiecewiseFun_zero,
    satisfiesH2_dyadicOscPiecewiseFun_zero,
    not_isSemismoothAt_dyadicOscPiecewiseFun_zero,
    fun hk ↦ graphicalDeriv_dyadicOscPiecewiseFun_dyadic hk,
    dyadicOscPiecewiseFun_local_superlinear_convergence⟩

end Example4_11

end Papers.arxiv_1009_0410
