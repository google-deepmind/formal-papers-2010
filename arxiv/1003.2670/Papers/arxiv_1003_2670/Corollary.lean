module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jia-Yong Wu, "Gradient estimates for a
   nonlinear diffusion equation on complete manifolds", arXiv:1003.2670 (v1),
   https://arxiv.org/abs/1003.2670, DOI: https://doi.org/10.4208/jpde.v23.n1.4. Original paper
   copyright (c) 2010 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1003_2670.GradientEstimate

import PaperLib.Geometry.DifferentialGeometry.BakryEmery
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean
import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChainRule
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Laplacian
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace

/-!
# Section 4: Corollary 1.4, Souplet–Zhang Specialization, and Remark 1.3(ii) Sharpness

Formalization of Section 4 of Jia-Yong Wu (`arXiv:1003.2670v1`) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

* `Papers.arxiv_1003_2670.wuCoroConst`, `wuCoroConstM`: explicit positive constants appearing
  in Corollary 1.4 (Eq. (1.9)) and Eq. (4.5).
* `Papers.arxiv_1003_2670.lemma_corrformu`: simplified Bochner differential inequality
  Eq. (4.1) on `Q_{R,T}` for `f ≤ 0` (`α = 1`, `δ = 1`).
* `Papers.arxiv_1003_2670.corollary_coro_b_zero_estimate`: intermediate bound Eq. (4.5)
  for positive smooth solutions `u ≤ 1` of `u_t = Δ_φ u - a u log u` (`∀ a : ℝ`).
* `Papers.arxiv_1003_2670.corollary_coro_repaired`: repaired Corollary 1.4 (Eq. (1.9)) for
  `a < 0` under the shift-consistent bound `u ≤ exp (-b / a)` (see `README.md`
  `## Formalization Notes`).
* `Papers.arxiv_1003_2670.corollary_coro_repaired_b_nonneg`: Corollary 1.4 under `a < 0`,
  `0 ≤ b`, and the original assumption `u ≤ 1`.
* `Papers.arxiv_1003_2670.souplet_zhang_heat_estimate`: specialization to `φ ≡ c₀`, `a = 0`,
  `b = 0` recovering Souplet–Zhang's (2006) localized Hamilton-type heat estimate (Remark 1.5).
* `Papers.arxiv_1003_2670.remark_ii_drift_heat_counterexample` and
  `remark_ii_requires_drift_bound`: explicit drift-wave family on `ℝ²` showing that replacing
  `Ric_φ^{m-n} ≥ -K` by `Ric_∞(L) ≥ -K` (Remark 1.3(ii)) fails to yield a uniform drift-heat
  gradient bound without an additional bound on `‖∇φ‖` (as provided in
  `theorem_main_infty_bakryEmery`).
-/

public noncomputable section

open Bundle CovariantDerivative Function Manifold Metric Module Set
open TauCeti TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology

namespace Papers.arxiv_1003_2670

/-! ### 1. Constants and Section 4 differential inequality (Eq. (4.1)) -/

section CorollarySection

/-- Universal constant `c` appearing in Corollary 1.4 (Eq. (1.9)) and Eq. (4.5). -/
def wuCoroConst : ℝ :=
  2 * wuMainCDelta 1

theorem wuCoroConst_def : wuCoroConst = 2 * wuMainCDelta 1 := by
  rw [wuCoroConst]

theorem wuCoroConst_pos : 0 < wuCoroConst := by
  rw [wuCoroConst_def]
  exact mul_pos two_pos (wuMainCDelta_pos one_pos)

/-- Dimensional constant `c(m)` appearing in Corollary 1.4 (Eq. (1.9)) and Eq. (4.5). -/
def wuCoroConstM (m : ℝ) : ℝ :=
  wuMainCTilde + wuMainCADM 1 1 m

theorem wuCoroConstM_def (m : ℝ) : wuCoroConstM m = wuMainCTilde + wuMainCADM 1 1 m := by
  rw [wuCoroConstM]

theorem wuCoroConstM_pos (m : ℝ) : 0 < wuCoroConstM m := by
  rw [wuCoroConstM_def]
  exact add_pos wuMainCTilde_pos (wuMainCADM_pos 1 1 m)

/-- **Section 4 Bochner inequality (Eq. (4.1), label: `corrformu`, `main.tex:722-728`)**:
at `α = 1`, when `f ≤ 0` on `Q_{R,T}`, `ω = ‖∇f‖² / (1 - f)²` satisfies
`(Δ_φ - ∂_t) ω ≥ (2 f / (1 - f)) ⟨∇f, ∇ω⟩ + 2 (1 - f) ω² - 2 (|a| + K) ω`
for all `a : ℝ`. -/
theorem lemma_corrformu
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) 2 φ)
    {a : ℝ} {x₀ : M} {t₀ R T m K : ℝ}
    (hm_ric : BakryEmeryRicciLowerBound I φ m K)
    {f : M → ℝ → ℝ} (hf : IsLogDiffusionSol I φ a x₀ t₀ R T f)
    (hf_nonpos : ∀ p ∈ parabolicCylinder x₀ t₀ R T, f p.1 p.2 ≤ 0)
    {x : M} {t : ℝ} (hxt : (x, t) ∈ parabolicCylinder x₀ t₀ R T) :
    weightedLaplacian I φ (fun y ↦ wuOmega I 1 f y t) x -
        deriv (fun s ↦ wuOmega I 1 f x s) t ≥
      (2 * f x t) / (1 - f x t) *
          inner ℝ (mgradient I (fun y ↦ f y t) x) (mgradient I (fun y ↦ wuOmega I 1 f y t) x) +
        2 * (1 - f x t) * wuOmega I 1 f x t ^ 2 -
        2 * (|a| + K) * wuOmega I 1 f x t := by
  have hbound : ∀ p ∈ parabolicCylinder x₀ t₀ R T, (1 : ℝ) ≤ 1 - f p.1 p.2 := fun p hp ↦ by
    linarith [hf_nonpos p hp]
  have hle := lemma_le11 I hφ hm_ric hf one_pos hbound hxt
  have h1f_ge : (1 : ℝ) ≤ 1 - f x t := hbound (x, t) hxt
  have h1f_pos : 0 < 1 - f x t := by linarith
  have hinv_le : (1 - f x t)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1f_ge
  have habs_div : |a / (1 - f x t)| ≤ |a| := by
    rw [abs_div, abs_of_pos h1f_pos, div_eq_mul_inv]
    exact mul_le_of_le_one_right (abs_nonneg a) hinv_le
  have hneg_a : -|a| ≤ a / (1 - f x t) := (abs_le.mp habs_div).1
  have hω_nn : 0 ≤ wuOmega I 1 f x t := wuOmega_nonneg I 1 f x t
  have hcoeff : 2 * (a - K) + 2 * a * f x t / (1 - f x t) =
      2 * (a / (1 - f x t) - K) := by
    field_simp [h1f_pos.ne']
    ring
  have hlin : -2 * (|a| + K) * wuOmega I 1 f x t ≤
      2 * (a - K) * wuOmega I 1 f x t + 2 * a * f x t / (1 - f x t) * wuOmega I 1 f x t := by
    have hmul := mul_le_mul_of_nonneg_right
      (show -(|a| + K) ≤ a / (1 - f x t) - K by linarith) hω_nn
    have h2 : -2 * (|a| + K) * wuOmega I 1 f x t ≤
        2 * (a / (1 - f x t) - K) * wuOmega I 1 f x t := by linarith [hmul]
    calc -2 * (|a| + K) * wuOmega I 1 f x t
        ≤ 2 * (a / (1 - f x t) - K) * wuOmega I 1 f x t := h2
      _ = (2 * (a - K) + 2 * a * f x t / (1 - f x t)) * wuOmega I 1 f x t := by rw [← hcoeff]
      _ = 2 * (a - K) * wuOmega I 1 f x t +
            2 * a * f x t / (1 - f x t) * wuOmega I 1 f x t := by ring
  have h2f : 2 * (1 - 1) + 2 * f x t = 2 * f x t := by ring
  rw [h2f] at hle
  linarith

/-! ### 2. Corollary 1.4 (Eq. (4.5), Eq. (1.9), and Souplet–Zhang Remark 1.5) -/

/-- **Intermediate Section 4 bound (Eqs. (4.4)–(4.5), label: `zlihou`, label: `zlihou2`,
`main.tex:755-766`)**: for any positive smooth solution `0 < u ≤ 1` of
`u_t = Δ_φ u - a u log u` (`∀ a : ℝ`) on `Q_{R,T}`,
`‖∇u‖ / u ≤ (c(m) / R + c / √T + c √(K + |a|)) (1 + log (1 / u))` on `Q_{R/2, T/2}`. -/
theorem corollary_coro_b_zero_estimate
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] [CompleteSpace M]
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) 2 φ)
    {a : ℝ} {x₀ : M} {t₀ R T m K : ℝ}
    (hR : 0 < R) (hT : 0 < T)
    (hm_ric : BakryEmeryRicciLowerBound I φ m K)
    {u : M → ℝ → ℝ} (hu : IsNonlinearDiffusionSol I φ a 0 x₀ t₀ R T u)
    (hu_le : ∀ p ∈ parabolicCylinder x₀ t₀ R T, u p.1 p.2 ≤ 1) :
    ∀ p ∈ parabolicCylinder x₀ t₀ (R / 2) (T / 2),
      ‖mgradient I (fun y ↦ u y p.2) p.1‖ / u p.1 p.2 ≤
        (wuCoroConstM m / R + wuCoroConst / Real.sqrt T +
            wuCoroConst * Real.sqrt (K + |a|)) *
          (1 + Real.log (1 / u p.1 p.2)) := by
  let f : M → ℝ → ℝ := fun x t ↦ Real.log (u x t)
  have hf : IsLogDiffusionSol I φ a x₀ t₀ R T f :=
    isLogDiffusionSol_of_isNonlinearDiffusionSol_zero I φ hu
  have hbound : ∀ p ∈ parabolicCylinder x₀ t₀ R T, (1 : ℝ) ≤ 1 - f p.1 p.2 := fun p hp ↦ by
    have hpos : 0 < u p.1 p.2 := hu.pos p hp
    have hlog : Real.log (u p.1 p.2) ≤ 0 := Real.log_nonpos hpos.le (hu_le p hp)
    dsimp only [f]
    linarith
  have hlog := theorem_main_log_repaired hφ hR hT zero_le_one one_pos hm_ric hf hbound
  have hβ : wuBeta 1 1 = 1 := by
    rw [wuBeta_def, div_one, sub_self, abs_zero, max_eq_left zero_le_one]
  have hcDelta_nn : 0 ≤ wuMainCDelta 1 := (wuMainCDelta_pos one_pos).le
  have hsqrt_le : Real.sqrt |a| ≤ Real.sqrt (K + |a|) :=
    Real.sqrt_le_sqrt (le_add_of_nonneg_left hm_ric.K_nonneg)
  have hrhs_le :
      wuMainCTilde / R * wuBeta 1 1 + wuMainCADM 1 1 m / R + wuMainCDelta 1 / Real.sqrt T +
          wuMainCDelta 1 * Real.sqrt (|a| + K) +
          wuMainCDelta 1 * Real.sqrt |a| * Real.sqrt (wuBeta 1 1) ≤
        wuCoroConstM m / R + wuCoroConst / Real.sqrt T +
          wuCoroConst * Real.sqrt (K + |a|) := by
    rw [hβ, Real.sqrt_one, mul_one, mul_one, wuCoroConstM_def, wuCoroConst_def, add_comm |a| K]
    have h1 : wuMainCTilde / R + wuMainCADM 1 1 m / R = (wuMainCTilde + wuMainCADM 1 1 m) / R := by
      ring
    have h2 : wuMainCDelta 1 / Real.sqrt T ≤ 2 * wuMainCDelta 1 / Real.sqrt T := by
      have ht_nn : 0 ≤ wuMainCDelta 1 / Real.sqrt T := by positivity
      linarith [show 2 * wuMainCDelta 1 / Real.sqrt T = 2 * (wuMainCDelta 1 / Real.sqrt T) by ring]
    have h3 : wuMainCDelta 1 * Real.sqrt (K + |a|) + wuMainCDelta 1 * Real.sqrt |a| ≤
        2 * wuMainCDelta 1 * Real.sqrt (K + |a|) := by
      have ha := mul_le_mul_of_nonneg_left hsqrt_le hcDelta_nn
      linarith
    linarith
  intro ⟨x, t⟩ hxt
  have hxt_cyl : (x, t) ∈ parabolicCylinder x₀ t₀ R T := parabolicCylinder_half_subset hR hT hxt
  have hu_pos : 0 < u x t := hu.pos (x, t) hxt_cyl
  have hu_sp : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ u y t) x :=
    (contMDiffAt_slice_space (hu.smooth (x, t) hxt_cyl)).mdifferentiableAt (by simp)
  have hgrad_eq : mgradient I (fun y ↦ f y t) x = (u x t)⁻¹ • mgradient I (fun y ↦ u y t) x :=
    mgradient_log hu_sp
  have hnorm_eq : ‖mgradient I (fun y ↦ f y t) x‖ =
      ‖mgradient I (fun y ↦ u y t) x‖ / u x t := by
    rw [hgrad_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le), inv_mul_eq_div]
  have hD_pos : 0 < 1 - f x t := lt_of_lt_of_le one_pos (hbound (x, t) hxt_cyl)
  have hpt := (hlog (x, t) hxt).trans hrhs_le
  rw [hnorm_eq] at hpt
  have hmul := (div_le_iff₀ hD_pos).mp hpt
  have hlog_eq : 1 - f x t = 1 + Real.log (1 / u x t) := by
    dsimp only [f]
    rw [Real.log_div one_ne_zero hu_pos.ne', Real.log_one, zero_sub]
    ring
  rwa [← hlog_eq]

/-- **Corollary 1.4 (Eq. (1.9), label: `Coro`, label: `cor`, `main.tex:269-282`, repaired under
`u ≤ exp (-b / a)`)** of Jia-Yong Wu (`arXiv:1003.2670v1`): for any complete boundaryless Riemannian
manifold `(M, g)` with `C²` weight `φ` satisfying `Ric_φ^{m - n} ≥ -K g` (`K ≥ 0`, `m ≥ n`) and
any positive smooth solution `u` to `u_t = Δ_φ u - a u log u - b u` (`a < 0`) on `Q_{R,T}`
satisfying `u ≤ exp (-b / a)` on `Q_{R,T}`, `u` satisfies Eq. (1.9) on `Q_{R/2, T/2}`. -/
theorem corollary_coro_repaired
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] [CompleteSpace M]
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) 2 φ)
    {a b : ℝ} (ha : a < 0) {x₀ : M} {t₀ R T m K : ℝ}
    (hR : 0 < R) (hT : 0 < T)
    (hm_ric : BakryEmeryRicciLowerBound I φ m K)
    {u : M → ℝ → ℝ} (hu : IsNonlinearDiffusionSol I φ a b x₀ t₀ R T u)
    (hu_le : ∀ p ∈ parabolicCylinder x₀ t₀ R T, u p.1 p.2 ≤ Real.exp (-b / a)) :
    ∀ p ∈ parabolicCylinder x₀ t₀ (R / 2) (T / 2),
      ‖mgradient I (fun y ↦ u y p.2) p.1‖ / u p.1 p.2 ≤
        (wuCoroConstM m / R + wuCoroConst / Real.sqrt T +
            wuCoroConst * Real.sqrt (K + |a|)) *
          (1 - b / a + Real.log (1 / u p.1 p.2)) := by
  let v : M → ℝ → ℝ := fun x t ↦ Real.exp (b / a) * u x t
  have hv : IsNonlinearDiffusionSol I φ a 0 x₀ t₀ R T v :=
    isNonlinearDiffusionSol_shift I φ ha.ne hu
  have hv_le : ∀ p ∈ parabolicCylinder x₀ t₀ R T, v p.1 p.2 ≤ 1 := fun p hp ↦ by
    dsimp only [v]
    have hmul := mul_le_mul_of_nonneg_left (hu_le p hp) (Real.exp_pos (b / a)).le
    refine hmul.trans_eq ?_
    rw [← Real.exp_add, show b / a + -b / a = 0 by ring, Real.exp_zero]
  have hest := corollary_coro_b_zero_estimate hφ hR hT hm_ric hv hv_le
  intro ⟨x, t⟩ hxt
  have hxt_cyl : (x, t) ∈ parabolicCylinder x₀ t₀ R T := parabolicCylinder_half_subset hR hT hxt
  have hu_pos : 0 < u x t := hu.pos (x, t) hxt_cyl
  have hgrad_v : mgradient I (fun y ↦ v y t) x =
      Real.exp (b / a) • mgradient I (fun y ↦ u y t) x :=
    congrFun (mgradient_smul (I := I) (Real.exp (b / a)) (f := fun y ↦ u y t)) x
  have hnorm_v : ‖mgradient I (fun y ↦ v y t) x‖ / v x t =
      ‖mgradient I (fun y ↦ u y t) x‖ / u x t := by
    have hexp_pos : 0 < Real.exp (b / a) := Real.exp_pos _
    rw [hgrad_v, norm_smul, Real.norm_of_nonneg hexp_pos.le]
    dsimp only [v]
    field_simp [hexp_pos.ne', hu_pos.ne']
  have hlog_v : 1 + Real.log (1 / v x t) = 1 - b / a + Real.log (1 / u x t) := by
    have hexp_pos : 0 < Real.exp (b / a) := Real.exp_pos _
    dsimp only [v]
    rw [Real.log_div one_ne_zero (mul_pos hexp_pos hu_pos).ne', Real.log_one, zero_sub,
      Real.log_mul hexp_pos.ne' hu_pos.ne', Real.log_exp,
      Real.log_div one_ne_zero hu_pos.ne', Real.log_one, zero_sub]
    ring
  have hpt := hest (x, t) hxt
  rwa [hnorm_v, hlog_v] at hpt

/-- **Corollary 1.4 (Eq. (1.9), label: `Coro`, label: `cor`, `main.tex:269-282`) when
`a < 0` and `0 ≤ b`**: in this parameter regime, `1 ≤ exp (-b/a)` so the original preprint
assumption `u ≤ 1` directly implies `u ≤ exp (-b / a)` and yields Eq. (1.9). -/
theorem corollary_coro_repaired_b_nonneg
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] [CompleteSpace M]
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) 2 φ)
    {a b : ℝ} (ha : a < 0) (hb : 0 ≤ b) {x₀ : M} {t₀ R T m K : ℝ}
    (hR : 0 < R) (hT : 0 < T)
    (hm_ric : BakryEmeryRicciLowerBound I φ m K)
    {u : M → ℝ → ℝ} (hu : IsNonlinearDiffusionSol I φ a b x₀ t₀ R T u)
    (hu_le : ∀ p ∈ parabolicCylinder x₀ t₀ R T, u p.1 p.2 ≤ 1) :
    ∀ p ∈ parabolicCylinder x₀ t₀ (R / 2) (T / 2),
      ‖mgradient I (fun y ↦ u y p.2) p.1‖ / u p.1 p.2 ≤
        (wuCoroConstM m / R + wuCoroConst / Real.sqrt T +
            wuCoroConst * Real.sqrt (K + |a|)) *
          (1 - b / a + Real.log (1 / u p.1 p.2)) := by
  refine corollary_coro_repaired hφ ha hR hT hm_ric hu fun p hp ↦ ?_
  have hba_nn : 0 ≤ -b / a := by
    rw [show -b / a = b / (-a) by ring]
    exact div_nonneg hb (neg_nonneg.mpr ha.le)
  exact (hu_le p hp).trans (Real.one_le_exp hba_nn)

/-- **Souplet–Zhang (2006) heat-equation specialization** (Remark 1.5 after Corollary 1.4,
`main.tex:284-293`, `arXiv:1003.2670v1`): when `φ ≡ c₀`, `a = 0`, `b = 0`, and `Ric ≥ -K`
(`K ≥ 0`), any positive smooth bounded solution `0 < u ≤ 1` to the heat equation `u_t = Δ u` on
`Q_{R,T}` satisfies `‖∇u‖ / u ≤ (c(dim M) / R + c / √T + c √K) (1 + log (1 / u))` on
`Q_{R/2, T/2}`. -/
theorem souplet_zhang_heat_estimate
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] [CompleteSpace M]
    (c₀ : ℝ) {x₀ : M} {t₀ R T K : ℝ}
    (hR : 0 < R) (hT : 0 < T) (hK : 0 ≤ K)
    (hRic : ∀ (x : M) (v : TangentSpace I x),
      -K * ‖v‖ ^ 2 ≤ (leviCivitaConnection I M).ricciTensor x v v)
    {u : M → ℝ → ℝ} (hu : IsNonlinearDiffusionSol I (fun _ ↦ c₀) 0 0 x₀ t₀ R T u)
    (hu_le : ∀ p ∈ parabolicCylinder x₀ t₀ R T, u p.1 p.2 ≤ 1) :
    ∀ p ∈ parabolicCylinder x₀ t₀ (R / 2) (T / 2),
      ‖mgradient I (fun y ↦ u y p.2) p.1‖ / u p.1 p.2 ≤
        (wuCoroConstM (Module.finrank ℝ E : ℝ) / R + wuCoroConst / Real.sqrt T +
            wuCoroConst * Real.sqrt K) *
          (1 + Real.log (1 / u p.1 p.2)) := by
  have hm_ric : BakryEmeryRicciLowerBound I (fun _ ↦ c₀) (Module.finrank ℝ E : ℝ) K :=
    { finrank_le := le_rfl
      mgradient_eq_zero_of_eq := fun _ x ↦ congrFun (mgradient_const (I := I) c₀) x
      K_nonneg := hK
      ricci_ge := fun x v ↦ by
        rw [sub_self, bakryEmeryRicciDim_apply, bakryEmeryRicci_const, inv_zero, zero_mul, sub_zero]
        exact hRic x v }
  simpa only [abs_zero, add_zero] using
    corollary_coro_b_zero_estimate (contMDiff_const (c := c₀)) hR hT hm_ric hu hu_le

end CorollarySection

/-! ### 3. Remark 1.3(ii) sharpness counterexample for `Ric_∞(L) ≥ -K` without a `‖∇φ‖` bound -/

section RemarkIISharpness

private lemma coord0_contDiff :
    ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
  (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff

private lemma hasFDerivAt_coord0_mul (A : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ A * y 0)
      (A • (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) x := by
  simpa using ((EuclideanSpace.proj (0 : Fin 2) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt).const_mul A

private lemma mvfderiv_coord0_mul (A : ℝ) (x : EuclideanSpace ℝ (Fin 2))
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x) :
    mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (fun y : EuclideanSpace ℝ (Fin 2) ↦ A * y 0) x v =
      A * (NormedSpace.fromTangentSpace x v) 0 := by
  rw [mvfderiv_eq_fderiv, (hasFDerivAt_coord0_mul A x).fderiv]
  simp [smul_eq_mul]

private lemma mgradient_coord0_mul (A : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (fun y : EuclideanSpace ℝ (Fin 2) ↦ A * y 0) x =
      (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x).symm
        (EuclideanSpace.single 0 A) := by
  symm
  rw [eq_mgradient_iff]
  intro v
  rw [inner_tangentSpace_vectorSpace]
  simp only [NormedSpace.fromTangentSpace, ContinuousLinearEquiv.apply_symm_apply]
  rw [EuclideanSpace.inner_single_left, mvfderiv_coord0_mul]
  rfl

private lemma norm_mgradient_coord0 (x : EuclideanSpace ℝ (Fin 2)) :
    ‖mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) x‖ =
      1 := by
  have h1 : (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) = fun y ↦ 1 * y 0 := by ext y; ring
  rw [h1, mgradient_coord0_mul, norm_tangentSpace_vectorSpace]
  simp [NormedSpace.fromTangentSpace, PiLp.norm_single]

private lemma hessian_coord0_mul (A : ℝ) (x : EuclideanSpace ℝ (Fin 2))
    (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x) :
    hessian 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (fun y : EuclideanSpace ℝ (Fin 2) ↦ A * y 0) x u v =
      0 := by
  rw [hessian_def]
  have hm : mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ A * y 0) =
      fun _ : EuclideanSpace ℝ (Fin 2) ↦ EuclideanSpace.single 0 A :=
    funext (mgradient_coord0_mul A)
  rw [hm, leviCivitaConnection_const_model_space]
  simp

private lemma laplaceBeltrami_coord0 (x : EuclideanSpace ℝ (Fin 2)) :
    laplaceBeltrami 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) x =
      0 := by
  have h1 : (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) = fun y ↦ 1 * y 0 := by ext y; ring
  let b := stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x)
  rw [h1, laplaceBeltrami_eq_sum_hessian 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) _ x b]
  exact Finset.sum_eq_zero fun i _ ↦ hessian_coord0_mul 1 x (b i) (b i)

/-- Drift-heat counterexample function on `EuclideanSpace ℝ (Fin 2)`:
`u(x, t) = 1 / 2 + 1 / (4 * exp 1) * exp (-x₀) * sin (k x₀ - (k³ + k) t)`. -/
def remarkIIDriftWaveU (k : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ :=
  1 / 2 + 1 / (4 * Real.exp 1) * Real.exp (-x 0) * Real.sin (k * x 0 - (k ^ 3 + k) * t)

/-- Unapplied definitional equation for `remarkIIDriftWaveU`. -/
theorem remarkIIDriftWaveU_def (k : ℝ) :
    remarkIIDriftWaveU k = fun (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) ↦
      1 / 2 + 1 / (4 * Real.exp 1) * Real.exp (-x 0) * Real.sin (k * x 0 - (k ^ 3 + k) * t) := by
  ext x t
  rw [remarkIIDriftWaveU]

/-- Pointwise evaluation equation for `remarkIIDriftWaveU`. -/
@[simp]
theorem remarkIIDriftWaveU_apply (k : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    remarkIIDriftWaveU k x t =
      1 / 2 + 1 / (4 * Real.exp 1) * Real.exp (-x 0) * Real.sin (k * x 0 - (k ^ 3 + k) * t) := by
  rw [remarkIIDriftWaveU]

/-- **Sharpness witness for Remark 1.3(ii)**:
For every `k : ℝ`, on `M = EuclideanSpace ℝ (Fin 2)` with linear drift potential
`φ(x) = (k² - 1) x₀` (which satisfies `Ric_∞(L) = 0`, i.e., `K = 0`), `remarkIIDriftWaveU k` is
a smooth solution to `u_t = Δ_φ u` (`a = 0`, `b = 0`) on `Q_{1, 1}` satisfying
`1 / 4 ≤ u ≤ 3 / 4 < 1` everywhere on `Q_{1, 1}`, `u(0, 0) = 1 / 2`, and
`‖∇u(0, 0)‖ / u(0, 0) = |k| / (2 e)`. -/
theorem remark_ii_drift_heat_counterexample (k : ℝ) :
    let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (k ^ 2 - 1) * x 0
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ) ∞ φ ∧
    (∀ (x : EuclideanSpace ℝ (Fin 2)) (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x),
      0 ≤ bakryEmeryRicci 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) φ x v v) ∧
    IsNonlinearDiffusionSol 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) φ 0 0 0 0 1 1
      (remarkIIDriftWaveU k) ∧
    (∀ p ∈ parabolicCylinder (0 : EuclideanSpace ℝ (Fin 2)) 0 1 1,
      1 / 4 ≤ remarkIIDriftWaveU k p.1 p.2 ∧ remarkIIDriftWaveU k p.1 p.2 ≤ 3 / 4) ∧
    remarkIIDriftWaveU k 0 0 = 1 / 2 ∧
    ‖mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (fun y ↦ remarkIIDriftWaveU k y 0) 0‖ /
      remarkIIDriftWaveU k 0 0 = |k| / (2 * Real.exp 1) := by
  intro φ
  set A : ℝ := k ^ 2 - 1
  set c₀ : ℝ := 1 / (4 * Real.exp 1)
  set ω₀ : ℝ := -(k ^ 3 + k)
  have hc₀_pos : 0 < c₀ := by positivity
  have hφ_sm : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ) ∞ φ :=
    (contDiff_const.mul coord0_contDiff).contMDiff
  have hRic : ∀ (x : EuclideanSpace ℝ (Fin 2))
      (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x),
      0 ≤ bakryEmeryRicci 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) φ x v v := fun x v ↦ by
    rw [bakryEmeryRicci_apply, ricciTensor_leviCivitaConnection_model_space, LinearMap.zero_apply,
      LinearMap.zero_apply, zero_add]
    change 0 ≤ hessian 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (fun y ↦ A * y 0) x v v
    rw [hessian_coord0_mul]
  have hbd : ∀ pt ∈ parabolicCylinder (0 : EuclideanSpace ℝ (Fin 2)) 0 1 1,
      1 / 4 ≤ remarkIIDriftWaveU k pt.1 pt.2 ∧ remarkIIDriftWaveU k pt.1 pt.2 ≤ 3 / 4 := by
    intro ⟨x, t⟩ hpt
    rw [mem_parabolicCylinder, dist_zero_right] at hpt
    have hx0_le : |x 0| ≤ 1 := (PiLp.norm_apply_le x 0).trans hpt.1.le
    have hneg_le : -x 0 ≤ 1 := (neg_le_abs _).trans hx0_le
    have hexp_le : Real.exp (-x 0) ≤ Real.exp 1 := Real.exp_le_exp.mpr hneg_le
    have hsin_bd : |Real.sin (k * x 0 - (k ^ 3 + k) * t)| ≤ 1 := Real.abs_sin_le_one _
    have hprod_abs : |c₀ * Real.exp (-x 0) * Real.sin (k * x 0 - (k ^ 3 + k) * t)| ≤ 1 / 4 := by
      rw [abs_mul, abs_mul, abs_of_pos hc₀_pos, abs_of_pos (Real.exp_pos _)]
      calc c₀ * Real.exp (-x 0) * |Real.sin (k * x 0 - (k ^ 3 + k) * t)|
          ≤ c₀ * Real.exp 1 * 1 := by gcongr
        _ = 1 / 4 := by dsimp only [c₀]; field_simp [(Real.exp_pos 1).ne']
    have hle := abs_le.mp hprod_abs
    rw [remarkIIDriftWaveU_apply]
    change 1 / 4 ≤ 1 / 2 + c₀ * Real.exp (-x 0) * Real.sin (k * x 0 - (k ^ 3 + k) * t) ∧
      1 / 2 + c₀ * Real.exp (-x 0) * Real.sin (k * x 0 - (k ^ 3 + k) * t) ≤ 3 / 4
    exact ⟨by linarith, by linarith⟩
  let h : ℝ → ℝ → ℝ := fun t r ↦
    1 / 2 + c₀ * Real.exp (-r) * Real.sin (k * r + ω₀ * t)
  have h_eq : ∀ x t, remarkIIDriftWaveU k x t = h t (x 0) := fun x t ↦ by
    rw [remarkIIDriftWaveU_apply]
    dsimp only [h, c₀, ω₀]
    ring_nf
  have hsol : IsNonlinearDiffusionSol 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) φ 0 0 0 0 1 1
      (remarkIIDriftWaveU k) := by
    refine ⟨fun pt hpt ↦ by linarith [(hbd pt hpt).1], fun pt _ ↦ ?_, fun pt _ ↦ ?_⟩
    · have ht : ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ)) 𝓘(ℝ) ∞
          (fun z : EuclideanSpace ℝ (Fin 2) × ℝ ↦ z.2) := contMDiff_snd
      have hx0 : ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ)) 𝓘(ℝ) ∞
          (fun z : EuclideanSpace ℝ (Fin 2) × ℝ ↦ z.1 0) :=
        coord0_contDiff.contMDiff.comp contMDiff_fst
      have hexp : ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ)) 𝓘(ℝ) ∞
          (fun z : EuclideanSpace ℝ (Fin 2) × ℝ ↦ Real.exp (-z.1 0)) :=
        Real.contDiff_exp.contMDiff.comp hx0.neg
      have harg : ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ)) 𝓘(ℝ) ∞
          (fun z : EuclideanSpace ℝ (Fin 2) × ℝ ↦ k * z.1 0 - (k ^ 3 + k) * z.2) :=
        (contMDiff_const.mul hx0).sub (contMDiff_const.mul ht)
      have hsin : ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ)) 𝓘(ℝ) ∞
          (fun z : EuclideanSpace ℝ (Fin 2) × ℝ ↦
            Real.sin (k * z.1 0 - (k ^ 3 + k) * z.2)) :=
        Real.contDiff_sin.contMDiff.comp harg
      have hu_md : ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ)) 𝓘(ℝ) ∞
          (uncurry (remarkIIDriftWaveU k)) := by
        have hu_eq : uncurry (remarkIIDriftWaveU k) =
            (fun _ ↦ (1 / 2 : ℝ)) +
              (((fun _ ↦ 1 / (4 * Real.exp 1)) *
                  fun z : EuclideanSpace ℝ (Fin 2) × ℝ ↦ Real.exp (-z.1 0)) *
                fun z : EuclideanSpace ℝ (Fin 2) × ℝ ↦
                  Real.sin (k * z.1 0 - (k ^ 3 + k) * z.2)) := by
          ext ⟨x, t⟩
          simp [remarkIIDriftWaveU_apply]
        rw [hu_eq]
        exact contMDiff_const.add ((contMDiff_const.mul hexp).mul hsin)
      exact hu_md.contMDiffAt
    · let x := pt.1
      let t := pt.2
      have h_time_d : HasDerivAt (fun s ↦ h s (x 0))
          (c₀ * Real.exp (-x 0) * (ω₀ * Real.cos (k * x 0 + ω₀ * t))) t := by
        have harg : HasDerivAt (fun s ↦ k * x 0 + ω₀ * s) ω₀ t :=
          (((hasDerivAt_id t).const_mul ω₀).const_add (k * x 0)).congr_deriv (mul_one ω₀)
        have hsin : HasDerivAt (fun s ↦ Real.sin (k * x 0 + ω₀ * s))
            (Real.cos (k * x 0 + ω₀ * t) * ω₀) t := harg.sin
        have hmul := (hasDerivAt_const t (1 / 2 : ℝ)).add (hsin.const_mul (c₀ * Real.exp (-x 0)))
        refine hmul.congr_deriv ?_
        ring
      have hdt : deriv (fun s ↦ remarkIIDriftWaveU k x s) t =
          c₀ * Real.exp (-x 0) * (ω₀ * Real.cos (k * x 0 + ω₀ * t)) := by
        rw [show (fun s ↦ remarkIIDriftWaveU k x s) = fun s ↦ h s (x 0) from funext (h_eq x)]
        exact h_time_d.deriv
      have h1_d : ∀ r : ℝ, HasDerivAt (h t)
          (c₀ * Real.exp (-r) * (-Real.sin (k * r + ω₀ * t) +
            k * Real.cos (k * r + ω₀ * t))) r := fun r ↦ by
        have he : HasDerivAt (fun s ↦ Real.exp (-s)) (-Real.exp (-r)) r := by
          simpa using (hasDerivAt_id' r).neg.exp
        have harg : HasDerivAt (fun s ↦ k * s + ω₀ * t) k r :=
          (((hasDerivAt_id r).const_mul k).add_const (ω₀ * t)).congr_deriv (mul_one k)
        have hs : HasDerivAt (fun s ↦ Real.sin (k * s + ω₀ * t))
            (Real.cos (k * r + ω₀ * t) * k) r := harg.sin
        have hp := (hasDerivAt_const r (1 / 2 : ℝ)).add ((he.const_mul c₀).mul hs)
        refine hp.congr_deriv ?_
        ring
      have hd1_fn : deriv (h t) = fun r ↦
          c₀ * Real.exp (-r) * (-Real.sin (k * r + ω₀ * t) +
            k * Real.cos (k * r + ω₀ * t)) := funext fun r ↦ (h1_d r).deriv
      have h2_d : HasDerivAt (deriv (h t))
          (c₀ * Real.exp (-x 0) * ((1 - k ^ 2) * Real.sin (k * x 0 + ω₀ * t) -
            2 * k * Real.cos (k * x 0 + ω₀ * t))) (x 0) := by
        rw [hd1_fn]
        have he : HasDerivAt (fun r ↦ Real.exp (-r)) (-Real.exp (-x 0)) (x 0) := by
          simpa using (hasDerivAt_id' (x 0)).neg.exp
        have harg : HasDerivAt (fun r ↦ k * r + ω₀ * t) k (x 0) :=
          (((hasDerivAt_id (x 0)).const_mul k).add_const (ω₀ * t)).congr_deriv (mul_one k)
        have hs : HasDerivAt (fun r ↦ Real.sin (k * r + ω₀ * t))
            (Real.cos (k * x 0 + ω₀ * t) * k) (x 0) := harg.sin
        have hc : HasDerivAt (fun r ↦ Real.cos (k * r + ω₀ * t))
            (-Real.sin (k * x 0 + ω₀ * t) * k) (x 0) := harg.cos
        have hlin : HasDerivAt (fun r ↦ -Real.sin (k * r + ω₀ * t) + k * Real.cos (k * r + ω₀ * t))
            (-(Real.cos (k * x 0 + ω₀ * t) * k) + k * (-Real.sin (k * x 0 + ω₀ * t) * k))
            (x 0) := hs.neg.add (hc.const_mul k)
        have hp := (he.const_mul c₀).mul hlin
        refine hp.congr_deriv ?_
        ring
      have hcd_h : ContDiff ℝ 2 (h t) :=
        contDiff_const.add ((contDiff_const.mul (Real.contDiff_exp.comp contDiff_neg)).mul
          (Real.contDiff_sin.comp ((contDiff_const.mul contDiff_id).add contDiff_const)))
      have hcomp := laplaceBeltrami_comp (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
        isOpen_univ hcd_h.contDiffOn (coord0_contDiff.contMDiff.of_le (by simp))
        (fun _ ↦ Set.mem_univ _) x
      have hlap_u : laplaceBeltrami 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
          (fun y ↦ remarkIIDriftWaveU k y t) x =
          deriv (deriv (h t)) (x 0) := by
        rw [show (fun y ↦ remarkIIDriftWaveU k y t) =
            h t ∘ fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 from funext fun y ↦ h_eq y t,
          hcomp, laplaceBeltrami_coord0, mul_zero, zero_add, norm_mgradient_coord0, one_pow,
          mul_one]
      have hgrad_u : mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
          (fun y ↦ remarkIIDriftWaveU k y t) x =
          deriv (h t) (x 0) • mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
            (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) x := by
        rw [show (fun y ↦ remarkIIDriftWaveU k y t) =
            h t ∘ fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 from funext fun y ↦ h_eq y t]
        exact mgradient_comp_hasDerivAt (h1_d (x 0)).differentiableAt.hasDerivAt
          (coord0_contDiff.contMDiff.mdifferentiableAt (by simp))
      have hip : inner ℝ (mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) φ x)
          (mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (fun y ↦ remarkIIDriftWaveU k y t) x) =
          A * deriv (h t) (x 0) := by
        have h1 : (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) = fun y ↦ 1 * y 0 := by ext y; ring
        rw [hgrad_u, real_inner_smul_right]
        dsimp only [φ]
        rw [mgradient_coord0_mul A x, h1, mgradient_coord0_mul 1 x,
          inner_tangentSpace_vectorSpace]
        simp only [NormedSpace.fromTangentSpace, ContinuousLinearEquiv.apply_symm_apply]
        rw [EuclideanSpace.inner_single_left]
        simp [mul_comm]
      rw [hdt, weightedLaplacian_def, hlap_u, hip, (h1_d (x 0)).deriv, h2_d.deriv]
      dsimp only [A, ω₀]
      ring
  have hu00 : remarkIIDriftWaveU k 0 0 = 1 / 2 := by
    rw [remarkIIDriftWaveU_apply]
    simp
  have hgrad00 :
      ‖mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (fun y ↦ remarkIIDriftWaveU k y 0) 0‖ /
        remarkIIDriftWaveU k 0 0 = |k| / (2 * Real.exp 1) := by
    have h1_d0 : HasDerivAt (h 0) (c₀ * k) 0 := by
      have he : HasDerivAt (fun r ↦ Real.exp (-r)) (-Real.exp (-0)) 0 := by
        simpa using (hasDerivAt_id' (0 : ℝ)).neg.exp
      have harg : HasDerivAt (fun r ↦ k * r + ω₀ * 0) k 0 :=
        (((hasDerivAt_id (0 : ℝ)).const_mul k).add_const (ω₀ * 0)).congr_deriv (mul_one k)
      have hs : HasDerivAt (fun r ↦ Real.sin (k * r + ω₀ * 0))
          (Real.cos (k * 0 + ω₀ * 0) * k) 0 := harg.sin
      have hp := (hasDerivAt_const (0 : ℝ) (1 / 2 : ℝ)).add ((he.const_mul c₀).mul hs)
      refine hp.congr_deriv ?_
      simp
    have hgu0 : mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (fun y ↦ remarkIIDriftWaveU k y 0) 0 =
        (c₀ * k) • mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
          (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) 0 := by
      rw [show (fun y ↦ remarkIIDriftWaveU k y 0) =
          h 0 ∘ fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 from funext fun y ↦ h_eq y 0]
      exact mgradient_comp_hasDerivAt h1_d0
        (coord0_contDiff.contMDiff.mdifferentiableAt (by simp))
    rw [hgu0, norm_smul, norm_mgradient_coord0, mul_one, Real.norm_eq_abs, abs_mul,
      abs_of_pos hc₀_pos, hu00]
    dsimp only [c₀]
    ring
  exact ⟨hφ_sm, hRic, hsol, hbd, hu00, hgrad00⟩

/-- **Failure of a uniform `Ric_∞(L) ≥ -K` gradient bound without controlling `‖∇φ‖`**:
for every constant `C : ℝ`, there exist a smooth potential `φ` on `ℝ²` with `Ric_∞(L) ≥ 0` and
a positive smooth solution `u` to `u_t = Δ_φ u` on `Q_{1,1}` with `1 ≤ 1 - log u` and `u ≤ 1`
everywhere on `Q_{1,1}`, such that `‖∇u(0, 0)‖ / (u(0, 0) * (1 - log u(0, 0))) > C`. -/
theorem remark_ii_requires_drift_bound (C : ℝ) :
    ∃ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (u : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ),
      ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ) ∞ φ ∧
      (∀ (x : EuclideanSpace ℝ (Fin 2)) (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x),
        0 ≤ bakryEmeryRicci 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) φ x v v) ∧
      IsNonlinearDiffusionSol 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) φ 0 0 0 0 1 1 u ∧
      (∀ p ∈ parabolicCylinder (0 : EuclideanSpace ℝ (Fin 2)) 0 1 1,
        1 ≤ 1 - Real.log (u p.1 p.2) ∧ u p.1 p.2 ≤ 1) ∧
      C < ‖mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (fun y ↦ u y 0) 0‖ /
        (u 0 0 * (1 - Real.log (u 0 0))) := by
  let k : ℝ := (max C 0 + 1) * (4 * Real.exp 1)
  have hk_pos : 0 < k := by positivity
  obtain ⟨hφ_sm, hRic, hsol, hbd, hu00, hgrad00⟩ := remark_ii_drift_heat_counterexample k
  refine ⟨fun x ↦ (k ^ 2 - 1) * x 0, remarkIIDriftWaveU k, hφ_sm, hRic, hsol, ?_, ?_⟩
  · intro p hp
    rcases hbd p hp with ⟨hp1, hp2⟩
    have hpos : 0 < remarkIIDriftWaveU k p.1 p.2 := by linarith
    have hle1 : remarkIIDriftWaveU k p.1 p.2 ≤ 1 := by linarith
    exact ⟨by linarith [Real.log_nonpos hpos.le hle1], hle1⟩
  · have hlog2_lt : Real.log 2 < 1 := by
      calc Real.log 2 < Real.log (Real.exp 1) :=
            Real.log_lt_log (by norm_num) (by linarith [Real.add_one_lt_exp (one_ne_zero)])
        _ = 1 := Real.log_exp 1
    have hden_pos : 0 < 1 - Real.log (remarkIIDriftWaveU k 0 0) := by
      rw [hu00, Real.log_div one_ne_zero (by norm_num), Real.log_one, zero_sub, sub_neg_eq_add]
      linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
    have hden_lt : 1 - Real.log (remarkIIDriftWaveU k 0 0) < 2 := by
      rw [hu00, Real.log_div one_ne_zero (by norm_num), Real.log_one, zero_sub, sub_neg_eq_add]
      linarith
    have hdiv_eq :
        ‖mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (fun y ↦ remarkIIDriftWaveU k y 0) 0‖ /
            (remarkIIDriftWaveU k 0 0 * (1 - Real.log (remarkIIDriftWaveU k 0 0))) =
          (|k| / (2 * Real.exp 1)) / (1 - Real.log (remarkIIDriftWaveU k 0 0)) := by
      rw [← hgrad00, div_div]
    have hk_half : max C 0 < (|k| / (2 * Real.exp 1)) / 2 := by
      rw [abs_of_pos hk_pos]
      dsimp only [k]
      have hexp_ne : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
      have heq : (max C 0 + 1) * (4 * Real.exp 1) / (2 * Real.exp 1) / 2 = max C 0 + 1 := by
        field_simp [hexp_ne]; norm_num
      linarith
    have hstep : (|k| / (2 * Real.exp 1)) / 2 ≤
        (|k| / (2 * Real.exp 1)) / (1 - Real.log (remarkIIDriftWaveU k 0 0)) :=
      div_le_div_of_nonneg_left (by positivity) hden_pos hden_lt.le
    rw [hdiv_eq]
    exact lt_of_le_of_lt (le_max_left C 0) (hk_half.trans_le hstep)

end RemarkIISharpness

end Papers.arxiv_1003_2670

end
