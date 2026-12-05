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

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The Generalized Newton Algorithm

This module formalizes the generalized Newton algorithm based on graphical derivatives, its
solvability criterion via metric regularity, its local superlinear convergence under hypotheses
`(H1)` and `(H2)`, and its global Kantorovich-type convergence theorem (with the sign repair in
equation (3.6) and a concrete nonsmooth planar example) from Hoheisel, Kanzow, Mordukhovich, and
Phan (`arXiv:1009.0410v1`, Section 3) under standard Lean axioms.

## Main declarations

- **Generalized Newton equation and algorithm**:
  `Papers.arxiv_1009_0410.newtonDirSet`,
  `Papers.arxiv_1009_0410.IsGeneralizedNewtonSeq`,
  `Papers.arxiv_1009_0410.mem_newtonDirSet_iff_of_hasFDerivAt`.
- **Solvability and inverse-secant formula**:
  `Papers.arxiv_1009_0410.newtonDirSet_eq_inv_secant`,
  `Papers.arxiv_1009_0410.exists_closedBall_nonempty_newtonDirSet`,
  `Papers.arxiv_1009_0410.exists_closedBall_nonempty_newtonDirSet_of_ker_coderivative`.
- **Local superlinear convergence**:
  `Papers.arxiv_1009_0410.SatisfiesH1`,
  `Papers.arxiv_1009_0410.SatisfiesH2`,
  `Papers.arxiv_1009_0410.satisfiesH2_iff_exists_isLittleO`,
  `Papers.arxiv_1009_0410.local_superlinear_convergence`,
  `Papers.arxiv_1009_0410.local_superlinear_convergence_ratio`.
- **Global Kantorovich convergence and sign refutation**:
  `Papers.arxiv_1009_0410.IsMetricallyRegularOnWith`,
  `Papers.arxiv_1009_0410.IsUniformlyGraphicalZeroAtOriginOn`,
  `Papers.arxiv_1009_0410.not_kantorovich_literal_minus_sign_on_id`,
  `Papers.arxiv_1009_0410.not_kantorovich_literal_minus_sign`,
  `Papers.arxiv_1009_0410.kantorovich_global_convergence`.
- **Concrete nonsmooth global-convergence example**:
  `Papers.arxiv_1009_0410.planarPiecewiseShearMap`,
  `Papers.arxiv_1009_0410.not_differentiableAt_planarPiecewiseShearMap_zero`,
  `Papers.arxiv_1009_0410.planarPiecewiseShearMap_kantorovich_hypotheses`,
  `Papers.arxiv_1009_0410.planarPiecewiseShearMap_global_convergence`.

## Source correspondence

Anchored to `hkmp10.tex` (Section 3, lines 557–879):
- Equation (3.1) and `Algorithm 3.1`:
  `newtonDirSet`, `IsGeneralizedNewtonSeq`, `isGeneralizedNewtonSeq_iff_exists_dir`,
  `mem_newtonDirSet_iff_of_hasFDerivAt`.
- `Proposition 3.2` and equations (3.2), (3.3):
  `newtonDirSet_eq_inv_secant`, `exists_closedBall_nonempty_newtonDirSet`,
  `exists_closedBall_nonempty_newtonDirSet_of_ker_coderivative`.
- Assumptions `(H1)`, `(H2)` and `Theorem 3.3`:
  `SatisfiesH1`, `SatisfiesH2`, `satisfiesH2_iff_exists_isLittleO`,
  `local_superlinear_convergence`, `local_superlinear_convergence_ratio`.
- `Theorem 3.4` and equations (3.4), (3.5), (3.6), (3.7):
  `IsMetricallyRegularOnWith`, `IsUniformlyGraphicalZeroAtOriginOn`,
  `not_kantorovich_literal_minus_sign_on_id`, `not_kantorovich_literal_minus_sign`,
  `kantorovich_global_convergence`, `planarPiecewiseShearMap_kantorovich_hypotheses`,
  `planarPiecewiseShearMap_global_convergence`.

## Formalization Notes

- **Theorem 3.4, inequality (3.6) (`arXiv:1009.0410v1`, Section 3.3, line 808)**: The compiled
  preprint writes the remainder estimate as $\|H(x) - H(y) - v\| \le \alpha \|x - y\|$ whenever
  $v \in DH(x)(y - x)$, with $-v$ instead of $+v$. For a smooth map with $H'(x) = A$, $v =
  A(y - x)$ approximates $H(y) - H(x)$, so $H(x) - H(y) + v = H(x) - H(y) + A(y - x)$ is the
  remainder; even for the identity map $H = \mathrm{id}$ with $\mu = 1$ and $\alpha \in (0, 1)$,
  the literal $-v$ expression evaluates to $2\|x - y\| > \alpha\|x - y\|$
  (`not_kantorovich_literal_minus_sign_on_id`), and in fact the literal $-v$ bound is
  incompatible with continuous metric regularity and uniform zero-direction convergence on any
  nontrivial finite-dimensional normed space (`not_kantorovich_literal_minus_sign`). Replacing
  $-v$ with $+v$ (matching the proof at line 840) restores soundness and yields the full global
  convergence theorem and error estimate (`kantorovich_global_convergence`), inhabited by the
  nonsmooth planar map `planarPiecewiseShearMap`.
-/

public section

open Filter Set Asymptotics
open scoped Topology Pointwise NNReal

namespace Papers.arxiv_1009_0410

/-! ### Part 1: Generalized Newton Equation and Algorithm -/

section Algorithm

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Solution set `S(x)` to the generalized Newton equation `-H x ∈ D H(x)(d)` at `x : E`. -/
def newtonDirSet (H : E → F) (x : E) : Set E :=
  {d : E | -H x ∈ VariationalAnalysis.graphicalDeriv (fun u ↦ {H u}) x (H x) d}

/-- Definitional unfolding of `newtonDirSet`. -/
theorem newtonDirSet_def (H : E → F) (x : E) :
    newtonDirSet H x =
      {d : E | -H x ∈ VariationalAnalysis.graphicalDeriv (fun u ↦ {H u}) x (H x) d} := by rfl

/-- Membership characterization for `newtonDirSet`. -/
@[simp, grind =]
theorem mem_newtonDirSet_iff {H : E → F} {x d : E} :
    d ∈ newtonDirSet H x ↔
      -H x ∈ VariationalAnalysis.graphicalDeriv (fun u ↦ {H u}) x (H x) d := Iff.rfl

/-- An infinite sequence `xSeq : ℕ → E` is a generalized Newton sequence for `H` if every step
`xSeq (k + 1) - xSeq k` solves the generalized Newton equation at `xSeq k`. -/
def IsGeneralizedNewtonSeq (H : E → F) (xSeq : ℕ → E) : Prop :=
  ∀ k : ℕ, xSeq (k + 1) - xSeq k ∈ newtonDirSet H (xSeq k)

/-- Definitional unfolding of `IsGeneralizedNewtonSeq`. -/
theorem isGeneralizedNewtonSeq_def (H : E → F) (xSeq : ℕ → E) :
    IsGeneralizedNewtonSeq H xSeq =
      (∀ k : ℕ, xSeq (k + 1) - xSeq k ∈ newtonDirSet H (xSeq k)) := by rfl

/-- Characterization of `IsGeneralizedNewtonSeq`. -/
@[simp, grind =]
theorem isGeneralizedNewtonSeq_iff {H : E → F} {xSeq : ℕ → E} :
    IsGeneralizedNewtonSeq H xSeq ↔
      ∀ k : ℕ, xSeq (k + 1) - xSeq k ∈ newtonDirSet H (xSeq k) := Iff.rfl

/-- Equivalence between `IsGeneralizedNewtonSeq` and the existence of step directions
`dSeq k ∈ newtonDirSet H (xSeq k)` with `xSeq (k + 1) = xSeq k + dSeq k`. -/
theorem isGeneralizedNewtonSeq_iff_exists_dir {H : E → F} {xSeq : ℕ → E} :
    IsGeneralizedNewtonSeq H xSeq ↔ ∃ dSeq : ℕ → E,
      ∀ k : ℕ, dSeq k ∈ newtonDirSet H (xSeq k) ∧ xSeq (k + 1) = xSeq k + dSeq k :=
  ⟨fun h ↦ ⟨fun k ↦ xSeq (k + 1) - xSeq k, fun k ↦ ⟨h k, (add_sub_cancel (xSeq k) _).symm⟩⟩,
    fun ⟨dSeq, hd⟩ k ↦ by
      rw [(hd k).2, add_sub_cancel_left]
      exact (hd k).1⟩

/-- Smooth reduction: when `H` is Fréchet differentiable at `x` with derivative `L`,
`d ∈ newtonDirSet H x` if and only if `L d = -H x`. -/
theorem mem_newtonDirSet_iff_of_hasFDerivAt {H : E → F} {L : E →L[ℝ] F} {x d : E}
    (hH : HasFDerivAt H L x) :
    d ∈ newtonDirSet H x ↔ L d = -H x := by
  rw [mem_newtonDirSet_iff, graphicalDeriv_singleton_eq_of_hasFDerivAt hH d, mem_singleton_iff,
    eq_comm]

end Algorithm

/-! ### Part 2: Solvability of the Generalized Newton Equation -/

section Solvability

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Unconditional inverse-secant representation of the solution set `newtonDirSet H x`:
`d ∈ newtonDirSet H x` if and only if there exist `t_k > 0`, `t_k → 0`, `h_k → -H x`, and
`u_k` with `H (u_k) = H x + t_k • h_k` such that `t_k⁻¹ • (u_k - x) → d`. -/
theorem newtonDirSet_eq_inv_secant (H : E → F) (x : E) :
    newtonDirSet H x =
      {d : E | ∃ (tSeq : ℕ → ℝ) (hSeq : ℕ → F) (uSeq : ℕ → E),
        (∀ k, 0 < tSeq k) ∧ Tendsto tSeq atTop (𝓝 0) ∧ Tendsto hSeq atTop (𝓝 (-H x)) ∧
          (∀ k, H (uSeq k) = H x + tSeq k • hSeq k) ∧
          Tendsto (fun k ↦ (tSeq k)⁻¹ • (uSeq k - x)) atTop (𝓝 d)} := by
  ext d
  change -H x ∈ VariationalAnalysis.graphicalDeriv (fun u ↦ {H u}) x (H x) d ↔ _
  have hinv : d ∈ SetValuedMap.inv
      (VariationalAnalysis.graphicalDeriv (fun u ↦ {H u}) x (H x)) (-H x) ↔
      -H x ∈ VariationalAnalysis.graphicalDeriv (fun u ↦ {H u}) x (H x) d := Iff.rfl
  rw [← hinv, inv_graphicalDeriv_eq, mem_graphicalDeriv_iff_secant]
  constructor
  · rintro ⟨tSeq, hSeq, uSeq, htPos, htLim, hhLim, huMem, hdLim⟩
    refine ⟨tSeq, hSeq, uSeq, htPos, htLim, hhLim, fun k ↦ ?_, hdLim⟩
    exact (mem_singleton_iff.mp (huMem k)).symm
  · rintro ⟨tSeq, hSeq, uSeq, htPos, htLim, hhLim, huEq, hdLim⟩
    refine ⟨tSeq, hSeq, uSeq, htPos, htLim, hhLim, fun k ↦ ?_, hdLim⟩
    exact mem_singleton_iff.mpr (huEq k).symm

/-- Solvability of the generalized Newton equation near a metrically regular point where `H` is
continuous (in proper domain spaces `E`, in particular finite-dimensional real normed spaces). -/
theorem exists_closedBall_nonempty_newtonDirSet [ProperSpace E]
    {H : E → F} {xBar : E} (hCont : ContinuousAt H xBar)
    (hReg : VariationalAnalysis.IsMetricallyRegularAt H xBar) :
    ∃ ε > (0 : ℝ), ∀ x ∈ Metric.closedBall xBar ε, (newtonDirSet H x).Nonempty := by
  obtain ⟨μ, hμPos, U, hU, V, hV, hMR⟩ := hReg
  obtain ⟨δ, hδPos, hδBall⟩ := Metric.mem_nhds_iff.mp hV
  have hPre : H ⁻¹' Metric.ball (H xBar) δ ∈ 𝓝 xBar :=
    hCont.preimage_mem_nhds (Metric.ball_mem_nhds (H xBar) hδPos)
  obtain ⟨r, hrPos, hrSub⟩ := Metric.mem_nhds_iff.mp (inter_mem hU hPre)
  refine ⟨r / 2, half_pos hrPos, fun x hx ↦ ?_⟩
  have hxMem : x ∈ U ∩ H ⁻¹' Metric.ball (H xBar) δ := hrSub <| Metric.mem_ball.mpr <|
    (Metric.mem_closedBall.mp hx).trans_lt (half_lt_self hrPos)
  obtain ⟨hxU, hHxBall⟩ := hxMem
  have hDistHx : dist (H x) (H xBar) < δ := Metric.mem_ball.mp hHxBall
  let ρ : ℝ := δ - dist (H x) (H xBar)
  have hρPos : 0 < ρ := sub_pos.mpr hDistHx
  let tSeq : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have htPos : ∀ k, 0 < tSeq k := fun _ ↦ by positivity
  have htLim : Tendsto tSeq atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have htEv : ∀ᶠ k : ℕ in atTop, tSeq k * ‖-H x‖ < ρ := by
    have hmul : Tendsto (fun k ↦ tSeq k * ‖-H x‖) atTop (𝓝 0) := by
      simpa [zero_mul] using htLim.mul_const ‖-H x‖
    exact hmul.eventually (Iio_mem_nhds hρPos)
  obtain ⟨N, hN⟩ := eventually_atTop.mp htEv
  let t' : ℕ → ℝ := fun k ↦ tSeq (k + N)
  have ht'Pos : ∀ k, 0 < t' k := fun k ↦ htPos (k + N)
  have ht'Lim : Tendsto t' atTop (𝓝 0) := htLim.comp (tendsto_add_atTop_nat N)
  have hyV : ∀ k : ℕ, H x + t' k • (-H x) ∈ V := fun k ↦ hδBall <| Metric.mem_ball.mpr <|
    calc dist (H x + t' k • (-H x)) (H xBar)
        ≤ dist (H x + t' k • (-H x)) (H x) + dist (H x) (H xBar) := dist_triangle _ _ _
      _ = t' k * ‖-H x‖ + dist (H x) (H xBar) := by
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (ht'Pos k).le]
      _ < ρ + dist (H x) (H xBar) :=
          add_lt_add_of_lt_of_le (hN (k + N) (Nat.le_add_left N k)) le_rfl
      _ = δ := sub_add_cancel _ _
  choose uSeq huEq huBound using fun k : ℕ ↦ hMR x hxU (H x + t' k • (-H x)) (hyV k)
  let qSeq : ℕ → E := fun k ↦ (t' k)⁻¹ • (uSeq k - x)
  have hqBall : ∀ k : ℕ, qSeq k ∈ Metric.closedBall (0 : E) (μ * ‖H x‖) := fun k ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (ht'Pos k).le)]
    have hle : ‖uSeq k - x‖ ≤ μ * (t' k * ‖H x‖) := by
      have h1 := huBound k
      rwa [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (ht'Pos k).le, norm_neg] at h1
    calc (t' k)⁻¹ * ‖uSeq k - x‖ ≤ (t' k)⁻¹ * (μ * (t' k * ‖H x‖)) :=
          mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (ht'Pos k).le)
      _ = μ * ‖H x‖ := by field_simp [(ht'Pos k).ne']
  obtain ⟨d, -, φ, hφ, hdLim⟩ := (isCompact_closedBall (0 : E) (μ * ‖H x‖)).isSeqCompact hqBall
  refine ⟨d, ?_⟩
  rw [newtonDirSet_eq_inv_secant]
  exact ⟨t' ∘ φ, fun _ ↦ -H x, uSeq ∘ φ, fun k ↦ ht'Pos (φ k), ht'Lim.comp hφ.tendsto_atTop,
    tendsto_const_nhds, fun k ↦ huEq (φ k), hdLim⟩

/-- Finite-dimensional inner-product coderivative criterion corollary for solvability of the
generalized Newton equation on a neighborhood of `xBar`. -/
theorem exists_closedBall_nonempty_newtonDirSet_of_ker_coderivative
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [FiniteDimensional ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [FiniteDimensional ℝ H₂]
    {H : H₁ → H₂} (hCont : Continuous H) {xBar : H₁}
    (hKer : ∀ z : H₂,
      (0 : H₁) ∈ VariationalAnalysis.innerLimitingCoderivative (fun x ↦ {H x}) xBar (H xBar) z →
        z = 0) :
    ∃ ε > (0 : ℝ), ∀ x ∈ Metric.closedBall xBar ε, (newtonDirSet H x).Nonempty :=
  exists_closedBall_nonempty_newtonDirSet hCont.continuousAt
    ((isMetricallyRegularAt_iff_ker_coderivative_eq_zero hCont xBar).mpr hKer)

end Solvability

/-! ### Part 3: Assumptions (H1), (H2), and Local Superlinear Convergence -/

section LocalConvergence

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Local convergence hypothesis `(H1)` for `H : E → F` at `xBar`: there exist `C > 0`,
neighborhoods `U ∈ 𝓝 xBar` and `V ∈ 𝓝 (0 : E)`, and a remainder `rem =o[𝓝 xBar] (· - xBar)`
such that for all `x ∈ U`, `z ∈ V`, and `d ∈ newtonDirSet H x`, there is
`w ∈ restrGraphicalDeriv (fun u ↦ {H u}) x (H x) z` satisfying
`C * ‖d - z‖ ≤ ‖w + H x‖ + rem x`. -/
def SatisfiesH1 (H : E → F) (xBar : E) : Prop :=
  ∃ C > (0 : ℝ), ∃ U ∈ 𝓝 xBar, ∃ V ∈ 𝓝 (0 : E), ∃ rem : E → ℝ,
    rem =o[𝓝 xBar] (fun x ↦ x - xBar) ∧
    ∀ x ∈ U, ∀ z ∈ V, ∀ d ∈ newtonDirSet H x,
      ∃ w ∈ restrGraphicalDeriv (fun u ↦ {H u}) x (H x) z, C * ‖d - z‖ ≤ ‖w + H x‖ + rem x

/-- Definitional unfolding of `SatisfiesH1`. -/
theorem satisfiesH1_def (H : E → F) (xBar : E) :
    SatisfiesH1 H xBar =
      (∃ C > (0 : ℝ), ∃ U ∈ 𝓝 xBar, ∃ V ∈ 𝓝 (0 : E), ∃ rem : E → ℝ,
        rem =o[𝓝 xBar] (fun x ↦ x - xBar) ∧
        ∀ x ∈ U, ∀ z ∈ V, ∀ d ∈ newtonDirSet H x,
          ∃ w ∈ restrGraphicalDeriv (fun u ↦ {H u}) x (H x) z,
            C * ‖d - z‖ ≤ ‖w + H x‖ + rem x) := by rfl

/-- Logical characterization of `SatisfiesH1`. -/
@[simp, grind =]
theorem satisfiesH1_iff {H : E → F} {xBar : E} :
    SatisfiesH1 H xBar ↔
      ∃ C > (0 : ℝ), ∃ U ∈ 𝓝 xBar, ∃ V ∈ 𝓝 (0 : E), ∃ rem : E → ℝ,
        rem =o[𝓝 xBar] (fun x ↦ x - xBar) ∧
        ∀ x ∈ U, ∀ z ∈ V, ∀ d ∈ newtonDirSet H x,
          ∃ w ∈ restrGraphicalDeriv (fun u ↦ {H u}) x (H x) z,
            C * ‖d - z‖ ≤ ‖w + H x‖ + rem x := Iff.rfl

/-- Local convergence hypothesis `(H2)` for `H : E → F` at `xBar`:
`‖H x - H xBar + v‖ = o(‖x - xBar‖)` uniformly over
`v ∈ restrGraphicalDeriv (fun u ↦ {H u}) x (H x) (xBar - x)` as `x → xBar`. -/
def SatisfiesH2 (H : E → F) (xBar : E) : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ x in 𝓝 xBar,
    ∀ v ∈ restrGraphicalDeriv (fun u ↦ {H u}) x (H x) (xBar - x),
      ‖H x - H xBar + v‖ ≤ ε * ‖x - xBar‖

/-- Definitional unfolding of `SatisfiesH2`. -/
theorem satisfiesH2_def (H : E → F) (xBar : E) :
    SatisfiesH2 H xBar =
      (∀ ε > (0 : ℝ), ∀ᶠ x in 𝓝 xBar,
        ∀ v ∈ restrGraphicalDeriv (fun u ↦ {H u}) x (H x) (xBar - x),
          ‖H x - H xBar + v‖ ≤ ε * ‖x - xBar‖) := by rfl

/-- Logical characterization of `SatisfiesH2`. -/
@[simp, grind =]
theorem satisfiesH2_iff {H : E → F} {xBar : E} :
    SatisfiesH2 H xBar ↔
      ∀ ε > (0 : ℝ), ∀ᶠ x in 𝓝 xBar,
        ∀ v ∈ restrGraphicalDeriv (fun u ↦ {H u}) x (H x) (xBar - x),
          ‖H x - H xBar + v‖ ≤ ε * ‖x - xBar‖ := Iff.rfl

/-- Equivalence between `SatisfiesH2` and the existence of a uniform `o(‖x - xBar‖)` bound
function `rem` dominating `‖H x - H xBar + v‖` on a neighborhood of `xBar`. -/
theorem satisfiesH2_iff_exists_isLittleO {H : E → F} {xBar : E} :
    SatisfiesH2 H xBar ↔
      ∃ U ∈ 𝓝 xBar, ∃ rem : E → ℝ, rem =o[𝓝 xBar] (fun x ↦ x - xBar) ∧
        ∀ x ∈ U, ∀ v ∈ restrGraphicalDeriv (fun u ↦ {H u}) x (H x) (xBar - x),
          ‖H x - H xBar + v‖ ≤ rem x := by
  classical
  constructor
  · intro hH2
    let S : E → Set ℝ := fun x ↦
      {‖H x - H xBar + v‖ | v ∈ restrGraphicalDeriv (fun u ↦ {H u}) x (H x) (xBar - x)} ∩
        Set.Iic (‖x - xBar‖)
    let rem : E → ℝ := fun x ↦ sSup (S x)
    let U : Set E := {x | ∀ v ∈ restrGraphicalDeriv (fun u ↦ {H u}) x (H x) (xBar - x),
      ‖H x - H xBar + v‖ ≤ 1 * ‖x - xBar‖}
    refine ⟨U, hH2 1 zero_lt_one, rem, Asymptotics.isLittleO_iff.mpr fun ε hε ↦ ?_,
      fun x hxU v hv ↦ le_csSup ⟨‖x - xBar‖, fun _ hy ↦ hy.2⟩
        ⟨⟨v, hv, rfl⟩, by simpa using hxU v hv⟩⟩
    let δ : ℝ := min ε 1
    filter_upwards [hH2 δ (lt_min hε zero_lt_one)] with x hxδ
    have hNonneg : 0 ≤ rem x := by
      dsimp only [rem]
      rcases Set.eq_empty_or_nonempty (S x) with hemp | ⟨y, ⟨⟨v, hv, rfl⟩, hyIic⟩⟩
      · simp [hemp]
      · exact (norm_nonneg _).trans (le_csSup ⟨‖x - xBar‖, fun _ hy ↦ hy.2⟩ ⟨⟨v, hv, rfl⟩, hyIic⟩)
    have hLe : rem x ≤ δ * ‖x - xBar‖ := by
      dsimp only [rem]
      rcases Set.eq_empty_or_nonempty (S x) with hemp | hne
      · rw [hemp, Real.sSup_empty]; positivity
      · exact csSup_le hne fun y ⟨⟨v, hv, hyEq⟩, _⟩ ↦ by rw [← hyEq]; exact hxδ v hv
    rw [Real.norm_of_nonneg hNonneg]
    exact hLe.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _))
  · rintro ⟨U, hU, rem, hrem, hbound⟩ ε hε
    obtain ⟨r, hr, hrSub⟩ := Metric.mem_nhds_iff.mp hU
    filter_upwards [Metric.ball_mem_nhds xBar hr, hrem.bound hε] with x hxU hxrem v hv
    exact (hbound x (hrSub hxU) v hv).trans ((le_abs_self _).trans hxrem)

/-- Helper constructing an infinite generalized Newton sequence from a closed-ball
nonemptiness oracle. -/
private lemma exists_isGeneralizedNewtonSeq_of_closedBall {H : E → F} {xBar : E} {ε : ℝ}
    (hBall : ∀ x ∈ Metric.closedBall xBar ε, (newtonDirSet H x).Nonempty)
    (hStep : ∀ x ∈ Metric.closedBall xBar ε, ∀ d ∈ newtonDirSet H x,
      ‖x + d - xBar‖ ≤ (1 / 2 : ℝ) * ‖x - xBar‖)
    {x0 : E} (hx0 : x0 ∈ Metric.closedBall xBar ε) :
    ∃ xSeq : ℕ → E, xSeq 0 = x0 ∧ IsGeneralizedNewtonSeq H xSeq := by
  classical
  let next : {x : E // x ∈ Metric.closedBall xBar ε} → {x : E // x ∈ Metric.closedBall xBar ε} :=
    fun ⟨x, hx⟩ ↦ ⟨x + (hBall x hx).some, Metric.mem_closedBall.mpr <| by
      rw [dist_eq_norm]
      have hxNorm : ‖x - xBar‖ ≤ ε := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
      have hhalf := hStep x hx _ (hBall x hx).some_mem
      linarith [norm_nonneg (x - xBar)]⟩
  let seq : ℕ → {x : E // x ∈ Metric.closedBall xBar ε} :=
    Nat.rec ⟨x0, hx0⟩ (fun _ cur ↦ next cur)
  refine ⟨fun k ↦ (seq k).1, rfl, fun k ↦ ?_⟩
  change (next (seq k)).1 - (seq k).1 ∈ newtonDirSet H (seq k).1
  dsimp only [next]; rw [add_sub_cancel_left]
  exact (hBall (seq k).1 (seq k).2).some_mem

/-- **Local superlinear convergence of the generalized Newton method**:
if `H : E → F` (on a proper/finite-dimensional domain `E`) is continuous at `xBar`,
metrically regular at `xBar`, satisfies `H xBar = 0`, and satisfies `(H1)` and `(H2)`, then there
exists `ε > 0` such that on `Metric.closedBall xBar ε` the generalized Newton equation is
solvable, a trajectory `xSeq` with `xSeq 0 = x0` exists for every `x0 ∈ Metric.closedBall xBar ε`,
and every trajectory starting in `Metric.closedBall xBar ε` stays in `Metric.closedBall xBar ε`,
contracts by `1 / 2` per step, converges to `xBar`, and satisfies
`(fun k ↦ xSeq (k + 1) - xBar) =o[atTop] (fun k ↦ xSeq k - xBar)`. -/
theorem local_superlinear_convergence [ProperSpace E]
    {H : E → F} {xBar : E} (HxBar : H xBar = 0) (hCont : ContinuousAt H xBar)
    (hReg : VariationalAnalysis.IsMetricallyRegularAt H xBar)
    (hH1 : SatisfiesH1 H xBar) (hH2 : SatisfiesH2 H xBar) :
    ∃ ε > (0 : ℝ),
      (∀ x ∈ Metric.closedBall xBar ε, (newtonDirSet H x).Nonempty) ∧
      ∀ x0 ∈ Metric.closedBall xBar ε,
        (∃ xSeq : ℕ → E, xSeq 0 = x0 ∧ IsGeneralizedNewtonSeq H xSeq) ∧
        ∀ xSeq : ℕ → E, xSeq 0 = x0 → IsGeneralizedNewtonSeq H xSeq →
          (∀ k : ℕ, xSeq k ∈ Metric.closedBall xBar ε) ∧
          (∀ k : ℕ, ‖xSeq (k + 1) - xBar‖ ≤ (1 / 2 : ℝ) * ‖xSeq k - xBar‖) ∧
          Tendsto xSeq atTop (𝓝 xBar) ∧
          (fun k ↦ xSeq (k + 1) - xBar) =o[atTop] (fun k ↦ xSeq k - xBar) := by
  obtain ⟨ε₀, hε₀, hSolv₀⟩ := exists_closedBall_nonempty_newtonDirSet hCont hReg
  obtain ⟨C, hC, U, hU, V, hV, rem, hrem, hH1Bd⟩ := hH1
  obtain ⟨rU, hrU, hrUSub⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨rV, hrV, hrVSub⟩ := Metric.mem_nhds_iff.mp hV
  have hGoodNhds : (∀ᶠ x in 𝓝 xBar, ‖rem x‖ ≤ (C / 4) * ‖x - xBar‖ ∧
      ∀ v ∈ restrGraphicalDeriv (fun u ↦ {H u}) x (H x) (xBar - x),
        ‖H x - H xBar + v‖ ≤ (C / 4) * ‖x - xBar‖) :=
    (hrem.bound (by positivity)).and (hH2 (C / 4) (by positivity))
  obtain ⟨rG, hrG, hrGSub⟩ := Metric.mem_nhds_iff.mp hGoodNhds
  let ε : ℝ := min ε₀ (min (rU / 2) (min (rV / 2) (rG / 2)))
  have hεPos : 0 < ε := lt_min hε₀ (lt_min (half_pos hrU) (lt_min (half_pos hrV) (half_pos hrG)))
  have hBallSubε₀ : Metric.closedBall xBar ε ⊆ Metric.closedBall xBar ε₀ :=
    Metric.closedBall_subset_closedBall (min_le_left _ _)
  have hBallSubU : Metric.closedBall xBar ε ⊆ U := fun x hx ↦
    hrUSub <| Metric.mem_ball.mpr <| (Metric.mem_closedBall.mp hx).trans_lt <|
      (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hrU))
  have hSubBallV : ∀ x ∈ Metric.closedBall xBar ε, xBar - x ∈ V := fun x hx ↦ by
    apply hrVSub; rw [Metric.mem_ball, dist_zero_right, norm_sub_rev]
    have hxNorm : ‖x - xBar‖ ≤ ε := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
    exact hxNorm.trans_lt <| (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt
      ((min_le_left _ _).trans_lt (half_lt_self hrV)))
  have hBallSubG : ∀ x ∈ Metric.closedBall xBar ε,
      ‖rem x‖ ≤ (C / 4) * ‖x - xBar‖ ∧
        ∀ v ∈ restrGraphicalDeriv (fun u ↦ {H u}) x (H x) (xBar - x),
          ‖H x - H xBar + v‖ ≤ (C / 4) * ‖x - xBar‖ := fun x hx ↦
    hrGSub <| Metric.mem_ball.mpr <| (Metric.mem_closedBall.mp hx).trans_lt <|
      (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt
        ((min_le_right _ _).trans_lt (half_lt_self hrG)))
  have hStep : ∀ x ∈ Metric.closedBall xBar ε, ∀ d ∈ newtonDirSet H x,
      ‖x + d - xBar‖ ≤ (1 / 2 : ℝ) * ‖x - xBar‖ := fun x hx d hd ↦ by
    obtain ⟨w, hwMem, hwLe⟩ := hH1Bd x (hBallSubU hx) (xBar - x) (hSubBallV x hx) d hd
    obtain ⟨hremx, hH2x⟩ := hBallSubG x hx
    have hwH2 := hH2x w hwMem
    rw [HxBar, sub_zero] at hwH2
    have hCmul : C * ‖x + d - xBar‖ ≤ (C / 2) * ‖x - xBar‖ :=
      calc C * ‖x + d - xBar‖ = C * ‖d - (xBar - x)‖ := by
              rw [show x + d - xBar = d - (xBar - x) by abel]
        _ ≤ ‖w + H x‖ + rem x := hwLe
        _ ≤ ‖H x + w‖ + ‖rem x‖ := add_le_add (by rw [add_comm]) (le_abs_self _)
        _ ≤ (C / 4) * ‖x - xBar‖ + (C / 4) * ‖x - xBar‖ := add_le_add hwH2 hremx
        _ = (C / 2) * ‖x - xBar‖ := by ring
    exact (mul_le_mul_iff_right₀ hC).mp (by linarith [hCmul])
  refine ⟨ε, hεPos, fun x hx ↦ hSolv₀ x (hBallSubε₀ hx), fun x0 hx0 ↦
    ⟨exists_isGeneralizedNewtonSeq_of_closedBall (fun x hx ↦ hSolv₀ x (hBallSubε₀ hx)) hStep hx0,
      fun xSeq hx0Seq hNewt ↦ ?_⟩⟩
  have hInBall : ∀ k : ℕ, xSeq k ∈ Metric.closedBall xBar ε := fun k ↦ by
    induction k with
    | zero => simpa [hx0Seq] using hx0
    | succ k ih =>
      have hk : ‖xSeq (k + 1) - xBar‖ ≤ (1 / 2 : ℝ) * ‖xSeq k - xBar‖ := by
        simpa [add_sub_cancel] using hStep (xSeq k) ih (xSeq (k + 1) - xSeq k) (hNewt k)
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hkPrev : ‖xSeq k - xBar‖ ≤ ε := by simpa [Metric.mem_closedBall, dist_eq_norm] using ih
      linarith
  have hContract : ∀ k : ℕ, ‖xSeq (k + 1) - xBar‖ ≤ (1 / 2 : ℝ) * ‖xSeq k - xBar‖ := fun k ↦ by
    simpa [add_sub_cancel] using hStep (xSeq k) (hInBall k) (xSeq (k + 1) - xSeq k) (hNewt k)
  have hGeom : ∀ k : ℕ, ‖xSeq k - xBar‖ ≤ (1 / 2 : ℝ) ^ k * ‖x0 - xBar‖ := fun k ↦ by
    induction k with
    | zero => simp [hx0Seq]
    | succ k ih =>
      calc ‖xSeq (k + 1) - xBar‖ ≤ (1 / 2 : ℝ) * ‖xSeq k - xBar‖ := hContract k
        _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ k * ‖x0 - xBar‖) := by gcongr
        _ = (1 / 2 : ℝ) ^ (k + 1) * ‖x0 - xBar‖ := by ring
  have hTendsto : Tendsto xSeq atTop (𝓝 xBar) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) hGeom ?_
    have hPow :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)
    simpa [zero_mul] using hPow.mul_const ‖x0 - xBar‖
  have hLittleO : (fun k ↦ xSeq (k + 1) - xBar) =o[atTop] (fun k ↦ xSeq k - xBar) := by
    rw [Asymptotics.isLittleO_iff]
    intro η hη
    have hSubTendsto : Tendsto (fun k ↦ xBar - xSeq k) atTop (𝓝 0) := by
      simpa [sub_self] using (tendsto_const_nhds (x := xBar)).sub hTendsto
    filter_upwards [hTendsto.eventually (hH2 (C * η / 2) (by positivity)),
      hTendsto.eventually (hrem.bound (by positivity : 0 < C * η / 2)),
      hTendsto.eventually hU, hSubTendsto.eventually hV] with k hkH2 hkRem hkU hkV
    obtain ⟨w, hwMem, hwLe⟩ := hH1Bd (xSeq k) hkU (xBar - xSeq k) hkV
      (xSeq (k + 1) - xSeq k) (hNewt k)
    have hkH2w := hkH2 w hwMem
    rw [HxBar, sub_zero] at hkH2w
    have hCmul : C * ‖xSeq (k + 1) - xBar‖ ≤ C * η * ‖xSeq k - xBar‖ :=
      calc C * ‖xSeq (k + 1) - xBar‖
            = C * ‖(xSeq (k + 1) - xSeq k) - (xBar - xSeq k)‖ := by
              rw [show xSeq (k + 1) - xBar = (xSeq (k + 1) - xSeq k) - (xBar - xSeq k) by abel]
        _ ≤ ‖w + H (xSeq k)‖ + rem (xSeq k) := hwLe
        _ ≤ ‖H (xSeq k) + w‖ + ‖rem (xSeq k)‖ := add_le_add (by rw [add_comm]) (le_abs_self _)
        _ ≤ (C * η / 2) * ‖xSeq k - xBar‖ + (C * η / 2) * ‖xSeq k - xBar‖ :=
            add_le_add hkH2w hkRem
        _ = C * η * ‖xSeq k - xBar‖ := by ring
    exact (mul_le_mul_iff_right₀ hC).mp (by linarith [hCmul])
  exact ⟨hInBall, hContract, hTendsto, hLittleO⟩

end LocalConvergence

/-- Superlinear ratio limit corollary of `local_superlinear_convergence`:
for any sequence satisfying `(fun k ↦ xSeq (k + 1) - xBar) =o[atTop] (fun k ↦ xSeq k - xBar)`,
the step-to-error norm ratio `‖xSeq (k + 1) - xBar‖ / ‖xSeq k - xBar‖` converges to `0`. -/
theorem local_superlinear_convergence_ratio {E : Type*} [NormedAddCommGroup E]
    {xSeq : ℕ → E} {xBar : E}
    (h : (fun k ↦ xSeq (k + 1) - xBar) =o[atTop] (fun k ↦ xSeq k - xBar)) :
    Tendsto (fun k ↦ ‖xSeq (k + 1) - xBar‖ / ‖xSeq k - xBar‖) atTop (𝓝 0) :=
  h.norm_norm.tendsto_div_nhds_zero

/-! ### Part 4: Global Kantorovich Convergence and Sign Refutation -/

section MetricRegularityOn

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- Uniform metric regularity on a set `Ω` with uniform modulus `μ > 0`: `H` is metrically
regular around every `xBar ∈ Ω` with the same modulus `μ`. -/
def IsMetricallyRegularOnWith (H : E → F) (Ω : Set E) (μ : ℝ) : Prop :=
  0 < μ ∧ ∀ xBar ∈ Ω, ∃ U ∈ 𝓝 xBar, ∃ V ∈ 𝓝 (H xBar),
    ∀ x ∈ U, ∀ y ∈ V, ∃ z : E, H z = y ∧ ‖z - x‖ ≤ μ * ‖y - H x‖

/-- Definitional unfolding of `IsMetricallyRegularOnWith`. -/
theorem isMetricallyRegularOnWith_def (H : E → F) (Ω : Set E) (μ : ℝ) :
    IsMetricallyRegularOnWith H Ω μ =
      (0 < μ ∧ ∀ xBar ∈ Ω, ∃ U ∈ 𝓝 xBar, ∃ V ∈ 𝓝 (H xBar),
        ∀ x ∈ U, ∀ y ∈ V, ∃ z : E, H z = y ∧ ‖z - x‖ ≤ μ * ‖y - H x‖) := by rfl

/-- Logical characterization of `IsMetricallyRegularOnWith`. -/
@[simp, grind =]
theorem isMetricallyRegularOnWith_iff {H : E → F} {Ω : Set E} {μ : ℝ} :
    IsMetricallyRegularOnWith H Ω μ ↔
      0 < μ ∧ ∀ xBar ∈ Ω, ∃ U ∈ 𝓝 xBar, ∃ V ∈ 𝓝 (H xBar),
        ∀ x ∈ U, ∀ y ∈ V, ∃ z : E, H z = y ∧ ‖z - x‖ ≤ μ * ‖y - H x‖ := Iff.rfl

/-- `IsMetricallyRegularOnWith H Ω μ` implies pointwise `IsMetricallyRegularAt H xBar` at every
`xBar ∈ Ω`. -/
theorem IsMetricallyRegularOnWith.isMetricallyRegularAt {H : E → F} {Ω : Set E} {μ : ℝ}
    (hReg : IsMetricallyRegularOnWith H Ω μ) {xBar : E} (hx : xBar ∈ Ω) :
    VariationalAnalysis.IsMetricallyRegularAt H xBar :=
  let ⟨U, hU, V, hV, HMR⟩ := hReg.2 xBar hx
  ⟨μ, hReg.1, U, hU, V, hV, HMR⟩

end MetricRegularityOn

section GlobalConvergence

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Uniform convergence `D H(x)(z) → {0}` as `z → 0` uniformly over `x ∈ Ω`:
for every `ε > 0` there exists `δ > 0` such that `‖w‖ ≤ ε` whenever `x ∈ Ω`, `‖z‖ ≤ δ`, and
`w ∈ graphicalDeriv (fun u ↦ {H u}) x (H x) z`. -/
def IsUniformlyGraphicalZeroAtOriginOn (H : E → F) (Ω : Set E) : Prop :=
  ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x ∈ Ω, ∀ z : E, ‖z‖ ≤ δ →
    ∀ w ∈ VariationalAnalysis.graphicalDeriv (fun u ↦ {H u}) x (H x) z, ‖w‖ ≤ ε

/-- Definitional unfolding of `IsUniformlyGraphicalZeroAtOriginOn`. -/
theorem isUniformlyGraphicalZeroAtOriginOn_def (H : E → F) (Ω : Set E) :
    IsUniformlyGraphicalZeroAtOriginOn H Ω =
      (∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x ∈ Ω, ∀ z : E, ‖z‖ ≤ δ →
        ∀ w ∈ VariationalAnalysis.graphicalDeriv (fun u ↦ {H u}) x (H x) z, ‖w‖ ≤ ε) := by rfl

/-- Logical characterization of `IsUniformlyGraphicalZeroAtOriginOn`. -/
@[simp, grind =]
theorem isUniformlyGraphicalZeroAtOriginOn_iff {H : E → F} {Ω : Set E} :
    IsUniformlyGraphicalZeroAtOriginOn H Ω ↔
      ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x ∈ Ω, ∀ z : E, ‖z‖ ≤ δ →
        ∀ w ∈ VariationalAnalysis.graphicalDeriv (fun u ↦ {H u}) x (H x) z, ‖w‖ ≤ ε := Iff.rfl

/-- Uniform linear bound on the contingent graphical derivative from
`IsUniformlyGraphicalZeroAtOriginOn`. -/
private lemma graphicalDeriv_norm_le_of_isUniformlyGraphicalZeroAtOriginOn
    {H : E → F} {Ω : Set E} (hUnif : IsUniformlyGraphicalZeroAtOriginOn H Ω) :
    ∃ L > (0 : ℝ), ∀ x ∈ Ω, ∀ z : E,
      ∀ v ∈ VariationalAnalysis.graphicalDeriv (fun u ↦ {H u}) x (H x) z, ‖v‖ ≤ L * ‖z‖ := by
  obtain ⟨δ, hδ, hBd⟩ := hUnif 1 zero_lt_one
  refine ⟨δ⁻¹, inv_pos.mpr hδ, fun x hx z v hv ↦ ?_⟩
  rcases eq_or_ne z 0 with rfl | hz
  · have hvAll : ∀ c : ℝ, 0 < c → ‖v‖ ≤ c⁻¹ := fun c hc ↦ by
      have hsc :
          c • v ∈ VariationalAnalysis.graphicalDeriv (fun u ↦ {H u}) x (H x) (c • (0 : E)) :=
        VariationalAnalysis.smul_mem_graphicalDeriv hv hc.le
      rw [smul_zero] at hsc
      have hle : ‖c • v‖ ≤ 1 := hBd x hx 0 (by simpa using hδ.le) (c • v) hsc
      rw [norm_smul, Real.norm_of_nonneg hc.le] at hle
      calc
        ‖v‖ = c⁻¹ * (c * ‖v‖) := by field_simp [hc.ne']
        _ ≤ c⁻¹ * 1 := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hc.le)
        _ = c⁻¹ := mul_one _
    have hv0 : ‖v‖ ≤ 0 := le_of_forall_pos_le_add fun ε hε ↦ by
      have h1 := hvAll (ε⁻¹) (inv_pos.mpr hε)
      rw [inv_inv] at h1
      linarith
    rw [norm_zero, mul_zero]
    exact hv0
  · have hzPos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    let c : ℝ := δ / ‖z‖
    have hcPos : 0 < c := div_pos hδ hzPos
    have hcz : ‖c • z‖ ≤ δ := by
      rw [norm_smul, Real.norm_of_nonneg hcPos.le, div_mul_cancel₀ _ hzPos.ne']
    have hsc : c • v ∈ VariationalAnalysis.graphicalDeriv (fun u ↦ {H u}) x (H x) (c • z) :=
      VariationalAnalysis.smul_mem_graphicalDeriv hv hcPos.le
    have hle := hBd x hx (c • z) hcz (c • v) hsc
    rw [norm_smul, Real.norm_of_nonneg hcPos.le, div_mul_eq_mul_div,
      div_le_one hzPos] at hle
    calc
      ‖v‖ = δ⁻¹ * (δ * ‖v‖) := by field_simp [hδ.ne']
      _ ≤ δ⁻¹ * ‖z‖ := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hδ.le)

/-- Nonemptiness of the restrictive graphical derivative on the interior of `Ω` where `H` is
continuous and uniformly bounded in contingent graphical derivative at `0`. -/
private lemma nonempty_restrGraphicalDeriv_of_isUniformlyGraphicalZeroAtOriginOn
    [FiniteDimensional ℝ E]
    {H : E → E} {Ω : Set E} (hCont : Continuous H)
    (hUnif : IsUniformlyGraphicalZeroAtOriginOn H Ω)
    {u : E} (hu : u ∈ interior Ω) (z : E) :
    (restrGraphicalDeriv (fun q ↦ {H q}) u (H u) z).Nonempty := by
  let tSeq : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have htPos : ∀ k, 0 < tSeq k := fun _ ↦ by positivity
  have htLim : Tendsto tSeq atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let qSeq : ℕ → E := fun k ↦ (tSeq k)⁻¹ • (H (u + tSeq k • z) - H u)
  by_cases hBd : ∃ R : ℝ, ∃ᶠ k in atTop, ‖qSeq k‖ ≤ R
  · obtain ⟨R, hFreq⟩ := hBd
    obtain ⟨φ, hφ, hφBd⟩ := extraction_of_frequently_atTop hFreq
    obtain ⟨w, -, ψ, hψ, hwLim⟩ := (isCompact_closedBall (0 : E) R).isSeqCompact fun j ↦ by
      simpa [Metric.mem_closedBall, dist_zero_right] using hφBd j
    refine ⟨w, mem_restrGraphicalDeriv_iff_secant.mpr ?_⟩
    exact ⟨fun j ↦ tSeq (φ (ψ j)), fun j ↦ H (u + tSeq (φ (ψ j)) • z),
      fun j ↦ htPos (φ (ψ j)), (htLim.comp hφ.tendsto_atTop).comp hψ.tendsto_atTop,
      fun _ ↦ rfl, hwLim⟩
  · exfalso
    push Not at hBd
    have hGt1 : ∀ᶠ k in atTop, 1 < ‖qSeq k‖ := (hBd 1).mono fun k hk ↦ hk
    have hDiffNe : ∀ᶠ k in atTop, H (u + tSeq k • z) - H u ≠ 0 :=
      hGt1.mono fun k hk h0 ↦ by
        have hq0 : qSeq k = 0 := by simp [qSeq, h0]
        rw [hq0, norm_zero] at hk
        norm_num at hk
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hGt1.and hDiffNe)
    let t' : ℕ → ℝ := fun k ↦ tSeq (k + N)
    let sSeq : ℕ → ℝ := fun k ↦ ‖H (u + t' k • z) - H u‖
    have ht'Pos : ∀ k, 0 < t' k := fun k ↦ htPos (k + N)
    have ht'Lim : Tendsto t' atTop (𝓝 0) := htLim.comp (tendsto_add_atTop_nat N)
    have hsPos : ∀ k, 0 < sSeq k := fun k ↦
      norm_pos_iff.mpr (hN (k + N) (Nat.le_add_left N k)).2
    have hRatioTendsto : Tendsto (fun k ↦ t' k / sSeq k) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (g := fun k ↦ (‖qSeq (k + N)‖)⁻¹)
        (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) ?_
      · rw [Real.norm_of_nonneg (div_nonneg (ht'Pos k).le (hsPos k).le)]
        have hqEq : ‖qSeq (k + N)‖ = sSeq k / t' k := by
          dsimp only [qSeq, sSeq, t']
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (ht'Pos k).le), inv_mul_eq_div]
        rw [hqEq, inv_div]
      · refine tendsto_inv_atTop_zero.comp ?_
        rw [tendsto_atTop_atTop]
        intro M
        have hEvM : ∀ᶠ k in atTop, M < ‖qSeq k‖ := (hBd M).mono fun k hk ↦ hk
        obtain ⟨K, hK⟩ := eventually_atTop.mp hEvM
        exact ⟨K, fun k hk ↦ (hK (k + N) (by omega)).le⟩
    let wSeq : ℕ → E := fun k ↦ (sSeq k)⁻¹ • (H (u + t' k • z) - H u)
    have hwSphere : ∀ k, wSeq k ∈ Metric.sphere (0 : E) 1 := fun k ↦ by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (hsPos k).le), inv_mul_cancel₀ (hsPos k).ne']
    obtain ⟨w, hwSphereMem, φ, hφ, hwLim⟩ := (isCompact_sphere (0 : E) 1).isSeqCompact hwSphere
    have hwNorm : ‖w‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hwSphereMem
    have hwDeriv : w ∈ VariationalAnalysis.graphicalDeriv (fun q ↦ {H q}) u (H u) 0 := by
      rw [mem_graphicalDeriv_iff_secant]
      refine ⟨sSeq ∘ φ, fun j ↦ (t' (φ j) / sSeq (φ j)) • z,
        fun j ↦ H (u + sSeq (φ j) • ((t' (φ j) / sSeq (φ j)) • z)),
        fun j ↦ hsPos (φ j), ?_, ?_, fun _ ↦ rfl, hwLim.congr fun j ↦ ?_⟩
      · have hUx : Tendsto (fun k ↦ u + t' k • z) atTop (𝓝 u) := by
          simpa using tendsto_const_nhds.add (ht'Lim.smul_const z)
        have hS : Tendsto sSeq atTop (𝓝 0) := by
          simpa using ((hCont.tendsto u).comp hUx |>.sub_const (H u)).norm
        exact hS.comp hφ.tendsto_atTop
      · simpa using (hRatioTendsto.comp hφ.tendsto_atTop).smul_const z
      · dsimp only [Function.comp_apply, wSeq]
        rw [smul_smul, mul_div_cancel₀ _ (hsPos (φ j)).ne']
    obtain ⟨δ, hδ, hUnifHalf⟩ := hUnif (1 / 2) (by norm_num)
    have hwLeHalf := hUnifHalf u (interior_subset hu) 0 (by simpa using hδ.le) w hwDeriv
    linarith [hwNorm]

/-- Helper: in finite dimensions, if `H` is Fréchet differentiable at `w` with derivative `A` and
metrically regular around `w` with modulus `μ > 0`, then `‖q‖ ≤ μ * ‖A q‖` for all `q : E`. -/
private lemma norm_le_mul_fderiv_of_isMetricallyRegularAt [FiniteDimensional ℝ E]
    {H : E → E} {w : E} {μ : ℝ} {A : E →L[ℝ] E} (hμPos : 0 < μ)
    (hDiff : HasFDerivAt H A w)
    (hReg : ∃ U ∈ 𝓝 w, ∃ V ∈ 𝓝 (H w),
      ∀ x ∈ U, ∀ y ∈ V, ∃ z : E, H z = y ∧ ‖z - x‖ ≤ μ * ‖y - H x‖) :
    ∀ q : E, ‖q‖ ≤ μ * ‖A q‖ := by
  obtain ⟨U, hU, V, hV, hMR⟩ := hReg
  have hPreimage : ∀ p : E, ∃ d : E, A d = p ∧ ‖d‖ ≤ μ * ‖p‖ := fun p ↦ by
    let tSeq : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
    have htPos : ∀ k, 0 < tSeq k := fun _ ↦ by positivity
    have htLim : Tendsto tSeq atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hVEv : ∀ᶠ k in atTop, H w + tSeq k • p ∈ V := by
      have hLim : Tendsto (fun k ↦ H w + tSeq k • p) atTop (𝓝 (H w)) := by
        simpa using tendsto_const_nhds.add (htLim.smul_const p)
      exact hLim.eventually hV
    obtain ⟨N, hN⟩ := eventually_atTop.mp hVEv
    let t' : ℕ → ℝ := fun k ↦ tSeq (k + N)
    have ht'Pos : ∀ k, 0 < t' k := fun k ↦ htPos (k + N)
    have ht'Lim : Tendsto t' atTop (𝓝 0) := htLim.comp (tendsto_add_atTop_nat N)
    choose zSeq hzEq hzBound using fun k : ℕ ↦
      hMR w (mem_of_mem_nhds hU) (H w + t' k • p) (hN (k + N) (Nat.le_add_left N k))
    let qSeq : ℕ → E := fun k ↦ (t' k)⁻¹ • (zSeq k - w)
    have hqBall : ∀ k, qSeq k ∈ Metric.closedBall (0 : E) (μ * ‖p‖) := fun k ↦ by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (ht'Pos k).le)]
      have hle : ‖zSeq k - w‖ ≤ μ * (t' k * ‖p‖) := by
        have h1 := hzBound k
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (ht'Pos k).le] at h1
        exact h1
      calc
        (t' k)⁻¹ * ‖zSeq k - w‖ ≤ (t' k)⁻¹ * (μ * (t' k * ‖p‖)) :=
          mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (ht'Pos k).le)
        _ = μ * ‖p‖ := by field_simp [(ht'Pos k).ne']
    obtain ⟨d, -, φ, hφ, hdLim⟩ := (isCompact_closedBall (0 : E) (μ * ‖p‖)).isSeqCompact hqBall
    have hzLim : Tendsto (zSeq ∘ φ) atTop (𝓝 w) := by
      have h1 : Tendsto (fun j ↦ w + t' (φ j) • qSeq (φ j)) atTop (𝓝 w) := by
        simpa using tendsto_const_nhds.add ((ht'Lim.comp hφ.tendsto_atTop).smul hdLim)
      refine h1.congr fun j ↦ ?_
      dsimp only [Function.comp_apply, qSeq]
      rw [smul_smul, mul_inv_cancel₀ (ht'Pos (φ j)).ne', one_smul, add_sub_cancel]
    have hDiffSec : Tendsto
        (fun j ↦ (t' (φ j))⁻¹ • (H (zSeq (φ j)) - H w - A (zSeq (φ j) - w))) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      let δ : ℝ := ε / (μ * ‖p‖ + 1)
      have hδPos : 0 < δ := div_pos hε (by positivity)
      obtain ⟨M, hM⟩ := eventually_atTop.mp (hzLim.eventually (hDiff.isLittleO.bound hδPos))
      refine ⟨M, fun j hj ↦ ?_⟩
      have hjB := hM j hj
      rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (ht'Pos (φ j)).le)]
      have hqNorm : ‖qSeq (φ j)‖ ≤ μ * ‖p‖ := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hqBall (φ j)
      have hZNorm : ‖zSeq (φ j) - w‖ = t' (φ j) * ‖qSeq (φ j)‖ := by
        rw [show zSeq (φ j) - w = t' (φ j) • qSeq (φ j) by
          dsimp only [qSeq]
          rw [smul_smul, mul_inv_cancel₀ (ht'Pos (φ j)).ne', one_smul],
          norm_smul, Real.norm_of_nonneg (ht'Pos (φ j)).le]
      calc
        (t' (φ j))⁻¹ * ‖H (zSeq (φ j)) - H w - A (zSeq (φ j) - w)‖
            ≤ (t' (φ j))⁻¹ * (δ * ‖zSeq (φ j) - w‖) :=
              mul_le_mul_of_nonneg_left hjB (inv_nonneg.mpr (ht'Pos (φ j)).le)
        _ = δ * ‖qSeq (φ j)‖ := by
            rw [hZNorm]
            field_simp [(ht'Pos (φ j)).ne']
        _ ≤ δ * (μ * ‖p‖) := mul_le_mul_of_nonneg_left hqNorm hδPos.le
        _ < δ * (μ * ‖p‖ + 1) := mul_lt_mul_of_pos_left (lt_add_one _) hδPos
        _ = ε := div_mul_cancel₀ ε (by positivity)
    have hALim : Tendsto (fun j ↦ A (qSeq (φ j))) atTop (𝓝 (A d)) :=
      (A.continuous.tendsto d).comp hdLim
    have hEqP : ∀ j, (t' (φ j))⁻¹ • (H (zSeq (φ j)) - H w) = p := fun j ↦ by
      rw [hzEq (φ j), add_sub_cancel_left, smul_smul, inv_mul_cancel₀ (ht'Pos (φ j)).ne',
        one_smul]
    have hAdEq : A d = p := by
      have hSumLim : Tendsto
          (fun j ↦ (t' (φ j))⁻¹ • (H (zSeq (φ j)) - H w - A (zSeq (φ j) - w)) + A (qSeq (φ j)))
          atTop (𝓝 (0 + A d)) := hDiffSec.add hALim
      rw [zero_add] at hSumLim
      have hConst : Tendsto (fun _ : ℕ ↦ p) atTop (𝓝 (A d)) := hSumLim.congr fun j ↦ by
        rw [show A (qSeq (φ j)) = (t' (φ j))⁻¹ • A (zSeq (φ j) - w) by
          dsimp only [qSeq]
          rw [map_smul]]
        rw [smul_sub, sub_add_cancel, hEqP j]
      exact tendsto_nhds_unique hConst tendsto_const_nhds
    have hdNorm : ‖d‖ ≤ μ * ‖p‖ :=
      le_of_tendsto hdLim.norm (Eventually.of_forall fun j ↦ by
        simpa [Metric.mem_closedBall, dist_zero_right] using hqBall (φ j))
    exact ⟨d, hAdEq, hdNorm⟩
  have hSurj : Function.Surjective A := fun p ↦
    let ⟨d, hd, _⟩ := hPreimage p
    ⟨d, hd⟩
  have hInj : Function.Injective A := LinearMap.injective_iff_surjective.mpr hSurj
  intro q
  obtain ⟨d, hd, hdNorm⟩ := hPreimage (A q)
  have hqd : d = q := hInj hd
  rwa [hqd] at hdNorm

/-- **Theorem 3.4, equation (3.6) sign note (counterexample on `id`)**: on any nontrivial real
normed space `E`, the literal `-v` inequality in equation (3.6) fails for `H = id` with `μ = 1`,
any `x0`, any `r > 0`, and any `α ∈ (0, 1)`, even though `(a)`, `(b)`, and equation (3.5) (at
`x0 = 0`) all hold. -/
theorem not_kantorovich_literal_minus_sign_on_id [Nontrivial E] (x0 : E) {r : ℝ} (hr : 0 < r)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    IsMetricallyRegularOnWith (id : E → E) (Metric.closedBall x0 r) 1 ∧
      IsUniformlyGraphicalZeroAtOriginOn (id : E → E) (Metric.closedBall x0 r) ∧
      ¬ (∀ x ∈ Metric.closedBall x0 r, ∀ y ∈ Metric.closedBall x0 r,
        ∀ v ∈ VariationalAnalysis.graphicalDeriv (fun u ↦ {id u}) x (id x) (y - x),
          ‖id x - id y - v‖ ≤ α * ‖x - y‖) := by
  refine ⟨⟨one_pos, fun x _ ↦ ⟨univ, univ_mem, univ, univ_mem, fun x' _ y' _ ↦
      ⟨y', rfl, by rw [one_mul, id_eq]⟩⟩⟩, ?_, ?_⟩
  · intro ε hε
    refine ⟨ε, hε, fun x _ z hz w hw ↦ ?_⟩
    rw [graphicalDeriv_singleton_eq_of_hasFDerivAt (hasFDerivAt_id x) z, mem_singleton_iff] at hw
    simpa [hw] using hz
  · intro hBad
    obtain ⟨e, he⟩ := exists_ne (0 : E)
    have heNorm : 0 < ‖e‖ := norm_pos_iff.mpr he
    let y : E := x0 + (r / ‖e‖) • e
    have hx0Mem : x0 ∈ Metric.closedBall x0 r := Metric.mem_closedBall_self hr.le
    have hyMem : y ∈ Metric.closedBall x0 r := by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (div_nonneg hr.le heNorm.le), div_mul_cancel₀ _ heNorm.ne']
    have hvMem :
        (y - x0) ∈ VariationalAnalysis.graphicalDeriv (fun u ↦ {id u}) x0 (id x0) (y - x0) := by
      rw [graphicalDeriv_singleton_eq_of_hasFDerivAt (hasFDerivAt_id x0) (y - x0),
        mem_singleton_iff]
      rfl
    have hIneq := hBad x0 hx0Mem y hyMem (y - x0) hvMem
    have hDiffNorm : ‖x0 - y‖ = r := by
      rw [show x0 - y = -((r / ‖e‖) • e) by simp [y], norm_neg, norm_smul,
        Real.norm_of_nonneg (div_nonneg hr.le heNorm.le), div_mul_cancel₀ _ heNorm.ne']
    have hLHS : ‖id x0 - id y - (y - x0)‖ = 2 * r := by
      rw [id_eq, id_eq, show x0 - y - (y - x0) = (2 : ℝ) • (x0 - y) by module, norm_smul,
        Real.norm_of_nonneg (by norm_num), hDiffNorm]
    rw [hLHS, hDiffNorm] at hIneq
    nlinarith [hα.1, hα.2]

/-- **Theorem 3.4, equation (3.6) sign note (universal inconsistency)**: on any nontrivial
finite-dimensional real normed space `E`, there does NOT exist any continuous mapping `H : E → E`
satisfying simultaneously (a) `IsMetricallyRegularOnWith H (Metric.closedBall x0 r) μ`,
(b) `IsUniformlyGraphicalZeroAtOriginOn H (Metric.closedBall x0 r)`, and
the literal `-v` inequality in equation (3.6) for any `x0 : E`, `r > 0`, `μ > 0`, and
`α ∈ Set.Ioo (0 : ℝ) (1 / μ)`. -/
theorem not_kantorovich_literal_minus_sign [FiniteDimensional ℝ E] [Nontrivial E]
    (H : E → E) (hCont : Continuous H) (x0 : E) {r μ α : ℝ} (hr : 0 < r)
    (hα : α ∈ Set.Ioo (0 : ℝ) (1 / μ))
    (hReg : IsMetricallyRegularOnWith H (Metric.closedBall x0 r) μ)
    (hUnif : IsUniformlyGraphicalZeroAtOriginOn H (Metric.closedBall x0 r))
    (hLiteral : ∀ x ∈ Metric.closedBall x0 r, ∀ y ∈ Metric.closedBall x0 r,
      ∀ v ∈ VariationalAnalysis.graphicalDeriv (fun u ↦ {H u}) x (H x) (y - x),
        ‖H x - H y - v‖ ≤ α * ‖x - y‖) : False := by
  have hμPos : 0 < μ := hReg.1
  have hαPos : 0 < α := (Set.mem_Ioo.mp hα).1
  obtain ⟨L, hLPos, hGradBd⟩ := graphicalDeriv_norm_le_of_isUniformlyGraphicalZeroAtOriginOn hUnif
  let K : ℝ≥0 := ⟨α + L, add_nonneg hαPos.le hLPos.le⟩
  have hLipBall : LipschitzOnWith K H (Metric.ball x0 r) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    have hxInt : x ∈ interior (Metric.closedBall x0 r) :=
      interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball hx
    obtain ⟨v, hv⟩ :=
      nonempty_restrGraphicalDeriv_of_isUniformlyGraphicalZeroAtOriginOn hCont hUnif hxInt (y - x)
    have hvGrad := restrGraphicalDeriv_subset_graphicalDeriv _ _ _ _ hv
    have h1 := hLiteral x (Metric.ball_subset_closedBall hx)
      y (Metric.ball_subset_closedBall hy) v hvGrad
    have h2 := hGradBd x (Metric.ball_subset_closedBall hx) (y - x) v hvGrad
    simp only [dist_eq_norm, K]
    calc ‖H x - H y‖ = ‖(H x - H y - v) + v‖ := by abel_nf
      _ ≤ ‖H x - H y - v‖ + ‖v‖ := norm_add_le _ _
      _ ≤ α * ‖x - y‖ + L * ‖y - x‖ := add_le_add h1 h2
      _ = (α + L) * ‖x - y‖ := by rw [norm_sub_rev y x]; ring
  obtain ⟨-, uSeq, huLim, huDiff, _⟩ :=
    VariationalAnalysis.nonempty_bouligandJacobian (Metric.ball_mem_nhds x0 hr) hLipBall
  obtain ⟨N, hN⟩ := eventually_atTop.mp (huLim.eventually (Metric.ball_mem_nhds x0 hr))
  let w : E := uSeq N
  have hwBall : w ∈ Metric.ball x0 r := hN N le_rfl
  let A : E →L[ℝ] E := fderiv ℝ H w
  have hwDiff : HasFDerivAt H A w := (huDiff N).hasFDerivAt
  have hLowerA : ∀ q : E, ‖q‖ ≤ μ * ‖A q‖ :=
    norm_le_mul_fderiv_of_isMetricallyRegularAt hμPos hwDiff
      (hReg.2 w (Metric.ball_subset_closedBall hwBall))
  obtain ⟨e, he⟩ := exists_ne (0 : E)
  have heNorm : 0 < ‖e‖ := norm_pos_iff.mpr he
  have hAePos : 0 < ‖A e‖ := by
    by_contra hle
    have hAe0 : ‖A e‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg _)
    have h1 := hLowerA e; rw [hAe0, mul_zero] at h1; linarith
  have hwDist : dist w x0 < r := Metric.mem_ball.mp hwBall
  let ρ : ℝ := (r - dist w x0) / 2
  let t : ℝ := ρ / ‖e‖
  have htPos : 0 < t := div_pos (half_pos (sub_pos.mpr hwDist)) heNorm
  have hSmallErr : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ),
      ‖H (w + s • e) - H w - s • A e‖ ≤ (1 / 2 : ℝ) * s * ‖A e‖ := by
    have hTend :
        Tendsto (fun s : ℝ ↦ s⁻¹ • (H (w + s • e) - H w) - A e) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hSlope := (hasDerivAt_iff_tendsto_slope.mp (hwDiff.hasLineDerivAt e)).mono_left
        (nhdsWithin_mono 0 (s := Ioi (0 : ℝ)) (t := ({0}ᶜ : Set ℝ)) fun _ hs ↦ ne_of_gt hs)
      simpa [slope_def_module, sub_self] using hSlope.sub_const (A e)
    have hBall : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), ‖s⁻¹ • (H (w + s • e) - H w) - A e‖ < ‖A e‖ / 2 := by
      simpa [Metric.mem_ball, dist_zero_right] using
        hTend.eventually (Metric.ball_mem_nhds (0 : E) (half_pos hAePos))
    filter_upwards [self_mem_nhdsWithin, hBall] with s hsPos hsB
    rw [show H (w + s • e) - H w - s • A e = s • (s⁻¹ • (H (w + s • e) - H w) - A e) by
      rw [smul_sub, smul_smul, mul_inv_cancel₀ hsPos.ne', one_smul],
      norm_smul, Real.norm_of_nonneg hsPos.le]
    calc s * ‖s⁻¹ • (H (w + s • e) - H w) - A e‖ ≤ s * (‖A e‖ / 2) :=
          mul_le_mul_of_nonneg_left hsB.le hsPos.le
      _ = (1 / 2 : ℝ) * s * ‖A e‖ := by ring
  have hBallEv : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), w + s • e ∈ Metric.closedBall x0 r := by
    filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT htPos] with s _ hs
    rw [Metric.mem_closedBall]
    calc dist (w + s • e) x0 ≤ dist (w + s • e) w + dist w x0 := dist_triangle _ _ _
      _ = s * ‖e‖ + dist w x0 := by
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.1.le]
      _ ≤ t * ‖e‖ + dist w x0 := by gcongr; exact hs.2.le
      _ ≤ r := by dsimp only [t, ρ]; rw [div_mul_cancel₀ _ heNorm.ne']; linarith
  have hEvAll : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ),
      0 < s ∧ ‖H (w + s • e) - H w - s • A e‖ ≤ (1 / 2 : ℝ) * s * ‖A e‖ ∧
        w + s • e ∈ Metric.closedBall x0 r := by
    filter_upwards [self_mem_nhdsWithin, hSmallErr, hBallEv] with s hsPos hsErr hsBall
    exact ⟨hsPos, hsErr, hsBall⟩
  obtain ⟨s, hsPos, hsErr, hsBall⟩ := hEvAll.exists
  let ys : E := w + s • e
  have hvsMem :
      A (ys - w) ∈ VariationalAnalysis.graphicalDeriv (fun u ↦ {H u}) w (H w) (ys - w) := by
    rw [graphicalDeriv_singleton_eq_of_hasFDerivAt hwDiff (ys - w), mem_singleton_iff]
  have hLits := hLiteral w (Metric.ball_subset_closedBall hwBall) ys hsBall (A (ys - w)) hvsMem
  have hysDiff : ys - w = s • e := by simp [ys]
  have hLHS : (3 / 2 : ℝ) * s * ‖A e‖ ≤ ‖H w - H ys - A (ys - w)‖ := by
    have hId : H w - H ys - A (ys - w) = -(2 • (s • A e)) - (H (w + s • e) - H w - s • A e) := by
      simp only [ys, hysDiff, map_smul, two_smul]; abel
    have hTri : ‖2 • (s • A e)‖ ≤ ‖H w - H ys - A (ys - w)‖ + ‖H (w + s • e) - H w - s • A e‖ :=
      calc ‖2 • (s • A e)‖ = ‖-(2 • (s • A e))‖ := (norm_neg _).symm
        _ = ‖(H w - H ys - A (ys - w)) + (H (w + s • e) - H w - s • A e)‖ := by rw [hId]; abel_nf
        _ ≤ ‖H w - H ys - A (ys - w)‖ + ‖H (w + s • e) - H w - s • A e‖ := norm_add_le _ _
    have hTwo : ‖2 • (s • A e)‖ = 2 * s * ‖A e‖ := by
      rw [two_smul, ← two_smul ℝ, norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num),
        Real.norm_of_nonneg hsPos.le, mul_assoc]
    linarith [hTri, hTwo, hsErr]
  have hRHS : ‖H w - H ys - A (ys - w)‖ ≤ α * (s * ‖e‖) := by
    rwa [show ‖w - ys‖ = s * ‖e‖ by
      rw [norm_sub_rev, hysDiff, norm_smul, Real.norm_of_nonneg hsPos.le]] at hLits
  have hαμ : α * μ < 1 := (lt_div_iff₀ hμPos).mp (Set.mem_Ioo.mp hα).2
  have hCompare : (3 / 2 : ℝ) * s * ‖A e‖ ≤ α * μ * s * ‖A e‖ :=
    calc (3 / 2 : ℝ) * s * ‖A e‖ ≤ α * (s * ‖e‖) := hLHS.trans hRHS
      _ = α * s * ‖e‖ := by ring
      _ ≤ α * s * (μ * ‖A e‖) :=
          mul_le_mul_of_nonneg_left (hLowerA e) (mul_nonneg hαPos.le hsPos.le)
      _ = α * μ * s * ‖A e‖ := by ring
  have hPosFactor : 0 < s * ‖A e‖ := mul_pos hsPos hAePos
  have hFinal : (3 / 2 : ℝ) ≤ α * μ := by nlinarith
  linarith [hαμ]

/-- **Repaired Theorem 3.4 (Kantorovich-type Global Convergence)**:
let `E` be a finite-dimensional real normed space, `H : E → E` be continuous, `x0 : E`, `r > 0`,
`Ω := Metric.closedBall x0 r`, `(a)` `IsMetricallyRegularOnWith H Ω μ`,
`(b)` `IsUniformlyGraphicalZeroAtOriginOn H Ω`, `(c)` `α ∈ Set.Ioo (0 : ℝ) (1 / μ)`,
equation (3.5) `μ * ‖H x0‖ ≤ r * (1 - α * μ)`, and repaired equation (3.6)
`∀ x ∈ Ω, ∀ y ∈ Ω, ∀ v ∈ D H(x)(y - x), ‖H x - H y + v‖ ≤ α * ‖x - y‖`.
Then:
1. For every `x ∈ Metric.ball x0 r` and `d ∈ newtonDirSet H x`, `‖d‖ ≤ μ * ‖H x‖`, and
   `(newtonDirSet H x).Nonempty` for all `x ∈ Metric.closedBall x0 r`;
2. There exists a generalized Newton sequence `xSeq` with `xSeq 0 = x0`;
3. For every generalized Newton sequence `xSeq` with `xSeq 0 = x0`, all iterates remain in
   `Metric.ball x0 r ⊆ Ω`, satisfy `‖xSeq (k + 1) - xSeq k‖ ≤ (α * μ) * ‖xSeq k - xSeq (k - 1)‖`
   for `k ≥ 1`, and converge to the unique root `xBar ∈ Ω` of `H`, with error estimate
   (3.7): `∀ k ≥ 1, ‖xSeq k - xBar‖ ≤ (α * μ / (1 - α * μ)) * ‖xSeq k - xSeq (k - 1)‖`. -/
theorem kantorovich_global_convergence [FiniteDimensional ℝ E]
    {H : E → E} (hCont : Continuous H) (x0 : E) {r μ α : ℝ} (hr : 0 < r)
    (hReg : IsMetricallyRegularOnWith H (Metric.closedBall x0 r) μ)
    (hUnif : IsUniformlyGraphicalZeroAtOriginOn H (Metric.closedBall x0 r))
    (hα : α ∈ Set.Ioo (0 : ℝ) (1 / μ))
    (hInit : μ * ‖H x0‖ ≤ r * (1 - α * μ))
    (hRem : ∀ x ∈ Metric.closedBall x0 r, ∀ y ∈ Metric.closedBall x0 r,
      ∀ v ∈ VariationalAnalysis.graphicalDeriv (fun u ↦ {H u}) x (H x) (y - x),
        ‖H x - H y + v‖ ≤ α * ‖x - y‖) :
    (∀ x ∈ Metric.closedBall x0 r, (newtonDirSet H x).Nonempty) ∧
    (∀ x ∈ Metric.ball x0 r, ∀ d ∈ newtonDirSet H x, ‖d‖ ≤ μ * ‖H x‖) ∧
    (∃ xSeq : ℕ → E, xSeq 0 = x0 ∧ IsGeneralizedNewtonSeq H xSeq) ∧
    (∀ xSeq : ℕ → E, xSeq 0 = x0 → IsGeneralizedNewtonSeq H xSeq →
      ∃ xBar ∈ Metric.closedBall x0 r, H xBar = 0 ∧
        (∀ y ∈ Metric.closedBall x0 r, H y = 0 → y = xBar) ∧
        (∀ k : ℕ, xSeq k ∈ Metric.ball x0 r) ∧
        (∀ k : ℕ, 1 ≤ k → ‖xSeq (k + 1) - xSeq k‖ ≤ (α * μ) * ‖xSeq k - xSeq (k - 1)‖) ∧
        Tendsto xSeq atTop (𝓝 xBar) ∧
        (∀ k : ℕ, 1 ≤ k →
          ‖xSeq k - xBar‖ ≤ (α * μ / (1 - α * μ)) * ‖xSeq k - xSeq (k - 1)‖)) := by
  have hμPos : 0 < μ := hReg.1
  have hαPos : 0 < α := (Set.mem_Ioo.mp hα).1
  have hαLt : α < 1 / μ := (Set.mem_Ioo.mp hα).2
  have hαμPos : 0 < α * μ := mul_pos hαPos hμPos
  have hαμLt1 : α * μ < 1 := (lt_div_iff₀ hμPos).mp hαLt
  have hOneSubPos : 0 < 1 - α * μ := sub_pos.mpr hαμLt1
  have hCoercPos : 0 < μ⁻¹ - α := sub_pos.mpr (by simpa [one_div] using hαLt)
  have hSolv : ∀ x ∈ Metric.closedBall x0 r, (newtonDirSet H x).Nonempty := fun x hx ↦ by
    obtain ⟨ε, hε, hSolv⟩ :=
      exists_closedBall_nonempty_newtonDirSet hCont.continuousAt (hReg.isMetricallyRegularAt hx)
    exact hSolv x (Metric.mem_closedBall_self hε.le)
  obtain ⟨L, hLPos, hGradBd⟩ := graphicalDeriv_norm_le_of_isUniformlyGraphicalZeroAtOriginOn hUnif
  let K : ℝ≥0 := ⟨α + L, add_nonneg hαPos.le hLPos.le⟩
  have hLipBall : LipschitzOnWith K H (Metric.ball x0 r) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    have hxInt : x ∈ interior (Metric.closedBall x0 r) :=
      interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball hx
    obtain ⟨v, hv⟩ :=
      nonempty_restrGraphicalDeriv_of_isUniformlyGraphicalZeroAtOriginOn hCont hUnif hxInt (y - x)
    have hvGrad := restrGraphicalDeriv_subset_graphicalDeriv _ _ _ _ hv
    have h1 := hRem x (Metric.ball_subset_closedBall hx) y (Metric.ball_subset_closedBall hy) v
      hvGrad
    have h2 := hGradBd x (Metric.ball_subset_closedBall hx) (y - x) v hvGrad
    simp only [dist_eq_norm, K]
    calc ‖H x - H y‖ = ‖(H x - H y + v) - v‖ := by abel_nf
      _ ≤ ‖H x - H y + v‖ + ‖v‖ := norm_sub_le _ _
      _ ≤ α * ‖x - y‖ + L * ‖y - x‖ := add_le_add h1 h2
      _ = (α + L) * ‖x - y‖ := by rw [norm_sub_rev y x]; ring
  have hLowerBall : ∀ x ∈ Metric.ball x0 r, ∀ y ∈ Metric.closedBall x0 r,
      (μ⁻¹ - α) * ‖y - x‖ ≤ ‖H y - H x‖ := by
    intro x hx y hy
    obtain ⟨-, uSeq, huLim, huDiff, _⟩ :=
      VariationalAnalysis.nonempty_bouligandJacobian (Metric.isOpen_ball.mem_nhds hx) hLipBall
    have hBoundAt : ∀ᶠ k in atTop, (μ⁻¹ - α) * ‖y - uSeq k‖ ≤ ‖H y - H (uSeq k)‖ := by
      filter_upwards [huLim.eventually (Metric.isOpen_ball.mem_nhds hx)] with k hkBall
      have hkDiff : HasFDerivAt H (fderiv ℝ H (uSeq k)) (uSeq k) := (huDiff k).hasFDerivAt
      have hA := norm_le_mul_fderiv_of_isMetricallyRegularAt hμPos hkDiff
        (hReg.2 (uSeq k) (Metric.ball_subset_closedBall hkBall)) (y - uSeq k)
      have hvMem : fderiv ℝ H (uSeq k) (y - uSeq k) ∈
          VariationalAnalysis.graphicalDeriv (fun u ↦ {H u}) (uSeq k) (H (uSeq k))
            (y - uSeq k) := by
        rw [graphicalDeriv_singleton_eq_of_hasFDerivAt hkDiff (y - uSeq k), mem_singleton_iff]
      have hRemk := hRem (uSeq k) (Metric.ball_subset_closedBall hkBall) y hy
        (fderiv ℝ H (uSeq k) (y - uSeq k)) hvMem
      have hNormA : μ⁻¹ * ‖y - uSeq k‖ ≤ ‖fderiv ℝ H (uSeq k) (y - uSeq k)‖ :=
        (inv_mul_le_iff₀ hμPos).mpr hA
      have hTri : ‖fderiv ℝ H (uSeq k) (y - uSeq k)‖ ≤
          ‖H y - H (uSeq k)‖ + ‖H (uSeq k) - H y + fderiv ℝ H (uSeq k) (y - uSeq k)‖ :=
        calc ‖fderiv ℝ H (uSeq k) (y - uSeq k)‖
            = ‖(H y - H (uSeq k)) + (H (uSeq k) - H y + fderiv ℝ H (uSeq k) (y - uSeq k))‖ := by
              abel_nf
          _ ≤ ‖H y - H (uSeq k)‖ + ‖H (uSeq k) - H y + fderiv ℝ H (uSeq k) (y - uSeq k)‖ :=
              norm_add_le _ _
      rw [norm_sub_rev (uSeq k) y] at hRemk; linarith
    exact le_of_tendsto_of_tendsto
      (tendsto_const_nhds.mul ((tendsto_const_nhds (x := y)).sub huLim).norm)
      (((tendsto_const_nhds (x := H y)).sub ((hCont.tendsto x).comp huLim)).norm) hBoundAt
  have hLowerClosed : ∀ x ∈ Metric.closedBall x0 r, ∀ y ∈ Metric.closedBall x0 r,
      (μ⁻¹ - α) * ‖y - x‖ ≤ ‖H y - H x‖ := by
    intro x hx y hy
    rcases lt_or_eq_of_le (Metric.mem_closedBall.mp hx) with hxLt | hxEq
    · exact hLowerBall x (Metric.mem_ball.mpr hxLt) y hy
    · by_cases hx0 : x = x0
      · subst hx0; exact hLowerBall x (Metric.mem_ball_self hr) y hy
      · let xSeq : ℕ → E := fun k ↦ x0 + (1 - 1 / ((k : ℝ) + 2)) • (x - x0)
        have hxSeqBall : ∀ k, xSeq k ∈ Metric.ball x0 r := fun k ↦ by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
          have hFacPos : 0 < 1 - 1 / ((k : ℝ) + 2) := by
            have hk : (1 : ℝ) < (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
            linarith [div_lt_one (by linarith : (0 : ℝ) < (k : ℝ) + 2) |>.mpr hk]
          have hFacLt1 : 1 - 1 / ((k : ℝ) + 2) < 1 := by
            linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 2) by positivity]
          have hxr : ‖x - x0‖ = r := by simpa [dist_eq_norm] using hxEq
          rw [Real.norm_of_nonneg hFacPos.le, hxr]
          exact mul_lt_of_lt_one_left hr hFacLt1
        have hxSeqLim : Tendsto xSeq atTop (𝓝 x) := by
          have h1 : Tendsto (fun k : ℕ ↦ 1 - 1 / ((k : ℝ) + 2)) atTop (𝓝 (1 - 0)) := by
            refine tendsto_const_nhds.sub ((tendsto_one_div_add_atTop_nhds_zero_nat.comp
              (tendsto_add_atTop_nat 1)).congr fun k ↦ ?_)
            dsimp only [Function.comp_apply]; push_cast; ring
          dsimp only [xSeq]
          simpa [one_div] using (tendsto_const_nhds (x := x0)).add (h1.smul_const (x - x0))
        exact le_of_tendsto_of_tendsto'
          (tendsto_const_nhds.mul ((tendsto_const_nhds (x := y)).sub hxSeqLim).norm)
          (((tendsto_const_nhds (x := H y)).sub ((hCont.tendsto x).comp hxSeqLim)).norm)
          fun k ↦ hLowerBall (xSeq k) (hxSeqBall k) y hy
  have hInj : Set.InjOn H (Metric.closedBall x0 r) := fun x hx y hy hEq ↦ by
    have hLow := hLowerClosed x hx y hy
    rw [hEq, sub_self, norm_zero] at hLow
    exact (sub_eq_zero.mp (norm_eq_zero.mp
      (le_antisymm (by nlinarith [hCoercPos]) (norm_nonneg _)))).symm
  have hDirBound : ∀ x ∈ Metric.ball x0 r, ∀ d ∈ newtonDirSet H x, ‖d‖ ≤ μ * ‖H x‖ := by
    intro x hx d hd
    rw [newtonDirSet_eq_inv_secant] at hd
    rcases hd with ⟨tSeq, hSeq, uSeq, htPos, htLim, hhLim, huEq, hdLim⟩
    let ρ : ℝ := r - dist x x0
    have hρPos : 0 < ρ := sub_pos.mpr (Metric.mem_ball.mp hx)
    obtain ⟨U, hU, V, hV, hMR⟩ := hReg.2 x (Metric.ball_subset_closedBall hx)
    have huLim : Tendsto uSeq atTop (𝓝 x) := by
      have h1 : Tendsto (fun k ↦ x + tSeq k • ((tSeq k)⁻¹ • (uSeq k - x))) atTop (𝓝 x) := by
        simpa using tendsto_const_nhds.add (htLim.smul hdLim)
      refine h1.congr fun k ↦ ?_
      rw [smul_smul, mul_inv_cancel₀ (htPos k).ne', one_smul, add_sub_cancel]
    have hHuLim : Tendsto (fun k ↦ H x + tSeq k • hSeq k) atTop (𝓝 (H x)) := by
      simpa using tendsto_const_nhds.add (htLim.smul hhLim)
    have hDistEv : ∀ᶠ k in atTop, μ * ‖tSeq k • hSeq k‖ < ρ := by
      have hLim : Tendsto (fun k ↦ μ * ‖tSeq k • hSeq k‖) atTop (𝓝 0) := by
        simpa using tendsto_const_nhds.mul (htLim.smul hhLim).norm
      exact hLim.eventually (Iio_mem_nhds hρPos)
    have hBoundEv : ∀ᶠ k in atTop, ‖(tSeq k)⁻¹ • (uSeq k - x)‖ ≤ μ * ‖hSeq k‖ := by
      filter_upwards [(hHuLim.congr fun k ↦ (huEq k).symm).eventually hV, hDistEv,
        huLim.eventually (Metric.isOpen_ball.mem_nhds hx)] with k hkV hkDist hkUBall
      obtain ⟨z, hzEq, hzBound⟩ := hMR x (mem_of_mem_nhds hU) (H (uSeq k)) hkV
      rw [huEq k, add_sub_cancel_left] at hzBound
      have hzBall : z ∈ Metric.closedBall x0 r := by
        rw [Metric.mem_closedBall]
        have hzd : dist z x ≤ μ * ‖tSeq k • hSeq k‖ := by rwa [dist_eq_norm]
        linarith [dist_triangle z x x0, show ρ = r - dist x x0 from rfl]
      rw [hInj hzBall (Metric.ball_subset_closedBall hkUBall) hzEq] at hzBound
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (htPos k).le)]
      have h1 : ‖uSeq k - x‖ ≤ μ * (tSeq k * ‖hSeq k‖) := by
        rwa [norm_smul, Real.norm_of_nonneg (htPos k).le] at hzBound
      calc (tSeq k)⁻¹ * ‖uSeq k - x‖ ≤ (tSeq k)⁻¹ * (μ * (tSeq k * ‖hSeq k‖)) :=
            mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (htPos k).le)
        _ = μ * ‖hSeq k‖ := by field_simp [(htPos k).ne']
    exact le_of_tendsto_of_tendsto hdLim.norm
      (by simpa [norm_neg] using tendsto_const_nhds.mul hhLim.norm) hBoundEv
  have hTraj : ∀ (xSeq : ℕ → E), xSeq 0 = x0 →
      (∀ k : ℕ, xSeq k ∈ Metric.closedBall x0 r →
        xSeq (k + 1) - xSeq k ∈ newtonDirSet H (xSeq k)) →
      ∀ k : ℕ,
        (∀ j ≤ k, ‖xSeq j - x0‖ ≤ r * (1 - (α * μ) ^ j)) ∧
        (∀ j < k, ‖xSeq (j + 1) - xSeq j‖ ≤ r * (1 - α * μ) * (α * μ) ^ j) ∧
        (∀ j < k, 1 ≤ j →
          ‖xSeq (j + 1) - xSeq j‖ ≤ (α * μ) * ‖xSeq j - xSeq (j - 1)‖) := by
    intro xSeq hx0Seq hCondNewt k
    induction k with
    | zero =>
      refine ⟨fun j hj ↦ ?_, fun j hj ↦ by omega, fun j hj ↦ by omega⟩
      rw [Nat.le_zero.mp hj, hx0Seq]; simp
    | succ k ih =>
      have hBallLe : ∀ j ≤ k, xSeq j ∈ Metric.ball x0 r := fun j hj ↦ by
        rw [Metric.mem_ball, dist_eq_norm]
        linarith [ih.1 j hj, mul_pos hr (pow_pos hαμPos j)]
      have hxkBall : xSeq k ∈ Metric.ball x0 r := hBallLe k le_rfl
      have hxkClosed : xSeq k ∈ Metric.closedBall x0 r := Metric.ball_subset_closedBall hxkBall
      have hdkNorm : ‖xSeq (k + 1) - xSeq k‖ ≤ μ * ‖H (xSeq k)‖ :=
        hDirBound (xSeq k) hxkBall _ (hCondNewt k hxkClosed)
      have hkRatio :
          1 ≤ k → ‖xSeq (k + 1) - xSeq k‖ ≤ (α * μ) * ‖xSeq k - xSeq (k - 1)‖ := fun hk1 ↦ by
        let m : ℕ := k - 1
        have hkm : m + 1 = k := Nat.sub_add_cancel hk1
        have hxmClosed : xSeq m ∈ Metric.closedBall x0 r :=
          Metric.ball_subset_closedBall (hBallLe m (by omega))
        have hdm : xSeq k - xSeq m ∈ newtonDirSet H (xSeq m) := by
          simpa [hkm] using hCondNewt m hxmClosed
        have hRemm := hRem (xSeq m) hxmClosed (xSeq k) hxkClosed (-H (xSeq m)) hdm
        have hHxk : ‖H (xSeq k)‖ ≤ α * ‖xSeq k - xSeq m‖ := by
          rwa [show H (xSeq m) - H (xSeq k) + -H (xSeq m) = -H (xSeq k) by abel, norm_neg,
            norm_sub_rev (xSeq m) (xSeq k)] at hRemm
        calc ‖xSeq (k + 1) - xSeq k‖ ≤ μ * ‖H (xSeq k)‖ := hdkNorm
          _ ≤ μ * (α * ‖xSeq k - xSeq m‖) := mul_le_mul_of_nonneg_left hHxk hμPos.le
          _ = (α * μ) * ‖xSeq k - xSeq (k - 1)‖ := by dsimp only [m]; ring
      have hkStep : ‖xSeq (k + 1) - xSeq k‖ ≤ r * (1 - α * μ) * (α * μ) ^ k := by
        rcases Nat.eq_zero_or_pos k with rfl | hkPos
        · rw [hx0Seq] at hdkNorm ⊢; simpa using hdkNorm.trans hInit
        · have hkSub : k - 1 + 1 = k := Nat.sub_add_cancel hkPos
          have h2 := ih.2.1 (k - 1) (by omega)
          rw [hkSub] at h2
          calc ‖xSeq (k + 1) - xSeq k‖ ≤ (α * μ) * ‖xSeq k - xSeq (k - 1)‖ := hkRatio hkPos
            _ ≤ (α * μ) * (r * (1 - α * μ) * (α * μ) ^ (k - 1)) :=
                mul_le_mul_of_nonneg_left h2 hαμPos.le
            _ = r * (1 - α * μ) * (α * μ) ^ k := by rw [mul_left_comm, ← pow_succ', hkSub]
      have hkDist : ‖xSeq (k + 1) - x0‖ ≤ r * (1 - (α * μ) ^ (k + 1)) :=
        calc ‖xSeq (k + 1) - x0‖ = ‖(xSeq (k + 1) - xSeq k) + (xSeq k - x0)‖ := by abel_nf
          _ ≤ ‖xSeq (k + 1) - xSeq k‖ + ‖xSeq k - x0‖ := norm_add_le _ _
          _ ≤ r * (1 - α * μ) * (α * μ) ^ k + r * (1 - (α * μ) ^ k) :=
              add_le_add hkStep (ih.1 k le_rfl)
          _ = r * (1 - (α * μ) ^ (k + 1)) := by ring
      refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_, fun j hj hj1 ↦ ?_⟩
      · rcases Nat.of_le_succ hj with hle | rfl; exacts [ih.1 j hle, hkDist]
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl; exacts [ih.2.1 j hlt, hkStep]
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
        exacts [ih.2.2 j hlt hj1, hkRatio hj1]
  have hExistsSeq : ∃ xSeq : ℕ → E, xSeq 0 = x0 ∧ IsGeneralizedNewtonSeq H xSeq := by
    classical
    let stepDir : E → E := fun x ↦
      if hx : x ∈ Metric.closedBall x0 r then (hSolv x hx).some else 0
    let xSeq₀ : ℕ → E := Nat.rec x0 (fun _ x ↦ x + stepDir x)
    have hCond₀ : ∀ k : ℕ, xSeq₀ k ∈ Metric.closedBall x0 r →
        xSeq₀ (k + 1) - xSeq₀ k ∈ newtonDirSet H (xSeq₀ k) := fun k hxk ↦ by
      change xSeq₀ k + stepDir (xSeq₀ k) - xSeq₀ k ∈ newtonDirSet H (xSeq₀ k)
      rw [add_sub_cancel_left]; dsimp only [stepDir]; split_ifs
      exact (hSolv (xSeq₀ k) hxk).some_mem
    refine ⟨xSeq₀, rfl, fun k ↦ hCond₀ k ?_⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    linarith [(hTraj xSeq₀ rfl hCond₀ k).1 k le_rfl, mul_pos hr (pow_pos hαμPos k)]
  refine ⟨hSolv, hDirBound, hExistsSeq, fun xSeq hx0Seq hNewt ↦ ?_⟩
  have hCond : ∀ k : ℕ, xSeq k ∈ Metric.closedBall x0 r →
      xSeq (k + 1) - xSeq k ∈ newtonDirSet H (xSeq k) := fun k _ ↦ hNewt k
  have hInBall : ∀ k : ℕ, xSeq k ∈ Metric.ball x0 r := fun k ↦ by
    rw [Metric.mem_ball, dist_eq_norm]
    linarith [(hTraj xSeq hx0Seq hCond k).1 k le_rfl, mul_pos hr (pow_pos hαμPos k)]
  have hStepGeom : ∀ k : ℕ, ‖xSeq (k + 1) - xSeq k‖ ≤ r * (1 - α * μ) * (α * μ) ^ k :=
    fun k ↦ (hTraj xSeq hx0Seq hCond (k + 1)).2.1 k (Nat.lt_succ_self k)
  have hContract :
      ∀ k : ℕ, 1 ≤ k → ‖xSeq (k + 1) - xSeq k‖ ≤ (α * μ) * ‖xSeq k - xSeq (k - 1)‖ :=
    fun k hk1 ↦ (hTraj xSeq hx0Seq hCond (k + 1)).2.2 k (Nat.lt_succ_self k) hk1
  have hCauchy : CauchySeq xSeq :=
    cauchySeq_of_le_geometric (α * μ) (r * (1 - α * μ)) hαμLt1 fun k ↦ by
      rw [dist_comm, dist_eq_norm]; exact hStepGeom k
  obtain ⟨xBar, hxLim⟩ := cauchySeq_tendsto_of_complete hCauchy
  have hxBarMem : xBar ∈ Metric.closedBall x0 r :=
    Metric.isClosed_closedBall.mem_of_tendsto hxLim
      (Eventually.of_forall fun k ↦ Metric.ball_subset_closedBall (hInBall k))
  have hStepZero : Tendsto (fun k ↦ ‖xSeq (k + 1) - xSeq k‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ norm_nonneg _) hStepGeom
      (by simpa [mul_zero] using
        tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hαμPos.le hαμLt1))
  have hHxZero : Tendsto (fun k ↦ H (xSeq k)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨δ, hδPos, hδBd⟩ := hUnif (ε / 2) (half_pos hε)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hStepZero.eventually (Iio_mem_nhds hδPos))
    refine ⟨N, fun k hk ↦ ?_⟩
    have hNormLe := hδBd (xSeq k) (Metric.ball_subset_closedBall (hInBall k))
      (xSeq (k + 1) - xSeq k) (hN k hk).le (-H (xSeq k)) (hNewt k)
    rw [norm_neg] at hNormLe; rw [dist_zero_right]; linarith
  have hHxBar : H xBar = 0 := tendsto_nhds_unique ((hCont.tendsto xBar).comp hxLim) hHxZero
  have hUniq : ∀ y ∈ Metric.closedBall x0 r, H y = 0 → y = xBar := fun y hy hy0 ↦
    hInj hy hxBarMem (hy0.trans hHxBar.symm)
  have hErr : ∀ k : ℕ, 1 ≤ k →
      ‖xSeq k - xBar‖ ≤ (α * μ / (1 - α * μ)) * ‖xSeq k - xSeq (k - 1)‖ := by
    intro k hk1
    let S : ℝ := ‖xSeq k - xSeq (k - 1)‖
    have hShiftStep : ∀ m : ℕ,
        ‖xSeq (m + k + 1) - xSeq (m + k)‖ ≤ (α * μ) ^ (m + 1) * S := fun m ↦ by
      induction m with
      | zero => rw [Nat.zero_add, pow_one]; exact hContract k hk1
      | succ m ihm =>
        have h2 := hContract (m + 1 + k) (by omega)
        rw [show m + 1 + k - 1 = m + k by omega] at h2
        calc ‖xSeq (m + 1 + k + 1) - xSeq (m + 1 + k)‖
            ≤ (α * μ) * ‖xSeq (m + 1 + k) - xSeq (m + k)‖ := h2
          _ ≤ (α * μ) * ((α * μ) ^ (m + 1) * S) := by
              rw [show m + 1 + k = m + k + 1 by omega]
              exact mul_le_mul_of_nonneg_left ihm hαμPos.le
          _ = (α * μ) ^ (m + 2) * S := by ring
    have hPartial : ∀ m : ℕ,
        ‖xSeq (m + k) - xSeq k‖ ≤ (α * μ * (1 - (α * μ) ^ m) / (1 - α * μ)) * S := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [show m + 1 + k = m + k + 1 by omega]
        calc ‖xSeq (m + k + 1) - xSeq k‖
            = ‖(xSeq (m + k + 1) - xSeq (m + k)) + (xSeq (m + k) - xSeq k)‖ := by abel_nf
          _ ≤ ‖xSeq (m + k + 1) - xSeq (m + k)‖ + ‖xSeq (m + k) - xSeq k‖ := norm_add_le _ _
          _ ≤ (α * μ) ^ (m + 1) * S + (α * μ * (1 - (α * μ) ^ m) / (1 - α * μ)) * S :=
              add_le_add (hShiftStep m) ihm
          _ = (α * μ * (1 - (α * μ) ^ (m + 1)) / (1 - α * μ)) * S := by
              field_simp [hOneSubPos.ne']; ring
    have hUnifM : ∀ m : ℕ, ‖xSeq (m + k) - xSeq k‖ ≤ (α * μ / (1 - α * μ)) * S := fun m ↦ by
      have hNumLe : α * μ * (1 - (α * μ) ^ m) ≤ α * μ := by
        nlinarith [pow_nonneg hαμPos.le m]
      exact (hPartial m).trans (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right hNumLe hOneSubPos.le) (norm_nonneg _))
    rw [norm_sub_rev (xSeq k) xBar]
    exact le_of_tendsto (((hxLim.comp (tendsto_add_atTop_nat k)).sub_const (xSeq k)).norm)
      (Eventually.of_forall hUnifM)
  exact ⟨xBar, hxBarMem, hHxBar, hUniq, hInBall, hContract, hxLim, hErr⟩

end GlobalConvergence

/-! ### Part 5: Concrete Nonsmooth Planar Kantorovich Example -/

section PlanarExample

/-- Nonsmooth piecewise-linear planar shear map `H(x₀, x₁) = (x₀ + (1 / 8) |x₁|, x₁)` on
`EuclideanSpace ℝ (Fin 2)` inhabiting the global Kantorovich convergence hypotheses. -/
noncomputable def planarPiecewiseShearMap (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x 0 + (1 / 8 : ℝ) * |x 1|, x 1]

/-- Definitional unfolding of `planarPiecewiseShearMap`. -/
theorem planarPiecewiseShearMap_def (x : EuclideanSpace ℝ (Fin 2)) :
    planarPiecewiseShearMap x = WithLp.toLp 2 ![x 0 + (1 / 8 : ℝ) * |x 1|, x 1] := by rfl

/-- First coordinate of `planarPiecewiseShearMap`. -/
@[simp, grind =]
theorem planarPiecewiseShearMap_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    planarPiecewiseShearMap x 0 = x 0 + (1 / 8 : ℝ) * |x 1| := by rfl

/-- Second coordinate of `planarPiecewiseShearMap`. -/
@[simp, grind =]
theorem planarPiecewiseShearMap_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    planarPiecewiseShearMap x 1 = x 1 := by rfl

/-- `planarPiecewiseShearMap` vanishes at the origin. -/
@[simp]
theorem planarPiecewiseShearMap_zero : planarPiecewiseShearMap 0 = 0 := by
  ext i; fin_cases i <;> simp [planarPiecewiseShearMap]

private lemma norm_sq_planar (u : EuclideanSpace ℝ (Fin 2)) :
    ‖u‖ ^ 2 = (u 0) ^ 2 + (u 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]

private lemma abs_sub_abs_sq_le (a b : ℝ) : (|a| - |b|) ^ 2 ≤ (a - b) ^ 2 := by
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb <;>
    simp only [abs_of_nonneg, abs_of_nonpos, *] <;> nlinarith

private lemma planar_shear_norm_le {u v : EuclideanSpace ℝ (Fin 2)} {s c : ℝ}
    (hs : s ^ 2 = 1 / 64) (hc : c ^ 2 ≤ (v 1) ^ 2)
    (h0 : u 0 = v 0 + s * c) (h1 : u 1 = v 1) : ‖u‖ ≤ 2 * ‖v‖ := by
  have hu := norm_sq_planar u; rw [h0, h1] at hu
  have hsc : (s * c) ^ 2 ≤ (1 / 64 : ℝ) * (v 1) ^ 2 := by rw [mul_pow, hs]; nlinarith
  nlinarith [hu, norm_sq_planar v, norm_nonneg u, norm_nonneg v, sq_nonneg (v 0 - s * c)]

private noncomputable def absRightDeriv (a b : ℝ) : ℝ :=
  if 0 < a then b else if a < 0 then -b else |b|

private noncomputable def planarShearDirDeriv (x z : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![z 0 + (1 / 8 : ℝ) * absRightDeriv (x 1) (z 1), z 1]

private lemma lipschitzWith_planarPiecewiseShearMap : LipschitzWith 2 planarPiecewiseShearMap :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    simp only [dist_eq_norm, NNReal.coe_ofNat]
    exact planar_shear_norm_le (s := 1 / 8) (c := |x 1| - |y 1|) (by norm_num)
      (by simpa using abs_sub_abs_sq_le (x 1) (y 1)) (by simp; ring) (by simp)

private lemma hasRightDirDerivAt_planarPiecewiseShearMap (x : EuclideanSpace ℝ (Fin 2)) :
    Optimization.HasRightDirDerivAt planarPiecewiseShearMap (planarShearDirDeriv x) x := by
  rw [Optimization.hasRightDirDerivAt_iff]
  intro z
  have hLinCont : Tendsto (fun t : ℝ ↦ x 1 + t * z 1) (𝓝[>] (0 : ℝ)) (𝓝 (x 1)) := by
    have h0 : Tendsto (fun t : ℝ ↦ x 1 + t * z 1) (𝓝[>] (0 : ℝ)) (𝓝 (x 1 + 0 * z 1)) :=
      tendsto_const_nhds.add ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).mul_const (z 1))
    simpa using h0
  have hAbsLim : Tendsto (fun t : ℝ ↦ t⁻¹ * (|x 1 + t * z 1| - |x 1|))
      (𝓝[>] (0 : ℝ)) (𝓝 (absRightDeriv (x 1) (z 1))) := by
    rcases lt_trichotomy 0 (x 1) with hxPos | hx0 | hxNeg
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin, hLinCont.eventually (Ioi_mem_nhds hxPos)] with t ht htS
      dsimp only [absRightDeriv]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hxPos h, abs_of_pos htS, abs_of_pos hxPos]
      field_simp [ht.ne']; ring
    · rw [← hx0]; refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      dsimp only [absRightDeriv]; simp [abs_mul, abs_of_pos ht, ht.ne']
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin, hLinCont.eventually (Iio_mem_nhds hxNeg)] with t ht htS
      dsimp only [absRightDeriv]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hxNeg.le),
        ite_eq_left_iff.mpr fun h ↦ absurd hxNeg h, abs_of_neg htS, abs_of_neg hxNeg]
      field_simp [ht.ne']; ring
  have hVecLim : Tendsto
      (fun t : ℝ ↦ WithLp.toLp 2 ![z 0 + (1 / 8 : ℝ) * (t⁻¹ * (|x 1 + t * z 1| - |x 1|)), z 1])
      (𝓝[>] (0 : ℝ)) (𝓝 (planarShearDirDeriv x z)) := by
    refine (PiLp.continuous_toLp 2 _).tendsto _ |>.comp (tendsto_pi_nhds.mpr fun i ↦ ?_)
    fin_cases i
    · exact tendsto_const_nhds.add (hAbsLim.const_mul (1 / 8 : ℝ))
    · exact tendsto_const_nhds
  refine hVecLim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  ext i; fin_cases i <;> simp <;> field_simp [ht.ne']; ring

private lemma graphicalDeriv_planarPiecewiseShearMap_eq (x z : EuclideanSpace ℝ (Fin 2)) :
    VariationalAnalysis.graphicalDeriv (fun u ↦ {planarPiecewiseShearMap u})
      x (planarPiecewiseShearMap x) z = {planarShearDirDeriv x z} := by
  rw [← restrGraphicalDeriv_singleton_eq_graphicalDeriv_of_locallyLipschitzAt
    (lipschitzWith_planarPiecewiseShearMap.locallyLipschitzAt x) z,
    restrGraphicalDeriv_singleton_eq_of_hasRightDirDerivAt
      (hasRightDirDerivAt_planarPiecewiseShearMap x) z]

/-- `planarPiecewiseShearMap` is NOT Fréchet differentiable at the origin `0`. -/
theorem not_differentiableAt_planarPiecewiseShearMap_zero :
    ¬ DifferentiableAt ℝ planarPiecewiseShearMap 0 := by
  intro hDiff
  let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let L := fderiv ℝ planarPiecewiseShearMap 0
  have h1 : L e₁ = planarShearDirDeriv 0 e₁ := Set.singleton_eq_singleton_iff.mp <|
    (graphicalDeriv_singleton_eq_of_hasFDerivAt hDiff.hasFDerivAt e₁).symm.trans
      (graphicalDeriv_planarPiecewiseShearMap_eq 0 e₁)
  have h2 : L (-e₁) = planarShearDirDeriv 0 (-e₁) := Set.singleton_eq_singleton_iff.mp <|
    (graphicalDeriv_singleton_eq_of_hasFDerivAt hDiff.hasFDerivAt (-e₁)).symm.trans
      (graphicalDeriv_planarPiecewiseShearMap_eq 0 (-e₁))
  have hPos : L e₁ 0 = 1 / 8 := by simp [h1, planarShearDirDeriv, absRightDeriv, e₁]
  have hNeg : L (-e₁) 0 = 1 / 8 := by simp [h2, planarShearDirDeriv, absRightDeriv, e₁]
  rw [map_neg, PiLp.neg_apply, hPos] at hNeg; norm_num at hNeg

/-- Joint satisfiability of all hypotheses of `kantorovich_global_convergence` on the nonsmooth
map `planarPiecewiseShearMap` around `x0 = (1 / 10, 1 / 10)` (`r = 1`, `μ = 2`, `α = 1 / 4`). -/
theorem planarPiecewiseShearMap_kantorovich_hypotheses :
    let x0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 10, 1 / 10]
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall x0 1
    Continuous planarPiecewiseShearMap ∧
      ¬ DifferentiableAt ℝ planarPiecewiseShearMap 0 ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ Ω ∧
      planarPiecewiseShearMap x0 ≠ 0 ∧
      IsMetricallyRegularOnWith planarPiecewiseShearMap Ω 2 ∧
      IsUniformlyGraphicalZeroAtOriginOn planarPiecewiseShearMap Ω ∧
      (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / (2 : ℝ)) ∧
      (2 : ℝ) * ‖planarPiecewiseShearMap x0‖ ≤ 1 * (1 - (1 / 4 : ℝ) * 2) ∧
      (∀ x ∈ Ω, ∀ y ∈ Ω,
        ∀ v ∈ VariationalAnalysis.graphicalDeriv (fun u ↦ {planarPiecewiseShearMap u})
          x (planarPiecewiseShearMap x) (y - x),
          ‖planarPiecewiseShearMap x - planarPiecewiseShearMap y + v‖ ≤
            (1 / 4 : ℝ) * ‖x - y‖) := by
  intro x0 Ω
  refine ⟨lipschitzWith_planarPiecewiseShearMap.continuous,
    not_differentiableAt_planarPiecewiseShearMap_zero, ?_, ?_, ?_, ?_, by norm_num, ?_, ?_⟩
  · rw [Metric.mem_closedBall, dist_eq_norm]
    have hVal : ((0 - x0) 0) ^ 2 + ((0 - x0) 1) ^ 2 = (2 / 100 : ℝ) := by simp [x0]; norm_num
    nlinarith [norm_sq_planar (0 - x0), norm_nonneg (0 - x0)]
  · intro hZero
    have h1 : planarPiecewiseShearMap x0 1 = 0 := by rw [hZero]; simp
    simp [x0] at h1
  · refine ⟨by norm_num, fun _ _ ↦ ⟨univ, univ_mem, univ, univ_mem, fun x _ y _ ↦ ?_⟩⟩
    let z : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![y 0 - (1 / 8 : ℝ) * |y 1|, y 1]
    refine ⟨z, by ext i; fin_cases i <;> simp [z], ?_⟩
    exact planar_shear_norm_le (s := -(1 / 8)) (c := |y 1| - |x 1|) (by norm_num)
      (by simpa using abs_sub_abs_sq_le (y 1) (x 1)) (by simp [z]; ring) (by simp [z])
  · intro ε hε
    refine ⟨ε / 2, half_pos hε, fun x _ z hz w hw ↦ ?_⟩
    rw [graphicalDeriv_planarPiecewiseShearMap_eq, mem_singleton_iff] at hw; subst hw
    have hAbsSq : (absRightDeriv (x 1) (z 1)) ^ 2 ≤ (z 1) ^ 2 := by
      dsimp only [absRightDeriv]; split_ifs <;> simp [sq_abs]
    have hNormLe := planar_shear_norm_le (u := planarShearDirDeriv x z) (v := z)
      (s := 1 / 8) (c := absRightDeriv (x 1) (z 1)) (by norm_num) hAbsSq rfl rfl
    linarith
  · have hVal : (planarPiecewiseShearMap x0 0) ^ 2 + (planarPiecewiseShearMap x0 1) ^ 2 =
        (145 / 6400 : ℝ) := by simp [x0]; norm_num
    have hNormLe : ‖planarPiecewiseShearMap x0‖ ≤ 1 / 4 := by
      nlinarith [norm_sq_planar (planarPiecewiseShearMap x0),
        norm_nonneg (planarPiecewiseShearMap x0)]
    linarith
  · intro x _ y _ v hv
    rw [graphicalDeriv_planarPiecewiseShearMap_eq, mem_singleton_iff] at hv; subst hv
    let remVec := planarPiecewiseShearMap x - planarPiecewiseShearMap y +
      planarShearDirDeriv x (y - x)
    have hSq : ‖remVec‖ ^ 2 =
        ((1 / 8 : ℝ) * (|x 1| - |y 1| + absRightDeriv (x 1) (y 1 - x 1))) ^ 2 := by
      rw [norm_sq_planar]
      have h0 : remVec 0 = (1 / 8 : ℝ) * (|x 1| - |y 1| + absRightDeriv (x 1) (y 1 - x 1)) := by
        simp [remVec, planarShearDirDeriv]; ring
      have h1 : remVec 1 = 0 := by simp [remVec, planarShearDirDeriv]
      rw [h0, h1]; ring
    have hRemSq : (|x 1| - |y 1| + absRightDeriv (x 1) (y 1 - x 1)) ^ 2 ≤
        4 * (x 1 - y 1) ^ 2 := by
      dsimp only [absRightDeriv]
      split_ifs with h1 h2
      · rcases le_total 0 (y 1) with hy | hy <;>
          simp only [abs_of_pos h1, abs_of_nonneg, abs_of_nonpos, *] <;> nlinarith
      · rcases le_total 0 (y 1) with hy | hy <;>
          simp only [abs_of_neg h2, abs_of_nonneg, abs_of_nonpos, *] <;> nlinarith
      · have hx1 : x 1 = 0 := le_antisymm (not_lt.mp h1) (not_lt.mp h2)
        rw [hx1, abs_zero, sub_zero]; nlinarith [sq_nonneg (y 1)]
    have hCoordSq : (x 1 - y 1) ^ 2 ≤ ‖x - y‖ ^ 2 := by
      have hxy := norm_sq_planar (x - y)
      have h1 : (x - y) 1 = x 1 - y 1 := rfl
      rw [h1] at hxy; nlinarith [sq_nonneg ((x - y) 0)]
    have hBoundSq : ‖remVec‖ ^ 2 ≤ ((1 / 4 : ℝ) * ‖x - y‖) ^ 2 := by
      rw [hSq, mul_pow, mul_pow]; nlinarith
    nlinarith [norm_nonneg remVec, norm_nonneg (x - y)]

/-- Global convergence of the generalized Newton method on the nonsmooth map
`planarPiecewiseShearMap` from `x0 = (1 / 10, 1 / 10)` to its nonsmooth root `0`. -/
theorem planarPiecewiseShearMap_global_convergence :
    let x0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 10, 1 / 10]
    (∃ xSeq : ℕ → EuclideanSpace ℝ (Fin 2),
      xSeq 0 = x0 ∧ IsGeneralizedNewtonSeq planarPiecewiseShearMap xSeq) ∧
    (∀ xSeq : ℕ → EuclideanSpace ℝ (Fin 2),
      xSeq 0 = x0 → IsGeneralizedNewtonSeq planarPiecewiseShearMap xSeq →
        (∀ k : ℕ, xSeq k ∈ Metric.ball x0 1) ∧
        Tendsto xSeq atTop (𝓝 0) ∧
        (∀ k : ℕ, 1 ≤ k → ‖xSeq k‖ ≤ ‖xSeq k - xSeq (k - 1)‖)) := by
  intro x0
  obtain ⟨hCont, -, h0Mem, -, hReg, hUnif, hα, hInit, hRem⟩ :=
    planarPiecewiseShearMap_kantorovich_hypotheses
  obtain ⟨-, -, hExists, hConv⟩ :=
    kantorovich_global_convergence hCont x0 zero_lt_one hReg hUnif hα hInit hRem
  refine ⟨hExists, fun xSeq hx0 hNewt ↦ ?_⟩
  obtain ⟨xBar, -, -, hUniq, hInBall, -, hxLim, hErr⟩ := hConv xSeq hx0 hNewt
  have hxBar0 : xBar = 0 := (hUniq 0 h0Mem planarPiecewiseShearMap_zero).symm
  subst hxBar0
  refine ⟨hInBall, hxLim, fun k hk1 ↦ ?_⟩
  have hk := hErr k hk1; norm_num at hk; simpa using hk

end PlanarExample

end Papers.arxiv_1009_0410
