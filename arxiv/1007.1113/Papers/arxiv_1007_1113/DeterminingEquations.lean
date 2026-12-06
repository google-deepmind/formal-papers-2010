module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mehdi Nadjafikhah, Saeed Dodangeh, "Group
   analysis for generalized reaction-diffusion convection equation", arXiv:1007.1113v1,
   https://arxiv.org/abs/1007.1113v1. Original paper copyright (c) 2010 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.EvolutionSymmetry.EvolutionPde

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Determining Equations for the Generalized Reaction-Diffusion-Convection Equation

Formalization of Sections 1 and 2 of Mehdi Nadjafikhah and Saeed Dodangeh,
"Group analysis for generalized reaction-diffusion convection equation", `arXiv:1007.1113v1`
(`EG.tex`), under standard Lean axioms.

## Main declarations

* `grdcEq`, `grdcEq_def`, `grdcEq_eq_zero_iff`, `grdcEq_jet2Ext2D_eq`: the generalized
  reaction-diffusion-convection (G-RDC) differential function
  `Δ = u_t - (f_x u_x + f_u u_x^2 + f u_{xx} + h u_x + k)` and its jet-extension identity
  `u_t - ((f(x, u) u_x)_x + h(x, u) u_x + k(x, u))`.
* `oneParamGroupTaylor1`, `oneParamGroupTaylor2`: first-order (`o(ε)`) and `C²` second-order
  (`O(ε²)`) Taylor expansions of an infinitesimal one-parameter group flow in `(x, t, u)`
  coordinates.
* `prolongationCoeff_characteristic`: characteristic prolongation formulas for `φ^x`, `φ^t`,
  `φ^{xx}`, `φ^{xt}`, and `φ^{tt}` (including third-derivative cancellation).
* `grdcSymmetryCriterion`: infinitesimal symmetry criterion on the second-order jet locus.
* `prolong2Action_grdcEq_eq`, `prolong2Action_grdcEq_table1`: second prolongation action on
  `grdcEq` and its exact 13-monomial pre-substitution expansion, together with explicit
  counterexamples (`table1_erratum_uxut`, `table1_erratum_ux2ut`, `table1_erratum_uxt_uxuxt`,
  `table1_erratum_uxxux2`) documenting four typographical discrepancies in Table 1.
* `grdcRestrictedDetermining_sufficient`, `grdcFullDetermining_iff`,
  `grdcRestrictedDetermining_not_necessary`: sufficiency of the paper's restricted determining
  system (`φ_u = η_t`), exact necessity and sufficiency of the full determining system
  `IsGrdcDeterminingAt` when `f ≠ 0`, and explicit heat-equation counterexamples (`u ∂_u` and
  `x ∂_x + 2 t ∂_t`) demonstrating that `φ_u = η_t` is not necessary for invariance.

## Source correspondence

* Section 1, Eq. (1.1) (`grdcEq`, `grdcEq_jet2Ext2D_eq`).
* Section 2, Eq. (2.2) (`oneParamGroupTaylor1`, `oneParamGroupTaylor2`).
* Section 2, Eq. (2.3) (`grdcSymmetryCriterion`).
* Section 2, Eq. (2.4) (`prolongationCoeff_characteristic`).
* Section 2, Eq. (2.5) (`prolong2Action_grdcEq_eq`, `prolong2Action_grdcEq_eq_zero_iff`).
* Section 2, Table 1 (`prolong2Action_grdcEq_table1`, `table1_erratum_*`).
* Section 2, Eq. (2.6) (`grdcRestrictedDetermining_sufficient`,
  `isRestrictedGrdcDeterminingAt_iff_paper`, `grdcFullDetermining_iff`,
  `grdcRestrictedDetermining_not_necessary`).

## Formalization notes

1. Table 1 (`u_x u_t` row): the paper prints `\xi_u - f_x \eta_u - 2 f_u \eta_x - f \eta_{xu} -
   h \eta_u`, missing a factor of `2` on `f \eta_{xu}` (the true negated coefficient is
   `\xi_u - f_x \eta_u - 2 f_u \eta_x - 2 f \eta_{xu} - h \eta_u`; see `table1_erratum_uxut`).
2. Table 1 (`u_x^2 u_t` row): the paper prints `2 f_u \eta_u - f \eta_{uu}`, with the wrong sign
   on `f \eta_{uu}` (the true pre-substitution coefficient is `2 f_u \eta_u + f \eta_{uu}`; see
   `table1_erratum_ux2ut`).
3. Table 1 (`u_x u_{xt}` row): the paper assigns `2 f \eta_x` to `u_x u_{xt}` and omits `u_{xt}`.
   In the pre-substitution expansion, `2 f \eta_x` is the coefficient of `u_{xt}`, while
   `u_x u_{xt}` has coefficient `2 f \eta_u` (see `table1_erratum_uxt_uxuxt`).
4. Table 1 (`u_{xx} u_x^2` row): the paper includes a spurious `u_{xx} u_x^2` row with
   coefficient `2 f \eta_u`; no `u_{xx} u_x^2` monomial appears before substituting `u_t` (see
   `table1_erratum_uxxux2`).
5. System Eq. (2.6): reading `\varphi_u - \eta_t = 0` directly from the pre-substitution
   `u_t` entry yields a sufficient determining system (`IsRestrictedGrdcDeterminingAt`) that is
   not necessary once `u_t` is eliminated on shell (`u \partial_u` and
   `x \partial_x + 2 t \partial_t` are symmetries of the 1D heat equation violating
   `\varphi_u = \eta_t` everywhere; see `grdcRestrictedDetermining_not_necessary`).
-/

public section

namespace Papers.arxiv_1007_1113

open Filter Topology EvolutionSymmetry
open scoped ContDiff

/-! ### 1. The G-RDC differential function -/

/-- The second-order generalized reaction-diffusion-convection (G-RDC) differential function
`Δ = u_t - (f_x u_x + f_u u_x^2 + f u_{xx} + h u_x + k)`. -/
noncomputable def grdcEq (f h k : ℝ × ℝ → ℝ) : Jet2Pt2D → ℝ := grdcDelta f h k

/-- Definitional unfolding of `grdcEq` to `EvolutionSymmetry.grdcDelta`. -/
lemma grdcEq_def (f h k : ℝ × ℝ → ℝ) : grdcEq f h k = grdcDelta f h k := by rfl

/-- Pointwise evaluation identity for `grdcEq`. -/
lemma grdcEq_apply (f h k : ℝ × ℝ → ℝ) (q2 : Jet2Pt2D) :
    grdcEq f h k q2 = grdcDelta f h k q2 := by rfl

/-- Equivalence between vanishing of `grdcEq` on a 2-jet point and the evolution PDE relation
`u_t = f_x u_x + f_u u_x^2 + f u_{xx} + h u_x + k`. -/
lemma grdcEq_eq_zero_iff (f h k : ℝ × ℝ → ℝ) (q2 : Jet2Pt2D) :
    grdcEq f h k q2 = 0 ↔ q2.2.1.2 =
      partial1 f (q2.1.1, q2.1.2.2) * q2.2.1.1 + partial2 f (q2.1.1, q2.1.2.2) * q2.2.1.1 ^ 2 +
        f (q2.1.1, q2.1.2.2) * q2.2.2.1 + h (q2.1.1, q2.1.2.2) * q2.2.1.1 +
        k (q2.1.1, q2.1.2.2) :=
  grdcDelta_eq_zero_iff f h k q2

/-- On the second jet extension of a function `u : ℝ × ℝ → ℝ` twice differentiable in `x`,
`grdcEq` evaluates to `u_t - ((f(x, u) u_x)_x + h(x, u) u_x + k(x, u))`. -/
theorem grdcEq_jet2Ext2D_eq (f h k u : ℝ × ℝ → ℝ) {x t : ℝ}
    (hu_x : DifferentiableAt ℝ (fun τ ↦ u (τ, t)) x)
    (hu_xx : DifferentiableAt ℝ (fun ξ ↦ deriv (fun τ ↦ u (τ, t)) ξ) x)
    (hf : DifferentiableAt ℝ f (x, u (x, t))) :
    grdcEq f h k (jet2Ext2D u x t) = deriv (fun τ ↦ u (x, τ)) t -
      (deriv (fun ξ ↦ f (ξ, u (ξ, t)) * deriv (fun τ ↦ u (τ, t)) ξ) x +
        h (x, u (x, t)) * deriv (fun τ ↦ u (τ, t)) x + k (x, u (x, t))) :=
  grdcDelta_jet2Ext2D_eq f h k u hu_x hu_xx hf

/-! ### 2. Infinitesimal flow, second prolongation, and symmetry criterion -/

/-- First-order Taylor expansion of an infinitesimal one-parameter group transformation
`Φ ε (x, t, u)` generated by `X = ξ ∂_x + η ∂_t + φ ∂_u` as `ε → 0`. -/
theorem oneParamGroupTaylor1 {X : PointVectorField2D} {Φ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    {x t u : ℝ} (hΦ : X.IsInfinitesimalFlowAt Φ (x, t, u)) :
    (fun ε : ℝ ↦ Φ ε (x, t, u) -
      ((x, t, u) + ε • (X.xi (x, t, u), X.eta (x, t, u), X.phi (x, t, u)))) =o[𝓝 0] id ∧
    (fun ε : ℝ ↦ (Φ ε (x, t, u)).1 - (x + ε * X.xi (x, t, u))) =o[𝓝 0] id ∧
    (fun ε : ℝ ↦ (Φ ε (x, t, u)).2.1 - (t + ε * X.eta (x, t, u))) =o[𝓝 0] id ∧
    (fun ε : ℝ ↦ (Φ ε (x, t, u)).2.2 - (u + ε * X.phi (x, t, u))) =o[𝓝 0] id :=
  ⟨hΦ.isLittleO_sub, hΦ.isLittleO_sub_fst, hΦ.isLittleO_sub_snd_fst, hΦ.isLittleO_sub_snd_snd⟩

private lemma taylor2_isBigO {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} {v₀ : E} (hg : HasDerivAt g v₀ 0) (hC2 : ContDiffAt ℝ 2 g 0) :
    (fun ε : ℝ ↦ g ε - (g 0 + ε • v₀)) =O[𝓝 0] (fun ε : ℝ ↦ ε ^ 2) := by
  have hderiv_ev : ∀ᶠ y in 𝓝 (0 : ℝ), DifferentiableAt ℝ g y :=
    ((hC2.of_le (by norm_num)).eventually (by norm_num)).mono
      fun _ hy ↦ hy.differentiableAt one_ne_zero
  have hderiv_diff : DifferentiableAt ℝ (deriv g) 0 := by
    have h1 : ContDiffAt ℝ 1 (deriv g) 0 := by
      have hfd := hC2.fderiv_right (m := 1) (by norm_num)
      have hev : deriv g = fun y ↦ fderiv ℝ g y 1 := by ext y; rfl
      rw [hev]
      exact hfd.clm_apply contDiffAt_const
    exact h1.differentiableAt one_ne_zero
  have hbig : (fun y : ℝ ↦ deriv g y - v₀) =O[𝓝 (0 : ℝ)] fun y ↦ y := by
    simpa [hg.deriv] using hderiv_diff.isBigO_sub
  obtain ⟨C₀, hC_ev⟩ := hbig.bound
  let C : ℝ := max C₀ 0
  have hC0 : 0 ≤ C := le_max_right C₀ 0
  have hC_ev' : ∀ᶠ y in 𝓝 (0 : ℝ), ‖deriv g y - v₀‖ ≤ C * ‖y‖ :=
    hC_ev.mono fun y hy ↦ hy.trans (mul_le_mul_of_nonneg_right (le_max_left C₀ 0) (norm_nonneg y))
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, ?_⟩
  obtain ⟨δ, hδpos, hδball⟩ := Metric.eventually_nhds_iff_ball.mp (hderiv_ev.and hC_ev')
  refine Metric.eventually_nhds_iff_ball.mpr ⟨δ, hδpos, fun ε hε ↦ ?_⟩
  let h : ℝ → E := fun y ↦ g y - (g 0 + y • v₀)
  have hseg_sub : segment ℝ (0 : ℝ) ε ⊆ Metric.ball (0 : ℝ) δ :=
    (convex_ball (0 : ℝ) δ).segment_subset (Metric.mem_ball_self hδpos) hε
  have hh_diff : ∀ y ∈ segment ℝ (0 : ℝ) ε, DifferentiableAt ℝ h y := by
    intro y hy
    have hlin : DifferentiableAt ℝ (fun z : ℝ ↦ g 0 + z • v₀) y :=
      (differentiableAt_id.smul_const v₀).const_add (g 0)
    exact (hδball y (hseg_sub hy)).1.sub hlin
  have hh_bd : ∀ y ∈ segment ℝ (0 : ℝ) ε, ‖deriv h y‖ ≤ C * ‖ε‖ := by
    intro y hy
    obtain ⟨hy_diff, hy_bd⟩ := hδball y (hseg_sub hy)
    have hlin : HasDerivAt (fun z : ℝ ↦ g 0 + z • v₀) v₀ y := by
      simpa using (hasDerivAt_id y |>.smul_const v₀).const_add (g 0)
    have hderiv_eq : deriv h y = deriv g y - v₀ := (hy_diff.hasDerivAt.sub hlin).deriv
    rw [hderiv_eq]
    rw [segment_eq_image] at hy
    obtain ⟨t, ht, rfl⟩ := hy
    have hnorm_t : ‖(1 - t) • (0 : ℝ) + t • ε‖ ≤ ‖ε‖ := by
      rw [smul_zero, zero_add, smul_eq_mul, norm_mul, Real.norm_of_nonneg ht.1]
      exact mul_le_of_le_one_left (norm_nonneg ε) ht.2
    calc ‖deriv g ((1 - t) • (0 : ℝ) + t • ε) - v₀‖
        ≤ C * ‖(1 - t) • (0 : ℝ) + t • ε‖ := hy_bd
      _ ≤ C * ‖ε‖ := mul_le_mul_of_nonneg_left hnorm_t hC0
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le hh_diff hh_bd
    (convex_segment (0 : ℝ) ε) (left_mem_segment ℝ 0 ε) (right_mem_segment ℝ 0 ε)
  have hh0 : h 0 = 0 := by simp [h]
  rw [hh0, sub_zero, sub_zero] at hmvt
  have hsq : C * ‖ε‖ * ‖ε‖ = C * ‖ε ^ 2‖ := by
    rw [norm_pow, Real.norm_eq_abs]; ring
  exact hmvt.trans_eq hsq

/-- Second-order Taylor expansion (`O(ε²)`) of a `C²` infinitesimal one-parameter group
transformation `Φ ε (x, t, u)` generated by `X = ξ ∂_x + η ∂_t + φ ∂_u` as `ε → 0`. -/
theorem oneParamGroupTaylor2 {X : PointVectorField2D} {Φ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    {x t u : ℝ} (hΦ : X.IsInfinitesimalFlowAt Φ (x, t, u))
    (hC2 : ContDiffAt ℝ 2 (fun ε ↦ Φ ε (x, t, u)) 0) :
    (fun ε : ℝ ↦ Φ ε (x, t, u) -
      ((x, t, u) + ε • (X.xi (x, t, u), X.eta (x, t, u), X.phi (x, t, u)))) =O[𝓝 0]
        (fun ε : ℝ ↦ ε ^ 2) ∧
    (fun ε : ℝ ↦ (Φ ε (x, t, u)).1 - (x + ε * X.xi (x, t, u))) =O[𝓝 0]
        (fun ε : ℝ ↦ ε ^ 2) ∧
    (fun ε : ℝ ↦ (Φ ε (x, t, u)).2.1 - (t + ε * X.eta (x, t, u))) =O[𝓝 0]
        (fun ε : ℝ ↦ ε ^ 2) ∧
    (fun ε : ℝ ↦ (Φ ε (x, t, u)).2.2 - (u + ε * X.phi (x, t, u))) =O[𝓝 0]
        (fun ε : ℝ ↦ ε ^ 2) := by
  have hmain := taylor2_isBigO hΦ.hasDerivAt hC2
  have h1 := taylor2_isBigO hΦ.hasDerivAt_fst (contDiffAt_fst.comp 0 hC2)
  have h2 := taylor2_isBigO hΦ.hasDerivAt_snd_fst
    ((contDiffAt_fst.comp _ contDiffAt_snd).comp 0 hC2)
  have h3 := taylor2_isBigO hΦ.hasDerivAt_snd_snd
    ((contDiffAt_snd.comp _ contDiffAt_snd).comp 0 hC2)
  have h0_eq : Φ 0 (x, t, u) = (x, t, u) := hΦ.map_zero
  have h01 : (Φ 0 (x, t, u)).1 = x := congrArg Prod.fst h0_eq
  have h02 : (Φ 0 (x, t, u)).2.1 = t := congrArg (fun p ↦ p.2.1) h0_eq
  have h03 : (Φ 0 (x, t, u)).2.2 = u := congrArg (fun p ↦ p.2.2) h0_eq
  rw [h0_eq] at hmain
  rw [h01] at h1
  rw [h02] at h2
  rw [h03] at h3
  exact ⟨hmain, by simpa [smul_eq_mul] using h1, by simpa [smul_eq_mul] using h2,
    by simpa [smul_eq_mul] using h3⟩

/-- Characteristic formulas for the first and second prolongation coefficients `φ^x`, `φ^t`,
`φ^{xx}`, `φ^{xt}`, and `φ^{tt}` in terms of the evolutionary characteristic
`Q = φ - ξ u_x - η u_t` for a `C²` point vector field `X`. -/
theorem prolongationCoeff_characteristic {X : PointVectorField2D} {q3 : Jet3Pt2D}
    (hxi : ContDiffAt ℝ 2 X.xi q3.1.1) (heta : ContDiffAt ℝ 2 X.eta q3.1.1)
    (hphi : ContDiffAt ℝ 2 X.phi q3.1.1) :
    X.prolongX (j2ToJ1 q3.1) = totalDerivJ1X X.characteristic q3.1 +
        X.xi q3.1.1 * q3.1.2.2.1 + X.eta q3.1.1 * q3.1.2.2.2.1 ∧
    X.prolongT (j2ToJ1 q3.1) = totalDerivJ1T X.characteristic q3.1 +
        X.xi q3.1.1 * q3.1.2.2.2.1 + X.eta q3.1.1 * q3.1.2.2.2.2 ∧
    X.prolongXX q3.1 = totalDerivJ2X (fun q2 ↦ totalDerivJ1X X.characteristic q2) q3 +
        X.xi q3.1.1 * q3.2.1 + X.eta q3.1.1 * q3.2.2.1 ∧
    X.prolongXT q3.1 = totalDerivJ2X (fun q2 ↦ totalDerivJ1T X.characteristic q2) q3 +
        X.xi q3.1.1 * q3.2.2.1 + X.eta q3.1.1 * q3.2.2.2.1 ∧
    X.prolongTT q3.1 = totalDerivJ2T (fun q2 ↦ totalDerivJ1T X.characteristic q2) q3 +
        X.xi q3.1.1 * q3.2.2.2.1 + X.eta q3.1.1 * q3.2.2.2.2 := by
  have hxid : DifferentiableAt ℝ X.xi q3.1.1 := hxi.differentiableAt (by norm_num)
  have hetad : DifferentiableAt ℝ X.eta q3.1.1 := heta.differentiableAt (by norm_num)
  have hphid : DifferentiableAt ℝ X.phi q3.1.1 := hphi.differentiableAt (by norm_num)
  exact ⟨X.prolongX_eq_characteristic hxid hetad hphid,
    X.prolongT_eq_characteristic hxid hetad hphid,
    (X.prolongXX_eq_characteristic hxi heta hphi).symm,
    (X.prolongXT_eq_characteristic hxi heta hphi).symm,
    (X.prolongTT_eq_characteristic hxi heta hphi).symm⟩

/-- Infinitesimal symmetry criterion for the G-RDC equation over `U ⊆ ℝ × ℝ × ℝ`:
`X^{(2)} Δ = 0` everywhere on the second-order jet locus `{q_2 | q_2.1 ∈ U ∧ Δ(q_2) = 0}`. -/
theorem grdcSymmetryCriterion (U : Set (ℝ × ℝ × ℝ)) (X : PointVectorField2D)
    (f h k : ℝ × ℝ → ℝ) :
    IsSecondOrderPdeSymmetryOn U X (grdcEq f h k) ↔
      ∀ q2 : Jet2Pt2D, q2.1 ∈ U → grdcEq f h k q2 = 0 →
        X.prolong2Action (grdcEq f h k) q2 = 0 :=
  isSecondOrderPdeSymmetryOn_iff U X (grdcEq f h k)

/-- Evaluation of the infinitesimal symmetry criterion along the second jet extension of any
solution `u(x, t)` of the G-RDC equation. -/
theorem grdcSymmetryCriterion_solution {U : Set (ℝ × ℝ × ℝ)} {X : PointVectorField2D}
    {f h k u : ℝ × ℝ → ℝ} (hSym : IsSecondOrderPdeSymmetryOn U X (grdcEq f h k))
    {x t : ℝ} (hmem : (x, t, u (x, t)) ∈ U) (hsol : grdcEq f h k (jet2Ext2D u x t) = 0) :
    X.prolong2Action (grdcEq f h k) (jet2Ext2D u x t) = 0 :=
  (isSecondOrderPdeSymmetryOn_iff U X (grdcEq f h k)).mp hSym (jet2Ext2D u x t)
    ((jet2Ext2D_fst u x t).symm ▸ hmem) hsol

/-! ### 3. Second prolongation of G-RDC and monomial expansion -/

/-- Exact action of the second prolongation `X^{(2)}` on `grdcEq f h k` at a 2-jet point `q2`. -/
theorem prolong2Action_grdcEq_eq {f h k : ℝ × ℝ → ℝ} {X : PointVectorField2D} {q2 : Jet2Pt2D}
    (hf : ContDiffAt ℝ 2 f (q2.1.1, q2.1.2.2))
    (hh : DifferentiableAt ℝ h (q2.1.1, q2.1.2.2))
    (hk : DifferentiableAt ℝ k (q2.1.1, q2.1.2.2)) :
    X.prolong2Action (grdcEq f h k) q2 = X.prolongT (j2ToJ1 q2) -
      ((partial1 (partial1 f) (q2.1.1, q2.1.2.2) * q2.2.1.1 +
          partial1 (partial2 f) (q2.1.1, q2.1.2.2) * q2.2.1.1 ^ 2 +
          partial1 f (q2.1.1, q2.1.2.2) * q2.2.2.1 +
          partial1 h (q2.1.1, q2.1.2.2) * q2.2.1.1 +
          partial1 k (q2.1.1, q2.1.2.2)) * X.xi q2.1 +
        (partial1 (partial2 f) (q2.1.1, q2.1.2.2) * q2.2.1.1 +
          partial2 (partial2 f) (q2.1.1, q2.1.2.2) * q2.2.1.1 ^ 2 +
          partial2 f (q2.1.1, q2.1.2.2) * q2.2.2.1 +
          partial2 h (q2.1.1, q2.1.2.2) * q2.2.1.1 +
          partial2 k (q2.1.1, q2.1.2.2)) * X.phi q2.1 +
        (partial1 f (q2.1.1, q2.1.2.2) + 2 * partial2 f (q2.1.1, q2.1.2.2) * q2.2.1.1 +
          h (q2.1.1, q2.1.2.2)) * X.prolongX (j2ToJ1 q2) +
        f (q2.1.1, q2.1.2.2) * X.prolongXX q2) := by
  rw [grdcEq_def]
  exact prolong2Action_grdcDelta_eq hf hh hk

/-- Equivalent `φ^t = ...` prolongation identity for `X^{(2)}(grdcEq f h k) = 0`. -/
theorem prolong2Action_grdcEq_eq_zero_iff {f h k : ℝ × ℝ → ℝ} {X : PointVectorField2D}
    {q2 : Jet2Pt2D} (hf : ContDiffAt ℝ 2 f (q2.1.1, q2.1.2.2))
    (hh : DifferentiableAt ℝ h (q2.1.1, q2.1.2.2))
    (hk : DifferentiableAt ℝ k (q2.1.1, q2.1.2.2)) :
    X.prolong2Action (grdcEq f h k) q2 = 0 ↔
      X.prolongT (j2ToJ1 q2) =
        (partial1 (partial1 f) (q2.1.1, q2.1.2.2) * q2.2.1.1 +
          partial1 (partial2 f) (q2.1.1, q2.1.2.2) * q2.2.1.1 ^ 2 +
          partial1 f (q2.1.1, q2.1.2.2) * q2.2.2.1 +
          partial1 k (q2.1.1, q2.1.2.2) +
          partial1 h (q2.1.1, q2.1.2.2) * q2.2.1.1) * X.xi q2.1 +
        (partial1 (partial2 f) (q2.1.1, q2.1.2.2) * q2.2.1.1 +
          partial2 (partial2 f) (q2.1.1, q2.1.2.2) * q2.2.1.1 ^ 2 +
          partial2 f (q2.1.1, q2.1.2.2) * q2.2.2.1 +
          partial2 h (q2.1.1, q2.1.2.2) * q2.2.1.1 +
          partial2 k (q2.1.1, q2.1.2.2)) * X.phi q2.1 +
        (partial1 f (q2.1.1, q2.1.2.2) + 2 * partial2 f (q2.1.1, q2.1.2.2) * q2.2.1.1 +
          h (q2.1.1, q2.1.2.2)) * X.prolongX (j2ToJ1 q2) +
        f (q2.1.1, q2.1.2.2) * X.prolongXX q2 := by
  rw [prolong2Action_grdcEq_eq hf hh hk, sub_eq_zero]
  constructor <;> intro heq <;> linear_combination heq

/-- Exact 13-monomial pre-substitution expansion of `X^{(2)}(grdcEq f h k)` in the jet
monomials `1`, `u_x`, `u_t`, `u_x u_t`, `u_t^2`, `u_x^2`, `u_x^3`, `u_x^2 u_t`, `u_{xx}`,
`u_{xt}`, `u_x u_{xt}`, `u_x u_{xx}`, and `u_t u_{xx}`. -/
theorem prolong2Action_grdcEq_table1 {f h k : ℝ × ℝ → ℝ} {X : PointVectorField2D}
    {q2 : Jet2Pt2D} (hf : ContDiffAt ℝ 2 f (q2.1.1, q2.1.2.2))
    (hh : DifferentiableAt ℝ h (q2.1.1, q2.1.2.2))
    (hk : DifferentiableAt ℝ k (q2.1.1, q2.1.2.2))
    (hxi : ContDiffAt ℝ 2 X.xi q2.1) (heta : ContDiffAt ℝ 2 X.eta q2.1)
    (hphi : ContDiffAt ℝ 2 X.phi q2.1) :
    X.prolong2Action (grdcEq f h k) q2 =
      (partialT X.phi q2.1 - partial1 k (q2.1.1, q2.1.2.2) * X.xi q2.1 -
        partial2 k (q2.1.1, q2.1.2.2) * X.phi q2.1 -
        (partial1 f (q2.1.1, q2.1.2.2) + h (q2.1.1, q2.1.2.2)) * partialX X.phi q2.1 -
        f (q2.1.1, q2.1.2.2) * partialX (partialX X.phi) q2.1) +
      (-partialT X.xi q2.1 -
        (partial1 (partial1 f) (q2.1.1, q2.1.2.2) + partial1 h (q2.1.1, q2.1.2.2)) * X.xi q2.1 -
        (partial1 (partial2 f) (q2.1.1, q2.1.2.2) + partial2 h (q2.1.1, q2.1.2.2)) * X.phi q2.1 -
        (partial1 f (q2.1.1, q2.1.2.2) + h (q2.1.1, q2.1.2.2)) *
          (partialU X.phi q2.1 - partialX X.xi q2.1) -
        2 * partial2 f (q2.1.1, q2.1.2.2) * partialX X.phi q2.1 -
        f (q2.1.1, q2.1.2.2) *
          (2 * partialX (partialU X.phi) q2.1 - partialX (partialX X.xi) q2.1)) * q2.2.1.1 +
      ((partialU X.phi q2.1 - partialT X.eta q2.1) +
        (partial1 f (q2.1.1, q2.1.2.2) + h (q2.1.1, q2.1.2.2)) * partialX X.eta q2.1 +
        f (q2.1.1, q2.1.2.2) * partialX (partialX X.eta) q2.1) * q2.2.1.2 +
      (-partialU X.xi q2.1 +
        (partial1 f (q2.1.1, q2.1.2.2) + h (q2.1.1, q2.1.2.2)) * partialU X.eta q2.1 +
        2 * partial2 f (q2.1.1, q2.1.2.2) * partialX X.eta q2.1 +
        2 * f (q2.1.1, q2.1.2.2) * partialX (partialU X.eta) q2.1) * (q2.2.1.1 * q2.2.1.2) +
      (-partialU X.eta q2.1) * q2.2.1.2 ^ 2 +
      (-partial1 (partial2 f) (q2.1.1, q2.1.2.2) * X.xi q2.1 -
        partial2 (partial2 f) (q2.1.1, q2.1.2.2) * X.phi q2.1 +
        (partial1 f (q2.1.1, q2.1.2.2) + h (q2.1.1, q2.1.2.2)) * partialU X.xi q2.1 -
        2 * partial2 f (q2.1.1, q2.1.2.2) * (partialU X.phi q2.1 - partialX X.xi q2.1) -
        f (q2.1.1, q2.1.2.2) *
          (partialU (partialU X.phi) q2.1 - 2 * partialX (partialU X.xi) q2.1)) * q2.2.1.1 ^ 2 +
      (2 * partial2 f (q2.1.1, q2.1.2.2) * partialU X.xi q2.1 +
        f (q2.1.1, q2.1.2.2) * partialU (partialU X.xi) q2.1) * q2.2.1.1 ^ 3 +
      (2 * partial2 f (q2.1.1, q2.1.2.2) * partialU X.eta q2.1 +
        f (q2.1.1, q2.1.2.2) * partialU (partialU X.eta) q2.1) * (q2.2.1.1 ^ 2 * q2.2.1.2) +
      (-partial1 f (q2.1.1, q2.1.2.2) * X.xi q2.1 - partial2 f (q2.1.1, q2.1.2.2) * X.phi q2.1 -
        f (q2.1.1, q2.1.2.2) * (partialU X.phi q2.1 - 2 * partialX X.xi q2.1)) * q2.2.2.1 +
      2 * f (q2.1.1, q2.1.2.2) * partialX X.eta q2.1 * q2.2.2.2.1 +
      2 * f (q2.1.1, q2.1.2.2) * partialU X.eta q2.1 * (q2.2.1.1 * q2.2.2.2.1) +
      3 * f (q2.1.1, q2.1.2.2) * partialU X.xi q2.1 * (q2.2.1.1 * q2.2.2.1) +
      f (q2.1.1, q2.1.2.2) * partialU X.eta q2.1 * (q2.2.1.2 * q2.2.2.1) := by
  rw [grdcEq_def]
  exact prolong2Action_grdcDelta_expanded hf hh hk hxi heta hphi

/-! ### 4. Concrete counterexamples to four typographical discrepancies in Table 1 -/

section Table1Errata

private lemma partialX_mul_xu :
    partialX (fun p : ℝ × ℝ × ℝ ↦ p.1 * p.2.2) = fun p ↦ p.2.2 := by
  ext p
  rw [partialX_def]
  exact ((hasDerivAt_id p.1).mul_const p.2.2).deriv.trans (one_mul _)

private lemma partialT_mul_xu :
    partialT (fun p : ℝ × ℝ × ℝ ↦ p.1 * p.2.2) = 0 := by
  ext p; simp [partialT_def]

private lemma partialU_mul_xu :
    partialU (fun p : ℝ × ℝ × ℝ ↦ p.1 * p.2.2) = fun p ↦ p.1 := by
  ext p
  rw [partialU_def]
  exact ((hasDerivAt_id p.2.2).const_mul p.1).deriv.trans (mul_one _)

private lemma partialX_sq_u :
    partialX (fun p : ℝ × ℝ × ℝ ↦ p.2.2 ^ 2) = 0 := by
  ext p; simp [partialX_def]

private lemma partialT_sq_u :
    partialT (fun p : ℝ × ℝ × ℝ ↦ p.2.2 ^ 2) = 0 := by
  ext p; simp [partialT_def]

private lemma partialU_sq_u :
    partialU (fun p : ℝ × ℝ × ℝ ↦ p.2.2 ^ 2) = fun p ↦ 2 * p.2.2 := by
  ext p
  rw [partialU_def]
  have hd : HasDerivAt (fun τ : ℝ ↦ τ ^ 2) (2 * p.2.2 ^ 1) p.2.2 := hasDerivAt_pow 2 p.2.2
  simp [hd.deriv]

private lemma partial_const_1 :
    partial1 (fun _ : ℝ × ℝ ↦ (1 : ℝ)) = 0 ∧
    partial2 (fun _ : ℝ × ℝ ↦ (1 : ℝ)) = 0 ∧
    partialX (0 : ℝ × ℝ × ℝ → ℝ) = 0 ∧
    partialT (0 : ℝ × ℝ × ℝ → ℝ) = 0 ∧
    partialU (0 : ℝ × ℝ × ℝ → ℝ) = 0 :=
  ⟨funext fun _ ↦ partial1_const 1 _, funext fun _ ↦ partial2_const 1 _,
    funext fun _ ↦ partialX_zero _, funext fun _ ↦ partialT_zero _,
    funext fun _ ↦ partialU_zero _⟩

/-- First monomial-expansion discrepancy: for `f = 1`, `h = 0`, `k = 0`, and smooth
`X = x u ∂_t`, at `q2 = ((0, 0, 0), (1, 1), (0, 0, 0))` the true prolongation action equals `2`
(reflecting the true `u_x u_t` coefficient `2 f η_{xu}`, or `-2 f η_{xu}` negated), whereas
`ξ_u - f_x η_u - 2 f_u η_x - f η_{xu} - h η_u` evaluates to `-1`. -/
theorem table1_erratum_uxut :
    let f : ℝ × ℝ → ℝ := fun _ ↦ 1
    let X : PointVectorField2D := ⟨0, fun p ↦ p.1 * p.2.2, 0⟩
    let q2 : Jet2Pt2D := ((0, 0, 0), (1, 1), (0, 0, 0))
    ContDiff ℝ ⊤ X.xi ∧ ContDiff ℝ ⊤ X.eta ∧ ContDiff ℝ ⊤ X.phi ∧
      X.prolong2Action (grdcEq f 0 0) q2 = 2 ∧
      (partialU X.xi q2.1 - partial1 f (q2.1.1, q2.1.2.2) * partialU X.eta q2.1 -
        2 * partial2 f (q2.1.1, q2.1.2.2) * partialX X.eta q2.1 -
        f (q2.1.1, q2.1.2.2) * partialX (partialU X.eta) q2.1 -
        (0 : ℝ × ℝ → ℝ) (q2.1.1, q2.1.2.2) * partialU X.eta q2.1 = -1) := by
  intro f X q2
  have hη : ContDiff ℝ ⊤ X.eta := contDiff_fst.mul contDiff_snd.snd
  refine ⟨contDiff_const, hη, contDiff_const, ?_, ?_⟩
  · have hact := prolong2Action_grdcEq_table1 (f := f) (h := 0) (k := 0) (X := X) (q2 := q2)
      contDiffAt_const (differentiableAt_const _) (differentiableAt_const _)
      contDiffAt_const (hη.contDiffAt.of_le le_top) contDiffAt_const
    rcases partial_const_1 with ⟨hp1, hp2, hpX0, hpT0, hpU0⟩
    have hX : X.xi = 0 ∧ X.eta = (fun p ↦ p.1 * p.2.2) ∧ X.phi = 0 := ⟨rfl, rfl, rfl⟩
    rw [hact, hX.1, hX.2.1, hX.2.2, hp1, hp2, hpX0, hpT0, hpU0,
      partialX_mul_xu, partialT_mul_xu, partialU_mul_xu]
    simp [f, q2]
  · simp [f, X, q2, partialU_mul_xu]

/-- Second monomial-expansion discrepancy: for the smooth vector field `X = u^2 ∂_t`, the true
`u_x^2 u_t` coefficient is `2 f_u η_u + f η_{uu}` rather than `2 f_u η_u - f η_{uu}`. On
`f = 1, h = 0, k = 0` at `((0, 0, 0), (1, 1), (0, 0, 0))` the action is `2` while
`2 f_u η_u - f η_{uu} = -2`; on `f(x, u) = u, h = 0, k = 0` at `p = (0, 0, 1)` the extracted
`u_x^2 u_t` coefficient is `6` while `2 f_u η_u - f η_{uu} = 2` (so neither `+` nor `-` sign
matches). -/
theorem table1_erratum_ux2ut :
    let X : PointVectorField2D := ⟨0, fun p ↦ p.2.2 ^ 2, 0⟩
    let q2_0 : Jet2Pt2D := ((0, 0, 0), (1, 1), (0, 0, 0))
    let f1 : ℝ × ℝ → ℝ := fun _ ↦ 1
    let f2 : ℝ × ℝ → ℝ := fun z ↦ z.2
    let q2_1 : Jet2Pt2D := ((0, 0, 1), (1, 1), (0, 0, 0))
    let q2_2 : Jet2Pt2D := ((0, 0, 1), (0, 1), (0, 0, 0))
    ContDiff ℝ ⊤ X.xi ∧ ContDiff ℝ ⊤ X.eta ∧ ContDiff ℝ ⊤ X.phi ∧
      X.prolong2Action (grdcEq f1 0 0) q2_0 = 2 ∧
      (2 * partial2 f1 (q2_0.1.1, q2_0.1.2.2) * partialU X.eta q2_0.1 -
        f1 (q2_0.1.1, q2_0.1.2.2) * partialU (partialU X.eta) q2_0.1 = -2) ∧
      (X.prolong2Action (grdcEq f2 0 0) q2_1 - X.prolong2Action (grdcEq f2 0 0) q2_2 = 6 ∧
        2 * partial2 f2 (q2_1.1.1, q2_1.1.2.2) * partialU X.eta q2_1.1 -
          f2 (q2_1.1.1, q2_1.1.2.2) * partialU (partialU X.eta) q2_1.1 = 2) := by
  intro X q2_0 f1 f2 q2_1 q2_2
  have hη : ContDiff ℝ ⊤ X.eta := contDiff_snd.snd.pow 2
  have hf2 : ContDiff ℝ ⊤ f2 := contDiff_snd
  rcases partial_const_1 with ⟨hp1, hp2, hpX0, hpT0, hpU0⟩
  have hf2_1 : partial1 f2 = 0 := funext fun _ ↦ partial1_snd _
  have hf2_2 : partial2 f2 = fun _ ↦ 1 := funext fun _ ↦ partial2_snd _
  have hX : X.xi = 0 ∧ X.eta = (fun p ↦ p.2.2 ^ 2) ∧ X.phi = 0 := ⟨rfl, rfl, rfl⟩
  have hU2 : partialU (fun p : ℝ × ℝ × ℝ ↦ 2 * p.2.2) = fun _ ↦ 2 := by
    ext p; rw [partialU_smul, partialU_snd_snd, mul_one]
  refine ⟨contDiff_const, hη, contDiff_const, ?_, ?_, ?_, ?_⟩
  · have hact := prolong2Action_grdcEq_table1 (f := f1) (h := 0) (k := 0) (X := X) (q2 := q2_0)
      contDiffAt_const (differentiableAt_const _) (differentiableAt_const _)
      contDiffAt_const (hη.contDiffAt.of_le le_top) contDiffAt_const
    rw [hact, hX.1, hX.2.1, hX.2.2, hp1, hp2, hpX0, hpT0, hpU0,
      partialX_sq_u, partialT_sq_u, partialU_sq_u, hU2]
    simp [f1, q2_0]
  · simp [f1, X, q2_0, partialU_sq_u]
  · have hact1 := prolong2Action_grdcEq_table1 (f := f2) (h := 0) (k := 0) (X := X) (q2 := q2_1)
      (hf2.contDiffAt.of_le le_top) (differentiableAt_const _) (differentiableAt_const _)
      contDiffAt_const (hη.contDiffAt.of_le le_top) contDiffAt_const
    have hact2 := prolong2Action_grdcEq_table1 (f := f2) (h := 0) (k := 0) (X := X) (q2 := q2_2)
      (hf2.contDiffAt.of_le le_top) (differentiableAt_const _) (differentiableAt_const _)
      contDiffAt_const (hη.contDiffAt.of_le le_top) contDiffAt_const
    rw [hact1, hact2, hX.1, hX.2.1, hX.2.2, hf2_1, hf2_2, hpX0, hpT0, hpU0,
      partialX_sq_u, partialT_sq_u, partialU_sq_u, hU2]
    simp [f2, q2_1, q2_2]; norm_num
  · simp [f2, X, q2_1, partialU_sq_u]; norm_num

/-- Third monomial-expansion discrepancy: for `f = 1, h = 0, k = 0`,
1) taking smooth `X₁ = x ∂_t` at `q2₁ = ((0, 0, 0), (0, 0), (0, 1, 0))` (where `u_x = 0` and
   `u_{xt} = 1`) yields `X₁^{(2)} Δ = 2`, showing `2 f η_x` belongs to `u_{xt}`, not to
   `u_x u_{xt}`;
2) taking smooth `X₂ = u ∂_t` at `q2₂ = ((0, 0, 0), (1, 0), (0, 1, 0))` (where `u_x = 1` and
   `u_{xt} = 1`) yields `X₂^{(2)} Δ = 2` while `2 f η_x = 0`, showing the true `u_x u_{xt}`
   coefficient is `2 f η_u`. -/
theorem table1_erratum_uxt_uxuxt :
    let f : ℝ × ℝ → ℝ := fun _ ↦ 1
    let X1 : PointVectorField2D := ⟨0, fun p ↦ p.1, 0⟩
    let q2_1 : Jet2Pt2D := ((0, 0, 0), (0, 0), (0, 1, 0))
    let X2 : PointVectorField2D := ⟨0, fun p ↦ p.2.2, 0⟩
    let q2_2 : Jet2Pt2D := ((0, 0, 0), (1, 0), (0, 1, 0))
    ContDiff ℝ ⊤ X1.eta ∧ ContDiff ℝ ⊤ X2.eta ∧
      (X1.prolong2Action (grdcEq f 0 0) q2_1 = 2 ∧
        q2_1.2.1.1 * q2_1.2.2.2.1 = 0 ∧
        2 * f (q2_1.1.1, q2_1.1.2.2) * partialX X1.eta q2_1.1 * q2_1.2.2.2.1 = 2) ∧
      (X2.prolong2Action (grdcEq f 0 0) q2_2 = 2 ∧
        2 * f (q2_2.1.1, q2_2.1.2.2) * partialX X2.eta q2_2.1 = 0 ∧
        2 * f (q2_2.1.1, q2_2.1.2.2) * partialU X2.eta q2_2.1 *
          (q2_2.2.1.1 * q2_2.2.2.2.1) = 2) := by
  intro f X1 q2_1 X2 q2_2
  have hη1 : ContDiff ℝ ⊤ X1.eta := contDiff_fst
  have hη2 : ContDiff ℝ ⊤ X2.eta := contDiff_snd.snd
  rcases partial_const_1 with ⟨hp1, hp2, hpX0, hpT0, hpU0⟩
  refine ⟨hη1, hη2, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · have hact := prolong2Action_grdcEq_table1 (f := f) (h := 0) (k := 0) (X := X1) (q2 := q2_1)
      contDiffAt_const (differentiableAt_const _) (differentiableAt_const _)
      contDiffAt_const (hη1.contDiffAt.of_le le_top) contDiffAt_const
    have hX : X1.xi = 0 ∧ X1.eta = (fun p ↦ p.1) ∧ X1.phi = 0 := ⟨rfl, rfl, rfl⟩
    rw [hact, hX.1, hX.2.1, hX.2.2, hp1, hp2, hpX0, hpT0, hpU0]
    simp [f, q2_1]
  · simp [q2_1]
  · simp [f, X1, q2_1]
  · have hact := prolong2Action_grdcEq_table1 (f := f) (h := 0) (k := 0) (X := X2) (q2 := q2_2)
      contDiffAt_const (differentiableAt_const _) (differentiableAt_const _)
      contDiffAt_const (hη2.contDiffAt.of_le le_top) contDiffAt_const
    have hX : X2.xi = 0 ∧ X2.eta = (fun p ↦ p.2.2) ∧ X2.phi = 0 := ⟨rfl, rfl, rfl⟩
    rw [hact, hX.1, hX.2.1, hX.2.2, hp1, hp2, hpX0, hpT0, hpU0]
    simp [f, q2_2]
  · simp [f, X2, q2_2]
  · simp [f, X2, q2_2]

/-- Fourth monomial-expansion discrepancy: for `f = 1, h = 0, k = 0` and smooth `X = u ∂_t`, along
the jet slice `((0, 0, 0), (u_x, 0), (u_{xx}, 0, 0))` the pre-substitution action vanishes
identically for all `u_x, u_{xx} : ℝ`, whereas `2 f η_u u_{xx} u_x^2 = 2 u_{xx} u_x^2` (evaluating
to `2 ≠ 0` at `u_x = u_{xx} = 1`). Thus no `u_{xx} u_x^2` monomial exists before substituting
`u_t`. -/
theorem table1_erratum_uxxux2 :
    let f : ℝ × ℝ → ℝ := fun _ ↦ 1
    let X : PointVectorField2D := ⟨0, fun p ↦ p.2.2, 0⟩
    ContDiff ℝ ⊤ X.xi ∧ ContDiff ℝ ⊤ X.eta ∧ ContDiff ℝ ⊤ X.phi ∧
      (∀ ux uxx : ℝ,
        X.prolong2Action (grdcEq f 0 0) ((0, 0, 0), (ux, 0), (uxx, 0, 0)) = 0) ∧
      (let q2 : Jet2Pt2D := ((0, 0, 0), (1, 0), (1, 0, 0))
       X.prolong2Action (grdcEq f 0 0) q2 = 0 ∧
         2 * f (q2.1.1, q2.1.2.2) * partialU X.eta q2.1 * (q2.2.2.1 * q2.2.1.1 ^ 2) = 2) := by
  intro f X
  have hη : ContDiff ℝ ⊤ X.eta := contDiff_snd.snd
  have hall : ∀ ux uxx : ℝ,
      X.prolong2Action (grdcEq f 0 0) ((0, 0, 0), (ux, 0), (uxx, 0, 0)) = 0 := by
    intro ux uxx
    have hact := prolong2Action_grdcEq_table1 (f := f) (h := 0) (k := 0) (X := X)
      (q2 := ((0, 0, 0), (ux, 0), (uxx, 0, 0)))
      contDiffAt_const (differentiableAt_const _) (differentiableAt_const _)
      contDiffAt_const (hη.contDiffAt.of_le le_top) contDiffAt_const
    rcases partial_const_1 with ⟨hp1, hp2, hpX0, hpT0, hpU0⟩
    have hX : X.xi = 0 ∧ X.eta = (fun p ↦ p.2.2) ∧ X.phi = 0 := ⟨rfl, rfl, rfl⟩
    rw [hact, hX.1, hX.2.1, hX.2.2, hp1, hp2, hpX0, hpT0, hpU0]
    simp [f]
  refine ⟨contDiff_const, hη, contDiff_const, hall, hall 1 1, ?_⟩
  simp [f, X]

end Table1Errata

/-! ### 5. Determining system: sufficiency vs necessity -/

/-- Exact pointwise equivalence between `IsRestrictedGrdcDeterminingAt` and the determining system
with `φ_u - η_t = 0` substituted directly into the `u_{xx}`, `u_x^2`, and `u_x` equations. -/
theorem isRestrictedGrdcDeterminingAt_iff_paper (f h k : ℝ × ℝ → ℝ) (X : PointVectorField2D)
    (p : ℝ × ℝ × ℝ) :
    IsRestrictedGrdcDeterminingAt f h k X p ↔
      partialX X.eta p = 0 ∧
      partialU X.eta p = 0 ∧
      partialU X.xi p = 0 ∧
      partialU X.phi p - partialT X.eta p = 0 ∧
      partial1 f (p.1, p.2.2) * X.xi p + partial2 f (p.1, p.2.2) * X.phi p +
        f (p.1, p.2.2) * (partialU X.phi p - 2 * partialX X.xi p) = 0 ∧
      partialT X.phi p - partial1 f (p.1, p.2.2) * partialX X.phi p -
        f (p.1, p.2.2) * partialX (partialX X.phi) p -
        h (p.1, p.2.2) * partialX X.phi p -
        partial1 k (p.1, p.2.2) * X.xi p - partial2 k (p.1, p.2.2) * X.phi p = 0 ∧
      partial1 (partial2 f) (p.1, p.2.2) * X.xi p +
        partial2 (partial2 f) (p.1, p.2.2) * X.phi p +
        2 * partial2 f (p.1, p.2.2) * (partialU X.phi p - partialX X.xi p) = 0 ∧
      partialT X.xi p + partial1 (partial1 f) (p.1, p.2.2) * X.xi p +
        partial1 (partial2 f) (p.1, p.2.2) * X.phi p +
        (partial1 f (p.1, p.2.2) + h (p.1, p.2.2)) * (partialU X.phi p - partialX X.xi p) +
        2 * partial2 f (p.1, p.2.2) * partialX X.phi p -
        f (p.1, p.2.2) * partialX (partialX X.xi) p +
        partial1 h (p.1, p.2.2) * X.xi p + partial2 h (p.1, p.2.2) * X.phi p = 0 := by
  rw [isRestrictedGrdcDeterminingAt_iff]
  constructor
  · rintro ⟨r1, r2, r3, r4, r5, r6, r7, r8⟩
    refine ⟨r1, r2, r3, sub_eq_zero.mpr r4, ?_, ?_, ?_, ?_⟩
    · linear_combination r5 + f (p.1, p.2.2) * r4
    · linear_combination r8
    · linear_combination r6 + partial2 f (p.1, p.2.2) * r4
    · linear_combination r7 + (partial1 f (p.1, p.2.2) + h (p.1, p.2.2)) * r4
  · rintro ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩
    have h4 : partialU X.phi p = partialT X.eta p := sub_eq_zero.mp q4
    refine ⟨q1, q2, q3, h4, ?_, ?_, ?_, ?_⟩
    · linear_combination q5 - f (p.1, p.2.2) * h4
    · linear_combination q7 - partial2 f (p.1, p.2.2) * h4
    · linear_combination q8 - (partial1 f (p.1, p.2.2) + h (p.1, p.2.2)) * h4
    · linear_combination q6

/-- Sufficiency of the restricted determining system on an open set `U`. -/
theorem grdcRestrictedDetermining_sufficient {U : Set (ℝ × ℝ × ℝ)} {f h k : ℝ × ℝ → ℝ}
    {X : PointVectorField2D} (hU : IsOpen U)
    (hf : ∀ p ∈ U, ContDiffAt ℝ 2 f (p.1, p.2.2))
    (hh : ∀ p ∈ U, DifferentiableAt ℝ h (p.1, p.2.2))
    (hk : ∀ p ∈ U, DifferentiableAt ℝ k (p.1, p.2.2))
    (hxi : ∀ p ∈ U, ContDiffAt ℝ 2 X.xi p)
    (heta : ∀ p ∈ U, ContDiffAt ℝ 2 X.eta p)
    (hphi : ∀ p ∈ U, ContDiffAt ℝ 2 X.phi p)
    (hres : ∀ p ∈ U, IsRestrictedGrdcDeterminingAt f h k X p) :
    IsSecondOrderPdeSymmetryOn U X (grdcEq f h k) := by
  rw [grdcEq_def]
  exact isSecondOrderPdeSymmetryOn_grdcDelta_of_restricted hU hf hh hk hxi heta hphi hres

/-- Necessary and sufficient determining PDE system for nondegenerate G-RDC equations on an open
set `U` where `f ≠ 0`. -/
theorem grdcFullDetermining_iff {U : Set (ℝ × ℝ × ℝ)} {f h k : ℝ × ℝ → ℝ}
    {X : PointVectorField2D} (hU : IsOpen U) (hf0 : ∀ p ∈ U, f (p.1, p.2.2) ≠ 0)
    (hf : ∀ p ∈ U, ContDiffAt ℝ 2 f (p.1, p.2.2))
    (hh : ∀ p ∈ U, DifferentiableAt ℝ h (p.1, p.2.2))
    (hk : ∀ p ∈ U, DifferentiableAt ℝ k (p.1, p.2.2))
    (hxi : ∀ p ∈ U, ContDiffAt ℝ 2 X.xi p)
    (heta : ∀ p ∈ U, ContDiffAt ℝ 2 X.eta p)
    (hphi : ∀ p ∈ U, ContDiffAt ℝ 2 X.phi p) :
    IsSecondOrderPdeSymmetryOn U X (grdcEq f h k) ↔
      ∀ p ∈ U, IsGrdcDeterminingAt f h k X p := by
  rw [grdcEq_def]
  exact isSecondOrderPdeSymmetryOn_grdcDelta_iff hU hf0 hf hh hk hxi heta hphi

/-- Non-necessity of the restricted determining system (`φ_u = η_t`): on the 1D heat equation
`u_t = u_{xx}` (`f = 1, h = 0, k = 0`), both `u ∂_u` (where `φ_u = 1 ≠ 0 = η_t`) and
`x ∂_x + 2 t ∂_t` (where `φ_u = 0 ≠ 2 = η_t`) are genuine Lie point symmetries over all of
`ℝ × ℝ × ℝ`, yet fail `IsRestrictedGrdcDeterminingAt` at every point `p`. -/
theorem grdcRestrictedDetermining_not_necessary :
    (IsSecondOrderPdeSymmetryOn Set.univ PointVectorField2D.scaleU
        (grdcEq (fun _ ↦ 1) 0 0) ∧
      ∀ p : ℝ × ℝ × ℝ,
        ¬ IsRestrictedGrdcDeterminingAt (fun _ ↦ 1) 0 0 PointVectorField2D.scaleU p) ∧
    (IsSecondOrderPdeSymmetryOn Set.univ
        (PointVectorField2D.scaleX + (2 : ℝ) • PointVectorField2D.scaleT)
        (grdcEq (fun _ ↦ 1) 0 0) ∧
      ∀ p : ℝ × ℝ × ℝ,
        ¬ IsRestrictedGrdcDeterminingAt (fun _ ↦ 1) 0 0
          (PointVectorField2D.scaleX + (2 : ℝ) • PointVectorField2D.scaleT) p) := by
  have h1 : IsSecondOrderPdeSymmetryOn Set.univ PointVectorField2D.scaleU
      (grdcEq (fun _ ↦ 1) 0 0) := by
    rw [grdcEq_def]
    exact isSecondOrderPdeSymmetryOn_grdcDelta_of_determining isOpen_univ
      (fun _ _ ↦ contDiffAt_const) (fun _ _ ↦ differentiableAt_const _)
      (fun _ _ ↦ differentiableAt_const _)
      (fun _ _ ↦ (funext PointVectorField2D.scaleU_xi).symm ▸ contDiffAt_const)
      (fun _ _ ↦ (funext PointVectorField2D.scaleU_eta).symm ▸ contDiffAt_const)
      (fun _ _ ↦ (funext PointVectorField2D.scaleU_phi).symm ▸ contDiffAt_snd.snd)
      fun p _ ↦ isGrdcDeterminingAt_heat_scaleU p
  have h2 : IsSecondOrderPdeSymmetryOn Set.univ
      (PointVectorField2D.scaleX + (2 : ℝ) • PointVectorField2D.scaleT)
      (grdcEq (fun _ ↦ 1) 0 0) := by
    let X := PointVectorField2D.scaleX + (2 : ℝ) • PointVectorField2D.scaleT
    have hxi : X.xi = fun q ↦ q.1 := funext fun q ↦ by simp [X]
    have heta : X.eta = fun q ↦ 2 * q.2.1 := funext fun q ↦ by simp [X]
    have hphi : X.phi = 0 := funext fun q ↦ by simp [X]
    rw [grdcEq_def]
    exact isSecondOrderPdeSymmetryOn_grdcDelta_of_determining isOpen_univ
      (fun _ _ ↦ contDiffAt_const) (fun _ _ ↦ differentiableAt_const _)
      (fun _ _ ↦ differentiableAt_const _)
      (fun _ _ ↦ hxi.symm ▸ contDiffAt_fst)
      (fun _ _ ↦ heta.symm ▸ (contDiffAt_const.mul contDiffAt_snd.fst))
      (fun _ _ ↦ hphi.symm ▸ contDiffAt_const)
      fun p _ ↦ isGrdcDeterminingAt_heat_scaling p
  exact ⟨⟨h1, not_isRestrictedGrdcDeterminingAt_heat_scaleU⟩,
    ⟨h2, not_isRestrictedGrdcDeterminingAt_heat_scaling⟩⟩

end Papers.arxiv_1007_1113

end
