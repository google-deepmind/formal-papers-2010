module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vladimir V. Kisil, "Covariant Transform", arXiv:1011.3947v2, https://arxiv.org/abs/1011.3947v2
(published in J. Phys.: Conf. Ser. 284 (2011), 012038, DOI: 10.1088/1742-6596/284/1/012038).
Original paper copyright (c) 2010 Vladimir V. Kisil, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties
(see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_1011_3947.AffinePDEAndPairing
public import Papers.arxiv_1011_3947.Core
public import Papers.arxiv_1011_3947.SL2DiscreteSeries
public import Papers.arxiv_1011_3947.SL2Geometry
public import Papers.arxiv_1011_3947.SL2PrincipalSeries
public import TauCeti.Geometry.Lie.IntegralCurve

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Geometry.Manifold.MFDeriv.Curve

/-!
# Lie-Group Covariant Transforms, Integral Annihilation, and `SL(2, ℝ)` Hardy Pairing

This module completes the Lie-group and `SL(2, ℝ)` formalization from Vladimir V. Kisil's paper
*"Covariant Transform"* (`arXiv:1011.3947v2`), re-exporting `SL2Geometry`, `SL2DiscreteSeries`,
and `SL2PrincipalSeries` alongside infinitesimal Lie-derivative intertwining (Corollary 24),
integral annihilation by right regular shifts (Corollary 26), and the `SL(2, ℝ)` Hardy boundary
pairing, conformal-invariant resolution of the identity, and weak inverse covariant transform
(Example 32).

## Main declarations

* `lieOneParamCurve`, `leftInvariantLieDeriv`, `leftInvariantLieDeriv_eq_mfderiv`,
  `derivedOperatorRep`, `derivedVectorRep`, `leftInvariantLieDeriv_covariantTransform`,
  `leftInvariantLieDeriv_sum_eq_zero_of_derivedOperatorRep`,
  `leftInvariantLieDeriv_sum_star_eq_zero_of_derivedVectorRep`,
  `cauchy_riemann_units_complex_witness`, `circle_sesquilinear_star_witness`: infinitesimal
  Lie-derivative intertwining, null-solution theorems, and Lie-group witnesses (Corollary 24).
* `waveletTransformLeft`, `integral_star_mul_rightRegularAction_eq_zero`,
  `integral_mul_rightRegularAction_inner_right_eq_zero`: integral annihilation by right regular
  actions on arbitrary measured groups (Corollary 26).
* `sl2HardyInnerIntegral`, `sl2HardySliceIntegral`, `sl2HardyPairing`,
  `sl2HardyPairing_rightRegular_so2`, `sl2HardyPairing_leftRegular_translation`,
  `sl2HardyPairing_leftRegular_dilation`, `sl2HardyPairing_dilation_witness`: unweighted
  `SL(2, ℝ)` Hardy boundary pairing in Iwasawa coordinates (Example 32, eq (16)).
* `HasSL2NormalizedHardyPairing`, `sl2NormalizedHardyPairing`,
  `hasSL2NormalizedHardyPairing_cauchyPlus`, `hasSL2NormalizedHardyPairing_cauchyMinus`,
  `hasSL2NormalizedHardyPairing_cauchySub`, `hasSL2NormalizedHardyPairing_cauchyAdd`,
  `hasSL2NormalizedHardyPairing_leftRegular_conformal`,
  `isLeftInvariantPairing_sl2NormalizedHardyPairing`, `sl2WeakInverse_eq_iff`,
  `sl2WeakInverseCovariantTransform`, `sl2WeakInverseCovariantTransform_covariantTransform`,
  `sl2WeakInverseCovariantTransform_intertwines`: `(2π a)⁻¹`-normalized `SL(2, ℝ)` Hardy pairing,
  conformal `SL(2, ℝ)`-invariant resolution of the identity on `L²(ℝ)`, and weak inverse
  covariant transform reconstruction (Example 32).

## Formalization notes

* Corollary 24: linear fiducial operators `∑ j, a_j • dρ_B^{X_j} F = 0`
  give `∑ j, a_j • L_{X_j} (𝒲 v) = 0`; `\bar{a}_j` arises for `F(v) = ⟪w, v⟫_ℂ`.
* Corollary 26: formalized for Bochner-integrable `a : G → ℂ` and Hilbert-space vectors `w, f : V`
  over any measured group `(G, μ)`: `∫ g, star (a g) * R(g) F h ∂μ = 0` holds for
  `F(g) = ⟪ρ g w, f⟫_ℂ`, whereas `F(g) = ⟪f, ρ g w⟫_ℂ` carries `a g` unconjugated.
* Example 32 (Eq. (16)): unweighted slices scale by `a₀` under left dilation `(a₀, 0, 0)`;
  weighting by `(2π a)⁻¹` restores left `Aff`-invariance and conformal `SL(2, ℝ)`-invariance.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Complex
open scoped MatrixGroups InnerProductSpace Manifold Topology ContDiff

namespace Papers.arxiv_1011_3947

/-! ### Corollary 24: Left-Invariant Lie Derivatives and Smooth Covariant Transforms -/

section LieDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I (minSmoothness ℝ 3) G] [T2Space G] [BoundarylessManifold I G]

/-- Canonical one-parameter subgroup `t ↦ exp(t X)` generated by `X : GroupLieAlgebra I G`. -/
def lieOneParamCurve (X : GroupLieAlgebra I G) (t : ℝ) : G :=
  mulInvariantIntegralCurve (I := I) (G := G) X 1 t

theorem lieOneParamCurve_def (X : GroupLieAlgebra I G) (t : ℝ) :
    lieOneParamCurve I X t = mulInvariantIntegralCurve (I := I) (G := G) X 1 t := rfl

@[simp, grind =]
theorem lieOneParamCurve_apply (X : GroupLieAlgebra I G) (t : ℝ) :
    lieOneParamCurve I X t = mulInvariantIntegralCurve (I := I) (G := G) X 1 t := rfl

theorem lieOneParamCurve_zero (X : GroupLieAlgebra I G) : lieOneParamCurve I X 0 = 1 :=
  mulInvariantIntegralCurve_zero X 1

theorem lieOneParamCurve_add (X : GroupLieAlgebra I G) (s t : ℝ) :
    lieOneParamCurve I X (s + t) = lieOneParamCurve I X s * lieOneParamCurve I X t :=
  mulInvariantIntegralCurve_add X s t

theorem lieOneParamCurve_neg (X : GroupLieAlgebra I G) (t : ℝ) :
    lieOneParamCurve I X (-t) = (lieOneParamCurve I X t)⁻¹ :=
  (inv_eq_of_mul_eq_one_left <| by
    rw [← lieOneParamCurve_add, neg_add_cancel, lieOneParamCurve_zero]).symm

/-- Left-invariant Lie derivative `(L_X Φ)(g) = d/dt|_{t=0} Φ(g * exp(t X))`. -/
def leftInvariantLieDeriv {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (X : GroupLieAlgebra I G) (Φ : G → U) (g : G) : U :=
  deriv (fun t : ℝ ↦ Φ (g * lieOneParamCurve I X t)) 0

theorem leftInvariantLieDeriv_def {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (X : GroupLieAlgebra I G) (Φ : G → U) (g : G) :
    leftInvariantLieDeriv I X Φ g = deriv (fun t : ℝ ↦ Φ (g * lieOneParamCurve I X t)) 0 := rfl

@[simp, grind =]
theorem leftInvariantLieDeriv_apply {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (X : GroupLieAlgebra I G) (Φ : G → U) (g : G) :
    leftInvariantLieDeriv I X Φ g = deriv (fun t : ℝ ↦ Φ (g * lieOneParamCurve I X t)) 0 := rfl

/-- When `Φ : G → U` is manifold-differentiable at `g`, `leftInvariantLieDeriv I X Φ g` equals
the manifold differential applied to the left-invariant vector field `mulInvariantVectorField X g`.
-/
theorem leftInvariantLieDeriv_eq_mfderiv {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (X : GroupLieAlgebra I G) {Φ : G → U} {g : G} (hΦ : MDifferentiableAt I 𝓘(ℝ, U) Φ g) :
    leftInvariantLieDeriv I X Φ g =
      mfderiv I 𝓘(ℝ, U) Φ g (mulInvariantVectorField (I := I) (G := G) X g) := by
  have hcurve := isMIntegralCurve_mulInvariantIntegralCurve (I := I) (G := G) X g 0
  have hcurve_eq : mulInvariantIntegralCurve (I := I) (G := G) X g =
      fun t ↦ g * lieOneParamCurve I X t := mulInvariantIntegralCurve_eq_const_mul X g
  rw [hcurve_eq] at hcurve
  have h0 : g * lieOneParamCurve I X 0 = g := by simp
  have hcurve0 : (fun t : ℝ ↦ g * lieOneParamCurve I X t) 0 = g := h0
  have hderiv := (TauCeti.Manifold.hasDerivAt_comp_curve (hcurve0.symm ▸ hΦ) hcurve).deriv
  dsimp only [Function.comp_def] at hderiv; rwa [h0] at hderiv

/-- Derived representation on fiducial operators `F : V → U`:
`(dρ_B^X F)(v) = d/dt|_{t=0} F(ρ(exp(t X))⁻¹ v)`. -/
def derivedOperatorRep {V U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (ρ : G →* Equiv.Perm V) (X : GroupLieAlgebra I G) (F : V → U) (v : V) : U :=
  deriv (fun t : ℝ ↦ F (ρ (lieOneParamCurve I X t)⁻¹ v)) 0

theorem derivedOperatorRep_def {V U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (ρ : G →* Equiv.Perm V) (X : GroupLieAlgebra I G) (F : V → U) (v : V) :
    derivedOperatorRep I ρ X F v = deriv (fun t : ℝ ↦ F (ρ (lieOneParamCurve I X t)⁻¹ v)) 0 := rfl

/-- Derived representation on vectors `w : V`: `dρ^X w = d/dt|_{t=0} ρ(exp(t X)) w`. -/
def derivedVectorRep {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (ρ : G →* Equiv.Perm V) (X : GroupLieAlgebra I G) (w : V) : V :=
  deriv (fun t : ℝ ↦ ρ (lieOneParamCurve I X t) w) 0

theorem derivedVectorRep_def {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (ρ : G →* Equiv.Perm V) (X : GroupLieAlgebra I G) (w : V) :
    derivedVectorRep I ρ X w = deriv (fun t : ℝ ↦ ρ (lieOneParamCurve I X t) w) 0 := rfl

/-- Exact intertwining between left-invariant Lie derivatives of the covariant transform and the
derived operator representation on `F`: `L_X (𝒲 v) g = (dρ_B^X F)(ρ g⁻¹ v)`. -/
theorem leftInvariantLieDeriv_covariantTransform {V U : Type*} [NormedAddCommGroup U]
    [NormedSpace ℝ U] (ρ : G →* Equiv.Perm V) (F : V → U) (X : GroupLieAlgebra I G)
    (v : V) (g : G) :
    leftInvariantLieDeriv I X (covariantTransform ρ F v) g =
      derivedOperatorRep I ρ X F (ρ g⁻¹ v) := by
  rw [leftInvariantLieDeriv_apply, derivedOperatorRep_def]; congr 1; ext t
  rw [covariantTransform_apply, mul_inv_rev, map_mul, Equiv.Perm.mul_apply]

/-- Linear null-solution theorem (Corollary 24, linear form): if `∑ j ∈ s, a j • dρ_B^{X_j} F = 0`,
then `∑ j ∈ s, a j • L_{X_j} (𝒲 v) g = 0` with the same scalars `a j`. -/
theorem leftInvariantLieDeriv_sum_eq_zero_of_derivedOperatorRep {𝕜 V U ι : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [Semiring 𝕜] [Module 𝕜 U]
    (ρ : G →* Equiv.Perm V) (F : V → U) (s : Finset ι) (a : ι → 𝕜) (X : ι → GroupLieAlgebra I G)
    (hnull : ∀ w : V, (∑ j ∈ s, a j • derivedOperatorRep I ρ (X j) F w) = 0) (v : V) (g : G) :
    (∑ j ∈ s, a j • leftInvariantLieDeriv I (X j) (covariantTransform ρ F v) g) = 0 := by
  simp_rw [leftInvariantLieDeriv_covariantTransform]; exact hnull (ρ g⁻¹ v)

/-- For a unitary complex representation `ρ` and sesquilinear wavelet functional
`F(u) = ⟪w, u⟫_ℂ`, the derived operator action satisfies
`dρ_B^X F u = ⟪dρ^X w, u⟫_ℂ` whenever `t ↦ ρ(exp(t X)) w` is differentiable at `0`. -/
theorem derivedOperatorRep_inner_left {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] (ρ : Representation ℂ G V)
    (hunit : ∀ (g : G) (x y : V), ⟪ρ g x, ρ g y⟫_ℂ = ⟪x, y⟫_ℂ) (X : GroupLieAlgebra I G) (w u : V)
    (hdiff : DifferentiableAt ℝ (fun t : ℝ ↦ ρ (lieOneParamCurve I X t) w) 0) :
    derivedOperatorRep I (repToPermHom ρ) X (fun z ↦ ⟪w, z⟫_ℂ) u =
      ⟪derivedVectorRep I (repToPermHom ρ) X w, u⟫_ℂ := by
  rw [derivedOperatorRep_def, derivedVectorRep_def]
  have heq : (fun t : ℝ ↦ ⟪w, (repToPermHom ρ) (lieOneParamCurve I X t)⁻¹ u⟫_ℂ) =
      fun t : ℝ ↦ ⟪ρ (lieOneParamCurve I X t) w, u⟫_ℂ := funext fun t ↦ by
    rw [repToPermHom_apply, ← hunit (lieOneParamCurve I X t) w (ρ (lieOneParamCurve I X t)⁻¹ u),
      ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
  rw [heq]
  let L : V →L[ℝ] ℂ :=
    (Complex.conjCLE.toContinuousLinearMap.restrictScalars ℝ).comp
      ((innerSL ℂ u).restrictScalars ℝ)
  have hL (x : V) : L x = ⟪x, u⟫_ℂ := by simp [L, inner_conj_symm]
  have hcomp := (L.hasFDerivAt.comp_hasDerivAt 0 hdiff.hasDerivAt).deriv
  have hfn : (L ∘ fun t : ℝ ↦ ρ (lieOneParamCurve I X t) w) =
      fun t : ℝ ↦ ⟪ρ (lieOneParamCurve I X t) w, u⟫_ℂ := funext fun _ ↦ hL _
  rw [hfn] at hcomp; simpa [hL, repToPermHom_apply] using hcomp

/-- Sesquilinear null-solution theorem (Corollary 24, `a_j ↦ \bar{a}_j` form): when
`F(u) = ⟪w, u⟫_ℂ` and the mother wavelet `w` satisfies `∑ j ∈ s, a_j • dρ^{X_j} w = 0`,
the covariant transform `𝒲 v` satisfies `∑ j ∈ s, star (a_j) * L_{X_j} (𝒲 v) g = 0`. -/
theorem leftInvariantLieDeriv_sum_star_eq_zero_of_derivedVectorRep {V ι : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] (ρ : Representation ℂ G V)
    (hunit : ∀ (g : G) (x y : V), ⟪ρ g x, ρ g y⟫_ℂ = ⟪x, y⟫_ℂ)
    (s : Finset ι) (a : ι → ℂ) (X : ι → GroupLieAlgebra I G) (w : V)
    (hdiff : ∀ j ∈ s, DifferentiableAt ℝ (fun t : ℝ ↦ ρ (lieOneParamCurve I (X j) t) w) 0)
    (hnull : (∑ j ∈ s, a j • derivedVectorRep I (repToPermHom ρ) (X j) w) = 0)
    (v : V) (g : G) :
    (∑ j ∈ s, star (a j) *
      leftInvariantLieDeriv I (X j) (covariantTransformRep ρ (fun z ↦ ⟪w, z⟫_ℂ) v) g) = 0 := by
  have hsum : (∑ j ∈ s, star (a j) *
      leftInvariantLieDeriv I (X j) (covariantTransformRep ρ (fun z ↦ ⟪w, z⟫_ℂ) v) g) =
      ⟪∑ j ∈ s, a j • derivedVectorRep I (repToPermHom ρ) (X j) w, ρ g⁻¹ v⟫_ℂ := by
    rw [sum_inner]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [covariantTransformRep_eq_covariantTransform, leftInvariantLieDeriv_covariantTransform,
      repToPermHom_apply, derivedOperatorRep_inner_left I ρ hunit (X j) w (ρ g⁻¹ v) (hdiff j hj),
      inner_smul_left, Complex.star_def]
  rw [hsum, hnull, inner_zero_left]

end LieDerivative

/-! ### Concrete Non-Vacuous Witnesses for Corollary 24 -/

section LieDerivativeWitnesses

attribute [local instance] finrank_real_complex_fact'

/-- Concrete linear 2D Cauchy-Riemann witness on `ℂˣ`: `X₁ = 1, X₂ = i` and `F = id : ℂ → ℂ`
yield `(L_{1} + i L_{i}) (𝒲 v) = 0` on `ℂˣ`. -/
theorem cauchy_riemann_units_complex_witness (v : ℂ) (g : ℂˣ) :
    let ρ : Representation ℂ ℂˣ ℂ :=
      { toFun z := (z : ℂ) • (1 : ℂ →ₗ[ℂ] ℂ)
        map_one' := by ext1; simp
        map_mul' z₁ z₂ := by ext1; simp [mul_comm] }
    let X₁ : GroupLieAlgebra 𝓘(ℝ, ℂ) ℂˣ := (1 : ℂ)
    let Xᵢ : GroupLieAlgebra 𝓘(ℝ, ℂ) ℂˣ := Complex.I
    leftInvariantLieDeriv 𝓘(ℝ, ℂ) (G := ℂˣ) X₁
        (covariantTransformRep ρ (id : ℂ → ℂ) v) g +
      Complex.I * leftInvariantLieDeriv 𝓘(ℝ, ℂ) (G := ℂˣ) Xᵢ
        (covariantTransformRep ρ (id : ℂ → ℂ) v) g = 0 := by
  intro ρ X₁ Xᵢ
  have hder (X : GroupLieAlgebra 𝓘(ℝ, ℂ) ℂˣ) :
      HasDerivAt (fun t : ℝ ↦ (lieOneParamCurve (G := ℂˣ) 𝓘(ℝ, ℂ) X t : ℂ)) (X : ℂ) 0 := by
    have h0 := hasDerivAt_extChartAt_mulInvariantIntegralCurve_zero (I := 𝓘(ℝ, ℂ)) (G := ℂˣ)
      (X : ℂ)
    have hfn : ((extChartAt 𝓘(ℝ, ℂ) (1 : ℂˣ)) ∘
        mulInvariantIntegralCurve (I := 𝓘(ℝ, ℂ)) (G := ℂˣ) X 1) =
        fun t : ℝ ↦ (lieOneParamCurve (G := ℂˣ) 𝓘(ℝ, ℂ) X t : ℂ) := funext fun _ ↦ rfl
    rwa [hfn] at h0
  have hinv_der (X : GroupLieAlgebra 𝓘(ℝ, ℂ) ℂˣ) :
      HasDerivAt (fun t : ℝ ↦ (lieOneParamCurve (G := ℂˣ) 𝓘(ℝ, ℂ) X t : ℂ)⁻¹)
        (-(show ℂ from X)) 0 := by
    have h0 : (lieOneParamCurve (G := ℂˣ) 𝓘(ℝ, ℂ) X 0 : ℂ) = 1 := by
      rw [lieOneParamCurve_zero]; simp
    convert (hder X).inv (by simp) using 1; simp
  have hd (X : GroupLieAlgebra 𝓘(ℝ, ℂ) ℂˣ) :
      derivedOperatorRep 𝓘(ℝ, ℂ) (repToPermHom ρ) X (id : ℂ → ℂ) (ρ g⁻¹ v) =
        (-(show ℂ from X)) * (ρ g⁻¹ v) := by
    have hprod := (hinv_der X).mul_const (ρ g⁻¹ v)
    have hfn : (fun t : ℝ ↦ (lieOneParamCurve (G := ℂˣ) 𝓘(ℝ, ℂ) X t : ℂ)⁻¹ * (ρ g⁻¹ v)) =
        fun t : ℝ ↦ (id : ℂ → ℂ) ((repToPermHom ρ) (lieOneParamCurve (G := ℂˣ) 𝓘(ℝ, ℂ) X t)⁻¹
          (ρ g⁻¹ v)) := funext fun _ ↦ by simp [ρ, Units.val_inv_eq_inv_val]
    rw [derivedOperatorRep_def, ← hfn]; exact hprod.deriv
  rw [covariantTransformRep_eq_covariantTransform, leftInvariantLieDeriv_covariantTransform,
    leftInvariantLieDeriv_covariantTransform, repToPermHom_apply, hd X₁, hd Xᵢ]
  dsimp only [X₁, Xᵢ]; ring_nf; simp [Complex.I_sq]

/-- Concrete unitary sesquilinear witness on `Circle` with `a₁ = 2 i`, `a₂ = -i`, witnessing
the conjugate coefficients `star a₁ = -2 i ≠ a₁` and `star a₂ = i ≠ a₂` in Corollary 24. -/
theorem circle_sesquilinear_star_witness (v : ℂ) (g : Circle) :
    let _ : LieGroup (𝓡 1) (minSmoothness ℝ 3) Circle :=
      LieGroup.of_le (I := 𝓡 1) (G := Circle) (m := minSmoothness ℝ 3) (n := ω) (by simp)
    let ρ : Representation ℂ Circle ℂ :=
      { toFun z := (z : ℂ) • (1 : ℂ →ₗ[ℂ] ℂ)
        map_one' := by ext1; simp
        map_mul' z₁ z₂ := by ext1; simp [mul_comm] }
    let X₁ : GroupLieAlgebra (𝓡 1) Circle := EuclideanSpace.single 0 (1 : ℝ)
    let X₂ : GroupLieAlgebra (𝓡 1) Circle := (2 : ℝ) • X₁
    let a₁ : ℂ := 2 * Complex.I
    let a₂ : ℂ := -Complex.I
    star a₁ * leftInvariantLieDeriv (𝓡 1) X₁
        (covariantTransformRep ρ (fun z ↦ ⟪(1 : ℂ), z⟫_ℂ) v) g +
      star a₂ * leftInvariantLieDeriv (𝓡 1) X₂
        (covariantTransformRep ρ (fun z ↦ ⟪(1 : ℂ), z⟫_ℂ) v) g = 0 := by
  intro instCircle ρ X₁ X₂ a₁ a₂
  have hunit (z : Circle) (x y : ℂ) : ⟪ρ z x, ρ z y⟫_ℂ = ⟪x, y⟫_ℂ := by
    change ⟪(z : ℂ) • x, (z : ℂ) • y⟫_ℂ = ⟪x, y⟫_ℂ
    rw [inner_smul_left, inner_smul_right]
    have hzz : (starRingEnd ℂ (z : ℂ)) * (z : ℂ) = 1 := by
      rw [Complex.conj_mul', Circle.norm_coe]; simp
    rw [← mul_assoc, hzz, one_mul]
  have hsmooth : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ (fun t : ℝ ↦ lieOneParamCurve (𝓡 1) X₁ t) := by
    simpa [lieOneParamCurve_def] using
      contMDiff_mulInvariantIntegralCurve (I := 𝓡 1) (G := Circle) X₁ (1 : Circle)
  have hcoe_sph : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun z : Metric.sphere (0 : ℂ) 1 ↦ (z : ℂ)) :=
    contMDiff_coe_sphere
  have hcoe : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun z : Circle ↦ (z : ℂ)) := by
    rw [contMDiff_iff] at hcoe_sph ⊢; exact hcoe_sph
  have hsmooth_coe : ContDiff ℝ ∞ (fun t : ℝ ↦ (lieOneParamCurve (G := Circle) (𝓡 1) X₁ t : ℂ)) :=
    (hcoe.comp hsmooth).contDiff
  have hdiff1 : DifferentiableAt ℝ (fun t : ℝ ↦ ρ (lieOneParamCurve (𝓡 1) X₁ t) (1 : ℂ)) 0 := by
    simpa [ρ] using hsmooth_coe.differentiable (by simp) 0
  have hscale : (fun t : ℝ ↦ ρ (lieOneParamCurve (𝓡 1) X₂ t) (1 : ℂ)) =
      fun t : ℝ ↦ ρ (lieOneParamCurve (𝓡 1) X₁ (t * 2)) (1 : ℂ) := by
    ext t; rw [lieOneParamCurve_apply, lieOneParamCurve_apply]
    change ρ (mulInvariantIntegralCurve ((2 : ℝ) • X₁) 1 t) 1 = _
    rw [mulInvariantIntegralCurve_smul]
  have hdiff1' : DifferentiableAt ℝ
      (fun t : ℝ ↦ ρ (lieOneParamCurve (𝓡 1) X₁ t) (1 : ℂ)) ((0 : ℝ) * 2) := by simpa using hdiff1
  have hdiff2 : DifferentiableAt ℝ (fun t : ℝ ↦ ρ (lieOneParamCurve (𝓡 1) X₂ t) (1 : ℂ)) 0 := by
    rw [hscale]; exact hdiff1'.comp (0 : ℝ) (differentiableAt_id.mul_const (2 : ℝ))
  have hder2 : derivedVectorRep (𝓡 1) (repToPermHom ρ) X₂ (1 : ℂ) =
      (2 : ℝ) • derivedVectorRep (𝓡 1) (repToPermHom ρ) X₁ (1 : ℂ) := by
    rw [derivedVectorRep_def, derivedVectorRep_def]; simp_rw [repToPermHom_apply]; rw [hscale]
    have h2 : HasDerivAt (fun t : ℝ ↦ t * 2) 2 (0 : ℝ) := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const (2 : ℝ)
    have hcomp := (hdiff1'.hasDerivAt.scomp (0 : ℝ) h2).deriv
    dsimp only [Function.comp_def] at hcomp; simpa using hcomp
  have hnull : (∑ j ∈ (Finset.univ : Finset (Fin 2)),
      (![a₁, a₂] j) • derivedVectorRep (𝓡 1) (repToPermHom ρ) (![X₁, X₂] j) (1 : ℂ)) = 0 := by
    rw [Fin.sum_univ_two]; dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, a₁, a₂]
    rw [hder2, real_smul]; push_cast; ring
  have hres := leftInvariantLieDeriv_sum_star_eq_zero_of_derivedVectorRep (𝓡 1) ρ hunit
    (Finset.univ : Finset (Fin 2)) ![a₁, a₂] ![X₁, X₂] (1 : ℂ)
    (fun j _ ↦ by fin_cases j <;> assumption) hnull v g
  simpa [Fin.sum_univ_two] using hres

end LieDerivativeWitnesses

/-! ### Corollary 26: Integral Annihilation by Right Regular Actions -/

section IntegralAnnihilation

variable {G V : Type*} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- Wavelet transform `F(g) = ⟪ρ g w, f⟫_ℂ` (matching Mathlib's conjugate-linear first slot). -/
def waveletTransformLeft (ρ : Representation ℂ G V) (w f : V) (g : G) : ℂ := ⟪ρ g w, f⟫_ℂ

theorem waveletTransformLeft_def (ρ : Representation ℂ G V) (w f : V) (g : G) :
    waveletTransformLeft ρ w f g = ⟪ρ g w, f⟫_ℂ := rfl

@[simp, grind =]
theorem waveletTransformLeft_apply (ρ : Representation ℂ G V) (w f : V) (g : G) :
    waveletTransformLeft ρ w f g = ⟪ρ g w, f⟫_ℂ := rfl

/-- When `ρ` is unitary, `waveletTransformLeft ρ w f` equals `covariantTransformRep ρ (⟪w, ·⟫_ℂ) f`.
-/
theorem waveletTransformLeft_eq_covariantTransformRep (ρ : Representation ℂ G V)
    (hunit : ∀ (g : G) (x y : V), ⟪ρ g x, ρ g y⟫_ℂ = ⟪x, y⟫_ℂ) (w f : V) :
    waveletTransformLeft ρ w f = covariantTransformRep ρ (fun v ↦ ⟪w, v⟫_ℂ) f := by
  ext g
  rw [covariantTransformRep_eq_covariantTransform,
    covariantTransform_inner_left (repToPermHom ρ) hunit w f g, waveletTransformLeft_apply,
    repToPermHom_apply]

theorem rightRegularAction_waveletTransformLeft (ρ : Representation ℂ G V)
    (hunit : ∀ (g : G) (x y : V), ⟪ρ g x, ρ g y⟫_ℂ = ⟪x, y⟫_ℂ) (w f : V) (g h : G) :
    rightRegularAction g (waveletTransformLeft ρ w f) h = ⟪ρ g w, ρ h⁻¹ f⟫_ℂ := by
  rw [rightRegularAction_apply, waveletTransformLeft_apply, map_mul, mul_apply_eq_comp,
    ← hunit h⁻¹ (ρ h (ρ g w)) f, ← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one,
    one_apply_eq_self]

/-- Corollary 26 (`co:cuachy-riemann-integ`) for `F(g) = ⟪ρ g w, f⟫_ℂ`: if
`∫ g, a g • ρ g w ∂μ = 0`, then
`∫ g, star (a g) * rightRegularAction g (waveletTransformLeft ρ w f) h ∂μ = 0` for any measure `μ`
on `G` (in particular, any Haar measure without assuming unimodularity). -/
theorem integral_star_mul_rightRegularAction_eq_zero [MeasurableSpace G] [CompleteSpace V]
    {μ : Measure G} (ρ : Representation ℂ G V)
    (hunit : ∀ (g : G) (x y : V), ⟪ρ g x, ρ g y⟫_ℂ = ⟪x, y⟫_ℂ)
    {a : G → ℂ} {w : V} (hint : Integrable (fun g : G ↦ a g • ρ g w) μ)
    (hnull : ∫ g : G, a g • ρ g w ∂μ = 0) (f : V) (h : G) :
    ∫ g : G, star (a g) * rightRegularAction g (waveletTransformLeft ρ w f) h ∂μ = 0 := by
  have heq : (fun g : G ↦ star (a g) * rightRegularAction g (waveletTransformLeft ρ w f) h) =
      fun g : G ↦ starRingEnd ℂ ⟪ρ h⁻¹ f, a g • ρ g w⟫_ℂ := funext fun g ↦ by
    rw [rightRegularAction_waveletTransformLeft ρ hunit, Complex.star_def, ← inner_smul_left,
      ← inner_conj_symm]
  rw [heq, integral_conj, integral_inner hint (ρ h⁻¹ f), hnull, inner_zero_right, map_zero]

/-- Dual-slot companion of Corollary 26: for `F₂(g) = ⟪f, ρ g w⟫_ℂ`, the same mother-wavelet
equation `∫ g, a g • ρ g w ∂μ = 0` gives `∫ g, a g * rightRegularAction g F₂ h ∂μ = 0` without
complex conjugation on `a g`. -/
theorem integral_mul_rightRegularAction_inner_right_eq_zero [MeasurableSpace G] [CompleteSpace V]
    {μ : Measure G} (ρ : Representation ℂ G V)
    (hunit : ∀ (g : G) (x y : V), ⟪ρ g x, ρ g y⟫_ℂ = ⟪x, y⟫_ℂ)
    {a : G → ℂ} {w : V} (hint : Integrable (fun g : G ↦ a g • ρ g w) μ)
    (hnull : ∫ g : G, a g • ρ g w ∂μ = 0) (f : V) (h : G) :
    ∫ g : G, a g * rightRegularAction g (fun g' ↦ ⟪f, ρ g' w⟫_ℂ) h ∂μ = 0 := by
  have heq : (fun g : G ↦ a g * rightRegularAction g (fun g' ↦ ⟪f, ρ g' w⟫_ℂ) h) =
      fun g : G ↦ ⟪ρ h⁻¹ f, a g • ρ g w⟫_ℂ := funext fun g ↦ by
    rw [rightRegularAction_apply, map_mul, mul_apply_eq_comp, ← hunit h⁻¹ f (ρ h (ρ g w)),
      ← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self,
      inner_smul_right]
  rw [heq, integral_inner hint (ρ h⁻¹ f), hnull, inner_zero_right]

end IntegralAnnihilation

/-! ### Example 32: `SL(2, ℝ)` Hardy Boundary Pairing in Iwasawa Coordinates -/

section SL2HardyPairing

/-- Angular integral `∫ θ in (-π)..π, f₁(a, b, θ) * star (f₂(a, b, θ))` in Iwasawa coordinates. -/
def sl2HardyInnerIntegral (f₁ f₂ : SL(2, ℝ) → ℂ) (a b : ℝ) (ha : 0 < a) : ℂ :=
  ∫ θ in (-Real.pi)..Real.pi, f₁ (sl2Iwasawa a b θ ha) * star (f₂ (sl2Iwasawa a b θ ha))

theorem sl2HardyInnerIntegral_def (f₁ f₂ : SL(2, ℝ) → ℂ) (a b : ℝ) (ha : 0 < a) :
    sl2HardyInnerIntegral f₁ f₂ a b ha =
      ∫ θ in (-Real.pi)..Real.pi, f₁ (sl2Iwasawa a b θ ha) * star (f₂ (sl2Iwasawa a b θ ha)) := rfl

/-- Horizontal slice integral `∫ b : ℝ, ∫ θ in (-π)..π, f₁(a, b, θ) * star (f₂(a, b, θ)) db`. -/
def sl2HardySliceIntegral (f₁ f₂ : SL(2, ℝ) → ℂ) (a : ℝ) (ha : 0 < a) : ℂ :=
  ∫ b : ℝ, sl2HardyInnerIntegral f₁ f₂ a b ha

theorem sl2HardySliceIntegral_def (f₁ f₂ : SL(2, ℝ) → ℂ) (a : ℝ) (ha : 0 < a) :
    sl2HardySliceIntegral f₁ f₂ a ha = ∫ b : ℝ, sl2HardyInnerIntegral f₁ f₂ a b ha := rfl

/-- Unweighted `SL(2, ℝ)` Hardy boundary pairing
`lim_{a → 0⁺} ∫_ℝ ∫_{-π}^π f₁(a, b, θ) * star (f₂(a, b, θ)) dθ db`. -/
def sl2HardyPairing (f₁ f₂ : SL(2, ℝ) → ℂ) : ℂ :=
  Filter.limUnder (nhdsWithin 0 (Set.Ioi 0))
    (fun a : ℝ ↦ if ha : 0 < a then sl2HardySliceIntegral f₁ f₂ a ha else 0)

theorem sl2HardyPairing_def (f₁ f₂ : SL(2, ℝ) → ℂ) :
    sl2HardyPairing f₁ f₂ = Filter.limUnder (nhdsWithin 0 (Set.Ioi 0))
      (fun a : ℝ ↦ if ha : 0 < a then sl2HardySliceIntegral f₁ f₂ a ha else 0) := rfl

/-- Invariance of `sl2HardyPairing` under right `SO(2)` shifts `rightRegularAction (so2Mat θ₀)`. -/
theorem sl2HardyPairing_rightRegular_so2 (f₁ f₂ : SL(2, ℝ) → ℂ) (θ₀ : ℝ) :
    sl2HardyPairing (rightRegularAction (so2Mat θ₀) f₁) (rightRegularAction (so2Mat θ₀) f₂) =
      sl2HardyPairing f₁ f₂ := by
  have hslice (a : ℝ) (ha : 0 < a) :
      sl2HardySliceIntegral (rightRegularAction (so2Mat θ₀) f₁)
        (rightRegularAction (so2Mat θ₀) f₂) a ha = sl2HardySliceIntegral f₁ f₂ a ha := by
    rw [sl2HardySliceIntegral_def, sl2HardySliceIntegral_def]; congr 1; ext b
    rw [sl2HardyInnerIntegral_def, sl2HardyInnerIntegral_def]
    let φ : ℝ → ℂ := fun θ ↦ f₁ (sl2Iwasawa a b θ ha) * star (f₂ (sl2Iwasawa a b θ ha))
    have hper : Function.Periodic φ (2 * Real.pi) := fun θ ↦ by
      simp [φ, sl2Iwasawa_apply, so2Mat_periodic θ]
    have hshift : (fun θ : ℝ ↦
        rightRegularAction (so2Mat θ₀) f₁ (sl2Iwasawa a b θ ha) *
          star (rightRegularAction (so2Mat θ₀) f₂ (sl2Iwasawa a b θ ha))) =
        fun θ : ℝ ↦ φ (θ + θ₀) := funext fun _ ↦ by
      simp [φ, rightRegularAction_apply, sl2Iwasawa_apply, mul_assoc, so2Mat_add]
    rw [hshift, intervalIntegral.integral_comp_add_right]
    convert hper.intervalIntegral_add_eq (-Real.pi + θ₀) (-Real.pi) using 2 <;> ring
  simp_rw [sl2HardyPairing_def, hslice]

/-- Invariance of `sl2HardyPairing` under left `ℝ`-translations
`leftRegularAction (sl2UpperTriangular 1 b₀ zero_lt_one)`. -/
theorem sl2HardyPairing_leftRegular_translation (f₁ f₂ : SL(2, ℝ) → ℂ) (b₀ : ℝ) :
    sl2HardyPairing (leftRegularAction (sl2UpperTriangular 1 b₀ zero_lt_one) f₁)
        (leftRegularAction (sl2UpperTriangular 1 b₀ zero_lt_one) f₂) =
      sl2HardyPairing f₁ f₂ := by
  have hslice (a : ℝ) (ha : 0 < a) :
      sl2HardySliceIntegral (leftRegularAction (sl2UpperTriangular 1 b₀ zero_lt_one) f₁)
        (leftRegularAction (sl2UpperTriangular 1 b₀ zero_lt_one) f₂) a ha =
        sl2HardySliceIntegral f₁ f₂ a ha := by
    rw [sl2HardySliceIntegral_def, sl2HardySliceIntegral_def]
    have htrans (b : ℝ) :
        sl2HardyInnerIntegral (leftRegularAction (sl2UpperTriangular 1 b₀ zero_lt_one) f₁)
          (leftRegularAction (sl2UpperTriangular 1 b₀ zero_lt_one) f₂) a b ha =
          sl2HardyInnerIntegral f₁ f₂ a (b - b₀) ha := by
      rw [sl2HardyInnerIntegral_def, sl2HardyInnerIntegral_def]; congr 1; ext θ
      have hmul : (sl2UpperTriangular 1 b₀ zero_lt_one)⁻¹ * sl2Iwasawa a b θ ha =
          sl2Iwasawa a (b - b₀) θ ha := by
        rw [sl2Iwasawa_apply, sl2Iwasawa_apply, sl2UpperTriangular_inv, ← mul_assoc,
          sl2UpperTriangular_mul]; congr 2 <;> ring
      rw [leftRegularAction_apply, leftRegularAction_apply, hmul]
    simp_rw [htrans]
    exact integral_sub_right_eq_self (fun b ↦ sl2HardyInnerIntegral f₁ f₂ a b ha) b₀
  simp_rw [sl2HardyPairing_def, hslice]

/-- Exact `a₀`-scaling of `sl2HardyPairing` under left dilation
`leftRegularAction (sl2UpperTriangular a₀ 0 ha₀)` when the `a → 0⁺` limit exists. -/
theorem sl2HardyPairing_leftRegular_dilation (f₁ f₂ : SL(2, ℝ) → ℂ) {a₀ : ℝ} (ha₀ : 0 < a₀)
    {L : ℂ}
    (hL : Filter.Tendsto
      (fun a : ℝ ↦ if ha : 0 < a then sl2HardySliceIntegral f₁ f₂ a ha else 0)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 L)) :
    sl2HardyPairing (leftRegularAction (sl2UpperTriangular a₀ 0 ha₀) f₁)
        (leftRegularAction (sl2UpperTriangular a₀ 0 ha₀) f₂) =
      (a₀ : ℂ) * sl2HardyPairing f₁ f₂ := by
  have hslice (a : ℝ) (ha : 0 < a) :
      sl2HardySliceIntegral (leftRegularAction (sl2UpperTriangular a₀ 0 ha₀) f₁)
        (leftRegularAction (sl2UpperTriangular a₀ 0 ha₀) f₂) a ha =
        (a₀ : ℂ) * sl2HardySliceIntegral f₁ f₂ (a / a₀) (div_pos ha ha₀) := by
    rw [sl2HardySliceIntegral_def, sl2HardySliceIntegral_def]
    have hdil (b : ℝ) :
        sl2HardyInnerIntegral (leftRegularAction (sl2UpperTriangular a₀ 0 ha₀) f₁)
          (leftRegularAction (sl2UpperTriangular a₀ 0 ha₀) f₂) a b ha =
          sl2HardyInnerIntegral f₁ f₂ (a / a₀) (b / a₀) (div_pos ha ha₀) := by
      rw [sl2HardyInnerIntegral_def, sl2HardyInnerIntegral_def]; congr 1; ext θ
      have hmul : (sl2UpperTriangular a₀ 0 ha₀)⁻¹ * sl2Iwasawa a b θ ha =
          sl2Iwasawa (a / a₀) (b / a₀) θ (div_pos ha ha₀) := by
        rw [sl2Iwasawa_apply, sl2Iwasawa_apply, sl2UpperTriangular_inv, ← mul_assoc,
          sl2UpperTriangular_mul]; congr 2 <;> ring
      rw [leftRegularAction_apply, leftRegularAction_apply, hmul]
    simp_rw [hdil]
    rw [Measure.integral_comp_div (fun u ↦ sl2HardyInnerIntegral f₁ f₂ (a / a₀) u
      (div_pos ha ha₀)) a₀, abs_of_pos ha₀, real_smul]
  have hdiv_tendsto : Filter.Tendsto (fun a : ℝ ↦ a / a₀)
      (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_iff.mpr ⟨by
      simpa [zero_div] using ((continuous_id.div_const a₀).tendsto (0 : ℝ)).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ))),
      by filter_upwards [self_mem_nhdsWithin] with a ha using div_pos ha ha₀⟩
  have hlim_dil : Filter.Tendsto
      (fun a : ℝ ↦ if ha : 0 < a then
        sl2HardySliceIntegral (leftRegularAction (sl2UpperTriangular a₀ 0 ha₀) f₁)
          (leftRegularAction (sl2UpperTriangular a₀ 0 ha₀) f₂) a ha else 0)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 ((a₀ : ℂ) * L)) := by
    refine ((hL.comp hdiv_tendsto).const_mul (a₀ : ℂ)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
    simp [ha, div_pos ha ha₀, hslice a ha]
  rw [sl2HardyPairing_def, hlim_dil.limUnder_eq, sl2HardyPairing_def, hL.limUnder_eq]

/-- Concrete witness for non-invariance of the unweighted `SL(2, ℝ)` Hardy pairing under left
dilation: for `f g = ((g • I).re + i)⁻¹`, `sl2HardyPairing f f = 2 π² ≠ 0` while left dilation
by `a₀ > 0` scales the pairing by `a₀`. -/
theorem sl2HardyPairing_dilation_witness {a₀ : ℝ} (ha₀ : 0 < a₀) :
    let f : SL(2, ℝ) → ℂ := fun g ↦ (((g • UpperHalfPlane.I).re : ℂ) + Complex.I)⁻¹
    sl2HardyPairing f f = (2 * Real.pi ^ 2 : ℂ) ∧
      sl2HardyPairing (leftRegularAction (sl2UpperTriangular a₀ 0 ha₀) f)
        (leftRegularAction (sl2UpperTriangular a₀ 0 ha₀) f) = (a₀ : ℂ) * (2 * Real.pi ^ 2 : ℂ) := by
  intro f
  have hval (a : ℝ) (ha : 0 < a) : sl2HardySliceIntegral f f a ha = (2 * Real.pi ^ 2 : ℂ) := by
    rw [sl2HardySliceIntegral_def]
    have hinner (b : ℝ) : sl2HardyInnerIntegral f f a b ha =
        ((2 * Real.pi : ℝ) : ℂ) * (((b ^ 2 + 1)⁻¹ : ℝ) : ℂ) := by
      rw [sl2HardyInnerIntegral_def]
      have hconst : (fun θ : ℝ ↦ f (sl2Iwasawa a b θ ha) * star (f (sl2Iwasawa a b θ ha))) =
          fun _ ↦ (((b ^ 2 + 1)⁻¹ : ℝ) : ℂ) := funext fun θ ↦ by
        have hre : (sl2Iwasawa a b θ ha • UpperHalfPlane.I).re = b := by
          rw [sl2Iwasawa_smul_I]; simp
        simp only [f, hre, Complex.star_def, map_inv₀, map_add, Complex.conj_ofReal, Complex.conj_I,
          ← mul_inv, ← sub_eq_add_neg]
        have hprod : ((b : ℂ) + Complex.I) * ((b : ℂ) - Complex.I) = ((b ^ 2 + 1 : ℝ) : ℂ) := by
          ring_nf; simp [Complex.I_sq]; ring
        rw [hprod, Complex.ofReal_inv]
      rw [hconst, intervalIntegral.integral_const, real_smul]; push_cast; ring
    simp_rw [hinner, integral_const_mul]
    have hint_real : (∫ b : ℝ, ((b ^ 2 + 1)⁻¹ : ℝ)) = Real.pi := by
      simpa [add_comm] using integral_univ_inv_one_add_sq
    have hint_cplx : (∫ b : ℝ, (((b ^ 2 + 1)⁻¹ : ℝ) : ℂ)) = (Real.pi : ℂ) := by
      rw [← hint_real]
      have hint_int : Integrable (fun b : ℝ ↦ (b ^ 2 + 1)⁻¹) volume := by
        convert integrable_inv_one_add_sq using 2; ring
      exact Complex.ofRealCLM.integral_comp_comm hint_int
    rw [hint_cplx]; push_cast; ring
  have hL : Filter.Tendsto
      (fun a : ℝ ↦ if ha : 0 < a then sl2HardySliceIntegral f f a ha else 0)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (2 * Real.pi ^ 2 : ℂ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
    simp [ha, hval a ha]
  have hpair : sl2HardyPairing f f = (2 * Real.pi ^ 2 : ℂ) := by
    rw [sl2HardyPairing_def, hL.limUnder_eq]
  exact ⟨hpair, by rw [sl2HardyPairing_leftRegular_dilation f f ha₀ hL, hpair]⟩

/-- Dilation-repaired (`(2π a)⁻¹`-weighted) `SL(2, ℝ)` Hardy boundary pairing predicate:
`((2 * Real.pi * a)⁻¹ : ℂ) * sl2HardySliceIntegral f₁ f₂ a ha` converges to `L` as `a → 0⁺`. -/
def HasSL2NormalizedHardyPairing (f₁ f₂ : SL(2, ℝ) → ℂ) (L : ℂ) : Prop :=
  Filter.Tendsto (fun a : ℝ ↦
    if ha : 0 < a then ((2 * Real.pi * a)⁻¹ : ℂ) * sl2HardySliceIntegral f₁ f₂ a ha else 0)
    (nhdsWithin 0 (Set.Ioi 0)) (𝓝 L)

theorem hasSL2NormalizedHardyPairing_def (f₁ f₂ : SL(2, ℝ) → ℂ) (L : ℂ) :
    HasSL2NormalizedHardyPairing f₁ f₂ L = Filter.Tendsto (fun a : ℝ ↦
      if ha : 0 < a then ((2 * Real.pi * a)⁻¹ : ℂ) * sl2HardySliceIntegral f₁ f₂ a ha else 0)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 L) := rfl

@[simp, grind =]
theorem hasSL2NormalizedHardyPairing_iff {f₁ f₂ : SL(2, ℝ) → ℂ} {L : ℂ} :
    HasSL2NormalizedHardyPairing f₁ f₂ L ↔ Filter.Tendsto (fun a : ℝ ↦
      if ha : 0 < a then ((2 * Real.pi * a)⁻¹ : ℂ) * sl2HardySliceIntegral f₁ f₂ a ha else 0)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 L) := Iff.rfl

/-- Value of the `(2π a)⁻¹`-normalized `SL(2, ℝ)` Hardy boundary pairing. -/
def sl2NormalizedHardyPairing (f₁ f₂ : SL(2, ℝ) → ℂ) : ℂ :=
  Filter.limUnder (nhdsWithin 0 (Set.Ioi 0)) (fun a : ℝ ↦
    if ha : 0 < a then ((2 * Real.pi * a)⁻¹ : ℂ) * sl2HardySliceIntegral f₁ f₂ a ha else 0)

theorem sl2NormalizedHardyPairing_def (f₁ f₂ : SL(2, ℝ) → ℂ) :
    sl2NormalizedHardyPairing f₁ f₂ = Filter.limUnder (nhdsWithin 0 (Set.Ioi 0)) (fun a : ℝ ↦
      if ha : 0 < a then ((2 * Real.pi * a)⁻¹ : ℂ) * sl2HardySliceIntegral f₁ f₂ a ha else 0) :=
  rfl

theorem HasSL2NormalizedHardyPairing.sl2NormalizedHardyPairing_eq {f₁ f₂ : SL(2, ℝ) → ℂ} {L : ℂ}
    (h : HasSL2NormalizedHardyPairing f₁ f₂ L) : sl2NormalizedHardyPairing f₁ f₂ = L :=
  h.limUnder_eq

theorem HasSL2NormalizedHardyPairing.unique {f₁ f₂ : SL(2, ℝ) → ℂ} {L₁ L₂ : ℂ}
    (h₁ : HasSL2NormalizedHardyPairing f₁ f₂ L₁)
    (h₂ : HasSL2NormalizedHardyPairing f₁ f₂ L₂) : L₁ = L₂ := tendsto_nhds_unique h₁ h₂

/-- Weighting each horizontal slice by `(2π a)⁻¹` restores exact invariance under the full left
`Aff` subgroup `affToSL2 q` on arbitrary functions `SL(2, ℝ) → ℂ`. -/
theorem hasSL2NormalizedHardyPairing_leftRegular_aff (q : Aff) {f₁ f₂ : SL(2, ℝ) → ℂ} {L : ℂ}
    (hL : HasSL2NormalizedHardyPairing f₁ f₂ L) :
    HasSL2NormalizedHardyPairing
      (leftRegularAction (affToSL2 q) f₁) (leftRegularAction (affToSL2 q) f₂) L := by
  rw [hasSL2NormalizedHardyPairing_iff] at hL ⊢
  have hslice (a : ℝ) (ha : 0 < a) :
      ((2 * Real.pi * a)⁻¹ : ℂ) *
        sl2HardySliceIntegral (leftRegularAction (affToSL2 q) f₁)
          (leftRegularAction (affToSL2 q) f₂) a ha =
      ((2 * Real.pi * ((a / q.a : ℝ) : ℂ))⁻¹ : ℂ) *
        sl2HardySliceIntegral f₁ f₂ (a / q.a) (div_pos ha q.a_pos) := by
    rw [sl2HardySliceIntegral_def, sl2HardySliceIntegral_def]
    have haff : (fun b : ℝ ↦ sl2HardyInnerIntegral (leftRegularAction (affToSL2 q) f₁)
        (leftRegularAction (affToSL2 q) f₂) a b ha) = fun b : ℝ ↦
          sl2HardyInnerIntegral f₁ f₂ (a / q.a) ((b - q.b) / q.a) (div_pos ha q.a_pos) := by
      ext b; rw [sl2HardyInnerIntegral_def, sl2HardyInnerIntegral_def]; congr 1; ext θ
      have hmul : (affToSL2 q)⁻¹ * sl2Iwasawa a b θ ha =
          sl2Iwasawa (a / q.a) ((b - q.b) / q.a) θ (div_pos ha q.a_pos) := by
        rw [affToSL2_apply, sl2Iwasawa_apply, sl2Iwasawa_apply, sl2UpperTriangular_inv,
          ← mul_assoc, sl2UpperTriangular_mul]; congr 2 <;> field_simp [q.a_ne_zero]; ring
      rw [leftRegularAction_apply, leftRegularAction_apply, hmul]
    rw [haff, integral_sub_right_eq_self
      (fun u ↦ sl2HardyInnerIntegral f₁ f₂ (a / q.a) (u / q.a) (div_pos ha q.a_pos)) q.b,
      Measure.integral_comp_div
        (fun u ↦ sl2HardyInnerIntegral f₁ f₂ (a / q.a) u (div_pos ha q.a_pos)) q.a,
      abs_of_pos q.a_pos, real_smul]
    have h2pi : (2 : ℂ) * (Real.pi : ℂ) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    have ha0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
    have hqa : (q.a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr q.a_ne_zero
    push_cast; field_simp [h2pi, ha0, hqa]
  have hdiv : Filter.Tendsto (fun a : ℝ ↦ a / q.a)
      (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_iff.mpr ⟨by
      simpa [zero_div] using ((continuous_id.div_const q.a).tendsto (0 : ℝ)).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ))),
      by filter_upwards [self_mem_nhdsWithin] with a ha using div_pos ha q.a_pos⟩
  refine (hL.comp hdiv).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
  dsimp only [Function.comp_def]; have ha' : 0 < a / q.a := div_pos ha q.a_pos
  simp only [ha, ha', ↓reduceDIte]; exact (hslice a ha).symm

private abbrev L2R := Lp ℂ 2 (volume : Measure ℝ)

private abbrev affPlusVal (f : L2R) (a b : ℝ) (ha : 0 < a) : ℂ :=
  covariantTransformRep (affineLpRep 2) (cauchyPlusFunctional 2 ENNReal.ofNat_ne_top) f
    (Aff.mkPair a b ha)

private abbrev affMinusVal (f : L2R) (a b : ℝ) (ha : 0 < a) : ℂ :=
  covariantTransformRep (affineLpRep 2) (cauchyMinusFunctional 2 ENNReal.ofNat_ne_top) f
    (Aff.mkPair a b ha)

private abbrev sl2CauchySubT (f : L2R) : SL(2, ℝ) → ℂ :=
  covariantTransformRep sl2WeightOneRep (sl2CauchyPlusFunctional - sl2CauchyMinusFunctional) f

private lemma sl2WeightOneRep_upperTriangular_inv_eq_affine (f : L2R) (a b : ℝ) (ha : 0 < a) :
    sl2WeightOneRep (sl2UpperTriangular a b ha)⁻¹ f = affineLpRep 2 (Aff.mkPair a b ha)⁻¹ f := by
  apply Lp.ext
  filter_upwards [sl2WeightOneRep_upperTriangular_inv_ae a b ha f,
    affineLpRep_coeFn 2 (Aff.mkPair a b ha)⁻¹ f] with x hx₁ hx₂
  rw [hx₁, hx₂, affineActionFn_apply, inv_inv]; simp [Real.sqrt_eq_rpow]

/-- Explicit Iwasawa factorization of the positive weight-1 Cauchy covariant transform:
`𝒲(F_+) f (a, b, θ) = e^{i θ} * 𝒲_Aff(F_+) f (a, b)`. -/
theorem covariantTransformRep_sl2CauchyPlus_sl2Iwasawa (f : Lp ℂ 2 (volume : Measure ℝ))
    (a b θ : ℝ) (ha : 0 < a) :
    covariantTransformRep sl2WeightOneRep sl2CauchyPlusFunctional f (sl2Iwasawa a b θ ha) =
      Complex.exp ((θ : ℂ) * Complex.I) * covariantTransformRep (affineLpRep 2)
        (cauchyPlusFunctional 2 ENNReal.ofNat_ne_top) f (Aff.mkPair a b ha) := by
  have h1 : covariantTransformRep sl2WeightOneRep sl2CauchyPlusFunctional f (sl2Iwasawa a b θ ha) =
      sl2CauchyPlusFunctional
        (sl2WeightOneRep (so2Mat (-θ)) (sl2WeightOneRep (sl2UpperTriangular a b ha)⁻¹ f)) := by
    rw [covariantTransformRep_apply, sl2Iwasawa_apply, mul_inv_rev, so2Mat_inv, map_mul,
      mul_apply_eq_comp]
  rw [h1, sl2CauchyPlusFunctional_so2, sl2WeightOneRep_upperTriangular_inv_eq_affine]
  have h2 : sl2CauchyPlusFunctional (affineLpRep 2 (Aff.mkPair a b ha)⁻¹ f) =
      affPlusVal f a b ha := by
    rw [affPlusVal, covariantTransformRep_apply, sl2CauchyPlusFunctional_apply,
      cauchyPlusFunctional_apply]
    exact congrArg _ (integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring))
  rw [h2]; congr 2; push_cast; ring

/-- Explicit Iwasawa factorization of the negative weight-1 Cauchy covariant transform:
`𝒲(F_-) f (a, b, θ) = e^{-i θ} * 𝒲_Aff(F_-) f (a, b)`. -/
theorem covariantTransformRep_sl2CauchyMinus_sl2Iwasawa (f : Lp ℂ 2 (volume : Measure ℝ))
    (a b θ : ℝ) (ha : 0 < a) :
    covariantTransformRep sl2WeightOneRep sl2CauchyMinusFunctional f (sl2Iwasawa a b θ ha) =
      Complex.exp (-(θ : ℂ) * Complex.I) * covariantTransformRep (affineLpRep 2)
        (cauchyMinusFunctional 2 ENNReal.ofNat_ne_top) f (Aff.mkPair a b ha) := by
  have h1 : covariantTransformRep sl2WeightOneRep sl2CauchyMinusFunctional f (sl2Iwasawa a b θ ha) =
      sl2CauchyMinusFunctional
        (sl2WeightOneRep (so2Mat (-θ)) (sl2WeightOneRep (sl2UpperTriangular a b ha)⁻¹ f)) := by
    rw [covariantTransformRep_apply, sl2Iwasawa_apply, mul_inv_rev, so2Mat_inv, map_mul,
      mul_apply_eq_comp]
  rw [h1, sl2CauchyMinusFunctional_so2, sl2WeightOneRep_upperTriangular_inv_eq_affine]
  have h2 : sl2CauchyMinusFunctional (affineLpRep 2 (Aff.mkPair a b ha)⁻¹ f) =
      affMinusVal f a b ha := by
    rw [affMinusVal, covariantTransformRep_apply, sl2CauchyMinusFunctional_apply,
      cauchyMinusFunctional_apply]
    exact congrArg _ (integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring))
  rw [h2]; congr 2; push_cast; ring

private lemma intervalIntegral_exp_two_mul_I :
    (∫ θ in (-Real.pi)..Real.pi, Complex.exp ((2 : ℂ) * Complex.I * (θ : ℂ))) = 0 := by
  let F : ℝ → ℂ := fun θ ↦ (2 * Complex.I)⁻¹ * Complex.exp ((2 : ℂ) * Complex.I * (θ : ℂ))
  have h2I : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  have hderiv : ∀ θ ∈ Set.uIcc (-Real.pi) Real.pi,
      HasDerivAt F (Complex.exp ((2 : ℂ) * Complex.I * (θ : ℂ))) θ := fun θ _ ↦ by
    have hlin : HasDerivAt (fun t : ℝ ↦ (2 : ℂ) * Complex.I * (t : ℂ)) ((2 : ℂ) * Complex.I) θ := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul ((2 : ℂ) * Complex.I)
    exact (hlin.cexp.const_mul (2 * Complex.I)⁻¹).congr_deriv (by field_simp [h2I])
  have hint := (by fun_prop : Continuous fun θ : ℝ ↦
    Complex.exp ((2 : ℂ) * Complex.I * (θ : ℂ))).intervalIntegrable (μ := volume) (-Real.pi) Real.pi
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]; dsimp only [F]
  have hpos : (2 : ℂ) * Complex.I * (Real.pi : ℂ) = 2 * (Real.pi : ℂ) * Complex.I := by ring
  have hneg : (2 : ℂ) * Complex.I * ((-Real.pi : ℝ) : ℂ) = -(2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast; ring
  rw [hpos, hneg, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one, sub_self]

private lemma intervalIntegral_exp_neg_two_mul_I :
    (∫ θ in (-Real.pi)..Real.pi, Complex.exp (-(2 : ℂ) * Complex.I * (θ : ℂ))) = 0 := by
  have hcomp := intervalIntegral.integral_comp_neg
    (fun θ : ℝ ↦ Complex.exp ((2 : ℂ) * Complex.I * (θ : ℂ))) (a := -Real.pi) (b := Real.pi)
  rw [neg_neg] at hcomp
  have heq : (fun θ : ℝ ↦ Complex.exp (-(2 : ℂ) * Complex.I * (θ : ℂ))) =
      fun θ : ℝ ↦ Complex.exp ((2 : ℂ) * Complex.I * ((-θ : ℝ) : ℂ)) := by ext θ; push_cast; ring_nf
  rw [heq, hcomp, intervalIntegral_exp_two_mul_I]

private lemma intervalIntegral_fourier_pm_one (c₁ d₁ c₂ d₂ : ℂ) :
    (∫ θ in (-Real.pi)..Real.pi,
      (Complex.exp ((θ : ℂ) * Complex.I) * c₁ + Complex.exp (-(θ : ℂ) * Complex.I) * d₁) *
        star (Complex.exp ((θ : ℂ) * Complex.I) * c₂ +
          Complex.exp (-(θ : ℂ) * Complex.I) * d₂)) =
      (2 * Real.pi : ℂ) * (c₁ * star c₂ + d₁ * star d₂) := by
  have hexpand : (fun θ : ℝ ↦
      (Complex.exp ((θ : ℂ) * Complex.I) * c₁ + Complex.exp (-(θ : ℂ) * Complex.I) * d₁) *
        star (Complex.exp ((θ : ℂ) * Complex.I) * c₂ +
          Complex.exp (-(θ : ℂ) * Complex.I) * d₂)) =
      fun θ : ℝ ↦ (c₁ * star c₂ + d₁ * star d₂) +
        (c₁ * star d₂ * Complex.exp ((2 : ℂ) * Complex.I * (θ : ℂ)) +
         d₁ * star c₂ * Complex.exp (-(2 : ℂ) * Complex.I * (θ : ℂ))) := funext fun θ ↦ by
    have hcp : star (Complex.exp ((θ : ℂ) * Complex.I)) = Complex.exp (-(θ : ℂ) * Complex.I) := by
      rw [Complex.star_def, ← Complex.exp_conj]; congr 1; simp
    have hcm : star (Complex.exp (-(θ : ℂ) * Complex.I)) = Complex.exp ((θ : ℂ) * Complex.I) := by
      rw [Complex.star_def, ← Complex.exp_conj]; congr 1; simp
    have hpm : Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp (-(θ : ℂ) * Complex.I) = 1 := by
      rw [← Complex.exp_add]; ring_nf; exact Complex.exp_zero
    have hpp : Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp ((θ : ℂ) * Complex.I) =
        Complex.exp ((2 : ℂ) * Complex.I * (θ : ℂ)) := by rw [← Complex.exp_add]; congr 1; ring
    have hmm : Complex.exp (-(θ : ℂ) * Complex.I) * Complex.exp (-(θ : ℂ) * Complex.I) =
        Complex.exp (-(2 : ℂ) * Complex.I * (θ : ℂ)) := by rw [← Complex.exp_add]; congr 1; ring
    rw [star_add, star_mul, star_mul, hcp, hcm]
    linear_combination
      (c₁ * star c₂ + d₁ * star d₂) * hpm + c₁ * star d₂ * hpp + d₁ * star c₂ * hmm
  have hint_p := (by fun_prop : Continuous fun θ : ℝ ↦
    c₁ * star d₂ * Complex.exp ((2 : ℂ) * Complex.I * (θ : ℂ))).intervalIntegrable
      (μ := volume) (-Real.pi) Real.pi
  have hint_m := (by fun_prop : Continuous fun θ : ℝ ↦
    d₁ * star c₂ * Complex.exp (-(2 : ℂ) * Complex.I * (θ : ℂ))).intervalIntegrable
      (μ := volume) (-Real.pi) Real.pi
  rw [hexpand, intervalIntegral.integral_add intervalIntegrable_const (hint_p.add hint_m),
    intervalIntegral.integral_add hint_p hint_m, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral_exp_two_mul_I, intervalIntegral_exp_neg_two_mul_I, real_smul]
  push_cast; ring

private abbrev sl2CauchyComb (α β : ℂ) (w : L2R) : ℂ :=
  α * sl2CauchyPlusFunctional w + β * sl2CauchyMinusFunctional w

private lemma coe_sl2CauchyPlus : ⇑sl2CauchyPlusFunctional = sl2CauchyComb 1 0 :=
  funext fun _ ↦ by simp [sl2CauchyComb]

private lemma coe_sl2CauchyMinus : ⇑sl2CauchyMinusFunctional = sl2CauchyComb 0 1 :=
  funext fun _ ↦ by simp [sl2CauchyComb]

private lemma coe_sl2CauchySub :
    (⇑sl2CauchyPlusFunctional - ⇑sl2CauchyMinusFunctional) = sl2CauchyComb 1 (-1) :=
  funext fun _ ↦ by simp [sl2CauchyComb, sub_eq_add_neg]

private lemma coe_sl2CauchyAdd :
    (⇑sl2CauchyPlusFunctional + ⇑sl2CauchyMinusFunctional) = sl2CauchyComb 1 1 :=
  funext fun _ ↦ by simp [sl2CauchyComb]

private lemma covariantTransformRep_sl2CauchyComb_sl2Iwasawa (α β : ℂ) (f : L2R) (a b θ : ℝ)
    (ha : 0 < a) :
    covariantTransformRep sl2WeightOneRep (sl2CauchyComb α β) f (sl2Iwasawa a b θ ha) =
      Complex.exp ((θ : ℂ) * Complex.I) * (α * affPlusVal f a b ha) +
        Complex.exp (-(θ : ℂ) * Complex.I) * (β * affMinusVal f a b ha) := by
  change α * covariantTransformRep sl2WeightOneRep sl2CauchyPlusFunctional f (sl2Iwasawa a b θ ha) +
    β * covariantTransformRep sl2WeightOneRep sl2CauchyMinusFunctional f (sl2Iwasawa a b θ ha) = _
  rw [covariantTransformRep_sl2CauchyPlus_sl2Iwasawa,
    covariantTransformRep_sl2CauchyMinus_sl2Iwasawa]; ring

private lemma sl2HardyInnerIntegral_comb (α₁ β₁ α₂ β₂ : ℂ) (f₁ f₂ : L2R) (a b : ℝ) (ha : 0 < a) :
    sl2HardyInnerIntegral
      (covariantTransformRep sl2WeightOneRep (sl2CauchyComb α₁ β₁) f₁)
      (covariantTransformRep sl2WeightOneRep (sl2CauchyComb α₂ β₂) f₂) a b ha =
      (2 * Real.pi : ℂ) *
        ((α₁ * affPlusVal f₁ a b ha) * star (α₂ * affPlusVal f₂ a b ha) +
         (β₁ * affMinusVal f₁ a b ha) * star (β₂ * affMinusVal f₂ a b ha)) := by
  rw [sl2HardyInnerIntegral_def, ← intervalIntegral_fourier_pm_one
    (α₁ * affPlusVal f₁ a b ha) (β₁ * affMinusVal f₁ a b ha)
    (α₂ * affPlusVal f₂ a b ha) (β₂ * affMinusVal f₂ a b ha)]
  congr 1; ext θ
  rw [covariantTransformRep_sl2CauchyComb_sl2Iwasawa,
    covariantTransformRep_sl2CauchyComb_sl2Iwasawa]

private lemma sl2HardySlice_comb (α₁ β₁ α₂ β₂ : ℂ) (f₁ f₂ : L2R) {a : ℝ} (ha : 0 < a) :
    ((2 * Real.pi * a)⁻¹ : ℂ) *
      sl2HardySliceIntegral
        (covariantTransformRep sl2WeightOneRep (sl2CauchyComb α₁ β₁) f₁)
        (covariantTransformRep sl2WeightOneRep (sl2CauchyComb α₂ β₂) f₂) a ha =
    ∫ b : ℝ, (a : ℂ)⁻¹ *
      ((α₁ * affPlusVal f₁ a b ha) * star (α₂ * affPlusVal f₂ a b ha) +
       (β₁ * affMinusVal f₁ a b ha) * star (β₂ * affMinusVal f₂ a b ha)) := by
  have h2pi : (2 : ℂ) * (Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have ha0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  rw [sl2HardySliceIntegral_def,
    funext fun b ↦ sl2HardyInnerIntegral_comb α₁ β₁ α₂ β₂ f₁ f₂ a b ha,
    integral_const_mul, integral_const_mul]; field_simp [h2pi, ha0]

/-- Fiberwise `SO(2)` orthogonality of the positive and negative weight-1 Cauchy transforms on
every `(a, b)` fiber. -/
theorem sl2HardyInnerIntegral_cauchyPlus_cauchyMinus
    (f₁ f₂ : Lp ℂ 2 (volume : Measure ℝ)) (a b : ℝ) (ha : 0 < a) :
    sl2HardyInnerIntegral
      (covariantTransformRep sl2WeightOneRep sl2CauchyPlusFunctional f₁)
      (covariantTransformRep sl2WeightOneRep sl2CauchyMinusFunctional f₂) a b ha = 0 := by
  rw [coe_sl2CauchyPlus, coe_sl2CauchyMinus, sl2HardyInnerIntegral_comb]; simp

/-- Angular integral decoupling for `𝒲(F_+ - F_-)`: cross terms vanish identically over
`θ ∈ (-π, π]`. -/
theorem sl2HardyInnerIntegral_cauchySub
    (f₁ f₂ : Lp ℂ 2 (volume : Measure ℝ)) (a b : ℝ) (ha : 0 < a) :
    sl2HardyInnerIntegral
      (covariantTransformRep sl2WeightOneRep
        (sl2CauchyPlusFunctional - sl2CauchyMinusFunctional) f₁)
      (covariantTransformRep sl2WeightOneRep
        (sl2CauchyPlusFunctional - sl2CauchyMinusFunctional) f₂) a b ha =
      (2 * Real.pi : ℂ) *
        (covariantTransformRep (affineLpRep 2)
            (cauchyPlusFunctional 2 ENNReal.ofNat_ne_top) f₁ (Aff.mkPair a b ha) *
          star (covariantTransformRep (affineLpRep 2)
            (cauchyPlusFunctional 2 ENNReal.ofNat_ne_top) f₂ (Aff.mkPair a b ha)) +
         covariantTransformRep (affineLpRep 2)
            (cauchyMinusFunctional 2 ENNReal.ofNat_ne_top) f₁ (Aff.mkPair a b ha) *
          star (covariantTransformRep (affineLpRep 2)
            (cauchyMinusFunctional 2 ENNReal.ofNat_ne_top) f₂ (Aff.mkPair a b ha))) := by
  rw [coe_sl2CauchySub, sl2HardyInnerIntegral_comb]; simp [affPlusVal, affMinusVal]

private lemma cauchyJumpSliceFn_hardyPlusProj_eq (f : L2R) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    cauchyJumpSliceFn (hardyPlusProj f) ha b =
      ((a ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * affPlusVal f a b ha := by
  rw [cauchyJumpSliceFn_def, covariantTransformRep_cauchyPlus_hardyPlusProj]
  have hzero : affMinusVal (hardyPlusProj f) a b ha = 0 := by
    rw [affMinusVal, covariantTransformRep_apply, affineLpRep_comm_hardyPlusProj,
      cauchyMinusFunctional_hardyPlusProj]
  rw [affMinusVal] at hzero; rw [hzero, sub_zero]

private lemma cauchyJumpSliceFn_hardyMinusProj_eq (f : L2R) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    cauchyJumpSliceFn (hardyMinusProj f) ha b =
      -(((a ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * affMinusVal f a b ha) := by
  rw [cauchyJumpSliceFn_def, covariantTransformRep_cauchyMinus_hardyMinusProj]
  have hzero : affPlusVal (hardyMinusProj f) a b ha = 0 := by
    rw [affPlusVal, covariantTransformRep_apply, affineLpRep_comm_hardyMinusProj,
      cauchyPlusFunctional_hardyMinusProj]
  rw [affPlusVal] at hzero; rw [hzero, zero_sub, mul_neg]

private lemma rpow_neg_half_mul_conj {a : ℝ} (ha : 0 < a) :
    ((a ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * star ((a ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) = (a : ℂ)⁻¹ := by
  have hr : (a ^ (-(1 / 2 : ℝ)) : ℝ) * a ^ (-(1 / 2 : ℝ)) = a⁻¹ := by
    rw [← Real.rpow_add ha, ← Real.rpow_neg_one a]; congr 1; norm_num
  rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, hr, Complex.ofReal_inv]

private lemma plusChannel_integrand_eq_jumpSlice (f₁ f₂ : L2R) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    (a : ℂ)⁻¹ * (affPlusVal f₁ a b ha * star (affPlusVal f₂ a b ha)) =
      cauchyJumpSliceFn (hardyPlusProj f₁) ha b *
        star (cauchyJumpSliceFn (hardyPlusProj f₂) ha b) := by
  rw [cauchyJumpSliceFn_hardyPlusProj_eq, cauchyJumpSliceFn_hardyPlusProj_eq, star_mul,
    ← rpow_neg_half_mul_conj ha]; ring

private lemma minusChannel_integrand_eq_jumpSlice (f₁ f₂ : L2R) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    (a : ℂ)⁻¹ * (affMinusVal f₁ a b ha * star (affMinusVal f₂ a b ha)) =
      cauchyJumpSliceFn (hardyMinusProj f₁) ha b *
        star (cauchyJumpSliceFn (hardyMinusProj f₂) ha b) := by
  rw [cauchyJumpSliceFn_hardyMinusProj_eq, cauchyJumpSliceFn_hardyMinusProj_eq, star_neg,
    star_mul, neg_mul_neg, ← rpow_neg_half_mul_conj ha]; ring

/-- Positive-channel `SL(2, ℝ)` Hardy resolution on `L²(ℝ)`: the normalized Hardy boundary pairing
of `𝒲(F_+) f₁` and `𝒲(F_+) f₂` equals `⟪hardyPlusProj f₂, hardyPlusProj f₁⟫_ℂ`. -/
theorem hasSL2NormalizedHardyPairing_cauchyPlus (f₁ f₂ : Lp ℂ 2 (volume : Measure ℝ)) :
    HasSL2NormalizedHardyPairing
      (covariantTransformRep sl2WeightOneRep sl2CauchyPlusFunctional f₁)
      (covariantTransformRep sl2WeightOneRep sl2CauchyPlusFunctional f₂)
      ⟪hardyPlusProj f₂, hardyPlusProj f₁⟫_ℂ := by
  rw [hasSL2NormalizedHardyPairing_iff]
  have haff := hasAffHardyPairing_poissonIntegral (hardyPlusProj f₁) (hardyPlusProj f₂)
  rw [hasAffHardyPairing_def] at haff; refine haff.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
  simp only [ha, ↓reduceDIte]
  rw [affHardySliceFn_pos _ _ ha, coe_sl2CauchyPlus, sl2HardySlice_comb 1 0 1 0 f₁ f₂ ha]
  refine integral_congr_ae (Filter.Eventually.of_forall fun b ↦ ?_)
  simp only [one_mul, zero_mul, star_zero, mul_zero, add_zero, Aff.a_mkPair, Aff.b_mkPair,
    ← cauchyJumpSliceFn_eq_poissonIntegral (hardyPlusProj f₁) ha b,
    ← cauchyJumpSliceFn_eq_poissonIntegral (hardyPlusProj f₂) ha b,
    plusChannel_integrand_eq_jumpSlice f₁ f₂ ha b]

/-- Negative-channel `SL(2, ℝ)` Hardy resolution on `L²(ℝ)`: the normalized Hardy boundary pairing
of `𝒲(F_-) f₁` and `𝒲(F_-) f₂` equals `⟪hardyMinusProj f₂, hardyMinusProj f₁⟫_ℂ`. -/
theorem hasSL2NormalizedHardyPairing_cauchyMinus (f₁ f₂ : Lp ℂ 2 (volume : Measure ℝ)) :
    HasSL2NormalizedHardyPairing
      (covariantTransformRep sl2WeightOneRep sl2CauchyMinusFunctional f₁)
      (covariantTransformRep sl2WeightOneRep sl2CauchyMinusFunctional f₂)
      ⟪hardyMinusProj f₂, hardyMinusProj f₁⟫_ℂ := by
  rw [hasSL2NormalizedHardyPairing_iff]
  have haff := hasAffHardyPairing_poissonIntegral (hardyMinusProj f₁) (hardyMinusProj f₂)
  rw [hasAffHardyPairing_def] at haff; refine haff.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
  simp only [ha, ↓reduceDIte]
  rw [affHardySliceFn_pos _ _ ha, coe_sl2CauchyMinus, sl2HardySlice_comb 0 1 0 1 f₁ f₂ ha]
  refine integral_congr_ae (Filter.Eventually.of_forall fun b ↦ ?_)
  simp only [one_mul, zero_mul, star_zero, mul_zero, zero_add, Aff.a_mkPair, Aff.b_mkPair,
    ← cauchyJumpSliceFn_eq_poissonIntegral (hardyMinusProj f₁) ha b,
    ← cauchyJumpSliceFn_eq_poissonIntegral (hardyMinusProj f₂) ha b,
    minusChannel_integrand_eq_jumpSlice f₁ f₂ ha b]

/-- Full `L²(ℝ)` resolution of the identity on `SL(2, ℝ)` via the weight-1 Cauchy jump transform
`𝒲(F_+ - F_-)`: for all `f₁, f₂ ∈ L²(ℝ)`, the normalized `SL(2, ℝ)` Hardy boundary pairing equals
`⟪f₂, f₁⟫_ℂ`. -/
theorem hasSL2NormalizedHardyPairing_cauchySub (f₁ f₂ : Lp ℂ 2 (volume : Measure ℝ)) :
    HasSL2NormalizedHardyPairing
      (covariantTransformRep sl2WeightOneRep
        (sl2CauchyPlusFunctional - sl2CauchyMinusFunctional) f₁)
      (covariantTransformRep sl2WeightOneRep
        (sl2CauchyPlusFunctional - sl2CauchyMinusFunctional) f₂)
      ⟪f₂, f₁⟫_ℂ := by
  have hp := hasSL2NormalizedHardyPairing_iff.mp (hasSL2NormalizedHardyPairing_cauchyPlus f₁ f₂)
  have hm := hasSL2NormalizedHardyPairing_iff.mp (hasSL2NormalizedHardyPairing_cauchyMinus f₁ f₂)
  rw [hasSL2NormalizedHardyPairing_iff]
  have hsum : ⟪f₂, f₁⟫_ℂ =
      ⟪hardyPlusProj f₂, hardyPlusProj f₁⟫_ℂ + ⟪hardyMinusProj f₂, hardyMinusProj f₁⟫_ℂ := by
    conv_lhs => rw [← hardyPlusProj_add_hardyMinusProj f₂, ← hardyPlusProj_add_hardyMinusProj f₁]
    rw [inner_add_left, inner_add_right, inner_add_right, inner_hardyPlusProj_hardyMinusProj,
      inner_eq_zero_symm.mpr (inner_hardyPlusProj_hardyMinusProj f₁ f₂)]; ring
  rw [hsum]; refine (hp.add hm).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
  simp only [ha, ↓reduceDIte]
  have hint_p : Integrable (fun b : ℝ ↦ (a : ℂ)⁻¹ *
      ((1 * affPlusVal f₁ a b ha) * star (1 * affPlusVal f₂ a b ha) +
       (0 * affMinusVal f₁ a b ha) * star (0 * affMinusVal f₂ a b ha))) volume :=
    ((memLp_cauchyJumpSliceFn (hardyPlusProj f₁) ha).integrable_mul
      ((memLp_cauchyJumpSliceFn (hardyPlusProj f₂) ha).star)).congr <|
      Filter.Eventually.of_forall fun b ↦ by
        dsimp only [Pi.mul_apply, Pi.star_apply]
        rw [← plusChannel_integrand_eq_jumpSlice f₁ f₂ ha b]; simp
  have hint_m : Integrable (fun b : ℝ ↦ (a : ℂ)⁻¹ *
      ((0 * affPlusVal f₁ a b ha) * star (0 * affPlusVal f₂ a b ha) +
       (1 * affMinusVal f₁ a b ha) * star (1 * affMinusVal f₂ a b ha))) volume :=
    ((memLp_cauchyJumpSliceFn (hardyMinusProj f₁) ha).integrable_mul
      ((memLp_cauchyJumpSliceFn (hardyMinusProj f₂) ha).star)).congr <|
      Filter.Eventually.of_forall fun b ↦ by
        dsimp only [Pi.mul_apply, Pi.star_apply]
        rw [← minusChannel_integrand_eq_jumpSlice f₁ f₂ ha b]; simp
  rw [coe_sl2CauchySub, coe_sl2CauchyPlus, coe_sl2CauchyMinus,
    sl2HardySlice_comb 1 0 1 0 f₁ f₂ ha, sl2HardySlice_comb 0 1 0 1 f₁ f₂ ha,
    sl2HardySlice_comb 1 (-1) 1 (-1) f₁ f₂ ha, ← integral_add hint_p hint_m]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by simp [mul_add])

/-- Because the `SO(2)` cross terms vanish identically over `θ ∈ (-π, π]`, `𝒲(F_+ + F_-)` also
yields the exact `L²(ℝ)` resolution of the identity on `SL(2, ℝ)`. -/
theorem hasSL2NormalizedHardyPairing_cauchyAdd (f₁ f₂ : Lp ℂ 2 (volume : Measure ℝ)) :
    HasSL2NormalizedHardyPairing
      (covariantTransformRep sl2WeightOneRep
        (sl2CauchyPlusFunctional + sl2CauchyMinusFunctional) f₁)
      (covariantTransformRep sl2WeightOneRep
        (sl2CauchyPlusFunctional + sl2CauchyMinusFunctional) f₂)
      ⟪f₂, f₁⟫_ℂ := by
  refine (hasSL2NormalizedHardyPairing_cauchySub f₁ f₂).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
  simp only [ha, ↓reduceDIte]
  rw [coe_sl2CauchySub, coe_sl2CauchyAdd, sl2HardySlice_comb 1 (-1) 1 (-1) f₁ f₂ ha,
    sl2HardySlice_comb 1 1 1 1 f₁ f₂ ha]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by simp)

/-- Conformal `SL(2, ℝ)` Möbius invariance of the normalized Hardy boundary pairing on weight-1
Cauchy covariant transforms: for every `g : SL(2, ℝ)` (including conformal rotations/inversions
outside `Aff`) and all `f₁, f₂ ∈ L²(ℝ)`, left-shifting `𝒲(F_+ - F_-) fᵢ` by `g` preserves the
Hardy boundary pairing `⟪f₂, f₁⟫_ℂ` identically. -/
theorem hasSL2NormalizedHardyPairing_leftRegular_conformal (g : SL(2, ℝ))
    (f₁ f₂ : Lp ℂ 2 (volume : Measure ℝ)) :
    HasSL2NormalizedHardyPairing
      (leftRegularAction g
        (covariantTransformRep sl2WeightOneRep
          (sl2CauchyPlusFunctional - sl2CauchyMinusFunctional) f₁))
      (leftRegularAction g
        (covariantTransformRep sl2WeightOneRep
          (sl2CauchyPlusFunctional - sl2CauchyMinusFunctional) f₂))
      ⟪f₂, f₁⟫_ℂ := by
  rw [← covariantTransformRep_intertwines, ← covariantTransformRep_intertwines,
    ← sl2WeightOneRep_inner g f₂ f₁]
  exact hasSL2NormalizedHardyPairing_cauchySub (sl2WeightOneRep g f₁) (sl2WeightOneRep g f₂)

/-- Conformal `SL(2, ℝ)`-invariance of `sl2NormalizedHardyPairing` on the covariant transform
image `Set.range (covariantTransformRep sl2WeightOneRep (F_+ - F_-))`. -/
theorem isLeftInvariantPairing_sl2NormalizedHardyPairing :
    IsLeftInvariantPairing
      (Set.range (covariantTransformRep sl2WeightOneRep
        (sl2CauchyPlusFunctional - sl2CauchyMinusFunctional)))
      (Set.range (covariantTransformRep sl2WeightOneRep
        (sl2CauchyPlusFunctional - sl2CauchyMinusFunctional)))
      sl2NormalizedHardyPairing := by
  refine ⟨covariantTransformRep_eq_covariantTransform sl2WeightOneRep _ ▸
      isLeftInvariantSubset_range_covariantTransform _ _,
    covariantTransformRep_eq_covariantTransform sl2WeightOneRep _ ▸
      isLeftInvariantSubset_range_covariantTransform _ _, ?_⟩
  rintro g _ ⟨f₁, rfl⟩ _ ⟨f₂, rfl⟩
  have h1 :=
    (hasSL2NormalizedHardyPairing_leftRegular_conformal g f₁ f₂).sl2NormalizedHardyPairing_eq
  exact h1.trans (hasSL2NormalizedHardyPairing_cauchySub f₁ f₂).sl2NormalizedHardyPairing_eq.symm

/-- Weak inverse covariant transform characterization and uniqueness on `L²(ℝ)`: `m = f` is the
unique vector in `L²(ℝ)` satisfying `HasSL2NormalizedHardyPairing (𝒲 f) (𝒲 h) ⟪h, m⟫_ℂ` for all
`h ∈ L²(ℝ)`. -/
theorem sl2WeakInverse_eq_iff (f m : Lp ℂ 2 (volume : Measure ℝ)) :
    (∀ h : Lp ℂ 2 (volume : Measure ℝ),
      HasSL2NormalizedHardyPairing
        (covariantTransformRep sl2WeightOneRep
          (sl2CauchyPlusFunctional - sl2CauchyMinusFunctional) f)
        (covariantTransformRep sl2WeightOneRep
          (sl2CauchyPlusFunctional - sl2CauchyMinusFunctional) h)
        ⟪h, m⟫_ℂ) ↔ m = f :=
  ⟨fun hm ↦ ext_inner_left ℂ fun h ↦ (hm h).unique (hasSL2NormalizedHardyPairing_cauchySub f h),
   fun hm h ↦ hm ▸ hasSL2NormalizedHardyPairing_cauchySub f h⟩

/-- Existence and uniqueness of the weak inverse covariant transform vector reconstructing `f`
from `𝒲(F_+ - F_-) f` via `HasSL2NormalizedHardyPairing`. -/
theorem existsUnique_sl2WeakInverse (f : Lp ℂ 2 (volume : Measure ℝ)) :
    ∃! m : Lp ℂ 2 (volume : Measure ℝ),
      ∀ h : Lp ℂ 2 (volume : Measure ℝ),
        HasSL2NormalizedHardyPairing
          (covariantTransformRep sl2WeightOneRep
            (sl2CauchyPlusFunctional - sl2CauchyMinusFunctional) f)
          (covariantTransformRep sl2WeightOneRep
            (sl2CauchyPlusFunctional - sl2CauchyMinusFunctional) h)
          ⟪h, m⟫_ℂ :=
  ⟨f, fun h ↦ hasSL2NormalizedHardyPairing_cauchySub f h,
   fun m hm ↦ (sl2WeakInverse_eq_iff f m).mp hm⟩

/-- Weak inverse covariant transform operator `ℳ : (SL(2, ℝ) → ℂ) → L²(ℝ)` defined by the
normalized `SL(2, ℝ)` Hardy boundary pairing against coherent Cauchy states `𝒲(F_+ - F_-) h`. -/
def sl2WeakInverseCovariantTransform (Φ : SL(2, ℝ) → ℂ) : Lp ℂ 2 (volume : Measure ℝ) :=
  @dite _ (∃ m : Lp ℂ 2 (volume : Measure ℝ),
      ∀ u : Lp ℂ 2 (volume : Measure ℝ),
        HasSL2NormalizedHardyPairing Φ
          (covariantTransformRep sl2WeightOneRep
            (sl2CauchyPlusFunctional - sl2CauchyMinusFunctional) u)
          ⟪u, m⟫_ℂ)
    (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 0)

/-- Exact left-inverse reconstruction `ℳ (𝒲(F_+ - F_-) f) = f` for every `f ∈ L²(ℝ)`. -/
theorem sl2WeakInverseCovariantTransform_covariantTransform (f : Lp ℂ 2 (volume : Measure ℝ)) :
    sl2WeakInverseCovariantTransform
      (covariantTransformRep sl2WeightOneRep
        (sl2CauchyPlusFunctional - sl2CauchyMinusFunctional) f) = f := by
  classical
  have hex : ∃ m : L2R, ∀ u : L2R,
      HasSL2NormalizedHardyPairing (sl2CauchySubT f) (sl2CauchySubT u) ⟪u, m⟫_ℂ :=
    ⟨f, fun u ↦ hasSL2NormalizedHardyPairing_cauchySub f u⟩
  have hdef : sl2WeakInverseCovariantTransform (sl2CauchySubT f) = hex.choose := by
    rw [sl2WeakInverseCovariantTransform]; simp only [sl2CauchySubT, L2R, hex, ↓reduceDIte]
  exact hdef.trans ((sl2WeakInverse_eq_iff f hex.choose).mp hex.choose_spec)

/-- Conformal `SL(2, ℝ)` intertwining of `sl2WeakInverseCovariantTransform`: for every
`g : SL(2, ℝ)` and `Φ` in the Cauchy covariant transform space,
`ℳ (Λ(g) Φ) = sl2WeightOneRep g (ℳ Φ)`. -/
theorem sl2WeakInverseCovariantTransform_intertwines (g : SL(2, ℝ)) {Φ : SL(2, ℝ) → ℂ}
    (hΦ : Φ ∈ Set.range (covariantTransformRep sl2WeightOneRep
      (sl2CauchyPlusFunctional - sl2CauchyMinusFunctional))) :
    sl2WeakInverseCovariantTransform (leftRegularAction g Φ) =
      sl2WeightOneRep g (sl2WeakInverseCovariantTransform Φ) := by
  rcases hΦ with ⟨f, rfl⟩
  have hinter : leftRegularAction g (sl2CauchySubT f) = sl2CauchySubT (sl2WeightOneRep g f) :=
    (covariantTransformRep_intertwines _ _ g f).symm
  change sl2WeakInverseCovariantTransform (leftRegularAction g (sl2CauchySubT f)) =
    sl2WeightOneRep g (sl2WeakInverseCovariantTransform (sl2CauchySubT f))
  rw [hinter]
  exact (sl2WeakInverseCovariantTransform_covariantTransform (sl2WeightOneRep g f)).trans
    (congrArg (sl2WeightOneRep g) (sl2WeakInverseCovariantTransform_covariantTransform f).symm)

end SL2HardyPairing

end Papers.arxiv_1011_3947
