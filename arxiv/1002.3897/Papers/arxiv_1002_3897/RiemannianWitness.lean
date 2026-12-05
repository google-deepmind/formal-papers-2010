module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keomkyo Seo, "Sphere-foliated minimal and
   constant mean curvature hypersurfaces in product spaces", arXiv:1002.3897,
   https://arxiv.org/abs/1002.3897. Original paper copyright (c) 2010 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1002_3897.MainTheorems

import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic

/-!
# Concrete Riemannian Witness for Theorem 2.1

This module constructs an explicit intended-domain hypersurface in the Riemannian product
`ℍ² × ℝ = UpperHalfSpace ℝ × ℝ` — the vertical hyperbolic cylinder
`riemannianCylinderMap : WithLp 2 (ℝ × ℝ) → UpperHalfSpace ℝ × ℝ` over the hyperbolic circle
`S_ℍ((0, 1), log 2) = S_Euc⁺(0, 5/4, 3/4)` parametrized by hyperbolic arc length — and verifies
that it jointly satisfies every hypothesis of Theorem 2.1
(`riemannian_sphere_foliated_isRotationallySymmetric`) with constant mean curvature
`H = -5 / 6 ≠ 0` and dimension `n = 2`.

## Main declarations

* `Papers.«arxiv-1002.3897».riemannianCylinderMap`: unit-speed vertical hyperbolic cylinder
  `WithLp 2 (ℝ × ℝ) → UpperHalfSpace ℝ × ℝ`.
* `Papers.«arxiv-1002.3897».isIsometricImmersion_riemannianCylinderMap`: proof that
  `riemannianCylinderMap` is a `C^∞` isometric immersion.
* `Papers.«arxiv-1002.3897».horizontalSlice_riemannianCylinderMap`,
  `Papers.«arxiv-1002.3897».isHorizontallySphereFoliated_riemannianCylinderMap`: every horizontal
  slice is `S_Euc⁺(0, 5/4, 3/4) = S_ℍ((0, 1), log 2)` and the height projection is regular.
* `Papers.«arxiv-1002.3897».riemannian_theorem21_nonvacuous`: joint non-vacuity witness for
  Theorem 2.1 (`riemannian_sphere_foliated_isRotationallySymmetric`) with `H = -5 / 6 ≠ 0`.

## Source correspondence

* `arXiv:1002.3897v1`, Section 2: Theorem 2.1.

## Formalization notes

No source discrepancies in the results of this module; see `## Formalization Notes` in
`Papers/arxiv-1002.3897/README.md` for package-wide notes.
-/

public section

namespace Papers.arxiv_1002_3897

open Bundle CovariantDerivative FiberBundle Function Manifold Metric Module Set Topology
open TauCeti TauCeti.UpperHalfSpace
open scoped ContDiff InnerProductSpace Manifold Matrix RealInnerProductSpace TauCeti Topology

noncomputable section

private theorem tangentSpaceCastModel_mfderiv_upperHalfSpace_riem
    {M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
    {g : M → UpperHalfSpace ℝ} {p : M}
    (hg : MDifferentiableAt 𝓘(ℝ, M) 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) g p)
    (v : TangentSpace 𝓘(ℝ, M) p) :
    tangentSpaceCastModel 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) (g p)
        (mfderiv 𝓘(ℝ, M) 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) g p v) =
      fderiv ℝ (fun q : M ↦ (g q : WithLp 2 (ℝ × ℝ))) p (NormedSpace.fromTangentSpace p v) := by
  rw [hg.tangentSpaceCastModel_mfderiv_apply]
  have hEq : writtenInExtChartAt 𝓘(ℝ, M) 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) p g =
      fun q : M ↦ (g q : WithLp 2 (ℝ × ℝ)) := by
    ext q
    simp [writtenInExtChartAt, UpperHalfSpace.chartAt_apply]
  rw [hEq]
  rfl

private def cylDenom (s : ℝ) : ℝ :=
  Real.cos ((2 / 3 : ℝ) * s) ^ 2 + 4 * Real.sin ((2 / 3 : ℝ) * s) ^ 2

private theorem cylDenom_pos (s : ℝ) : 0 < cylDenom s := by
  have h1 : cylDenom s = 1 + 3 * Real.sin ((2 / 3 : ℝ) * s) ^ 2 := by
    unfold cylDenom
    have hsc := Real.sin_sq_add_cos_sq ((2 / 3 : ℝ) * s)
    linarith
  rw [h1]
  positivity

private def cylX (s : ℝ) : ℝ :=
  -3 * Real.sin ((2 / 3 : ℝ) * s) * Real.cos ((2 / 3 : ℝ) * s) / cylDenom s

private def cylY (s : ℝ) : ℝ :=
  2 / cylDenom s

private theorem cylY_pos (s : ℝ) : 0 < cylY s :=
  div_pos (by norm_num) (cylDenom_pos s)

/-- The **vertical hyperbolic cylinder** `ℝ × ℝ → ℍ² × ℝ` over the hyperbolic circle
`S_ℍ((0, 1), log 2) = S_Euc⁺(0, 5/4, 3/4)`, parametrized by hyperbolic arc length in the first
coordinate and height in the second coordinate. -/
def riemannianCylinderMap (p : WithLp 2 (ℝ × ℝ)) : UpperHalfSpace ℝ × ℝ :=
  (UpperHalfSpace.mk (WithLp.toLp 2 (cylX p.fst, cylY p.fst))
    (by simpa using cylY_pos p.fst), p.snd)

/-- Coordinate characterization of `riemannianCylinderMap`. -/
theorem riemannianCylinderMap_apply (p : WithLp 2 (ℝ × ℝ)) :
    let α : ℝ := (2 / 3 : ℝ) * p.fst
    let D : ℝ := Real.cos α ^ 2 + 4 * Real.sin α ^ 2
    ((riemannianCylinderMap p).1 : WithLp 2 (ℝ × ℝ)) =
        WithLp.toLp 2 (-3 * Real.sin α * Real.cos α / D, 2 / D) ∧
      (riemannianCylinderMap p).2 = p.snd := by
  exact ⟨UpperHalfSpace.coe_mk _ _, rfl⟩

private theorem cyl_mem_sphere (s : ℝ) :
    cylX s ^ 2 + (cylY s - 5 / 4) ^ 2 = (3 / 4 : ℝ) ^ 2 := by
  set α : ℝ := (2 / 3 : ℝ) * s
  set a : ℝ := Real.cos α
  set b : ℝ := Real.sin α
  set D : ℝ := a ^ 2 + 4 * b ^ 2
  have hsc : b ^ 2 + a ^ 2 = 1 := Real.sin_sq_add_cos_sq α
  have hD : D ≠ 0 := by
    have : D = 1 + 3 * b ^ 2 := by linarith
    have : 0 < D := by rw [this]; positivity
    exact this.ne'
  change (-3 * b * a / D) ^ 2 + (2 / D - 5 / 4) ^ 2 = (3 / 4 : ℝ) ^ 2
  field_simp [hD]
  have h1 : 2 * 4 - D * 5 = 3 * (a ^ 2 - 4 * b ^ 2) := by dsimp only [D]; linarith
  rw [h1]
  dsimp only [D]
  ring

private theorem cyl_surj_sphere {u v : ℝ} (hsph : u ^ 2 + (v - 5 / 4) ^ 2 = (3 / 4 : ℝ) ^ 2) :
    ∃ s : ℝ, cylX s = u ∧ cylY s = v := by
  have hv_sq : (v - 5 / 4) ^ 2 ≤ (3 / 4) ^ 2 := by nlinarith [sq_nonneg u]
  have hv_lo : 1 / 2 ≤ v := by nlinarith
  have hv_hi : v ≤ 2 := by nlinarith
  have hv_pos : 0 < v := by linarith
  set a : ℝ := Real.sqrt ((4 * v - 2) / (3 * v))
  set b0 : ℝ := Real.sqrt ((2 - v) / (3 * v))
  have ha_nn : 0 ≤ (4 * v - 2) / (3 * v) := div_nonneg (by linarith) (by linarith)
  have hb_nn : 0 ≤ (2 - v) / (3 * v) := div_nonneg (by linarith) (by linarith)
  have ha_sq : a ^ 2 = (4 * v - 2) / (3 * v) := Real.sq_sqrt ha_nn
  have hb_sq : b0 ^ 2 = (2 - v) / (3 * v) := Real.sq_sqrt hb_nn
  have hsum : a ^ 2 + b0 ^ 2 = 1 := by
    rw [ha_sq, hb_sq]
    field_simp [hv_pos.ne']
    ring
  set b : ℝ := if 0 ≤ u then -b0 else b0
  have hb_sq' : b ^ 2 = b0 ^ 2 := by dsimp only [b]; split_ifs <;> ring
  have hb_le1 : |b| ≤ 1 := by
    have : b ^ 2 ≤ 1 ^ 2 := by nlinarith [sq_nonneg a]
    simpa [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt this
  have hb_mem : b ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp hb_le1
  set α : ℝ := Real.arcsin b
  have hsin : Real.sin α = b := Real.sin_arcsin hb_mem.1 hb_mem.2
  have hcos : Real.cos α = a := by
    rw [Real.cos_arcsin]
    have h1 : 1 - b ^ 2 = a ^ 2 := by linarith
    rw [h1, Real.sqrt_sq (Real.sqrt_nonneg _)]
  refine ⟨(3 / 2 : ℝ) * α, ?_, ?_⟩
  · have harg : (2 / 3 : ℝ) * ((3 / 2 : ℝ) * α) = α := by ring
    have hD : cylDenom ((3 / 2 : ℝ) * α) = 2 / v := by
      unfold cylDenom
      rw [harg, hcos, hsin, hb_sq', ha_sq, hb_sq]
      field_simp [hv_pos.ne']
      ring
    unfold cylX
    rw [hD, harg, hcos, hsin]
    have hu_sq : (-3 * b * a / (2 / v)) ^ 2 = u ^ 2 := by
      have hprod : a ^ 2 * b ^ 2 = 4 * u ^ 2 / (9 * v ^ 2) := by
        rw [hb_sq', ha_sq, hb_sq]
        field_simp [hv_pos.ne']
        nlinarith [hsph]
      have h1 : (-3 * b * a / (2 / v)) ^ 2 = (9 * v ^ 2 / 4) * (a ^ 2 * b ^ 2) := by
        field_simp [hv_pos.ne']
        ring
      rw [h1, hprod]
      field_simp [hv_pos.ne']
    have hsame : 0 ≤ u * (-3 * b * a / (2 / v)) := by
      dsimp only [b]
      split_ifs with hu
      · have hnum : 0 ≤ 3 * b0 * a * v / 2 := by positivity
        have : -3 * -b0 * a / (2 / v) = 3 * b0 * a * v / 2 := by field_simp [hv_pos.ne']
        rw [this]
        exact mul_nonneg hu hnum
      · push Not at hu
        have hnum : 0 ≤ 3 * b0 * a * v / 2 := by positivity
        have : -3 * b0 * a / (2 / v) = -(3 * b0 * a * v / 2) := by field_simp [hv_pos.ne']
        rw [this]
        nlinarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hu_sq with h | h
    · exact h
    · nlinarith
  · have harg : (2 / 3 : ℝ) * ((3 / 2 : ℝ) * α) = α := by ring
    have hD : cylDenom ((3 / 2 : ℝ) * α) = 2 / v := by
      unfold cylDenom
      rw [harg, hcos, hsin, hb_sq', ha_sq, hb_sq]
      field_simp [hv_pos.ne']
      ring
    unfold cylY
    rw [hD]
    field_simp [hv_pos.ne']

private theorem hasDerivAt_cylDenom (s : ℝ) :
    HasDerivAt cylDenom (4 * Real.sin ((2 / 3 : ℝ) * s) * Real.cos ((2 / 3 : ℝ) * s)) s := by
  have hlin : HasDerivAt (fun t : ℝ ↦ (2 / 3 : ℝ) * t) (2 / 3 : ℝ) s := by
    simpa using (hasDerivAt_id s).const_mul (2 / 3 : ℝ)
  have hc : HasDerivAt (fun t : ℝ ↦ Real.cos ((2 / 3 : ℝ) * t))
      (-Real.sin ((2 / 3 : ℝ) * s) * (2 / 3 : ℝ)) s :=
    (Real.hasDerivAt_cos _).comp s hlin
  have hs : HasDerivAt (fun t : ℝ ↦ Real.sin ((2 / 3 : ℝ) * t))
      (Real.cos ((2 / 3 : ℝ) * s) * (2 / 3 : ℝ)) s :=
    (Real.hasDerivAt_sin _).comp s hlin
  have h1 : HasDerivAt cylDenom
      ((2 : ℕ) * Real.cos ((2 / 3 : ℝ) * s) ^ (2 - 1) *
          (-Real.sin ((2 / 3 : ℝ) * s) * (2 / 3 : ℝ)) +
        4 * ((2 : ℕ) * Real.sin ((2 / 3 : ℝ) * s) ^ (2 - 1) *
          (Real.cos ((2 / 3 : ℝ) * s) * (2 / 3 : ℝ)))) s :=
    (hc.pow 2).add ((hs.pow 2).const_mul 4)
  convert h1 using 1
  ring

private theorem hasDerivAt_cylX (s : ℝ) :
    HasDerivAt cylX
      (-2 * (Real.cos ((2 / 3 : ℝ) * s) ^ 2 - 4 * Real.sin ((2 / 3 : ℝ) * s) ^ 2) /
        cylDenom s ^ 2) s := by
  have hD : cylDenom s ≠ 0 := (cylDenom_pos s).ne'
  have hlin : HasDerivAt (fun t : ℝ ↦ (2 / 3 : ℝ) * t) (2 / 3 : ℝ) s := by
    simpa using (hasDerivAt_id s).const_mul (2 / 3 : ℝ)
  have hc : HasDerivAt (fun t : ℝ ↦ Real.cos ((2 / 3 : ℝ) * t))
      (-Real.sin ((2 / 3 : ℝ) * s) * (2 / 3 : ℝ)) s :=
    (Real.hasDerivAt_cos _).comp s hlin
  have hs : HasDerivAt (fun t : ℝ ↦ Real.sin ((2 / 3 : ℝ) * t))
      (Real.cos ((2 / 3 : ℝ) * s) * (2 / 3 : ℝ)) s :=
    (Real.hasDerivAt_sin _).comp s hlin
  have hnum : HasDerivAt (fun t : ℝ ↦ -3 * Real.sin ((2 / 3 : ℝ) * t) * Real.cos ((2 / 3 : ℝ) * t))
      ((-3 * (Real.cos ((2 / 3 : ℝ) * s) * (2 / 3 : ℝ))) * Real.cos ((2 / 3 : ℝ) * s) +
        (-3 * Real.sin ((2 / 3 : ℝ) * s)) * (-Real.sin ((2 / 3 : ℝ) * s) * (2 / 3 : ℝ))) s :=
    (hs.const_mul (-3)).mul hc
  have hq : HasDerivAt cylX
      ((((-3 * (Real.cos ((2 / 3 : ℝ) * s) * (2 / 3 : ℝ))) * Real.cos ((2 / 3 : ℝ) * s) +
          (-3 * Real.sin ((2 / 3 : ℝ) * s)) * (-Real.sin ((2 / 3 : ℝ) * s) * (2 / 3 : ℝ))) *
          cylDenom s -
        (-3 * Real.sin ((2 / 3 : ℝ) * s) * Real.cos ((2 / 3 : ℝ) * s)) *
          (4 * Real.sin ((2 / 3 : ℝ) * s) * Real.cos ((2 / 3 : ℝ) * s))) /
        cylDenom s ^ 2) s :=
    hnum.div (hasDerivAt_cylDenom s) hD
  convert hq using 1
  set α : ℝ := (2 / 3 : ℝ) * s
  set a : ℝ := Real.cos α
  set b : ℝ := Real.sin α
  have hsc : b ^ 2 + a ^ 2 = 1 := Real.sin_sq_add_cos_sq α
  have hD_eq : cylDenom s = a ^ 2 + 4 * b ^ 2 := rfl
  rw [hD_eq]
  have hD' : a ^ 2 + 4 * b ^ 2 ≠ 0 := by rwa [← hD_eq]
  field_simp [hD']
  nlinarith [sq_nonneg a, sq_nonneg b, hsc]

private theorem hasDerivAt_cylY (s : ℝ) :
    HasDerivAt cylY
      (-8 * Real.sin ((2 / 3 : ℝ) * s) * Real.cos ((2 / 3 : ℝ) * s) / cylDenom s ^ 2) s := by
  have hD : cylDenom s ≠ 0 := (cylDenom_pos s).ne'
  have hq : HasDerivAt cylY
      ((0 * cylDenom s - 2 * (4 * Real.sin ((2 / 3 : ℝ) * s) * Real.cos ((2 / 3 : ℝ) * s))) /
        cylDenom s ^ 2) s :=
    (hasDerivAt_const s (2 : ℝ)).div (hasDerivAt_cylDenom s) hD
  convert hq using 1
  ring

private theorem contDiff_cylDenom : ContDiff ℝ ∞ cylDenom := by
  unfold cylDenom
  have hlin : ContDiff ℝ ∞ (fun t : ℝ ↦ (2 / 3 : ℝ) * t) := contDiff_const.mul contDiff_id
  exact ((Real.contDiff_cos.comp hlin).pow 2).add
    (contDiff_const.mul ((Real.contDiff_sin.comp hlin).pow 2))

private theorem contDiff_cylX : ContDiff ℝ ∞ cylX := by
  unfold cylX
  have hlin : ContDiff ℝ ∞ (fun t : ℝ ↦ (2 / 3 : ℝ) * t) := contDiff_const.mul contDiff_id
  exact ((contDiff_const.mul (Real.contDiff_sin.comp hlin)).mul
    (Real.contDiff_cos.comp hlin)).div contDiff_cylDenom fun s ↦ (cylDenom_pos s).ne'

private theorem contDiff_cylY : ContDiff ℝ ∞ cylY :=
  contDiff_const.div contDiff_cylDenom fun s ↦ (cylDenom_pos s).ne'

private theorem contMDiff_riemannianCylinderMap :
    ContMDiff 𝓘(ℝ, WithLp 2 (ℝ × ℝ))
      (𝓘(ℝ, WithLp 2 (ℝ × ℝ)).prod 𝓘(ℝ, ℝ)) ∞ riemannianCylinderMap := by
  have hfst : ContMDiff 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) ∞
      (UpperHalfSpace.coe ∘ fun p : WithLp 2 (ℝ × ℝ) ↦ (riemannianCylinderMap p).1) := by
    have h1 : ContDiff ℝ ∞ (fun p : WithLp 2 (ℝ × ℝ) ↦
        WithLp.toLp 2 (cylX p.fst, cylY p.fst)) :=
      (WithLp.linearEquiv 2 ℝ (ℝ × ℝ)).symm.toContinuousLinearEquiv.contDiff.comp
        ((contDiff_cylX.comp (WithLp.fstL 2 ℝ ℝ ℝ).contDiff).prodMk
          (contDiff_cylY.comp (WithLp.fstL 2 ℝ ℝ ℝ).contDiff))
    have hEq : (UpperHalfSpace.coe ∘ fun p : WithLp 2 (ℝ × ℝ) ↦ (riemannianCylinderMap p).1) =
        fun p : WithLp 2 (ℝ × ℝ) ↦ WithLp.toLp 2 (cylX p.fst, cylY p.fst) := by
      ext p; simp [riemannianCylinderMap]
    rw [hEq]
    exact h1.contMDiff
  have h1 : ContMDiff 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) ∞
      (fun p : WithLp 2 (ℝ × ℝ) ↦ (riemannianCylinderMap p).1) :=
    (UpperHalfSpace.contMDiff_coe_comp_iff (n := ∞)).mp hfst
  have h2 : ContMDiff 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun p : WithLp 2 (ℝ × ℝ) ↦ (riemannianCylinderMap p).2) :=
    (WithLp.sndL 2 ℝ ℝ ℝ).contDiff.contMDiff
  exact h1.prodMk h2

/-- `riemannianCylinderMap` is a smooth (`C^∞`) isometric immersion of Euclidean `ℝ²` into the
Riemannian product `ℍ² × ℝ`. -/
theorem isIsometricImmersion_riemannianCylinderMap :
    IsIsometricImmersion 𝓘(ℝ, WithLp 2 (ℝ × ℝ))
      (𝓘(ℝ, WithLp 2 (ℝ × ℝ)).prod 𝓘(ℝ, ℝ)) ∞ riemannianCylinderMap := by
  rw [isIsometricImmersion_iff_contMDiff_inner_mfderiv (by simp)]
  refine ⟨contMDiff_riemannianCylinderMap, fun p v w ↦ ?_⟩
  let I_M := 𝓘(ℝ, WithLp 2 (ℝ × ℝ))
  let I_P := 𝓘(ℝ, WithLp 2 (ℝ × ℝ)).prod 𝓘(ℝ, ℝ)
  set dx : ℝ := -2 * (Real.cos ((2 / 3 : ℝ) * p.fst) ^ 2 -
    4 * Real.sin ((2 / 3 : ℝ) * p.fst) ^ 2) / cylDenom p.fst ^ 2
  set dy : ℝ := -8 * Real.sin ((2 / 3 : ℝ) * p.fst) * Real.cos ((2 / 3 : ℝ) * p.fst) /
    cylDenom p.fst ^ 2
  have hφ1_md : MDifferentiableAt I_M 𝓘(ℝ, WithLp 2 (ℝ × ℝ))
      (fun q : WithLp 2 (ℝ × ℝ) ↦ (riemannianCylinderMap q).1) p :=
    (contMDiff_fst.comp contMDiff_riemannianCylinderMap).mdifferentiableAt (by simp)
  have hφ2_md : MDifferentiableAt I_M 𝓘(ℝ, ℝ)
      (fun q : WithLp 2 (ℝ × ℝ) ↦ (riemannianCylinderMap q).2) p :=
    (contMDiff_snd.comp contMDiff_riemannianCylinderMap).mdifferentiableAt (by simp)
  have hx_fd : HasFDerivAt (fun q : WithLp 2 (ℝ × ℝ) ↦ cylX q.fst)
      (dx • WithLp.fstL 2 ℝ ℝ ℝ) p :=
    (hasDerivAt_cylX p.fst).comp_hasFDerivAt p (WithLp.fstL 2 ℝ ℝ ℝ).hasFDerivAt
  have hy_fd : HasFDerivAt (fun q : WithLp 2 (ℝ × ℝ) ↦ cylY q.fst)
      (dy • WithLp.fstL 2 ℝ ℝ ℝ) p :=
    (hasDerivAt_cylY p.fst).comp_hasFDerivAt p (WithLp.fstL 2 ℝ ℝ ℝ).hasFDerivAt
  have hcoe_fd : HasFDerivAt
      (fun q : WithLp 2 (ℝ × ℝ) ↦ ((riemannianCylinderMap q).1 : WithLp 2 (ℝ × ℝ)))
      ((WithLp.linearEquiv 2 ℝ (ℝ × ℝ)).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((dx • WithLp.fstL 2 ℝ ℝ ℝ).prod (dy • WithLp.fstL 2 ℝ ℝ ℝ))) p := by
    have hEq : (fun q : WithLp 2 (ℝ × ℝ) ↦ ((riemannianCylinderMap q).1 : WithLp 2 (ℝ × ℝ))) =
        (WithLp.linearEquiv 2 ℝ (ℝ × ℝ)).symm.toContinuousLinearEquiv ∘
          fun q : WithLp 2 (ℝ × ℝ) ↦ (cylX q.fst, cylY q.fst) := by
      ext q; simp [riemannianCylinderMap]
    rw [hEq]
    exact ((WithLp.linearEquiv 2 ℝ (ℝ × ℝ)).symm.toContinuousLinearEquiv.hasFDerivAt).comp p
      (hx_fd.prodMk hy_fd)
  have hmf1 : ∀ u : TangentSpace I_M p,
      tangentSpaceCastModel 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) (riemannianCylinderMap p).1
        (mfderiv I_M 𝓘(ℝ, WithLp 2 (ℝ × ℝ))
          (fun q : WithLp 2 (ℝ × ℝ) ↦ (riemannianCylinderMap q).1) p u) =
        WithLp.toLp 2 ((NormedSpace.fromTangentSpace p u).fst * dx,
          (NormedSpace.fromTangentSpace p u).fst * dy) := by
    intro u
    rw [tangentSpaceCastModel_mfderiv_upperHalfSpace_riem hφ1_md u, hcoe_fd.fderiv]
    apply (WithLp.linearEquiv 2 ℝ (ℝ × ℝ)).injective
    ext <;> simp [mul_comm]
  have hmf2 : ∀ u : TangentSpace I_M p,
      NormedSpace.fromTangentSpace (riemannianCylinderMap p).2
        (mfderiv I_M 𝓘(ℝ, ℝ)
          (fun q : WithLp 2 (ℝ × ℝ) ↦ (riemannianCylinderMap q).2) p u) =
        (NormedSpace.fromTangentSpace p u).snd := by
    intro u
    have h1 : mfderiv I_M 𝓘(ℝ, ℝ)
        (fun q : WithLp 2 (ℝ × ℝ) ↦ (riemannianCylinderMap q).2) p u =
        (WithLp.sndL 2 ℝ ℝ ℝ) (NormedSpace.fromTangentSpace p u) := by
      rw [mfderiv_eq_fderiv]
      change fderiv ℝ (WithLp.sndL 2 ℝ ℝ ℝ) p (NormedSpace.fromTangentSpace p u) = _
      rw [(WithLp.sndL 2 ℝ ℝ ℝ).fderiv]
    rw [h1]
    rfl
  have hprod : ∀ u : TangentSpace I_M p,
      Manifold.tangentSpaceProdEquiv (riemannianCylinderMap p)
        (mfderiv I_M I_P riemannianCylinderMap p u) =
      (mfderiv I_M 𝓘(ℝ, WithLp 2 (ℝ × ℝ))
          (fun q : WithLp 2 (ℝ × ℝ) ↦ (riemannianCylinderMap q).1) p u,
        mfderiv I_M 𝓘(ℝ, ℝ)
          (fun q : WithLp 2 (ℝ × ℝ) ↦ (riemannianCylinderMap q).2) p u) := by
    intro u
    rw [Manifold.tangentSpaceProdEquiv_apply]
    change mfderiv I_M I_P
      (fun q ↦ ((riemannianCylinderMap q).1, (riemannianCylinderMap q).2)) p u = _
    rw [mfderiv_prodMk hφ1_md hφ2_md]
    rfl
  rw [Manifold.inner_tangentSpace_prod, hprod v, hprod w]
  dsimp only
  rw [UpperHalfSpace.inner_def, hmf1 v, hmf1 w]
  have hR_inner :
      inner ℝ
        (mfderiv I_M 𝓘(ℝ, ℝ) (fun q : WithLp 2 (ℝ × ℝ) ↦ (riemannianCylinderMap q).2) p v)
        (mfderiv I_M 𝓘(ℝ, ℝ) (fun q : WithLp 2 (ℝ × ℝ) ↦ (riemannianCylinderMap q).2) p w) =
      (NormedSpace.fromTangentSpace p v).snd * (NormedSpace.fromTangentSpace p w).snd := by
    have hv := hmf2 v
    have hw := hmf2 w
    change inner ℝ
      (NormedSpace.fromTangentSpace (riemannianCylinderMap p).2
        (mfderiv I_M 𝓘(ℝ, ℝ) (fun q : WithLp 2 (ℝ × ℝ) ↦ (riemannianCylinderMap q).2) p v))
      (NormedSpace.fromTangentSpace (riemannianCylinderMap p).2
        (mfderiv I_M 𝓘(ℝ, ℝ) (fun q : WithLp 2 (ℝ × ℝ) ↦ (riemannianCylinderMap q).2) p w)) = _
    rw [hv, hw, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [hR_inner]
  have hspeed : (dx ^ 2 + dy ^ 2) / (cylY p.fst) ^ 2 = 1 := by
    set α : ℝ := (2 / 3 : ℝ) * p.fst
    set a : ℝ := Real.cos α
    set b : ℝ := Real.sin α
    have hD : cylDenom p.fst ≠ 0 := (cylDenom_pos p.fst).ne'
    have hD_eq : cylDenom p.fst = a ^ 2 + 4 * b ^ 2 := rfl
    have hD' : a ^ 2 + 4 * b ^ 2 ≠ 0 := by rwa [← hD_eq]
    have hY_eq : cylY p.fst = 2 / (a ^ 2 + 4 * b ^ 2) := rfl
    have hdx_eq : dx = -2 * (a ^ 2 - 4 * b ^ 2) / (a ^ 2 + 4 * b ^ 2) ^ 2 := rfl
    have hdy_eq : dy = -8 * b * a / (a ^ 2 + 4 * b ^ 2) ^ 2 := rfl
    rw [hdx_eq, hdy_eq, hY_eq]
    field_simp [hD']
    ring
  have hht : height (riemannianCylinderMap p).1 = cylY p.fst := by
    simp [riemannianCylinderMap]
  rw [hht]
  have hvw : inner ℝ
      (WithLp.toLp 2 ((NormedSpace.fromTangentSpace p v).fst * dx,
        (NormedSpace.fromTangentSpace p v).fst * dy))
      (WithLp.toLp 2 ((NormedSpace.fromTangentSpace p w).fst * dx,
        (NormedSpace.fromTangentSpace p w).fst * dy)) =
      (NormedSpace.fromTangentSpace p v).fst * (NormedSpace.fromTangentSpace p w).fst *
        (dx ^ 2 + dy ^ 2) := by
    rw [WithLp.prod_inner_apply]
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  have hM_inner : inner ℝ v w =
      (NormedSpace.fromTangentSpace p v).fst * (NormedSpace.fromTangentSpace p w).fst +
        (NormedSpace.fromTangentSpace p v).snd * (NormedSpace.fromTangentSpace p w).snd := by
    change inner ℝ (NormedSpace.fromTangentSpace p v) (NormedSpace.fromTangentSpace p w) = _
    rw [WithLp.prod_inner_apply]
    simp only [RCLike.inner_apply, conj_trivial]
    change (NormedSpace.fromTangentSpace p w).fst * (NormedSpace.fromTangentSpace p v).fst +
      (NormedSpace.fromTangentSpace p w).snd * (NormedSpace.fromTangentSpace p v).snd = _
    ring
  rw [hvw, hM_inner]
  have hcalc : (NormedSpace.fromTangentSpace p v).fst * (NormedSpace.fromTangentSpace p w).fst *
      (dx ^ 2 + dy ^ 2) / cylY p.fst ^ 2 =
      (NormedSpace.fromTangentSpace p v).fst * (NormedSpace.fromTangentSpace p w).fst *
        ((dx ^ 2 + dy ^ 2) / cylY p.fst ^ 2) := by ring
  rw [hcalc, hspeed, mul_one]

/-- Every horizontal slice of `riemannianCylinderMap` equals `S_Euc⁺(0, 5/4, 3/4)`. -/
theorem horizontalSlice_riemannianCylinderMap (t : ℝ) :
    horizontalSlice riemannianCylinderMap t = euclideanUpperSphere (0 : ℝ) (5 / 4) (3 / 4) := by
  ext x
  rw [mem_horizontalSlice_iff, mem_euclideanUpperSphere_iff]
  constructor
  · rintro ⟨p, hp⟩
    have hx : x = (riemannianCylinderMap p).1 := (congrArg Prod.fst hp).symm
    rw [hx]
    simpa [riemannianCylinderMap] using cyl_mem_sphere p.fst
  · intro hx
    have hsph : ((x : WithLp 2 (ℝ × ℝ)).fst) ^ 2 + (height x - 5 / 4) ^ 2 = (3 / 4 : ℝ) ^ 2 := by
      simpa using hx
    obtain ⟨s, hsx, hsy⟩ := cyl_surj_sphere hsph
    refine ⟨WithLp.toLp 2 (s, t), Prod.ext ?_ rfl⟩
    apply UpperHalfSpace.ext_fst_height
    · simpa [riemannianCylinderMap] using hsx
    · simpa [riemannianCylinderMap] using hsy

/-- `riemannianCylinderMap` is horizontally sphere-foliated in `ℍ² × ℝ`. -/
theorem isHorizontallySphereFoliated_riemannianCylinderMap :
    IsHorizontallySphereFoliated 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) riemannianCylinderMap where
  isImmersion := isIsometricImmersion_riemannianCylinderMap.isImmersion
  finrank_eq := rfl
  regular_snd := fun p ↦ by
    rw [isRegularPoint_iff]
    intro y
    refine ⟨(NormedSpace.fromTangentSpace p).symm
      (WithLp.toLp 2 (0, NormedSpace.fromTangentSpace (riemannianCylinderMap p).2 y)), ?_⟩
    have hcomp : Prod.snd ∘ riemannianCylinderMap = (WithLp.sndL 2 ℝ ℝ ℝ) := rfl
    rw [hcomp, mfderiv_eq_fderiv, (WithLp.sndL 2 ℝ ℝ ℝ).fderiv]
    rfl
  slice_is_sphere := fun t _ ↦ by
    rw [horizontalSlice_riemannianCylinderMap t,
      lemma_center (k := 5 / 4) (r := 3 / 4) (by norm_num) (by norm_num)]
    refine ⟨_, _, ?_, rfl⟩
    exact (half_log_add_div_sub_pos_iff (by norm_num) (by norm_num)).mpr (by norm_num)

/-- **Joint non-vacuity witness for Theorem 2.1**:
the vertical hyperbolic cylinder `riemannianCylinderMap` satisfies every hypothesis of
`riemannian_sphere_foliated_isRotationallySymmetric` jointly with `H = -5 / 6 ≠ 0` and `n = 2`,
and Theorem 2.1 yields `IsRotationallySymmetric riemannianCylinderMap`. -/
theorem riemannian_theorem21_nonvacuous :
    ∃ (ν : Π p : WithLp 2 (ℝ × ℝ),
        TangentSpace (𝓘(ℝ, WithLp 2 (ℝ × ℝ)).prod 𝓘(ℝ, ℝ)) (riemannianCylinderMap p)),
      (∀ p, ν p ∈ (LinearMap.range
        (mfderiv 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) (𝓘(ℝ, WithLp 2 (ℝ × ℝ)).prod 𝓘(ℝ, ℝ))
          riemannianCylinderMap p).toLinearMap)ᗮ) ∧
      (∀ p, ‖ν p‖ = 1) ∧
      (∀ p, riemannianMeanCurvature 𝓘(ℝ, WithLp 2 (ℝ × ℝ))
        (𝓘(ℝ, WithLp 2 (ℝ × ℝ)).prod 𝓘(ℝ, ℝ)) riemannianCylinderMap p (ν p) = -5 / 6) ∧
      IsRotationallySymmetric riemannianCylinderMap := by
  let I_M := 𝓘(ℝ, WithLp 2 (ℝ × ℝ))
  let I_P := 𝓘(ℝ, WithLp 2 (ℝ × ℝ)).prod 𝓘(ℝ, ℝ)
  let c0 : ℝ → ℝ := fun _ ↦ 0
  let k0 : ℝ → ℝ := fun _ ↦ 5 / 4
  let r0 : ℝ → ℝ := fun _ ↦ 3 / 4
  let f : UpperHalfSpace ℝ × ℝ → ℝ := sphereLevelFunction c0 k0 r0
  let ν : Π p : WithLp 2 (ℝ × ℝ), TangentSpace I_P (riemannianCylinderMap p) :=
    fun p ↦ -(‖Manifold.mgradient I_P f (riemannianCylinderMap p)‖⁻¹ •
      Manifold.mgradient I_P f (riemannianCylinderMap p))
  have hf2 : ContMDiffOn I_P 𝓘(ℝ) 2 f (univ ×ˢ univ) :=
    contMDiffOn_sphereLevelFunction contDiffOn_const contDiffOn_const contDiffOn_const
  have hmem_sph : ∀ p : WithLp 2 (ℝ × ℝ),
      (riemannianCylinderMap p).1 ∈ euclideanUpperSphere (0 : ℝ) (5 / 4) (3 / 4) := fun p ↦ by
    rw [← horizontalSlice_riemannianCylinderMap p.snd]
    exact mem_horizontalSlice_iff.mpr ⟨p, rfl⟩
  have hlevel : ∀ p : WithLp 2 (ℝ × ℝ), (f ∘ riemannianCylinderMap) =ᶠ[𝓝 p] 0 := fun p ↦ by
    refine Filter.Eventually.of_forall fun q ↦ ?_
    change f (riemannianCylinderMap q) = 0
    rw [sphereLevelFunction_eq_zero_iff]
    exact hmem_sph q
  have hgrad_ne : ∀ p : WithLp 2 (ℝ × ℝ),
      Manifold.mgradient I_P f (riemannianCylinderMap p) ≠ 0 := fun p ↦
    mgradient_sphereLevelFunction_ne_zero (differentiableAt_const (0 : ℝ))
      (differentiableAt_const (5 / 4 : ℝ)) (differentiableAt_const (3 / 4 : ℝ))
      (hmem_sph p) (by norm_num)
  have hν_orth : ∀ p, ν p ∈
      (LinearMap.range (mfderiv I_M I_P riemannianCylinderMap p).toLinearMap)ᗮ := by
    intro p
    refine Submodule.neg_mem _ (Submodule.smul_mem _ _ ?_)
    rw [Submodule.mem_orthogonal]
    rintro _ ⟨v, rfl⟩
    change inner ℝ (mfderiv I_M I_P riemannianCylinderMap p v)
      (Manifold.mgradient I_P f (riemannianCylinderMap p)) = 0
    rw [real_inner_comm, Manifold.inner_mgradient]
    have hf_diff : MDifferentiableAt I_P 𝓘(ℝ) f (riemannianCylinderMap p) :=
      (hf2.contMDiffAt (by simp)).mdifferentiableAt (by norm_num)
    have hφ_diff : MDifferentiableAt I_M I_P riemannianCylinderMap p :=
      isIsometricImmersion_riemannianCylinderMap.mdifferentiableAt (by simp) p
    have hdfφ : mfderiv I_M 𝓘(ℝ, ℝ) (f ∘ riemannianCylinderMap) p = 0 :=
      ((hasMFDerivAt_const (0 : ℝ) p).congr_of_eventuallyEq (hlevel p)).mfderiv
    change mfderiv I_P 𝓘(ℝ, ℝ) f (riemannianCylinderMap p)
      (mfderiv I_M I_P riemannianCylinderMap p v) = 0
    rw [← mfderiv_comp_apply p hf_diff hφ_diff v, hdfφ]
    rfl
  have hν_unit : ∀ p, ‖ν p‖ = 1 := fun p ↦ by
    have hne : ‖Manifold.mgradient I_P f (riemannianCylinderMap p)‖ ≠ 0 :=
      (norm_pos_iff.mpr (hgrad_ne p)).ne'
    simp only [ν, norm_neg, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm]
    exact inv_mul_cancel₀ hne
  have hfin_M : Module.finrank ℝ (WithLp 2 (ℝ × ℝ)) = 2 := by
    rw [(WithLp.linearEquiv 2 ℝ (ℝ × ℝ)).finrank_eq, Module.finrank_prod, Module.finrank_self]
  have hH_eq : ∀ p, riemannianMeanCurvature I_M I_P riemannianCylinderMap p (ν p) = -5 / 6 := by
    intro p
    have hcodim : Module.finrank ℝ (WithLp 2 (ℝ × ℝ) × ℝ) =
        Module.finrank ℝ (WithLp 2 (ℝ × ℝ)) + 1 := by
      rw [Module.finrank_prod, Module.finrank_self]
    have hmc := mul_riemannianMeanCurvature_eq_neg_divergence
      (isIsometricImmersion_riemannianCylinderMap.of_le (by simp)) hcodim (by omega)
      (isOpen_univ.prod isOpen_univ) ⟨mem_univ _, mem_univ _⟩ hf2 (hlevel p) (hgrad_ne p)
    have hdiv := riemannian_normalized_divergence_sphereLevelFunction_zero_center (E := ℝ)
      (k := k0) (r := r0) isOpen_univ contDiffOn_const contDiffOn_const
      (mem_univ p.snd) (hmem_sph p) (by norm_num)
    dsimp only at hdiv
    have hdk : deriv k0 p.snd = 0 := deriv_const _ _
    have hdr : deriv r0 p.snd = 0 := deriv_const _ _
    have hdk2 : deriv (deriv k0) p.snd = 0 := by
      rw [show deriv k0 = 0 by ext s; exact deriv_const s _]
      exact deriv_const _ _
    have hdr2 : deriv (deriv r0) p.snd = 0 := by
      rw [show deriv r0 = 0 by ext s; exact deriv_const s _]
      exact deriv_const _ _
    rw [hdk, hdr, hdk2, hdr2, hfin_M] at hdiv
    have hht_pos : 0 < height (riemannianCylinderMap p).1 := height_pos _
    have hS : Real.sqrt (height (riemannianCylinderMap p).1 ^ 2 * r0 p.snd ^ 2 +
        (0 * height (riemannianCylinderMap p).1 + r0 p.snd * 0 - k0 p.snd * 0) ^ 2) =
        height (riemannianCylinderMap p).1 * (3 / 4 : ℝ) := by
      have hsq : height (riemannianCylinderMap p).1 ^ 2 * r0 p.snd ^ 2 +
          (0 * height (riemannianCylinderMap p).1 + r0 p.snd * 0 - k0 p.snd * 0) ^ 2 =
          (height (riemannianCylinderMap p).1 * (3 / 4 : ℝ)) ^ 2 := by
        dsimp only [r0, k0]; ring
      rw [hsq, Real.sqrt_sq (by positivity)]
    rw [hS] at hdiv
    have hdiv_val : Manifold.divergence I_P
        (fun z ↦ ‖Manifold.mgradient I_P f z‖⁻¹ • Manifold.mgradient I_P f z)
        (riemannianCylinderMap p) = 5 / 3 := by
      have hne : (height (riemannianCylinderMap p).1 * (3 / 4 : ℝ)) ^ 3 ≠ 0 := by positivity
      have hdiv' : (height (riemannianCylinderMap p).1 * (3 / 4 : ℝ)) ^ 3 *
          Manifold.divergence I_P
            (fun z ↦ ‖Manifold.mgradient I_P f z‖⁻¹ • Manifold.mgradient I_P f z)
            (riemannianCylinderMap p) =
          (height (riemannianCylinderMap p).1 * (3 / 4 : ℝ)) ^ 3 * (5 / 3 : ℝ) := by
        have h1 : (2 * r0 p.snd * 0 * 0 + ((2 : ℝ) - 2) * k0 p.snd * 0 ^ 2 +
              ((2 : ℝ) - 1) * k0 p.snd * r0 p.snd ^ 2 - r0 p.snd ^ 2 * 0) *
              height (riemannianCylinderMap p).1 ^ 3 +
            ((0 ^ 2 + 0 ^ 2 - r0 p.snd * 0 + k0 p.snd * 0) * r0 p.snd ^ 2 +
              2 * ((2 : ℝ) - 3) * k0 p.snd * 0 * r0 p.snd * 0 -
              2 * ((2 : ℝ) - 2) * 0 ^ 2 * k0 p.snd ^ 2) *
              height (riemannianCylinderMap p).1 ^ 2 +
            k0 p.snd * ((2 : ℝ) - 2) * (r0 p.snd * 0 - k0 p.snd * 0) ^ 2 *
              height (riemannianCylinderMap p).1 =
            (height (riemannianCylinderMap p).1 * (3 / 4 : ℝ)) ^ 3 * (5 / 3 : ℝ) := by
          dsimp only [k0, r0]; ring
        have h2 : ((riemannianCylinderMap p).1, p.snd) = riemannianCylinderMap p := rfl
        have h3 : sphereLevelFunction (0 : ℝ → ℝ) k0 r0 = f := rfl
        rw [h2, h3] at hdiv
        linarith
      exact mul_left_cancel₀ hne hdiv'
    rw [hfin_M] at hmc
    have hmc' : (2 : ℝ) * riemannianMeanCurvature I_M I_P riemannianCylinderMap p (ν p) =
        -Manifold.divergence I_P
          (fun z ↦ ‖Manifold.mgradient I_P f z‖⁻¹ • Manifold.mgradient I_P f z)
          (riemannianCylinderMap p) := hmc
    rw [hdiv_val] at hmc'
    linarith
  have hrot : IsRotationallySymmetric riemannianCylinderMap :=
    riemannian_sphere_foliated_isRotationallySymmetric isIsometricImmersion_riemannianCylinderMap
      isHorizontallySphereFoliated_riemannianCylinderMap hν_orth hν_unit hH_eq
      (Or.inl ⟨by norm_num, by rw [hfin_M]⟩)
  exact ⟨ν, hν_orth, hν_unit, hH_eq, hrot⟩

end

end Papers.arxiv_1002_3897
