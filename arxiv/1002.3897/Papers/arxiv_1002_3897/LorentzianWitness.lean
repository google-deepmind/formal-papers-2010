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

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic

/-!
# Concrete Lorentzian Witness for Theorem 3.1 and Printed Equation `(3.2)` Counterexample

This module constructs an explicit spacelike rotational constant mean curvature hypersurface in the
Lorentzian product `ℍ² ×₁ ℝ = (UpperHalfSpace ℝ × ℝ, ds² - dt²)` with radius `R = exp u > 0` and
height profile `t(R) = (3 / 5) * R + (8 / 5) * arctan ((5 * exp R + 3) / 4)`, verifying:

1. **Joint non-vacuity of Theorem 3.1**: `lorentzianCMCHypersurface` satisfies
   `IsSpacelikeHypersurface`, `IsHorizontallySphereFoliated`, admits a global unit timelike normal
   field `N`, and has constant Lorentzian mean curvature `H = -3 / 8 ≠ 0` (`n = 2`).
2. **Genuine-carrier counterexample to printed equation `(3.2)`**: on the same spacelike rotational
   CMC hypersurface (satisfying every standing and local assumption of Section 3, including `c = 0`
   and `H = -3 / 8 ≠ 0`), the squared polynomial printed in equation `(3.2)` (Section 3,
   lines 321–326 of `arXiv:1002.3897v1`) strictly disagrees with `n² H² S_L⁶` at `(0, 0)`.

## Main declarations

* `Papers.«arxiv-1002.3897».lorentzianTime`: height profile `t(R)` with
  `0 < t'(R) = (3 cosh R + 5) / (5 cosh R + 3) < 1` for `R > 0`.
* `Papers.«arxiv-1002.3897».lorentzianCMCHypersurface`,
  `Papers.«arxiv-1002.3897».isSpacelikeHypersurface_lorentzianCMCHypersurface`,
  `Papers.«arxiv-1002.3897».isHorizontallySphereFoliated_lorentzianCMCHypersurface`:
  explicit spacelike horizontally sphere-foliated hypersurface in `ℍ² ×₁ ℝ`.
* `Papers.«arxiv-1002.3897».lorentzian_theorem31_nonvacuous`: joint non-vacuity witness for
  Theorem 3.1 (`lorentzian_sphere_foliated_isRotationallySymmetric`) with `H = -3 / 8 ≠ 0`.
* `Papers.«arxiv-1002.3897».printedLorentzianEq32_false_on_lorentzianCMCHypersurface`:
  genuine-carrier counterexample disproving printed equation `(3.2)`.

## Source correspondence

* `arXiv:1002.3897v1`, Section 3: Equation `(3.2)` (lines 321–326) and Theorem 3.1
  (lines 349–355).

## Formalization notes

Disproves printed equation `(3.2)` on a genuine spacelike rotational CMC hypersurface; see
`## Formalization Notes` in `Papers/arxiv-1002.3897/README.md`.
-/

public section

namespace Papers.arxiv_1002_3897

open Bundle CovariantDerivative FiberBundle Function Manifold Metric Module Set Topology
open TauCeti TauCeti.UpperHalfSpace
open scoped ContDiff InnerProductSpace Manifold Matrix RealInnerProductSpace TauCeti Topology

noncomputable section

private theorem tangentSpaceCastModel_mfderiv_upperHalfSpace_lor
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

/-- Height profile `t(R) = (3 / 5) * R + (8 / 5) * arctan ((5 * exp R + 3) / 4)` for the
explicit spacelike rotational CMC hypersurface (`H = -3 / 8`) in `ℍ² ×₁ ℝ`. -/
def lorentzianTime (R : ℝ) : ℝ :=
  (3 / 5 : ℝ) * R + (8 / 5 : ℝ) * Real.arctan ((5 * Real.exp R + 3) / 4)

/-- Definitional unfolding of `lorentzianTime`. -/
theorem lorentzianTime_def (R : ℝ) :
    lorentzianTime R = (3 / 5 : ℝ) * R + (8 / 5 : ℝ) * Real.arctan ((5 * Real.exp R + 3) / 4) := by
  rfl

private theorem contDiff_lorentzianTime : ContDiff ℝ ∞ lorentzianTime := by
  unfold lorentzianTime
  exact (contDiff_const.mul contDiff_id).add
    (contDiff_const.mul (Real.contDiff_arctan.comp
      (((contDiff_const.mul Real.contDiff_exp).add contDiff_const).div_const 4)))

private theorem hasDerivAt_lorentzianTime (R : ℝ) :
    HasDerivAt lorentzianTime ((3 * Real.cosh R + 5) / (5 * Real.cosh R + 3)) R := by
  have hexp : HasDerivAt (fun x : ℝ ↦ (5 * Real.exp x + 3) / 4) ((5 * Real.exp R) / 4) R := by
    have h1 := ((Real.hasDerivAt_exp R).const_mul 5).add_const 3
    simpa using h1.div_const 4
  have hatan : HasDerivAt (fun x : ℝ ↦ Real.arctan ((5 * Real.exp x + 3) / 4))
      ((1 / (1 + ((5 * Real.exp R + 3) / 4) ^ 2)) * ((5 * Real.exp R) / 4)) R :=
    (Real.hasDerivAt_arctan _).comp R hexp
  have hsum : HasDerivAt lorentzianTime
      ((3 / 5 : ℝ) * 1 + (8 / 5 : ℝ) *
        ((1 / (1 + ((5 * Real.exp R + 3) / 4) ^ 2)) * ((5 * Real.exp R) / 4))) R :=
    ((hasDerivAt_id R).const_mul (3 / 5 : ℝ)).add (hatan.const_mul (8 / 5 : ℝ))
  convert hsum using 1
  have he_pos : 0 < Real.exp R := Real.exp_pos R
  have hcosh : Real.cosh R = (Real.exp R + (Real.exp R)⁻¹) / 2 := by
    rw [Real.cosh_eq, Real.exp_neg]
  have hdenom1 : 5 * Real.cosh R + 3 ≠ 0 := by
    have : 1 ≤ Real.cosh R := Real.one_le_cosh R
    linarith
  have hdenom2 : 1 + ((5 * Real.exp R + 3) / 4) ^ 2 ≠ 0 := by positivity
  rw [hcosh]
  field_simp [he_pos.ne', hdenom1, hdenom2]
  ring

private theorem lorentzianTime_deriv_pos (R : ℝ) :
    0 < (3 * Real.cosh R + 5) / (5 * Real.cosh R + 3) := by
  have h1 : 1 ≤ Real.cosh R := Real.one_le_cosh R
  exact div_pos (by linarith) (by linarith)

private theorem lorentzianTime_deriv_lt_one {R : ℝ} (hR : 0 < R) :
    (3 * Real.cosh R + 5) / (5 * Real.cosh R + 3) < 1 := by
  have h1 : 1 < Real.cosh R := by
    rw [Real.cosh_eq]
    have h2 : 1 < Real.exp R := Real.one_lt_exp_iff.mpr hR
    have h3 : Real.exp (-R) = (Real.exp R)⁻¹ := Real.exp_neg R
    rw [h3]
    have h4 : 0 < (Real.exp R - 1) ^ 2 := sq_pos_of_pos (by linarith)
    have h5 : 0 < Real.exp R := Real.exp_pos R
    rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    have : Real.exp R * (Real.exp R + (Real.exp R)⁻¹) = Real.exp R ^ 2 + 1 := by
      field_simp [h5.ne']
    nlinarith
  rw [div_lt_one (by linarith)]
  linarith

private theorem strictMono_lorentzianTime : StrictMono lorentzianTime :=
  strictMono_of_deriv_pos fun R ↦ by
    rw [(hasDerivAt_lorentzianTime R).deriv]
    exact lorentzianTime_deriv_pos R

private theorem height_lorentzian_pos (θ u : ℝ) :
    0 < Real.cosh (Real.exp u) + Real.sinh (Real.exp u) * Real.sin θ := by
  have hR : 0 < Real.exp u := Real.exp_pos u
  have hsh : 0 < Real.sinh (Real.exp u) := Real.sinh_pos_iff.mpr hR
  have hsin : -1 ≤ Real.sin θ := Real.neg_one_le_sin θ
  have hdiff : Real.cosh (Real.exp u) - Real.sinh (Real.exp u) = Real.exp (-Real.exp u) :=
    Real.cosh_sub_sinh (Real.exp u)
  have hexp_pos : 0 < Real.exp (-Real.exp u) := Real.exp_pos _
  nlinarith

/-- The **explicit spacelike rotational CMC hypersurface** `ℝ × ℝ → ℍ² ×₁ ℝ` with horizontal
slices `S_ℍ((0, 1), exp u)` at height `lorentzianTime (exp u)` and constant Lorentzian mean
curvature `H = -3 / 8`. -/
def lorentzianCMCHypersurface (p : ℝ × ℝ) : UpperHalfSpace ℝ × ℝ :=
  (UpperHalfSpace.mk
      (WithLp.toLp 2 (Real.sinh (Real.exp p.2) * Real.cos p.1,
        Real.cosh (Real.exp p.2) + Real.sinh (Real.exp p.2) * Real.sin p.1))
      (by simpa using height_lorentzian_pos p.1 p.2),
    lorentzianTime (Real.exp p.2))

/-- Coordinate characterization of `lorentzianCMCHypersurface`. -/
theorem lorentzianCMCHypersurface_apply (p : ℝ × ℝ) :
    ((lorentzianCMCHypersurface p).1 : WithLp 2 (ℝ × ℝ)) =
      WithLp.toLp 2 (Real.sinh (Real.exp p.2) * Real.cos p.1,
        Real.cosh (Real.exp p.2) + Real.sinh (Real.exp p.2) * Real.sin p.1) ∧
    (lorentzianCMCHypersurface p).2 = lorentzianTime (Real.exp p.2) := by
  exact ⟨UpperHalfSpace.coe_mk _ _, rfl⟩

private theorem contMDiff_lorentzianCMCHypersurface :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, WithLp 2 (ℝ × ℝ)).prod 𝓘(ℝ, ℝ)) ∞ lorentzianCMCHypersurface := by
  have hfst : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) ∞
      (UpperHalfSpace.coe ∘ fun p : ℝ × ℝ ↦ (lorentzianCMCHypersurface p).1) := by
    have hR : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ Real.exp p.2) := Real.contDiff_exp.comp contDiff_snd
    have hx : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ Real.sinh (Real.exp p.2) * Real.cos p.1) :=
      (Real.contDiff_sinh.comp hR).mul (Real.contDiff_cos.comp contDiff_fst)
    have hy : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦
        Real.cosh (Real.exp p.2) + Real.sinh (Real.exp p.2) * Real.sin p.1) :=
      (Real.contDiff_cosh.comp hR).add
        ((Real.contDiff_sinh.comp hR).mul (Real.contDiff_sin.comp contDiff_fst))
    have hEq : (UpperHalfSpace.coe ∘ fun p : ℝ × ℝ ↦ (lorentzianCMCHypersurface p).1) =
        (WithLp.linearEquiv 2 ℝ (ℝ × ℝ)).symm.toContinuousLinearEquiv ∘
          fun p : ℝ × ℝ ↦ (Real.sinh (Real.exp p.2) * Real.cos p.1,
            Real.cosh (Real.exp p.2) + Real.sinh (Real.exp p.2) * Real.sin p.1) := by
      ext p; simp [lorentzianCMCHypersurface]
    rw [hEq]
    exact ((WithLp.linearEquiv 2 ℝ (ℝ × ℝ)).symm.toContinuousLinearEquiv.contDiff.comp
      (hx.prodMk hy)).contMDiff
  have h1 : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) ∞
      (fun p : ℝ × ℝ ↦ (lorentzianCMCHypersurface p).1) :=
    (UpperHalfSpace.contMDiff_coe_comp_iff (n := ∞)).mp hfst
  have h2 : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × ℝ ↦ (lorentzianCMCHypersurface p).2) :=
    (contDiff_lorentzianTime.comp (Real.contDiff_exp.comp contDiff_snd)).contMDiff
  exact h1.prodMk h2

private theorem lorentzProductMetric_mfderiv_lorentzianCMCHypersurface
    (p : ℝ × ℝ) (v : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    let R : ℝ := Real.exp p.2
    let xn : ℝ := Real.cosh R + Real.sinh R * Real.sin p.1
    let t' : ℝ := (3 * Real.cosh R + 5) / (5 * Real.cosh R + 3) * R
    let u : ℝ × ℝ := NormedSpace.fromTangentSpace p v
    lorentzProductMetric (lorentzianCMCHypersurface p)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, WithLp 2 (ℝ × ℝ)).prod 𝓘(ℝ, ℝ))
          lorentzianCMCHypersurface p v)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, WithLp 2 (ℝ × ℝ)).prod 𝓘(ℝ, ℝ))
          lorentzianCMCHypersurface p v) =
      (Real.sinh R / xn) ^ 2 * (u.1 + u.2 * R * Real.cos p.1) ^ 2 +
        u.2 ^ 2 * (R ^ 2 - t' ^ 2) := by
  intro R xn t' u
  let I_M := 𝓘(ℝ, ℝ × ℝ)
  let I_P := 𝓘(ℝ, WithLp 2 (ℝ × ℝ)).prod 𝓘(ℝ, ℝ)
  have hφ1_md : MDifferentiableAt I_M 𝓘(ℝ, WithLp 2 (ℝ × ℝ))
      (fun q : ℝ × ℝ ↦ (lorentzianCMCHypersurface q).1) p :=
    (contMDiff_fst.comp contMDiff_lorentzianCMCHypersurface).mdifferentiableAt (by simp)
  have hφ2_md : MDifferentiableAt I_M 𝓘(ℝ, ℝ)
      (fun q : ℝ × ℝ ↦ (lorentzianCMCHypersurface q).2) p :=
    (contMDiff_snd.comp contMDiff_lorentzianCMCHypersurface).mdifferentiableAt (by simp)
  have hR_fd : HasFDerivAt (fun q : ℝ × ℝ ↦ Real.exp q.2)
      (R • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    (Real.hasDerivAt_exp p.2).comp_hasFDerivAt p (hasFDerivAt_snd (𝕜 := ℝ))
  have hsh_fd : HasFDerivAt (fun q : ℝ × ℝ ↦ Real.sinh (Real.exp q.2))
      (Real.cosh R • R • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    change HasFDerivAt (Real.sinh ∘ fun q : ℝ × ℝ ↦ Real.exp q.2) _ p
    exact (Real.hasDerivAt_sinh (Real.exp p.2)).comp_hasFDerivAt p hR_fd
  have hch_fd : HasFDerivAt (fun q : ℝ × ℝ ↦ Real.cosh (Real.exp q.2))
      (Real.sinh R • R • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    change HasFDerivAt (Real.cosh ∘ fun q : ℝ × ℝ ↦ Real.exp q.2) _ p
    exact (Real.hasDerivAt_cosh (Real.exp p.2)).comp_hasFDerivAt p hR_fd
  have hcos_fd : HasFDerivAt (fun q : ℝ × ℝ ↦ Real.cos q.1)
      ((-Real.sin p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    (Real.hasDerivAt_cos p.1).comp_hasFDerivAt p (hasFDerivAt_fst (𝕜 := ℝ))
  have hsin_fd : HasFDerivAt (fun q : ℝ × ℝ ↦ Real.sin q.1)
      ((Real.cos p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    (Real.hasDerivAt_sin p.1).comp_hasFDerivAt p (hasFDerivAt_fst (𝕜 := ℝ))
  have hx_fd := hsh_fd.mul hcos_fd
  have hy_fd := hch_fd.add (hsh_fd.mul hsin_fd)
  have ht_fd : HasFDerivAt (fun q : ℝ × ℝ ↦ lorentzianTime (Real.exp q.2))
      (((3 * Real.cosh R + 5) / (5 * Real.cosh R + 3)) • R • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    change HasFDerivAt (lorentzianTime ∘ fun q : ℝ × ℝ ↦ Real.exp q.2) _ p
    exact (hasDerivAt_lorentzianTime (Real.exp p.2)).comp_hasFDerivAt p hR_fd
  have hcoe_fd : HasFDerivAt
      (fun q : ℝ × ℝ ↦ ((lorentzianCMCHypersurface q).1 : WithLp 2 (ℝ × ℝ)))
      (((WithLp.linearEquiv 2 ℝ (ℝ × ℝ)).symm.toContinuousLinearEquiv : (ℝ × ℝ) →L[ℝ]
          WithLp 2 (ℝ × ℝ)).comp
        ((Real.sinh (Real.exp p.2) • (-Real.sin p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
            Real.cos p.1 • Real.cosh R • R • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
          (Real.sinh R • R • ContinuousLinearMap.snd ℝ ℝ ℝ +
            (Real.sinh (Real.exp p.2) • Real.cos p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ +
              Real.sin p.1 • Real.cosh R • R • ContinuousLinearMap.snd ℝ ℝ ℝ)))) p := by
    have h1 := ((WithLp.linearEquiv 2 ℝ (ℝ × ℝ)).symm.toContinuousLinearEquiv.hasFDerivAt).comp p
      (hx_fd.prodMk hy_fd)
    exact h1.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun q ↦ by simp [lorentzianCMCHypersurface])
  have hmf1 : tangentSpaceCastModel 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) (lorentzianCMCHypersurface p).1
      (mfderiv I_M 𝓘(ℝ, WithLp 2 (ℝ × ℝ))
        (fun q : ℝ × ℝ ↦ (lorentzianCMCHypersurface q).1) p v) =
      WithLp.toLp 2
        (u.2 * (Real.cosh R * R * Real.cos p.1) - u.1 * (Real.sinh R * Real.sin p.1),
         u.2 * (Real.sinh R * R + Real.cosh R * R * Real.sin p.1) +
          u.1 * (Real.sinh R * Real.cos p.1)) := by
    rw [tangentSpaceCastModel_mfderiv_upperHalfSpace_lor hφ1_md v, hcoe_fd.fderiv]
    apply (WithLp.linearEquiv 2 ℝ (ℝ × ℝ)).injective
    ext
    · simp [R, u]; ring
    · simp [R, u]; ring
  have hmf2 : NormedSpace.fromTangentSpace (lorentzianCMCHypersurface p).2
      (mfderiv I_M 𝓘(ℝ, ℝ)
        (fun q : ℝ × ℝ ↦ (lorentzianCMCHypersurface q).2) p v) = u.2 * t' := by
    have h1 : mfderiv I_M 𝓘(ℝ, ℝ) (fun q : ℝ × ℝ ↦ (lorentzianCMCHypersurface q).2) p v =
        ((3 * Real.cosh R + 5) / (5 * Real.cosh R + 3)) * (R * u.2) := by
      rw [mfderiv_eq_fderiv]
      change fderiv ℝ (fun q : ℝ × ℝ ↦ lorentzianTime (Real.exp q.2)) p u = _
      rw [ht_fd.fderiv]
      simp [u]
    rw [h1]; change ((3 * Real.cosh R + 5) / (5 * Real.cosh R + 3)) * (R * u.2) = u.2 * t'
    dsimp only [t']; ring
  have hprod : Manifold.tangentSpaceProdEquiv (lorentzianCMCHypersurface p)
      (mfderiv I_M I_P lorentzianCMCHypersurface p v) =
      (mfderiv I_M 𝓘(ℝ, WithLp 2 (ℝ × ℝ))
          (fun q : ℝ × ℝ ↦ (lorentzianCMCHypersurface q).1) p v,
        mfderiv I_M 𝓘(ℝ, ℝ)
          (fun q : ℝ × ℝ ↦ (lorentzianCMCHypersurface q).2) p v) := by
    rw [Manifold.tangentSpaceProdEquiv_apply]
    change mfderiv I_M I_P
      (fun q ↦ ((lorentzianCMCHypersurface q).1, (lorentzianCMCHypersurface q).2)) p v = _
    rw [mfderiv_prodMk hφ1_md hφ2_md]
    rfl
  rw [lorentzProductMetric_apply, hprod]
  dsimp only
  rw [UpperHalfSpace.inner_def, hmf1, hmf2]
  have hht : height (lorentzianCMCHypersurface p).1 = xn := by
    simp [lorentzianCMCHypersurface, xn, R]
  rw [hht, WithLp.prod_inner_apply]
  have hxn_ne : xn ≠ 0 := (height_lorentzian_pos p.1 p.2).ne'
  have hsc : Real.sin p.1 ^ 2 = 1 - Real.cos p.1 ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq p.1]
  have hch2 : Real.cosh R ^ 2 = 1 + Real.sinh R ^ 2 := by
    linarith [Real.cosh_sq_sub_sinh_sq R]
  simp only [RCLike.inner_apply, conj_trivial]
  field_simp [hxn_ne]
  dsimp only [xn]
  ring_nf
  rw [hch2, hsc]
  ring

/-- `lorentzianCMCHypersurface` is a spacelike hypersurface immersion in `ℍ² ×₁ ℝ`. -/
theorem isSpacelikeHypersurface_lorentzianCMCHypersurface :
    IsSpacelikeHypersurface 𝓘(ℝ, ℝ × ℝ) lorentzianCMCHypersurface := by
  have hsp_pos : ∀ (p : ℝ × ℝ) (v : TangentSpace 𝓘(ℝ, ℝ × ℝ) p), v ≠ 0 →
      0 < lorentzProductMetric (lorentzianCMCHypersurface p)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, WithLp 2 (ℝ × ℝ)).prod 𝓘(ℝ, ℝ))
          lorentzianCMCHypersurface p v)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, WithLp 2 (ℝ × ℝ)).prod 𝓘(ℝ, ℝ))
          lorentzianCMCHypersurface p v) := by
    intro p v hv
    rw [lorentzProductMetric_mfderiv_lorentzianCMCHypersurface p v]
    set u : ℝ × ℝ := NormedSpace.fromTangentSpace p v
    have hu : u ≠ 0 := fun h0 ↦ hv ((NormedSpace.fromTangentSpace p).map_eq_zero_iff.mp h0)
    set R : ℝ := Real.exp p.2
    have hR : 0 < R := Real.exp_pos p.2
    have hsh : 0 < Real.sinh R := Real.sinh_pos_iff.mpr hR
    have hxn : 0 < Real.cosh R + Real.sinh R * Real.sin p.1 := height_lorentzian_pos p.1 p.2
    have hq_pos : 0 < (3 * Real.cosh R + 5) / (5 * Real.cosh R + 3) := lorentzianTime_deriv_pos R
    have hq_lt : (3 * Real.cosh R + 5) / (5 * Real.cosh R + 3) < 1 :=
      lorentzianTime_deriv_lt_one hR
    have hRt : 0 < R ^ 2 - ((3 * Real.cosh R + 5) / (5 * Real.cosh R + 3) * R) ^ 2 := by
      have h1 : ((3 * Real.cosh R + 5) / (5 * Real.cosh R + 3)) ^ 2 < 1 := by nlinarith
      nlinarith [sq_pos_of_pos hR]
    by_cases hu2 : u.2 = 0
    · have hu1 : u.1 ≠ 0 := fun h0 ↦ hu (Prod.ext h0 hu2)
      rw [hu2]
      have hterm : 0 < (Real.sinh R / (Real.cosh R + Real.sinh R * Real.sin p.1)) ^ 2 *
          u.1 ^ 2 := by positivity
      simpa using hterm
    · have h1 : 0 ≤ (Real.sinh R / (Real.cosh R + Real.sinh R * Real.sin p.1)) ^ 2 *
          (u.1 + u.2 * R * Real.cos p.1) ^ 2 := by positivity
      have h2 : 0 < u.2 ^ 2 *
          (R ^ 2 - ((3 * Real.cosh R + 5) / (5 * Real.cosh R + 3) * R) ^ 2) :=
        mul_pos (sq_pos_of_ne_zero hu2) hRt
      linarith
  refine ⟨?_, ?_, hsp_pos⟩
  · refine contMDiff_lorentzianCMCHypersurface.isImmersion_of_injective_mfderiv (by simp) fun p ↦ ?_
    rw [injective_iff_map_eq_zero]
    intro v hv
    by_contra hv0
    have hpos := hsp_pos p v hv0
    have hv' : mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, WithLp 2 (ℝ × ℝ)).prod 𝓘(ℝ, ℝ))
        lorentzianCMCHypersurface p v = 0 := hv
    rw [hv', map_zero] at hpos
    exact lt_irrefl 0 hpos
  · rw [Module.finrank_prod, (WithLp.linearEquiv 2 ℝ (ℝ × ℝ)).finrank_eq, Module.finrank_prod]

/-- Every horizontal slice of `lorentzianCMCHypersurface` at height `lorentzianTime (exp u)` equals
the Euclidean sphere `S_Euc⁺(0, cosh (exp u), sinh (exp u))`. -/
theorem horizontalSlice_lorentzianCMCHypersurface (u : ℝ) :
    horizontalSlice lorentzianCMCHypersurface (lorentzianTime (Real.exp u)) =
      euclideanUpperSphere (0 : ℝ) (Real.cosh (Real.exp u)) (Real.sinh (Real.exp u)) := by
  ext x
  rw [mem_horizontalSlice_iff, mem_euclideanUpperSphere_iff]
  constructor
  · rintro ⟨⟨θ, u'⟩, hp⟩
    have ht_eq : lorentzianTime (Real.exp u') = lorentzianTime (Real.exp u) :=
      congrArg Prod.snd hp
    have hu' : u' = u := Real.exp_injective (strictMono_lorentzianTime.injective ht_eq)
    subst hu'
    have hx : x = (lorentzianCMCHypersurface (θ, u')).1 := (congrArg Prod.fst hp).symm
    rw [hx]
    have hsc := Real.sin_sq_add_cos_sq θ
    simp only [lorentzianCMCHypersurface, UpperHalfSpace.coe_mk, UpperHalfSpace.height_mk,
      WithLp.toLp_fst, WithLp.toLp_snd, sub_zero, Real.norm_eq_abs, sq_abs, add_sub_cancel_left]
    nlinarith [sq_nonneg (Real.sinh (Real.exp u'))]
  · intro hx
    have hsph : ((x : WithLp 2 (ℝ × ℝ)).fst) ^ 2 +
        (height x - Real.cosh (Real.exp u)) ^ 2 = Real.sinh (Real.exp u) ^ 2 := by
      simpa using hx
    set r := Real.sinh (Real.exp u)
    have hr : 0 < r := Real.sinh_pos_iff.mpr (Real.exp_pos u)
    set a := (x : WithLp 2 (ℝ × ℝ)).fst / r
    set b := (height x - Real.cosh (Real.exp u)) / r
    have hab : a ^ 2 + b ^ 2 = 1 := by
      dsimp only [a, b]
      field_simp [hr.ne']
      exact hsph
    have hb_le1 : |b| ≤ 1 := by
      have : b ^ 2 ≤ 1 ^ 2 := by nlinarith [sq_nonneg a]
      simpa [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt this
    have hb_mem : b ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp hb_le1
    set θ : ℝ := if 0 ≤ a then Real.arcsin b else Real.pi - Real.arcsin b
    have hsin : Real.sin θ = b := by
      dsimp only [θ]
      split_ifs
      · exact Real.sin_arcsin hb_mem.1 hb_mem.2
      · rw [Real.sin_pi_sub, Real.sin_arcsin hb_mem.1 hb_mem.2]
    have hcos : Real.cos θ = a := by
      have hsq : Real.sqrt (1 - b ^ 2) = |a| := by
        rw [show 1 - b ^ 2 = a ^ 2 by linarith, Real.sqrt_sq_eq_abs]
      dsimp only [θ]
      split_ifs with ha
      · rw [Real.cos_arcsin, hsq, abs_of_nonneg ha]
      · push Not at ha
        rw [Real.cos_pi_sub, Real.cos_arcsin, hsq, abs_of_neg ha, neg_neg]
    refine ⟨(θ, u), Prod.ext ?_ rfl⟩
    apply UpperHalfSpace.ext_fst_height
    · simp only [lorentzianCMCHypersurface, UpperHalfSpace.coe_mk, WithLp.toLp_fst]
      rw [hcos]; dsimp only [a, r]; field_simp [hr.ne']
    · simp only [lorentzianCMCHypersurface, UpperHalfSpace.height_mk, WithLp.toLp_snd]
      rw [hsin]; dsimp only [b, r]
      field_simp [hr.ne']; ring

/-- `lorentzianCMCHypersurface` is horizontally sphere-foliated in `ℍ² ×₁ ℝ`. -/
theorem isHorizontallySphereFoliated_lorentzianCMCHypersurface :
    IsHorizontallySphereFoliated 𝓘(ℝ, ℝ × ℝ) lorentzianCMCHypersurface where
  isImmersion := isSpacelikeHypersurface_lorentzianCMCHypersurface.isImmersion
  finrank_eq := isSpacelikeHypersurface_lorentzianCMCHypersurface.finrank_eq
  regular_snd := fun p ↦ by
    rw [isRegularPoint_iff]
    set R := Real.exp p.2
    set c := (3 * Real.cosh R + 5) / (5 * Real.cosh R + 3)
    have ht'_pos : 0 < c * R := mul_pos (lorentzianTime_deriv_pos R) (Real.exp_pos p.2)
    have hR_fd : HasFDerivAt (fun q : ℝ × ℝ ↦ Real.exp q.2)
        (R • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
      (Real.hasDerivAt_exp p.2).comp_hasFDerivAt p (hasFDerivAt_snd (𝕜 := ℝ))
    have ht_fd : HasFDerivAt (Prod.snd ∘ lorentzianCMCHypersurface)
        (c • R • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
      (hasDerivAt_lorentzianTime R).comp_hasFDerivAt p hR_fd
    intro y
    set yr : ℝ := NormedSpace.fromTangentSpace ((Prod.snd ∘ lorentzianCMCHypersurface) p) y
    refine ⟨(NormedSpace.fromTangentSpace p).symm (0, yr / (c * R)), ?_⟩
    rw [mfderiv_eq_fderiv, ht_fd.fderiv]
    apply (NormedSpace.fromTangentSpace ((Prod.snd ∘ lorentzianCMCHypersurface) p)).injective
    change c * (R * (yr / (c * R))) = yr
    have hmul : c * (R * (yr / (c * R))) = (c * R) * (yr / (c * R)) := by ring
    rw [hmul, mul_div_cancel₀ _ ht'_pos.ne']
  slice_is_sphere := fun t ht ↦ by
    obtain ⟨x, hx⟩ := ht
    obtain ⟨⟨θ, u⟩, hp⟩ := mem_horizontalSlice_iff.mp hx
    have ht_eq : t = lorentzianTime (Real.exp u) := (congrArg Prod.snd hp).symm
    rw [ht_eq, horizontalSlice_lorentzianCMCHypersurface u]
    have hR : 0 < Real.exp u := Real.exp_pos u
    let c0 : UpperHalfSpace ℝ :=
      UpperHalfSpace.mk (WithLp.toLp 2 ((0 : ℝ), (1 : ℝ)))
        (show 0 < (WithLp.toLp 2 ((0 : ℝ), (1 : ℝ))).snd by simp)
    refine ⟨c0, Real.exp u, hR, ?_⟩
    have h1 := hyperbolicSphere_eq_euclideanUpperSphere c0 hR.le
    have hfst : (c0 : WithLp 2 (ℝ × ℝ)).fst = 0 := by
      dsimp only [c0]; rw [UpperHalfSpace.coe_mk]; rfl
    have hht : height c0 = 1 := by
      dsimp only [c0]; rw [UpperHalfSpace.height_mk]; rfl
    rw [hfst, hht, one_mul, one_mul] at h1
    exact h1.symm

private def lorentzianRadiusOfTime (τ : ℝ) : ℝ :=
  Function.invFun lorentzianTime τ

private theorem lorentzianRadiusOfTime_apply (R : ℝ) :
    lorentzianRadiusOfTime (lorentzianTime R) = R :=
  Function.leftInverse_invFun strictMono_lorentzianTime.injective R

private theorem contDiffAt_lorentzianRadiusOfTime (R : ℝ) :
    ContDiffAt ℝ ∞ lorentzianRadiusOfTime (lorentzianTime R) ∧
    HasDerivAt lorentzianRadiusOfTime
      ((5 * Real.cosh R + 3) / (3 * Real.cosh R + 5)) (lorentzianTime R) := by
  have hd : HasDerivAt lorentzianTime ((3 * Real.cosh R + 5) / (5 * Real.cosh R + 3)) R :=
    hasDerivAt_lorentzianTime R
  have hd_ne : (3 * Real.cosh R + 5) / (5 * Real.cosh R + 3) ≠ 0 :=
    (lorentzianTime_deriv_pos R).ne'
  have hsd : HasStrictDerivAt lorentzianTime
      ((3 * Real.cosh R + 5) / (5 * Real.cosh R + 3)) R :=
    (contDiff_lorentzianTime.contDiffAt).hasStrictDerivAt hd (by simp)
  let f' : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ
    (Units.mk0 ((3 * Real.cosh R + 5) / (5 * Real.cosh R + 3)) hd_ne)
  have hf' : HasFDerivAt lorentzianTime (f' : ℝ →L[ℝ] ℝ) R := by
    convert hd.hasFDerivAt using 1
    apply ContinuousLinearMap.ext
    intro x; simp [f', ContinuousLinearEquiv.unitsEquivAut]
  have hcd_loc := (contDiff_lorentzianTime.contDiffAt (x := R)).to_localInverse hf' (by simp)
  have hev : lorentzianRadiusOfTime =ᶠ[𝓝 (lorentzianTime R)]
      ((contDiff_lorentzianTime.contDiffAt (x := R)).localInverse hf' (by simp)) := by
    have huniq := ((contDiff_lorentzianTime.contDiffAt (x := R)).hasStrictFDerivAt hf'
      (by simp)).localInverse_unique (g := lorentzianRadiusOfTime)
      (Filter.Eventually.of_forall lorentzianRadiusOfTime_apply)
    exact huniq
  have hcd : ContDiffAt ℝ ∞ lorentzianRadiusOfTime (lorentzianTime R) :=
    hcd_loc.congr_of_eventuallyEq hev
  have hd_inv : HasDerivAt lorentzianRadiusOfTime
      (((3 * Real.cosh R + 5) / (5 * Real.cosh R + 3))⁻¹) (lorentzianTime R) := by
    have hloc := (hsd.to_localInverse hd_ne).hasDerivAt
    have hev2 : lorentzianRadiusOfTime =ᶠ[𝓝 (lorentzianTime R)]
        hsd.localInverse lorentzianTime _ R hd_ne :=
      hsd.hasStrictFDerivAt.localInverse_unique (g := lorentzianRadiusOfTime)
        (Filter.Eventually.of_forall lorentzianRadiusOfTime_apply)
    exact hloc.congr_of_eventuallyEq hev2
  refine ⟨hcd, ?_⟩
  convert hd_inv using 1
  rw [inv_div]

private theorem isOpen_image_lorentzianTime_Ioi :
    IsOpen (lorentzianTime '' Set.Ioi (0 : ℝ)) := by
  rw [isOpen_iff_mem_nhds]
  rintro τ ⟨R, hR, rfl⟩
  have hd := hasDerivAt_lorentzianTime R
  have hd_ne := (lorentzianTime_deriv_pos R).ne'
  have hsd := (contDiff_lorentzianTime.contDiffAt).hasStrictDerivAt hd (by simp)
  rw [← hsd.map_nhds_eq hd_ne]
  exact Filter.image_mem_map (Ioi_mem_nhds hR)

private theorem lorentzian_cmc_second_derivs (R : ℝ) :
    let k : ℝ → ℝ := fun τ ↦ Real.cosh (lorentzianRadiusOfTime τ)
    let r : ℝ → ℝ := fun τ ↦ Real.sinh (lorentzianRadiusOfTime τ)
    let D : ℝ := 3 * Real.cosh R + 5
    let N : ℝ := 5 * Real.cosh R + 3
    let R' : ℝ := N / D
    let R'' : ℝ := 16 * Real.sinh R * N / D ^ 3
    deriv k (lorentzianTime R) = Real.sinh R * R' ∧
    deriv r (lorentzianTime R) = Real.cosh R * R' ∧
    deriv (deriv k) (lorentzianTime R) = Real.sinh R * R'' + Real.cosh R * R' ^ 2 ∧
    deriv (deriv r) (lorentzianTime R) = Real.cosh R * R'' + Real.sinh R * R' ^ 2 := by
  intro k r D N R' R''
  have hd_all : ∀ τ ∈ Set.range lorentzianTime,
      HasDerivAt lorentzianRadiusOfTime
        ((5 * Real.cosh (lorentzianRadiusOfTime τ) + 3) /
          (3 * Real.cosh (lorentzianRadiusOfTime τ) + 5)) τ := by
    rintro _ ⟨x, rfl⟩
    rw [lorentzianRadiusOfTime_apply]
    exact (contDiffAt_lorentzianRadiusOfTime x).2
  have hrange_open : IsOpen (Set.range lorentzianTime) := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨x, rfl⟩
    have hd := hasDerivAt_lorentzianTime x
    have hd_ne := (lorentzianTime_deriv_pos x).ne'
    have hsd := (contDiff_lorentzianTime.contDiffAt).hasStrictDerivAt hd (by simp)
    rw [← hsd.map_nhds_eq hd_ne]
    exact Filter.mem_of_superset (Filter.image_mem_map Filter.univ_mem)
      (Set.image_subset_range _ _)
  have hR_hd := (contDiffAt_lorentzianRadiusOfTime R).2
  have hk_ev : deriv k =ᶠ[𝓝 (lorentzianTime R)]
      fun τ ↦ Real.sinh (lorentzianRadiusOfTime τ) *
        ((5 * Real.cosh (lorentzianRadiusOfTime τ) + 3) /
          (3 * Real.cosh (lorentzianRadiusOfTime τ) + 5)) := by
    filter_upwards [hrange_open.mem_nhds (Set.mem_range_self R)] with τ hτ
    exact ((Real.hasDerivAt_cosh _).comp τ (hd_all τ hτ)).deriv
  have hr_ev : deriv r =ᶠ[𝓝 (lorentzianTime R)]
      fun τ ↦ Real.cosh (lorentzianRadiusOfTime τ) *
        ((5 * Real.cosh (lorentzianRadiusOfTime τ) + 3) /
          (3 * Real.cosh (lorentzianRadiusOfTime τ) + 5)) := by
    filter_upwards [hrange_open.mem_nhds (Set.mem_range_self R)] with τ hτ
    exact ((Real.hasDerivAt_sinh _).comp τ (hd_all τ hτ)).deriv
  have hD_ne : D ≠ 0 := by
    have : 1 ≤ Real.cosh R := Real.one_le_cosh R
    dsimp only [D]; linarith
  have hch_hd : HasDerivAt (fun τ ↦ Real.cosh (lorentzianRadiusOfTime τ))
      (Real.sinh R * R') (lorentzianTime R) := by
    have h1 := (Real.hasDerivAt_cosh (lorentzianRadiusOfTime (lorentzianTime R))).comp
      (lorentzianTime R) hR_hd
    rw [lorentzianRadiusOfTime_apply] at h1
    exact h1
  have hsh_hd : HasDerivAt (fun τ ↦ Real.sinh (lorentzianRadiusOfTime τ))
      (Real.cosh R * R') (lorentzianTime R) := by
    have h1 := (Real.hasDerivAt_sinh (lorentzianRadiusOfTime (lorentzianTime R))).comp
      (lorentzianTime R) hR_hd
    rw [lorentzianRadiusOfTime_apply] at h1
    exact h1
  have hR'_hd : HasDerivAt
      (fun τ ↦ (5 * Real.cosh (lorentzianRadiusOfTime τ) + 3) /
        (3 * Real.cosh (lorentzianRadiusOfTime τ) + 5))
      R'' (lorentzianTime R) := by
    have hnum := (hch_hd.const_mul 5).add_const 3
    have hden := (hch_hd.const_mul 3).add_const 5
    have hq := hnum.div hden (by simpa [lorentzianRadiusOfTime_apply, D] using hD_ne)
    convert hq using 1
    rw [lorentzianRadiusOfTime_apply]
    dsimp only [R'', R', N, D]
    field_simp [hD_ne]
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [lorentzianRadiusOfTime_apply, R', N, D] using hk_ev.self_of_nhds
  · simpa [lorentzianRadiusOfTime_apply, R', N, D] using hr_ev.self_of_nhds
  · have h1 := (hsh_hd.mul hR'_hd).congr_of_eventuallyEq hk_ev
    rw [h1.deriv, lorentzianRadiusOfTime_apply]
    dsimp only [R', N, D]
    ring
  · have h1 := (hch_hd.mul hR'_hd).congr_of_eventuallyEq hr_ev
    rw [h1.deriv, lorentzianRadiusOfTime_apply]
    dsimp only [R', N, D]
    ring

/-- Pure algebraic identity evaluating the repaired Lorentzian divergence polynomial at `n = 2`
along the CMC profile `k = cosh R, r = sinh R, R' = (5 cosh R + 3) / (3 cosh R + 5)`. -/
private theorem lorentzian_cmc_poly_eval (R xn : ℝ) :
    let c : ℝ := Real.cosh R
    let s : ℝ := Real.sinh R
    let D : ℝ := 3 * c + 5
    let N : ℝ := 5 * c + 3
    let R' : ℝ := N / D
    let R'' : ℝ := 16 * s * N / D ^ 3
    let k' : ℝ := s * R'
    let r' : ℝ := c * R'
    let k'' : ℝ := s * R'' + c * R' ^ 2
    let r'' : ℝ := c * R'' + s * R' ^ 2
    let S_L : ℝ := 4 * s ^ 2 * xn / D
    (-(xn ^ 2 * s ^ 2) + ((xn - c) * k' + s * r') ^ 2 = S_L ^ 2) ∧
    ((2 * s * r' * k' + ((2 : ℝ) - 2) * c * k' ^ 2 -
          ((2 : ℝ) - 1) * c * s ^ 2 - s ^ 2 * k'') * xn ^ 3 +
        ((k' ^ 2 + r' ^ 2 - s * r'' + c * k'') * s ^ 2 +
          2 * ((2 : ℝ) - 3) * c * k' * s * r' -
          2 * ((2 : ℝ) - 2) * k' ^ 2 * c ^ 2) * xn ^ 2 +
        c * ((2 : ℝ) - 2) * (s * r' - c * k') ^ 2 * xn =
      S_L ^ 3 * (3 / 4 : ℝ)) := by
  intro c s D N R' R'' k' r' k'' r'' S_L
  have hD_ne : 3 * c + 5 ≠ 0 := by have := Real.one_le_cosh R; dsimp only [c]; linarith
  have hs2 : s ^ 2 = c ^ 2 - 1 := by
    dsimp only [s, c]; linarith [Real.cosh_sq_sub_sinh_sq R]
  dsimp only [S_L, k'', r'', k', r', R'', R', N, D]
  clear S_L k'' r'' k' r' R'' R' N D
  generalize c = C at hD_ne hs2 ⊢
  generalize s = S at hs2 ⊢
  generalize hd : 3 * C + 5 = d at hD_ne ⊢
  have hS4 : S ^ 4 = (S ^ 2) ^ 2 := by ring
  have hS6 : S ^ 6 = (S ^ 2) ^ 3 := by ring
  constructor
  · apply mul_left_cancel₀ (pow_ne_zero 2 hD_ne)
    field_simp [hD_ne]
    subst hd
    ring_nf
    simp only [hS4, hs2]
    ring
  · apply mul_left_cancel₀ (pow_ne_zero 3 hD_ne)
    field_simp [hD_ne]
    subst hd
    ring_nf
    simp only [hS6, hS4, hs2]
    ring

/-- **Joint non-vacuity witness for Theorem 3.1**:
the explicit spacelike rotational hypersurface `lorentzianCMCHypersurface` satisfies every
hypothesis of `lorentzian_sphere_foliated_isRotationallySymmetric` jointly with constant
Lorentzian mean curvature `H = -3 / 8 ≠ 0` and `n = 2`, and Theorem 3.1 yields
`IsRotationallySymmetric lorentzianCMCHypersurface`. -/
theorem lorentzian_theorem31_nonvacuous :
    ∃ (N : Π q : UpperHalfSpace ℝ × ℝ,
        TangentSpace (𝓘(ℝ, WithLp 2 (ℝ × ℝ)).prod 𝓘(ℝ, ℝ)) q),
      (∀ p : ℝ × ℝ, IsUnitTimelikeNormalAt 𝓘(ℝ, ℝ × ℝ) lorentzianCMCHypersurface p N) ∧
      (∀ p : ℝ × ℝ, lorentzianMeanCurvature
        isSpacelikeHypersurface_lorentzianCMCHypersurface p N = -3 / 8) ∧
      IsRotationallySymmetric lorentzianCMCHypersurface := by
  let I_M := 𝓘(ℝ, ℝ × ℝ)
  let I_P := 𝓘(ℝ, WithLp 2 (ℝ × ℝ)).prod 𝓘(ℝ, ℝ)
  let J : Set ℝ := lorentzianTime '' Set.Ioi (0 : ℝ)
  let k : ℝ → ℝ := fun τ ↦ Real.cosh (lorentzianRadiusOfTime τ)
  let r : ℝ → ℝ := fun τ ↦ Real.sinh (lorentzianRadiusOfTime τ)
  let f : UpperHalfSpace ℝ × ℝ → ℝ := sphereLevelFunction (0 : ℝ → ℝ) k r
  let Z : Π q : UpperHalfSpace ℝ × ℝ, TangentSpace I_P q :=
    fun q ↦ (Real.sqrt (-lorentzProductMetric q
      (lorentzGradient f q) (lorentzGradient f q)))⁻¹ • lorentzGradient f q
  have hJ : IsOpen J := isOpen_image_lorentzianTime_Ioi
  have hk_cd : ContDiffOn ℝ ∞ k J := by
    rintro τ ⟨R, _, rfl⟩
    exact (Real.contDiff_cosh.contDiffAt.comp (lorentzianTime R)
      (contDiffAt_lorentzianRadiusOfTime R).1).contDiffWithinAt
  have hr_cd : ContDiffOn ℝ ∞ r J := by
    rintro τ ⟨R, _, rfl⟩
    exact (Real.contDiff_sinh.contDiffAt.comp (lorentzianTime R)
      (contDiffAt_lorentzianRadiusOfTime R).1).contDiffWithinAt
  have hf2 : ContMDiffOn I_P 𝓘(ℝ) 2 f (univ ×ˢ J) :=
    contMDiffOn_sphereLevelFunction contDiffOn_const (hk_cd.of_le (by simp)) (hr_cd.of_le (by simp))
  have hlevel : ∀ p : ℝ × ℝ, (f ∘ lorentzianCMCHypersurface) =ᶠ[𝓝 p] 0 := fun p ↦ by
    refine Filter.Eventually.of_forall fun q ↦ ?_
    change f (lorentzianCMCHypersurface q) = 0
    rw [sphereLevelFunction_eq_zero_iff]
    change (lorentzianCMCHypersurface q).1 ∈
      euclideanUpperSphere (0 : ℝ)
        (Real.cosh (lorentzianRadiusOfTime (lorentzianTime (Real.exp q.2))))
        (Real.sinh (lorentzianRadiusOfTime (lorentzianTime (Real.exp q.2))))
    rw [lorentzianRadiusOfTime_apply, ← horizontalSlice_lorentzianCMCHypersurface q.2]
    exact mem_horizontalSlice_iff.mpr ⟨q, rfl⟩
  have htl : ∀ p : ℝ × ℝ,
      lorentzProductMetric (lorentzianCMCHypersurface p)
        (lorentzGradient f (lorentzianCMCHypersurface p))
        (lorentzGradient f (lorentzianCMCHypersurface p)) < 0 := by
    intro p
    have hpJ : (lorentzianCMCHypersurface p).2 ∈ J := ⟨Real.exp p.2, Real.exp_pos p.2, rfl⟩
    have hf_diff : MDifferentiableAt I_P 𝓘(ℝ) f (lorentzianCMCHypersurface p) :=
      (hf2.contMDiffAt ((isOpen_univ.prod hJ).mem_nhds ⟨mem_univ _, hpJ⟩)).mdifferentiableAt
        (by norm_num)
    have hsph : (lorentzianCMCHypersurface p).1 ∈
        euclideanUpperSphere (0 : ℝ) (k (lorentzianCMCHypersurface p).2)
          (r (lorentzianCMCHypersurface p).2) := by
      have := (hlevel p).self_of_nhds
      change f (lorentzianCMCHypersurface p) = 0 at this
      exact sphereLevelFunction_eq_zero_iff.mp this
    have hr_pos : 0 < r (lorentzianCMCHypersurface p).2 := by
      change 0 < Real.sinh (lorentzianRadiusOfTime (lorentzianTime (Real.exp p.2)))
      rw [lorentzianRadiusOfTime_apply]
      exact Real.sinh_pos_iff.mpr (Real.exp_pos p.2)
    have hgrad_ne : lorentzGradient f (lorentzianCMCHypersurface p) ≠ 0 :=
      lorentzGradient_sphereLevelFunction_ne_zero (differentiableAt_const (0 : ℝ))
        ((hk_cd.differentiableOn (by simp)).differentiableAt (hJ.mem_nhds hpJ))
        ((hr_cd.differentiableOn (by simp)).differentiableAt (hJ.mem_nhds hpJ))
        hsph hr_pos
    exact lorentzGradient_timelike_of_spacelike isSpacelikeHypersurface_lorentzianCMCHypersurface
      hf_diff (hlevel p) hgrad_ne
  have hN : ∀ p : ℝ × ℝ, IsUnitTimelikeNormalAt I_M lorentzianCMCHypersurface p (-Z) := by
    intro p
    have hpJ : (lorentzianCMCHypersurface p).2 ∈ J := ⟨Real.exp p.2, Real.exp_pos p.2, rfl⟩
    have hG_md : MDifferentiableAt I_P I_P.tangent
        (fun y ↦ (⟨y, lorentzGradient f y⟩ : TangentBundle I_P (UpperHalfSpace ℝ × ℝ)))
        (lorentzianCMCHypersurface p) :=
      mdifferentiableAt_pseudoGradient lorentzProductMetric
        (hf2.contMDiffAt ((isOpen_univ.prod hJ).mem_nhds ⟨mem_univ _, hpJ⟩))
    have hGG_md : MDifferentiableAt I_P 𝓘(ℝ)
        (fun y ↦ -lorentzProductMetric y (lorentzGradient f y) (lorentzGradient f y))
        (lorentzianCMCHypersurface p) :=
      (lorentzProductMetric.mdifferentiableAt_apply hG_md hG_md).neg
    have hpos : 0 < -lorentzProductMetric (lorentzianCMCHypersurface p)
        (lorentzGradient f (lorentzianCMCHypersurface p))
        (lorentzGradient f (lorentzianCMCHypersurface p)) := neg_pos.mpr (htl p)
    have hsq_pos : 0 < Real.sqrt (-lorentzProductMetric (lorentzianCMCHypersurface p)
        (lorentzGradient f (lorentzianCMCHypersurface p))
        (lorentzGradient f (lorentzianCMCHypersurface p))) := Real.sqrt_pos.mpr hpos
    have hsc_md : MDifferentiableAt I_P 𝓘(ℝ)
        (fun y ↦ (Real.sqrt (-lorentzProductMetric y (lorentzGradient f y)
          (lorentzGradient f y)))⁻¹) (lorentzianCMCHypersurface p) := by
      have hd : DifferentiableAt ℝ (fun u : ℝ ↦ (Real.sqrt u)⁻¹)
          (-lorentzProductMetric (lorentzianCMCHypersurface p)
            (lorentzGradient f (lorentzianCMCHypersurface p))
            (lorentzGradient f (lorentzianCMCHypersurface p))) :=
        ((Real.hasDerivAt_sqrt hpos.ne').inv hsq_pos.ne').differentiableAt
      change MDifferentiableAt I_P 𝓘(ℝ)
        ((fun u : ℝ ↦ (Real.sqrt u)⁻¹) ∘
          (fun y ↦ -lorentzProductMetric y (lorentzGradient f y) (lorentzGradient f y)))
        (lorentzianCMCHypersurface p)
      exact hd.mdifferentiableAt.comp (lorentzianCMCHypersurface p) hGG_md
    have hZ_md : MDifferentiableAt I_P I_P.tangent
        (fun y ↦ (⟨y, Z y⟩ : TangentBundle I_P (UpperHalfSpace ℝ × ℝ)))
        (lorentzianCMCHypersurface p) :=
      hsc_md.smul_section hG_md
    have hnegZ_md : MDifferentiableAt I_P I_P.tangent
        (fun y ↦ (⟨y, (-Z) y⟩ : TangentBundle I_P (UpperHalfSpace ℝ × ℝ)))
        (lorentzianCMCHypersurface p) := by
      have hsm : -Z = (-1 : ℝ) • Z := by ext y; simp
      rw [hsm]
      exact (mdifferentiableAt_const (c := (-1 : ℝ))).smul_section hZ_md
    refine ⟨hnegZ_md, ?_, ?_⟩
    · change lorentzProductMetric (lorentzianCMCHypersurface p)
        (-((Real.sqrt (-lorentzProductMetric (lorentzianCMCHypersurface p)
          (lorentzGradient f (lorentzianCMCHypersurface p))
          (lorentzGradient f (lorentzianCMCHypersurface p))))⁻¹ •
          lorentzGradient f (lorentzianCMCHypersurface p)))
        (-((Real.sqrt (-lorentzProductMetric (lorentzianCMCHypersurface p)
          (lorentzGradient f (lorentzianCMCHypersurface p))
          (lorentzGradient f (lorentzianCMCHypersurface p))))⁻¹ •
          lorentzGradient f (lorentzianCMCHypersurface p))) = -1
      rw [map_neg, map_neg, neg_apply, neg_neg, map_smul, map_smul, smul_apply, smul_eq_mul,
        smul_eq_mul]
      have hsq := Real.sq_sqrt hpos.le
      field_simp [hsq_pos.ne']
      linarith [hsq]
    · intro v
      have hf_diff : MDifferentiableAt I_P 𝓘(ℝ) f (lorentzianCMCHypersurface p) :=
        (hf2.contMDiffAt ((isOpen_univ.prod hJ).mem_nhds ⟨mem_univ _, hpJ⟩)).mdifferentiableAt
          (by norm_num)
      have hφ_diff : MDifferentiableAt I_M I_P lorentzianCMCHypersurface p :=
        contMDiff_lorentzianCMCHypersurface.mdifferentiableAt (by simp)
      have hdfφ : mfderiv I_M 𝓘(ℝ, ℝ) (f ∘ lorentzianCMCHypersurface) p = 0 :=
        ((hasMFDerivAt_const (0 : ℝ) p).congr_of_eventuallyEq (hlevel p)).mfderiv
      have hGv : lorentzProductMetric (lorentzianCMCHypersurface p)
          (lorentzGradient f (lorentzianCMCHypersurface p))
          (mfderiv I_M I_P lorentzianCMCHypersurface p v) = 0 := by
        rw [apply_pseudoGradient]
        change mfderiv I_P 𝓘(ℝ, ℝ) f (lorentzianCMCHypersurface p)
          (mfderiv I_M I_P lorentzianCMCHypersurface p v) = 0
        rw [← mfderiv_comp_apply p hf_diff hφ_diff v, hdfφ]
        rfl
      change lorentzProductMetric (lorentzianCMCHypersurface p)
        (-((Real.sqrt (-lorentzProductMetric (lorentzianCMCHypersurface p)
          (lorentzGradient f (lorentzianCMCHypersurface p))
          (lorentzGradient f (lorentzianCMCHypersurface p))))⁻¹ •
          lorentzGradient f (lorentzianCMCHypersurface p)))
        (mfderiv I_M I_P lorentzianCMCHypersurface p v) = 0
      rw [map_neg, neg_apply, map_smul, smul_apply, smul_eq_mul, hGv, mul_zero, neg_zero]
  have hfin_M : Module.finrank ℝ (ℝ × ℝ) = 2 := by
    rw [Module.finrank_prod, Module.finrank_self]
  have hfin_H : Module.finrank ℝ (WithLp 2 (ℝ × ℝ)) = 2 := by
    rw [(WithLp.linearEquiv 2 ℝ (ℝ × ℝ)).finrank_eq, Module.finrank_prod, Module.finrank_self]
  have hH_eq : ∀ p : ℝ × ℝ,
      lorentzianMeanCurvature isSpacelikeHypersurface_lorentzianCMCHypersurface p (-Z) =
        -3 / 8 := by
    intro p
    set R : ℝ := Real.exp p.2
    have hR : 0 < R := Real.exp_pos p.2
    have hsh : 0 < Real.sinh R := Real.sinh_pos_iff.mpr hR
    have hp_snd : (lorentzianCMCHypersurface p).2 = lorentzianTime R := rfl
    have hpJ : lorentzianTime R ∈ J := ⟨R, hR, rfl⟩
    have hmc := mul_lorentzianMeanCurvature_eq_neg_divVec
      isSpacelikeHypersurface_lorentzianCMCHypersurface (by rw [hfin_M]; norm_num)
      (isOpen_univ.prod hJ) ⟨mem_univ _, hp_snd ▸ hpJ⟩ hf2 (hlevel p) (htl p)
    have hsph : (lorentzianCMCHypersurface p).1 ∈
        euclideanUpperSphere (0 : ℝ) (k (lorentzianTime R)) (r (lorentzianTime R)) := by
      have := (hlevel p).self_of_nhds
      change f (lorentzianCMCHypersurface p) = 0 at this
      exact sphereLevelFunction_eq_zero_iff.mp this
    obtain ⟨hdk, hdr, hdk2, hdr2⟩ := lorentzian_cmc_second_derivs R
    set D : ℝ := 3 * Real.cosh R + 5
    have hD_pos : 0 < D := by have := Real.one_le_cosh R; dsimp only [D]; linarith
    have hxn_pos : 0 < height (lorentzianCMCHypersurface p).1 := height_pos _
    have hk_val : k (lorentzianTime R) = Real.cosh R := by
      dsimp only [k]; rw [lorentzianRadiusOfTime_apply]
    have hr_val : r (lorentzianTime R) = Real.sinh R := by
      dsimp only [r]; rw [lorentzianRadiusOfTime_apply]
    set S_L := 4 * Real.sinh R ^ 2 * height (lorentzianCMCHypersurface p).1 / D
    have hS_pos : 0 < S_L := by positivity
    obtain ⟨hS2_alg, hpoly_alg⟩ :=
      lorentzian_cmc_poly_eval R (height (lorentzianCMCHypersurface p).1)
    have hS2_eq : -(height (lorentzianCMCHypersurface p).1 ^ 2 * r (lorentzianTime R) ^ 2) +
        ((height (lorentzianCMCHypersurface p).1 - k (lorentzianTime R)) *
          deriv k (lorentzianTime R) +
          r (lorentzianTime R) * deriv r (lorentzianTime R)) ^ 2 = S_L ^ 2 := by
      rw [hk_val, hr_val, hdk, hdr]; exact hS2_alg
    have htl_poly : 0 < -(height (lorentzianCMCHypersurface p).1 ^ 2 * r (lorentzianTime R) ^ 2) +
        ((height (lorentzianCMCHypersurface p).1 - k (lorentzianTime R)) *
          deriv k (lorentzianTime R) +
          r (lorentzianTime R) * deriv r (lorentzianTime R)) ^ 2 := by
      rw [hS2_eq]; positivity
    have hdiv := lorentzian_normalized_divergence_sphereLevelFunction_zero_center (E := ℝ)
      hJ (hk_cd.of_le (by simp)) (hr_cd.of_le (by simp)) hpJ hsph htl_poly
    dsimp only at hdiv
    have hsqrt_eq : Real.sqrt (-(height (lorentzianCMCHypersurface p).1 ^ 2 *
          r (lorentzianTime R) ^ 2) +
        (deriv k (lorentzianTime R) * height (lorentzianCMCHypersurface p).1 +
          r (lorentzianTime R) * deriv r (lorentzianTime R) -
          k (lorentzianTime R) * deriv k (lorentzianTime R)) ^ 2) = S_L := by
      have hre : -(height (lorentzianCMCHypersurface p).1 ^ 2 * r (lorentzianTime R) ^ 2) +
          (deriv k (lorentzianTime R) * height (lorentzianCMCHypersurface p).1 +
            r (lorentzianTime R) * deriv r (lorentzianTime R) -
            k (lorentzianTime R) * deriv k (lorentzianTime R)) ^ 2 = S_L ^ 2 := by
        rw [← hS2_eq]; ring
      rw [hre, Real.sqrt_sq hS_pos.le]
    rw [hsqrt_eq, hfin_H] at hdiv
    have hrhs : (2 * r (lorentzianTime R) * deriv r (lorentzianTime R) *
            deriv k (lorentzianTime R) +
          ((2 : ℝ) - 2) * k (lorentzianTime R) * deriv k (lorentzianTime R) ^ 2 -
          ((2 : ℝ) - 1) * k (lorentzianTime R) * r (lorentzianTime R) ^ 2 -
          r (lorentzianTime R) ^ 2 * deriv (deriv k) (lorentzianTime R)) *
          height (lorentzianCMCHypersurface p).1 ^ 3 +
        ((deriv k (lorentzianTime R) ^ 2 + deriv r (lorentzianTime R) ^ 2 -
            r (lorentzianTime R) * deriv (deriv r) (lorentzianTime R) +
            k (lorentzianTime R) * deriv (deriv k) (lorentzianTime R)) *
            r (lorentzianTime R) ^ 2 +
          2 * ((2 : ℝ) - 3) * k (lorentzianTime R) * deriv k (lorentzianTime R) *
            r (lorentzianTime R) * deriv r (lorentzianTime R) -
          2 * ((2 : ℝ) - 2) * deriv k (lorentzianTime R) ^ 2 * k (lorentzianTime R) ^ 2) *
          height (lorentzianCMCHypersurface p).1 ^ 2 +
        k (lorentzianTime R) * ((2 : ℝ) - 2) *
          (r (lorentzianTime R) * deriv r (lorentzianTime R) -
            k (lorentzianTime R) * deriv k (lorentzianTime R)) ^ 2 *
          height (lorentzianCMCHypersurface p).1 =
        S_L ^ 3 * (3 / 4 : ℝ) := by
      rw [hk_val, hr_val, hdk, hdr, hdk2, hdr2]; exact hpoly_alg
    push_cast at hdiv
    rw [hrhs] at hdiv
    have hdiv_val : Manifold.divVec lorentzProductMetric.leviCivitaConnection Z
        (lorentzianCMCHypersurface p) = 3 / 4 := by
      have hne : S_L ^ 3 ≠ 0 := (pow_pos hS_pos 3).ne'
      have hpair : ((lorentzianCMCHypersurface p).1, lorentzianTime R) =
          lorentzianCMCHypersurface p := rfl
      rw [hpair] at hdiv
      exact mul_left_cancel₀ hne hdiv
    rw [hfin_M] at hmc
    have hmc' : (2 : ℝ) * lorentzianMeanCurvature
        isSpacelikeHypersurface_lorentzianCMCHypersurface p (-Z) =
        -Manifold.divVec lorentzProductMetric.leviCivitaConnection Z
          (lorentzianCMCHypersurface p) := hmc
    rw [hdiv_val] at hmc'
    linarith
  have hrot : IsRotationallySymmetric lorentzianCMCHypersurface :=
    lorentzian_sphere_foliated_isRotationallySymmetric
      isSpacelikeHypersurface_lorentzianCMCHypersurface
      isHorizontallySphereFoliated_lorentzianCMCHypersurface hN hH_eq
      (Or.inl ⟨by norm_num, by rw [hfin_M]⟩)
  exact ⟨-Z, hN, hH_eq, hrot⟩

/-- **Genuine-carrier counterexample to printed equation `(3.2)`** (Section 3, lines 321–326 of
`arXiv:1002.3897v1`).
On the explicit spacelike rotational CMC hypersurface `lorentzianCMCHypersurface` in `ℍ² ×₁ ℝ`
(which satisfies every standing and local assumption of Section 3: spacelike, horizontally
sphere-foliated, zero horizontal center `c = 0`, constant mean curvature `H = -3 / 8 ≠ 0`, `n = 2`),
at `p₀ = (0, 0)` (height `t₀ = lorentzianTime 1`, point `x₀ = (sinh 1, cosh 1)`), the smooth
slice parameters `(k, r)` on an open interval `J ∋ t₀` satisfy every assumption of Section 3,
while the printed squared right-hand side of equation `(3.2)` strictly disagrees with
`n² H² S_L⁶`. -/
theorem printedLorentzianEq32_false_on_lorentzianCMCHypersurface :
    ∃ (J : Set ℝ) (k r : ℝ → ℝ),
      let t₀ : ℝ := lorentzianTime 1
      let x₀ : UpperHalfSpace ℝ := (lorentzianCMCHypersurface (0, 0)).1
      let xn : ℝ := height x₀
      let H : ℝ := -3 / 8
      let S_L2 : ℝ := -(xn ^ 2 * r t₀ ^ 2) +
        (deriv k t₀ * xn + r t₀ * deriv r t₀ - k t₀ * deriv k t₀) ^ 2
      IsOpen J ∧ t₀ ∈ J ∧
      ContDiffOn ℝ ∞ k J ∧ ContDiffOn ℝ ∞ r J ∧
      (∀ τ ∈ J, 0 < r τ ∧ r τ < k τ ∧
        horizontalSlice lorentzianCMCHypersurface τ = euclideanUpperSphere (0 : ℝ) (k τ) (r τ)) ∧
      0 < S_L2 ∧
      (2 : ℝ) ^ 2 * H ^ 2 * S_L2 ^ 3 ≠
        (printedLorentzianEq32Poly 2 (k t₀) (r t₀) (deriv k t₀) (deriv r t₀)
          (deriv (deriv k) t₀) (deriv (deriv r) t₀) xn) ^ 2 := by
  let J : Set ℝ := lorentzianTime '' Set.Ioi (0 : ℝ)
  let k : ℝ → ℝ := fun τ ↦ Real.cosh (lorentzianRadiusOfTime τ)
  let r : ℝ → ℝ := fun τ ↦ Real.sinh (lorentzianRadiusOfTime τ)
  refine ⟨J, k, r, ?_⟩
  intro t₀ x₀ xn H S_L2
  have hJ : IsOpen J := isOpen_image_lorentzianTime_Ioi
  have ht₀ : t₀ ∈ J := ⟨1, zero_lt_one, rfl⟩
  have hk_cd : ContDiffOn ℝ ∞ k J := by
    rintro τ ⟨R, _, rfl⟩
    exact (Real.contDiff_cosh.contDiffAt.comp (lorentzianTime R)
      (contDiffAt_lorentzianRadiusOfTime R).1).contDiffWithinAt
  have hr_cd : ContDiffOn ℝ ∞ r J := by
    rintro τ ⟨R, _, rfl⟩
    exact (Real.contDiff_sinh.contDiffAt.comp (lorentzianTime R)
      (contDiffAt_lorentzianRadiusOfTime R).1).contDiffWithinAt
  have hslice_all : ∀ τ ∈ J, 0 < r τ ∧ r τ < k τ ∧
      horizontalSlice lorentzianCMCHypersurface τ = euclideanUpperSphere (0 : ℝ) (k τ) (r τ) := by
    rintro τ ⟨R, hR, rfl⟩
    have hr_val : r (lorentzianTime R) = Real.sinh R := by
      dsimp only [r]; rw [lorentzianRadiusOfTime_apply]
    have hk_val : k (lorentzianTime R) = Real.cosh R := by
      dsimp only [k]; rw [lorentzianRadiusOfTime_apply]
    refine ⟨?_, ?_, ?_⟩
    · rw [hr_val]; exact Real.sinh_pos_iff.mpr hR
    · rw [hr_val, hk_val]
      have hdiff := Real.cosh_sub_sinh R
      have hexp := Real.exp_pos (-R)
      linarith
    · rw [hr_val, hk_val, show R = Real.exp (Real.log R) from (Real.exp_log hR).symm]
      exact horizontalSlice_lorentzianCMCHypersurface (Real.log R)
  obtain ⟨hdk, hdr, hdk2, hdr2⟩ := lorentzian_cmc_second_derivs 1
  set D : ℝ := 3 * Real.cosh 1 + 5
  set N : ℝ := 5 * Real.cosh 1 + 3
  have hD_pos : 0 < D := by have := Real.one_le_cosh 1; dsimp only [D]; linarith
  have hN_pos : 0 < N := by have := Real.one_le_cosh 1; dsimp only [N]; linarith
  have hsh : 0 < Real.sinh 1 := Real.sinh_pos_iff.mpr zero_lt_one
  have hch : 1 ≤ Real.cosh 1 := Real.one_le_cosh 1
  have hxn_eq : xn = Real.cosh 1 := by
    simp [xn, x₀, lorentzianCMCHypersurface]
  have hxn_pos : 0 < xn := by rw [hxn_eq]; linarith
  have hk_val : k t₀ = Real.cosh 1 := by dsimp only [k, t₀]; rw [lorentzianRadiusOfTime_apply]
  have hr_val : r t₀ = Real.sinh 1 := by dsimp only [r, t₀]; rw [lorentzianRadiusOfTime_apply]
  set S_L : ℝ := 4 * Real.sinh 1 ^ 2 * xn / D
  have hS_pos : 0 < S_L := by positivity
  obtain ⟨hS2_alg, hpoly_alg⟩ := lorentzian_cmc_poly_eval 1 xn
  have hS_sq : S_L2 = S_L ^ 2 := by
    have hre : S_L2 = -(xn ^ 2 * r t₀ ^ 2) +
        ((xn - k t₀) * deriv k t₀ + r t₀ * deriv r t₀) ^ 2 := by
      dsimp only [S_L2]; ring
    rw [hre, hk_val, hr_val]
    dsimp only [t₀]
    rw [hdk, hdr]
    exact hS2_alg
  have hS2_pos : 0 < S_L2 := by rw [hS_sq]; positivity
  have htrue : (2 * r t₀ * deriv r t₀ * deriv k t₀ +
        ((2 : ℝ) - 2) * k t₀ * deriv k t₀ ^ 2 -
        ((2 : ℝ) - 1) * k t₀ * r t₀ ^ 2 -
        r t₀ ^ 2 * deriv (deriv k) t₀) * xn ^ 3 +
      ((deriv k t₀ ^ 2 + deriv r t₀ ^ 2 - r t₀ * deriv (deriv r) t₀ +
          k t₀ * deriv (deriv k) t₀) * r t₀ ^ 2 +
        2 * ((2 : ℝ) - 3) * k t₀ * deriv k t₀ * r t₀ * deriv r t₀ -
        2 * ((2 : ℝ) - 2) * deriv k t₀ ^ 2 * k t₀ ^ 2) * xn ^ 2 +
      k t₀ * ((2 : ℝ) - 2) * (r t₀ * deriv r t₀ - k t₀ * deriv k t₀) ^ 2 * xn =
      (3 / 4 : ℝ) * S_L ^ 3 := by
    rw [hk_val, hr_val]
    dsimp only [t₀]
    rw [hdk, hdr, hdk2, hdr2]
    linarith [hpoly_alg]
  have hdiff_poly :
      printedLorentzianEq32Poly 2 (k t₀) (r t₀) (deriv k t₀) (deriv r t₀)
          (deriv (deriv k) t₀) (deriv (deriv r) t₀) xn =
        (3 / 4 : ℝ) * S_L ^ 3 + 2 * r t₀ ^ 2 * deriv (deriv k) t₀ * xn ^ 3 := by
    rw [printedLorentzianEq32Poly_def]
    push_cast
    linarith [htrue]
  have hk2_pos : 0 < deriv (deriv k) t₀ := by
    dsimp only [t₀]
    rw [hdk2]
    have h1 : 0 < Real.sinh 1 * (16 * Real.sinh 1 * N / D ^ 3) := by positivity
    have h2 : 0 < Real.cosh 1 * (N / D) ^ 2 := by positivity
    linarith
  have hextra_pos : 0 < 2 * r t₀ ^ 2 * deriv (deriv k) t₀ * xn ^ 3 := by
    rw [hr_val]; positivity
  have hA_pos : 0 < (3 / 4 : ℝ) * S_L ^ 3 := by positivity
  refine ⟨hJ, ht₀, hk_cd, hr_cd, hslice_all, hS2_pos, ?_⟩
  rw [hS_sq, hdiff_poly]
  have hlhs : (2 : ℝ) ^ 2 * H ^ 2 * (S_L ^ 2) ^ 3 = ((3 / 4 : ℝ) * S_L ^ 3) ^ 2 := by
    dsimp only [H]; ring
  rw [hlhs]
  nlinarith

end

end Papers.arxiv_1002_3897
