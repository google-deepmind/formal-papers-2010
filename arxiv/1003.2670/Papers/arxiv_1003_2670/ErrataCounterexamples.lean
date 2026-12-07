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

public import Papers.arxiv_1003_2670.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import PaperLib.Geometry.DifferentialGeometry.BakryEmery
import PaperLib.Geometry.DifferentialGeometry.RicciSoliton
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean
import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChainRule
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Laplacian
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace

/-!
# Counterexamples and Intended-Domain Witness for `arXiv:1003.2670v1`

Explicit counterexamples on `EuclideanSpace ℝ (Fin 2)` demonstrating three statement
discrepancies in Jia-Yong Wu's preprint `arXiv:1003.2670v1`, together with a non-degenerate
intended-domain joint witness satisfying all repaired hypotheses simultaneously:

1. `erratum_1_main_counterexample`: disproves the un-repaired statement of Theorem 1.2
   (and Theorem C, Eq. (1.7)) when `b / a > 0`, where `α - log u ≥ δ > 0` fails to imply
   `α - b / a - log u ≥ δ > 0`.
2. `erratum_2_coro_counterexample`: disproves the un-repaired statement of Corollary 1.4
   when `a < 0` and `b < 0`, where `u ≤ 1` fails to imply `u ≤ exp (-b / a)`.
3. `erratum_3_yinyong_pos_exp_counterexample`: disproves Eq. (1.3) as written in the
   preprint with `u = exp f` on the Euclidean Gaussian shrinking soliton (`c = 1`), contrasting
   with the valid `u = exp (-f)` identity in `Defs.lean`.
4. `joint_domain_witness_nontrivial`: exhibits a non-degenerate (`dim = 2`, `m = 3 > 2`,
   `φ(x) = x 1`, `K = 1`, `a = 1`, `b = -10`, `α = 1`, `δ = 1`) witness satisfying
   `BakryEmeryRicciLowerBound`, `IsNonlinearDiffusionSol`, `IsLogDiffusionSol`, both
   `1 ≤ α - b / a - log u` and `u ≤ 1` on `Q_{2, 1/2}`, and `∇u ≠ 0`, `∇φ ≠ 0`.
-/

public noncomputable section

open Bundle Manifold Metric Set
open TauCeti TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology

namespace Papers.arxiv_1003_2670

/-! ### 1. Euclidean calculus helpers on `EuclideanSpace ℝ (Fin 2)` -/

section EuclideanHelpers

private lemma finrank_euclideanSpace_two :
    Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by
  simp

private lemma coord_contDiff (i : Fin 2) :
    ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i) := by
  let p : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj i
  exact p.contDiff

private lemma affine_coord_contDiff (i : Fin 2) (c d : ℝ) :
    ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦ c + d * x i) :=
  contDiff_const.add (contDiff_const.mul (coord_contDiff i))

private lemma hasFDerivAt_affine_coord (i : Fin 2) (c d : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ c + d * y i)
      (d • (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) x := by
  let p : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj i
  have hproj : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y i) p x := p.hasFDerivAt
  simpa using (hproj.const_mul d).const_add c

private lemma mvfderiv_affine_coord (i : Fin 2) (c d : ℝ)
    (x : EuclideanSpace ℝ (Fin 2))
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x) :
    mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ c + d * y i) x v =
      d * (NormedSpace.fromTangentSpace x v) i := by
  rw [mvfderiv_eq_fderiv, (hasFDerivAt_affine_coord i c d x).fderiv]
  simp [smul_eq_mul]

private lemma mgradient_affine_coord (i : Fin 2) (c d : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ c + d * y i) x =
      (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x).symm
        (EuclideanSpace.single i d) := by
  symm
  rw [eq_mgradient_iff]
  intro v
  rw [inner_tangentSpace_vectorSpace]
  simp only [NormedSpace.fromTangentSpace, ContinuousLinearEquiv.apply_symm_apply]
  rw [EuclideanSpace.inner_single_left, mvfderiv_affine_coord]
  rfl

private lemma norm_tangentSpace_cast_symm (x v : EuclideanSpace ℝ (Fin 2)) :
    ‖(tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x).symm v‖ = ‖v‖ := by
  rw [norm_tangentSpace_vectorSpace]
  simp [NormedSpace.fromTangentSpace]

private lemma hessian_affine_coord (i : Fin 2) (c d : ℝ)
    (x : EuclideanSpace ℝ (Fin 2))
    (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x) :
    hessian 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ c + d * y i) x u v = 0 := by
  rw [hessian_def]
  have hm : mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ c + d * y i) =
      fun _ : EuclideanSpace ℝ (Fin 2) ↦ EuclideanSpace.single i d :=
    funext (mgradient_affine_coord i c d)
  rw [hm, leviCivitaConnection_const_model_space]
  simp

private lemma laplaceBeltrami_affine_coord (i : Fin 2) (c d : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    laplaceBeltrami 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ c + d * y i) x = 0 := by
  let b := stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x)
  rw [laplaceBeltrami_eq_sum_hessian 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) _ x b]
  simp [hessian_affine_coord]

private lemma contDiff_exp_mul (k : ℝ) :
    ContDiff ℝ ∞ (fun t : ℝ ↦ Real.exp (k * t)) :=
  Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)

private lemma hasDerivAt_exp_mul (k t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (k * s)) (k * Real.exp (k * t)) t := by
  simpa [mul_comm] using ((hasDerivAt_id' t).const_mul k).exp

private lemma bakryEmeryRicciLowerBound_zero_two :
    BakryEmeryRicciLowerBound 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (0 : EuclideanSpace ℝ (Fin 2) → ℝ) 2 0 where
  finrank_le := by rw [finrank_euclideanSpace_two]; norm_num
  mgradient_eq_zero_of_eq _ x :=
    congrFun (mgradient_const (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) 0) x
  K_nonneg := le_rfl
  ricci_ge x v := by
    have hconst : (0 : EuclideanSpace ℝ (Fin 2) → ℝ) = fun _ ↦ (0 : ℝ) := rfl
    rw [hconst, bakryEmeryRicciDim_const, ricciTensor_leviCivitaConnection_model_space]
    simp

private lemma bakryEmeryRicciLowerBound_coord_one :
    BakryEmeryRicciLowerBound 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) 3 1 where
  finrank_le := by rw [finrank_euclideanSpace_two]; norm_num
  mgradient_eq_zero_of_eq h := by
    exfalso
    rw [finrank_euclideanSpace_two] at h
    norm_num at h
  K_nonneg := by norm_num
  ricci_ge x v := by
    have hphi : (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) = fun y ↦ 0 + 1 * y 1 := by
      ext y; ring
    rw [bakryEmeryRicciDim_apply, bakryEmeryRicci_apply,
      ricciTensor_leviCivitaConnection_model_space, LinearMap.zero_apply, LinearMap.zero_apply,
      zero_add, hphi, hessian_affine_coord, mvfderiv_affine_coord, one_mul]
    have hnorm : |(NormedSpace.fromTangentSpace x v) 1| ≤ ‖v‖ := by
      rw [norm_tangentSpace_vectorSpace]
      exact PiLp.norm_apply_le (NormedSpace.fromTangentSpace x v) 1
    have hsq : ((NormedSpace.fromTangentSpace x v) 1) ^ 2 ≤ ‖v‖ ^ 2 := by
      rw [← sq_abs ((NormedSpace.fromTangentSpace x v) 1)]
      exact sq_le_sq' (by linarith [abs_nonneg ((NormedSpace.fromTangentSpace x v) 1)]) hnorm
    have h32 : (3 - (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ))⁻¹ = 1 := by
      rw [finrank_euclideanSpace_two]
      norm_num
    rw [h32, one_mul, ← sq]
    linarith

private lemma isNonlinearDiffusionSol_exp_affine
    {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {a b : ℝ} {x₀ : EuclideanSpace ℝ (Fin 2)} {t₀ R T : ℝ}
    {q p q' p' : ℝ → ℝ} (hq : ContDiff ℝ ∞ q) (hp : ContDiff ℝ ∞ p)
    (hqd : ∀ t, HasDerivAt q (q' t) t) (hpd : ∀ t, HasDerivAt p (p' t) t)
    (horth : ∀ x t,
      inner ℝ (mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) φ x)
        ((tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x).symm
          (EuclideanSpace.single 0 (p t))) = 0)
    (hpde : ∀ x : EuclideanSpace ℝ (Fin 2), ∀ t : ℝ,
      q' t + p' t * x 0 = p t ^ 2 - a * (q t + p t * x 0) - b) :
    IsNonlinearDiffusionSol 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) φ a b x₀ t₀ R T
      (fun x t ↦ Real.exp (q t + p t * x 0)) where
  pos _ _ := Real.exp_pos _
  smooth _ _ := by
    have ht : ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ)) 𝓘(ℝ) ∞
        (fun z : EuclideanSpace ℝ (Fin 2) × ℝ ↦ z.2) := contMDiff_snd
    have hx0 : ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ)) 𝓘(ℝ) ∞
        (fun z : EuclideanSpace ℝ (Fin 2) × ℝ ↦ z.1 0) :=
      (coord_contDiff 0).contMDiff.comp contMDiff_fst
    have hg : ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ)) 𝓘(ℝ) ∞
        (fun z : EuclideanSpace ℝ (Fin 2) × ℝ ↦ q z.2 + p z.2 * z.1 0) :=
      (hq.contMDiff.comp ht).add ((hp.contMDiff.comp ht).mul hx0)
    exact (Real.contDiff_exp.contMDiff.comp hg).contMDiffAt
  eq pt _ := by
    let x := pt.1
    let t := pt.2
    let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ q t + p t * y 0
    have hgt : HasDerivAt (fun s ↦ q s + p s * x 0) (q' t + p' t * x 0) t :=
      (hqd t).add ((hpd t).mul_const (x 0))
    have hut : HasDerivAt (fun s ↦ Real.exp (q s + p s * x 0))
        (Real.exp (g x) * (q' t + p' t * x 0)) t := by
      dsimp only [g]
      exact hgt.exp
    have hg_sm : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ) 2 g :=
      (affine_coord_contDiff 0 (q t) (p t)).contMDiff.of_le (by simp)
    have hcomp : weightedLaplacian 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) φ (Real.exp ∘ g) x =
        Real.exp (g x) * weightedLaplacian 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) φ g x +
          Real.exp (g x) * ‖mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) g x‖ ^ 2 := by
      rw [weightedLaplacian_comp φ (Real.contDiff_exp (n := 2)) hg_sm x]
      have h1 : deriv Real.exp (g x) = Real.exp (g x) := by simp
      have h2 : deriv (deriv Real.exp) (g x) = Real.exp (g x) := by simp
      rw [h1, h2]
    have hLg : weightedLaplacian 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) φ g x = 0 := by
      rw [weightedLaplacian_def, laplaceBeltrami_affine_coord, mgradient_affine_coord, horth x t,
        sub_zero]
    have hng : ‖mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) g x‖ ^ 2 = p t ^ 2 := by
      rw [mgradient_affine_coord, norm_tangentSpace_cast_symm,
        PiLp.norm_single, Real.norm_eq_abs, sq_abs]
    have hLw : weightedLaplacian 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) φ
        (fun y ↦ Real.exp (q t + p t * y 0)) x = Real.exp (g x) * p t ^ 2 := by
      change weightedLaplacian 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) φ (Real.exp ∘ g) x = _
      rw [hcomp, hLg, hng, mul_zero, zero_add]
    rw [hut.deriv, hLw, Real.log_exp]
    have hpde' := hpde x t
    calc Real.exp (g x) * (q' t + p' t * x 0)
        = Real.exp (g x) * (p t ^ 2 - a * (q t + p t * x 0) - b) := by rw [hpde']
      _ = Real.exp (g x) * p t ^ 2 - a * Real.exp (g x) * g x - b * Real.exp (g x) := by
          dsimp [g]; ring

private lemma norm_mgradient_exp_affine_div (q p : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 2))
    (t : ℝ) :
    ‖mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (fun y ↦ Real.exp (q t + p t * y 0)) x‖ / Real.exp (q t + p t * x 0) = |p t| := by
  let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ q t + p t * y 0
  have hg_diff : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ) g x :=
    (affine_coord_contDiff 0 (q t) (p t)).contMDiff.mdifferentiableAt (by simp)
  have hm := mgradient_comp_hasDerivAt (Real.hasDerivAt_exp (g x)) hg_diff
  change mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (Real.exp ∘ g) x = _ at hm
  rw [show (fun y ↦ Real.exp (q t + p t * y 0)) = Real.exp ∘ g from rfl, hm, norm_smul,
    Real.norm_of_nonneg (Real.exp_pos (g x)).le, mgradient_affine_coord,
    norm_tangentSpace_cast_symm, PiLp.norm_single, Real.norm_eq_abs]
  have hexp : Real.exp (g x) ≠ 0 := (Real.exp_pos _).ne'
  dsimp [g]
  field_simp [hexp]

end EuclideanHelpers

/-! ### 2. Note 1: Theorem 1.2 and Theorem C counterexample (`b / a > 0`) -/

section Erratum1

/-- Counterexample solution for Erratum 1 on `EuclideanSpace ℝ (Fin 2)`:
`u(x, t) = exp (4 e^{-t} - 4 e^{-2t} - 100 + 2 e^{-t} x₀)`. -/
def erratum1U (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ :=
  Real.exp (4 * Real.exp (-t) - 4 * Real.exp (-2 * t) - 100 + 2 * Real.exp (-t) * x 0)

/-- Unapplied definitional equation for `erratum1U`. -/
theorem erratum1U_def :
    erratum1U = fun (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) ↦
      Real.exp (4 * Real.exp (-t) - 4 * Real.exp (-2 * t) - 100 + 2 * Real.exp (-t) * x 0) := by
  ext x t
  rw [erratum1U]

/-- Pointwise evaluation equation for `erratum1U`. -/
@[simp]
theorem erratum1U_apply (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    erratum1U x t =
      Real.exp (4 * Real.exp (-t) - 4 * Real.exp (-2 * t) - 100 + 2 * Real.exp (-t) * x 0) := by
  rw [erratum1U]

private lemma exp_half_lt_two : Real.exp (1 / 2 : ℝ) < 2 := by
  have hsq : Real.exp (1 / 2 : ℝ) ^ 2 < 2 ^ 2 := by
    rw [← Real.exp_nat_mul]
    norm_num
    linarith [Real.exp_one_lt_d9]
  nlinarith [Real.exp_pos (1 / 2 : ℝ)]

/-- **Note 1 counterexample (Theorem 1.2, Eq. (1.8), and Theorem C, Eq. (1.7))**:
With `M = ℝ²`, `φ = 0`, `m = 2`, `K = 0`, `a = 1`, `b = 100`, `α = 0`, `δ = 1`, `R = 4`,
`T = 1 / 2`, `x₀ = 0`, `t₀ = 0`, `erratum1U` satisfies `BakryEmeryRicciLowerBound`,
`IsNonlinearDiffusionSol`, and `α - log u ≥ δ` on `Q_{4, 1/2}`, yet at `(0, 0) ∈ Q_{2, 1/4}`
the RHS factor `α - b / a - log u` vanishes while `‖∇u‖ / u = 2 > 0`, refuting Eq. (1.8)
and Eq. (1.7) for all constants `cTilde cDelta cADM : ℝ`. -/
theorem erratum_1_main_counterexample :
    BakryEmeryRicciLowerBound 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (0 : EuclideanSpace ℝ (Fin 2) → ℝ) 2 0 ∧
    IsNonlinearDiffusionSol 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (0 : EuclideanSpace ℝ (Fin 2) → ℝ) 1 100 0 0 4 (1 / 2) erratum1U ∧
    (∀ p ∈ parabolicCylinder (0 : EuclideanSpace ℝ (Fin 2)) 0 4 (1 / 2),
      1 ≤ 0 - Real.log (erratum1U p.1 p.2)) ∧
    (∀ cTilde cDelta cADM : ℝ,
      ¬ ((0 : EuclideanSpace ℝ (Fin 2)) ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (4 / 2) ∧
        (0 : ℝ) ∈ Set.Icc (0 - (1 / 2) / 2) 0 →
        ‖mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (fun y ↦ erratum1U y 0) 0‖ /
            erratum1U 0 0 ≤
          (cTilde / 4 * wuBeta 0 1 + cADM / 4 + cDelta / Real.sqrt (1 / 2) +
            cDelta * Real.sqrt (|1| + 0) +
            cDelta * Real.sqrt |1| * Real.sqrt (wuBeta 0 1)) *
          (0 - 100 / 1 - Real.log (erratum1U 0 0)))) := by
  let q : ℝ → ℝ := fun t ↦ 4 * Real.exp (-1 * t) - 4 * Real.exp (-2 * t) - 100
  let p : ℝ → ℝ := fun t ↦ 2 * Real.exp (-1 * t)
  let q' : ℝ → ℝ := fun t ↦ -4 * Real.exp (-1 * t) + 8 * Real.exp (-2 * t)
  let p' : ℝ → ℝ := fun t ↦ -2 * Real.exp (-1 * t)
  have hq : ContDiff ℝ ∞ q :=
    ((contDiff_const.mul (contDiff_exp_mul (-1))).sub
      (contDiff_const.mul (contDiff_exp_mul (-2)))).sub contDiff_const
  have hp : ContDiff ℝ ∞ p := contDiff_const.mul (contDiff_exp_mul (-1))
  have hqd : ∀ t, HasDerivAt q (q' t) t := fun t ↦ by
    convert (((hasDerivAt_exp_mul (-1) t).const_mul 4).sub
      ((hasDerivAt_exp_mul (-2) t).const_mul 4)).sub_const 100 using 1
    dsimp [q']; ring
  have hpd : ∀ t, HasDerivAt p (p' t) t := fun t ↦ by
    convert (hasDerivAt_exp_mul (-1) t).const_mul 2 using 1
    dsimp [p']; ring
  have hsol : IsNonlinearDiffusionSol 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (0 : EuclideanSpace ℝ (Fin 2) → ℝ) 1 100 0 0 4 (1 / 2) erratum1U := by
    have hu_eq : erratum1U = fun x t ↦ Real.exp (q t + p t * x 0) := by
      ext x t; dsimp [q, p]; rw [erratum1U_apply]; simp
    rw [hu_eq]
    refine isNonlinearDiffusionSol_exp_affine hq hp hqd hpd (fun _ _ ↦ by simp) (fun x t ↦ ?_)
    have hexp2 : Real.exp (-2 * t) = Real.exp (-1 * t) ^ 2 := by
      rw [← Real.exp_nat_mul]; ring_nf
    dsimp [q, p, q', p']
    rw [hexp2]
    ring
  have hbd : ∀ pt ∈ parabolicCylinder (0 : EuclideanSpace ℝ (Fin 2)) 0 4 (1 / 2),
      1 ≤ 0 - Real.log (erratum1U pt.1 pt.2) := by
    intro ⟨x, t⟩ hpt
    rw [mem_parabolicCylinder, dist_zero_right] at hpt
    rcases hpt with ⟨hx, ht1, ht2⟩
    have hx0 : x 0 ≤ 4 := (le_trans (le_abs_self _) (PiLp.norm_apply_le x 0)).trans hx.le
    have hle1 : (1 : ℝ) ≤ Real.exp (-t) := Real.one_le_exp (by linarith)
    have hle2 : Real.exp (-t) ≤ 2 :=
      (Real.exp_le_exp.mpr (by linarith)).trans exp_half_lt_two.le
    have h1 : 4 * Real.exp (-t) - 4 * Real.exp (-2 * t) ≤ 0 := by
      have hsq : Real.exp (-2 * t) = Real.exp (-t) * Real.exp (-t) := by
        rw [← Real.exp_add]; ring_nf
      nlinarith
    have h2 : 2 * Real.exp (-t) * x 0 ≤ 16 := by nlinarith [Real.exp_pos (-t)]
    rw [erratum1U_apply, Real.log_exp]
    linarith
  refine ⟨bakryEmeryRicciLowerBound_zero_two, hsol, hbd, ?_⟩
  intro cTilde cDelta cADM h
  have h00 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (4 / 2) ∧
      (0 : ℝ) ∈ Set.Icc (0 - (1 / 2) / 2) 0 :=
    ⟨Metric.mem_ball_self (by norm_num), ⟨by norm_num, le_rfl⟩⟩
  have hineq := h h00
  have hu00 : erratum1U 0 0 = Real.exp (-100) := by
    rw [erratum1U_apply]; norm_num
  have hgrad00 :
      ‖mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (fun y ↦ erratum1U y 0) 0‖ /
        erratum1U 0 0 = 2 := by
    have hfn : (fun y : EuclideanSpace ℝ (Fin 2) ↦ erratum1U y 0) =
        fun y ↦ Real.exp (q 0 + p 0 * y 0) := by
      ext y; dsimp [q, p]; rw [erratum1U_apply]; simp
    have hu00' : Real.exp (q 0 + p 0 * (0 : EuclideanSpace ℝ (Fin 2)) 0) = erratum1U 0 0 := by
      dsimp [q, p]; rw [erratum1U_apply]; norm_num
    rw [hfn, ← hu00', norm_mgradient_exp_affine_div q p 0 0]
    simp [p]
  rw [hgrad00, hu00, Real.log_exp] at hineq
  norm_num at hineq

end Erratum1

/-! ### 3. Note 2: Corollary 1.4 counterexample (`a < 0`, `b < 0`) -/

section Erratum2

/-- Counterexample solution for Erratum 2 on `EuclideanSpace ℝ (Fin 2)`:
`u(x, t) = exp (-3 e^t + 4 e^{2t} - 10 + 2 e^t x₀)`. -/
def erratum2U (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ :=
  Real.exp (-3 * Real.exp t + 4 * Real.exp (2 * t) - 10 + 2 * Real.exp t * x 0)

/-- Unapplied definitional equation for `erratum2U`. -/
theorem erratum2U_def :
    erratum2U = fun (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) ↦
      Real.exp (-3 * Real.exp t + 4 * Real.exp (2 * t) - 10 + 2 * Real.exp t * x 0) := by
  ext x t
  rw [erratum2U]

/-- Pointwise evaluation equation for `erratum2U`. -/
@[simp]
theorem erratum2U_apply (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    erratum2U x t =
      Real.exp (-3 * Real.exp t + 4 * Real.exp (2 * t) - 10 + 2 * Real.exp t * x 0) := by
  rw [erratum2U]

/-- **Note 2 counterexample (Corollary 1.4, Eq. (1.9))**:
With `M = ℝ²`, `φ = 0`, `m = 2`, `K = 0`, `a = -1`, `b = -10`, `R = 2`, `T = 1 / 2`, `x₀ = 0`,
`t₀ = 0`, `erratum2U` satisfies `BakryEmeryRicciLowerBound`, `IsNonlinearDiffusionSol`, and
`u ≤ 1` on `Q_{2, 1/2}`, yet at `(0, 0) ∈ Q_{1, 1/4}` the RHS factor `1 - b / a + log (1 / u)`
vanishes while `‖∇u‖ / u = 2 > 0`, refuting Eq. (1.9) for all constants `c cm : ℝ`. -/
theorem erratum_2_coro_counterexample :
    BakryEmeryRicciLowerBound 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (0 : EuclideanSpace ℝ (Fin 2) → ℝ) 2 0 ∧
    IsNonlinearDiffusionSol 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (0 : EuclideanSpace ℝ (Fin 2) → ℝ) (-1) (-10) 0 0 2 (1 / 2) erratum2U ∧
    (∀ p ∈ parabolicCylinder (0 : EuclideanSpace ℝ (Fin 2)) 0 2 (1 / 2),
      erratum2U p.1 p.2 ≤ 1) ∧
    (∀ c cm : ℝ,
      ¬ ((0 : EuclideanSpace ℝ (Fin 2)) ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (2 / 2) ∧
        (0 : ℝ) ∈ Set.Icc (0 - (1 / 2) / 2) 0 →
        ‖mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (fun y ↦ erratum2U y 0) 0‖ /
            erratum2U 0 0 ≤
          (cm / 2 + c / Real.sqrt (1 / 2) + c * Real.sqrt (0 + |-1|)) *
          (1 - (-10) / (-1) + Real.log (1 / erratum2U 0 0)))) := by
  let q : ℝ → ℝ := fun t ↦ -3 * Real.exp (1 * t) + 4 * Real.exp (2 * t) - 10
  let p : ℝ → ℝ := fun t ↦ 2 * Real.exp (1 * t)
  let q' : ℝ → ℝ := fun t ↦ -3 * Real.exp (1 * t) + 8 * Real.exp (2 * t)
  let p' : ℝ → ℝ := fun t ↦ 2 * Real.exp (1 * t)
  have hq : ContDiff ℝ ∞ q :=
    ((contDiff_const.mul (contDiff_exp_mul 1)).add
      (contDiff_const.mul (contDiff_exp_mul 2))).sub contDiff_const
  have hp : ContDiff ℝ ∞ p := contDiff_const.mul (contDiff_exp_mul 1)
  have hqd : ∀ t, HasDerivAt q (q' t) t := fun t ↦ by
    convert (((hasDerivAt_exp_mul 1 t).const_mul (-3 : ℝ)).add
      ((hasDerivAt_exp_mul 2 t).const_mul 4)).sub_const 10 using 1
    dsimp [q']; ring
  have hpd : ∀ t, HasDerivAt p (p' t) t := fun t ↦ by
    convert (hasDerivAt_exp_mul 1 t).const_mul 2 using 1
    dsimp [p']; ring
  have hsol : IsNonlinearDiffusionSol 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (0 : EuclideanSpace ℝ (Fin 2) → ℝ) (-1) (-10) 0 0 2 (1 / 2) erratum2U := by
    have hu_eq : erratum2U = fun x t ↦ Real.exp (q t + p t * x 0) := by
      ext x t; dsimp [q, p]; rw [erratum2U_apply]; simp
    rw [hu_eq]
    refine isNonlinearDiffusionSol_exp_affine hq hp hqd hpd (fun _ _ ↦ by simp) (fun x t ↦ ?_)
    have hexp2 : Real.exp (2 * t) = Real.exp (1 * t) ^ 2 := by
      rw [← Real.exp_nat_mul]; ring_nf
    dsimp [q, p, q', p']
    rw [hexp2]
    ring
  have hbd : ∀ pt ∈ parabolicCylinder (0 : EuclideanSpace ℝ (Fin 2)) 0 2 (1 / 2),
      erratum2U pt.1 pt.2 ≤ 1 := by
    intro ⟨x, t⟩ hpt
    rw [mem_parabolicCylinder, dist_zero_right] at hpt
    rcases hpt with ⟨hx, _, ht2⟩
    have hx0 : x 0 ≤ 2 := (le_trans (le_abs_self _) (PiLp.norm_apply_le x 0)).trans hx.le
    have het1 : Real.exp t ≤ 1 := Real.exp_le_one_iff.mpr ht2
    have he2t1 : Real.exp (2 * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hneg : -3 * Real.exp t ≤ 0 := by linarith [Real.exp_pos t]
    have hxterm : 2 * Real.exp t * x 0 ≤ 4 := by nlinarith [Real.exp_pos t]
    rw [erratum2U_apply, Real.exp_le_one_iff]
    linarith
  refine ⟨bakryEmeryRicciLowerBound_zero_two, hsol, hbd, ?_⟩
  intro c cm h
  have h00 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (2 / 2) ∧
      (0 : ℝ) ∈ Set.Icc (0 - (1 / 2) / 2) 0 :=
    ⟨Metric.mem_ball_self (by norm_num), ⟨by norm_num, le_rfl⟩⟩
  have hineq := h h00
  have hu00 : erratum2U 0 0 = Real.exp (-9) := by
    rw [erratum2U_apply]; norm_num
  have hgrad00 :
      ‖mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (fun y ↦ erratum2U y 0) 0‖ /
        erratum2U 0 0 = 2 := by
    have hfn : (fun y : EuclideanSpace ℝ (Fin 2) ↦ erratum2U y 0) =
        fun y ↦ Real.exp (q 0 + p 0 * y 0) := by
      ext y; dsimp [q, p]; rw [erratum2U_apply]; simp
    have hu00' : Real.exp (q 0 + p 0 * (0 : EuclideanSpace ℝ (Fin 2)) 0) = erratum2U 0 0 := by
      dsimp [q, p]; rw [erratum2U_apply]; norm_num
    rw [hfn, ← hu00', norm_mgradient_exp_affine_div q p 0 0]
    simp [p]
  rw [hgrad00, hu00, Real.log_div one_ne_zero (Real.exp_pos _).ne', Real.log_one,
    Real.log_exp] at hineq
  norm_num at hineq

end Erratum2

/-! ### 4. Note 3: Eq. (1.3) fails for `u = exp f` -/

section Erratum3

/-- Gaussian shrinking soliton potential `f(x) = (1 / 2) * ‖x‖²` on
`EuclideanSpace ℝ (Fin 2)`. -/
def erratum3F (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * ‖x‖ ^ 2

/-- Unapplied definitional equation for `erratum3F`. -/
theorem erratum3F_def :
    erratum3F = fun (x : EuclideanSpace ℝ (Fin 2)) ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2 := by
  ext x
  rw [erratum3F]

/-- Pointwise evaluation equation for `erratum3F`. -/
@[simp]
theorem erratum3F_apply (x : EuclideanSpace ℝ (Fin 2)) :
    erratum3F x = (1 / 2 : ℝ) * ‖x‖ ^ 2 := by
  rw [erratum3F]

/-- Positive-exponent soliton function `u(x) = exp (f(x))` tested against Eq. (1.3). -/
def erratum3U (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.exp (erratum3F x)

/-- Unapplied definitional equation for `erratum3U`. -/
theorem erratum3U_def :
    erratum3U = fun (x : EuclideanSpace ℝ (Fin 2)) ↦ Real.exp (erratum3F x) := by
  ext x
  rw [erratum3U]

/-- Pointwise evaluation equation for `erratum3U`. -/
@[simp]
theorem erratum3U_apply (x : EuclideanSpace ℝ (Fin 2)) :
    erratum3U x = Real.exp (erratum3F x) := by
  rw [erratum3U]

/-- **Note 3 counterexample (Eq. (1.3), label: `yinyong`, `main.tex:97-102`)**:
On `EuclideanSpace ℝ (Fin 2)`, the Gaussian potential `erratum3F(x) = (1/2)‖x‖²` is a shrinking
gradient Ricci soliton with `c = 1`, yet `u(x) = exp (erratum3F x)` fails Eq. (1.3)
for every constant `A₀ : ℝ` (evaluating at `0` vs `EuclideanSpace.single 0 1` yields `2 = 4`). -/
theorem erratum_3_yinyong_pos_exp_counterexample :
    IsShrinkingSoliton 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) erratum3F 1 ∧
    ¬ ∃ A₀ : ℝ, ∀ x : EuclideanSpace ℝ (Fin 2),
      laplaceBeltrami 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) erratum3U x +
        2 * 1 * erratum3U x * Real.log (erratum3U x) =
        (A₀ - (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) * 1) * erratum3U x := by
  have hsol : IsShrinkingSoliton 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) erratum3F 1 := by
    rw [isShrinkingSoliton_def, erratum3F_def]
    exact ⟨isGradientRicciSoliton_gaussian_euclideanSpace 2 1, one_pos⟩
  refine ⟨hsol, ?_⟩
  rintro ⟨A₀, hA⟩
  have hf_sm : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ) 2 erratum3F := by
    rw [erratum3F_def]
    exact (contDiff_const.mul (contDiff_norm_sq ℝ (n := 2))).contMDiff
  have hcalc (x : EuclideanSpace ℝ (Fin 2)) :
      laplaceBeltrami 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) erratum3U x +
        2 * 1 * erratum3U x * Real.log (erratum3U x) =
        (2 + 2 * ‖x‖ ^ 2) * erratum3U x := by
    have hcomp := laplaceBeltrami_comp (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
      isOpen_univ (Real.contDiff_exp (n := 2)).contDiffOn hf_sm
      (fun _ ↦ Set.mem_univ _) x
    have hd1 : deriv Real.exp (erratum3F x) = Real.exp (erratum3F x) := by simp
    have hd2 : deriv (deriv Real.exp) (erratum3F x) = Real.exp (erratum3F x) := by simp
    have hsmul : erratum3F = (1 / 2 : ℝ) • fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2 := by
      ext y; rw [erratum3F_apply]; rfl
    have hlap : laplaceBeltrami 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) erratum3F x = 2 := by
      rw [hsmul, laplaceBeltrami_smul 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (1 / 2)
          (contDiff_norm_sq ℝ (n := 2)).contMDiff x,
        laplaceBeltrami_norm_sq, finrank_euclideanSpace_two]
      norm_num
    have hgrad : ‖mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) erratum3F x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [hsmul, mgradient_smul, Pi.smul_apply, mgradient_norm_sq_model_space,
        norm_tangentSpace_vectorSpace]
      change ‖(1 / 2 : ℝ) • ((2 : ℕ) • x)‖ ^ 2 = ‖x‖ ^ 2
      rw [← Nat.cast_smul_eq_nsmul ℝ 2 x, smul_smul]
      norm_num
    have hu_comp : erratum3U = Real.exp ∘ erratum3F := by
      ext y; rw [erratum3U_apply]; rfl
    rw [hu_comp, hcomp, hd1, hd2, hlap, hgrad]
    simp only [Function.comp_apply, Real.log_exp, erratum3F_apply]
    ring
  have h0 := hA 0
  rw [hcalc 0, norm_zero, finrank_euclideanSpace_two] at h0
  have h0' : (2 : ℝ) = A₀ - 2 := by
    have hpos : erratum3U 0 ≠ 0 := by rw [erratum3U_apply]; exact (Real.exp_pos _).ne'
    have h0'' := mul_right_cancel₀ hpos h0
    norm_num at h0''
    linarith
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he := hA e₀
  rw [hcalc e₀, finrank_euclideanSpace_two] at he
  have hne : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  rw [hne] at he
  have he' : (4 : ℝ) = A₀ - 2 := by
    have hpos : erratum3U e₀ ≠ 0 := by rw [erratum3U_apply]; exact (Real.exp_pos _).ne'
    have he'' := mul_right_cancel₀ hpos he
    norm_num at he''
    linarith
  linarith

end Erratum3

/-! ### 5. Non-degenerate intended-domain joint witness (`dim = 2`, `m = 3`, `φ(x) = x₁`) -/

section JointWitness

/-- Nontrivial Bakry–Émery potential `φ(x) = x 1` on `EuclideanSpace ℝ (Fin 2)`. -/
def jointWitnessPhi (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  x 1

/-- Unapplied definitional equation for `jointWitnessPhi`. -/
theorem jointWitnessPhi_def :
    jointWitnessPhi = fun (x : EuclideanSpace ℝ (Fin 2)) ↦ x 1 := by
  ext x
  rw [jointWitnessPhi]

/-- Pointwise evaluation equation for `jointWitnessPhi`. -/
@[simp]
theorem jointWitnessPhi_apply (x : EuclideanSpace ℝ (Fin 2)) :
    jointWitnessPhi x = x 1 := by
  rw [jointWitnessPhi]

/-- Nontrivial solution `u(x, t) = exp (10 - 20 e^{-t} - 4 e^{-2t} + 2 e^{-t} x₀)` for the
joint domain witness with `a = 1`, `b = -10`, `α = 1`, `δ = 1`, `K = 1`, `m = 3`. -/
def jointWitnessU (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ :=
  Real.exp (10 - 20 * Real.exp (-t) - 4 * Real.exp (-2 * t) + 2 * Real.exp (-t) * x 0)

/-- Unapplied definitional equation for `jointWitnessU`. -/
theorem jointWitnessU_def :
    jointWitnessU = fun (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) ↦
      Real.exp (10 - 20 * Real.exp (-t) - 4 * Real.exp (-2 * t) + 2 * Real.exp (-t) * x 0) := by
  ext x t
  rw [jointWitnessU]

/-- Pointwise evaluation equation for `jointWitnessU`. -/
@[simp]
theorem jointWitnessU_apply (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    jointWitnessU x t =
      Real.exp (10 - 20 * Real.exp (-t) - 4 * Real.exp (-2 * t) + 2 * Real.exp (-t) * x 0) := by
  rw [jointWitnessU]

/-- **Non-degenerate intended-domain joint witness**:
On `EuclideanSpace ℝ (Fin 2)` (`dim = 2`) with Bakry–Émery dimension `m = 3 > 2`, non-constant
`C^∞` potential `φ(x) = x₁` (`∇φ ≠ 0`), curvature lower bound `K = 1`, and parameters `a = 1`,
`b = -10`, `α = 1`, `δ = 1`, `R = 2`, `T = 1 / 2`, `x₀ = 0`, `t₀ = 0`, the witness `jointWitnessU`
has `∇u ≠ 0` and satisfies `BakryEmeryRicciLowerBound`, `IsNonlinearDiffusionSol`,
`IsLogDiffusionSol` (for the shifted logarithm `f = log u + b / a`), and both
`1 ≤ α - b / a - log u` and `u ≤ 1` simultaneously throughout `Q_{2, 1/2}`. -/
theorem joint_domain_witness_nontrivial :
    (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) < 3 ∧
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ) ∞ jointWitnessPhi ∧
    mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) jointWitnessPhi 0 ≠ 0 ∧
    BakryEmeryRicciLowerBound 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) jointWitnessPhi 3 1 ∧
    IsNonlinearDiffusionSol 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      jointWitnessPhi 1 (-10) 0 0 2 (1 / 2) jointWitnessU ∧
    IsLogDiffusionSol 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) jointWitnessPhi 1 0 0 2 (1 / 2)
      (fun x t ↦ Real.log (jointWitnessU x t) + (-10) / 1) ∧
    (∀ p ∈ parabolicCylinder (0 : EuclideanSpace ℝ (Fin 2)) 0 2 (1 / 2),
      1 ≤ 1 - (-10) / 1 - Real.log (jointWitnessU p.1 p.2) ∧ jointWitnessU p.1 p.2 ≤ 1) ∧
    mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (fun y ↦ jointWitnessU y 0) 0 ≠ 0 := by
  let q : ℝ → ℝ := fun t ↦ 10 - 20 * Real.exp (-1 * t) - 4 * Real.exp (-2 * t)
  let p : ℝ → ℝ := fun t ↦ 2 * Real.exp (-1 * t)
  let q' : ℝ → ℝ := fun t ↦ 20 * Real.exp (-1 * t) + 8 * Real.exp (-2 * t)
  let p' : ℝ → ℝ := fun t ↦ -2 * Real.exp (-1 * t)
  have hphi_eq : jointWitnessPhi = fun x : EuclideanSpace ℝ (Fin 2) ↦ 0 + 1 * x 1 := by
    ext x; simp
  have hphi_sm : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ) ∞ jointWitnessPhi := by
    rw [jointWitnessPhi_def]
    exact (coord_contDiff 1).contMDiff
  have hphi_be :
      BakryEmeryRicciLowerBound 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) jointWitnessPhi 3 1 := by
    rw [jointWitnessPhi_def]
    exact bakryEmeryRicciLowerBound_coord_one
  have hphi_grad : mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) jointWitnessPhi 0 ≠ 0 := by
    rw [hphi_eq, mgradient_affine_coord]
    intro h0
    have h1 := congrArg (fun v ↦ (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 0 v) 1) h0
    simp at h1
  have hq : ContDiff ℝ ∞ q :=
    (contDiff_const.sub (contDiff_const.mul (contDiff_exp_mul (-1)))).sub
      (contDiff_const.mul (contDiff_exp_mul (-2)))
  have hp : ContDiff ℝ ∞ p := contDiff_const.mul (contDiff_exp_mul (-1))
  have hqd : ∀ t, HasDerivAt q (q' t) t := fun t ↦ by
    convert ((hasDerivAt_const t (10 : ℝ)).sub ((hasDerivAt_exp_mul (-1) t).const_mul 20)).sub
      ((hasDerivAt_exp_mul (-2) t).const_mul 4) using 1
    dsimp [q']; ring
  have hpd : ∀ t, HasDerivAt p (p' t) t := fun t ↦ by
    convert (hasDerivAt_exp_mul (-1) t).const_mul 2 using 1
    dsimp [p']; ring
  have horth : ∀ (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ),
      inner ℝ (mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) jointWitnessPhi x)
        ((tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x).symm
          (EuclideanSpace.single 0 (p t))) = 0 := by
    intro x t
    rw [hphi_eq, mgradient_affine_coord, inner_tangentSpace_vectorSpace]
    simp only [NormedSpace.fromTangentSpace, ContinuousLinearEquiv.apply_symm_apply]
    rw [EuclideanSpace.inner_single_left]
    simp
  have hsol : IsNonlinearDiffusionSol 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      jointWitnessPhi 1 (-10) 0 0 2 (1 / 2) jointWitnessU := by
    have hu_eq : jointWitnessU = fun x t ↦ Real.exp (q t + p t * x 0) := by
      ext x t; dsimp [q, p]; rw [jointWitnessU_apply]; simp
    rw [hu_eq]
    refine isNonlinearDiffusionSol_exp_affine hq hp hqd hpd horth (fun x t ↦ ?_)
    have hexp2 : Real.exp (-2 * t) = Real.exp (-1 * t) ^ 2 := by
      rw [← Real.exp_nat_mul]; ring_nf
    dsimp [q, p, q', p']
    rw [hexp2]
    ring
  have hlog_sol : IsLogDiffusionSol 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) jointWitnessPhi 1 0 0 2 (1 / 2)
      (fun x t ↦ Real.log (jointWitnessU x t) + (-10) / 1) := by
    let qs : ℝ → ℝ := fun t ↦ -20 * Real.exp (-1 * t) - 4 * Real.exp (-2 * t)
    have hlog_eq : (fun x t ↦ Real.log (jointWitnessU x t) + (-10) / 1) =
        fun x t ↦ qs t + p t * x 0 := by
      ext x t
      rw [jointWitnessU_apply, Real.log_exp]
      dsimp [qs, p]
      simp [neg_mul]
      ring
    rw [hlog_eq]
    refine ⟨fun pt _ ↦ ?_, fun pt _ ↦ ?_⟩
    · have ht : ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ)) 𝓘(ℝ) ∞
          (fun z : EuclideanSpace ℝ (Fin 2) × ℝ ↦ z.2) := contMDiff_snd
      have hx0 : ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ)) 𝓘(ℝ) ∞
          (fun z : EuclideanSpace ℝ (Fin 2) × ℝ ↦ z.1 0) :=
        (coord_contDiff 0).contMDiff.comp contMDiff_fst
      have hqs : ContDiff ℝ ∞ qs :=
        (contDiff_const.mul (contDiff_exp_mul (-1))).sub
          (contDiff_const.mul (contDiff_exp_mul (-2)))
      exact ((hqs.contMDiff.comp ht).add ((hp.contMDiff.comp ht).mul hx0)).contMDiffAt
    · let x := pt.1
      let t := pt.2
      have hqt : HasDerivAt qs (q' t) t := by
        have hqs_eq : qs = fun s ↦ q s - 10 := by ext s; dsimp [qs, q]; ring
        rw [hqs_eq]
        exact (hqd t).sub_const 10
      have hft : HasDerivAt (fun s ↦ qs s + p s * x 0) (q' t + p' t * x 0) t :=
        hqt.add ((hpd t).mul_const (x 0))
      have hLw : weightedLaplacian 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) jointWitnessPhi
          (fun y ↦ qs t + p t * y 0) x = 0 := by
        rw [weightedLaplacian_def, laplaceBeltrami_affine_coord, mgradient_affine_coord,
          horth x t, sub_zero]
      have hng : ‖mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (fun y ↦ qs t + p t * y 0) x‖ ^ 2 =
          p t ^ 2 := by
        rw [mgradient_affine_coord, norm_tangentSpace_cast_symm,
          PiLp.norm_single, Real.norm_eq_abs, sq_abs]
      have hexp2 : Real.exp (-2 * t) = Real.exp (-1 * t) ^ 2 := by
        rw [← Real.exp_nat_mul]; ring_nf
      rw [hLw, hft.deriv, hng]
      dsimp [qs, p, q', p', x, t]
      rw [hexp2]
      ring
  have hbd : ∀ pt ∈ parabolicCylinder (0 : EuclideanSpace ℝ (Fin 2)) 0 2 (1 / 2),
      1 ≤ 1 - (-10) / 1 - Real.log (jointWitnessU pt.1 pt.2) ∧ jointWitnessU pt.1 pt.2 ≤ 1 := by
    intro ⟨x, t⟩ hpt
    rw [mem_parabolicCylinder, dist_zero_right] at hpt
    rcases hpt with ⟨hx, _, ht2⟩
    have hx0 : x 0 ≤ 2 := (le_trans (le_abs_self _) (PiLp.norm_apply_le x 0)).trans hx.le
    have hle1 : (1 : ℝ) ≤ Real.exp (-t) := Real.one_le_exp (by linarith)
    have hxterm : 2 * Real.exp (-t) * x 0 ≤ 4 * Real.exp (-t) := by nlinarith [Real.exp_pos (-t)]
    have hneg2 : 0 ≤ 4 * Real.exp (-2 * t) := by positivity
    have hlog_le : 10 - 20 * Real.exp (-t) - 4 * Real.exp (-2 * t) + 2 * Real.exp (-t) * x 0 ≤
        -6 := by
      linarith
    rw [jointWitnessU_apply, Real.log_exp, Real.exp_le_one_iff]
    exact ⟨by linarith, by linarith⟩
  have hu_grad :
      mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (fun y ↦ jointWitnessU y 0) 0 ≠ 0 := by
    intro h0
    have hfn : (fun y : EuclideanSpace ℝ (Fin 2) ↦ jointWitnessU y 0) =
        fun y ↦ Real.exp (q 0 + p 0 * y 0) := by
      ext y; dsimp [q, p]; rw [jointWitnessU_apply]; simp
    have hu00 : Real.exp (q 0 + p 0 * (0 : EuclideanSpace ℝ (Fin 2)) 0) = jointWitnessU 0 0 := by
      dsimp [q, p]; rw [jointWitnessU_apply]; norm_num
    have hn : ‖mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (fun y ↦ jointWitnessU y 0) 0‖ /
        jointWitnessU 0 0 = 2 := by
      rw [hfn, ← hu00, norm_mgradient_exp_affine_div q p 0 0]
      simp [p]
    rw [h0, norm_zero, zero_div] at hn
    norm_num at hn
  refine ⟨?_, hphi_sm, hphi_grad, hphi_be, hsol, hlog_sol, hbd, hu_grad⟩
  rw [finrank_euclideanSpace_two]
  norm_num

end JointWitness

end Papers.arxiv_1003_2670

end
