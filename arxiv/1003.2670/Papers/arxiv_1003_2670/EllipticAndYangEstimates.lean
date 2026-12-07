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

import PaperLib.Geometry.Riemannian.BarrierLaplacian
import PaperLib.Geometry.Riemannian.DomainPoisson
import PaperLib.Geometry.Riemannian.HessianStructuralInequality
import PaperLib.Geometry.Riemannian.PLaplaceBochner
import PaperLib.Geometry.Riemannian.WeightedDistanceBarrier
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Calculus.DerivativeTest
import TauCeti.Analysis.Calculus.ParametricFDeriv
import TauCeti.Geometry.Manifold.MFDeriv.Parametric.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.HopfRinow
import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChainRule
import TauCeti.Geometry.Manifold.Riemannian.MaximumPrinciple
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame

/-!
# Elliptic Gradient Estimates of Ma and Yang, and Corollary 1.2 (Remark 1.3(i))

Formalization of Section 1 background estimates cited in Jia-Yong Wu (`arXiv:1003.2670v1`), proved
under standard Lean axioms:

* `Papers.arxiv_1003_2670.maConst₁`, `maConst₂`, and `theorem_A_ma2006`:
  Ma's (2006) localized elliptic gradient estimate Eq. (1.5) (Eq. (1.4)) for positive
  smooth solutions of `Δ u - a u log u = 0` (`a > 0`) on manifolds of dimension `n ≥ 3`.
* `Papers.arxiv_1003_2670.yangEps`, `yangNu`, and `theorem_B_yang2008`:
  Yang's (2008) local Hamilton-type parabolic gradient estimate Eq. (1.6) for positive smooth
  solutions of `u_t = Δ u - a u log u - b u` on `M × (0, ∞)` with `a ≠ 0`, `α > 1`, `0 < δ < 1`.
* `Papers.arxiv_1003_2670.remark_i_yang_cor1_2`:
  Yang's global upper bound `u(x) ≤ exp (n / 2)` for positive smooth solutions of
  `Δ u - a u log u = 0` (`a < 0`) under nonnegative Ricci curvature (Remark 1.3(i), Corollary 1.2).
-/

public noncomputable section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold Metric Module Set
open Geometry.Riemannian Riemannian.Tensor TauCeti TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology

namespace Papers.arxiv_1003_2670

/-! ### 1. Cutoff positivity, pointwise calculus, and Calabi barrier helpers -/

section Helpers

private lemma deriv_eq_zero_on_Iic {f : ℝ → ℝ} {R c : ℝ}
    (hf : Differentiable ℝ f) (hconst : ∀ r ≤ R, f r = c) {r : ℝ} (hr : r ≤ R) :
    deriv f r = 0 :=
  UniqueDiffWithinAt.eq_deriv (Set.Iic r) (uniqueDiffWithinAt_Iic r)
    (hf r).hasDerivAt.hasDerivWithinAt
    ((hasDerivWithinAt_const r _ c).congr (fun s hs ↦ hconst s (hs.trans hr)) (hconst r hr))

private lemma radialCutoff_const_bounds : 1 ≤ radialDerivConst ∧ 1 < radialSecondDerivConst := by
  have hsm : ContDiff ℝ ∞ (radialCutoff 1) := radialCutoff_contDiff 1
  have hdiff : Differentiable ℝ (radialCutoff 1) := hsm.differentiable (by simp)
  have hdiff' : Differentiable ℝ (deriv (radialCutoff 1)) :=
    ((hsm.of_le (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)).deriv').differentiable (by simp)
  obtain ⟨c, hc_mem, hc⟩ := exists_hasDerivAt_eq_slope (radialCutoff 1) (deriv (radialCutoff 1))
    (by norm_num : (1 / 2 : ℝ) < 3 / 4) hdiff.continuous.continuousOn
    fun x _ ↦ (hdiff x).hasDerivAt
  rw [radialCutoff_eq_zero one_pos (by norm_num), radialCutoff_eq_one one_pos (by norm_num),
    show (0 - 1 : ℝ) / (3 / 4 - 1 / 2) = -4 by norm_num] at hc
  have hbd1 := radialCutoff_deriv_bound one_pos c
  rw [hc, div_one, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at hbd1
  have hpow1_nn : 0 ≤ radialCutoff 1 c ^ (3 / 4 : ℝ) :=
    Real.rpow_nonneg (radialCutoff_nonneg _ _) _
  have hpos1 : 0 < 4 * radialDerivConst := by
    by_contra hle; push Not at hle; linarith [mul_nonpos_of_nonpos_of_nonneg hle hpow1_nn]
  have hc1 : 1 ≤ radialDerivConst := by
    linarith [hbd1.trans (mul_le_of_le_one_right hpos1.le
      (Real.rpow_le_one (radialCutoff_nonneg _ _) (radialCutoff_le_one _ _) (by norm_num)))]
  have hd0 : deriv (radialCutoff 1) (1 / 2) = 0 :=
    deriv_eq_zero_on_Iic hdiff (fun r hr ↦ radialCutoff_eq_one one_pos (by linarith)) le_rfl
  obtain ⟨c₂, -, hc₂⟩ := exists_hasDerivAt_eq_slope (deriv (radialCutoff 1))
    (deriv (deriv (radialCutoff 1))) hc_mem.1 hdiff'.continuous.continuousOn
    fun x _ ↦ (hdiff' x).hasDerivAt
  rw [hc, hd0] at hc₂
  have hc_sub_pos : 0 < c - 1 / 2 := sub_pos.mpr hc_mem.1
  have h16_lt : 16 < |deriv (deriv (radialCutoff 1)) c₂| := by
    rw [hc₂, show (-4 - 0 : ℝ) / (c - 1 / 2) = -(4 / (c - 1 / 2)) by ring, abs_neg,
      abs_of_pos (div_pos (by norm_num) hc_sub_pos), lt_div_iff₀ hc_sub_pos]
    linarith [hc_mem.2]
  have hbd2 := radialCutoff_second_deriv_bound one_pos c₂
  rw [one_pow, div_one] at hbd2
  have hpow2_nn : 0 ≤ radialCutoff 1 c₂ ^ (1 / 2 : ℝ) :=
    Real.rpow_nonneg (radialCutoff_nonneg _ _) _
  have hpos2 : 0 < 16 * radialSecondDerivConst := by
    by_contra hle; push Not at hle; linarith [mul_nonpos_of_nonpos_of_nonneg hle hpow2_nn]
  exact ⟨hc1, by linarith [h16_lt.trans_le (hbd2.trans (mul_le_of_le_one_right hpos2.le
    (Real.rpow_le_one (radialCutoff_nonneg _ _) (radialCutoff_le_one _ _) (by norm_num))))]⟩

private lemma one_le_radialDerivConst : 1 ≤ radialDerivConst := radialCutoff_const_bounds.1

private lemma one_lt_radialSecondDerivConst : 1 < radialSecondDerivConst :=
  radialCutoff_const_bounds.2

private lemma sqrt_finrank_sub_one_mul_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hn : 1 ≤ Module.finrank ℝ E) {K : ℝ} :
    Real.sqrt (((Module.finrank ℝ E : ℝ) - 1) * K) ≤
      ((Module.finrank ℝ E : ℝ) - 1) * Real.sqrt K := by
  set n : ℝ := (Module.finrank ℝ E : ℝ)
  rcases eq_or_lt_of_le hn with hn1 | hn2
  · simp [n, ← hn1]
  · have hn_ge2 : (2 : ℝ) ≤ n := by dsimp [n]; exact_mod_cast hn2
    have hsq : Real.sqrt (n - 1) ≤ n - 1 := by rw [Real.sqrt_le_left (by linarith)]; nlinarith
    rw [Real.sqrt_mul (by linarith)]
    exact mul_le_mul_of_nonneg_right hsq (Real.sqrt_nonneg K)

private lemma abs_two_mul_inner_le {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {c A B : ℝ} (hc : 0 ≤ c) (hA : 0 < A) (hAB : A * B = c ^ 2) (v w : V) :
    |2 * c * inner ℝ v w| ≤ A * ‖w‖ ^ 2 + B * ‖v‖ ^ 2 := by
  have hB : 0 ≤ B := nonneg_of_mul_nonneg_right (hAB.symm ▸ sq_nonneg c) hA
  have h1 : |2 * c * inner ℝ v w| ≤ 2 * c * (‖v‖ * ‖w‖) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm v w) (by positivity)
  have hrt : 2 * (Real.sqrt A * ‖w‖) * (Real.sqrt B * ‖v‖) = 2 * c * (‖v‖ * ‖w‖) := by
    rw [show 2 * (Real.sqrt A * ‖w‖) * (Real.sqrt B * ‖v‖) =
      (2 * (Real.sqrt A * Real.sqrt B)) * (‖v‖ * ‖w‖) by ring,
      ← Real.sqrt_mul hA.le, hAB, Real.sqrt_sq hc]
  linarith [sq_nonneg (Real.sqrt A * ‖w‖ - Real.sqrt B * ‖v‖),
    show (Real.sqrt A * ‖w‖ - Real.sqrt B * ‖v‖) ^ 2 = A * ‖w‖ ^ 2 -
      2 * (Real.sqrt A * ‖w‖) * (Real.sqrt B * ‖v‖) + B * ‖v‖ ^ 2 by
      rw [sub_sq, mul_pow, mul_pow, Real.sq_sqrt hA.le, Real.sq_sqrt hB]]

section CalculusHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

private lemma mgradient_eq_zero_of_finrank_eq_zero [IsManifold I 1 M]
    (hn0 : Module.finrank ℝ E = 0) (f : M → ℝ) (x : M) : mgradient I f x = 0 := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have _ : IsEmpty (Fin (Module.finrank ℝ (TangentSpace I x))) := by
    rw [TauCeti.finrank_tangentSpace (I := I) x, hn0]; infer_instance
  rw [← b.sum_repr' (mgradient I f x), Finset.sum_eq_zero fun i _ ↦ (IsEmpty.false i).elim]

private lemma laplaceBeltrami_eq_zero_of_finrank_eq_zero [IsManifold I 2 M]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    (hn0 : Module.finrank ℝ E = 0) (f : M → ℝ) (x : M) : laplaceBeltrami I f x = 0 := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have _ : IsEmpty (Fin (Module.finrank ℝ (TangentSpace I x))) := by
    rw [TauCeti.finrank_tangentSpace (I := I) x, hn0]; infer_instance
  rw [laplaceBeltrami_eq_sum_hessian I f x b, Finset.sum_eq_zero fun i _ ↦ (IsEmpty.false i).elim]

private lemma mgradient_add_at [IsManifold I 1 M] {f g : M → ℝ} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ) f x) (hg : MDifferentiableAt I 𝓘(ℝ) g x) :
    mgradient I (f + g) x = mgradient I f x + mgradient I g x :=
  ext_inner_right ℝ fun _ ↦ by
    rw [inner_mgradient, inner_add_left, inner_mgradient, inner_mgradient, mvfderiv_add hf hg]
    rfl

private lemma mgradient_sub_at [IsManifold I 1 M] {f g : M → ℝ} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ) f x) (hg : MDifferentiableAt I 𝓘(ℝ) g x) :
    mgradient I (f - g) x = mgradient I f x - mgradient I g x :=
  ext_inner_right ℝ fun _ ↦ by
    rw [inner_mgradient, inner_sub_left, inner_mgradient, inner_mgradient, mvfderiv_sub hf hg]
    rfl

private lemma mgradient_mul_at [IsManifold I 1 M] {f g : M → ℝ} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ) f x) (hg : MDifferentiableAt I 𝓘(ℝ) g x) :
    mgradient I (f * g) x = f x • mgradient I g x + g x • mgradient I f x :=
  ext_inner_right ℝ fun _ ↦ by
    rw [inner_mgradient, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      inner_mgradient, inner_mgradient, mvfderiv_mul hf hg]; rfl

private lemma laplaceBeltrami_mul_at [I.Boundaryless] [IsManifold I ∞ M]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {d : ℕ} (hdim : Module.finrank ℝ E = d + 1) {f g : M → ℝ} {x : M}
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) (hg : ContMDiffAt I 𝓘(ℝ) 2 g x) :
    laplaceBeltrami I (f * g) x =
      f x * laplaceBeltrami I g x + 2 * inner ℝ (mgradient I f x) (mgradient I g x) +
        g x * laplaceBeltrami I f x := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hsq : ∀ (φ : M → ℝ), ContMDiffAt I 𝓘(ℝ) 2 φ x →
      laplaceBeltrami I (fun y ↦ φ y ^ 2) x =
        2 * φ x * laplaceBeltrami I φ x + 2 * ‖mgradient I φ x‖ ^ 2 := fun φ hφ ↦ by
    have hd1 : deriv (fun t : ℝ ↦ t ^ 2) (φ x) = 2 * φ x := by
      rw [((hasDerivAt_id' (φ x)).fun_pow 2).deriv]; ring
    have hd2 : deriv (deriv (fun t : ℝ ↦ t ^ 2)) (φ x) = 2 := by
      rw [show deriv (fun t : ℝ ↦ t ^ 2) = fun t : ℝ ↦ 2 * t from funext fun t ↦ by
        rw [((hasDerivAt_id' t).fun_pow 2).deriv]; ring,
        ((hasDerivAt_id' (φ x)).const_mul 2).deriv]; simp
    have hcomp := laplaceBeltrami_comp_of_contDiffAt (I := I) (contDiff_id.pow 2).contDiffAt hφ
    rw [show (fun x : ℝ ↦ id x ^ 2) = fun t : ℝ ↦ t ^ 2 from rfl] at hcomp
    change laplaceBeltrami I (fun y ↦ φ y ^ 2) x = _ at hcomp; rw [hcomp, hd1, hd2]
  let fg_sq : M → ℝ := fun y ↦ (f + g) y ^ 2
  let f2_g2 : M → ℝ := (fun y ↦ f y ^ 2) + fun y ↦ g y ^ 2
  have hfg_sq : ContMDiffAt I 𝓘(ℝ) 2 fg_sq x := (hf.add hg).pow 2
  have hf2_g2 : ContMDiffAt I 𝓘(ℝ) 2 f2_g2 x := (hf.pow 2).add (hg.pow 2)
  have hfg_eq : (fun _ : M ↦ (0 : ℝ)) + (1 / 2 : ℝ) • (fun y ↦ fg_sq y - f2_g2 y) = f * g := by
    ext y; simp only [Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, fg_sq, f2_g2]; ring
  have hzero := laplaceBeltrami_add_smul_of_contMDiffAt hdim
    (contMDiffAt_const (c := (0 : ℝ))) (hfg_sq.sub hf2_g2) (1 / 2 : ℝ)
  rw [hfg_eq, laplaceBeltrami_const, zero_add] at hzero
  have hadd := laplaceBeltrami_add_smul_of_contMDiffAt hdim hf hg 1
  have hp2 := laplaceBeltrami_add_smul_of_contMDiffAt hdim (hf.pow 2) (hg.pow 2) 1
  simp only [one_smul, one_mul] at hadd hp2
  have hsub := laplaceBeltrami_sub_at (by omega) hfg_sq hf2_g2
  have hgrad_add : ‖mgradient I (f + g) x‖ ^ 2 = ‖mgradient I f x‖ ^ 2 +
      2 * inner ℝ (mgradient I f x) (mgradient I g x) + ‖mgradient I g x‖ ^ 2 := by
    rw [mgradient_add_at (hf.mdifferentiableAt two_ne_zero) (hg.mdifferentiableAt two_ne_zero),
      norm_add_sq_real]
  rw [hzero, hsub, hp2, hsq (f + g) (hf.add hg), hsq f hf, hsq g hg, hadd, hgrad_add]
  simp only [Pi.add_apply]; ring

private lemma log_laplaceBeltrami_at [IsManifold I ∞ M]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {u : M → ℝ} {x : M} (hu_pos : 0 < u x) (hu_sm : ContMDiffAt I 𝓘(ℝ) ∞ u x) :
    ContMDiffAt I 𝓘(ℝ) ∞ (fun y ↦ Real.log (u y)) x ∧
      laplaceBeltrami I (fun y ↦ Real.log (u y)) x =
        laplaceBeltrami I u x / u x - ‖mgradient I (fun y ↦ Real.log (u y)) x‖ ^ 2 := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  refine ⟨(Real.contDiffAt_log.mpr hu_pos.ne').contMDiffAt.comp x hu_sm, ?_⟩
  have hcomp := laplaceBeltrami_comp_of_contDiffAt (I := I)
    (Real.contDiffAt_log.mpr hu_pos.ne') (hu_sm.of_le (by simp))
  have hd2 : deriv (deriv Real.log) (u x) = -(u x ^ 2)⁻¹ := by rw [Real.deriv_log', deriv_inv]
  have hg : mgradient I (fun y ↦ Real.log (u y)) x = (u x)⁻¹ • mgradient I u x :=
    mgradient_log (hu_sm.mdifferentiableAt (by simp))
  rw [show Real.log ∘ u = fun y ↦ Real.log (u y) from rfl] at hcomp
  rw [hcomp, Real.deriv_log, hd2, hg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow]; ring

end CalculusHelpers

section CalabiBarrierHelper

private lemma exists_radialCutoff_barrier
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] [CompleteSpace M]
    (hn : 1 ≤ Module.finrank ℝ E) {p x₁ : M} {R K : ℝ} (hR : 0 < R) (hK : 0 ≤ K)
    (hx₁ : dist p x₁ < 3 * R / 2)
    (hRic : ∀ x ∈ Metric.ball p (2 * R), ∀ v : TangentSpace I x,
      -K * ‖v‖ ^ 2 ≤ (leviCivitaConnection I M).ricciTensor x v v) :
    ∃ ψBar : M → ℝ,
      ContMDiffAt I 𝓘(ℝ) ∞ ψBar x₁ ∧
      ψBar x₁ = radialCutoff (2 * R) (dist p x₁) ∧
      (∀ᶠ y in 𝓝 x₁, 0 ≤ ψBar y ∧ ψBar y ≤ radialCutoff (2 * R) (dist p y)) ∧
      ‖mgradient I ψBar x₁‖ ≤
        (2 * radialDerivConst) / R * radialCutoff (2 * R) (dist p x₁) ^ (1 / 2 : ℝ) ∧
      -(laplaceBeltrami I ψBar x₁) ≤
        (2 * radialDerivConst) / R ^ 2 * ((Module.finrank ℝ E : ℝ) - 1) *
          (1 + R * Real.sqrt K) +
        (4 * radialSecondDerivConst) / R ^ 2 := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hrc1_pos : 0 < radialDerivConst := lt_of_lt_of_le one_pos one_le_radialDerivConst
  have hrc2_pos : 0 < radialSecondDerivConst := lt_trans one_pos one_lt_radialSecondDerivConst
  have hn1 : (0 : ℝ) ≤ (Module.finrank ℝ E : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hn)
  by_cases hxp : x₁ = p
  · subst hxp
    refine ⟨fun _ ↦ 1, contMDiffAt_const,
      by rw [dist_self, radialCutoff_eq_one (by positivity) (by linarith)], ?_, ?_, ?_⟩
    · filter_upwards [Metric.ball_mem_nhds x₁ hR] with y hy
      rw [Metric.mem_ball, dist_comm] at hy
      rw [radialCutoff_eq_one (by positivity) (by linarith)]; exact ⟨zero_le_one, le_rfl⟩
    · rw [mgradient_const, Pi.zero_apply, norm_zero]
      exact mul_nonneg (by positivity) (Real.rpow_nonneg (radialCutoff_nonneg _ _) _)
    · rw [laplaceBeltrami_const, neg_zero]; positivity
  · have hRic_cb : ∀ x ∈ Metric.closedBall p (dist p x₁), ∀ v : TangentSpace I x,
        -K * ‖v‖ ^ 2 ≤ bakryEmeryRicciDim I (0 : M → ℝ)
          ((Module.finrank ℝ E : ℝ) - (Module.finrank ℝ E : ℝ)) x v v := fun x hx v ↦ by
      rw [sub_self, bakryEmeryRicciDim_apply, show (0 : M → ℝ) = fun _ ↦ 0 from rfl,
        bakryEmeryRicci_const, inv_zero, zero_mul, sub_zero]
      rw [Metric.mem_closedBall, dist_comm] at hx
      exact hRic x (by rw [Metric.mem_ball, dist_comm]; linarith) v
    obtain ⟨g, hg_sm, hg_p, hg_ge, hg_grad, hg_lap⟩ :=
      exists_smooth_upperBarrier_dist_add_sqrt_of_bakryEmeryRicciDim_ge_on_closedBall
        (I := I) (φ := (0 : M → ℝ)) contMDiff_const (m := (Module.finrank ℝ E : ℝ)) (K := K)
        le_rfl (fun _ _ ↦ by simp) hK hxp hRic_cb
    rw [weightedLaplacian_zero_left] at hg_lap
    let η : ℝ → ℝ := radialCutoff (2 * R)
    have hη_sm : ContDiff ℝ ∞ η := radialCutoff_contDiff (2 * R)
    have hη_diff : Differentiable ℝ η := hη_sm.differentiable (by simp)
    have hη'_diff : Differentiable ℝ (deriv η) :=
      (hη_sm.of_le (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)).deriv'.differentiable (by simp)
    refine ⟨η ∘ g, hη_sm.contDiffAt.contMDiffAt.comp x₁ hg_sm, by rw [comp_apply, hg_p],
      hg_ge.mono fun y hy ↦ ⟨radialCutoff_nonneg _ _, radialCutoff_antitone (by positivity) hy⟩,
      ?_, ?_⟩
    · rw [mgradient_comp_deriv (hη_diff (g x₁)) (hg_sm.mdifferentiableAt (by simp)),
        norm_smul, Real.norm_eq_abs, hg_grad, mul_one, hg_p]
      exact (radialCutoff_deriv_bound_half (by positivity : 0 < 2 * R) (dist p x₁)).trans_eq
        (by ring)
    · have hcomp := laplaceBeltrami_comp_of_contDiffAt (I := I)
        ((hη_sm.of_le (by simp)).contDiffAt : ContDiffAt ℝ 2 η (g x₁))
        (hg_sm.of_le (by simp))
      rw [hcomp, hg_p, hg_grad, one_pow, mul_one]
      rcases le_or_gt (dist p x₁) R with hr_le | hr_gt
      · have hd1 : deriv η (dist p x₁) = 0 := deriv_eq_zero_on_Iic hη_diff
          (fun r hr ↦ radialCutoff_eq_one (by positivity) (by linarith)) hr_le
        have hd2 : deriv (deriv η) (dist p x₁) = 0 := deriv_eq_zero_on_Iic hη'_diff
          (fun r hr ↦ deriv_eq_zero_on_Iic hη_diff
            (fun s hs ↦ radialCutoff_eq_one (by positivity) (by linarith)) hr) hr_le
        rw [hd1, hd2, zero_mul, zero_add, neg_zero]; positivity
      · have hder_nonpos : deriv η (dist p x₁) ≤ 0 :=
          deriv_radialCutoff_nonpos (by positivity) (dist p x₁)
        have hlap_le : laplaceBeltrami I g x₁ ≤
            ((Module.finrank ℝ E : ℝ) - 1) * (1 + R * Real.sqrt K) / R := by
          have hinv := div_le_div_of_nonneg_left hn1 hR hr_gt.le
          have hsq := sqrt_finrank_sub_one_mul_le hn (K := K)
          linarith [hg_lap, show ((Module.finrank ℝ E : ℝ) - 1) / R +
            ((Module.finrank ℝ E : ℝ) - 1) * Real.sqrt K =
            ((Module.finrank ℝ E : ℝ) - 1) * (1 + R * Real.sqrt K) / R by field_simp [hR.ne']]
        have hpow : η (dist p x₁) ^ (1 / 2 : ℝ) ≤ 1 :=
          Real.rpow_le_one (radialCutoff_nonneg _ _) (radialCutoff_le_one _ _) (by norm_num)
        have hbd1 : |deriv η (dist p x₁)| ≤ (2 * radialDerivConst) / R :=
          ((radialCutoff_deriv_bound_half (by positivity : 0 < 2 * R) (dist p x₁)).trans
            (mul_le_of_le_one_right (by positivity) hpow)).trans_eq (by ring)
        have hterm1 : -(deriv η (dist p x₁) * laplaceBeltrami I g x₁) ≤
            (2 * radialDerivConst) / R ^ 2 * ((Module.finrank ℝ E : ℝ) - 1) *
              (1 + R * Real.sqrt K) := by
          rw [← neg_mul, ← abs_of_nonpos hder_nonpos]
          exact ((mul_le_mul_of_nonneg_left hlap_le (abs_nonneg _)).trans
            (mul_le_mul_of_nonneg_right hbd1 (by positivity))).trans_eq (by ring)
        have hterm2 : -deriv (deriv η) (dist p x₁) ≤ (4 * radialSecondDerivConst) / R ^ 2 :=
          (neg_le_abs _).trans (((radialCutoff_second_deriv_bound (by positivity : 0 < 2 * R)
            (dist p x₁)).trans (mul_le_of_le_one_right (by positivity) hpow)).trans_eq (by ring))
        linarith

private lemma barrier_max_ineqs {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [I.Boundaryless] {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {d : ℕ} (hd : Module.finrank ℝ E = d + 1) {ψBar F : M → ℝ} {x₁ : M} {c R : ℝ}
    (hψBar_sm : ContMDiffAt I 𝓘(ℝ) ∞ ψBar x₁) (hF_sm : ContMDiffAt I 𝓘(ℝ) ∞ F x₁)
    (hψ_pos : 0 < ψBar x₁) (hF_pos : 0 < F x₁)
    (hψBar_grad : ‖mgradient I ψBar x₁‖ ≤ c / R * ψBar x₁ ^ (1 / 2 : ℝ))
    (hmax : IsLocalMax (fun y ↦ ψBar y * F y) x₁) :
    mgradient I F x₁ = -(F x₁ / ψBar x₁) • mgradient I ψBar x₁ ∧
      0 ≤ -(ψBar x₁ ^ 2 * laplaceBeltrami I F x₁) +
        2 * F x₁ * ‖mgradient I ψBar x₁‖ ^ 2 -
        ψBar x₁ * F x₁ * laplaceBeltrami I ψBar x₁ ∧
      ‖mgradient I ψBar x₁‖ ^ 2 ≤ (c / R) ^ 2 * ψBar x₁ := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hgrad_max : mgradient I (fun y ↦ ψBar y * F y) x₁ = 0 :=
    mgradient_eq_zero_of_isLocalMax_of_not_mem_boundary
      (by simp [ModelWithCorners.Boundaryless.boundary_eq_empty])
      ((hψBar_sm.mul hF_sm).of_le (by simp)) hmax
  have hlap_max : laplaceBeltrami I (fun y ↦ ψBar y * F y) x₁ ≤ 0 :=
    laplaceBeltrami_nonpos_of_isLocalMax ((hψBar_sm.mul hF_sm).of_le (by simp)) hmax
  have hgrad_F : mgradient I F x₁ = -(F x₁ / ψBar x₁) • mgradient I ψBar x₁ := by
    have hmul := mgradient_mul_at (hψBar_sm.mdifferentiableAt (by simp))
      (hF_sm.mdifferentiableAt (by simp))
    change mgradient I (fun y ↦ ψBar y * F y) x₁ =
      ψBar x₁ • mgradient I F x₁ + F x₁ • mgradient I ψBar x₁ at hmul
    rw [hgrad_max] at hmul
    rw [← inv_smul_smul₀ hψ_pos.ne' (mgradient I F x₁),
      eq_neg_of_add_eq_zero_left hmul.symm, smul_neg, smul_smul, ← neg_smul]
    congr 1; ring
  have hlap_prod := laplaceBeltrami_mul_at hd (hψBar_sm.of_le (by simp)) (hF_sm.of_le (by simp))
  change laplaceBeltrami I (fun y ↦ ψBar y * F y) x₁ = _ at hlap_prod
  rw [hgrad_F, real_inner_smul_right, real_inner_self_eq_norm_sq] at hlap_prod
  have hlap_ineq : 0 ≤ -(ψBar x₁ ^ 2 * laplaceBeltrami I F x₁) +
      2 * F x₁ * ‖mgradient I ψBar x₁‖ ^ 2 - ψBar x₁ * F x₁ * laplaceBeltrami I ψBar x₁ := by
    have hmul := mul_nonpos_of_nonneg_of_nonpos hψ_pos.le (hlap_prod ▸ hlap_max)
    have hsimp : ψBar x₁ * (-(F x₁ / ψBar x₁) * ‖mgradient I ψBar x₁‖ ^ 2) =
        -(F x₁ * ‖mgradient I ψBar x₁‖ ^ 2) := by field_simp [hψ_pos.ne']
    nlinarith
  have hgrad_sq : ‖mgradient I ψBar x₁‖ ^ 2 ≤ (c / R) ^ 2 * ψBar x₁ := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hψBar_grad 2
    rw [mul_pow, ← Real.rpow_natCast (ψBar x₁ ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hψ_pos.le] at h1
    simpa using h1
  exact ⟨hgrad_F, hlap_ineq, hgrad_sq⟩

end CalabiBarrierHelper

section SpaceTimeHelpers

private lemma mgradient_norm_sq_coord {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {n : ℕ} (hdim : Module.finrank ℝ E = n + 1) (α : M) {y : M}
    (hy : y ∈ (chartAt H α).source) {φ : M → ℝ} (hφ : MDifferentiableAt I 𝓘(ℝ) φ y) :
    ‖mgradient I φ y‖ ^ 2 =
      ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
        chartInvGramMatrix (I := I) α y ((finCongr hdim).symm i) ((finCongr hdim).symm j) *
          fderiv ℝ (φ ∘ coordFromEuc I hdim α) (coordToEuc I hdim α y)
            (EuclideanSpace.single j 1) *
          fderiv ℝ (φ ∘ coordFromEuc I hdim α) (coordToEuc I hdim α y)
            (EuclideanSpace.single i 1) := by
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold I (1 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let _ : ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  let e := trivializationAt E (TangentSpace I) α
  have hy_base : y ∈ e.baseSet := by
    simpa only [e, TangentBundle.trivializationAt_baseSet] using hy
  have hexp := e.eq_sum_localFrameCoeff_smul (I := I) (b := Module.finBasis ℝ E)
    (s := mgradient I φ) hy_base
  have h1 : ‖mgradient I φ y‖ ^ 2 =
      ∑ i : Fin (Module.finrank ℝ E),
        (e.localFrameCoeff I (Module.finBasis ℝ E) i y (mgradient I φ y)) *
          inner ℝ (chartLocalFrame (I := I) α i y) (mgradient I φ y) := by
    rw [← real_inner_self_eq_norm_sq]; conv_lhs => lhs; rw [hexp]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_smul_left, ← chartLocalFrame_def]
  rw [h1, ← (finCongr hdim).symm.sum_comp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [localFrameCoeff_mgradient α hy]
  conv_lhs => lhs; rw [← (finCongr hdim).symm.sum_comp]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ by
    rw [real_inner_comm, inner_mgradient, mvfderiv_chartLocalFrame_coordFromEuc hdim α hy hφ i,
      mvfderiv_chartLocalFrame_coordFromEuc hdim α hy hφ j]

private lemma contDiffAt_coord_spaceTime {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {n : ℕ} (hdim : Module.finrank ℝ E = n + 1) {f : M → ℝ → ℝ} {x₀ : M} {t₀ : ℝ}
    (hf : ContMDiffAt (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (uncurry f) (x₀, t₀)) :
    ContDiffAt ℝ ∞
      (fun q : ℝ × EuclideanSpace ℝ (Fin (n + 1)) ↦ f (coordFromEuc I hdim x₀ q.2) q.1)
      (t₀, coordToEuc I hdim x₀ x₀) := by
  have hx₀_src : x₀ ∈ (chartAt H x₀).source := mem_chart_source H x₀
  have hψ_at : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) I ∞
      (coordFromEuc I hdim x₀) (coordToEuc I hdim x₀ x₀) :=
    (contMDiffOn_coordFromEuc hdim x₀).contMDiffAt
      ((isOpen_coordTarget hdim x₀).mem_nhds (coordToEuc_mem_coordTarget hdim hx₀_src))
  have hpair_at : ContMDiffAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin (n + 1))) (I.prod 𝓘(ℝ)) ∞
      (fun q : ℝ × EuclideanSpace ℝ (Fin (n + 1)) ↦ (coordFromEuc I hdim x₀ q.2, q.1))
      (t₀, coordToEuc I hdim x₀ x₀) :=
    (hψ_at.comp (t₀, coordToEuc I hdim x₀ x₀) contDiffAt_snd.contMDiffAt).prodMk
      contDiffAt_fst.contMDiffAt
  rw [← contMDiffAt_iff_contDiffAt]
  exact hf.comp_of_eq hpair_at (Prod.ext (coordFromEuc_coordToEuc hdim hx₀_src) rfl)

private lemma continuousOn_yang_F {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {n : ℕ} (hdim : Module.finrank ℝ E = n + 1) {a b α : ℝ} {f : M → ℝ → ℝ}
    (hf : ∀ x : M, ∀ t ∈ Set.Ioi (0 : ℝ),
      ContMDiffAt (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (uncurry f) (x, t)) :
    ContinuousOn
      (uncurry fun y s ↦ ‖mgradient I (fun z ↦ f z s) y‖ ^ 2 - α * a * f y s - α * b -
        α * deriv (fun r ↦ f y r) s)
      (Set.univ ×ˢ Set.Ioi (0 : ℝ)) := by
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold I (1 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  intro ⟨y₀, s₀⟩ ⟨_, hs₀⟩; refine ContinuousAt.continuousWithinAt ?_
  set φ := coordToEuc I hdim y₀; set ψ := coordFromEuc I hdim y₀
  let g : ℝ × EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun q ↦ f (ψ q.2) q.1
  have hg_cd : ContDiffAt ℝ ∞ g (s₀, φ y₀) := contDiffAt_coord_spaceTime hdim (hf y₀ s₀ hs₀)
  obtain ⟨U, hU_nhds, hg_on⟩ := hg_cd.contDiffOn (m := 2) (by simp) (by simp)
  obtain ⟨W, hWU, hW_open, hW_mem⟩ := _root_.mem_nhds_iff.mp hU_nhds
  have hg_W : ContDiffOn ℝ 2 g W := hg_on.mono hWU
  have hφ_cont : ContinuousAt φ y₀ := (contMDiffOn_coordToEuc hdim y₀).continuousOn.continuousAt
    ((chartAt H y₀).open_source.mem_nhds (mem_chart_source H y₀))
  have hφ_fst : ContinuousAt (fun q : M × ℝ ↦ φ q.1) (y₀, s₀) := hφ_cont.comp continuousAt_fst
  have hchart_nhds : ∀ᶠ q : M × ℝ in 𝓝 (y₀, s₀), q.1 ∈ (chartAt H y₀).source :=
    continuousAt_fst.eventually ((chartAt H y₀).open_source.mem_nhds (mem_chart_source H y₀))
  have hW_nhds : ∀ᶠ q : M × ℝ in 𝓝 (y₀, s₀), (q.2, φ q.1) ∈ W :=
    (continuousAt_snd.prodMk hφ_fst).eventually (hW_open.mem_nhds hW_mem)
  have hIoi_nhds : ∀ᶠ q : M × ℝ in 𝓝 (y₀, s₀), q.2 ∈ Set.Ioi (0 : ℝ) :=
    continuousAt_snd.eventually (isOpen_Ioi.mem_nhds hs₀)
  have h_time_eq : (fun q : M × ℝ ↦ deriv (fun r ↦ f q.1 r) q.2) =ᶠ[𝓝 (y₀, s₀)]
      fun q : M × ℝ ↦ fderiv ℝ g (q.2, φ q.1) (1, 0) := by
    filter_upwards [hchart_nhds, hW_nhds] with ⟨y, s⟩ hy hW
    have hdiff := (hg_W.contDiffAt (hW_open.mem_nhds hW)).differentiableAt (by simp)
    have hd := TauCeti.hasDerivAt_parameterCurve_uncurry (u := fun r z ↦ g (r, z)) hdiff
    have hfun : (fun r ↦ g (r, φ y)) = fun r ↦ f y r := funext fun r ↦ by
      dsimp only [g, φ, ψ]; rw [coordFromEuc_coordToEuc hdim hy]
    rw [hfun] at hd; exact hd.deriv
  have h_grad_eq : (fun q : M × ℝ ↦ ‖mgradient I (fun z ↦ f z q.2) q.1‖ ^ 2) =ᶠ[𝓝 (y₀, s₀)]
      fun q : M × ℝ ↦ ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
        chartInvGramMatrix (I := I) y₀ q.1 ((finCongr hdim).symm i) ((finCongr hdim).symm j) *
          fderiv ℝ g (q.2, φ q.1) (0, EuclideanSpace.single j 1) *
          fderiv ℝ g (q.2, φ q.1) (0, EuclideanSpace.single i 1) := by
    filter_upwards [hchart_nhds, hW_nhds, hIoi_nhds] with ⟨y, s⟩ hy hW hs
    rw [mgradient_norm_sq_coord hdim y₀ hy
      ((contMDiffAt_slice_space (hf y s hs)).mdifferentiableAt (by simp))]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hdiff := (hg_W.contDiffAt (hW_open.mem_nhds hW)).differentiableAt (by simp)
    rw [show (fun z ↦ f z s) ∘ ψ = fun z ↦ g (s, z) from rfl, fderiv_timeSlice (F := g) hdiff,
      spatialFDeriv_apply, spatialFDeriv_apply]
  have hfd_cont : ContinuousAt (fun q : M × ℝ ↦ fderiv ℝ g (q.2, φ q.1)) (y₀, s₀) :=
    ContinuousAt.comp (f := fun q : M × ℝ ↦ (q.2, φ q.1))
      ((hg_cd.fderiv_right (m := 1) (by simp)).continuousAt) (continuousAt_snd.prodMk hφ_fst)
  have h_time_cont : ContinuousAt (fun q : M × ℝ ↦ deriv (fun r ↦ f q.1 r) q.2) (y₀, s₀) :=
    ContinuousAt.congr_of_eventuallyEq
      (hfd_cont.clm_apply (continuousAt_const :
        ContinuousAt (fun _ : M × ℝ ↦ ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin (n + 1)))))
          (y₀, s₀))) h_time_eq
  have h_met_cont : ∀ i j, ContinuousAt
      (fun q : M × ℝ ↦ chartInvGramMatrix (I := I) y₀ q.1
        ((finCongr hdim).symm i) ((finCongr hdim).symm j)) (y₀, s₀) := fun i j ↦
    ((contMDiffOn_chartInvGramMatrix_entry (I := I) (n := 1) y₀
      ((finCongr hdim).symm i) ((finCongr hdim).symm j)).continuousOn.continuousAt
      ((trivializationAt E (TangentSpace I) y₀).open_baseSet.mem_nhds
        (by simpa only [TangentBundle.trivializationAt_baseSet] using
          mem_chart_source H y₀))).comp_of_eq
      (continuousAt_fst : ContinuousAt Prod.fst (y₀, s₀)) rfl
  have hsum_cont : ∀ (s : Finset (Fin (n + 1))) (F : Fin (n + 1) → M × ℝ → ℝ),
      (∀ i ∈ s, ContinuousAt (F i) (y₀, s₀)) →
        ContinuousAt (fun q ↦ ∑ i ∈ s, F i q) (y₀, s₀) := by
    intro s F hF; induction s using Finset.induction with
    | empty => simp [continuousAt_const]
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hF a (Finset.mem_insert_self _ _)).add
        (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))
  have h_grad_cont : ContinuousAt (fun q : M × ℝ ↦ ‖mgradient I (fun z ↦ f z q.2) q.1‖ ^ 2)
      (y₀, s₀) := ContinuousAt.congr_of_eventuallyEq
    (hsum_cont _ _ fun i _ ↦ hsum_cont _ _ fun j _ ↦
      ((h_met_cont i j).mul (hfd_cont.clm_apply continuousAt_const)).mul
        (hfd_cont.clm_apply continuousAt_const)) h_grad_eq
  exact (((h_grad_cont.sub (continuousAt_const.mul (hf y₀ s₀ hs₀).continuousAt)).sub
    continuousAt_const).sub (continuousAt_const.mul h_time_cont))

private lemma hasDerivAt_laplaceBeltrami_slice {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {n : ℕ} (hdim : Module.finrank ℝ E = n + 1) {f : M → ℝ → ℝ} {x₁ : M} {t₁ : ℝ}
    (hf : ∀ᶠ s in 𝓝 t₁, ContMDiffAt (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (uncurry f) (x₁, s)) :
    HasDerivAt (fun s ↦ laplaceBeltrami I (fun y ↦ f y s) x₁)
      (laplaceBeltrami I (fun y ↦ deriv (fun s ↦ f y s) t₁) x₁) t₁ := by
  let _ : IsManifold I (∞ + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  set φ := coordToEuc I hdim x₁; set ψ := coordFromEuc I hdim x₁; set z₀ := φ x₁
  let g : ℝ × EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun q ↦ f (ψ q.2) q.1
  have hx₁_src : x₁ ∈ (chartAt H x₁).source := mem_chart_source H x₁
  have hg_cd : ContDiffAt ℝ ∞ g (t₁, z₀) := contDiffAt_coord_spaceTime hdim hf.self_of_nhds
  obtain ⟨U, hU_nhds, hg_on⟩ := hg_cd.contDiffOn (m := 3) (by simp) (by simp)
  obtain ⟨W, hWU, hW_open, hW_mem⟩ := _root_.mem_nhds_iff.mp hU_nhds
  have hg_W : ContDiffOn ℝ 3 g W := hg_on.mono hWU
  let inrE := ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin (n + 1)))
  let G : ℝ × EuclideanSpace ℝ (Fin (n + 1)) → (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ) :=
    fun q ↦ (fderiv ℝ g q).comp inrE
  have hG_cd : ContDiffAt ℝ ∞ G (t₁, z₀) :=
    ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin (n + 1)))
      (ℝ × EuclideanSpace ℝ (Fin (n + 1))) ℝ).flip inrE).contDiff.contDiffAt.comp
      (t₁, z₀) (hg_cd.fderiv_right (by simp))
  have hG_at : ∀ u z, (u, z) ∈ W → G (u, z) = fderiv ℝ (fun w ↦ g (u, w)) z := fun u z hu ↦ by
    have hdiff := (hg_W.contDiffAt (hW_open.mem_nhds hu)).differentiableAt (by simp)
    ext w; dsimp only [G, inrE, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
    rw [fderiv_timeSlice (P := ℝ) hdiff, spatialFDeriv_apply]
  have hW_z : ∀ {u}, (u, z₀) ∈ W → ∀ᶠ z in 𝓝 z₀, (u, z) ∈ W := fun {u} hu ↦
    (continuousAt_const.prodMk (continuousAt_id : ContinuousAt (fun w ↦ w) z₀)).eventually
      (hW_open.mem_nhds hu)
  have hW_u : ∀ {z}, (t₁, z) ∈ W → ∀ᶠ u in 𝓝 t₁, (u, z) ∈ W := fun {z} hz ↦
    ((continuousAt_id : ContinuousAt (fun r ↦ r) t₁).prodMk continuousAt_const).eventually
      (hW_open.mem_nhds hz)
  have hvel₁ : ∀ᶠ z in 𝓝 z₀,
      HasDerivAt (fun u ↦ g (u, z)) (deriv (fun s ↦ g (s, z)) t₁) t₁ := by
    filter_upwards [hW_z hW_mem] with z hz
    have hd := TauCeti.hasDerivAt_parameterCurve_uncurry (u := fun r w ↦ g (r, w))
      ((hg_W.contDiffAt (hW_open.mem_nhds hz)).differentiableAt (by simp))
    rw [hd.deriv]; exact hd
  have hd1_slice := ContDiffAt.hasDerivAt_fderiv_slice_of_eventually_hasDerivAt
    (hg_cd.of_le (by simp)) hvel₁
  have hvel₂ : ∀ᶠ z in 𝓝 z₀,
      HasDerivAt (fun u ↦ G (u, z)) (fderiv ℝ (fun w ↦ deriv (fun s ↦ g (s, w)) t₁) z) t₁ := by
    filter_upwards [hW_z hW_mem, eventually_eventually_nhds.mpr hvel₁] with z hz hvel_z
    have hg_z : ContDiffAt ℝ 3 g (t₁, z) := hg_W.contDiffAt (hW_open.mem_nhds hz)
    have hd_z := ContDiffAt.hasDerivAt_fderiv_slice_of_eventually_hasDerivAt
      (hg_z.of_le (by rw [minSmoothness_of_isRCLikeNormedField]; norm_num)) hvel_z
    exact hd_z.congr_of_eventuallyEq ((hW_u hz).mono fun u hu ↦ hG_at u z hu)
  have hd2_slice := ContDiffAt.hasDerivAt_fderiv_slice_of_eventually_hasDerivAt
    (hG_cd.of_le (by simp)) hvel₂
  have hd2_final := hd2_slice.congr_of_eventuallyEq (Filter.EventuallyEq.symm
    (Filter.Eventually.mono (hW_u hW_mem) fun u hu ↦ Filter.EventuallyEq.fderiv_eq
      (Filter.Eventually.mono (hW_z hu) fun z hz ↦ hG_at u z hz)))
  let S_lap (h : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) : ℝ :=
    ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
      chartMetricInv I hdim x₁ z₀ i j *
        fderiv ℝ (fderiv ℝ h) z₀ (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
      fderiv ℝ h z₀ (chartDrift I hdim x₁ z₀)
  have hlap_s : (fun s ↦ laplaceBeltrami I (fun y ↦ f y s) x₁) =ᶠ[𝓝 t₁]
      fun s ↦ S_lap (fun z ↦ g (s, z)) := hf.mono fun s hs ↦ by
    dsimp only; rw [laplaceBeltrami_eq_nondivergence hdim x₁ hx₁_src
      ((contMDiffAt_slice_space hs).of_le (by simp))]; rfl
  have hlap_dt : laplaceBeltrami I (fun y ↦ deriv (fun s ↦ f y s) t₁) x₁ =
      S_lap (fun z ↦ deriv (fun s ↦ g (s, z)) t₁) := by
    have hdt_c2 : ContMDiffAt I 𝓘(ℝ) 2 (fun y ↦ deriv (fun s ↦ f y s) t₁) x₁ :=
      contMDiffAt_deriv_of_contMDiffAt_uncurry (contMDiffAt_flip_of_uncurry hf.self_of_nhds)
        (by simp)
    rw [laplaceBeltrami_eq_nondivergence hdim x₁ hx₁_src hdt_c2]; rfl
  have hd_rhs : HasDerivAt (fun s ↦ S_lap (fun z ↦ g (s, z)))
      (S_lap (fun z ↦ deriv (fun s ↦ g (s, z)) t₁)) t₁ := by
    refine HasDerivAt.fun_add (HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦ ?_) ?_
    · have h1 := (hd2_final.clm_apply (hasDerivAt_const t₁ (EuclideanSpace.single i 1))).clm_apply
        (hasDerivAt_const t₁ (EuclideanSpace.single j 1))
      simpa only [map_zero, zero_apply, add_zero] using
        h1.const_mul (chartMetricInv I hdim x₁ z₀ i j)
    · simpa only [map_zero, add_zero] using
        hd1_slice.clm_apply (hasDerivAt_const t₁ (chartDrift I hdim x₁ z₀))
  rw [hlap_dt]; exact hd_rhs.congr_of_eventuallyEq hlap_s

end SpaceTimeHelpers

end Helpers

/-! ### 2. Ma's (2006) local elliptic gradient estimate (Theorem A, Eq. (1.4)) -/

section TheoremA

/-- Uniform positive constant `c₁ = √2 · (2 * radialDerivConst)` in Theorem A (Eq. (1.5)). -/
def maConst₁ : ℝ := Real.sqrt 2 * (2 * radialDerivConst)

theorem maConst₁_def : maConst₁ = Real.sqrt 2 * (2 * radialDerivConst) := by rw [maConst₁]

theorem maConst₁_pos : 0 < maConst₁ := by
  have _ := one_le_radialDerivConst; rw [maConst₁_def]; positivity

/-- Uniform positive constant `c₂ = 8 * radialSecondDerivConst` in Theorem A (Eq. (1.5)). -/
def maConst₂ : ℝ := 8 * radialSecondDerivConst

theorem maConst₂_def : maConst₂ = 8 * radialSecondDerivConst := by rw [maConst₂]

theorem maConst₂_pos : 0 < maConst₂ := by
  have _ := one_lt_radialSecondDerivConst; rw [maConst₂_def]; positivity

private lemma theorem_A_algebra {n R K a ψ₁ G t f₁ ΔG₂ ip L gnormψ : ℝ}
    (hn_pos : 0 < n) (hn1 : 0 ≤ n - 1) (hR : 0 < R) (hK : 0 ≤ K) (ha : 0 < a)
    (hψ₁_pos : 0 < ψ₁) (hψ₁_le1 : ψ₁ ≤ 1) (hG_gt : 2 * n * (|a| + K) < G)
    (hGf : G = t - 2 * a * f₁)
    (hlap_ineq : 0 ≤ -(ψ₁ ^ 2 * ΔG₂) + 2 * G * gnormψ ^ 2 - ψ₁ * G * L)
    (hΔG₂_lb : (G + t) ^ 2 / (2 * n) - 2 * K * t - a * (t - G) - 2 * ip ≤ ΔG₂)
    (h_abs_ip : 2 * ψ₁ ^ 2 * ip ≤ ψ₁ ^ 2 * G * t / n + n * G * gnormψ ^ 2)
    (hgrad_sq : gnormψ ^ 2 ≤ (2 * radialDerivConst / R) ^ 2 * ψ₁)
    (hL : -L ≤ 2 * radialDerivConst / R ^ 2 * (n - 1) * (1 + R * Real.sqrt K) +
      4 * radialSecondDerivConst / R ^ 2) :
    ψ₁ * G ≤ n * ((n + 2) * maConst₁ ^ 2 + (n - 1) * maConst₁ ^ 2 * (1 + R * Real.sqrt K) +
      maConst₂) / R ^ 2 + 2 * n * (|a| + K) := by
  have hG_pos : 0 < G := (by positivity : 0 ≤ 2 * n * (|a| + K)).trans_lt hG_gt
  have hGt_gt : 2 * n * (a + K) < G := by simpa [abs_of_pos ha] using hG_gt
  have h2na : 0 ≤ 2 * n * a := by positivity
  have hG_gt_K : 2 * n * K < G := by linarith
  have h_quad_lb : G * (G - 2 * n * K) / (2 * n) ≤
      (G ^ 2 + t ^ 2) / (2 * n) - 2 * K * t - a * (t - G) := by
    rcases le_or_gt f₁ 0 with hf_le | hf_gt
    · have h_atG : 0 ≤ -a * (t - G) := by
        rw [show t - G = 2 * a * f₁ by linarith,
          show -a * (2 * a * f₁) = 2 * a ^ 2 * (-f₁) by ring]
        exact mul_nonneg (by positivity) (neg_nonneg.mpr hf_le)
      have hrem : 0 ≤ ((t - 2 * n * K) ^ 2 + 2 * n * K * (G - 2 * n * K)) / (2 * n) :=
        div_nonneg (add_nonneg (sq_nonneg _) (mul_nonneg (by positivity) (by linarith)))
          (by positivity)
      linarith [show (G ^ 2 + t ^ 2) / (2 * n) - 2 * K * t = G * (G - 2 * n * K) / (2 * n) +
        ((t - 2 * n * K) ^ 2 + 2 * n * K * (G - 2 * n * K)) / (2 * n) by
          field_simp [hn_pos.ne']; ring]
    · have ht_gt_G : G < t := by linarith [show 0 < 2 * a * f₁ by positivity]
      have h2 : 0 ≤ (t - G) * ((t + G) / (2 * n) - (2 * K + a)) := mul_nonneg (by linarith)
        (by rw [sub_nonneg, le_div_iff₀ (by positivity)]; linarith only [ht_gt_G, hGt_gt, h2na])
      linarith [show (0 : ℝ) ≤ G * (G - 2 * n * K) / (2 * n) by positivity,
        show (G ^ 2 + t ^ 2) / (2 * n) - 2 * K * t - a * (t - G) =
          (G ^ 2 / n - 2 * K * G) + (t - G) * ((t + G) / (2 * n) - (2 * K + a)) by
          field_simp [hn_pos.ne']; ring,
        show G ^ 2 / n - 2 * K * G - G * (G - 2 * n * K) / (2 * n) =
          G * (G - 2 * n * K) / (2 * n) by field_simp [hn_pos.ne']; ring]
  have h1 : ψ₁ ^ 2 * ((G + t) ^ 2 / (2 * n) - 2 * K * t - a * (t - G)) ≤
      ψ₁ ^ 2 * ΔG₂ + 2 * ψ₁ ^ 2 * ip := by
    linarith only [mul_le_mul_of_nonneg_left hΔG₂_lb (sq_nonneg ψ₁),
      show ψ₁ ^ 2 * ((G + t) ^ 2 / (2 * n) - 2 * K * t - a * (t - G) - 2 * ip) =
        ψ₁ ^ 2 * ((G + t) ^ 2 / (2 * n) - 2 * K * t - a * (t - G)) - 2 * ψ₁ ^ 2 * ip by ring]
  have h2 : ψ₁ ^ 2 * ((G ^ 2 + t ^ 2) / (2 * n) - 2 * K * t - a * (t - G)) =
      ψ₁ ^ 2 * ((G + t) ^ 2 / (2 * n) - 2 * K * t - a * (t - G)) - ψ₁ ^ 2 * G * t / n := by
    field_simp [hn_pos.ne']; ring
  have h4 : (n + 2) * G * gnormψ ^ 2 ≤ (n + 2) * (2 * radialDerivConst / R) ^ 2 * (ψ₁ * G) :=
    (mul_le_mul_of_nonneg_left hgrad_sq (by positivity : 0 ≤ (n + 2) * G)).trans_eq (by ring)
  have hcomb : ψ₁ ^ 2 * (G * (G - 2 * n * K) / (2 * n)) ≤
      (ψ₁ * G) * ((n + 2) * (2 * radialDerivConst / R) ^ 2 + (-L)) := by
    linarith only [hlap_ineq, h1, h2, mul_le_mul_of_nonneg_left h_quad_lb (sq_nonneg ψ₁),
      h_abs_ip, h4, show (n + 2) * G * gnormψ ^ 2 = n * G * gnormψ ^ 2 + 2 * G * gnormψ ^ 2 by
        ring, show (ψ₁ * G) * ((n + 2) * (2 * radialDerivConst / R) ^ 2 + (-L)) =
        (n + 2) * (2 * radialDerivConst / R) ^ 2 * (ψ₁ * G) - ψ₁ * G * L by ring]
  have hdiv_step : ψ₁ * G / (2 * n) - K ≤ (n + 2) * (2 * radialDerivConst / R) ^ 2 + (-L) := by
    have hEq : (ψ₁ * G) * (ψ₁ * G / (2 * n) - ψ₁ * K) =
        ψ₁ ^ 2 * (G * (G - 2 * n * K) / (2 * n)) := by field_simp [hn_pos.ne']
    have hMul := mul_le_mul_of_nonneg_left
      (sub_le_sub_left (mul_le_of_le_one_left hK hψ₁_le1) (ψ₁ * G / (2 * n)))
      (mul_pos hψ₁_pos hG_pos).le
    exact le_of_mul_le_mul_left (hMul.trans (hEq ▸ hcomb)) (mul_pos hψ₁_pos hG_pos)
  have hc1_sq : maConst₁ ^ 2 = 2 * (2 * radialDerivConst) ^ 2 := by
    rw [maConst₁_def, mul_pow, Real.sq_sqrt (by norm_num)]
  have hc1_lin : 2 * (2 * radialDerivConst) ≤ maConst₁ ^ 2 := by
    have h2 : 1 ≤ 2 * radialDerivConst := by linarith [one_le_radialDerivConst]
    rw [hc1_sq, sq]
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) h2) (by norm_num)
  have h_mul2n := mul_le_mul_of_nonneg_left
    (by linarith [hdiv_step, hL] : ψ₁ * G / (2 * n) - K ≤
      (n + 2) * (2 * radialDerivConst / R) ^ 2 +
        (2 * radialDerivConst / R ^ 2 * (n - 1) * (1 + R * Real.sqrt K) +
          4 * radialSecondDerivConst / R ^ 2))
    (by positivity : 0 ≤ 2 * n)
  have h_lhs : 2 * n * (ψ₁ * G / (2 * n) - K) = ψ₁ * G - 2 * n * K := by field_simp [hn_pos.ne']
  have h_rhs1 : 2 * n * ((n + 2) * (2 * radialDerivConst / R) ^ 2) =
      n * ((n + 2) * maConst₁ ^ 2) / R ^ 2 := by rw [hc1_sq]; ring
  have h_rhs2 : 2 * n * (2 * radialDerivConst / R ^ 2 * (n - 1) * (1 + R * Real.sqrt K)) ≤
      n * ((n - 1) * maConst₁ ^ 2 * (1 + R * Real.sqrt K)) / R ^ 2 :=
    ((mul_le_mul_of_nonneg_left hc1_lin (by positivity :
      0 ≤ n * (n - 1) * (1 + R * Real.sqrt K) / R ^ 2)).trans_eq' (by ring)).trans_eq (by ring)
  have h_rhs3 : 2 * n * (4 * radialSecondDerivConst / R ^ 2) = n * maConst₂ / R ^ 2 := by
    rw [maConst₂_def]; ring
  rw [h_lhs, mul_add, mul_add] at h_mul2n; rw [mul_add, mul_add, add_div, add_div]
  linarith [show (0 : ℝ) ≤ 2 * n * |a| by positivity]

/-- **Theorem A (Ma 2006, Theorem 1; Eqs. (1.4)–(1.5), label: `ellp`, label: `Li Ma`,
`main.tex:110-128`).**
On a complete boundaryless Riemannian manifold of dimension `n ≥ 3` with `Ric ≥ -K` on `B(p, 2R)`
(`R > 0`, `K ≥ 0`), any positive smooth solution `u` to `Δ u - a u log u = 0` (`a > 0`) on
`B(p, 2R)` satisfies Ma's local elliptic gradient bound on `B(p, R)`. -/
theorem theorem_A_ma2006
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] [CompleteSpace M]
    {p : M} {R K a : ℝ}
    (hn : 3 ≤ Module.finrank ℝ E) (hR : 0 < R) (hK : 0 ≤ K) (ha : 0 < a)
    (hRic : ∀ x ∈ Metric.ball p (2 * R), ∀ v : TangentSpace I x,
      -K * ‖v‖ ^ 2 ≤ (leviCivitaConnection I M).ricciTensor x v v)
    {u : M → ℝ}
    (hu_pos : ∀ x ∈ Metric.ball p (2 * R), 0 < u x)
    (hu_sm : ∀ x ∈ Metric.ball p (2 * R), ContMDiffAt I 𝓘(ℝ) ∞ u x)
    (hu_eq : ∀ x ∈ Metric.ball p (2 * R),
      laplaceBeltrami I u x - a * u x * Real.log (u x) = 0) :
    ∀ x ∈ Metric.ball p R,
      let f := fun y ↦ Real.log (u y)
      let n := (Module.finrank ℝ E : ℝ)
      ‖mgradient I f x‖ ^ 2 - a * max (f x) (2 * f x) ≤
        n * ((n + 2) * maConst₁ ^ 2 + (n - 1) * maConst₁ ^ 2 * (1 + R * Real.sqrt K) +
          maConst₂) / R ^ 2 + 2 * n * (|a| + K) := by
  let _ : IsManifold I (∞ + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold I ((2 : ℕ∞ω) + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hdim1 : 1 ≤ Module.finrank ℝ E := by omega
  obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : Module.finrank ℝ E ≠ 0)
  intro x hx_ball; dsimp only
  set f : M → ℝ := fun y ↦ Real.log (u y)
  set n : ℝ := (Module.finrank ℝ E : ℝ)
  have hn_pos : 0 < n := (by dsimp [n]; exact_mod_cast hdim1)
  have hn1 : 0 ≤ n - 1 := sub_nonneg.mpr (by dsimp [n]; exact_mod_cast hdim1)
  have _ := maConst₁_pos; have _ := maConst₂_pos
  set G₂ : M → ℝ := fun y ↦ ‖mgradient I f y‖ ^ 2 - 2 * a * f y
  refine (show ‖mgradient I f x‖ ^ 2 - a * max (f x) (2 * f x) ≤ G₂ x by
    have _ := mul_le_mul_of_nonneg_left (le_max_right (f x) (2 * f x)) ha.le
    dsimp [G₂]; linarith).trans ?_
  have hf_sm_ball : ∀ y ∈ Metric.ball p (2 * R), ContMDiffAt I 𝓘(ℝ) ∞ f y := fun y hy ↦
    (log_laplaceBeltrami_at (hu_pos y hy) (hu_sm y hy)).1
  have hG₂_sm_ball : ∀ y ∈ Metric.ball p (2 * R), ContMDiffAt I 𝓘(ℝ) ∞ G₂ y := fun y hy ↦ by
    have hgrad := contMDiffAt_mgradient (n := ∞) (hf_sm_ball y hy)
    have h1 := ContMDiffAt.inner_bundle (IB := I) (F := E)
      (E := fun z : M ↦ TangentSpace I z) (b := id) hgrad hgrad
    exact (by simpa only [real_inner_self_eq_norm_sq] using h1 :
      ContMDiffAt I 𝓘(ℝ) ∞ (fun z ↦ ‖mgradient I f z‖ ^ 2) y).sub
      (contMDiffAt_const.mul (hf_sm_ball y hy))
  have hf_pde : ∀ y ∈ Metric.ball p (2 * R),
      laplaceBeltrami I f y = -‖mgradient I f y‖ ^ 2 + a * f y := fun y hy ↦ by
    have hlap := (log_laplaceBeltrami_at (hu_pos y hy) (hu_sm y hy)).2
    have hdiv : laplaceBeltrami I u y / u y = a * f y := by
      rw [div_eq_iff (hu_pos y hy).ne']; linarith [hu_eq y hy]
    change laplaceBeltrami I f y = _ at hlap; linarith
  let ψ : M → ℝ := fun y ↦ radialCutoff (2 * R) (dist p y)
  let H : M → ℝ := fun y ↦ ψ y * G₂ y
  have hProper : ProperSpace M :=
    ((tfae_expDomain_eq_univ (I := I) p).out 3 2).mp (inferInstance : CompleteSpace M)
  have hG₂_cont : ContinuousOn G₂ (Metric.closedBall p (3 * R / 2)) := fun y hy ↦
    (hG₂_sm_ball y (Metric.mem_ball.mpr (by
      linarith [Metric.mem_closedBall.mp hy]))).continuousAt.continuousWithinAt
  have hψ_cont : Continuous ψ :=
    (radialCutoff_contDiff (2 * R)).continuous.comp (continuous_const.dist continuous_id)
  have hx_mem : x ∈ Metric.closedBall p (3 * R / 2) := by
    rw [Metric.mem_ball] at hx_ball; rw [Metric.mem_closedBall]; linarith
  obtain ⟨x₁, hx₁_mem, hx₁_max⟩ := (isCompact_closedBall p (3 * R / 2)).exists_isMaxOn
    ⟨x, hx_mem⟩ (hψ_cont.continuousOn.mul hG₂_cont)
  have hψx : ψ x = 1 := by
    rw [Metric.mem_ball, dist_comm] at hx_ball
    exact radialCutoff_eq_one (by positivity) (by linarith)
  refine le_trans (by calc G₂ x = ψ x * G₂ x := by rw [hψx, one_mul]
      _ ≤ H x₁ := hx₁_max hx_mem) ?_
  by_cases hbase : H x₁ ≤ 2 * n * (|a| + K)
  · linarith [show 0 ≤ n * ((n + 2) * maConst₁ ^ 2 + (n - 1) * maConst₁ ^ 2 *
      (1 + R * Real.sqrt K) + maConst₂) / R ^ 2 by positivity]
  · push Not at hbase
    set ψ₁ : ℝ := ψ x₁; set G : ℝ := G₂ x₁
    have h2n_pos : 0 < 2 * n * (|a| + K) := by have : 0 < |a| := abs_pos.mpr ha.ne'; positivity
    have hH_pos : 0 < ψ₁ * G := h2n_pos.trans hbase
    have hψ₁_nn : 0 ≤ ψ₁ := radialCutoff_nonneg _ _; have hψ₁_le1 : ψ₁ ≤ 1 :=
      radialCutoff_le_one _ _
    have hψ₁_pos : 0 < ψ₁ := lt_of_le_of_ne hψ₁_nn fun h ↦ by
      rw [← h, zero_mul] at hH_pos; exact lt_irrefl _ hH_pos
    have hG₁_pos : 0 < G := lt_of_not_ge fun hle ↦
      absurd (mul_nonpos_of_nonneg_of_nonpos hψ₁_nn hle) (not_le_of_gt hH_pos)
    have hG₁_gt : 2 * n * (|a| + K) < G := by
      linarith [mul_le_of_le_one_left hG₁_pos.le hψ₁_le1, show H x₁ = ψ₁ * G from rfl]
    have hx₁_ball : dist p x₁ < 3 * R / 2 := by
      by_contra hge; push Not at hge
      have h0 : ψ₁ = 0 := radialCutoff_eq_zero (by positivity) (by linarith); linarith
    have hx₁_2R : x₁ ∈ Metric.ball p (2 * R) := by rw [Metric.mem_ball, dist_comm]; linarith
    obtain ⟨ψBar, hψBar_sm, hψBar_eq, hψBar_le, hψBar_grad, hψBar_lap⟩ :=
      exists_radialCutoff_barrier hdim1 hR hK hx₁_ball hRic
    have hψBar_eq' : ψBar x₁ = ψ₁ := by simpa only [ψ₁, ψ, dist_comm p x₁] using hψBar_eq
    have hG₂_sm : ContMDiffAt I 𝓘(ℝ) ∞ G₂ x₁ := hG₂_sm_ball x₁ hx₁_2R
    have h_lmax : IsLocalMax (fun y ↦ ψBar y * G₂ y) x₁ := by
      filter_upwards [hψBar_le, Metric.isOpen_ball.mem_nhds
        (by rwa [Metric.mem_ball, dist_comm] : x₁ ∈ Metric.ball p (3 * R / 2)),
        hG₂_sm.continuousAt.eventually (Ioi_mem_nhds hG₁_pos)] with y ⟨_, hyψ⟩ hy_ball hyG
      change ψBar y ≤ ψ y at hyψ
      have h1 : ψBar y * G₂ y ≤ ψ y * G₂ y := mul_le_mul_of_nonneg_right hyψ hyG.le
      rw [hψBar_eq']; exact h1.trans (hx₁_max (Metric.ball_subset_closedBall hy_ball))
    obtain ⟨hgrad_G₂, hlap_ineq, hgrad_ψBar_sq⟩ := barrier_max_ineqs hd hψBar_sm hG₂_sm
      (hψBar_eq'.symm ▸ hψ₁_pos) hG₁_pos
      (by simpa only [ψ₁, ψ, dist_comm p x₁, hψBar_eq'] using hψBar_grad) h_lmax
    rw [hψBar_eq'] at hgrad_G₂ hlap_ineq hgrad_ψBar_sq
    have hf₁_3 : ContMDiffAt I 𝓘(ℝ) 3 f x₁ := (hf_sm_ball x₁ hx₁_2R).of_le (by simp)
    have hf₁_2 : ContMDiffAt I 𝓘(ℝ) 2 f x₁ := (hf_sm_ball x₁ hx₁_2R).of_le (by simp)
    have hnsq_2 : ContMDiffAt I 𝓘(ℝ) 2 (fun y ↦ ‖mgradient I f y‖ ^ 2) x₁ := by
      have hgrad_2 := contMDiffAt_mgradient (n := 2) hf₁_3
      have h1 := ContMDiffAt.inner_bundle (IB := I) (F := E)
        (E := fun y : M ↦ TangentSpace I y) (b := id) hgrad_2 hgrad_2
      simpa only [real_inner_self_eq_norm_sq] using h1
    have hlap_G₂_split : laplaceBeltrami I G₂ x₁ =
        laplaceBeltrami I (fun y ↦ ‖mgradient I f y‖ ^ 2) x₁ -
          2 * a * laplaceBeltrami I f x₁ := by
      have hG₂_eq : (fun y ↦ ‖mgradient I f y‖ ^ 2) + (-(2 * a)) • f = G₂ := by
        ext y; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, G₂]; ring
      have h := laplaceBeltrami_add_smul_of_contMDiffAt hd hnsq_2 hf₁_2 (-(2 * a))
      rw [hG₂_eq] at h; linarith
    have hboch := laplaceBeltrami_norm_sq_mgradient_of_contMDiffAt_three
      (by simp [ModelWithCorners.Boundaryless.boundary_eq_empty]) hf₁_3
      (stdOrthonormalBasis ℝ (TangentSpace I x₁))
    have hΔf_ev : laplaceBeltrami I f =ᶠ[𝓝 x₁] fun y ↦ -G₂ y - a * f y :=
      Filter.Eventually.mono (Metric.isOpen_ball.mem_nhds hx₁_2R) fun y hy ↦ by
        rw [hf_pde y hy]; dsimp only [G₂]; ring
    have hgrad_Δf : mgradient I (laplaceBeltrami I f) x₁ =
        -mgradient I G₂ x₁ - a • mgradient I f x₁ := by
      rw [mgradient_eq_of_eventuallyEq hΔf_ev]
      have h1 := mgradient_sub_at (f := -G₂) (g := a • f)
        (hG₂_sm.mdifferentiableAt (by simp)).neg
        ((contMDiffAt_const.mul hf₁_2).mdifferentiableAt (by simp))
      rw [show (fun y ↦ -G₂ y - a * f y) = (-G₂) - a • f from rfl, h1, mgradient_neg,
        congrFun (mgradient_smul a) x₁, Pi.smul_apply]
    set t : ℝ := ‖mgradient I f x₁‖ ^ 2; set L : ℝ := laplaceBeltrami I ψBar x₁
    set ΔG₂ : ℝ := laplaceBeltrami I G₂ x₁; set gnormψ : ℝ := ‖mgradient I ψBar x₁‖
    set ip : ℝ := inner ℝ (mgradient I G₂ x₁) (mgradient I f x₁)
    set H_sum : ℝ := ∑ i, ∑ j, hessian I f x₁ (stdOrthonormalBasis ℝ (TangentSpace I x₁) i)
      (stdOrthonormalBasis ℝ (TangentSpace I x₁) j) ^ 2
    set Ric_val : ℝ := (leviCivitaConnection I M).ricciTensor x₁
      (mgradient I f x₁) (mgradient I f x₁)
    have hΔf_val : laplaceBeltrami I f x₁ = -(G + t) / 2 := by
      have hp : laplaceBeltrami I f x₁ = -t + a * f x₁ := hf_pde x₁ hx₁_2R
      have hGdef : G = t - 2 * a * f x₁ := rfl; linarith
    have hhess_2 : (G + t) ^ 2 / (2 * n) ≤ 2 * H_sum := by
      have hcs := (div_le_iff₀' hn_pos).mpr (laplaceBeltrami_sq_le_finrank_mul_sum_hessian_sq f x₁
        (stdOrthonormalBasis ℝ (TangentSpace I x₁)))
      rw [show (G + t) ^ 2 / (2 * n) = 2 * ((-(G + t) / 2) ^ 2 / n) by field_simp [hn_pos.ne'],
        ← hΔf_val]; linarith [hcs]
    have hΔG₂_lb : (G + t) ^ 2 / (2 * n) - 2 * K * t - a * (t - G) - 2 * ip ≤ ΔG₂ := by
      have hboch2 : laplaceBeltrami I (fun y ↦ ‖mgradient I f y‖ ^ 2) x₁ = 2 * H_sum +
          2 * inner ℝ (mgradient I (laplaceBeltrami I f) x₁) (mgradient I f x₁) +
          2 * Ric_val := (by linarith [hboch])
      have hgrad_ip : 2 * inner ℝ (mgradient I (laplaceBeltrami I f) x₁) (mgradient I f x₁) =
          -2 * ip - 2 * a * t := by
        rw [hgrad_Δf, inner_sub_left, inner_neg_left, real_inner_smul_left,
          real_inner_self_eq_norm_sq]; change 2 * (-ip - a * t) = _; ring
      rw [hlap_G₂_split, hboch2, hgrad_ip]
      linarith [hhess_2, hRic x₁ hx₁_2R (mgradient I f x₁),
        show -2 * a * laplaceBeltrami I f x₁ = 2 * a * t - a * (t - G) by rw [hΔf_val]; ring]
    have h_abs_ip : 2 * ψ₁ ^ 2 * ip ≤ ψ₁ ^ 2 * G * t / n + n * G * gnormψ ^ 2 := by
      have hip_eq : -2 * ψ₁ ^ 2 * ip =
          2 * (ψ₁ * G) * inner ℝ (mgradient I ψBar x₁) (mgradient I f x₁) := by
        dsimp only [ip]; rw [hgrad_G₂, real_inner_smul_left]; field_simp [hψ₁_pos.ne']; ring
      have hle := (neg_le_abs _).trans (abs_two_mul_inner_le (mul_pos hψ₁_pos hG₁_pos).le
        (div_pos (mul_pos (sq_pos_of_pos hψ₁_pos) hG₁_pos) hn_pos)
        (by field_simp [hn_pos.ne'] : (ψ₁ ^ 2 * G / n) * (n * G) = (ψ₁ * G) ^ 2)
        (mgradient I ψBar x₁) (mgradient I f x₁))
      rw [← hip_eq, show -(-2 * ψ₁ ^ 2 * ip) = 2 * ψ₁ ^ 2 * ip by ring] at hle
      change _ ≤ ψ₁ ^ 2 * G / n * t + n * G * gnormψ ^ 2 at hle
      linarith [hle, div_mul_eq_mul_div (ψ₁ ^ 2 * G) n t]
    exact theorem_A_algebra hn_pos hn1 hR hK ha hψ₁_pos hψ₁_le1 hG₁_gt rfl
      hlap_ineq hΔG₂_lb h_abs_ip hgrad_ψBar_sq (by simpa only [L, dist_comm p x₁] using hψBar_lap)

end TheoremA

/-! ### 3. Yang's (2008) local gradient estimate (Theorem B, Eq. (1.6)) and Remark 1.3(i) -/

section TheoremB

/-- Uniform positive constant `ε = max (2 * radialDerivConst) 1` in Theorem B (Eq. (1.6)). -/
def yangEps : ℝ := max (2 * radialDerivConst) 1

theorem yangEps_def : yangEps = max (2 * radialDerivConst) 1 := by rw [yangEps]

theorem yangEps_pos : 0 < yangEps := by rw [yangEps_def]; positivity

private lemma one_le_yangEps : 1 ≤ yangEps := by rw [yangEps_def]; exact le_max_right _ _

private lemma two_mul_radialDerivConst_le_yangEps : 2 * radialDerivConst ≤ yangEps := by
  rw [yangEps_def]; exact le_max_left _ _

/-- Uniform positive constant `ν = 4 * radialSecondDerivConst` in Theorem B (Eq. (1.6)). -/
def yangNu : ℝ := 4 * radialSecondDerivConst

theorem yangNu_def : yangNu = 4 * radialSecondDerivConst := by rw [yangNu]

theorem yangNu_pos : 0 < yangNu := by
  have _ := one_lt_radialSecondDerivConst; rw [yangNu_def]; positivity

private lemma theorem_B_algebra {n R K a α δ t₁ ε ψ₁ F₁ p_grad σ C_geom ΔF₀ F' ip L gnormψ : ℝ}
    (hn_ge1 : 1 ≤ n) (hR : 0 < R) (hK : 0 ≤ K) (hα : 1 < α) (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (htε₁_pos : 0 < t₁ - ε) (hψ₁_pos : 0 < ψ₁) (hψ₁_le1 : ψ₁ ≤ 1) (hF₁_pos : 0 < F₁)
    (hp_nn : 0 ≤ p_grad) (hσ_cases : (a < 0 ∧ σ = -a) ∨ (0 < a ∧ σ = a / 2))
    (hC₀_lt : n * α ^ 2 / (2 * δ) * (σ + K / (α - 1)) < F₁)
    (hC_geom : C_geom = 2 * yangEps ^ 2 / R ^ 2 + yangNu / R ^ 2 + σ +
      yangEps ^ 2 / R ^ 2 * (n - 1) * (1 + R * Real.sqrt K) + K / (α - 1) +
      n * α ^ 2 * yangEps ^ 2 / (8 * (1 - δ) * (α - 1) * R ^ 2))
    (htime_F' : -F' ≤ F₁ / (t₁ - ε))
    (hlap_ineq : 0 ≤ -(ψ₁ ^ 2 * ΔF₀) + 2 * F₁ * gnormψ ^ 2 - ψ₁ * F₁ * L)
    (hΔF_lb : 2 * ((α - 1) * p_grad + F₁) ^ 2 / (n * α ^ 2) - 2 * K * p_grad - 2 * ip +
      (1 - α) * a * p_grad + a * F₁ ≤ ΔF₀ - F')
    (h_abs_ip : 2 * ψ₁ ^ 2 * ip ≤
      ψ₁ ^ 2 * (8 * (1 - δ) * (α - 1) * F₁ * p_grad / (n * α ^ 2)) +
      n * α ^ 2 * F₁ / (8 * (1 - δ) * (α - 1)) * gnormψ ^ 2)
    (hgrad_sq : gnormψ ^ 2 ≤ (2 * radialDerivConst / R) ^ 2 * ψ₁)
    (hL : -L ≤ 2 * radialDerivConst / R ^ 2 * (n - 1) * (1 + R * Real.sqrt K) +
      4 * radialSecondDerivConst / R ^ 2) :
    (t₁ - ε) * (ψ₁ * F₁) ≤ n * α ^ 2 / (2 * δ) + (t₁ - ε) * (n * α ^ 2 / (2 * δ) * C_geom) := by
  set X : ℝ := α - 1
  have hX_pos : 0 < X := sub_pos.mpr hα; have hα_pos : 0 < α := by linarith
  have h1δ_pos : 0 < 1 - δ := sub_pos.mpr hδ₁; have hn_pos : 0 < n := by linarith
  have hn1 : 0 ≤ n - 1 := by linarith
  have _ := yangEps_pos; have hye_ge1 : 1 ≤ yangEps := one_le_yangEps; have _ := yangNu_pos
  have hσ_pos : 0 < σ := by rcases hσ_cases with ⟨_, hσ⟩ | ⟨_, hσ⟩ <;> rw [hσ] <;> linarith
  have h_delta_part : 2 * δ * F₁ ^ 2 / (n * α ^ 2) - σ * F₁ ≤
      2 * δ * (X * p_grad + F₁) ^ 2 / (n * α ^ 2) - 2 * K * p_grad +
        (1 - α) * a * p_grad + a * F₁ := by
    have hsq_exp : 2 * δ * F₁ ^ 2 / (n * α ^ 2) + 4 * δ * X * F₁ / (n * α ^ 2) * p_grad ≤
        2 * δ * (X * p_grad + F₁) ^ 2 / (n * α ^ 2) := by
      linarith [show (0 : ℝ) ≤ 2 * δ * X ^ 2 * p_grad ^ 2 / (n * α ^ 2) by positivity,
        show 2 * δ * (X * p_grad + F₁) ^ 2 / (n * α ^ 2) -
          (2 * δ * F₁ ^ 2 / (n * α ^ 2) + 4 * δ * X * F₁ / (n * α ^ 2) * p_grad) =
          2 * δ * X ^ 2 * p_grad ^ 2 / (n * α ^ 2) by
            field_simp [hn_pos.ne', hα_pos.ne']; ring]
    have hp_coeff : 0 ≤ (4 * δ * X * F₁ / (n * α ^ 2) - 2 * K - X * a) * p_grad := by
      refine mul_nonneg ?_ hp_nn
      rcases hσ_cases with ⟨ha_neg, hσ⟩ | ⟨_, hσ⟩
      · have hC_K : n * α ^ 2 / (2 * δ) * (K / X) < F₁ :=
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hσ_pos.le) (by positivity)).trans_lt
            (by simpa only [X] using hC₀_lt)
        have h1 := mul_lt_mul_of_pos_right hC_K (by positivity : 0 < 2 * δ * X)
        have h1' : (n * α ^ 2 / (2 * δ) * (K / X)) * (2 * δ * X) = K * (n * α ^ 2) := by
          field_simp [hδ₀.ne', hX_pos.ne']
        have hmul : 2 * K < 4 * δ * X * F₁ / (n * α ^ 2) := by
          rw [lt_div_iff₀ (by positivity)]; linarith [h1, h1']
        linarith [mul_neg_of_pos_of_neg hX_pos ha_neg]
      · have hC_aK : n * α ^ 2 / (2 * δ) * (a / 2 + K / X) < F₁ := by
          simpa only [hσ, X] using hC₀_lt
        have h1 := mul_lt_mul_of_pos_right hC_aK (by positivity : 0 < 2 * δ * X)
        have h1' : (n * α ^ 2 / (2 * δ) * (a / 2 + K / X)) * (2 * δ * X) =
            (a / 2 * X + K) * (n * α ^ 2) := by field_simp [hδ₀.ne', hX_pos.ne']
        have h2 : (X * a + 2 * K) * (n * α ^ 2) < 4 * δ * X * F₁ := by linarith [h1, h1']
        rw [← lt_div_iff₀ (by positivity)] at h2; linarith
    have ha_F : -σ * F₁ ≤ a * F₁ := by
      rcases hσ_cases with ⟨_, hσ⟩ | ⟨ha_pos, hσ⟩
      · rw [hσ]; linarith
      · rw [hσ]; linarith [mul_pos ha_pos hF₁_pos]
    linarith [show (1 - α) * a * p_grad = -(X * a) * p_grad by dsimp only [X]; ring]
  have h_one_minus_delta : 8 * (1 - δ) * X * F₁ * p_grad / (n * α ^ 2) ≤
      2 * (1 - δ) * (X * p_grad + F₁) ^ 2 / (n * α ^ 2) := by
    linarith [show (0 : ℝ) ≤ 2 * (1 - δ) * (X * p_grad - F₁) ^ 2 / (n * α ^ 2) by positivity,
      show 2 * (1 - δ) * (X * p_grad + F₁) ^ 2 / (n * α ^ 2) -
        8 * (1 - δ) * X * F₁ * p_grad / (n * α ^ 2) =
        2 * (1 - δ) * (X * p_grad - F₁) ^ 2 / (n * α ^ 2) by
          field_simp [hn_pos.ne', hα_pos.ne']; ring]
  have hgrad_bd : gnormψ ^ 2 ≤ (yangEps / R) ^ 2 * ψ₁ := by
    have hrc_nn : 0 ≤ 2 * radialDerivConst / R :=
      div_nonneg (mul_nonneg zero_le_two (zero_le_one.trans one_le_radialDerivConst)) hR.le
    exact hgrad_sq.trans (mul_le_mul_of_nonneg_right
      (by gcongr; exact two_mul_radialDerivConst_le_yangEps) hψ₁_pos.le)
  have h_inv_C : n * α ^ 2 * F₁ / (8 * (1 - δ) * X) * gnormψ ^ 2 ≤
      n * α ^ 2 * yangEps ^ 2 / (8 * (1 - δ) * X * R ^ 2) * (ψ₁ * F₁) :=
    (mul_le_mul_of_nonneg_left hgrad_bd
      (by positivity : 0 ≤ n * α ^ 2 * F₁ / (8 * (1 - δ) * X))).trans_eq
      (by field_simp [h1δ_pos.ne', hX_pos.ne', hR.ne'])
  have hψ_sq_le : ψ₁ ^ 2 ≤ ψ₁ := by rw [sq]; exact mul_le_of_le_one_left hψ₁_pos.le hψ₁_le1
  have hLHS_lb : 2 * δ * (ψ₁ * F₁) ^ 2 / (n * α ^ 2) - σ * (ψ₁ * F₁) -
      n * α ^ 2 * yangEps ^ 2 / (8 * (1 - δ) * (α - 1) * R ^ 2) * (ψ₁ * F₁) ≤
      ψ₁ ^ 2 * (ΔF₀ - F') := by
    have hσ_sub : -(σ * (ψ₁ * F₁)) ≤ ψ₁ ^ 2 * (-σ * F₁) := by
      rw [show ψ₁ ^ 2 * (-σ * F₁) = -(σ * (ψ₁ ^ 2 * F₁)) by ring, neg_le_neg_iff]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hψ_sq_le hF₁_pos.le) hσ_pos.le
    have hsplit : 2 * (X * p_grad + F₁) ^ 2 / (n * α ^ 2) =
        2 * δ * (X * p_grad + F₁) ^ 2 / (n * α ^ 2) +
          2 * (1 - δ) * (X * p_grad + F₁) ^ 2 / (n * α ^ 2) := by ring
    have h1 := mul_le_mul_of_nonneg_left
      (by linarith [h_delta_part, h_one_minus_delta, hsplit] :
        2 * δ * F₁ ^ 2 / (n * α ^ 2) - σ * F₁ + 8 * (1 - δ) * X * F₁ * p_grad / (n * α ^ 2) ≤
          2 * (X * p_grad + F₁) ^ 2 / (n * α ^ 2) - 2 * K * p_grad +
            (1 - α) * a * p_grad + a * F₁) (sq_nonneg ψ₁)
    dsimp only [X] at h1 h_inv_C
    linarith [h_abs_ip, h_inv_C, mul_le_mul_of_nonneg_left hΔF_lb (sq_nonneg ψ₁),
      show ψ₁ ^ 2 * (2 * δ * F₁ ^ 2 / (n * α ^ 2)) = 2 * δ * (ψ₁ * F₁) ^ 2 / (n * α ^ 2) by ring]
  have hRHS_ub : ψ₁ ^ 2 * (ΔF₀ - F') ≤
      (ψ₁ * F₁) * (1 / (t₁ - ε) + 2 * yangEps ^ 2 / R ^ 2 + yangNu / R ^ 2 +
        yangEps ^ 2 / R ^ 2 * (n - 1) * (1 + R * Real.sqrt K)) := by
    have h_dt : ψ₁ ^ 2 * (-F') ≤ (ψ₁ * F₁) * (1 / (t₁ - ε)) :=
      ((mul_le_mul_of_nonneg_left htime_F' (sq_nonneg ψ₁)).trans_eq (by ring)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hψ_sq_le hF₁_pos.le)
          (by positivity : 0 ≤ 1 / (t₁ - ε)))
    have h_grad2 : 2 * F₁ * gnormψ ^ 2 ≤ (ψ₁ * F₁) * (2 * yangEps ^ 2 / R ^ 2) :=
      (mul_le_mul_of_nonneg_left hgrad_bd (by positivity : 0 ≤ 2 * F₁)).trans_eq (by ring)
    have h_lap_bd : -L ≤
        yangNu / R ^ 2 + yangEps ^ 2 / R ^ 2 * (n - 1) * (1 + R * Real.sqrt K) := by
      have h2 : 2 * radialDerivConst ≤ yangEps ^ 2 := two_mul_radialDerivConst_le_yangEps.trans
        (by rw [sq]; exact le_mul_of_one_le_left (by positivity) hye_ge1)
      have h3 : 2 * radialDerivConst / R ^ 2 * (n - 1) * (1 + R * Real.sqrt K) ≤
          yangEps ^ 2 / R ^ 2 * (n - 1) * (1 + R * Real.sqrt K) := by gcongr
      rw [yangNu_def]; linarith
    linarith [(mul_le_mul_of_nonneg_right h_lap_bd (mul_pos hψ₁_pos hF₁_pos).le).trans_eq
      (mul_comm _ _)]
  have h_div_step : ψ₁ * F₁ ≤ n * α ^ 2 / (2 * δ) * (1 / (t₁ - ε) + C_geom) := by
    have h1 : 2 * δ * (ψ₁ * F₁) ^ 2 / (n * α ^ 2) ≤ (ψ₁ * F₁) * (1 / (t₁ - ε) + C_geom) := by
      rw [hC_geom]; dsimp only [X] at *
      linarith [mul_nonneg (mul_pos hψ₁_pos hF₁_pos).le (div_nonneg hK hX_pos.le)]
    have h2 := mul_le_mul_of_nonneg_left h1
      (by positivity : 0 ≤ n * α ^ 2 / (2 * δ * (ψ₁ * F₁)))
    rw [show n * α ^ 2 / (2 * δ * (ψ₁ * F₁)) * (2 * δ * (ψ₁ * F₁) ^ 2 / (n * α ^ 2)) = ψ₁ * F₁ by
        field_simp [hn_pos.ne', hα_pos.ne', hδ₀.ne', hψ₁_pos.ne', hF₁_pos.ne'],
      show n * α ^ 2 / (2 * δ * (ψ₁ * F₁)) * ((ψ₁ * F₁) * (1 / (t₁ - ε) + C_geom)) =
          n * α ^ 2 / (2 * δ) * (1 / (t₁ - ε) + C_geom) by
        field_simp [hψ₁_pos.ne', hF₁_pos.ne']] at h2
    exact h2
  linarith [mul_le_mul_of_nonneg_left h_div_step htε₁_pos.le,
    show (t₁ - ε) * (n * α ^ 2 / (2 * δ) * (1 / (t₁ - ε) + C_geom)) =
      n * α ^ 2 / (2 * δ) + (t₁ - ε) * (n * α ^ 2 / (2 * δ) * C_geom) by
        field_simp [htε₁_pos.ne']]

/-- **Theorem B (Yang 2008, Theorem 1.1; Eq. (1.6), label: `Yang`, `main.tex:139-156`).**
On a complete boundaryless Riemannian manifold `(M, g)` with `Ric ≥ -K` on `B(p, 2R)`
(`R > 0`, `K ≥ 0`), any positive smooth solution `u` to `u_t = Δ u - a u log u - b u` on
`M × (0, ∞)` (`a ≠ 0`) satisfies Yang's localized gradient estimate on `B(p, R) × (0, ∞)` for
every `α > 1` and `0 < δ < 1`. -/
theorem theorem_B_yang2008
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] [CompleteSpace M]
    {p : M} {R K a b α δ : ℝ}
    (hR : 0 < R) (hK : 0 ≤ K) (ha : a ≠ 0) (hα : 1 < α) (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hRic : ∀ x ∈ Metric.ball p (2 * R), ∀ v : TangentSpace I x,
      -K * ‖v‖ ^ 2 ≤ (leviCivitaConnection I M).ricciTensor x v v)
    {u : M → ℝ → ℝ}
    (hu_pos : ∀ x : M, ∀ t ∈ Set.Ioi (0 : ℝ), 0 < u x t)
    (hu_sm : ∀ x : M, ∀ t ∈ Set.Ioi (0 : ℝ),
      ContMDiffAt (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (uncurry u) (x, t))
    (hu_eq : ∀ x : M, ∀ t ∈ Set.Ioi (0 : ℝ),
      deriv (fun s ↦ u x s) t =
        laplaceBeltrami I (fun y ↦ u y t) x - a * u x t * Real.log (u x t) - b * u x t) :
    ∀ x ∈ Metric.ball p R, ∀ t > (0 : ℝ),
      let f := fun y s ↦ Real.log (u y s)
      let σ := if 0 < a then a / 2 else -a
      let n := (Module.finrank ℝ E : ℝ)
      ‖mgradient I (fun y ↦ f y t) x‖ ^ 2 - α * a * f x t - α * b -
          α * deriv (fun s ↦ f x s) t ≤
        n * α ^ 2 / (2 * δ * t) +
          n * α ^ 2 / (2 * δ) *
            (2 * yangEps ^ 2 / R ^ 2 + yangNu / R ^ 2 + σ +
              yangEps ^ 2 / R ^ 2 * (n - 1) * (1 + R * Real.sqrt K) +
              K / (α - 1) +
              n * α ^ 2 * yangEps ^ 2 / (8 * (1 - δ) * (α - 1) * R ^ 2)) := by
  let _ : IsManifold I (∞ + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold I ((2 : ℕ∞ω) + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  intro x₀ hx₀ T₀ hT₀; dsimp only
  set f : M → ℝ → ℝ := fun y s ↦ Real.log (u y s)
  set σ : ℝ := if 0 < a then a / 2 else -a
  set n : ℝ := (Module.finrank ℝ E : ℝ)
  have hσ_cases : (a < 0 ∧ σ = -a) ∨ (0 < a ∧ σ = a / 2) := by
    rcases lt_or_gt_of_ne ha with ha_neg | ha_pos
    · exact Or.inl ⟨ha_neg, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr ha_neg.le)⟩
    · exact Or.inr ⟨ha_pos, ite_eq_left_iff.mpr fun h ↦ absurd ha_pos h⟩
  have hσ_pos : 0 < σ := by rcases hσ_cases with ⟨_, hσ⟩ | ⟨_, hσ⟩ <;> rw [hσ] <;> linarith
  have hf_sm : ∀ y : M, ∀ s ∈ Set.Ioi (0 : ℝ),
      ContMDiffAt (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (uncurry f) (y, s) := fun y s hs ↦
    (Real.contDiffAt_log.mpr (hu_pos y s hs).ne').contMDiffAt.comp (y, s) (hu_sm y s hs)
  have hf_time_eq : ∀ y : M, ∀ s ∈ Set.Ioi (0 : ℝ),
      deriv (fun r ↦ f y r) s = deriv (fun r ↦ u y r) s / u y s := fun y s hs ↦ by
    have hu_t := hasDerivAt_slice_time (by simp) (hu_sm y s hs)
    dsimp only [f]
    exact ((Real.hasDerivAt_log (hu_pos y s hs).ne').comp s hu_t).deriv.trans (inv_mul_eq_div _ _)
  by_cases hn0 : Module.finrank ℝ E = 0
  · have hgrad0 := mgradient_eq_zero_of_finrank_eq_zero (I := I) hn0 (fun y ↦ f y T₀) x₀
    have hlap0 := laplaceBeltrami_eq_zero_of_finrank_eq_zero (I := I) hn0 (fun y ↦ u y T₀) x₀
    have hft : deriv (fun s ↦ f x₀ s) T₀ = -a * f x₀ T₀ - b := by
      rw [hf_time_eq x₀ T₀ hT₀, hu_eq x₀ T₀ hT₀, hlap0]
      change (0 - a * u x₀ T₀ * f x₀ T₀ - b * u x₀ T₀) / u x₀ T₀ = _
      field_simp [(hu_pos x₀ T₀ hT₀).ne']; ring
    rw [hgrad0, norm_zero, zero_pow two_ne_zero, hft, show n = 0 from by simp [n, hn0]]
    change 0 - α * a * f x₀ T₀ - α * b - α * (-a * f x₀ T₀ - b) ≤ _
    rw [show 0 - α * a * f x₀ T₀ - α * b - α * (-a * f x₀ T₀ - b) = 0 from by ring]; simp
  · have hn_pos_nat : 1 ≤ Module.finrank ℝ E := Nat.pos_of_ne_zero hn0
    obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero hn0
    have hn_ge1 : (1 : ℝ) ≤ n := by dsimp [n]; exact_mod_cast hn_pos_nat
    have hn_pos : 0 < n := (by linarith); have hX_pos : 0 < α - 1 := sub_pos.mpr hα
    have hα_pos : 0 < α := (by linarith); have h1δ_pos : 0 < 1 - δ := sub_pos.mpr hδ₁
    have _ := yangEps_pos; have _ := yangNu_pos
    set F : M → ℝ → ℝ := fun y s ↦
      ‖mgradient I (fun z ↦ f z s) y‖ ^ 2 - α * a * f y s - α * b - α * deriv (fun r ↦ f y r) s
    have hf_pde : ∀ y : M, ∀ s ∈ Set.Ioi (0 : ℝ),
        deriv (fun r ↦ f y r) s =
          laplaceBeltrami I (fun z ↦ f z s) y + ‖mgradient I (fun z ↦ f z s) y‖ ^ 2 -
            a * f y s - b := fun y s hs ↦ by
      have hu_slice : ContMDiff I 𝓘(ℝ) ∞ (fun z ↦ u z s) := fun z ↦
        contMDiffAt_slice_space (hu_sm z s hs)
      have hu_ne : ∀ z, u z s ≠ 0 := fun z ↦ (hu_pos z s hs).ne'
      have hlap := laplaceBeltrami_log (I := I) (hu_slice.of_le (by simp)) hu_ne y
      have hg := mgradient_log ((hu_slice y).mdifferentiableAt (by simp))
      have hnorm : ‖mgradient I (fun z ↦ f z s) y‖ ^ 2 =
          ‖mgradient I (fun z ↦ u z s) y‖ ^ 2 / u y s ^ 2 := by
        change ‖mgradient I (fun z ↦ Real.log (u z s)) y‖ ^ 2 = _
        rw [hg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow, div_eq_inv_mul]
      change laplaceBeltrami I (fun z ↦ f z s) y = _ at hlap
      rw [hf_time_eq y s hs, hu_eq y s hs, hlap, hnorm]; field_simp [hu_ne y]; ring
    have hF_alt : ∀ y : M, ∀ s ∈ Set.Ioi (0 : ℝ),
        F y s = (1 - α) * ‖mgradient I (fun z ↦ f z s) y‖ ^ 2 -
          α * laplaceBeltrami I (fun z ↦ f z s) y := fun y s hs ↦ by
      dsimp only [F]; rw [hf_pde y s hs]; ring
    set C_geom : ℝ := 2 * yangEps ^ 2 / R ^ 2 + yangNu / R ^ 2 + σ +
      yangEps ^ 2 / R ^ 2 * (n - 1) * (1 + R * Real.sqrt K) +
      K / (α - 1) + n * α ^ 2 * yangEps ^ 2 / (8 * (1 - δ) * (α - 1) * R ^ 2)
    have hC_ge : σ + K / (α - 1) ≤ C_geom := by
      have : 0 ≤ n - 1 := by linarith
      dsimp only [C_geom]
      linarith [show 0 ≤ 2 * yangEps ^ 2 / R ^ 2 + yangNu / R ^ 2 +
        yangEps ^ 2 / R ^ 2 * (n - 1) * (1 + R * Real.sqrt K) +
        n * α ^ 2 * yangEps ^ 2 / (8 * (1 - δ) * (α - 1) * R ^ 2) by positivity]
    have h_eps : ∀ ε ∈ Set.Ioo 0 T₀,
        F x₀ T₀ ≤ n * α ^ 2 / (2 * δ * (T₀ - ε)) + n * α ^ 2 / (2 * δ) * C_geom := by
      intro ε ⟨hε_pos, hε_lt⟩
      have hTε_pos : 0 < T₀ - ε := sub_pos.mpr hε_lt
      let ψ : M → ℝ := fun y ↦ radialCutoff (2 * R) (dist p y)
      let G : M × ℝ → ℝ := fun q ↦ (q.2 - ε) * ψ q.1 * F q.1 q.2
      let S : Set (M × ℝ) := Metric.closedBall p (3 * R / 2) ×ˢ Set.Icc ε T₀
      have hS_comp : IsCompact S := by
        simpa only [sub_sub_cancel] using
          isCompact_closedCylinder (I := I) p T₀ (3 * R / 2) (T₀ - ε)
      have hψ_cont : Continuous ψ :=
        (radialCutoff_contDiff (2 * R)).continuous.comp (continuous_const.dist continuous_id)
      have hG_cont : ContinuousOn G S := ((continuous_snd.sub continuous_const).continuousOn.mul
        (hψ_cont.comp continuous_fst).continuousOn).mul
        ((continuousOn_yang_F hd hf_sm).mono fun q hq ↦ ⟨mem_univ _, hε_pos.trans_le hq.2.1⟩)
      have hx₀_mem : (x₀, T₀) ∈ S :=
        ⟨by rw [Metric.mem_ball] at hx₀; rw [Metric.mem_closedBall]; linarith, ⟨hε_lt.le, le_rfl⟩⟩
      obtain ⟨⟨x₁, t₁⟩, hx₁_mem, hx₁_max⟩ := hS_comp.exists_isMaxOn ⟨(x₀, T₀), hx₀_mem⟩ hG_cont
      have hψ₀ : ψ x₀ = 1 := radialCutoff_eq_one (by positivity)
        (by rw [Metric.mem_ball, dist_comm] at hx₀; linarith)
      have hG₀_le : (T₀ - ε) * F x₀ T₀ ≤ G (x₁, t₁) :=
        (show (T₀ - ε) * F x₀ T₀ = G (x₀, T₀) by dsimp [G]; rw [hψ₀, mul_one]).trans_le
          (hx₁_max hx₀_mem)
      set C₀ : ℝ := n * α ^ 2 / (2 * δ) * (σ + K / (α - 1))
      have hC₀_pos : 0 < C₀ := by positivity
      by_cases hcase : G (x₁, t₁) ≤ (T₀ - ε) * C₀
      · have hF₀_le_C₀ : F x₀ T₀ ≤ C₀ := le_of_mul_le_mul_left (hG₀_le.trans hcase) hTε_pos
        linarith [mul_le_mul_of_nonneg_left hC_ge (by positivity : 0 ≤ n * α ^ 2 / (2 * δ)),
          (by positivity : 0 ≤ n * α ^ 2 / (2 * δ * (T₀ - ε)))]
      · push Not at hcase
        set ψ₁ : ℝ := ψ x₁; set F₁ : ℝ := F x₁ t₁
        have hG₁_pos : 0 < G (x₁, t₁) := (mul_pos hTε_pos hC₀_pos).trans hcase
        have ht₁_gt_ε : ε < t₁ := lt_of_le_of_ne hx₁_mem.2.1 fun h ↦ by
          dsimp [G] at hG₁_pos; rw [← h, sub_self, zero_mul, zero_mul] at hG₁_pos; linarith
        have ht₁_le : t₁ ≤ T₀ := hx₁_mem.2.2; have ht₁_pos : 0 < t₁ := hε_pos.trans ht₁_gt_ε
        have hψ₁_nn : 0 ≤ ψ₁ := radialCutoff_nonneg _ _; have hψ₁_le1 : ψ₁ ≤ 1 :=
          radialCutoff_le_one _ _
        have hψ₁_pos : 0 < ψ₁ := lt_of_le_of_ne hψ₁_nn fun h ↦ by
          have : G (x₁, t₁) = 0 := by change (t₁ - ε) * ψ₁ * F₁ = 0; rw [← h, mul_zero, zero_mul]
          linarith
        have htε₁_pos : 0 < t₁ - ε := sub_pos.mpr ht₁_gt_ε
        have hF₁_pos : 0 < F₁ := lt_of_not_ge fun hle ↦
          absurd (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg htε₁_pos.le hψ₁_nn) hle)
            (not_le_of_gt hG₁_pos)
        have hF₁_gt_C₀ : C₀ < F₁ := lt_of_mul_lt_mul_left (hcase.trans_le
          (mul_le_mul_of_nonneg_right (by
            linarith [mul_le_of_le_one_right htε₁_pos.le hψ₁_le1] : (t₁ - ε) * ψ₁ ≤ T₀ - ε)
            hF₁_pos.le)) hTε_pos.le
        have hx₁_ball : dist p x₁ < 3 * R / 2 := by
          by_contra hge; push Not at hge
          have h0 : ψ₁ = 0 := radialCutoff_eq_zero (by positivity) (by linarith); linarith
        have hx₁_2R : x₁ ∈ Metric.ball p (2 * R) := by rw [Metric.mem_ball, dist_comm]; linarith
        obtain ⟨ψBar, hψBar_sm, hψBar_eq, hψBar_le, hψBar_grad, hψBar_lap⟩ :=
          exists_radialCutoff_barrier hn_pos_nat hR hK hx₁_ball hRic
        have hψBar_eq' : ψBar x₁ = ψ₁ := by simpa only [ψ₁, ψ, dist_comm p x₁] using hψBar_eq
        let f₀ : M → ℝ := fun z ↦ f z t₁
        let ft₀ : M → ℝ := fun z ↦ deriv (fun r ↦ f z r) t₁
        let F₀ : M → ℝ := fun z ↦ F z t₁
        let nsq₀ : M → ℝ := fun z ↦ ‖mgradient I f₀ z‖ ^ 2
        have hf₀_sm : ContMDiff I 𝓘(ℝ) ∞ f₀ := fun z ↦
          contMDiffAt_slice_space (hf_sm z t₁ ht₁_pos)
        have hft₀_sm : ContMDiff I 𝓘(ℝ) ∞ ft₀ := fun z ↦ contMDiffAt_deriv_of_contMDiffAt_uncurry
          (contMDiffAt_flip_of_uncurry (hf_sm z t₁ ht₁_pos)) (by simp)
        have hnsq₀_sm : ContMDiff I 𝓘(ℝ) ∞ nsq₀ := contMDiff_norm_sq_mgradient (n := ∞) hf₀_sm
        have hF₀_sm : ContMDiff I 𝓘(ℝ) ∞ F₀ := ((hnsq₀_sm.sub
          (contMDiff_const.mul hf₀_sm)).sub contMDiff_const).sub (contMDiff_const.mul hft₀_sm)
        have h_lmax_space : IsLocalMax (fun y ↦ ψBar y * F₀ y) x₁ := by
          filter_upwards [hψBar_le, Metric.isOpen_ball.mem_nhds
            (by rwa [Metric.mem_ball, dist_comm] : x₁ ∈ Metric.ball p (3 * R / 2)),
            (hF₀_sm x₁).continuousAt.eventually (Ioi_mem_nhds hF₁_pos)] with y ⟨_, hyψ⟩ hy_b hyF
          change ψBar y ≤ ψ y at hyψ
          have hm : G (y, t₁) ≤ G (x₁, t₁) :=
            hx₁_max ⟨Metric.ball_subset_closedBall hy_b, hx₁_mem.2⟩
          dsimp only [G, F₀, ψ₁, F₁] at hm; rw [mul_assoc, mul_assoc] at hm; rw [hψBar_eq']
          exact (mul_le_mul_of_nonneg_right hyψ hyF.le).trans (le_of_mul_le_mul_left hm htε₁_pos)
        obtain ⟨hgrad_F, hlap_ineq, hgrad_ψBar_sq⟩ := barrier_max_ineqs hd hψBar_sm (hF₀_sm x₁)
          (hψBar_eq'.symm ▸ hψ₁_pos) hF₁_pos
          (by simpa only [ψ₁, ψ, dist_comm p x₁, hψBar_eq'] using hψBar_grad) h_lmax_space
        rw [hψBar_eq'] at hgrad_F hlap_ineq hgrad_ψBar_sq
        set F' : ℝ := (1 - α) * (2 * inner ℝ (mgradient I f₀ x₁) (mgradient I ft₀ x₁)) -
          α * laplaceBeltrami I ft₀ x₁
        have hd_F : HasDerivAt (fun s ↦ F x₁ s) F' t₁ := by
          have hd_nsq := hasDerivAt_norm_sq_mgradient ((hf_sm x₁ t₁ ht₁_pos).of_le (by simp))
          have hd_lap := hasDerivAt_laplaceBeltrami_slice hd
            ((isOpen_Ioi.eventually_mem ht₁_pos).mono fun s hs ↦ hf_sm x₁ s hs)
          refine ((hd_nsq.const_mul (1 - α)).sub (hd_lap.const_mul α)).congr_of_eventuallyEq ?_
          filter_upwards [isOpen_Ioi.eventually_mem ht₁_pos] with s hs; exact hF_alt x₁ s hs
        have h_lmax_time : IsLocalMaxOn (fun s ↦ G (x₁, s)) (Set.Iic t₁) t₁ :=
          Filter.Eventually.mono (inter_mem_nhdsWithin (Set.Iic t₁)
            (isOpen_Ioo.mem_nhds ⟨ht₁_gt_ε, lt_add_one t₁⟩))
            fun s hs ↦ hx₁_max ⟨hx₁_mem.1, hs.2.1.le, hs.1.trans ht₁_le⟩
        have hd_G : HasDerivAt (fun s ↦ G (x₁, s)) (ψ₁ * F₁ + (t₁ - ε) * ψ₁ * F') t₁ := by
          simpa only [one_mul] using
            (((hasDerivAt_id' t₁).sub_const ε).mul_const ψ₁).fun_mul hd_F
        have htime_F' : -F' ≤ F₁ / (t₁ - ε) := by
          have h1 := h_lmax_time.hasDerivWithinAt_Iic_nonneg hd_G.hasDerivWithinAt
          rw [show ψ₁ * F₁ + (t₁ - ε) * ψ₁ * F' = ψ₁ * (F₁ + (t₁ - ε) * F') by ring] at h1
          rw [le_div_iff₀ htε₁_pos]; linarith [nonneg_of_mul_nonneg_right h1 hψ₁_pos]
        have hlap_F₀ : laplaceBeltrami I F₀ x₁ = laplaceBeltrami I nsq₀ x₁ -
            α * a * laplaceBeltrami I f₀ x₁ - α * laplaceBeltrami I ft₀ x₁ := by
          let G₁ : M → ℝ := fun y ↦ nsq₀ y + (-(α * a)) * f₀ y
          let G₂ : M → ℝ := fun y ↦ α * b + α * ft₀ y
          have hF₀_eq : (fun y ↦ G₁ y - G₂ y) = F₀ := by
            ext y; simp only [G₁, G₂, nsq₀, F₀, F, f₀, ft₀]; ring
          have h1 := laplaceBeltrami_add_smul_of_contMDiffAt hd ((hnsq₀_sm x₁).of_le (by simp))
            ((hf₀_sm x₁).of_le (by simp)) (-(α * a))
          have h2 := laplaceBeltrami_add_smul_of_contMDiffAt hd
            (contMDiffAt_const (c := α * b)) ((hft₀_sm x₁).of_le (by simp)) α
          have hG₁ : ContMDiffAt I 𝓘(ℝ) 2 G₁ x₁ := ((hnsq₀_sm x₁).of_le (by simp)).add
            ((contMDiffAt_const (c := -(α * a))).mul ((hf₀_sm x₁).of_le (by simp)))
          have hG₂ : ContMDiffAt I 𝓘(ℝ) 2 G₂ x₁ := (contMDiffAt_const (c := α * b)).add
            ((contMDiffAt_const (c := α)).mul ((hft₀_sm x₁).of_le (by simp)))
          have h3 := laplaceBeltrami_sub_at (by omega) hG₁ hG₂
          change laplaceBeltrami I (fun y ↦ G₁ y - G₂ y) x₁ =
            laplaceBeltrami I (nsq₀ + (-(α * a)) • f₀) x₁ -
              laplaceBeltrami I ((fun _ ↦ α * b) + α • ft₀) x₁ at h3
          rw [laplaceBeltrami_const, zero_add] at h2; rw [← hF₀_eq, h3, h1, h2]; ring
        have hΔf₀_sm : ContMDiff I 𝓘(ℝ) ∞ (laplaceBeltrami I f₀) := by
          have heq : (fun y ↦ ((1 - α) / α) * nsq₀ y - (1 / α) * F₀ y) = laplaceBeltrami I f₀ := by
            ext y; have h := hF_alt y t₁ ht₁_pos
            change F₀ y = (1 - α) * nsq₀ y - α * laplaceBeltrami I f₀ y at h
            field_simp [hα_pos.ne']; linarith
          rw [← heq]; exact (contMDiff_const.mul hnsq₀_sm).sub (contMDiff_const.mul hF₀_sm)
        have hgrad_ip : 2 * inner ℝ (mgradient I (laplaceBeltrami I f₀) x₁) (mgradient I f₀ x₁) -
            2 * (1 - α) * inner ℝ (mgradient I f₀ x₁) (mgradient I ft₀ x₁) =
            -2 * inner ℝ (mgradient I F₀ x₁) (mgradient I f₀ x₁) +
              2 * (1 - α) * a * ‖mgradient I f₀ x₁‖ ^ 2 := by
          have hfun_eq : laplaceBeltrami I f₀ - (fun _ : M ↦ 1 - α) * ft₀ =
              -F₀ + ((fun _ : M ↦ (1 - α) * a) * f₀ + fun _ : M ↦ (1 - α) * b) := by
            ext y; have hp := hf_pde y t₁ ht₁_pos
            change ft₀ y = laplaceBeltrami I f₀ y + nsq₀ y - a * f₀ y - b at hp
            simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.mul_apply,
              F₀, F, nsq₀, f₀, ft₀] at hp ⊢; linarith
          have hd1 := mgradient_sub_at ((hΔf₀_sm x₁).mdifferentiableAt (by simp))
            (((contMDiffAt_const (c := 1 - α)).mul (hft₀_sm x₁)).mdifferentiableAt (by simp))
          have hd2 := mgradient_add_at ((hF₀_sm x₁).mdifferentiableAt (by simp)).neg
            ((((contMDiffAt_const (c := (1 - α) * a)).mul (hf₀_sm x₁)).add
              (contMDiffAt_const (c := (1 - α) * b))).mdifferentiableAt (by simp))
          have hd3 := mgradient_add_at (((contMDiffAt_const (c := (1 - α) * a)).mul
            (hf₀_sm x₁)).mdifferentiableAt (by simp))
            ((contMDiffAt_const (n := ∞) (c := (1 - α) * b)).mdifferentiableAt (by simp))
          have hs1 : mgradient I ((fun _ ↦ 1 - α) * ft₀) x₁ = (1 - α) • mgradient I ft₀ x₁ :=
            (congrFun (mgradient_smul (I := I) (1 - α) (f := ft₀)) x₁).trans (Pi.smul_apply _ _ _)
          have hs2 : mgradient I ((fun _ ↦ (1 - α) * a) * f₀) x₁ =
              ((1 - α) * a) • mgradient I f₀ x₁ :=
            (congrFun (mgradient_smul (I := I) ((1 - α) * a) (f := f₀)) x₁).trans
              (Pi.smul_apply _ _ _)
          have hgr_eq : mgradient I (laplaceBeltrami I f₀) x₁ - (1 - α) • mgradient I ft₀ x₁ =
              -mgradient I F₀ x₁ + ((1 - α) * a) • mgradient I f₀ x₁ := by
            rw [← hs1, ← hd1, hfun_eq, hd2, hd3, mgradient_neg, hs2, mgradient_const,
              Pi.zero_apply, add_zero]
          have hip := congrArg (fun v ↦ inner ℝ v (mgradient I f₀ x₁)) hgr_eq
          rw [inner_sub_left, real_inner_smul_left, inner_add_left, inner_neg_left,
            real_inner_smul_left, real_inner_self_eq_norm_sq,
            show inner ℝ (mgradient I ft₀ x₁) (mgradient I f₀ x₁) =
              inner ℝ (mgradient I f₀ x₁) (mgradient I ft₀ x₁) from real_inner_comm _ _] at hip
          linarith
        have hboch := laplaceBeltrami_norm_sq_mgradient_of_contMDiffAt_three
          (by simp [ModelWithCorners.Boundaryless.boundary_eq_empty])
          ((hf₀_sm x₁).of_le (by simp)) (stdOrthonormalBasis ℝ (TangentSpace I x₁))
        set p_grad : ℝ := ‖mgradient I f₀ x₁‖ ^ 2; set L : ℝ := laplaceBeltrami I ψBar x₁
        set ΔF₀ : ℝ := laplaceBeltrami I F₀ x₁; set gnormψ : ℝ := ‖mgradient I ψBar x₁‖
        set ip : ℝ := inner ℝ (mgradient I F₀ x₁) (mgradient I f₀ x₁)
        set H_sum : ℝ := ∑ i, ∑ j, hessian I f₀ x₁ (stdOrthonormalBasis ℝ (TangentSpace I x₁) i)
          (stdOrthonormalBasis ℝ (TangentSpace I x₁) j) ^ 2
        set Ric_val : ℝ := (leviCivitaConnection I M).ricciTensor x₁
          (mgradient I f₀ x₁) (mgradient I f₀ x₁)
        have hF_alt_x₁ : -(α * laplaceBeltrami I f₀ x₁) = F₁ - (1 - α) * p_grad := by
          linarith [show F₁ = (1 - α) * p_grad - α * laplaceBeltrami I f₀ x₁ from
            hF_alt x₁ t₁ ht₁_pos]
        have hΔF_sub_F' : ΔF₀ - F' = 2 * H_sum + 2 * Ric_val - 2 * ip +
            (1 - α) * a * p_grad + a * F₁ := by
          have hboch2 : laplaceBeltrami I nsq₀ x₁ = 2 * H_sum +
              2 * inner ℝ (mgradient I (laplaceBeltrami I f₀) x₁) (mgradient I f₀ x₁) +
              2 * Ric_val := (by linarith [hboch])
          have ha_term : -(α * a * laplaceBeltrami I f₀ x₁) = a * F₁ - (1 - α) * a * p_grad := by
            rw [show -(α * a * laplaceBeltrami I f₀ x₁) =
              a * (-(α * laplaceBeltrami I f₀ x₁)) by ring, hF_alt_x₁]; ring
          rw [hlap_F₀, hboch2, show F' =
            (1 - α) * (2 * inner ℝ (mgradient I f₀ x₁) (mgradient I ft₀ x₁)) -
              α * laplaceBeltrami I ft₀ x₁ from rfl]
          linarith [hgrad_ip, ha_term]
        have hhess_lb : 2 * ((α - 1) * p_grad + F₁) ^ 2 / (n * α ^ 2) ≤ 2 * H_sum := by
          have hcs := (div_le_iff₀' hn_pos).mpr (laplaceBeltrami_sq_le_finrank_mul_sum_hessian_sq
            f₀ x₁ (stdOrthonormalBasis ℝ (TangentSpace I x₁)))
          have hΔ_sq : laplaceBeltrami I f₀ x₁ ^ 2 = ((α - 1) * p_grad + F₁) ^ 2 / α ^ 2 := by
            rw [eq_div_iff (pow_ne_zero 2 hα_pos.ne'), mul_comm _ (α ^ 2), ← mul_pow,
              show α * laplaceBeltrami I f₀ x₁ = -((α - 1) * p_grad + F₁) by linarith [hF_alt_x₁],
              neg_sq]
          linarith [hcs, show 2 * ((α - 1) * p_grad + F₁) ^ 2 / (n * α ^ 2) =
            2 * (laplaceBeltrami I f₀ x₁ ^ 2 / n) by
              rw [hΔ_sq]; field_simp [hn_pos.ne', hα_pos.ne']]
        have h_abs_ip : 2 * ψ₁ ^ 2 * ip ≤
            ψ₁ ^ 2 * (8 * (1 - δ) * (α - 1) * F₁ * p_grad / (n * α ^ 2)) +
            n * α ^ 2 * F₁ / (8 * (1 - δ) * (α - 1)) * gnormψ ^ 2 := by
          have hip_eq : -2 * ψ₁ ^ 2 * ip =
              2 * (ψ₁ * F₁) * inner ℝ (mgradient I ψBar x₁) (mgradient I f₀ x₁) := by
            dsimp only [ip]; rw [hgrad_F, real_inner_smul_left]; field_simp [hψ₁_pos.ne']; ring
          set C_abs : ℝ := 8 * (1 - δ) * (α - 1) / (n * α ^ 2)
          have hC_pos : 0 < C_abs := by positivity
          have hle := (neg_le_abs _).trans (abs_two_mul_inner_le (mul_pos hψ₁_pos hF₁_pos).le
            (mul_pos (mul_pos (sq_pos_of_pos hψ₁_pos) hC_pos) hF₁_pos)
            (by field_simp [hC_pos.ne'] : (ψ₁ ^ 2 * C_abs * F₁) * (F₁ / C_abs) = (ψ₁ * F₁) ^ 2)
            (mgradient I ψBar x₁) (mgradient I f₀ x₁))
          rw [← hip_eq, show -(-2 * ψ₁ ^ 2 * ip) = 2 * ψ₁ ^ 2 * ip by ring] at hle
          refine hle.trans_eq ?_; dsimp only [C_abs, p_grad, gnormψ]
          field_simp [h1δ_pos.ne', hX_pos.ne', hn_pos.ne', hα_pos.ne']
        have h_mul_tε := theorem_B_algebra hn_ge1 hR hK hα hδ₀ hδ₁ htε₁_pos hψ₁_pos hψ₁_le1
          hF₁_pos (sq_nonneg _) hσ_cases (by simpa only [C₀] using hF₁_gt_C₀) rfl htime_F'
          hlap_ineq (by linarith [hΔF_sub_F', hhess_lb, hRic x₁ hx₁_2R (mgradient I f₀ x₁)])
          h_abs_ip hgrad_ψBar_sq (by simpa only [L, dist_comm p x₁] using hψBar_lap)
        have hG_eq : (t₁ - ε) * (ψ₁ * F₁) = G (x₁, t₁) := by dsimp [G, ψ₁, F₁]; ring
        have h1 : (t₁ - ε) * (n * α ^ 2 / (2 * δ) * C_geom) ≤
            (T₀ - ε) * (n * α ^ 2 / (2 * δ) * C_geom) :=
          mul_le_mul_of_nonneg_right (by linarith [ht₁_le]) (by positivity)
        have heq : (T₀ - ε) * (n * α ^ 2 / (2 * δ * (T₀ - ε)) + n * α ^ 2 / (2 * δ) * C_geom) =
            n * α ^ 2 / (2 * δ) + (T₀ - ε) * (n * α ^ 2 / (2 * δ) * C_geom) := by
          field_simp [hTε_pos.ne']
        exact le_of_mul_le_mul_left (by linarith [hG₀_le, hG_eq, h_mul_tε]) hTε_pos
    have h_lim : Tendsto (fun ε ↦ n * α ^ 2 / (2 * δ * (T₀ - ε)) + n * α ^ 2 / (2 * δ) * C_geom)
        (𝓝[>] (0 : ℝ)) (𝓝 (n * α ^ 2 / (2 * δ * T₀) + n * α ^ 2 / (2 * δ) * C_geom)) := by
      have hsub : Tendsto (fun ε : ℝ ↦ 2 * δ * (T₀ - ε)) (𝓝[>] (0 : ℝ)) (𝓝 (2 * δ * T₀)) := by
        simpa only [sub_zero, id_eq] using ((tendsto_const_nhds.sub
          (tendsto_id : Tendsto (fun ε : ℝ ↦ ε) (𝓝 (0 : ℝ)) (𝓝 0))).const_mul
          (2 * δ)).mono_left nhdsWithin_le_nhds
      exact (tendsto_const_nhds.div hsub (by positivity)).add tendsto_const_nhds
    change F x₀ T₀ ≤ _
    exact ge_of_tendsto h_lim (Filter.Eventually.mono (Ioo_mem_nhdsGT hT₀) h_eps)

/-- **Corollary 1.2 of Yang (2008) / Remark 1.3(i) after Theorem 1.2 (`main.tex:245-253`,
`arXiv:1003.2670v1`).**
On a complete boundaryless Riemannian manifold `(M, g)` with nonnegative Ricci curvature, any
positive smooth solution `u` to `Δ u - a u log u = 0` (`a < 0`) satisfies
`u(x) ≤ exp (n / 2)` for all `x ∈ M`. -/
theorem remark_i_yang_cor1_2
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] [CompleteSpace M]
    {a : ℝ} (ha : a < 0)
    (hRic : ∀ (x : M) (v : TangentSpace I x), 0 ≤ (leviCivitaConnection I M).ricciTensor x v v)
    {u : M → ℝ} (hu_pos : ∀ x : M, 0 < u x) (hu_sm : ContMDiff I 𝓘(ℝ) ∞ u)
    (hu_eq : ∀ x : M, laplaceBeltrami I u x - a * u x * Real.log (u x) = 0) :
    ∀ x : M, u x ≤ Real.exp ((Module.finrank ℝ E : ℝ) / 2) := by
  intro x; rw [← Real.log_le_iff_le_exp (hu_pos x)]
  set n : ℝ := (Module.finrank ℝ E : ℝ)
  have h_alpha_delta : ∀ α δ : ℝ, 1 < α → 0 < δ → δ < 1 →
      Real.log (u x) ≤ n * α / (2 * δ) := by
    intro α δ hα hδ₀ hδ₁
    have hα_pos : 0 < α := by linarith
    have h_m : ∀ m : ℕ, -(α * a * Real.log (u x)) ≤ n * α ^ 2 / (2 * δ * ((m : ℝ) + 1)) +
        n * α ^ 2 / (2 * δ) *
          (2 * yangEps ^ 2 / ((m : ℝ) + 1) ^ 2 + yangNu / ((m : ℝ) + 1) ^ 2 + (-a) +
            yangEps ^ 2 / ((m : ℝ) + 1) ^ 2 * (n - 1) * 1 + 0 +
            n * α ^ 2 * yangEps ^ 2 /
              (8 * (1 - δ) * (α - 1) * ((m : ℝ) + 1) ^ 2)) := fun m ↦ by
      have hRm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hB := theorem_B_yang2008 (I := I) (p := x) (R := (m : ℝ) + 1) (K := 0) (a := a)
        (b := 0) (α := α) (δ := δ) hRm le_rfl ha.ne hα hδ₀ hδ₁
        (fun y _ v ↦ by simpa only [neg_zero, zero_mul] using hRic y v)
        (fun y _ _ ↦ hu_pos y) (fun y t _ ↦ (hu_sm y).comp (y, t) contMDiffAt_fst)
        (fun y t _ ↦ by rw [deriv_const, zero_mul, sub_zero]; exact (hu_eq y).symm)
        x (Metric.mem_ball_self hRm) ((m : ℝ) + 1) hRm
      dsimp only at hB
      simp only [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr ha.le), deriv_const,
        Real.sqrt_zero, mul_zero, add_zero, mul_one, zero_div, sub_zero] at hB
      linarith [hB, sq_nonneg ‖mgradient I (fun y ↦ Real.log (u y)) x‖]
    have h_m_atTop : Tendsto (fun m : ℕ ↦ (m : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have h_m_sq : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1) ^ 2) atTop atTop :=
      tendsto_atTop_mono (fun m : ℕ ↦ show (m : ℝ) + 1 ≤ ((m : ℝ) + 1) ^ 2 by nlinarith)
        h_m_atTop
    have hinv_sq (c : ℝ) : Tendsto (fun m : ℕ ↦ c / ((m : ℝ) + 1) ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop h_m_sq
    have h_lim_m : Tendsto (fun m : ℕ ↦
        n * α ^ 2 / (2 * δ * ((m : ℝ) + 1)) +
          n * α ^ 2 / (2 * δ) *
            (2 * yangEps ^ 2 / ((m : ℝ) + 1) ^ 2 + yangNu / ((m : ℝ) + 1) ^ 2 + (-a) +
              yangEps ^ 2 / ((m : ℝ) + 1) ^ 2 * (n - 1) * 1 + 0 +
              n * α ^ 2 * yangEps ^ 2 / (8 * (1 - δ) * (α - 1) * ((m : ℝ) + 1) ^ 2)))
        atTop (𝓝 (n * α ^ 2 / (2 * δ) * (-a))) := by
      have ht4 : Tendsto (fun m : ℕ ↦ yangEps ^ 2 / ((m : ℝ) + 1) ^ 2 * (n - 1) * 1) atTop (𝓝 0) :=
        by simpa only [zero_mul] using ((hinv_sq (yangEps ^ 2)).mul_const (n - 1)).mul_const 1
      have ht5 : Tendsto (fun m : ℕ ↦ n * α ^ 2 * yangEps ^ 2 /
          (8 * (1 - δ) * (α - 1) * ((m : ℝ) + 1) ^ 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (h_m_sq.const_mul_atTop (by positivity : 0 < 8 * (1 - δ) * (α - 1)))
      have h_inner := (((((hinv_sq (2 * yangEps ^ 2)).add (hinv_sq yangNu)).add
        (tendsto_const_nhds (x := -a))).add ht4).add (tendsto_const_nhds (x := (0 : ℝ)))).add ht5
      simpa only [zero_add, add_zero] using (tendsto_const_nhds.div_atTop
        (h_m_atTop.const_mul_atTop (by positivity))).add (h_inner.const_mul (n * α ^ 2 / (2 * δ)))
    have h_step2 : (-a) * (α * Real.log (u x)) ≤ (-a) * (n * α ^ 2 / (2 * δ)) := by
      linarith [ge_of_tendsto h_lim_m (Filter.Eventually.of_forall h_m)]
    exact le_of_mul_le_mul_left (by linarith [le_of_mul_le_mul_left h_step2 (neg_pos.mpr ha),
      show α * (n * α / (2 * δ)) = n * α ^ 2 / (2 * δ) from by ring]) hα_pos
  have h_k : ∀ k : ℕ, Real.log (u x) ≤
      n * (1 + 1 / ((k : ℝ) + 1)) / (2 * (1 - 1 / ((k : ℝ) + 2))) := fun k ↦ by
    refine h_alpha_delta (1 + 1 / ((k : ℝ) + 1)) (1 - 1 / ((k : ℝ) + 2))
      (by linarith [div_pos one_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1)])
      (by have : 1 / ((k : ℝ) + 2) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
          linarith)
      (by linarith [div_pos one_pos (by positivity : (0 : ℝ) < (k : ℝ) + 2)])
  have h_inv (c : ℝ) : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + c)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have h_lim_k : Tendsto
      (fun k : ℕ ↦ n * (1 + 1 / ((k : ℝ) + 1)) / (2 * (1 - 1 / ((k : ℝ) + 2))))
      atTop (𝓝 (n / 2)) := by
    have hq := (((tendsto_const_nhds (x := (1 : ℝ))).add (h_inv 1)).const_mul n).div
      (((tendsto_const_nhds (x := (1 : ℝ))).sub (h_inv 2)).const_mul 2) (by norm_num)
    simpa only [add_zero, sub_zero, mul_one] using hq.congr fun k ↦ Pi.div_apply _ _ k
  exact ge_of_tendsto h_lim_k (Filter.Eventually.of_forall h_k)
end TheoremB
end Papers.arxiv_1003_2670
end
