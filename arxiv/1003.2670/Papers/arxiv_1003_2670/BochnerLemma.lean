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
public import PaperLib.Geometry.Riemannian.HessianStructuralInequality

import PaperLib.Geometry.Riemannian.DomainPoisson
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable
import TauCeti.Geometry.Manifold.ContMDiff.Defs
import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChainRule
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Topology.Algebra.Module.Trace

/-!
# Section 2: Shift Transformation, Weighted Bochner Lemma, and Cutoff Inequality

Local `C²` weighted Riemannian calculus, the Section 2 shift transformation and logarithmic
diffusion equation (Eqs. (2.1)–(2.2)), the auxiliary gradient quotient `wuOmega`
(Eq. (2.3)), Lemma 2.1 (Eq. (2.4)) for both `m`-dimensional and `∞`-dimensional Bakry–Émery
Ricci bounds (for all `a : ℝ`, including `a = 0`), and the localized cutoff product inequality
(Eq. (3.1)).

## Main declarations

* `Papers.arxiv_1003_2670.isNonlinearDiffusionSol_shift`,
  `Papers.arxiv_1003_2670.isLogDiffusionSol_of_isNonlinearDiffusionSol_zero`,
  `Papers.arxiv_1003_2670.isLogDiffusionSol_shift`: Section 2 reductions to Eq. (2.2).
* `Papers.arxiv_1003_2670.wuOmega`: auxiliary function `‖∇f‖² / (α - f)²` (Eq. (2.3)).
* `Papers.arxiv_1003_2670.lemma_le11_of_bakryEmeryRicci`, `Papers.arxiv_1003_2670.lemma_le11`:
  weighted Bochner inequality (Lemma 2.1, Eq. (2.4)).
* `Papers.arxiv_1003_2670.cutoff_product_ineq_of_bakryEmeryRicci`,
  `Papers.arxiv_1003_2670.cutoff_product_ineq`: cutoff product inequality (Eq. (3.1)).
-/

public noncomputable section

open Bundle Function Manifold Metric Module Set
open TauCeti TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology

namespace Papers.arxiv_1003_2670

/-! ### 1. Local `C²` Riemannian and weighted Laplacian calculus -/

section LocalCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

section GradientRules

variable [IsManifold I 1 M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

theorem mgradient_add_of_mdifferentiableAt {f g : M → ℝ} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ) f x) (hg : MDifferentiableAt I 𝓘(ℝ) g x) :
    mgradient I (fun y ↦ f y + g y) x = mgradient I f x + mgradient I g x := by
  apply ext_inner_right ℝ
  intro v
  rw [inner_mgradient, inner_add_left, inner_mgradient, inner_mgradient]
  exact congrArg (fun L : TangentSpace I x →L[ℝ] ℝ ↦ L v) (mvfderiv_fun_add hf hg)

theorem mgradient_sub_of_mdifferentiableAt {f g : M → ℝ} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ) f x) (hg : MDifferentiableAt I 𝓘(ℝ) g x) :
    mgradient I (fun y ↦ f y - g y) x = mgradient I f x - mgradient I g x := by
  apply ext_inner_right ℝ
  intro v
  rw [inner_mgradient, inner_sub_left, inner_mgradient, inner_mgradient]
  exact congrArg (fun L : TangentSpace I x →L[ℝ] ℝ ↦ L v) (mvfderiv_fun_sub hf hg)

theorem mgradient_smul_of_mdifferentiableAt {c : ℝ} {f : M → ℝ} {x : M} :
    mgradient I (fun y ↦ c * f y) x = c • mgradient I f x :=
  congrFun (mgradient_smul (I := I) c (f := f)) x

theorem mgradient_mul_of_mdifferentiableAt {f g : M → ℝ} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ) f x) (hg : MDifferentiableAt I 𝓘(ℝ) g x) :
    mgradient I (fun y ↦ f y * g y) x =
      f x • mgradient I g x + g x • mgradient I f x := by
  apply ext_inner_right ℝ
  intro v
  rw [inner_mgradient, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    inner_mgradient, inner_mgradient]
  simpa only [add_apply, smul_apply, smul_eq_mul] using
    congrArg (fun L : TangentSpace I x →L[ℝ] ℝ ↦ L v) (mvfderiv_fun_mul hf hg)

theorem mgradient_div_of_mdifferentiableAt {f g : M → ℝ} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ) f x) (hg : MDifferentiableAt I 𝓘(ℝ) g x)
    (hg0 : g x ≠ 0) :
    mgradient I (fun y ↦ f y / g y) x =
      (g x)⁻¹ • mgradient I f x - (f x / g x ^ 2) • mgradient I g x := by
  have hinv_d : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ (g y)⁻¹) x :=
    (differentiableAt_inv hg0).comp_mdifferentiableAt hg
  have hinv_g : mgradient I (fun y ↦ (g y)⁻¹) x = (-(g x ^ 2)⁻¹) • mgradient I g x :=
    mgradient_comp_hasDerivAt (hasDerivAt_inv hg0) hg
  have hmul := mgradient_mul_of_mdifferentiableAt I hf hinv_d
  simp only [div_eq_mul_inv] at hmul ⊢
  rw [hmul, hinv_g, smul_smul, add_comm]
  simp only [sub_eq_add_neg, neg_smul, mul_neg]

end GradientRules

section LaplacianRules

variable [IsManifold I 2 M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

private lemma divergence_congr_of_eventuallyEq {X Y : (x : M) → TangentSpace I x} {x : M}
    (hXY : X =ᶠ[𝓝 x] Y) (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) :
    divergence I X x = divergence I Y x := by
  have hcd := (CovariantDerivative.leviCivitaConnection I M).isCovariantDerivativeOnUniv
  have hcov := hcd.congr_of_eventuallyEq hX hY Filter.univ_mem hXY
  rw [divergence_def, divergence_def, hcov]

theorem laplaceBeltrami_add_of_contMDiffAt {f g : M → ℝ} {x : M}
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) (hg : ContMDiffAt I 𝓘(ℝ) 2 g x) :
    laplaceBeltrami I (fun y ↦ f y + g y) x =
      laplaceBeltrami I f x + laplaceBeltrami I g x := by
  let _ : IsManifold I ((1 : ℕ∞ω) + 1) M := by
    simpa only [one_add_one_eq_two] using (inferInstance : IsManifold I 2 M)
  have hfg : ContMDiffAt I 𝓘(ℝ) 2 (fun y ↦ f y + g y) x := hf.add hg
  have hGf_cd : ContMDiffAt I I.tangent 1 (T% (mgradient I f)) x :=
    contMDiffAt_mgradient (n := 1) (by simpa only [one_add_one_eq_two] using hf)
  have hGg_cd : ContMDiffAt I I.tangent 1 (T% (mgradient I g)) x :=
    contMDiffAt_mgradient (n := 1) (by simpa only [one_add_one_eq_two] using hg)
  have hGf : MDiffAt (T% (mgradient I f)) x := hGf_cd.mdifferentiableAt one_ne_zero
  have hGg : MDiffAt (T% (mgradient I g)) x := hGg_cd.mdifferentiableAt one_ne_zero
  have hGfg : MDiffAt (T% (mgradient I (fun y ↦ f y + g y))) x :=
    (contMDiffAt_mgradient (n := 1)
      (by simpa only [one_add_one_eq_two] using hfg)).mdifferentiableAt one_ne_zero
  have hGsum : MDiffAt (T% (mgradient I f + mgradient I g)) x :=
    (hGf_cd.add_section hGg_cd).mdifferentiableAt one_ne_zero
  have hev : mgradient I (fun y ↦ f y + g y) =ᶠ[𝓝 x] mgradient I f + mgradient I g := by
    filter_upwards [hf.eventually_mdifferentiableAt two_ne_zero,
      hg.eventually_mdifferentiableAt two_ne_zero] with y hfy hgy
    exact mgradient_add_of_mdifferentiableAt I hfy hgy
  rw [laplaceBeltrami_def, laplaceBeltrami_def, laplaceBeltrami_def,
    divergence_congr_of_eventuallyEq I hev hGfg hGsum,
    divergence_add I _ _ x hGf hGg]

theorem laplaceBeltrami_smul_of_contMDiffAt (c : ℝ) {f : M → ℝ} {x : M}
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) :
    laplaceBeltrami I (fun y ↦ c * f y) x = c * laplaceBeltrami I f x := by
  let _ : IsManifold I ((1 : ℕ∞ω) + 1) M := by
    simpa only [one_add_one_eq_two] using (inferInstance : IsManifold I 2 M)
  have hGf : MDiffAt (T% (mgradient I f)) x :=
    (contMDiffAt_mgradient (n := 1)
      (by simpa only [one_add_one_eq_two] using hf)).mdifferentiableAt one_ne_zero
  rw [laplaceBeltrami_def, laplaceBeltrami_def,
    show (fun y ↦ c * f y) = c • f from rfl, mgradient_smul]
  exact divergence_smul I c (mgradient I f) x hGf

theorem laplaceBeltrami_sub_of_contMDiffAt {f g : M → ℝ} {x : M}
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) (hg : ContMDiffAt I 𝓘(ℝ) 2 g x) :
    laplaceBeltrami I (fun y ↦ f y - g y) x =
      laplaceBeltrami I f x - laplaceBeltrami I g x := by
  have hsub : (fun y ↦ f y - g y) = fun y ↦ f y + (-1 : ℝ) * g y := by
    ext y; ring
  have hng : ContMDiffAt I 𝓘(ℝ) 2 (fun y ↦ (-1 : ℝ) * g y) x := contMDiffAt_const.mul hg
  rw [hsub, laplaceBeltrami_add_of_contMDiffAt I hf hng,
    laplaceBeltrami_smul_of_contMDiffAt I (-1) hg]
  ring

theorem laplaceBeltrami_mul_of_contMDiffAt {f g : M → ℝ} {x : M}
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) (hg : ContMDiffAt I 𝓘(ℝ) 2 g x) :
    laplaceBeltrami I (fun y ↦ f y * g y) x =
      f x * laplaceBeltrami I g x + 2 * inner ℝ (mgradient I f x) (mgradient I g x) +
        g x * laplaceBeltrami I f x := by
  let _ : IsManifold I ((1 : ℕ∞ω) + 1) M := by
    simpa only [one_add_one_eq_two] using (inferInstance : IsManifold I 2 M)
  have hfg : ContMDiffAt I 𝓘(ℝ) 2 (fun y ↦ f y * g y) x := hf.mul hg
  have hGf_cd : ContMDiffAt I I.tangent 1 (T% (mgradient I f)) x :=
    contMDiffAt_mgradient (n := 1) (by simpa only [one_add_one_eq_two] using hf)
  have hGg_cd : ContMDiffAt I I.tangent 1 (T% (mgradient I g)) x :=
    contMDiffAt_mgradient (n := 1) (by simpa only [one_add_one_eq_two] using hg)
  have hGf : MDiffAt (T% (mgradient I f)) x := hGf_cd.mdifferentiableAt one_ne_zero
  have hGg : MDiffAt (T% (mgradient I g)) x := hGg_cd.mdifferentiableAt one_ne_zero
  have hGfg : MDiffAt (T% (mgradient I (fun y ↦ f y * g y))) x :=
    (contMDiffAt_mgradient (n := 1)
      (by simpa only [one_add_one_eq_two] using hfg)).mdifferentiableAt one_ne_zero
  have hfd : MDifferentiableAt I 𝓘(ℝ) f x := hf.mdifferentiableAt two_ne_zero
  have hgd : MDifferentiableAt I 𝓘(ℝ) g x := hg.mdifferentiableAt two_ne_zero
  have hsg_cd : ContMDiffAt I I.tangent 1 (T% (f • mgradient I g)) x :=
    (hf.of_le one_le_two).smul_section hGg_cd
  have hsf_cd : ContMDiffAt I I.tangent 1 (T% (g • mgradient I f)) x :=
    (hg.of_le one_le_two).smul_section hGf_cd
  have hsg : MDiffAt (T% (f • mgradient I g)) x := hfd.smul_section hGg
  have hsf : MDiffAt (T% (g • mgradient I f)) x := hgd.smul_section hGf
  have hGsum : MDiffAt (T% (f • mgradient I g + g • mgradient I f)) x :=
    (hsg_cd.add_section hsf_cd).mdifferentiableAt one_ne_zero
  have hev : mgradient I (fun y ↦ f y * g y) =ᶠ[𝓝 x] f • mgradient I g + g • mgradient I f := by
    filter_upwards [hf.eventually_mdifferentiableAt two_ne_zero,
      hg.eventually_mdifferentiableAt two_ne_zero] with y hfy hgy
    exact mgradient_mul_of_mdifferentiableAt I hfy hgy
  rw [laplaceBeltrami_def,
    divergence_congr_of_eventuallyEq I hev hGfg hGsum,
    divergence_add I _ _ x hsg hsf,
    divergence_smul_function I f (mgradient I g) x hfd hGg,
    divergence_smul_function I g (mgradient I f) x hgd hGf,
    ← laplaceBeltrami_def, ← laplaceBeltrami_def,
    ← inner_mgradient (I := I) (f := f) (x := x),
    ← inner_mgradient (I := I) (f := g) (x := x), real_inner_comm]
  ring

theorem weightedLaplacian_add_of_contMDiffAt (φ : M → ℝ) {f g : M → ℝ} {x : M}
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) (hg : ContMDiffAt I 𝓘(ℝ) 2 g x) :
    weightedLaplacian I φ (fun y ↦ f y + g y) x =
      weightedLaplacian I φ f x + weightedLaplacian I φ g x := by
  rw [weightedLaplacian_def, weightedLaplacian_def, weightedLaplacian_def,
    laplaceBeltrami_add_of_contMDiffAt I hf hg,
    mgradient_add_of_mdifferentiableAt I (hf.mdifferentiableAt two_ne_zero)
      (hg.mdifferentiableAt two_ne_zero),
    inner_add_right]
  ring

theorem weightedLaplacian_smul_of_contMDiffAt (φ : M → ℝ) (c : ℝ) {f : M → ℝ} {x : M}
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) :
    weightedLaplacian I φ (fun y ↦ c * f y) x = c * weightedLaplacian I φ f x := by
  rw [weightedLaplacian_def, weightedLaplacian_def,
    laplaceBeltrami_smul_of_contMDiffAt I c hf,
    mgradient_smul_of_mdifferentiableAt I, real_inner_smul_right]
  ring

theorem weightedLaplacian_sub_of_contMDiffAt (φ : M → ℝ) {f g : M → ℝ} {x : M}
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) (hg : ContMDiffAt I 𝓘(ℝ) 2 g x) :
    weightedLaplacian I φ (fun y ↦ f y - g y) x =
      weightedLaplacian I φ f x - weightedLaplacian I φ g x := by
  rw [weightedLaplacian_def, weightedLaplacian_def, weightedLaplacian_def,
    laplaceBeltrami_sub_of_contMDiffAt I hf hg,
    mgradient_sub_of_mdifferentiableAt I (hf.mdifferentiableAt two_ne_zero)
      (hg.mdifferentiableAt two_ne_zero),
    inner_sub_right]
  ring

theorem weightedLaplacian_mul_of_contMDiffAt (φ : M → ℝ) {f g : M → ℝ} {x : M}
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) (hg : ContMDiffAt I 𝓘(ℝ) 2 g x) :
    weightedLaplacian I φ (fun y ↦ f y * g y) x =
      f x * weightedLaplacian I φ g x + g x * weightedLaplacian I φ f x +
        2 * inner ℝ (mgradient I f x) (mgradient I g x) := by
  rw [weightedLaplacian_def, weightedLaplacian_def, weightedLaplacian_def,
    laplaceBeltrami_mul_of_contMDiffAt I hf hg,
    mgradient_mul_of_mdifferentiableAt I (hf.mdifferentiableAt two_ne_zero)
      (hg.mdifferentiableAt two_ne_zero),
    inner_add_right, real_inner_smul_right, real_inner_smul_right]
  ring

theorem weightedLaplacian_comp_of_contDiffAt (φ : M → ℝ) {h : ℝ → ℝ} {f : M → ℝ} {x : M}
    (hh : ContDiffAt ℝ 2 h (f x)) (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) :
    weightedLaplacian I φ (h ∘ f) x =
      deriv h (f x) * weightedLaplacian I φ f x +
        deriv (deriv h) (f x) * ‖mgradient I f x‖ ^ 2 := by
  have hhd : DifferentiableAt ℝ h (f x) := hh.differentiableAt two_ne_zero
  have hfd : MDifferentiableAt I 𝓘(ℝ) f x := hf.mdifferentiableAt two_ne_zero
  rw [weightedLaplacian_def, weightedLaplacian_def,
    laplaceBeltrami_comp_of_contDiffAt hh hf,
    mgradient_comp_deriv hhd hfd, real_inner_smul_right]
  ring

theorem weightedLaplacian_congr_of_eventuallyEq (φ : M → ℝ) {f g : M → ℝ} {x : M}
    (hfg : f =ᶠ[𝓝 x] g) (hf : ContMDiffAt I 𝓘(ℝ) 2 f x)
    (hg : ContMDiffAt I 𝓘(ℝ) 2 g x) :
    weightedLaplacian I φ f x = weightedLaplacian I φ g x := by
  rw [weightedLaplacian_def, weightedLaplacian_def,
    laplaceBeltrami_congr_of_eventuallyEq hfg hf hg,
    mgradient_eq_of_eventuallyEq hfg]

end LaplacianRules

section LocalRegularity

variable [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private lemma contMDiffAt_divergence_local {n : ℕ} {X : (x : M) → TangentSpace I x} {x : M}
    (hX : ContMDiffAt I I.tangent ((n : ℕ∞ω) + 1) (T% X) x) :
    ContMDiffAt I 𝓘(ℝ) n (divergence I X) x := by
  let _ : IsManifold I ((n : ℕ∞ω) + 1 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold I ((n : ℕ∞ω) + 1) M := IsManifold.of_le (n := ∞) (by simp)
  have hTm : IsManifold I.tangent ∞ (TangentBundle I M) := inferInstance
  let _ : IsManifold I.tangent ((n : ℕ∞ω) + 1) (TangentBundle I M) := hTm.of_le (by simp)
  let _ : IsContMDiffRiemannianBundle I ((n : ℕ∞ω) + 1) E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let _ : ContMDiffVectorBundle n E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  obtain ⟨V, hVx, -, hXV⟩ := hX.contMDiffOn (m := (n : ℕ∞ω) + 1) le_rfl (by simp)
  rw [insert_eq_of_mem (mem_univ x), nhdsWithin_univ] at hVx
  obtain ⟨U, hUV, hU_open, hxU⟩ := _root_.mem_nhds_iff.mp hVx
  have hA := CovariantDerivative.contMDiffOn_leviCivitaConnection (n := (n : ℕ∞ω)) (m := ∞)
    (k := ∞) hU_open (by simp) (by simp) (hXV.mono hUV)
  let e := trivializationAt E (TangentSpace I) x
  let eh := e.continuousLinearMap (RingHom.id ℝ) e
  have hUeb : IsOpen (U ∩ e.baseSet) := hU_open.inter e.open_baseSet
  have heh : ContMDiffOn I 𝓘(ℝ, E →L[ℝ] E) n
      (fun y ↦ (eh ⟨y, CovariantDerivative.leviCivitaConnection I M X y⟩).2)
      (U ∩ e.baseSet) := by
    rw [← eh.contMDiffOn_section_iff hUeb (by simp [eh])]
    exact hA.mono inter_subset_left
  have ht : ContMDiffOn I 𝓘(ℝ) n
      (fun y ↦ TauCeti.traceCLM ℝ E
        ((eh ⟨y, CovariantDerivative.leviCivitaConnection I M X y⟩).2))
      (U ∩ e.baseSet) :=
    ContMDiffOn.clm_apply contMDiffOn_const heh
  refine (ht.congr fun y hy ↦ ?_).contMDiffAt
    (hUeb.mem_nhds ⟨hxU, mem_baseSet_trivializationAt E (TangentSpace I) x⟩)
  let L := e.continuousLinearEquivAt ℝ y hy.2
  have hconj : (eh ⟨y, CovariantDerivative.leviCivitaConnection I M X y⟩).2 =
      L.toContinuousLinearMap.comp
        ((CovariantDerivative.leviCivitaConnection I M X y).comp
          L.symm.toContinuousLinearMap) := by
    ext v
    simp [eh, L, Bundle.Trivialization.continuousLinearMap_apply,
      Bundle.Trivialization.symm_continuousLinearEquivAt_eq',
      e.continuousLinearMapAt_apply_of_mem ℝ hy.2]
  rw [hconj, TauCeti.traceCLM_apply, divergence_def]
  have hcomp :
      (L.toContinuousLinearMap.comp
        ((CovariantDerivative.leviCivitaConnection I M X y).comp
          L.symm.toContinuousLinearMap)).toLinearMap =
        L.toLinearEquiv.conj (CovariantDerivative.leviCivitaConnection I M X y).toLinearMap := by
    ext v; rfl
  rw [hcomp, LinearMap.trace_conj']

private lemma contMDiffAt_laplaceBeltrami_local {n : ℕ} {f : M → ℝ} {x : M}
    (hf : ContMDiffAt I 𝓘(ℝ) ((n : ℕ∞ω) + 2) f x) :
    ContMDiffAt I 𝓘(ℝ) n (laplaceBeltrami I f) x := by
  let _ : IsManifold I ((n : ℕ∞ω) + 1 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I ((n : ℕ∞ω) + 1) E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hgrad : ContMDiffAt I I.tangent ((n : ℕ∞ω) + 1) (T% (mgradient I f)) x :=
    contMDiffAt_mgradient (n := (n : ℕ∞ω) + 1)
      (by simpa [add_assoc, one_add_one_eq_two] using hf)
  rw [show laplaceBeltrami I f = divergence I (mgradient I f) from
    funext (laplaceBeltrami_def I f)]
  exact contMDiffAt_divergence_local I hgrad

private lemma contMDiffAt_inner_mgradient_local {n : ℕ} {f g : M → ℝ} {x : M}
    (hf : ContMDiffAt I 𝓘(ℝ) ((n : ℕ∞ω) + 1) f x)
    (hg : ContMDiffAt I 𝓘(ℝ) ((n : ℕ∞ω) + 1) g x) :
    ContMDiffAt I 𝓘(ℝ) n (fun y ↦ inner ℝ (mgradient I f y) (mgradient I g y)) x := by
  let _ : IsManifold I ((n : ℕ∞ω) + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I n E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  exact ContMDiffAt.inner_bundle (IB := I) (F := E) (E := fun y : M ↦ TangentSpace I y) (b := id)
    (contMDiffAt_mgradient hf) (contMDiffAt_mgradient hg)

private lemma contMDiffAt_weightedLaplacian_one {φ u : M → ℝ} {x : M}
    (hφ : ContMDiffAt I 𝓘(ℝ) 2 φ x) (hu : ContMDiffAt I 𝓘(ℝ) 3 u x) :
    ContMDiffAt I 𝓘(ℝ) 1 (weightedLaplacian I φ u) x := by
  have hu3 : ContMDiffAt I 𝓘(ℝ) ((1 : ℕ∞ω) + 2) u x := by
    simpa only [show (1 : ℕ∞ω) + 2 = 3 by norm_num] using hu
  have hL : ContMDiffAt I 𝓘(ℝ) 1 (laplaceBeltrami I u) x :=
    contMDiffAt_laplaceBeltrami_local I (n := 1) (by simpa only [Nat.cast_one] using hu3)
  have hI : ContMDiffAt I 𝓘(ℝ) 1 (fun y ↦ inner ℝ (mgradient I φ y) (mgradient I u y)) x := by
    have hin := contMDiffAt_inner_mgradient_local I (n := 1)
      (by simpa only [Nat.cast_one, one_add_one_eq_two] using hφ)
      (by simpa only [Nat.cast_one, one_add_one_eq_two] using hu.of_le (by norm_num))
    simpa only [Nat.cast_one] using hin
  rw [show weightedLaplacian I φ u =
      fun y ↦ laplaceBeltrami I u y - inner ℝ (mgradient I φ y) (mgradient I u y) from
    funext (weightedLaplacian_def I φ u)]
  exact hL.sub hI

end LocalRegularity

end LocalCalculus

/-! ### 2. Shift transformation and logarithmic diffusion (Eqs. (2.1)–(2.2)) -/

section ShiftAndLogEquation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- **Shift transformation (Eq. (2.1), label: `maineq`, `main.tex:327-329`):** if `u` solves
`u_t = Δ_φ u - a u log u - b u` with `a ≠ 0`, then `e^{b / a} u` solves
`v_t = Δ_φ v - a v log v` on `Q_{R,T}`. -/
theorem isNonlinearDiffusionSol_shift (φ : M → ℝ) {a b : ℝ} {x₀ : M} {t₀ R T : ℝ}
    {u : M → ℝ → ℝ} (ha : a ≠ 0) (hu : IsNonlinearDiffusionSol I φ a b x₀ t₀ R T u) :
    IsNonlinearDiffusionSol I φ a 0 x₀ t₀ R T (fun x t ↦ Real.exp (b / a) * u x t) where
  pos p hp := mul_pos (Real.exp_pos (b / a)) (hu.pos p hp)
  smooth p hp := contMDiffAt_const.mul (hu.smooth p hp)
  eq p hp := by
    let c := Real.exp (b / a)
    have ht : deriv (fun s ↦ c * u p.1 s) p.2 = c * deriv (fun s ↦ u p.1 s) p.2 :=
      ((hasDerivAt_slice_time (by simp) (hu.smooth p hp)).const_mul c).deriv
    have hx : weightedLaplacian I φ (fun y ↦ c * u y p.2) p.1 =
        c * weightedLaplacian I φ (fun y ↦ u y p.2) p.1 :=
      weightedLaplacian_smul_of_contMDiffAt I φ c
        ((contMDiffAt_slice_space (hu.smooth p hp)).of_le (by simp))
    have hlog : Real.log (c * u p.1 p.2) = b / a + Real.log (u p.1 p.2) := by
      rw [Real.log_mul (Real.exp_pos _).ne' (hu.pos p hp).ne', Real.log_exp]
    have heq := hu.eq p hp
    rw [ht, hx, hlog]
    have hba : a * (b / a) = b := mul_div_cancel₀ b ha
    linear_combination c * heq + c * u p.1 p.2 * hba

/-- **Logarithmic reduction (Eq. (2.2), label: `lemequ`, `main.tex:337-339`):** for ALL `a : ℝ`
(including `a = 0`), if `u > 0` solves `u_t = Δ_φ u - a u log u` on `Q_{R,T}`, then `f := log u`
solves `Δ_φ f - f_t + ‖∇f‖² - a f = 0` on `Q_{R,T}`. -/
theorem isLogDiffusionSol_of_isNonlinearDiffusionSol_zero (φ : M → ℝ) {a : ℝ} {x₀ : M}
    {t₀ R T : ℝ} {u : M → ℝ → ℝ} (hu : IsNonlinearDiffusionSol I φ a 0 x₀ t₀ R T u) :
    IsLogDiffusionSol I φ a x₀ t₀ R T (fun x t ↦ Real.log (u x t)) where
  smooth p hp := by
    have hlog : ContDiffAt ℝ ∞ Real.log (u p.1 p.2) :=
      Real.contDiffOn_log.contDiffAt (isOpen_compl_singleton.mem_nhds (hu.pos p hp).ne')
    exact ContDiffAt.comp_contMDiffAt (I := I.prod 𝓘(ℝ)) (f := uncurry u) hlog (hu.smooth p hp)
  eq p hp := by
    have hu_pos : u p.1 p.2 ≠ 0 := (hu.pos p hp).ne'
    have hlog2 : ContDiffAt ℝ 2 Real.log (u p.1 p.2) :=
      Real.contDiffOn_log.contDiffAt (isOpen_compl_singleton.mem_nhds hu_pos)
    have hu_sp : ContMDiffAt I 𝓘(ℝ) 2 (fun y ↦ u y p.2) p.1 :=
      (contMDiffAt_slice_space (hu.smooth p hp)).of_le (by simp)
    have hlap : weightedLaplacian I φ (fun y ↦ Real.log (u y p.2)) p.1 =
        weightedLaplacian I φ (fun y ↦ u y p.2) p.1 / u p.1 p.2 -
          ‖mgradient I (fun y ↦ u y p.2) p.1‖ ^ 2 / u p.1 p.2 ^ 2 := by
      have hdd : deriv (deriv Real.log) (u p.1 p.2) = -(u p.1 p.2 ^ 2)⁻¹ := by
        rw [Real.deriv_log', deriv_inv]
      change weightedLaplacian I φ (Real.log ∘ fun y ↦ u y p.2) p.1 = _
      rw [weightedLaplacian_comp_of_contDiffAt I φ hlog2 hu_sp, Real.deriv_log, hdd]
      ring
    have hgrad : ‖mgradient I (fun y ↦ Real.log (u y p.2)) p.1‖ ^ 2 =
        ‖mgradient I (fun y ↦ u y p.2) p.1‖ ^ 2 / u p.1 p.2 ^ 2 := by
      rw [mgradient_log (hu_sp.mdifferentiableAt two_ne_zero), norm_smul, Real.norm_eq_abs,
        mul_pow, sq_abs, inv_pow, div_eq_inv_mul]
    have ht : deriv (fun s ↦ Real.log (u p.1 s)) p.2 =
        deriv (fun s ↦ u p.1 s) p.2 / u p.1 p.2 := by
      have hd := (hasDerivAt_slice_time (by simp) (hu.smooth p hp)).log hu_pos
      simpa only [div_eq_mul_inv] using hd.deriv
    have heq := hu.eq p hp
    rw [hlap, hgrad, ht, heq]
    field_simp [hu_pos]
    ring

/-- **Combined shifted log reduction (Eq. (2.2), label: `lemequ`, `main.tex:337-339`):** if `u`
solves `u_t = Δ_φ u - a u log u - b u` with `a ≠ 0`, then `f(x, t) := log u(x, t) + b / a` solves
`Δ_φ f - f_t + ‖∇f‖² - a f = 0` on `Q_{R,T}`. -/
theorem isLogDiffusionSol_shift (φ : M → ℝ) {a b : ℝ} {x₀ : M} {t₀ R T : ℝ}
    {u : M → ℝ → ℝ} (ha : a ≠ 0) (hu : IsNonlinearDiffusionSol I φ a b x₀ t₀ R T u) :
    IsLogDiffusionSol I φ a x₀ t₀ R T (fun x t ↦ Real.log (u x t) + b / a) := by
  have hv := isLogDiffusionSol_of_isNonlinearDiffusionSol_zero I φ
    (isNonlinearDiffusionSol_shift I φ ha hu)
  refine ⟨fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · have hlog : ContDiffAt ℝ ∞ Real.log (u p.1 p.2) :=
      Real.contDiffOn_log.contDiffAt (isOpen_compl_singleton.mem_nhds (hu.pos p hp).ne')
    exact (ContDiffAt.comp_contMDiffAt (I := I.prod 𝓘(ℝ)) (f := uncurry u)
      hlog (hu.smooth p hp)).add contMDiffAt_const
  · have hev_sp : (fun y ↦ Real.log (u y p.2) + b / a) =ᶠ[𝓝 p.1]
        (fun y ↦ Real.log (Real.exp (b / a) * u y p.2)) := by
      have hsp_pos : ∀ᶠ y in 𝓝 p.1, 0 < u y p.2 :=
        ((contMDiffAt_slice_space (hu.smooth p hp)).continuousAt).eventually
          (isOpen_Ioi.mem_nhds (hu.pos p hp))
      filter_upwards [hsp_pos] with y hy
      rw [Real.log_mul (Real.exp_pos _).ne' hy.ne', Real.log_exp, add_comm]
    have hev_t : (fun s ↦ Real.log (u p.1 s) + b / a) =ᶠ[𝓝 p.2]
        (fun s ↦ Real.log (Real.exp (b / a) * u p.1 s)) := by
      have ht_pos : ∀ᶠ s in 𝓝 p.2, 0 < u p.1 s :=
        ((hasDerivAt_slice_time (by simp) (hu.smooth p hp)).continuousAt).eventually
          (isOpen_Ioi.mem_nhds (hu.pos p hp))
      filter_upwards [ht_pos] with s hs
      rw [Real.log_mul (Real.exp_pos _).ne' hs.ne', Real.log_exp, add_comm]
    have hf_sp : ContMDiffAt I 𝓘(ℝ) 2 (fun y ↦ Real.log (u y p.2) + b / a) p.1 := by
      have hlog : ContDiffAt ℝ 2 Real.log (u p.1 p.2) :=
        Real.contDiffOn_log.contDiffAt (isOpen_compl_singleton.mem_nhds (hu.pos p hp).ne')
      have hu2 : ContMDiffAt I 𝓘(ℝ) 2 (fun y ↦ u y p.2) p.1 :=
        (contMDiffAt_slice_space (hu.smooth p hp)).of_le (by norm_num)
      exact (ContDiffAt.comp_contMDiffAt (I := I) (f := fun y ↦ u y p.2)
        hlog hu2).add contMDiffAt_const
    have hv_sp : ContMDiffAt I 𝓘(ℝ) 2
        (fun y ↦ Real.log (Real.exp (b / a) * u y p.2)) p.1 :=
      (contMDiffAt_slice_space (hv.smooth p hp)).of_le (by norm_num)
    have hlap : weightedLaplacian I φ (fun y ↦ Real.log (u y p.2) + b / a) p.1 =
        weightedLaplacian I φ (fun y ↦ Real.log (Real.exp (b / a) * u y p.2)) p.1 :=
      weightedLaplacian_congr_of_eventuallyEq I φ hev_sp hf_sp hv_sp
    have hgrad : mgradient I (fun y ↦ Real.log (u y p.2) + b / a) p.1 =
        mgradient I (fun y ↦ Real.log (Real.exp (b / a) * u y p.2)) p.1 :=
      mgradient_eq_of_eventuallyEq hev_sp
    have hdt : deriv (fun s ↦ Real.log (u p.1 s) + b / a) p.2 =
        deriv (fun s ↦ Real.log (Real.exp (b / a) * u p.1 s)) p.2 :=
      hev_t.deriv_eq
    have hval : Real.log (u p.1 p.2) + b / a =
        Real.log (Real.exp (b / a) * u p.1 p.2) := by
      rw [Real.log_mul (Real.exp_pos _).ne' (hu.pos p hp).ne', Real.log_exp, add_comm]
    rw [hlap, hgrad, hdt, hval]
    exact hv.eq p hp

end ShiftAndLogEquation

/-! ### 3. Auxiliary quotient `wuOmega` (Eq. (2.3)) and Lemma 2.1 -/

section WuOmegaAndBochner

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

section OmegaDef

variable [IsManifold I 1 M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- Auxiliary gradient quotient `ω(x, t) := ‖∇ f(x, t)‖² / (α - f(x, t))²`
(Eq. (2.3), label: `lemmaequ2`, `main.tex:349-352`). -/
def wuOmega (α : ℝ) (f : M → ℝ → ℝ) (x : M) (t : ℝ) : ℝ :=
  ‖mgradient I (fun y ↦ f y t) x‖ ^ 2 / (α - f x t) ^ 2

theorem wuOmega_def (α : ℝ) (f : M → ℝ → ℝ) :
    wuOmega I α f = fun x t ↦ ‖mgradient I (fun y ↦ f y t) x‖ ^ 2 / (α - f x t) ^ 2 := by
  ext x t
  rw [wuOmega]

@[simp]
theorem wuOmega_apply (α : ℝ) (f : M → ℝ → ℝ) (x : M) (t : ℝ) :
    wuOmega I α f x t = ‖mgradient I (fun y ↦ f y t) x‖ ^ 2 / (α - f x t) ^ 2 := by
  rw [wuOmega]

theorem wuOmega_nonneg (α : ℝ) (f : M → ℝ → ℝ) (x : M) (t : ℝ) :
    0 ≤ wuOmega I α f x t := by
  rw [wuOmega_apply]
  positivity

end OmegaDef

section OmegaCalculus

variable [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

theorem contMDiffAt_wuOmega {α : ℝ} {f : M → ℝ → ℝ} {x : M} {t : ℝ}
    (hf : ContMDiffAt (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (uncurry f) (x, t))
    (hD : α - f x t ≠ 0) :
    ContMDiffAt I 𝓘(ℝ) 2 (fun y ↦ wuOmega I α f y t) x := by
  have hf_sp : ContMDiffAt I 𝓘(ℝ) ∞ (fun y ↦ f y t) x := contMDiffAt_slice_space hf
  have hgn : ContMDiffAt I 𝓘(ℝ) 2 (fun y ↦ ‖mgradient I (fun z ↦ f z t) y‖ ^ 2) x := by
    have hin := contMDiffAt_inner_mgradient_local I (n := 2)
      (hf_sp.of_le (by simp)) (hf_sp.of_le (by simp))
    simpa only [Nat.cast_ofNat, real_inner_self_eq_norm_sq] using hin
  have hinv_k : ContDiffAt ℝ 2 (fun s : ℝ ↦ (α - s)⁻¹ ^ 2) (f x t) :=
    ((contDiffAt_inv ℝ hD).comp (f x t) (contDiffAt_const.sub contDiffAt_id)).pow 2
  have hinv : ContMDiffAt I 𝓘(ℝ) 2 (fun y ↦ (α - f y t)⁻¹ ^ 2) x :=
    ContDiffAt.comp_contMDiffAt (I := I) (f := fun y ↦ f y t) hinv_k (hf_sp.of_le (by norm_num))
  have heq : (fun y ↦ wuOmega I α f y t) =
      fun y ↦ ‖mgradient I (fun z ↦ f z t) y‖ ^ 2 * (α - f y t)⁻¹ ^ 2 := by
    ext y; rw [wuOmega_apply, div_eq_mul_inv, inv_pow]
  rw [heq]
  exact hgn.mul hinv

theorem mgradient_wuOmega {α : ℝ} {f : M → ℝ → ℝ} {x : M} {t : ℝ}
    (hf : ContMDiffAt (I.prod 𝓘(ℝ)) 𝓘(ℝ) 2 (uncurry f) (x, t))
    (hD : α - f x t ≠ 0) :
    mgradient I (fun y ↦ wuOmega I α f y t) x =
      (2 / (α - f x t) ^ 2) • hessianGrad I (fun y ↦ f y t) x +
        (2 * ‖mgradient I (fun y ↦ f y t) x‖ ^ 2 / (α - f x t) ^ 3) •
          mgradient I (fun y ↦ f y t) x := by
  let _ : IsManifold I ((1 : ℕ∞ω) + 1) M := by
    simpa only [one_add_one_eq_two] using (inferInstance : IsManifold I 2 M)
  have hf_sp : ContMDiffAt I 𝓘(ℝ) 2 (fun y ↦ f y t) x := contMDiffAt_slice_space hf
  have hgrad_c : ContMDiffAt I 𝓘(ℝ) 1 (fun y ↦ ‖mgradient I (fun z ↦ f z t) y‖ ^ 2) x := by
    have hin := contMDiffAt_inner_mgradient_local I (n := 1)
      (by simpa only [Nat.cast_one, one_add_one_eq_two] using hf_sp)
      (by simpa only [Nat.cast_one, one_add_one_eq_two] using hf_sp)
    simpa only [Nat.cast_one, real_inner_self_eq_norm_sq] using hin
  have hgrad_d : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ ‖mgradient I (fun z ↦ f z t) y‖ ^ 2) x :=
    hgrad_c.mdifferentiableAt one_ne_zero
  have hden_d : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ (α - f y t) ^ 2) x :=
    ((contMDiffAt_const.sub hf_sp).pow 2).mdifferentiableAt two_ne_zero
  have hg_val : mgradient I (fun y ↦ ‖mgradient I (fun z ↦ f z t) y‖ ^ 2) x =
      (2 : ℝ) • hessianGrad I (fun y ↦ f y t) x := by
    rw [mgradient_norm_sq_mgradient_eq_two_smul_hessianGrad hf_sp,
      ← Nat.cast_smul_eq_nsmul ℝ 2, Nat.cast_ofNat]
  have hden_val : mgradient I (fun y ↦ (α - f y t) ^ 2) x =
      (-2 * (α - f x t)) • mgradient I (fun y ↦ f y t) x := by
    have hd : HasDerivAt (fun s : ℝ ↦ (α - s) ^ 2) (-2 * (α - f x t)) (f x t) := by
      have hsub : HasDerivAt (fun s : ℝ ↦ α - s) (-1) (f x t) := by
        simpa only [zero_sub] using (hasDerivAt_const (f x t) α).fun_sub (hasDerivAt_id' (f x t))
      simpa only [Nat.cast_ofNat, pow_one] using ((hsub.fun_pow 2).congr_deriv (by ring))
    change mgradient I ((fun s : ℝ ↦ (α - s) ^ 2) ∘ fun y ↦ f y t) x = _
    exact mgradient_comp_hasDerivAt hd (hf_sp.mdifferentiableAt two_ne_zero)
  have hdiv := mgradient_div_of_mdifferentiableAt I hgrad_d hden_d (pow_ne_zero 2 hD)
  have heq : (fun y ↦ wuOmega I α f y t) =
      fun y ↦ ‖mgradient I (fun z ↦ f z t) y‖ ^ 2 / (α - f y t) ^ 2 := by
    ext y; rw [wuOmega_apply]
  rw [heq, hdiv, hg_val, hden_val, smul_smul, smul_smul, sub_eq_add_neg, ← neg_smul]
  congr 1
  · congr 1; ring
  · congr 1; field_simp [hD]

theorem inner_mgradient_wuOmega {α : ℝ} {f : M → ℝ → ℝ} {x : M} {t : ℝ}
    (hf : ContMDiffAt (I.prod 𝓘(ℝ)) 𝓘(ℝ) 2 (uncurry f) (x, t))
    (hD : α - f x t ≠ 0) :
    inner ℝ (mgradient I (fun y ↦ f y t) x) (mgradient I (fun y ↦ wuOmega I α f y t) x) =
      2 * infinityLaplacian I (fun y ↦ f y t) x / (α - f x t) ^ 2 +
        2 * ‖mgradient I (fun y ↦ f y t) x‖ ^ 4 / (α - f x t) ^ 3 := by
  have hih : inner ℝ (mgradient I (fun y ↦ f y t) x) (hessianGrad I (fun y ↦ f y t) x) =
      infinityLaplacian I (fun y ↦ f y t) x :=
    (real_inner_comm _ _).trans (infinityLaplacian_eq_inner_hessianGrad I (fun y ↦ f y t) x).symm
  rw [mgradient_wuOmega I hf hD, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    hih, real_inner_self_eq_norm_sq]
  ring

theorem weightedLaplacian_wuOmega [T2Space M] (φ : M → ℝ) {α : ℝ} {f : M → ℝ → ℝ} {x : M}
    {t : ℝ} (hx : x ∉ I.boundary M) (hφ : ContMDiffAt I 𝓘(ℝ) 2 φ x)
    (hf : ContMDiffAt (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (uncurry f) (x, t))
    (hD : α - f x t ≠ 0) :
    weightedLaplacian I φ (fun y ↦ wuOmega I α f y t) x =
      2 * hessianSqNorm I (fun y ↦ f y t) x / (α - f x t) ^ 2 +
        2 * inner ℝ (mgradient I (fun y ↦ f y t) x)
          (mgradient I (weightedLaplacian I φ (fun y ↦ f y t)) x) / (α - f x t) ^ 2 +
        2 * bakryEmeryRicci I φ x (mgradient I (fun y ↦ f y t) x)
          (mgradient I (fun y ↦ f y t) x) / (α - f x t) ^ 2 +
        8 * infinityLaplacian I (fun y ↦ f y t) x / (α - f x t) ^ 3 +
        2 * ‖mgradient I (fun y ↦ f y t) x‖ ^ 2 *
          weightedLaplacian I φ (fun y ↦ f y t) x / (α - f x t) ^ 3 +
        6 * ‖mgradient I (fun y ↦ f y t) x‖ ^ 4 / (α - f x t) ^ 4 := by
  have hf_sp : ContMDiffAt I 𝓘(ℝ) ∞ (fun y ↦ f y t) x := contMDiffAt_slice_space hf
  have hf2 : ContMDiffAt I 𝓘(ℝ) 2 (fun y ↦ f y t) x := hf_sp.of_le (by simp)
  have hf3 : ContMDiffAt I 𝓘(ℝ) 3 (fun y ↦ f y t) x := hf_sp.of_le (by simp)
  have hgn2 : ContMDiffAt I 𝓘(ℝ) 2 (fun y ↦ ‖mgradient I (fun z ↦ f z t) y‖ ^ 2) x := by
    have hin := contMDiffAt_inner_mgradient_local I (n := 2)
      (hf_sp.of_le (by simp)) (hf_sp.of_le (by simp))
    simpa only [Nat.cast_ofNat, real_inner_self_eq_norm_sq] using hin
  let k : ℝ → ℝ := fun s ↦ (α - s)⁻¹ ^ 2
  have hk_cd : ContDiffAt ℝ 2 k (f x t) :=
    ((contDiffAt_inv ℝ hD).comp (f x t) (contDiffAt_const.sub contDiffAt_id)).pow 2
  have hk1 : HasDerivAt k (2 / (α - f x t) ^ 3) (f x t) := by
    have hsub : HasDerivAt (fun s : ℝ ↦ α - s) (-1) (f x t) := by
      simpa only [zero_sub] using (hasDerivAt_const (f x t) α).fun_sub (hasDerivAt_id' (f x t))
    have hpow := (hsub.fun_inv hD).fun_pow 2
    refine hpow.congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
    field_simp [hD]
  have hk1_fn : deriv k =ᶠ[𝓝 (f x t)] fun s ↦ 2 * (α - s)⁻¹ ^ 3 := by
    have hne : ∀ᶠ s in 𝓝 (f x t), α - s ≠ 0 :=
      (continuousAt_const.sub continuousAt_id).eventually_ne hD
    filter_upwards [hne] with s hs
    have hsub : HasDerivAt (fun r : ℝ ↦ α - r) (-1) s := by
      simpa only [zero_sub] using (hasDerivAt_const s α).fun_sub (hasDerivAt_id' s)
    have hd := (hsub.fun_inv hs).fun_pow 2
    change deriv (fun r ↦ (α - r)⁻¹ ^ 2) s = 2 * (α - s)⁻¹ ^ 3
    rw [hd.deriv]
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
    field_simp [hs]
  have hk2 : deriv (deriv k) (f x t) = 6 / (α - f x t) ^ 4 := by
    have hsub : HasDerivAt (fun s : ℝ ↦ α - s) (-1) (f x t) := by
      simpa only [zero_sub] using (hasDerivAt_const (f x t) α).fun_sub (hasDerivAt_id' (f x t))
    have hd2 : HasDerivAt (fun s : ℝ ↦ 2 * (α - s)⁻¹ ^ 3) (6 / (α - f x t) ^ 4) (f x t) := by
      have hpow := ((hsub.fun_inv hD).fun_pow 3).const_mul 2
      refine hpow.congr_deriv ?_
      simp only [Nat.cast_ofNat, Nat.reduceSub]
      field_simp [hD]; ring
    rw [hk1_fn.deriv_eq, hd2.deriv]
  have hr2 : ContMDiffAt I 𝓘(ℝ) 2 (k ∘ fun y ↦ f y t) x :=
    ContDiffAt.comp_contMDiffAt (I := I) (f := fun y ↦ f y t) hk_cd hf2
  have hmul := weightedLaplacian_mul_of_contMDiffAt I φ hgn2 hr2
  have hω_eq : (fun y ↦ wuOmega I α f y t) =
      fun y ↦ ‖mgradient I (fun z ↦ f z t) y‖ ^ 2 * (k ∘ fun z ↦ f z t) y := by
    ext y; simp [wuOmega_apply, k, div_eq_mul_inv, inv_pow]
  have hlap_r : weightedLaplacian I φ (k ∘ fun y ↦ f y t) x =
      (2 / (α - f x t) ^ 3) * weightedLaplacian I φ (fun y ↦ f y t) x +
        (6 / (α - f x t) ^ 4) * ‖mgradient I (fun y ↦ f y t) x‖ ^ 2 := by
    rw [weightedLaplacian_comp_of_contDiffAt I φ hk_cd hf2, hk1.deriv, hk2]
  have hgrad_r : mgradient I (k ∘ fun y ↦ f y t) x =
      (2 / (α - f x t) ^ 3) • mgradient I (fun y ↦ f y t) x :=
    mgradient_comp_hasDerivAt hk1 (hf2.mdifferentiableAt two_ne_zero)
  have hgrad_g : mgradient I (fun y ↦ ‖mgradient I (fun z ↦ f z t) y‖ ^ 2) x =
      (2 : ℝ) • hessianGrad I (fun y ↦ f y t) x := by
    rw [mgradient_norm_sq_mgradient_eq_two_smul_hessianGrad hf2,
      ← Nat.cast_smul_eq_nsmul ℝ 2, Nat.cast_ofNat]
  have hboch := weightedLaplacian_norm_sq_mgradient_of_contMDiffAt_three hx hφ hf3
  have hboch2 : weightedLaplacian I φ (fun y ↦ ‖mgradient I (fun z ↦ f z t) y‖ ^ 2) x =
      2 * hessianSqNorm I (fun y ↦ f y t) x +
        2 * inner ℝ (mgradient I (fun y ↦ f y t) x)
          (mgradient I (weightedLaplacian I φ (fun y ↦ f y t)) x) +
        2 * bakryEmeryRicci I φ x (mgradient I (fun y ↦ f y t) x)
          (mgradient I (fun y ↦ f y t) x) := by
    linarith
  have hcross : inner ℝ (mgradient I (fun y ↦ ‖mgradient I (fun z ↦ f z t) y‖ ^ 2) x)
      (mgradient I (k ∘ fun y ↦ f y t) x) =
      4 / (α - f x t) ^ 3 * infinityLaplacian I (fun y ↦ f y t) x := by
    rw [hgrad_g, hgrad_r, real_inner_smul_left, real_inner_smul_right,
      ← infinityLaplacian_eq_inner_hessianGrad]
    ring
  rw [hω_eq, hmul, hlap_r, hboch2, hcross]
  simp only [k, Function.comp_apply]
  field_simp [hD]
  ring

end OmegaCalculus

section OmegaTimeDeriv

variable [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

theorem hasDerivAt_wuOmega {α : ℝ} {f : M → ℝ → ℝ} {x : M} {t : ℝ}
    (hf : ContMDiffAt (I.prod 𝓘(ℝ)) 𝓘(ℝ) 2 (uncurry f) (x, t))
    (hD : α - f x t ≠ 0) :
    HasDerivAt (fun s ↦ wuOmega I α f x s)
      ((2 * inner ℝ (mgradient I (fun y ↦ f y t) x)
          (mgradient I (fun y ↦ deriv (fun s ↦ f y s) t) x) * (α - f x t) ^ 2 +
        2 * ‖mgradient I (fun y ↦ f y t) x‖ ^ 2 * (α - f x t) *
          deriv (fun s ↦ f x s) t) / (α - f x t) ^ 4) t := by
  have hgn := hasDerivAt_norm_sq_mgradient hf
  have hft := hasDerivAt_slice_time (by simp) hf
  have hden : HasDerivAt (fun s ↦ (α - f x s) ^ 2)
      (-2 * (α - f x t) * deriv (fun s ↦ f x s) t) t := by
    have hsub : HasDerivAt (fun s ↦ α - f x s) (-deriv (fun s ↦ f x s) t) t := by
      simpa only [zero_sub] using (hasDerivAt_const t α).fun_sub hft
    simpa only [Nat.cast_ofNat, pow_one] using ((hsub.fun_pow 2).congr_deriv (by ring))
  have hdiv := hgn.div hden (pow_ne_zero 2 hD)
  have heq : (fun s ↦ wuOmega I α f x s) =
      fun s ↦ ‖mgradient I (fun y ↦ f y s) x‖ ^ 2 / (α - f x s) ^ 2 := by
    ext s; rw [wuOmega_apply]
  rw [heq]
  refine hdiv.congr_deriv ?_
  ring

end OmegaTimeDeriv

end WuOmegaAndBochner

section BochnerLemmaProof

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Exact time derivative (Eq. (2.8), label: `derivatt`, `main.tex:398-407`) of `wuOmega` along
a solution to Eq. (2.2). -/
theorem hasDerivAt_wuOmega_of_isLogDiffusionSol {φ : M → ℝ} {a : ℝ} {x₀ : M} {t₀ R T α : ℝ}
    {f : M → ℝ → ℝ} (hφ : ContMDiff I 𝓘(ℝ) 2 φ)
    (hf : IsLogDiffusionSol I φ a x₀ t₀ R T f)
    {x : M} {t : ℝ} (hxt : (x, t) ∈ parabolicCylinder x₀ t₀ R T)
    (hD : α - f x t ≠ 0) :
    HasDerivAt (fun s ↦ wuOmega I α f x s)
      (2 * inner ℝ (mgradient I (fun y ↦ f y t) x)
          (mgradient I (weightedLaplacian I φ (fun y ↦ f y t)) x) / (α - f x t) ^ 2 +
        4 * infinityLaplacian I (fun y ↦ f y t) x / (α - f x t) ^ 2 -
        2 * a * ‖mgradient I (fun y ↦ f y t) x‖ ^ 2 / (α - f x t) ^ 2 +
        2 * ‖mgradient I (fun y ↦ f y t) x‖ ^ 2 *
          weightedLaplacian I φ (fun y ↦ f y t) x / (α - f x t) ^ 3 +
        2 * ‖mgradient I (fun y ↦ f y t) x‖ ^ 4 / (α - f x t) ^ 3 -
        2 * a * f x t * ‖mgradient I (fun y ↦ f y t) x‖ ^ 2 / (α - f x t) ^ 3) t := by
  have hf_sm := hf.smooth (x, t) hxt
  have hhd := hasDerivAt_wuOmega I (hf_sm.of_le (by simp)) hD
  have hx_ball : x ∈ Metric.ball x₀ R := (mem_parabolicCylinder.mp hxt).1
  have ht_mem : t ∈ Set.Icc (t₀ - T) t₀ := (mem_parabolicCylinder.mp hxt).2
  have hev_dt : (fun y ↦ deriv (fun s ↦ f y s) t) =ᶠ[𝓝 x]
      (fun y ↦ weightedLaplacian I φ (fun z ↦ f z t) y +
        ‖mgradient I (fun z ↦ f z t) y‖ ^ 2 - a * f y t) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hx_ball] with y hy
    have hy_cyl : (y, t) ∈ parabolicCylinder x₀ t₀ R T :=
      mem_parabolicCylinder.mpr ⟨hy, ht_mem⟩
    linarith [hf.eq (y, t) hy_cyl]
  have hf_sp : ContMDiffAt I 𝓘(ℝ) ∞ (fun y ↦ f y t) x := contMDiffAt_slice_space hf_sm
  have hw_c : ContMDiffAt I 𝓘(ℝ) 1 (weightedLaplacian I φ (fun z ↦ f z t)) x :=
    contMDiffAt_weightedLaplacian_one I (hφ x) (hf_sp.of_le (by simp))
  have hw_d : MDifferentiableAt I 𝓘(ℝ) (weightedLaplacian I φ (fun z ↦ f z t)) x :=
    hw_c.mdifferentiableAt one_ne_zero
  have hgn_c : ContMDiffAt I 𝓘(ℝ) 1 (fun y ↦ ‖mgradient I (fun z ↦ f z t) y‖ ^ 2) x := by
    have hin := contMDiffAt_inner_mgradient_local I (n := 1)
      (hf_sp.of_le (by simp)) (hf_sp.of_le (by simp))
    simpa only [Nat.cast_one, real_inner_self_eq_norm_sq] using hin
  have hgn_d : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ ‖mgradient I (fun z ↦ f z t) y‖ ^ 2) x :=
    hgn_c.mdifferentiableAt one_ne_zero
  have hwgn_d : MDifferentiableAt I 𝓘(ℝ)
      (fun y ↦ weightedLaplacian I φ (fun z ↦ f z t) y +
        ‖mgradient I (fun z ↦ f z t) y‖ ^ 2) x :=
    (hw_c.add hgn_c).mdifferentiableAt one_ne_zero
  have haf_d : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ a * f y t) x :=
    (contMDiffAt_const.mul (hf_sp.of_le (by simp))).mdifferentiableAt two_ne_zero
  have hgrad_dt : mgradient I (fun y ↦ deriv (fun s ↦ f y s) t) x =
      mgradient I (weightedLaplacian I φ (fun z ↦ f z t)) x +
        (2 : ℝ) • hessianGrad I (fun z ↦ f z t) x - a • mgradient I (fun z ↦ f z t) x := by
    rw [mgradient_eq_of_eventuallyEq hev_dt,
      mgradient_sub_of_mdifferentiableAt I hwgn_d haf_d,
      mgradient_add_of_mdifferentiableAt I hw_d hgn_d,
      mgradient_norm_sq_mgradient_eq_two_smul_hessianGrad (hf_sp.of_le (by simp)),
      ← Nat.cast_smul_eq_nsmul ℝ 2, Nat.cast_ofNat,
      mgradient_smul_of_mdifferentiableAt I]
  have hdt_x : deriv (fun s ↦ f x s) t =
      weightedLaplacian I φ (fun z ↦ f z t) x + ‖mgradient I (fun z ↦ f z t) x‖ ^ 2 -
        a * f x t := by
    linarith [hf.eq (x, t) hxt]
  have hih : inner ℝ (mgradient I (fun y ↦ f y t) x) (hessianGrad I (fun z ↦ f z t) x) =
      infinityLaplacian I (fun y ↦ f y t) x :=
    (real_inner_comm _ _).trans (infinityLaplacian_eq_inner_hessianGrad I (fun y ↦ f y t) x).symm
  refine hhd.congr_deriv ?_
  rw [hgrad_dt, hdt_x, inner_sub_right, inner_add_right, real_inner_smul_right,
    real_inner_smul_right, hih, real_inner_self_eq_norm_sq]
  field_simp [hD]
  ring

/-- `m`-Bakry–Émery Ricci curvature lower bound implies the `∞`-Bakry–Émery Ricci lower bound,
handling both `m = dim M` and `m > dim M`. -/
theorem bakryEmeryRicci_ge_of_bakryEmeryRicciLowerBound {φ : M → ℝ} {m K : ℝ}
    (hm_ric : BakryEmeryRicciLowerBound I φ m K) (x : M) (v : TangentSpace I x) :
    -K * ‖v‖ ^ 2 ≤ bakryEmeryRicci I φ x v v := by
  rcases eq_or_lt_of_le hm_ric.finrank_le with h_eq | h_lt
  · have hm0 : m - (Module.finrank ℝ E : ℝ) = 0 := by linarith
    have hge := hm_ric.ricci_ge x v
    rwa [hm0, bakryEmeryRicciDim_apply, inv_zero, zero_mul, sub_zero] at hge
  · have hm_pos : 0 < m - (Module.finrank ℝ E : ℝ) := sub_pos.mpr h_lt
    exact (hm_ric.ricci_ge x v).trans (bakryEmeryRicciDim_le_bakryEmeryRicci hm_pos x v)

/-- **Bochner Lemma 2.1 (Eq. (2.4), label: `Le11`, label: `lemmaequ3`, `main.tex:342-363`)**
under `∞`-Bakry–Émery Ricci curvature bound, valid for all `a : ℝ` (including `a = 0`). -/
theorem lemma_le11_of_bakryEmeryRicci [I.Boundaryless] {φ : M → ℝ} {a : ℝ} {x₀ : M}
    {t₀ R T K α : ℝ} {f : M → ℝ → ℝ}
    (hφ : ContMDiff I 𝓘(ℝ) 2 φ)
    (hRic : ∀ y ∈ Metric.ball x₀ R, ∀ v : TangentSpace I y,
      -K * ‖v‖ ^ 2 ≤ bakryEmeryRicci I φ y v v)
    (hf : IsLogDiffusionSol I φ a x₀ t₀ R T f)
    {x : M} {t : ℝ} (hxt : (x, t) ∈ parabolicCylinder x₀ t₀ R T)
    (hD : α - f x t ≠ 0) :
    weightedLaplacian I φ (fun y ↦ wuOmega I α f y t) x -
        deriv (fun s ↦ wuOmega I α f x s) t ≥
      (2 * (1 - α) + 2 * f x t) / (α - f x t) *
          inner ℝ (mgradient I (fun y ↦ f y t) x) (mgradient I (fun y ↦ wuOmega I α f y t) x) +
        2 * (α - f x t) * wuOmega I α f x t ^ 2 +
        2 * (a - K) * wuOmega I α f x t +
        2 * a * f x t / (α - f x t) * wuOmega I α f x t := by
  have hx_not_bdy : x ∉ I.boundary M := by
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty]
    exact Set.notMem_empty x
  have hf_sm := hf.smooth (x, t) hxt
  have hlap := weightedLaplacian_wuOmega I φ hx_not_bdy (hφ x) hf_sm hD
  have hdt := (hasDerivAt_wuOmega_of_isLogDiffusionSol I hφ hf hxt hD).deriv
  have hgw := inner_mgradient_wuOmega I (hf_sm.of_le (by simp)) hD
  have hric_pt := hRic x (mem_parabolicCylinder.mp hxt).1 (mgradient I (fun y ↦ f y t) x)
  set D := α - f x t
  set N2 := ‖mgradient I (fun y ↦ f y t) x‖ ^ 2
  set Hsq := hessianSqNorm I (fun y ↦ f y t) x
  set I0 := infinityLaplacian I (fun y ↦ f y t) x
  set Rc := bakryEmeryRicci I φ x (mgradient I (fun y ↦ f y t) x) (mgradient I (fun y ↦ f y t) x)
  have hquad : 0 ≤ D ^ 2 * Hsq + 2 * D * I0 + N2 ^ 2 := by
    have hI : I0 ^ 2 ≤ Hsq * N2 ^ 2 := by
      simpa only [I0, Hsq, N2, show (‖mgradient I (fun y ↦ f y t) x‖ ^ 2) ^ 2 =
        ‖mgradient I (fun y ↦ f y t) x‖ ^ 4 by ring] using
        infinityLaplacian_sq_le_hessianSqNorm_mul_norm_pow_four I (fun y ↦ f y t) x
    have hH_nn : 0 ≤ Hsq := hessianSqNorm_nonneg I (fun y ↦ f y t) x
    rcases eq_or_lt_of_le hH_nn with hH0 | hHpos
    · have hI0 : I0 = 0 := pow_eq_zero_iff two_ne_zero |>.mp
        (le_antisymm (by simpa only [← hH0, zero_mul] using hI) (sq_nonneg _))
      rw [← hH0, hI0]
      nlinarith [sq_nonneg N2]
    · have hmul : 0 ≤ Hsq * (D ^ 2 * Hsq + 2 * D * I0 + N2 ^ 2) := by
        nlinarith [sq_nonneg (D * Hsq + I0), hI]
      exact nonneg_of_mul_nonneg_right hmul hHpos
  have hterm1 : 0 ≤ 2 * (D ^ 2 * Hsq + 2 * D * I0 + N2 ^ 2) / D ^ 4 := by positivity
  have hterm2 : 0 ≤ 2 * (Rc + K * N2) / D ^ 2 := by
    have hRK : 0 ≤ Rc + K * N2 := by linarith
    positivity
  have hdiff : weightedLaplacian I φ (fun y ↦ wuOmega I α f y t) x -
        deriv (fun s ↦ wuOmega I α f x s) t -
      ((2 * (1 - α) + 2 * f x t) / D *
          inner ℝ (mgradient I (fun y ↦ f y t) x) (mgradient I (fun y ↦ wuOmega I α f y t) x) +
        2 * D * wuOmega I α f x t ^ 2 +
        2 * (a - K) * wuOmega I α f x t +
        2 * a * f x t / D * wuOmega I α f x t) =
      2 * (D ^ 2 * Hsq + 2 * D * I0 + N2 ^ 2) / D ^ 4 + 2 * (Rc + K * N2) / D ^ 2 := by
    have hαf : 2 * (1 - α) + 2 * f x t = 2 - 2 * D := by dsimp only [D]; ring
    rw [hlap, hdt, hgw, wuOmega_apply, hαf]
    dsimp only [D, N2, Hsq, I0, Rc]
    field_simp [hD]
    ring
  linarith

/-- **Bochner Lemma 2.1 (Eqs. (2.3)–(2.4), label: `Le11`, label: `lemmaequ3`,
`main.tex:342-363`):** under `BakryEmeryRicciLowerBound I φ m K`, valid for all `a : ℝ`
(including `a = 0`). -/
theorem lemma_le11 [I.Boundaryless] {φ : M → ℝ} {a : ℝ} {x₀ : M}
    {t₀ R T m K α δ : ℝ} {f : M → ℝ → ℝ}
    (hφ : ContMDiff I 𝓘(ℝ) 2 φ)
    (hm_ric : BakryEmeryRicciLowerBound I φ m K)
    (hf : IsLogDiffusionSol I φ a x₀ t₀ R T f)
    (hδ : 0 < δ) (hbound : ∀ p ∈ parabolicCylinder x₀ t₀ R T, δ ≤ α - f p.1 p.2)
    {x : M} {t : ℝ} (hxt : (x, t) ∈ parabolicCylinder x₀ t₀ R T) :
    weightedLaplacian I φ (fun y ↦ wuOmega I α f y t) x -
        deriv (fun s ↦ wuOmega I α f x s) t ≥
      (2 * (1 - α) + 2 * f x t) / (α - f x t) *
          inner ℝ (mgradient I (fun y ↦ f y t) x) (mgradient I (fun y ↦ wuOmega I α f y t) x) +
        2 * (α - f x t) * wuOmega I α f x t ^ 2 +
        2 * (a - K) * wuOmega I α f x t +
        2 * a * f x t / (α - f x t) * wuOmega I α f x t :=
  lemma_le11_of_bakryEmeryRicci I hφ
    (fun y _ v ↦ bakryEmeryRicci_ge_of_bakryEmeryRicciLowerBound I hm_ric y v)
    hf hxt (lt_of_lt_of_le hδ (hbound (x, t) hxt)).ne'

end BochnerLemmaProof

/-! ### 4. Cutoff product inequality (Eq. (3.1)) -/

section CutoffProductInequality

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private lemma cutoff_product_ineq_core {φ : M → ℝ} {a K α : ℝ} {f ψ : M → ℝ → ℝ}
    {x : M} {t : ℝ}
    (hω_space : ContMDiffAt I 𝓘(ℝ) 2 (fun y ↦ wuOmega I α f y t) x)
    (hω_time : DifferentiableAt ℝ (fun s ↦ wuOmega I α f x s) t)
    (hψ_space : ContMDiffAt I 𝓘(ℝ) 2 (fun y ↦ ψ y t) x)
    (hψ_time : DifferentiableAt ℝ (fun s ↦ ψ x s) t)
    (hψ_pos : 0 < ψ x t)
    (hω_ineq : weightedLaplacian I φ (fun y ↦ wuOmega I α f y t) x -
        deriv (fun s ↦ wuOmega I α f x s) t ≥
      (2 * (1 - α) + 2 * f x t) / (α - f x t) *
          inner ℝ (mgradient I (fun y ↦ f y t) x) (mgradient I (fun y ↦ wuOmega I α f y t) x) +
        2 * (α - f x t) * wuOmega I α f x t ^ 2 +
        2 * (a - K) * wuOmega I α f x t +
        2 * a * f x t / (α - f x t) * wuOmega I α f x t) :
    weightedLaplacian I φ (fun y ↦ ψ y t * wuOmega I α f y t) x -
        (2 * (1 - α) + 2 * f x t) / (α - f x t) *
          inner ℝ (mgradient I (fun y ↦ f y t) x)
            (mgradient I (fun y ↦ ψ y t * wuOmega I α f y t) x) -
        2 / ψ x t *
          inner ℝ (mgradient I (fun y ↦ ψ y t) x)
            (mgradient I (fun y ↦ ψ y t * wuOmega I α f y t) x) -
        deriv (fun s ↦ ψ x s * wuOmega I α f x s) t ≥
      2 * ψ x t * (α - f x t) * wuOmega I α f x t ^ 2 -
        ((2 * (1 - α) + 2 * f x t) / (α - f x t) *
          inner ℝ (mgradient I (fun y ↦ f y t) x) (mgradient I (fun y ↦ ψ y t) x)) *
          wuOmega I α f x t -
        2 * (‖mgradient I (fun y ↦ ψ y t) x‖ ^ 2 / ψ x t) * wuOmega I α f x t +
        weightedLaplacian I φ (fun y ↦ ψ y t) x * wuOmega I α f x t -
        deriv (fun s ↦ ψ x s) t * wuOmega I α f x t +
        2 * (a - K) * ψ x t * wuOmega I α f x t +
        2 * (a * f x t / (α - f x t)) * ψ x t * wuOmega I α f x t := by
  have hψd : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ ψ y t) x := hψ_space.mdifferentiableAt two_ne_zero
  have hωd : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ wuOmega I α f y t) x :=
    hω_space.mdifferentiableAt two_ne_zero
  have hlap : weightedLaplacian I φ (fun y ↦ ψ y t * wuOmega I α f y t) x =
      ψ x t * weightedLaplacian I φ (fun y ↦ wuOmega I α f y t) x +
        wuOmega I α f x t * weightedLaplacian I φ (fun y ↦ ψ y t) x +
        2 * inner ℝ (mgradient I (fun y ↦ ψ y t) x)
          (mgradient I (fun y ↦ wuOmega I α f y t) x) :=
    weightedLaplacian_mul_of_contMDiffAt I φ hψ_space hω_space
  have hgrad : mgradient I (fun y ↦ ψ y t * wuOmega I α f y t) x =
      ψ x t • mgradient I (fun y ↦ wuOmega I α f y t) x +
        wuOmega I α f x t • mgradient I (fun y ↦ ψ y t) x :=
    mgradient_mul_of_mdifferentiableAt I hψd hωd
  have hdt : deriv (fun s ↦ ψ x s * wuOmega I α f x s) t =
      deriv (fun s ↦ ψ x s) t * wuOmega I α f x t +
        ψ x t * deriv (fun s ↦ wuOmega I α f x s) t :=
    (hψ_time.hasDerivAt.mul hω_time.hasDerivAt).deriv
  have hscaled := mul_le_mul_of_nonneg_left hω_ineq hψ_pos.le
  rw [hlap, hgrad, hdt, inner_add_right, inner_add_right, real_inner_smul_right,
    real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq]
  have hψ_ne : ψ x t ≠ 0 := hψ_pos.ne'
  have hident :
      (ψ x t * weightedLaplacian I φ (fun y ↦ wuOmega I α f y t) x +
          wuOmega I α f x t * weightedLaplacian I φ (fun y ↦ ψ y t) x +
          2 * inner ℝ (mgradient I (fun y ↦ ψ y t) x)
            (mgradient I (fun y ↦ wuOmega I α f y t) x)) -
        (2 * (1 - α) + 2 * f x t) / (α - f x t) *
          (ψ x t * inner ℝ (mgradient I (fun y ↦ f y t) x)
              (mgradient I (fun y ↦ wuOmega I α f y t) x) +
            wuOmega I α f x t *
              inner ℝ (mgradient I (fun y ↦ f y t) x) (mgradient I (fun y ↦ ψ y t) x)) -
        2 / ψ x t *
          (ψ x t * inner ℝ (mgradient I (fun y ↦ ψ y t) x)
              (mgradient I (fun y ↦ wuOmega I α f y t) x) +
            wuOmega I α f x t * ‖mgradient I (fun y ↦ ψ y t) x‖ ^ 2) -
        (deriv (fun s ↦ ψ x s) t * wuOmega I α f x t +
          ψ x t * deriv (fun s ↦ wuOmega I α f x s) t) =
      ψ x t * (weightedLaplacian I φ (fun y ↦ wuOmega I α f y t) x -
          deriv (fun s ↦ wuOmega I α f x s) t) -
        ψ x t * ((2 * (1 - α) + 2 * f x t) / (α - f x t) *
          inner ℝ (mgradient I (fun y ↦ f y t) x) (mgradient I (fun y ↦ wuOmega I α f y t) x)) -
        ((2 * (1 - α) + 2 * f x t) / (α - f x t) *
          inner ℝ (mgradient I (fun y ↦ f y t) x) (mgradient I (fun y ↦ ψ y t) x)) *
          wuOmega I α f x t -
        2 * (‖mgradient I (fun y ↦ ψ y t) x‖ ^ 2 / ψ x t) * wuOmega I α f x t +
        weightedLaplacian I φ (fun y ↦ ψ y t) x * wuOmega I α f x t -
        deriv (fun s ↦ ψ x s) t * wuOmega I α f x t := by
    field_simp [hψ_ne]
    ring
  rw [hident]
  have hscaled' : ψ x t * ((2 * (1 - α) + 2 * f x t) / (α - f x t) *
        inner ℝ (mgradient I (fun y ↦ f y t) x) (mgradient I (fun y ↦ wuOmega I α f y t) x)) +
      2 * ψ x t * (α - f x t) * wuOmega I α f x t ^ 2 +
      2 * (a - K) * ψ x t * wuOmega I α f x t +
      2 * (a * f x t / (α - f x t)) * ψ x t * wuOmega I α f x t ≤
      ψ x t * (weightedLaplacian I φ (fun y ↦ wuOmega I α f y t) x -
        deriv (fun s ↦ wuOmega I α f x s) t) := by
    linarith [show ψ x t * ((2 * (1 - α) + 2 * f x t) / (α - f x t) *
          inner ℝ (mgradient I (fun y ↦ f y t) x) (mgradient I (fun y ↦ wuOmega I α f y t) x) +
        2 * (α - f x t) * wuOmega I α f x t ^ 2 +
        2 * (a - K) * wuOmega I α f x t +
        2 * a * f x t / (α - f x t) * wuOmega I α f x t) =
      ψ x t * ((2 * (1 - α) + 2 * f x t) / (α - f x t) *
          inner ℝ (mgradient I (fun y ↦ f y t) x) (mgradient I (fun y ↦ wuOmega I α f y t) x)) +
        2 * ψ x t * (α - f x t) * wuOmega I α f x t ^ 2 +
        2 * (a - K) * ψ x t * wuOmega I α f x t +
        2 * (a * f x t / (α - f x t)) * ψ x t * wuOmega I α f x t by ring]
  linarith

/-- **Cutoff product inequality (Eq. (3.1), label: `lemdx3`, `main.tex:505-516`)** under
`∞`-Bakry–Émery curvature bound. -/
theorem cutoff_product_ineq_of_bakryEmeryRicci [I.Boundaryless] {φ : M → ℝ} {a : ℝ} {x₀ : M}
    {t₀ R T K α : ℝ} {f ψ : M → ℝ → ℝ}
    (hφ : ContMDiff I 𝓘(ℝ) 2 φ)
    (hRic : ∀ y ∈ Metric.ball x₀ R, ∀ v : TangentSpace I y,
      -K * ‖v‖ ^ 2 ≤ bakryEmeryRicci I φ y v v)
    (hf : IsLogDiffusionSol I φ a x₀ t₀ R T f)
    {x : M} {t : ℝ} (hxt : (x, t) ∈ parabolicCylinder x₀ t₀ R T)
    (hD : α - f x t ≠ 0)
    (hψ_space : ContMDiffAt I 𝓘(ℝ) 2 (fun y ↦ ψ y t) x)
    (hψ_time : DifferentiableAt ℝ (fun s ↦ ψ x s) t)
    (hψ_pos : 0 < ψ x t) :
    weightedLaplacian I φ (fun y ↦ ψ y t * wuOmega I α f y t) x -
        (2 * (1 - α) + 2 * f x t) / (α - f x t) *
          inner ℝ (mgradient I (fun y ↦ f y t) x)
            (mgradient I (fun y ↦ ψ y t * wuOmega I α f y t) x) -
        2 / ψ x t *
          inner ℝ (mgradient I (fun y ↦ ψ y t) x)
            (mgradient I (fun y ↦ ψ y t * wuOmega I α f y t) x) -
        deriv (fun s ↦ ψ x s * wuOmega I α f x s) t ≥
      2 * ψ x t * (α - f x t) * wuOmega I α f x t ^ 2 -
        ((2 * (1 - α) + 2 * f x t) / (α - f x t) *
          inner ℝ (mgradient I (fun y ↦ f y t) x) (mgradient I (fun y ↦ ψ y t) x)) *
          wuOmega I α f x t -
        2 * (‖mgradient I (fun y ↦ ψ y t) x‖ ^ 2 / ψ x t) * wuOmega I α f x t +
        weightedLaplacian I φ (fun y ↦ ψ y t) x * wuOmega I α f x t -
        deriv (fun s ↦ ψ x s) t * wuOmega I α f x t +
        2 * (a - K) * ψ x t * wuOmega I α f x t +
        2 * (a * f x t / (α - f x t)) * ψ x t * wuOmega I α f x t :=
  cutoff_product_ineq_core I
    (contMDiffAt_wuOmega I (hf.smooth (x, t) hxt) hD)
    (hasDerivAt_wuOmega I ((hf.smooth (x, t) hxt).of_le (by simp)) hD).differentiableAt
    hψ_space hψ_time hψ_pos
    (lemma_le11_of_bakryEmeryRicci I hφ hRic hf hxt hD)

/-- **Cutoff product inequality (Eq. (3.1), label: `lemdx3`, `main.tex:505-516`)** under
`BakryEmeryRicciLowerBound`. -/
theorem cutoff_product_ineq [I.Boundaryless] {φ : M → ℝ} {a : ℝ} {x₀ : M}
    {t₀ R T m K α δ : ℝ} {f ψ : M → ℝ → ℝ}
    (hφ : ContMDiff I 𝓘(ℝ) 2 φ)
    (hm_ric : BakryEmeryRicciLowerBound I φ m K)
    (hf : IsLogDiffusionSol I φ a x₀ t₀ R T f)
    (hδ : 0 < δ) (hbound : ∀ p ∈ parabolicCylinder x₀ t₀ R T, δ ≤ α - f p.1 p.2)
    {x : M} {t : ℝ} (hxt : (x, t) ∈ parabolicCylinder x₀ t₀ R T)
    (hψ_space : ContMDiffAt I 𝓘(ℝ) 2 (fun y ↦ ψ y t) x)
    (hψ_time : DifferentiableAt ℝ (fun s ↦ ψ x s) t)
    (hψ_pos : 0 < ψ x t) :
    weightedLaplacian I φ (fun y ↦ ψ y t * wuOmega I α f y t) x -
        (2 * (1 - α) + 2 * f x t) / (α - f x t) *
          inner ℝ (mgradient I (fun y ↦ f y t) x)
            (mgradient I (fun y ↦ ψ y t * wuOmega I α f y t) x) -
        2 / ψ x t *
          inner ℝ (mgradient I (fun y ↦ ψ y t) x)
            (mgradient I (fun y ↦ ψ y t * wuOmega I α f y t) x) -
        deriv (fun s ↦ ψ x s * wuOmega I α f x s) t ≥
      2 * ψ x t * (α - f x t) * wuOmega I α f x t ^ 2 -
        ((2 * (1 - α) + 2 * f x t) / (α - f x t) *
          inner ℝ (mgradient I (fun y ↦ f y t) x) (mgradient I (fun y ↦ ψ y t) x)) *
          wuOmega I α f x t -
        2 * (‖mgradient I (fun y ↦ ψ y t) x‖ ^ 2 / ψ x t) * wuOmega I α f x t +
        weightedLaplacian I φ (fun y ↦ ψ y t) x * wuOmega I α f x t -
        deriv (fun s ↦ ψ x s) t * wuOmega I α f x t +
        2 * (a - K) * ψ x t * wuOmega I α f x t +
        2 * (a * f x t / (α - f x t)) * ψ x t * wuOmega I α f x t :=
  cutoff_product_ineq_of_bakryEmeryRicci I hφ
    (fun y _ v ↦ bakryEmeryRicci_ge_of_bakryEmeryRicciLowerBound I hm_ric y v)
    hf hxt (lt_of_lt_of_le hδ (hbound (x, t) hxt)).ne' hψ_space hψ_time hψ_pos

end CutoffProductInequality

end Papers.arxiv_1003_2670

end
