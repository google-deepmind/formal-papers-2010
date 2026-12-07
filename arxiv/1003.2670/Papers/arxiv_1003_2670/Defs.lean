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

public import PaperLib.Geometry.DifferentialGeometry.BakryEmery
public import PaperLib.Geometry.DifferentialGeometry.RicciSoliton
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Geometry.Manifold.MFDeriv.Parametric.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.HopfRinow
import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChainRule

/-!
# Definitions, Soliton Identity, Space-Time Calculus, and Cutoffs for `arXiv:1003.2670v1`

Core structures, parameter definitions, the gradient Ricci soliton nonlinear elliptic equation
Eq. (1.3), space-time partial derivative commutation lemmas, and Li–Yau-type smooth cutoffs
supporting Jia-Yong Wu's localized Hamilton-type gradient estimates (`arXiv:1003.2670v1`).

## Main declarations

* `Papers.arxiv_1003_2670.parabolicCylinder`: parabolic cylinder
  `Q_{R,T} = B(x₀, R) × [t₀ - T, t₀]`.
* `Papers.arxiv_1003_2670.wuBeta`: constant `β = max 1 |α / δ - 1|`.
* `Papers.arxiv_1003_2670.BakryEmeryRicciLowerBound`: `m`-Bakry–Émery Ricci curvature lower
  bound `Ric_φ^{m-n} ≥ -K g` (`K ≥ 0`, `m ≥ n`).
* `Papers.arxiv_1003_2670.IsNonlinearDiffusionSol`: positive smooth solution to
  `u_t = Δ_φ u - a u log u - b u` on `Q_{R,T}` (Eq. (1.1)).
* `Papers.arxiv_1003_2670.IsLogDiffusionSol`: smooth solution `f` to `L f - f_t + |∇f|² - a f = 0`
  on `Q_{R,T}` (Eq. (2.2)).
* `Papers.arxiv_1003_2670.IsShrinkingSoliton`, `IsSteadySoliton`, `IsExpandingSoliton`,
  `eq_yinyong_of_isGradientRicciSoliton`: gradient Ricci soliton classification (Definition 1.1,
  Eq. (1.2)) and Eq. (1.3) (`Δ u + 2 c u log u = (A₀ - n c) u` for `u = exp (-f)`).
* `Papers.arxiv_1003_2670.hasDerivAt_mgradient_apply`, `hasDerivAt_norm_sq_mgradient`:
  commutation `∂_t (∇ f) = ∇ (∂_t f)` and time derivative of `‖∇ f‖²`.
* `Papers.arxiv_1003_2670.radialCutoff`, `Papers.arxiv_1003_2670.temporalCutoff`: smooth
  space-time cutoff profiles with fractional-power derivative bounds.
-/

public noncomputable section

open Bundle Function Manifold Metric Module Set
open TauCeti TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology

namespace Papers.arxiv_1003_2670

/-! ### 1. Parabolic cylinders, `wuBeta`, and compactness -/

section CylindersAndBeta

/-- The parabolic cylinder `Q_{R,T} := B(x₀, R) × [t₀ - T, t₀] ⊂ M × ℝ`. -/
def parabolicCylinder {M : Type*} [PseudoMetricSpace M] (x₀ : M) (t₀ R T : ℝ) : Set (M × ℝ) :=
  Metric.ball x₀ R ×ˢ Set.Icc (t₀ - T) t₀

theorem parabolicCylinder_def {M : Type*} [PseudoMetricSpace M] (x₀ : M) (t₀ R T : ℝ) :
    parabolicCylinder x₀ t₀ R T = Metric.ball x₀ R ×ˢ Set.Icc (t₀ - T) t₀ := by
  rw [parabolicCylinder]

@[simp]
theorem mem_parabolicCylinder {M : Type*} [PseudoMetricSpace M] {x₀ : M} {t₀ R T : ℝ}
    {p : M × ℝ} :
    p ∈ parabolicCylinder x₀ t₀ R T ↔ dist p.1 x₀ < R ∧ p.2 ∈ Set.Icc (t₀ - T) t₀ := by
  simp [parabolicCylinder_def, Metric.mem_ball]

theorem parabolicCylinder_half_subset {M : Type*} [PseudoMetricSpace M] {x₀ : M} {t₀ R T : ℝ}
    (hR : 0 < R) (hT : 0 < T) :
    parabolicCylinder x₀ t₀ (R / 2) (T / 2) ⊆ parabolicCylinder x₀ t₀ R T := by
  intro ⟨x, t⟩ hx
  rw [mem_parabolicCylinder] at hx ⊢
  exact ⟨lt_trans hx.1 (half_lt_self hR), ⟨by linarith [hx.2.1, hT], hx.2.2⟩⟩

/-- Compactness of closed cylinders `closedBall x₀ r ×ˢ Icc (t₀ - T) t₀` on any complete
boundaryless smooth Riemannian manifold via Hopf–Rinow. -/
theorem isCompact_closedCylinder {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [I.Boundaryless] {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] [CompleteSpace M] (x₀ : M) (t₀ r T : ℝ) :
    IsCompact (Metric.closedBall x₀ r ×ˢ Set.Icc (t₀ - T) t₀) := by
  have hProper : ProperSpace M :=
    ((tfae_expDomain_eq_univ (I := I) x₀).out 3 2).mp (inferInstance : CompleteSpace M)
  exact (isCompact_closedBall x₀ r).prod isCompact_Icc

/-- The parameter `β := max 1 |α / δ - 1|` appearing in Theorem 1.2. -/
def wuBeta (α δ : ℝ) : ℝ := max 1 |α / δ - 1|

theorem wuBeta_def (α δ : ℝ) : wuBeta α δ = max 1 |α / δ - 1| := by
  rw [wuBeta]

@[simp]
theorem one_le_wuBeta (α δ : ℝ) : 1 ≤ wuBeta α δ := le_max_left _ _

theorem wuBeta_pos (α δ : ℝ) : 0 < wuBeta α δ := lt_of_lt_of_le one_pos (one_le_wuBeta α δ)

theorem abs_div_sub_one_le_wuBeta (α δ : ℝ) : |α / δ - 1| ≤ wuBeta α δ := le_max_right _ _

end CylindersAndBeta

/-! ### 2. Bakry–Émery Ricci curvature bound and PDE solutions -/

section SolDefinitions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- The synthetic `m`-dimensional Bakry–Émery Ricci curvature lower bound (`main.tex:213-221`)
`Ric_φ^{m - n}(v, v) ≥ -K ‖v‖²` with `K ≥ 0`, `m ≥ dim M`, and `∇φ = 0` when `m = dim M`. -/
structure BakryEmeryRicciLowerBound (φ : M → ℝ) (m K : ℝ) : Prop where
  /-- Bakry–Émery dimension `m ≥ dim M`. -/
  finrank_le : (Module.finrank ℝ E : ℝ) ≤ m
  /-- Constant weight convention when `m = dim M`. -/
  mgradient_eq_zero_of_eq : (Module.finrank ℝ E : ℝ) = m → ∀ x : M, mgradient I φ x = 0
  /-- Lower-bound constant `K ≥ 0`. -/
  K_nonneg : 0 ≤ K
  /-- Pointwise tensor lower bound `Ric_φ^{m - n}(v, v) ≥ -K ‖v‖²`. -/
  ricci_ge : ∀ (x : M) (v : TangentSpace I x),
    -K * ‖v‖ ^ 2 ≤ bakryEmeryRicciDim I φ (m - (Module.finrank ℝ E : ℝ)) x v v

theorem bakryEmeryRicciLowerBound_iff {φ : M → ℝ} {m K : ℝ} :
    BakryEmeryRicciLowerBound I φ m K ↔
      (Module.finrank ℝ E : ℝ) ≤ m ∧
        ((Module.finrank ℝ E : ℝ) = m → ∀ x : M, mgradient I φ x = 0) ∧
        0 ≤ K ∧
        ∀ (x : M) (v : TangentSpace I x),
          -K * ‖v‖ ^ 2 ≤ bakryEmeryRicciDim I φ (m - (Module.finrank ℝ E : ℝ)) x v v :=
  ⟨fun h ↦ ⟨h.finrank_le, h.mgradient_eq_zero_of_eq, h.K_nonneg, h.ricci_ge⟩,
   fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- Positive smooth solution `u(x, t)` to the nonlinear diffusion equation
(Eq. (1.1), label: `equ1`, `main.tex:68-70`):
`∂_t u = Δ_φ u - a u log u - b u` on `Q_{R,T} = B(x₀, R) × [t₀ - T, t₀]`. -/
structure IsNonlinearDiffusionSol (φ : M → ℝ) (a b : ℝ) (x₀ : M) (t₀ R T : ℝ)
    (u : M → ℝ → ℝ) : Prop where
  /-- `u > 0` on `Q_{R,T}`. -/
  pos : ∀ p ∈ parabolicCylinder x₀ t₀ R T, 0 < u p.1 p.2
  /-- `u` is jointly smooth on a neighborhood of every point of `Q_{R,T}`. -/
  smooth : ∀ p ∈ parabolicCylinder x₀ t₀ R T,
    ContMDiffAt (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (uncurry u) p
  /-- Pointwise PDE `∂_t u = Δ_φ u - a u log u - b u` on `Q_{R,T}`. -/
  eq : ∀ p ∈ parabolicCylinder x₀ t₀ R T,
    deriv (fun s ↦ u p.1 s) p.2 =
      weightedLaplacian I φ (fun y ↦ u y p.2) p.1 -
        a * u p.1 p.2 * Real.log (u p.1 p.2) - b * u p.1 p.2

/-- Smooth solution `f(x, t)` to the logarithmic nonlinear diffusion equation
(Eq. (2.2), label: `lemequ`, `main.tex:337-339`):
`Δ_φ f - ∂_t f + ‖∇ f‖² - a f = 0` on `Q_{R,T}`. -/
structure IsLogDiffusionSol (φ : M → ℝ) (a : ℝ) (x₀ : M) (t₀ R T : ℝ) (f : M → ℝ → ℝ) : Prop where
  /-- `f` is jointly smooth on a neighborhood of every point of `Q_{R,T}`. -/
  smooth : ∀ p ∈ parabolicCylinder x₀ t₀ R T,
    ContMDiffAt (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (uncurry f) p
  /-- Pointwise PDE `Δ_φ f - ∂_t f + ‖∇ f‖² - a f = 0` on `Q_{R,T}`. -/
  eq : ∀ p ∈ parabolicCylinder x₀ t₀ R T,
    weightedLaplacian I φ (fun y ↦ f y p.2) p.1 - deriv (fun s ↦ f p.1 s) p.2 +
      ‖mgradient I (fun y ↦ f y p.2) p.1‖ ^ 2 - a * f p.1 p.2 = 0

end SolDefinitions

/-! ### 3. Gradient Ricci solitons (Definition 1.1, Eq. (1.2)) and Eq. (1.3) -/

section GradientSoliton

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Shrinking gradient Ricci soliton (`Ric + Hess f = c g` with `c > 0`, Definition 1.1 /
Eq. (1.2), label: `soliton`, `main.tex:82-94`). -/
def IsShrinkingSoliton (f : M → ℝ) (c : ℝ) : Prop :=
  IsGradientRicciSoliton I f c ∧ 0 < c

/-- Steady gradient Ricci soliton (`Ric + Hess f = 0`, Definition 1.1 / Eq. (1.2),
label: `soliton`, `main.tex:82-94`). -/
def IsSteadySoliton (f : M → ℝ) : Prop :=
  IsGradientRicciSoliton I f 0

/-- Expanding gradient Ricci soliton (`Ric + Hess f = c g` with `c < 0`, Definition 1.1 /
Eq. (1.2), label: `soliton`, `main.tex:82-94`). -/
def IsExpandingSoliton (f : M → ℝ) (c : ℝ) : Prop :=
  IsGradientRicciSoliton I f c ∧ c < 0

theorem isShrinkingSoliton_def {f : M → ℝ} {c : ℝ} :
    IsShrinkingSoliton I f c ↔ IsGradientRicciSoliton I f c ∧ 0 < c := Iff.rfl

theorem isSteadySoliton_def {f : M → ℝ} :
    IsSteadySoliton I f ↔ IsGradientRicciSoliton I f 0 := Iff.rfl

theorem isExpandingSoliton_def {f : M → ℝ} {c : ℝ} :
    IsExpandingSoliton I f c ↔ IsGradientRicciSoliton I f c ∧ c < 0 := Iff.rfl

/-- **Soliton elliptic diffusion identity (Eq. (1.3), label: `yinyong`, `main.tex:96-102`)**
(with corrected exponential sign `u = exp (-f)` for `Ric + Hess f = c g`; see `README.md`
`## Formalization Notes` for `u = exp f`): on a preconnected smooth Riemannian manifold, any
gradient Ricci soliton `(f, c)` yields a constant `A₀ : ℝ` such that `u(x) := exp (-f(x))`
satisfies `Δ u + 2 c u log u = (A₀ - (dim M) c) u` everywhere on `M`. -/
theorem eq_yinyong_of_isGradientRicciSoliton [PreconnectedSpace M] {f : M → ℝ} {c : ℝ}
    (hsol : IsGradientRicciSoliton I f c) :
    ∃ A₀ : ℝ, ∀ x : M,
      let u := fun y ↦ Real.exp (-f y)
      laplaceBeltrami I u x + 2 * c * u x * Real.log (u x) =
        (A₀ - (Module.finrank ℝ E : ℝ) * c) * u x := by
  by_cases hne : Nonempty M
  · obtain ⟨x₀⟩ := hne
    let cov := CovariantDerivative.leviCivitaConnection I M
    let A₀ : ℝ := cov.scalarCurvature x₀ + ‖mgradient I f x₀‖ ^ 2 - 2 * c * f x₀
    refine ⟨A₀, fun x ↦ ?_⟩
    have hcomp := laplaceBeltrami_comp (I := I) (h := fun s ↦ Real.exp (-s)) isOpen_univ
      (Real.contDiff_exp.comp contDiff_neg).contDiffOn
      (hsol.contMDiff.of_le (by simp)) (fun _ ↦ mem_univ _) x
    have hd1 : deriv (fun s : ℝ ↦ Real.exp (-s)) (f x) = -Real.exp (-f x) := by
      have hd := (hasDerivAt_id' (f x)).neg.exp
      simpa using hd.deriv
    have hd2 : deriv (deriv (fun s : ℝ ↦ Real.exp (-s))) (f x) = Real.exp (-f x) := by
      have hfn : deriv (fun s : ℝ ↦ Real.exp (-s)) = fun s ↦ -Real.exp (-s) := by
        ext s; simpa using ((hasDerivAt_id' s).neg.exp).deriv
      have hd := ((hasDerivAt_id' (f x)).neg.exp).neg
      rw [hfn]
      simpa using hd.deriv
    have htr := hsol.scalarCurvature_add_laplaceBeltrami x
    have hcons := hsol.scalarCurvature_add_norm_sq_sub_eq x x₀
    dsimp only [cov] at htr hcons ⊢
    change laplaceBeltrami I ((fun s ↦ Real.exp (-s)) ∘ f) x +
        2 * c * Real.exp (-f x) * Real.log (Real.exp (-f x)) =
      (A₀ - (Module.finrank ℝ E : ℝ) * c) * Real.exp (-f x)
    rw [hcomp, hd1, hd2, Real.log_exp]
    have halg : -laplaceBeltrami I f x + ‖mgradient I f x‖ ^ 2 - 2 * c * f x =
        A₀ - (Module.finrank ℝ E : ℝ) * c := by linarith
    calc -Real.exp (-f x) * laplaceBeltrami I f x + Real.exp (-f x) * ‖mgradient I f x‖ ^ 2 +
          2 * c * Real.exp (-f x) * (-f x)
        = (-laplaceBeltrami I f x + ‖mgradient I f x‖ ^ 2 - 2 * c * f x) * Real.exp (-f x) := by
          ring
      _ = (A₀ - (Module.finrank ℝ E : ℝ) * c) * Real.exp (-f x) := by rw [halg]
  · refine ⟨0, fun x ↦ absurd ⟨x⟩ hne⟩

end GradientSoliton

/-! ### 4. Space-time manifold calculus lemmas -/

section SpaceTimeSlices

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

theorem contMDiffAt_flip_of_uncurry {n : ℕ∞ω} {F : M → ℝ → ℝ} {x : M} {t : ℝ}
    (hF : ContMDiffAt (I.prod 𝓘(ℝ)) 𝓘(ℝ) n (uncurry F) (x, t)) :
    ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) n (uncurry fun s y ↦ F y s) (t, x) := by
  change ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) n
    ((uncurry F) ∘ fun z : ℝ × M ↦ (z.2, z.1)) (t, x)
  exact hF.comp (t, x) (contMDiffAt_snd.prodMk contMDiffAt_fst)

theorem contMDiffAt_slice_space {n : ℕ∞ω} {F : M → ℝ → ℝ} {x : M} {t : ℝ}
    (hF : ContMDiffAt (I.prod 𝓘(ℝ)) 𝓘(ℝ) n (uncurry F) (x, t)) :
    ContMDiffAt I 𝓘(ℝ) n (fun y ↦ F y t) x := by
  change ContMDiffAt I 𝓘(ℝ) n ((uncurry F) ∘ fun y : M ↦ (y, t)) x
  exact hF.comp x (contMDiffAt_id.prodMk contMDiffAt_const)

theorem hasDerivAt_slice_time {n : ℕ∞ω} (hn : 1 ≤ n) {F : M → ℝ → ℝ} {x : M} {t : ℝ}
    (hF : ContMDiffAt (I.prod 𝓘(ℝ)) 𝓘(ℝ) n (uncurry F) (x, t)) :
    HasDerivAt (fun s ↦ F x s) (deriv (fun s ↦ F x s) t) t := by
  have h1 : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) 1 (fun s : ℝ ↦ F x s) t :=
    (hF.of_le hn).comp t (contMDiffAt_const.prodMk contMDiffAt_id)
  exact ((contMDiffAt_iff_contDiffAt.mp h1).differentiableAt one_ne_zero).hasDerivAt

end SpaceTimeSlices

section SpaceTimeGradient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- **Mixed partial commutativity** `∂_t (∇ f) = ∇ (∂_t f)` on a smooth Riemannian manifold. -/
theorem hasDerivAt_mgradient_apply {F : M → ℝ → ℝ} {x : M} {t : ℝ}
    (hF : ContMDiffAt (I.prod 𝓘(ℝ)) 𝓘(ℝ) 2 (uncurry F) (x, t)) :
    HasDerivAt (fun s ↦ mgradient I (fun y ↦ F y s) x)
      (mgradient I (fun y ↦ deriv (fun s ↦ F y s) t) x) t := by
  let _ : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  have hflip : ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) (minSmoothness ℝ 2)
      (uncurry fun s y ↦ F y s) (t, x) := by
    simpa only [minSmoothness_of_isRCLikeNormedField] using contMDiffAt_flip_of_uncurry hF
  have hcoord : ∀ v : TangentSpace I x,
      HasDerivAt (fun s ↦ inner ℝ (mgradient I (fun y ↦ F y s) x) v)
        (inner ℝ (mgradient I (fun y ↦ deriv (fun s ↦ F y s) t) x) v) t := fun v ↦ by
    simpa only [inner_mgradient] using hasDerivAt_mvfderiv_apply hflip v
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hsum_eq : ∀ s : ℝ, mgradient I (fun y ↦ F y s) x =
      ∑ i, inner ℝ (mgradient I (fun y ↦ F y s) x) (b i) • b i := fun s ↦ by
    simpa only [real_inner_comm] using (b.sum_repr' (mgradient I (fun y ↦ F y s) x)).symm
  have hrhs_eq : mgradient I (fun y ↦ deriv (fun s ↦ F y s) t) x =
      ∑ i, inner ℝ (mgradient I (fun y ↦ deriv (fun s ↦ F y s) t) x) (b i) • b i := by
    simpa only [real_inner_comm] using
      (b.sum_repr' (mgradient I (fun y ↦ deriv (fun s ↦ F y s) t) x)).symm
  rw [hrhs_eq]
  refine (HasDerivAt.sum fun i _ ↦ (hcoord (b i)).smul_const (b i)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ ?_)
  simp only [Finset.sum_apply, ← hsum_eq s]

/-- Time derivative of the squared gradient norm:
`∂_t ‖∇ f(x, t)‖² = 2 ⟨∇ f(x, t), ∇(f_t)(x, t)⟩`. -/
theorem hasDerivAt_norm_sq_mgradient {F : M → ℝ → ℝ} {x : M} {t : ℝ}
    (hF : ContMDiffAt (I.prod 𝓘(ℝ)) 𝓘(ℝ) 2 (uncurry F) (x, t)) :
    HasDerivAt (fun s ↦ ‖mgradient I (fun y ↦ F y s) x‖ ^ 2)
      (2 * inner ℝ (mgradient I (fun y ↦ F y t) x)
        (mgradient I (fun y ↦ deriv (fun s ↦ F y s) t) x)) t :=
  (hasDerivAt_mgradient_apply hF).norm_sq

end SpaceTimeGradient

/-! ### 5. Smooth radial and temporal cutoffs with fractional-power derivative bounds -/

section Cutoffs

private def baseCutoffEta (s : ℝ) : ℝ := 1 - Real.smoothTransition s

private lemma baseCutoffEta_contDiff : ContDiff ℝ ∞ baseCutoffEta :=
  contDiff_const.sub Real.smoothTransition.contDiff

private lemma baseCutoffEta_contDiff_two : ContDiff ℝ 2 baseCutoffEta :=
  contDiff_const.sub (Real.smoothTransition.contDiff (n := 2))

private lemma baseCutoffEta_hasDerivAt (s : ℝ) :
    HasDerivAt baseCutoffEta (deriv baseCutoffEta s) s :=
  (baseCutoffEta_contDiff_two.differentiable (by norm_num) s).hasDerivAt

private lemma baseCutoffEta_comp_hasDerivAt {g : ℝ → ℝ} {g' x : ℝ} (hg : HasDerivAt g g' x) :
    HasDerivAt (fun y ↦ baseCutoffEta (g y)) (deriv baseCutoffEta (g x) * g') x := by
  have h := (baseCutoffEta_hasDerivAt (g x)).comp x hg
  exact h

private lemma baseCutoffEta_nonneg (s : ℝ) : 0 ≤ baseCutoffEta s :=
  sub_nonneg.mpr (Real.smoothTransition.le_one s)

private lemma baseCutoffEta_le_one (s : ℝ) : baseCutoffEta s ≤ 1 :=
  sub_le_self 1 (Real.smoothTransition.nonneg s)

private lemma baseCutoffEta_eq_one {s : ℝ} (hs : s ≤ 0) : baseCutoffEta s = 1 := by
  simp [baseCutoffEta, Real.smoothTransition.zero_of_nonpos hs]

private lemma baseCutoffEta_eq_zero {s : ℝ} (hs : 1 ≤ s) : baseCutoffEta s = 0 := by
  simp [baseCutoffEta, Real.smoothTransition.one_of_one_le hs]

private lemma baseCutoffEta_antitone : Antitone baseCutoffEta :=
  fun _ _ h ↦ sub_le_sub_left (Real.smoothTransition.monotone h) 1

private lemma baseCutoffEta_deriv_bounds :
    ∃ K₁ K₂ : ℝ, 0 ≤ K₁ ∧ 0 ≤ K₂ ∧
      (∀ s : ℝ, |deriv baseCutoffEta s| ≤ K₁) ∧
      (∀ s : ℝ, |deriv (deriv baseCutoffEta) s| ≤ K₂) := by
  obtain ⟨L₁, hL₁⟩ := Real.smoothTransition.exists_forall_norm_deriv_le
  obtain ⟨L₂, hL₂⟩ := Real.smoothTransition.exists_forall_norm_deriv_deriv_le
  refine ⟨max L₁ 0, max L₂ 0, le_max_right _ _, le_max_right _ _, fun s ↦ ?_, fun s ↦ ?_⟩
  · have hds : deriv baseCutoffEta s = -deriv Real.smoothTransition s := by
      have hd := (hasDerivAt_const s (1 : ℝ)).fun_sub
        ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero s).hasDerivAt
      change HasDerivAt baseCutoffEta (0 - deriv Real.smoothTransition s) s at hd
      rw [hd.deriv, zero_sub]
    rw [hds, abs_neg]
    exact (hL₁ s).trans (le_max_left _ _)
  · have hd2 : deriv (deriv baseCutoffEta) s = -deriv (deriv Real.smoothTransition) s := by
      have hfn : deriv baseCutoffEta = fun x ↦ -deriv Real.smoothTransition x := by
        ext x
        have hd := (hasDerivAt_const x (1 : ℝ)).fun_sub
          ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero x).hasDerivAt
        change HasDerivAt baseCutoffEta (0 - deriv Real.smoothTransition x) x at hd
        rw [hd.deriv, zero_sub]
      have hd_sm : DifferentiableAt ℝ (deriv Real.smoothTransition) s :=
        (Real.smoothTransition.contDiff (n := 2)).differentiable_deriv_two s
      have _ := hd_sm
      rw [hfn]
      simp
    rw [hd2, abs_neg]
    exact (hL₂ s).trans (le_max_left _ _)

/-- Universal bound constant for `|(d/ds) (η^4)| / (η^4)^{3/4}`. -/
def radialDerivConst : ℝ :=
  4 * (Classical.choose baseCutoffEta_deriv_bounds) + 1

/-- Universal bound constant for `|(d²/ds²) (η^4)| / (η^4)^{1/2}`. -/
def radialSecondDerivConst : ℝ :=
  12 * (Classical.choose baseCutoffEta_deriv_bounds) ^ 2 +
    4 * (Classical.choose (Classical.choose_spec baseCutoffEta_deriv_bounds)) + 1

/-- Universal bound constant for `|(d/ds) (η^2)| / (η^2)^{1/2}`. -/
def temporalDerivConst : ℝ :=
  2 * (Classical.choose baseCutoffEta_deriv_bounds) + 1

/-- Smooth radial cutoff `ρ(r) = (1 - smoothTransition ((r - R / 2) / (R / 4))) ^ 4`,
equal to `1` on `(-∞, R / 2]`, `0` on `[3 R / 4, ∞)`, and decreasing in `[0, 1]`. -/
def radialCutoff (R r : ℝ) : ℝ :=
  baseCutoffEta ((r - R / 2) / (R / 4)) ^ 4

/-- Smooth temporal cutoff `τ(t) = (1 - smoothTransition ((t₀ - T / 2 - t) / (T / 4))) ^ 2`,
equal to `1` on `[t₀ - T / 2, ∞)`, `0` on `(-∞, t₀ - 3 T / 4]`, and increasing in `[0, 1]`. -/
def temporalCutoff (t₀ T t : ℝ) : ℝ :=
  baseCutoffEta ((t₀ - T / 2 - t) / (T / 4)) ^ 2

theorem radialCutoff_contDiff (R : ℝ) : ContDiff ℝ ∞ (radialCutoff R) := by
  have harg : ContDiff ℝ ∞ (fun r : ℝ ↦ (r - R / 2) / (R / 4)) :=
    (contDiff_id.sub contDiff_const).div_const _
  exact (baseCutoffEta_contDiff.comp harg).pow 4

theorem temporalCutoff_contDiff (t₀ T : ℝ) : ContDiff ℝ ∞ (temporalCutoff t₀ T) := by
  have harg : ContDiff ℝ ∞ (fun t : ℝ ↦ (t₀ - T / 2 - t) / (T / 4)) :=
    (contDiff_const.sub contDiff_id).div_const _
  exact (baseCutoffEta_contDiff.comp harg).pow 2

theorem radialCutoff_nonneg (R r : ℝ) : 0 ≤ radialCutoff R r := by
  dsimp [radialCutoff]; positivity

theorem radialCutoff_le_one (R r : ℝ) : radialCutoff R r ≤ 1 := by
  dsimp [radialCutoff]
  exact pow_le_one₀ (baseCutoffEta_nonneg _) (baseCutoffEta_le_one _)

theorem radialCutoff_eq_one {R r : ℝ} (hR : 0 < R) (hr : r ≤ R / 2) :
    radialCutoff R r = 1 := by
  have harg : (r - R / 2) / (R / 4) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  simp [radialCutoff, baseCutoffEta_eq_one harg]

theorem radialCutoff_eq_zero {R r : ℝ} (hR : 0 < R) (hr : 3 * R / 4 ≤ r) :
    radialCutoff R r = 0 := by
  have harg : 1 ≤ (r - R / 2) / (R / 4) := by
    rw [le_div_iff₀ (by positivity : 0 < R / 4)]
    linarith
  simp [radialCutoff, baseCutoffEta_eq_zero harg]

theorem radialCutoff_antitone {R : ℝ} (hR : 0 < R) : Antitone (radialCutoff R) := by
  intro r₁ r₂ hr
  have harg : (r₁ - R / 2) / (R / 4) ≤ (r₂ - R / 2) / (R / 4) :=
    div_le_div_of_nonneg_right (sub_le_sub_right hr _) (by positivity)
  exact pow_le_pow_left₀ (baseCutoffEta_nonneg _) (baseCutoffEta_antitone harg) 4

theorem deriv_radialCutoff_nonpos {R : ℝ} (hR : 0 < R) (r : ℝ) :
    deriv (radialCutoff R) r ≤ 0 :=
  (radialCutoff_antitone hR).deriv_nonpos

theorem temporalCutoff_nonneg (t₀ T t : ℝ) : 0 ≤ temporalCutoff t₀ T t := by
  dsimp [temporalCutoff]; positivity

theorem temporalCutoff_le_one (t₀ T t : ℝ) : temporalCutoff t₀ T t ≤ 1 := by
  dsimp [temporalCutoff]
  exact pow_le_one₀ (baseCutoffEta_nonneg _) (baseCutoffEta_le_one _)

theorem temporalCutoff_eq_one {t₀ T t : ℝ} (hT : 0 < T) (ht : t₀ - T / 2 ≤ t) :
    temporalCutoff t₀ T t = 1 := by
  have harg : (t₀ - T / 2 - t) / (T / 4) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  simp [temporalCutoff, baseCutoffEta_eq_one harg]

theorem temporalCutoff_eq_zero {t₀ T t : ℝ} (hT : 0 < T) (ht : t ≤ t₀ - 3 * T / 4) :
    temporalCutoff t₀ T t = 0 := by
  have harg : 1 ≤ (t₀ - T / 2 - t) / (T / 4) := by
    rw [le_div_iff₀ (by positivity : 0 < T / 4)]
    linarith
  simp [temporalCutoff, baseCutoffEta_eq_zero harg]

theorem temporalCutoff_monotone {t₀ T : ℝ} (hT : 0 < T) : Monotone (temporalCutoff t₀ T) := by
  intro t₁ t₂ ht
  have harg : (t₀ - T / 2 - t₂) / (T / 4) ≤ (t₀ - T / 2 - t₁) / (T / 4) :=
    div_le_div_of_nonneg_right (sub_le_sub_left ht _) (by positivity)
  exact pow_le_pow_left₀ (baseCutoffEta_nonneg _) (baseCutoffEta_antitone harg) 2

theorem deriv_temporalCutoff_nonneg {t₀ T : ℝ} (hT : 0 < T) (t : ℝ) :
    0 ≤ deriv (temporalCutoff t₀ T) t :=
  (temporalCutoff_monotone hT).deriv_nonneg

theorem radialCutoff_deriv_bound {R : ℝ} (hR : 0 < R) (r : ℝ) :
    |deriv (radialCutoff R) r| ≤
      (4 * radialDerivConst) / R * radialCutoff R r ^ (3 / 4 : ℝ) := by
  let K₁ := Classical.choose baseCutoffEta_deriv_bounds
  have hspec := Classical.choose_spec baseCutoffEta_deriv_bounds
  let K₂ := Classical.choose hspec
  obtain ⟨hK₁, -, hbd₁, -⟩ := Classical.choose_spec hspec
  let s := (r - R / 2) / (R / 4)
  have harg_d : HasDerivAt (fun x : ℝ ↦ (x - R / 2) / (R / 4)) (R / 4)⁻¹ r := by
    simpa only [one_div, sub_zero] using
      (((hasDerivAt_id' r).sub_const (R / 2)).div_const (R / 4))
  have hη_d : HasDerivAt (fun x : ℝ ↦ baseCutoffEta ((x - R / 2) / (R / 4)))
      (deriv baseCutoffEta s * (R / 4)⁻¹) r :=
    baseCutoffEta_comp_hasDerivAt harg_d
  have hρ_d : HasDerivAt (radialCutoff R)
      (4 * baseCutoffEta s ^ 3 * (deriv baseCutoffEta s * (R / 4)⁻¹)) r := by
    change HasDerivAt (fun x ↦ baseCutoffEta ((x - R / 2) / (R / 4)) ^ 4) _ r
    simpa using hη_d.fun_pow 4
  have hrpow : radialCutoff R r ^ (3 / 4 : ℝ) = baseCutoffEta s ^ 3 := by
    dsimp [radialCutoff]
    rw [← Real.rpow_natCast (baseCutoffEta s) 4, ← Real.rpow_mul (baseCutoffEta_nonneg s)]
    norm_num
  rw [hρ_d.deriv, hrpow, abs_mul, abs_mul, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (4 : ℝ)),
    abs_of_nonneg (pow_nonneg (baseCutoffEta_nonneg s) 3),
    abs_of_nonneg (inv_nonneg.mpr (by positivity : 0 ≤ R / 4))]
  have hK₁_le : K₁ ≤ radialDerivConst := by
    dsimp [radialDerivConst]; linarith
  calc 4 * baseCutoffEta s ^ 3 * (|deriv baseCutoffEta s| * (R / 4)⁻¹)
      = 16 / R * |deriv baseCutoffEta s| * baseCutoffEta s ^ 3 := by
        field_simp [hR.ne']; ring
    _ ≤ 16 / R * K₁ * baseCutoffEta s ^ 3 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hbd₁ s) (by positivity))
          (pow_nonneg (baseCutoffEta_nonneg s) 3)
    _ ≤ (4 * radialDerivConst) / R * baseCutoffEta s ^ 3 := by
        have h16 : (16 : ℝ) / R * K₁ ≤ 4 * radialDerivConst / R := by
          rw [div_mul_eq_mul_div]
          apply div_le_div_of_nonneg_right _ hR.le
          dsimp [radialDerivConst]; linarith
        exact mul_le_mul_of_nonneg_right h16 (pow_nonneg (baseCutoffEta_nonneg s) 3)

theorem radialCutoff_deriv_bound_half {R : ℝ} (hR : 0 < R) (r : ℝ) :
    |deriv (radialCutoff R) r| ≤
      (4 * radialDerivConst) / R * radialCutoff R r ^ (1 / 2 : ℝ) := by
  have hle : radialCutoff R r ^ (3 / 4 : ℝ) ≤ radialCutoff R r ^ (1 / 2 : ℝ) := by
    by_cases h0 : radialCutoff R r = 0
    · simp [h0]
    · exact Real.rpow_le_rpow_of_exponent_ge (lt_of_le_of_ne (radialCutoff_nonneg R r) (Ne.symm h0))
        (radialCutoff_le_one R r) (by norm_num)
  have hpos : 0 ≤ (4 * radialDerivConst) / R := by
    have hK₁ := (Classical.choose_spec (Classical.choose_spec baseCutoffEta_deriv_bounds)).1
    dsimp [radialDerivConst]; positivity
  exact (radialCutoff_deriv_bound hR r).trans (mul_le_mul_of_nonneg_left hle hpos)

theorem radialCutoff_second_deriv_bound {R : ℝ} (hR : 0 < R) (r : ℝ) :
    |deriv (deriv (radialCutoff R)) r| ≤
      (16 * radialSecondDerivConst) / R ^ 2 * radialCutoff R r ^ (1 / 2 : ℝ) := by
  let K₁ := Classical.choose baseCutoffEta_deriv_bounds
  have hspec := Classical.choose_spec baseCutoffEta_deriv_bounds
  let K₂ := Classical.choose hspec
  obtain ⟨hK₁, hK₂, hbd₁, hbd₂⟩ := Classical.choose_spec hspec
  let s : ℝ → ℝ := fun x ↦ (x - R / 2) / (R / 4)
  have hs_d : ∀ x, HasDerivAt s (R / 4)⁻¹ x := fun x ↦ by
    simpa only [one_div, sub_zero] using
      (((hasDerivAt_id' x).sub_const (R / 2)).div_const (R / 4))
  have hη_eq : deriv (radialCutoff R) = fun x ↦
      4 * baseCutoffEta (s x) ^ 3 * (deriv baseCutoffEta (s x) * (R / 4)⁻¹) := by
    ext x
    have hη_d := baseCutoffEta_comp_hasDerivAt (hs_d x)
    have hρ_d : HasDerivAt (radialCutoff R)
        (4 * baseCutoffEta (s x) ^ 3 * (deriv baseCutoffEta (s x) * (R / 4)⁻¹)) x := by
      change HasDerivAt (fun y ↦ baseCutoffEta (s y) ^ 4) _ x
      simpa using hη_d.fun_pow 4
    exact hρ_d.deriv
  have hη_d : HasDerivAt (fun x ↦ baseCutoffEta (s x)) (deriv baseCutoffEta (s r) * (R / 4)⁻¹) r :=
    baseCutoffEta_comp_hasDerivAt (hs_d r)
  have hη'_diff : DifferentiableAt ℝ (deriv baseCutoffEta) (s r) :=
    baseCutoffEta_contDiff_two.differentiable_deriv_two (s r)
  have hη'_d : HasDerivAt (fun x ↦ deriv baseCutoffEta (s x))
      (deriv (deriv baseCutoffEta) (s r) * (R / 4)⁻¹) r :=
    hη'_diff.hasDerivAt.comp r (hs_d r)
  have hmul_d := (((hη_d.fun_pow 3).const_mul 4).fun_mul (hη'_d.mul_const (R / 4)⁻¹))
  have hdd_eq : deriv (deriv (radialCutoff R)) r = baseCutoffEta (s r) ^ 2 * (R / 4)⁻¹ ^ 2 *
      (12 * deriv baseCutoffEta (s r) ^ 2 + 4 * baseCutoffEta (s r) *
        deriv (deriv baseCutoffEta) (s r)) := by
    rw [hη_eq, hmul_d.deriv]
    ring
  have hrpow : radialCutoff R r ^ (1 / 2 : ℝ) = baseCutoffEta (s r) ^ 2 := by
    dsimp [radialCutoff]
    rw [← Real.rpow_natCast (baseCutoffEta (s r)) 4, ← Real.rpow_mul (baseCutoffEta_nonneg _)]
    norm_num
  rw [hdd_eq, hrpow, abs_mul, abs_mul,
    abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _)]
  have hpoly : |12 * deriv baseCutoffEta (s r) ^ 2 +
      4 * baseCutoffEta (s r) * deriv (deriv baseCutoffEta) (s r)| ≤ radialSecondDerivConst := by
    calc |12 * deriv baseCutoffEta (s r) ^ 2 +
          4 * baseCutoffEta (s r) * deriv (deriv baseCutoffEta) (s r)|
        ≤ |12 * deriv baseCutoffEta (s r) ^ 2| +
            |4 * baseCutoffEta (s r) * deriv (deriv baseCutoffEta) (s r)| := abs_add_le _ _
      _ = 12 * |deriv baseCutoffEta (s r)| ^ 2 +
            4 * baseCutoffEta (s r) * |deriv (deriv baseCutoffEta) (s r)| := by
          simp [abs_mul, abs_of_nonneg (baseCutoffEta_nonneg _)]
      _ ≤ 12 * K₁ ^ 2 + 4 * 1 * K₂ := by
          gcongr
          · exact hbd₁ (s r)
          · exact baseCutoffEta_le_one (s r)
          · exact hbd₂ (s r)
      _ ≤ radialSecondDerivConst := by
          dsimp [radialSecondDerivConst]; linarith
  have hRinv : (R / 4)⁻¹ ^ 2 = 16 / R ^ 2 := by field_simp [hR.ne']; norm_num
  rw [hRinv]
  calc baseCutoffEta (s r) ^ 2 * (16 / R ^ 2) *
        |12 * deriv baseCutoffEta (s r) ^ 2 +
          4 * baseCutoffEta (s r) * deriv (deriv baseCutoffEta) (s r)|
      ≤ baseCutoffEta (s r) ^ 2 * (16 / R ^ 2) * radialSecondDerivConst := by
        gcongr
    _ = (16 * radialSecondDerivConst) / R ^ 2 * baseCutoffEta (s r) ^ 2 := by ring

theorem temporalCutoff_deriv_bound {t₀ T : ℝ} (hT : 0 < T) (t : ℝ) :
    |deriv (temporalCutoff t₀ T) t| ≤
      (4 * temporalDerivConst) / T * temporalCutoff t₀ T t ^ (1 / 2 : ℝ) := by
  let K₁ := Classical.choose baseCutoffEta_deriv_bounds
  have hspec := Classical.choose_spec baseCutoffEta_deriv_bounds
  obtain ⟨hK₁, -, hbd₁, -⟩ := Classical.choose_spec hspec
  let s := (t₀ - T / 2 - t) / (T / 4)
  have harg_d : HasDerivAt (fun x : ℝ ↦ (t₀ - T / 2 - x) / (T / 4)) (-(T / 4)⁻¹) t := by
    have hsub : HasDerivAt (fun x : ℝ ↦ t₀ - T / 2 - x) (-1) t :=
      ((hasDerivAt_const t (t₀ - T / 2)).fun_sub (hasDerivAt_id' t)).congr_deriv (by ring)
    simpa [neg_div, one_div] using hsub.div_const (T / 4)
  have hη_d : HasDerivAt (fun x : ℝ ↦ baseCutoffEta ((t₀ - T / 2 - x) / (T / 4)))
      (deriv baseCutoffEta s * (-(T / 4)⁻¹)) t :=
    baseCutoffEta_comp_hasDerivAt harg_d
  have hτ_d : HasDerivAt (temporalCutoff t₀ T)
      (2 * baseCutoffEta s ^ 1 * (deriv baseCutoffEta s * (-(T / 4)⁻¹))) t := by
    change HasDerivAt (fun x ↦ baseCutoffEta ((t₀ - T / 2 - x) / (T / 4)) ^ 2) _ t
    simpa using hη_d.fun_pow 2
  have hrpow : temporalCutoff t₀ T t ^ (1 / 2 : ℝ) = baseCutoffEta s := by
    dsimp [temporalCutoff]
    rw [← Real.rpow_natCast (baseCutoffEta s) 2, ← Real.rpow_mul (baseCutoffEta_nonneg s)]
    norm_num
  rw [hτ_d.deriv, pow_one, hrpow, abs_mul, abs_mul, abs_mul, abs_neg,
    abs_of_nonneg (by positivity : 0 ≤ (2 : ℝ)),
    abs_of_nonneg (baseCutoffEta_nonneg s),
    abs_of_nonneg (inv_nonneg.mpr (by positivity : 0 ≤ T / 4))]
  calc 2 * baseCutoffEta s * (|deriv baseCutoffEta s| * (T / 4)⁻¹)
      = 8 / T * |deriv baseCutoffEta s| * baseCutoffEta s := by
        field_simp [hT.ne']; ring
    _ ≤ 8 / T * K₁ * baseCutoffEta s :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hbd₁ s) (by positivity))
          (baseCutoffEta_nonneg s)
    _ ≤ (4 * temporalDerivConst) / T * baseCutoffEta s := by
        have h8 : (8 : ℝ) / T * K₁ ≤ 4 * temporalDerivConst / T := by
          rw [div_mul_eq_mul_div]
          apply div_le_div_of_nonneg_right _ hT.le
          dsimp [temporalDerivConst]; linarith
        exact mul_le_mul_of_nonneg_right h8 (baseCutoffEta_nonneg s)

end Cutoffs

end Papers.arxiv_1003_2670

end
