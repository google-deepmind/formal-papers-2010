module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Forger, Mário Otávio Salles,
   "Hamiltonian Vector Fields on Multiphase Spaces of Classical Field Theory", arXiv:1010.0337
   (v1), https://arxiv.org/abs/1010.0337v1. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import Mathlib.Geometry.Manifold.VectorBundle.Basic
public import Papers.arxiv_1010_0337.Defs
public import TauCeti.Geometry.Manifold.DifferentialForm.Smooth
public import TauCeti.Geometry.Manifold.Distribution
public import TauCeti.Geometry.Manifold.RegularValue.ManifoldLevel
import TauCeti.Analysis.Calculus.DifferentialForm.Basic
import TauCeti.Analysis.Calculus.DifferentialForm.Const
import TauCeti.Analysis.Calculus.DifferentialForm.LieDeriv
import TauCeti.Geometry.Manifold.DifferentialForm.Closed
import TauCeti.Geometry.Manifold.DifferentialForm.ExtDeriv
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth

/-!
# Polysymplectic Fiber Bundles, Canonical Forms, and Vertical Cartan Links

Formalization of the global polysymplectic fiber bundle definition (`IsPolysymplecticBundleForm`,
including smooth local triviality, surjectivity, and total-space joint smoothness) and Section 3
form theory of Forger and Salles (`arXiv:1010.0337v1`): total space dimension
(`N * nHat + N + n`), refutation of the `main.tex:383` slip (`N * nHat + N + nHat`), properties of
`θ̂` (Equation (19)) and `ω̂` (Equation (17)), global instantiation on
`OrdinaryMultiphaseCoord n N nHat` (`0 < nHat`), contraction formulas (Equations (25) and (26)),
and vertical Cartan links (Equation (20)).

## Main declarations

- `isRegularValue_of_surjective`, `verticalFiberTwoForm`, `IsPolysymplecticBundleForm`,
  `finrank_totalSpace`, `finrank_totalSpace_ne_paper_slip`: global polysymplectic fiber bundle.
- `verticalExtDeriv_polycanonicalForm`, `verticalExtDeriv_polysymplecticForm`,
  `polysymplecticForm_nondegenerate`: `d_V θ̂ = -ω̂` (Equation (18)), `d_V ω̂ = 0`, non-degeneracy.
- `polylagrangianSubspace`, `polylagrangian_isotropic`, `ordPolylagrangianSubspace`,
  `isContMDiffDistribution_polylagrangianSubspace`,
  `isInvolutiveDistribution_polylagrangianSubspace`: involutive isotropic polylagrangian
  distribution for `ω̂`.
- `ordPolysymplecticBundleForm`, `isPolysymplecticBundleForm_polysymplecticForm`: global
  polysymplectic bundle instantiation on `OrdinaryMultiphaseCoord n N nHat` (`0 < nHat`).
- `interiorProduct_polysymplecticForm`, `interiorProduct_polycanonicalForm`: Equations (25) and
  (26).
- `isLocallyPolyhamiltonianOn_iff_verticalLieDeriv_eq_zero`,
  `IsGloballyPolyhamiltonianOn.isLocallyPolyhamiltonianOn`,
  `IsExactPolyhamiltonianOn.isGloballyPolyhamiltonianOn`: vertical Cartan links (Equation (20)).

## Source correspondence

- Section 3 (`main.tex`, lines 372–453): global polysymplectic
  fiber bundle definition, Equations (17)–(22), (25), and (26).

## Axiom usage

Standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace Papers.arxiv_1010_0337

open TauCeti ContinuousAlternatingMap
open scoped Manifold

public section

/-! ### Global Polysymplectic Bundle Structure -/

/-- Every target value of a global submersion is a regular value. -/
theorem isRegularValue_of_surjective
    {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
    {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
    {P : Type*} [TopologicalSpace P] [ChartedSpace HP P]
    {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    {HM : Type*} [TopologicalSpace HM] (IM : ModelWithCorners ℝ EM HM)
    {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
    {π : P → M} (hπ_subm : ∀ x : P, Function.Surjective (mfderiv IP IM π x)) (c : M) :
    TauCeti.IsRegularValue IP IM π c :=
  TauCeti.isRegularValue_iff.mpr fun x _ ↦ TauCeti.isRegularPoint_iff.mpr (hπ_subm x)

universe uP

section PolysymplecticBundle

variable
  {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [FiniteDimensional ℝ EP]
  {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP} [IP.Boundaryless]
  {P : Type uP} [TopologicalSpace P] [ChartedSpace HP P] [IsManifold IP (⊤ : ℕ∞) P]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM]

section ExplicitBundle

variable
  (IM : ModelWithCorners ℝ EM HM) [IM.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM (⊤ : ℕ∞) M]

/-- The differential of the regular fiber inclusion lands in the vertical bundle `ker (dπ)`. -/
theorem verticalFiber_mfderiv_mem_ker
    (π : P → M) (hπ_smooth : ContMDiff IP IM (⊤ : ℕ∞) π)
    (hπ_subm : ∀ x : P, Function.Surjective (mfderiv IP IM π x)) (c : M) :
    let _ := TauCeti.regularFiberChartedSpace (show (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) by simp)
      hπ_smooth BoundarylessManifold.isInteriorPoint (isRegularValue_of_surjective IM hπ_subm c)
    ∀ (z : {x : P // π x = c})
      (w : TangentSpace 𝓘(ℝ, Fin (Module.finrank ℝ EP - Module.finrank ℝ EM) → ℝ) z),
      mfderiv 𝓘(ℝ, Fin (Module.finrank ℝ EP - Module.finrank ℝ EM) → ℝ) IP Subtype.val z w ∈
        LinearMap.ker (mfderiv IP IM π z.1 :
          TangentSpace IP z.1 →ₗ[ℝ] TangentSpace IM (π z.1)) := by
  intro _ z w
  have hrange := TauCeti.range_mfderiv_coe_regularFiber
    (show (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) by simp) hπ_smooth BoundarylessManifold.isInteriorPoint
    (isRegularValue_of_surjective IM hπ_subm c) z
  rw [← hrange]; exact ⟨w, rfl⟩

section BundleCoeff

variable
  (Fhat : Type*) [NormedAddCommGroup Fhat] [NormedSpace ℝ Fhat]
  {That : M → Type*} [∀ y, AddCommGroup (That y)] [∀ y, Module ℝ (That y)]
  [∀ y, TopologicalSpace (That y)] [TopologicalSpace (Bundle.TotalSpace Fhat That)]
  [FiberBundle Fhat That] [VectorBundle ℝ Fhat That]

/-- Pullback of a vertical `2`-form `ωhat` to the regular fiber `{x : P // π x = c}` over `c : M`,
trivialized into the model fiber `Fhat` via `trivializationAt Fhat That c`. -/
noncomputable def verticalFiberTwoForm
    (π : P → M) (hπ_smooth : ContMDiff IP IM (⊤ : ℕ∞) π)
    (hπ_subm : ∀ x : P, Function.Surjective (mfderiv IP IM π x))
    (ωhat : ∀ x : P, (LinearMap.ker (mfderiv IP IM π x :
      TangentSpace IP x →ₗ[ℝ] TangentSpace IM (π x))) [⋀^Fin 2]→L[ℝ] That (π x))
    (c : M) :
    let _ := TauCeti.regularFiberChartedSpace (show (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) by simp)
      hπ_smooth BoundarylessManifold.isInteriorPoint (isRegularValue_of_surjective IM hπ_subm c)
    RoughForm 𝓘(ℝ, Fin (Module.finrank ℝ EP - Module.finrank ℝ EM) → ℝ)
      {x : P // π x = c} Fhat 2 :=
  let _ := TauCeti.regularFiberChartedSpace (show (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) by simp)
    hπ_smooth BoundarylessManifold.isInteriorPoint (isRegularValue_of_surjective IM hπ_subm c)
  fun z ↦
    ((trivializationAt Fhat That c).continuousLinearMapAt ℝ (π z.1)).compContinuousAlternatingMap
      ((ωhat z.1).compContinuousLinearMap
        ((mfderiv 𝓘(ℝ, Fin (Module.finrank ℝ EP - Module.finrank ℝ EM) → ℝ)
          IP Subtype.val z).codRestrict _
          (verticalFiber_mfderiv_mem_ker IM π hπ_smooth hπ_subm c z)))

theorem verticalFiberTwoForm_def
    (π : P → M) (hπ_smooth : ContMDiff IP IM (⊤ : ℕ∞) π)
    (hπ_subm : ∀ x : P, Function.Surjective (mfderiv IP IM π x))
    (ωhat : ∀ x : P, (LinearMap.ker (mfderiv IP IM π x :
      TangentSpace IP x →ₗ[ℝ] TangentSpace IM (π x))) [⋀^Fin 2]→L[ℝ] That (π x))
    (c : M) :
    let _ := TauCeti.regularFiberChartedSpace (show (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) by simp)
      hπ_smooth BoundarylessManifold.isInteriorPoint (isRegularValue_of_surjective IM hπ_subm c)
    verticalFiberTwoForm IM Fhat π hπ_smooth hπ_subm ωhat c = fun z ↦
      ((trivializationAt Fhat That c).continuousLinearMapAt ℝ
        (π z.1)).compContinuousAlternatingMap
        ((ωhat z.1).compContinuousLinearMap
          ((mfderiv 𝓘(ℝ, Fin (Module.finrank ℝ EP - Module.finrank ℝ EM) → ℝ)
            IP Subtype.val z).codRestrict _
            (verticalFiber_mfderiv_mem_ker IM π hπ_smooth hπ_subm c z))) := by
  intro _; unfold verticalFiberTwoForm; rfl

@[simp]
theorem verticalFiberTwoForm_apply
    (π : P → M) (hπ_smooth : ContMDiff IP IM (⊤ : ℕ∞) π)
    (hπ_subm : ∀ x : P, Function.Surjective (mfderiv IP IM π x))
    (ωhat : ∀ x : P, (LinearMap.ker (mfderiv IP IM π x :
      TangentSpace IP x →ₗ[ℝ] TangentSpace IM (π x))) [⋀^Fin 2]→L[ℝ] That (π x))
    (c : M) (z : {x : P // π x = c}) :
    let _ := TauCeti.regularFiberChartedSpace (show (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) by simp)
      hπ_smooth BoundarylessManifold.isInteriorPoint (isRegularValue_of_surjective IM hπ_subm c)
    ∀ v : Fin 2 → TangentSpace 𝓘(ℝ, Fin (Module.finrank ℝ EP - Module.finrank ℝ EM) → ℝ) z,
      verticalFiberTwoForm IM Fhat π hπ_smooth hπ_subm ωhat c z v =
        (trivializationAt Fhat That c).continuousLinearMapAt ℝ (π z.1)
          (ωhat z.1 (fun i ↦
            ⟨mfderiv 𝓘(ℝ, Fin (Module.finrank ℝ EP - Module.finrank ℝ EM) → ℝ)
              IP Subtype.val z (v i),
              verticalFiber_mfderiv_mem_ker IM π hπ_smooth hπ_subm c z (v i)⟩)) := by
  intro _ v; rw [verticalFiberTwoForm_def]; rfl

/-- A vertical `2`-form `ω̂` on the total space `P` of a smooth locally trivial fiber bundle
`π : P → M` over an `n`-dimensional manifold `M`, taking values in `π^* T̂` (`rank T̂ = nHat`), is
a polysymplectic structure of rank `N` if `ω̂` is jointly smooth on `P` across base and fiber
directions, every fiber restriction is smooth and closed, `ω̂` is vertically non-degenerate, and `P`
admits a smooth isotropic vertical polylagrangian distribution `L` of rank `N * nHat` and corank `N`
in `ker(dπ)`. -/
structure IsPolysymplecticBundleForm
    [ContMDiffVectorBundle (⊤ : ℕ∞) Fhat That IM]
    (π : P → M) (n N nHat : ℕ)
    (ωhat : ∀ x : P, (LinearMap.ker (mfderiv IP IM π x :
      TangentSpace IP x →ₗ[ℝ] TangentSpace IM (π x))) [⋀^Fin 2]→L[ℝ] That (π x)) : Prop where
  /-- Base manifold dimension equals `n`. -/
  base_dim : Module.finrank ℝ EM = n
  /-- Coefficient bundle fiber is finite-dimensional. -/
  coeff_finiteDimensional : FiniteDimensional ℝ Fhat
  /-- Coefficient bundle fiber dimension equals `nHat`. -/
  coeff_dim : Module.finrank ℝ Fhat = nHat
  /-- The bundle projection is smooth. -/
  proj_smooth : ContMDiff IP IM (⊤ : ℕ∞) π
  /-- The bundle projection is a submersion at every point. -/
  proj_submersion : ∀ x : P, Function.Surjective (mfderiv IP IM π x)
  /-- The bundle projection is surjective. -/
  proj_surjective : Function.Surjective π
  /-- `π : P → M` is a smooth locally trivial fiber bundle with a typical fiber manifold `Q`. -/
  local_trivial : ∃ (Q : Type uP) (_ : TopologicalSpace Q)
    (_ : ChartedSpace (Fin (Module.finrank ℝ EP - Module.finrank ℝ EM) → ℝ) Q)
    (_ : IsManifold 𝓘(ℝ, Fin (Module.finrank ℝ EP - Module.finrank ℝ EM) → ℝ) (⊤ : ℕ∞) Q),
    Nonempty Q ∧
    ∀ y : M, ∃ e : Bundle.Trivialization Q π,
      y ∈ e.baseSet ∧
      ContMDiffOn IP (IM.prod 𝓘(ℝ, Fin (Module.finrank ℝ EP - Module.finrank ℝ EM) → ℝ))
        (⊤ : ℕ∞) e e.source ∧
      ContMDiffOn (IM.prod 𝓘(ℝ, Fin (Module.finrank ℝ EP - Module.finrank ℝ EM) → ℝ)) IP
        (⊤ : ℕ∞) e.toOpenPartialHomeomorph.symm e.target
  /-- `ω̂` is jointly smooth across base and fiber directions on `P`: around every `x₀ : P`,
  after locally trivializing `T̂`, `ω̂` extends locally on an open neighborhood in `P` to a smooth
  `F̂`-valued `2`-form on `P`. -/
  joint_smooth : ∀ x₀ : P,
    ∃ (ωtilde : RoughForm IP P Fhat 2) (U : Set P), IsOpen U ∧ x₀ ∈ U ∧
      U ⊆ π ⁻¹' (trivializationAt Fhat That (π x₀)).baseSet ∧
      ContMDiffOn IP (IP.prod 𝓘(ℝ, EP [⋀^Fin 2]→L[ℝ] Fhat)) (⊤ : ℕ∞)
        (fun x ↦ Bundle.TotalSpace.mk' (EP [⋀^Fin 2]→L[ℝ] Fhat) x (ωtilde x)) U ∧
      ∀ x ∈ U, ∀ v : Fin 2 → LinearMap.ker (mfderiv IP IM π x :
          TangentSpace IP x →ₗ[ℝ] TangentSpace IM (π x)),
        (trivializationAt Fhat That (π x₀)).continuousLinearMapAt ℝ (π x)
          (ωhat x v) = ωtilde x (fun i ↦ (v i : TangentSpace IP x))
  /-- On every regular fiber, the restricted `2`-form is smooth. -/
  fiber_smooth : ∀ c : M,
    let _ := TauCeti.regularFiberChartedSpace (show (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) by simp)
      proj_smooth BoundarylessManifold.isInteriorPoint
      (isRegularValue_of_surjective IM proj_submersion c)
    have := (TauCeti.isManifold_regularFiber (show (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) by simp)
      proj_smooth BoundarylessManifold.isInteriorPoint
      (isRegularValue_of_surjective IM proj_submersion c)).of_le
      (show (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) by simp)
    TauCeti.IsSmoothForm
      (I := 𝓘(ℝ, Fin (Module.finrank ℝ EP - Module.finrank ℝ EM) → ℝ)) (⊤ : ℕ∞)
      (verticalFiberTwoForm IM Fhat π proj_smooth proj_submersion ωhat c)
  /-- On every regular fiber, the restricted `2`-form is closed (`d_V ω̂ = 0`). -/
  fiber_closed : ∀ c : M,
    let _ := TauCeti.regularFiberChartedSpace (show (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) by simp)
      proj_smooth BoundarylessManifold.isInteriorPoint
      (isRegularValue_of_surjective IM proj_submersion c)
    TauCeti.mextDeriv
      (I := 𝓘(ℝ, Fin (Module.finrank ℝ EP - Module.finrank ℝ EM) → ℝ))
      (verticalFiberTwoForm IM Fhat π proj_smooth proj_submersion ωhat c) = 0
  /-- `ω̂` is non-degenerate on vertical tangent vectors. -/
  nondegenerate : ∀ (x : P) (v : LinearMap.ker (mfderiv IP IM π x :
    TangentSpace IP x →ₗ[ℝ] TangentSpace IM (π x))),
    (ωhat x).toAlternatingMap.curryLeft v = 0 → v = 0
  /-- Existence of a smooth isotropic vertical polylagrangian distribution `L` of rank `N * nHat`
  and corank `N` inside the vertical bundle `ker(dπ)`. -/
  hasPolylagrangian : ∃ L : ∀ x : P, Submodule ℝ (TangentSpace IP x),
    IsContMDiffDistribution IP (⊤ : ℕ∞) (N * nHat) L ∧ ∀ x : P,
      L x ≤ LinearMap.ker (mfderiv IP IM π x : TangentSpace IP x →ₗ[ℝ] TangentSpace IM (π x)) ∧
      Module.finrank ℝ (L x) = N * nHat ∧
      Module.finrank ℝ
        (LinearMap.ker (mfderiv IP IM π x : TangentSpace IP x →ₗ[ℝ] TangentSpace IM (π x))) =
        N * nHat + N ∧
      ∀ (u v : LinearMap.ker (mfderiv IP IM π x :
        TangentSpace IP x →ₗ[ℝ] TangentSpace IM (π x))),
        (u : TangentSpace IP x) ∈ L x → (v : TangentSpace IP x) ∈ L x → ωhat x ![u, v] = 0

end BundleCoeff

end ExplicitBundle

section Finrank

variable
  [Nonempty P] {IM : ModelWithCorners ℝ EM HM} [IM.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM (⊤ : ℕ∞) M]
  {Fhat : Type*} [NormedAddCommGroup Fhat] [NormedSpace ℝ Fhat]
  {That : M → Type*} [∀ y, AddCommGroup (That y)] [∀ y, Module ℝ (That y)]
  [∀ y, TopologicalSpace (That y)] [TopologicalSpace (Bundle.TotalSpace Fhat That)]
  [FiberBundle Fhat That] [VectorBundle ℝ Fhat That]
  [ContMDiffVectorBundle (⊤ : ℕ∞) Fhat That IM]

/-- The total space of a nonempty polysymplectic fiber bundle of rank `N` over an `n`-dimensional
base with `nHat`-dimensional coefficient bundle has dimension `N * nHat + N + n`. -/
theorem IsPolysymplecticBundleForm.finrank_totalSpace
    {π : P → M} {n N nHat : ℕ}
    {ωhat : ∀ x : P, (LinearMap.ker (mfderiv IP IM π x :
      TangentSpace IP x →ₗ[ℝ] TangentSpace IM (π x))) [⋀^Fin 2]→L[ℝ] That (π x)}
    (h : IsPolysymplecticBundleForm IM Fhat π n N nHat ωhat) :
    Module.finrank ℝ EP = N * nHat + N + n := by
  obtain ⟨x⟩ := ‹Nonempty P›
  obtain ⟨L, -, hL⟩ := h.hasPolylagrangian
  have hrng : LinearMap.range
      (mfderiv IP IM π x : TangentSpace IP x →ₗ[ℝ] TangentSpace IM (π x)) = ⊤ :=
    LinearMap.range_eq_top.mpr (h.proj_submersion x)
  have hrank := LinearMap.finrank_range_add_finrank_ker
    (mfderiv IP IM π x : TangentSpace IP x →ₗ[ℝ] TangentSpace IM (π x))
  rw [hrng, finrank_top, (hL x).2.2.1] at hrank
  have hEP : Module.finrank ℝ (TangentSpace IP x) = Module.finrank ℝ EP := rfl
  rw [hEP, show Module.finrank ℝ (TangentSpace IM (π x)) = n from h.base_dim] at hrank; linarith

/-- Whenever `n ≠ nHat`, the total space dimension `N * nHat + N + n` differs from the slip
`N * nHat + N + nHat` written in `main.tex:383`. -/
theorem IsPolysymplecticBundleForm.finrank_totalSpace_ne_paper_slip
    {π : P → M} {n N nHat : ℕ}
    {ωhat : ∀ x : P, (LinearMap.ker (mfderiv IP IM π x :
      TangentSpace IP x →ₗ[ℝ] TangentSpace IM (π x))) [⋀^Fin 2]→L[ℝ] That (π x)}
    (h : IsPolysymplecticBundleForm IM Fhat π n N nHat ωhat) (hne : n ≠ nHat) :
    Module.finrank ℝ EP ≠ N * nHat + N + nHat := by
  rw [h.finrank_totalSpace]; omega

end Finrank

end PolysymplecticBundle

/-! ### Canonical Polysymplectic Form Properties (Equations (17)–(19)) -/

/-- The vertical exterior derivative of the canonical polycanonical form `θ̂` equals `-ω̂`
(Equation (18)). -/
theorem verticalExtDeriv_polycanonicalForm {n N nHat : ℕ}
    (z : OrdinaryMultiphaseCoord n N nHat) :
    verticalExtDeriv polycanonicalForm z = -polysymplecticForm N nHat := by
  rw [verticalExtDeriv_def]; ext u : 1
  rw [show u = ![u 0, u 1] by funext j; fin_cases j <;> rfl]
  let θslice : VerticalOrdinaryCoord N nHat →
      VerticalOrdinaryCoord N nHat [⋀^Fin 1]→L[ℝ] (Fin nHat → ℝ) :=
    fun y ↦ polycanonicalForm (z.1, y)
  let θlin : VerticalOrdinaryCoord N nHat →L[ℝ]
      (VerticalOrdinaryCoord N nHat [⋀^Fin 1]→L[ℝ] (Fin nHat → ℝ)) :=
    ∑ i : Fin N, ∑ a : Fin nHat,
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N × Fin nHat ↦ ℝ) (i, a)).comp
        (ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin N × Fin nHat → ℝ))).smulRight
        ((ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
          (Pi.single a (1 : ℝ))).compContinuousAlternatingMap (vdqForm i))
  have hθslice_eq : θslice = θlin := by
    ext y v a; simp [θslice, θlin, polycanonicalForm_apply, ContinuousAlternatingMap.sum_apply,
      Pi.single_apply, mul_comm]
  have hθdiff : DifferentiableAt ℝ θslice z.2 := by rw [hθslice_eq]; exact θlin.differentiableAt
  rw [TauCeti.extDeriv_apply_pair_of_differentiableAt hθdiff (u 0) (u 1)]
  have hlin : ∀ (w dir : VerticalOrdinaryCoord N nHat),
      fderiv ℝ (fun y ↦ θslice y (fun _ ↦ w)) z.2 dir =
        fun a ↦ ∑ i : Fin N, dir.2 (i, a) * w.1 i := by
    intro w dir
    let L : VerticalOrdinaryCoord N nHat →L[ℝ] (Fin nHat → ℝ) := ∑ i : Fin N, ∑ a : Fin nHat,
      (w.1 i • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N × Fin nHat ↦ ℝ)
        (i, a)).comp (ContinuousLinearMap.snd ℝ (Fin N → ℝ)
        (Fin N × Fin nHat → ℝ)))).smulRight (Pi.single a (1 : ℝ))
    have hL : (fun y ↦ θslice y (fun _ ↦ w)) = L := by
      ext y a; simp [θslice, L, polycanonicalForm_apply, Pi.single_apply, mul_comm]
    rw [hL, ContinuousLinearMap.fderiv]; ext a; simp [L, Pi.single_apply, mul_comm]
  rw [hlin (u 1) (u 0), hlin (u 0) (u 1)]
  ext a
  simp only [Pi.sub_apply, ContinuousAlternatingMap.neg_apply, Pi.neg_apply,
    ← Finset.sum_sub_distrib]
  rw [polysymplecticForm_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-- The canonical polysymplectic form `ω̂` is vertically closed (`d_V ω̂ = 0`). -/
theorem verticalExtDeriv_polysymplecticForm {n N nHat : ℕ}
    (z : OrdinaryMultiphaseCoord n N nHat) :
    verticalExtDeriv (fun _ : OrdinaryMultiphaseCoord n N nHat ↦ polysymplecticForm N nHat) z =
      0 := by
  rw [verticalExtDeriv_def, ContinuousAlternatingMap.extDeriv_const]; rfl

/-- Non-degeneracy of the canonical polysymplectic form `ω̂` when `0 < nHat`:
`i_v ω̂ = 0 → v = 0`. -/
theorem polysymplecticForm_nondegenerate {N nHat : ℕ} (hnHat : 0 < nHat)
    (v : VerticalOrdinaryCoord N nHat) (hv : (polysymplecticForm N nHat).curryLeft v = 0) :
    v = 0 := by
  let a₀ : Fin nHat := ⟨0, hnHat⟩
  ext i
  · have h := congrFun (DFunLike.congr_fun hv ![vBasisP i a₀]) a₀
    rw [curryLeft_apply_apply, polysymplecticForm_apply] at h
    simpa [vBasisP_def, Pi.single_apply] using h
  · obtain ⟨i, a⟩ := i
    have h := congrFun (DFunLike.congr_fun hv ![vBasisQ i]) a
    rw [curryLeft_apply_apply, polysymplecticForm_apply] at h
    simpa [vBasisQ_def, Pi.single_apply] using h

/-- The canonical polylagrangian vertical subspace `L = {v | v.1 = 0}` spanned by
`∂/∂p_i^a`. -/
def polylagrangianSubspace (N nHat : ℕ) : Submodule ℝ (VerticalOrdinaryCoord N nHat) where
  carrier := {v : VerticalOrdinaryCoord N nHat | v.1 = 0}
  zero_mem' := rfl
  add_mem' ha hb := by dsimp at ha hb ⊢; rw [ha, hb, add_zero]
  smul_mem' c _ ha := by dsimp at ha ⊢; rw [ha, smul_zero]

@[simp]
theorem mem_polylagrangianSubspace (N nHat : ℕ) (v : VerticalOrdinaryCoord N nHat) :
    v ∈ polylagrangianSubspace N nHat ↔ v.1 = 0 := Iff.rfl

/-- `VerticalOrdinaryCoord N nHat` has dimension `N * (nHat + 1)`. -/
theorem finrank_verticalOrdinaryCoord (N nHat : ℕ) :
    Module.finrank ℝ (VerticalOrdinaryCoord N nHat) = N * (nHat + 1) := by
  rw [Module.finrank_prod, Module.finrank_pi, Module.finrank_pi]
  simp only [Fintype.card_fin, Fintype.card_prod]; ring

/-- The canonical polylagrangian subspace `polylagrangianSubspace N nHat` has dimension `N * nHat`
(codimension `N` in `VerticalOrdinaryCoord N nHat`). -/
theorem finrank_polylagrangianSubspace (N nHat : ℕ) :
    Module.finrank ℝ (polylagrangianSubspace N nHat) = N * nHat := by
  let e : (Fin N × Fin nHat → ℝ) ≃ₗ[ℝ] polylagrangianSubspace N nHat :=
    { toFun := fun p ↦ ⟨(0, p), rfl⟩, invFun := fun v ↦ v.1.2, left_inv := fun _ ↦ rfl,
      right_inv := fun v ↦ Subtype.ext (Prod.ext v.2.symm rfl),
      map_add' := fun _ _ ↦ by ext <;> simp, map_smul' := fun _ _ ↦ by ext <;> simp }
  rw [← e.finrank_eq, Module.finrank_pi]; simp

/-- `polylagrangianSubspace N nHat` has rank `N * nHat` (codimension `N` in
`VerticalOrdinaryCoord N nHat` of rank `N * (nHat + 1)`) and is isotropic for
`polysymplecticForm N nHat`. -/
theorem polylagrangian_isotropic (N nHat : ℕ) :
    Module.finrank ℝ (polylagrangianSubspace N nHat) = N * nHat ∧
    Module.finrank ℝ (VerticalOrdinaryCoord N nHat) = N * (nHat + 1) ∧
    ∀ u ∈ polylagrangianSubspace N nHat, ∀ v ∈ polylagrangianSubspace N nHat,
      polysymplecticForm N nHat ![u, v] = 0 := by
  refine ⟨finrank_polylagrangianSubspace N nHat, finrank_verticalOrdinaryCoord N nHat, ?_⟩
  intro u hu v hv; ext a
  simp only [polysymplecticForm_apply, Pi.zero_apply]
  exact Finset.sum_eq_zero fun i _ ↦ by
    have hu0 : u.1 i = 0 := congrFun hu i
    have hv0 : v.1 i = 0 := congrFun hv i
    change u.1 i * v.2 (i, a) - v.1 i * u.2 (i, a) = 0
    rw [hu0, hv0]; ring

/-- The canonical polylagrangian subspace `{v | v.1 = 0 ∧ v.2.1 = 0}` inside
`OrdinaryMultiphaseCoord n N nHat`. -/
def ordPolylagrangianSubspace (n N nHat : ℕ) :
    Submodule ℝ (OrdinaryMultiphaseCoord n N nHat) where
  carrier := {v : OrdinaryMultiphaseCoord n N nHat | v.1 = 0 ∧ v.2.1 = 0}
  zero_mem' := ⟨rfl, rfl⟩
  add_mem' ha hb := ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩
  smul_mem' c _ ha := ⟨by simp [ha.1], by simp [ha.2]⟩

@[simp]
theorem mem_ordPolylagrangianSubspace (n N nHat : ℕ) (v : OrdinaryMultiphaseCoord n N nHat) :
    v ∈ ordPolylagrangianSubspace n N nHat ↔ v.1 = 0 ∧ v.2.1 = 0 := Iff.rfl

/-- The coordinate polylagrangian subspace `ordPolylagrangianSubspace n N nHat` has dimension
`N * nHat`. -/
theorem finrank_ordPolylagrangianSubspace (n N nHat : ℕ) :
    Module.finrank ℝ (ordPolylagrangianSubspace n N nHat) = N * nHat := by
  let e : (Fin N × Fin nHat → ℝ) ≃ₗ[ℝ] ordPolylagrangianSubspace n N nHat :=
    { toFun := fun p ↦ ⟨(0, (0, p)), rfl, rfl⟩, invFun := fun v ↦ v.1.2.2,
      left_inv := fun _ ↦ rfl,
      right_inv := fun v ↦ Subtype.ext (Prod.ext v.2.1.symm (Prod.ext v.2.2.symm rfl)),
      map_add' := fun _ _ ↦ by ext <;> simp, map_smul' := fun _ _ ↦ by ext <;> simp }
  rw [← e.finrank_eq, Module.finrank_pi]; simp

/-- The constant distribution `z ↦ ordPolylagrangianSubspace n N nHat` is a smooth distribution of
rank `N * nHat` on `OrdinaryMultiphaseCoord n N nHat`. -/
theorem isContMDiffDistribution_polylagrangianSubspace (n N nHat : ℕ) :
    TauCeti.IsContMDiffDistribution 𝓘(ℝ, OrdinaryMultiphaseCoord n N nHat) (⊤ : ℕ∞) (N * nHat)
      (fun _ : OrdinaryMultiphaseCoord n N nHat ↦ ordPolylagrangianSubspace n N nHat) := by
  simpa [finrank_ordPolylagrangianSubspace n N nHat] using
    TauCeti.isContMDiffDistribution_const (𝕜 := ℝ) (n := ((⊤ : ℕ∞) : WithTop ℕ∞))
      (ordPolylagrangianSubspace n N nHat)

/-- The constant distribution `z ↦ ordPolylagrangianSubspace n N nHat` is involutive. -/
theorem isInvolutiveDistribution_polylagrangianSubspace (n N nHat : ℕ) :
    TauCeti.IsInvolutiveDistribution 𝓘(ℝ, OrdinaryMultiphaseCoord n N nHat)
      (fun _ : OrdinaryMultiphaseCoord n N nHat ↦ ordPolylagrangianSubspace n N nHat) := by
  have hclosed : IsClosed
      (ordPolylagrangianSubspace n N nHat : Set (OrdinaryMultiphaseCoord n N nHat)) := by
    change IsClosed {v : OrdinaryMultiphaseCoord n N nHat | v.1 = 0 ∧ v.2.1 = 0}
    exact (isClosed_eq continuous_fst continuous_zero).inter
      (isClosed_eq (continuous_fst.comp continuous_snd) continuous_zero)
  exact TauCeti.isInvolutiveDistribution_const hclosed

/-- Restriction of the canonical polysymplectic `2`-form `polysymplecticForm N nHat` to the
vertical tangent bundle `ker (dπ)` of `OrdinaryMultiphaseCoord n N nHat → (Fin n → ℝ)`. -/
noncomputable def ordPolysymplecticBundleForm (n N nHat : ℕ)
    (x : OrdinaryMultiphaseCoord n N nHat) :
    (LinearMap.ker (mfderiv 𝓘(ℝ, OrdinaryMultiphaseCoord n N nHat) 𝓘(ℝ, Fin n → ℝ)
      (fun z : OrdinaryMultiphaseCoord n N nHat ↦ z.1) x :
      TangentSpace 𝓘(ℝ, OrdinaryMultiphaseCoord n N nHat) x →ₗ[ℝ]
        TangentSpace 𝓘(ℝ, Fin n → ℝ) x.1)) [⋀^Fin 2]→L[ℝ]
    Bundle.Trivial (Fin n → ℝ) (Fin nHat → ℝ) x.1 :=
  (polysymplecticForm N nHat).compContinuousLinearMap
    (((ContinuousLinearMap.snd ℝ (Fin n → ℝ) (VerticalOrdinaryCoord N nHat)).comp
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).toContinuousLinearMap).comp
      (Submodule.subtypeL _))

theorem ordPolysymplecticBundleForm_def (n N nHat : ℕ) (x : OrdinaryMultiphaseCoord n N nHat) :
    ordPolysymplecticBundleForm n N nHat x =
      (polysymplecticForm N nHat).compContinuousLinearMap
        (((ContinuousLinearMap.snd ℝ (Fin n → ℝ) (VerticalOrdinaryCoord N nHat)).comp
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).toContinuousLinearMap).comp
          (Submodule.subtypeL _)) := by
  unfold ordPolysymplecticBundleForm; rfl

@[simp]
theorem ordPolysymplecticBundleForm_apply (n N nHat : ℕ)
    (x : OrdinaryMultiphaseCoord n N nHat)
    (v : Fin 2 → LinearMap.ker (mfderiv 𝓘(ℝ, OrdinaryMultiphaseCoord n N nHat) 𝓘(ℝ, Fin n → ℝ)
      (fun z : OrdinaryMultiphaseCoord n N nHat ↦ z.1) x :
      TangentSpace 𝓘(ℝ, OrdinaryMultiphaseCoord n N nHat) x →ₗ[ℝ]
        TangentSpace 𝓘(ℝ, Fin n → ℝ) x.1)) :
    ordPolysymplecticBundleForm n N nHat x v =
      polysymplecticForm N nHat
        (fun i ↦ (NormedSpace.fromTangentSpace (𝕜 := ℝ) x (v i :
          TangentSpace 𝓘(ℝ, OrdinaryMultiphaseCoord n N nHat) x)).2) := by
  rw [ordPolysymplecticBundleForm_def]; rfl

private lemma mfderiv_fst_ordinary_apply (n N nHat : ℕ)
    (x : OrdinaryMultiphaseCoord n N nHat)
    (v : TangentSpace 𝓘(ℝ, OrdinaryMultiphaseCoord n N nHat) x) :
    mfderiv 𝓘(ℝ, OrdinaryMultiphaseCoord n N nHat) 𝓘(ℝ, Fin n → ℝ)
      (fun z : OrdinaryMultiphaseCoord n N nHat ↦ z.1) x v =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) x v).1 := by
  change mfderiv 𝓘(ℝ, OrdinaryMultiphaseCoord n N nHat) 𝓘(ℝ, Fin n → ℝ)
    (ContinuousLinearMap.fst ℝ (Fin n → ℝ) (VerticalOrdinaryCoord N nHat)) x v = _
  rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]; rfl

private lemma mfderiv_snd_ordinary_apply (n N nHat : ℕ)
    (x : OrdinaryMultiphaseCoord n N nHat)
    (v : TangentSpace 𝓘(ℝ, OrdinaryMultiphaseCoord n N nHat) x) :
    NormedSpace.fromTangentSpace (𝕜 := ℝ) x.2
      (mfderiv 𝓘(ℝ, OrdinaryMultiphaseCoord n N nHat) 𝓘(ℝ, VerticalOrdinaryCoord N nHat)
        Prod.snd x v) =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) x v).2 := by
  change mfderiv 𝓘(ℝ, OrdinaryMultiphaseCoord n N nHat) 𝓘(ℝ, VerticalOrdinaryCoord N nHat)
    (ContinuousLinearMap.snd ℝ (Fin n → ℝ) (VerticalOrdinaryCoord N nHat)) x v = _
  rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]; rfl

/-- For `0 < nHat`, the canonical polysymplectic form `ω̂` on `OrdinaryMultiphaseCoord n N nHat`
defines a global polysymplectic fiber bundle structure over `Fin n → ℝ` with trivial coefficient
bundle `Bundle.Trivial (Fin n → ℝ) (Fin nHat → ℝ)`. -/
theorem isPolysymplecticBundleForm_polysymplecticForm (n N nHat : ℕ) (hnHat : 0 < nHat) :
    IsPolysymplecticBundleForm 𝓘(ℝ, Fin n → ℝ) (Fin nHat → ℝ)
      (fun z : OrdinaryMultiphaseCoord n N nHat ↦ z.1) n N nHat
      (ordPolysymplecticBundleForm n N nHat) := by
  let π : OrdinaryMultiphaseCoord n N nHat → (Fin n → ℝ) := fun z ↦ z.1
  have hπ_smooth : ContMDiff 𝓘(ℝ, OrdinaryMultiphaseCoord n N nHat) 𝓘(ℝ, Fin n → ℝ) (⊤ : ℕ∞) π :=
    (ContinuousLinearMap.fst ℝ (Fin n → ℝ) (VerticalOrdinaryCoord N nHat)).contMDiff
  have hπ_subm : ∀ x : OrdinaryMultiphaseCoord n N nHat, Function.Surjective
      (mfderiv 𝓘(ℝ, OrdinaryMultiphaseCoord n N nHat) 𝓘(ℝ, Fin n → ℝ) π x) :=
    fun x y ↦ ⟨(NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (y, 0), by
      dsimp only [π]; rw [mfderiv_fst_ordinary_apply]; rfl⟩
  have hfib : ∀ c : Fin n → ℝ,
      let _ := TauCeti.regularFiberChartedSpace (show (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) by simp)
        hπ_smooth BoundarylessManifold.isInteriorPoint
        (isRegularValue_of_surjective 𝓘(ℝ, Fin n → ℝ) hπ_subm c)
      have _ := (TauCeti.isManifold_regularFiber (show (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) by simp)
        hπ_smooth BoundarylessManifold.isInteriorPoint
        (isRegularValue_of_surjective 𝓘(ℝ, Fin n → ℝ) hπ_subm c)).of_le
        (show (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) by simp)
      TauCeti.IsSmoothForm
        (I := 𝓘(ℝ, Fin (Module.finrank ℝ (OrdinaryMultiphaseCoord n N nHat) -
          Module.finrank ℝ (Fin n → ℝ)) → ℝ)) (⊤ : ℕ∞)
        (verticalFiberTwoForm 𝓘(ℝ, Fin n → ℝ) (Fin nHat → ℝ) π hπ_smooth hπ_subm
          (ordPolysymplecticBundleForm n N nHat) c) ∧
      TauCeti.mextDeriv
        (I := 𝓘(ℝ, Fin (Module.finrank ℝ (OrdinaryMultiphaseCoord n N nHat) -
          Module.finrank ℝ (Fin n → ℝ)) → ℝ))
        (verticalFiberTwoForm 𝓘(ℝ, Fin n → ℝ) (Fin nHat → ℝ) π hπ_smooth hπ_subm
          (ordPolysymplecticBundleForm n N nHat) c) = 0 := by
    intro c _ _
    have hmfd := TauCeti.isManifold_regularFiber (show (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) by simp)
      hπ_smooth BoundarylessManifold.isInteriorPoint
      (isRegularValue_of_surjective 𝓘(ℝ, Fin n → ℝ) hπ_subm c)
    have _ : IsManifold 𝓘(ℝ, Fin (Module.finrank ℝ (OrdinaryMultiphaseCoord n N nHat) -
        Module.finrank ℝ (Fin n → ℝ)) → ℝ) 2
        {x : OrdinaryMultiphaseCoord n N nHat // π x = c} := hmfd.of_le (by simp)
    have hemb := TauCeti.isSmoothEmbedding_coe_regularFiber
      (show (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) by simp) hπ_smooth BoundarylessManifold.isInteriorPoint
      (isRegularValue_of_surjective 𝓘(ℝ, Fin n → ℝ) hπ_subm c)
    let g : {x : OrdinaryMultiphaseCoord n N nHat // π x = c} → VerticalOrdinaryCoord N nHat :=
      fun z ↦ z.1.2
    have hg : ContMDiff 𝓘(ℝ, Fin (Module.finrank ℝ (OrdinaryMultiphaseCoord n N nHat) -
        Module.finrank ℝ (Fin n → ℝ)) → ℝ) 𝓘(ℝ, VerticalOrdinaryCoord N nHat) (⊤ : ℕ∞) g :=
      (ContinuousLinearMap.snd ℝ (Fin n → ℝ) (VerticalOrdinaryCoord N nHat)).contMDiff.comp
        hemb.isImmersion.contMDiff
    have hpull : verticalFiberTwoForm 𝓘(ℝ, Fin n → ℝ) (Fin nHat → ℝ) π hπ_smooth hπ_subm
        (ordPolysymplecticBundleForm n N nHat) c =
        (TauCeti.SmoothForm.mpullback g hg
          (TauCeti.SmoothForm.const (polysymplecticForm N nHat))).1 := by
      ext z v a
      rw [TauCeti.SmoothForm.mpullback_apply, TauCeti.SmoothForm.const_apply,
        verticalFiberTwoForm_apply 𝓘(ℝ, Fin n → ℝ) (Fin nHat → ℝ) π hπ_smooth hπ_subm
          (ordPolysymplecticBundleForm n N nHat) c z v, ordPolysymplecticBundleForm_apply]
      simp only [Bundle.Trivial.eq_trivialization,
        Bundle.Trivial.continuousLinearMapAt_trivialization, ContinuousLinearMap.id_apply]
      refine congrArg (fun f ↦ polysymplecticForm N nHat f a) (funext fun i ↦ ?_)
      have hsub := (hemb.isImmersion.contMDiff.mdifferentiable (by simp)) z
      have hsnd : MDifferentiableAt 𝓘(ℝ, OrdinaryMultiphaseCoord n N nHat)
          𝓘(ℝ, VerticalOrdinaryCoord N nHat) Prod.snd z.1 :=
        ((ContinuousLinearMap.snd ℝ (Fin n → ℝ)
          (VerticalOrdinaryCoord N nHat)).contMDiff (n := (⊤ : ℕ∞))).mdifferentiable
          (by simp) z.1
      have h1 : g = Prod.snd ∘ Subtype.val := rfl
      rw [h1, mfderiv_comp z hsnd hsub, ContinuousLinearMap.comp_apply]
      exact (mfderiv_snd_ordinary_apply n N nHat z.1 _).symm
    refine ⟨?_, ?_⟩
    · rw [hpull]; exact (TauCeti.SmoothForm.mpullback g hg
        (TauCeti.SmoothForm.const (polysymplecticForm N nHat))).isSmoothForm
    · rw [hpull]; exact (TauCeti.SmoothForm.isClosed_def _).mp
        ((TauCeti.SmoothForm.isClosed_const (polysymplecticForm N nHat)).mpullback g hg)
  have hπ_surj : Function.Surjective π := fun y ↦ ⟨(y, 0), rfl⟩
  have hloc_triv : ∃ (Q : Type) (_ : TopologicalSpace Q)
      (_ : ChartedSpace (Fin (Module.finrank ℝ (OrdinaryMultiphaseCoord n N nHat) -
        Module.finrank ℝ (Fin n → ℝ)) → ℝ) Q)
      (_ : IsManifold 𝓘(ℝ, Fin (Module.finrank ℝ (OrdinaryMultiphaseCoord n N nHat) -
        Module.finrank ℝ (Fin n → ℝ)) → ℝ) (⊤ : ℕ∞) Q),
      Nonempty Q ∧
      ∀ y : Fin n → ℝ, ∃ e : Bundle.Trivialization Q π,
        y ∈ e.baseSet ∧
        ContMDiffOn 𝓘(ℝ, OrdinaryMultiphaseCoord n N nHat)
          (𝓘(ℝ, Fin n → ℝ).prod 𝓘(ℝ, Fin (Module.finrank ℝ (OrdinaryMultiphaseCoord n N nHat) -
            Module.finrank ℝ (Fin n → ℝ)) → ℝ)) (⊤ : ℕ∞) e e.source ∧
        ContMDiffOn
          (𝓘(ℝ, Fin n → ℝ).prod 𝓘(ℝ, Fin (Module.finrank ℝ (OrdinaryMultiphaseCoord n N nHat) -
            Module.finrank ℝ (Fin n → ℝ)) → ℝ))
          𝓘(ℝ, OrdinaryMultiphaseCoord n N nHat) (⊤ : ℕ∞)
          e.toOpenPartialHomeomorph.symm e.target := by
    let d := Module.finrank ℝ (OrdinaryMultiphaseCoord n N nHat) - Module.finrank ℝ (Fin n → ℝ)
    have hd : Module.finrank ℝ (VerticalOrdinaryCoord N nHat) = d := by
      simp [d, Module.finrank_prod]
    let eV_lin : VerticalOrdinaryCoord N nHat ≃ₗ[ℝ] (Fin d → ℝ) :=
      (Module.finBasis ℝ (VerticalOrdinaryCoord N nHat)).equivFun.trans
        (LinearEquiv.piCongrLeft ℝ (fun _ ↦ ℝ) (finCongr hd))
    let eV : VerticalOrdinaryCoord N nHat ≃L[ℝ] (Fin d → ℝ) :=
      { toLinearEquiv := eV_lin
        continuous_toFun := eV_lin.toLinearMap.continuous_of_finiteDimensional
        continuous_invFun := eV_lin.symm.toLinearMap.continuous_of_finiteDimensional }
    let hΦ : OrdinaryMultiphaseCoord n N nHat ≃L[ℝ] (Fin n → ℝ) × (Fin d → ℝ) :=
      (ContinuousLinearEquiv.refl ℝ (Fin n → ℝ)).prodCongr eV
    let e : Bundle.Trivialization (Fin d → ℝ) π :=
      { toOpenPartialHomeomorph := hΦ.toHomeomorph.toOpenPartialHomeomorph
        baseSet := Set.univ
        open_baseSet := isOpen_univ
        source_eq := by simp
        target_eq := by simp
        proj_toFun := fun _ _ ↦ rfl }
    refine ⟨Fin d → ℝ, inferInstance, inferInstance, inferInstance, ⟨0⟩, fun y ↦ ?_⟩
    have hsnd_vert : ContMDiff 𝓘(ℝ, OrdinaryMultiphaseCoord n N nHat)
        𝓘(ℝ, VerticalOrdinaryCoord N nHat) ((⊤ : ℕ∞) : WithTop ℕ∞)
        (Prod.snd : OrdinaryMultiphaseCoord n N nHat → VerticalOrdinaryCoord N nHat) :=
      (ContinuousLinearMap.snd ℝ (Fin n → ℝ) (VerticalOrdinaryCoord N nHat)).contMDiff
    have he_cont : ContMDiff 𝓘(ℝ, OrdinaryMultiphaseCoord n N nHat)
        (𝓘(ℝ, Fin n → ℝ).prod 𝓘(ℝ, Fin d → ℝ)) ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun z : OrdinaryMultiphaseCoord n N nHat ↦ (z.1, eV z.2)) :=
      hπ_smooth.prodMk (eV.toContinuousLinearMap.contMDiff.comp hsnd_vert)
    have he_symm_add : ContMDiff (𝓘(ℝ, Fin n → ℝ).prod 𝓘(ℝ, Fin d → ℝ))
        𝓘(ℝ, OrdinaryMultiphaseCoord n N nHat) ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun p : (Fin n → ℝ) × (Fin d → ℝ) ↦
          ContinuousLinearMap.inl ℝ (Fin n → ℝ) (VerticalOrdinaryCoord N nHat) p.1 +
          ContinuousLinearMap.inr ℝ (Fin n → ℝ) (VerticalOrdinaryCoord N nHat) (eV.symm p.2)) :=
      ((ContinuousLinearMap.inl ℝ (Fin n → ℝ) (VerticalOrdinaryCoord N nHat)).contMDiff.comp
        contMDiff_fst).add
        ((ContinuousLinearMap.inr ℝ (Fin n → ℝ) (VerticalOrdinaryCoord N nHat)).contMDiff.comp
          (eV.symm.toContinuousLinearMap.contMDiff.comp contMDiff_snd))
    have he_symm_eq : (fun p : (Fin n → ℝ) × (Fin d → ℝ) ↦
          ContinuousLinearMap.inl ℝ (Fin n → ℝ) (VerticalOrdinaryCoord N nHat) p.1 +
          ContinuousLinearMap.inr ℝ (Fin n → ℝ) (VerticalOrdinaryCoord N nHat) (eV.symm p.2)) =
        e.toOpenPartialHomeomorph.symm := by
      ext p <;> simp [e, hΦ]
    refine ⟨e, Set.mem_univ y, ?_, ?_⟩
    · exact he_cont.contMDiffOn
    · rw [← he_symm_eq]
      exact he_symm_add.contMDiffOn
  have hjoint : ∀ x₀ : OrdinaryMultiphaseCoord n N nHat,
      ∃ (ωtilde : RoughForm 𝓘(ℝ, OrdinaryMultiphaseCoord n N nHat)
          (OrdinaryMultiphaseCoord n N nHat) (Fin nHat → ℝ) 2)
        (U : Set (OrdinaryMultiphaseCoord n N nHat)), IsOpen U ∧ x₀ ∈ U ∧
        U ⊆ π ⁻¹' (trivializationAt (Fin nHat → ℝ) (Bundle.Trivial (Fin n → ℝ) (Fin nHat → ℝ))
          (π x₀)).baseSet ∧
        ContMDiffOn 𝓘(ℝ, OrdinaryMultiphaseCoord n N nHat)
          (𝓘(ℝ, OrdinaryMultiphaseCoord n N nHat).prod
            𝓘(ℝ, OrdinaryMultiphaseCoord n N nHat [⋀^Fin 2]→L[ℝ] (Fin nHat → ℝ))) (⊤ : ℕ∞)
          (fun x ↦ Bundle.TotalSpace.mk'
            (OrdinaryMultiphaseCoord n N nHat [⋀^Fin 2]→L[ℝ] (Fin nHat → ℝ)) x (ωtilde x)) U ∧
        ∀ x ∈ U, ∀ v : Fin 2 → LinearMap.ker (mfderiv 𝓘(ℝ, OrdinaryMultiphaseCoord n N nHat)
            𝓘(ℝ, Fin n → ℝ) π x :
            TangentSpace 𝓘(ℝ, OrdinaryMultiphaseCoord n N nHat) x →ₗ[ℝ]
              TangentSpace 𝓘(ℝ, Fin n → ℝ) (π x)),
          (trivializationAt (Fin nHat → ℝ) (Bundle.Trivial (Fin n → ℝ) (Fin nHat → ℝ))
            (π x₀)).continuousLinearMapAt ℝ (π x)
            (ordPolysymplecticBundleForm n N nHat x v) = ωtilde x (fun i ↦ (v i : _)) := by
    intro x₀
    have hsnd : ContMDiff 𝓘(ℝ, OrdinaryMultiphaseCoord n N nHat)
        𝓘(ℝ, VerticalOrdinaryCoord N nHat) ((⊤ : ℕ∞) : WithTop ℕ∞)
        (Prod.snd : OrdinaryMultiphaseCoord n N nHat → VerticalOrdinaryCoord N nHat) :=
      (ContinuousLinearMap.snd ℝ (Fin n → ℝ) (VerticalOrdinaryCoord N nHat)).contMDiff
    let ωsm := TauCeti.SmoothForm.mpullback Prod.snd hsnd
      (TauCeti.SmoothForm.const (polysymplecticForm N nHat))
    refine ⟨ωsm.1, Set.univ, isOpen_univ, Set.mem_univ x₀, ?_, ωsm.contMDiff.contMDiffOn, ?_⟩
    · simp [Bundle.Trivial.eq_trivialization]
    · intro x _ v
      simp only [Bundle.Trivial.eq_trivialization,
        Bundle.Trivial.continuousLinearMapAt_trivialization, ContinuousLinearMap.id_apply]
      dsimp only [ωsm]
      rw [ordPolysymplecticBundleForm_apply, TauCeti.SmoothForm.mpullback_apply,
        TauCeti.SmoothForm.const_apply]
      refine congrArg (polysymplecticForm N nHat) (funext fun i ↦ ?_)
      exact (mfderiv_snd_ordinary_apply n N nHat x (v i : _)).symm
  refine
    { base_dim := by simp, coeff_finiteDimensional := inferInstance, coeff_dim := by simp,
      proj_smooth := hπ_smooth, proj_submersion := hπ_subm, proj_surjective := hπ_surj,
      local_trivial := hloc_triv, joint_smooth := hjoint, fiber_smooth := fun c ↦ (hfib c).1,
      fiber_closed := fun c ↦ (hfib c).2, nondegenerate := ?_, hasPolylagrangian := ?_ }
  · intro x v hv
    have hv1 : (NormedSpace.fromTangentSpace (𝕜 := ℝ) x v.1).1 = 0 := by
      have h := v.2
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, mfderiv_fst_ordinary_apply] at h
      exact h
    have hcur : (polysymplecticForm N nHat).curryLeft
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) x v.1).2 = 0 := by
      ext w a
      have hwker : (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm ((0 : Fin n → ℝ), w 0) ∈
          LinearMap.ker (mfderiv 𝓘(ℝ, OrdinaryMultiphaseCoord n N nHat) 𝓘(ℝ, Fin n → ℝ) π x :
            TangentSpace 𝓘(ℝ, OrdinaryMultiphaseCoord n N nHat) x →ₗ[ℝ]
              TangentSpace 𝓘(ℝ, Fin n → ℝ) (π x)) := by
        rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, mfderiv_fst_ordinary_apply]; rfl
      have h := congrFun (DFunLike.congr_fun hv
        ![⟨(NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm ((0 : Fin n → ℝ), w 0), hwker⟩]) a
      rw [AlternatingMap.curryLeft_apply_apply, ContinuousAlternatingMap.coe_toAlternatingMap,
        ordPolysymplecticBundleForm_apply] at h
      change _ = (0 : ℝ) at h
      have hw0 : w = ![w 0] := by funext j; fin_cases j; rfl
      rw [curryLeft_apply_apply, hw0]; change _ = (0 : ℝ); rw [← h]
      refine congrArg (fun f ↦ polysymplecticForm N nHat f a) (funext fun j ↦ ?_)
      fin_cases j <;> rfl
    have hv2 : (NormedSpace.fromTangentSpace (𝕜 := ℝ) x v.1).2 = 0 :=
      polysymplecticForm_nondegenerate hnHat _ hcur
    apply Subtype.ext; apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).injective
    rw [Submodule.coe_zero, _root_.map_zero]; exact Prod.ext hv1 hv2
  · refine ⟨fun _ ↦ ordPolylagrangianSubspace n N nHat,
      isContMDiffDistribution_polylagrangianSubspace n N nHat, fun x ↦ ?_⟩
    refine ⟨?_, finrank_ordPolylagrangianSubspace n N nHat, ?_, ?_⟩
    · intro v hv
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, mfderiv_fst_ordinary_apply]; exact hv.1
    · let e : VerticalOrdinaryCoord N nHat ≃ₗ[ℝ] LinearMap.ker
          (mfderiv 𝓘(ℝ, OrdinaryMultiphaseCoord n N nHat) 𝓘(ℝ, Fin n → ℝ) π x :
            TangentSpace 𝓘(ℝ, OrdinaryMultiphaseCoord n N nHat) x →ₗ[ℝ]
              TangentSpace 𝓘(ℝ, Fin n → ℝ) (π x)) :=
        { toFun := fun w ↦ ⟨(NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (0, w), by
            rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, mfderiv_fst_ordinary_apply]; rfl⟩
          invFun := fun v ↦ (NormedSpace.fromTangentSpace (𝕜 := ℝ) x v.1).2
          left_inv := fun _ ↦ rfl
          right_inv := fun v ↦ by
            have hv1 : (NormedSpace.fromTangentSpace (𝕜 := ℝ) x v.1).1 = 0 := by
              have h := v.2
              rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, mfderiv_fst_ordinary_apply] at h
              exact h
            apply Subtype.ext; apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).injective
            dsimp only; rw [ContinuousLinearEquiv.apply_symm_apply]; exact Prod.ext hv1.symm rfl
          map_add' := fun _ _ ↦ by
            apply Subtype.ext; dsimp only
            rw [Submodule.coe_add, ← ContinuousLinearEquiv.map_add]; congr 1; simp
          map_smul' := fun _ _ ↦ by
            apply Subtype.ext; dsimp only; simp only [RingHom.id_apply, Submodule.coe_smul]
            rw [← ContinuousLinearEquiv.map_smul]; congr 1; simp }
      rw [← e.finrank_eq, finrank_verticalOrdinaryCoord]; ring
    · intro u v hu hv
      rw [ordPolysymplecticBundleForm_apply]
      convert (polylagrangian_isotropic N nHat).2.2 _ hu.2 _ hv.2 using 2
      funext j; fin_cases j <;> rfl

/-! ### Contraction Formulas (Equations (25) and (26)) and Vertical Cartan Links -/

/-- Coordinate expansion of `i_X ω̂ = -X_i^a dq^i ⊗ ê_a + X^i dp_i^a ⊗ ê_a` (Equation (25)). -/
theorem interiorProduct_polysymplecticForm {n N nHat : ℕ}
    (X : OrdinaryMultiphaseCoord n N nHat → VerticalOrdinaryCoord N nHat)
    (z : OrdinaryMultiphaseCoord n N nHat) :
    (polysymplecticForm N nHat).curryLeft (X z) =
      (∑ i : Fin N, ∑ a : Fin nHat, (-(X z).2 (i, a)) •
        (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
          (Pi.single a (1 : ℝ))).compContinuousAlternatingMap (vdqForm i)) +
      (∑ i : Fin N, ∑ a : Fin nHat, (X z).1 i •
        (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
          (Pi.single a (1 : ℝ))).compContinuousAlternatingMap (vdpForm i a)) := by
  ext v a; rw [curryLeft_apply_apply, polysymplecticForm_apply]
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sum_apply,
    ContinuousAlternatingMap.smul_apply, ContinuousLinearMap.compContinuousAlternatingMap_coe,
    Function.comp_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
    vdqForm_apply, vdpForm_apply, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, Pi.single_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring

@[simp]
theorem interiorProduct_polysymplecticForm_apply {n N nHat : ℕ}
    (X : OrdinaryMultiphaseCoord n N nHat → VerticalOrdinaryCoord N nHat)
    (z : OrdinaryMultiphaseCoord n N nHat)
    (v : Fin 1 → VerticalOrdinaryCoord N nHat) (a : Fin nHat) :
    (polysymplecticForm N nHat).curryLeft (X z) v a =
      ∑ i : Fin N, ((X z).1 i * (v 0).2 (i, a) - (X z).2 (i, a) * (v 0).1 i) := by
  rw [curryLeft_apply_apply, polysymplecticForm_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change (X z).1 i * (v 0).2 (i, a) - (v 0).1 i * (X z).2 (i, a) =
    (X z).1 i * (v 0).2 (i, a) - (X z).2 (i, a) * (v 0).1 i; ring

/-- Coordinate expansion of `i_X θ̂ = X^i p_i^a ê_a` (Equation (26)). -/
theorem interiorProduct_polycanonicalForm {n N nHat : ℕ}
    (X : OrdinaryMultiphaseCoord n N nHat → VerticalOrdinaryCoord N nHat)
    (z : OrdinaryMultiphaseCoord n N nHat) :
    (polycanonicalForm z).curryLeft (X z) =
      ContinuousAlternatingMap.constOfIsEmpty ℝ (VerticalOrdinaryCoord N nHat) (Fin 0)
        (fun a : Fin nHat ↦ ∑ i : Fin N, ordP z (i, a) * (X z).1 i) := by
  ext v a; rw [curryLeft_apply_apply, polycanonicalForm_apply]
  simp only [ContinuousAlternatingMap.constOfIsEmpty_apply]; rfl

/-- Vertical Cartan's magic formula link: for a vertically closed 2-form `ω̂` on an open set `U`,
`X` is locally polyhamiltonian on `U` iff `L_X^V ω̂ = 0` on `U` (Equation (20)). -/
theorem isLocallyPolyhamiltonianOn_iff_verticalLieDeriv_eq_zero {n N nHat : ℕ}
    {ωhat : OrdinaryMultiphaseCoord n N nHat →
      VerticalOrdinaryCoord N nHat [⋀^Fin 2]→L[ℝ] (Fin nHat → ℝ)}
    {U : Set (OrdinaryMultiphaseCoord n N nHat)}
    {X : OrdinaryMultiphaseCoord n N nHat → VerticalOrdinaryCoord N nHat}
    (hU : IsOpen U) (hω : ContDiffOn ℝ 1 ωhat U) (hX : ContDiffOn ℝ 1 X U)
    (hclosed : ∀ z ∈ U, verticalExtDeriv ωhat z = 0) :
    IsLocallyPolyhamiltonianOn ωhat U X ↔ ∀ z ∈ U, verticalLieDeriv X ωhat z = 0 := by
  rw [isLocallyPolyhamiltonianOn_iff]
  have hdiff : ∀ z ∈ U,
      DifferentiableAt ℝ (fun w : VerticalOrdinaryCoord N nHat ↦ ωhat (z.1, w)) z.2 ∧
      DifferentiableAt ℝ (fun w : VerticalOrdinaryCoord N nHat ↦ X (z.1, w)) z.2 := fun z hz ↦
    ⟨((hω.contDiffAt (hU.mem_nhds hz)).comp z.2
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt one_ne_zero,
     ((hX.contDiffAt (hU.mem_nhds hz)).comp z.2
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt one_ne_zero⟩
  have hcl : ∀ z ∈ U, extDeriv (fun w : VerticalOrdinaryCoord N nHat ↦ ωhat (z.1, w)) z.2 = 0 :=
    fun z hz ↦ by simpa [verticalExtDeriv_def] using hclosed z hz
  constructor
  · intro hloc z hz
    have ⟨hωz, hXz⟩ := hdiff z hz
    rw [verticalLieDeriv_def, TauCeti.lieDerivForm_eq_curryLeft_extDeriv_add hωz hXz,
      hcl z hz, ContinuousAlternatingMap.curryLeft_zero, zero_apply, zero_add]
    simpa [verticalExtDeriv_def] using hloc z hz
  · intro hlie z hz
    have ⟨hωz, hXz⟩ := hdiff z hz
    have hcartan := TauCeti.lieDerivForm_eq_curryLeft_extDeriv_add hωz hXz
    have hliez : TauCeti.lieDerivForm (fun w : VerticalOrdinaryCoord N nHat ↦ X (z.1, w))
        (fun w : VerticalOrdinaryCoord N nHat ↦ ωhat (z.1, w)) z.2 = 0 := by
      simpa [verticalLieDeriv_def] using hlie z hz
    rw [hliez, hcl z hz, ContinuousAlternatingMap.curryLeft_zero, zero_apply, zero_add] at hcartan
    simpa [verticalExtDeriv_def] using hcartan.symm

/-- Every globally polyhamiltonian vector field on an open set `U` is locally polyhamiltonian on
`U` (`i_X ω̂ = d_V f → d_V(i_X ω̂) = 0`). -/
theorem IsGloballyPolyhamiltonianOn.isLocallyPolyhamiltonianOn {n N nHat : ℕ}
    {ωhat : OrdinaryMultiphaseCoord n N nHat →
      VerticalOrdinaryCoord N nHat [⋀^Fin 2]→L[ℝ] (Fin nHat → ℝ)}
    {U : Set (OrdinaryMultiphaseCoord n N nHat)}
    {X : OrdinaryMultiphaseCoord n N nHat → VerticalOrdinaryCoord N nHat}
    (hU : IsOpen U) (hglob : IsGloballyPolyhamiltonianOn ωhat U X) :
    IsLocallyPolyhamiltonianOn ωhat U X := by
  rw [isGloballyPolyhamiltonianOn_iff] at hglob; rw [isLocallyPolyhamiltonianOn_iff]
  rcases hglob with ⟨f, hf, hfeq⟩; intro z hz; rw [verticalExtDeriv_def]
  have hev : (fun w : VerticalOrdinaryCoord N nHat ↦ (ωhat (z.1, w)).curryLeft (X (z.1, w))) =ᶠ[
      nhds z.2] extDeriv (fun w : VerticalOrdinaryCoord N nHat ↦
        ContinuousAlternatingMap.constOfIsEmpty ℝ (VerticalOrdinaryCoord N nHat) (Fin 0)
          (f (z.1, w))) := by
    filter_upwards [(hU.preimage (continuous_const.prodMk continuous_id)).mem_nhds hz] with w hw
    simpa [verticalExtDeriv_def] using hfeq (z.1, w) hw
  rw [hev.extDeriv_eq]
  let constCLM := (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ (VerticalOrdinaryCoord N nHat)
    (Fin nHat → ℝ) (Fin 0)).toLinearIsometry.toContinuousLinearMap
  have hconst_at : ContDiffAt ℝ (⊤ : ℕ∞)
      (constCLM ∘ fun w : VerticalOrdinaryCoord N nHat ↦ f (z.1, w)) z.2 :=
    constCLM.contDiff.contDiffAt.comp z.2
      ((hf.contDiffAt (hU.mem_nhds hz)).comp z.2 (contDiffAt_const.prodMk contDiffAt_id))
  exact extDeriv_extDeriv_apply hconst_at (by simp)

/-- When `ω̂ = -d_V θ̂` on an open set `U`, an exact polyhamiltonian vector field (`L_X^V θ̂ = 0`)
satisfies `i_X ω̂ = d_V(i_X θ̂)` and is therefore globally polyhamiltonian on `U`. -/
theorem IsExactPolyhamiltonianOn.isGloballyPolyhamiltonianOn {n N nHat : ℕ}
    {θhat : OrdinaryMultiphaseCoord n N nHat →
      VerticalOrdinaryCoord N nHat [⋀^Fin 1]→L[ℝ] (Fin nHat → ℝ)}
    {ωhat : OrdinaryMultiphaseCoord n N nHat →
      VerticalOrdinaryCoord N nHat [⋀^Fin 2]→L[ℝ] (Fin nHat → ℝ)}
    {U : Set (OrdinaryMultiphaseCoord n N nHat)}
    {X : OrdinaryMultiphaseCoord n N nHat → VerticalOrdinaryCoord N nHat}
    (hU : IsOpen U) (hθ : ContDiffOn ℝ (⊤ : ℕ∞) θhat U) (hX : ContDiffOn ℝ (⊤ : ℕ∞) X U)
    (hωθ : ∀ z ∈ U, ωhat z = -verticalExtDeriv θhat z)
    (hexact : IsExactPolyhamiltonianOn θhat U X) :
    IsGloballyPolyhamiltonianOn ωhat U X := by
  rw [isGloballyPolyhamiltonianOn_iff]
  let f : OrdinaryMultiphaseCoord n N nHat → (Fin nHat → ℝ) :=
    fun y ↦ (θhat y).curryLeft (X y) ![]
  have hbilin : IsBoundedBilinearMap ℝ
      (fun p : (VerticalOrdinaryCoord N nHat [⋀^Fin 1]→L[ℝ] (Fin nHat → ℝ)) ×
        VerticalOrdinaryCoord N nHat ↦ p.1.curryLeft p.2) :=
    { add_left := fun α β v ↦ by simp [ContinuousAlternatingMap.curryLeft_add]
      smul_left := fun c α v ↦ by simp [ContinuousAlternatingMap.curryLeft_smul]
      add_right := fun α u v ↦ map_add (α.curryLeft) u v
      smul_right := fun c α u ↦ map_smul (α.curryLeft) c u
      bound := ⟨1, zero_lt_one, fun α v ↦ by
        rw [one_mul, ← ContinuousAlternatingMap.norm_curryLeft α]
        exact ContinuousLinearMap.le_opNorm (α.curryLeft) v⟩ }
  refine ⟨f, ?_, ?_⟩
  · intro z hz
    have hcur : ContDiffAt ℝ (⊤ : ℕ∞) (fun y ↦ (θhat y).curryLeft (X y)) z :=
      hbilin.contDiff.contDiffAt.comp z
        ((hθ.contDiffAt (hU.mem_nhds hz)).prodMk (hX.contDiffAt (hU.mem_nhds hz)))
    exact ((ContinuousAlternatingMap.apply ℝ (VerticalOrdinaryCoord N nHat) (Fin nHat → ℝ)
      (![] : Fin 0 → VerticalOrdinaryCoord N nHat)).contDiff.contDiffAt.comp z
      hcur).contDiffWithinAt
  · intro z hz
    have hθz : DifferentiableAt ℝ (fun w : VerticalOrdinaryCoord N nHat ↦ θhat (z.1, w)) z.2 :=
      ((hθ.contDiffAt (hU.mem_nhds hz)).comp z.2
        (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
    have hXz : DifferentiableAt ℝ (fun w : VerticalOrdinaryCoord N nHat ↦ X (z.1, w)) z.2 :=
      ((hX.contDiffAt (hU.mem_nhds hz)).comp z.2
        (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
    have hcartan := TauCeti.lieDerivForm_eq_curryLeft_extDeriv_add hθz hXz
    have hlie0 : verticalLieDeriv X θhat z = 0 :=
      (isExactPolyhamiltonianOn_iff θhat U X).mp hexact z hz
    rw [verticalLieDeriv_def] at hlie0; rw [hlie0] at hcartan
    have hconst_eq : (fun y ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ
        (VerticalOrdinaryCoord N nHat) (Fin 0) (f y)) =
        fun y ↦ (θhat y).curryLeft (X y) := by ext y v; simp [f, Subsingleton.elim v ![]]
    have hneg_cur : (-extDeriv (fun w ↦ θhat (z.1, w)) z.2).curryLeft (X z) =
        -((extDeriv (fun w ↦ θhat (z.1, w)) z.2).curryLeft (X z)) := by ext v; simp
    rw [hconst_eq, verticalExtDeriv_def, hωθ z hz, verticalExtDeriv_def, hneg_cur]
    exact neg_eq_iff_add_eq_zero.mpr hcartan.symm

end

end Papers.arxiv_1010_0337
