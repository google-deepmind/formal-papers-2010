module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Forger, Mário Otávio Salles,
   "Hamiltonian Vector Fields on Multiphase Spaces of Classical Field Theory", arXiv:1010.0337
   (v1), https://arxiv.org/abs/1010.0337v1. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TauCeti.Analysis.Calculus.DifferentialForm.LieDeriv
public import TauCeti.Analysis.Normed.Module.Alternating.Wedge.Specializations
public import TauCeti.Geometry.Manifold.DifferentialForm.Closed
public import TauCeti.Geometry.Manifold.DifferentialForm.Interior
public import TauCeti.Geometry.Manifold.DifferentialForm.LieDeriv
public import TauCeti.Geometry.Manifold.Distribution
public import TauCeti.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Calculus.DifferentialForm.Basic

/-!
# Definitions for Hamiltonian Vector Fields on Multiphase Spaces

This module defines multisymplectic and polysymplectic fiber bundles, locally/globally/exact
Hamiltonian vector fields, canonical Darboux coordinate spaces for extended and ordinary
multiphase spaces, and the canonical multicanonical, multisymplectic, polycanonical, and
polysymplectic differential forms.

## Main declarations

- `IsMultisymplecticBundleForm`: closed, non-degenerate, $(n-1)$-horizontal $(n+1)$-form on a
  submersion admitting an isotropic vertical multilagrangian distribution of rank $Nn + 1$.
- `IsLocallyMultihamiltonian`, `IsGloballyMultihamiltonian`, `IsExactMultihamiltonian`:
  manifold-level locally, globally, and exact Hamiltonian vector fields (Equations (6)–(8)).
- `IsLocallyMultihamiltonianOn`, `IsGloballyMultihamiltonianOn`, `IsExactMultihamiltonianOn`:
  locally, globally, and exact Hamiltonian vector fields on open coordinate domains.
- `ExtendedMultiphaseCoord`, `multicanonicalForm`, `multisymplecticForm`: canonical local
  coordinates $(x^\mu, q^i, p_i^\mu, p)$ and the canonical forms $\theta$ and $\omega$.
- `OrdinaryMultiphaseCoord`, `polycanonicalForm`, `polysymplecticForm`: canonical local
  coordinates $(x^\mu, q^i, p_i^a)$ and the canonical vertical forms $\hat{\theta}$ and
  $\hat{\omega}$.

## Source correspondence

- Section 2 (`main.tex`, lines 227–320): multisymplectic fiber
  bundle, Equations (3)–(10).
- Section 3 (`main.tex`, lines 372–453): polysymplectic fiber
  bundle, Equations (17)–(24).
-/

namespace Papers.arxiv_1010_0337

open TauCeti ContinuousAlternatingMap
open scoped Manifold

public section

/-! ### Global Multisymplectic Bundle Structure -/

/-- A smooth $(n+1)$-form `ω` on the total space `P` of a smooth submersion `π : P → M` over an
$n$-dimensional manifold `M` (`n = m + 1`) is a multisymplectic structure of rank `N` if it is
closed, non-degenerate, $(n-1)$-horizontal (vanishing when contracted with three vertical vectors),
and admits a smooth isotropic vertical multilagrangian distribution `L` of rank `N * n + 1` and
corank `N` in the vertical bundle. -/
structure IsMultisymplecticBundleForm
    {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [FiniteDimensional ℝ EP]
    {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
    {P : Type*} [TopologicalSpace P] [ChartedSpace HP P] [IsManifold IP (⊤ : ℕ∞) P]
    {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
    {HM : Type*} [TopologicalSpace HM] (IM : ModelWithCorners ℝ EM HM)
    {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM (⊤ : ℕ∞) M]
    (π : P → M) (m N : ℕ) (ω : SmoothForm IP P ℝ (m + 2)) : Prop where
  /-- Base manifold dimension equals `n = m + 1`. -/
  base_dim : Module.finrank ℝ EM = m + 1
  /-- The bundle projection is smooth. -/
  proj_smooth : ContMDiff IP IM (⊤ : ℕ∞) π
  /-- The bundle projection is a submersion at every point. -/
  proj_submersion : ∀ x : P, Function.Surjective (mfderiv IP IM π x)
  /-- `ω` is closed (`dω = 0`). -/
  closed : ω.IsClosed
  /-- `ω` is non-degenerate on tangent vectors. -/
  nondegenerate : ∀ (x : P) (v : TangentSpace IP x),
    (ω.1 x).toAlternatingMap.curryLeft v = 0 → v = 0
  /-- `ω` is `(n - 1)`-horizontal: contraction with any three vertical vectors vanishes. -/
  horizontal : ∀ (x : P) (v : Fin (m + 2) → TangentSpace IP x) (s : Finset (Fin (m + 2))),
    s.card = 3 → (∀ i ∈ s, mfderiv IP IM π x (v i) = 0) → ω.1 x v = 0
  /-- Existence of a smooth isotropic vertical multilagrangian distribution `L` of rank `N * n + 1`
  and corank `N` inside the vertical bundle `ker(dπ)`. -/
  hasMultilagrangian : ∃ L : ∀ x : P, Submodule ℝ (TangentSpace IP x),
    IsContMDiffDistribution IP (⊤ : ℕ∞) (N * (m + 1) + 1) L ∧
    ∀ x : P,
      L x ≤ LinearMap.ker (mfderiv IP IM π x : TangentSpace IP x →ₗ[ℝ] TangentSpace IM (π x)) ∧
      Module.finrank ℝ (L x) = N * (m + 1) + 1 ∧
      Module.finrank ℝ
        (LinearMap.ker (mfderiv IP IM π x : TangentSpace IP x →ₗ[ℝ] TangentSpace IM (π x))) =
        N * (m + 2) + 1 ∧
      ∀ u ∈ L x, ∀ v ∈ L x, ∀ w : Fin m → TangentSpace IP x,
        ω.1 x (Matrix.vecCons u (Matrix.vecCons v w)) = 0

/-- The total space of a nonempty multisymplectic fiber bundle of rank `N` over an `(m + 1)`-
dimensional base manifold has dimension `(N + 1) * (m + 2)`. -/
theorem IsMultisymplecticBundleForm.finrank_totalSpace
    {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [FiniteDimensional ℝ EP]
    {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
    {P : Type*} [TopologicalSpace P] [ChartedSpace HP P] [IsManifold IP (⊤ : ℕ∞) P] [Nonempty P]
    {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
    {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
    {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM (⊤ : ℕ∞) M]
    {π : P → M} {m N : ℕ} {ω : SmoothForm IP P ℝ (m + 2)}
    (h : IsMultisymplecticBundleForm IM π m N ω) :
    Module.finrank ℝ EP = (N + 1) * (m + 2) := by
  obtain ⟨x⟩ := ‹Nonempty P›
  obtain ⟨L, -, hL⟩ := h.hasMultilagrangian
  have hker := (hL x).2.2.1
  have hrng : LinearMap.range
      (mfderiv IP IM π x : TangentSpace IP x →ₗ[ℝ] TangentSpace IM (π x)) = ⊤ :=
    LinearMap.range_eq_top.mpr (h.proj_submersion x)
  have hrank := LinearMap.finrank_range_add_finrank_ker
    (mfderiv IP IM π x : TangentSpace IP x →ₗ[ℝ] TangentSpace IM (π x))
  rw [hrng, finrank_top, hker] at hrank
  have hEP : Module.finrank ℝ (TangentSpace IP x) = Module.finrank ℝ EP := rfl
  have hEM : Module.finrank ℝ (TangentSpace IM (π x)) = m + 1 := h.base_dim
  rw [hEP, hEM] at hrank
  linarith

/-! ### Manifold-Level Hamiltonian Vector Fields (Equations (6)–(8)) -/

/-- A vector field `X` on a smooth manifold `M` is locally Hamiltonian with respect to an
`(m + 2)`-form `ω` if `i_X ω` is closed (`d(i_X ω) = 0`, Equation (6)). -/
def IsLocallyMultihamiltonian
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
    {m : ℕ} (ω : SmoothForm I M ℝ (m + 2)) (X : (x : M) → TangentSpace I x) : Prop :=
  mextDeriv (RoughForm.interior X ω.1) = 0

theorem isLocallyMultihamiltonian_iff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
    {m : ℕ} (ω : SmoothForm I M ℝ (m + 2)) (X : (x : M) → TangentSpace I x) :
    IsLocallyMultihamiltonian ω X ↔ mextDeriv (RoughForm.interior X ω.1) = 0 :=
  Iff.rfl

/-- A vector field `X` on a smooth manifold `M` is globally Hamiltonian with respect to an
`(m + 2)`-form `ω` if `i_X ω = df` for some smooth `m`-form `f` on `M` (Equation (7)). -/
def IsGloballyMultihamiltonian
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
    {m : ℕ} (ω : SmoothForm I M ℝ (m + 2)) (X : (x : M) → TangentSpace I x) : Prop :=
  ∃ f : SmoothForm I M ℝ m, RoughForm.interior X ω.1 = mextDeriv f.1

theorem isGloballyMultihamiltonian_iff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
    {m : ℕ} (ω : SmoothForm I M ℝ (m + 2)) (X : (x : M) → TangentSpace I x) :
    IsGloballyMultihamiltonian ω X ↔
      ∃ f : SmoothForm I M ℝ m, RoughForm.interior X ω.1 = mextDeriv f.1 :=
  Iff.rfl

/-- When `ω = -dθ`, a vector field `X` on `M` is exact Hamiltonian if `L_X θ = 0`
(Equation (8)). -/
def IsExactMultihamiltonian
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
    {m : ℕ} (θ : SmoothForm I M ℝ (m + 1)) (X : (x : M) → TangentSpace I x) : Prop :=
  mlieDerivForm X θ.1 = 0

theorem isExactMultihamiltonian_iff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
    {m : ℕ} (θ : SmoothForm I M ℝ (m + 1)) (X : (x : M) → TangentSpace I x) :
    IsExactMultihamiltonian θ X ↔ mlieDerivForm X θ.1 = 0 :=
  Iff.rfl

/-- Manifold Cartan link: for a closed smooth `(m + 2)`-form `ω` and differentiable vector field
`X`, `X` is locally Hamiltonian iff `L_X ω = 0` (Equation (6)). -/
theorem isLocallyMultihamiltonian_iff_mlieDerivForm_eq_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
    {m : ℕ} {ω : SmoothForm I M ℝ (m + 2)} {X : (x : M) → TangentSpace I x}
    (hX : MDifferentiable I I.tangent (fun y ↦ (X y : TangentBundle I M)))
    (hclosed : ω.IsClosed) :
    IsLocallyMultihamiltonian ω X ↔ mlieDerivForm X ω.1 = 0 := by
  rw [isLocallyMultihamiltonian_iff,
    TauCeti.SmoothForm.mlieDerivForm_eq_mextDeriv_interior hX hclosed]

/-- Every globally Hamiltonian vector field on a smooth manifold is locally Hamiltonian. -/
theorem IsGloballyMultihamiltonian.isLocallyMultihamiltonian
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
    {m : ℕ} {ω : SmoothForm I M ℝ (m + 2)} {X : (x : M) → TangentSpace I x}
    (hglob : IsGloballyMultihamiltonian ω X) :
    IsLocallyMultihamiltonian ω X := by
  rcases hglob with ⟨f, hfeq⟩
  rw [isLocallyMultihamiltonian_iff, hfeq]
  have : IsManifold I 2 M := IsManifold.of_le (n := (⊤ : ℕ∞)) (by simp)
  have hcl := (TauCeti.SmoothForm.isClosed_def (TauCeti.mextDerivₗ I m f)).mp
    (TauCeti.SmoothForm.isClosed_mextDerivₗ f)
  rw [TauCeti.mextDerivₗ_apply] at hcl
  exact hcl

/-- On a smooth manifold with `ω = -dθ`, every smooth exact Hamiltonian vector field (`L_X θ = 0`)
satisfies `i_X ω = d(i_X θ)` and is therefore globally Hamiltonian. -/
theorem IsExactMultihamiltonian.isGloballyMultihamiltonian
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
    {m : ℕ} {θ : SmoothForm I M ℝ (m + 1)} {ω : SmoothForm I M ℝ (m + 2)}
    {X : (x : M) → TangentSpace I x}
    (hX : ContMDiff I I.tangent (⊤ : ℕ∞) (fun y ↦ (X y : TangentBundle I M)))
    (hωθ : ω.1 = -mextDeriv θ.1)
    (hexact : IsExactMultihamiltonian θ X) :
    IsGloballyMultihamiltonian ω X := by
  refine ⟨⟨RoughForm.interior X θ.1, (θ.isSmoothForm.interior hX).mem_smoothBundleForms⟩, ?_⟩
  have hcartan := TauCeti.SmoothForm.mlieDerivForm_eq_interior_mextDeriv_add
    (hV := hX.mdifferentiable (by simp)) (φ := θ)
  rw [(isExactMultihamiltonian_iff θ X).mp hexact] at hcartan
  have hneg : -(mextDeriv θ.1).interior X = mextDeriv (RoughForm.interior X θ.1) :=
    neg_eq_iff_add_eq_zero.mpr hcartan.symm
  rw [← hneg]
  ext x v
  simp [hωθ]

/-! ### Hamiltonian Vector Fields on Open Coordinate Domains -/

/-- Interior product (contraction) `i_X ω` of a vector field `X` with a `(k + 1)`-form `ω`. -/
noncomputable def interiorProduct
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : ℕ} (X : E → E) (ω : E → E [⋀^Fin (k + 1)]→L[ℝ] F) (z : E) :
    E [⋀^Fin k]→L[ℝ] F :=
  (ω z).curryLeft (X z)

theorem interiorProduct_def
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : ℕ} (X : E → E) (ω : E → E [⋀^Fin (k + 1)]→L[ℝ] F) (z : E) :
    interiorProduct X ω z = (ω z).curryLeft (X z) := by
  unfold interiorProduct; rfl

@[simp]
theorem interiorProduct_apply
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : ℕ} (X : E → E) (ω : E → E [⋀^Fin (k + 1)]→L[ℝ] F) (z : E) (v : Fin k → E) :
    interiorProduct X ω z v = ω z (Matrix.vecCons (X z) v) := by
  simp [interiorProduct, ContinuousAlternatingMap.curryLeft_apply_apply]

/-- A vector field `X` is locally Hamiltonian on `U` with respect to an `(n + 1)`-form `ω`
if `i_X ω` is closed on `U` (`d(i_X ω) = 0`). -/
def IsLocallyMultihamiltonianOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (ω : E → E [⋀^Fin (n + 1)]→L[ℝ] ℝ) (U : Set E) (X : E → E) : Prop :=
  ∀ z ∈ U, extDeriv (interiorProduct X ω) z = 0

theorem isLocallyMultihamiltonianOn_iff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (ω : E → E [⋀^Fin (n + 1)]→L[ℝ] ℝ) (U : Set E) (X : E → E) :
    IsLocallyMultihamiltonianOn ω U X ↔ ∀ z ∈ U, extDeriv (interiorProduct X ω) z = 0 :=
  Iff.rfl

/-- A vector field `X` is globally Hamiltonian on `U` with respect to an `(m + 2)`-form `ω`
if `i_X ω` is exact on `U`, i.e. `i_X ω = df` for some smooth `m`-form `f` on `U`. -/
def IsGloballyMultihamiltonianOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} (ω : E → E [⋀^Fin (m + 2)]→L[ℝ] ℝ) (U : Set E) (X : E → E) : Prop :=
  ∃ f : E → E [⋀^Fin m]→L[ℝ] ℝ,
    ContDiffOn ℝ (⊤ : ℕ∞) f U ∧ ∀ z ∈ U, interiorProduct X ω z = extDeriv f z

theorem isGloballyMultihamiltonianOn_iff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} (ω : E → E [⋀^Fin (m + 2)]→L[ℝ] ℝ) (U : Set E) (X : E → E) :
    IsGloballyMultihamiltonianOn ω U X ↔
      ∃ f : E → E [⋀^Fin m]→L[ℝ] ℝ, ContDiffOn ℝ (⊤ : ℕ∞) f U ∧
        ∀ z ∈ U, interiorProduct X ω z = extDeriv f z :=
  Iff.rfl

/-- When `ω = -dθ`, a vector field `X` is exact Hamiltonian on `U` if `L_X θ = 0` on `U`. -/
def IsExactMultihamiltonianOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (θ : E → E [⋀^Fin n]→L[ℝ] ℝ) (U : Set E) (X : E → E) : Prop :=
  ∀ z ∈ U, TauCeti.lieDerivForm X θ z = 0

theorem isExactMultihamiltonianOn_iff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (θ : E → E [⋀^Fin n]→L[ℝ] ℝ) (U : Set E) (X : E → E) :
    IsExactMultihamiltonianOn θ U X ↔ ∀ z ∈ U, TauCeti.lieDerivForm X θ z = 0 :=
  Iff.rfl

/-- Cartan's magic formula link: for a closed `(n + 1)`-form `ω` on an open set `U`,
`X` is locally Hamiltonian on `U` iff `L_X ω = 0` on `U`. -/
theorem isLocallyMultihamiltonianOn_iff_lieDerivForm_eq_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {ω : E → E [⋀^Fin (n + 1)]→L[ℝ] ℝ} {U : Set E} {X : E → E}
    (hU : IsOpen U) (hω : ContDiffOn ℝ 1 ω U) (hX : ContDiffOn ℝ 1 X U)
    (hclosed : ∀ z ∈ U, extDeriv ω z = 0) :
    IsLocallyMultihamiltonianOn ω U X ↔ ∀ z ∈ U, TauCeti.lieDerivForm X ω z = 0 := by
  constructor
  · intro hloc z hz
    have hωz : DifferentiableAt ℝ ω z :=
      (hω.differentiableOn one_ne_zero z hz).differentiableAt (hU.mem_nhds hz)
    have hXz : DifferentiableAt ℝ X z :=
      (hX.differentiableOn one_ne_zero z hz).differentiableAt (hU.mem_nhds hz)
    rw [TauCeti.lieDerivForm_eq_curryLeft_extDeriv_add hωz hXz, hclosed z hz,
      ContinuousAlternatingMap.curryLeft_zero, zero_apply, zero_add]
    exact hloc z hz
  · intro hlie z hz
    have hωz : DifferentiableAt ℝ ω z :=
      (hω.differentiableOn one_ne_zero z hz).differentiableAt (hU.mem_nhds hz)
    have hXz : DifferentiableAt ℝ X z :=
      (hX.differentiableOn one_ne_zero z hz).differentiableAt (hU.mem_nhds hz)
    have hcartan := TauCeti.lieDerivForm_eq_curryLeft_extDeriv_add hωz hXz
    rw [hlie z hz, hclosed z hz, ContinuousAlternatingMap.curryLeft_zero,
      zero_apply, zero_add] at hcartan
    exact hcartan.symm

/-- Every globally Hamiltonian vector field on an open set `U` is locally Hamiltonian on `U`. -/
theorem IsGloballyMultihamiltonianOn.isLocallyMultihamiltonianOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} {ω : E → E [⋀^Fin (m + 2)]→L[ℝ] ℝ} {U : Set E} {X : E → E}
    (hU : IsOpen U) (hglob : IsGloballyMultihamiltonianOn ω U X) :
    IsLocallyMultihamiltonianOn ω U X := by
  rcases hglob with ⟨f, hf, hfeq⟩
  intro z hz
  have hev : interiorProduct X ω =ᶠ[nhds z] extDeriv f :=
    Filter.eventuallyEq_of_mem (hU.mem_nhds hz) hfeq
  rw [hev.extDeriv_eq]
  exact extDeriv_extDeriv_apply (hf.contDiffAt (hU.mem_nhds hz)) (by simp)

/-- When `ω = -dθ` on an open set `U`, an exact Hamiltonian vector field (`L_X θ = 0`)
satisfies `i_X ω = d(i_X θ)` and is therefore globally Hamiltonian on `U`. -/
theorem IsExactMultihamiltonianOn.isGloballyMultihamiltonianOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} {θ : E → E [⋀^Fin (m + 1)]→L[ℝ] ℝ} {ω : E → E [⋀^Fin (m + 2)]→L[ℝ] ℝ}
    {U : Set E} {X : E → E}
    (hU : IsOpen U) (hθ : ContDiffOn ℝ (⊤ : ℕ∞) θ U) (hX : ContDiffOn ℝ (⊤ : ℕ∞) X U)
    (hωθ : ∀ z ∈ U, ω z = -extDeriv θ z)
    (hexact : IsExactMultihamiltonianOn θ U X) :
    IsGloballyMultihamiltonianOn ω U X := by
  refine ⟨interiorProduct X θ, ?_, ?_⟩
  · intro z hz
    have hθz : ContDiffAt ℝ (⊤ : ℕ∞) θ z := hθ.contDiffAt (hU.mem_nhds hz)
    have hXz : ContDiffAt ℝ (⊤ : ℕ∞) X z := hX.contDiffAt (hU.mem_nhds hz)
    have hpair : ContDiffAt ℝ (⊤ : ℕ∞) (fun y ↦ (θ y, X y)) z := hθz.prodMk hXz
    have hbilin : IsBoundedBilinearMap ℝ
        (fun p : (E [⋀^Fin (m + 1)]→L[ℝ] ℝ) × E ↦ p.1.curryLeft p.2) :=
      { add_left := fun f g v ↦ by simp [ContinuousAlternatingMap.curryLeft_add]
        smul_left := fun c f v ↦ by simp [ContinuousAlternatingMap.curryLeft_smul]
        add_right := fun f u v ↦ map_add (f.curryLeft) u v
        smul_right := fun c f u ↦ map_smul (f.curryLeft) c u
        bound := ⟨1, zero_lt_one, fun f v ↦ by
          rw [one_mul, ← ContinuousAlternatingMap.norm_curryLeft f]
          exact ContinuousLinearMap.le_opNorm (f.curryLeft) v⟩ }
    exact (hbilin.contDiff.contDiffAt.comp z hpair).contDiffWithinAt
  · intro z hz
    have hev : interiorProduct X ω =ᶠ[nhds z] fun y ↦ -((extDeriv θ y).curryLeft (X y)) := by
      filter_upwards [hU.mem_nhds hz] with y hy
      ext v
      simp [interiorProduct, hωθ y hy]
    have hθz : DifferentiableAt ℝ θ z :=
      (hθ.differentiableOn (by simp) z hz).differentiableAt (hU.mem_nhds hz)
    have hXz : DifferentiableAt ℝ X z :=
      (hX.differentiableOn (by simp) z hz).differentiableAt (hU.mem_nhds hz)
    have hcartan := TauCeti.lieDerivForm_eq_curryLeft_extDeriv_add hθz hXz
    rw [hexact z hz] at hcartan
    have hneg : -((extDeriv θ z).curryLeft (X z)) = extDeriv (interiorProduct X θ) z := by
      change -((extDeriv θ z).curryLeft (X z)) = extDeriv (fun y ↦ (θ y).curryLeft (X y)) z
      exact neg_eq_iff_add_eq_zero.mpr hcartan.symm
    simpa [hev.self_of_nhds] using hneg

/-! ### Canonical Darboux Coordinates for Extended Multiphase Space -/

/-- Canonical local coordinate space `(x^μ, q^i, p_i^μ, p)` of dimension `(N + 1)(n + 1)`
for a multisymplectic fiber bundle of rank `N` over an `n`-dimensional base. -/
abbrev ExtendedMultiphaseCoord (n N : ℕ) : Type :=
  (Fin n → ℝ) × (Fin N → ℝ) × (Fin N × Fin n → ℝ) × ℝ

/-- Base spacetime coordinates `x^μ`. -/
def extX {n N : ℕ} (z : ExtendedMultiphaseCoord n N) : Fin n → ℝ := z.1

/-- Fiber configuration coordinates `q^i`. -/
def extQ {n N : ℕ} (z : ExtendedMultiphaseCoord n N) : Fin N → ℝ := z.2.1

/-- Multimomentum coordinates `p_i^μ`. -/
def extP {n N : ℕ} (z : ExtendedMultiphaseCoord n N) : Fin N × Fin n → ℝ := z.2.2.1

/-- Scalar energy coordinate `p`. -/
def extE {n N : ℕ} (z : ExtendedMultiphaseCoord n N) : ℝ := z.2.2.2

@[simp] theorem extX_apply {n N : ℕ} (z : ExtendedMultiphaseCoord n N) :
    extX z = z.1 := by unfold extX; rfl
@[simp] theorem extQ_apply {n N : ℕ} (z : ExtendedMultiphaseCoord n N) :
    extQ z = z.2.1 := by unfold extQ; rfl
@[simp] theorem extP_apply {n N : ℕ} (z : ExtendedMultiphaseCoord n N) :
    extP z = z.2.2.1 := by unfold extP; rfl
@[simp] theorem extE_apply {n N : ℕ} (z : ExtendedMultiphaseCoord n N) :
    extE z = z.2.2.2 := by unfold extE; rfl

/-- Coordinate tangent vector `∂/∂x^μ`. -/
def basisX {n N : ℕ} (μ : Fin n) : ExtendedMultiphaseCoord n N :=
  (Pi.single μ 1, 0, 0, 0)

/-- Coordinate tangent vector `∂/∂q^i`. -/
def basisQ {n N : ℕ} (i : Fin N) : ExtendedMultiphaseCoord n N :=
  (0, Pi.single i 1, 0, 0)

/-- Coordinate tangent vector `∂/∂p_i^μ`. -/
def basisP {n N : ℕ} (i : Fin N) (μ : Fin n) : ExtendedMultiphaseCoord n N :=
  (0, 0, Pi.single (i, μ) 1, 0)

/-- Coordinate tangent vector `∂/∂p`. -/
def basisE (n N : ℕ) : ExtendedMultiphaseCoord n N :=
  (0, 0, 0, 1)

@[simp] theorem basisX_def {n N : ℕ} (μ : Fin n) :
    basisX (N := N) μ = (Pi.single μ 1, 0, 0, 0) := by unfold basisX; rfl
@[simp] theorem basisQ_def {n N : ℕ} (i : Fin N) :
    basisQ (n := n) i = (0, Pi.single i 1, 0, 0) := by unfold basisQ; rfl
@[simp] theorem basisP_def {n N : ℕ} (i : Fin N) (μ : Fin n) :
    basisP i μ = (0, 0, Pi.single (i, μ) 1, 0) := by unfold basisP; rfl
@[simp] theorem basisE_def (n N : ℕ) :
    basisE n N = (0, 0, 0, 1) := by unfold basisE; rfl

/-- Continuous linear projection onto the base coordinates `x`. -/
noncomputable def projXCLM (n N : ℕ) : ExtendedMultiphaseCoord n N →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.fst ℝ (Fin n → ℝ) ((Fin N → ℝ) × (Fin N × Fin n → ℝ) × ℝ)

theorem projXCLM_def (n N : ℕ) :
    projXCLM n N =
      ContinuousLinearMap.fst ℝ (Fin n → ℝ) ((Fin N → ℝ) × (Fin N × Fin n → ℝ) × ℝ) := by
  unfold projXCLM; rfl

@[simp] theorem projXCLM_apply (n N : ℕ) (z : ExtendedMultiphaseCoord n N) :
    projXCLM n N z = z.1 := by
  unfold projXCLM; rfl

/-- Coordinate 1-form `dx^μ`. -/
noncomputable def dxForm {n N : ℕ} (μ : Fin n) :
    ExtendedMultiphaseCoord n N [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ (ExtendedMultiphaseCoord n N) ℝ (0 : Fin 1)
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) μ).comp (projXCLM n N))

/-- Coordinate 1-form `dq^i`. -/
noncomputable def dqForm {n N : ℕ} (i : Fin N) :
    ExtendedMultiphaseCoord n N [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ (ExtendedMultiphaseCoord n N) ℝ (0 : Fin 1)
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) i).comp
      ((ContinuousLinearMap.fst ℝ (Fin N → ℝ) ((Fin N × Fin n → ℝ) × ℝ)).comp
        (ContinuousLinearMap.snd ℝ (Fin n → ℝ) ((Fin N → ℝ) × (Fin N × Fin n → ℝ) × ℝ))))

/-- Coordinate 1-form `dp_i^μ`. -/
noncomputable def dpForm {n N : ℕ} (i : Fin N) (μ : Fin n) :
    ExtendedMultiphaseCoord n N [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ (ExtendedMultiphaseCoord n N) ℝ (0 : Fin 1)
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N × Fin n ↦ ℝ) (i, μ)).comp
      ((ContinuousLinearMap.fst ℝ (Fin N × Fin n → ℝ) ℝ).comp
        ((ContinuousLinearMap.snd ℝ (Fin N → ℝ) ((Fin N × Fin n → ℝ) × ℝ)).comp
          (ContinuousLinearMap.snd ℝ (Fin n → ℝ) ((Fin N → ℝ) × (Fin N × Fin n → ℝ) × ℝ)))))

/-- Coordinate 1-form `dp`. -/
noncomputable def deForm (n N : ℕ) :
    ExtendedMultiphaseCoord n N [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ (ExtendedMultiphaseCoord n N) ℝ (0 : Fin 1)
    ((ContinuousLinearMap.snd ℝ (Fin N × Fin n → ℝ) ℝ).comp
      ((ContinuousLinearMap.snd ℝ (Fin N → ℝ) ((Fin N × Fin n → ℝ) × ℝ)).comp
        (ContinuousLinearMap.snd ℝ (Fin n → ℝ) ((Fin N → ℝ) × (Fin N × Fin n → ℝ) × ℝ))))

theorem dxForm_def {n N : ℕ} (μ : Fin n) :
    dxForm (N := N) μ =
      ContinuousAlternatingMap.ofSubsingleton ℝ (ExtendedMultiphaseCoord n N) ℝ (0 : Fin 1)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) μ).comp (projXCLM n N)) := by
  unfold dxForm; rfl

theorem dqForm_def {n N : ℕ} (i : Fin N) :
    dqForm (n := n) i =
      ContinuousAlternatingMap.ofSubsingleton ℝ (ExtendedMultiphaseCoord n N) ℝ (0 : Fin 1)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) i).comp
          ((ContinuousLinearMap.fst ℝ (Fin N → ℝ) ((Fin N × Fin n → ℝ) × ℝ)).comp
            (ContinuousLinearMap.snd ℝ (Fin n → ℝ)
              ((Fin N → ℝ) × (Fin N × Fin n → ℝ) × ℝ)))) := by
  unfold dqForm; rfl

theorem dpForm_def {n N : ℕ} (i : Fin N) (μ : Fin n) :
    dpForm i μ =
      ContinuousAlternatingMap.ofSubsingleton ℝ (ExtendedMultiphaseCoord n N) ℝ (0 : Fin 1)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N × Fin n ↦ ℝ) (i, μ)).comp
          ((ContinuousLinearMap.fst ℝ (Fin N × Fin n → ℝ) ℝ).comp
            ((ContinuousLinearMap.snd ℝ (Fin N → ℝ) ((Fin N × Fin n → ℝ) × ℝ)).comp
              (ContinuousLinearMap.snd ℝ (Fin n → ℝ)
                ((Fin N → ℝ) × (Fin N × Fin n → ℝ) × ℝ))))) := by
  unfold dpForm; rfl

theorem deForm_def (n N : ℕ) :
    deForm n N =
      ContinuousAlternatingMap.ofSubsingleton ℝ (ExtendedMultiphaseCoord n N) ℝ (0 : Fin 1)
        ((ContinuousLinearMap.snd ℝ (Fin N × Fin n → ℝ) ℝ).comp
          ((ContinuousLinearMap.snd ℝ (Fin N → ℝ) ((Fin N × Fin n → ℝ) × ℝ)).comp
            (ContinuousLinearMap.snd ℝ (Fin n → ℝ)
              ((Fin N → ℝ) × (Fin N × Fin n → ℝ) × ℝ)))) := by
  unfold deForm; rfl

@[simp] theorem dxForm_apply {n N : ℕ} (μ : Fin n) (v : Fin 1 → ExtendedMultiphaseCoord n N) :
    dxForm μ v = (v 0).1 μ := by unfold dxForm projXCLM; rfl
@[simp] theorem dqForm_apply {n N : ℕ} (i : Fin N) (v : Fin 1 → ExtendedMultiphaseCoord n N) :
    dqForm i v = (v 0).2.1 i := by unfold dqForm; rfl
@[simp] theorem dpForm_apply {n N : ℕ} (i : Fin N) (μ : Fin n)
    (v : Fin 1 → ExtendedMultiphaseCoord n N) :
    dpForm i μ v = (v 0).2.2.1 (i, μ) := by unfold dpForm; rfl
@[simp] theorem deForm_apply (n N : ℕ) (v : Fin 1 → ExtendedMultiphaseCoord n N) :
    deForm n N v = (v 0).2.2.2 := by unfold deForm; rfl

/-- Base volume `n`-form `d^n x = dx^0 ∧ ⋯ ∧ dx^{n-1}`. -/
noncomputable def dnxForm (n N : ℕ) :
    ExtendedMultiphaseCoord n N [⋀^Fin n]→L[ℝ] ℝ :=
  (Matrix.detRowAlternating : (Fin n → ℝ) [⋀^Fin n]→ₗ[ℝ]
    ℝ).toContinuousAlternatingMap.compContinuousLinearMap (projXCLM n N)

theorem dnxForm_def (n N : ℕ) :
    dnxForm n N =
      (Matrix.detRowAlternating : (Fin n → ℝ) [⋀^Fin n]→ₗ[ℝ]
        ℝ).toContinuousAlternatingMap.compContinuousLinearMap (projXCLM n N) := by
  unfold dnxForm; rfl

@[simp] theorem dnxForm_apply (n N : ℕ) (v : Fin n → ExtendedMultiphaseCoord n N) :
    dnxForm n N v = Matrix.det (fun i j ↦ (v i).1 j) := by
  unfold dnxForm projXCLM
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
    AlternatingMap.coe_toContinuousAlternatingMap]
  rfl

/-- Contracted `(n - 1)`-form `d^n x_μ = i_{∂/∂x^μ} d^n x` (`n = m + 1`). -/
noncomputable def dnxSubForm {m N : ℕ} (μ : Fin (m + 1)) :
    ExtendedMultiphaseCoord (m + 1) N [⋀^Fin m]→L[ℝ] ℝ :=
  (dnxForm (m + 1) N).curryLeft (basisX μ)

theorem dnxSubForm_def {m N : ℕ} (μ : Fin (m + 1)) :
    dnxSubForm (N := N) μ = (dnxForm (m + 1) N).curryLeft (basisX μ) := by
  unfold dnxSubForm; rfl

@[simp] theorem dnxSubForm_apply {m N : ℕ} (μ : Fin (m + 1))
    (v : Fin m → ExtendedMultiphaseCoord (m + 1) N) :
    dnxSubForm μ v = dnxForm (m + 1) N (Matrix.vecCons (basisX μ) v) := by
  unfold dnxSubForm
  simp [ContinuousAlternatingMap.curryLeft_apply_apply]

/-- Twice-contracted `(n - 2)`-form `d^n x_{μν} = i_{∂/∂x^ν} i_{∂/∂x^μ} d^n x` (`n = m + 2`). -/
noncomputable def dnxSubSubForm {m N : ℕ} (μ ν : Fin (m + 2)) :
    ExtendedMultiphaseCoord (m + 2) N [⋀^Fin m]→L[ℝ] ℝ :=
  (dnxSubForm μ).curryLeft (basisX ν)

theorem dnxSubSubForm_def {m N : ℕ} (μ ν : Fin (m + 2)) :
    dnxSubSubForm (N := N) μ ν = (dnxSubForm μ).curryLeft (basisX ν) := by
  unfold dnxSubSubForm; rfl

@[simp] theorem dnxSubSubForm_apply {m N : ℕ} (μ ν : Fin (m + 2))
    (v : Fin m → ExtendedMultiphaseCoord (m + 2) N) :
    dnxSubSubForm μ ν v = dnxSubForm μ (Matrix.vecCons (basisX ν) v) := by
  unfold dnxSubSubForm
  simp [ContinuousAlternatingMap.curryLeft_apply_apply]

/-- Reindex the `Fin` argument count of a continuous alternating form along `h : a = b`. -/
noncomputable def reindexFin
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {a b : ℕ} (h : a = b) (ω : E [⋀^Fin a]→L[ℝ] ℝ) : E [⋀^Fin b]→L[ℝ] ℝ :=
  (ω.toAlternatingMap.domDomCongr (finCongr h)).toContinuousAlternatingMap

@[simp] theorem reindexFin_apply
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {a b : ℕ} (h : a = b) (ω : E [⋀^Fin a]→L[ℝ] ℝ) (v : Fin b → E) :
    reindexFin h ω v = ω (v ∘ finCongr h) := by
  unfold reindexFin
  simp [AlternatingMap.domDomCongr_apply]

/-- Canonical multicanonical `(m + 1)`-form `θ = p_i^μ dq^i ∧ d^n x_μ + p d^n x`
(Equation (5)). -/
noncomputable def multicanonicalForm {m N : ℕ} (z : ExtendedMultiphaseCoord (m + 1) N) :
    ExtendedMultiphaseCoord (m + 1) N [⋀^Fin (m + 1)]→L[ℝ] ℝ :=
  (∑ i : Fin N, ∑ μ : Fin (m + 1),
    extP z (i, μ) •
      reindexFin (Nat.add_comm 1 m) (ContinuousAlternatingMap.wedge (dqForm i) (dnxSubForm μ))) +
    extE z • dnxForm (m + 1) N

theorem multicanonicalForm_def {m N : ℕ} (z : ExtendedMultiphaseCoord (m + 1) N) :
    multicanonicalForm z =
      (∑ i : Fin N, ∑ μ : Fin (m + 1),
        extP z (i, μ) •
          reindexFin (Nat.add_comm 1 m)
            (ContinuousAlternatingMap.wedge (dqForm i) (dnxSubForm μ))) +
        extE z • dnxForm (m + 1) N := by
  unfold multicanonicalForm; rfl

@[simp] theorem multicanonicalForm_apply {m N : ℕ} (z : ExtendedMultiphaseCoord (m + 1) N)
    (v : Fin (m + 1) → ExtendedMultiphaseCoord (m + 1) N) :
    multicanonicalForm z v =
      (∑ i : Fin N, ∑ μ : Fin (m + 1),
        extP z (i, μ) *
          ContinuousAlternatingMap.wedge (dqForm i) (dnxSubForm μ)
            (v ∘ finCongr (Nat.add_comm 1 m))) +
        extE z * dnxForm (m + 1) N v := by
  rw [multicanonicalForm_def]
  simp

/-- Canonical multisymplectic `(m + 2)`-form
`ω = dq^i ∧ dp_i^μ ∧ d^n x_μ - dp ∧ d^n x` (Equation (3)). -/
noncomputable def multisymplecticForm (m N : ℕ) :
    ExtendedMultiphaseCoord (m + 1) N [⋀^Fin (m + 2)]→L[ℝ] ℝ :=
  (∑ i : Fin N, ∑ μ : Fin (m + 1),
    reindexFin (show 1 + (1 + m) = m + 2 by omega)
      (ContinuousAlternatingMap.wedge (dqForm i)
        (ContinuousAlternatingMap.wedge (dpForm i μ) (dnxSubForm μ)))) -
    reindexFin (Nat.add_comm 1 (m + 1))
      (ContinuousAlternatingMap.wedge (deForm (m + 1) N) (dnxForm (m + 1) N))

theorem multisymplecticForm_def (m N : ℕ) :
    multisymplecticForm m N =
      (∑ i : Fin N, ∑ μ : Fin (m + 1),
        reindexFin (show 1 + (1 + m) = m + 2 by omega)
          (ContinuousAlternatingMap.wedge (dqForm i)
            (ContinuousAlternatingMap.wedge (dpForm i μ) (dnxSubForm μ)))) -
        reindexFin (Nat.add_comm 1 (m + 1))
          (ContinuousAlternatingMap.wedge (deForm (m + 1) N) (dnxForm (m + 1) N)) := by
  unfold multisymplecticForm; rfl

@[simp] theorem multisymplecticForm_apply (m N : ℕ)
    (v : Fin (m + 2) → ExtendedMultiphaseCoord (m + 1) N) :
    multisymplecticForm m N v =
      (∑ i : Fin N, ∑ μ : Fin (m + 1),
        ContinuousAlternatingMap.wedge (dqForm i)
          (ContinuousAlternatingMap.wedge (dpForm i μ) (dnxSubForm μ))
          (v ∘ finCongr (show 1 + (1 + m) = m + 2 by omega))) -
        ContinuousAlternatingMap.wedge (deForm (m + 1) N) (dnxForm (m + 1) N)
          (v ∘ finCongr (Nat.add_comm 1 (m + 1))) := by
  rw [multisymplecticForm_def]
  simp

/-! ### Canonical Darboux Coordinates for Ordinary Multiphase Space (Polysymplectic) -/

/-- Vertical fiber coordinates `(q^i, p_i^a)` of dimension `N * (nHat + 1)`. -/
abbrev VerticalOrdinaryCoord (N nHat : ℕ) : Type :=
  (Fin N → ℝ) × (Fin N × Fin nHat → ℝ)

/-- Canonical local coordinate space `(x^μ, q^i, p_i^a)` for a polysymplectic fiber bundle
of rank `N` over an `n`-dimensional base with `nHat`-dimensional coefficient bundle. -/
abbrev OrdinaryMultiphaseCoord (n N nHat : ℕ) : Type :=
  (Fin n → ℝ) × VerticalOrdinaryCoord N nHat

/-- Base spacetime coordinates `x^μ`. -/
def ordX {n N nHat : ℕ} (z : OrdinaryMultiphaseCoord n N nHat) : Fin n → ℝ := z.1

/-- Fiber configuration coordinates `q^i`. -/
def ordQ {n N nHat : ℕ} (z : OrdinaryMultiphaseCoord n N nHat) : Fin N → ℝ := z.2.1

/-- Multimomentum coordinates `p_i^a`. -/
def ordP {n N nHat : ℕ} (z : OrdinaryMultiphaseCoord n N nHat) : Fin N × Fin nHat → ℝ := z.2.2

@[simp] theorem ordX_apply {n N nHat : ℕ} (z : OrdinaryMultiphaseCoord n N nHat) :
    ordX z = z.1 := by unfold ordX; rfl
@[simp] theorem ordQ_apply {n N nHat : ℕ} (z : OrdinaryMultiphaseCoord n N nHat) :
    ordQ z = z.2.1 := by unfold ordQ; rfl
@[simp] theorem ordP_apply {n N nHat : ℕ} (z : OrdinaryMultiphaseCoord n N nHat) :
    ordP z = z.2.2 := by unfold ordP; rfl

/-- Vertical coordinate tangent vector `∂/∂q^i`. -/
def vBasisQ {N nHat : ℕ} (i : Fin N) : VerticalOrdinaryCoord N nHat :=
  (Pi.single i 1, 0)

/-- Vertical coordinate tangent vector `∂/∂p_i^a`. -/
def vBasisP {N nHat : ℕ} (i : Fin N) (a : Fin nHat) : VerticalOrdinaryCoord N nHat :=
  (0, Pi.single (i, a) 1)

@[simp] theorem vBasisQ_def {N nHat : ℕ} (i : Fin N) :
    vBasisQ (nHat := nHat) i = (Pi.single i 1, 0) := by unfold vBasisQ; rfl
@[simp] theorem vBasisP_def {N nHat : ℕ} (i : Fin N) (a : Fin nHat) :
    vBasisP i a = (0, Pi.single (i, a) 1) := by unfold vBasisP; rfl

/-- Vertical coordinate 1-form `dq^i`. -/
noncomputable def vdqForm {N nHat : ℕ} (i : Fin N) :
    VerticalOrdinaryCoord N nHat [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ (VerticalOrdinaryCoord N nHat) ℝ (0 : Fin 1)
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) i).comp
      (ContinuousLinearMap.fst ℝ (Fin N → ℝ) (Fin N × Fin nHat → ℝ)))

/-- Vertical coordinate 1-form `dp_i^a`. -/
noncomputable def vdpForm {N nHat : ℕ} (i : Fin N) (a : Fin nHat) :
    VerticalOrdinaryCoord N nHat [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ (VerticalOrdinaryCoord N nHat) ℝ (0 : Fin 1)
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N × Fin nHat ↦ ℝ) (i, a)).comp
      (ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin N × Fin nHat → ℝ)))

theorem vdqForm_def {N nHat : ℕ} (i : Fin N) :
    vdqForm (nHat := nHat) i =
      ContinuousAlternatingMap.ofSubsingleton ℝ (VerticalOrdinaryCoord N nHat) ℝ (0 : Fin 1)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) i).comp
          (ContinuousLinearMap.fst ℝ (Fin N → ℝ) (Fin N × Fin nHat → ℝ))) := by
  unfold vdqForm; rfl

theorem vdpForm_def {N nHat : ℕ} (i : Fin N) (a : Fin nHat) :
    vdpForm i a =
      ContinuousAlternatingMap.ofSubsingleton ℝ (VerticalOrdinaryCoord N nHat) ℝ (0 : Fin 1)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N × Fin nHat ↦ ℝ) (i, a)).comp
          (ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin N × Fin nHat → ℝ))) := by
  unfold vdpForm; rfl

@[simp] theorem vdqForm_apply {N nHat : ℕ} (i : Fin N)
    (v : Fin 1 → VerticalOrdinaryCoord N nHat) :
    vdqForm i v = (v 0).1 i := by unfold vdqForm; rfl
@[simp] theorem vdpForm_apply {N nHat : ℕ} (i : Fin N) (a : Fin nHat)
    (v : Fin 1 → VerticalOrdinaryCoord N nHat) :
    vdpForm i a v = (v 0).2 (i, a) := by unfold vdpForm; rfl

/-- Vertical exterior derivative `d_V` differentiating along the fiber `(q, p)` at fixed `x`. -/
noncomputable def verticalExtDeriv
    {n N nHat : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}
    (α : OrdinaryMultiphaseCoord n N nHat → VerticalOrdinaryCoord N nHat [⋀^Fin k]→L[ℝ] F)
    (z : OrdinaryMultiphaseCoord n N nHat) :
    VerticalOrdinaryCoord N nHat [⋀^Fin (k + 1)]→L[ℝ] F :=
  extDeriv (fun w : VerticalOrdinaryCoord N nHat ↦ α (z.1, w)) z.2

theorem verticalExtDeriv_def
    {n N nHat : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}
    (α : OrdinaryMultiphaseCoord n N nHat → VerticalOrdinaryCoord N nHat [⋀^Fin k]→L[ℝ] F)
    (z : OrdinaryMultiphaseCoord n N nHat) :
    verticalExtDeriv α z = extDeriv (fun w : VerticalOrdinaryCoord N nHat ↦ α (z.1, w)) z.2 := by
  unfold verticalExtDeriv; rfl

/-- Vertical Lie derivative `L_X^V` along a vertical vector field `X` at fixed `x`. -/
noncomputable def verticalLieDeriv
    {n N nHat : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}
    (X : OrdinaryMultiphaseCoord n N nHat → VerticalOrdinaryCoord N nHat)
    (α : OrdinaryMultiphaseCoord n N nHat → VerticalOrdinaryCoord N nHat [⋀^Fin k]→L[ℝ] F)
    (z : OrdinaryMultiphaseCoord n N nHat) :
    VerticalOrdinaryCoord N nHat [⋀^Fin k]→L[ℝ] F :=
  TauCeti.lieDerivForm (fun w : VerticalOrdinaryCoord N nHat ↦ X (z.1, w))
    (fun w : VerticalOrdinaryCoord N nHat ↦ α (z.1, w)) z.2

theorem verticalLieDeriv_def
    {n N nHat : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}
    (X : OrdinaryMultiphaseCoord n N nHat → VerticalOrdinaryCoord N nHat)
    (α : OrdinaryMultiphaseCoord n N nHat → VerticalOrdinaryCoord N nHat [⋀^Fin k]→L[ℝ] F)
    (z : OrdinaryMultiphaseCoord n N nHat) :
    verticalLieDeriv X α z =
      TauCeti.lieDerivForm (fun w : VerticalOrdinaryCoord N nHat ↦ X (z.1, w))
        (fun w : VerticalOrdinaryCoord N nHat ↦ α (z.1, w)) z.2 := by
  unfold verticalLieDeriv; rfl

/-- Canonical polycanonical vertical 1-form `θ̂ = p_i^a dq^i ⊗ ê_a` (Equation (19)). -/
noncomputable def polycanonicalForm {n N nHat : ℕ} (z : OrdinaryMultiphaseCoord n N nHat) :
    VerticalOrdinaryCoord N nHat [⋀^Fin 1]→L[ℝ] (Fin nHat → ℝ) :=
  ∑ i : Fin N, ∑ a : Fin nHat,
    ordP z (i, a) •
      (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
        (Pi.single a (1 : ℝ))).compContinuousAlternatingMap (vdqForm i)

theorem polycanonicalForm_def {n N nHat : ℕ} (z : OrdinaryMultiphaseCoord n N nHat) :
    polycanonicalForm z =
      ∑ i : Fin N, ∑ a : Fin nHat,
        ordP z (i, a) •
          (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
            (Pi.single a (1 : ℝ))).compContinuousAlternatingMap (vdqForm i) := by
  unfold polycanonicalForm; rfl

@[simp] theorem polycanonicalForm_apply {n N nHat : ℕ} (z : OrdinaryMultiphaseCoord n N nHat)
    (v : Fin 1 → VerticalOrdinaryCoord N nHat) (a : Fin nHat) :
    polycanonicalForm z v a = ∑ i : Fin N, ordP z (i, a) * (v 0).1 i := by
  rw [polycanonicalForm_def]
  simp [Finset.sum_apply, Pi.single_apply, mul_comm]

/-- Canonical polysymplectic vertical 2-form `ω̂ = dq^i ∧ dp_i^a ⊗ ê_a` (Equation (17)). -/
noncomputable def polysymplecticForm (N nHat : ℕ) :
    VerticalOrdinaryCoord N nHat [⋀^Fin 2]→L[ℝ] (Fin nHat → ℝ) :=
  ∑ i : Fin N, ∑ a : Fin nHat,
    (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
      (Pi.single a (1 : ℝ))).compContinuousAlternatingMap
      (ContinuousAlternatingMap.wedge (vdqForm i) (vdpForm i a))

theorem polysymplecticForm_def (N nHat : ℕ) :
    polysymplecticForm N nHat =
      ∑ i : Fin N, ∑ a : Fin nHat,
        (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
          (Pi.single a (1 : ℝ))).compContinuousAlternatingMap
          (ContinuousAlternatingMap.wedge (vdqForm i) (vdpForm i a)) := by
  unfold polysymplecticForm; rfl

@[simp] theorem polysymplecticForm_apply (N nHat : ℕ)
    (v : Fin 2 → VerticalOrdinaryCoord N nHat) (a : Fin nHat) :
    polysymplecticForm N nHat v a =
      ∑ i : Fin N, ((v 0).1 i * (v 1).2 (i, a) - (v 1).1 i * (v 0).2 (i, a)) := by
  rw [polysymplecticForm_def]
  have hv : v = ![v 0, v 1] := by
    funext j
    fin_cases j <;> rfl
  rw [hv]
  simp [Finset.sum_apply, Pi.single_apply, ContinuousAlternatingMap.wedge_apply_one_one]

/-- A vertical vector field `X` is locally Hamiltonian with respect to `ω̂` on `U`
if `d_V(i_X ω̂) = 0` on `U` (Equation (20)). -/
def IsLocallyPolyhamiltonianOn
    {n N nHat : ℕ}
    (ωhat : OrdinaryMultiphaseCoord n N nHat →
      VerticalOrdinaryCoord N nHat [⋀^Fin 2]→L[ℝ] (Fin nHat → ℝ))
    (U : Set (OrdinaryMultiphaseCoord n N nHat))
    (X : OrdinaryMultiphaseCoord n N nHat → VerticalOrdinaryCoord N nHat) : Prop :=
  ∀ z ∈ U, verticalExtDeriv (fun y ↦ (ωhat y).curryLeft (X y)) z = 0

theorem isLocallyPolyhamiltonianOn_iff
    {n N nHat : ℕ}
    (ωhat : OrdinaryMultiphaseCoord n N nHat →
      VerticalOrdinaryCoord N nHat [⋀^Fin 2]→L[ℝ] (Fin nHat → ℝ))
    (U : Set (OrdinaryMultiphaseCoord n N nHat))
    (X : OrdinaryMultiphaseCoord n N nHat → VerticalOrdinaryCoord N nHat) :
    IsLocallyPolyhamiltonianOn ωhat U X ↔
      ∀ z ∈ U, verticalExtDeriv (fun y ↦ (ωhat y).curryLeft (X y)) z = 0 :=
  Iff.rfl

/-- A vertical vector field `X` is globally Hamiltonian with respect to `ω̂` on `U`
if `i_X ω̂ = d_V f` on `U` for some smooth section `f` of `π^* T̂` (Equation (21)). -/
def IsGloballyPolyhamiltonianOn
    {n N nHat : ℕ}
    (ωhat : OrdinaryMultiphaseCoord n N nHat →
      VerticalOrdinaryCoord N nHat [⋀^Fin 2]→L[ℝ] (Fin nHat → ℝ))
    (U : Set (OrdinaryMultiphaseCoord n N nHat))
    (X : OrdinaryMultiphaseCoord n N nHat → VerticalOrdinaryCoord N nHat) : Prop :=
  ∃ f : OrdinaryMultiphaseCoord n N nHat → (Fin nHat → ℝ),
    ContDiffOn ℝ (⊤ : ℕ∞) f U ∧
    ∀ z ∈ U, (ωhat z).curryLeft (X z) =
      verticalExtDeriv (fun y ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ
        (VerticalOrdinaryCoord N nHat) (Fin 0) (f y)) z

theorem isGloballyPolyhamiltonianOn_iff
    {n N nHat : ℕ}
    (ωhat : OrdinaryMultiphaseCoord n N nHat →
      VerticalOrdinaryCoord N nHat [⋀^Fin 2]→L[ℝ] (Fin nHat → ℝ))
    (U : Set (OrdinaryMultiphaseCoord n N nHat))
    (X : OrdinaryMultiphaseCoord n N nHat → VerticalOrdinaryCoord N nHat) :
    IsGloballyPolyhamiltonianOn ωhat U X ↔
      ∃ f : OrdinaryMultiphaseCoord n N nHat → (Fin nHat → ℝ),
        ContDiffOn ℝ (⊤ : ℕ∞) f U ∧
        ∀ z ∈ U, (ωhat z).curryLeft (X z) =
          verticalExtDeriv (fun y ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ
            (VerticalOrdinaryCoord N nHat) (Fin 0) (f y)) z :=
  Iff.rfl

/-- When `ω̂ = -d_V θ̂`, a vertical vector field `X` is exact Hamiltonian on `U`
if `L_X^V θ̂ = 0` on `U` (Equation (22)). -/
def IsExactPolyhamiltonianOn
    {n N nHat : ℕ}
    (θhat : OrdinaryMultiphaseCoord n N nHat →
      VerticalOrdinaryCoord N nHat [⋀^Fin 1]→L[ℝ] (Fin nHat → ℝ))
    (U : Set (OrdinaryMultiphaseCoord n N nHat))
    (X : OrdinaryMultiphaseCoord n N nHat → VerticalOrdinaryCoord N nHat) : Prop :=
  ∀ z ∈ U, verticalLieDeriv X θhat z = 0

theorem isExactPolyhamiltonianOn_iff
    {n N nHat : ℕ}
    (θhat : OrdinaryMultiphaseCoord n N nHat →
      VerticalOrdinaryCoord N nHat [⋀^Fin 1]→L[ℝ] (Fin nHat → ℝ))
    (U : Set (OrdinaryMultiphaseCoord n N nHat))
    (X : OrdinaryMultiphaseCoord n N nHat → VerticalOrdinaryCoord N nHat) :
    IsExactPolyhamiltonianOn θhat U X ↔ ∀ z ∈ U, verticalLieDeriv X θhat z = 0 :=
  Iff.rfl

end

end Papers.arxiv_1010_0337
