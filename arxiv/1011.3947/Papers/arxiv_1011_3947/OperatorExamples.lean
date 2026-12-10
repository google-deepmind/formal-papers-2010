module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vladimir V. Kisil, "Covariant Transform", arXiv:1011.3947v2, https://arxiv.org/abs/1011.3947v2
(published in J. Phys.: Conf. Ser. 284 (2011), 012038, DOI: 10.1088/1742-6596/284/1/012038).
Original paper copyright (c) 2010 Vladimir V. Kisil, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties
(see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import PaperLib.Analysis.InnerProductSpace.NumericalRange
public import PaperLib.Analysis.Matrix.NumericalRange
public import PaperLib.Analysis.RadonTransform.PlanarProjection
public import PaperLib.Geometry.EuclideanConeSurface.Basic
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.Haar.MulEquivHaarChar
public import Mathlib.RepresentationTheory.Continuous.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Papers.arxiv_1011_3947.Core

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Group.Integral

/-!
# Operator, Geometric, and Function-Space Examples of the Covariant Transform

This module formalizes the geometric, Banach-space, and operator-algebraic examples from
Vladimir V. Kisil, *Covariant Transform* (`arXiv:1011.3947v2`). Examples 20, 29, and 30 (reduced
quotient transforms, Haar pairings, and quasi-invariant homogeneous pairings) live in
`Papers.«arxiv-1011.3947».HomogeneousPairings`.

## Main declarations

* **Example 6 (Eq. (3), `covariant-transfrom.tex:201-234`)**:
  `Papers.«arxiv-1011.3947».IsTopologicallyIrreducibleRep`,
  `Papers.«arxiv-1011.3947».IsUnitaryRep`,
  `Papers.«arxiv-1011.3947».waveletFiducial`,
  `Papers.«arxiv-1011.3947».waveletFiducialLeft`,
  `Papers.«arxiv-1011.3947».IsAdmissibleWavelet`,
  `Papers.«arxiv-1011.3947».IsAdmissibleWavelet.coherentOrbit`,
  `Papers.«arxiv-1011.3947».IsAdmissibleWavelet.isometric_scaling`,
  `Papers.«arxiv-1011.3947».IsAdmissibleWavelet.exists_isometric_scaling`,
  `Papers.«arxiv-1011.3947».IsAdmissibleWavelet.isometric_scaling_of_irreducible`,
  `Papers.«arxiv-1011.3947».waveletLinearIsometry`, and the concrete irreducible
  `S₃` standard-representation witness `Papers.«arxiv-1011.3947».s3Wavelet_isometric`.
* **Examples 9–10 (`covariant-transfrom.tex:327-344`)**:
  `Papers.«arxiv-1011.3947».IsIsometricRep` and
  `Papers.«arxiv-1011.3947».banachCovariantTransformBCF` mapping into bounded
  continuous functions `G →ᵇ U`, specialized to `StrongDual ℂ V` and `Fin n → ℂ`.
* **Example 13 (`SE(2)` and planar Radon transform)**:
  `TauCeti.EuclideanMotion2D`,
  `Papers.«arxiv-1011.3947».se2RealAct`,
  `Papers.«arxiv-1011.3947».se2FunRep`,
  `Papers.«arxiv-1011.3947».se2CompactContSubrep`,
  `Papers.«arxiv-1011.3947».radonLineFiducial`, and
  `Papers.«arxiv-1011.3947».covariantTransformRep_se2_eq_planarRadonTransform`
  bridging directly to `MeasureTheory.planarRadonTransform`.
* **Examples 14–16 (operator calculus, Eq. (10), Berezin transform, numerical range)**:
  `Papers.«arxiv-1011.3947».opCLMRep`,
  `Papers.«arxiv-1011.3947».berezinPairingRep`,
  `Papers.«arxiv-1011.3947».berezinHilbertRep`,
  `Papers.«arxiv-1011.3947».covariantTransformRep_berezin_mem_numericalRange`,
  `Papers.«arxiv-1011.3947».covariantTransformRep_berezin_mem_matrixNumericalRange`,
  and the nilpotent `2 × 2` witness `nilpotentShift_berezin_numericalRange_witness`.

## Source correspondence

* Section 2, Example 6 (Eq. (3), `covariant-transfrom.tex:201-234`):
  `IsTopologicallyIrreducibleRep`, `IsUnitaryRep`, `waveletFiducial`, `IsAdmissibleWavelet`,
  `IsAdmissibleWavelet.coherentOrbit`, `IsAdmissibleWavelet.isometric_scaling`,
  `IsAdmissibleWavelet.exists_isometric_scaling`,
  `IsAdmissibleWavelet.isometric_scaling_of_irreducible`, `waveletLinearIsometry`, `s3WaveletVec`.
* Section 2, Example 9 (`covariant-transfrom.tex:327-334`) and Example 10
  (`covariant-transfrom.tex:335-344`):
  `IsIsometricRep`, `banachCovariantTransformBCF`, `banachCoordFiducial`.
* Section 2, Example 13 (lines 388–400): `se2RealAct`, `se2FunRep`, `se2CompactContSubrep`,
  `se2CompactBoundedSubrep`, `radonLineFiducial`,
  `covariantTransformRep_se2_eq_planarRadonTransform`.
* Section 2, Example 14 (Eq. (10), `covariant-transfrom.tex:401-420`), Example 15
  (lines 421–431), and Example 16 (lines 432–442): `opCLMRep`, `berezinPairingRep`,
  `berezinHilbertRep`, `covariantTransformRep_berezin_mem_numericalRange`,
  `nilpotentShift_berezin_numericalRange_witness`.
-/

public section

namespace Papers.arxiv_1011_3947

open scoped ComplexConjugate InnerProductSpace

/-! ### Example 6: Unitary Wavelet Transform, Admissibility, and `S₃` Standard Representation -/

section WaveletExample

/-- A `ℂ`-linear representation `ρ` on a topological module `V` is topologically irreducible if
`V` is nontrivial and the only closed `ρ`-invariant `ℂ`-submodules of `V` are `⊥` and `⊤`. -/
@[expose] def IsTopologicallyIrreducibleRep {G V : Type*} [Group G] [TopologicalSpace V]
    [AddCommMonoid V] [Module ℂ V] (ρ : Representation ℂ G V) : Prop :=
  Nontrivial V ∧
    ∀ W : Submodule ℂ V, IsClosed (W : Set V) → (∀ g : G, ∀ v ∈ W, ρ g v ∈ W) → W = ⊥ ∨ W = ⊤

theorem isTopologicallyIrreducibleRep_def {G V : Type*} [Group G] [TopologicalSpace V]
    [AddCommMonoid V] [Module ℂ V] (ρ : Representation ℂ G V) :
    IsTopologicallyIrreducibleRep ρ =
      (Nontrivial V ∧
        ∀ W : Submodule ℂ V, IsClosed (W : Set V) →
          (∀ g : G, ∀ v ∈ W, ρ g v ∈ W) → W = ⊥ ∨ W = ⊤) := by rfl

@[simp, grind =]
theorem isTopologicallyIrreducibleRep_iff {G V : Type*} [Group G] [TopologicalSpace V]
    [AddCommMonoid V] [Module ℂ V] {ρ : Representation ℂ G V} :
    IsTopologicallyIrreducibleRep ρ ↔
      Nontrivial V ∧
        ∀ W : Submodule ℂ V, IsClosed (W : Set V) →
          (∀ g : G, ∀ v ∈ W, ρ g v ∈ W) → W = ⊥ ∨ W = ⊤ := Iff.rfl

variable {G V : Type*} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- A representation `ρ : Representation ℂ G V` is unitary if `ρ g` preserves `⟪·, ·⟫_ℂ`. -/
@[expose] def IsUnitaryRep (ρ : Representation ℂ G V) : Prop :=
  ∀ (g : G) (x y : V), ⟪ρ g x, ρ g y⟫_ℂ = ⟪x, y⟫_ℂ

theorem isUnitaryRep_def (ρ : Representation ℂ G V) :
    IsUnitaryRep ρ = ∀ (g : G) (x y : V), ⟪ρ g x, ρ g y⟫_ℂ = ⟪x, y⟫_ℂ := by rfl

@[simp, grind =]
theorem isUnitaryRep_iff {ρ : Representation ℂ G V} :
    IsUnitaryRep ρ ↔ ∀ (g : G) (x y : V), ⟪ρ g x, ρ g y⟫_ℂ = ⟪x, y⟫_ℂ := Iff.rfl

theorem IsUnitaryRep.norm_map {ρ : Representation ℂ G V} (hρ : IsUnitaryRep ρ) (g : G) (v : V) :
    ‖ρ g v‖ = ‖v‖ := by
  have hsq : ‖ρ g v‖ ^ 2 = ‖v‖ ^ 2 := by
    have h : RCLike.re ⟪ρ g v, ρ g v⟫_ℂ = RCLike.re ⟪v, v⟫_ℂ := congrArg Complex.re (hρ g v v)
    rwa [inner_self_eq_norm_sq, inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg (ρ g v), norm_nonneg v]

theorem IsUnitaryRep.inner_inv_left {ρ : Representation ℂ G V} (hρ : IsUnitaryRep ρ) (g : G)
    (x y : V) : ⟪ρ g⁻¹ x, y⟫_ℂ = ⟪x, ρ g y⟫_ℂ := by
  have h := hρ g (ρ g⁻¹ x) y
  rwa [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self, eq_comm] at h

theorem IsUnitaryRep.inner_inv_right {ρ : Representation ℂ G V} (hρ : IsUnitaryRep ρ) (g : G)
    (x y : V) : ⟪x, ρ g⁻¹ y⟫_ℂ = ⟪ρ g x, y⟫_ℂ := by
  have h := hρ g x (ρ g⁻¹ y)
  rwa [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self, eq_comm] at h

/-- Mother-wavelet fiducial functional `v ↦ ⟪v, v₀⟫_ℂ` (`ℂ`-antilinear in `v`). -/
@[expose] def waveletFiducial (v₀ v : V) : ℂ := ⟪v, v₀⟫_ℂ

theorem waveletFiducial_def (v₀ : V) : waveletFiducial v₀ = fun v ↦ ⟪v, v₀⟫_ℂ := by rfl

@[simp, grind =]
theorem waveletFiducial_apply (v₀ v : V) : waveletFiducial v₀ v = ⟪v, v₀⟫_ℂ := by rfl

/-- `ℂ`-linear mother-wavelet fiducial functional `v ↦ ⟪v₀, v⟫_ℂ` in `StrongDual ℂ V`. -/
@[expose] noncomputable def waveletFiducialLeft (v₀ : V) : StrongDual ℂ V :=
  InnerProductSpace.toDualMap ℂ V v₀

@[simp, grind =]
theorem waveletFiducialLeft_apply (v₀ v : V) : waveletFiducialLeft v₀ v = ⟪v₀, v⟫_ℂ := by rfl

/-- Wavelet transform formula `[𝒲 v](g) = ⟪v, ρ g v₀⟫_ℂ` for a unitary representation. -/
theorem covariantTransformRep_waveletFiducial {ρ : Representation ℂ G V} (hρ : IsUnitaryRep ρ)
    (v₀ v : V) (g : G) :
    covariantTransformRep ρ (waveletFiducial v₀) v g = ⟪v, ρ g v₀⟫_ℂ := by
  rw [covariantTransformRep_apply, waveletFiducial_apply, hρ.inner_inv_left]

/-- `ℂ`-linear wavelet transform formula `[𝒲_L v](g) = ⟪ρ g v₀, v⟫_ℂ`. -/
theorem covariantTransformRep_waveletFiducialLeft {ρ : Representation ℂ G V} (hρ : IsUnitaryRep ρ)
    (v₀ v : V) (g : G) :
    covariantTransformRep ρ (waveletFiducialLeft v₀) v g = ⟪ρ g v₀, v⟫_ℂ := by
  rw [covariantTransformRep_apply, waveletFiducialLeft_apply]
  have h := hρ g v₀ (ρ g⁻¹ v)
  rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self] at h
  exact h.symm

theorem covariantTransformRep_waveletFiducial_intertwines (ρ : Representation ℂ G V) (v₀ : V)
    (g : G) (v : V) :
    covariantTransformRep ρ (waveletFiducial v₀) (ρ g v) =
      leftRegularAction g (covariantTransformRep ρ (waveletFiducial v₀) v) :=
  covariantTransformRep_intertwines ρ (waveletFiducial v₀) g v

theorem covariantTransformLinear_waveletFiducialLeft_intertwines (ρ : Representation ℂ G V)
    (v₀ : V) (g : G) (v : V) :
    covariantTransformLinear ρ (waveletFiducialLeft v₀).toLinearMap (ρ g v) =
      leftRegularRep ℂ G ℂ g
        (covariantTransformLinear ρ (waveletFiducialLeft v₀).toLinearMap v) :=
  covariantTransformLinear_intertwines ρ (waveletFiducialLeft v₀).toLinearMap g v

/-- Topological Schur lemma for self-adjoint operators: any bounded self-adjoint operator on a
complete complex Hilbert space commuting with a topologically irreducible unitary representation is
a real scalar multiple of the identity. -/
theorem IsTopologicallyIrreducibleRep.eq_smul_one_of_isSelfAdjoint_comm [CompleteSpace V]
    {ρ : Representation ℂ G V} (hρ : IsUnitaryRep ρ) (hirr : IsTopologicallyIrreducibleRep ρ)
    {P : V →L[ℂ] V} (hP : IsSelfAdjoint P)
    (hcomm : ∀ (g : G) (v : V), P (ρ g v) = ρ g (P v)) :
    ∃ c : ℝ, P = c • (1 : V →L[ℂ] V) := by
  let U : G → (V →L[ℂ] V) := fun g ↦
    (ρ g).mkContinuous 1 fun v ↦ by rw [one_mul, hρ.norm_map]
  have hU_comm : ∀ g : G, Commute P (U g) := fun g ↦ by
    ext v; exact hcomm g v
  have hsub : (spectrum ℝ P).Subsingleton := by
    intro r₁ hr₁ r₂ hr₂
    by_contra hne
    let d : ℝ := |r₁ - r₂| / 2
    have hd : 0 < d := half_pos (abs_pos.mpr (sub_ne_zero.mpr hne))
    let φ₁ : C(spectrum ℝ P, ℝ) :=
      ⟨fun x ↦ max 0 (d - |(x : ℝ) - r₁|),
        continuous_const.max
          (continuous_const.sub (continuous_subtype_val.sub continuous_const).abs)⟩
    let φ₂ : C(spectrum ℝ P, ℝ) :=
      ⟨fun x ↦ max 0 (d - |(x : ℝ) - r₂|),
        continuous_const.max
          (continuous_const.sub (continuous_subtype_val.sub continuous_const).abs)⟩
    have hφ₁_ne : φ₁ ≠ 0 := by
      intro h0
      have hval : φ₁ ⟨r₁, hr₁⟩ = 0 := DFunLike.congr_fun h0 ⟨r₁, hr₁⟩
      change max 0 (d - |r₁ - r₁|) = 0 at hval
      rw [sub_self, abs_zero, sub_zero, max_eq_right hd.le] at hval
      exact hd.ne' hval
    have hφ₂_ne : φ₂ ≠ 0 := by
      intro h0
      have hval : φ₂ ⟨r₂, hr₂⟩ = 0 := DFunLike.congr_fun h0 ⟨r₂, hr₂⟩
      change max 0 (d - |r₂ - r₂|) = 0 at hval
      rw [sub_self, abs_zero, sub_zero, max_eq_right hd.le] at hval
      exact hd.ne' hval
    have hmul_zero : φ₁ * φ₂ = 0 := by
      ext x
      change max 0 (d - |(x : ℝ) - r₁|) * max 0 (d - |(x : ℝ) - r₂|) = 0
      have htri : 2 * d ≤ |(x : ℝ) - r₁| + |(x : ℝ) - r₂| := by
        have h1 : |r₁ - r₂| = |(r₁ - (x : ℝ)) + ((x : ℝ) - r₂)| := by ring_nf
        have h2 := abs_add_le (r₁ - (x : ℝ)) ((x : ℝ) - r₂)
        rw [abs_sub_comm r₁ (x : ℝ)] at h2
        dsimp only [d]; linarith
      rcases le_total d |(x : ℝ) - r₁| with hle | hle
      · rw [max_eq_left (by linarith), zero_mul]
      · rw [max_eq_left (by linarith : d - |(x : ℝ) - r₂| ≤ 0), mul_zero]
    let T₁ : V →L[ℂ] V := cfcHom hP φ₁
    let T₂ : V →L[ℂ] V := cfcHom hP φ₂
    have hT₁_ne : T₁ ≠ 0 := fun h0 ↦ hφ₁_ne (cfcHom_injective hP (by simpa [T₁] using h0))
    have hT₂_ne : T₂ ≠ 0 := fun h0 ↦ hφ₂_ne (cfcHom_injective hP (by simpa [T₂] using h0))
    have hT_mul : T₁ * T₂ = 0 := by
      dsimp only [T₁, T₂]
      rw [← map_mul, hmul_zero, map_zero]
    have hT₁_comm : ∀ (g : G) (v : V), T₁ (ρ g v) = ρ g (T₁ v) := fun g v ↦ by
      have hc : Commute T₁ (U g) := hP.commute_cfcHom hP (hU_comm g) φ₁
      exact DFunLike.congr_fun hc.eq v
    let K : Submodule ℂ V := LinearMap.ker T₁.toLinearMap
    have hK_closed : IsClosed (K : Set V) := by
      change IsClosed { v : V | T₁ v = 0 }
      exact isClosed_eq T₁.continuous continuous_zero
    have hK_inv : ∀ g : G, ∀ v ∈ K, ρ g v ∈ K := fun g v hv ↦ by
      change T₁ (ρ g v) = 0
      rw [hT₁_comm g v, show T₁ v = 0 from hv, map_zero]
    rcases hirr.2 K hK_closed hK_inv with hbot | htop
    · have hT₂_zero : T₂ = 0 := by
        ext v
        have hmem : T₂ v ∈ K := by
          change T₁ (T₂ v) = 0
          exact DFunLike.congr_fun hT_mul v
        rw [hbot] at hmem
        exact hmem
      exact hT₂_ne hT₂_zero
    · have hT₁_zero : T₁ = 0 := by
        ext v
        have hmem : v ∈ K := by rw [htop]; trivial
        exact hmem
      exact hT₁_ne hT₁_zero
  rcases hsub.eq_empty_or_singleton with hemp | ⟨c, hc⟩
  · refine ⟨0, ?_⟩
    have h0 : P = algebraMap ℝ (V →L[ℂ] V) 0 :=
      CFC.eq_algebraMap_of_spectrum_subset_singleton P (0 : ℝ) (by simp [hemp]) hP
    simpa [Algebra.algebraMap_eq_smul_one] using h0
  · refine ⟨c, ?_⟩
    have hc' : P = algebraMap ℝ (V →L[ℂ] V) c :=
      CFC.eq_algebraMap_of_spectrum_subset_singleton P c hc.subset hP
    simpa [Algebra.algebraMap_eq_smul_one] using hc'

section Admissibility

variable [MeasurableSpace G]

/-- Wavelet `L²(G, μ)` energy `∫ ‖⟪v, ρ g v₀⟫‖² ∂μ` of `v` with mother wavelet `v₀`. -/
noncomputable def waveletEnergy (μ : MeasureTheory.Measure G) (ρ : Representation ℂ G V)
    (v₀ v : V) : ℝ :=
  ∫ g : G, ‖covariantTransformRep ρ (waveletFiducial v₀) v g‖ ^ 2 ∂μ

theorem waveletEnergy_def (μ : MeasureTheory.Measure G) (ρ : Representation ℂ G V) (v₀ v : V) :
    waveletEnergy μ ρ v₀ v =
      ∫ g : G, ‖covariantTransformRep ρ (waveletFiducial v₀) v g‖ ^ 2 ∂μ := by rfl

/-- Admissibility of a mother wavelet `v₀`: nonzero, `𝒲 v₀ ∈ L²(G, μ)`, and positive energy. -/
@[expose] def IsAdmissibleWavelet (μ : MeasureTheory.Measure G) (ρ : Representation ℂ G V)
    (v₀ : V) : Prop :=
  v₀ ≠ 0 ∧
    MeasureTheory.MemLp (covariantTransformRep ρ (waveletFiducial v₀) v₀) 2 μ ∧
    0 < waveletEnergy μ ρ v₀ v₀

theorem isAdmissibleWavelet_def (μ : MeasureTheory.Measure G) (ρ : Representation ℂ G V)
    (v₀ : V) :
    IsAdmissibleWavelet μ ρ v₀ =
      (v₀ ≠ 0 ∧ MeasureTheory.MemLp (covariantTransformRep ρ (waveletFiducial v₀) v₀) 2 μ ∧
        0 < waveletEnergy μ ρ v₀ v₀) := by rfl

@[simp, grind =]
theorem isAdmissibleWavelet_iff {μ : MeasureTheory.Measure G} {ρ : Representation ℂ G V} {v₀ : V} :
    IsAdmissibleWavelet μ ρ v₀ ↔
      v₀ ≠ 0 ∧ MeasureTheory.MemLp (covariantTransformRep ρ (waveletFiducial v₀) v₀) 2 μ ∧
        0 < waveletEnergy μ ρ v₀ v₀ := Iff.rfl

/-- Admissibility normalization constant `‖𝒲 v₀‖_{L²}^2 / ‖v₀‖^2`. -/
noncomputable def admissibilityConstant (μ : MeasureTheory.Measure G) (ρ : Representation ℂ G V)
    (v₀ : V) : ℝ :=
  waveletEnergy μ ρ v₀ v₀ / ‖v₀‖ ^ 2

theorem IsAdmissibleWavelet.memLp_orbit [MeasurableMul G] {μ : MeasureTheory.Measure G}
    [μ.IsMulLeftInvariant] {ρ : Representation ℂ G V} {v₀ : V}
    (hadm : IsAdmissibleWavelet μ ρ v₀) (h : G) :
    MeasureTheory.MemLp (covariantTransformRep ρ (waveletFiducial v₀) (ρ h v₀)) 2 μ := by
  have heq : covariantTransformRep ρ (waveletFiducial v₀) (ρ h v₀) =
      fun g ↦ covariantTransformRep ρ (waveletFiducial v₀) v₀ (h⁻¹ * g) := by
    ext g
    rw [covariantTransformRep_waveletFiducial_intertwines, leftRegularAction_apply]
  rw [heq]
  exact hadm.2.1.comp_measurePreserving (MeasureTheory.measurePreserving_mul_left μ h⁻¹)

theorem waveletEnergy_orbit [MeasurableMul G] {μ : MeasureTheory.Measure G}
    [μ.IsMulLeftInvariant] {ρ : Representation ℂ G V} (v₀ : V) (h : G) :
    waveletEnergy μ ρ v₀ (ρ h v₀) = waveletEnergy μ ρ v₀ v₀ := by
  simp only [waveletEnergy, covariantTransformRep_waveletFiducial_intertwines,
    leftRegularAction_apply]
  exact MeasureTheory.integral_mul_left_eq_self
    (fun g ↦ ‖covariantTransformRep ρ (waveletFiducial v₀) v₀ g‖ ^ 2) h⁻¹

/-- Orbit invariance of admissibility via the Haar modulus `mulEquivHaarChar` under conjugation. -/
theorem IsAdmissibleWavelet.coherentOrbit [TopologicalSpace G] [BorelSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] {μ : MeasureTheory.Measure G} [μ.IsHaarMeasure] [μ.Regular]
    {ρ : Representation ℂ G V} (hρ : IsUnitaryRep ρ) {v₀ : V}
    (hadm : IsAdmissibleWavelet μ ρ v₀) (h : G) :
    IsAdmissibleWavelet μ ρ (ρ h v₀) := by
  let φ : G ≃ₜ* G :=
    { toMulEquiv := MulAut.conj h⁻¹
      continuous_toFun := (continuous_const.mul continuous_id).mul continuous_const
      continuous_invFun := (continuous_const.mul continuous_id).mul continuous_const }
  have hφ_eq : covariantTransformRep ρ (waveletFiducial (ρ h v₀)) (ρ h v₀) =
      fun g ↦ covariantTransformRep ρ (waveletFiducial v₀) v₀ (φ g) := by
    ext g
    rw [covariantTransformRep_waveletFiducial hρ, covariantTransformRep_waveletFiducial hρ]
    have hφg : φ g = h⁻¹ * g * h := by simp [φ, mul_assoc]
    rw [hφg, map_mul, mul_apply_eq_comp, map_mul, mul_apply_eq_comp]
    have h1 := hρ.inner_inv_left h⁻¹ v₀ (ρ g (ρ h v₀))
    simpa [inv_inv] using h1
  have hhaar := MeasureTheory.mulEquivHaarChar_smul_map μ φ
  have hc_pos : (0 : NNReal) < MeasureTheory.mulEquivHaarChar φ :=
    MeasureTheory.mulEquivHaarChar_pos φ
  have hc_ne : ((MeasureTheory.mulEquivHaarChar φ : NNReal) : ENNReal) ≠ 0 :=
    ENNReal.coe_ne_zero.mpr hc_pos.ne'
  have hmem_map : MeasureTheory.MemLp (covariantTransformRep ρ (waveletFiducial v₀) v₀) 2
      (MeasureTheory.Measure.map φ μ) := by
    have hm := hadm.2.1; rw [← hhaar] at hm
    have hinv_smul : (MeasureTheory.mulEquivHaarChar φ : ENNReal)⁻¹ •
        (MeasureTheory.mulEquivHaarChar φ • MeasureTheory.Measure.map φ μ) =
        MeasureTheory.Measure.map φ μ := by
      change (MeasureTheory.mulEquivHaarChar φ : ENNReal)⁻¹ •
        ((MeasureTheory.mulEquivHaarChar φ : ENNReal) • MeasureTheory.Measure.map φ μ) = _
      rw [smul_smul, ENNReal.inv_mul_cancel hc_ne ENNReal.coe_ne_top, one_smul]
    exact hm.of_measure_le_smul (ENNReal.inv_ne_top.mpr hc_ne) hinv_smul.symm.le
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    have hnorm := hρ.norm_map h v₀
    rw [h0, norm_zero] at hnorm
    exact hadm.1 (norm_eq_zero.mp hnorm.symm)
  · rw [hφ_eq]
    exact hmem_map.comp_of_map φ.continuous.aemeasurable
  · rw [waveletEnergy, hφ_eq]
    have hmap_int : (∫ g : G, ‖covariantTransformRep ρ (waveletFiducial v₀) v₀ (φ g)‖ ^ 2 ∂μ) =
        ∫ y : G, ‖covariantTransformRep ρ (waveletFiducial v₀) v₀ y‖ ^ 2
          ∂(MeasureTheory.Measure.map φ μ) := by
      symm
      exact MeasureTheory.integral_map φ.continuous.aemeasurable
        (hmem_map.aestronglyMeasurable.norm.pow 2)
    rw [hmap_int]
    have hsmul : (MeasureTheory.mulEquivHaarChar φ : ℝ) *
        (∫ y : G, ‖covariantTransformRep ρ (waveletFiducial v₀) v₀ y‖ ^ 2
          ∂(MeasureTheory.Measure.map φ μ)) = waveletEnergy μ ρ v₀ v₀ := by
      calc (MeasureTheory.mulEquivHaarChar φ : ℝ) *
          (∫ y : G, ‖covariantTransformRep ρ (waveletFiducial v₀) v₀ y‖ ^ 2
            ∂(MeasureTheory.Measure.map φ μ))
          = (MeasureTheory.mulEquivHaarChar φ •
              ∫ y : G, ‖covariantTransformRep ρ (waveletFiducial v₀) v₀ y‖ ^ 2
                ∂(MeasureTheory.Measure.map φ μ)) := by rfl
        _ = ∫ y : G, ‖covariantTransformRep ρ (waveletFiducial v₀) v₀ y‖ ^ 2
              ∂(MeasureTheory.mulEquivHaarChar φ • MeasureTheory.Measure.map φ μ) := by
            rw [MeasureTheory.integral_smul_nnreal_measure]
        _ = waveletEnergy μ ρ v₀ v₀ := by rw [hhaar]; rfl
    have hc_real : (0 : ℝ) < MeasureTheory.mulEquivHaarChar φ := hc_pos
    nlinarith [hadm.2.2]

theorem waveletEnergy_smul_right (μ : MeasureTheory.Measure G) (ρ : Representation ℂ G V)
    (v₀ v : V) (t : ℂ) :
    waveletEnergy μ ρ v₀ (t • v) = ‖t‖ ^ 2 * waveletEnergy μ ρ v₀ v := by
  have heq : (fun g ↦ ‖covariantTransformRep ρ (waveletFiducial v₀) (t • v) g‖ ^ 2) =
      fun g ↦ ‖t‖ ^ 2 * ‖covariantTransformRep ρ (waveletFiducial v₀) v g‖ ^ 2 := by
    ext g
    simp [covariantTransformRep_apply, waveletFiducial_apply, inner_smul_left, mul_pow]
  simp only [waveletEnergy, heq, MeasureTheory.integral_const_mul]

theorem IsAdmissibleWavelet.energy_smul_orbit [MeasurableMul G] {μ : MeasureTheory.Measure G}
    [μ.IsMulLeftInvariant] {ρ : Representation ℂ G V} (hρ : IsUnitaryRep ρ) {v₀ : V}
    (hadm : IsAdmissibleWavelet μ ρ v₀) (t : ℂ) (h : G) :
    waveletEnergy μ ρ v₀ (t • ρ h v₀) = admissibilityConstant μ ρ v₀ * ‖t • ρ h v₀‖ ^ 2 := by
  rw [waveletEnergy_smul_right, waveletEnergy_orbit, admissibilityConstant, norm_smul,
    hρ.norm_map, mul_pow]
  have hv0 : ‖v₀‖ ≠ 0 := norm_ne_zero_iff.mpr hadm.1
  field_simp [hv0]

theorem waveletEnergy_smul_left (μ : MeasureTheory.Measure G) (ρ : Representation ℂ G V)
    (v₀ v : V) (α : ℂ) :
    waveletEnergy μ ρ (α • v₀) v = ‖α‖ ^ 2 * waveletEnergy μ ρ v₀ v := by
  have heq : (fun g ↦ ‖covariantTransformRep ρ (waveletFiducial (α • v₀)) v g‖ ^ 2) =
      fun g ↦ ‖α‖ ^ 2 * ‖covariantTransformRep ρ (waveletFiducial v₀) v g‖ ^ 2 := by
    ext g
    simp [covariantTransformRep_apply, waveletFiducial_apply, inner_smul_right, mul_pow]
  simp only [waveletEnergy, heq, MeasureTheory.integral_const_mul]

/-- Isometric rescaling of an admissible wavelet along its coherent orbit. -/
theorem IsAdmissibleWavelet.isometric_scaling [MeasurableMul G] {μ : MeasureTheory.Measure G}
    [μ.IsMulLeftInvariant] {ρ : Representation ℂ G V} (hρ : IsUnitaryRep ρ) {v₀ : V}
    (hadm : IsAdmissibleWavelet μ ρ v₀) :
    let α : ℂ := ((‖v₀‖ / Real.sqrt (waveletEnergy μ ρ v₀ v₀) : ℝ) : ℂ)
    ∀ (t : ℂ) (h : G),
      waveletEnergy μ ρ (α • v₀) (t • ρ h (α • v₀)) = ‖t • ρ h (α • v₀)‖ ^ 2 := by
  intro α t h
  have hE : 0 < waveletEnergy μ ρ v₀ v₀ := hadm.2.2
  have hv0 : ‖v₀‖ ≠ 0 := norm_ne_zero_iff.mpr hadm.1
  have hα_norm : ‖α‖ = ‖v₀‖ / Real.sqrt (waveletEnergy μ ρ v₀ v₀) := by
    dsimp only [α]
    rw [Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg (norm_nonneg v₀) (Real.sqrt_nonneg _))]
  rw [waveletEnergy_smul_left, waveletEnergy_smul_right, map_smul, waveletEnergy_smul_right,
    waveletEnergy_orbit, norm_smul, norm_smul, hρ.norm_map, hα_norm, mul_pow, mul_pow, div_pow,
    Real.sq_sqrt hE.le]
  field_simp [hE.ne', hv0]

theorem memLp_waveletFiducialLeft_of_waveletFiducial
    {μ : MeasureTheory.Measure G} {ρ : Representation ℂ G V} {v₀ v : V}
    (h : MeasureTheory.MemLp (covariantTransformRep ρ (waveletFiducial v₀) v) 2 μ) :
    MeasureTheory.MemLp (covariantTransformRep ρ (waveletFiducialLeft v₀) v) 2 μ := by
  have heq : covariantTransformRep ρ (waveletFiducialLeft v₀) v =
      star (covariantTransformRep ρ (waveletFiducial v₀) v) := by
    ext g
    simp [covariantTransformRep_apply, Pi.star_apply, inner_conj_symm]
  rw [heq]
  exact h.star

/-- Linear wavelet analysis map `V →ₗ[ℂ] Lp ℂ 2 μ` sending `u ↦ 𝒲_L u`. -/
@[expose] noncomputable def waveletAnalysisLinearMap (μ : MeasureTheory.Measure G)
    (ρ : Representation ℂ G V) (v₀ : V)
    (hmemL : ∀ u : V,
      MeasureTheory.MemLp (covariantTransformRep ρ (waveletFiducialLeft v₀) u) 2 μ) :
    V →ₗ[ℂ] MeasureTheory.Lp ℂ 2 μ where
  toFun u := (hmemL u).toLp _
  map_add' u₁ u₂ := by
    rw [← MeasureTheory.MemLp.toLp_add (hmemL u₁) (hmemL u₂)]
    refine MeasureTheory.MemLp.toLp_congr (hmemL (u₁ + u₂)) ((hmemL u₁).add (hmemL u₂)) ?_
    filter_upwards with g
    simp [covariantTransformRep_apply, map_add]
  map_smul' α u := by
    have hα := MeasureTheory.MemLp.coeFn_toLp (hmemL (α • u))
    have hu := MeasureTheory.MemLp.coeFn_toLp (hmemL u)
    have hsm := MeasureTheory.Lp.coeFn_smul α ((hmemL u).toLp _)
    apply MeasureTheory.Lp.ext
    filter_upwards [hα, hu, hsm] with g hg1 hg2 hg3
    simp only [RingHom.id_apply, hg1, hg3, Pi.smul_apply, smul_eq_mul, hg2,
      covariantTransformRep_apply, map_smul]

theorem norm_sq_waveletAnalysisLinearMap {μ : MeasureTheory.Measure G} {ρ : Representation ℂ G V}
    (hρ : IsUnitaryRep ρ) (v₀ : V)
    (hmemL : ∀ u : V,
      MeasureTheory.MemLp (covariantTransformRep ρ (waveletFiducialLeft v₀) u) 2 μ)
    (v : V) :
    ‖waveletAnalysisLinearMap μ ρ v₀ hmemL v‖ ^ 2 = waveletEnergy μ ρ v₀ v := by
  change ‖(hmemL v).toLp _‖ ^ 2 = waveletEnergy μ ρ v₀ v
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ) ((hmemL v).toLp _), MeasureTheory.L2.inner_def]
  have hint : (∫ g : G, ⟪((hmemL v).toLp _) g, ((hmemL v).toLp _) g⟫_ℂ ∂μ) =
      ∫ g : G, ((‖covariantTransformRep ρ (waveletFiducial v₀) v g‖ ^ 2 : ℝ) : ℂ) ∂μ := by
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [(hmemL v).coeFn_toLp] with g hg
    rw [hg, inner_self_eq_norm_sq_to_K, covariantTransformRep_waveletFiducialLeft hρ,
      covariantTransformRep_waveletFiducial hρ, ← inner_conj_symm v (ρ g v₀),
      ← Complex.star_def, norm_star]
    push_cast; rfl
  rw [hint, integral_complex_ofReal]; rfl

/-- Duflo–Moore / Schur orthogonality and global wavelet isometry for a topologically irreducible
unitary representation on a complete Hilbert space: if `v₀ ≠ 0` has positive wavelet energy and
`𝒲 v ∈ L²(G, μ)` for all `v : V`, then there exists `c > 0` (`c = admissibilityConstant μ ρ v₀`)
such that `waveletEnergy μ ρ v₀ v = c * ‖v‖ ^ 2` for all `v : V` and `ψ = (√c)⁻¹ • v₀` makes the
wavelet transform a global `L²` isometry on `V`. -/
theorem IsAdmissibleWavelet.exists_isometric_scaling [CompleteSpace V] [MeasurableMul G]
    {μ : MeasureTheory.Measure G} [μ.IsMulLeftInvariant] {ρ : Representation ℂ G V}
    (hρ : IsUnitaryRep ρ) (hirr : IsTopologicallyIrreducibleRep ρ) {v₀ : V} (hv₀ : v₀ ≠ 0)
    (hadmAll : ∀ v : V,
      MeasureTheory.MemLp (covariantTransformRep ρ (waveletFiducial v₀) v) 2 μ)
    (hpos : 0 < waveletEnergy μ ρ v₀ v₀) :
    ∃ c : ℝ, 0 < c ∧ c = admissibilityConstant μ ρ v₀ ∧
      (∀ v : V, waveletEnergy μ ρ v₀ v = c * ‖v‖ ^ 2) ∧
      (∀ v : V, waveletEnergy μ ρ (((Real.sqrt c)⁻¹ : ℝ) • v₀) v = ‖v‖ ^ 2) := by
  have hmemL : ∀ v : V,
      MeasureTheory.MemLp (covariantTransformRep ρ (waveletFiducialLeft v₀) v) 2 μ :=
    fun v ↦ memLp_waveletFiducialLeft_of_waveletFiducial (hadmAll v)
  let W_lin : V →ₗ[ℂ] MeasureTheory.Lp ℂ 2 μ := waveletAnalysisLinearMap μ ρ v₀ hmemL
  have hW_cont : Continuous W_lin := by
    refine W_lin.continuous_of_seq_closed_graph fun u x y hu hy ↦ ?_
    obtain ⟨ns, hns, hae⟩ :=
      (MeasureTheory.tendstoInMeasure_of_tendsto_Lp hy).exists_seq_tendsto_ae
    have hcoe_seq : ∀ᵐ g ∂μ, ∀ i : ℕ,
        (W_lin (u (ns i))) g = covariantTransformRep ρ (waveletFiducialLeft v₀) (u (ns i)) g :=
      MeasureTheory.ae_all_iff.mpr fun i ↦ (hmemL (u (ns i))).coeFn_toLp
    have hcoe_x : ∀ᵐ g ∂μ, (W_lin x) g = covariantTransformRep ρ (waveletFiducialLeft v₀) x g :=
      (hmemL x).coeFn_toLp
    apply MeasureTheory.Lp.ext
    filter_upwards [hae, hcoe_seq, hcoe_x] with g hg_lim hg_seq hg_x
    have hpt : Filter.Tendsto (fun i ↦ (W_lin (u (ns i))) g) Filter.atTop (nhds ((W_lin x) g)) := by
      have heq_seq : (fun i ↦ (W_lin (u (ns i))) g) =
          fun i ↦ waveletFiducialLeft (ρ g v₀) (u (ns i)) := funext fun i ↦ by
        rw [hg_seq i, covariantTransformRep_waveletFiducialLeft hρ, waveletFiducialLeft_apply]
      rw [heq_seq, hg_x, covariantTransformRep_waveletFiducialLeft hρ, ← waveletFiducialLeft_apply]
      exact ((waveletFiducialLeft (ρ g v₀)).continuous.tendsto x).comp (hu.comp hns.tendsto_atTop)
    exact tendsto_nhds_unique hg_lim hpt
  let W_clm : V →L[ℂ] MeasureTheory.Lp ℂ 2 μ := { W_lin with cont := hW_cont }
  let P : V →L[ℂ] V := W_clm.adjoint.comp W_clm
  have hP_sa : IsSelfAdjoint P := by
    rw [isSelfAdjoint_iff, ContinuousLinearMap.star_eq_adjoint]
    dsimp only [P]; rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
  have hW_inner : ∀ u v : V, ⟪W_clm u, W_clm v⟫_ℂ =
      ∫ x : G, ⟪⟪ρ x v₀, u⟫_ℂ, ⟪ρ x v₀, v⟫_ℂ⟫_ℂ ∂μ := fun u v ↦ by
    rw [MeasureTheory.L2.inner_def]; refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [(hmemL u).coeFn_toLp, (hmemL v).coeFn_toLp] with x hxu hxv
    have hu_eq : (W_clm u : G → ℂ) x = ((hmemL u).toLp _) x := by rfl
    have hv_eq : (W_clm v : G → ℂ) x = ((hmemL v).toLp _) x := by rfl
    rw [hu_eq, hv_eq, hxu, hxv, covariantTransformRep_waveletFiducialLeft hρ,
      covariantTransformRep_waveletFiducialLeft hρ]
  have hP_comm : ∀ (g : G) (u : V), P (ρ g u) = ρ g (P u) := fun g u ↦ by
    apply ext_inner_right ℂ; intro v
    have hL : ⟪P (ρ g u), v⟫_ℂ = ⟪W_clm (ρ g u), W_clm v⟫_ℂ := by
      dsimp only [P]; rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left]
    have hR : ⟪ρ g (P u), v⟫_ℂ = ⟪W_clm u, W_clm (ρ g⁻¹ v)⟫_ℂ := by
      rw [← hρ.inner_inv_right g (P u) v]
      dsimp only [P]; rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left]
    rw [hL, hR, hW_inner, hW_inner]
    have hshift : (fun x : G ↦ ⟪⟪ρ x v₀, ρ g u⟫_ℂ, ⟪ρ x v₀, v⟫_ℂ⟫_ℂ) =
        fun x : G ↦ ⟪⟪ρ (g⁻¹ * x) v₀, u⟫_ℂ, ⟪ρ (g * (g⁻¹ * x)) v₀, v⟫_ℂ⟫_ℂ := by
      ext x
      rw [show ⟪ρ x v₀, ρ g u⟫_ℂ = ⟪ρ (g⁻¹ * x) v₀, u⟫_ℂ by
        rw [map_mul, mul_apply_eq_comp, hρ.inner_inv_left], mul_inv_cancel_left]
    rw [hshift, MeasureTheory.integral_mul_left_eq_self
      (fun y : G ↦ ⟪⟪ρ y v₀, u⟫_ℂ, ⟪ρ (g * y) v₀, v⟫_ℂ⟫_ℂ) g⁻¹]
    congr 1; ext y; rw [map_mul, mul_apply_eq_comp, ← hρ.inner_inv_right g (ρ y v₀) v]
  obtain ⟨c, hcP⟩ := hirr.eq_smul_one_of_isSelfAdjoint_comm hρ hP_sa hP_comm
  have htight : ∀ v : V, waveletEnergy μ ρ v₀ v = c * ‖v‖ ^ 2 := fun v ↦ by
    have hPv : RCLike.re ⟪P v, v⟫_ℂ = c * ‖v‖ ^ 2 := by
      have hcv : P v = (c : ℂ) • v := by rw [hcP, smul_apply, one_apply_eq_self, Complex.coe_smul]
      rw [hcv, inner_smul_left, Complex.conj_ofReal, RCLike.re_eq_complex_re,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        ← RCLike.re_eq_complex_re, inner_self_eq_norm_sq]
    have hWv : RCLike.re ⟪P v, v⟫_ℂ = waveletEnergy μ ρ v₀ v := by
      have hadj : ⟪P v, v⟫_ℂ = ⟪W_clm v, W_clm v⟫_ℂ := by
        dsimp only [P]; rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left]
      rw [hadj, inner_self_eq_norm_sq]
      exact norm_sq_waveletAnalysisLinearMap hρ v₀ hmemL v
    exact hWv.symm.trans hPv
  have hc_eq : c = admissibilityConstant μ ρ v₀ := by
    rw [admissibilityConstant, htight v₀,
      mul_div_cancel_right₀ c (pow_ne_zero 2 (norm_ne_zero_iff.mpr hv₀))]
  have hc_pos : 0 < c := by
    rw [hc_eq]; exact div_pos hpos (sq_pos_of_pos (norm_pos_iff.mpr hv₀))
  refine ⟨c, hc_pos, hc_eq, htight, fun v ↦ ?_⟩
  have hsc : (((Real.sqrt c)⁻¹ : ℝ) • v₀) = (((Real.sqrt c)⁻¹ : ℝ) : ℂ) • v₀ := by rfl
  rw [hsc, waveletEnergy_smul_left, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg c)), inv_pow, Real.sq_sqrt hc_pos.le, htight v]
  field_simp [hc_pos.ne']

/-- Explicit `admissibilityConstant` form of the global wavelet isometry for an admissible mother
wavelet of a topologically irreducible unitary representation on a complete Hilbert space. -/
theorem IsAdmissibleWavelet.isometric_scaling_of_irreducible [CompleteSpace V] [MeasurableMul G]
    {μ : MeasureTheory.Measure G} [μ.IsMulLeftInvariant] {ρ : Representation ℂ G V}
    (hρ : IsUnitaryRep ρ) (hirr : IsTopologicallyIrreducibleRep ρ) {v₀ : V}
    (hadm : IsAdmissibleWavelet μ ρ v₀)
    (hadmAll : ∀ v : V,
      MeasureTheory.MemLp (covariantTransformRep ρ (waveletFiducial v₀) v) 2 μ) :
    let c : ℝ := admissibilityConstant μ ρ v₀
    0 < c ∧
    (∀ v : V, waveletEnergy μ ρ v₀ v = c * ‖v‖ ^ 2) ∧
    (∀ v : V, waveletEnergy μ ρ (((Real.sqrt c)⁻¹ : ℝ) • v₀) v = ‖v‖ ^ 2) := by
  obtain ⟨c, hc_pos, hc_eq, htight, hiso⟩ :=
    IsAdmissibleWavelet.exists_isometric_scaling hρ hirr hadm.1 hadmAll hadm.2.2
  subst hc_eq; exact ⟨hc_pos, htight, hiso⟩

theorem memLp_waveletFiducialLeft_smul {μ : MeasureTheory.Measure G} {ρ : Representation ℂ G V}
    {v₀ : V} (r : ℝ)
    (hadmAll : ∀ v : V,
      MeasureTheory.MemLp (covariantTransformRep ρ (waveletFiducial v₀) v) 2 μ) (v : V) :
    MeasureTheory.MemLp (covariantTransformRep ρ (waveletFiducialLeft (r • v₀)) v) 2 μ := by
  apply memLp_waveletFiducialLeft_of_waveletFiducial
  have heq : covariantTransformRep ρ (waveletFiducial (r • v₀)) v =
      (r : ℂ) • covariantTransformRep ρ (waveletFiducial v₀) v := by
    ext g; change ⟪ρ g⁻¹ v, (r : ℂ) • v₀⟫_ℂ = _
    rw [inner_smul_right, Pi.smul_apply, smul_eq_mul, covariantTransformRep_apply,
      waveletFiducial_apply]
  exact heq ▸ (hadmAll v).const_smul _

/-- Global `ℂ`-linear wavelet isometry `V →ₗᵢ[ℂ] Lp ℂ 2 μ` associated to the rescaled mother
wavelet `((√c)⁻¹ : ℝ) • v₀` of a topologically irreducible unitary representation. -/
noncomputable def waveletLinearIsometry [CompleteSpace V] [MeasurableMul G]
    {μ : MeasureTheory.Measure G} [μ.IsMulLeftInvariant] {ρ : Representation ℂ G V}
    (hρ : IsUnitaryRep ρ) (hirr : IsTopologicallyIrreducibleRep ρ) {v₀ : V}
    (hadm : IsAdmissibleWavelet μ ρ v₀)
    (hadmAll : ∀ v : V,
      MeasureTheory.MemLp (covariantTransformRep ρ (waveletFiducial v₀) v) 2 μ) :
    V →ₗᵢ[ℂ] MeasureTheory.Lp ℂ 2 μ :=
  { toLinearMap := waveletAnalysisLinearMap μ ρ
      (((Real.sqrt (admissibilityConstant μ ρ v₀))⁻¹ : ℝ) • v₀)
      (memLp_waveletFiducialLeft_smul (Real.sqrt (admissibilityConstant μ ρ v₀))⁻¹ hadmAll)
    norm_map' v := by
      let ψ : V := (((Real.sqrt (admissibilityConstant μ ρ v₀))⁻¹ : ℝ) • v₀)
      let hmemψ :=
        memLp_waveletFiducialLeft_smul (Real.sqrt (admissibilityConstant μ ρ v₀))⁻¹ hadmAll
      have hsq : ‖(hmemψ v).toLp _‖ ^ 2 = ‖v‖ ^ 2 :=
        (norm_sq_waveletAnalysisLinearMap hρ ψ hmemψ v).trans
          ((hadm.isometric_scaling_of_irreducible hρ hirr hadmAll).2.2 v)
      change ‖(hmemψ v).toLp _‖ = ‖v‖
      nlinarith [norm_nonneg ((hmemψ v).toLp _), norm_nonneg v] }

end Admissibility

section S3WaveletWitness

/-- The `2`-dimensional standard representation subspace `{v | v₀ + v₁ + v₂ = 0}` of `S₃` in
`EuclideanSpace ℂ (Fin 3)`. -/
def s3StdSubspace : Submodule ℂ (EuclideanSpace ℂ (Fin 3)) where
  carrier := { v | v.ofLp 0 + v.ofLp 1 + v.ofLp 2 = 0 }
  zero_mem' := by simp
  add_mem' {a b} ha hb := by
    change a.ofLp 0 + a.ofLp 1 + a.ofLp 2 = 0 at ha
    change b.ofLp 0 + b.ofLp 1 + b.ofLp 2 = 0 at hb
    change (a + b).ofLp 0 + (a + b).ofLp 1 + (a + b).ofLp 2 = 0
    simp only [PiLp.add_apply]; linear_combination ha + hb
  smul_mem' c {a} ha := by
    change a.ofLp 0 + a.ofLp 1 + a.ofLp 2 = 0 at ha
    change (c • a).ofLp 0 + (c • a).ofLp 1 + (c • a).ofLp 2 = 0
    simp only [PiLp.smul_apply, smul_eq_mul]; linear_combination c * ha

/-- Concrete admissible mother wavelet `(1, -1, 0)` in `s3StdSubspace`. -/
noncomputable def s3WaveletVec : EuclideanSpace ℂ (Fin 3) :=
  WithLp.toLp 2 fun i : Fin 3 ↦ match i with | 0 => 1 | 1 => -1 | 2 => 0

theorem s3WaveletVec_mem_s3StdSubspace : s3WaveletVec ∈ s3StdSubspace := by
  change (1 : ℂ) + (-1) + 0 = 0; norm_num

theorem s3UnitaryRep_mem_s3StdSubspace (σ : Equiv.Perm (Fin 3)) {v : EuclideanSpace ℂ (Fin 3)}
    (hv : v ∈ s3StdSubspace) : s3UnitaryRep σ v ∈ s3StdSubspace := by
  change (s3UnitaryRep σ v).ofLp 0 + (s3UnitaryRep σ v).ofLp 1 + (s3UnitaryRep σ v).ofLp 2 = 0
  have hsum : ∑ i : Fin 3, (s3UnitaryRep σ v).ofLp i = ∑ i : Fin 3, v.ofLp i := by
    simp only [s3UnitaryRep_apply_ofLp]
    exact Equiv.sum_comp σ.symm (fun i ↦ v.ofLp i)
  rw [Fin.sum_univ_three, Fin.sum_univ_three] at hsum
  rw [hsum]
  exact hv

/-- The `2`-dimensional standard representation of `Equiv.Perm (Fin 3)` on `s3StdSubspace`. -/
noncomputable def s3StdSubrep : Subrepresentation s3UnitaryRep where
  toSubmodule := s3StdSubspace
  apply_mem_toSubmodule σ _ hv := s3UnitaryRep_mem_s3StdSubspace σ hv

/-- The `2`-dimensional standard representation of `S₃` on `s3StdSubspace` is topologically
irreducible. -/
theorem isTopologicallyIrreducibleRep_s3StdSubrep :
    IsTopologicallyIrreducibleRep s3StdSubrep.toRepresentation := by
  let e₁ : s3StdSubrep.toSubmodule := ⟨s3WaveletVec, s3WaveletVec_mem_s3StdSubspace⟩
  have he₁_ne : e₁ ≠ 0 := fun h0 ↦ by
    have := congrArg (fun x : s3StdSubrep.toSubmodule ↦ x.1.ofLp 0) h0
    norm_num [e₁, s3WaveletVec] at this
  refine ⟨⟨⟨e₁, 0, he₁_ne⟩⟩, fun W _ hinv ↦ or_iff_not_imp_left.mpr fun hW_ne ↦ ?_⟩
  obtain ⟨u, huW, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW_ne
  have hex : ∃ σ : Equiv.Perm (Fin 3),
      (s3StdSubrep.toRepresentation σ u).1.ofLp 0 ≠
        (s3StdSubrep.toRepresentation σ u).1.ofLp 1 := by
    by_contra! hall
    have h01 : u.1.ofLp 0 = u.1.ofLp 1 := by simpa using hall 1
    have h02 : u.1.ofLp 0 = u.1.ofLp 2 := by
      have h := hall (Equiv.swap 1 2)
      change u.1.ofLp ((Equiv.swap 1 2) 0) = u.1.ofLp ((Equiv.swap 1 2) 1) at h
      rwa [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide), Equiv.swap_apply_left] at h
    have hsum : u.1.ofLp 0 + u.1.ofLp 1 + u.1.ofLp 2 = 0 := u.2
    rw [← h01, ← h02] at hsum
    have h0 : u.1.ofLp 0 = 0 := by linear_combination (1 / 3 : ℂ) * hsum
    refine hu_ne (Subtype.ext ?_)
    ext i; fin_cases i <;> simp [← h01, ← h02, h0]
  obtain ⟨σ, hσ⟩ := hex
  let w : s3StdSubrep.toSubmodule := s3StdSubrep.toRepresentation σ u
  have hwW : w ∈ W := hinv σ u huW
  have hd_eq : w - s3StdSubrep.toRepresentation (Equiv.swap 0 1) w =
      (w.1.ofLp 0 - w.1.ofLp 1) • e₁ := by
    apply Subtype.ext; ext i
    change w.1.ofLp i - w.1.ofLp ((Equiv.swap 0 1) i) =
      (w.1.ofLp 0 - w.1.ofLp 1) * s3WaveletVec.ofLp i
    fin_cases i
    · simp [s3WaveletVec]
    · simp [s3WaveletVec]
    · change w.1.ofLp 2 - w.1.ofLp ((Equiv.swap 0 1) 2) =
        (w.1.ofLp 0 - w.1.ofLp 1) * s3WaveletVec.ofLp 2
      rw [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]; simp [s3WaveletVec]
  have he₁W : e₁ ∈ W := by
    have hdW := W.smul_mem (w.1.ofLp 0 - w.1.ofLp 1)⁻¹
      (hd_eq ▸ W.sub_mem hwW (hinv (Equiv.swap 0 1) w hwW))
    rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hσ), one_smul] at hdW
  let e₂ : s3StdSubrep.toSubmodule := s3StdSubrep.toRepresentation (Equiv.swap 0 2) e₁
  have he₂W : e₂ ∈ W := hinv (Equiv.swap 0 2) e₁ he₁W
  refine eq_top_iff.mpr fun x _ ↦ ?_
  have hx_eq : x = x.1.ofLp 0 • e₁ + x.1.ofLp 2 • e₂ := by
    have hxsum : x.1.ofLp 0 + x.1.ofLp 1 + x.1.ofLp 2 = 0 := x.2
    apply Subtype.ext; ext i
    change x.1.ofLp i = x.1.ofLp 0 * s3WaveletVec.ofLp i +
      x.1.ofLp 2 * s3WaveletVec.ofLp ((Equiv.swap 0 2) i)
    fin_cases i
    · simp [s3WaveletVec]
    · change x.1.ofLp 1 = x.1.ofLp 0 * s3WaveletVec.ofLp 1 +
        x.1.ofLp 2 * s3WaveletVec.ofLp ((Equiv.swap 0 2) 1)
      rw [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
      simp only [s3WaveletVec]; linear_combination hxsum
    · simp [s3WaveletVec]
  exact hx_eq ▸ W.add_mem (W.smul_mem _ he₁W) (W.smul_mem _ he₂W)

/-- Non-abelian tight-frame wavelet admissibility witness for `S₃`: `s3WaveletVec` is admissible
for `Measure.count` and `((Real.sqrt 6)⁻¹ : ℝ) • s3WaveletVec` makes `𝒲` an isometry on
`s3StdSubspace` via `IsAdmissibleWavelet.exists_isometric_scaling`. -/
theorem s3Wavelet_isometric :
    let _ : MeasurableSpace (Equiv.Perm (Fin 3)) := ⊤
    IsUnitaryRep s3UnitaryRep ∧
    IsAdmissibleWavelet MeasureTheory.Measure.count s3UnitaryRep s3WaveletVec ∧
    (∀ v ∈ s3StdSubspace,
      waveletEnergy MeasureTheory.Measure.count s3UnitaryRep s3WaveletVec v = 6 * ‖v‖ ^ 2) ∧
    (∀ v ∈ s3StdSubspace,
      waveletEnergy MeasureTheory.Measure.count s3UnitaryRep
        (((Real.sqrt 6)⁻¹ : ℝ) • s3WaveletVec) v = ‖v‖ ^ 2) := by
  intro _
  have : MeasurableSingletonClass (Equiv.Perm (Fin 3)) := ⟨fun _ ↦ trivial⟩
  have : MeasurableMul (Equiv.Perm (Fin 3)) := ⟨fun _ _ _ ↦ trivial, fun _ _ _ ↦ trivial⟩
  have hu : IsUnitaryRep s3UnitaryRep := fun σ x y ↦ s3UnitaryRep_inner σ x y
  have hu_sub : IsUnitaryRep s3StdSubrep.toRepresentation :=
    fun σ x y ↦ s3UnitaryRep_inner σ x.1 y.1
  let e₁ : s3StdSubrep.toSubmodule := ⟨s3WaveletVec, s3WaveletVec_mem_s3StdSubspace⟩
  have hne : s3WaveletVec ≠ 0 := fun h0 ↦ by
    have := congrArg (fun x : EuclideanSpace ℂ (Fin 3) ↦ x.ofLp 0) h0
    norm_num [s3WaveletVec] at this
  have he₁_ne : e₁ ≠ 0 := fun h0 ↦ hne (congrArg Subtype.val h0)
  have hnorm_sq : ‖s3WaveletVec‖ ^ 2 = 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
    norm_num [s3WaveletVec]
  have hE₀ : waveletEnergy MeasureTheory.Measure.count s3UnitaryRep s3WaveletVec s3WaveletVec =
      12 := by
    rw [waveletEnergy_def, MeasureTheory.integral_count]
    have hterm : ∀ σ : Equiv.Perm (Fin 3),
        ‖covariantTransformRep s3UnitaryRep (waveletFiducial s3WaveletVec) s3WaveletVec σ‖ ^ 2 =
          ‖s3WaveletVec.ofLp (σ 0) - s3WaveletVec.ofLp (σ 1)‖ ^ 2 := fun σ ↦ by
      rw [covariantTransformRep_waveletFiducial hu, PiLp.inner_apply]
      have hs : (∑ i : Fin 3, ⟪s3WaveletVec.ofLp i, (s3UnitaryRep σ s3WaveletVec).ofLp i⟫_ℂ) =
          star (s3WaveletVec.ofLp (σ 0) - s3WaveletVec.ofLp (σ 1)) := by
        rw [← Equiv.sum_comp σ
          (fun i ↦ ⟪s3WaveletVec.ofLp i, (s3UnitaryRep σ s3WaveletVec).ofLp i⟫_ℂ)]
        simp [s3UnitaryRep_apply_ofLp, Fin.sum_univ_three, s3WaveletVec, RCLike.inner_apply,
          sub_eq_add_neg]
      rw [hs, norm_star]
    simp_rw [hterm]
    let σ₁ : Equiv.Perm (Fin 3) := Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2
    let σ₂ : Equiv.Perm (Fin 3) := Equiv.swap (1 : Fin 3) 2 * Equiv.swap (0 : Fin 3) 1
    have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 3))) =
        {1, Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2, σ₁, σ₂} := by decide
    have hdisj : (1 : Equiv.Perm (Fin 3)) ∉ ({Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2,
        σ₁, σ₂} : Finset _) ∧
        Equiv.swap (0 : Fin 3) 1 ∉ ({Equiv.swap 0 2, Equiv.swap 1 2, σ₁, σ₂} : Finset _) ∧
        Equiv.swap (0 : Fin 3) 2 ∉ ({Equiv.swap 1 2, σ₁, σ₂} : Finset _) ∧
        Equiv.swap (1 : Fin 3) 2 ∉ ({σ₁, σ₂} : Finset _) ∧ σ₁ ∉ ({σ₂} : Finset _) := by decide
    have hp : σ₁ 0 = 1 ∧ σ₁ 1 = 2 ∧ σ₂ 0 = 2 ∧ σ₂ 1 = 0 := by decide
    rw [huniv, Finset.sum_insert hdisj.1, Finset.sum_insert hdisj.2.1,
      Finset.sum_insert hdisj.2.2.1, Finset.sum_insert hdisj.2.2.2.1,
      Finset.sum_insert hdisj.2.2.2.2, Finset.sum_singleton]
    simp only [Equiv.Perm.one_apply, Equiv.swap_apply_left, Equiv.swap_apply_right, hp.1, hp.2.1,
      hp.2.2.1, hp.2.2.2,
      Equiv.swap_apply_of_ne_of_ne (by decide : (1 : Fin 3) ≠ 0) (by decide : (1 : Fin 3) ≠ 2),
      Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2)]
    norm_num [s3WaveletVec]
  have hE₀_pos : 0 < waveletEnergy MeasureTheory.Measure.count s3StdSubrep.toRepresentation
      e₁ e₁ := by
    change 0 < waveletEnergy MeasureTheory.Measure.count s3UnitaryRep s3WaveletVec s3WaveletVec
    linarith
  obtain ⟨c, -, hc_eq, htight_sub, hiso_sub⟩ :=
    IsAdmissibleWavelet.exists_isometric_scaling hu_sub isTopologicallyIrreducibleRep_s3StdSubrep
      he₁_ne (fun _ ↦ MeasureTheory.MemLp.of_discrete) hE₀_pos
  have hc6 : c = 6 := by
    rw [hc_eq, admissibilityConstant]
    change waveletEnergy MeasureTheory.Measure.count s3UnitaryRep s3WaveletVec s3WaveletVec /
      ‖s3WaveletVec‖ ^ 2 = 6
    rw [hE₀, hnorm_sq]; norm_num
  subst hc6
  refine ⟨hu, ⟨hne, MeasureTheory.MemLp.of_discrete, by linarith⟩,
    fun v hv ↦ htight_sub ⟨v, hv⟩, fun v hv ↦ hiso_sub ⟨v, hv⟩⟩

end S3WaveletWitness

end WaveletExample

/-! ### Examples 9 & 10: Banach Directing Functionals and Bounded Continuous Functions -/

section BanachDirecting

open scoped BoundedContinuousFunction

variable {G V U : Type*} [Group G] [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup U] [NormedSpace ℂ U]

/-- A representation `ρ : Representation ℂ G V` is isometric if `‖ρ g v‖ = ‖v‖`. -/
def IsIsometricRep (ρ : Representation ℂ G V) : Prop :=
  ∀ (g : G) (v : V), ‖ρ g v‖ = ‖v‖

theorem isIsometricRep_def (ρ : Representation ℂ G V) :
    IsIsometricRep ρ = ∀ (g : G) (v : V), ‖ρ g v‖ = ‖v‖ := by rfl

@[simp, grind =]
theorem isIsometricRep_iff {ρ : Representation ℂ G V} :
    IsIsometricRep ρ ↔ ∀ (g : G) (v : V), ‖ρ g v‖ = ‖v‖ := Iff.rfl

/-- Covariant transform into `G →ᵇ U` for a strongly continuous isometric Banach representation
and bounded linear fiducial operator `F : V →L[ℂ] U`. -/
noncomputable def banachCovariantTransformBCF [TopologicalSpace G] (ρ : ContRepresentation ℂ G V)
    (hiso : IsIsometricRep ρ.toRepresentation)
    (horb : ∀ v : V, Continuous fun g : G ↦ ρ g⁻¹ v) (F : V →L[ℂ] U) :
    V →L[ℂ] (G →ᵇ U) :=
  LinearMap.mkContinuous
    ({ toFun := fun v ↦
        BoundedContinuousFunction.mkOfBound
          (ContinuousMap.mk (fun g ↦ covariantTransformRep ρ.toRepresentation F v g)
            (F.continuous.comp (horb v)))
          (2 * (‖F‖ * ‖v‖)) fun x y ↦ by
            have hx : ‖F (ρ x⁻¹ v)‖ ≤ ‖F‖ * ‖v‖ :=
              (F.le_opNorm _).trans_eq (congrArg (‖F‖ * ·) (hiso x⁻¹ v))
            have hy : ‖F (ρ y⁻¹ v)‖ ≤ ‖F‖ * ‖v‖ :=
              (F.le_opNorm _).trans_eq (congrArg (‖F‖ * ·) (hiso y⁻¹ v))
            have hd : dist (covariantTransformRep ρ.toRepresentation F v x)
                (covariantTransformRep ρ.toRepresentation F v y) ≤
                ‖F (ρ x⁻¹ v)‖ + ‖F (ρ y⁻¹ v)‖ := dist_le_norm_add_norm _ _
            change dist (covariantTransformRep ρ.toRepresentation F v x)
              (covariantTransformRep ρ.toRepresentation F v y) ≤ 2 * (‖F‖ * ‖v‖)
            linarith
       map_add' := fun v₁ v₂ ↦ by
         ext g
         simp [covariantTransformRep_apply]
       map_smul' := fun c v ↦ by
         ext g
         simp [covariantTransformRep_apply] } : V →ₗ[ℂ] (G →ᵇ U))
    ‖F‖ fun v ↦ by
      rw [BoundedContinuousFunction.norm_le (mul_nonneg (norm_nonneg F) (norm_nonneg v))]
      intro g
      change ‖covariantTransformRep ρ.toRepresentation F v g‖ ≤ ‖F‖ * ‖v‖
      have hnorm : ‖ρ g⁻¹ v‖ = ‖v‖ := hiso g⁻¹ v
      exact (F.le_opNorm _).trans_eq (congrArg (‖F‖ * ·) hnorm)

@[simp]
theorem banachCovariantTransformBCF_apply [TopologicalSpace G] (ρ : ContRepresentation ℂ G V)
    (hiso : IsIsometricRep ρ.toRepresentation)
    (horb : ∀ v : V, Continuous fun g : G ↦ ρ g⁻¹ v) (F : V →L[ℂ] U) (v : V) (g : G) :
    (banachCovariantTransformBCF ρ hiso horb F v) g =
      covariantTransformRep ρ.toRepresentation F v g := by rfl

theorem norm_banachCovariantTransformBCF_le [TopologicalSpace G] (ρ : ContRepresentation ℂ G V)
    (hiso : IsIsometricRep ρ.toRepresentation)
    (horb : ∀ v : V, Continuous fun g : G ↦ ρ g⁻¹ v) (F : V →L[ℂ] U) :
    ‖banachCovariantTransformBCF ρ hiso horb F‖ ≤ ‖F‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg F) _

/-- Dual-functional specialization (`U = ℂ`, `F ∈ StrongDual ℂ V`): norm bound on
`covariantTransformRep`. -/
theorem norm_covariantTransformRep_dual_le (ρ : ContRepresentation ℂ G V)
    (hiso : IsIsometricRep ρ.toRepresentation) (F : StrongDual ℂ V) (v : V) (g : G) :
    ‖covariantTransformRep ρ.toRepresentation F v g‖ ≤ ‖F‖ * ‖v‖ := by
  have hnorm : ‖ρ g⁻¹ v‖ = ‖v‖ := hiso g⁻¹ v
  exact (F.le_opNorm _).trans_eq (congrArg (‖F‖ * ·) hnorm)

/-- Coordinate directing functional `ContinuousLinearMap.proj i ∘L F` for
`F : V →L[ℂ] (Fin n → ℂ)`. -/
noncomputable def banachCoordFiducial {n : ℕ} (F : V →L[ℂ] (Fin n → ℂ)) (i : Fin n) :
    StrongDual ℂ V :=
  (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) i).comp F

@[simp, grind =]
theorem covariantTransformRep_fin_apply {n : ℕ} (ρ : ContRepresentation ℂ G V)
    (F : V →L[ℂ] (Fin n → ℂ)) (v : V) (g : G) (i : Fin n) :
    covariantTransformRep ρ.toRepresentation F v g i =
      covariantTransformRep ρ.toRepresentation (banachCoordFiducial F i) v g := by rfl

theorem covariantTransformLinear_vec_intertwines {n : ℕ} (ρ : ContRepresentation ℂ G V)
    (F : V →L[ℂ] (Fin n → ℂ)) (g : G) (v : V) :
    covariantTransformLinear ρ.toRepresentation F.toLinearMap (ρ g v) =
      leftRegularRep ℂ G (Fin n → ℂ) g
        (covariantTransformLinear ρ.toRepresentation F.toLinearMap v) :=
  covariantTransformLinear_intertwines ρ.toRepresentation F.toLinearMap g v

end BanachDirecting

/-! ### Example 13: The Euclidean Motion Group `SE(2)` and Planar Radon Transform -/

section SE2Radon

/-- Planar action `(g, z) ↦ Complex.equivRealProd (g • Complex.equivRealProd.symm z)` of
`TauCeti.EuclideanMotion2D` on `ℝ × ℝ`. -/
noncomputable def se2RealAct (g : TauCeti.EuclideanMotion2D) (z : ℝ × ℝ) : ℝ × ℝ :=
  Complex.equivRealProd (g • Complex.equivRealProd.symm z)

theorem se2RealAct_def (g : TauCeti.EuclideanMotion2D) (z : ℝ × ℝ) :
    se2RealAct g z = Complex.equivRealProd (g • Complex.equivRealProd.symm z) := by rfl

@[simp, grind =]
theorem se2RealAct_one (z : ℝ × ℝ) : se2RealAct 1 z = z := by
  simp [se2RealAct]

@[simp, grind =]
theorem se2RealAct_mul (g₁ g₂ : TauCeti.EuclideanMotion2D) (z : ℝ × ℝ) :
    se2RealAct (g₁ * g₂) z = se2RealAct g₁ (se2RealAct g₂ z) := by
  simp [se2RealAct, mul_smul]

@[simp]
theorem se2RealAct_inv_self (g : TauCeti.EuclideanMotion2D) (z : ℝ × ℝ) :
    se2RealAct g⁻¹ (se2RealAct g z) = z := by
  rw [← se2RealAct_mul, inv_mul_cancel, se2RealAct_one]

@[simp]
theorem se2RealAct_self_inv (g : TauCeti.EuclideanMotion2D) (z : ℝ × ℝ) :
    se2RealAct g (se2RealAct g⁻¹ z) = z := by
  rw [← se2RealAct_mul, mul_inv_cancel, se2RealAct_one]

theorem continuous_se2RealAct (g : TauCeti.EuclideanMotion2D) : Continuous (se2RealAct g) := by
  change Continuous (fun z : ℝ × ℝ ↦
    Complex.equivRealProdCLM (g • Complex.equivRealProdCLM.symm z))
  exact Complex.equivRealProdCLM.continuous.comp
    ((continuous_const_smul g).comp Complex.equivRealProdCLM.symm.continuous)

/-- Planar rigid-motion action of `TauCeti.EuclideanMotion2D` as a homeomorphism
`(ℝ × ℝ) ≃ₜ (ℝ × ℝ)`. -/
noncomputable def se2RealHomeomorph (g : TauCeti.EuclideanMotion2D) : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun := se2RealAct g
  invFun := se2RealAct g⁻¹
  left_inv := se2RealAct_inv_self g
  right_inv := se2RealAct_self_inv g
  continuous_toFun := continuous_se2RealAct g
  continuous_invFun := continuous_se2RealAct g⁻¹

/-- Regular action of `TauCeti.EuclideanMotion2D` (`SE(2)`) on functions `ℝ × ℝ → M`. -/
noncomputable def se2FunRep (R M : Type*) [Semiring R] [AddCommMonoid M] [Module R M] :
    Representation R TauCeti.EuclideanMotion2D ((ℝ × ℝ) → M) where
  toFun g :=
    { toFun f z := f (se2RealAct g⁻¹ z)
      map_add' _ _ := by rfl
      map_smul' _ _ := by rfl }
  map_one' := by ext f z; simp
  map_mul' g₁ g₂ := by ext f z; simp [se2RealAct_mul]

@[simp, grind =]
theorem se2FunRep_apply (R M : Type*) [Semiring R] [AddCommMonoid M] [Module R M]
    (g : TauCeti.EuclideanMotion2D) (f : (ℝ × ℝ) → M) (z : ℝ × ℝ) :
    (se2FunRep R M g f) z = f (se2RealAct g⁻¹ z) := by rfl

/-- Submodule of continuous compactly supported functions `ℝ × ℝ → ℂ`. -/
def se2CompactContSubmodule : Submodule ℂ ((ℝ × ℝ) → ℂ) where
  carrier := { f | Continuous f ∧ HasCompactSupport f }
  zero_mem' := ⟨continuous_zero, HasCompactSupport.zero⟩
  add_mem' ha hb := ⟨ha.1.add hb.1, ha.2.add hb.2⟩
  smul_mem' _ _ ha := ⟨continuous_const.mul ha.1, ha.2.smul_left⟩

/-- `se2CompactContSubmodule` is `TauCeti.EuclideanMotion2D`-stable, forming a `Subrepresentation`
of `se2FunRep ℂ ℂ`. -/
noncomputable def se2CompactContSubrep : Subrepresentation (se2FunRep ℂ ℂ) where
  toSubmodule := se2CompactContSubmodule
  apply_mem_toSubmodule g _ hf := ⟨hf.1.comp (continuous_se2RealAct g⁻¹),
    hf.2.comp_homeomorph (se2RealHomeomorph g⁻¹)⟩

/-- Line-integration fiducial functional `f ↦ ∫ x, f (x, 0)` on `ℝ × ℝ → ℂ`. -/
noncomputable def radonLineFiducial (f : (ℝ × ℝ) → ℂ) : ℂ :=
  ∫ x : ℝ, f (x, 0)

theorem radonLineFiducial_def (f : (ℝ × ℝ) → ℂ) :
    radonLineFiducial f = ∫ x : ℝ, f (x, 0) := by rfl

private lemma isClosedEmbedding_prodMkLeft_zero :
    Topology.IsClosedEmbedding (fun x : ℝ ↦ (x, (0 : ℝ))) :=
  ⟨_root_.isEmbedding_prodMkLeft 0, by
    have hrange : Set.range (fun x : ℝ ↦ (x, (0 : ℝ))) = Set.univ ×ˢ ({0} : Set ℝ) := by
      ext ⟨x, y⟩; simp [eq_comm]
    rw [hrange]
    exact isClosed_univ.prod isClosed_singleton⟩

theorem integrable_slice_of_mem_se2CompactCont {f : (ℝ × ℝ) → ℂ}
    (hf : f ∈ se2CompactContSubmodule) :
    MeasureTheory.Integrable (fun x : ℝ ↦ f (x, 0)) :=
  (hf.1.comp (Continuous.prodMk_left 0)).integrable_of_hasCompactSupport
    (hf.2.comp_isClosedEmbedding isClosedEmbedding_prodMkLeft_zero)

/-- Linear fiducial functional `radonLineFiducial` restricted to `se2CompactContSubrep`. -/
noncomputable def radonLineFiducialLinear : se2CompactContSubrep.toSubmodule →ₗ[ℂ] ℂ where
  toFun f := radonLineFiducial f.1
  map_add' f₁ f₂ := MeasureTheory.integral_add
    (integrable_slice_of_mem_se2CompactCont f₁.2) (integrable_slice_of_mem_se2CompactCont f₂.2)
  map_smul' c f := MeasureTheory.integral_smul c (fun x : ℝ ↦ f.1 (x, 0))

/-- Submodule `L_c(ℝ²)` of measurable bounded compactly supported functions `ℝ × ℝ → ℂ`. -/
def se2CompactBoundedSubmodule : Submodule ℂ ((ℝ × ℝ) → ℂ) where
  carrier := { f | Measurable f ∧ HasCompactSupport f ∧ Bornology.IsBounded (Set.range f) }
  zero_mem' := ⟨measurable_zero, HasCompactSupport.zero,
    Metric.isBounded_iff.mpr ⟨0, fun _ hx _ hy ↦ by simp_all⟩⟩
  add_mem' {a b} ha hb := by
    obtain ⟨Ca, hCa⟩ := Metric.isBounded_iff.mp ha.2.2
    obtain ⟨Cb, hCb⟩ := Metric.isBounded_iff.mp hb.2.2
    refine ⟨ha.1.add hb.1, ha.2.1.add hb.2.1, Metric.isBounded_iff.mpr ⟨Ca + Cb, ?_⟩⟩
    rintro _ ⟨z₁, rfl⟩ _ ⟨z₂, rfl⟩
    calc dist (a z₁ + b z₁) (a z₂ + b z₂)
        ≤ dist (a z₁) (a z₂) + dist (b z₁) (b z₂) := dist_add_add_le _ _ _ _
      _ ≤ Ca + Cb := add_le_add (hCa ⟨z₁, rfl⟩ ⟨z₂, rfl⟩) (hCb ⟨z₁, rfl⟩ ⟨z₂, rfl⟩)
  smul_mem' c {a} ha := by
    obtain ⟨Ca, hCa⟩ := Metric.isBounded_iff.mp ha.2.2
    refine ⟨measurable_const.mul ha.1, ha.2.1.smul_left,
      Metric.isBounded_iff.mpr ⟨‖c‖ * Ca, ?_⟩⟩
    rintro _ ⟨z₁, rfl⟩ _ ⟨z₂, rfl⟩
    calc dist (c * a z₁) (c * a z₂) = ‖c‖ * dist (a z₁) (a z₂) := by
          rw [dist_eq_norm, ← mul_sub, norm_mul, dist_eq_norm]
      _ ≤ ‖c‖ * Ca := mul_le_mul_of_nonneg_left (hCa ⟨z₁, rfl⟩ ⟨z₂, rfl⟩) (norm_nonneg c)

/-- `se2CompactBoundedSubmodule` (`L_c(ℝ²)`) as a `Subrepresentation` of `se2FunRep ℂ ℂ`. -/
noncomputable def se2CompactBoundedSubrep : Subrepresentation (se2FunRep ℂ ℂ) where
  toSubmodule := se2CompactBoundedSubmodule
  apply_mem_toSubmodule g _ hf := by
    refine ⟨hf.1.comp (continuous_se2RealAct g⁻¹).measurable,
      hf.2.1.comp_homeomorph (se2RealHomeomorph g⁻¹), ?_⟩
    exact hf.2.2.subset (Set.range_comp_subset_range (se2RealAct g⁻¹) _)

theorem integrable_slice_of_mem_se2CompactBounded {f : (ℝ × ℝ) → ℂ}
    (hf : f ∈ se2CompactBoundedSubmodule) :
    MeasureTheory.Integrable (fun x : ℝ ↦ f (x, 0)) := by
  have hmeas : Measurable (fun x : ℝ ↦ f (x, 0)) :=
    hf.1.comp (Continuous.prodMk_left 0).measurable
  have hsupp : HasCompactSupport (fun x : ℝ ↦ f (x, 0)) :=
    hf.2.1.comp_isClosedEmbedding isClosedEmbedding_prodMkLeft_zero
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hf.2.2
  refine (MeasureTheory.integrableOn_iff_integrable_of_support_subset (subset_tsupport _)).mp ?_
  exact MeasureTheory.Measure.integrableOn_of_bounded hsupp.isCompact.measure_lt_top.ne
    hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ hC _ ⟨(x, 0), rfl⟩)

/-- Linear fiducial functional `radonLineFiducial` on `L_c(ℝ²)` (`se2CompactBoundedSubrep`). -/
noncomputable def radonLineFiducialBoundedLinear :
    se2CompactBoundedSubrep.toSubmodule →ₗ[ℂ] ℂ where
  toFun f := radonLineFiducial f.1
  map_add' f₁ f₂ := MeasureTheory.integral_add
    (integrable_slice_of_mem_se2CompactBounded f₁.2)
    (integrable_slice_of_mem_se2CompactBounded f₂.2)
  map_smul' c f := MeasureTheory.integral_smul c (fun x : ℝ ↦ f.1 (x, 0))

/-- Covariant transform of `radonLineFiducial` under `TauCeti.EuclideanMotion2D` integrates along
`se2RealAct g (x, 0)`. -/
theorem covariantTransformRep_se2_radonLineFiducial (f : (ℝ × ℝ) → ℂ)
    (g : TauCeti.EuclideanMotion2D) :
    covariantTransformRep (se2FunRep ℂ ℂ) radonLineFiducial f g =
      ∫ x : ℝ, f (se2RealAct g (x, 0)) := by
  simp [covariantTransformRep_apply, radonLineFiducial]

/-- At `g = ⟨Circle.exp (θ + π / 2), Complex.equivRealProd.symm (p • planarUnitNormal θ)⟩`,
`se2RealAct g (x, 0)` traces the Radon line `MeasureTheory.planarRadonLinePoint θ p x`. -/
theorem se2RealAct_radonElement (θ p x : ℝ) :
    se2RealAct
        ⟨Circle.exp (θ + Real.pi / 2),
          Complex.equivRealProd.symm (p • MeasureTheory.planarUnitNormal θ)⟩
        (x, 0) =
      MeasureTheory.planarRadonLinePoint θ p x := by
  ext <;> simp [se2RealAct, TauCeti.EuclideanMotion2D.smul_def,
    MeasureTheory.planarRadonLinePoint_eq, MeasureTheory.planarUnitNormal_eq,
    Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
    Complex.cos_ofReal_re, Complex.sin_ofReal_re] <;> ring

/-- Exact bridge from `TauCeti.EuclideanMotion2D` covariant transform to
`MeasureTheory.planarRadonTransform`. -/
theorem covariantTransformRep_se2_eq_planarRadonTransform (f₀ : (ℝ × ℝ) → ℝ) (θ p : ℝ) :
    covariantTransformRep (se2FunRep ℝ ℝ) (fun u ↦ ∫ x : ℝ, u (x, 0)) f₀
        ⟨Circle.exp (θ + Real.pi / 2),
          Complex.equivRealProd.symm (p • MeasureTheory.planarUnitNormal θ)⟩ =
      MeasureTheory.planarRadonTransform f₀ θ p := by
  simp only [covariantTransformRep_apply, se2FunRep_apply, inv_inv, se2RealAct_radonElement,
    MeasureTheory.planarRadonTransform_apply]

end SE2Radon

/-! ### Examples 14–16: Operator Calculus, Two-Group Berezin Transform, and Numerical Range -/

section OperatorBerezinNumericalRange

/-- Right-composition representation `ρ_op(g) A = A ∘L ρ(g⁻¹)` on `X →L[ℂ] Y`. -/
def opCLMRep {G X Y : Type*} [Group G] [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] (ρ : ContRepresentation ℂ G X) :
    Representation ℂ G (X →L[ℂ] Y) where
  toFun g :=
    { toFun A := A.comp (ρ g⁻¹)
      map_add' _ _ := ContinuousLinearMap.add_comp _ _ _
      map_smul' c A := ContinuousLinearMap.smul_comp c A _ }
  map_one' := by ext A x; simp
  map_mul' g₁ g₂ := by ext A x; simp [mul_inv_rev]

@[simp, grind =]
theorem opCLMRep_apply {G X Y : Type*} [Group G] [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] (ρ : ContRepresentation ℂ G X)
    (g : G) (A : X →L[ℂ] Y) :
    opCLMRep (Y := Y) ρ g A = A.comp (ρ g⁻¹) := by rfl

/-- Fiducial pairing `A ↦ ℓ (A x)` in `StrongDual ℂ (X →L[ℂ] Y)`. -/
noncomputable def opPairingFiducial {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] (x : X) (ℓ : StrongDual ℂ Y) :
    StrongDual ℂ (X →L[ℂ] Y) :=
  ℓ.comp (ContinuousLinearMap.apply ℂ Y x)

@[grind =]
theorem covariantTransformRep_opCLMRep {G X Y : Type*} [Group G] [NormedAddCommGroup X]
    [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (ρ : ContRepresentation ℂ G X) (x : X) (ℓ : StrongDual ℂ Y) (A : X →L[ℂ] Y) (g : G) :
    covariantTransformRep (opCLMRep ρ) (opPairingFiducial x ℓ) A g = ℓ (A (ρ g x)) := by
  simp [covariantTransformRep_apply, opPairingFiducial]

theorem opPairingFiducial_opCLMRep {G X Y : Type*} [Group G] [NormedAddCommGroup X]
    [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (ρ : ContRepresentation ℂ G X) (x : X) (ℓ : StrongDual ℂ Y) (A : X →L[ℂ] Y) (g : G) :
    opPairingFiducial x ℓ (opCLMRep ρ g A) = ℓ (A (ρ g⁻¹ x)) := by rfl

theorem covariantTransformIntertwining_opCLM {G X Y : Type*} [Group G] [NormedAddCommGroup X]
    [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (ρ : ContRepresentation ℂ G X) (x : X) (ℓ : StrongDual ℂ Y) (g : G) (A : X →L[ℂ] Y) :
    covariantTransformIntertwining (opCLMRep ρ) (opPairingFiducial x ℓ).toLinearMap
        (opCLMRep ρ g A) =
      leftRegularRep ℂ G ℂ g
        (covariantTransformIntertwining (opCLMRep ρ) (opPairingFiducial x ℓ).toLinearMap A) :=
  covariantTransformLinear_intertwines (opCLMRep ρ) (opPairingFiducial x ℓ).toLinearMap g A

/-- Two-group Banach Berezin pairing representation on `StrongDual ℂ Y →L[ℂ] X →L[ℂ] ℂ`. -/
noncomputable def berezinPairingRep {G₁ G₂ X Y : Type*} [Group G₁] [Group G₂]
    [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (ρ₁ : ContRepresentation ℂ G₁ X) (ρ₂ : ContRepresentation ℂ G₂ (StrongDual ℂ Y)) :
    Representation ℂ (G₁ × G₂) (StrongDual ℂ Y →L[ℂ] X →L[ℂ] ℂ) where
  toFun g :=
    { toFun B := B.bilinearComp (ρ₂ g.2⁻¹) (ρ₁ g.1⁻¹)
      map_add' _ _ := by ext; simp
      map_smul' _ _ := by ext; simp }
  map_one' := by ext B ℓ x; simp
  map_mul' g₁ g₂ := by ext B ℓ x; simp [mul_inv_rev]

/-- Canonical embedding `(X →L[ℂ] Y) → (StrongDual ℂ Y →L[ℂ] X →L[ℂ] ℂ)`. -/
noncomputable def clmToPairingCLM {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] (A : X →L[ℂ] Y) :
    StrongDual ℂ Y →L[ℂ] X →L[ℂ] ℂ :=
  ContinuousLinearMap.flip ((ContinuousLinearMap.apply ℂ ℂ (E' := Y)).comp A)

theorem covariantTransformRep_berezinPairingRep {G₁ G₂ X Y : Type*} [Group G₁] [Group G₂]
    [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (ρ₁ : ContRepresentation ℂ G₁ X) (ρ₂ : ContRepresentation ℂ G₂ (StrongDual ℂ Y))
    (x : X) (ℓ : StrongDual ℂ Y) (A : X →L[ℂ] Y) (g : G₁ × G₂) :
    covariantTransformRep (berezinPairingRep ρ₁ ρ₂) (fun B ↦ B ℓ x) (clmToPairingCLM A) g =
      (ρ₂ g.2 ℓ) (A (ρ₁ g.1 x)) := by
  simp [covariantTransformRep_apply, berezinPairingRep, clmToPairingCLM]

/-- Two-group Hilbert Berezin representation on `X →L[ℂ] Y` via
`A ↦ (ρ₂ g₂⁻¹).adjoint ∘L A ∘L ρ₁ g₁⁻¹`. -/
noncomputable def berezinHilbertRep {G₁ G₂ X Y : Type*} [Group G₁] [Group G₂]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    (ρ₁ : ContRepresentation ℂ G₁ X) (ρ₂ : ContRepresentation ℂ G₂ Y) :
    Representation ℂ (G₁ × G₂) (X →L[ℂ] Y) where
  toFun g :=
    { toFun A := ((ρ₂ g.2⁻¹).adjoint.comp A).comp (ρ₁ g.1⁻¹)
      map_add' _ _ := by ext; simp
      map_smul' _ _ := by ext; simp }
  map_one' := by ext A x; simp [ContinuousLinearMap.adjoint_one]
  map_mul' g₁ g₂ := by
    ext A x
    simp only [mul_apply_eq_comp, ContinuousLinearMap.coe_comp, Function.comp_apply,
      LinearMap.coe_mk, AddHom.coe_mk, Prod.snd_mul, Prod.fst_mul, mul_inv_rev, map_mul]
    change ContinuousLinearMap.adjoint (ρ₂ g₂.2⁻¹ ∘L ρ₂ g₁.2⁻¹) (A (ρ₁ g₂.1⁻¹ (ρ₁ g₁.1⁻¹ x))) = _
    rw [ContinuousLinearMap.adjoint_comp]
    rfl

theorem covariantTransformRep_berezinHilbertRep {G₁ G₂ X Y : Type*} [Group G₁] [Group G₂]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    (ρ₁ : ContRepresentation ℂ G₁ X) (ρ₂ : ContRepresentation ℂ G₂ Y)
    (x : X) (l : Y) (A : X →L[ℂ] Y) (g : G₁ × G₂) :
    covariantTransformRep (berezinHilbertRep ρ₁ ρ₂) (fun T : X →L[ℂ] Y ↦ ⟪T x, l⟫_ℂ) A g =
      ⟪A (ρ₁ g.1 x), ρ₂ g.2 l⟫_ℂ := by
  simp [covariantTransformRep_apply, berezinHilbertRep, ContinuousLinearMap.adjoint_inner_left]

theorem covariantTransformRep_berezinHilbertRep_left {G₁ G₂ X Y : Type*} [Group G₁] [Group G₂]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    (ρ₁ : ContRepresentation ℂ G₁ X) (ρ₂ : ContRepresentation ℂ G₂ Y)
    (x : X) (l : Y) (A : X →L[ℂ] Y) (g : G₁ × G₂) :
    covariantTransformRep (berezinHilbertRep ρ₁ ρ₂) (fun T : X →L[ℂ] Y ↦ ⟪l, T x⟫_ℂ) A g =
      ⟪ρ₂ g.2 l, A (ρ₁ g.1 x)⟫_ℂ := by
  simp [covariantTransformRep_apply, berezinHilbertRep, ContinuousLinearMap.adjoint_inner_right]

/-- Diagonal Berezin transform of a unitary representation lands in `A.numericalRange`
(`ContinuousLinearMap.numericalRange`). -/
theorem covariantTransformRep_berezin_mem_numericalRange {G X : Type*} [Group G]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    {ρ : ContRepresentation ℂ G X} (hρ : IsUnitaryRep ρ.toRepresentation)
    {x : X} (hx : ‖x‖ = 1) (A : X →L[ℂ] X) (g : G) :
    covariantTransformRep (berezinHilbertRep ρ ρ) (fun T : X →L[ℂ] X ↦ ⟪x, T x⟫_ℂ) A (g, g) ∈
      A.numericalRange := by
  rw [covariantTransformRep_berezinHilbertRep_left]
  exact A.inner_apply_self_mem_numericalRange ((hρ.norm_map g x).trans hx)

/-- Bridge to `PaperLib.Analysis.Matrix.NumericalRange`: diagonal Berezin values of
`M.toEuclideanCLM` lie in `M.numericalRange`. -/
theorem covariantTransformRep_berezin_mem_matrixNumericalRange {G : Type*} [Group G] {n : Type*}
    [Fintype n] [DecidableEq n] {ρ : ContRepresentation ℂ G (EuclideanSpace ℂ n)}
    (hρ : IsUnitaryRep ρ.toRepresentation) {x : EuclideanSpace ℂ n} (hx : ‖x‖ = 1)
    (M : Matrix n n ℂ) (g : G) :
    covariantTransformRep (berezinHilbertRep ρ ρ)
        (fun T : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n ↦ ⟪x, T x⟫_ℂ)
        (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) M) (g, g) ∈
      M.numericalRange := by
  rw [Matrix.mem_numericalRange_iff]
  refine ⟨ρ g x, (hρ.norm_map g x).trans hx, ?_⟩
  rw [covariantTransformRep_berezinHilbertRep_left]
  rfl

/-- Concrete `2 × 2` nilpotent non-normal shift `Matrix.single 0 1 1`. -/
noncomputable def nilpotentShiftMat : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.single 0 1 1

/-- Diagonal unitary phase representation of `Circle` on `EuclideanSpace ℂ (Fin 2)` acting by
`(e^{iθ}, 1)`. -/
noncomputable def circleDiagRep : ContRepresentation ℂ Circle (EuclideanSpace ℂ (Fin 2)) where
  toMonoidHom :=
    { toFun k := Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
        (Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then (k : ℂ) else 1)
      map_one' := by
        ext x i
        fin_cases i <;> simp
      map_mul' k₁ k₂ := by
        ext x i
        fin_cases i <;> simp [Matrix.mulVec_diagonal, mul_assoc] }

private lemma circleDiagRep_apply_ofLp_zero (k : Circle) (x : EuclideanSpace ℂ (Fin 2)) :
    (circleDiagRep k x).ofLp 0 = (k : ℂ) * x.ofLp 0 := by
  change (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
    (Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then (k : ℂ) else 1) x).ofLp 0 = _
  rw [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_diagonal]; simp

private lemma circleDiagRep_apply_ofLp_one (k : Circle) (x : EuclideanSpace ℂ (Fin 2)) :
    (circleDiagRep k x).ofLp 1 = x.ofLp 1 := by
  change (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
    (Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then (k : ℂ) else 1) x).ofLp 1 = _
  rw [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_diagonal]; simp

/-- Concrete numerical-range witness: for the nilpotent shift `nilpotentShiftMat` (`N² = 0`), the
diagonal Berezin covariant transform under `circleDiagRep` traces the boundary circle of radius
`1 / 2` inside `nilpotentShiftMat.numericalRange = Metric.closedBall 0 (1 / 2)`. -/
theorem nilpotentShift_berezin_numericalRange_witness :
    nilpotentShiftMat ^ 2 = 0 ∧
    nilpotentShiftMat.numericalRange = Metric.closedBall (0 : ℂ) (1 / 2) ∧
    (let x₀ : EuclideanSpace ℂ (Fin 2) :=
        ((Real.sqrt 2)⁻¹ : ℝ) • (EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1)
     ‖x₀‖ = 1 ∧
     ∀ k : Circle,
       covariantTransformRep (berezinHilbertRep circleDiagRep circleDiagRep)
           (fun T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) ↦ ⟪x₀, T x₀⟫_ℂ)
           (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) nilpotentShiftMat) (k, k) =
         (1 / 2 : ℂ) * star (k : ℂ) ∧
       covariantTransformRep (berezinHilbertRep circleDiagRep circleDiagRep)
           (fun T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) ↦ ⟪x₀, T x₀⟫_ℂ)
           (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) nilpotentShiftMat) (k, k) ∈
         nilpotentShiftMat.numericalRange) := by
  have hsq : nilpotentShiftMat ^ 2 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [sq, nilpotentShiftMat, Matrix.mul_apply, Fin.sum_univ_two]
  have hnr := Matrix.numericalRange_single_zero_one_fin_two
  let x₀ : EuclideanSpace ℂ (Fin 2) :=
    ((Real.sqrt 2)⁻¹ : ℝ) • (EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1)
  have hx0_sq : ‖x₀‖ ^ 2 = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)), mul_pow,
      inv_pow, Real.sq_sqrt (by norm_num)]
    have hsum : ‖(EuclideanSpace.single 0 (1 : ℂ) : EuclideanSpace ℂ (Fin 2)) +
        EuclideanSpace.single 1 1‖ ^ 2 = 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      simp [EuclideanSpace.single]; norm_num
    rw [hsum]; norm_num
  have hx0 : ‖x₀‖ = 1 := by nlinarith [norm_nonneg x₀]
  have hu : IsUnitaryRep circleDiagRep.toRepresentation := by
    intro k x y
    change ⟪circleDiagRep k x, circleDiagRep k y⟫_ℂ = ⟪x, y⟫_ℂ
    rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two,
      circleDiagRep_apply_ofLp_zero, circleDiagRep_apply_ofLp_one,
      circleDiagRep_apply_ofLp_zero, circleDiagRep_apply_ofLp_one]
    have h0 : ⟪(k : ℂ) * x.ofLp 0, (k : ℂ) * y.ofLp 0⟫_ℂ = ⟪x.ofLp 0, y.ofLp 0⟫_ℂ := by
      simp only [RCLike.inner_apply, map_mul]
      calc (k : ℂ) * y.ofLp 0 * (starRingEnd ℂ (k : ℂ) * starRingEnd ℂ (x.ofLp 0))
          = ((k : ℂ) * starRingEnd ℂ (k : ℂ)) * (y.ofLp 0 * starRingEnd ℂ (x.ofLp 0)) := by
            ring
        _ = 1 * (y.ofLp 0 * starRingEnd ℂ (x.ofLp 0)) := by
            rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Circle.norm_coe]
            norm_num
        _ = y.ofLp 0 * starRingEnd ℂ (x.ofLp 0) := one_mul _
    congr 1
  refine ⟨hsq, hnr, hx0, fun k ↦ ⟨?_, ?_⟩⟩
  · rw [covariantTransformRep_berezinHilbertRep_left]
    have hk0 : (circleDiagRep k x₀).ofLp 0 = ((Real.sqrt 2)⁻¹ : ℝ) * (k : ℂ) := by
      rw [circleDiagRep_apply_ofLp_zero]; simp [x₀, EuclideanSpace.single]; ring
    have hk1 : (circleDiagRep k x₀).ofLp 1 = ((Real.sqrt 2)⁻¹ : ℝ) := by
      rw [circleDiagRep_apply_ofLp_one]; simp [x₀, EuclideanSpace.single]
    have hNx0 : (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) nilpotentShiftMat
        (circleDiagRep k x₀)).ofLp 0 = (circleDiagRep k x₀).ofLp 1 := by
      rw [Matrix.ofLp_toEuclideanCLM]; simp [nilpotentShiftMat, Matrix.mulVec_apply]
    have hNx1 : (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) nilpotentShiftMat
        (circleDiagRep k x₀)).ofLp 1 = 0 := by
      rw [Matrix.ofLp_toEuclideanCLM]; simp [nilpotentShiftMat, Matrix.mulVec_apply]
    rw [PiLp.inner_apply, Fin.sum_univ_two, hNx0, hNx1, hk0, hk1]
    simp only [RCLike.inner_apply, zero_mul, add_zero, Complex.star_def, map_mul,
      Complex.conj_ofReal]
    have hhalf : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
      rw [← Complex.ofReal_mul, ← mul_inv, ← sq, Real.sq_sqrt (by norm_num)]; norm_num
    calc (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * starRingEnd ℂ (k : ℂ))
        = ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) *
            starRingEnd ℂ (k : ℂ) := (mul_assoc _ _ _).symm
      _ = (1 / 2 : ℂ) * star (k : ℂ) := by rw [hhalf, Complex.star_def]
  · exact covariantTransformRep_berezin_mem_matrixNumericalRange hu hx0 nilpotentShiftMat k

end OperatorBerezinNumericalRange
end Papers.arxiv_1011_3947
