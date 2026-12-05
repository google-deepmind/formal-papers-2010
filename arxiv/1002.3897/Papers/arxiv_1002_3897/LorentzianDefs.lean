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

public import PaperLib.Geometry.Lorentzian.ProductSpacetime
public import PaperLib.Geometry.PseudoRiemannian.VolumeDensity
public import Papers.arxiv_1002_3897.Defs

import TauCeti.Geometry.Manifold.IsManifold.Basic

/-!
# Spacelike Hypersurfaces and Lorentzian Mean Curvature in `ℍⁿ ×₁ ℝ`

This module defines the Lorentzian product metric `ds² - dt²` on `UpperHalfSpace E × ℝ`, the
pseudo-Riemannian gradient `pseudoGradient` and its Lorentzian specialization `lorentzGradient`,
spacelike hypersurface immersions `IsSpacelikeHypersurface`, unit timelike normal extensions
`IsUnitTimelikeNormalAt`, intrinsic Weingarten mean curvature `lorentzianMeanCurvature`, and the
Lorentzian level-set divergence equation `(3.1)`. It also proves that a
nonvanishing level-set gradient along a spacelike hypersurface is automatically timelike and
determines the unit timelike normal uniquely up to sign.

## Main declarations

* `Papers.«arxiv-1002.3897».lorentzProductMetric`: Lorentzian product metric `ds² - dt²` on
  `UpperHalfSpace E × ℝ`.
* `Papers.«arxiv-1002.3897».pseudoGradient`, `Papers.«arxiv-1002.3897».lorentzGradient`:
  pseudo-Riemannian and Lorentzian gradients.
* `Papers.«arxiv-1002.3897».IsSpacelikeHypersurface`: smooth codimension-one immersion whose
  induced metric from `lorentzProductMetric` is Riemannian (positive definite).
* `Papers.«arxiv-1002.3897».IsUnitTimelikeNormalAt`: unit timelike normal extension to `φ` at `p`.
* `Papers.«arxiv-1002.3897».lorentzianMeanCurvature`: intrinsic Lorentzian mean curvature via
  the metric trace of the Weingarten form.
* `Papers.«arxiv-1002.3897».mul_lorentzianMeanCurvature_eq_neg_divVec`: equation `(3.1)`,
  `n * H = -div_L(∇^L f / √(-g(∇^L f, ∇^L f)))`.
* `Papers.«arxiv-1002.3897».lorentzGradient_timelike_of_spacelike`: any nonvanishing level-set
  gradient along a spacelike hypersurface is strictly timelike.
* `Papers.«arxiv-1002.3897».lorentzianMeanCurvature_eq_or_neg_of_isUnitTimelikeNormalAt`: sign
  relation for arbitrary unit timelike normal extensions along a spacelike hypersurface.

## Source correspondence

* `arXiv:1002.3897v1`, Section 3 (lines 260–279): Lorentzian product metric `ds² - dt²`,
  spacelike hypersurfaces, timelike gradient `⟨∇f, ∇f⟩ < 0`, equation `(3.1)`.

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

section LorentzianMeanCurvature

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The **Lorentzian product metric** `ds² - dt²` on `UpperHalfSpace E × ℝ`, constructed via
`TauCeti.Manifold.lorentzProdMetric` from the analytic hyperbolic metric on `UpperHalfSpace E`. -/
def lorentzProductMetric :
    Manifold.ContMDiffNondegenerateMetric
      (I := 𝓘(ℝ, WithLp 2 (E × ℝ)).prod 𝓘(ℝ, ℝ)) (M := UpperHalfSpace E × ℝ) :=
  Manifold.lorentzProdMetric (Bundle.ContMDiffRiemannianMetric.ofLE
    (UpperHalfSpace.riemannianMetric (E := E)) le_top)

omit [FiniteDimensional ℝ E] in
/-- Evaluation of `lorentzProductMetric` on tangent vectors at `q : UpperHalfSpace E × ℝ`. -/
@[simp]
theorem lorentzProductMetric_apply (q : UpperHalfSpace E × ℝ)
    (v w : TangentSpace (𝓘(ℝ, WithLp 2 (E × ℝ)).prod 𝓘(ℝ, ℝ)) q) :
    lorentzProductMetric q v w =
      inner ℝ (Manifold.tangentSpaceProdEquiv q v).1 (Manifold.tangentSpaceProdEquiv q w).1 -
        NormedSpace.fromTangentSpace q.2 (Manifold.tangentSpaceProdEquiv q v).2 *
          NormedSpace.fromTangentSpace q.2 (Manifold.tangentSpaceProdEquiv q w).2 := by
  rw [lorentzProductMetric, Manifold.lorentzProdMetric_apply,
    Bundle.ContMDiffRiemannianMetric.ofLE_inner, riemannianMetric_inner, inner_def]

/-- `lorentzProductMetric` has Lorentzian signature `(dim ℍⁿ, 1)` everywhere on
`UpperHalfSpace E × ℝ`. -/
theorem isLorentzianMetric_lorentzProductMetric :
    Manifold.IsLorentzianMetric (Module.finrank ℝ (WithLp 2 (E × ℝ)))
      (lorentzProductMetric (E := E)) :=
  Manifold.isLorentzianMetric_lorentzProdMetric _

/-- The **pseudo-Riemannian gradient** `∇^g f` of a scalar function `f` with respect to a smooth
nondegenerate metric `g`, obtained by raising the differential `mvfderiv I f` via `g.sharp`. -/
def pseudoGradient
    {E_N : Type*} [NormedAddCommGroup E_N] [NormedSpace ℝ E_N] [FiniteDimensional ℝ E_N]
    {H_N : Type*} [TopologicalSpace H_N] {I_N : ModelWithCorners ℝ E_N H_N}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H_N N] [IsManifold I_N ∞ N]
    (g : Manifold.ContMDiffNondegenerateMetric (I := I_N) (M := N))
    (f : N → ℝ) (y : N) : TangentSpace I_N y :=
  g.sharp y (mvfderiv I_N f y).toLinearMap

/-- Defining pairing property of `pseudoGradient`: `g(∇^g f(y), v) = df_y(v)`. -/
@[simp, grind =]
theorem apply_pseudoGradient
    {E_N : Type*} [NormedAddCommGroup E_N] [NormedSpace ℝ E_N] [FiniteDimensional ℝ E_N]
    {H_N : Type*} [TopologicalSpace H_N] {I_N : ModelWithCorners ℝ E_N H_N}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H_N N] [IsManifold I_N ∞ N]
    (g : Manifold.ContMDiffNondegenerateMetric (I := I_N) (M := N))
    (f : N → ℝ) (y : N) (v : TangentSpace I_N y) :
    g y (pseudoGradient g f y) v = mvfderiv I_N f y v :=
  g.apply_sharp_apply y (mvfderiv I_N f y).toLinearMap v

/-- Symmetric pairing property of `pseudoGradient`: `g(v, ∇^g f(y)) = df_y(v)`. -/
@[simp]
theorem apply_pseudoGradient_right
    {E_N : Type*} [NormedAddCommGroup E_N] [NormedSpace ℝ E_N] [FiniteDimensional ℝ E_N]
    {H_N : Type*} [TopologicalSpace H_N] {I_N : ModelWithCorners ℝ E_N H_N}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H_N N] [IsManifold I_N ∞ N]
    (g : Manifold.ContMDiffNondegenerateMetric (I := I_N) (M := N))
    (f : N → ℝ) (y : N) (v : TangentSpace I_N y) :
    g y v (pseudoGradient g f y) = mvfderiv I_N f y v := by
  rw [g.apply_comm, apply_pseudoGradient]

/-- Specialization of `pseudoGradient` to `lorentzProductMetric` on `UpperHalfSpace E × ℝ`. -/
abbrev lorentzGradient (f : UpperHalfSpace E × ℝ → ℝ) (q : UpperHalfSpace E × ℝ) :
    TangentSpace (𝓘(ℝ, WithLp 2 (E × ℝ)).prod 𝓘(ℝ, ℝ)) q :=
  pseudoGradient lorentzProductMetric f q

/-- Differentiability of `pseudoGradient g f` at a point where `f` is `C²`. -/
theorem mdifferentiableAt_pseudoGradient
    {E_N : Type*} [NormedAddCommGroup E_N] [NormedSpace ℝ E_N] [FiniteDimensional ℝ E_N]
    {H_N : Type*} [TopologicalSpace H_N] {I_N : ModelWithCorners ℝ E_N H_N}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H_N N] [IsManifold I_N ∞ N]
    (g : Manifold.ContMDiffNondegenerateMetric (I := I_N) (M := N))
    {f : N → ℝ} {y : N} (hf : ContMDiffAt I_N 𝓘(ℝ) 2 f y) :
    MDiffAt (T% (pseudoGradient g f)) y := by
  classical
  let e := trivializationAt E_N (TangentSpace I_N) y
  have hy_base : y ∈ e.baseSet := mem_baseSet_trivializationAt E_N (TangentSpace I_N) y
  have hcovec : ContMDiffAt I_N (I_N.prod 𝓘(ℝ, E_N →L[ℝ] ℝ)) 1
      (fun z ↦ TotalSpace.mk' (E_N →L[ℝ] ℝ)
        (E := fun z : N ↦ TangentSpace I_N z →L[ℝ] ℝ) z (mvfderiv I_N f z)) y := by
    let _ : IsManifold I_N (1 + 1) N := IsManifold.of_le (n := ∞) (by simp)
    have hf11 : ContMDiffAt I_N 𝓘(ℝ) (1 + 1) f y := by simpa only [one_add_one_eq_two] using hf
    have hmf : ContMDiffAt I_N 𝓘(ℝ, E_N →L[ℝ] ℝ) 1
        (inTangentCoordinates I_N 𝓘(ℝ, ℝ) id f (mfderiv% f) y) y := hf11.mfderiv_const le_rfl
    rw [contMDiffAt_section_iff]
    refine hmf.congr_of_eventuallyEq ?_
    filter_upwards [e.open_baseSet.mem_nhds hy_base] with z hz
    ext v
    have hz_baseR : f z ∈ (trivializationAt ℝ (TangentSpace 𝓘(ℝ, ℝ)) (f y)).baseSet := by
      simp
    simp only [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
      inTangentCoordinates, id_eq, Function.comp_apply, ContinuousLinearMap.coe_comp,
      Trivialization.continuousLinearMapAt_apply, Trivialization.linearMapAt_apply,
      Trivial.fiberBundle_trivializationAt', Trivial.trivialization_baseSet, mem_univ,
      hz_baseR, ite_true, Trivial.trivialization_apply,
      trivializationAt_model_space_apply]
    rfl
  exact (g.contMDiffAt_sharp (by simp) hcovec).mdifferentiableAt one_ne_zero

/-- Leibniz rule for `divVec` under scalar multiplication by a differentiable function `s`:
`divVec cov (s • X) x = s x * divVec cov X x + mvfderiv I s x (X x)`. -/
theorem divVec_smul_function
    {E_N : Type*} [NormedAddCommGroup E_N] [NormedSpace ℝ E_N] [FiniteDimensional ℝ E_N]
    {H_N : Type*} [TopologicalSpace H_N] {I_N : ModelWithCorners ℝ E_N H_N}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H_N N] [IsManifold I_N ∞ N]
    (cov : CovariantDerivative I_N E_N (fun y : N ↦ TangentSpace I_N y))
    (s : N → ℝ) (X : Π y : N, TangentSpace I_N y) (y : N)
    (hs : MDiffAt s y) (hX : MDiffAt (T% X) y) :
    Manifold.divVec cov (s • X) y = s y * Manifold.divVec cov X y + mvfderiv I_N s y (X y) := by
  have h := cov.isCovariantDerivativeOnUniv.leibniz hX hs
  rw [Manifold.divVec_def, h, ContinuousLinearMap.toLinearMap_add,
    ContinuousLinearMap.toLinearMap_smul, map_add, map_smul]
  have h_smulRight :
      ((d% s y).smulRight (X y)).toLinearMap = (d% s y).toLinearMap.smulRight (X y) := by
    ext v
    simp only [ContinuousLinearMap.smulRight_apply, LinearMap.smulRight_apply,
      ContinuousLinearMap.coe_coe]
  rw [h_smulRight, LinearMap.trace_smulRight, smul_eq_mul, ← Manifold.divVec_def]
  rfl

/-- A smooth map `φ : M → UpperHalfSpace E × ℝ` is a **spacelike hypersurface immersion** in the
Lorentzian product `(UpperHalfSpace E × ℝ, ds² - dt²)` if `φ` is a `C^∞` codimension-one immersion
whose induced metric `v ↦ g(dφ(v), dφ(v))` is strictly positive definite on every nonzero tangent
vector of `M` (matching Section 3, lines 260–265 of `arXiv:1002.3897v1`). -/
structure IsSpacelikeHypersurface
    {E_M : Type*} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M]
    {H_M : Type*} [TopologicalSpace H_M] (I_M : ModelWithCorners ℝ E_M H_M)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H_M M]
    (φ : M → UpperHalfSpace E × ℝ) : Prop where
  /-- `φ` is a `C^∞` immersion. -/
  isImmersion : IsImmersion I_M (𝓘(ℝ, WithLp 2 (E × ℝ)).prod 𝓘(ℝ, ℝ)) ∞ φ
  /-- `M` has dimension `n = dim ℍⁿ` (codimension-one in `ℍⁿ × ℝ`). -/
  finrank_eq : Module.finrank ℝ E_M = Module.finrank ℝ (WithLp 2 (E × ℝ))
  /-- Every nonzero tangent vector pushes forward to a spacelike vector in `ℍⁿ ×₁ ℝ`. -/
  spacelike : ∀ (p : M) (v : TangentSpace I_M p), v ≠ 0 →
    0 < lorentzProductMetric (φ p)
      (mfderiv I_M (𝓘(ℝ, WithLp 2 (E × ℝ)).prod 𝓘(ℝ, ℝ)) φ p v)
      (mfderiv I_M (𝓘(ℝ, WithLp 2 (E × ℝ)).prod 𝓘(ℝ, ℝ)) φ p v)

/-- The **induced Riemannian inner product** on `T_p M` pulled back from `lorentzProductMetric`
along a spacelike hypersurface immersion `φ`. -/
def inducedSpacelikeInner
    {E_M : Type*} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M]
    {H_M : Type*} [TopologicalSpace H_M] {I_M : ModelWithCorners ℝ E_M H_M}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H_M M]
    {φ : M → UpperHalfSpace E × ℝ} (_hφ : IsSpacelikeHypersurface I_M φ) (p : M) :
    LinearMap.BilinForm ℝ (TangentSpace I_M p) :=
  LinearMap.mk₂ ℝ
    (fun u v ↦ lorentzProductMetric (φ p)
      (mfderiv I_M (𝓘(ℝ, WithLp 2 (E × ℝ)).prod 𝓘(ℝ, ℝ)) φ p u)
      (mfderiv I_M (𝓘(ℝ, WithLp 2 (E × ℝ)).prod 𝓘(ℝ, ℝ)) φ p v))
    (fun u₁ u₂ v ↦ by rw [map_add, map_add, add_apply])
    (fun c u v ↦ by rw [map_smul, map_smul, smul_apply, smul_eq_mul])
    (fun u v₁ v₂ ↦ by rw [map_add, map_add])
    (fun c u v ↦ by rw [map_smul, map_smul, smul_eq_mul])

omit [FiniteDimensional ℝ E] in
/-- Pointwise evaluation of `inducedSpacelikeInner`. -/
@[simp]
theorem inducedSpacelikeInner_apply
    {E_M : Type*} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M]
    {H_M : Type*} [TopologicalSpace H_M] {I_M : ModelWithCorners ℝ E_M H_M}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H_M M]
    {φ : M → UpperHalfSpace E × ℝ} (hφ : IsSpacelikeHypersurface I_M φ) (p : M)
    (u v : TangentSpace I_M p) :
    inducedSpacelikeInner hφ p u v =
      lorentzProductMetric (φ p)
        (mfderiv I_M (𝓘(ℝ, WithLp 2 (E × ℝ)).prod 𝓘(ℝ, ℝ)) φ p u)
        (mfderiv I_M (𝓘(ℝ, WithLp 2 (E × ℝ)).prod 𝓘(ℝ, ℝ)) φ p v) := by
  rfl

private theorem exists_orthonormal_basis_of_core
    {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (core : InnerProductSpace.Core ℝ V) :
    ∃ b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ V,
      ∀ i j, core.inner (b i) (b j) = if i = j then 1 else 0 := by
  let ngrp : NormedAddCommGroup V :=
    @InnerProductSpace.Core.toNormedAddCommGroup ℝ V _ _ _ core
  let ips : InnerProductSpace ℝ V :=
    InnerProductSpace.ofCore core.toCore
  let b₀ : OrthonormalBasis (Fin (Module.finrank ℝ V)) ℝ V := stdOrthonormalBasis ℝ V
  refine ⟨b₀.toBasis, fun i j ↦ ?_⟩
  change inner ℝ (b₀ i) (b₀ j) = if i = j then 1 else 0
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim,
      real_inner_self_eq_norm_sq, b₀.orthonormal.1 i, one_pow]
  · rw [ite_eq_right_iff.mpr fun h ↦ (hij h).elim, b₀.orthonormal.2 hij]

omit [FiniteDimensional ℝ E] in
/-- Existence of a `g`-orthonormal basis of `T_p M` for any spacelike hypersurface immersion. -/
theorem exists_orthonormal_basis_of_spacelike
    {E_M : Type*} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M] [FiniteDimensional ℝ E_M]
    {H_M : Type*} [TopologicalSpace H_M] {I_M : ModelWithCorners ℝ E_M H_M}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H_M M]
    {φ : M → UpperHalfSpace E × ℝ} (hφ : IsSpacelikeHypersurface I_M φ) (p : M) :
    ∃ b : Module.Basis (Fin (Module.finrank ℝ E_M)) ℝ (TangentSpace I_M p),
      ∀ i j, lorentzProductMetric (φ p)
        (mfderiv I_M (𝓘(ℝ, WithLp 2 (E × ℝ)).prod 𝓘(ℝ, ℝ)) φ p (b i))
        (mfderiv I_M (𝓘(ℝ, WithLp 2 (E × ℝ)).prod 𝓘(ℝ, ℝ)) φ p (b j)) =
        if i = j then 1 else 0 := by
  let core : InnerProductSpace.Core ℝ (TangentSpace I_M p) :=
    { inner := fun u v ↦ inducedSpacelikeInner hφ p u v
      conj_inner_symm := fun u v ↦ by
        rw [starRingEnd_apply, star_trivial, inducedSpacelikeInner_apply,
          inducedSpacelikeInner_apply, lorentzProductMetric.apply_comm]
      re_inner_nonneg := fun u ↦ by
        rw [RCLike.re_to_real]
        by_cases hu : u = 0
        · subst hu
          change 0 ≤ lorentzProductMetric (φ p)
            (mfderiv I_M (𝓘(ℝ, WithLp 2 (E × ℝ)).prod 𝓘(ℝ, ℝ)) φ p 0)
            (mfderiv I_M (𝓘(ℝ, WithLp 2 (E × ℝ)).prod 𝓘(ℝ, ℝ)) φ p 0)
          rw [map_zero, map_zero]
        · exact (hφ.spacelike p u hu).le
      definite := fun u hu ↦ by
        by_contra hne
        exact (hφ.spacelike p u hne).ne' hu
      add_left := fun u₁ u₂ v ↦ LinearMap.map_add₂ _ u₁ u₂ v
      smul_left := fun u v c ↦ by
        rw [starRingEnd_apply, star_trivial]
        exact LinearMap.map_smul₂ _ c u v }
  obtain ⟨b, hb⟩ := exists_orthonormal_basis_of_core core
  have hfin : Module.finrank ℝ (TangentSpace I_M p) = Module.finrank ℝ E_M :=
    TauCeti.finrank_tangentSpace p
  refine ⟨b.reindex (finCongr hfin), fun i j ↦ ?_⟩
  have hbij : inducedSpacelikeInner hφ p
      (b ((finCongr hfin).symm i)) (b ((finCongr hfin).symm j)) =
      if (finCongr hfin).symm i = (finCongr hfin).symm j then 1 else 0 :=
    hb ((finCongr hfin).symm i) ((finCongr hfin).symm j)
  rw [Module.Basis.reindex_apply, Module.Basis.reindex_apply,
    ← inducedSpacelikeInner_apply hφ p, hbij]
  simp only [EmbeddingLike.apply_eq_iff_eq]

/-- A vector field `N` on `UpperHalfSpace E × ℝ` is a **unit timelike normal extension** to `φ`
at `p : M` if `N` is differentiable at `φ p`, `g(N, N) = -1` at `φ p`, and `N (φ p)` is
`g`-orthogonal to `dφ_p(T_p M)`. -/
structure IsUnitTimelikeNormalAt
    {E_M : Type*} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M]
    {H_M : Type*} [TopologicalSpace H_M] (I_M : ModelWithCorners ℝ E_M H_M)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H_M M]
    (φ : M → UpperHalfSpace E × ℝ) (p : M)
    (N : Π q : UpperHalfSpace E × ℝ,
      TangentSpace (𝓘(ℝ, WithLp 2 (E × ℝ)).prod 𝓘(ℝ, ℝ)) q) : Prop where
  /-- `N` is differentiable at `φ p`. -/
  mdiffAt : MDifferentiableAt (𝓘(ℝ, WithLp 2 (E × ℝ)).prod 𝓘(ℝ, ℝ))
    (𝓘(ℝ, WithLp 2 (E × ℝ)).prod 𝓘(ℝ, ℝ)).tangent
    (fun q ↦ (⟨q, N q⟩ : TangentBundle (𝓘(ℝ, WithLp 2 (E × ℝ)).prod 𝓘(ℝ, ℝ))
      (UpperHalfSpace E × ℝ))) (φ p)
  /-- `N` has unit timelike Lorentzian norm `g(N, N) = -1` at `φ p`. -/
  unit_timelike : lorentzProductMetric (φ p) (N (φ p)) (N (φ p)) = -1
  /-- `N(φ p)` is Lorentz-orthogonal to `range (dφ_p)`. -/
  ortho_tangent : ∀ v : TangentSpace I_M p,
    lorentzProductMetric (φ p) (N (φ p))
      (mfderiv I_M (𝓘(ℝ, WithLp 2 (E × ℝ)).prod 𝓘(ℝ, ℝ)) φ p v) = 0

/-- **Intrinsic Lorentzian mean curvature** of a spacelike hypersurface `φ : M → ℍⁿ ×₁ ℝ` at `p`
with respect to a unit timelike normal field `N`, defined intrinsically via the Weingarten trace
`H = (1 / n) * tr_{g|_M}((u, v) ↦ g(∇^L_{dφ(u)} N, dφ(v)))` (matching Seo's convention
`N = -∇^L f / |∇^L f|`, `n H = -div_L(∇^L f / |∇^L f|)` in equation `(3.1)`). -/
def lorentzianMeanCurvature
    {E_M : Type*} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M] [FiniteDimensional ℝ E_M]
    {H_M : Type*} [TopologicalSpace H_M] {I_M : ModelWithCorners ℝ E_M H_M}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H_M M]
    {φ : M → UpperHalfSpace E × ℝ} (hφ : IsSpacelikeHypersurface I_M φ) (p : M)
    (N : Π q : UpperHalfSpace E × ℝ,
      TangentSpace (𝓘(ℝ, WithLp 2 (E × ℝ)).prod 𝓘(ℝ, ℝ)) q) : ℝ :=
  let gM := inducedSpacelikeInner hφ p
  have hnd : gM.Nondegenerate := by
    refine ⟨fun u hu ↦ ?_, fun u hu ↦ ?_⟩
    · by_contra hne
      exact (hφ.spacelike p u hne).ne' (hu u)
    · by_contra hne
      exact (hφ.spacelike p u hne).ne' (hu u)
  let W : LinearMap.BilinForm ℝ (TangentSpace I_M p) :=
    LinearMap.mk₂ ℝ
      (fun u v ↦ lorentzProductMetric (φ p)
        (lorentzProductMetric.leviCivitaConnection N (φ p)
          (mfderiv I_M (𝓘(ℝ, WithLp 2 (E × ℝ)).prod 𝓘(ℝ, ℝ)) φ p u))
        (mfderiv I_M (𝓘(ℝ, WithLp 2 (E × ℝ)).prod 𝓘(ℝ, ℝ)) φ p v))
      (fun u₁ u₂ v ↦ by rw [map_add, map_add, map_add, add_apply])
      (fun c u v ↦ by
        rw [map_smul, map_smul, map_smul, smul_apply, smul_eq_mul])
      (fun u v₁ v₂ ↦ by rw [map_add, map_add])
      (fun c u v ↦ by rw [map_smul, map_smul, smul_eq_mul])
  (gM.metricTrace hnd W) / (Module.finrank ℝ E_M : ℝ)

/-- Orthonormal-basis trace formula for `lorentzianMeanCurvature`: in any induced-metric
orthonormal basis `b` of `T_p M`, `n * H = ∑_i g(∇^L_{dφ(b_i)} N, dφ(b_i))`. -/
theorem finrank_mul_lorentzianMeanCurvature_eq_sum
    {E_M : Type*} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M] [FiniteDimensional ℝ E_M]
    {H_M : Type*} [TopologicalSpace H_M] {I_M : ModelWithCorners ℝ E_M H_M}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H_M M]
    {φ : M → UpperHalfSpace E × ℝ} (hφ : IsSpacelikeHypersurface I_M φ) (p : M)
    (hd : 1 ≤ Module.finrank ℝ E_M)
    (N : Π q : UpperHalfSpace E × ℝ,
      TangentSpace (𝓘(ℝ, WithLp 2 (E × ℝ)).prod 𝓘(ℝ, ℝ)) q)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (TangentSpace I_M p))
    (hb : ∀ i j, lorentzProductMetric (φ p)
      (mfderiv I_M (𝓘(ℝ, WithLp 2 (E × ℝ)).prod 𝓘(ℝ, ℝ)) φ p (b i))
      (mfderiv I_M (𝓘(ℝ, WithLp 2 (E × ℝ)).prod 𝓘(ℝ, ℝ)) φ p (b j)) =
      if i = j then 1 else 0) :
    (Module.finrank ℝ E_M : ℝ) * lorentzianMeanCurvature hφ p N =
      ∑ i, lorentzProductMetric (φ p)
        (lorentzProductMetric.leviCivitaConnection N (φ p)
          (mfderiv I_M (𝓘(ℝ, WithLp 2 (E × ℝ)).prod 𝓘(ℝ, ℝ)) φ p (b i)))
        (mfderiv I_M (𝓘(ℝ, WithLp 2 (E × ℝ)).prod 𝓘(ℝ, ℝ)) φ p (b i)) := by
  have hd_ne : (Module.finrank ℝ E_M : ℝ) ≠ 0 := by positivity
  rw [lorentzianMeanCurvature, mul_div_cancel₀ _ hd_ne]
  exact (LinearMap.BilinForm.metricTrace_eq_sum_pseudoOrthonormal _ _ _ b (fun _ ↦ (1 : ℝ))
    (fun _ ↦ one_pow 2) hb).trans (Finset.sum_congr rfl fun i _ ↦ one_mul _)

/-- Extending an induced-metric orthonormal basis `b` of `T_p M` by a unit timelike normal `ν`
produces a pseudo-orthonormal basis of `T_{φ p}(ℍⁿ ×₁ ℝ)` indexed by `Option ι` with signature
weights `some i ↦ +1`, `none ↦ -1`. -/
private theorem exists_pseudoOrthonormal_basis_option
    {E_M : Type*} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M]
    {H_M : Type*} [TopologicalSpace H_M] {I_M : ModelWithCorners ℝ E_M H_M}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H_M M]
    {φ : M → UpperHalfSpace E × ℝ} (hφ : IsSpacelikeHypersurface I_M φ) (p : M)
    {ι : Type*} [Finite ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (TangentSpace I_M p))
    (hb : ∀ i j, lorentzProductMetric (φ p)
      (mfderiv I_M (𝓘(ℝ, WithLp 2 (E × ℝ)).prod 𝓘(ℝ, ℝ)) φ p (b i))
      (mfderiv I_M (𝓘(ℝ, WithLp 2 (E × ℝ)).prod 𝓘(ℝ, ℝ)) φ p (b j)) =
      if i = j then 1 else 0)
    {ν : TangentSpace (𝓘(ℝ, WithLp 2 (E × ℝ)).prod 𝓘(ℝ, ℝ)) (φ p)}
    (hν_unit : lorentzProductMetric (φ p) ν ν = -1)
    (hν_orth : ∀ v : TangentSpace I_M p,
      lorentzProductMetric (φ p) ν
        (mfderiv I_M (𝓘(ℝ, WithLp 2 (E × ℝ)).prod 𝓘(ℝ, ℝ)) φ p v) = 0) :
    ∃ B : Module.Basis (Option ι) ℝ
        (TangentSpace (𝓘(ℝ, WithLp 2 (E × ℝ)).prod 𝓘(ℝ, ℝ)) (φ p)),
      (∀ i, B (some i) = mfderiv I_M (𝓘(ℝ, WithLp 2 (E × ℝ)).prod 𝓘(ℝ, ℝ)) φ p (b i)) ∧
      B none = ν ∧
      ∀ o₁ o₂ : Option ι, lorentzProductMetric (φ p) (B o₁) (B o₂) =
        if o₁ = o₂ then Option.elim o₁ (-1) (fun _ ↦ 1) else 0 := by
  let _ : Fintype ι := Fintype.ofFinite ι
  let fam : Option ι → TangentSpace (𝓘(ℝ, WithLp 2 (E × ℝ)).prod 𝓘(ℝ, ℝ)) (φ p) :=
    fun o ↦ match o with
      | some i => mfderiv I_M (𝓘(ℝ, WithLp 2 (E × ℝ)).prod 𝓘(ℝ, ℝ)) φ p (b i)
      | none => ν
  let ε : Option ι → ℝ := fun o ↦ Option.elim o (-1) (fun _ ↦ 1)
  have hpair : ∀ o₁ o₂ : Option ι, lorentzProductMetric (φ p) (fam o₁) (fam o₂) =
      if o₁ = o₂ then ε o₁ else 0 := by
    intro o₁ o₂
    cases o₁ with
    | none =>
      cases o₂ with
      | none => simp [fam, ε, hν_unit]
      | some j => simp [fam, hν_orth (b j)]
    | some i =>
      cases o₂ with
      | none =>
        simp only [reduceCtorEq, ↓reduceIte, fam]
        rw [lorentzProductMetric.apply_comm]
        exact hν_orth (b i)
      | some j =>
        simp only [Option.some.injEq, fam, ε, Option.elim_some]
        exact hb i j
  have hli : LinearIndependent ℝ fam := by
    rw [Fintype.linearIndependent_iff]
    intro a ha o
    have htest : ∑ o' : Option ι, a o' * lorentzProductMetric (φ p) (fam o') (fam o) = 0 := by
      have h0 := congrArg (fun w ↦ lorentzProductMetric (φ p) w (fam o)) ha
      simpa only [map_sum, map_smul, sum_apply, smul_apply, map_zero, zero_apply,
        smul_eq_mul] using h0
    have hsum : ∑ o' : Option ι, a o' * lorentzProductMetric (φ p) (fam o') (fam o) =
        a o * ε o := by
      rw [Finset.sum_eq_single o]
      · rw [hpair o o, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
      · intro o' _ ho'
        rw [hpair o' o, ite_eq_right_iff.mpr fun h ↦ (ho' h).elim, mul_zero]
      · intro ho; exact (ho (Finset.mem_univ o)).elim
    rw [hsum] at htest
    have hε_ne : ε o ≠ 0 := by cases o <;> simp [ε]
    exact (mul_eq_zero.mp htest).resolve_right hε_ne
  have hcard : Fintype.card (Option ι) =
      Module.finrank ℝ (TangentSpace (𝓘(ℝ, WithLp 2 (E × ℝ)).prod 𝓘(ℝ, ℝ)) (φ p)) := by
    rw [Fintype.card_option, ← Module.finrank_eq_card_basis b,
      TauCeti.finrank_tangentSpace, TauCeti.finrank_tangentSpace,
      Module.finrank_prod, Module.finrank_self, hφ.finrank_eq]
  let B := basisOfLinearIndependentOfCardEqFinrank hli hcard
  refine ⟨B, fun i ↦ by simp [B, fam], by simp [B, fam], fun o₁ o₂ ↦ ?_⟩
  simp only [B, coe_basisOfLinearIndependentOfCardEqFinrank]
  exact hpair o₁ o₂

/-- **Lorentzian level-set mean curvature equation** (equation `(3.1)`).
Let `φ : M → UpperHalfSpace E × ℝ` be a spacelike hypersurface immersion (`dim M ≥ 1`) and let
`f : UpperHalfSpace E × ℝ → ℝ` be `C²` on an open set `U` containing `φ p` with `f ∘ φ = 0` near
`p` and timelike Lorentzian gradient `g(∇^L f, ∇^L f) < 0` at `φ p`. Setting
`Z(y) = (√(-g(∇^L f(y), ∇^L f(y))))⁻¹ • ∇^L f(y)` and orienting `M` by the unit timelike normal
`N = -Z`, we have
`n * H(p) = -div_L(Z)(φ p)`. -/
theorem mul_lorentzianMeanCurvature_eq_neg_divVec
    {E_M : Type*} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M] [FiniteDimensional ℝ E_M]
    {H_M : Type*} [TopologicalSpace H_M] {I_M : ModelWithCorners ℝ E_M H_M}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H_M M]
    {φ : M → UpperHalfSpace E × ℝ} (hφ : IsSpacelikeHypersurface I_M φ)
    (hd : 1 ≤ Module.finrank ℝ E_M)
    {f : UpperHalfSpace E × ℝ → ℝ} {p : M} {U : Set (UpperHalfSpace E × ℝ)}
    (hU : IsOpen U) (hpU : φ p ∈ U)
    (hf : ContMDiffOn (𝓘(ℝ, WithLp 2 (E × ℝ)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) 2 f U)
    (hlevel : (f ∘ φ) =ᶠ[𝓝 p] 0)
    (htimelike : lorentzProductMetric (φ p)
      (lorentzGradient f (φ p)) (lorentzGradient f (φ p)) < 0) :
    let Z : Π q : UpperHalfSpace E × ℝ,
        TangentSpace (𝓘(ℝ, WithLp 2 (E × ℝ)).prod 𝓘(ℝ, ℝ)) q :=
      fun q ↦ (Real.sqrt (-lorentzProductMetric q
        (lorentzGradient f q) (lorentzGradient f q)))⁻¹ • lorentzGradient f q
    (Module.finrank ℝ E_M : ℝ) * lorentzianMeanCurvature hφ p (-Z) =
      -Manifold.divVec lorentzProductMetric.leviCivitaConnection Z (φ p) := by
  intro Z
  let I_P := (𝓘(ℝ, WithLp 2 (E × ℝ)).prod 𝓘(ℝ, ℝ))
  let g := lorentzProductMetric (E := E)
  let G : Π q : UpperHalfSpace E × ℝ, TangentSpace I_P q := lorentzGradient f
  have hf_at : ContMDiffAt I_P 𝓘(ℝ) 2 f (φ p) := hf.contMDiffAt (hU.mem_nhds hpU)
  have hf_diff : MDifferentiableAt I_P 𝓘(ℝ) f (φ p) := hf_at.mdifferentiableAt (by norm_num)
  have hφ_diff : MDifferentiableAt I_M I_P φ p :=
    (hφ.isImmersion.contMDiff.mdifferentiable (by simp)) p
  have hdfφ : mfderiv I_M 𝓘(ℝ, ℝ) (f ∘ φ) p = 0 :=
    ((hasMFDerivAt_const (0 : ℝ) p).congr_of_eventuallyEq hlevel).mfderiv
  have hG_orth : ∀ v : TangentSpace I_M p,
      g (φ p) (G (φ p)) (mfderiv I_M I_P φ p v) = 0 := by
    intro v
    rw [apply_pseudoGradient]
    change mfderiv I_P 𝓘(ℝ, ℝ) f (φ p) (mfderiv I_M I_P φ p v) = 0
    rw [← mfderiv_comp_apply p hf_diff hφ_diff v, hdfφ]
    rfl
  have hG_md : MDifferentiableAt I_P I_P.tangent
      (fun q ↦ (⟨q, G q⟩ : TangentBundle I_P (UpperHalfSpace E × ℝ))) (φ p) :=
    mdifferentiableAt_pseudoGradient g hf_at
  have hneg_pos : 0 < -g (φ p) (G (φ p)) (G (φ p)) := neg_pos.mpr htimelike
  have hsqrt_pos : 0 < Real.sqrt (-g (φ p) (G (φ p)) (G (φ p))) := Real.sqrt_pos.mpr hneg_pos
  have hsqrt_ne : Real.sqrt (-g (φ p) (G (φ p)) (G (φ p))) ≠ 0 := hsqrt_pos.ne'
  let s : UpperHalfSpace E × ℝ → ℝ := fun q ↦ (Real.sqrt (-g q (G q) (G q)))⁻¹
  have hZ_eq : Z = s • G := by ext q; rfl
  have hGG_md : MDifferentiableAt I_P 𝓘(ℝ) (fun q ↦ -g q (G q) (G q)) (φ p) :=
    (g.mdifferentiableAt_apply hG_md hG_md).neg
  have hs_md : MDifferentiableAt I_P 𝓘(ℝ) s (φ p) := by
    let invSqrt : ℝ → ℝ := fun u ↦ (Real.sqrt u)⁻¹
    have hd1 : HasDerivAt invSqrt
        (-(1 / (2 * Real.sqrt (-g (φ p) (G (φ p)) (G (φ p))) ^ 3)))
        (-g (φ p) (G (φ p)) (G (φ p))) := by
      convert (Real.hasDerivAt_sqrt hneg_pos.ne').inv hsqrt_ne using 1
      field_simp [hsqrt_ne]
    have hs_eq : s = invSqrt ∘ (fun q ↦ -g q (G q) (G q)) := rfl
    rw [hs_eq]
    exact (hd1.differentiableAt.mdifferentiableAt).comp (φ p) hGG_md
  have hZ_md : MDifferentiableAt I_P I_P.tangent
      (fun q ↦ (⟨q, Z q⟩ : TangentBundle I_P (UpperHalfSpace E × ℝ))) (φ p) := by
    rw [hZ_eq]
    exact hs_md.smul_section hG_md
  have hGG_cont : ContinuousAt (fun q ↦ -g q (G q) (G q)) (φ p) := hGG_md.continuousAt
  have hZZ_ev : (fun q ↦ g q (Z q) (Z q)) =ᶠ[𝓝 (φ p)] fun _ ↦ -1 := by
    filter_upwards [hGG_cont.eventually (Ioi_mem_nhds hneg_pos)] with q hq_pos
    have hsq : Real.sqrt (-g q (G q) (G q)) ^ 2 = -g q (G q) (G q) :=
      Real.sq_sqrt (le_of_lt hq_pos)
    have hne_q : Real.sqrt (-g q (G q) (G q)) ≠ 0 := (Real.sqrt_pos.mpr hq_pos).ne'
    change g q ((Real.sqrt (-g q (G q) (G q)))⁻¹ • G q)
      ((Real.sqrt (-g q (G q) (G q)))⁻¹ • G q) = -1
    rw [map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul]
    field_simp [hne_q]
    linarith [hsq]
  have hZ_unit : g (φ p) (Z (φ p)) (Z (φ p)) = -1 := hZZ_ev.self_of_nhds
  have hN_unit : g (φ p) ((-Z) (φ p)) ((-Z) (φ p)) = -1 := by
    simpa using hZ_unit
  have hN_orth : ∀ v : TangentSpace I_M p,
      g (φ p) ((-Z) (φ p)) (mfderiv I_M I_P φ p v) = 0 := by
    intro v
    change g (φ p) (-((Real.sqrt (-g (φ p) (G (φ p)) (G (φ p))))⁻¹ • G (φ p)))
      (mfderiv I_M I_P φ p v) = 0
    rw [map_neg, neg_apply, map_smul, smul_apply, smul_eq_mul, hG_orth v, mul_zero, neg_zero]
  obtain ⟨b, hb⟩ := exists_orthonormal_basis_of_spacelike hφ p
  obtain ⟨B, hB_some, hB_none, hB_ortho⟩ :=
    exists_pseudoOrthonormal_basis_option hφ p b hb hN_unit hN_orth
  have hdiv : Manifold.divVec g.leviCivitaConnection Z (φ p) =
      (∑ i, g (φ p) (g.leviCivitaConnection Z (φ p) (mfderiv I_M I_P φ p (b i)))
        (mfderiv I_M I_P φ p (b i))) -
      g (φ p) (g.leviCivitaConnection Z (φ p) ((-Z) (φ p))) ((-Z) (φ p)) := by
    let ε : Option (Fin (Module.finrank ℝ E_M)) → ℝ :=
      fun o ↦ Option.elim o (-1) (fun _ ↦ 1)
    have hε : ∀ o, ε o ^ 2 = 1 := fun o ↦ by cases o <;> norm_num [ε]
    have hB_ortho' : ∀ o₁ o₂ : Option (Fin (Module.finrank ℝ E_M)),
        g (φ p) (B o₁) (B o₂) = if o₁ = o₂ then ε o₁ else 0 := fun o₁ o₂ ↦ by
      have hbo := hB_ortho o₁ o₂
      cases o₁ <;> cases o₂ <;> simpa [ε, g] using hbo
    rw [Manifold.divVec_eq_sum_pseudoOrthonormal g.leviCivitaConnection g Z (φ p) B ε hε hB_ortho',
      Fintype.sum_option, hB_none]
    simp only [ε, Option.elim_none, Option.elim_some, neg_one_mul, hB_some, one_mul]
    ring
  have hnorm_term : g (φ p) (g.leviCivitaConnection Z (φ p) ((-Z) (φ p))) ((-Z) (φ p)) = 0 := by
    have hmc := g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible.mvfderiv_eq
      hZ_md hZ_md ((-Z) (φ p))
    have hd_const : mvfderiv I_P (fun q ↦ g q (Z q) (Z q)) (φ p) ((-Z) (φ p)) = 0 := by
      rw [hZZ_ev.mvfderiv_eq, mvfderiv_const]
      rfl
    rw [hd_const, g.apply_comm (φ p) (Z (φ p))] at hmc
    have hZZ0 : g (φ p) (g.leviCivitaConnection Z (φ p) ((-Z) (φ p))) (Z (φ p)) = 0 := by
      linarith
    simpa only [Pi.neg_apply, map_neg, neg_eq_zero] using hZZ0
  have hneg_cov : ∀ v, g.leviCivitaConnection (-Z) (φ p) v =
      -(g.leviCivitaConnection Z (φ p) v) := by
    intro v
    have hsm : -Z = (-1 : ℝ) • Z := by ext q; simp
    rw [hsm, g.leviCivitaConnection.isCovariantDerivativeOnUniv.smul_const (-1) hZ_md]
    simp
  rw [finrank_mul_lorentzianMeanCurvature_eq_sum hφ p hd (-Z) b hb, hdiv, hnorm_term, sub_zero]
  have hsum_neg : ∑ i, g (φ p) (g.leviCivitaConnection (-Z) (φ p) (mfderiv I_M I_P φ p (b i)))
        (mfderiv I_M I_P φ p (b i)) =
      -∑ i, g (φ p) (g.leviCivitaConnection Z (φ p) (mfderiv I_M I_P φ p (b i)))
        (mfderiv I_M I_P φ p (b i)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hneg_cov, map_neg, neg_apply]
  rw [hsum_neg]

/-- Any nonzero vector Lorentz-orthogonal to a spacelike hyperplane in `ℍⁿ ×₁ ℝ` is strictly
timelike (`g(w, w) < 0`). -/
theorem timelike_of_ortho_spacelike
    {E_M : Type*} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M] [FiniteDimensional ℝ E_M]
    {H_M : Type*} [TopologicalSpace H_M] {I_M : ModelWithCorners ℝ E_M H_M}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H_M M]
    {φ : M → UpperHalfSpace E × ℝ} (hφ : IsSpacelikeHypersurface I_M φ) (p : M)
    {w : TangentSpace (𝓘(ℝ, WithLp 2 (E × ℝ)).prod 𝓘(ℝ, ℝ)) (φ p)}
    (hw_ne : w ≠ 0)
    (hw_orth : ∀ v : TangentSpace I_M p,
      lorentzProductMetric (φ p) w
        (mfderiv I_M (𝓘(ℝ, WithLp 2 (E × ℝ)).prod 𝓘(ℝ, ℝ)) φ p v) = 0) :
    lorentzProductMetric (φ p) w w < 0 := by
  let I_P := (𝓘(ℝ, WithLp 2 (E × ℝ)).prod 𝓘(ℝ, ℝ))
  let g := lorentzProductMetric (E := E)
  obtain ⟨b, hb⟩ := exists_orthonormal_basis_of_spacelike hφ p
  let W : Submodule ℝ (TangentSpace I_P (φ p)) :=
    LinearMap.range (mfderiv I_M I_P φ p).toLinearMap
  have hinj : Function.Injective (mfderiv I_M I_P φ p).toLinearMap := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    by_contra hv0
    have hpos := hφ.spacelike p v hv0
    have hv' : mfderiv I_M I_P φ p v = 0 := hv
    rw [hv', map_zero] at hpos
    exact lt_irrefl 0 hpos
  have hdimW : Module.finrank ℝ W = Module.finrank ℝ E_M := by
    rw [LinearMap.finrank_range_of_inj hinj, TauCeti.finrank_tangentSpace]
  have hdimP : Module.finrank ℝ (TangentSpace I_P (φ p)) = Module.finrank ℝ E_M + 1 := by
    rw [TauCeti.finrank_tangentSpace, Module.finrank_prod, Module.finrank_self, hφ.finrank_eq]
  have hw_not_W : w ∉ W := by
    rintro ⟨v, hv⟩
    have hv' : mfderiv I_M I_P φ p v = w := hv
    have h0 : g (φ p) w w = 0 := by
      have := hw_orth v
      rwa [hv'] at this
    by_cases hv0 : v = 0
    · subst hv0; simp [map_zero] at hv'; exact hw_ne hv'.symm
    · have hpos := hφ.spacelike p v hv0
      rw [hv'] at hpos
      linarith
  have hspan_top : W ⊔ Submodule.span ℝ {w} = ⊤ := by
    have hdisj : Disjoint W (Submodule.span ℝ {w}) := by
      rw [Submodule.disjoint_span_singleton]
      intro hwW
      exact (hw_not_W hwW).elim
    apply Submodule.eq_top_of_finrank_eq
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq W (Submodule.span ℝ {w})
    rw [hdisj.eq_bot, finrank_bot, add_zero, hdimW, finrank_span_singleton hw_ne] at hmod
    omega
  by_contra hge
  push Not at hge
  let dt : TangentSpace I_P (φ p) :=
    (Manifold.tangentSpaceProdEquiv (φ p)).symm
      (0, (NormedSpace.fromTangentSpace (φ p).2).symm (1 : ℝ))
  have hdt_neg : g (φ p) dt dt = -1 := by
    change lorentzProductMetric (φ p) dt dt = -1
    rw [lorentzProductMetric_apply]
    have heq : Manifold.tangentSpaceProdEquiv (φ p) dt =
        (0, (NormedSpace.fromTangentSpace (φ p).2).symm (1 : ℝ)) :=
      (Manifold.tangentSpaceProdEquiv (φ p)).apply_symm_apply _
    rw [heq]
    simp
  have hdt_mem : dt ∈ W ⊔ Submodule.span ℝ {w} := by rw [hspan_top]; trivial
  rw [Submodule.mem_sup] at hdt_mem
  obtain ⟨u, huW, z, hz, huz⟩ := hdt_mem
  obtain ⟨v, rfl⟩ := huW
  rw [Submodule.mem_span_singleton] at hz
  obtain ⟨c, rfl⟩ := hz
  have hquad : g (φ p) dt dt =
      g (φ p) (mfderiv I_M I_P φ p v) (mfderiv I_M I_P φ p v) + c ^ 2 * g (φ p) w w := by
    rw [← huz]
    have hvw : g (φ p) (mfderiv I_M I_P φ p v) w = 0 := by
      rw [g.apply_comm]; exact hw_orth v
    have hwv : g (φ p) w (mfderiv I_M I_P φ p v) = 0 := hw_orth v
    let B := g (φ p)
    have h1 : B (mfderiv I_M I_P φ p v + c • w) (mfderiv I_M I_P φ p v + c • w) =
        B (mfderiv I_M I_P φ p v) (mfderiv I_M I_P φ p v) +
        c * B (mfderiv I_M I_P φ p v) w +
        c * B w (mfderiv I_M I_P φ p v) + c ^ 2 * B w w := by
      simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul]
      ring
    change B (mfderiv I_M I_P φ p v + c • w) (mfderiv I_M I_P φ p v + c • w) =
      B (mfderiv I_M I_P φ p v) (mfderiv I_M I_P φ p v) + c ^ 2 * B w w
    rw [h1]
    change _ + c * g (φ p) (mfderiv I_M I_P φ p v) w + c * g (φ p) w (mfderiv I_M I_P φ p v) + _ = _
    rw [hvw, hwv]
    ring
  have hv_nonneg : 0 ≤ g (φ p) (mfderiv I_M I_P φ p v) (mfderiv I_M I_P φ p v) := by
    by_cases hv0 : v = 0
    · subst hv0; simp
    · exact (hφ.spacelike p v hv0).le
  have hcw_nonneg : 0 ≤ c ^ 2 * g (φ p) w w := mul_nonneg (sq_nonneg c) hge
  linarith

/-- If `f ∘ φ = 0` near `p` along a spacelike hypersurface `φ` and `∇^L f(φ p) ≠ 0`, then
`∇^L f(φ p)` is strictly timelike. -/
theorem lorentzGradient_timelike_of_spacelike
    {E_M : Type*} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M] [FiniteDimensional ℝ E_M]
    {H_M : Type*} [TopologicalSpace H_M] {I_M : ModelWithCorners ℝ E_M H_M}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H_M M]
    {φ : M → UpperHalfSpace E × ℝ} (hφ : IsSpacelikeHypersurface I_M φ) {p : M}
    {f : UpperHalfSpace E × ℝ → ℝ}
    (hf : MDifferentiableAt (𝓘(ℝ, WithLp 2 (E × ℝ)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) f (φ p))
    (hlevel : (f ∘ φ) =ᶠ[𝓝 p] 0)
    (hgrad_ne : lorentzGradient f (φ p) ≠ 0) :
    lorentzProductMetric (φ p) (lorentzGradient f (φ p)) (lorentzGradient f (φ p)) < 0 := by
  refine timelike_of_ortho_spacelike hφ p hgrad_ne fun v ↦ ?_
  rw [apply_pseudoGradient]
  have hφ_diff : MDifferentiableAt I_M (𝓘(ℝ, WithLp 2 (E × ℝ)).prod 𝓘(ℝ, ℝ)) φ p :=
    (hφ.isImmersion.contMDiff.mdifferentiable (by simp)) p
  have hdfφ : mfderiv I_M 𝓘(ℝ, ℝ) (f ∘ φ) p = 0 :=
    ((hasMFDerivAt_const (0 : ℝ) p).congr_of_eventuallyEq hlevel).mfderiv
  change mfderiv (𝓘(ℝ, WithLp 2 (E × ℝ)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) f (φ p)
    (mfderiv I_M (𝓘(ℝ, WithLp 2 (E × ℝ)).prod 𝓘(ℝ, ℝ)) φ p v) = 0
  rw [← mfderiv_comp_apply p hf hφ_diff v, hdfφ]
  rfl

/-- Any two local unit timelike normal fields to a spacelike hypersurface `φ` near `p` have equal
Lorentzian mean curvature up to sign (`H_{N₁}(p) = ± H_{N₂}(p)`). -/
theorem lorentzianMeanCurvature_eq_or_neg_of_isUnitTimelikeNormalAt
    {E_M : Type*} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M] [FiniteDimensional ℝ E_M]
    {H_M : Type*} [TopologicalSpace H_M] {I_M : ModelWithCorners ℝ E_M H_M}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H_M M]
    {φ : M → UpperHalfSpace E × ℝ} (hφ : IsSpacelikeHypersurface I_M φ)
    (hd : 1 ≤ Module.finrank ℝ E_M) (p : M)
    {N₁ N₂ : Π q : UpperHalfSpace E × ℝ,
      TangentSpace (𝓘(ℝ, WithLp 2 (E × ℝ)).prod 𝓘(ℝ, ℝ)) q}
    (hN₁ : ∀ᶠ q in 𝓝 p, IsUnitTimelikeNormalAt I_M φ q N₁)
    (hN₂ : ∀ᶠ q in 𝓝 p, IsUnitTimelikeNormalAt I_M φ q N₂) :
    lorentzianMeanCurvature hφ p N₁ = lorentzianMeanCurvature hφ p N₂ ∨
      lorentzianMeanCurvature hφ p N₁ = -lorentzianMeanCurvature hφ p N₂ := by
  let I_P := (𝓘(ℝ, WithLp 2 (E × ℝ)).prod 𝓘(ℝ, ℝ))
  let g := lorentzProductMetric (E := E)
  let E_P := WithLp 2 (E × ℝ) × ℝ
  have hN₁p_at : IsUnitTimelikeNormalAt I_M φ p N₁ := hN₁.self_of_nhds
  have hN₂p_at : IsUnitTimelikeNormalAt I_M φ p N₂ := hN₂.self_of_nhds
  have hsign : ∀ q : M, IsUnitTimelikeNormalAt I_M φ q N₁ → IsUnitTimelikeNormalAt I_M φ q N₂ →
      ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ N₁ (φ q) = s • N₂ (φ q) := by
    intro q hq1 hq2
    obtain ⟨b, hb⟩ := exists_orthonormal_basis_of_spacelike hφ q
    obtain ⟨B, hB_some, hB_none, hB_ortho⟩ :=
      exists_pseudoOrthonormal_basis_option hφ q b hb hq2.unit_timelike hq2.ortho_tangent
    have hcoeff_some : ∀ i, B.repr (N₁ (φ q)) (some i) = 0 := by
      intro i
      have h0 : g (φ q) (N₁ (φ q)) (B (some i)) = 0 := by
        rw [hB_some i]; exact hq1.ortho_tangent (b i)
      have hexp := B.sum_repr (N₁ (φ q))
      have h1 : g (φ q) (N₁ (φ q)) (B (some i)) = B.repr (N₁ (φ q)) (some i) := by
        conv_lhs => rw [← hexp]
        rw [map_sum, sum_apply, Finset.sum_eq_single (some i)]
        · rw [map_smul, smul_apply, smul_eq_mul, hB_ortho (some i) (some i)]
          simp
        · intro o _ ho
          rw [map_smul, smul_apply, smul_eq_mul, hB_ortho o (some i),
            ite_eq_right_iff.mpr fun h ↦ (ho h).elim, mul_zero]
        · intro h; exact (h (Finset.mem_univ _)).elim
      linarith
    set s := B.repr (N₁ (φ q)) none
    have hN₁_eq : N₁ (φ q) = s • N₂ (φ q) := by
      have hexp := B.sum_repr (N₁ (φ q))
      rw [Fintype.sum_option] at hexp
      have hsum0 : ∑ i, B.repr (N₁ (φ q)) (some i) • B (some i) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by rw [hcoeff_some i, zero_smul]
      rw [hsum0, add_zero, hB_none] at hexp
      exact hexp.symm
    have hsq : s ^ 2 = 1 := by
      have h1 := hq1.unit_timelike
      rw [hN₁_eq, map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul,
        hq2.unit_timelike] at h1
      nlinarith
    exact ⟨s, sq_eq_one_iff.mp hsq, hN₁_eq⟩
  obtain ⟨s, hs, hN₁p⟩ := hsign p hN₁p_at hN₂p_at
  let α : UpperHalfSpace E × ℝ → ℝ := fun y ↦ -g y (N₁ y) (N₂ y)
  have hα_md : MDifferentiableAt I_P 𝓘(ℝ) α (φ p) :=
    (g.mdifferentiableAt_apply hN₁p_at.mdiffAt hN₂p_at.mdiffAt).neg
  have hα_eval : ∀ q : M, IsUnitTimelikeNormalAt I_M φ q N₂ → ∀ t : ℝ,
      N₁ (φ q) = t • N₂ (φ q) → α (φ q) = t := by
    intro q hq2 t ht
    change -(g (φ q) (N₁ (φ q)) (N₂ (φ q))) = t
    rw [ht, map_smul, smul_apply, smul_eq_mul]
    have hu : g (φ q) (N₂ (φ q)) (N₂ (φ q)) = -1 := hq2.unit_timelike
    rw [hu]
    ring
  have hα_p : α (φ p) = s := hα_eval p hN₂p_at s hN₁p
  have hα_pm : ∀ᶠ q in 𝓝 p, α (φ q) = 1 ∨ α (φ q) = -1 := by
    filter_upwards [hN₁, hN₂] with q hq1 hq2
    obtain ⟨sq, hsq, hq⟩ := hsign q hq1 hq2
    rwa [hα_eval q hq2 sq hq]
  have hφ_cont : ContinuousAt φ p :=
    (hφ.isImmersion.contMDiff.continuous).continuousAt
  have hαφ_cont : ContinuousAt (α ∘ φ) p := hα_md.continuousAt.comp hφ_cont
  have hα_ev : (α ∘ φ) =ᶠ[𝓝 p] fun _ ↦ s := by
    have hball : Metric.ball s 1 ∈ 𝓝 (α (φ p)) := by
      rw [hα_p]
      exact Metric.ball_mem_nhds s one_pos
    filter_upwards [hαφ_cont.eventually hball, hα_pm] with q hq hpm
    rw [Real.dist_eq] at hq
    rcases hpm with h1 | h1 <;> rcases hs with rfl | rfl
    · exact h1
    · exfalso; simp only [Function.comp_apply, h1] at hq; norm_num at hq
    · exfalso; simp only [Function.comp_apply, h1] at hq; norm_num at hq
    · exact h1
  have hN_ev : ∀ᶠ q in 𝓝 p, N₁ (φ q) = s • N₂ (φ q) := by
    filter_upwards [hα_ev, hN₁, hN₂] with q hq hq1 hq2
    obtain ⟨sq, _, hNsq⟩ := hsign q hq1 hq2
    have hαq : α (φ q) = sq := hα_eval q hq2 sq hNsq
    have : sq = s := hαq.symm.trans hq
    rwa [this] at hNsq
  let Y : Π q : UpperHalfSpace E × ℝ, TangentSpace I_P q := fun q ↦ N₁ q - s • N₂ q
  have hsm_md : MDifferentiableAt I_P I_P.tangent
      (fun q ↦ (⟨q, (s • N₂) q⟩ : TangentBundle I_P (UpperHalfSpace E × ℝ))) (φ p) :=
    (mdifferentiableAt_const (c := s)).smul_section hN₂p_at.mdiffAt
  have hY_md : MDifferentiableAt I_P I_P.tangent
      (fun q ↦ (⟨q, Y q⟩ : TangentBundle I_P (UpperHalfSpace E × ℝ))) (φ p) :=
    mdifferentiableAt_sub_section hN₁p_at.mdiffAt hsm_md
  have hY_zero_ev : ∀ᶠ q in 𝓝 p, Y (φ q) = 0 := by
    filter_upwards [hN_ev] with q hq
    simp [Y, hq]
  have hcovY : ∀ u : TangentSpace I_M p,
      g.leviCivitaConnection Y (φ p) (mfderiv I_M I_P φ p u) = 0 := by
    intro u
    let e := trivializationAt E_P (TangentSpace I_P) (φ p)
    have hbase : φ p ∈ e.baseSet := mem_baseSet_trivializationAt E_P (TangentSpace I_P) (φ p)
    let B₀ := Module.finBasis ℝ E_P
    let coord : Fin (Module.finrank ℝ E_P) → (UpperHalfSpace E × ℝ) → ℝ :=
      fun k y ↦ B₀.repr (e (TotalSpace.mk' E_P y (Y y))).2 k
    let F : Fin (Module.finrank ℝ E_P) → Π y : UpperHalfSpace E × ℝ, TangentSpace I_P y :=
      fun k ↦ Riemannian.Tensor.chartLocalFrame (I := I_P) (φ p) k
    have hcoord_md : ∀ k, MDifferentiableAt I_P 𝓘(ℝ) (coord k) (φ p) := fun k ↦ by
      have hsec : MDifferentiableAt I_P 𝓘(ℝ, E_P)
          (fun y ↦ (e (TotalSpace.mk' E_P y (Y y))).2) (φ p) :=
        (mdifferentiableAt_section (IB := I_P) (F := E_P) (E := TangentSpace I_P) Y).mp hY_md
      have hlin : MDifferentiableAt 𝓘(ℝ, E_P) 𝓘(ℝ)
          (fun v : E_P ↦ B₀.coord k v) ((e (TotalSpace.mk' E_P (φ p) (Y (φ p)))).2) :=
        (B₀.coord k).toContinuousLinearMap.differentiableAt.mdifferentiableAt
      exact hlin.comp (φ p) hsec
    have hF_md : ∀ k, MDifferentiableAt I_P I_P.tangent
        (fun y ↦ (⟨y, F k y⟩ : TangentBundle I_P (UpperHalfSpace E × ℝ))) (φ p) := fun k ↦ by
      have hcm := Riemannian.Tensor.contMDiffOn_chartLocalFrame (I := I_P) (n := ∞) (φ p) k
      have hcm_at : ContMDiffAt I_P I_P.tangent ∞
          (fun y ↦ TotalSpace.mk' E_P y (F k y)) (φ p) :=
        hcm.contMDiffAt (e.open_baseSet.mem_nhds hbase)
      exact hcm_at.mdifferentiableAt (by simp)
    have hY_sum_ev : Y =ᶠ[𝓝 (φ p)] fun y ↦ ∑ k, coord k y • F k y := by
      filter_upwards [e.open_baseSet.mem_nhds hbase] with y hy
      have hrepr : ∑ k, coord k y • B₀ k = (e (TotalSpace.mk' E_P y (Y y))).2 :=
        B₀.sum_repr (e (TotalSpace.mk' E_P y (Y y))).2
      have hsymm : e.symmL ℝ y (e (TotalSpace.mk' E_P y (Y y))).2 = Y y := by
        rw [e.symmL_apply hy]
        exact e.symm_apply_apply_mk hy (Y y)
      rw [← hsymm, ← hrepr, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_smul, ← Riemannian.Tensor.chartLocalFrame_eq_symmL (I := I_P) (φ p) y k]
    have hterm_md : ∀ k, MDifferentiableAt I_P I_P.tangent
        (fun y ↦ (⟨y, (coord k • F k) y⟩ : TangentBundle I_P (UpperHalfSpace E × ℝ))) (φ p) :=
      fun k ↦ (hcoord_md k).smul_section (hF_md k)
    have hcov := g.leviCivitaConnection.isCovariantDerivativeOnUniv
    have hsum_md_cov : ∀ s : Finset (Fin (Module.finrank ℝ E_P)),
        MDifferentiableAt I_P I_P.tangent
          (fun y ↦ (⟨y, ∑ k ∈ s, (coord k • F k) y⟩ : TangentBundle I_P (UpperHalfSpace E × ℝ)))
          (φ p) ∧
        g.leviCivitaConnection (fun y ↦ ∑ k ∈ s, (coord k • F k) y) (φ p) =
          ∑ k ∈ s, g.leviCivitaConnection (coord k • F k) (φ p) := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        refine ⟨?_, ?_⟩
        · simp only [Finset.sum_empty]
          exact mdifferentiableAt_zeroSection (IB := I_P) (F := E_P) (E := TangentSpace I_P)
            (x := φ p)
        · simp only [Finset.sum_empty]
          exact hcov.zero
      | @insert a S ha ih =>
        have hsum_eq : (fun y ↦ ∑ k ∈ insert a S, (coord k • F k) y) =
            (coord a • F a) + fun y ↦ ∑ k ∈ S, (coord k • F k) y := by
          ext y
          exact Finset.sum_insert ha
        refine ⟨?_, ?_⟩
        · have hmd := mdifferentiableAt_add_section (hterm_md a) ih.1
          simpa only [← hsum_eq] using hmd
        · rw [hsum_eq, hcov.add (hterm_md a) ih.1, ih.2, Finset.sum_insert ha]
    obtain ⟨hsum_md, hcov_sum⟩ := hsum_md_cov Finset.univ
    have h1 := hcov.congr_of_eventuallyEq hY_md hsum_md Filter.univ_mem hY_sum_ev
    rw [h1, hcov_sum, sum_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [hcov.leibniz (hF_md k) (hcoord_md k), add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply]
    have hck_ev : (coord k ∘ φ) =ᶠ[𝓝 p] 0 := by
      filter_upwards [hY_zero_ev, hφ_cont.eventually (e.open_baseSet.mem_nhds hbase)] with q hq hqe
      change B₀.repr (e (TotalSpace.mk' E_P (φ q) (Y (φ q)))).2 k = 0
      have h0 : (e (TotalSpace.mk' E_P (φ q) (0 : TangentSpace I_P (φ q)))).2 = 0 := by
        rw [← e.continuousLinearMapAt_apply_of_mem (R := ℝ) hqe, map_zero]
      rw [hq, h0, map_zero]
      rfl
    have hck_p : coord k (φ p) = 0 := hck_ev.self_of_nhds
    have hφ_diff : MDifferentiableAt I_M I_P φ p :=
      (hφ.isImmersion.contMDiff.mdifferentiable (by simp)) p
    have hdck : mvfderiv I_P (coord k) (φ p) (mfderiv I_M I_P φ p u) = 0 := by
      have hdf : mfderiv I_M 𝓘(ℝ, ℝ) (coord k ∘ φ) p = 0 :=
        ((hasMFDerivAt_const (0 : ℝ) p).congr_of_eventuallyEq hck_ev).mfderiv
      change mfderiv I_P 𝓘(ℝ, ℝ) (coord k) (φ p) (mfderiv I_M I_P φ p u) = 0
      rw [← mfderiv_comp_apply p (hcoord_md k) hφ_diff u, hdf]
      rfl
    rw [hck_p, zero_smul, hdck, zero_smul, add_zero]
  have hcov_eq : ∀ u : TangentSpace I_M p,
      g.leviCivitaConnection N₁ (φ p) (mfderiv I_M I_P φ p u) =
        s • g.leviCivitaConnection N₂ (φ p) (mfderiv I_M I_P φ p u) := by
    intro u
    have hcov := g.leviCivitaConnection.isCovariantDerivativeOnUniv
    have hsub := hcov.sub hN₁p_at.mdiffAt hsm_md
    have hsc := hcov.smul_const s hN₂p_at.mdiffAt
    have h0 := hcovY u
    change g.leviCivitaConnection (N₁ - s • N₂) (φ p) (mfderiv I_M I_P φ p u) = 0 at h0
    rw [hsub, sub_apply, hsc, smul_apply, sub_eq_zero] at h0
    exact h0
  obtain ⟨b, hb⟩ := exists_orthonormal_basis_of_spacelike hφ p
  have hsum1 := finrank_mul_lorentzianMeanCurvature_eq_sum hφ p hd N₁ b hb
  have hsum2 := finrank_mul_lorentzianMeanCurvature_eq_sum hφ p hd N₂ b hb
  have hmul : (Module.finrank ℝ E_M : ℝ) * lorentzianMeanCurvature hφ p N₁ =
      s * ((Module.finrank ℝ E_M : ℝ) * lorentzianMeanCurvature hφ p N₂) := by
    rw [hsum1, hsum2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change g (φ p) (g.leviCivitaConnection N₁ (φ p) (mfderiv I_M I_P φ p (b i)))
        (mfderiv I_M I_P φ p (b i)) =
      s * g (φ p) (g.leviCivitaConnection N₂ (φ p) (mfderiv I_M I_P φ p (b i)))
        (mfderiv I_M I_P φ p (b i))
    rw [hcov_eq (b i), map_smul, smul_apply, smul_eq_mul]
  have hd_ne : (Module.finrank ℝ E_M : ℝ) ≠ 0 := by positivity
  have hH_eq : lorentzianMeanCurvature hφ p N₁ = s * lorentzianMeanCurvature hφ p N₂ := by
    apply mul_left_cancel₀ hd_ne
    linarith
  rcases hs with rfl | rfl
  · left; simpa using hH_eq
  · right; simpa using hH_eq

end LorentzianMeanCurvature

end

end Papers.arxiv_1002_3897
