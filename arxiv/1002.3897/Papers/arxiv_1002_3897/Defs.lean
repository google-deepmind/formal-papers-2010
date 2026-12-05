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

public import PaperLib.Geometry.Hyperbolic.MetricSphere
public import PaperLib.Geometry.Hyperbolic.SphereIsotropy
public import PaperLib.Geometry.Riemannian.CodimOneGauss
public import TauCeti.Geometry.Manifold.RegularValue.Section
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Prod.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Basic

import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Basic

/-!
# Geometric Carriers, Horizontal Sphere Foliations, and Riemannian Mean Curvature in `ℍⁿ × ℝ`

This module defines the intrinsic geometric notions for sphere-foliated hypersurfaces in the
Riemannian product `(TauCeti.UpperHalfSpace E × ℝ, ds² + dt²)` over a real inner product space `E`,
establishes Lemma 2.2 (Stahl's Euclidean-to-hyperbolic sphere dictionary), proves smooth local
recovery of moving sphere parameters `(c(t), k(t), r(t))` along any horizontal sphere foliation,
and establishes the Riemannian level-set mean curvature divergence identity `(1.1)`.

## Main declarations

* `Papers.«arxiv-1002.3897».horizontalHyperplane`: parallel horizontal hyperplane
  `UpperHalfSpace E × {t}`.
* `Papers.«arxiv-1002.3897».horizontalSlice`: horizontal slice `{x | (x, t) ∈ range φ}`.
* `Papers.«arxiv-1002.3897».IsRotationallySymmetric`: invariance of `range φ` under `(Ψ, id_ℝ)`
  for all Riemannian self-isometries `Ψ` of `UpperHalfSpace E` fixing an axis point `p₀`.
* `Papers.«arxiv-1002.3897».IsHorizontallySphereFoliated`: codimension-one smooth immersion with
  regular height projection whose nonempty horizontal slices are positive-radius hyperbolic
  spheres.
* `Papers.«arxiv-1002.3897».lemma_center`: Lemma 2.2, identifying a Euclidean sphere centered at
  `(0, k)` of radius `r` (`0 ≤ r < k`) with the hyperbolic sphere of center `(0, √(k² - r²))` and
  radius `(1 / 2) * log ((k + r) / (k - r))`.
* `Papers.«arxiv-1002.3897».sphereLevelFunction`: the level-set function
  `‖x.fst - c t‖² + (height x - k t)² - r t²` extending equation `(2.1)`.
* `Papers.«arxiv-1002.3897».exists_contDiffOn_sphere_params_of_foliated`: smooth local recovery of
  `(c, k, r)` on an open height neighborhood around any point of a horizontally sphere-foliated
  hypersurface.
* `Papers.«arxiv-1002.3897».riemannianMeanCurvature`: normalized Riemannian mean curvature
  `H_ν(p) = (1 / n) ∑ A_ν(e_i, e_i)`.
* `Papers.«arxiv-1002.3897».mul_riemannianMeanCurvature_eq_neg_divergence`: equation `(1.1)`,
  `n * H = -div(∇f / ‖∇f‖)` for `ν = -∇f / ‖∇f‖`.

## Source correspondence

* `arXiv:1002.3897v1`, Section 1: metric setup (`ds² + ε dt²`), equation `(1.1)`.
* `arXiv:1002.3897v1`, Section 2: parallel horizontal hyperplanes, Lemma 2.2,
  rotational symmetry, equation `(2.1)`.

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

/-! ### 1. Parallel Horizontal Hyperplanes, Rotational Symmetry, and Sphere Foliations -/

section FoliationDefs

variable {E : Type*} [NormedAddCommGroup E]

/-- The **parallel horizontal hyperplane** `ℍⁿ × {t}` at height `t : ℝ` in
`UpperHalfSpace E × ℝ`. -/
def horizontalHyperplane (t : ℝ) : Set (UpperHalfSpace E × ℝ) :=
  univ ×ˢ {t}

/-- Definitional unfolding of `horizontalHyperplane`. -/
theorem horizontalHyperplane_def (t : ℝ) :
    horizontalHyperplane (E := E) t = univ ×ˢ {t} := by
  rfl

@[simp, grind =]
theorem mem_horizontalHyperplane_iff {q : UpperHalfSpace E × ℝ} {t : ℝ} :
    q ∈ horizontalHyperplane (E := E) t ↔ q.2 = t := by
  simp [horizontalHyperplane]

/-- The **horizontal slice** `{x : UpperHalfSpace E | (x, t) ∈ range φ}` of a map
`φ : M → UpperHalfSpace E × ℝ` at height `t : ℝ`. -/
def horizontalSlice {M : Type*} (φ : M → UpperHalfSpace E × ℝ) (t : ℝ) :
    Set (UpperHalfSpace E) :=
  {x : UpperHalfSpace E | (x, t) ∈ range φ}

/-- Definitional unfolding of `horizontalSlice`. -/
theorem horizontalSlice_def {M : Type*} (φ : M → UpperHalfSpace E × ℝ) (t : ℝ) :
    horizontalSlice φ t = {x : UpperHalfSpace E | (x, t) ∈ range φ} := by
  rfl

@[simp, grind =]
theorem mem_horizontalSlice_iff {M : Type*} {φ : M → UpperHalfSpace E × ℝ} {t : ℝ}
    {x : UpperHalfSpace E} :
    x ∈ horizontalSlice φ t ↔ ∃ p : M, φ p = (x, t) :=
  Iff.rfl

/-- Intersection of `range φ` with `horizontalHyperplane t` equals
`horizontalSlice φ t ×ˢ {t}`. -/
theorem range_inter_horizontalHyperplane {M : Type*} (φ : M → UpperHalfSpace E × ℝ) (t : ℝ) :
    range φ ∩ horizontalHyperplane t = horizontalSlice φ t ×ˢ {t} := by
  ext ⟨x, s⟩
  simp only [mem_inter_iff, mem_range, mem_horizontalHyperplane_iff, mem_prod,
    mem_horizontalSlice_iff, mem_singleton_iff]
  constructor
  · rintro ⟨⟨p, hp⟩, rfl⟩
    exact ⟨⟨p, hp⟩, rfl⟩
  · rintro ⟨⟨p, hp⟩, rfl⟩
    exact ⟨⟨p, hp⟩, rfl⟩

variable [InnerProductSpace ℝ E]

/-- **Lemma 2.2** (citing Stahl pp. 81–82).
An `(n - 1)`-dimensional Euclidean sphere in `UpperHalfSpace E` with Euclidean center `(0, k)`
and Euclidean radius `r` satisfying `0 ≤ r < k` coincides with the hyperbolic sphere centered at
`(0, √(k² - r²))` of hyperbolic radius `(1 / 2) * log ((k + r) / (k - r))`. -/
theorem lemma_center {k r : ℝ} (hr : 0 ≤ r) (hrk : r < k) :
    euclideanUpperSphere (0 : E) k r =
      hyperbolicSphere
        (UpperHalfSpace.mk (WithLp.toLp 2 (0, Real.sqrt (k ^ 2 - r ^ 2)))
          (by simpa using sqrt_sq_sub_sq_pos hr hrk))
        ((1 / 2 : ℝ) * Real.log ((k + r) / (k - r))) :=
  euclideanUpperSphere_zero_eq_hyperbolicSphere hr hrk

/-- An immersed submanifold `φ : M → UpperHalfSpace E × ℝ` is **rotationally symmetric** if there
exists an axis center `p₀ : UpperHalfSpace E` (determining the vertical geodesic `{p₀} × ℝ`) such
that `range φ` is invariant under `(Ψ, id_ℝ)` for every Riemannian self-isometry `Ψ` of
`UpperHalfSpace E` fixing `p₀`. -/
def IsRotationallySymmetric {M : Type*} (φ : M → UpperHalfSpace E × ℝ) : Prop :=
  ∃ p₀ : UpperHalfSpace E,
    ∀ Ψ : Isom 𝓘(ℝ, WithLp 2 (E × ℝ)) (UpperHalfSpace E),
      Ψ p₀ = p₀ → ∀ p : M, (Ψ (φ p).1, (φ p).2) ∈ range φ

/-- Definitional unfolding of `IsRotationallySymmetric`. -/
theorem isRotationallySymmetric_def {M : Type*} (φ : M → UpperHalfSpace E × ℝ) :
    IsRotationallySymmetric φ ↔
      ∃ p₀ : UpperHalfSpace E,
        ∀ Ψ : Isom 𝓘(ℝ, WithLp 2 (E × ℝ)) (UpperHalfSpace E),
          Ψ p₀ = p₀ → ∀ p : M, (Ψ (φ p).1, (φ p).2) ∈ range φ :=
  Iff.rfl

/-- Equivalent formulation via the product Riemannian isometry `Ψ.prodCongr (.refl _ ℝ)`. -/
theorem isRotationallySymmetric_iff_prodCongr {M : Type*} (φ : M → UpperHalfSpace E × ℝ) :
    IsRotationallySymmetric φ ↔
      ∃ p₀ : UpperHalfSpace E,
        ∀ Ψ : Isom 𝓘(ℝ, WithLp 2 (E × ℝ)) (UpperHalfSpace E),
          Ψ p₀ = p₀ →
            ∀ q ∈ range φ,
              Ψ.prodCongr (RiemannianIsometry.refl 𝓘(ℝ, ℝ) ℝ) q ∈ range φ := by
  rw [isRotationallySymmetric_def]
  refine exists_congr fun p₀ ↦ forall₂_congr fun Ψ _ ↦ ⟨?_, ?_⟩
  · rintro h _ ⟨p, rfl⟩
    rw [RiemannianIsometry.prodCongr_apply, RiemannianIsometry.refl_apply]
    exact h p
  · intro h p
    have hq := h (φ p) (mem_range_self p)
    rwa [RiemannianIsometry.prodCongr_apply, RiemannianIsometry.refl_apply] at hq

/-- A map `φ : M → UpperHalfSpace E × ℝ` from a smooth manifold `M` is **foliated by spheres in
parallel horizontal hyperplanes** if:
1. `φ` is a smooth (`C^∞`) codimension-one immersion (`dim M = dim ℍⁿ`),
2. the height function `Prod.snd ∘ φ : M → ℝ` has surjective differential at every point of `M`
   (so the parallel horizontal hyperplanes `ℍⁿ × {t}` slice `M` transversely into a smooth
   codimension-one foliation), and
3. every nonempty horizontal slice `horizontalSlice φ t` is an intrinsic hyperbolic sphere
   `hyperbolicSphere c R` of strictly positive radius `0 < R`. -/
structure IsHorizontallySphereFoliated
    {E_M : Type*} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M]
    {H_M : Type*} [TopologicalSpace H_M] (I_M : ModelWithCorners ℝ E_M H_M)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H_M M]
    (φ : M → UpperHalfSpace E × ℝ) : Prop where
  /-- `φ` is a smooth immersion into `UpperHalfSpace E × ℝ`. -/
  isImmersion : IsImmersion I_M (𝓘(ℝ, WithLp 2 (E × ℝ)).prod 𝓘(ℝ, ℝ)) ∞ φ
  /-- `M` has the same dimension `n` as `UpperHalfSpace E` (codimension-one hypersurface). -/
  finrank_eq : Module.finrank ℝ E_M = Module.finrank ℝ (WithLp 2 (E × ℝ))
  /-- Every point of `M` is a regular point of the height projection `Prod.snd ∘ φ`. -/
  regular_snd : ∀ p : M, IsRegularPoint I_M 𝓘(ℝ, ℝ) (Prod.snd ∘ φ) p
  /-- Every nonempty horizontal slice is a positive-radius hyperbolic sphere in `ℍⁿ`. -/
  slice_is_sphere :
    ∀ t : ℝ, (horizontalSlice φ t).Nonempty →
      ∃ (c : UpperHalfSpace E) (R : ℝ), 0 < R ∧ horizontalSlice φ t = hyperbolicSphere c R

/-- If every nonempty horizontal slice `horizontalSlice φ t` is a sphere centered at the same point
`p₀ : UpperHalfSpace E`, then `φ` is rotationally symmetric about `{p₀} × ℝ`. -/
theorem isRotationallySymmetric_of_const_hyperbolicCenter {M : Type*}
    {φ : M → UpperHalfSpace E × ℝ} (p₀ : UpperHalfSpace E)
    (hslice : ∀ t : ℝ, (horizontalSlice φ t).Nonempty →
      ∃ R > 0, horizontalSlice φ t = hyperbolicSphere p₀ R) :
    IsRotationallySymmetric φ := by
  refine ⟨p₀, fun Ψ hΨ p ↦ ?_⟩
  obtain ⟨R, hR, hEq⟩ := hslice (φ p).2 ⟨(φ p).1, p, rfl⟩
  have hmem : (φ p).1 ∈ hyperbolicSphere p₀ R := by
    rw [← hEq]
    exact ⟨p, rfl⟩
  have hΨmem : Ψ (φ p).1 ∈ hyperbolicSphere p₀ R :=
    (hyperbolicSphere_invariant_isotropy_iff hR).mpr rfl Ψ hΨ (φ p).1 hmem
  rw [← hEq] at hΨmem
  exact hΨmem

end FoliationDefs

/-! ### 2. Smooth Local Recovery of Sphere Parameters Along a Horizontal Foliation -/

section SmoothSphereRecovery

/-- The sphere-level-set function `(x, t) ↦ ‖x.fst - c t‖² + (height x - k t)² - r t²` on
`UpperHalfSpace E × ℝ`, extending equation `(2.1)` to arbitrary moving horizontal centers
`c : ℝ → E`. -/
def sphereLevelFunction {E : Type*} [NormedAddCommGroup E]
    (c : ℝ → E) (k r : ℝ → ℝ) (q : UpperHalfSpace E × ℝ) : ℝ :=
  ‖(q.1 : WithLp 2 (E × ℝ)).fst - c q.2‖ ^ 2 + (height q.1 - k q.2) ^ 2 - r q.2 ^ 2

/-- Definitional unfolding of `sphereLevelFunction`. -/
theorem sphereLevelFunction_def {E : Type*} [NormedAddCommGroup E]
    (c : ℝ → E) (k r : ℝ → ℝ) (q : UpperHalfSpace E × ℝ) :
    sphereLevelFunction c k r q =
      ‖(q.1 : WithLp 2 (E × ℝ)).fst - c q.2‖ ^ 2 + (height q.1 - k q.2) ^ 2 - r q.2 ^ 2 := by
  rfl

/-- `sphereLevelFunction c k r (x, t) = 0` iff `x ∈ euclideanUpperSphere (c t) (k t) (r t)`. -/
@[simp, grind =]
theorem sphereLevelFunction_eq_zero_iff {E : Type*} [NormedAddCommGroup E]
    {c : ℝ → E} {k r : ℝ → ℝ} {q : UpperHalfSpace E × ℝ} :
    sphereLevelFunction c k r q = 0 ↔ q.1 ∈ euclideanUpperSphere (c q.2) (k q.2) (r q.2) := by
  rw [sphereLevelFunction_def, mem_euclideanUpperSphere_iff, sub_eq_zero]

/-- If `c, k, r` are `C^m` on `J ⊆ ℝ`, then `sphereLevelFunction c k r` is `C^m` on `univ ×ˢ J`. -/
theorem contMDiffOn_sphereLevelFunction {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : ℕ∞ω} {c : ℝ → E} {k r : ℝ → ℝ} {J : Set ℝ}
    (hc : ContDiffOn ℝ m c J) (hk : ContDiffOn ℝ m k J) (hr : ContDiffOn ℝ m r J) :
    ContMDiffOn (𝓘(ℝ, WithLp 2 (E × ℝ)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) m
      (sphereLevelFunction c k r) (univ ×ˢ J) := by
  intro q hq
  have hfst_q : ContMDiffWithinAt (𝓘(ℝ, WithLp 2 (E × ℝ)).prod 𝓘(ℝ, ℝ))
      𝓘(ℝ, E) m (fun z : UpperHalfSpace E × ℝ ↦ (z.1 : WithLp 2 (E × ℝ)).fst) (univ ×ˢ J) q := by
    have h1 : ContMDiff (𝓘(ℝ, WithLp 2 (E × ℝ)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E) m
        (fun z : UpperHalfSpace E × ℝ ↦ (z.1 : WithLp 2 (E × ℝ)).fst) :=
      (WithLp.fstL 2 ℝ E ℝ).contDiff.contMDiff.comp
        ((UpperHalfSpace.contMDiff_coe.of_le le_top).comp contMDiff_fst)
    exact h1.contMDiffAt.contMDiffWithinAt
  have hht_q : ContMDiffWithinAt (𝓘(ℝ, WithLp 2 (E × ℝ)).prod 𝓘(ℝ, ℝ))
      𝓘(ℝ) m (fun z : UpperHalfSpace E × ℝ ↦ height z.1) (univ ×ˢ J) q := by
    have h2 : ContMDiff (𝓘(ℝ, WithLp 2 (E × ℝ)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) m
        (fun z : UpperHalfSpace E × ℝ ↦ (z.1 : WithLp 2 (E × ℝ)).snd) :=
      (WithLp.sndL 2 ℝ E ℝ).contDiff.contMDiff.comp
        ((UpperHalfSpace.contMDiff_coe.of_le le_top).comp contMDiff_fst)
    have h2_eq : (fun z : UpperHalfSpace E × ℝ ↦ height z.1) =
        fun z : UpperHalfSpace E × ℝ ↦ (z.1 : WithLp 2 (E × ℝ)).snd :=
      funext fun z ↦ (UpperHalfSpace.snd_coe z.1).symm
    rw [h2_eq]
    exact h2.contMDiffAt.contMDiffWithinAt
  have hsnd_maps : MapsTo Prod.snd (univ ×ˢ J : Set (UpperHalfSpace E × ℝ)) J :=
    fun _ hz ↦ hz.2
  have hc_q : ContMDiffWithinAt (𝓘(ℝ, WithLp 2 (E × ℝ)).prod 𝓘(ℝ, ℝ))
      𝓘(ℝ, E) m (fun z : UpperHalfSpace E × ℝ ↦ c z.2) (univ ×ˢ J) q :=
    (hc.contMDiffOn.comp contMDiffOn_snd hsnd_maps) q hq
  have hk_q : ContMDiffWithinAt (𝓘(ℝ, WithLp 2 (E × ℝ)).prod 𝓘(ℝ, ℝ))
      𝓘(ℝ) m (fun z : UpperHalfSpace E × ℝ ↦ k z.2) (univ ×ˢ J) q :=
    (hk.contMDiffOn.comp contMDiffOn_snd hsnd_maps) q hq
  have hr_q : ContMDiffWithinAt (𝓘(ℝ, WithLp 2 (E × ℝ)).prod 𝓘(ℝ, ℝ))
      𝓘(ℝ) m (fun z : UpperHalfSpace E × ℝ ↦ r z.2) (univ ×ˢ J) q :=
    (hr.contMDiffOn.comp contMDiffOn_snd hsnd_maps) q hq
  have hnorm_sq : ContDiff ℝ m (fun v : E ↦ ‖v‖ ^ 2) := contDiff_id.norm_sq (𝕜 := ℝ)
  have hterm1 : ContMDiffWithinAt (𝓘(ℝ, WithLp 2 (E × ℝ)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) m
      (fun z : UpperHalfSpace E × ℝ ↦ ‖(z.1 : WithLp 2 (E × ℝ)).fst - c z.2‖ ^ 2)
      (univ ×ˢ J) q :=
    hnorm_sq.contMDiff.contMDiffAt.comp_contMDiffWithinAt q (hfst_q.sub hc_q)
  exact ((hterm1.add ((hht_q.sub hk_q).pow 2)).sub (hr_q.pow 2))

/-- **Smooth local recovery of sphere parameters along a horizontal sphere foliation.**
Given `hfol : IsHorizontallySphereFoliated I_M φ` and any point `p₀ : M` at height
`t₀ = (φ p₀).2`, there exist an open neighborhood `J ⊆ ℝ` of `t₀` and smooth (`C^∞`) functions
`c : ℝ → E`, `k r : ℝ → ℝ` on `J` such that for every `t ∈ J`, `0 < r t < k t` and
`horizontalSlice φ t = euclideanUpperSphere (c t) (k t) (r t)`. -/
theorem exists_contDiffOn_sphere_params_of_foliated
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {E_M : Type*} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M]
    {H_M : Type*} [TopologicalSpace H_M] {I_M : ModelWithCorners ℝ E_M H_M} [I_M.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H_M M] [IsManifold I_M ∞ M]
    {φ : M → UpperHalfSpace E × ℝ} (hfol : IsHorizontallySphereFoliated I_M φ) (p₀ : M) :
    ∃ (J : Set ℝ) (c : ℝ → E) (k r : ℝ → ℝ),
      IsOpen J ∧ (φ p₀).2 ∈ J ∧
      ContDiffOn ℝ ∞ c J ∧ ContDiffOn ℝ ∞ k J ∧ ContDiffOn ℝ ∞ r J ∧
      (∀ t ∈ J, 0 < r t ∧ r t < k t) ∧
      (∀ t ∈ J, horizontalSlice φ t = euclideanUpperSphere (c t) (k t) (r t)) := by
  classical
  set t₀ := (φ p₀).2
  have hne₀ : (horizontalSlice φ t₀).Nonempty := ⟨(φ p₀).1, p₀, by simp [t₀]⟩
  obtain ⟨cH₀, R₀, hR₀, hslice₀⟩ := hfol.slice_is_sphere t₀ hne₀
  let c₀ : E := (cH₀ : WithLp 2 (E × ℝ)).fst
  let k₀ : ℝ := height cH₀ * Real.cosh R₀
  let r₀ : ℝ := height cH₀ * Real.sinh R₀
  have hr₀ : 0 < r₀ := (mul_sinh_pos_iff (height_pos cH₀)).mpr hR₀
  have hrk₀ : r₀ < k₀ := mul_sinh_lt_mul_cosh (height_pos cH₀) R₀
  have hslice_euc₀ : horizontalSlice φ t₀ = euclideanUpperSphere c₀ k₀ r₀ := by
    rw [hslice₀]
    exact hyperbolicSphere_eq_euclideanUpperSphere cH₀ hR₀.le
  obtain ⟨q₀, q, hq₀_mem, hq_mem, hli₀⟩ :=
    exists_linearIndependent_mem_euclideanUpperSphere c₀ hr₀ hrk₀
  rw [← hslice_euc₀] at hq₀_mem
  obtain ⟨x₀, hx₀⟩ := hq₀_mem
  have hq_slice : ∀ i, ∃ x : M, φ x = (q i, t₀) := fun i ↦ by
    have hi := hq_mem i
    rwa [← hslice_euc₀, mem_horizontalSlice_iff] at hi
  choose x hx using hq_slice
  have hπ_smooth : ContMDiffOn I_M 𝓘(ℝ, ℝ) ∞ (Prod.snd ∘ φ) univ :=
    (contMDiff_snd.comp hfol.isImmersion.contMDiff).contMDiffOn
  have hx₀_π : (Prod.snd ∘ φ) x₀ = t₀ := by simp [Function.comp_apply, hx₀]
  obtain ⟨U₀, hU₀_open, ht₀_U₀, s₀, hs₀_x₀, hs₀_sm, hs₀_sec⟩ :=
    (hfol.regular_snd x₀).exists_contMDiffOn_section hπ_smooth isOpen_univ (mem_univ x₀)
      (by simp)
  rw [hx₀_π] at ht₀_U₀ hs₀_x₀
  have hsec_i : ∀ i, ∃ (U : Set ℝ), IsOpen U ∧ t₀ ∈ U ∧ ∃ s : ℝ → M,
      s t₀ = x i ∧ ContMDiffOn 𝓘(ℝ, ℝ) I_M ∞ s U ∧ ∀ t ∈ U, (Prod.snd ∘ φ) (s t) = t := by
    intro i
    have hxi_π : (Prod.snd ∘ φ) (x i) = t₀ := by simp [Function.comp_apply, hx i]
    obtain ⟨Ui, hUi_open, ht₀_Ui, si, hsi_x, hsi_sm, hsi_sec⟩ :=
      (hfol.regular_snd (x i)).exists_contMDiffOn_section hπ_smooth isOpen_univ
        (mem_univ (x i)) (by simp)
    rw [hxi_π] at ht₀_Ui hsi_x
    exact ⟨Ui, hUi_open, ht₀_Ui, si, hsi_x, hsi_sm, hsi_sec⟩
  choose Ui hUi_open ht₀_Ui si hsi_x hsi_sm hsi_sec using hsec_i
  let J : Set ℝ := U₀ ∩ ⋂ i, Ui i
  have hJ_open : IsOpen J := hU₀_open.inter (isOpen_iInter_of_finite hUi_open)
  have ht₀_J : t₀ ∈ J := ⟨ht₀_U₀, mem_iInter.mpr ht₀_Ui⟩
  have hne_J : ∀ t : ℝ, t ∈ J → (horizontalSlice φ t).Nonempty := fun t ht ↦
    ⟨(φ (s₀ t)).1, s₀ t, Prod.ext rfl (hs₀_sec t ht.1)⟩
  have hex_euc : ∀ t : ℝ, ∃ (ct : E) (kt rt : ℝ),
      t ∈ J → 0 < rt ∧ rt < kt ∧ horizontalSlice φ t = euclideanUpperSphere ct kt rt := by
    intro t
    by_cases ht : t ∈ J
    · obtain ⟨cHt, Rt, hRt, hst⟩ := hfol.slice_is_sphere t (hne_J t ht)
      refine ⟨(cHt : WithLp 2 (E × ℝ)).fst, height cHt * Real.cosh Rt,
        height cHt * Real.sinh Rt, fun _ ↦ ⟨(mul_sinh_pos_iff (height_pos cHt)).mpr hRt,
          mul_sinh_lt_mul_cosh (height_pos cHt) Rt, ?_⟩⟩
      rw [hst]
      exact hyperbolicSphere_eq_euclideanUpperSphere cHt hRt.le
    · exact ⟨0, 2, 1, fun h ↦ (ht h).elim⟩
  choose c k r hckr using hex_euc
  let γ₀ : ℝ → UpperHalfSpace E := fun t ↦ (φ (s₀ t)).1
  let γ : Fin (Module.finrank ℝ (WithLp 2 (E × ℝ))) → ℝ → UpperHalfSpace E :=
    fun i t ↦ (φ (si i t)).1
  have hγ₀_t₀ : γ₀ t₀ = q₀ := by simp [γ₀, hs₀_x₀, hx₀]
  have hγ_t₀ : ∀ i, γ i t₀ = q i := fun i ↦ by simp [γ, hsi_x i, hx i]
  have hcoe_fst : ContMDiff I_M 𝓘(ℝ, WithLp 2 (E × ℝ)) ∞
      (fun p : M ↦ ((φ p).1 : WithLp 2 (E × ℝ))) :=
    (UpperHalfSpace.contMDiff_coe.of_le le_top).comp
      (contMDiff_fst.comp hfol.isImmersion.contMDiff)
  have hγ₀_cd : ContDiffOn ℝ ∞ (coe ∘ γ₀) J := by
    rw [← contMDiffOn_iff_contDiffOn]
    have h1 : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, WithLp 2 (E × ℝ)) ∞ (coe ∘ γ₀) U₀ :=
      hcoe_fst.comp_contMDiffOn hs₀_sm
    exact h1.mono inter_subset_left
  have hγ_cd : ∀ i, ContDiffOn ℝ ∞ (coe ∘ γ i) J := by
    intro i
    rw [← contMDiffOn_iff_contDiffOn]
    have h1 : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, WithLp 2 (E × ℝ)) ∞ (coe ∘ γ i) (Ui i) :=
      hcoe_fst.comp_contMDiffOn (hsi_sm i)
    exact h1.mono (inter_subset_right.trans (iInter_subset Ui i))
  have hmem_J : ∀ t ∈ J, γ₀ t ∈ euclideanUpperSphere (c t) (k t) (r t) ∧
      ∀ i, γ i t ∈ euclideanUpperSphere (c t) (k t) (r t) := by
    intro t ht
    rw [← (hckr t ht).2.2]
    refine ⟨⟨s₀ t, Prod.ext rfl (hs₀_sec t ht.1)⟩, fun i ↦ ?_⟩
    exact ⟨si i t, Prod.ext rfl (hsi_sec i t (mem_iInter.mp ht.2 i))⟩
  let V := WithLp 2 (E × ℝ)
  let N := Module.finrank ℝ V
  let v : Fin N → ℝ → V := fun i t ↦ (γ i t : V) - (γ₀ t : V)
  have hv_cont : ContinuousOn (fun t ↦ fun i ↦ v i t) J :=
    continuousOn_pi.mpr fun i ↦ ((hγ_cd i).continuousOn).sub hγ₀_cd.continuousOn
  have hli_t₀ : LinearIndependent ℝ (fun i ↦ v i t₀) := by
    simpa [v, hγ_t₀, hγ₀_t₀] using hli₀
  let J' : Set ℝ := {t ∈ J | LinearIndependent ℝ (fun i ↦ v i t)}
  have hopen_li : IsOpen {w : Fin N → V | LinearIndependent ℝ w} :=
    isOpen_setOfPred_linearIndependent
  have hJ'_eq :
      J' = J ∩ (fun t ↦ fun i ↦ v i t) ⁻¹' {w : Fin N → V | LinearIndependent ℝ w} := rfl
  have hJ'_open : IsOpen J' := by
    rw [hJ'_eq]
    exact hv_cont.isOpen_inter_preimage hJ_open hopen_li
  have ht₀_J' : t₀ ∈ J' := ⟨ht₀_J, hli_t₀⟩
  have hcd_at : ∀ t ∈ J', ContDiffAt ℝ ∞ c t ∧ ContDiffAt ℝ ∞ k t ∧ ContDiffAt ℝ ∞ r t := by
    intro t ht
    have hγ₀_at : ContDiffAt ℝ ∞ (coe ∘ γ₀) t := hγ₀_cd.contDiffAt (hJ_open.mem_nhds ht.1)
    have hγ_at : ∀ i, ContDiffAt ℝ ∞ (coe ∘ γ i) t :=
      fun i ↦ (hγ_cd i).contDiffAt (hJ_open.mem_nhds ht.1)
    obtain ⟨hc_at, hk_at, hr_at, -, -⟩ := contDiffAt_sphere_params_of_sections
      hJ'_open ht (fun s hs ↦ ⟨(hckr s hs.1).1, (hckr s hs.1).2.1⟩)
      hγ₀_at hγ_at (fun s hs ↦ hmem_J s hs.1) ht.2
    exact ⟨hc_at, hk_at, hr_at⟩
  refine ⟨J', c, k, r, hJ'_open, ht₀_J',
    fun t ht ↦ (hcd_at t ht).1.contDiffWithinAt,
    fun t ht ↦ (hcd_at t ht).2.1.contDiffWithinAt,
    fun t ht ↦ (hcd_at t ht).2.2.contDiffWithinAt,
    fun t ht ↦ ⟨(hckr t ht.1).1, (hckr t ht.1).2.1⟩,
    fun t ht ↦ (hckr t ht.1).2.2⟩

end SmoothSphereRecovery

/-! ### 3. Riemannian Mean Curvature and Level-Set Divergence Bridge `(1.1)` -/

section RiemannianMeanCurvature

variable
  {E_M : Type*} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M] [FiniteDimensional ℝ E_M]
  {H_M : Type*} [TopologicalSpace H_M] (I_M : ModelWithCorners ℝ E_M H_M)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H_M M] [IsManifold I_M ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I_M x)]
  [IsContMDiffRiemannianBundle I_M ∞ E_M (fun x : M ↦ TangentSpace I_M x)]
  {E_N : Type*} [NormedAddCommGroup E_N] [NormedSpace ℝ E_N] [FiniteDimensional ℝ E_N]
  {H_N : Type*} [TopologicalSpace H_N] (I_N : ModelWithCorners ℝ E_N H_N)
  {N : Type*} [TopologicalSpace N] [ChartedSpace H_N N] [IsManifold I_N 2 N]
  [RiemannianBundle (fun y : N ↦ TangentSpace I_N y)]
  [IsContMDiffRiemannianBundle I_N 1 E_N (fun y : N ↦ TangentSpace I_N y)]

/-- The **normalized Riemannian mean curvature**
`H_ν(p) = (1 / dim M) ∑_{i=1}^{dim M} A_ν(e_i, e_i)` of a codimension-one immersion `φ : M → N`
at `p : M` with respect to a normal vector `ν ∈ T_{φ p} N`. -/
def riemannianMeanCurvature (φ : M → N) (p : M) (ν : TangentSpace I_N (φ p)) : ℝ :=
  Manifold.scalarMeanCurvature I_M I_N φ p ν / (Module.finrank ℝ E_M : ℝ)

variable {I_M I_N}

/-- Definitional unfolding of `riemannianMeanCurvature`. -/
theorem riemannianMeanCurvature_def (φ : M → N) (p : M) (ν : TangentSpace I_N (φ p)) :
    riemannianMeanCurvature I_M I_N φ p ν =
      Manifold.scalarMeanCurvature I_M I_N φ p ν / (Module.finrank ℝ E_M : ℝ) := by
  rfl

/-- Negating the unit normal negates the normalized Riemannian mean curvature. -/
@[simp]
theorem riemannianMeanCurvature_neg (φ : M → N) (p : M) (ν : TangentSpace I_N (φ p)) :
    riemannianMeanCurvature I_M I_N φ p (-ν) = -riemannianMeanCurvature I_M I_N φ p ν := by
  rw [riemannianMeanCurvature_def, riemannianMeanCurvature_def,
    Manifold.scalarMeanCurvature_neg, neg_div]

/-- Unnormalized trace relation `n * H = scalarMeanCurvature` when `1 ≤ dim M`. -/
theorem finrank_mul_riemannianMeanCurvature {φ : M → N} (p : M) (ν : TangentSpace I_N (φ p))
    (hd : 1 ≤ Module.finrank ℝ E_M) :
    (Module.finrank ℝ E_M : ℝ) * riemannianMeanCurvature I_M I_N φ p ν =
      Manifold.scalarMeanCurvature I_M I_N φ p ν := by
  have hd_ne : (Module.finrank ℝ E_M : ℝ) ≠ 0 := by positivity
  rw [riemannianMeanCurvature_def, mul_div_cancel₀ _ hd_ne]

end RiemannianMeanCurvature

section RiemannianLevelSet

variable
  {E_M : Type*} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M] [FiniteDimensional ℝ E_M]
  {H_M : Type*} [TopologicalSpace H_M] {I_M : ModelWithCorners ℝ E_M H_M}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H_M M] [IsManifold I_M ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I_M x)]
  [IsContMDiffRiemannianBundle I_M ∞ E_M (fun x : M ↦ TangentSpace I_M x)]
  {E_N : Type*} [NormedAddCommGroup E_N] [NormedSpace ℝ E_N] [FiniteDimensional ℝ E_N]
  {H_N : Type*} [TopologicalSpace H_N] {I_N : ModelWithCorners ℝ E_N H_N}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H_N N] [IsManifold I_N ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace I_N y)]
  [IsContMDiffRiemannianBundle I_N ∞ E_N (fun y : N ↦ TangentSpace I_N y)]

/-- **Riemannian level-set mean curvature equation** (equation `(1.1)`).
If `φ : M → N` is a codimension-one `C²` isometric immersion, `f : N → ℝ` is `C²` near `φ p` with
`f ∘ φ = 0` near `p` and `mgradient I_N f (φ p) ≠ 0`, and `M` is oriented at `p` by
`ν = -∇f(φ p) / ‖∇f(φ p)‖`, then
`n * H_ν(p) = -div(y ↦ ‖∇f y‖⁻¹ • ∇f y)(φ p)`. -/
theorem mul_riemannianMeanCurvature_eq_neg_divergence
    [I_M.Boundaryless] [T2Space M]
    {φ : M → N} (hφ : IsIsometricImmersion I_M I_N 2 φ)
    (hcodim : Module.finrank ℝ E_N = Module.finrank ℝ E_M + 1)
    (hd : 1 ≤ Module.finrank ℝ E_M)
    {f : N → ℝ} {p : M} {U : Set N} (hU : IsOpen U) (hpU : φ p ∈ U)
    (hf : ContMDiffOn I_N 𝓘(ℝ) 2 f U)
    (hlevel : (f ∘ φ) =ᶠ[𝓝 p] 0)
    (hgrad_ne : Manifold.mgradient I_N f (φ p) ≠ 0) :
    (Module.finrank ℝ E_M : ℝ) *
        riemannianMeanCurvature I_M I_N φ p
          (-(‖Manifold.mgradient I_N f (φ p)‖⁻¹ • Manifold.mgradient I_N f (φ p))) =
      -Manifold.divergence I_N
        (fun y ↦ ‖Manifold.mgradient I_N f y‖⁻¹ • Manifold.mgradient I_N f y) (φ p) := by
  rw [finrank_mul_riemannianMeanCurvature p _ hd]
  set G : Π y : N, TangentSpace I_N y := Manifold.mgradient I_N f
  have hnorm_pos : 0 < ‖G (φ p)‖ := norm_pos_iff.mpr hgrad_ne
  have hnorm_ne : ‖G (φ p)‖ ≠ 0 := hnorm_pos.ne'
  set ν : TangentSpace I_N (φ p) := -(‖G (φ p)‖⁻¹ • G (φ p))
  have hf_at : ContMDiffAt I_N 𝓘(ℝ) 2 f (φ p) := hf.contMDiffAt (hU.mem_nhds hpU)
  have hf_diff : MDifferentiableAt I_N 𝓘(ℝ) f (φ p) := hf_at.mdifferentiableAt (by norm_num)
  have hφ_diff : MDifferentiableAt I_M I_N φ p := hφ.mdifferentiableAt (by norm_num) p
  have hdfφ : mfderiv I_M 𝓘(ℝ, ℝ) (f ∘ φ) p = 0 := by
    have h1 : HasMFDerivAt I_M 𝓘(ℝ, ℝ) (fun _ : M ↦ (0 : ℝ)) p 0 := hasMFDerivAt_const 0 p
    exact (h1.congr_of_eventuallyEq hlevel).mfderiv
  have hG_orth : G (φ p) ∈ (LinearMap.range (mfderiv I_M I_N φ p).toLinearMap)ᗮ := by
    rw [Submodule.mem_orthogonal]
    rintro _ ⟨v, rfl⟩
    change inner ℝ (mfderiv I_M I_N φ p v) (G (φ p)) = 0
    rw [real_inner_comm, Manifold.inner_mgradient]
    change mfderiv I_N 𝓘(ℝ, ℝ) f (φ p) (mfderiv I_M I_N φ p v) = 0
    rw [← mfderiv_comp_apply p hf_diff hφ_diff v, hdfφ]
    rfl
  have hν_mem : ν ∈ (LinearMap.range (mfderiv I_M I_N φ p).toLinearMap)ᗮ :=
    Submodule.neg_mem _ (Submodule.smul_mem _ _ hG_orth)
  have hν_norm : ‖ν‖ = 1 := by
    simp only [ν, norm_neg, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm]
    exact inv_mul_cancel₀ hnorm_ne
  have hinner_Gν : inner ℝ (G (φ p)) ν = -‖G (φ p)‖ := by
    simp only [ν, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [hnorm_ne]
  have hΔM : Manifold.laplaceBeltrami I_M (f ∘ φ) p = 0 := by
    have hgrad_zero : Manifold.mgradient I_M (f ∘ φ) =ᶠ[𝓝 p] 0 := by
      filter_upwards [hlevel.eventuallyEq_nhds] with x hx
      have hdx : mvfderiv I_M (f ∘ φ) x = 0 := hx.mvfderiv_eq.trans mvfderiv_zero
      exact Manifold.mgradient_eq_zero_iff.mpr hdx
    have hcov := (CovariantDerivative.leviCivitaConnection I_M M).isCovariantDerivativeOnUniv
    have h0 : MDiffAt (T% (0 : Π x : M, TangentSpace I_M x)) p :=
      mdifferentiableAt_zeroSection ..
    have hT : (fun x ↦ (⟨x, Manifold.mgradient I_M (f ∘ φ) x⟩ : TangentBundle I_M M)) =ᶠ[𝓝 p]
        fun x ↦ (⟨x, (0 : Π z : M, TangentSpace I_M z) x⟩ : TangentBundle I_M M) :=
      hgrad_zero.mono fun x hx ↦ congrArg (TotalSpace.mk' E_M x) hx
    rw [Manifold.laplaceBeltrami_def, Manifold.divergence_def,
      hcov.congr_of_eventuallyEq (h0.congr_of_eventuallyEq hT) h0 Filter.univ_mem hgrad_zero,
      hcov.zero]
    simp
  have hlap := Manifold.laplaceBeltrami_ambient_eq_tangential_add_hessian_add_meanCurvature
    hφ hf_at hcodim hν_mem hν_norm
  rw [hΔM, zero_add, hinner_Gν] at hlap
  have hG_cm : ContMDiffAt I_N I_N.tangent 1 (fun y ↦ (⟨y, G y⟩ : TangentBundle I_N N)) (φ p) := by
    let _ : IsManifold I_N (1 + 1) N := IsManifold.of_le (n := ∞) (by simp)
    exact Manifold.contMDiffAt_mgradient (I := I_N) (n := 1)
      (by simpa only [one_add_one_eq_two] using hf_at)
  have hG_md : MDiffAt (T% G) (φ p) := hG_cm.mdifferentiableAt one_ne_zero
  let gN := Manifold.ContMDiffNondegenerateMetric.ofRiemannianBundle I_N N
  have hnorm_sq_md : MDiffAt (fun y : N ↦ inner ℝ (G y) (G y)) (φ p) := by
    have h1 := gN.mdifferentiableAt_apply hG_md hG_md
    simpa only [gN, Manifold.ContMDiffNondegenerateMetric.ofRiemannianBundle_apply] using h1
  have hinner_pos : 0 < inner ℝ (G (φ p)) (G (φ p)) := by
    rw [real_inner_self_eq_norm_sq]; positivity
  let invSqrt : ℝ → ℝ := fun s ↦ (Real.sqrt s)⁻¹
  have hinvSqrt_deriv : HasDerivAt invSqrt (-(1 / (2 * ‖G (φ p)‖ ^ 3)))
      (inner ℝ (G (φ p)) (G (φ p))) := by
    have hs_ne : inner ℝ (G (φ p)) (G (φ p)) ≠ 0 := hinner_pos.ne'
    have hsqrt_eq : Real.sqrt (inner ℝ (G (φ p)) (G (φ p))) = ‖G (φ p)‖ := by
      rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
    have hd1 : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (inner ℝ (G (φ p)) (G (φ p)))))
        (inner ℝ (G (φ p)) (G (φ p))) := Real.hasDerivAt_sqrt hs_ne
    rw [hsqrt_eq] at hd1
    have hd2 := hd1.inv hnorm_ne
    convert hd2 using 1
    rw [hsqrt_eq]
    field_simp [hnorm_ne]
  have hscale_eq : (fun y : N ↦ ‖G y‖⁻¹) = invSqrt ∘ (fun y : N ↦ inner ℝ (G y) (G y)) := by
    ext y
    change ‖G y‖⁻¹ = (Real.sqrt (inner ℝ (G y) (G y)))⁻¹
    rw [norm_eq_sqrt_real_inner]
  have hscale_md : MDiffAt (fun y : N ↦ ‖G y‖⁻¹) (φ p) := by
    rw [hscale_eq]
    exact hinvSqrt_deriv.differentiableAt.mdifferentiableAt.comp (φ p) hnorm_sq_md
  have hdiv_smul := Manifold.divergence_smul_function I_N (fun y : N ↦ ‖G y‖⁻¹) G (φ p)
    hscale_md hG_md
  have hd_inner : mvfderiv I_N (fun y : N ↦ inner ℝ (G y) (G y)) (φ p) (G (φ p)) =
      2 * Manifold.hessian I_N f (φ p) (G (φ p)) (G (φ p)) := by
    have hmc := (CovariantDerivative.isMetricCompatible_leviCivitaConnection I_N).mvfderiv_inner_eq
      G hG_md hG_md
    have h1 : mvfderiv I_N (fun y : N ↦ inner ℝ (G y) (G y)) (φ p) (G (φ p)) =
        inner ℝ (CovariantDerivative.leviCivitaConnection I_N N G (φ p) (G (φ p))) (G (φ p)) +
          inner ℝ (G (φ p)) (CovariantDerivative.leviCivitaConnection I_N N G (φ p) (G (φ p))) := by
      simpa only [Function.comp_apply] using hmc
    rw [h1, Manifold.hessian_def]
    dsimp only [G]
    rw [real_inner_comm (Manifold.mgradient I_N f (φ p))]
    ring
  have hd_scale : mvfderiv I_N (fun y : N ↦ ‖G y‖⁻¹) (φ p) (G (φ p)) =
      -(1 / (2 * ‖G (φ p)‖ ^ 3)) *
        (2 * Manifold.hessian I_N f (φ p) (G (φ p)) (G (φ p))) := by
    rw [hscale_eq]
    have hcomp := TauCeti.mvfderiv_comp_apply_of_differentiableAt (I := I_N)
      (g := fun y : N ↦ inner ℝ (G y) (G y)) (φ := invSqrt)
      hinvSqrt_deriv.differentiableAt hnorm_sq_md (G (φ p))
    rw [hinvSqrt_deriv.hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_apply,
      smul_eq_mul, hd_inner] at hcomp
    linarith [hcomp]
  have hG_eq_smul_ν : G (φ p) = (-‖G (φ p)‖) • ν := by
    dsimp only [ν]
    rw [smul_neg, neg_smul, neg_neg, smul_smul, mul_inv_cancel₀ hnorm_ne, one_smul]
  have hhess_G : Manifold.hessian I_N f (φ p) (G (φ p)) (G (φ p)) =
      ‖G (φ p)‖ ^ 2 * Manifold.hessian I_N f (φ p) ν ν := by
    rw [Manifold.hessian_def, Manifold.hessian_def]
    conv_lhs => rw [hG_eq_smul_ν]
    rw [map_smul, real_inner_smul_left, real_inner_smul_right]
    ring
  change Manifold.scalarMeanCurvature I_M I_N φ p ν = -Manifold.divergence I_N
    ((fun y : N ↦ ‖G y‖⁻¹) • G) (φ p)
  rw [hdiv_smul, hd_scale, hhess_G, ← Manifold.laplaceBeltrami_def I_N f (φ p), hlap]
  field_simp [hnorm_ne]
  ring

end RiemannianLevelSet

section NormalSign

variable
  {E_M : Type*} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M]
  {H_M : Type*} [TopologicalSpace H_M] {I_M : ModelWithCorners ℝ E_M H_M}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H_M M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I_M x)]
  {E_N : Type*} [NormedAddCommGroup E_N] [NormedSpace ℝ E_N] [FiniteDimensional ℝ E_N]
  {H_N : Type*} [TopologicalSpace H_N] {I_N : ModelWithCorners ℝ E_N H_N}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H_N N] [IsManifold I_N 2 N]
  [RiemannianBundle (fun y : N ↦ TangentSpace I_N y)]

/-- Any unit normal vector to a codimension-one isometric immersion agrees up to sign with
`-∇f / ‖∇f‖` whenever `f ∘ φ = 0` near `p` and `∇f(φ p) ≠ 0`. -/
theorem eq_or_eq_neg_of_unit_normal_codim_one
    {φ : M → N} (hφ : IsIsometricImmersion I_M I_N 2 φ)
    (hcodim : Module.finrank ℝ E_N = Module.finrank ℝ E_M + 1)
    {f : N → ℝ} {p : M} (hf : MDifferentiableAt I_N 𝓘(ℝ) f (φ p))
    (hlevel : (f ∘ φ) =ᶠ[𝓝 p] 0)
    (hgrad_ne : Manifold.mgradient I_N f (φ p) ≠ 0)
    {ν : TangentSpace I_N (φ p)}
    (hν_mem : ν ∈ (LinearMap.range (mfderiv I_M I_N φ p).toLinearMap)ᗮ)
    (hν_norm : ‖ν‖ = 1) :
    ν = -(‖Manifold.mgradient I_N f (φ p)‖⁻¹ • Manifold.mgradient I_N f (φ p)) ∨
      ν = ‖Manifold.mgradient I_N f (φ p)‖⁻¹ • Manifold.mgradient I_N f (φ p) := by
  set G := Manifold.mgradient I_N f (φ p)
  have hnorm_ne : ‖G‖ ≠ 0 := (norm_pos_iff.mpr hgrad_ne).ne'
  set u : TangentSpace I_N (φ p) := ‖G‖⁻¹ • G
  have hu_norm : ‖u‖ = 1 := by
    simp only [u, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm]
    exact inv_mul_cancel₀ hnorm_ne
  have hφ_diff : MDifferentiableAt I_M I_N φ p := hφ.mdifferentiableAt (by norm_num) p
  have hdfφ : mfderiv I_M 𝓘(ℝ, ℝ) (f ∘ φ) p = 0 :=
    ((hasMFDerivAt_const (0 : ℝ) p).congr_of_eventuallyEq hlevel).mfderiv
  have hu_mem : u ∈ (LinearMap.range (mfderiv I_M I_N φ p).toLinearMap)ᗮ := by
    refine Submodule.smul_mem _ _ ?_
    rw [Submodule.mem_orthogonal]
    rintro _ ⟨v, rfl⟩
    change inner ℝ (mfderiv I_M I_N φ p v) G = 0
    rw [real_inner_comm, Manifold.inner_mgradient]
    change mfderiv I_N 𝓘(ℝ, ℝ) f (φ p) (mfderiv I_M I_N φ p v) = 0
    rw [← mfderiv_comp_apply p hf hφ_diff v, hdfφ]
    rfl
  let W := LinearMap.range (mfderiv I_M I_N φ p).toLinearMap
  have hinj : Function.Injective (mfderiv I_M I_N φ p).toLinearMap :=
    hφ.mfderiv_injective p
  have hdimW : Module.finrank ℝ W = Module.finrank ℝ E_M := by
    rw [LinearMap.finrank_range_of_inj hinj, TauCeti.finrank_tangentSpace]
  have hdimN : Module.finrank ℝ (TangentSpace I_N (φ p)) = Module.finrank ℝ E_M + 1 := by
    rw [TauCeti.finrank_tangentSpace, hcodim]
  have hdimO : Module.finrank ℝ Wᗮ = 1 := by
    have hsum := Submodule.finrank_add_finrank_orthogonal W
    omega
  have hu_ne : (⟨u, hu_mem⟩ : Wᗮ) ≠ 0 := by
    intro h0
    have : u = 0 := congrArg Subtype.val h0
    rw [this, norm_zero] at hu_norm
    norm_num at hu_norm
  have hspan : Submodule.span ℝ {(⟨u, hu_mem⟩ : Wᗮ)} = ⊤ :=
    Submodule.eq_top_of_finrank_eq
      ((finrank_span_singleton hu_ne).trans hdimO.symm)
  have hmem_span : (⟨ν, hν_mem⟩ : Wᗮ) ∈ Submodule.span ℝ {(⟨u, hu_mem⟩ : Wᗮ)} := by
    rw [hspan]; trivial
  rw [Submodule.mem_span_singleton] at hmem_span
  obtain ⟨c, hc⟩ := hmem_span
  have hν_eq : ν = c • u := (congrArg Subtype.val hc).symm
  have habs : |c| = 1 := by
    have h1 := congrArg (‖·‖) hν_eq
    rw [hν_norm, norm_smul, Real.norm_eq_abs, hu_norm, mul_one] at h1
    exact h1.symm
  rcases eq_or_eq_neg_of_abs_eq habs with rfl | rfl
  · right; simpa using hν_eq
  · left; simpa using hν_eq

end NormalSign

end

end Papers.arxiv_1002_3897
