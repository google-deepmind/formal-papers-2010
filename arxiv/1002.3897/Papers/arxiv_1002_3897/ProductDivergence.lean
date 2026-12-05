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

public import Papers.arxiv_1002_3897.LorentzianDefs

import PaperLib.Geometry.Hyperbolic.UpperHalfSpace
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic

/-!
# Coordinate Gradients and Normalized Divergence Identities in `ℍⁿ × ℝ` and `ℍⁿ ×₁ ℝ`

This module establishes the exact coordinate gradient, squared-norm, and normalized divergence
identities for the moving-center sphere level-set function `sphereLevelFunction c k r` on
`UpperHalfSpace E × ℝ` under both the Riemannian product metric `ds² + dt²` (`ε = 1`) and the
Lorentzian product metric `ds² - dt²` (`ε = -1`), for arbitrary finite-dimensional real inner
product spaces `E` and arbitrary `C²` curves `c : ℝ → E`, `k r : ℝ → ℝ` on an open set `J ⊆ ℝ`.

## Main declarations

* `Papers.«arxiv-1002.3897».sphereDivergencePoly`: unified cubic polynomial in `x_n` governing the
  normalized divergence `S³ * div(∇f / |∇f|)` for both signatures `ε = ±1`.
* `Papers.«arxiv-1002.3897».tangentSpaceProdEquiv_mgradient_sphereLevelFunction`,
  `Papers.«arxiv-1002.3897».norm_sq_mgradient_sphereLevelFunction`,
  `Papers.«arxiv-1002.3897».norm_mgradient_sphereLevelFunction`,
  `Papers.«arxiv-1002.3897».mgradient_sphereLevelFunction_ne_zero`:
  exact Riemannian gradient coordinates and squared-norm formulas.
* `Papers.«arxiv-1002.3897».riemannian_normalized_divergence_sphereLevelFunction`,
  `Papers.«arxiv-1002.3897».riemannian_normalized_divergence_sphereLevelFunction_zero_center`:
  Riemannian normalized divergence identity extending and specializing equation `(2.2)`.
* `Papers.«arxiv-1002.3897».tangentSpaceProdEquiv_lorentzGradient_sphereLevelFunction`,
  `Papers.«arxiv-1002.3897».neg_lorentzProductMetric_lorentzGradient_sphereLevelFunction`,
  `Papers.«arxiv-1002.3897».lorentzGradient_sphereLevelFunction_ne_zero`:
  exact Lorentzian gradient coordinates, quadratic form, and nonvanishing on positive-radius
  spheres.
* `Papers.«arxiv-1002.3897».lorentzian_normalized_divergence_sphereLevelFunction`:
  repaired Lorentzian normalized divergence identity corresponding to equation `(3.2)`.

## Source correspondence

* `arXiv:1002.3897v1`, Section 2 (lines 182–219): Riemannian gradient, `|∇f|²`, and normalized
  divergence equation `(2.2)`.
* `arXiv:1002.3897v1`, Section 3 (lines 303–326): Lorentzian gradient, `-⟨∇f, ∇f⟩`, and the
  repaired normalized divergence identity corresponding to equation `(3.2)`.

## Formalization notes

Equation `(3.2)` (Section 3 of `arXiv:1002.3897v1`) contains sign and coefficient typos in the
`x_n³`, `x_n²`, and `x_n` terms inside `[...]²`. This module proves the exact repaired Lorentzian
divergence identity `sphereDivergencePoly (-1) ...`; see `## Formalization Notes` in
`Papers/arxiv-1002.3897/README.md`.
-/

public section

namespace Papers.arxiv_1002_3897

open Bundle CovariantDerivative FiberBundle Function Manifold Metric Module Set Topology
open TauCeti TauCeti.UpperHalfSpace
open scoped ContDiff InnerProductSpace Manifold Matrix RealInnerProductSpace TauCeti Topology

noncomputable section

/-! ### 1. Unified Divergence Polynomial -/

section DivergencePoly

/-- Unified cubic polynomial in `xn` governing `S³ * div(∇f / |∇f|)` along a moving-center
sphere foliation in `UpperHalfSpace E × ℝ` for signature `ε = 1` (Riemannian) and `ε = -1`
(Lorentzian). -/
def sphereDivergencePoly (ε : ℝ) (n : ℕ) (k r k' r' k'' r'' s u w xn : ℝ) : ℝ :=
  ((n - 2 : ℝ) * k * k' ^ 2 + ε * (n - 1 : ℝ) * k * r ^ 2 + 2 * k' * r * r' - r ^ 2 * k'') *
      xn ^ 3 +
    ((-2 * (n - 2 : ℝ) * k ^ 2 * k' ^ 2 + 2 * (n - 3 : ℝ) * k * k' * r * r' +
        2 * (n - 2 : ℝ) * k * k' * u +
        (k * k'' + k' ^ 2 + r' ^ 2 + s - w) * r ^ 2 - r ^ 3 * r'' + 2 * r * r' * u)) *
      xn ^ 2 +
    k * (n - 2 : ℝ) * (u + r * r' - k * k') ^ 2 * xn

/-- Definitional unfolding of `sphereDivergencePoly`. -/
theorem sphereDivergencePoly_def (ε : ℝ) (n : ℕ) (k r k' r' k'' r'' s u w xn : ℝ) :
    sphereDivergencePoly ε n k r k' r' k'' r'' s u w xn =
      ((n - 2 : ℝ) * k * k' ^ 2 + ε * (n - 1 : ℝ) * k * r ^ 2 + 2 * k' * r * r' - r ^ 2 * k'') *
          xn ^ 3 +
        ((-2 * (n - 2 : ℝ) * k ^ 2 * k' ^ 2 + 2 * (n - 3 : ℝ) * k * k' * r * r' +
            2 * (n - 2 : ℝ) * k * k' * u +
            (k * k'' + k' ^ 2 + r' ^ 2 + s - w) * r ^ 2 - r ^ 3 * r'' + 2 * r * r' * u)) *
          xn ^ 2 +
        k * (n - 2 : ℝ) * (u + r * r' - k * k') ^ 2 * xn := by
  rfl

/-- Algebraic assembly identity connecting `Q * divZ - (1 / 2) * ZQ` to `sphereDivergencePoly`
whenever `ySq + (xn - k)² = r²` and `ε² = 1`. -/
private theorem mul_sub_half_eq_sphereDivergencePoly
    {ε : ℝ} (hε : ε ^ 2 = 1) (n : ℕ) {k r k' r' k'' r'' s u w xn ySq : ℝ}
    (hsph : ySq + (xn - k) ^ 2 = r ^ 2) :
    let A : ℝ := u + (xn - k) * k' + r * r'
    let B : ℝ := s - w + k' ^ 2 - (xn - k) * k'' - r' ^ 2 - r * r''
    let Q : ℝ := xn ^ 2 * r ^ 2 + ε * A ^ 2
    let divZ : ℝ := 2 * xn ^ 2 + (n - 2 : ℝ) * k * xn + ε * B
    let ZQ : ℝ :=
      2 * xn ^ 4 * ySq + 2 * ε * xn ^ 2 * A * u +
        xn ^ 2 * (xn - k) * (2 * xn * r ^ 2 + 2 * xn ^ 2 * (xn - k) + 2 * ε * A * k') +
        (-ε * A) * (-2 * xn ^ 2 * (u + (xn - k) * k') - 2 * ε * A * B)
    ε * (Q * divZ - (1 / 2 : ℝ) * ZQ) =
      sphereDivergencePoly ε n k r k' r' k'' r'' s u w xn := by
  intro A B Q divZ ZQ
  have hySq : ySq = r ^ 2 - (xn - k) ^ 2 := by linarith
  rw [sphereDivergencePoly_def]
  dsimp only [Q, divZ, ZQ, A, B]
  rw [hySq]
  rcases sq_eq_one_iff.mp hε with rfl | rfl <;> ring

end DivergencePoly

/-! ### 2. Global Chart Infrastructure on `UpperHalfSpace E × ℝ` -/

private abbrev ModelP (E : Type*) := WithLp 2 (E × ℝ) × ℝ

private abbrev I_P (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  𝓘(ℝ, WithLp 2 (E × ℝ)).prod 𝓘(ℝ, ℝ)

section GlobalChart

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private abbrev ambientVec {q : UpperHalfSpace E × ℝ} (v : TangentSpace (I_P E) q) : ModelP E :=
  (tangentSpaceCastModel 𝓘(ℝ, WithLp 2 (E × ℝ)) q.1 (Manifold.tangentSpaceProdEquiv q v).1,
    NormedSpace.fromTangentSpace q.2 (Manifold.tangentSpaceProdEquiv q v).2)

private abbrev π₁L : ModelP E →L[ℝ] WithLp 2 (E × ℝ) :=
  ContinuousLinearMap.fst ℝ (WithLp 2 (E × ℝ)) ℝ

private abbrev πEL : ModelP E →L[ℝ] E := (WithLp.fstL 2 ℝ E ℝ).comp π₁L
private abbrev πhL : ModelP E →L[ℝ] ℝ := (WithLp.sndL 2 ℝ E ℝ).comp π₁L
private abbrev πtL : ModelP E →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ (WithLp 2 (E × ℝ)) ℝ

private theorem ambientVec_eq_self {q : UpperHalfSpace E × ℝ} (v : TangentSpace (I_P E) q) :
    ambientVec v = v := by
  dsimp only [ambientVec]
  rw [Manifold.tangentSpaceProdEquiv_apply, NormedSpace.fromTangentSpace_apply]
  rfl

private theorem ambientVec_smul {q : UpperHalfSpace E × ℝ} (a : ℝ)
    (v : TangentSpace (I_P E) q) :
    ambientVec (a • v) = a • ambientVec v := by
  dsimp only [ambientVec]
  rw [map_smul, Prod.smul_fst, Prod.smul_snd, map_smul, map_smul]
  rfl

omit [InnerProductSpace ℝ E] in
private theorem mem_chartAt_source_prod (α q : UpperHalfSpace E × ℝ) :
    q ∈ (chartAt (ModelProd (WithLp 2 (E × ℝ)) ℝ) α).source := by
  simp only [prodChartedSpace_chartAt, OpenPartialHomeomorph.prod_source, mem_prod,
    PaperLib.Hyperbolic.UpperHalfSpace.chartAt_source_eq_univ, chartAt_self_eq,
    OpenPartialHomeomorph.refl_source, mem_univ, and_self]

private theorem extChartAt_upperHalfSpace_apply (a x : UpperHalfSpace E) :
    extChartAt 𝓘(ℝ, WithLp 2 (E × ℝ)) a x = (x : WithLp 2 (E × ℝ)) := by
  simp only [extChartAt_coe, modelWithCornersSelf_coe, Function.comp_apply, id_eq,
    UpperHalfSpace.chartAt_apply]

omit [InnerProductSpace ℝ E] in
private theorem mem_chartAt_target_upperHalfSpace (a : UpperHalfSpace E)
    {v : WithLp 2 (E × ℝ)} (hv : 0 < v.snd) :
    v ∈ (chartAt (WithLp 2 (E × ℝ)) a).target := by
  let e := chartAt (WithLp 2 (E × ℝ)) a
  have hms := e.map_source (by
    rw [PaperLib.Hyperbolic.UpperHalfSpace.chartAt_source_eq_univ]
    exact mem_univ (mk v hv))
  rwa [(UpperHalfSpace.chartAt_apply a _).trans (UpperHalfSpace.coe_mk v hv)] at hms

private theorem mvfderiv_eq_fderiv_ambient {F : ModelP E → ℝ} {g : UpperHalfSpace E × ℝ → ℝ}
    (hg : ∀ q : UpperHalfSpace E × ℝ, g q = F ((q.1 : WithLp 2 (E × ℝ)), q.2))
    {q : UpperHalfSpace E × ℝ} {L : ModelP E →L[ℝ] ℝ}
    (hF : HasFDerivAt F L ((q.1 : WithLp 2 (E × ℝ)), q.2))
    (v : TangentSpace (I_P E) q) :
    mvfderiv (I_P E) g q v = L (ambientVec v) := by
  have hext : extChartAt (I_P E) q q = ((q.1 : WithLp 2 (E × ℝ)), q.2) := by
    rw [TauCeti.extChartAt_prod_modelSpace_apply, extChartAt_upperHalfSpace_apply]
  have hcomp_ev : (g ∘ (extChartAt (I_P E) q).symm) =ᶠ[𝓝 (extChartAt (I_P E) q q)] F := by
    have hopen : IsOpen {z : ModelP E | 0 < z.1.snd} :=
      isOpen_lt continuous_const ((WithLp.continuous_snd 2 E ℝ).comp continuous_fst)
    have hmem : extChartAt (I_P E) q q ∈ {z : ModelP E | 0 < z.1.snd} := by
      rw [hext]; change 0 < (q.1 : WithLp 2 (E × ℝ)).snd
      rw [UpperHalfSpace.snd_coe]; exact UpperHalfSpace.height_pos q.1
    filter_upwards [hopen.mem_nhds hmem] with z hz
    have h1 : (((extChartAt (I_P E) q).symm z).1 : WithLp 2 (E × ℝ)) = z.1 := by
      rw [TauCeti.extChartAt_prod_modelSpace_symm_apply]
      simpa only [extChartAt_coe_symm, modelWithCornersSelf_coe_symm, Function.comp_apply,
        id_eq, ← UpperHalfSpace.chartAt_apply q.1] using
        (chartAt (WithLp 2 (E × ℝ)) q.1).right_inv (mem_chartAt_target_upperHalfSpace q.1 hz)
    have h2 : ((extChartAt (I_P E) q).symm z).2 = z.2 := by
      rw [TauCeti.extChartAt_prod_modelSpace_symm_apply]
    simp only [Function.comp_apply, hg, h1, h2]
  have hfd : fderiv ℝ (g ∘ (extChartAt (I_P E) q).symm) (extChartAt (I_P E) q q) = L :=
    ((by rwa [hext] :
      HasFDerivAt F L (extChartAt (I_P E) q q)).congr_of_eventuallyEq hcomp_ev).fderiv
  rw [TauCeti.mvfderiv_eq_fderiv_comp_extChartAt_symm (I := I_P E) (f := g) (x := q), hfd]
  exact congrArg L (ambientVec_eq_self v).symm

private theorem symmL_trivializationAt_upperHalfSpace (a x : UpperHalfSpace E)
    (v : WithLp 2 (E × ℝ)) :
    tangentSpaceCastModel 𝓘(ℝ, WithLp 2 (E × ℝ)) x
      ((trivializationAt (WithLp 2 (E × ℝ)) (TangentSpace 𝓘(ℝ, WithLp 2 (E × ℝ))) a).symmL
        ℝ x v) = v := by
  let e := chartAt (WithLp 2 (E × ℝ)) a
  have hx : x ∈ e.source := by
    rw [PaperLib.Hyperbolic.UpperHalfSpace.chartAt_source_eq_univ]
    exact mem_univ x
  have htgt : (x : WithLp 2 (E × ℝ)) ∈ e.target :=
    mem_chartAt_target_upperHalfSpace a (by rw [UpperHalfSpace.snd_coe]; exact height_pos x)
  have hleft : e.symm (x : WithLp 2 (E × ℝ)) = x := by
    rw [← UpperHalfSpace.chartAt_apply a x]; exact e.left_inv hx
  have hmd : MDifferentiableAt 𝓘(ℝ, WithLp 2 (E × ℝ)) 𝓘(ℝ, WithLp 2 (E × ℝ))
      e.symm (x : WithLp 2 (E × ℝ)) :=
    ((contMDiffOn_chart_symm (I := 𝓘(ℝ, WithLp 2 (E × ℝ))) (H := WithLp 2 (E × ℝ)) (x := a)
      (n := ∞)).contMDiffAt (e.open_target.mem_nhds htgt)).mdifferentiableAt (by simp)
  have hev : writtenInExtChartAt 𝓘(ℝ, WithLp 2 (E × ℝ)) 𝓘(ℝ, WithLp 2 (E × ℝ))
      (x : WithLp 2 (E × ℝ)) e.symm =ᶠ[𝓝 (x : WithLp 2 (E × ℝ))] id := by
    filter_upwards [e.open_target.mem_nhds htgt] with q hq
    simp only [writtenInExtChartAt, Function.comp_apply, extChartAt_model_space_eq_id,
      PartialEquiv.refl_symm, PartialEquiv.refl_coe, id_eq, extChartAt_coe,
      modelWithCornersSelf_coe]
    change chartAt (WithLp 2 (E × ℝ)) (e.symm (x : WithLp 2 (E × ℝ))) (e.symm q) = q
    rw [UpperHalfSpace.chartAt_apply, ← UpperHalfSpace.chartAt_apply a (e.symm q)]
    exact e.right_inv hq
  have h1 := hmd.tangentSpaceCastModel_mfderiv_apply
    (v : TangentSpace 𝓘(ℝ, WithLp 2 (E × ℝ)) (x : WithLp 2 (E × ℝ)))
  rw [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq, hev.fderiv_eq, fderiv_id,
    ContinuousLinearMap.id_apply] at h1
  rw [TangentBundle.symmL_trivializationAt hx, modelWithCornersSelf_coe, range_id,
    mfderivWithin_univ]
  have hsymm_eq :
      ((extChartAt 𝓘(ℝ, WithLp 2 (E × ℝ)) a).symm : WithLp 2 (E × ℝ) → UpperHalfSpace E) =
        e.symm := by ext z; simp [e]
  have hpt : extChartAt 𝓘(ℝ, WithLp 2 (E × ℝ)) a x = (x : WithLp 2 (E × ℝ)) :=
    extChartAt_upperHalfSpace_apply a x
  clear hx; revert h1
  generalize hy : (x : WithLp 2 (E × ℝ)) = y at hleft htgt hpt
  rw [hpt, hsymm_eq]; subst hleft; exact fun h ↦ h

private theorem ambientVec_symmL_prod (α q : UpperHalfSpace E × ℝ) (v : ModelP E) :
    ambientVec ((trivializationAt (ModelP E) (TangentSpace (I_P E)) α).symmL ℝ q v) = v := by
  dsimp only [ambientVec]
  rw [Manifold.tangentSpaceProdEquiv_symmL_trivializationAt (mem_chartAt_source_prod α q) v]
  exact Prod.ext (symmL_trivializationAt_upperHalfSpace α.1 q.1 v.1)
    (by rw [TangentBundle.symmL_model_space]; rfl)

private theorem localFrameCoeff_prod_eq [FiniteDimensional ℝ E]
    (α q : UpperHalfSpace E × ℝ) (k : Fin (Module.finrank ℝ (ModelP E)))
    (v : TangentSpace (I_P E) q) :
    (trivializationAt (ModelP E) (TangentSpace (I_P E)) α).localFrameCoeff (I_P E)
        (Module.finBasis ℝ (ModelP E)) k q v =
      (Module.finBasis ℝ (ModelP E)).repr (ambientVec v) k := by
  let e := trivializationAt (ModelP E) (TangentSpace (I_P E)) α
  have hq : q ∈ e.baseSet := by
    simpa only [e, TangentBundle.trivializationAt_baseSet] using mem_chartAt_source_prod α q
  have hv_eq : v = e.symmL ℝ q (ambientVec v) := by
    apply (Manifold.tangentSpaceProdEquiv q).injective
    have h := ambientVec_symmL_prod α q (ambientVec v)
    dsimp only [ambientVec] at h
    exact Prod.ext
      ((tangentSpaceCastModel 𝓘(ℝ, WithLp 2 (E × ℝ)) q.1).injective (congrArg Prod.fst h).symm)
      ((NormedSpace.fromTangentSpace q.2).injective (congrArg Prod.snd h).symm)
  have hread : (e ⟨q, v⟩).2 = ambientVec v := by
    conv_lhs => rw [hv_eq]
    rw [← Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ e hq,
      e.continuousLinearMapAt_symmL hq (ambientVec v)]
  simpa only [hread] using Bundle.Trivialization.localFrameCoeff_eq_coeff (I := I_P E)
    (b := Module.finBasis ℝ (ModelP E)) e hq (s := fun _ ↦ v) (i := k)

private theorem chartVolumeDensity_prod_eq [FiniteDimensional ℝ E]
    (g : Manifold.ContMDiffNondegenerateMetric (I := I_P E) (M := UpperHalfSpace E × ℝ))
    (ε : ℝ) (hε : ε ^ 2 = 1)
    (hg : ∀ (q : UpperHalfSpace E × ℝ) (u v : TangentSpace (I_P E) q),
      g q u v = inner ℝ (ambientVec u).1 (ambientVec v).1 / height q.1 ^ 2 +
        ε * ((ambientVec u).2 * (ambientVec v).2))
    (α : UpperHalfSpace E × ℝ) :
    ∃ C > 0, ∀ q : UpperHalfSpace E × ℝ,
      g.chartVolumeDensity α q =
        C * (height q.1 ^ Module.finrank ℝ (WithLp 2 (E × ℝ)))⁻¹ := by
  let V := WithLp 2 (E × ℝ)
  let N := Module.finrank ℝ V
  let b := Module.finBasis ℝ (ModelP E)
  let bV : OrthonormalBasis (Fin N) ℝ V := stdOrthonormalBasis ℝ V
  let b₀ : Module.Basis (Fin N ⊕ Unit) ℝ (ModelP E) :=
    bV.toBasis.prod (Module.Basis.singleton Unit ℝ)
  have hcard :
      Fintype.card (Fin N ⊕ Unit) = Fintype.card (Fin (Module.finrank ℝ (ModelP E))) := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit, Fintype.card_fin,
      Module.finrank_prod, Module.finrank_self]
  let e_idx : Fin N ⊕ Unit ≃ Fin (Module.finrank ℝ (ModelP E)) := Fintype.equivOfCardEq hcard
  let b₁ : Module.Basis (Fin (Module.finrank ℝ (ModelP E))) ℝ (ModelP E) := b₀.reindex e_idx
  let P := b₁.toMatrix b
  have hdetP_ne : P.det ≠ 0 := fun h0 ↦ by
    have h1 := congrArg Matrix.det (b₁.toMatrix_mul_toMatrix_flip b)
    rw [Matrix.det_mul, Matrix.det_one, h0, zero_mul] at h1; exact zero_ne_one h1
  refine ⟨|P.det|, abs_pos.mpr hdetP_ne, fun q ↦ ?_⟩
  let Bq : LinearMap.BilinForm ℝ (ModelP E) :=
    LinearMap.mk₂ ℝ (fun u v ↦ inner ℝ u.1 v.1 / height q.1 ^ 2 + ε * (u.2 * v.2))
      (fun u₁ u₂ v ↦ by simp only [Prod.fst_add, Prod.snd_add, inner_add_left]; ring)
      (fun c u v ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, real_inner_smul_left, smul_eq_mul]; ring)
      (fun u v₁ v₂ ↦ by simp only [Prod.fst_add, Prod.snd_add, inner_add_right]; ring)
      (fun c u v ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, real_inner_smul_right, smul_eq_mul]; ring)
  have hG_eq : g.chartGramMatrix α q = LinearMap.BilinForm.toMatrix b Bq := by
    ext i j
    rw [g.chartGramMatrix_apply, LinearMap.BilinForm.toMatrix_apply,
      Riemannian.Tensor.chartLocalFrame_eq_symmL, Riemannian.Tensor.chartLocalFrame_eq_symmL,
      hg q, ambientVec_symmL_prod, ambientVec_symmL_prod]; rfl
  let d : Fin (Module.finrank ℝ (ModelP E)) → ℝ :=
    fun i ↦ Sum.elim (fun _ : Fin N ↦ (height q.1 ^ 2)⁻¹) (fun _ : Unit ↦ ε) (e_idx.symm i)
  have hB1 : LinearMap.BilinForm.toMatrix b₁ Bq = Matrix.diagonal d := by
    ext i j; rw [LinearMap.BilinForm.toMatrix_apply, Matrix.diagonal_apply]
    change inner ℝ (b₁ i).1 (b₁ j).1 / height q.1 ^ 2 + ε * ((b₁ i).2 * (b₁ j).2) =
      if i = j then d i else 0
    simp only [b₁, b₀, d, Module.Basis.reindex_apply]
    rcases hi : e_idx.symm i with iV | ⟨⟩ <;> rcases hj : e_idx.symm j with jV | ⟨⟩
    · simp only [Module.Basis.prod_apply, LinearMap.coe_inl, Sum.elim_inl, Function.comp_apply,
        mul_zero, add_zero, OrthonormalBasis.coe_toBasis,
        orthonormal_iff_ite.mp bV.orthonormal iV jV, div_eq_inv_mul]
      rcases eq_or_ne i j with rfl | hij
      · have hV : iV = jV := Sum.inl.inj (hi.symm.trans hj)
        simp [hV]
      · have hV : iV ≠ jV := fun h ↦ hij (e_idx.symm.injective (hi.trans (by rw [h, hj])))
        simp [hij, hV]
    · simp [show i ≠ j from fun h ↦ by subst h; rw [hi] at hj; exact Sum.inl_ne_inr hj]
    · simp [show i ≠ j from fun h ↦ by subst h; rw [hi] at hj; exact Sum.inr_ne_inl hj]
    · simp [e_idx.symm.injective (hi.trans hj.symm)]
  have hprod_d : ∏ i : Fin (Module.finrank ℝ (ModelP E)), d i =
      ε * ((height q.1 ^ N)⁻¹) ^ 2 := by
    rw [Equiv.prod_comp e_idx.symm _, Fintype.prod_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Fintype.card_unit, pow_one, inv_pow, ← pow_mul, mul_comm 2 N, mul_comm]
  have hdetG : (g.chartGramMatrix α q).det = P.det ^ 2 * (ε * ((height q.1 ^ N)⁻¹) ^ 2) := by
    rw [hG_eq, ← LinearMap.BilinForm.toMatrix_mul_basis_toMatrix b₁ b Bq, hB1]
    simp only [Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal, hprod_d, P]; ring
  have habs_ε : |ε| = 1 := by rcases sq_eq_one_iff.mp hε with rfl | rfl <;> norm_num
  rw [g.chartVolumeDensity_def, hdetG, abs_mul, abs_mul, abs_pow, sq_abs, habs_ε, one_mul,
    abs_pow, sq_abs, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (pow_nonneg (height_pos q.1).le N))]

private theorem divVec_prod_eq_trace_sub_height [FiniteDimensional ℝ E]
    (g : Manifold.ContMDiffNondegenerateMetric (I := I_P E) (M := UpperHalfSpace E × ℝ))
    (ε : ℝ) (hε : ε ^ 2 = 1)
    (hg : ∀ (q : UpperHalfSpace E × ℝ) (u v : TangentSpace (I_P E) q),
      g q u v = inner ℝ (ambientVec u).1 (ambientVec v).1 / height q.1 ^ 2 +
        ε * ((ambientVec u).2 * (ambientVec v).2))
    {X : Π q : UpperHalfSpace E × ℝ, TangentSpace (I_P E) q}
    {F : ModelP E → ModelP E}
    (hX_coord : ∀ q : UpperHalfSpace E × ℝ, ambientVec (X q) = F ((q.1 : WithLp 2 (E × ℝ)), q.2))
    {q : UpperHalfSpace E × ℝ}
    (hX_md : MDifferentiableAt (I_P E) (I_P E).tangent
      (fun z ↦ (⟨z, X z⟩ : TangentBundle (I_P E) (UpperHalfSpace E × ℝ))) q)
    {DF : ModelP E →L[ℝ] ModelP E} (hF : HasFDerivAt F DF ((q.1 : WithLp 2 (E × ℝ)), q.2)) :
    Manifold.divVec g.leviCivitaConnection X q =
      LinearMap.trace ℝ (ModelP E) DF.toLinearMap -
        (Module.finrank ℝ (WithLp 2 (E × ℝ)) : ℝ) * (height q.1)⁻¹ *
          (F ((q.1 : WithLp 2 (E × ℝ)), q.2)).1.snd := by
  let N : ℕ := Module.finrank ℝ (WithLp 2 (E × ℝ))
  let b := Module.finBasis ℝ (ModelP E)
  obtain ⟨C, hC_pos, hρ⟩ := chartVolumeDensity_prod_eq g ε hε hg q
  have hbase : q ∈ (trivializationAt (ModelP E) (TangentSpace (I_P E)) q).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet] using mem_chartAt_source_prod q q
  have hmul := g.chartVolumeDensity_mul_divVec q hbase hX_md
  let ρF : ModelP E → ℝ := fun z ↦ C * (z.1.snd ^ N)⁻¹
  have hρ_eq : ∀ p, g.chartVolumeDensity q p = ρF ((p.1 : WithLp 2 (E × ℝ)), p.2) := fun p ↦ by
    rw [hρ p]; simp only [ρF, UpperHalfSpace.snd_coe, N]
  have hht_ne : height q.1 ≠ 0 := (height_pos q.1).ne'
  have hρ_pos : 0 < g.chartVolumeDensity q q := by
    rw [hρ q]; have := height_pos q.1; positivity
  have hρ_deriv : HasFDerivAt ρF
      ((-C * (N : ℝ) * (height q.1 ^ (N + 1))⁻¹) • πhL) ((q.1 : WithLp 2 (E × ℝ)), q.2) := by
    have hpow : HasDerivAt (fun s : ℝ ↦ C * (s ^ N)⁻¹)
        (-C * (N : ℝ) * (height q.1 ^ (N + 1))⁻¹) (height q.1) := by
      refine (((hasDerivAt_pow N (height q.1)).inv
        (pow_ne_zero N hht_ne)).const_mul C).congr_deriv ?_
      cases N with
      | zero => simp
      | succ m =>
        simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
        field_simp [hht_ne]; ring
    have hcomp_eq : ρF = (fun s : ℝ ↦ C * (s ^ N)⁻¹) ∘ πhL := by
      ext z
      simp only [Function.comp_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst', WithLp.sndL_apply, ρF]
    rw [hcomp_eq]
    exact hpow.comp_hasFDerivAt_of_eq ((q.1 : WithLp 2 (E × ℝ)), q.2) (πhL (E := E)).hasFDerivAt
      (UpperHalfSpace.snd_coe q.1).symm
  have hterm : ∀ k : Fin (Module.finrank ℝ (ModelP E)),
      mvfderiv (I_P E) (fun z ↦ g.chartVolumeDensity q z *
        (trivializationAt (ModelP E) (TangentSpace (I_P E)) q).localFrameCoeff
          (I_P E) b k z (X z))
        q (Riemannian.Tensor.chartLocalFrame (I := I_P E) q k q) =
      g.chartVolumeDensity q q * (b.repr (DF (b k)) k) -
        g.chartVolumeDensity q q * ((N : ℝ) * (height q.1)⁻¹ * (b k).1.snd *
          b.repr (F ((q.1 : WithLp 2 (E × ℝ)), q.2)) k) := by
    intro k
    let fk : ModelP E → ℝ := fun z ↦ b.repr (F z) k
    have hfk : HasFDerivAt fk ((b.coord k).toContinuousLinearMap.comp DF)
        ((q.1 : WithLp 2 (E × ℝ)), q.2) :=
      (b.coord k).toContinuousLinearMap.hasFDerivAt.comp ((q.1 : WithLp 2 (E × ℝ)), q.2) hF
    rw [mvfderiv_eq_fderiv_ambient
      (fun p ↦ by rw [hρ_eq p, localFrameCoeff_prod_eq q p k (X p), hX_coord p]; rfl)
      (hρ_deriv.mul hfk),
      show ambientVec (Riemannian.Tensor.chartLocalFrame (I := I_P E) q k q) = b k by
        rw [Riemannian.Tensor.chartLocalFrame_eq_symmL, ambientVec_symmL_prod]]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', WithLp.sndL_apply,
      LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply, smul_eq_mul, fk]
    rw [hρ q, show ρF ((q.1 : WithLp 2 (E × ℝ)), q.2) = C * (height q.1 ^ N)⁻¹ by
      simp only [ρF, UpperHalfSpace.snd_coe], pow_succ, mul_inv]
    ring
  rw [Finset.sum_congr rfl (fun k _ ↦ hterm k), Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum] at hmul
  have htr : ∑ k : Fin (Module.finrank ℝ (ModelP E)), b.repr (DF (b k)) k =
      LinearMap.trace ℝ (ModelP E) DF.toLinearMap := by
    rw [LinearMap.trace_eq_matrix_trace ℝ b DF.toLinearMap, Matrix.trace]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [LinearMap.toMatrix_apply]
  have hsnd_sum : ∑ k : Fin (Module.finrank ℝ (ModelP E)),
        (N : ℝ) * (height q.1)⁻¹ * (b k).1.snd *
          b.repr (F ((q.1 : WithLp 2 (E × ℝ)), q.2)) k =
      (N : ℝ) * (height q.1)⁻¹ * (F ((q.1 : WithLp 2 (E × ℝ)), q.2)).1.snd := by
    have h2 := congrArg πhL (b.sum_repr (F ((q.1 : WithLp 2 (E × ℝ)), q.2)))
    rw [map_sum] at h2
    have h1 : ∑ k : Fin (Module.finrank ℝ (ModelP E)),
          b.repr (F ((q.1 : WithLp 2 (E × ℝ)), q.2)) k * (b k).1.snd =
        (F ((q.1 : WithLp 2 (E × ℝ)), q.2)).1.snd := by
      simpa only [map_smul, smul_eq_mul, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst', WithLp.sndL_apply] using h2
    calc ∑ k : Fin (Module.finrank ℝ (ModelP E)),
          (N : ℝ) * (height q.1)⁻¹ * (b k).1.snd *
            b.repr (F ((q.1 : WithLp 2 (E × ℝ)), q.2)) k
        = (N : ℝ) * (height q.1)⁻¹ * ∑ k : Fin (Module.finrank ℝ (ModelP E)),
            b.repr (F ((q.1 : WithLp 2 (E × ℝ)), q.2)) k * (b k).1.snd := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
      _ = _ := by rw [h1]
  rw [htr, hsnd_sum, ← mul_sub] at hmul
  exact mul_left_cancel₀ hρ_pos.ne' hmul

end GlobalChart

/-! ### 3. Unified Gradient and Normalized Divergence of `sphereLevelFunction` -/

section UnifiedSphereCalculus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private def sphereLevelAmbient (c : ℝ → E) (k r : ℝ → ℝ) (z : ModelP E) : ℝ :=
  ‖z.1.fst - c z.2‖ ^ 2 + (z.1.snd - k z.2) ^ 2 - r z.2 ^ 2

private theorem hasFDerivAt_comp_snd_real {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} {t : ℝ} (hf : DifferentiableAt ℝ f t) (z₁ : WithLp 2 (E × ℝ)) :
    HasFDerivAt (fun z : ModelP E ↦ f z.2)
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv f t)).comp πtL) (z₁, t) :=
  hf.hasDerivAt.hasFDerivAt.comp (z₁, t) (πtL (E := E)).hasFDerivAt

private theorem hasFDerivAt_comp_snd_scalar {f : ℝ → ℝ} {t : ℝ} (hf : DifferentiableAt ℝ f t)
    (z₁ : WithLp 2 (E × ℝ)) :
    HasFDerivAt (fun z : ModelP E ↦ f z.2) ((deriv f t) • πtL) (z₁, t) :=
  hf.hasDerivAt.comp_hasFDerivAt (z₁, t) (πtL (E := E)).hasFDerivAt

private theorem hasFDerivAt_sq_of_hasFDerivAt {f : ModelP E → ℝ} {L : ModelP E →L[ℝ] ℝ}
    {p : ModelP E} (hf : HasFDerivAt f L p) :
    HasFDerivAt (fun z ↦ f z ^ 2) ((2 * f p) • L) p :=
  ((hasDerivAt_pow 2 (f p)).comp_hasFDerivAt p hf).congr_fderiv
    (by ext v <;> simp [smul_apply])

private theorem hasFDerivAt_sphereLevelAmbient {c : ℝ → E} {k r : ℝ → ℝ} {t : ℝ}
    (hc : DifferentiableAt ℝ c t) (hk : DifferentiableAt ℝ k t) (hr : DifferentiableAt ℝ r t)
    (z₁ : WithLp 2 (E × ℝ)) :
    let y : E := z₁.fst - c t
    let A : ℝ := inner ℝ y (deriv c t) + (z₁.snd - k t) * deriv k t + r t * deriv r t
    HasFDerivAt (sphereLevelAmbient c k r)
      ((2 : ℝ) • ((innerSL ℝ y).comp πEL) + (2 * (z₁.snd - k t)) • πhL + (-2 * A) • πtL)
      (z₁, t) := by
  intro y A
  have ht1 := ((πEL (E := E)).hasFDerivAt.sub (hasFDerivAt_comp_snd_real hc z₁)).norm_sq
  have ht2 := hasFDerivAt_sq_of_hasFDerivAt
    ((πhL (E := E)).hasFDerivAt.sub (hasFDerivAt_comp_snd_scalar hk z₁))
  have ht3 := hasFDerivAt_sq_of_hasFDerivAt (hasFDerivAt_comp_snd_scalar hr z₁)
  refine ((ht1.add ht2).sub ht3).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  dsimp only [π₁L, πEL, πhL, πtL]
  simp only [Pi.sub_apply, sub_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.smulRight_apply, one_apply_eq_self, WithLp.fstL_apply, WithLp.sndL_apply,
    innerSL_apply_apply, smul_eq_mul]
  have hip : inner ℝ (z₁.fst - c t) (v.1.fst - v.2 • deriv c t) =
      inner ℝ y v.1.fst - v.2 * inner ℝ y (deriv c t) := by
    rw [inner_sub_right, real_inner_smul_right]
  rw [hip]
  dsimp only [y, A]
  ring

private theorem mvfderiv_sphereLevelFunction_apply {c : ℝ → E} {k r : ℝ → ℝ}
    {x : UpperHalfSpace E} {t : ℝ}
    (hc : DifferentiableAt ℝ c t) (hk : DifferentiableAt ℝ k t) (hr : DifferentiableAt ℝ r t)
    (v : TangentSpace (I_P E) (x, t)) :
    let y : E := (x : WithLp 2 (E × ℝ)).fst - c t
    let xn : ℝ := height x
    let A : ℝ := inner ℝ y (deriv c t) + (xn - k t) * deriv k t + r t * deriv r t
    mvfderiv (I_P E) (sphereLevelFunction c k r) (x, t) v =
      2 * inner ℝ y (ambientVec v).1.fst + 2 * (xn - k t) * (ambientVec v).1.snd -
        2 * A * (ambientVec v).2 := by
  intro y xn A
  have hEq : ∀ q : UpperHalfSpace E × ℝ,
      sphereLevelFunction c k r q = sphereLevelAmbient c k r ((q.1 : WithLp 2 (E × ℝ)), q.2) :=
    fun q ↦ by rw [sphereLevelFunction_def, sphereLevelAmbient, UpperHalfSpace.snd_coe]
  rw [mvfderiv_eq_fderiv_ambient hEq
    (hasFDerivAt_sphereLevelAmbient hc hk hr (x : WithLp 2 (E × ℝ))) v]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', WithLp.fstL_apply, WithLp.sndL_apply, innerSL_apply_apply,
    smul_eq_mul, UpperHalfSpace.snd_coe, y, xn, A]
  ring

private theorem pseudoGradient_sphereLevelFunction_coord [FiniteDimensional ℝ E]
    (g : Manifold.ContMDiffNondegenerateMetric (I := I_P E) (M := UpperHalfSpace E × ℝ))
    (ε : ℝ) (hε : ε ^ 2 = 1)
    (hg : ∀ (q : UpperHalfSpace E × ℝ) (u v : TangentSpace (I_P E) q),
      g q u v = inner ℝ (ambientVec u).1 (ambientVec v).1 / height q.1 ^ 2 +
        ε * ((ambientVec u).2 * (ambientVec v).2))
    {c : ℝ → E} {k r : ℝ → ℝ} (x : UpperHalfSpace E) {t : ℝ}
    (hc : DifferentiableAt ℝ c t) (hk : DifferentiableAt ℝ k t) (hr : DifferentiableAt ℝ r t) :
    let y : E := (x : WithLp 2 (E × ℝ)).fst - c t
    let xn : ℝ := height x
    let A : ℝ := inner ℝ y (deriv c t) + (xn - k t) * deriv k t + r t * deriv r t
    ambientVec (pseudoGradient g (sphereLevelFunction c k r) (x, t)) =
      (WithLp.toLp 2 ((2 * xn ^ 2) • y, 2 * xn ^ 2 * (xn - k t)), -2 * ε * A) := by
  intro y xn A
  let w : TangentSpace (I_P E) (x, t) :=
    (Manifold.tangentSpaceProdEquiv (x, t)).symm
      ((tangentSpaceCastModel 𝓘(ℝ, WithLp 2 (E × ℝ)) x).symm
          (WithLp.toLp 2 ((2 * xn ^ 2) • y, 2 * xn ^ 2 * (xn - k t))),
        (NormedSpace.fromTangentSpace t).symm (-2 * ε * A))
  have hw_amb :
      ambientVec w = (WithLp.toLp 2 ((2 * xn ^ 2) • y, 2 * xn ^ 2 * (xn - k t)), -2 * ε * A) := by
    simp only [w, ambientVec, ContinuousLinearEquiv.apply_symm_apply]
  have hw_eq : pseudoGradient g (sphereLevelFunction c k r) (x, t) = w := by
    refine sub_eq_zero.mp ((g.nondegenerate (x, t)).1 _ fun v ↦ ?_)
    change (g.toContMDiffSection (x, t)).toBilinForm
      (pseudoGradient g (sphereLevelFunction c k r) (x, t) - w) v = 0
    rw [map_sub, LinearMap.sub_apply]
    change g (x, t) (pseudoGradient g (sphereLevelFunction c k r) (x, t)) v - g (x, t) w v = 0
    rw [apply_pseudoGradient, mvfderiv_sphereLevelFunction_apply hc hk hr v,
      hg (x, t) w v, hw_amb, WithLp.prod_inner_apply]
    simp only [real_inner_smul_left, RCLike.inner_apply, conj_trivial]
    have hxn_ne : xn ≠ 0 := (height_pos x).ne'
    change 2 * inner ℝ y (ambientVec v).1.fst + 2 * (xn - k t) * (ambientVec v).1.snd -
        2 * A * (ambientVec v).2 -
      ((2 * xn ^ 2 * inner ℝ y (ambientVec v).1.fst +
          (ambientVec v).1.snd * (2 * xn ^ 2 * (xn - k t))) / xn ^ 2 +
        ε * (-2 * ε * A * (ambientVec v).2)) = 0
    field_simp [hxn_ne]
    linear_combination (2 * A * (ambientVec v).2) * hε
  rw [hw_eq, hw_amb]

private def halfGradAmbient (ε : ℝ) (c : ℝ → E) (k r : ℝ → ℝ) (z : ModelP E) : ModelP E :=
  let y : E := z.1.fst - c z.2
  let xn : ℝ := z.1.snd
  let A : ℝ := inner ℝ y (deriv c z.2) + (xn - k z.2) * deriv k z.2 + r z.2 * deriv r z.2
  (WithLp.toLp 2 (xn ^ 2 • y, xn ^ 2 * (xn - k z.2)), -ε * A)

private theorem trace_modelP_eq [FiniteDimensional ℝ E] (L : ModelP E →ₗ[ℝ] ModelP E) :
    let ιE : E →ₗ[ℝ] ModelP E :=
      (LinearMap.inl ℝ (WithLp 2 (E × ℝ)) ℝ).comp
        ((WithLp.linearEquiv 2 ℝ (E × ℝ)).symm.toLinearMap.comp (LinearMap.inl ℝ E ℝ))
    let πE : ModelP E →ₗ[ℝ] E :=
      (LinearMap.fst ℝ E ℝ).comp
        ((WithLp.linearEquiv 2 ℝ (E × ℝ)).toLinearMap.comp (LinearMap.fst ℝ (WithLp 2 (E × ℝ)) ℝ))
    LinearMap.trace ℝ (ModelP E) L =
      LinearMap.trace ℝ E (πE.comp (L.comp ιE)) +
        (L (WithLp.toLp 2 (0, 1), 0)).1.snd + (L (0, 1)).2 := by
  intro ιE πE
  let e_iso : ModelP E ≃ₗ[ℝ] (E × ℝ) × ℝ :=
    (WithLp.linearEquiv 2 ℝ (E × ℝ)).prodCongr (LinearEquiv.refl ℝ ℝ)
  let M : (E × ℝ) × ℝ →ₗ[ℝ] (E × ℝ) × ℝ :=
    e_iso.toLinearMap.comp (L.comp e_iso.symm.toLinearMap)
  rw [(LinearMap.trace_conj' L e_iso).symm]
  change LinearMap.trace ℝ ((E × ℝ) × ℝ) M = _
  let bE := Module.finBasis ℝ E
  let b1 := bE.prod (Module.Basis.singleton Unit ℝ)
  let b := b1.prod (Module.Basis.singleton Unit ℝ)
  rw [LinearMap.trace_eq_matrix_trace ℝ b M, Matrix.trace]
  simp only [Matrix.diag_apply, Fintype.sum_sum_type, Fintype.sum_unique]
  have hE : ∑ i : Fin (Module.finrank ℝ E),
        LinearMap.toMatrix b b M (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inl i)) =
      LinearMap.trace ℝ E (πE.comp (L.comp ιE)) := by
    rw [LinearMap.trace_eq_matrix_trace ℝ bE (πE.comp (L.comp ιE)), Matrix.trace]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, b, b1, Module.Basis.prod_apply,
      Sum.elim_inl, Function.comp_apply, LinearMap.coe_inl, Module.Basis.prod_repr_inl]
    have h1 : e_iso.symm ((bE i, (0 : ℝ)), (0 : ℝ)) = ιE (bE i) := rfl
    have h2 : ∀ z : ModelP E, (e_iso z).1.1 = πE z := fun _ ↦ rfl
    simp only [M, LinearMap.comp_apply, LinearEquiv.coe_coe, h1, h2]
  have hH : LinearMap.toMatrix b b M (Sum.inl (Sum.inr ())) (Sum.inl (Sum.inr ())) =
      (L (WithLp.toLp 2 (0, 1), 0)).1.snd := by
    simp only [LinearMap.toMatrix_apply, b, b1, Module.Basis.prod_apply, Sum.elim_inl,
      Sum.elim_inr, Function.comp_apply, LinearMap.coe_inl, LinearMap.coe_inr,
      Module.Basis.prod_repr_inl, Module.Basis.prod_repr_inr, Module.Basis.singleton_apply,
      Module.Basis.singleton_repr]
    have h1 : e_iso.symm (((0 : E), (1 : ℝ)), (0 : ℝ)) = (WithLp.toLp 2 (0, 1), 0) := rfl
    have h2 : ∀ z : ModelP E, (e_iso z).1.2 = z.1.snd := fun _ ↦ rfl
    simp only [M, LinearMap.comp_apply, LinearEquiv.coe_coe, h1, h2]
  have hT : LinearMap.toMatrix b b M (Sum.inr ()) (Sum.inr ()) = (L (0, 1)).2 := by
    simp only [LinearMap.toMatrix_apply, b, Module.Basis.prod_apply, Sum.elim_inr,
      Function.comp_apply, LinearMap.coe_inr, Module.Basis.prod_repr_inr,
      Module.Basis.singleton_apply, Module.Basis.singleton_repr]
    have h1 : e_iso.symm ((0 : E × ℝ), (1 : ℝ)) = (0, 1) := rfl
    have h2 : ∀ z : ModelP E, (e_iso z).2 = z.2 := fun _ ↦ rfl
    simp only [M, LinearMap.comp_apply, LinearEquiv.coe_coe, h1, h2]
  rw [hE, hH, hT]

private theorem differentiableAt_and_deriv_of_contDiffOn_two {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : ℝ → F} {J : Set ℝ} (hJ : IsOpen J) {t : ℝ} (ht : t ∈ J)
    (hf : ContDiffOn ℝ 2 f J) :
    DifferentiableAt ℝ f t ∧ DifferentiableAt ℝ (deriv f) t := by
  have hf_at : ContDiffAt ℝ 2 f t := hf.contDiffAt (hJ.mem_nhds ht)
  refine ⟨hf_at.differentiableAt (by norm_num), ?_⟩
  exact ((ContinuousLinearMap.apply ℝ F (1 : ℝ)).contDiff.contDiffAt.comp t
    (hf_at.fderiv_right (m := 1) (by norm_num))).differentiableAt one_ne_zero

private theorem hasFDerivAt_A_ambient {c : ℝ → E} {k r : ℝ → ℝ} {t : ℝ}
    (hc : DifferentiableAt ℝ c t) (hc' : DifferentiableAt ℝ (deriv c) t)
    (hk : DifferentiableAt ℝ k t) (hk' : DifferentiableAt ℝ (deriv k) t)
    (hr : DifferentiableAt ℝ r t) (hr' : DifferentiableAt ℝ (deriv r) t)
    (z₁ : WithLp 2 (E × ℝ)) :
    let B : ℝ := ‖deriv c t‖ ^ 2 - inner ℝ (z₁.fst - c t) (deriv (deriv c) t) +
      deriv k t ^ 2 - (z₁.snd - k t) * deriv (deriv k) t - deriv r t ^ 2 -
      r t * deriv (deriv r) t
    HasFDerivAt
      (fun z : ModelP E ↦
        inner ℝ (z.1.fst - c z.2) (deriv c z.2) +
          (z.1.snd - k z.2) * deriv k z.2 + r z.2 * deriv r z.2)
      ((innerSL ℝ (deriv c t)).comp πEL + (deriv k t) • πhL + (-B) • πtL) (z₁, t) := by
  intro B
  have ht1 := ((πEL (E := E)).hasFDerivAt.sub (hasFDerivAt_comp_snd_real hc z₁)).inner ℝ
    (hasFDerivAt_comp_snd_real hc' z₁)
  have ht2 := ((πhL (E := E)).hasFDerivAt.sub (hasFDerivAt_comp_snd_scalar hk z₁)).mul
    (hasFDerivAt_comp_snd_scalar hk' z₁)
  have ht3 := (hasFDerivAt_comp_snd_scalar hr z₁).mul (hasFDerivAt_comp_snd_scalar hr' z₁)
  refine ((ht1.add ht2).add ht3).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  dsimp only [π₁L, πEL, πhL, πtL]
  simp only [Pi.sub_apply, add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.smulRight_apply, one_apply_eq_self, WithLp.fstL_apply, WithLp.sndL_apply,
    fderivInnerCLM_apply, innerSL_apply_apply, smul_eq_mul]
  have hip1 : inner ℝ (z₁.fst - c t) (v.2 • deriv (deriv c) t) =
      v.2 * inner ℝ (z₁.fst - c t) (deriv (deriv c) t) :=
    real_inner_smul_right _ _ _
  have hip2 : inner ℝ (v.1.fst - v.2 • deriv c t) (deriv c t) =
      inner ℝ (deriv c t) v.1.fst - v.2 * ‖deriv c t‖ ^ 2 := by
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, real_inner_comm]
  rw [hip1, hip2]
  dsimp only [B]
  ring

private theorem divVec_halfGrad_eq [FiniteDimensional ℝ E]
    (g : Manifold.ContMDiffNondegenerateMetric (I := I_P E) (M := UpperHalfSpace E × ℝ))
    (ε : ℝ) (hε : ε ^ 2 = 1)
    (hg : ∀ (q : UpperHalfSpace E × ℝ) (u v : TangentSpace (I_P E) q),
      g q u v = inner ℝ (ambientVec u).1 (ambientVec v).1 / height q.1 ^ 2 +
        ε * ((ambientVec u).2 * (ambientVec v).2))
    {c : ℝ → E} {k r : ℝ → ℝ} {J : Set ℝ} (hJ : IsOpen J)
    (hc : ContDiffOn ℝ 2 c J) (hk : ContDiffOn ℝ 2 k J) (hr : ContDiffOn ℝ 2 r J)
    (x : UpperHalfSpace E) {t : ℝ} (ht : t ∈ J) :
    let y : E := (x : WithLp 2 (E × ℝ)).fst - c t
    let xn : ℝ := height x
    let n : ℕ := Module.finrank ℝ (WithLp 2 (E × ℝ))
    let B : ℝ := ‖deriv c t‖ ^ 2 - inner ℝ y (deriv (deriv c) t) + deriv k t ^ 2 -
      (xn - k t) * deriv (deriv k) t - deriv r t ^ 2 - r t * deriv (deriv r) t
    Manifold.divVec g.leviCivitaConnection
        ((fun _ : UpperHalfSpace E × ℝ ↦ (1 / 2 : ℝ)) •
          pseudoGradient g (sphereLevelFunction c k r)) (x, t) =
      2 * xn ^ 2 + ((n : ℝ) - 2) * k t * xn + ε * B := by
  intro y xn n B
  obtain ⟨hc1, hc2⟩ := differentiableAt_and_deriv_of_contDiffOn_two hJ ht hc
  obtain ⟨hk1, hk2⟩ := differentiableAt_and_deriv_of_contDiffOn_two hJ ht hk
  obtain ⟨hr1, hr2⟩ := differentiableAt_and_deriv_of_contDiffOn_two hJ ht hr
  let X : Π q : UpperHalfSpace E × ℝ, TangentSpace (I_P E) q :=
    (fun _ : UpperHalfSpace E × ℝ ↦ (1 / 2 : ℝ)) • pseudoGradient g (sphereLevelFunction c k r)
  let X_loc : Π q : UpperHalfSpace E × ℝ, TangentSpace (I_P E) q := fun q ↦
    (Manifold.tangentSpaceProdEquiv q).symm
      ((tangentSpaceCastModel 𝓘(ℝ, WithLp 2 (E × ℝ)) q.1).symm
          (halfGradAmbient ε c k r ((q.1 : WithLp 2 (E × ℝ)), q.2)).1,
        (NormedSpace.fromTangentSpace q.2).symm
          (halfGradAmbient ε c k r ((q.1 : WithLp 2 (E × ℝ)), q.2)).2)
  have hX_ev : ∀ᶠ q in 𝓝 (x, t), X q = X_loc q := by
    filter_upwards [(isOpen_univ.prod hJ).mem_nhds ⟨mem_univ x, ht⟩] with q hq
    have hG := pseudoGradient_sphereLevelFunction_coord g ε hε hg q.1
      ((hc.contDiffAt (hJ.mem_nhds hq.2)).differentiableAt (by norm_num))
      ((hk.contDiffAt (hJ.mem_nhds hq.2)).differentiableAt (by norm_num))
      ((hr.contDiffAt (hJ.mem_nhds hq.2)).differentiableAt (by norm_num))
    have hX_amb : ambientVec (X q) = halfGradAmbient ε c k r ((q.1 : WithLp 2 (E × ℝ)), q.2) := by
      have h1 : ambientVec (X q) =
          (1 / 2 : ℝ) • ambientVec (pseudoGradient g (sphereLevelFunction c k r) (q.1, q.2)) :=
        ambientVec_smul (1 / 2 : ℝ) (pseudoGradient g (sphereLevelFunction c k r) q)
      rw [h1, hG]
      refine Prod.ext ((WithLp.ext_iff 2).mpr (Prod.ext ?_ ?_)) ?_
      · simp only [Prod.smul_fst, WithLp.ofLp_smul, smul_smul, halfGradAmbient,
          UpperHalfSpace.snd_coe]; ring_nf
      · simp only [Prod.smul_fst, WithLp.ofLp_smul, Prod.smul_snd, smul_eq_mul, halfGradAmbient,
          UpperHalfSpace.snd_coe]; ring
      · simp only [Prod.smul_snd, smul_eq_mul, halfGradAmbient, UpperHalfSpace.snd_coe]; ring
    apply (Manifold.tangentSpaceProdEquiv q).injective
    have hloc_amb : ambientVec (X_loc q) =
        halfGradAmbient ε c k r ((q.1 : WithLp 2 (E × ℝ)), q.2) := by
      simp only [X_loc, ambientVec, ContinuousLinearEquiv.apply_symm_apply]
    have hEq := hX_amb.trans hloc_amb.symm
    exact Prod.ext
      ((tangentSpaceCastModel 𝓘(ℝ, WithLp 2 (E × ℝ)) q.1).injective (congrArg Prod.fst hEq))
      ((NormedSpace.fromTangentSpace q.2).injective (congrArg Prod.snd hEq))
  have hf_at : ContMDiffAt (I_P E) 𝓘(ℝ) 2 (sphereLevelFunction c k r) (x, t) :=
    (contMDiffOn_sphereLevelFunction hc hk hr).contMDiffAt
      ((isOpen_univ.prod hJ).mem_nhds ⟨mem_univ x, ht⟩)
  have hX_md : MDifferentiableAt (I_P E) (I_P E).tangent
      (fun z ↦ (⟨z, X z⟩ : TangentBundle (I_P E) (UpperHalfSpace E × ℝ))) (x, t) :=
    (mdifferentiableAt_const (c := (1 / 2 : ℝ))).smul_section
      (mdifferentiableAt_pseudoGradient g hf_at)
  have hX_loc_md : MDifferentiableAt (I_P E) (I_P E).tangent
      (fun z ↦ (⟨z, X_loc z⟩ : TangentBundle (I_P E) (UpperHalfSpace E × ℝ))) (x, t) := by
    refine hX_md.congr_of_eventuallyEq ?_
    filter_upwards [hX_ev] with z hz
    exact congrArg (TotalSpace.mk' (ModelP E) z) hz.symm
  rw [Manifold.divVec_def,
    g.leviCivitaConnection.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      hX_md hX_loc_md Filter.univ_mem hX_ev, ← Manifold.divVec_def]
  have hxn2 : HasFDerivAt (fun z : ModelP E ↦ z.1.snd ^ 2) ((2 * xn) • πhL)
      ((x : WithLp 2 (E × ℝ)), t) := by
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      WithLp.sndL_apply, UpperHalfSpace.snd_coe, xn] using
      hasFDerivAt_sq_of_hasFDerivAt (p := ((x : WithLp 2 (E × ℝ)), t)) πhL.hasFDerivAt
  have hF_E : HasFDerivAt (fun z : ModelP E ↦ z.1.snd ^ 2 • (z.1.fst - c z.2))
      (xn ^ 2 • (πEL - (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv c t)).comp πtL) +
        ((2 * xn) • πhL).smulRight y) ((x : WithLp 2 (E × ℝ)), t) := by
    refine (hxn2.smul
      ((πEL (E := E)).hasFDerivAt.sub (hasFDerivAt_comp_snd_real hc1 _))).congr_fderiv ?_
    ext v <;> simp [UpperHalfSpace.snd_coe, y, xn]
  have hF_h : HasFDerivAt (fun z : ModelP E ↦ z.1.snd ^ 2 * (z.1.snd - k z.2))
      (xn ^ 2 • (πhL - (deriv k t) • πtL) + (xn - k t) • ((2 * xn) • πhL))
      ((x : WithLp 2 (E × ℝ)), t) := by
    refine (hxn2.mul
      ((πhL (E := E)).hasFDerivAt.sub (hasFDerivAt_comp_snd_scalar hk1 _))).congr_fderiv ?_
    ext v <;> simp [UpperHalfSpace.snd_coe, xn]
  have hF_t : HasFDerivAt
      (fun z : ModelP E ↦
        -ε * (inner ℝ (z.1.fst - c z.2) (deriv c z.2) +
          (z.1.snd - k z.2) * deriv k z.2 + r z.2 * deriv r z.2))
      ((-ε) • ((innerSL ℝ (deriv c t)).comp πEL + (deriv k t) • πhL + (-B) • πtL))
      ((x : WithLp 2 (E × ℝ)), t) := by
    simpa only [UpperHalfSpace.snd_coe, y, xn, B] using
      (hasFDerivAt_A_ambient hc1 hc2 hk1 hk2 hr1 hr2 (x : WithLp 2 (E × ℝ))).const_mul (-ε)
  let toLpL : E × ℝ →L[ℝ] WithLp 2 (E × ℝ) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.toContinuousLinearMap
  let DF : ModelP E →L[ℝ] ModelP E :=
    (toLpL.comp ((xn ^ 2 • (πEL - (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
        (deriv c t)).comp πtL) + ((2 * xn) • πhL).smulRight y).prod
      (xn ^ 2 • (πhL - (deriv k t) • πtL) + (xn - k t) • ((2 * xn) • πhL)))).prod
      ((-ε) • ((innerSL ℝ (deriv c t)).comp πEL + (deriv k t) • πhL + (-B) • πtL))
  have hF_all : HasFDerivAt (halfGradAmbient ε c k r) DF ((x : WithLp 2 (E × ℝ)), t) :=
    (toLpL.hasFDerivAt.comp ((x : WithLp 2 (E × ℝ)), t) (hF_E.prodMk hF_h)).prodMk hF_t
  have hX_loc_coord : ∀ q, ambientVec (X_loc q) =
      halfGradAmbient ε c k r ((q.1 : WithLp 2 (E × ℝ)), q.2) := fun q ↦ by
    simp only [X_loc, ambientVec, ContinuousLinearEquiv.apply_symm_apply]
  rw [divVec_prod_eq_trace_sub_height g ε hε hg hX_loc_coord hX_loc_md hF_all,
    trace_modelP_eq DF.toLinearMap]
  have hblock_E :
      ((LinearMap.fst ℝ E ℝ).comp
        ((WithLp.linearEquiv 2 ℝ (E × ℝ)).toLinearMap.comp
          (LinearMap.fst ℝ (WithLp 2 (E × ℝ)) ℝ))).comp
      (DF.toLinearMap.comp
        ((LinearMap.inl ℝ (WithLp 2 (E × ℝ)) ℝ).comp
          ((WithLp.linearEquiv 2 ℝ (E × ℝ)).symm.toLinearMap.comp (LinearMap.inl ℝ E ℝ)))) =
      (xn ^ 2) • LinearMap.id := by ext v; simp [DF, toLpL]
  have htr_E :
      LinearMap.trace ℝ E
        (((LinearMap.fst ℝ E ℝ).comp
          ((WithLp.linearEquiv 2 ℝ (E × ℝ)).toLinearMap.comp
            (LinearMap.fst ℝ (WithLp 2 (E × ℝ)) ℝ))).comp
        (DF.toLinearMap.comp
          ((LinearMap.inl ℝ (WithLp 2 (E × ℝ)) ℝ).comp
            ((WithLp.linearEquiv 2 ℝ (E × ℝ)).symm.toLinearMap.comp (LinearMap.inl ℝ E ℝ))))) =
      (Module.finrank ℝ E : ℝ) * xn ^ 2 := by
    rw [hblock_E, map_smul, LinearMap.trace_id, smul_eq_mul, mul_comm]
  have htr_H : (DF.toLinearMap (WithLp.toLp 2 ((0 : E), (1 : ℝ)), (0 : ℝ))).1.snd =
      xn ^ 2 + 2 * xn * (xn - k t) := by
    simp [DF, toLpL]; ring
  have htr_T : (DF.toLinearMap ((0 : WithLp 2 (E × ℝ)), (1 : ℝ))).2 = ε * B := by
    simp [DF]
  have hdim_n : (n : ℝ) = (Module.finrank ℝ E : ℝ) + 1 := by
    have hnat : n = Module.finrank ℝ E + 1 := by
      dsimp only [n]
      rw [(WithLp.linearEquiv 2 ℝ (E × ℝ)).finrank_eq, Module.finrank_prod, Module.finrank_self]
    exact_mod_cast hnat
  have hFsnd : (halfGradAmbient ε c k r ((x : WithLp 2 (E × ℝ)), t)).1.snd =
      xn ^ 2 * (xn - k t) := by
    simp [halfGradAmbient, UpperHalfSpace.snd_coe, xn]
  rw [htr_E, htr_H, htr_T]
  change (Module.finrank ℝ E : ℝ) * xn ^ 2 + (xn ^ 2 + 2 * xn * (xn - k t)) + ε * B -
      (n : ℝ) * xn⁻¹ * (halfGradAmbient ε c k r ((x : WithLp 2 (E × ℝ)), t)).1.snd =
    2 * xn ^ 2 + ((n : ℝ) - 2) * k t * xn + ε * B
  rw [hFsnd]
  have hxn_ne : xn ≠ 0 := (height_pos x).ne'
  rw [hdim_n]; field_simp [hxn_ne]; ring

private theorem mvfderiv_Q_halfGrad_eq
    (ε : ℝ) {c : ℝ → E} {k r : ℝ → ℝ} {J : Set ℝ} (hJ : IsOpen J)
    (hc : ContDiffOn ℝ 2 c J) (hk : ContDiffOn ℝ 2 k J) (hr : ContDiffOn ℝ 2 r J)
    {x : UpperHalfSpace E} {t : ℝ} (ht : t ∈ J)
    (hsph : x ∈ euclideanUpperSphere (c t) (k t) (r t))
    {v : TangentSpace (I_P E) (x, t)}
    (hv : ambientVec v =
      (WithLp.toLp 2 (height x ^ 2 • ((x : WithLp 2 (E × ℝ)).fst - c t),
        height x ^ 2 * (height x - k t)),
      -ε * (inner ℝ ((x : WithLp 2 (E × ℝ)).fst - c t) (deriv c t) +
        (height x - k t) * deriv k t + r t * deriv r t))) :
    let y : E := (x : WithLp 2 (E × ℝ)).fst - c t
    let xn : ℝ := height x
    let u : ℝ := inner ℝ y (deriv c t)
    let w : ℝ := inner ℝ y (deriv (deriv c) t)
    let A : ℝ := u + (xn - k t) * deriv k t + r t * deriv r t
    let B : ℝ := ‖deriv c t‖ ^ 2 - w + deriv k t ^ 2 - (xn - k t) * deriv (deriv k) t -
      deriv r t ^ 2 - r t * deriv (deriv r) t
    let Qfn : UpperHalfSpace E × ℝ → ℝ := fun q ↦
      height q.1 ^ 2 * (‖(q.1 : WithLp 2 (E × ℝ)).fst - c q.2‖ ^ 2 + (height q.1 - k q.2) ^ 2) +
        ε * (inner ℝ ((q.1 : WithLp 2 (E × ℝ)).fst - c q.2) (deriv c q.2) +
          (height q.1 - k q.2) * deriv k q.2 + r q.2 * deriv r q.2) ^ 2
    mvfderiv (I_P E) Qfn (x, t) v =
      2 * xn ^ 4 * ‖y‖ ^ 2 + 2 * ε * xn ^ 2 * A * u +
        xn ^ 2 * (xn - k t) *
          (2 * xn * r t ^ 2 + 2 * xn ^ 2 * (xn - k t) + 2 * ε * A * deriv k t) +
        (-ε * A) * (-2 * xn ^ 2 * (u + (xn - k t) * deriv k t) - 2 * ε * A * B) := by
  intro y xn u w A B Qfn
  obtain ⟨hc1, hc2⟩ := differentiableAt_and_deriv_of_contDiffOn_two hJ ht hc
  obtain ⟨hk1, hk2⟩ := differentiableAt_and_deriv_of_contDiffOn_two hJ ht hk
  obtain ⟨hr1, hr2⟩ := differentiableAt_and_deriv_of_contDiffOn_two hJ ht hr
  have hxn2 := hasFDerivAt_sq_of_hasFDerivAt (p := ((x : WithLp 2 (E × ℝ)), t)) πhL.hasFDerivAt
  have hR1 := ((πEL (E := E)).hasFDerivAt.sub
    (hasFDerivAt_comp_snd_real hc1 (x : WithLp 2 (E × ℝ)))).norm_sq
  have hR2 := hasFDerivAt_sq_of_hasFDerivAt
    ((πhL (E := E)).hasFDerivAt.sub (hasFDerivAt_comp_snd_scalar hk1 (x : WithLp 2 (E × ℝ))))
  have hQF := (hxn2.mul (hR1.add hR2)).add
    ((hasFDerivAt_sq_of_hasFDerivAt
      (hasFDerivAt_A_ambient hc1 hc2 hk1 hk2 hr1 hr2 (x : WithLp 2 (E × ℝ)))).const_mul ε)
  have hQ_eq : ∀ q : UpperHalfSpace E × ℝ,
      Qfn q =
        ((fun z ↦ (πhL (E := E) z) ^ 2) *
            ((fun z ↦ ‖(πEL (E := E) z - c z.2)‖ ^ 2) +
              (fun z ↦ (πhL (E := E) z - k z.2) ^ 2)) +
          fun z : ModelP E ↦ ε * (inner ℝ (z.1.fst - c z.2) (deriv c z.2) +
            (z.1.snd - k z.2) * deriv k z.2 + r z.2 * deriv r z.2) ^ 2)
          ((q.1 : WithLp 2 (E × ℝ)), q.2) :=
    fun q ↦ by
      dsimp only [Qfn, π₁L, πEL, πhL]
      simp only [Pi.add_apply, Pi.mul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst', WithLp.fstL_apply, WithLp.sndL_apply,
        UpperHalfSpace.snd_coe]
  rw [mvfderiv_eq_fderiv_ambient hQ_eq hQF v, hv]
  have hsph' : ‖y‖ ^ 2 + (xn - k t) ^ 2 = r t ^ 2 := by
    simpa [mem_euclideanUpperSphere_iff, y, xn] using hsph
  dsimp only [π₁L, πEL, πhL, πtL]
  simp only [Pi.add_apply, Pi.sub_apply, add_apply, sub_apply, smul_apply, nsmul_eq_mul,
    Nat.cast_ofNat, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', ContinuousLinearMap.smulRight_apply, one_apply_eq_self,
    WithLp.fstL_apply, WithLp.sndL_apply, innerSL_apply_apply, smul_eq_mul,
    UpperHalfSpace.snd_coe]
  have hip1 : inner ℝ y (xn ^ 2 • y - (-ε * A) • deriv c t) =
      xn ^ 2 * ‖y‖ ^ 2 + ε * A * u := by
    rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    change xn ^ 2 * ‖y‖ ^ 2 - (-ε * A) * u = _; ring
  have hip2 : inner ℝ (deriv c t) (xn ^ 2 • y) = xn ^ 2 * u := by
    rw [real_inner_smul_right, real_inner_comm]
  change xn ^ 2 * (2 * inner ℝ y (xn ^ 2 • y - (-ε * A) • deriv c t) +
        2 * (xn - k t) * (xn ^ 2 * (xn - k t) - deriv k t * (-ε * A))) +
      (‖y‖ ^ 2 + (xn - k t) ^ 2) * (2 * xn * (xn ^ 2 * (xn - k t))) +
      ε * (2 * A * (inner ℝ (deriv c t) (xn ^ 2 • y) +
        deriv k t * (xn ^ 2 * (xn - k t)) + -B * (-ε * A))) =
    _
  rw [hip1, hip2, hsph']
  ring

private theorem normalized_divVec_sphereLevelFunction [FiniteDimensional ℝ E]
    (g : Manifold.ContMDiffNondegenerateMetric (I := I_P E) (M := UpperHalfSpace E × ℝ))
    (ε : ℝ) (hε : ε ^ 2 = 1)
    (hg : ∀ (q : UpperHalfSpace E × ℝ) (u v : TangentSpace (I_P E) q),
      g q u v = inner ℝ (ambientVec u).1 (ambientVec v).1 / height q.1 ^ 2 +
        ε * ((ambientVec u).2 * (ambientVec v).2))
    {c : ℝ → E} {k r : ℝ → ℝ} {J : Set ℝ} (hJ : IsOpen J)
    (hc : ContDiffOn ℝ 2 c J) (hk : ContDiffOn ℝ 2 k J) (hr : ContDiffOn ℝ 2 r J)
    {x : UpperHalfSpace E} {t : ℝ} (ht : t ∈ J)
    (hsph : x ∈ euclideanUpperSphere (c t) (k t) (r t))
    (hpos : 0 < ε * (height x ^ 2 * r t ^ 2 +
      ε * (inner ℝ ((x : WithLp 2 (E × ℝ)).fst - c t) (deriv c t) +
        (height x - k t) * deriv k t + r t * deriv r t) ^ 2)) :
    let y : E := (x : WithLp 2 (E × ℝ)).fst - c t
    let xn : ℝ := height x
    let A : ℝ := inner ℝ y (deriv c t) + (xn - k t) * deriv k t + r t * deriv r t
    let S : ℝ := Real.sqrt (ε * (xn ^ 2 * r t ^ 2 + ε * A ^ 2))
    let G : Π q : UpperHalfSpace E × ℝ, TangentSpace (I_P E) q :=
      pseudoGradient g (sphereLevelFunction c k r)
    let Z : Π q : UpperHalfSpace E × ℝ, TangentSpace (I_P E) q :=
      fun q ↦ (Real.sqrt (ε * g q (G q) (G q)))⁻¹ • G q
    S ^ 3 * Manifold.divVec g.leviCivitaConnection Z (x, t) =
      sphereDivergencePoly ε (Module.finrank ℝ (WithLp 2 (E × ℝ))) (k t) (r t)
        (deriv k t) (deriv r t) (deriv (deriv k) t) (deriv (deriv r) t)
        (‖deriv c t‖ ^ 2) (inner ℝ y (deriv c t)) (inner ℝ y (deriv (deriv c) t)) xn := by
  intro y xn A S G Z
  set P : ℝ := ε * (xn ^ 2 * r t ^ 2 + ε * A ^ 2)
  have hS_pos : 0 < S := Real.sqrt_pos.mpr hpos
  have hS_ne : S ≠ 0 := hS_pos.ne'
  have hS_sq : S ^ 2 = P := Real.sq_sqrt hpos.le
  let Qfn : UpperHalfSpace E × ℝ → ℝ := fun q ↦
    height q.1 ^ 2 * (‖(q.1 : WithLp 2 (E × ℝ)).fst - c q.2‖ ^ 2 + (height q.1 - k q.2) ^ 2) +
      ε * (inner ℝ ((q.1 : WithLp 2 (E × ℝ)).fst - c q.2) (deriv c q.2) +
        (height q.1 - k q.2) * deriv k q.2 + r q.2 * deriv r q.2) ^ 2
  have hgGG_ev : (fun q ↦ g q (G q) (G q)) =ᶠ[𝓝 (x, t)] fun q ↦ 4 * Qfn q := by
    filter_upwards [(isOpen_univ.prod hJ).mem_nhds ⟨mem_univ x, ht⟩] with q hq
    have hG := pseudoGradient_sphereLevelFunction_coord g ε hε hg q.1
      ((hc.contDiffAt (hJ.mem_nhds hq.2)).differentiableAt (by norm_num))
      ((hk.contDiffAt (hJ.mem_nhds hq.2)).differentiableAt (by norm_num))
      ((hr.contDiffAt (hJ.mem_nhds hq.2)).differentiableAt (by norm_num))
    rw [hg q (G q) (G q), hG, WithLp.prod_inner_apply]
    simp only [real_inner_self_eq_norm_sq, RCLike.inner_apply, conj_trivial]
    have hnorm1 : ‖(2 * height q.1 ^ 2) • ((q.1 : WithLp 2 (E × ℝ)).fst - c q.2)‖ ^ 2 =
        4 * height q.1 ^ 4 * ‖(q.1 : WithLp 2 (E × ℝ)).fst - c q.2‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
    set Aq := inner ℝ ((q.1 : WithLp 2 (E × ℝ)).fst - c q.2) (deriv c q.2) +
      (height q.1 - k q.2) * deriv k q.2 + r q.2 * deriv r q.2
    change (‖(2 * height q.1 ^ 2) • ((q.1 : WithLp 2 (E × ℝ)).fst - c q.2)‖ ^ 2 +
        2 * height q.1 ^ 2 * (height q.1 - k q.2) * (2 * height q.1 ^ 2 * (height q.1 - k q.2))) /
          height q.1 ^ 2 + ε * (-2 * ε * Aq * (-2 * ε * Aq)) = 4 * Qfn q
    rw [hnorm1]
    have hht_ne : height q.1 ≠ 0 := (height_pos q.1).ne'
    dsimp only [Qfn]; field_simp [hht_ne]
    linear_combination (4 * Aq ^ 2 * ε) * hε
  have hsph' : ‖y‖ ^ 2 + (xn - k t) ^ 2 = r t ^ 2 := by
    simpa [mem_euclideanUpperSphere_iff, y, xn] using hsph
  have hQ_at : Qfn (x, t) = xn ^ 2 * r t ^ 2 + ε * A ^ 2 := by
    change xn ^ 2 * (‖y‖ ^ 2 + (xn - k t) ^ 2) + ε * A ^ 2 = _; rw [hsph']
  let Hfield : Π q : UpperHalfSpace E × ℝ, TangentSpace (I_P E) q :=
    (fun _ : UpperHalfSpace E × ℝ ↦ (1 / 2 : ℝ)) • G
  let sfn : UpperHalfSpace E × ℝ → ℝ := fun q ↦ (Real.sqrt (ε * Qfn q))⁻¹
  have hZ_ev : Z =ᶠ[𝓝 (x, t)] (sfn • Hfield) := by
    filter_upwards [hgGG_ev] with q hq
    change (Real.sqrt (ε * g q (G q) (G q)))⁻¹ • G q =
      (Real.sqrt (ε * Qfn q))⁻¹ • ((1 / 2 : ℝ) • G q)
    rw [hq, show ε * (4 * Qfn q) = 4 * (ε * Qfn q) by ring,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
      mul_inv, smul_smul]
    congr 1; ring
  have hf_at : ContMDiffAt (I_P E) 𝓘(ℝ) 2 (sphereLevelFunction c k r) (x, t) :=
    (contMDiffOn_sphereLevelFunction hc hk hr).contMDiffAt
      ((isOpen_univ.prod hJ).mem_nhds ⟨mem_univ x, ht⟩)
  have hG_md : MDifferentiableAt (I_P E) (I_P E).tangent
      (fun q ↦ (⟨q, G q⟩ : TangentBundle (I_P E) (UpperHalfSpace E × ℝ))) (x, t) :=
    mdifferentiableAt_pseudoGradient g hf_at
  have hH_md : MDifferentiableAt (I_P E) (I_P E).tangent
      (fun q ↦ (⟨q, Hfield q⟩ : TangentBundle (I_P E) (UpperHalfSpace E × ℝ))) (x, t) :=
    (mdifferentiableAt_const (c := (1 / 2 : ℝ))).smul_section hG_md
  have hQ_md : MDifferentiableAt (I_P E) 𝓘(ℝ) Qfn (x, t) := by
    have h4Q : MDifferentiableAt (I_P E) 𝓘(ℝ) (fun q ↦ 4 * Qfn q) (x, t) :=
      (g.mdifferentiableAt_apply hG_md hG_md).congr_of_eventuallyEq hgGG_ev.symm
    rw [show Qfn = fun q ↦ (1 / 4 : ℝ) * (4 * Qfn q) by ext q; ring]
    exact (mdifferentiableAt_const (c := (1 / 4 : ℝ))).mul h4Q
  have hεQ_md : MDifferentiableAt (I_P E) 𝓘(ℝ) (fun q ↦ ε * Qfn q) (x, t) :=
    (mdifferentiableAt_const (c := ε)).mul hQ_md
  have hinvSqrt_deriv : HasDerivAt (fun u : ℝ ↦ (Real.sqrt u)⁻¹) (-(1 / (2 * S ^ 3))) P := by
    refine ((Real.hasDerivAt_sqrt hpos.ne').inv hS_ne).congr_deriv ?_
    change -(1 / (2 * S)) / S ^ 2 = -(1 / (2 * S ^ 3)); field_simp [hS_ne]
  have hs_md : MDifferentiableAt (I_P E) 𝓘(ℝ) sfn (x, t) := by
    have hd : DifferentiableAt ℝ (fun u : ℝ ↦ (Real.sqrt u)⁻¹) (ε * Qfn (x, t)) := by
      rw [hQ_at]; exact hinvSqrt_deriv.differentiableAt
    change MDifferentiableAt (I_P E) 𝓘(ℝ)
      ((fun u : ℝ ↦ (Real.sqrt u)⁻¹) ∘ (fun q ↦ ε * Qfn q)) (x, t)
    exact hd.mdifferentiableAt.comp (x, t) hεQ_md
  have hsH_md : MDifferentiableAt (I_P E) (I_P E).tangent
      (fun q ↦ (⟨q, (sfn • Hfield) q⟩ : TangentBundle (I_P E) (UpperHalfSpace E × ℝ))) (x, t) :=
    hs_md.smul_section hH_md
  have hZ_md : MDifferentiableAt (I_P E) (I_P E).tangent
      (fun q ↦ (⟨q, Z q⟩ : TangentBundle (I_P E) (UpperHalfSpace E × ℝ))) (x, t) := by
    refine hsH_md.congr_of_eventuallyEq ?_
    filter_upwards [hZ_ev] with q hq
    exact congrArg (TotalSpace.mk' (ModelP E) q) hq
  rw [Manifold.divVec_def,
    g.leviCivitaConnection.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      hZ_md hsH_md Filter.univ_mem hZ_ev,
    ← Manifold.divVec_def,
    divVec_smul_function g.leviCivitaConnection sfn Hfield (x, t) hs_md hH_md]
  have hs_val : sfn (x, t) = S⁻¹ := by simp [sfn, hQ_at, S]
  have hdivH := divVec_halfGrad_eq g ε hε hg hJ hc hk hr x ht
  have hd_sfn : mvfderiv (I_P E) sfn (x, t) (Hfield (x, t)) =
      -(1 / (2 * S ^ 3)) * (ε * mvfderiv (I_P E) Qfn (x, t) (Hfield (x, t))) := by
    have hcomp := TauCeti.mvfderiv_comp_apply_of_differentiableAt (I := I_P E)
      (g := fun q ↦ ε * Qfn q) (φ := fun u : ℝ ↦ (Real.sqrt u)⁻¹)
      (by rw [hQ_at]; exact hinvSqrt_deriv.differentiableAt) hεQ_md (Hfield (x, t))
    have hderiv_val : fderiv ℝ (fun u : ℝ ↦ (Real.sqrt u)⁻¹) (ε * Qfn (x, t)) =
        ContinuousLinearMap.toSpanSingleton ℝ (-(1 / (2 * S ^ 3))) := by
      rw [hQ_at]; exact hinvSqrt_deriv.hasFDerivAt.fderiv
    have hmul_mv : mvfderiv (I_P E) (fun q ↦ ε * Qfn q) (x, t) (Hfield (x, t)) =
        ε * mvfderiv (I_P E) Qfn (x, t) (Hfield (x, t)) := by
      change mvfderiv (I_P E) (ε • Qfn) (x, t) (Hfield (x, t)) = _
      rw [TauCeti.mvfderiv_const_smul_field]; rfl
    change mvfderiv (I_P E) ((fun u : ℝ ↦ (Real.sqrt u)⁻¹) ∘ (fun q ↦ ε * Qfn q)) (x, t)
      (Hfield (x, t)) = _
    rw [hcomp, hderiv_val, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, hmul_mv]; ring
  obtain ⟨hc1, _⟩ := differentiableAt_and_deriv_of_contDiffOn_two hJ ht hc
  obtain ⟨hk1, _⟩ := differentiableAt_and_deriv_of_contDiffOn_two hJ ht hk
  obtain ⟨hr1, _⟩ := differentiableAt_and_deriv_of_contDiffOn_two hJ ht hr
  have hH_amb : ambientVec (Hfield (x, t)) =
      (WithLp.toLp 2 (xn ^ 2 • y, xn ^ 2 * (xn - k t)), -ε * A) := by
    have h1 : ambientVec (Hfield (x, t)) = (1 / 2 : ℝ) • ambientVec (G (x, t)) :=
      ambientVec_smul (1 / 2 : ℝ) (G (x, t))
    rw [h1, pseudoGradient_sphereLevelFunction_coord g ε hε hg x hc1 hk1 hr1]
    refine Prod.ext ((WithLp.ext_iff 2).mpr (Prod.ext ?_ ?_)) ?_
    · simp only [Prod.smul_fst, WithLp.ofLp_smul, smul_smul, y, xn]; ring_nf
    · simp only [Prod.smul_fst, WithLp.ofLp_smul, Prod.smul_snd, smul_eq_mul, xn]; ring
    · simp only [Prod.smul_snd, smul_eq_mul]; ring
  have hdQ := mvfderiv_Q_halfGrad_eq ε hJ hc hk hr ht hsph hH_amb
  dsimp only at hdivH hdQ
  rw [hs_val, hd_sfn, hdivH, hdQ]
  have hS3_inv : S ^ 3 * S⁻¹ = P := by
    calc S ^ 3 * S⁻¹ = S ^ 2 * (S * S⁻¹) := by ring
      _ = P := by rw [mul_inv_cancel₀ hS_ne, mul_one, hS_sq]
  have hS3_cancel : S ^ 3 * -(1 / (2 * S ^ 3)) = -(1 / 2 : ℝ) := by field_simp [hS_ne]
  set B := ‖deriv c t‖ ^ 2 - inner ℝ y (deriv (deriv c) t) + deriv k t ^ 2 -
    (xn - k t) * deriv (deriv k) t - deriv r t ^ 2 - r t * deriv (deriv r) t
  set divZ := 2 * xn ^ 2 + ((Module.finrank ℝ (WithLp 2 (E × ℝ)) : ℝ) - 2) * k t * xn + ε * B
  set ZQ := 2 * xn ^ 4 * ‖y‖ ^ 2 + 2 * ε * xn ^ 2 * A * inner ℝ y (deriv c t) +
    xn ^ 2 * (xn - k t) * (2 * xn * r t ^ 2 + 2 * xn ^ 2 * (xn - k t) + 2 * ε * A * deriv k t) +
    (-ε * A) * (-2 * xn ^ 2 * (inner ℝ y (deriv c t) + (xn - k t) * deriv k t) - 2 * ε * A * B)
  have hS3_mul : S ^ 3 * (S⁻¹ * divZ + -(1 / (2 * S ^ 3)) * (ε * ZQ)) =
      ε * ((xn ^ 2 * r t ^ 2 + ε * A ^ 2) * divZ - (1 / 2 : ℝ) * ZQ) := by
    rw [mul_add, ← mul_assoc, hS3_inv, ← mul_assoc, hS3_cancel]; dsimp only [P]; ring
  change S ^ 3 * (S⁻¹ * divZ + -(1 / (2 * S ^ 3)) * (ε * ZQ)) = _
  rw [hS3_mul]
  exact mul_sub_half_eq_sphereDivergencePoly hε (Module.finrank ℝ (WithLp 2 (E × ℝ))) hsph'

end UnifiedSphereCalculus

/-! ### 4. Riemannian Gradient, Norm, and Normalized Divergence (`ε = 1`) -/

section RiemannianFormulas

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private theorem ofRiemannianBundle_prod_apply (q : UpperHalfSpace E × ℝ)
    (u v : TangentSpace (I_P E) q) :
    Manifold.ContMDiffNondegenerateMetric.ofRiemannianBundle
        (I_P E) (UpperHalfSpace E × ℝ) q u v =
      inner ℝ (ambientVec u).1 (ambientVec v).1 / height q.1 ^ 2 +
        1 * ((ambientVec u).2 * (ambientVec v).2) := by
  rw [Manifold.ContMDiffNondegenerateMetric.ofRiemannianBundle_apply,
    Manifold.inner_tangentSpace_prod, UpperHalfSpace.inner_def, one_mul]
  congr 1
  change inner ℝ (ambientVec u).2 (ambientVec v).2 = _
  rw [RCLike.inner_apply, conj_trivial, mul_comm]

private theorem mgradient_eq_pseudoGradient_ofRiemannianBundle (f : UpperHalfSpace E × ℝ → ℝ)
    (q : UpperHalfSpace E × ℝ) :
    Manifold.mgradient (I_P E) f q =
      pseudoGradient
        (Manifold.ContMDiffNondegenerateMetric.ofRiemannianBundle (I_P E) (UpperHalfSpace E × ℝ))
        f q := by
  apply ext_inner_right ℝ; intro v
  rw [Manifold.inner_mgradient,
    ← Manifold.ContMDiffNondegenerateMetric.ofRiemannianBundle_apply (I := I_P E)
      (M := UpperHalfSpace E × ℝ), apply_pseudoGradient]

private theorem divergence_eq_divVec_ofRiemannianBundle
    {X : Π q : UpperHalfSpace E × ℝ, TangentSpace (I_P E) q} {q : UpperHalfSpace E × ℝ}
    (hX : MDifferentiableAt (I_P E) (I_P E).tangent
      (fun z ↦ (⟨z, X z⟩ : TangentBundle (I_P E) (UpperHalfSpace E × ℝ))) q) :
    Manifold.divergence (I_P E) X q =
      Manifold.divVec
        (Manifold.ContMDiffNondegenerateMetric.ofRiemannianBundle (I_P E)
          (UpperHalfSpace E × ℝ)).leviCivitaConnection X q := by
  let gR :=
    Manifold.ContMDiffNondegenerateMetric.ofRiemannianBundle (I_P E) (UpperHalfSpace E × ℝ)
  rw [Manifold.divergence_def, Manifold.divVec_def]; congr 1; ext v
  exact (gR.leviCivitaConnection_apply_eq_of_apply_eq_inner
    (fun z u w ↦ Manifold.ContMDiffNondegenerateMetric.ofRiemannianBundle_apply (I := I_P E)
      (M := UpperHalfSpace E × ℝ) z u w) hX v).symm

/-- **Riemannian coordinate gradient of `sphereLevelFunction c k r`.**
In ambient coordinates on `UpperHalfSpace E × ℝ`, `∇f(x, t)` has `ℍⁿ`-component
`(2 * x_n² • (x_E - c t), 2 * x_n² * (x_n - k t))` and `ℝ`-component `-2 * A`. -/
theorem tangentSpaceProdEquiv_mgradient_sphereLevelFunction
    {c : ℝ → E} {k r : ℝ → ℝ} (x : UpperHalfSpace E) {t : ℝ}
    (hc : DifferentiableAt ℝ c t) (hk : DifferentiableAt ℝ k t) (hr : DifferentiableAt ℝ r t) :
    let y : E := (x : WithLp 2 (E × ℝ)).fst - c t
    let xn : ℝ := height x
    let A : ℝ := inner ℝ y (deriv c t) + (xn - k t) * deriv k t + r t * deriv r t
    let G := Manifold.mgradient (𝓘(ℝ, WithLp 2 (E × ℝ)).prod 𝓘(ℝ, ℝ))
      (sphereLevelFunction c k r) (x, t)
    tangentSpaceCastModel 𝓘(ℝ, WithLp 2 (E × ℝ)) x (Manifold.tangentSpaceProdEquiv (x, t) G).1 =
        WithLp.toLp 2 ((2 * xn ^ 2) • y, 2 * xn ^ 2 * (xn - k t)) ∧
      NormedSpace.fromTangentSpace t (Manifold.tangentSpaceProdEquiv (x, t) G).2 = -2 * A := by
  intro y xn A G
  have h := pseudoGradient_sphereLevelFunction_coord
    (Manifold.ContMDiffNondegenerateMetric.ofRiemannianBundle (I_P E) (UpperHalfSpace E × ℝ))
    1 (one_pow 2) ofRiemannianBundle_prod_apply x hc hk hr
  rw [← mgradient_eq_pseudoGradient_ofRiemannianBundle] at h
  exact ⟨congrArg Prod.fst h, by simpa only [mul_one, y, xn, A, G] using congrArg Prod.snd h⟩

/-- **Squared Riemannian gradient norm of `sphereLevelFunction c k r`.**
`‖∇f(x, t)‖² = 4 * (x_n² * (‖x_E - c t‖² + (x_n - k t)²) + A²)`. -/
theorem norm_sq_mgradient_sphereLevelFunction
    {c : ℝ → E} {k r : ℝ → ℝ} (x : UpperHalfSpace E) {t : ℝ}
    (hc : DifferentiableAt ℝ c t) (hk : DifferentiableAt ℝ k t) (hr : DifferentiableAt ℝ r t) :
    let y : E := (x : WithLp 2 (E × ℝ)).fst - c t
    let xn : ℝ := height x
    let A : ℝ := inner ℝ y (deriv c t) + (xn - k t) * deriv k t + r t * deriv r t
    ‖Manifold.mgradient (𝓘(ℝ, WithLp 2 (E × ℝ)).prod 𝓘(ℝ, ℝ))
        (sphereLevelFunction c k r) (x, t)‖ ^ 2 =
      4 * (xn ^ 2 * (‖y‖ ^ 2 + (xn - k t) ^ 2) + A ^ 2) := by
  intro y xn A
  obtain ⟨h1, h2⟩ := tangentSpaceProdEquiv_mgradient_sphereLevelFunction x hc hk hr
  rw [← real_inner_self_eq_norm_sq,
    ← Manifold.ContMDiffNondegenerateMetric.ofRiemannianBundle_apply (I := I_P E)
      (M := UpperHalfSpace E × ℝ), ofRiemannianBundle_prod_apply]
  dsimp only [ambientVec]
  change (inner ℝ _ _) / xn ^ 2 + 1 * (_ * _) = _
  rw [h1, h2, WithLp.prod_inner_apply]
  simp only [real_inner_self_eq_norm_sq, RCLike.inner_apply, conj_trivial]
  have hnorm1 : ‖(2 * xn ^ 2) • y‖ ^ 2 = 4 * xn ^ 4 * ‖y‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
  change (‖(2 * xn ^ 2) • y‖ ^ 2 +
      2 * xn ^ 2 * (xn - k t) * (2 * xn ^ 2 * (xn - k t))) / xn ^ 2 +
      1 * (-2 * A * (-2 * A)) = _
  rw [hnorm1]
  have hxn_ne : xn ≠ 0 := (height_pos x).ne'
  field_simp [hxn_ne]; ring

/-- **Riemannian gradient norm on the sphere `x ∈ euclideanUpperSphere (c t) (k t) (r t)`.** -/
theorem norm_mgradient_sphereLevelFunction
    {c : ℝ → E} {k r : ℝ → ℝ} {x : UpperHalfSpace E} {t : ℝ}
    (hc : DifferentiableAt ℝ c t) (hk : DifferentiableAt ℝ k t) (hr : DifferentiableAt ℝ r t)
    (hsph : x ∈ euclideanUpperSphere (c t) (k t) (r t)) :
    let y : E := (x : WithLp 2 (E × ℝ)).fst - c t
    let xn : ℝ := height x
    let A : ℝ := inner ℝ y (deriv c t) + (xn - k t) * deriv k t + r t * deriv r t
    ‖Manifold.mgradient (𝓘(ℝ, WithLp 2 (E × ℝ)).prod 𝓘(ℝ, ℝ))
        (sphereLevelFunction c k r) (x, t)‖ =
      2 * Real.sqrt (xn ^ 2 * r t ^ 2 + A ^ 2) := by
  intro y xn A
  have hsq := norm_sq_mgradient_sphereLevelFunction x hc hk hr
  dsimp only at hsq
  rw [show ‖y‖ ^ 2 + (xn - k t) ^ 2 = r t ^ 2 by
    simpa [mem_euclideanUpperSphere_iff, y, xn] using hsph] at hsq
  have hnonneg : 0 ≤ xn ^ 2 * r t ^ 2 + A ^ 2 := by positivity
  have hsq2 : ‖Manifold.mgradient (𝓘(ℝ, WithLp 2 (E × ℝ)).prod 𝓘(ℝ, ℝ))
        (sphereLevelFunction c k r) (x, t)‖ ^ 2 =
      (2 * Real.sqrt (xn ^ 2 * r t ^ 2 + A ^ 2)) ^ 2 := by
    rw [hsq, mul_pow, Real.sq_sqrt hnonneg]; ring
  have h1 := congrArg Real.sqrt hsq2
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at h1

/-- On any positive-radius sphere `x ∈ euclideanUpperSphere (c t) (k t) (r t)` (`0 < r t`), the
Riemannian gradient of `sphereLevelFunction c k r` is nonzero. -/
theorem mgradient_sphereLevelFunction_ne_zero
    {c : ℝ → E} {k r : ℝ → ℝ} {x : UpperHalfSpace E} {t : ℝ}
    (hc : DifferentiableAt ℝ c t) (hk : DifferentiableAt ℝ k t) (hr : DifferentiableAt ℝ r t)
    (hsph : x ∈ euclideanUpperSphere (c t) (k t) (r t)) (hr_pos : 0 < r t) :
    Manifold.mgradient (𝓘(ℝ, WithLp 2 (E × ℝ)).prod 𝓘(ℝ, ℝ))
      (sphereLevelFunction c k r) (x, t) ≠ 0 := by
  intro h0
  have hnorm := norm_mgradient_sphereLevelFunction hc hk hr hsph
  dsimp only at hnorm; rw [h0, norm_zero] at hnorm
  have hpos : 0 < height x ^ 2 * r t ^ 2 +
      (inner ℝ ((x : WithLp 2 (E × ℝ)).fst - c t) (deriv c t) +
        (height x - k t) * deriv k t + r t * deriv r t) ^ 2 := by
    linarith [mul_pos (pow_pos (height_pos x) 2) (pow_pos hr_pos 2),
      sq_nonneg (inner ℝ ((x : WithLp 2 (E × ℝ)).fst - c t) (deriv c t) +
        (height x - k t) * deriv k t + r t * deriv r t)]
  linarith [mul_pos two_pos (Real.sqrt_pos.mpr hpos)]

/-- **Riemannian normalized divergence identity** (extending equation `(2.2)` of `arXiv:1002.3897v1`
to arbitrary moving horizontal centers `c : ℝ → E`). -/
theorem riemannian_normalized_divergence_sphereLevelFunction
    {c : ℝ → E} {k r : ℝ → ℝ} {J : Set ℝ} (hJ : IsOpen J)
    (hc : ContDiffOn ℝ 2 c J) (hk : ContDiffOn ℝ 2 k J) (hr : ContDiffOn ℝ 2 r J)
    {x : UpperHalfSpace E} {t : ℝ} (ht : t ∈ J)
    (hsph : x ∈ euclideanUpperSphere (c t) (k t) (r t)) (hr_pos : 0 < r t) :
    let y : E := (x : WithLp 2 (E × ℝ)).fst - c t
    let xn : ℝ := height x
    let A : ℝ := inner ℝ y (deriv c t) + (xn - k t) * deriv k t + r t * deriv r t
    let S : ℝ := Real.sqrt (xn ^ 2 * r t ^ 2 + A ^ 2)
    S ^ 3 * Manifold.divergence (𝓘(ℝ, WithLp 2 (E × ℝ)).prod 𝓘(ℝ, ℝ))
        (fun z ↦ ‖Manifold.mgradient (𝓘(ℝ, WithLp 2 (E × ℝ)).prod 𝓘(ℝ, ℝ))
          (sphereLevelFunction c k r) z‖⁻¹ •
          Manifold.mgradient (𝓘(ℝ, WithLp 2 (E × ℝ)).prod 𝓘(ℝ, ℝ))
            (sphereLevelFunction c k r) z) (x, t) =
      sphereDivergencePoly 1 (Module.finrank ℝ (WithLp 2 (E × ℝ))) (k t) (r t)
        (deriv k t) (deriv r t) (deriv (deriv k) t) (deriv (deriv r) t)
        (‖deriv c t‖ ^ 2) (inner ℝ y (deriv c t)) (inner ℝ y (deriv (deriv c) t)) xn := by
  intro y xn A S
  let gR :=
    Manifold.ContMDiffNondegenerateMetric.ofRiemannianBundle (I_P E) (UpperHalfSpace E × ℝ)
  have hpos : 0 < 1 * (xn ^ 2 * r t ^ 2 + 1 * A ^ 2) := by
    linarith [mul_pos (pow_pos (height_pos x) 2) (pow_pos hr_pos 2), sq_nonneg A]
  have huniv := normalized_divVec_sphereLevelFunction gR 1 (one_pow 2)
    ofRiemannianBundle_prod_apply hJ hc hk hr ht hsph hpos
  dsimp only at huniv
  rw [show Real.sqrt (1 * (xn ^ 2 * r t ^ 2 + 1 * A ^ 2)) = S by simp [S]] at huniv
  have hfield_eq :
      (fun z : UpperHalfSpace E × ℝ ↦
        ‖Manifold.mgradient (I_P E) (sphereLevelFunction c k r) z‖⁻¹ •
          Manifold.mgradient (I_P E) (sphereLevelFunction c k r) z) =
      fun z : UpperHalfSpace E × ℝ ↦
        (Real.sqrt (1 * gR z (pseudoGradient gR (sphereLevelFunction c k r) z)
          (pseudoGradient gR (sphereLevelFunction c k r) z)))⁻¹ •
          pseudoGradient gR (sphereLevelFunction c k r) z := by
    ext z
    rw [← mgradient_eq_pseudoGradient_ofRiemannianBundle, one_mul,
      Manifold.ContMDiffNondegenerateMetric.ofRiemannianBundle_apply,
      real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  have hf_at : ContMDiffAt (I_P E) 𝓘(ℝ) 2 (sphereLevelFunction c k r) (x, t) :=
    (contMDiffOn_sphereLevelFunction hc hk hr).contMDiffAt
      ((isOpen_univ.prod hJ).mem_nhds ⟨mem_univ x, ht⟩)
  have hG_md : MDifferentiableAt (I_P E) (I_P E).tangent
      (fun z ↦ (⟨z, Manifold.mgradient (I_P E) (sphereLevelFunction c k r) z⟩ :
        TangentBundle (I_P E) (UpperHalfSpace E × ℝ))) (x, t) := by
    let _ : IsManifold (I_P E) (1 + 1) (UpperHalfSpace E × ℝ) :=
      IsManifold.of_le (n := ∞) (by simp)
    exact (Manifold.contMDiffAt_mgradient (I := I_P E) (n := 1)
      (by simpa only [one_add_one_eq_two] using hf_at)).mdifferentiableAt one_ne_zero
  obtain ⟨hc1, _⟩ := differentiableAt_and_deriv_of_contDiffOn_two hJ ht hc
  obtain ⟨hk1, _⟩ := differentiableAt_and_deriv_of_contDiffOn_two hJ ht hk
  obtain ⟨hr1, _⟩ := differentiableAt_and_deriv_of_contDiffOn_two hJ ht hr
  have hG_ne := mgradient_sphereLevelFunction_ne_zero hc1 hk1 hr1 hsph hr_pos
  have hnorm_sq_md : MDifferentiableAt (I_P E) 𝓘(ℝ)
      (fun z ↦ inner ℝ (Manifold.mgradient (I_P E) (sphereLevelFunction c k r) z)
        (Manifold.mgradient (I_P E) (sphereLevelFunction c k r) z)) (x, t) := by
    simpa only [gR, Manifold.ContMDiffNondegenerateMetric.ofRiemannianBundle_apply] using
      gR.mdifferentiableAt_apply hG_md hG_md
  have hscale_md : MDifferentiableAt (I_P E) 𝓘(ℝ)
      (fun z ↦ ‖Manifold.mgradient (I_P E) (sphereLevelFunction c k r) z‖⁻¹) (x, t) := by
    have hinner_pos : 0 < inner ℝ (Manifold.mgradient (I_P E) (sphereLevelFunction c k r) (x, t))
        (Manifold.mgradient (I_P E) (sphereLevelFunction c k r) (x, t)) := by
      rw [real_inner_self_eq_norm_sq]; positivity
    have hd := ((Real.hasDerivAt_sqrt hinner_pos.ne').inv
      (Real.sqrt_pos.mpr hinner_pos).ne').differentiableAt
    rw [show (fun z ↦ ‖Manifold.mgradient (I_P E) (sphereLevelFunction c k r) z‖⁻¹) =
        (fun u : ℝ ↦ (Real.sqrt u)⁻¹) ∘
          (fun z ↦ inner ℝ (Manifold.mgradient (I_P E) (sphereLevelFunction c k r) z)
            (Manifold.mgradient (I_P E) (sphereLevelFunction c k r) z)) by
      ext z; change _ = (Real.sqrt _)⁻¹; rw [norm_eq_sqrt_real_inner]]
    exact hd.mdifferentiableAt.comp (x, t) hnorm_sq_md
  have hZ_md : MDifferentiableAt (I_P E) (I_P E).tangent
      (fun z ↦ (⟨z, ‖Manifold.mgradient (I_P E) (sphereLevelFunction c k r) z‖⁻¹ •
        Manifold.mgradient (I_P E) (sphereLevelFunction c k r) z⟩ :
        TangentBundle (I_P E) (UpperHalfSpace E × ℝ))) (x, t) :=
    hscale_md.smul_section hG_md
  change S ^ 3 * Manifold.divergence (I_P E)
      (fun z ↦ ‖Manifold.mgradient (I_P E) (sphereLevelFunction c k r) z‖⁻¹ •
        Manifold.mgradient (I_P E) (sphereLevelFunction c k r) z) (x, t) = _
  rw [divergence_eq_divVec_ofRiemannianBundle hZ_md, hfield_eq]; exact huniv

/-- **Specialization of the Riemannian normalized divergence identity to `c = 0`**
(exact match with equation `(2.2)` of `arXiv:1002.3897v1`). -/
theorem riemannian_normalized_divergence_sphereLevelFunction_zero_center
    {k r : ℝ → ℝ} {J : Set ℝ} (hJ : IsOpen J)
    (hk : ContDiffOn ℝ 2 k J) (hr : ContDiffOn ℝ 2 r J)
    {x : UpperHalfSpace E} {t : ℝ} (ht : t ∈ J)
    (hsph : x ∈ euclideanUpperSphere (0 : E) (k t) (r t)) (hr_pos : 0 < r t) :
    let xn : ℝ := height x
    let n : ℕ := Module.finrank ℝ (WithLp 2 (E × ℝ))
    let k' : ℝ := deriv k t
    let r' : ℝ := deriv r t
    let k'' : ℝ := deriv (deriv k) t
    let r'' : ℝ := deriv (deriv r) t
    let S : ℝ := Real.sqrt (xn ^ 2 * r t ^ 2 + (k' * xn + r t * r' - k t * k') ^ 2)
    S ^ 3 * Manifold.divergence (𝓘(ℝ, WithLp 2 (E × ℝ)).prod 𝓘(ℝ, ℝ))
        (fun z ↦ ‖Manifold.mgradient (𝓘(ℝ, WithLp 2 (E × ℝ)).prod 𝓘(ℝ, ℝ))
          (sphereLevelFunction (0 : ℝ → E) k r) z‖⁻¹ •
          Manifold.mgradient (𝓘(ℝ, WithLp 2 (E × ℝ)).prod 𝓘(ℝ, ℝ))
            (sphereLevelFunction (0 : ℝ → E) k r) z) (x, t) =
      (2 * r t * r' * k' + ((n : ℝ) - 2) * k t * k' ^ 2 +
          ((n : ℝ) - 1) * k t * r t ^ 2 - r t ^ 2 * k'') * xn ^ 3 +
        ((k' ^ 2 + r' ^ 2 - r t * r'' + k t * k'') * r t ^ 2 +
          2 * ((n : ℝ) - 3) * k t * k' * r t * r' -
          2 * ((n : ℝ) - 2) * k' ^ 2 * k t ^ 2) * xn ^ 2 +
        k t * ((n : ℝ) - 2) * (r t * r' - k t * k') ^ 2 * xn := by
  intro xn n k' r' k'' r'' S
  have h0 := riemannian_normalized_divergence_sphereLevelFunction (c := (0 : ℝ → E)) hJ
    contDiffOn_const hk hr ht hsph hr_pos
  have hdc : deriv (0 : ℝ → E) t = 0 := deriv_const t (0 : E)
  have hdc2 : deriv (deriv (0 : ℝ → E)) t = 0 := by
    rw [show deriv (0 : ℝ → E) = 0 by ext s; exact deriv_const s (0 : E)]
    exact deriv_const t (0 : E)
  have hS : Real.sqrt (xn ^ 2 * r t ^ 2 +
      (inner ℝ ((x : WithLp 2 (E × ℝ)).fst - (0 : ℝ → E) t) (deriv (0 : ℝ → E) t) +
        (xn - k t) * k' + r t * r') ^ 2) = S := by
    rw [hdc, inner_zero_right, zero_add]; congr 1; ring
  dsimp only at h0
  rw [hS, hdc, hdc2, norm_zero, zero_pow two_ne_zero, inner_zero_right,
    sphereDivergencePoly_def] at h0
  rw [h0]; ring

end RiemannianFormulas

/-! ### 5. Lorentzian Gradient, Quadratic Form, and Normalized Divergence (`ε = -1`) -/

section LorentzianFormulas

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private theorem lorentzProductMetric_prod_apply (q : UpperHalfSpace E × ℝ)
    (u v : TangentSpace (I_P E) q) :
    lorentzProductMetric q u v =
      inner ℝ (ambientVec u).1 (ambientVec v).1 / height q.1 ^ 2 +
        (-1) * ((ambientVec u).2 * (ambientVec v).2) := by
  rw [lorentzProductMetric_apply, UpperHalfSpace.inner_def]; ring

/-- **Lorentzian coordinate gradient of `sphereLevelFunction c k r`** (Section 3, line 306).
In ambient coordinates on `UpperHalfSpace E × ℝ`, `∇^L f(x, t)` has `ℍⁿ`-component
`(2 * x_n² • (x_E - c t), 2 * x_n² * (x_n - k t))` and `ℝ`-component `+2 * A`. -/
theorem tangentSpaceProdEquiv_lorentzGradient_sphereLevelFunction
    {c : ℝ → E} {k r : ℝ → ℝ} (x : UpperHalfSpace E) {t : ℝ}
    (hc : DifferentiableAt ℝ c t) (hk : DifferentiableAt ℝ k t) (hr : DifferentiableAt ℝ r t) :
    let y : E := (x : WithLp 2 (E × ℝ)).fst - c t
    let xn : ℝ := height x
    let A : ℝ := inner ℝ y (deriv c t) + (xn - k t) * deriv k t + r t * deriv r t
    let G := lorentzGradient (sphereLevelFunction c k r) (x, t)
    tangentSpaceCastModel 𝓘(ℝ, WithLp 2 (E × ℝ)) x (Manifold.tangentSpaceProdEquiv (x, t) G).1 =
        WithLp.toLp 2 ((2 * xn ^ 2) • y, 2 * xn ^ 2 * (xn - k t)) ∧
      NormedSpace.fromTangentSpace t (Manifold.tangentSpaceProdEquiv (x, t) G).2 = 2 * A := by
  intro y xn A G
  have h := pseudoGradient_sphereLevelFunction_coord lorentzProductMetric (-1) (by norm_num)
    lorentzProductMetric_prod_apply x hc hk hr
  exact ⟨congrArg Prod.fst h,
    by simpa only [G, A, y, xn] using (congrArg Prod.snd h).trans (by ring)⟩

/-- **Lorentzian quadratic form of `lorentzGradient (sphereLevelFunction c k r)`** (Section 3,
line 310): `-g_L(∇^L f, ∇^L f) = 4 * (-x_n² * (‖y‖² + (x_n - k t)²) + A²)`. -/
theorem neg_lorentzProductMetric_lorentzGradient_sphereLevelFunction
    {c : ℝ → E} {k r : ℝ → ℝ} (x : UpperHalfSpace E) {t : ℝ}
    (hc : DifferentiableAt ℝ c t) (hk : DifferentiableAt ℝ k t) (hr : DifferentiableAt ℝ r t) :
    let y : E := (x : WithLp 2 (E × ℝ)).fst - c t
    let xn : ℝ := height x
    let A : ℝ := inner ℝ y (deriv c t) + (xn - k t) * deriv k t + r t * deriv r t;
    -lorentzProductMetric (x, t)
        (lorentzGradient (sphereLevelFunction c k r) (x, t))
        (lorentzGradient (sphereLevelFunction c k r) (x, t)) =
      4 * (-xn ^ 2 * (‖y‖ ^ 2 + (xn - k t) ^ 2) + A ^ 2) := by
  intro y xn A
  obtain ⟨h1, h2⟩ := tangentSpaceProdEquiv_lorentzGradient_sphereLevelFunction x hc hk hr
  rw [lorentzProductMetric_prod_apply]
  dsimp only [ambientVec]
  change -(inner ℝ _ _ / xn ^ 2 + (-1) * (_ * _)) = _
  rw [h1, h2, WithLp.prod_inner_apply]
  simp only [real_inner_self_eq_norm_sq, RCLike.inner_apply, conj_trivial]
  have hnorm1 : ‖(2 * xn ^ 2) • y‖ ^ 2 = 4 * xn ^ 4 * ‖y‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
  change -((‖(2 * xn ^ 2) • y‖ ^ 2 +
      2 * xn ^ 2 * (xn - k t) * (2 * xn ^ 2 * (xn - k t))) / xn ^ 2 +
      (-1) * (2 * A * (2 * A))) = _
  rw [hnorm1]
  have hxn_ne : xn ≠ 0 := (height_pos x).ne'
  field_simp [hxn_ne]; ring

/-- On any positive-radius sphere `x ∈ euclideanUpperSphere (c t) (k t) (r t)` (`0 < r t`), the
Lorentzian gradient `lorentzGradient (sphereLevelFunction c k r) (x, t)` is never zero because its
`ℍⁿ`-component has strictly positive squared Euclidean norm `4 * x_n⁴ * r t² > 0`. -/
theorem lorentzGradient_sphereLevelFunction_ne_zero
    {c : ℝ → E} {k r : ℝ → ℝ} {x : UpperHalfSpace E} {t : ℝ}
    (hc : DifferentiableAt ℝ c t) (hk : DifferentiableAt ℝ k t) (hr : DifferentiableAt ℝ r t)
    (hsph : x ∈ euclideanUpperSphere (c t) (k t) (r t)) (hr_pos : 0 < r t) :
    lorentzGradient (sphereLevelFunction c k r) (x, t) ≠ 0 := by
  intro h0
  obtain ⟨h1, _⟩ := tangentSpaceProdEquiv_lorentzGradient_sphereLevelFunction x hc hk hr
  rw [h0, map_zero, Prod.fst_zero, map_zero] at h1
  have hsq := congrArg (fun v : WithLp 2 (E × ℝ) ↦ ‖v‖ ^ 2) h1
  rw [norm_zero, zero_pow two_ne_zero, WithLp.prod_norm_sq_eq_of_L2] at hsq
  change 0 = ‖(2 * height x ^ 2) • ((x : WithLp 2 (E × ℝ)).fst - c t)‖ ^ 2 +
    ‖2 * height x ^ 2 * (height x - k t)‖ ^ 2 at hsq
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, Real.norm_eq_abs, sq_abs] at hsq
  have hsph' : ‖(x : WithLp 2 (E × ℝ)).fst - c t‖ ^ 2 + (height x - k t) ^ 2 = r t ^ 2 := by
    simpa [mem_euclideanUpperSphere_iff] using hsph
  have hcalc : (2 * height x ^ 2) ^ 2 * ‖(x : WithLp 2 (E × ℝ)).fst - c t‖ ^ 2 +
      (2 * height x ^ 2 * (height x - k t)) ^ 2 = 4 * height x ^ 4 * r t ^ 2 := by
    linear_combination (4 * height x ^ 4) * hsph'
  have hht := height_pos x
  linarith [show 0 < 4 * height x ^ 4 * r t ^ 2 by positivity]

/-- **Repaired Lorentzian normalized divergence identity** (corresponding to equation `(3.2)` of
`arXiv:1002.3897v1`, for arbitrary moving centers `c`). -/
theorem lorentzian_normalized_divergence_sphereLevelFunction
    {c : ℝ → E} {k r : ℝ → ℝ} {J : Set ℝ} (hJ : IsOpen J)
    (hc : ContDiffOn ℝ 2 c J) (hk : ContDiffOn ℝ 2 k J) (hr : ContDiffOn ℝ 2 r J)
    {x : UpperHalfSpace E} {t : ℝ} (ht : t ∈ J)
    (hsph : x ∈ euclideanUpperSphere (c t) (k t) (r t))
    (htimelike : 0 < -(height x ^ 2 * r t ^ 2) +
      (inner ℝ ((x : WithLp 2 (E × ℝ)).fst - c t) (deriv c t) +
        (height x - k t) * deriv k t + r t * deriv r t) ^ 2) :
    let y : E := (x : WithLp 2 (E × ℝ)).fst - c t
    let xn : ℝ := height x
    let A : ℝ := inner ℝ y (deriv c t) + (xn - k t) * deriv k t + r t * deriv r t
    let S_L : ℝ := Real.sqrt (-(xn ^ 2 * r t ^ 2) + A ^ 2)
    let Z : Π z : UpperHalfSpace E × ℝ,
        TangentSpace (𝓘(ℝ, WithLp 2 (E × ℝ)).prod 𝓘(ℝ, ℝ)) z :=
      fun z ↦ (Real.sqrt (-lorentzProductMetric z
        (lorentzGradient (sphereLevelFunction c k r) z)
        (lorentzGradient (sphereLevelFunction c k r) z)))⁻¹ •
        lorentzGradient (sphereLevelFunction c k r) z
    S_L ^ 3 * Manifold.divVec lorentzProductMetric.leviCivitaConnection Z (x, t) =
      sphereDivergencePoly (-1) (Module.finrank ℝ (WithLp 2 (E × ℝ))) (k t) (r t)
        (deriv k t) (deriv r t) (deriv (deriv k) t) (deriv (deriv r) t)
        (‖deriv c t‖ ^ 2) (inner ℝ y (deriv c t)) (inner ℝ y (deriv (deriv c) t)) xn := by
  intro y xn A S_L Z
  have hpos : 0 < (-1 : ℝ) * (xn ^ 2 * r t ^ 2 + (-1 : ℝ) * A ^ 2) := by linarith
  have huniv := normalized_divVec_sphereLevelFunction lorentzProductMetric (-1) (by norm_num)
    lorentzProductMetric_prod_apply hJ hc hk hr ht hsph hpos
  dsimp only at huniv
  have hS_eq : Real.sqrt ((-1 : ℝ) * (xn ^ 2 * r t ^ 2 + (-1 : ℝ) * A ^ 2)) = S_L := by
    dsimp only [S_L]; congr 1; ring
  have hZ_eq : (fun z : UpperHalfSpace E × ℝ ↦
        (Real.sqrt ((-1 : ℝ) * lorentzProductMetric z
          (pseudoGradient lorentzProductMetric (sphereLevelFunction c k r) z)
          (pseudoGradient lorentzProductMetric (sphereLevelFunction c k r) z)))⁻¹ •
          pseudoGradient lorentzProductMetric (sphereLevelFunction c k r) z) = Z := by
    ext z
    change (Real.sqrt ((-1 : ℝ) * lorentzProductMetric z
      (lorentzGradient (sphereLevelFunction c k r) z)
      (lorentzGradient (sphereLevelFunction c k r) z)))⁻¹ •
      lorentzGradient (sphereLevelFunction c k r) z = Z z
    simp only [Z, neg_one_mul]
  rwa [hS_eq, hZ_eq] at huniv

end LorentzianFormulas

end

end Papers.arxiv_1002_3897
