module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vladimir V. Kisil, "Covariant Transform", arXiv:1011.3947v2, https://arxiv.org/abs/1011.3947v2
(published in J. Phys.: Conf. Ser. 284 (2011), 012038, DOI: 10.1088/1742-6596/284/1/012038).
Original paper copyright (c) 2010 Vladimir V. Kisil, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties
(see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Group.Measure
public import Papers.arxiv_1011_3947.Core
public import Papers.arxiv_1011_3947.OperatorExamples

import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Reduced Covariant Transforms and Homogeneous-Space Pairings

This module formalizes Examples 20, 29, and 30 together with the Section 4 semidirect-product and
subgroup-extended pairing constructions from Vladimir V. Kisil, *Covariant Transform*
(`arXiv:1011.3947v2`), verified under standard Lean axioms.

## Source correspondence

* Section 3, Example 20 (lines 519–540): `charOfJointEigenvector`, `circleCharOfJointEigenvector`,
  `isInducedFiducialChar_waveletFiducial`, `reducedWaveletModulus`, `reducedWaveletTransform`,
  `IsSquareIntegrableModH`, `IsSquareIntegrableModH.orbit`.
* Section 4, Examples 29–30 (`covariant-transfrom.tex:821-842`): `haarPairing`, `haarWeakInverseOp`,
  `haarWeakInverseOp_haarAnalysisOp_eq_smul`, `haarWeakInverseOp_haarAnalysisOp_normalized`,
  `haarWeakInverseCLM_of_irreducible`, `IsQuasiInvariantCocycle`, `homogWeightedPairing`,
  `homogWeakInverseOp`, `homogWeakInverseOp_intertwines`, `homogWeakInverseOp_analysis_eq_smul`,
  `s3Homog_quasiInvariant_witness`, `s3Homog_reconstruction_witness`.
* Section 4 prose (lines 901–903): `IsSemiDirectInducedPairing`, `semiDirectBoundaryPairing`,
  `IsSubgroupExtendedPairing`, `weakInverseCovariantTransform_intertwines_subgroupExtended`.
-/

public section

namespace Papers.arxiv_1011_3947

open scoped ComplexConjugate InnerProductSpace

section InternalHelpers

private lemma ofReal_eq_coe_toNNReal {x : ℝ} (hx : 0 ≤ x) :
    ENNReal.ofReal x = ((Real.toNNReal x : NNReal) : ENNReal) := by
  rw [ENNReal.ofReal_eq_coe_nnreal hx]
  exact congrArg (fun r : NNReal ↦ (r : ENNReal)) (Subtype.ext (Real.coe_toNNReal x hx).symm)

private lemma memLp_two_toLp_norm_sq {Ω : Type*} [MeasurableSpace Ω] {ν : MeasureTheory.Measure Ω}
    {φ : Ω → ℂ} (hφ : MeasureTheory.MemLp φ 2 ν) : ‖hφ.toLp φ‖ ^ 2 = ∫ x : Ω, ‖φ x‖ ^ 2 ∂ν := by
  rw [(inner_self_eq_norm_sq (𝕜 := ℂ) (hφ.toLp φ)).symm, MeasureTheory.L2.inner_def]
  have hint : (∫ x : Ω, ⟪(hφ.toLp φ) x, (hφ.toLp φ) x⟫_ℂ ∂ν) =
      ∫ x : Ω, ((‖φ x‖ ^ 2 : ℝ) : ℂ) ∂ν := by
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [hφ.coeFn_toLp] with x hx; simp [hx, inner_self_eq_norm_sq_to_K]
  rw [hint, integral_complex_ofReal]; rfl

private noncomputable def lpAnalysisLinear {Ω V : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup V] [NormedSpace ℂ V] (ν : MeasureTheory.Measure Ω)
    (φ : Ω → (V →L[ℂ] ℂ)) (hmem : ∀ u : V, MeasureTheory.MemLp (fun x ↦ φ x u) 2 ν) :
    V →ₗ[ℂ] MeasureTheory.Lp ℂ 2 ν where
  toFun u := (hmem u).toLp (fun x ↦ φ x u)
  map_add' u₁ u₂ := by
    rw [← MeasureTheory.MemLp.toLp_add (hmem u₁) (hmem u₂)]
    refine MeasureTheory.MemLp.toLp_congr (hmem (u₁ + u₂)) ((hmem u₁).add (hmem u₂)) ?_
    filter_upwards with x; exact map_add (φ x) u₁ u₂
  map_smul' c u := by
    apply MeasureTheory.Lp.ext
    filter_upwards [(hmem (c • u)).coeFn_toLp, (hmem u).coeFn_toLp,
      MeasureTheory.Lp.coeFn_smul c ((hmem u).toLp (fun x ↦ φ x u))] with x hx1 hx2 hx3
    rw [RingHom.id_apply, hx1, hx3, Pi.smul_apply, hx2, map_smul]

private noncomputable def lpAnalysisCLM {Ω V : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V] (ν : MeasureTheory.Measure Ω)
    (φ : Ω → (V →L[ℂ] ℂ)) (hmem : ∀ u : V, MeasureTheory.MemLp (fun x ↦ φ x u) 2 ν) :
    V →L[ℂ] MeasureTheory.Lp ℂ 2 ν :=
  ContinuousLinearMap.ofSeqClosedGraph (g := lpAnalysisLinear ν φ hmem) fun u v y hu hy ↦ by
    obtain ⟨ns, hns, hae⟩ := (MeasureTheory.tendstoInMeasure_of_tendsto_Lp hy).exists_seq_tendsto_ae
    have hseq : ∀ᵐ x ∂ν, ∀ i : ℕ, (lpAnalysisLinear ν φ hmem (u (ns i))) x = φ x (u (ns i)) :=
      MeasureTheory.ae_all_iff.mpr fun i ↦ (hmem (u (ns i))).coeFn_toLp
    apply MeasureTheory.Lp.ext
    filter_upwards [hae, hseq, (hmem v).coeFn_toLp] with x hx hxi hvx
    have hx' : Filter.Tendsto (fun i ↦ φ x (u (ns i))) Filter.atTop (nhds (y x)) := by
      simpa only [Function.comp_apply, hxi] using hx
    change y x = ((hmem v).toLp (fun x ↦ φ x v)) x; rw [hvx]
    exact tendsto_nhds_unique hx' (((φ x).continuous.tendsto v).comp (hu.comp hns.tendsto_atTop))

private lemma lpAnalysisCLM_coeFn {Ω V : Type*} [MeasurableSpace Ω] [NormedAddCommGroup V]
    [NormedSpace ℂ V] [CompleteSpace V] (ν : MeasureTheory.Measure Ω) (φ : Ω → (V →L[ℂ] ℂ))
    (hmem : ∀ u : V, MeasureTheory.MemLp (fun x ↦ φ x u) 2 ν) (u : V) :
    (lpAnalysisCLM ν φ hmem u : Ω → ℂ) =ᵐ[ν] fun x ↦ φ x u := (hmem u).coeFn_toLp

private lemma lpAnalysisCLM_norm_sq {Ω V : Type*} [MeasurableSpace Ω] [NormedAddCommGroup V]
    [NormedSpace ℂ V] [CompleteSpace V] (ν : MeasureTheory.Measure Ω) (φ : Ω → (V →L[ℂ] ℂ))
    (hmem : ∀ u : V, MeasureTheory.MemLp (fun x ↦ φ x u) 2 ν) (u : V) :
    ‖lpAnalysisCLM ν φ hmem u‖ ^ 2 = ∫ x : Ω, ‖φ x u‖ ^ 2 ∂ν := memLp_two_toLp_norm_sq (hmem u)

private lemma adjoint_comp_eq_smul_of_norm_sq {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
    (A : V →L[ℂ] W) {c : ℝ} (hnorm : ∀ u : V, ‖A u‖ ^ 2 = c * ‖u‖ ^ 2) (u : V) :
    A.adjoint (A u) = (c : ℂ) • u := by
  let S : V →ₗ[ℂ] V := (A.adjoint.comp A).toLinearMap
  let T : V →ₗ[ℂ] V := (c : ℂ) • LinearMap.id
  refine DFunLike.congr_fun ((ext_inner_map S T).mp fun x ↦ ?_) u
  change ⟪A.adjoint (A x), x⟫_ℂ = ⟪(c : ℂ) • x, x⟫_ℂ
  rw [ContinuousLinearMap.adjoint_inner_left, inner_smul_left, Complex.conj_ofReal,
    inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]
  have hx_eq : ((‖A x‖ ^ 2 : ℝ) : ℂ) = ((c * ‖x‖ ^ 2 : ℝ) : ℂ) := by rw [hnorm x]
  push_cast at hx_eq ⊢; exact hx_eq

end InternalHelpers

/-! ### Reduced Covariant Transform on `G ⧸ H` -/

section ReducedAndPairings

section Example20

/-- Given a nonzero joint `H`-eigenvector `v₀ ≠ 0` satisfying `∀ h : H, ρ h v₀ = χ₀ h • v₀`,
the eigenvalue map `χ₀ : H → ℂ` is automatically a group character `H →* ℂ`. -/
def charOfJointEigenvector {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ G V} {H : Subgroup G} {v₀ : V} (hv₀_ne : v₀ ≠ 0) {χ₀ : H → ℂ}
    (hv₀ : ∀ h : H, ρ h v₀ = χ₀ h • v₀) : H →* ℂ where
  toFun := χ₀
  map_one' := smul_left_injective ℂ hv₀_ne <| by
    dsimp only; rw [← hv₀ 1, Subgroup.coe_one, map_one, one_apply_eq_self, one_smul]
  map_mul' h₁ h₂ := smul_left_injective ℂ hv₀_ne <| by
    dsimp only; rw [← hv₀ (h₁ * h₂), Subgroup.coe_mul, map_mul, mul_apply_eq_comp, hv₀ h₂,
      map_smul, hv₀ h₁, smul_smul, mul_comm]

@[simp, grind =]
theorem charOfJointEigenvector_apply {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ G V} {H : Subgroup G} {v₀ : V} (hv₀_ne : v₀ ≠ 0) {χ₀ : H → ℂ}
    (hv₀ : ∀ h : H, ρ h v₀ = χ₀ h • v₀) (h : H) :
    charOfJointEigenvector hv₀_ne hv₀ h = χ₀ h := by rfl

variable {G V : Type*} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- Every joint eigenvalue `χ₀ h` of `v₀ ≠ 0` under a unitary representation has unit modulus. -/
theorem norm_eigenvalue_of_isUnitaryRep {ρ : Representation ℂ G V} (hρ : IsUnitaryRep ρ)
    {H : Subgroup G} {v₀ : V} (hv₀_ne : v₀ ≠ 0) {χ₀ : H → ℂ}
    (hv₀ : ∀ h : H, ρ h v₀ = χ₀ h • v₀) (h : H) : ‖χ₀ h‖ = 1 := by
  have h1 : ‖χ₀ h • v₀‖ = ‖v₀‖ := by rw [← hv₀ h]; exact hρ.norm_map (h : G) v₀
  rw [norm_smul] at h1
  exact mul_right_cancel₀ (norm_ne_zero_iff.mpr hv₀_ne) (by simpa using h1)

/-- For unitary `ρ` and `v₀ ≠ 0`, `charOfJointEigenvector hv₀_ne hv₀` has unit modulus. -/
theorem norm_charOfJointEigenvector {ρ : Representation ℂ G V} (hρ : IsUnitaryRep ρ)
    {H : Subgroup G} {v₀ : V} (hv₀_ne : v₀ ≠ 0) {χ₀ : H → ℂ}
    (hv₀ : ∀ h : H, ρ h v₀ = χ₀ h • v₀) (h : H) :
    ‖charOfJointEigenvector hv₀_ne hv₀ h‖ = 1 :=
  norm_eigenvalue_of_isUnitaryRep hρ hv₀_ne hv₀ h

/-- Unitary `Circle`-valued character `H →* Circle` induced by a nonzero joint `H`-eigenvector. -/
def circleCharOfJointEigenvector {ρ : Representation ℂ G V} (hρ : IsUnitaryRep ρ)
    {H : Subgroup G} {v₀ : V} (hv₀_ne : v₀ ≠ 0) {χ₀ : H → ℂ}
    (hv₀ : ∀ h : H, ρ h v₀ = χ₀ h • v₀) : H →* Circle where
  toFun h := ⟨χ₀ h, mem_sphere_zero_iff_norm.mpr (norm_eigenvalue_of_isUnitaryRep hρ hv₀_ne hv₀ h)⟩
  map_one' := Subtype.ext (charOfJointEigenvector hv₀_ne hv₀).map_one
  map_mul' h₁ h₂ := Subtype.ext ((charOfJointEigenvector hv₀_ne hv₀).map_mul h₁ h₂)

@[simp, grind =]
theorem coe_circleCharOfJointEigenvector_apply {ρ : Representation ℂ G V} (hρ : IsUnitaryRep ρ)
    {H : Subgroup G} {v₀ : V} (hv₀_ne : v₀ ≠ 0) {χ₀ : H → ℂ}
    (hv₀ : ∀ h : H, ρ h v₀ = χ₀ h • v₀) (h : H) :
    (circleCharOfJointEigenvector hρ hv₀_ne hv₀ h : ℂ) = χ₀ h := by rfl

/-- `waveletFiducialLeft v₀` is induced by `χ` whenever `v₀` is a joint `H`-eigenvector. -/
theorem isInducedFiducialChar_waveletFiducialLeft {ρ : Representation ℂ G V} (hρ : IsUnitaryRep ρ)
    {H : Subgroup G} {χ : H →* ℂ} {v₀ : V} (hv₀ : ∀ h : H, ρ h v₀ = χ h • v₀) :
    IsInducedFiducialChar (repToPermHom ρ) χ (waveletFiducialLeft v₀) := fun h v ↦ by
  rw [repToPermHom_apply, waveletFiducialLeft_apply, waveletFiducialLeft_apply,
    ← hρ.inner_inv_left (h : G) v₀ v, show (h : G)⁻¹ = ((h⁻¹ : H) : G) from rfl, hv₀ h⁻¹]
  by_cases hv : v₀ = 0
  · simp [hv]
  · have hconj : starRingEnd ℂ (χ h⁻¹) = χ h := by
      rw [map_inv, ← Complex.star_def, RCLike.star_def, Complex.inv_def,
        Complex.normSq_eq_norm_sq, norm_eigenvalue_of_isUnitaryRep hρ hv hv₀ h]; simp
    rw [inner_smul_left, hconj]; rfl

/-- `waveletFiducial v₀` is induced by `star (χ ·)` whenever `v₀` is a joint `H`-eigenvector. -/
theorem isInducedFiducialChar_waveletFiducial {ρ : Representation ℂ G V} (hρ : IsUnitaryRep ρ)
    {H : Subgroup G} {χ : H →* ℂ} {v₀ : V} (hv₀ : ∀ h : H, ρ h v₀ = χ h • v₀) :
    IsInducedFiducialChar (repToPermHom ρ)
      { toFun h := star (χ h), map_one' := by simp, map_mul' h₁ h₂ := by simp }
      (waveletFiducial v₀) := fun h v ↦ by
  rw [repToPermHom_apply, waveletFiducial_apply, waveletFiducial_apply,
    ← hρ.inner_inv_right (h : G) v v₀, show (h : G)⁻¹ = ((h⁻¹ : H) : G) from rfl, hv₀ h⁻¹]
  by_cases hv : v₀ = 0
  · simp [hv]
  · have hconj : χ h⁻¹ = star (χ h) := by
      rw [map_inv, Complex.inv_def, Complex.normSq_eq_norm_sq,
        norm_eigenvalue_of_isUnitaryRep hρ hv hv₀ h]; simp
    rw [inner_smul_right, hconj]; rfl

/-- Canonical section-independent modulus `q ↦ ‖⟪v, ρ g v₀⟫‖` on `G ⧸ H` induced by any joint
`H`-eigenvector `∀ h : H, ρ h v₀ = χ h • v₀` of a unitary representation `ρ`. -/
noncomputable def reducedWaveletModulus {H : Subgroup G} (ρ : Representation ℂ G V)
    (hρ : IsUnitaryRep ρ) {χ : H → ℂ} {v₀ : V} (hv₀ : ∀ h : H, ρ h v₀ = χ h • v₀)
    (v : V) (q : G ⧸ H) : ℝ :=
  Quotient.liftOn q (fun g : G ↦ ‖covariantTransformRep ρ (waveletFiducial v₀) v g‖)
    fun g₁ g₂ hrel ↦ by
      by_cases hv : v₀ = 0
      · simp [hv, covariantTransformRep_apply, waveletFiducial_apply]
      · let h : H := ⟨g₁⁻¹ * g₂, QuotientGroup.leftRel_apply.mp hrel⟩
        have hg₂ : g₂ = g₁ * (h : G) := by simp [h]
        rw [hg₂, covariantTransformRep_waveletFiducial hρ,
          covariantTransformRep_waveletFiducial hρ, map_mul, mul_apply_eq_comp, hv₀ h, map_smul,
          inner_smul_right, norm_mul, norm_eigenvalue_of_isUnitaryRep hρ hv hv₀ h, one_mul]

@[simp, grind =]
theorem reducedWaveletModulus_mk {H : Subgroup G} (ρ : Representation ℂ G V) (hρ : IsUnitaryRep ρ)
    {χ : H → ℂ} {v₀ : V} (hv₀ : ∀ h : H, ρ h v₀ = χ h • v₀) (v : V) (g : G) :
    reducedWaveletModulus ρ hρ hv₀ v (g : G ⧸ H) =
      ‖covariantTransformRep ρ (waveletFiducial v₀) v g‖ := by rfl

/-- Reduced covariant transform on `G ⧸ H` relative to a section `s : (G ⧸ H) → G`. -/
noncomputable def reducedWaveletTransform {H : Subgroup G} (ρ : Representation ℂ G V) (v₀ : V)
    (s : (G ⧸ H) → G) (v : V) (q : G ⧸ H) : ℂ :=
  covariantTransformRep ρ (waveletFiducial v₀) v (s q)

@[simp, grind =]
theorem reducedWaveletTransform_apply {H : Subgroup G} (ρ : Representation ℂ G V) (v₀ : V)
    (s : (G ⧸ H) → G) (v : V) (q : G ⧸ H) :
    reducedWaveletTransform ρ v₀ s v q =
      covariantTransformRep ρ (waveletFiducial v₀) v (s q) := by rfl

theorem norm_reducedWaveletTransform {H : Subgroup G} (ρ : Representation ℂ G V)
    (hρ : IsUnitaryRep ρ) {χ : H → ℂ} {v₀ : V} (hv₀ : ∀ h : H, ρ h v₀ = χ h • v₀)
    {s : (G ⧸ H) → G} (hs : ∀ q : G ⧸ H, QuotientGroup.mk (s q) = q) (v : V) (q : G ⧸ H) :
    ‖reducedWaveletTransform ρ v₀ s v q‖ = reducedWaveletModulus ρ hρ hv₀ v q := by
  change ‖covariantTransformRep ρ (waveletFiducial v₀) v (s q)‖ = _
  rw [← reducedWaveletModulus_mk ρ hρ hv₀ v (s q), show (s q : G ⧸ H) = q from hs q]

/-- Square-integrability modulo `H` on `G ⧸ H` with respect to a measure `μ_X`. -/
def IsSquareIntegrableModH {H : Subgroup G} [MeasurableSpace (G ⧸ H)]
    (μ_X : MeasureTheory.Measure (G ⧸ H)) (ρ : Representation ℂ G V) (hρ : IsUnitaryRep ρ)
    {χ : H → ℂ} {v₀ : V} (hv₀ : ∀ h : H, ρ h v₀ = χ h • v₀) : Prop :=
  MeasureTheory.MemLp (reducedWaveletModulus ρ hρ hv₀ v₀) 2 μ_X

@[simp, grind =]
theorem isSquareIntegrableModH_iff {H : Subgroup G} [MeasurableSpace (G ⧸ H)]
    {μ_X : MeasureTheory.Measure (G ⧸ H)} {ρ : Representation ℂ G V} {hρ : IsUnitaryRep ρ}
    {χ : H → ℂ} {v₀ : V} {hv₀ : ∀ h : H, ρ h v₀ = χ h • v₀} :
    IsSquareIntegrableModH μ_X ρ hρ hv₀ ↔
      MeasureTheory.MemLp (reducedWaveletModulus ρ hρ hv₀ v₀) 2 μ_X := by rfl

/-- Orbit invariance of `IsSquareIntegrableModH` under `G`-invariant measures on `G ⧸ H`. -/
theorem IsSquareIntegrableModH.orbit {H : Subgroup G} [MeasurableSpace (G ⧸ H)]
    {μ_X : MeasureTheory.Measure (G ⧸ H)} {ρ : Representation ℂ G V}
    (hρ : IsUnitaryRep ρ) {χ : H → ℂ} {v₀ : V} (hv₀ : ∀ h : H, ρ h v₀ = χ h • v₀)
    (hmp : ∀ g : G, MeasureTheory.MeasurePreserving (fun q : G ⧸ H ↦ g • q) μ_X μ_X)
    (hadm : IsSquareIntegrableModH μ_X ρ hρ hv₀) (g : G) :
    MeasureTheory.MemLp (reducedWaveletModulus ρ hρ hv₀ (ρ g v₀)) 2 μ_X := by
  have heq : reducedWaveletModulus ρ hρ hv₀ (ρ g v₀) =
      fun q : G ⧸ H ↦ reducedWaveletModulus ρ hρ hv₀ v₀ (g⁻¹ • q) := by
    ext q; induction q using QuotientGroup.induction_on with
    | H x =>
      change reducedWaveletModulus ρ hρ hv₀ (ρ g v₀) (x : G ⧸ H) =
        reducedWaveletModulus ρ hρ hv₀ v₀ ((g⁻¹ * x : G) : G ⧸ H)
      rw [reducedWaveletModulus_mk, reducedWaveletModulus_mk,
        covariantTransformRep_waveletFiducial hρ, covariantTransformRep_waveletFiducial hρ,
        map_mul, mul_apply_eq_comp, ← hρ.inner_inv_left g⁻¹ v₀ (ρ x v₀), inv_inv]
  rw [heq]; exact hadm.comp_measurePreserving (hmp g⁻¹)

end Example20

/-! ### Haar `L²` Pairing and Adjoint Weak-Inverse Reconstruction -/

section Example29

variable {G V : Type*} [MeasurableSpace G]

/-- Haar `L²(G, μ)` sesquilinear pairing `⟨f₁, f₂⟩ = ∫ g, f₁ g * star (f₂ g) ∂μ`. -/
noncomputable def haarPairing (μ : MeasureTheory.Measure G) (f₁ f₂ : G → ℂ) : ℂ :=
  ∫ g : G, f₁ g * star (f₂ g) ∂μ

theorem haarPairing_def (μ : MeasureTheory.Measure G) (f₁ f₂ : G → ℂ) :
    haarPairing μ f₁ f₂ = ∫ g : G, f₁ g * star (f₂ g) ∂μ := by rfl

/-- The set `L²(G, μ)` of square-integrable functions `G → ℂ`. -/
@[expose] def l2FunSet (μ : MeasureTheory.Measure G) : Set (G → ℂ) :=
  { f | MeasureTheory.MemLp f 2 μ }

variable [Group G]

theorem isLeftInvariantSubset_l2FunSet [MeasurableMul G] (μ : MeasureTheory.Measure G)
    [μ.IsMulLeftInvariant] : IsLeftInvariantSubset (l2FunSet μ) := fun g f hf ↦ by
  change MeasureTheory.MemLp (fun h ↦ f (g⁻¹ * h)) 2 μ
  exact hf.comp_measurePreserving (MeasureTheory.measurePreserving_mul_left μ g⁻¹)

/-- Left-invariance of `haarPairing μ` on `l2FunSet μ × l2FunSet μ` for a left Haar measure. -/
theorem isLeftInvariantPairing_haarPairing [MeasurableMul G] (μ : MeasureTheory.Measure G)
    [μ.IsMulLeftInvariant] : IsLeftInvariantPairing (l2FunSet μ) (l2FunSet μ) (haarPairing μ) := by
  refine ⟨isLeftInvariantSubset_l2FunSet μ, isLeftInvariantSubset_l2FunSet μ,
    fun g f₁ _ f₂ _ ↦ ?_⟩
  simp only [haarPairing, leftRegularAction_apply]
  exact MeasureTheory.integral_mul_left_eq_self (fun x ↦ f₁ x * star (f₂ x)) g⁻¹

/-- Haar integration functional `f ↦ ∫ g, f g ∂μ` is left-invariant on `Integrable f μ`. -/
theorem isLeftInvariantFunctional_haar [MeasurableMul G] (μ : MeasureTheory.Measure G)
    [μ.IsMulLeftInvariant] :
    IsLeftInvariantFunctional { f : G → ℂ | MeasureTheory.Integrable f μ }
      (fun f ↦ ∫ g : G, f g ∂μ) :=
  ⟨fun g f hf ↦ by
    change MeasureTheory.Integrable (fun h ↦ f (g⁻¹ * h)) μ; exact hf.comp_mul_left g⁻¹,
   fun g f _ ↦ MeasureTheory.integral_mul_left_eq_self f g⁻¹⟩

/-- Frame-bounded analysis operator `V →L[ℂ] Lp ℂ 2 μ` sending `u ↦ (g ↦ ⟪ρ g v₀, u⟫_ℂ)`. -/
noncomputable def haarAnalysisOp [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (μ : MeasureTheory.Measure G) (ρ : Representation ℂ G V) (v₀ : V) (C : ℝ) (hC : 0 ≤ C)
    (hmem : ∀ u : V,
      MeasureTheory.MemLp (covariantTransformRep ρ (waveletFiducialLeft v₀) u) 2 μ)
    (hbound : ∀ u : V,
      ∫ g : G, ‖covariantTransformRep ρ (waveletFiducialLeft v₀) u g‖ ^ 2 ∂μ ≤ C * ‖u‖ ^ 2) :
    V →L[ℂ] MeasureTheory.Lp ℂ 2 μ :=
  LinearMap.mkContinuous (waveletAnalysisLinearMap μ ρ v₀ hmem) (Real.sqrt C) fun u ↦ by
    have hle : ‖(hmem u).toLp _‖ ^ 2 ≤ (Real.sqrt C * ‖u‖) ^ 2 := by
      rw [memLp_two_toLp_norm_sq (hmem u), mul_pow, Real.sq_sqrt hC]; exact hbound u
    change ‖(hmem u).toLp _‖ ≤ Real.sqrt C * ‖u‖
    nlinarith [norm_nonneg ((hmem u).toLp _), mul_nonneg (Real.sqrt_nonneg C) (norm_nonneg u)]

/-- Explicit Riesz/adjoint weak-inverse operator `Lp ℂ 2 μ →L[ℂ] V` on `L²(G, μ)`. -/
noncomputable def haarWeakInverseOp [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] (μ : MeasureTheory.Measure G) (ρ : Representation ℂ G V) (v₀ : V)
    (C : ℝ) (hC : 0 ≤ C)
    (hmem : ∀ u : V,
      MeasureTheory.MemLp (covariantTransformRep ρ (waveletFiducialLeft v₀) u) 2 μ)
    (hbound : ∀ u : V,
      ∫ g : G, ‖covariantTransformRep ρ (waveletFiducialLeft v₀) u g‖ ^ 2 ∂μ ≤ C * ‖u‖ ^ 2) :
    MeasureTheory.Lp ℂ 2 μ →L[ℂ] V :=
  (haarAnalysisOp μ ρ v₀ C hC hmem hbound).adjoint

/-- Weak inner-product characterization of `haarWeakInverseOp`. -/
theorem haarWeakInverseOp_inner [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (μ : MeasureTheory.Measure G) (ρ : Representation ℂ G V) (hρ : IsUnitaryRep ρ) (v₀ : V)
    (C : ℝ) (hC : 0 ≤ C)
    (hmem : ∀ u : V,
      MeasureTheory.MemLp (covariantTransformRep ρ (waveletFiducialLeft v₀) u) 2 μ)
    (hbound : ∀ u : V,
      ∫ g : G, ‖covariantTransformRep ρ (waveletFiducialLeft v₀) u g‖ ^ 2 ∂μ ≤ C * ‖u‖ ^ 2)
    (u : V) (f : MeasureTheory.Lp ℂ 2 μ) :
    ⟪u, haarWeakInverseOp μ ρ v₀ C hC hmem hbound f⟫_ℂ =
      ∫ g : G, star (⟪ρ g v₀, u⟫_ℂ) * f g ∂μ := by
  rw [haarWeakInverseOp, ContinuousLinearMap.adjoint_inner_right, MeasureTheory.L2.inner_def]
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [(hmem u).coeFn_toLp] with g hg
  have ha : ((haarAnalysisOp μ ρ v₀ C hC hmem hbound u : MeasureTheory.Lp ℂ 2 μ) : G → ℂ) g =
      ((hmem u).toLp _) g := by rfl
  rw [RCLike.inner_apply, ha, hg, covariantTransformRep_waveletFiducialLeft hρ, mul_comm,
    Complex.star_def]

/-- Weak-sense intertwining of the Haar weak-inverse reconstruction `haarWeakInverseOp`. -/
theorem haarWeakInverseOp_intertwines [MeasurableMul G] (μ : MeasureTheory.Measure G)
    [μ.IsMulLeftInvariant] [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (ρ : Representation ℂ G V) (hρ : IsUnitaryRep ρ) (v₀ : V) (C : ℝ) (hC : 0 ≤ C)
    (hmem : ∀ u : V,
      MeasureTheory.MemLp (covariantTransformRep ρ (waveletFiducialLeft v₀) u) 2 μ)
    (hbound : ∀ u : V,
      ∫ g : G, ‖covariantTransformRep ρ (waveletFiducialLeft v₀) u g‖ ^ 2 ∂μ ≤ C * ‖u‖ ^ 2)
    (g : G) {f : G → ℂ} (hf : f ∈ l2FunSet μ) :
    haarWeakInverseOp μ ρ v₀ C hC hmem hbound
        ((isLeftInvariantSubset_l2FunSet μ g f hf).toLp (leftRegularAction g f)) =
      ρ g (haarWeakInverseOp μ ρ v₀ C hC hmem hbound (hf.toLp f)) := by
  classical
  let M : (G → ℂ) → V := fun φ ↦
    if hφ : φ ∈ l2FunSet μ then haarWeakInverseOp μ ρ v₀ C hC hmem hbound (hφ.toLp φ) else 0
  have hL' : ∀ u : V, (fun h : G ↦ ⟪ρ h v₀, u⟫_ℂ) ∈ l2FunSet μ := fun u ↦ by
    have hfun : (fun h : G ↦ ⟪ρ h v₀, u⟫_ℂ) =
        covariantTransformRep ρ (waveletFiducialLeft v₀) u :=
      funext fun h ↦ (covariantTransformRep_waveletFiducialLeft hρ v₀ u h).symm
    rw [l2FunSet, Set.mem_ofPred_eq, hfun]; exact hmem u
  have hM : ∀ φ ∈ l2FunSet μ, ∀ u : V,
      ⟪u, M φ⟫_ℂ = haarPairing μ φ (fun h ↦ ⟪ρ h v₀, u⟫_ℂ) := fun φ hφ u ↦ by
    have hMeq : M φ = haarWeakInverseOp μ ρ v₀ C hC hmem hbound (hφ.toLp φ) := by
      dsimp only [M]; split_ifs; rfl
    rw [hMeq, haarWeakInverseOp_inner μ ρ hρ v₀ C hC hmem hbound, haarPairing]
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [hφ.coeFn_toLp] with x hx; rw [hx, mul_comm]
  simpa [M, hf, isLeftInvariantSubset_l2FunSet μ g f hf] using
    weakInverseCovariantTransform_intertwines_inner_right
      (isLeftInvariantPairing_haarPairing μ) (ρ := repToPermHom ρ) hρ hL' hM g hf

private lemma integral_norm_sq_waveletFiducialLeft_eq_waveletEnergy
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (μ : MeasureTheory.Measure G) (ρ : Representation ℂ G V) (v₀ u : V) :
    (∫ g : G, ‖covariantTransformRep ρ (waveletFiducialLeft v₀) u g‖ ^ 2 ∂μ) =
      waveletEnergy μ ρ v₀ u := by
  rw [waveletEnergy_def]; congr 1; ext g
  rw [covariantTransformRep_apply, covariantTransformRep_apply, waveletFiducialLeft_apply,
    waveletFiducial_apply, ← inner_conj_symm v₀ (ρ g⁻¹ u), RCLike.norm_conj]

private lemma waveletEnergy_inv_sqrt_smul [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (μ : MeasureTheory.Measure G) (ρ : Representation ℂ G V) (v₀ : V) {c : ℝ} (hc : 0 < c)
    (henergy : ∀ u : V, waveletEnergy μ ρ v₀ u = c * ‖u‖ ^ 2) (u : V) :
    waveletEnergy μ ρ (((Real.sqrt c)⁻¹ : ℝ) • v₀) u = 1 * ‖u‖ ^ 2 := by
  change waveletEnergy μ ρ ((((Real.sqrt c)⁻¹ : ℝ) : ℂ) • v₀) u = 1 * ‖u‖ ^ 2
  rw [waveletEnergy_smul_left, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg c)), inv_pow, Real.sq_sqrt hc.le,
    henergy u, inv_mul_cancel_left₀ hc.ne', one_mul]

/-- Exact Haar reconstruction formula: when `waveletEnergy μ ρ v₀ u = c * ‖u‖ ^ 2` for all `u : V`,
polarization yields `haarWeakInverseOp ... (haarAnalysisOp ... u) = (c : ℂ) • u`. -/
theorem haarWeakInverseOp_haarAnalysisOp_eq_smul [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] (μ : MeasureTheory.Measure G) (ρ : Representation ℂ G V) (v₀ : V)
    (C : ℝ) (hC : 0 ≤ C)
    (hmem : ∀ u : V,
      MeasureTheory.MemLp (covariantTransformRep ρ (waveletFiducialLeft v₀) u) 2 μ)
    (hbound : ∀ u : V,
      ∫ g : G, ‖covariantTransformRep ρ (waveletFiducialLeft v₀) u g‖ ^ 2 ∂μ ≤ C * ‖u‖ ^ 2)
    {c : ℝ} (henergy : ∀ u : V, waveletEnergy μ ρ v₀ u = c * ‖u‖ ^ 2) (u : V) :
    haarWeakInverseOp μ ρ v₀ C hC hmem hbound
        (haarAnalysisOp μ ρ v₀ C hC hmem hbound u) = (c : ℂ) • u :=
  adjoint_comp_eq_smul_of_norm_sq (haarAnalysisOp μ ρ v₀ C hC hmem hbound) (fun w ↦ by
    change ‖(hmem w).toLp _‖ ^ 2 = c * ‖w‖ ^ 2
    rw [memLp_two_toLp_norm_sq (hmem w), integral_norm_sq_waveletFiducialLeft_eq_waveletEnergy,
      henergy w]) u

/-- Normalized Haar identity reconstruction for the rescaled wavelet `((√c)⁻¹ : ℝ) • v₀`. -/
theorem haarWeakInverseOp_haarAnalysisOp_normalized [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] (μ : MeasureTheory.Measure G) (ρ : Representation ℂ G V) (v₀ : V)
    {c : ℝ} (hc : 0 < c) (henergy : ∀ u : V, waveletEnergy μ ρ v₀ u = c * ‖u‖ ^ 2)
    (C : ℝ) (hC : 0 ≤ C)
    (hmem : ∀ u : V, MeasureTheory.MemLp
      (covariantTransformRep ρ (waveletFiducialLeft (((Real.sqrt c)⁻¹ : ℝ) • v₀)) u) 2 μ)
    (hbound : ∀ u : V, ∫ g : G,
      ‖covariantTransformRep ρ (waveletFiducialLeft (((Real.sqrt c)⁻¹ : ℝ) • v₀)) u g‖ ^ 2 ∂μ ≤
        C * ‖u‖ ^ 2) (u : V) :
    haarWeakInverseOp μ ρ (((Real.sqrt c)⁻¹ : ℝ) • v₀) C hC hmem hbound
        (haarAnalysisOp μ ρ (((Real.sqrt c)⁻¹ : ℝ) • v₀) C hC hmem hbound u) = u := by
  simpa using haarWeakInverseOp_haarAnalysisOp_eq_smul μ ρ (((Real.sqrt c)⁻¹ : ℝ) • v₀)
    C hC hmem hbound (waveletEnergy_inv_sqrt_smul μ ρ v₀ hc henergy) u

/-- Closed-Graph analysis operator `V →L[ℂ] Lp ℂ 2 μ` requiring only `L²(G, μ)` membership. -/
noncomputable def haarAnalysisCLM [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (μ : MeasureTheory.Measure G) (ρ : Representation ℂ G V) (hρ : IsUnitaryRep ρ) (v₀ : V)
    (hmem : ∀ u : V,
      MeasureTheory.MemLp (covariantTransformRep ρ (waveletFiducialLeft v₀) u) 2 μ) :
    V →L[ℂ] MeasureTheory.Lp ℂ 2 μ :=
  lpAnalysisCLM μ (fun g ↦ waveletFiducialLeft (ρ g v₀)) fun u ↦ by
    have hfun : (fun g : G ↦ waveletFiducialLeft (ρ g v₀) u) =
        covariantTransformRep ρ (waveletFiducialLeft v₀) u :=
      funext fun g ↦ (covariantTransformRep_waveletFiducialLeft hρ v₀ u g).symm
    rw [hfun]; exact hmem u

/-- Closed-Graph weak inverse covariant transform `Lp ℂ 2 μ →L[ℂ] V` without bound callbacks. -/
noncomputable def haarWeakInverseCLM [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] (μ : MeasureTheory.Measure G) (ρ : Representation ℂ G V)
    (hρ : IsUnitaryRep ρ) (v₀ : V) (hmem : ∀ u : V,
      MeasureTheory.MemLp (covariantTransformRep ρ (waveletFiducialLeft v₀) u) 2 μ) :
    MeasureTheory.Lp ℂ 2 μ →L[ℂ] V := (haarAnalysisCLM μ ρ hρ v₀ hmem).adjoint

/-- Exact reconstruction formula for `haarWeakInverseCLM` without auxiliary bound callbacks. -/
theorem haarWeakInverseCLM_haarAnalysisCLM_eq_smul [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] (μ : MeasureTheory.Measure G) (ρ : Representation ℂ G V)
    (hρ : IsUnitaryRep ρ) (v₀ : V) (hmem : ∀ u : V,
      MeasureTheory.MemLp (covariantTransformRep ρ (waveletFiducialLeft v₀) u) 2 μ)
    {c : ℝ} (henergy : ∀ u : V, waveletEnergy μ ρ v₀ u = c * ‖u‖ ^ 2) (u : V) :
    haarWeakInverseCLM μ ρ hρ v₀ hmem (haarAnalysisCLM μ ρ hρ v₀ hmem u) = (c : ℂ) • u := by
  refine adjoint_comp_eq_smul_of_norm_sq (haarAnalysisCLM μ ρ hρ v₀ hmem) (fun w ↦ ?_) u
  rw [haarAnalysisCLM, lpAnalysisCLM_norm_sq, ← henergy w,
    ← integral_norm_sq_waveletFiducialLeft_eq_waveletEnergy]
  congr 1; ext g; rw [waveletFiducialLeft_apply, covariantTransformRep_waveletFiducialLeft hρ]

/-- Global identity reconstruction for an admissible mother wavelet of a topologically irreducible
unitary representation, requiring zero bound or tight-frame callbacks. -/
theorem haarWeakInverseCLM_of_irreducible [MeasurableMul G] [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] {μ : MeasureTheory.Measure G} [μ.IsMulLeftInvariant]
    {ρ : Representation ℂ G V} (hρ : IsUnitaryRep ρ) (hirr : IsTopologicallyIrreducibleRep ρ)
    {v₀ : V} (hadm : IsAdmissibleWavelet μ ρ v₀) (hadmAll : ∀ v : V,
      MeasureTheory.MemLp (covariantTransformRep ρ (waveletFiducial v₀) v) 2 μ) (u : V) :
    let c := admissibilityConstant μ ρ v₀
    let hmem := memLp_waveletFiducialLeft_smul (Real.sqrt c)⁻¹ hadmAll
    haarWeakInverseCLM μ ρ hρ (((Real.sqrt c)⁻¹ : ℝ) • v₀) hmem
      (haarAnalysisCLM μ ρ hρ (((Real.sqrt c)⁻¹ : ℝ) • v₀) hmem u) = u := by
  intro c hmem
  have hiso := (hadm.isometric_scaling_of_irreducible hρ hirr hadmAll).2.2
  exact (haarWeakInverseCLM_haarAnalysisCLM_eq_smul μ ρ hρ (((Real.sqrt c)⁻¹ : ℝ) • v₀)
    hmem (fun w ↦ by rw [hiso w, one_mul]) u).trans (by simp)

end Example29

/-! ### Quasi-Invariant Homogeneous Space Pairing and `S₃ ⧸ H` Witness -/

section Example30

/-- Left-regular translation on functions `(G ⧸ H) → U` over a homogeneous space `G ⧸ H`. -/
def homogLeftAction {G U : Type*} [Group G] {H : Subgroup G} (g : G) (f : (G ⧸ H) → U) :
    (G ⧸ H) → U := fun x ↦ f (g⁻¹ • x)

@[simp, grind =]
theorem homogLeftAction_apply {G U : Type*} [Group G] {H : Subgroup G} (g : G)
    (f : (G ⧸ H) → U) (x : G ⧸ H) : homogLeftAction g f x = f (g⁻¹ • x) := by rfl

/-- Quasi-invariant measure cocycle `w : G → (G ⧸ H) → ℝ`: `w g x > 0`, measurable, and
`ν.map (fun x ↦ g⁻¹ • x) = ν.withDensity (fun x ↦ ENNReal.ofReal (w g x))`. -/
def IsQuasiInvariantCocycle {G : Type*} [Group G] {H : Subgroup G}
    [MeasurableSpace (G ⧸ H)] (ν : MeasureTheory.Measure (G ⧸ H))
    (w : G → (G ⧸ H) → ℝ) : Prop :=
  (∀ g x, 0 < w g x) ∧
  (∀ g, Measurable (w g)) ∧
  ∀ g : G, MeasureTheory.Measure.map (fun x : G ⧸ H ↦ g⁻¹ • x) ν =
    ν.withDensity (fun x ↦ ENNReal.ofReal (w g x))

/-- Integrability transfer under a quasi-invariant cocycle. -/
theorem IsQuasiInvariantCocycle.integrable_inv_smul_iff {G E : Type*} [Group G] {H : Subgroup G}
    [MeasurableSpace (G ⧸ H)] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ν : MeasureTheory.Measure (G ⧸ H)} {w : G → (G ⧸ H) → ℝ}
    (hw : IsQuasiInvariantCocycle ν w) {g : G} (hg : Measurable (fun x : G ⧸ H ↦ g⁻¹ • x))
    {φ : (G ⧸ H) → E} (hφ : MeasureTheory.AEStronglyMeasurable φ (ν.map (fun x ↦ g⁻¹ • x))) :
    MeasureTheory.Integrable (fun x ↦ φ (g⁻¹ • x)) ν ↔
      MeasureTheory.Integrable (fun y ↦ w g y • φ y) ν := by
  have hwd : (fun y ↦ ENNReal.ofReal (w g y)) =
      fun y ↦ ((Real.toNNReal (w g y) : NNReal) : ENNReal) :=
    funext fun y ↦ ofReal_eq_coe_toNNReal (hw.1 g y).le
  change MeasureTheory.Integrable (φ ∘ fun x ↦ g⁻¹ • x) ν ↔ _
  rw [← MeasureTheory.integrable_map_measure hφ hg.aemeasurable, hw.2.2 g, hwd,
    MeasureTheory.integrable_withDensity_iff_integrable_smul (hw.2.1 g).real_toNNReal]
  refine MeasureTheory.integrable_congr (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only; rw [NNReal.smul_def, Real.coe_toNNReal _ (hw.1 g y).le]

/-- Change-of-variables Bochner integral formula for a quasi-invariant cocycle. -/
theorem IsQuasiInvariantCocycle.integral_inv_smul {G E : Type*} [Group G] {H : Subgroup G}
    [MeasurableSpace (G ⧸ H)] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ν : MeasureTheory.Measure (G ⧸ H)} {w : G → (G ⧸ H) → ℝ}
    (hw : IsQuasiInvariantCocycle ν w) {g : G}
    (hg : Measurable (fun x : G ⧸ H ↦ g⁻¹ • x)) (hg' : Measurable (fun x : G ⧸ H ↦ g • x))
    (φ : (G ⧸ H) → E) :
    ∫ x : G ⧸ H, φ (g⁻¹ • x) ∂ν = ∫ y : G ⧸ H, w g y • φ y ∂ν := by
  let he : (G ⧸ H) ≃ᵐ (G ⧸ H) :=
    ⟨⟨fun x ↦ g⁻¹ • x, fun x ↦ g • x, smul_inv_smul g, inv_smul_smul g⟩, hg, hg'⟩
  have hwd : (fun y ↦ ENNReal.ofReal (w g y)) =
      fun y ↦ ((Real.toNNReal (w g y) : NNReal) : ENNReal) :=
    funext fun y ↦ ofReal_eq_coe_toNNReal (hw.1 g y).le
  calc ∫ x : G ⧸ H, φ (g⁻¹ • x) ∂ν
      = ∫ y : G ⧸ H, φ y ∂(ν.map he) := (he.measurableEmbedding.integral_map φ).symm
    _ = ∫ y : G ⧸ H, φ y ∂(ν.withDensity
          (fun y ↦ ((Real.toNNReal (w g y) : NNReal) : ENNReal))) := by
        change ∫ y, φ y ∂(ν.map (fun x ↦ g⁻¹ • x)) = _; rw [hw.2.2 g, hwd]
    _ = ∫ y : G ⧸ H, (Real.toNNReal (w g y)) • φ y ∂ν :=
        integral_withDensity_eq_integral_smul (hw.2.1 g).real_toNNReal φ
    _ = ∫ y : G ⧸ H, w g y • φ y ∂ν :=
        MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by
          dsimp only; rw [NNReal.smul_def, Real.coe_toNNReal _ (hw.1 g y).le])

/-- Cocycle multiplicativity `w (g₁ * g₂) x = w g₂ x * w g₁ (g₂ • x)` `ν`-a.e. -/
theorem IsQuasiInvariantCocycle.mul_ae {G : Type*} [Group G] {H : Subgroup G}
    [MeasurableSpace (G ⧸ H)] {ν : MeasureTheory.Measure (G ⧸ H)} [MeasureTheory.SigmaFinite ν]
    {w : G → (G ⧸ H) → ℝ} (hw : IsQuasiInvariantCocycle ν w)
    (hsmul : ∀ g : G, Measurable (fun x : G ⧸ H ↦ g • x)) (g₁ g₂ : G) :
    (fun x : G ⧸ H ↦ w (g₁ * g₂) x) =ᵐ[ν] fun x ↦ w g₂ x * w g₁ (g₂ • x) := by
  have hm1 := (hw.2.1 (g₁ * g₂)).ennreal_ofReal
  have hm2 := ((hw.2.1 g₂).mul ((hw.2.1 g₁).comp (hsmul g₂))).ennreal_ofReal
  have hae : (fun x : G ⧸ H ↦ ENNReal.ofReal (w (g₁ * g₂) x)) =ᵐ[ν]
      fun x ↦ ENNReal.ofReal (w g₂ x * w g₁ (g₂ • x)) := by
    refine MeasureTheory.ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite hm1 hm2 fun s hs _ ↦ ?_
    have hcomp : (fun x : G ⧸ H ↦ (g₁ * g₂)⁻¹ • x) = (fun y ↦ g₂⁻¹ • y) ∘ (fun x ↦ g₁⁻¹ • x) := by
      ext x; simp [mul_inv_rev, mul_smul]
    have hmap : (ν.map (fun x : G ⧸ H ↦ (g₁ * g₂)⁻¹ • x)) s =
        ∫⁻ x : G ⧸ H, ENNReal.ofReal (w g₁ x) * s.indicator 1 (g₂⁻¹ • x) ∂ν := by
      rw [hcomp, ← MeasureTheory.Measure.map_map (hsmul g₂⁻¹) (hsmul g₁⁻¹), hw.2.2 g₁,
        MeasureTheory.Measure.map_apply (hsmul g₂⁻¹) hs,
        MeasureTheory.withDensity_apply _ (hs.preimage (hsmul g₂⁻¹)),
        ← MeasureTheory.lintegral_indicator (hs.preimage (hsmul g₂⁻¹))]
      congr 1; ext x; by_cases hx : g₂⁻¹ • x ∈ s <;> simp [hx]
    have hR1 : (∫⁻ x : G ⧸ H, ENNReal.ofReal (w g₁ x) * s.indicator 1 (g₂⁻¹ • x) ∂ν) =
        ∫⁻ x : G ⧸ H, s.indicator (fun z ↦ ENNReal.ofReal (w g₁ (g₂ • z))) (g₂⁻¹ • x) ∂ν := by
      congr 1; ext x; by_cases hx : g₂⁻¹ • x ∈ s <;> simp [hx, smul_inv_smul]
    have hm_ind : Measurable (s.indicator fun z : G ⧸ H ↦ ENNReal.ofReal (w g₁ (g₂ • z))) :=
      ((hw.2.1 g₁).comp (hsmul g₂)).ennreal_ofReal.indicator hs
    rw [← MeasureTheory.withDensity_apply _ hs, ← hw.2.2 (g₁ * g₂), hmap, hR1,
      ← MeasureTheory.lintegral_map hm_ind (hsmul g₂⁻¹), hw.2.2 g₂,
      MeasureTheory.lintegral_withDensity_eq_lintegral_mul _ (hw.2.1 g₂).ennreal_ofReal hm_ind,
      ← MeasureTheory.lintegral_indicator hs]
    congr 1; ext z; by_cases hz : z ∈ s <;> simp [hz, ENNReal.ofReal_mul (hw.1 g₂ z).le]
  filter_upwards [hae] with x hx
  have h1 := congrArg ENNReal.toReal hx
  rwa [ENNReal.toReal_ofReal (hw.1 _ x).le,
    ENNReal.toReal_ofReal (mul_pos (hw.1 g₂ x) (hw.1 g₁ (g₂ • x))).le] at h1

/-- Quasi-regular unitary action `(π(g) f)(x) = √(w g⁻¹ x) * f (g⁻¹ • x)` on `(G ⧸ H) → ℂ`. -/
noncomputable def quasiRegularAction {G : Type*} [Group G] {H : Subgroup G}
    (w : G → (G ⧸ H) → ℝ) (g : G) (f : (G ⧸ H) → ℂ) (x : G ⧸ H) : ℂ :=
  (Real.sqrt (w g⁻¹ x) : ℂ) * f (g⁻¹ • x)

theorem quasiRegularAction_preserves_pairing {G : Type*} [Group G] {H : Subgroup G}
    [MeasurableSpace (G ⧸ H)] {ν : MeasureTheory.Measure (G ⧸ H)}
    {w : G → (G ⧸ H) → ℝ} (hw : IsQuasiInvariantCocycle ν w)
    (hcoc : ∀ g x, w g x * w g⁻¹ (g • x) = 1)
    {g : G} (hg : Measurable (fun x : G ⧸ H ↦ g⁻¹ • x))
    (hg' : Measurable (fun x : G ⧸ H ↦ g • x)) (f₁ f₂ : (G ⧸ H) → ℂ) :
    (∫ x : G ⧸ H, quasiRegularAction w g f₁ x * star (quasiRegularAction w g f₂ x) ∂ν) =
      ∫ x : G ⧸ H, f₁ x * star (f₂ x) ∂ν := by
  let ψ : (G ⧸ H) → ℂ := fun y ↦ (w g⁻¹ (g • y) : ℂ) * (f₁ y * star (f₂ y))
  have heq : (fun x : G ⧸ H ↦ quasiRegularAction w g f₁ x * star (quasiRegularAction w g f₂ x)) =
      fun x ↦ ψ (g⁻¹ • x) := by
    ext x
    simp only [ψ, quasiRegularAction, star_mul', RCLike.star_def, Complex.conj_ofReal,
      smul_inv_smul]
    calc (Real.sqrt (w g⁻¹ x) : ℂ) * f₁ (g⁻¹ • x) *
          ((Real.sqrt (w g⁻¹ x) : ℂ) * starRingEnd ℂ (f₂ (g⁻¹ • x)))
        = ((Real.sqrt (w g⁻¹ x) * Real.sqrt (w g⁻¹ x) : ℝ) : ℂ) *
            (f₁ (g⁻¹ • x) * starRingEnd ℂ (f₂ (g⁻¹ • x))) := by push_cast; ring
      _ = (w g⁻¹ x : ℂ) * (f₁ (g⁻¹ • x) * starRingEnd ℂ (f₂ (g⁻¹ • x))) := by
          rw [Real.mul_self_sqrt (hw.1 g⁻¹ x).le]
  rw [heq, hw.integral_inv_smul hg hg' ψ]; congr 1; ext y
  have h1 : (w g y : ℂ) * (w g⁻¹ (g • y) : ℂ) = 1 := by exact_mod_cast hcoc g y
  change (w g y : ℝ) • ψ y = f₁ y * star (f₂ y)
  simp only [ψ, Complex.real_smul]; rw [← mul_assoc, h1, one_mul]

/-- Weighted homogeneous-space pairing `∫ x, f₁ x * star (f₂ x) * (m x : ℂ) ∂ν`. -/
noncomputable def homogWeightedPairing {G : Type*} [Group G] {H : Subgroup G}
    [MeasurableSpace (G ⧸ H)] (ν : MeasureTheory.Measure (G ⧸ H)) (m : (G ⧸ H) → ℝ)
    (f₁ f₂ : (G ⧸ H) → ℂ) : ℂ :=
  ∫ x : G ⧸ H, f₁ x * star (f₂ x) * (m x : ℂ) ∂ν

/-- Under the invariant-density relation `w g y * m (g • y) = m y`, `homogWeightedPairing ν m` is
left-invariant under the unweighted action `homogLeftAction`. -/
theorem homogWeightedPairing_invariant {G : Type*} [Group G] {H : Subgroup G}
    [MeasurableSpace (G ⧸ H)] {ν : MeasureTheory.Measure (G ⧸ H)}
    {w : G → (G ⧸ H) → ℝ} (hw : IsQuasiInvariantCocycle ν w) {m : (G ⧸ H) → ℝ}
    (hm : ∀ g y, w g y * m (g • y) = m y)
    {g : G} (hg : Measurable (fun x : G ⧸ H ↦ g⁻¹ • x))
    (hg' : Measurable (fun x : G ⧸ H ↦ g • x)) (f₁ f₂ : (G ⧸ H) → ℂ) :
    homogWeightedPairing ν m (homogLeftAction g f₁) (homogLeftAction g f₂) =
      homogWeightedPairing ν m f₁ f₂ := by
  let ψ : (G ⧸ H) → ℂ := fun y ↦ f₁ y * star (f₂ y) * (m (g • y) : ℂ)
  have heq : (fun x : G ⧸ H ↦
      homogLeftAction g f₁ x * star (homogLeftAction g f₂ x) * (m x : ℂ)) =
      fun x ↦ ψ (g⁻¹ • x) := by ext x; simp [ψ, smul_inv_smul]
  rw [homogWeightedPairing, heq, hw.integral_inv_smul hg hg' ψ, homogWeightedPairing]
  congr 1; ext y
  have hmy : (w g y : ℂ) * (m (g • y) : ℂ) = (m y : ℂ) := by exact_mod_cast hm g y
  change (w g y : ℝ) • ψ y = f₁ y * star (f₂ y) * (m y : ℂ)
  simp only [ψ, Complex.real_smul]; linear_combination f₁ y * star (f₂ y) * hmy

/-- Position `σ 0 ∈ Fin 3` of a coset in `Equiv.Perm (Fin 3) ⧸ s3StabilizerZero`. -/
def s3OrbitPos (q : Equiv.Perm (Fin 3) ⧸ s3StabilizerZero) : Fin 3 :=
  Quotient.liftOn q (fun σ : Equiv.Perm (Fin 3) ↦ σ 0) fun σ₁ σ₂ hrel ↦ by
    have hmem : σ₁⁻¹ * σ₂ ∈ s3StabilizerZero := QuotientGroup.leftRel_apply.mp hrel
    change (σ₁⁻¹ * σ₂) 0 = 0 at hmem
    simpa [Equiv.Perm.mul_apply] using (congrArg σ₁ hmem).symm

@[simp]
theorem s3OrbitPos_mk (σ : Equiv.Perm (Fin 3)) :
    s3OrbitPos (σ : Equiv.Perm (Fin 3) ⧸ s3StabilizerZero) = σ 0 := by rfl

/-- Non-constant positive weight `q ↦ (s3OrbitPos q : ℕ) + 1` on `S₃ ⧸ s3StabilizerZero`. -/
def s3HomogDensity (q : Equiv.Perm (Fin 3) ⧸ s3StabilizerZero) : ℝ := (s3OrbitPos q : ℕ) + 1

/-- Quasi-invariant cocycle `w g q = s3HomogDensity q / s3HomogDensity (g • q)` on `S₃ ⧸ H`. -/
noncomputable def s3HomogCocycle (g : Equiv.Perm (Fin 3))
    (q : Equiv.Perm (Fin 3) ⧸ s3StabilizerZero) : ℝ := s3HomogDensity q / s3HomogDensity (g • q)

/-- Concrete non-trivial quasi-invariant cocycle witness on `S₃ ⧸ s3StabilizerZero`. -/
theorem s3Homog_quasiInvariant_witness :
    let _ : MeasurableSpace (Equiv.Perm (Fin 3) ⧸ s3StabilizerZero) := ⊤
    let ν := MeasureTheory.Measure.count.withDensity
      (fun q ↦ ENNReal.ofReal (s3HomogDensity q)⁻¹)
    s3HomogCocycle (Equiv.swap 0 1)
        ((1 : Equiv.Perm (Fin 3)) : Equiv.Perm (Fin 3) ⧸ s3StabilizerZero) ≠ 1 ∧
    IsQuasiInvariantCocycle ν s3HomogCocycle ∧
    (∀ g f₁ f₂, (∫ x, quasiRegularAction s3HomogCocycle g f₁ x *
        star (quasiRegularAction s3HomogCocycle g f₂ x) ∂ν) = ∫ x, f₁ x * star (f₂ x) ∂ν) ∧
    (∀ g f₁ f₂, homogWeightedPairing ν s3HomogDensity (homogLeftAction g f₁)
        (homogLeftAction g f₂) = homogWeightedPairing ν s3HomogDensity f₁ f₂) := by
  intro _ ν
  have hpos : ∀ q, 0 < s3HomogDensity q := fun q ↦ by dsimp [s3HomogDensity]; positivity
  have hne : s3HomogCocycle (Equiv.swap 0 1)
      ((1 : Equiv.Perm (Fin 3)) : Equiv.Perm (Fin 3) ⧸ s3StabilizerZero) ≠ 1 := by
    have h2 : Equiv.swap (0 : Fin 3) 1 •
        ((1 : Equiv.Perm (Fin 3)) : Equiv.Perm (Fin 3) ⧸ s3StabilizerZero) =
        ((Equiv.swap (0 : Fin 3) 1 : Equiv.Perm (Fin 3)) :
          Equiv.Perm (Fin 3) ⧸ s3StabilizerZero) := by rfl
    rw [s3HomogCocycle, h2, s3HomogDensity, s3HomogDensity, s3OrbitPos_mk, s3OrbitPos_mk]; norm_num
  have hqi : IsQuasiInvariantCocycle ν s3HomogCocycle := by
    refine ⟨fun g x ↦ div_pos (hpos x) (hpos _), fun _ ↦ Measurable.of_discrete, fun g ↦ ?_⟩
    refine MeasureTheory.Measure.ext fun s hs ↦ ?_
    rw [MeasureTheory.Measure.map_apply Measurable.of_discrete hs,
      MeasureTheory.withDensity_apply _ (hs.preimage Measurable.of_discrete),
      MeasureTheory.withDensity_apply _ hs,
      MeasureTheory.setLIntegral_withDensity_eq_setLIntegral_mul _
        Measurable.of_discrete.ennreal_ofReal Measurable.of_discrete.ennreal_ofReal hs,
      ← MeasureTheory.lintegral_indicator (hs.preimage Measurable.of_discrete),
      ← MeasureTheory.lintegral_indicator hs,
      MeasureTheory.lintegral_count, MeasureTheory.lintegral_count, ← (MulAction.toPerm g).tsum_eq]
    congr 1; ext y; by_cases hy : y ∈ s
    · have hy' : g • y ∈ (fun x ↦ g⁻¹ • x) ⁻¹' s := by simpa [inv_smul_smul] using hy
      simp only [MulAction.toPerm_apply, Set.indicator_of_mem hy', Set.indicator_of_mem hy,
        Pi.mul_apply, s3HomogCocycle, ← ENNReal.ofReal_mul (inv_nonneg.mpr (hpos y).le)]
      congr 1; field_simp [(hpos y).ne']
    · have hy' : g • y ∉ (fun x ↦ g⁻¹ • x) ⁻¹' s := by simpa [inv_smul_smul] using hy
      simp only [MulAction.toPerm_apply, Set.indicator_of_notMem hy', Set.indicator_of_notMem hy]
  refine ⟨hne, hqi, fun g f₁ f₂ ↦ ?_, fun g f₁ f₂ ↦ ?_⟩
  · exact quasiRegularAction_preserves_pairing hqi (fun g x ↦ by
      simp [s3HomogCocycle, inv_smul_smul]; field_simp [(hpos _).ne', (hpos _).ne'])
      Measurable.of_discrete Measurable.of_discrete f₁ f₂
  · exact homogWeightedPairing_invariant hqi (fun g y ↦ by
      simp [s3HomogCocycle]; field_simp [(hpos _).ne']) Measurable.of_discrete
      Measurable.of_discrete f₁ f₂

/-- Subgroup cocycle `(s x)⁻¹ * (g * s (g⁻¹ • x)) ∈ H` associated to a coset section `s`. -/
def cosetActionCocycle {G : Type*} [Group G] {H : Subgroup G} {s : (G ⧸ H) → G}
    (hs : ∀ q : G ⧸ H, QuotientGroup.mk (s q) = q) (g : G) (x : G ⧸ H) : H :=
  ⟨(s x)⁻¹ * (g * s (g⁻¹ • x)), QuotientGroup.eq.mp <| by
    change (s x : G ⧸ H) = g • (s (g⁻¹ • x) : G ⧸ H); rw [hs x, hs (g⁻¹ • x), smul_inv_smul]⟩

/-- Induced quasi-regular action `χ(β(g, x)) * √(w g⁻¹ x) * f (g⁻¹ • x)` on `(G ⧸ H) → ℂ`. -/
noncomputable def inducedQuasiRegularAction {G : Type*} [Group G] {H : Subgroup G}
    {s : (G ⧸ H) → G} (hs : ∀ q : G ⧸ H, QuotientGroup.mk (s q) = q) (χ : H → ℂ)
    (w : G → (G ⧸ H) → ℝ) (g : G) (f : (G ⧸ H) → ℂ) (x : G ⧸ H) : ℂ :=
  χ (cosetActionCocycle hs g x) * quasiRegularAction w g f x

theorem inducedQuasiRegularAction_one {G : Type*} [Group G] {H : Subgroup G} {s : (G ⧸ H) → G}
    (hs : ∀ q : G ⧸ H, QuotientGroup.mk (s q) = q) (w : G → (G ⧸ H) → ℝ) (g : G)
    (f : (G ⧸ H) → ℂ) :
    inducedQuasiRegularAction hs (fun _ ↦ 1) w g f = quasiRegularAction w g f := by
  ext x; simp [inducedQuasiRegularAction]

/-- Weighted section-based analysis operator `u ↦ (x ↦ √(m x) * ⟪ρ (s x) v₀, u⟫_ℂ)`. -/
noncomputable def homogAnalysisOp {G V : Type*} [Group G] {H : Subgroup G}
    [MeasurableSpace (G ⧸ H)] [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (ν : MeasureTheory.Measure (G ⧸ H)) (m : (G ⧸ H) → ℝ) (ρ : Representation ℂ G V) (v₀ : V)
    (s : (G ⧸ H) → G)
    (hmem : ∀ u : V,
      MeasureTheory.MemLp (fun x ↦ (Real.sqrt (m x) : ℂ) * ⟪ρ (s x) v₀, u⟫_ℂ) 2 ν) :
    V →L[ℂ] MeasureTheory.Lp ℂ 2 ν :=
  lpAnalysisCLM ν (fun x ↦ (Real.sqrt (m x) : ℂ) • waveletFiducialLeft (ρ (s x) v₀)) hmem

/-- Homogeneous-space weak inverse covariant transform `Lp ℂ 2 ν →L[ℂ] V` via Hilbert adjoint. -/
noncomputable def homogWeakInverseOp {G V : Type*} [Group G] {H : Subgroup G}
    [MeasurableSpace (G ⧸ H)] [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (ν : MeasureTheory.Measure (G ⧸ H)) (m : (G ⧸ H) → ℝ) (ρ : Representation ℂ G V) (v₀ : V)
    (s : (G ⧸ H) → G)
    (hmem : ∀ u : V,
      MeasureTheory.MemLp (fun x ↦ (Real.sqrt (m x) : ℂ) * ⟪ρ (s x) v₀, u⟫_ℂ) 2 ν) :
    MeasureTheory.Lp ℂ 2 ν →L[ℂ] V :=
  (homogAnalysisOp ν m ρ v₀ s hmem).adjoint

/-- Weak inner-product characterization of `homogWeakInverseOp`. -/
theorem homogWeakInverseOp_inner {G V : Type*} [Group G] {H : Subgroup G}
    [MeasurableSpace (G ⧸ H)] [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (ν : MeasureTheory.Measure (G ⧸ H)) (m : (G ⧸ H) → ℝ) (ρ : Representation ℂ G V) (v₀ : V)
    (s : (G ⧸ H) → G)
    (hmem : ∀ u : V,
      MeasureTheory.MemLp (fun x ↦ (Real.sqrt (m x) : ℂ) * ⟪ρ (s x) v₀, u⟫_ℂ) 2 ν)
    (u : V) (F : MeasureTheory.Lp ℂ 2 ν) :
    ⟪u, homogWeakInverseOp ν m ρ v₀ s hmem F⟫_ℂ =
      ∫ x : G ⧸ H, star ⟪ρ (s x) v₀, u⟫_ℂ * (Real.sqrt (m x) : ℂ) * F x ∂ν := by
  rw [homogWeakInverseOp, ContinuousLinearMap.adjoint_inner_right, MeasureTheory.L2.inner_def]
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [lpAnalysisCLM_coeFn ν
    (fun x ↦ (Real.sqrt (m x) : ℂ) • waveletFiducialLeft (ρ (s x) v₀)) hmem u] with x hx
  have ha : (homogAnalysisOp ν m ρ v₀ s hmem u : (G ⧸ H) → ℂ) x =
      (lpAnalysisCLM ν (fun x ↦ (Real.sqrt (m x) : ℂ) • waveletFiducialLeft (ρ (s x) v₀)) hmem u :
        (G ⧸ H) → ℂ) x := by rfl
  rw [RCLike.inner_apply, ha, hx]
  simp only [smul_apply, waveletFiducialLeft_apply, smul_eq_mul, map_mul, Complex.conj_ofReal,
    RCLike.star_def]
  ring

/-- `G`-intertwining law for `homogWeakInverseOp` under `IsQuasiInvariantCocycle ν w` and
invariant weight `w g y * m (g • y) = m y`. -/
theorem homogWeakInverseOp_intertwines {G V : Type*} [Group G] {H : Subgroup G}
    [MeasurableSpace (G ⧸ H)] [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    {ν : MeasureTheory.Measure (G ⧸ H)} {w : G → (G ⧸ H) → ℝ} (hw : IsQuasiInvariantCocycle ν w)
    (hcoc : ∀ g x, w g x * w g⁻¹ (g • x) = 1) {m : (G ⧸ H) → ℝ}
    (hm : ∀ g y, w g y * m (g • y) = m y) {ρ : Representation ℂ G V} (hρ : IsUnitaryRep ρ)
    {χ : H → ℂ} {v₀ : V} (hv₀ : ∀ h : H, ρ h v₀ = χ h • v₀) {s : (G ⧸ H) → G}
    (hs : ∀ q : G ⧸ H, QuotientGroup.mk (s q) = q)
    (hmem : ∀ u : V,
      MeasureTheory.MemLp (fun x ↦ (Real.sqrt (m x) : ℂ) * ⟪ρ (s x) v₀, u⟫_ℂ) 2 ν)
    {g : G} (hg : Measurable (fun x : G ⧸ H ↦ g⁻¹ • x)) (hg' : Measurable (fun x : G ⧸ H ↦ g • x))
    (F : MeasureTheory.Lp ℂ 2 ν)
    (hF : MeasureTheory.MemLp (inducedQuasiRegularAction hs χ w g F) 2 ν) :
    homogWeakInverseOp ν m ρ v₀ s hmem (hF.toLp _) =
      ρ g (homogWeakInverseOp ν m ρ v₀ s hmem F) := by
  refine ext_inner_left ℂ fun u ↦ ?_
  rw [homogWeakInverseOp_inner, ← hρ.inner_inv_left g u, homogWeakInverseOp_inner]
  let ψ : (G ⧸ H) → ℂ := fun y ↦
    (Real.sqrt (m (g • y)) : ℂ) * star ⟪ρ (s (g • y)) v₀, u⟫_ℂ *
      (χ (cosetActionCocycle hs g (g • y)) * ((Real.sqrt (w g⁻¹ (g • y)) : ℂ) * F y))
  have hLHS : (∫ x : G ⧸ H, star ⟪ρ (s x) v₀, u⟫_ℂ * (Real.sqrt (m x) : ℂ) * (hF.toLp _) x ∂ν) =
      ∫ x : G ⧸ H, ψ (g⁻¹ • x) ∂ν := by
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [hF.coeFn_toLp] with x hx
    simp only [hx, inducedQuasiRegularAction, quasiRegularAction, ψ, smul_inv_smul]; ring
  rw [hLHS, hw.integral_inv_smul hg hg' ψ]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  have hgs : g * s y = s (g • y) * (cosetActionCocycle hs g (g • y) : G) := by
    have hmul := mul_inv_cancel_left (s (g • y)) (g * s (g⁻¹ • (g • y)))
    simpa only [cosetActionCocycle, inv_smul_smul] using hmul.symm
  have hsc : w g y * (Real.sqrt (m (g • y)) * Real.sqrt (w g⁻¹ (g • y))) = Real.sqrt (m y) := by
    have hw0 : (0 : ℝ) ≤ w g y := (hw.1 g y).le
    calc w g y * (Real.sqrt (m (g • y)) * Real.sqrt (w g⁻¹ (g • y)))
        = (Real.sqrt (w g y) * Real.sqrt (m (g • y))) *
            (Real.sqrt (w g y) * Real.sqrt (w g⁻¹ (g • y))) := by
            conv_lhs => rw [← Real.mul_self_sqrt hw0]
            ring
      _ = Real.sqrt (w g y * m (g • y)) * Real.sqrt (w g y * w g⁻¹ (g • y)) := by
            rw [← Real.sqrt_mul hw0, ← Real.sqrt_mul hw0]
      _ = Real.sqrt (m y) := by rw [hm g y, hcoc g y, Real.sqrt_one, mul_one]
  have hscC : (w g y : ℂ) * (Real.sqrt (m (g • y)) : ℂ) * (Real.sqrt (w g⁻¹ (g • y)) : ℂ) =
      (Real.sqrt (m y) : ℂ) := by
    exact_mod_cast (by linarith [hsc] :
      w g y * Real.sqrt (m (g • y)) * Real.sqrt (w g⁻¹ (g • y)) = Real.sqrt (m y))
  change (w g y : ℝ) • ψ y = star ⟪ρ (s y) v₀, ρ g⁻¹ u⟫_ℂ * (Real.sqrt (m y) : ℂ) * F y
  rw [hρ.inner_inv_right g (ρ (s y) v₀) u, ← mul_apply_eq_comp, ← map_mul, hgs, map_mul,
    mul_apply_eq_comp, hv₀, map_smul, inner_smul_left]
  simp only [ψ, Complex.real_smul, star_mul', starRingEnd_apply, star_star]
  linear_combination (star ⟪ρ (s (g • y)) v₀, u⟫_ℂ *
    χ (cosetActionCocycle hs g (g • y)) * F y) * hscC

/-- Exact homogeneous-space reconstruction formula: when the weighted reduced-modulus energy equals
`c * ‖u‖ ^ 2`, `homogWeakInverseOp` reconstructs every `u : V` up to `(c : ℂ)`. -/
theorem homogWeakInverseOp_analysis_eq_smul {G V : Type*} [Group G] {H : Subgroup G}
    [MeasurableSpace (G ⧸ H)] [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (ν : MeasureTheory.Measure (G ⧸ H)) {m : (G ⧸ H) → ℝ} (hm_nn : ∀ x, 0 ≤ m x)
    {ρ : Representation ℂ G V} (hρ : IsUnitaryRep ρ) {χ : H → ℂ} {v₀ : V}
    (hv₀ : ∀ h : H, ρ h v₀ = χ h • v₀) {s : (G ⧸ H) → G}
    (hs : ∀ q : G ⧸ H, QuotientGroup.mk (s q) = q)
    (hmem : ∀ u : V,
      MeasureTheory.MemLp (fun x ↦ (Real.sqrt (m x) : ℂ) * ⟪ρ (s x) v₀, u⟫_ℂ) 2 ν)
    {c : ℝ}
    (henergy : ∀ u : V,
      (∫ x : G ⧸ H, reducedWaveletModulus ρ hρ hv₀ u x ^ 2 * m x ∂ν) = c * ‖u‖ ^ 2) (u : V) :
    homogWeakInverseOp ν m ρ v₀ s hmem (homogAnalysisOp ν m ρ v₀ s hmem u) = (c : ℂ) • u := by
  refine adjoint_comp_eq_smul_of_norm_sq (homogAnalysisOp ν m ρ v₀ s hmem) (fun w ↦ ?_) u
  have hm := lpAnalysisCLM_norm_sq ν
    (fun x ↦ (Real.sqrt (m x) : ℂ) • waveletFiducialLeft (ρ (s x) v₀)) hmem w
  rw [homogAnalysisOp, hm, ← henergy w]; congr 1; ext x
  have hmod := norm_reducedWaveletTransform ρ hρ hv₀ hs w x
  rw [reducedWaveletTransform_apply, covariantTransformRep_waveletFiducial hρ,
    ← inner_conj_symm w (ρ (s x) v₀), RCLike.norm_conj] at hmod
  simp only [smul_apply, waveletFiducialLeft_apply, smul_eq_mul]
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt (hm_nn x), hmod, mul_comm]

private def s3OrbitEquiv : (Equiv.Perm (Fin 3) ⧸ s3StabilizerZero) ≃ Fin 3 where
  toFun := s3OrbitPos
  invFun i := ((Equiv.swap 0 i : Equiv.Perm (Fin 3)) : Equiv.Perm (Fin 3) ⧸ s3StabilizerZero)
  left_inv q := by
    induction q using QuotientGroup.induction_on with
    | H σ => exact QuotientGroup.eq.mpr (show ((Equiv.swap (0 : Fin 3) (σ 0))⁻¹ * σ) 0 = 0 by simp)
  right_inv i := by simp [s3OrbitPos_mk]

/-- Concrete non-trivial homogeneous-space reconstruction witness on `S₃ ⧸ s3StabilizerZero` with
non-constant cocycle `s3HomogCocycle`. -/
theorem s3Homog_reconstruction_witness :
    let _ : MeasurableSpace (Equiv.Perm (Fin 3) ⧸ s3StabilizerZero) := ⊤
    let ν := MeasureTheory.Measure.count.withDensity
      (fun q ↦ ENNReal.ofReal (s3HomogDensity q)⁻¹)
    let s : (Equiv.Perm (Fin 3) ⧸ s3StabilizerZero) → Equiv.Perm (Fin 3) :=
      fun q ↦ Equiv.swap 0 (s3OrbitPos q)
    ∃ hmem : ∀ u : EuclideanSpace ℂ (Fin 3), MeasureTheory.MemLp
        (fun x ↦ (Real.sqrt (s3HomogDensity x) : ℂ) * ⟪s3UnitaryRep (s x) s3Vacuum, u⟫_ℂ) 2 ν,
      s3HomogCocycle (Equiv.swap 0 1)
          ((1 : Equiv.Perm (Fin 3)) : Equiv.Perm (Fin 3) ⧸ s3StabilizerZero) ≠ 1 ∧
      (∀ (g : Equiv.Perm (Fin 3)) (F : MeasureTheory.Lp ℂ 2 ν)
          (hF : MeasureTheory.MemLp (quasiRegularAction s3HomogCocycle g F) 2 ν),
        homogWeakInverseOp ν s3HomogDensity s3UnitaryRep s3Vacuum s hmem (hF.toLp _) =
          s3UnitaryRep g (homogWeakInverseOp ν s3HomogDensity s3UnitaryRep s3Vacuum s hmem F)) ∧
      ∀ u : EuclideanSpace ℂ (Fin 3),
        homogWeakInverseOp ν s3HomogDensity s3UnitaryRep s3Vacuum s hmem
          (homogAnalysisOp ν s3HomogDensity s3UnitaryRep s3Vacuum s hmem u) = u := by
  intro _ ν s
  let _ : Fintype (Equiv.Perm (Fin 3) ⧸ s3StabilizerZero) :=
    Fintype.ofEquiv (Fin 3) s3OrbitEquiv.symm
  have hpos : ∀ q, 0 < s3HomogDensity q := fun q ↦ by dsimp [s3HomogDensity]; positivity
  have hfin : MeasureTheory.IsFiniteMeasure ν := ⟨by
    rw [MeasureTheory.withDensity_apply _ MeasurableSet.univ, MeasureTheory.Measure.restrict_univ,
      MeasureTheory.lintegral_count, tsum_fintype]
    exact ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.ofReal_lt_top⟩
  have hmem : ∀ u : EuclideanSpace ℂ (Fin 3), MeasureTheory.MemLp
      (fun x ↦ (Real.sqrt (s3HomogDensity x) : ℂ) * ⟪s3UnitaryRep (s x) s3Vacuum, u⟫_ℂ) 2 ν :=
    fun _ ↦ MeasureTheory.MemLp.of_discrete
  have hs : ∀ q, QuotientGroup.mk (s q) = q := s3OrbitEquiv.left_inv
  have hu : IsUnitaryRep s3UnitaryRep := s3UnitaryRep_inner
  have hsingle : ∀ σ : Equiv.Perm (Fin 3),
      s3UnitaryRep σ s3Vacuum = EuclideanSpace.single (σ 0) (1 : ℂ) :=
    fun σ ↦ EuclideanSpace.piLpCongrLeft_single σ 0 (1 : ℂ)
  have hv₀ : ∀ h : s3StabilizerZero, s3UnitaryRep h s3Vacuum = (1 : ℂ) • s3Vacuum := by
    rintro ⟨σ, hσ⟩; rw [one_smul, hsingle σ, show σ 0 = 0 from hσ]; rfl
  obtain ⟨hne, hqi, _, _⟩ := s3Homog_quasiInvariant_witness
  refine ⟨hmem, hne, fun g F hF ↦ ?_, fun u ↦ ?_⟩
  · have hF' : MeasureTheory.MemLp
        (inducedQuasiRegularAction hs (fun _ ↦ 1) s3HomogCocycle g F) 2 ν := by
      rwa [inducedQuasiRegularAction_one]
    simpa [inducedQuasiRegularAction_one] using homogWeakInverseOp_intertwines hqi
      (fun g x ↦ by simp [s3HomogCocycle, inv_smul_smul]; field_simp [(hpos _).ne', (hpos _).ne'])
      (fun g y ↦ by simp [s3HomogCocycle]; field_simp [(hpos _).ne']) hu hv₀ hs hmem
      Measurable.of_discrete Measurable.of_discrete F hF'
  · have henergy : ∀ w : EuclideanSpace ℂ (Fin 3),
        (∫ x, reducedWaveletModulus s3UnitaryRep hu hv₀ w x ^ 2 * s3HomogDensity x ∂ν) =
          1 * ‖w‖ ^ 2 := fun w ↦ by
      have hwd : ν = MeasureTheory.Measure.count.withDensity
          (fun x ↦ ((Real.toNNReal (s3HomogDensity x)⁻¹ : NNReal) : ENNReal)) :=
        congrArg MeasureTheory.Measure.count.withDensity
          (funext fun x ↦ ofReal_eq_coe_toNNReal (inv_nonneg.mpr (hpos x).le))
      rw [hwd, integral_withDensity_eq_integral_smul Measurable.of_discrete,
        MeasureTheory.integral_count]
      have hterm : ∀ x : Equiv.Perm (Fin 3) ⧸ s3StabilizerZero,
          Real.toNNReal (s3HomogDensity x)⁻¹ •
            (reducedWaveletModulus s3UnitaryRep hu hv₀ w x ^ 2 * s3HomogDensity x) =
            ‖w.ofLp (s3OrbitEquiv x)‖ ^ 2 := fun x ↦ by
        have hmod := (norm_reducedWaveletTransform s3UnitaryRep hu hv₀ hs w x).symm
        have hs0 : (s x) 0 = s3OrbitEquiv x := by simp [s, s3OrbitEquiv]
        rw [reducedWaveletTransform_apply, covariantTransformRep_waveletFiducial hu, hsingle (s x),
          EuclideanSpace.inner_single_right, hs0, one_mul] at hmod
        rw [NNReal.smul_def, Real.coe_toNNReal _ (inv_nonneg.mpr (hpos x).le), smul_eq_mul, hmod]
        field_simp [(hpos x).ne']; rw [RCLike.norm_conj]
      simp_rw [hterm]
      rw [s3OrbitEquiv.sum_comp (fun i : Fin 3 ↦ ‖w.ofLp i‖ ^ 2), one_mul,
        EuclideanSpace.norm_sq_eq]
    simpa using homogWeakInverseOp_analysis_eq_smul ν (fun q ↦ (hpos q).le) hu hv₀ hs hmem
      henergy u

end Example30

/-! ### Semidirect-Product and Subgroup-Extended Pairings -/

section SemidirectAndSubgroupPairings

/-- A pairing `P` on `N ⋊[φ] H` is induced by `N`-slice pairings `P_N h` and a left-invariant
functional `l_H` on `H` if `P_N h` is `N`-translation invariant and `φ`-covariant and
`P f f' = l_H (h ↦ P_N h (f ⟨·, h⟩) (f' ⟨·, h⟩))`. -/
def IsSemiDirectInducedPairing {N H U₁ U₂ W Z : Type*} [Group N] [Group H]
    {φ : H →* MulAut N} (L : Set (N ⋊[φ] H → U₁)) (L' : Set (N ⋊[φ] H → U₂))
    (P_N : H → (N → U₁) → (N → U₂) → W) (A_H : Set (H → W)) (l_H : (H → W) → Z)
    (P : (N ⋊[φ] H → U₁) → (N ⋊[φ] H → U₂) → Z) : Prop :=
  IsLeftInvariantSubset L ∧ IsLeftInvariantSubset L' ∧ IsLeftInvariantFunctional A_H l_H ∧
  (∀ (h : H) (n₀ : N) (ψ₁ : N → U₁) (ψ₂ : N → U₂),
    P_N h (leftRegularAction n₀ ψ₁) (leftRegularAction n₀ ψ₂) = P_N h ψ₁ ψ₂) ∧
  (∀ (h h₀ : H) (ψ₁ : N → U₁) (ψ₂ : N → U₂),
    P_N h (fun n ↦ ψ₁ (φ h₀⁻¹ n)) (fun n ↦ ψ₂ (φ h₀⁻¹ n)) = P_N (h₀⁻¹ * h) ψ₁ ψ₂) ∧
  (∀ f ∈ L, ∀ f' ∈ L', (fun h ↦ P_N h (fun n ↦ f ⟨n, h⟩) (fun n ↦ f' ⟨n, h⟩)) ∈ A_H) ∧
  ∀ f ∈ L, ∀ f' ∈ L', P f f' = l_H (fun h ↦ P_N h (fun n ↦ f ⟨n, h⟩) (fun n ↦ f' ⟨n, h⟩))

/-- Every `IsSemiDirectInducedPairing` on `N ⋊[φ] H` is a left-invariant pairing. -/
theorem IsSemiDirectInducedPairing.isLeftInvariantPairing {N H U₁ U₂ W Z : Type*}
    [Group N] [Group H] {φ : H →* MulAut N} {L : Set (N ⋊[φ] H → U₁)}
    {L' : Set (N ⋊[φ] H → U₂)} {P_N : H → (N → U₁) → (N → U₂) → W}
    {A_H : Set (H → W)} {l_H : (H → W) → Z}
    {P : (N ⋊[φ] H → U₁) → (N ⋊[φ] H → U₂) → Z}
    (hP : IsSemiDirectInducedPairing L L' P_N A_H l_H P) :
    IsLeftInvariantPairing L L' P := by
  rcases hP with ⟨hL, hL', hl_H, htrans, haut, hmem, heq⟩
  refine ⟨hL, hL', fun g f hf f' hf' ↦ ?_⟩
  rw [heq _ (hL g f hf) _ (hL' g f' hf'), heq f hf f' hf']
  have hslice : (fun h : H ↦ P_N h (fun n ↦ leftRegularAction g f ⟨n, h⟩)
      (fun n ↦ leftRegularAction g f' ⟨n, h⟩)) =
      leftRegularAction g.right (fun h ↦ P_N h (fun n ↦ f ⟨n, h⟩) (fun n ↦ f' ⟨n, h⟩)) := by
    ext h
    have hmul : ∀ n : N, g⁻¹ * (⟨n, h⟩ : N ⋊[φ] H) =
        ⟨φ g.right⁻¹ (g.left⁻¹ * n), g.right⁻¹ * h⟩ := fun n ↦ by ext <;> simp [map_mul]
    simp only [leftRegularAction_apply, hmul]
    exact (htrans h g.left (fun m ↦ f ⟨φ g.right⁻¹ m, g.right⁻¹ * h⟩)
      (fun m ↦ f' ⟨φ g.right⁻¹ m, g.right⁻¹ * h⟩)).trans
      (haut h g.right (fun m ↦ f ⟨m, g.right⁻¹ * h⟩) (fun m ↦ f' ⟨m, g.right⁻¹ * h⟩))
  rw [hslice]; exact hl_H.2 g.right _ (hmem f hf f' hf')

/-- Boundary-limit + `N`-Haar semidirect-product pairing on `N ⋊[φ] H` generalizing the affine
`ax + b` Hardy boundary pairing. -/
noncomputable def semiDirectBoundaryPairing {N H : Type*} [Group N] [Group H] [MeasurableSpace N]
    {φ : H →* MulAut N} (μ_N : MeasureTheory.Measure N) (δ : H →* ℝ) (ℱ : Filter H)
    (f₁ f₂ : N ⋊[φ] H → ℂ) : ℂ :=
  Filter.limUnder ℱ fun h ↦ (δ h : ℂ)⁻¹ * ∫ n : N, f₁ ⟨n, h⟩ * star (f₂ ⟨n, h⟩) ∂μ_N

/-- Left-invariance of `semiDirectBoundaryPairing` under left-invariant filters `ℱ` on `H` and
`φ`-modulus scaling `∫ ψ(φ h₀⁻¹ n) dμ_N = δ h₀ * ∫ ψ(n) dμ_N`. -/
theorem isSemiDirectInducedPairing_boundary {N H : Type*} [Group N] [Group H] [MeasurableSpace N]
    [MeasurableMul N] {φ : H →* MulAut N} (μ_N : MeasureTheory.Measure N) [μ_N.IsMulLeftInvariant]
    (δ : H →* ℝ) (hδ_pos : ∀ h, 0 < δ h)
    (hmod : ∀ (h₀ : H) (ψ : N → ℂ), ∫ n : N, ψ (φ h₀⁻¹ n) ∂μ_N = (δ h₀ : ℂ) * ∫ n : N, ψ n ∂μ_N)
    (ℱ : Filter H) [ℱ.NeBot] (hℱ : ∀ h₀ : H, Filter.map (fun h ↦ h₀⁻¹ * h) ℱ ≤ ℱ)
    {L L' : Set (N ⋊[φ] H → ℂ)} (hL : IsLeftInvariantSubset L) (hL' : IsLeftInvariantSubset L')
    (hlim : ∀ f ∈ L, ∀ f' ∈ L', ∃ c : ℂ, Filter.Tendsto
      (fun h ↦ (δ h : ℂ)⁻¹ * ∫ n : N, f ⟨n, h⟩ * star (f' ⟨n, h⟩) ∂μ_N) ℱ (nhds c)) :
    IsSemiDirectInducedPairing L L'
      (fun h ψ₁ ψ₂ ↦ (δ h : ℂ)⁻¹ * ∫ n : N, ψ₁ n * star (ψ₂ n) ∂μ_N)
      { γ : H → ℂ | ∃ c : ℂ, Filter.Tendsto γ ℱ (nhds c) }
      (Filter.limUnder ℱ) (semiDirectBoundaryPairing μ_N δ ℱ) := by
  refine ⟨hL, hL', ⟨fun h₀ γ ⟨c, hc⟩ ↦ ⟨c, hc.comp (hℱ h₀)⟩, fun h₀ γ ⟨c, hc⟩ ↦ ?_⟩,
    fun h n₀ ψ₁ ψ₂ ↦ ?_, fun h h₀ ψ₁ ψ₂ ↦ ?_, hlim, fun _ _ _ _ ↦ rfl⟩
  · have hc' : Filter.Tendsto (leftRegularAction h₀ γ) ℱ (nhds c) := hc.comp (hℱ h₀)
    rw [hc'.limUnder_eq, hc.limUnder_eq]
  · simp only [leftRegularAction_apply]
    rw [MeasureTheory.integral_mul_left_eq_self (fun n ↦ ψ₁ n * star (ψ₂ n)) n₀⁻¹]
  · dsimp only
    rw [hmod h₀ (fun n ↦ ψ₁ n * star (ψ₂ n)), ← mul_assoc]; congr 1
    have h0 : (δ h₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hδ_pos h₀).ne'
    have hh : (δ h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hδ_pos h).ne'
    rw [map_mul, map_inv, Complex.ofReal_mul, Complex.ofReal_inv]; field_simp [h0, hh]

/-- Left-`G`-invariant domain `{f : G → U | ∀ x : G, (p ↦ f (x * p)) ∈ L_P}` extending `L_P`. -/
def subgroupExtendedSet {G U : Type*} [Group G] (P : Subgroup G) (L_P : Set (P → U)) :
    Set (G → U) := { f | ∀ x : G, (fun p : P ↦ f (x * p)) ∈ L_P }

theorem isLeftInvariantSubset_subgroupExtendedSet {G U : Type*} [Group G] (P : Subgroup G)
    (L_P : Set (P → U)) : IsLeftInvariantSubset (subgroupExtendedSet P L_P) :=
  fun g f hf x ↦ by simpa only [leftRegularAction_apply, mul_assoc] using hf (g⁻¹ * x)

/-- Coset-slice pairing on `G ⧸ P` induced by a subgroup pairing `P₀` on `P ≤ G`. -/
noncomputable def cosetSlicePairing {G U₁ U₂ W : Type*} [Group G] (P : Subgroup G)
    (P₀ : (P → U₁) → (P → U₂) → W) (f₁ : G → U₁) (f₂ : G → U₂) (q : G ⧸ P) : W :=
  P₀ (fun p : P ↦ f₁ (Quotient.out q * p)) (fun p : P ↦ f₂ (Quotient.out q * p))

theorem cosetSlicePairing_mk {G U₁ U₂ W : Type*} [Group G] {P : Subgroup G}
    {L_P : Set (P → U₁)} {L'_P : Set (P → U₂)} {P₀ : (P → U₁) → (P → U₂) → W}
    (hP₀ : IsLeftInvariantPairing L_P L'_P P₀) {f₁ : G → U₁} (hf₁ : f₁ ∈ subgroupExtendedSet P L_P)
    {f₂ : G → U₂} (hf₂ : f₂ ∈ subgroupExtendedSet P L'_P) (x : G) :
    cosetSlicePairing P P₀ f₁ f₂ (x : G ⧸ P) =
      P₀ (fun p : P ↦ f₁ (x * p)) (fun p : P ↦ f₂ (x * p)) := by
  let p₀ : P := ⟨(Quotient.out (x : G ⧸ P))⁻¹ * x, QuotientGroup.eq.mp (Quotient.out_eq _)⟩
  have hx : Quotient.out (x : G ⧸ P) = x * (p₀⁻¹ : P) := by simp [p₀]
  have hsl₁ : (fun p : P ↦ f₁ (Quotient.out (x : G ⧸ P) * p)) =
      leftRegularAction p₀ (fun p : P ↦ f₁ (x * p)) := by ext p; simp [hx, mul_assoc]
  have hsl₂ : (fun p : P ↦ f₂ (Quotient.out (x : G ⧸ P) * p)) =
      leftRegularAction p₀ (fun p : P ↦ f₂ (x * p)) := by ext p; simp [hx, mul_assoc]
  rw [cosetSlicePairing, hsl₁, hsl₂]; exact hP₀.2.2 p₀ _ (hf₁ x) _ (hf₂ x)

/-- A pairing `P_G` on `G` extends a left-`P`-invariant pairing `P₀` on `P ≤ G` via a
`homogLeftAction`-invariant functional `l_Q` on `G ⧸ P`. -/
def IsSubgroupExtendedPairing {G U₁ U₂ W Z : Type*} [Group G] (P : Subgroup G)
    (L_P : Set (P → U₁)) (L'_P : Set (P → U₂)) (P₀ : (P → U₁) → (P → U₂) → W)
    (L : Set (G → U₁)) (L' : Set (G → U₂)) (A_Q : Set ((G ⧸ P) → W))
    (l_Q : ((G ⧸ P) → W) → Z) (P_G : (G → U₁) → (G → U₂) → Z) : Prop :=
  IsLeftInvariantPairing L_P L'_P P₀ ∧ IsLeftInvariantSubset L ∧ IsLeftInvariantSubset L' ∧
  L ⊆ subgroupExtendedSet P L_P ∧ L' ⊆ subgroupExtendedSet P L'_P ∧
  (∀ (g : G), ∀ φ ∈ A_Q, homogLeftAction g φ ∈ A_Q ∧ l_Q (homogLeftAction g φ) = l_Q φ) ∧
  (∀ f₁ ∈ L, ∀ f₂ ∈ L', cosetSlicePairing P P₀ f₁ f₂ ∈ A_Q) ∧
  ∀ f₁ ∈ L, ∀ f₂ ∈ L', P_G f₁ f₂ = l_Q (cosetSlicePairing P P₀ f₁ f₂)

/-- Every `IsSubgroupExtendedPairing` is left-`G`-invariant on `L × L'`. -/
theorem IsSubgroupExtendedPairing.isLeftInvariantPairing {G U₁ U₂ W Z : Type*} [Group G]
    {P : Subgroup G} {L_P : Set (P → U₁)} {L'_P : Set (P → U₂)} {P₀ : (P → U₁) → (P → U₂) → W}
    {L : Set (G → U₁)} {L' : Set (G → U₂)} {A_Q : Set ((G ⧸ P) → W)} {l_Q : ((G ⧸ P) → W) → Z}
    {P_G : (G → U₁) → (G → U₂) → Z}
    (hExt : IsSubgroupExtendedPairing P L_P L'_P P₀ L L' A_Q l_Q P_G) :
    IsLeftInvariantPairing L L' P_G := by
  rcases hExt with ⟨hP₀, hL, hL', hsubL, hsubL', hl_Q, hmem, heq⟩
  refine ⟨hL, hL', fun g f₁ hf₁ f₂ hf₂ ↦ ?_⟩
  rw [heq _ (hL g f₁ hf₁) _ (hL' g f₂ hf₂), heq f₁ hf₁ f₂ hf₂]
  have hcos : cosetSlicePairing P P₀ (leftRegularAction g f₁) (leftRegularAction g f₂) =
      homogLeftAction g (cosetSlicePairing P P₀ f₁ f₂) := by
    ext q; induction q using QuotientGroup.induction_on with
    | H x =>
      change cosetSlicePairing P P₀ (leftRegularAction g f₁) (leftRegularAction g f₂) (x : G ⧸ P) =
        cosetSlicePairing P P₀ f₁ f₂ ((g⁻¹ * x : G) : G ⧸ P)
      rw [cosetSlicePairing_mk hP₀ (hsubL (hL g f₁ hf₁)) (hsubL' (hL' g f₂ hf₂)) x,
        cosetSlicePairing_mk hP₀ (hsubL hf₁) (hsubL' hf₂) (g⁻¹ * x)]
      simp only [leftRegularAction_apply, mul_assoc]
  rw [hcos]; exact (hl_Q g _ (hmem f₁ hf₁ f₂ hf₂)).2

/-- Integrating a left-`P`-invariant pairing `P₀` against a `G`-invariant measure `μ_Q` on `G ⧸ P`
produces an `IsSubgroupExtendedPairing` on `G`. -/
theorem isSubgroupExtendedPairing_integral {G U₁ U₂ : Type*} [Group G] {P : Subgroup G}
    [MeasurableSpace (G ⧸ P)] (μ_Q : MeasureTheory.Measure (G ⧸ P))
    (hmp : ∀ g : G, MeasureTheory.MeasurePreserving (fun q : G ⧸ P ↦ g • q) μ_Q μ_Q)
    {L_P : Set (P → U₁)} {L'_P : Set (P → U₂)} {P₀ : (P → U₁) → (P → U₂) → ℂ}
    (hP₀ : IsLeftInvariantPairing L_P L'_P P₀) :
    IsSubgroupExtendedPairing P L_P L'_P P₀ (subgroupExtendedSet P L_P)
      (subgroupExtendedSet P L'_P) Set.univ (fun φ ↦ ∫ q : G ⧸ P, φ q ∂μ_Q)
      (fun f₁ f₂ ↦ ∫ q : G ⧸ P, cosetSlicePairing P P₀ f₁ f₂ q ∂μ_Q) := by
  refine ⟨hP₀, isLeftInvariantSubset_subgroupExtendedSet P L_P,
    isLeftInvariantSubset_subgroupExtendedSet P L'_P, Set.Subset.rfl, Set.Subset.rfl,
    fun g φ _ ↦ ⟨trivial, ?_⟩, fun _ _ _ _ ↦ trivial, fun _ _ _ _ ↦ rfl⟩
  let he : (G ⧸ P) ≃ᵐ (G ⧸ P) :=
    ⟨⟨fun q ↦ g⁻¹ • q, fun q ↦ g • q, smul_inv_smul g, inv_smul_smul g⟩,
      (hmp g⁻¹).measurable, (hmp g).measurable⟩
  exact MeasureTheory.MeasurePreserving.integral_comp' (f := he) (hmp g⁻¹) φ

/-- Weak-sense intertwining of the inverse covariant transform for `IsSubgroupExtendedPairing`. -/
theorem weakInverseCovariantTransform_intertwines_subgroupExtended {𝕜 G U V W : Type*}
    [RCLike 𝕜] [Group G] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] {P : Subgroup G}
    {L_P : Set (P → U)} {L'_P : Set (P → 𝕜)} {P₀ : (P → U) → (P → 𝕜) → W}
    {L : Set (G → U)} {L' : Set (G → 𝕜)} {A_Q : Set ((G ⧸ P) → W)} {l_Q : ((G ⧸ P) → W) → 𝕜}
    {P_G : (G → U) → (G → 𝕜) → 𝕜} {ρ : G →* Equiv.Perm V} {v₀ : V} {M : (G → U) → V}
    (hExt : IsSubgroupExtendedPairing P L_P L'_P P₀ L L' A_Q l_Q P_G)
    (hunit : ∀ (g : G) (x y : V), ⟪ρ g x, ρ g y⟫_𝕜 = ⟪x, y⟫_𝕜)
    (hmem : ∀ u : V, (fun h ↦ ⟪u, ρ h v₀⟫_𝕜) ∈ L')
    (hM : ∀ f ∈ L, ∀ u : V, ⟪u, M f⟫_𝕜 = P_G f (fun h ↦ ⟪u, ρ h v₀⟫_𝕜))
    (g : G) {f : G → U} (hf : f ∈ L) : M (leftRegularAction g f) = ρ g (M f) :=
  weakInverseCovariantTransform_intertwines_inner hExt.isLeftInvariantPairing hunit hmem hM g hf

end SemidirectAndSubgroupPairings
end ReducedAndPairings
end Papers.arxiv_1011_3947
