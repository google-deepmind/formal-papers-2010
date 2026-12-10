module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vladimir V. Kisil, "Covariant Transform", arXiv:1011.3947v2, https://arxiv.org/abs/1011.3947v2
(published in J. Phys.: Conf. Ser. 284 (2011), 012038, DOI: 10.1088/1742-6596/284/1/012038).
Original paper copyright (c) 2010 Vladimir V. Kisil, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties
(see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import PaperLib.Analysis.Fourier.PaleyWienerConvex
public import Papers.arxiv_1011_3947.AffineHardy

import TauCeti.Analysis.Distribution.TemperedDistribution.Lp

/-!
# Hardy Subspace Splitting `L²(ℝ) = H²₊ ⊕ H²₋` and Irreducibility under `Aff`

This module formalizes the Hardy subspace decomposition and irreducibility results from
Example 7 (`covariant-transfrom.tex:285-288`) of Vladimir V. Kisil, *Covariant Transform*
(`arXiv:1011.3947v2`):

* Orthogonal Fourier projections `P₊` (`(0, ∞)`) and `P₋` (`(-∞, 0)`) on `L²(ℝ)` and their
  ranges `H²₊`, `H²₋` satisfying `P₊ f + P₋ f = f` and `⟪P₊ f₁, P₋ f₂⟫ = 0`, together with
  `@[simp]` bridges to `MeasureTheory.Lp.paleyWienerProj` and
  `MeasureTheory.Lp.paleyWienerSubmodule`.
* Commutation of `affineLpRep 2 g` with `P₊` and `P₋` for all `g : Aff`.
* Irreducibility of `affineLpRep 2` on both `H²₊` and `H²₋`.

## Main declarations

* `Papers.«arxiv-1011.3947».hardyPlusSymbolFun`,
  `Papers.«arxiv-1011.3947».hardyMinusSymbolFun`,
  `Papers.«arxiv-1011.3947».hardyPlusProj`,
  `Papers.«arxiv-1011.3947».hardyMinusProj`,
  `Papers.«arxiv-1011.3947».hardyPlusSubspace`,
  `Papers.«arxiv-1011.3947».hardyMinusSubspace`: Hardy Fourier projections and
  subspaces on `L²(ℝ)`.
* `Papers.«arxiv-1011.3947».hardyPlusProj_eq_paleyWienerProj`,
  `Papers.«arxiv-1011.3947».hardyMinusProj_eq_paleyWienerProj`,
  `Papers.«arxiv-1011.3947».hardyPlusSubspace_eq_paleyWienerSubmodule`,
  `Papers.«arxiv-1011.3947».hardyMinusSubspace_eq_paleyWienerSubmodule`: exact equality
  bridges to `PaperLib`'s Paley–Wiener projections and submodules.
* `Papers.«arxiv-1011.3947».hardyPlusProj_add_hardyMinusProj`,
  `Papers.«arxiv-1011.3947».inner_hardyPlusProj_hardyMinusProj`,
  `Papers.«arxiv-1011.3947».affineLpRep_comm_hardyPlusProj`,
  `Papers.«arxiv-1011.3947».affineLpRep_comm_hardyMinusProj`,
  `Papers.«arxiv-1011.3947».hardyPlusSubspace_irreducible`,
  `Papers.«arxiv-1011.3947».hardyMinusSubspace_irreducible`: orthogonal splitting,
  `Aff`-invariance, and irreducibility on `H²₊` and `H²₋`.
-/

public section

namespace Papers.arxiv_1011_3947

open MeasureTheory Complex Filter Topology
open scoped ENNReal ComplexConjugate InnerProductSpace FourierTransform SchwartzMap

/-! ### Hardy Subspace Decomposition `L²(ℝ) = H²₊ ⊕ H²₋`, `Aff`-Invariance, and Irreducibility -/

section HardySplitting

/-- Positive-frequency Hardy symbol `1_{(0, ∞)} : ℝ → ℂ`. -/
noncomputable def hardyPlusSymbolFun : ℝ → ℂ := (Set.Ioi (0 : ℝ)).indicator 1

/-- Negative-frequency Hardy symbol `1_{(-∞, 0)} : ℝ → ℂ`. -/
noncomputable def hardyMinusSymbolFun : ℝ → ℂ := (Set.Iio (0 : ℝ)).indicator 1

@[simp, grind =]
theorem hardyPlusSymbolFun_apply (ξ : ℝ) :
    hardyPlusSymbolFun ξ = if 0 < ξ then 1 else 0 := by rfl

@[simp, grind =]
theorem hardyMinusSymbolFun_apply (ξ : ℝ) :
    hardyMinusSymbolFun ξ = if ξ < 0 then 1 else 0 := by rfl

theorem memLp_hardyPlusSymbolFun :
    MemLp hardyPlusSymbolFun ∞ (volume : Measure ℝ) :=
  memLp_top_of_bound
    ((measurable_const.indicator measurableSet_Ioi).aestronglyMeasurable) 1
    (Eventually.of_forall fun ξ ↦ by by_cases h : 0 < ξ <;> simp [h])

theorem memLp_hardyMinusSymbolFun :
    MemLp hardyMinusSymbolFun ∞ (volume : Measure ℝ) :=
  memLp_top_of_bound
    ((measurable_const.indicator measurableSet_Iio).aestronglyMeasurable) 1
    (Eventually.of_forall fun ξ ↦ by by_cases h : ξ < 0 <;> simp [h])

/-- The `L^∞` symbol corresponding to `hardyPlusSymbolFun`. -/
noncomputable def hardyPlusSymbol : Lp ℂ ∞ (volume : Measure ℝ) :=
  memLp_hardyPlusSymbolFun.toLp hardyPlusSymbolFun

theorem hardyPlusSymbol_def :
    hardyPlusSymbol = memLp_hardyPlusSymbolFun.toLp hardyPlusSymbolFun := by rfl

/-- The `L^∞` symbol corresponding to `hardyMinusSymbolFun`. -/
noncomputable def hardyMinusSymbol : Lp ℂ ∞ (volume : Measure ℝ) :=
  memLp_hardyMinusSymbolFun.toLp hardyMinusSymbolFun

theorem hardyMinusSymbol_def :
    hardyMinusSymbol = memLp_hardyMinusSymbolFun.toLp hardyMinusSymbolFun := by rfl

/-- Orthogonal projection `P₊ : L²(ℝ) → H²₊` onto positive frequencies `(0, ∞)`. -/
noncomputable def hardyPlusProj :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  Lp.fourierMultiplierCLM ℂ hardyPlusSymbol

/-- Orthogonal projection `P₋ : L²(ℝ) → H²₋` onto negative frequencies `(-∞, 0)`. -/
noncomputable def hardyMinusProj :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  Lp.fourierMultiplierCLM ℂ hardyMinusSymbol

theorem hardyPlusProj_def : hardyPlusProj = Lp.fourierMultiplierCLM ℂ hardyPlusSymbol := by rfl
theorem hardyMinusProj_def : hardyMinusProj = Lp.fourierMultiplierCLM ℂ hardyMinusSymbol := by rfl

/-- `P₊² = P₊`. -/
theorem hardyPlusProj_idemp (f : Lp ℂ 2 (volume : Measure ℝ)) :
    hardyPlusProj (hardyPlusProj f) = hardyPlusProj f := by
  rw [hardyPlusProj_def, ← ContinuousLinearMap.comp_apply,
    Lp.fourierMultiplierCLM_compL_fourierMultiplierCLM]
  have hsym : hardyPlusSymbol • hardyPlusSymbol = hardyPlusSymbol := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_lpSMul (r := ∞) hardyPlusSymbol hardyPlusSymbol,
      memLp_hardyPlusSymbolFun.coeFn_toLp] with ξ h1 h2
    rw [h1, Pi.smul_apply', smul_eq_mul, hardyPlusSymbol_def, h2, hardyPlusSymbolFun_apply]
    by_cases hξ : 0 < ξ <;> simp [hξ]
  rw [hsym]

/-- `P₋² = P₋`. -/
theorem hardyMinusProj_idemp (f : Lp ℂ 2 (volume : Measure ℝ)) :
    hardyMinusProj (hardyMinusProj f) = hardyMinusProj f := by
  rw [hardyMinusProj_def, ← ContinuousLinearMap.comp_apply,
    Lp.fourierMultiplierCLM_compL_fourierMultiplierCLM]
  have hsym : hardyMinusSymbol • hardyMinusSymbol = hardyMinusSymbol := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_lpSMul (r := ∞) hardyMinusSymbol hardyMinusSymbol,
      memLp_hardyMinusSymbolFun.coeFn_toLp] with ξ h1 h2
    rw [h1, Pi.smul_apply', smul_eq_mul, hardyMinusSymbol_def, h2, hardyMinusSymbolFun_apply]
    by_cases hξ : ξ < 0 <;> simp [hξ]
  rw [hsym]

/-- `P₊` is self-adjoint on `L²(ℝ)`. -/
theorem hardyPlusProj_adjoint :
    ContinuousLinearMap.adjoint hardyPlusProj = hardyPlusProj := by
  rw [hardyPlusProj_def, Lp.adjoint_fourierMultiplierCLM]
  congr 1; apply Lp.ext
  filter_upwards [Lp.coeFn_star hardyPlusSymbol, memLp_hardyPlusSymbolFun.coeFn_toLp] with ξ h1 h2
  rw [h1, Pi.star_apply, hardyPlusSymbol_def, h2, hardyPlusSymbolFun_apply]
  by_cases hξ : 0 < ξ <;> simp [hξ]

/-- `P₋` is self-adjoint on `L²(ℝ)`. -/
theorem hardyMinusProj_adjoint :
    ContinuousLinearMap.adjoint hardyMinusProj = hardyMinusProj := by
  rw [hardyMinusProj_def, Lp.adjoint_fourierMultiplierCLM]
  congr 1; apply Lp.ext
  filter_upwards [Lp.coeFn_star hardyMinusSymbol, memLp_hardyMinusSymbolFun.coeFn_toLp]
    with ξ h1 h2
  rw [h1, Pi.star_apply, hardyMinusSymbol_def, h2, hardyMinusSymbolFun_apply]
  by_cases hξ : ξ < 0 <;> simp [hξ]

/-- **Example 7 (`L²(ℝ) = H²₊ ⊕ H²₋` splitting)**: `P₊ f + P₋ f = f` for every `f ∈ L²(ℝ)`. -/
theorem hardyPlusProj_add_hardyMinusProj (f : Lp ℂ 2 (volume : Measure ℝ)) :
    hardyPlusProj f + hardyMinusProj f = f := by
  apply (Lp.fourierTransformₗᵢ ℝ ℂ).injective
  have hmap : (Lp.fourierTransformₗᵢ ℝ ℂ) (hardyPlusProj f + hardyMinusProj f) =
      (Lp.fourierTransformₗᵢ ℝ ℂ) (hardyPlusProj f) +
        (Lp.fourierTransformₗᵢ ℝ ℂ) (hardyMinusProj f) :=
    map_add (Lp.fourierTransformₗᵢ ℝ ℂ) (hardyPlusProj f) (hardyMinusProj f)
  change (Lp.fourierTransformₗᵢ ℝ ℂ) (hardyPlusProj f + hardyMinusProj f) = 𝓕 f
  rw [hmap]
  change 𝓕 (hardyPlusProj f) + 𝓕 (hardyMinusProj f) = 𝓕 f
  rw [hardyPlusProj_def, hardyMinusProj_def, Lp.fourier_fourierMultiplierCLM,
    Lp.fourier_fourierMultiplierCLM]
  apply Lp.ext
  have hne0 : ∀ᵐ ξ : ℝ ∂volume, ξ ≠ 0 := by
    rw [Filter.Eventually]
    change (volume : Measure ℝ) {ξ : ℝ | ¬ ξ ≠ 0} = 0
    simp
  filter_upwards [Lp.coeFn_add (hardyPlusSymbol • 𝓕 f) (hardyMinusSymbol • 𝓕 f),
    Lp.coeFn_lpSMul (r := 2) hardyPlusSymbol (𝓕 f),
    Lp.coeFn_lpSMul (r := 2) hardyMinusSymbol (𝓕 f),
    memLp_hardyPlusSymbolFun.coeFn_toLp, memLp_hardyMinusSymbolFun.coeFn_toLp, hne0]
    with ξ hadd h1 h2 h3 h4 hnz
  rw [hadd, Pi.add_apply, h1, h2, Pi.smul_apply', Pi.smul_apply', smul_eq_mul, smul_eq_mul,
    hardyPlusSymbol_def, hardyMinusSymbol_def, h3, h4, hardyPlusSymbolFun_apply,
    hardyMinusSymbolFun_apply]
  rcases lt_trichotomy ξ 0 with hlt | rfl | hgt
  · simp [hlt, hlt.not_gt]
  · exact absurd rfl hnz
  · simp [hgt, hgt.not_gt]

/-- `P₊` and `P₋` have orthogonal ranges: `P₊ (P₋ f) = 0`. -/
theorem hardyPlusProj_hardyMinusProj (f : Lp ℂ 2 (volume : Measure ℝ)) :
    hardyPlusProj (hardyMinusProj f) = 0 := by
  rw [hardyPlusProj_def, hardyMinusProj_def, ← ContinuousLinearMap.comp_apply,
    Lp.fourierMultiplierCLM_compL_fourierMultiplierCLM]
  have h0 : (hardyPlusSymbol • hardyMinusSymbol : Lp ℂ ∞ volume) = 0 := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_lpSMul (r := ∞) hardyPlusSymbol hardyMinusSymbol,
      memLp_hardyPlusSymbolFun.coeFn_toLp, memLp_hardyMinusSymbolFun.coeFn_toLp,
      Lp.coeFn_zero ℂ ∞ volume] with ξ h1 h2 h3 h4
    rw [h1, Pi.smul_apply', smul_eq_mul, hardyPlusSymbol_def, hardyMinusSymbol_def, h2, h3, h4,
      hardyPlusSymbolFun_apply, hardyMinusSymbolFun_apply]
    by_cases hgt : 0 < ξ
    · simp [hgt, hgt.not_gt]
    · simp [hgt]
  rw [h0]
  simp

theorem inner_hardyPlusProj_hardyMinusProj (f₁ f₂ : Lp ℂ 2 (volume : Measure ℝ)) :
    ⟪hardyPlusProj f₁, hardyMinusProj f₂⟫_ℂ = 0 := by
  have hadj := ContinuousLinearMap.adjoint_inner_right hardyPlusProj f₁ (hardyMinusProj f₂)
  rw [hardyPlusProj_adjoint] at hadj
  rw [← hadj, hardyPlusProj_hardyMinusProj, inner_zero_right]

/-- `affineLpRep 2 g` commutes with `P₊` for every `g : Aff` (since `g.a > 0`). -/
theorem affineLpRep_comm_hardyPlusProj (g : Aff) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    affineLpRep 2 g (hardyPlusProj f) = hardyPlusProj (affineLpRep 2 g f) := by
  apply (Lp.fourierTransformₗᵢ ℝ ℂ).injective
  change 𝓕 (affineLpRep 2 g (hardyPlusProj f)) = 𝓕 (hardyPlusProj (affineLpRep 2 g f))
  rw [hardyPlusProj_def, Lp.fourier_fourierMultiplierCLM]
  apply Lp.ext
  have hqmp : QuasiMeasurePreserving (fun ξ : ℝ ↦ g.a * ξ) volume volume := by
    refine ⟨(measurable_const_mul g.a).aemeasurable, ?_⟩
    have hmap : Measure.map (fun ξ : ℝ ↦ g.a * ξ) (volume : Measure ℝ) =
        ENNReal.ofReal g.a⁻¹ • (volume : Measure ℝ) := by
      simpa [smul_eq_mul, abs_of_pos (inv_pos.mpr g.a_pos)] using
        Measure.map_addHaar_smul (volume : Measure ℝ) g.a_ne_zero
    rw [hmap]
    exact Measure.smul_absolutelyContinuous
  filter_upwards [fourier_affineLpRep g (Lp.fourierMultiplierCLM ℂ hardyPlusSymbol f),
    hqmp.ae_eq_comp (Lp.coeFn_lpSMul (r := 2) hardyPlusSymbol (𝓕 f)),
    hqmp.ae_eq_comp memLp_hardyPlusSymbolFun.coeFn_toLp,
    Lp.coeFn_lpSMul (r := 2) hardyPlusSymbol (𝓕 (affineLpRep 2 g f)),
    memLp_hardyPlusSymbolFun.coeFn_toLp,
    fourier_affineLpRep g f] with ξ h1 h2 h3 h4 h5 h6
  have h0 : 𝓕 (Lp.fourierMultiplierCLM ℂ hardyPlusSymbol f) = hardyPlusSymbol • 𝓕 f :=
    Lp.fourier_fourierMultiplierCLM hardyPlusSymbol f
  rw [h0] at h1
  rw [hardyPlusSymbol_def] at h2 h4 ⊢
  dsimp only [Function.comp_def] at h2 h3
  have h1' : ((𝓕 (affineLpRep 2 g (Lp.fourierMultiplierCLM ℂ
      (memLp_hardyPlusSymbolFun.toLp hardyPlusSymbolFun) f)) : Lp ℂ 2 volume) : ℝ → ℂ) ξ =
      ((g.a ^ (1 / 2 : ℝ) : ℝ) : ℂ) * cexp (-2 * ↑Real.pi * I * ↑g.b * ↑ξ) *
        ((memLp_hardyPlusSymbolFun.toLp hardyPlusSymbolFun • 𝓕 f : Lp ℂ 2 volume) :
          ℝ → ℂ) (g.a * ξ) := h1
  rw [h1', h2, Pi.smul_apply', smul_eq_mul, h3, h4, Pi.smul_apply', smul_eq_mul, h5, h6,
    hardyPlusSymbolFun_apply, hardyPlusSymbolFun_apply]
  have hpos : (0 < g.a * ξ) ↔ 0 < ξ := mul_pos_iff_of_pos_left g.a_pos
  by_cases hξ : 0 < ξ
  · have hpos' : 0 < g.a * ξ := hpos.mpr hξ
    simp only [hξ, hpos', ↓reduceIte]
    ring
  · have hnot : ¬ 0 < g.a * ξ := mt hpos.mp hξ
    simp only [hξ, hnot, ↓reduceIte, mul_zero, zero_mul]

/-- `affineLpRep 2 g` commutes with `P₋` for every `g : Aff` (since `g.a > 0`). -/
theorem affineLpRep_comm_hardyMinusProj (g : Aff) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    affineLpRep 2 g (hardyMinusProj f) = hardyMinusProj (affineLpRep 2 g f) := by
  have hsum : affineLpRep 2 g (hardyPlusProj f + hardyMinusProj f) = affineLpRep 2 g f := by
    rw [hardyPlusProj_add_hardyMinusProj]
  have hsum2 : hardyPlusProj (affineLpRep 2 g f) + hardyMinusProj (affineLpRep 2 g f) =
      affineLpRep 2 g f := hardyPlusProj_add_hardyMinusProj _
  rw [map_add, affineLpRep_comm_hardyPlusProj] at hsum
  exact add_left_cancel (hsum.trans hsum2.symm)

/-- The positive-frequency Hardy subspace `H²₊ = range P₊ ⊆ L²(ℝ)`. -/
noncomputable def hardyPlusSubspace : Submodule ℂ (Lp ℂ 2 (volume : Measure ℝ)) :=
  LinearMap.range (hardyPlusProj : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] _).toLinearMap

/-- The negative-frequency Hardy subspace `H²₋ = range P₋ ⊆ L²(ℝ)`. -/
noncomputable def hardyMinusSubspace : Submodule ℂ (Lp ℂ 2 (volume : Measure ℝ)) :=
  LinearMap.range (hardyMinusProj : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] _).toLinearMap

theorem mem_hardyPlusSubspace_iff (f : Lp ℂ 2 (volume : Measure ℝ)) :
    f ∈ hardyPlusSubspace ↔ hardyPlusProj f = f := by
  refine ⟨?_, fun h ↦ ⟨f, h⟩⟩
  rintro ⟨g, rfl⟩
  exact hardyPlusProj_idemp g

theorem mem_hardyMinusSubspace_iff (f : Lp ℂ 2 (volume : Measure ℝ)) :
    f ∈ hardyMinusSubspace ↔ hardyMinusProj f = f := by
  refine ⟨?_, fun h ↦ ⟨f, h⟩⟩
  rintro ⟨g, rfl⟩
  exact hardyMinusProj_idemp g

theorem hardyPlusSubspace_invariant (g : Aff) {f : Lp ℂ 2 (volume : Measure ℝ)}
    (hf : f ∈ hardyPlusSubspace) : affineLpRep 2 g f ∈ hardyPlusSubspace := by
  rw [mem_hardyPlusSubspace_iff] at hf ⊢
  rw [← affineLpRep_comm_hardyPlusProj, hf]

theorem hardyMinusSubspace_invariant (g : Aff) {f : Lp ℂ 2 (volume : Measure ℝ)}
    (hf : f ∈ hardyMinusSubspace) : affineLpRep 2 g f ∈ hardyMinusSubspace := by
  rw [mem_hardyMinusSubspace_iff] at hf ⊢
  rw [← affineLpRep_comm_hardyMinusProj, hf]

private lemma integrable_star_fourier_mul_fourier (u w : Lp ℂ 2 (volume : Measure ℝ))
    {a : ℝ} (ha : 0 < a) :
    Integrable (fun ξ : ℝ ↦ star ((𝓕 u : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ *
      ((𝓕 w : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) (a * ξ)) volume := by
  have hu_mem : MemLp (fun ξ : ℝ ↦ star ((𝓕 u : Lp ℂ 2 volume) : ℝ → ℂ) ξ) 2 volume :=
    (Lp.memLp (𝓕 u)).star
  let c : ℂ := ((a⁻¹ ^ (1 / 2 : ℝ) : ℝ) : ℂ)
  let w' : Lp ℂ 2 (volume : Measure ℝ) :=
    c • affineLpRep 2 (Aff.mkPair a⁻¹ 0 (inv_pos.mpr ha)) (𝓕 w)
  have hw_ae : (w' : ℝ → ℂ) =ᵐ[volume] fun ξ : ℝ ↦ ((𝓕 w : Lp ℂ 2 volume) : ℝ → ℂ) (a * ξ) := by
    filter_upwards [Lp.coeFn_smul c (affineLpRep 2 (Aff.mkPair a⁻¹ 0 (inv_pos.mpr ha)) (𝓕 w)),
      affineLpRep_coeFn 2 (Aff.mkPair a⁻¹ 0 (inv_pos.mpr ha)) (𝓕 w)] with ξ h1 h2
    rw [h1, Pi.smul_apply, smul_eq_mul, h2, affineActionFn_apply, Aff.a_inv, Aff.b_inv,
      Aff.a_mkPair, Aff.b_mkPair, ENNReal.toReal_ofNat, inv_inv, neg_zero, zero_mul, add_zero,
      one_div]
    simp only [c, one_div]
    rw [← mul_assoc, ← ofReal_mul, ← Real.mul_rpow (inv_nonneg.mpr ha.le) ha.le,
      inv_mul_cancel₀ ha.ne', Real.one_rpow, ofReal_one, one_mul]
  exact hu_mem.integrable_mul ((Lp.memLp w').ae_eq hw_ae)

private lemma ae_eq_zero_of_fourierIntegral_eq_zero {h : ℝ → ℂ} (hh : Integrable h volume)
    (hF : ∀ b : ℝ, 𝓕 h b = 0) : h =ᵐ[volume] 0 := by
  have hm : MemLp h 1 volume := memLp_one_iff_integrable.2 hh
  refine hm.coeFn_toLp.symm.trans ((Lp.ae_eq_of_toTemperedDistribution_apply_eq (hm.toLp h)
    continuous_zero.locallyIntegrable fun ψ ↦ ?_).trans (Eventually.of_forall fun _ ↦ rfl))
  let φ : 𝓢(ℝ, ℂ) := 𝓕⁻ ψ
  have hψ : ψ = 𝓕 φ := (FourierInvPair.fourier_fourierInv_eq ψ).symm
  rw [Lp.toTemperedDistribution_apply]
  have hcongr : ∫ ξ : ℝ, ψ ξ • (hm.toLp h : ℝ → ℂ) ξ = ∫ ξ : ℝ, 𝓕 (φ : ℝ → ℂ) ξ • h ξ := by
    refine integral_congr_ae ?_
    filter_upwards [hm.coeFn_toLp] with ξ hξ
    rw [hξ, hψ, SchwartzMap.fourier_coe]
  rw [hcongr]
  have hL : Continuous fun p : ℝ × ℝ ↦ (innerₗ ℝ) p.1 p.2 := by
    simp only [innerₗ_apply_apply]; fun_prop
  have hswap := VectorFourier.integral_fourierIntegral_smul_eq_flip Real.continuous_fourierChar hL
    (φ.integrable (μ := volume)) hh
  rw [flip_innerₗ] at hswap
  have hvf : ∀ (g : ℝ → ℂ) (x : ℝ), VectorFourier.fourierIntegral 𝐞 volume (innerₗ ℝ) g x = 𝓕 g x :=
    fun g x ↦ by simp [VectorFourier.fourierIntegral, Real.fourier_eq]
  have hzero : ∫ b : ℝ, φ b • VectorFourier.fourierIntegral 𝐞 volume (innerₗ ℝ) h b = 0 := by
    simp [hvf, hF]
  have hrhs : ∫ x : ℝ, ψ x • (0 : ℝ → ℂ) x = 0 := by simp
  rw [hrhs]
  have hlhs : ∫ ξ : ℝ, 𝓕 (φ : ℝ → ℂ) ξ • h ξ =
      ∫ ξ : ℝ, VectorFourier.fourierIntegral 𝐞 volume (innerₗ ℝ) (φ : ℝ → ℂ) ξ • h ξ := by
    simp [hvf]
  exact hlhs.trans (hswap.trans hzero)

private lemma fourier_eq_indicator_of_mem_hardy (s : Set ℝ)
    (sym : Lp ℂ ∞ (volume : Measure ℝ))
    (hsym : (sym : ℝ → ℂ) =ᵐ[volume] s.indicator 1)
    {f : Lp ℂ 2 (volume : Measure ℝ)}
    (hf : Lp.fourierMultiplierCLM ℂ sym f = f) :
    ((𝓕 f : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume]
      s.indicator ((𝓕 f : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) := by
  have hFf : 𝓕 f = sym • 𝓕 f := by
    rw [← Lp.fourier_fourierMultiplierCLM sym f, hf]
  filter_upwards [Lp.coeFn_lpSMul (r := 2) sym (𝓕 f), hsym] with ξ h1 h2
  have h3 : ((𝓕 f : Lp ℂ 2 volume) : ℝ → ℂ) ξ = ((sym • 𝓕 f : Lp ℂ 2 volume) : ℝ → ℂ) ξ := by
    rw [← hFf]
  rw [h3, h1, Pi.smul_apply', smul_eq_mul, h2]
  by_cases hξ : ξ ∈ s <;> simp [hξ]

private lemma hardyHalfLine_irreducible (s : Set ℝ) (hs_meas : MeasurableSet s)
    (hs_nz : ∀ ξ ∈ s, ξ ≠ 0) (hs_mul : ∀ ξ ∈ s, ∀ a : ℝ, a * ξ ∈ s ↔ 0 < a)
    (sym : Lp ℂ ∞ (volume : Measure ℝ)) (hsym : (sym : ℝ → ℂ) =ᵐ[volume] s.indicator 1)
    (H : Submodule ℂ (Lp ℂ 2 (volume : Measure ℝ)))
    (hH : ∀ f : Lp ℂ 2 (volume : Measure ℝ), f ∈ H ↔ Lp.fourierMultiplierCLM ℂ sym f = f)
    (W : Submodule ℂ (Lp ℂ 2 (volume : Measure ℝ))) [CompleteSpace W]
    (hW_sub : W ≤ H) (hW_inv : ∀ g : Aff, ∀ w ∈ W, affineLpRep 2 g w ∈ W) :
    W = ⊥ ∨ W = H := by
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  right
  refine le_antisymm hW_sub fun x hx ↦ ?_
  have hw_ex : ∃ w ∈ W, w ≠ 0 := by
    by_contra hnone; push Not at hnone
    exact hbot (le_bot_iff.mp fun w hw ↦ hnone w hw)
  obtain ⟨w, hwW, hw0⟩ := hw_ex
  have hwH : w ∈ H := hW_sub hwW
  have hortho : ∀ u ∈ Wᗮ ⊓ H, u = 0 := by
    rintro u ⟨huW, huH⟩
    have hprod_ae : ∀ a : ℝ, 0 < a →
        (fun ξ : ℝ ↦ star ((𝓕 u : Lp ℂ 2 volume) : ℝ → ℂ) ξ *
          ((𝓕 w : Lp ℂ 2 volume) : ℝ → ℂ) (a * ξ)) =ᵐ[volume] 0 := by
      intro a ha
      refine ae_eq_zero_of_fourierIntegral_eq_zero
        (integrable_star_fourier_mul_fourier u w ha) fun b ↦ ?_
      have hwb : affineLpRep 2 (Aff.mkPair a b ha) w ∈ W := hW_inv (Aff.mkPair a b ha) w hwW
      have hin0 : ⟪u, affineLpRep 2 (Aff.mkPair a b ha) w⟫_ℂ = 0 :=
        inner_eq_zero_symm.mp (huW _ hwb)
      rw [← Lp.inner_fourier_eq, L2.inner_def] at hin0
      have hcongr : ∫ ξ : ℝ, ⟪((𝓕 u : Lp ℂ 2 volume) : ℝ → ℂ) ξ,
            ((𝓕 (affineLpRep 2 (Aff.mkPair a b ha) w) : Lp ℂ 2 volume) : ℝ → ℂ) ξ⟫_ℂ =
          ((a ^ (1 / 2 : ℝ) : ℝ) : ℂ) * 𝓕 (fun ξ : ℝ ↦
            star ((𝓕 u : Lp ℂ 2 volume) : ℝ → ℂ) ξ *
              ((𝓕 w : Lp ℂ 2 volume) : ℝ → ℂ) (a * ξ)) b := by
        rw [Real.fourier_eq', ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [fourier_affineLpRep (Aff.mkPair a b ha) w] with ξ hξ
        rw [hξ, Aff.a_mkPair, Aff.b_mkPair, RCLike.inner_apply, RCLike.inner_apply, smul_eq_mul]
        have hstℝ : (starRingEnd ℝ) ξ = ξ := by rfl
        rw [hstℝ]
        have hexp : cexp (-2 * ↑Real.pi * I * ↑b * ↑ξ) =
            cexp (↑(-2 * Real.pi * (b * ξ)) * I) := by
          congr 1; push_cast; ring
        rw [hexp]
        change ↑(a ^ (1 / 2 : ℝ)) * cexp (↑(-2 * Real.pi * (b * ξ)) * I) *
            ((𝓕 w : Lp ℂ 2 volume) : ℝ → ℂ) (a * ξ) *
            (starRingEnd ℂ) (((𝓕 u : Lp ℂ 2 volume) : ℝ → ℂ) ξ) =
          ↑(a ^ (1 / 2 : ℝ)) * (cexp (↑(-2 * Real.pi * (b * ξ)) * I) *
            (star (((𝓕 u : Lp ℂ 2 volume) : ℝ → ℂ) ξ) *
              ((𝓕 w : Lp ℂ 2 volume) : ℝ → ℂ) (a * ξ)))
        rw [← starRingEnd_apply]
        ring
      rw [hcongr] at hin0
      have ha_pow : ((a ^ (1 / 2 : ℝ) : ℝ) : ℂ) ≠ 0 :=
        ofReal_ne_zero.mpr (Real.rpow_pos_of_pos ha _).ne'
      exact (mul_eq_zero.mp hin0).resolve_left ha_pow
    let fu : ℝ → ℂ := (Lp.aestronglyMeasurable (𝓕 u)).mk ((𝓕 u : Lp ℂ 2 volume) : ℝ → ℂ)
    let fw : ℝ → ℂ := (Lp.aestronglyMeasurable (𝓕 w)).mk ((𝓕 w : Lp ℂ 2 volume) : ℝ → ℂ)
    have hfu_meas : Measurable fu :=
      (Lp.aestronglyMeasurable (𝓕 u)).stronglyMeasurable_mk.measurable
    have hfw_meas : Measurable fw :=
      (Lp.aestronglyMeasurable (𝓕 w)).stronglyMeasurable_mk.measurable
    have hfu_ae : fu =ᵐ[volume] ((𝓕 u : Lp ℂ 2 volume) : ℝ → ℂ) :=
      (Lp.aestronglyMeasurable (𝓕 u)).ae_eq_mk.symm
    have hfw_ae : fw =ᵐ[volume] ((𝓕 w : Lp ℂ 2 volume) : ℝ → ℂ) :=
      (Lp.aestronglyMeasurable (𝓕 w)).ae_eq_mk.symm
    have hlin_zero : ∀ a : ℝ, 0 < a →
        ∫⁻ ξ in s, ‖fu ξ‖ₑ * ‖fw (a * ξ)‖ₑ = 0 := by
      intro a ha
      have hqmp : QuasiMeasurePreserving (fun ξ : ℝ ↦ a * ξ) volume volume := by
        refine ⟨(measurable_const_mul a).aemeasurable, ?_⟩
        have hmap : Measure.map (fun ξ : ℝ ↦ a * ξ) (volume : Measure ℝ) =
            ENNReal.ofReal |a|⁻¹ • (volume : Measure ℝ) := by
          simpa [smul_eq_mul] using Measure.map_addHaar_smul (volume : Measure ℝ) ha.ne'
        rw [hmap]; exact Measure.smul_absolutelyContinuous
      refine (lintegral_eq_zero_iff' ?_).mpr ?_
      · exact (hfu_meas.eNorm.mul
          ((hfw_meas.comp (measurable_const_mul a)).eNorm)).aemeasurable.restrict
      · filter_upwards [ae_restrict_of_ae (hprod_ae a ha), ae_restrict_of_ae hfu_ae,
          ae_restrict_of_ae (hqmp.ae_eq_comp hfw_ae)] with ξ hξ h1 h2
        dsimp only [Function.comp_def, Pi.zero_apply] at hξ h1 h2 ⊢
        have hξ' : star (((𝓕 u : Lp ℂ 2 volume) : ℝ → ℂ) ξ) *
            ((𝓕 w : Lp ℂ 2 volume) : ℝ → ℂ) (a * ξ) = 0 := by
          simpa [Pi.star_apply] using hξ
        rw [h1, h2, ← eNorm_norm (((𝓕 u : Lp ℂ 2 volume) : ℝ → ℂ) ξ),
          ← norm_star (((𝓕 u : Lp ℂ 2 volume) : ℝ → ℂ) ξ), eNorm_norm, ← eNorm_mul, hξ', eNorm_zero]
    have hdouble :
        ∫⁻ ξ in s, ‖fu ξ‖ₑ * (∫⁻ a in Set.Ioi (0 : ℝ), ‖fw (a * ξ)‖ₑ) = 0 := by
      have hswap := lintegral_lintegral_swap (μ := volume.restrict (Set.Ioi (0 : ℝ)))
        (ν := volume.restrict s) (f := fun a ξ ↦ ‖fu ξ‖ₑ * ‖fw (a * ξ)‖ₑ)
        ((hfu_meas.comp measurable_snd).eNorm.mul
          ((hfw_meas.comp (measurable_fst.mul measurable_snd)).eNorm)).aemeasurable
      have hLHS : (∫⁻ a in Set.Ioi (0 : ℝ), ∫⁻ ξ in s, ‖fu ξ‖ₑ * ‖fw (a * ξ)‖ₑ) = 0 := by
        have hcongr := lintegral_congr_ae
          (ae_restrict_of_forall_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi fun a ha ↦
            hlin_zero a ha)
        rw [hcongr, lintegral_zero]
      have hR : (∫⁻ ξ in s, ∫⁻ a in Set.Ioi (0 : ℝ), ‖fu ξ‖ₑ * ‖fw (a * ξ)‖ₑ) = 0 :=
        hswap.symm.trans hLHS
      rw [← hR]
      refine lintegral_congr_ae (ae_restrict_of_forall_mem hs_meas fun ξ _ ↦ ?_)
      dsimp only
      exact (lintegral_const_mul (‖fu ξ‖ₑ) (hfw_meas.comp (measurable_mul_const ξ)).eNorm).symm
    have hfw_pos : 0 < ∫⁻ η in s, ‖fw η‖ₑ := by
      rw [pos_iff_ne_zero]
      intro h0
      have hfw_s : fw =ᵐ[volume.restrict s] 0 := by
        have hnz := (lintegral_eq_zero_iff' hfw_meas.eNorm.aemeasurable.restrict).mp h0
        exact hnz.mono fun η hη ↦ by simpa using hη
      have hfw_ind : ((𝓕 w : Lp ℂ 2 volume) : ℝ → ℂ) =ᵐ[volume] s.indicator fw := by
        have hfwH := fourier_eq_indicator_of_mem_hardy s sym hsym ((hH w).mp hwH)
        filter_upwards [hfwH, hfw_ae] with ξ h1 h2
        rw [h1]
        by_cases hξ : ξ ∈ s <;> simp [hξ, h2]
      have hfw_s' : ∀ᵐ η ∂volume, η ∈ s → fw η = 0 :=
        (ae_restrict_iff' hs_meas).mp hfw_s
      have hfw_zero : ((𝓕 w : Lp ℂ 2 volume) : ℝ → ℂ) =ᵐ[volume] 0 := by
        filter_upwards [hfw_ind, hfw_s'] with ξ h1 h2
        by_cases hξ : ξ ∈ s
        · simp [h1, hξ, h2 hξ]
        · simp [h1, hξ]
      have hFw0 : 𝓕 w = 0 := Lp.ext (hfw_zero.trans (Lp.coeFn_zero ℂ 2 volume).symm)
      exact hw0 ((Lp.fourierTransformₗᵢ ℝ ℂ).injective (hFw0.trans (map_zero _).symm))
    have hinner_pos : ∀ ξ ∈ s,
        0 < ∫⁻ a in Set.Ioi (0 : ℝ), ‖fw (a * ξ)‖ₑ := by
      intro ξ hξ
      let F : ℝ → ℝ≥0∞ := s.indicator (fun η ↦ ‖fw η‖ₑ)
      have hind_eq : ∫⁻ a in Set.Ioi (0 : ℝ), ‖fw (a * ξ)‖ₑ = ∫⁻ a : ℝ, F (a * ξ) := by
        rw [← lintegral_indicator measurableSet_Ioi]
        refine lintegral_congr fun a ↦ ?_
        dsimp only [F]
        by_cases ha : 0 < a
        · rw [Set.indicator_of_mem ha, Set.indicator_of_mem ((hs_mul ξ hξ a).mpr ha)]
        · rw [Set.indicator_of_notMem ha,
            Set.indicator_of_notMem (mt (hs_mul ξ hξ a).mp ha)]
      have hcov : ∫⁻ a : ℝ, F (a * ξ) = ENNReal.ofReal |ξ|⁻¹ * ∫⁻ η : ℝ, F η := by
        have hmap : Measure.map (fun a : ℝ ↦ a * ξ) (volume : Measure ℝ) =
            ENNReal.ofReal |ξ|⁻¹ • (volume : Measure ℝ) := by
          have := Measure.map_addHaar_smul (volume : Measure ℝ) (hs_nz ξ hξ)
          simpa [smul_eq_mul, mul_comm] using this
        have hmeas_F : Measurable F := hfw_meas.eNorm.indicator hs_meas
        rw [← lintegral_map hmeas_F (measurable_mul_const ξ), hmap, lintegral_smul_measure,
          smul_eq_mul]
      have hF_eq : ∫⁻ η : ℝ, F η = ∫⁻ η in s, ‖fw η‖ₑ := lintegral_indicator hs_meas _
      rw [hind_eq, hcov, hF_eq]
      exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (inv_pos.mpr (abs_pos.mpr (hs_nz ξ hξ)))).ne'
        hfw_pos.ne'
    have hfu_s : ∀ᵐ ξ ∂(volume.restrict s), ‖fu ξ‖ₑ = 0 := by
      have hmeas_prod : AEMeasurable (fun ξ : ℝ ↦
          ‖fu ξ‖ₑ * ∫⁻ a in Set.Ioi (0 : ℝ), ‖fw (a * ξ)‖ₑ) (volume.restrict s) := by
        refine AEMeasurable.restrict (AEMeasurable.mul hfu_meas.eNorm.aemeasurable ?_)
        exact AEMeasurable.lintegral_prod_right'
          (μ := volume) (ν := volume.restrict (Set.Ioi (0 : ℝ)))
          ((hfw_meas.comp (measurable_snd.mul measurable_fst)).eNorm.aemeasurable)
      have hnz := (lintegral_eq_zero_iff' hmeas_prod).mp hdouble
      filter_upwards [hnz, ae_restrict_mem hs_meas] with ξ hξ hmem
      rcases mul_eq_zero.mp hξ with h0 | h0
      · exact h0
      · exact absurd h0 (hinner_pos ξ hmem).ne'
    have hfu_ind : ((𝓕 u : Lp ℂ 2 volume) : ℝ → ℂ) =ᵐ[volume] s.indicator fu := by
      have hfuH := fourier_eq_indicator_of_mem_hardy s sym hsym ((hH u).mp huH)
      filter_upwards [hfuH, hfu_ae] with ξ h1 h2
      rw [h1]
      by_cases hξ : ξ ∈ s <;> simp [hξ, h2]
    have hfu_s' : ∀ᵐ ξ ∂volume, ξ ∈ s → fu ξ = 0 := by
      have h1 : ∀ᵐ ξ ∂volume, ξ ∈ s → ‖fu ξ‖ₑ = 0 :=
        (ae_restrict_iff' hs_meas).mp hfu_s
      exact h1.mono fun ξ hξ hmem ↦ eNorm_eq_zero.mp (hξ hmem)
    have hfu_zero : ((𝓕 u : Lp ℂ 2 volume) : ℝ → ℂ) =ᵐ[volume] 0 := by
      filter_upwards [hfu_ind, hfu_s'] with ξ h1 h2
      by_cases hξ : ξ ∈ s
      · simp [h1, hξ, h2 hξ]
      · simp [h1, hξ]
    have hFu0 : 𝓕 u = 0 := Lp.ext (hfu_zero.trans (Lp.coeFn_zero ℂ 2 volume).symm)
    exact (Lp.fourierTransformₗᵢ ℝ ℂ).injective (hFu0.trans (map_zero _).symm)
  have hdec : x = (W.starProjection x : Lp ℂ 2 volume) +
      ((Wᗮ).starProjection x : Lp ℂ 2 volume) :=
    (W.starProjection_add_starProjection_orthogonal x).symm
  have hperp0 : ((Wᗮ).starProjection x : Lp ℂ 2 volume) = 0 := hortho _ ⟨Submodule.coe_mem _, by
    rw [eq_sub_of_add_eq' (W.starProjection_add_starProjection_orthogonal x)]
    exact H.sub_mem hx (hW_sub (Submodule.coe_mem _))⟩
  rw [hperp0, add_zero] at hdec
  rw [hdec]
  exact Submodule.coe_mem _

/-- **Example 7 (Irreducibility of `affineLpRep 2` on `H²₊`)**: every closed
`affineLpRep 2`-invariant subspace `W ≤ H²₊` is either `⊥` or `H²₊`. -/
theorem hardyPlusSubspace_irreducible (W : Submodule ℂ (Lp ℂ 2 (volume : Measure ℝ)))
    [CompleteSpace W] (hW_sub : W ≤ hardyPlusSubspace)
    (hW_inv : ∀ g : Aff, ∀ w ∈ W, affineLpRep 2 g w ∈ W) :
    W = ⊥ ∨ W = hardyPlusSubspace :=
  hardyHalfLine_irreducible (Set.Ioi 0) measurableSet_Ioi
    (fun _ h ↦ ne_of_gt h)
    (fun _ hξ a ↦ by simpa [mul_comm] using mul_pos_iff_of_pos_right hξ)
    hardyPlusSymbol memLp_hardyPlusSymbolFun.coeFn_toLp
    hardyPlusSubspace mem_hardyPlusSubspace_iff W hW_sub hW_inv

/-- **Example 7 (Irreducibility of `affineLpRep 2` on `H²₋`)**: every closed
`affineLpRep 2`-invariant subspace `W ≤ H²₋` is either `⊥` or `H²₋`. -/
theorem hardyMinusSubspace_irreducible (W : Submodule ℂ (Lp ℂ 2 (volume : Measure ℝ)))
    [CompleteSpace W] (hW_sub : W ≤ hardyMinusSubspace)
    (hW_inv : ∀ g : Aff, ∀ w ∈ W, affineLpRep 2 g w ∈ W) :
    W = ⊥ ∨ W = hardyMinusSubspace :=
  hardyHalfLine_irreducible (Set.Iio 0) measurableSet_Iio
    (fun _ h ↦ ne_of_lt h)
    (fun _ hξ a ↦ by
      constructor
      · intro ha
        rcases mul_neg_iff.mp ha with h1 | h2
        · exact h1.1
        · exact absurd h2.2 hξ.not_gt
      · intro ha; exact mul_neg_of_pos_of_neg ha hξ)
    hardyMinusSymbol memLp_hardyMinusSymbolFun.coeFn_toLp
    hardyMinusSubspace mem_hardyMinusSubspace_iff W hW_sub hW_inv

/-- The positive-frequency Hardy projection `P₊` coincides with the canonical Paley–Wiener
orthogonal projection onto `(0, ∞)`. -/
@[simp]
theorem hardyPlusProj_eq_paleyWienerProj :
    hardyPlusProj = MeasureTheory.Lp.paleyWienerProj (Set.Ioi (0 : ℝ)) := by
  refine ContinuousLinearMap.ext fun f ↦ (Lp.fourierTransformₗᵢ ℝ ℂ).injective ?_
  change 𝓕 (hardyPlusProj f) = 𝓕 (MeasureTheory.Lp.paleyWienerProj (Set.Ioi (0 : ℝ)) f)
  rw [hardyPlusProj_def, Lp.fourier_fourierMultiplierCLM]
  apply Lp.ext
  filter_upwards [Lp.coeFn_lpSMul (r := 2) hardyPlusSymbol (𝓕 f),
    memLp_hardyPlusSymbolFun.coeFn_toLp,
    MeasureTheory.Lp.coeFn_fourier_paleyWienerProj measurableSet_Ioi f] with ξ h1 h2 h3
  rw [h1, Pi.smul_apply', smul_eq_mul, hardyPlusSymbol_def, h2, h3, hardyPlusSymbolFun_apply]
  by_cases hξ : 0 < ξ <;> simp [hξ]

/-- The negative-frequency Hardy projection `P₋` coincides with the canonical Paley–Wiener
orthogonal projection onto `(-∞, 0)`. -/
@[simp]
theorem hardyMinusProj_eq_paleyWienerProj :
    hardyMinusProj = MeasureTheory.Lp.paleyWienerProj (Set.Iio (0 : ℝ)) := by
  refine ContinuousLinearMap.ext fun f ↦ (Lp.fourierTransformₗᵢ ℝ ℂ).injective ?_
  change 𝓕 (hardyMinusProj f) = 𝓕 (MeasureTheory.Lp.paleyWienerProj (Set.Iio (0 : ℝ)) f)
  rw [hardyMinusProj_def, Lp.fourier_fourierMultiplierCLM]
  apply Lp.ext
  filter_upwards [Lp.coeFn_lpSMul (r := 2) hardyMinusSymbol (𝓕 f),
    memLp_hardyMinusSymbolFun.coeFn_toLp,
    MeasureTheory.Lp.coeFn_fourier_paleyWienerProj measurableSet_Iio f] with ξ h1 h2 h3
  rw [h1, Pi.smul_apply', smul_eq_mul, hardyMinusSymbol_def, h2, h3, hardyMinusSymbolFun_apply]
  by_cases hξ : ξ < 0 <;> simp [hξ]

/-- The positive-frequency Hardy subspace `H²₊` coincides with the canonical Paley–Wiener
submodule `PW((0, ∞))`. -/
@[simp]
theorem hardyPlusSubspace_eq_paleyWienerSubmodule :
    hardyPlusSubspace = MeasureTheory.Lp.paleyWienerSubmodule (Set.Ioi (0 : ℝ)) := by
  ext f
  rw [mem_hardyPlusSubspace_iff, hardyPlusProj_eq_paleyWienerProj,
    MeasureTheory.Lp.paleyWienerProj_eq_self_iff, MeasureTheory.Lp.mem_paleyWienerSubmodule]

/-- The negative-frequency Hardy subspace `H²₋` coincides with the canonical Paley–Wiener
submodule `PW((-∞, 0))`. -/
@[simp]
theorem hardyMinusSubspace_eq_paleyWienerSubmodule :
    hardyMinusSubspace = MeasureTheory.Lp.paleyWienerSubmodule (Set.Iio (0 : ℝ)) := by
  ext f
  rw [mem_hardyMinusSubspace_iff, hardyMinusProj_eq_paleyWienerProj,
    MeasureTheory.Lp.paleyWienerProj_eq_self_iff, MeasureTheory.Lp.mem_paleyWienerSubmodule]

end HardySplitting

end Papers.arxiv_1011_3947
