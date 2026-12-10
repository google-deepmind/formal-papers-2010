module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vladimir V. Kisil, "Covariant Transform", arXiv:1011.3947v2, https://arxiv.org/abs/1011.3947v2
(published in J. Phys.: Conf. Ser. 284 (2011), 012038, DOI: 10.1088/1742-6596/284/1/012038).
Original paper copyright (c) 2010 Vladimir V. Kisil, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties
(see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import PaperLib.Analysis.HarmonicAnalysis.CalderonZygmund
public import Papers.arxiv_1011_3947.AffineGroup
public import Papers.arxiv_1011_3947.Core
public import TauCeti.Analysis.Fourier.L2Multiplier
public import TauCeti.MeasureTheory.Integral.MaximalFunction

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.Fourier.LpSpace

/-!
# Littlewood–Paley Projectors, Hardy Maximal Function, and Affine Lie Algebra

This module formalizes Examples 11, 12 (Eq. (9), `covariant-transfrom.tex:357-387`), and the Lie
algebra / derived representation part of Example 25 from Vladimir V. Kisil, *Covariant Transform*
(`arXiv:1011.3947v2`), using standard Lean axioms only.

## Main declarations

* `Papers.«arxiv-1011.3947».littlewoodPaleyBand`,
  `Papers.«arxiv-1011.3947».littlewoodPaleyProj`,
  `Papers.«arxiv-1011.3947».hilbertTransformLp`,
  `Papers.«arxiv-1011.3947».modulateLp`,
  `Papers.«arxiv-1011.3947».intervalProjLp`,
  `Papers.«arxiv-1011.3947».littlewoodPaleyProjLp`: the Littlewood–Paley Fourier projector
  on `[-2, -1] ∪ [1, 2]` on `L²(ℝ)` and as a bounded `ℂ`-linear idempotent operator on `Lᵖ(ℝ)` for
  all `1 < p < ∞` (built from Calderón–Zygmund `Lᵖ` extension of the Hilbert transform and
  frequency modulation), agreement on `L² ∩ Lᵖ`, continuity of the covariant transform
  `Lᵖ(ℝ) → C(Aff, Lᵖ(ℝ))`, left-regular intertwining, and frequency-band dilation conjugation.
* `Papers.«arxiv-1011.3947».hardyMaxFiducial`,
  `Papers.«arxiv-1011.3947».hardyMaximalTransform`,
  `Papers.«arxiv-1011.3947».shiftInvariantNorm`: the nonlinear positively homogeneous
  fiducial functional `(1/2) ∫_{-1}^1 ‖f‖`, eq. (9), identification and exact intertwining of
  `hardyMaximalTransform` with `TauCeti.maximalFunction volume` for all `1 ≤ p ≤ ∞`, and the
  translation-invariant norm `shiftInvariantNorm`.
* `Papers.«arxiv-1011.3947».affSubgroupA`,
  `Papers.«arxiv-1011.3947».affSubgroupN`,
  `Papers.«arxiv-1011.3947».leftInvariantDerivA`,
  `Papers.«arxiv-1011.3947».leftInvariantDerivN`: one-parameter subgroups of `Aff`,
  left-invariant derivatives, the derived representation of `affineActionFn 1`, and the null
  equation `(dρ_A + i dρ_N) ((x + i)⁻¹) = 0`.

## Source correspondence

* Example 11 (lines 345–356): `littlewoodPaleyBand`, `littlewoodPaleyProj`,
  `continuous_covariantTransformRep_littlewoodPaley`, `affineLpRep_conj_littlewoodPaleyProj`,
  `hilbertTransformLp`, `modulateLp`, `littlewoodPaleyProjLp`, `littlewoodPaleyProjLp_idemp`,
  `continuous_covariantTransformRep_littlewoodPaleyLp`,
  `covariantTransformRep_littlewoodPaleyLp_intertwines`, `affineLpRep_conj_littlewoodPaleyProjLp`.
* Example 12 (Eq. (9), `covariant-transfrom.tex:357-387`): `hardyMaxFiducial`,
  `covariantTransform_hardyMaxFiducial_eq`, `hardyMaximalTransform`, `shiftInvariantNorm`.
* Example 25 (lines 628–642): `affSubgroupA`, `affSubgroupN`, `leftInvariantDerivA`,
  `leftInvariantDerivN`, `derivedActionA_affineActionFn_one`, `derivedActionN_affineActionFn_one`.
-/

public section

namespace Papers.arxiv_1011_3947

open MeasureTheory Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate InnerProductSpace FourierTransform SchwartzMap

/-! ### Example 11: Littlewood–Paley Projector `P_χ` -/

section LittlewoodPaley

/-- The dyadic Littlewood–Paley frequency band `[-2, -1] ∪ [1, 2]`. -/
def littlewoodPaleyBand : Set ℝ := Set.Icc (-2 : ℝ) (-1) ∪ Set.Icc (1 : ℝ) 2

theorem littlewoodPaleyBand_def :
    littlewoodPaleyBand = Set.Icc (-2 : ℝ) (-1) ∪ Set.Icc (1 : ℝ) 2 := by rfl

@[simp, grind =]
theorem mem_littlewoodPaleyBand {ξ : ℝ} :
    ξ ∈ littlewoodPaleyBand ↔ (-2 ≤ ξ ∧ ξ ≤ -1) ∨ (1 ≤ ξ ∧ ξ ≤ 2) := Iff.rfl

theorem measurableSet_littlewoodPaleyBand : MeasurableSet littlewoodPaleyBand :=
  measurableSet_Icc.union measurableSet_Icc

/-- The scaled dyadic band `[-2a, -a] ∪ [a, 2a]`. -/
def littlewoodPaleyScaledBand (a : ℝ) : Set ℝ := Set.Icc (-2 * a) (-a) ∪ Set.Icc a (2 * a)

theorem littlewoodPaleyScaledBand_def (a : ℝ) :
    littlewoodPaleyScaledBand a = Set.Icc (-2 * a) (-a) ∪ Set.Icc a (2 * a) := by rfl

@[simp, grind =]
theorem mem_littlewoodPaleyScaledBand {a ξ : ℝ} :
    ξ ∈ littlewoodPaleyScaledBand a ↔ (-2 * a ≤ ξ ∧ ξ ≤ -a) ∨ (a ≤ ξ ∧ ξ ≤ 2 * a) := Iff.rfl

theorem mem_littlewoodPaleyBand_mul_iff {a : ℝ} (ha : 0 < a) (ξ : ℝ) :
    a * ξ ∈ littlewoodPaleyBand ↔ ξ ∈ littlewoodPaleyScaledBand a⁻¹ := by
  simp only [mem_littlewoodPaleyBand, mem_littlewoodPaleyScaledBand]
  refine ⟨?_, ?_⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨by linarith [(div_le_iff₀' ha).mpr h1, show (-2) / a = -2 * a⁻¹ by ring],
        by linarith [(le_div_iff₀' ha).mpr h2, show (-1) / a = -a⁻¹ by ring]⟩
    · exact Or.inr ⟨by linarith [(div_le_iff₀' ha).mpr h1, one_div a],
        by linarith [(le_div_iff₀' ha).mpr h2, show 2 / a = 2 * a⁻¹ by ring]⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨by nlinarith [mul_inv_cancel₀ ha.ne'], by nlinarith [mul_inv_cancel₀ ha.ne']⟩
    · exact Or.inr ⟨by nlinarith [mul_inv_cancel₀ ha.ne'], by nlinarith [mul_inv_cancel₀ ha.ne']⟩

/-- Characteristic function `χ = 1_{[-2, -1] ∪ [1, 2]}` as a pointwise symbol `ℝ → ℂ`. -/
noncomputable def littlewoodPaleySymbolFun : ℝ → ℂ :=
  littlewoodPaleyBand.indicator (fun _ ↦ 1)

theorem littlewoodPaleySymbolFun_def :
    littlewoodPaleySymbolFun = littlewoodPaleyBand.indicator (fun _ ↦ 1) := by rfl

@[simp, grind =]
theorem littlewoodPaleySymbolFun_apply (ξ : ℝ) :
    littlewoodPaleySymbolFun ξ = littlewoodPaleyBand.indicator (fun _ ↦ (1 : ℂ)) ξ := by rfl

theorem memLp_littlewoodPaleySymbolFun :
    MemLp littlewoodPaleySymbolFun ∞ (volume : Measure ℝ) :=
  memLp_top_of_bound (aestronglyMeasurable_const.indicator measurableSet_littlewoodPaleyBand) 1
    (Eventually.of_forall fun ξ ↦ by
      by_cases hξ : ξ ∈ littlewoodPaleyBand <;> simp [littlewoodPaleySymbolFun, hξ])

/-- The Littlewood–Paley symbol in `L^∞(ℝ)`. -/
noncomputable def littlewoodPaleySymbol : Lp ℂ ∞ (volume : Measure ℝ) :=
  memLp_littlewoodPaleySymbolFun.toLp littlewoodPaleySymbolFun

theorem littlewoodPaleySymbol_def :
    littlewoodPaleySymbol = memLp_littlewoodPaleySymbolFun.toLp littlewoodPaleySymbolFun := by rfl

/-- The Littlewood–Paley `L²` Fourier projector `P_χ` with symbol `χ = 1_{[-2, -1] ∪ [1, 2]}`. -/
noncomputable def littlewoodPaleyProj :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  Lp.fourierMultiplierCLM ℂ littlewoodPaleySymbol

theorem littlewoodPaleyProj_def :
    littlewoodPaleyProj = Lp.fourierMultiplierCLM ℂ littlewoodPaleySymbol := by rfl

/-- `P_χ` is idempotent: `P_χ ∘ P_χ = P_χ`. -/
theorem littlewoodPaleyProj_idemp :
    littlewoodPaleyProj ∘L littlewoodPaleyProj = littlewoodPaleyProj := by
  rw [littlewoodPaleyProj_def, Lp.fourierMultiplierCLM_compL_fourierMultiplierCLM]
  congr 1; apply Lp.ext
  filter_upwards [Lp.coeFn_lpSMul (r := ∞) littlewoodPaleySymbol littlewoodPaleySymbol,
    memLp_littlewoodPaleySymbolFun.coeFn_toLp] with ξ h1 h2
  rw [h1, Pi.smul_apply', smul_eq_mul, littlewoodPaleySymbol_def, h2,
    littlewoodPaleySymbolFun_apply]
  by_cases hξ : ξ ∈ littlewoodPaleyBand <;> simp [hξ]

/-- `P_χ` is self-adjoint on `L²(ℝ)`. -/
theorem littlewoodPaleyProj_adjoint :
    ContinuousLinearMap.adjoint littlewoodPaleyProj = littlewoodPaleyProj := by
  rw [littlewoodPaleyProj_def, Lp.adjoint_fourierMultiplierCLM]; congr 1; apply Lp.ext
  filter_upwards [Lp.coeFn_star littlewoodPaleySymbol,
    memLp_littlewoodPaleySymbolFun.coeFn_toLp] with ξ h1 h2
  rw [h1, Pi.star_apply, littlewoodPaleySymbol_def, h2, littlewoodPaleySymbolFun_apply]
  by_cases hξ : ξ ∈ littlewoodPaleyBand <;> simp [hξ]

/-- Contraction bound `‖P_χ f‖ ≤ ‖f‖`. -/
theorem littlewoodPaleyProj_norm_le (f : Lp ℂ 2 (volume : Measure ℝ)) :
    ‖littlewoodPaleyProj f‖ ≤ ‖f‖ := by
  rw [littlewoodPaleyProj_def]
  have hm : ‖littlewoodPaleySymbol‖ ≤ 1 := by
    rw [littlewoodPaleySymbol_def, Lp.norm_toLp, eLpNorm_exponent_top]
    · refine ENNReal.toReal_le_of_le_ofReal zero_le_one
        (eLpNormEssSup_le_of_ae_bound (Eventually.of_forall fun ξ ↦ ?_))
      by_cases hξ : ξ ∈ littlewoodPaleyBand <;> simp [littlewoodPaleySymbolFun, hξ]
    · exact memLp_littlewoodPaleySymbolFun.aestronglyMeasurable
  exact (Lp.norm_fourierMultiplierCLM_apply_le littlewoodPaleySymbol f).trans
    (mul_le_of_le_one_left (norm_nonneg f) hm)

/-- Continuity of the Littlewood–Paley covariant transform `g ↦ P_χ (ρ₂(g⁻¹) f)` in `g : Aff`. -/
theorem continuous_covariantTransformRep_littlewoodPaley (f : Lp ℂ 2 (volume : Measure ℝ)) :
    Continuous (covariantTransformRep (affineLpRep 2) littlewoodPaleyProj f) := by
  rw [covariantTransformRep_def]
  exact littlewoodPaleyProj.continuous.comp
    ((continuous_affineLpRep_apply ENNReal.ofNat_ne_top f).comp continuous_inv)

/-- Intertwining of the Littlewood–Paley covariant transform with `leftRegularAction`. -/
theorem covariantTransformRep_littlewoodPaley_intertwines (g : Aff)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    covariantTransformRep (affineLpRep 2) littlewoodPaleyProj (affineLpRep 2 g f) =
      leftRegularAction g (covariantTransformRep (affineLpRep 2) littlewoodPaleyProj f) :=
  covariantTransformRep_intertwines (affineLpRep 2) littlewoodPaleyProj g f

/-- Fourier side formula for the Littlewood–Paley covariant transform at `g : Aff`. -/
theorem fourier_covariantTransformRep_littlewoodPaley (f : Lp ℂ 2 (volume : Measure ℝ))
    (g : Aff) :
    ((𝓕 (covariantTransformRep (affineLpRep 2) littlewoodPaleyProj f g) :
        Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume]
      fun ξ ↦ littlewoodPaleySymbolFun ξ *
        (((g.a ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * cexp (2 * Real.pi * I * (g.b / g.a) * ξ) *
          ((𝓕 f : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) (ξ / g.a)) := by
  rw [covariantTransformRep_apply, littlewoodPaleyProj_def, Lp.fourier_fourierMultiplierCLM]
  filter_upwards [Lp.coeFn_lpSMul (r := 2) littlewoodPaleySymbol (𝓕 (affineLpRep 2 g⁻¹ f)),
    memLp_littlewoodPaleySymbolFun.coeFn_toLp, fourier_affineLpRep g⁻¹ f] with ξ h1 h2 h3
  rw [h1, Pi.smul_apply', smul_eq_mul, littlewoodPaleySymbol_def, h2, h3]
  have hrpow : (g⁻¹.a ^ (1 / 2 : ℝ) : ℝ) = g.a ^ (-(1 / 2 : ℝ)) := by
    rw [Aff.a_inv, Real.inv_rpow g.a_pos.le, ← Real.rpow_neg g.a_pos.le]
  rw [hrpow, Aff.a_inv, Aff.b_inv]
  congr 2
  · congr 2; push_cast; ring
  · rw [inv_mul_eq_div]

lemma memLp_littlewoodPaleyDilate (a : ℝ) :
    MemLp (fun ξ : ℝ ↦ littlewoodPaleySymbolFun (a * ξ)) ∞ (volume : Measure ℝ) :=
  memLp_top_of_bound (((measurable_const.indicator measurableSet_littlewoodPaleyBand).comp
    (measurable_const_mul a)).aestronglyMeasurable) 1
    (Eventually.of_forall fun ξ ↦ by
      by_cases hξ : a * ξ ∈ littlewoodPaleyBand <;> simp [littlewoodPaleySymbolFun, hξ])

/-- Conjugating `P_χ` by `affineLpRep 2 g` gives the Fourier multiplier with symbol
`ξ ↦ χ(a ξ)`, supported on the scaled frequency band `±[a⁻¹, 2 a⁻¹]` (i.e. `±[a', 2a']` for
`a' = a⁻¹`). -/
theorem affineLpRep_conj_littlewoodPaleyProj (f : Lp ℂ 2 (volume : Measure ℝ)) (g : Aff) :
    affineLpRep 2 g (covariantTransformRep (affineLpRep 2) littlewoodPaleyProj f g) =
      Lp.fourierMultiplierCLM ℂ
        ((memLp_littlewoodPaleyDilate g.a).toLp (fun ξ ↦ littlewoodPaleySymbolFun (g.a * ξ)))
        f := by
  let m : Lp ℂ ∞ (volume : Measure ℝ) :=
    (memLp_littlewoodPaleyDilate g.a).toLp (fun ξ ↦ littlewoodPaleySymbolFun (g.a * ξ))
  have hm_eq : 𝓕 (affineLpRep 2 g (covariantTransformRep (affineLpRep 2) littlewoodPaleyProj f g)) =
      (m • 𝓕 f : Lp ℂ 2 (volume : Measure ℝ)) := by
    apply Lp.ext
    have hqmp : QuasiMeasurePreserving (fun ξ : ℝ ↦ g.a * ξ) volume volume := by
      refine ⟨(measurable_const_mul g.a).aemeasurable, ?_⟩
      have hmap : Measure.map (fun ξ : ℝ ↦ g.a * ξ) (volume : Measure ℝ) =
          ENNReal.ofReal g.a⁻¹ • (volume : Measure ℝ) := by
        simpa [smul_eq_mul, abs_of_pos (inv_pos.mpr g.a_pos)] using
          Measure.map_addHaar_smul (volume : Measure ℝ) g.a_ne_zero
      exact hmap ▸ Measure.smul_absolutelyContinuous
    filter_upwards [
      fourier_affineLpRep g (covariantTransformRep (affineLpRep 2) littlewoodPaleyProj f g),
      hqmp.ae_eq_comp (fourier_covariantTransformRep_littlewoodPaley f g),
      Lp.coeFn_lpSMul (r := 2) m (𝓕 f),
      (memLp_littlewoodPaleyDilate g.a).coeFn_toLp] with ξ h1 h2 h3 h4
    dsimp only [Function.comp_def] at h2
    rw [h1, h2, h3, Pi.smul_apply', smul_eq_mul, h4, mul_div_cancel_left₀ ξ g.a_ne_zero]
    have hrpow : ((g.a ^ (1 / 2 : ℝ) : ℝ) : ℂ) * ((g.a ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) = 1 := by
      rw [← ofReal_mul, ← Real.rpow_add g.a_pos]; norm_num
    have hexp : cexp (-2 * Real.pi * I * g.b * ξ) *
        cexp (2 * Real.pi * I * (g.b / g.a) * (g.a * ξ)) = 1 := by
      rw [← Complex.exp_add, show (-2 * Real.pi * I * (g.b : ℂ) * (ξ : ℂ)) +
        (2 * Real.pi * I * ((g.b : ℂ) / (g.a : ℂ)) * ((g.a : ℂ) * (ξ : ℂ))) = 0 by
        field_simp [ofReal_ne_zero.mpr g.a_ne_zero]; ring, Complex.exp_zero]
    calc ((g.a ^ (1 / 2 : ℝ) : ℝ) : ℂ) * cexp (-2 * Real.pi * I * g.b * ξ) *
          (littlewoodPaleySymbolFun (g.a * ξ) * (((g.a ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
            cexp (2 * Real.pi * I * (g.b / g.a) * ↑(g.a * ξ)) *
            ((𝓕 f : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ))
        = littlewoodPaleySymbolFun (g.a * ξ) *
            (((g.a ^ (1 / 2 : ℝ) : ℝ) : ℂ) * ((g.a ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) *
            (cexp (-2 * Real.pi * I * g.b * ξ) *
              cexp (2 * Real.pi * I * (g.b / g.a) * (g.a * ξ))) *
            ((𝓕 f : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ := by push_cast; ring
      _ = littlewoodPaleySymbolFun (g.a * ξ) *
            ((𝓕 f : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ := by rw [hrpow, hexp, mul_one, mul_one]
  exact (Lp.fourierTransformₗᵢ ℝ ℂ).injective
    (hm_eq.trans (Lp.fourier_fourierMultiplierCLM m f).symm)

/-! #### `Lᵖ(ℝ)` Littlewood–Paley Projector (`1 < p < ∞`) -/

private lemma clm_lp_ext_of_schwartz {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    {T₁ T₂ : Lp ℂ p (volume : Measure ℝ) →L[ℂ] Lp ℂ p (volume : Measure ℝ)}
    (h : ∀ φ : 𝓢(ℝ, ℂ), T₁ (φ.toLp p volume) = T₂ (φ.toLp p volume)) : T₁ = T₂ :=
  ContinuousLinearMap.ext fun f ↦ DenseRange.induction_on
    (SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℂ) (p := p) (μ := volume) hp_top) f
    (isClosed_eq T₁.continuous T₂.continuous) fun φ ↦ by
      simpa only [SchwartzMap.toLpCLM_apply] using h φ

private lemma schwartz_toLp_two_memLp (p : ℝ≥0∞) (φ : 𝓢(ℝ, ℂ)) :
    MemLp (φ.toLp 2 volume : Lp ℂ 2 (volume : Measure ℝ)) p (volume : Measure ℝ) :=
  (φ.memLp p (μ := volume)).ae_eq (φ.coeFn_toLp 2 volume).symm

private lemma schwartz_toLp_two_toLp_eq (p : ℝ≥0∞) (φ : 𝓢(ℝ, ℂ)) :
    (schwartz_toLp_two_memLp p φ).toLp (φ.toLp 2 volume) = φ.toLp p volume :=
  Lp.ext <| (schwartz_toLp_two_memLp p φ).coeFn_toLp.trans
    ((φ.coeFn_toLp 2 volume).trans (φ.coeFn_toLp p volume).symm)

private def AgreesOnL2InterLp (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (Tp : Lp ℂ p (volume : Measure ℝ) →L[ℂ] Lp ℂ p (volume : Measure ℝ))
    (T2 : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) : Prop :=
  ∀ (f : Lp ℂ 2 (volume : Measure ℝ)) (hf : MemLp f p (volume : Measure ℝ)),
    (Tp (hf.toLp f) : ℝ → ℂ) =ᵐ[volume] T2 f

private lemma agreesOnL2InterLp_add {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Tp Sp : Lp ℂ p (volume : Measure ℝ) →L[ℂ] Lp ℂ p (volume : Measure ℝ)}
    {T2 S2 : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)}
    (hT : AgreesOnL2InterLp p Tp T2) (hS : AgreesOnL2InterLp p Sp S2) :
    AgreesOnL2InterLp p (Tp + Sp) (T2 + S2) := fun f hf ↦ by
  filter_upwards [Lp.coeFn_add (Tp (hf.toLp f)) (Sp (hf.toLp f)), hT f hf, hS f hf,
    Lp.coeFn_add (T2 f) (S2 f)] with x hx₁ hTx hSx hx₂
  simp only [add_apply] at hx₁ hx₂ ⊢; rw [hx₁, Pi.add_apply, hTx, hSx, ← Pi.add_apply, ← hx₂]

private lemma agreesOnL2InterLp_smul_sub {p : ℝ≥0∞} [Fact (1 ≤ p)] (c : ℂ)
    {Tp Sp : Lp ℂ p (volume : Measure ℝ) →L[ℂ] Lp ℂ p (volume : Measure ℝ)}
    {T2 S2 : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)}
    (hT : AgreesOnL2InterLp p Tp T2) (hS : AgreesOnL2InterLp p Sp S2) :
    AgreesOnL2InterLp p (c • (Tp - Sp)) (c • (T2 - S2)) := fun f hf ↦ by
  let up := Tp (hf.toLp f); let vp := Sp (hf.toLp f)
  filter_upwards [Lp.coeFn_smul c (up - vp), Lp.coeFn_sub up vp, hT f hf, hS f hf,
    Lp.coeFn_smul c (T2 f - S2 f), Lp.coeFn_sub (T2 f) (S2 f)] with x hs₁ hd₁ hTx hSx hs₂ hd₂
  simp only [smul_apply, sub_apply] at hs₁ hd₁ hs₂ hd₂ ⊢
  rw [hs₁, Pi.smul_apply, hd₁, Pi.sub_apply, hTx, hSx, ← Pi.sub_apply, ← hd₂,
    ← Pi.smul_apply, ← hs₂]

private lemma agreesOnL2InterLp_comp {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Tp Sp : Lp ℂ p (volume : Measure ℝ) →L[ℂ] Lp ℂ p (volume : Measure ℝ)}
    {T2 S2 : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)}
    (hT : AgreesOnL2InterLp p Tp T2) (hS : AgreesOnL2InterLp p Sp S2) :
    AgreesOnL2InterLp p (Tp ∘L Sp) (T2 ∘L S2) := fun f hf ↦ by
  have hg : MemLp (S2 f) p volume := (Lp.memLp (Sp (hf.toLp f))).ae_eq (hS f hf)
  have htoLp : hg.toLp (S2 f) = Sp (hf.toLp f) := Lp.ext (hg.coeFn_toLp.trans (hS f hf).symm)
  simpa only [ContinuousLinearMap.comp_apply, ← htoLp] using hT (S2 f) hg

private lemma clm_eq_of_agreesOnL2InterLp {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    {Tp Sp : Lp ℂ p (volume : Measure ℝ) →L[ℂ] Lp ℂ p (volume : Measure ℝ)}
    {T2 : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)}
    (hT : AgreesOnL2InterLp p Tp T2) (hS : AgreesOnL2InterLp p Sp T2) : Tp = Sp :=
  clm_lp_ext_of_schwartz hp_top fun φ ↦ Lp.ext <| by
    rw [← schwartz_toLp_two_toLp_eq p φ]
    exact (hT _ (schwartz_toLp_two_memLp p φ)).trans (hS _ (schwartz_toLp_two_memLp p φ)).symm

private lemma real_ext_hilbert_smul {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    {S₀ : Lp ℂ p (volume : Measure ℝ) →L[ℝ] Lp ℂ p (volume : Measure ℝ)}
    (hS₀ : ∀ (f : Lp ℂ 2 (volume : Measure ℝ)) (hf : MemLp f p (volume : Measure ℝ)),
      (S₀ (hf.toLp f) : ℝ → ℂ) =ᵐ[volume] hilbertTransform f)
    (c : ℂ) (g : Lp ℂ p (volume : Measure ℝ)) : S₀ (c • g) = c • S₀ g := by
  refine DenseRange.induction_on
    (SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℂ) (p := p) (μ := volume) hp_top) g
    (isClosed_eq (S₀.continuous.comp (continuous_const_smul c))
      ((continuous_const_smul c).comp S₀.continuous)) fun φ ↦ ?_
  rw [SchwartzMap.toLpCLM_apply]
  let f₂ : Lp ℂ 2 volume := φ.toLp 2 volume
  have hf₂ := schwartz_toLp_two_memLp p φ
  have hcf₂ : MemLp (c • f₂ : Lp ℂ 2 volume) p volume :=
    (hf₂.const_smul c).ae_eq (Lp.coeFn_smul c f₂).symm
  have hto₂ : hcf₂.toLp (c • f₂) = c • φ.toLp p volume := by
    apply Lp.ext
    filter_upwards [hcf₂.coeFn_toLp, Lp.coeFn_smul c f₂, φ.coeFn_toLp 2 volume,
      Lp.coeFn_smul c (φ.toLp p volume), φ.coeFn_toLp p volume] with x h1 h2 h3 h4 h5
    rw [h1, h2, Pi.smul_apply, h3, h4, Pi.smul_apply, h5]
  apply Lp.ext
  rw [← hto₂, ← schwartz_toLp_two_toLp_eq p φ]
  have hHc : (hilbertTransform (c • f₂) : ℝ → ℂ) =ᵐ[volume] c • (hilbertTransform f₂ : ℝ → ℂ) :=
    hilbertTransform.map_smul c f₂ ▸ Lp.coeFn_smul c (hilbertTransform f₂)
  filter_upwards [hS₀ (c • f₂) hcf₂, hHc, Lp.coeFn_smul c (S₀ (hf₂.toLp f₂)), hS₀ f₂ hf₂]
    with x h1 h2 h3 h4
  rw [h1, h2, Pi.smul_apply, h3, Pi.smul_apply, h4]

/-- The `ℂ`-linear Calderón–Zygmund extension of the Hilbert transform to `Lᵖ(ℝ)` (`1 < p < ∞`). -/
noncomputable def hilbertTransformLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞) :
    Lp ℂ p (volume : Measure ℝ) →L[ℂ] Lp ℂ p (volume : Measure ℝ) :=
  let h := (exists_strongTypeExtension_hilbertTransform hp hp_top).choose_spec
  { toLinearMap :=
      { toFun := h.choose, map_add' := h.choose.map_add,
        map_smul' := fun c g ↦ by
          simp only [RingHom.id_apply]; exact real_ext_hilbert_smul hp_top h.choose_spec.2 c g }
    cont := h.choose.continuous }

/-- `hilbertTransformLp` agrees almost everywhere with `hilbertTransform` on `L²(ℝ) ∩ Lᵖ(ℝ)`. -/
theorem hilbertTransformLp_toLp_eq_hilbertTransform (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ∞) (f : Lp ℂ 2 (volume : Measure ℝ))
    (hf : MemLp f p (volume : Measure ℝ)) :
    (hilbertTransformLp p hp hp_top (hf.toLp f) : ℝ → ℂ) =ᵐ[volume] hilbertTransform f :=
  (exists_strongTypeExtension_hilbertTransform hp hp_top).choose_spec.choose_spec.2 f hf

/-- Uniqueness of `hilbertTransformLp` among bounded `ℂ`-linear operators on `Lᵖ(ℝ)` agreeing
with `hilbertTransform` on `L²(ℝ) ∩ Lᵖ(ℝ)`. -/
theorem hilbertTransformLp_unique (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞)
    (T : Lp ℂ p (volume : Measure ℝ) →L[ℂ] Lp ℂ p (volume : Measure ℝ))
    (hT : ∀ (f : Lp ℂ 2 (volume : Measure ℝ)) (hf : MemLp f p (volume : Measure ℝ)),
      (T (hf.toLp f) : ℝ → ℂ) =ᵐ[volume] hilbertTransform f) :
    T = hilbertTransformLp p hp hp_top :=
  clm_eq_of_agreesOnL2InterLp hp_top hT (hilbertTransformLp_toLp_eq_hilbertTransform p hp hp_top)

@[simp]
theorem hilbertTransformLp_two (hp : (1 : ℝ≥0∞) < 2) (hp_top : (2 : ℝ≥0∞) ≠ ∞) :
    hilbertTransformLp 2 hp hp_top = hilbertTransform :=
  (hilbertTransformLp_unique 2 hp hp_top hilbertTransform fun f hf ↦ by
    rw [show hf.toLp f = f from Lp.ext hf.coeFn_toLp]).symm

lemma memLp_modulateFun (ξ₀ : ℝ) :
    MemLp (fun x : ℝ ↦ cexp (2 * Real.pi * I * ξ₀ * x)) ∞ (volume : Measure ℝ) := by
  refine memLp_top_of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1
    (Eventually.of_forall fun x ↦ ?_)
  have hexp : (2 * (Real.pi : ℂ) * I * (ξ₀ : ℂ) * (x : ℂ)) =
      (((2 * Real.pi * ξ₀ * x : ℝ) : ℂ) * I) := by push_cast; ring
  rw [hexp, Complex.norm_exp_ofReal_mul_I]

/-- Frequency modulation `(M_{ξ₀} f)(x) = e^{2π i ξ₀ x} f(x)` as a bounded `ℂ`-linear operator
on `Lᵖ(ℝ)` (`1 ≤ p ≤ ∞`). -/
noncomputable def modulateLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (ξ₀ : ℝ) :
    Lp ℂ p (volume : Measure ℝ) →L[ℂ] Lp ℂ p (volume : Measure ℝ) :=
  (ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ).holderL volume ∞ p p
    ((memLp_modulateFun ξ₀).toLp (fun x : ℝ ↦ cexp (2 * Real.pi * I * ξ₀ * x)))

theorem modulateLp_def (p : ℝ≥0∞) [Fact (1 ≤ p)] (ξ₀ : ℝ) :
    modulateLp p ξ₀ = (ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ).holderL volume ∞ p p
      ((memLp_modulateFun ξ₀).toLp (fun x : ℝ ↦ cexp (2 * Real.pi * I * ξ₀ * x))) := by rfl

theorem modulateLp_coeFn (p : ℝ≥0∞) [Fact (1 ≤ p)] (ξ₀ : ℝ) (f : Lp ℂ p (volume : Measure ℝ)) :
    (modulateLp p ξ₀ f : ℝ → ℂ) =ᵐ[volume]
      fun x ↦ cexp (2 * Real.pi * I * ξ₀ * x) * (f : ℝ → ℂ) x := by
  let m := (memLp_modulateFun ξ₀).toLp (fun y : ℝ ↦ cexp (2 * Real.pi * I * ξ₀ * y))
  have h1 : (modulateLp p ξ₀ f : ℝ → ℂ) =ᵐ[volume] fun x ↦ (m : ℝ → ℂ) x * (f : ℝ → ℂ) x := by
    change ((ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ).holder p m f : ℝ → ℂ) =ᵐ[volume] _
    simpa only [ContinuousLinearMap.lsmul_apply, smul_eq_mul] using
      (ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ).coeFn_holder (r := p) m f
  filter_upwards [h1, (memLp_modulateFun ξ₀).coeFn_toLp] with x hx hm; rw [hx, hm]

private lemma agreesOnL2InterLp_modulateLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (ξ₀ : ℝ) :
    AgreesOnL2InterLp p (modulateLp p ξ₀) (modulateLp 2 ξ₀) := fun f hf ↦ by
  filter_upwards [modulateLp_coeFn p ξ₀ (hf.toLp f), hf.coeFn_toLp, modulateLp_coeFn 2 ξ₀ f]
    with x hx₁ hfx hx₂; rw [hx₁, hfx, hx₂]

private lemma fourier_modulateLp_two (ξ₀ : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    𝓕 (modulateLp 2 ξ₀ f) = affineLpRep 2 (Aff.mkPair 1 ξ₀ one_pos) (𝓕 f) := by
  let g₀ : Aff := Aff.mkPair 1 ξ₀ one_pos
  let T₁ := (FourierTransform.fourierCLM ℂ (Lp ℂ 2 (volume : Measure ℝ))) ∘L modulateLp 2 ξ₀
  let T₂ := affineLpCLM 2 g₀ ∘L (FourierTransform.fourierCLM ℂ (Lp ℂ 2 (volume : Measure ℝ)))
  have hT : T₁ = T₂ := clm_lp_ext_of_schwartz ENNReal.ofNat_ne_top fun φ ↦ by
    let ψ : ℝ → ℂ := fun x ↦ cexp (2 * Real.pi * I * ξ₀ * x) * φ x
    have hψ1 : (modulateLp 1 ξ₀ (φ.toLp 1 volume) : ℝ → ℂ) =ᵐ[volume] ψ := by
      filter_upwards [modulateLp_coeFn 1 ξ₀ (φ.toLp 1 volume), φ.coeFn_toLp 1 volume]
        with x hx hφx; rw [hx, hφx]
    have hψ2 : (modulateLp 2 ξ₀ (φ.toLp 2 volume) : ℝ → ℂ) =ᵐ[volume] ψ := by
      filter_upwards [modulateLp_coeFn 2 ξ₀ (φ.toLp 2 volume), φ.coeFn_toLp 2 volume]
        with x hx hφx; rw [hx, hφx]
    have hψi : Integrable ψ volume :=
      (memLp_one_iff_integrable.mp (Lp.memLp (modulateLp 1 ξ₀ (φ.toLp 1 volume)))).congr hψ1
    have hψm : MemLp ψ 2 volume := (Lp.memLp (modulateLp 2 ξ₀ (φ.toLp 2 volume))).ae_eq hψ2
    have hT₁_ae : (T₁ (φ.toLp 2 volume) : ℝ → ℂ) =ᵐ[volume] 𝓕 ψ := by
      have h1 : T₁ (φ.toLp 2 volume) = 𝓕 (hψm.toLp ψ) := by
        rw [ContinuousLinearMap.comp_apply, FourierTransform.fourierCLM_apply,
          Lp.ext (hψ2.trans hψm.coeFn_toLp.symm)]
      exact (congrArg (fun u : Lp ℂ 2 volume ↦ (u : ℝ → ℂ)) h1) ▸ hψi.coeFn_fourier_toLp hψm
    have hqmp : QuasiMeasurePreserving (fun ξ : ℝ ↦ g₀⁻¹.a * ξ + g₀⁻¹.b) volume volume :=
      QuasiMeasurePreserving.of_map_le_smul ((measurable_const_mul _).add measurable_const)
        (map_affine_real_volume g₀).le
    apply Lp.ext
    filter_upwards [hT₁_ae, affineLpRep_coeFn 2 g₀ (𝓕 (φ.toLp 2 volume)),
      hqmp.ae_eq_comp ((congrArg (fun u : Lp ℂ 2 volume ↦ (u : ℝ → ℂ))
        (SchwartzMap.toLp_fourier_eq φ)) ▸ ((𝓕 φ).coeFn_toLp 2 volume))] with ξ hL hR hF
    change (T₁ (φ.toLp 2 volume) : ℝ → ℂ) ξ = (affineLpRep 2 g₀ (𝓕 (φ.toLp 2 volume)) : ℝ → ℂ) ξ
    dsimp only [Function.comp_def] at hF
    rw [hL, hR, affineActionFn_apply, hF]
    have hg0a : g₀⁻¹.a = 1 := by simp [g₀]
    have hg0b : g₀⁻¹.b = -ξ₀ := by simp [g₀]
    rw [hg0a, hg0b, Real.one_rpow, ofReal_one, one_mul, one_mul, SchwartzMap.fourier_coe]
    simp only [Real.fourier_eq', RCLike.inner_apply, conj_trivial, smul_eq_mul, ψ]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only; rw [← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
  exact congrArg (fun T ↦ T f) hT

private lemma rieszSymbol_one_of_pos {η : ℝ} (hη : 0 < η) :
    TauCeti.rieszSymbol (1 : ℝ) η = -I := by
  rw [TauCeti.rieszSymbol_apply]
  simp only [RCLike.inner_apply, conj_trivial, one_mul, Real.norm_eq_abs, abs_of_pos hη,
    div_self hη.ne', ofReal_one, mul_one]

private lemma rieszSymbol_one_of_neg {η : ℝ} (hη : η < 0) :
    TauCeti.rieszSymbol (1 : ℝ) η = I := by
  rw [TauCeti.rieszSymbol_apply]
  have hdiv : η / -η = -1 := by field_simp [hη.ne]
  simp only [RCLike.inner_apply, conj_trivial, one_mul, Real.norm_eq_abs, abs_of_neg hη, hdiv,
    ofReal_neg, ofReal_one, mul_neg, mul_one, neg_neg]

private noncomputable def intervalProjL2 (α β : ℝ) :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  ((2 : ℂ)⁻¹ * I) • (modulateLp 2 α ∘L hilbertTransform ∘L modulateLp 2 (-α) -
    modulateLp 2 β ∘L hilbertTransform ∘L modulateLp 2 (-β))

private lemma fourier_modulate_hilbert_modulate_two (α : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    ((𝓕 ((modulateLp 2 α ∘L hilbertTransform ∘L modulateLp 2 (-α)) f) :
        Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume]
      fun ξ ↦ TauCeti.rieszSymbol (1 : ℝ) (ξ - α) * ((𝓕 f : Lp ℂ 2 volume) : ℝ → ℂ) ξ := by
  simp only [ContinuousLinearMap.comp_apply]
  rw [fourier_modulateLp_two α, hilbertTransform_def, TauCeti.fourier_rieszTransform,
    fourier_modulateLp_two (-α)]
  let g_pos : Aff := Aff.mkPair 1 α one_pos
  let g_neg : Aff := Aff.mkPair 1 (-α) one_pos
  have hqmp : QuasiMeasurePreserving (fun ξ : ℝ ↦ g_pos⁻¹.a * ξ + g_pos⁻¹.b) volume volume :=
    QuasiMeasurePreserving.of_map_le_smul ((measurable_const_mul _).add measurable_const)
      (map_affine_real_volume g_pos).le
  have hprod_ae : ((TauCeti.rieszSymbolLp (1 : ℝ) • affineLpRep 2 g_neg (𝓕 f) :
        Lp ℂ 2 volume) : ℝ → ℂ) =ᵐ[volume]
      fun η ↦ TauCeti.rieszSymbol (1 : ℝ) η * ((𝓕 f : Lp ℂ 2 volume) : ℝ → ℂ) (η + α) := by
    filter_upwards [Lp.coeFn_lpSMul (r := 2) (TauCeti.rieszSymbolLp (1 : ℝ))
        (affineLpRep 2 g_neg (𝓕 f)),
      TauCeti.coeFn_rieszSymbolLp (1 : ℝ), affineLpRep_coeFn 2 g_neg (𝓕 f)] with η h1 h2 h3
    rw [h1, Pi.smul_apply', smul_eq_mul, h2, h3, affineActionFn_apply,
      show g_neg⁻¹.a = 1 by simp [g_neg], show g_neg⁻¹.b = α by simp [g_neg],
      Real.one_rpow, ofReal_one, one_mul, one_mul]
  filter_upwards [affineLpRep_coeFn 2 g_pos
      (TauCeti.rieszSymbolLp (1 : ℝ) • affineLpRep 2 g_neg (𝓕 f)),
    hqmp.ae_eq_comp hprod_ae] with ξ h1 h2
  dsimp only [Function.comp_def] at h2
  rw [h1, affineActionFn_apply, h2, show g_pos⁻¹.a = 1 by simp [g_pos],
    show g_pos⁻¹.b = -α by simp [g_pos], Real.one_rpow, ofReal_one, one_mul, one_mul,
    show ξ + -α + α = ξ by ring, ← sub_eq_add_neg]

private lemma memLp_iccIndicator (α β : ℝ) :
    MemLp ((Set.Icc α β).indicator (fun _ ↦ (1 : ℂ))) ∞ (volume : Measure ℝ) :=
  memLp_top_of_bound (aestronglyMeasurable_const.indicator measurableSet_Icc) 1
    (Eventually.of_forall fun ξ ↦ by by_cases hξ : ξ ∈ Set.Icc α β <;> simp [hξ])

private lemma intervalProjL2_eq_fourierMultiplierCLM {α β : ℝ} (hαβ : α ≤ β) :
    intervalProjL2 α β = Lp.fourierMultiplierCLM ℂ
      ((memLp_iccIndicator α β).toLp ((Set.Icc α β).indicator (fun _ ↦ (1 : ℂ)))) := by
  let m := (memLp_iccIndicator α β).toLp ((Set.Icc α β).indicator (fun _ ↦ (1 : ℂ)))
  rw [Lp.eq_fourierMultiplierCLM_iff]; intro f; apply Lp.ext
  let vα := (modulateLp 2 α ∘L hilbertTransform ∘L modulateLp 2 (-α)) f
  let vβ := (modulateLp 2 β ∘L hilbertTransform ∘L modulateLp 2 (-β)) f
  have hlin : 𝓕 (intervalProjL2 α β f) = ((2 : ℂ)⁻¹ * I) • (𝓕 vα - 𝓕 vβ) := by
    change (Lp.fourierTransformₗᵢ ℝ ℂ) (((2 : ℂ)⁻¹ * I) • (vα - vβ)) =
      ((2 : ℂ)⁻¹ * I) • ((Lp.fourierTransformₗᵢ ℝ ℂ) vα - (Lp.fourierTransformₗᵢ ℝ ℂ) vβ)
    rw [map_smul, map_sub]
  rw [hlin]
  filter_upwards [Lp.coeFn_smul ((2 : ℂ)⁻¹ * I) (𝓕 vα - 𝓕 vβ), Lp.coeFn_sub (𝓕 vα) (𝓕 vβ),
    fourier_modulate_hilbert_modulate_two α f, fourier_modulate_hilbert_modulate_two β f,
    Lp.coeFn_lpSMul (r := 2) m (𝓕 f), (memLp_iccIndicator α β).coeFn_toLp,
    Measure.ae_ne (volume : Measure ℝ) α, Measure.ae_ne (volume : Measure ℝ) β]
    with ξ h1 h2 hα hβ hm₁ hm₂ hneα hneβ
  rw [h1, Pi.smul_apply, smul_eq_mul, h2, Pi.sub_apply, hα, hβ, hm₁, Pi.smul_apply', smul_eq_mul,
    hm₂]
  rcases lt_or_gt_of_ne hneα with hξα | hξα
  · rw [rieszSymbol_one_of_neg (sub_neg.mpr hξα),
      rieszSymbol_one_of_neg (sub_neg.mpr (hξα.trans_le hαβ)),
      Set.indicator_of_notMem (fun h : ξ ∈ Set.Icc α β ↦ hξα.not_ge h.1)]; ring
  · rcases lt_or_gt_of_ne hneβ with hξβ | hξβ
    · rw [rieszSymbol_one_of_pos (sub_pos.mpr hξα), rieszSymbol_one_of_neg (sub_neg.mpr hξβ),
        Set.indicator_of_mem (⟨hξα.le, hξβ.le⟩ : ξ ∈ Set.Icc α β)]
      calc ((2 : ℂ)⁻¹ * I) * (-I * ((𝓕 f : Lp ℂ 2 volume) : ℝ → ℂ) ξ -
              I * ((𝓕 f : Lp ℂ 2 volume) : ℝ → ℂ) ξ)
          = -(I * I) * ((𝓕 f : Lp ℂ 2 volume) : ℝ → ℂ) ξ := by ring
        _ = 1 * ((𝓕 f : Lp ℂ 2 volume) : ℝ → ℂ) ξ := by simp
    · rw [rieszSymbol_one_of_pos (sub_pos.mpr hξα), rieszSymbol_one_of_pos (sub_pos.mpr hξβ),
        Set.indicator_of_notMem (fun h : ξ ∈ Set.Icc α β ↦ hξβ.not_ge h.2)]; ring

private lemma intervalProjL2_scaled_eq {a : ℝ} (ha : 0 < a) :
    intervalProjL2 (-2 / a) (-1 / a) + intervalProjL2 (1 / a) (2 / a) =
      Lp.fourierMultiplierCLM ℂ
        ((memLp_littlewoodPaleyDilate a).toLp (fun ξ ↦ littlewoodPaleySymbolFun (a * ξ))) := by
  let m₁ := (memLp_iccIndicator (-2 / a) (-1 / a)).toLp
    ((Set.Icc (-2 / a) (-1 / a)).indicator (fun _ ↦ (1 : ℂ)))
  let m₂ := (memLp_iccIndicator (1 / a) (2 / a)).toLp
    ((Set.Icc (1 / a) (2 / a)).indicator (fun _ ↦ (1 : ℂ)))
  rw [intervalProjL2_eq_fourierMultiplierCLM (div_le_div_of_nonneg_right (by norm_num) ha.le),
    intervalProjL2_eq_fourierMultiplierCLM (div_le_div_of_nonneg_right (by norm_num) ha.le),
    ← Lp.fourierMultiplierCLM_add]
  congr 1; apply Lp.ext
  filter_upwards [Lp.coeFn_add m₁ m₂, (memLp_iccIndicator (-2 / a) (-1 / a)).coeFn_toLp,
    (memLp_iccIndicator (1 / a) (2 / a)).coeFn_toLp, (memLp_littlewoodPaleyDilate a).coeFn_toLp]
    with ξ hadd h1 h2 hdil
  rw [hadd, Pi.add_apply, h1, h2, hdil, littlewoodPaleySymbolFun_apply]
  have hband := mem_littlewoodPaleyBand_mul_iff ha ξ
  rw [congrArg₂ Set.Icc (by ring : -2 / a = -2 * a⁻¹) (by ring : -1 / a = -a⁻¹),
    congrArg₂ Set.Icc (by ring : 1 / a = a⁻¹) (by ring : 2 / a = 2 * a⁻¹)]
  have hneg_lt_pos : -a⁻¹ < a⁻¹ := by linarith [inv_pos.mpr ha]
  by_cases hξ₁ : ξ ∈ Set.Icc (-2 * a⁻¹) (-a⁻¹)
  · rw [Set.indicator_of_mem hξ₁, Set.indicator_of_notMem fun h ↦ by linarith [hξ₁.2, h.1],
      Set.indicator_of_mem (hband.mpr (Or.inl hξ₁)), add_zero]
  · by_cases hξ₂ : ξ ∈ Set.Icc a⁻¹ (2 * a⁻¹)
    · rw [Set.indicator_of_notMem hξ₁, Set.indicator_of_mem hξ₂,
        Set.indicator_of_mem (hband.mpr (Or.inr hξ₂)), zero_add]
    · rw [Set.indicator_of_notMem hξ₁, Set.indicator_of_notMem hξ₂,
        Set.indicator_of_notMem fun h ↦ (hband.mp h).elim hξ₁ hξ₂, add_zero]

private lemma intervalProjL2_littlewoodPaley_eq :
    intervalProjL2 (-2) (-1) + intervalProjL2 1 2 = littlewoodPaleyProj := by
  have h1 := intervalProjL2_scaled_eq one_pos; norm_num at h1
  rw [littlewoodPaleyProj_def, littlewoodPaleySymbol_def]; exact h1

/-- Bounded `ℂ`-linear frequency-band projector on `Lᵖ(ℝ)` (`1 < p < ∞`) corresponding to an
interval `[α, β]`, constructed from frequency modulations and `hilbertTransformLp`. -/
noncomputable def intervalProjLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞)
    (α β : ℝ) : Lp ℂ p (volume : Measure ℝ) →L[ℂ] Lp ℂ p (volume : Measure ℝ) :=
  ((2 : ℂ)⁻¹ * I) • (modulateLp p α ∘L hilbertTransformLp p hp hp_top ∘L modulateLp p (-α) -
    modulateLp p β ∘L hilbertTransformLp p hp hp_top ∘L modulateLp p (-β))

theorem intervalProjLp_def (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞) (α β : ℝ) :
    intervalProjLp p hp hp_top α β = ((2 : ℂ)⁻¹ * I) •
      (modulateLp p α ∘L hilbertTransformLp p hp hp_top ∘L modulateLp p (-α) -
        modulateLp p β ∘L hilbertTransformLp p hp hp_top ∘L modulateLp p (-β)) := by rfl

private lemma agreesOnL2InterLp_intervalProjLp (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ∞) (α β : ℝ) :
    AgreesOnL2InterLp p (intervalProjLp p hp hp_top α β) (intervalProjL2 α β) :=
  agreesOnL2InterLp_smul_sub ((2 : ℂ)⁻¹ * I)
    (agreesOnL2InterLp_comp (agreesOnL2InterLp_modulateLp p α)
      (agreesOnL2InterLp_comp (hilbertTransformLp_toLp_eq_hilbertTransform p hp hp_top)
        (agreesOnL2InterLp_modulateLp p (-α))))
    (agreesOnL2InterLp_comp (agreesOnL2InterLp_modulateLp p β)
      (agreesOnL2InterLp_comp (hilbertTransformLp_toLp_eq_hilbertTransform p hp hp_top)
        (agreesOnL2InterLp_modulateLp p (-β))))

/-- The bounded `ℂ`-linear Littlewood–Paley band-pass projector on `Lᵖ(ℝ)` (`1 < p < ∞`)
with Fourier multiplier symbol `χ = 1_{[-2, -1] ∪ [1, 2]}` (Example 11). -/
noncomputable def littlewoodPaleyProjLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞) :
    Lp ℂ p (volume : Measure ℝ) →L[ℂ] Lp ℂ p (volume : Measure ℝ) :=
  intervalProjLp p hp hp_top (-2) (-1) + intervalProjLp p hp hp_top 1 2

theorem littlewoodPaleyProjLp_def (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞) :
    littlewoodPaleyProjLp p hp hp_top =
      intervalProjLp p hp hp_top (-2) (-1) + intervalProjLp p hp hp_top 1 2 := by rfl

/-- On `L²(ℝ) ∩ Lᵖ(ℝ)`, `littlewoodPaleyProjLp p` agrees almost everywhere with the `L²` Fourier
multiplier `littlewoodPaleyProj`. -/
theorem littlewoodPaleyProjLp_toLp_eq_littlewoodPaleyProj (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ∞) (f : Lp ℂ 2 (volume : Measure ℝ))
    (hf : MemLp f p (volume : Measure ℝ)) :
    (littlewoodPaleyProjLp p hp hp_top (hf.toLp f) : ℝ → ℂ) =ᵐ[volume] littlewoodPaleyProj f := by
  simpa only [← littlewoodPaleyProjLp_def, intervalProjL2_littlewoodPaley_eq] using
    agreesOnL2InterLp_add (agreesOnL2InterLp_intervalProjLp p hp hp_top (-2) (-1))
      (agreesOnL2InterLp_intervalProjLp p hp hp_top 1 2) f hf

/-- At `p = 2`, `littlewoodPaleyProjLp 2` coincides identically with `littlewoodPaleyProj`. -/
@[simp]
theorem littlewoodPaleyProjLp_two (hp : (1 : ℝ≥0∞) < 2) (hp_top : (2 : ℝ≥0∞) ≠ ∞) :
    littlewoodPaleyProjLp 2 hp hp_top = littlewoodPaleyProj :=
  clm_eq_of_agreesOnL2InterLp hp_top
    (littlewoodPaleyProjLp_toLp_eq_littlewoodPaleyProj 2 hp hp_top) fun f hf ↦ by
      rw [show hf.toLp f = f from Lp.ext hf.coeFn_toLp]

/-- Operator idempotence `P_χ ∘ P_χ = P_χ` on `Lᵖ(ℝ)` for all `1 < p < ∞`. -/
theorem littlewoodPaleyProjLp_comp_self (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞) :
    littlewoodPaleyProjLp p hp hp_top ∘L littlewoodPaleyProjLp p hp hp_top =
      littlewoodPaleyProjLp p hp hp_top := by
  have hag := littlewoodPaleyProjLp_toLp_eq_littlewoodPaleyProj p hp hp_top
  refine clm_eq_of_agreesOnL2InterLp hp_top ?_ hag
  simpa only [littlewoodPaleyProj_idemp] using agreesOnL2InterLp_comp hag hag

/-- Pointwise idempotence `P_χ (P_χ f) = P_χ f` for all `f ∈ Lᵖ(ℝ)` (`1 < p < ∞`). -/
theorem littlewoodPaleyProjLp_idemp (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞)
    (f : Lp ℂ p (volume : Measure ℝ)) :
    littlewoodPaleyProjLp p hp hp_top (littlewoodPaleyProjLp p hp hp_top f) =
      littlewoodPaleyProjLp p hp hp_top f :=
  congrArg (fun T ↦ T f) (littlewoodPaleyProjLp_comp_self p hp hp_top)

/-- Continuity of the Littlewood–Paley covariant transform `g ↦ P_{χ,p} (ρ_p(g⁻¹) f)` as a map
`Aff → Lᵖ(ℝ)` for all `1 < p < ∞` (Example 11: `Lᵖ(ℝ) → C(Aff, Lᵖ(ℝ))`). -/
theorem continuous_covariantTransformRep_littlewoodPaleyLp (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ∞) (f : Lp ℂ p (volume : Measure ℝ)) :
    Continuous (covariantTransformRep (affineLpRep p) (littlewoodPaleyProjLp p hp hp_top) f) := by
  rw [covariantTransformRep_def]
  exact (littlewoodPaleyProjLp p hp hp_top).continuous.comp
    ((continuous_affineLpRep_apply hp_top f).comp continuous_inv)

/-- Left-regular intertwining of the `Lᵖ` Littlewood–Paley covariant transform (`1 < p < ∞`). -/
theorem covariantTransformRep_littlewoodPaleyLp_intertwines (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ∞) (g : Aff) (f : Lp ℂ p (volume : Measure ℝ)) :
    covariantTransformRep (affineLpRep p) (littlewoodPaleyProjLp p hp hp_top) (affineLpRep p g f) =
      leftRegularAction g
        (covariantTransformRep (affineLpRep p) (littlewoodPaleyProjLp p hp hp_top) f) :=
  covariantTransformRep_intertwines (affineLpRep p) (littlewoodPaleyProjLp p hp hp_top) g f

/-- Conjugating `littlewoodPaleyProjLp p` by `affineLpRep p g` agrees almost everywhere on
`L²(ℝ) ∩ Lᵖ(ℝ)` with the dilated-band Fourier multiplier with symbol `ξ ↦ χ(a ξ)`, supported on
`[-2/a, -1/a] ∪ [1/a, 2/a]`. -/
theorem affineLpRep_conj_littlewoodPaleyProjLp (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ∞) (f : Lp ℂ 2 (volume : Measure ℝ))
    (hf : MemLp f p (volume : Measure ℝ)) (g : Aff) :
    (affineLpRep p g (covariantTransformRep (affineLpRep p)
        (littlewoodPaleyProjLp p hp hp_top) (hf.toLp f) g) : ℝ → ℂ) =ᵐ[volume]
      Lp.fourierMultiplierCLM ℂ
        ((memLp_littlewoodPaleyDilate g.a).toLp (fun ξ ↦ littlewoodPaleySymbolFun (g.a * ξ)))
        f := by
  let c : ℂ := ((g.a ^ (1 / p.toReal - 1 / 2) : ℝ) : ℂ)
  let c' : ℂ := ((g.a ^ (1 / 2 - 1 / p.toReal) : ℝ) : ℂ)
  have hcc' : c * c' = 1 := by
    dsimp only [c, c']; rw [← ofReal_mul, ← Real.rpow_add g.a_pos]; norm_num
  have hqmp_inv : QuasiMeasurePreserving (fun x : ℝ ↦ g⁻¹⁻¹.a * x + g⁻¹⁻¹.b) volume volume :=
    QuasiMeasurePreserving.of_map_le_smul ((measurable_const_mul _).add measurable_const)
      (map_affine_real_volume g⁻¹).le
  have hrel_inv : (affineLpRep 2 g⁻¹ f : ℝ → ℂ) =ᵐ[volume]
      fun x ↦ c' * (affineLpRep p g⁻¹ (hf.toLp f) : ℝ → ℂ) x := by
    filter_upwards [affineLpRep_coeFn 2 g⁻¹ f, affineLpRep_coeFn p g⁻¹ (hf.toLp f),
      hqmp_inv.ae_eq_comp hf.coeFn_toLp] with x h2 hp' hfx
    dsimp only [Function.comp_def] at hfx
    rw [h2, hp', affineActionFn_apply, affineActionFn_apply, hfx]
    simp only [c', inv_inv, ENNReal.toReal_ofNat]
    rw [← mul_assoc, ← ofReal_mul, ← Real.rpow_add g.a_pos, sub_add_cancel]
  have hmem_inv : MemLp (affineLpRep 2 g⁻¹ f) p volume :=
    ((Lp.memLp (affineLpRep p g⁻¹ (hf.toLp f))).const_smul c').ae_eq hrel_inv.symm
  have hto_inv : affineLpRep p g⁻¹ (hf.toLp f) = c • hmem_inv.toLp (affineLpRep 2 g⁻¹ f) := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_smul c (hmem_inv.toLp (affineLpRep 2 g⁻¹ f)), hmem_inv.coeFn_toLp,
      hrel_inv] with x hsm hto hrel
    rw [hsm, Pi.smul_apply, smul_eq_mul, hto, hrel, ← mul_assoc, hcc', one_mul]
  let w_p : Lp ℂ p volume :=
    covariantTransformRep (affineLpRep p) (littlewoodPaleyProjLp p hp hp_top) (hf.toLp f) g
  let w_2 : Lp ℂ 2 volume := covariantTransformRep (affineLpRep 2) littlewoodPaleyProj f g
  let u_p := littlewoodPaleyProjLp p hp hp_top (hmem_inv.toLp (affineLpRep 2 g⁻¹ f))
  have hP_ae : (w_p : ℝ → ℂ) =ᵐ[volume] fun y ↦ c * (w_2 : ℝ → ℂ) y := by
    dsimp only [w_p, w_2]
    rw [covariantTransformRep_apply, covariantTransformRep_apply, hto_inv,
      (littlewoodPaleyProjLp p hp hp_top).map_smul]
    filter_upwards [Lp.coeFn_smul c u_p,
      littlewoodPaleyProjLp_toLp_eq_littlewoodPaleyProj p hp hp_top _ hmem_inv] with y h1 h2
    rw [h1, Pi.smul_apply, smul_eq_mul, h2]
  have hqmp : QuasiMeasurePreserving (fun x : ℝ ↦ g⁻¹.a * x + g⁻¹.b) volume volume :=
    QuasiMeasurePreserving.of_map_le_smul ((measurable_const_mul _).add measurable_const)
      (map_affine_real_volume g).le
  rw [← affineLpRep_conj_littlewoodPaleyProj f g]
  filter_upwards [affineLpRep_coeFn p g w_p, hqmp.ae_eq_comp hP_ae, affineLpRep_coeFn 2 g w_2]
    with x h1 h2 h3
  dsimp only [Function.comp_def] at h2
  rw [h1, affineActionFn_apply, h2, h3, affineActionFn_apply, ← mul_assoc]
  congr 1; dsimp only [c]
  rw [Aff.a_inv, Real.inv_rpow g.a_pos.le, ← Real.rpow_neg g.a_pos.le,
    Real.inv_rpow g.a_pos.le, ← Real.rpow_neg g.a_pos.le, ← ofReal_mul, ← Real.rpow_add g.a_pos]
  congr 2; simp only [ENNReal.toReal_ofNat]; ring

/-- On all of `Lᵖ(ℝ)` (`1 < p < ∞`), conjugating `littlewoodPaleyProjLp p` by `affineLpRep p g`
yields the bounded `Lᵖ` band-pass projector onto `[-2/a, -1/a] ∪ [1/a, 2/a]`. -/
theorem affineLpRep_conj_littlewoodPaleyProjLp_eq_intervalProjLp (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ∞) (f : Lp ℂ p (volume : Measure ℝ)) (g : Aff) :
    affineLpRep p g (covariantTransformRep (affineLpRep p)
        (littlewoodPaleyProjLp p hp hp_top) f g) =
      (intervalProjLp p hp hp_top (-2 / g.a) (-1 / g.a) +
        intervalProjLp p hp hp_top (1 / g.a) (2 / g.a)) f := by
  let T₁ := affineLpCLM p g ∘L littlewoodPaleyProjLp p hp hp_top ∘L affineLpCLM p g⁻¹
  let T₂ := intervalProjLp p hp hp_top (-2 / g.a) (-1 / g.a) +
    intervalProjLp p hp hp_top (1 / g.a) (2 / g.a)
  let m := (memLp_littlewoodPaleyDilate g.a).toLp (fun ξ ↦ littlewoodPaleySymbolFun (g.a * ξ))
  have hT₁ : AgreesOnL2InterLp p T₁ (Lp.fourierMultiplierCLM ℂ m) := fun u hu ↦ by
    simpa only [T₁, ContinuousLinearMap.comp_apply, ← affineLpRep_apply,
      ← covariantTransformRep_apply] using affineLpRep_conj_littlewoodPaleyProjLp p hp hp_top u hu g
  have hT₂ : AgreesOnL2InterLp p T₂ (Lp.fourierMultiplierCLM ℂ m) := by
    simpa only [intervalProjL2_scaled_eq g.a_pos] using agreesOnL2InterLp_add
      (agreesOnL2InterLp_intervalProjLp p hp hp_top (-2 / g.a) (-1 / g.a))
      (agreesOnL2InterLp_intervalProjLp p hp hp_top (1 / g.a) (2 / g.a))
  simpa only [T₁, T₂, ContinuousLinearMap.comp_apply, ← affineLpRep_apply,
    ← covariantTransformRep_apply] using
    congrArg (fun T ↦ T f) (clm_eq_of_agreesOnL2InterLp hp_top hT₁ hT₂)

end LittlewoodPaley

/-! ### Example 12: Nonlinear Hardy Maximal Transform and Shift-Invariant Norm -/

section MaximalFunction

/-- Nonlinear positively homogeneous fiducial functional `F(f) = (1/2) ∫_{-1}^1 ‖f(x)‖ dx`. -/
noncomputable def hardyMaxFiducial (f : ℝ → ℂ) : ℝ :=
  (2 : ℝ)⁻¹ * ∫ x in (-1 : ℝ)..1, ‖f x‖

theorem hardyMaxFiducial_def (f : ℝ → ℂ) :
    hardyMaxFiducial f = (2 : ℝ)⁻¹ * ∫ x in (-1 : ℝ)..1, ‖f x‖ := by rfl

/-- `hardyMaxFiducial` is positively homogeneous for `t > 0`. -/
theorem isPositivelyHomogeneous_hardyMaxFiducial :
    IsPositivelyHomogeneous hardyMaxFiducial := by
  intro t ht f
  simp only [hardyMaxFiducial_def, Pi.smul_apply, real_smul, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos ht, intervalIntegral.integral_const_mul, smul_eq_mul]
  ring

/-- `hardyMaxFiducial` is genuinely nonlinear (not additive). -/
theorem not_additive_hardyMaxFiducial :
    ∃ f₁ f₂ : ℝ → ℂ, hardyMaxFiducial (f₁ + f₂) ≠ hardyMaxFiducial f₁ + hardyMaxFiducial f₂ := by
  refine ⟨fun _ ↦ (1 : ℂ), fun _ ↦ (-1 : ℂ), ?_⟩
  simp only [hardyMaxFiducial_def, Pi.add_apply, add_neg_cancel, norm_zero,
    intervalIntegral.integral_zero, mul_zero, norm_one, norm_neg, intervalIntegral.integral_const,
    sub_neg_eq_add, smul_eq_mul]
  norm_num

/-- Exact formula (eq. (9)) for the covariant transform of `hardyMaxFiducial` under `affineFnPerm p`
for every `p : ℝ≥0∞` (including `p = ∞`):
`[𝒲_p f](a, b) = a^{1/p} (2 a)⁻¹ ∫_{b - a}^{b + a} ‖f(x)‖ dx`. -/
theorem covariantTransform_hardyMaxFiducial_eq (p : ℝ≥0∞) (f : ℝ → ℂ) (g : Aff) :
    covariantTransform (affineFnPerm p) hardyMaxFiducial f g =
      g.a ^ (1 / p.toReal) * (2 * g.a)⁻¹ * ∫ x in (g.b - g.a)..(g.b + g.a), ‖f x‖ := by
  rw [covariantTransform_apply, affineFnPerm_apply, hardyMaxFiducial_def]
  have hrpow : 0 < g.a ^ (1 / p.toReal) := Real.rpow_pos_of_pos g.a_pos _
  have hnorm : (fun x : ℝ ↦ ‖affineActionFn p g⁻¹ f x‖) =
      fun x : ℝ ↦ g.a ^ (1 / p.toReal) * ‖f (g.a * x + g.b)‖ := by
    ext x; simp only [affineActionFn_apply, inv_inv, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hrpow]
  rw [hnorm, intervalIntegral.integral_const_mul]
  have hcomp := intervalIntegral.integral_comp_mul_add (fun x ↦ ‖f x‖) (a := -1) (b := 1)
    g.a_ne_zero g.b
  rw [show g.a * (-1) + g.b = g.b - g.a by ring, show g.a * 1 + g.b = g.b + g.a by ring] at hcomp
  rw [hcomp, smul_eq_mul]; field_simp [g.a_ne_zero]

/-- The positively homogeneous transform `covariantTransform (affineFnPerm p) hardyMaxFiducial`
intertwines `affineFnPerm p` with `leftRegularAction`. -/
theorem covariantTransform_hardyMaxFiducial_intertwines (p : ℝ≥0∞) (g : Aff) (f : ℝ → ℂ) :
    covariantTransform (affineFnPerm p) hardyMaxFiducial (affineFnPerm p g f) =
      leftRegularAction g (covariantTransform (affineFnPerm p) hardyMaxFiducial f) :=
  covariantTransform_intertwines (affineFnPerm p) hardyMaxFiducial g f

/-- Positive homogeneity of the covariant transform `covariantTransform (affineFnPerm p)
hardyMaxFiducial`. -/
theorem isPositivelyHomogeneous_covariantTransform_hardyMaxFiducial (p : ℝ≥0∞) :
    IsPositivelyHomogeneous (covariantTransform (affineFnPerm p) hardyMaxFiducial) :=
  isPositivelyHomogeneous_hardyMaxFiducial.covariantTransform fun g t ht f ↦ by
    ext x; simp only [affineFnPerm_apply, affineActionFn_apply, Pi.smul_apply, real_smul]; ring

/-- The Hardy–Littlewood maximal transform on `ℝ` obtained by taking `⨆_{a > 0}` of the affine
averages `(2a)⁻¹ ∫_{b-a}^{b+a} ‖f(x)‖ₑ dx`. -/
noncomputable def hardyMaximalTransform (f : ℝ → ℂ) (b : ℝ) : ℝ≥0∞ :=
  ⨆ (a : ℝ) (_ : 0 < a), (2 * ENNReal.ofReal a)⁻¹ * ∫⁻ x in Set.Ioo (b - a) (b + a), ‖f x‖ₑ

theorem hardyMaximalTransform_def (f : ℝ → ℂ) (b : ℝ) :
    hardyMaximalTransform f b =
      ⨆ (a : ℝ) (_ : 0 < a), (2 * ENNReal.ofReal a)⁻¹ *
        ∫⁻ x in Set.Ioo (b - a) (b + a), ‖f x‖ₑ := by rfl

/-- `hardyMaximalTransform` coincides identically with `TauCeti.maximalFunction volume`. -/
theorem hardyMaximalTransform_eq_maximalFunction (f : ℝ → ℂ) (b : ℝ) :
    hardyMaximalTransform f b = TauCeti.maximalFunction (volume : Measure ℝ) f b := by
  rw [hardyMaximalTransform_def, TauCeti.maximalFunction_def]
  refine iSup_congr fun a ↦ iSup_congr fun ha ↦ ?_
  rw [setLAverage_eq, Real.ball_eq_Ioo, Real.volume_Ioo, show b + a - (b - a) = 2 * a by ring,
    ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, div_eq_mul_inv, mul_comm]

/-- For locally integrable functions, `hardyMaximalTransform` is the `⨆_{a > 0}` over `a` of the
`p = ∞` covariant transform of `hardyMaxFiducial`. -/
theorem hardyMaximalTransform_eq_iSup_covariantTransform {f : ℝ → ℂ}
    (hf : LocallyIntegrable f (volume : Measure ℝ)) (b : ℝ) :
    hardyMaximalTransform f b =
      ⨆ (a : ℝ) (ha : 0 < a), ENNReal.ofReal
        (covariantTransform (affineFnPerm ∞) hardyMaxFiducial f (Aff.mkPair a b ha)) := by
  rw [hardyMaximalTransform_def]
  refine iSup_congr fun a ↦ iSup_congr fun ha ↦ ?_
  rw [covariantTransform_hardyMaxFiducial_eq, Aff.a_mkPair, Aff.b_mkPair, ENNReal.toReal_top,
    div_zero, Real.rpow_zero, one_mul, intervalIntegral.integral_of_le (by linarith),
    MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
  have hintIoo : IntegrableOn (fun x ↦ ‖f x‖) (Set.Ioo (b - a) (b + a)) volume :=
    IntegrableOn.mono_set
      (Integrable.norm (LocallyIntegrable.integrableOn_isCompact hf isCompact_Icc))
      Set.Ioo_subset_Icc_self
  rw [ENNReal.ofReal_mul (inv_nonneg.mpr (by linarith)), ENNReal.ofReal_inv_of_pos (by linarith),
    ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat,
    ofReal_integral_eq_lintegral_ofReal hintIoo (Eventually.of_forall fun _ ↦ norm_nonneg _)]
  simp [ofReal_norm]

/-- Exact intertwining of `hardyMaximalTransform` with `affineActionFn p` for every `p : ℝ≥0∞`
(hence every `1 ≤ p ≤ ∞`):
`M (ρ_p(g) f) = ρ_p(g) (M f)`. -/
theorem hardyMaximalTransform_affineActionFn (p : ℝ≥0∞) (g : Aff) (f : ℝ → ℂ) (b : ℝ) :
    hardyMaximalTransform (affineActionFn p g f) b =
      ENNReal.ofReal (g⁻¹.a ^ (1 / p.toReal)) *
        hardyMaximalTransform f (g⁻¹.a * b + g⁻¹.b) := by
  rw [hardyMaximalTransform_def, hardyMaximalTransform_def, ENNReal.mul_iSup]
  let a₀ : ℝ := g⁻¹.a; let b₀ : ℝ := g⁻¹.b
  have ha₀ : 0 < a₀ := g⁻¹.a_pos
  simp_rw [ENNReal.mul_iSup]
  have hphi_emb : MeasurableEmbedding (fun x : ℝ ↦ a₀ * x + b₀) :=
    ((Homeomorph.mulLeft₀ a₀ ha₀.ne').trans (Homeomorph.addRight b₀)).measurableEmbedding
  have hmap : Measure.map (fun x : ℝ ↦ a₀ * x + b₀) (volume : Measure ℝ) =
      ENNReal.ofReal a₀⁻¹ • (volume : Measure ℝ) := by
    have hcomp : (fun x : ℝ ↦ a₀ * x + b₀) = (· + b₀) ∘ (fun x : ℝ ↦ a₀ * x) := by rfl
    have hsmul : Measure.map (fun x : ℝ ↦ a₀ * x) (volume : Measure ℝ) =
        ENNReal.ofReal a₀⁻¹ • (volume : Measure ℝ) := by
      simpa [smul_eq_mul, abs_of_pos (inv_pos.mpr ha₀)] using
        Measure.map_addHaar_smul (volume : Measure ℝ) ha₀.ne'
    rw [hcomp, ← Measure.map_map (measurable_add_const b₀) (measurable_const_mul a₀), hsmul,
      Measure.map_smul _ (measurable_add_const b₀).aemeasurable, map_add_right_eq_self]
  have hterm : ∀ r : ℝ, 0 < r →
      (2 * ENNReal.ofReal r)⁻¹ * ∫⁻ x in Set.Ioo (b - r) (b + r), ‖affineActionFn p g f x‖ₑ =
      ENNReal.ofReal (a₀ ^ (1 / p.toReal)) * ((2 * ENNReal.ofReal (a₀ * r))⁻¹ *
        ∫⁻ y in Set.Ioo (a₀ * b + b₀ - a₀ * r) (a₀ * b + b₀ + a₀ * r), ‖f y‖ₑ) := by
    intro r hr
    have hc (x : ℝ) : ‖affineActionFn p g f x‖ₑ =
        ENNReal.ofReal (a₀ ^ (1 / p.toReal)) * ‖f (a₀ * x + b₀)‖ₑ := by
      rw [affineActionFn_apply, eNorm_mul, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.rpow_pos_of_pos ha₀ _)]
    have himg : (fun x : ℝ ↦ a₀ * x + b₀) '' Set.Ioo (b - r) (b + r) =
        Set.Ioo (a₀ * b + b₀ - a₀ * r) (a₀ * b + b₀ + a₀ * r) := by
      ext y; simp only [Set.mem_image, Set.mem_Ioo]
      refine ⟨fun ⟨x, ⟨hx1, hx2⟩, hxy⟩ ↦ ⟨by nlinarith, by nlinarith⟩, fun ⟨hy1, hy2⟩ ↦
        ⟨(y - b₀) / a₀, ⟨(lt_div_iff₀ ha₀).mpr (by linarith),
          (div_lt_iff₀ ha₀).mpr (by linarith)⟩, by rw [mul_div_cancel₀ _ ha₀.ne', sub_add_cancel]⟩⟩
    have hind_eq : (Set.Ioo (b - r) (b + r)).indicator (fun x ↦ ‖f (a₀ * x + b₀)‖ₑ) =
        fun x : ℝ ↦ (Set.Ioo (a₀ * b + b₀ - a₀ * r) (a₀ * b + b₀ + a₀ * r)).indicator
          (fun z ↦ ‖f z‖ₑ) (a₀ * x + b₀) := by
      ext x; rw [← himg]
      by_cases hx : x ∈ Set.Ioo (b - r) (b + r)
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (Set.mem_image_of_mem _ hx)]
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem]
        rintro ⟨x', hx', h⟩; exact hx (hphi_emb.injective h ▸ hx')
    have hcov : ∫⁻ x in Set.Ioo (b - r) (b + r), ‖f (a₀ * x + b₀)‖ₑ =
        ENNReal.ofReal a₀⁻¹ *
          ∫⁻ y in Set.Ioo (a₀ * b + b₀ - a₀ * r) (a₀ * b + b₀ + a₀ * r), ‖f y‖ₑ := by
      rw [← lintegral_indicator measurableSet_Ioo, hind_eq, ← hphi_emb.lintegral_map, hmap,
        lintegral_smul_measure, smul_eq_mul, lintegral_indicator measurableSet_Ioo]
    calc (2 * ENNReal.ofReal r)⁻¹ * ∫⁻ x in Set.Ioo (b - r) (b + r), ‖affineActionFn p g f x‖ₑ
        = (2 * ENNReal.ofReal r)⁻¹ * (ENNReal.ofReal (a₀ ^ (1 / p.toReal)) *
            ∫⁻ x in Set.Ioo (b - r) (b + r), ‖f (a₀ * x + b₀)‖ₑ) := by
          congr 1; simp_rw [hc]; exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal (a₀ ^ (1 / p.toReal)) *
            ((2 * ENNReal.ofReal r)⁻¹ * ENNReal.ofReal a₀⁻¹ *
              ∫⁻ y in Set.Ioo (a₀ * b + b₀ - a₀ * r) (a₀ * b + b₀ + a₀ * r), ‖f y‖ₑ) := by
          rw [hcov]; ring
      _ = ENNReal.ofReal (a₀ ^ (1 / p.toReal)) * ((2 * ENNReal.ofReal (a₀ * r))⁻¹ *
            ∫⁻ y in Set.Ioo (a₀ * b + b₀ - a₀ * r) (a₀ * b + b₀ + a₀ * r), ‖f y‖ₑ) := by
          congr 2
          rw [ENNReal.ofReal_mul ha₀.le, mul_left_comm,
            ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr ha₀).ne')
              (Or.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_inv_of_pos ha₀, mul_comm]
  refine le_antisymm (iSup₂_le fun r hr ↦ ?_) (iSup₂_le fun s hs ↦ ?_)
  · rw [hterm r hr]; exact le_iSup₂_of_le (a₀ * r) (mul_pos ha₀ hr) le_rfl
  · have hr : 0 < s / a₀ := div_pos hs ha₀
    calc ENNReal.ofReal (a₀ ^ (1 / p.toReal)) * ((2 * ENNReal.ofReal s)⁻¹ *
            ∫⁻ y in Set.Ioo (a₀ * b + b₀ - s) (a₀ * b + b₀ + s), ‖f y‖ₑ)
        = (2 * ENNReal.ofReal (s / a₀))⁻¹ *
            ∫⁻ x in Set.Ioo (b - s / a₀) (b + s / a₀), ‖affineActionFn p g f x‖ₑ := by
          rw [hterm (s / a₀) hr, mul_div_cancel₀ s ha₀.ne']
      _ ≤ ⨆ (r : ℝ) (_ : 0 < r), (2 * ENNReal.ofReal r)⁻¹ *
            ∫⁻ x in Set.Ioo (b - r) (b + r), ‖affineActionFn p g f x‖ₑ :=
          le_iSup₂_of_le (s / a₀) hr le_rfl

/-- Exact intertwining of `TauCeti.maximalFunction volume` with `affineActionFn p`. -/
theorem maximalFunction_affineActionFn (p : ℝ≥0∞) (g : Aff) (f : ℝ → ℂ) (b : ℝ) :
    TauCeti.maximalFunction (volume : Measure ℝ) (affineActionFn p g f) b =
      ENNReal.ofReal (g⁻¹.a ^ (1 / p.toReal)) *
        TauCeti.maximalFunction (volume : Measure ℝ) f (g⁻¹.a * b + g⁻¹.b) := by
  simpa only [← hardyMaximalTransform_eq_maximalFunction] using
    hardyMaximalTransform_affineActionFn p g f b

/-- The shift-invariant norm `‖f‖ = sup_b [𝒲_∞ f](1/2, b)` generated by `hardyMaxFiducial`. -/
noncomputable def shiftInvariantNorm (f : ℝ → ℂ) : ℝ≥0∞ :=
  ⨆ b : ℝ, ENNReal.ofReal
    (covariantTransform (affineFnPerm ∞) hardyMaxFiducial f (Aff.mkPair (1 / 2) b (by norm_num)))

theorem shiftInvariantNorm_def (f : ℝ → ℂ) :
    shiftInvariantNorm f = ⨆ b : ℝ, ENNReal.ofReal
      (covariantTransform (affineFnPerm ∞) hardyMaxFiducial f
        (Aff.mkPair (1 / 2) b (by norm_num))) := by rfl

/-- Explicit unit-interval average formula for `shiftInvariantNorm`. -/
theorem shiftInvariantNorm_eq_iSup (f : ℝ → ℂ) :
    shiftInvariantNorm f =
      ⨆ b : ℝ, ENNReal.ofReal (∫ x in (b - 1 / 2)..(b + 1 / 2), ‖f x‖) := by
  rw [shiftInvariantNorm_def]; refine iSup_congr fun b ↦ ?_
  rw [covariantTransform_hardyMaxFiducial_eq, Aff.a_mkPair, Aff.b_mkPair, ENNReal.toReal_top,
    div_zero, Real.rpow_zero]; norm_num

/-- `shiftInvariantNorm` is translation-invariant. -/
theorem shiftInvariantNorm_translate (b₀ : ℝ) (f : ℝ → ℂ) :
    shiftInvariantNorm (affineActionFn ∞ (Aff.mkPair 1 b₀ one_pos) f) = shiftInvariantNorm f := by
  rw [shiftInvariantNorm_eq_iSup, shiftInvariantNorm_eq_iSup]
  have hinj (b : ℝ) :
      ∫ x in (b - 1 / 2)..(b + 1 / 2), ‖affineActionFn ∞ (Aff.mkPair 1 b₀ one_pos) f x‖ =
      ∫ y in ((b - b₀) - 1 / 2)..((b - b₀) + 1 / 2), ‖f y‖ := by
    have hfn : (fun x : ℝ ↦ ‖affineActionFn ∞ (Aff.mkPair 1 b₀ one_pos) f x‖) =
        fun x : ℝ ↦ ‖f (x - b₀)‖ := by
      ext x; simp [affineActionFn_apply, Aff.a_inv, Aff.b_inv, sub_eq_add_neg]
    have hcomp := intervalIntegral.integral_comp_sub_right (fun y ↦ ‖f y‖) (a := b - 1 / 2)
      (b := b + 1 / 2) b₀
    rw [hfn, show b - b₀ - 1 / 2 = b - 1 / 2 - b₀ by ring,
      show b - b₀ + 1 / 2 = b + 1 / 2 - b₀ by ring, ← hcomp]
  simp_rw [hinj]
  exact le_antisymm
    (iSup_le fun b ↦ le_iSup (fun u ↦ ENNReal.ofReal (∫ y in (u - 1 / 2)..(u + 1 / 2), ‖f y‖))
      (b - b₀))
    (iSup_le fun u ↦ by simpa using le_iSup (fun b ↦ ENNReal.ofReal
      (∫ y in ((b - b₀) - 1 / 2)..((b - b₀) + 1 / 2), ‖f y‖)) (u + b₀))

/-- `shiftInvariantNorm` is homogeneous under complex scalar multiplication. -/
theorem shiftInvariantNorm_const_smul (c : ℂ) (f : ℝ → ℂ) :
    shiftInvariantNorm (c • f) = ‖c‖ₑ * shiftInvariantNorm f := by
  rw [shiftInvariantNorm_eq_iSup, shiftInvariantNorm_eq_iSup, ENNReal.mul_iSup]
  refine iSup_congr fun b ↦ ?_
  rw [show (fun x : ℝ ↦ ‖(c • f) x‖) = fun x : ℝ ↦ ‖c‖ * ‖f x‖ by ext x; simp,
    intervalIntegral.integral_const_mul, ENNReal.ofReal_mul (norm_nonneg c), ofReal_norm]

/-- Triangle inequality for `shiftInvariantNorm` on locally integrable functions. -/
theorem shiftInvariantNorm_add_le {f₁ f₂ : ℝ → ℂ}
    (hf₁ : LocallyIntegrable f₁ (volume : Measure ℝ))
    (hf₂ : LocallyIntegrable f₂ (volume : Measure ℝ)) :
    shiftInvariantNorm (f₁ + f₂) ≤ shiftInvariantNorm f₁ + shiftInvariantNorm f₂ := by
  rw [shiftInvariantNorm_eq_iSup, shiftInvariantNorm_eq_iSup, shiftInvariantNorm_eq_iSup]
  refine iSup_le fun b ↦ ?_
  have hint (g : ℝ → ℂ) (hg : LocallyIntegrable g volume) :
      IntervalIntegrable (fun x ↦ ‖g x‖) volume (b - 1 / 2) (b + 1 / 2) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).2
      (IntegrableOn.mono_set
        (Integrable.norm (LocallyIntegrable.integrableOn_isCompact hg isCompact_Icc))
        Set.Ioc_subset_Icc_self)
  have hle : ∫ x in (b - 1 / 2)..(b + 1 / 2), ‖(f₁ + f₂) x‖ ≤
      (∫ x in (b - 1 / 2)..(b + 1 / 2), ‖f₁ x‖) + ∫ x in (b - 1 / 2)..(b + 1 / 2), ‖f₂ x‖ := by
    rw [← intervalIntegral.integral_add (hint f₁ hf₁) (hint f₂ hf₂)]
    exact intervalIntegral.integral_mono_on (by linarith) (hint _ (hf₁.add hf₂))
      ((hint f₁ hf₁).add (hint f₂ hf₂)) fun x _ ↦ norm_add_le _ _
  calc ENNReal.ofReal (∫ x in (b - 1 / 2)..(b + 1 / 2), ‖(f₁ + f₂) x‖)
      ≤ ENNReal.ofReal ((∫ x in (b - 1 / 2)..(b + 1 / 2), ‖f₁ x‖) +
          ∫ x in (b - 1 / 2)..(b + 1 / 2), ‖f₂ x‖) := ENNReal.ofReal_le_ofReal hle
    _ = ENNReal.ofReal (∫ x in (b - 1 / 2)..(b + 1 / 2), ‖f₁ x‖) +
          ENNReal.ofReal (∫ x in (b - 1 / 2)..(b + 1 / 2), ‖f₂ x‖) :=
        ENNReal.ofReal_add
          (intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ norm_nonneg _)
          (intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ norm_nonneg _)
    _ ≤ (⨆ u : ℝ, ENNReal.ofReal (∫ x in (u - 1 / 2)..(u + 1 / 2), ‖f₁ x‖)) +
          ⨆ u : ℝ, ENNReal.ofReal (∫ x in (u - 1 / 2)..(u + 1 / 2), ‖f₂ x‖) :=
        add_le_add
          (le_iSup (fun u : ℝ ↦ ENNReal.ofReal (∫ x in (u - 1 / 2)..(u + 1 / 2), ‖f₁ x‖)) b)
          (le_iSup (fun u : ℝ ↦ ENNReal.ofReal (∫ x in (u - 1 / 2)..(u + 1 / 2), ‖f₂ x‖)) b)

/-- Definiteness of `shiftInvariantNorm` on locally integrable functions: `‖f‖ = 0 ↔ f =ᵐ 0`. -/
theorem shiftInvariantNorm_eq_zero_iff {f : ℝ → ℂ}
    (hf : LocallyIntegrable f (volume : Measure ℝ)) :
    shiftInvariantNorm f = 0 ↔ f =ᵐ[volume] 0 := by
  constructor
  · intro h0; rw [shiftInvariantNorm_eq_iSup] at h0
    have hzero (n : ℤ) : ∀ᵐ x ∂(volume.restrict (Set.Ioc ((n : ℝ) - 1 / 2) ((n : ℝ) + 1 / 2))),
        f x = 0 := by
      have hsup := le_iSup (fun b : ℝ ↦ ENNReal.ofReal (∫ x in (b - 1 / 2)..(b + 1 / 2), ‖f x‖))
        (n : ℝ)
      have hn0 : ENNReal.ofReal (∫ x in ((n : ℝ) - 1 / 2)..((n : ℝ) + 1 / 2), ‖f x‖) = 0 :=
        le_antisymm (h0 ▸ hsup) bot_le
      have hint_eq0 : ∫ x in ((n : ℝ) - 1 / 2)..((n : ℝ) + 1 / 2), ‖f x‖ = 0 :=
        le_antisymm (ENNReal.ofReal_eq_zero.mp hn0)
          (intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ norm_nonneg _)
      rw [intervalIntegral.integral_of_le (by linarith)] at hint_eq0
      have hintOn : IntegrableOn (fun x ↦ ‖f x‖) (Set.Ioc ((n : ℝ) - 1 / 2) ((n : ℝ) + 1 / 2))
          volume :=
        IntegrableOn.mono_set
          (Integrable.norm (LocallyIntegrable.integrableOn_isCompact hf isCompact_Icc))
          Set.Ioc_subset_Icc_self
      exact ((integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ norm_nonneg _)
        hintOn).mp hint_eq0).mono fun x hx ↦ norm_eq_zero.mp hx
    have hcover : (Set.univ : Set ℝ) ⊆ ⋃ n : ℤ, Set.Ioc ((n : ℝ) - 1 / 2) ((n : ℝ) + 1 / 2) :=
      fun x _ ↦ Set.mem_iUnion.mpr ⟨⌈x - 1 / 2⌉,
        by linarith [Int.ceil_lt_add_one (x - 1 / 2)], by linarith [Int.le_ceil (x - 1 / 2)]⟩
    rw [EventuallyEq, ae_iff]
    refine measure_mono_null
      (t := ⋃ n : ℤ, {x ∈ Set.Ioc ((n : ℝ) - 1 / 2) ((n : ℝ) + 1 / 2) | ¬ f x = 0})
      (fun x hx ↦ ?_) (measure_iUnion_null fun n ↦ ?_)
    · obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (hcover (Set.mem_univ x))
      exact Set.mem_iUnion.mpr ⟨n, hn, hx⟩
    · have hn := (ae_restrict_iff' measurableSet_Ioc).mp (hzero n)
      simpa only [ae_iff, Set.sep_and, and_assoc, not_imp] using hn
  · intro h0; rw [shiftInvariantNorm_eq_iSup]
    refine le_antisymm (iSup_le fun b ↦ ?_) bot_le
    have hcongr : ∫ x in (b - 1 / 2)..(b + 1 / 2), ‖f x‖ = 0 := by
      rw [intervalIntegral.integral_of_le (by linarith)]
      exact integral_eq_zero_of_ae ((ae_restrict_of_ae h0).mono fun x hx ↦ by simp [hx])
    rw [hcongr, ENNReal.ofReal_zero]

end MaximalFunction

/-! ### Example 25 (Part 1): Affine Lie Algebra Subgroups, Left-Invariant Derivatives, and Derived
Action -/

section LieAlgebra

/-- The dilation one-parameter subgroup `A(t) = (exp t, 0)` of `Aff`. -/
noncomputable def affSubgroupA : Multiplicative ℝ →* Aff where
  toFun t := ⟨(Real.exp (Multiplicative.toAdd t), 0), Real.exp_pos _⟩
  map_one' := by apply Aff.ext_ab <;> simp
  map_mul' s t := by apply Aff.ext_ab <;> simp [Real.exp_add]

/-- The translation one-parameter subgroup `N(t) = (1, t)` of `Aff`. -/
def affSubgroupN : Multiplicative ℝ →* Aff where
  toFun t := ⟨(1, Multiplicative.toAdd t), one_pos⟩
  map_one' := by apply Aff.ext_ab <;> simp
  map_mul' s t := by apply Aff.ext_ab <;> simp [add_comm]

theorem affSubgroupA_def (t : Multiplicative ℝ) :
    affSubgroupA t = ⟨(Real.exp (Multiplicative.toAdd t), 0), Real.exp_pos _⟩ := by rfl

theorem affSubgroupN_def (t : Multiplicative ℝ) :
    affSubgroupN t = ⟨(1, Multiplicative.toAdd t), one_pos⟩ := by rfl

@[simp, grind =]
theorem a_affSubgroupA (t : ℝ) : (affSubgroupA (Multiplicative.ofAdd t)).a = Real.exp t := by rfl

@[simp, grind =]
theorem b_affSubgroupA (t : ℝ) : (affSubgroupA (Multiplicative.ofAdd t)).b = 0 := by rfl

@[simp, grind =]
theorem a_affSubgroupN (t : ℝ) : (affSubgroupN (Multiplicative.ofAdd t)).a = 1 := by rfl

@[simp, grind =]
theorem b_affSubgroupN (t : ℝ) : (affSubgroupN (Multiplicative.ofAdd t)).b = t := by rfl

/-- Left-invariant vector field `L_A` along `affSubgroupA`:
`(L_A Ψ)(g) = d/dt|_{t=0} Ψ(g * A(t))`. -/
noncomputable def leftInvariantDerivA (Ψ : Aff → ℂ) (g : Aff) : ℂ :=
  deriv (fun t : ℝ ↦ Ψ (g * affSubgroupA (Multiplicative.ofAdd t))) 0

/-- Left-invariant vector field `L_N` along `affSubgroupN`:
`(L_N Ψ)(g) = d/dt|_{t=0} Ψ(g * N(t))`. -/
noncomputable def leftInvariantDerivN (Ψ : Aff → ℂ) (g : Aff) : ℂ :=
  deriv (fun t : ℝ ↦ Ψ (g * affSubgroupN (Multiplicative.ofAdd t))) 0

theorem leftInvariantDerivA_def (Ψ : Aff → ℂ) (g : Aff) :
    leftInvariantDerivA Ψ g = deriv (fun t : ℝ ↦ Ψ (g * affSubgroupA (Multiplicative.ofAdd t))) 0 :=
  by rfl

theorem leftInvariantDerivN_def (Ψ : Aff → ℂ) (g : Aff) :
    leftInvariantDerivN Ψ g = deriv (fun t : ℝ ↦ Ψ (g * affSubgroupN (Multiplicative.ofAdd t))) 0 :=
  by rfl

/-- `leftInvariantDerivA` is genuinely left-invariant: `L_A (Λ(g₀) Ψ) = Λ(g₀) (L_A Ψ)`. -/
theorem leftInvariantDerivA_leftRegularAction (g₀ g : Aff) (Ψ : Aff → ℂ) :
    leftInvariantDerivA (leftRegularAction g₀ Ψ) g = leftInvariantDerivA Ψ (g₀⁻¹ * g) := by
  simp only [leftInvariantDerivA_def, leftRegularAction_apply, mul_assoc]

/-- `leftInvariantDerivN` is genuinely left-invariant: `L_N (Λ(g₀) Ψ) = Λ(g₀) (L_N Ψ)`. -/
theorem leftInvariantDerivN_leftRegularAction (g₀ g : Aff) (Ψ : Aff → ℂ) :
    leftInvariantDerivN (leftRegularAction g₀ Ψ) g = leftInvariantDerivN Ψ (g₀⁻¹ * g) := by
  simp only [leftInvariantDerivN_def, leftRegularAction_apply, mul_assoc]

/-- Coordinate formula `L_A (Φ ∘ val) (a, b) = a ∂_a Φ(a, b)`. -/
theorem leftInvariantDerivA_coord {Φ : ℝ × ℝ → ℂ} {g : Aff}
    (hΦ : DifferentiableAt ℝ (fun a' : ℝ ↦ Φ (a', g.b)) g.a) :
    leftInvariantDerivA (fun h ↦ Φ h.val) g = (g.a : ℂ) * deriv (fun a' : ℝ ↦ Φ (a', g.b)) g.a := by
  rw [leftInvariantDerivA_def]
  have hfn : (fun t : ℝ ↦ Φ (g * affSubgroupA (Multiplicative.ofAdd t)).val) =
      fun t : ℝ ↦ Φ (g.a * Real.exp t, g.b) := by
    ext t; congr 1; exact Prod.ext (Aff.a_mul _ _)
      (by rw [← Aff.b_def, Aff.b_mul, b_affSubgroupA, mul_zero, zero_add])
  have h1 : HasDerivAt (fun t : ℝ ↦ g.a * Real.exp t) g.a 0 := by
    simpa using (Real.hasDerivAt_exp 0).const_mul g.a
  have hΦ' : HasDerivAt (fun a' : ℝ ↦ Φ (a', g.b))
      (deriv (fun a' : ℝ ↦ Φ (a', g.b)) g.a) (g.a * Real.exp 0) := by simpa using hΦ.hasDerivAt
  have h2 : HasDerivAt (fun t : ℝ ↦ Φ (g.a * Real.exp t, g.b))
      (g.a • deriv (fun a' : ℝ ↦ Φ (a', g.b)) g.a) 0 := by
    simpa [Function.comp_def] using hΦ'.scomp (0 : ℝ) h1
  rw [hfn, h2.deriv, real_smul]

/-- Coordinate formula `L_N (Φ ∘ val) (a, b) = a ∂_b Φ(a, b)`. -/
theorem leftInvariantDerivN_coord {Φ : ℝ × ℝ → ℂ} {g : Aff}
    (hΦ : DifferentiableAt ℝ (fun b' : ℝ ↦ Φ (g.a, b')) g.b) :
    leftInvariantDerivN (fun h ↦ Φ h.val) g = (g.a : ℂ) * deriv (fun b' : ℝ ↦ Φ (g.a, b')) g.b := by
  rw [leftInvariantDerivN_def]
  have hfn : (fun t : ℝ ↦ Φ (g * affSubgroupN (Multiplicative.ofAdd t)).val) =
      fun t : ℝ ↦ Φ (g.a, g.a * t + g.b) := by
    ext t; congr 1
    exact Prod.ext (by rw [← Aff.a_def, Aff.a_mul, a_affSubgroupN, mul_one]) (Aff.b_mul _ _)
  have h1 : HasDerivAt (fun t : ℝ ↦ g.a * t + g.b) g.a 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul g.a).add_const g.b
  have hΦ' : HasDerivAt (fun b' : ℝ ↦ Φ (g.a, b'))
      (deriv (fun b' : ℝ ↦ Φ (g.a, b')) g.b) (g.a * 0 + g.b) := by simpa using hΦ.hasDerivAt
  have h2 : HasDerivAt (fun t : ℝ ↦ Φ (g.a, g.a * t + g.b))
      (g.a • deriv (fun b' : ℝ ↦ Φ (g.a, b')) g.b) 0 := by
    simpa [Function.comp_def] using hΦ'.scomp (0 : ℝ) h1
  rw [hfn, h2.deriv, real_smul]

/-- Derived action of `A` under `affineActionFn 1`:
`d/dt|_{t=0} [ρ₁(A(t)⁻¹) f](x) = f(x) + x f'(x)`. -/
theorem derivedActionA_affineActionFn_one {f : ℝ → ℂ} {x : ℝ} (hf : DifferentiableAt ℝ f x) :
    deriv (fun t : ℝ ↦ affineActionFn 1 (affSubgroupA (Multiplicative.ofAdd t))⁻¹ f x) 0 =
      f x + (x : ℂ) * deriv f x := by
  have hfn : (fun t : ℝ ↦ affineActionFn 1 (affSubgroupA (Multiplicative.ofAdd t))⁻¹ f x) =
      (fun t : ℝ ↦ (Real.exp t : ℂ)) * (fun t : ℝ ↦ f (Real.exp t * x)) := by
    ext t; simp [affineActionFn_apply]
  have hexp : HasDerivAt (fun t : ℝ ↦ (Real.exp t : ℂ)) 1 0 := by
    simpa using (Real.hasDerivAt_exp 0).ofReal_comp
  have harg : HasDerivAt (fun t : ℝ ↦ Real.exp t * x) x 0 := by
    simpa using (Real.hasDerivAt_exp 0).mul_const x
  have hf' : HasDerivAt f (deriv f x) (Real.exp 0 * x) := by simpa using hf.hasDerivAt
  have hcomp : HasDerivAt (fun t : ℝ ↦ f (Real.exp t * x)) (x • deriv f x) 0 := by
    simpa [Function.comp_def] using hf'.scomp (0 : ℝ) harg
  rw [hfn, (hexp.mul hcomp).deriv, real_smul]; simp only [Real.exp_zero, ofReal_one, one_mul]

/-- Derived action of `N` under `affineActionFn 1`:
`d/dt|_{t=0} [ρ₁(N(t)⁻¹) f](x) = f'(x)`. -/
theorem derivedActionN_affineActionFn_one {f : ℝ → ℂ} {x : ℝ} (hf : DifferentiableAt ℝ f x) :
    deriv (fun t : ℝ ↦ affineActionFn 1 (affSubgroupN (Multiplicative.ofAdd t))⁻¹ f x) 0 =
      deriv f x := by
  have hfn : (fun t : ℝ ↦ affineActionFn 1 (affSubgroupN (Multiplicative.ofAdd t))⁻¹ f x) =
      fun t : ℝ ↦ f (x + t) := by ext t; simp [affineActionFn_apply]
  have harg : HasDerivAt (fun t : ℝ ↦ x + t) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add x
  have hf' : HasDerivAt f (deriv f x) (x + 0) := by simpa using hf.hasDerivAt
  have hcomp : HasDerivAt (fun t : ℝ ↦ f (x + t)) ((1 : ℝ) • deriv f x) 0 := by
    simpa [Function.comp_def] using hf'.scomp (0 : ℝ) harg
  rw [hfn, hcomp.deriv, one_smul]

/-- The Cauchy mother wavelet `w₀(x) = (x + i)⁻¹` is a null solution of `dρ_A + i dρ_N` at `p = 1`:
`(dρ_A + i dρ_N) w₀ = 0`. -/
theorem nullSolution_cauchyMotherWavelet (x : ℝ) :
    let w₀ : ℝ → ℂ := fun t ↦ ((t : ℂ) + I)⁻¹
    deriv (fun t : ℝ ↦ affineActionFn 1 (affSubgroupA (Multiplicative.ofAdd t))⁻¹ w₀ x) 0 +
      I * deriv (fun t : ℝ ↦ affineActionFn 1 (affSubgroupN (Multiplicative.ofAdd t))⁻¹ w₀ x) 0 =
        0 := by
  intro w₀
  have hne : (x : ℂ) + I ≠ 0 := fun h ↦ by simpa using congrArg Complex.im h
  have hder : HasDerivAt w₀ (-(((x : ℂ) + I) ^ 2)⁻¹) x :=
    ((((hasDerivAt_id (x : ℂ)).add_const I).inv hne).comp_ofReal).congr_deriv
      (by simp [neg_div, one_div])
  rw [derivedActionA_affineActionFn_one hder.differentiableAt,
    derivedActionN_affineActionFn_one hder.differentiableAt, hder.deriv]
  change ((x : ℂ) + I)⁻¹ + (x : ℂ) * (-(((x : ℂ) + I) ^ 2)⁻¹) +
    I * (-(((x : ℂ) + I) ^ 2)⁻¹) = 0
  field_simp [hne]; ring

end LieAlgebra

end Papers.arxiv_1011_3947
