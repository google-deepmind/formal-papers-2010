module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vladimir V. Kisil, "Covariant Transform", arXiv:1011.3947v2, https://arxiv.org/abs/1011.3947v2
(published in J. Phys.: Conf. Ser. 284 (2011), 012038, DOI: 10.1088/1742-6596/284/1/012038).
Original paper copyright (c) 2010 Vladimir V. Kisil, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties
(see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Mathlib.Analysis.Fourier.LpSpace
public import Papers.arxiv_1011_3947.AffineGroup
public import Papers.arxiv_1011_3947.OperatorExamples

import TauCeti.Analysis.Fourier.LpSpace

/-!
# Calderón Wavelet Admissibility and `L²(Aff)` Orthogonality Isometry

This module proves Calderón's reproducing energy theorem and admissible wavelet isometry for the
affine (`ax + b`) group `L²(ℝ)` representation `affineLpRep 2` from Vladimir V. Kisil,
*Covariant Transform* (`arXiv:1011.3947v2`, Example 6, eq. (3) and Example 7).

## Main declarations

* `Papers.«arxiv-1011.3947».IsTwoSidedAffAdmissible`: two-sided Calderón admissibility of a mother
  wavelet `ψ ∈ L²(ℝ)` on `Aff` (positive- and negative-frequency Calderón integrals are integrable
  and equal a common constant `c > 0`).
* `Papers.«arxiv-1011.3947».affineLp_calderon_energy`: two-sided Calderón energy decomposition on
  `L²(Aff, affHaar)` for all `f ∈ L²(ℝ)`.
* `Papers.«arxiv-1011.3947».affineLp_calderon_energy_posFreq`: one-sided Calderón energy identity
  on positive-frequency Hardy signals (`𝓕 f = 0` a.e. on `(-∞, 0)`).
* `Papers.«arxiv-1011.3947».affineLp_orthogonality_isometry`: Calderón wavelet orthogonality
  `∫_Aff ‖W_ψ f(g)‖² dg = c * ‖f‖²` and exact rescaled isometry for `(√c)⁻¹ • ψ`.
* `Papers.«arxiv-1011.3947».shannonAffWavelet`: concrete admissible Shannon-band mother wavelet
  with `c = 1`.

## Source correspondence

* Example 6 (`ex:wavelet`, lines 227–234, eq. (3) `eq:wavelet-transf`) & Example 7 (`ex:ax+b`,
  lines 265–270): `IsTwoSidedAffAdmissible`, `affineLp_calderon_energy`,
  `affineLp_calderon_energy_posFreq`, `affineLp_orthogonality_isometry`, `shannonAffWavelet`.
-/

@[expose] public section

namespace Papers.arxiv_1011_3947

open MeasureTheory Complex Filter Topology
open scoped ENNReal ComplexConjugate InnerProductSpace FourierTransform

section CalderonOrthogonality

private noncomputable abbrev affW (ψ f : Lp ℂ 2 (volume : Measure ℝ)) : Aff → ℂ :=
  covariantTransformRep (affineLpRep 2) (waveletFiducial ψ) f

private lemma affW_apply (ψ f : Lp ℂ 2 (volume : Measure ℝ)) (g : Aff) :
    affW ψ f g = ⟪f, affineLpRep 2 g ψ⟫_ℂ :=
  covariantTransformRep_waveletFiducial affineLpRep_inner ψ f g

private lemma continuous_affW (ψ f : Lp ℂ 2 (volume : Measure ℝ)) : Continuous (affW ψ f) := by
  have heq : affW ψ f = fun g : Aff ↦ ⟪f, affineLpRep 2 g ψ⟫_ℂ := by ext g; exact affW_apply ψ f g
  exact heq ▸ continuous_const.inner (continuous_affineLpRep_apply ENNReal.ofNat_ne_top ψ)

/-- Two-sided admissibility of a mother wavelet `ψ ∈ L²(ℝ)` on `Aff`: both positive- and
negative-frequency Calderón integrals are integrable and equal a common strictly positive
constant `c > 0`. -/
def IsTwoSidedAffAdmissible (ψ : Lp ℂ 2 (volume : Measure ℝ)) : Prop :=
  ∃ c : ℝ, 0 < c ∧
    IntegrableOn (fun ξ : ℝ ↦ ‖((𝓕 ψ : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ‖ ^ 2 / ξ)
      (Set.Ioi 0) (volume : Measure ℝ) ∧
    IntegrableOn (fun ξ : ℝ ↦ ‖((𝓕 ψ : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ‖ ^ 2 / (-ξ))
      (Set.Iio 0) (volume : Measure ℝ) ∧
    (∫ ξ in Set.Ioi (0 : ℝ),
      ‖((𝓕 ψ : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ‖ ^ 2 / ξ) = c ∧
    (∫ ξ in Set.Iio (0 : ℝ),
      ‖((𝓕 ψ : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ‖ ^ 2 / (-ξ)) = c

theorem isTwoSidedAffAdmissible_def (ψ : Lp ℂ 2 (volume : Measure ℝ)) :
    IsTwoSidedAffAdmissible ψ =
      ∃ c : ℝ, 0 < c ∧
        IntegrableOn (fun ξ : ℝ ↦ ‖((𝓕 ψ : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ‖ ^ 2 / ξ)
          (Set.Ioi 0) (volume : Measure ℝ) ∧
        IntegrableOn (fun ξ : ℝ ↦ ‖((𝓕 ψ : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ‖ ^ 2 / (-ξ))
          (Set.Iio 0) (volume : Measure ℝ) ∧
        (∫ ξ in Set.Ioi (0 : ℝ),
          ‖((𝓕 ψ : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ‖ ^ 2 / ξ) = c ∧
        (∫ ξ in Set.Iio (0 : ℝ),
          ‖((𝓕 ψ : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ‖ ^ 2 / (-ξ)) = c := rfl

@[simp, grind =]
theorem isTwoSidedAffAdmissible_iff {ψ : Lp ℂ 2 (volume : Measure ℝ)} :
    IsTwoSidedAffAdmissible ψ ↔
      ∃ c : ℝ, 0 < c ∧
        IntegrableOn (fun ξ : ℝ ↦ ‖((𝓕 ψ : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ‖ ^ 2 / ξ)
          (Set.Ioi 0) (volume : Measure ℝ) ∧
        IntegrableOn (fun ξ : ℝ ↦ ‖((𝓕 ψ : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ‖ ^ 2 / (-ξ))
          (Set.Iio 0) (volume : Measure ℝ) ∧
        (∫ ξ in Set.Ioi (0 : ℝ),
          ‖((𝓕 ψ : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ‖ ^ 2 / ξ) = c ∧
        (∫ ξ in Set.Iio (0 : ℝ),
          ‖((𝓕 ψ : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ‖ ^ 2 / (-ξ)) = c := Iff.rfl

/-- Any two-sided admissible mother wavelet on `Aff` satisfies global Lebesgue integrability of
`ξ ↦ ‖𝓕 ψ ξ‖² / |ξ|` on `ℝ`. -/
theorem IsTwoSidedAffAdmissible.integrable_div_abs {ψ : Lp ℂ 2 (volume : Measure ℝ)}
    (hψ : IsTwoSidedAffAdmissible ψ) :
    Integrable (fun ξ : ℝ ↦ ‖((𝓕 ψ : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ‖ ^ 2 / |ξ|)
      (volume : Measure ℝ) := by
  rcases hψ with ⟨_, _, hIoi, hIio, _, _⟩
  have hpos : IntegrableOn
      (fun ξ : ℝ ↦ ‖((𝓕 ψ : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ‖ ^ 2 / |ξ|)
      (Set.Ioi 0) volume :=
    hIoi.congr_fun (fun ξ hξ ↦ by dsimp only; rw [abs_of_pos hξ]) measurableSet_Ioi
  have hneg : IntegrableOn
      (fun ξ : ℝ ↦ ‖((𝓕 ψ : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ‖ ^ 2 / |ξ|)
      (Set.Iio 0) volume :=
    hIio.congr_fun (fun ξ hξ ↦ by dsimp only; rw [abs_of_neg hξ]) measurableSet_Iio
  have hcompl : IntegrableOn
      (fun ξ : ℝ ↦ ‖((𝓕 ψ : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ‖ ^ 2 / |ξ|)
      (Set.Ioi (0 : ℝ))ᶜ volume := by
    rw [Set.compl_Ioi]; exact hneg.congr_set_ae Iio_ae_eq_Iic.symm
  simpa [Set.union_compl_self] using hpos.union hcompl

private lemma integrable_norm_sq_l2 {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (u : Lp ℂ 2 μ) : Integrable (fun x : α ↦ ‖(u : α → ℂ) x‖ ^ 2) μ := by
  simpa only [inner_self_eq_norm_sq (𝕜 := ℂ)] using (L2.integrable_inner (𝕜 := ℂ) u u).re

private lemma l2_norm_sq_eq_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (u : Lp ℂ 2 μ) : ‖u‖ ^ 2 = ∫ x : α, ‖(u : α → ℂ) x‖ ^ 2 ∂μ := by
  have hre := congrArg RCLike.re (L2.inner_def (𝕜 := ℂ) u u)
  rw [inner_self_eq_norm_sq (𝕜 := ℂ), ← integral_re (L2.integrable_inner (𝕜 := ℂ) u u)] at hre
  simpa only [inner_self_eq_norm_sq (𝕜 := ℂ)] using hre

private lemma lintegral_ofReal_norm_sq_eq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (u : Lp ℂ 2 μ) :
    ∫⁻ x : α, ENNReal.ofReal (‖(u : α → ℂ) x‖ ^ 2) ∂μ = ENNReal.ofReal (‖u‖ ^ 2) := by
  rw [l2_norm_sq_eq_integral u, ofReal_integral_eq_lintegral_ofReal (integrable_norm_sq_l2 u)
    (Eventually.of_forall fun _ ↦ sq_nonneg _)]

private noncomputable def affCrossSpec (ψ f : Lp ℂ 2 (volume : Measure ℝ)) (a ξ : ℝ) : ℂ :=
  star (((𝓕 f : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ) *
    ((𝓕 ψ : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) (a * ξ)

private lemma memLp_fourier_dilate (u : Lp ℂ 2 (volume : Measure ℝ)) {a : ℝ} (ha : 0 < a) :
    MemLp (fun ξ : ℝ ↦ ((u : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) (a * ξ)) 2
      (volume : Measure ℝ) := by
  let g₀ : Aff := ⟨(a⁻¹, 0), inv_pos.mpr ha⟩
  have hc : (fun ξ : ℝ ↦ (u : ℝ → ℂ) (a * ξ)) =
      (((a ^ (1 / 2 : ℝ) : ℝ) : ℂ)⁻¹) • affineActionFn 2 g₀ u := by
    ext ξ; rw [Pi.smul_apply, affineActionFn_apply, smul_eq_mul]
    have hg0a : g₀⁻¹.a = a := by rw [Aff.a_inv]; simp [g₀]
    have hg0b : g₀⁻¹.b = 0 := by rw [Aff.b_inv]; simp [g₀]
    rw [hg0a, hg0b, add_zero, ENNReal.toReal_ofNat, ← mul_assoc,
      inv_mul_cancel₀ (ofReal_ne_zero.mpr (Real.rpow_pos_of_pos ha _).ne'), one_mul]
  exact hc ▸ ((memLp_affineActionFn_iff 2 g₀).2 (Lp.memLp u)).const_smul _

private lemma lintegral_slice_b_eq_of_ae_bound (ψ f : Lp ℂ 2 (volume : Measure ℝ))
    {M : ℝ} (hM : ∀ᵐ ξ ∂(volume : Measure ℝ), ‖((𝓕 f : Lp ℂ 2 volume) : ℝ → ℂ) ξ‖ ≤ M)
    {a : ℝ} (ha : 0 < a) :
    ∫⁻ b : ℝ, ENNReal.ofReal (‖affW ψ f ⟨(a, b), ha⟩‖ ^ 2) =
      ENNReal.ofReal a * ∫⁻ ξ : ℝ, ENNReal.ofReal
        (‖((𝓕 f : Lp ℂ 2 volume) : ℝ → ℂ) ξ‖ ^ 2 *
          ‖((𝓕 ψ : Lp ℂ 2 volume) : ℝ → ℂ) (a * ξ)‖ ^ 2) := by
  let Φ := affCrossSpec ψ f a
  have hΦ₁ : Integrable Φ volume :=
    ((Lp.memLp (𝓕 f)).star).integrable_mul (memLp_fourier_dilate (𝓕 ψ) ha)
  have hΦ₂ : MemLp Φ 2 volume := by
    refine ((memLp_fourier_dilate (𝓕 ψ) ha).norm.const_mul M).mono' hΦ₁.aestronglyMeasurable ?_
    filter_upwards [hM] with ξ hξ
    dsimp only [Φ, affCrossSpec]; rw [norm_mul, norm_star]
    exact mul_le_mul_of_nonneg_right hξ (norm_nonneg _)
  have hW_eq : ∀ b : ℝ, affW ψ f ⟨(a, b), ha⟩ = ((a ^ (1 / 2 : ℝ) : ℝ) : ℂ) * 𝓕 Φ b := fun b ↦ by
    let g : Aff := ⟨(a, b), ha⟩
    rw [affW_apply, ← (Lp.fourierTransformₗᵢ ℝ ℂ).inner_map_map]
    change ⟪(𝓕 f : Lp ℂ 2 volume), (𝓕 (affineLpRep 2 g ψ) : Lp ℂ 2 volume)⟫_ℂ = _
    rw [L2.inner_def]
    have hcongr : ∫ ξ : ℝ, ⟪((𝓕 f : Lp ℂ 2 volume) : ℝ → ℂ) ξ,
          ((𝓕 (affineLpRep 2 g ψ) : Lp ℂ 2 volume) : ℝ → ℂ) ξ⟫_ℂ =
        ∫ ξ : ℝ, ((a ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
          (cexp ((-2 * Real.pi * (b * ξ) : ℝ) * I) * Φ ξ) := by
      refine integral_congr_ae ?_
      filter_upwards [fourier_affineLpRep g ψ] with ξ hξ
      rw [hξ, RCLike.inner_apply, Aff.a_mk, Aff.b_mk]; dsimp only [Φ, affCrossSpec]
      have hexp : (-2 * (Real.pi : ℂ) * I * (b : ℂ) * (ξ : ℂ) : ℂ) =
          ((-2 * Real.pi * (b * ξ) : ℝ) : ℂ) * I := by push_cast; ring
      rw [hexp]; change _ * star _ = _; ring
    rw [hcongr, integral_const_mul, Real.fourier_eq']
    simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul]
  have hexp : (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 := by norm_num
  have hpt : ∀ b : ℝ, ENNReal.ofReal (‖affW ψ f ⟨(a, b), ha⟩‖ ^ 2) =
      ENNReal.ofReal a * ENNReal.ofReal (‖𝓕 Φ b‖ ^ 2) := fun b ↦ by
    rw [hW_eq b, norm_mul, mul_pow, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg ha.le _), ← Real.rpow_natCast,
      ← Real.rpow_mul ha.le, hexp, Real.rpow_one, ENNReal.ofReal_mul ha.le]
  simp_rw [hpt]
  have hcont : Continuous (𝓕 Φ) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (by simp only [innerₗ_apply_apply]; fun_prop) hΦ₁
  have hm_b : Measurable (fun b : ℝ ↦ ENNReal.ofReal (‖𝓕 Φ b‖ ^ 2)) :=
    ENNReal.measurable_ofReal.comp (hcont.norm.pow 2).measurable
  rw [lintegral_const_mul (ENNReal.ofReal a) hm_b]
  congr 1
  have hae₁ : (fun b : ℝ ↦ ENNReal.ofReal (‖𝓕 Φ b‖ ^ 2)) =ᵐ[volume]
      fun b : ℝ ↦ ENNReal.ofReal (‖((𝓕 (hΦ₂.toLp Φ) : Lp ℂ 2 volume) : ℝ → ℂ) b‖ ^ 2) := by
    filter_upwards [hΦ₁.coeFn_fourier_toLp hΦ₂] with b hb; rw [hb]
  have hae₂ : (fun ξ : ℝ ↦ ENNReal.ofReal (‖(hΦ₂.toLp Φ : ℝ → ℂ) ξ‖ ^ 2)) =ᵐ[volume]
      fun ξ : ℝ ↦ ENNReal.ofReal (‖((𝓕 f : Lp ℂ 2 volume) : ℝ → ℂ) ξ‖ ^ 2 *
        ‖((𝓕 ψ : Lp ℂ 2 volume) : ℝ → ℂ) (a * ξ)‖ ^ 2) := by
    filter_upwards [hΦ₂.coeFn_toLp] with ξ hξ
    rw [hξ]; dsimp only [Φ, affCrossSpec]; rw [norm_mul, norm_star, mul_pow]
  have hpl : ‖(𝓕 (hΦ₂.toLp Φ) : Lp ℂ 2 volume)‖ = ‖hΦ₂.toLp Φ‖ :=
    (Lp.fourierTransformₗᵢ ℝ ℂ).norm_map (hΦ₂.toLp Φ)
  rw [lintegral_congr_ae hae₁, lintegral_ofReal_norm_sq_eq, hpl,
    ← lintegral_ofReal_norm_sq_eq, lintegral_congr_ae hae₂]

private lemma setLIntegral_calderon_pos {H : ℝ → ℝ} (hHm : Measurable H) {ξ : ℝ} (hξ : 0 < ξ) :
    ∫⁻ a in Set.Ioi (0 : ℝ), ENNReal.ofReal (H (a * ξ) / a) =
      ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (H u / u) := by
  let G : ℝ → ℝ≥0∞ := fun u ↦ ENNReal.ofReal (H u / u)
  have hGm : Measurable G := ENNReal.measurable_ofReal.comp (hHm.div measurable_id)
  have hmap_vol : Measure.map (fun a : ℝ ↦ ξ * a) (volume : Measure ℝ) =
      ENNReal.ofReal ξ⁻¹ • (volume : Measure ℝ) := by
    simpa [smul_eq_mul, abs_of_pos (inv_pos.mpr hξ)] using
      Measure.map_addHaar_smul (volume : Measure ℝ) hξ.ne'
  have hpre : (fun a : ℝ ↦ ξ * a) ⁻¹' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
    ext a; simp [mul_pos_iff_of_pos_left hξ]
  have hmap : ∫⁻ a in Set.Ioi (0 : ℝ), G (ξ * a) =
      ENNReal.ofReal ξ⁻¹ * ∫⁻ u in Set.Ioi (0 : ℝ), G u := by
    have hsm := setLIntegral_map (μ := (volume : Measure ℝ)) (s := Set.Ioi (0 : ℝ))
      (f := G) (g := fun a : ℝ ↦ ξ * a) measurableSet_Ioi hGm (measurable_const_mul ξ)
    rw [hpre, hmap_vol, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul] at hsm
    exact hsm.symm
  have hlhs : ∫⁻ a in Set.Ioi (0 : ℝ), G (ξ * a) =
      ENNReal.ofReal ξ⁻¹ * ∫⁻ a in Set.Ioi (0 : ℝ), ENNReal.ofReal (H (a * ξ) / a) := by
    have hpt : ∀ a : ℝ, G (ξ * a) = ENNReal.ofReal ξ⁻¹ * ENNReal.ofReal (H (a * ξ) / a) := by
      intro a; dsimp only [G]
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hξ.le), mul_comm ξ a]; congr 1; ring
    simp_rw [hpt]
    exact lintegral_const_mul _
      (ENNReal.measurable_ofReal.comp ((hHm.comp (measurable_id.mul_const ξ)).div measurable_id))
  rw [hlhs] at hmap
  exact (ENNReal.mul_right_inj (ENNReal.ofReal_pos.mpr (inv_pos.mpr hξ)).ne'
    ENNReal.ofReal_ne_top).mp hmap

private lemma setLIntegral_calderon_neg {H : ℝ → ℝ} (hHm : Measurable H) {ξ : ℝ} (hξ : ξ < 0) :
    ∫⁻ a in Set.Ioi (0 : ℝ), ENNReal.ofReal (H (a * ξ) / a) =
      ∫⁻ u in Set.Iio (0 : ℝ), ENNReal.ofReal (H u / (-u)) := by
  have h1 := setLIntegral_calderon_pos (hHm.comp measurable_neg) (neg_pos.mpr hξ)
  have hcongr : ∀ a : ℝ, ENNReal.ofReal ((H ∘ Neg.neg) (a * -ξ) / a) =
      ENNReal.ofReal (H (a * ξ) / a) := fun a ↦ by simp only [Function.comp_apply]; congr 2; ring
  simp_rw [hcongr] at h1; rw [h1]
  have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Set.Iio (0 : ℝ) = Set.Ioi (0 : ℝ) := by ext u; simp
  have hmap := setLIntegral_map (μ := (volume : Measure ℝ)) (s := Set.Iio (0 : ℝ))
    (f := fun u : ℝ ↦ ENNReal.ofReal (H u / (-u))) (g := (Neg.neg : ℝ → ℝ))
    measurableSet_Iio (ENNReal.measurable_ofReal.comp (hHm.div measurable_neg)) measurable_neg
  rw [(Measure.measurePreserving_neg (volume : Measure ℝ)).map_eq, hpre] at hmap
  simpa [neg_neg] using hmap.symm

private noncomputable def calderonRHS (ψ f : Lp ℂ 2 (volume : Measure ℝ)) : ℝ≥0∞ :=
  (∫⁻ u in Set.Ioi (0 : ℝ),
      ENNReal.ofReal (‖((𝓕 ψ : Lp ℂ 2 volume) : ℝ → ℂ) u‖ ^ 2 / u)) *
    (∫⁻ ξ in Set.Ioi (0 : ℝ), ENNReal.ofReal (‖((𝓕 f : Lp ℂ 2 volume) : ℝ → ℂ) ξ‖ ^ 2)) +
  (∫⁻ u in Set.Iio (0 : ℝ),
      ENNReal.ofReal (‖((𝓕 ψ : Lp ℂ 2 volume) : ℝ → ℂ) u‖ ^ 2 / (-u))) *
    (∫⁻ ξ in Set.Iio (0 : ℝ), ENNReal.ofReal (‖((𝓕 f : Lp ℂ 2 volume) : ℝ → ℂ) ξ‖ ^ 2))

private lemma lintegral_wavelet_eq_of_ae_bound (ψ f : Lp ℂ 2 (volume : Measure ℝ))
    {M : ℝ} (hM : ∀ᵐ ξ ∂(volume : Measure ℝ), ‖((𝓕 f : Lp ℂ 2 volume) : ℝ → ℂ) ξ‖ ≤ M) :
    ∫⁻ g : Aff, ENNReal.ofReal (‖affW ψ f g‖ ^ 2) ∂affHaar = calderonRHS ψ f := by
  let ψ_hat := (Lp.memLp (𝓕 ψ)).aestronglyMeasurable.mk ((𝓕 ψ : Lp ℂ 2 volume) : ℝ → ℂ)
  let f_hat := (Lp.memLp (𝓕 f)).aestronglyMeasurable.mk ((𝓕 f : Lp ℂ 2 volume) : ℝ → ℂ)
  have hψ_mk := (Lp.memLp (𝓕 ψ)).aestronglyMeasurable.ae_eq_mk
  have hf_mk := (Lp.memLp (𝓕 f)).aestronglyMeasurable.ae_eq_mk
  have hψ_m : Measurable (fun u : ℝ ↦ ‖ψ_hat u‖ ^ 2) :=
    ((Lp.memLp (𝓕 ψ)).aestronglyMeasurable.measurable_mk.norm).pow_const 2
  have hf_m : Measurable (fun ξ : ℝ ↦ ‖f_hat ξ‖ ^ 2) :=
    ((Lp.memLp (𝓕 f)).aestronglyMeasurable.measurable_mk.norm).pow_const 2
  have hW_m : Measurable (fun g : Aff ↦ ENNReal.ofReal (‖affW ψ f g‖ ^ 2)) :=
    ENNReal.measurable_ofReal.comp (((continuous_affW ψ f).norm).pow 2).measurable
  rw [affHaar_lintegral_eq_prod hW_m]
  have ha_congr : ∫⁻ a in Set.Ioi (0 : ℝ), ∫⁻ b : ℝ, ENNReal.ofReal (a ^ 2)⁻¹ *
        (if ha : 0 < a then ENNReal.ofReal (‖affW ψ f ⟨(a, b), ha⟩‖ ^ 2) else 0) =
      ∫⁻ a in Set.Ioi (0 : ℝ), ∫⁻ ξ : ℝ,
        ENNReal.ofReal (‖f_hat ξ‖ ^ 2) * ENNReal.ofReal (‖ψ_hat (a * ξ)‖ ^ 2 / a) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun a ha ↦ ?_
    have ha0 : 0 < a := ha; simp only [ha0, ↓reduceDIte]
    have hbm : Measurable (fun b : ℝ ↦ ENNReal.ofReal (‖affW ψ f ⟨(a, b), ha0⟩‖ ^ 2)) :=
      hW_m.comp (Aff.measurableEmbedding_val.measurable_comp_iff.mp
        (measurable_const.prodMk measurable_id))
    rw [lintegral_const_mul _ hbm, lintegral_slice_b_eq_of_ae_bound ψ f hM ha0, ← mul_assoc]
    have ha_mul : ENNReal.ofReal (a ^ 2)⁻¹ * ENNReal.ofReal a = ENNReal.ofReal a⁻¹ := by
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (sq_nonneg a))]; congr 1; field_simp [ha0.ne']
    have hqmp := QuasiMeasurePreserving.of_map_le_smul (measurable_const_mul a) (by
      simpa [smul_eq_mul, abs_of_pos (inv_pos.mpr ha0)] using
        (Measure.map_addHaar_smul (volume : Measure ℝ) ha0.ne').le)
    have hξ_ae : (fun ξ : ℝ ↦ ENNReal.ofReal (‖((𝓕 f : Lp ℂ 2 volume) : ℝ → ℂ) ξ‖ ^ 2 *
          ‖((𝓕 ψ : Lp ℂ 2 volume) : ℝ → ℂ) (a * ξ)‖ ^ 2)) =ᵐ[volume]
        fun ξ : ℝ ↦ ENNReal.ofReal (‖f_hat ξ‖ ^ 2 * ‖ψ_hat (a * ξ)‖ ^ 2) := by
      filter_upwards [hf_mk, hqmp.ae_eq_comp hψ_mk] with ξ h1 h2
      dsimp only [Function.comp_def] at h2; rw [h1, h2]
    have hm_ξ : Measurable (fun ξ : ℝ ↦ ENNReal.ofReal (‖f_hat ξ‖ ^ 2 * ‖ψ_hat (a * ξ)‖ ^ 2)) :=
      ENNReal.measurable_ofReal.comp (hf_m.mul (hψ_m.comp (measurable_const_mul a)))
    rw [ha_mul, lintegral_congr_ae hξ_ae, ← lintegral_const_mul (ENNReal.ofReal a⁻¹) hm_ξ]
    refine lintegral_congr fun ξ ↦ ?_
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr ha0.le), ← ENNReal.ofReal_mul (sq_nonneg _)]
    congr 1; ring
  rw [ha_congr, lintegral_lintegral_swap ((ENNReal.measurable_ofReal.comp
    (hf_m.comp measurable_snd)).mul (ENNReal.measurable_ofReal.comp
      ((hψ_m.comp (measurable_fst.mul measurable_snd)).div measurable_fst))).aemeasurable]
  let innerA : ℝ → ℝ≥0∞ := fun ξ ↦
    ∫⁻ a in Set.Ioi (0 : ℝ), ENNReal.ofReal (‖ψ_hat (a * ξ)‖ ^ 2 / a)
  have hpull : ∀ ξ : ℝ, (∫⁻ a in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (‖f_hat ξ‖ ^ 2) * ENNReal.ofReal (‖ψ_hat (a * ξ)‖ ^ 2 / a)) =
      ENNReal.ofReal (‖f_hat ξ‖ ^ 2) * innerA ξ := fun ξ ↦
    lintegral_const_mul (ENNReal.ofReal (‖f_hat ξ‖ ^ 2))
      (ENNReal.measurable_ofReal.comp ((hψ_m.comp (measurable_id.mul_const ξ)).div measurable_id))
  simp_rw [hpull]
  rw [← lintegral_add_compl _ (measurableSet_Ioi (a := (0 : ℝ))), Set.compl_Ioi,
    setLIntegral_congr Iio_ae_eq_Iic.symm]
  have hf_m' : Measurable (fun ξ : ℝ ↦ ENNReal.ofReal (‖f_hat ξ‖ ^ 2)) :=
    ENNReal.measurable_ofReal.comp hf_m
  have hpos_eq : ∫⁻ ξ in Set.Ioi (0 : ℝ), ENNReal.ofReal (‖f_hat ξ‖ ^ 2) * innerA ξ =
      (∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (‖ψ_hat u‖ ^ 2 / u)) *
        ∫⁻ ξ in Set.Ioi (0 : ℝ), ENNReal.ofReal (‖f_hat ξ‖ ^ 2) := by
    have hfun : ∀ ξ ∈ Set.Ioi (0 : ℝ), ENNReal.ofReal (‖f_hat ξ‖ ^ 2) * innerA ξ =
        (∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (‖ψ_hat u‖ ^ 2 / u)) *
          ENNReal.ofReal (‖f_hat ξ‖ ^ 2) := fun ξ hξ ↦ by
      rw [mul_comm]; dsimp only [innerA]; rw [setLIntegral_calderon_pos hψ_m hξ]
    rw [setLIntegral_congr_fun measurableSet_Ioi hfun, lintegral_const_mul _ hf_m']
  have hneg_eq : ∫⁻ ξ in Set.Iio (0 : ℝ), ENNReal.ofReal (‖f_hat ξ‖ ^ 2) * innerA ξ =
      (∫⁻ u in Set.Iio (0 : ℝ), ENNReal.ofReal (‖ψ_hat u‖ ^ 2 / (-u))) *
        ∫⁻ ξ in Set.Iio (0 : ℝ), ENNReal.ofReal (‖f_hat ξ‖ ^ 2) := by
    have hfun : ∀ ξ ∈ Set.Iio (0 : ℝ), ENNReal.ofReal (‖f_hat ξ‖ ^ 2) * innerA ξ =
        (∫⁻ u in Set.Iio (0 : ℝ), ENNReal.ofReal (‖ψ_hat u‖ ^ 2 / (-u))) *
          ENNReal.ofReal (‖f_hat ξ‖ ^ 2) := fun ξ hξ ↦ by
      rw [mul_comm]; dsimp only [innerA]; rw [setLIntegral_calderon_neg hψ_m hξ]
    rw [setLIntegral_congr_fun measurableSet_Iio hfun, lintegral_const_mul _ hf_m']
  rw [hpos_eq, hneg_eq, calderonRHS]
  have h1 : ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (‖ψ_hat u‖ ^ 2 / u) =
      ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (‖((𝓕 ψ : Lp ℂ 2 volume) : ℝ → ℂ) u‖ ^ 2 / u) :=
    lintegral_congr_ae (ae_restrict_of_ae (by filter_upwards [hψ_mk] with u hu; rw [hu]))
  have h2 : ∫⁻ u in Set.Iio (0 : ℝ), ENNReal.ofReal (‖ψ_hat u‖ ^ 2 / (-u)) =
      ∫⁻ u in Set.Iio (0 : ℝ), ENNReal.ofReal (‖((𝓕 ψ : Lp ℂ 2 volume) : ℝ → ℂ) u‖ ^ 2 / (-u)) :=
    lintegral_congr_ae (ae_restrict_of_ae (by filter_upwards [hψ_mk] with u hu; rw [hu]))
  have h3 : ∫⁻ ξ in Set.Ioi (0 : ℝ), ENNReal.ofReal (‖f_hat ξ‖ ^ 2) =
      ∫⁻ ξ in Set.Ioi (0 : ℝ), ENNReal.ofReal (‖((𝓕 f : Lp ℂ 2 volume) : ℝ → ℂ) ξ‖ ^ 2) :=
    lintegral_congr_ae (ae_restrict_of_ae (by filter_upwards [hf_mk] with ξ hξ; rw [hξ]))
  have h4 : ∫⁻ ξ in Set.Iio (0 : ℝ), ENNReal.ofReal (‖f_hat ξ‖ ^ 2) =
      ∫⁻ ξ in Set.Iio (0 : ℝ), ENNReal.ofReal (‖((𝓕 f : Lp ℂ 2 volume) : ℝ → ℂ) ξ‖ ^ 2) :=
    lintegral_congr_ae (ae_restrict_of_ae (by filter_upwards [hf_mk] with ξ hξ; rw [hξ]))
  rw [h1, h2, h3, h4]

private noncomputable def freqCutoffFn (f : Lp ℂ 2 (volume : Measure ℝ)) (n : ℕ) : ℝ → ℂ :=
  let F_hat := (Lp.memLp (𝓕 f : Lp ℂ 2 volume)).aestronglyMeasurable.mk
    ((𝓕 f : Lp ℂ 2 volume) : ℝ → ℂ)
  {ξ : ℝ | ‖F_hat ξ‖ ≤ (n : ℝ)}.indicator F_hat

private lemma memLp_freqCutoffFn (f : Lp ℂ 2 (volume : Measure ℝ)) (n : ℕ) :
    MemLp (freqCutoffFn f n) 2 (volume : Measure ℝ) := by
  have hm := (Lp.memLp (𝓕 f : Lp ℂ 2 volume)).aestronglyMeasurable.measurable_mk
  refine (Lp.memLp (𝓕 f : Lp ℂ 2 volume)).mono
    (hm.indicator (measurableSet_le hm.norm measurable_const)).aestronglyMeasurable ?_
  filter_upwards [(Lp.memLp (𝓕 f : Lp ℂ 2 volume)).aestronglyMeasurable.ae_eq_mk] with ξ hξ
  rw [freqCutoffFn, hξ]; exact norm_indicator_le_norm_self _ ξ

private noncomputable def freqCutoff (f : Lp ℂ 2 (volume : Measure ℝ)) (n : ℕ) :
    Lp ℂ 2 (volume : Measure ℝ) :=
  (Lp.fourierTransformₗᵢ ℝ ℂ).symm ((memLp_freqCutoffFn f n).toLp (freqCutoffFn f n))

private lemma fourier_freqCutoff_ae (f : Lp ℂ 2 (volume : Measure ℝ)) (n : ℕ) :
    ((𝓕 (freqCutoff f n) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume] freqCutoffFn f n := by
  have h : (𝓕 (freqCutoff f n) : Lp ℂ 2 (volume : Measure ℝ)) =
      (memLp_freqCutoffFn f n).toLp (freqCutoffFn f n) :=
    (Lp.fourierTransformₗᵢ ℝ ℂ).apply_symm_apply _
  rw [h]; exact (memLp_freqCutoffFn f n).coeFn_toLp

private lemma ae_bound_fourier_freqCutoff (f : Lp ℂ 2 (volume : Measure ℝ)) (n : ℕ) :
    ∀ᵐ ξ ∂(volume : Measure ℝ),
      ‖((𝓕 (freqCutoff f n) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ‖ ≤ (n : ℝ) := by
  filter_upwards [fourier_freqCutoff_ae f n] with ξ hξ
  rw [hξ, freqCutoffFn]
  by_cases h : ‖(Lp.memLp (𝓕 f : Lp ℂ 2 volume)).aestronglyMeasurable.mk
      ((𝓕 f : Lp ℂ 2 volume) : ℝ → ℂ) ξ‖ ≤ (n : ℝ)
  · rw [Set.indicator_of_mem h]; exact h
  · rw [Set.indicator_of_notMem h, norm_zero]; positivity

private lemma tendsto_norm_sub_freqCutoff (f : Lp ℂ 2 (volume : Measure ℝ)) :
    Tendsto (fun n : ℕ ↦ ‖f - freqCutoff f n‖) atTop (𝓝 0) := by
  let F_hat := (Lp.memLp (𝓕 f : Lp ℂ 2 volume)).aestronglyMeasurable.mk
    ((𝓕 f : Lp ℂ 2 volume) : ℝ → ℂ)
  have hF_mk := (Lp.memLp (𝓕 f : Lp ℂ 2 volume)).aestronglyMeasurable.ae_eq_mk
  have hF_m := (Lp.memLp (𝓕 f : Lp ℂ 2 volume)).aestronglyMeasurable.measurable_mk
  have hdom : Integrable (fun ξ : ℝ ↦ ‖F_hat ξ‖ ^ 2) volume :=
    (integrable_norm_sq_l2 (𝓕 f)).congr (by filter_upwards [hF_mk] with ξ hξ; rw [hξ])
  have hsq_eq : ∀ n : ℕ, ‖f - freqCutoff f n‖ ^ 2 =
      ∫ ξ : ℝ, ‖F_hat ξ - freqCutoffFn f n ξ‖ ^ 2 := fun n ↦ by
    have hplan : ‖f - freqCutoff f n‖ = ‖(𝓕 f : Lp ℂ 2 volume) - 𝓕 (freqCutoff f n)‖ := by
      rw [← (Lp.fourierTransformₗᵢ ℝ ℂ).norm_map (f - freqCutoff f n), map_sub]; rfl
    rw [hplan, l2_norm_sq_eq_integral]; refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (𝓕 f : Lp ℂ 2 volume) (𝓕 (freqCutoff f n)), hF_mk,
      fourier_freqCutoff_ae f n] with ξ h1 h2 h3; rw [h1, Pi.sub_apply, h2, h3]
  have hdct := tendsto_integral_of_dominated_convergence
      (F := fun (n : ℕ) (ξ : ℝ) ↦ ‖F_hat ξ - freqCutoffFn f n ξ‖ ^ 2)
      (f := fun _ : ℝ ↦ (0 : ℝ)) (bound := fun ξ : ℝ ↦ ‖F_hat ξ‖ ^ 2)
      (fun n ↦ (((hF_m.sub (hF_m.indicator (measurableSet_le hF_m.norm
        measurable_const))).norm).pow_const 2).aestronglyMeasurable)
      hdom (fun n ↦ Eventually.of_forall fun ξ ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        change ‖F_hat ξ - {t : ℝ | ‖F_hat t‖ ≤ (n : ℝ)}.indicator F_hat ξ‖ ^ 2 ≤ ‖F_hat ξ‖ ^ 2
        by_cases h : ‖F_hat ξ‖ ≤ (n : ℝ)
        · rw [Set.indicator_of_mem h, sub_self, norm_zero, zero_pow two_ne_zero]; exact sq_nonneg _
        · rw [Set.indicator_of_notMem h, sub_zero])
      (Eventually.of_forall fun ξ ↦ tendsto_const_nhds.congr' (by
        filter_upwards [Filter.eventually_ge_atTop ⌈‖F_hat ξ‖⌉₊] with n hn
        have hle : ‖F_hat ξ‖ ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
        change (0 : ℝ) = ‖F_hat ξ - {t : ℝ | ‖F_hat t‖ ≤ (n : ℝ)}.indicator F_hat ξ‖ ^ 2
        rw [Set.indicator_of_mem hle, sub_self, norm_zero, zero_pow two_ne_zero]))
  rw [integral_zero] at hdct
  have htend' : Tendsto (fun n : ℕ ↦ ‖f - freqCutoff f n‖ ^ 2) atTop (𝓝 0) := by
    simpa only [← hsq_eq] using hdct
  have hsqrt : Tendsto (fun n : ℕ ↦ Real.sqrt (‖f - freqCutoff f n‖ ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
    (Real.continuous_sqrt.continuousAt.tendsto).comp htend'
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt

private lemma tendsto_setLIntegral_freqCutoff (f : Lp ℂ 2 (volume : Measure ℝ)) {E : Set ℝ} :
    Tendsto (fun n : ℕ ↦ ∫⁻ ξ in E,
        ENNReal.ofReal (‖((𝓕 (freqCutoff f n) : Lp ℂ 2 volume) : ℝ → ℂ) ξ‖ ^ 2)) atTop
      (𝓝 (∫⁻ ξ in E, ENNReal.ofReal (‖((𝓕 f : Lp ℂ 2 volume) : ℝ → ℂ) ξ‖ ^ 2))) := by
  let F_hat := (Lp.memLp (𝓕 f : Lp ℂ 2 volume)).aestronglyMeasurable.mk
    ((𝓕 f : Lp ℂ 2 volume) : ℝ → ℂ)
  have hF_mk := (Lp.memLp (𝓕 f : Lp ℂ 2 volume)).aestronglyMeasurable.ae_eq_mk
  have hF_m := (Lp.memLp (𝓕 f : Lp ℂ 2 volume)).aestronglyMeasurable.measurable_mk
  let φ : ℕ → ℝ → ℝ≥0∞ := fun n ξ ↦ ENNReal.ofReal (‖freqCutoffFn f n ξ‖ ^ 2)
  have hφ_m : ∀ n, Measurable (φ n) := fun n ↦ ENNReal.measurable_ofReal.comp
    (((hF_m.indicator (measurableSet_le hF_m.norm measurable_const)).norm).pow_const 2)
  have hmono : Monotone φ := fun m n hmn ξ ↦ by
    dsimp only [φ, freqCutoffFn]
    by_cases hm : ‖F_hat ξ‖ ≤ (m : ℝ)
    · rw [Set.indicator_of_mem hm, Set.indicator_of_mem (hm.trans (by exact_mod_cast hmn))]
    · rw [Set.indicator_of_notMem hm, norm_zero, zero_pow two_ne_zero, ENNReal.ofReal_zero]
      exact zero_le
  have hiSup : ∀ ξ : ℝ, (⨆ n, φ n ξ) = ENNReal.ofReal (‖F_hat ξ‖ ^ 2) := fun ξ ↦
    le_antisymm (iSup_le fun n ↦ ENNReal.ofReal_le_ofReal
      (pow_le_pow_left₀ (norm_nonneg _) (norm_indicator_le_norm_self _ _) 2))
      (le_iSup_of_le ⌈‖F_hat ξ‖⌉₊ (by
        have hmem : ξ ∈ {t : ℝ | ‖F_hat t‖ ≤ (⌈‖F_hat ξ‖⌉₊ : ℝ)} := Nat.le_ceil ‖F_hat ξ‖
        dsimp only [φ, freqCutoffFn]; rw [Set.indicator_of_mem hmem]))
  have hlim := tendsto_atTop_iSup (f := fun n ↦ ∫⁻ ξ in E, φ n ξ)
    (fun m n hmn ↦ lintegral_mono (hmono hmn))
  rw [← lintegral_iSup hφ_m hmono] at hlim; simp_rw [hiSup] at hlim
  have heq_n : ∀ n, (∫⁻ ξ in E,
      ENNReal.ofReal (‖((𝓕 (freqCutoff f n) : Lp ℂ 2 volume) : ℝ → ℂ) ξ‖ ^ 2)) =
      ∫⁻ ξ in E, φ n ξ := fun n ↦ lintegral_congr_ae (ae_restrict_of_ae
        (by filter_upwards [fourier_freqCutoff_ae f n] with ξ hξ; dsimp [φ]; rw [hξ]))
  have heq_f : (∫⁻ ξ in E, ENNReal.ofReal (‖F_hat ξ‖ ^ 2)) =
      ∫⁻ ξ in E, ENNReal.ofReal (‖((𝓕 f : Lp ℂ 2 volume) : ℝ → ℂ) ξ‖ ^ 2) :=
    lintegral_congr_ae (ae_restrict_of_ae (by filter_upwards [hF_mk] with ξ hξ; rw [hξ]))
  simp_rw [heq_n]; rwa [heq_f] at hlim

private lemma ae_zero_freqCutoff_and_sub {f : Lp ℂ 2 (volume : Measure ℝ)} {E : Set ℝ}
    (h0 : ∀ᵐ ξ ∂(volume.restrict E), ((𝓕 f : Lp ℂ 2 volume) : ℝ → ℂ) ξ = 0) (n : ℕ) :
    (∀ᵐ ξ ∂(volume.restrict E), ((𝓕 (freqCutoff f n) : Lp ℂ 2 volume) : ℝ → ℂ) ξ = 0) ∧
    (∀ᵐ ξ ∂(volume.restrict E),
      ((𝓕 (f - freqCutoff f n) : Lp ℂ 2 volume) : ℝ → ℂ) ξ = 0) := by
  have hsub_F : (𝓕 (f - freqCutoff f n) : Lp ℂ 2 volume) = 𝓕 f - 𝓕 (freqCutoff f n) :=
    map_sub (Lp.fourierTransformₗᵢ ℝ ℂ) f (freqCutoff f n)
  have hn : ∀ᵐ ξ ∂(volume.restrict E), ((𝓕 (freqCutoff f n) : Lp ℂ 2 volume) : ℝ → ℂ) ξ = 0 := by
    filter_upwards [h0, ae_restrict_of_ae (fourier_freqCutoff_ae f n),
      ae_restrict_of_ae (Lp.memLp (𝓕 f : Lp ℂ 2 volume)).aestronglyMeasurable.ae_eq_mk]
      with ξ h1 h2 h3
    rw [h2, freqCutoffFn]
    have hmk : (Lp.memLp (𝓕 f : Lp ℂ 2 volume)).aestronglyMeasurable.mk
        ((𝓕 f : Lp ℂ 2 volume) : ℝ → ℂ) ξ = 0 := h3.symm.trans h1
    by_cases hle : ‖(Lp.memLp (𝓕 f : Lp ℂ 2 volume)).aestronglyMeasurable.mk
        ((𝓕 f : Lp ℂ 2 volume) : ℝ → ℂ) ξ‖ ≤ (n : ℝ)
    · rw [Set.indicator_of_mem hle, hmk]
    · rw [Set.indicator_of_notMem hle]
  refine ⟨hn, ?_⟩
  filter_upwards [h0, hn,
    ae_restrict_of_ae (hsub_F ▸ Lp.coeFn_sub (𝓕 f : Lp ℂ 2 volume) (𝓕 (freqCutoff f n)))]
    with ξ h1 h2 h3; rw [h3, Pi.sub_apply, h1, h2, sub_zero]

private lemma tendsto_mul_setLIntegral_freqCutoff {C : ℝ≥0∞} {f : Lp ℂ 2 (volume : Measure ℝ)}
    {E : Set ℝ}
    (hC : C ≠ ⊤ ∨ ∀ᵐ ξ ∂(volume.restrict E), ((𝓕 f : Lp ℂ 2 volume) : ℝ → ℂ) ξ = 0) :
    Tendsto (fun n : ℕ ↦ C * ∫⁻ ξ in E,
        ENNReal.ofReal (‖((𝓕 (freqCutoff f n) : Lp ℂ 2 volume) : ℝ → ℂ) ξ‖ ^ 2)) atTop
      (𝓝 (C * ∫⁻ ξ in E, ENNReal.ofReal (‖((𝓕 f : Lp ℂ 2 volume) : ℝ → ℂ) ξ‖ ^ 2))) ∧
    Tendsto (fun n : ℕ ↦ C * ∫⁻ ξ in E,
        ENNReal.ofReal (‖((𝓕 (f - freqCutoff f n) : Lp ℂ 2 volume) : ℝ → ℂ) ξ‖ ^ 2)) atTop
      (𝓝 0) := by
  rcases hC with hfin | hzero
  · refine ⟨ENNReal.Tendsto.const_mul (tendsto_setLIntegral_freqCutoff f) (Or.inr hfin), ?_⟩
    have hnorm : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (‖f - freqCutoff f n‖ ^ 2)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun n : ℕ ↦ ‖f - freqCutoff f n‖ ^ 2) atTop (𝓝 0) := by
        simpa using (tendsto_norm_sub_freqCutoff f).pow 2
      have h1 : Tendsto (ENNReal.ofReal ∘ fun n : ℕ ↦ ‖f - freqCutoff f n‖ ^ 2) atTop
          (𝓝 (ENNReal.ofReal 0)) := ENNReal.continuous_ofReal.continuousAt.tendsto.comp h0
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using h1
    have hmul0 : Tendsto (fun n : ℕ ↦ C * ENNReal.ofReal (‖f - freqCutoff f n‖ ^ 2))
        atTop (𝓝 0) := by
      simpa only [mul_zero] using ENNReal.Tendsto.const_mul hnorm (Or.inr hfin)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmul0
      (fun _ ↦ zero_le) fun n ↦ ?_
    refine mul_le_mul_right ((setLIntegral_le_lintegral _ _).trans_eq ?_) C
    have hpl : ‖(𝓕 (f - freqCutoff f n) : Lp ℂ 2 volume)‖ = ‖f - freqCutoff f n‖ :=
      (Lp.fourierTransformₗᵢ ℝ ℂ).norm_map _
    rw [lintegral_ofReal_norm_sq_eq, hpl]
  · have hlint0 : ∀ {u : Lp ℂ 2 (volume : Measure ℝ)},
        (∀ᵐ ξ ∂(volume.restrict E), ((𝓕 u : Lp ℂ 2 volume) : ℝ → ℂ) ξ = 0) →
        ∫⁻ ξ in E, ENNReal.ofReal (‖((𝓕 u : Lp ℂ 2 volume) : ℝ → ℂ) ξ‖ ^ 2) = 0 := fun hu ↦ by
      rw [← lintegral_zero (μ := volume.restrict E)]; refine lintegral_congr_ae ?_
      filter_upwards [hu] with ξ hξ; rw [hξ, norm_zero, zero_pow two_ne_zero, ENNReal.ofReal_zero]
    refine ⟨?_, ?_⟩
    · simp_rw [fun n ↦ hlint0 (ae_zero_freqCutoff_and_sub hzero n).1, hlint0 hzero, mul_zero]
      exact tendsto_const_nhds
    · simp_rw [fun n ↦ hlint0 (ae_zero_freqCutoff_and_sub hzero n).2, mul_zero]
      exact tendsto_const_nhds

private lemma lintegral_wavelet_le_calderonRHS (ψ f : Lp ℂ 2 (volume : Measure ℝ))
    (hpos : (∫⁻ u in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (‖((𝓕 ψ : Lp ℂ 2 volume) : ℝ → ℂ) u‖ ^ 2 / u)) ≠ ⊤ ∨
      ∀ᵐ ξ ∂(volume.restrict (Set.Ioi 0)), ((𝓕 f : Lp ℂ 2 volume) : ℝ → ℂ) ξ = 0)
    (hneg : (∫⁻ u in Set.Iio (0 : ℝ),
        ENNReal.ofReal (‖((𝓕 ψ : Lp ℂ 2 volume) : ℝ → ℂ) u‖ ^ 2 / (-u))) ≠ ⊤ ∨
      ∀ᵐ ξ ∂(volume.restrict (Set.Iio 0)), ((𝓕 f : Lp ℂ 2 volume) : ℝ → ℂ) ξ = 0) :
    ∫⁻ g : Aff, ENNReal.ofReal (‖affW ψ f g‖ ^ 2) ∂affHaar ≤ calderonRHS ψ f := by
  have hpt : ∀ g : Aff, ENNReal.ofReal (‖affW ψ f g‖ ^ 2) =
      liminf (fun n : ℕ ↦ ENNReal.ofReal (‖affW ψ (freqCutoff f n) g‖ ^ 2)) atTop := fun g ↦ by
    refine (Filter.Tendsto.liminf_eq (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((Metric.tendsto_nhds.mpr fun ε hε ↦ ?_).norm.pow 2))).symm
    have h0 : Tendsto (fun n : ℕ ↦ ‖f - freqCutoff f n‖ * ‖ψ‖) atTop (𝓝 0) := by
      simpa using (tendsto_norm_sub_freqCutoff f).mul_const ‖ψ‖
    filter_upwards [h0.eventually (eventually_lt_nhds hε)] with n hn
    rw [dist_eq_norm, affW_apply, affW_apply, ← inner_sub_left]
    exact (norm_inner_le_norm _ _).trans_lt (by rwa [norm_sub_rev, affineLpRep_norm 2 g ψ])
  simp_rw [hpt]
  calc ∫⁻ g : Aff, liminf (fun n ↦ ENNReal.ofReal (‖affW ψ (freqCutoff f n) g‖ ^ 2)) atTop ∂affHaar
      ≤ liminf (fun n ↦ ∫⁻ g : Aff, ENNReal.ofReal (‖affW ψ (freqCutoff f n) g‖ ^ 2) ∂affHaar)
          atTop := lintegral_liminf_le fun n ↦
            ENNReal.measurable_ofReal.comp
              (((continuous_affW ψ (freqCutoff f n)).norm).pow 2).measurable
    _ = liminf (fun n ↦ calderonRHS ψ (freqCutoff f n)) atTop := by
        congr 1; ext n
        exact lintegral_wavelet_eq_of_ae_bound ψ (freqCutoff f n) (ae_bound_fourier_freqCutoff f n)
    _ = calderonRHS ψ f :=
        ((tendsto_mul_setLIntegral_freqCutoff hpos).1.add
          (tendsto_mul_setLIntegral_freqCutoff hneg).1).liminf_eq

private lemma lintegral_wavelet_eq_calderonRHS (ψ f : Lp ℂ 2 (volume : Measure ℝ))
    (hpos : (∫⁻ u in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (‖((𝓕 ψ : Lp ℂ 2 volume) : ℝ → ℂ) u‖ ^ 2 / u)) ≠ ⊤ ∨
      ∀ᵐ ξ ∂(volume.restrict (Set.Ioi 0)), ((𝓕 f : Lp ℂ 2 volume) : ℝ → ℂ) ξ = 0)
    (hneg : (∫⁻ u in Set.Iio (0 : ℝ),
        ENNReal.ofReal (‖((𝓕 ψ : Lp ℂ 2 volume) : ℝ → ℂ) u‖ ^ 2 / (-u))) ≠ ⊤ ∨
      ∀ᵐ ξ ∂(volume.restrict (Set.Iio 0)), ((𝓕 f : Lp ℂ 2 volume) : ℝ → ℂ) ξ = 0) :
    ∫⁻ g : Aff, ENNReal.ofReal (‖affW ψ f g‖ ^ 2) ∂affHaar = calderonRHS ψ f := by
  have hle := lintegral_wavelet_le_calderonRHS ψ f hpos hneg
  refine le_antisymm hle ?_
  let L := ∫⁻ g : Aff, ENNReal.ofReal (‖affW ψ f g‖ ^ 2) ∂affHaar
  have hfin_term : ∀ {C : ℝ≥0∞} {E : Set ℝ},
      (C ≠ ⊤ ∨ ∀ᵐ ξ ∂(volume.restrict E), ((𝓕 f : Lp ℂ 2 volume) : ℝ → ℂ) ξ = 0) →
      C * ∫⁻ ξ in E, ENNReal.ofReal (‖((𝓕 f : Lp ℂ 2 volume) : ℝ → ℂ) ξ‖ ^ 2) < ⊤ := by
    intro C E hC; rcases hC with hfin | hz
    · exact ENNReal.mul_lt_top hfin.lt_top (lt_of_le_of_lt (setLIntegral_le_lintegral _ _)
        (by rw [lintegral_ofReal_norm_sq_eq]; exact ENNReal.ofReal_lt_top))
    · have h0 : ∫⁻ ξ in E, ENNReal.ofReal (‖((𝓕 f : Lp ℂ 2 volume) : ℝ → ℂ) ξ‖ ^ 2) = 0 := by
        rw [← lintegral_zero (μ := volume.restrict E)]; refine lintegral_congr_ae ?_
        filter_upwards [hz] with ξ hξ; rw [hξ, norm_zero, zero_pow two_ne_zero, ENNReal.ofReal_zero]
      rw [h0, mul_zero]; exact ENNReal.zero_lt_top
  have hL_lt : L < ⊤ := lt_of_le_of_lt hle (ENNReal.add_lt_top.mpr ⟨hfin_term hpos, hfin_term hneg⟩)
  have hrem_tend : Tendsto (fun n : ℕ ↦ calderonRHS ψ (f - freqCutoff f n)) atTop (𝓝 0) := by
    have h := (tendsto_mul_setLIntegral_freqCutoff hpos).2.add
      (tendsto_mul_setLIntegral_freqCutoff hneg).2
    rwa [add_zero] at h
  have heps : ∀ ε : ℝ, 0 < ε → calderonRHS ψ f ≤ ENNReal.ofReal (1 + ε) * L := fun ε hε ↦ by
    have hstep : ∀ n : ℕ, calderonRHS ψ (freqCutoff f n) ≤
        ENNReal.ofReal (1 + ε) * L +
          ENNReal.ofReal (1 + ε⁻¹) * calderonRHS ψ (f - freqCutoff f n) := fun n ↦ by
      rw [← lintegral_wavelet_eq_of_ae_bound ψ (freqCutoff f n) (ae_bound_fourier_freqCutoff f n)]
      have hWf : Measurable (fun g : Aff ↦ ENNReal.ofReal (‖affW ψ f g‖ ^ 2)) :=
        ENNReal.measurable_ofReal.comp (((continuous_affW ψ f).norm).pow 2).measurable
      have hWr : Measurable (fun g : Aff ↦
          ENNReal.ofReal (‖affW ψ (f - freqCutoff f n) g‖ ^ 2)) :=
        ENNReal.measurable_ofReal.comp
          (((continuous_affW ψ (f - freqCutoff f n)).norm).pow 2).measurable
      have hpt : ∀ g : Aff, ENNReal.ofReal (‖affW ψ (freqCutoff f n) g‖ ^ 2) ≤
          ENNReal.ofReal (1 + ε) * ENNReal.ofReal (‖affW ψ f g‖ ^ 2) +
          ENNReal.ofReal (1 + ε⁻¹) * ENNReal.ofReal (‖affW ψ (f - freqCutoff f n) g‖ ^ 2) :=
        fun g ↦ by
        have htri : ‖affW ψ (freqCutoff f n) g‖ ≤
            ‖affW ψ f g‖ + ‖affW ψ (f - freqCutoff f n) g‖ := by
          have heq : affW ψ (freqCutoff f n) g = affW ψ f g - affW ψ (f - freqCutoff f n) g := by
            rw [affW_apply, affW_apply, affW_apply, ← inner_sub_left, sub_sub_cancel]
          exact heq ▸ norm_sub_le _ _
        have hsq : ‖affW ψ (freqCutoff f n) g‖ ^ 2 ≤ (1 + ε) * ‖affW ψ f g‖ ^ 2 +
            (1 + ε⁻¹) * ‖affW ψ (f - freqCutoff f n) g‖ ^ 2 := by
          have h1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
          have h2 : ε * (‖affW ψ f g‖ + ‖affW ψ (f - freqCutoff f n) g‖) ^ 2 ≤
              ε * ((1 + ε) * ‖affW ψ f g‖ ^ 2 +
                (1 + ε⁻¹) * ‖affW ψ (f - freqCutoff f n) g‖ ^ 2) := by
            have hid : ε * ((1 + ε) * ‖affW ψ f g‖ ^ 2 +
                (1 + ε⁻¹) * ‖affW ψ (f - freqCutoff f n) g‖ ^ 2) -
                ε * (‖affW ψ f g‖ + ‖affW ψ (f - freqCutoff f n) g‖) ^ 2 =
                (ε * ‖affW ψ f g‖ - ‖affW ψ (f - freqCutoff f n) g‖) ^ 2 := by
              field_simp [hε.ne']; ring
            linarith [sq_nonneg (ε * ‖affW ψ f g‖ - ‖affW ψ (f - freqCutoff f n) g‖)]
          exact h1.trans (le_of_mul_le_mul_left h2 hε)
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        exact ENNReal.ofReal_le_ofReal hsq
      calc ∫⁻ g : Aff, ENNReal.ofReal (‖affW ψ (freqCutoff f n) g‖ ^ 2) ∂affHaar
          ≤ _ := lintegral_mono hpt
        _ = ENNReal.ofReal (1 + ε) * L + ENNReal.ofReal (1 + ε⁻¹) *
            ∫⁻ g : Aff, ENNReal.ofReal (‖affW ψ (f - freqCutoff f n) g‖ ^ 2) ∂affHaar := by
            rw [lintegral_add_left (hWf.const_mul _), lintegral_const_mul _ hWf,
              lintegral_const_mul _ hWr]
        _ ≤ _ := add_le_add le_rfl (mul_le_mul_right
            (lintegral_wavelet_le_calderonRHS ψ (f - freqCutoff f n)
              (hpos.imp id fun hz ↦ (ae_zero_freqCutoff_and_sub hz n).2)
              (hneg.imp id fun hz ↦ (ae_zero_freqCutoff_and_sub hz n).2)) _)
    have hrhs_tend : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 + ε) * L +
        ENNReal.ofReal (1 + ε⁻¹) * calderonRHS ψ (f - freqCutoff f n)) atTop
        (𝓝 (ENNReal.ofReal (1 + ε) * L)) := by
      simpa using tendsto_const_nhds.add
        (ENNReal.Tendsto.const_mul hrem_tend (Or.inr ENNReal.ofReal_ne_top))
    exact le_of_tendsto_of_tendsto ((tendsto_mul_setLIntegral_freqCutoff hpos).1.add
      (tendsto_mul_setLIntegral_freqCutoff hneg).1) hrhs_tend (Eventually.of_forall hstep)
  have htend_one : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (1 + ((k : ℝ) + 1)⁻¹) * L) atTop (𝓝 L) := by
    have h0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) + ((k : ℝ) + 1)⁻¹) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
    have h1 : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (1 + ((k : ℝ) + 1)⁻¹)) atTop (𝓝 1) := by
      have hc : Tendsto (ENNReal.ofReal ∘ fun k : ℕ ↦ (1 : ℝ) + ((k : ℝ) + 1)⁻¹) atTop
          (𝓝 (ENNReal.ofReal 1)) := ENNReal.continuous_ofReal.continuousAt.tendsto.comp h0
      simpa only [Function.comp_def, ENNReal.ofReal_one] using hc
    simpa using ENNReal.Tendsto.mul_const h1 (Or.inr hL_lt.ne)
  exact le_of_tendsto_of_tendsto tendsto_const_nhds htend_one
    (Eventually.of_forall fun k ↦ heps (((k : ℝ) + 1)⁻¹) (by positivity))

private lemma memLp_and_integral_of_lintegral_eq (ψ f : Lp ℂ 2 (volume : Measure ℝ))
    {R : ℝ} (hR : 0 ≤ R)
    (hl : ∫⁻ g : Aff, ENNReal.ofReal (‖affW ψ f g‖ ^ 2) ∂affHaar = ENNReal.ofReal R) :
    MemLp (affW ψ f) 2 affHaar ∧ ∫ g : Aff, ‖affW ψ f g‖ ^ 2 ∂affHaar = R := by
  have henorm : (fun g : Aff ↦ ‖affW ψ f g‖ₑ ^ (2 : ℝ)) =
      fun g : Aff ↦ ENNReal.ofReal (‖affW ψ f g‖ ^ 2) := by
    ext g; rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two,
      Real.rpow_two]
  have hmem : MemLp (affW ψ f) 2 affHaar := by
    rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
      (continuous_affW ψ f).aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat, one_div]; rw [henorm, hl]
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top
  refine ⟨hmem, ?_⟩
  have hint : Integrable (fun g : Aff ↦ ‖affW ψ f g‖ ^ 2) affHaar := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      hmem.integrable_norm_rpow (by norm_num) ENNReal.ofNat_ne_top
  have hof : ENNReal.ofReal (∫ g : Aff, ‖affW ψ f g‖ ^ 2 ∂affHaar) = ENNReal.ofReal R := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    exact hl
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ sq_nonneg _) hR).mp hof

/-- **Two-sided Calderón energy theorem on `Aff`**: when both positive- and negative-frequency
Calderón integrals of `ψ ∈ L²(ℝ)` are finite, the `L²(Aff, affHaar)` energy of every `f ∈ L²(ℝ)`
splits into positive- and negative-frequency `L²` energies weighted by the two Calderón constants.
-/
theorem affineLp_calderon_energy {ψ : Lp ℂ 2 (volume : Measure ℝ)}
    (hIoi : IntegrableOn (fun ξ : ℝ ↦ ‖((𝓕 ψ : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ‖ ^ 2 / ξ)
      (Set.Ioi 0) (volume : Measure ℝ))
    (hIio : IntegrableOn (fun ξ : ℝ ↦ ‖((𝓕 ψ : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ‖ ^ 2 / (-ξ))
      (Set.Iio 0) (volume : Measure ℝ))
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    MemLp (covariantTransformRep (affineLpRep 2) (waveletFiducial ψ) f) 2 affHaar ∧
      ∫ g : Aff, ‖covariantTransformRep (affineLpRep 2) (waveletFiducial ψ) f g‖ ^ 2 ∂affHaar =
        (∫ u in Set.Ioi (0 : ℝ),
            ‖((𝓕 ψ : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) u‖ ^ 2 / u) *
          (∫ ξ in Set.Ioi (0 : ℝ),
            ‖((𝓕 f : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ‖ ^ 2) +
        (∫ u in Set.Iio (0 : ℝ),
            ‖((𝓕 ψ : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) u‖ ^ 2 / (-u)) *
          (∫ ξ in Set.Iio (0 : ℝ),
            ‖((𝓕 f : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ‖ ^ 2) := by
  have hf_int := integrable_norm_sq_l2 (𝓕 f)
  have hc_pos := (ofReal_integral_eq_lintegral_ofReal hIoi ((ae_restrict_iff' measurableSet_Ioi).mpr
    (Eventually.of_forall fun u (hu : 0 < u) ↦ div_nonneg (sq_nonneg _) hu.le))).symm
  have hc_neg := (ofReal_integral_eq_lintegral_ofReal hIio ((ae_restrict_iff' measurableSet_Iio).mpr
    (Eventually.of_forall fun u (hu : u < 0) ↦ div_nonneg (sq_nonneg _) (neg_pos.mpr hu).le))).symm
  have hf_pos := (ofReal_integral_eq_lintegral_ofReal (hf_int.integrableOn (s := Set.Ioi 0))
    (Eventually.of_forall fun _ ↦ sq_nonneg _)).symm
  have hf_neg := (ofReal_integral_eq_lintegral_ofReal (hf_int.integrableOn (s := Set.Iio 0))
    (Eventually.of_forall fun _ ↦ sq_nonneg _)).symm
  have hcp_nn : 0 ≤ ∫ u in Set.Ioi (0 : ℝ), ‖((𝓕 ψ : Lp ℂ 2 volume) : ℝ → ℂ) u‖ ^ 2 / u :=
    setIntegral_nonneg measurableSet_Ioi fun u hu ↦ div_nonneg (sq_nonneg _) (le_of_lt hu)
  have hcn_nn : 0 ≤ ∫ u in Set.Iio (0 : ℝ), ‖((𝓕 ψ : Lp ℂ 2 volume) : ℝ → ℂ) u‖ ^ 2 / (-u) :=
    setIntegral_nonneg measurableSet_Iio fun u hu ↦ div_nonneg (sq_nonneg _) (neg_pos.mpr hu).le
  have hfp_nn : 0 ≤ ∫ ξ in Set.Ioi (0 : ℝ), ‖((𝓕 f : Lp ℂ 2 volume) : ℝ → ℂ) ξ‖ ^ 2 :=
    setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ sq_nonneg _
  have hfn_nn : 0 ≤ ∫ ξ in Set.Iio (0 : ℝ), ‖((𝓕 f : Lp ℂ 2 volume) : ℝ → ℂ) ξ‖ ^ 2 :=
    setIntegral_nonneg measurableSet_Iio fun _ _ ↦ sq_nonneg _
  refine memLp_and_integral_of_lintegral_eq ψ f
    (add_nonneg (mul_nonneg hcp_nn hfp_nn) (mul_nonneg hcn_nn hfn_nn)) ?_
  rw [lintegral_wavelet_eq_calderonRHS ψ f (Or.inl (hc_pos ▸ ENNReal.ofReal_ne_top))
      (Or.inl (hc_neg ▸ ENNReal.ofReal_ne_top)),
    calderonRHS, hc_pos, hc_neg, hf_pos, hf_neg, ← ENNReal.ofReal_mul hcp_nn,
    ← ENNReal.ofReal_mul hcn_nn,
    ← ENNReal.ofReal_add (mul_nonneg hcp_nn hfp_nn) (mul_nonneg hcn_nn hfn_nn)]

/-- **One-sided Calderón energy theorem on positive-frequency Hardy signals (`H²₊`)**: when `ψ` has
finite positive-frequency Calderón integral and `𝓕 f = 0` almost everywhere on `(-∞, 0)`, the
`L²(Aff, affHaar)` wavelet energy equals `(∫_{u > 0} ‖𝓕 ψ u‖² / u du) * ‖f‖²`. -/
theorem affineLp_calderon_energy_posFreq {ψ f : Lp ℂ 2 (volume : Measure ℝ)}
    (hIoi : IntegrableOn (fun ξ : ℝ ↦ ‖((𝓕 ψ : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ‖ ^ 2 / ξ)
      (Set.Ioi 0) (volume : Measure ℝ))
    (hf_neg : ∀ᵐ ξ ∂(volume.restrict (Set.Iio (0 : ℝ))),
      ((𝓕 f : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ = 0) :
    MemLp (covariantTransformRep (affineLpRep 2) (waveletFiducial ψ) f) 2 affHaar ∧
      ∫ g : Aff, ‖covariantTransformRep (affineLpRep 2) (waveletFiducial ψ) f g‖ ^ 2 ∂affHaar =
        (∫ u in Set.Ioi (0 : ℝ),
          ‖((𝓕 ψ : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) u‖ ^ 2 / u) * ‖f‖ ^ 2 := by
  have hc_pos := (ofReal_integral_eq_lintegral_ofReal hIoi ((ae_restrict_iff' measurableSet_Ioi).mpr
    (Eventually.of_forall fun u (hu : 0 < u) ↦ div_nonneg (sq_nonneg _) hu.le))).symm
  have hcp_nn : 0 ≤ ∫ u in Set.Ioi (0 : ℝ), ‖((𝓕 ψ : Lp ℂ 2 volume) : ℝ → ℂ) u‖ ^ 2 / u :=
    setIntegral_nonneg measurableSet_Ioi fun u hu ↦ div_nonneg (sq_nonneg _) (le_of_lt hu)
  have hf_neg0 : ∫⁻ ξ in Set.Iio (0 : ℝ),
      ENNReal.ofReal (‖((𝓕 f : Lp ℂ 2 volume) : ℝ → ℂ) ξ‖ ^ 2) = 0 := by
    rw [← lintegral_zero (μ := volume.restrict (Set.Iio (0 : ℝ)))]; refine lintegral_congr_ae ?_
    filter_upwards [hf_neg] with ξ hξ; rw [hξ, norm_zero, zero_pow two_ne_zero, ENNReal.ofReal_zero]
  have hf_pos : ∫⁻ ξ in Set.Ioi (0 : ℝ),
      ENNReal.ofReal (‖((𝓕 f : Lp ℂ 2 volume) : ℝ → ℂ) ξ‖ ^ 2) = ENNReal.ofReal (‖f‖ ^ 2) := by
    have htot := lintegral_ofReal_norm_sq_eq (𝓕 f)
    have hnorm : ‖(𝓕 f : Lp ℂ 2 volume)‖ = ‖f‖ := (Lp.fourierTransformₗᵢ ℝ ℂ).norm_map f
    rw [← lintegral_add_compl _ measurableSet_Ioi, Set.compl_Ioi,
      setLIntegral_congr Iio_ae_eq_Iic.symm, hf_neg0, add_zero, hnorm] at htot
    exact htot
  refine memLp_and_integral_of_lintegral_eq ψ f (mul_nonneg hcp_nn (sq_nonneg _)) ?_
  rw [lintegral_wavelet_eq_calderonRHS ψ f (Or.inl (hc_pos ▸ ENNReal.ofReal_ne_top))
      (Or.inr hf_neg),
    calderonRHS, hc_pos, hf_pos, hf_neg0, mul_zero, add_zero, ← ENNReal.ofReal_mul hcp_nn]

/-- **Calderón wavelet orthogonality and rescaled isometry on `Aff`**: for any two-sided
admissible mother wavelet `ψ ∈ L²(ℝ)` (`IsTwoSidedAffAdmissible ψ`), there is a strictly positive
Calderón constant `c > 0` such that for every `f ∈ L²(ℝ)`, the affine covariant transform with
`waveletFiducial ψ` belongs to `L²(Aff, affHaar)` with squared `L²` norm `c * ‖f‖²`, and rescaling
`ψ` by `(√c)⁻¹` yields an exact `L²(ℝ) → L²(Aff, affHaar)` wavelet isometry (`= ‖f‖²`). -/
theorem affineLp_orthogonality_isometry {ψ : Lp ℂ 2 (volume : Measure ℝ)}
    (hψ : IsTwoSidedAffAdmissible ψ) :
    ∃ c : ℝ, 0 < c ∧
      (∀ f : Lp ℂ 2 (volume : Measure ℝ),
        MemLp (covariantTransformRep (affineLpRep 2) (waveletFiducial ψ) f) 2 affHaar ∧
        ∫ g : Aff,
          ‖covariantTransformRep (affineLpRep 2) (waveletFiducial ψ) f g‖ ^ 2 ∂affHaar =
            c * ‖f‖ ^ 2) ∧
      (∀ f : Lp ℂ 2 (volume : Measure ℝ),
        MemLp (covariantTransformRep (affineLpRep 2)
            (waveletFiducial (((Real.sqrt c)⁻¹ : ℝ) • ψ)) f) 2 affHaar ∧
        ∫ g : Aff,
          ‖covariantTransformRep (affineLpRep 2)
            (waveletFiducial (((Real.sqrt c)⁻¹ : ℝ) • ψ)) f g‖ ^ 2 ∂affHaar = ‖f‖ ^ 2) := by
  rcases hψ with ⟨c, hc, hIoi, hIio, hc_pos, hc_neg⟩
  have hmain : ∀ f : Lp ℂ 2 (volume : Measure ℝ),
      MemLp (affW ψ f) 2 affHaar ∧ ∫ g : Aff, ‖affW ψ f g‖ ^ 2 ∂affHaar = c * ‖f‖ ^ 2 := fun f ↦ by
    obtain ⟨hmem, heq⟩ := affineLp_calderon_energy hIoi hIio f
    refine ⟨hmem, heq.trans ?_⟩
    rw [hc_pos, hc_neg, ← mul_add]
    have hcompl : ∫ ξ in Set.Iio (0 : ℝ), ‖((𝓕 f : Lp ℂ 2 volume) : ℝ → ℂ) ξ‖ ^ 2 =
        ∫ ξ in (Set.Ioi (0 : ℝ))ᶜ, ‖((𝓕 f : Lp ℂ 2 volume) : ℝ → ℂ) ξ‖ ^ 2 := by
      rw [Set.compl_Ioi]; exact setIntegral_congr_set Iio_ae_eq_Iic
    have hnorm : ‖(𝓕 f : Lp ℂ 2 volume)‖ = ‖f‖ := (Lp.fourierTransformₗᵢ ℝ ℂ).norm_map f
    rw [hcompl, integral_add_compl measurableSet_Ioi (integrable_norm_sq_l2 (𝓕 f)),
      ← l2_norm_sq_eq_integral (𝓕 f), hnorm]
  refine ⟨c, hc, hmain, fun f ↦ ?_⟩
  have hfn : covariantTransformRep (affineLpRep 2) (waveletFiducial (((Real.sqrt c)⁻¹ : ℝ) • ψ)) f =
      ((Real.sqrt c)⁻¹ : ℝ) • affW ψ f := by
    ext g
    rw [Pi.smul_apply, affW, covariantTransformRep_apply, covariantTransformRep_apply,
      waveletFiducial_apply, waveletFiducial_apply, inner_smul_right_eq_smul]
  rw [hfn]
  refine ⟨(hmain f).1.const_smul _, ?_⟩
  have hnorm : (fun g : Aff ↦ ‖(((Real.sqrt c)⁻¹ : ℝ) • affW ψ f) g‖ ^ 2) =
      fun g : Aff ↦ c⁻¹ * ‖affW ψ f g‖ ^ 2 := by
    ext g
    rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg c)),
      mul_pow, inv_pow, Real.sq_sqrt hc.le]
  rw [hnorm, integral_const_mul, (hmain f).2, inv_mul_cancel_left₀ hc.ne']

/-- Fourier profile `|ξ|^{1/2} 1_{[-2,-1] ∪ [1,2]}` of the admissible Shannon-band mother wavelet.
-/
noncomputable def shannonSpecFun (ξ : ℝ) : ℂ :=
  (Set.Icc (-2 : ℝ) (-1) ∪ Set.Icc (1 : ℝ) 2).indicator (fun t ↦ ((|t| ^ (1 / 2 : ℝ) : ℝ) : ℂ)) ξ

theorem memLp_shannonSpecFun : MemLp shannonSpecFun 2 (volume : Measure ℝ) := by
  have hm : Measurable shannonSpecFun :=
    (Complex.measurable_ofReal.comp ((continuous_abs.rpow_const fun _ ↦
      Or.inr (by positivity)).measurable)).indicator (measurableSet_Icc.union measurableSet_Icc)
  have hdom : MemLp ((Set.Icc (-2 : ℝ) 2).indicator (fun _ : ℝ ↦ (2 : ℝ))) 2
      (volume : Measure ℝ) :=
    memLp_indicator_const 2 measurableSet_Icc.nullMeasurableSet (2 : ℝ)
      (Or.inr measure_Icc_lt_top.ne)
  refine hdom.mono' hm.aestronglyMeasurable (Eventually.of_forall fun ξ ↦ ?_)
  dsimp only [shannonSpecFun]
  by_cases h : ξ ∈ Set.Icc (-2 : ℝ) (-1) ∪ Set.Icc (1 : ℝ) 2
  · have hIcc : ξ ∈ Set.Icc (-2 : ℝ) 2 := by
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
    rw [Set.indicator_of_mem h, Set.indicator_of_mem hIcc, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg ξ) _)]
    calc |ξ| ^ (1 / 2 : ℝ) ≤ (4 : ℝ) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (abs_nonneg ξ) (abs_le.mpr ⟨by linarith [hIcc.1], by linarith [hIcc.2]⟩)
            (by positivity)
      _ = 2 := by norm_num
  · rw [Set.indicator_of_notMem h, norm_zero]
    by_cases hIcc : ξ ∈ Set.Icc (-2 : ℝ) 2
    · rw [Set.indicator_of_mem hIcc]; norm_num
    · rw [Set.indicator_of_notMem hIcc]

/-- Concrete two-sided admissible mother wavelet on `Aff` whose Fourier transform equals `|ξ|^{1/2}`
on the symmetric dyadic band `[-2, -1] ∪ [1, 2]` and vanishes elsewhere, achieving Calderón
constant `c = 1`. -/
noncomputable def shannonAffWavelet : Lp ℂ 2 (volume : Measure ℝ) :=
  (Lp.fourierTransformₗᵢ ℝ ℂ).symm (memLp_shannonSpecFun.toLp shannonSpecFun)

/-- `shannonAffWavelet` satisfies `IsTwoSidedAffAdmissible` (with Calderón constant `c = 1`). -/
theorem isTwoSidedAffAdmissible_shannonAffWavelet :
    IsTwoSidedAffAdmissible shannonAffWavelet := by
  have hF : ((𝓕 shannonAffWavelet : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume]
      shannonSpecFun := by
    have h : (𝓕 shannonAffWavelet : Lp ℂ 2 (volume : Measure ℝ)) =
        memLp_shannonSpecFun.toLp shannonSpecFun :=
      (Lp.fourierTransformₗᵢ ℝ ℂ).apply_symm_apply _
    rw [h]; exact memLp_shannonSpecFun.coeFn_toLp
  have hexp : (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 := by norm_num
  have hae_pos : (fun ξ : ℝ ↦
        ‖((𝓕 shannonAffWavelet : Lp ℂ 2 volume) : ℝ → ℂ) ξ‖ ^ 2 / ξ)
          =ᵐ[volume.restrict (Set.Ioi 0)]
      (Set.Icc (1 : ℝ) 2).indicator (fun _ ↦ (1 : ℝ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_restrict_of_ae hF] with ξ hξ hFξ
    have hξ0 : 0 < ξ := hξ; rw [hFξ, shannonSpecFun]
    by_cases h12 : ξ ∈ Set.Icc (1 : ℝ) 2
    · rw [Set.indicator_of_mem (Or.inr h12), Set.indicator_of_mem h12, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg ξ) _), abs_of_pos hξ0,
        ← Real.rpow_natCast, ← Real.rpow_mul hξ0.le, hexp, Real.rpow_one, div_self hξ0.ne']
    · have hnot : ξ ∉ Set.Icc (-2 : ℝ) (-1) ∪ Set.Icc (1 : ℝ) 2 := by
        rintro (⟨_, h2⟩ | h); · linarith
        · exact h12 h
      rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem h12, norm_zero,
        zero_pow two_ne_zero, zero_div]
  have hae_neg : (fun ξ : ℝ ↦
        ‖((𝓕 shannonAffWavelet : Lp ℂ 2 volume) : ℝ → ℂ) ξ‖ ^ 2 / (-ξ))
          =ᵐ[volume.restrict (Set.Iio 0)]
      (Set.Icc (-2 : ℝ) (-1)).indicator (fun _ ↦ (1 : ℝ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Iio, ae_restrict_of_ae hF] with ξ hξ hFξ
    have hξ0 : ξ < 0 := hξ; have hξ' : 0 < -ξ := neg_pos.mpr hξ0; rw [hFξ, shannonSpecFun]
    by_cases h12 : ξ ∈ Set.Icc (-2 : ℝ) (-1)
    · rw [Set.indicator_of_mem (Or.inl h12), Set.indicator_of_mem h12, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg ξ) _), abs_of_neg hξ0,
        ← Real.rpow_natCast, ← Real.rpow_mul hξ'.le, hexp, Real.rpow_one, div_self hξ'.ne']
    · have hnot : ξ ∉ Set.Icc (-2 : ℝ) (-1) ∪ Set.Icc (1 : ℝ) 2 := by
        rintro (h | ⟨h1, _⟩); · exact h12 h
        · linarith
      rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem h12, norm_zero,
        zero_pow two_ne_zero, zero_div]
  have hint_p : Integrable ((Set.Icc (1 : ℝ) 2).indicator fun _ : ℝ ↦ (1 : ℝ))
      (volume.restrict (Set.Ioi 0)) :=
    ((integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne)).integrable_indicator
      measurableSet_Icc).integrableOn
  have hint_n : Integrable ((Set.Icc (-2 : ℝ) (-1)).indicator fun _ : ℝ ↦ (1 : ℝ))
      (volume.restrict (Set.Iio 0)) :=
    ((integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne)).integrable_indicator
      measurableSet_Icc).integrableOn
  have hinter_p : Set.Icc (1 : ℝ) 2 ∩ Set.Ioi (0 : ℝ) = Set.Icc (1 : ℝ) 2 :=
    Set.inter_eq_left.mpr fun x hx ↦ lt_of_lt_of_le one_pos hx.1
  have hinter_n : Set.Icc (-2 : ℝ) (-1) ∩ Set.Iio (0 : ℝ) = Set.Icc (-2 : ℝ) (-1) :=
    Set.inter_eq_left.mpr fun x hx ↦ lt_of_le_of_lt hx.2 (by norm_num)
  refine ⟨1, one_pos, hint_p.congr hae_pos.symm, hint_n.congr hae_neg.symm, ?_, ?_⟩
  · rw [integral_congr_ae hae_pos, integral_indicator measurableSet_Icc, Measure.restrict_restrict
      measurableSet_Icc, hinter_p, integral_const, Measure.real, Measure.restrict_apply_univ,
      Real.volume_Icc]; norm_num
  · rw [integral_congr_ae hae_neg, integral_indicator measurableSet_Icc, Measure.restrict_restrict
      measurableSet_Icc, hinter_n, integral_const, Measure.real, Measure.restrict_apply_univ,
      Real.volume_Icc]; norm_num

end CalderonOrthogonality

end Papers.arxiv_1011_3947
