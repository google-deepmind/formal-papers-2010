module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vladimir V. Kisil, "Covariant Transform", arXiv:1011.3947v2, https://arxiv.org/abs/1011.3947v2
(published in J. Phys.: Conf. Ser. 284 (2011), 012038, DOI: 10.1088/1742-6596/284/1/012038).
Original paper copyright (c) 2010 Vladimir V. Kisil, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties
(see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import PaperLib.Analysis.Complex.DiskSpace.Bergman
public import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.RepresentationTheory.Subrepresentation
public import Papers.arxiv_1011_3947.SL2Geometry
public import TauCeti.Analysis.Complex.HolomorphicFunctions.Bergman.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Papers.arxiv_1011_3947.Core
import TauCeti.Analysis.Complex.Conformal.Area
import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley

/-!
# `SL(2, ℝ)` Discrete Series on the Upper Half-Plane

This module formalizes the weight-`k` (`k ≥ 2`) discrete-series representations of `SL(2, ℝ)` on
weighted Bergman spaces `L²(ℍ, Im(z)^(k - 2) dx dy)`, the unweighted weight-`2` representation on
`L²(ℍ, dx dy)`, the closed holomorphic Bergman subrepresentations `holomorphicBergmanSubrep k`,
and the Cayley isometric identification with `Complex.DiskBergmanSpace 2` from Example 8
(Eq. (8), `covariant-transfrom.tex:291-326`) of Vladimir V. Kisil's paper *"Covariant Transform"*
(`arXiv:1011.3947v2`).

## Main declarations

* `sl2DiscreteActionFn`, `bergmanMeasure`, `BergmanSpace`, `sl2DiscreteSeriesRep`,
  `sl2DiscreteSeriesRep_inner`: weight-`k` Möbius discrete-series action and unitary
  representation on `BergmanSpace k`.
* `UpperHalfPlaneL2`, `bergmanTwoEquivUpperHalfPlaneL2`, `sl2WeightTwoLebesgueRep`,
  `sl2WeightTwoLebesgueRep_inner`: weight-`2` Möbius representation on unweighted `L²(ℍ, dx dy)`.
* `sl2LowestWeight`, `sl2LowestWeight_so2`, `sl2DiscreteFiducial`, `sl2DiscreteFiducial_so2`:
  lowest-weight vectors `w_k(z) = (z + i)⁻ᵏ ∈ BergmanSpace k` (`k ≥ 2`) and `SO(2)`-covariance.
* `so2WeightSubspace`, `so2WeightSubspace_orthogonal`, `so2WeightSubspace_jump_norm_sq`,
  `so2WeightSubspace_jump_extract`: orthogonality of distinct `SO(2)`-weight subspaces and jump
  decomposition identities.
* `holomorphicBergmanSubspace`, `sl2LowestWeight_mem_holomorphicBergmanSubspace`,
  `holomorphicBergmanSubrep`, `uhpOpen`, `holomorphicBergmanSubspaceTwoEquiv`,
  `isClosed_holomorphicBergmanSubspace_two`, `diskBergmanTwoEquivUHP`,
  `diskBergmanTwoEquivHolomorphicTwo`: holomorphic Bergman subrepresentations, bridge to
  `TauCeti.bergmanSpace ℂ uhpOpen`, closedness for `k = 2`, and Cayley equivalence with
  `Complex.DiskBergmanSpace 2`.
-/

public section

noncomputable section

open MeasureTheory Filter Set Complex
open scoped MatrixGroups InnerProductSpace ENNReal NNReal

namespace Papers.arxiv_1011_3947

/-- Pointwise weight-`k` Möbius action of `SL(2, ℝ)` on functions `UpperHalfPlane → ℂ`:
`(g⁻¹ = matrix (a, b; c, d)) ↦ (c z + d)⁻ᵏ f((a z + b) / (c z + d))`. -/
def sl2DiscreteActionFn (k : ℕ) (g : SL(2, ℝ)) (f : UpperHalfPlane → ℂ)
    (z : UpperHalfPlane) : ℂ :=
  (UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ g⁻¹) z)⁻¹ ^ k * f (g⁻¹ • z)

theorem sl2DiscreteActionFn_def (k : ℕ) (g : SL(2, ℝ)) (f : UpperHalfPlane → ℂ)
    (z : UpperHalfPlane) :
    sl2DiscreteActionFn k g f z =
      (UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ g⁻¹) z)⁻¹ ^ k * f (g⁻¹ • z) := by
  rfl

@[simp, grind =]
theorem sl2DiscreteActionFn_apply (k : ℕ) (g : SL(2, ℝ)) (f : UpperHalfPlane → ℂ)
    (z : UpperHalfPlane) :
    sl2DiscreteActionFn k g f z =
      (UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ g⁻¹) z)⁻¹ ^ k * f (g⁻¹ • z) := by
  rfl

@[simp]
theorem sl2DiscreteActionFn_one (k : ℕ) (f : UpperHalfPlane → ℂ) :
    sl2DiscreteActionFn k 1 f = f := by
  ext z
  simp [sl2DiscreteActionFn_apply]

theorem sl2DiscreteActionFn_mul (k : ℕ) (g₁ g₂ : SL(2, ℝ)) (f : UpperHalfPlane → ℂ) :
    sl2DiscreteActionFn k (g₁ * g₂) f =
      sl2DiscreteActionFn k g₁ (sl2DiscreteActionFn k g₂ f) := by
  ext z
  simp only [sl2DiscreteActionFn_apply, mul_inv_rev]
  have hcoc : UpperHalfPlane.denom
      (Matrix.SpecialLinearGroup.mapGL ℝ (g₂⁻¹ * g₁⁻¹)) z =
      UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ g₂⁻¹) ↑(g₁⁻¹ • z) *
        UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ g₁⁻¹) z := by
    rw [map_mul]
    have hσ := UpperHalfPlane.denom_cocycle_σ (Matrix.SpecialLinearGroup.mapGL ℝ g₂⁻¹)
      (Matrix.SpecialLinearGroup.mapGL ℝ g₁⁻¹) z
    have hσid : UpperHalfPlane.σ (Matrix.SpecialLinearGroup.mapGL ℝ g₁⁻¹) =
        ContinuousAlgEquiv.refl ℝ ℂ := by
      simp [UpperHalfPlane.σ]
    rw [hσid, ContinuousAlgEquiv.refl_apply] at hσ
    exact hσ
  rw [hcoc, mul_inv, mul_pow, mul_smul]
  ring

/-- Weighted Bergman measure `Im(z)^(k - 2) dx dy` on `UpperHalfPlane`. -/
def bergmanMeasure (k : ℕ) : Measure UpperHalfPlane :=
  (volume : Measure UpperHalfPlane).withDensity fun z ↦ ENNReal.ofReal (z.im ^ k)

theorem bergmanMeasure_def (k : ℕ) :
    bergmanMeasure k =
      (volume : Measure UpperHalfPlane).withDensity fun z ↦ ENNReal.ofReal (z.im ^ k) := by rfl

/-- For `k = 2`, `bergmanMeasure 2` coincides with unweighted Lebesgue measure pulled back from
`ℂ` via `UpperHalfPlane.coe`. -/
theorem bergmanMeasure_two :
    bergmanMeasure 2 = Measure.comap UpperHalfPlane.coe volume := by
  have hw1 : Measurable (fun z : UpperHalfPlane ↦
      (↑((1 / NNReal.mk z.im z.im_pos.le : ℝ≥0) ^ 2) : ENNReal)) := by
    refine Continuous.measurable (ENNReal.continuous_coe.comp (Continuous.pow ?_ 2))
    exact continuous_const.div (UpperHalfPlane.continuous_im.subtype_mk _)
      (fun x ↦ NNReal.ne_iff.mp x.im_ne_zero)
  have hw2 : Measurable (fun z : UpperHalfPlane ↦ ENNReal.ofReal (z.im ^ 2)) :=
    ENNReal.continuous_ofReal.measurable.comp (UpperHalfPlane.continuous_im.measurable.pow_const 2)
  rw [bergmanMeasure_def, UpperHalfPlane.volume_def,
    ← withDensity_mul₀ hw1.aemeasurable hw2.aemeasurable]
  have hone : (fun z : UpperHalfPlane ↦
      (↑((1 / NNReal.mk z.im z.im_pos.le : ℝ≥0) ^ 2) : ENNReal)) *
      (fun z : UpperHalfPlane ↦ ENNReal.ofReal (z.im ^ 2)) = 1 := by
    ext z
    have hpos : 0 < z.im := z.im_pos
    have him : ((↑((1 / NNReal.mk z.im hpos.le : ℝ≥0) ^ 2) : ENNReal)) =
        ENNReal.ofReal (z.im ^ 2)⁻¹ := by
      rw [← ENNReal.ofReal_coe_nnreal]
      congr 1
      simp [inv_pow]
    rw [Pi.mul_apply, Pi.one_apply, him, ← ENNReal.ofReal_mul (inv_nonneg.mpr (sq_nonneg _)),
      inv_mul_cancel₀ (pow_ne_zero 2 hpos.ne'), ENNReal.ofReal_one]
  rw [hone, withDensity_one]

/-- `UpperHalfPlane.coe` preserves measure from `bergmanMeasure 2` to Lebesgue measure
restricted to `UpperHalfPlane.upperHalfPlaneSet`. -/
theorem measurePreserving_coe_bergmanMeasure_two :
    MeasurePreserving UpperHalfPlane.coe (bergmanMeasure 2)
      ((volume : Measure ℂ).restrict UpperHalfPlane.upperHalfPlaneSet) := by
  refine ⟨UpperHalfPlane.measurable_coe, ?_⟩
  rw [bergmanMeasure_two, UpperHalfPlane.measurableEmbedding_coe.map_comap,
    UpperHalfPlane.range_coe]

/-- **Example 8 (Eq. (8), `covariant-transfrom.tex:291-326`)**: weight-`k` Bergman Hilbert
space `L²(ℍ, Im(z)^(k - 2) dx dy)`. -/
abbrev BergmanSpace (k : ℕ) := MeasureTheory.Lp ℂ 2 (bergmanMeasure k)

theorem volume_absolutelyContinuous_bergmanMeasure (k : ℕ) :
    (volume : Measure UpperHalfPlane) ≪ bergmanMeasure k := by
  refine Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ ?_
  rw [bergmanMeasure_def, withDensity_apply _ hs] at h0
  have hae : ∀ᵐ z ∂(volume.restrict s), ENNReal.ofReal (z.im ^ k) = 0 :=
    (lintegral_eq_zero_iff (ENNReal.continuous_ofReal.measurable.comp
      (UpperHalfPlane.continuous_im.measurable.pow_const k))).mp h0
  have hrestrict : (volume.restrict s) Set.univ = 0 := by
    have hsub : Set.univ ⊆ {z : UpperHalfPlane | ENNReal.ofReal (z.im ^ k) ≠ 0} := fun z _ ↦
      (ENNReal.ofReal_pos.mpr (pow_pos z.im_pos k)).ne'
    exact measure_mono_null hsub (ae_iff.mp hae)
  rwa [Measure.restrict_apply_univ] at hrestrict

theorem quasiMeasurePreserving_smul_bergmanMeasure (k : ℕ) (g : SL(2, ℝ)) :
    QuasiMeasurePreserving (fun z : UpperHalfPlane ↦ g • z)
      (bergmanMeasure k) (bergmanMeasure k) := by
  have hmeas : Measurable (fun z : UpperHalfPlane ↦ g • z) :=
    (continuous_const_smul (Matrix.SpecialLinearGroup.mapGL ℝ g)).measurable
  refine ⟨hmeas.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ ?_⟩
  have hs0 : (volume : Measure UpperHalfPlane) s = 0 :=
    volume_absolutelyContinuous_bergmanMeasure k h0
  have hmp : MeasurePreserving (fun z : UpperHalfPlane ↦ g • z)
      (volume : Measure UpperHalfPlane) volume :=
    measurePreserving_smul (Matrix.SpecialLinearGroup.mapGL ℝ g) volume
  have hpre0 : (volume : Measure UpperHalfPlane) ((fun z : UpperHalfPlane ↦ g • z) ⁻¹' s) = 0 := by
    rwa [← hmp.measure_preimage hs.nullMeasurableSet] at hs0
  rw [Measure.map_apply hmeas hs, bergmanMeasure_def, withDensity_apply _ (hmeas hs)]
  exact setLIntegral_measure_zero _ _ hpre0

theorem measurable_sl2DiscreteFactor (k : ℕ) (g : SL(2, ℝ)) :
    Measurable (fun z : UpperHalfPlane ↦
      (UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ g⁻¹) z)⁻¹ ^ k) := by
  refine Continuous.measurable (Continuous.pow (Continuous.inv₀ ?_ ?_) k)
  · exact (continuous_const.mul UpperHalfPlane.continuous_coe).add continuous_const
  · exact fun z ↦ UpperHalfPlane.denom_ne_zero _ z

private lemma enorm_sq_eq_ofReal_normSq (w : ℂ) :
    ‖w‖ₑ ^ 2 = ENNReal.ofReal (Complex.normSq w) := by
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg w), Complex.normSq_eq_norm_sq]

theorem eLpNorm_sl2DiscreteActionFn (k : ℕ) (g : SL(2, ℝ))
    {f : UpperHalfPlane → ℂ} (hf : AEStronglyMeasurable f (bergmanMeasure k)) :
    eLpNorm (sl2DiscreteActionFn k g f) 2 (bergmanMeasure k) =
      eLpNorm f 2 (bergmanMeasure k) := by
  have hqmp := quasiMeasurePreserving_smul_bergmanMeasure k g⁻¹
  have hmeas_act : AEStronglyMeasurable (sl2DiscreteActionFn k g f) (bergmanMeasure k) :=
    (measurable_sl2DiscreteFactor k g).aestronglyMeasurable.mul
      (hf.comp_quasiMeasurePreserving hqmp)
  have hlint : (∫⁻ z : UpperHalfPlane, ‖sl2DiscreteActionFn k g f z‖ₑ ^ (2 : ℝ) ∂bergmanMeasure k) =
      ∫⁻ z : UpperHalfPlane, ‖f z‖ₑ ^ (2 : ℝ) ∂bergmanMeasure k := by
    simp only [ENNReal.rpow_two]
    have hdens : Measurable (fun z : UpperHalfPlane ↦ ENNReal.ofReal (z.im ^ k)) :=
      ENNReal.continuous_ofReal.measurable.comp
        (UpperHalfPlane.continuous_im.measurable.pow_const k)
    have hvol_act : AEStronglyMeasurable (sl2DiscreteActionFn k g f)
        (volume : Measure UpperHalfPlane) :=
      hmeas_act.mono_ac (volume_absolutelyContinuous_bergmanMeasure k)
    have hvol_f : AEStronglyMeasurable f (volume : Measure UpperHalfPlane) :=
      hf.mono_ac (volume_absolutelyContinuous_bergmanMeasure k)
    have hm1 : AEMeasurable (fun z : UpperHalfPlane ↦ ‖sl2DiscreteActionFn k g f z‖ₑ ^ 2)
        (volume.withDensity (fun z : UpperHalfPlane ↦ ENNReal.ofReal (z.im ^ k))) := by
      rw [← bergmanMeasure_def]
      exact hmeas_act.eNorm.pow_const 2
    have hm2 : AEMeasurable (fun z : UpperHalfPlane ↦ ‖f z‖ₑ ^ 2)
        (volume.withDensity (fun z : UpperHalfPlane ↦ ENNReal.ofReal (z.im ^ k))) := by
      rw [← bergmanMeasure_def]
      exact hf.eNorm.pow_const 2
    have hm2_vol : AEMeasurable (fun z : UpperHalfPlane ↦ ‖f z‖ₑ ^ 2)
        (volume : Measure UpperHalfPlane) :=
      hvol_f.eNorm.pow_const 2
    conv_lhs =>
      rw [bergmanMeasure_def, lintegral_withDensity_eq_lintegral_mul₀' hdens.aemeasurable hm1]
    conv_rhs =>
      rw [bergmanMeasure_def, lintegral_withDensity_eq_lintegral_mul₀' hdens.aemeasurable hm2]
    simp only [Pi.mul_apply]
    have hsimp : (fun z : UpperHalfPlane ↦ ENNReal.ofReal (z.im ^ k) *
        ‖sl2DiscreteActionFn k g f z‖ₑ ^ 2) =
        fun z : UpperHalfPlane ↦ ENNReal.ofReal ((g⁻¹ • z).im ^ k) * ‖f (g⁻¹ • z)‖ₑ ^ 2 := by
      ext z
      rw [sl2DiscreteActionFn_apply, eNorm_mul, mul_pow, ← mul_assoc]
      congr 1
      have hdet : |(Matrix.SpecialLinearGroup.mapGL ℝ g⁻¹).det.val| = 1 := by simp
      have him : (g⁻¹ • z).im = z.im / Complex.normSq
          (UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ g⁻¹) z) := by
        rw [MulAction.compHom_smul_def, UpperHalfPlane.im_smul_eq_div_normSq, hdet, one_mul]
      set d := UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ g⁻¹) z
      have hden_pos : 0 < Complex.normSq d :=
        Complex.normSq_pos.mpr (UpperHalfPlane.denom_ne_zero _ z)
      have hnormsq : ‖d⁻¹ ^ k‖ₑ ^ 2 = ENNReal.ofReal ((Complex.normSq d)⁻¹ ^ k) := by
        rw [enorm_sq_eq_ofReal_normSq, map_pow, Complex.normSq_inv, inv_pow]
      rw [hnormsq, ← ENNReal.ofReal_mul (pow_nonneg z.im_pos.le k), him, div_eq_mul_inv, mul_pow]
    rw [hsimp]
    have hmeas_g : Measurable (fun z : UpperHalfPlane ↦ g⁻¹ • z) :=
      (continuous_const_smul (Matrix.SpecialLinearGroup.mapGL ℝ g⁻¹)).measurable
    have hmp : MeasurePreserving (fun z : UpperHalfPlane ↦ g⁻¹ • z)
        (volume : Measure UpperHalfPlane) volume :=
      measurePreserving_smul (Matrix.SpecialLinearGroup.mapGL ℝ g⁻¹) volume
    have hm_map : AEMeasurable (fun w : UpperHalfPlane ↦ ENNReal.ofReal (w.im ^ k) * ‖f w‖ₑ ^ 2)
        (Measure.map (fun z : UpperHalfPlane ↦ g⁻¹ • z) volume) := by
      rw [hmp.map_eq]
      exact hdens.aemeasurable.mul hm2_vol
    calc
      ∫⁻ z : UpperHalfPlane, ENNReal.ofReal ((g⁻¹ • z).im ^ k) * ‖f (g⁻¹ • z)‖ₑ ^ 2 ∂volume
          = ∫⁻ w : UpperHalfPlane, ENNReal.ofReal (w.im ^ k) * ‖f w‖ₑ ^ 2
              ∂Measure.map (fun z : UpperHalfPlane ↦ g⁻¹ • z) volume :=
            (lintegral_map' hm_map hmeas_g.aemeasurable).symm
      _ = ∫⁻ w : UpperHalfPlane, ENNReal.ofReal (w.im ^ k) * ‖f w‖ₑ ^ 2 ∂volume := by
            rw [hmp.map_eq]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hmeas_act,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hf]
  simp only [ENNReal.toReal_ofNat]
  rw [hlint]

theorem memLp_sl2DiscreteActionFn (k : ℕ) (g : SL(2, ℝ)) (f : BergmanSpace k) :
    MemLp (sl2DiscreteActionFn k g f) 2 (bergmanMeasure k) := by
  rw [memLp_iff, eLpNorm_sl2DiscreteActionFn k g (Lp.aestronglyMeasurable f)]
  exact Lp.eLpNorm_lt_top f

/-- Linear isometry on `BergmanSpace k` induced by `sl2DiscreteActionFn k g`. -/
def sl2DiscreteLinearIsometry (k : ℕ) (g : SL(2, ℝ)) :
    BergmanSpace k →ₗᵢ[ℂ] BergmanSpace k where
  toFun f := MemLp.toLp (sl2DiscreteActionFn k g f) (memLp_sl2DiscreteActionFn k g f)
  map_add' f₁ f₂ := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (memLp_sl2DiscreteActionFn k g (f₁ + f₂)),
      MemLp.coeFn_toLp (memLp_sl2DiscreteActionFn k g f₁),
      MemLp.coeFn_toLp (memLp_sl2DiscreteActionFn k g f₂),
      Lp.coeFn_add (MemLp.toLp (sl2DiscreteActionFn k g f₁) (memLp_sl2DiscreteActionFn k g f₁))
        (MemLp.toLp (sl2DiscreteActionFn k g f₂) (memLp_sl2DiscreteActionFn k g f₂)),
      (quasiMeasurePreserving_smul_bergmanMeasure k g⁻¹).ae_eq_comp (Lp.coeFn_add f₁ f₂)] with
      z hz hz₁ hz₂ hadd_lp hadd
    dsimp only [Function.comp_apply] at hadd
    rw [hz, hadd_lp, Pi.add_apply, hz₁, hz₂, sl2DiscreteActionFn_apply, sl2DiscreteActionFn_apply,
      sl2DiscreteActionFn_apply, hadd, Pi.add_apply, mul_add]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (memLp_sl2DiscreteActionFn k g (c • f)),
      MemLp.coeFn_toLp (memLp_sl2DiscreteActionFn k g f),
      Lp.coeFn_smul c (MemLp.toLp (sl2DiscreteActionFn k g f) (memLp_sl2DiscreteActionFn k g f)),
      (quasiMeasurePreserving_smul_bergmanMeasure k g⁻¹).ae_eq_comp (Lp.coeFn_smul c f)] with
      z hz hz₁ hsmul_lp hsmul
    dsimp only [Function.comp_apply] at hsmul
    rw [hz, RingHom.id_apply, hsmul_lp, Pi.smul_apply, hz₁, sl2DiscreteActionFn_apply,
      sl2DiscreteActionFn_apply, hsmul, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    ring
  norm_map' f := by
    change ‖MemLp.toLp (sl2DiscreteActionFn k g f) (memLp_sl2DiscreteActionFn k g f)‖ = ‖f‖
    rw [Lp.norm_toLp, Lp.norm_def, eLpNorm_sl2DiscreteActionFn k g (Lp.aestronglyMeasurable f)]

theorem sl2DiscreteLinearIsometry_ae (k : ℕ) (g : SL(2, ℝ)) (f : BergmanSpace k) :
    (sl2DiscreteLinearIsometry k g f : UpperHalfPlane → ℂ) =ᵐ[bergmanMeasure k]
      sl2DiscreteActionFn k g f := by
  change (MemLp.toLp (sl2DiscreteActionFn k g f) (memLp_sl2DiscreteActionFn k g f) :
      UpperHalfPlane → ℂ) =ᵐ[bergmanMeasure k] _
  exact MemLp.coeFn_toLp (memLp_sl2DiscreteActionFn k g f)

/-- **Example 8 (Eq. (8), `covariant-transfrom.tex:291-326`)**: weight-`k` discrete-series
representation of `SL(2, ℝ)` on `BergmanSpace k`. -/
def sl2DiscreteSeriesRep (k : ℕ) : Representation ℂ SL(2, ℝ) (BergmanSpace k) where
  toFun g := (sl2DiscreteLinearIsometry k g).toLinearMap
  map_one' := by
    ext1 f
    apply Lp.ext
    filter_upwards [sl2DiscreteLinearIsometry_ae k 1 f] with z hz
    change (sl2DiscreteLinearIsometry k 1 f : UpperHalfPlane → ℂ) z = f z
    rw [hz, sl2DiscreteActionFn_one]
  map_mul' g₁ g₂ := by
    ext1 f
    apply Lp.ext
    filter_upwards [sl2DiscreteLinearIsometry_ae k (g₁ * g₂) f,
      sl2DiscreteLinearIsometry_ae k g₁ (sl2DiscreteLinearIsometry k g₂ f),
      (quasiMeasurePreserving_smul_bergmanMeasure k g₁⁻¹).ae_eq_comp
        (sl2DiscreteLinearIsometry_ae k g₂ f)] with z hz12 hz1 hz2
    dsimp only [Function.comp_apply] at hz2
    change (sl2DiscreteLinearIsometry k (g₁ * g₂) f : UpperHalfPlane → ℂ) z =
      (sl2DiscreteLinearIsometry k g₁ (sl2DiscreteLinearIsometry k g₂ f) :
        UpperHalfPlane → ℂ) z
    rw [hz12, hz1, sl2DiscreteActionFn_mul]
    nth_rw 2 [sl2DiscreteActionFn_apply]
    rw [hz2]
    rfl

@[simp, grind =]
theorem sl2DiscreteSeriesRep_apply (k : ℕ) (g : SL(2, ℝ)) (f : BergmanSpace k) :
    sl2DiscreteSeriesRep k g f = sl2DiscreteLinearIsometry k g f := by rfl

theorem sl2DiscreteSeriesRep_ae (k : ℕ) (g : SL(2, ℝ)) (f : BergmanSpace k) :
    (sl2DiscreteSeriesRep k g f : UpperHalfPlane → ℂ) =ᵐ[bergmanMeasure k]
      sl2DiscreteActionFn k g f :=
  sl2DiscreteLinearIsometry_ae k g f

theorem sl2DiscreteSeriesRep_norm (k : ℕ) (g : SL(2, ℝ)) (f : BergmanSpace k) :
    ‖sl2DiscreteSeriesRep k g f‖ = ‖f‖ := by
  rw [sl2DiscreteSeriesRep_apply]
  exact (sl2DiscreteLinearIsometry k g).norm_map f

/-- Weight-`k` discrete-series representation is unitary on `BergmanSpace k`. -/
theorem sl2DiscreteSeriesRep_inner (k : ℕ) (g : SL(2, ℝ)) (f₁ f₂ : BergmanSpace k) :
    ⟪sl2DiscreteSeriesRep k g f₁, sl2DiscreteSeriesRep k g f₂⟫_ℂ = ⟪f₁, f₂⟫_ℂ := by
  rw [sl2DiscreteSeriesRep_apply, sl2DiscreteSeriesRep_apply]
  exact (sl2DiscreteLinearIsometry k g).inner_map_map f₁ f₂

/-- Unweighted Lebesgue space `L²(ℍ, dx dy)` realized on `UpperHalfPlane.upperHalfPlaneSet ⊆ ℂ`. -/
abbrev UpperHalfPlaneL2 :=
  MeasureTheory.Lp ℂ 2 ((volume : Measure ℂ).restrict UpperHalfPlane.upperHalfPlaneSet)

private lemma measurable_ofComplex : Measurable UpperHalfPlane.ofComplex := by
  intro s hs
  by_cases h0 : UpperHalfPlane.ofComplex 0 ∈ s
  · have hpre : UpperHalfPlane.ofComplex ⁻¹' s =
        (UpperHalfPlane.coe '' s) ∪ UpperHalfPlane.upperHalfPlaneSetᶜ := by
      ext z
      by_cases hz : 0 < z.im
      · have hnot : z ∉ UpperHalfPlane.upperHalfPlaneSetᶜ := by
          simpa [UpperHalfPlane.upperHalfPlaneSet] using hz
        simp only [Set.mem_preimage, Set.mem_union, Set.mem_image, hnot, or_false]
        rw [UpperHalfPlane.ofComplex_apply_of_im_pos hz]
        exact ⟨fun h ↦ ⟨⟨z, hz⟩, h, rfl⟩, fun ⟨w, hw, heq⟩ ↦ by cases heq; exact hw⟩
      · have him : z.im ≤ 0 := not_lt.mp hz
        have heq0 : UpperHalfPlane.ofComplex z = UpperHalfPlane.ofComplex 0 :=
          UpperHalfPlane.ofComplex_apply_eq_of_im_nonpos him (by simp)
        have hmem_c : z ∈ UpperHalfPlane.upperHalfPlaneSetᶜ := by
          simpa [UpperHalfPlane.upperHalfPlaneSet] using hz
        simp [Set.mem_preimage, heq0, h0, hmem_c]
    rw [hpre]
    exact (UpperHalfPlane.measurableEmbedding_coe.measurableSet_image.mpr hs).union
      UpperHalfPlane.isOpen_upperHalfPlaneSet.measurableSet.compl
  · have hpre : UpperHalfPlane.ofComplex ⁻¹' s = UpperHalfPlane.coe '' s := by
      ext z
      by_cases hz : 0 < z.im
      · simp only [Set.mem_preimage, Set.mem_image]
        rw [UpperHalfPlane.ofComplex_apply_of_im_pos hz]
        exact ⟨fun h ↦ ⟨⟨z, hz⟩, h, rfl⟩, fun ⟨w, hw, heq⟩ ↦ by cases heq; exact hw⟩
      · have him : z.im ≤ 0 := not_lt.mp hz
        have heq0 : UpperHalfPlane.ofComplex z = UpperHalfPlane.ofComplex 0 :=
          UpperHalfPlane.ofComplex_apply_eq_of_im_nonpos him (by simp)
        have hnot : z ∉ UpperHalfPlane.coe '' s := by
          rintro ⟨w, _, rfl⟩
          exact hz w.im_pos
        simp [Set.mem_preimage, heq0, h0, hnot]
    rw [hpre]
    exact UpperHalfPlane.measurableEmbedding_coe.measurableSet_image.mpr hs

theorem measurePreserving_ofComplex :
    MeasurePreserving UpperHalfPlane.ofComplex
      ((volume : Measure ℂ).restrict UpperHalfPlane.upperHalfPlaneSet) (bergmanMeasure 2) := by
  refine ⟨measurable_ofComplex, ?_⟩
  rw [← measurePreserving_coe_bergmanMeasure_two.map_eq, Measure.map_map measurable_ofComplex
    UpperHalfPlane.measurable_coe]
  have hid : UpperHalfPlane.ofComplex ∘ UpperHalfPlane.coe = id := by
    funext z
    exact UpperHalfPlane.ofComplex_apply z
  rw [hid, Measure.map_id]

/-- Isometric identification `BergmanSpace 2 ≃ₗᵢ[ℂ] UpperHalfPlaneL2`. -/
def bergmanTwoEquivUpperHalfPlaneL2 : BergmanSpace 2 ≃ₗᵢ[ℂ] UpperHalfPlaneL2 where
  toLinearMap :=
    { toFun := Lp.compMeasurePreserving UpperHalfPlane.ofComplex measurePreserving_ofComplex
      map_add' := map_add _
      map_smul' c f := by
        apply Lp.ext
        filter_upwards [Lp.coeFn_compMeasurePreserving (c • f) measurePreserving_ofComplex,
          Lp.coeFn_smul c (Lp.compMeasurePreserving UpperHalfPlane.ofComplex
            measurePreserving_ofComplex f),
          measurePreserving_ofComplex.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_smul c f),
          Lp.coeFn_compMeasurePreserving f measurePreserving_ofComplex] with z hz1 hz2 hz3 hz4
        dsimp only [Function.comp_apply] at hz3 hz4
        rw [hz1, Function.comp_apply, hz3, Pi.smul_apply, RingHom.id_apply, hz2,
          Pi.smul_apply, hz4] }
  invFun := Lp.compMeasurePreserving UpperHalfPlane.coe measurePreserving_coe_bergmanMeasure_two
  left_inv f := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving
        (Lp.compMeasurePreserving UpperHalfPlane.ofComplex measurePreserving_ofComplex f)
        measurePreserving_coe_bergmanMeasure_two,
      measurePreserving_coe_bergmanMeasure_two.quasiMeasurePreserving.ae_eq_comp
        (Lp.coeFn_compMeasurePreserving f measurePreserving_ofComplex)] with z hz1 hz2
    dsimp only [Function.comp_apply] at hz2
    rw [hz1, Function.comp_apply, hz2, UpperHalfPlane.ofComplex_apply]
  right_inv f := by
    apply Lp.ext
    have hae : (fun z : ℂ ↦ f ↑(UpperHalfPlane.ofComplex z)) =ᵐ[(volume : Measure ℂ).restrict
        UpperHalfPlane.upperHalfPlaneSet] f := by
      refine ae_restrict_of_forall_mem UpperHalfPlane.isOpen_upperHalfPlaneSet.measurableSet ?_
      intro z hz
      simp [UpperHalfPlane.ofComplex_apply_of_im_pos hz]
    filter_upwards [Lp.coeFn_compMeasurePreserving
        (Lp.compMeasurePreserving UpperHalfPlane.coe measurePreserving_coe_bergmanMeasure_two f)
        measurePreserving_ofComplex,
      measurePreserving_ofComplex.quasiMeasurePreserving.ae_eq_comp
        (Lp.coeFn_compMeasurePreserving f measurePreserving_coe_bergmanMeasure_two),
      hae] with z hz1 hz2 hz3
    dsimp only [Function.comp_apply] at hz2
    rw [hz1, Function.comp_apply, hz2, hz3]
  norm_map' f := Lp.norm_compMeasurePreserving f measurePreserving_ofComplex

@[simp, grind =]
theorem bergmanTwoEquivUpperHalfPlaneL2_apply (f : BergmanSpace 2) :
    bergmanTwoEquivUpperHalfPlaneL2 f =
      Lp.compMeasurePreserving UpperHalfPlane.ofComplex measurePreserving_ofComplex f := by rfl

@[simp, grind =]
theorem bergmanTwoEquivUpperHalfPlaneL2_symm_apply (f : UpperHalfPlaneL2) :
    bergmanTwoEquivUpperHalfPlaneL2.symm f =
      Lp.compMeasurePreserving UpperHalfPlane.coe measurePreserving_coe_bergmanMeasure_two f := by
        rfl

/-- **Example 8 (Eq. (8), `covariant-transfrom.tex:291-326`)**: weight-`2` representation of
`SL(2, ℝ)` on unweighted `L²(ℍ, dx dy)`. -/
def sl2WeightTwoLebesgueRep : Representation ℂ SL(2, ℝ) UpperHalfPlaneL2 where
  toFun g :=
    bergmanTwoEquivUpperHalfPlaneL2.toLinearEquiv.conj (sl2DiscreteSeriesRep 2 g)
  map_one' := by
    ext1 f
    simp only [LinearEquiv.conj_apply, map_one, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toLinearEquiv, one_apply_eq_self]
    exact bergmanTwoEquivUpperHalfPlaneL2.apply_symm_apply f
  map_mul' g₁ g₂ := by
    ext1 f
    simp only [LinearEquiv.conj_apply, map_mul, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toLinearEquiv, mul_apply_eq_comp]
    congr 2
    exact (bergmanTwoEquivUpperHalfPlaneL2.symm_apply_apply _).symm

@[simp, grind =]
theorem sl2WeightTwoLebesgueRep_apply (g : SL(2, ℝ)) (f : UpperHalfPlaneL2) :
    sl2WeightTwoLebesgueRep g f =
      bergmanTwoEquivUpperHalfPlaneL2
        (sl2DiscreteSeriesRep 2 g (bergmanTwoEquivUpperHalfPlaneL2.symm f)) := by rfl

/-- Unitarity of the weight-`2` Möbius representation on `L²(ℍ, dx dy)`. -/
theorem sl2WeightTwoLebesgueRep_inner (g : SL(2, ℝ)) (f₁ f₂ : UpperHalfPlaneL2) :
    ⟪sl2WeightTwoLebesgueRep g f₁, sl2WeightTwoLebesgueRep g f₂⟫_ℂ = ⟪f₁, f₂⟫_ℂ := by
  rw [sl2WeightTwoLebesgueRep_apply, sl2WeightTwoLebesgueRep_apply,
    bergmanTwoEquivUpperHalfPlaneL2.inner_map_map, sl2DiscreteSeriesRep_inner,
    bergmanTwoEquivUpperHalfPlaneL2.symm.inner_map_map]

theorem sl2WeightTwoLebesgueRep_norm (g : SL(2, ℝ)) (f : UpperHalfPlaneL2) :
    ‖sl2WeightTwoLebesgueRep g f‖ = ‖f‖ := by
  have hsq : ‖sl2WeightTwoLebesgueRep g f‖ ^ 2 = ‖f‖ ^ 2 := by
    have hre : ∀ u : UpperHalfPlaneL2, ‖u‖ ^ 2 = Complex.re ⟪u, u⟫_ℂ := fun u ↦ by
      rw [inner_self_eq_norm_sq_to_K]
      norm_cast
    rw [hre, hre, sl2WeightTwoLebesgueRep_inner]
  nlinarith [norm_nonneg (sl2WeightTwoLebesgueRep g f), norm_nonneg f]

theorem sl2WeightTwoLebesgueRep_ae (g : SL(2, ℝ)) (f : UpperHalfPlaneL2) :
    (sl2WeightTwoLebesgueRep g f : ℂ → ℂ) =ᵐ[(volume : Measure ℂ).restrict
      UpperHalfPlane.upperHalfPlaneSet]
      fun z ↦ (UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ g⁻¹) z)⁻¹ ^ 2 *
        f ↑(g⁻¹ • UpperHalfPlane.ofComplex z) := by
  have h1 := Lp.coeFn_compMeasurePreserving
    (sl2DiscreteSeriesRep 2 g (bergmanTwoEquivUpperHalfPlaneL2.symm f)) measurePreserving_ofComplex
  have h2 := measurePreserving_ofComplex.quasiMeasurePreserving.ae_eq_comp
    (sl2DiscreteSeriesRep_ae 2 g (bergmanTwoEquivUpperHalfPlaneL2.symm f))
  have h3 := (quasiMeasurePreserving_smul_bergmanMeasure 2 g⁻¹).ae_eq_comp
    (Lp.coeFn_compMeasurePreserving f measurePreserving_coe_bergmanMeasure_two)
  have h4 := measurePreserving_ofComplex.quasiMeasurePreserving.ae_eq_comp h3
  have h5 : ∀ᵐ z ∂((volume : Measure ℂ).restrict UpperHalfPlane.upperHalfPlaneSet),
      (UpperHalfPlane.ofComplex z : ℂ) = z := by
    refine ae_restrict_of_forall_mem UpperHalfPlane.isOpen_upperHalfPlaneSet.measurableSet ?_
    intro z hz
    simp [UpperHalfPlane.ofComplex_apply_of_im_pos hz]
  filter_upwards [h1, h2, h4, h5] with z hz1 hz2 hz4 hz5
  dsimp only [Function.comp_apply] at hz1 hz2 hz4
  rw [sl2WeightTwoLebesgueRep_apply, bergmanTwoEquivUpperHalfPlaneL2_apply, hz1, hz2,
    sl2DiscreteActionFn_apply, bergmanTwoEquivUpperHalfPlaneL2_symm_apply, hz4, hz5]

/-- Raw lowest-weight vector `w_k(z) = (z + i)⁻ᵏ` on `UpperHalfPlane`. -/
def sl2LowestWeightFn (k : ℕ) (z : UpperHalfPlane) : ℂ :=
  ((z : ℂ) + Complex.I)⁻¹ ^ k

theorem sl2LowestWeightFn_def (k : ℕ) (z : UpperHalfPlane) :
    sl2LowestWeightFn k z = ((z : ℂ) + Complex.I)⁻¹ ^ k := by rfl

@[simp, grind =]
theorem sl2LowestWeightFn_apply (k : ℕ) (z : UpperHalfPlane) :
    sl2LowestWeightFn k z = ((z : ℂ) + Complex.I)⁻¹ ^ k := by rfl

/-- `SO(2)`-covariance of `sl2LowestWeightFn k`: `ρ_k(so2Mat t) w_k = e^{-i k t} w_k`. -/
theorem sl2DiscreteActionFn_so2_lowestWeight (k : ℕ) (t : ℝ) :
    sl2DiscreteActionFn k (so2Mat t) (sl2LowestWeightFn k) =
      fun z ↦ Complex.exp (-(k : ℂ) * t * Complex.I) * sl2LowestWeightFn k z := by
  ext z
  have hzI : (z : ℂ) + Complex.I ≠ 0 := by
    intro h0
    have := congrArg Complex.im h0
    simp only [Complex.add_im, UpperHalfPlane.coe_im, Complex.I_im, Complex.zero_im] at this
    linarith [z.im_pos]
  have hden : (Real.sin t : ℂ) * z + Real.cos t ≠ 0 := by
    have h0 := UpperHalfPlane.denom_ne_zero (Matrix.SpecialLinearGroup.mapGL ℝ (so2Mat t)⁻¹) z
    simpa [UpperHalfPlane.denom, so2Mat_inv] using h0
  have hnum : (↑(so2Mat (-t) • z) : ℂ) + Complex.I =
      Complex.exp (t * Complex.I) * ((z : ℂ) + Complex.I) /
        ((Real.sin t : ℂ) * z + Real.cos t) := by
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]
    simp only [Algebra.algebraMap_self_apply, so2Mat_00, so2Mat_01, so2Mat_10, so2Mat_11,
      Real.cos_neg, Real.sin_neg, neg_neg, Complex.ofReal_neg, Complex.ofReal_cos,
      Complex.ofReal_sin, Complex.exp_mul_I]
    have hden' : Complex.sin (t : ℂ) * (z : ℂ) + Complex.cos (t : ℂ) ≠ 0 := by
      simpa [Complex.ofReal_cos, Complex.ofReal_sin] using hden
    rw [div_add' _ _ _ hden', div_eq_div_iff hden' hden']
    ring_nf
    simp [Complex.I_sq]
    ring
  rw [sl2DiscreteActionFn_apply, sl2LowestWeightFn_apply, sl2LowestWeightFn_apply]
  have hden_eq : UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ (so2Mat t)⁻¹) z =
      (Real.sin t : ℂ) * z + Real.cos t := by
    simp [UpperHalfPlane.denom, so2Mat_inv]
  have hsmul_eq : (↑((so2Mat t)⁻¹ • z) : ℂ) = ↑(so2Mat (-t) • z) := by rw [so2Mat_inv]
  rw [hden_eq, hsmul_eq, hnum, inv_div, ← mul_pow]
  have hcancel : ((Real.sin t : ℂ) * z + Real.cos t)⁻¹ *
      (((Real.sin t : ℂ) * z + Real.cos t) /
        (Complex.exp (t * Complex.I) * ((z : ℂ) + Complex.I))) =
      Complex.exp (-(t : ℂ) * Complex.I) * ((z : ℂ) + Complex.I)⁻¹ := by
    field_simp [hden, hzI, Complex.exp_ne_zero]
    rw [← Complex.exp_add]
    ring_nf
    simp
  rw [hcancel, mul_pow, ← Complex.exp_nat_mul]
  congr 2
  ring

private lemma measurable_sl2LowestWeightFn (k : ℕ) :
    Measurable (sl2LowestWeightFn k) := by
  refine Continuous.measurable (Continuous.pow (Continuous.inv₀ ?_ ?_) k)
  · exact UpperHalfPlane.continuous_coe.add continuous_const
  · intro z h0
    have := congrArg Complex.im h0
    simp only [Complex.add_im, UpperHalfPlane.coe_im, Complex.I_im, Complex.zero_im] at this
    linarith [z.im_pos]

/-- For every `k ≥ 2`, the lowest-weight vector `w_k(z) = (z + i)⁻ᵏ` lies in `BergmanSpace k`. -/
theorem memLp_sl2LowestWeightFn {k : ℕ} (hk : 2 ≤ k) :
    MemLp (sl2LowestWeightFn k) 2 (bergmanMeasure k) := by
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    (measurable_sl2LowestWeightFn k).aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
  refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
  have hdens : Measurable (fun z : UpperHalfPlane ↦ ENNReal.ofReal (z.im ^ k)) :=
    ENNReal.continuous_ofReal.measurable.comp (UpperHalfPlane.continuous_im.measurable.pow_const k)
  have hm_sq : Measurable (fun z : UpperHalfPlane ↦ ‖sl2LowestWeightFn k z‖ₑ ^ 2) :=
    (measurable_sl2LowestWeightFn k).eNorm.pow_const 2
  have hm_w : Measurable (fun z : UpperHalfPlane ↦
      (↑((1 / NNReal.mk z.im z.im_pos.le : ℝ≥0) ^ 2) : ENNReal)) := by
    refine Continuous.measurable (ENNReal.continuous_coe.comp (Continuous.pow ?_ 2))
    exact continuous_const.div (UpperHalfPlane.continuous_im.subtype_mk _)
      (fun x ↦ NNReal.ne_iff.mp x.im_ne_zero)
  rw [bergmanMeasure_def, UpperHalfPlane.volume_def,
    ← withDensity_mul₀ hm_w.aemeasurable hdens.aemeasurable]
  have hdens2 : (fun z : UpperHalfPlane ↦
      (↑((1 / NNReal.mk z.im z.im_pos.le : ℝ≥0) ^ 2) : ENNReal)) *
      (fun z : UpperHalfPlane ↦ ENNReal.ofReal (z.im ^ k)) =
      fun z : UpperHalfPlane ↦ ENNReal.ofReal (z.im ^ (k - 2)) := by
    ext z
    have hpos : 0 < z.im := z.im_pos
    have him : ((↑((1 / NNReal.mk z.im hpos.le : ℝ≥0) ^ 2) : ENNReal)) =
        ENNReal.ofReal (z.im ^ 2)⁻¹ := by
      rw [← ENNReal.ofReal_coe_nnreal]
      congr 1
      simp [inv_pow]
    rw [Pi.mul_apply, him, ← ENNReal.ofReal_mul (inv_nonneg.mpr (sq_nonneg _))]
    congr 1
    rw [← Nat.sub_add_cancel hk, pow_add, mul_left_comm,
      inv_mul_cancel₀ (pow_ne_zero 2 hpos.ne'), mul_one, Nat.add_sub_cancel]
  have hdens3 : Measurable (fun z : UpperHalfPlane ↦ ENNReal.ofReal (z.im ^ (k - 2))) :=
    ENNReal.continuous_ofReal.measurable.comp
      (UpperHalfPlane.continuous_im.measurable.pow_const (k - 2))
  rw [hdens2, lintegral_withDensity_eq_lintegral_mul _ hdens3 hm_sq]
  simp only [Pi.mul_apply]
  let G : ℂ → ℝ≥0∞ := fun z ↦
    if 0 < z.im then ENNReal.ofReal (z.im ^ (k - 2) * (z.re ^ 2 + (z.im + 1) ^ 2)⁻¹ ^ k) else 0
  have hG_eq : ∀ z : UpperHalfPlane,
      ENNReal.ofReal (z.im ^ (k - 2)) * ‖sl2LowestWeightFn k z‖ₑ ^ 2 = G (z : ℂ) := by
    intro z
    have hpos : 0 < (z : ℂ).im := z.im_pos
    simp only [G, hpos, ↓reduceIte, sl2LowestWeightFn_apply]
    rw [enorm_sq_eq_ofReal_normSq, map_pow, Complex.normSq_inv, inv_pow,
      ← ENNReal.ofReal_mul (pow_nonneg z.im_pos.le _)]
    congr 2
    simp [Complex.normSq_apply, pow_two]
  have hmp_coe : MeasurePreserving UpperHalfPlane.coe (Measure.comap UpperHalfPlane.coe volume)
      ((volume : Measure ℂ).restrict UpperHalfPlane.upperHalfPlaneSet) :=
    ⟨UpperHalfPlane.measurable_coe,
      by rw [UpperHalfPlane.measurableEmbedding_coe.map_comap, UpperHalfPlane.range_coe]⟩
  have hG_meas : Measurable G := by
    refine Measurable.ite UpperHalfPlane.isOpen_upperHalfPlaneSet.measurableSet ?_ measurable_const
    exact ENNReal.continuous_ofReal.measurable.comp (by fun_prop)
  simp_rw [hG_eq]
  rw [hmp_coe.lintegral_comp hG_meas]
  have hprod := (Complex.volume_preserving_equiv_real_prod.symm).lintegral_comp hG_meas
  have hrestrict_le : (∫⁻ z : ℂ in UpperHalfPlane.upperHalfPlaneSet, G z) ≤ ∫⁻ z : ℂ, G z :=
    setLIntegral_le_lintegral _ _
  refine (lt_of_le_of_lt hrestrict_le ?_).ne
  rw [← hprod, Measure.volume_eq_prod]
  change ∫⁻ a : ℝ × ℝ, (G ∘ Complex.measurableEquivRealProd.symm) a ∂volume.prod volume < ∞
  rw [lintegral_prod _
    (hG_meas.comp Complex.measurableEquivRealProd.symm.measurable).aemeasurable]
  have hbound : ∀ x y : ℝ, G (Complex.measurableEquivRealProd.symm (x, y)) ≤
      ENNReal.ofReal ((1 + x ^ 2)⁻¹) *
        (if 0 < y then ENNReal.ofReal ((y + 1) ^ (-(k : ℝ))) else 0) := by
    intro x y
    by_cases hy : 0 < y
    · simp only [G, Complex.measurableEquivRealProd_symm_apply, hy, ↓reduceIte]
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (by positivity))]
      apply ENNReal.ofReal_le_ofReal
      have ha1 : 1 + x ^ 2 ≤ x ^ 2 + (y + 1) ^ 2 := by nlinarith
      have ha2 : (y + 1) ^ 2 ≤ x ^ 2 + (y + 1) ^ 2 := by nlinarith
      have hy1 : 0 < y + 1 := by linarith
      have hpow_le : (1 + x ^ 2) * (y + 1) ^ (2 * k - 2) ≤ (x ^ 2 + (y + 1) ^ 2) ^ k := by
        have hk2 : k = 2 + (k - 2) := (Nat.add_sub_cancel' hk).symm
        have h2k : 2 * k - 2 = 2 + 2 * (k - 2) := by omega
        conv_rhs => rw [hk2, pow_add]
        rw [h2k, pow_add, ← mul_assoc]
        have hbase : (1 + x ^ 2) * (y + 1) ^ 2 ≤ (x ^ 2 + (y + 1) ^ 2) ^ 2 := by
          rw [sq (x ^ 2 + (y + 1) ^ 2)]
          exact mul_le_mul ha1 ha2 (by positivity) (by positivity)
        have hrest : (y + 1) ^ (2 * (k - 2)) ≤ (x ^ 2 + (y + 1) ^ 2) ^ (k - 2) := by
          rw [pow_mul]
          exact pow_le_pow_left₀ (by positivity) ha2 _
        exact mul_le_mul hbase hrest (by positivity) (by positivity)
      have hy_num : y ^ (k - 2) ≤ (y + 1) ^ (k - 2) :=
        pow_le_pow_left₀ hy.le (by linarith) _
      have hrpow : (y + 1) ^ (-(k : ℝ)) = ((y + 1) ^ k)⁻¹ := by
        rw [Real.rpow_neg hy1.le, Real.rpow_natCast]
      rw [hrpow, inv_pow]
      calc
        y ^ (k - 2) * ((x ^ 2 + (y + 1) ^ 2) ^ k)⁻¹
            ≤ (y + 1) ^ (k - 2) * ((1 + x ^ 2) * (y + 1) ^ (2 * k - 2))⁻¹ :=
          mul_le_mul hy_num (inv_anti₀ (by positivity) hpow_le) (by positivity) (by positivity)
        _ = (1 + x ^ 2)⁻¹ * ((y + 1) ^ k)⁻¹ := by
          have hk2 : 2 * k - 2 = (k - 2) + k := by omega
          rw [hk2, pow_add, mul_inv, mul_inv]
          field_simp [hy1.ne']
    · simp [G, hy]
  have hmeas_y : Measurable (fun y : ℝ ↦
      if 0 < y then ENNReal.ofReal ((y + 1) ^ (-(k : ℝ))) else 0) :=
    Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const
  have hle_prod : (∫⁻ x : ℝ, ∫⁻ y : ℝ, G (Complex.measurableEquivRealProd.symm (x, y))) ≤
      (∫⁻ x : ℝ, ENNReal.ofReal ((1 + x ^ 2)⁻¹)) *
        ∫⁻ y : ℝ, if 0 < y then ENNReal.ofReal ((y + 1) ^ (-(k : ℝ))) else 0 := by
    calc
      (∫⁻ x : ℝ, ∫⁻ y : ℝ, G (Complex.measurableEquivRealProd.symm (x, y)))
          ≤ ∫⁻ x : ℝ, ∫⁻ y : ℝ, ENNReal.ofReal ((1 + x ^ 2)⁻¹) *
            (if 0 < y then ENNReal.ofReal ((y + 1) ^ (-(k : ℝ))) else 0) :=
        lintegral_mono fun x ↦ lintegral_mono fun y ↦ hbound x y
      _ = (∫⁻ x : ℝ, ENNReal.ofReal ((1 + x ^ 2)⁻¹)) *
            ∫⁻ y : ℝ, if 0 < y then ENNReal.ofReal ((y + 1) ^ (-(k : ℝ))) else 0 := by
        simp_rw [lintegral_const_mul _ hmeas_y]
        rw [lintegral_mul_const _ (by fun_prop)]
  refine lt_of_le_of_lt hle_prod (ENNReal.mul_lt_top ?_ ?_)
  · have hint := integrable_inv_one_add_sq.hasFiniteIntegral
    refine lt_of_eq_of_lt ?_ hint
    refine lintegral_congr fun x ↦ ?_
    rw [Real.eNorm_of_nonneg (inv_nonneg.mpr (by positivity))]
  · have hlt : (-(k : ℝ)) < -1 := by
      have : (2 : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    have hint_rpow := (integrableOn_Ioi_rpow_of_lt hlt zero_lt_one).hasFiniteIntegral
    have hshift : (∫⁻ y : ℝ, if 0 < y then ENNReal.ofReal ((y + 1) ^ (-(k : ℝ))) else 0) =
        ∫⁻ u : ℝ in Set.Ioi 1, ‖u ^ (-(k : ℝ))‖ₑ := by
      have h1 : (∫⁻ y : ℝ, if 0 < y then ENNReal.ofReal ((y + 1) ^ (-(k : ℝ))) else 0) =
          ∫⁻ y : ℝ in Set.Ioi 0, ENNReal.ofReal ((y + 1) ^ (-(k : ℝ))) := by
        rw [← lintegral_indicator measurableSet_Ioi]
        congr 1
      rw [h1]
      have hmp_shift : MeasurePreserving (fun y : ℝ ↦ y + 1) (volume.restrict (Set.Ioi 0))
          (volume.restrict (Set.Ioi 1)) := by
        have hmp_pre :=
          (measurePreserving_add_right volume (1 : ℝ)).restrict_preimage
            (s := Set.Ioi (1 : ℝ)) measurableSet_Ioi
        have hpre_eq : (fun y : ℝ ↦ y + 1) ⁻¹' Set.Ioi 1 = Set.Ioi 0 := by
          ext y
          simp only [Set.mem_preimage, Set.mem_Ioi]
          constructor <;> intro h <;> linarith
        rwa [hpre_eq] at hmp_pre
      rw [← hmp_shift.lintegral_comp (by fun_prop)]
      refine setLIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
      have hy1 : 0 < y + 1 := by linarith [Set.mem_Ioi.mp hy]
      rw [Real.eNorm_of_nonneg (Real.rpow_nonneg hy1.le _)]
    rw [hshift]
    exact hint_rpow

/-- Lowest-weight vector `w_k(z) = (z + i)⁻ᵏ` bundled in `BergmanSpace k` (`k ≥ 2`). -/
def sl2LowestWeight (k : ℕ) (hk : 2 ≤ k) : BergmanSpace k :=
  (memLp_sl2LowestWeightFn hk).toLp (sl2LowestWeightFn k)

theorem sl2LowestWeight_ae (k : ℕ) (hk : 2 ≤ k) :
    (sl2LowestWeight k hk : UpperHalfPlane → ℂ) =ᵐ[bergmanMeasure k] sl2LowestWeightFn k :=
  MemLp.coeFn_toLp _

/-- `SO(2)`-covariance in `BergmanSpace k`: `ρ_k(so2Mat t) w_k = e^{-i k t} • w_k`. -/
theorem sl2LowestWeight_so2 (k : ℕ) (hk : 2 ≤ k) (t : ℝ) :
    sl2DiscreteSeriesRep k (so2Mat t) (sl2LowestWeight k hk) =
      Complex.exp (-(k : ℂ) * t * Complex.I) • sl2LowestWeight k hk := by
  apply Lp.ext
  filter_upwards [sl2DiscreteSeriesRep_ae k (so2Mat t) (sl2LowestWeight k hk),
    (quasiMeasurePreserving_smul_bergmanMeasure k (so2Mat t)⁻¹).ae_eq_comp
      (sl2LowestWeight_ae k hk),
    Lp.coeFn_smul (Complex.exp (-(k : ℂ) * t * Complex.I)) (sl2LowestWeight k hk),
    sl2LowestWeight_ae k hk] with z hz1 hz2 hz3 hz4
  dsimp only [Function.comp_apply] at hz2
  rw [hz1, sl2DiscreteActionFn_apply, hz2, ← sl2DiscreteActionFn_apply,
    sl2DiscreteActionFn_so2_lowestWeight, hz3, Pi.smul_apply, smul_eq_mul, hz4]

/-- Discrete-series fiducial functional `F_k(f) = ⟪w_k, f⟫_ℂ` on `BergmanSpace k` (`k ≥ 2`). -/
def sl2DiscreteFiducial (k : ℕ) (hk : 2 ≤ k) : BergmanSpace k →ₗ[ℂ] ℂ :=
  innerSL ℂ (sl2LowestWeight k hk)

theorem sl2DiscreteFiducial_def (k : ℕ) (hk : 2 ≤ k) (f : BergmanSpace k) :
    sl2DiscreteFiducial k hk f = ⟪sl2LowestWeight k hk, f⟫_ℂ := by rfl

@[simp, grind =]
theorem sl2DiscreteFiducial_apply (k : ℕ) (hk : 2 ≤ k) (f : BergmanSpace k) :
    sl2DiscreteFiducial k hk f = ⟪sl2LowestWeight k hk, f⟫_ℂ := by rfl

/-- `SO(2)`-covariance of the discrete-series fiducial functional `F_k`:
`F_k (ρ_k(so2Mat t) f) = e^{-i k t} * F_k f`. -/
theorem sl2DiscreteFiducial_so2 (k : ℕ) (hk : 2 ≤ k) (t : ℝ) (f : BergmanSpace k) :
    sl2DiscreteFiducial k hk (sl2DiscreteSeriesRep k (so2Mat t) f) =
      Complex.exp (-(k : ℂ) * t * Complex.I) * sl2DiscreteFiducial k hk f := by
  rw [sl2DiscreteFiducial_apply, sl2DiscreteFiducial_apply]
  calc
    ⟪sl2LowestWeight k hk, sl2DiscreteSeriesRep k (so2Mat t) f⟫_ℂ
        = ⟪sl2DiscreteSeriesRep k (so2Mat t)⁻¹ (sl2LowestWeight k hk),
            sl2DiscreteSeriesRep k (so2Mat t)⁻¹ (sl2DiscreteSeriesRep k (so2Mat t) f)⟫_ℂ :=
          (sl2DiscreteSeriesRep_inner k (so2Mat t)⁻¹ _ _).symm
    _ = ⟪sl2DiscreteSeriesRep k (so2Mat (-t)) (sl2LowestWeight k hk), f⟫_ℂ := by
          rw [so2Mat_inv, ← mul_apply_eq_comp, ← map_mul, ← so2Mat_add, neg_add_cancel,
            so2Mat_zero, map_one, one_apply_eq_self]
    _ = ⟪Complex.exp (-(k : ℂ) * (-t : ℝ) * Complex.I) • sl2LowestWeight k hk, f⟫_ℂ := by
          rw [sl2LowestWeight_so2 k hk (-t)]
    _ = Complex.exp (-(k : ℂ) * t * Complex.I) * ⟪sl2LowestWeight k hk, f⟫_ℂ := by
          rw [inner_smul_left, ← Complex.exp_conj]
          congr 2
          simp [map_mul, Complex.conj_ofReal]

/-- The `SO(2)`-weight-`m` isotypic subspace `{ v : H | ∀ t, ρ (so2Mat t) v = e^{i m t} • v }`
for any `SL(2, ℝ)` representation `ρ`. -/
def so2WeightSubspace {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ρ : Representation ℂ SL(2, ℝ) H) (m : ℤ) : Submodule ℂ H where
  carrier := {v : H | ∀ t : ℝ, ρ (so2Mat t) v = Complex.exp ((m : ℂ) * t * Complex.I) • v}
  add_mem' {u v} hu hv t := by rw [map_add, hu t, hv t, smul_add]
  zero_mem' t := by simp
  smul_mem' c v hv t := by rw [map_smul, hv t, smul_comm]

theorem mem_so2WeightSubspace_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ρ : Representation ℂ SL(2, ℝ) H} {m : ℤ} {v : H} :
    v ∈ so2WeightSubspace ρ m ↔
      ∀ t : ℝ, ρ (so2Mat t) v = Complex.exp ((m : ℂ) * t * Complex.I) • v := Iff.rfl

/-- Distinct `SO(2)`-weight subspaces are mutually orthogonal for any unitary `SL(2, ℝ)`
representation. -/
theorem so2WeightSubspace_orthogonal {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ρ : Representation ℂ SL(2, ℝ) H}
    (hunit : ∀ (g : SL(2, ℝ)) (x y : H), ⟪ρ g x, ρ g y⟫_ℂ = ⟪x, y⟫_ℂ)
    {m₁ m₂ : ℤ} (hm : m₁ ≠ m₂) {v₁ v₂ : H}
    (hv₁ : v₁ ∈ so2WeightSubspace ρ m₁) (hv₂ : v₂ ∈ so2WeightSubspace ρ m₂) :
    ⟪v₁, v₂⟫_ℂ = 0 := by
  have hm_sub : ((m₂ - m₁ : ℤ) : ℝ) ≠ 0 := by
    exact_mod_cast sub_ne_zero.mpr hm.symm
  let t : ℝ := Real.pi / ((m₂ - m₁ : ℤ) : ℝ)
  have hinner : ⟪ρ (so2Mat t) v₁, ρ (so2Mat t) v₂⟫_ℂ = ⟪v₁, v₂⟫_ℂ := hunit _ _ _
  rw [hv₁ t, hv₂ t, inner_smul_left, inner_smul_right, ← Complex.exp_conj] at hinner
  have hphase : starRingEnd ℂ ((m₁ : ℂ) * t * Complex.I) = -(m₁ : ℂ) * t * Complex.I := by
    simp [map_mul, Complex.conj_ofReal]
  rw [hphase, ← mul_assoc, ← Complex.exp_add] at hinner
  have hexp : -(m₁ : ℂ) * t * Complex.I + (m₂ : ℂ) * t * Complex.I = Real.pi * Complex.I := by
    have hmul : (((m₂ - m₁ : ℤ) : ℂ) * t) = Real.pi := by
      norm_cast
      exact mul_div_cancel₀ Real.pi hm_sub
    calc
      -(m₁ : ℂ) * t * Complex.I + (m₂ : ℂ) * t * Complex.I
          = (((m₂ - m₁ : ℤ) : ℂ) * t) * Complex.I := by push_cast; ring
      _ = Real.pi * Complex.I := by rw [hmul]
  rw [hexp, Complex.exp_pi_mul_I, neg_one_mul] at hinner
  have h2 : (2 : ℂ) * ⟪v₁, v₂⟫_ℂ = 0 := by
    calc
      (2 : ℂ) * ⟪v₁, v₂⟫_ℂ = ⟪v₁, v₂⟫_ℂ - (-⟪v₁, v₂⟫_ℂ) := by ring
      _ = 0 := sub_eq_zero.mpr hinner.symm
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

theorem sl2LowestWeight_mem_so2WeightSubspace (k : ℕ) (hk : 2 ≤ k) :
    sl2LowestWeight k hk ∈ so2WeightSubspace (sl2DiscreteSeriesRep k) (-k : ℤ) := by
  intro t
  rw [sl2LowestWeight_so2]
  simp [Int.cast_neg, Int.cast_natCast]

/-- Orthogonal jump decomposition identity in any unitary `SL(2, ℝ)` representation: a finite
linear combination `f = ∑ i ∈ s, a i • f i` of vectors from distinct `SO(2)`-weight subspaces
satisfies the Pythagorean norm identity. -/
theorem so2WeightSubspace_jump_norm_sq {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {ρ : Representation ℂ SL(2, ℝ) H}
    (hunit : ∀ (g : SL(2, ℝ)) (x y : H), ⟪ρ g x, ρ g y⟫_ℂ = ⟪x, y⟫_ℂ)
    {s : Finset ι} {w : ι → ℤ} (hw : Set.Pairwise (s : Set ι) (fun i j ↦ w i ≠ w j))
    (a : ι → ℂ) {f : ι → H} (hf : ∀ i ∈ s, f i ∈ so2WeightSubspace ρ (w i)) :
    ‖∑ i ∈ s, a i • f i‖ ^ 2 = ∑ i ∈ s, ‖a i‖ ^ 2 * ‖f i‖ ^ 2 := by
  apply Complex.ofReal_injective
  have hlhs : ((‖∑ i ∈ s, a i • f i‖ ^ 2 : ℝ) : ℂ) =
      ⟪∑ i ∈ s, a i • f i, ∑ i ∈ s, a i • f i⟫_ℂ := by
    simp [inner_self_eq_norm_sq_to_K]
  rw [hlhs, sum_inner, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [inner_sum, Finset.sum_eq_single i]
  · rw [inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K]
    have ha : (starRingEnd ℂ) (a i) * a i = (‖a i‖ : ℂ) ^ 2 := by
      rw [Complex.conj_mul']
    push_cast
    calc
      (starRingEnd ℂ) (a i) * (a i * (‖f i‖ : ℂ) ^ 2)
          = ((starRingEnd ℂ) (a i) * a i) * (‖f i‖ : ℂ) ^ 2 := by ring
      _ = (‖a i‖ : ℂ) ^ 2 * (‖f i‖ : ℂ) ^ 2 := by rw [ha]
  · intro j hj hne
    rw [inner_smul_left, inner_smul_right,
      so2WeightSubspace_orthogonal hunit (hw hi hj hne.symm) (hf i hi) (hf j hj),
      mul_zero, mul_zero]
  · intro hnot
    exact (hnot hi).elim

/-- Component extraction for finite jump decompositions across distinct `SO(2)`-weight subspaces.
-/
theorem so2WeightSubspace_jump_extract {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {ρ : Representation ℂ SL(2, ℝ) H}
    (hunit : ∀ (g : SL(2, ℝ)) (x y : H), ⟪ρ g x, ρ g y⟫_ℂ = ⟪x, y⟫_ℂ)
    {s : Finset ι} {w : ι → ℤ} (hw : Set.Pairwise (s : Set ι) (fun i j ↦ w i ≠ w j))
    (a : ι → ℂ) {f : ι → H} (hf : ∀ i ∈ s, f i ∈ so2WeightSubspace ρ (w i))
    {i₀ : ι} (hi₀ : i₀ ∈ s) :
    ⟪f i₀, ∑ i ∈ s, a i • f i⟫_ℂ = a i₀ * (‖f i₀‖ ^ 2 : ℂ) := by
  rw [inner_sum, Finset.sum_eq_single i₀]
  · rw [inner_smul_right, inner_self_eq_norm_sq_to_K]
    norm_cast
  · intro i hi hne
    rw [inner_smul_right,
      so2WeightSubspace_orthogonal hunit (hw hi₀ hi hne.symm) (hf i₀ hi₀) (hf i hi), mul_zero]
  · intro hnot
    exact (hnot hi₀).elim

/-! ### Holomorphic Bergman Subrepresentations, `TauCeti.bergmanSpace`, and `L²(𝔻)` Cayley Bridge
-/

section HolomorphicAndCayley

/-- Submodule of `BergmanSpace k` consisting of classes admitting a holomorphic representative on
`UpperHalfPlane.upperHalfPlaneSet`. -/
def holomorphicBergmanSubspace (k : ℕ) : Submodule ℂ (BergmanSpace k) where
  carrier := { f | ∃ h : ℂ → ℂ, DifferentiableOn ℂ h UpperHalfPlane.upperHalfPlaneSet ∧
    (f : UpperHalfPlane → ℂ) =ᵐ[bergmanMeasure k] fun z ↦ h (z : ℂ) }
  zero_mem' := ⟨fun _ ↦ 0, differentiableOn_const 0,
    (Lp.coeFn_zero ℂ 2 (bergmanMeasure k)).trans (Eventually.of_forall fun _ ↦ rfl)⟩
  add_mem' := by
    rintro f₁ f₂ ⟨h₁, hd₁, hae₁⟩ ⟨h₂, hd₂, hae₂⟩
    exact ⟨h₁ + h₂, hd₁.add hd₂, (Lp.coeFn_add f₁ f₂).trans (hae₁.add hae₂)⟩
  smul_mem' := by
    rintro c f ⟨h, hd, hae⟩
    exact ⟨c • h, hd.const_smul c, (Lp.coeFn_smul c f).trans (hae.const_smul c)⟩

@[simp]
theorem mem_holomorphicBergmanSubspace_iff {k : ℕ} {f : BergmanSpace k} :
    f ∈ holomorphicBergmanSubspace k ↔
      ∃ h : ℂ → ℂ, DifferentiableOn ℂ h UpperHalfPlane.upperHalfPlaneSet ∧
        (f : UpperHalfPlane → ℂ) =ᵐ[bergmanMeasure k] fun z ↦ h (z : ℂ) :=
  Iff.rfl

/-- For every `k ≥ 2`, the lowest-weight vector `w_k(z) = (z + i)⁻ᵏ` lies in
`holomorphicBergmanSubspace k`. -/
theorem sl2LowestWeight_mem_holomorphicBergmanSubspace {k : ℕ} (hk : 2 ≤ k) :
    sl2LowestWeight k hk ∈ holomorphicBergmanSubspace k := by
  refine ⟨fun z : ℂ ↦ (z + Complex.I)⁻¹ ^ k, ?_, sl2LowestWeight_ae k hk⟩
  refine DifferentiableOn.pow ?_ k
  refine (differentiableOn_id.add (differentiableOn_const Complex.I)).inv fun z hz ↦ ?_
  exact TauCeti.add_I_ne_zero_of_im_nonneg (le_of_lt hz)

/-- The discrete-series action `sl2DiscreteSeriesRep k` preserves `holomorphicBergmanSubspace k`.
-/
theorem sl2DiscreteSeriesRep_mem_holomorphicBergmanSubspace (k : ℕ) (g : SL(2, ℝ))
    {f : BergmanSpace k} (hf : f ∈ holomorphicBergmanSubspace k) :
    sl2DiscreteSeriesRep k g f ∈ holomorphicBergmanSubspace k := by
  rcases hf with ⟨h, hd, hae⟩
  let a : ℂ := ((g⁻¹ : SL(2, ℝ)) 0 0 : ℂ)
  let b : ℂ := ((g⁻¹ : SL(2, ℝ)) 0 1 : ℂ)
  let c : ℂ := ((g⁻¹ : SL(2, ℝ)) 1 0 : ℂ)
  let d : ℂ := ((g⁻¹ : SL(2, ℝ)) 1 1 : ℂ)
  let φ : ℂ → ℂ := fun z ↦ (a * z + b) / (c * z + d)
  have hden_eq : ∀ z : UpperHalfPlane,
      UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ g⁻¹) z = c * (z : ℂ) + d := by
    intro z
    simp only [UpperHalfPlane.denom, c, d]
    rfl
  have hden : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, c * z + d ≠ 0 := fun z hz ↦ by
    rw [← hden_eq ⟨z, hz⟩]
    exact UpperHalfPlane.denom_ne_zero (Matrix.SpecialLinearGroup.mapGL ℝ g⁻¹) ⟨z, hz⟩
  have hφ_maps : MapsTo φ UpperHalfPlane.upperHalfPlaneSet UpperHalfPlane.upperHalfPlaneSet := by
    intro z hz
    have hsm : φ z = ↑(g⁻¹ • (⟨z, hz⟩ : UpperHalfPlane)) := by
      rw [UpperHalfPlane.coe_specialLinearGroup_apply]
      simp only [Algebra.algebraMap_self_apply]
      rfl
    rw [hsm]
    exact (g⁻¹ • (⟨z, hz⟩ : UpperHalfPlane)).im_pos
  have hφ_diff : DifferentiableOn ℂ φ UpperHalfPlane.upperHalfPlaneSet := by
    refine DifferentiableOn.div ?_ ?_ hden
    · exact (differentiableOn_const _ |>.mul differentiableOn_id).add (differentiableOn_const _)
    · exact (differentiableOn_const _ |>.mul differentiableOn_id).add (differentiableOn_const _)
  let h' : ℂ → ℂ := fun z ↦ (c * z + d)⁻¹ ^ k * h (φ z)
  have hh'_diff : DifferentiableOn ℂ h' UpperHalfPlane.upperHalfPlaneSet := by
    refine (DifferentiableOn.pow ?_ k).mul (hd.comp hφ_diff hφ_maps)
    exact ((differentiableOn_const _ |>.mul differentiableOn_id).add
      (differentiableOn_const _)).inv hden
  refine ⟨h', hh'_diff, ?_⟩
  have hcomp := (quasiMeasurePreserving_smul_bergmanMeasure k g⁻¹).ae_eq_comp hae
  filter_upwards [sl2DiscreteSeriesRep_ae k g f, hcomp] with w hw₁ hw₂
  dsimp only [Function.comp_apply] at hw₂
  rw [hw₁, sl2DiscreteActionFn_apply, hw₂]
  have hsm_w : (↑(g⁻¹ • w) : ℂ) = φ (w : ℂ) := by
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]
    simp only [Algebra.algebraMap_self_apply]
    rfl
  simp only [h', hden_eq w, hsm_w]

/-- Weight-`k` holomorphic discrete-series subrepresentation `B_k(ℍ) ≤ BergmanSpace k`. -/
def holomorphicBergmanSubrep (k : ℕ) : Subrepresentation (sl2DiscreteSeriesRep k) where
  toSubmodule := holomorphicBergmanSubspace k
  apply_mem_toSubmodule g _ hf := sl2DiscreteSeriesRep_mem_holomorphicBergmanSubspace k g hf

/-- The open upper half-plane bundled as `TopologicalSpace.Opens ℂ`. -/
abbrev uhpOpen : TopologicalSpace.Opens ℂ :=
  ⟨UpperHalfPlane.upperHalfPlaneSet, UpperHalfPlane.isOpen_upperHalfPlaneSet⟩

/-- Under `bergmanTwoEquivUpperHalfPlaneL2`, `holomorphicBergmanSubspace 2` corresponds identically
to `TauCeti.bergmanSpace ℂ uhpOpen`. -/
theorem mem_tauCeti_bergmanSpace_iff_mem_holomorphicBergmanSubspace (f : BergmanSpace 2) :
    bergmanTwoEquivUpperHalfPlaneL2 f ∈ TauCeti.bergmanSpace ℂ uhpOpen ↔
      f ∈ holomorphicBergmanSubspace 2 := by
  rw [TauCeti.mem_bergmanSpace_iff, mem_holomorphicBergmanSubspace_iff]
  constructor
  · rintro ⟨h, hd, hae⟩
    refine ⟨h, hd, ?_⟩
    have hcoe := Lp.coeFn_compMeasurePreserving (bergmanTwoEquivUpperHalfPlaneL2 f)
      measurePreserving_coe_bergmanMeasure_two
    have hcomp := measurePreserving_coe_bergmanMeasure_two.quasiMeasurePreserving.ae_eq_comp hae
    filter_upwards [hcoe, hcomp] with z hz₁ hz₂
    dsimp only [Function.comp_apply] at hz₂
    have hsymm : bergmanTwoEquivUpperHalfPlaneL2.symm (bergmanTwoEquivUpperHalfPlaneL2 f) = f :=
      bergmanTwoEquivUpperHalfPlaneL2.symm_apply_apply f
    rw [← hsymm, bergmanTwoEquivUpperHalfPlaneL2_symm_apply, hz₁, Function.comp_apply, hz₂]
  · rintro ⟨h, hd, hae⟩
    refine ⟨h, hd, ?_⟩
    have hcoe := Lp.coeFn_compMeasurePreserving f measurePreserving_ofComplex
    have hcomp := measurePreserving_ofComplex.quasiMeasurePreserving.ae_eq_comp hae
    have hofC : ∀ᵐ z ∂(volume.restrict (uhpOpen : Set ℂ)),
        (UpperHalfPlane.ofComplex z : ℂ) = z := by
      refine ae_restrict_of_forall_mem UpperHalfPlane.isOpen_upperHalfPlaneSet.measurableSet ?_
      intro z hz
      simp [UpperHalfPlane.ofComplex_apply_of_im_pos hz]
    filter_upwards [hcoe, hcomp, hofC] with z hz₁ hz₂ hz₃
    dsimp only [Function.comp_apply] at hz₂
    rw [bergmanTwoEquivUpperHalfPlaneL2_apply, hz₁, Function.comp_apply, hz₂, hz₃]

/-- Isometric identification between `holomorphicBergmanSubspace 2` and
`TauCeti.bergmanSpace ℂ uhpOpen`. -/
def holomorphicBergmanSubspaceTwoEquiv :
    holomorphicBergmanSubspace 2 ≃ₗᵢ[ℂ] TauCeti.bergmanSpace ℂ uhpOpen where
  toFun f :=
    ⟨bergmanTwoEquivUpperHalfPlaneL2 f.1,
      (mem_tauCeti_bergmanSpace_iff_mem_holomorphicBergmanSubspace f.1).mpr f.2⟩
  invFun u :=
    ⟨bergmanTwoEquivUpperHalfPlaneL2.symm u.1,
      (mem_tauCeti_bergmanSpace_iff_mem_holomorphicBergmanSubspace _).mp (by
        rw [bergmanTwoEquivUpperHalfPlaneL2.apply_symm_apply]
        exact u.2)⟩
  map_add' f₁ f₂ := Subtype.ext (map_add bergmanTwoEquivUpperHalfPlaneL2 f₁.1 f₂.1)
  map_smul' c f := Subtype.ext (map_smul bergmanTwoEquivUpperHalfPlaneL2 c f.1)
  left_inv f := Subtype.ext (bergmanTwoEquivUpperHalfPlaneL2.symm_apply_apply f.1)
  right_inv u := Subtype.ext (bergmanTwoEquivUpperHalfPlaneL2.apply_symm_apply u.1)
  norm_map' f := bergmanTwoEquivUpperHalfPlaneL2.norm_map f.1

/-- `holomorphicBergmanSubspace 2` is a closed subspace of `BergmanSpace 2`. -/
theorem isClosed_holomorphicBergmanSubspace_two :
    IsClosed (holomorphicBergmanSubspace 2 : Set (BergmanSpace 2)) := by
  have hpre : (holomorphicBergmanSubspace 2 : Set (BergmanSpace 2)) =
      bergmanTwoEquivUpperHalfPlaneL2 ⁻¹'
        (TauCeti.bergmanSpace ℂ uhpOpen : Set UpperHalfPlaneL2) := by
    ext f
    exact (mem_tauCeti_bergmanSpace_iff_mem_holomorphicBergmanSubspace f).symm
  rw [hpre]
  exact TauCeti.BergmanSpace.isClosed.preimage bergmanTwoEquivUpperHalfPlaneL2.continuous

local instance instFactOneLeTwo : Fact ((1 : ℝ) ≤ 2) := ⟨by norm_num⟩

private lemma cayley_ball_add_I_eq {w : ℂ} (hw : w ≠ 1) :
    Complex.I * (1 + w) / (1 - w) + Complex.I = 2 * Complex.I / (1 - w) := by
  have h1 : 1 - w ≠ 0 := sub_ne_zero.mpr hw.symm
  field_simp [h1]
  ring

private lemma cayley_comp_toBall {w : ℂ} (hw : w ≠ 1) :
    ((Complex.I * (1 + w) / (1 - w) - Complex.I) /
      (Complex.I * (1 + w) / (1 - w) + Complex.I)) = w := by
  have h1 : 1 - w ≠ 0 := sub_ne_zero.mpr hw.symm
  have hnum : Complex.I * (1 + w) / (1 - w) - Complex.I = 2 * Complex.I * w / (1 - w) := by
    field_simp [h1]
    ring
  rw [hnum, cayley_ball_add_I_eq hw]
  field_simp [h1, Complex.I_ne_zero]

private lemma cayley_deriv_mul_toUHP_eq_one {w : ℂ} (hw : w ≠ 1) :
    (2 * Complex.I / (1 - w) ^ 2) *
      (2 * Complex.I / (Complex.I * (1 + w) / (1 - w) + Complex.I) ^ 2) = 1 := by
  have h1 : 1 - w ≠ 0 := sub_ne_zero.mpr hw.symm
  rw [cayley_ball_add_I_eq hw]
  field_simp [h1, Complex.I_ne_zero]

private lemma enorm_inv_sqrt_pi_sq :
    ‖((Real.sqrt Real.pi : ℂ))⁻¹‖ₑ ^ 2 = ENNReal.ofReal Real.pi⁻¹ := by
  have hnorm : ‖((Real.sqrt Real.pi : ℂ))⁻¹‖ = (Real.sqrt Real.pi)⁻¹ := by
    rw [norm_inv, Complex.norm_of_nonneg (Real.sqrt_nonneg _)]
  rw [← ofReal_norm, hnorm, ← ENNReal.ofReal_pow (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow,
    Real.sq_sqrt Real.pi_pos.le]

private lemma enorm_sqrt_pi_sq :
    ‖(Real.sqrt Real.pi : ℂ)‖ₑ ^ 2 = ENNReal.ofReal Real.pi := by
  have hnorm : ‖(Real.sqrt Real.pi : ℂ)‖ = Real.sqrt Real.pi :=
    Complex.norm_of_nonneg (Real.sqrt_nonneg _)
  rw [← ofReal_norm, hnorm, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt Real.pi_pos.le]

theorem cayley_toUHP_fn_diff (g : Complex.DiskBergmanSpace 2) :
    DifferentiableOn ℂ
      (fun z : ℂ ↦ ((Real.sqrt Real.pi : ℂ))⁻¹ * (2 * Complex.I / (z + Complex.I) ^ 2) *
        g ((z - Complex.I) / (z + Complex.I)))
      (uhpOpen : Set ℂ) := by
  have hden : ∀ z ∈ (uhpOpen : Set ℂ), z + Complex.I ≠ 0 := fun _ hz ↦
    TauCeti.add_I_ne_zero_of_im_nonneg hz.le
  have hcay_diff : DifferentiableOn ℂ (fun z : ℂ ↦ (z - Complex.I) / (z + Complex.I))
      (uhpOpen : Set ℂ) :=
    TauCeti.differentiableOn_sub_I_div_add_I.mono fun z hz ↦ hden z hz
  have hfac_diff : DifferentiableOn ℂ (fun z : ℂ ↦ 2 * Complex.I / (z + Complex.I) ^ 2)
      (uhpOpen : Set ℂ) := by
    refine (differentiableOn_const _).div ?_ (fun z hz ↦ pow_ne_zero 2 (hden z hz))
    exact ((differentiableOn_id.add (differentiableOn_const _)).pow 2)
  have hg_comp :=
    g.differentiableOn.comp hcay_diff TauCeti.bijOn_sub_I_div_add_I_upperHalfPlaneSet.mapsTo
  exact ((differentiableOn_const _).mul hfac_diff).mul hg_comp

private lemma cayley_toUHP_lintegral (g : Complex.DiskBergmanSpace 2) :
    ∫⁻ z in (uhpOpen : Set ℂ),
        ‖((Real.sqrt Real.pi : ℂ))⁻¹ * (2 * Complex.I / (z + Complex.I) ^ 2) *
          g ((z - Complex.I) / (z + Complex.I))‖ₑ ^ 2 =
      ∫⁻ w, ‖g w‖ₑ ^ 2 ∂Complex.diskAreaMeasure := by
  let φ : ℂ → ℂ := fun w ↦ Complex.I * (1 + w) / (1 - w)
  have hφ_diff : ∀ w ∈ Metric.ball (0 : ℂ) 1, DifferentiableAt ℂ φ w := fun w hw ↦
    (TauCeti.hasDerivAt_I_mul_one_add_div_one_sub (by rintro rfl; simp at hw)).differentiableAt
  have hchg := TauCeti.lintegral_image_eq_lintegral_enorm_deriv_sq_mul hφ_diff
    Metric.isOpen_ball.measurableSet TauCeti.bijOn_I_mul_one_add_div_one_sub_ball.injOn
    (fun z ↦ ‖((Real.sqrt Real.pi : ℂ))⁻¹ * (2 * Complex.I / (z + Complex.I) ^ 2) *
      g ((z - Complex.I) / (z + Complex.I))‖ₑ ^ 2)
  rw [TauCeti.bijOn_I_mul_one_add_div_one_sub_ball.image_eq] at hchg
  rw [show (uhpOpen : Set ℂ) = UpperHalfPlane.upperHalfPlaneSet from rfl, hchg]
  have hcongr : ∫⁻ w in Metric.ball (0 : ℂ) 1,
      ‖deriv φ w‖ₑ ^ 2 *
        ‖((Real.sqrt Real.pi : ℂ))⁻¹ * (2 * Complex.I / (φ w + Complex.I) ^ 2) *
          g ((φ w - Complex.I) / (φ w + Complex.I))‖ₑ ^ 2 =
      ∫⁻ w in Metric.ball (0 : ℂ) 1, ENNReal.ofReal Real.pi⁻¹ * ‖g w‖ₑ ^ 2 := by
    refine setLIntegral_congr_fun Metric.isOpen_ball.measurableSet fun w hw ↦ ?_
    have hw1 : w ≠ 1 := by rintro rfl; simp at hw
    have hderiv : deriv φ w = 2 * Complex.I / (1 - w) ^ 2 :=
      (TauCeti.hasDerivAt_I_mul_one_add_div_one_sub hw1).deriv
    have hprod : deriv φ w * (2 * Complex.I / (φ w + Complex.I) ^ 2) = 1 := by
      rw [hderiv]
      exact cayley_deriv_mul_toUHP_eq_one hw1
    have hcay : (φ w - Complex.I) / (φ w + Complex.I) = w := cayley_comp_toBall hw1
    rw [hcay, eNorm_mul, eNorm_mul, mul_pow, mul_pow, ← mul_assoc, ← mul_assoc,
      mul_right_comm (‖deriv φ w‖ₑ ^ 2) (‖((Real.sqrt Real.pi : ℂ))⁻¹‖ₑ ^ 2)
        (‖2 * Complex.I / (φ w + Complex.I) ^ 2‖ₑ ^ 2),
      ← mul_pow, ← eNorm_mul, hprod, eNorm_one, one_pow, one_mul, enorm_inv_sqrt_pi_sq]
  rw [hcongr, lintegral_const_mul' _ _ (ENNReal.ofReal_ne_top),
    Complex.diskAreaMeasure_def, lintegral_smul_measure, smul_eq_mul]

theorem cayley_toUHP_memLp (g : Complex.DiskBergmanSpace 2) :
    MemLp (fun z : ℂ ↦ ((Real.sqrt Real.pi : ℂ))⁻¹ * (2 * Complex.I / (z + Complex.I) ^ 2) *
      g ((z - Complex.I) / (z + Complex.I))) 2 (volume.restrict (uhpOpen : Set ℂ)) := by
  have hmeas : AEStronglyMeasurable
      (fun z : ℂ ↦ ((Real.sqrt Real.pi : ℂ))⁻¹ * (2 * Complex.I / (z + Complex.I) ^ 2) *
        g ((z - Complex.I) / (z + Complex.I))) (volume.restrict (uhpOpen : Set ℂ)) :=
    (cayley_toUHP_fn_diff g).continuousOn.aestronglyMeasurable
      UpperHalfPlane.isOpen_upperHalfPlaneSet.measurableSet
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hmeas]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
  refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
  rw [cayley_toUHP_lintegral g]
  have hlt := g.memLp.eLpNorm_lt_top
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal
    (by norm_num : (ENNReal.ofReal (2 : ℝ)) ≠ 0) ENNReal.ofReal_ne_top
    g.memLp.aestronglyMeasurable] at hlt
  simp only [ENNReal.toReal_ofReal zero_le_two, ENNReal.rpow_two] at hlt
  have hne : ∫⁻ w, ‖g w‖ₑ ^ 2 ∂Complex.diskAreaMeasure ≠ ⊤ := by
    intro htop
    rw [htop] at hlt
    simp at hlt
  exact hne

theorem cayley_toBall_fn_diff (u : TauCeti.bergmanSpace ℂ uhpOpen) :
    DifferentiableOn ℂ
      (fun w : ℂ ↦ (Real.sqrt Real.pi : ℂ) * (2 * Complex.I / (1 - w) ^ 2) *
        TauCeti.BergmanSpace.representative u (Complex.I * (1 + w) / (1 - w)))
      (Metric.ball (0 : ℂ) 1) := by
  have h1 : ∀ w ∈ Metric.ball (0 : ℂ) 1, 1 - w ≠ 0 := fun w hw ↦ by
    apply sub_ne_zero.mpr
    rintro rfl
    simp at hw
  have hφ_diff : DifferentiableOn ℂ (fun w : ℂ ↦ Complex.I * (1 + w) / (1 - w))
      (Metric.ball (0 : ℂ) 1) := by
    refine DifferentiableOn.div ?_ (differentiableOn_const _ |>.sub differentiableOn_id) h1
    exact (differentiableOn_const _).mul ((differentiableOn_const _).add differentiableOn_id)
  have hfac_diff : DifferentiableOn ℂ (fun w : ℂ ↦ 2 * Complex.I / (1 - w) ^ 2)
      (Metric.ball (0 : ℂ) 1) :=
    (differentiableOn_const _).div
      ((differentiableOn_const _ |>.sub differentiableOn_id).pow 2)
      (fun w hw ↦ pow_ne_zero 2 (h1 w hw))
  have hu_comp := (TauCeti.BergmanSpace.differentiableOn_representative u).comp
    hφ_diff TauCeti.bijOn_I_mul_one_add_div_one_sub_ball.mapsTo
  exact ((differentiableOn_const _).mul hfac_diff).mul hu_comp

theorem cayley_toBall_memLp (u : TauCeti.bergmanSpace ℂ uhpOpen) :
    MemLp (fun w : ℂ ↦ (Real.sqrt Real.pi : ℂ) * (2 * Complex.I / (1 - w) ^ 2) *
        TauCeti.BergmanSpace.representative u (Complex.I * (1 + w) / (1 - w)))
      (ENNReal.ofReal 2) Complex.diskAreaMeasure := by
  let Su : ℂ → ℂ := fun w ↦ (Real.sqrt Real.pi : ℂ) * (2 * Complex.I / (1 - w) ^ 2) *
    TauCeti.BergmanSpace.representative u (Complex.I * (1 + w) / (1 - w))
  have hmeas : AEStronglyMeasurable Su Complex.diskAreaMeasure :=
    Complex.aestronglyMeasurable_diskAreaMeasure_of_continuousOn
      (cayley_toBall_fn_diff u).continuousOn
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal
    (by norm_num : (ENNReal.ofReal (2 : ℝ)) ≠ 0) ENNReal.ofReal_ne_top hmeas]
  simp only [ENNReal.toReal_ofReal zero_le_two, ENNReal.rpow_two]
  refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
  rw [Complex.diskAreaMeasure_def, lintegral_smul_measure, smul_eq_mul]
  let φ : ℂ → ℂ := fun w ↦ Complex.I * (1 + w) / (1 - w)
  have hφ_diff : ∀ w ∈ Metric.ball (0 : ℂ) 1, DifferentiableAt ℂ φ w := fun w hw ↦
    (TauCeti.hasDerivAt_I_mul_one_add_div_one_sub (by rintro rfl; simp at hw)).differentiableAt
  have hchg := TauCeti.lintegral_image_eq_lintegral_enorm_deriv_sq_mul hφ_diff
    Metric.isOpen_ball.measurableSet TauCeti.bijOn_I_mul_one_add_div_one_sub_ball.injOn
    (fun z ↦ ‖TauCeti.BergmanSpace.representative u z‖ₑ ^ 2)
  rw [TauCeti.bijOn_I_mul_one_add_div_one_sub_ball.image_eq] at hchg
  have hcongr : ∫⁻ w in Metric.ball (0 : ℂ) 1, ‖Su w‖ₑ ^ 2 =
      ENNReal.ofReal Real.pi * ∫⁻ w in Metric.ball (0 : ℂ) 1,
        ‖deriv φ w‖ₑ ^ 2 * ‖TauCeti.BergmanSpace.representative u (φ w)‖ₑ ^ 2 := by
    rw [← lintegral_const_mul' _ _ (ENNReal.ofReal_ne_top)]
    · refine setLIntegral_congr_fun Metric.isOpen_ball.measurableSet fun w hw ↦ ?_
      have hw1 : w ≠ 1 := by rintro rfl; simp at hw
      have hderiv : deriv φ w = 2 * Complex.I / (1 - w) ^ 2 :=
        (TauCeti.hasDerivAt_I_mul_one_add_div_one_sub hw1).deriv
      dsimp only [Su]
      rw [eNorm_mul, eNorm_mul, mul_pow, mul_pow, enorm_sqrt_pi_sq, ← hderiv, mul_assoc]
  rw [hcongr, ← hchg, ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr Real.pi_pos.le),
    inv_mul_cancel₀ Real.pi_pos.ne', ENNReal.ofReal_one, one_mul]
  have hae : (fun z ↦ ‖TauCeti.BergmanSpace.representative u z‖ₑ ^ 2) =ᵐ[
      volume.restrict UpperHalfPlane.upperHalfPlaneSet] fun z ↦ ‖(u.1 : ℂ → ℂ) z‖ₑ ^ 2 := by
    filter_upwards [TauCeti.BergmanSpace.coeFn_ae_eq_representative u] with z hz
    rw [hz]
  rw [lintegral_congr_ae hae]
  have hlt := Lp.eLpNorm_lt_top u.1
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    (Lp.aestronglyMeasurable u.1)] at hlt
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two] at hlt
  have hne : ∫⁻ z in (uhpOpen : Set ℂ), ‖(u.1 : ℂ → ℂ) z‖ₑ ^ 2 ≠ ⊤ := by
    intro htop
    rw [htop] at hlt
    simp at hlt
  exact hne

/-- Isometric Cayley transform equivalence
`Complex.DiskBergmanSpace 2 ≃ₗᵢ[ℂ] TauCeti.bergmanSpace ℂ uhpOpen`. -/
def diskBergmanTwoEquivUHP :
    Complex.DiskBergmanSpace 2 ≃ₗᵢ[ℂ] TauCeti.bergmanSpace ℂ uhpOpen where
  toFun g :=
    TauCeti.BergmanSpace.of
      (fun z : ℂ ↦ ((Real.sqrt Real.pi : ℂ))⁻¹ * (2 * Complex.I / (z + Complex.I) ^ 2) *
        g ((z - Complex.I) / (z + Complex.I)))
      (cayley_toUHP_fn_diff g)
      (cayley_toUHP_memLp g)
  invFun u :=
    Complex.DiskBergmanSpace.mkOfDifferentiableOn 2
      (fun w : ℂ ↦ (Real.sqrt Real.pi : ℂ) * (2 * Complex.I / (1 - w) ^ 2) *
        TauCeti.BergmanSpace.representative u (Complex.I * (1 + w) / (1 - w)))
      (cayley_toBall_fn_diff u)
      (cayley_toBall_memLp u)
  map_add' g₁ g₂ := by
    apply TauCeti.BergmanSpace.ext
    intro z hz
    rw [TauCeti.BergmanSpace.representative_add _ _ hz,
      TauCeti.BergmanSpace.representative_of _ _ _ hz,
      TauCeti.BergmanSpace.representative_of _ _ _ hz,
      TauCeti.BergmanSpace.representative_of _ _ _ hz,
      Complex.DiskBergmanSpace.add_apply]
    ring
  map_smul' c g := by
    apply TauCeti.BergmanSpace.ext
    intro z hz
    rw [RingHom.id_apply, TauCeti.BergmanSpace.representative_smul _ _ hz,
      TauCeti.BergmanSpace.representative_of _ _ _ hz,
      TauCeti.BergmanSpace.representative_of _ _ _ hz,
      Complex.DiskBergmanSpace.smul_apply, smul_eq_mul]
    ring
  left_inv g := by
    apply Complex.DiskBergmanSpace.ext
    intro w hw
    have hw1 : w ≠ 1 := by rintro rfl; simp at hw
    have hphi : Complex.I * (1 + w) / (1 - w) ∈ (uhpOpen : Set ℂ) :=
      TauCeti.bijOn_I_mul_one_add_div_one_sub_ball.mapsTo hw
    rw [Complex.DiskBergmanSpace.mkOfDifferentiableOn_apply_of_mem _ _ _ _ hw,
      TauCeti.BergmanSpace.representative_of _ _ _ hphi, cayley_comp_toBall hw1]
    have hpi : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr Real.pi_pos)
    calc ((Real.sqrt Real.pi : ℂ) * (2 * Complex.I / (1 - w) ^ 2) *
          (((Real.sqrt Real.pi : ℂ))⁻¹ *
            (2 * Complex.I / (Complex.I * (1 + w) / (1 - w) + Complex.I) ^ 2) * g w))
        = ((Real.sqrt Real.pi : ℂ) * ((Real.sqrt Real.pi : ℂ))⁻¹) *
            ((2 * Complex.I / (1 - w) ^ 2) *
              (2 * Complex.I / (Complex.I * (1 + w) / (1 - w) + Complex.I) ^ 2)) * g w := by ring
      _ = 1 * 1 * g w := by rw [mul_inv_cancel₀ hpi, cayley_deriv_mul_toUHP_eq_one hw1]
      _ = g w := by ring
  right_inv u := by
    apply TauCeti.BergmanSpace.ext
    intro z hz
    have hpsi : (z - Complex.I) / (z + Complex.I) ∈ Metric.ball (0 : ℂ) 1 :=
      TauCeti.bijOn_sub_I_div_add_I_upperHalfPlaneSet.mapsTo hz
    have hzI : z + Complex.I ≠ 0 := TauCeti.add_I_ne_zero_of_im_nonneg hz.le
    have hw1 : (z - Complex.I) / (z + Complex.I) ≠ 1 := by
      rintro heq
      simp [heq] at hpsi
    have h1 : 1 - (z - Complex.I) / (z + Complex.I) = 2 * Complex.I / (z + Complex.I) := by
      field_simp [hzI]
      ring
    have hpi : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr Real.pi_pos)
    rw [TauCeti.BergmanSpace.representative_of _ _ _ hz,
      Complex.DiskBergmanSpace.mkOfDifferentiableOn_apply_of_mem _ _ _ _ hpsi,
      TauCeti.I_mul_one_add_sub_I_div_add_I_div_one_sub hzI, h1]
    calc (((Real.sqrt Real.pi : ℂ))⁻¹ * (2 * Complex.I / (z + Complex.I) ^ 2) *
          ((Real.sqrt Real.pi : ℂ) * (2 * Complex.I / (2 * Complex.I / (z + Complex.I)) ^ 2) *
            TauCeti.BergmanSpace.representative u z))
        = (((Real.sqrt Real.pi : ℂ))⁻¹ * (Real.sqrt Real.pi : ℂ)) *
            ((2 * Complex.I / (z + Complex.I) ^ 2) *
              (2 * Complex.I / (2 * Complex.I / (z + Complex.I)) ^ 2)) *
            TauCeti.BergmanSpace.representative u z := by ring
      _ = TauCeti.BergmanSpace.representative u z := by
          have hfac : (2 * Complex.I / (z + Complex.I) ^ 2) *
              (2 * Complex.I / (2 * Complex.I / (z + Complex.I)) ^ 2) = 1 := by
            field_simp [hzI, Complex.I_ne_zero]
          rw [inv_mul_cancel₀ hpi, hfac, one_mul, one_mul]
  norm_map' g := by
    change ‖TauCeti.BergmanSpace.of _ (cayley_toUHP_fn_diff g) (cayley_toUHP_memLp g)‖ = ‖g‖
    rw [TauCeti.BergmanSpace.norm_of, Complex.DiskBergmanSpace.norm_eq_eLpNorm,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        (cayley_toUHP_memLp g).aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal
        (by norm_num : (ENNReal.ofReal (2 : ℝ)) ≠ 0) ENNReal.ofReal_ne_top
        g.memLp.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat, ENNReal.toReal_ofReal zero_le_two, ENNReal.rpow_two]
    rw [cayley_toUHP_lintegral g]

/-- Isometric Cayley equivalence identifying the unit-disc Bergman space
`Complex.DiskBergmanSpace 2` with the weight-`2` holomorphic discrete-series subrepresentation
`holomorphicBergmanSubspace 2` on the upper half-plane. -/
def diskBergmanTwoEquivHolomorphicTwo :
    Complex.DiskBergmanSpace 2 ≃ₗᵢ[ℂ] holomorphicBergmanSubspace 2 :=
  diskBergmanTwoEquivUHP.trans holomorphicBergmanSubspaceTwoEquiv.symm

end HolomorphicAndCayley

end Papers.arxiv_1011_3947
