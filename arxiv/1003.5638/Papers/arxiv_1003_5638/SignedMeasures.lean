module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Venkat Anantharam, Takis Konstantopoulos,
   "Integral representation of Skorokhod reflection", arXiv:1003.5638 (v1),
   https://arxiv.org/abs/1003.5638. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.MutuallySingular
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Stieltjes
public import Mathlib.MeasureTheory.Measure.Sub
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass

import Mathlib.MeasureTheory.VectorMeasure.Decomposition.JordanSub

/-!
# Continuous Skorokhod Reflection and Locally Finite Atomless Signed Measures

This module formalizes Section 1 and the measure-theoretic carriers and cumulative increment paths
of Section 2 of Venkat Anantharam and Takis Konstantopoulos, *"Integral representation of
Skorokhod reflection"* (`arXiv:1003.5638`, `arXiv:1003.5638v1`, 29 March 2010), in Lean with
standard axioms.

## Main declarations

* `Papers.«arxiv-1003.5638».stieltjesOfContinuousMonotone`,
  `Papers.«arxiv-1003.5638».IsSkorokhodReflection`, `Papers.«arxiv-1003.5638».skorokhodRegulator`,
  `Papers.«arxiv-1003.5638».skorokhodMap`: the standard continuous one-sided Skorokhod reflection
  problem on `ℝ≥0` and Skorokhod's existence and uniqueness theorem
  (`isSkorokhodReflection_skorokhodMap`, `IsSkorokhodReflection.eq_skorokhod`,
  `existsUnique_isSkorokhodReflection`, `exists_isSkorokhodReflection_iff`).
* `Papers.«arxiv-1003.5638».LocallyFiniteSignedMeasure`,
  `Papers.«arxiv-1003.5638».IsAtomlessSignedMeasure`,
  `Papers.«arxiv-1003.5638».IsSignedDecomposition`: locally finite signed Borel measures,
  atomlessness `X({t}) = 0`, non-unique decompositions `X = A - C`, interval endpoint invariance,
  and restriction from `ℝ` to `ℝ≥0`.
* `Papers.«arxiv-1003.5638».cumul`, `Papers.«arxiv-1003.5638».intervalMass`,
  `Papers.«arxiv-1003.5638».netIncrement`, `Papers.«arxiv-1003.5638».netCumul`: cumulative masses,
  interval masses, net increments, right-continuity, and full continuity under atomlessness.

## Source correspondence

* Section 1 (lines 106–121) ↔ `stieltjesOfContinuousMonotone`, `IsSkorokhodReflection`,
  `skorokhodRegulator`, `skorokhodMap`, `isSkorokhodReflection_skorokhodMap`,
  `IsSkorokhodReflection.eq_skorokhod`, `existsUnique_isSkorokhodReflection`,
  `exists_isSkorokhodReflection_iff`.
* Section 2 (lines 178–214, eq. (3), and Footnote 1 on lines 187–190) ↔
  `LocallyFiniteSignedMeasure`, `IsAtomlessSignedMeasure`,
  `isAtomlessSignedMeasure_iff_nullSingletonClass`,
  `LocallyFiniteSignedMeasure.eval_Icc_eq_eval_Ioc`,
  `LocallyFiniteSignedMeasure.eval_Ioo_eq_eval_Ioc`, `IsSignedDecomposition`,
  `LocallyFiniteSignedMeasure.ofMeasureSub`, `restrictToNNReal`,
  `LocallyFiniteSignedMeasure.restrictToNNReal`, `IsSignedDecomposition.restrictToNNReal`.
* Section 2–3 cumulative notation (lines 195, 269–272) ↔ `cumul`, `intervalMass`, `netIncrement`,
  `netCumul`, `intervalMass_eq_measureReal_Icc`, `intervalMass_eq_measureReal_Ioo`,
  `continuousWithinAt_Ici_cumul`, `continuous_cumul`, `continuous_intervalMass`,
  `continuous_netCumul`, `continuous_netIncrement`.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Function

namespace Papers.arxiv_1003_5638

/-! ### Section 1: Standard continuous Skorokhod reflection problem -/

/-- Stieltjes function on `ℝ≥0` associated to a continuous monotone path `Y : ℝ≥0 → ℝ`. -/
noncomputable def stieltjesOfContinuousMonotone (Y : ℝ≥0 → ℝ)
    (hY_cont : Continuous Y) (hY_mono : Monotone Y) : StieltjesFunction ℝ≥0 where
  toFun := Y
  mono' := hY_mono
  right_continuous' _ := hY_cont.continuousAt.continuousWithinAt

/-- Pointwise evaluation of `stieltjesOfContinuousMonotone` recovers `Y`. -/
@[simp, grind =] theorem stieltjesOfContinuousMonotone_apply (Y : ℝ≥0 → ℝ)
    (hY_cont : Continuous Y) (hY_mono : Monotone Y) (t : ℝ≥0) :
    stieltjesOfContinuousMonotone Y hY_cont hY_mono t = Y t := by rfl

private theorem leftLim_eq_of_continuous_monotone {Y : ℝ≥0 → ℝ}
    (hY_cont : Continuous Y) (hY_mono : Monotone Y) (t : ℝ≥0) :
    Function.leftLim Y t = Y t :=
  (Monotone.continuousWithinAt_Iio_iff_leftLim_eq hY_mono).1 hY_cont.continuousAt.continuousWithinAt

/-- Stieltjes measure of `(a, b]` induced by a continuous monotone path `Y` on `ℝ≥0`. -/
theorem stieltjesOfContinuousMonotone_measure_Ioc (Y : ℝ≥0 → ℝ)
    (hY_cont : Continuous Y) (hY_mono : Monotone Y) (a b : ℝ≥0) :
    (stieltjesOfContinuousMonotone Y hY_cont hY_mono).measure (Ioc a b) =
      ENNReal.ofReal (Y b - Y a) := by simp

/-- Stieltjes measure of `[a, b]` induced by a continuous monotone path `Y` on `ℝ≥0`. -/
theorem stieltjesOfContinuousMonotone_measure_Icc (Y : ℝ≥0 → ℝ)
    (hY_cont : Continuous Y) (hY_mono : Monotone Y) (a b : ℝ≥0) :
    (stieltjesOfContinuousMonotone Y hY_cont hY_mono).measure (Icc a b) =
      ENNReal.ofReal (Y b - Y a) := by
  rw [StieltjesFunction.measure_Icc, stieltjesOfContinuousMonotone_apply]
  congr 2; exact leftLim_eq_of_continuous_monotone hY_cont hY_mono a

/-- The Stieltjes measure of a continuous monotone path on `ℝ≥0` has no atoms. -/
instance instNullSingletonClassStieltjesOfContinuousMonotone (Y : ℝ≥0 → ℝ)
    (hY_cont : Continuous Y) (hY_mono : Monotone Y) :
    NullSingletonClass (stieltjesOfContinuousMonotone Y hY_cont hY_mono).measure where
  measure_singleton a := by
    rw [StieltjesFunction.measure_singleton, stieltjesOfContinuousMonotone_apply]
    have hleft : Function.leftLim (stieltjesOfContinuousMonotone Y hY_cont hY_mono) a = Y a :=
      leftLim_eq_of_continuous_monotone hY_cont hY_mono a
    simp [hleft]

/-- Standard continuous one-sided Skorokhod reflection problem on `ℝ≥0`: given a continuous input
path `X : ℝ≥0 → ℝ`, `(Q, Y)` consists of `Q = X + Y ≥ 0` and a continuous nondecreasing regulator
`Y` with `Y 0 = 0` whose Stieltjes measure assigns zero integral to `Q`. -/
structure IsSkorokhodReflection (X Q Y : ℝ≥0 → ℝ) : Prop where
  /-- Continuity of the regulating path `Y`. -/
  continuous_regulator : Continuous Y
  /-- Monotonicity of the regulating path `Y`. -/
  monotone_regulator : Monotone Y
  /-- Initial condition `Y 0 = 0` of the regulator. -/
  regulator_zero : Y 0 = 0
  /-- Additive decomposition `Q(t) = X(t) + Y(t)`. -/
  reflected_eq : ∀ t, Q t = X t + Y t
  /-- Pointwise nonnegativity `0 ≤ Q(t)` of the reflected path. -/
  reflected_nonneg : ∀ t, 0 ≤ Q t
  /-- Complementarity `∫_{[0, ∞)} Q(s) dY(s) = 0`. -/
  complementarity :
    ∫⁻ s : ℝ≥0, ENNReal.ofReal (Q s)
      ∂(stieltjesOfContinuousMonotone Y continuous_regulator monotone_regulator).measure = 0

/-- Unfolding characterization of `IsSkorokhodReflection`. -/
theorem isSkorokhodReflection_iff {X Q Y : ℝ≥0 → ℝ} :
    IsSkorokhodReflection X Q Y ↔
      ∃ (hY_cont : Continuous Y) (hY_mono : Monotone Y),
        Y 0 = 0 ∧ (∀ t, Q t = X t + Y t) ∧ (∀ t, 0 ≤ Q t) ∧
          ∫⁻ s : ℝ≥0, ENNReal.ofReal (Q s)
            ∂(stieltjesOfContinuousMonotone Y hY_cont hY_mono).measure = 0 :=
  ⟨fun ⟨hc, hm, h0, hQ, hnn, hcp⟩ ↦ ⟨hc, hm, h0, hQ, hnn, hcp⟩,
    fun ⟨hc, hm, h0, hQ, hnn, hcp⟩ ↦ ⟨hc, hm, h0, hQ, hnn, hcp⟩⟩

/-- Nonnegativity `0 ≤ Y(t)` of any Skorokhod regulator. -/
theorem IsSkorokhodReflection.regulator_nonneg {X Q Y : ℝ≥0 → ℝ}
    (h : IsSkorokhodReflection X Q Y) (t : ℝ≥0) : 0 ≤ Y t :=
  h.regulator_zero ▸ h.monotone_regulator zero_le

/-- Necessary initial nonnegativity `0 ≤ X 0` for the existence of a Skorokhod reflection. -/
theorem IsSkorokhodReflection.init_nonneg {X Q Y : ℝ≥0 → ℝ}
    (h : IsSkorokhodReflection X Q Y) : 0 ≤ X 0 := by
  have h0 := h.reflected_nonneg 0; rwa [h.reflected_eq 0, h.regulator_zero, add_zero] at h0

/-- Continuity of the reflected path `Q` when the input path `X` is continuous. -/
theorem IsSkorokhodReflection.continuous_reflected {X Q Y : ℝ≥0 → ℝ}
    (hX : Continuous X) (h : IsSkorokhodReflection X Q Y) : Continuous Q := by
  rw [show Q = fun t ↦ X t + Y t from funext h.reflected_eq]; exact hX.add h.continuous_regulator

/-- Vanishing of the Bochner Stieltjes integral `∫_{(0, t]} Q(s) dY(s) = 0` on bounded horizons. -/
theorem IsSkorokhodReflection.setIntegral_Ioc_eq_zero {X Q Y : ℝ≥0 → ℝ}
    (hX : Continuous X) (h : IsSkorokhodReflection X Q Y) (t : ℝ≥0) :
    ∫ s in Ioc 0 t, Q s
      ∂(stieltjesOfContinuousMonotone Y h.continuous_regulator h.monotone_regulator).measure =
      0 := by
  let μ := (stieltjesOfContinuousMonotone Y h.continuous_regulator h.monotone_regulator).measure
  have hQm : Measurable fun s ↦ ENNReal.ofReal (Q s) :=
    ENNReal.measurable_ofReal.comp (h.continuous_reflected hX).measurable
  have h_le : ∫⁻ s in Ioc 0 t, ENNReal.ofReal (Q s) ∂μ ≤ ∫⁻ s, ENNReal.ofReal (Q s) ∂μ :=
    lintegral_mono' Measure.restrict_le_self le_rfl
  rw [h.complementarity, nonpos_iff_eq_zero, lintegral_eq_zero_iff hQm] at h_le
  refine integral_eq_zero_of_ae ?_
  filter_upwards [h_le] with s hs
  exact le_antisymm (ENNReal.ofReal_eq_zero.mp hs) (h.reflected_nonneg s)

/-- No Skorokhod reflection exists when `X 0 < 0`. -/
theorem not_exists_isSkorokhodReflection_of_neg {X : ℝ≥0 → ℝ} (hX0 : X 0 < 0) :
    ¬∃ Q Y, IsSkorokhodReflection X Q Y := fun ⟨_, _, h⟩ ↦ not_le_of_gt hX0 h.init_nonneg

/-- Canonical Skorokhod regulator `Y(t) = -inf_{0 ≤ s ≤ t} (X(s) ∧ 0)`. -/
noncomputable def skorokhodRegulator (X : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ :=
  -sInf ((fun s : ℝ≥0 ↦ min (X s) 0) '' Icc 0 t)

/-- Canonical one-sided Skorokhod reflection mapping
`Q(t) = X(t) ∨ sup_{0 ≤ s ≤ t} (X(t) - X(s))`. -/
noncomputable def skorokhodMap (X : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ :=
  max (X t) (sSup ((fun s : ℝ≥0 ↦ X t - X s) '' Icc 0 t))

/-- Definitional unfolding of `skorokhodRegulator`. -/
theorem skorokhodRegulator_def (X : ℝ≥0 → ℝ) (t : ℝ≥0) :
    skorokhodRegulator X t = -sInf ((fun s : ℝ≥0 ↦ min (X s) 0) '' Icc 0 t) := by rfl

/-- Definitional unfolding of `skorokhodMap`. -/
theorem skorokhodMap_def (X : ℝ≥0 → ℝ) (t : ℝ≥0) :
    skorokhodMap X t = max (X t) (sSup ((fun s : ℝ≥0 ↦ X t - X s) '' Icc 0 t)) := by rfl

/-- Value of `skorokhodRegulator` at time `0`. -/
@[simp, grind =] theorem skorokhodRegulator_zero (X : ℝ≥0 → ℝ) :
    skorokhodRegulator X 0 = -min (X 0) 0 := by simp [skorokhodRegulator]

/-- Initial condition `skorokhodRegulator X 0 = 0` when `0 ≤ X 0`. -/
theorem skorokhodRegulator_zero_of_nonneg {X : ℝ≥0 → ℝ} (hX0 : 0 ≤ X 0) :
    skorokhodRegulator X 0 = 0 := by simp [min_eq_right hX0]

/-- Value of `skorokhodMap` at time `0`. -/
@[simp, grind =] theorem skorokhodMap_zero (X : ℝ≥0 → ℝ) : skorokhodMap X 0 = max (X 0) 0 := by
  simp [skorokhodMap]

/-- Initial condition `skorokhodMap X 0 = X 0` when `0 ≤ X 0`. -/
theorem skorokhodMap_zero_of_nonneg {X : ℝ≥0 → ℝ} (hX0 : 0 ≤ X 0) : skorokhodMap X 0 = X 0 := by
  simp [max_eq_left hX0]

private theorem bddBelow_min_zero_image {X : ℝ≥0 → ℝ} (hX : Continuous X) (t : ℝ≥0) :
    BddBelow ((fun s : ℝ≥0 ↦ min (X s) 0) '' Icc 0 t) :=
  (isCompact_Icc.image (hX.min continuous_const)).bddBelow

private theorem bddAbove_sub_image {X : ℝ≥0 → ℝ} (hX : Continuous X) (t : ℝ≥0) :
    BddAbove ((fun s : ℝ≥0 ↦ X t - X s) '' Icc 0 t) :=
  (isCompact_Icc.image (continuous_const.sub hX)).bddAbove

private theorem exists_min_on_Icc {f : ℝ≥0 → ℝ} (hf : Continuous f) (t : ℝ≥0) :
    ∃ s₀ ∈ Icc 0 t, IsLeast (f '' Icc 0 t) (f s₀) := by
  obtain ⟨y, hy⟩ := (isCompact_Icc.image hf).exists_isLeast ((nonempty_Icc.2 zero_le).image f)
  rcases hy.1 with ⟨s₀, hs₀, rfl⟩; exact ⟨s₀, hs₀, hy⟩

/-- Pointwise nonnegativity of `skorokhodRegulator` for continuous `X`. -/
theorem skorokhodRegulator_nonneg {X : ℝ≥0 → ℝ} (hX : Continuous X) (t : ℝ≥0) :
    0 ≤ skorokhodRegulator X t := by
  rw [skorokhodRegulator, Left.nonneg_neg_iff]
  exact (csInf_le (bddBelow_min_zero_image hX t) ⟨0, left_mem_Icc.2 zero_le, rfl⟩).trans
    (min_le_right _ _)

/-- Monotonicity of `skorokhodRegulator` for continuous `X`. -/
theorem monotone_skorokhodRegulator {X : ℝ≥0 → ℝ} (hX : Continuous X) :
    Monotone (skorokhodRegulator X) := fun _ t₂ ht ↦ by
  rw [skorokhodRegulator, skorokhodRegulator, neg_le_neg_iff]
  exact csInf_le_csInf (bddBelow_min_zero_image hX t₂) ((nonempty_Icc.2 zero_le).image _)
    (image_mono (Icc_subset_Icc_right ht))

/-- Continuity of `skorokhodRegulator` when `X` is continuous. -/
theorem continuous_skorokhodRegulator {X : ℝ≥0 → ℝ} (hX : Continuous X) :
    Continuous (skorokhodRegulator X) := by
  let g : ℝ≥0 → ℝ := fun s ↦ min (X s) 0
  have hg : Continuous g := hX.min continuous_const
  suffices Continuous (fun t : ℝ≥0 ↦ sInf (g '' Icc 0 t)) from this.neg
  rw [Metric.continuous_iff]; intro t₀ ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hg.continuousAt (ε / 2) (half_pos hε)
  refine ⟨δ, hδ_pos, fun t ht ↦ ?_⟩
  let a := min t t₀; let b := max t t₀
  have hma_ge : sInf (g '' Icc 0 b) ≤ sInf (g '' Icc 0 a) :=
    csInf_le_csInf (bddBelow_min_zero_image hX b) ((nonempty_Icc.2 zero_le).image g)
      (image_mono (Icc_subset_Icc_right min_le_max))
  have hdist_eq : dist (sInf (g '' Icc 0 t)) (sInf (g '' Icc 0 t₀)) =
      sInf (g '' Icc 0 a) - sInf (g '' Icc 0 b) := by
    rw [Real.dist_eq]
    rcases le_total t t₀ with hle | hle
    · dsimp only [a, b] at hma_ge ⊢; rw [min_eq_left hle, max_eq_right hle] at hma_ge ⊢
      exact abs_of_nonneg (sub_nonneg.2 hma_ge)
    · dsimp only [a, b] at hma_ge ⊢; rw [min_eq_right hle, max_eq_left hle] at hma_ge ⊢
      rw [abs_sub_comm]; exact abs_of_nonneg (sub_nonneg.2 hma_ge)
  rw [hdist_eq]
  obtain ⟨u₀, hu₀_mem, hu₀_least⟩ := exists_min_on_Icc hg b
  rw [hu₀_least.csInf_eq]
  rcases le_or_gt u₀ a with hu₀a | hau₀
  · linarith [csInf_le (bddBelow_min_zero_image hX a) ⟨u₀, ⟨hu₀_mem.1, hu₀a⟩, rfl⟩]
  · have ha_dist : dist a t₀ < δ := by
      rcases min_cases t t₀ with ⟨h1, _⟩ | ⟨h1, _⟩
      · rwa [show a = t from h1]
      · simp [show a = t₀ from h1, hδ_pos]
    have hu₀_dist : dist u₀ t₀ < δ := by
      rw [NNReal.dist_eq, abs_lt] at ht ⊢
      have hmin : (t₀ : ℝ) - δ < min (t : ℝ) t₀ := lt_min (by linarith) (by linarith)
      have hmax : max (t : ℝ) t₀ < (t₀ : ℝ) + δ := max_lt (by linarith) (by linarith)
      have ha_le : min (t : ℝ) t₀ ≤ u₀ := by
        simpa only [a, NNReal.coe_min] using NNReal.coe_le_coe.2 hau₀.le
      have hu₀_le : (u₀ : ℝ) ≤ max (t : ℝ) t₀ := by
        simpa only [b, NNReal.coe_max] using NNReal.coe_le_coe.2 hu₀_mem.2
      exact ⟨by linarith, by linarith⟩
    have hga := hδ ha_dist; have hgu₀ := hδ hu₀_dist
    rw [Real.dist_eq, abs_lt] at hga hgu₀
    linarith [csInf_le (bddBelow_min_zero_image hX a) ⟨a, right_mem_Icc.2 zero_le, rfl⟩]

/-- Additive relation `skorokhodMap X t = X t + skorokhodRegulator X t` for continuous `X`. -/
theorem skorokhodMap_eq_add_skorokhodRegulator {X : ℝ≥0 → ℝ} (hX : Continuous X) (t : ℝ≥0) :
    skorokhodMap X t = X t + skorokhodRegulator X t := by
  obtain ⟨s₀, hs₀_mem, hs₀_least⟩ := exists_min_on_Icc hX t
  have hmin_eq : sInf ((fun s : ℝ≥0 ↦ min (X s) 0) '' Icc 0 t) = min (X s₀) 0 :=
    IsLeast.csInf_eq ⟨⟨s₀, hs₀_mem, rfl⟩,
      by rintro _ ⟨s, hs, rfl⟩; exact min_le_min_right 0 (hs₀_least.2 ⟨s, hs, rfl⟩)⟩
  have hsup_eq : sSup ((fun s : ℝ≥0 ↦ X t - X s) '' Icc 0 t) = X t - X s₀ :=
    IsGreatest.csSup_eq ⟨⟨s₀, hs₀_mem, rfl⟩,
      by rintro _ ⟨s, hs, rfl⟩; linarith [hs₀_least.2 ⟨s, hs, rfl⟩]⟩
  rw [skorokhodMap, skorokhodRegulator, hmin_eq, hsup_eq]
  rcases le_total (X s₀) 0 with hle | hle
  · rw [min_eq_left hle, max_eq_right (by linarith)]; ring
  · rw [min_eq_right hle, neg_zero, add_zero, max_eq_left (by linarith)]

/-- Pointwise nonnegativity of `skorokhodMap` for continuous `X`. -/
theorem skorokhodMap_nonneg {X : ℝ≥0 → ℝ} (hX : Continuous X) (t : ℝ≥0) :
    0 ≤ skorokhodMap X t := by
  have h0 : 0 ≤ sSup ((fun s : ℝ≥0 ↦ X t - X s) '' Icc 0 t) := by
    simpa using le_csSup (bddAbove_sub_image hX t) ⟨t, right_mem_Icc.2 zero_le, rfl⟩
  exact h0.trans (le_max_right _ _)

/-- Continuity of `skorokhodMap` when `X` is continuous. -/
theorem continuous_skorokhodMap {X : ℝ≥0 → ℝ} (hX : Continuous X) :
    Continuous (skorokhodMap X) := by
  rw [show skorokhodMap X = fun t ↦ X t + skorokhodRegulator X t from
    funext (skorokhodMap_eq_add_skorokhodRegulator hX)]
  exact hX.add (continuous_skorokhodRegulator hX)

/-- When `X 0 = 0`, the Skorokhod regulator simplifies to `-inf_{0 ≤ s ≤ t} X(s)`. -/
theorem skorokhodRegulator_eq_neg_sInf_of_zero {X : ℝ≥0 → ℝ} (hX : Continuous X) (hX0 : X 0 = 0)
    (t : ℝ≥0) : skorokhodRegulator X t = -sInf (X '' Icc 0 t) := by
  obtain ⟨s₀, hs₀_mem, hs₀_least⟩ := exists_min_on_Icc hX t
  have hs₀_nonpos : X s₀ ≤ 0 := hX0 ▸ hs₀_least.2 ⟨0, left_mem_Icc.2 zero_le, rfl⟩
  have h2 : sInf ((fun s : ℝ≥0 ↦ min (X s) 0) '' Icc 0 t) = X s₀ := by
    rw [← min_eq_left hs₀_nonpos]
    exact IsLeast.csInf_eq ⟨⟨s₀, hs₀_mem, rfl⟩,
      by rintro _ ⟨s, hs, rfl⟩; exact min_le_min_right 0 (hs₀_least.2 ⟨s, hs, rfl⟩)⟩
  rw [skorokhodRegulator, hs₀_least.csInf_eq, h2]

/-- When `X 0 = 0`, the Skorokhod regulator equals `sup_{0 ≤ s ≤ t} (-X(s))`. -/
theorem skorokhodRegulator_eq_sSup_neg_of_zero {X : ℝ≥0 → ℝ} (hX : Continuous X) (hX0 : X 0 = 0)
    (t : ℝ≥0) : skorokhodRegulator X t = sSup ((fun s : ℝ≥0 ↦ -X s) '' Icc 0 t) := by
  rw [skorokhodRegulator_eq_neg_sInf_of_zero hX hX0]
  obtain ⟨s₀, hs₀_mem, hs₀_least⟩ := exists_min_on_Icc hX t
  rw [hs₀_least.csInf_eq]; symm
  exact IsGreatest.csSup_eq ⟨⟨s₀, hs₀_mem, rfl⟩,
    by rintro _ ⟨s, hs, rfl⟩; exact neg_le_neg (hs₀_least.2 ⟨s, hs, rfl⟩)⟩

/-- When `X 0 = 0`, `skorokhodMap X t` equals `sup_{0 ≤ s ≤ t} (X(t) - X(s))`. -/
theorem skorokhodMap_eq_sSup_sub_of_zero {X : ℝ≥0 → ℝ} (hX : Continuous X) (hX0 : X 0 = 0)
    (t : ℝ≥0) : skorokhodMap X t = sSup ((fun s : ℝ≥0 ↦ X t - X s) '' Icc 0 t) := by
  rw [skorokhodMap, max_eq_right]
  simpa [hX0] using le_csSup (bddAbove_sub_image hX t) ⟨0, left_mem_Icc.2 zero_le, rfl⟩

/-- When `X 0 = 0`, `skorokhodMap X t` equals `X(t) - inf_{0 ≤ s ≤ t} X(s)`. -/
theorem skorokhodMap_eq_sub_sInf_of_zero {X : ℝ≥0 → ℝ} (hX : Continuous X) (hX0 : X 0 = 0)
    (t : ℝ≥0) : skorokhodMap X t = X t - sInf (X '' Icc 0 t) := by
  rw [skorokhodMap_eq_add_skorokhodRegulator hX, skorokhodRegulator_eq_neg_sInf_of_zero hX hX0,
    sub_eq_add_neg]

/-- Existence half of Skorokhod's reflection theorem: for any continuous path `X : ℝ≥0 → ℝ` with
`0 ≤ X 0`, `(skorokhodMap X, skorokhodRegulator X)` solves `IsSkorokhodReflection`. -/
theorem isSkorokhodReflection_skorokhodMap {X : ℝ≥0 → ℝ} (hX : Continuous X) (hX0 : 0 ≤ X 0) :
    IsSkorokhodReflection X (skorokhodMap X) (skorokhodRegulator X) where
  continuous_regulator := continuous_skorokhodRegulator hX
  monotone_regulator := monotone_skorokhodRegulator hX
  regulator_zero := skorokhodRegulator_zero_of_nonneg hX0
  reflected_eq := skorokhodMap_eq_add_skorokhodRegulator hX
  reflected_nonneg := skorokhodMap_nonneg hX
  complementarity := by
    let Y := skorokhodRegulator X; let Q := skorokhodMap X
    have hYc : Continuous Y := continuous_skorokhodRegulator hX
    have hYm : Monotone Y := monotone_skorokhodRegulator hX
    have hQm : Measurable fun s ↦ ENNReal.ofReal (Q s) :=
      ENNReal.measurable_ofReal.comp (continuous_skorokhodMap hX).measurable
    let μ := (stieltjesOfContinuousMonotone Y hYc hYm).measure
    rw [lintegral_eq_zero_iff hQm, EventuallyEq, ae_iff]
    let U : Set ℝ≥0 := {s : ℝ≥0 | 0 < Q s}
    have h_eq_set : {s : ℝ≥0 | ¬ENNReal.ofReal (Q s) = (0 : ℝ≥0 → ℝ≥0∞) s} = U := by
      ext s; simp [U, ENNReal.ofReal_eq_zero, not_le]
    rw [h_eq_set]
    have h_local : ∀ x : U, ∃ V : Set ℝ≥0, x.1 ∈ V ∧ IsOpen V ∧ μ V = 0 := by
      rintro ⟨s₀, hs₀ : 0 < Q s₀⟩
      have hs₀_eq : Q s₀ = X s₀ + Y s₀ := skorokhodMap_eq_add_skorokhodRegulator hX s₀
      let ε : ℝ := Q s₀ / 3; have hε : 0 < ε := by positivity
      obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp hX.continuousAt ε hε
      obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.continuousAt_iff.mp hYc.continuousAt ε hε
      let r : ℝ≥0 := ⟨min δ₁ δ₂ / 2, by positivity⟩
      have hr_pos : 0 < r := by change (0 : ℝ) < min δ₁ δ₂ / 2; positivity
      let a : ℝ≥0 := s₀ - r; let b : ℝ≥0 := s₀ + r
      have hab : a ≤ b := tsub_le_self.trans (lt_add_of_pos_right s₀ hr_pos).le
      have hdist_r : ∀ u ∈ Icc a b, dist u s₀ ≤ (r : ℝ) := fun u hu ↦ by
        rw [NNReal.dist_eq, abs_le]
        have hu1 : (s₀ : ℝ) ≤ (u : ℝ) + r := by
          simpa only [NNReal.coe_add] using NNReal.coe_le_coe.2 (tsub_le_iff_right.mp hu.1)
        have hu2 : (u : ℝ) ≤ (s₀ : ℝ) + r := by
          simpa only [b, NNReal.coe_add] using NNReal.coe_le_coe.2 hu.2
        exact ⟨by linarith, by linarith⟩
      have hr_lt₁ : (r : ℝ) < δ₁ := by change min δ₁ δ₂ / 2 < δ₁; linarith [min_le_left δ₁ δ₂]
      have hr_lt₂ : (r : ℝ) < δ₂ := by change min δ₁ δ₂ / 2 < δ₂; linarith [min_le_right δ₁ δ₂]
      have hYa_near : |Y a - Y s₀| < ε := by
        simpa [Real.dist_eq] using hδ₂ ((hdist_r a ⟨le_rfl, hab⟩).trans_lt hr_lt₂)
      have hYb_le_Ya : Y b ≤ Y a := by
        have hYa_nn : 0 ≤ Y a := skorokhodRegulator_nonneg hX a
        have h_inf : -Y a ≤ sInf ((fun s : ℝ≥0 ↦ min (X s) 0) '' Icc 0 b) :=
          le_csInf ((nonempty_Icc.2 zero_le).image _) <| by
            rintro _ ⟨u, hu, rfl⟩
            rcases le_or_gt u a with hua | hau
            · linarith [csInf_le (bddBelow_min_zero_image hX a) ⟨u, ⟨hu.1, hua⟩, rfl⟩,
                skorokhodRegulator_def X a]
            · have hXu_near : |X u - X s₀| < ε := by
                simpa [Real.dist_eq] using hδ₁ ((hdist_r u ⟨hau.le, hu.2⟩).trans_lt hr_lt₁)
              rw [abs_lt] at hXu_near hYa_near
              have : ε = (X s₀ + Y s₀) / 3 := by rw [← hs₀_eq]
              exact le_min (by linarith) (by linarith)
        linarith [skorokhodRegulator_def X b]
      have hμ_Icc : μ (Icc a b) = 0 := by
        dsimp only [μ]
        rw [stieltjesOfContinuousMonotone_measure_Icc, le_antisymm hYb_le_Ya (hYm hab),
          sub_self, ENNReal.ofReal_zero]
      rcases eq_or_lt_of_le (zero_le : 0 ≤ s₀) with rfl | hs₀_pos
      · have hsub0 : Iio b ⊆ Icc a b := fun u (hu : u < b) ↦
          ⟨by dsimp only [a]; rw [zero_tsub]; exact zero_le, le_of_lt hu⟩
        exact ⟨Iio b, lt_add_of_pos_right 0 hr_pos, isOpen_Iio, measure_mono_null hsub0 hμ_Icc⟩
      · exact ⟨Ioo a b, ⟨tsub_lt_self hs₀_pos hr_pos, lt_add_of_pos_right s₀ hr_pos⟩,
          isOpen_Ioo, measure_mono_null Ioo_subset_Icc_self hμ_Icc⟩
    choose V hV_mem hV_open hV_zero using h_local
    obtain ⟨t, ht_count, ht_eq⟩ := TopologicalSpace.isOpen_iUnion_countable V hV_open
    refine measure_mono_null (fun s hs ↦ ?_)
      ((measure_biUnion_null_iff ht_count).2 fun x _ ↦ hV_zero x)
    rw [ht_eq]; exact mem_iUnion.2 ⟨⟨s, hs⟩, hV_mem ⟨s, hs⟩⟩

/-- Uniqueness half of Skorokhod's reflection theorem: any solution `(Q, Y)` of
`IsSkorokhodReflection X Q Y` for continuous `X` equals `(skorokhodMap X, skorokhodRegulator X)`. -/
theorem IsSkorokhodReflection.eq_skorokhod {X Q Y : ℝ≥0 → ℝ} (hX : Continuous X)
    (h : IsSkorokhodReflection X Q Y) :
    Y = skorokhodRegulator X ∧ Q = skorokhodMap X := by
  have hY_eq : Y = skorokhodRegulator X := by
    ext t
    have h_ge : skorokhodRegulator X t ≤ Y t := by
      rw [skorokhodRegulator, neg_le]
      refine le_csInf ((nonempty_Icc.2 zero_le).image _) ?_
      rintro _ ⟨s, hs, rfl⟩; refine le_min ?_ (by linarith [h.regulator_nonneg t])
      linarith [h.monotone_regulator hs.2, h.reflected_eq s ▸ h.reflected_nonneg s]
    refine le_antisymm ?_ h_ge; by_contra! hlt
    let μ := (stieltjesOfContinuousMonotone Y h.continuous_regulator h.monotone_regulator).measure
    have hQ_cont : Continuous Q := h.continuous_reflected hX
    have hQm : Measurable fun s ↦ ENNReal.ofReal (Q s) :=
      ENNReal.measurable_ofReal.comp hQ_cont.measurable
    have hcomp := h.complementarity
    rw [lintegral_eq_zero_iff hQm, EventuallyEq, ae_iff] at hcomp
    have h_pos_null : μ {s : ℝ≥0 | 0 < Q s} = 0 := by
      convert hcomp using 2; ext s; simp [ENNReal.ofReal_eq_zero, not_le]
    let Z : Set ℝ≥0 := {s ∈ Icc 0 t | Q s = 0}
    by_cases hZ : Z.Nonempty
    · have hZ_compact : IsCompact Z :=
        isCompact_Icc.inter_right (isClosed_singleton.preimage hQ_cont)
      let u := sSup Z; have hu_mem : u ∈ Z := hZ_compact.sSup_mem hZ
      have hYu : Y u ≤ skorokhodRegulator X t := by
        have hXuYu : X u + Y u = 0 := by rw [← h.reflected_eq u, hu_mem.2]
        have hle := csInf_le (bddBelow_min_zero_image hX t) ⟨u, hu_mem.1, rfl⟩
        linarith [min_le_left (X u) 0, skorokhodRegulator_def X t]
      have h_sub : Ioc u t ⊆ {s : ℝ≥0 | 0 < Q s} := fun s hs ↦ by
        have hs_notMem : s ∉ Z := fun hsZ ↦ not_le_of_gt hs.1 (le_csSup hZ_compact.bddAbove hsZ)
        exact lt_of_le_of_ne (h.reflected_nonneg s) (fun h0 ↦ hs_notMem ⟨⟨zero_le, hs.2⟩, h0.symm⟩)
      have hμ0 : μ (Ioc u t) = 0 := measure_mono_null h_sub h_pos_null
      rw [stieltjesOfContinuousMonotone_measure_Ioc, ENNReal.ofReal_eq_zero] at hμ0; linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hZ
      have h_sub : Ioc 0 t ⊆ {s : ℝ≥0 | 0 < Q s} := fun s hs ↦
        lt_of_le_of_ne (h.reflected_nonneg s)
          (fun h0 ↦ by have : s ∈ Z := ⟨⟨zero_le, hs.2⟩, h0.symm⟩; simp [hZ] at this)
      have hμ0 : μ (Ioc 0 t) = 0 := measure_mono_null h_sub h_pos_null
      rw [stieltjesOfContinuousMonotone_measure_Ioc, h.regulator_zero, sub_zero,
        ENNReal.ofReal_eq_zero] at hμ0
      linarith [skorokhodRegulator_nonneg hX t]
  exact ⟨hY_eq, funext fun t ↦ by
    rw [h.reflected_eq t, hY_eq, skorokhodMap_eq_add_skorokhodRegulator hX]⟩

/-- Skorokhod's existence and uniqueness theorem for continuous paths starting at `0 ≤ X 0`. -/
theorem existsUnique_isSkorokhodReflection {X : ℝ≥0 → ℝ} (hX : Continuous X) (hX0 : 0 ≤ X 0) :
    ∃! P : (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ), IsSkorokhodReflection X P.1 P.2 := by
  refine ⟨(skorokhodMap X, skorokhodRegulator X), isSkorokhodReflection_skorokhodMap hX hX0, ?_⟩
  rintro ⟨Q, Y⟩ h; obtain ⟨rfl, rfl⟩ := h.eq_skorokhod hX; rfl

/-- Necessary and sufficient condition `0 ≤ X 0` for existence of a Skorokhod reflection of a
continuous path `X`. -/
theorem exists_isSkorokhodReflection_iff {X : ℝ≥0 → ℝ} (hX : Continuous X) :
    (∃ Q Y, IsSkorokhodReflection X Q Y) ↔ 0 ≤ X 0 :=
  ⟨fun ⟨_, _, h⟩ ↦ h.init_nonneg,
    fun hX0 ↦ ⟨skorokhodMap X, skorokhodRegulator X, isSkorokhodReflection_skorokhodMap hX hX0⟩⟩

/-! ### Section 2: Locally finite atomless signed Borel measures and decompositions -/

/-- A locally finite signed Borel measure on a topological measurable space `α`, represented
canonically by its mutually singular locally finite positive and negative Jordan parts. -/
@[ext]
structure LocallyFiniteSignedMeasure (α : Type*) [TopologicalSpace α] [MeasurableSpace α] where
  /-- Positive Jordan component of the locally finite signed measure. -/
  posPart : Measure α
  /-- Negative Jordan component of the locally finite signed measure. -/
  negPart : Measure α
  /-- Local finiteness of the positive Jordan component. -/
  isLocallyFinite_posPart : IsLocallyFiniteMeasure posPart := by infer_instance
  /-- Local finiteness of the negative Jordan component. -/
  isLocallyFinite_negPart : IsLocallyFiniteMeasure negPart := by infer_instance
  /-- Mutual singularity `X⁺ ⟂ₘ X⁻` of the positive and negative Jordan components. -/
  mutuallySingular : posPart ⟂ₘ negPart

attribute [instance] LocallyFiniteSignedMeasure.isLocallyFinite_posPart
attribute [instance] LocallyFiniteSignedMeasure.isLocallyFinite_negPart

/-- Real-valued evaluation `X(s) = X⁺(s) - X⁻(s)` of a locally finite signed measure on a set `s`
of finite variation (in particular any relatively compact Borel set or bounded interval). -/
noncomputable def LocallyFiniteSignedMeasure.eval {α : Type*} [TopologicalSpace α]
    [MeasurableSpace α] (X : LocallyFiniteSignedMeasure α) (s : Set α) : ℝ :=
  X.posPart.real s - X.negPart.real s

/-- Definitional unfolding of `LocallyFiniteSignedMeasure.eval`. -/
theorem LocallyFiniteSignedMeasure.eval_def {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    (X : LocallyFiniteSignedMeasure α) (s : Set α) :
    X.eval s = X.posPart.real s - X.negPart.real s := by rfl

/-- Evaluation of any locally finite signed measure on `∅` is `0`. -/
@[simp, grind =] theorem LocallyFiniteSignedMeasure.eval_empty {α : Type*} [TopologicalSpace α]
    [MeasurableSpace α] (X : LocallyFiniteSignedMeasure α) : X.eval ∅ = 0 := by
  simp [LocallyFiniteSignedMeasure.eval]

/-- A locally finite signed measure `X` has no atoms if `X({t}) = 0` for every point `t`. -/
class IsAtomlessSignedMeasure {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    (X : LocallyFiniteSignedMeasure α) : Prop where
  /-- Every singleton has signed measure zero. -/
  eval_singleton : ∀ x : α, X.eval {x} = 0

/-- Singleton evaluation of an atomless locally finite signed measure vanishes. -/
@[simp, grind =] theorem LocallyFiniteSignedMeasure.eval_singleton {α : Type*} [TopologicalSpace α]
    [MeasurableSpace α] (X : LocallyFiniteSignedMeasure α) [IsAtomlessSignedMeasure X] (x : α) :
    X.eval {x} = 0 := IsAtomlessSignedMeasure.eval_singleton x

/-- On a second-countable space, a locally finite signed measure `X` satisfies `X({t}) = 0` for all
`t` if and only if both Jordan components assign measure zero to every singleton. -/
theorem isAtomlessSignedMeasure_iff_nullSingletonClass {α : Type*} [TopologicalSpace α]
    [SecondCountableTopology α] [MeasurableSpace α] (X : LocallyFiniteSignedMeasure α) :
    IsAtomlessSignedMeasure X ↔ NullSingletonClass X.posPart ∧ NullSingletonClass X.negPart := by
  refine ⟨fun h ↦ ?_,
    fun ⟨_, _⟩ ↦ ⟨fun x ↦ by simp [LocallyFiniteSignedMeasure.eval, measureReal_def]⟩⟩
  let S := X.mutuallySingular.nullSet
  have hS_pos : X.posPart S = 0 := X.mutuallySingular.measure_nullSet
  have hS_neg : X.negPart Sᶜ = 0 := X.mutuallySingular.measure_compl_nullSet
  refine ⟨⟨fun x ↦ ?_⟩, ⟨fun x ↦ ?_⟩⟩
  · by_cases hx : x ∈ S
    · exact measure_mono_null (singleton_subset_iff.2 hx) hS_pos
    · have hneg0 : X.negPart.real {x} = 0 := by
        simp [measureReal_def, measure_mono_null (singleton_subset_iff.2 hx) hS_neg]
      have heval : X.posPart.real {x} - X.negPart.real {x} = 0 := h.eval_singleton x
      exact (measureReal_eq_zero_iff measure_singleton_lt_top.ne).mp (by linarith)
  · by_cases hx : x ∈ S
    · have hpos0 : X.posPart.real {x} = 0 := by
        simp [measureReal_def, measure_mono_null (singleton_subset_iff.2 hx) hS_pos]
      have heval : X.posPart.real {x} - X.negPart.real {x} = 0 := h.eval_singleton x
      exact (measureReal_eq_zero_iff measure_singleton_lt_top.ne).mp (by linarith)
    · exact measure_mono_null (singleton_subset_iff.2 hx) hS_neg

/-- The positive Jordan component of an atomless signed measure on a second-countable space has no
atoms. -/
instance instNullSingletonClassPosPart {α : Type*} [TopologicalSpace α] [SecondCountableTopology α]
    [MeasurableSpace α] (X : LocallyFiniteSignedMeasure α) [IsAtomlessSignedMeasure X] :
    NullSingletonClass X.posPart := ((isAtomlessSignedMeasure_iff_nullSingletonClass X).1 ‹_›).1

/-- The negative Jordan component of an atomless signed measure on a second-countable space has no
atoms. -/
instance instNullSingletonClassNegPart {α : Type*} [TopologicalSpace α] [SecondCountableTopology α]
    [MeasurableSpace α] (X : LocallyFiniteSignedMeasure α) [IsAtomlessSignedMeasure X] :
    NullSingletonClass X.negPart := ((isAtomlessSignedMeasure_iff_nullSingletonClass X).1 ‹_›).2

/-- When `X` has no atoms on a second-countable ordered space, `X[s, t] = X(s, t]`. -/
theorem LocallyFiniteSignedMeasure.eval_Icc_eq_eval_Ioc {α : Type*} [PartialOrder α]
    [TopologicalSpace α] [SecondCountableTopology α] [MeasurableSpace α]
    (X : LocallyFiniteSignedMeasure α) [IsAtomlessSignedMeasure X] (s t : α) :
    X.eval (Icc s t) = X.eval (Ioc s t) := by
  rw [X.eval_def, X.eval_def, measureReal_congr Ioc_ae_eq_Icc, measureReal_congr Ioc_ae_eq_Icc]

/-- When `X` has no atoms on a second-countable ordered space, `X(s, t) = X(s, t]`. -/
theorem LocallyFiniteSignedMeasure.eval_Ioo_eq_eval_Ioc {α : Type*} [PartialOrder α]
    [TopologicalSpace α] [SecondCountableTopology α] [MeasurableSpace α]
    (X : LocallyFiniteSignedMeasure α) [IsAtomlessSignedMeasure X] (s t : α) :
    X.eval (Ioo s t) = X.eval (Ioc s t) := by
  rw [X.eval_def, X.eval_def, measureReal_congr Ioo_ae_eq_Ioc, measureReal_congr Ioo_ae_eq_Ioc]

/-- When `X` has no atoms on a second-countable ordered space, `X[s, t) = X(s, t]`. -/
theorem LocallyFiniteSignedMeasure.eval_Ico_eq_eval_Ioc {α : Type*} [PartialOrder α]
    [TopologicalSpace α] [SecondCountableTopology α] [MeasurableSpace α]
    (X : LocallyFiniteSignedMeasure α) [IsAtomlessSignedMeasure X] (s t : α) :
    X.eval (Ico s t) = X.eval (Ioc s t) := by
  rw [X.eval_def, X.eval_def, measureReal_congr Ico_ae_eq_Ioc, measureReal_congr Ico_ae_eq_Ioc]

/-- The sum of two locally finite Borel measures is locally finite. -/
instance instIsLocallyFiniteMeasureAdd {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    (μ ν : Measure α) [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure ν] :
    IsLocallyFiniteMeasure (μ + ν) where
  finiteAtNhds x := by
    obtain ⟨U, hU, hμU⟩ := μ.finiteAt_nhds x; obtain ⟨V, hV, hνV⟩ := ν.finiteAt_nhds x
    refine ⟨U ∩ V, inter_mem hU hV, ?_⟩
    rw [add_apply, ENNReal.add_lt_top]
    exact ⟨(measure_mono inter_subset_left).trans_lt hμU,
      (measure_mono inter_subset_right).trans_lt hνV⟩

/-- The sum of two atomless measures is atomless. -/
instance instNullSingletonClassAdd {α : Type*} [MeasurableSpace α] (μ ν : Measure α)
    [NullSingletonClass μ] [NullSingletonClass ν] : NullSingletonClass (μ + ν) where
  measure_singleton x := by simp

/-- A pair `(A, C)` of locally finite nonnegative Borel measures is a signed decomposition
`X = A - C` of `X` if `A + X.negPart = C + X.posPart` as measures. -/
structure IsSignedDecomposition {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    (X : LocallyFiniteSignedMeasure α) (A C : Measure α) : Prop where
  /-- Local finiteness of `A`. -/
  isLocallyFinite_left : IsLocallyFiniteMeasure A := by infer_instance
  /-- Local finiteness of `C`. -/
  isLocallyFinite_right : IsLocallyFiniteMeasure C := by infer_instance
  /-- Measure-level identity `A + X⁻ = C + X⁺` encoding `X = A - C`. -/
  add_eq : A + X.negPart = C + X.posPart

/-- Unfolding characterization of `IsSignedDecomposition`. -/
theorem isSignedDecomposition_iff {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    {X : LocallyFiniteSignedMeasure α} {A C : Measure α} :
    IsSignedDecomposition X A C ↔
      IsLocallyFiniteMeasure A ∧ IsLocallyFiniteMeasure C ∧ A + X.negPart = C + X.posPart :=
  ⟨fun ⟨hA, hC, h⟩ ↦ ⟨hA, hC, h⟩, fun ⟨hA, hC, h⟩ ↦ ⟨hA, hC, h⟩⟩

/-- Canonical Jordan decomposition `X = X⁺ - X⁻`. -/
theorem LocallyFiniteSignedMeasure.isSignedDecomposition_posPart_negPart {α : Type*}
    [TopologicalSpace α] [MeasurableSpace α] (X : LocallyFiniteSignedMeasure α) :
    IsSignedDecomposition X X.posPart X.negPart where
  add_eq := add_comm _ _

/-- Non-uniqueness of `X = A - C`: adding any locally finite nonnegative measure `ν` to both `A`
and `C` yields another decomposition of `X`. -/
theorem IsSignedDecomposition.add_measure {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    {X : LocallyFiniteSignedMeasure α} {A C : Measure α} (h : IsSignedDecomposition X A C)
    (ν : Measure α) [IsLocallyFiniteMeasure ν] :
    IsSignedDecomposition X (A + ν) (C + ν) where
  isLocallyFinite_left := by let _ := h.isLocallyFinite_left; infer_instance
  isLocallyFinite_right := by let _ := h.isLocallyFinite_right; infer_instance
  add_eq := by
    calc A + ν + X.negPart = A + X.negPart + ν := by ac_rfl
      _ = C + X.posPart + ν := by rw [h.add_eq]
      _ = C + ν + X.posPart := by ac_rfl

/-- Evaluation `X(s) = A(s) - C(s)` on any set `s` where `A`, `C`, `X⁺`, and `X⁻` are finite. -/
theorem IsSignedDecomposition.eval_eq_of_ne_top {α : Type*} [TopologicalSpace α]
    [MeasurableSpace α] {X : LocallyFiniteSignedMeasure α} {A C : Measure α}
    (h : IsSignedDecomposition X A C) {s : Set α}
    (hA : A s ≠ ∞) (hC : C s ≠ ∞) (hpos : X.posPart s ≠ ∞) (hneg : X.negPart s ≠ ∞) :
    X.eval s = A.real s - C.real s := by
  have h_eq : (A + X.negPart) s = (C + X.posPart) s := by rw [h.add_eq]
  simp only [add_apply] at h_eq
  have h_real : A.real s + X.negPart.real s = C.real s + X.posPart.real s := by
    simp only [measureReal_def]
    rw [← ENNReal.toReal_add hA hneg, h_eq, ENNReal.toReal_add hC hpos]
  linarith [LocallyFiniteSignedMeasure.eval_def X s]

/-- Evaluation `X(K) = A(K) - C(K)` on any compact set `K`. -/
theorem IsSignedDecomposition.eval_eq_of_isCompact {α : Type*} [TopologicalSpace α]
    [MeasurableSpace α] {X : LocallyFiniteSignedMeasure α} {A C : Measure α}
    (h : IsSignedDecomposition X A C) {K : Set α} (hK : IsCompact K) :
    X.eval K = A.real K - C.real K := by
  let _ := h.isLocallyFinite_left; let _ := h.isLocallyFinite_right
  exact h.eval_eq_of_ne_top hK.measure_ne_top hK.measure_ne_top hK.measure_ne_top hK.measure_ne_top

/-- Evaluation `X(s, t] = A(s, t] - C(s, t]` on half-open intervals `(s, t]`. -/
theorem IsSignedDecomposition.eval_Ioc {α : Type*} [Preorder α] [TopologicalSpace α]
    [CompactIccSpace α] [MeasurableSpace α] {X : LocallyFiniteSignedMeasure α} {A C : Measure α}
    (h : IsSignedDecomposition X A C) (s t : α) :
    X.eval (Ioc s t) = A.real (Ioc s t) - C.real (Ioc s t) := by
  let _ := h.isLocallyFinite_left; let _ := h.isLocallyFinite_right
  exact h.eval_eq_of_ne_top measure_Ioc_lt_top.ne measure_Ioc_lt_top.ne
    measure_Ioc_lt_top.ne measure_Ioc_lt_top.ne

/-- Evaluation `X[s, t] = A[s, t] - C[s, t]` on closed intervals `[s, t]`. -/
theorem IsSignedDecomposition.eval_Icc {α : Type*} [Preorder α] [TopologicalSpace α]
    [CompactIccSpace α] [MeasurableSpace α] {X : LocallyFiniteSignedMeasure α} {A C : Measure α}
    (h : IsSignedDecomposition X A C) (s t : α) :
    X.eval (Icc s t) = A.real (Icc s t) - C.real (Icc s t) := by
  let _ := h.isLocallyFinite_left; let _ := h.isLocallyFinite_right
  exact h.eval_eq_of_ne_top measure_Icc_lt_top.ne measure_Icc_lt_top.ne
    measure_Icc_lt_top.ne measure_Icc_lt_top.ne

/-- Evaluation `X(s, t) = A(s, t) - C(s, t)` on open intervals `(s, t)`. -/
theorem IsSignedDecomposition.eval_Ioo {α : Type*} [Preorder α] [TopologicalSpace α]
    [CompactIccSpace α] [MeasurableSpace α] {X : LocallyFiniteSignedMeasure α} {A C : Measure α}
    (h : IsSignedDecomposition X A C) (s t : α) :
    X.eval (Ioo s t) = A.real (Ioo s t) - C.real (Ioo s t) := by
  let _ := h.isLocallyFinite_left; let _ := h.isLocallyFinite_right
  exact h.eval_eq_of_ne_top measure_Ioo_lt_top.ne measure_Ioo_lt_top.ne
    measure_Ioo_lt_top.ne measure_Ioo_lt_top.ne

/-- If `X = A - C` with `A` and `C` atomless, then `X` has no atoms. -/
theorem IsSignedDecomposition.isAtomlessSignedMeasure {α : Type*} [TopologicalSpace α]
    [SecondCountableTopology α] [MeasurableSpace α] {X : LocallyFiniteSignedMeasure α}
    {A C : Measure α} [NullSingletonClass A] [NullSingletonClass C]
    (h : IsSignedDecomposition X A C) : IsAtomlessSignedMeasure X where
  eval_singleton x := by
    let _ := h.isLocallyFinite_left; let _ := h.isLocallyFinite_right
    rw [h.eval_eq_of_ne_top measure_singleton_lt_top.ne measure_singleton_lt_top.ne
      measure_singleton_lt_top.ne measure_singleton_lt_top.ne]
    simp [measureReal_def]

private theorem le_of_mutuallySingular_of_add_eq {α : Type*} [MeasurableSpace α]
    {μ₁ ν₁ μ₂ ν₂ : Measure α} (h₁ : μ₁ ⟂ₘ ν₁) (hadd : μ₁ + ν₂ = μ₂ + ν₁) : μ₁ ≤ μ₂ := by
  have hres : (μ₁ + ν₂).restrict h₁.nullSetᶜ = (μ₂ + ν₁).restrict h₁.nullSetᶜ := by rw [hadd]
  simp only [Measure.restrict_add, h₁.restrict_compl_nullSet', h₁.restrict_compl_nullSet,
    add_zero] at hres
  exact (Measure.le_add_right le_rfl).trans (hres ▸ Measure.restrict_le_self)

private theorem eq_of_mutuallySingular_of_add_eq {α : Type*} [MeasurableSpace α]
    {μ₁ ν₁ μ₂ ν₂ : Measure α} (h₁ : μ₁ ⟂ₘ ν₁) (h₂ : μ₂ ⟂ₘ ν₂) (hadd : μ₁ + ν₂ = μ₂ + ν₁) :
    μ₁ = μ₂ ∧ ν₁ = ν₂ := by
  have hadd' : ν₁ + μ₂ = ν₂ + μ₁ := by rw [add_comm ν₁, ← hadd, add_comm]
  exact ⟨le_antisymm (le_of_mutuallySingular_of_add_eq h₁ hadd)
      (le_of_mutuallySingular_of_add_eq h₂ hadd.symm),
    le_antisymm (le_of_mutuallySingular_of_add_eq h₁.symm hadd')
      (le_of_mutuallySingular_of_add_eq h₂.symm hadd'.symm)⟩

private theorem add_sub_eq_add_sub_finite {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    μ + (ν - μ) = ν + (μ - ν) := by
  obtain ⟨E, hE⟩ := exists_isHahnDecomposition μ ν
  have hEm : MeasurableSet E := hE.measurableSet
  rw [← Measure.restrict_add_restrict_compl (μ := μ + (ν - μ)) hEm,
    ← Measure.restrict_add_restrict_compl (μ := ν + (μ - ν)) hEm]
  simp only [Measure.restrict_add, Measure.restrict_sub_eq_restrict_sub_restrict hEm,
    Measure.restrict_sub_eq_restrict_sub_restrict hEm.compl,
    Measure.sub_eq_zero_of_le hE.le_on, Measure.sub_eq_zero_of_le hE.ge_on_compl, add_zero]
  rw [add_comm (μ.restrict E), Measure.sub_add_cancel_of_le hE.le_on,
    add_comm (ν.restrict Eᶜ), Measure.sub_add_cancel_of_le hE.ge_on_compl]

private theorem sub_sigmaFinite_props {α : Type*} [MeasurableSpace α]
    (A C : Measure α) [SigmaFinite A] [SigmaFinite C] :
    ((A - C) ⟂ₘ (C - A)) ∧ A + (C - A) = C + (A - C) := by
  let S : ℕ → Set α := disjointed (spanningSets (A + C))
  have hS_meas : ∀ n, MeasurableSet (S n) :=
    MeasurableSet.disjointed (measurableSet_spanningSets (A + C))
  have hS_disj : Pairwise (Disjoint on S) := disjoint_disjointed _
  have hS_fin_A : ∀ n, IsFiniteMeasure (A.restrict (S n)) := fun n ↦ isFiniteMeasure_restrict.2
    (((A.le_add_right le_rfl _).trans
      (measure_mono (disjointed_subset _ n))).trans_lt (measure_spanningSets_lt_top _ n)).ne
  have hS_fin_C : ∀ n, IsFiniteMeasure (C.restrict (S n)) := fun n ↦ isFiniteMeasure_restrict.2
    (((C.le_add_left le_rfl _).trans
      (measure_mono (disjointed_subset _ n))).trans_lt (measure_spanningSets_lt_top _ n)).ne
  constructor
  · rw [← sum_restrict_disjointed_spanningSets (A - C) (A + C),
      ← sum_restrict_disjointed_spanningSets (C - A) (A + C), Measure.MutuallySingular.sum_left]
    intro i; rw [Measure.MutuallySingular.sum_right]; intro j
    by_cases hij : i = j
    · subst hij; let _ := hS_fin_A i; let _ := hS_fin_C i
      change (A - C).restrict (S i) ⟂ₘ (C - A).restrict (S i)
      rw [Measure.restrict_sub_eq_restrict_sub_restrict (hS_meas i),
        Measure.restrict_sub_eq_restrict_sub_restrict (hS_meas i)]
      exact Measure.mutually_singular_measure_sub
    · refine ⟨(S i)ᶜ, (hS_meas i).compl, ?_, ?_⟩
      · change (A - C).restrict (S i) (S i)ᶜ = 0
        rw [Measure.restrict_apply (hS_meas i).compl, compl_inter_self, measure_empty]
      · change (C - A).restrict (S j) (S i)ᶜᶜ = 0
        rw [compl_compl, Measure.restrict_apply (hS_meas i), (hS_disj hij).inter_eq, measure_empty]
  · rw [← sum_restrict_disjointed_spanningSets (A + (C - A)) (A + C),
      ← sum_restrict_disjointed_spanningSets (C + (A - C)) (A + C)]
    congr 1; ext n : 1; let _ := hS_fin_A n; let _ := hS_fin_C n
    change (A + (C - A)).restrict (S n) = (C + (A - C)).restrict (S n)
    rw [Measure.restrict_add, Measure.restrict_add,
      Measure.restrict_sub_eq_restrict_sub_restrict (hS_meas n),
      Measure.restrict_sub_eq_restrict_sub_restrict (hS_meas n)]
    exact add_sub_eq_add_sub_finite (A.restrict (S n)) (C.restrict (S n))

/-- Locally finite signed measure `A - C` generated by any two locally finite Borel measures `A`
and `C` on a second-countable space. -/
noncomputable def LocallyFiniteSignedMeasure.ofMeasureSub {α : Type*} [TopologicalSpace α]
    [SecondCountableTopology α] [MeasurableSpace α] (A C : Measure α)
    [IsLocallyFiniteMeasure A] [IsLocallyFiniteMeasure C] : LocallyFiniteSignedMeasure α where
  posPart := A - C
  negPart := C - A
  isLocallyFinite_posPart := Measure.isLocallyFiniteMeasure_of_le Measure.sub_le
  isLocallyFinite_negPart := Measure.isLocallyFiniteMeasure_of_le Measure.sub_le
  mutuallySingular := (sub_sigmaFinite_props A C).1

/-- Positive Jordan part `(A - C)⁺ = A - C` of `LocallyFiniteSignedMeasure.ofMeasureSub`. -/
@[simp, grind =] theorem LocallyFiniteSignedMeasure.ofMeasureSub_posPart {α : Type*}
    [TopologicalSpace α] [SecondCountableTopology α] [MeasurableSpace α] (A C : Measure α)
    [IsLocallyFiniteMeasure A] [IsLocallyFiniteMeasure C] :
    (LocallyFiniteSignedMeasure.ofMeasureSub A C).posPart = A - C := by rfl

/-- Negative Jordan part `(A - C)⁻ = C - A` of `LocallyFiniteSignedMeasure.ofMeasureSub`. -/
@[simp, grind =] theorem LocallyFiniteSignedMeasure.ofMeasureSub_negPart {α : Type*}
    [TopologicalSpace α] [SecondCountableTopology α] [MeasurableSpace α] (A C : Measure α)
    [IsLocallyFiniteMeasure A] [IsLocallyFiniteMeasure C] :
    (LocallyFiniteSignedMeasure.ofMeasureSub A C).negPart = C - A := by rfl

/-- `(A, C)` is a signed decomposition of `LocallyFiniteSignedMeasure.ofMeasureSub A C`. -/
theorem isSignedDecomposition_ofMeasureSub {α : Type*} [TopologicalSpace α]
    [SecondCountableTopology α] [MeasurableSpace α] (A C : Measure α)
    [IsLocallyFiniteMeasure A] [IsLocallyFiniteMeasure C] :
    IsSignedDecomposition (LocallyFiniteSignedMeasure.ofMeasureSub A C) A C where
  add_eq := (sub_sigmaFinite_props A C).2

/-- Every decomposition `X = A - C` recovers `X` uniquely as `ofMeasureSub A C`. -/
theorem IsSignedDecomposition.eq_ofMeasureSub {α : Type*} [TopologicalSpace α]
    [SecondCountableTopology α] [MeasurableSpace α] {X : LocallyFiniteSignedMeasure α}
    {A C : Measure α} (h : IsSignedDecomposition X A C) :
    X = @LocallyFiniteSignedMeasure.ofMeasureSub α _ _ _ A C
      h.isLocallyFinite_left h.isLocallyFinite_right := by
  let _ := h.isLocallyFinite_left; let _ := h.isLocallyFinite_right
  have h1 : A + (C + (X.posPart + (C - A))) = A + (C + ((A - C) + X.negPart)) := by
    calc A + (C + (X.posPart + (C - A))) = (A + X.negPart) + (C + (A - C)) := by
          rw [h.add_eq, ← (sub_sigmaFinite_props A C).2]; ac_rfl
      _ = A + (C + ((A - C) + X.negPart)) := by ac_rfl
  rw [Measure.add_right_inj, Measure.add_right_inj] at h1
  obtain ⟨hp, hn⟩ := eq_of_mutuallySingular_of_add_eq X.mutuallySingular
    (sub_sigmaFinite_props A C).1 h1
  exact LocallyFiniteSignedMeasure.ext hp hn

/-- Pullback restriction of a Borel measure on `ℝ` to `ℝ≥0 = [0, ∞)`. -/
noncomputable def restrictToNNReal (μ : Measure ℝ) : Measure ℝ≥0 := μ.comap ((↑) : ℝ≥0 → ℝ)

private theorem measurableEmbedding_coe_nnreal : MeasurableEmbedding ((↑) : ℝ≥0 → ℝ) :=
  NNReal.isEmbedding_coe.measurableEmbedding (NNReal.range_coe ▸ measurableSet_Ici)

/-- Set evaluation of `restrictToNNReal` via direct image in `ℝ`. -/
theorem restrictToNNReal_apply (μ : Measure ℝ) (s : Set ℝ≥0) :
    restrictToNNReal μ s = μ (((↑) : ℝ≥0 → ℝ) '' s) :=
  measurableEmbedding_coe_nnreal.comap_apply μ s

/-- Evaluation of `restrictToNNReal μ` on `(s, t] ⊆ ℝ≥0` agrees with `μ((s, t])` in `ℝ`. -/
@[simp, grind =] theorem restrictToNNReal_Ioc (μ : Measure ℝ) (s t : ℝ≥0) :
    restrictToNNReal μ (Ioc s t) = μ (Ioc (s : ℝ) (t : ℝ)) := by
  rw [restrictToNNReal_apply]; congr 1; ext x
  exact ⟨fun ⟨u, hu, hux⟩ ↦ hux ▸ hu,
    fun ⟨hxs, hxt⟩ ↦ ⟨⟨x, (NNReal.coe_nonneg s).trans hxs.le⟩, ⟨hxs, hxt⟩, rfl⟩⟩

/-- Restricting a locally finite Borel measure on `ℝ` to `ℝ≥0` preserves local finiteness. -/
instance instIsLocallyFiniteMeasureRestrictToNNReal (μ : Measure ℝ) [IsLocallyFiniteMeasure μ] :
    IsLocallyFiniteMeasure (restrictToNNReal μ) := by
  have _ : IsFiniteMeasureOnCompacts (restrictToNNReal μ) :=
    IsFiniteMeasureOnCompacts.comap' μ continuous_subtype_val measurableEmbedding_coe_nnreal
  infer_instance

/-- Restricting an atomless Borel measure on `ℝ` to `ℝ≥0` preserves atomlessness. -/
instance instNullSingletonClassRestrictToNNReal (μ : Measure ℝ) [NullSingletonClass μ] :
    NullSingletonClass (restrictToNNReal μ) where
  measure_singleton t := by rw [restrictToNNReal_apply, image_singleton, measure_singleton]

/-- Restriction of a locally finite signed Borel measure on `ℝ` to `ℝ≥0 = [0, ∞)`. -/
noncomputable def LocallyFiniteSignedMeasure.restrictToNNReal
    (X : LocallyFiniteSignedMeasure ℝ) : LocallyFiniteSignedMeasure ℝ≥0 where
  posPart := Papers.arxiv_1003_5638.restrictToNNReal X.posPart
  negPart := Papers.arxiv_1003_5638.restrictToNNReal X.negPart
  mutuallySingular := by
    let S := X.mutuallySingular.nullSet
    have hS : MeasurableSet S := X.mutuallySingular.measurableSet_nullSet
    refine ⟨((↑) : ℝ≥0 → ℝ) ⁻¹' S, hS.preimage measurableEmbedding_coe_nnreal.measurable, ?_, ?_⟩
    · rw [restrictToNNReal_apply]
      exact measure_mono_null (image_preimage_subset _ _) X.mutuallySingular.measure_nullSet
    · rw [← preimage_compl, restrictToNNReal_apply]
      exact measure_mono_null (image_preimage_subset _ _) X.mutuallySingular.measure_compl_nullSet

/-- Positive Jordan part of `X.restrictToNNReal`. -/
@[simp, grind =] theorem LocallyFiniteSignedMeasure.restrictToNNReal_posPart
    (X : LocallyFiniteSignedMeasure ℝ) :
    X.restrictToNNReal.posPart = Papers.arxiv_1003_5638.restrictToNNReal X.posPart := by rfl

/-- Negative Jordan part of `X.restrictToNNReal`. -/
@[simp, grind =] theorem LocallyFiniteSignedMeasure.restrictToNNReal_negPart
    (X : LocallyFiniteSignedMeasure ℝ) :
    X.restrictToNNReal.negPart = Papers.arxiv_1003_5638.restrictToNNReal X.negPart := by rfl

/-- Evaluation of `X.restrictToNNReal` on `(s, t] ⊆ ℝ≥0` matches `X((s, t])` on `ℝ`. -/
@[simp, grind =] theorem LocallyFiniteSignedMeasure.restrictToNNReal_eval_Ioc
    (X : LocallyFiniteSignedMeasure ℝ) (s t : ℝ≥0) :
    X.restrictToNNReal.eval (Ioc s t) = X.eval (Ioc (s : ℝ) (t : ℝ)) := by
  simp [LocallyFiniteSignedMeasure.eval, measureReal_def]

/-- Restricting an atomless locally finite signed measure from `ℝ` to `ℝ≥0` preserves
atomlessness. -/
instance instIsAtomlessSignedMeasureRestrictToNNReal (X : LocallyFiniteSignedMeasure ℝ)
    [IsAtomlessSignedMeasure X] : IsAtomlessSignedMeasure X.restrictToNNReal := by
  rw [isAtomlessSignedMeasure_iff_nullSingletonClass,
    LocallyFiniteSignedMeasure.restrictToNNReal_posPart,
    LocallyFiniteSignedMeasure.restrictToNNReal_negPart]
  exact ⟨inferInstance, inferInstance⟩

/-- Any signed decomposition `X = A - C` on `ℝ` restricts to a signed decomposition on `ℝ≥0`. -/
theorem IsSignedDecomposition.restrictToNNReal {X : LocallyFiniteSignedMeasure ℝ}
    {A C : Measure ℝ} (h : IsSignedDecomposition X A C) :
    IsSignedDecomposition X.restrictToNNReal
      (Papers.arxiv_1003_5638.restrictToNNReal A)
      (Papers.arxiv_1003_5638.restrictToNNReal C) where
  isLocallyFinite_left := by let _ := h.isLocallyFinite_left; infer_instance
  isLocallyFinite_right := by let _ := h.isLocallyFinite_right; infer_instance
  add_eq := by
    rw [LocallyFiniteSignedMeasure.restrictToNNReal_negPart,
      LocallyFiniteSignedMeasure.restrictToNNReal_posPart]
    change A.comap ((↑) : ℝ≥0 → ℝ) + X.negPart.comap ((↑) : ℝ≥0 → ℝ) =
      C.comap ((↑) : ℝ≥0 → ℝ) + X.posPart.comap ((↑) : ℝ≥0 → ℝ)
    rw [← measurableEmbedding_coe_nnreal.comap_add, h.add_eq,
      measurableEmbedding_coe_nnreal.comap_add]

/-! ### Cumulative mass, interval increments, and continuity -/

/-- Cumulative mass `A(t) := A(0, t]` of a Borel measure on `ℝ≥0`. -/
noncomputable def cumul (μ : Measure ℝ≥0) (t : ℝ≥0) : ℝ := μ.real (Ioc 0 t)

/-- Half-open interval mass `A(s, t] := A((s, t])` of a Borel measure on `ℝ≥0`. -/
noncomputable def intervalMass (μ : Measure ℝ≥0) (s t : ℝ≥0) : ℝ := μ.real (Ioc s t)

/-- Net interval increment `X(s, t] := A(s, t] - C(s, t]`. -/
noncomputable def netIncrement (A C : Measure ℝ≥0) (s t : ℝ≥0) : ℝ :=
  intervalMass A s t - intervalMass C s t

/-- Cumulative net path `X(t) := X(0, t] = A(0, t] - C(0, t]`. -/
noncomputable def netCumul (A C : Measure ℝ≥0) (t : ℝ≥0) : ℝ := netIncrement A C 0 t

/-- Definitional unfolding of `cumul`. -/
theorem cumul_def (μ : Measure ℝ≥0) (t : ℝ≥0) : cumul μ t = μ.real (Ioc 0 t) := by rfl
/-- Definitional unfolding of `intervalMass`. -/
theorem intervalMass_def (μ : Measure ℝ≥0) (s t : ℝ≥0) :
    intervalMass μ s t = μ.real (Ioc s t) := by rfl
/-- Definitional unfolding of `netIncrement`. -/
theorem netIncrement_def (A C : Measure ℝ≥0) (s t : ℝ≥0) :
    netIncrement A C s t = intervalMass A s t - intervalMass C s t := by rfl
/-- Definitional unfolding of `netCumul`. -/
theorem netCumul_def (A C : Measure ℝ≥0) (t : ℝ≥0) :
    netCumul A C t = netIncrement A C 0 t := by rfl

/-- Vanishing of `cumul` at `0`. -/
@[simp, grind =] theorem cumul_zero (μ : Measure ℝ≥0) : cumul μ 0 = 0 := by simp [cumul]
/-- Nonnegativity of `cumul`. -/
theorem cumul_nonneg (μ : Measure ℝ≥0) (t : ℝ≥0) : 0 ≤ cumul μ t := measureReal_nonneg
/-- Interval mass from `0` to `t` equals `cumul μ t`. -/
@[simp, grind =] theorem intervalMass_zero_left (μ : Measure ℝ≥0) (t : ℝ≥0) :
    intervalMass μ 0 t = cumul μ t := by rfl
/-- Vanishing of `intervalMass` on `(t, t] = ∅`. -/
@[simp, grind =] theorem intervalMass_self (μ : Measure ℝ≥0) (t : ℝ≥0) :
    intervalMass μ t t = 0 := by simp [intervalMass]
/-- Vanishing of `intervalMass μ s t` whenever `t ≤ s`. -/
theorem intervalMass_eq_zero_of_le (μ : Measure ℝ≥0) {s t : ℝ≥0} (h : t ≤ s) :
    intervalMass μ s t = 0 := by simp [intervalMass, Ioc_eq_empty_of_le h]
/-- Nonnegativity of `intervalMass`. -/
theorem intervalMass_nonneg (μ : Measure ℝ≥0) (s t : ℝ≥0) : 0 ≤ intervalMass μ s t :=
  measureReal_nonneg

/-- Monotonicity of `t ↦ μ(0, t]` for a locally finite measure `μ` on `ℝ≥0`. -/
theorem monotone_cumul (μ : Measure ℝ≥0) [IsLocallyFiniteMeasure μ] : Monotone (cumul μ) :=
  fun _ _ hst ↦ measureReal_mono (Ioc_subset_Ioc_right hst) measure_Ioc_lt_top.ne

/-- Borel measurability of `cumul μ` for a locally finite measure `μ` on `ℝ≥0`. -/
theorem measurable_cumul (μ : Measure ℝ≥0) [IsLocallyFiniteMeasure μ] : Measurable (cumul μ) :=
  (monotone_cumul μ).measurable

/-- Increment formula `μ(s, t] = μ(0, t] - μ(0, s]` for `0 ≤ s ≤ t`. -/
theorem intervalMass_eq_sub_cumul (μ : Measure ℝ≥0) [IsLocallyFiniteMeasure μ]
    {s t : ℝ≥0} (hst : s ≤ t) : intervalMass μ s t = cumul μ t - cumul μ s := by
  have hsum : μ.real (Ioc 0 s ∪ Ioc s t) = μ.real (Ioc 0 s) + μ.real (Ioc s t) :=
    measureReal_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      measure_Ioc_lt_top.ne measure_Ioc_lt_top.ne
  rw [Ioc_union_Ioc_eq_Ioc zero_le hst] at hsum
  linarith [intervalMass_def μ s t, cumul_def μ t, cumul_def μ s]

/-- Unrestricted formula `μ(s, t] = max (μ(0, t] - μ(0, s]) 0` for all `s, t : ℝ≥0`. -/
theorem intervalMass_eq_max_sub_cumul (μ : Measure ℝ≥0) [IsLocallyFiniteMeasure μ] (s t : ℝ≥0) :
    intervalMass μ s t = max (cumul μ t - cumul μ s) 0 := by
  rcases le_or_gt s t with hst | hts
  · rw [intervalMass_eq_sub_cumul μ hst, max_eq_left (sub_nonneg.2 (monotone_cumul μ hst))]
  · rw [intervalMass_eq_zero_of_le μ hts.le, eq_comm,
      max_eq_right (sub_nonpos.2 (monotone_cumul μ hts.le))]

/-- Additivity `μ(s, u] + μ(u, t] = μ(s, t]` for `s ≤ u ≤ t`. -/
theorem intervalMass_add_intervalMass (μ : Measure ℝ≥0) [IsLocallyFiniteMeasure μ]
    {s u t : ℝ≥0} (hsu : s ≤ u) (hut : u ≤ t) :
    intervalMass μ s u + intervalMass μ u t = intervalMass μ s t := by
  rw [intervalMass_eq_sub_cumul μ hsu, intervalMass_eq_sub_cumul μ hut,
    intervalMass_eq_sub_cumul μ (hsu.trans hut)]; ring

/-- Monotonicity of `t ↦ μ(s, t]` in the right endpoint. -/
theorem intervalMass_mono_right (μ : Measure ℝ≥0) [IsLocallyFiniteMeasure μ] (s : ℝ≥0) :
    Monotone (intervalMass μ s) :=
  fun _ _ ht ↦ measureReal_mono (Ioc_subset_Ioc_right ht) measure_Ioc_lt_top.ne

/-- Antitonicity of `s ↦ μ(s, t]` in the left endpoint. -/
theorem intervalMass_anti_left (μ : Measure ℝ≥0) [IsLocallyFiniteMeasure μ] (t : ℝ≥0) :
    Antitone (fun s ↦ intervalMass μ s t) :=
  fun _ _ hs ↦ measureReal_mono (Ioc_subset_Ioc_left hs) measure_Ioc_lt_top.ne

/-- Upper bound `μ(s, t] ≤ μ(0, t]`. -/
theorem intervalMass_le_cumul (μ : Measure ℝ≥0) [IsLocallyFiniteMeasure μ] (s t : ℝ≥0) :
    intervalMass μ s t ≤ cumul μ t := intervalMass_anti_left μ t zero_le

/-- Joint Borel measurability of `(s, t) ↦ μ(s, t]` on `ℝ≥0 × ℝ≥0`. -/
theorem measurable_intervalMass (μ : Measure ℝ≥0) [IsLocallyFiniteMeasure μ] :
    Measurable (fun p : ℝ≥0 × ℝ≥0 ↦ intervalMass μ p.1 p.2) := by
  rw [show (fun p : ℝ≥0 × ℝ≥0 ↦ intervalMass μ p.1 p.2) =
    fun p ↦ max (cumul μ p.2 - cumul μ p.1) 0 from
    funext fun p ↦ intervalMass_eq_max_sub_cumul μ p.1 p.2]
  have hm := measurable_cumul μ; fun_prop

/-- Under atomlessness, `μ(s, t]` agrees with the closed-interval mass `μ[s, t]`. -/
theorem intervalMass_eq_measureReal_Icc (μ : Measure ℝ≥0) [NullSingletonClass μ] (s t : ℝ≥0) :
    intervalMass μ s t = μ.real (Icc s t) := measureReal_congr Ioc_ae_eq_Icc
/-- Under atomlessness, `μ(s, t]` agrees with the open-interval mass `μ(s, t)`. -/
theorem intervalMass_eq_measureReal_Ioo (μ : Measure ℝ≥0) [NullSingletonClass μ] (s t : ℝ≥0) :
    intervalMass μ s t = μ.real (Ioo s t) := (measureReal_congr Ioo_ae_eq_Ioc).symm
/-- Under atomlessness, `μ(s, t]` agrees with the half-open interval mass `μ[s, t)`. -/
theorem intervalMass_eq_measureReal_Ico (μ : Measure ℝ≥0) [NullSingletonClass μ] (s t : ℝ≥0) :
    intervalMass μ s t = μ.real (Ico s t) := (measureReal_congr Ico_ae_eq_Ioc).symm
/-- Under atomlessness, `μ(0, t]` agrees with `μ[0, t]`. -/
theorem cumul_eq_measureReal_Icc (μ : Measure ℝ≥0) [NullSingletonClass μ] (t : ℝ≥0) :
    cumul μ t = μ.real (Icc 0 t) := intervalMass_eq_measureReal_Icc μ 0 t

/-- Right-continuity of `t ↦ μ(0, t]` holds for every locally finite measure on `ℝ≥0`. -/
theorem continuousWithinAt_Ici_cumul (μ : Measure ℝ≥0) [IsLocallyFiniteMeasure μ] (t₀ : ℝ≥0) :
    ContinuousWithinAt (cumul μ) (Ici t₀) t₀ := by
  obtain ⟨u, hu_anti, hu_gt, hu_tend⟩ := exists_seq_strictAnti_tendsto t₀
  have h_inter : (⋂ n, Ioc 0 (u n)) = Ioc 0 t₀ := by
    ext x; simp only [mem_iInter, mem_Ioc]
    exact ⟨fun h ↦ ⟨(h 0).1, ge_of_tendsto' hu_tend fun n ↦ (h n).2⟩,
      fun ⟨hx0, hxt⟩ n ↦ ⟨hx0, hxt.trans (hu_gt n).le⟩⟩
  have h_meas : Tendsto (fun n ↦ μ (Ioc 0 (u n))) atTop (𝓝 (μ (Ioc 0 t₀))) := by
    rw [← h_inter]
    exact tendsto_measure_iInter_atTop (fun _ ↦ nullMeasurableSet_Ioc)
      (fun m n hmn ↦ Ioc_subset_Ioc_right (hu_anti.antitone hmn)) ⟨0, measure_Ioc_lt_top.ne⟩
  have h_real : Tendsto (fun n ↦ cumul μ (u n)) atTop (𝓝 (cumul μ t₀)) :=
    (ENNReal.tendsto_toReal measure_Ioc_lt_top.ne).comp h_meas
  rw [Metric.continuousWithinAt_iff]; intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h_real ε hε
  refine ⟨(u N : ℝ) - t₀, sub_pos.2 (NNReal.coe_lt_coe.2 (hu_gt N)), fun t ht_mem ht_dist ↦ ?_⟩
  have ht_lt : t < u N := by
    rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 ht_mem))] at ht_dist
    exact NNReal.coe_lt_coe.1 (by linarith)
  have huN := hN N le_rfl
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (monotone_cumul μ (hu_gt N).le))] at huN
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (monotone_cumul μ ht_mem))]
  linarith [monotone_cumul μ ht_lt.le]

/-- Continuity of `t ↦ μ(0, t]` on `ℝ≥0` for any locally finite atomless Borel measure `μ`. -/
theorem continuous_cumul (μ : Measure ℝ≥0) [IsLocallyFiniteMeasure μ] [NullSingletonClass μ] :
    Continuous (cumul μ) := by
  rw [continuous_iff_continuousAt]; intro t₀
  have h_right : ContinuousWithinAt (cumul μ) (Ici t₀) t₀ := continuousWithinAt_Ici_cumul μ t₀
  have h_left : ContinuousWithinAt (cumul μ) (Iic t₀) t₀ := by
    rcases eq_or_lt_of_le (zero_le : 0 ≤ t₀) with rfl | ht₀_pos
    · rw [Metric.continuousWithinAt_iff]
      exact fun ε hε ↦ ⟨1, zero_lt_one, fun t ht _ ↦ by
        simpa [show t = 0 from le_antisymm ht zero_le] using hε⟩
    · obtain ⟨l, hl_mono, hl_mem, hl_tend⟩ := exists_seq_strictMono_tendsto' ht₀_pos
      have h_union : (⋃ n, Ioc 0 (l n)) = Ioo 0 t₀ := by
        ext x; simp only [mem_iUnion, mem_Ioc, mem_Ioo]
        refine ⟨fun ⟨n, hx0, hxl⟩ ↦ ⟨hx0, hxl.trans_lt (hl_mem n).2⟩, fun ⟨hx0, hxt⟩ ↦ ?_⟩
        obtain ⟨N, hN⟩ := ((tendsto_order.1 hl_tend).1 x hxt).exists
        exact ⟨N, hx0, hN.le⟩
      have h_meas : Tendsto (fun n ↦ μ (Ioc 0 (l n))) atTop (𝓝 (μ (Ioc 0 t₀))) := by
        rw [← measure_congr (Ioo_ae_eq_Ioc (μ := μ) (a := 0) (b := t₀)), ← h_union]
        exact tendsto_measure_iUnion_atTop
          (fun m n hmn ↦ Ioc_subset_Ioc_right (hl_mono.monotone hmn))
      have h_real : Tendsto (fun n ↦ cumul μ (l n)) atTop (𝓝 (cumul μ t₀)) :=
        (ENNReal.tendsto_toReal measure_Ioc_lt_top.ne).comp h_meas
      rw [Metric.continuousWithinAt_iff]; intro ε hε
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h_real ε hε
      refine ⟨(t₀ : ℝ) - l N, sub_pos.2 (NNReal.coe_lt_coe.2 (hl_mem N).2),
        fun t ht_mem ht_dist ↦ ?_⟩
      have hl_lt : l N < t := by
        rw [NNReal.dist_eq, abs_sub_comm,
          abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 ht_mem))] at ht_dist
        exact NNReal.coe_lt_coe.1 (by linarith)
      have hlN := hN N le_rfl
      rw [Real.dist_eq, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.2 (monotone_cumul μ (hl_mem N).2.le))] at hlN
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (monotone_cumul μ ht_mem))]
      linarith [monotone_cumul μ hl_lt.le]
  rw [Metric.continuousAt_iff]; intro ε hε
  obtain ⟨δ₁, hδ₁, H₁⟩ := Metric.continuousWithinAt_iff.mp h_left ε hε
  obtain ⟨δ₂, hδ₂, H₂⟩ := Metric.continuousWithinAt_iff.mp h_right ε hε
  exact ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun {t} ht ↦ (le_total t t₀).elim
    (fun hle ↦ H₁ hle (ht.trans_le (min_le_left _ _)))
    (fun hge ↦ H₂ hge (ht.trans_le (min_le_right _ _)))⟩

/-- Joint continuity of `(s, t) ↦ μ(s, t]` for a locally finite atomless Borel measure `μ` on
`ℝ≥0`. -/
theorem continuous_intervalMass (μ : Measure ℝ≥0) [IsLocallyFiniteMeasure μ]
    [NullSingletonClass μ] : Continuous (fun p : ℝ≥0 × ℝ≥0 ↦ intervalMass μ p.1 p.2) := by
  rw [show (fun p : ℝ≥0 × ℝ≥0 ↦ intervalMass μ p.1 p.2) =
    fun p ↦ max (cumul μ p.2 - cumul μ p.1) 0 from
    funext fun p ↦ intervalMass_eq_max_sub_cumul μ p.1 p.2]
  have hc := continuous_cumul μ; fun_prop

/-- Continuity of `s ↦ μ(s, t]` in the left endpoint for a locally finite atomless Borel measure `μ`
on `ℝ≥0`. -/
theorem continuous_intervalMass_left (μ : Measure ℝ≥0) [IsLocallyFiniteMeasure μ]
    [NullSingletonClass μ] (t : ℝ≥0) : Continuous (fun s : ℝ≥0 ↦ intervalMass μ s t) :=
  (continuous_intervalMass μ).comp (continuous_id.prodMk continuous_const)

/-- Net increment from `0` to `t` equals `netCumul A C t`. -/
@[simp, grind =] theorem netIncrement_zero_left (A C : Measure ℝ≥0) (t : ℝ≥0) :
    netIncrement A C 0 t = netCumul A C t := by rfl
/-- Expression of `netCumul A C t` as `cumul A t - cumul C t`. -/
theorem netCumul_eq_sub_cumul (A C : Measure ℝ≥0) (t : ℝ≥0) :
    netCumul A C t = cumul A t - cumul C t := by rfl
/-- Vanishing of `netCumul` at `0`. -/
@[simp, grind =] theorem netCumul_zero (A C : Measure ℝ≥0) : netCumul A C 0 = 0 := by
  simp [netCumul, netIncrement]
/-- Vanishing of `netIncrement` on `(t, t] = ∅`. -/
@[simp, grind =] theorem netIncrement_self (A C : Measure ℝ≥0) (t : ℝ≥0) :
    netIncrement A C t t = 0 := by simp [netIncrement]
/-- Vanishing of `netIncrement A C s t` whenever `t ≤ s`. -/
theorem netIncrement_eq_zero_of_le (A C : Measure ℝ≥0) {s t : ℝ≥0} (h : t ≤ s) :
    netIncrement A C s t = 0 := by simp [netIncrement, intervalMass_eq_zero_of_le _ h]

/-- Increment identity `X(s, t] = X(0, t] - X(0, s]` for `0 ≤ s ≤ t`. -/
theorem netIncrement_eq_sub_netCumul (A C : Measure ℝ≥0)
    [IsLocallyFiniteMeasure A] [IsLocallyFiniteMeasure C] {s t : ℝ≥0} (hst : s ≤ t) :
    netIncrement A C s t = netCumul A C t - netCumul A C s := by
  rw [netIncrement, intervalMass_eq_sub_cumul A hst, intervalMass_eq_sub_cumul C hst,
    netCumul_eq_sub_cumul, netCumul_eq_sub_cumul]; ring

/-- Additivity `X(s, u] + X(u, t] = X(s, t]` for `s ≤ u ≤ t`. -/
theorem netIncrement_add_netIncrement (A C : Measure ℝ≥0)
    [IsLocallyFiniteMeasure A] [IsLocallyFiniteMeasure C]
    {s u t : ℝ≥0} (hsu : s ≤ u) (hut : u ≤ t) :
    netIncrement A C s u + netIncrement A C u t = netIncrement A C s t := by
  rw [netIncrement, netIncrement, netIncrement,
    ← intervalMass_add_intervalMass A hsu hut, ← intervalMass_add_intervalMass C hsu hut]; ring

/-- Continuity of `t ↦ X(0, t]` for locally finite atomless measures `A, C` on `ℝ≥0`. -/
theorem continuous_netCumul (A C : Measure ℝ≥0) [IsLocallyFiniteMeasure A] [NullSingletonClass A]
    [IsLocallyFiniteMeasure C] [NullSingletonClass C] : Continuous (netCumul A C) :=
  (continuous_cumul A).sub (continuous_cumul C)

/-- Joint continuity of `(s, t) ↦ X(s, t]` for locally finite atomless measures `A, C` on `ℝ≥0`. -/
theorem continuous_netIncrement (A C : Measure ℝ≥0) [IsLocallyFiniteMeasure A]
    [NullSingletonClass A] [IsLocallyFiniteMeasure C] [NullSingletonClass C] :
    Continuous (fun p : ℝ≥0 × ℝ≥0 ↦ netIncrement A C p.1 p.2) :=
  (continuous_intervalMass A).sub (continuous_intervalMass C)

/-- For any decomposition `X = A - C` on `ℝ≥0`, `X((s, t])` agrees with `netIncrement A C s t`. -/
theorem IsSignedDecomposition.eval_Ioc_eq_netIncrement {X : LocallyFiniteSignedMeasure ℝ≥0}
    {A C : Measure ℝ≥0} (h : IsSignedDecomposition X A C) (s t : ℝ≥0) :
    X.eval (Ioc s t) = netIncrement A C s t := h.eval_Ioc s t

end Papers.arxiv_1003_5638
