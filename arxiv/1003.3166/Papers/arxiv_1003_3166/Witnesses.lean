module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hichem Hajaiej, "On the necessity of the
   assumptions used to prove Hardy-Littlewood and Riesz Rearrangement Inequalities",
   arXiv:1003.3166 (v1), https://arxiv.org/abs/1003.3166. Original paper copyright (c) 2010 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_1003_3166.RieszNecessity

import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Papers.arxiv_1003_3166.UnitIntervalRiesz1D
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Intended-Domain Non-Vacuity Witnesses and Local-Integrability Counterexample

This module provides complete intended-domain non-vacuity witnesses for the Riesz rearrangement
necessity theorems and a formal counterexample establishing the necessity of local integrability of
the radial kernel near `0` in `prop_3_2` (`arXiv:1003.3166v1`), proved under standard Lean axioms.

## Main declarations

* `exists_prop_3_2_witness`: complete joint non-vacuity witness on `EuclideanSpace ℝ (Fin 1)` for
  `prop_3_2` with `j r = if r < 1 then 1 else 0` and `Ψ u v = u * v`, proving the full 1D unit-ball
  Riesz inequality `hRiesz` directly via center contraction and layer cake and deducing
  `IsSupermodularBivariate Ψ` from `prop_3_2`.
* `exists_remark_2_witness`: complete joint non-vacuity witness on `EuclideanSpace ℝ (Fin 1)` for
  `remark_2` at `R = 1` and `Ψ u v = u * v`, proving `hRiesz` and deducing
  `IsSupermodularBivariate Ψ` from `remark_2`.
* `exists_prop_3_3_witness`: complete joint non-vacuity witness on `EuclideanSpace ℝ (Fin 1)` for
  `prop_3_3` with `Ψ u v = u * v` and `h ≡ 1`, proving `hRiesz` by equimeasurability.
* `prop_3_2_counterexample_without_local_integrability`: formal counterexample on
  `EuclideanSpace ℝ (Fin 1)` with `j r = r⁻¹` and `Ψ u v = u * v / (1 + u ^ 2 * v ^ 2)` showing
  that all remaining hypotheses of `prop_3_2` hold (including Borel measurability and nonnegativity
  of `Ψ`, and the Riesz inequality in both Bochner-`Integrable` and extended `ℝ≥0∞` forms) while
  `¬ IsSupermodularBivariate Ψ`.

## Source correspondence

* Proposition 3.2 (`main.tex:325-358`, joint witness & local-integrability necessity
  counterexample): `exists_prop_3_2_witness`, `prop_3_2_counterexample_without_local_integrability`.
* Remark 2 (`main.tex:443-446`, joint witness): `exists_remark_2_witness`.
* Proposition 3.3 (`main.tex:447-459`, joint witness): `exists_prop_3_3_witness`.

## Formalization notes

* `prop_3_2_counterexample_without_local_integrability` formalizes the counterexample showing why
  `prop_3_2` requires local integrability `x ↦ j ‖x‖ ∈ L¹_loc(ℝⁿ)` near `0` (see
  `README.md`, `## Formalization Notes`).
-/

public section

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal

namespace Papers.arxiv_1003_3166

/-! ### Coordinate Identification on `EuclideanSpace ℝ (Fin 1)` -/

private noncomputable def fin1EquivReal : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)

private lemma fin1EquivReal_measurePreserving :
    MeasurePreserving fin1EquivReal (volume : Measure (EuclideanSpace ℝ (Fin 1))) volume :=
  (volume_preserving_funUnique (Fin 1) ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1))

private lemma fin1EquivReal_norm (z : EuclideanSpace ℝ (Fin 1)) :
    ‖z‖ = |fin1EquivReal z| := by
  rw [EuclideanSpace.norm_eq]
  change √(∑ i : Fin 1, ‖z i‖ ^ 2) = |z 0|
  simp [Real.sqrt_sq_eq_abs]

/-! ### Joint Intended-Domain Non-Vacuity Witnesses -/

private lemma unitBall_riesz_mul_fin1 (f g : EuclideanSpace ℝ (Fin 1) → ℝ)
    (hf_meas : Measurable f) (hf_nn : ∀ x, 0 ≤ f x) (hf_bdd : BddAbove (Set.range f))
    (hf_supp : HasCompactSupport f)
    (hg_meas : Measurable g) (hg_nn : ∀ x, 0 ≤ g x) (hg_bdd : BddAbove (Set.range g))
    (hg_supp : HasCompactSupport g)
    (hint₁ : Integrable (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
      (f p.1 * g p.2) *
        (ball (0 : EuclideanSpace ℝ (Fin 1)) 1).indicator (fun _ ↦ (1 : ℝ)) (p.1 - p.2))
      (volume.prod volume))
    (hint₂ : Integrable (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
      (schwarzRearrReal f p.1 * schwarzRearrReal g p.2) *
        (ball (0 : EuclideanSpace ℝ (Fin 1)) 1).indicator (fun _ ↦ (1 : ℝ)) (p.1 - p.2))
      (volume.prod volume)) :
    (∫ x, ∫ y, (f x * g y) *
      (ball (0 : EuclideanSpace ℝ (Fin 1)) 1).indicator (fun _ ↦ (1 : ℝ)) (x - y)) ≤
      ∫ x, ∫ y, (schwarzRearrReal f x * schwarzRearrReal g y) *
        (ball (0 : EuclideanSpace ℝ (Fin 1)) 1).indicator (fun _ ↦ (1 : ℝ)) (x - y) := by
  let E := EuclideanSpace ℝ (Fin 1)
  obtain ⟨Cf, hCf⟩ := hf_bdd
  obtain ⟨Cg, hCg⟩ := hg_bdd
  let K : E → ℝ := (ball (0 : E) 1).indicator (fun _ ↦ (1 : ℝ))
  let f₁ : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (f (fin1EquivReal.symm t))
  let g₁ : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (g (fin1EquivReal.symm t))
  let fs₁ : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (schwarzRearrReal f (fin1EquivReal.symm t))
  let gs₁ : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (schwarzRearrReal g (fin1EquivReal.symm t))
  have hf₁_m : Measurable f₁ :=
    ENNReal.measurable_ofReal.comp (hf_meas.comp fin1EquivReal.symm.measurable)
  have hg₁_m : Measurable g₁ :=
    ENNReal.measurable_ofReal.comp (hg_meas.comp fin1EquivReal.symm.measurable)
  have hfs₁_m : Measurable fs₁ := ENNReal.measurable_ofReal.comp
    ((measurable_schwarzRearrReal f).comp fin1EquivReal.symm.measurable)
  have hgs₁_m : Measurable gs₁ := ENNReal.measurable_ofReal.comp
    ((measurable_schwarzRearrReal g).comp fin1EquivReal.symm.measurable)
  have hK_eq : ∀ x y : E,
      ENNReal.ofReal (K (x - y)) =
        (Ioo (-1 : ℝ) 1).indicator 1 (fin1EquivReal x - fin1EquivReal y) := by
    intro x y
    have hmem : x - y ∈ ball (0 : E) 1 ↔ fin1EquivReal x - fin1EquivReal y ∈ Ioo (-1 : ℝ) 1 := by
      rw [mem_ball_zero_iff, fin1EquivReal_norm, show fin1EquivReal (x - y) =
        fin1EquivReal x - fin1EquivReal y from rfl, abs_lt, mem_Ioo]
    by_cases h : x - y ∈ ball (0 : E) 1 <;> simp [K, h, hmem.1, mt hmem.2]
  have htransfer : ∀ (u v : E → ℝ),
      Measurable u → (∀ x, 0 ≤ u x) → Measurable v → (∀ y, 0 ≤ v y) →
      Integrable (fun p : E × E ↦ (u p.1 * v p.2) * K (p.1 - p.2)) (volume.prod volume) →
      (∫ x : E, ∫ y : E, (u x * v y) * K (x - y)) =
        (∫⁻ x : ℝ, ∫⁻ y : ℝ, ENNReal.ofReal (u (fin1EquivReal.symm x)) *
          (Ioo (-1 : ℝ) 1).indicator 1 (x - y) *
          ENNReal.ofReal (v (fin1EquivReal.symm y))).toReal ∧
      (∫⁻ x : ℝ, ∫⁻ y : ℝ, ENNReal.ofReal (u (fin1EquivReal.symm x)) *
          (Ioo (-1 : ℝ) 1).indicator 1 (x - y) *
          ENNReal.ofReal (v (fin1EquivReal.symm y))) ≠ ⊤ := by
    intro u v hu_m hu_nn hv_m hv_nn hint
    have hnn : ∀ p : E × E, 0 ≤ (u p.1 * v p.2) * K (p.1 - p.2) := fun p ↦
      mul_nonneg (mul_nonneg (hu_nn p.1) (hv_nn p.2)) (indicator_nonneg (fun _ _ ↦ zero_le_one) _)
    have hprod_eq : (∫ x : E, ∫ y : E, (u x * v y) * K (x - y)) =
        (∫⁻ p : E × E, ENNReal.ofReal ((u p.1 * v p.2) * K (p.1 - p.2))
          ∂(volume.prod volume)).toReal := by
      rw [← integral_prod _ hint,
        integral_eq_lintegral_of_nonneg_ae (.of_forall hnn) hint.aestronglyMeasurable]
    have hlt_top : (∫⁻ p : E × E, ENNReal.ofReal ((u p.1 * v p.2) * K (p.1 - p.2))
        ∂(volume.prod volume)) < ⊤ :=
      (hasFiniteIntegral_iff_ofReal (.of_forall hnn)).1 hint.hasFiniteIntegral
    have hm_prod : Measurable fun p : E × E ↦
        ENNReal.ofReal ((u p.1 * v p.2) * K (p.1 - p.2)) :=
      ENNReal.measurable_ofReal.comp
        (((hu_m.comp measurable_fst).mul (hv_m.comp measurable_snd)).mul
          ((measurable_const.indicator measurableSet_ball).comp
            (continuous_fst.sub continuous_snd).measurable))
    have hlint_eq : (∫⁻ p : E × E, ENNReal.ofReal ((u p.1 * v p.2) * K (p.1 - p.2))
          ∂(volume.prod volume)) =
        ∫⁻ x : ℝ, ∫⁻ y : ℝ, ENNReal.ofReal (u (fin1EquivReal.symm x)) *
          (Ioo (-1 : ℝ) 1).indicator 1 (x - y) * ENNReal.ofReal (v (fin1EquivReal.symm y)) := by
      rw [lintegral_prod _ hm_prod.aemeasurable,
        ← fin1EquivReal_measurePreserving.lintegral_comp_emb fin1EquivReal.measurableEmbedding]
      refine lintegral_congr fun x ↦ ?_
      rw [← fin1EquivReal_measurePreserving.lintegral_comp_emb fin1EquivReal.measurableEmbedding]
      refine lintegral_congr fun y ↦ ?_
      rw [ENNReal.ofReal_mul (mul_nonneg (hu_nn x) (hv_nn y)), ENNReal.ofReal_mul (hu_nn x),
        hK_eq x y, MeasurableEquiv.symm_apply_apply, MeasurableEquiv.symm_apply_apply]
      ring
    exact ⟨hprod_eq.trans (congrArg ENNReal.toReal hlint_eq), hlint_eq ▸ hlt_top.ne⟩
  obtain ⟨hL_eq, _⟩ := htransfer f g hf_meas hf_nn hg_meas hg_nn hint₁
  obtain ⟨hR_eq, hR_fin⟩ := htransfer (schwarzRearrReal f) (schwarzRearrReal g)
    (measurable_schwarzRearrReal f) (schwarzRearrReal_nonneg f)
    (measurable_schwarzRearrReal g) (schwarzRearrReal_nonneg g) hint₂
  rw [hL_eq, hR_eq]
  refine ENNReal.toReal_mono hR_fin ?_
  have hlevel : ∀ (u : E → ℝ) (C : ℝ), (∀ x, u x ≤ C) → Measurable u → HasCompactSupport u →
      ∀ s : ℝ, 0 < s →
      volume {t : ℝ | ENNReal.ofReal s < ENNReal.ofReal (u (fin1EquivReal.symm t))} ≠ ∞ ∧
      {t : ℝ | ENNReal.ofReal s < ENNReal.ofReal (schwarzRearrReal u (fin1EquivReal.symm t))} =
        Ioo (-((volume {t : ℝ | ENNReal.ofReal s <
            ENNReal.ofReal (u (fin1EquivReal.symm t))}).toReal / 2))
          ((volume {t : ℝ | ENNReal.ofReal s <
            ENNReal.ofReal (u (fin1EquivReal.symm t))}).toReal / 2) := by
    intro u C hC hu_m hu_supp s hs
    let S₁ : Set ℝ := {t : ℝ | ENNReal.ofReal s < ENNReal.ofReal (u (fin1EquivReal.symm t))}
    have hS₁_m : MeasurableSet S₁ :=
      measurableSet_lt measurable_const
        (ENNReal.measurable_ofReal.comp (hu_m.comp fin1EquivReal.symm.measurable))
    have hpre : fin1EquivReal ⁻¹' S₁ = {x : E | s < u x} := by
      ext x
      simp only [S₁, mem_preimage, mem_ofPred_eq, MeasurableEquiv.symm_apply_apply]
      exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg hs.le
    have hvol_eq : volume S₁ = volume {x : E | s < u x} := by
      rw [← hpre]
      exact (fin1EquivReal_measurePreserving.measure_preimage hS₁_m.nullMeasurableSet).symm
    have hfinE : volume {x : E | s < u x} ≠ ∞ := by
      have hsub : {x : E | s < u x} ⊆ tsupport u := fun x hx ↦
        subset_tsupport u (Function.mem_support.2 (hs.trans hx).ne')
      exact ((measure_mono hsub).trans_lt hu_supp.isCompact.measure_lt_top).ne
    refine ⟨hvol_eq.symm ▸ hfinE, ?_⟩
    change {t : ℝ | ENNReal.ofReal s < ENNReal.ofReal (schwarzRearrReal u (fin1EquivReal.symm t))} =
      Ioo (-((volume S₁).toReal / 2)) ((volume S₁).toReal / 2)
    rw [hvol_eq]
    ext t
    simp only [mem_ofPred_eq, mem_Ioo]
    rw [ofReal_schwarzRearrReal_of_bddAbove hC, TauCeti.lt_schwarzRearrangement_iff]
    have hset_eq : {y : E | ENNReal.ofReal s < ENNReal.ofReal (u y)} = {y : E | s < u y} := by
      ext y; simp only [mem_ofPred_eq]; exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg hs.le
    have hball_vol : volume (ball (0 : E) ‖fin1EquivReal.symm t‖) = ENNReal.ofReal (2 * |t|) := by
      have hpreB : fin1EquivReal ⁻¹' ball (0 : ℝ) |t| = ball (0 : E) ‖fin1EquivReal.symm t‖ := by
        ext x
        simp only [mem_preimage, mem_ball_zero_iff, fin1EquivReal_norm,
          MeasurableEquiv.apply_symm_apply, Real.norm_eq_abs]
      rw [← hpreB,
        fin1EquivReal_measurePreserving.measure_preimage measurableSet_ball.nullMeasurableSet,
        Real.volume_ball]
    rw [hset_eq, hball_vol, ENNReal.ofReal_lt_iff_lt_toReal (by positivity) hfinE,
      show 2 * |t| < (volume {x : E | s < u x}).toReal ↔
        |t| < (volume {x : E | s < u x}).toReal / 2 by constructor <;> intro h <;> linarith,
      abs_lt]
  exact lintegral_unitInterval_riesz_1d hf₁_m hg₁_m hfs₁_m hgs₁_m
    (fun s hs ↦ (hlevel f Cf (fun x ↦ hCf (mem_range_self x)) hf_meas hf_supp s hs).1)
    (fun t ht ↦ (hlevel g Cg (fun y ↦ hCg (mem_range_self y)) hg_meas hg_supp t ht).1)
    (fun s hs ↦ (hlevel f Cf (fun x ↦ hCf (mem_range_self x)) hf_meas hf_supp s hs).2)
    (fun t ht ↦ (hlevel g Cg (fun y ↦ hCg (mem_range_self y)) hg_meas hg_supp t ht).2)

/-- Joint intended-domain non-vacuity witness for `prop_3_2`: on `EuclideanSpace ℝ (Fin 1)`, the
unit-ball indicator radial kernel `j r = if r < 1 then 1 else 0` and bilinear integrand
`Ψ u v = u * v` satisfy all hypotheses of `prop_3_2` jointly (including the full 1D unit-ball
Riesz inequality), and deduce `IsSupermodularBivariate Ψ` directly from `prop_3_2`. -/
theorem exists_prop_3_2_witness :
    ∃ (n : ℕ) (j : ℝ → ℝ) (Ψ : ℝ → ℝ → ℝ),
      0 < n ∧
      AntitoneOn j (Set.Ioi 0) ∧
      (∃ r ∈ Set.Ioi (0 : ℝ), j r ≠ 0) ∧
      Filter.Tendsto (fun r : ℝ ↦ r ^ (n - 1) * j r) Filter.atTop (𝓝 0) ∧
      IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦ j ‖x‖) (Metric.ball 0 1) volume ∧
      VanishesOnAxes Ψ ∧
      (∀ f g : EuclideanSpace ℝ (Fin n) → ℝ,
        Measurable f → (∀ x, 0 ≤ f x) → BddAbove (Set.range f) → HasCompactSupport f →
        Measurable g → (∀ x, 0 ≤ g x) → BddAbove (Set.range g) → HasCompactSupport g →
        Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          Ψ (f p.1) (g p.2) * j ‖p.1 - p.2‖) (volume.prod volume) →
        Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          Ψ (schwarzRearrReal f p.1) (schwarzRearrReal g p.2) * j ‖p.1 - p.2‖)
          (volume.prod volume) →
        (∫ x, ∫ y, Ψ (f x) (g y) * j ‖x - y‖) ≤
          ∫ x, ∫ y, Ψ (schwarzRearrReal f x) (schwarzRearrReal g y) * j ‖x - y‖) ∧
      IsSupermodularBivariate Ψ := by
  let E := EuclideanSpace ℝ (Fin 1)
  let j : ℝ → ℝ := fun r ↦ if r < 1 then 1 else 0
  let Ψ : ℝ → ℝ → ℝ := fun u v ↦ u * v
  have hj_anti : AntitoneOn j (Set.Ioi 0) := by
    intro r _ s _ hrs
    dsimp [j]
    by_cases hr : r < 1 <;> by_cases hs : s < 1
    · simp [hr, hs]
    · simp [hr, hs]
    · exact absurd (hrs.trans_lt hs) hr
    · simp [hr, hs]
  have hj_ne : ∃ r ∈ Set.Ioi (0 : ℝ), j r ≠ 0 := ⟨1 / 2, by norm_num, by norm_num [j]⟩
  have hj_lim : Tendsto (fun r : ℝ ↦ r ^ (1 - 1) * j r) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
    simp [j, not_lt.2 hr]
  have hind_eq : ∀ z : E, j ‖z‖ = (ball (0 : E) 1).indicator (fun _ ↦ (1 : ℝ)) z := by
    intro z
    by_cases hz : ‖z‖ < 1 <;> simp [j, hz]
  have hj_loc : IntegrableOn (fun x : E ↦ j ‖x‖) (ball 0 1) volume := by
    simp_rw [hind_eq]
    refine (integrableOn_const (C := (1 : ℝ)) measure_ball_lt_top.ne).mono'
      (measurable_const.indicator measurableSet_ball).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    by_cases hx : x ∈ ball (0 : E) 1 <;> simp [hx]
  have hzero : VanishesOnAxes Ψ := ⟨fun u _ ↦ mul_zero u, fun v _ ↦ zero_mul v⟩
  have hRiesz : ∀ f g : E → ℝ,
      Measurable f → (∀ x, 0 ≤ f x) → BddAbove (Set.range f) → HasCompactSupport f →
      Measurable g → (∀ x, 0 ≤ g x) → BddAbove (Set.range g) → HasCompactSupport g →
      Integrable (fun p : E × E ↦ Ψ (f p.1) (g p.2) * j ‖p.1 - p.2‖) (volume.prod volume) →
      Integrable (fun p : E × E ↦
        Ψ (schwarzRearrReal f p.1) (schwarzRearrReal g p.2) * j ‖p.1 - p.2‖)
        (volume.prod volume) →
      (∫ x, ∫ y, Ψ (f x) (g y) * j ‖x - y‖) ≤
        ∫ x, ∫ y, Ψ (schwarzRearrReal f x) (schwarzRearrReal g y) * j ‖x - y‖ := by
    intro f g hf_m hf_nn hf_b hf_s hg_m hg_nn hg_b hg_s hint₁ hint₂
    simp_rw [hind_eq] at hint₁ hint₂ ⊢
    exact unitBall_riesz_mul_fin1 f g hf_m hf_nn hf_b hf_s hg_m hg_nn hg_b hg_s hint₁ hint₂
  exact ⟨1, j, Ψ, one_pos, hj_anti, hj_ne, hj_lim, hj_loc, hzero, hRiesz,
    prop_3_2 one_pos hj_anti hj_ne hj_lim hj_loc hzero hRiesz⟩

/-- Joint intended-domain non-vacuity witness for `remark_2`: on `EuclideanSpace ℝ (Fin 1)` with
radius `R = 1` and bilinear integrand `Ψ u v = u * v`, all hypotheses of `remark_2` hold jointly
and yield `IsSupermodularBivariate Ψ` from `remark_2`. -/
theorem exists_remark_2_witness :
    ∃ (n : ℕ) (R : ℝ) (Ψ : ℝ → ℝ → ℝ),
      0 < n ∧
      0 < R ∧
      VanishesOnAxes Ψ ∧
      (∀ f g : EuclideanSpace ℝ (Fin n) → ℝ,
        Measurable f → (∀ x, 0 ≤ f x) → BddAbove (Set.range f) → HasCompactSupport f →
        Measurable g → (∀ x, 0 ≤ g x) → BddAbove (Set.range g) → HasCompactSupport g →
        Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          Ψ (f p.1) (g p.2) *
            (ball (0 : EuclideanSpace ℝ (Fin n)) R).indicator (fun _ ↦ (1 : ℝ)) (p.1 - p.2))
          (volume.prod volume) →
        Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          Ψ (schwarzRearrReal f p.1) (schwarzRearrReal g p.2) *
            (ball (0 : EuclideanSpace ℝ (Fin n)) R).indicator (fun _ ↦ (1 : ℝ)) (p.1 - p.2))
          (volume.prod volume) →
        (∫ x, ∫ y, Ψ (f x) (g y) *
          (ball (0 : EuclideanSpace ℝ (Fin n)) R).indicator (fun _ ↦ (1 : ℝ)) (x - y)) ≤
          ∫ x, ∫ y, Ψ (schwarzRearrReal f x) (schwarzRearrReal g y) *
            (ball (0 : EuclideanSpace ℝ (Fin n)) R).indicator (fun _ ↦ (1 : ℝ)) (x - y)) ∧
      IsSupermodularBivariate Ψ := by
  let Ψ : ℝ → ℝ → ℝ := fun u v ↦ u * v
  have hzero : VanishesOnAxes Ψ := ⟨fun u _ ↦ mul_zero u, fun v _ ↦ zero_mul v⟩
  have hRiesz : ∀ f g : EuclideanSpace ℝ (Fin 1) → ℝ,
      Measurable f → (∀ x, 0 ≤ f x) → BddAbove (Set.range f) → HasCompactSupport f →
      Measurable g → (∀ x, 0 ≤ g x) → BddAbove (Set.range g) → HasCompactSupport g →
      Integrable (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
        Ψ (f p.1) (g p.2) *
          (ball (0 : EuclideanSpace ℝ (Fin 1)) 1).indicator (fun _ ↦ (1 : ℝ)) (p.1 - p.2))
        (volume.prod volume) →
      Integrable (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
        Ψ (schwarzRearrReal f p.1) (schwarzRearrReal g p.2) *
          (ball (0 : EuclideanSpace ℝ (Fin 1)) 1).indicator (fun _ ↦ (1 : ℝ)) (p.1 - p.2))
        (volume.prod volume) →
      (∫ x, ∫ y, Ψ (f x) (g y) *
        (ball (0 : EuclideanSpace ℝ (Fin 1)) 1).indicator (fun _ ↦ (1 : ℝ)) (x - y)) ≤
        ∫ x, ∫ y, Ψ (schwarzRearrReal f x) (schwarzRearrReal g y) *
          (ball (0 : EuclideanSpace ℝ (Fin 1)) 1).indicator (fun _ ↦ (1 : ℝ)) (x - y) :=
    fun f g hf_m hf_nn hf_b hf_s hg_m hg_nn hg_b hg_s hint₁ hint₂ ↦
      unitBall_riesz_mul_fin1 f g hf_m hf_nn hf_b hf_s hg_m hg_nn hg_b hg_s hint₁ hint₂
  exact ⟨1, 1, Ψ, one_pos, one_pos, hzero, hRiesz, remark_2 one_pos one_pos hzero hRiesz⟩

/-- Joint intended-domain non-vacuity witness for `prop_3_3`: on `EuclideanSpace ℝ (Fin 1)`, the
bilinear integrand `Ψ u v = u * v` and the constant continuous kernel `h ≡ 1` satisfy all
hypotheses of `prop_3_3` simultaneously, with equality in `hRiesz` by equimeasurability. -/
theorem exists_prop_3_3_witness :
    ∃ (n : ℕ) (Ψ : ℝ → ℝ → ℝ) (h : EuclideanSpace ℝ (Fin n) → ℝ),
      0 < n ∧
      (∃ u ≥ (0 : ℝ), ∃ v ≥ (0 : ℝ), Ψ u v ≠ 0) ∧
      IsSupermodularBivariate Ψ ∧
      VanishesOnAxes Ψ ∧
      Continuous h ∧
      (∀ f g : EuclideanSpace ℝ (Fin n) → ℝ,
        Measurable f → (∀ x, 0 ≤ f x) → BddAbove (Set.range f) → HasCompactSupport f →
        Measurable g → (∀ x, 0 ≤ g x) → BddAbove (Set.range g) → HasCompactSupport g →
        Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          Ψ (f p.1) (g p.2) * h (p.1 - p.2)) (volume.prod volume) →
        Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          Ψ (schwarzRearrReal f p.1) (schwarzRearrReal g p.2) * h (p.1 - p.2))
          (volume.prod volume) →
        (∫ x, ∫ y, Ψ (f x) (g y) * h (x - y)) ≤
          ∫ x, ∫ y, Ψ (schwarzRearrReal f x) (schwarzRearrReal g y) * h (x - y)) := by
  let E := EuclideanSpace ℝ (Fin 1)
  let Ψ : ℝ → ℝ → ℝ := fun u v ↦ u * v
  let h : E → ℝ := fun _ ↦ 1
  refine ⟨1, Ψ, h, one_pos, ⟨1, zero_le_one, 1, zero_le_one, by simp [Ψ]⟩,
    isSupermodularBivariate_mul, ⟨fun u _ ↦ mul_zero u, fun v _ ↦ zero_mul v⟩,
    continuous_const, ?_⟩
  intro f g hf_meas hf_nn hf_bdd hf_supp hg_meas hg_nn hg_bdd hg_supp _ _
  have hint_eq : ∀ u : E → ℝ, Measurable u → (∀ x, 0 ≤ u x) → BddAbove (Set.range u) →
      HasCompactSupport u → Integrable u volume ∧ Integrable (schwarzRearrReal u) volume ∧
      ∫ x, u x = ∫ x, schwarzRearrReal u x := by
    intro u hu_meas hu_nn hu_bdd hu_supp
    obtain ⟨C, hC⟩ := hu_bdd
    have hu_int : Integrable u volume := by
      refine (integrableOn_iff_integrable_of_support_subset (subset_tsupport u)).mp ?_
      refine (integrableOn_const (C := C) hu_supp.isCompact.measure_lt_top.ne).mono'
        hu_meas.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_of_nonneg (hu_nn x)]
      exact hC (mem_range_self x)
    have hofReal_rearr : ∀ x : E,
        ENNReal.ofReal (schwarzRearrReal u x) =
          TauCeti.schwarzRearrangement volume (fun y ↦ ENNReal.ofReal (u y)) x :=
      ofReal_schwarzRearrReal_of_bddAbove fun y ↦ hC (mem_range_self y)
    have hlint_eq : (∫⁻ x, ENNReal.ofReal (schwarzRearrReal u x)) =
        ∫⁻ x, ENNReal.ofReal (u x) := by
      simp_rw [hofReal_rearr]
      exact TauCeti.lintegral_schwarzRearrangement volume
        (ENNReal.measurable_ofReal.comp hu_meas).aemeasurable
    have hu_rearr_int : Integrable (schwarzRearrReal u) volume := by
      refine ⟨(measurable_schwarzRearrReal u).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (.of_forall (schwarzRearrReal_nonneg u)), hlint_eq]
      exact (hasFiniteIntegral_iff_ofReal (.of_forall hu_nn)).1 hu_int.hasFiniteIntegral
    have hint_eq' : ∫ x, u x = ∫ x, schwarzRearrReal u x := by
      rw [integral_eq_lintegral_of_nonneg_ae (.of_forall hu_nn) hu_meas.aestronglyMeasurable,
        integral_eq_lintegral_of_nonneg_ae (.of_forall (schwarzRearrReal_nonneg u))
          (measurable_schwarzRearrReal u).aestronglyMeasurable,
        hlint_eq]
    exact ⟨hu_int, hu_rearr_int, hint_eq'⟩
  obtain ⟨hf_int, hf_rearr_int, hf_eq⟩ := hint_eq f hf_meas hf_nn hf_bdd hf_supp
  obtain ⟨hg_int, hg_rearr_int, hg_eq⟩ := hint_eq g hg_meas hg_nn hg_bdd hg_supp
  have hcalc : ∀ u v : E → ℝ, Integrable u volume → Integrable v volume →
      (∫ x : E, ∫ y : E, Ψ (u x) (v y) * h (x - y)) = (∫ x : E, u x) * ∫ y : E, v y := by
    intro u v hu hv
    have hprod : Integrable (fun p : E × E ↦ u p.1 * v p.2) (volume.prod volume) :=
      hu.mul_prod hv
    calc (∫ x : E, ∫ y : E, Ψ (u x) (v y) * h (x - y))
        = ∫ x : E, ∫ y : E, u x * v y := by simp [Ψ, h]
      _ = ∫ p : E × E, u p.1 * v p.2 ∂(volume.prod volume) := (integral_prod _ hprod).symm
      _ = (∫ x : E, u x) * ∫ y : E, v y := integral_prod_mul u v
  rw [hcalc f g hf_int hg_int, hcalc _ _ hf_rearr_int hg_rearr_int, hf_eq, hg_eq]

/-! ### Local-Integrability Necessity Counterexample for Riesz Supermodularity -/

private lemma lintegral_Ioo_inv_eq_top {δ : ℝ} (hδ : 0 < δ) :
    ∫⁻ x in Ioo (0 : ℝ) δ, ENNReal.ofReal x⁻¹ = ⊤ := by
  rw [eq_top_iff]
  have hsum : ∀ N : ℕ, (N : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ≤
      ∫⁻ x in Ioo (0 : ℝ) δ, ENNReal.ofReal x⁻¹ := by
    intro N
    have hdisj : ∀ k : ℕ, Ico (δ / 2 ^ (k + 1)) (δ / 2 ^ k) ⊆ Ioo (0 : ℝ) δ := by
      intro k x hx
      refine ⟨lt_of_lt_of_le (by positivity) hx.1, hx.2.trans_le ?_⟩
      exact div_le_self hδ.le (one_le_pow₀ one_le_two)
    have hmeas : ∀ k : ℕ, MeasurableSet (Ico (δ / 2 ^ (k + 1)) (δ / 2 ^ k)) := fun _ ↦
      measurableSet_Ico
    have hpw : Pairwise (fun k l : ℕ ↦
        Disjoint (Ico (δ / 2 ^ (k + 1)) (δ / 2 ^ k)) (Ico (δ / 2 ^ (l + 1)) (δ / 2 ^ l))) := by
      have hlt : ∀ k l : ℕ, k < l →
          Disjoint (Ico (δ / 2 ^ (k + 1)) (δ / 2 ^ k)) (Ico (δ / 2 ^ (l + 1)) (δ / 2 ^ l)) := by
        intro k l hkl
        refine disjoint_left.2 fun x hxk hxl ↦ ?_
        have hpow : (2 : ℝ) ^ (k + 1) ≤ (2 : ℝ) ^ l := pow_le_pow_right₀ one_le_two hkl
        have hdiv : δ / 2 ^ l ≤ δ / 2 ^ (k + 1) :=
          div_le_div_of_nonneg_left hδ.le (by positivity) hpow
        linarith [hxk.1, hxl.2]
      intro k l hkl
      rcases lt_trichotomy k l with h | rfl | h
      · exact hlt k l h
      · exact absurd rfl hkl
      · exact (hlt l k h).symm
    have hsub : (⋃ k ∈ Finset.range N, Ico (δ / 2 ^ (k + 1)) (δ / 2 ^ k)) ⊆ Ioo (0 : ℝ) δ :=
      iUnion₂_subset fun k _ ↦ hdisj k
    have hmono := lintegral_mono_set (μ := (volume : Measure ℝ))
      (f := fun x ↦ ENNReal.ofReal x⁻¹) hsub
    rw [lintegral_biUnion_finset (fun k _ l _ hkl ↦ hpw hkl) (fun k _ ↦ hmeas k)] at hmono
    refine le_trans ?_ hmono
    calc (N : ℝ≥0∞) * (1 / 2 : ℝ≥0∞)
        = ∑ _k ∈ Finset.range N, (1 / 2 : ℝ≥0∞) := by simp [nsmul_eq_mul]
      _ ≤ ∑ k ∈ Finset.range N,
            ∫⁻ x in Ico (δ / 2 ^ (k + 1)) (δ / 2 ^ k), ENNReal.ofReal x⁻¹ := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          have hlow : ∀ x ∈ Ico (δ / 2 ^ (k + 1)) (δ / 2 ^ k),
              ENNReal.ofReal (2 ^ k / δ) ≤ ENNReal.ofReal x⁻¹ := by
            intro x hx
            refine ENNReal.ofReal_le_ofReal ?_
            have hx_pos : 0 < x := lt_of_lt_of_le (by positivity) hx.1
            rw [inv_eq_one_div, le_div_iff₀ hx_pos, div_mul_eq_mul_div, div_le_iff₀ hδ]
            have hmul : x * 2 ^ k ≤ δ := (le_div_iff₀ (by positivity)).1 hx.2.le
            linarith
          have h1 : ENNReal.ofReal (2 ^ k / δ) * volume (Ico (δ / 2 ^ (k + 1)) (δ / 2 ^ k)) ≤
              ∫⁻ x in Ico (δ / 2 ^ (k + 1)) (δ / 2 ^ k), ENNReal.ofReal x⁻¹ := by
            rw [← setLIntegral_const]
            exact setLIntegral_mono' measurableSet_Ico hlow
          refine le_trans ?_ h1
          rw [Real.volume_Ico, ← ENNReal.ofReal_mul (by positivity)]
          have hhalf : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2 : ℝ) := by
            conv_rhs => rw [one_div, ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
            simp [one_div]
          rw [hhalf]
          refine ENNReal.ofReal_le_ofReal ?_
          have hdiff : δ / 2 ^ k - δ / 2 ^ (k + 1) = δ / 2 ^ (k + 1) := by
            rw [pow_succ]; ring
          rw [hdiff, pow_succ]
          have hne : (2 : ℝ) ^ k * δ ≠ 0 := by positivity
          field_simp
          norm_num
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt hlt.ne
  have h1 := hsum (2 * N)
  have h2 : (N : ℝ≥0∞) ≤ (2 * N : ℕ) * (1 / 2 : ℝ≥0∞) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, mul_comm (2 : ℝ≥0∞) N, mul_assoc, one_div,
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num), mul_one]
  exact (hN.trans_le (h2.trans h1)).false

private lemma pos_band_on_ball_of_not_ae_zero
    {u : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hu_nn : ∀ x, 0 ≤ u x) (hu_b : BddAbove (Set.range u))
    (hu_nz : ¬ (u =ᵐ[volume] 0)) :
    ∃ c C δ : ℝ, 0 < c ∧ 0 < δ ∧
      ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 1)) δ,
        c ≤ schwarzRearrReal u x ∧ schwarzRearrReal u x ≤ C := by
  let E := EuclideanSpace ℝ (Fin 1)
  obtain ⟨C, hC⟩ := hu_b
  have hC_nn : 0 ≤ C := (hu_nn 0).trans (hC (mem_range_self 0))
  have hpos_set : 0 < volume {x : E | 0 < u x} := by
    by_contra hle
    rw [not_lt, nonpos_iff_eq_zero] at hle
    apply hu_nz
    filter_upwards [compl_mem_ae_iff.2 hle] with x hx
    rw [mem_compl_iff, mem_ofPred_eq, not_lt] at hx
    exact le_antisymm hx (hu_nn x)
  have hunion : {x : E | 0 < u x} = ⋃ k : ℕ, {x : E | ((k : ℝ) + 1)⁻¹ < u x} := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion]
    constructor
    · intro hx
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hx
      exact ⟨k, by simpa [one_div] using hk⟩
    · rintro ⟨k, hk⟩
      exact lt_trans (by positivity) hk
  have hne0 : ∃ k : ℕ, 0 < volume {x : E | ((k : ℝ) + 1)⁻¹ < u x} := by
    by_contra hall
    push Not at hall
    have hz : volume {x : E | 0 < u x} = 0 := by
      rw [hunion]
      exact measure_iUnion_null fun k ↦ nonpos_iff_eq_zero.1 (hall k)
    exact hpos_set.ne' hz
  obtain ⟨k, hk⟩ := hne0
  let c : ℝ := ((k : ℝ) + 1)⁻¹
  have hc : 0 < c := by dsimp [c]; positivity
  let m : ℝ≥0∞ := volume {x : E | c < u x}
  have hm_pos : 0 < m := hk
  have hvol1_pos : 0 < volume (ball (0 : E) 1) := measure_ball_pos volume 0 zero_lt_one
  have hvol1_fin : volume (ball (0 : E) 1) ≠ ⊤ := measure_ball_lt_top.ne
  let μ0 : ℝ≥0∞ := min m (volume (ball (0 : E) 1))
  have hμ0_pos : 0 < μ0 := lt_min hm_pos hvol1_pos
  have hμ0_ne_top : μ0 ≠ ⊤ := (min_le_right m _ |>.trans_lt hvol1_fin.lt_top).ne
  have hμ0_real_pos : 0 < μ0.toReal := ENNReal.toReal_pos hμ0_pos.ne' hμ0_ne_top
  have hv1_real_pos : 0 < (volume (ball (0 : E) 1)).toReal :=
    ENNReal.toReal_pos hvol1_pos.ne' hvol1_fin
  let δ : ℝ := (μ0.toReal / (volume (ball (0 : E) 1)).toReal) / 2
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hball_lt : volume (ball (0 : E) δ) < m := by
    rw [Measure.addHaar_ball_of_pos volume 0 hδ_pos, finrank_euclideanSpace_fin, pow_one]
    have hlt_real : δ * (volume (ball (0 : E) 1)).toReal < μ0.toReal := by
      dsimp [δ]
      have hv1_ne : (volume (ball (0 : E) 1)).toReal ≠ 0 := hv1_real_pos.ne'
      field_simp
      linarith
    calc ENNReal.ofReal δ * volume (ball (0 : E) 1)
        = ENNReal.ofReal (δ * (volume (ball (0 : E) 1)).toReal) := by
            rw [ENNReal.ofReal_mul hδ_pos.le, ENNReal.ofReal_toReal hvol1_fin]
      _ < ENNReal.ofReal μ0.toReal := (ENNReal.ofReal_lt_ofReal_iff hμ0_real_pos).2 hlt_real
      _ = μ0 := ENNReal.ofReal_toReal hμ0_ne_top
      _ ≤ m := min_le_left _ _
  refine ⟨c, C, δ, hc, hδ_pos, fun x hx ↦ ⟨?_, ?_⟩⟩
  · have hball_x : volume (ball (0 : E) ‖x‖) < m :=
      (measure_mono (ball_subset_ball (mem_ball_zero_iff.1 hx).le)).trans_lt hball_lt
    have hset_eq : {y : E | ENNReal.ofReal c < ENNReal.ofReal (u y)} = {y : E | c < u y} := by
      ext y
      simp only [mem_ofPred_eq]
      exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg hc.le
    have hlt_sr : ENNReal.ofReal c <
        TauCeti.schwarzRearrangement volume (fun y ↦ ENNReal.ofReal (u y)) x := by
      rw [TauCeti.lt_schwarzRearrangement_iff, hset_eq]
      exact hball_x
    have hne_top := schwarzRearrangement_ne_top_of_bddAbove (fun y ↦ hC (mem_range_self y)) x
    exact ((ENNReal.ofReal_lt_iff_lt_toReal hc.le hne_top).1 hlt_sr).le
  · have hle : TauCeti.schwarzRearrangement volume (fun y ↦ ENNReal.ofReal (u y)) x ≤
        ENNReal.ofReal C := by
      refine (TauCeti.schwarzRearrangement_le_essSup volume _ x).trans ?_
      exact essSup_le_of_ae_le _
        (.of_forall fun y ↦ ENNReal.ofReal_le_ofReal (hC (mem_range_self y)))
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal hC_nn)

private lemma not_integrableOn_inv_unitBall :
    ¬ IntegrableOn (fun x : EuclideanSpace ℝ (Fin 1) ↦ ‖x‖⁻¹)
      (ball (0 : EuclideanSpace ℝ (Fin 1)) 1) volume := by
  intro hint
  let E := EuclideanSpace ℝ (Fin 1)
  have hfin : ∫⁻ x in ball (0 : E) 1, ENNReal.ofReal ‖x‖⁻¹ < ⊤ :=
    (hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ inv_nonneg.2 (norm_nonneg _))).1
      hint.hasFiniteIntegral
  let S : Set E := {x : E | fin1EquivReal x ∈ Ioo (0 : ℝ) 1}
  have hS_sub : S ⊆ ball (0 : E) 1 := by
    intro x hx
    rw [mem_ball_zero_iff, fin1EquivReal_norm, abs_lt]
    exact ⟨by linarith [hx.1], hx.2⟩
  have hS_meas : MeasurableSet S := measurableSet_Ioo.preimage fin1EquivReal.measurable
  have htop : ∫⁻ x in S, ENNReal.ofReal ‖x‖⁻¹ = ⊤ := by
    rw [← lintegral_indicator hS_meas,
      show ∫⁻ x : E, S.indicator (fun x ↦ ENNReal.ofReal ‖x‖⁻¹) x =
          ∫⁻ t : ℝ, (Ioo (0 : ℝ) 1).indicator (fun t ↦ ENNReal.ofReal t⁻¹) t by
        rw [← fin1EquivReal_measurePreserving.lintegral_comp_emb fin1EquivReal.measurableEmbedding]
        refine lintegral_congr fun x ↦ ?_
        by_cases hx : x ∈ S
        · have hx' : fin1EquivReal x ∈ Ioo (0 : ℝ) 1 := hx
          rw [indicator_of_mem hx, indicator_of_mem hx', fin1EquivReal_norm, abs_of_pos hx'.1]
        · have hx' : fin1EquivReal x ∉ Ioo (0 : ℝ) 1 := hx
          rw [indicator_of_notMem hx, indicator_of_notMem hx'],
      lintegral_indicator measurableSet_Ioo]
    exact lintegral_Ioo_inv_eq_top zero_lt_one
  exact (lt_of_le_of_lt (le_trans (le_of_eq htop.symm) (lintegral_mono_set hS_sub)) hfin).false

private lemma riesz_rearr_lintegral_inv_eq_top
    {f g : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hf_nn : ∀ x, 0 ≤ f x) (hf_b : BddAbove (Set.range f)) (hf_nz : ¬ (f =ᵐ[volume] 0))
    (hg_nn : ∀ x, 0 ≤ g x) (hg_b : BddAbove (Set.range g)) (hg_nz : ¬ (g =ᵐ[volume] 0)) :
    let Ψ : ℝ → ℝ → ℝ := fun u v ↦ u * v / (1 + u ^ 2 * v ^ 2)
    (∫⁻ x : EuclideanSpace ℝ (Fin 1), ∫⁻ y : EuclideanSpace ℝ (Fin 1),
      ENNReal.ofReal (Ψ (schwarzRearrReal f x) (schwarzRearrReal g y) * ‖x - y‖⁻¹)) = ⊤ := by
  intro Ψ
  let E := EuclideanSpace ℝ (Fin 1)
  obtain ⟨cf, Cf, δf, hcf, hδf, hf_band⟩ := pos_band_on_ball_of_not_ae_zero hf_nn hf_b hf_nz
  obtain ⟨cg, Cg, δg, hcg, hδg, hg_band⟩ := pos_band_on_ball_of_not_ae_zero hg_nn hg_b hg_nz
  let δ : ℝ := min δf δg
  have hδ : 0 < δ := lt_min hδf hδg
  let c0 : ℝ := cf * cg / (1 + Cf ^ 2 * Cg ^ 2)
  have hc0 : 0 < c0 := by dsimp [c0]; positivity
  have hlow : ∀ x ∈ ball (0 : E) δ, ∀ y ∈ ball (0 : E) δ,
      ENNReal.ofReal c0 * ENNReal.ofReal ‖x - y‖⁻¹ ≤
        ENNReal.ofReal (Ψ (schwarzRearrReal f x) (schwarzRearrReal g y) * ‖x - y‖⁻¹) := by
    intro x hx y hy
    have hfx := hf_band x (ball_subset_ball (min_le_left _ _) hx)
    have hgy := hg_band y (ball_subset_ball (min_le_right _ _) hy)
    have hfx_nn : 0 ≤ schwarzRearrReal f x := hcf.le.trans hfx.1
    have hΨ_ge : c0 ≤ Ψ (schwarzRearrReal f x) (schwarzRearrReal g y) := by
      dsimp [Ψ, c0]
      refine div_le_div₀ (mul_nonneg hfx_nn (hcg.le.trans hgy.1))
        (mul_le_mul hfx.1 hgy.1 hcg.le hfx_nn) (by positivity) ?_
      have hsq1 : schwarzRearrReal f x ^ 2 ≤ Cf ^ 2 := by nlinarith [hfx.2]
      have hsq2 : schwarzRearrReal g y ^ 2 ≤ Cg ^ 2 := by nlinarith [hgy.2]
      nlinarith [sq_nonneg (schwarzRearrReal f x), sq_nonneg (schwarzRearrReal g y)]
    rw [← ENNReal.ofReal_mul hc0.le]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hΨ_ge (inv_nonneg.2 (norm_nonneg _)))
  let δ' : ℝ := δ / 2
  have hδ' : 0 < δ' := half_pos hδ
  have hball'_sub : ball (0 : E) δ' ⊆ ball (0 : E) δ := ball_subset_ball (half_le_self hδ.le)
  have he_sub : ∀ x y : E, fin1EquivReal (x - y) = fin1EquivReal x - fin1EquivReal y :=
    fun _ _ ↦ rfl
  have hinner_top : ∀ x ∈ ball (0 : E) δ',
      ∫⁻ y : E, ENNReal.ofReal (Ψ (schwarzRearrReal f x) (schwarzRearrReal g y) * ‖x - y‖⁻¹) =
        ⊤ := by
    intro x hx
    let S_y : Set E := {y : E | fin1EquivReal x - fin1EquivReal y ∈ Ioo (0 : ℝ) δ'}
    have hSy_meas : MeasurableSet S_y :=
      measurableSet_Ioo.preimage (measurable_const.sub fin1EquivReal.measurable)
    have hSy_sub : S_y ⊆ ball (0 : E) δ := by
      intro y hy
      rw [mem_ball_zero_iff, fin1EquivReal_norm]
      have hx_abs : |fin1EquivReal x| < δ' := by
        rw [← fin1EquivReal_norm]
        exact mem_ball_zero_iff.1 hx
      have hxy : 0 < fin1EquivReal x - fin1EquivReal y ∧ fin1EquivReal x - fin1EquivReal y < δ' :=
        hy
      have hy_abs : |fin1EquivReal y| < δ := by
        rw [abs_lt] at hx_abs ⊢
        constructor <;> dsimp [δ'] at hxy hx_abs ⊢ <;> linarith
      exact hy_abs
    let S_u : Set E := {u : E | fin1EquivReal u ∈ Ioo (0 : ℝ) δ'}
    have hSu_meas : MeasurableSet S_u := measurableSet_Ioo.preimage fin1EquivReal.measurable
    have hinv_eq : ∫⁻ y in S_y, ENNReal.ofReal ‖x - y‖⁻¹ = ⊤ := by
      have h1 : ∫⁻ y in S_y, ENNReal.ofReal ‖x - y‖⁻¹ = ∫⁻ u in S_u, ENNReal.ofReal ‖u‖⁻¹ := by
        rw [← lintegral_indicator hSy_meas, ← lintegral_indicator hSu_meas]
        conv_rhs => rw [← lintegral_sub_left_eq_self _ x]
        refine lintegral_congr fun y ↦ ?_
        by_cases hy : y ∈ S_y
        · have hy' : x - y ∈ S_u := by
            change fin1EquivReal (x - y) ∈ Ioo (0 : ℝ) δ'
            rw [he_sub]
            exact hy
          rw [indicator_of_mem hy, indicator_of_mem hy']
        · have hy' : x - y ∉ S_u := fun hmem ↦ hy (by
            change fin1EquivReal x - fin1EquivReal y ∈ Ioo (0 : ℝ) δ'
            rw [← he_sub]
            exact hmem)
          rw [indicator_of_notMem hy, indicator_of_notMem hy']
      have h2 : ∫⁻ u in S_u, ENNReal.ofReal ‖u‖⁻¹ =
          ∫⁻ t in Ioo (0 : ℝ) δ', ENNReal.ofReal t⁻¹ := by
        rw [← lintegral_indicator hSu_meas, ← lintegral_indicator measurableSet_Ioo,
          ← fin1EquivReal_measurePreserving.lintegral_comp_emb fin1EquivReal.measurableEmbedding]
        refine lintegral_congr fun u ↦ ?_
        by_cases hu : u ∈ S_u
        · have hue : fin1EquivReal u ∈ Ioo (0 : ℝ) δ' := hu
          have heu : fin1EquivReal u ∈ Ioo (0 : ℝ) δ' := hu
          rw [indicator_of_mem hu, indicator_of_mem heu, fin1EquivReal_norm, abs_of_pos hue.1]
        · have heu : fin1EquivReal u ∉ Ioo (0 : ℝ) δ' := hu
          rw [indicator_of_notMem hu, indicator_of_notMem heu]
      rw [h1, h2, lintegral_Ioo_inv_eq_top hδ']
    rw [eq_top_iff]
    calc ⊤ = ENNReal.ofReal c0 * ⊤ := (ENNReal.mul_top (ENNReal.ofReal_pos.2 hc0).ne').symm
      _ = ENNReal.ofReal c0 * ∫⁻ y in S_y, ENNReal.ofReal ‖x - y‖⁻¹ := by rw [hinv_eq]
      _ = ∫⁻ y in S_y, ENNReal.ofReal c0 * ENNReal.ofReal ‖x - y‖⁻¹ := by
          rw [lintegral_const_mul' _ _ (ENNReal.ofReal_ne_top)]
      _ ≤ ∫⁻ y in S_y,
            ENNReal.ofReal (Ψ (schwarzRearrReal f x) (schwarzRearrReal g y) * ‖x - y‖⁻¹) :=
          setLIntegral_mono' hSy_meas fun y hy ↦
            hlow x (hball'_sub hx) y (hSy_sub hy)
      _ ≤ ∫⁻ y : E,
            ENNReal.ofReal (Ψ (schwarzRearrReal f x) (schwarzRearrReal g y) * ‖x - y‖⁻¹) :=
          setLIntegral_le_lintegral _ _
  have houter : ∫⁻ x : E, ∫⁻ y : E,
      ENNReal.ofReal (Ψ (schwarzRearrReal f x) (schwarzRearrReal g y) * ‖x - y‖⁻¹) ≥
      ∫⁻ x in ball (0 : E) δ', (⊤ : ℝ≥0∞) := by
    calc ∫⁻ x in ball (0 : E) δ', (⊤ : ℝ≥0∞)
        = ∫⁻ x in ball (0 : E) δ',
            ∫⁻ y : E, ENNReal.ofReal (Ψ (schwarzRearrReal f x) (schwarzRearrReal g y) *
              ‖x - y‖⁻¹) :=
          setLIntegral_congr_fun measurableSet_ball fun x hx ↦ (hinner_top x hx).symm
      _ ≤ ∫⁻ x : E, ∫⁻ y : E,
            ENNReal.ofReal (Ψ (schwarzRearrReal f x) (schwarzRearrReal g y) * ‖x - y‖⁻¹) :=
          setLIntegral_le_lintegral _ _
  have hball'_pos : 0 < volume (ball (0 : E) δ') := measure_ball_pos volume 0 hδ'
  rw [setLIntegral_const, ENNReal.top_mul hball'_pos.ne'] at houter
  exact top_unique houter

private lemma measurable_psi_inv_prod {Ψ : ℝ → ℝ → ℝ}
    (hΨ : Measurable (fun p : ℝ × ℝ ↦ Ψ p.1 p.2))
    {u v : EuclideanSpace ℝ (Fin 1) → ℝ} (hu : Measurable u) (hv : Measurable v) :
    Measurable fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
      ENNReal.ofReal (Ψ (u p.1) (v p.2) * ‖p.1 - p.2‖⁻¹) := by
  refine ENNReal.measurable_ofReal.comp ?_
  have hΨuv : Measurable fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
      Ψ (u p.1) (v p.2) :=
    hΨ.comp ((hu.comp measurable_fst).prodMk (hv.comp measurable_snd))
  have hjc : Measurable fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
      ‖p.1 - p.2‖⁻¹ :=
    measurable_inv.comp (continuous_fst.sub continuous_snd).norm.measurable
  exact hΨuv.mul hjc

private lemma integral_riesz_eq_zero_of_ae_zero_left
    {Ψ : ℝ → ℝ → ℝ} (hΨ0 : VanishesOnAxes Ψ)
    {u v : EuclideanSpace ℝ (Fin 1) → ℝ} (hu : u =ᵐ[volume] 0) (hv : ∀ y, 0 ≤ v y) :
    (∫ x : EuclideanSpace ℝ (Fin 1), ∫ y : EuclideanSpace ℝ (Fin 1),
      Ψ (u x) (v y) * ‖x - y‖⁻¹) = 0 := by
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hu] with x hx
  have hx0 : u x = 0 := hx
  have hinner : ∀ y, Ψ (u x) (v y) * ‖x - y‖⁻¹ = 0 := fun y ↦ by
    rw [hx0, hΨ0.2 (v y) (hv y), zero_mul]
  change (∫ y : EuclideanSpace ℝ (Fin 1), Ψ (u x) (v y) * ‖x - y‖⁻¹) = 0
  simp only [hinner]
  exact integral_zero _ _

private lemma integral_riesz_eq_zero_of_ae_zero_right
    {Ψ : ℝ → ℝ → ℝ} (hΨ0 : VanishesOnAxes Ψ)
    {u v : EuclideanSpace ℝ (Fin 1) → ℝ} (hu : ∀ x, 0 ≤ u x) (hv : v =ᵐ[volume] 0) :
    (∫ x : EuclideanSpace ℝ (Fin 1), ∫ y : EuclideanSpace ℝ (Fin 1),
      Ψ (u x) (v y) * ‖x - y‖⁻¹) = 0 := by
  have hout : ∀ x : EuclideanSpace ℝ (Fin 1),
      (∫ y : EuclideanSpace ℝ (Fin 1), Ψ (u x) (v y) * ‖x - y‖⁻¹) = 0 := by
    intro x
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hv] with y hy
    have hy0 : v y = 0 := hy
    change Ψ (u x) (v y) * ‖x - y‖⁻¹ = 0
    rw [hy0, hΨ0.1 (u x) (hu x), zero_mul]
  simp only [hout]
  exact integral_zero _ _

private lemma lintegral_riesz_eq_zero_of_ae_zero_left
    {Ψ : ℝ → ℝ → ℝ} (hΨ : Measurable (fun p : ℝ × ℝ ↦ Ψ p.1 p.2)) (hΨ0 : VanishesOnAxes Ψ)
    {u v : EuclideanSpace ℝ (Fin 1) → ℝ} (hu_m : Measurable u) (hv_m : Measurable v)
    (hu : u =ᵐ[volume] 0) (hv : ∀ y, 0 ≤ v y) :
    (∫⁻ x : EuclideanSpace ℝ (Fin 1), ∫⁻ y : EuclideanSpace ℝ (Fin 1),
      ENNReal.ofReal (Ψ (u x) (v y) * ‖x - y‖⁻¹)) = 0 := by
  rw [lintegral_eq_zero_iff']
  · filter_upwards [hu] with x hx
    have hx0 : u x = 0 := hx
    have hinner : ∀ y, ENNReal.ofReal (Ψ (u x) (v y) * ‖x - y‖⁻¹) = 0 := fun y ↦ by
      rw [hx0, hΨ0.2 (v y) (hv y), zero_mul, ENNReal.ofReal_zero]
    simp_rw [hinner]
    exact lintegral_zero
  · exact (measurable_psi_inv_prod hΨ hu_m hv_m).lintegral_prod_right'.aemeasurable

private lemma lintegral_riesz_eq_zero_of_ae_zero_right
    {Ψ : ℝ → ℝ → ℝ} (hΨ : Measurable (fun p : ℝ × ℝ ↦ Ψ p.1 p.2)) (hΨ0 : VanishesOnAxes Ψ)
    {u v : EuclideanSpace ℝ (Fin 1) → ℝ} (hv_m : Measurable v)
    (hu : ∀ x, 0 ≤ u x) (hv : v =ᵐ[volume] 0) :
    (∫⁻ x : EuclideanSpace ℝ (Fin 1), ∫⁻ y : EuclideanSpace ℝ (Fin 1),
      ENNReal.ofReal (Ψ (u x) (v y) * ‖x - y‖⁻¹)) = 0 := by
  have hout : ∀ x : EuclideanSpace ℝ (Fin 1),
      (∫⁻ y : EuclideanSpace ℝ (Fin 1),
        ENNReal.ofReal (Ψ (u x) (v y) * ‖x - y‖⁻¹)) = 0 := by
    intro x
    rw [lintegral_eq_zero_iff']
    · filter_upwards [hv] with y hy
      have hy0 : v y = 0 := hy
      change ENNReal.ofReal (Ψ (u x) (v y) * ‖x - y‖⁻¹) = 0
      rw [hy0, hΨ0.1 (u x) (hu x), zero_mul, ENNReal.ofReal_zero]
    · exact (ENNReal.measurable_ofReal.comp
        ((hΨ.comp (measurable_const.prodMk hv_m)).mul
          (measurable_inv.comp
            (continuous_const.sub continuous_id).norm.measurable))).aemeasurable
  simp_rw [hout]
  exact lintegral_zero

/-- Counterexample showing that local integrability of the radial kernel near `0` is strictly
necessary for the conclusion of `prop_3_2`: in dimension `n = 1`, the kernel `j r = r⁻¹` and the
smooth bounded axis-vanishing integrand `Ψ u v = u * v / (1 + u ^ 2 * v ^ 2)` satisfy every
standing and local hypothesis of `prop_3_2` except local integrability near `0` (in particular,
`x ↦ j ‖x‖` is not integrable on `ball 0 1`, while the Riesz inequality holds both for all
Bochner-integrable pairs `(f, g)` and unconditionally in `ℝ≥0∞`), yet `Ψ` is not bivariate
supermodular. -/
theorem prop_3_2_counterexample_without_local_integrability :
    ∃ (j : ℝ → ℝ) (Ψ : ℝ → ℝ → ℝ),
      AntitoneOn j (Set.Ioi 0) ∧
      (∃ r ∈ Set.Ioi (0 : ℝ), j r ≠ 0) ∧
      Filter.Tendsto (fun r : ℝ ↦ r ^ (1 - 1) * j r) Filter.atTop (𝓝 0) ∧
      ¬ IntegrableOn (fun x : EuclideanSpace ℝ (Fin 1) ↦ j ‖x‖) (Metric.ball 0 1) volume ∧
      Measurable (fun p : ℝ × ℝ ↦ Ψ p.1 p.2) ∧
      (∀ u ≥ (0 : ℝ), ∀ v ≥ (0 : ℝ), 0 ≤ Ψ u v) ∧
      VanishesOnAxes Ψ ∧
      (∀ f g : EuclideanSpace ℝ (Fin 1) → ℝ,
        Measurable f → (∀ x, 0 ≤ f x) → BddAbove (Set.range f) → HasCompactSupport f →
        Measurable g → (∀ x, 0 ≤ g x) → BddAbove (Set.range g) → HasCompactSupport g →
        Integrable (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
          Ψ (f p.1) (g p.2) * j ‖p.1 - p.2‖) (volume.prod volume) →
        Integrable (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
          Ψ (schwarzRearrReal f p.1) (schwarzRearrReal g p.2) * j ‖p.1 - p.2‖)
          (volume.prod volume) →
        (∫ x, ∫ y, Ψ (f x) (g y) * j ‖x - y‖) ≤
          ∫ x, ∫ y, Ψ (schwarzRearrReal f x) (schwarzRearrReal g y) * j ‖x - y‖) ∧
      (∀ f g : EuclideanSpace ℝ (Fin 1) → ℝ,
        Measurable f → (∀ x, 0 ≤ f x) → BddAbove (Set.range f) → HasCompactSupport f →
        Measurable g → (∀ x, 0 ≤ g x) → BddAbove (Set.range g) → HasCompactSupport g →
        (∫⁻ x, ∫⁻ y, ENNReal.ofReal (Ψ (f x) (g y) * j ‖x - y‖)) ≤
          ∫⁻ x, ∫⁻ y, ENNReal.ofReal (Ψ (schwarzRearrReal f x) (schwarzRearrReal g y) *
            j ‖x - y‖)) ∧
      ¬ IsSupermodularBivariate Ψ := by
  let E := EuclideanSpace ℝ (Fin 1)
  let j : ℝ → ℝ := fun r ↦ r⁻¹
  let Ψ : ℝ → ℝ → ℝ := fun u v ↦ u * v / (1 + u ^ 2 * v ^ 2)
  have hj_anti : AntitoneOn j (Set.Ioi 0) := fun r hr s _ hrs ↦ inv_anti₀ hr hrs
  have hj_ne : ∃ r ∈ Set.Ioi (0 : ℝ), j r ≠ 0 := ⟨1, mem_Ioi.2 zero_lt_one, by norm_num [j]⟩
  have hj_lim : Tendsto (fun r : ℝ ↦ r ^ (1 - 1) * j r) atTop (𝓝 0) := by
    simpa [j] using tendsto_inv_atTop_zero
  have hj_not_loc : ¬ IntegrableOn (fun x : E ↦ j ‖x‖) (ball 0 1) volume :=
    not_integrableOn_inv_unitBall
  have hΨ_meas : Measurable (fun p : ℝ × ℝ ↦ Ψ p.1 p.2) := by
    have hcont : Continuous (fun p : ℝ × ℝ ↦ Ψ p.1 p.2) :=
      (continuous_fst.mul continuous_snd).div
        (continuous_const.add ((continuous_fst.pow 2).mul (continuous_snd.pow 2)))
        fun p ↦ (add_pos_of_pos_of_nonneg one_pos
          (mul_nonneg (sq_nonneg p.1) (sq_nonneg p.2))).ne'
    exact hcont.measurable
  have hΨ_nn : ∀ u ≥ (0 : ℝ), ∀ v ≥ (0 : ℝ), 0 ≤ Ψ u v := fun u hu v hv ↦ by
    dsimp [Ψ]
    positivity
  have hΨ_zero : VanishesOnAxes Ψ := ⟨fun u _ ↦ by simp [Ψ], fun v _ ↦ by simp [Ψ]⟩
  have hΨ_not_sup : ¬ IsSupermodularBivariate Ψ := by
    intro h
    have h1 := h (a := 1) (a' := 1) (b := 1) (b' := 1)
      zero_le_one zero_le_one zero_le_one zero_le_one
    norm_num [Ψ] at h1
  refine ⟨j, Ψ, hj_anti, hj_ne, hj_lim, hj_not_loc,
    hΨ_meas, hΨ_nn, hΨ_zero, ?_, ?_, hΨ_not_sup⟩
  · intro f g hf_m hf_nn hf_b _ hg_m hg_nn hg_b _ hint₁ hint₂
    by_cases hf_z : f =ᵐ[volume] 0
    · have hL : (∫ x : E, ∫ y : E, Ψ (f x) (g y) * j ‖x - y‖) = 0 :=
        integral_riesz_eq_zero_of_ae_zero_left hΨ_zero hf_z hg_nn
      have hfs : schwarzRearrReal f =ᵐ[volume] 0 :=
        .of_forall (congr_fun (schwarzRearrReal_eq_zero_of_ae_zero hf_z))
      have hR : (∫ x : E, ∫ y : E,
          Ψ (schwarzRearrReal f x) (schwarzRearrReal g y) * j ‖x - y‖) = 0 :=
        integral_riesz_eq_zero_of_ae_zero_left hΨ_zero hfs (schwarzRearrReal_nonneg g)
      rw [hL, hR]
    · by_cases hg_z : g =ᵐ[volume] 0
      · have hL : (∫ x : E, ∫ y : E, Ψ (f x) (g y) * j ‖x - y‖) = 0 :=
          integral_riesz_eq_zero_of_ae_zero_right hΨ_zero hf_nn hg_z
        have hgs : schwarzRearrReal g =ᵐ[volume] 0 :=
          .of_forall (congr_fun (schwarzRearrReal_eq_zero_of_ae_zero hg_z))
        have hR : (∫ x : E, ∫ y : E,
            Ψ (schwarzRearrReal f x) (schwarzRearrReal g y) * j ‖x - y‖) = 0 :=
          integral_riesz_eq_zero_of_ae_zero_right hΨ_zero (schwarzRearrReal_nonneg f) hgs
        rw [hL, hR]
      · exfalso
        have htop := riesz_rearr_lintegral_inv_eq_top hf_nn hf_b hf_z hg_nn hg_b hg_z
        have hfin : (∫⁻ p : E × E,
            ENNReal.ofReal (Ψ (schwarzRearrReal f p.1) (schwarzRearrReal g p.2) *
              j ‖p.1 - p.2‖) ∂(volume.prod volume)) < ⊤ := by
          have hnn : ∀ p : E × E,
              0 ≤ Ψ (schwarzRearrReal f p.1) (schwarzRearrReal g p.2) * j ‖p.1 - p.2‖ := fun p ↦
            mul_nonneg (hΨ_nn _ (schwarzRearrReal_nonneg _ _) _ (schwarzRearrReal_nonneg _ _))
              (inv_nonneg.2 (norm_nonneg _))
          exact (hasFiniteIntegral_iff_ofReal (.of_forall hnn)).1 hint₂.hasFiniteIntegral
        have hm := measurable_psi_inv_prod hΨ_meas
          (measurable_schwarzRearrReal f) (measurable_schwarzRearrReal g)
        rw [lintegral_prod _ hm.aemeasurable] at hfin
        exact hfin.ne htop
  · intro f g hf_m hf_nn hf_b _ hg_m hg_nn hg_b _
    by_cases hf_z : f =ᵐ[volume] 0
    · rw [lintegral_riesz_eq_zero_of_ae_zero_left hΨ_meas hΨ_zero hf_m hg_m hf_z hg_nn]
      exact zero_le
    · by_cases hg_z : g =ᵐ[volume] 0
      · rw [lintegral_riesz_eq_zero_of_ae_zero_right hΨ_meas hΨ_zero hg_m hf_nn hg_z]
        exact zero_le
      · rw [riesz_rearr_lintegral_inv_eq_top hf_nn hf_b hf_z hg_nn hg_b hg_z]
        exact le_top

end Papers.arxiv_1003_3166

end
