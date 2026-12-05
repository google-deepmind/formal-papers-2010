module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Bukh, "Multidimensional
   Kruskal-Katona theorem", arXiv:1009.2375 (v2), https://arxiv.org/abs/1009.2375. Public domain
   dedication under CC Public Domain (https://creativecommons.org/licenses/publicdomain/),
   provided without warranties. Modifications: formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1009_2375.OrthantVolume

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Two-Dimensional Height Profile and Area Change-of-Variables Formulas

This module defines the vertical height profile `heightProfile` of a `2`-dimensional
orthant-monotone set `M : Set (Fin 2 → ℝ)` and proves its basic regularity, measurability,
integrability, area, bounding, and coordinatewise-image Lebesgue measure formulas supporting the
two-dimensional case of Claim 5 in Boris Bukh's *Multidimensional Kruskal–Katona theorem*
(`arXiv:1009.2375v2`). All results are proved under standard Lean axioms.

## Main declarations

- `heightProfile`: vertical height profile `x ↦ sSup {y ≥ 0 | ![x, y] ∈ M}`, equal to `0` when
  `x < 0` or the slice is empty, with `heightProfile_def`, `heightProfile_of_mem`,
  `heightProfile_of_not`, `heightProfile_of_neg`, `heightProfile_nonneg`,
  `heightProfile_antitoneOn`, and `measurable_heightProfile`.
- `volume_two_eq_lintegral_heightProfile`, `volume_real_two_eq_integral_heightProfile`: area of a
  closed finite-volume orthant-monotone subset of `Fin 2 → ℝ` as the integral of its height
  profile over `(0, ∞)`.
- `volume_image_two_eq_lintegral`, `volume_image_two_real_eq_integral`: Lebesgue and real-valued
  area formulas for the coordinatewise image of `M` under a `C¹` strictly increasing map `f` on
  `(0, ∞)` continuous on `[0, ∞)` with `f 0 = 0`.
- `heightProfile_eq_zero_of_lt`, `heightProfile_le_of_subset_orthantBox`,
  `mul_heightProfile_le_volume_real`: uniform support, height, and product bounds on
  `heightProfile`.
-/

public section

namespace Papers.arxiv_1009_2375

open Filter MeasureTheory Set Topology
open scoped Topology ENNReal

section TwoDim

/-- Pushing a subset `S : Set (Fin 2 → ℝ)` forward along `MeasurableEquiv.piFinTwo` preserves
Lebesgue measure. -/
lemma volume_piFinTwo_eq_prod (S : Set (Fin 2 → ℝ)) :
    volume S = volume (⇑(MeasurableEquiv.piFinTwo fun _ : Fin 2 ↦ ℝ) '' S) := by
  have hmp : MeasurePreserving (MeasurableEquiv.piFinTwo fun _ : Fin 2 ↦ ℝ) volume volume :=
    MeasureTheory.volume_preserving_piFinTwo (fun _ : Fin 2 ↦ ℝ)
  rw [MeasurableEquiv.image_eq_preimage_symm]
  exact (hmp.symm.measure_preimage_emb (MeasurableEquiv.measurableEmbedding _) S).symm

/-- The vertical height profile `x ↦ sSup {y ≥ 0 | ![x, y] ∈ M}` of a `2`-dimensional
orthant-monotone set `M : Set (Fin 2 → ℝ)`, equal to `0` when the slice is empty or `x < 0`. -/
noncomputable def heightProfile (M : Set (Fin 2 → ℝ)) (x : ℝ) : ℝ :=
  @dite ℝ (0 ≤ x ∧ ∃ y ≥ 0, ![x, y] ∈ M) (Classical.propDecidable _)
    (fun _ ↦ sSup {y : ℝ | 0 ≤ y ∧ ![x, y] ∈ M}) (fun _ ↦ 0)

/-- Definitional expansion of `heightProfile`. -/
theorem heightProfile_def (M : Set (Fin 2 → ℝ)) (x : ℝ) :
    heightProfile M x =
      @dite ℝ (0 ≤ x ∧ ∃ y ≥ 0, ![x, y] ∈ M) (Classical.propDecidable _)
        (fun _ ↦ sSup {y : ℝ | 0 ≤ y ∧ ![x, y] ∈ M}) (fun _ ↦ 0) := by rfl

/-- On a nonempty nonnegative vertical slice at `x ≥ 0`, `heightProfile M x` equals the supremum
of `{y ≥ 0 | ![x, y] ∈ M}`. -/
lemma heightProfile_of_mem {M : Set (Fin 2 → ℝ)} {x : ℝ}
    (hx : 0 ≤ x ∧ ∃ y ≥ 0, ![x, y] ∈ M) :
    heightProfile M x = sSup {y : ℝ | 0 ≤ y ∧ ![x, y] ∈ M} := by
  rw [heightProfile_def, dite_eq_left_of_eq_true (eq_true hx)]

/-- Outside nonnegative slices (when `x < 0` or the slice is empty), `heightProfile M x = 0`. -/
lemma heightProfile_of_not {M : Set (Fin 2 → ℝ)} {x : ℝ}
    (hx : ¬ (0 ≤ x ∧ ∃ y ≥ 0, ![x, y] ∈ M)) :
    heightProfile M x = 0 := by
  rw [heightProfile_def, dite_eq_right_of_eq_false (eq_false hx)]

/-- For `x < 0`, `heightProfile M x = 0`. -/
lemma heightProfile_of_neg {M : Set (Fin 2 → ℝ)} {x : ℝ} (hx : x < 0) :
    heightProfile M x = 0 :=
  heightProfile_of_not fun h ↦ hx.not_ge h.1

/-- For a finite-volume orthant-monotone set `M` and `x > 0`, the nonnegative vertical slice
`{y ≥ 0 | ![x, y] ∈ M}` is bounded above. -/
lemma bddAbove_slice {M : Set (Fin 2 → ℝ)} (hM_vol : volume M ≠ ⊤)
    (hM_mono : IsOrthantMonotone M) {x : ℝ} (hx : 0 < x) :
    BddAbove {y : ℝ | 0 ≤ y ∧ ![x, y] ∈ M} := by
  by_contra hnb
  rw [not_bddAbove_iff] at hnb
  have hsub : Set.Icc (0 : ℝ) x ×ˢ Set.Ici (0 : ℝ) ⊆
      ⇑(MeasurableEquiv.piFinTwo fun _ : Fin 2 ↦ ℝ) '' M := by
    rintro ⟨u, v⟩ ⟨hu, hv⟩
    obtain ⟨y, hy, hvy⟩ := hnb v
    have hmem : ![u, v] ∈ M :=
      hM_mono.down hy.2 (Fin.forall_fin_two.mpr ⟨hu.1, hv⟩)
        (Fin.forall_fin_two.mpr ⟨hu.2, hvy.le⟩)
    exact ⟨![u, v], hmem, rfl⟩
  have hvol_inf : volume (Set.Icc (0 : ℝ) x ×ˢ Set.Ici (0 : ℝ)) = ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Ici, sub_zero,
      ENNReal.mul_top (by simp [hx])]
  have hle : volume (Set.Icc (0 : ℝ) x ×ˢ Set.Ici (0 : ℝ)) ≤ volume M := by
    rw [volume_piFinTwo_eq_prod M]; exact measure_mono hsub
  rw [hvol_inf] at hle
  exact hM_vol (top_unique hle)

/-- The height profile of a finite-volume orthant-monotone set is everywhere nonnegative. -/
lemma heightProfile_nonneg {M : Set (Fin 2 → ℝ)} (hM_vol : volume M ≠ ⊤)
    (hM_mono : IsOrthantMonotone M) (x : ℝ) : 0 ≤ heightProfile M x := by
  by_cases hx : 0 ≤ x ∧ ∃ y ≥ 0, ![x, y] ∈ M
  · rw [heightProfile_of_mem hx]
    rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
    · have h0 : 0 ∈ {y : ℝ | 0 ≤ y ∧ ![(0 : ℝ), y] ∈ M} := by
        obtain ⟨y, hy0, hy⟩ := hx.2
        exact ⟨le_rfl, hM_mono.down hy (Fin.forall_fin_two.mpr ⟨le_rfl, le_rfl⟩)
          (Fin.forall_fin_two.mpr ⟨le_rfl, hy0⟩)⟩
      by_cases hbdd : BddAbove {y : ℝ | 0 ≤ y ∧ ![(0 : ℝ), y] ∈ M}
      · exact le_csSup hbdd h0
      · exact (Real.sSup_of_not_bddAbove hbdd).ge
    · obtain ⟨y, hy0, hy⟩ := hx.2
      exact le_csSup_of_le (bddAbove_slice hM_vol hM_mono hx_pos) ⟨hy0, hy⟩ hy0
  · rw [heightProfile_of_not hx]

/-- The height profile of a finite-volume orthant-monotone set is antitone on `(0, ∞)`. -/
lemma heightProfile_antitoneOn {M : Set (Fin 2 → ℝ)} (hM_vol : volume M ≠ ⊤)
    (hM_mono : IsOrthantMonotone M) : AntitoneOn (heightProfile M) (Set.Ioi 0) := by
  intro x₁ hx₁ x₂ hx₂ hx₁₂
  by_cases h2 : ∃ y ≥ 0, ![x₂, y] ∈ M
  · have h1 : ∃ y ≥ 0, ![x₁, y] ∈ M :=
      let ⟨y, hy0, hy⟩ := h2
      ⟨y, hy0, hM_mono.down hy (Fin.forall_fin_two.mpr ⟨hx₁.le, hy0⟩)
        (Fin.forall_fin_two.mpr ⟨hx₁₂, le_rfl⟩)⟩
    rw [heightProfile_of_mem ⟨hx₁.le, h1⟩, heightProfile_of_mem ⟨hx₂.le, h2⟩]
    have hne2 : ({y : ℝ | 0 ≤ y ∧ ![x₂, y] ∈ M} : Set ℝ).Nonempty := h2
    refine csSup_le_csSup (bddAbove_slice hM_vol hM_mono hx₁) hne2 fun y hy ↦ ?_
    exact ⟨hy.1, hM_mono.down hy.2 (Fin.forall_fin_two.mpr ⟨hx₁.le, hy.1⟩)
      (Fin.forall_fin_two.mpr ⟨hx₁₂, le_rfl⟩)⟩
  · rw [heightProfile_of_not fun h ↦ h2 h.2]
    exact heightProfile_nonneg hM_vol hM_mono x₁

/-- The height profile of a finite-volume orthant-monotone set is Borel measurable on `ℝ`. -/
lemma measurable_heightProfile {M : Set (Fin 2 → ℝ)} (hM_vol : volume M ≠ ⊤)
    (hM_mono : IsOrthantMonotone M) : Measurable (heightProfile M) := by
  let gIoi : Set.Ioi (0 : ℝ) → ℝ := fun x ↦ heightProfile M x.1
  have hgIoi_anti : Antitone gIoi := fun a b hab ↦
    heightProfile_antitoneOn hM_vol hM_mono a.2 b.2 hab
  have hgIoi_meas : Measurable gIoi := hgIoi_anti.measurable
  let fPos : ℝ → ℝ := fun x ↦ if hx : 0 < x then heightProfile M x else 0
  have hfPos_meas : Measurable fPos :=
    Measurable.dite (hgIoi_meas.comp measurable_id) measurable_const measurableSet_Ioi
  have hsplit : heightProfile M =
      fun x ↦ if x = 0 then heightProfile M 0 else fPos x := by
    ext x
    rcases lt_trichotomy x 0 with hx_neg | rfl | hx_pos
    · simp [fPos, hx_neg.ne, hx_neg.not_gt, heightProfile_of_neg hx_neg]
    · simp
    · simp [fPos, hx_pos.ne', hx_pos]
  rw [hsplit]
  exact Measurable.ite (measurableSet_singleton 0) measurable_const hfPos_meas

/-- For a closed finite-volume orthant-monotone set `M` and strictly positive `x, y > 0`,
`![x, y] ∈ M` if and only if `y ≤ heightProfile M x`. -/
lemma mem_iff_le_heightProfile_of_pos {M : Set (Fin 2 → ℝ)} (hM_closed : IsClosed M)
    (hM_vol : volume M ≠ ⊤) (hM_mono : IsOrthantMonotone M) {x y : ℝ} (hx : 0 < x)
    (hy : 0 < y) :
    ![x, y] ∈ M ↔ y ≤ heightProfile M x := by
  constructor
  · intro hxy
    rw [heightProfile_of_mem ⟨hx.le, y, hy.le, hxy⟩]
    exact le_csSup (bddAbove_slice hM_vol hM_mono hx) ⟨hy.le, hxy⟩
  · intro hyle
    by_cases hcond : 0 ≤ x ∧ ∃ z ≥ 0, ![x, z] ∈ M
    · rw [heightProfile_of_mem hcond] at hyle
      have hne : {z : ℝ | 0 ≤ z ∧ ![x, z] ∈ M}.Nonempty := hcond.2
      have hbdd : BddAbove {z : ℝ | 0 ≤ z ∧ ![x, z] ∈ M} := bddAbove_slice hM_vol hM_mono hx
      have hclosed_slice : IsClosed ({z : ℝ | 0 ≤ z ∧ ![x, z] ∈ M}) := by
        change IsClosed (Set.Ici (0 : ℝ) ∩ {z : ℝ | ![x, z] ∈ M})
        have hcont : Continuous (fun z : ℝ ↦ ![x, z]) :=
          continuous_pi fun i ↦ by fin_cases i <;> [exact continuous_const; exact continuous_id]
        exact isClosed_Ici.inter (hM_closed.preimage hcont)
      have hsup_mem := hclosed_slice.csSup_mem hne hbdd
      exact hM_mono.down hsup_mem.2 (Fin.forall_fin_two.mpr ⟨hx.le, hy.le⟩)
        (Fin.forall_fin_two.mpr ⟨le_rfl, hyle⟩)
    · rw [heightProfile_of_not hcond] at hyle
      exact False.elim (hy.not_ge hyle)

/-- Almost everywhere on `ℝ × ℝ`, the `piFinTwo` image of a closed finite-volume orthant-monotone
set `M` agrees with the hypograph `{ (x, y) | 0 < x ∧ 0 < y ∧ y ≤ heightProfile M x }`. -/
lemma mem_iff_le_heightProfile_ae_finTwo {M : Set (Fin 2 → ℝ)} (hM_closed : IsClosed M)
    (hM_vol : volume M ≠ ⊤) (hM_mono : IsOrthantMonotone M) :
    ∀ᵐ p : ℝ × ℝ ∂volume, (p ∈ ⇑(MeasurableEquiv.piFinTwo fun _ : Fin 2 ↦ ℝ) '' M) ↔
      0 < p.1 ∧ 0 < p.2 ∧ p.2 ≤ heightProfile M p.1 := by
  have hzero_x : volume ({p : ℝ × ℝ | p.1 = 0}) = 0 := by
    have heq : {p : ℝ × ℝ | p.1 = 0} = ({0} : Set ℝ) ×ˢ Set.univ := by ext ⟨u, v⟩; simp
    rw [heq, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
  have hzero_y : volume ({p : ℝ × ℝ | p.2 = 0}) = 0 := by
    have heq : {p : ℝ × ℝ | p.2 = 0} = Set.univ ×ˢ ({0} : Set ℝ) := by ext ⟨u, v⟩; simp
    rw [heq, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]
  have hae : ∀ᵐ p : ℝ × ℝ ∂volume, p.1 ≠ 0 ∧ p.2 ≠ 0 :=
    (ae_iff.mpr (by simp [hzero_x])).and (ae_iff.mpr (by simp [hzero_y]))
  refine hae.mono fun ⟨x, y⟩ ⟨hx0, hy0⟩ ↦ ?_
  have himg : (x, y) ∈ ⇑(MeasurableEquiv.piFinTwo fun _ : Fin 2 ↦ ℝ) '' M ↔ ![x, y] ∈ M := by
    constructor
    · rintro ⟨w, hw, hweq⟩
      have hwx : w = ![x, y] := by
        ext i
        have h0 := congrArg Prod.fst hweq
        have h1 := congrArg Prod.snd hweq
        fin_cases i <;> [exact h0; exact h1]
      exact hwx ▸ hw
    · intro hmem
      exact ⟨![x, y], hmem, rfl⟩
  rw [himg]
  constructor
  · intro hmem
    have hx_nn : 0 ≤ x := hM_mono.nonneg hmem 0
    have hy_nn : 0 ≤ y := hM_mono.nonneg hmem 1
    have hx_pos : 0 < x := lt_of_le_of_ne hx_nn hx0.symm
    have hy_pos : 0 < y := lt_of_le_of_ne hy_nn hy0.symm
    have hle := (mem_iff_le_heightProfile_of_pos hM_closed hM_vol hM_mono hx_pos hy_pos).mp hmem
    exact ⟨hx_pos, hy_pos, hle⟩
  · rintro ⟨hx_pos, hy_pos, hle⟩
    exact (mem_iff_le_heightProfile_of_pos hM_closed hM_vol hM_mono hx_pos hy_pos).mpr hle

/-- Two sets whose membership predicates agree almost everywhere under `μ` have equal `μ`-measure.
-/
lemma measure_congr_iff_ae {α : Type*} {m : MeasurableSpace α} {μ : Measure α}
    {s t : Set α} (h : ∀ᵐ x ∂μ, x ∈ s ↔ x ∈ t) : μ s = μ t := by
  refine measure_congr (ae_eq_set.mpr ⟨?_, ?_⟩)
  · refine measure_mono_null (fun x hx ↦ ?_) (ae_iff.mp h)
    intro hiff; exact hx.2 (hiff.mp hx.1)
  · refine measure_mono_null (fun x hx ↦ ?_) (ae_iff.mp h)
    intro hiff; exact hx.2 (hiff.mpr hx.1)

/-- Lebesgue measure of a closed finite-volume orthant-monotone set `M ⊆ [0, ∞)^2` equals the
lower Lebesgue integral of `ENNReal.ofReal (heightProfile M)` over `(0, ∞)`. -/
lemma volume_two_eq_lintegral_heightProfile {M : Set (Fin 2 → ℝ)} (hM_closed : IsClosed M)
    (hM_vol : volume M ≠ ⊤) (hM_mono : IsOrthantMonotone M) :
    volume M = ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (heightProfile M x) := by
  let S_prod : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ p.2 ≤ heightProfile M p.1}
  have hm_g := measurable_heightProfile hM_vol hM_mono
  have hvol_eq : volume M = volume S_prod := by
    rw [volume_piFinTwo_eq_prod M]
    exact measure_congr_iff_ae (mem_iff_le_heightProfile_ae_finTwo hM_closed hM_vol hM_mono)
  rw [hvol_eq]
  have hS_meas : MeasurableSet S_prod :=
    (measurableSet_lt measurable_const measurable_fst).inter
      ((measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_le measurable_snd (hm_g.comp measurable_fst)))
  rw [← setLIntegral_one, ← lintegral_indicator hS_meas, Measure.volume_eq_prod]
  have hae : AEMeasurable (S_prod.indicator (fun _ ↦ (1 : ℝ≥0∞))) (volume.prod volume) :=
    (measurable_const.indicator hS_meas).aemeasurable
  rw [lintegral_prod _ hae]
  have hsplit : (∫⁻ x : ℝ, ∫⁻ y : ℝ, S_prod.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, y)) =
      ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (heightProfile M x) := by
    rw [← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : 0 < x
    · have hy_ind : (fun y : ℝ ↦ S_prod.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, y)) =
          (Set.Ioc 0 (heightProfile M x)).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
        ext y
        simp only [S_prod, Set.indicator_apply, Set.mem_ofPred_eq, Set.mem_Ioc, hx, true_and]
      rw [Set.indicator_of_mem hx, hy_ind, lintegral_indicator measurableSet_Ioc,
        setLIntegral_const, one_mul, Real.volume_Ioc, sub_zero]
    · have hy_ind : (fun y : ℝ ↦ S_prod.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, y)) = fun _ ↦ 0 := by
        ext y; simp [S_prod, hx]
      rw [Set.indicator_of_notMem hx, hy_ind, lintegral_zero]
  exact hsplit

/-- The height profile of a closed finite-volume orthant-monotone set in `Fin 2 → ℝ` is
integrable on `(0, ∞)`. -/
lemma integrableOn_heightProfile_Ioi {M : Set (Fin 2 → ℝ)} (hM_closed : IsClosed M)
    (hM_vol : volume M ≠ ⊤) (hM_mono : IsOrthantMonotone M) :
    IntegrableOn (heightProfile M) (Set.Ioi 0) volume := by
  refine ⟨(measurable_heightProfile hM_vol hM_mono).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have heq : (fun x ↦ ‖heightProfile M x‖ₑ) =ᵐ[volume.restrict (Set.Ioi 0)]
      fun x ↦ ENNReal.ofReal (heightProfile M x) :=
    Filter.Eventually.of_forall fun x ↦ by
      dsimp only
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (heightProfile_nonneg hM_vol hM_mono x)]
  rw [lintegral_congr_ae heq, ← volume_two_eq_lintegral_heightProfile hM_closed hM_vol hM_mono]
  exact hM_vol.lt_top

/-- Real-valued area of a closed finite-volume orthant-monotone set `M ⊆ [0, ∞)^2` expressed as the
integral of its `heightProfile`. -/
theorem volume_real_two_eq_integral_heightProfile {M : Set (Fin 2 → ℝ)}
    (hM_closed : IsClosed M) (hM_vol : volume M ≠ ⊤) (hM_mono : IsOrthantMonotone M) :
    volume.real M = ∫ x in Set.Ioi (0 : ℝ), heightProfile M x := by
  have hvol := volume_two_eq_lintegral_heightProfile hM_closed hM_vol hM_mono
  rw [Measure.real, hvol, integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun x ↦ heightProfile_nonneg hM_vol hM_mono x)
    (measurable_heightProfile hM_vol hM_mono).aestronglyMeasurable]

private lemma measurable_comp_heightProfile {M : Set (Fin 2 → ℝ)} (hM_vol : volume M ≠ ⊤)
    (hM_mono : IsOrthantMonotone M) {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Set.Ici 0)) :
    Measurable fun x ↦ f (heightProfile M x) := by
  let fPos : ℝ → ℝ := fun y ↦ if y ∈ Set.Ici (0 : ℝ) then f y else 0
  have hmeas_fPos : Measurable fPos := by
    have h1 : Measurable ((Set.Ici (0 : ℝ)).domRestrict fPos) := by
      have heq : (Set.Ici (0 : ℝ)).domRestrict fPos = (Set.Ici (0 : ℝ)).domRestrict f := by
        ext ⟨y, hy⟩
        simp only [Set.domRestrict_apply, fPos]
        exact ite_eq_left_iff.mpr fun h ↦ absurd hy h
      rw [heq]
      exact hf_cont.domRestrict.measurable
    have h2 : Measurable ((Set.Ici (0 : ℝ))ᶜ.domRestrict fPos) := by
      have heq : (Set.Ici (0 : ℝ))ᶜ.domRestrict fPos = fun _ ↦ 0 := by
        ext ⟨y, hy⟩
        simp only [Set.domRestrict_apply, fPos]
        exact ite_eq_right_iff.mpr fun h ↦ absurd h hy
      rw [heq]
      exact measurable_const
    exact measurable_of_restrict_of_restrict_compl measurableSet_Ici h1 h2
  have heq : (fun x ↦ f (heightProfile M x)) = fun x ↦ fPos (heightProfile M x) := by
    ext x
    simp [fPos, heightProfile_nonneg hM_vol hM_mono x]
  rw [heq]
  exact hmeas_fPos.comp (measurable_heightProfile hM_vol hM_mono)

/-- Area of the coordinatewise image `f '' M` of a closed finite-volume orthant-monotone set in
`Fin 2 → ℝ`, expressed via `heightProfile M` and `deriv f`. -/
theorem volume_image_two_eq_lintegral {M : Set (Fin 2 → ℝ)} (hM_closed : IsClosed M)
    (hM_vol : volume M ≠ ⊤) (hM_mono : IsOrthantMonotone M)
    {f : ℝ → ℝ} (hf0 : f 0 = 0) (hf_cont : ContinuousOn f (Set.Ici 0))
    (hf_c1 : ContDiffOn ℝ 1 f (Set.Ioi 0)) (hf_mono : StrictMonoOn f (Set.Ici 0)) :
    volume ((fun p : Fin 2 → ℝ ↦ fun i ↦ f (p i)) '' M) =
      ∫⁻ x in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (deriv f x) * ENNReal.ofReal (f (heightProfile M x)) := by
  let S : Set (Fin 2 → ℝ) := (fun p : Fin 2 → ℝ ↦ fun i ↦ f (p i)) '' M
  let P_M : Set (ℝ × ℝ) := ⇑(MeasurableEquiv.piFinTwo fun _ : Fin 2 ↦ ℝ) '' M
  let P_S : Set (ℝ × ℝ) := ⇑(MeasurableEquiv.piFinTwo fun _ : Fin 2 ↦ ℝ) '' S
  have hP_S_eq : P_S = Prod.map f f '' P_M := by
    ext ⟨u, v⟩
    simp only [P_S, P_M, S, Set.mem_image, MeasurableEquiv.piFinTwo_apply]
    constructor
    · rintro ⟨w, ⟨p, hp, rfl⟩, hweq⟩
      refine ⟨(p 0, p 1), ⟨p, hp, rfl⟩, ?_⟩
      ext
      · exact congrArg Prod.fst hweq
      · exact congrArg Prod.snd hweq
    · rintro ⟨q, ⟨p, hp, hpeq⟩, hqeq⟩
      refine ⟨fun i ↦ f (p i), ⟨p, hp, rfl⟩, ?_⟩
      ext
      · calc (fun i ↦ f (p i)) 0 = f q.1 := congrArg f (congrArg Prod.fst hpeq)
          _ = u := congrArg Prod.fst hqeq
      · calc (fun i ↦ f (p i)) 1 = f q.2 := congrArg f (congrArg Prod.snd hpeq)
          _ = v := congrArg Prod.snd hqeq
  have hm_g := measurable_heightProfile hM_vol hM_mono
  let S_prod : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ p.2 ≤ heightProfile M p.1}
  let T_prod : Set (ℝ × ℝ) := Prod.map f f '' S_prod
  have hS_prod_meas : MeasurableSet S_prod :=
    (measurableSet_lt measurable_const measurable_fst).inter
      ((measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_le measurable_snd (hm_g.comp measurable_fst)))
  have hzero_x : volume ({q : ℝ × ℝ | q.1 = 0}) = 0 := by
    have heq : {q : ℝ × ℝ | q.1 = 0} = ({0} : Set ℝ) ×ˢ Set.univ := by ext ⟨u, v⟩; simp
    rw [heq, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
  have hzero_y : volume ({q : ℝ × ℝ | q.2 = 0}) = 0 := by
    have heq : {q : ℝ × ℝ | q.2 = 0} = Set.univ ×ˢ ({0} : Set ℝ) := by ext ⟨u, v⟩; simp
    rw [heq, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]
  have hae_xy : ∀ᵐ q : ℝ × ℝ ∂volume, q.1 ≠ 0 ∧ q.2 ≠ 0 :=
    (ae_iff.mpr (by simp [hzero_x])).and (ae_iff.mpr (by simp [hzero_y]))
  have hT_char : ∀ q : ℝ × ℝ, q ∈ T_prod ↔
      0 < q.1 ∧ 0 < q.2 ∧ ∃ x > 0, f x = q.1 ∧ q.2 ≤ f (heightProfile M x) := by
    rintro ⟨u, v⟩
    constructor
    · rintro ⟨⟨x, y⟩, ⟨hx_pos, hy_pos, hy_le⟩, hfeq⟩
      have hu_eq : f x = u := congrArg Prod.fst hfeq
      have hv_eq : f y = v := congrArg Prod.snd hfeq
      refine ⟨hu_eq ▸ (hf0 ▸ hf_mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx_pos.le) hx_pos),
        hv_eq ▸ (hf0 ▸ hf_mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hy_pos.le) hy_pos),
        x, hx_pos, hu_eq, hv_eq ▸ hf_mono.monotoneOn (mem_Ici.mpr hy_pos.le)
          (mem_Ici.mpr (heightProfile_nonneg hM_vol hM_mono x)) hy_le⟩
    · rintro ⟨-, hv_pos, x, hx_pos, rfl, hv_le⟩
      have hy_icc : v ∈ Set.Icc (f 0) (f (heightProfile M x)) := ⟨hf0.symm ▸ hv_pos.le, hv_le⟩
      obtain ⟨y, hy_mem, rfl⟩ := intermediate_value_Icc (heightProfile_nonneg hM_vol hM_mono x)
        (hf_cont.mono Icc_subset_Ici_self) hy_icc
      have hy_pos : 0 < y := lt_of_le_of_ne hy_mem.1 fun h ↦ hv_pos.ne' (by rw [← h, hf0])
      exact ⟨(x, y), ⟨hx_pos, hy_pos, hy_mem.2⟩, rfl⟩
  have hae_ps_t : ∀ᵐ q : ℝ × ℝ ∂volume, q ∈ P_S ↔ q ∈ T_prod := by
    rw [hP_S_eq]
    refine hae_xy.mono fun ⟨u, v⟩ ⟨hu0, hv0⟩ ↦ ?_
    rw [hT_char (u, v)]
    constructor
    · rintro ⟨⟨x, y⟩, ⟨p, hp, hpeq⟩, hfeq⟩
      have hx : p 0 = x := congrArg Prod.fst hpeq
      have hy : p 1 = y := congrArg Prod.snd hpeq
      have hu_eq : f x = u := congrArg Prod.fst hfeq
      have hv_eq : f y = v := congrArg Prod.snd hfeq
      have hx_nn : 0 ≤ x := hx ▸ hM_mono.nonneg hp 0
      have hy_nn : 0 ≤ y := hy ▸ hM_mono.nonneg hp 1
      have hx_pos : 0 < x := lt_of_le_of_ne hx_nn fun h ↦ hu0 (by rw [← hu_eq, ← h, hf0])
      have hy_pos : 0 < y := lt_of_le_of_ne hy_nn fun h ↦ hv0 (by rw [← hv_eq, ← h, hf0])
      have hu_pos : 0 < u :=
        hu_eq ▸ (hf0 ▸ hf_mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx_pos.le) hx_pos)
      have hv_pos : 0 < v :=
        hv_eq ▸ (hf0 ▸ hf_mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hy_pos.le) hy_pos)
      have hpeq' : ![x, y] = p := by
        ext i; fin_cases i <;> [exact hx.symm; exact hy.symm]
      have hy_le :=
        (mem_iff_le_heightProfile_of_pos hM_closed hM_vol hM_mono hx_pos hy_pos).mp (hpeq' ▸ hp)
      exact ⟨hu_pos, hv_pos, x, hx_pos, hu_eq,
        hv_eq ▸ hf_mono.monotoneOn (mem_Ici.mpr hy_pos.le)
          (mem_Ici.mpr (heightProfile_nonneg hM_vol hM_mono x)) hy_le⟩
    · rintro ⟨-, hv_pos, x, hx_pos, rfl, hv_le⟩
      have hy_icc : v ∈ Set.Icc (f 0) (f (heightProfile M x)) := ⟨hf0.symm ▸ hv_pos.le, hv_le⟩
      obtain ⟨y, hy_mem, rfl⟩ := intermediate_value_Icc (heightProfile_nonneg hM_vol hM_mono x)
        (hf_cont.mono Icc_subset_Ici_self) hy_icc
      have hy_pos : 0 < y := lt_of_le_of_ne hy_mem.1 fun h ↦ hv0 (by rw [← h, hf0])
      have hp_mem : ![x, y] ∈ M :=
        (mem_iff_le_heightProfile_of_pos hM_closed hM_vol hM_mono hx_pos hy_pos).mpr hy_mem.2
      exact ⟨(x, y), ⟨![x, y], hp_mem, rfl⟩, rfl⟩
  have hvol_S : volume S = volume T_prod := by
    rw [volume_piFinTwo_eq_prod S]
    exact measure_congr_iff_ae hae_ps_t
  rw [hvol_S]
  have hT_meas : MeasurableSet T_prod := by
    have hcont : ContinuousOn (Prod.map f f) S_prod := by
      have hf_sub : S_prod ⊆ Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ) :=
        fun p hp ↦ ⟨hp.1.le, hp.2.1.le⟩
      exact (hf_cont.prodMap hf_cont).mono hf_sub
    have hinj : InjOn (Prod.map f f) S_prod := by
      rintro ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ heq
      have hx : x₁ = x₂ := hf_mono.injOn (mem_Ici.mpr h₁.1.le) (mem_Ici.mpr h₂.1.le)
        (congrArg Prod.fst heq)
      have hy : y₁ = y₂ := hf_mono.injOn (mem_Ici.mpr h₁.2.1.le) (mem_Ici.mpr h₂.2.1.le)
        (congrArg Prod.snd heq)
      exact Prod.ext hx hy
    exact hS_prod_meas.image_of_continuousOn_injOn hcont hinj
  rw [← setLIntegral_one, ← lintegral_indicator hT_meas, Measure.volume_eq_prod]
  have hae_ind : AEMeasurable (T_prod.indicator (fun _ ↦ (1 : ℝ≥0∞))) (volume.prod volume) :=
    (measurable_const.indicator hT_meas).aemeasurable
  rw [lintegral_prod _ hae_ind]
  have himg_ioi : ∀ k : ℕ, f '' Set.Ioc (0 : ℝ) k = Set.Ioc (0 : ℝ) (f k) := fun k ↦ by
    ext u; constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hf0 ▸ hf_mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx.1.le) hx.1,
        hf_mono.monotoneOn (mem_Ici.mpr hx.1.le) (mem_Ici.mpr (Nat.cast_nonneg k)) hx.2⟩
    · intro hu
      obtain ⟨x, hx, rfl⟩ := intermediate_value_Icc (Nat.cast_nonneg k)
        (hf_cont.mono Icc_subset_Ici_self) ⟨hf0.symm ▸ hu.1.le, hu.2⟩
      exact ⟨x, ⟨lt_of_le_of_ne hx.1 fun h ↦ hu.1.ne' (by rw [← h, hf0]), hx.2⟩, rfl⟩
  let φ : ℝ → ℝ≥0∞ := fun u ↦ ∫⁻ v : ℝ, T_prod.indicator (fun _ ↦ (1 : ℝ≥0∞)) (u, v)
  have hφ_at : ∀ x : ℝ, 0 < x → φ (f x) = ENNReal.ofReal (f (heightProfile M x)) :=
    fun x hx ↦ by
      have hv_ind : (fun v : ℝ ↦ T_prod.indicator (fun _ ↦ (1 : ℝ≥0∞)) (f x, v)) =
          (Set.Ioc 0 (f (heightProfile M x))).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
        ext v
        have hiff : (f x, v) ∈ T_prod ↔ v ∈ Set.Ioc 0 (f (heightProfile M x)) := by
          rw [hT_char]
          constructor
          · rintro ⟨_, hv_pos, x', hx', hfx', hv_le⟩
            have hxx' : x' = x := hf_mono.injOn (mem_Ici.mpr hx'.le) (mem_Ici.mpr hx.le) hfx'
            exact ⟨hv_pos, hxx' ▸ hv_le⟩
          · rintro ⟨hv_pos, hv_le⟩
            exact ⟨hf0 ▸ hf_mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx.le) hx,
              hv_pos, x, hx, rfl, hv_le⟩
        by_cases hv : v ∈ Set.Ioc 0 (f (heightProfile M x))
        · rw [Set.indicator_of_mem (hiff.mpr hv), Set.indicator_of_mem hv]
        · rw [Set.indicator_of_notMem (mt hiff.mp hv), Set.indicator_of_notMem hv]
      dsimp only [φ]
      rw [hv_ind, lintegral_indicator measurableSet_Ioc, setLIntegral_const, one_mul,
        Real.volume_Ioc, sub_zero]
  have hsupp : ∀ u : ℝ, u ∉ f '' Set.Ioi (0 : ℝ) → φ u = 0 := fun u hu ↦ by
    have hv0 : (fun v : ℝ ↦ T_prod.indicator (fun _ ↦ (1 : ℝ≥0∞)) (u, v)) = fun _ ↦ 0 := by
      ext v
      have hnot : (u, v) ∉ T_prod := fun h ↦ by
        obtain ⟨_, _, x, hx_pos, rfl, _⟩ := (hT_char (u, v)).mp h
        exact hu ⟨x, hx_pos, rfl⟩
      rw [Set.indicator_of_notMem hnot]
    dsimp only [φ]
    rw [hv0, lintegral_zero]
  have hf_img_open : f '' Set.Ioi (0 : ℝ) = ⋃ k : ℕ, Set.Ioc (0 : ℝ) (f k) := by
    ext u; simp only [Set.mem_image, Set.mem_Ioi, Set.mem_iUnion, ← himg_ioi]
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨k, hk⟩ := exists_nat_ge x
      exact ⟨k, x, ⟨hx, hk⟩, rfl⟩
    · rintro ⟨k, x, hx, rfl⟩
      exact ⟨x, hx.1, rfl⟩
  have hmono_seq : Monotone fun k : ℕ ↦ (Set.Ioc (0 : ℝ) (f k)).indicator φ :=
    fun k₁ k₂ hk u ↦ by
      dsimp only
      by_cases h1 : u ∈ Set.Ioc (0 : ℝ) (f k₁)
      · have h2 : u ∈ Set.Ioc (0 : ℝ) (f k₂) :=
          ⟨h1.1, h1.2.trans (hf_mono.monotoneOn (mem_Ici.mpr (Nat.cast_nonneg k₁))
            (mem_Ici.mpr (Nat.cast_nonneg k₂)) (Nat.cast_le.mpr hk))⟩
        rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
      · rw [Set.indicator_of_notMem h1]; exact bot_le
  have hmeas_seq : ∀ k : ℕ, Measurable ((Set.Ioc (0 : ℝ) (f k)).indicator φ) := fun k ↦
    (Measurable.lintegral_prod_right' (measurable_const.indicator hT_meas)).indicator
      measurableSet_Ioc
  have hlim_φ : (fun u : ℝ ↦ ⨆ k : ℕ, (Set.Ioc (0 : ℝ) (f k)).indicator φ u) = φ := by
    ext u
    by_cases hu : u ∈ f '' Set.Ioi (0 : ℝ)
    · obtain ⟨k₀, hk₀⟩ := Set.mem_iUnion.mp (hf_img_open ▸ hu)
      refine le_antisymm (iSup_le fun k ↦ Set.indicator_le_self _ _ u) ?_
      exact (Set.indicator_of_mem hk₀ φ).ge.trans
        (le_iSup (fun k : ℕ ↦ (Set.Ioc (0 : ℝ) (f k)).indicator φ u) k₀)
    · have hzero : φ u = 0 := hsupp u hu
      have hsup0 : ∀ k : ℕ, (Set.Ioc (0 : ℝ) (f k)).indicator φ u = 0 := fun k ↦ by
        by_cases hk : u ∈ Set.Ioc (0 : ℝ) (f k)
        · rw [Set.indicator_of_mem hk, hzero]
        · rw [Set.indicator_of_notMem hk]
      simp [hsup0, hzero]
  have hLHS : (∫⁻ u : ℝ, φ u) =
      ⨆ k : ℕ, ∫⁻ u in Set.Ioc (0 : ℝ) (f k), φ u := by
    calc (∫⁻ u : ℝ, φ u)
        = ∫⁻ u : ℝ, ⨆ k : ℕ, (Set.Ioc (0 : ℝ) (f k)).indicator φ u :=
          lintegral_congr (congrFun hlim_φ.symm)
      _ = ⨆ k : ℕ, ∫⁻ u : ℝ, (Set.Ioc (0 : ℝ) (f k)).indicator φ u :=
          lintegral_iSup hmeas_seq hmono_seq
      _ = ⨆ k : ℕ, ∫⁻ u in Set.Ioc (0 : ℝ) (f k), φ u :=
          iSup_congr fun k ↦ lintegral_indicator measurableSet_Ioc φ
  let gPos : ℝ → ℝ := fun x ↦ if x ∈ Set.Ioi (0 : ℝ) then deriv f x else 0
  let ψ : ℝ → ℝ≥0∞ :=
    fun x ↦ ENNReal.ofReal (gPos x) * ENNReal.ofReal (f (heightProfile M x))
  have hmeas_gPos : Measurable gPos := by
    have hd_cont : ContinuousOn (deriv f) (Set.Ioi 0) :=
      hf_c1.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl
    have h1 : Measurable ((Set.Ioi (0 : ℝ)).domRestrict gPos) := by
      have heq :
          (Set.Ioi (0 : ℝ)).domRestrict gPos = (Set.Ioi (0 : ℝ)).domRestrict (deriv f) := by
        ext ⟨x, hx⟩
        simp only [Set.domRestrict_apply, gPos]
        exact ite_eq_left_iff.mpr fun h ↦ absurd hx h
      rw [heq]
      exact hd_cont.domRestrict.measurable
    have h2 : Measurable ((Set.Ioi (0 : ℝ))ᶜ.domRestrict gPos) := by
      have heq : (Set.Ioi (0 : ℝ))ᶜ.domRestrict gPos = fun _ ↦ 0 := by
        ext ⟨x, hx⟩
        simp only [Set.domRestrict_apply, gPos]
        exact ite_eq_right_iff.mpr fun h ↦ absurd h hx
      rw [heq]
      exact measurable_const
    exact measurable_of_restrict_of_restrict_compl measurableSet_Ioi h1 h2
  have hmeas_ψ : Measurable ψ :=
    (ENNReal.measurable_ofReal.comp hmeas_gPos).mul
      (ENNReal.measurable_ofReal.comp (measurable_comp_heightProfile hM_vol hM_mono hf_cont))
  have hψ_congr : ∀ k : ℕ, (∫⁻ x in Set.Ioc (0 : ℝ) k,
        ENNReal.ofReal (deriv f x) * ENNReal.ofReal (f (heightProfile M x))) =
      ∫⁻ x in Set.Ioc (0 : ℝ) k, ψ x := fun k ↦
    setLIntegral_congr_fun measurableSet_Ioc fun x hx ↦ by
      simp [ψ, gPos, hx.1]
  have hψ_congr_ioi : (∫⁻ x in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (deriv f x) * ENNReal.ofReal (f (heightProfile M x))) =
      ∫⁻ x in Set.Ioi (0 : ℝ), ψ x :=
    setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by
      simp [ψ, gPos, show 0 < x from hx]
  have hRHS : (∫⁻ x in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (deriv f x) * ENNReal.ofReal (f (heightProfile M x))) =
      ⨆ k : ℕ, ∫⁻ x in Set.Ioc (0 : ℝ) k,
        ENNReal.ofReal (deriv f x) * ENNReal.ofReal (f (heightProfile M x)) := by
    rw [hψ_congr_ioi, ← lintegral_indicator measurableSet_Ioi]
    have hlim_ψ : (fun x : ℝ ↦ ⨆ k : ℕ, (Set.Ioc (0 : ℝ) (k : ℝ)).indicator ψ x) =
        (Set.Ioi (0 : ℝ)).indicator ψ := by
      ext x
      by_cases hx : 0 < x
      · obtain ⟨k₀, hk₀⟩ := exists_nat_ge x
        rw [Set.indicator_of_mem hx]
        have hmem : x ∈ Set.Ioc (0 : ℝ) (k₀ : ℝ) := ⟨hx, hk₀⟩
        exact le_antisymm (iSup_le fun k ↦ Set.indicator_le_self _ _ x)
          ((Set.indicator_of_mem hmem ψ).ge.trans
            (le_iSup (fun k : ℕ ↦ (Set.Ioc (0 : ℝ) (k : ℝ)).indicator ψ x) k₀))
      · rw [Set.indicator_of_notMem hx]
        have h0 : ∀ k : ℕ, (Set.Ioc (0 : ℝ) (k : ℝ)).indicator ψ x = 0 := fun k ↦
          Set.indicator_of_notMem (fun (h : x ∈ Set.Ioc 0 (k : ℝ)) ↦ hx h.1) ψ
        simp [h0]
    have hmono_ψ : Monotone fun k : ℕ ↦ (Set.Ioc (0 : ℝ) (k : ℝ)).indicator ψ :=
      fun k₁ k₂ hk x ↦ by
        dsimp only
        by_cases h1 : x ∈ Set.Ioc (0 : ℝ) (k₁ : ℝ)
        · have h2 : x ∈ Set.Ioc (0 : ℝ) (k₂ : ℝ) := ⟨h1.1, h1.2.trans (Nat.cast_le.mpr hk)⟩
          rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
        · rw [Set.indicator_of_notMem h1]; exact bot_le
    calc (∫⁻ x : ℝ, (Set.Ioi (0 : ℝ)).indicator ψ x)
        = ∫⁻ x : ℝ, ⨆ k : ℕ, (Set.Ioc (0 : ℝ) (k : ℝ)).indicator ψ x :=
          lintegral_congr (congrFun hlim_ψ.symm)
      _ = ⨆ k : ℕ, ∫⁻ x : ℝ, (Set.Ioc (0 : ℝ) (k : ℝ)).indicator ψ x :=
          lintegral_iSup (fun k ↦ hmeas_ψ.indicator measurableSet_Ioc) hmono_ψ
      _ = ⨆ k : ℕ, ∫⁻ x in Set.Ioc (0 : ℝ) (k : ℝ), ψ x :=
          iSup_congr fun k ↦ lintegral_indicator measurableSet_Ioc ψ
      _ = ⨆ k : ℕ, ∫⁻ x in Set.Ioc (0 : ℝ) (k : ℝ),
            ENNReal.ofReal (deriv f x) * ENNReal.ofReal (f (heightProfile M x)) :=
          iSup_congr fun k ↦ (hψ_congr k).symm
  rw [hLHS, hRHS]
  refine iSup_congr fun k ↦ ?_
  have hsub_eq : ∫⁻ x in Set.Ioc (0 : ℝ) k,
        ENNReal.ofReal (deriv f x) * ENNReal.ofReal (f (heightProfile M x)) =
      ∫⁻ x in Set.Ioc (0 : ℝ) k, ENNReal.ofReal (deriv f x) * φ (f x) := by
    refine setLIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
    rw [hφ_at x hx.1]
  rw [hsub_eq, lintegral_Ioc_deriv_mul_eq hf_cont hf_c1 hf_mono le_rfl (Nat.cast_nonneg k), hf0]

/-- Integrability on `(0, ∞)` and real-valued area formula for the coordinatewise image `f '' M`
of a closed finite-volume orthant-monotone set in `Fin 2 → ℝ`, when the image has finite Lebesgue
measure. -/
theorem volume_image_two_real_eq_integral {M : Set (Fin 2 → ℝ)} (hM_closed : IsClosed M)
    (hM_vol : volume M ≠ ⊤) (hM_mono : IsOrthantMonotone M)
    {f : ℝ → ℝ} (hf0 : f 0 = 0) (hf_cont : ContinuousOn f (Set.Ici 0))
    (hf_c1 : ContDiffOn ℝ 1 f (Set.Ioi 0)) (hf_mono : StrictMonoOn f (Set.Ici 0))
    (h_fin : volume ((fun p : Fin 2 → ℝ ↦ fun i ↦ f (p i)) '' M) ≠ ⊤) :
    IntegrableOn (fun x ↦ deriv f x * f (heightProfile M x)) (Set.Ioi 0) volume ∧
      volume.real ((fun p : Fin 2 → ℝ ↦ fun i ↦ f (p i)) '' M) =
        ∫ x in Set.Ioi (0 : ℝ), deriv f x * f (heightProfile M x) := by
  have hd_meas : AEStronglyMeasurable (deriv f) (volume.restrict (Set.Ioi 0)) :=
    (hf_c1.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl).aestronglyMeasurable measurableSet_Ioi
  have hf_comp_meas : AEStronglyMeasurable (fun x ↦ f (heightProfile M x))
      (volume.restrict (Set.Ioi 0)) :=
    (measurable_comp_heightProfile hM_vol hM_mono hf_cont).aestronglyMeasurable
  have hF_meas : AEStronglyMeasurable (fun x ↦ deriv f x * f (heightProfile M x))
      (volume.restrict (Set.Ioi 0)) := hd_meas.mul hf_comp_meas
  have hF_nonneg : ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ deriv f x * f (heightProfile M x) := fun x hx ↦ by
    have hd : 0 ≤ deriv f x := deriv_nonneg_of_strictMonoOn hf_mono hx
    have hf_val : 0 ≤ f (heightProfile M x) := hf0 ▸ hf_mono.monotoneOn
      (mem_Ici.mpr le_rfl) (mem_Ici.mpr (heightProfile_nonneg hM_vol hM_mono x))
      (heightProfile_nonneg hM_vol hM_mono x)
    exact mul_nonneg hd hf_val
  have hlin_eq :
      (∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (deriv f x * f (heightProfile M x))) =
        ∫⁻ x in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (deriv f x) * ENNReal.ofReal (f (heightProfile M x)) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    exact ENNReal.ofReal_mul (deriv_nonneg_of_strictMonoOn hf_mono hx)
  have hvol_eq :=
    volume_image_two_eq_lintegral hM_closed hM_vol hM_mono hf0 hf_cont hf_c1 hf_mono
  have hint : IntegrableOn (fun x ↦ deriv f x * f (heightProfile M x)) (Set.Ioi 0) volume := by
    refine ⟨hF_meas, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have heq : (fun x ↦ ‖deriv f x * f (heightProfile M x)‖ₑ) =ᵐ[volume.restrict (Set.Ioi 0)]
        fun x ↦ ENNReal.ofReal (deriv f x * f (heightProfile M x)) := by
      refine ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ ?_
      dsimp only
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hF_nonneg x hx)]
    rw [lintegral_congr_ae heq, hlin_eq, ← hvol_eq]
    exact h_fin.lt_top
  refine ⟨hint, ?_⟩
  have hnonneg_ae :
      0 ≤ᵐ[volume.restrict (Set.Ioi 0)] fun x ↦ deriv f x * f (heightProfile M x) :=
    ae_restrict_of_forall_mem measurableSet_Ioi hF_nonneg
  rw [Measure.real, hvol_eq, ← hlin_eq, integral_eq_lintegral_of_nonneg_ae hnonneg_ae hF_meas]

/-- If `M ⊆ orthantBox ![X, Y]` and `X < x`, then `heightProfile M x = 0`. -/
theorem heightProfile_eq_zero_of_lt {M : Set (Fin 2 → ℝ)} {X Y x : ℝ}
    (hM_sub : M ⊆ orthantBox ![X, Y]) (hx : X < x) :
    heightProfile M x = 0 := by
  refine heightProfile_of_not fun ⟨_, y, _, hyM⟩ ↦ ?_
  have hxle : x ≤ X := (mem_orthantBox.mp (hM_sub hyM) 0).2
  exact hx.not_ge hxle

/-- If `M ⊆ orthantBox ![X, Y]` and `0 ≤ Y`, then `heightProfile M x ≤ Y` for every `x : ℝ`. -/
theorem heightProfile_le_of_subset_orthantBox {M : Set (Fin 2 → ℝ)} {X Y : ℝ}
    (hM_sub : M ⊆ orthantBox ![X, Y]) (hY : 0 ≤ Y) (x : ℝ) :
    heightProfile M x ≤ Y := by
  by_cases hx : 0 ≤ x ∧ ∃ y ≥ 0, ![x, y] ∈ M
  · rw [heightProfile_of_mem hx]
    refine csSup_le hx.2 ?_
    rintro y ⟨_, hyM⟩
    exact (mem_orthantBox.mp (hM_sub hyM) 1).2
  · rw [heightProfile_of_not hx]
    exact hY

/-- For a closed finite-volume orthant-monotone set `M : Set (Fin 2 → ℝ)` and `0 < x`, the
rectangle area `x * heightProfile M x` is bounded above by `volume.real M`. -/
theorem mul_heightProfile_le_volume_real {M : Set (Fin 2 → ℝ)} (hM_closed : IsClosed M)
    (hM_vol : volume M ≠ ⊤) (hM_mono : IsOrthantMonotone M) {x : ℝ} (hx : 0 < x) :
    x * heightProfile M x ≤ volume.real M := by
  rcases eq_or_lt_of_le (heightProfile_nonneg hM_vol hM_mono x) with hy0 | hy_pos
  · rw [← hy0, mul_zero]
    exact MeasureTheory.measureReal_nonneg
  · have hxy : ![x, heightProfile M x] ∈ M :=
      (mem_iff_le_heightProfile_of_pos hM_closed hM_vol hM_mono hx hy_pos).mpr le_rfl
    have hbox : orthantBox ![x, heightProfile M x] ⊆ M := fun p hp ↦
      hM_mono.down hxy (fun i ↦ (mem_orthantBox.mp hp i).1)
        (fun i ↦ (mem_orthantBox.mp hp i).2)
    have hle : volume (orthantBox ![x, heightProfile M x]) ≤ volume M := measure_mono hbox
    have hreal : volume.real (orthantBox ![x, heightProfile M x]) ≤ volume.real M :=
      ENNReal.toReal_mono hM_vol hle
    have hb : ∀ i : Fin 2, 0 ≤ ![x, heightProfile M x] i :=
      Fin.forall_fin_two.mpr ⟨hx.le, hy_pos.le⟩
    rw [Measure.real, volume_orthantBox hb, Fin.prod_univ_two] at hreal
    simpa [ENNReal.toReal_ofReal (mul_nonneg hx.le hy_pos.le)] using hreal

end TwoDim

end Papers.arxiv_1009_2375
