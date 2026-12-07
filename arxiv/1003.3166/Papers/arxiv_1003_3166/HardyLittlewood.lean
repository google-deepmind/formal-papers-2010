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

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_1003_3166.Supermodularity

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Function.SchwarzRearrangement
import TauCeti.MeasureTheory.Integral.LayerCake
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Necessity of Supermodularity for the Generalized Hardy--Littlewood Inequality

This module formalizes Proposition 3.1 and Remark 1 from Hichem Hajaiej's paper on the necessity
of supermodularity for the generalized Hardy--Littlewood rearrangement inequality
(`arXiv:1003.3166v1`), formalized under standard Lean axioms.

## Main declarations

* `prop_3_1`: necessity of `IsSupermodularOrthant F` for the generalized Hardy--Littlewood
  rearrangement inequality on `EuclideanSpace ℝ (Fin n)` (`0 < n`), assuming
  `VanishesOnHyperplanes F`. Measurability of `F` is omitted because the test-function proof
  evaluates `F` only on finite-measure step functions.
* `remark_1`: necessity of `IsStrictlySupermodularOrthant F` for pairwise superlevel-set
  equimeasurability in cases of equality of the generalized Hardy--Littlewood inequality when
  `F 0 = 0`.
* `remark_1_of_vanishesOnHyperplanes`: specialization of the Remark 1 argument under
  `VanishesOnHyperplanes F`, yielding strict supermodularity off the coordinate hyperplanes
  (`∀ l, l ≠ i → l ≠ j → 0 < y l`). For `m ≥ 3` and `VanishesOnHyperplanes F`, strict
  supermodularity cannot hold on coordinate hyperplanes where all four difference vertices vanish.
* `remark_1_fin2`: bivariate (`m = 2`) specialization of `remark_1_of_vanishesOnHyperplanes`
  yielding `IsStrictlySupermodularOrthant F` on the full nonnegative orthant.
* `exists_prop_3_1_witness`: non-vacuity witness showing that `n = 1`, `m = 2`,
  `F (y : Fin 2 → ℝ) := y 0 * y 1` satisfies all hypotheses of `prop_3_1` via
  `TauCeti.lintegral_mul_le_lintegral_schwarzRearrangement_mul` and yields
  `IsSupermodularOrthant F` from `prop_3_1`.
* `exists_remark_1_witness`: joint non-vacuity witness showing that `n = 1`, `m = 2`,
  `F (y : Fin 2 → ℝ) := y 0 * y 1` simultaneously satisfies all hypotheses of `remark_1` and
  `remark_1_fin2` (using `TauCeti.lintegral_mul_eq_lintegral_lintegral_measure_inter` and
  right-continuity of superlevel measures) and yields `IsStrictlySupermodularOrthant F`.

## Source correspondence

* Proposition 3.1 (`main.tex:259-271`): `prop_3_1`.
* Remark 1 (`main.tex:317-324`): `remark_1`, `remark_1_of_vanishesOnHyperplanes`, `remark_1_fin2`.
-/

public section

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal

namespace Papers.arxiv_1003_3166

/-! ### Two-Step Test Tuple Construction -/

private lemma vanishesAtInfinity_two_indicator {n : ℕ}
    {A B : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hA_fin : volume A ≠ ⊤) (hB_fin : volume B ≠ ⊤) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    VanishesAtInfinity (fun x ↦ A.indicator (fun _ ↦ a) x + B.indicator (fun _ ↦ b) x) := by
  refine ⟨(measurable_const.indicator hA).add (measurable_const.indicator hB),
    fun x ↦ add_nonneg (indicator_nonneg (fun _ _ ↦ ha) x) (indicator_nonneg (fun _ _ ↦ hb) x),
    fun t ht ↦ ?_⟩
  have hsub : {x | t < A.indicator (fun _ ↦ a) x + B.indicator (fun _ ↦ b) x} ⊆ A ∪ B := by
    intro x hx
    by_contra hxAB
    have hxA : x ∉ A := fun h ↦ hxAB (Or.inl h)
    have hxB : x ∉ B := fun h ↦ hxAB (Or.inr h)
    simp only [mem_ofPred_eq, indicator_of_notMem hxA, indicator_of_notMem hxB, add_zero] at hx
    exact ht.not_ge hx.le
  have hAB_fin : volume (A ∪ B) < ⊤ :=
    (measure_union_le A B).trans_lt (ENNReal.add_lt_top.2 ⟨hA_fin.lt_top, hB_fin.lt_top⟩)
  exact ((measure_mono hsub).trans_lt hAB_fin).ne

private lemma integrable_two_indicator {n : ℕ}
    {A B : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hA_fin : volume A ≠ ⊤) (hB_fin : volume B ≠ ⊤) (c₁ c₂ : ℝ) :
    Integrable (fun x ↦ A.indicator (fun _ ↦ c₁) x + B.indicator (fun _ ↦ c₂) x) :=
  ((integrable_indicator_iff hA).2 (integrableOn_const hA_fin)).add
    ((integrable_indicator_iff hB).2 (integrableOn_const hB_fin))

private lemma integral_two_indicator {n : ℕ}
    {A B : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hA_fin : volume A ≠ ⊤) (hB_fin : volume B ≠ ⊤) (c₁ c₂ : ℝ) :
    (∫ x, A.indicator (fun _ ↦ c₁) x + B.indicator (fun _ ↦ c₂) x) =
      (volume A).toReal * c₁ + (volume B).toReal * c₂ := by
  have hi₁ : Integrable (fun x ↦ A.indicator (fun _ ↦ c₁) x) :=
    (integrable_indicator_iff hA).2 (integrableOn_const hA_fin)
  have hi₂ : Integrable (fun x ↦ B.indicator (fun _ ↦ c₂) x) :=
    (integrable_indicator_iff hB).2 (integrableOn_const hB_fin)
  rw [integral_add hi₁ hi₂, integral_indicator_const c₁ hA, integral_indicator_const c₂ hB,
    smul_eq_mul, smul_eq_mul, measureReal_def, measureReal_def]

private def twoStepTuple {n m : ℕ}
    (E₁ E₂ : Set (EuclideanSpace ℝ (Fin n))) (i j : Fin m)
    (y : Fin m → ℝ) (h k : ℝ) :
    Fin m → EuclideanSpace ℝ (Fin n) → ℝ :=
  fun l ↦
    if l = i then fun x ↦ E₁.indicator (fun _ ↦ y i) x + E₂.indicator (fun _ ↦ y i + h) x
    else if l = j then fun x ↦ E₂.indicator (fun _ ↦ y j) x + E₁.indicator (fun _ ↦ y j + k) x
    else (E₁ ∪ E₂).indicator (fun _ ↦ y l)

private lemma twoStepTuple_vanishesAtInfinity {n m : ℕ}
    {E₁ E₂ : Set (EuclideanSpace ℝ (Fin n))} (hE₁ : MeasurableSet E₁) (hE₂ : MeasurableSet E₂)
    (hfin₁ : volume E₁ ≠ ⊤) (hfin₂ : volume E₂ ≠ ⊤)
    (i j : Fin m) {y : Fin m → ℝ} (hy : y ∈ nonnegOrthant m)
    {h k : ℝ} (hh : 0 ≤ h) (hk : 0 ≤ k) (l : Fin m) :
    VanishesAtInfinity (twoStepTuple E₁ E₂ i j y h k l) := by
  dsimp only [twoStepTuple]
  split_ifs with hli hlj
  · exact vanishesAtInfinity_two_indicator hE₁ hE₂ hfin₁ hfin₂ (hy i) (add_nonneg (hy i) hh)
  · exact vanishesAtInfinity_two_indicator hE₂ hE₁ hfin₂ hfin₁ (hy j) (add_nonneg (hy j) hk)
  · have hU_fin : volume (E₁ ∪ E₂) ≠ ⊤ :=
      ((measure_union_le E₁ E₂).trans_lt
        (ENNReal.add_lt_top.2 ⟨hfin₁.lt_top, hfin₂.lt_top⟩)).ne
    exact VanishesAtInfinity.indicator_of_measure_ne_top (hE₁.union hE₂) hU_fin (hy l)

private lemma twoStepTuple_comp_eq {n m : ℕ} {F : (Fin m → ℝ) → ℝ}
    (hF0 : F 0 = 0) {E₁ E₂ : Set (EuclideanSpace ℝ (Fin n))}
    (hdisj : Disjoint E₁ E₂) {i j : Fin m} (hij : i ≠ j)
    (y : Fin m → ℝ) (h k : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    F (fun l ↦ twoStepTuple E₁ E₂ i j y h k l x) =
      E₁.indicator (fun _ ↦ F (y + k • Pi.single j 1)) x +
        E₂.indicator (fun _ ↦ F (y + h • Pi.single i 1)) x := by
  by_cases hx₁ : x ∈ E₁
  · have hx₂ : x ∉ E₂ := hdisj.notMem_of_mem_left hx₁
    have hxU : x ∈ E₁ ∪ E₂ := Or.inl hx₁
    have hvec : (fun l ↦ twoStepTuple E₁ E₂ i j y h k l x) = y + k • Pi.single j 1 := by
      ext l
      dsimp only [twoStepTuple]
      split_ifs with hli hlj
      · subst hli
        simp [hx₁, hx₂, hij]
      · subst hlj
        simp [hx₁, hx₂]
      · simp [hxU, hlj]
    rw [hvec, indicator_of_mem hx₁, indicator_of_notMem hx₂, add_zero]
  · by_cases hx₂ : x ∈ E₂
    · have hxU : x ∈ E₁ ∪ E₂ := Or.inr hx₂
      have hvec : (fun l ↦ twoStepTuple E₁ E₂ i j y h k l x) = y + h • Pi.single i 1 := by
        ext l
        dsimp only [twoStepTuple]
        split_ifs with hli hlj
        · subst hli
          simp [hx₁, hx₂]
        · subst hlj
          simp [hx₁, hx₂, hij.symm]
        · simp [hxU, hli]
      rw [hvec, indicator_of_notMem hx₁, indicator_of_mem hx₂, zero_add]
    · have hxU : x ∉ E₁ ∪ E₂ := fun hmem ↦ hmem.elim hx₁ hx₂
      have hvec : (fun l ↦ twoStepTuple E₁ E₂ i j y h k l x) = 0 := by
        ext l
        dsimp only [twoStepTuple]
        split_ifs <;> simp [hx₁, hx₂, hxU]
      rw [hvec, hF0, indicator_of_notMem hx₁, indicator_of_notMem hx₂, add_zero]

private lemma schwarzRearrReal_twoStepTuple_apply_i {n m : ℕ} (hn : 0 < n)
    {E₁ E₂ : Set (EuclideanSpace ℝ (Fin n))}
    (hE₂ : MeasurableSet E₂) (hdisj : Disjoint E₁ E₂) (heq : volume E₁ = volume E₂)
    (i j : Fin m) {y : Fin m → ℝ} (hy : y ∈ nonnegOrthant m) (h k : ℝ) (hh : 0 < h)
    {r r' : ℝ} (hr' : r ≤ r')
    (hvol₁ : volume (ball (0 : EuclideanSpace ℝ (Fin n)) r) = volume E₁)
    (hvol₂ : volume (ball (0 : EuclideanSpace ℝ (Fin n)) r') = volume E₁ + volume E₂) :
    schwarzRearrReal (twoStepTuple E₁ E₂ i j y h k i) =
      fun x ↦ (ball (0 : EuclideanSpace ℝ (Fin n)) r).indicator (fun _ ↦ y i + h) x +
        (ball (0 : EuclideanSpace ℝ (Fin n)) r' \
          ball (0 : EuclideanSpace ℝ (Fin n)) r).indicator (fun _ ↦ y i) x := by
  have hu : twoStepTuple E₁ E₂ i j y h k i =
      fun x ↦ E₁.indicator (fun _ ↦ y i) x + E₂.indicator (fun _ ↦ y i + h) x := by
    ext x
    simp [twoStepTuple]
  rw [hu]
  exact schwarzRearrReal_twoStep_eq hn hE₂ hdisj heq (hy i) (lt_add_of_pos_right (y i) hh)
    hr' hvol₁ hvol₂

private lemma schwarzRearrReal_twoStepTuple_apply_j {n m : ℕ} (hn : 0 < n)
    {E₁ E₂ : Set (EuclideanSpace ℝ (Fin n))} (hE₁ : MeasurableSet E₁)
    (hdisj : Disjoint E₁ E₂) (heq : volume E₁ = volume E₂)
    (i j : Fin m) (hij : i ≠ j) {y : Fin m → ℝ} (hy : y ∈ nonnegOrthant m)
    (h k : ℝ) (hk : 0 < k) {r r' : ℝ} (hr' : r ≤ r')
    (hvol₁ : volume (ball (0 : EuclideanSpace ℝ (Fin n)) r) = volume E₁)
    (hvol₂ : volume (ball (0 : EuclideanSpace ℝ (Fin n)) r') = volume E₁ + volume E₂) :
    schwarzRearrReal (twoStepTuple E₁ E₂ i j y h k j) =
      fun x ↦ (ball (0 : EuclideanSpace ℝ (Fin n)) r).indicator (fun _ ↦ y j + k) x +
        (ball (0 : EuclideanSpace ℝ (Fin n)) r' \
          ball (0 : EuclideanSpace ℝ (Fin n)) r).indicator (fun _ ↦ y j) x := by
  have hu : twoStepTuple E₁ E₂ i j y h k j =
      fun x ↦ E₂.indicator (fun _ ↦ y j) x + E₁.indicator (fun _ ↦ y j + k) x := by
    ext x
    simp [twoStepTuple, hij.symm]
  rw [hu]
  exact schwarzRearrReal_twoStep_eq hn hE₁ hdisj.symm heq.symm
    (hy j) (lt_add_of_pos_right (y j) hk) hr' (hvol₁.trans heq)
    (hvol₂.trans (add_comm _ _))

private lemma schwarzRearrReal_twoStepTuple_comp_eq {n m : ℕ} (hn : 0 < n)
    {F : (Fin m → ℝ) → ℝ} (hF0 : F 0 = 0)
    {E₁ E₂ : Set (EuclideanSpace ℝ (Fin n))} (hE₁ : MeasurableSet E₁) (hE₂ : MeasurableSet E₂)
    (hdisj : Disjoint E₁ E₂) (heq : volume E₁ = volume E₂)
    {i j : Fin m} (hij : i ≠ j) {y : Fin m → ℝ} (hy : y ∈ nonnegOrthant m)
    {h k : ℝ} (hh : 0 < h) (hk : 0 < k) {r r' : ℝ} (hr' : r ≤ r')
    (hvol₁ : volume (ball (0 : EuclideanSpace ℝ (Fin n)) r) = volume E₁)
    (hvol₂ : volume (ball (0 : EuclideanSpace ℝ (Fin n)) r') = volume E₁ + volume E₂)
    (x : EuclideanSpace ℝ (Fin n)) :
    F (fun l ↦ schwarzRearrReal (twoStepTuple E₁ E₂ i j y h k l) x) =
      (ball (0 : EuclideanSpace ℝ (Fin n)) r).indicator
        (fun _ ↦ F (y + h • Pi.single i 1 + k • Pi.single j 1)) x +
      (ball (0 : EuclideanSpace ℝ (Fin n)) r' \
        ball (0 : EuclideanSpace ℝ (Fin n)) r).indicator (fun _ ↦ F y) x := by
  let B₁ := ball (0 : EuclideanSpace ℝ (Fin n)) r
  let B₂ := ball (0 : EuclideanSpace ℝ (Fin n)) r' \ B₁
  have hsi := schwarzRearrReal_twoStepTuple_apply_i hn hE₂ hdisj heq i j hy h k hh hr'
    hvol₁ hvol₂
  have hsj := schwarzRearrReal_twoStepTuple_apply_j hn hE₁ hdisj heq i j hij hy h k hk
    hr' hvol₁ hvol₂
  have hsl : ∀ l : Fin m, l ≠ i → l ≠ j →
      schwarzRearrReal (twoStepTuple E₁ E₂ i j y h k l) =
        (ball (0 : EuclideanSpace ℝ (Fin n)) r').indicator (fun _ ↦ y l) := by
    intro l hli hlj
    have hu : twoStepTuple E₁ E₂ i j y h k l = (E₁ ∪ E₂).indicator (fun _ ↦ y l) := by
      ext z
      simp [twoStepTuple, hli, hlj]
    have hU_vol : volume (ball (0 : EuclideanSpace ℝ (Fin n)) r') = volume (E₁ ∪ E₂) := by
      rw [measure_union hdisj hE₂, hvol₂]
    rw [hu]
    exact schwarzRearrReal_indicator_eq_ball (hy l) hU_vol
  have hB₁_sub : B₁ ⊆ ball (0 : EuclideanSpace ℝ (Fin n)) r' := ball_subset_ball hr'
  by_cases hx₁ : x ∈ B₁
  · have hx₂ : x ∉ B₂ := fun hmem ↦ hmem.2 hx₁
    have hxr' : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r' := hB₁_sub hx₁
    have hvec : (fun l ↦ schwarzRearrReal (twoStepTuple E₁ E₂ i j y h k l) x) =
        y + h • Pi.single i 1 + k • Pi.single j 1 := by
      ext l
      by_cases hli : l = i
      · subst hli
        rw [hsi]
        simp [B₁, B₂, hx₁, hx₂, hij]
      · by_cases hlj : l = j
        · subst hlj
          rw [hsj]
          simp [B₁, B₂, hx₁, hx₂, hij.symm]
        · rw [hsl l hli hlj]
          simp [hxr', hli, hlj]
    rw [hvec, indicator_of_mem hx₁, indicator_of_notMem hx₂, add_zero]
  · by_cases hx₂ : x ∈ B₂
    · have hxr' : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r' := hx₂.1
      have hvec : (fun l ↦ schwarzRearrReal (twoStepTuple E₁ E₂ i j y h k l) x) = y := by
        ext l
        by_cases hli : l = i
        · subst hli
          rw [hsi]
          simp [B₁, B₂, hx₁, hx₂]
        · by_cases hlj : l = j
          · subst hlj
            rw [hsj]
            simp [B₁, B₂, hx₁, hx₂]
          · rw [hsl l hli hlj]
            simp [hxr']
      rw [hvec, indicator_of_notMem hx₁, indicator_of_mem hx₂, zero_add]
    · have hxr' : x ∉ ball (0 : EuclideanSpace ℝ (Fin n)) r' := fun hmem ↦ hx₂ ⟨hmem, hx₁⟩
      have hvec : (fun l ↦ schwarzRearrReal (twoStepTuple E₁ E₂ i j y h k l) x) = 0 := by
        ext l
        by_cases hli : l = i
        · subst hli
          rw [hsi]
          simp [B₁, B₂, hx₁, hx₂]
        · by_cases hlj : l = j
          · subst hlj
            rw [hsj]
            simp [B₁, B₂, hx₁, hx₂]
          · rw [hsl l hli hlj]
            simp [hxr']
      rw [hvec, hF0, indicator_of_notMem hx₁, indicator_of_notMem hx₂, add_zero]

private lemma twoStepTuple_config {n m : ℕ} (hn : 0 < n) {F : (Fin m → ℝ) → ℝ}
    (hF0 : F 0 = 0) {i j : Fin m} (hij : i ≠ j) {y : Fin m → ℝ}
    (hy : y ∈ nonnegOrthant m) {h k : ℝ} (hh : 0 < h) (hk : 0 < k) :
    ∃ (E₁ E₂ : Set (EuclideanSpace ℝ (Fin n))) (u : Fin m → EuclideanSpace ℝ (Fin n) → ℝ),
      Disjoint E₁ E₂ ∧ volume E₁ = volume E₂ ∧ 0 < volume E₁ ∧ volume E₁ ≠ ⊤ ∧
      (∀ l, VanishesAtInfinity (u l)) ∧
      Integrable (fun x ↦ F (fun l ↦ u l x)) ∧
      Integrable (fun x ↦ F (fun l ↦ schwarzRearrReal (u l) x)) ∧
      (∫ x, F (fun l ↦ u l x)) =
        (volume E₁).toReal * (F (y + k • Pi.single j 1) + F (y + h • Pi.single i 1)) ∧
      (∫ x, F (fun l ↦ schwarzRearrReal (u l) x)) =
        (volume E₁).toReal * (F (y + h • Pi.single i 1 + k • Pi.single j 1) + F y) ∧
      {x | y i < u i x} = E₂ ∧ {x | y j < u j x} = E₁ ∧
      (∀ l : Fin m, l ≠ i → l ≠ j → ∀ x, (u i x ≠ 0 ∨ u j x ≠ 0) → u l x = y l) := by
  obtain ⟨E₁, E₂, hE₁, hE₂, hdisj, heq, hpos, hfin⟩ := exists_disjoint_balls_equal_pos_volume hn
  have hfin₂ : volume E₂ ≠ ⊤ := heq ▸ hfin
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin n)) := ⟨⟨0, EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ),
    fun h ↦ by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v ⟨0, hn⟩) h
      simp at h0⟩⟩
  obtain ⟨r, _, hvol₁⟩ := MeasureTheory.Measure.exists_nonneg_addHaar_ball_eq
    (volume : Measure (EuclideanSpace ℝ (Fin n))) hfin
  obtain ⟨r', hr'0, hvol₂⟩ := MeasureTheory.Measure.exists_nonneg_addHaar_ball_eq
    (volume : Measure (EuclideanSpace ℝ (Fin n))) (ENNReal.add_ne_top.2 ⟨hfin, hfin₂⟩)
  have hr' : r ≤ r' := by
    by_contra hlt
    push Not at hlt
    have hstrict := (MeasureTheory.Measure.addHaar_ball_lt_addHaar_ball_iff volume
      (0 : EuclideanSpace ℝ (Fin n)) hr'0).2 hlt
    exact hstrict.not_ge (by rw [hvol₁, hvol₂]; exact le_self_add)
  let B₁ := ball (0 : EuclideanSpace ℝ (Fin n)) r
  let B₂ := ball (0 : EuclideanSpace ℝ (Fin n)) r' \ B₁
  let u := twoStepTuple E₁ E₂ i j y h k
  have hu_van : ∀ l, VanishesAtInfinity (u l) :=
    twoStepTuple_vanishesAtInfinity hE₁ hE₂ hfin hfin₂ i j hy hh.le hk.le
  have hFu_eq : (fun x ↦ F (fun l ↦ u l x)) =
      fun x ↦ E₁.indicator (fun _ ↦ F (y + k • Pi.single j 1)) x +
        E₂.indicator (fun _ ↦ F (y + h • Pi.single i 1)) x := by
    ext x
    exact twoStepTuple_comp_eq hF0 hdisj hij y h k x
  have hFu_int : Integrable (fun x ↦ F (fun l ↦ u l x)) := by
    rw [hFu_eq]
    exact integrable_two_indicator hE₁ hE₂ hfin hfin₂ _ _
  have hFu_val : (∫ x, F (fun l ↦ u l x)) =
      (volume E₁).toReal * (F (y + k • Pi.single j 1) + F (y + h • Pi.single i 1)) := by
    rw [hFu_eq, integral_two_indicator hE₁ hE₂ hfin hfin₂, ← heq, mul_add]
  have hFuStar_eq : (fun x ↦ F (fun l ↦ schwarzRearrReal (u l) x)) =
      fun x ↦ B₁.indicator (fun _ ↦ F (y + h • Pi.single i 1 + k • Pi.single j 1)) x +
        B₂.indicator (fun _ ↦ F y) x := by
    ext x
    exact schwarzRearrReal_twoStepTuple_comp_eq hn hF0 hE₁ hE₂ hdisj heq hij hy hh hk
      hr' hvol₁ hvol₂ x
  have hB₁_meas : MeasurableSet B₁ := measurableSet_ball
  have hB₂_meas : MeasurableSet B₂ := measurableSet_ball.diff hB₁_meas
  have hB₁_fin : volume B₁ ≠ ⊤ := by
    rw [hvol₁]
    exact hfin
  have hB₂_vol : volume B₂ = volume E₁ := by
    dsimp [B₂, B₁]
    rw [measure_sdiff (ball_subset_ball hr') hB₁_meas.nullMeasurableSet hB₁_fin,
      hvol₁, hvol₂, ENNReal.add_sub_cancel_left hfin, heq]
  have hB₂_fin : volume B₂ ≠ ⊤ := hB₂_vol ▸ hfin
  have hFuStar_int : Integrable (fun x ↦ F (fun l ↦ schwarzRearrReal (u l) x)) := by
    rw [hFuStar_eq]
    exact integrable_two_indicator hB₁_meas hB₂_meas hB₁_fin hB₂_fin _ _
  have hFuStar_val : (∫ x, F (fun l ↦ schwarzRearrReal (u l) x)) =
      (volume E₁).toReal * (F (y + h • Pi.single i 1 + k • Pi.single j 1) + F y) := by
    rw [hFuStar_eq, integral_two_indicator hB₁_meas hB₂_meas hB₁_fin hB₂_fin, hvol₁, hB₂_vol,
      mul_add]
  have hset_i : {x | y i < u i x} = E₂ := by
    ext x
    simp only [mem_ofPred_eq, u, twoStepTuple]
    by_cases hx₂ : x ∈ E₂
    · simp [hx₂, hdisj.notMem_of_mem_right hx₂, hh]
    · by_cases hx₁ : x ∈ E₁ <;> simp [hx₂, hx₁, hy i]
  have hset_j : {x | y j < u j x} = E₁ := by
    ext x
    simp only [mem_ofPred_eq, u, twoStepTuple, hij.symm, reduceIte]
    by_cases hx₁ : x ∈ E₁
    · simp [hx₁, hdisj.notMem_of_mem_left hx₁, hk]
    · by_cases hx₂ : x ∈ E₂ <;> simp [hx₁, hx₂, hy j]
  have hl_pos : ∀ l : Fin m, l ≠ i → l ≠ j →
      ∀ x, (u i x ≠ 0 ∨ u j x ≠ 0) → u l x = y l := by
    intro l hli hlj x hx
    have hxU : x ∈ E₁ ∪ E₂ := by
      by_contra hxnot
      have hx₁ : x ∉ E₁ := fun hmem ↦ hxnot (Or.inl hmem)
      have hx₂ : x ∉ E₂ := fun hmem ↦ hxnot (Or.inr hmem)
      rcases hx with hxi | hxj
      · apply hxi
        simp [u, twoStepTuple, hx₁, hx₂]
      · apply hxj
        simp [u, twoStepTuple, hij.symm, hx₁, hx₂]
    simp [u, twoStepTuple, hli, hlj, hxU]
  exact ⟨E₁, E₂, u, hdisj, heq, hpos, hfin, hu_van, hFu_int, hFuStar_int, hFu_val, hFuStar_val,
    hset_i, hset_j, hl_pos⟩

private lemma prop_3_1_of_map_zero {n m : ℕ} (hn : 0 < n) {F : (Fin m → ℝ) → ℝ}
    (hF0 : F 0 = 0)
    (hHL : ∀ u : Fin m → EuclideanSpace ℝ (Fin n) → ℝ,
      (∀ k, VanishesAtInfinity (u k)) →
      Integrable (fun x ↦ F (fun k ↦ u k x)) →
      Integrable (fun x ↦ F (fun k ↦ schwarzRearrReal (u k) x)) →
      (∫ x, F (fun k ↦ u k x)) ≤ ∫ x, F (fun k ↦ schwarzRearrReal (u k) x)) :
    IsSupermodularOrthant F := by
  intro i j hij y hy h k hh hk
  obtain ⟨E₁, _, u, _, _, hpos, hfin, hu_van, hFu_int, hFuStar_int, hFu_val, hFuStar_val, _⟩ :=
    twoStepTuple_config hn hF0 hij hy hh hk
  have hineq := hHL u hu_van hFu_int hFuStar_int
  rw [hFu_val, hFuStar_val] at hineq
  have hvol_pos : 0 < (volume E₁).toReal := ENNReal.toReal_pos hpos.ne' hfin
  nlinarith

/-! ### Supermodularity Necessity and Cases of Equality -/

/-- Necessity of supermodularity in the generalized Hardy--Littlewood rearrangement inequality
(Proposition 3.1, `main.tex:259-271`): if `F : (Fin m → ℝ) → ℝ` vanishes on hyperplanes and
satisfies the Hardy--Littlewood rearrangement inequality for all `m`-tuples of nonnegative
measurable functions vanishing at infinity on `EuclideanSpace ℝ (Fin n)` (`0 < n`) for which both
sides are integrable, then `F` is supermodular on the nonnegative orthant. Measurability of `F` is
omitted because the proof tests `F` only on finite-measure step functions. -/
theorem prop_3_1 {n m : ℕ} (hn : 0 < n) {F : (Fin m → ℝ) → ℝ}
    (hF_zero : VanishesOnHyperplanes F)
    (hHL : ∀ u : Fin m → EuclideanSpace ℝ (Fin n) → ℝ,
      (∀ k, VanishesAtInfinity (u k)) →
      Integrable (fun x ↦ F (fun k ↦ u k x)) →
      Integrable (fun x ↦ F (fun k ↦ schwarzRearrReal (u k) x)) →
      (∫ x, F (fun k ↦ u k x)) ≤ ∫ x, F (fun k ↦ schwarzRearrReal (u k) x)) :
    IsSupermodularOrthant F := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · intro i
    exact Fin.elim0 i
  · exact prop_3_1_of_map_zero hn (hF_zero 0 (fun _ ↦ le_rfl) ⟨⟨0, hm⟩, rfl⟩) hHL

/-- Necessity of strict supermodularity for cases of equality in the generalized Hardy--Littlewood
inequality (Remark 1, `main.tex:317-324`): if `F : (Fin m → ℝ) → ℝ` satisfies `F 0 = 0`, the
generalized Hardy--Littlewood inequality, and pairwise superlevel-set equimeasurability whenever
equality holds, then `F` is strictly supermodular on the nonnegative orthant. -/
theorem remark_1 {n m : ℕ} (hn : 0 < n) {F : (Fin m → ℝ) → ℝ}
    (hF0 : F 0 = 0)
    (hHL : ∀ u : Fin m → EuclideanSpace ℝ (Fin n) → ℝ,
      (∀ k, VanishesAtInfinity (u k)) →
      Integrable (fun x ↦ F (fun k ↦ u k x)) →
      Integrable (fun x ↦ F (fun k ↦ schwarzRearrReal (u k) x)) →
      (∫ x, F (fun k ↦ u k x)) ≤ ∫ x, F (fun k ↦ schwarzRearrReal (u k) x))
    (hEq : ∀ u : Fin m → EuclideanSpace ℝ (Fin n) → ℝ,
      (∀ k, VanishesAtInfinity (u k)) →
      Integrable (fun x ↦ F (fun k ↦ u k x)) →
      Integrable (fun x ↦ F (fun k ↦ schwarzRearrReal (u k) x)) →
      (∫ x, F (fun k ↦ u k x)) = ∫ x, F (fun k ↦ schwarzRearrReal (u k) x) →
      ∀ ⦃i j : Fin m⦄, i ≠ j → ∀ ⦃s t : ℝ⦄, 0 ≤ s → 0 ≤ t →
        volume ({x | s < u i x} ∩ {x | t < u j x}) =
          min (volume {x | s < u i x}) (volume {x | t < u j x})) :
    IsStrictlySupermodularOrthant F := by
  have hsm := prop_3_1_of_map_zero hn hF0 hHL
  intro i j hij y hy h k hh hk
  refine lt_of_le_of_ne (hsm hij hy hh hk) fun heqF ↦ ?_
  obtain ⟨E₁, E₂, u, hdisj, heq, hpos, _, hu_van, hFu_int, hFuStar_int, hFu_val, hFuStar_val,
    hset_i, hset_j, _⟩ := twoStepTuple_config hn hF0 hij hy hh hk
  have hInt_eq : (∫ x, F (fun l ↦ u l x)) = ∫ x, F (fun l ↦ schwarzRearrReal (u l) x) := by
    rw [hFu_val, hFuStar_val, add_comm (F (y + k • Pi.single j 1)), heqF]
  have hnested := hEq u hu_van hFu_int hFuStar_int hInt_eq hij (hy i) (hy j)
  rw [hset_i, hset_j, hdisj.symm.inter_eq, measure_empty, ← heq, min_self] at hnested
  exact hpos.ne hnested

/-- Off-hyperplane strict supermodularity under `VanishesOnHyperplanes` (Remark 1,
`main.tex:317-324`): if `F : (Fin m → ℝ) → ℝ` vanishes on hyperplanes, satisfies the generalized
Hardy--Littlewood inequality, and enforces pairwise superlevel-set equimeasurability on equality
whenever the remaining coordinates are strictly positive on the support of `(u i, u j)`, then `F`
satisfies strict supermodularity at every `y ∈ nonnegOrthant m` with `∀ l, l ≠ i → l ≠ j → 0 < y l`.
Under `VanishesOnHyperplanes F` for `m ≥ 3`, strict supermodularity cannot hold on coordinate
hyperplanes where all four second-difference vertices vanish. -/
theorem remark_1_of_vanishesOnHyperplanes {n m : ℕ} (hn : 0 < n) {F : (Fin m → ℝ) → ℝ}
    (hF_zero : VanishesOnHyperplanes F)
    (hHL : ∀ u : Fin m → EuclideanSpace ℝ (Fin n) → ℝ,
      (∀ k, VanishesAtInfinity (u k)) →
      Integrable (fun x ↦ F (fun k ↦ u k x)) →
      Integrable (fun x ↦ F (fun k ↦ schwarzRearrReal (u k) x)) →
      (∫ x, F (fun k ↦ u k x)) ≤ ∫ x, F (fun k ↦ schwarzRearrReal (u k) x))
    (hEq : ∀ u : Fin m → EuclideanSpace ℝ (Fin n) → ℝ,
      (∀ k, VanishesAtInfinity (u k)) →
      Integrable (fun x ↦ F (fun k ↦ u k x)) →
      Integrable (fun x ↦ F (fun k ↦ schwarzRearrReal (u k) x)) →
      (∫ x, F (fun k ↦ u k x)) = ∫ x, F (fun k ↦ schwarzRearrReal (u k) x) →
      ∀ ⦃i j : Fin m⦄, i ≠ j →
        (∀ l : Fin m, l ≠ i → l ≠ j → ∀ x, (u i x ≠ 0 ∨ u j x ≠ 0) → 0 < u l x) →
        ∀ ⦃s t : ℝ⦄, 0 ≤ s → 0 ≤ t →
          volume ({x | s < u i x} ∩ {x | t < u j x}) =
            min (volume {x | s < u i x}) (volume {x | t < u j x})) :
    ∀ ⦃i j : Fin m⦄, i ≠ j → ∀ ⦃y : Fin m → ℝ⦄, y ∈ nonnegOrthant m →
      (∀ l : Fin m, l ≠ i → l ≠ j → 0 < y l) →
      ∀ ⦃h k : ℝ⦄, 0 < h → 0 < k →
        F (y + h • Pi.single i 1) + F (y + k • Pi.single j 1) <
          F (y + h • Pi.single i 1 + k • Pi.single j 1) + F y := by
  have hsm := prop_3_1 hn hF_zero hHL
  intro i j hij y hy hy_pos h k hh hk
  refine lt_of_le_of_ne (hsm hij hy hh hk) fun heqF ↦ ?_
  have hF0 : F 0 = 0 := hF_zero 0 (fun _ ↦ le_rfl) ⟨i, rfl⟩
  obtain ⟨E₁, E₂, u, hdisj, heq, hpos, _, hu_van, hFu_int, hFuStar_int, hFu_val, hFuStar_val,
    hset_i, hset_j, hl_pos⟩ := twoStepTuple_config hn hF0 hij hy hh hk
  have hInt_eq : (∫ x, F (fun l ↦ u l x)) = ∫ x, F (fun l ↦ schwarzRearrReal (u l) x) := by
    rw [hFu_val, hFuStar_val, add_comm (F (y + k • Pi.single j 1)), heqF]
  have hu_pos : ∀ l : Fin m, l ≠ i → l ≠ j → ∀ x, (u i x ≠ 0 ∨ u j x ≠ 0) → 0 < u l x := by
    intro l hli hlj x hx
    rw [hl_pos l hli hlj x hx]
    exact hy_pos l hli hlj
  have hnested := hEq u hu_van hFu_int hFuStar_int hInt_eq hij hu_pos (hy i) (hy j)
  rw [hset_i, hset_j, hdisj.symm.inter_eq, measure_empty, ← heq, min_self] at hnested
  exact hpos.ne hnested

/-- Bivariate (`m = 2`) specialization of `remark_1_of_vanishesOnHyperplanes` (Remark 1,
`main.tex:317-324`): since no third coordinate distinct from `i` and `j` exists in `Fin 2`,
`VanishesOnHyperplanes F` and pairwise superlevel-set equimeasurability on equality imply
`IsStrictlySupermodularOrthant F` on the full nonnegative orthant. -/
theorem remark_1_fin2 {n : ℕ} (hn : 0 < n) {F : (Fin 2 → ℝ) → ℝ}
    (hF_zero : VanishesOnHyperplanes F)
    (hHL : ∀ u : Fin 2 → EuclideanSpace ℝ (Fin n) → ℝ,
      (∀ k, VanishesAtInfinity (u k)) →
      Integrable (fun x ↦ F (fun k ↦ u k x)) →
      Integrable (fun x ↦ F (fun k ↦ schwarzRearrReal (u k) x)) →
      (∫ x, F (fun k ↦ u k x)) ≤ ∫ x, F (fun k ↦ schwarzRearrReal (u k) x))
    (hEq : ∀ u : Fin 2 → EuclideanSpace ℝ (Fin n) → ℝ,
      (∀ k, VanishesAtInfinity (u k)) →
      Integrable (fun x ↦ F (fun k ↦ u k x)) →
      Integrable (fun x ↦ F (fun k ↦ schwarzRearrReal (u k) x)) →
      (∫ x, F (fun k ↦ u k x)) = ∫ x, F (fun k ↦ schwarzRearrReal (u k) x) →
      ∀ ⦃i j : Fin 2⦄, i ≠ j → ∀ ⦃s t : ℝ⦄, 0 ≤ s → 0 ≤ t →
        volume ({x | s < u i x} ∩ {x | t < u j x}) =
          min (volume {x | s < u i x}) (volume {x | t < u j x})) :
    IsStrictlySupermodularOrthant F := by
  intro i j hij y hy h k hh hk
  refine remark_1_of_vanishesOnHyperplanes hn hF_zero hHL
    (fun u hu hint₁ hint₂ heq i' j' hij' _ s t hs ht ↦ hEq u hu hint₁ hint₂ heq hij' hs ht)
    hij hy (fun l hli hlj ↦ ?_) hh hk
  fin_cases i <;> fin_cases j <;> fin_cases l <;>
    first | exact absurd rfl hij | exact absurd rfl hli | exact absurd rfl hlj

/-! ### Non-Vacuity Witnesses -/

private lemma hardyLittlewood_mul_ae_eq {n : ℕ} (hn : 0 < n)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : VanishesAtInfinity f) :
    (fun x ↦ ENNReal.ofReal (schwarzRearrReal f x)) =ᵐ[volume]
      fun x ↦ TauCeti.schwarzRearrangement volume (fun y ↦ ENNReal.ofReal (f y)) x :=
  (hf.ae_schwarzRearrangement_ne_top hn).mono fun _ hx ↦ ENNReal.ofReal_toReal hx

private lemma integral_mul_eq_lintegral {n : ℕ}
    {f g : EuclideanSpace ℝ (Fin n) → ℝ} (hf : VanishesAtInfinity f) (hg : VanishesAtInfinity g)
    (hint : Integrable (fun x ↦ f x * g x)) :
    (∫ x, f x * g x) = (∫⁻ x, ENNReal.ofReal (f x) * ENNReal.ofReal (g x)).toReal ∧
      (∫⁻ x, ENNReal.ofReal (f x) * ENNReal.ofReal (g x)) ≠ ⊤ := by
  have heq_fun : (fun x ↦ ENNReal.ofReal (f x * g x)) =
      fun x ↦ ENNReal.ofReal (f x) * ENNReal.ofReal (g x) := by
    ext x
    exact ENNReal.ofReal_mul (hf.2.1 x)
  have hint_eq : (∫ x, f x * g x) =
      (∫⁻ x, ENNReal.ofReal (f x) * ENNReal.ofReal (g x)).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae
      (.of_forall fun x ↦ mul_nonneg (hf.2.1 x) (hg.2.1 x)) hint.aestronglyMeasurable, heq_fun]
  have hlt : (∫⁻ x, ENNReal.ofReal (f x) * ENNReal.ofReal (g x)) < ⊤ := by
    rw [← heq_fun]
    refine (lintegral_mono fun x ↦ ?_).trans_lt hint.2
    change ENNReal.ofReal (f x * g x) ≤ ‖f x * g x‖ₑ
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (le_abs_self _)
  exact ⟨hint_eq, hlt.ne⟩

private lemma hardyLittlewood_mul_fin2 {n : ℕ} (hn : 0 < n)
    (u : Fin 2 → EuclideanSpace ℝ (Fin n) → ℝ)
    (hu : ∀ k, VanishesAtInfinity (u k))
    (hint₁ : Integrable (fun x ↦ u 0 x * u 1 x))
    (hint₂ : Integrable (fun x ↦ schwarzRearrReal (u 0) x * schwarzRearrReal (u 1) x)) :
    (∫ x, u 0 x * u 1 x) ≤ ∫ x, schwarzRearrReal (u 0) x * schwarzRearrReal (u 1) x := by
  obtain ⟨hlhs, _⟩ := integral_mul_eq_lintegral (hu 0) (hu 1) hint₁
  obtain ⟨hrhs₀, hrhs_ne_top₀⟩ :=
    integral_mul_eq_lintegral ((hu 0).schwarzRearrReal hn) ((hu 1).schwarzRearrReal hn) hint₂
  have hae_mul :
      (fun x ↦ ENNReal.ofReal (schwarzRearrReal (u 0) x) *
          ENNReal.ofReal (schwarzRearrReal (u 1) x)) =ᵐ[volume]
        fun x ↦ TauCeti.schwarzRearrangement volume (fun y ↦ ENNReal.ofReal (u 0 y)) x *
          TauCeti.schwarzRearrangement volume (fun y ↦ ENNReal.ofReal (u 1 y)) x :=
    (hardyLittlewood_mul_ae_eq hn (hu 0)).fun_mul (hardyLittlewood_mul_ae_eq hn (hu 1))
  have hrhs_congr := lintegral_congr_ae hae_mul
  have hrhs_ne_top :
      (∫⁻ x, TauCeti.schwarzRearrangement volume (fun y ↦ ENNReal.ofReal (u 0 y)) x *
        TauCeti.schwarzRearrangement volume (fun y ↦ ENNReal.ofReal (u 1 y)) x) ≠ ⊤ := by
    rw [← hrhs_congr]
    exact hrhs_ne_top₀
  rw [hlhs, hrhs₀, hrhs_congr]
  refine ENNReal.toReal_mono hrhs_ne_top ?_
  exact TauCeti.lintegral_mul_le_lintegral_schwarzRearrangement_mul volume
    (hu 0).1.aemeasurable.ennreal_ofReal
    (hu 1).1.aemeasurable.ennreal_ofReal

private lemma exists_mem_Ioo_of_ae_restrict_Ioi {P : ℝ → Prop}
    (hp : ∀ᵐ x ∂(volume.restrict (Ioi (0 : ℝ))), P x) {c δ : ℝ} (hc : 0 ≤ c) (hδ : 0 < δ) :
    ∃ x ∈ Ioo c (c + δ), P x := by
  by_contra hnot
  push Not at hnot
  have hzero : volume.restrict (Ioi (0 : ℝ)) (Ioo c (c + δ)) = 0 :=
    measure_mono_null (fun x hx ↦ hnot x hx) (ae_iff.1 hp)
  have hinter : Ioo c (c + δ) ∩ Ioi (0 : ℝ) = Ioo c (c + δ) :=
    inter_eq_left.2 fun _ hx ↦ hc.trans_lt hx.1
  rw [Measure.restrict_apply measurableSet_Ioo, hinter, Real.volume_Ioo] at hzero
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (c + δ - c) :=
    ENNReal.ofReal_pos.2 (by linarith)
  exact hpos.ne' hzero

private lemma level_inter_eq_min_of_integral_mul_eq {n : ℕ} (hn : 0 < n)
    {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : VanishesAtInfinity f) (hg : VanishesAtInfinity g)
    (hint₁ : Integrable (fun x ↦ f x * g x))
    (hint₂ : Integrable (fun x ↦ schwarzRearrReal f x * schwarzRearrReal g x))
    (heq : (∫ x, f x * g x) = ∫ x, schwarzRearrReal f x * schwarzRearrReal g x)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    volume ({x | s < f x} ∩ {x | t < g x}) = min (volume {x | s < f x}) (volume {x | t < g x}) := by
  refine le_antisymm (le_min (measure_mono inter_subset_left) (measure_mono inter_subset_right)) ?_
  let F₀ : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (f x)
  let G₀ : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (g x)
  let F' := TauCeti.schwarzRearrangement volume F₀
  let G' := TauCeti.schwarzRearrangement volume G₀
  obtain ⟨hlhs, hlhs_ne_top⟩ := integral_mul_eq_lintegral hf hg hint₁
  obtain ⟨hrhs₀, hrhs_ne_top₀⟩ :=
    integral_mul_eq_lintegral (hf.schwarzRearrReal hn) (hg.schwarzRearrReal hn) hint₂
  have hae_mul :
      (fun x ↦ ENNReal.ofReal (schwarzRearrReal f x) * ENNReal.ofReal (schwarzRearrReal g x)) =ᵐ[
          volume] fun x ↦ F' x * G' x :=
    (hardyLittlewood_mul_ae_eq hn hf).fun_mul (hardyLittlewood_mul_ae_eq hn hg)
  have hrhs_congr := lintegral_congr_ae hae_mul
  have hrhs_ne_top : (∫⁻ x, F' x * G' x) ≠ ⊤ := hrhs_congr ▸ hrhs_ne_top₀
  have hlin_eq : (∫⁻ x, F₀ x * G₀ x) = ∫⁻ x, F' x * G' x := by
    rw [hlhs, hrhs₀, hrhs_congr] at heq
    exact (ENNReal.toReal_eq_toReal_iff' hlhs_ne_top hrhs_ne_top).1 heq
  have hL := TauCeti.lintegral_mul_eq_lintegral_lintegral_measure_inter volume
    hf.1.aemeasurable.ennreal_ofReal hg.1.aemeasurable.ennreal_ofReal
  have hR := TauCeti.lintegral_mul_eq_lintegral_lintegral_measure_inter volume
    (TauCeti.measurable_schwarzRearrangement volume F₀).aemeasurable
    (TauCeti.measurable_schwarzRearrangement volume G₀).aemeasurable
  let φ : ℝ → ℝ → ℝ≥0∞ := fun b a ↦
    volume ({x | ENNReal.ofReal a < F₀ x} ∩ {x | ENNReal.ofReal b < G₀ x})
  let ψ : ℝ → ℝ → ℝ≥0∞ := fun b a ↦
    volume ({x | ENNReal.ofReal a < F' x} ∩ {x | ENNReal.ofReal b < G' x})
  have hφ_le_ψ : ∀ b a : ℝ, φ b a ≤ ψ b a := by
    intro b a
    dsimp [φ, ψ, F', G']
    rw [TauCeti.addHaar_inter_setOf_lt_schwarzRearrangement]
    exact le_min (measure_mono inter_subset_left) (measure_mono inter_subset_right)
  have hφ_anti_a : ∀ b : ℝ, Antitone (φ b) := fun b a₁ a₂ ha ↦
    measure_mono (inter_subset_inter_left _ fun _ hx ↦ (ENNReal.ofReal_le_ofReal ha).trans_lt hx)
  have hψ_anti_a : ∀ b : ℝ, Antitone (ψ b) := fun b a₁ a₂ ha ↦
    measure_mono (inter_subset_inter_left _ fun _ hx ↦ (ENNReal.ofReal_le_ofReal ha).trans_lt hx)
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let L : ℝ → ℝ≥0∞ := fun b ↦ ∫⁻ a, φ b a ∂μ
  let R : ℝ → ℝ≥0∞ := fun b ↦ ∫⁻ a, ψ b a ∂μ
  have hL_anti : Antitone L := fun b₁ b₂ hb ↦ lintegral_mono fun a ↦
    measure_mono (inter_subset_inter_right _ fun _ hx ↦ (ENNReal.ofReal_le_ofReal hb).trans_lt hx)
  have hL_le_R : L ≤ᵐ[μ] R := .of_forall fun b ↦ lintegral_mono fun a ↦ hφ_le_ψ b a
  have hLR_eq : ∫⁻ b, L b ∂μ = ∫⁻ b, R b ∂μ := by
    dsimp [L, R, μ, φ, ψ]
    rw [← hL, ← hR, hlin_eq]
  have hL_ne_top : ∫⁻ b, L b ∂μ ≠ ⊤ := by
    dsimp [L, μ, φ]
    rw [← hL, hlin_eq]
    exact hrhs_ne_top
  have hR_meas : Measurable R := Antitone.measurable fun b₁ b₂ hb ↦ lintegral_mono fun a ↦
    measure_mono (inter_subset_inter_right _ fun _ hx ↦ (ENNReal.ofReal_le_ofReal hb).trans_lt hx)
  have hLR_ae : L =ᵐ[μ] R :=
    (lintegral_eq_iff_ae_eq_of_ae_le hL_ne_top hR_meas.aemeasurable hL_le_R).1 hLR_eq
  have hL_lt_top : ∀ᵐ b ∂μ, L b ≠ ⊤ :=
    (ae_lt_top hL_anti.measurable hL_ne_top).mono fun _ hb ↦ hb.ne
  have hb_ae : ∀ᵐ b ∂μ, ∀ᵐ a ∂μ, φ b a = ψ b a := by
    filter_upwards [hLR_ae, hL_lt_top] with b hb_eq hb_top
    exact (lintegral_eq_iff_ae_eq_of_ae_le hb_top (hψ_anti_a b).measurable.aemeasurable
      (.of_forall (hφ_le_ψ b))).1 hb_eq
  have hbound : ∀ k : ℕ,
      min (volume {x | s + ((k : ℝ) + 1)⁻¹ < f x}) (volume {x | t + ((k : ℝ) + 1)⁻¹ < g x}) ≤
        volume ({x | s < f x} ∩ {x | t < g x}) := by
    intro k
    have hδ : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
    obtain ⟨b, hb_mem, ha_ae⟩ := exists_mem_Ioo_of_ae_restrict_Ioi hb_ae ht hδ
    obtain ⟨a, ha_mem, hφψ_eq⟩ := exists_mem_Ioo_of_ae_restrict_Ioi ha_ae hs hδ
    have ha_nonneg : 0 ≤ a := hs.trans ha_mem.1.le
    have hb_nonneg : 0 ≤ b := ht.trans hb_mem.1.le
    have hsub_f1 : {x | s + ((k : ℝ) + 1)⁻¹ < f x} ⊆ {x | ENNReal.ofReal a < F₀ x} := by
      intro x hx
      change ENNReal.ofReal a < ENNReal.ofReal (f x)
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ha_nonneg).2 (ha_mem.2.trans hx)
    have hsub_g1 : {x | t + ((k : ℝ) + 1)⁻¹ < g x} ⊆ {x | ENNReal.ofReal b < G₀ x} := by
      intro x hx
      change ENNReal.ofReal b < ENNReal.ofReal (g x)
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hb_nonneg).2 (hb_mem.2.trans hx)
    have hsub_f2 : {x | ENNReal.ofReal a < F₀ x} ⊆ {x | s < f x} := by
      intro x hx
      exact ha_mem.1.trans (ENNReal.ofReal_lt_ofReal_iff'.1 hx).1
    have hsub_g2 : {x | ENNReal.ofReal b < G₀ x} ⊆ {x | t < g x} := by
      intro x hx
      exact hb_mem.1.trans (ENNReal.ofReal_lt_ofReal_iff'.1 hx).1
    calc min (volume {x | s + ((k : ℝ) + 1)⁻¹ < f x})
          (volume {x | t + ((k : ℝ) + 1)⁻¹ < g x})
        ≤ min (volume {x | ENNReal.ofReal a < F₀ x}) (volume {x | ENNReal.ofReal b < G₀ x}) :=
          min_le_min (measure_mono hsub_f1) (measure_mono hsub_g1)
      _ = ψ b a := by
          dsimp [ψ, F', G']
          rw [TauCeti.addHaar_inter_setOf_lt_schwarzRearrangement]
      _ = φ b a := hφψ_eq.symm
      _ ≤ volume ({x | s < f x} ∩ {x | t < g x}) :=
          measure_mono (inter_subset_inter hsub_f2 hsub_g2)
  have htend_sub : ∀ (h : EuclideanSpace ℝ (Fin n) → ℝ) (c : ℝ),
      Tendsto (fun k : ℕ ↦ volume {x | c + ((k : ℝ) + 1)⁻¹ < h x})
        atTop (𝓝 (volume {x | c < h x})) := by
    intro h c
    have hmono : Monotone fun k : ℕ ↦ {x | c + ((k : ℝ) + 1)⁻¹ < h x} := by
      intro k₁ k₂ hk x hx
      change c + ((k₂ : ℝ) + 1)⁻¹ < h x
      have hinv : ((k₂ : ℝ) + 1)⁻¹ ≤ ((k₁ : ℝ) + 1)⁻¹ :=
        inv_anti₀ (by positivity) (by gcongr)
      linarith [show c + ((k₁ : ℝ) + 1)⁻¹ < h x from hx]
    have hunion : (⋃ k : ℕ, {x | c + ((k : ℝ) + 1)⁻¹ < h x}) = {x | c < h x} := by
      ext x
      simp only [mem_iUnion, mem_ofPred_eq]
      constructor
      · rintro ⟨k, hk⟩
        have hpos : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
        linarith
      · intro hx
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 hx)
        refine ⟨k, ?_⟩
        rw [one_div] at hk
        linarith
    rw [← hunion]
    exact tendsto_measure_iUnion_atTop hmono
  exact le_of_tendsto ((htend_sub f s).min (htend_sub g t)) (.of_forall hbound)

private lemma mul_fin2_vanishesOnHyperplanes :
    VanishesOnHyperplanes (fun y : Fin 2 → ℝ ↦ y 0 * y 1) := by
  intro y _ ⟨k, hk⟩
  fin_cases k
  · change y 0 = 0 at hk
    simp [hk]
  · change y 1 = 0 at hk
    simp [hk]

/-- Joint intended-domain non-vacuity witness for `prop_3_1`: in dimension `n = 1` with `m = 2`,
the product function `F y := y 0 * y 1` satisfies `VanishesOnHyperplanes F` and the generalized
Hardy--Littlewood inequality (via `TauCeti.lintegral_mul_le_lintegral_schwarzRearrangement_mul`),
and deduces `IsSupermodularOrthant F` from `prop_3_1`. -/
theorem exists_prop_3_1_witness :
    ∃ F : (Fin 2 → ℝ) → ℝ,
      F = (fun y ↦ y 0 * y 1) ∧
      VanishesOnHyperplanes F ∧
      (∀ u : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ,
        (∀ k, VanishesAtInfinity (u k)) →
        Integrable (fun x ↦ F (fun k ↦ u k x)) →
        Integrable (fun x ↦ F (fun k ↦ schwarzRearrReal (u k) x)) →
        (∫ x, F (fun k ↦ u k x)) ≤ ∫ x, F (fun k ↦ schwarzRearrReal (u k) x)) ∧
      IsSupermodularOrthant F := by
  let F : (Fin 2 → ℝ) → ℝ := fun y ↦ y 0 * y 1
  have hzero : VanishesOnHyperplanes F := mul_fin2_vanishesOnHyperplanes
  have hHL : ∀ u : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ,
      (∀ k, VanishesAtInfinity (u k)) →
      Integrable (fun x ↦ F (fun k ↦ u k x)) →
      Integrable (fun x ↦ F (fun k ↦ schwarzRearrReal (u k) x)) →
      (∫ x, F (fun k ↦ u k x)) ≤ ∫ x, F (fun k ↦ schwarzRearrReal (u k) x) :=
    fun u hu hint₁ hint₂ ↦ hardyLittlewood_mul_fin2 Nat.one_pos u hu hint₁ hint₂
  exact ⟨F, rfl, hzero, hHL, prop_3_1 Nat.one_pos hzero hHL⟩

/-- Joint intended-domain non-vacuity witness for `remark_1` and `remark_1_fin2`: in dimension
`n = 1` with `m = 2`, the product function `F y := y 0 * y 1` satisfies `F 0 = 0`,
`VanishesOnHyperplanes F`, the generalized Hardy--Littlewood inequality, and pairwise
superlevel-set equimeasurability on equality (via
`TauCeti.lintegral_mul_eq_lintegral_lintegral_measure_inter`), and deduces
`IsStrictlySupermodularOrthant F` from `remark_1`. -/
theorem exists_remark_1_witness :
    ∃ F : (Fin 2 → ℝ) → ℝ,
      F = (fun y ↦ y 0 * y 1) ∧
      F 0 = 0 ∧
      VanishesOnHyperplanes F ∧
      (∀ u : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ,
        (∀ k, VanishesAtInfinity (u k)) →
        Integrable (fun x ↦ F (fun k ↦ u k x)) →
        Integrable (fun x ↦ F (fun k ↦ schwarzRearrReal (u k) x)) →
        (∫ x, F (fun k ↦ u k x)) ≤ ∫ x, F (fun k ↦ schwarzRearrReal (u k) x)) ∧
      (∀ u : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ,
        (∀ k, VanishesAtInfinity (u k)) →
        Integrable (fun x ↦ F (fun k ↦ u k x)) →
        Integrable (fun x ↦ F (fun k ↦ schwarzRearrReal (u k) x)) →
        (∫ x, F (fun k ↦ u k x)) = ∫ x, F (fun k ↦ schwarzRearrReal (u k) x) →
        ∀ ⦃i j : Fin 2⦄, i ≠ j → ∀ ⦃s t : ℝ⦄, 0 ≤ s → 0 ≤ t →
          volume ({x | s < u i x} ∩ {x | t < u j x}) =
            min (volume {x | s < u i x}) (volume {x | t < u j x})) ∧
      IsStrictlySupermodularOrthant F := by
  let F : (Fin 2 → ℝ) → ℝ := fun y ↦ y 0 * y 1
  have hF0 : F 0 = 0 := by simp [F]
  have hzero : VanishesOnHyperplanes F := mul_fin2_vanishesOnHyperplanes
  have hHL : ∀ u : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ,
      (∀ k, VanishesAtInfinity (u k)) →
      Integrable (fun x ↦ F (fun k ↦ u k x)) →
      Integrable (fun x ↦ F (fun k ↦ schwarzRearrReal (u k) x)) →
      (∫ x, F (fun k ↦ u k x)) ≤ ∫ x, F (fun k ↦ schwarzRearrReal (u k) x) :=
    fun u hu hint₁ hint₂ ↦ hardyLittlewood_mul_fin2 Nat.one_pos u hu hint₁ hint₂
  have hEq : ∀ u : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ,
      (∀ k, VanishesAtInfinity (u k)) →
      Integrable (fun x ↦ F (fun k ↦ u k x)) →
      Integrable (fun x ↦ F (fun k ↦ schwarzRearrReal (u k) x)) →
      (∫ x, F (fun k ↦ u k x)) = ∫ x, F (fun k ↦ schwarzRearrReal (u k) x) →
      ∀ ⦃i j : Fin 2⦄, i ≠ j → ∀ ⦃s t : ℝ⦄, 0 ≤ s → 0 ≤ t →
        volume ({x | s < u i x} ∩ {x | t < u j x}) =
          min (volume {x | s < u i x}) (volume {x | t < u j x}) := by
    intro u hu hint₁ hint₂ heq i j hij s t hs ht
    fin_cases i <;> fin_cases j <;> dsimp only
    · exact absurd rfl hij
    · exact level_inter_eq_min_of_integral_mul_eq Nat.one_pos (hu 0) (hu 1) hint₁ hint₂ heq hs ht
    · rw [inter_comm, min_comm]
      exact level_inter_eq_min_of_integral_mul_eq Nat.one_pos (hu 0) (hu 1) hint₁ hint₂ heq ht hs
    · exact absurd rfl hij
  exact ⟨F, rfl, hF0, hzero, hHL, hEq, remark_1 Nat.one_pos hF0 hHL hEq⟩

end Papers.arxiv_1003_3166

end
