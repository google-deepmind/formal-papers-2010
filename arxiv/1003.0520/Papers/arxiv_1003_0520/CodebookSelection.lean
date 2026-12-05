module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pulkit Grover, Aaron B. Wagner, Anant
   Sahai, "Information embedding meets distributed control", arXiv:1003.0520 (v1),
   https://arxiv.org/abs/1003.0520, DOI: https://doi.org/10.1109/ITWKSPS.2010.5503206. Public
   domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1003_0520.CodebookTypicality
public import Papers.arxiv_1003_0520.Defs
public import Papers.arxiv_1003_0520.Diagonalization

import Papers.arxiv_1003_0520.GaussianTypicality
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Probability.Independence.Basic

/-!
# Random-Coding Error Probability for Linear-plus-Dirty-Paper-Coding

This module establishes the pairwise and triple independence of random codebook entries and the
joint random-coding typicality probability bound for Linear-plus-Dirty-Paper-Coding (Linear+DPC),
formalized under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-1003.0520».indepFun_codebook_entries`,
  `Papers.«arxiv-1003.0520».indepFun_triple_codebook`: pairwise and triple independence of
  distinct random codebook entries from `(S^m, Z^m)`.
- `Papers.«arxiv-1003.0520».GoodEvent`,
  `Papers.«arxiv-1003.0520».good_event_compl_prob`: joint random-coding typicality event and
  exponential tail bound on its complement.

## Source correspondence

In `InfoEmbeddingITTransFeb25.tex` (`arXiv:1003.0520v1`):
- Section 3.2 (Eq. (28), lines 353–367): random codebook error and distortion typicality analysis
  for Linear+DPC.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Set
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace Papers.arxiv_1003_0520

/-! ### Random-coding error probability and codebook selection -/

section RandomCodingSelection

/-- Conditional probability bound for independent random variables. -/
theorem indepFun_prob_mem_rel {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → α} {Y : Ω → β} (hX : Measurable X) (hY : Measurable Y) (hind : IndepFun X Y μ)
    {A : Set α} (hA : MeasurableSet A) {R : Set (α × β)} (hR : MeasurableSet R)
    {c : ℝ} (hc0 : 0 ≤ c) (hc : ∀ a ∈ A, (μ.map Y).real {b | (a, b) ∈ R} ≤ c) :
    μ.real {ω | X ω ∈ A ∧ (X ω, Y ω) ∈ R} ≤ c * μ.real {ω | X ω ∈ A} := by
  let _ : IsProbabilityMeasure (μ.map X) :=
    ⟨by rw [Measure.map_apply hX .univ, Set.preimage_univ, measure_univ]⟩
  let _ : IsProbabilityMeasure (μ.map Y) :=
    ⟨by rw [Measure.map_apply hY .univ, Set.preimage_univ, measure_univ]⟩
  let S : Set (α × β) := (A ×ˢ Set.univ) ∩ R
  have hS : MeasurableSet S := (hA.prod MeasurableSet.univ).inter hR
  have hpre : {ω | X ω ∈ A ∧ (X ω, Y ω) ∈ R} = (fun ω ↦ (X ω, Y ω)) ⁻¹' S := by
    ext ω; simp [S]
  have hpreA : {ω | X ω ∈ A} = X ⁻¹' A := rfl
  have hmap : μ.map (fun ω ↦ (X ω, Y ω)) = (μ.map X).prod (μ.map Y) :=
    (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable).mp hind
  rw [hpre, hpreA, Measure.real, Measure.real, ← Measure.map_apply (hX.prodMk hY) hS, hmap,
    ← Measure.map_apply hX hA, Measure.prod_apply hS]
  have hinner : ∀ a : α,
      (μ.map Y) (Prod.mk a ⁻¹' S) ≤ A.indicator (fun _ ↦ ENNReal.ofReal c) a := by
    intro a
    by_cases ha : a ∈ A
    · rw [Set.indicator_of_mem ha]
      have hsec : Prod.mk a ⁻¹' S = {b | (a, b) ∈ R} := by
        ext b; simp [S, ha]
      rw [hsec]
      calc (μ.map Y) {b | (a, b) ∈ R}
          = ENNReal.ofReal ((μ.map Y).real {b | (a, b) ∈ R}) :=
            (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
        _ ≤ ENNReal.ofReal c := ENNReal.ofReal_le_ofReal (hc a ha)
    · rw [Set.indicator_of_notMem ha]
      have hsec : Prod.mk a ⁻¹' S = ∅ := by
        ext b; simp [S, ha]
      simp [hsec]
  have hlint : ∫⁻ a, (μ.map Y) (Prod.mk a ⁻¹' S) ∂(μ.map X) ≤
      ENNReal.ofReal c * (μ.map X) A := by
    calc ∫⁻ a, (μ.map Y) (Prod.mk a ⁻¹' S) ∂(μ.map X)
        ≤ ∫⁻ a, A.indicator (fun _ ↦ ENNReal.ofReal c) a ∂(μ.map X) := lintegral_mono hinner
      _ = ENNReal.ofReal c * (μ.map X) A := lintegral_indicator_const hA _
  have htoReal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) hlint
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc0] at htoReal

/-- Independence of coordinate projections on a product measure. -/
theorem indepFun_prod_comp {Ω₁ Ω₂ α β : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [MeasurableSpace α] [MeasurableSpace β] {μ : Measure Ω₁} {ν : Measure Ω₂}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {X : Ω₁ → α} {Y : Ω₂ → β} (hX : Measurable X) (hY : Measurable Y) :
    IndepFun (fun p : Ω₁ × Ω₂ ↦ X p.1) (fun p : Ω₁ × Ω₂ ↦ Y p.2) (μ.prod ν) := by
  have hX1 : Measurable (fun p : Ω₁ × Ω₂ ↦ X p.1) := hX.comp measurable_fst
  have hY2 : Measurable (fun p : Ω₁ × Ω₂ ↦ Y p.2) := hY.comp measurable_snd
  let _ : IsProbabilityMeasure ((μ.prod ν).map (fun p : Ω₁ × Ω₂ ↦ X p.1)) :=
    ⟨by rw [Measure.map_apply hX1 .univ, Set.preimage_univ, measure_univ]⟩
  let _ : IsProbabilityMeasure ((μ.prod ν).map (fun p : Ω₁ × Ω₂ ↦ Y p.2)) :=
    ⟨by rw [Measure.map_apply hY2 .univ, Set.preimage_univ, measure_univ]⟩
  rw [indepFun_iff_map_prod_eq_prod_map_map hX1.aemeasurable hY2.aemeasurable]
  refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
  rw [Measure.map_apply hX1 hs, Measure.map_apply hY2 ht,
    Measure.map_apply (hX1.prodMk hY2) (hs.prod ht)]
  have hpre1 : (fun p : Ω₁ × Ω₂ ↦ X p.1) ⁻¹' s = (X ⁻¹' s) ×ˢ Set.univ := by ext p; simp
  have hpre2 : (fun p : Ω₁ × Ω₂ ↦ Y p.2) ⁻¹' t = Set.univ ×ˢ (Y ⁻¹' t) := by ext p; simp
  have hpre12 : (fun p : Ω₁ × Ω₂ ↦ (X p.1, Y p.2)) ⁻¹' (s ×ˢ t) = (X ⁻¹' s) ×ˢ (Y ⁻¹' t) := rfl
  rw [hpre1, hpre2, hpre12, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
    measure_univ, measure_univ, mul_one, one_mul]

/-- Lifting independence from the first factor of a product measure. -/
theorem indepFun_fst_of_indepFun {Ω₁ Ω₂ α β : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [MeasurableSpace α] [MeasurableSpace β] {μ : Measure Ω₁} {ν : Measure Ω₂}
    [IsProbabilityMeasure ν]
    {X : Ω₁ → α} {Y : Ω₁ → β} (hind : IndepFun X Y μ) :
    IndepFun (fun p : Ω₁ × Ω₂ ↦ X p.1) (fun p : Ω₁ × Ω₂ ↦ Y p.1) (μ.prod ν) := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro s t hs ht
  have h1 : (fun p : Ω₁ × Ω₂ ↦ X p.1) ⁻¹' s = (X ⁻¹' s) ×ˢ Set.univ := by ext p; simp
  have h2 : (fun p : Ω₁ × Ω₂ ↦ Y p.1) ⁻¹' t = (Y ⁻¹' t) ×ˢ Set.univ := by ext p; simp
  have h12 : ((fun p : Ω₁ × Ω₂ ↦ X p.1) ⁻¹' s) ∩ ((fun p : Ω₁ × Ω₂ ↦ Y p.1) ⁻¹' t) =
      (X ⁻¹' s ∩ Y ⁻¹' t) ×ˢ Set.univ := by ext p; simp
  rw [h12, h1, h2, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
    measure_univ, mul_one, mul_one, mul_one]
  exact (indepFun_iff_measure_inter_preimage_eq_mul.mp hind) s t hs ht

/-- Pairwise independence of distinct entries of the random DPC codebook. -/
theorem indepFun_codebook_entries (m A L : ℕ) (v_V : ℝ≥0)
    {i i' : Fin A} {l l' : Fin L} (hne : (i', l') ≠ (i, l)) :
    IndepFun (fun C : CodebookSpace m A L ↦ C i l) (fun C ↦ C i' l')
      (codebookMeasure m A L v_V) := by
  let μ_row := Measure.pi (fun _ : Fin L ↦ iidGaussian m v_V)
  let _ : IsProbabilityMeasure μ_row := Measure.pi.instIsProbabilityMeasure _
  by_cases hii' : i = i'
  · subst hii'
    have hll' : l ≠ l' := fun h ↦ hne (Prod.ext rfl h.symm)
    have hind_col := iIndepFun_pi (μ := fun _ : Fin L ↦ iidGaussian m v_V) (fun _ ↦ aemeasurable_id)
    have hind_ll' :
        IndepFun (fun row : Fin L → EuclideanSpace ℝ (Fin m) ↦ row l) (fun row ↦ row l') μ_row :=
      hind_col.indepFun hll'
    have hmp : MeasurePreserving (fun C : CodebookSpace m A L ↦ C i)
        (codebookMeasure m A L v_V) μ_row :=
      measurePreserving_eval _ i
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro s t hs ht
    have h1 : (fun C : CodebookSpace m A L ↦ C i l) ⁻¹' s =
        (fun C ↦ C i) ⁻¹' ((fun row : Fin L → EuclideanSpace ℝ (Fin m) ↦ row l) ⁻¹' s) := rfl
    have h2 : (fun C : CodebookSpace m A L ↦ C i l') ⁻¹' t =
        (fun C ↦ C i) ⁻¹' ((fun row : Fin L → EuclideanSpace ℝ (Fin m) ↦ row l') ⁻¹' t) := rfl
    rw [h1, h2, ← Set.preimage_inter,
      hmp.measure_preimage
        ((measurable_pi_apply l hs).inter (measurable_pi_apply l' ht)).nullMeasurableSet,
      hmp.measure_preimage (measurable_pi_apply l hs).nullMeasurableSet,
      hmp.measure_preimage (measurable_pi_apply l' ht).nullMeasurableSet]
    exact (indepFun_iff_measure_inter_preimage_eq_mul.mp hind_ll') s t hs ht
  · have hind_row := iIndepFun_pi (μ := fun _ : Fin A ↦ μ_row) (fun _ ↦ aemeasurable_id)
    exact (hind_row.indepFun hii').comp (measurable_pi_apply l) (measurable_pi_apply l')

/-- Joint independence of `(S^m, C_{i,l}, Z^m)` from any distinct codeword `C_{i',l'}`. -/
theorem indepFun_triple_codebook (m A L : ℕ) (v_V : ℝ≥0)
    (μ_S μ_Z : Measure (EuclideanSpace ℝ (Fin m)))
    [IsProbabilityMeasure μ_S] [IsProbabilityMeasure μ_Z]
    {i i' : Fin A} {l l' : Fin L} (hne : (i', l') ≠ (i, l)) :
    IndepFun
      (fun q : CodebookSpace m A L × (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) ↦
        (q.2.1, q.1 i l, q.2.2))
      (fun q ↦ q.1 i' l')
      ((codebookMeasure m A L v_V).prod (μ_S.prod μ_Z)) := by
  let μ_CB := codebookMeasure m A L v_V
  let μ_SZ := μ_S.prod μ_Z
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro U W hU hW
  have hind := indepFun_codebook_entries m A L v_V hne
  have hind_m := indepFun_iff_measure_inter_preimage_eq_mul.mp hind
  let S₁ : Set ((EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) × CodebookSpace m A L) :=
    {p | (p.1.1, p.2 i l, p.1.2) ∈ U ∧ p.2 i' l' ∈ W}
  let S₂ : Set ((EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) × CodebookSpace m A L) :=
    {p | (p.1.1, p.2 i l, p.1.2) ∈ U}
  have hev_il : Measurable (fun C : CodebookSpace m A L ↦ C i l) :=
    (measurable_pi_apply l).comp (measurable_pi_apply i)
  have hev_il' : Measurable (fun C : CodebookSpace m A L ↦ C i' l') :=
    (measurable_pi_apply l').comp (measurable_pi_apply i')
  have hS₂_meas : MeasurableSet S₂ :=
    ((measurable_fst.comp measurable_fst).prodMk
      ((hev_il.comp measurable_snd).prodMk (measurable_snd.comp measurable_fst))) hU
  have hS₁_meas : MeasurableSet S₁ :=
    hS₂_meas.inter ((hev_il'.comp measurable_snd) hW)
  have hswap1 : (μ_CB.prod μ_SZ)
      ((fun q ↦ (q.2.1, q.1 i l, q.2.2)) ⁻¹' U ∩ (fun q ↦ q.1 i' l') ⁻¹' W) =
      (μ_SZ.prod μ_CB) S₁ := by
    rw [← Measure.prod_swap (μ := μ_CB) (ν := μ_SZ), Measure.map_apply measurable_swap hS₁_meas]
    rfl
  have hswap2 : (μ_CB.prod μ_SZ) ((fun q ↦ (q.2.1, q.1 i l, q.2.2)) ⁻¹' U) =
      (μ_SZ.prod μ_CB) S₂ := by
    rw [← Measure.prod_swap (μ := μ_CB) (ν := μ_SZ), Measure.map_apply measurable_swap hS₂_meas]
    rfl
  have hY_meas : (μ_CB.prod μ_SZ) ((fun q ↦ q.1 i' l') ⁻¹' W) =
      μ_CB ((fun C ↦ C i' l') ⁻¹' W) := by
    have hpre : (fun q : CodebookSpace m A L ×
        (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) ↦ q.1 i' l') ⁻¹' W =
        ((fun C ↦ C i' l') ⁻¹' W) ×ˢ Set.univ := by ext q; simp
    rw [hpre, Measure.prod_prod, measure_univ, mul_one]
  rw [hswap1, hswap2, hY_meas, Measure.prod_apply hS₁_meas, Measure.prod_apply hS₂_meas]
  have hsec : ∀ sz : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m),
      μ_CB (Prod.mk sz ⁻¹' S₁) =
        μ_CB (Prod.mk sz ⁻¹' S₂) * μ_CB ((fun C ↦ C i' l') ⁻¹' W) := by
    intro sz
    let U_sz : Set (EuclideanSpace ℝ (Fin m)) := {v | (sz.1, v, sz.2) ∈ U}
    have hU_sz : MeasurableSet U_sz :=
      (measurable_const.prodMk (measurable_id.prodMk measurable_const)) hU
    have heq1 : Prod.mk sz ⁻¹' S₁ =
        (fun C : CodebookSpace m A L ↦ C i l) ⁻¹' U_sz ∩ (fun C ↦ C i' l') ⁻¹' W := by
      ext C; rfl
    have heq2 : Prod.mk sz ⁻¹' S₂ = (fun C : CodebookSpace m A L ↦ C i l) ⁻¹' U_sz := rfl
    rw [heq1, heq2]
    exact hind_m U_sz W hU_sz hW
  have hmeas_sec : Measurable (fun sz ↦ μ_CB (Prod.mk sz ⁻¹' S₂)) := by
    have h1 := Measurable.lintegral_prod_right' (ν := μ_CB)
      (measurable_const.indicator hS₂_meas : Measurable (S₂.indicator fun _ ↦ (1 : ℝ≥0∞)))
    have h1_eq :
        (fun sz ↦ ∫⁻ y : CodebookSpace m A L, S₂.indicator (fun _ ↦ (1 : ℝ≥0∞)) (sz, y) ∂μ_CB) =
          fun sz ↦ μ_CB (Prod.mk sz ⁻¹' S₂) := by
      ext sz
      have hind_sec : ∀ y : CodebookSpace m A L,
          S₂.indicator (fun _ ↦ (1 : ℝ≥0∞)) (sz, y) =
            (Prod.mk sz ⁻¹' S₂).indicator (fun _ ↦ (1 : ℝ≥0∞)) y := fun _ ↦ rfl
      simp_rw [hind_sec]
      rw [lintegral_indicator (measurable_prodMk_left hS₂_meas), lintegral_const,
        Measure.restrict_apply_univ, one_mul]
    rwa [← h1_eq]
  simp_rw [hsec]
  exact lintegral_mul_const _ hmeas_sec

/-- Exponential upper bound on the probability that no codeword is encoder-typical. -/
theorem prob_no_enc_typical_le {m A L : ℕ} {σ P_lin p α δ : ℝ} (hp : 0 ≤ p)
    {s : EuclideanSpace ℝ (Fin m)} (i : Fin A) :
    (codebookMeasure m A L (varV σ P_lin p α hp)).real
        {C | ∀ l : Fin L, ¬ IsEncTypical m σ P_lin p α δ s (C i l)} ≤
      Real.exp (-(L : ℝ) *
        (iidGaussian m (varV σ P_lin p α hp)).real {v | IsEncTypical m σ P_lin p α δ s v}) := by
  let v_V := varV σ P_lin p α hp
  let μ_V := iidGaussian m v_V
  let μ_row := Measure.pi (fun _ : Fin L ↦ μ_V)
  let E_enc : Set (EuclideanSpace ℝ (Fin m)) := {v | IsEncTypical m σ P_lin p α δ s v}
  have hE_meas : MeasurableSet E_enc :=
    (measurable_const.prodMk measurable_id) (measurableSet_isEncTypical_prod m σ P_lin p α δ)
  have hmp : MeasurePreserving (fun C : CodebookSpace m A L ↦ C i)
      (codebookMeasure m A L v_V) μ_row :=
    measurePreserving_eval _ i
  have hpre : {C : CodebookSpace m A L | ∀ l : Fin L, ¬ IsEncTypical m σ P_lin p α δ s (C i l)} =
      (fun C ↦ C i) ⁻¹' (Set.univ.pi (fun _ : Fin L ↦ E_encᶜ)) := by
    ext C; simp [E_enc]
  have hpi_meas : MeasurableSet (Set.univ.pi (fun _ : Fin L ↦ E_encᶜ)) :=
    MeasurableSet.univ_pi (fun _ ↦ hE_meas.compl)
  have hprob : (codebookMeasure m A L v_V).real
      {C | ∀ l : Fin L, ¬ IsEncTypical m σ P_lin p α δ s (C i l)} =
      (1 - μ_V.real E_enc) ^ L := by
    rw [hpre, Measure.real, hmp.measure_preimage hpi_meas.nullMeasurableSet,
      Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ENNReal.toReal_pow, ← Measure.real, Measure.real,
      measure_compl hE_meas (measure_ne_top _ _), measure_univ,
      ENNReal.toReal_sub_of_le prob_le_one (by simp), ENNReal.toReal_one, ← Measure.real]
  rw [hprob]
  have h1 : 0 ≤ 1 - μ_V.real E_enc := sub_nonneg.mpr measureReal_le_one
  have h2 : 1 - μ_V.real E_enc ≤ Real.exp (-μ_V.real E_enc) := by
    linarith [Real.add_one_le_exp (-μ_V.real E_enc)]
  calc (1 - μ_V.real E_enc) ^ L
      ≤ (Real.exp (-μ_V.real E_enc)) ^ L := pow_le_pow_left₀ h1 h2 L
    _ = Real.exp ((L : ℝ) * (-μ_V.real E_enc)) := (Real.exp_nat_mul _ L).symm
    _ = Real.exp (-(L : ℝ) * μ_V.real E_enc) := by ring_nf

/-- Joint random-coding success event for message `i`. -/
noncomputable def GoodEvent (m A L : ℕ) (σ P_lin p α δ_enc δ_Z : ℝ) (hp : 0 ≤ p)
    (i : Fin A)
    (q : CodebookSpace m A L × (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m))) : Prop :=
  IsGoodHost m σ δ_enc q.2.1 ∧
  (∃ l : Fin L, IsEncTypical m σ P_lin p α δ_enc q.2.1 (q.1 i l)) ∧
  (∀ l : Fin L, IsEncTypical m σ P_lin p α δ_enc q.2.1 (q.1 i l) →
    IsGoodChannelNoise m σ P_lin p α δ_Z hp q.2.1 (q.1 i l) q.2.2) ∧
  (∀ (l : Fin L) (i' : Fin A) (l' : Fin L), (i', l') ≠ (i, l) →
    IsEncTypical m σ P_lin p α δ_enc q.2.1 (q.1 i l) →
    IsGoodChannelNoise m σ P_lin p α δ_Z hp q.2.1 (q.1 i l) q.2.2 →
    ¬ IsDecTypical m σ P_lin p α δ_Z hp
      (((1 - linScale σ P_lin) • q.2.1 +
        (q.1 i l - α • ((1 - linScale σ P_lin) • q.2.1))) + q.2.2) (q.1 i' l'))

/-- Measurability of the joint random-coding success event `GoodEvent`. -/
theorem measurableSet_goodEvent (m A L : ℕ) (σ P_lin p α δ_enc δ_Z : ℝ) (hp : 0 ≤ p)
    (i : Fin A) :
    MeasurableSet {q | GoodEvent m A L σ P_lin p α δ_enc δ_Z hp i q} := by
  have hev : ∀ (j : Fin A) (l : Fin L), Measurable
      (fun q : CodebookSpace m A L × (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) ↦
        q.1 j l) := fun j l ↦
    (measurable_pi_apply l).comp ((measurable_pi_apply j).comp measurable_fst)
  have hs : Measurable
      (fun q : CodebookSpace m A L × (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) ↦
        q.2.1) :=
    measurable_fst.comp measurable_snd
  have hz : Measurable
      (fun q : CodebookSpace m A L × (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) ↦
        q.2.2) :=
    measurable_snd.comp measurable_snd
  let Q := CodebookSpace m A L × (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m))
  have h1 : MeasurableSet {q : Q | IsGoodHost m σ δ_enc q.2.1} :=
    hs (measurableSet_isGoodHost m σ δ_enc)
  have henc : ∀ l : Fin L,
      MeasurableSet {q : Q | IsEncTypical m σ P_lin p α δ_enc q.2.1 (q.1 i l)} :=
    fun l ↦ (hs.prodMk (hev i l)) (measurableSet_isEncTypical_prod m σ P_lin p α δ_enc)
  have h2 :
      MeasurableSet {q : Q | ∃ l : Fin L, IsEncTypical m σ P_lin p α δ_enc q.2.1 (q.1 i l)} := by
    have : {q : Q | ∃ l : Fin L, IsEncTypical m σ P_lin p α δ_enc q.2.1 (q.1 i l)} =
        ⋃ l : Fin L, {q : Q | IsEncTypical m σ P_lin p α δ_enc q.2.1 (q.1 i l)} := by ext q; simp
    rw [this]; exact MeasurableSet.iUnion henc
  have hnoise : ∀ l : Fin L,
      MeasurableSet {q : Q | IsGoodChannelNoise m σ P_lin p α δ_Z hp q.2.1 (q.1 i l) q.2.2} :=
    fun l ↦ (hs.prodMk ((hev i l).prodMk hz))
      (measurableSet_isGoodChannelNoise_prod m σ P_lin p α δ_Z hp)
  have h3 : MeasurableSet
      {q : Q | ∀ l : Fin L, IsEncTypical m σ P_lin p α δ_enc q.2.1 (q.1 i l) →
        IsGoodChannelNoise m σ P_lin p α δ_Z hp q.2.1 (q.1 i l) q.2.2} := by
    have : {q : Q | ∀ l : Fin L, IsEncTypical m σ P_lin p α δ_enc q.2.1 (q.1 i l) →
        IsGoodChannelNoise m σ P_lin p α δ_Z hp q.2.1 (q.1 i l) q.2.2} =
        ⋂ l : Fin L, ({q : Q | IsEncTypical m σ P_lin p α δ_enc q.2.1 (q.1 i l)}ᶜ ∪
          {q : Q | IsGoodChannelNoise m σ P_lin p α δ_Z hp q.2.1 (q.1 i l) q.2.2}) := by
      ext q; simp [imp_iff_not_or]
    rw [this]; exact MeasurableSet.iInter fun l ↦ (henc l).compl.union (hnoise l)
  have h4 : MeasurableSet
      {q : Q | ∀ (l : Fin L) (i' : Fin A) (l' : Fin L), (i', l') ≠ (i, l) →
        IsEncTypical m σ P_lin p α δ_enc q.2.1 (q.1 i l) →
        IsGoodChannelNoise m σ P_lin p α δ_Z hp q.2.1 (q.1 i l) q.2.2 →
        ¬ IsDecTypical m σ P_lin p α δ_Z hp
          (((1 - linScale σ P_lin) • q.2.1 +
            (q.1 i l - α • ((1 - linScale σ P_lin) • q.2.1))) + q.2.2) (q.1 i' l')} := by
    have : {q : Q | ∀ (l : Fin L) (i' : Fin A) (l' : Fin L), (i', l') ≠ (i, l) →
        IsEncTypical m σ P_lin p α δ_enc q.2.1 (q.1 i l) →
        IsGoodChannelNoise m σ P_lin p α δ_Z hp q.2.1 (q.1 i l) q.2.2 →
        ¬ IsDecTypical m σ P_lin p α δ_Z hp
          (((1 - linScale σ P_lin) • q.2.1 +
            (q.1 i l - α • ((1 - linScale σ P_lin) • q.2.1))) + q.2.2) (q.1 i' l')} =
        ⋂ (l : Fin L) (i' : Fin A) (l' : Fin L),
          if (i', l') ≠ (i, l) then
            ({q : Q | IsEncTypical m σ P_lin p α δ_enc q.2.1 (q.1 i l)}ᶜ ∪
              {q : Q | IsGoodChannelNoise m σ P_lin p α δ_Z hp q.2.1 (q.1 i l) q.2.2}ᶜ ∪
              {q : Q | IsDecTypical m σ P_lin p α δ_Z hp
                (((1 - linScale σ P_lin) • q.2.1 +
                  (q.1 i l - α • ((1 - linScale σ P_lin) • q.2.1))) + q.2.2) (q.1 i' l')}ᶜ)
          else Set.univ := by
      ext q; simp only [Set.mem_ofPred_eq, Set.mem_iInter]; constructor
      · intro h l i' l'; split_ifs with hne
        · simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_ofPred_eq]
          by_cases h1 : IsEncTypical m σ P_lin p α δ_enc q.2.1 (q.1 i l)
          · by_cases h2 : IsGoodChannelNoise m σ P_lin p α δ_Z hp q.2.1 (q.1 i l) q.2.2
            · exact Or.inr (h l i' l' hne h1 h2)
            · exact Or.inl (Or.inr h2)
          · exact Or.inl (Or.inl h1)
        · exact Set.mem_univ _
      · intro h l i' l' hne h1 h2
        have hq := h l i' l'
        rw [ite_eq_left hne] at hq
        simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_ofPred_eq] at hq
        rcases hq with (hnot1 | hnot2) | hnot3
        · exact absurd h1 hnot1
        · exact absurd h2 hnot2
        · exact hnot3
    rw [this]
    refine MeasurableSet.iInter fun l ↦ MeasurableSet.iInter fun i' ↦
      MeasurableSet.iInter fun l' ↦ ?_
    split_ifs
    · have hy : Measurable
          (fun q : CodebookSpace m A L × (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) ↦
            ((1 - linScale σ P_lin) • q.2.1 +
              (q.1 i l - α • ((1 - linScale σ P_lin) • q.2.1))) + q.2.2) :=
        ((hs.const_smul (1 - linScale σ P_lin)).add
          ((hev i l).sub ((hs.const_smul (1 - linScale σ P_lin)).const_smul α))).add hz
      exact ((henc l).compl.union (hnoise l).compl).union
        (((hy.prodMk (hev i' l')) (measurableSet_isDecTypical_prod m σ P_lin p α δ_Z hp)).compl)
    · exact MeasurableSet.univ
  exact h1.inter (h2.inter (h3.inter h4))

/-- Deterministic decoding correctness and distortion bound on `GoodEvent`. -/
theorem goodEvent_consequences {m A L : ℕ} [NeZero A] {σ P_lin p α δ_enc δ_Z : ℝ}
    (hσ : 0 < σ) (hp : 0 < p) (hδ_enc : 0 < δ_enc) (hδ_Z : 0 < δ_Z)
    (hδ_le : δ_enc ≤ δ_Z) (hδZ1 : δ_Z ≤ 1)
    {C : CodebookSpace m A L} {i : Fin A}
    {s z : EuclideanSpace ℝ (Fin m)}
    (hgood : GoodEvent m A L σ P_lin p α δ_enc δ_Z hp.le i (C, s, z)) :
    (dpcDec m A L σ P_lin p α δ_Z hp.le C (dpcEnc m A L σ P_lin p α δ_enc C (i, s) + z)).1 = i ∧
    ‖dpcEnc m A L σ P_lin p α δ_enc C (i, s) -
        (dpcDec m A L σ P_lin p α δ_Z hp.le C
          (dpcEnc m A L σ P_lin p α δ_enc C (i, s) + z)).2‖ ^ 2 ≤
      (m : ℝ) * (dpcDistortion σ P_lin p α + scaleKDist σ P_lin p α * δ_Z) := by
  rcases hgood with ⟨hhost, ⟨l₀, hl₀⟩, hnoise_all, hdec_unique⟩
  let P_enc : Fin L → Prop := fun l ↦
    IsGoodHost m σ δ_enc s ∧ IsEncTypical m σ P_lin p α δ_enc s (C i l)
  have hlt_enc : pickNat L P_enc < L := exists_pickNat_lt ⟨l₀, hhost, hl₀⟩
  let l_star : Fin L := ⟨pickNat L P_enc, hlt_enc⟩
  have hl_star : IsEncTypical m σ P_lin p α δ_enc s (C i l_star) :=
    (pickNat_lt_imp (P := P_enc) hlt_enc).2
  have henc_eq : dpcEnc m A L σ P_lin p α δ_enc C (i, s) =
      (1 - linScale σ P_lin) • s + (C i l_star - α • ((1 - linScale σ P_lin) • s)) := by
    rw [dpcEnc_apply, dite_eq_left hlt_enc]
  have hz_star : IsGoodChannelNoise m σ P_lin p α δ_Z hp.le s (C i l_star) z :=
    hnoise_all l_star hl_star
  obtain ⟨_, hdec_star, hdist_star⟩ :=
    (channel_noise_good_prob hσ hp hδ_enc hδ_Z hδ_le hδZ1 hhost hl_star).2 z hz_star
  let y := dpcEnc m A L σ P_lin p α δ_enc C (i, s) + z
  have hy_dec_star : IsDecTypical m σ P_lin p α δ_Z hp.le y (C i l_star) := by
    dsimp only [y]; rw [henc_eq]; exact hdec_star
  let P_dec : Fin (A * L) → Prop := fun k ↦
    let p_idx := finProdFinEquiv.symm k
    IsDecTypical m σ P_lin p α δ_Z hp.le y (C p_idx.1 p_idx.2)
  have hex_dec : ∃ k : Fin (A * L), P_dec k := by
    refine ⟨finProdFinEquiv (i, l_star), ?_⟩
    dsimp only [P_dec]; rwa [Equiv.symm_apply_apply]
  have hlt_dec : pickNat (A * L) P_dec < A * L := exists_pickNat_lt hex_dec
  let k_star : Fin (A * L) := ⟨pickNat (A * L) P_dec, hlt_dec⟩
  have hk_star : IsDecTypical m σ P_lin p α δ_Z hp.le y (C (finProdFinEquiv.symm k_star).1
      (finProdFinEquiv.symm k_star).2) :=
    pickNat_lt_imp (P := P_dec) hlt_dec
  have hpair_eq : finProdFinEquiv.symm k_star = (i, l_star) := by
    by_contra hne
    have hnot := hdec_unique l_star (finProdFinEquiv.symm k_star).1
      (finProdFinEquiv.symm k_star).2 hne hl_star hz_star
    have hy_eq : ((1 - linScale σ P_lin) • s +
        (C i l_star - α • ((1 - linScale σ P_lin) • s))) + z = y := by
      dsimp only [y]; rw [henc_eq]
    rw [hy_eq] at hnot
    exact hnot hk_star
  have hdec_eq : dpcDec m A L σ P_lin p α δ_Z hp.le C y =
      (i, estCoeffV σ P_lin p α • C i l_star + estCoeffY σ P_lin p α • y) := by
    rw [dpcDec_apply, dite_eq_left hlt_dec]
    change ((finProdFinEquiv.symm k_star).1,
      estCoeffV σ P_lin p α • C (finProdFinEquiv.symm k_star).1
        (finProdFinEquiv.symm k_star).2 + estCoeffY σ P_lin p α • y) = _
    rw [hpair_eq]
  change (dpcDec m A L σ P_lin p α δ_Z hp.le C y).1 = i ∧
    ‖dpcEnc m A L σ P_lin p α δ_enc C (i, s) - (dpcDec m A L σ P_lin p α δ_Z hp.le C y).2‖ ^ 2 ≤ _
  rw [hdec_eq]
  refine ⟨rfl, ?_⟩
  dsimp only [y]
  rw [henc_eq]
  exact hdist_star

private lemma good_event_b4_single_prob {m A L : ℕ} {σ P_lin p α δ_enc δ_Z : ℝ}
    (hσ : 0 < σ) (hp : 0 < p) (hδ_enc : 0 < δ_enc) (hδ_Z : 0 < δ_Z)
    (hδ_le : δ_enc ≤ δ_Z) (hδZ1 : δ_Z ≤ 1)
    (μ_CB : Measure (CodebookSpace m A L))
    (μ_S μ_Z : Measure (EuclideanSpace ℝ (Fin m)))
    [IsProbabilityMeasure μ_CB] [IsProbabilityMeasure μ_S] [IsProbabilityMeasure μ_Z]
    {i i' : Fin A} {l l' : Fin L}
    (hind_triple : IndepFun
      (fun q : CodebookSpace m A L × (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) ↦
        (q.2.1, q.1 i l, q.2.2))
      (fun q ↦ q.1 i' l')
      (μ_CB.prod (μ_S.prod μ_Z)))
    (hmap_cb : μ_CB.map (fun C : CodebookSpace m A L ↦ C i' l') =
      iidGaussian m (varV σ P_lin p α hp.le)) :
    let v_V := varV σ P_lin p α hp.le
    let μ_prod := μ_CB.prod (μ_S.prod μ_Z)
    μ_prod.real {q | IsGoodHost m σ δ_enc q.2.1 ∧
      IsEncTypical m σ P_lin p α δ_enc q.2.1 (q.1 i l) ∧
      IsGoodChannelNoise m σ P_lin p α δ_Z hp.le q.2.1 (q.1 i l) q.2.2 ∧
      IsDecTypical m σ P_lin p α δ_Z hp.le
        (((1 - linScale σ P_lin) • q.2.1 +
          (q.1 i l - α • ((1 - linScale σ P_lin) • q.2.1))) + q.2.2) (q.1 i' l')} ≤
      ((dpcDenom σ P_lin p α / ((v_V : ℝ) * (varY σ P_lin p hp.le : ℝ))) ^ ((m : ℝ) / 2) *
        Real.exp ((m : ℝ) * (scaleCDec σ P_lin p α hp.le * δ_Z))) *
      μ_prod.real {q | IsGoodHost m σ δ_enc q.2.1 ∧
        IsEncTypical m σ P_lin p α δ_enc q.2.1 (q.1 i l)} := by
  intro v_V μ_prod
  have hev_il : Measurable (fun C : CodebookSpace m A L ↦ C i l) :=
    (measurable_pi_apply l).comp (measurable_pi_apply i)
  have hev_il' : Measurable (fun C : CodebookSpace m A L ↦ C i' l') :=
    (measurable_pi_apply l').comp (measurable_pi_apply i')
  let X := fun q : CodebookSpace m A L × (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) ↦
    (q.2.1, q.1 i l, q.2.2)
  let Y := fun q : CodebookSpace m A L × (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) ↦
    q.1 i' l'
  have hX : Measurable X :=
    (measurable_fst.comp measurable_snd).prodMk
      ((hev_il.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))
  have hY : Measurable Y := hev_il'.comp measurable_fst
  let A_set : Set (EuclideanSpace ℝ (Fin m) ×
      EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) :=
    {svz | IsGoodHost m σ δ_enc svz.1 ∧ IsEncTypical m σ P_lin p α δ_enc svz.1 svz.2.1 ∧
      IsGoodChannelNoise m σ P_lin p α δ_Z hp.le svz.1 svz.2.1 svz.2.2}
  let R_set : Set ((EuclideanSpace ℝ (Fin m) ×
      EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) ×
      EuclideanSpace ℝ (Fin m)) :=
    {p_pair | IsDecTypical m σ P_lin p α δ_Z hp.le
      (((1 - linScale σ P_lin) • p_pair.1.1 +
        (p_pair.1.2.1 - α • ((1 - linScale σ P_lin) • p_pair.1.1))) + p_pair.1.2.2)
      p_pair.2}
  have hA_meas : MeasurableSet A_set :=
    (measurable_fst (measurableSet_isGoodHost m σ δ_enc)).inter
      (((measurable_fst.prodMk (measurable_fst.comp measurable_snd))
        (measurableSet_isEncTypical_prod m σ P_lin p α δ_enc)).inter
        ((measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
          (measurable_snd.comp measurable_snd)))
          (measurableSet_isGoodChannelNoise_prod m σ P_lin p α δ_Z hp.le)))
  have hy_meas : Measurable
      (fun p_pair : (EuclideanSpace ℝ (Fin m) ×
        EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) ×
        EuclideanSpace ℝ (Fin m) ↦
        ((1 - linScale σ P_lin) • p_pair.1.1 +
          (p_pair.1.2.1 - α • ((1 - linScale σ P_lin) • p_pair.1.1))) + p_pair.1.2.2) := by
    have hadd : Measurable
        (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦ p.1 + p.2) :=
      measurable_add
    have hsub : Measurable
        (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦ p.1 - p.2) :=
      measurable_sub
    have hsmul1 : Measurable (fun x : EuclideanSpace ℝ (Fin m) ↦ (1 - linScale σ P_lin) • x) :=
      measurable_const_smul _
    have hsmul2 : Measurable (fun x : EuclideanSpace ℝ (Fin m) ↦ α • x) :=
      measurable_const_smul _
    have hs : Measurable
        (fun p_pair : (EuclideanSpace ℝ (Fin m) ×
          EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) ×
          EuclideanSpace ℝ (Fin m) ↦ p_pair.1.1) :=
      measurable_fst.comp measurable_fst
    have hv : Measurable
        (fun p_pair : (EuclideanSpace ℝ (Fin m) ×
          EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) ×
          EuclideanSpace ℝ (Fin m) ↦ p_pair.1.2.1) :=
      measurable_fst.comp (measurable_snd.comp measurable_fst)
    have hz : Measurable
        (fun p_pair : (EuclideanSpace ℝ (Fin m) ×
          EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) ×
          EuclideanSpace ℝ (Fin m) ↦ p_pair.1.2.2) :=
      measurable_snd.comp (measurable_snd.comp measurable_fst)
    have hst := hsmul1.comp hs
    have hu := hsub.comp (hv.prodMk (hsmul2.comp hst))
    exact hadd.comp ((hadd.comp (hst.prodMk hu)).prodMk hz)
  have hR_meas : MeasurableSet R_set :=
    (hy_meas.prodMk measurable_snd) (measurableSet_isDecTypical_prod m σ P_lin p α δ_Z hp.le)
  have hmap_Y : μ_prod.map Y = iidGaussian m v_V := by
    have hY_eq : Y = (fun C : CodebookSpace m A L ↦ C i' l') ∘ Prod.fst := rfl
    rw [hY_eq, ← Measure.map_map hev_il' measurable_fst, Measure.map_fst_prod,
      measure_univ, one_smul, hmap_cb]
  have hvV_pos := varV_pos (σ := σ) (P_lin := P_lin) hp α
  have hvY_pos := varY_pos (σ := σ) (P_lin := P_lin) hp
  have hD_pos : 0 < dpcDenom σ P_lin p α := dpcDenom_pos hp α
  let c_b4 := (dpcDenom σ P_lin p α / ((v_V : ℝ) * (varY σ P_lin p hp.le : ℝ))) ^
    ((m : ℝ) / 2) * Real.exp ((m : ℝ) * (scaleCDec σ P_lin p α hp.le * δ_Z))
  have hbound_nn : 0 ≤ c_b4 :=
    mul_nonneg (Real.rpow_nonneg (div_nonneg hD_pos.le (mul_nonneg hvV_pos.le hvY_pos.le)) _)
      (Real.exp_nonneg _)
  have hrel := indepFun_prob_mem_rel (μ := μ_prod) hX hY hind_triple hA_meas hR_meas
    (c := c_b4) hbound_nn
    (fun svz hsvz ↦ by
      rw [hmap_Y]
      dsimp only [A_set, R_set, Set.mem_ofPred_eq] at hsvz ⊢
      have hy_good := (channel_noise_good_prob hσ hp hδ_enc hδ_Z hδ_le hδZ1
        hsvz.1 hsvz.2.1).2 svz.2.2 hsvz.2.2
      exact dec_typical_prob_upper hp hy_good.1)
  have hset :
      {q : CodebookSpace m A L × (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) |
        IsGoodHost m σ δ_enc q.2.1 ∧
        IsEncTypical m σ P_lin p α δ_enc q.2.1 (q.1 i l) ∧
        IsGoodChannelNoise m σ P_lin p α δ_Z hp.le q.2.1 (q.1 i l) q.2.2 ∧
        IsDecTypical m σ P_lin p α δ_Z hp.le
          (((1 - linScale σ P_lin) • q.2.1 +
            (q.1 i l - α • ((1 - linScale σ P_lin) • q.2.1))) + q.2.2) (q.1 i' l')} =
      {q | X q ∈ A_set ∧ (X q, Y q) ∈ R_set} := by
    ext q; dsimp only [X, Y, A_set, R_set, Set.mem_ofPred_eq]; simp only [and_assoc]
  have hX_sub : {q | X q ∈ A_set} ⊆
      {q : CodebookSpace m A L × (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) |
        IsGoodHost m σ δ_enc q.2.1 ∧ IsEncTypical m σ P_lin p α δ_enc q.2.1 (q.1 i l)} := by
    intro q h
    dsimp only [X, A_set, Set.mem_ofPred_eq] at h ⊢
    exact ⟨h.1, h.2.1⟩
  rw [hset]
  have hfinal := hrel.trans (mul_le_mul_of_nonneg_left (measureReal_mono hX_sub) hbound_nn)
  dsimp only [c_b4] at hfinal
  exact hfinal

/-- Exponential upper bound on the complement of `GoodEvent` under the joint ensemble. -/
theorem good_event_compl_prob {m : ℕ} (hm1 : 1 ≤ m) {σ P_lin p α R δ_enc δ_Z : ℝ}
    (hσ : 0 < σ) (hp : 0 < p) (hR0 : 0 ≤ R)
    (hR : R < dpcRate σ P_lin p α) (hδ_enc : 0 < δ_enc) (hδ_Z : 0 < δ_Z)
    (hδ_le : δ_enc ≤ δ_Z) (hδZ1 : δ_Z ≤ 1)
    (hδ_enc_rate : 3 * scaleCEnc σ P_lin p α hp.le * δ_enc ≤
      scaleCZ σ P_lin p α δ_Z hp.le / 4)
    (hδZ_rate : (scaleCDec σ P_lin p α hp.le + 1) * δ_Z ≤
      ((dpcRate σ P_lin p α - R) * Real.log 2) / 2)
    (hm_tail : 4 * Real.exp (-(m : ℝ) *
      min (δ_enc ^ 2 / (4 * p * (p + δ_enc))) (δ_enc ^ 2 / (2 * p * (σ ^ 2 + 1)))) ≤ 1 / 2) :
    let A := messageCountPNat m R
    let v_V := varV σ P_lin p α hp.le
    let c_Z := scaleCZ σ P_lin p α δ_Z hp.le
    let L_real := 2 * ((v_V : ℝ) / p) ^ ((m : ℝ) / 2) *
      Real.exp ((m : ℝ) * (scaleCEnc σ P_lin p α hp.le * δ_enc + c_Z / 4))
    let L : ℕ+ := ⟨max 1 ⌈L_real⌉₊, by positivity⟩
    let c_decay := min (δ_enc ^ 2 / (4 * σ ^ 2 * (σ ^ 2 + δ_enc)))
      (min (c_Z / 4) (((dpcRate σ P_lin p α - R) * Real.log 2) / 2))
    0 < c_decay ∧
    ∀ i : Fin A,
      ((codebookMeasure m A L v_V).prod
        ((iidGaussian m ⟨σ ^ 2, sq_nonneg σ⟩).prod (iidGaussian m 1))).real
          {q | ¬ GoodEvent m A L σ P_lin p α δ_enc δ_Z hp.le i q} ≤
        67 * Real.exp (-(m : ℝ) * c_decay) := by
  intro A v_V c_Z L_real L c_decay
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hδ_enc1 : δ_enc ≤ 1 := hδ_le.trans hδZ1
  have hvV_pos := varV_pos (σ := σ) (P_lin := P_lin) hp α
  have hvY_pos := varY_pos (σ := σ) (P_lin := P_lin) hp
  have hD_pos : 0 < dpcDenom σ P_lin p α := by
    rw [dpcDenom_eq_explicit]
    have : 0 ≤ p * tildeSigma σ P_lin ^ 2 * (1 - α) ^ 2 := by positivity
    have : 0 ≤ α ^ 2 * tildeSigma σ P_lin ^ 2 := by positivity
    linarith
  have hcZ_pos : 0 < c_Z := scaleCZ_pos hp.le α hδ_Z
  have hcZ_le_quarter : c_Z ≤ δ_Z / 4 := by
    have h1 : c_Z ≤ δ_Z ^ 2 / (4 * 1 * (1 + δ_Z)) := min_le_left _ _
    have h2 : δ_Z ^ 2 / (4 * 1 * (1 + δ_Z)) ≤ δ_Z / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    exact h1.trans h2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hc_decay_pos : 0 < c_decay :=
    lt_min (by positivity) (lt_min (by positivity) (by nlinarith))
  refine ⟨hc_decay_pos, fun i ↦ ?_⟩
  let μ_CB := codebookMeasure m A L v_V
  let μ_S := iidGaussian m ⟨σ ^ 2, sq_nonneg σ⟩
  let μ_Z := iidGaussian m 1
  let _ : IsProbabilityMeasure μ_S := instIsProbabilityMeasureIidGaussian m _
  let _ : IsProbabilityMeasure μ_Z := instIsProbabilityMeasureIidGaussian m 1
  let μ_SZ := μ_S.prod μ_Z
  let μ_prod := μ_CB.prod μ_SZ
  have hexp_decay : ∀ {c : ℝ}, c_decay ≤ c →
      Real.exp (-(m : ℝ) * c) ≤ Real.exp (-(m : ℝ) * c_decay) := by
    intro c hc; rw [neg_mul, neg_mul]
    exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hc hm))
  have hA_le : (A : ℝ) ≤ 2 * (2 : ℝ) ^ ((m : ℝ) * R) := by
    have h1 := messageCount_le_rpow_add_one m R
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ ((m : ℝ) * R) :=
      Real.one_le_rpow one_le_two (mul_nonneg hm hR0)
    change (messageCount m R : ℝ) ≤ _; linarith
  have hvV_ge_p : p ≤ (v_V : ℝ) := by
    dsimp only [v_V]; rw [varV_coe]
    linarith [mul_nonneg (sq_nonneg α) (sq_nonneg (tildeSigma σ P_lin))]
  have hL_real_ge2 : 2 ≤ L_real := by
    have h1 : 1 ≤ ((v_V : ℝ) / p) ^ ((m : ℝ) / 2) :=
      Real.one_le_rpow ((one_le_div hp).mpr hvV_ge_p) (by positivity)
    have h2 : 1 ≤ Real.exp ((m : ℝ) * (scaleCEnc σ P_lin p α hp.le * δ_enc + c_Z / 4)) :=
      Real.one_le_exp (by have := (scaleCEnc_pos (σ := σ) (P_lin := P_lin) hp α).le; positivity)
    dsimp only [L_real]
    nlinarith
  have hL_ge : L_real ≤ (L : ℝ) := by
    have hceil : L_real ≤ (⌈L_real⌉₊ : ℝ) := Nat.le_ceil L_real
    have hmax : (⌈L_real⌉₊ : ℝ) ≤ (max 1 ⌈L_real⌉₊ : ℕ) := Nat.cast_le.mpr (le_max_right _ _)
    exact hceil.trans hmax
  have hL_le : (L : ℝ) ≤ 2 * L_real := by
    have hceil_pos : 1 ≤ ⌈L_real⌉₊ :=
      Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by linarith)).ne'
    have hmax : (L : ℕ) = ⌈L_real⌉₊ := max_eq_right hceil_pos
    have hlt := Nat.ceil_lt_add_one (by linarith : 0 ≤ L_real)
    have hcast : (L : ℝ) = (⌈L_real⌉₊ : ℝ) := by exact_mod_cast hmax
    linarith
  let B₁ : Set (CodebookSpace m A L × (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m))) :=
    {q | ¬ IsGoodHost m σ δ_enc q.2.1}
  let B₂ : Set (CodebookSpace m A L × (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m))) :=
    {q | IsGoodHost m σ δ_enc q.2.1 ∧
      ∀ l : Fin L, ¬ IsEncTypical m σ P_lin p α δ_enc q.2.1 (q.1 i l)}
  let B₃ : Fin L →
      Set (CodebookSpace m A L × (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m))) :=
    fun l ↦ {q | IsGoodHost m σ δ_enc q.2.1 ∧
      IsEncTypical m σ P_lin p α δ_enc q.2.1 (q.1 i l) ∧
      ¬ IsGoodChannelNoise m σ P_lin p α δ_Z hp.le q.2.1 (q.1 i l) q.2.2}
  let B₄ : Fin L → Fin A → Fin L →
      Set (CodebookSpace m A L × (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m))) :=
    fun l i' l' ↦ {q | IsGoodHost m σ δ_enc q.2.1 ∧
      IsEncTypical m σ P_lin p α δ_enc q.2.1 (q.1 i l) ∧
      IsGoodChannelNoise m σ P_lin p α δ_Z hp.le q.2.1 (q.1 i l) q.2.2 ∧
      IsDecTypical m σ P_lin p α δ_Z hp.le
        (((1 - linScale σ P_lin) • q.2.1 +
          (q.1 i l - α • ((1 - linScale σ P_lin) • q.2.1))) + q.2.2) (q.1 i' l')}
  let B₄_flat : Fin (L * (A * L)) →
      Set (CodebookSpace m A L × (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m))) :=
    fun k ↦
      let p₁ := finProdFinEquiv.symm k
      let p₂ := finProdFinEquiv.symm p₁.2
      if (p₂.1, p₂.2) ≠ (i, p₁.1) then B₄ p₁.1 p₂.1 p₂.2 else ∅
  have hsub : {q | ¬ GoodEvent m A L σ P_lin p α δ_enc δ_Z hp.le i q} ⊆
      (B₁ ∪ B₂) ∪ ((⋃ l : Fin L, B₃ l) ∪ (⋃ k : Fin (L * (A * L)), B₄_flat k)) := by
    intro q hq
    simp only [Set.mem_ofPred_eq, GoodEvent, not_and_or, not_exists, not_forall, not_not,
      Set.mem_union, Set.mem_iUnion, B₁, B₂, B₃, B₄_flat] at hq ⊢
    rcases hq with h1 | h2 | ⟨l, hl, h3⟩ | ⟨l, i', l', hne, hl, hz, h4⟩
    · exact Or.inl (Or.inl h1)
    · by_cases hh : IsGoodHost m σ δ_enc q.2.1
      · exact Or.inl (Or.inr ⟨hh, h2⟩)
      · exact Or.inl (Or.inl hh)
    · by_cases hh : IsGoodHost m σ δ_enc q.2.1
      · exact Or.inr (Or.inl ⟨l, hh, hl, h3⟩)
      · exact Or.inl (Or.inl hh)
    · by_cases hh : IsGoodHost m σ δ_enc q.2.1
      · refine Or.inr (Or.inr ⟨finProdFinEquiv (l, finProdFinEquiv (i', l')), ?_⟩)
        simp only [Equiv.symm_apply_apply]
        rw [ite_eq_left hne]; exact ⟨hh, hl, hz, h4⟩
      · exact Or.inl (Or.inl hh)
  have hB₁ : μ_prod.real B₁ ≤ 2 * Real.exp (-(m : ℝ) * c_decay) := by
    have hpre : B₁ =
        Set.univ ×ˢ ({s | (m : ℝ) * δ_enc < |‖s‖ ^ 2 - (m : ℝ) * σ ^ 2|} ×ˢ Set.univ) := by
      ext q; simp [B₁, isGoodHost_iff]
    have hsub1 : {s : EuclideanSpace ℝ (Fin m) | (m : ℝ) * δ_enc < |‖s‖ ^ 2 - (m : ℝ) * σ ^ 2|} ⊆
        {s | (m : ℝ) * δ_enc ≤ |‖s‖ ^ 2 - (m : ℝ) * σ ^ 2|} :=
      fun _ h ↦ show (m : ℝ) * δ_enc ≤ _ from le_of_lt h
    rw [hpre, Measure.real, Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ,
      one_mul, mul_one, ← Measure.real]
    have ht := (measureReal_mono (μ := μ_S) hsub1).trans
      (iidGaussian_norm_sq_tail m (sq_pos_of_pos hσ) hδ_enc)
    have he := hexp_decay (min_le_left _ _)
    linarith
  have hB₂ : μ_prod.real B₂ ≤ Real.exp (-(m : ℝ) * c_decay) := by
    let B₂' : Set (CodebookSpace m A L × EuclideanSpace ℝ (Fin m)) :=
      {cs | IsGoodHost m σ δ_enc cs.2 ∧
        ∀ l : Fin L, ¬ IsEncTypical m σ P_lin p α δ_enc cs.2 (cs.1 i l)}
    have hev : ∀ l : Fin L, Measurable (fun C : CodebookSpace m A L ↦ C i l) :=
      fun l ↦ (measurable_pi_apply l).comp (measurable_pi_apply i)
    have hB₂'_meas : MeasurableSet B₂' := by
      have h_eq : B₂' = (Prod.snd ⁻¹' {s | IsGoodHost m σ δ_enc s}) ∩
          ⋂ l : Fin L, ((fun cs : CodebookSpace m A L × EuclideanSpace ℝ (Fin m) ↦
            (cs.2, cs.1 i l)) ⁻¹' {q | IsEncTypical m σ P_lin p α δ_enc q.1 q.2})ᶜ := by
        ext cs; simp [B₂']
      rw [h_eq]
      exact (measurable_snd (measurableSet_isGoodHost m σ δ_enc)).inter
        (MeasurableSet.iInter fun l ↦ MeasurableSet.compl
          ((measurable_snd.prodMk ((hev l).comp measurable_fst))
            (measurableSet_isEncTypical_prod m σ P_lin p α δ_enc)))
    have hpre2 : B₂ = (fun q : CodebookSpace m A L ×
        (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) ↦ (q.1, q.2.1)) ⁻¹' B₂' := rfl
    have hmp2 : MeasurePreserving
        (fun q : CodebookSpace m A L × (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) ↦
          (q.1, q.2.1)) μ_prod (μ_CB.prod μ_S) :=
      (MeasurePreserving.id μ_CB).prod measurePreserving_fst
    rw [hpre2, Measure.real, hmp2.measure_preimage hB₂'_meas.nullMeasurableSet, ← Measure.real]
    have hsw : (μ_CB.prod μ_S).real B₂' =
        (μ_S.prod μ_CB).real {sc | IsGoodHost m σ δ_enc sc.1 ∧
          ∀ l : Fin L, ¬ IsEncTypical m σ P_lin p α δ_enc sc.1 (sc.2 i l)} := by
      rw [Measure.real, Measure.real, ← Measure.prod_swap (μ := μ_S) (ν := μ_CB),
        Measure.map_apply measurable_swap hB₂'_meas]
      rfl
    rw [hsw]
    have hind_id := indepFun_prod_comp (μ := μ_S) (ν := μ_CB) measurable_id measurable_id
    have hR_meas : MeasurableSet
        {sc : EuclideanSpace ℝ (Fin m) × CodebookSpace m A L |
          ∀ l : Fin L, ¬ IsEncTypical m σ P_lin p α δ_enc sc.1 (sc.2 i l)} := by
      have h_eq : {sc : EuclideanSpace ℝ (Fin m) × CodebookSpace m A L |
          ∀ l : Fin L, ¬ IsEncTypical m σ P_lin p α δ_enc sc.1 (sc.2 i l)} =
          ⋂ l : Fin L, ((fun sc : EuclideanSpace ℝ (Fin m) × CodebookSpace m A L ↦
            (sc.1, sc.2 i l)) ⁻¹' {q | IsEncTypical m σ P_lin p α δ_enc q.1 q.2})ᶜ := by
        ext sc; simp
      rw [h_eq]
      exact MeasurableSet.iInter fun l ↦ MeasurableSet.compl
        ((measurable_fst.prodMk ((hev l).comp measurable_snd))
          (measurableSet_isEncTypical_prod m σ P_lin p α δ_enc))
    have hrel := indepFun_prob_mem_rel (μ := μ_S.prod μ_CB)
      measurable_fst measurable_snd hind_id (measurableSet_isGoodHost m σ δ_enc) hR_meas
      (Real.exp_nonneg (-(m : ℝ) * (c_Z / 4)))
      (c := Real.exp (-(m : ℝ) * (c_Z / 4)))
      (fun s hs ↦ by
        have hmap_cb : (μ_S.prod μ_CB).map Prod.snd = μ_CB := by
          rw [Measure.map_snd_prod, measure_univ, one_smul]
        rw [hmap_cb]
        change (codebookMeasure m A L (varV σ P_lin p α hp.le)).real
          {C | ∀ l : Fin L, ¬ IsEncTypical m σ P_lin p α δ_enc s (C i l)} ≤ _
        have h1 := prob_no_enc_typical_le (A := A) (L := L) (σ := σ) (P_lin := P_lin) (α := α)
          (δ := δ_enc) hp.le (s := s) i
        have h2 := (enc_typical_prob_bounds (P_lin := P_lin) (α := α) hσ hp hδ_enc hδ_enc1 hs).2
        have hhalf : 1 / 2 ≤ 1 - 4 * Real.exp (-(m : ℝ) *
            min (δ_enc ^ 2 / (4 * p * (p + δ_enc))) (δ_enc ^ 2 / (2 * p * (σ ^ 2 + 1)))) := by
          linarith
        set μ_enc := (iidGaussian m v_V).real {v | IsEncTypical m σ P_lin p α δ_enc s v}
        have henc_ge : (1 / 2) * (p / (v_V : ℝ)) ^ ((m : ℝ) / 2) *
            Real.exp (-(m : ℝ) * (scaleCEnc σ P_lin p α hp.le * δ_enc)) ≤ μ_enc := by
          calc _ ≤ (1 - 4 * Real.exp (-(m : ℝ) *
                  min (δ_enc ^ 2 / (4 * p * (p + δ_enc))) (δ_enc ^ 2 / (2 * p * (σ ^ 2 + 1))))) *
                (p / (v_V : ℝ)) ^ ((m : ℝ) / 2) *
                Real.exp (-(m : ℝ) * (scaleCEnc σ P_lin p α hp.le * δ_enc)) := by gcongr
            _ ≤ μ_enc := h2
        have hL_prod : Real.exp ((m : ℝ) * (c_Z / 4)) ≤ (L : ℝ) * μ_enc := by
          have hrpow : ((v_V : ℝ) / p) ^ ((m : ℝ) / 2) *
              (p / (v_V : ℝ)) ^ ((m : ℝ) / 2) = 1 := by
            rw [← Real.mul_rpow (by positivity) (by positivity),
              div_mul_div_cancel₀ hp.ne', div_self hvV_pos.ne', Real.one_rpow]
          have hexp_c : Real.exp ((m : ℝ) * (scaleCEnc σ P_lin p α hp.le * δ_enc + c_Z / 4)) *
              Real.exp (-(m : ℝ) * (scaleCEnc σ P_lin p α hp.le * δ_enc)) =
              Real.exp ((m : ℝ) * (c_Z / 4)) := by
            rw [← Real.exp_add]; congr 1; ring
          calc Real.exp ((m : ℝ) * (c_Z / 4))
              = L_real * ((1 / 2) * (p / (v_V : ℝ)) ^ ((m : ℝ) / 2) *
                  Real.exp (-(m : ℝ) * (scaleCEnc σ P_lin p α hp.le * δ_enc))) := by
                dsimp only [L_real]
                calc _ = (((v_V : ℝ) / p) ^ ((m : ℝ) / 2) * (p / (v_V : ℝ)) ^ ((m : ℝ) / 2)) *
                      (Real.exp ((m : ℝ) * (scaleCEnc σ P_lin p α hp.le * δ_enc + c_Z / 4)) *
                        Real.exp (-(m : ℝ) * (scaleCEnc σ P_lin p α hp.le * δ_enc))) := by
                      rw [hrpow, hexp_c, one_mul]
                  _ = _ := by ring
            _ ≤ (L : ℝ) * μ_enc := mul_le_mul hL_ge henc_ge (by positivity) (by positivity)
        have hge_m : (m : ℝ) * (c_Z / 4) ≤ Real.exp ((m : ℝ) * (c_Z / 4)) := by
          linarith [Real.add_one_le_exp ((m : ℝ) * (c_Z / 4))]
        refine h1.trans (Real.exp_le_exp.mpr ?_)
        linarith)
    have hmul1 : Real.exp (-(m : ℝ) * (c_Z / 4)) *
        (μ_S.prod μ_CB).real {sc | IsGoodHost m σ δ_enc sc.1} ≤ Real.exp (-(m : ℝ) * (c_Z / 4)) :=
      mul_le_of_le_one_right (Real.exp_nonneg _) measureReal_le_one
    have he := hexp_decay ((min_le_right _ _).trans (min_le_left _ _))
    exact (hrel.trans hmul1).trans he
  have henc_pair : ∀ l : Fin L,
      μ_prod.real {q | IsGoodHost m σ δ_enc q.2.1 ∧
        IsEncTypical m σ P_lin p α δ_enc q.2.1 (q.1 i l)} ≤
        (p / (v_V : ℝ)) ^ ((m : ℝ) / 2) *
          Real.exp ((m : ℝ) * (scaleCEnc σ P_lin p α hp.le * δ_enc)) := by
    intro l
    have hev : Measurable (fun C : CodebookSpace m A L ↦ C i l) :=
      (measurable_pi_apply l).comp (measurable_pi_apply i)
    have h1 : μ_prod.real {q | IsGoodHost m σ δ_enc q.2.1 ∧
        IsEncTypical m σ P_lin p α δ_enc q.2.1 (q.1 i l)} =
        (μ_S.prod (iidGaussian m v_V)).real
          {sv | IsGoodHost m σ δ_enc sv.1 ∧ IsEncTypical m σ P_lin p α δ_enc sv.1 sv.2} := by
      have hmp_s : MeasurePreserving
          (fun q : CodebookSpace m A L × (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) ↦
            q.2.1) μ_prod μ_S :=
        measurePreserving_fst.comp measurePreserving_snd
      have hmp_c : MeasurePreserving (fun C : CodebookSpace m A L ↦ C i l) μ_CB
          (iidGaussian m v_V) :=
        (measurePreserving_eval (fun _ : Fin L ↦ iidGaussian m v_V) l).comp
          (measurePreserving_eval
            (fun _ : Fin A ↦ Measure.pi (fun _ : Fin L ↦ iidGaussian m v_V)) i)
      have hind_sc : IndepFun
          (fun q : CodebookSpace m A L × (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) ↦
            q.2.1)
          (fun q ↦ q.1 i l) μ_prod :=
        (indepFun_prod_comp (μ := μ_CB) (ν := μ_SZ) hev measurable_fst).symm
      have hev_prod : Measurable
          (fun q : CodebookSpace m A L × (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) ↦
            q.1 i l) := hev.comp measurable_fst
      have hmap_pair : μ_prod.map
          (fun q : CodebookSpace m A L × (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) ↦
            (q.2.1, q.1 i l)) =
          μ_S.prod (iidGaussian m v_V) := by
        rw [(indepFun_iff_map_prod_eq_prod_map_map hmp_s.measurable.aemeasurable
          hev_prod.aemeasurable).mp hind_sc, hmp_s.map_eq]
        congr 1
        have hcomp : (fun q : CodebookSpace m A L ×
            (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) ↦ q.1 i l) =
            (fun C : CodebookSpace m A L ↦ C i l) ∘ Prod.fst := rfl
        rw [hcomp, ← Measure.map_map hev measurable_fst, Measure.map_fst_prod,
          measure_univ, one_smul, hmp_c.map_eq]
      have hset_meas : MeasurableSet
          {sv : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) |
            IsGoodHost m σ δ_enc sv.1 ∧ IsEncTypical m σ P_lin p α δ_enc sv.1 sv.2} :=
        (measurable_fst (measurableSet_isGoodHost m σ δ_enc)).inter
          (measurableSet_isEncTypical_prod m σ P_lin p α δ_enc)
      rw [Measure.real, Measure.real, ← hmap_pair,
        Measure.map_apply (hmp_s.measurable.prodMk hev_prod) hset_meas]
      rfl
    rw [h1]
    have hind_sv :=
      indepFun_prod_comp (μ := μ_S) (ν := iidGaussian m v_V) measurable_id measurable_id
    have hrel := indepFun_prob_mem_rel (μ := μ_S.prod (iidGaussian m v_V))
      measurable_fst measurable_snd hind_sv (measurableSet_isGoodHost m σ δ_enc)
      (measurableSet_isEncTypical_prod m σ P_lin p α δ_enc) (by positivity)
      (c := (p / (v_V : ℝ)) ^ ((m : ℝ) / 2) *
        Real.exp ((m : ℝ) * (scaleCEnc σ P_lin p α hp.le * δ_enc)))
      (fun s hs ↦ by
        have hmap_v : (μ_S.prod (iidGaussian m v_V)).map Prod.snd = iidGaussian m v_V :=
          Measure.map_snd_prod.trans (by simp)
        rw [hmap_v]
        change (iidGaussian m (varV σ P_lin p α hp.le)).real
          {v | IsEncTypical m σ P_lin p α δ_enc s v} ≤ _
        exact (enc_typical_prob_bounds hσ hp hδ_enc hδ_enc1 hs).1)
    exact hrel.trans (mul_le_of_le_one_right (by positivity) measureReal_le_one)
  have hB₃ : μ_prod.real (⋃ l : Fin L, B₃ l) ≤ 32 * Real.exp (-(m : ℝ) * c_decay) := by
    have hB₃_l : ∀ l : Fin L, μ_prod.real (B₃ l) ≤
        8 * Real.exp (-(m : ℝ) * c_Z) *
          ((p / (v_V : ℝ)) ^ ((m : ℝ) / 2) *
            Real.exp ((m : ℝ) * (scaleCEnc σ P_lin p α hp.le * δ_enc))) := by
      intro l
      have hev : Measurable (fun C : CodebookSpace m A L ↦ C i l) :=
        (measurable_pi_apply l).comp (measurable_pi_apply i)
      let X := fun q : CodebookSpace m A L × (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) ↦
        (q.2.1, q.1 i l)
      let Y := fun q : CodebookSpace m A L × (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) ↦
        q.2.2
      have hX : Measurable X :=
        (measurable_fst.comp measurable_snd).prodMk (hev.comp measurable_fst)
      have hY : Measurable Y := measurable_snd.comp measurable_snd
      have hind_XY : IndepFun X Y μ_prod := by
        have h1 : IndepFun
            (fun p : (CodebookSpace m A L × EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin m) ↦
              (p.1.2, p.1.1 i l))
            (fun p ↦ p.2)
            ((μ_CB.prod μ_S).prod μ_Z) :=
          indepFun_prod_comp (μ := μ_CB.prod μ_S) (ν := μ_Z)
            (measurable_snd.prodMk (hev.comp measurable_fst)) measurable_id
        let e := (MeasurableEquiv.prodAssoc (α := CodebookSpace m A L)
          (β := EuclideanSpace ℝ (Fin m)) (γ := EuclideanSpace ℝ (Fin m))).symm
        have hmp_e : MeasurePreserving e μ_prod ((μ_CB.prod μ_S).prod μ_Z) :=
          (measurePreserving_prodAssoc μ_CB μ_S μ_Z).symm
        let X' := fun p : (CodebookSpace m A L × EuclideanSpace ℝ (Fin m)) ×
          EuclideanSpace ℝ (Fin m) ↦ (p.1.2, p.1.1 i l)
        let Y' := fun p : (CodebookSpace m A L × EuclideanSpace ℝ (Fin m)) ×
          EuclideanSpace ℝ (Fin m) ↦ p.2
        have hX' : Measurable X' :=
          (measurable_snd.comp measurable_fst).prodMk
            (hev.comp (measurable_fst.comp measurable_fst))
        rw [indepFun_iff_measure_inter_preimage_eq_mul]
        intro s t hs ht
        have heq_s : X ⁻¹' s = e ⁻¹' (X' ⁻¹' s) := rfl
        have heq_t : Y ⁻¹' t = e ⁻¹' (Y' ⁻¹' t) := rfl
        rw [heq_s, heq_t, ← Set.preimage_inter,
          hmp_e.measure_preimage ((hX' hs).inter (measurable_snd ht)).nullMeasurableSet,
          hmp_e.measure_preimage (hX' hs).nullMeasurableSet,
          hmp_e.measure_preimage (measurable_snd ht).nullMeasurableSet]
        exact (indepFun_iff_measure_inter_preimage_eq_mul.mp h1) s t hs ht
      have hA_meas : MeasurableSet
          {sv : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) |
            IsGoodHost m σ δ_enc sv.1 ∧ IsEncTypical m σ P_lin p α δ_enc sv.1 sv.2} :=
        (measurable_fst (measurableSet_isGoodHost m σ δ_enc)).inter
          (measurableSet_isEncTypical_prod m σ P_lin p α δ_enc)
      have hR_meas : MeasurableSet
          {q : (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin m) |
            ¬ IsGoodChannelNoise m σ P_lin p α δ_Z hp.le q.1.1 q.1.2 q.2} :=
        MeasurableSet.compl (((measurable_fst.comp measurable_fst).prodMk
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
          (measurableSet_isGoodChannelNoise_prod m σ P_lin p α δ_Z hp.le))
      have hmap_Y : μ_prod.map Y = μ_Z := by
        have hY_eq : Y = Prod.snd ∘ Prod.snd := rfl
        rw [hY_eq, ← Measure.map_map measurable_snd measurable_snd, Measure.map_snd_prod,
          measure_univ, one_smul, Measure.map_snd_prod, measure_univ, one_smul]
      have hrel := indepFun_prob_mem_rel (μ := μ_prod) hX hY hind_XY hA_meas hR_meas
        (c := 8 * Real.exp (-(m : ℝ) * c_Z)) (by positivity)
        (fun sv hsv ↦ by
          rw [hmap_Y]
          dsimp only [μ_Z]
          exact (channel_noise_good_prob hσ hp hδ_enc hδ_Z hδ_le hδZ1 hsv.1 hsv.2).1)
      have hset : B₃ l = {q | X q ∈ {sv | IsGoodHost m σ δ_enc sv.1 ∧
          IsEncTypical m σ P_lin p α δ_enc sv.1 sv.2} ∧ (X q, Y q) ∈
          {q | ¬ IsGoodChannelNoise m σ P_lin p α δ_Z hp.le q.1.1 q.1.2 q.2}} := by
        ext q; dsimp only [B₃, X, Y]; simp only [Set.mem_ofPred_eq, and_assoc]
      rw [hset]
      exact hrel.trans (mul_le_mul_of_nonneg_left (henc_pair l) (by positivity))
    have hsum : μ_prod.real (⋃ l : Fin L, B₃ l) ≤
        (L : ℝ) * (8 * Real.exp (-(m : ℝ) * c_Z) *
          ((p / (v_V : ℝ)) ^ ((m : ℝ) / 2) *
            Real.exp ((m : ℝ) * (scaleCEnc σ P_lin p α hp.le * δ_enc)))) := by
      refine (measureReal_iUnion_fintype_le B₃).trans ?_
      refine (Finset.sum_le_card_nsmul _ _ _ fun l _ ↦ hB₃_l l).trans_eq ?_
      rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hL_mul := mul_le_mul_of_nonneg_right hL_le (by positivity :
      0 ≤ 8 * Real.exp (-(m : ℝ) * c_Z) *
        ((p / (v_V : ℝ)) ^ ((m : ℝ) / 2) *
          Real.exp ((m : ℝ) * (scaleCEnc σ P_lin p α hp.le * δ_enc))))
    have hrpow : ((v_V : ℝ) / p) ^ ((m : ℝ) / 2) * (p / (v_V : ℝ)) ^ ((m : ℝ) / 2) = 1 := by
      rw [← Real.mul_rpow (by positivity) (by positivity),
        div_mul_div_cancel₀ hp.ne', div_self hvV_pos.ne', Real.one_rpow]
    have hexp_simp : Real.exp ((m : ℝ) * (scaleCEnc σ P_lin p α hp.le * δ_enc + c_Z / 4)) *
        Real.exp (-(m : ℝ) * c_Z) *
        Real.exp ((m : ℝ) * (scaleCEnc σ P_lin p α hp.le * δ_enc)) =
        Real.exp (-(m : ℝ) * (3 * c_Z / 4 - 2 * scaleCEnc σ P_lin p α hp.le * δ_enc)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hexp_le : Real.exp (-(m : ℝ) * (3 * c_Z / 4 - 2 * scaleCEnc σ P_lin p α hp.le * δ_enc)) ≤
        Real.exp (-(m : ℝ) * c_decay) := by
      apply hexp_decay
      have hc1 : c_decay ≤ c_Z / 4 := (min_le_right _ _).trans (min_le_left _ _)
      have hsc_nn : 0 ≤ scaleCEnc σ P_lin p α hp.le * δ_enc :=
        mul_nonneg (scaleCEnc_pos (σ := σ) (P_lin := P_lin) hp α).le hδ_enc.le
      linarith
    calc μ_prod.real (⋃ l : Fin L, B₃ l)
        ≤ (2 * L_real) * (8 * Real.exp (-(m : ℝ) * c_Z) *
            ((p / (v_V : ℝ)) ^ ((m : ℝ) / 2) *
              Real.exp ((m : ℝ) * (scaleCEnc σ P_lin p α hp.le * δ_enc)))) := hsum.trans hL_mul
      _ = 32 * (((v_V : ℝ) / p) ^ ((m : ℝ) / 2) * (p / (v_V : ℝ)) ^ ((m : ℝ) / 2)) *
            (Real.exp ((m : ℝ) * (scaleCEnc σ P_lin p α hp.le * δ_enc + c_Z / 4)) *
              Real.exp (-(m : ℝ) * c_Z) *
              Real.exp ((m : ℝ) * (scaleCEnc σ P_lin p α hp.le * δ_enc))) := by
            dsimp only [L_real]; ring
      _ = 32 * Real.exp (-(m : ℝ) * (3 * c_Z / 4 - 2 * scaleCEnc σ P_lin p α hp.le * δ_enc)) := by
            rw [hrpow, hexp_simp, mul_one]
      _ ≤ 32 * Real.exp (-(m : ℝ) * c_decay) := by gcongr
  have hB₄ : μ_prod.real (⋃ k : Fin (L * (A * L)), B₄_flat k) ≤
      32 * Real.exp (-(m : ℝ) * c_decay) := by
    let p_enc_b := (p / (v_V : ℝ)) ^ ((m : ℝ) / 2) *
      Real.exp ((m : ℝ) * (scaleCEnc σ P_lin p α hp.le * δ_enc))
    let p_dec_b := (dpcDenom σ P_lin p α /
        ((v_V : ℝ) * (varY σ P_lin p hp.le : ℝ))) ^ ((m : ℝ) / 2) *
      Real.exp ((m : ℝ) * (scaleCDec σ P_lin p α hp.le * δ_Z))
    have hp_dec_nn : 0 ≤ p_dec_b := mul_nonneg
      (Real.rpow_nonneg (div_nonneg hD_pos.le (mul_nonneg hvV_pos.le hvY_pos.le)) _)
      (Real.exp_nonneg _)
    have hB₄_single : ∀ (l : Fin L) (i' : Fin A) (l' : Fin L), (i', l') ≠ (i, l) →
        μ_prod.real (B₄ l i' l') ≤ p_dec_b * p_enc_b := fun l i' l' hne ↦
      (good_event_b4_single_prob hσ hp hδ_enc hδ_Z hδ_le hδZ1 μ_CB μ_S μ_Z
        (indepFun_triple_codebook m A L v_V μ_S μ_Z hne)
        (by
          dsimp only [μ_CB]
          rw [codebookMeasure_def]
          exact ((measurePreserving_eval (fun _ : Fin L ↦ iidGaussian m v_V) l').comp
            (measurePreserving_eval
              (fun _ : Fin A ↦ Measure.pi (fun _ : Fin L ↦ iidGaussian m v_V)) i')).map_eq)).trans
        (mul_le_mul_of_nonneg_left (henc_pair l) hp_dec_nn)
    have hsum : μ_prod.real (⋃ k : Fin (L * (A * L)), B₄_flat k) ≤
        ((L : ℝ) * ((A : ℝ) * (L : ℝ))) * (p_dec_b * p_enc_b) := by
      refine (measureReal_iUnion_fintype_le B₄_flat).trans ?_
      refine (Finset.sum_le_card_nsmul Finset.univ (fun k ↦ μ_prod.real (B₄_flat k))
        (p_dec_b * p_enc_b) fun k _ ↦ ?_).trans_eq ?_
      · dsimp only [B₄_flat]
        split_ifs with hne
        · exact hB₄_single _ _ _ hne
        · rw [measureReal_empty]; positivity
      · rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_mul]
    have hcount_le : (L : ℝ) * ((A : ℝ) * (L : ℝ)) ≤
        32 * (2 : ℝ) ^ ((m : ℝ) * R) * (((v_V : ℝ) / p) ^ ((m : ℝ) / 2)) ^ 2 *
          Real.exp ((m : ℝ) * (2 * scaleCEnc σ P_lin p α hp.le * δ_enc + c_Z / 2)) := by
      have hexp2 : Real.exp ((m : ℝ) * (scaleCEnc σ P_lin p α hp.le * δ_enc + c_Z / 4)) *
          Real.exp ((m : ℝ) * (scaleCEnc σ P_lin p α hp.le * δ_enc + c_Z / 4)) =
          Real.exp ((m : ℝ) * (2 * scaleCEnc σ P_lin p α hp.le * δ_enc + c_Z / 2)) := by
        rw [← Real.exp_add]; congr 1; ring
      calc (L : ℝ) * ((A : ℝ) * (L : ℝ))
          ≤ (2 * L_real) * ((2 * (2 : ℝ) ^ ((m : ℝ) * R)) * (2 * L_real)) := by
            have := hA_le; have := hL_le
            gcongr
        _ = 8 * (2 : ℝ) ^ ((m : ℝ) * R) * (L_real * L_real) := by ring
        _ = 32 * (2 : ℝ) ^ ((m : ℝ) * R) * (((v_V : ℝ) / p) ^ ((m : ℝ) / 2)) ^ 2 *
              (Real.exp ((m : ℝ) * (scaleCEnc σ P_lin p α hp.le * δ_enc + c_Z / 4)) *
                Real.exp ((m : ℝ) * (scaleCEnc σ P_lin p α hp.le * δ_enc + c_Z / 4))) := by
              dsimp only [L_real]; ring
        _ = _ := by rw [hexp2]
    have hrpow_cancel : (((v_V : ℝ) / p) ^ ((m : ℝ) / 2)) ^ 2 *
        ((dpcDenom σ P_lin p α / ((v_V : ℝ) * (varY σ P_lin p hp.le : ℝ))) ^ ((m : ℝ) / 2) *
          (p / (v_V : ℝ)) ^ ((m : ℝ) / 2)) =
        (dpcDenom σ P_lin p α / (p * (varY σ P_lin p hp.le : ℝ))) ^ ((m : ℝ) / 2) := by
      have h1 : ((v_V : ℝ) / p) ^ ((m : ℝ) / 2) * (p / (v_V : ℝ)) ^ ((m : ℝ) / 2) = 1 := by
        rw [← Real.mul_rpow (by positivity) (by positivity),
          div_mul_div_cancel₀ hp.ne', div_self hvV_pos.ne', Real.one_rpow]
      have h2 : ((v_V : ℝ) / p) ^ ((m : ℝ) / 2) *
          (dpcDenom σ P_lin p α / ((v_V : ℝ) * (varY σ P_lin p hp.le : ℝ))) ^ ((m : ℝ) / 2) =
          (dpcDenom σ P_lin p α / (p * (varY σ P_lin p hp.le : ℝ))) ^ ((m : ℝ) / 2) := by
        rw [← Real.mul_rpow (by positivity) (by positivity)]
        congr 1; field_simp [hp.ne', hvV_pos.ne', hvY_pos.ne']; rw [div_self hvV_pos.ne']
      calc _ = (((v_V : ℝ) / p) ^ ((m : ℝ) / 2) * (p / (v_V : ℝ)) ^ ((m : ℝ) / 2)) *
              (((v_V : ℝ) / p) ^ ((m : ℝ) / 2) *
                (dpcDenom σ P_lin p α /
                  ((v_V : ℝ) * (varY σ P_lin p hp.le : ℝ))) ^ ((m : ℝ) / 2)) := by
              ring
        _ = _ := by rw [h1, h2, one_mul]
    have hrate_rpow : (2 : ℝ) ^ ((m : ℝ) * R) *
        (dpcDenom σ P_lin p α / (p * (varY σ P_lin p hp.le : ℝ))) ^ ((m : ℝ) / 2) =
        Real.exp (-(m : ℝ) * ((dpcRate σ P_lin p α - R) * Real.log 2)) := by
      have hdpc := dpcRate_rpow_eq (σ := σ) (P_lin := P_lin) hp α
      have hinv : dpcDenom σ P_lin p α / (p * (varY σ P_lin p hp.le : ℝ)) =
          ((2 : ℝ) ^ (2 * dpcRate σ P_lin p α))⁻¹ := by
        rw [hdpc, inv_div]
      rw [hinv, ← Real.rpow_neg_one, ← Real.rpow_mul (by positivity),
        ← Real.rpow_mul zero_le_two, ← Real.rpow_add zero_lt_two,
        Real.rpow_def_of_pos zero_lt_two]
      congr 1; ring
    have hexp_comb : Real.exp ((m : ℝ) * (2 * scaleCEnc σ P_lin p α hp.le * δ_enc + c_Z / 2)) *
        (Real.exp ((m : ℝ) * (scaleCDec σ P_lin p α hp.le * δ_Z)) *
          Real.exp ((m : ℝ) * (scaleCEnc σ P_lin p α hp.le * δ_enc))) *
        Real.exp (-(m : ℝ) * ((dpcRate σ P_lin p α - R) * Real.log 2)) =
        Real.exp (-(m : ℝ) * ((dpcRate σ P_lin p α - R) * Real.log 2 -
          (3 * scaleCEnc σ P_lin p α hp.le * δ_enc + c_Z / 2 +
            scaleCDec σ P_lin p α hp.le * δ_Z))) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hexp_le : Real.exp (-(m : ℝ) * ((dpcRate σ P_lin p α - R) * Real.log 2 -
          (3 * scaleCEnc σ P_lin p α hp.le * δ_enc + c_Z / 2 +
            scaleCDec σ P_lin p α hp.le * δ_Z))) ≤
        Real.exp (-(m : ℝ) * c_decay) := by
      apply hexp_decay
      have hc2 : c_decay ≤ ((dpcRate σ P_lin p α - R) * Real.log 2) / 2 :=
        (min_le_right _ _).trans (min_le_right _ _)
      linarith
    calc μ_prod.real (⋃ k : Fin (L * (A * L)), B₄_flat k)
        ≤ ((L : ℝ) * ((A : ℝ) * (L : ℝ))) * (p_dec_b * p_enc_b) := hsum
      _ ≤ (32 * (2 : ℝ) ^ ((m : ℝ) * R) * (((v_V : ℝ) / p) ^ ((m : ℝ) / 2)) ^ 2 *
            Real.exp ((m : ℝ) * (2 * scaleCEnc σ P_lin p α hp.le * δ_enc + c_Z / 2))) *
            (p_dec_b * p_enc_b) :=
          mul_le_mul_of_nonneg_right hcount_le (by positivity)
      _ = 32 * ((2 : ℝ) ^ ((m : ℝ) * R) *
            ((((v_V : ℝ) / p) ^ ((m : ℝ) / 2)) ^ 2 *
              ((dpcDenom σ P_lin p α / ((v_V : ℝ) * (varY σ P_lin p hp.le : ℝ))) ^ ((m : ℝ) / 2) *
                (p / (v_V : ℝ)) ^ ((m : ℝ) / 2)))) *
            (Real.exp ((m : ℝ) * (2 * scaleCEnc σ P_lin p α hp.le * δ_enc + c_Z / 2)) *
              (Real.exp ((m : ℝ) * (scaleCDec σ P_lin p α hp.le * δ_Z)) *
                Real.exp ((m : ℝ) * (scaleCEnc σ P_lin p α hp.le * δ_enc)))) := by
            dsimp only [p_dec_b, p_enc_b]; ring
      _ = 32 * Real.exp (-(m : ℝ) * ((dpcRate σ P_lin p α - R) * Real.log 2)) *
            (Real.exp ((m : ℝ) * (2 * scaleCEnc σ P_lin p α hp.le * δ_enc + c_Z / 2)) *
              (Real.exp ((m : ℝ) * (scaleCDec σ P_lin p α hp.le * δ_Z)) *
                Real.exp ((m : ℝ) * (scaleCEnc σ P_lin p α hp.le * δ_enc)))) := by
            rw [hrpow_cancel, hrate_rpow]
      _ = 32 * ((Real.exp ((m : ℝ) * (2 * scaleCEnc σ P_lin p α hp.le * δ_enc + c_Z / 2)) *
            (Real.exp ((m : ℝ) * (scaleCDec σ P_lin p α hp.le * δ_Z)) *
              Real.exp ((m : ℝ) * (scaleCEnc σ P_lin p α hp.le * δ_enc)))) *
            Real.exp (-(m : ℝ) * ((dpcRate σ P_lin p α - R) * Real.log 2))) := by ring
      _ = 32 * Real.exp (-(m : ℝ) * ((dpcRate σ P_lin p α - R) * Real.log 2 -
            (3 * scaleCEnc σ P_lin p α hp.le * δ_enc + c_Z / 2 +
              scaleCDec σ P_lin p α hp.le * δ_Z))) := by
            rw [hexp_comb]
      _ ≤ 32 * Real.exp (-(m : ℝ) * c_decay) := by gcongr
  have hunion := measureReal_mono (μ := μ_prod) hsub
  have hu1 := measureReal_union_le (μ := μ_prod)
    (B₁ ∪ B₂) ((⋃ l : Fin L, B₃ l) ∪ (⋃ k : Fin (L * (A * L)), B₄_flat k))
  have hu2 := measureReal_union_le (μ := μ_prod) B₁ B₂
  have hu3 := measureReal_union_le (μ := μ_prod)
    (⋃ l : Fin L, B₃ l) (⋃ k : Fin (L * (A * L)), B₄_flat k)
  linarith


end RandomCodingSelection

end Papers.arxiv_1003_0520
