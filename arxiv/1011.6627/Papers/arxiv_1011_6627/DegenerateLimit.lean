module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gelio Alves, Yi-Kuo Yu, "Combining
   independent, arbitrarily weighted P-values: a new solution to an old problem using a novel
   expansion with controllable accuracy", arXiv:1011.6627, https://arxiv.org/abs/1011.6627.
   Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1011_6627.FisherGood

import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
import TauCeti.Probability.Distributions.Hypoexponential.Cdf
import TauCeti.Probability.Distributions.Hypoexponential.Continuity

/-!
# Nearly Degenerate Weight Limits from Good's Formula to Fisher's Formula

This module formalizes Section 5's transition from Good's distinct-weight combined P-value formula
to Fisher's equal-weight combined P-value formula in the nearly degenerate regime, covering both the
explicit two-weight asymptotic expansion `w₁ / w₂ = 1 + ε` with `O(ε)` error and general finite-
dimensional convergence via weak continuity of hypoexponential laws.

## Main declarations

* `measureReal_goodStat_fin2_eq`, `goodTwoEpsFormula`, `goodTwoEpsFormula_def`,
  `measureReal_goodStat_fin2_eq_goodTwoEpsFormula`, `goodTwoEpsFormula_eq_exp`: exact two-weight
  Good formula and relative-perturbation parameterization `w₁ / w₂ = 1 + ε`.
* `goodTwoEpsFormula_sub_isBigO`, `goodTwoEpsFormula_sub_isBigO_nhdsGT`,
  `tendsto_goodTwoEpsFormula_nhdsWithin_zero`, `tendsto_goodTwoEpsFormula_nhdsGT_zero`,
  `tendsto_goodTwoEpsFormula_eq_fisher`: quantitative `O(ε)` remainder bound and convergence to
  Fisher's two-variable combined P-value.
* `tendsto_measureReal_goodStat_le_goodTau_fisher`: general `L`-variable continuity of Good's
  combined P-value to Fisher's combined P-value as positive weights converge to a common positive
  weight `w₀`.

## Source correspondence

Anchored to `Stat_corr_arXiv.tex` (`arXiv:1011.6627`):

* Section 5, general Good-to-Fisher continuity remark (lines 365–367):
  `tendsto_measureReal_goodStat_le_goodTau_fisher`.
* Section 5, Eqs. (22)–(24) (lines 378–410): `measureReal_goodStat_fin2_eq`,
  `goodTwoEpsFormula`, `measureReal_goodStat_fin2_eq_goodTwoEpsFormula`,
  `goodTwoEpsFormula_eq_exp`, `goodTwoEpsFormula_sub_isBigO`,
  `goodTwoEpsFormula_sub_isBigO_nhdsGT`, `tendsto_goodTwoEpsFormula_nhdsWithin_zero`,
  `tendsto_goodTwoEpsFormula_nhdsGT_zero`, and `tendsto_goodTwoEpsFormula_eq_fisher`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Asymptotics
open scoped Topology

namespace Papers.arxiv_1011_6627

/-! ### 1. Two-weight Good-to-Fisher transition -/

section GoodToFisherTwoWeights

/-- Exact two-variable Good significance formula for distinct positive weights `w₁ ≠ w₂` and
observed P-values `p₁, p₂ ∈ (0, 1]`. -/
theorem measureReal_goodStat_fin2_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Fin 2 → Ω → ℝ} {p₁ p₂ w₁ w₂ : ℝ}
    (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (TauCeti.Probability.uniformMeasure 0 1) P)
    (hp₁ : p₁ ∈ Ioc 0 1) (hp₂ : p₂ ∈ Ioc 0 1)
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hne : w₁ ≠ w₂) :
    P.real {ω | goodStat ![w₁, w₂] X ω ≤ goodTau ![w₁, w₂] ![p₁, p₂]} =
      (1 / (w₁ - w₂)) * (w₁ * p₁ * p₂ ^ (w₂ / w₁) - w₂ * p₁ ^ (w₁ / w₂) * p₂) := by
  have hw : ∀ i : Fin 2, 0 < ![w₁, w₂] i := Fin.forall_fin_two.2 ⟨hw₁, hw₂⟩
  have hp : ∀ i : Fin 2, ![p₁, p₂] i ∈ Ioc 0 1 := Fin.forall_fin_two.2 ⟨hp₁, hp₂⟩
  have hinj : Function.Injective ![w₁, w₂] := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd hij hne
    · exact absurd hij.symm hne
    · rfl
  rw [measureReal_goodStat_le_goodTau hindep hlaw hw hinj hp, Fin.sum_univ_two]
  have htau : goodTau ![w₁, w₂] ![p₁, p₂] = p₁ ^ w₁ * p₂ ^ w₂ := by
    rw [goodTau_def, Fin.prod_univ_two]
    rfl
  have hpref₀ : goodPrefactor ![w₁, w₂] 0 = w₁ / (w₁ - w₂) := by
    rw [goodPrefactor_def]
    have herase : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
    rw [herase, Fintype.card_fin]
    simp
  have hpref₁ : goodPrefactor ![w₁, w₂] 1 = w₂ / (w₂ - w₁) := by
    rw [goodPrefactor_def]
    have herase : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
    rw [herase, Fintype.card_fin]
    simp
  have hpow₀ : (p₁ ^ w₁ * p₂ ^ w₂) ^ (1 / w₁) = p₁ * p₂ ^ (w₂ / w₁) := by
    rw [Real.mul_rpow (Real.rpow_nonneg hp₁.1.le _) (Real.rpow_nonneg hp₂.1.le _),
      ← Real.rpow_mul hp₁.1.le, ← Real.rpow_mul hp₂.1.le, mul_one_div_cancel hw₁.ne',
      Real.rpow_one, mul_one_div]
  have hpow₁ : (p₁ ^ w₁ * p₂ ^ w₂) ^ (1 / w₂) = p₁ ^ (w₁ / w₂) * p₂ := by
    rw [Real.mul_rpow (Real.rpow_nonneg hp₁.1.le _) (Real.rpow_nonneg hp₂.1.le _),
      ← Real.rpow_mul hp₁.1.le, ← Real.rpow_mul hp₂.1.le, mul_one_div_cancel hw₂.ne',
      Real.rpow_one, mul_one_div]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at *
  rw [htau, hpref₀, hpref₁, hpow₀, hpow₁]
  have hsub₁ : w₁ - w₂ ≠ 0 := sub_ne_zero.mpr hne
  have hsub₂ : w₂ - w₁ ≠ 0 := sub_ne_zero.mpr hne.symm
  field_simp [hsub₁, hsub₂]
  ring

/-- Two-variable Good expression parameterized by the relative weight difference
`ε = w₁ / w₂ - 1`. -/
def goodTwoEpsFormula (p₁ p₂ ε : ℝ) : ℝ :=
  (1 / ε) * ((1 + ε) * p₁ * p₂ ^ (1 / (1 + ε)) - p₁ ^ (1 + ε) * p₂)

/-- Unfolding theorem for `goodTwoEpsFormula`. -/
theorem goodTwoEpsFormula_def (p₁ p₂ ε : ℝ) :
    goodTwoEpsFormula p₁ p₂ ε =
      (1 / ε) * ((1 + ε) * p₁ * p₂ ^ (1 / (1 + ε)) - p₁ ^ (1 + ε) * p₂) :=
  rfl

/-- Rewriting the two-variable Good probability in terms of the relative weight perturbation
`w₁ / w₂ = 1 + ε`. -/
theorem measureReal_goodStat_fin2_eq_goodTwoEpsFormula {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Fin 2 → Ω → ℝ} {p₁ p₂ w₁ w₂ ε : ℝ}
    (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (TauCeti.Probability.uniformMeasure 0 1) P)
    (hp₁ : p₁ ∈ Ioc 0 1) (hp₂ : p₂ ∈ Ioc 0 1)
    (hw₂ : 0 < w₂) (hε1 : 0 < 1 + ε) (hε0 : ε ≠ 0) (hw₁_ratio : w₁ / w₂ = 1 + ε) :
    P.real {ω | goodStat ![w₁, w₂] X ω ≤ goodTau ![w₁, w₂] ![p₁, p₂]} =
      goodTwoEpsFormula p₁ p₂ ε := by
  have hw₁_eq : w₁ = (1 + ε) * w₂ := (div_eq_iff hw₂.ne').1 hw₁_ratio
  have hw₁ : 0 < w₁ := hw₁_eq ▸ mul_pos hε1 hw₂
  have hne : w₁ ≠ w₂ := by
    intro h
    have : ε * w₂ = 0 := by linarith
    exact mul_ne_zero hε0 hw₂.ne' this
  have hratio_inv : w₂ / w₁ = 1 / (1 + ε) := by
    rw [hw₁_eq]
    field_simp [hw₂.ne', hε1.ne']
  rw [measureReal_goodStat_fin2_eq hindep hlaw hp₁ hp₂ hw₁ hw₂ hne, hw₁_ratio, hratio_inv,
    goodTwoEpsFormula_def, hw₁_eq]
  have hdiff : (1 + ε) * w₂ - w₂ = ε * w₂ := by ring
  rw [hdiff]
  field_simp [hε0, hw₂.ne']

/-- Exponential factorization of `goodTwoEpsFormula` isolating `p₁ * p₂ / ε`. -/
theorem goodTwoEpsFormula_eq_exp {p₁ p₂ ε : ℝ}
    (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hε1 : 0 < 1 + ε) :
    goodTwoEpsFormula p₁ p₂ ε =
      p₁ * p₂ / ε * ((1 + ε) * Real.exp (-(ε / (1 + ε)) * Real.log p₂) -
        Real.exp (ε * Real.log p₁)) := by
  have hp₂_rpow : p₂ ^ (1 / (1 + ε)) = p₂ * Real.exp (-(ε / (1 + ε)) * Real.log p₂) := by
    rw [Real.rpow_def_of_pos hp₂]
    have hexp_eq : Real.log p₂ * (1 / (1 + ε)) = Real.log p₂ + -(ε / (1 + ε)) * Real.log p₂ := by
      field_simp [hε1.ne']
      ring
    rw [hexp_eq, Real.exp_add, Real.exp_log hp₂]
  have hp₁_rpow : p₁ ^ (1 + ε) = p₁ * Real.exp (ε * Real.log p₁) := by
    rw [Real.rpow_def_of_pos hp₁]
    have hexp_eq : Real.log p₁ * (1 + ε) = Real.log p₁ + ε * Real.log p₁ := by ring
    rw [hexp_eq, Real.exp_add, Real.exp_log hp₁]
  rw [goodTwoEpsFormula_def, hp₂_rpow, hp₁_rpow]
  ring

private def goodAuxNum (L₁ L₂ ε : ℝ) : ℝ :=
  (1 + ε) * Real.exp (-(ε / (1 + ε)) * L₂) - Real.exp (ε * L₁) - (1 - L₁ - L₂) * ε

private def goodAuxDeriv1 (L₁ L₂ ε : ℝ) : ℝ :=
  Real.exp (-(ε / (1 + ε)) * L₂) * (1 - L₂ / (1 + ε)) - L₁ * Real.exp (ε * L₁) - (1 - L₁ - L₂)

private def goodAuxDeriv2 (L₁ L₂ ε : ℝ) : ℝ :=
  Real.exp (-(ε / (1 + ε)) * L₂) * (L₂ ^ 2 / (1 + ε) ^ 3) - L₁ ^ 2 * Real.exp (ε * L₁)

private lemma hasDerivAt_neg_div_one_add (L₂ : ℝ) {ε : ℝ} (hε : 1 + ε ≠ 0) :
    HasDerivAt (fun x ↦ -(x / (1 + x)) * L₂) (-L₂ / (1 + ε) ^ 2) ε := by
  have h1 : HasDerivAt (fun x ↦ 1 + x) 1 ε := by
    simpa using (hasDerivAt_id' ε).const_add 1
  have hdiv : HasDerivAt (fun x ↦ x / (1 + x)) (1 / (1 + ε) ^ 2) ε := by
    refine ((hasDerivAt_id' ε).div h1 hε).congr_deriv ?_
    ring
  refine (hdiv.neg.mul_const L₂).congr_deriv ?_
  ring

private lemma hasDerivAt_goodAuxNum (L₁ L₂ : ℝ) {ε : ℝ} (hε : 1 + ε ≠ 0) :
    HasDerivAt (goodAuxNum L₁ L₂) (goodAuxDeriv1 L₁ L₂ ε) ε := by
  have hexp₂ : HasDerivAt (fun x ↦ Real.exp (-(x / (1 + x)) * L₂))
      (Real.exp (-(ε / (1 + ε)) * L₂) * (-L₂ / (1 + ε) ^ 2)) ε :=
    (hasDerivAt_neg_div_one_add L₂ hε).exp
  have h1 : HasDerivAt (fun x ↦ 1 + x) 1 ε := by
    simpa using (hasDerivAt_id' ε).const_add 1
  have hterm₁ : HasDerivAt (fun x ↦ (1 + x) * Real.exp (-(x / (1 + x)) * L₂))
      (Real.exp (-(ε / (1 + ε)) * L₂) * (1 - L₂ / (1 + ε))) ε := by
    refine (h1.mul hexp₂).congr_deriv ?_
    field_simp [hε]
    ring
  have hterm₂ : HasDerivAt (fun x ↦ Real.exp (x * L₁)) (L₁ * Real.exp (ε * L₁)) ε := by
    refine (((hasDerivAt_id' ε).mul_const L₁).exp).congr_deriv ?_
    ring
  have hterm₃ : HasDerivAt (fun x ↦ (1 - L₁ - L₂) * x) (1 - L₁ - L₂) ε := by
    simpa using (hasDerivAt_id' ε).const_mul (1 - L₁ - L₂)
  exact (hterm₁.sub hterm₂).sub hterm₃

private lemma hasDerivAt_goodAuxDeriv1 (L₁ L₂ : ℝ) {ε : ℝ} (hε : 1 + ε ≠ 0) :
    HasDerivAt (goodAuxDeriv1 L₁ L₂) (goodAuxDeriv2 L₁ L₂ ε) ε := by
  have hexp₂ : HasDerivAt (fun x ↦ Real.exp (-(x / (1 + x)) * L₂))
      (Real.exp (-(ε / (1 + ε)) * L₂) * (-L₂ / (1 + ε) ^ 2)) ε :=
    (hasDerivAt_neg_div_one_add L₂ hε).exp
  have h1 : HasDerivAt (fun x ↦ 1 + x) 1 ε := by
    simpa using (hasDerivAt_id' ε).const_add 1
  have hrat : HasDerivAt (fun x ↦ 1 - L₂ / (1 + x)) (L₂ / (1 + ε) ^ 2) ε := by
    have hq : HasDerivAt (fun x ↦ L₂ / (1 + x)) (-L₂ / (1 + ε) ^ 2) ε := by
      refine ((hasDerivAt_const ε L₂).div h1 hε).congr_deriv ?_
      ring
    refine ((hasDerivAt_const ε 1).sub hq).congr_deriv ?_
    ring
  have hterm₁ : HasDerivAt (fun x ↦ Real.exp (-(x / (1 + x)) * L₂) * (1 - L₂ / (1 + x)))
      (Real.exp (-(ε / (1 + ε)) * L₂) * (L₂ ^ 2 / (1 + ε) ^ 3)) ε := by
    refine (hexp₂.mul hrat).congr_deriv ?_
    field_simp [hε]
    ring
  have hterm₂ : HasDerivAt (fun x ↦ L₁ * Real.exp (x * L₁)) (L₁ ^ 2 * Real.exp (ε * L₁)) ε := by
    have he : HasDerivAt (fun x ↦ Real.exp (x * L₁)) (L₁ * Real.exp (ε * L₁)) ε := by
      refine (((hasDerivAt_id' ε).mul_const L₁).exp).congr_deriv ?_
      ring
    refine (he.const_mul L₁).congr_deriv ?_
    ring
  exact ((hterm₁.sub hterm₂).sub_const (1 - L₁ - L₂))

/-- First-order asymptotic remainder bound: as `ε → 0` with `ε ≠ 0`, `goodTwoEpsFormula p₁ p₂ ε`
approaches Fisher's two-variable combined P-value `p₁ * p₂ * (1 - log (p₁ * p₂))` with an
`O(ε)` error. -/
theorem goodTwoEpsFormula_sub_isBigO {p₁ p₂ : ℝ}
    (hp₁ : p₁ ∈ Ioc 0 1) (hp₂ : p₂ ∈ Ioc 0 1) :
    (fun ε : ℝ ↦ goodTwoEpsFormula p₁ p₂ ε - p₁ * p₂ * (1 - Real.log (p₁ * p₂))) =O[𝓝[≠] 0] id := by
  let L₁ := Real.log p₁
  let L₂ := Real.log p₂
  have hcont₂ : ContinuousOn (goodAuxDeriv2 L₁ L₂) (Icc (-1 / 2 : ℝ) (1 / 2)) := by
    intro x hx
    have hx1 : (1 + x : ℝ) ≠ 0 := by linarith [hx.1]
    unfold goodAuxDeriv2
    fun_prop (disch := positivity <;> exact hx1)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont₂
  have h0_mem : (0 : ℝ) ∈ Icc (-1 / 2 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 h0_mem)
  rw [Asymptotics.isBigO_iff]
  refine ⟨|p₁ * p₂| * M, ?_⟩
  have hmem : Icc (-1 / 2 : ℝ) (1 / 2) \ {0} ∈ 𝓝[≠] (0 : ℝ) :=
    sdiff_mem_nhdsWithin_compl (Icc_mem_nhds (by norm_num) (by norm_num)) {0}
  filter_upwards [hmem] with ε ⟨hε_Icc, hε0⟩
  have hε_ne : ε ≠ 0 := hε0
  have hε1 : 0 < 1 + ε := by linarith [hε_Icc.1]
  have hconv : Convex ℝ (Icc (-1 / 2 : ℝ) (1 / 2)) := convex_Icc _ _
  have hd1_zero : goodAuxDeriv1 L₁ L₂ 0 = 0 := by
    simp [goodAuxDeriv1]
    ring
  have hd0_zero : goodAuxNum L₁ L₂ 0 = 0 := by
    simp [goodAuxNum]
  have hbound_d1 : ∀ u ∈ Icc (-1 / 2 : ℝ) (1 / 2), ‖goodAuxDeriv1 L₁ L₂ u‖ ≤ M * ‖u‖ := by
    intro u hu
    have hmvt := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z hz ↦ (hasDerivAt_goodAuxDeriv1 L₁ L₂ (by linarith [hz.1])).hasDerivWithinAt)
      (fun z hz ↦ hM z hz) h0_mem hu
    simpa [hd1_zero] using hmvt
  have hseg_sub : segment ℝ 0 ε ⊆ Icc (-1 / 2 : ℝ) (1 / 2) :=
    hconv.segment_subset h0_mem hε_Icc
  have hseg_norm : ∀ u ∈ segment ℝ (0 : ℝ) ε, ‖u‖ ≤ ‖ε‖ := by
    rintro u ⟨a, b, ha, hb, hab, rfl⟩
    have hu_eq : a • (0 : ℝ) + b • ε = b * ε := by simp
    rw [hu_eq, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg hb]
    have hb1 : b ≤ 1 := by linarith
    exact mul_le_of_le_one_left (abs_nonneg ε) hb1
  have hmvt0 := (convex_segment (0 : ℝ) ε).norm_image_sub_le_of_norm_hasDerivWithin_le
    (C := M * ‖ε‖)
    (fun z hz ↦ (hasDerivAt_goodAuxNum L₁ L₂ (by linarith [(hseg_sub hz).1])).hasDerivWithinAt)
    (fun z hz ↦ (hbound_d1 z (hseg_sub hz)).trans
      (mul_le_mul_of_nonneg_left (hseg_norm z hz) hM0))
    (left_mem_segment ℝ 0 ε) (right_mem_segment ℝ 0 ε)
  have hnum_le : ‖goodAuxNum L₁ L₂ ε‖ ≤ M * ‖ε‖ ^ 2 := by
    simpa [hd0_zero, sq, mul_assoc] using hmvt0
  have hrew : goodTwoEpsFormula p₁ p₂ ε - p₁ * p₂ * (1 - Real.log (p₁ * p₂)) =
      p₁ * p₂ * (goodAuxNum L₁ L₂ ε / ε) := by
    rw [goodTwoEpsFormula_eq_exp hp₁.1 hp₂.1 hε1, Real.log_mul hp₁.1.ne' hp₂.1.ne']
    simp only [goodAuxNum, L₁, L₂]
    field_simp [hε_ne]
    ring
  rw [hrew, Real.norm_eq_abs, id_eq, Real.norm_eq_abs, abs_mul, abs_div]
  have hdiv_le : |goodAuxNum L₁ L₂ ε| / |ε| ≤ M * |ε| := by
    have hpos : 0 < |ε| := abs_pos.mpr hε_ne
    rw [div_le_iff₀ hpos]
    simpa [Real.norm_eq_abs, sq, mul_assoc] using hnum_le
  exact (mul_le_mul_of_nonneg_left hdiv_le (abs_nonneg _)).trans_eq (mul_assoc _ _ _).symm

/-- Right-sided `O(ε)` remainder bound as `ε → 0⁺`. -/
theorem goodTwoEpsFormula_sub_isBigO_nhdsGT {p₁ p₂ : ℝ}
    (hp₁ : p₁ ∈ Ioc 0 1) (hp₂ : p₂ ∈ Ioc 0 1) :
    (fun ε : ℝ ↦ goodTwoEpsFormula p₁ p₂ ε - p₁ * p₂ * (1 - Real.log (p₁ * p₂))) =O[𝓝[>] 0] id :=
  (goodTwoEpsFormula_sub_isBigO hp₁ hp₂).mono
    (nhdsWithin_mono 0 fun _ (hx : 0 < _) ↦ hx.ne')

/-- Punctured-neighborhood limit of `goodTwoEpsFormula` as `ε → 0`:
`goodTwoEpsFormula p₁ p₂ ε → p₁ * p₂ * (1 - log (p₁ * p₂))`. -/
theorem tendsto_goodTwoEpsFormula_nhdsWithin_zero {p₁ p₂ : ℝ}
    (hp₁ : p₁ ∈ Ioc 0 1) (hp₂ : p₂ ∈ Ioc 0 1) :
    Tendsto (goodTwoEpsFormula p₁ p₂) (𝓝[≠] 0) (𝓝 (p₁ * p₂ * (1 - Real.log (p₁ * p₂)))) := by
  rw [← tendsto_sub_nhds_zero_iff]
  exact (goodTwoEpsFormula_sub_isBigO hp₁ hp₂).trans_tendsto
    (tendsto_id.mono_left nhdsWithin_le_nhds)

/-- Right-hand limit of `goodTwoEpsFormula` as `ε → 0⁺`. -/
theorem tendsto_goodTwoEpsFormula_nhdsGT_zero {p₁ p₂ : ℝ}
    (hp₁ : p₁ ∈ Ioc 0 1) (hp₂ : p₂ ∈ Ioc 0 1) :
    Tendsto (goodTwoEpsFormula p₁ p₂) (𝓝[>] 0) (𝓝 (p₁ * p₂ * (1 - Real.log (p₁ * p₂)))) :=
  (tendsto_goodTwoEpsFormula_nhdsWithin_zero hp₁ hp₂).mono_left
    (nhdsWithin_mono 0 fun _ (hx : 0 < _) ↦ hx.ne')

/-- Identification of the two-variable limiting expression `p₁ * p₂ * (1 - log (p₁ * p₂))` with
Fisher's combined P-value `P(Q_F ≤ τ_F)`. -/
theorem tendsto_goodTwoEpsFormula_eq_fisher {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Fin 2 → Ω → ℝ} {p₁ p₂ : ℝ}
    (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (TauCeti.Probability.uniformMeasure 0 1) P)
    (hp₁ : p₁ ∈ Ioc 0 1) (hp₂ : p₂ ∈ Ioc 0 1) :
    p₁ * p₂ * (1 - Real.log (p₁ * p₂)) =
      P.real {ω | fisherStat X ω ≤ fisherTau ![p₁, p₂]} := by
  have hp : ∀ i : Fin 2, ![p₁, p₂] i ∈ Ioc 0 1 := Fin.forall_fin_two.2 ⟨hp₁, hp₂⟩
  rw [measureReal_fisherStat_le_fisherTau hindep hlaw hp, Fintype.card_fin]
  have htau : fisherTau ![p₁, p₂] = p₁ * p₂ := by
    rw [fisherTau_def, Fin.prod_univ_two]
    rfl
  rw [htau, Finset.sum_range_succ, Finset.sum_range_one, one_div, Real.log_inv]
  simp only [pow_zero, pow_one, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, div_one]
  ring

end GoodToFisherTwoWeights

/-! ### 2. General `L`-variable continuity of Good's formula to Fisher's formula -/

section GoodToFisherGeneral

private lemma finset_prod_rpow_eq {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (w : ℝ) :
    (∏ i ∈ s, f i ^ w) = (∏ i ∈ s, f i) ^ w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

private lemma tendsto_monotone_eval {α : Type*} {l : Filter α} {F : α → ℝ → ℝ} {Φ : ℝ → ℝ}
    {x : ℝ} {xₐ : α → ℝ}
    (hmono : ∀ a, Monotone (F a))
    (hpt : ∀ y, Tendsto (fun a ↦ F a y) l (𝓝 (Φ y)))
    (hcont : ContinuousAt Φ x)
    (hx : Tendsto xₐ l (𝓝 x)) :
    Tendsto (fun a ↦ F a (xₐ a)) l (𝓝 (Φ x)) := by
  refine tendsto_order.2 ⟨fun u hu ↦ ?_, fun v hv ↦ ?_⟩
  · obtain ⟨z, hzx, huΦz⟩ := (hcont.eventually (lt_mem_nhds hu)).exists_lt
    filter_upwards [(tendsto_order.1 hx).1 z hzx, (tendsto_order.1 (hpt z)).1 u huΦz]
      with a hza hFa
    exact hFa.trans_le (hmono a hza.le)
  · obtain ⟨y, hxy, hΦyv⟩ := (hcont.eventually (gt_mem_nhds hv)).exists_gt
    filter_upwards [(tendsto_order.1 hx).2 y hxy, (tendsto_order.1 (hpt y)).2 v hΦyv]
      with a hay hFa
    exact (hmono a hay.le).trans_lt hFa

/-- General `L`-variable Good-to-Fisher continuity theorem: as a family of eventually positive
weights `w a` converges coordinatewise along any filter `l` to a common positive weight `w₀ > 0`,
Good's combined P-value `P(Q_G(w(a)) ≤ τ_G(w(a), p))` converges to Fisher's combined P-value
`P(Q_F ≤ τ_F(p))`. -/
theorem tendsto_measureReal_goodStat_le_goodTau_fisher {ι α Ω : Type*} [Fintype ι] [Nonempty ι]
    [MeasurableSpace Ω] {P : Measure Ω} {X : ι → Ω → ℝ} {p : ι → ℝ} {w : α → ι → ℝ} {w₀ : ℝ}
    {l : Filter α}
    (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (TauCeti.Probability.uniformMeasure 0 1) P)
    (hp : ∀ i, p i ∈ Ioc 0 1)
    (hw₀ : 0 < w₀)
    (hw_pos : ∀ᶠ a in l, ∀ i, 0 < w a i)
    (hw_lim : ∀ i, Tendsto (fun a ↦ w a i) l (𝓝 w₀)) :
    Tendsto (fun a ↦ P.real {ω | goodStat (w a) X ω ≤ goodTau (w a) p}) l
      (𝓝 (P.real {ω | fisherStat X ω ≤ fisherTau p})) := by
  classical
  let r₀ : {r : ι → ℝ // ∀ i, 0 < r i} := ⟨fun _ ↦ w₀⁻¹, fun _ ↦ inv_pos.2 hw₀⟩
  let rₐ : α → {r : ι → ℝ // ∀ i, 0 < r i} := fun a ↦
    if h : ∀ i, 0 < w a i then ⟨fun i ↦ (w a i)⁻¹, fun i ↦ inv_pos.2 (h i)⟩ else r₀
  have hr_tendsto : Tendsto rₐ l (𝓝 r₀) := by
    rw [tendsto_subtype_rng, tendsto_pi_nhds]
    intro i
    refine ((hw_lim i).inv₀ hw₀.ne').congr' ?_
    filter_upwards [hw_pos] with a ha
    simp [rₐ, ha]
  let μs : α → ProbabilityMeasure ℝ := fun a ↦
    ⟨TauCeti.Probability.hypoexponentialMeasure (rₐ a).1,
      TauCeti.Probability.isProbabilityMeasure_hypoexponentialMeasure (rₐ a).2⟩
  let μ₀ : ProbabilityMeasure ℝ :=
    ⟨TauCeti.Probability.hypoexponentialMeasure r₀.1,
      TauCeti.Probability.isProbabilityMeasure_hypoexponentialMeasure r₀.2⟩
  have hweak : Tendsto μs l (𝓝 μ₀) :=
    (TauCeti.Probability.continuous_hypoexponentialMeasure.tendsto r₀).comp hr_tendsto
  have hcont_cdf : Continuous (cdf (μ₀ : Measure ℝ)) :=
    TauCeti.Probability.continuous_cdf_hypoexponentialMeasure r₀.2
  have hpt_cdf : ∀ y, Tendsto (fun a ↦ cdf (μs a : Measure ℝ) y) l (𝓝 (cdf (μ₀ : Measure ℝ) y)) :=
    fun y ↦ MeasureTheory.ProbabilityMeasure.tendsto_cdf_of_tendsto_of_continuousAt
      hweak hcont_cdf.continuousAt
  have htau_lim : Tendsto (fun a ↦ goodTau (w a) p) l (𝓝 (goodTau (fun _ : ι ↦ w₀) p)) := by
    simp only [goodTau_def]
    exact tendsto_finsetProd Finset.univ fun i _ ↦
      tendsto_const_nhds.rpow (hw_lim i) (Or.inl (hp i).1.ne')
  have htau₀_pos : 0 < goodTau (fun _ : ι ↦ w₀) p := goodTau_pos fun i ↦ (hp i).1
  have hlog_lim : Tendsto (fun a ↦ -Real.log (goodTau (w a) p)) l
      (𝓝 (-Real.log (goodTau (fun _ : ι ↦ w₀) p))) :=
    ((Real.continuousAt_log htau₀_pos.ne').tendsto.comp htau_lim).neg
  have hcdf_eval :
      Tendsto (fun a ↦ cdf (μs a : Measure ℝ) (-Real.log (goodTau (w a) p))) l
        (𝓝 (cdf (μ₀ : Measure ℝ) (-Real.log (goodTau (fun _ : ι ↦ w₀) p)))) :=
    tendsto_monotone_eval (fun a ↦ (cdf (μs a : Measure ℝ)).mono) hpt_cdf
      hcont_cdf.continuousAt hlog_lim
  have hfisher_eq : P.real {ω | fisherStat X ω ≤ fisherTau p} =
      1 - cdf (μ₀ : Measure ℝ) (-Real.log (goodTau (fun _ : ι ↦ w₀) p)) := by
    have hae_pos : ∀ᵐ ω ∂P, ∀ i, X i ω ∈ Ioc 0 1 :=
      eventually_all.2 fun i ↦
        ((hlaw i).ae_iff measurableSet_Ioc.mem).2 TauCeti.Probability.ae_mem_Ioc_uniformMeasure
    have hae_eq : ({ω | fisherStat X ω ≤ fisherTau p} : Set Ω) =ᵐ[P]
        {ω | goodStat (fun _ : ι ↦ w₀) X ω ≤ goodTau (fun _ : ι ↦ w₀) p} := by
      filter_upwards [hae_pos] with ω hω
      simp only [fisherStat_apply, goodStat_apply, fisherTau_def, goodTau_def]
      rw [finset_prod_rpow_eq _ _ (fun i _ ↦ (hω i).1.le),
        finset_prod_rpow_eq _ _ (fun i _ ↦ (hp i).1.le)]
      exact (Real.rpow_le_rpow_iff (Finset.prod_nonneg fun i _ ↦ (hω i).1.le)
        (Finset.prod_nonneg fun i _ ↦ (hp i).1.le) hw₀).symm
    rw [measureReal_congr hae_eq,
      measureReal_goodStat_le_eq_one_sub_cdf hindep hlaw (fun _ ↦ hw₀)
        (goodTau_mem_Ioc (fun _ ↦ hw₀.le) hp)]
    rfl
  rw [hfisher_eq]
  refine (tendsto_const_nhds.sub hcdf_eval).congr' ?_
  filter_upwards [hw_pos] with a ha
  rw [measureReal_goodStat_le_eq_one_sub_cdf hindep hlaw ha
    (goodTau_mem_Ioc (fun i ↦ (ha i).le) hp)]
  simp [μs, rₐ, ha]

end GoodToFisherGeneral

end Papers.arxiv_1011_6627

end
