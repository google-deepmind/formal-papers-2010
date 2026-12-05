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

public import Papers.arxiv_1011_6627.Basic
public import TauCeti.Probability.Distributions.Hypoexponential.Basic

import TauCeti.Probability.Distributions.Hypoexponential.Cdf

/-!
# Fisher's and Good's Combined P-Value Statistics and Exact Laws

This module formalizes Fisher's unweighted product statistic and Good's distinct-weight product
statistic for independent uniform P-values on `(0, 1]`, together with their closed-form
combined significance formulas.

## Main declarations

* `fisherTau`, `goodTau`, `goodPrefactor`: deterministic product thresholds and Good's
  Lagrange-type partial-fraction prefactors, with `goodPrefactor_eq_prod_inv_sub`.
* `fisherStat`, `goodStat`: random product statistics on a probability space.
* `hasLaw_sum_neg_mul_log_uniformMeasure`, `measureReal_goodStat_le_eq_one_sub_cdf`,
  `measureReal_goodStat_lt_eq_le`: hypoexponential law of weighted negative-log sums and atomless
  CDF identity for `goodStat`.
* `measureReal_fisherStat_le`, `measureReal_fisherStat_le_fisherTau`: Fisher's exact combined
  P-value formula.
* `measureReal_goodStat_le`, `measureReal_goodStat_le_goodTau`: Good's exact combined P-value
  formula for pairwise distinct positive weights.

## Source correspondence

Formalizes Section 2 of Gelio Alves and Yi-Kuo Yu, "Combining independent, arbitrarily weighted
P-values: a new solution to an old problem using a novel expansion with controllable accuracy"
(`arXiv:1011.6627`, `Stat_corr_arXiv.tex`):

* Eqs. (1)–(2): `fisherTau` and `goodTau`.
* Eqs. (3)–(4): `fisherStat` and `goodStat`.
* Eq. (5): `measureReal_fisherStat_le` and `measureReal_fisherStat_le_fisherTau`.
* Eqs. (6)–(7): `goodPrefactor`, `goodPrefactor_eq_prod_inv_sub`, `measureReal_goodStat_le`,
  and `measureReal_goodStat_le_goodTau`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal

namespace Papers.arxiv_1011_6627

/-! ### Section 1: Thresholds, Prefactors, and Product Statistics -/

section FisherGoodDefs

variable {ι : Type*} [Fintype ι]

/-- Fisher's deterministic product threshold `∏ i, p i` for a finite family of P-values. -/
def fisherTau (p : ι → ℝ) : ℝ :=
  ∏ i, p i

/-- Defining formula for `fisherTau`. -/
theorem fisherTau_def (p : ι → ℝ) : fisherTau p = ∏ i, p i := by
  rw [fisherTau]

@[simp, grind =]
theorem fisherTau_ones : fisherTau (fun _ : ι ↦ (1 : ℝ)) = 1 := by
  simp [fisherTau]

@[simp, grind =]
theorem fisherTau_of_isEmpty [IsEmpty ι] (p : ι → ℝ) : fisherTau p = 1 := by
  simp [fisherTau]

@[simp, grind =]
theorem fisherTau_of_unique [Unique ι] (p : ι → ℝ) : fisherTau p = p default := by
  simp [fisherTau]

/-- `fisherTau p` is strictly positive whenever every factor `p i` is strictly positive. -/
theorem fisherTau_pos {p : ι → ℝ} (hp : ∀ i, 0 < p i) : 0 < fisherTau p :=
  Finset.prod_pos fun i _ ↦ hp i

/-- If every `p i` lies in `(0, 1]`, then `fisherTau p` lies in `(0, 1]`. -/
theorem fisherTau_mem_Ioc {p : ι → ℝ} (hp : ∀ i, p i ∈ Ioc 0 1) : fisherTau p ∈ Ioc 0 1 := by
  refine ⟨fisherTau_pos fun i ↦ (hp i).1, ?_⟩
  rw [fisherTau]
  exact (Finset.prod_le_prod₀ (fun i _ ↦ (hp i).1.le) fun i _ ↦ (hp i).2).trans_eq
    Finset.prod_const_one

/-- Good's weighted product threshold `∏ i, p i ^ w i` for weights `w` and P-values `p`. -/
def goodTau (w p : ι → ℝ) : ℝ :=
  ∏ i, p i ^ w i

/-- Defining formula for `goodTau`. -/
theorem goodTau_def (w p : ι → ℝ) : goodTau w p = ∏ i, p i ^ w i := by
  rw [goodTau]

@[simp, grind =]
theorem goodTau_ones (p : ι → ℝ) : goodTau (fun _ : ι ↦ (1 : ℝ)) p = fisherTau p := by
  simp [goodTau, fisherTau]

@[simp, grind =]
theorem goodTau_ones_right (w : ι → ℝ) : goodTau w (fun _ : ι ↦ (1 : ℝ)) = 1 := by
  simp [goodTau]

@[simp, grind =]
theorem goodTau_zeros_left (p : ι → ℝ) : goodTau (fun _ : ι ↦ (0 : ℝ)) p = 1 := by
  simp [goodTau]

@[simp, grind =]
theorem goodTau_of_isEmpty [IsEmpty ι] (w p : ι → ℝ) : goodTau w p = 1 := by
  simp [goodTau]

/-- `goodTau w p` is strictly positive whenever every `p i` is strictly positive. -/
theorem goodTau_pos {w p : ι → ℝ} (hp : ∀ i, 0 < p i) : 0 < goodTau w p :=
  Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos (hp i) (w i)

/-- If every weight `w i` is nonnegative and every `p i` lies in `(0, 1]`, then `goodTau w p`
lies in `(0, 1]`. -/
theorem goodTau_mem_Ioc {w p : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hp : ∀ i, p i ∈ Ioc 0 1) :
    goodTau w p ∈ Ioc 0 1 := by
  refine ⟨goodTau_pos fun i ↦ (hp i).1, ?_⟩
  rw [goodTau]
  exact (Finset.prod_le_prod₀ (fun i _ ↦ Real.rpow_nonneg (hp i).1.le (w i))
    fun i _ ↦ Real.rpow_le_one (hp i).1.le (hp i).2 (hw i)).trans_eq Finset.prod_const_one

/-- Good's partial-fraction prefactor `w l ^ (card ι - 1) / ∏ k ≠ l, (w l - w k)` associated with
the `l`-th weight. -/
def goodPrefactor [DecidableEq ι] (w : ι → ℝ) (l : ι) : ℝ :=
  w l ^ (Fintype.card ι - 1) / ∏ k ∈ Finset.univ.erase l, (w l - w k)

/-- Defining formula for `goodPrefactor`. -/
theorem goodPrefactor_def [DecidableEq ι] (w : ι → ℝ) (l : ι) :
    goodPrefactor w l = w l ^ (Fintype.card ι - 1) / ∏ k ∈ Finset.univ.erase l, (w l - w k) := by
  rw [goodPrefactor]

@[simp, grind =]
theorem goodPrefactor_of_unique [DecidableEq ι] [Unique ι] (w : ι → ℝ) (l : ι) :
    goodPrefactor w l = 1 := by
  rw [goodPrefactor, Fintype.card_unique, Nat.sub_self, pow_zero]
  have herase : Finset.univ.erase l = (∅ : Finset ι) := by
    ext k
    simp [Unique.eq_default k, Unique.eq_default l]
  rw [herase, Finset.prod_empty, div_one]

/-- Reciprocal-rate representation of `goodPrefactor`: when all weights are nonzero, rewriting in
terms of the inverse weights `r k = (w k)⁻¹` identifies `goodPrefactor w l` with the simple-pole
hypoexponential product `∏ k ≠ l, (w k)⁻¹ / ((w k)⁻¹ - (w l)⁻¹)`. -/
theorem goodPrefactor_eq_prod_inv_sub [DecidableEq ι] {w : ι → ℝ} (hw : ∀ k, w k ≠ 0) (l : ι) :
    goodPrefactor w l = ∏ k ∈ Finset.univ.erase l, (w k)⁻¹ / ((w k)⁻¹ - (w l)⁻¹) := by
  have hterm : ∀ k ∈ Finset.univ.erase l,
      (w k)⁻¹ / ((w k)⁻¹ - (w l)⁻¹) = w l / (w l - w k) := by
    intro k _
    by_cases hkl : w k = w l
    · simp [hkl]
    · have hwk := hw k
      have hwl := hw l
      field_simp [hwk, hwl]
  rw [Finset.prod_congr rfl hterm, Finset.prod_div_distrib, Finset.prod_const,
    Finset.card_erase_of_mem (Finset.mem_univ l), Finset.card_univ, ← goodPrefactor_def]

end FisherGoodDefs

section FisherGoodStats

variable {ι Ω : Type*} [Fintype ι]

/-- Fisher's unweighted random product statistic `ω ↦ ∏ i, X i ω`. -/
def fisherStat (X : ι → Ω → ℝ) (ω : Ω) : ℝ :=
  ∏ i, X i ω

/-- Function-level defining formula for `fisherStat`. -/
theorem fisherStat_def (X : ι → Ω → ℝ) : fisherStat X = fun ω ↦ ∏ i, X i ω := by
  ext ω
  rw [fisherStat]

@[simp, grind =]
theorem fisherStat_apply (X : ι → Ω → ℝ) (ω : Ω) : fisherStat X ω = ∏ i, X i ω := by
  rw [fisherStat]

/-- Pointwise evaluation of `fisherStat` in terms of `fisherTau`. -/
theorem fisherStat_eq_fisherTau (X : ι → Ω → ℝ) (ω : Ω) :
    fisherStat X ω = fisherTau (fun i ↦ X i ω) := by
  rw [fisherStat, fisherTau]

/-- Good's weighted random product statistic `ω ↦ ∏ i, X i ω ^ w i`. -/
def goodStat (w : ι → ℝ) (X : ι → Ω → ℝ) (ω : Ω) : ℝ :=
  ∏ i, X i ω ^ w i

/-- Function-level defining formula for `goodStat`. -/
theorem goodStat_def (w : ι → ℝ) (X : ι → Ω → ℝ) : goodStat w X = fun ω ↦ ∏ i, X i ω ^ w i := by
  ext ω
  rw [goodStat]

@[simp, grind =]
theorem goodStat_apply (w : ι → ℝ) (X : ι → Ω → ℝ) (ω : Ω) :
    goodStat w X ω = ∏ i, X i ω ^ w i := by
  rw [goodStat]

@[simp, grind =]
theorem goodStat_ones (X : ι → Ω → ℝ) : goodStat (fun _ : ι ↦ (1 : ℝ)) X = fisherStat X := by
  ext ω
  simp

/-- Pointwise evaluation of `goodStat` in terms of `goodTau`. -/
theorem goodStat_eq_goodTau (w : ι → ℝ) (X : ι → Ω → ℝ) (ω : Ω) :
    goodStat w X ω = goodTau w (fun i ↦ X i ω) := by
  rw [goodStat, goodTau]

end FisherGoodStats

/-! ### Section 2: Exact Fisher and Good Laws -/

section FisherGoodLaws

private lemma ae_all_mem_Ioc_of_hasLaw_uniformMeasure {ι Ω : Type*} [Finite ι]
    [MeasurableSpace Ω] {P : Measure Ω} {X : ι → Ω → ℝ}
    (hlaw : ∀ i, HasLaw (X i) (TauCeti.Probability.uniformMeasure 0 1) P) :
    ∀ᵐ ω ∂P, ∀ i, X i ω ∈ Ioc 0 1 :=
  eventually_all.2 fun i ↦
    ((hlaw i).ae_iff measurableSet_Ioc.mem).2 TauCeti.Probability.ae_mem_Ioc_uniformMeasure

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {P : Measure Ω}

/-- If `X` is an independent finite family of `(0, 1]`-uniform random variables and `w` has
strictly positive weights, then `∑ i, -w i * log (X i ω)` has the hypoexponential law with rate
vector `i ↦ (w i)⁻¹`. -/
theorem hasLaw_sum_neg_mul_log_uniformMeasure {X : ι → Ω → ℝ} {w : ι → ℝ}
    (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (TauCeti.Probability.uniformMeasure 0 1) P)
    (hw : ∀ i, 0 < w i) :
    HasLaw (fun ω ↦ ∑ i, -w i * Real.log (X i ω))
      (TauCeti.Probability.hypoexponentialMeasure (fun i ↦ (w i)⁻¹)) P := by
  have hindep' : iIndepFun (fun i ω ↦ -w i * Real.log (X i ω)) P :=
    hindep.comp (fun i x ↦ -w i * Real.log x) fun i ↦ by fun_prop
  exact hindep'.hasLaw_sum_hypoexponentialMeasure fun i ↦
    hasLaw_neg_mul_log_of_uniformMeasure_zero_one (hlaw i) (hw i)

private lemma goodStat_eq_exp_neg_sum_of_pos {w : ι → ℝ} {x : ι → ℝ} (hx : ∀ i, 0 < x i) :
    (∏ i, x i ^ w i) = Real.exp (-∑ i, -w i * Real.log (x i)) := by
  have hsum : (-∑ i, -w i * Real.log (x i)) = ∑ i, Real.log (x i) * w i := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsum, Real.exp_sum]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Real.rpow_def_of_pos (hx i)]

/-- For a nonempty independent family of `(0, 1]`-uniform random variables with positive weights,
the lower-tail probability `P(goodStat w X ≤ τ)` at `τ ∈ (0, 1]` equals the survival probability of
`hypoexponentialMeasure (fun i ↦ (w i)⁻¹)` at `-log τ`. -/
theorem measureReal_goodStat_le_eq_one_sub_cdf [Nonempty ι] {X : ι → Ω → ℝ} {w : ι → ℝ} {τ : ℝ}
    (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (TauCeti.Probability.uniformMeasure 0 1) P)
    (hw : ∀ i, 0 < w i) (hτ : τ ∈ Ioc 0 1) :
    P.real {ω | goodStat w X ω ≤ τ} =
      1 - cdf (TauCeti.Probability.hypoexponentialMeasure (fun i ↦ (w i)⁻¹)) (-Real.log τ) := by
  let r : ι → ℝ := fun i ↦ (w i)⁻¹
  have hr : ∀ i, 0 < r i := fun i ↦ inv_pos.2 (hw i)
  let _ : IsProbabilityMeasure (TauCeti.Probability.hypoexponentialMeasure r) :=
    TauCeti.Probability.isProbabilityMeasure_hypoexponentialMeasure hr
  have hS := hasLaw_sum_neg_mul_log_uniformMeasure hindep hlaw hw
  have hae : ({ω | goodStat w X ω ≤ τ} : Set Ω) =ᵐ[P]
      {ω | -Real.log τ ≤ ∑ i, -w i * Real.log (X i ω)} := by
    filter_upwards [ae_all_mem_Ioc_of_hasLaw_uniformMeasure hlaw] with ω hω
    simp only [goodStat_apply,
      goodStat_eq_exp_neg_sum_of_pos fun i ↦ (hω i).1, ← Real.le_log_iff_exp_le hτ.1]
    constructor <;> intro h <;> linarith
  have hsing : TauCeti.Probability.hypoexponentialMeasure r {-Real.log τ} = 0 :=
    (Measure.continuousAt_cdf_iff _ (-Real.log τ)).1
      (TauCeti.Probability.continuous_cdf_hypoexponentialMeasure hr).continuousAt
  rw [measureReal_congr hae, hS.measureReal_eq measurableSet_Ici,
    show {x : ℝ | -Real.log τ ≤ x} = Ici (-Real.log τ) from rfl,
    ← measureReal_congr (Ioi_ae_eq_Ici' hsing),
    Measure.measureReal_Ioi_eq_one_sub_cdf]

/-- Because a nonempty hypoexponential law with positive rates has no atoms, strict and weak
threshold probabilities for `goodStat w X` coincide at every real threshold `τ`. -/
theorem measureReal_goodStat_lt_eq_le [Nonempty ι] {X : ι → Ω → ℝ} {w : ι → ℝ}
    (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (TauCeti.Probability.uniformMeasure 0 1) P)
    (hw : ∀ i, 0 < w i) (τ : ℝ) :
    P.real {ω | goodStat w X ω < τ} = P.real {ω | goodStat w X ω ≤ τ} := by
  rcases le_or_gt τ 0 with hτ | hτ
  · have hlt : ({ω | goodStat w X ω < τ} : Set Ω) =ᵐ[P] (∅ : Set Ω) := by
      filter_upwards [ae_all_mem_Ioc_of_hasLaw_uniformMeasure hlaw] with ω hω
      simp only [mem_empty_iff_false, iff_false, not_lt, goodStat_apply]
      exact hτ.trans (goodTau_pos fun i ↦ (hω i).1).le
    have hle : ({ω | goodStat w X ω ≤ τ} : Set Ω) =ᵐ[P] (∅ : Set Ω) := by
      filter_upwards [ae_all_mem_Ioc_of_hasLaw_uniformMeasure hlaw] with ω hω
      simp only [mem_empty_iff_false, iff_false, not_le, goodStat_apply]
      exact hτ.trans_lt (goodTau_pos fun i ↦ (hω i).1)
    rw [measureReal_congr hlt, measureReal_congr hle]
  · let r : ι → ℝ := fun i ↦ (w i)⁻¹
    have hr : ∀ i, 0 < r i := fun i ↦ inv_pos.2 (hw i)
    let _ : IsProbabilityMeasure (TauCeti.Probability.hypoexponentialMeasure r) :=
      TauCeti.Probability.isProbabilityMeasure_hypoexponentialMeasure hr
    have hS := hasLaw_sum_neg_mul_log_uniformMeasure hindep hlaw hw
    have hae_lt : ({ω | goodStat w X ω < τ} : Set Ω) =ᵐ[P]
        {ω | -Real.log τ < ∑ i, -w i * Real.log (X i ω)} := by
      filter_upwards [ae_all_mem_Ioc_of_hasLaw_uniformMeasure hlaw] with ω hω
      simp only [goodStat_apply,
        goodStat_eq_exp_neg_sum_of_pos fun i ↦ (hω i).1, ← Real.lt_log_iff_exp_lt hτ]
      constructor <;> intro h <;> linarith
    have hae_le : ({ω | goodStat w X ω ≤ τ} : Set Ω) =ᵐ[P]
        {ω | -Real.log τ ≤ ∑ i, -w i * Real.log (X i ω)} := by
      filter_upwards [ae_all_mem_Ioc_of_hasLaw_uniformMeasure hlaw] with ω hω
      simp only [goodStat_apply,
        goodStat_eq_exp_neg_sum_of_pos fun i ↦ (hω i).1, ← Real.le_log_iff_exp_le hτ]
      constructor <;> intro h <;> linarith
    have hsing : TauCeti.Probability.hypoexponentialMeasure r {-Real.log τ} = 0 :=
      (Measure.continuousAt_cdf_iff _ (-Real.log τ)).1
        (TauCeti.Probability.continuous_cdf_hypoexponentialMeasure hr).continuousAt
    rw [measureReal_congr hae_lt, measureReal_congr hae_le,
      hS.measureReal_eq measurableSet_Ioi, hS.measureReal_eq measurableSet_Ici,
      show {x : ℝ | -Real.log τ < x} = Ioi (-Real.log τ) from rfl,
      show {x : ℝ | -Real.log τ ≤ x} = Ici (-Real.log τ) from rfl,
      measureReal_congr (Ioi_ae_eq_Ici' hsing)]

/-- **Fisher's combined P-value formula**: for a nonempty independent finite family `X` of
`(0, 1]`-uniform random variables and `τ ∈ (0, 1]`,
`P(∏ i, X i ≤ τ) = τ * ∑ l < card ι, (log (1 / τ)) ^ l / l!`. -/
theorem measureReal_fisherStat_le [Nonempty ι] {X : ι → Ω → ℝ} {τ : ℝ}
    (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (TauCeti.Probability.uniformMeasure 0 1) P)
    (hτ : τ ∈ Ioc 0 1) :
    P.real {ω | fisherStat X ω ≤ τ} =
      τ * ∑ l ∈ Finset.range (Fintype.card ι), (Real.log (1 / τ)) ^ l / (l.factorial : ℝ) := by
  have hrew : {ω | fisherStat X ω ≤ τ} = {ω | goodStat (fun _ : ι ↦ (1 : ℝ)) X ω ≤ τ} := by
    simp only [goodStat_ones]
  have ht : 0 ≤ -Real.log τ := neg_nonneg.2 (Real.log_nonpos hτ.1.le hτ.2)
  rw [hrew, measureReal_goodStat_le_eq_one_sub_cdf hindep hlaw (fun _ ↦ zero_lt_one) hτ]
  simp only [inv_one]
  rw [TauCeti.Probability.hypoexponentialMeasure_const (ι := ι) zero_lt_one,
    one_sub_cdf_gammaMeasure_natCast zero_lt_one Fintype.card_pos ht, erlangSurvivalH_def,
    one_mul, neg_neg, Real.exp_log hτ.1, Nat.sub_add_cancel Fintype.card_pos, one_div,
    Real.log_inv]

/-- Fisher's combined P-value formula evaluated at the observed product threshold
`τ = fisherTau p` of a family `p : ι → ℝ` of P-values in `(0, 1]`. -/
theorem measureReal_fisherStat_le_fisherTau [Nonempty ι] {X : ι → Ω → ℝ} {p : ι → ℝ}
    (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (TauCeti.Probability.uniformMeasure 0 1) P)
    (hp : ∀ i, p i ∈ Ioc 0 1) :
    P.real {ω | fisherStat X ω ≤ fisherTau p} =
      fisherTau p * ∑ l ∈ Finset.range (Fintype.card ι),
        (Real.log (1 / fisherTau p)) ^ l / (l.factorial : ℝ) :=
  measureReal_fisherStat_le hindep hlaw (fisherTau_mem_Ioc hp)

/-- **Good's combined P-value formula**: for a nonempty independent finite family `X` of
`(0, 1]`-uniform random variables, pairwise distinct positive weights `w`, and `τ ∈ (0, 1]`,
`P(∏ i, X i ^ w i ≤ τ) = ∑ l, goodPrefactor w l * τ ^ (1 / w l)`. -/
theorem measureReal_goodStat_le [DecidableEq ι] [Nonempty ι] {X : ι → Ω → ℝ} {w : ι → ℝ} {τ : ℝ}
    (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (TauCeti.Probability.uniformMeasure 0 1) P)
    (hw : ∀ i, 0 < w i) (hinj : Function.Injective w) (hτ : τ ∈ Ioc 0 1) :
    P.real {ω | goodStat w X ω ≤ τ} = ∑ l, goodPrefactor w l * τ ^ (1 / w l) := by
  have hr : ∀ i, 0 < (w i)⁻¹ := fun i ↦ inv_pos.2 (hw i)
  have hrinj : Function.Injective (fun i ↦ (w i)⁻¹) := inv_injective.comp hinj
  have ht : 0 ≤ -Real.log τ := neg_nonneg.2 (Real.log_nonpos hτ.1.le hτ.2)
  rw [measureReal_goodStat_le_eq_one_sub_cdf hindep hlaw hw hτ,
    TauCeti.Probability.cdf_hypoexponentialMeasure_of_injective hr hrinj ht, sub_sub_cancel]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← goodPrefactor_eq_prod_inv_sub (fun k ↦ (hw k).ne') l, Real.rpow_def_of_pos hτ.1]
  have hexp : -((w l)⁻¹ * -Real.log τ) = Real.log τ * (1 / w l) := by ring
  rw [hexp, mul_comm]

/-- Good's combined P-value formula evaluated at the observed weighted product threshold
`τ = goodTau w p` of a family `p : ι → ℝ` of P-values in `(0, 1]`. -/
theorem measureReal_goodStat_le_goodTau [DecidableEq ι] [Nonempty ι] {X : ι → Ω → ℝ}
    {w p : ι → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (TauCeti.Probability.uniformMeasure 0 1) P)
    (hw : ∀ i, 0 < w i) (hinj : Function.Injective w) (hp : ∀ i, p i ∈ Ioc 0 1) :
    P.real {ω | goodStat w X ω ≤ goodTau w p} =
      ∑ l, goodPrefactor w l * (goodTau w p) ^ (1 / w l) :=
  measureReal_goodStat_le hindep hlaw hw hinj (goodTau_mem_Ioc (fun i ↦ (hw i).le) hp)

end FisherGoodLaws

end Papers.arxiv_1011_6627

end
