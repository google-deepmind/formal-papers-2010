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

import TauCeti.Probability.Distributions.Hypoexponential.Cdf

/-!
# Grouped Weighted Product Statistic and Unit-Hypercube Integral

This module defines the grouped weighted product threshold `groupedTau`, the flattened rate
vector `groupedInvWeights`, the grouped random statistic `groupedStat`, and the Heaviside step
function `heavisideStep`. It connects `groupedStat` to the hypoexponential law and to the
Heaviside integral over the unit hypercube `(0, 1] ^ M` and `[0, 1] ^ M`.

## Main declarations

* `groupedTau`, `groupedInvWeights`, `groupedStat`, `heavisideStep`: grouped product thresholds,
  flattened inverse-weight vectors, random product statistics, and right-open Heaviside step
  function, with single-group and singleton-group reductions.
* `hasLaw_sum_neg_mul_log_grouped`, `measureReal_groupedStat_le_eq_one_sub_cdf`,
  `measureReal_groupedStat_lt_eq_le`, `measureReal_groupedStat_le_zero`: hypoexponential law of
  the grouped negative-logarithm sum, atomless strict/weak probability equality, and zero-threshold
  vanishing (`P(Q ≤ 0) = 0`).
* `measureReal_groupedStat_le_eq_unitCube_integral`,
  `measureReal_groupedStat_le_eq_unitCube_Icc_integral`: representation of `P(groupedStat w X ≤ τ)`
  as a Lebesgue integral of the Heaviside step function over `(0, 1]` and `[0, 1]` hypercubes.

## Source correspondence

Formalizes Section 3 and the initial hypercube integral of Section 4 of Gelio Alves and Yi-Kuo Yu,
"Combining independent, arbitrarily weighted P-values: a new solution to an old problem using a
novel expansion with controllable accuracy" (`arXiv:1011.6627`, `Stat_corr_arXiv.tex`):

* Eqs. (8)–(9) (grouped threshold and statistic): `groupedTau`, `groupedStat`, and
  specializations to Fisher's (`groupedTau_of_unique_of_eq_one`, `groupedStat_of_unique_of_eq_one`)
  and Good's (`groupedTau_ones_card`, `groupedStat_ones_card`) cases.
* Eq. (10): `heavisideStep`, `measureReal_groupedStat_le_eq_unitCube_integral`, and
  `measureReal_groupedStat_le_eq_unitCube_Icc_integral`.
* Section 4 boundary `F(τ = 0) = 0`: `measureReal_groupedStat_le_zero`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal

namespace Papers.arxiv_1011_6627

/-! ### Section 1: Grouped Thresholds, Weights, and Statistics -/

section GroupedDefs

variable {κ : Type*} [Fintype κ] {n : κ → ℕ}

/-- Grouped weighted product threshold `∏ k, (∏ j, p k j) ^ w k`, weighting P-values equally
within each group `k` of size `n k` and weighting distinct groups by `w k`. -/
def groupedTau (w : κ → ℝ) (p : ∀ k, Fin (n k) → ℝ) : ℝ :=
  ∏ k, (∏ j, p k j) ^ w k

/-- Defining formula for `groupedTau`. -/
theorem groupedTau_def (w : κ → ℝ) (p : ∀ k, Fin (n k) → ℝ) :
    groupedTau w p = ∏ k, (∏ j, p k j) ^ w k := by
  rw [groupedTau]

/-- `groupedTau` is Good's weighted product applied to the within-group Fisher products. -/
theorem groupedTau_eq_goodTau_fisherTau (w : κ → ℝ) (p : ∀ k, Fin (n k) → ℝ) :
    groupedTau w p = goodTau w (fun k ↦ fisherTau (p k)) := by
  rw [groupedTau, goodTau_def]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [fisherTau_def]

/-- `groupedTau w p` is strictly positive whenever every `p k j` is strictly positive. -/
theorem groupedTau_pos {w : κ → ℝ} {p : ∀ k, Fin (n k) → ℝ} (hp : ∀ k j, 0 < p k j) :
    0 < groupedTau w p := by
  rw [groupedTau_eq_goodTau_fisherTau]
  exact goodTau_pos fun k ↦ fisherTau_pos (hp k)

/-- If every group weight `w k` is nonnegative and every `p k j` lies in `(0, 1]`, then
`groupedTau w p` lies in `(0, 1]`. -/
theorem groupedTau_mem_Ioc {w : κ → ℝ} {p : ∀ k, Fin (n k) → ℝ} (hw : ∀ k, 0 ≤ w k)
    (hp : ∀ k j, p k j ∈ Ioc 0 1) :
    groupedTau w p ∈ Ioc 0 1 := by
  rw [groupedTau_eq_goodTau_fisherTau]
  exact goodTau_mem_Ioc hw fun k ↦ fisherTau_mem_Ioc (hp k)

/-- For a single group (`[Unique κ]`), `groupedTau w p` reduces to
`(fisherTau (p default)) ^ w default`. -/
@[simp, grind =]
theorem groupedTau_of_unique [Unique κ] (w : κ → ℝ) (p : ∀ k, Fin (n k) → ℝ) :
    groupedTau w p = (fisherTau (p default)) ^ w default := by
  simp [groupedTau, fisherTau_def]

/-- For a single group with unit weight `w default = 1`, `groupedTau w p` reduces to
`fisherTau (p default)`. -/
theorem groupedTau_of_unique_of_eq_one [Unique κ] {w : κ → ℝ} (hw : w default = 1)
    (p : ∀ k, Fin (n k) → ℝ) :
    groupedTau w p = fisherTau (p default) := by
  rw [groupedTau_of_unique, hw, Real.rpow_one]

/-- When every group is a singleton (`n = fun _ ↦ 1`), `groupedTau` reduces to `goodTau`. -/
@[simp, grind =]
theorem groupedTau_ones_card (w : κ → ℝ) (p : κ → Fin 1 → ℝ) :
    groupedTau (n := fun _ ↦ 1) w p = goodTau w (fun k ↦ p k 0) := by
  simp [groupedTau, goodTau_def]

end GroupedDefs

section GroupedStatsAndWeights

/-- Flattened inverse-weight vector `(k, j) ↦ r k` on `Σ k : κ, Fin (n k)`, assigning group `k`'s
rate `r k` to each of its `n k` members. -/
def groupedInvWeights {κ : Type*} (n : κ → ℕ) (r : κ → ℝ) (idx : Σ k : κ, Fin (n k)) : ℝ :=
  r idx.1

/-- Function-level defining formula for `groupedInvWeights`. -/
theorem groupedInvWeights_def {κ : Type*} (n : κ → ℕ) (r : κ → ℝ) :
    groupedInvWeights n r = fun idx ↦ r idx.1 := by
  ext idx
  rw [groupedInvWeights]

@[simp, grind =]
theorem groupedInvWeights_apply {κ : Type*} (n : κ → ℕ) (r : κ → ℝ) (idx : Σ k : κ, Fin (n k)) :
    groupedInvWeights n r idx = r idx.1 := by
  rw [groupedInvWeights]

variable {κ Ω : Type*} [Fintype κ] {n : κ → ℕ}

/-- Grouped weighted random product statistic `ω ↦ ∏ k, (∏ j, X k j ω) ^ w k`. -/
def groupedStat (w : κ → ℝ) (X : ∀ k, Fin (n k) → Ω → ℝ) (ω : Ω) : ℝ :=
  ∏ k, (∏ j, X k j ω) ^ w k

/-- Function-level defining formula for `groupedStat`. -/
theorem groupedStat_def (w : κ → ℝ) (X : ∀ k, Fin (n k) → Ω → ℝ) :
    groupedStat w X = fun ω ↦ ∏ k, (∏ j, X k j ω) ^ w k := by
  ext ω
  rw [groupedStat]

@[simp, grind =]
theorem groupedStat_apply (w : κ → ℝ) (X : ∀ k, Fin (n k) → Ω → ℝ) (ω : Ω) :
    groupedStat w X ω = ∏ k, (∏ j, X k j ω) ^ w k := by
  rw [groupedStat]

/-- Pointwise evaluation of `groupedStat` in terms of `groupedTau`. -/
theorem groupedStat_eq_groupedTau (w : κ → ℝ) (X : ∀ k, Fin (n k) → Ω → ℝ) (ω : Ω) :
    groupedStat w X ω = groupedTau w (fun k j ↦ X k j ω) := by
  rw [groupedStat, groupedTau_def]

/-- For a single group (`[Unique κ]`), `groupedStat w X ω` reduces to
`(fisherStat (X default) ω) ^ w default`. -/
theorem groupedStat_of_unique [Unique κ] (w : κ → ℝ) (X : ∀ k, Fin (n k) → Ω → ℝ) (ω : Ω) :
    groupedStat w X ω = (fisherStat (X default) ω) ^ w default := by
  simp [groupedStat, fisherStat_apply]

/-- For a single group with unit weight `w default = 1`, `groupedStat w X` coincides with
`fisherStat (X default)`. -/
theorem groupedStat_of_unique_of_eq_one [Unique κ] {w : κ → ℝ} (hw : w default = 1)
    (X : ∀ k, Fin (n k) → Ω → ℝ) :
    groupedStat w X = fisherStat (X default) := by
  ext ω
  rw [groupedStat_of_unique, hw, Real.rpow_one]

/-- Pointwise form of `groupedStat_of_unique_of_eq_one`. -/
theorem groupedStat_of_unique_of_eq_one_apply [Unique κ] {w : κ → ℝ} (hw : w default = 1)
    (X : ∀ k, Fin (n k) → Ω → ℝ) (ω : Ω) :
    groupedStat w X ω = fisherStat (X default) ω :=
  congrFun (groupedStat_of_unique_of_eq_one hw X) ω

/-- When every group is a singleton (`n = fun _ ↦ 1`), `groupedStat` coincides with `goodStat`. -/
@[simp, grind =]
theorem groupedStat_ones_card (w : κ → ℝ) (X : κ → Fin 1 → Ω → ℝ) :
    groupedStat (n := fun _ ↦ 1) w X = goodStat w (fun k ↦ X k 0) := by
  ext ω
  simp [groupedStat, goodStat_apply]

/-- Pointwise form of `groupedStat_ones_card`. -/
theorem groupedStat_ones_card_apply (w : κ → ℝ) (X : κ → Fin 1 → Ω → ℝ) (ω : Ω) :
    groupedStat (n := fun _ ↦ 1) w X ω = goodStat w (fun k ↦ X k 0) ω :=
  congrFun (groupedStat_ones_card w X) ω

end GroupedStatsAndWeights

/-! ### Section 2: Hypoexponential Law and Heaviside Unit-Hypercube Integral -/

section HeavisideAndGroupedLaws

/-- The right-open Heaviside step function `θ(x)`, equal to `1` for `0 < x` and `0` for `x ≤ 0`. -/
def heavisideStep (x : ℝ) : ℝ :=
  if 0 < x then 1 else 0

/-- Defining formula for `heavisideStep`. -/
theorem heavisideStep_def (x : ℝ) : heavisideStep x = if 0 < x then 1 else 0 := by
  rw [heavisideStep]

@[simp, grind =]
theorem heavisideStep_of_pos {x : ℝ} (hx : 0 < x) : heavisideStep x = 1 :=
  ite_eq_left hx

@[simp, grind =]
theorem heavisideStep_of_nonpos {x : ℝ} (hx : x ≤ 0) : heavisideStep x = 0 :=
  ite_eq_right (not_lt.2 hx)

/-- `heavisideStep` is Borel measurable. -/
@[fun_prop]
theorem measurable_heavisideStep : Measurable heavisideStep :=
  measurable_const.ite measurableSet_Ioi measurable_const

private lemma ae_all_mem_Ioc_of_hasLaw_uniformMeasure {ι Ω : Type*} [Finite ι]
    [MeasurableSpace Ω] {P : Measure Ω} {X : ι → Ω → ℝ}
    (hlaw : ∀ i, HasLaw (X i) (TauCeti.Probability.uniformMeasure 0 1) P) :
    ∀ᵐ ω ∂P, ∀ i, X i ω ∈ Ioc 0 1 :=
  eventually_all.2 fun i ↦
    ((hlaw i).ae_iff measurableSet_Ioc.mem).2 TauCeti.Probability.ae_mem_Ioc_uniformMeasure

private lemma finset_prod_rpow_of_nonneg {α : Type*} (s : Finset α) {f : α → ℝ}
    (hf : ∀ a ∈ s, 0 ≤ f a) (w : ℝ) :
    (∏ a ∈ s, f a) ^ w = ∏ a ∈ s, f a ^ w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)),
      ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)]

private lemma grouped_prod_eq_flat_prod {κ : Type*} [Fintype κ] {n : κ → ℕ} (w : κ → ℝ)
    {x : (Σ k : κ, Fin (n k)) → ℝ} (hx : ∀ idx, 0 ≤ x idx) :
    (∏ k, (∏ j, x ⟨k, j⟩) ^ w k) = ∏ idx : Σ k : κ, Fin (n k), x idx ^ w idx.1 := by
  have h1 : (∏ k, (∏ j, x ⟨k, j⟩) ^ w k) = ∏ k, ∏ j, x ⟨k, j⟩ ^ w k :=
    Finset.prod_congr rfl fun k _ ↦
      finset_prod_rpow_of_nonneg Finset.univ (fun j _ ↦ hx ⟨k, j⟩) (w k)
  rw [h1]
  exact (Fintype.prod_sigma fun idx ↦ x idx ^ w idx.1).symm

variable {κ Ω : Type*} [Fintype κ] {n : κ → ℕ} [MeasurableSpace Ω] {P : Measure Ω}

/-- Under independence across all group members `(k, j) : Σ k : κ, Fin (n k)` and positive group
weights `w`, the flattened negative-log sum has the hypoexponential law with rate vector
`groupedInvWeights n (fun k ↦ (w k)⁻¹)`. -/
theorem hasLaw_sum_neg_mul_log_grouped
    {X : ∀ k, Fin (n k) → Ω → ℝ} {w : κ → ℝ}
    (hindep : iIndepFun (fun idx : Σ k : κ, Fin (n k) ↦ X idx.1 idx.2) P)
    (hlaw : ∀ k j, HasLaw (X k j) (TauCeti.Probability.uniformMeasure 0 1) P)
    (hw : ∀ k, 0 < w k) :
    HasLaw (fun ω ↦ ∑ idx : Σ k : κ, Fin (n k), -w idx.1 * Real.log (X idx.1 idx.2 ω))
      (TauCeti.Probability.hypoexponentialMeasure (groupedInvWeights n (fun k ↦ (w k)⁻¹))) P :=
  hasLaw_sum_neg_mul_log_uniformMeasure hindep (fun idx ↦ hlaw idx.1 idx.2) (fun idx ↦ hw idx.1)

private lemma groupedStat_ae_eq_flat_goodStat
    {X : ∀ k, Fin (n k) → Ω → ℝ} {w : κ → ℝ}
    (hlaw : ∀ k j, HasLaw (X k j) (TauCeti.Probability.uniformMeasure 0 1) P) :
    groupedStat w X =ᵐ[P]
      goodStat (fun idx : Σ k : κ, Fin (n k) ↦ w idx.1) (fun idx ↦ X idx.1 idx.2) := by
  filter_upwards [ae_all_mem_Ioc_of_hasLaw_uniformMeasure fun idx : Σ k : κ, Fin (n k) ↦
    hlaw idx.1 idx.2] with ω hω
  rw [groupedStat_apply, goodStat_apply, grouped_prod_eq_flat_prod w fun idx ↦ (hω idx).1.le]

/-- For a nonempty grouped family of independent `(0, 1]`-uniform random variables with positive
group weights, `P(groupedStat w X ≤ τ)` at `τ ∈ (0, 1]` equals the survival probability of
`hypoexponentialMeasure (groupedInvWeights n (fun k ↦ (w k)⁻¹))` at `-log τ`. -/
theorem measureReal_groupedStat_le_eq_one_sub_cdf [Nonempty (Σ k : κ, Fin (n k))]
    {X : ∀ k, Fin (n k) → Ω → ℝ} {w : κ → ℝ} {τ : ℝ}
    (hindep : iIndepFun (fun idx : Σ k : κ, Fin (n k) ↦ X idx.1 idx.2) P)
    (hlaw : ∀ k j, HasLaw (X k j) (TauCeti.Probability.uniformMeasure 0 1) P)
    (hw : ∀ k, 0 < w k) (hτ : τ ∈ Ioc 0 1) :
    P.real {ω | groupedStat w X ω ≤ τ} =
      1 - cdf (TauCeti.Probability.hypoexponentialMeasure
        (groupedInvWeights n (fun k ↦ (w k)⁻¹))) (-Real.log τ) := by
  have hae_eq : ({ω | groupedStat w X ω ≤ τ} : Set Ω) =ᵐ[P]
      {ω | goodStat (fun idx : Σ k : κ, Fin (n k) ↦ w idx.1)
        (fun idx ↦ X idx.1 idx.2) ω ≤ τ} :=
    (groupedStat_ae_eq_flat_goodStat (w := w) hlaw).mono fun _ hω ↦ Iff.of_eq (congrArg (· ≤ τ) hω)
  rw [measureReal_congr hae_eq]
  exact measureReal_goodStat_le_eq_one_sub_cdf hindep (fun idx ↦ hlaw idx.1 idx.2)
    (fun idx ↦ hw idx.1) hτ

/-- At threshold `τ = 0` (or below), `P(groupedStat w X ≤ τ) = 0`. -/
theorem measureReal_groupedStat_le_zero
    {X : ∀ k, Fin (n k) → Ω → ℝ} {w : κ → ℝ}
    (hlaw : ∀ k j, HasLaw (X k j) (TauCeti.Probability.uniformMeasure 0 1) P)
    {τ : ℝ} (hτ : τ ≤ 0) :
    P.real {ω | groupedStat w X ω ≤ τ} = 0 := by
  have hae_empty : ({ω | groupedStat w X ω ≤ τ} : Set Ω) =ᵐ[P] (∅ : Set Ω) := by
    filter_upwards [ae_all_mem_Ioc_of_hasLaw_uniformMeasure fun idx : Σ k : κ, Fin (n k) ↦
      hlaw idx.1 idx.2] with ω hω
    simp only [mem_empty_iff_false, iff_false, not_le, groupedStat_apply]
    exact hτ.trans_lt (groupedTau_pos fun k j ↦ (hω ⟨k, j⟩).1)
  rw [measureReal_congr hae_empty, measureReal_empty]

/-- Strict and weak threshold probabilities for `groupedStat w X` coincide at every real threshold
`τ` when the total index set `Σ k : κ, Fin (n k)` is nonempty and all group weights are positive. -/
theorem measureReal_groupedStat_lt_eq_le [Nonempty (Σ k : κ, Fin (n k))]
    {X : ∀ k, Fin (n k) → Ω → ℝ} {w : κ → ℝ}
    (hindep : iIndepFun (fun idx : Σ k : κ, Fin (n k) ↦ X idx.1 idx.2) P)
    (hlaw : ∀ k j, HasLaw (X k j) (TauCeti.Probability.uniformMeasure 0 1) P)
    (hw : ∀ k, 0 < w k) (τ : ℝ) :
    P.real {ω | groupedStat w X ω < τ} = P.real {ω | groupedStat w X ω ≤ τ} := by
  have hae := groupedStat_ae_eq_flat_goodStat (w := w) hlaw
  have hae_lt : ({ω | groupedStat w X ω < τ} : Set Ω) =ᵐ[P]
      {ω | goodStat (fun idx : Σ k : κ, Fin (n k) ↦ w idx.1)
        (fun idx ↦ X idx.1 idx.2) ω < τ} :=
    hae.mono fun _ hω ↦ Iff.of_eq (congrArg (· < τ) hω)
  have hae_le : ({ω | groupedStat w X ω ≤ τ} : Set Ω) =ᵐ[P]
      {ω | goodStat (fun idx : Σ k : κ, Fin (n k) ↦ w idx.1)
        (fun idx ↦ X idx.1 idx.2) ω ≤ τ} :=
    hae.mono fun _ hω ↦ Iff.of_eq (congrArg (· ≤ τ) hω)
  rw [measureReal_congr hae_lt, measureReal_congr hae_le]
  exact measureReal_goodStat_lt_eq_le hindep (fun idx ↦ hlaw idx.1 idx.2) (fun idx ↦ hw idx.1) τ

/-- **Heaviside unit-cube integral representation (`(0, 1]` cube)**: for a nonempty grouped family
of independent `(0, 1]`-uniform random variables with positive group weights and any real threshold
`τ`, `P(groupedStat w X ≤ τ)` equals the Lebesgue integral over `(0, 1] ^ (Σ k, Fin (n k))` of
`heavisideStep (τ - ∏ k, (∏ j, x ⟨k, j⟩) ^ w k)`. -/
theorem measureReal_groupedStat_le_eq_unitCube_integral [Nonempty (Σ k : κ, Fin (n k))]
    {X : ∀ k, Fin (n k) → Ω → ℝ} {w : κ → ℝ}
    (hindep : iIndepFun (fun idx : Σ k : κ, Fin (n k) ↦ X idx.1 idx.2) P)
    (hlaw : ∀ k j, HasLaw (X k j) (TauCeti.Probability.uniformMeasure 0 1) P)
    (hw : ∀ k, 0 < w k) (τ : ℝ) :
    P.real {ω | groupedStat w X ω ≤ τ} =
      ∫ x in Set.pi Set.univ (fun _ : Σ k : κ, Fin (n k) ↦ Ioc (0 : ℝ) 1),
        heavisideStep (τ - ∏ k, (∏ j, x ⟨k, j⟩) ^ w k) := by
  let ι := Σ k : κ, Fin (n k)
  let G : (ι → ℝ) → ℝ := fun x ↦ ∏ k, (∏ j, x ⟨k, j⟩) ^ w k
  have hG_meas : Measurable G := by fun_prop
  have hpi : HasLaw (fun ω (idx : ι) ↦ X idx.1 idx.2 ω)
      (Measure.pi fun _ : ι ↦ TauCeti.Probability.uniformMeasure 0 1) P :=
    hindep.hasLaw_pi fun idx ↦ hlaw idx.1 idx.2
  have hunif : TauCeti.Probability.uniformMeasure 0 1 = volume.restrict (Ioc (0 : ℝ) 1) := by
    rw [TauCeti.Probability.uniformMeasure_eq_smul]
    norm_num
  have hvol : (volume : Measure (ι → ℝ)).restrict (Set.pi Set.univ fun _ : ι ↦ Ioc (0 : ℝ) 1) =
      Measure.pi (fun _ : ι ↦ TauCeti.Probability.uniformMeasure 0 1) := by
    rw [hunif]
    exact Measure.restrict_pi_pi (μ := fun _ : ι ↦ (volume : Measure ℝ))
      (fun _ : ι ↦ Ioc (0 : ℝ) 1)
  have hind : (fun x : ι → ℝ ↦ heavisideStep (τ - G x)) =
      {x : ι → ℝ | G x < τ}.indicator 1 := by
    ext x
    by_cases hx : G x < τ
    · rw [Set.indicator_of_mem hx, Pi.one_apply, heavisideStep_of_pos (sub_pos.2 hx)]
    · rw [Set.indicator_of_notMem hx, heavisideStep_of_nonpos (sub_nonpos.2 (not_lt.1 hx))]
  have hset_meas : MeasurableSet {x : ι → ℝ | G x < τ} :=
    measurableSet_lt hG_meas measurable_const
  rw [← measureReal_groupedStat_lt_eq_le hindep hlaw hw τ, hvol, hind,
    integral_indicator_one hset_meas, ← hpi.measureReal_eq hset_meas]
  rfl

/-- **Heaviside unit-cube integral representation (`[0, 1]` cube)**: because `(0, 1]` and `[0, 1]`
differ by a Lebesgue-null endpoint in each coordinate, the unit-hypercube integral for
`P(groupedStat w X ≤ τ)` holds identically over `[0, 1] ^ (Σ k, Fin (n k))`. -/
theorem measureReal_groupedStat_le_eq_unitCube_Icc_integral [Nonempty (Σ k : κ, Fin (n k))]
    {X : ∀ k, Fin (n k) → Ω → ℝ} {w : κ → ℝ}
    (hindep : iIndepFun (fun idx : Σ k : κ, Fin (n k) ↦ X idx.1 idx.2) P)
    (hlaw : ∀ k j, HasLaw (X k j) (TauCeti.Probability.uniformMeasure 0 1) P)
    (hw : ∀ k, 0 < w k) (τ : ℝ) :
    P.real {ω | groupedStat w X ω ≤ τ} =
      ∫ x in Set.pi Set.univ (fun _ : Σ k : κ, Fin (n k) ↦ Icc (0 : ℝ) 1),
        heavisideStep (τ - ∏ k, (∏ j, x ⟨k, j⟩) ^ w k) := by
  rw [measureReal_groupedStat_le_eq_unitCube_integral hindep hlaw hw τ]
  exact setIntegral_congr_set
    (Measure.pi_Ioc_ae_eq_pi_Icc (μ := fun _ : Σ k : κ, Fin (n k) ↦ (volume : Measure ℝ)))

end HeavisideAndGroupedLaws

end Papers.arxiv_1011_6627

end
