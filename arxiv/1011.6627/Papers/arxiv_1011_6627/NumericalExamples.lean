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

public import Papers.arxiv_1011_6627.ExpansionFourthOrder

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Worked Numerical Examples and Formula Discrepancy Analyses

This module formalizes the worked numerical examples in Section 6 (Examples (b) and (c)) and
analyzes the three discrepancies between printed formulas/numbers and exact mathematical values:

1. **Section 4 (Eq. (20), line 338)**: the parenthetical remark states
   `H(x, 0) = 1 \forall x`, whereas `H(x, 0) = e^{-x}` (which is precisely what yields
   `H(r_l t, 0) = e^{-t / w_l} = \tau_G^{1 / w_l}` in Good's formula).
2. **Section 6, Example (b) (lines 623–657)**: for the five nearly degenerate weights
   `{0.54531152, 0.54532057, 0.54531221, 0.54531399, 0.54531776}`, the single-cluster third-order
   deviation moment `Y_{1;3}` is strictly positive (since the largest weight `0.54532057` has the
   smallest inverse weight and hence the dominant negative deviation `η_{1;2} < 0`), so the
   third-order correction term in Eq. (32) is strictly positive rather than negative as printed
   on line 655 (`-1.066323 \times 10^{-21}`).
3. **Section 6, Example (c) (lines 664–703, Eq. (34))**: for the five distinct inverse weights
   `{0.6, 0.65, 1.2, 1.25, 1.3}`, each individual summand of the unclustered unified CDF formula
   Eq. (21) (`m = 5`, `n_k = 1`) is identically equal to the corresponding summand of Good's
   formula Eq. (6) (unlike the distinct intermediate summands printed on lines 679–680), while
   clustering at radius `η = 0.1` produces two symmetric clusters (`r_1 = 0.625`, `r_2 = 1.25`)
   whose third-order expansion terms vanish identically.

## Main declarations

* `erlangSurvivalH_zero_ne_one_of_ne_zero`, `erlangSurvivalH_zero_mul_rpow_eq`: counterexample to
  `H(x, 0) = 1` for `x ≠ 0` and exact `H((1 / w) * (-log τ), 0) = τ ^ (1 / w)` repair.
* `exampleBPValues`, `exampleBWeights`, `exampleBDeviations`,
  `clusterMomentY_three_exampleBDeviations_pos`, `exampleB_thirdOrderTerm_pos`,
  `exampleB_fourthOrder_error_bound`: five-weight nearly degenerate example, positivity of the
  third-order expansion term, and quantitative fourth-order error bound.
* `groupedUnifiedCDF_summand_ones_eq_goodPrefactor_mul`, `exampleCInvWeights`, `exampleCWeights`,
  `exampleC_good_eq_groupedUnifiedCDF_summand`, `exampleC_twoCluster_fourthOrder_eq`,
  `exampleC_twoCluster_fourthOrder_error_bound`: term-by-term equality between the `n ≡ 1` unified
  CDF and Good's formula, and two-cluster zero-skewness fourth-order expansion.

## Source correspondence

Anchored to `Stat_corr_arXiv.tex` (`arXiv:1011.6627v1`), Section 4
(lines 338–342) and Section 6 (lines 623–703). See `Papers/arxiv-1011.6627/README.md`
(`## Formalization Notes`) for details on these remarks and the explicit analytic hypotheses.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped Finset

namespace Papers.arxiv_1011_6627

/-! ### Section 1: Erlang Survival Function at Order Zero (`H(x, 0) = e^{-x}`) -/

section ErlangZeroErratum

/-- For every nonzero real argument `x ≠ 0`, `erlangSurvivalH x 0 = exp (-x)` is strictly distinct
from `1` (correcting the parenthetical remark `H(x, 0) = 1` for all `x` in the Good reduction). -/
theorem erlangSurvivalH_zero_ne_one_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    erlangSurvivalH x 0 ≠ 1 := by
  rw [erlangSurvivalH_zero]
  intro h
  have hlog : -x = 0 := by
    rw [← Real.log_exp (-x), h, Real.log_one]
  exact hx (neg_eq_zero.mp hlog)

/-- Evaluating `erlangSurvivalH ((1 / w) * (-log τ)) 0` via `H(x, 0) = exp (-x)` yields
`τ ^ (1 / w)` for `0 < τ`. -/
theorem erlangSurvivalH_zero_mul_rpow_eq {w τ : ℝ} (hτ : 0 < τ) :
    erlangSurvivalH ((1 / w) * (-Real.log τ)) 0 = τ ^ (1 / w) := by
  rw [erlangSurvivalH_zero, Real.rpow_def_of_pos hτ]
  congr 1
  ring

end ErlangZeroErratum

/-! ### Section 2: Five-Weight Nearly Degenerate Numerical Example -/

section ExampleB

/-- The five input P-values `{0.008000257, 0.008579261, 0.0008911761, 0.006967988, 0.004973110}`
in the five-weight nearly degenerate numerical example. -/
def exampleBPValues : Fin 5 → ℝ :=
  ![8000257 / 10 ^ 9, 8579261 / 10 ^ 9, 8911761 / 10 ^ 10, 6967988 / 10 ^ 9, 4973110 / 10 ^ 9]

/-- Defining formula for `exampleBPValues`. -/
theorem exampleBPValues_def :
    exampleBPValues =
      ![8000257 / 10 ^ 9, 8579261 / 10 ^ 9, 8911761 / 10 ^ 10, 6967988 / 10 ^ 9,
        4973110 / 10 ^ 9] :=
  rfl

/-- Every P-value in `exampleBPValues` lies in `(0, 1]`. -/
theorem exampleBPValues_mem_Ioc (i : Fin 5) : exampleBPValues i ∈ Ioc 0 1 := by
  fin_cases i <;> simp only [exampleBPValues_def, mem_Ioc] <;> constructor <;> norm_num

/-- The five nearly degenerate weights
`{0.54531152, 0.54532057, 0.54531221, 0.54531399, 0.54531776}` in the numerical example. -/
def exampleBWeights : Fin 5 → ℝ :=
  ![54531152 / 10 ^ 8, 54532057 / 10 ^ 8, 54531221 / 10 ^ 8, 54531399 / 10 ^ 8, 54531776 / 10 ^ 8]

/-- Defining formula for `exampleBWeights`. -/
theorem exampleBWeights_def :
    exampleBWeights =
      ![54531152 / 10 ^ 8, 54532057 / 10 ^ 8, 54531221 / 10 ^ 8, 54531399 / 10 ^ 8,
        54531776 / 10 ^ 8] :=
  rfl

/-- Every weight in `exampleBWeights` is strictly positive. -/
theorem exampleBWeights_pos (i : Fin 5) : 0 < exampleBWeights i := by
  fin_cases i <;> simp only [exampleBWeights_def] <;> norm_num

/-- Normalized inverse weights `rNorm i = 5 * (exampleBWeights i)⁻¹ / ∑ j, (exampleBWeights j)⁻¹`
for the five-weight nearly degenerate numerical example. -/
def exampleBNormInvWeights : Fin 5 → ℝ :=
  normalizeInvWeights fun i ↦ (exampleBWeights i)⁻¹

/-- Unfolding theorem for `exampleBNormInvWeights`. -/
theorem exampleBNormInvWeights_def :
    exampleBNormInvWeights = normalizeInvWeights fun i ↦ (exampleBWeights i)⁻¹ :=
  rfl

/-- Within-cluster deviations `η_j = exampleBNormInvWeights j - 1` around the single-cluster
average inverse weight `1` in the five-weight nearly degenerate example. -/
def exampleBDeviations : Fin 5 → ℝ :=
  fun j ↦ exampleBNormInvWeights j - 1

/-- Unfolding theorem for `exampleBDeviations`. -/
theorem exampleBDeviations_def :
    exampleBDeviations = fun j ↦ exampleBNormInvWeights j - 1 :=
  rfl

/-- Every normalized inverse weight in `exampleBNormInvWeights` is strictly positive. -/
theorem exampleBNormInvWeights_pos (i : Fin 5) : 0 < exampleBNormInvWeights i :=
  normalizeInvWeights_pos (fun j ↦ inv_pos.2 (exampleBWeights_pos j)) i

/-- The sum of the five normalized inverse weights in `exampleBNormInvWeights` equals `5`. -/
theorem sum_exampleBNormInvWeights : ∑ i : Fin 5, exampleBNormInvWeights i = 5 := by
  rw [exampleBNormInvWeights_def]
  simpa using sum_normalizeInvWeights (fun j ↦ inv_pos.2 (exampleBWeights_pos j))

/-- The five within-cluster deviations in `exampleBDeviations` sum to `0`. -/
theorem sum_exampleBDeviations : ∑ j : Fin 5, exampleBDeviations j = 0 := by
  simp only [exampleBDeviations_def, Finset.sum_sub_distrib, sum_exampleBNormInvWeights,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  norm_num

/-- Every within-cluster deviation in `exampleBDeviations` has magnitude at most `10⁻⁵`. -/
theorem abs_exampleBDeviations_le (j : Fin 5) : |exampleBDeviations j| ≤ 1 / 10 ^ 5 := by
  have hval : ∀ i : Fin 5, exampleBNormInvWeights i =
      (5 : ℝ) * (exampleBWeights i)⁻¹ / ∑ k : Fin 5, (exampleBWeights k)⁻¹ :=
    fun _ ↦ rfl
  fin_cases j <;>
    simp only [exampleBDeviations_def, hval, Fin.sum_univ_five, exampleBWeights_def] <;>
    norm_num

/-- **Sign of the third-order cluster moment in the five-weight example**: the third-order
deviation moment `Y_{1;3} = ∑ j, (-η_{1;j})^3 / 3` is strictly positive because the largest
weight `0.54532057` produces the largest-magnitude negative deviation `η_{1;2} < 0`. -/
theorem clusterMomentY_three_exampleBDeviations_pos :
    0 < clusterMomentY exampleBDeviations 3 := by
  have hval : ∀ i : Fin 5, exampleBNormInvWeights i =
      (5 : ℝ) * (exampleBWeights i)⁻¹ / ∑ k : Fin 5, (exampleBWeights k)⁻¹ :=
    fun _ ↦ rfl
  rw [clusterMomentY_of_pos _ (by decide)]
  simp only [Fin.sum_univ_five, exampleBDeviations_def, hval, exampleBWeights_def]
  norm_num

/-- **Positivity of the third-order expansion term in the five-weight example**: for every
threshold `τ ∈ (0, 1)`, the third-order correction term in `groupedTildeCDFFourthOrder` is
strictly positive (refuting the negative sign printed on line 655). -/
theorem exampleB_thirdOrderTerm_pos {τ : ℝ} (hτ : τ ∈ Ioo 0 1) :
    0 < (∏ j : Fin 5, exampleBNormInvWeights j) *
      (clusterMomentY exampleBDeviations 3 *
        groupedTildeCDF τ (fun _ : Unit ↦ (1 : ℝ)) (fun _ : Unit ↦ 8)) := by
  have hprod : 0 < ∏ j : Fin 5, exampleBNormInvWeights j :=
    Finset.prod_pos fun j _ ↦ exampleBNormInvWeights_pos j
  have hcdf : 0 < groupedTildeCDF τ (fun _ : Unit ↦ (1 : ℝ)) (fun _ : Unit ↦ 8) :=
    groupedTildeCDF_pos (fun _ ↦ by decide) (fun _ ↦ zero_lt_one)
      (Function.injective_of_subsingleton _) ⟨hτ.1, hτ.2.le⟩
  exact mul_pos hprod (mul_pos clusterMomentY_three_exampleBDeviations_pos hcdf)

/-- **Quantitative fourth-order truncation bound for the five-weight example**: for independent
`(0, 1]`-uniform random variables `X`, the single-cluster fourth-order expansion approximates
`P(goodStat exampleBWeights X ≤ goodTau exampleBWeights exampleBPValues)` within `10⁻¹⁹`. -/
theorem exampleB_fourthOrder_error_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Fin 5 → Ω → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (TauCeti.Probability.uniformMeasure 0 1) P) :
    let τNorm := goodTau (fun i ↦ (exampleBNormInvWeights i)⁻¹) exampleBPValues
    ‖P.real {ω | goodStat exampleBWeights X ω ≤ goodTau exampleBWeights exampleBPValues} -
      (∏ j : Fin 5, exampleBNormInvWeights j) *
        groupedTildeCDFFourthOrder (κ := Unit) τNorm (fun _ ↦ (1 : ℝ)) (fun _ ↦ 5)
          (fun _ ↦ exampleBDeviations)‖ ≤
      1 / 10 ^ 19 := by
  intro τNorm
  let e : (Σ _ : Unit, Fin 5) ≃ Fin 5 :=
    { toFun := fun p ↦ p.2
      invFun := fun i ↦ ⟨(), i⟩
      left_inv := fun p ↦ by rcases p with ⟨⟨⟩, _⟩; rfl
      right_inv := fun _ ↦ rfl }
  have hc_pos : 0 < (5 : ℝ) / ∑ j : Fin 5, (exampleBWeights j)⁻¹ :=
    div_pos (by norm_num) (Finset.sum_pos (fun j _ ↦ inv_pos.2 (exampleBWeights_pos j))
      Finset.univ_nonempty)
  have hw_eq : ∀ i : Fin 5, (exampleBNormInvWeights i)⁻¹ =
      ((5 : ℝ) / ∑ j : Fin 5, (exampleBWeights j)⁻¹)⁻¹ * exampleBWeights i := by
    intro i
    simp only [exampleBNormInvWeights_def, normalizeInvWeights_apply, Fintype.card_fin,
      Nat.cast_ofNat, div_eq_mul_inv, mul_inv]
    rw [inv_inv, inv_inv]
    ring
  have hwt_fun : clusteredFlatWeights (fun _ : Unit ↦ (1 : ℝ)) (fun _ ↦ exampleBDeviations) =
      fun idx ↦ (exampleBNormInvWeights (e idx))⁻¹ := by
    ext ⟨_, j⟩
    simp [clusteredFlatWeights_apply, exampleBDeviations_def, e]
  have hstat : {ω | goodStat (clusteredFlatWeights (fun _ : Unit ↦ (1 : ℝ))
        (fun _ ↦ exampleBDeviations)) (fun idx ↦ X (e idx)) ω ≤ τNorm} =
      {ω | goodStat (fun i ↦ (exampleBNormInvWeights i)⁻¹) X ω ≤ τNorm} := by
    ext ω
    simp only [Set.mem_ofPred_eq, hwt_fun, goodStat_apply, e]
    rw [Fintype.prod_sigma, Fintype.prod_unique]
    rfl
  have hscale : P.real {ω | goodStat (fun i ↦ (exampleBNormInvWeights i)⁻¹) X ω ≤ τNorm} =
      P.real {ω | goodStat exampleBWeights X ω ≤ goodTau exampleBWeights exampleBPValues} := by
    have hfun : (fun i ↦ (exampleBNormInvWeights i)⁻¹) =
        fun i ↦ ((5 : ℝ) / ∑ j : Fin 5, (exampleBWeights j)⁻¹)⁻¹ * exampleBWeights i :=
      funext hw_eq
    have htau : τNorm =
        goodTau (fun i ↦ ((5 : ℝ) / ∑ j : Fin 5, (exampleBWeights j)⁻¹)⁻¹ * exampleBWeights i)
          exampleBPValues := by
      simp only [τNorm, hfun]
    rw [hfun, htau]
    exact measureReal_goodStat_le_goodTau_rpow hlaw (inv_pos.2 hc_pos)
      fun i ↦ (exampleBPValues_mem_Ioc i).1
  have hτ_mem : τNorm ∈ Ioc 0 1 := goodTau_mem_Ioc
    (fun i ↦ (inv_pos.2 (exampleBNormInvWeights_pos i)).le) exampleBPValues_mem_Ioc
  have hbound := norm_sub_measureReal_goodStat_fourthOrder_le
    (κ := Unit) (n := fun _ ↦ 5) (X := fun _ j ↦ X j) (r := fun _ ↦ (1 : ℝ))
    (η := fun _ ↦ exampleBDeviations) (τ := τNorm) (δ := 1 / 10 ^ 5) (δ₀ := 1 / 2)
    (fun _ ↦ by decide) (Function.injective_of_subsingleton _) (fun _ ↦ sum_exampleBDeviations)
    (by norm_num) (fun _ ↦ by norm_num) (by norm_num) (by norm_num)
    (fun _ j ↦ abs_exampleBDeviations_le j) (hindep.precomp e.injective) (fun _ j ↦ hlaw j) hτ_mem
  change ‖P.real {ω | goodStat (clusteredFlatWeights (fun _ : Unit ↦ (1 : ℝ))
        (fun _ ↦ exampleBDeviations)) (fun idx ↦ X (e idx)) ω ≤ τNorm} -
      (∏ k, ∏ j, (1 + exampleBDeviations j)) *
        groupedTildeCDFFourthOrder (κ := Unit) τNorm (fun _ ↦ (1 : ℝ)) (fun _ ↦ 5)
          (fun _ ↦ exampleBDeviations)‖ ≤
    (1 / 10 ^ 5 / (1 / 2)) ^ 5 * ∏ k : Unit, ((1 + 1 / 2) / (1 - 1 / 2)) ^ 5 at hbound
  have hprod1 : (∏ j, (1 + exampleBDeviations j)) = ∏ j, exampleBNormInvWeights j :=
    Finset.prod_congr rfl fun j _ ↦ by simp [exampleBDeviations_def]
  rw [hstat, hscale, Fintype.prod_unique, hprod1] at hbound
  refine hbound.trans ?_
  norm_num

end ExampleB

/-! ### Section 3: Term-by-Term Good/Unified Equivalence and Two-Cluster Example -/

section ExampleC

/-- **Term-by-term identity between the unclustered unified CDF and Good's formula**: when every
group has size `n k = 1` and `r k = (w k)⁻¹` with `w k > 0`, the `k`-th outer summand of
`(∏ l, r l) * groupedTildeCDF τ r (fun _ ↦ 1)` equals `goodPrefactor w k * τ ^ (1 / w k)`. -/
theorem groupedUnifiedCDF_summand_ones_eq_goodPrefactor_mul
    {ι : Type*} [Fintype ι] [DecidableEq ι] {w : ι → ℝ} (hw : ∀ k, 0 < w k)
    {τ : ℝ} (hτ : 0 < τ) (k : ι) :
    (∏ l, (w l)⁻¹) *
      (∑ gk ∈ Finset.range 1,
        (1 / ((w k)⁻¹) ^ (gk + 1)) * erlangSurvivalH ((w k)⁻¹ * (-Real.log τ)) gk *
          ∑ g ∈ (Finset.univ.erase k).piAntidiag (1 - 1 - gk),
            ∏ j ∈ Finset.univ.erase k, groupedAlpha (fun l ↦ (w l)⁻¹) (fun _ ↦ 1) (g j) j k) =
      goodPrefactor w k * τ ^ (1 / w k) := by
  have hwk : w k ≠ 0 := (hw k).ne'
  simp only [Finset.range_one, Finset.sum_singleton, tsub_self,
    Finset.piAntidiag_zero, Pi.zero_apply, groupedAlpha_zero]
  rw [zero_add, pow_one, one_div, inv_inv, ← one_div, erlangSurvivalH_zero_mul_rpow_eq hτ,
    ← Finset.mul_prod_erase Finset.univ (fun l ↦ (w l)⁻¹) (Finset.mem_univ k),
    goodPrefactor_eq_prod_inv_sub (fun l ↦ (hw l).ne') k]
  have hprod : (∏ x ∈ Finset.univ.erase k, (w x)⁻¹) *
      (∏ x ∈ Finset.univ.erase k, 1 / ((w x)⁻¹ - 1 / w k) ^ 1) =
      ∏ j ∈ Finset.univ.erase k, (w j)⁻¹ / ((w j)⁻¹ - (w k)⁻¹) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [pow_one, one_div, one_div, div_eq_mul_inv]
  calc
    (w k)⁻¹ * (∏ x ∈ Finset.univ.erase k, (w x)⁻¹) *
        (w k * τ ^ (1 / w k) * ∏ x ∈ Finset.univ.erase k, 1 / ((w x)⁻¹ - 1 / w k) ^ 1)
      = ((w k)⁻¹ * w k) *
          ((∏ x ∈ Finset.univ.erase k, (w x)⁻¹) *
            ∏ x ∈ Finset.univ.erase k, 1 / ((w x)⁻¹ - 1 / w k) ^ 1) * τ ^ (1 / w k) := by ring
    _ = 1 * (∏ j ∈ Finset.univ.erase k, (w j)⁻¹ / ((w j)⁻¹ - (w k)⁻¹)) * τ ^ (1 / w k) := by
          rw [inv_mul_cancel₀ hwk, hprod]
    _ = (∏ j ∈ Finset.univ.erase k, (w j)⁻¹ / ((w j)⁻¹ - (w k)⁻¹)) * τ ^ (1 / w k) := by ring

/-- The five distinct inverse weights `{0.6, 0.65, 1.2, 1.25, 1.3}` in the second numerical
example. -/
def exampleCInvWeights : Fin 5 → ℝ :=
  ![3 / 5, 13 / 20, 6 / 5, 5 / 4, 13 / 10]

/-- Defining formula for `exampleCInvWeights`. -/
theorem exampleCInvWeights_def :
    exampleCInvWeights = ![3 / 5, 13 / 20, 6 / 5, 5 / 4, 13 / 10] :=
  rfl

/-- Every inverse weight in `exampleCInvWeights` is strictly positive. -/
theorem exampleCInvWeights_pos (i : Fin 5) : 0 < exampleCInvWeights i := by
  fin_cases i <;> simp only [exampleCInvWeights_def] <;> norm_num

/-- The five corresponding weights `w_k = 1 / r_k` in the second numerical example. -/
def exampleCWeights : Fin 5 → ℝ :=
  fun i ↦ (exampleCInvWeights i)⁻¹

/-- Defining formula for `exampleCWeights`. -/
theorem exampleCWeights_def :
    exampleCWeights = fun i ↦ (exampleCInvWeights i)⁻¹ :=
  rfl

/-- Every weight in `exampleCWeights` is strictly positive. -/
theorem exampleCWeights_pos (i : Fin 5) : 0 < exampleCWeights i :=
  inv_pos.2 (exampleCInvWeights_pos i)

/-- **Exact term-by-term equality in the five-weight distinct example**: for every `k : Fin 5`,
the `k`-th summand of the unclustered unified CDF formula equals the `k`-th summand of Good's
formula (refuting the distinct intermediate summands printed on lines 679–680). -/
theorem exampleC_good_eq_groupedUnifiedCDF_summand (k : Fin 5) :
    let τG := goodTau exampleCWeights exampleBPValues
    (∏ l : Fin 5, exampleCInvWeights l) *
      (∑ gk ∈ Finset.range 1,
        (1 / (exampleCInvWeights k) ^ (gk + 1)) *
          erlangSurvivalH (exampleCInvWeights k * (-Real.log τG)) gk *
          ∑ g ∈ (Finset.univ.erase k).piAntidiag (1 - 1 - gk),
            ∏ j ∈ Finset.univ.erase k, groupedAlpha exampleCInvWeights (fun _ ↦ 1) (g j) j k) =
      goodPrefactor exampleCWeights k * τG ^ (1 / exampleCWeights k) := by
  intro τG
  have hτG : 0 < τG := goodTau_pos fun i ↦ (exampleBPValues_mem_Ioc i).1
  have hr : exampleCInvWeights = fun i ↦ (exampleCWeights i)⁻¹ := by
    ext i; simp [exampleCWeights_def]
  rw [hr]
  exact groupedUnifiedCDF_summand_ones_eq_goodPrefactor_mul exampleCWeights_pos hτG k

/-- Two-cluster centers `[0.625, 1.25]` for the second numerical example at radius `η = 0.1`. -/
def exampleCTwoCenters : Fin 2 → ℝ
  | ⟨0, _⟩ => 5 / 8
  | ⟨1, _⟩ => 5 / 4

/-- Two-cluster sizes `[2, 3]` for the second numerical example at radius `η = 0.1`. -/
def exampleCTwoSizes : Fin 2 → ℕ
  | ⟨0, _⟩ => 2
  | ⟨1, _⟩ => 3

/-- Within-cluster deviations `[-0.025, 0.025]` and `[-0.05, 0, 0.05]` for the two clusters in the
second numerical example at radius `η = 0.1`. -/
def exampleCTwoDeviations : ∀ k : Fin 2, Fin (exampleCTwoSizes k) → ℝ
  | ⟨0, _⟩, ⟨0, _⟩ => -1 / 40
  | ⟨0, _⟩, ⟨1, _⟩ => 1 / 40
  | ⟨1, _⟩, ⟨0, _⟩ => -1 / 20
  | ⟨1, _⟩, ⟨1, _⟩ => 0
  | ⟨1, _⟩, ⟨2, _⟩ => 1 / 20

private lemma exampleCTwoDeviations_rev_zero (j : Fin (exampleCTwoSizes 0)) :
    exampleCTwoDeviations 0 (Fin.revPerm j) = -exampleCTwoDeviations 0 j := by
  dsimp only [exampleCTwoSizes] at j
  rcases j with ⟨_ | _ | j, hj⟩
  · dsimp only [Fin.revPerm, Equiv.coe_fn_mk, Fin.rev]
    norm_num [exampleCTwoDeviations]
  · dsimp only [Fin.revPerm, Equiv.coe_fn_mk, Fin.rev]
    norm_num [exampleCTwoDeviations]
  · omega

private lemma exampleCTwoDeviations_rev_one (j : Fin (exampleCTwoSizes 1)) :
    exampleCTwoDeviations 1 (Fin.revPerm j) = -exampleCTwoDeviations 1 j := by
  dsimp only [exampleCTwoSizes] at j
  rcases j with ⟨_ | _ | _ | j, hj⟩
  · dsimp only [Fin.revPerm, Equiv.coe_fn_mk, Fin.rev]
    norm_num [exampleCTwoDeviations]
  · dsimp only [Fin.revPerm, Equiv.coe_fn_mk, Fin.rev]
    norm_num [exampleCTwoDeviations]
  · dsimp only [Fin.revPerm, Equiv.coe_fn_mk, Fin.rev]
    norm_num [exampleCTwoDeviations]
  · omega

/-- In the two-cluster representation of the second numerical example, the third-order expansion
terms vanish identically because both clusters are symmetric around their centers. -/
theorem exampleC_twoCluster_fourthOrder_eq (τ : ℝ) :
    groupedTildeCDFFourthOrder τ exampleCTwoCenters exampleCTwoSizes exampleCTwoDeviations =
      groupedTildeCDF τ exampleCTwoCenters exampleCTwoSizes +
        (∑ k : Fin 2, clusterMomentY (exampleCTwoDeviations k) 2 *
          groupedTildeCDF τ exampleCTwoCenters
            (Function.update exampleCTwoSizes k (exampleCTwoSizes k + 2))) +
        (∑ k : Fin 2,
          (clusterMomentY (exampleCTwoDeviations k) 4 +
            clusterMomentY (exampleCTwoDeviations k) 2 ^ 2 / 2) *
          groupedTildeCDF τ exampleCTwoCenters
            (Function.update exampleCTwoSizes k (exampleCTwoSizes k + 4))) +
        (1 / 2 : ℝ) * ∑ k : Fin 2, ∑ k' ∈ Finset.univ.erase k,
          clusterMomentY (exampleCTwoDeviations k) 2 *
            clusterMomentY (exampleCTwoDeviations k') 2 *
          groupedTildeCDF τ exampleCTwoCenters
            (Function.update (Function.update exampleCTwoSizes k (exampleCTwoSizes k + 2)) k'
              (exampleCTwoSizes k' + 2)) := by
  refine groupedTildeCDFFourthOrder_of_skew_zero τ exampleCTwoCenters exampleCTwoSizes fun k ↦ ?_
  rcases k with ⟨_ | _ | k, hk⟩
  · exact clusterMomentY_three_eq_zero_of_equiv_neg Fin.revPerm exampleCTwoDeviations_rev_zero
  · exact clusterMomentY_three_eq_zero_of_equiv_neg Fin.revPerm exampleCTwoDeviations_rev_one
  · omega

/-- **Quantitative fourth-order truncation bound for the two-cluster expansion**: for independent
`(0, 1]`-uniform random variables `X`, the two-cluster fourth-order expansion approximates
`P(goodStat exampleCWeights X ≤ goodTau exampleCWeights exampleBPValues)` within `3 / 500`. -/
theorem exampleC_twoCluster_fourthOrder_error_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Fin 5 → Ω → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (TauCeti.Probability.uniformMeasure 0 1) P) :
    let τC := goodTau exampleCWeights exampleBPValues
    ‖P.real {ω | goodStat exampleCWeights X ω ≤ τC} -
      (∏ k : Fin 2, ∏ j : Fin (exampleCTwoSizes k),
        (exampleCTwoCenters k + exampleCTwoDeviations k j)) *
        groupedTildeCDFFourthOrder τC exampleCTwoCenters exampleCTwoSizes exampleCTwoDeviations‖ ≤
      3 / 500 := by
  intro τC
  let e : (Σ k : Fin 2, Fin (exampleCTwoSizes k)) ≃ Fin 5 :=
    { toFun := fun p ↦ match p with
        | ⟨⟨0, _⟩, ⟨0, _⟩⟩ => 0
        | ⟨⟨0, _⟩, ⟨1, _⟩⟩ => 1
        | ⟨⟨1, _⟩, ⟨0, _⟩⟩ => 2
        | ⟨⟨1, _⟩, ⟨1, _⟩⟩ => 3
        | ⟨⟨1, _⟩, ⟨2, _⟩⟩ => 4
      invFun := fun i ↦ match i with
        | ⟨0, _⟩ => ⟨0, ⟨0, by decide⟩⟩
        | ⟨1, _⟩ => ⟨0, ⟨1, by decide⟩⟩
        | ⟨2, _⟩ => ⟨1, ⟨0, by decide⟩⟩
        | ⟨3, _⟩ => ⟨1, ⟨1, by decide⟩⟩
        | ⟨4, _⟩ => ⟨1, ⟨2, by decide⟩⟩
      left_inv := fun ⟨k, j⟩ ↦ by
        rcases k with ⟨_ | _ | k, hk⟩
        · dsimp only [exampleCTwoSizes] at j
          rcases j with ⟨_ | _ | j, hj⟩ <;> [rfl; rfl; omega]
        · dsimp only [exampleCTwoSizes] at j
          rcases j with ⟨_ | _ | _ | j, hj⟩ <;> [rfl; rfl; rfl; omega]
        · omega
      right_inv := fun i ↦ by
        rcases i with ⟨_ | _ | _ | _ | _ | i, hi⟩ <;> [rfl; rfl; rfl; rfl; rfl; omega] }
  have hn : ∀ k : Fin 2, 0 < exampleCTwoSizes k := fun k ↦ by
    rcases k with ⟨_ | _ | k, hk⟩
    · exact Nat.zero_lt_two
    · exact Nat.zero_lt_succ 2
    · omega
  have hinj : Function.Injective exampleCTwoCenters := fun a b hab ↦ by
    rcases a with ⟨_ | _ | a, ha⟩ <;> rcases b with ⟨_ | _ | b, hb⟩
    · rfl
    · norm_num [exampleCTwoCenters] at hab
    · omega
    · norm_num [exampleCTwoCenters] at hab
    · rfl
    · omega
    · omega
    · omega
    · omega
  have hsum : ∀ k : Fin 2, ∑ j : Fin (exampleCTwoSizes k), exampleCTwoDeviations k j = 0 := by
    intro k
    fin_cases k
    · exact (Fin.sum_univ_two (fun j : Fin (exampleCTwoSizes 0) ↦ exampleCTwoDeviations 0 j)).trans
        (by norm_num [exampleCTwoDeviations])
    · exact (Fin.sum_univ_three
        (fun j : Fin (exampleCTwoSizes 1) ↦ exampleCTwoDeviations 1 j)).trans
        (by norm_num [exampleCTwoDeviations])
  have hrδ₀ : ∀ k : Fin 2, (1 / 4 : ℝ) < exampleCTwoCenters k := fun k ↦ by
    rcases k with ⟨_ | _ | k, hk⟩
    · norm_num [exampleCTwoCenters]
    · norm_num [exampleCTwoCenters]
    · omega
  have hη : ∀ (k : Fin 2) (j : Fin (exampleCTwoSizes k)),
      |exampleCTwoDeviations k j| ≤ 1 / 20 := by
    intro k j
    rcases k with ⟨_ | _ | k, hk⟩
    · dsimp only [exampleCTwoSizes] at j
      rcases j with ⟨_ | _ | j, hj⟩
      · norm_num [exampleCTwoDeviations]
      · norm_num [exampleCTwoDeviations]
      · omega
    · dsimp only [exampleCTwoSizes] at j
      rcases j with ⟨_ | _ | _ | j, hj⟩
      · norm_num [exampleCTwoDeviations]
      · norm_num [exampleCTwoDeviations]
      · norm_num [exampleCTwoDeviations]
      · omega
    · omega
  have hwt_fun : clusteredFlatWeights exampleCTwoCenters exampleCTwoDeviations =
      fun idx ↦ exampleCWeights (e idx) := by
    ext ⟨k, j⟩
    rcases k with ⟨_ | _ | k, hk⟩
    · dsimp only [exampleCTwoSizes] at j
      rcases j with ⟨_ | _ | j, hj⟩
      · norm_num [clusteredFlatWeights_apply, exampleCTwoCenters, exampleCTwoDeviations,
          exampleCWeights_def, exampleCInvWeights_def, e]
      · norm_num [clusteredFlatWeights_apply, exampleCTwoCenters, exampleCTwoDeviations,
          exampleCWeights_def, exampleCInvWeights_def, e]
      · omega
    · dsimp only [exampleCTwoSizes] at j
      rcases j with ⟨_ | _ | _ | j, hj⟩
      · norm_num [clusteredFlatWeights_apply, exampleCTwoCenters, exampleCTwoDeviations,
          exampleCWeights_def, exampleCInvWeights_def, e]
      · norm_num [clusteredFlatWeights_apply, exampleCTwoCenters, exampleCTwoDeviations,
          exampleCWeights_def, exampleCInvWeights_def, e]
      · norm_num [clusteredFlatWeights_apply, exampleCTwoCenters, exampleCTwoDeviations,
          exampleCWeights_def, exampleCInvWeights_def, e]
      · omega
    · omega
  have hstat : {ω | goodStat (clusteredFlatWeights exampleCTwoCenters exampleCTwoDeviations)
        (fun idx ↦ X (e idx)) ω ≤ τC} =
      {ω | goodStat exampleCWeights X ω ≤ τC} := by
    ext ω
    simp only [Set.mem_ofPred_eq, hwt_fun, goodStat_apply]
    rw [e.prod_comp fun i ↦ X i ω ^ exampleCWeights i]
  have hτ_mem : τC ∈ Ioc 0 1 := goodTau_mem_Ioc
    (fun i ↦ (exampleCWeights_pos i).le) exampleBPValues_mem_Ioc
  have hbound := norm_sub_measureReal_goodStat_fourthOrder_le
    (n := exampleCTwoSizes) (X := fun k j ↦ X (e ⟨k, j⟩))
    (r := exampleCTwoCenters) (η := exampleCTwoDeviations)
    (τ := τC) (δ := 1 / 20) (δ₀ := 1 / 4)
    hn hinj hsum (by norm_num) hrδ₀ (by norm_num) (by norm_num) hη
    (hindep.precomp e.injective) (fun k j ↦ hlaw (e ⟨k, j⟩)) hτ_mem
  rw [hstat] at hbound
  refine hbound.trans ?_
  rw [Fin.prod_univ_two]
  norm_num [exampleCTwoCenters, exampleCTwoSizes]

end ExampleC

end Papers.arxiv_1011_6627

end
