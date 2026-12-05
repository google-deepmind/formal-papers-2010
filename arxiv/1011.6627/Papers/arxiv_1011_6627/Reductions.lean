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

public import Papers.arxiv_1011_6627.DensityFourier

import Mathlib.Probability.CDF
import TauCeti.Probability.Distributions.Hypoexponential.Cdf

/-!
# Fisher and Good Reductions, Weight-Scale Invariance, and Four-Cluster Expansion

This module proves the exact reductions of `groupedUnifiedCDF` and `groupedStat` to Fisher's
single-group formula and Good's distinct-weight formula, establishes weight-scale invariance at both
the analytical (`groupedUnifiedCDF`) and probabilistic (`groupedStat` / `goodStat`) levels,
verifies the `0⁺` boundary limit `F(τ) → 0`, and writes out the explicit four-cluster expansion.

## Main declarations

* `groupedUnifiedCDF_of_unique`, `groupedUnifiedCDF_fisher_eq_erlangSurvivalH`,
  `groupedUnifiedCDF_fisher_eq`: collapse of `groupedUnifiedCDF` for a single group to Fisher's
  combined P-value formula, independent of the common positive weight.
* `groupedUnifiedCDF_good_eq_prod_inv_sub`, `groupedUnifiedCDF_good_eq`: specialization of
  `groupedUnifiedCDF` for singleton groups to Good's partial-fraction formula.
* `groupedUnifiedCDF_rpow_div_const`, `tendsto_groupedUnifiedCDF_nhdsGT_zero`: weight-scale
  invariance of `groupedUnifiedCDF` and its right-hand limit `0` at `τ = 0⁺`.
* `measureReal_groupedStat_fisher_eq`, `measureReal_groupedStat_good_eq`,
  `measureReal_groupedStat_rpow_const`, `measureReal_goodStat_le_goodTau_rpow`: law-level
  Fisher reduction, Good reduction, and weight-scale invariance for `groupedStat` and `goodStat`.
* `groupedTildeCDF_fin4_eq`: explicit four-cluster (`m = 4`) multi-index expansion of
  `groupedTildeCDF`.

## Source correspondence

Formalizes the limiting-case reductions in Section 4 (Eqs. (18), (19), (20), and boundary
`F(τ = 0) = 0`), weight-scale invariance in Section 5 (lines 419–423), and Eq. (33) in Section 6
(lines 585–618) of Gelio Alves and Yi-Kuo Yu (`arXiv:1011.6627v1`, `Stat_corr_arXiv.tex`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal Finset

namespace Papers.arxiv_1011_6627

/-! ### Section 1: Fisher and Good Reductions and Weight-Scale Invariance -/

section FisherGoodAndScale

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- For a single group (`[Unique κ]`) of positive size `0 < n default`, `groupedUnifiedCDF τ r n`
collapses to the single Erlang survival term
`erlangSurvivalH (r default * (-log τ)) (n default - 1)`. -/
theorem groupedUnifiedCDF_of_unique [Unique κ] (τ : ℝ) (r : κ → ℝ) {n : κ → ℕ}
    (hn : 0 < n default) :
    groupedUnifiedCDF τ r n = erlangSurvivalH (r default * (-Real.log τ)) (n default - 1) := by
  rw [groupedUnifiedCDF_def, Fintype.sum_unique]
  have herase : (Finset.univ : Finset κ).erase default = ∅ := by
    ext k; simp [Unique.eq_default k]
  rw [herase, Finset.sum_eq_single (n default - 1)]
  · rw [Nat.sub_self, Finset.piAntidiag_empty_zero, Finset.sum_singleton, Finset.prod_empty,
      one_mul]
  · intro gk hgk hne
    have hsub_ne : n default - 1 - gk ≠ 0 := by have := Finset.mem_range.1 hgk; omega
    rw [Finset.piAntidiag_empty_of_ne_zero hsub_ne, Finset.sum_empty]
  · intro hmem
    exact absurd (Finset.mem_range.2 (Nat.sub_lt hn zero_lt_one)) hmem

/-- **Fisher Erlang reduction**: for a single group (`[Unique κ]`) of positive size `0 < n default`
with common weight `w` (`r = fun _ ↦ w⁻¹`), `groupedUnifiedCDF (τ_F ^ w) r n` equals
`erlangSurvivalH (w⁻¹ * (-log (τ_F ^ w))) (n default - 1)`. -/
theorem groupedUnifiedCDF_fisher_eq_erlangSurvivalH [Unique κ] {n : κ → ℕ}
    (hn : 0 < n default) (w τ_F : ℝ) :
    groupedUnifiedCDF (τ_F ^ w) (fun _ : κ ↦ w⁻¹) n =
      erlangSurvivalH (w⁻¹ * (-Real.log (τ_F ^ w))) (n default - 1) :=
  groupedUnifiedCDF_of_unique (τ_F ^ w) (fun _ : κ ↦ w⁻¹) hn

/-- **Fisher closed-form reduction**: for `[Unique κ]`, `0 < n default`, `0 < w`, and
`τ_F ∈ (0, 1]`, `groupedUnifiedCDF (τ_F ^ w) (fun _ ↦ w⁻¹) n` reduces to Fisher's combined P-value
`τ_F * ∑ l < n default, (log (1 / τ_F)) ^ l / l!`, independent of the positive weight `w`. -/
theorem groupedUnifiedCDF_fisher_eq [Unique κ] {n : κ → ℕ} {w τ_F : ℝ}
    (hn : 0 < n default) (hw : 0 < w) (hτ : τ_F ∈ Ioc 0 1) :
    groupedUnifiedCDF (τ_F ^ w) (fun _ : κ ↦ w⁻¹) n =
      τ_F * ∑ l ∈ Finset.range (n default), (Real.log (1 / τ_F)) ^ l / (l.factorial : ℝ) := by
  rw [groupedUnifiedCDF_fisher_eq_erlangSurvivalH hn w τ_F, Real.log_rpow hτ.1]
  have hw_cancel : w⁻¹ * -(w * Real.log τ_F) = -Real.log τ_F := by field_simp [hw.ne']
  rw [hw_cancel, erlangSurvivalH_def, neg_neg, Real.exp_log hτ.1, Nat.sub_add_cancel hn,
    one_div, Real.log_inv]

/-- **Good reciprocal-rate reduction**: when every group is a singleton (`n = fun _ ↦ 1`) and
`τ_G ∈ (0, 1]`, `groupedUnifiedCDF τ_G (fun l ↦ (w l)⁻¹) (fun _ ↦ 1)` reduces to
`∑ l, (∏ k ≠ l, (w k)⁻¹ / ((w k)⁻¹ - (w l)⁻¹)) * τ_G ^ (1 / w l)`. -/
theorem groupedUnifiedCDF_good_eq_prod_inv_sub {τ_G : ℝ} (w : κ → ℝ) (hτ : τ_G ∈ Ioc 0 1) :
    groupedUnifiedCDF τ_G (fun l ↦ (w l)⁻¹) (fun _ ↦ 1) =
      ∑ l, (∏ k ∈ Finset.univ.erase l, (w k)⁻¹ / ((w k)⁻¹ - (w l)⁻¹)) * τ_G ^ (1 / w l) := by
  rw [groupedUnifiedCDF_def]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp only [Finset.range_one, Finset.sum_singleton, Nat.sub_self, Finset.piAntidiag_zero,
    Pi.zero_apply, add_zero, Nat.factorial_zero, Nat.cast_one, div_self one_ne_zero,
    one_mul, pow_zero, pow_one, erlangSurvivalH_zero]
  rw [Real.rpow_def_of_pos hτ.1]
  congr 2; ring

/-- **Good closed-form reduction**: when every group is a singleton (`n = fun _ ↦ 1`), all weights
`w l` are positive, and `τ_G ∈ (0, 1]`, `groupedUnifiedCDF τ_G (fun l ↦ (w l)⁻¹) (fun _ ↦ 1)`
equals Good's formula `∑ l, goodPrefactor w l * τ_G ^ (1 / w l)`. -/
theorem groupedUnifiedCDF_good_eq {w : κ → ℝ} {τ_G : ℝ} (hw : ∀ l, 0 < w l)
    (hτ : τ_G ∈ Ioc 0 1) :
    groupedUnifiedCDF τ_G (fun l ↦ (w l)⁻¹) (fun _ ↦ 1) =
      ∑ l, goodPrefactor w l * τ_G ^ (1 / w l) := by
  rw [groupedUnifiedCDF_good_eq_prod_inv_sub w hτ]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [goodPrefactor_eq_prod_inv_sub fun k ↦ (hw k).ne']

/-- **Weight-scale invariance of `groupedUnifiedCDF`**: rescaling all inverse weights by `1 / c`
(equivalently, multiplying all weights `w k` by `c > 0`, which raises the threshold `τ ∈ (0, 1]`
to `τ ^ c`) leaves `groupedUnifiedCDF` unchanged. -/
theorem groupedUnifiedCDF_rpow_div_const {τ c : ℝ} (hc : 0 < c) (hτ : τ ∈ Ioc 0 1)
    (r : κ → ℝ) (n : κ → ℕ) :
    groupedUnifiedCDF (τ ^ c) (fun k ↦ r k / c) n = groupedUnifiedCDF τ r n := by
  rw [groupedUnifiedCDF_def, groupedUnifiedCDF_def]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun gk _ ↦
    Finset.sum_congr rfl fun g _ ↦ ?_
  have hlog : r k / c * -Real.log (τ ^ c) = r k * -Real.log τ := by
    rw [Real.log_rpow hτ.1]; field_simp [hc.ne']
  rw [hlog]; congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hc_pow : c ^ (n j + g j) ≠ 0 := pow_ne_zero _ hc.ne'
  have hneg_div : -(r k / c) = (-r k) / c := by ring
  have hnum : (-(r k / c)) ^ g j * (r j / c) ^ n j =
      ((-r k) ^ g j * r j ^ n j) / c ^ (n j + g j) := by
    rw [hneg_div, div_pow, div_pow, div_mul_div_comm, ← pow_add, add_comm (g j) (n j)]
  have hden : (r j / c - r k / c) ^ (n j + g j) =
      (r j - r k) ^ (n j + g j) / c ^ (n j + g j) := by
    rw [← sub_div, div_pow]
  rw [hnum, hden, mul_div_assoc, div_div_div_cancel_right₀ hc_pow, ← mul_div_assoc]

/-- Right-hand boundary limit `groupedUnifiedCDF τ r n → 0` as `τ → 0⁺`. -/
theorem tendsto_groupedUnifiedCDF_nhdsGT_zero [Nonempty κ] {r : κ → ℝ} {n : κ → ℕ}
    (hn : ∀ k, 0 < n k) (hr : ∀ k, 0 < r k) (hinj : Function.Injective r) :
    Tendsto (fun τ ↦ groupedUnifiedCDF τ r n) (𝓝[>] 0) (𝓝 0) := by
  let k₀ : κ := Classical.arbitrary κ
  let _ : Nonempty (Σ l : κ, Fin (n l)) := ⟨⟨k₀, ⟨0, hn k₀⟩⟩⟩
  have hlim : Tendsto (fun τ ↦ 1 - cdf (TauCeti.Probability.hypoexponentialMeasure
      (groupedInvWeights n r)) (-Real.log τ)) (𝓝[>] 0) (𝓝 0) := by
    have hlog : Tendsto (fun τ ↦ -Real.log τ) (𝓝[>] 0) atTop :=
      tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
    have hcdf := (ProbabilityTheory.tendsto_cdf_atTop
      (TauCeti.Probability.hypoexponentialMeasure (groupedInvWeights n r))).comp hlog
    simpa only [Function.comp_apply, sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub hcdf
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with τ hτ
  exact one_sub_cdf_hypoexponentialMeasure_groupedInvWeights_eq_groupedUnifiedCDF hn hr hinj
    ⟨hτ.1, hτ.2.le⟩

end FisherGoodAndScale

/-! ### Section 2: Law-Level Fisher, Good, and Scale-Invariance Reductions -/

section LawLevelReductions

private lemma ae_all_mem_Ioc_grouped {κ Ω : Type*} [Finite κ] {n : κ → ℕ}
    [MeasurableSpace Ω] {P : Measure Ω} {X : ∀ k, Fin (n k) → Ω → ℝ}
    (hlaw : ∀ k j, HasLaw (X k j) (TauCeti.Probability.uniformMeasure 0 1) P) :
    ∀ᵐ ω ∂P, ∀ k j, X k j ω ∈ Ioc 0 1 :=
  eventually_all.2 fun k ↦ eventually_all.2 fun j ↦
    ((hlaw k j).ae_iff measurableSet_Ioc.mem).2 TauCeti.Probability.ae_mem_Ioc_uniformMeasure

/-- **Law-level Fisher reduction**: for a single group (`[Unique κ]`) of positive size `n default`
with common positive weight `w default`, `P(groupedStat w X ≤ τ_F ^ w default)` equals Fisher's
combined P-value `P(fisherStat (X default) ≤ τ_F)`. -/
theorem measureReal_groupedStat_fisher_eq {κ Ω : Type*} [Fintype κ] [Unique κ]
    [MeasurableSpace Ω] {P : Measure Ω} {n : κ → ℕ} {X : ∀ k, Fin (n k) → Ω → ℝ} {w : κ → ℝ}
    {τ_F : ℝ} (hw : 0 < w default) (hτ : 0 < τ_F)
    (hlaw : ∀ k j, HasLaw (X k j) (TauCeti.Probability.uniformMeasure 0 1) P) :
    P.real {ω | groupedStat w X ω ≤ τ_F ^ w default} =
      P.real {ω | fisherStat (X default) ω ≤ τ_F} := by
  have hae : ({ω | groupedStat w X ω ≤ τ_F ^ w default} : Set Ω) =ᵐ[P]
      {ω | fisherStat (X default) ω ≤ τ_F} := by
    filter_upwards [ae_all_mem_Ioc_grouped hlaw] with ω hω
    have hfish_nn : 0 ≤ fisherStat (X default) ω := by
      rw [fisherStat_apply]
      exact Finset.prod_nonneg fun j _ ↦ (hω default j).1.le
    rw [groupedStat_of_unique, Real.rpow_le_rpow_iff hfish_nn hτ.le hw]
  exact measureReal_congr hae

/-- **Law-level Good reduction**: when every group is a singleton (`n = fun _ ↦ 1`),
`P(groupedStat w X ≤ τ_G)` coincides with Good's combined P-value
`P(goodStat w (fun k ↦ X k 0) ≤ τ_G)`. -/
theorem measureReal_groupedStat_good_eq {κ Ω : Type*} [Fintype κ] [MeasurableSpace Ω]
    {P : Measure Ω} (w : κ → ℝ) (X : κ → Fin 1 → Ω → ℝ) (τ_G : ℝ) :
    P.real {ω | groupedStat (n := fun _ ↦ 1) w X ω ≤ τ_G} =
      P.real {ω | goodStat w (fun k ↦ X k 0) ω ≤ τ_G} := by
  simp only [groupedStat_ones_card]

private lemma finset_prod_rpow_of_pos_scale {α : Type*} (s : Finset α) {f : α → ℝ}
    (hf : ∀ a ∈ s, 0 ≤ f a) (c : ℝ) :
    (∏ a ∈ s, f a) ^ c = ∏ a ∈ s, f a ^ c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)),
      ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)]

/-- **Law-level weight-scale invariance for `groupedStat`**: multiplying all group weights `w` by
`c > 0` and raising the threshold `τ > 0` to `τ ^ c` leaves `P(groupedStat w X ≤ τ)` unchanged. -/
theorem measureReal_groupedStat_rpow_const {κ Ω : Type*} [Fintype κ] [MeasurableSpace Ω]
    {P : Measure Ω} {n : κ → ℕ} {X : ∀ k, Fin (n k) → Ω → ℝ} {w : κ → ℝ} {c τ : ℝ}
    (hlaw : ∀ k j, HasLaw (X k j) (TauCeti.Probability.uniformMeasure 0 1) P)
    (hc : 0 < c) (hτ : 0 < τ) :
    P.real {ω | groupedStat (fun k ↦ c * w k) X ω ≤ τ ^ c} =
      P.real {ω | groupedStat w X ω ≤ τ} := by
  have hae : ({ω | groupedStat (fun k ↦ c * w k) X ω ≤ τ ^ c} : Set Ω) =ᵐ[P]
      {ω | groupedStat w X ω ≤ τ} := by
    filter_upwards [ae_all_mem_Ioc_grouped hlaw] with ω hω
    have hpow_pos : ∀ k, 0 < (∏ j, X k j ω) ^ w k := fun k ↦
      Real.rpow_pos_of_pos (Finset.prod_pos fun j _ ↦ (hω k j).1) (w k)
    have hstat_eq : groupedStat (fun k ↦ c * w k) X ω = (groupedStat w X ω) ^ c := by
      rw [groupedStat_apply, groupedStat_apply,
        finset_prod_rpow_of_pos_scale Finset.univ (fun k _ ↦ (hpow_pos k).le) c]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      have hk_pos : 0 < ∏ j, X k j ω := Finset.prod_pos fun j _ ↦ (hω k j).1
      rw [← Real.rpow_mul hk_pos.le, mul_comm (w k) c]
    have hstat_nn : 0 ≤ groupedStat w X ω := by
      rw [groupedStat_apply]
      exact Finset.prod_nonneg fun k _ ↦ (hpow_pos k).le
    rw [hstat_eq, Real.rpow_le_rpow_iff hstat_nn hτ.le hc]
  exact measureReal_congr hae

/-- **Law-level weight-scale invariance for `goodStat`**: multiplying all weights `w` by a
positive constant `c > 0` preserves `P(goodStat w X ≤ goodTau w p)`. -/
theorem measureReal_goodStat_le_goodTau_rpow {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {P : Measure Ω} {X : ι → Ω → ℝ} {w p : ι → ℝ} {c : ℝ}
    (hlaw : ∀ i, HasLaw (X i) (TauCeti.Probability.uniformMeasure 0 1) P)
    (hc : 0 < c) (hp : ∀ i, 0 < p i) :
    P.real {ω | goodStat (fun i ↦ c * w i) X ω ≤ goodTau (fun i ↦ c * w i) p} =
      P.real {ω | goodStat w X ω ≤ goodTau w p} := by
  have hae_pos : ∀ᵐ ω ∂P, ∀ i, X i ω ∈ Ioc 0 1 :=
    eventually_all.2 fun i ↦
      ((hlaw i).ae_iff measurableSet_Ioc.mem).2 TauCeti.Probability.ae_mem_Ioc_uniformMeasure
  have htau_eq : goodTau (fun i ↦ c * w i) p = (goodTau w p) ^ c := by
    rw [goodTau_def, goodTau_def,
      finset_prod_rpow_of_pos_scale Finset.univ
        (fun i _ ↦ Real.rpow_nonneg (hp i).le (w i)) c]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Real.rpow_mul (hp i).le, mul_comm (w i) c]
  have htau_pos : 0 < goodTau w p := goodTau_pos hp
  have hae : ({ω | goodStat (fun i ↦ c * w i) X ω ≤ goodTau (fun i ↦ c * w i) p} : Set Ω) =ᵐ[P]
      {ω | goodStat w X ω ≤ goodTau w p} := by
    filter_upwards [hae_pos] with ω hω
    have hpow_pos : ∀ i, 0 < X i ω ^ w i := fun i ↦ Real.rpow_pos_of_pos (hω i).1 (w i)
    have hstat_eq : goodStat (fun i ↦ c * w i) X ω = (goodStat w X ω) ^ c := by
      rw [goodStat_apply, goodStat_apply,
        finset_prod_rpow_of_pos_scale Finset.univ (fun i _ ↦ (hpow_pos i).le) c]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [← Real.rpow_mul (hω i).1.le, mul_comm (w i) c]
    have hstat_nn : 0 ≤ goodStat w X ω := by
      rw [goodStat_apply]
      exact Finset.prod_nonneg fun i _ ↦ (hpow_pos i).le
    rw [hstat_eq, htau_eq, Real.rpow_le_rpow_iff hstat_nn htau_pos.le hc]
  exact measureReal_congr hae

end LawLevelReductions

/-! ### Section 3: Explicit Four-Cluster Expansion (Example (a)) -/

section FourClusterExample

private lemma sum_piAntidiag_singleton {κ : Type*} [DecidableEq κ] (c : κ) (M : ℕ)
    (f : ℕ → ℝ) :
    ∑ g ∈ ({c} : Finset κ).piAntidiag M, f (g c) = f M := by
  have hcons : ({c} : Finset κ) = Finset.cons c ∅ (Finset.notMem_empty c) := rfl
  rw [hcons, Finset.piAntidiag_cons, Finset.sum_disjiUnion,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_eq_single M]
  · simp [addRightEmbedding]
  · intro i hi hne
    have hsub : M - i ≠ 0 := by have := Finset.mem_range.1 hi; omega
    simp [Finset.piAntidiag_empty_of_ne_zero hsub]
  · intro hmem; exact absurd (Finset.mem_range.2 (Nat.lt_succ_self M)) hmem

private lemma sum_piAntidiag_triple {κ : Type*} [DecidableEq κ] {a b c : κ}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (M : ℕ) (f : κ → ℕ → ℝ) :
    ∑ g ∈ ({a, b, c} : Finset κ).piAntidiag M, (∏ j ∈ ({a, b, c} : Finset κ), f j (g j)) =
      ∑ ga ∈ Finset.range (M + 1), f a ga *
        ∑ gb ∈ Finset.range (M - ga + 1), f b gb * f c (M - ga - gb) := by
  have ha_not : a ∉ ({b, c} : Finset κ) := by simp [hab, hac]
  have hb_not : b ∉ ({c} : Finset κ) := by simp [hbc]
  have h1 : ({a, b, c} : Finset κ) = Finset.cons a {b, c} ha_not := by ext x; simp
  have h2 : ({b, c} : Finset κ) = Finset.cons b {c} hb_not := by ext x; simp
  rw [h1, Finset.piAntidiag_cons, Finset.sum_disjiUnion,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun ga _ ↦ ?_
  dsimp only
  rw [Finset.sum_map]
  have hstep1 : (∑ g ∈ ({b, c} : Finset κ).piAntidiag (M - ga),
      ∏ j ∈ Finset.cons a {b, c} ha_not,
        f j ((addRightEmbedding (fun t : κ ↦ if t = a then ga else 0)) g j)) =
      f a ga * ∑ g ∈ ({b, c} : Finset κ).piAntidiag (M - ga),
        ∏ j ∈ ({b, c} : Finset κ), f j (g j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun g hg ↦ ?_
    have hga0 : g a = 0 := by
      by_contra hne; exact ha_not ((Finset.mem_piAntidiag.1 hg).2 a hne)
    rw [Finset.prod_cons]
    simp only [addRightEmbedding, Function.Embedding.coeFn_mk, Pi.add_apply, ite_true, hga0,
      zero_add]
    congr 1
    exact Finset.prod_congr rfl fun j hj ↦ by simp [show j ≠ a from fun h ↦ ha_not (h ▸ hj)]
  rw [hstep1]
  congr 1
  rw [h2, Finset.piAntidiag_cons, Finset.sum_disjiUnion,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun gb _ ↦ ?_
  dsimp only
  rw [Finset.sum_map]
  have hstep2 : (∑ g ∈ ({c} : Finset κ).piAntidiag (M - ga - gb),
      ∏ j ∈ Finset.cons b {c} hb_not,
        f j ((addRightEmbedding (fun t : κ ↦ if t = b then gb else 0)) g j)) =
      f b gb * ∑ g ∈ ({c} : Finset κ).piAntidiag (M - ga - gb), f c (g c) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun g hg ↦ ?_
    have hgb0 : g b = 0 := by
      by_contra hne; exact hb_not ((Finset.mem_piAntidiag.1 hg).2 b hne)
    rw [Finset.prod_cons, Finset.prod_singleton]
    simp [addRightEmbedding, hgb0, hbc.symm]
  rw [hstep2, sum_piAntidiag_singleton]

/-- **Four-cluster explicit expansion**: for `m = 4` (`κ = Fin 4`), `groupedTildeCDF τ r n` expands
into the explicit four-branch nested finite sum over three independent multi-index coordinates in
terms of `erlangSurvivalH` and `groupedAlpha`. -/
theorem groupedTildeCDF_fin4_eq (τ : ℝ) (r : Fin 4 → ℝ) (n : Fin 4 → ℕ) :
    groupedTildeCDF τ r n =
      (∑ g0 ∈ Finset.range (n 0),
        erlangSurvivalH (r 0 * (-Real.log τ)) g0 / r 0 ^ (g0 + 1) *
          ∑ g1 ∈ Finset.range (n 0 - 1 - g0 + 1), groupedAlpha r n g1 1 0 *
            ∑ g2 ∈ Finset.range (n 0 - 1 - g0 - g1 + 1),
              groupedAlpha r n g2 2 0 * groupedAlpha r n (n 0 - 1 - g0 - g1 - g2) 3 0) +
      (∑ g1 ∈ Finset.range (n 1),
        erlangSurvivalH (r 1 * (-Real.log τ)) g1 / r 1 ^ (g1 + 1) *
          ∑ g0 ∈ Finset.range (n 1 - 1 - g1 + 1), groupedAlpha r n g0 0 1 *
            ∑ g2 ∈ Finset.range (n 1 - 1 - g1 - g0 + 1),
              groupedAlpha r n g2 2 1 * groupedAlpha r n (n 1 - 1 - g1 - g0 - g2) 3 1) +
      (∑ g2 ∈ Finset.range (n 2),
        erlangSurvivalH (r 2 * (-Real.log τ)) g2 / r 2 ^ (g2 + 1) *
          ∑ g0 ∈ Finset.range (n 2 - 1 - g2 + 1), groupedAlpha r n g0 0 2 *
            ∑ g1 ∈ Finset.range (n 2 - 1 - g2 - g0 + 1),
              groupedAlpha r n g1 1 2 * groupedAlpha r n (n 2 - 1 - g2 - g0 - g1) 3 2) +
      (∑ g3 ∈ Finset.range (n 3),
        erlangSurvivalH (r 3 * (-Real.log τ)) g3 / r 3 ^ (g3 + 1) *
          ∑ g0 ∈ Finset.range (n 3 - 1 - g3 + 1), groupedAlpha r n g0 0 3 *
            ∑ g1 ∈ Finset.range (n 3 - 1 - g3 - g0 + 1),
              groupedAlpha r n g1 1 3 * groupedAlpha r n (n 3 - 1 - g3 - g0 - g1) 2 3) := by
  have he0 : (Finset.univ : Finset (Fin 4)).erase 0 = {1, 2, 3} := by decide
  have he1 : (Finset.univ : Finset (Fin 4)).erase 1 = {0, 2, 3} := by decide
  have he2 : (Finset.univ : Finset (Fin 4)).erase 2 = {0, 1, 3} := by decide
  have he3 : (Finset.univ : Finset (Fin 4)).erase 3 = {0, 1, 2} := by decide
  rw [groupedTildeCDF_def, Fin.sum_univ_four, he0, he1, he2, he3]
  have hb (k a b c : Fin 4) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
      (∑ gk ∈ Finset.range (n k),
        (1 / r k ^ (gk + 1)) * erlangSurvivalH (r k * -Real.log τ) gk *
          ∑ g ∈ ({a, b, c} : Finset (Fin 4)).piAntidiag (n k - 1 - gk),
            ∏ j ∈ ({a, b, c} : Finset (Fin 4)), groupedAlpha r n (g j) j k) =
      ∑ gk ∈ Finset.range (n k),
        erlangSurvivalH (r k * -Real.log τ) gk / r k ^ (gk + 1) *
          ∑ ga ∈ Finset.range (n k - 1 - gk + 1), groupedAlpha r n ga a k *
            ∑ gb ∈ Finset.range (n k - 1 - gk - ga + 1),
              groupedAlpha r n gb b k * groupedAlpha r n (n k - 1 - gk - ga - gb) c k := by
    refine Finset.sum_congr rfl fun gk _ ↦ ?_
    rw [sum_piAntidiag_triple hab hac hbc (n k - 1 - gk) (fun j m ↦ groupedAlpha r n m j k)]
    ring
  rw [hb 0 1 2 3 (by decide) (by decide) (by decide),
    hb 1 0 2 3 (by decide) (by decide) (by decide),
    hb 2 0 1 3 (by decide) (by decide) (by decide),
    hb 3 0 1 2 (by decide) (by decide) (by decide)]

end FourClusterExample

end Papers.arxiv_1011_6627

end
