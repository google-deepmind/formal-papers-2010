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

public import Papers.arxiv_1011_6627.GroupedStat
public import TauCeti.Probability.Distributions.Hypoexponential.PartialFractions

import TauCeti.Probability.Distributions.Hypoexponential.Cdf
import TauCeti.Probability.Distributions.Hypoexponential.Positivity

/-!
# Partial-Fraction Definitions and Exact Unified CDF for Grouped P-Values

This module introduces the partial-fraction factor `groupedAlpha`, multi-index antidiagonal
decomposition identities, the normalized and unnormalized grouped densities and cumulative
distribution functions (`groupedTildePDF`, `groupedPDF`, `groupedUnifiedCDF`, `groupedTildeCDF`),
and the main exact combined P-value theorem identifying `P(groupedStat w X ≤ τ)` with
`groupedUnifiedCDF`.

## Main declarations

* `groupedAlpha`, `groupedAlpha_def`, `groupedAlpha_zero`, `groupedAlpha_eq_choose`: residue
  partial-fraction factor `choose (n j - 1 + g) g * (-1) ^ g / (r j - r k) ^ (n j + g)`.
* `mem_piAntidiag_univ_iff`, `mem_piAntidiag_erase_iff`, `sum_piAntidiag_eq_sum_range_erase`,
  `sum_piAntidiag_univ_eq_sum_range_erase`, `sum_piAntidiag_univ_sub_one_eq_sum_range`:
  multi-index summation decompositions over `Finset.piAntidiag`.
* `groupedTildePDF`, `groupedPDF`, `groupedUnifiedCDF`, `groupedTildeCDF`: exact partial-fraction
  densities and CDFs for grouped weighted P-values.
* `groupedUnifiedCDF_eq_prod_mul_groupedTildeCDF`, `hypoexponentialCoeff_groupedInvWeights_eq`,
  `one_sub_cdf_hypoexponentialMeasure_groupedInvWeights_eq_prod_mul_groupedTildeCDF`,
  `one_sub_cdf_hypoexponentialMeasure_groupedInvWeights_eq_groupedUnifiedCDF`: identification of
  hypoexponential partial-fraction coefficients and survival probabilities with `groupedUnifiedCDF`
  and `groupedTildeCDF`.
* `measureReal_groupedStat_le_eq_groupedUnifiedCDF`, `measureReal_groupedStat_le_groupedTau`,
  `measureReal_groupedStat_le_eq_prod_mul_groupedTildeCDF`: exact unified combined P-value theorem.
* `groupedTildeCDF_pos`, `groupedTildeCDF_nonneg`, `groupedTildeCDF_one`,
  `groupedTildeCDF_le_prod_inv`: positivity, unit boundary value, and sharp upper bound for
  `groupedTildeCDF`.

## Source correspondence

Formalizes the partial-fraction formulas Eqs. (15), (16), and (21) in Section 4 (lines 275–319
and 346–356) and positivity/finiteness of `\tilde F` in Section 5 (line 575) of Gelio Alves and
Yi-Kuo Yu (`arXiv:1011.6627v1`, `Stat_corr_arXiv.tex`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal Finset

namespace Papers.arxiv_1011_6627

/-! ### Section 1: Core Analytic Definitions and Multi-Index Combinatorics -/

section CoreDefs

/-- The partial-fraction factor
`((n j - 1 + g)! / ((n j - 1)! * g!)) * (-1) ^ g / (r j - r k) ^ (n j + g)` entering the residue
expansion at inverse weight `r k` with respect to group `j`. -/
def groupedAlpha {κ : Type*} (r : κ → ℝ) (n : κ → ℕ) (g : ℕ) (j k : κ) : ℝ :=
  ((n j - 1 + g).factorial : ℝ) / (((n j - 1).factorial : ℝ) * (g.factorial : ℝ)) *
    (-1 : ℝ) ^ g / (r j - r k) ^ (n j + g)

/-- Defining formula for `groupedAlpha`. -/
theorem groupedAlpha_def {κ : Type*} (r : κ → ℝ) (n : κ → ℕ) (g : ℕ) (j k : κ) :
    groupedAlpha r n g j k =
      ((n j - 1 + g).factorial : ℝ) / (((n j - 1).factorial : ℝ) * (g.factorial : ℝ)) *
        (-1 : ℝ) ^ g / (r j - r k) ^ (n j + g) := by
  rw [groupedAlpha]

@[simp, grind =]
theorem groupedAlpha_zero {κ : Type*} (r : κ → ℝ) (n : κ → ℕ) (j k : κ) :
    groupedAlpha r n 0 j k = 1 / (r j - r k) ^ n j := by
  have hfac : (((n j - 1).factorial : ℝ)) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  simp [groupedAlpha, hfac]

private lemma factorial_add_div_eq_choose (a g : ℕ) :
    ((a + g).factorial : ℝ) / ((a.factorial : ℝ) * (g.factorial : ℝ)) =
      (Nat.choose (a + g) g : ℝ) := by
  have hnat : Nat.choose (a + g) g * g.factorial * a.factorial = (a + g).factorial := by
    simpa [Nat.add_sub_cancel] using Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left g a)
  have hcast : (Nat.choose (a + g) g : ℝ) * (g.factorial : ℝ) * (a.factorial : ℝ) =
      ((a + g).factorial : ℝ) := by exact_mod_cast hnat
  have ha : (a.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero a)
  have hg : (g.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero g)
  rw [div_eq_iff (mul_ne_zero ha hg), ← hcast]
  ring

/-- Binomial-coefficient form of `groupedAlpha`:
`groupedAlpha r n g j k = choose (n j - 1 + g) g * (-1) ^ g / (r j - r k) ^ (n j + g)`. -/
theorem groupedAlpha_eq_choose {κ : Type*} (r : κ → ℝ) (n : κ → ℕ) (g : ℕ) (j k : κ) :
    groupedAlpha r n g j k =
      (Nat.choose (n j - 1 + g) g : ℝ) * (-1 : ℝ) ^ g / (r j - r k) ^ (n j + g) := by
  rw [groupedAlpha_def, factorial_add_div_eq_choose]

section PiAntidiag

/-- Splitting coordinate `k` out of a sum over `s.piAntidiag m` when `k ∈ s` rewrites it as a
nested sum over `gk ∈ Finset.range (m + 1)` and `g ∈ (s.erase k).piAntidiag (m - gk)`. -/
theorem sum_piAntidiag_eq_sum_range_erase {κ M : Type*} [DecidableEq κ] [AddCommMonoid M]
    {s : Finset κ} {k : κ} (hk : k ∈ s) (m : ℕ) (F : (κ → ℕ) → M) :
    ∑ g ∈ s.piAntidiag m, F g =
      ∑ gk ∈ Finset.range (m + 1), ∑ g ∈ (s.erase k).piAntidiag (m - gk),
        F (Function.update g k gk) := by
  have hcons : Finset.cons k (s.erase k) (Finset.notMem_erase k s) = s := by
    ext x
    simp only [Finset.mem_cons, Finset.mem_erase]
    exact ⟨fun h ↦ h.elim (fun hxk ↦ hxk ▸ hk) And.right, fun hxs ↦
      if hxk : x = k then Or.inl hxk else Or.inr ⟨hxk, hxs⟩⟩
  nth_rw 1 [← hcons]
  rw [Finset.piAntidiag_cons, Finset.sum_disjiUnion,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun gk _ ↦ ?_
  dsimp only
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl fun g hg ↦ ?_
  have hgk0 : g k = 0 := by
    by_contra hne
    exact (Finset.notMem_erase k s) ((Finset.mem_piAntidiag.1 hg).2 k hne)
  congr 1
  ext j
  by_cases hjk : j = k
  · subst hjk; simp [addRightEmbedding, hgk0]
  · simp [addRightEmbedding, hjk]

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- A multi-index `g : κ → ℕ` belongs to `Finset.univ.piAntidiag m` if and only if its total sum
equals `m`. -/
theorem mem_piAntidiag_univ_iff {m : ℕ} {g : κ → ℕ} :
    g ∈ (Finset.univ : Finset κ).piAntidiag m ↔ ∑ i, g i = m := by
  simp

/-- A multi-index `g : κ → ℕ` belongs to `(Finset.univ.erase k).piAntidiag m` if and only if
`∑ j ∈ Finset.univ.erase k, g j = m` and `g k = 0`. -/
theorem mem_piAntidiag_erase_iff {k : κ} {m : ℕ} {g : κ → ℕ} :
    g ∈ (Finset.univ.erase k).piAntidiag m ↔
      ∑ j ∈ Finset.univ.erase k, g j = m ∧ g k = 0 := by
  rw [Finset.mem_piAntidiag]
  refine and_congr_right' ⟨fun h ↦ ?_, fun hgk i hi ↦ ?_⟩
  · by_contra hgk
    exact (Finset.notMem_erase k Finset.univ) (h k hgk)
  · exact Finset.mem_erase.2 ⟨fun hik ↦ hi (hik ▸ hgk), Finset.mem_univ i⟩

/-- Splitting coordinate `k` out of `Finset.univ.piAntidiag m` yields the nested sum over
`gk ∈ Finset.range (m + 1)` and `g ∈ (Finset.univ.erase k).piAntidiag (m - gk)`. -/
theorem sum_piAntidiag_univ_eq_sum_range_erase {M : Type*} [AddCommMonoid M] (k : κ) (m : ℕ)
    (F : (κ → ℕ) → M) :
    ∑ g ∈ (Finset.univ : Finset κ).piAntidiag m, F g =
      ∑ gk ∈ Finset.range (m + 1), ∑ g ∈ (Finset.univ.erase k).piAntidiag (m - gk),
        F (Function.update g k gk) :=
  sum_piAntidiag_eq_sum_range_erase (Finset.mem_univ k) m F

/-- For positive multiplicity `0 < n k`, summing over `Finset.univ.piAntidiag (n k - 1)` is
equivalent to summing over `gk ∈ Finset.range (n k)` and
`g ∈ (Finset.univ.erase k).piAntidiag (n k - 1 - gk)`. -/
theorem sum_piAntidiag_univ_sub_one_eq_sum_range {M : Type*} [AddCommMonoid M] {k : κ}
    {n : κ → ℕ} (hnk : 0 < n k) (F : (κ → ℕ) → M) :
    ∑ g ∈ (Finset.univ : Finset κ).piAntidiag (n k - 1), F g =
      ∑ gk ∈ Finset.range (n k), ∑ g ∈ (Finset.univ.erase k).piAntidiag (n k - 1 - gk),
        F (Function.update g k gk) := by
  rw [sum_piAntidiag_univ_eq_sum_range_erase k (n k - 1) F, Nat.sub_add_cancel hnk]

end PiAntidiag

section GroupedFormulas

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Normalized grouped density `f̃(τ; n)` at threshold `τ`, inverse weights `r`, and group
multiplicities `n`, stripped of the overall prefactor `∏ l, r l ^ n l`. -/
def groupedTildePDF (τ : ℝ) (r : κ → ℝ) (n : κ → ℕ) : ℝ :=
  Real.exp (-Real.log τ) * ∑ k, ∑ g ∈ (Finset.univ : Finset κ).piAntidiag (n k - 1),
    (-Real.log τ) ^ (g k) / ((g k).factorial : ℝ) * Real.exp (-(r k * (-Real.log τ))) *
      ∏ j ∈ Finset.univ.erase k, groupedAlpha r n (g j) j k

/-- Defining formula for `groupedTildePDF`. -/
theorem groupedTildePDF_def (τ : ℝ) (r : κ → ℝ) (n : κ → ℕ) :
    groupedTildePDF τ r n =
      Real.exp (-Real.log τ) * ∑ k, ∑ g ∈ (Finset.univ : Finset κ).piAntidiag (n k - 1),
        (-Real.log τ) ^ (g k) / ((g k).factorial : ℝ) * Real.exp (-(r k * (-Real.log τ))) *
          ∏ j ∈ Finset.univ.erase k, groupedAlpha r n (g j) j k := by
  rw [groupedTildePDF]

@[simp, grind =]
theorem groupedTildePDF_of_isEmpty [IsEmpty κ] (τ : ℝ) (r : κ → ℝ) (n : κ → ℕ) :
    groupedTildePDF τ r n = 0 := by
  simp [groupedTildePDF]

/-- Grouped probability density `f(τ) = (∏ l, r l ^ n l) * groupedTildePDF τ r n` of the grouped
weighted product statistic. -/
def groupedPDF (τ : ℝ) (r : κ → ℝ) (n : κ → ℕ) : ℝ :=
  (∏ l, r l ^ n l) * groupedTildePDF τ r n

/-- Defining formula for `groupedPDF`. -/
theorem groupedPDF_def (τ : ℝ) (r : κ → ℝ) (n : κ → ℕ) :
    groupedPDF τ r n = (∏ l, r l ^ n l) * groupedTildePDF τ r n := by
  rw [groupedPDF]

@[simp, grind =]
theorem groupedPDF_of_isEmpty [IsEmpty κ] (τ : ℝ) (r : κ → ℝ) (n : κ → ℕ) :
    groupedPDF τ r n = 0 := by
  simp [groupedPDF]

/-- Exact unified cumulative distribution formula `F(τ)` for the grouped weighted product
statistic, expressed in terms of `erlangSurvivalH (r k * (-log τ)) gk`. -/
def groupedUnifiedCDF (τ : ℝ) (r : κ → ℝ) (n : κ → ℕ) : ℝ :=
  ∑ k, ∑ gk ∈ Finset.range (n k), ∑ g ∈ (Finset.univ.erase k).piAntidiag (n k - 1 - gk),
    (∏ j ∈ Finset.univ.erase k,
      ((n j - 1 + g j).factorial : ℝ) / (((n j - 1).factorial : ℝ) * ((g j).factorial : ℝ)) *
        ((-r k) ^ (g j) * r j ^ n j) / (r j - r k) ^ (n j + g j)) *
      erlangSurvivalH (r k * (-Real.log τ)) gk

/-- Defining formula for `groupedUnifiedCDF`. -/
theorem groupedUnifiedCDF_def (τ : ℝ) (r : κ → ℝ) (n : κ → ℕ) :
    groupedUnifiedCDF τ r n =
      ∑ k, ∑ gk ∈ Finset.range (n k), ∑ g ∈ (Finset.univ.erase k).piAntidiag (n k - 1 - gk),
        (∏ j ∈ Finset.univ.erase k,
          ((n j - 1 + g j).factorial : ℝ) / (((n j - 1).factorial : ℝ) * ((g j).factorial : ℝ)) *
            ((-r k) ^ (g j) * r j ^ n j) / (r j - r k) ^ (n j + g j)) *
          erlangSurvivalH (r k * (-Real.log τ)) gk := by
  rw [groupedUnifiedCDF]

@[simp, grind =]
theorem groupedUnifiedCDF_of_isEmpty [IsEmpty κ] (τ : ℝ) (r : κ → ℝ) (n : κ → ℕ) :
    groupedUnifiedCDF τ r n = 0 := by
  simp [groupedUnifiedCDF]

@[simp, grind =]
theorem groupedUnifiedCDF_zeros_card (τ : ℝ) (r : κ → ℝ) :
    groupedUnifiedCDF τ r (fun _ ↦ 0) = 0 := by
  simp [groupedUnifiedCDF]

/-- Normalized grouped cumulative distribution factor `F̃(τ; n)` obtained by factoring
`∏ l, r l ^ n l` out of `groupedUnifiedCDF τ r n`. -/
def groupedTildeCDF (τ : ℝ) (r : κ → ℝ) (n : κ → ℕ) : ℝ :=
  ∑ k, ∑ gk ∈ Finset.range (n k),
    (1 / r k ^ (gk + 1)) * erlangSurvivalH (r k * (-Real.log τ)) gk *
      ∑ g ∈ (Finset.univ.erase k).piAntidiag (n k - 1 - gk),
        ∏ j ∈ Finset.univ.erase k, groupedAlpha r n (g j) j k

/-- Defining formula for `groupedTildeCDF`. -/
theorem groupedTildeCDF_def (τ : ℝ) (r : κ → ℝ) (n : κ → ℕ) :
    groupedTildeCDF τ r n =
      ∑ k, ∑ gk ∈ Finset.range (n k),
        (1 / r k ^ (gk + 1)) * erlangSurvivalH (r k * (-Real.log τ)) gk *
          ∑ g ∈ (Finset.univ.erase k).piAntidiag (n k - 1 - gk),
            ∏ j ∈ Finset.univ.erase k, groupedAlpha r n (g j) j k := by
  rw [groupedTildeCDF]

@[simp, grind =]
theorem groupedTildeCDF_of_isEmpty [IsEmpty κ] (τ : ℝ) (r : κ → ℝ) (n : κ → ℕ) :
    groupedTildeCDF τ r n = 0 := by
  simp [groupedTildeCDF]

@[simp, grind =]
theorem groupedTildeCDF_zeros_card (τ : ℝ) (r : κ → ℝ) :
    groupedTildeCDF τ r (fun _ ↦ 0) = 0 := by
  simp [groupedTildeCDF]

end GroupedFormulas

end CoreDefs

/-! ### Section 2: Partial-Fraction Bridge and Main Unified Combined P-Value Theorem -/

section PartialFractionHelpers

private lemma groupedInvWeights_pos {κ : Type*} {n : κ → ℕ} {r : κ → ℝ} (hr : ∀ k, 0 < r k)
    (idx : Σ k : κ, Fin (n k)) : 0 < groupedInvWeights n r idx := by
  rw [groupedInvWeights_apply]
  exact hr idx.1

private lemma hasDerivAt_inv_add_pow {c x : ℝ} (m : ℕ) (hm : 0 < m) (hxc : x + c ≠ 0) :
    HasDerivAt (fun z : ℝ ↦ ((z + c) ^ m)⁻¹)
      (-((m : ℝ) * ((x + c) ^ (m + 1))⁻¹)) x := by
  have hbase : HasDerivAt (fun z : ℝ ↦ (z + c) ^ m) ((m : ℝ) * (x + c) ^ (m - 1)) x :=
    (((hasDerivAt_id x).add_const c).fun_pow m).congr_deriv (by dsimp only [id_eq]; ring)
  refine (hbase.inv (pow_ne_zero m hxc)).congr_deriv ?_
  have hm1 : m - 1 + 1 = m := Nat.sub_add_cancel hm
  have hpow : (x + c) ^ m = (x + c) ^ (m - 1) * (x + c) := by nth_rw 1 [← hm1, pow_succ]
  rw [pow_succ (x + c) m, hpow]
  field_simp [hxc]

private lemma iteratedDeriv_inv_add_pow {c x : ℝ} (m : ℕ) (hm : 0 < m) (g : ℕ) (hxc : x + c ≠ 0) :
    iteratedDeriv g (fun z : ℝ ↦ ((z + c) ^ m)⁻¹) x =
      ((m - 1 + g).factorial : ℝ) / ((m - 1).factorial : ℝ) * (-1 : ℝ) ^ g /
        (x + c) ^ (m + g) := by
  induction g generalizing x with
  | zero =>
    have hfac : ((m - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    simp [hfac, one_div]
  | succ g ih =>
    rw [iteratedDeriv_succ]
    have hopen : IsOpen {z : ℝ | z + c ≠ 0} := isOpen_ne.preimage (by fun_prop)
    have hev : iteratedDeriv g (fun z : ℝ ↦ ((z + c) ^ m)⁻¹) =ᶠ[𝓝 x]
        fun z : ℝ ↦ (((m - 1 + g).factorial : ℝ) / ((m - 1).factorial : ℝ) * (-1 : ℝ) ^ g) *
          ((z + c) ^ (m + g))⁻¹ := by
      filter_upwards [hopen.mem_nhds hxc] with z hz
      rw [ih hz, div_eq_mul_inv]
    have hd := (hasDerivAt_inv_add_pow (m + g) (Nat.add_pos_left hm g) hxc).const_mul
      (((m - 1 + g).factorial : ℝ) / ((m - 1).factorial : ℝ) * (-1 : ℝ) ^ g)
    rw [hev.deriv_eq, hd.deriv]
    have hfac : ((m - 1 + (g + 1)).factorial : ℝ) =
        ((m + g : ℕ) : ℝ) * ((m - 1 + g).factorial : ℝ) := by
      rw [show m - 1 + (g + 1) = (m - 1 + g) + 1 by omega, Nat.factorial_succ, Nat.cast_mul]
      congr 2; omega
    rw [hfac, pow_succ (-1 : ℝ) g, show m + (g + 1) = m + g + 1 by omega]
    ring

private lemma iteratedDeriv_inv_add_pow_div_factorial {κ : Type*} {r : κ → ℝ} {n : κ → ℕ}
    {j k : κ} (hnj : 0 < n j) (hrjk : r j ≠ r k) (g : ℕ) :
    iteratedDeriv g (fun z : ℝ ↦ ((z + r j) ^ n j)⁻¹) (-r k) / (g.factorial : ℝ) =
      groupedAlpha r n g j k := by
  have hxc : -r k + r j ≠ 0 := by rw [neg_add_eq_sub]; exact sub_ne_zero.2 hrjk
  have hsub : (r j - r k) ^ (n j + g) ≠ 0 := pow_ne_zero _ (sub_ne_zero.2 hrjk)
  have h1 : ((n j - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have h2 : (g.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  rw [iteratedDeriv_inv_add_pow (n j) hnj g hxc, neg_add_eq_sub, groupedAlpha_def]
  field_simp [h1, h2, hsub]

private lemma contDiffAt_prod_inv_add_pow {κ : Type*} (s : Finset κ) {r : κ → ℝ} (n : κ → ℕ)
    {k : κ} (hs : ∀ j ∈ s, r j ≠ r k) (M : ℕ) :
    ContDiffAt ℝ M (fun z : ℝ ↦ ∏ j ∈ s, ((z + r j) ^ n j)⁻¹) (-r k) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact contDiffAt_const
  | insert j s hj ih =>
    have hfun : (fun z : ℝ ↦ ∏ i ∈ insert j s, ((z + r i) ^ n i)⁻¹) =
        fun z : ℝ ↦ ((z + r j) ^ n j)⁻¹ * ∏ i ∈ s, ((z + r i) ^ n i)⁻¹ := by
      ext z; rw [Finset.prod_insert hj]
    have hne : (-r k + r j) ^ n j ≠ 0 := pow_ne_zero (n j) (by
      rw [neg_add_eq_sub]; exact sub_ne_zero.2 (hs j (Finset.mem_insert_self j s)))
    rw [hfun]
    exact (((contDiffAt_fun_id.add contDiffAt_const).pow (n j)).inv hne).mul
      (ih fun i hi ↦ hs i (Finset.mem_insert_of_mem hi))

private lemma iteratedDeriv_prod_inv_add_pow_div_factorial {κ : Type*} [DecidableEq κ]
    (s : Finset κ) {r : κ → ℝ} {n : κ → ℕ} {k : κ} (hn_s : ∀ j ∈ s, 0 < n j)
    (hs : ∀ j ∈ s, r j ≠ r k) (M : ℕ) :
    iteratedDeriv M (fun z : ℝ ↦ ∏ j ∈ s, ((z + r j) ^ n j)⁻¹) (-r k) / (M.factorial : ℝ) =
      ∑ g ∈ s.piAntidiag M, ∏ j ∈ s, groupedAlpha r n (g j) j k := by
  induction s using Finset.cons_induction generalizing M with
  | empty =>
    rcases eq_or_ne M 0 with rfl | hM
    · simp
    · simp [iteratedDeriv_const, hM]
  | cons a s ha ih =>
    have hna : 0 < n a := hn_s a (Finset.mem_cons_self a s)
    have hra : r a ≠ r k := hs a (Finset.mem_cons_self a s)
    have hn_sub : ∀ j ∈ s, 0 < n j := fun j hj ↦ hn_s j (Finset.mem_cons_of_mem hj)
    have hs_sub : ∀ j ∈ s, r j ≠ r k := fun j hj ↦ hs j (Finset.mem_cons_of_mem hj)
    have hfun : (fun z : ℝ ↦ ∏ j ∈ Finset.cons a s ha, ((z + r j) ^ n j)⁻¹) =
        fun z : ℝ ↦ ((z + r a) ^ n a)⁻¹ * ∏ j ∈ s, ((z + r j) ^ n j)⁻¹ := by
      ext z; rw [Finset.prod_cons]
    have hca : ContDiffAt ℝ M (fun z : ℝ ↦ ((z + r a) ^ n a)⁻¹) (-r k) :=
      ((contDiffAt_fun_id.add contDiffAt_const).pow (n a)).inv
        (pow_ne_zero (n a) (by rw [neg_add_eq_sub]; exact sub_ne_zero.2 hra))
    have hcs := contDiffAt_prod_inv_add_pow s n hs_sub M
    rw [hfun, iteratedDeriv_fun_mul hca hcs, Finset.sum_div,
      Finset.piAntidiag_cons ha M, Finset.sum_disjiUnion,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_le : i ≤ M := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have hchoose : (Nat.choose M i : ℝ) / (M.factorial : ℝ) =
        1 / ((i.factorial : ℝ) * ((M - i).factorial : ℝ)) := by
      have hcast : (Nat.choose M i : ℝ) * (i.factorial : ℝ) * ((M - i).factorial : ℝ) =
          (M.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi_le
      have h1 : (M.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero M)
      have h2 : (i.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero i)
      have h3 : ((M - i).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero (M - i))
      field_simp [h1, h2, h3]; linarith
    have hterm : ((Nat.choose M i : ℝ) *
        iteratedDeriv i (fun z : ℝ ↦ ((z + r a) ^ n a)⁻¹) (-r k) *
        iteratedDeriv (M - i) (fun z : ℝ ↦ ∏ j ∈ s, ((z + r j) ^ n j)⁻¹) (-r k)) /
        (M.factorial : ℝ) =
      (iteratedDeriv i (fun z : ℝ ↦ ((z + r a) ^ n a)⁻¹) (-r k) / (i.factorial : ℝ)) *
        (iteratedDeriv (M - i) (fun z : ℝ ↦ ∏ j ∈ s, ((z + r j) ^ n j)⁻¹) (-r k) /
          ((M - i).factorial : ℝ)) := by
      rw [show ∀ x y : ℝ, ((Nat.choose M i : ℝ) * x * y) / (M.factorial : ℝ) =
        ((Nat.choose M i : ℝ) / (M.factorial : ℝ)) * (x * y) from fun _ _ ↦ by ring, hchoose]
      ring
    rw [hterm, iteratedDeriv_inv_add_pow_div_factorial hna hra i, ih hn_sub hs_sub (M - i),
      Finset.mul_sum, Finset.sum_map]
    refine Finset.sum_congr rfl fun g hg ↦ ?_
    have hga : g a = 0 := by
      by_contra hne
      exact ha ((Finset.mem_piAntidiag.1 hg).2 a hne)
    rw [Finset.prod_cons]
    simp only [addRightEmbedding, Function.Embedding.coeFn_mk, Pi.add_apply, ite_true, hga,
      zero_add]
    congr 1
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hja : j ≠ a := fun h ↦ ha (h ▸ hj)
    simp [hja]

private lemma image_groupedInvWeights_eq {κ : Type*} [Fintype κ] {r : κ → ℝ} {n : κ → ℕ}
    (hn : ∀ k, 0 < n k) :
    (Finset.univ : Finset (Σ l : κ, Fin (n l))).image (groupedInvWeights n r) =
      Finset.univ.image r := by
  ext ρ
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Sigma.exists, groupedInvWeights_apply]
  exact ⟨fun ⟨l, _, h⟩ ↦ ⟨l, h⟩, fun ⟨l, h⟩ ↦ ⟨l, ⟨0, hn l⟩, h⟩⟩

private lemma card_filter_groupedInvWeights_eq {κ : Type*} [Fintype κ] {r : κ → ℝ}
    (hinj : Function.Injective r) (n : κ → ℕ) (k : κ) :
    #{idx : Σ l : κ, Fin (n l) | groupedInvWeights n r idx = r k} = n k := by
  have hbij : ({idx : Σ l : κ, Fin (n l) | groupedInvWeights n r idx = r k} : Finset _) =
      (Finset.univ : Finset (Fin (n k))).map ⟨Sigma.mk k, sigma_mk_injective⟩ := by
    ext ⟨l, j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, groupedInvWeights_apply, hinj.eq_iff,
      Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro rfl; exact ⟨j, rfl⟩
    · rintro ⟨a, h⟩; exact (Sigma.mk.inj_iff.1 h).1.symm
  rw [hbij, Finset.card_map, Finset.card_fin]

end PartialFractionHelpers

section PartialFractionBridge

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Algebraic factorization `groupedUnifiedCDF τ r n = (∏ l, r l ^ n l) * groupedTildeCDF τ r n`
valid whenever all inverse weights `r k` are nonzero. -/
theorem groupedUnifiedCDF_eq_prod_mul_groupedTildeCDF (τ : ℝ) {r : κ → ℝ} (hr : ∀ k, r k ≠ 0)
    (n : κ → ℕ) :
    groupedUnifiedCDF τ r n = (∏ l, r l ^ n l) * groupedTildeCDF τ r n := by
  rw [groupedUnifiedCDF_def, groupedTildeCDF_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun gk hgk ↦ ?_
  have hgk_lt : gk < n k := Finset.mem_range.1 hgk
  have hnk_eq : n k = (n k - 1 - gk) + (gk + 1) := by omega
  have hprod_split : (∏ l, r l ^ n l) = r k ^ n k * ∏ j ∈ Finset.univ.erase k, r j ^ n j :=
    (Finset.mul_prod_erase Finset.univ (fun l ↦ r l ^ n l) (Finset.mem_univ k)).symm
  have hrk_pow : r k ^ n k * (1 / r k ^ (gk + 1)) = r k ^ (n k - 1 - gk) := by
    have hrkne : r k ^ (gk + 1) ≠ 0 := pow_ne_zero (gk + 1) (hr k)
    nth_rw 1 [hnk_eq, pow_add]
    field_simp [hrkne]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g hg ↦ ?_
  have hsum_g : ∑ j ∈ Finset.univ.erase k, g j = n k - 1 - gk := (Finset.mem_piAntidiag.1 hg).1
  have hcoeff : (∏ l, r l ^ n l) * (1 / r k ^ (gk + 1)) =
      (∏ j ∈ Finset.univ.erase k, r k ^ g j) * (∏ j ∈ Finset.univ.erase k, r j ^ n j) := by
    rw [hprod_split, mul_right_comm (r k ^ n k), hrk_pow, ← hsum_g, ← Finset.prod_pow_eq_pow_sum]
  calc
    (∏ j ∈ Finset.univ.erase k,
        ((n j - 1 + g j).factorial : ℝ) / (((n j - 1).factorial : ℝ) * ((g j).factorial : ℝ)) *
          ((-r k) ^ g j * r j ^ n j) / (r j - r k) ^ (n j + g j)) *
      erlangSurvivalH (r k * -Real.log τ) gk
      = (((∏ j ∈ Finset.univ.erase k, r k ^ g j) * ∏ j ∈ Finset.univ.erase k, r j ^ n j) *
          ∏ j ∈ Finset.univ.erase k, groupedAlpha r n (g j) j k) *
          erlangSurvivalH (r k * -Real.log τ) gk := by
        congr 1
        rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        rw [groupedAlpha_def, ← mul_div_assoc]
        congr 1
        have hneg : r k ^ g j * (-1 : ℝ) ^ g j = (-r k) ^ g j := by rw [← mul_pow]; ring_nf
        rw [← hneg]
        ring
    _ = (∏ l, r l ^ n l) *
          (1 / r k ^ (gk + 1) * erlangSurvivalH (r k * -Real.log τ) gk *
            ∏ j ∈ Finset.univ.erase k, groupedAlpha r n (g j) j k) := by
        rw [← hcoeff]
        ring

/-- **Partial-fraction coefficient identity for grouped rates**: when all group sizes `n k` are
positive and the group rates `r` are pairwise distinct, the `(gk + 1)`-st order partial-fraction
coefficient `hypoexponentialCoeff (groupedInvWeights n r) (r k) (gk + 1)` equals `(∏ l, r l ^ n l)`
times the multi-index sum of `∏ j ≠ k, groupedAlpha r n (g j) j k` over
`g ∈ (Finset.univ.erase k).piAntidiag (n k - 1 - gk)`. -/
theorem hypoexponentialCoeff_groupedInvWeights_eq {r : κ → ℝ} {n : κ → ℕ}
    (hn : ∀ k, 0 < n k) (hinj : Function.Injective r) {k : κ} {gk : ℕ} (hgk : gk < n k) :
    TauCeti.Probability.hypoexponentialCoeff (groupedInvWeights n r) (r k) (gk + 1) =
      (∏ l, r l ^ n l) * ∑ g ∈ (Finset.univ.erase k).piAntidiag (n k - 1 - gk),
        ∏ j ∈ Finset.univ.erase k, groupedAlpha r n (g j) j k := by
  rw [TauCeti.Probability.hypoexponentialCoeff_def,
    card_filter_groupedInvWeights_eq hinj n k,
    show n k - (gk + 1) = n k - 1 - gk by omega]
  have hnum : (∏ idx : Σ l : κ, Fin (n l), groupedInvWeights n r idx) = ∏ l, r l ^ n l := by
    rw [Fintype.prod_sigma]
    exact Finset.prod_congr rfl fun l _ ↦ by simp [groupedInvWeights_apply]
  have hden : ∀ z : ℝ,
      (∏ idx : Σ l : κ, Fin (n l) with groupedInvWeights n r idx ≠ r k,
        (z + groupedInvWeights n r idx)) =
      ∏ j ∈ Finset.univ.erase k, (z + r j) ^ n j := by
    intro z
    have hset : ({idx : Σ l : κ, Fin (n l) | groupedInvWeights n r idx ≠ r k} : Finset _) =
        (Finset.univ.erase k).sigma fun j ↦ (Finset.univ : Finset (Fin (n j))) := by
      ext ⟨l, m⟩; simp [groupedInvWeights_apply, hinj.ne_iff]
    rw [hset, Finset.prod_sigma]
    exact Finset.prod_congr rfl fun j _ ↦ by simp [groupedInvWeights_apply]
  have hfun : (fun z : ℝ ↦ (∏ idx : Σ l : κ, Fin (n l), groupedInvWeights n r idx) /
      ∏ idx : Σ l : κ, Fin (n l) with groupedInvWeights n r idx ≠ r k,
        (z + groupedInvWeights n r idx)) =
      fun z : ℝ ↦ (∏ l, r l ^ n l) * ∏ j ∈ Finset.univ.erase k, ((z + r j) ^ n j)⁻¹ := by
    ext z; rw [hnum, hden z, div_eq_mul_inv, Finset.prod_inv_distrib]
  rw [hfun, iteratedDeriv_const_mul_field, mul_div_assoc]
  congr 1
  exact iteratedDeriv_prod_inv_add_pow_div_factorial (Finset.univ.erase k)
    (fun j _ ↦ hn j) (fun j hj ↦ hinj.ne (Finset.mem_erase.1 hj).1) (n k - 1 - gk)

/-- For nonempty pairwise-distinct positive group rates `r`, positive group sizes `n`, and
`τ ∈ (0, 1]`, the survival probability of `hypoexponentialMeasure (groupedInvWeights n r)` at
`-log τ` equals `(∏ l, r l ^ n l) * groupedTildeCDF τ r n`. -/
theorem one_sub_cdf_hypoexponentialMeasure_groupedInvWeights_eq_prod_mul_groupedTildeCDF
    [Nonempty κ] {r : κ → ℝ} {n : κ → ℕ} {τ : ℝ}
    (hn : ∀ k, 0 < n k) (hr : ∀ k, 0 < r k) (hinj : Function.Injective r) (hτ : τ ∈ Ioc 0 1) :
    1 - cdf (TauCeti.Probability.hypoexponentialMeasure (groupedInvWeights n r)) (-Real.log τ) =
      (∏ l, r l ^ n l) * groupedTildeCDF τ r n := by
  let k₀ : κ := Classical.arbitrary κ
  let _ : Nonempty (Σ l : κ, Fin (n l)) := ⟨⟨k₀, ⟨0, hn k₀⟩⟩⟩
  have ht : 0 ≤ -Real.log τ := neg_nonneg.2 (Real.log_nonpos hτ.1.le hτ.2)
  rw [TauCeti.Probability.cdf_hypoexponentialMeasure_eq (groupedInvWeights_pos hr) ht,
    sub_sub_cancel, image_groupedInvWeights_eq hn, Finset.sum_image fun _ _ _ _ h ↦ hinj h,
    groupedTildeCDF_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [card_filter_groupedInvWeights_eq hinj n k, Finset.mul_sum]
  refine Finset.sum_nbij' (fun m ↦ m - 1) (fun gk ↦ gk + 1)
    (fun m hm ↦ ?_) (fun gk hgk ↦ ?_) (fun m hm ↦ ?_) (fun _ _ ↦ by omega) fun m hm ↦ ?_
  · simp only [Finset.mem_Icc] at hm; simp only [Finset.mem_range]; omega
  · simp only [Finset.mem_range] at hgk; simp only [Finset.mem_Icc]; omega
  · simp only [Finset.mem_Icc] at hm; omega
  · have hm1 : 1 ≤ m := (Finset.mem_Icc.1 hm).1
    have hmlt : m - 1 < n k := by have := (Finset.mem_Icc.1 hm).2; omega
    obtain ⟨gk, rfl⟩ := Nat.exists_eq_add_of_le' hm1
    simp only [Nat.add_sub_cancel] at hmlt ⊢
    rw [hypoexponentialCoeff_groupedInvWeights_eq hn hinj hmlt, erlangSurvivalH_def]
    ring

/-- For nonempty pairwise-distinct positive group rates `r`, positive group sizes `n`, and
`τ ∈ (0, 1]`, the survival probability of `hypoexponentialMeasure (groupedInvWeights n r)` at
`-log τ` equals `groupedUnifiedCDF τ r n`. -/
theorem one_sub_cdf_hypoexponentialMeasure_groupedInvWeights_eq_groupedUnifiedCDF
    [Nonempty κ] {r : κ → ℝ} {n : κ → ℕ} {τ : ℝ}
    (hn : ∀ k, 0 < n k) (hr : ∀ k, 0 < r k) (hinj : Function.Injective r) (hτ : τ ∈ Ioc 0 1) :
    1 - cdf (TauCeti.Probability.hypoexponentialMeasure (groupedInvWeights n r)) (-Real.log τ) =
      groupedUnifiedCDF τ r n := by
  rw [one_sub_cdf_hypoexponentialMeasure_groupedInvWeights_eq_prod_mul_groupedTildeCDF
      hn hr hinj hτ,
    groupedUnifiedCDF_eq_prod_mul_groupedTildeCDF τ (fun k ↦ (hr k).ne') n]

/-- **Main unified combined P-value theorem**: for a nonempty collection of groups with positive
group sizes `n`, pairwise distinct positive group weights `w`, independent `(0, 1]`-uniform random
variables `X k j`, and threshold `τ ∈ (0, 1]`, `P(groupedStat w X ≤ τ)` equals
`groupedUnifiedCDF τ (fun k ↦ (w k)⁻¹) n`. -/
theorem measureReal_groupedStat_le_eq_groupedUnifiedCDF [Nonempty κ] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {n : κ → ℕ} {X : ∀ k, Fin (n k) → Ω → ℝ} {w : κ → ℝ}
    {τ : ℝ} (hn : ∀ k, 0 < n k) (hw : ∀ k, 0 < w k) (hinj : Function.Injective w)
    (hindep : iIndepFun (fun idx : Σ k : κ, Fin (n k) ↦ X idx.1 idx.2) P)
    (hlaw : ∀ k j, HasLaw (X k j) (TauCeti.Probability.uniformMeasure 0 1) P)
    (hτ : τ ∈ Ioc 0 1) :
    P.real {ω | groupedStat w X ω ≤ τ} = groupedUnifiedCDF τ (fun k ↦ (w k)⁻¹) n := by
  let k₀ : κ := Classical.arbitrary κ
  let _ : Nonempty (Σ k : κ, Fin (n k)) := ⟨⟨k₀, ⟨0, hn k₀⟩⟩⟩
  rw [measureReal_groupedStat_le_eq_one_sub_cdf (n := n) hindep hlaw hw hτ]
  exact one_sub_cdf_hypoexponentialMeasure_groupedInvWeights_eq_groupedUnifiedCDF hn
    (fun k ↦ inv_pos.2 (hw k)) (inv_injective.comp hinj) hτ

/-- Unified combined P-value formula evaluated at the observed grouped threshold
`τ = groupedTau w p` for P-values `p k j ∈ (0, 1]`. -/
theorem measureReal_groupedStat_le_groupedTau [Nonempty κ] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {n : κ → ℕ} {X : ∀ k, Fin (n k) → Ω → ℝ} {w : κ → ℝ}
    {p : ∀ k, Fin (n k) → ℝ} (hn : ∀ k, 0 < n k) (hw : ∀ k, 0 < w k)
    (hinj : Function.Injective w)
    (hindep : iIndepFun (fun idx : Σ k : κ, Fin (n k) ↦ X idx.1 idx.2) P)
    (hlaw : ∀ k j, HasLaw (X k j) (TauCeti.Probability.uniformMeasure 0 1) P)
    (hp : ∀ k j, p k j ∈ Ioc 0 1) :
    P.real {ω | groupedStat w X ω ≤ groupedTau w p} =
      groupedUnifiedCDF (groupedTau w p) (fun k ↦ (w k)⁻¹) n :=
  measureReal_groupedStat_le_eq_groupedUnifiedCDF hn hw hinj hindep hlaw
    (groupedTau_mem_Ioc (fun k ↦ (hw k).le) hp)

/-- Factored form of the unified combined P-value theorem in terms of `groupedTildeCDF`. -/
theorem measureReal_groupedStat_le_eq_prod_mul_groupedTildeCDF [Nonempty κ] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {n : κ → ℕ} {X : ∀ k, Fin (n k) → Ω → ℝ} {w : κ → ℝ}
    {τ : ℝ} (hn : ∀ k, 0 < n k) (hw : ∀ k, 0 < w k) (hinj : Function.Injective w)
    (hindep : iIndepFun (fun idx : Σ k : κ, Fin (n k) ↦ X idx.1 idx.2) P)
    (hlaw : ∀ k j, HasLaw (X k j) (TauCeti.Probability.uniformMeasure 0 1) P)
    (hτ : τ ∈ Ioc 0 1) :
    P.real {ω | groupedStat w X ω ≤ τ} =
      (∏ l, ((w l)⁻¹) ^ n l) * groupedTildeCDF τ (fun k ↦ (w k)⁻¹) n := by
  rw [measureReal_groupedStat_le_eq_groupedUnifiedCDF hn hw hinj hindep hlaw hτ,
    groupedUnifiedCDF_eq_prod_mul_groupedTildeCDF τ (fun k ↦ inv_ne_zero (hw k).ne') n]

/-- Strict positivity of `groupedTildeCDF τ r n` for `τ ∈ (0, 1]`, positive group sizes `n`, and
nonempty pairwise-distinct positive rates `r`. -/
theorem groupedTildeCDF_pos [Nonempty κ] {r : κ → ℝ} {n : κ → ℕ} {τ : ℝ}
    (hn : ∀ k, 0 < n k) (hr : ∀ k, 0 < r k) (hinj : Function.Injective r) (hτ : τ ∈ Ioc 0 1) :
    0 < groupedTildeCDF τ r n := by
  let k₀ : κ := Classical.arbitrary κ
  let _ : Nonempty (Σ l : κ, Fin (n l)) := ⟨⟨k₀, ⟨0, hn k₀⟩⟩⟩
  have hcdf_lt := TauCeti.Probability.cdf_hypoexponentialMeasure_lt_one
    (ι := Σ l : κ, Fin (n l)) (groupedInvWeights_pos hr) (-Real.log τ)
  have hprod_pos : 0 < ∏ l, r l ^ n l := Finset.prod_pos fun l _ ↦ pow_pos (hr l) (n l)
  have heq := one_sub_cdf_hypoexponentialMeasure_groupedInvWeights_eq_prod_mul_groupedTildeCDF
    hn hr hinj hτ
  exact (mul_pos_iff_of_pos_left hprod_pos).1 (by linarith)

/-- Nonnegativity of `groupedTildeCDF τ r n` for `τ ∈ (0, 1]`, positive group sizes `n`, and
nonempty pairwise-distinct positive rates `r`. -/
theorem groupedTildeCDF_nonneg [Nonempty κ] {r : κ → ℝ} {n : κ → ℕ} {τ : ℝ}
    (hn : ∀ k, 0 < n k) (hr : ∀ k, 0 < r k) (hinj : Function.Injective r) (hτ : τ ∈ Ioc 0 1) :
    0 ≤ groupedTildeCDF τ r n :=
  (groupedTildeCDF_pos hn hr hinj hτ).le

/-- At `τ = 1`, `groupedTildeCDF 1 r n` equals `∏ l, (r l ^ n l)⁻¹`. -/
theorem groupedTildeCDF_one [Nonempty κ] {r : κ → ℝ} {n : κ → ℕ}
    (hn : ∀ k, 0 < n k) (hr : ∀ k, 0 < r k) (hinj : Function.Injective r) :
    groupedTildeCDF 1 r n = ∏ l, (r l ^ n l)⁻¹ := by
  let k₀ : κ := Classical.arbitrary κ
  let _ : Nonempty (Σ l : κ, Fin (n l)) := ⟨⟨k₀, ⟨0, hn k₀⟩⟩⟩
  have heq := one_sub_cdf_hypoexponentialMeasure_groupedInvWeights_eq_prod_mul_groupedTildeCDF
    hn hr hinj (Set.right_mem_Ioc.2 zero_lt_one)
  rw [Real.log_one, neg_zero,
    TauCeti.Probability.cdf_hypoexponentialMeasure_of_nonpos (groupedInvWeights_pos hr) le_rfl,
    sub_zero] at heq
  rw [Finset.prod_inv_distrib]
  exact eq_inv_of_mul_eq_one_right heq.symm

/-- Sharp upper bound `groupedTildeCDF τ r n ≤ ∏ l, (r l ^ n l)⁻¹` on `(0, 1]`. -/
theorem groupedTildeCDF_le_prod_inv [Nonempty κ] {r : κ → ℝ} {n : κ → ℕ} {τ : ℝ}
    (hn : ∀ k, 0 < n k) (hr : ∀ k, 0 < r k) (hinj : Function.Injective r) (hτ : τ ∈ Ioc 0 1) :
    groupedTildeCDF τ r n ≤ ∏ l, (r l ^ n l)⁻¹ := by
  have heq := one_sub_cdf_hypoexponentialMeasure_groupedInvWeights_eq_prod_mul_groupedTildeCDF
    hn hr hinj hτ
  have hcdf_nn : 0 ≤ cdf (TauCeti.Probability.hypoexponentialMeasure (groupedInvWeights n r))
      (-Real.log τ) := cdf_nonneg _ _
  have hprod_pos : 0 < ∏ l, r l ^ n l := Finset.prod_pos fun l _ ↦ pow_pos (hr l) (n l)
  rw [Finset.prod_inv_distrib, ← one_div]
  exact (le_div_iff₀' hprod_pos).2 (by linarith)

end PartialFractionBridge

end Papers.arxiv_1011_6627

end
