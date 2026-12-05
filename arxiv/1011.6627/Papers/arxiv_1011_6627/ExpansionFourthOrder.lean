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

public import Papers.arxiv_1011_6627.Clustering
public import Papers.arxiv_1011_6627.ControlledExpansion
public import Papers.arxiv_1011_6627.Reductions

import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fourth-Order Controlled Expansion and End-to-End Hierarchical Protocol

This module evaluates the low-degree `piAntidiag` terms of the multi-index expansion through
total degree `4` when first-order cluster moments vanish, defines the explicit fourth-order density
and CDF expansions `groupedTildePDFFourthOrder` (Eq. (31)) and `groupedTildeCDFFourthOrder`
(Eq. (32)), proves their `O(δ ^ 5)` quantitative truncation error bounds, and connects the full
pipeline (inverse-weight normalization, hierarchical clustering, and fourth-order controlled
expansion) to arbitrary positive weights and independent uniform P-values.

## Main declarations

* `groupedTildePDFFourthOrder`, `groupedTildeCDFFourthOrder`: explicit fourth-order density and
  normalized cumulative distribution expansions in terms of `clusterMomentY` (`Y_{k;2}`, `Y_{k;3}`,
  `Y_{k;4}`).
* `partialDegBall_groupedTildePDF_four_eq`, `partialDegBall_groupedTildeCDF_four_eq`:
  exact identification of the degree-`4` partial sums over `partialDegBall κ 4` with the explicit
  fourth-order expansions when each cluster's deviations sum to zero.
* `norm_sub_groupedTildeCDFFourthOrder_le`, `norm_sub_measureReal_goodStat_fourthOrder_le`,
  `sub_groupedTildeCDFFourthOrder_isBigO`: explicit fifth-order (`(δ / δ₀) ^ 5` and `O(δ ^ 5)`)
  truncation error bounds for `groupedTildeCDFFourthOrder`.
* `groupedTildeCDFFourthOrder_zero`, `groupedTildeCDFFourthOrder_of_skew_zero`: collapse at
  `η = 0` and vanishing of the third-order sum for skewness-free clusters (`Y_{k;3} = 0`).
* `hierarchicalCluster_hasSum_measureReal_goodStat`,
  `hierarchicalCluster_norm_sub_fourthOrder_le`: end-to-end normalization, hierarchical clustering,
  convergent series, and fourth-order error bound for arbitrary positive weights.

## Source correspondence

Anchored to `Stat_corr_arXiv.tex` (`arXiv:1011.6627v1`), Section 5,
lines 416–442 and 544–580:

* Explicit fourth-order density and CDF expansions (Eqs. (31)–(32), lines 555–568):
  `groupedTildePDFFourthOrder`, `groupedTildeCDFFourthOrder`,
  `partialDegBall_groupedTildePDF_four_eq`, and `partialDegBall_groupedTildeCDF_four_eq`.
* Fifth-order remainder, `η = 0` recovery, and zero-skewness simplification (lines 559–578 &
  696–703): `norm_sub_groupedTildeCDFFourthOrder_le`,
  `norm_sub_measureReal_goodStat_fourthOrder_le`, `sub_groupedTildeCDFFourthOrder_isBigO`,
  `groupedTildeCDFFourthOrder_zero`, and `groupedTildeCDFFourthOrder_of_skew_zero`.
* Full normalization-plus-clustering pipeline (lines 424–442 & 575–580):
  `hierarchicalCluster_hasSum_measureReal_goodStat` and
  `hierarchicalCluster_norm_sub_fourthOrder_le`.
-/

@[expose] public section

noncomputable section

open Asymptotics Filter MeasureTheory ProbabilityTheory Set
open scoped Topology Finset

namespace Papers.arxiv_1011_6627

/-! ### Section 1: Low-Degree `piAntidiag` Evaluations (`m ≤ 4`) -/

section LowDegreeCombinatorics

private lemma prod_eq_zero_of_exists_one {κ : Type*} [Fintype κ]
    {c : κ → ℕ → ℝ} (hc1 : ∀ k, c k 1 = 0) {d : κ → ℕ} (hk : ∃ k, d k = 1) :
    (∏ k, c k (d k)) = 0 := by
  rcases hk with ⟨k₀, hk₀⟩
  exact Finset.prod_eq_zero (Finset.mem_univ k₀) (by rw [hk₀, hc1 k₀])

private lemma prod_update_zero {κ : Type*} [Fintype κ] [DecidableEq κ]
    {c : κ → ℕ → ℝ} (hc0 : ∀ k, c k 0 = 1) (k : κ) (m : ℕ) :
    (∏ i, c i (Function.update (0 : κ → ℕ) k m i)) = c k m := by
  rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ c i (Function.update (0 : κ → ℕ) k m i))
    (Finset.mem_univ k)]
  simp only [Function.update_self]
  have hrest : (∏ i ∈ Finset.univ.erase k, c i (Function.update (0 : κ → ℕ) k m i)) = 1 :=
    Finset.prod_eq_one fun i hi ↦ by
      rw [Function.update_of_ne (Finset.mem_erase.1 hi).1, Pi.zero_apply, hc0 i]
  rw [hrest, mul_one]

private lemma prod_update_update_zero {κ : Type*} [Fintype κ] [DecidableEq κ]
    {c : κ → ℕ → ℝ} (hc0 : ∀ k, c k 0 = 1) {k k' : κ} (hne : k ≠ k') (a b : ℕ) :
    (∏ i, c i (Function.update (Function.update (0 : κ → ℕ) k a) k' b i)) = c k a * c k' b := by
  have hk'_mem : k' ∈ Finset.univ.erase k := Finset.mem_erase.2 ⟨hne.symm, Finset.mem_univ k'⟩
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
    ← Finset.mul_prod_erase (Finset.univ.erase k) _ hk'_mem]
  have h1 : Function.update (Function.update (0 : κ → ℕ) k a) k' b k = a := by
    rw [Function.update_of_ne hne, Function.update_self]
  have h2 : Function.update (Function.update (0 : κ → ℕ) k a) k' b k' = b :=
    Function.update_self _ _ _
  have hrest : (∏ i ∈ (Finset.univ.erase k).erase k',
      c i (Function.update (Function.update (0 : κ → ℕ) k a) k' b i)) = 1 :=
    Finset.prod_eq_one fun i hi ↦ by
      have hik' : i ≠ k' := (Finset.mem_erase.1 hi).1
      have hik : i ≠ k := (Finset.mem_erase.1 (Finset.mem_erase.1 hi).2).1
      rw [Function.update_of_ne hik', Function.update_of_ne hik, Pi.zero_apply, hc0 i]
  rw [h1, h2, hrest, mul_one]

private lemma eq_update_zero_of_sum_eq {κ : Type*} [Fintype κ] [DecidableEq κ]
    {d : κ → ℕ} {k : κ} {m : ℕ} (hsum : ∑ i, d i = m) (hdk : d k = m) :
    d = Function.update (0 : κ → ℕ) k m := by
  ext i
  by_cases hik : i = k
  · subst hik; simp [hdk]
  · have hle : d i + d k ≤ ∑ j, d j := by
      have := Finset.add_sum_erase Finset.univ d (Finset.mem_univ k)
      have hsingle := Finset.single_le_sum (fun j _ ↦ Nat.zero_le (d j))
        (Finset.mem_erase.2 ⟨hik, Finset.mem_univ i⟩)
      omega
    have hdi : d i = 0 := by omega
    simp [hik, hdi]

private lemma sum_piAntidiag_zero_eq {κ : Type*} [Fintype κ] [DecidableEq κ]
    {c : κ → ℕ → ℝ} (hc0 : ∀ k, c k 0 = 1) (T : (κ → ℕ) → ℝ) :
    (∑ d ∈ (Finset.univ : Finset κ).piAntidiag 0, (∏ k, c k (d k)) * T d) = T 0 := by
  simp [Finset.piAntidiag_zero, hc0]

private lemma sum_piAntidiag_one_eq {κ : Type*} [Fintype κ] [DecidableEq κ]
    {c : κ → ℕ → ℝ} (hc1 : ∀ k, c k 1 = 0) (T : (κ → ℕ) → ℝ) :
    (∑ d ∈ (Finset.univ : Finset κ).piAntidiag 1, (∏ k, c k (d k)) * T d) = 0 := by
  refine Finset.sum_eq_zero fun d hd ↦ ?_
  have hsum : ∑ k, d k = 1 := (Finset.mem_piAntidiag.1 hd).1
  have hex : ∃ k, d k = 1 := by
    by_contra h
    push Not at h
    rcases eq_or_ne (∑ k, d k) 0 with h0 | hne
    · omega
    · have hex_pos : ∃ k, 0 < d k := by
        by_contra h0
        push Not at h0
        exact hne (Finset.sum_eq_zero fun k _ ↦ Nat.le_zero.1 (h0 k))
      rcases hex_pos with ⟨k₀, hk₀⟩
      have hge2 : 2 ≤ d k₀ := by have := h k₀; omega
      have hle := Finset.single_le_sum (fun k _ ↦ Nat.zero_le (d k)) (Finset.mem_univ k₀)
      omega
  rw [prod_eq_zero_of_exists_one hc1 hex, zero_mul]

private lemma sum_piAntidiag_two_eq {κ : Type*} [Fintype κ] [DecidableEq κ]
    {c : κ → ℕ → ℝ} (hc0 : ∀ k, c k 0 = 1) (hc1 : ∀ k, c k 1 = 0) (T : (κ → ℕ) → ℝ) :
    (∑ d ∈ (Finset.univ : Finset κ).piAntidiag 2, (∏ k, c k (d k)) * T d) =
      ∑ k, c k 2 * T (Function.update (0 : κ → ℕ) k 2) := by
  let f2 : κ → (κ → ℕ) := fun k ↦ Function.update (0 : κ → ℕ) k 2
  have hf2_mem : ∀ k, f2 k ∈ (Finset.univ : Finset κ).piAntidiag 2 := fun k ↦ by
    rw [Finset.mem_piAntidiag]
    refine ⟨?_, fun _ _ ↦ Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase Finset.univ (f2 k) (Finset.mem_univ k)]
    have h0 : ∑ i ∈ Finset.univ.erase k, f2 k i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by simp [f2, (Finset.mem_erase.1 hi).1]
    simp [f2, h0]
  have hf2_inj : Function.Injective f2 := fun k₁ k₂ heq ↦ by
    by_contra hne
    have := congrFun heq k₁
    simp [f2, hne] at this
  have hsub : Finset.univ.image f2 ⊆ (Finset.univ : Finset κ).piAntidiag 2 := by
    intro d hd
    rcases Finset.mem_image.1 hd with ⟨k, _, rfl⟩
    exact hf2_mem k
  have hzero : ∀ d ∈ (Finset.univ : Finset κ).piAntidiag 2,
      d ∉ Finset.univ.image f2 → (∏ k, c k (d k)) * T d = 0 := by
    intro d hd hnot
    have hsum : ∑ k, d k = 2 := (Finset.mem_piAntidiag.1 hd).1
    have hex : ∃ k, d k = 1 := by
      by_contra hne1
      push Not at hne1
      have hlt2 : ∀ k, d k ≤ 1 := by
        intro k
        by_contra hge
        have hle := Finset.single_le_sum (fun i _ ↦ Nat.zero_le (d i)) (Finset.mem_univ k)
        have hdk2 : d k = 2 := by omega
        exact hnot (Finset.mem_image.2 ⟨k, Finset.mem_univ k,
          (eq_update_zero_of_sum_eq hsum hdk2).symm⟩)
      have h0 : ∀ k, d k = 0 := fun k ↦ by have := hne1 k; have := hlt2 k; omega
      have hsum0 : ∑ k, d k = 0 := Finset.sum_eq_zero fun k _ ↦ h0 k
      omega
    rw [prod_eq_zero_of_exists_one hc1 hex, zero_mul]
  rw [← Finset.sum_subset hsub hzero, Finset.sum_image (fun a _ b _ h ↦ hf2_inj h)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [prod_update_zero hc0 k 2]

private lemma even_sum_of_zero_or_two {κ : Type*} (s : Finset κ) (d : κ → ℕ)
    (hd : ∀ k ∈ s, d k = 0 ∨ d k = 2) : Even (∑ k ∈ s, d k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    rw [Finset.sum_insert hk]
    have h1 : Even (d k) := by
      rcases hd k (Finset.mem_insert_self k s) with h | h <;> rw [h]
      · exact Even.zero
      · exact even_two
    exact h1.add (ih fun i hi ↦ hd i (Finset.mem_insert_of_mem hi))

private lemma sum_piAntidiag_three_eq {κ : Type*} [Fintype κ] [DecidableEq κ]
    {c : κ → ℕ → ℝ} (hc0 : ∀ k, c k 0 = 1) (hc1 : ∀ k, c k 1 = 0) (T : (κ → ℕ) → ℝ) :
    (∑ d ∈ (Finset.univ : Finset κ).piAntidiag 3, (∏ k, c k (d k)) * T d) =
      ∑ k, c k 3 * T (Function.update (0 : κ → ℕ) k 3) := by
  let f3 : κ → (κ → ℕ) := fun k ↦ Function.update (0 : κ → ℕ) k 3
  have hf3_mem : ∀ k, f3 k ∈ (Finset.univ : Finset κ).piAntidiag 3 := fun k ↦ by
    rw [Finset.mem_piAntidiag]
    refine ⟨?_, fun _ _ ↦ Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase Finset.univ (f3 k) (Finset.mem_univ k)]
    have h0 : ∑ i ∈ Finset.univ.erase k, f3 k i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by simp [f3, (Finset.mem_erase.1 hi).1]
    simp [f3, h0]
  have hf3_inj : Function.Injective f3 := fun k₁ k₂ heq ↦ by
    by_contra hne
    have := congrFun heq k₁
    simp [f3, hne] at this
  have hsub : Finset.univ.image f3 ⊆ (Finset.univ : Finset κ).piAntidiag 3 := by
    intro d hd
    rcases Finset.mem_image.1 hd with ⟨k, _, rfl⟩
    exact hf3_mem k
  have hzero : ∀ d ∈ (Finset.univ : Finset κ).piAntidiag 3,
      d ∉ Finset.univ.image f3 → (∏ k, c k (d k)) * T d = 0 := by
    intro d hd hnot
    have hsum : ∑ k, d k = 3 := (Finset.mem_piAntidiag.1 hd).1
    have hex : ∃ k, d k = 1 := by
      by_contra hne1
      push Not at hne1
      have h02 : ∀ k ∈ (Finset.univ : Finset κ), d k = 0 ∨ d k = 2 := by
        intro k _
        have hle := Finset.single_le_sum (fun i _ ↦ Nat.zero_le (d i)) (Finset.mem_univ k)
        have hlt3 : d k < 3 := by
          by_contra hge
          have hdk3 : d k = 3 := by omega
          exact hnot (Finset.mem_image.2 ⟨k, Finset.mem_univ k,
            (eq_update_zero_of_sum_eq hsum hdk3).symm⟩)
        have h1 := hne1 k
        omega
      have hev := even_sum_of_zero_or_two Finset.univ d h02
      rw [hsum] at hev
      exact absurd hev (by decide)
    rw [prod_eq_zero_of_exists_one hc1 hex, zero_mul]
  rw [← Finset.sum_subset hsub hzero, Finset.sum_image (fun a _ b _ h ↦ hf3_inj h)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [prod_update_zero hc0 k 3]

private lemma sum_piAntidiag_four_eq {κ : Type*} [Fintype κ] [DecidableEq κ]
    {c : κ → ℕ → ℝ} (hc0 : ∀ k, c k 0 = 1) (hc1 : ∀ k, c k 1 = 0) (T : (κ → ℕ) → ℝ) :
    (∑ d ∈ (Finset.univ : Finset κ).piAntidiag 4, (∏ k, c k (d k)) * T d) =
      (∑ k, c k 4 * T (Function.update (0 : κ → ℕ) k 4)) +
        (1 / 2 : ℝ) * ∑ k, ∑ k' ∈ Finset.univ.erase k,
          (c k 2 * c k' 2) * T (Function.update (Function.update (0 : κ → ℕ) k 2) k' 2) := by
  let G : (κ → ℕ) → ℝ := fun d ↦ (∏ k, c k (d k)) * T d
  let f4 : κ → (κ → ℕ) := fun k ↦ Function.update (0 : κ → ℕ) k 4
  let f22 : κ × κ → (κ → ℕ) :=
    fun p ↦ Function.update (Function.update (0 : κ → ℕ) p.1 2) p.2 2
  let S4 : Finset (κ → ℕ) := Finset.univ.image f4
  let S22 : Finset (κ → ℕ) := (Finset.univ : Finset κ).offDiag.image f22
  have hf4_mem : ∀ k, f4 k ∈ (Finset.univ : Finset κ).piAntidiag 4 := fun k ↦ by
    rw [Finset.mem_piAntidiag]
    refine ⟨?_, fun _ _ ↦ Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase Finset.univ (f4 k) (Finset.mem_univ k)]
    have h0 : ∑ i ∈ Finset.univ.erase k, f4 k i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by simp [f4, (Finset.mem_erase.1 hi).1]
    simp [f4, h0]
  have hf4_inj : Function.Injective f4 := fun k₁ k₂ heq ↦ by
    by_contra hne
    have := congrFun heq k₁
    simp [f4, hne] at this
  have hf22_mem : ∀ p ∈ (Finset.univ : Finset κ).offDiag,
      f22 p ∈ (Finset.univ : Finset κ).piAntidiag 4 := by
    rintro ⟨a, b⟩ hab
    have hne : a ≠ b := (Finset.mem_offDiag.1 hab).2.2
    rw [Finset.mem_piAntidiag]
    refine ⟨?_, fun _ _ ↦ Finset.mem_univ _⟩
    have hb_mem : b ∈ Finset.univ.erase a := Finset.mem_erase.2 ⟨hne.symm, Finset.mem_univ b⟩
    rw [← Finset.add_sum_erase Finset.univ (f22 (a, b)) (Finset.mem_univ a),
      ← Finset.add_sum_erase (Finset.univ.erase a) (f22 (a, b)) hb_mem]
    have ha_val : f22 (a, b) a = 2 := by
      simp [f22, Function.update_of_ne hne]
    have hb_val : f22 (a, b) b = 2 := by simp [f22]
    have h0 : ∑ i ∈ (Finset.univ.erase a).erase b, f22 (a, b) i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        have hib : i ≠ b := (Finset.mem_erase.1 hi).1
        have hia : i ≠ a := (Finset.mem_erase.1 (Finset.mem_erase.1 hi).2).1
        simp [f22, hib, hia]
    rw [ha_val, hb_val, h0]; norm_num
  have hdisj : Disjoint S4 S22 := by
    rw [Finset.disjoint_left]
    intro d hd4 hd22
    rcases Finset.mem_image.1 hd4 with ⟨k, _, rfl⟩
    rcases Finset.mem_image.1 hd22 with ⟨⟨a, b⟩, hab, heq⟩
    have hne : a ≠ b := (Finset.mem_offDiag.1 hab).2.2
    have hval := congrFun heq k
    simp only [f22, f4, Function.update_self] at hval
    by_cases hkb : k = b
    · rw [hkb, Function.update_self] at hval; omega
    · by_cases hka : k = a
      · rw [Function.update_of_ne hkb, hka, Function.update_self] at hval; omega
      · rw [Function.update_of_ne hkb, Function.update_of_ne hka, Pi.zero_apply] at hval; omega
  have hsub : S4 ∪ S22 ⊆ (Finset.univ : Finset κ).piAntidiag 4 := by
    intro d hd
    rcases Finset.mem_union.1 hd with hd4 | hd22
    · rcases Finset.mem_image.1 hd4 with ⟨k, _, rfl⟩; exact hf4_mem k
    · rcases Finset.mem_image.1 hd22 with ⟨p, hp, rfl⟩; exact hf22_mem p hp
  have hzero : ∀ d ∈ (Finset.univ : Finset κ).piAntidiag 4, d ∉ S4 ∪ S22 → G d = 0 := by
    intro d hd hnot
    have hsum : ∑ k, d k = 4 := (Finset.mem_piAntidiag.1 hd).1
    have hnot4 : d ∉ S4 := fun h ↦ hnot (Finset.mem_union_left S22 h)
    have hnot22 : d ∉ S22 := fun h ↦ hnot (Finset.mem_union_right S4 h)
    have hex : ∃ k, d k = 1 := by
      by_contra hne1
      push Not at hne1
      have h02 : ∀ k, d k = 0 ∨ d k = 2 := by
        intro k
        have hle := Finset.single_le_sum (fun i _ ↦ Nat.zero_le (d i)) (Finset.mem_univ k)
        have hne4 : d k ≠ 4 := fun hdk4 ↦
          hnot4 (Finset.mem_image.2 ⟨k, Finset.mem_univ k,
            (eq_update_zero_of_sum_eq hsum hdk4).symm⟩)
        have hne3 : d k ≠ 3 := by
          intro hdk3
          have hsum_er : ∑ i ∈ Finset.univ.erase k, d i = 1 := by
            have := Finset.add_sum_erase Finset.univ d (Finset.mem_univ k)
            omega
          have hex_er : ∃ i ∈ Finset.univ.erase k, 0 < d i := by
            by_contra h0
            push Not at h0
            have hz : ∑ i ∈ Finset.univ.erase k, d i = 0 :=
              Finset.sum_eq_zero fun i hi ↦ Nat.le_zero.1 (h0 i hi)
            omega
          rcases hex_er with ⟨i, hi, hdi⟩
          have hle_er := Finset.single_le_sum (fun j _ ↦ Nat.zero_le (d j)) hi
          have hdi1 : d i = 1 := by omega
          exact hne1 i hdi1
        have h1 := hne1 k
        omega
      let T2 : Finset κ := Finset.univ.filter fun k ↦ d k = 2
      have hsum_T2 : ∑ k, d k = 2 * T2.card := by
        have hsplit : ∑ k, d k = (∑ k ∈ T2, d k) + ∑ k ∈ Finset.univ \ T2, d k :=
          (Finset.sum_sdiff (Finset.filter_subset _ _)).symm.trans (add_comm _ _)
        have hT2 : ∑ k ∈ T2, d k = 2 * T2.card := by
          have : ∑ k ∈ T2, d k = ∑ _k ∈ T2, 2 :=
            Finset.sum_congr rfl fun k hk ↦ (Finset.mem_filter.1 hk).2
          rw [this, Finset.sum_const, smul_eq_mul, mul_comm]
        have hrest : ∑ k ∈ Finset.univ \ T2, d k = 0 :=
          Finset.sum_eq_zero fun k hk ↦ by
            have hk_not : d k ≠ 2 := by
              intro h2
              exact (Finset.mem_sdiff.1 hk).2 (Finset.mem_filter.2 ⟨Finset.mem_univ k, h2⟩)
            rcases h02 k with h0 | h2
            · exact h0
            · exact absurd h2 hk_not
        rw [hsplit, hT2, hrest, add_zero]
      have hcard2 : T2.card = 2 := by omega
      obtain ⟨a, b, hab, hT2_eq⟩ := Finset.card_eq_two.1 hcard2
      have hd_eq : d = f22 (a, b) := by
        ext i
        by_cases hib : i = b
        · have hb_mem : b ∈ T2 := hT2_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
          rw [hib, (Finset.mem_filter.1 hb_mem).2]
          simp [f22]
        · by_cases hia : i = a
          · have ha_mem : a ∈ T2 := hT2_eq ▸ Finset.mem_insert_self a {b}
            rw [hia, (Finset.mem_filter.1 ha_mem).2]
            simp [f22, Function.update_of_ne hab]
          · have hi_not : i ∉ T2 := by rw [hT2_eq]; simp [hia, hib]
            have hne2 : d i ≠ 2 := fun h2 ↦ hi_not (Finset.mem_filter.2 ⟨Finset.mem_univ i, h2⟩)
            rcases h02 i with h0 | h2
            · simp [f22, h0, hia, hib]
            · exact absurd h2 hne2
      exact hnot22 (Finset.mem_image.2 ⟨(a, b),
        Finset.mem_offDiag.2 ⟨Finset.mem_univ a, Finset.mem_univ b, hab⟩, hd_eq.symm⟩)
    simp only [G, prod_eq_zero_of_exists_one hc1 hex, zero_mul]
  have hfib : (∑ p ∈ (Finset.univ : Finset κ).offDiag, G (f22 p)) = 2 * ∑ d ∈ S22, G d := by
    rw [← Finset.sum_fiberwise_of_maps_to' (s := (Finset.univ : Finset κ).offDiag)
      (t := S22) (g := f22) (fun p hp ↦ Finset.mem_image_of_mem f22 hp) G, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    rcases Finset.mem_image.1 hd with ⟨⟨a, b⟩, hab, rfl⟩
    have hab_ne : a ≠ b := (Finset.mem_offDiag.1 hab).2.2
    have hfilter : ((Finset.univ : Finset κ).offDiag.filter fun p ↦ f22 p = f22 (a, b)) =
        {(a, b), (b, a)} := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨hxy, heq⟩
        have hx_val := congrFun heq x
        have hy_val := congrFun heq y
        simp only [f22, Function.update_self, Function.update_of_ne hxy] at hx_val hy_val
        have hx_or : x = a ∨ x = b := by
          by_contra hnot
          push Not at hnot
          rw [Function.update_of_ne hnot.2, Function.update_of_ne hnot.1, Pi.zero_apply] at hx_val
          omega
        have hy_or : y = a ∨ y = b := by
          by_contra hnot
          push Not at hnot
          rw [Function.update_of_ne hnot.2, Function.update_of_ne hnot.1, Pi.zero_apply] at hy_val
          omega
        rcases hx_or with rfl | rfl <;> rcases hy_or with rfl | rfl
        · exact absurd rfl hxy
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
        · exact absurd rfl hxy
      · rintro (⟨hxa, hyb⟩ | ⟨hxb, hya⟩)
        · subst hxa hyb
          exact ⟨hab_ne, rfl⟩
        · subst hxb hya
          refine ⟨hab_ne.symm, funext fun i ↦ ?_⟩
          simp only [f22, Function.update_apply]
          split_ifs <;> rfl
    have hpair_ne : ((a, b) : κ × κ) ≠ (b, a) := fun h ↦ hab_ne (congrArg Prod.fst h)
    rw [hfilter, Finset.sum_pair hpair_ne]
    ring
  have hS22_sum : ∑ d ∈ S22, G d =
      (1 / 2 : ℝ) * ∑ k, ∑ k' ∈ Finset.univ.erase k, G (f22 (k, k')) := by
    have hoff_eq : (Finset.univ : Finset κ).offDiag =
        ((Finset.univ : Finset κ).sigma (fun k ↦ Finset.univ.erase k)).map
          ⟨fun p ↦ (p.1, p.2), fun a b h ↦ by cases a; cases b; cases h; rfl⟩ := by
      ext ⟨a, b⟩
      simp only [Finset.mem_offDiag, Finset.mem_univ, true_and, Finset.mem_map, Finset.mem_sigma,
        Finset.mem_erase]
      constructor
      · intro h
        exact ⟨⟨a, b⟩, ⟨h.symm, trivial⟩, rfl⟩
      · rintro ⟨⟨a', b'⟩, ⟨hba', -⟩, heq⟩
        cases heq
        exact hba'.symm
    have hoff_sum : ∑ p ∈ (Finset.univ : Finset κ).offDiag, G (f22 p) =
        ∑ k, ∑ k' ∈ Finset.univ.erase k, G (f22 (k, k')) := by
      rw [hoff_eq, Finset.sum_map, Finset.sum_sigma']
      rfl
    linarith [hfib, hoff_sum]
  have hS4_sum : ∑ d ∈ S4, G d = ∑ k, c k 4 * T (f4 k) := by
    rw [Finset.sum_image (fun a _ b _ h ↦ hf4_inj h)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [G, f4]
    rw [prod_update_zero hc0 k 4]
  have hS22_fin : (∑ k, ∑ k' ∈ Finset.univ.erase k, G (f22 (k, k'))) =
      ∑ k, ∑ k' ∈ Finset.univ.erase k, (c k 2 * c k' 2) * T (f22 (k, k')) := by
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun k' hk' ↦ ?_
    have hne : k ≠ k' := (Finset.mem_erase.1 hk').1.symm
    simp only [G, f22, prod_update_update_zero hc0 hne 2 2]
  rw [← Finset.sum_subset hsub hzero, Finset.sum_union hdisj, hS4_sum, hS22_sum, hS22_fin]

end LowDegreeCombinatorics

/-! ### Section 2: Explicit Fourth-Order Expansion Eq. (32) -/

section FourthOrderExpansion

/-- Explicit fourth-order expansion (Eq. (31), lines 555–558) of `clusteredTildePDF τ r η`
expressed in terms of `groupedTildePDF` and the cluster deviation moments `clusterMomentY`
(`Y_{k;2}`, `Y_{k;3}`, `Y_{k;4}`). -/
def groupedTildePDFFourthOrder {κ : Type*} [Fintype κ] [DecidableEq κ]
    (τ : ℝ) (r : κ → ℝ) (n : κ → ℕ) (η : ∀ k, Fin (n k) → ℝ) : ℝ :=
  groupedTildePDF τ r n +
    (∑ k, clusterMomentY (η k) 2 * groupedTildePDF τ r (Function.update n k (n k + 2))) +
    (∑ k, clusterMomentY (η k) 3 * groupedTildePDF τ r (Function.update n k (n k + 3))) +
    (∑ k, (clusterMomentY (η k) 4 + clusterMomentY (η k) 2 ^ 2 / 2) *
      groupedTildePDF τ r (Function.update n k (n k + 4))) +
    (1 / 2 : ℝ) * ∑ k, ∑ k' ∈ Finset.univ.erase k,
      clusterMomentY (η k) 2 * clusterMomentY (η k') 2 *
        groupedTildePDF τ r (Function.update (Function.update n k (n k + 2)) k' (n k' + 2))

/-- Unfolding theorem for `groupedTildePDFFourthOrder`. -/
theorem groupedTildePDFFourthOrder_def {κ : Type*} [Fintype κ] [DecidableEq κ]
    (τ : ℝ) (r : κ → ℝ) (n : κ → ℕ) (η : ∀ k, Fin (n k) → ℝ) :
    groupedTildePDFFourthOrder τ r n η =
      groupedTildePDF τ r n +
        (∑ k, clusterMomentY (η k) 2 * groupedTildePDF τ r (Function.update n k (n k + 2))) +
        (∑ k, clusterMomentY (η k) 3 * groupedTildePDF τ r (Function.update n k (n k + 3))) +
        (∑ k, (clusterMomentY (η k) 4 + clusterMomentY (η k) 2 ^ 2 / 2) *
          groupedTildePDF τ r (Function.update n k (n k + 4))) +
        (1 / 2 : ℝ) * ∑ k, ∑ k' ∈ Finset.univ.erase k,
          clusterMomentY (η k) 2 * clusterMomentY (η k') 2 *
            groupedTildePDF τ r (Function.update (Function.update n k (n k + 2)) k' (n k' + 2)) :=
  rfl

/-- Explicit fourth-order expansion Eq. (32) of the normalized cumulative
distribution `clusteredTildeCDF` in terms of `groupedTildeCDF` and the cluster deviation moments
`clusterMomentY` (`Y_{k;2}`, `Y_{k;3}`, `Y_{k;4}`). -/
def groupedTildeCDFFourthOrder {κ : Type*} [Fintype κ] [DecidableEq κ]
    (τ : ℝ) (r : κ → ℝ) (n : κ → ℕ) (η : ∀ k, Fin (n k) → ℝ) : ℝ :=
  groupedTildeCDF τ r n +
    (∑ k, clusterMomentY (η k) 2 * groupedTildeCDF τ r (Function.update n k (n k + 2))) +
    (∑ k, clusterMomentY (η k) 3 * groupedTildeCDF τ r (Function.update n k (n k + 3))) +
    (∑ k, (clusterMomentY (η k) 4 + clusterMomentY (η k) 2 ^ 2 / 2) *
      groupedTildeCDF τ r (Function.update n k (n k + 4))) +
    (1 / 2 : ℝ) * ∑ k, ∑ k' ∈ Finset.univ.erase k,
      clusterMomentY (η k) 2 * clusterMomentY (η k') 2 *
        groupedTildeCDF τ r (Function.update (Function.update n k (n k + 2)) k' (n k' + 2))

/-- Unfolding theorem for `groupedTildeCDFFourthOrder`. -/
theorem groupedTildeCDFFourthOrder_def {κ : Type*} [Fintype κ] [DecidableEq κ]
    (τ : ℝ) (r : κ → ℝ) (n : κ → ℕ) (η : ∀ k, Fin (n k) → ℝ) :
    groupedTildeCDFFourthOrder τ r n η =
      groupedTildeCDF τ r n +
        (∑ k, clusterMomentY (η k) 2 * groupedTildeCDF τ r (Function.update n k (n k + 2))) +
        (∑ k, clusterMomentY (η k) 3 * groupedTildeCDF τ r (Function.update n k (n k + 3))) +
        (∑ k, (clusterMomentY (η k) 4 + clusterMomentY (η k) 2 ^ 2 / 2) *
          groupedTildeCDF τ r (Function.update n k (n k + 4))) +
        (1 / 2 : ℝ) * ∑ k, ∑ k' ∈ Finset.univ.erase k,
          clusterMomentY (η k) 2 * clusterMomentY (η k') 2 *
            groupedTildeCDF τ r (Function.update (Function.update n k (n k + 2)) k' (n k' + 2)) :=
  rfl

/-- At zero deviations (`η = 0`), `groupedTildeCDFFourthOrder` collapses to `groupedTildeCDF τ r n`.
-/
@[simp, grind =]
theorem groupedTildeCDFFourthOrder_zero {κ : Type*} [Fintype κ] [DecidableEq κ]
    (τ : ℝ) (r : κ → ℝ) (n : κ → ℕ) :
    groupedTildeCDFFourthOrder τ r n (fun _ _ ↦ 0) = groupedTildeCDF τ r n := by
  have h2 : ∀ k, clusterMomentY (fun _ : Fin (n k) ↦ (0 : ℝ)) 2 = 0 :=
    fun k ↦ clusterMomentY_eq_zero_of_forall_zero (fun _ ↦ rfl) 2
  have h3 : ∀ k, clusterMomentY (fun _ : Fin (n k) ↦ (0 : ℝ)) 3 = 0 :=
    fun k ↦ clusterMomentY_eq_zero_of_forall_zero (fun _ ↦ rfl) 3
  have h4 : ∀ k, clusterMomentY (fun _ : Fin (n k) ↦ (0 : ℝ)) 4 = 0 :=
    fun k ↦ clusterMomentY_eq_zero_of_forall_zero (fun _ ↦ rfl) 4
  simp only [groupedTildeCDFFourthOrder_def, h2, h3, h4]
  simp

/-- When every cluster has vanishing skewness (`Y_{k;3} = 0`), the third-order sum in
`groupedTildeCDFFourthOrder` drops out identically. -/
theorem groupedTildeCDFFourthOrder_of_skew_zero {κ : Type*} [Fintype κ] [DecidableEq κ]
    (τ : ℝ) (r : κ → ℝ) (n : κ → ℕ) {η : ∀ k, Fin (n k) → ℝ}
    (hskew : ∀ k, clusterMomentY (η k) 3 = 0) :
    groupedTildeCDFFourthOrder τ r n η =
      groupedTildeCDF τ r n +
        (∑ k, clusterMomentY (η k) 2 * groupedTildeCDF τ r (Function.update n k (n k + 2))) +
        (∑ k, (clusterMomentY (η k) 4 + clusterMomentY (η k) 2 ^ 2 / 2) *
          groupedTildeCDF τ r (Function.update n k (n k + 4))) +
        (1 / 2 : ℝ) * ∑ k, ∑ k' ∈ Finset.univ.erase k,
          clusterMomentY (η k) 2 * clusterMomentY (η k') 2 *
            groupedTildeCDF τ r
              (Function.update (Function.update n k (n k + 2)) k' (n k' + 2)) := by
  simp only [groupedTildeCDFFourthOrder_def, hskew, zero_mul, Finset.sum_const_zero, add_zero]

private lemma add_update_zero {κ : Type*} [DecidableEq κ] (n : κ → ℕ) (k : κ) (m : ℕ) :
    (fun i ↦ n i + Function.update (0 : κ → ℕ) k m i) = Function.update n k (n k + m) := by
  ext i
  by_cases hik : i = k
  · subst hik; simp
  · simp [hik]

private lemma add_update_update_zero {κ : Type*} [DecidableEq κ] (n : κ → ℕ) {k k' : κ}
    (hne : k ≠ k') (a b : ℕ) :
    (fun i ↦ n i + Function.update (Function.update (0 : κ → ℕ) k a) k' b i) =
      Function.update (Function.update n k (n k + a)) k' (n k' + b) := by
  ext i
  by_cases hik' : i = k'
  · subst hik'; simp
  · by_cases hik : i = k
    · subst hik; simp [hne]
    · simp [hik, hik']

private lemma sum_partialDegBall_four_of_sum_eq_zero {κ : Type*} [Fintype κ] [DecidableEq κ]
    {n : κ → ℕ} {η : ∀ k, Fin (n k) → ℝ} (hsum : ∀ k, ∑ j, η k j = 0)
    (T : (κ → ℕ) → ℝ) :
    (∑ d ∈ partialDegBall κ 4, (∏ k, clusterSymCoeff (η k) (d k)) * T (fun k ↦ n k + d k)) =
      T n +
        (∑ k, clusterMomentY (η k) 2 * T (Function.update n k (n k + 2))) +
        (∑ k, clusterMomentY (η k) 3 * T (Function.update n k (n k + 3))) +
        (∑ k, (clusterMomentY (η k) 4 + clusterMomentY (η k) 2 ^ 2 / 2) *
          T (Function.update n k (n k + 4))) +
        (1 / 2 : ℝ) * ∑ k, ∑ k' ∈ Finset.univ.erase k,
          clusterMomentY (η k) 2 * clusterMomentY (η k') 2 *
            T (Function.update (Function.update n k (n k + 2)) k' (n k' + 2)) := by
  let S : (κ → ℕ) → ℝ := fun d ↦ T (fun k ↦ n k + d k)
  have hc0 : ∀ k, clusterSymCoeff (η k) 0 = 1 := fun k ↦ clusterSymCoeff_zero (η k)
  have hc1 : ∀ k, clusterSymCoeff (η k) 1 = 0 := fun k ↦
    clusterSymCoeff_one_of_sum_eq_zero (hsum k)
  rw [sum_partialDegBall_eq 4]
  have hrange5 : (Finset.range 5).sum
      (fun m ↦ ∑ d ∈ (Finset.univ : Finset κ).piAntidiag m,
        (∏ k, clusterSymCoeff (η k) (d k)) * S d) =
      (∑ d ∈ (Finset.univ : Finset κ).piAntidiag 0, (∏ k, clusterSymCoeff (η k) (d k)) * S d) +
      (∑ d ∈ (Finset.univ : Finset κ).piAntidiag 1, (∏ k, clusterSymCoeff (η k) (d k)) * S d) +
      (∑ d ∈ (Finset.univ : Finset κ).piAntidiag 2, (∏ k, clusterSymCoeff (η k) (d k)) * S d) +
      (∑ d ∈ (Finset.univ : Finset κ).piAntidiag 3, (∏ k, clusterSymCoeff (η k) (d k)) * S d) +
      (∑ d ∈ (Finset.univ : Finset κ).piAntidiag 4, (∏ k, clusterSymCoeff (η k) (d k)) * S d) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  change (Finset.range 5).sum
      (fun m ↦ ∑ d ∈ (Finset.univ : Finset κ).piAntidiag m,
        (∏ k, clusterSymCoeff (η k) (d k)) * S d) = _
  rw [hrange5, sum_piAntidiag_zero_eq hc0 S, sum_piAntidiag_one_eq hc1 S,
    sum_piAntidiag_two_eq hc0 hc1 S, sum_piAntidiag_three_eq hc0 hc1 S,
    sum_piAntidiag_four_eq hc0 hc1 S, add_zero]
  have hS0 : S 0 = T n := by simp [S]
  have hS2 : ∀ k, clusterSymCoeff (η k) 2 * S (Function.update (0 : κ → ℕ) k 2) =
      clusterMomentY (η k) 2 * T (Function.update n k (n k + 2)) := fun k ↦ by
    simp only [S, add_update_zero, clusterSymCoeff_two_of_sum_eq_zero (hsum k)]
  have hS3 : ∀ k, clusterSymCoeff (η k) 3 * S (Function.update (0 : κ → ℕ) k 3) =
      clusterMomentY (η k) 3 * T (Function.update n k (n k + 3)) := fun k ↦ by
    simp only [S, add_update_zero, clusterSymCoeff_three_of_sum_eq_zero (hsum k)]
  have hS4 : ∀ k, clusterSymCoeff (η k) 4 * S (Function.update (0 : κ → ℕ) k 4) =
      (clusterMomentY (η k) 4 + clusterMomentY (η k) 2 ^ 2 / 2) *
        T (Function.update n k (n k + 4)) := fun k ↦ by
    simp only [S, add_update_zero, clusterSymCoeff_four_of_sum_eq_zero (hsum k)]
  have hS22 :
      (∑ k, ∑ k' ∈ Finset.univ.erase k,
        (clusterSymCoeff (η k) 2 * clusterSymCoeff (η k') 2) *
          S (Function.update (Function.update (0 : κ → ℕ) k 2) k' 2)) =
      ∑ k, ∑ k' ∈ Finset.univ.erase k,
        clusterMomentY (η k) 2 * clusterMomentY (η k') 2 *
          T (Function.update (Function.update n k (n k + 2)) k' (n k' + 2)) := by
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun k' hk' ↦ ?_
    have hne : k ≠ k' := (Finset.mem_erase.1 hk').1.symm
    simp only [S, add_update_update_zero n hne, clusterSymCoeff_two_of_sum_eq_zero (hsum k),
      clusterSymCoeff_two_of_sum_eq_zero (hsum k')]
  rw [hS0, hS22]
  simp_rw [hS2, hS3, hS4, add_assoc]

/-- Under zero-sum within-cluster deviations `∀ k, ∑ j, η k j = 0`, the degree-`4` partial sum of
the density expansion equals `groupedTildePDFFourthOrder τ r n η`. -/
theorem partialDegBall_groupedTildePDF_four_eq {κ : Type*} [Fintype κ] [DecidableEq κ]
    {n : κ → ℕ} (τ : ℝ) (r : κ → ℝ) {η : ∀ k, Fin (n k) → ℝ} (hsum : ∀ k, ∑ j, η k j = 0) :
    (∑ d ∈ partialDegBall κ 4,
        (∏ k, clusterSymCoeff (η k) (d k)) * groupedTildePDF τ r (fun k ↦ n k + d k)) =
      groupedTildePDFFourthOrder τ r n η :=
  sum_partialDegBall_four_of_sum_eq_zero hsum (groupedTildePDF τ r)

/-- Under zero-sum within-cluster deviations `∀ k, ∑ j, η k j = 0`, the degree-`4` partial sum of
the CDF expansion equals `groupedTildeCDFFourthOrder τ r n η`. -/
theorem partialDegBall_groupedTildeCDF_four_eq {κ : Type*} [Fintype κ] [DecidableEq κ]
    {n : κ → ℕ} (τ : ℝ) (r : κ → ℝ) {η : ∀ k, Fin (n k) → ℝ} (hsum : ∀ k, ∑ j, η k j = 0) :
    (∑ d ∈ partialDegBall κ 4,
        (∏ k, clusterSymCoeff (η k) (d k)) * groupedTildeCDF τ r (fun k ↦ n k + d k)) =
      groupedTildeCDFFourthOrder τ r n η :=
  sum_partialDegBall_four_of_sum_eq_zero hsum (groupedTildeCDF τ r)

/-- **Quantitative fifth-order error bound (normalized survival probability)**: when deviations sum
to zero within each cluster and satisfy `|η k j| ≤ δ ≤ δ₀ < r k`, `groupedTildeCDFFourthOrder`
approximates the exact normalized survival probability within
`(δ / δ₀) ^ 5 * ∏ k, ((r k - δ₀) ^ n k)⁻¹`. -/
theorem norm_sub_groupedTildeCDFFourthOrder_le
    {κ : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ]
    {n : κ → ℕ} {r : κ → ℝ} {η : ∀ k, Fin (n k) → ℝ} {τ δ δ₀ : ℝ}
    (hn : ∀ k, 0 < n k) (hinj : Function.Injective r)
    (hsum : ∀ k, ∑ j, η k j = 0)
    (hδ₀ : 0 < δ₀) (hrδ₀ : ∀ k, δ₀ < r k) (hδ_nn : 0 ≤ δ) (hδ_le : δ ≤ δ₀)
    (hη : ∀ k j, |η k j| ≤ δ) (hτ : τ ∈ Ioc 0 1) :
    ‖((1 - cdf (TauCeti.Probability.hypoexponentialMeasure (clusteredFlatRates r η))
          (-Real.log τ)) /
        ∏ k, ∏ j : Fin (n k), (r k + η k j)) -
      groupedTildeCDFFourthOrder τ r n η‖ ≤
      (δ / δ₀) ^ 5 * ∏ k, ((r k - δ₀) ^ n k)⁻¹ := by
  rw [← partialDegBall_groupedTildeCDF_four_eq τ r hsum]
  exact norm_sub_partialDegBall_groupedTildeCDF_le 4 hn hinj hδ₀ hrδ₀ hδ_nn hδ_le hη hτ

/-- **Quantitative fifth-order error bound (combined P-value)**: for independent `(0, 1]`-uniforms
`X`, `(∏ k, ∏ j, (r k + η k j)) * groupedTildeCDFFourthOrder τ r n η` approximates
`P(goodStat (clusteredFlatWeights r η) X ≤ τ)` within
`(δ / δ₀) ^ 5 * ∏ k, ((r k + δ₀) / (r k - δ₀)) ^ n k`. -/
theorem norm_sub_measureReal_goodStat_fourthOrder_le
    {κ Ω : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ] [MeasurableSpace Ω] {P : Measure Ω}
    {n : κ → ℕ} {X : ∀ k, Fin (n k) → Ω → ℝ} {r : κ → ℝ} {η : ∀ k, Fin (n k) → ℝ}
    {τ δ δ₀ : ℝ}
    (hn : ∀ k, 0 < n k) (hinj : Function.Injective r)
    (hsum : ∀ k, ∑ j, η k j = 0)
    (hδ₀ : 0 < δ₀) (hrδ₀ : ∀ k, δ₀ < r k) (hδ_nn : 0 ≤ δ) (hδ_le : δ ≤ δ₀)
    (hη : ∀ k j, |η k j| ≤ δ)
    (hindep : iIndepFun (fun idx : Σ k : κ, Fin (n k) ↦ X idx.1 idx.2) P)
    (hlaw : ∀ k j, HasLaw (X k j) (TauCeti.Probability.uniformMeasure 0 1) P)
    (hτ : τ ∈ Ioc 0 1) :
    ‖P.real {ω | goodStat (clusteredFlatWeights r η) (fun idx ↦ X idx.1 idx.2) ω ≤ τ} -
      (∏ k, ∏ j : Fin (n k), (r k + η k j)) * groupedTildeCDFFourthOrder τ r n η‖ ≤
      (δ / δ₀) ^ 5 * ∏ k, ((r k + δ₀) / (r k - δ₀)) ^ n k := by
  rw [← partialDegBall_groupedTildeCDF_four_eq τ r hsum]
  exact norm_sub_partialDegBall_measureReal_goodStat_le 4 hn hinj hδ₀ hrδ₀ hδ_nn hδ_le hη
    hindep hlaw hτ

/-- **Fifth-order `O(δ ^ 5)` asymptotic remainder** for `groupedTildeCDFFourthOrder`. -/
theorem sub_groupedTildeCDFFourthOrder_isBigO
    {κ : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ]
    {n : κ → ℕ} {r : κ → ℝ} (η : ℝ → ∀ k, Fin (n k) → ℝ) {τ δ₀ : ℝ}
    (hn : ∀ k, 0 < n k) (hinj : Function.Injective r)
    (hsum : ∀ δ ∈ Icc 0 δ₀, ∀ k, ∑ j, η δ k j = 0)
    (hδ₀ : 0 < δ₀) (hrδ₀ : ∀ k, δ₀ < r k)
    (hη : ∀ δ ∈ Icc 0 δ₀, ∀ k j, |η δ k j| ≤ δ) (hτ : τ ∈ Ioc 0 1) :
    (fun δ : ℝ ↦
      ((1 - cdf (TauCeti.Probability.hypoexponentialMeasure (clusteredFlatRates r (η δ)))
            (-Real.log τ)) /
          ∏ k, ∏ j : Fin (n k), (r k + η δ k j)) -
        groupedTildeCDFFourthOrder τ r n (η δ))
      =O[𝓝[Icc 0 δ₀] 0] (fun δ : ℝ ↦ δ ^ 5) := by
  have hcongr : (fun δ : ℝ ↦
      ((1 - cdf (TauCeti.Probability.hypoexponentialMeasure (clusteredFlatRates r (η δ)))
            (-Real.log τ)) /
          ∏ k, ∏ j : Fin (n k), (r k + η δ k j)) -
        groupedTildeCDFFourthOrder τ r n (η δ))
      =ᶠ[𝓝[Icc 0 δ₀] 0]
      fun δ : ℝ ↦
        ((1 - cdf (TauCeti.Probability.hypoexponentialMeasure (clusteredFlatRates r (η δ)))
              (-Real.log τ)) /
            ∏ k, ∏ j : Fin (n k), (r k + η δ k j)) -
          ∑ d ∈ partialDegBall κ 4,
            (∏ k, clusterSymCoeff (η δ k) (d k)) * groupedTildeCDF τ r (fun k ↦ n k + d k) := by
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    rw [partialDegBall_groupedTildeCDF_four_eq τ r (hsum δ hδ)]
  exact (sub_partialDegBall_isBigO η 4 hn hinj hδ₀ hrδ₀ hη hτ).congr' hcongr.symm
    (EventuallyEq.refl _ _)

end FourthOrderExpansion

/-! ### Section 3: End-to-End Hierarchical Clustering + Expansion Pipeline -/

section EndToEndProtocol

private lemma exists_equiv_of_perm {α : Type*} :
    ∀ {l₁ l₂ : List α}, l₁.Perm l₂ →
      ∃ e : Fin l₁.length ≃ Fin l₂.length, ∀ i, l₁[i] = l₂[e i] := by
  intro l₁ l₂ h
  induction h with
  | nil => exact ⟨Equiv.refl _, fun i ↦ Fin.elim0 i⟩
  | @cons x l₁ l₂ _ ih =>
    obtain ⟨e, he⟩ := ih
    let e' : Fin (x :: l₁).length ≃ Fin (x :: l₂).length :=
      { toFun := Fin.cases 0 (fun j ↦ (e j).succ)
        invFun := Fin.cases 0 (fun j ↦ (e.symm j).succ)
        left_inv := fun i ↦ Fin.cases rfl (fun j ↦ by simp) i
        right_inv := fun i ↦ Fin.cases rfl (fun j ↦ by simp) i }
    refine ⟨e', fun i ↦ Fin.cases rfl (fun j ↦ he j) i⟩
  | @swap y x l =>
    refine ⟨Equiv.swap 0 1, fun i ↦ ?_⟩
    rcases i with ⟨_ | _ | m, hm⟩
    · simp
    · simp
    · have h0 : (⟨m + 2, hm⟩ : Fin (x :: y :: l).length) ≠ 0 := by simp [Fin.ext_iff]
      have h1 : (⟨m + 2, hm⟩ : Fin (x :: y :: l).length) ≠ 1 := by simp [Fin.ext_iff]
      simp [Equiv.swap_apply_of_ne_of_ne h0 h1]
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨e₁, he₁⟩ := ih₁
    obtain ⟨e₂, he₂⟩ := ih₂
    exact ⟨e₁.trans e₂, fun i ↦ (he₁ i).trans (he₂ (e₁ i))⟩

private lemma exists_equiv_flatten {α : Type*} :
    ∀ (cs : List (List α)),
      ∃ e : (Σ k : Fin cs.length, Fin cs[k].length) ≃ Fin cs.flatten.length,
        ∀ idx : Σ k : Fin cs.length, Fin cs[k].length, cs[idx.1][idx.2] = cs.flatten[e idx]
  | [] =>
    have : IsEmpty ((k : Fin ([] : List (List α)).length) ×
        Fin ([] : List (List α))[k].length) := ⟨fun idx ↦ Fin.elim0 idx.1⟩
    have : IsEmpty (Fin ([] : List (List α)).flatten.length) := ⟨fun idx ↦ Fin.elim0 idx⟩
    ⟨Equiv.equivOfIsEmpty _ _, fun idx ↦ Fin.elim0 idx.1⟩
  | c :: cs => by
    obtain ⟨e, he⟩ := exists_equiv_flatten cs
    let eSplit : (Σ k : Fin (c :: cs).length, Fin (c :: cs)[k].length) ≃
        Fin c.length ⊕ (Σ k : Fin cs.length, Fin cs[k].length) :=
      { toFun := fun ⟨k, j⟩ ↦ Fin.cases (fun j₀ ↦ Sum.inl j₀) (fun k' j' ↦ Sum.inr ⟨k', j'⟩) k j
        invFun := Sum.elim (fun j₀ ↦ ⟨0, j₀⟩) (fun p ↦ ⟨p.1.succ, p.2⟩)
        left_inv := fun ⟨k, j⟩ ↦ Fin.cases (fun _ ↦ rfl) (fun _ _ ↦ rfl) k j
        right_inv := fun s ↦ by rcases s with j₀ | ⟨k', j'⟩ <;> rfl }
    let eMid : Fin c.length ⊕ (Σ k : Fin cs.length, Fin cs[k].length) ≃
        Fin c.length ⊕ Fin cs.flatten.length := Equiv.sumCongr (Equiv.refl _) e
    let eFin : Fin (c.length + cs.flatten.length) ≃ Fin (c :: cs).flatten.length :=
      finCongr (by simp)
    refine ⟨eSplit.trans (eMid.trans (finSumFinEquiv.trans eFin)), fun ⟨k, j⟩ ↦ ?_⟩
    refine Fin.cases (fun j₀ ↦ ?_) (fun k' j' ↦ ?_) k j
    · change c[j₀.val] =
        (c ++ cs.flatten)[(finCongr (by simp) (finSumFinEquiv (Sum.inl j₀))).val]
      simp only [finCongr_apply, Fin.val_cast, finSumFinEquiv_apply_left, Fin.val_castAdd]
      exact (List.getElem_append_left j₀.isLt).symm
    · change cs[k'.val][j'.val] =
        (c ++ cs.flatten)[(finCongr (by simp) (finSumFinEquiv (Sum.inr (e ⟨k', j'⟩)))).val]
      simp only [finCongr_apply, Fin.val_cast, finSumFinEquiv_apply_right, Fin.val_natAdd]
      rw [List.getElem_append_right (Nat.le_add_right _ _)]
      simp only [Nat.add_sub_cancel_left]
      exact he ⟨k', j'⟩

private lemma goodStat_equiv_comp {ι₁ ι₂ Ω : Type*} [Fintype ι₁] [Fintype ι₂]
    (e : ι₁ ≃ ι₂) (w : ι₂ → ℝ) (X : ι₂ → Ω → ℝ) (ω : Ω) :
    goodStat (fun i ↦ w (e i)) (fun i ↦ X (e i)) ω = goodStat w X ω := by
  rw [goodStat_apply, goodStat_apply]
  exact e.prod_comp fun j ↦ X j ω ^ w j

private lemma cluster_setup_aux {ι : Type*} [Fintype ι]
    (rNorm : ι → ℝ) (cs : List (List ℝ))
    (hperm : cs.flatten.Perm (List.ofFn fun i : Fin (Fintype.card ι) ↦
      rNorm ((Fintype.equivFin ι).symm i))) :
    let κ := Fin cs.length
    let n : κ → ℕ := fun k ↦ cs[k].length
    let rC : κ → ℝ := fun k ↦ clusterCenter cs[k]
    let ηC : ∀ k, Fin (n k) → ℝ := fun k j ↦ clusterDeviation cs[k] j
    (∃ e : (Σ k : κ, Fin (n k)) ≃ ι,
      (∀ idx, rC idx.1 + ηC idx.1 idx.2 = rNorm (e idx)) ∧
      (∀ idx, clusteredFlatWeights rC ηC idx = (rNorm (e idx))⁻¹)) ∧
    ((∏ k, ∏ j : Fin (n k), (rC k + ηC k j)) = ∏ i, rNorm i) := by
  intro κ n rC ηC
  let eι : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let rs : List ℝ := List.ofFn (fun i : Fin (Fintype.card ι) ↦ rNorm (eι.symm i))
  obtain ⟨eFlat, heFlat⟩ := exists_equiv_flatten cs
  obtain ⟨ePerm, hePerm⟩ := exists_equiv_of_perm hperm
  let eFn : Fin rs.length ≃ Fin (Fintype.card ι) := finCongr (by simp [rs])
  let e : (Σ k : κ, Fin (n k)) ≃ ι := eFlat.trans (ePerm.trans (eFn.trans eι.symm))
  have he_val : ∀ idx : Σ k : κ, Fin (n k), rC idx.1 + ηC idx.1 idx.2 = rNorm (e idx) := by
    intro idx
    rw [show rC idx.1 + ηC idx.1 idx.2 = clusterCenter cs[idx.1] + clusterDeviation cs[idx.1] idx.2
      from rfl, clusterCenter_add_clusterDeviation]
    change cs[idx.1][idx.2] = _
    rw [heFlat idx, hePerm (eFlat idx)]
    change rs[(ePerm (eFlat idx)).val] = _
    rw [List.getElem_ofFn]
    refine congrArg (fun x ↦ rNorm (eι.symm x)) (Fin.ext rfl)
  have he_wt : ∀ idx : Σ k : κ, Fin (n k), clusteredFlatWeights rC ηC idx = (rNorm (e idx))⁻¹ := by
    intro idx
    rw [clusteredFlatWeights_apply, he_val idx]
  have hprod_eq : (∏ k, ∏ j : Fin (n k), (rC k + ηC k j)) = ∏ i, rNorm i := by
    have h1 : (∏ k, ∏ j : Fin (n k), (rC k + ηC k j)) =
        ∏ idx : Σ k : κ, Fin (n k), (rC idx.1 + ηC idx.1 idx.2) :=
      (Fintype.prod_sigma (f := fun idx : Σ k : κ, Fin (n k) ↦ rC idx.1 + ηC idx.1 idx.2)).symm
    rw [h1, Finset.prod_congr rfl fun idx _ ↦ he_val idx]
    exact e.prod_comp rNorm
  exact ⟨⟨e, he_val, he_wt⟩, hprod_eq⟩

/-- **End-to-end hierarchical clustering convergent series**: given any nonempty independent family
of `(0, 1]`-uniforms `X`, arbitrary positive weights `w₀`, P-values `p ∈ (0, 1]`, and clustering
radius `0 ≤ η₀`, let `rNorm` be the normalized inverse weights, `cs = hierarchicalCluster η₀ rs`
the resulting sorted clusters, and `τNorm` the rescaled threshold. Whenever every cluster satisfies
the convergence condition `∀ k j, |clusterDeviation cs[k] j| < clusterCenter cs[k]`, the exact
combined P-value `P(goodStat w₀ X ≤ goodTau w₀ p)` equals the convergent series of
`clusterSymCoeff (clusterDeviation cs[k]) (d k) * groupedTildeCDF τNorm ...`. -/
theorem hierarchicalCluster_hasSum_measureReal_goodStat
    {ι Ω : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace Ω] {P : Measure Ω}
    {X : ι → Ω → ℝ} {w₀ p : ι → ℝ} {η₀ : ℝ}
    (hw₀ : ∀ i, 0 < w₀ i) (hp : ∀ i, p i ∈ Ioc 0 1) (hη₀ : 0 ≤ η₀)
    (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (TauCeti.Probability.uniformMeasure 0 1) P)
    (hconv :
      let eι := Fintype.equivFin ι
      let rNorm := normalizeInvWeights fun i ↦ (w₀ i)⁻¹
      let rs := List.ofFn (fun i : Fin (Fintype.card ι) ↦ rNorm (eι.symm i))
      let cs := hierarchicalCluster η₀ rs
      ∀ (k : Fin cs.length) (j : Fin cs[k].length),
        |clusterDeviation cs[k] j| < clusterCenter cs[k]) :
    let eι := Fintype.equivFin ι
    let rNorm := normalizeInvWeights fun i ↦ (w₀ i)⁻¹
    let rs := List.ofFn (fun i : Fin (Fintype.card ι) ↦ rNorm (eι.symm i))
    let cs := hierarchicalCluster η₀ rs
    let τNorm := goodTau (fun i ↦ (rNorm i)⁻¹) p
    HasSum (fun d : Fin cs.length → ℕ ↦
        (∏ k, clusterSymCoeff (clusterDeviation cs[k]) (d k)) *
          groupedTildeCDF τNorm (fun k ↦ clusterCenter cs[k]) (fun k ↦ cs[k].length + d k))
      (P.real {ω | goodStat w₀ X ω ≤ goodTau w₀ p} / ∏ i, rNorm i) := by
  intro eι rNorm rs cs τNorm
  obtain ⟨⟨e, _, he_wt⟩, hprod_eq⟩ :=
    cluster_setup_aux rNorm cs (perm_flatten_hierarchicalCluster η₀ rs)
  have hc_pos : 0 < (Fintype.card ι : ℝ) / ∑ i, (w₀ i)⁻¹ :=
    div_pos (Nat.cast_pos.2 Fintype.card_pos)
      (Finset.sum_pos (fun i _ ↦ inv_pos.2 (hw₀ i)) Finset.univ_nonempty)
  have hw_eq : ∀ i, (rNorm i)⁻¹ = ((Fintype.card ι : ℝ) / ∑ j, (w₀ j)⁻¹)⁻¹ * w₀ i := by
    intro i
    simp only [rNorm, normalizeInvWeights_apply, div_eq_mul_inv, mul_inv]
    rw [inv_inv, inv_inv]
    ring
  have hrs_nonempty : rs ≠ [] := by
    intro hnil
    have := congrArg List.length hnil
    simp [rs] at this
  have hrs_pos : ∀ r ∈ rs, 0 < r := by
    intro r hr
    rw [List.mem_ofFn] at hr
    rcases hr with ⟨i, rfl⟩
    exact normalizeInvWeights_pos (fun j ↦ inv_pos.2 (hw₀ j)) (eι.symm i)
  have hcs_ne : cs ≠ [] := hierarchicalCluster_nonempty η₀ hrs_nonempty
  let _ : Nonempty (Fin cs.length) := ⟨⟨0, List.length_pos_iff.mpr hcs_ne⟩⟩
  have hn_pos : ∀ k : Fin cs.length, 0 < cs[k].length := fun k ↦
    length_pos_of_mem_hierarchicalCluster (List.getElem_mem k.isLt)
  have hr_pos : ∀ k : Fin cs.length, 0 < clusterCenter cs[k] := fun k ↦
    clusterCenter_pos_of_mem_hierarchicalCluster hrs_pos (List.getElem_mem k.isLt)
  have hinj : Function.Injective (fun k : Fin cs.length ↦ clusterCenter cs[k]) :=
    clusterCenter_injective_hierarchicalCluster hη₀ rs
  have hindep' : iIndepFun (fun idx : Σ k : Fin cs.length, Fin cs[k].length ↦ X (e idx)) P :=
    hindep.precomp e.injective
  have hlaw' : ∀ (k : Fin cs.length) (j : Fin cs[k].length),
      HasLaw (X (e ⟨k, j⟩)) (TauCeti.Probability.uniformMeasure 0 1) P :=
    fun k j ↦ hlaw (e ⟨k, j⟩)
  have hτ_mem : τNorm ∈ Ioc 0 1 := goodTau_mem_Ioc
    (fun i ↦ (inv_pos.2 (normalizeInvWeights_pos (fun j ↦ inv_pos.2 (hw₀ j)) i)).le) hp
  have hmain := hasSum_measureReal_goodStat_clusteredFlatWeights_eq_groupedTildeCDF
    (n := fun k ↦ cs[k].length) (r := fun k ↦ clusterCenter cs[k])
    (η := fun k ↦ clusterDeviation cs[k]) hn_pos hr_pos hinj hconv hindep' hlaw' hτ_mem
  have hwt_fun : clusteredFlatWeights (fun k ↦ clusterCenter cs[k])
      (fun k ↦ clusterDeviation cs[k]) = fun idx ↦ (rNorm (e idx))⁻¹ := funext he_wt
  have hset_eq : {ω | goodStat (clusteredFlatWeights (fun k ↦ clusterCenter cs[k])
        (fun k ↦ clusterDeviation cs[k])) (fun idx ↦ X (e idx)) ω ≤ τNorm} =
      {ω | goodStat (fun i ↦ (rNorm i)⁻¹) X ω ≤ τNorm} := by
    ext ω
    simp only [Set.mem_ofPred_eq, hwt_fun]
    rw [goodStat_equiv_comp e (fun i ↦ (rNorm i)⁻¹) X ω]
  have hscale : P.real {ω | goodStat (fun i ↦ (rNorm i)⁻¹) X ω ≤ τNorm} =
      P.real {ω | goodStat w₀ X ω ≤ goodTau w₀ p} := by
    have hfun : (fun i ↦ (rNorm i)⁻¹) =
        fun i ↦ ((Fintype.card ι : ℝ) / ∑ j, (w₀ j)⁻¹)⁻¹ * w₀ i := funext hw_eq
    have htau : τNorm = goodTau (fun i ↦ ((Fintype.card ι : ℝ) / ∑ j, (w₀ j)⁻¹)⁻¹ * w₀ i) p := by
      simp only [τNorm, hfun]
    rw [hfun, htau]
    exact measureReal_goodStat_le_goodTau_rpow hlaw (inv_pos.2 hc_pos) fun i ↦ (hp i).1
  rw [hprod_eq, hset_eq, hscale] at hmain
  exact hmain

/-- **End-to-end hierarchical clustering fourth-order bound**: under the same setup as
`hierarchicalCluster_hasSum_measureReal_goodStat`, if `0 < δ₀`, `∀ k, δ₀ < clusterCenter cs[k]`,
and all within-cluster deviations satisfy `|clusterDeviation cs[k] j| ≤ δ ≤ δ₀`, then the explicit
fourth-order approximation `(∏ i, rNorm i) * groupedTildeCDFFourthOrder τNorm rC nC ηC` is within
`(δ / δ₀) ^ 5 * ∏ k, ((rC k + δ₀) / (rC k - δ₀)) ^ nC k` of the exact combined P-value
`P(goodStat w₀ X ≤ goodTau w₀ p)`. -/
theorem hierarchicalCluster_norm_sub_fourthOrder_le
    {ι Ω : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace Ω] {P : Measure Ω}
    {X : ι → Ω → ℝ} {w₀ p : ι → ℝ} {η₀ δ δ₀ : ℝ}
    (hw₀ : ∀ i, 0 < w₀ i) (hp : ∀ i, p i ∈ Ioc 0 1) (hη₀ : 0 ≤ η₀)
    (hδ₀ : 0 < δ₀) (hδ_nn : 0 ≤ δ) (hδ_le : δ ≤ δ₀)
    (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (TauCeti.Probability.uniformMeasure 0 1) P)
    (hrδ₀ :
      let eι := Fintype.equivFin ι
      let rNorm := normalizeInvWeights fun i ↦ (w₀ i)⁻¹
      let rs := List.ofFn (fun i : Fin (Fintype.card ι) ↦ rNorm (eι.symm i))
      let cs := hierarchicalCluster η₀ rs
      ∀ k : Fin cs.length, δ₀ < clusterCenter cs[k])
    (hη_le :
      let eι := Fintype.equivFin ι
      let rNorm := normalizeInvWeights fun i ↦ (w₀ i)⁻¹
      let rs := List.ofFn (fun i : Fin (Fintype.card ι) ↦ rNorm (eι.symm i))
      let cs := hierarchicalCluster η₀ rs
      ∀ (k : Fin cs.length) (j : Fin cs[k].length), |clusterDeviation cs[k] j| ≤ δ) :
    let eι := Fintype.equivFin ι
    let rNorm := normalizeInvWeights fun i ↦ (w₀ i)⁻¹
    let rs := List.ofFn (fun i : Fin (Fintype.card ι) ↦ rNorm (eι.symm i))
    let cs := hierarchicalCluster η₀ rs
    let τNorm := goodTau (fun i ↦ (rNorm i)⁻¹) p
    ‖P.real {ω | goodStat w₀ X ω ≤ goodTau w₀ p} -
      (∏ i, rNorm i) * groupedTildeCDFFourthOrder (κ := Fin cs.length) τNorm
        (fun k ↦ clusterCenter cs[k]) (fun k ↦ cs[k].length)
        (fun k ↦ clusterDeviation cs[k])‖ ≤
      (δ / δ₀) ^ 5 *
        ∏ k : Fin cs.length,
          ((clusterCenter cs[k] + δ₀) / (clusterCenter cs[k] - δ₀)) ^ cs[k].length := by
  intro eι rNorm rs cs τNorm
  obtain ⟨⟨e, _, he_wt⟩, hprod_eq⟩ :=
    cluster_setup_aux rNorm cs (perm_flatten_hierarchicalCluster η₀ rs)
  have hc_pos : 0 < (Fintype.card ι : ℝ) / ∑ i, (w₀ i)⁻¹ :=
    div_pos (Nat.cast_pos.2 Fintype.card_pos)
      (Finset.sum_pos (fun i _ ↦ inv_pos.2 (hw₀ i)) Finset.univ_nonempty)
  have hw_eq : ∀ i, (rNorm i)⁻¹ = ((Fintype.card ι : ℝ) / ∑ j, (w₀ j)⁻¹)⁻¹ * w₀ i := by
    intro i
    simp only [rNorm, normalizeInvWeights_apply, div_eq_mul_inv, mul_inv]
    rw [inv_inv, inv_inv]
    ring
  have hrs_nonempty : rs ≠ [] := by
    intro hnil
    have := congrArg List.length hnil
    simp [rs] at this
  have hcs_ne : cs ≠ [] := hierarchicalCluster_nonempty η₀ hrs_nonempty
  let _ : Nonempty (Fin cs.length) := ⟨⟨0, List.length_pos_iff.mpr hcs_ne⟩⟩
  have hn_pos : ∀ k : Fin cs.length, 0 < cs[k].length := fun k ↦
    length_pos_of_mem_hierarchicalCluster (List.getElem_mem k.isLt)
  have hinj : Function.Injective (fun k : Fin cs.length ↦ clusterCenter cs[k]) :=
    clusterCenter_injective_hierarchicalCluster hη₀ rs
  have hsum : ∀ k : Fin cs.length, ∑ j : Fin cs[k].length, clusterDeviation cs[k] j = 0 :=
    fun k ↦ sum_clusterDeviation cs[k]
  have hindep' : iIndepFun (fun idx : Σ k : Fin cs.length, Fin cs[k].length ↦ X (e idx)) P :=
    hindep.precomp e.injective
  have hlaw' : ∀ (k : Fin cs.length) (j : Fin cs[k].length),
      HasLaw (X (e ⟨k, j⟩)) (TauCeti.Probability.uniformMeasure 0 1) P :=
    fun k j ↦ hlaw (e ⟨k, j⟩)
  have hτ_mem : τNorm ∈ Ioc 0 1 := goodTau_mem_Ioc
    (fun i ↦ (inv_pos.2 (normalizeInvWeights_pos (fun j ↦ inv_pos.2 (hw₀ j)) i)).le) hp
  have hmain := norm_sub_measureReal_goodStat_fourthOrder_le (n := fun k ↦ cs[k].length)
    (X := fun k j ↦ X (e ⟨k, j⟩)) (r := fun k ↦ clusterCenter cs[k])
    (η := fun k ↦ clusterDeviation cs[k]) hn_pos hinj hsum hδ₀ hrδ₀ hδ_nn hδ_le hη_le
    hindep' hlaw' hτ_mem
  have hwt_fun : clusteredFlatWeights (fun k ↦ clusterCenter cs[k])
      (fun k ↦ clusterDeviation cs[k]) = fun idx ↦ (rNorm (e idx))⁻¹ := funext he_wt
  have hset_eq : {ω | goodStat (clusteredFlatWeights (fun k ↦ clusterCenter cs[k])
        (fun k ↦ clusterDeviation cs[k])) (fun idx ↦ X (e idx)) ω ≤ τNorm} =
      {ω | goodStat (fun i ↦ (rNorm i)⁻¹) X ω ≤ τNorm} := by
    ext ω
    simp only [Set.mem_ofPred_eq, hwt_fun]
    rw [goodStat_equiv_comp e (fun i ↦ (rNorm i)⁻¹) X ω]
  have hscale : P.real {ω | goodStat (fun i ↦ (rNorm i)⁻¹) X ω ≤ τNorm} =
      P.real {ω | goodStat w₀ X ω ≤ goodTau w₀ p} := by
    have hfun : (fun i ↦ (rNorm i)⁻¹) =
        fun i ↦ ((Fintype.card ι : ℝ) / ∑ j, (w₀ j)⁻¹)⁻¹ * w₀ i := funext hw_eq
    have htau : τNorm = goodTau (fun i ↦ ((Fintype.card ι : ℝ) / ∑ j, (w₀ j)⁻¹)⁻¹ * w₀ i) p := by
      simp only [τNorm, hfun]
    rw [hfun, htau]
    exact measureReal_goodStat_le_goodTau_rpow hlaw (inv_pos.2 hc_pos) fun i ↦ (hp i).1
  rw [hprod_eq, hset_eq, hscale] at hmain
  exact hmain

end EndToEndProtocol

end Papers.arxiv_1011_6627

end
