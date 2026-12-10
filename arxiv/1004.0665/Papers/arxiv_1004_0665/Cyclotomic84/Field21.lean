/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frank Calegari, Kim Morrison, Noah Snyder,
   "Cyclotomic integers, fusion categories, and subfactors", arXiv:1004.0665 (v2),
   https://arxiv.org/abs/1004.0665, DOI: https://doi.org/10.1007/s00220-010-1136-2. Original
   paper copyright (c) 2010 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1004_0665.Cyclotomic84.Field7

import Mathlib.Data.Finset.Card

/-!
# Integers of `ℚ(ζ₂₁)` with small normalized trace

This file covers Lemma 7.0.3 to Lemma 7.0.6 of Calegari, Morrison, Snyder, *Cyclotomic integers,
fusion categories, and subfactors* (arXiv:1004.0665v2). Every integer of `ℚ(ζ₂₁)` is written as
`α = γ + δ * ζ₃` with `γ`, `δ` integers of `ℚ(ζ₇)`, and then
`2 * normTrace α = normTrace γ + normTrace δ + normTrace (γ - δ)`, which reduces the questions to
the classification in `ℚ(ζ₇)` (Lemma 7.0.1).

## Main results

* `normTrace_add_mul_zeta3`: the displayed identity for `normTrace (γ + δ * ζ₃)`.
* `field21_classification_of_normTrace_lt`: Lemma 7.0.3, the integers of `ℚ(ζ₂₁)` with
  `normTrace α < 17 / 6`, in four cases.
* `normTrace_bound21_case3`, `normTrace_bound21_case4`, `normTrace_bound21_case5`: the normalized
  traces `5 / 2`, `8 / 3`, `17 / 6` of the families in cases (3), (4), (5) of Lemma 7.0.3.
* `field21_eq_of_normTrace_lt_nine_fourths`: Corollary 7.0.4, if `normTrace α < 9 / 4` and
  `numRoots α ≥ 3` then `α = ± ζ₂₁ ^ r * (1 + ζ₇ ^ i + ζ₇ ^ j)`.
* `field21_numRoots_le_five_of_normTrace_lt`: Lemma 7.0.5, `normTrace α < 23 / 6` implies
  `numRoots α ≤ 5`.
* `field21_normTrace_of_numRoots_eq_two`: Lemma 7.0.6 in corrected form, `numRoots α = 2` implies
  `normTrace α ≥ 2`, `= 5 / 3` or `= 11 / 6`.
* `field21_normTrace_one_sub_zeta7_mul_zeta3`: `1 - ζ₇ * ζ₃` has `numRoots` 2 and normalized
  trace `11 / 6`.

## Differences from the paper

* Lemma 7.0.3 lists a fifth family `ζ₇ ^ i + ζ₇ ^ j + (ζ₇ ^ j + ζ₇ ^ k) * ζ₃` with `ℳ = 8 / 3`.
  Its normalized trace is `17 / 6` (in the proof, `γ - δ = ζ₇ ^ i - ζ₇ ^ k` has `ℳ = 7 / 3`, not
  `2`), so it does not satisfy the hypothesis, and it is a sum of three roots of unity in any
  case. The Lean statement has the remaining four cases.
* Corollary 7.0.4 is stated up to sign and a 21st root of unity, which the paper leaves implicit.
* Lemma 7.0.6 as printed (`ℳ(α) ≥ 2` or `ℳ(α) = 5 / 3`) misses the value `11 / 6`, attained by
  `1 - ζ₇ * ζ₃`; the Lean statement adds this third alternative.
-/

public section

open scoped BigOperators ComplexConjugate Real Polynomial
open Complex Polynomial

namespace Papers.arxiv_1004_0665

attribute [local instance] Complex.isCyclotomicExtension_cyclotomicIntermediateField

/-! ### The decomposition `α = γ + δ * ζ₃` over `ℚ(ζ₇)` -/

private lemma zeta7_mem_21 : zeta 7 ∈ Complex.cyclotomicIntermediateField 21 := by
  have h := Complex.cyclotomicIntermediateField_le_of_dvd (n := 21) (m := 7) (by norm_num)
    ⟨3, by norm_num⟩
  exact h zeta_mem_cyclotomicIntermediateField

private lemma zeta3_mem_21 : zeta 3 ∈ Complex.cyclotomicIntermediateField 21 := by
  have h := Complex.cyclotomicIntermediateField_le_of_dvd (n := 21) (m := 3) (by norm_num)
    ⟨7, by norm_num⟩
  exact h zeta_mem_cyclotomicIntermediateField

private lemma mem_21_of_mem_7 {x : ℂ} (hx : x ∈ Complex.cyclotomicIntermediateField 7) :
    x ∈ Complex.cyclotomicIntermediateField 21 :=
  Complex.cyclotomicIntermediateField_le_of_dvd (n := 21) (m := 7) (by norm_num) ⟨3, by norm_num⟩ hx

private lemma exists_zeta21_of_zeta3_zeta7 (a : Fin 3) (b : Fin 7) :
    ∃ r : Fin 21, zeta 3 ^ a.val * zeta 7 ^ b.val = zeta 21 ^ r.val := by
  have h3 : zeta 3 = zeta 21 ^ 7 := (zeta_mul_pow_left_field (by norm_num) (by norm_num)).symm
  have h7 : zeta 7 = zeta 21 ^ 3 := (zeta_mul_pow_left_field (by norm_num) (by norm_num)).symm
  refine ⟨⟨(7 * a.val + 3 * b.val) % 21, Nat.mod_lt _ (by norm_num)⟩, ?_⟩
  rw [h3, h7, ← pow_mul, ← pow_mul, ← pow_add, zeta_pow_mod_field]

/-- For algebraic integers `γ`, `δ` of `ℚ(ζ₇)`,
`2 * normTrace (γ + δ * ζ₃) = normTrace γ + normTrace δ + normTrace (γ - δ)`. This is the
identity at the start of the proof of Lemma 7.0.3. -/
lemma normTrace_add_mul_zeta3 {γ δ : ℂ}
    (hγi : IsIntegral ℤ γ) (hγm : γ ∈ Complex.cyclotomicIntermediateField 7)
    (hδi : IsIntegral ℤ δ) (hδm : δ ∈ Complex.cyclotomicIntermediateField 7) :
    2 * normTrace (γ + δ * zeta 3) = normTrace γ + normTrace δ + normTrace (γ - δ) := by
  set β : ℂ := γ + δ * zeta 3
  have hint : IsIntegral ℤ β :=
    hγi.add (hδi.mul (isRootOfUnity_zeta (N := 3) (by norm_num)).isIntegral)
  have hmem : β ∈ Complex.cyclotomicIntermediateField (3 * 7) :=
    add_mem (mem_21_of_mem_7 hγm) (mul_mem (mem_21_of_mem_7 hδm) zeta3_mem_21)
  obtain ⟨α, hα, hβ, hnt⟩ :=
    exists_decomp_prime_coprime (p := 3) (M := 7) Nat.prime_three (by norm_num) (by decide) hint
      hmem
  let g : Fin 3 → ℂ := ![γ, δ, 0]
  have hβg : β = ∑ r : Fin 3, g r * zeta 3 ^ r.val := by
    rw [Fin.sum_univ_three]
    simp [g, β]
  have hdiff : ∑ r : Fin 3, (α r - g r) * zeta 3 ^ r.val = 0 := by
    have : ∑ r : Fin 3, (α r - g r) * zeta 3 ^ r.val =
        (∑ r : Fin 3, α r * zeta 3 ^ r.val) - ∑ r : Fin 3, g r * zeta 3 ^ r.val := by
      simp only [sub_mul, Finset.sum_sub_distrib]
    rw [this, ← hβ, ← hβg, sub_self]
  have hg7 : ∀ r : Fin 3, g r ∈ Complex.cyclotomicIntermediateField 7 := fun r => by
    fin_cases r
    · exact hγm
    · exact hδm
    · exact zero_mem _
  have hconst := eq_of_sum_mul_zeta_prime_eq_zero (p := 3) (M := 7) Nat.prime_three (by norm_num)
    (by decide) (fun r => sub_mem (hα r).right (hg7 r)) hdiff
  have h01 : α 0 - α 1 = γ - δ := by
    have h := hconst 0 1; simp only [g, Matrix.cons_val_zero, Matrix.cons_val_one] at h
    linear_combination h
  have h02 : α 0 - α 2 = γ := by
    have h := hconst 0 2; simp only [g, Matrix.cons_val_zero, Matrix.cons_val] at h
    linear_combination h
  have h12 : α 1 - α 2 = δ := by
    have h := hconst 1 2; simp only [g, Matrix.cons_val_one, Matrix.cons_val] at h
    linear_combination h
  have hγc : IsCyclotomicInt γ := isCyclotomicInt_of_mem (by norm_num) hγi hγm
  have hδc : IsCyclotomicInt δ := isCyclotomicInt_of_mem (by norm_num) hδi hδm
  have h10 : normTrace (α 1 - α 0) = normTrace (γ - δ) := by
    have : α 1 - α 0 = -(γ - δ) := by linear_combination -h01
    rw [this, normTrace_neg (hγc.sub hδc)]
  have h20 : normTrace (α 2 - α 0) = normTrace γ := by
    have : α 2 - α 0 = -γ := by linear_combination -h02
    rw [this, normTrace_neg hγc]
  have h21 : normTrace (α 2 - α 1) = normTrace δ := by
    have : α 2 - α 1 = -δ := by linear_combination -h12
    rw [this, normTrace_neg hδc]
  rw [Fin.sum_univ_three] at hnt
  simp only [Fin.sum_univ_three, sub_self, normTrace_zero, h01, h02, h12, h10, h20, h21] at hnt
  have h4 : (2 : ℝ) * (((3 : ℕ) : ℝ) - 1) = 4 := by norm_num
  rw [h4] at hnt
  linarith

private lemma exists_decomp_21_sorted {α : ℂ} (hint : IsIntegral ℤ α)
    (hmem : α ∈ Complex.cyclotomicIntermediateField 21) :
    ∃ (k : Fin 3) (γ δ ω : ℂ),
      (ω = zeta 3 ∨ ω = zeta 3 ^ 2) ∧
      IsIntegral ℤ γ ∧ γ ∈ Complex.cyclotomicIntermediateField 7 ∧
      IsIntegral ℤ δ ∧ δ ∈ Complex.cyclotomicIntermediateField 7 ∧
      zeta 3 ^ k.val * α = γ + δ * ω ∧
      normTrace δ ≤ normTrace γ ∧
      normTrace γ ≤ normTrace (γ - δ) ∧
      2 * normTrace α = normTrace γ + normTrace δ + normTrace (γ - δ) := by
  have hmem37 : α ∈ Complex.cyclotomicIntermediateField (3 * 7) := hmem
  obtain ⟨c, hc, hα, _⟩ :=
    exists_decomp_prime_coprime (p := 3) (M := 7) Nat.prime_three (by norm_num) (by decide) hint
      hmem37
  set γ0 : ℂ := c 0 - c 2
  set δ0 : ℂ := c 1 - c 2
  have hγ0i : IsIntegral ℤ γ0 := (hc 0).left.sub (hc 2).left
  have hγ0m : γ0 ∈ Complex.cyclotomicIntermediateField 7 := sub_mem (hc 0).right (hc 2).right
  have hδ0i : IsIntegral ℤ δ0 := (hc 1).left.sub (hc 2).left
  have hδ0m : δ0 ∈ Complex.cyclotomicIntermediateField 7 := sub_mem (hc 1).right (hc 2).right
  have hα0 : α = γ0 + δ0 * zeta 3 := by
    rw [hα, Fin.sum_univ_three]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_one, pow_one, Fin.val_two, γ0, δ0]
    linear_combination c 2 * zeta3_sq_add_zeta3_add_one
  have hαc : IsCyclotomicInt α := isCyclotomicInt_of_mem (by norm_num) hint hmem
  have hγ0c : IsCyclotomicInt γ0 := isCyclotomicInt_of_mem (by norm_num) hγ0i hγ0m
  have hδ0c : IsCyclotomicInt δ0 := isCyclotomicInt_of_mem (by norm_num) hδ0i hδ0m
  have hstep : ∀ (k : Fin 3) (g d : ℂ),
      IsIntegral ℤ g → g ∈ Complex.cyclotomicIntermediateField 7 →
      IsIntegral ℤ d → d ∈ Complex.cyclotomicIntermediateField 7 →
      zeta 3 ^ k.val * α = g + d * zeta 3 →
      normTrace d ≤ normTrace g → normTrace d ≤ normTrace (g - d) →
      ∃ (k' : Fin 3) (γ δ ω : ℂ),
        (ω = zeta 3 ∨ ω = zeta 3 ^ 2) ∧
        IsIntegral ℤ γ ∧ γ ∈ Complex.cyclotomicIntermediateField 7 ∧
        IsIntegral ℤ δ ∧ δ ∈ Complex.cyclotomicIntermediateField 7 ∧
        zeta 3 ^ k'.val * α = γ + δ * ω ∧
        normTrace δ ≤ normTrace γ ∧
        normTrace γ ≤ normTrace (γ - δ) ∧
        2 * normTrace α = normTrace γ + normTrace δ + normTrace (γ - δ) := by
    intro k g d hgi hgm hdi hdm hgd hdg hdgsub
    have hnt_gd : 2 * normTrace α = normTrace g + normTrace d + normTrace (g - d) := by
      have hr : normTrace (zeta 3 ^ k.val * α) = normTrace α :=
        normTrace_mul_rootOfUnity hαc ((isRootOfUnity_zeta (N := 3) (by norm_num)).pow k.val)
      rw [← hr, hgd]
      exact normTrace_add_mul_zeta3 hgi hgm hdi hdm
    by_cases hle : normTrace g ≤ normTrace (g - d)
    · exact ⟨k, g, d, zeta 3, Or.inl rfl, hgi, hgm, hdi, hdm, hgd, hdg, hle, hnt_gd⟩
    · push Not at hle
      have hdc : IsCyclotomicInt d := isCyclotomicInt_of_mem (by norm_num) hdi hdm
      refine ⟨k, g - d, -d, zeta 3 ^ 2, Or.inr rfl, hgi.sub hdi, sub_mem hgm hdm,
        hdi.neg, neg_mem hdm, ?_, ?_, ?_, ?_⟩
      · rw [hgd]; linear_combination d * zeta3_sq_add_zeta3_add_one
      · rw [normTrace_neg hdc]; exact hdgsub
      · rw [show g - d - (-d) = g by ring]; exact hle.le
      · rw [show g - d - (-d) = g by ring, normTrace_neg hdc]; linarith
  by_cases h1 : normTrace δ0 ≤ normTrace γ0 ∧ normTrace δ0 ≤ normTrace (γ0 - δ0)
  · exact hstep 0 γ0 δ0 hγ0i hγ0m hδ0i hδ0m (by simpa using hα0) h1.left h1.right
  · by_cases h2 : normTrace γ0 ≤ normTrace δ0 ∧ normTrace γ0 ≤ normTrace (γ0 - δ0)
    · have heq : zeta 3 ^ (2 : Fin 3).val * α = (δ0 - γ0) + (-γ0) * zeta 3 := by
        rw [hα0]
        have hv : (2 : Fin 3).val = 2 := rfl
        rw [hv]
        have h3 : zeta 3 ^ 3 = 1 := zeta_pow_self 3
        linear_combination γ0 * zeta3_sq_add_zeta3_add_one + δ0 * h3
      have hsub1 : (δ0 - γ0) - (-γ0) = δ0 := by ring
      have hnt_sub : normTrace (δ0 - γ0) = normTrace (γ0 - δ0) := by
        rw [show δ0 - γ0 = -(γ0 - δ0) by ring, normTrace_neg (hγ0c.sub hδ0c)]
      exact hstep 2 (δ0 - γ0) (-γ0) (hδ0i.sub hγ0i) (sub_mem hδ0m hγ0m) hγ0i.neg (neg_mem hγ0m)
        heq (by rw [normTrace_neg hγ0c, hnt_sub]; exact h2.right)
        (by rw [normTrace_neg hγ0c, hsub1]; exact h2.left)
    · have h3 : normTrace (γ0 - δ0) ≤ normTrace γ0 ∧ normTrace (γ0 - δ0) ≤ normTrace δ0 := by
        have hlt1 : normTrace γ0 < normTrace δ0 ∨ normTrace (γ0 - δ0) < normTrace δ0 := by
          by_contra hc; push Not at hc; exact h1 hc
        have hlt2 : normTrace δ0 < normTrace γ0 ∨ normTrace (γ0 - δ0) < normTrace γ0 := by
          by_contra hc; push Not at hc; exact h2 hc
        rcases hlt1 with ha | ha <;> rcases hlt2 with hb | hb <;> constructor <;> linarith
      have heq : zeta 3 ^ (1 : Fin 3).val * α = (-δ0) + (γ0 - δ0) * zeta 3 := by
        rw [hα0]
        have hv : (1 : Fin 3).val = 1 := rfl
        rw [hv]
        linear_combination δ0 * zeta3_sq_add_zeta3_add_one
      have hsub1 : (-δ0) - (γ0 - δ0) = -γ0 := by ring
      exact hstep 1 (-δ0) (γ0 - δ0) hδ0i.neg (neg_mem hδ0m) (hγ0i.sub hδ0i) (sub_mem hγ0m hδ0m)
        heq (by rw [normTrace_neg hδ0c]; exact h3.right)
        (by rw [hsub1, normTrace_neg hγ0c]; exact h3.left)

/-! ### Consequences of Lemma 7.0.1 for the components `γ`, `δ` -/

private lemma normTrace_bound7_vals {x : ℂ} (hi : IsIntegral ℤ x)
    (hm : x ∈ Complex.cyclotomicIntermediateField 7) (hM : normTrace x < 4) :
    normTrace x = 0 ∨ normTrace x = 1 ∨ normTrace x = 5 / 3 ∨
    normTrace x = 2 ∨ normTrace x = 7 / 3 ∨ normTrace x = 10 / 3 := by
  obtain ⟨_, _, _, hc⟩ := field7_classification_of_normTrace_le_four hi hm hM.le
  rcases hc with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, _, _, _, h⟩ |
    ⟨_, _, _, _, _, _, h⟩ | ⟨_, h⟩ | ⟨_, _, _, _, _, _, _, _, _, _, h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
  · linarith
  · linarith

private lemma eq_pm_zeta7_of_normTrace_one {x : ℂ} (hi : IsIntegral ℤ x)
    (hm : x ∈ Complex.cyclotomicIntermediateField 7) (hM : normTrace x = 1) :
    ∃ (ε : ℂ) (a : Fin 7), (ε = 1 ∨ ε = -1) ∧ x = ε * zeta 7 ^ a.val := by
  obtain ⟨ε, r, hε, hc⟩ := field7_classification_of_normTrace_le_four hi hm (by linarith)
  rcases hc with ⟨_, h⟩ | ⟨h1, _⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, _, _, _, h⟩ |
    ⟨_, _, _, _, _, _, h⟩ | ⟨_, h⟩ | ⟨_, _, _, _, _, _, _, _, _, _, h⟩
  · linarith
  · refine ⟨ε, -r, hε, ?_⟩
    have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
    calc x = (ε * ε) * (zeta 7 ^ (-r).val * zeta 7 ^ r.val) * x := by
            rw [hε2, zeta_pow_neg_fin, one_mul, one_mul]
      _ = ε * zeta 7 ^ (-r).val * (ε * zeta 7 ^ r.val * x) := by ring
      _ = ε * zeta 7 ^ (-r).val := by rw [h1, mul_one]
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith

private lemma eq_sum_two_of_normTrace_five_thirds {x : ℂ} (hi : IsIntegral ℤ x)
    (hm : x ∈ Complex.cyclotomicIntermediateField 7) (hM : normTrace x = 5 / 3) :
    ∃ (ε : ℂ) (S : Finset (Fin 7)), (ε = 1 ∨ ε = -1) ∧ S.card = 2 ∧
      x = ε * ∑ r ∈ S, zeta 7 ^ r.val := by
  obtain ⟨ε, r, hε, hc⟩ := field7_classification_of_normTrace_le_four hi hm (by linarith)
  rcases hc with ⟨_, h⟩ | ⟨_, h⟩ | ⟨i, hi0, h2, _⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, _, _, _, h⟩ |
    ⟨_, _, _, _, _, _, h⟩ | ⟨_, h⟩ | ⟨_, _, _, _, _, _, _, _, _, _, h⟩
  · linarith
  · linarith
  · have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
    have hne : -r ≠ i - r := fun h => hi0 (by
      have := congrArg (· + r) h; simpa using this.symm)
    refine ⟨ε, {-r, i - r}, hε, Finset.card_pair hne, ?_⟩
    rw [Finset.sum_pair hne]
    calc x = (ε * ε) * (zeta 7 ^ (-r).val * zeta 7 ^ r.val) * x := by
            rw [hε2, zeta_pow_neg_fin, one_mul, one_mul]
      _ = ε * (zeta 7 ^ (-r).val * (ε * zeta 7 ^ r.val * x)) := by ring
      _ = ε * (zeta 7 ^ (-r).val * (1 + zeta 7 ^ i.val)) := by rw [h2]
      _ = ε * (zeta 7 ^ (-r).val + zeta 7 ^ (i - r).val) := by
            rw [mul_add, mul_one, zeta_pow_add_fin, neg_add_eq_sub]
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith

private lemma eq_sum_three_of_normTrace_two {x : ℂ} (hi : IsIntegral ℤ x)
    (hm : x ∈ Complex.cyclotomicIntermediateField 7) (hM : normTrace x = 2) :
    ∃ (ε : ℂ) (S : Finset (Fin 7)), (ε = 1 ∨ ε = -1) ∧ S.card = 3 ∧
      x = ε * ∑ r ∈ S, zeta 7 ^ r.val := by
  obtain ⟨ε, r, hε, hc⟩ := field7_classification_of_normTrace_le_four hi hm (by linarith)
  rcases hc with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ |
    ⟨i, j, hi0, hj0, hij, h4, _⟩ | ⟨_, _, _, _, _, _, h⟩ | ⟨_, h⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, h⟩
  · linarith
  · linarith
  · linarith
  · linarith
  · have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
    have h1 : -r ≠ i - r := fun h => hi0 (by
      have := congrArg (· + r) h; simpa using this.symm)
    have h2 : -r ≠ j - r := fun h => hj0 (by
      have := congrArg (· + r) h; simpa using this.symm)
    have h3 : i - r ≠ j - r := fun h => hij (sub_left_injective h)
    refine ⟨ε, {-r, i - r, j - r}, hε, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem (by simp [h1, h2]), Finset.card_pair h3]
    · rw [Finset.sum_insert (by simp [h1, h2]), Finset.sum_pair h3]
      have hmul : zeta 7 ^ (-r).val * (1 + zeta 7 ^ i.val + zeta 7 ^ j.val) =
          zeta 7 ^ (-r).val + (zeta 7 ^ (i - r).val + zeta 7 ^ (j - r).val) := by
        calc zeta 7 ^ (-r).val * (1 + zeta 7 ^ i.val + zeta 7 ^ j.val)
            = zeta 7 ^ (-r).val + (zeta 7 ^ (-r).val * zeta 7 ^ i.val +
                zeta 7 ^ (-r).val * zeta 7 ^ j.val) := by ring
          _ = zeta 7 ^ (-r).val + (zeta 7 ^ (i - r).val + zeta 7 ^ (j - r).val) := by
                rw [zeta_pow_add_fin, zeta_pow_add_fin, neg_add_eq_sub, neg_add_eq_sub]
      calc x = (ε * ε) * (zeta 7 ^ (-r).val * zeta 7 ^ r.val) * x := by
              rw [hε2, zeta_pow_neg_fin, one_mul, one_mul]
        _ = ε * (zeta 7 ^ (-r).val * (ε * zeta 7 ^ r.val * x)) := by ring
        _ = ε * (zeta 7 ^ (-r).val * (1 + zeta 7 ^ i.val + zeta 7 ^ j.val)) := by rw [h4]
        _ = ε * (zeta 7 ^ (-r).val + (zeta 7 ^ (i - r).val + zeta 7 ^ (j - r).val)) := by
              rw [hmul]
  · linarith
  · linarith
  · linarith

private lemma numRoots_le_two_of_normTrace_seven_thirds {x : ℂ} (hi : IsIntegral ℤ x)
    (hm : x ∈ Complex.cyclotomicIntermediateField 7) (hM : normTrace x = 7 / 3) :
    numRoots x ≤ 2 := by
  obtain ⟨ε, r, hε, hc⟩ := field7_classification_of_normTrace_le_four hi hm (by linarith)
  have hcyc : IsCyclotomicInt x := isCyclotomicInt_of_mem (by norm_num) hi hm
  have hrot : IsRootOfUnity (ε * zeta 7 ^ r.val) := isRootOfUnity_pm_zeta (by norm_num) hε r
  have hnr : numRoots (ε * zeta 7 ^ r.val * x) = numRoots x := numRoots_mul_rootOfUnity hcyc hrot
  rcases hc with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, _, h⟩ | ⟨i, _, h3, _⟩ | ⟨_, _, _, _, _, _, h⟩ |
    ⟨_, _, _, _, _, _, h⟩ | ⟨_, h⟩ | ⟨_, _, _, _, _, _, _, _, _, _, h⟩
  · linarith
  · linarith
  · linarith
  · have := numRoots_le_two_of_add isRootOfUnity_one
      ((isRootOfUnity_zeta (N := 7) (by norm_num)).pow i.val).neg
    rw [← sub_eq_add_neg, ← h3, hnr] at this
    exact this
  · linarith
  · linarith
  · linarith
  · linarith

private lemma numRoots_le_two_of_normTrace_lt_two_7 {x : ℂ} (hi : IsIntegral ℤ x)
    (hm : x ∈ Complex.cyclotomicIntermediateField 7) (hM : normTrace x < 2) :
    numRoots x ≤ 2 := by
  by_contra h
  have h3 : 3 ≤ numRoots x := by omega
  linarith [two_le_normTrace_of_three_le_numRoots_7 hi hm h3]

/-! ### Lemma 7.0.3: integers of `ℚ(ζ₂₁)` with `normTrace α < 17 / 6` -/

/-- Case (3) of Lemma 7.0.3: `ζ₇ ^ i + ζ₇ ^ j + ζ₇ ^ k - ζ₃`, with `i`, `j`, `k` distinct and
nonzero, has normalized trace `5 / 2`. -/
lemma normTrace_bound21_case3 {i j k : Fin 7}
    (hi : i ≠ 0) (hj : j ≠ 0) (hk : k ≠ 0) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    normTrace (zeta 7 ^ i.val + zeta 7 ^ j.val + zeta 7 ^ k.val - zeta 3) = 5 / 2 := by
  set S : Finset (Fin 7) := {i, j, k}
  have hScard : S.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hij, hik]), Finset.card_pair hjk]
  have hSsum : ∑ r ∈ S, zeta 7 ^ r.val = zeta 7 ^ i.val + zeta 7 ^ j.val + zeta 7 ^ k.val := by
    rw [Finset.sum_insert (by simp [hij, hik]), Finset.sum_pair hjk]; ring
  set γ : ℂ := ∑ r ∈ S, zeta 7 ^ r.val
  have hγi : IsIntegral ℤ γ :=
    IsIntegral.sum _ fun r _ => ((isRootOfUnity_zeta (N := 7) (by norm_num)).pow r.val).isIntegral
  have hγm : γ ∈ Complex.cyclotomicIntermediateField 7 :=
    sum_mem fun r _ => pow_mem zeta_mem_cyclotomicIntermediateField _
  have h0S : (0 : Fin 7) ∉ S := by simp [S, hi.symm, hj.symm, hk.symm]
  have heq : zeta 7 ^ i.val + zeta 7 ^ j.val + zeta 7 ^ k.val - zeta 3 = γ + (-1) * zeta 3 := by
    rw [hSsum]; ring
  rw [heq]
  have hnt := normTrace_add_mul_zeta3 hγi hγm isIntegral_one.neg (neg_mem (one_mem _))
  have hMγ : normTrace γ = 2 := by
    rw [normTrace_indicator_fin7 S, hScard]; norm_num
  have hMδ : normTrace (-1 : ℂ) = 1 := normTrace_rootOfUnity isRootOfUnity_neg_one
  have hMsub : normTrace (γ - (-1)) = 2 := by
    have hS0 : γ - (-1) = ∑ r ∈ insert (0 : Fin 7) S, zeta 7 ^ r.val := by
      rw [Finset.sum_insert h0S, Fin.val_zero, pow_zero]; ring
    rw [hS0, normTrace_indicator_fin7, Finset.card_insert_of_notMem h0S, hScard]
    norm_num
  linarith

/-- Case (4) of Lemma 7.0.3: `1 + ζ₇ ^ i - (ζ₇ ^ j + ζ₇ ^ k) * ζ₃`, with `i`, `j`, `k` distinct
and nonzero, has normalized trace `8 / 3`. -/
lemma normTrace_bound21_case4 {i j k : Fin 7}
    (hi : i ≠ 0) (hj : j ≠ 0) (hk : k ≠ 0) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    normTrace (1 + zeta 7 ^ i.val - (zeta 7 ^ j.val + zeta 7 ^ k.val) * zeta 3) = 8 / 3 := by
  set S : Finset (Fin 7) := {0, i}
  set T : Finset (Fin 7) := {j, k}
  have hScard : S.card = 2 := Finset.card_pair hi.symm
  have hTcard : T.card = 2 := Finset.card_pair hjk
  have hdisj : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro x hx hT
    simp only [S, T, Finset.mem_insert, Finset.mem_singleton] at hx hT
    rcases hx with rfl | rfl <;> rcases hT with rfl | rfl <;> tauto
  set γ : ℂ := ∑ r ∈ S, zeta 7 ^ r.val
  set δ : ℂ := -(∑ r ∈ T, zeta 7 ^ r.val)
  have hγi : IsIntegral ℤ γ :=
    IsIntegral.sum _ fun r _ => ((isRootOfUnity_zeta (N := 7) (by norm_num)).pow r.val).isIntegral
  have hγm : γ ∈ Complex.cyclotomicIntermediateField 7 :=
    sum_mem fun r _ => pow_mem zeta_mem_cyclotomicIntermediateField _
  have hδi : IsIntegral ℤ δ :=
    (IsIntegral.sum _ fun r _ =>
      ((isRootOfUnity_zeta (N := 7) (by norm_num)).pow r.val).isIntegral).neg
  have hδm : δ ∈ Complex.cyclotomicIntermediateField 7 :=
    neg_mem (sum_mem fun r _ => pow_mem zeta_mem_cyclotomicIntermediateField _)
  have heq : 1 + zeta 7 ^ i.val - (zeta 7 ^ j.val + zeta 7 ^ k.val) * zeta 3 =
      γ + δ * zeta 3 := by
    simp only [γ, δ, S, T, Finset.sum_pair hi.symm, Finset.sum_pair hjk, Fin.val_zero, pow_zero]
    ring
  rw [heq]
  have hnt := normTrace_add_mul_zeta3 hγi hγm hδi hδm
  have hMγ : normTrace γ = 5 / 3 := by rw [normTrace_indicator_fin7 S, hScard]; norm_num
  have hMδ : normTrace δ = 5 / 3 := by
    have hTc : IsCyclotomicInt (∑ r ∈ T, zeta 7 ^ r.val) :=
      isCyclotomicInt_of_mem (by norm_num)
        (IsIntegral.sum _ fun r _ =>
          ((isRootOfUnity_zeta (N := 7) (by norm_num)).pow r.val).isIntegral)
        (sum_mem fun r _ => pow_mem zeta_mem_cyclotomicIntermediateField _)
    rw [show δ = -(∑ r ∈ T, zeta 7 ^ r.val) from rfl, normTrace_neg hTc,
      normTrace_indicator_fin7 T, hTcard]
    norm_num
  have hMsub : normTrace (γ - δ) = 2 := by
    have hun : γ - δ = ∑ r ∈ S ∪ T, zeta 7 ^ r.val := by
      rw [Finset.sum_union hdisj]; simp only [γ, δ]; ring
    rw [hun, normTrace_indicator_fin7, Finset.card_union_of_disjoint hdisj, hScard, hTcard]
    norm_num
  linarith

/-- Case (5) of Lemma 7.0.3 (which is case (3) of Lemma 7.0.8):
`ζ₇ ^ i + ζ₇ ^ j + (ζ₇ ^ j + ζ₇ ^ k) * ζ₃`, with `i`, `j`, `k` distinct, has normalized trace
`17 / 6` and `numRoots` at most `3`. The paper prints the value `8 / 3`; the correct value
`17 / 6` means this family lies outside the range `normTrace α < 17 / 6` of both lemmas. -/
theorem normTrace_bound21_case5 {i j k : Fin 7} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    let α := zeta 7 ^ i.val + zeta 7 ^ j.val + (zeta 7 ^ j.val + zeta 7 ^ k.val) * zeta 3
    normTrace α = 17 / 6 ∧ numRoots α ≤ 3 := by
  set γ : ℂ := ∑ r ∈ ({i, j} : Finset (Fin 7)), zeta 7 ^ r.val
  set δ : ℂ := ∑ r ∈ ({j, k} : Finset (Fin 7)), zeta 7 ^ r.val
  have hγeq : γ = zeta 7 ^ i.val + zeta 7 ^ j.val := Finset.sum_pair hij
  have hδeq : δ = zeta 7 ^ j.val + zeta 7 ^ k.val := Finset.sum_pair hjk
  have hγi : IsIntegral ℤ γ :=
    IsIntegral.sum _ fun r _ => ((isRootOfUnity_zeta (N := 7) (by norm_num)).pow r.val).isIntegral
  have hγm : γ ∈ Complex.cyclotomicIntermediateField 7 :=
    sum_mem fun r _ => pow_mem zeta_mem_cyclotomicIntermediateField _
  have hδi : IsIntegral ℤ δ :=
    IsIntegral.sum _ fun r _ => ((isRootOfUnity_zeta (N := 7) (by norm_num)).pow r.val).isIntegral
  have hδm : δ ∈ Complex.cyclotomicIntermediateField 7 :=
    sum_mem fun r _ => pow_mem zeta_mem_cyclotomicIntermediateField _
  constructor
  · have hnt := normTrace_add_mul_zeta3 hγi hγm hδi hδm
    rw [hγeq, hδeq] at hnt
    have hMγ : normTrace (zeta 7 ^ i.val + zeta 7 ^ j.val) = 5 / 3 := by
      rw [← hγeq, normTrace_indicator_fin7, Finset.card_pair hij]; norm_num
    have hMδ : normTrace (zeta 7 ^ j.val + zeta 7 ^ k.val) = 5 / 3 := by
      rw [← hδeq, normTrace_indicator_fin7, Finset.card_pair hjk]; norm_num
    have hMsub : normTrace (zeta 7 ^ i.val + zeta 7 ^ j.val -
        (zeta 7 ^ j.val + zeta 7 ^ k.val)) = 7 / 3 := by
      have heq : zeta 7 ^ i.val + zeta 7 ^ j.val - (zeta 7 ^ j.val + zeta 7 ^ k.val) =
          (∑ r ∈ ({i} : Finset (Fin 7)), zeta 7 ^ r.val) -
          ∑ r ∈ ({k} : Finset (Fin 7)), zeta 7 ^ r.val := by
        simp only [Finset.sum_singleton]; ring
      rw [heq, normTrace_sub_indicators_fin7]
      have h1 : (({k} : Finset (Fin 7)) \ {i}).card = 1 := by
        rw [Finset.sdiff_singleton_eq_erase,
          Finset.erase_eq_of_notMem (by simp only [Finset.mem_singleton]; exact hik),
          Finset.card_singleton]
      have h2 : (({i} : Finset (Fin 7)) \ {k}).card = 1 := by
        rw [Finset.sdiff_singleton_eq_erase,
          Finset.erase_eq_of_notMem (by simp only [Finset.mem_singleton]; exact hik.symm),
          Finset.card_singleton]
      rw [h1, h2]; norm_num
    linarith
  · have h3 : zeta 7 ^ i.val + zeta 7 ^ j.val + (zeta 7 ^ j.val + zeta 7 ^ k.val) * zeta 3 =
        zeta 7 ^ i.val + (-(zeta 7 ^ j.val * zeta 3 ^ 2)) + zeta 7 ^ k.val * zeta 3 := by
      linear_combination zeta 7 ^ j.val * zeta3_sq_add_zeta3_add_one
    rw [h3]
    exact numRoots_le_three_of_add
      ((isRootOfUnity_zeta (N := 7) (by norm_num)).pow i.val)
      (((isRootOfUnity_zeta (N := 7) (by norm_num)).pow j.val).mul
        ((isRootOfUnity_zeta (N := 3) (by norm_num)).pow 2)).neg
      (((isRootOfUnity_zeta (N := 7) (by norm_num)).pow k.val).mul
        (isRootOfUnity_zeta (N := 3) (by norm_num)))

private lemma bound21_case3_from_omega {α : ℂ} {k : Fin 3} {ω : ℂ}
    (hω : ω = zeta 3 ∨ ω = zeta 3 ^ 2)
    {i j l : Fin 7} (hi : i ≠ 0) (hj : j ≠ 0) (hl : l ≠ 0)
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    {ε : ℂ} (hε : ε = 1 ∨ ε = -1) {r7 : Fin 7}
    (heq : ε * zeta 7 ^ r7.val * (zeta 3 ^ k.val * α) =
      zeta 7 ^ i.val + zeta 7 ^ j.val + zeta 7 ^ l.val - ω) :
    ∃ (ε' : ℂ) (r : Fin 21), (ε' = 1 ∨ ε' = -1) ∧
      ∃ a b c : Fin 7, a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
        ε' * zeta 21 ^ r.val * α = zeta 7 ^ a.val + zeta 7 ^ b.val + zeta 7 ^ c.val - zeta 3 ∧
        normTrace α = 5 / 2 := by
  obtain ⟨r21, hr21⟩ := exists_zeta21_of_zeta3_zeta7 k r7
  have hαc : IsCyclotomicInt α := by
    have hmul : ε * zeta 21 ^ r21.val * α =
        zeta 7 ^ i.val + zeta 7 ^ j.val + zeta 7 ^ l.val - ω := by
      rw [← hr21]; linear_combination heq
    have hωr : IsRootOfUnity ω := by
      rcases hω with rfl | rfl
      · exact isRootOfUnity_zeta (N := 3) (by norm_num)
      · exact (isRootOfUnity_zeta (N := 3) (by norm_num)).pow 2
    have hz7c : ∀ m : Fin 7, IsCyclotomicInt (zeta 7 ^ m.val) := fun m =>
      IsCyclotomicInt.of_isRootOfUnity ((isRootOfUnity_zeta (N := 7) (by norm_num)).pow m.val)
    have hrhs : IsCyclotomicInt (zeta 7 ^ i.val + zeta 7 ^ j.val + zeta 7 ^ l.val - ω) :=
      (((hz7c i).add (hz7c j)).add (hz7c l)).sub (IsCyclotomicInt.of_isRootOfUnity hωr)
    have hrot := isRootOfUnity_pm_zeta (by norm_num) hε r21
    have : α = (ε * zeta 21 ^ r21.val)⁻¹ * (ε * zeta 21 ^ r21.val * α) := by
      rw [← mul_assoc, inv_mul_cancel₀ hrot.ne_zero, one_mul]
    rw [this, hmul]
    exact (IsCyclotomicInt.of_isRootOfUnity hrot.inv).mul hrhs
  have hrot := isRootOfUnity_pm_zeta (by norm_num) hε r21
  rcases hω with rfl | rfl
  · refine ⟨ε, r21, hε, i, j, l, hi, hj, hl, hij, hil, hjl, ?_, ?_⟩
    · rw [← hr21]; linear_combination heq
    · have := normTrace_mul_rootOfUnity hαc hrot
      rw [← this, show ε * zeta 21 ^ r21.val * α =
        zeta 7 ^ i.val + zeta 7 ^ j.val + zeta 7 ^ l.val - zeta 3 by
          rw [← hr21]; linear_combination heq]
      exact normTrace_bound21_case3 hi hj hl hij hil hjl
  · set U : Finset (Fin 7) := {0, i, j, l}
    have hUcard : U.card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [hi.symm, hj.symm, hl.symm]),
        Finset.card_insert_of_notMem (by simp [hij, hil]), Finset.card_pair hjl]
    set V : Finset (Fin 7) := Finset.univ \ U
    have hVcard : V.card = 3 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ U), Finset.card_univ, Fintype.card_fin,
        hUcard]
    obtain ⟨a, b, c, hab, hac, hbc, hVeq⟩ := Finset.card_eq_three.mp hVcard
    have hmemV : ∀ x ∈ V, x ≠ 0 := fun x hx h0 => by
      subst h0
      exact (Finset.mem_sdiff.mp hx).right (by simp [U])
    have ha : a ≠ 0 := hmemV a (hVeq ▸ Finset.mem_insert_self a _)
    have hb : b ≠ 0 := hmemV b (hVeq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self b _))
    have hc : c ≠ 0 := hmemV c
      (hVeq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self c)))
    have hsum0 : (1 + zeta 7 ^ i.val + zeta 7 ^ j.val + zeta 7 ^ l.val) +
        (zeta 7 ^ a.val + zeta 7 ^ b.val + zeta 7 ^ c.val) = 0 := by
      have hUsum : ∑ r ∈ U, zeta 7 ^ r.val =
          1 + zeta 7 ^ i.val + zeta 7 ^ j.val + zeta 7 ^ l.val := by
        rw [Finset.sum_insert (by simp [hi.symm, hj.symm, hl.symm]),
          Finset.sum_insert (by simp [hij, hil]), Finset.sum_pair hjl, Fin.val_zero, pow_zero]
        ring
      have hVsum : ∑ r ∈ V, zeta 7 ^ r.val =
          zeta 7 ^ a.val + zeta 7 ^ b.val + zeta 7 ^ c.val := by
        rw [hVeq, Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc]; ring
      rw [← hUsum, ← hVsum, ← Finset.sum_union Finset.disjoint_sdiff,
        Finset.union_sdiff_of_subset (Finset.subset_univ U)]
      exact sum_zeta_prime_eq_zero (by decide)
    have hε' : -ε = 1 ∨ -ε = -1 := by rcases hε with rfl | rfl <;> [right; left] <;> norm_num
    have hmain : (-ε) * zeta 21 ^ r21.val * α =
        zeta 7 ^ a.val + zeta 7 ^ b.val + zeta 7 ^ c.val - zeta 3 := by
      have hmul : ε * zeta 21 ^ r21.val * α =
          zeta 7 ^ i.val + zeta 7 ^ j.val + zeta 7 ^ l.val - zeta 3 ^ 2 := by
        rw [← hr21]; linear_combination heq
      linear_combination -hmul - hsum0 + zeta3_sq_add_zeta3_add_one
    refine ⟨-ε, r21, hε', a, b, c, ha, hb, hc, hab, hac, hbc, hmain, ?_⟩
    have hrot' := isRootOfUnity_pm_zeta (by norm_num) hε' r21
    have := normTrace_mul_rootOfUnity hαc hrot'
    rw [← this, hmain]
    exact normTrace_bound21_case3 ha hb hc hab hac hbc

private lemma bound21_case4_from_omega {α : ℂ} {k : Fin 3} {ω : ℂ}
    (hω : ω = zeta 3 ∨ ω = zeta 3 ^ 2)
    {i j l : Fin 7} (hi : i ≠ 0) (hj : j ≠ 0) (hl : l ≠ 0)
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    {ε : ℂ} (hε : ε = 1 ∨ ε = -1) {r7 : Fin 7}
    (heq : ε * zeta 7 ^ r7.val * (zeta 3 ^ k.val * α) =
      1 + zeta 7 ^ i.val - (zeta 7 ^ j.val + zeta 7 ^ l.val) * ω) :
    ∃ (ε' : ℂ) (r : Fin 21), (ε' = 1 ∨ ε' = -1) ∧
      ∃ a b c : Fin 7, a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
        ε' * zeta 21 ^ r.val * α =
          1 + zeta 7 ^ a.val - (zeta 7 ^ b.val + zeta 7 ^ c.val) * zeta 3 ∧
        normTrace α = 8 / 3 := by
  have hαc : IsCyclotomicInt α := by
    obtain ⟨r21, hr21⟩ := exists_zeta21_of_zeta3_zeta7 k r7
    have hmul : ε * zeta 21 ^ r21.val * α =
        1 + zeta 7 ^ i.val - (zeta 7 ^ j.val + zeta 7 ^ l.val) * ω := by
      rw [← hr21]; linear_combination heq
    have hωr : IsRootOfUnity ω := by
      rcases hω with rfl | rfl
      · exact isRootOfUnity_zeta (N := 3) (by norm_num)
      · exact (isRootOfUnity_zeta (N := 3) (by norm_num)).pow 2
    have hz7c : ∀ m : Fin 7, IsCyclotomicInt (zeta 7 ^ m.val) := fun m =>
      IsCyclotomicInt.of_isRootOfUnity ((isRootOfUnity_zeta (N := 7) (by norm_num)).pow m.val)
    have hrhs : IsCyclotomicInt (1 + zeta 7 ^ i.val - (zeta 7 ^ j.val + zeta 7 ^ l.val) * ω) :=
      (IsCyclotomicInt.one.add (hz7c i)).sub
        (((hz7c j).add (hz7c l)).mul (IsCyclotomicInt.of_isRootOfUnity hωr))
    have hrot := isRootOfUnity_pm_zeta (by norm_num) hε r21
    have : α = (ε * zeta 21 ^ r21.val)⁻¹ * (ε * zeta 21 ^ r21.val * α) := by
      rw [← mul_assoc, inv_mul_cancel₀ hrot.ne_zero, one_mul]
    rw [this, hmul]
    exact (IsCyclotomicInt.of_isRootOfUnity hrot.inv).mul hrhs
  rcases hω with rfl | rfl
  · obtain ⟨r21, hr21⟩ := exists_zeta21_of_zeta3_zeta7 k r7
    have hmain : ε * zeta 21 ^ r21.val * α =
        1 + zeta 7 ^ i.val - (zeta 7 ^ j.val + zeta 7 ^ l.val) * zeta 3 := by
      rw [← hr21]; linear_combination heq
    refine ⟨ε, r21, hε, i, j, l, hi, hj, hl, hij, hil, hjl, hmain, ?_⟩
    have hrot := isRootOfUnity_pm_zeta (by norm_num) hε r21
    rw [← normTrace_mul_rootOfUnity hαc hrot, hmain]
    exact normTrace_bound21_case4 hi hj hl hij hil hjl
  · obtain ⟨r21, hr21⟩ := exists_zeta21_of_zeta3_zeta7 (1 + k) (-j + r7)
    have hε' : -ε = 1 ∨ -ε = -1 := by rcases hε with rfl | rfl <;> [right; left] <;> norm_num
    have hmain : (-ε) * zeta 21 ^ r21.val * α =
        1 + zeta 7 ^ (l - j).val - (zeta 7 ^ (-j).val + zeta 7 ^ (i - j).val) * zeta 3 := by
      have hz3_3 : zeta 3 ^ 3 = 1 := zeta_pow_self 3
      have hstep1 : (-zeta 3) * (1 + zeta 7 ^ i.val - (zeta 7 ^ j.val + zeta 7 ^ l.val) *
          zeta 3 ^ 2) =
          (zeta 7 ^ j.val + zeta 7 ^ l.val) - (1 + zeta 7 ^ i.val) * zeta 3 := by
        linear_combination (zeta 7 ^ j.val + zeta 7 ^ l.val) * hz3_3
      have hstep2 : zeta 7 ^ (-j).val *
          ((zeta 7 ^ j.val + zeta 7 ^ l.val) - (1 + zeta 7 ^ i.val) * zeta 3) =
          1 + zeta 7 ^ (l - j).val - (zeta 7 ^ (-j).val + zeta 7 ^ (i - j).val) * zeta 3 := by
        calc zeta 7 ^ (-j).val *
              ((zeta 7 ^ j.val + zeta 7 ^ l.val) - (1 + zeta 7 ^ i.val) * zeta 3)
            = zeta 7 ^ (-j).val * zeta 7 ^ j.val + zeta 7 ^ (-j).val * zeta 7 ^ l.val -
              (zeta 7 ^ (-j).val + zeta 7 ^ (-j).val * zeta 7 ^ i.val) * zeta 3 := by ring
          _ = 1 + zeta 7 ^ (l - j).val - (zeta 7 ^ (-j).val + zeta 7 ^ (i - j).val) * zeta 3 := by
              rw [zeta_pow_neg_fin, zeta_pow_add_fin, zeta_pow_add_fin, neg_add_eq_sub,
                neg_add_eq_sub]
      rw [← hr21]
      have hz3split : zeta 3 ^ (1 + k).val = zeta 3 * zeta 3 ^ k.val := by
        rw [← zeta_pow_add_fin (1 : Fin 3) k, Fin.val_one, pow_one]
      have hz7split : zeta 7 ^ (-j + r7).val = zeta 7 ^ (-j).val * zeta 7 ^ r7.val := by
        rw [← zeta_pow_add_fin (-j) r7]
      rw [hz3split, hz7split]
      calc (-ε) * (zeta 3 * zeta 3 ^ k.val * (zeta 7 ^ (-j).val * zeta 7 ^ r7.val)) * α
          = zeta 7 ^ (-j).val * ((-zeta 3) * (ε * zeta 7 ^ r7.val * (zeta 3 ^ k.val * α))) := by
              ring
        _ = 1 + zeta 7 ^ (l - j).val - (zeta 7 ^ (-j).val + zeta 7 ^ (i - j).val) * zeta 3 := by
              rw [heq, hstep1, hstep2]
    have ha : l - j ≠ 0 := sub_ne_zero.mpr hjl.symm
    have hb : -j ≠ 0 := neg_ne_zero.mpr hj
    have hc : i - j ≠ 0 := sub_ne_zero.mpr hij
    have hab : l - j ≠ -j := fun h => hl (by
      have := congrArg (· + j) h; simpa using this)
    have hac : l - j ≠ i - j := fun h => hil (sub_left_injective h).symm
    have hbc : -j ≠ i - j := fun h => hi (by
      have := congrArg (· + j) h; simpa using this.symm)
    refine ⟨-ε, r21, hε', l - j, -j, i - j, ha, hb, hc, hab, hac, hbc, hmain, ?_⟩
    have hrot' := isRootOfUnity_pm_zeta (by norm_num) hε' r21
    rw [← normTrace_mul_rootOfUnity hαc hrot', hmain]
    exact normTrace_bound21_case4 ha hb hc hab hac hbc

private lemma field21_bound21_case_1_2 {α γ δ ω : ℂ} {k : Fin 3}
    (hω : ω = zeta 3 ∨ ω = zeta 3 ^ 2)
    (hγi : IsIntegral ℤ γ) (hγm : γ ∈ Complex.cyclotomicIntermediateField 7)
    (hδi : IsIntegral ℤ δ) (hδm : δ ∈ Complex.cyclotomicIntermediateField 7)
    (hαeq : zeta 3 ^ k.val * α = γ + δ * ω)
    (hMδ : normTrace δ = 1) (hMγ : normTrace γ = 2)
    (hMsub : normTrace (γ - δ) < 8 / 3) (hMsub_ge : 2 ≤ normTrace (γ - δ)) :
    ∃ (ε : ℂ) (r : Fin 21), (ε = 1 ∨ ε = -1) ∧
      ∃ i j l : Fin 7, i ≠ 0 ∧ j ≠ 0 ∧ l ≠ 0 ∧ i ≠ j ∧ i ≠ l ∧ j ≠ l ∧
        ε * zeta 21 ^ r.val * α = zeta 7 ^ i.val + zeta 7 ^ j.val + zeta 7 ^ l.val - zeta 3 ∧
        normTrace α = 5 / 2 := by
  have hγc : IsCyclotomicInt γ := isCyclotomicInt_of_mem (by norm_num) hγi hγm
  have hδc : IsCyclotomicInt δ := isCyclotomicInt_of_mem (by norm_num) hδi hδm
  obtain ⟨εd, ad, hεd, hδeq⟩ := eq_pm_zeta7_of_normTrace_one hδi hδm hMδ
  obtain ⟨εg, S, hεg, hScard, hγeq⟩ := eq_sum_three_of_normTrace_two hγi hγm hMγ
  set S' : Finset (Fin 7) := S.image (· - ad)
  have hS'card : S'.card = 3 := by
    rw [Finset.card_image_of_injective S sub_left_injective]; exact hScard
  have hS'sum : ∑ r ∈ S', zeta 7 ^ r.val = zeta 7 ^ (-ad).val * ∑ r ∈ S, zeta 7 ^ r.val := by
    rw [Finset.sum_image (fun x _ y _ h => sub_left_injective h), Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => by rw [zeta_pow_add_fin, neg_add_eq_sub]
  set ε' : ℂ := -εd * εg
  have hε' : ε' = 1 ∨ ε' = -1 := by
    rcases hεd with rfl | rfl <;> rcases hεg with rfl | rfl <;> simp [ε']
  have hεd2 : (-εd) * εd = -1 := by rcases hεd with rfl | rfl <;> norm_num
  have hnegεd : -εd = 1 ∨ -εd = -1 := by
    rcases hεd with rfl | rfl <;> [right; left] <;> norm_num
  have hrot_mul : (-εd) * zeta 7 ^ (-ad).val * (γ - δ) =
      ε' * (∑ r ∈ S', zeta 7 ^ r.val) + 1 := by
    rw [hγeq, hδeq, hS'sum]
    calc (-εd) * zeta 7 ^ (-ad).val * (εg * ∑ r ∈ S, zeta 7 ^ r.val - εd * zeta 7 ^ ad.val)
        = (-εd * εg) * (zeta 7 ^ (-ad).val * ∑ r ∈ S, zeta 7 ^ r.val) -
          ((-εd) * εd) * (zeta 7 ^ (-ad).val * zeta 7 ^ ad.val) := by ring
      _ = ε' * (zeta 7 ^ (-ad).val * ∑ r ∈ S, zeta 7 ^ r.val) + 1 := by
          rw [hεd2, zeta_pow_neg_fin]; ring
  have hnt_rot : normTrace (ε' * (∑ r ∈ S', zeta 7 ^ r.val) + 1) = normTrace (γ - δ) := by
    rw [← hrot_mul]
    exact normTrace_mul_rootOfUnity (hγc.sub hδc)
      (isRootOfUnity_pm_zeta (by norm_num) hnegεd (-ad))
  rcases hε' with hε'1 | hε'm1
  · rw [hε'1, one_mul] at hnt_rot
    by_cases h0in : (0 : Fin 7) ∈ S'
    · have hadd : (∑ r ∈ S', zeta 7 ^ r.val) + 1 =
          (∑ r ∈ S', zeta 7 ^ r.val) + ∑ r ∈ ({0} : Finset (Fin 7)), zeta 7 ^ r.val := by simp
      rw [hadd, normTrace_add_indicators_fin7] at hnt_rot
      have h1 : (S' ∩ {0}).card = 1 := by
        rw [Finset.inter_singleton_of_mem h0in, Finset.card_singleton]
      have h2 : (S' \ {0}).card = 2 := by
        rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr h0in), hS'card,
          Finset.card_singleton]
      have h3 : (({0} : Finset (Fin 7)) \ S').card = 0 := by
        rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset, Finset.singleton_subset_iff]
        exact h0in
      rw [h1, h2, h3] at hnt_rot; norm_num at hnt_rot; linarith
    · obtain ⟨i, j, l, hij, hil, hjl, hS'eq⟩ := Finset.card_eq_three.mp hS'card
      have hi : i ≠ 0 := fun h => h0in (hS'eq ▸ h ▸ Finset.mem_insert_self _ _)
      have hj : j ≠ 0 := fun h => h0in
        (hS'eq ▸ h ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      have hl : l ≠ 0 := fun h => h0in
        (hS'eq ▸ h ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_singleton_self _)))
      have hrotα : (-εd) * zeta 7 ^ (-ad).val * (zeta 3 ^ k.val * α) =
          zeta 7 ^ i.val + zeta 7 ^ j.val + zeta 7 ^ l.val - ω := by
        rw [hαeq, hγeq, hδeq]
        have hsum3 : ∑ r ∈ S', zeta 7 ^ r.val =
            zeta 7 ^ i.val + zeta 7 ^ j.val + zeta 7 ^ l.val := by
          rw [hS'eq, Finset.sum_insert (by simp [hij, hil]), Finset.sum_pair hjl]; ring
        calc (-εd) * zeta 7 ^ (-ad).val *
              (εg * ∑ r ∈ S, zeta 7 ^ r.val + εd * zeta 7 ^ ad.val * ω)
            = ε' * (zeta 7 ^ (-ad).val * ∑ r ∈ S, zeta 7 ^ r.val) +
              ((-εd) * εd) * (zeta 7 ^ (-ad).val * zeta 7 ^ ad.val) * ω := by ring
          _ = zeta 7 ^ i.val + zeta 7 ^ j.val + zeta 7 ^ l.val - ω := by
              rw [hε'1, one_mul, ← hS'sum, hsum3, hεd2, zeta_pow_neg_fin]; ring
      obtain ⟨ε'', r21, hε'', a, b, c, ha, hb, hc, hab, hac, hbc, hmain, hMα⟩ :=
        bound21_case3_from_omega hω hi hj hl hij hil hjl hnegεd hrotα
      exact ⟨ε'', r21, hε'', a, b, c, ha, hb, hc, hab, hac, hbc, hmain, hMα⟩
  · rw [hε'm1] at hnt_rot
    have hsub_eq : (-1 : ℂ) * ∑ r ∈ S', zeta 7 ^ r.val + 1 =
        (∑ r ∈ ({0} : Finset (Fin 7)), zeta 7 ^ r.val) - ∑ r ∈ S', zeta 7 ^ r.val := by
      simp [sub_eq_add_neg, add_comm]
    rw [hsub_eq, normTrace_sub_indicators_fin7] at hnt_rot
    by_cases h0in : (0 : Fin 7) ∈ S'
    · have h1 : (S' \ {0}).card = 2 := by
        rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr h0in), hS'card,
          Finset.card_singleton]
      have h2 : (({0} : Finset (Fin 7)) \ S').card = 0 := by
        rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset, Finset.singleton_subset_iff]
        exact h0in
      rw [h1, h2] at hnt_rot; norm_num at hnt_rot; linarith
    · have h1 : (S' \ {0}).card = 3 := by
        rw [Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem h0in, hS'card]
      have h2 : (({0} : Finset (Fin 7)) \ S').card = 1 := by
        rw [Finset.sdiff_eq_self_iff_disjoint.mpr
          (Finset.disjoint_singleton_left.mpr h0in), Finset.card_singleton]
      rw [h1, h2] at hnt_rot; norm_num at hnt_rot; linarith

private lemma field21_bound21_case_53_53 {α γ δ ω : ℂ} {k : Fin 3}
    (hω : ω = zeta 3 ∨ ω = zeta 3 ^ 2)
    (hγi : IsIntegral ℤ γ) (hγm : γ ∈ Complex.cyclotomicIntermediateField 7)
    (hδi : IsIntegral ℤ δ) (hδm : δ ∈ Complex.cyclotomicIntermediateField 7)
    (hαeq : zeta 3 ^ k.val * α = γ + δ * ω)
    (hMδ : normTrace δ = 5 / 3) (hMγ : normTrace γ = 5 / 3)
    (hMsub : normTrace (γ - δ) < 7 / 3) (hMsub_ge : 5 / 3 ≤ normTrace (γ - δ)) :
    ∃ (ε : ℂ) (r : Fin 21), (ε = 1 ∨ ε = -1) ∧
      ∃ i j l : Fin 7, i ≠ 0 ∧ j ≠ 0 ∧ l ≠ 0 ∧ i ≠ j ∧ i ≠ l ∧ j ≠ l ∧
        ε * zeta 21 ^ r.val * α = 1 + zeta 7 ^ i.val - (zeta 7 ^ j.val + zeta 7 ^ l.val) * zeta 3 ∧
        normTrace α = 8 / 3 := by
  have hγc : IsCyclotomicInt γ := isCyclotomicInt_of_mem (by norm_num) hγi hγm
  have hδc : IsCyclotomicInt δ := isCyclotomicInt_of_mem (by norm_num) hδi hδm
  obtain ⟨εg, S, hεg, hScard, hγeq⟩ := eq_sum_two_of_normTrace_five_thirds hγi hγm hMγ
  obtain ⟨εd, T, hεd, hTcard, hδeq⟩ := eq_sum_two_of_normTrace_five_thirds hδi hδm hMδ
  set ε' : ℂ := εg * εd
  have hε' : ε' = 1 ∨ ε' = -1 := by
    rcases hεg with rfl | rfl <;> rcases hεd with rfl | rfl <;> simp [ε']
  have hεg2 : εg * εg = 1 := by rcases hεg with rfl | rfl <;> norm_num
  have hrot_sub : εg * (γ - δ) =
      (∑ r ∈ S, zeta 7 ^ r.val) - ε' * ∑ r ∈ T, zeta 7 ^ r.val := by
    rw [hγeq, hδeq]
    calc εg * (εg * ∑ r ∈ S, zeta 7 ^ r.val - εd * ∑ r ∈ T, zeta 7 ^ r.val)
        = (εg * εg) * ∑ r ∈ S, zeta 7 ^ r.val - (εg * εd) * ∑ r ∈ T, zeta 7 ^ r.val := by ring
      _ = (∑ r ∈ S, zeta 7 ^ r.val) - ε' * ∑ r ∈ T, zeta 7 ^ r.val := by rw [hεg2, one_mul]
  have hnt_rot : normTrace ((∑ r ∈ S, zeta 7 ^ r.val) - ε' * ∑ r ∈ T, zeta 7 ^ r.val) =
      normTrace (γ - δ) := by
    rw [← hrot_sub]
    have hεgr : IsRootOfUnity εg := by
      rcases hεg with rfl | rfl
      · exact isRootOfUnity_one
      · exact isRootOfUnity_neg_one
    exact normTrace_mul_rootOfUnity (hγc.sub hδc) hεgr
  have hST_le : (S ∩ T).card ≤ 2 :=
    (Finset.card_le_card Finset.inter_subset_left).trans hScard.le
  have hSdiff : (S \ T).card = 2 - (S ∩ T).card := by
    have := Finset.card_sdiff_add_card_inter S T; omega
  have hTdiff : (T \ S).card = 2 - (S ∩ T).card := by
    have := Finset.card_sdiff_add_card_inter T S; rw [Finset.inter_comm] at this; omega
  rcases hε' with hε'1 | hε'm1
  · rw [hε'1, one_mul, normTrace_sub_indicators_fin7, hSdiff, hTdiff] at hnt_rot
    have hk : (S ∩ T).card = 0 ∨ (S ∩ T).card = 1 ∨ (S ∩ T).card = 2 := by omega
    rcases hk with hk | hk | hk <;> rw [hk] at hnt_rot <;> norm_num at hnt_rot <;> linarith
  · rw [hε'm1] at hnt_rot
    have hplus : (∑ r ∈ S, zeta 7 ^ r.val) - (-1 : ℂ) * ∑ r ∈ T, zeta 7 ^ r.val =
        (∑ r ∈ S, zeta 7 ^ r.val) + ∑ r ∈ T, zeta 7 ^ r.val := by ring
    rw [hplus, normTrace_add_indicators_fin7, hSdiff, hTdiff] at hnt_rot
    have hk : (S ∩ T).card = 0 ∨ (S ∩ T).card = 1 ∨ (S ∩ T).card = 2 := by omega
    rcases hk with hk | hk | hk
    · have hdisj : Disjoint S T := Finset.disjoint_iff_inter_eq_empty.mpr
        (Finset.card_eq_zero.mp hk)
      obtain ⟨a, b, hab, hSeq⟩ := Finset.card_eq_two.mp hScard
      obtain ⟨c, d, hcd, hTeq⟩ := Finset.card_eq_two.mp hTcard
      have hac : a ≠ c := fun h => Finset.disjoint_left.mp hdisj
        (hSeq ▸ Finset.mem_insert_self a _) (hTeq ▸ h ▸ Finset.mem_insert_self _ _)
      have had : a ≠ d := fun h => Finset.disjoint_left.mp hdisj
        (hSeq ▸ Finset.mem_insert_self a _)
        (hTeq ▸ h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      have hbc : b ≠ c := fun h => Finset.disjoint_left.mp hdisj
        (hSeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
        (hTeq ▸ h ▸ Finset.mem_insert_self _ _)
      have hbd : b ≠ d := fun h => Finset.disjoint_left.mp hdisj
        (hSeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
        (hTeq ▸ h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      have hrotα : εg * zeta 7 ^ (-a).val * (zeta 3 ^ k.val * α) =
          1 + zeta 7 ^ (b - a).val -
            (zeta 7 ^ (c - a).val + zeta 7 ^ (d - a).val) * ω := by
        rw [hαeq, hγeq, hδeq, hSeq, hTeq, Finset.sum_pair hab, Finset.sum_pair hcd]
        calc εg * zeta 7 ^ (-a).val *
              (εg * (zeta 7 ^ a.val + zeta 7 ^ b.val) +
                εd * (zeta 7 ^ c.val + zeta 7 ^ d.val) * ω)
            = (εg * εg) * (zeta 7 ^ (-a).val * zeta 7 ^ a.val +
                zeta 7 ^ (-a).val * zeta 7 ^ b.val) +
              ε' * (zeta 7 ^ (-a).val * zeta 7 ^ c.val +
                zeta 7 ^ (-a).val * zeta 7 ^ d.val) * ω := by ring
          _ = 1 + zeta 7 ^ (b - a).val -
                (zeta 7 ^ (c - a).val + zeta 7 ^ (d - a).val) * ω := by
              rw [hεg2, one_mul, hε'm1, zeta_pow_neg_fin, zeta_pow_add_fin, zeta_pow_add_fin,
                zeta_pow_add_fin, neg_add_eq_sub, neg_add_eq_sub, neg_add_eq_sub]; ring
      obtain ⟨ε'', r21, hε'', i', j', l', hi', hj', hl', hij', hil', hjl', hmain, hMα⟩ :=
        bound21_case4_from_omega hω (sub_ne_zero.mpr hab.symm) (sub_ne_zero.mpr hac.symm)
          (sub_ne_zero.mpr had.symm) (fun h => hbc (sub_left_injective h))
          (fun h => hbd (sub_left_injective h)) (fun h => hcd (sub_left_injective h))
          hεg hrotα
      exact ⟨ε'', r21, hε'', i', j', l', hi', hj', hl', hij', hil', hjl', hmain, hMα⟩
    · rw [hk] at hnt_rot; norm_num at hnt_rot; linarith
    · rw [hk] at hnt_rot; norm_num at hnt_rot; linarith

/-- **Lemma 7.0.3.** Let `α` be an algebraic integer of `ℚ(ζ₂₁)` with `normTrace α < 17 / 6`.
Then, with `β = ± ζ₂₁ ^ r * α` for a suitable sign and `r`, one of the following holds:
1. `numRoots α ≤ 3`;
2. `β ∈ ℚ(ζ₇)`;
3. `β = ζ₇ ^ i + ζ₇ ^ j + ζ₇ ^ k - ζ₃` and `normTrace α = 5 / 2`;
4. `β = 1 + ζ₇ ^ i - (ζ₇ ^ j + ζ₇ ^ k) * ζ₃` and `normTrace α = 8 / 3`;

where `i`, `j`, `k` are distinct and nonzero. The paper lists a fifth case, which cannot occur
under the hypothesis: see `normTrace_bound21_case5`. -/
theorem field21_classification_of_normTrace_lt {α : ℂ} (hint : IsIntegral ℤ α)
    (hmem : α ∈ Complex.cyclotomicIntermediateField 21) (hM : normTrace α < 17 / 6) :
    ∃ (ε : ℂ) (r : Fin 21), (ε = 1 ∨ ε = -1) ∧
      let β := ε * zeta 21 ^ r.val * α
      (numRoots α ≤ 3 ∨
       β ∈ Complex.cyclotomicIntermediateField 7 ∨
       (∃ i j k : Fin 7, i ≠ 0 ∧ j ≠ 0 ∧ k ≠ 0 ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
          β = zeta 7 ^ i.val + zeta 7 ^ j.val + zeta 7 ^ k.val - zeta 3 ∧
          normTrace α = 5 / 2) ∨
       (∃ i j k : Fin 7, i ≠ 0 ∧ j ≠ 0 ∧ k ≠ 0 ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
          β = 1 + zeta 7 ^ i.val - (zeta 7 ^ j.val + zeta 7 ^ k.val) * zeta 3 ∧
          normTrace α = 8 / 3)) := by
  obtain ⟨k, γ, δ, ω, hω, hγi, hγm, hδi, hδm, hαeq, hle1, hle2, hnt⟩ :=
    exists_decomp_21_sorted hint hmem
  have hαc : IsCyclotomicInt α := isCyclotomicInt_of_mem (by norm_num) hint hmem
  have hγc : IsCyclotomicInt γ := isCyclotomicInt_of_mem (by norm_num) hγi hγm
  have hδc : IsCyclotomicInt δ := isCyclotomicInt_of_mem (by norm_num) hδi hδm
  have hωr : IsRootOfUnity ω := by
    rcases hω with rfl | rfl
    · exact isRootOfUnity_zeta (N := 3) (by norm_num)
    · exact (isRootOfUnity_zeta (N := 3) (by norm_num)).pow 2
  have hsum_lt : normTrace γ + normTrace δ + normTrace (γ - δ) < 17 / 3 := by linarith
  by_cases hδ0 : δ = 0
  · obtain ⟨r21, hr21⟩ := exists_zeta21_of_zeta3_zeta7 k 0
    refine ⟨1, r21, Or.inl rfl, Or.inr (Or.inl ?_)⟩
    rw [one_mul, ← hr21, Fin.val_zero, pow_zero, mul_one, hαeq, hδ0, zero_mul, add_zero]
    exact hγm
  · have hMδ1 : 1 ≤ normTrace δ := one_le_normTrace_of_ne_zero hδi hδ0
    have hMδ_lt : normTrace δ < 2 := by linarith
    have hMγ_lt4 : normTrace γ < 4 := by linarith
    have hδvals := normTrace_bound7_vals hδi hδm (by linarith)
    have hγvals := normTrace_bound7_vals hγi hγm hMγ_lt4
    have hnr_add : numRoots α ≤ numRoots γ + numRoots δ := by
      have hr : numRoots (zeta 3 ^ k.val * α) = numRoots α :=
        numRoots_mul_rootOfUnity hαc ((isRootOfUnity_zeta (N := 3) (by norm_num)).pow k.val)
      rw [← hr, hαeq]
      calc numRoots (γ + δ * ω) ≤ numRoots γ + numRoots (δ * ω) :=
            numRoots_add_le hγc (hδc.mul (IsCyclotomicInt.of_isRootOfUnity hωr))
        _ = numRoots γ + numRoots δ := by rw [mul_comm, numRoots_mul_rootOfUnity hδc hωr]
    rcases hδvals with hMδ | hMδ | hMδ | hMδ | hMδ | hMδ
    · linarith
    · have hnrδ : numRoots δ = 1 := by
        obtain ⟨ε, a, hε, rfl⟩ := eq_pm_zeta7_of_normTrace_one hδi hδm hMδ
        exact (numRoots_eq_one_iff hδc).mpr (isRootOfUnity_pm_zeta (by norm_num) hε a)
      rcases hγvals with hMγ | hMγ | hMγ | hMγ | hMγ | hMγ
      · linarith
      · refine ⟨1, 0, Or.inl rfl, Or.inl ?_⟩
        have := numRoots_le_two_of_normTrace_lt_two_7 hγi hγm (by linarith); omega
      · refine ⟨1, 0, Or.inl rfl, Or.inl ?_⟩
        have := numRoots_le_two_of_normTrace_lt_two_7 hγi hγm (by linarith); omega
      · obtain ⟨ε'', r21, hε'', a, b, c, ha, hb, hc, hab, hac, hbc, hmain, hMα⟩ :=
          field21_bound21_case_1_2 hω hγi hγm hδi hδm hαeq hMδ hMγ (by linarith) (by linarith)
        exact ⟨ε'', r21, hε'', Or.inr (Or.inr (Or.inl
          ⟨a, b, c, ha, hb, hc, hab, hac, hbc, hmain, hMα⟩))⟩
      · refine ⟨1, 0, Or.inl rfl, Or.inl ?_⟩
        have := numRoots_le_two_of_normTrace_seven_thirds hγi hγm hMγ; omega
      · linarith
    · have hMγ : normTrace γ = 5 / 3 := by
        rcases hγvals with h | h | h | h | h | h <;> linarith
      obtain ⟨ε'', r21, hε'', i', j', l', hi', hj', hl', hij', hil', hjl', hmain, hMα⟩ :=
        field21_bound21_case_53_53 hω hγi hγm hδi hδm hαeq hMδ hMγ (by linarith) (by linarith)
      exact ⟨ε'', r21, hε'', Or.inr (Or.inr (Or.inr
        ⟨i', j', l', hi', hj', hl', hij', hil', hjl', hmain, hMα⟩))⟩
    · linarith
    · linarith
    · linarith

/-! ### Corollary 7.0.4, Lemma 7.0.5 and Lemma 7.0.6 -/

private lemma field21_corr9fourths_no_five_thirds {γ δ : ℂ}
    (hγi : IsIntegral ℤ γ) (hγm : γ ∈ Complex.cyclotomicIntermediateField 7)
    (hδi : IsIntegral ℤ δ) (hδm : δ ∈ Complex.cyclotomicIntermediateField 7)
    (hMδ_eq1 : normTrace δ = 1) (hMγ53 : normTrace γ = 5 / 3)
    (hle2 : normTrace γ ≤ normTrace (γ - δ))
    (hsum : normTrace γ + normTrace δ + normTrace (γ - δ) < 9 / 2) :
    False := by
  have hγc : IsCyclotomicInt γ := isCyclotomicInt_of_mem (by norm_num) hγi hγm
  have hδc : IsCyclotomicInt δ := isCyclotomicInt_of_mem (by norm_num) hδi hδm
  obtain ⟨εd, ad, hεd, hδeq⟩ := eq_pm_zeta7_of_normTrace_one hδi hδm hMδ_eq1
  obtain ⟨εg, S, hεg, hScard, hγeq⟩ := eq_sum_two_of_normTrace_five_thirds hγi hγm hMγ53
  set S' : Finset (Fin 7) := S.image (· - ad)
  have hS'card : S'.card = 2 := by
    rw [Finset.card_image_of_injective S sub_left_injective]; exact hScard
  have hS'sum : ∑ r ∈ S', zeta 7 ^ r.val = zeta 7 ^ (-ad).val * ∑ r ∈ S, zeta 7 ^ r.val := by
    rw [Finset.sum_image (fun x _ y _ h => sub_left_injective h), Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => by rw [zeta_pow_add_fin, neg_add_eq_sub]
  set ε' : ℂ := -εd * εg
  have hε' : ε' = 1 ∨ ε' = -1 := by
    rcases hεd with rfl | rfl <;> rcases hεg with rfl | rfl <;> simp [ε']
  have hεd2 : (-εd) * εd = -1 := by rcases hεd with rfl | rfl <;> norm_num
  have hnegεd : -εd = 1 ∨ -εd = -1 := by
    rcases hεd with rfl | rfl <;> [right; left] <;> norm_num
  have hrot_mul : (-εd) * zeta 7 ^ (-ad).val * (γ - δ) =
      ε' * (∑ r ∈ S', zeta 7 ^ r.val) + 1 := by
    rw [hγeq, hδeq, hS'sum]
    calc (-εd) * zeta 7 ^ (-ad).val * (εg * ∑ r ∈ S, zeta 7 ^ r.val - εd * zeta 7 ^ ad.val)
        = (-εd * εg) * (zeta 7 ^ (-ad).val * ∑ r ∈ S, zeta 7 ^ r.val) -
          ((-εd) * εd) * (zeta 7 ^ (-ad).val * zeta 7 ^ ad.val) := by ring
      _ = ε' * (zeta 7 ^ (-ad).val * ∑ r ∈ S, zeta 7 ^ r.val) + 1 := by
          rw [hεd2, zeta_pow_neg_fin]; ring
  have hnt_rot : normTrace (ε' * (∑ r ∈ S', zeta 7 ^ r.val) + 1) = normTrace (γ - δ) := by
    rw [← hrot_mul]
    exact normTrace_mul_rootOfUnity (hγc.sub hδc)
      (isRootOfUnity_pm_zeta (by norm_num) hnegεd (-ad))
  rcases hε' with hε'1 | hε'm1
  · rw [hε'1, one_mul] at hnt_rot
    have hadd : (∑ r ∈ S', zeta 7 ^ r.val) + 1 =
        (∑ r ∈ S', zeta 7 ^ r.val) + ∑ r ∈ ({0} : Finset (Fin 7)), zeta 7 ^ r.val := by simp
    rw [hadd, normTrace_add_indicators_fin7] at hnt_rot
    by_cases h0in : (0 : Fin 7) ∈ S'
    · have h1 : (S' ∩ {0}).card = 1 := by
        rw [Finset.inter_singleton_of_mem h0in, Finset.card_singleton]
      have h2 : (S' \ {0}).card = 1 := by
        rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr h0in), hS'card,
          Finset.card_singleton]
      have h3 : (({0} : Finset (Fin 7)) \ S').card = 0 := by
        rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset, Finset.singleton_subset_iff]
        exact h0in
      rw [h1, h2, h3] at hnt_rot; norm_num at hnt_rot; linarith
    · have h1 : (S' ∩ {0}).card = 0 := by
        rw [Finset.card_eq_zero, Finset.disjoint_iff_inter_eq_empty.mp
          (Finset.disjoint_singleton_right.mpr h0in)]
      have h2 : (S' \ {0}).card = 2 := by
        rw [Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem h0in, hS'card]
      have h3 : (({0} : Finset (Fin 7)) \ S').card = 1 := by
        rw [Finset.sdiff_eq_self_iff_disjoint.mpr
          (Finset.disjoint_singleton_left.mpr h0in), Finset.card_singleton]
      rw [h1, h2, h3] at hnt_rot; norm_num at hnt_rot; linarith
  · rw [hε'm1] at hnt_rot
    have hsub_eq : (-1 : ℂ) * ∑ r ∈ S', zeta 7 ^ r.val + 1 =
        (∑ r ∈ ({0} : Finset (Fin 7)), zeta 7 ^ r.val) - ∑ r ∈ S', zeta 7 ^ r.val := by
      simp [sub_eq_add_neg, add_comm]
    rw [hsub_eq, normTrace_sub_indicators_fin7] at hnt_rot
    by_cases h0in : (0 : Fin 7) ∈ S'
    · have h1 : (S' \ {0}).card = 1 := by
        rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr h0in), hS'card,
          Finset.card_singleton]
      have h2 : (({0} : Finset (Fin 7)) \ S').card = 0 := by
        rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset, Finset.singleton_subset_iff]
        exact h0in
      rw [h1, h2] at hnt_rot; norm_num at hnt_rot; linarith
    · have h1 : (S' \ {0}).card = 2 := by
        rw [Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem h0in, hS'card]
      have h2 : (({0} : Finset (Fin 7)) \ S').card = 1 := by
        rw [Finset.sdiff_eq_self_iff_disjoint.mpr
          (Finset.disjoint_singleton_left.mpr h0in), Finset.card_singleton]
      rw [h1, h2] at hnt_rot; norm_num at hnt_rot; linarith

/-- **Corollary 7.0.4.** If `α` is an algebraic integer of `ℚ(ζ₂₁)` with `normTrace α < 9 / 4`
and `numRoots α ≥ 3`, then `α = ± ζ₂₁ ^ r * (1 + ζ₇ ^ i + ζ₇ ^ j)` with `i`, `j` distinct and
nonzero, and `normTrace α = 2`. The paper states `α = 1 + ζ₇ ^ i + ζ₇ ^ j`, leaving the factor
`± ζ₂₁ ^ r` implicit; it cannot be dropped. -/
theorem field21_eq_of_normTrace_lt_nine_fourths {α : ℂ} (hint : IsIntegral ℤ α)
    (hmem : α ∈ Complex.cyclotomicIntermediateField 21)
    (hM : normTrace α < 9 / 4) (hnum : 3 ≤ numRoots α) :
    ∃ (ε : ℂ) (r : Fin 21) (i j : Fin 7), (ε = 1 ∨ ε = -1) ∧
      i ≠ 0 ∧ j ≠ 0 ∧ i ≠ j ∧
      α = ε * zeta 21 ^ r.val * (1 + zeta 7 ^ i.val + zeta 7 ^ j.val) ∧
      normTrace α = 2 := by
  obtain ⟨k, γ, δ, ω, hω, hγi, hγm, hδi, hδm, hαeq, hle1, hle2, hnt⟩ :=
    exists_decomp_21_sorted hint hmem
  have hαc : IsCyclotomicInt α := isCyclotomicInt_of_mem (by norm_num) hint hmem
  have hγc : IsCyclotomicInt γ := isCyclotomicInt_of_mem (by norm_num) hγi hγm
  have hδc : IsCyclotomicInt δ := isCyclotomicInt_of_mem (by norm_num) hδi hδm
  have hωr : IsRootOfUnity ω := by
    rcases hω with rfl | rfl
    · exact isRootOfUnity_zeta (N := 3) (by norm_num)
    · exact (isRootOfUnity_zeta (N := 3) (by norm_num)).pow 2
  have hnr_add : numRoots α ≤ numRoots γ + numRoots δ := by
    have hr : numRoots (zeta 3 ^ k.val * α) = numRoots α :=
      numRoots_mul_rootOfUnity hαc ((isRootOfUnity_zeta (N := 3) (by norm_num)).pow k.val)
    rw [← hr, hαeq]
    calc numRoots (γ + δ * ω) ≤ numRoots γ + numRoots (δ * ω) :=
          numRoots_add_le hγc (hδc.mul (IsCyclotomicInt.of_isRootOfUnity hωr))
      _ = numRoots γ + numRoots δ := by rw [mul_comm, numRoots_mul_rootOfUnity hδc hωr]
  have hδ0 : δ = 0 := by
    by_contra hne
    have hMδ1 : 1 ≤ normTrace δ := one_le_normTrace_of_ne_zero hδi hne
    have hsum : normTrace γ + normTrace δ + normTrace (γ - δ) < 9 / 2 := by linarith
    have hδvals := normTrace_bound7_vals hδi hδm (by linarith)
    have hγvals := normTrace_bound7_vals hγi hγm (by linarith)
    have hMδ_eq1 : normTrace δ = 1 := by
      rcases hδvals with h | h | h | h | h | h <;> linarith
    have hnrδ : numRoots δ = 1 := by
      obtain ⟨ε, a, hε, rfl⟩ := eq_pm_zeta7_of_normTrace_one hδi hδm hMδ_eq1
      exact (numRoots_eq_one_iff hδc).mpr (isRootOfUnity_pm_zeta (by norm_num) hε a)
    have hMγ_eq : normTrace γ = 1 ∨ normTrace γ = 5 / 3 := by
      rcases hγvals with h | h | h | h | h | h <;>
        first | exact Or.inl h | exact Or.inr h | linarith
    rcases hMγ_eq with hMγ1 | hMγ53
    · have hnrγ : numRoots γ = 1 := by
        obtain ⟨ε, a, hε, rfl⟩ := eq_pm_zeta7_of_normTrace_one hγi hγm hMγ1
        exact (numRoots_eq_one_iff hγc).mpr (isRootOfUnity_pm_zeta (by norm_num) hε a)
      omega
    · exact field21_corr9fourths_no_five_thirds hγi hγm hδi hδm hMδ_eq1 hMγ53 hle2 hsum
  rw [hδ0, zero_mul, add_zero] at hαeq
  have hMγ : normTrace γ = normTrace α := by
    rw [← hαeq]
    exact normTrace_mul_rootOfUnity hαc ((isRootOfUnity_zeta (N := 3) (by norm_num)).pow k.val)
  have hnrγ : numRoots γ = numRoots α := by
    rw [← hαeq]
    exact numRoots_mul_rootOfUnity hαc ((isRootOfUnity_zeta (N := 3) (by norm_num)).pow k.val)
  obtain ⟨ε, r7, hε, hcases⟩ := field7_classification_of_normTrace_le_four hγi hγm (by linarith)
  have hrot7 : IsRootOfUnity (ε * zeta 7 ^ r7.val) := isRootOfUnity_pm_zeta (by norm_num) hε r7
  have hnr7 : numRoots (ε * zeta 7 ^ r7.val * γ) = numRoots γ := numRoots_mul_rootOfUnity hγc hrot7
  have hz7 : ∀ m : Fin 7, IsRootOfUnity (zeta 7 ^ m.val) := fun m =>
    (isRootOfUnity_zeta (N := 7) (by norm_num)).pow m.val
  rcases hcases with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨i, _, h2, _⟩ | ⟨_, _, _, h3⟩ |
    ⟨i, j, hi, hj, hij, h4, hM2⟩ | ⟨_, _, _, _, _, _, h5⟩ | ⟨_, h6⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, h7⟩
  · rw [h0, numRoots_zero] at hnr7; omega
  · rw [h1, (numRoots_eq_one_iff IsCyclotomicInt.one).mpr isRootOfUnity_one] at hnr7; omega
  · have := numRoots_le_two_of_add isRootOfUnity_one (hz7 i); rw [← h2, hnr7] at this; omega
  · linarith
  · obtain ⟨r21, hr21⟩ := exists_zeta21_of_zeta3_zeta7 (-k) (-r7)
    have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
    refine ⟨ε, r21, i, j, hε, hi, hj, hij, ?_, by linarith⟩
    rw [← hr21]
    calc α = (ε * ε) * (zeta 3 ^ (-k).val * zeta 3 ^ k.val) *
              (zeta 7 ^ (-r7).val * zeta 7 ^ r7.val) * α := by
            rw [hε2, zeta_pow_neg_fin, zeta_pow_neg_fin]; ring
      _ = ε * (zeta 3 ^ (-k).val * zeta 7 ^ (-r7).val) *
            (ε * zeta 7 ^ r7.val * (zeta 3 ^ k.val * α)) := by ring
      _ = ε * (zeta 3 ^ (-k).val * zeta 7 ^ (-r7).val) *
            (1 + zeta 7 ^ i.val + zeta 7 ^ j.val) := by rw [hαeq, h4]
  · linarith
  · linarith
  · linarith

private lemma field21_bound21b_neg_inter_one {S T : Finset (Fin 7)} {ω : ℂ}
    (hωr : IsRootOfUnity ω) (hωsq : 1 + ω = -ω ^ 2)
    (hScard : S.card = 3) (hTcard : T.card = 3) (hk : (S ∩ T).card = 1) :
    numRoots ((∑ r ∈ S, zeta 7 ^ r.val) + (-1 : ℂ) * (∑ r ∈ T, zeta 7 ^ r.val) * ω) ≤ 5 := by
  have hz7 : ∀ m : Fin 7, IsRootOfUnity (zeta 7 ^ m.val) := fun m =>
    (isRootOfUnity_zeta (N := 7) (by norm_num)).pow m.val
  obtain ⟨r0, hr0⟩ := Finset.card_eq_one.mp hk
  have hSdiff2 : (S \ T).card = 2 := by
    have := Finset.card_sdiff_add_card_inter S T; omega
  obtain ⟨a, b, hab, hSdeq⟩ := Finset.card_eq_two.mp hSdiff2
  set U : Finset (Fin 7) := Finset.univ \ (S ∪ T)
  have hUcard : U.card = 2 := by
    have hun : (S ∪ T).card = 5 := by
      have := Finset.card_union_add_card_inter S T; omega
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hun]
  obtain ⟨e, f, hef, hUeq⟩ := Finset.card_eq_two.mp hUcard
  have hSsplit : ∑ r ∈ S, zeta 7 ^ r.val =
      zeta 7 ^ r0.val + zeta 7 ^ a.val + zeta 7 ^ b.val := by
    have hd : Disjoint (S ∩ T) (S \ T) := Finset.disjoint_left.mpr fun x h1 h2 =>
      (Finset.mem_sdiff.mp h2).right (Finset.mem_inter.mp h1).right
    have hun : (S ∩ T) ∪ (S \ T) = S := by
      ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    rw [← hun, Finset.sum_union hd, hr0, hSdeq, Finset.sum_singleton, Finset.sum_pair hab]
    ring
  have hTcomp : -(∑ r ∈ T, zeta 7 ^ r.val) =
      zeta 7 ^ a.val + zeta 7 ^ b.val + zeta 7 ^ e.val + zeta 7 ^ f.val := by
    have hd1 : Disjoint (S \ T) U := Finset.disjoint_left.mpr fun x h1 h2 =>
      (Finset.mem_sdiff.mp h2).right (Finset.mem_union_left _ (Finset.mem_sdiff.mp h1).left)
    have hun1 : (S \ T) ∪ U = Finset.univ \ T := by
      ext x
      simp only [U, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]
      tauto
    have hd2 : Disjoint T (Finset.univ \ T) := Finset.disjoint_sdiff
    have hun2 : T ∪ (Finset.univ \ T) = Finset.univ :=
      Finset.union_sdiff_of_subset (Finset.subset_univ T)
    have htot : (∑ r ∈ T, zeta 7 ^ r.val) +
        (∑ r ∈ S \ T, zeta 7 ^ r.val) + (∑ r ∈ U, zeta 7 ^ r.val) = 0 := by
      rw [add_assoc, ← Finset.sum_union hd1, hun1, ← Finset.sum_union hd2, hun2]
      exact sum_zeta_prime_eq_zero (by decide)
    rw [hSdeq, hUeq, Finset.sum_pair hab, Finset.sum_pair hef] at htot
    linear_combination -htot
  have hsum5 : (∑ r ∈ S, zeta 7 ^ r.val) + (-1 : ℂ) * (∑ r ∈ T, zeta 7 ^ r.val) * ω =
      zeta 7 ^ r0.val + (-(zeta 7 ^ a.val * ω ^ 2)) + (-(zeta 7 ^ b.val * ω ^ 2)) +
        zeta 7 ^ e.val * ω + zeta 7 ^ f.val * ω := by
    have hT' : (-1 : ℂ) * (∑ r ∈ T, zeta 7 ^ r.val) = -(∑ r ∈ T, zeta 7 ^ r.val) := by ring
    rw [hSsplit, hT', hTcomp]
    linear_combination (zeta 7 ^ a.val + zeta 7 ^ b.val) * hωsq
  rw [hsum5]
  exact numRoots_le_five_of_add
    (hz7 r0) ((hz7 a).mul (hωr.pow 2)).neg ((hz7 b).mul (hωr.pow 2)).neg
    ((hz7 e).mul hωr) ((hz7 f).mul hωr)

private lemma field21_bound21b_case_two_two {α γ δ ω : ℂ}
    (hγi : IsIntegral ℤ γ) (hγm : γ ∈ Complex.cyclotomicIntermediateField 7)
    (hδi : IsIntegral ℤ δ) (hδm : δ ∈ Complex.cyclotomicIntermediateField 7)
    (hωr : IsRootOfUnity ω) (hωsq : 1 + ω = -ω ^ 2)
    (hnr_eq : numRoots α = numRoots (γ + δ * ω))
    (hδ2 : normTrace δ = 2) (hγ2 : normTrace γ = 2)
    (hle2 : normTrace γ ≤ normTrace (γ - δ))
    (hMsub : normTrace (γ - δ) < 11 / 3) :
    numRoots α ≤ 5 := by
  have hγc : IsCyclotomicInt γ := isCyclotomicInt_of_mem (by norm_num) hγi hγm
  have hδc : IsCyclotomicInt δ := isCyclotomicInt_of_mem (by norm_num) hδi hδm
  obtain ⟨εg, S, hεg, hScard, hγeq⟩ := eq_sum_three_of_normTrace_two hγi hγm hγ2
  obtain ⟨εd, T, hεd, hTcard, hδeq⟩ := eq_sum_three_of_normTrace_two hδi hδm hδ2
  set ε' : ℂ := εg * εd
  have hε' : ε' = 1 ∨ ε' = -1 := by
    rcases hεg with rfl | rfl <;> rcases hεd with rfl | rfl <;> simp [ε']
  have hεg2 : εg * εg = 1 := by rcases hεg with rfl | rfl <;> norm_num
  have hεgr : IsRootOfUnity εg := by
    rcases hεg with rfl | rfl
    · exact isRootOfUnity_one
    · exact isRootOfUnity_neg_one
  have hnr_rot : numRoots ((∑ r ∈ S, zeta 7 ^ r.val) +
      ε' * (∑ r ∈ T, zeta 7 ^ r.val) * ω) = numRoots α := by
    rw [hnr_eq, ← numRoots_mul_rootOfUnity
      (hγc.add (hδc.mul (IsCyclotomicInt.of_isRootOfUnity hωr))) hεgr]
    congr 1; symm; rw [hγeq, hδeq]
    calc εg * (εg * ∑ r ∈ S, zeta 7 ^ r.val + εd * (∑ r ∈ T, zeta 7 ^ r.val) * ω)
        = (εg * εg) * ∑ r ∈ S, zeta 7 ^ r.val +
          (εg * εd) * (∑ r ∈ T, zeta 7 ^ r.val) * ω := by ring
      _ = (∑ r ∈ S, zeta 7 ^ r.val) + ε' * (∑ r ∈ T, zeta 7 ^ r.val) * ω := by
          rw [hεg2, one_mul]
  have hnt_rot : normTrace ((∑ r ∈ S, zeta 7 ^ r.val) - ε' * ∑ r ∈ T, zeta 7 ^ r.val) =
      normTrace (γ - δ) := by
    have hsub : εg * (γ - δ) =
        (∑ r ∈ S, zeta 7 ^ r.val) - ε' * ∑ r ∈ T, zeta 7 ^ r.val := by
      rw [hγeq, hδeq]
      calc εg * (εg * ∑ r ∈ S, zeta 7 ^ r.val - εd * ∑ r ∈ T, zeta 7 ^ r.val)
          = (εg * εg) * ∑ r ∈ S, zeta 7 ^ r.val - (εg * εd) * ∑ r ∈ T, zeta 7 ^ r.val := by ring
        _ = (∑ r ∈ S, zeta 7 ^ r.val) - ε' * ∑ r ∈ T, zeta 7 ^ r.val := by rw [hεg2, one_mul]
    rw [← hsub]
    exact normTrace_mul_rootOfUnity (hγc.sub hδc) hεgr
  have hST_le : (S ∩ T).card ≤ 3 :=
    (Finset.card_le_card Finset.inter_subset_left).trans hScard.le
  have hSdiff : (S \ T).card = 3 - (S ∩ T).card := by
    have := Finset.card_sdiff_add_card_inter S T; omega
  have hTdiff : (T \ S).card = 3 - (S ∩ T).card := by
    have := Finset.card_sdiff_add_card_inter T S; rw [Finset.inter_comm] at this; omega
  have hz7 : ∀ m : Fin 7, IsRootOfUnity (zeta 7 ^ m.val) := fun m =>
    (isRootOfUnity_zeta (N := 7) (by norm_num)).pow m.val
  rcases hε' with hε'1 | hε'm1
  · by_cases hne : (S ∩ T).Nonempty
    · obtain ⟨r0, hr0⟩ := hne
      have hr0S : r0 ∈ S := (Finset.mem_inter.mp hr0).left
      have hr0T : r0 ∈ T := (Finset.mem_inter.mp hr0).right
      have hS2 : (S.erase r0).card = 2 := by rw [Finset.card_erase_of_mem hr0S, hScard]
      have hT2 : (T.erase r0).card = 2 := by rw [Finset.card_erase_of_mem hr0T, hTcard]
      obtain ⟨a, b, hab, hSeq⟩ := Finset.card_eq_two.mp hS2
      obtain ⟨c, d, hcd, hTeq⟩ := Finset.card_eq_two.mp hT2
      have hsum5 : (∑ r ∈ S, zeta 7 ^ r.val) + (1 : ℂ) * (∑ r ∈ T, zeta 7 ^ r.val) * ω =
          (-(zeta 7 ^ r0.val * ω ^ 2)) + zeta 7 ^ a.val + zeta 7 ^ b.val +
            zeta 7 ^ c.val * ω + zeta 7 ^ d.val * ω := by
        rw [← Finset.add_sum_erase S _ hr0S, ← Finset.add_sum_erase T _ hr0T,
          hSeq, hTeq, Finset.sum_pair hab, Finset.sum_pair hcd]
        linear_combination zeta 7 ^ r0.val * hωsq
      rw [← hnr_rot, hε'1, hsum5]
      exact numRoots_le_five_of_add
        ((hz7 r0).mul (hωr.pow 2)).neg (hz7 a) (hz7 b)
        ((hz7 c).mul hωr) ((hz7 d).mul hωr)
    · have hk0 : (S ∩ T).card = 0 :=
        Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hne)
      rw [hε'1, one_mul, normTrace_sub_indicators_fin7, hSdiff, hTdiff, hk0] at hnt_rot
      norm_num at hnt_rot; linarith
  · rw [hε'm1] at hnt_rot
    have hplus : (∑ r ∈ S, zeta 7 ^ r.val) - (-1 : ℂ) * ∑ r ∈ T, zeta 7 ^ r.val =
        (∑ r ∈ S, zeta 7 ^ r.val) + ∑ r ∈ T, zeta 7 ^ r.val := by ring
    rw [hplus, normTrace_add_indicators_fin7, hSdiff, hTdiff] at hnt_rot
    have hk : (S ∩ T).card = 0 ∨ (S ∩ T).card = 1 ∨ (S ∩ T).card = 2 ∨ (S ∩ T).card = 3 := by
      omega
    rcases hk with hk | hk | hk | hk
    · rw [hk] at hnt_rot; norm_num at hnt_rot; linarith
    · rw [← hnr_rot, hε'm1]
      exact field21_bound21b_neg_inter_one hωr hωsq hScard hTcard hk
    · rw [hk] at hnt_rot; norm_num at hnt_rot; linarith
    · rw [hk] at hnt_rot; norm_num at hnt_rot; linarith

/-- **Lemma 7.0.5.** If `α` is an algebraic integer of `ℚ(ζ₂₁)` with `normTrace α < 23 / 6`, then
`numRoots α ≤ 5`. -/
theorem field21_numRoots_le_five_of_normTrace_lt {α : ℂ} (hint : IsIntegral ℤ α)
    (hmem : α ∈ Complex.cyclotomicIntermediateField 21) (hM : normTrace α < 23 / 6) :
    numRoots α ≤ 5 := by
  obtain ⟨k, γ, δ, ω, hω, hγi, hγm, hδi, hδm, hαeq, hle1, hle2, hnt⟩ :=
    exists_decomp_21_sorted hint hmem
  have hαc : IsCyclotomicInt α := isCyclotomicInt_of_mem (by norm_num) hint hmem
  have hγc : IsCyclotomicInt γ := isCyclotomicInt_of_mem (by norm_num) hγi hγm
  have hδc : IsCyclotomicInt δ := isCyclotomicInt_of_mem (by norm_num) hδi hδm
  have hωr : IsRootOfUnity ω := by
    rcases hω with rfl | rfl
    · exact isRootOfUnity_zeta (N := 3) (by norm_num)
    · exact (isRootOfUnity_zeta (N := 3) (by norm_num)).pow 2
  have hωsq : 1 + ω = -ω ^ 2 := by
    rcases hω with rfl | rfl
    · linear_combination zeta3_sq_add_zeta3_add_one
    · have h3 : zeta 3 ^ 3 = 1 := zeta_pow_self 3
      linear_combination zeta 3 * h3 + zeta3_sq_add_zeta3_add_one
  have hnr_eq : numRoots α = numRoots (γ + δ * ω) := by
    rw [← hαeq]
    exact (numRoots_mul_rootOfUnity hαc
      ((isRootOfUnity_zeta (N := 3) (by norm_num)).pow k.val)).symm
  have hnr_add : numRoots α ≤ numRoots γ + numRoots δ := by
    rw [hnr_eq]
    calc numRoots (γ + δ * ω) ≤ numRoots γ + numRoots (δ * ω) :=
          numRoots_add_le hγc (hδc.mul (IsCyclotomicInt.of_isRootOfUnity hωr))
      _ = numRoots γ + numRoots δ := by rw [mul_comm, numRoots_mul_rootOfUnity hδc hωr]
  have hnr_sub_add : numRoots α ≤ numRoots (γ - δ) + numRoots δ := by
    rw [hnr_eq]
    have hrew : γ + δ * ω = (γ - δ) + (-δ) * ω ^ 2 := by linear_combination δ * hωsq
    rw [hrew]
    calc numRoots ((γ - δ) + (-δ) * ω ^ 2)
        ≤ numRoots (γ - δ) + numRoots ((-δ) * ω ^ 2) :=
          numRoots_add_le (hγc.sub hδc)
            (hδc.neg.mul (IsCyclotomicInt.of_isRootOfUnity (hωr.pow 2)))
      _ = numRoots (γ - δ) + numRoots δ := by
          rw [mul_comm, numRoots_mul_rootOfUnity hδc.neg (hωr.pow 2), numRoots_neg hδc]
  have hsum_lt : normTrace γ + normTrace δ + normTrace (γ - δ) < 23 / 3 := by linarith
  by_cases hδ0 : δ = 0
  · rw [hδ0, numRoots_zero, add_zero] at hnr_add
    have hMγ4 : normTrace γ < 4 := by
      rw [hδ0, normTrace_zero, sub_zero] at hnt; linarith
    have hnrγ : numRoots γ ≤ 3 := by
      by_contra h; linarith [field7_four_le_normTrace_of_four_le_numRoots hγi hγm (by omega)]
    omega
  · have hMδ1 : 1 ≤ normTrace δ := one_le_normTrace_of_ne_zero hδi hδ0
    by_cases hδlt2 : normTrace δ < 2
    · have hnrδ : numRoots δ ≤ 2 := numRoots_le_two_of_normTrace_lt_two_7 hδi hδm hδlt2
      have hMγ4 : normTrace γ < 4 := by linarith
      have hnrγ : numRoots γ ≤ 3 := by
        by_contra h; linarith [field7_four_le_normTrace_of_four_le_numRoots hγi hγm (by omega)]
      omega
    · push Not at hδlt2
      have hMsub4 : normTrace (γ - δ) < 4 := by linarith
      have hMγ4 : normTrace γ < 4 := by linarith
      have hMδ4 : normTrace δ < 4 := by linarith
      have hnr3 : ∀ {x : ℂ}, IsIntegral ℤ x → x ∈ Complex.cyclotomicIntermediateField 7 →
          normTrace x < 4 → numRoots x ≤ 3 := fun hi hm hlt => by
        by_contra h; linarith [field7_four_le_normTrace_of_four_le_numRoots hi hm (by omega)]
      by_cases hδ73 : normTrace δ = 7 / 3
      · have := numRoots_le_two_of_normTrace_seven_thirds hδi hδm hδ73
        have := hnr3 hγi hγm hMγ4; omega
      by_cases hγ73 : normTrace γ = 7 / 3
      · have := numRoots_le_two_of_normTrace_seven_thirds hγi hγm hγ73
        have := hnr3 hδi hδm hMδ4; omega
      by_cases hsub73 : normTrace (γ - δ) = 7 / 3
      · have := numRoots_le_two_of_normTrace_seven_thirds (hγi.sub hδi) (sub_mem hγm hδm) hsub73
        have := hnr3 hδi hδm hMδ4; omega
      have hδ2 : normTrace δ = 2 := by
        rcases normTrace_bound7_vals hδi hδm hMδ4 with h | h | h | h | h | h <;> first
          | exact h | contradiction | linarith
      have hγ2 : normTrace γ = 2 := by
        rcases normTrace_bound7_vals hγi hγm hMγ4 with h | h | h | h | h | h <;> first
          | exact h | contradiction | linarith
      exact field21_bound21b_case_two_two hγi hγm hδi hδm hωr hωsq hnr_eq hδ2 hγ2 hle2
        (by linarith)

/-- **Lemma 7.0.6**, corrected. If `α` is an algebraic integer of `ℚ(ζ₂₁)` with `numRoots α = 2`,
then `normTrace α ≥ 2`, or `normTrace α = 5 / 3`, or `normTrace α = 11 / 6`. The paper omits the
third alternative, which occurs for `1 - ζ₇ * ζ₃`
(`field21_normTrace_one_sub_zeta7_mul_zeta3`): when `γ` and `δ` are distinct roots of unity the
paper's argument gives `ℳ(γ - δ) ≥ 5 / 3`, hence `ℳ(α) ≥ 11 / 6` rather than `ℳ(α) ≥ 2`. -/
theorem field21_normTrace_of_numRoots_eq_two {α : ℂ} (hint : IsIntegral ℤ α)
    (hmem : α ∈ Complex.cyclotomicIntermediateField 21) (hnum : numRoots α = 2) :
    (2 : ℝ) ≤ normTrace α ∨ normTrace α = 5 / 3 ∨ normTrace α = 11 / 6 := by
  by_cases hge : (2 : ℝ) ≤ normTrace α
  · exact Or.inl hge
  push Not at hge
  right
  obtain ⟨k, γ, δ, ω, _, hγi, hγm, hδi, hδm, hαeq, hle1, hle2, hnt⟩ :=
    exists_decomp_21_sorted hint hmem
  have hαc : IsCyclotomicInt α := isCyclotomicInt_of_mem (by norm_num) hint hmem
  have hγc : IsCyclotomicInt γ := isCyclotomicInt_of_mem (by norm_num) hγi hγm
  have hδc : IsCyclotomicInt δ := isCyclotomicInt_of_mem (by norm_num) hδi hδm
  by_cases hδ0 : δ = 0
  · rw [hδ0, zero_mul, add_zero] at hαeq
    have hMγ : normTrace γ = normTrace α := by
      rw [← hαeq]
      exact normTrace_mul_rootOfUnity hαc ((isRootOfUnity_zeta (N := 3) (by norm_num)).pow k.val)
    have hnrγ : numRoots γ = 2 := by
      rw [← hαeq, numRoots_mul_rootOfUnity hαc
        ((isRootOfUnity_zeta (N := 3) (by norm_num)).pow k.val), hnum]
    have hge53 : (5 / 3 : ℝ) ≤ normTrace γ :=
      five_thirds_le_normTrace_of_two_le_numRoots_7 hγi hγm (by omega)
    rcases normTrace_bound7_vals hγi hγm (by linarith) with h | h | h | h | h | h <;>
      exact Or.inl (by linarith)
  · have hMδ1 : 1 ≤ normTrace δ := one_le_normTrace_of_ne_zero hδi hδ0
    have hsum : normTrace γ + normTrace δ + normTrace (γ - δ) < 4 := by linarith
    have hδvals := normTrace_bound7_vals hδi hδm (by linarith)
    have hγvals := normTrace_bound7_vals hγi hγm (by linarith)
    have hsubvals := normTrace_bound7_vals (hγi.sub hδi) (sub_mem hγm hδm) (by linarith)
    have hMδ1' : normTrace δ = 1 := by
      rcases hδvals with h | h | h | h | h | h <;> first | exact h | linarith
    have hMγ1' : normTrace γ = 1 := by
      rcases hγvals with h | h | h | h | h | h <;> first | exact h | linarith
    have hMsub : normTrace (γ - δ) = 1 ∨ normTrace (γ - δ) = 5 / 3 := by
      rcases hsubvals with h | h | h | h | h | h <;>
        first | exact Or.inl h | exact Or.inr h | linarith
    rcases hMsub with hsub1 | hsub53
    · exfalso
      obtain ⟨εg, ag, hεg, hγeq⟩ := eq_pm_zeta7_of_normTrace_one hγi hγm hMγ1'
      obtain ⟨εd, ad, hεd, hδeq⟩ := eq_pm_zeta7_of_normTrace_one hδi hδm hMδ1'
      have hnt_rot : normTrace (1 - (εg * εd) * zeta 7 ^ (ad - ag).val) = 1 := by
        have hεg2 : εg * εg = 1 := by rcases hεg with rfl | rfl <;> norm_num
        have hrot : εg * zeta 7 ^ (-ag).val * (γ - δ) =
            1 - (εg * εd) * zeta 7 ^ (ad - ag).val := by
          rw [hγeq, hδeq]
          calc εg * zeta 7 ^ (-ag).val * (εg * zeta 7 ^ ag.val - εd * zeta 7 ^ ad.val)
              = (εg * εg) * (zeta 7 ^ (-ag).val * zeta 7 ^ ag.val) -
                (εg * εd) * (zeta 7 ^ (-ag).val * zeta 7 ^ ad.val) := by ring
            _ = 1 - (εg * εd) * zeta 7 ^ (ad - ag).val := by
                rw [hεg2, one_mul, zeta_pow_neg_fin, zeta_pow_add_fin, neg_add_eq_sub]
        rw [← hrot, normTrace_mul_rootOfUnity (hγc.sub hδc)
          (isRootOfUnity_pm_zeta (by norm_num) hεg (-ag)), hsub1]
      have hε' : εg * εd = 1 ∨ εg * εd = -1 := by
        rcases hεg with rfl | rfl <;> rcases hεd with rfl | rfl <;> simp
      by_cases h0 : ad - ag = 0
      · rw [h0, Fin.val_zero, pow_zero, mul_one] at hnt_rot
        rcases hε' with h1 | hm1
        · rw [h1, sub_self, normTrace_zero] at hnt_rot; norm_num at hnt_rot
        · rw [hm1] at hnt_rot
          have h2 : (1 : ℂ) - (-1 : ℂ) = ((2 : ℤ) : ℂ) := by norm_num
          rw [h2, normTrace_int] at hnt_rot; norm_num at hnt_rot
      · have h0' : (0 : Fin 7) ≠ ad - ag := Ne.symm h0
        rcases hε' with h1 | hm1
        · rw [h1, one_mul] at hnt_rot
          have heq : (1 : ℂ) - zeta 7 ^ (ad - ag).val =
              (∑ r ∈ ({0} : Finset (Fin 7)), zeta 7 ^ r.val) -
              ∑ r ∈ ({ad - ag} : Finset (Fin 7)), zeta 7 ^ r.val := by simp
          rw [heq, normTrace_sub_indicators_fin7] at hnt_rot
          have h1c : (({ad - ag} : Finset (Fin 7)) \ {0}).card = 1 := by
            rw [Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem (by simp [h0']),
              Finset.card_singleton]
          have h2c : (({0} : Finset (Fin 7)) \ {ad - ag}).card = 1 := by
            rw [Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem (by simp [h0]),
              Finset.card_singleton]
          rw [h1c, h2c] at hnt_rot; norm_num at hnt_rot
        · rw [hm1] at hnt_rot
          have heq : (1 : ℂ) - (-1 : ℂ) * zeta 7 ^ (ad - ag).val =
              ∑ r ∈ ({0, ad - ag} : Finset (Fin 7)), zeta 7 ^ r.val := by
            rw [Finset.sum_pair h0', Fin.val_zero, pow_zero]; ring
          rw [heq, normTrace_indicator_fin7, Finset.card_pair h0'] at hnt_rot
          norm_num at hnt_rot
    · exact Or.inr (by linarith)

/-- The algebraic integer `α = 1 - ζ₇ * ζ₃` of `ℚ(ζ₂₁)` has `numRoots α = 2` and
`normTrace α = 11 / 6`, so it satisfies neither `normTrace α ≥ 2` nor `normTrace α = 5 / 3`.
This is why Lemma 7.0.6 needs the extra alternative `11 / 6`. -/
theorem field21_normTrace_one_sub_zeta7_mul_zeta3 :
    let α : ℂ := 1 - zeta 7 * zeta 3
    IsIntegral ℤ α ∧ α ∈ Complex.cyclotomicIntermediateField 21 ∧
    numRoots α = 2 ∧ normTrace α = 11 / 6 ∧
    ¬ ((2 : ℝ) ≤ normTrace α ∨ normTrace α = 5 / 3) := by
  set α : ℂ := 1 - zeta 7 * zeta 3
  have hz7 : IsRootOfUnity (zeta 7) := isRootOfUnity_zeta (N := 7) (by norm_num)
  have hz3 : IsRootOfUnity (zeta 3) := isRootOfUnity_zeta (N := 3) (by norm_num)
  have hint : IsIntegral ℤ α := isIntegral_one.sub (hz7.isIntegral.mul hz3.isIntegral)
  have hmem : α ∈ Complex.cyclotomicIntermediateField 21 :=
    sub_mem (one_mem _) (mul_mem zeta7_mem_21 zeta3_mem_21)
  have hcyc : IsCyclotomicInt α := isCyclotomicInt_of_mem (by norm_num) hint hmem
  have hM : normTrace α = 11 / 6 := by
    have heq : α = (1 : ℂ) + (-zeta 7) * zeta 3 := by simp only [α]; ring
    rw [heq]
    have hnt := normTrace_add_mul_zeta3 isIntegral_one (one_mem _) hz7.isIntegral.neg
      (neg_mem zeta_mem_cyclotomicIntermediateField)
    have hM1 : normTrace (1 : ℂ) = 1 := normTrace_rootOfUnity isRootOfUnity_one
    have hM2 : normTrace (-zeta 7) = 1 := normTrace_rootOfUnity hz7.neg
    have hM3 : normTrace ((1 : ℂ) - (-zeta 7)) = 5 / 3 := by
      have h01 : (0 : Fin 7) ≠ (1 : Fin 7) := by decide
      have hs : (1 : ℂ) - (-zeta 7) = ∑ r ∈ ({0, 1} : Finset (Fin 7)), zeta 7 ^ r.val := by
        rw [Finset.sum_pair h01]; simp
      rw [hs, normTrace_indicator_fin7, Finset.card_pair h01]; norm_num
    linarith
  have hnr : numRoots α = 2 := by
    have hle : numRoots α ≤ 2 := by
      have := numRoots_le_two_of_add isRootOfUnity_one (hz7.mul hz3).neg
      simpa [α, sub_eq_add_neg] using this
    have hne0 : numRoots α ≠ 0 := by
      intro h0
      have hα0 := (numRoots_eq_zero_iff hcyc).mp h0
      rw [hα0, normTrace_zero] at hM; norm_num at hM
    have hne1 : numRoots α ≠ 1 := by
      intro h1
      have hrot := (numRoots_eq_one_iff hcyc).mp h1
      rw [normTrace_rootOfUnity hrot] at hM; norm_num at hM
    omega
  refine ⟨hint, hmem, hnr, hM, ?_⟩
  rw [hM]; norm_num

/-- If `α` is an algebraic integer of `ℚ(ζ₂₁)` with `numRoots α ≥ 2`, then
`normTrace α ≥ 5 / 3`. -/
theorem five_thirds_le_normTrace_of_two_le_numRoots_21 {α : ℂ} (hint : IsIntegral ℤ α)
    (hmem : α ∈ Complex.cyclotomicIntermediateField 21) (hnum : 2 ≤ numRoots α) :
    (5 / 3 : ℝ) ≤ normTrace α := by
  by_cases h2 : numRoots α = 2
  · rcases field21_normTrace_of_numRoots_eq_two hint hmem h2 with h | h | h <;> linarith
  · have h3 : 3 ≤ numRoots α := by omega
    by_contra hlt
    push Not at hlt
    obtain ⟨_, _, _, _, _, _, _, _, _, hM2⟩ := field21_eq_of_normTrace_lt_nine_fourths hint hmem
        (by linarith) h3
    linarith

end Papers.arxiv_1004_0665
