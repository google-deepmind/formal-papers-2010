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

public import Papers.arxiv_1004_0665.Cyclotomic84.Field21

/-!
# Section 7 (Part 3): Analysis of the Field $\mathbb{Q}(\zeta_{84})$

This module completes Section 7 ("An analysis of the field $\mathbb{Q}(\zeta_{84})$") of
Calegari–Morrison–Snyder (arXiv:1004.0665v2) under standard Lean axioms, building on `Field7` and
`Field21`:
- **Lemma 7.0.7 (`field84_eq_of_normTrace_lt_nine_fourths`)**: Every algebraic integer
  $\alpha \in \mathbb{Q}(\zeta_{84})$
  with $\mathscr{M}(\alpha) < 9/4$ and $\mathscr{N}(\alpha) \ge 3$ has the form
  $\zeta_{84}^r (1 + \zeta_7^i + \zeta_7^j)$ ($i, j$ distinct nonzero) with
  $\mathscr{M}(\alpha) = 2$.
- **Lemma 7.0.8 (`field84_classification_of_normTrace_lt`,
  `field84_normTrace_of_numRoots_eq_two`)**: Classification of algebraic
  integers $\alpha \in \mathbb{Q}(\zeta_{84})$ with $\mathscr{M}(\alpha) < 17/6$, together with
  the sharp repaired two-root bound
  $\mathscr{N}(\alpha) = 2 \Rightarrow \mathscr{M}(\alpha) \ge 2 \vee \mathscr{M}(\alpha) = 5/3
  \vee \mathscr{M}(\alpha) = 11/6$ (and corollaries $\mathscr{N}(\alpha) \ge 2 \Rightarrow
  \mathscr{M}(\alpha) \ge 5/3$ and $\mathscr{N}(\alpha) \ge 3 \Rightarrow
  \mathscr{M}(\alpha) \ge 2$).
- **Lemma 7.0.9 (`field84_normTrace_ge_or_numRoots_le_five`)**: Every algebraic integer
  $\alpha \in \mathbb{Q}(\zeta_{84})$
  satisfies $\mathscr{M}(\alpha) \ge 23/6$ or $\mathscr{N}(\alpha) \le 5$.
-/

public section

open scoped BigOperators ComplexConjugate Real Polynomial
open Complex Polynomial

namespace Papers.arxiv_1004_0665

attribute [local instance] Complex.isCyclotomicExtension_cyclotomicIntermediateField

/-! ### 1. Decomposition $\mathbb{Q}(\zeta_{84}) = \mathbb{Q}(\zeta_{21})[\zeta_4]$ -/

private lemma cyclotomicIntermediateField_42_eq_21 :
    Complex.cyclotomicIntermediateField 42 = Complex.cyclotomicIntermediateField 21 := by
  apply le_antisymm
  · rw [Complex.cyclotomicIntermediateField_le_iff]
    intro z _ hz
    have hzsq : (z ^ 21) ^ 2 = 1 := by rw [← pow_mul]; exact hz
    rcases sq_eq_one_iff.mp hzsq with h1 | hm1
    · exact Complex.mem_cyclotomicIntermediateField_of_pow_eq_one h1
    · have hneg : (-z) ^ 21 = 1 := by rw [neg_pow, Odd.neg_one_pow (by decide), hm1]; ring
      simpa using neg_mem (Complex.mem_cyclotomicIntermediateField_of_pow_eq_one hneg)
  · exact Complex.cyclotomicIntermediateField_le_of_dvd (by norm_num) ⟨2, by norm_num⟩

private lemma zeta84_pow_42_eq_neg_one : zeta 84 ^ 42 = -1 := by
  have hsq : (zeta 84 ^ 42) ^ 2 = 1 := by
    rw [← pow_mul]; exact zeta_pow_self 84
  rcases sq_eq_one_iff.mp hsq with h1 | hm1
  · exfalso
    have hprim : IsPrimitiveRoot (zeta 84) 84 := isPrimitiveRoot_zeta (by norm_num)
    have hdvd : 84 ∣ 42 := (hprim.pow_eq_one_iff_dvd 42).mp h1
    omega
  · exact hm1

private lemma zeta4_sq_eq_neg_one : zeta 4 ^ 2 = -1 := by
  have hsq : (zeta 4 ^ 2) ^ 2 = 1 := by rw [← pow_mul]; exact zeta_pow_self 4
  rcases sq_eq_one_iff.mp hsq with h1 | hm1
  · exfalso
    have hprim : IsPrimitiveRoot (zeta 4) 4 := isPrimitiveRoot_zeta (by norm_num)
    have hdvd : 4 ∣ 2 := (hprim.pow_eq_one_iff_dvd 2).mp h1
    omega
  · exact hm1

private lemma exists_zeta84_of_pm_zeta4_zeta21 {ε : ℂ} (hε : ε = 1 ∨ ε = -1)
    (a : Fin 4) (b : Fin 21) :
    ∃ r : Fin 84, ε * zeta 4 ^ a.val * zeta 21 ^ b.val = zeta 84 ^ r.val := by
  have h4 : zeta 4 = zeta 84 ^ 21 := (zeta_mul_pow_left_field (by norm_num) (by norm_num)).symm
  have h21 : zeta 21 = zeta 84 ^ 4 := (zeta_mul_pow_left_field (by norm_num) (by norm_num)).symm
  have hεp : ∃ e : ℕ, ε = zeta 84 ^ e := by
    rcases hε with rfl | rfl
    · exact ⟨0, by simp⟩
    · exact ⟨42, zeta84_pow_42_eq_neg_one.symm⟩
  obtain ⟨e, rfl⟩ := hεp
  refine ⟨⟨(e + 21 * a.val + 4 * b.val) % 84, Nat.mod_lt _ (by norm_num)⟩, ?_⟩
  rw [h4, h21, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add, zeta_pow_mod_field]

/-- Decomposition of algebraic integers in $\mathbb{Q}(\zeta_{84})$ over $\mathbb{Q}(\zeta_{21})$:
every algebraic integer $\alpha \in \mathbb{Q}(\zeta_{84})$ can be written as
$\alpha = \gamma + \delta \zeta_4$ with $\gamma, \delta$ algebraic integers in
$\mathbb{Q}(\zeta_{21})$ and $\mathscr{M}(\alpha) = \mathscr{M}(\gamma) + \mathscr{M}(\delta)$. -/
theorem exists_decomp_84 {α : ℂ} (hint : IsIntegral ℤ α)
    (hmem : α ∈ Complex.cyclotomicIntermediateField 84) :
    ∃ γ δ : ℂ,
      IsIntegral ℤ γ ∧ γ ∈ Complex.cyclotomicIntermediateField 21 ∧
      IsIntegral ℤ δ ∧ δ ∈ Complex.cyclotomicIntermediateField 21 ∧
      α = γ + δ * zeta 4 ∧
      normTrace α = normTrace γ + normTrace δ := by
  have hmem84 : α ∈ Complex.cyclotomicIntermediateField (2 * 42) := hmem
  obtain ⟨c, hc, hα, hnt⟩ :=
    exists_decomp_prime_dvd (p := 2) (M := 42) Nat.prime_two (by norm_num) ⟨21, by norm_num⟩ hint
      hmem84
  have hz84 : zeta 84 = zeta 42 ^ 32 * zeta 4 := by
    have h42 : zeta 42 = zeta 84 ^ 2 :=
      (zeta_mul_pow_left_field (by norm_num) (by norm_num)).symm
    have h4 : zeta 4 = zeta 84 ^ 21 :=
      (zeta_mul_pow_left_field (by norm_num) (by norm_num)).symm
    rw [h42, h4, ← pow_mul, ← pow_add, zeta_pow_mod_field]
    norm_num
  set γ : ℂ := c 0
  set δ : ℂ := c 1 * zeta 42 ^ 32
  have hγi : IsIntegral ℤ γ := (hc 0).left
  have hγm : γ ∈ Complex.cyclotomicIntermediateField 21 := by
    rw [← cyclotomicIntermediateField_42_eq_21]; exact (hc 0).right
  have hz42r : IsRootOfUnity (zeta 42 ^ 32) := (isRootOfUnity_zeta (N := 42) (by norm_num)).pow 32
  have hδi : IsIntegral ℤ δ := (hc 1).left.mul hz42r.isIntegral
  have hδm : δ ∈ Complex.cyclotomicIntermediateField 21 := by
    rw [← cyclotomicIntermediateField_42_eq_21]
    exact mul_mem (hc 1).right (pow_mem zeta_mem_cyclotomicIntermediateField _)
  have hc1c : IsCyclotomicInt (c 1) :=
    isCyclotomicInt_of_mem (by norm_num) (hc 1).left (hc 1).right
  have hMδ : normTrace δ = normTrace (c 1) := by
    simp only [δ, mul_comm (c 1)]
    exact normTrace_mul_rootOfUnity hc1c hz42r
  refine ⟨γ, δ, hγi, hγm, hδi, hδm, ?_, ?_⟩
  · rw [hα, Fin.sum_univ_two]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_one, pow_one, γ, δ]
    rw [hz84]; ring
  · rw [hnt, Fin.sum_univ_two, ← hMδ]

private lemma neg_zeta4_mul_decomp (γ δ : ℂ) :
    (-zeta 4) * (γ + δ * zeta 4) = δ + (-γ) * zeta 4 := by
  linear_combination -δ * zeta4_sq_eq_neg_one

private lemma zeta4_pow_three : zeta 4 ^ (3 : Fin 4).val = -zeta 4 := by
  have hv : (3 : Fin 4).val = 3 := rfl
  rw [hv]
  calc zeta 4 ^ 3 = zeta 4 ^ 2 * zeta 4 := by ring
    _ = -zeta 4 := by rw [zeta4_sq_eq_neg_one]; ring

/-! ### 2. Lemma 7.0.7 (`field84_eq_of_normTrace_lt_nine_fourths`) -/

/-- **Lemma 7.0.7 (`lemma:lazier`)**: If $\alpha \in \mathbb{Q}(\zeta_{84})$ is an algebraic
integer with $\mathscr{M}(\alpha) < 9/4$ and $\mathscr{N}(\alpha) \ge 3$, then
$\alpha = \zeta_{84}^r (1 + \zeta_7^i + \zeta_7^j)$ for some $r \in \mathrm{Fin}\,84$ and distinct
nonzero $i, j \in \mathrm{Fin}\,7$, and $\mathscr{M}(\alpha) = 2$. -/
theorem field84_eq_of_normTrace_lt_nine_fourths {α : ℂ} (hint : IsIntegral ℤ α)
    (hmem : α ∈ Complex.cyclotomicIntermediateField 84)
    (hM : normTrace α < 9 / 4) (hnum : 3 ≤ numRoots α) :
    ∃ (r : Fin 84) (i j : Fin 7), i ≠ 0 ∧ j ≠ 0 ∧ i ≠ j ∧
      α = zeta 84 ^ r.val * (1 + zeta 7 ^ i.val + zeta 7 ^ j.val) ∧
      normTrace α = 2 := by
  obtain ⟨γ, δ, hγi, hγm, hδi, hδm, hαeq, hnt⟩ := exists_decomp_84 hint hmem
  have hγc : IsCyclotomicInt γ := isCyclotomicInt_of_mem (by norm_num) hγi hγm
  have hδc : IsCyclotomicInt δ := isCyclotomicInt_of_mem (by norm_num) hδi hδm
  have hz4 : IsRootOfUnity (zeta 4) := isRootOfUnity_zeta (N := 4) (by norm_num)
  have hnr_add : numRoots α ≤ numRoots γ + numRoots δ := by
    rw [hαeq]
    calc numRoots (γ + δ * zeta 4) ≤ numRoots γ + numRoots (δ * zeta 4) :=
          numRoots_add_le hγc (hδc.mul (IsCyclotomicInt.of_isRootOfUnity hz4))
      _ = numRoots γ + numRoots δ := by rw [mul_comm, numRoots_mul_rootOfUnity hδc hz4]
  have hzero : γ = 0 ∨ δ = 0 := by
    by_contra hboth
    push Not at hboth
    rcases hboth with ⟨hγ0, hδ0⟩
    have hMγ1 : 1 ≤ normTrace γ := one_le_normTrace_of_ne_zero hγi hγ0
    have hMδ1 : 1 ≤ normTrace δ := one_le_normTrace_of_ne_zero hδi hδ0
    by_cases hγr : IsRootOfUnity γ
    · have hnrγ : numRoots γ = 1 := (numRoots_eq_one_iff hγc).mpr hγr
      have hδnr : ¬ IsRootOfUnity δ := fun hδr => by
        have hnrδ : numRoots δ = 1 := (numRoots_eq_one_iff hδc).mpr hδr
        omega
      have hMδ32 : (3 / 2 : ℝ) ≤ normTrace δ :=
        three_halves_le_normTrace_of_not_rootOfUnity hδc hδ0 hδnr
      linarith
    · have hMγ32 : (3 / 2 : ℝ) ≤ normTrace γ :=
        three_halves_le_normTrace_of_not_rootOfUnity hγc hγ0 hγr
      linarith
  have hred : ∀ (a : Fin 4) (x : ℂ), IsIntegral ℤ x → x ∈ Complex.cyclotomicIntermediateField 21 →
      α = zeta 4 ^ a.val * x →
      ∃ (r : Fin 84) (i j : Fin 7), i ≠ 0 ∧ j ≠ 0 ∧ i ≠ j ∧
        α = zeta 84 ^ r.val * (1 + zeta 7 ^ i.val + zeta 7 ^ j.val) ∧ normTrace α = 2 := by
    intro a x hxi hxm hax
    have hxc : IsCyclotomicInt x := isCyclotomicInt_of_mem (by norm_num) hxi hxm
    have hMx : normTrace x = normTrace α := by
      rw [hax, normTrace_mul_rootOfUnity hxc (hz4.pow a.val)]
    have hnrx : numRoots x = numRoots α := by
      rw [hax, numRoots_mul_rootOfUnity hxc (hz4.pow a.val)]
    obtain ⟨ε, s, i, j, hε, hi, hj, hij, hxeq, hMx2⟩ :=
      field21_eq_of_normTrace_lt_nine_fourths hxi hxm (by linarith) (by omega)
    obtain ⟨r84, hr84⟩ := exists_zeta84_of_pm_zeta4_zeta21 hε a s
    refine ⟨r84, i, j, hi, hj, hij, ?_, by linarith⟩
    rw [hax, hxeq, ← hr84]; ring
  rcases hzero with hγ0 | hδ0
  · exact hred 1 δ hδi hδm (by rw [hαeq, hγ0, zero_add]; simp [mul_comm])
  · exact hred 0 γ hγi hγm (by rw [hαeq, hδ0, zero_mul, add_zero]; simp)

/-! ### 3. Lemma 7.0.8 (`field84_classification_of_normTrace_lt`) and Lower Bounds in
$\mathbb{Q}(\zeta_{84})$ -/

/-- **Cassels' Lemma 3 in $\mathbb{Q}(\zeta_{84})$**: Every algebraic integer
$\alpha \in \mathbb{Q}(\zeta_{84})$ with $\mathscr{N}(\alpha) \ge 3$ satisfies
$\mathscr{M}(\alpha) \ge 2$. -/
theorem two_le_normTrace_of_three_le_numRoots_84 {α : ℂ} (hint : IsIntegral ℤ α)
    (hmem : α ∈ Complex.cyclotomicIntermediateField 84) (hnum : 3 ≤ numRoots α) :
    (2 : ℝ) ≤ normTrace α := by
  by_contra hlt
  push Not at hlt
  obtain ⟨_, _, _, _, _, _, _, hM2⟩ := field84_eq_of_normTrace_lt_nine_fourths hint hmem
      (by linarith) hnum
  linarith

/-- **Lemma 7.0.8 (`lemma:bound84`, sharp repaired two-root bound)**: Every algebraic integer
$\alpha \in \mathbb{Q}(\zeta_{84})$ with $\mathscr{N}(\alpha) = 2$ satisfies
$\mathscr{M}(\alpha) \ge 2$, $\mathscr{M}(\alpha) = 5/3$, or $\mathscr{M}(\alpha) = 11/6$. -/
theorem field84_normTrace_of_numRoots_eq_two {α : ℂ} (hint : IsIntegral ℤ α)
    (hmem : α ∈ Complex.cyclotomicIntermediateField 84) (hnum : numRoots α = 2) :
    (2 : ℝ) ≤ normTrace α ∨ normTrace α = 5 / 3 ∨ normTrace α = 11 / 6 := by
  obtain ⟨γ, δ, hγi, hγm, hδi, hδm, hαeq, hnt⟩ := exists_decomp_84 hint hmem
  have hγc : IsCyclotomicInt γ := isCyclotomicInt_of_mem (by norm_num) hγi hγm
  have hδc : IsCyclotomicInt δ := isCyclotomicInt_of_mem (by norm_num) hδi hδm
  have hz4 : IsRootOfUnity (zeta 4) := isRootOfUnity_zeta (N := 4) (by norm_num)
  by_cases hγ0 : γ = 0
  · have hMδ : normTrace δ = normTrace α := by
      rw [hαeq, hγ0, zero_add, mul_comm, normTrace_mul_rootOfUnity hδc hz4]
    have hnrδ : numRoots δ = 2 := by
      rw [← hnum, hαeq, hγ0, zero_add, mul_comm, numRoots_mul_rootOfUnity hδc hz4]
    rw [← hMδ]
    exact field21_normTrace_of_numRoots_eq_two hδi hδm hnrδ
  · by_cases hδ0 : δ = 0
    · have hαγ : α = γ := by rw [hαeq, hδ0, zero_mul, add_zero]
      rw [hαγ] at hnum ⊢
      exact field21_normTrace_of_numRoots_eq_two hγi hγm hnum
    · left
      have h1 : 1 ≤ normTrace γ := one_le_normTrace_of_ne_zero hγi hγ0
      have h2 : 1 ≤ normTrace δ := one_le_normTrace_of_ne_zero hδi hδ0
      linarith

/-- Lower bound in $\mathbb{Q}(\zeta_{84})$: every algebraic integer
$\alpha \in \mathbb{Q}(\zeta_{84})$ with $\mathscr{N}(\alpha) \ge 2$ satisfies
$\mathscr{M}(\alpha) \ge 5/3$. -/
theorem five_thirds_le_normTrace_of_two_le_numRoots_84 {α : ℂ} (hint : IsIntegral ℤ α)
    (hmem : α ∈ Complex.cyclotomicIntermediateField 84) (hnum : 2 ≤ numRoots α) :
    (5 / 3 : ℝ) ≤ normTrace α := by
  by_cases h2 : numRoots α = 2
  · rcases field84_normTrace_of_numRoots_eq_two hint hmem h2 with h | h | h <;> linarith
  · have h3 : 3 ≤ numRoots α := by omega
    linarith [two_le_normTrace_of_three_le_numRoots_84 hint hmem h3]

/-- **Lemma 7.0.8 (`lemma:bound84`)**: Every algebraic integer $\alpha \in \mathbb{Q}(\zeta_{84})$
with $\mathscr{M}(\alpha) < 17/6$ satisfies either $\mathscr{N}(\alpha) \le 3$ or, up to an $84$th
root of unity, one of the two exceptional $\mathbb{Q}(\zeta_{21})$ forms:
1. $\zeta_7^i + \zeta_7^j + \zeta_7^k - \zeta_3$ ($i, j, k$ distinct nonzero, $\mathscr{M} = 5/2$),
2. $1 + \zeta_7^i - (\zeta_7^j + \zeta_7^k)\zeta_3$ ($i, j, k$ distinct nonzero,
   $\mathscr{M} = 8/3$). -/
theorem field84_classification_of_normTrace_lt {α : ℂ} (hint : IsIntegral ℤ α)
    (hmem : α ∈ Complex.cyclotomicIntermediateField 84) (hM : normTrace α < 17 / 6) :
    numRoots α ≤ 3 ∨
    ∃ r : Fin 84,
      (∃ i j k : Fin 7, i ≠ 0 ∧ j ≠ 0 ∧ k ≠ 0 ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
        zeta 84 ^ r.val * α = zeta 7 ^ i.val + zeta 7 ^ j.val + zeta 7 ^ k.val - zeta 3 ∧
        normTrace α = 5 / 2) ∨
      (∃ i j k : Fin 7, i ≠ 0 ∧ j ≠ 0 ∧ k ≠ 0 ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
        zeta 84 ^ r.val * α =
          1 + zeta 7 ^ i.val - (zeta 7 ^ j.val + zeta 7 ^ k.val) * zeta 3 ∧
        normTrace α = 8 / 3) := by
  obtain ⟨γ, δ, hγi, hγm, hδi, hδm, hαeq, hnt⟩ := exists_decomp_84 hint hmem
  have hγc : IsCyclotomicInt γ := isCyclotomicInt_of_mem (by norm_num) hγi hγm
  have hδc : IsCyclotomicInt δ := isCyclotomicInt_of_mem (by norm_num) hδi hδm
  have hz4 : IsRootOfUnity (zeta 4) := isRootOfUnity_zeta (N := 4) (by norm_num)
  have hred : ∀ (a : Fin 4) (x : ℂ), IsIntegral ℤ x → x ∈ Complex.cyclotomicIntermediateField 21 →
      zeta 4 ^ a.val * α = x →
      numRoots α ≤ 3 ∨
      ∃ r : Fin 84,
        (∃ i j k : Fin 7, i ≠ 0 ∧ j ≠ 0 ∧ k ≠ 0 ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
          zeta 84 ^ r.val * α = zeta 7 ^ i.val + zeta 7 ^ j.val + zeta 7 ^ k.val - zeta 3 ∧
          normTrace α = 5 / 2) ∨
        (∃ i j k : Fin 7, i ≠ 0 ∧ j ≠ 0 ∧ k ≠ 0 ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
          zeta 84 ^ r.val * α =
            1 + zeta 7 ^ i.val - (zeta 7 ^ j.val + zeta 7 ^ k.val) * zeta 3 ∧
          normTrace α = 8 / 3) := by
    intro a x hxi hxm hax
    have hαc : IsCyclotomicInt α := isCyclotomicInt_of_mem (by norm_num) hint hmem
    have hMx : normTrace x = normTrace α := by
      rw [← hax, normTrace_mul_rootOfUnity hαc (hz4.pow a.val)]
    have hnrx : numRoots x = numRoots α := by
      rw [← hax, numRoots_mul_rootOfUnity hαc (hz4.pow a.val)]
    obtain ⟨ε, s, hε, hc⟩ := field21_classification_of_normTrace_lt hxi hxm (by linarith)
    rcases hc with hle3 | hmem7 | ⟨i, j, k, hi, hj, hk, hij, hik, hjk, heq, hM52⟩ |
      ⟨i, j, k, hi, hj, hk, hij, hik, hjk, heq, hM83⟩
    · exact Or.inl (by omega)
    · left
      have hxc : IsCyclotomicInt x := isCyclotomicInt_of_mem (by norm_num) hxi hxm
      have hrot := isRootOfUnity_pm_zeta (by norm_num) hε s
      have hbi : IsIntegral ℤ (ε * zeta 21 ^ s.val * x) := hrot.isIntegral.mul hxi
      have hMb : normTrace (ε * zeta 21 ^ s.val * x) = normTrace α := by
        rw [normTrace_mul_rootOfUnity hxc hrot, hMx]
      have hnrb : numRoots (ε * zeta 21 ^ s.val * x) = numRoots α := by
        rw [numRoots_mul_rootOfUnity hxc hrot, hnrx]
      by_contra hgt
      have h4 : 4 ≤ numRoots (ε * zeta 21 ^ s.val * x) := by omega
      linarith [field7_four_le_normTrace_of_four_le_numRoots hbi hmem7 h4]
    · right
      obtain ⟨r84, hr84⟩ := exists_zeta84_of_pm_zeta4_zeta21 hε a s
      refine ⟨r84, Or.inl ⟨i, j, k, hi, hj, hk, hij, hik, hjk, ?_, by linarith⟩⟩
      rw [← hr84]
      calc ε * zeta 4 ^ a.val * zeta 21 ^ s.val * α
          = ε * zeta 21 ^ s.val * (zeta 4 ^ a.val * α) := by ring
        _ = zeta 7 ^ i.val + zeta 7 ^ j.val + zeta 7 ^ k.val - zeta 3 := by rw [hax, heq]
    · right
      obtain ⟨r84, hr84⟩ := exists_zeta84_of_pm_zeta4_zeta21 hε a s
      refine ⟨r84, Or.inr ⟨i, j, k, hi, hj, hk, hij, hik, hjk, ?_, by linarith⟩⟩
      rw [← hr84]
      calc ε * zeta 4 ^ a.val * zeta 21 ^ s.val * α
          = ε * zeta 21 ^ s.val * (zeta 4 ^ a.val * α) := by ring
        _ = 1 + zeta 7 ^ i.val - (zeta 7 ^ j.val + zeta 7 ^ k.val) * zeta 3 := by rw [hax, heq]
  by_cases hγ0 : γ = 0
  · refine hred 3 δ hδi hδm ?_
    rw [zeta4_pow_three, hαeq, hγ0, zero_add]
    have := neg_zeta4_mul_decomp 0 δ
    simpa using this
  · by_cases hδ0 : δ = 0
    · exact hred 0 γ hγi hγm
        (by rw [Fin.val_zero, pow_zero, one_mul, hαeq, hδ0, zero_mul, add_zero])
    · left
      have hMγ1 : 1 ≤ normTrace γ := one_le_normTrace_of_ne_zero hγi hγ0
      have hMδ1 : 1 ≤ normTrace δ := one_le_normTrace_of_ne_zero hδi hδ0
      have hMγ_lt2 : normTrace γ < 2 := by linarith
      have hMδ_lt2 : normTrace δ < 2 := by linarith
      have hnrγ_le2 : numRoots γ ≤ 2 := by
        by_contra h
        obtain ⟨_, _, _, _, _, _, _, _, _, hM2⟩ := field21_eq_of_normTrace_lt_nine_fourths hγi hγm
            (by linarith) (by omega)
        linarith
      have hnrδ_le2 : numRoots δ ≤ 2 := by
        by_contra h
        obtain ⟨_, _, _, _, _, _, _, _, _, hM2⟩ := field21_eq_of_normTrace_lt_nine_fourths hδi hδm
            (by linarith) (by omega)
        linarith
      have hnr_add : numRoots α ≤ numRoots γ + numRoots δ := by
        rw [hαeq]
        calc numRoots (γ + δ * zeta 4) ≤ numRoots γ + numRoots (δ * zeta 4) :=
              numRoots_add_le hγc (hδc.mul (IsCyclotomicInt.of_isRootOfUnity hz4))
          _ = numRoots γ + numRoots δ := by rw [mul_comm, numRoots_mul_rootOfUnity hδc hz4]
      by_cases hboth2 : numRoots γ = 2 ∧ numRoots δ = 2
      · have h1 := five_thirds_le_normTrace_of_two_le_numRoots_21 hγi hγm (by omega)
        have h2 := five_thirds_le_normTrace_of_two_le_numRoots_21 hδi hδm (by omega)
        linarith
      · omega

/-! ### 4. Lemma 7.0.9 (`field84_normTrace_ge_or_numRoots_le_five`) -/

/-- **Lemma 7.0.9 (`lemma:ubound84`)**: Every algebraic integer
$\alpha \in \mathbb{Q}(\zeta_{84})$ satisfies either $\mathscr{M}(\alpha) \ge 23/6$ or
$\mathscr{N}(\alpha) \le 5$. -/
theorem field84_normTrace_ge_or_numRoots_le_five {α : ℂ} (hint : IsIntegral ℤ α)
    (hmem : α ∈ Complex.cyclotomicIntermediateField 84) :
    (23 / 6 : ℝ) ≤ normTrace α ∨ numRoots α ≤ 5 := by
  by_cases hge : (23 / 6 : ℝ) ≤ normTrace α
  · exact Or.inl hge
  push Not at hge
  right
  obtain ⟨γ, δ, hγi, hγm, hδi, hδm, hαeq, hnt⟩ := exists_decomp_84 hint hmem
  have hγc : IsCyclotomicInt γ := isCyclotomicInt_of_mem (by norm_num) hγi hγm
  have hδc : IsCyclotomicInt δ := isCyclotomicInt_of_mem (by norm_num) hδi hδm
  have hz4 : IsRootOfUnity (zeta 4) := isRootOfUnity_zeta (N := 4) (by norm_num)
  by_cases hγ0 : γ = 0
  · have hMδ : normTrace δ = normTrace α := by
      rw [hαeq, hγ0, zero_add, mul_comm, normTrace_mul_rootOfUnity hδc hz4]
    have hnrδ : numRoots δ = numRoots α := by
      rw [hαeq, hγ0, zero_add, mul_comm, numRoots_mul_rootOfUnity hδc hz4]
    rw [← hnrδ]
    exact field21_numRoots_le_five_of_normTrace_lt hδi hδm (by linarith)
  · by_cases hδ0 : δ = 0
    · have hαγ : α = γ := by rw [hαeq, hδ0, zero_mul, add_zero]
      rw [hαγ] at hge ⊢
      exact field21_numRoots_le_five_of_normTrace_lt hγi hγm hge
    · have hstep : ∀ g d : ℂ,
          IsIntegral ℤ g → g ∈ Complex.cyclotomicIntermediateField 21 → g ≠ 0 →
          IsIntegral ℤ d → d ∈ Complex.cyclotomicIntermediateField 21 → d ≠ 0 →
          normTrace d ≤ normTrace g →
          normTrace g + normTrace d < 23 / 6 →
          numRoots g + numRoots d ≤ 5 := by
        intro g d hgi hgm hg0 hdi hdm hd0 hle hsum
        have hMd1 : 1 ≤ normTrace d := one_le_normTrace_of_ne_zero hdi hd0
        have hMg_lt : normTrace g < 17 / 6 := by linarith
        have hMd_lt2 : normTrace d < 2 := by linarith
        have hnrd_le2 : numRoots d ≤ 2 := by
          by_contra h
          obtain ⟨_, _, _, _, _, _, _, _, _, hM2⟩ := field21_eq_of_normTrace_lt_nine_fourths hdi
              hdm (by linarith) (by omega)
          linarith
        have hgmem84 : g ∈ Complex.cyclotomicIntermediateField 84 :=
          Complex.cyclotomicIntermediateField_le_of_dvd (by norm_num) ⟨4, by norm_num⟩ hgm
        have hgc : IsCyclotomicInt g := isCyclotomicInt_of_mem (by norm_num) hgi hgm
        have hz7 : ∀ m : Fin 7, IsRootOfUnity (zeta 7 ^ m.val) := fun m =>
          (isRootOfUnity_zeta (N := 7) (by norm_num)).pow m.val
        have hz3 : IsRootOfUnity (zeta 3) := isRootOfUnity_zeta (N := 3) (by norm_num)
        by_cases hd2 : 2 ≤ numRoots d
        · have hMd53 : (5 / 3 : ℝ) ≤ normTrace d :=
            five_thirds_le_normTrace_of_two_le_numRoots_21 hdi hdm hd2
          have hMg_lt52 : normTrace g < 5 / 2 := by linarith
          rcases field84_classification_of_normTrace_lt hgi hgmem84 hMg_lt with hle3 |
            ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, hM52⟩ | ⟨_, _, _, _, _, _, _, _, _, _, hM83⟩⟩
          · omega
          · linarith
          · linarith
        · have hnrg_le4 : numRoots g ≤ 4 := by
            rcases field84_classification_of_normTrace_lt hgi hgmem84 hMg_lt with hle3 |
              ⟨r84, ⟨i, j, k, _, _, _, _, _, _, heq, _⟩ | ⟨i, j, k, _, _, _, _, _, _, heq, _⟩⟩
            · omega
            · have hnr := numRoots_mul_rootOfUnity hgc
                ((isRootOfUnity_zeta (N := 84) (by norm_num)).pow r84.val)
              have hle4 := numRoots_le_four_of_add (hz7 i) (hz7 j) (hz7 k) hz3.neg
              rw [← sub_eq_add_neg, ← heq, hnr] at hle4
              exact hle4
            · have hnr := numRoots_mul_rootOfUnity hgc
                ((isRootOfUnity_zeta (N := 84) (by norm_num)).pow r84.val)
              have hle4 := numRoots_le_four_of_add isRootOfUnity_one (hz7 i)
                ((hz7 j).mul hz3).neg ((hz7 k).mul hz3).neg
              have hrew : (1 : ℂ) + zeta 7 ^ i.val + -(zeta 7 ^ j.val * zeta 3) +
                  -(zeta 7 ^ k.val * zeta 3) =
                  1 + zeta 7 ^ i.val - (zeta 7 ^ j.val + zeta 7 ^ k.val) * zeta 3 := by ring
              rw [hrew, ← heq, hnr] at hle4
              exact hle4
          omega
      have hnr_add : numRoots α ≤ numRoots γ + numRoots δ := by
        rw [hαeq]
        calc numRoots (γ + δ * zeta 4) ≤ numRoots γ + numRoots (δ * zeta 4) :=
              numRoots_add_le hγc (hδc.mul (IsCyclotomicInt.of_isRootOfUnity hz4))
          _ = numRoots γ + numRoots δ := by rw [mul_comm, numRoots_mul_rootOfUnity hδc hz4]
      rcases le_total (normTrace δ) (normTrace γ) with hle | hle
      · exact hnr_add.trans (hstep γ δ hγi hγm hγ0 hδi hδm hδ0 hle (by linarith))
      · have := hstep δ γ hδi hδm hδ0 hγi hγm hγ0 hle (by linarith)
        omega

end Papers.arxiv_1004_0665
