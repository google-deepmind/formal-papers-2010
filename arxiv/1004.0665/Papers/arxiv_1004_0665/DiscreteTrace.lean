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

public import Papers.arxiv_1004_0665.CyclotomicDefs

import PaperLib.NumberTheory.Cyclotomic.RamanujanSum
import Papers.arxiv_1004_0665.Field21
import Papers.arxiv_1004_0665.Field7
import Papers.arxiv_1004_0665.GraphCyclotomicBound
import Papers.arxiv_1004_0665.KroneckerCosine
import Papers.arxiv_1004_0665.RealSmallRoots
import Papers.arxiv_1004_0665.SmallRootHouses
import Papers.arxiv_1004_0665.VanishingSumsClass
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Section 9.0: Discreteness of $\mathscr{M}(\beta)$ Beyond $2$

This module formalizes Section 9.0 of Calegari–Morrison–Snyder (arXiv:1004.0665v2) under standard
Lean axioms:
- **Theorem 9.0.1 (`theorem_lazy`)**: Complete classification of all cyclotomic integers $\beta$
  with $\mathscr{M}(\beta) < 9/4$ up to multiplication by a root of unity.
- **Corollary 9.0.3 (`corr_94`)**: Complete classification of all totally real cyclotomic integers
  $\beta$ with $\mathscr{M}(\beta) < 9/4$ up to sign and Galois conjugacy.
-/

public section

open scoped BigOperators ComplexConjugate Real ArithmeticFunction.Moebius
open Complex Finset

namespace Papers.arxiv_1004_0665

attribute [local instance] Complex.isCyclotomicExtension_cyclotomicIntermediateField

/-! ### 1. Helpers for Theorem 9.0.1 (`theorem_lazy`) -/

/-- If both `u` and `u - 1` are roots of unity in `ℂ`, then `u = -ζ_3` or `u = -ζ_3^2`. -/
private lemma eq_neg_zeta3_of_isRootOfUnity_sub_one {u : ℂ}
    (hu : IsRootOfUnity u) (hu1 : IsRootOfUnity (u - 1)) :
    u = -zeta 3 ∨ u = -zeta 3 ^ 2 := by
  have hnu : u.re ^ 2 + u.im ^ 2 = 1 := by
    have h := congr_arg (· ^ 2) hu.norm_eq_one
    rw [Complex.sq_norm, Complex.normSq_apply] at h
    linarith
  have hnu1 : (u.re - 1) ^ 2 + u.im ^ 2 = 1 := by
    have h := congr_arg (· ^ 2) hu1.norm_eq_one
    rw [Complex.sq_norm, Complex.normSq_apply] at h
    simp only [sub_re, one_re, sub_im, one_im, sub_zero] at h
    linarith
  have hre : u.re = 1 / 2 := by linarith
  have him_sq : u.im ^ 2 = (Real.sqrt 3 / 2) ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    nlinarith
  have hz3_re : (zeta 3).re = -1 / 2 := by
    have h := re_zeta_pow (by norm_num : 0 < 3) 1
    simp only [pow_one, Nat.cast_one, mul_one, Nat.cast_ofNat] at h
    rw [h, show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
    ring
  have hz3_im : (zeta 3).im = Real.sqrt 3 / 2 := by
    have h := im_zeta_pow (by norm_num : 0 < 3) 1
    simp only [pow_one, Nat.cast_one, mul_one, Nat.cast_ofNat] at h
    rw [h, show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_three]
  have hz3sq_re : (zeta 3 ^ 2).re = -1 / 2 := by
    rw [sq, mul_re, hz3_re, hz3_im]
    have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    nlinarith
  have hz3sq_im : (zeta 3 ^ 2).im = -(Real.sqrt 3 / 2) := by
    rw [sq, mul_im, hz3_re, hz3_im]; ring
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp him_sq with him | him
  · right
    apply Complex.ext
    · simp [hz3sq_re, hre]; norm_num
    · simp [hz3sq_im, him]
  · left
    apply Complex.ext
    · simp [hz3_re, hre]; norm_num
    · simp [hz3_im, him]

/-- Any nonzero algebraic integer `x ∈ ℚ(ζ_{21})` that is not a root of unity satisfies
`5 / 3 ≤ normTrace x`. -/
private lemma five_thirds_le_normTrace_21_of_not_rootOfUnity {x : ℂ}
    (hi : IsIntegral ℤ x) (hm : x ∈ Complex.cyclotomicIntermediateField 21)
    (hne : x ≠ 0) (hnr : ¬ IsRootOfUnity x) : (5 / 3 : ℝ) ≤ normTrace x := by
  have hcyc : IsCyclotomicInt x := isCyclotomicInt_of_mem (by norm_num) hi hm
  have h0 : numRoots x ≠ 0 := mt (numRoots_eq_zero_iff hcyc).mp hne
  have h1 : numRoots x ≠ 1 := mt (numRoots_eq_one_iff hcyc).mp hnr
  exact five_thirds_le_normTrace_of_two_le_numRoots_21 hi hm (by omega)

/-- Split of the `Fin 5` Parseval double sum into zero and nonzero coordinates. -/
private lemma double_sum_normTrace_split (α : Fin 5 → ℂ) (hcyc : ∀ r, IsCyclotomicInt (α r)) :
    let S := univ.filter (fun r : Fin 5 => α r ≠ 0)
    let Z := univ.filter (fun r : Fin 5 => α r = 0)
    ∑ r : Fin 5, ∑ s : Fin 5, normTrace (α r - α s) =
      2 * (Z.card : ℝ) * (∑ r ∈ S, normTrace (α r)) +
        ∑ r ∈ S, ∑ s ∈ S, normTrace (α r - α s) := by
  intro S Z
  have hdisj : Disjoint S Z :=
    Finset.disjoint_filter.mpr fun r _ hne heq => hne heq
  have hunion : S ∪ Z = (univ : Finset (Fin 5)) := by
    ext r; simp only [S, Z, mem_union, mem_filter, mem_univ, true_and, iff_true]; exact ne_or_eq _ _
  have hrow : ∀ r : Fin 5,
      ∑ s : Fin 5, normTrace (α r - α s) =
        (∑ s ∈ S, normTrace (α r - α s)) + ∑ s ∈ Z, normTrace (α r - α s) := fun r => by
    rw [← hunion, Finset.sum_union hdisj]
  simp_rw [hrow]
  rw [← hunion, Finset.sum_union hdisj, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hZZ : ∑ r ∈ Z, ∑ s ∈ Z, normTrace (α r - α s) = 0 := by
    refine Finset.sum_eq_zero fun r hr => Finset.sum_eq_zero fun s hs => ?_
    simp only [Z, mem_filter, mem_univ, true_and] at hr hs
    rw [hr, hs, sub_self, normTrace_zero]
  have hSZ : ∑ r ∈ S, ∑ s ∈ Z, normTrace (α r - α s) =
      (Z.card : ℝ) * ∑ r ∈ S, normTrace (α r) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hinner : ∑ s ∈ Z, normTrace (α r - α s) = ∑ _s ∈ Z, normTrace (α r) := by
      refine Finset.sum_congr rfl fun s hs => ?_
      simp only [Z, mem_filter, mem_univ, true_and] at hs
      rw [hs, sub_zero]
    rw [hinner, Finset.sum_const, nsmul_eq_mul]
  have hZS : ∑ r ∈ Z, ∑ s ∈ S, normTrace (α r - α s) =
      (Z.card : ℝ) * ∑ s ∈ S, normTrace (α s) := by
    have hinner : ∀ r ∈ Z, ∑ s ∈ S, normTrace (α r - α s) = ∑ s ∈ S, normTrace (α s) := by
      intro r hr
      simp only [Z, mem_filter, mem_univ, true_and] at hr
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [hr, zero_sub, normTrace_neg (hcyc s)]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
  rw [hZZ, hSZ, hZS]; ring

/-- Symmetry helper for Case `X = 3` of Theorem 9.0.1: when `β` has three nonzero `ℚ(ζ_{21})`
coefficients `α a, α b, α c` with `α b = α c`, `α a ≠ α b`, all three roots of unity, and
`normTrace β < 9 / 4`, a root-of-unity multiple of `β` equals `ζ_3^s - (ζ_5^i + ζ_5^j)`. -/
private lemma theorem_lazy_case3_pair {β : ℂ} {α : Fin 5 → ℂ} {a b c : Fin 5}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hβ_eq : β = α a * zeta 5 ^ a.val + α b * zeta 5 ^ b.val + α c * zeta 5 ^ c.val)
    (hbc_eq : α b = α c) (hab_ne : α a ≠ α b)
    (hru_a : IsRootOfUnity (α a)) (hru_b : IsRootOfUnity (α b))
    (hparseval : 4 * normTrace β = 6 + 2 * normTrace (α a - α b))
    (hM : normTrace β < 9 / 4) :
    ∃ ω : ℂ, IsRootOfUnity ω ∧
      ∃ (s : ℕ) (i j : Fin 5), (s = 1 ∨ s = 2) ∧ i.val ≠ 0 ∧ j.val ≠ 0 ∧ i ≠ j ∧
        ω * β = zeta 3 ^ s - (zeta 5 ^ i.val + zeta 5 ^ j.val) := by
  set u : ℂ := α a * (α b)⁻¹
  have hu : IsRootOfUnity u := hru_a.mul hru_b.inv
  have hdiff : α a - α b = α b * (u - 1) := by
    simp only [u]; field_simp [hru_b.ne_zero]
  have hcyc_u1 : IsCyclotomicInt (u - 1) :=
    (IsCyclotomicInt.of_isRootOfUnity hu).sub IsCyclotomicInt.one
  have hu1_ne : u - 1 ≠ 0 := by
    intro h0; exact hab_ne (sub_eq_zero.mp (by rw [hdiff, h0, mul_zero]))
  have hMu1 : normTrace (u - 1) < 3 / 2 := by
    have htr : normTrace (α a - α b) = normTrace (u - 1) := by
      rw [hdiff, normTrace_mul_rootOfUnity hcyc_u1 hru_b]
    linarith
  have hru_u1 : IsRootOfUnity (u - 1) := by
    by_contra hnr
    linarith [three_halves_le_normTrace_of_not_rootOfUnity hcyc_u1 hu1_ne hnr]
  have hu_val : u = -zeta 3 ∨ u = -zeta 3 ^ 2 :=
    eq_neg_zeta3_of_isRootOfUnity_sub_one hu hru_u1
  let ω : ℂ := -(α b)⁻¹ * zeta 5 ^ (-a).val
  have hω : IsRootOfUnity ω :=
    (hru_b.inv.neg).mul ((isRootOfUnity_zeta (by norm_num : 0 < 5)).pow (-a).val)
  let i : Fin 5 := b - a
  let j : Fin 5 := c - a
  have hi0 : i.val ≠ 0 := by
    intro h0; exact hab.symm (sub_eq_zero.mp (Fin.ext (by simpa [Fin.val_zero] using h0)))
  have hj0 : j.val ≠ 0 := by
    intro h0; exact hac.symm (sub_eq_zero.mp (Fin.ext (by simpa [Fin.val_zero] using h0)))
  have hij : i ≠ j := by
    intro h; exact hbc (sub_left_inj.mp h)
  have hωβ : ω * β = -u - (zeta 5 ^ i.val + zeta 5 ^ j.val) := by
    rw [hβ_eq, ← hbc_eq]
    have hza : zeta 5 ^ (-a).val * zeta 5 ^ a.val = 1 := zeta_pow_neg_fin a
    have hzb : zeta 5 ^ (-a).val * zeta 5 ^ b.val = zeta 5 ^ i.val := by
      rw [zeta_pow_add_fin]; congr 1; simp [i, sub_eq_add_neg, add_comm]
    have hzc : zeta 5 ^ (-a).val * zeta 5 ^ c.val = zeta 5 ^ j.val := by
      rw [zeta_pow_add_fin]; congr 1; simp [j, sub_eq_add_neg, add_comm]
    have hbb : (α b)⁻¹ * α b = 1 := inv_mul_cancel₀ hru_b.ne_zero
    have hba : (α b)⁻¹ * α a = u := by simp [u, mul_comm]
    calc ω * (α a * zeta 5 ^ a.val + α b * zeta 5 ^ b.val + α b * zeta 5 ^ c.val)
        = -((α b)⁻¹ * α a) * (zeta 5 ^ (-a).val * zeta 5 ^ a.val) -
          ((α b)⁻¹ * α b) * (zeta 5 ^ (-a).val * zeta 5 ^ b.val) -
          ((α b)⁻¹ * α b) * (zeta 5 ^ (-a).val * zeta 5 ^ c.val) := by simp [ω]; ring
      _ = -u * 1 - 1 * zeta 5 ^ i.val - 1 * zeta 5 ^ j.val := by
          rw [hba, hbb, hza, hzb, hzc]
      _ = -u - (zeta 5 ^ i.val + zeta 5 ^ j.val) := by ring
  refine ⟨ω, hω, ?_⟩
  rcases hu_val with hu1' | hu2'
  · refine ⟨1, i, j, Or.inl rfl, hi0, hj0, hij, ?_⟩
    rw [hωβ, hu1', neg_neg, pow_one]
  · refine ⟨2, i, j, Or.inr rfl, hi0, hj0, hij, ?_⟩
    rw [hωβ, hu2', neg_neg]

/-- **Theorem 9.0.1 (`theorem:lazy`)**: Let $\beta$ be a cyclotomic integer with
$\mathscr{M}(\beta) < 9/4$. Then there exists a root of unity $\omega$ such that $\omega \beta$
satisfies one of:
1. $\omega \beta = 0$ or $\omega \beta = 1$,
2. $\omega \beta$ is a sum of two roots of unity,
3. $\omega \beta = 1 + \zeta_7^i + \zeta_7^j$ with $i, j \in \mathrm{Fin}\,7$ distinct and nonzero,
4. $\omega \beta = \zeta_3^s - (\zeta_5^i + \zeta_5^j)$ with $s \in \{1, 2\}$ and
   $i, j \in \mathrm{Fin}\,5$ distinct and nonzero. -/
theorem theorem_lazy {β : ℂ} (hβ : IsCyclotomicInt β) (hM : normTrace β < 9 / 4) :
    ∃ ω : ℂ, IsRootOfUnity ω ∧
      ((ω * β = 0 ∨ ω * β = 1) ∨
       (∃ u v : ℂ, IsRootOfUnity u ∧ IsRootOfUnity v ∧ ω * β = u + v) ∨
       (∃ i j : Fin 7, i.val ≠ 0 ∧ j.val ≠ 0 ∧ i ≠ j ∧
          ω * β = 1 + zeta 7 ^ i.val + zeta 7 ^ j.val) ∨
       (∃ (s : ℕ) (i j : Fin 5), (s = 1 ∨ s = 2) ∧ i.val ≠ 0 ∧ j.val ≠ 0 ∧ i ≠ j ∧
          ω * β = zeta 3 ^ s - (zeta 5 ^ i.val + zeta 5 ^ j.val))) := by
  by_cases hnum3 : 3 ≤ numRoots β
  · -- Reduce to `β' = ξ * β ∈ ℚ(ζ_{105})`
    obtain ⟨ξ, hξ, hmem105⟩ := exists_rot_mem_cyclotomic_105_of_normTrace_lt hβ hnum3 hM
    set β' : ℂ := ξ * β
    have hβ' : IsCyclotomicInt β' := (IsCyclotomicInt.of_isRootOfUnity hξ).mul hβ
    have hM' : normTrace β' < 9 / 4 := by rwa [normTrace_mul_rootOfUnity hβ hξ]
    have hnum3' : 3 ≤ numRoots β' := by rwa [numRoots_mul_rootOfUnity hβ hξ]
    suffices hres : ∃ ω' : ℂ, IsRootOfUnity ω' ∧
        ((ω' * β' = 0 ∨ ω' * β' = 1) ∨
         (∃ u v : ℂ, IsRootOfUnity u ∧ IsRootOfUnity v ∧ ω' * β' = u + v) ∨
         (∃ i j : Fin 7, i.val ≠ 0 ∧ j.val ≠ 0 ∧ i ≠ j ∧
            ω' * β' = 1 + zeta 7 ^ i.val + zeta 7 ^ j.val) ∨
         (∃ (s : ℕ) (i j : Fin 5), (s = 1 ∨ s = 2) ∧ i.val ≠ 0 ∧ j.val ≠ 0 ∧ i ≠ j ∧
            ω' * β' = zeta 3 ^ s - (zeta 5 ^ i.val + zeta 5 ^ j.val))) by
      rcases hres with ⟨ω', hω', hcases⟩
      refine ⟨ω' * ξ, hω'.mul hξ, ?_⟩
      simpa only [β', mul_assoc] using hcases
    -- Decompose `β' ∈ ℚ(ζ_{105}) = ℚ(ζ_{5 * 21})` over `ℚ(ζ_{21})`
    obtain ⟨α₀, hα₀_mem, hβ'_sum, hparseval₀⟩ :=
      exists_decomp_prime_coprime (p := 5) (M := 21) (by decide) (by norm_num) (by decide)
        hβ'.isIntegral (by simpa using hmem105)
    -- Shift by a value `α₀ r₀` of maximal multiplicity
    let freq : Fin 5 → ℕ := fun r => (univ.filter (fun s : Fin 5 => α₀ s = α₀ r)).card
    obtain ⟨r₀, -, hr₀_max⟩ := Finset.exists_max_image univ freq Finset.univ_nonempty
    let α : Fin 5 → ℂ := fun r => α₀ r - α₀ r₀
    have hα_int : ∀ r, IsIntegral ℤ (α r) := fun r => (hα₀_mem r).1.sub (hα₀_mem r₀).1
    have hα_21 : ∀ r, α r ∈ Complex.cyclotomicIntermediateField 21 := fun r =>
      sub_mem (hα₀_mem r).2 (hα₀_mem r₀).2
    have hα_cyc : ∀ r, IsCyclotomicInt (α r) := fun r =>
      isCyclotomicInt_of_mem (by norm_num) (hα_int r) (hα_21 r)
    have hα_r0 : α r₀ = 0 := sub_self _
    have hβ'_eq : β' = ∑ r : Fin 5, α r * zeta 5 ^ r.val := by
      have hsum0 : ∑ r : Fin 5, zeta 5 ^ r.val = 0 := sum_zeta_prime_eq_zero (by decide)
      calc β' = ∑ r : Fin 5, α₀ r * zeta 5 ^ r.val := hβ'_sum
        _ = (∑ r : Fin 5, α₀ r * zeta 5 ^ r.val) - α₀ r₀ * ∑ r : Fin 5, zeta 5 ^ r.val := by
            rw [hsum0, mul_zero, sub_zero]
        _ = ∑ r : Fin 5, (α₀ r - α₀ r₀) * zeta 5 ^ r.val := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun r _ => by ring
    have hparseval : 8 * normTrace β' = ∑ r : Fin 5, ∑ s : Fin 5, normTrace (α r - α s) := by
      have h8 : 8 * normTrace β' = 2 * (((5 : ℕ) : ℝ) - 1) * normTrace β' := by norm_num
      rw [h8, hparseval₀]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
      simp only [α, sub_sub_sub_cancel_right]
    set S : Finset (Fin 5) := univ.filter (fun r : Fin 5 => α r ≠ 0)
    set Z : Finset (Fin 5) := univ.filter (fun r : Fin 5 => α r = 0)
    have hZ_max : ∀ r : Fin 5, (univ.filter (fun s : Fin 5 => α s = α r)).card ≤ Z.card := by
      intro r
      have h1 : univ.filter (fun s : Fin 5 => α s = α r) =
          univ.filter (fun s : Fin 5 => α₀ s = α₀ r) := by
        ext s; simp [α]
      have h2 : Z = univ.filter (fun s : Fin 5 => α₀ s = α₀ r₀) := by
        ext s; simp [Z, α, sub_eq_zero]
      rw [h1, h2]
      exact hr₀_max r (mem_univ r)
    have hcard_sum : S.card + Z.card = 5 := by
      have h := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin 5)))
        (p := fun r : Fin 5 => α r = 0)
      simpa [S, Z, add_comm] using h
    have hZ_pos : 1 ≤ Z.card := Finset.card_pos.mpr ⟨r₀, by simp [Z, hα_r0]⟩
    have hβ'_S : β' = ∑ r ∈ S, α r * zeta 5 ^ r.val := by
      rw [hβ'_eq]
      symm
      refine Finset.sum_subset (Finset.subset_univ S) fun r _ hr => ?_
      simp only [S, mem_filter, mem_univ, true_and, not_not] at hr
      rw [hr, zero_mul]
    have hsplit : 8 * normTrace β' =
        2 * (Z.card : ℝ) * (∑ r ∈ S, normTrace (α r)) +
          ∑ r ∈ S, ∑ s ∈ S, normTrace (α r - α s) := by
      rw [hparseval]; exact double_sum_normTrace_split α hα_cyc
    have hS_le4 : S.card ≤ 4 := by omega
    interval_cases hSc : S.card
    · -- `X = 0`: `β' = 0`, contradicting `3 ≤ numRoots β'`
      have hSe : S = ∅ := Finset.card_eq_zero.mp hSc
      rw [hSe, Finset.sum_empty] at hβ'_S
      rw [hβ'_S, numRoots_zero] at hnum3'
      omega
    · -- `X = 1`: rotate into `ℚ(ζ_{21})` and apply `corr_9fourths`
      obtain ⟨r₁, hr₁⟩ := Finset.card_eq_one.mp hSc
      rw [hr₁, Finset.sum_singleton] at hβ'_S
      have hrot : zeta 5 ^ (-r₁).val * β' = α r₁ := by
        rw [hβ'_S, ← mul_assoc, mul_comm (zeta 5 ^ (-r₁).val) (α r₁), mul_assoc,
          zeta_pow_neg_fin r₁, mul_one]
      have hz5 : IsRootOfUnity (zeta 5 ^ (-r₁).val) :=
        (isRootOfUnity_zeta (by norm_num : 0 < 5)).pow (-r₁).val
      have hM_r1 : normTrace (α r₁) < 9 / 4 := by
        rw [← hrot, normTrace_mul_rootOfUnity hβ' hz5]; exact hM'
      have hnum_r1 : 3 ≤ numRoots (α r₁) := by
        rw [← hrot, numRoots_mul_rootOfUnity hβ' hz5]; exact hnum3'
      obtain ⟨ε, r21, i, j, hε, hi0, hj0, hij, hα_eq, -⟩ :=
        corr_9fourths (hα_int r₁) (hα_21 r₁) hM_r1 hnum_r1
      have hru21 : IsRootOfUnity (ε * zeta 21 ^ r21.val) :=
        isRootOfUnity_pm_zeta (by norm_num : 0 < 21) hε r21
      refine ⟨(ε * zeta 21 ^ r21.val)⁻¹ * zeta 5 ^ (-r₁).val, hru21.inv.mul hz5,
        Or.inr (Or.inr (Or.inl ⟨i, j, Fin.val_ne_of_ne hi0, Fin.val_ne_of_ne hj0, hij, ?_⟩))⟩
      rw [mul_assoc, hrot, hα_eq, ← mul_assoc, inv_mul_cancel₀ hru21.ne_zero, one_mul]
    · -- `X = 2`: either sum of two roots of unity or `normTrace β' ≥ 9 / 4`
      obtain ⟨r₁, r₂, hne12, hS2⟩ := Finset.card_eq_two.mp hSc
      have hZ3 : Z.card = 3 := by omega
      have hr₁_ne : α r₁ ≠ 0 := by
        have h : r₁ ∈ S := by rw [hS2]; simp
        simpa [S] using h
      have hr₂_ne : α r₂ ≠ 0 := by
        have h : r₂ ∈ S := by rw [hS2]; simp
        simpa [S] using h
      rw [hS2, Finset.sum_pair hne12] at hβ'_S
      by_cases hru1 : IsRootOfUnity (α r₁) <;> by_cases hru2 : IsRootOfUnity (α r₂)
      · refine ⟨1, isRootOfUnity_one, Or.inr (Or.inl ⟨α r₁ * zeta 5 ^ r₁.val,
          α r₂ * zeta 5 ^ r₂.val,
          hru1.mul ((isRootOfUnity_zeta (by norm_num)).pow _),
          hru2.mul ((isRootOfUnity_zeta (by norm_num)).pow _), ?_⟩)⟩
        rw [one_mul, hβ'_S]
      · -- `α r₂` is not a root of unity, `α r₁ ≠ α r₂`
        have hne_val : α r₁ ≠ α r₂ := fun h => hru2 (h ▸ hru1)
        have hM1 : 1 ≤ normTrace (α r₁) := one_le_normTrace_of_ne_zero (hα_int r₁) hr₁_ne
        have hM2 : (5 / 3 : ℝ) ≤ normTrace (α r₂) :=
          five_thirds_le_normTrace_21_of_not_rootOfUnity (hα_int r₂) (hα_21 r₂) hr₂_ne hru2
        have hM12 : 1 ≤ normTrace (α r₁ - α r₂) :=
          one_le_normTrace_of_ne_zero ((hα_int r₁).sub (hα_int r₂)) (sub_ne_zero.mpr hne_val)
        have hM21 : normTrace (α r₂ - α r₁) = normTrace (α r₁ - α r₂) := by
          rw [← neg_sub, normTrace_neg ((hα_cyc r₁).sub (hα_cyc r₂))]
        rw [hS2, hZ3] at hsplit
        simp only [Finset.sum_pair hne12, sub_self, normTrace_zero, zero_add, add_zero, hM21,
          Nat.cast_ofNat] at hsplit
        linarith
      · -- `α r₁` is not a root of unity, `α r₁ ≠ α r₂`
        have hne_val : α r₁ ≠ α r₂ := fun h => hru1 (h.symm ▸ hru2)
        have hM1 : (5 / 3 : ℝ) ≤ normTrace (α r₁) :=
          five_thirds_le_normTrace_21_of_not_rootOfUnity (hα_int r₁) (hα_21 r₁) hr₁_ne hru1
        have hM2 : 1 ≤ normTrace (α r₂) := one_le_normTrace_of_ne_zero (hα_int r₂) hr₂_ne
        have hM12 : 1 ≤ normTrace (α r₁ - α r₂) :=
          one_le_normTrace_of_ne_zero ((hα_int r₁).sub (hα_int r₂)) (sub_ne_zero.mpr hne_val)
        have hM21 : normTrace (α r₂ - α r₁) = normTrace (α r₁ - α r₂) := by
          rw [← neg_sub, normTrace_neg ((hα_cyc r₁).sub (hα_cyc r₂))]
        rw [hS2, hZ3] at hsplit
        simp only [Finset.sum_pair hne12, sub_self, normTrace_zero, zero_add, add_zero, hM21,
          Nat.cast_ofNat] at hsplit
        linarith
      · -- Both `α r₁, α r₂` are not roots of unity
        have hM1 : (5 / 3 : ℝ) ≤ normTrace (α r₁) :=
          five_thirds_le_normTrace_21_of_not_rootOfUnity (hα_int r₁) (hα_21 r₁) hr₁_ne hru1
        have hM2 : (5 / 3 : ℝ) ≤ normTrace (α r₂) :=
          five_thirds_le_normTrace_21_of_not_rootOfUnity (hα_int r₂) (hα_21 r₂) hr₂_ne hru2
        have hM12 : 0 ≤ normTrace (α r₁ - α r₂) := normTrace_nonneg _
        have hM21 : 0 ≤ normTrace (α r₂ - α r₁) := normTrace_nonneg _
        rw [hS2, hZ3] at hsplit
        simp only [Finset.sum_pair hne12, sub_self, normTrace_zero, zero_add, add_zero,
          Nat.cast_ofNat] at hsplit
        linarith
    · -- `X = 3`: leads to Case (4) `ζ_3^s - (ζ_5^i + ζ_5^j)`
      obtain ⟨r₁, r₂, r₃, h12, h13, h23, hS3⟩ := Finset.card_eq_three.mp hSc
      have hZ2 : Z.card = 2 := by omega
      have hr₁_ne : α r₁ ≠ 0 := by
        have h : r₁ ∈ S := by rw [hS3]; simp
        simpa [S] using h
      have hr₂_ne : α r₂ ≠ 0 := by
        have h : r₂ ∈ S := by rw [hS3]; simp
        simpa [S] using h
      have hr₃_ne : α r₃ ≠ 0 := by
        have h : r₃ ∈ S := by rw [hS3]; simp
        simpa [S] using h
      have hβ3 : β' = α r₁ * zeta 5 ^ r₁.val + α r₂ * zeta 5 ^ r₂.val +
          α r₃ * zeta 5 ^ r₃.val := by
        rw [hβ'_S, hS3, Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23]; ring
      have h4M : 4 * normTrace β' =
          2 * (normTrace (α r₁) + normTrace (α r₂) + normTrace (α r₃)) +
            (normTrace (α r₁ - α r₂) + normTrace (α r₁ - α r₃) + normTrace (α r₂ - α r₃)) := by
        have h21 : normTrace (α r₂ - α r₁) = normTrace (α r₁ - α r₂) := by
          rw [← neg_sub, normTrace_neg ((hα_cyc r₁).sub (hα_cyc r₂))]
        have h31 : normTrace (α r₃ - α r₁) = normTrace (α r₁ - α r₃) := by
          rw [← neg_sub, normTrace_neg ((hα_cyc r₁).sub (hα_cyc r₃))]
        have h32 : normTrace (α r₃ - α r₂) = normTrace (α r₂ - α r₃) := by
          rw [← neg_sub, normTrace_neg ((hα_cyc r₂).sub (hα_cyc r₃))]
        have hr1_notin : r₁ ∉ ({r₂, r₃} : Finset (Fin 5)) := by simp [h12, h13]
        rw [hS3, hZ2] at hsplit
        simp only [Finset.sum_insert hr1_notin, Finset.sum_pair h23,
          sub_self, normTrace_zero, h21, h31, h32, Nat.cast_ofNat] at hsplit
        linarith
      -- Not all three of `α r₁, α r₂, α r₃` are equal (by maximality of `Z.card = 2`)
      have hnot_all_eq : ¬ (α r₁ = α r₂ ∧ α r₂ = α r₃) := by
        rintro ⟨heq12, heq23⟩
        have hsub : S ⊆ univ.filter (fun s : Fin 5 => α s = α r₁) := by
          intro s hs
          rw [hS3] at hs
          simp only [mem_insert, mem_singleton] at hs
          simp only [mem_filter, mem_univ, true_and]
          rcases hs with rfl | rfl | rfl
          · rfl
          · exact heq12.symm
          · exact (heq12.trans heq23).symm
        have hcard3 : 3 ≤ (univ.filter (fun s : Fin 5 => α s = α r₁)).card := by
          rw [← hSc]; exact Finset.card_le_card hsub
        have hle2 := hZ_max r₁
        omega
      -- At least two of the three pairwise differences are nonzero
      have hdiff_ge2 : (2 : ℝ) ≤
          normTrace (α r₁ - α r₂) + normTrace (α r₁ - α r₃) + normTrace (α r₂ - α r₃) := by
        have hnn12 := normTrace_nonneg (α r₁ - α r₂)
        have hnn13 := normTrace_nonneg (α r₁ - α r₃)
        have hnn23 := normTrace_nonneg (α r₂ - α r₃)
        by_cases e12 : α r₁ = α r₂
        · have e23 : α r₂ ≠ α r₃ := fun h => hnot_all_eq ⟨e12, h⟩
          have e13 : α r₁ ≠ α r₃ := by rwa [e12]
          have h1 := one_le_normTrace_of_ne_zero ((hα_int r₁).sub (hα_int r₃)) (sub_ne_zero.mpr e13)
          have h2 := one_le_normTrace_of_ne_zero ((hα_int r₂).sub (hα_int r₃)) (sub_ne_zero.mpr e23)
          linarith
        · by_cases e13 : α r₁ = α r₃
          · have e23 : α r₂ ≠ α r₃ := fun h => e12 (e13.trans h.symm)
            have h1 := one_le_normTrace_of_ne_zero ((hα_int r₁).sub (hα_int r₂))
              (sub_ne_zero.mpr e12)
            have h2 := one_le_normTrace_of_ne_zero ((hα_int r₂).sub (hα_int r₃))
              (sub_ne_zero.mpr e23)
            linarith
          · have h1 := one_le_normTrace_of_ne_zero ((hα_int r₁).sub (hα_int r₂))
              (sub_ne_zero.mpr e12)
            have h2 := one_le_normTrace_of_ne_zero ((hα_int r₁).sub (hα_int r₃))
              (sub_ne_zero.mpr e13)
            linarith
      -- All three must be roots of unity (else `4 M(β') ≥ 2(1 + 1 + 5/3) + 2 = 28/3 > 9`)
      have hM1_ge1 : 1 ≤ normTrace (α r₁) := one_le_normTrace_of_ne_zero (hα_int r₁) hr₁_ne
      have hM2_ge1 : 1 ≤ normTrace (α r₂) := one_le_normTrace_of_ne_zero (hα_int r₂) hr₂_ne
      have hM3_ge1 : 1 ≤ normTrace (α r₃) := one_le_normTrace_of_ne_zero (hα_int r₃) hr₃_ne
      have hru1 : IsRootOfUnity (α r₁) := by
        by_contra hnr
        have h := five_thirds_le_normTrace_21_of_not_rootOfUnity (hα_int r₁) (hα_21 r₁) hr₁_ne hnr
        linarith
      have hru2 : IsRootOfUnity (α r₂) := by
        by_contra hnr
        have h := five_thirds_le_normTrace_21_of_not_rootOfUnity (hα_int r₂) (hα_21 r₂) hr₂_ne hnr
        linarith
      have hru3 : IsRootOfUnity (α r₃) := by
        by_contra hnr
        have h := five_thirds_le_normTrace_21_of_not_rootOfUnity (hα_int r₃) (hα_21 r₃) hr₃_ne hnr
        linarith
      rw [normTrace_rootOfUnity hru1, normTrace_rootOfUnity hru2,
        normTrace_rootOfUnity hru3] at h4M
      -- At least two of `α r₁, α r₂, α r₃` must coincide
      by_cases e23 : α r₂ = α r₃
      · have e12 : α r₁ ≠ α r₂ := fun h => hnot_all_eq ⟨h, e23⟩
        have h4M' : 4 * normTrace β' = 6 + 2 * normTrace (α r₁ - α r₂) := by
          rw [← e23, sub_self, normTrace_zero] at h4M; linarith
        obtain ⟨ω', hω', s, i, j, hs, hi0, hj0, hij, heq⟩ :=
          theorem_lazy_case3_pair h12 h13 h23 hβ3 e23 e12 hru1 hru2 h4M' hM'
        exact ⟨ω', hω', Or.inr (Or.inr (Or.inr ⟨s, i, j, hs, hi0, hj0, hij, heq⟩))⟩
      · by_cases e13 : α r₁ = α r₃
        · have e21 : α r₂ ≠ α r₁ := fun h => hnot_all_eq ⟨h.symm, h.trans e13⟩
          have hβ3' : β' = α r₂ * zeta 5 ^ r₂.val + α r₁ * zeta 5 ^ r₁.val +
              α r₃ * zeta 5 ^ r₃.val := by rw [hβ3]; ring
          have h4M' : 4 * normTrace β' = 6 + 2 * normTrace (α r₂ - α r₁) := by
            have hsym : normTrace (α r₂ - α r₁) = normTrace (α r₁ - α r₂) := by
              rw [← neg_sub, normTrace_neg ((hα_cyc r₁).sub (hα_cyc r₂))]
            rw [e13, sub_self, normTrace_zero] at h4M
            rw [← e13] at h4M; linarith
          obtain ⟨ω', hω', s, i, j, hs, hi0, hj0, hij, heq⟩ :=
            theorem_lazy_case3_pair h12.symm h23 h13 hβ3' e13 e21 hru2 hru1 h4M' hM'
          exact ⟨ω', hω', Or.inr (Or.inr (Or.inr ⟨s, i, j, hs, hi0, hj0, hij, heq⟩))⟩
        · by_cases e12 : α r₁ = α r₂
          · have e31 : α r₃ ≠ α r₁ := fun h => e13 h.symm
            have hβ3' : β' = α r₃ * zeta 5 ^ r₃.val + α r₁ * zeta 5 ^ r₁.val +
                α r₂ * zeta 5 ^ r₂.val := by rw [hβ3]; ring
            have h4M' : 4 * normTrace β' = 6 + 2 * normTrace (α r₃ - α r₁) := by
              have hsym : normTrace (α r₃ - α r₁) = normTrace (α r₁ - α r₃) := by
                rw [← neg_sub, normTrace_neg ((hα_cyc r₁).sub (hα_cyc r₃))]
              rw [e12, sub_self, normTrace_zero] at h4M
              rw [← e12] at h4M; linarith
            obtain ⟨ω', hω', s, i, j, hs, hi0, hj0, hij, heq⟩ :=
              theorem_lazy_case3_pair h13.symm h23.symm h12 hβ3' e12 e31 hru3 hru1 h4M' hM'
            exact ⟨ω', hω', Or.inr (Or.inr (Or.inr ⟨s, i, j, hs, hi0, hj0, hij, heq⟩))⟩
          · -- All three pairwise distinct: `4 M(β') ≥ 6 + 3 = 9`
            have h1 := one_le_normTrace_of_ne_zero ((hα_int r₁).sub (hα_int r₂))
              (sub_ne_zero.mpr e12)
            have h2 := one_le_normTrace_of_ne_zero ((hα_int r₁).sub (hα_int r₃))
              (sub_ne_zero.mpr e13)
            have h3 := one_le_normTrace_of_ne_zero ((hα_int r₂).sub (hα_int r₃))
              (sub_ne_zero.mpr e23)
            linarith
    · -- `X = 4`: `Z.card = 1`, so all 4 nonzero `α r` are distinct and `8 M(β') ≥ 20`
      have hZ1 : Z.card = 1 := by omega
      have hinj : ∀ r ∈ S, ∀ s ∈ S, r ≠ s → α r ≠ α s := by
        intro r _ s _ hrs heq
        have hsub : ({r, s} : Finset (Fin 5)) ⊆ univ.filter (fun t : Fin 5 => α t = α r) := by
          intro t ht
          simp only [mem_insert, mem_singleton] at ht
          simp only [mem_filter, mem_univ, true_and]
          rcases ht with rfl | rfl
          · rfl
          · exact heq.symm
        have h2 : 2 ≤ (univ.filter (fun t : Fin 5 => α t = α r)).card := by
          rw [← Finset.card_pair hrs]; exact Finset.card_le_card hsub
        have hle1 := hZ_max r
        omega
      have hS_ge4 : (4 : ℝ) ≤ ∑ r ∈ S, normTrace (α r) := by
        calc (4 : ℝ) = ∑ _r ∈ S, (1 : ℝ) := by rw [Finset.sum_const, hSc]; norm_num
          _ ≤ ∑ r ∈ S, normTrace (α r) := Finset.sum_le_sum fun r hr =>
              one_le_normTrace_of_ne_zero (hα_int r) (by simpa [S] using hr)
      have hSS_ge12 : (12 : ℝ) ≤ ∑ r ∈ S, ∑ s ∈ S, normTrace (α r - α s) := by
        calc (12 : ℝ) = ∑ r ∈ S, ∑ s ∈ S.erase r, (1 : ℝ) := by
              have h1 : ∀ r ∈ S, ∑ _s ∈ S.erase r, (1 : ℝ) = 3 := fun r hr => by
                rw [Finset.sum_const, Finset.card_erase_of_mem hr, hSc]; norm_num
              rw [Finset.sum_congr rfl h1, Finset.sum_const, hSc]; norm_num
          _ ≤ ∑ r ∈ S, ∑ s ∈ S, normTrace (α r - α s) := by
              refine Finset.sum_le_sum fun r hr => ?_
              calc ∑ _s ∈ S.erase r, (1 : ℝ)
                  ≤ ∑ s ∈ S.erase r, normTrace (α r - α s) := by
                    refine Finset.sum_le_sum fun s hs => ?_
                    have hmem : s ∈ S := Finset.mem_of_mem_erase hs
                    have hne : r ≠ s := (Finset.ne_of_mem_erase hs).symm
                    exact one_le_normTrace_of_ne_zero ((hα_int r).sub (hα_int s))
                      (sub_ne_zero.mpr (hinj r hr s hmem hne))
                _ ≤ ∑ s ∈ S, normTrace (α r - α s) :=
                    Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset r S)
                      fun _ _ _ => normTrace_nonneg _
      rw [hZ1] at hsplit
      simp only [Nat.cast_one, mul_one] at hsplit
      linarith
  · -- `numRoots β ≤ 2`: cases (1) and (2) directly
    have hle2 : numRoots β ≤ 2 := by omega
    interval_cases hnr : numRoots β
    · have h0 : β = 0 := (numRoots_eq_zero_iff hβ).mp hnr
      exact ⟨1, isRootOfUnity_one, Or.inl (Or.inl (by simp [h0]))⟩
    · have hru : IsRootOfUnity β := (numRoots_eq_one_iff hβ).mp hnr
      exact ⟨β⁻¹, hru.inv, Or.inl (Or.inr (inv_mul_cancel₀ hru.ne_zero))⟩
    · have hmem2 : ∃ f : Fin 2 → ℂ, (∀ i, IsRootOfUnity (f i)) ∧ β = ∑ i, f i := by
        rw [← hnr]; exact numRoots_mem_of_isCyclotomicInt hβ
      obtain ⟨f, hf, hsum⟩ := hmem2
      refine ⟨1, isRootOfUnity_one, Or.inr (Or.inl ⟨f 0, f 1, hf 0, hf 1, ?_⟩)⟩
      rw [one_mul, hsum, Fin.sum_univ_two]

/-! ### 2. Helpers for Corollary 9.0.3 (`corr_94`) -/

/-- Any root of unity `ζ` of order `n = orderOf ζ` is the image of `zeta n` under some cyclotomic
automorphism `Complex.cyclotomicRingHom n u`. -/
private lemma exists_cyclotomicRingHom_zeta_eq {ζ : ℂ} (hζ : IsRootOfUnity ζ) :
    let n := orderOf ζ
    0 < n ∧ ∃ (_ : NeZero n) (u : (ZMod n)ˣ), Complex.cyclotomicRingHom n u (zeta n) = ζ := by
  intro n
  have hn : 0 < n := orderOf_pos_iff.mpr (isRootOfUnity_iff_isOfFinOrder.mp hζ)
  have : NeZero n := ⟨hn.ne'⟩
  have hprim : IsPrimitiveRoot (zeta n) n := isPrimitiveRoot_zeta hn
  have hpow : ζ ^ n = 1 := pow_orderOf_eq_one ζ
  obtain ⟨k, hkn, hkz⟩ := hprim.eq_pow_of_pow_eq_one hpow
  have hcop : Nat.Coprime k n := by
    by_cases hk0 : k = 0
    · subst hk0
      simp only [pow_zero] at hkz
      have hn1 : n = 1 := by simp [n, ← hkz]
      rw [hn1]; exact (Nat.coprime_zero_left 1).mpr rfl
    · have hord_z : orderOf (zeta n) = n := hprim.eq_orderOf.symm
      have hord_k : orderOf (zeta n ^ k) = n := by rw [hkz]
      rw [orderOf_pow' (zeta n) hk0, hord_z] at hord_k
      have hgcd_pos : 0 < n.gcd k := Nat.gcd_pos_of_pos_left k hn
      have hgcd1 : n.gcd k = 1 := by
        have hmul : n / n.gcd k * n.gcd k = n := Nat.div_mul_cancel (Nat.gcd_dvd_left n k)
        rw [hord_k] at hmul
        exact Nat.eq_of_mul_eq_mul_left hn (by simpa [mul_one] using hmul)
      rw [Nat.coprime_comm]
      exact hgcd1
  let u : (ZMod n)ˣ := ZMod.unitOfCoprime k hcop
  refine ⟨hn, inferInstance, u, ?_⟩
  rw [Complex.cyclotomicRingHom_apply_of_pow_eq_one u (zeta_pow_self n)]
  have huval : (u : ZMod n).val = k % n := by
    simp only [u, ZMod.coe_unitOfCoprime, ZMod.val_natCast]
  rw [huval, ← zeta_pow_mod_field n k, hkz]

/-- Any `ζ + ζ⁻¹` with `ζ` a root of unity is Galois conjugate to `2 cos(2π / n)` for `n > 0`. -/
private lemma exists_galoisConjugate_two_cos_of_add_inv {ζ : ℂ} (hζ : IsRootOfUnity ζ) :
    ∃ n : ℕ, 0 < n ∧
      IsGaloisConjugate (ζ + ζ⁻¹) ((2 * Real.cos (2 * Real.pi / n) : ℝ) : ℂ) := by
  set n := orderOf ζ
  obtain ⟨hn, hne, u, hu⟩ := exists_cyclotomicRingHom_zeta_eq hζ
  have : NeZero n := hne
  have hcyc : IsCyclotomicInt (zeta n + (zeta n)⁻¹) :=
    (IsCyclotomicInt.of_isRootOfUnity (isRootOfUnity_zeta hn)).add
      (IsCyclotomicInt.of_isRootOfUnity (isRootOfUnity_zeta hn).inv)
  have hmap : Complex.cyclotomicRingHom n u (zeta n + (zeta n)⁻¹) = ζ + ζ⁻¹ := by
    rw [map_add, map_inv₀, hu]
  have hconj : IsGaloisConjugate (zeta n + (zeta n)⁻¹) (ζ + ζ⁻¹) := by
    rw [← hmap]; exact isGaloisConjugate_cyclotomicRingHom (n := n) u hcyc.isAlgebraic
  have hcos : zeta n + (zeta n)⁻¹ = ((2 * Real.cos (2 * Real.pi / n) : ℝ) : ℂ) := by
    simpa [pow_one, mul_one] using zeta_pow_add_inv hn 1
  rw [hcos] at hconj
  exact ⟨n, hn, hconj.symm⟩

/-- Sum of `r`-th powers of primitive `n`-th roots of unity over `(ZMod n)ˣ` equals the arithmetic
Ramanujan sum `PaperLib.Nat.ramanujanSum n r`. -/
private lemma sum_units_zeta_pow_eq_ramanujanSum {n : ℕ} [NeZero n] (hn : 0 < n) (r : ℕ) :
    ∑ u : (ZMod n)ˣ, zeta n ^ ((u : ZMod n).val * r) = (PaperLib.Nat.ramanujanSum n r : ℂ) := by
  rw [← PaperLib.Complex.ramanujanExpSum_eq_ramanujanSum, PaperLib.Complex.ramanujanExpSum_def]
  refine Finset.sum_bij (fun (u : (ZMod n)ˣ) _ =>
      if (u : ZMod n).val = 0 then n else (u : ZMod n).val)
    (fun u _ => by
      simp only [mem_filter, mem_Icc]; split_ifs with h0
      · have hcop := ZMod.val_coe_unit_coprime u
        rw [h0, Nat.coprime_zero_left] at hcop
        rw [hcop]; exact ⟨⟨le_refl 1, le_refl 1⟩, Nat.coprime_one_left 1⟩
      · exact ⟨⟨Nat.pos_of_ne_zero h0, (ZMod.val_lt _).le⟩, ZMod.val_coe_unit_coprime u⟩)
    (fun u₁ _ u₂ _ heq => by
      ext
      by_cases h1 : (u₁ : ZMod n).val = 0 <;> by_cases h2 : (u₂ : ZMod n).val = 0 <;>
        simp only [h1, h2, ↓reduceIte] at heq
      · exact ZMod.val_injective n (h1.trans h2.symm)
      · exact absurd heq (ne_of_gt (ZMod.val_lt _))
      · exact absurd heq.symm (ne_of_gt (ZMod.val_lt _))
      · exact ZMod.val_injective n heq)
    (fun a ha => by
      simp only [mem_filter, mem_Icc] at ha
      let u : (ZMod n)ˣ := ZMod.unitOfCoprime a ha.2
      refine ⟨u, mem_univ u, ?_⟩
      by_cases han : a = n
      · subst han
        have ha1 : a = 1 := by simpa using ha.2
        subst ha1
        have hv : (u : ZMod 1).val = 0 := by have := ZMod.val_lt (u : ZMod 1); omega
        simp [hv]
      · have hv : (u : ZMod n).val = a := by
          simp only [u, ZMod.coe_unitOfCoprime]
          exact ZMod.val_natCast_of_lt (lt_of_le_of_ne ha.1.2 han)
        have hne0 : a ≠ 0 := by omega
        simp [hv, hne0])
    (fun u _ => by
      rw [zeta_def_of_ne_zero hn.ne']; split_ifs with h0
      · rw [h0, zero_mul, pow_zero, pow_mul, (isPrimitiveRoot_exp n hn.ne').pow_eq_one, one_pow]
      · rfl)

/-- Exact normalized-trace formula for `1 + ζ_n + ζ_n⁻¹` in terms of `μ(n)` and the Ramanujan sum
`c_n(2)`. -/
private lemma normTrace_one_add_zeta_add_inv {n : ℕ} (hn : 0 < n) :
    normTrace (1 + zeta n + (zeta n)⁻¹) =
      (3 * (n.totient : ℝ) + 4 * (μ n : ℝ) + 2 * (PaperLib.Nat.ramanujanSum n 2 : ℝ)) /
        (n.totient : ℝ) := by
  have : NeZero n := ⟨hn.ne'⟩
  have hmem : 1 + zeta n + (zeta n)⁻¹ ∈ Complex.cyclotomicIntermediateField n :=
    add_mem (add_mem (one_mem _) zeta_mem_cyclotomicIntermediateField)
      (inv_mem zeta_mem_cyclotomicIntermediateField)
  rw [normTrace_eq_avg_cyclotomic hmem, ZMod.card_units_eq_totient]
  have hram1 : ∑ u : (ZMod n)ˣ, zeta n ^ (u : ZMod n).val = (μ n : ℂ) := by
    have h := sum_units_zeta_pow_eq_ramanujanSum hn 1
    simpa [mul_one, PaperLib.Nat.ramanujanSum_one_right] using h
  have hram2 : ∑ u : (ZMod n)ˣ, (zeta n ^ (u : ZMod n).val) ^ 2 =
      (PaperLib.Nat.ramanujanSum n 2 : ℂ) := by
    have h := sum_units_zeta_pow_eq_ramanujanSum hn 2
    simpa [pow_mul] using h
  have hsum_sq : ∑ u : (ZMod n)ˣ,
        ‖Complex.cyclotomicRingHom n u (1 + zeta n + (zeta n)⁻¹)‖ ^ 2 =
      3 * (n.totient : ℝ) + 4 * (μ n : ℝ) + 2 * (PaperLib.Nat.ramanujanSum n 2 : ℝ) := by
    apply Complex.ofReal_injective
    simp only [ofReal_sum, ofReal_add, ofReal_mul, ofReal_ofNat, ofReal_natCast, ofReal_intCast]
    have hterm : ∀ u : (ZMod n)ˣ,
        ((‖Complex.cyclotomicRingHom n u (1 + zeta n + (zeta n)⁻¹)‖ ^ 2 : ℝ) : ℂ) =
          3 + 2 * zeta n ^ (u : ZMod n).val + 2 * star (zeta n ^ (u : ZMod n).val) +
            (zeta n ^ (u : ZMod n).val) ^ 2 + star ((zeta n ^ (u : ZMod n).val) ^ 2) := by
      intro u
      rw [map_add, map_add, map_one, map_inv₀,
        Complex.cyclotomicRingHom_apply_of_pow_eq_one u (zeta_pow_self n)]
      set w := zeta n ^ (u : ZMod n).val
      have hw_star : star w = w⁻¹ := by
        rw [star_pow, star_zeta, inv_pow]
      have hw_mul : w * star w = 1 := by
        rw [hw_star, mul_inv_cancel₀ (pow_ne_zero _ (zeta_ne_zero n))]
      have hreal : star (1 + w + w⁻¹) = 1 + w + w⁻¹ := by
        rw [star_add, star_add, star_one, hw_star, ← hw_star, star_star]; ring
      have hnsq : ((‖1 + w + w⁻¹‖ ^ 2 : ℝ) : ℂ) = (1 + w + w⁻¹) * star (1 + w + w⁻¹) := by
        rw [Complex.sq_norm, ← Complex.mul_conj]; rfl
      have hw_sq : star (w ^ 2) = (star w) ^ 2 := star_pow w 2
      rw [hnsq, hreal, ← hw_star, hw_sq]
      linear_combination 2 * hw_mul
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      ZMod.card_units_eq_totient, nsmul_eq_mul, ← star_sum, hram1, hram2]
    simp only [Complex.star_def, map_intCast]
    ring
  rw [hsum_sq]

/-- Elementary bound `|μ(n)| ≤ 1` (in integer form `-1 ≤ μ(n) ∧ μ(n) ≤ 1`). -/
private lemma moebius_bounds (n : ℕ) : (-1 : ℤ) ≤ μ n ∧ (μ n : ℤ) ≤ 1 := by
  by_cases hsf : Squarefree n
  · rw [ArithmeticFunction.moebius_apply_of_squarefree hsf]
    rcases neg_one_pow_eq_or ℤ (ArithmeticFunction.cardFactors n) with h | h <;> rw [h] <;> omega
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf]; omega

/-- Universal lower bound `4 * μ(n) + 2 * c_n(2) ≥ -6` for all `n ≥ 1`. -/
private lemma four_moebius_add_two_ramanujan_ge (n : ℕ) :
    (-6 : ℤ) ≤ 4 * μ n + 2 * PaperLib.Nat.ramanujanSum n 2 := by
  rw [PaperLib.Nat.ramanujanSum_def]
  by_cases h2 : 2 ∣ n
  · have hgcd : n.gcd 2 = 2 := Nat.gcd_eq_right h2
    rw [hgcd, show Nat.divisors 2 = {1, 2} by decide, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
    simp only [Nat.cast_one, one_mul, Nat.div_one, Nat.cast_ofNat]
    by_cases h4 : 4 ∣ n
    · have hnsq : ¬ Squarefree n := fun h => by
        have h22 : 2 * 2 ∣ n := h4
        exact (by decide : ¬ IsUnit (2 : ℕ)) (h 2 h22)
      rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq]
      have hbm := moebius_bounds (n / 2)
      omega
    · rcases h2 with ⟨m, rfl⟩
      have hm_odd : ¬ 2 ∣ m := fun ⟨k, hk⟩ => h4 ⟨k, by omega⟩
      have hcop : Nat.Coprime 2 m := Nat.prime_two.coprime_iff_not_dvd.mpr hm_odd
      have hmul : μ (2 * m) = -μ m := by
        rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
          ArithmeticFunction.moebius_apply_prime Nat.prime_two]
        ring
      rw [Nat.mul_div_cancel_left m (by norm_num : 0 < 2), hmul]
      have hbm := moebius_bounds m
      omega
  · have hgcd : n.gcd 2 = 1 :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr h2).symm.gcd_eq_one
    rw [hgcd, show Nat.divisors 1 = {1} by decide, Finset.sum_singleton]
    simp only [Nat.cast_one, one_mul, Nat.div_one]
    have hbn := moebius_bounds n
    omega

/-- Every positive integer `n` with `n.totient < 8` lies in
`{1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 18}`. -/
private lemma mem_small_totient_of_lt_eight {n : ℕ} (hn : 0 < n) (ht : n.totient < 8) :
    n ∈ ({1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 18} : Finset ℕ) := by
  have hdvd_le : ∀ d : ℕ, d ∣ n → d.totient < 8 := fun d hd =>
    lt_of_le_of_lt (Nat.le_of_dvd (Nat.totient_pos.mpr hn) (Nat.totient_dvd_of_dvd hd)) ht
  have hsub : n.primeFactors ⊆ ({2, 3, 5, 7} : Finset ℕ) := by
    intro p hp
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpn : p ∣ n := Nat.dvd_of_mem_primeFactors hp
    have hple : p ≤ 7 := by
      have hp8 : p.totient < 8 := hdvd_le p hpn
      rw [Nat.totient_prime hprime] at hp8
      have hne8 : p ≠ 8 := fun h => (by decide : ¬ Nat.Prime 8) (h ▸ hprime)
      omega
    have h2 := hprime.two_le
    interval_cases p <;>
      first | exact absurd hprime (by decide) | simp
  have ha : n.factorization 2 ≤ 3 := by
    by_contra hge
    have h16 : 2 ^ 4 ∣ n :=
      (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hn.ne').mpr (by omega)
    have := hdvd_le 16 h16; revert this; decide
  have hb : n.factorization 3 ≤ 2 := by
    by_contra hge
    have h27 : 3 ^ 3 ∣ n :=
      (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three hn.ne').mpr (by omega)
    have := hdvd_le 27 h27; revert this; decide
  have hc : n.factorization 5 ≤ 1 := by
    by_contra hge
    have h25 : 5 ^ 2 ∣ n :=
      (Nat.Prime.pow_dvd_iff_le_factorization (by decide) hn.ne').mpr (by omega)
    have := hdvd_le 25 h25; revert this; decide
  have hd : n.factorization 7 ≤ 1 := by
    by_contra hge
    have h49 : 7 ^ 2 ∣ n :=
      (Nat.Prime.pow_dvd_iff_le_factorization (by decide) hn.ne').mpr (by omega)
    have := hdvd_le 49 h49; revert this; decide
  set a := n.factorization 2
  set b := n.factorization 3
  set c := n.factorization 5
  set d := n.factorization 7
  have hn_eq : n = 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d := by
    apply Nat.eq_of_factorization_eq hn.ne' (by positivity)
    intro p
    rw [Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_mul (by positivity) (by positivity),
      Nat.Prime.factorization_pow Nat.prime_two,
      Nat.Prime.factorization_pow Nat.prime_three,
      Nat.Prime.factorization_pow (by decide : Nat.Prime 5),
      Nat.Prime.factorization_pow (by decide : Nat.Prime 7)]
    simp only [Finsupp.add_apply, Finsupp.single_apply]
    by_cases hp2 : 2 = p
    · subst hp2; simp [a]
    · by_cases hp3 : 3 = p
      · subst hp3; simp [b]
      · by_cases hp5 : 5 = p
        · subst hp5; simp [c]
        · by_cases hp7 : 7 = p
          · subst hp7; simp [d]
          · simp only [hp2, hp3, hp5, hp7, ↓reduceIte, add_zero]
            by_contra hne0
            have hmemp : p ∈ n.primeFactors := by
              rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr hne0
            have := hsub hmemp
            simp only [mem_insert, mem_singleton] at this
            omega
  have htot_eq : n.totient = (2 ^ a).totient * (3 ^ b).totient *
      (5 ^ c).totient * (7 ^ d).totient := by
    rw [hn_eq]
    have h1 : Nat.Coprime (2 ^ a * 3 ^ b * 5 ^ c) (7 ^ d) :=
      (((Nat.Coprime.pow a d (by decide)).mul_left
        (Nat.Coprime.pow b d (by decide))).mul_left (Nat.Coprime.pow c d (by decide)))
    have h2 : Nat.Coprime (2 ^ a * 3 ^ b) (5 ^ c) :=
      (Nat.Coprime.pow a c (by decide)).mul_left (Nat.Coprime.pow b c (by decide))
    have h3 : Nat.Coprime (2 ^ a) (3 ^ b) := Nat.Coprime.pow a b (by decide)
    rw [Nat.totient_mul h1, Nat.totient_mul h2, Nat.totient_mul h3]
  rw [htot_eq] at ht
  rw [hn_eq]
  interval_cases a <;> interval_cases b <;> interval_cases c <;> interval_cases d <;>
    first
    | (exfalso; revert ht; decide)
    | decide

/-- For `n ∈ {1, 8, 9, 10, 12, 14, 18}`, `4 * μ(n) + 2 * c_n(2) ≥ 0`. -/
private lemma four_moebius_add_two_ramanujan_nonneg_small {n : ℕ}
    (hn : n = 1 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 12 ∨ n = 14 ∨ n = 18) :
    (0 : ℤ) ≤ 4 * μ n + 2 * PaperLib.Nat.ramanujanSum n 2 := by
  have hnsq_of : ∀ m k : ℕ, 1 < k → k * k ∣ m → μ m = 0 := fun m k hk hd =>
    ArithmeticFunction.moebius_eq_zero_of_not_squarefree fun hsf =>
      (Nat.isUnit_iff.not.mpr (by omega)) (hsf k hd)
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [PaperLib.Nat.ramanujanSum_one_left]
  · rw [PaperLib.Nat.ramanujanSum_def, show Nat.gcd 8 2 = 2 by decide,
      show Nat.divisors 2 = {1, 2} by decide, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
    simp [hnsq_of 8 2 (by decide) (by decide), hnsq_of 4 2 (by decide) (by decide)]
  · rw [PaperLib.Nat.ramanujanSum_def, show Nat.gcd 9 2 = 1 by decide,
      show Nat.divisors 1 = {1} by decide, Finset.sum_singleton]
    simp [hnsq_of 9 3 (by decide) (by decide)]
  · rw [PaperLib.Nat.ramanujanSum_def, show Nat.gcd 10 2 = 2 by decide,
      show Nat.divisors 2 = {1, 2} by decide, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
    have h10 : μ 10 = 1 := by
      rw [show (10 : ℕ) = 2 * 5 by norm_num,
        ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (by decide),
        ArithmeticFunction.moebius_apply_prime Nat.prime_two,
        ArithmeticFunction.moebius_apply_prime (by decide : Nat.Prime 5)]
      norm_num
    have h5 : μ 5 = -1 := ArithmeticFunction.moebius_apply_prime (by decide)
    simp [h10, h5]
  · rw [PaperLib.Nat.ramanujanSum_def, show Nat.gcd 12 2 = 2 by decide,
      show Nat.divisors 2 = {1, 2} by decide, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
    have h6 : μ 6 = 1 := by
      rw [show (6 : ℕ) = 2 * 3 by norm_num,
        ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (by decide),
        ArithmeticFunction.moebius_apply_prime Nat.prime_two,
        ArithmeticFunction.moebius_apply_prime Nat.prime_three]
      norm_num
    simp [hnsq_of 12 2 (by decide) (by decide), h6]
  · rw [PaperLib.Nat.ramanujanSum_def, show Nat.gcd 14 2 = 2 by decide,
      show Nat.divisors 2 = {1, 2} by decide, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
    have h14 : μ 14 = 1 := by
      rw [show (14 : ℕ) = 2 * 7 by norm_num,
        ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (by decide),
        ArithmeticFunction.moebius_apply_prime Nat.prime_two,
        ArithmeticFunction.moebius_apply_prime (by decide : Nat.Prime 7)]
      norm_num
    have h7 : μ 7 = -1 := ArithmeticFunction.moebius_apply_prime (by decide)
    simp [h14, h7]
  · rw [PaperLib.Nat.ramanujanSum_def, show Nat.gcd 18 2 = 2 by decide,
      show Nat.divisors 2 = {1, 2} by decide, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
    simp [hnsq_of 18 3 (by decide) (by decide), hnsq_of 9 3 (by decide) (by decide)]

/-- For `n ∈ {2, 3, 4, 5, 6}`, `1 + ζ_n + ζ_n⁻¹` has `numRoots ≤ 2`. -/
private lemma numRoots_one_add_zeta_add_inv_le_two {n : ℕ}
    (hn : n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6) :
    numRoots (1 + zeta n + (zeta n)⁻¹) ≤ 2 := by
  rcases hn with rfl | rfl | rfl | rfl | rfl
  · have hz2 : zeta 2 = -1 := by
      rw [zeta_def_of_ne_zero (by norm_num)]
      have h : (2 * Real.pi * I / ((2 : ℕ) : ℂ)) = Real.pi * I := by push_cast; ring
      rw [h, Complex.exp_pi_mul_I]
    rw [hz2, inv_neg, inv_one, show (1 : ℂ) + -1 + -1 = -1 by ring]
    exact (numRoots_eq_one_iff (IsCyclotomicInt.of_isRootOfUnity isRootOfUnity_neg_one)).mpr
      isRootOfUnity_neg_one |>.le.trans (by norm_num)
  · have hinv : (zeta 3)⁻¹ = zeta 3 ^ 2 := by
      have h := zeta_pow_neg_fin (N := 3) 1
      have h1 : zeta 3 ^ 2 * zeta 3 = 1 := by simpa using h
      exact inv_eq_of_mul_eq_one_left h1
    rw [hinv, show 1 + zeta 3 + zeta 3 ^ 2 = zeta 3 ^ 2 + zeta 3 + 1 by ring,
      zeta3_sq_add_zeta3_add_one, numRoots_zero]
    exact Nat.zero_le 2
  · have hz4 : zeta 4 = I := by
      rw [zeta_def_of_ne_zero (by norm_num)]
      have h : (2 * Real.pi * I / ((4 : ℕ) : ℂ)) = (Real.pi / 2 : ℝ) * I := by push_cast; ring
      rw [h, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_pi_div_two, Real.sin_pi_div_two]
      simp
    rw [hz4, inv_I, show (1 : ℂ) + I + -I = 1 by ring]
    exact (numRoots_eq_one_iff IsCyclotomicInt.one).mpr isRootOfUnity_one |>.le.trans (by norm_num)
  · have hsum5 : ∑ r : Fin 5, zeta 5 ^ r.val = 0 := sum_zeta_prime_eq_zero (by decide)
    rw [Fin.sum_univ_five] at hsum5
    change 1 + zeta 5 ^ 1 + zeta 5 ^ 2 + zeta 5 ^ 3 + zeta 5 ^ 4 = 0 at hsum5
    have hinv5 : (zeta 5)⁻¹ = zeta 5 ^ 4 := by
      have h : zeta 5 ^ 4 * zeta 5 = 1 := by
        rw [← pow_succ, zeta_pow_self 5]
      exact inv_eq_of_mul_eq_one_left h
    have heq : 1 + zeta 5 + (zeta 5)⁻¹ = -(zeta 5 ^ 2) + -(zeta 5 ^ 3) := by
      rw [hinv5]; linear_combination hsum5
    rw [heq]
    exact numRoots_le_two_of_add ((isRootOfUnity_zeta (by norm_num)).pow 2).neg
      ((isRootOfUnity_zeta (by norm_num)).pow 3).neg
  · have hz6 : zeta 6 + (zeta 6)⁻¹ = 1 := by
      have h := zeta_pow_add_inv (by norm_num : 0 < 6) 1
      simp only [pow_one, Nat.cast_one, mul_one, Nat.cast_ofNat] at h
      rw [h, show (2 * Real.pi / 6 : ℝ) = Real.pi / 3 by ring, Real.cos_pi_div_three]
      norm_num
    rw [show 1 + zeta 6 + (zeta 6)⁻¹ = 1 + (zeta 6 + (zeta 6)⁻¹) by ring, hz6]
    exact numRoots_le_two_of_add isRootOfUnity_one isRootOfUnity_one

/-- For any root of unity `ζ`, if `1 + ζ + ζ⁻¹` has `numRoots = 3` and `normTrace < 9 / 4`, then
`1 + ζ + ζ⁻¹` is Galois conjugate to `1 + 2 cos(2π / 7)`. -/
private lemma one_add_root_add_inv_conj_seven {ζ : ℂ} (hζ : IsRootOfUnity ζ)
    (hnum : numRoots (1 + ζ + ζ⁻¹) = 3) (hM : normTrace (1 + ζ + ζ⁻¹) < 9 / 4) :
    IsGaloisConjugate (1 + ζ + ζ⁻¹) ((1 + 2 * Real.cos (2 * Real.pi / 7) : ℝ) : ℂ) := by
  set n := orderOf ζ
  obtain ⟨hn, hne, u, hu⟩ := exists_cyclotomicRingHom_zeta_eq hζ
  have : NeZero n := hne
  have hcyc_n : IsCyclotomicInt (1 + zeta n + (zeta n)⁻¹) :=
    (IsCyclotomicInt.one.add (IsCyclotomicInt.of_isRootOfUnity (isRootOfUnity_zeta hn))).add
      (IsCyclotomicInt.of_isRootOfUnity (isRootOfUnity_zeta hn).inv)
  have hmap : Complex.cyclotomicRingHom n u (1 + zeta n + (zeta n)⁻¹) = 1 + ζ + ζ⁻¹ := by
    rw [map_add, map_add, map_one, map_inv₀, hu]
  have hconj : IsGaloisConjugate (1 + zeta n + (zeta n)⁻¹) (1 + ζ + ζ⁻¹) := by
    rw [← hmap]; exact isGaloisConjugate_cyclotomicRingHom (n := n) u hcyc_n.isAlgebraic
  have hMn : normTrace (1 + zeta n + (zeta n)⁻¹) < 9 / 4 := by
    rw [normTrace_eq_of_isGaloisConjugate hconj]; exact hM
  have hnum_le : numRoots (1 + ζ + ζ⁻¹) ≤ numRoots (1 + zeta n + (zeta n)⁻¹) := by
    obtain ⟨f, hf, hsum⟩ := numRoots_mem_of_isCyclotomicInt hcyc_n
    refine numRoots_le_of_eq_sum (fun i => Complex.cyclotomicRingHom n u (f i))
      (fun i => (hf i).map_ringHom _) ?_
    rw [← map_sum, ← hsum, hmap]
  have htot_lt : n.totient < 8 := by
    by_contra hge
    push Not at hge
    have hge8 : (8 : ℝ) ≤ (n.totient : ℝ) := by exact_mod_cast hge
    have hpos : (0 : ℝ) < (n.totient : ℝ) := by linarith
    have hram_ge : (-6 : ℝ) ≤ 4 * (μ n : ℝ) + 2 * (PaperLib.Nat.ramanujanSum n 2 : ℝ) := by
      exact_mod_cast four_moebius_add_two_ramanujan_ge n
    rw [normTrace_one_add_zeta_add_inv hn, div_lt_iff₀ hpos] at hMn
    linarith
  have hmem := mem_small_totient_of_lt_eight hn htot_lt
  have hnot_small_num : ¬ (n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6) := fun h => by
    have hle2 := numRoots_one_add_zeta_add_inv_le_two h
    omega
  have hnot_small_M : ¬ (n = 1 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 12 ∨ n = 14 ∨ n = 18) := fun h => by
    have hge0 : (0 : ℝ) ≤ 4 * (μ n : ℝ) + 2 * (PaperLib.Nat.ramanujanSum n 2 : ℝ) := by
      exact_mod_cast four_moebius_add_two_ramanujan_nonneg_small h
    have hpos : (0 : ℝ) < (n.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hn)
    rw [normTrace_one_add_zeta_add_inv hn, div_lt_iff₀ hpos] at hMn
    linarith
  have hn7 : n = 7 := by
    change n ∈ ({1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 18} : Finset ℕ) at hmem
    simp only [mem_insert, mem_singleton] at hmem
    rcases hmem with h | h | h | h | h | h | h | h | h | h | h | h | h
    · exact absurd (by simp [h]) hnot_small_M
    · exact absurd (by simp [h]) hnot_small_num
    · exact absurd (by simp [h]) hnot_small_num
    · exact absurd (by simp [h]) hnot_small_num
    · exact absurd (by simp [h]) hnot_small_num
    · exact absurd (by simp [h]) hnot_small_num
    · exact h
    · exact absurd (by simp [h]) hnot_small_M
    · exact absurd (by simp [h]) hnot_small_M
    · exact absurd (by simp [h]) hnot_small_M
    · exact absurd (by simp [h]) hnot_small_M
    · exact absurd (by simp [h]) hnot_small_M
    · exact absurd (by simp [h]) hnot_small_M
  rw [hn7] at hconj
  have hcos7 : 1 + zeta 7 + (zeta 7)⁻¹ = ((1 + 2 * Real.cos (2 * Real.pi / 7) : ℝ) : ℂ) := by
    have h := zeta_pow_add_inv (by norm_num : 0 < 7) 1
    simp only [pow_one, Nat.cast_one, mul_one, Nat.cast_ofNat] at h
    rw [Complex.ofReal_add, Complex.ofReal_one, ← h]
    ring
  rw [hcos7] at hconj
  exact hconj.symm

/-- If `u` and `v` are roots of unity with real sum `(u + v).im = 0`, then either `u + v = 0` or
`v = u⁻¹`. -/
private lemma eq_neg_or_inv_of_add_im_eq_zero {u v : ℂ}
    (hu : IsRootOfUnity u) (hv : IsRootOfUnity v) (him : (u + v).im = 0) :
    u + v = 0 ∨ v = u⁻¹ := by
  have him' : v.im = -u.im := by simp only [add_im] at him; linarith
  have hnu : u.re ^ 2 + u.im ^ 2 = 1 := by
    have h := congr_arg (· ^ 2) hu.norm_eq_one
    rw [Complex.sq_norm, Complex.normSq_apply] at h; linarith
  have hnv : v.re ^ 2 + v.im ^ 2 = 1 := by
    have h := congr_arg (· ^ 2) hv.norm_eq_one
    rw [Complex.sq_norm, Complex.normSq_apply] at h; linarith
  have hsq : v.re ^ 2 = u.re ^ 2 := by rw [him'] at hnv; nlinarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hre | hre
  · right
    rw [← hu.star_eq_inv]
    apply Complex.ext
    · simpa using hre
    · simpa using him'
  · left
    apply Complex.ext
    · simp [hre]
    · simp [him']

/-- A root of unity `z` with `z.im = 0` equals `1` or `-1`. -/
private lemma eq_one_or_neg_one_of_im_zero {z : ℂ} (hz : IsRootOfUnity z) (him : z.im = 0) :
    z = 1 ∨ z = -1 := by
  have hn : z.re ^ 2 + z.im ^ 2 = 1 := by
    have h := congr_arg (· ^ 2) hz.norm_eq_one
    rw [Complex.sq_norm, Complex.normSq_apply] at h; linarith
  have hsq : z.re ^ 2 = (1 : ℝ) ^ 2 := by rw [him] at hn; linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h1 | h1
  · left; exact Complex.ext h1 (by simp [him])
  · right; exact Complex.ext h1 (by simp [him])

/-- Real cyclotomic integers with `numRoots β = 3` (the `k = 3` case of Lemma 4.1.3): either
`β = ±(1 + ζ + ζ⁻¹)` for a root of unity `ζ`, or `β` is Galois conjugate to `eta3`. -/
private lemma real_numRoots_three_cases {β : ℂ} (hβ : IsCyclotomicInt β) (hreal : β.im = 0)
    (hnum : numRoots β = 3) :
    (∃ ζ : ℂ, IsRootOfUnity ζ ∧ (β = 1 + ζ + ζ⁻¹ ∨ β = -(1 + ζ + ζ⁻¹))) ∨
      IsGaloisConjugate β eta3 := by
  have hmem3 : ∃ ξ : Fin 3 → ℂ, (∀ i, IsRootOfUnity (ξ i)) ∧ β = ∑ i, ξ i := by
    rw [← hnum]; exact numRoots_mem_of_isCyclotomicInt hβ
  obtain ⟨ξ, hξ, hβ_sum⟩ := hmem3
  let f : Fin 6 → ℂ := fun k =>
    if hk : k.val < 3 then ξ ⟨k.val, hk⟩ else -(ξ ⟨k.val - 3, by omega⟩)⁻¹
  have hf_ru : ∀ k : Fin 6, IsRootOfUnity (f k) := fun k => by
    dsimp only [f]; split_ifs with hk
    · exact hξ _
    · exact (hξ _).inv.neg
  have hstar_β : star β = β := Complex.conj_eq_iff_im.mpr hreal
  have hsum_f : ∑ k : Fin 6, f k = 0 := by
    have hsplit : ∑ k : Fin 6, f k =
        (∑ i : Fin 3, ξ i) + ∑ i : Fin 3, -(ξ i)⁻¹ := by
      rw [Fin.sum_univ_six, Fin.sum_univ_three, Fin.sum_univ_three]
      simp only [f, Fin.val_zero, Fin.val_one, Fin.val_two]
      norm_num; ring
    have hstar_sum : ∑ i : Fin 3, (ξ i)⁻¹ = star β := by
      rw [hβ_sum, star_sum]
      refine Finset.sum_congr rfl fun i _ => (hξ i).star_eq_inv.symm
    rw [hsplit, ← hβ_sum, Finset.sum_neg_distrib, hstar_sum, hstar_β, add_neg_cancel]
  have hvan : rootsOfUnity.IsVanishingRootSum f :=
    rootsOfUnity.isVanishingRootSum_iff.mpr
      ⟨fun k => isRootOfUnity_iff_isOfFinOrder.mp (hf_ru k), hsum_f⟩
  by_cases hmin : rootsOfUnity.IsMinimalVanishingRootSum f
  · -- Minimal 6-term vanishing sum: apply `theorem_poo` + `real_case_pooSum6`
    have hpoo := theorem_poo hmin (by norm_num : 0 < 6) (by norm_num : 6 ≤ 10) ⟨3, rfl⟩
    have heq6 : EqUpToRotPerm f pooSum6 := by
      rcases hpoo with ⟨h2, -⟩ | ⟨-, h6⟩ | ⟨h8, -⟩ | ⟨h10, -⟩
      · omega
      · exact h6
      · omega
      · omega
    obtain ⟨ρ, σ, hρ, hσ⟩ := eqUpToRotPerm_iff.mp heq6
    have hm : (univ.val.map fun i : Fin 3 => ρ * ξ i) +
        (univ.val.map fun i : Fin 3 => -(ρ * (ξ i)⁻¹)) = univ.val.map pooSum6 := by
      have hmap_f : (univ.val.map fun k : Fin 6 => ρ * f k) = univ.val.map pooSum6 := by
        calc (univ.val.map fun k : Fin 6 => ρ * f k)
            = univ.val.map (fun k : Fin 6 => pooSum6 (σ k)) := by
              congr 1; ext k; exact hσ k
          _ = (univ.val.map σ).map pooSum6 := by rw [Multiset.map_map]; rfl
          _ = univ.val.map pooSum6 := by
              congr 1
              have hfin : Finset.univ.map σ.toEmbedding = Finset.univ := by
                ext x; simp
              have hval := congr_arg Finset.val hfin
              simp only [Finset.map_val] at hval
              exact hval
      rw [← hmap_f]
      have h6 : (univ : Finset (Fin 6)).val =
          ((univ : Finset (Fin 3)).val.map (Fin.castAdd 3)) +
          ((univ : Finset (Fin 3)).val.map (fun i => Fin.addNat i 3)) := by
        decide
      rw [h6, Multiset.map_add, Multiset.map_map, Multiset.map_map]
      apply congr_arg₂ (· + ·)
      · refine Multiset.map_congr rfl fun i _ => ?_
        simp [f, Fin.castAdd]
      · refine Multiset.map_congr rfl fun i _ => ?_
        have hnot : ¬ (i.val + 3 < 3) := by omega
        simp only [Function.comp_apply, Fin.val_addNat, f, hnot, ↓reduceDIte, Nat.add_sub_cancel]
        ring
    right
    rw [hβ_sum]
    exact real_case_pooSum6 hξ hρ hm
  · -- Non-minimal: extract nonempty subsum `T` with `1 ≤ T.card ≤ 3`
    rw [rootsOfUnity.isMinimalVanishingRootSum_iff] at hmin
    push Not at hmin
    obtain ⟨T₀, hT₀_ne, hT₀_univ, hT₀_sum⟩ := hmin hvan
    have hT₀_lt6 : T₀.card < 6 :=
      lt_of_le_of_ne (Finset.card_le_univ T₀) (fun h => hT₀_univ (Finset.eq_univ_of_card T₀ h))
    have hT_ex : ∃ T : Finset (Fin 6), 1 ≤ T.card ∧ T.card ≤ 3 ∧ ∑ k ∈ T, f k = 0 := by
      by_cases h3 : T₀.card ≤ 3
      · exact ⟨T₀, Finset.card_pos.mpr hT₀_ne, h3, hT₀_sum⟩
      · refine ⟨T₀ᶜ, ?_, ?_, ?_⟩
        · have := Finset.card_compl T₀; simp only [Fintype.card_fin] at this; omega
        · have := Finset.card_compl T₀; simp only [Fintype.card_fin] at this; omega
        · have := Finset.sum_add_sum_compl T₀ f; rw [hT₀_sum, zero_add, hsum_f] at this; exact this
    obtain ⟨T, hT1, hT3, hTsum⟩ := hT_ex
    let A : Finset (Fin 3) := univ.filter (fun i : Fin 3 => (⟨i.val, by omega⟩ : Fin 6) ∈ T)
    let B : Finset (Fin 3) := univ.filter (fun j : Fin 3 => (⟨j.val + 3, by omega⟩ : Fin 6) ∈ T)
    have hAB_sum : (∑ i ∈ A, ξ i) - ∑ j ∈ B, (ξ j)⁻¹ = 0 := by
      have hTA : T.filter (fun k : Fin 6 => k.val < 3) =
          A.image (fun i : Fin 3 => (⟨i.val, by omega⟩ : Fin 6)) := by
        ext k; simp only [A, mem_filter, mem_image, mem_univ, true_and]
        constructor
        · rintro ⟨hkT, hk3⟩; exact ⟨⟨k.val, hk3⟩, hkT, rfl⟩
        · rintro ⟨i, hiT, rfl⟩; exact ⟨hiT, i.isLt⟩
      have hTB : T.filter (fun k : Fin 6 => ¬ k.val < 3) =
          B.image (fun j : Fin 3 => (⟨j.val + 3, by omega⟩ : Fin 6)) := by
        ext k; simp only [B, mem_filter, mem_image, mem_univ, true_and]
        constructor
        · rintro ⟨hkT, hk3⟩
          refine ⟨⟨k.val - 3, by omega⟩, ?_, Fin.ext (by dsimp; omega)⟩
          convert hkT using 1; exact Fin.ext (by dsimp; omega)
        · rintro ⟨j, hjT, rfl⟩; exact ⟨hjT, by dsimp; omega⟩
      have hsplitT := (Finset.sum_filter_add_sum_filter_not T (fun k : Fin 6 => k.val < 3) f).symm
      rw [hTsum, hTA, hTB, Finset.sum_image (fun a _ b _ h => Fin.ext (by simpa using h)),
        Finset.sum_image (fun a _ b _ h => Fin.ext (by
          have := congr_arg Fin.val h; dsimp at this; omega))] at hsplitT
      have hsumA : ∑ i ∈ A, f ⟨i.val, by omega⟩ = ∑ i ∈ A, ξ i :=
        Finset.sum_congr rfl fun i _ => by simp [f, i.isLt]
      have hsumB : ∑ j ∈ B, f ⟨j.val + 3, by omega⟩ = -∑ j ∈ B, (ξ j)⁻¹ := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hnot : ¬ (j.val + 3 < 3) := by omega
        simp only [f, hnot, ↓reduceDIte, Nat.add_sub_cancel]
      rw [hsumA, hsumB, ← sub_eq_add_neg] at hsplitT
      exact hsplitT.symm
    have hAB_card : A.card + B.card = T.card := by
      have h1 := Finset.card_filter_add_card_filter_not (s := T) (p := fun k : Fin 6 => k.val < 3)
      have hA : (T.filter (fun k : Fin 6 => k.val < 3)).card = A.card := by
        have hTA : T.filter (fun k : Fin 6 => k.val < 3) =
            A.image (fun i : Fin 3 => (⟨i.val, by omega⟩ : Fin 6)) := by
          ext k; simp only [A, mem_filter, mem_image, mem_univ, true_and]
          constructor
          · rintro ⟨hkT, hk3⟩; exact ⟨⟨k.val, hk3⟩, hkT, rfl⟩
          · rintro ⟨i, hiT, rfl⟩; exact ⟨hiT, i.isLt⟩
        rw [hTA, Finset.card_image_of_injective _ (fun a b h => Fin.ext (by simpa using h))]
      have hB : (T.filter (fun k : Fin 6 => ¬ k.val < 3)).card = B.card := by
        have hTB : T.filter (fun k : Fin 6 => ¬ k.val < 3) =
            B.image (fun j : Fin 3 => (⟨j.val + 3, by omega⟩ : Fin 6)) := by
          ext k; simp only [B, mem_filter, mem_image, mem_univ, true_and]
          constructor
          · rintro ⟨hkT, hk3⟩
            refine ⟨⟨k.val - 3, by omega⟩, ?_, Fin.ext (by dsimp; omega)⟩
            convert hkT using 1; exact Fin.ext (by dsimp; omega)
          · rintro ⟨j, hjT, rfl⟩; exact ⟨hjT, by dsimp; omega⟩
        rw [hTB, Finset.card_image_of_injective _ (fun a b h => Fin.ext (by
          have := congr_arg Fin.val h; dsimp at this; omega))]
      rw [hA, hB] at h1; exact h1
    -- Helper: no nonempty subset of `ξ` sums to 0 (else `numRoots β ≤ 2`)
    have hno_van_sub : ∀ U : Finset (Fin 3), U.Nonempty → ∑ i ∈ U, ξ i ≠ 0 := by
      intro U hUne hUsum
      have hβ_compl : β = ∑ i ∈ Uᶜ, ξ i := by
        have h := Finset.sum_add_sum_compl U ξ
        rw [hUsum, zero_add, ← hβ_sum] at h; exact h.symm
      have hcard_le2 : Uᶜ.card ≤ 2 := by
        have hc := Finset.card_compl U; simp only [Fintype.card_fin] at hc
        have hpos := Finset.card_pos.mpr hUne; omega
      have hle : numRoots β ≤ (Uᶜ).card := by
        let e : Fin (Uᶜ).card ≃ {x // x ∈ Uᶜ} :=
          (Fintype.equivFinOfCardEq (Fintype.card_coe (Uᶜ))).symm
        refine numRoots_le_of_eq_sum (fun j => ξ (e j).1) (fun j => hξ _) ?_
        rw [hβ_compl, ← Finset.sum_attach (Uᶜ) ξ]
        exact (Equiv.sum_comp e (fun x : {x // x ∈ Uᶜ} => ξ x.1)).symm
      omega
    -- Neither `A` nor `B` can be empty
    have hA_pos : 1 ≤ A.card := by
      by_contra h0
      have hAe : A = ∅ := Finset.card_eq_zero.mp (by omega)
      have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
      rw [hAe, Finset.sum_empty, zero_sub, neg_eq_zero] at hAB_sum
      have hB0 : ∑ j ∈ B, ξ j = 0 := by
        have hs := congr_arg star hAB_sum
        rw [star_sum, star_zero] at hs
        refine (Finset.sum_congr rfl fun j _ => ?_).symm.trans hs
        rw [← (hξ j).star_eq_inv, star_star]
      exact hno_van_sub B hBne hB0
    have hB_pos : 1 ≤ B.card := by
      by_contra h0
      have hBe : B = ∅ := Finset.card_eq_zero.mp (by omega)
      have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
      rw [hBe, Finset.sum_empty, sub_zero] at hAB_sum
      exact hno_van_sub A hAne hAB_sum
    -- Helper: no 2-element sum `ξ x + ξ y` equals a root of unity (else `numRoots β ≤ 2`)
    have hno_pair_ru : ∀ x y : Fin 3, x ≠ y → ¬ IsRootOfUnity (ξ x + ξ y) := by
      intro x y hxy hru
      have hz_ex : ∃ z : Fin 3, z ≠ x ∧ z ≠ y ∧ univ = ({x, y, z} : Finset (Fin 3)) := by
        fin_cases x <;> fin_cases y <;> first | exact absurd rfl hxy |
          (first | exact ⟨2, by decide, by decide, by decide⟩
                 | exact ⟨1, by decide, by decide, by decide⟩
                 | exact ⟨0, by decide, by decide, by decide⟩)
      obtain ⟨z, hzx, hzy, huniv3⟩ := hz_ex
      have hβ2 : β = (ξ x + ξ y) + ξ z := by
        rw [hβ_sum, huniv3]
        have hx_notin : x ∉ ({y, z} : Finset (Fin 3)) := by simp [hxy, hzx.symm]
        rw [Finset.sum_insert hx_notin, Finset.sum_pair hzy.symm]; ring
      have hle2 : numRoots β ≤ 2 := by rw [hβ2]; exact numRoots_le_two_of_add hru (hξ z)
      omega
    -- Only `(A.card, B.card) ∈ {(1, 1), (1, 2), (2, 1)}` remain
    have hA_le2 : A.card ≤ 2 := by omega
    interval_cases hAc : A.card
    · -- `A.card = 1`: `B.card = 1` or `B.card = 2`
      obtain ⟨a, hAeq⟩ := Finset.card_eq_one.mp hAc
      have hB_le2 : B.card ≤ 2 := by omega
      interval_cases hBc : B.card
      · -- `A = {a}`, `B = {b}`: `ξ a = (ξ b)⁻¹`
        obtain ⟨b, hBeq⟩ := Finset.card_eq_one.mp hBc
        rw [hAeq, hBeq] at hAB_sum
        simp only [Finset.sum_singleton, sub_eq_zero] at hAB_sum
        by_cases hab : a = b
        · subst hab
          have hreal_a : (ξ a).im = 0 := by
            have hstar : star (ξ a) = ξ a := by rw [(hξ a).star_eq_inv, ← hAB_sum]
            exact Complex.conj_eq_iff_im.mp hstar
          have hpm := eq_one_or_neg_one_of_im_zero (hξ a) hreal_a
          have hpair : ∃ x y : Fin 3, x ≠ y ∧ a ≠ x ∧ a ≠ y ∧
              univ = ({a, x, y} : Finset (Fin 3)) := by
            fin_cases a
            · exact ⟨1, 2, by decide, by decide, by decide, by decide⟩
            · exact ⟨0, 2, by decide, by decide, by decide, by decide⟩
            · exact ⟨0, 1, by decide, by decide, by decide, by decide⟩
          obtain ⟨x, y, hxy, hax, hay, huniv3⟩ := hpair
          have hβ3 : β = ξ a + (ξ x + ξ y) := by
            rw [hβ_sum, huniv3]
            have ha_notin : a ∉ ({x, y} : Finset (Fin 3)) := by simp [hax, hay]
            rw [Finset.sum_insert ha_notin, Finset.sum_pair hxy]
          have him_xy : (ξ x + ξ y).im = 0 := by
            have h := congr_arg Complex.im hβ3
            rw [hreal, add_im, hreal_a, zero_add] at h
            exact h.symm
          rcases eq_neg_or_inv_of_add_im_eq_zero (hξ x) (hξ y) him_xy with h0 | hinv
          · have hle1 : numRoots β ≤ 1 := by
              rw [hβ3, h0, add_zero]
              exact ((numRoots_eq_one_iff (IsCyclotomicInt.of_isRootOfUnity (hξ a))).mpr (hξ a)).le
            omega
          · left
            rcases hpm with ha1 | ha1
            · refine ⟨ξ x, hξ x, Or.inl ?_⟩
              rw [hβ3, ha1, hinv]; ring
            · refine ⟨-(ξ x), (hξ x).neg, Or.inr ?_⟩
              rw [hβ3, ha1, hinv, inv_neg]; ring
        · -- `a ≠ b`: `ξ a = (ξ b)⁻¹`, so `ξ a + ξ b` is real, forcing the third term `ξ c = ±1`
          have hc_ex : ∃ c : Fin 3, c ≠ a ∧ c ≠ b ∧ univ = ({c, a, b} : Finset (Fin 3)) := by
            fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab |
              (first | exact ⟨2, by decide, by decide, by decide⟩
                     | exact ⟨1, by decide, by decide, by decide⟩
                     | exact ⟨0, by decide, by decide, by decide⟩)
          obtain ⟨c, hca, hcb, huniv3⟩ := hc_ex
          have hβ3 : β = ξ c + (ξ b + (ξ b)⁻¹) := by
            rw [hβ_sum, huniv3]
            have hc_notin : c ∉ ({a, b} : Finset (Fin 3)) := by simp [hca, hcb]
            rw [Finset.sum_insert hc_notin, Finset.sum_pair hab, hAB_sum]; ring
          have him_ab : (ξ b + (ξ b)⁻¹).im = 0 := by
            rw [← (hξ b).star_eq_inv]; simp
          have him_c : (ξ c).im = 0 := by
            have h := congr_arg Complex.im hβ3
            rw [hreal, add_im, him_ab, add_zero] at h
            exact h.symm
          left
          rcases eq_one_or_neg_one_of_im_zero (hξ c) him_c with hc1 | hc1
          · refine ⟨ξ b, hξ b, Or.inl ?_⟩
            rw [hβ3, hc1]; ring
          · refine ⟨-(ξ b), (hξ b).neg, Or.inr ?_⟩
            rw [hβ3, hc1, inv_neg]; ring
      · -- `A = {a}`, `B = {b₁, b₂}`: `(ξ a)⁻¹ = ξ b₁ + ξ b₂`, contradicting `hno_pair_ru`
        obtain ⟨b₁, b₂, hb12, hBeq⟩ := Finset.card_eq_two.mp hBc
        rw [hAeq, hBeq, Finset.sum_singleton, Finset.sum_pair hb12, sub_eq_zero] at hAB_sum
        have hsum_ru : ξ b₁ + ξ b₂ = (ξ a)⁻¹ := by
          have hs := congr_arg star hAB_sum
          rw [star_add, (hξ a).star_eq_inv, ← (hξ b₁).star_eq_inv, ← (hξ b₂).star_eq_inv,
            star_star, star_star] at hs
          exact hs.symm
        exact absurd (hsum_ru ▸ (hξ a).inv) (hno_pair_ru b₁ b₂ hb12)
    · -- `A.card = 2`, `B.card = 1`: `ξ a₁ + ξ a₂ = (ξ b)⁻¹`, contradicting `hno_pair_ru`
      obtain ⟨a₁, a₂, ha12, hAeq⟩ := Finset.card_eq_two.mp hAc
      have hBc1 : B.card = 1 := by omega
      obtain ⟨b, hBeq⟩ := Finset.card_eq_one.mp hBc1
      rw [hAeq, hBeq, Finset.sum_pair ha12, Finset.sum_singleton, sub_eq_zero] at hAB_sum
      exact absurd (hAB_sum ▸ (hξ b).inv) (hno_pair_ru a₁ a₂ ha12)

/-! ### 3. Corollary 9.0.3 (`corr_94`) -/

/-- **Corollary 9.0.3 (`corr:94`)**: Let $\beta$ be a totally real cyclotomic integer with
$\mathscr{M}(\beta) < 9/4$. Then there exists $\varepsilon \in \{1, -1\}$ such that
$\varepsilon \beta$ is Galois conjugate over $\mathbb{Q}$ to one of:
1. $2 \cos(2\pi / n)$ for some positive integer $n$,
2. $1 + 2 \cos(2\pi / 7)$,
3. $\eta = 2 \cos(\pi / 30) + 2 \cos(13\pi / 30)$. -/
theorem corr_94 {β : ℂ} (hβ : IsCyclotomicInt β) (htr : IsTotallyReal β)
    (hM : normTrace β < 9 / 4) :
    ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧
      ((∃ n : ℕ, 0 < n ∧
          IsGaloisConjugate (ε * β) ((2 * Real.cos (2 * Real.pi / n) : ℝ) : ℂ)) ∨
       IsGaloisConjugate (ε * β) ((1 + 2 * Real.cos (2 * Real.pi / 7) : ℝ) : ℂ) ∨
       IsGaloisConjugate (ε * β)
         ((2 * Real.cos (Real.pi / 30) + 2 * Real.cos (13 * Real.pi / 30) : ℝ) : ℂ)) := by
  -- From Theorem 9.0.1, `numRoots β ≤ 3`
  have hnum_le3 : numRoots β ≤ 3 := by
    obtain ⟨ω, hω, hcases⟩ := theorem_lazy hβ hM
    rw [← numRoots_mul_rootOfUnity hβ hω]
    rcases hcases with (h0 | h1) | ⟨u, v, hu, hv, huv⟩ |
        ⟨i, j, -, -, -, hij⟩ | ⟨s, i, j, -, -, -, -, hsij⟩
    · rw [h0, numRoots_zero]; omega
    · rw [h1, (numRoots_eq_one_iff IsCyclotomicInt.one).mpr isRootOfUnity_one]; omega
    · rw [huv]; exact (numRoots_le_two_of_add hu hv).trans (by norm_num)
    · rw [hij]
      exact numRoots_le_three_of_add isRootOfUnity_one
        ((isRootOfUnity_zeta (by norm_num)).pow _) ((isRootOfUnity_zeta (by norm_num)).pow _)
    · rw [hsij, show zeta 3 ^ s - (zeta 5 ^ i.val + zeta 5 ^ j.val) =
        zeta 3 ^ s + -(zeta 5 ^ i.val) + -(zeta 5 ^ j.val) by ring]
      exact numRoots_le_three_of_add ((isRootOfUnity_zeta (by norm_num)).pow _)
        ((isRootOfUnity_zeta (by norm_num)).pow _).neg
        ((isRootOfUnity_zeta (by norm_num)).pow _).neg
  by_cases hle2 : numRoots β ≤ 2
  · -- `house β ≤ 2`: apply Kronecker's theorem (`exists_rootOfUnity_add_inv_of_house_le_two`)
    have hho : house β ≤ 2 := (house_le_numRoots hβ).trans (by exact_mod_cast hle2)
    obtain ⟨ζ, hζ, hβ_eq⟩ := exists_rootOfUnity_add_inv_of_house_le_two hβ.isIntegral htr hho
    obtain ⟨n, hn, hconj⟩ := exists_galoisConjugate_two_cos_of_add_inv hζ
    rw [← hβ_eq] at hconj
    exact ⟨1, Or.inl rfl, Or.inl ⟨n, hn, by simpa using hconj⟩⟩
  · -- `numRoots β = 3`: classify via `real_numRoots_three_cases`
    have hnum3 : numRoots β = 3 := by omega
    rcases real_numRoots_three_cases hβ htr.im_eq_zero hnum3 with ⟨ζ, hζ, hpos | hneg⟩ | heta
    · rw [hpos] at hnum3 hM
      have hconj := one_add_root_add_inv_conj_seven hζ hnum3 hM
      rw [← hpos] at hconj
      exact ⟨1, Or.inl rfl, Or.inr (Or.inl (by simpa using hconj))⟩
    · have hβ_eq : -β = 1 + ζ + ζ⁻¹ := by rw [hneg]; ring
      have hnum3' : numRoots (1 + ζ + ζ⁻¹) = 3 := by
        rw [← hβ_eq, numRoots_neg hβ, hnum3]
      have hM' : normTrace (1 + ζ + ζ⁻¹) < 9 / 4 := by
        rw [← hβ_eq, normTrace_neg hβ]; exact hM
      have hconj := one_add_root_add_inv_conj_seven hζ hnum3' hM'
      rw [← hβ_eq] at hconj
      exact ⟨-1, Or.inr rfl, Or.inr (Or.inl (by simpa using hconj))⟩
    · rw [eta3_eq_exc7, exc7_def] at heta
      exact ⟨1, Or.inl rfl, Or.inr (Or.inr (by simpa using heta))⟩

end Papers.arxiv_1004_0665
