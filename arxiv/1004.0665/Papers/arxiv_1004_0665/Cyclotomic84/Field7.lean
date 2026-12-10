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

public import Papers.arxiv_1004_0665.CyclotomicInteger.Basic
public import Papers.arxiv_1004_0665.CyclotomicInteger.PrimeDecomposition
public import Papers.arxiv_1004_0665.VanishingSums.Minimal

import Mathlib.Data.Finset.Card
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

/-!
# Integers of `ℚ(ζ₇)` with small normalized trace

This file covers the first part of Section 7 of Calegari, Morrison, Snyder, *Cyclotomic integers,
fusion categories, and subfactors* (arXiv:1004.0665v2): the classification of the algebraic
integers `α ∈ ℚ(ζ₇)` with `normTrace α ≤ 4` (the paper's `ℳ(α) ≤ 4`), and the lower bounds on
`normTrace α` in terms of `numRoots α` (the paper's `𝒩(α)`) that follow from it.

The method is the paper's: write `α = ∑ r, b r * ζ₇ ^ r` with `b r ∈ ℤ`, use the identity
`12 * normTrace α = ∑ r, ∑ s, (b r - b s) ^ 2`, and enumerate the possible multiplicities of the
values of `b`. The same identity gives closed formulas for the normalized trace of sums and
differences of distinct 7th roots of unity, which are reused for `ℚ(ζ₂₁)` and `ℚ(ζ₈₄)`.

## Main results

* `normTrace_sum_zeta7`: `12 * normTrace (∑ r, b r * ζ₇ ^ r) = ∑ r, ∑ s, (b r - b s) ^ 2` for
  `b : Fin 7 → ℤ`.
* `normTrace_indicator_fin7`: a sum of `k` distinct 7th roots of unity has normalized trace
  `k * (7 - k) / 6`.
* `normTrace_sub_indicators_fin7`, `normTrace_add_indicators_fin7`: the analogous formulas for a
  difference and for a sum of two such sums.
* `field7_classification_of_normTrace_le_four`: Lemma 7.0.1, the classification of the integers
  of `ℚ(ζ₇)` with `normTrace α ≤ 4`, up to sign and a 7th root of unity.
* `field7_four_le_normTrace_of_four_le_numRoots`: Corollary 7.0.2, `numRoots α ≥ 4` implies
  `normTrace α ≥ 4` for integers of `ℚ(ζ₇)`.
* `two_le_normTrace_of_three_le_numRoots_7`, `five_thirds_le_normTrace_of_two_le_numRoots_7`:
  the companion bounds `numRoots α ≥ 3 → normTrace α ≥ 2` and
  `numRoots α ≥ 2 → normTrace α ≥ 5 / 3`.

## Implementation notes

Membership in `ℚ(ζ₇)` is expressed as `α ∈ Complex.cyclotomicIntermediateField 7`, and the paper's
implicit assumption that `α` is an algebraic integer as `IsIntegral ℤ α`. The first section
collects small facts about `zeta N`, roots of unity and `numRoots` that are used throughout the
`Cyclotomic84` directory.
-/

public section

open scoped BigOperators ComplexConjugate Real Polynomial
open Complex Polynomial

namespace Papers.arxiv_1004_0665

attribute [local instance] Complex.isCyclotomicExtension_cyclotomicIntermediateField

/-! ### Roots of unity and cyclotomic fields: auxiliary lemmas -/

/-- The cyclotomic field of conductor `1` is `ℚ`. -/
lemma cyclotomicIntermediateField_one_eq_bot :
    Complex.cyclotomicIntermediateField 1 = ⊥ := by
  apply le_antisymm _ bot_le
  rw [Complex.cyclotomicIntermediateField_le_iff]
  intro z _ hz
  rw [pow_one] at hz
  rw [hz]
  exact one_mem _

/-- An algebraic integer lying in `ℚ` is a rational integer. -/
lemma exists_int_of_mem_cyclotomic_one {x : ℂ} (hint : IsIntegral ℤ x)
    (hmem : x ∈ Complex.cyclotomicIntermediateField 1) : ∃ a : ℤ, x = (a : ℂ) := by
  rw [cyclotomicIntermediateField_one_eq_bot, IntermediateField.mem_bot] at hmem
  rcases hmem with ⟨q, rfl⟩
  have hintq : IsIntegral ℤ q := by
    rcases hint with ⟨p, hpm, hp0⟩
    refine ⟨p, hpm, ?_⟩
    apply (algebraMap ℚ ℂ).injective
    rw [map_zero]
    have hcomp : (algebraMap ℚ ℂ).comp (algebraMap ℤ ℚ) = algebraMap ℤ ℂ := RingHom.ext_int _ _
    have hmap : algebraMap ℚ ℂ (Polynomial.eval₂ (algebraMap ℤ ℚ) q p) =
        Polynomial.eval₂ (algebraMap ℤ ℂ) (algebraMap ℚ ℂ q) p := by
      rw [Polynomial.hom_eval₂, hcomp]
    simpa [Polynomial.aeval_def] using hmap.trans hp0
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp hintq
  exact ⟨a, by rw [← ha]; rfl⟩

lemma intCast_mem_cyclotomic (N : ℕ) (a : ℤ) :
    (a : ℂ) ∈ Complex.cyclotomicIntermediateField N := by
  have : (a : ℂ) = algebraMap ℚ ℂ (a : ℚ) := by simp
  rw [this]
  exact IntermediateField.algebraMap_mem _ _

/-- The normalized trace of a rational integer `a` is `a ^ 2`. -/
lemma normTrace_int (a : ℤ) : normTrace (a : ℂ) = (a : ℝ) ^ 2 := by
  have hmem : (a : ℂ) ∈ Complex.cyclotomicIntermediateField 1 := intCast_mem_cyclotomic 1 a
  rw [normTrace_eq_avg_cyclotomic (n := 1) hmem]
  have hcard : Fintype.card (ZMod 1)ˣ = 1 := by decide
  rw [hcard, Nat.cast_one, div_one]
  have huniv : (Finset.univ : Finset (ZMod 1)ˣ) = {1} := by decide
  rw [huniv, Finset.sum_singleton, map_intCast, Complex.norm_intCast, sq_abs]

/-- `ζ_{ab} ^ a = ζ_b`. -/
lemma zeta_mul_pow_left_field {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    zeta (a * b) ^ a = zeta b := by
  have hab : a * b ≠ 0 := (Nat.mul_pos ha hb).ne'
  rw [zeta_def_of_ne_zero hab, zeta_def_of_ne_zero hb.ne', ← Complex.exp_nat_mul]
  congr 1
  push_cast
  have haC : (a : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  field_simp

/-- Exponents of `ζ_N` may be reduced modulo `N`. -/
lemma zeta_pow_mod_field (N k : ℕ) :
    zeta N ^ k = zeta N ^ (k % N) := by
  have hdiv := Nat.div_add_mod k N
  conv_lhs => rw [← hdiv, pow_add, pow_mul, zeta_pow_self N, one_pow, one_mul]

lemma zeta_pow_add_fin {N : ℕ} (a b : Fin N) :
    zeta N ^ a.val * zeta N ^ b.val = zeta N ^ (a + b).val := by
  rw [← pow_add, zeta_pow_mod_field, Fin.val_add]

lemma zeta_pow_neg_fin {N : ℕ} [NeZero N] (a : Fin N) :
    zeta N ^ (-a).val * zeta N ^ a.val = 1 := by
  rw [zeta_pow_add_fin, neg_add_cancel, Fin.val_zero, pow_zero]

/-- For a prime `p`, the `p`th roots of unity sum to zero. -/
lemma sum_zeta_prime_eq_zero {p : ℕ} (hp : p.Prime) :
    ∑ r : Fin p, zeta p ^ r.val = 0 := by
  have hprim : IsPrimitiveRoot (zeta p) p := isPrimitiveRoot_zeta hp.pos
  have h1 : zeta p ≠ 1 := by
    intro h
    have := hprim.pow_eq_one_iff_dvd 1
    rw [pow_one] at this
    have hdvd : p ∣ 1 := this.mp h
    exact hp.ne_one (Nat.dvd_one.mp hdvd)
  have hgeom : (zeta p - 1) * ∑ r : Fin p, zeta p ^ r.val = zeta p ^ p - 1 := by
    rw [Fin.sum_univ_eq_sum_range (fun k => zeta p ^ k)]
    have := geom_sum_mul (zeta p) p
    rw [mul_comm] at this
    exact this
  rw [zeta_pow_self p, sub_self] at hgeom
  exact (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr h1)

lemma zeta3_sq_add_zeta3_add_one : zeta 3 ^ 2 + zeta 3 + 1 = 0 := by
  have h := sum_zeta_prime_eq_zero Nat.prime_three
  rw [Fin.sum_univ_three] at h
  simp only [Fin.val_zero, pow_zero, Fin.val_one, pow_one, Fin.val_two] at h
  linear_combination h

/-- An algebraic integer in `ℚ(ζ_N)` is a cyclotomic integer. -/
lemma isCyclotomicInt_of_mem {N : ℕ} (hN : 0 < N) {x : ℂ}
    (hint : IsIntegral ℤ x) (hmem : x ∈ Complex.cyclotomicIntermediateField N) :
    IsCyclotomicInt x :=
  isCyclotomicInt_iff.mpr ⟨hint, N, hN, hmem⟩

lemma isRootOfUnity_pm_zeta {N : ℕ} (hN : 0 < N) {ε : ℂ} (hε : ε = 1 ∨ ε = -1)
    (r : Fin N) : IsRootOfUnity (ε * zeta N ^ r.val) := by
  have hεr : IsRootOfUnity ε := by
    rcases hε with rfl | rfl
    · exact isRootOfUnity_one
    · exact isRootOfUnity_neg_one
  exact hεr.mul ((isRootOfUnity_zeta hN).pow r.val)

/-- A sum of two roots of unity has `numRoots` at most `2`; the next three lemmas are the
analogues for three, four and five roots of unity. -/
lemma numRoots_le_two_of_add {a b : ℂ} (ha : IsRootOfUnity a) (hb : IsRootOfUnity b) :
    numRoots (a + b) ≤ 2 :=
  numRoots_le_of_eq_sum ![a, b] (fun i => by fin_cases i <;> assumption)
    (by rw [Fin.sum_univ_two]; rfl)

lemma numRoots_le_three_of_add {a b c : ℂ}
    (ha : IsRootOfUnity a) (hb : IsRootOfUnity b) (hc : IsRootOfUnity c) :
    numRoots (a + b + c) ≤ 3 :=
  numRoots_le_of_eq_sum ![a, b, c] (fun i => by fin_cases i <;> assumption)
    (by rw [Fin.sum_univ_three]; simp [add_assoc])

lemma numRoots_le_four_of_add {a b c d : ℂ}
    (ha : IsRootOfUnity a) (hb : IsRootOfUnity b) (hc : IsRootOfUnity c) (hd : IsRootOfUnity d) :
    numRoots (a + b + c + d) ≤ 4 :=
  numRoots_le_of_eq_sum ![a, b, c, d] (fun i => by fin_cases i <;> assumption)
    (by rw [Fin.sum_univ_four]; simp [add_assoc])

lemma numRoots_le_five_of_add {a b c d e : ℂ}
    (ha : IsRootOfUnity a) (hb : IsRootOfUnity b) (hc : IsRootOfUnity c)
    (hd : IsRootOfUnity d) (he : IsRootOfUnity e) :
    numRoots (a + b + c + d + e) ≤ 5 :=
  numRoots_le_of_eq_sum ![a, b, c, d, e] (fun i => by fin_cases i <;> assumption)
    (by rw [Fin.sum_univ_five]; simp [add_assoc])

/-! ### Exact formulas for the normalized trace in `ℚ(ζ₇)` -/

/-- The normalized trace of an integer combination of 7th roots of unity:
`12 * normTrace (∑ r, b r * ζ₇ ^ r) = ∑ r, ∑ s, (b r - b s) ^ 2`. This is the identity
`6 ℳ(α) = ∑_{i < j} (a_i - a_j)²` from the proof of Lemma 7.0.1. -/
lemma normTrace_sum_zeta7 (b : Fin 7 → ℤ) :
    12 * normTrace (∑ r : Fin 7, (b r : ℂ) * zeta 7 ^ r.val) =
      ∑ r : Fin 7, ∑ s : Fin 7, ((b r - b s : ℤ) : ℝ) ^ 2 := by
  set β : ℂ := ∑ r : Fin 7, (b r : ℂ) * zeta 7 ^ r.val
  have hint : IsIntegral ℤ β :=
    IsIntegral.sum _ fun r _ =>
      (isIntegral_intCast (R := ℤ) (b r)).mul
        ((isRootOfUnity_zeta (N := 7) (by norm_num)).pow r.val).isIntegral
  have hmem : β ∈ Complex.cyclotomicIntermediateField 7 :=
    sum_mem fun r _ => mul_mem (intCast_mem_cyclotomic 7 _)
      (pow_mem zeta_mem_cyclotomicIntermediateField _)
  have hmem71 : β ∈ Complex.cyclotomicIntermediateField (7 * 1) := by simpa using hmem
  obtain ⟨α, hα, hβ, hnt⟩ :=
    exists_decomp_prime_coprime (p := 7) (M := 1) (by decide) Nat.one_pos (by decide) hint hmem71
  have hdiff : ∑ r : Fin 7, (α r - (b r : ℂ)) * zeta 7 ^ r.val = 0 := by
    have : ∑ r : Fin 7, (α r - (b r : ℂ)) * zeta 7 ^ r.val =
        (∑ r : Fin 7, α r * zeta 7 ^ r.val) - β := by
      simp only [β, sub_mul, Finset.sum_sub_distrib]
    rw [this, ← hβ, sub_self]
  have hconst := eq_of_sum_mul_zeta_prime_eq_zero (p := 7) (M := 1) (by decide) Nat.one_pos
    (by decide) (fun r => sub_mem (hα r).right (intCast_mem_cyclotomic 1 _)) hdiff
  have h12 : (2 : ℝ) * (((7 : ℕ) : ℝ) - 1) = 12 := by norm_num
  rw [h12] at hnt
  rw [hnt]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  have heq : α r - α s = ((b r - b s : ℤ) : ℂ) := by
    have h := hconst r s
    push_cast
    linear_combination h
  rw [heq, normTrace_int]

private lemma sum_zeta7_shift (b : Fin 7 → ℤ) (c : ℤ) :
    ∑ r : Fin 7, ((b r - c : ℤ) : ℂ) * zeta 7 ^ r.val =
      ∑ r : Fin 7, (b r : ℂ) * zeta 7 ^ r.val := by
  have h0 : ∑ r : Fin 7, (c : ℂ) * zeta 7 ^ r.val = 0 := by
    rw [← Finset.mul_sum, sum_zeta_prime_eq_zero (by decide), mul_zero]
  have : ∑ r : Fin 7, ((b r - c : ℤ) : ℂ) * zeta 7 ^ r.val =
      (∑ r : Fin 7, (b r : ℂ) * zeta 7 ^ r.val) - ∑ r : Fin 7, (c : ℂ) * zeta 7 ^ r.val := by
    simp only [Int.cast_sub, sub_mul, Finset.sum_sub_distrib]
  rw [this, h0, sub_zero]

private lemma sum_sq_sub_of_mem_012 (b : Fin 7 → ℤ) (hb : ∀ r, b r = 0 ∨ b r = 1 ∨ b r = 2) :
    (∑ r : Fin 7, ∑ s : Fin 7, (b r - b s) ^ 2 : ℤ) =
      2 * ((((Finset.univ.filter fun r => b r = 0).card *
              (Finset.univ.filter fun r => b r = 1).card +
            (Finset.univ.filter fun r => b r = 1).card *
              (Finset.univ.filter fun r => b r = 2).card +
            4 * (Finset.univ.filter fun r => b r = 0).card *
              (Finset.univ.filter fun r => b r = 2).card : ℕ) : ℤ)) := by
  set S0 := Finset.univ.filter fun r : Fin 7 => b r = 0
  set S1 := Finset.univ.filter fun r : Fin 7 => b r = 1
  set S2 := Finset.univ.filter fun r : Fin 7 => b r = 2
  have hpart : ∀ f : Fin 7 → ℤ,
      ∑ r : Fin 7, f r = ∑ r ∈ S0, f r + ∑ r ∈ S1, f r + ∑ r ∈ S2, f r := by
    intro f
    have hd01 : Disjoint S0 S1 := Finset.disjoint_filter.mpr fun _ _ h0 h1 => by omega
    have hd012 : Disjoint (S0 ∪ S1) S2 := Finset.disjoint_left.mpr fun r hr h2 => by
      simp only [S0, S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and] at hr h2
      omega
    have hun : (S0 ∪ S1) ∪ S2 = Finset.univ := by
      ext r
      simp only [S0, S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      rcases hb r with h | h | h <;> tauto
    rw [← hun, Finset.sum_union hd012, Finset.sum_union hd01]
  have hinner : ∀ x : ℤ,
      ∑ s : Fin 7, (x - b s) ^ 2 =
        (S0.card : ℤ) * (x - 0) ^ 2 + (S1.card : ℤ) * (x - 1) ^ 2 +
          (S2.card : ℤ) * (x - 2) ^ 2 := by
    intro x
    rw [hpart]
    have h0 : ∑ s ∈ S0, (x - b s) ^ 2 = (S0.card : ℤ) * (x - 0) ^ 2 := by
      rw [Finset.sum_congr rfl fun s hs => by
        rw [(Finset.mem_filter.mp hs).right], Finset.sum_const, nsmul_eq_mul]
    have h1 : ∑ s ∈ S1, (x - b s) ^ 2 = (S1.card : ℤ) * (x - 1) ^ 2 := by
      rw [Finset.sum_congr rfl fun s hs => by
        rw [(Finset.mem_filter.mp hs).right], Finset.sum_const, nsmul_eq_mul]
    have h2 : ∑ s ∈ S2, (x - b s) ^ 2 = (S2.card : ℤ) * (x - 2) ^ 2 := by
      rw [Finset.sum_congr rfl fun s hs => by
        rw [(Finset.mem_filter.mp hs).right], Finset.sum_const, nsmul_eq_mul]
    rw [h0, h1, h2]
  simp_rw [hinner]
  rw [hpart]
  have h0 : ∑ r ∈ S0, ((S0.card : ℤ) * (b r - 0) ^ 2 + (S1.card : ℤ) * (b r - 1) ^ 2 +
      (S2.card : ℤ) * (b r - 2) ^ 2) =
      (S0.card : ℤ) * ((S1.card : ℤ) + 4 * (S2.card : ℤ)) := by
    rw [Finset.sum_congr rfl fun r hr => by
      rw [(Finset.mem_filter.mp hr).right], Finset.sum_const, nsmul_eq_mul]
    ring
  have h1 : ∑ r ∈ S1, ((S0.card : ℤ) * (b r - 0) ^ 2 + (S1.card : ℤ) * (b r - 1) ^ 2 +
      (S2.card : ℤ) * (b r - 2) ^ 2) =
      (S1.card : ℤ) * ((S0.card : ℤ) + (S2.card : ℤ)) := by
    rw [Finset.sum_congr rfl fun r hr => by
      rw [(Finset.mem_filter.mp hr).right], Finset.sum_const, nsmul_eq_mul]
    ring
  have h2 : ∑ r ∈ S2, ((S0.card : ℤ) * (b r - 0) ^ 2 + (S1.card : ℤ) * (b r - 1) ^ 2 +
      (S2.card : ℤ) * (b r - 2) ^ 2) =
      (S2.card : ℤ) * (4 * (S0.card : ℤ) + (S1.card : ℤ)) := by
    rw [Finset.sum_congr rfl fun r hr => by
      rw [(Finset.mem_filter.mp hr).right], Finset.sum_const, nsmul_eq_mul]
    ring
  rw [h0, h1, h2]
  push_cast
  ring

private lemma bound_b_le_two (b : Fin 7 → ℤ) (hb0 : ∀ r, 0 ≤ b r)
    (hzero : ∃ r0 : Fin 7, b r0 = 0)
    (hsum : ∑ r : Fin 7, ∑ s : Fin 7, (b r - b s) ^ 2 ≤ 48) :
    ∀ r : Fin 7, b r = 0 ∨ b r = 1 ∨ b r = 2 := by
  intro r
  have hge := hb0 r
  suffices hle : b r ≤ 2 by omega
  by_contra hgt
  have h3 : 3 ≤ b r := by omega
  rcases hzero with ⟨r0, hr0⟩
  have hne : r ≠ r0 := fun h => by subst h; omega
  have h5 : ∀ x : ℤ, 5 ≤ x ^ 2 + (x - b r) ^ 2 := by
    intro x
    have hsq : 0 ≤ (2 * x - b r) ^ 2 := sq_nonneg _
    have h9 : 9 ≤ (b r) ^ 2 := by nlinarith
    have h2 : 9 ≤ 2 * (x ^ 2 + (x - b r) ^ 2) := by nlinarith
    omega
  set T : Finset (Fin 7) := Finset.univ \ {r0, r}
  have hTcard : T.card = 5 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_pair hne.symm]
  have hsplit : ∀ f : Fin 7 → ℤ,
      ∑ u : Fin 7, f u = f r0 + f r + ∑ u ∈ T, f u := by
    intro f
    have hsub : ({r0, r} : Finset (Fin 7)) ⊆ Finset.univ := Finset.subset_univ _
    have hdisj : Disjoint ({r0, r} : Finset (Fin 7)) T := Finset.disjoint_sdiff
    have hun : ({r0, r} : Finset (Fin 7)) ∪ T = Finset.univ := Finset.union_sdiff_of_subset hsub
    rw [← hun, Finset.sum_union hdisj, Finset.sum_pair hne.symm]
  have hrow_r0 : 9 + ∑ s ∈ T, (b s) ^ 2 ≤ ∑ s : Fin 7, (b r0 - b s) ^ 2 := by
    rw [hsplit]
    have h1 : (b r0 - b r0) ^ 2 = 0 := by ring
    have h2 : 9 ≤ (b r0 - b r) ^ 2 := by rw [hr0]; nlinarith
    have h3s : ∑ s ∈ T, (b r0 - b s) ^ 2 = ∑ s ∈ T, (b s) ^ 2 := by
      refine Finset.sum_congr rfl fun s _ => by rw [hr0]; ring
    linarith
  have hrow_r : 9 + ∑ s ∈ T, (b s - b r) ^ 2 ≤ ∑ s : Fin 7, (b r - b s) ^ 2 := by
    rw [hsplit]
    have h1 : 9 ≤ (b r - b r0) ^ 2 := by rw [hr0]; nlinarith
    have h2 : (b r - b r) ^ 2 = 0 := by ring
    have h3s : ∑ s ∈ T, (b r - b s) ^ 2 = ∑ s ∈ T, (b s - b r) ^ 2 := by
      refine Finset.sum_congr rfl fun s _ => by ring
    linarith
  have hrow_T : ∀ u ∈ T, (b u) ^ 2 + (b u - b r) ^ 2 ≤ ∑ s : Fin 7, (b u - b s) ^ 2 := by
    intro u _
    rw [hsplit]
    have hnn : 0 ≤ ∑ s ∈ T, (b u - b s) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h0u : (b u - b r0) ^ 2 = (b u) ^ 2 := by rw [hr0, sub_zero]
    linarith
  have htot : 18 + 2 * ∑ u ∈ T, ((b u) ^ 2 + (b u - b r) ^ 2) ≤
      ∑ u : Fin 7, ∑ s : Fin 7, (b u - b s) ^ 2 := by
    rw [hsplit]
    have hTsum : ∑ u ∈ T, ((b u) ^ 2 + (b u - b r) ^ 2) ≤
        ∑ u ∈ T, ∑ s : Fin 7, (b u - b s) ^ 2 := Finset.sum_le_sum hrow_T
    rw [Finset.sum_add_distrib] at hTsum ⊢
    linarith
  have hT5 : 25 ≤ ∑ u ∈ T, ((b u) ^ 2 + (b u - b r) ^ 2) := by
    calc (25 : ℤ) = ∑ _u ∈ T, (5 : ℤ) := by rw [Finset.sum_const, hTcard]; norm_num
      _ ≤ ∑ u ∈ T, ((b u) ^ 2 + (b u - b r) ^ 2) := Finset.sum_le_sum fun u _ => h5 (b u)
  omega

private lemma sum_fin7_eq_indicator (S : Finset (Fin 7)) :
    ∑ r : Fin 7, ((if r ∈ S then (1 : ℤ) else 0 : ℤ) : ℂ) * zeta 7 ^ r.val =
      ∑ r ∈ S, zeta 7 ^ r.val := by
  simp only [Int.cast_ite, Int.cast_one, Int.cast_zero, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_mem, Finset.univ_inter]

/-- The normalized trace of a sum of distinct 7th roots of unity:
`normTrace (∑ r ∈ S, ζ₇ ^ r) = |S| * (7 - |S|) / 6`. -/
lemma normTrace_indicator_fin7 (S : Finset (Fin 7)) :
    normTrace (∑ r ∈ S, zeta 7 ^ r.val) = (S.card * (7 - S.card) : ℝ) / 6 := by
  set b : Fin 7 → ℤ := fun r => if r ∈ S then 1 else 0
  have heq : ∑ r ∈ S, zeta 7 ^ r.val = ∑ r : Fin 7, (b r : ℂ) * zeta 7 ^ r.val :=
    (sum_fin7_eq_indicator S).symm
  rw [heq]
  have h12 := normTrace_sum_zeta7 b
  have hb012 : ∀ r, b r = 0 ∨ b r = 1 ∨ b r = 2 := fun r => by
    by_cases hr : r ∈ S <;> simp [b, hr]
  have hsq := sum_sq_sub_of_mem_012 b hb012
  have hS1 : (Finset.univ.filter fun r => b r = 1) = S := by
    ext r; simp only [b, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hr : r ∈ S <;> simp [hr]
  have hS0 : (Finset.univ.filter fun r => b r = 0) = Finset.univ \ S := by
    ext r; simp only [b, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
    by_cases hr : r ∈ S <;> simp [hr]
  have hS2 : (Finset.univ.filter fun r => b r = 2) = ∅ := by
    ext r; simp only [b, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
      iff_false]
    by_cases hr : r ∈ S <;> simp [hr]
  rw [hS0, hS1, hS2, Finset.card_empty, Finset.card_sdiff_of_subset (Finset.subset_univ S),
    Finset.card_univ, Fintype.card_fin] at hsq
  have hcast : (∑ r : Fin 7, ∑ s : Fin 7, ((b r - b s : ℤ) : ℝ) ^ 2) =
      ((∑ r : Fin 7, ∑ s : Fin 7, (b r - b s) ^ 2 : ℤ) : ℝ) := by push_cast; rfl
  rw [hcast, hsq] at h12
  have hle : S.card ≤ 7 := by
    simpa using Finset.card_le_univ S
  have hsub : ((7 - S.card : ℕ) : ℝ) = (7 : ℝ) - (S.card : ℝ) := by
    rw [Nat.cast_sub hle]; norm_num
  push_cast at h12
  rw [hsub] at h12
  linarith

/-- The normalized trace of a difference of two sums of distinct 7th roots of unity: with
`a = |T \ S|`, `c = |S \ T|` and `b = 7 - a - c`, it equals `(a * b + b * c + 4 * a * c) / 6`. -/
lemma normTrace_sub_indicators_fin7 (S T : Finset (Fin 7)) :
    normTrace ((∑ r ∈ S, zeta 7 ^ r.val) - ∑ r ∈ T, zeta 7 ^ r.val) =
      ((T \ S).card * (7 - (T \ S).card - (S \ T).card) +
       (7 - (T \ S).card - (S \ T).card) * (S \ T).card +
       4 * (T \ S).card * (S \ T).card : ℝ) / 6 := by
  set b : Fin 7 → ℤ := fun r =>
    1 + (if r ∈ S then 1 else 0) - (if r ∈ T then 1 else 0)
  have heq : (∑ r ∈ S, zeta 7 ^ r.val) - ∑ r ∈ T, zeta 7 ^ r.val =
      ∑ r : Fin 7, (b r : ℂ) * zeta 7 ^ r.val := by
    have hshift := sum_zeta7_shift b 1
    rw [← hshift]
    rw [← sum_fin7_eq_indicator S, ← sum_fin7_eq_indicator T, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    have : b r - 1 = (if r ∈ S then (1 : ℤ) else 0) - (if r ∈ T then 1 else 0) := by
      simp only [b]; ring
    rw [this]
    push_cast
    ring
  rw [heq]
  have h12 := normTrace_sum_zeta7 b
  have hb012 : ∀ r, b r = 0 ∨ b r = 1 ∨ b r = 2 := fun r => by
    by_cases hS : r ∈ S <;> by_cases hT : r ∈ T <;> simp [b, hS, hT]
  have hsq := sum_sq_sub_of_mem_012 b hb012
  have hS0 : (Finset.univ.filter fun r => b r = 0) = T \ S := by
    ext r; simp only [b, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
    by_cases hS : r ∈ S <;> by_cases hT : r ∈ T <;> simp [hS, hT]
  have hS2 : (Finset.univ.filter fun r => b r = 2) = S \ T := by
    ext r; simp only [b, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
    by_cases hS : r ∈ S <;> by_cases hT : r ∈ T <;> simp [hS, hT]
  have hS1card : (Finset.univ.filter fun r => b r = 1).card + (T \ S).card + (S \ T).card = 7 := by
    have hd01 : Disjoint (Finset.univ.filter fun r => b r = 1) (T \ S) := by
      rw [← hS0]; exact Finset.disjoint_filter.mpr fun _ _ h1 h0 => by omega
    have hd012 : Disjoint ((Finset.univ.filter fun r => b r = 1) ∪ (T \ S)) (S \ T) := by
      rw [← hS0, ← hS2]
      exact Finset.disjoint_left.mpr fun r hr h2 => by
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hr h2
        omega
    have hun : ((Finset.univ.filter fun r => b r = 1) ∪ (T \ S)) ∪ (S \ T) = Finset.univ := by
      rw [← hS0, ← hS2]
      ext r
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      rcases hb012 r with h | h | h <;> tauto
    calc (Finset.univ.filter fun r => b r = 1).card + (T \ S).card + (S \ T).card
        = (((Finset.univ.filter fun r => b r = 1) ∪ (T \ S)) ∪ (S \ T)).card := by
            rw [Finset.card_union_of_disjoint hd012, Finset.card_union_of_disjoint hd01]
      _ = 7 := by rw [hun, Finset.card_univ, Fintype.card_fin]
  have hA1 : ((Finset.univ.filter fun r => b r = 1).card : ℝ) =
      7 - ((T \ S).card : ℝ) - ((S \ T).card : ℝ) := by
    have hnat : ((Finset.univ.filter fun r => b r = 1).card : ℝ) +
        ((T \ S).card : ℝ) + ((S \ T).card : ℝ) = 7 := by exact_mod_cast hS1card
    linarith
  rw [hS0, hS2] at hsq
  have hcast : (∑ r : Fin 7, ∑ s : Fin 7, ((b r - b s : ℤ) : ℝ) ^ 2) =
      ((∑ r : Fin 7, ∑ s : Fin 7, (b r - b s) ^ 2 : ℤ) : ℝ) := by push_cast; rfl
  rw [hcast, hsq] at h12
  push_cast at h12
  rw [hA1] at h12
  linarith

/-- The normalized trace of a sum of two sums of distinct 7th roots of unity: with
`b = |S \ T| + |T \ S|`, `c = |S ∩ T|` and `a = 7 - b - c`, it equals
`(a * b + b * c + 4 * a * c) / 6`. -/
lemma normTrace_add_indicators_fin7 (S T : Finset (Fin 7)) :
    normTrace ((∑ r ∈ S, zeta 7 ^ r.val) + ∑ r ∈ T, zeta 7 ^ r.val) =
      ((7 - ((S \ T).card + (T \ S).card) - (S ∩ T).card : ℝ) *
          (((S \ T).card + (T \ S).card : ℕ) : ℝ) +
       (((S \ T).card + (T \ S).card : ℕ) : ℝ) * ((S ∩ T).card : ℝ) +
       4 * (7 - ((S \ T).card + (T \ S).card) - (S ∩ T).card : ℝ) * ((S ∩ T).card : ℝ)) / 6 := by
  set b : Fin 7 → ℤ := fun r =>
    (if r ∈ S then 1 else 0) + (if r ∈ T then 1 else 0)
  have heq : (∑ r ∈ S, zeta 7 ^ r.val) + ∑ r ∈ T, zeta 7 ^ r.val =
      ∑ r : Fin 7, (b r : ℂ) * zeta 7 ^ r.val := by
    rw [← sum_fin7_eq_indicator S, ← sum_fin7_eq_indicator T, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => by simp only [b]; push_cast; ring
  rw [heq]
  have h12 := normTrace_sum_zeta7 b
  have hb012 : ∀ r, b r = 0 ∨ b r = 1 ∨ b r = 2 := fun r => by
    by_cases hS : r ∈ S <;> by_cases hT : r ∈ T <;> simp [b, hS, hT]
  have hsq := sum_sq_sub_of_mem_012 b hb012
  have hS2 : (Finset.univ.filter fun r => b r = 2) = S ∩ T := by
    ext r; simp only [b, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter]
    by_cases hS : r ∈ S <;> by_cases hT : r ∈ T <;> simp [hS, hT]
  have hS1 : (Finset.univ.filter fun r => b r = 1) = (S \ T) ∪ (T \ S) := by
    ext r; simp only [b, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_sdiff]
    by_cases hS : r ∈ S <;> by_cases hT : r ∈ T <;> simp [hS, hT]
  have hdisjST : Disjoint (S \ T) (T \ S) :=
    Finset.disjoint_left.mpr fun _ hr1 hr2 =>
      (Finset.mem_sdiff.mp hr2).right (Finset.mem_sdiff.mp hr1).left
  have hS1card : (Finset.univ.filter fun r => b r = 1).card = (S \ T).card + (T \ S).card := by
    rw [hS1, Finset.card_union_of_disjoint hdisjST]
  have hS0card : (Finset.univ.filter fun r => b r = 0).card +
      (Finset.univ.filter fun r => b r = 1).card + (S ∩ T).card = 7 := by
    have hd01 : Disjoint (Finset.univ.filter fun r => b r = 0)
        (Finset.univ.filter fun r => b r = 1) :=
      Finset.disjoint_filter.mpr fun _ _ h0 h1 => by omega
    have hd012 : Disjoint ((Finset.univ.filter fun r => b r = 0) ∪
        (Finset.univ.filter fun r => b r = 1)) (S ∩ T) := by
      rw [← hS2]
      exact Finset.disjoint_left.mpr fun r hr h2 => by
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hr h2
        omega
    have hun : ((Finset.univ.filter fun r => b r = 0) ∪
        (Finset.univ.filter fun r => b r = 1)) ∪ (S ∩ T) = Finset.univ := by
      rw [← hS2]
      ext r
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      rcases hb012 r with h | h | h <;> tauto
    calc (Finset.univ.filter fun r => b r = 0).card +
          (Finset.univ.filter fun r => b r = 1).card + (S ∩ T).card
        = (((Finset.univ.filter fun r => b r = 0) ∪
            (Finset.univ.filter fun r => b r = 1)) ∪ (S ∩ T)).card := by
            rw [Finset.card_union_of_disjoint hd012, Finset.card_union_of_disjoint hd01]
      _ = 7 := by rw [hun, Finset.card_univ, Fintype.card_fin]
  have hA0 : ((Finset.univ.filter fun r => b r = 0).card : ℝ) =
      7 - ((S \ T).card + (T \ S).card : ℝ) - ((S ∩ T).card : ℝ) := by
    rw [hS1card] at hS0card
    have hnat : ((Finset.univ.filter fun r => b r = 0).card : ℝ) +
        (((S \ T).card + (T \ S).card : ℕ) : ℝ) + ((S ∩ T).card : ℝ) = 7 := by
      exact_mod_cast hS0card
    push_cast at hnat
    linarith
  rw [hS1card, hS2] at hsq
  have hcast : (∑ r : Fin 7, ∑ s : Fin 7, ((b r - b s : ℤ) : ℝ) ^ 2) =
      ((∑ r : Fin 7, ∑ s : Fin 7, (b r - b s) ^ 2 : ℤ) : ℝ) := by push_cast; rfl
  rw [hcast, hsq] at h12
  push_cast at h12 ⊢
  rw [hA0] at h12
  linarith

/-! ### Lemma 7.0.1: integers of `ℚ(ζ₇)` with `normTrace α ≤ 4` -/

private lemma partition7_cases (a0 a1 a2 : ℕ) (hsum : a0 + a1 + a2 = 7) (h0 : 1 ≤ a0)
    (hle : a0 * a1 + a1 * a2 + 4 * a0 * a2 ≤ 24) :
    (a0 = 7 ∧ a1 = 0 ∧ a2 = 0) ∨
    (a0 = 6 ∧ a1 = 1 ∧ a2 = 0) ∨
    (a0 = 1 ∧ a1 = 6 ∧ a2 = 0) ∨
    (a0 = 5 ∧ a1 = 2 ∧ a2 = 0) ∨
    (a0 = 2 ∧ a1 = 5 ∧ a2 = 0) ∨
    (a0 = 1 ∧ a1 = 5 ∧ a2 = 1) ∨
    (a0 = 4 ∧ a1 = 3 ∧ a2 = 0) ∨
    (a0 = 3 ∧ a1 = 4 ∧ a2 = 0) ∨
    (a0 = 2 ∧ a1 = 4 ∧ a2 = 1) ∨
    (a0 = 1 ∧ a1 = 4 ∧ a2 = 2) ∨
    (a0 = 6 ∧ a1 = 0 ∧ a2 = 1) ∨
    (a0 = 1 ∧ a1 = 0 ∧ a2 = 6) ∨
    (a0 = 3 ∧ a1 = 3 ∧ a2 = 1) ∨
    (a0 = 1 ∧ a1 = 3 ∧ a2 = 3) := by
  have ha2 : a2 = 0 ∨ a2 = 1 ∨ a2 = 2 ∨ a2 = 3 ∨ a2 = 4 ∨ a2 = 5 ∨ a2 = 6 := by omega
  rcases ha2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have ha0 : a0 = 1 ∨ a0 = 2 ∨ a0 = 3 ∨ a0 = 4 ∨ a0 = 5 ∨ a0 = 6 ∨ a0 = 7 := by omega
    rcases ha0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have : a1 = 6 := by omega
      subst this; decide
    · have : a1 = 5 := by omega
      subst this; decide
    · have : a1 = 4 := by omega
      subst this; decide
    · have : a1 = 3 := by omega
      subst this; decide
    · have : a1 = 2 := by omega
      subst this; decide
    · have : a1 = 1 := by omega
      subst this; decide
    · have : a1 = 0 := by omega
      subst this; decide
  · have ha0 : a0 = 1 ∨ a0 = 2 ∨ a0 = 3 ∨ a0 = 4 ∨ a0 = 5 ∨ a0 = 6 := by omega
    rcases ha0 with rfl | rfl | rfl | rfl | rfl | rfl
    · have : a1 = 5 := by omega
      subst this; decide
    · have : a1 = 4 := by omega
      subst this; decide
    · have : a1 = 3 := by omega
      subst this; decide
    · have : a1 = 2 := by omega
      subst this; norm_num at hle
    · have : a1 = 1 := by omega
      subst this; norm_num at hle
    · have : a1 = 0 := by omega
      subst this; decide
  · have ha0 : a0 = 1 ∨ 2 ≤ a0 := by omega
    rcases ha0 with rfl | h2
    · have : a1 = 4 := by omega
      subst this; decide
    · nlinarith
  · have ha0 : a0 = 1 ∨ 2 ≤ a0 := by omega
    rcases ha0 with rfl | h2
    · have : a1 = 3 := by omega
      subst this; decide
    · nlinarith
  · have ha0 : a0 = 1 ∨ 2 ≤ a0 := by omega
    rcases ha0 with rfl | h2
    · have : a1 = 2 := by omega
      subst this; norm_num at hle
    · nlinarith
  · have ha0 : a0 = 1 ∨ 2 ≤ a0 := by omega
    rcases ha0 with rfl | h2
    · have : a1 = 1 := by omega
      subst this; norm_num at hle
    · nlinarith
  · have : a0 = 1 ∧ a1 = 0 := by omega
    rcases this with ⟨rfl, rfl⟩; decide

private lemma sum_zeta7_012_eq (b : Fin 7 → ℤ) (hb : ∀ r, b r = 0 ∨ b r = 1 ∨ b r = 2) :
    let S1 := Finset.univ.filter fun r : Fin 7 => b r = 1
    let S2 := Finset.univ.filter fun r : Fin 7 => b r = 2
    ∑ r : Fin 7, (b r : ℂ) * zeta 7 ^ r.val =
      (∑ r ∈ S1, zeta 7 ^ r.val) + 2 * ∑ r ∈ S2, zeta 7 ^ r.val := by
  set S0 := Finset.univ.filter fun r : Fin 7 => b r = 0
  set S1 := Finset.univ.filter fun r : Fin 7 => b r = 1
  set S2 := Finset.univ.filter fun r : Fin 7 => b r = 2
  have hd01 : Disjoint S0 S1 := Finset.disjoint_filter.mpr fun _ _ h0 h1 => by omega
  have hd012 : Disjoint (S0 ∪ S1) S2 := Finset.disjoint_left.mpr fun r hr h2 => by
    simp only [S0, S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hr h2
    omega
  have hun : (S0 ∪ S1) ∪ S2 = Finset.univ := by
    ext r
    simp only [S0, S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rcases hb r with h | h | h <;> tauto
  rw [← hun, Finset.sum_union hd012, Finset.sum_union hd01]
  have h0 : ∑ r ∈ S0, (b r : ℂ) * zeta 7 ^ r.val = 0 :=
    Finset.sum_eq_zero fun r hr => by rw [(Finset.mem_filter.mp hr).right]; simp
  have h1 : ∑ r ∈ S1, (b r : ℂ) * zeta 7 ^ r.val = ∑ r ∈ S1, zeta 7 ^ r.val :=
    Finset.sum_congr rfl fun r hr => by rw [(Finset.mem_filter.mp hr).right]; simp
  have h2 : ∑ r ∈ S2, (b r : ℂ) * zeta 7 ^ r.val = 2 * ∑ r ∈ S2, zeta 7 ^ r.val := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun r hr => by rw [(Finset.mem_filter.mp hr).right]; simp
  rw [h0, h1, h2, zero_add]

private lemma sum_zeta7_012_shift1 (b : Fin 7 → ℤ) (hb : ∀ r, b r = 0 ∨ b r = 1 ∨ b r = 2) :
    let S0 := Finset.univ.filter fun r : Fin 7 => b r = 0
    let S2 := Finset.univ.filter fun r : Fin 7 => b r = 2
    ∑ r : Fin 7, (b r : ℂ) * zeta 7 ^ r.val =
      (∑ r ∈ S2, zeta 7 ^ r.val) - ∑ r ∈ S0, zeta 7 ^ r.val := by
  rw [← sum_zeta7_shift b 1]
  set S0 := Finset.univ.filter fun r : Fin 7 => b r = 0
  set S1 := Finset.univ.filter fun r : Fin 7 => b r = 1
  set S2 := Finset.univ.filter fun r : Fin 7 => b r = 2
  have hd01 : Disjoint S0 S1 := Finset.disjoint_filter.mpr fun _ _ h0 h1 => by omega
  have hd012 : Disjoint (S0 ∪ S1) S2 := Finset.disjoint_left.mpr fun r hr h2 => by
    simp only [S0, S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hr h2
    omega
  have hun : (S0 ∪ S1) ∪ S2 = Finset.univ := by
    ext r
    simp only [S0, S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rcases hb r with h | h | h <;> tauto
  rw [← hun, Finset.sum_union hd012, Finset.sum_union hd01]
  have h0 : ∑ r ∈ S0, ((b r - 1 : ℤ) : ℂ) * zeta 7 ^ r.val = -∑ r ∈ S0, zeta 7 ^ r.val := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun r hr => by rw [(Finset.mem_filter.mp hr).right]; simp
  have h1 : ∑ r ∈ S1, ((b r - 1 : ℤ) : ℂ) * zeta 7 ^ r.val = 0 :=
    Finset.sum_eq_zero fun r hr => by rw [(Finset.mem_filter.mp hr).right]; simp
  have h2 : ∑ r ∈ S2, ((b r - 1 : ℤ) : ℂ) * zeta 7 ^ r.val = ∑ r ∈ S2, zeta 7 ^ r.val :=
    Finset.sum_congr rfl fun r hr => by rw [(Finset.mem_filter.mp hr).right]; simp
  rw [h0, h1, h2]
  ring

private lemma sum_zeta7_012_shift2 (b : Fin 7 → ℤ) (hb : ∀ r, b r = 0 ∨ b r = 1 ∨ b r = 2) :
    let S0 := Finset.univ.filter fun r : Fin 7 => b r = 0
    let S1 := Finset.univ.filter fun r : Fin 7 => b r = 1
    ∑ r : Fin 7, (b r : ℂ) * zeta 7 ^ r.val =
      -(2 * ∑ r ∈ S0, zeta 7 ^ r.val) - ∑ r ∈ S1, zeta 7 ^ r.val := by
  rw [← sum_zeta7_shift b 2]
  set S0 := Finset.univ.filter fun r : Fin 7 => b r = 0
  set S1 := Finset.univ.filter fun r : Fin 7 => b r = 1
  set S2 := Finset.univ.filter fun r : Fin 7 => b r = 2
  have hd01 : Disjoint S0 S1 := Finset.disjoint_filter.mpr fun _ _ h0 h1 => by omega
  have hd012 : Disjoint (S0 ∪ S1) S2 := Finset.disjoint_left.mpr fun r hr h2 => by
    simp only [S0, S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hr h2
    omega
  have hun : (S0 ∪ S1) ∪ S2 = Finset.univ := by
    ext r
    simp only [S0, S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rcases hb r with h | h | h <;> tauto
  rw [← hun, Finset.sum_union hd012, Finset.sum_union hd01]
  have h0 : ∑ r ∈ S0, ((b r - 2 : ℤ) : ℂ) * zeta 7 ^ r.val =
      -(2 * ∑ r ∈ S0, zeta 7 ^ r.val) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun r hr => by rw [(Finset.mem_filter.mp hr).right]; push_cast; ring
  have h1 : ∑ r ∈ S1, ((b r - 2 : ℤ) : ℂ) * zeta 7 ^ r.val = -∑ r ∈ S1, zeta 7 ^ r.val := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun r hr => by rw [(Finset.mem_filter.mp hr).right]; simp
  have h2 : ∑ r ∈ S2, ((b r - 2 : ℤ) : ℂ) * zeta 7 ^ r.val = 0 :=
    Finset.sum_eq_zero fun r hr => by rw [(Finset.mem_filter.mp hr).right]; simp
  rw [h0, h1, h2]
  ring

private lemma field7_exists_012_partition {α : ℂ} (hint : IsIntegral ℤ α)
    (hmem : α ∈ Complex.cyclotomicIntermediateField 7) (hM : normTrace α ≤ 4) :
    ∃ b : Fin 7 → ℤ,
      (∀ r, b r = 0 ∨ b r = 1 ∨ b r = 2) ∧
      α = ∑ r : Fin 7, (b r : ℂ) * zeta 7 ^ r.val ∧
      let S0 := Finset.univ.filter fun r : Fin 7 => b r = 0
      let S1 := Finset.univ.filter fun r : Fin 7 => b r = 1
      let S2 := Finset.univ.filter fun r : Fin 7 => b r = 2
      S0.card + S1.card + S2.card = 7 ∧ 1 ≤ S0.card ∧
      S0.card * S1.card + S1.card * S2.card + 4 * S0.card * S2.card ≤ 24 ∧
      6 * normTrace α =
        ((S0.card * S1.card + S1.card * S2.card + 4 * S0.card * S2.card : ℕ) : ℝ) := by
  have hmem71 : α ∈ Complex.cyclotomicIntermediateField (7 * 1) := by simpa using hmem
  obtain ⟨c, hc, hα_eq, _⟩ :=
    exists_decomp_prime_coprime (p := 7) (M := 1) (by decide) Nat.one_pos (by decide) hint hmem71
  have hintc : ∀ r : Fin 7, ∃ a : ℤ, c r = (a : ℂ) := fun r =>
    exists_int_of_mem_cyclotomic_one (hc r).left (hc r).right
  choose a ha using hintc
  set m : ℤ := Finset.univ.inf' Finset.univ_nonempty a
  set b : Fin 7 → ℤ := fun r => a r - m
  have hb0 : ∀ r : Fin 7, 0 ≤ b r := fun r =>
    sub_nonneg.mpr (Finset.inf'_le a (Finset.mem_univ r))
  have hzero : ∃ r0 : Fin 7, b r0 = 0 := by
    obtain ⟨r0, _, hr0⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty a
    exact ⟨r0, by simp [b, m, hr0]⟩
  have hαb : α = ∑ r : Fin 7, (b r : ℂ) * zeta 7 ^ r.val := by
    rw [hα_eq, sum_zeta7_shift a m]
    exact Finset.sum_congr rfl fun r _ => by rw [ha r]
  have hnt := normTrace_sum_zeta7 b
  rw [← hαb] at hnt
  have hcast : (∑ r : Fin 7, ∑ s : Fin 7, ((b r - b s : ℤ) : ℝ) ^ 2) =
      ((∑ r : Fin 7, ∑ s : Fin 7, (b r - b s) ^ 2 : ℤ) : ℝ) := by push_cast; rfl
  rw [hcast] at hnt
  have hsum48 : (∑ r : Fin 7, ∑ s : Fin 7, (b r - b s) ^ 2 : ℤ) ≤ 48 := by
    have : ((∑ r : Fin 7, ∑ s : Fin 7, (b r - b s) ^ 2 : ℤ) : ℝ) ≤ 48 := by linarith
    exact_mod_cast this
  have hb012 : ∀ r : Fin 7, b r = 0 ∨ b r = 1 ∨ b r = 2 := bound_b_le_two b hb0 hzero hsum48
  set S0 := Finset.univ.filter fun r : Fin 7 => b r = 0
  set S1 := Finset.univ.filter fun r : Fin 7 => b r = 1
  set S2 := Finset.univ.filter fun r : Fin 7 => b r = 2
  have hsq : (∑ r : Fin 7, ∑ s : Fin 7, (b r - b s) ^ 2 : ℤ) =
      2 * ((S0.card * S1.card + S1.card * S2.card + 4 * S0.card * S2.card : ℕ) : ℤ) :=
    sum_sq_sub_of_mem_012 b hb012
  rw [hsq] at hnt hsum48
  have hS0pos : 1 ≤ S0.card := by
    rcases hzero with ⟨r0, hr0⟩
    exact Finset.card_pos.mpr ⟨r0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr0⟩⟩
  have hpart7 : S0.card + S1.card + S2.card = 7 := by
    have hd01 : Disjoint S0 S1 := Finset.disjoint_filter.mpr fun _ _ h0 h1 => by omega
    have hd012 : Disjoint (S0 ∪ S1) S2 := Finset.disjoint_left.mpr fun r hr h2 => by
      simp only [S0, S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and] at hr h2
      omega
    have hun : (S0 ∪ S1) ∪ S2 = Finset.univ := by
      ext r
      simp only [S0, S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      rcases hb012 r with h | h | h <;> tauto
    calc S0.card + S1.card + S2.card
        = ((S0 ∪ S1) ∪ S2).card := by
            rw [Finset.card_union_of_disjoint hd012, Finset.card_union_of_disjoint hd01]
      _ = 7 := by rw [hun, Finset.card_univ, Fintype.card_fin]
  have h24 : S0.card * S1.card + S1.card * S2.card + 4 * S0.card * S2.card ≤ 24 := by omega
  have hnt6 : 6 * normTrace α =
      ((S0.card * S1.card + S1.card * S2.card + 4 * S0.card * S2.card : ℕ) : ℝ) := by
    push_cast at hnt ⊢; linarith
  exact ⟨b, hb012, hαb, hpart7, hS0pos, h24, hnt6⟩

private lemma field7_shift_card2 {S : Finset (Fin 7)} (hS : S.card = 2) :
    ∃ r i : Fin 7, i ≠ 0 ∧
      zeta 7 ^ r.val * ∑ t ∈ S, zeta 7 ^ t.val = 1 + zeta 7 ^ i.val := by
  obtain ⟨x, y, hxy, hS⟩ := Finset.card_eq_two.mp hS
  refine ⟨-x, y - x, sub_ne_zero.mpr hxy.symm, ?_⟩
  rw [hS, Finset.sum_pair hxy, mul_add, zeta_pow_neg_fin, zeta_pow_add_fin, neg_add_eq_sub]

private lemma field7_shift_card3 {S : Finset (Fin 7)} (hS : S.card = 3) :
    ∃ r i j : Fin 7, i ≠ 0 ∧ j ≠ 0 ∧ i ≠ j ∧
      zeta 7 ^ r.val * ∑ t ∈ S, zeta 7 ^ t.val = 1 + zeta 7 ^ i.val + zeta 7 ^ j.val := by
  obtain ⟨x, y, z, hxy, hxz, hyz, hS⟩ := Finset.card_eq_three.mp hS
  refine ⟨-x, y - x, z - x, sub_ne_zero.mpr hxy.symm, sub_ne_zero.mpr hxz.symm,
    fun h => hyz (sub_left_injective h), ?_⟩
  have hsum3 : ∑ t ∈ S, zeta 7 ^ t.val = zeta 7 ^ x.val + zeta 7 ^ y.val + zeta 7 ^ z.val := by
    rw [hS, Finset.sum_insert (by simp [hxy, hxz]), Finset.sum_pair hyz]; ring
  rw [hsum3]
  calc zeta 7 ^ (-x).val * (zeta 7 ^ x.val + zeta 7 ^ y.val + zeta 7 ^ z.val)
      = zeta 7 ^ (-x).val * zeta 7 ^ x.val + zeta 7 ^ (-x).val * zeta 7 ^ y.val +
        zeta 7 ^ (-x).val * zeta 7 ^ z.val := by ring
    _ = 1 + zeta 7 ^ (y - x).val + zeta 7 ^ (z - x).val := by
        rw [zeta_pow_neg_fin, zeta_pow_add_fin, zeta_pow_add_fin, neg_add_eq_sub, neg_add_eq_sub]

private lemma field7_shift_card2_sub_card1 {S T : Finset (Fin 7)} (hdisj : Disjoint S T)
    (hS : S.card = 2) (hT : T.card = 1) :
    ∃ r i j : Fin 7, i ≠ 0 ∧ j ≠ 0 ∧ i ≠ j ∧
      zeta 7 ^ r.val * ((∑ t ∈ S, zeta 7 ^ t.val) - ∑ t ∈ T, zeta 7 ^ t.val) =
        1 + zeta 7 ^ i.val - zeta 7 ^ j.val := by
  obtain ⟨x, y, hxy, hS⟩ := Finset.card_eq_two.mp hS
  obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hT
  have hxz : x ≠ z := fun h => Finset.disjoint_left.mp hdisj
    (hS ▸ Finset.mem_insert_self x _) (hz ▸ h ▸ Finset.mem_singleton_self _)
  have hyz : y ≠ z := fun h => Finset.disjoint_left.mp hdisj
    (hS ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
    (hz ▸ h ▸ Finset.mem_singleton_self _)
  refine ⟨-x, y - x, z - x, sub_ne_zero.mpr hxy.symm, sub_ne_zero.mpr hxz.symm,
    fun h => hyz (sub_left_injective h), ?_⟩
  rw [hS, hz, Finset.sum_pair hxy, Finset.sum_singleton]
  calc zeta 7 ^ (-x).val * (zeta 7 ^ x.val + zeta 7 ^ y.val - zeta 7 ^ z.val)
      = zeta 7 ^ (-x).val * zeta 7 ^ x.val + zeta 7 ^ (-x).val * zeta 7 ^ y.val -
        zeta 7 ^ (-x).val * zeta 7 ^ z.val := by ring
    _ = 1 + zeta 7 ^ (y - x).val - zeta 7 ^ (z - x).val := by
        rw [zeta_pow_neg_fin, zeta_pow_add_fin, zeta_pow_add_fin, neg_add_eq_sub, neg_add_eq_sub]

private lemma field7_shift_card3_sub_card1 {S T : Finset (Fin 7)} (hdisj : Disjoint S T)
    (hS : S.card = 3) (hT : T.card = 1) :
    ∃ r i j k : Fin 7, i ≠ 0 ∧ j ≠ 0 ∧ k ≠ 0 ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      zeta 7 ^ r.val * ((∑ t ∈ S, zeta 7 ^ t.val) - ∑ t ∈ T, zeta 7 ^ t.val) =
        zeta 7 ^ i.val + zeta 7 ^ j.val + zeta 7 ^ k.val - 1 := by
  obtain ⟨x, y, z, hxy, hxz, hyz, hS⟩ := Finset.card_eq_three.mp hS
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hT
  have hxw : x ≠ w := fun h => Finset.disjoint_left.mp hdisj
    (hS ▸ Finset.mem_insert_self x _) (hw ▸ h ▸ Finset.mem_singleton_self _)
  have hyw : y ≠ w := fun h => Finset.disjoint_left.mp hdisj
    (hS ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self y _))
    (hw ▸ h ▸ Finset.mem_singleton_self _)
  have hzw : z ≠ w := fun h => Finset.disjoint_left.mp hdisj
    (hS ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self z)))
    (hw ▸ h ▸ Finset.mem_singleton_self _)
  refine ⟨-w, x - w, y - w, z - w, sub_ne_zero.mpr hxw, sub_ne_zero.mpr hyw, sub_ne_zero.mpr hzw,
    fun h => hxy (sub_left_injective h), fun h => hxz (sub_left_injective h),
    fun h => hyz (sub_left_injective h), ?_⟩
  have hsum3 : ∑ t ∈ S, zeta 7 ^ t.val = zeta 7 ^ x.val + zeta 7 ^ y.val + zeta 7 ^ z.val := by
    rw [hS, Finset.sum_insert (by simp [hxy, hxz]), Finset.sum_pair hyz]; ring
  rw [hsum3, hw, Finset.sum_singleton]
  calc zeta 7 ^ (-w).val * (zeta 7 ^ x.val + zeta 7 ^ y.val + zeta 7 ^ z.val - zeta 7 ^ w.val)
      = zeta 7 ^ (-w).val * zeta 7 ^ x.val + zeta 7 ^ (-w).val * zeta 7 ^ y.val +
        zeta 7 ^ (-w).val * zeta 7 ^ z.val - zeta 7 ^ (-w).val * zeta 7 ^ w.val := by ring
    _ = zeta 7 ^ (x - w).val + zeta 7 ^ (y - w).val + zeta 7 ^ (z - w).val - 1 := by
        rw [zeta_pow_neg_fin, zeta_pow_add_fin, zeta_pow_add_fin, zeta_pow_add_fin,
          neg_add_eq_sub, neg_add_eq_sub, neg_add_eq_sub]

/-- **Lemma 7.0.1.** Let `α` be an algebraic integer of `ℚ(ζ₇)` with `normTrace α ≤ 4`. Then,
up to sign and multiplication by a 7th root of unity, `α` is one of:
`0` (normalized trace `0`); `1` (`1`); `1 + ζ₇ ^ i` (`5 / 3`); `1 - ζ₇ ^ i` (`7 / 3`);
`1 + ζ₇ ^ i + ζ₇ ^ j` (`2`); `1 + ζ₇ ^ i - ζ₇ ^ j` (`10 / 3`); `2` (`4`);
`ζ₇ ^ i + ζ₇ ^ j + ζ₇ ^ k - 1` (`4`), where `i`, `j`, `k` are distinct and nonzero. -/
theorem field7_classification_of_normTrace_le_four {α : ℂ} (hint : IsIntegral ℤ α)
    (hmem : α ∈ Complex.cyclotomicIntermediateField 7) (hM : normTrace α ≤ 4) :
    ∃ (ε : ℂ) (r : Fin 7), (ε = 1 ∨ ε = -1) ∧
      let β := ε * zeta 7 ^ r.val * α
      ((β = 0 ∧ normTrace α = 0) ∨
       (β = 1 ∧ normTrace α = 1) ∨
       (∃ i : Fin 7, i ≠ 0 ∧ β = 1 + zeta 7 ^ i.val ∧ normTrace α = 5 / 3) ∨
       (∃ i : Fin 7, i ≠ 0 ∧ β = 1 - zeta 7 ^ i.val ∧ normTrace α = 7 / 3) ∨
       (∃ i j : Fin 7, i ≠ 0 ∧ j ≠ 0 ∧ i ≠ j ∧
          β = 1 + zeta 7 ^ i.val + zeta 7 ^ j.val ∧ normTrace α = 2) ∨
       (∃ i j : Fin 7, i ≠ 0 ∧ j ≠ 0 ∧ i ≠ j ∧
          β = 1 + zeta 7 ^ i.val - zeta 7 ^ j.val ∧ normTrace α = 10 / 3) ∨
       (β = 2 ∧ normTrace α = 4) ∨
       (∃ i j k : Fin 7, i ≠ 0 ∧ j ≠ 0 ∧ k ≠ 0 ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
          β = zeta 7 ^ i.val + zeta 7 ^ j.val + zeta 7 ^ k.val - 1 ∧ normTrace α = 4)) := by
  obtain ⟨b, hb012, hαb, hpart7, hS0pos, h24, hnt6⟩ :=
    field7_exists_012_partition hint hmem hM
  set S0 := Finset.univ.filter fun r : Fin 7 => b r = 0
  set S1 := Finset.univ.filter fun r : Fin 7 => b r = 1
  set S2 := Finset.univ.filter fun r : Fin 7 => b r = 2
  have hd02 : Disjoint S0 S2 := Finset.disjoint_filter.mpr fun _ _ h0 h2 => by omega
  have hα012 : α = (∑ r ∈ S1, zeta 7 ^ r.val) + 2 * ∑ r ∈ S2, zeta 7 ^ r.val := by
    rw [hαb]; exact sum_zeta7_012_eq b hb012
  have hαs1 : α = (∑ r ∈ S2, zeta 7 ^ r.val) - ∑ r ∈ S0, zeta 7 ^ r.val := by
    rw [hαb]; exact sum_zeta7_012_shift1 b hb012
  have hαs2 : α = -(2 * ∑ r ∈ S0, zeta 7 ^ r.val) - ∑ r ∈ S1, zeta 7 ^ r.val := by
    rw [hαb]; exact sum_zeta7_012_shift2 b hb012
  rcases partition7_cases S0.card S1.card S2.card hpart7 hS0pos h24 with
    ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ |
    ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ |
    ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
  · refine ⟨1, 0, Or.inl rfl, Or.inl ⟨?_, by rw [h0, h1, h2] at hnt6; norm_num at hnt6; linarith⟩⟩
    rw [Fin.val_zero, pow_zero, mul_one, one_mul, hα012,
      Finset.card_eq_zero.mp h1, Finset.card_eq_zero.mp h2]; simp
  · obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h1
    refine ⟨1, -x, Or.inl rfl, Or.inr (Or.inl
      ⟨?_, by rw [h0, h1, h2] at hnt6; norm_num at hnt6; linarith⟩)⟩
    rw [one_mul, hα012, hx, Finset.card_eq_zero.mp h2, Finset.sum_singleton, Finset.sum_empty,
      mul_zero, add_zero, zeta_pow_neg_fin]
  · obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h0
    refine ⟨-1, -x, Or.inr rfl, Or.inr (Or.inl
      ⟨?_, by rw [h0, h1, h2] at hnt6; norm_num at hnt6; linarith⟩)⟩
    rw [hαs1, hx, Finset.card_eq_zero.mp h2, Finset.sum_empty, Finset.sum_singleton, zero_sub]
    linear_combination zeta_pow_neg_fin x
  · obtain ⟨r, i, hi, hreq⟩ := field7_shift_card2 h1
    refine ⟨1, r, Or.inl rfl, Or.inr (Or.inr (Or.inl
      ⟨i, hi, ?_, by rw [h0, h1, h2] at hnt6; norm_num at hnt6; linarith⟩))⟩
    rw [one_mul, hα012, Finset.card_eq_zero.mp h2, Finset.sum_empty, mul_zero, add_zero, hreq]
  · obtain ⟨r, i, hi, hreq⟩ := field7_shift_card2 h0
    refine ⟨-1, r, Or.inr rfl, Or.inr (Or.inr (Or.inl
      ⟨i, hi, ?_, by rw [h0, h1, h2] at hnt6; norm_num at hnt6; linarith⟩))⟩
    rw [hαs1, Finset.card_eq_zero.mp h2, Finset.sum_empty, zero_sub]
    linear_combination hreq
  · obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h0
    obtain ⟨y, hy⟩ := Finset.card_eq_one.mp h2
    have hxy : x ≠ y := fun h => Finset.disjoint_left.mp hd02
      (hx ▸ h ▸ Finset.mem_singleton_self _) (hy ▸ Finset.mem_singleton_self _)
    refine ⟨1, -y, Or.inl rfl, Or.inr (Or.inr (Or.inr (Or.inl
      ⟨x - y, sub_ne_zero.mpr hxy, ?_, by rw [h0, h1, h2] at hnt6; norm_num at hnt6; linarith⟩)))⟩
    rw [one_mul, hαs1, hx, hy, Finset.sum_singleton, Finset.sum_singleton, mul_sub,
      zeta_pow_neg_fin, zeta_pow_add_fin, neg_add_eq_sub]
  · obtain ⟨r, i, j, hi, hj, hij, hreq⟩ := field7_shift_card3 h1
    refine ⟨1, r, Or.inl rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨i, j, hi, hj, hij, ?_, by rw [h0, h1, h2] at hnt6; norm_num at hnt6; linarith⟩))))⟩
    rw [one_mul, hα012, Finset.card_eq_zero.mp h2, Finset.sum_empty, mul_zero, add_zero, hreq]
  · obtain ⟨r, i, j, hi, hj, hij, hreq⟩ := field7_shift_card3 h0
    refine ⟨-1, r, Or.inr rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨i, j, hi, hj, hij, ?_, by rw [h0, h1, h2] at hnt6; norm_num at hnt6; linarith⟩))))⟩
    rw [hαs1, Finset.card_eq_zero.mp h2, Finset.sum_empty, zero_sub]
    linear_combination hreq
  · obtain ⟨r, i, j, hi, hj, hij, hreq⟩ := field7_shift_card2_sub_card1 hd02 h0 h2
    refine ⟨-1, r, Or.inr rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨i, j, hi, hj, hij, ?_, by rw [h0, h1, h2] at hnt6; norm_num at hnt6; linarith⟩)))))⟩
    rw [hαs1]; linear_combination hreq
  · obtain ⟨r, i, j, hi, hj, hij, hreq⟩ := field7_shift_card2_sub_card1 hd02.symm h2 h0
    refine ⟨1, r, Or.inl rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨i, j, hi, hj, hij, ?_, by rw [h0, h1, h2] at hnt6; norm_num at hnt6; linarith⟩)))))⟩
    rw [one_mul, hαs1, hreq]
  · obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h2
    refine ⟨1, -x, Or.inl rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨?_, by rw [h0, h1, h2] at hnt6; norm_num at hnt6; linarith⟩))))))⟩
    rw [one_mul, hα012, hx, Finset.card_eq_zero.mp h1, Finset.sum_empty, zero_add,
      Finset.sum_singleton]
    linear_combination 2 * zeta_pow_neg_fin x
  · obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h0
    refine ⟨-1, -x, Or.inr rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨?_, by rw [h0, h1, h2] at hnt6; norm_num at hnt6; linarith⟩))))))⟩
    rw [hαs2, hx, Finset.card_eq_zero.mp h1, Finset.sum_empty, sub_zero, Finset.sum_singleton]
    linear_combination 2 * zeta_pow_neg_fin x
  · obtain ⟨r, i, j, k, hi, hj, hk, hij, hik, hjk, hreq⟩ :=
      field7_shift_card3_sub_card1 hd02 h0 h2
    refine ⟨-1, r, Or.inr rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨i, j, k, hi, hj, hk, hij, hik, hjk, ?_,
       by rw [h0, h1, h2] at hnt6; norm_num at hnt6; linarith⟩))))))⟩
    rw [hαs1]; linear_combination hreq
  · obtain ⟨r, i, j, k, hi, hj, hk, hij, hik, hjk, hreq⟩ :=
      field7_shift_card3_sub_card1 hd02.symm h2 h0
    refine ⟨1, r, Or.inl rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨i, j, k, hi, hj, hk, hij, hik, hjk, ?_,
       by rw [h0, h1, h2] at hnt6; norm_num at hnt6; linarith⟩))))))⟩
    rw [one_mul, hαs1, hreq]

/-! ### Corollary 7.0.2 and lower bounds for `normTrace` in `ℚ(ζ₇)` -/

/-- **Corollary 7.0.2.** If `α` is an algebraic integer of `ℚ(ζ₇)` with `numRoots α ≥ 4`, then
`normTrace α ≥ 4`. -/
theorem field7_four_le_normTrace_of_four_le_numRoots {α : ℂ} (hint : IsIntegral ℤ α)
    (hmem : α ∈ Complex.cyclotomicIntermediateField 7) (hnum : 4 ≤ numRoots α) :
    (4 : ℝ) ≤ normTrace α := by
  by_contra hlt
  push Not at hlt
  obtain ⟨ε, r, hε, hcases⟩ := field7_classification_of_normTrace_le_four hint hmem hlt.le
  have hcyc : IsCyclotomicInt α := isCyclotomicInt_of_mem (by norm_num) hint hmem
  have hrot : IsRootOfUnity (ε * zeta 7 ^ r.val) := isRootOfUnity_pm_zeta (by norm_num) hε r
  have hnr : numRoots (ε * zeta 7 ^ r.val * α) = numRoots α := numRoots_mul_rootOfUnity hcyc hrot
  have hz7 : ∀ k : Fin 7, IsRootOfUnity (zeta 7 ^ k.val) := fun k =>
    (isRootOfUnity_zeta (N := 7) (by norm_num)).pow k.val
  rcases hcases with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨i, _, h2, _⟩ | ⟨i, _, h3, _⟩ |
    ⟨i, j, _, _, _, h4, _⟩ | ⟨i, j, _, _, _, h5, _⟩ | ⟨_, h6⟩ | ⟨_, _, _, _, _, _, _, _, _, _, h7⟩
  · rw [h0, numRoots_zero] at hnr; omega
  · rw [h1, (numRoots_eq_one_iff IsCyclotomicInt.one).mpr isRootOfUnity_one] at hnr; omega
  · have := numRoots_le_two_of_add isRootOfUnity_one (hz7 i); rw [← h2, hnr] at this; omega
  · have := numRoots_le_two_of_add isRootOfUnity_one (hz7 i).neg
    rw [← sub_eq_add_neg, ← h3, hnr] at this; omega
  · have := numRoots_le_three_of_add isRootOfUnity_one (hz7 i) (hz7 j)
    rw [← h4, hnr] at this; omega
  · have := numRoots_le_three_of_add isRootOfUnity_one (hz7 i) (hz7 j).neg
    rw [← sub_eq_add_neg, ← h5, hnr] at this; omega
  · linarith
  · linarith

/-- If `α` is an algebraic integer of `ℚ(ζ₇)` with `numRoots α ≥ 3`, then `normTrace α ≥ 2`.
This is read off from Lemma 7.0.1. -/
theorem two_le_normTrace_of_three_le_numRoots_7 {α : ℂ} (hint : IsIntegral ℤ α)
    (hmem : α ∈ Complex.cyclotomicIntermediateField 7) (hnum : 3 ≤ numRoots α) :
    (2 : ℝ) ≤ normTrace α := by
  by_contra hlt
  push Not at hlt
  obtain ⟨ε, r, hε, hcases⟩ := field7_classification_of_normTrace_le_four hint hmem (by linarith)
  have hcyc : IsCyclotomicInt α := isCyclotomicInt_of_mem (by norm_num) hint hmem
  have hrot : IsRootOfUnity (ε * zeta 7 ^ r.val) := isRootOfUnity_pm_zeta (by norm_num) hε r
  have hnr : numRoots (ε * zeta 7 ^ r.val * α) = numRoots α := numRoots_mul_rootOfUnity hcyc hrot
  have hz7 : ∀ k : Fin 7, IsRootOfUnity (zeta 7 ^ k.val) := fun k =>
    (isRootOfUnity_zeta (N := 7) (by norm_num)).pow k.val
  rcases hcases with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨i, _, h2, _⟩ | ⟨_, _, _, hM⟩ |
    ⟨_, _, _, _, _, _, hM⟩ | ⟨_, _, _, _, _, _, hM⟩ | ⟨_, hM⟩ | ⟨_, _, _, _, _, _, _, _, _, _, hM⟩
  · rw [h0, numRoots_zero] at hnr; omega
  · rw [h1, (numRoots_eq_one_iff IsCyclotomicInt.one).mpr isRootOfUnity_one] at hnr; omega
  · have := numRoots_le_two_of_add isRootOfUnity_one (hz7 i); rw [← h2, hnr] at this; omega
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith

/-- If `α` is an algebraic integer of `ℚ(ζ₇)` with `numRoots α ≥ 2`, then
`normTrace α ≥ 5 / 3`. This is read off from Lemma 7.0.1. -/
theorem five_thirds_le_normTrace_of_two_le_numRoots_7 {α : ℂ} (hint : IsIntegral ℤ α)
    (hmem : α ∈ Complex.cyclotomicIntermediateField 7) (hnum : 2 ≤ numRoots α) :
    (5 / 3 : ℝ) ≤ normTrace α := by
  by_contra hlt
  push Not at hlt
  obtain ⟨ε, r, hε, hcases⟩ := field7_classification_of_normTrace_le_four hint hmem (by linarith)
  have hcyc : IsCyclotomicInt α := isCyclotomicInt_of_mem (by norm_num) hint hmem
  have hrot : IsRootOfUnity (ε * zeta 7 ^ r.val) := isRootOfUnity_pm_zeta (by norm_num) hε r
  have hnr : numRoots (ε * zeta 7 ^ r.val * α) = numRoots α := numRoots_mul_rootOfUnity hcyc hrot
  rcases hcases with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨_, _, _, hM⟩ | ⟨_, _, _, hM⟩ |
    ⟨_, _, _, _, _, _, hM⟩ | ⟨_, _, _, _, _, _, hM⟩ | ⟨_, hM⟩ | ⟨_, _, _, _, _, _, _, _, _, _, hM⟩
  · rw [h0, numRoots_zero] at hnr; omega
  · rw [h1, (numRoots_eq_one_iff IsCyclotomicInt.one).mpr isRootOfUnity_one] at hnr; omega
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith

end Papers.arxiv_1004_0665
