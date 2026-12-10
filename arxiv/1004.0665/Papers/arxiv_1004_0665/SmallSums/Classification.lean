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

public import Papers.arxiv_1004_0665.SmallSums.Houses

import Papers.arxiv_1004_0665.SmallSums.FiniteCheck
import Papers.arxiv_1004_0665.SmallSums.Survivors
import Papers.arxiv_1004_0665.SmallSums.Lattice
import Papers.arxiv_1004_0665.CyclotomicInteger.Kronecker
import Mathlib.Tactic.NormNum

/-!
# Totally real sums of at most five roots of unity with small house

This file proves Theorem 4.2.10 and Corollary 4.2.12 of Calegari, Morrison, Snyder, *Cyclotomic
integers, fusion categories, and subfactors* (arXiv:1004.0665v2), which classify the totally real
cyclotomic integers `β` with `numRoots β ≤ 5` (the paper's `𝒩(β) ≤ 5`) and
`house β < 4 cos(2π/7)`.

The proof follows the paper. Lemma 4.1.3 (`real_numRoots_le_five_cases`) lists the possible
shapes of `β`. For `β = ω₁ + ω₁⁻¹ + ω₂ + ω₂⁻¹` and `β = 1 + ω₁ + ω₁⁻¹ + ω₂ + ω₂⁻¹` the sum is
first brought to normal form over `ℚ(ζ_N)` (`exists_reduced_pair_of_two_roots`); for `N > 230`,
`N ≠ 330, 390` Theorem 4.2.6 applies (`fourZeta_house_classification`,
`fourZeta_exists_large_conj_strong`), and the remaining `N` are covered by the finite computation
(`finite_four_term_or_survivor`, `finite_five_term_or_survivor`, `survivors4_classified`,
`survivors5_classified`). The sums `±(1 + ω + ω⁻¹)` are handled by
`one_add_rootOfUnity_add_inv_classification`, the sums `η + ω + ω⁻¹` by Lemma 4.2.5
(`house_etaVal_add_classification`), and the other exceptional orbits of Lemma 4.1.3 by the house
bounds of `Papers.arxiv_1004_0665.SmallSums.Houses`.

## Main results

* `real_numRoots_le_five_classification`: Theorem 4.2.10. A totally real cyclotomic integer `β`
  with `numRoots β ≤ 5` satisfies `numRoots β ≤ 2`, or `4 cos(2π/7) ≤ house β`, or `β` or `-β`
  is Galois conjugate to one of the ten numbers `exc1`, ..., `exc10`.
* `conjFourExceptions_or_le_house`: Corollary 4.2.12. A totally real cyclotomic integer `β` with
  `3 ≤ numRoots β ≤ 5` satisfies `76/33 ≤ house β`, or `β` or `-β` is Galois conjugate to one of
  `(√3 + √7)/2`, `√5`, `1 + 2 cos(2π/7)`, `(1 + √5)/√2`.
* `neg_one_add_sqrt_two_not_conj`: `-(1 + √2)` is a totally real cyclotomic integer with
  `numRoots ≤ 5` and house less than `4 cos(2π/7)` that is not Galois conjugate to `1 + √2`.

## Implementation notes

Both statements are formalized up to sign: the paper says "a conjugate of `β` is one of the
following numbers" (Theorem 4.2.10) and "`β` is conjugate to" (Corollary 4.2.12), whereas here
`β` or `-β` is conjugate to a listed number. The hypotheses are invariant under `β ↦ -β`, and
the lists are not. For Theorem 4.2.10, `-(1 + √2)` has house `1 + √2 < 4 cos(2π/7)` and
conjugates `-1 ± √2`, which are not listed. For Corollary 4.2.12, `-(1 + 2 cos(2π/7))` has
house `≈ 2.247 < 76/33` and negative largest conjugate, so it is not conjugate to any of the
four listed positive numbers with that house. Lemma 4.1.3, on which the proof rests, is itself
stated up to sign. Of these remarks only the part in `neg_one_add_sqrt_two_not_conj` is
formalized in this file; see its docstring for exactly what it proves.
-/

public section

open scoped BigOperators ComplexConjugate Real
open Complex

namespace Papers.arxiv_1004_0665

/-! ### Transfer along Galois conjugacy and the four and five term sums -/

/-- `ConjTenExceptions` is invariant under Galois conjugacy. -/
private lemma conjTenExceptions_of_isGaloisConjugate {α β : ℂ} (h : IsGaloisConjugate α β)
    (he : ConjTenExceptions β) : ConjTenExceptions α := by
  have hneg := isGaloisConjugate_neg h
  rw [conjTenExceptions_iff] at he ⊢
  rcases he with (h1 | h1) | (h2 | h2) | (h3 | h3) | (h4 | h4) | (h5 | h5) |
      (h6 | h6) | (h7 | h7) | (h8 | h8) | (h9 | h9) | (h10 | h10)
  · exact Or.inl (Or.inl (h.trans h1))
  · exact Or.inl (Or.inr (hneg.trans h1))
  · exact Or.inr (Or.inl (Or.inl (h.trans h2)))
  · exact Or.inr (Or.inl (Or.inr (hneg.trans h2)))
  · exact Or.inr (Or.inr (Or.inl (Or.inl (h.trans h3))))
  · exact Or.inr (Or.inr (Or.inl (Or.inr (hneg.trans h3))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inl (h.trans h4)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (hneg.trans h4)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl (h.trans h5))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (hneg.trans h5))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl (h.trans h6)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (hneg.trans h6)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl (h.trans h7))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (hneg.trans h7))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      (Or.inl (h.trans h8)))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      (Or.inr (hneg.trans h8)))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      (Or.inl (h.trans h9))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      (Or.inr (hneg.trans h9))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl (h.trans h10))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (hneg.trans h10))))))))))

private lemma conjTenExceptions_neg_iff (β : ℂ) : ConjTenExceptions (-β) ↔ ConjTenExceptions β := by
  simp only [conjTenExceptions_iff, neg_neg, or_comm]

/-- A Galois conjugate of a cyclotomic integer `α` is a sum of at most `numRoots α` roots of
unity. -/
private lemma numRoots_le_of_isGaloisConjugate {α β : ℂ} (hα : IsCyclotomicInt α)
    (hconj : IsGaloisConjugate α β) : numRoots β ≤ numRoots α := by
  obtain ⟨f, hf, hsum⟩ := numRoots_mem_of_isCyclotomicInt hα
  have hmem_f : ∀ i : Fin (numRoots α), ∃ m : ℕ, 0 < m ∧ f i ^ m = 1 :=
    fun i => isRootOfUnity_iff.mp (hf i)
  choose m hm_pos hm_pow using hmem_f
  let M : ℕ := ∏ i : Fin (numRoots α), m i
  have hM_pos : 0 < M := Finset.prod_pos fun i _ => hm_pos i
  have : NeZero M := ⟨hM_pos.ne'⟩
  have hfM : ∀ i : Fin (numRoots α), f i ^ M = 1 := fun i => by
    have hdvd : m i ∣ M := Finset.dvd_prod_of_mem m (Finset.mem_univ i)
    obtain ⟨k, hk⟩ := hdvd
    rw [hk, pow_mul, hm_pow i, one_pow]
  have hf_mem : ∀ i : Fin (numRoots α), f i ∈ Complex.cyclotomicIntermediateField M := fun i => by
    obtain ⟨a, _, ha⟩ := (isPrimitiveRoot_zeta hM_pos).eq_pow_of_pow_eq_one (hfM i)
    rw [← ha]
    exact Subalgebra.pow_mem _ (zeta_mem_cyclotomicIntermediateField (N := M)) a
  have hα_mem : α ∈ Complex.cyclotomicIntermediateField M := by
    rw [hsum]; exact Subalgebra.sum_mem _ fun i _ => hf_mem i
  have hβ_mem : β ∈ conjFinset α := by
    rw [mem_conjFinset_iff hα.isAlgebraic]
    exact (isGaloisConjugate_iff_mem_rootSet hα.isAlgebraic).mp hconj
  rw [← image_cyclotomicRingHom_eq_conjFinset hα_mem, Finset.mem_image] at hβ_mem
  obtain ⟨u, _, hu⟩ := hβ_mem
  refine numRoots_le_of_eq_sum (fun i => Complex.cyclotomicRingHom M u (f i)) ?_ ?_
  · intro i
    rw [isRootOfUnity_iff]
    exact ⟨M, hM_pos, by rw [← map_pow, hfM i, map_one]⟩
  · rw [← hu, ← map_sum]
    exact congrArg (Complex.cyclotomicRingHom M u) hsum

private lemma numRoots_eq_of_isGaloisConjugate {α β : ℂ} (hα : IsCyclotomicInt α)
    (hβ : IsCyclotomicInt β) (hconj : IsGaloisConjugate α β) : numRoots α = numRoots β :=
  le_antisymm (numRoots_le_of_isGaloisConjugate hβ hconj.symm)
    (numRoots_le_of_isGaloisConjugate hα hconj)

private lemma add_one_mem_rootSet {α z : ℂ} (hα : IsAlgebraic ℚ α)
    (hz : z ∈ (minpoly ℚ α).rootSet ℂ) :
    1 + z ∈ (minpoly ℚ (1 + α)).rootSet ℂ := by
  have h1α : IsAlgebraic ℚ (1 + α) := by simpa using (isAlgebraic_algebraMap (1 : ℚ)).add hα
  rw [Polynomial.mem_rootSet_of_ne (minpoly.ne_zero h1α.isIntegral)]
  have hcomp : Polynomial.aeval α ((minpoly ℚ (1 + α)).comp (1 + Polynomial.X)) = 0 := by
    rw [Polynomial.aeval_comp, map_add, map_one, Polynomial.aeval_X, minpoly.aeval]
  obtain ⟨q, hq⟩ := minpoly.dvd ℚ α hcomp
  have hz0 : Polynomial.aeval z (minpoly ℚ α) = 0 :=
    (Polynomial.mem_rootSet_of_ne (minpoly.ne_zero hα.isIntegral)).mp hz
  have hqz : Polynomial.aeval z ((minpoly ℚ (1 + α)).comp (1 + Polynomial.X)) = 0 := by
    rw [hq, map_mul, hz0, zero_mul]
  simpa [Polynomial.aeval_comp] using hqz

private lemma isCyclotomicInt_fourZeta {N : ℕ} (hN : 0 < N) (a b : ℕ) :
    IsCyclotomicInt (zeta N ^ a + (zeta N ^ a)⁻¹ + zeta N ^ b + (zeta N ^ b)⁻¹) :=
  (((isCyclotomicInt_zeta_pow N hN a).add
    (IsCyclotomicInt.of_isRootOfUnity (isRootOfUnity_zeta_pow N hN a).inv)).add
    (isCyclotomicInt_zeta_pow N hN b)).add
    (IsCyclotomicInt.of_isRootOfUnity (isRootOfUnity_zeta_pow N hN b).inv)

/-- Theorem 4.2.10 for item (4) of Lemma 4.1.3: `β = ω₁ + ω₁⁻¹ + ω₂ + ω₂⁻¹` with
`numRoots β = 4`. -/
private lemma four_term_classified {ω₁ ω₂ : ℂ} (hω₁ : IsRootOfUnity ω₁)
    (hω₂ : IsRootOfUnity ω₂) (hnum : numRoots (ω₁ + ω₁⁻¹ + ω₂ + ω₂⁻¹) = 4) :
    4 * Real.cos (2 * Real.pi / 7) ≤ house (ω₁ + ω₁⁻¹ + ω₂ + ω₂⁻¹) ∨
      ConjTenExceptions (ω₁ + ω₁⁻¹ + ω₂ + ω₂⁻¹) := by
  obtain ⟨N, d, b, hN_pos, hd_pos, hdsq, hdvd, hb_le, hdg, hcop, hconj4, _⟩ :=
    exists_reduced_pair_of_two_roots hω₁ hω₂
  set γ : ℂ := zeta N ^ (d % N) + (zeta N ^ (d % N))⁻¹ + zeta N ^ b + (zeta N ^ b)⁻¹
  have hβ_ci : IsCyclotomicInt (ω₁ + ω₁⁻¹ + ω₂ + ω₂⁻¹) :=
    (((IsCyclotomicInt.of_isRootOfUnity hω₁).add (IsCyclotomicInt.of_isRootOfUnity hω₁.inv)).add
      (IsCyclotomicInt.of_isRootOfUnity hω₂)).add (IsCyclotomicInt.of_isRootOfUnity hω₂.inv)
  have hγ_ci : IsCyclotomicInt γ := isCyclotomicInt_fourZeta hN_pos (d % N) b
  have hnum_γ : numRoots γ = 4 := by
    rw [← numRoots_eq_of_isGaloisConjugate hβ_ci hγ_ci hconj4, hnum]
  have hhouse_eq : house (ω₁ + ω₁⁻¹ + ω₂ + ω₂⁻¹) = house γ :=
    house_eq_of_isGaloisConjugate hconj4
  by_cases hfin : (1 ≤ N ∧ N ≤ 230) ∨ N = 330 ∨ N = 390
  · rcases finite_four_term_or_survivor hfin hd_pos hdsq hdvd hb_le hdg hcop hnum_γ with
        hge | hsurv
    · exact Or.inl (hhouse_eq ▸ hge)
    · rcases survivors4_classified hsurv hnum_γ with hge | hexc
      · exact Or.inl (hhouse_eq ▸ hge)
      · exact Or.inr (conjTenExceptions_of_isGaloisConjugate hconj4 hexc)
  · have hN_gt : 230 < N := by omega
    have h330 : N ≠ 330 := fun h => hfin (Or.inr (Or.inl h))
    have h390 : N ≠ 390 := fun h => hfin (Or.inr (Or.inr h))
    have hdb_cop : Nat.Coprime d b := by
      refine Nat.coprime_of_dvd fun p hp hpd hpb => ?_
      have hpg : p ∣ Nat.gcd b N := Nat.dvd_gcd hpb (hpd.trans hdvd)
      exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpd hpg)
    have hab : Int.gcd (d : ℤ) (b : ℤ) = 1 := by
      rw [Int.gcd_natCast_natCast]; exact hdb_cop.gcd_eq_one
    have hγ_eq : γ = zeta N ^ (d : ℤ) + zeta N ^ (-(d : ℤ)) +
        zeta N ^ (b : ℤ) + zeta N ^ (-(b : ℤ)) := by
      have hd_lt : d < N := by nlinarith
      simp only [γ, Nat.mod_eq_of_lt hd_lt, zpow_neg, zpow_natCast]
    have huse := fourZeta_house_classification hN_gt h330 h390 hab
    dsimp only at huse
    rw [← hγ_eq] at huse
    rcases huse with hle2 | hexc4 | hexc9 | hge
    · omega
    · right; rw [conjTenExceptions_iff]
      right; right; right; left; left
      rw [exc4_def]; push_cast; exact hconj4.trans hexc4
    · right; rw [conjTenExceptions_iff]
      right; right; right; right; right; right; right; right; left; left
      rw [exc9_def]; exact hconj4.trans hexc9
    · exact Or.inl (hhouse_eq ▸ hge)

/-- Theorem 4.2.10 for item (5) of Lemma 4.1.3: `β = 1 + ω₁ + ω₁⁻¹ + ω₂ + ω₂⁻¹` with
`numRoots β = 5`. -/
private lemma five_term_classified {ω₁ ω₂ : ℂ} (hω₁ : IsRootOfUnity ω₁)
    (hω₂ : IsRootOfUnity ω₂) (hnum : numRoots (1 + ω₁ + ω₁⁻¹ + ω₂ + ω₂⁻¹) = 5) :
    4 * Real.cos (2 * Real.pi / 7) ≤ house (1 + ω₁ + ω₁⁻¹ + ω₂ + ω₂⁻¹) ∨
      ConjTenExceptions (1 + ω₁ + ω₁⁻¹ + ω₂ + ω₂⁻¹) := by
  obtain ⟨N, d, b, hN_pos, hd_pos, hdsq, hdvd, hb_le, hdg, hcop, _, hconj5⟩ :=
    exists_reduced_pair_of_two_roots hω₁ hω₂
  set γ₄ : ℂ := zeta N ^ (d % N) + (zeta N ^ (d % N))⁻¹ + zeta N ^ b + (zeta N ^ b)⁻¹
  set γ₅ : ℂ := 1 + zeta N ^ (d % N) + (zeta N ^ (d % N))⁻¹ + zeta N ^ b + (zeta N ^ b)⁻¹
  have hγ₅_eq : γ₅ = 1 + γ₄ := by simp only [γ₅, γ₄]; ring
  have hβ_ci : IsCyclotomicInt (1 + ω₁ + ω₁⁻¹ + ω₂ + ω₂⁻¹) :=
    ((((IsCyclotomicInt.one.add (IsCyclotomicInt.of_isRootOfUnity hω₁)).add
      (IsCyclotomicInt.of_isRootOfUnity hω₁.inv)).add
      (IsCyclotomicInt.of_isRootOfUnity hω₂)).add (IsCyclotomicInt.of_isRootOfUnity hω₂.inv))
  have hγ₄_ci : IsCyclotomicInt γ₄ := isCyclotomicInt_fourZeta hN_pos (d % N) b
  have hγ₅_ci : IsCyclotomicInt γ₅ := by rw [hγ₅_eq]; exact IsCyclotomicInt.one.add hγ₄_ci
  have hnum_γ₅ : numRoots γ₅ = 5 := by
    rw [← numRoots_eq_of_isGaloisConjugate hβ_ci hγ₅_ci hconj5, hnum]
  have hhouse_eq : house (1 + ω₁ + ω₁⁻¹ + ω₂ + ω₂⁻¹) = house γ₅ :=
    house_eq_of_isGaloisConjugate hconj5
  by_cases hfin : (1 ≤ N ∧ N ≤ 230) ∨ N = 330 ∨ N = 390
  · rcases finite_five_term_or_survivor hfin hd_pos hdsq hdvd hb_le hdg hcop hnum_γ₅ with
        hge | hsurv
    · exact Or.inl (hhouse_eq ▸ hge)
    · rcases survivors5_classified hsurv hnum_γ₅ with hge | hexc
      · exact Or.inl (hhouse_eq ▸ hge)
      · exact Or.inr (conjTenExceptions_of_isGaloisConjugate hconj5 hexc)
  · have hN_gt : 230 < N := by omega
    have h330 : N ≠ 330 := fun h => hfin (Or.inr (Or.inl h))
    have h390 : N ≠ 390 := fun h => hfin (Or.inr (Or.inr h))
    have hdb_cop : Nat.Coprime d b := by
      refine Nat.coprime_of_dvd fun p hp hpd hpb => ?_
      have hpg : p ∣ Nat.gcd b N := Nat.dvd_gcd hpb (hpd.trans hdvd)
      exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpd hpg)
    have hab : Int.gcd (d : ℤ) (b : ℤ) = 1 := by
      rw [Int.gcd_natCast_natCast]; exact hdb_cop.gcd_eq_one
    have hγ₄_eq : γ₄ = zeta N ^ (d : ℤ) + zeta N ^ (-(d : ℤ)) +
        zeta N ^ (b : ℤ) + zeta N ^ (-(b : ℤ)) := by
      have hd_lt : d < N := by nlinarith
      simp only [γ₄, Nat.mod_eq_of_lt hd_lt, zpow_neg, zpow_natCast]
    have hstr := fourZeta_exists_large_conj_strong hN_gt h330 h390 hab
    dsimp only at hstr
    rw [← hγ₄_eq, ← hγ₅_eq] at hstr
    rcases hstr with hle2 | ⟨z, hz, him, _, hle2_5 | hgt5⟩
    · have hle3 : numRoots γ₅ ≤ 3 := by
        rw [hγ₅_eq]
        calc numRoots (1 + γ₄) ≤ numRoots 1 + numRoots γ₄ :=
              numRoots_add_le IsCyclotomicInt.one hγ₄_ci
          _ ≤ 1 + 2 := by
              have h1 : numRoots (1 : ℂ) = 1 :=
                (numRoots_eq_one_iff IsCyclotomicInt.one).mpr isRootOfUnity_one
              omega
          _ = 3 := by norm_num
      omega
    · omega
    · left; rw [hhouse_eq, hγ₅_eq]
      have hz1 : 1 + z ∈ (minpoly ℚ (1 + γ₄)).rootSet ℂ :=
        add_one_mem_rootSet hγ₄_ci.isAlgebraic hz
      have hnorm : ‖(1 : ℂ) + z‖ = |1 + z.re| := by
        have h1z : (1 : ℂ) + z = ((1 + z.re : ℝ) : ℂ) :=
          Complex.ext (by simp) (by simp [him])
        rw [h1z, Complex.norm_real, Real.norm_eq_abs]
      have hle := norm_le_house (IsCyclotomicInt.one.add hγ₄_ci).isAlgebraic hz1
      rw [hnorm] at hle
      exact hgt5.le.trans hle

/-! ### Theorem 4.2.10 and Corollary 4.2.12 -/

/-- **Theorem 4.2.10** (up to sign). Let `β` be a totally real cyclotomic integer with
`numRoots β ≤ 5`. Then `β` is a sum of at most two roots of unity (`numRoots β ≤ 2`), or
`4 cos(2π/7) ≤ house β`, or `β` or `-β` is Galois conjugate to one of the ten real numbers
`exc1`, ..., `exc10`:
`(√3 + √7)/2`, `√5`, `1 + 2 cos(2π/7)`, `(1 + √5)/√2`, `1 + 2 cos(4π/13) + 2 cos(6π/13)`,
`1 + 2 cos(2π/11) + 2 cos(6π/11)`, `2 cos(π/30) + 2 cos(13π/30)`, `1 + √2`, `√6`,
`2 cos(11π/42) + 2 cos(13π/42)`.

The printed third alternative is "a conjugate of `β` is one of the following numbers", with no
sign. The statement here allows `-β` as well (`ConjTenExceptions`). Some such change is needed:
`-(1 + √2)` satisfies the hypotheses, has house `1 + √2`, which lies strictly between `2` and
`4 cos(2π/7)`, and its conjugates `-1 ± √2` are not on the list. -/
theorem real_numRoots_le_five_classification {β : ℂ} (hβ : IsCyclotomicInt β)
    (hreal : IsTotallyReal β)
    (hnum : numRoots β ≤ 5) :
    numRoots β ≤ 2 ∨ 4 * Real.cos (2 * Real.pi / 7) ≤ house β ∨ ConjTenExceptions β := by
  by_cases hle2 : numRoots β ≤ 2
  · exact Or.inl hle2
  have hge3 : 3 ≤ numRoots β := by omega
  have hne : β ≠ 0 := by
    intro h0; rw [h0, numRoots_zero] at hge3; omega
  have hcls := (realFiveRootCases_iff β).mp
      (real_numRoots_le_five_cases hβ hne hreal.im_eq_zero hnum)
  rcases hcls with ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨h3, ω, hω, hβ3⟩ | ⟨h4, ω₁, ω₂, hω₁, hω₂, rfl⟩ |
      ⟨h5, ω₁, ω₂, hω₁, hω₂, hβ5⟩ | ⟨_, hconj⟩ | ⟨_, h7⟩ | ⟨h5, h8⟩
  · omega
  · omega
  · exact Or.inr (one_add_rootOfUnity_add_inv_classification hω h3 hβ3)
  · exact Or.inr (four_term_classified hω₁ hω₂ h4)
  · rcases hβ5 with rfl | rfl
    · have hcomm : ω₁ + ω₁⁻¹ + ω₂ + ω₂⁻¹ + 1 = 1 + ω₁ + ω₁⁻¹ + ω₂ + ω₂⁻¹ := by ring
      rw [hcomm] at h5 ⊢
      exact Or.inr (five_term_classified hω₁ hω₂ h5)
    · have hcomm : -(ω₁ + ω₁⁻¹ + ω₂ + ω₂⁻¹ + 1) = -(1 + ω₁ + ω₁⁻¹ + ω₂ + ω₂⁻¹) := by ring
      rw [hcomm] at h5 ⊢
      have hpos_ci : IsCyclotomicInt (1 + ω₁ + ω₁⁻¹ + ω₂ + ω₂⁻¹) :=
        ((((IsCyclotomicInt.one.add (IsCyclotomicInt.of_isRootOfUnity hω₁)).add
          (IsCyclotomicInt.of_isRootOfUnity hω₁.inv)).add
          (IsCyclotomicInt.of_isRootOfUnity hω₂)).add (IsCyclotomicInt.of_isRootOfUnity hω₂.inv))
      rw [numRoots_neg hpos_ci] at h5
      rw [house_neg hpos_ci, conjTenExceptions_neg_iff]
      exact Or.inr (five_term_classified hω₁ hω₂ h5)
  · right; right; rw [conjTenExceptions_iff]
    right; right; right; right; right; right; left; left
    rwa [← eta3_eq_exc7]
  · rcases h7 with h7a | h7b | h1e | hm1e
    · right; left; rw [house_eq_of_isGaloisConjugate h7a]; exact house_gamma7a_gt.le
    · right; right; rw [conjTenExceptions_iff]; left; left; rwa [← gamma7b_eq_exc1]
    · right; left; rw [house_eq_of_isGaloisConjugate h1e]; exact house_one_add_eta3_gt.le
    · right; left; rw [house_eq_of_isGaloisConjugate hm1e]; exact house_neg_one_add_eta3_gt.le
  · rcases h8 with ⟨ω, hω, hconj⟩ | h1 | h2 | h3 | h4 | h5d | h5e | h10a | h10b
    · -- `η + ω + ω⁻¹`: apply Lemma 4.2.5 (`house_etaVal_add_classification`)
      rcases isRootOfUnity_iff.mp hω with ⟨m, hm_pos, hm_pow⟩
      have : NeZero m := ⟨hm_pos.ne'⟩
      obtain ⟨k, _, hk⟩ := (isPrimitiveRoot_zeta hm_pos).eq_pow_of_pow_eq_one hm_pow
      let g : ℕ := Nat.gcd k m
      have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right k hm_pos
      let N : ℕ := m / g
      have hN_pos : 1 ≤ N := Nat.div_pos (Nat.le_of_dvd hm_pos (Nat.gcd_dvd_right k m)) hg_pos
      let a : ℕ := k / g
      have haN : Int.gcd (a : ℤ) N = 1 := by
        rw [Int.gcd_natCast_natCast]
        exact (Nat.coprime_div_gcd_div_gcd hg_pos).gcd_eq_one
      have hω_eq : ω = zeta N ^ (a : ℤ) := by
        rw [← hk, zpow_natCast]
        have hm_eq : N * g = m := Nat.div_mul_cancel (Nat.gcd_dvd_right k m)
        have hk_eq : a * g = k := Nat.div_mul_cancel (Nat.gcd_dvd_left k m)
        rw [← hk_eq, mul_comm a g, pow_mul]
        congr 1
        have := zeta_eq_zeta_mul_pow (d := N) (k := g) hN_pos hg_pos
        rw [hm_eq] at this
        exact this.symm
      have hη_eq : eta3 = etaVal := by rw [eta3_def, etaVal_def]
      have hsum_eq : eta3 + ω + ω⁻¹ = etaVal + zeta N ^ (a : ℤ) + zeta N ^ (-(a : ℤ)) := by
        rw [hη_eq, hω_eq, zpow_neg]
      rw [hsum_eq] at hconj
      rcases house_etaVal_add_classification hN_pos (a : ℤ) haN with hcos60 | ⟨hconj_eta, _⟩ | hge
      · exfalso
        have hhouse_lt2 : house β ≤ 2 := by
          rw [house_eq_of_isGaloisConjugate hconj, hcos60]
          have : Real.cos (2 * Real.pi / 60) ≤ 1 := Real.cos_le_one _
          linarith
        obtain ⟨u, hu, hbu⟩ :=
          exists_rootOfUnity_add_inv_of_house_le_two hβ.isIntegral hreal hhouse_lt2
        have hle2' : numRoots β ≤ 2 := by
          rw [hbu]
          exact numRoots_le_of_eq_sum ![u, u⁻¹]
            (fun i => by fin_cases i <;> simp [hu, hu.inv]) (by simp [Fin.sum_univ_two])
        omega
      · right; right; rw [conjTenExceptions_iff]
        right; right; right; right; right; right; left; left
        rw [← eta3_eq_exc7, hη_eq]
        exact hconj.trans hconj_eta
      · right; left; rw [house_eq_of_isGaloisConjugate hconj]; exact hge
    · right; left; rw [house_eq_of_isGaloisConjugate h1]; exact house_one_add_gamma7a_gt.le
    · right; left; rw [house_eq_of_isGaloisConjugate h2]; exact house_neg_one_add_gamma7a_gt.le
    · right; left; rw [house_eq_of_isGaloisConjugate h3]; exact house_one_add_gamma7b_gt.le
    · right; left; rw [house_eq_of_isGaloisConjugate h4]; exact house_neg_one_add_gamma7b_gt.le
    · right; left; rw [house_eq_of_isGaloisConjugate h5d]; exact house_gamma8d_gt.le
    · right; left; rw [house_eq_of_isGaloisConjugate h5e]; exact house_gamma8e_gt.le
    · right; left; rw [house_eq_of_isGaloisConjugate h10a]
      exact gamma10a1_real_and_house_gt.right.right.right.le
    · right; left; rw [house_eq_of_isGaloisConjugate h10b]
      exact gamma10a2_real_and_house_gt.right.right.right.le

/-- **Corollary 4.2.12** (up to sign). Let `β` be a totally real cyclotomic integer with
`3 ≤ numRoots β ≤ 5`. Then `β` or `-β` is Galois conjugate to one of `(√3 + √7)/2`, `√5`,
`1 + 2 cos(2π/7)`, `(1 + √5)/√2`, or `76/33 ≤ house β`.

The printed statement reads "`β` is conjugate to", with no sign, and assumes `β` real; here
`-β` is allowed as well (`ConjFourExceptions`) and `β` is assumed totally real, which is the same
thing for a cyclotomic integer. -/
theorem conjFourExceptions_or_le_house {β : ℂ} (hβ : IsCyclotomicInt β) (hreal : IsTotallyReal β)
    (h3 : 3 ≤ numRoots β) (h5 : numRoots β ≤ 5) :
    ConjFourExceptions β ∨ (76 / 33 : ℝ) ≤ house β :=
  conjFourExceptions_or_le_house_of_cases hβ h3 (real_numRoots_le_five_classification hβ hreal h5)

/-! ### The sign in Theorem 4.2.10: the example `-(1 + √2)` -/

/-- The number `β = -(1 + √2)` is a totally real cyclotomic integer with `numRoots β ≤ 5` and
`house β < 4 cos(2π/7)`, and it is not Galois conjugate to `1 + √2`: its minimal polynomial is
`X² + 2X - 1`, with roots `-1 ± √2`, whereas that of `1 + √2` is `X² - 2X - 1`.

This shows that in `real_numRoots_le_five_classification` the alternative "`-β` is conjugate to
`1 + √2`" cannot be replaced by "`β` is conjugate to `1 + √2`" for this `β`. It is not a full
refutation of the printed Theorem 4.2.10, since it does not prove that `β` is not a sum of at
most two roots of unity, nor that `β` is not conjugate to one of the other nine listed numbers.
It says nothing against the printed Corollary 4.2.12: the house of `β` is `1 + √2 ≈ 2.414`, which
is at least `76/33`. -/
theorem neg_one_add_sqrt_two_not_conj :
    let β : ℂ := -(exc8 : ℂ)
    IsCyclotomicInt β ∧ IsTotallyReal β ∧ numRoots β ≤ 5 ∧
      house β < 4 * Real.cos (2 * Real.pi / 7) ∧ ¬ IsGaloisConjugate β (exc8 : ℂ) := by
  have he8 : (exc8 : ℂ) = 1 + zeta 8 + (zeta 8)⁻¹ := exc8_eq_one_add_zeta8
  have he8_ci : IsCyclotomicInt (exc8 : ℂ) := by
    rw [he8]
    exact (IsCyclotomicInt.one.add
      (IsCyclotomicInt.of_isRootOfUnity (isRootOfUnity_zeta (by norm_num : 0 < 8)))).add
      (IsCyclotomicInt.of_isRootOfUnity (isRootOfUnity_zeta (by norm_num : 0 < 8)).inv)
  have hβ_ci : IsCyclotomicInt (-(exc8 : ℂ)) := he8_ci.neg
  have he8_mem8 : (exc8 : ℂ) ∈ Complex.cyclotomicIntermediateField 8 := by
    rw [he8]
    exact (Complex.cyclotomicIntermediateField 8).add_mem
      ((Complex.cyclotomicIntermediateField 8).add_mem
        (Complex.cyclotomicIntermediateField 8).one_mem
        (zeta_mem_cyclotomicIntermediateField (N := 8)))
      ((Complex.cyclotomicIntermediateField 8).inv_mem
        (zeta_mem_cyclotomicIntermediateField (N := 8)))
  have hβ_mem8 : -(exc8 : ℂ) ∈ Complex.cyclotomicIntermediateField 8 :=
    (Complex.cyclotomicIntermediateField 8).neg_mem he8_mem8
  have hβ_real : IsTotallyReal (-(exc8 : ℂ)) :=
    isTotallyReal_of_mem_cyclotomic_of_im_zero hβ_mem8 (by simp)
  have hβ_num : numRoots (-(exc8 : ℂ)) ≤ 5 := by
    rw [numRoots_neg he8_ci, he8]
    have hle3 : numRoots (1 + zeta 8 + (zeta 8)⁻¹) ≤ 3 :=
      numRoots_le_of_eq_sum ![1, zeta 8, (zeta 8)⁻¹]
        (fun i => by
          fin_cases i
          · exact isRootOfUnity_one
          · exact isRootOfUnity_zeta (by norm_num)
          · exact (isRootOfUnity_zeta (by norm_num)).inv)
        (by simp [Fin.sum_univ_three, add_assoc])
    omega
  have hβ_house : house (-(exc8 : ℂ)) < 4 * Real.cos (2 * Real.pi / 7) := by
    rw [house_neg he8_ci]
    have hle : house (exc8 : ℂ) ≤ exc8 := by
      rw [house_eq_sup_cyclotomic (n := 8) he8_mem8]
      rw [Finset.sup'_le_iff]
      intro u _
      have hu : (u : ZMod 8).val = 1 ∨ (u : ZMod 8).val = 3 ∨
          (u : ZMod 8).val = 5 ∨ (u : ZMod 8).val = 7 := by
        have hcop : Nat.Coprime (u : ZMod 8).val 8 := by
          have hu' : IsUnit ((u : ZMod 8).val : ZMod 8) := by simp
          exact (ZMod.isUnit_iff_coprime _ 8).mp hu'
        have hlt : (u : ZMod 8).val < 8 := ZMod.val_lt _
        have h2 : ¬ 2 ∣ (u : ZMod 8).val := fun h2 =>
          (by norm_num : ¬ (2 : ℕ) ∣ 1) (hcop.gcd_eq_one ▸ Nat.dvd_gcd h2 (by norm_num))
        omega
      have hmap : Complex.cyclotomicRingHom 8 u (exc8 : ℂ) =
          ((1 + 2 * Real.cos (2 * Real.pi * ((u : ZMod 8).val : ℝ) / 8) : ℝ) : ℂ) := by
        rw [he8, map_add, map_add, map_one, map_inv₀,
          show zeta 8 = zeta 8 ^ 1 from (pow_one _).symm,
          cyclotomicRingHom_zeta_pow, mul_one, Nat.mod_eq_of_lt (ZMod.val_lt _),
          add_assoc, zeta_pow_add_inv (by norm_num : 0 < 8)]
        push_cast; ring
      rw [hmap, Complex.norm_real, Real.norm_eq_abs, exc8_def]
      have hcos_le : |2 * Real.cos (2 * Real.pi * ((u : ZMod 8).val : ℝ) / 8)| ≤ Real.sqrt 2 := by
        rcases hu with h | h | h | h <;> rw [h] <;> push_cast
        · rw [show 2 * Real.pi * 1 / 8 = Real.pi / 4 by ring, Real.cos_pi_div_four]
          rw [abs_of_nonneg (by positivity)]; linarith
        · rw [show 2 * Real.pi * 3 / 8 = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub,
            Real.cos_pi_div_four, show 2 * -(Real.sqrt 2 / 2) = -Real.sqrt 2 by ring,
            abs_neg, abs_of_nonneg (by positivity)]
        · rw [show 2 * Real.pi * 5 / 8 = Real.pi / 4 + Real.pi by ring, Real.cos_add_pi,
            Real.cos_pi_div_four, show 2 * -(Real.sqrt 2 / 2) = -Real.sqrt 2 by ring,
            abs_neg, abs_of_nonneg (by positivity)]
        · rw [show 2 * Real.pi * 7 / 8 = -(Real.pi / 4) + 2 * Real.pi by ring,
            Real.cos_add_two_pi, Real.cos_neg, Real.cos_pi_div_four,
            mul_div_cancel₀ _ (by norm_num), abs_of_nonneg (by positivity)]
      linarith [abs_add_le (1 : ℝ) (2 * Real.cos (2 * Real.pi * ((u : ZMod 8).val : ℝ) / 8)),
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)]
    have he8_lt : exc8 < 4 * Real.cos (2 * Real.pi / 7) := by
      rw [exc8_def]
      have hs2 : Real.sqrt 2 < 1.42 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
      have hcos : (2.46 : ℝ) < 4 * Real.cos (2 * Real.pi / 7) := by
        rw [show 2 * Real.pi / 7 = 2 * (Real.pi / 7) by ring, Real.cos_two_mul]
        have hpi : Real.pi < 3.1416 := Real.pi_lt_d4
        have hlb := Real.one_sub_sq_div_two_le_cos (x := Real.pi / 7)
        have hsq : (Real.pi / 7) ^ 2 < (0.449 : ℝ) ^ 2 := by nlinarith [Real.pi_pos]
        have hc : (0.899 : ℝ) < Real.cos (Real.pi / 7) := by linarith
        nlinarith
      linarith
    exact hle.trans_lt he8_lt
  have hnot_conj : ¬ IsGaloisConjugate (-(exc8 : ℂ)) (exc8 : ℂ) := by
    intro hconj
    let P : Polynomial ℚ := Polynomial.X ^ 2 - 2 * Polynomial.X - 1
    have hP0 : Polynomial.aeval (exc8 : ℂ) P = 0 := by
      simp only [P, map_sub, map_pow, map_mul, map_ofNat, map_one, Polynomial.aeval_X]
      rw [exc8_def]; push_cast
      have hsq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
        norm_cast; exact Real.sq_sqrt (by norm_num)
      linear_combination hsq
    have hdvd : minpoly ℚ (exc8 : ℂ) ∣ P := minpoly.dvd ℚ (exc8 : ℂ) hP0
    rw [← (isGaloisConjugate_iff.mp hconj).right] at hdvd
    obtain ⟨q, hq⟩ := hdvd
    have hPneg : Polynomial.aeval (-(exc8 : ℂ)) P = 0 := by
      rw [hq, map_mul, minpoly.aeval, zero_mul]
    simp only [P, map_sub, map_pow, map_mul, map_ofNat, map_one, Polynomial.aeval_X] at hPneg
    have hre := congr_arg Complex.re hPneg
    simp only [Complex.zero_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.re_ofNat,
      Complex.im_ofNat, sq, sub_zero, zero_mul] at hre
    rw [exc8_def] at hre
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    nlinarith
  exact ⟨hβ_ci, hβ_real, hβ_num, hβ_house, hnot_conj⟩

end Papers.arxiv_1004_0665
