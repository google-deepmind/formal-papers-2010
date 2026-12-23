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

public import Papers.arxiv_1004_0665.VanishingSums.RealSums

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum

/-!
# Real sums of five roots of unity: the 10-term cases

This file continues the proof of Lemma 4.1.3 of Calegari, Morrison, Snyder (arXiv:1004.0665v2).
Let `β = ∑ i, ξ i` be a real sum of five roots of unity for which the 10-term vanishing sum
`∑ i, ξ i + ∑ i, -(ξ i)⁻¹ = 0` is primitive. By Theorem 4.1.2
(`minimalVanishing_even_le_ten_cosetSplit`) this sum is, up to rotation, either `vanishingSum10a`
or a seven-coset split. Both cases are treated here, following the pairing argument set up in
`VanishingSums/RealSums.lean`.

## Main results

* `real_case_vanishingSum10a`: in the case of `vanishingSum10a`, `β` is Galois conjugate to
  `gamma10a1` or `gamma10a2`.
* `real_case_sevenCosetSplit`: in the seven-coset-split case, if `numRoots β = 5` then `β` is
  Galois conjugate to `gamma8d` or `gamma8e` (items (8d), (8e) of Lemma 4.1.3).
* `isGaloisConjugate_gamma10a1_neg`, `isGaloisConjugate_gamma10a2_neg`: `gamma10a1` and
  `gamma10a2` are Galois conjugate to their negatives.
* `isGaloisConjugate_eta3_add_symm`: the family of item (8a), numbers Galois conjugate to
  `eta3 + ω + ω⁻¹`, is closed under replacing `eta3` by a Galois conjugate.
-/

public section

open scoped BigOperators ComplexConjugate Real
open Complex

namespace Papers.arxiv_1004_0665

/-! ### Galois conjugacy lemmas for `gamma10a1`, `gamma10a2` and `eta3 + ω + ω⁻¹` -/

/-- `gamma10a1` is Galois conjugate to `-gamma10a1`. -/
lemma isGaloisConjugate_gamma10a1_neg : IsGaloisConjugate gamma10a1 (-gamma10a1) := by
  have h140 : gamma10a1 = zeta 140 ^ 55 + zeta 140 ^ 75 + zeta 140 ^ 95 +
      zeta 140 ^ 133 + zeta 140 ^ 21 := by
    rw [gamma10a1_def]
    have hz4 : zeta 4 = zeta 140 ^ 35 :=
      zeta_eq_zeta_mul_pow (d := 4) (k := 35) (by norm_num) (by norm_num)
    have hz7 : zeta 7 = zeta 140 ^ 20 :=
      zeta_eq_zeta_mul_pow (d := 7) (k := 20) (by norm_num) (by norm_num)
    have hz5 : zeta 5 = zeta 140 ^ 28 :=
      zeta_eq_zeta_mul_pow (d := 5) (k := 28) (by norm_num) (by norm_num)
    have hm1 : (-1 : ℂ) = zeta 140 ^ 70 := neg_one_eq_zeta_even 70 (by norm_num)
    calc zeta 4 * (zeta 7 + zeta 7 ^ 2 + zeta 7 ^ 3 - zeta 5 - zeta 5 ^ 2)
        = zeta 4 * zeta 7 + zeta 4 * zeta 7 ^ 2 + zeta 4 * zeta 7 ^ 3 +
          (zeta 4 * (-1) * zeta 5) + (zeta 4 * (-1) * zeta 5 ^ 2) := by ring
      _ = zeta 140 ^ 55 + zeta 140 ^ 75 + zeta 140 ^ 95 +
          zeta 140 ^ 133 + zeta 140 ^ 21 := by
          simp only [hz4, hz7, hz5, hm1, ← pow_mul, zeta_mul_zeta_pow]
  have halg : IsAlgebraic ℚ gamma10a1 := by
    rw [h140]
    exact (((((isCyclotomicInt_zeta_pow 140 (by norm_num) 55).add
      (isCyclotomicInt_zeta_pow 140 (by norm_num) 75)).add
      (isCyclotomicInt_zeta_pow 140 (by norm_num) 95)).add
      (isCyclotomicInt_zeta_pow 140 (by norm_num) 133)).add
      (isCyclotomicInt_zeta_pow 140 (by norm_num) 21)).isAlgebraic
  refine isGaloisConjugate_of_unit (N := 140) 71 (by decide) halg ?_
  rw [h140, map_add, map_add, map_add, map_add, cyclotomicRingHom_zeta_pow,
    cyclotomicRingHom_zeta_pow, cyclotomicRingHom_zeta_pow, cyclotomicRingHom_zeta_pow,
    cyclotomicRingHom_zeta_pow]
  have hu : ((ZMod.unitOfCoprime 71 (by decide : Nat.Coprime 71 140) : ZMod 140)).val = 71 := by
    decide
  rw [hu]
  have hm1 : (-1 : ℂ) = zeta 140 ^ 70 := neg_one_eq_zeta_even 70 (by norm_num)
  have hneg : ∀ k : ℕ, -(zeta 140 ^ k) = zeta 140 ^ ((70 + k) % 140) := fun k => by
    calc -(zeta 140 ^ k) = (-1 : ℂ) * zeta 140 ^ k := by ring
      _ = zeta 140 ^ 70 * zeta 140 ^ k := by rw [hm1]
      _ = zeta 140 ^ ((70 + k) % 140) := zeta_mul_zeta_pow
  rw [neg_add, neg_add, neg_add, neg_add, hneg 55, hneg 75, hneg 95, hneg 133, hneg 21]

/-- `gamma10a2` is Galois conjugate to `-gamma10a2`. -/
lemma isGaloisConjugate_gamma10a2_neg : IsGaloisConjugate gamma10a2 (-gamma10a2) := by
  have h140 : gamma10a2 = zeta 140 ^ 55 + zeta 140 ^ 75 + zeta 140 ^ 115 +
      zeta 140 ^ 133 + zeta 140 ^ 21 := by
    rw [gamma10a2_def]
    have hz4 : zeta 4 = zeta 140 ^ 35 :=
      zeta_eq_zeta_mul_pow (d := 4) (k := 35) (by norm_num) (by norm_num)
    have hz7 : zeta 7 = zeta 140 ^ 20 :=
      zeta_eq_zeta_mul_pow (d := 7) (k := 20) (by norm_num) (by norm_num)
    have hz5 : zeta 5 = zeta 140 ^ 28 :=
      zeta_eq_zeta_mul_pow (d := 5) (k := 28) (by norm_num) (by norm_num)
    have hm1 : (-1 : ℂ) = zeta 140 ^ 70 := neg_one_eq_zeta_even 70 (by norm_num)
    calc zeta 4 * (zeta 7 + zeta 7 ^ 2 + zeta 7 ^ 4 - zeta 5 - zeta 5 ^ 2)
        = zeta 4 * zeta 7 + zeta 4 * zeta 7 ^ 2 + zeta 4 * zeta 7 ^ 4 +
          (zeta 4 * (-1) * zeta 5) + (zeta 4 * (-1) * zeta 5 ^ 2) := by ring
      _ = zeta 140 ^ 55 + zeta 140 ^ 75 + zeta 140 ^ 115 +
          zeta 140 ^ 133 + zeta 140 ^ 21 := by
          simp only [hz4, hz7, hz5, hm1, ← pow_mul, zeta_mul_zeta_pow]
  have halg : IsAlgebraic ℚ gamma10a2 := by
    rw [h140]
    exact (((((isCyclotomicInt_zeta_pow 140 (by norm_num) 55).add
      (isCyclotomicInt_zeta_pow 140 (by norm_num) 75)).add
      (isCyclotomicInt_zeta_pow 140 (by norm_num) 115)).add
      (isCyclotomicInt_zeta_pow 140 (by norm_num) 133)).add
      (isCyclotomicInt_zeta_pow 140 (by norm_num) 21)).isAlgebraic
  refine isGaloisConjugate_of_unit (N := 140) 71 (by decide) halg ?_
  rw [h140, map_add, map_add, map_add, map_add, cyclotomicRingHom_zeta_pow,
    cyclotomicRingHom_zeta_pow, cyclotomicRingHom_zeta_pow, cyclotomicRingHom_zeta_pow,
    cyclotomicRingHom_zeta_pow]
  have hu : ((ZMod.unitOfCoprime 71 (by decide : Nat.Coprime 71 140) : ZMod 140)).val = 71 := by
    decide
  rw [hu]
  have hm1 : (-1 : ℂ) = zeta 140 ^ 70 := neg_one_eq_zeta_even 70 (by norm_num)
  have hneg : ∀ k : ℕ, -(zeta 140 ^ k) = zeta 140 ^ ((70 + k) % 140) := fun k => by
    calc -(zeta 140 ^ k) = (-1 : ℂ) * zeta 140 ^ k := by ring
      _ = zeta 140 ^ 70 * zeta 140 ^ k := by rw [hm1]
      _ = zeta 140 ^ ((70 + k) % 140) := zeta_mul_zeta_pow
  rw [neg_add, neg_add, neg_add, neg_add, hneg 55, hneg 75, hneg 115, hneg 133, hneg 21]

/-- If `γ` is Galois conjugate to `eta3` and `ω` is a root of unity, then `γ + ω + ω⁻¹` is
Galois conjugate to `eta3 + ω' + ω'⁻¹` for some root of unity `ω'`. -/
lemma isGaloisConjugate_eta3_add_symm {γ ω : ℂ} (hγ : IsGaloisConjugate γ eta3)
    (hω : IsRootOfUnity ω) :
    ∃ ω' : ℂ, IsRootOfUnity ω' ∧ IsGaloisConjugate (γ + ω + ω⁻¹) (eta3 + ω' + ω'⁻¹) := by
  rcases isRootOfUnity_iff.mp hω with ⟨m, hm, hωm⟩
  let N : ℕ := 60 * m
  have hN : 0 < N := Nat.mul_pos (by norm_num) hm
  have : NeZero N := ⟨hN.ne'⟩
  have heta_mem : eta3 ∈ Complex.cyclotomicIntermediateField N := by
    have h60 : eta3 ∈ Complex.cyclotomicIntermediateField 60 := by
      rw [eta3_def]
      have h1 : zeta 12 = zeta 60 ^ 5 :=
        zeta_eq_zeta_mul_pow (d := 12) (k := 5) (by norm_num) (by norm_num)
      have h2 : zeta 20 = zeta 60 ^ 3 :=
        zeta_eq_zeta_mul_pow (d := 20) (k := 3) (by norm_num) (by norm_num)
      rw [h1, h2]
      exact add_mem (add_mem
        (pow_mem (Complex.mem_cyclotomicIntermediateField_of_pow_eq_one (zeta_pow_self 60)) 5)
        (pow_mem (Complex.mem_cyclotomicIntermediateField_of_pow_eq_one (zeta_pow_self 60)) 3))
        (pow_mem
          (pow_mem (Complex.mem_cyclotomicIntermediateField_of_pow_eq_one (zeta_pow_self 60)) 3) 17)
    exact Complex.cyclotomicIntermediateField_le_of_dvd (Nat.mul_pos (by norm_num) hm).ne'
      (dvd_mul_right 60 m) h60
  have hγ_mem_conj : γ ∈ conjFinset eta3 :=
    (mem_conjFinset_iff hγ.isAlgebraic_right).mpr hγ.symm.mem_rootSet
  rw [← image_cyclotomicRingHom_eq_conjFinset heta_mem] at hγ_mem_conj
  rcases Finset.mem_image.mp hγ_mem_conj with ⟨u, -, hu⟩
  let σ := Complex.cyclotomicRingHom N u⁻¹
  have hσ_γ : σ γ = eta3 := by
    have heta_N : eta3 = zeta N ^ (5 * m) + zeta N ^ (3 * m) + zeta N ^ (51 * m) := by
      rw [eta3_def]
      have h12 : zeta 12 = zeta N ^ (5 * m) := by
        have h := zeta_eq_zeta_mul_pow (d := 12) (k := 5 * m) (by norm_num)
          (Nat.mul_pos (by norm_num) hm)
        rwa [show 12 * (5 * m) = N by dsimp only [N]; ring] at h
      have h20 : zeta 20 = zeta N ^ (3 * m) := by
        have h := zeta_eq_zeta_mul_pow (d := 20) (k := 3 * m) (by norm_num)
          (Nat.mul_pos (by norm_num) hm)
        rwa [show 20 * (3 * m) = N by dsimp only [N]; ring] at h
      rw [h12, h20, ← pow_mul]; congr 2; ring
    have hpow_inv : ∀ k : ℕ, σ (Complex.cyclotomicRingHom N u (zeta N ^ k)) = zeta N ^ k := by
      intro k
      dsimp only [σ]
      rw [cyclotomicRingHom_zeta_pow, cyclotomicRingHom_zeta_pow]
      have hmul_val : ((u⁻¹ : (ZMod N)ˣ) : ZMod N).val * ((u : (ZMod N)ˣ) : ZMod N).val % N =
          1 % N := by
        have h1 : ((((u⁻¹ : (ZMod N)ˣ) : ZMod N).val * ((u : (ZMod N)ˣ) : ZMod N).val : ℕ) :
            ZMod N) = ((1 : ℕ) : ZMod N) := by
          rw [Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, Nat.cast_one,
            ← Units.val_mul, inv_mul_cancel, Units.val_one]
        have h2 := congr_arg ZMod.val h1
        simpa only [ZMod.val_natCast] using h2
      have hmod : ((u⁻¹ : (ZMod N)ˣ) : ZMod N).val * (((u : (ZMod N)ˣ) : ZMod N).val * k % N) % N =
          k % N := by
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← mul_assoc, Nat.mul_mod, hmul_val,
          ← Nat.mul_mod, one_mul]
      rw [hmod, ← zeta_pow_mod]
    rw [← hu, heta_N, map_add, map_add, map_add, map_add, hpow_inv, hpow_inv, hpow_inv]
  refine ⟨σ ω, ?_, ?_⟩
  · refine isRootOfUnity_iff.mpr ⟨m, hm, ?_⟩
    rw [← map_pow, hωm, map_one]
  · have halg : IsAlgebraic ℚ (γ + ω + ω⁻¹) :=
      ((isGaloisConjugate_iff.mp hγ).left.add (IsCyclotomicInt.of_isRootOfUnity hω).isAlgebraic).add
        (IsCyclotomicInt.of_isRootOfUnity hω.inv).isAlgebraic
    have hmap : σ (γ + ω + ω⁻¹) = eta3 + σ ω + (σ ω)⁻¹ := by
      rw [map_add, map_add, map_inv₀, hσ_γ]
    rw [← hmap]
    exact isGaloisConjugate_cyclotomicRingHom u⁻¹ halg

/-! ### The 10-term sum `vanishingSum10a` -/

/-- If the numbers `ρ * ξ i` and `-(ρ * (ξ i)⁻¹)`, `i : Fin 5`, are the terms of
`vanishingSum10a`, then `-ρ² = 1`. -/
private lemma tenTerm_vanishingSum10a_neg_rho_sq_eq_one {ξ : Fin 5 → ℂ}
    (hξ : ∀ i, IsRootOfUnity (ξ i))
    {ρ : ℂ} (hρ : IsRootOfUnity ρ)
    (hm : (Finset.univ.val.map fun i => ρ * ξ i) +
          (Finset.univ.val.map fun i => -(ρ * (ξ i)⁻¹)) =
          ↑([zeta 7, zeta 7 ^ 2, zeta 7 ^ 3, zeta 7 ^ 4, zeta 7 ^ 5, zeta 7 ^ 6,
             zeta 10, zeta 10 ^ 3, zeta 10 ^ 7, zeta 10 ^ 9] : List ℂ)) :
    -(ρ ^ 2) = 1 := by
  have hc5 : (-(ρ ^ 2)) ^ 5 = 1 := by
    have hp := prod_eq_of_pairing hξ hm
    rw [Multiset.prod_coe] at hp
    simp only [List.prod_cons, List.prod_nil, mul_one] at hp
    have h1 : zeta 7 * (zeta 7 ^ 2 * (zeta 7 ^ 3 * (zeta 7 ^ 4 * (zeta 7 ^ 5 * (zeta 7 ^ 6 *
        (zeta 10 * (zeta 10 ^ 3 * (zeta 10 ^ 7 * zeta 10 ^ 9)))))))) = 1 := by
      calc zeta 7 * (zeta 7 ^ 2 * (zeta 7 ^ 3 * (zeta 7 ^ 4 * (zeta 7 ^ 5 * (zeta 7 ^ 6 *
              (zeta 10 * (zeta 10 ^ 3 * (zeta 10 ^ 7 * zeta 10 ^ 9))))))))
          = (zeta 7 ^ 7) ^ 3 * (zeta 10 ^ 10) ^ 2 := by ring
        _ = 1 := by rw [zeta_pow_self, zeta_pow_self]; ring
    exact hp.symm.trans h1
  have hmem : (-(ρ ^ 2)) * (zeta 7)⁻¹ ∈
      (↑([zeta 7, zeta 7 ^ 2, zeta 7 ^ 3, zeta 7 ^ 4, zeta 7 ^ 5, zeta 7 ^ 6,
          zeta 10, zeta 10 ^ 3, zeta 10 ^ 7, zeta 10 ^ 9] : List ℂ) : Multiset ℂ) :=
    mul_inv_mem_of_pairing hξ hρ hm (by simp)
  simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hmem
  have h7_to_1 : ∀ y : ℂ, y ^ 7 = 1 → (-(ρ ^ 2)) * (zeta 7)⁻¹ = y → -(ρ ^ 2) = 1 := by
    intro y hy7 hy
    have hc_eq : -(ρ ^ 2) = y * zeta 7 := by
      have := congr_arg (· * zeta 7) hy
      simpa [mul_assoc, inv_mul_cancel₀ (zeta_ne_zero 7)] using this
    have hc7 : (-(ρ ^ 2)) ^ 7 = 1 := by rw [hc_eq, mul_pow, hy7, zeta_pow_self, one_mul]
    have h15 : (-(ρ ^ 2)) ^ 15 = 1 := by
      calc (-(ρ ^ 2)) ^ 15 = ((-(ρ ^ 2)) ^ 5) ^ 3 := by ring
        _ = 1 := by rw [hc5, one_pow]
    have h14 : (-(ρ ^ 2)) ^ 14 = 1 := by
      calc (-(ρ ^ 2)) ^ 14 = ((-(ρ ^ 2)) ^ 7) ^ 2 := by ring
        _ = 1 := by rw [hc7, one_pow]
    have h1 : (-(ρ ^ 2)) ^ 14 * (-(ρ ^ 2)) = (-(ρ ^ 2)) ^ 15 := by ring
    rw [h14, one_mul, h15] at h1; exact h1
  have h10_imp : ∀ y : ℂ, y ^ 10 = 1 → (-(ρ ^ 2)) * (zeta 7)⁻¹ = y → False := by
    intro y hy10 hy
    have hc_eq : -(ρ ^ 2) = y * zeta 7 := by
      have := congr_arg (· * zeta 7) hy
      simpa [mul_assoc, inv_mul_cancel₀ (zeta_ne_zero 7)] using this
    have h1 : (y * zeta 7) ^ 10 = 1 := by
      calc (y * zeta 7) ^ 10 = ((-(ρ ^ 2)) ^ 5) ^ 2 := by rw [hc_eq]; ring
        _ = 1 := by rw [hc5, one_pow]
    rw [mul_pow, hy10, one_mul] at h1
    have hdvd := (isPrimitiveRoot_zeta (by norm_num : 0 < 7)).dvd_of_pow_eq_one 10 h1
    norm_num at hdvd
  have hz7k : ∀ k : ℕ, (zeta 7 ^ k) ^ 7 = 1 := fun k => by
    rw [← pow_mul, mul_comm, pow_mul, zeta_pow_self, one_pow]
  have hz10k : ∀ k : ℕ, (zeta 10 ^ k) ^ 10 = 1 := fun k => by
    rw [← pow_mul, mul_comm, pow_mul, zeta_pow_self, one_pow]
  rcases hmem with h | h | h | h | h | h | h | h | h | h
  · exact h7_to_1 _ (zeta_pow_self 7) h
  · exact h7_to_1 _ (hz7k 2) h
  · exact h7_to_1 _ (hz7k 3) h
  · exact h7_to_1 _ (hz7k 4) h
  · exact h7_to_1 _ (hz7k 5) h
  · exact h7_to_1 _ (hz7k 6) h
  · exact absurd h (h10_imp _ (zeta_pow_self 10))
  · exact absurd h (h10_imp _ (hz10k 3))
  · exact absurd h (h10_imp _ (hz10k 7))
  · exact absurd h (h10_imp _ (hz10k 9))

/-- Two sums of five powers of `ζ_N` are Galois conjugate if multiplying the exponents of the first
by a unit `u` modulo `N` gives the exponents of the second. -/
private lemma tenTerm_zeta_five_conj {N : ℕ} (hN : 0 < N) [NeZero N]
    (e0 e1 e2 e3 e4 t0 t1 t2 t3 t4 u : ℕ) (hcop : Nat.Coprime u N)
    (hm_eq : ([u * e0 % N, u * e1 % N, u * e2 % N, u * e3 % N, u * e4 % N] : Multiset ℕ) =
      ↑([t0, t1, t2, t3, t4] : List ℕ)) :
    IsGaloisConjugate
      (zeta N ^ e0 + zeta N ^ e1 + zeta N ^ e2 + zeta N ^ e3 + zeta N ^ e4)
      (zeta N ^ t0 + zeta N ^ t1 + zeta N ^ t2 + zeta N ^ t3 + zeta N ^ t4) := by
  have halg : IsAlgebraic ℚ (zeta N ^ e0 + zeta N ^ e1 + zeta N ^ e2 +
      zeta N ^ e3 + zeta N ^ e4) :=
    (((((isCyclotomicInt_zeta_pow N hN e0).add (isCyclotomicInt_zeta_pow N hN e1)).add
      (isCyclotomicInt_zeta_pow N hN e2)).add (isCyclotomicInt_zeta_pow N hN e3)).add
      (isCyclotomicInt_zeta_pow N hN e4)).isAlgebraic
  refine isGaloisConjugate_of_unit (N := N) u hcop halg ?_
  rw [map_add, map_add, map_add, map_add, cyclotomicRingHom_zeta_pow,
    cyclotomicRingHom_zeta_pow, cyclotomicRingHom_zeta_pow, cyclotomicRingHom_zeta_pow,
    cyclotomicRingHom_zeta_pow]
  have hu : ((ZMod.unitOfCoprime u hcop : ZMod N)).val = u % N := by
    simp [ZMod.unitOfCoprime, ZMod.val_natCast]
  rw [hu, Nat.mod_mul_mod, Nat.mod_mul_mod, Nat.mod_mul_mod, Nat.mod_mul_mod, Nat.mod_mul_mod]
  have hsum := congr_arg (fun m : Multiset ℕ => (m.map fun k => zeta N ^ k).sum) hm_eq
  simpa only [Multiset.map_coe, List.map_cons, List.map_nil, Multiset.sum_coe,
    List.sum_cons, List.sum_nil, add_zero, add_assoc] using hsum

private lemma tenTerm_vanishingSum10a_b34_true (b0 b1 b2 : Bool) :
    IsGaloisConjugate (zeta 140 ^ ((35 + if b0 then 20 else 120) % 140) +
      zeta 140 ^ ((35 + if b1 then 40 else 100) % 140) +
      zeta 140 ^ ((35 + if b2 then 60 else 80) % 140) +
      zeta 140 ^ 133 + zeta 140 ^ 21) gamma10a1 ∨
    IsGaloisConjugate (zeta 140 ^ ((35 + if b0 then 20 else 120) % 140) +
      zeta 140 ^ ((35 + if b1 then 40 else 100) % 140) +
      zeta 140 ^ ((35 + if b2 then 60 else 80) % 140) +
      zeta 140 ^ 133 + zeta 140 ^ 21) gamma10a2 := by
  have hz4 : zeta 4 = zeta 140 ^ 35 :=
    zeta_eq_zeta_mul_pow (d := 4) (k := 35) (by norm_num) (by norm_num)
  have hz7 : zeta 7 = zeta 140 ^ 20 :=
    zeta_eq_zeta_mul_pow (d := 7) (k := 20) (by norm_num) (by norm_num)
  have hz5 : zeta 5 = zeta 140 ^ 28 :=
    zeta_eq_zeta_mul_pow (d := 5) (k := 28) (by norm_num) (by norm_num)
  have hm1 : (-1 : ℂ) = zeta 140 ^ 70 := neg_one_eq_zeta_even 70 (by norm_num)
  have hg1 : gamma10a1 = zeta 140 ^ 55 + zeta 140 ^ 75 + zeta 140 ^ 95 +
      zeta 140 ^ 133 + zeta 140 ^ 21 := by
    rw [gamma10a1_def]
    calc zeta 4 * (zeta 7 + zeta 7 ^ 2 + zeta 7 ^ 3 - zeta 5 - zeta 5 ^ 2)
        = zeta 4 * zeta 7 + zeta 4 * zeta 7 ^ 2 + zeta 4 * zeta 7 ^ 3 +
          (zeta 4 * (-1) * zeta 5) + (zeta 4 * (-1) * zeta 5 ^ 2) := by ring
      _ = _ := by simp only [hz4, hz7, hz5, hm1, ← pow_mul, zeta_mul_zeta_pow]
  have hg2 : gamma10a2 = zeta 140 ^ 55 + zeta 140 ^ 75 + zeta 140 ^ 115 +
      zeta 140 ^ 133 + zeta 140 ^ 21 := by
    rw [gamma10a2_def]
    calc zeta 4 * (zeta 7 + zeta 7 ^ 2 + zeta 7 ^ 4 - zeta 5 - zeta 5 ^ 2)
        = zeta 4 * zeta 7 + zeta 4 * zeta 7 ^ 2 + zeta 4 * zeta 7 ^ 4 +
          (zeta 4 * (-1) * zeta 5) + (zeta 4 * (-1) * zeta 5 ^ 2) := by ring
      _ = _ := by simp only [hz4, hz7, hz5, hm1, ← pow_mul, zeta_mul_zeta_pow]
  have h4 : ∀ (c1 c2 : Bool),
      IsGaloisConjugate (zeta 140 ^ 55 +
        zeta 140 ^ ((35 + if c1 then 40 else 100) % 140) +
        zeta 140 ^ ((35 + if c2 then 60 else 80) % 140) +
        zeta 140 ^ 133 + zeta 140 ^ 21) gamma10a1 ∨
      IsGaloisConjugate (zeta 140 ^ 55 +
        zeta 140 ^ ((35 + if c1 then 40 else 100) % 140) +
        zeta 140 ^ ((35 + if c2 then 60 else 80) % 140) +
        zeta 140 ^ 133 + zeta 140 ^ 21) gamma10a2 := fun c1 c2 => by
    rw [hg1, hg2]; cases c1 <;> cases c2
    · exact Or.inl (tenTerm_zeta_five_conj (by norm_num) _ _ _ _ _ _ _ _ _ _ 121
        (by decide) (by decide))
    · exact Or.inl (tenTerm_zeta_five_conj (by norm_num) _ _ _ _ _ _ _ _ _ _ 101
        (by decide) (by decide))
    · exact Or.inr (tenTerm_zeta_five_conj (by norm_num) _ _ _ _ _ _ _ _ _ _ 1
        (by decide) (by decide))
    · exact Or.inl (tenTerm_zeta_five_conj (by norm_num) _ _ _ _ _ _ _ _ _ _ 1
        (by decide) (by decide))
  cases b0
  · have hconj : IsGaloisConjugate
        (zeta 140 ^ ((35 + 120) % 140) +
          zeta 140 ^ ((35 + if b1 then 40 else 100) % 140) +
          zeta 140 ^ ((35 + if b2 then 60 else 80) % 140) +
          zeta 140 ^ 133 + zeta 140 ^ 21)
        (zeta 140 ^ 55 +
          zeta 140 ^ ((35 + if !b1 then 40 else 100) % 140) +
          zeta 140 ^ ((35 + if !b2 then 60 else 80) % 140) +
          zeta 140 ^ 133 + zeta 140 ^ 21) := by
      cases b1 <;> cases b2 <;>
        exact tenTerm_zeta_five_conj (by norm_num) _ _ _ _ _ _ _ _ _ _ 41 (by decide) (by decide)
    rcases h4 (!b1) (!b2) with h | h
    · exact Or.inl (hconj.trans h)
    · exact Or.inr (hconj.trans h)
  · exact h4 b1 b2

/-- Each of the numbers `ζ₄ (ζ₇^{±1} + ζ₇^{±2} + ζ₇^{±3} + ζ₁₀^{±3} + ζ₁₀^{±1})` is Galois conjugate
to `gamma10a1` or to `gamma10a2`. -/
private lemma tenTerm_vanishingSum10a_sign_choices (b0 b1 b2 b3 b4 : Bool) :
    IsGaloisConjugate (zeta 4 * ((if b0 then zeta 7 else zeta 7 ^ 6) +
      (if b1 then zeta 7 ^ 2 else zeta 7 ^ 5) + (if b2 then zeta 7 ^ 3 else zeta 7 ^ 4) +
      (if b3 then zeta 10 ^ 7 else zeta 10 ^ 3) + (if b4 then zeta 10 ^ 9 else zeta 10)))
      gamma10a1 ∨
    IsGaloisConjugate (zeta 4 * ((if b0 then zeta 7 else zeta 7 ^ 6) +
      (if b1 then zeta 7 ^ 2 else zeta 7 ^ 5) + (if b2 then zeta 7 ^ 3 else zeta 7 ^ 4) +
      (if b3 then zeta 10 ^ 7 else zeta 10 ^ 3) + (if b4 then zeta 10 ^ 9 else zeta 10)))
      gamma10a2 := by
  have hz4 : zeta 4 = zeta 140 ^ 35 :=
    zeta_eq_zeta_mul_pow (d := 4) (k := 35) (by norm_num) (by norm_num)
  have hz7 : zeta 7 = zeta 140 ^ 20 :=
    zeta_eq_zeta_mul_pow (d := 7) (k := 20) (by norm_num) (by norm_num)
  have hz10 : zeta 10 = zeta 140 ^ 14 :=
    zeta_eq_zeta_mul_pow (d := 10) (k := 14) (by norm_num) (by norm_num)
  have hsimp : zeta 4 * ((if b0 then zeta 7 else zeta 7 ^ 6) +
      (if b1 then zeta 7 ^ 2 else zeta 7 ^ 5) + (if b2 then zeta 7 ^ 3 else zeta 7 ^ 4) +
      (if b3 then zeta 10 ^ 7 else zeta 10 ^ 3) + (if b4 then zeta 10 ^ 9 else zeta 10)) =
      zeta 140 ^ ((35 + if b0 then 20 else 120) % 140) +
      zeta 140 ^ ((35 + if b1 then 40 else 100) % 140) +
      zeta 140 ^ ((35 + if b2 then 60 else 80) % 140) +
      zeta 140 ^ ((35 + if b3 then 98 else 42) % 140) +
      zeta 140 ^ ((35 + if b4 then 126 else 14) % 140) := by
    rw [mul_add, mul_add, mul_add, mul_add, hz4]
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;>
      simp only [↓reduceIte, Bool.false_eq_true, hz7, hz10, ← pow_mul, zeta_mul_zeta_pow]
  rw [hsimp]
  have hfix28 : ∀ (u : ℕ), u % 28 = 1 → ∀ e : ℕ, e % 5 = 0 → u * e % 140 = e % 140 := by
    intro u hu e he
    have h1 : 140 ∣ (u - 1) * e := by
      rcases (by omega : 28 ∣ u - 1) with ⟨q1, hq1⟩
      rcases Nat.dvd_of_mod_eq_zero he with ⟨q2, hq2⟩
      exact ⟨q1 * q2, by rw [hq1, hq2]; ring⟩
    have hsub : u * e = (u - 1) * e + e := by
      calc u * e = ((u - 1) + 1) * e := by rw [Nat.sub_add_cancel (by omega)]
        _ = (u - 1) * e + e := by ring
    rw [hsub, Nat.add_mod, Nat.mod_eq_zero_of_dvd h1, zero_add, Nat.mod_mod]
  have hconj_z5 : ∀ (u : ℕ) (hcop : Nat.Coprime u 140), u % 28 = 1 → ∀ (a3 a4 : ℕ),
      ([u * a3 % 140, u * a4 % 140] : Multiset ℕ) = ↑([133, 21] : List ℕ) →
      IsGaloisConjugate
        (zeta 140 ^ ((35 + if b0 then 20 else 120) % 140) +
          zeta 140 ^ ((35 + if b1 then 40 else 100) % 140) +
          zeta 140 ^ ((35 + if b2 then 60 else 80) % 140) + zeta 140 ^ a3 + zeta 140 ^ a4)
        (zeta 140 ^ ((35 + if b0 then 20 else 120) % 140) +
          zeta 140 ^ ((35 + if b1 then 40 else 100) % 140) +
          zeta 140 ^ ((35 + if b2 then 60 else 80) % 140) + zeta 140 ^ 133 + zeta 140 ^ 21) := by
    intro u hcop hu28 a3 a4 ha
    refine tenTerm_zeta_five_conj (by norm_num) _ _ _ a3 a4 _ _ _ 133 21 u hcop ?_
    have he0 : ((35 + if b0 then 20 else 120) % 140) % 5 = 0 := by cases b0 <;> decide
    have he1 : ((35 + if b1 then 40 else 100) % 140) % 5 = 0 := by cases b1 <;> decide
    have he2 : ((35 + if b2 then 60 else 80) % 140) % 5 = 0 := by cases b2 <;> decide
    rw [hfix28 u hu28 _ he0, hfix28 u hu28 _ he1, hfix28 u hu28 _ he2,
      Nat.mod_mod, Nat.mod_mod, Nat.mod_mod]
    have hsplit : ∀ (x0 x1 x2 y3 y4 : ℕ),
        (([x0, x1, x2, y3, y4] : List ℕ) : Multiset ℕ) =
          ↑([x0, x1, x2] : List ℕ) + ↑([y3, y4] : List ℕ) := fun _ _ _ _ _ => rfl
    rw [hsplit, hsplit, ha]
  have hconj : IsGaloisConjugate
      (zeta 140 ^ ((35 + if b0 then 20 else 120) % 140) +
        zeta 140 ^ ((35 + if b1 then 40 else 100) % 140) +
        zeta 140 ^ ((35 + if b2 then 60 else 80) % 140) +
        zeta 140 ^ ((35 + if b3 then 98 else 42) % 140) +
        zeta 140 ^ ((35 + if b4 then 126 else 14) % 140))
      (zeta 140 ^ ((35 + if b0 then 20 else 120) % 140) +
        zeta 140 ^ ((35 + if b1 then 40 else 100) % 140) +
        zeta 140 ^ ((35 + if b2 then 60 else 80) % 140) + zeta 140 ^ 133 + zeta 140 ^ 21) := by
    cases b3 <;> cases b4
    · exact hconj_z5 29 (by decide) (by decide) _ _ (by decide)
    · exact hconj_z5 113 (by decide) (by decide) _ _ (by decide)
    · exact hconj_z5 57 (by decide) (by decide) _ _ (by decide)
    · exact hconj_z5 1 (by decide) (by decide) _ _ (by decide)
  rcases tenTerm_vanishingSum10a_b34_true b0 b1 b2 with h | h
  · exact Or.inl (hconj.trans h)
  · exact Or.inr (hconj.trans h)

/-- The first 10-term case of Lemma 4.1.3. Let `ξ i`, `i : Fin 5`, be roots of unity such that,
for some root of unity `ρ`, the ten numbers `ρ * ξ i` and `-(ρ * (ξ i)⁻¹)` are the terms of
`vanishingSum10a`. Then `∑ i, ξ i` is Galois conjugate to `gamma10a1` or to `gamma10a2`.

The paper's proof reaches the same two Galois orbits, but they are missing from the paper's
statement of the lemma. -/
lemma real_case_vanishingSum10a {ξ : Fin 5 → ℂ} (hξ : ∀ i, IsRootOfUnity (ξ i))
    {ρ : ℂ} (hρ : IsRootOfUnity ρ)
    (hm : (Finset.univ.val.map fun i => ρ * ξ i) +
          (Finset.univ.val.map fun i => -(ρ * (ξ i)⁻¹)) =
          Finset.univ.val.map vanishingSum10a) :
    IsGaloisConjugate (∑ i, ξ i) gamma10a1 ∨ IsGaloisConjugate (∑ i, ξ i) gamma10a2 := by
  have hfin10 : (Finset.univ : Finset (Fin 10)).val =
      ↑([0, 1, 2, 3, 4, 5, 6, 7, 8, 9] : List (Fin 10)) := by decide
  have hS_list : Finset.univ.val.map vanishingSum10a =
      ↑([zeta 7, zeta 7 ^ 2, zeta 7 ^ 3, zeta 7 ^ 4, zeta 7 ^ 5, zeta 7 ^ 6,
         zeta 10, zeta 10 ^ 3, zeta 10 ^ 7, zeta 10 ^ 9] : List ℂ) := by
    rw [hfin10, vanishingSum10a_eq]; simp
  rw [hS_list] at hm
  have hc1 : -(ρ ^ 2) = 1 := tenTerm_vanishingSum10a_neg_rho_sq_eq_one hξ hρ hm
  let pairs : Fin 5 → ℂ × ℂ :=
    ![(zeta 7, zeta 7 ^ 6), (zeta 7 ^ 2, zeta 7 ^ 5), (zeta 7 ^ 3, zeta 7 ^ 4),
      (zeta 10 ^ 7, zeta 10 ^ 3), (zeta 10 ^ 9, zeta 10)]
  have hprod : ∀ j : Fin 5, (pairs j).fst * (pairs j).snd = 1 := by
    intro j; fin_cases j <;>
      simp only [pairs, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    · rw [← pow_succ']; exact zeta_pow_self 7
    · rw [← pow_add]; exact zeta_pow_self 7
    · rw [← pow_add]; exact zeta_pow_self 7
    · rw [← pow_add]; exact zeta_pow_self 10
    · rw [← pow_succ]; exact zeta_pow_self 10
  have hP_eq : (Finset.univ.val.map fun j : Fin 5 => (pairs j).fst) +
      (Finset.univ.val.map fun j : Fin 5 => (pairs j).snd) =
      ↑([zeta 7, zeta 7 ^ 2, zeta 7 ^ 3, zeta 7 ^ 4, zeta 7 ^ 5, zeta 7 ^ 6,
         zeta 10, zeta 10 ^ 3, zeta 10 ^ 7, zeta 10 ^ 9] : List ℂ) := by
    have hfin5 : (Finset.univ : Finset (Fin 5)).val = ↑([0, 1, 2, 3, 4] : List (Fin 5)) := by
      decide
    rw [hfin5]
    simp only [Multiset.map_coe, List.map_cons, List.map_nil, pairs, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    ext z; simp only [Multiset.count_add, Multiset.coe_count, List.count_cons, List.count_nil]
    ring
  have hnodup : ((Finset.univ.val.map fun j : Fin 5 => (pairs j).fst) +
      (Finset.univ.val.map fun j : Fin 5 => (pairs j).snd)).Nodup := by
    rw [hP_eq]
    have h7_70 : zeta 7 = zeta 70 ^ 10 :=
      zeta_eq_zeta_mul_pow (d := 7) (k := 10) (by norm_num) (by norm_num)
    have h10_70 : zeta 10 = zeta 70 ^ 7 :=
      zeta_eq_zeta_mul_pow (d := 10) (k := 7) (by norm_num) (by norm_num)
    have hconv : ([zeta 7, zeta 7 ^ 2, zeta 7 ^ 3, zeta 7 ^ 4, zeta 7 ^ 5, zeta 7 ^ 6,
        zeta 10, zeta 10 ^ 3, zeta 10 ^ 7, zeta 10 ^ 9] : List ℂ) =
        ([10, 20, 30, 40, 50, 60, 7, 21, 49, 63] : List ℕ).map (fun a => zeta 70 ^ a) := by
      simp only [List.map_cons, List.map_nil, h7_70, h10_70, ← pow_mul]
    rw [hconv, Multiset.coe_nodup]
    exact nodup_map_zeta_pow (N := 70) (by norm_num) (by decide) (by decide)
  obtain ⟨s, hs⟩ := multiset_pairing_choice hξ hc1 hprod hnodup (hm.trans hP_eq.symm)
  have hβ_eq : ∑ i : Fin 5, ξ i =
      ρ⁻¹ * ∑ j : Fin 5, if s j then (pairs j).fst else (pairs j).snd := by
    rw [← hs, ← Finset.mul_sum, ← mul_assoc, inv_mul_cancel₀ hρ.ne_zero, one_mul]
  conv_rhs at hβ_eq => rw [Fin.sum_univ_five]
  -- Evaluate `pairs` at indices `0..4`.
  change ∑ i : Fin 5, ξ i = ρ⁻¹ * ((if s 0 then zeta 7 else zeta 7 ^ 6) +
    (if s 1 then zeta 7 ^ 2 else zeta 7 ^ 5) + (if s 2 then zeta 7 ^ 3 else zeta 7 ^ 4) +
    (if s 3 then zeta 10 ^ 7 else zeta 10 ^ 3) + (if s 4 then zeta 10 ^ 9 else zeta 10)) at hβ_eq
  rw [hβ_eq]
  rcases inv_eq_pm_zeta4 hc1 with hρ4 | hρ4
  · rw [hρ4]; exact tenTerm_vanishingSum10a_sign_choices (s 0) (s 1) (s 2) (s 3) (s 4)
  · rw [hρ4, neg_mul]
    rcases tenTerm_vanishingSum10a_sign_choices (s 0) (s 1) (s 2) (s 3) (s 4) with h | h
    · exact Or.inl ((isGaloisConjugate_neg h).trans isGaloisConjugate_gamma10a1_neg.symm)
    · exact Or.inr ((isGaloisConjugate_neg h).trans isGaloisConjugate_gamma10a2_neg.symm)

/-! ### Seven-coset splits with ten terms -/

/-- A pairing with a seven-coset split can be rotated by a power of `ζ₇` so that the set `D'` of
doubled residues has three elements summing to `0` in `Fin 7`. -/
private lemma tenTerm_sevenSplit_shift {ξ : Fin 5 → ℂ} {D : Finset (Fin 7)} {ρ : ℂ}
    (hρ : IsRootOfUnity ρ)
    (hm : (Finset.univ.val.map fun i => ρ * ξ i) +
          (Finset.univ.val.map fun i => -(ρ * (ξ i)⁻¹)) =
          (D.val.map fun a => zeta 7 ^ a.val * zeta 6) +
          (D.val.map fun a => zeta 7 ^ a.val * zeta 6 ^ 5) +
          ((Finset.univ \ D).val.map fun a => zeta 7 ^ a.val)) :
    ∃ (D' : Finset (Fin 7)) (ρ' : ℂ),
      IsRootOfUnity ρ' ∧ D'.card = 3 ∧ ∑ a ∈ D', a = 0 ∧
      (Finset.univ.val.map fun i => ρ' * ξ i) +
      (Finset.univ.val.map fun i => -(ρ' * (ξ i)⁻¹)) =
      (D'.val.map fun a => zeta 7 ^ a.val * zeta 6) +
      (D'.val.map fun a => zeta 7 ^ a.val * zeta 6 ^ 5) +
      ((Finset.univ \ D').val.map fun a => zeta 7 ^ a.val) := by
  have hD3 : D.card = 3 := by
    have hcard := congr_arg Multiset.card hm
    simp only [Multiset.card_add, Multiset.card_map, Finset.card_val, Finset.card_univ,
      Fintype.card_fin] at hcard
    have hsdiff : (Finset.univ \ D).card = 7 - D.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ D), Finset.card_univ, Fintype.card_fin]
    have hle : D.card ≤ 7 := by simpa using Finset.card_le_univ D
    omega
  let c : Fin 7 := (2 : Fin 7) * ∑ a ∈ D, a
  let D' : Finset (Fin 7) := D.image (c + ·)
  let ρ' : ℂ := zeta 7 ^ c.val * ρ
  refine ⟨D', ρ', (isRootOfUnity_zeta_pow 7 (by norm_num) _).mul hρ, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ (add_right_injective c), hD3]
  · have hsum : ∑ a ∈ D', a = ∑ a ∈ D, (c + a) :=
      Finset.sum_image (fun _ _ _ _ h => add_right_injective c h)
    rw [hsum, Finset.sum_add_distrib, Finset.sum_const, hD3]
    dsimp only [c]; generalize hS : (∑ a ∈ D, a) = S; fin_cases S <;> decide
  · have hinj : Function.Injective (fun a : Fin 7 => c + a) := add_right_injective c
    have hmul := congr_arg (Multiset.map (fun z : ℂ => zeta 7 ^ c.val * z)) hm
    simp only [Multiset.map_add, Multiset.map_map, Function.comp_def] at hmul
    have hlhs : (Finset.univ.val.map fun i => ρ' * ξ i) +
        (Finset.univ.val.map fun i => -(ρ' * (ξ i)⁻¹)) =
        (Finset.univ.val.map fun i => zeta 7 ^ c.val * (ρ * ξ i)) +
        (Finset.univ.val.map fun i => zeta 7 ^ c.val * -(ρ * (ξ i)⁻¹)) := by
      congr 1
      · apply Multiset.map_congr rfl; intro i _; dsimp only [ρ']; ring
      · apply Multiset.map_congr rfl; intro i _; dsimp only [ρ']; ring
    rw [hlhs, hmul]
    have hsdiff : Finset.univ \ D' = (Finset.univ \ D).image (c + ·) := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, D', Finset.mem_image]
      constructor
      · intro hx; exact ⟨x - c, fun hD => hx ⟨x - c, hD, add_sub_cancel c x⟩, add_sub_cancel c x⟩
      · rintro ⟨a, ha, rfl⟩ ⟨b, hb, hcb⟩; exact ha (hinj hcb ▸ hb)
    have hsh : ∀ a : Fin 7, zeta 7 ^ c.val * zeta 7 ^ a.val = zeta 7 ^ (c + a).val := fun a => by
      rw [← pow_add, zeta_pow_mod, Fin.val_add]
    have h1 : (D.val.map fun a => zeta 7 ^ c.val * (zeta 7 ^ a.val * zeta 6)) =
        (D'.val.map fun a => zeta 7 ^ a.val * zeta 6) := by
      rw [Finset.image_val_of_injOn (fun _ _ _ _ h => hinj h), Multiset.map_map]
      apply Multiset.map_congr rfl; intro a _; dsimp only [Function.comp_def]
      rw [← mul_assoc, hsh]
    have h2 : (D.val.map fun a => zeta 7 ^ c.val * (zeta 7 ^ a.val * zeta 6 ^ 5)) =
        (D'.val.map fun a => zeta 7 ^ a.val * zeta 6 ^ 5) := by
      rw [Finset.image_val_of_injOn (fun _ _ _ _ h => hinj h), Multiset.map_map]
      apply Multiset.map_congr rfl; intro a _; dsimp only [Function.comp_def]
      rw [← mul_assoc, hsh]
    have h3 : ((Finset.univ \ D).val.map fun a => zeta 7 ^ c.val * zeta 7 ^ a.val) =
        ((Finset.univ \ D').val.map fun a => zeta 7 ^ a.val) := by
      rw [hsdiff, Finset.image_val_of_injOn (fun _ _ _ _ h => hinj h), Multiset.map_map]
      apply Multiset.map_congr rfl; intro a _; exact hsh a
    rw [h1, h2, h3]

/-- If the numbers `ρ' * ξ i` and `-(ρ' * (ξ i)⁻¹)`, `i : Fin 5`, are the terms of a seven-coset
split whose three doubled residues sum to `0`, then `-ρ'² = 1`. -/
private lemma tenTerm_sevenSplit_neg_rho_sq_eq_one {ξ : Fin 5 → ℂ} (hξ : ∀ i, IsRootOfUnity (ξ i))
    {D' : Finset (Fin 7)} {ρ' : ℂ} (hρ' : IsRootOfUnity ρ')
    (hD'3 : D'.card = 3) (hD'_sum : ∑ a ∈ D', a = 0)
    (hm' : (Finset.univ.val.map fun i => ρ' * ξ i) +
           (Finset.univ.val.map fun i => -(ρ' * (ξ i)⁻¹)) =
           (D'.val.map fun a => zeta 7 ^ a.val * zeta 6) +
           (D'.val.map fun a => zeta 7 ^ a.val * zeta 6 ^ 5) +
           ((Finset.univ \ D').val.map fun a => zeta 7 ^ a.val)) :
    -(ρ' ^ 2) = 1 := by
  let S : Multiset ℂ :=
    (D'.val.map fun a => zeta 7 ^ a.val * zeta 6) +
    (D'.val.map fun a => zeta 7 ^ a.val * zeta 6 ^ 5) +
    ((Finset.univ \ D').val.map fun a => zeta 7 ^ a.val)
  have hc5 : (-(ρ' ^ 2)) ^ 5 = 1 := by
    have hp := prod_eq_of_pairing hξ hm'
    have hSprod : S.prod = 1 := by
      dsimp only [S]
      rw [Multiset.prod_add, Multiset.prod_add]
      -- Express Multiset.prod over Finset.val as Finset.prod.
      change (∏ a ∈ D', zeta 7 ^ a.val * zeta 6) * (∏ a ∈ D', zeta 7 ^ a.val * zeta 6 ^ 5) *
          (∏ a ∈ Finset.univ \ D', zeta 7 ^ a.val) = 1
      rw [← Finset.prod_mul_distrib]
      have hpair : ∀ a : Fin 7, (zeta 7 ^ a.val * zeta 6) * (zeta 7 ^ a.val * zeta 6 ^ 5) =
          zeta 7 ^ a.val * zeta 7 ^ a.val := fun a => by
        calc (zeta 7 ^ a.val * zeta 6) * (zeta 7 ^ a.val * zeta 6 ^ 5)
            = zeta 7 ^ a.val * zeta 7 ^ a.val * zeta 6 ^ 6 := by ring
          _ = zeta 7 ^ a.val * zeta 7 ^ a.val := by rw [zeta_pow_self, mul_one]
      simp_rw [hpair, Finset.prod_mul_distrib]
      have hall : (∏ a ∈ D', zeta 7 ^ a.val) * (∏ a ∈ Finset.univ \ D', zeta 7 ^ a.val) =
          ∏ a : Fin 7, zeta 7 ^ a.val := by
        rw [mul_comm, Finset.prod_sdiff (Finset.subset_univ D')]
      rw [mul_assoc, hall]
      have hprod_sum : ∀ T : Finset (Fin 7),
          ∏ a ∈ T, zeta 7 ^ a.val = zeta 7 ^ (∑ a ∈ T, a).val := fun T => by
        induction T using Finset.cons_induction with
        | empty => simp
        | cons a s ha ih =>
          rw [Finset.prod_cons, Finset.sum_cons, ih, ← pow_add, zeta_pow_mod, Fin.val_add]
      rw [hprod_sum D', hD'_sum, Fin.val_zero, pow_zero, one_mul, hprod_sum Finset.univ]
      have huniv0 : (∑ a : Fin 7, a) = 0 := by decide
      rw [huniv0, Fin.val_zero, pow_zero]
    exact hp.symm.trans hSprod
  have hS_42 : ∀ z ∈ S, z ^ 42 = 1 := by
    intro z hz
    have h7 : ∀ k : ℕ, (zeta 7 ^ k) ^ 42 = 1 := fun k => by
      rw [← pow_mul, show k * 42 = 7 * (6 * k) by ring, pow_mul, zeta_pow_self, one_pow]
    have h6 : ∀ k : ℕ, (zeta 6 ^ k) ^ 42 = 1 := fun k => by
      rw [← pow_mul, show k * 42 = 6 * (7 * k) by ring, pow_mul, zeta_pow_self, one_pow]
    dsimp only [S] at hz; simp only [Multiset.mem_add, Multiset.mem_map] at hz
    rcases hz with (⟨a, _, rfl⟩ | ⟨a, _, rfl⟩) | ⟨a, _, rfl⟩
    · rw [mul_pow, h7, show zeta 6 ^ 42 = 1 by simpa using h6 1, mul_one]
    · rw [mul_pow, h7, h6, mul_one]
    · exact h7 _
  have hc42 : (-(ρ' ^ 2)) ^ 42 = 1 := by
    obtain ⟨a₀, ha₀⟩ : D'.Nonempty := Finset.card_pos.mp (by omega)
    let x : ℂ := zeta 7 ^ a₀.val * zeta 6
    have hxS : x ∈ S :=
      Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl (Multiset.mem_map_of_mem _ ha₀))))
    have hyS : (-(ρ' ^ 2)) * x⁻¹ ∈ S := mul_inv_mem_of_pairing hξ hρ' hm' hxS
    have hx_ne : x ≠ 0 := mul_ne_zero (pow_ne_zero _ (zeta_ne_zero 7)) (zeta_ne_zero 6)
    have hceq : -(ρ' ^ 2) = ((-(ρ' ^ 2)) * x⁻¹) * x := by
      rw [mul_assoc, inv_mul_cancel₀ hx_ne, mul_one]
    rw [hceq, mul_pow, hS_42 _ hyS, hS_42 _ hxS, mul_one]
  have h85 : (-(ρ' ^ 2)) ^ 85 = 1 := by
    calc (-(ρ' ^ 2)) ^ 85 = ((-(ρ' ^ 2)) ^ 5) ^ 17 := by ring
      _ = 1 := by rw [hc5, one_pow]
  have h84 : (-(ρ' ^ 2)) ^ 84 = 1 := by
    calc (-(ρ' ^ 2)) ^ 84 = ((-(ρ' ^ 2)) ^ 42) ^ 2 := by ring
      _ = 1 := by rw [hc42, one_pow]
  have h1 : (-(ρ' ^ 2)) ^ 84 * (-(ρ' ^ 2)) = (-(ρ' ^ 2)) ^ 85 := by ring
  rw [h84, one_mul, h85] at h1; exact h1

/-- The terms of a seven-coset split are pairwise distinct. -/
private lemma tenTerm_sevenSplit_nodup (D' : Finset (Fin 7)) :
    ((D'.val.map fun a => zeta 7 ^ a.val * zeta 6) +
     (D'.val.map fun a => zeta 7 ^ a.val * zeta 6 ^ 5) +
     ((Finset.univ \ D').val.map fun a => zeta 7 ^ a.val)).Nodup := by
  have h7_42 : ∀ a : ℕ, zeta 7 ^ a = zeta 42 ^ (6 * a) := fun a =>
    zeta_pow_eq_zeta_mul (d := 7) (k := 6) (a := a) (by norm_num) (by norm_num)
  have h6_42 : zeta 6 = zeta 42 ^ 7 :=
    zeta_eq_zeta_mul_pow (d := 6) (k := 7) (by norm_num) (by norm_num)
  have h65_42 : zeta 6 ^ 5 = zeta 42 ^ 35 := by
    simpa using zeta_pow_eq_zeta_mul (d := 6) (k := 7) (a := 5) (by norm_num) (by norm_num)
  let E1 : Multiset ℕ := D'.val.map fun a => (6 * a.val + 7) % 42
  let E2 : Multiset ℕ := D'.val.map fun a => (6 * a.val + 35) % 42
  let E3 : Multiset ℕ := (Finset.univ \ D').val.map fun a => (6 * a.val) % 42
  have hSE : (D'.val.map fun a => zeta 7 ^ a.val * zeta 6) +
      (D'.val.map fun a => zeta 7 ^ a.val * zeta 6 ^ 5) +
      ((Finset.univ \ D').val.map fun a => zeta 7 ^ a.val) =
      (E1 + E2 + E3).map (fun k => zeta 42 ^ k) := by
    dsimp only [E1, E2, E3]
    simp only [Multiset.map_add, Multiset.map_map, Function.comp_def]
    congr 1
    · congr 1
      · apply Multiset.map_congr rfl; intro a _; rw [h7_42, h6_42, zeta_mul_zeta_pow]
      · apply Multiset.map_congr rfl; intro a _; rw [h7_42, h65_42, zeta_mul_zeta_pow]
    · apply Multiset.map_congr rfl; intro a _; rw [h7_42, zeta_pow_mod]
  rw [hSE]
  have hE_nodup : (E1 + E2 + E3).Nodup := by
    have h1 : E1.Nodup := Multiset.Nodup.map (fun a b h => by
      have ha := a.isLt; have hb := b.isLt; ext; omega) D'.nodup
    have h2 : E2.Nodup := Multiset.Nodup.map (fun a b h => by
      have ha := a.isLt; have hb := b.isLt; ext; omega) D'.nodup
    have h3 : E3.Nodup := Multiset.Nodup.map (fun a b h => by
      have ha := a.isLt; have hb := b.isLt; ext; omega) (Finset.univ \ D').nodup
    have hd12 : ∀ k ∈ E1, k ∉ E2 := by
      intro k hk1 hk2; simp only [E1, E2, Multiset.mem_map] at hk1 hk2
      rcases hk1 with ⟨a, _, rfl⟩; rcases hk2 with ⟨b, _, hb⟩
      have hmod := congr_arg (· % 6) hb; omega
    have hd13 : ∀ k ∈ E1, k ∉ E3 := by
      intro k hk1 hk3; simp only [E1, E3, Multiset.mem_map] at hk1 hk3
      rcases hk1 with ⟨a, _, rfl⟩; rcases hk3 with ⟨b, _, hb⟩
      have hmod := congr_arg (· % 6) hb; omega
    have hd23 : ∀ k ∈ E2, k ∉ E3 := by
      intro k hk2 hk3; simp only [E2, E3, Multiset.mem_map] at hk2 hk3
      rcases hk2 with ⟨a, _, rfl⟩; rcases hk3 with ⟨b, _, hb⟩
      have hmod := congr_arg (· % 6) hb; omega
    have hdisj_of : ∀ {s t : Multiset ℕ}, (∀ k ∈ s, k ∉ t) → Disjoint s t := fun {s t} h =>
      fun x hx1 hx2 => by
        have hx0 : x = 0 := Multiset.eq_zero_of_forall_notMem fun a ha =>
          h a (Multiset.mem_of_le hx1 ha) (Multiset.mem_of_le hx2 ha)
        rw [hx0]; exact bot_le
    exact (Multiset.nodup_add.mpr ⟨h1, h2, hdisj_of hd12⟩ |> fun h12 =>
      Multiset.nodup_add.mpr ⟨h12, h3, hdisj_of fun k hk12 hk3 => by
        rcases Multiset.mem_add.mp hk12 with hk1 | hk2
        · exact hd13 k hk1 hk3
        · exact hd23 k hk2 hk3⟩)
  have hE_lt : ∀ k ∈ E1 + E2 + E3, k < 42 := by
    intro k hk; simp only [E1, E2, E3, Multiset.mem_add, Multiset.mem_map] at hk
    rcases hk with (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩ <;> exact Nat.mod_lt _ (by norm_num)
  exact Multiset.Nodup.map_on (fun a ha b hb heq =>
    (isPrimitiveRoot_zeta (by norm_num : 0 < 42)).pow_inj (hE_lt a ha) (hE_lt b hb) heq) hE_nodup

private lemma tenTerm_zeta6_add_pow_five : zeta 6 + zeta 6 ^ 5 = 1 := by
  have h3 : 1 + zeta 3 + zeta 3 ^ 2 = 0 := by
    have h1 : (zeta 3 - 1) * (1 + zeta 3 + zeta 3 ^ 2) = zeta 3 ^ 3 - 1 := by ring
    rw [zeta_pow_self, sub_self] at h1
    have hne : zeta 3 ≠ 1 := fun h => by
      have hdvd := (isPrimitiveRoot_zeta (by norm_num : 0 < 3)).dvd_of_pow_eq_one 1
        (by simpa using h)
      norm_num at hdvd
    exact (mul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr hne)
  have hm1 : (-1 : ℂ) = zeta 6 ^ 3 := neg_one_eq_zeta_even 3 (by norm_num)
  have hz6_1 : zeta 6 = -(zeta 3 ^ 2) := by
    have h36 : zeta 3 ^ 2 = zeta 6 ^ 4 :=
      zeta_pow_eq_zeta_mul (d := 3) (k := 2) (a := 2) (by norm_num) (by norm_num)
    calc zeta 6 = zeta 6 ^ 7 := by rw [zeta_pow_mod]; norm_num
      _ = zeta 6 ^ 3 * zeta 6 ^ 4 := by ring
      _ = -(zeta 3 ^ 2) := by rw [← hm1, ← h36]; ring
  have hz6_5 : zeta 6 ^ 5 = -(zeta 3) := by
    have h36 : zeta 3 = zeta 6 ^ 2 :=
      zeta_eq_zeta_mul_pow (d := 3) (k := 2) (by norm_num) (by norm_num)
    calc zeta 6 ^ 5 = zeta 6 ^ 3 * zeta 6 ^ 2 := by ring
      _ = -(zeta 3) := by rw [← hm1, ← h36]; ring
  rw [hz6_5, hz6_1]; linear_combination -h3

private lemma tenTerm_sevenSplit_canon {a b y : ℕ}
    (haby : (a = 2 ∧ b = 3 ∧ y = 1) ∨ (a = 1 ∧ b = 3 ∧ y = 2) ∨ (a = 1 ∧ b = 2 ∧ y = 3))
    (c0 c1 : Bool) :
    IsGaloisConjugate (zeta 4 * ((if c0 then zeta 7 ^ a else zeta 7 ^ (7 - a)) +
      (if c1 then zeta 7 ^ b else zeta 7 ^ (7 - b)) + zeta 6 ^ 5 +
      zeta 7 ^ y * zeta 6 + zeta 7 ^ (7 - y) * zeta 6)) gamma8d ∨
    IsGaloisConjugate (zeta 4 * ((if c0 then zeta 7 ^ a else zeta 7 ^ (7 - a)) +
      (if c1 then zeta 7 ^ b else zeta 7 ^ (7 - b)) + zeta 6 ^ 5 +
      zeta 7 ^ y * zeta 6 + zeta 7 ^ (7 - y) * zeta 6)) gamma8e := by
  have hz4 : zeta 4 = zeta 84 ^ 21 :=
    zeta_eq_zeta_mul_pow (d := 4) (k := 21) (by norm_num) (by norm_num)
  have hz6 : zeta 6 = zeta 84 ^ 14 :=
    zeta_eq_zeta_mul_pow (d := 6) (k := 14) (by norm_num) (by norm_num)
  have hz7 : zeta 7 = zeta 84 ^ 12 :=
    zeta_eq_zeta_mul_pow (d := 7) (k := 12) (by norm_num) (by norm_num)
  have h8d_84 : gamma8d =
      zeta 84 ^ 75 + zeta 84 ^ 77 + zeta 84 ^ 1 + zeta 84 ^ 3 + zeta 84 ^ 13 := by
    rw [gamma8d_def, zeta_zpow_eq_pow (by norm_num), zeta_zpow_eq_pow (by norm_num),
      zeta_zpow_eq_pow (by norm_num), zeta_zpow_eq_pow (by norm_num), pow_one]; norm_num
  have h8e_84 : gamma8e =
      zeta 84 ^ 75 + zeta 84 ^ 77 + zeta 84 ^ 15 + zeta 84 ^ 25 + zeta 84 ^ 73 := by
    rw [gamma8e_def, zeta_zpow_eq_pow (by norm_num), zeta_zpow_eq_pow (by norm_num),
      zeta_zpow_eq_pow (by norm_num), zeta_zpow_eq_pow (by norm_num),
      zeta_zpow_eq_pow (by norm_num)]; norm_num
  rw [h8d_84, h8e_84]
  rcases haby with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · have hsimp : zeta 4 * ((if c0 then zeta 7 ^ 2 else zeta 7 ^ 5) +
        (if c1 then zeta 7 ^ 3 else zeta 7 ^ 4) + zeta 6 ^ 5 +
        zeta 7 ^ 1 * zeta 6 + zeta 7 ^ 6 * zeta 6) =
        zeta 84 ^ ((21 + if c0 then 24 else 60) % 84) +
        zeta 84 ^ ((21 + if c1 then 36 else 48) % 84) +
        zeta 84 ^ 7 + zeta 84 ^ 47 + zeta 84 ^ 23 := by
      rw [mul_add, mul_add, mul_add, mul_add, hz4]
      cases c0 <;> cases c1 <;>
        simp only [↓reduceIte, Bool.false_eq_true, hz6, hz7, ← pow_mul, zeta_mul_zeta_pow]
    rw [hsimp]; cases c0 <;> cases c1
    · exact Or.inr (tenTerm_zeta_five_conj (by norm_num) _ _ _ _ _ _ _ _ _ _ 23
        (by decide) (by decide))
    · exact Or.inl (tenTerm_zeta_five_conj (by norm_num) _ _ _ _ _ _ _ _ _ _ 59
        (by decide) (by decide))
    · exact Or.inl (tenTerm_zeta_five_conj (by norm_num) _ _ _ _ _ _ _ _ _ _ 11
        (by decide) (by decide))
    · exact Or.inr (tenTerm_zeta_five_conj (by norm_num) _ _ _ _ _ _ _ _ _ _ 47
        (by decide) (by decide))
  · have hsimp : zeta 4 * ((if c0 then zeta 7 ^ 1 else zeta 7 ^ 6) +
        (if c1 then zeta 7 ^ 3 else zeta 7 ^ 4) + zeta 6 ^ 5 +
        zeta 7 ^ 2 * zeta 6 + zeta 7 ^ 5 * zeta 6) =
        zeta 84 ^ ((21 + if c0 then 12 else 72) % 84) +
        zeta 84 ^ ((21 + if c1 then 36 else 48) % 84) +
        zeta 84 ^ 7 + zeta 84 ^ 59 + zeta 84 ^ 11 := by
      rw [mul_add, mul_add, mul_add, mul_add, hz4]
      cases c0 <;> cases c1 <;>
        simp only [↓reduceIte, Bool.false_eq_true, hz6, hz7, ← pow_mul, zeta_mul_zeta_pow]
    rw [hsimp]; cases c0 <;> cases c1
    · exact Or.inr (tenTerm_zeta_five_conj (by norm_num) _ _ _ _ _ _ _ _ _ _ 83
        (by decide) (by decide))
    · exact Or.inl (tenTerm_zeta_five_conj (by norm_num) _ _ _ _ _ _ _ _ _ _ 47
        (by decide) (by decide))
    · exact Or.inl (tenTerm_zeta_five_conj (by norm_num) _ _ _ _ _ _ _ _ _ _ 23
        (by decide) (by decide))
    · exact Or.inr (tenTerm_zeta_five_conj (by norm_num) _ _ _ _ _ _ _ _ _ _ 71
        (by decide) (by decide))
  · have hsimp : zeta 4 * ((if c0 then zeta 7 ^ 1 else zeta 7 ^ 6) +
        (if c1 then zeta 7 ^ 2 else zeta 7 ^ 5) + zeta 6 ^ 5 +
        zeta 7 ^ 3 * zeta 6 + zeta 7 ^ 4 * zeta 6) =
        zeta 84 ^ ((21 + if c0 then 12 else 72) % 84) +
        zeta 84 ^ ((21 + if c1 then 24 else 60) % 84) +
        zeta 84 ^ 7 + zeta 84 ^ 71 + zeta 84 ^ 83 := by
      rw [mul_add, mul_add, mul_add, mul_add, hz4]
      cases c0 <;> cases c1 <;>
        simp only [↓reduceIte, Bool.false_eq_true, hz6, hz7, ← pow_mul, zeta_mul_zeta_pow]
    rw [hsimp]; cases c0 <;> cases c1
    · exact Or.inl (tenTerm_zeta_five_conj (by norm_num) _ _ _ _ _ _ _ _ _ _ 83
        (by decide) (by decide))
    · exact Or.inr (tenTerm_zeta_five_conj (by norm_num) _ _ _ _ _ _ _ _ _ _ 11
        (by decide) (by decide))
    · exact Or.inr (tenTerm_zeta_five_conj (by norm_num) _ _ _ _ _ _ _ _ _ _ 59
        (by decide) (by decide))
    · exact Or.inl (tenTerm_zeta_five_conj (by norm_num) _ _ _ _ _ _ _ _ _ _ 71
        (by decide) (by decide))

private lemma tenTerm_sevenSplit_star_branch {ξ : Fin 5 → ℂ} (hξ : ∀ i, IsRootOfUnity (ξ i))
    {ρ' : ℂ} (hc1 : -(ρ' ^ 2) = 1) {a b y : ℕ}
    (haby : (a = 2 ∧ b = 3 ∧ y = 1) ∨ (a = 1 ∧ b = 3 ∧ y = 2) ∨ (a = 1 ∧ b = 2 ∧ y = 3))
    {b0 b1 : Bool}
    (hβ_simp : ∑ i : Fin 5, ξ i =
      ρ'⁻¹ * ((if b0 then zeta 7 ^ a else zeta 7 ^ (7 - a)) +
        (if b1 then zeta 7 ^ b else zeta 7 ^ (7 - b)) + zeta 6 +
        zeta 7 ^ (7 - y) * zeta 6 ^ 5 + zeta 7 ^ y * zeta 6 ^ 5)) :
    IsGaloisConjugate (∑ i, ξ i) gamma8d ∨ IsGaloisConjugate (∑ i, ξ i) gamma8e := by
  have hstar_conj : ∀ z : ℂ, IsAlgebraic ℚ z → IsGaloisConjugate z (star z) := fun z hz => by
    have hmem : star z ∈ (minpoly ℚ z).rootSet ℂ := by
      rw [Polynomial.mem_rootSet_of_ne (minpoly.ne_zero hz.isIntegral)]
      have h1 := congr_arg (starRingEnd ℂ) (minpoly.aeval ℚ z)
      rw [map_zero] at h1
      have h2 : starRingEnd ℂ (Polynomial.aeval z (minpoly ℚ z)) =
          Polynomial.aeval (star z) (minpoly ℚ z) := by
        rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂]
        congr 1; ext q; simp
      rwa [h2] at h1
    exact (isGaloisConjugate_iff_mem_rootSet hz).mpr hmem
  have halg_β : IsAlgebraic ℚ (∑ i : Fin 5, ξ i) :=
    (IsCyclotomicInt.sum Finset.univ fun i _ =>
      IsCyclotomicInt.of_isRootOfUnity (hξ i)).isAlgebraic
  have hstar_eq : star (∑ i : Fin 5, ξ i) =
      -(ρ'⁻¹) * ((if !b0 then zeta 7 ^ a else zeta 7 ^ (7 - a)) +
        (if !b1 then zeta 7 ^ b else zeta 7 ^ (7 - b)) + zeta 6 ^ 5 +
        zeta 7 ^ y * zeta 6 + zeta 7 ^ (7 - y) * zeta 6) := by
    rw [hβ_simp]; simp only [star_mul', star_add]
    have hstar_ρ : star ρ'⁻¹ = -(ρ'⁻¹) := by
      have hz4_star : star (zeta 4) = -(zeta 4) := by
        rw [(isRootOfUnity_zeta (by norm_num : 0 < 4)).star_eq_inv]
        have hz4sq : zeta 4 ^ 2 = -1 := by
          rw [zeta_def_of_ne_zero (by norm_num), ← Complex.exp_nat_mul]
          have h2 : (2 : ℕ) * (2 * Real.pi * Complex.I / (4 : ℕ)) =
              Real.pi * Complex.I := by push_cast; ring
          rw [h2, Complex.exp_pi_mul_I]
        apply (eq_inv_of_mul_eq_one_right ?_).symm
        calc zeta 4 * -(zeta 4) = -(zeta 4 ^ 2) := by ring
          _ = 1 := by rw [hz4sq]; norm_num
      rcases inv_eq_pm_zeta4 hc1 with h4 | h4
      · rw [h4, hz4_star]
      · rw [h4, star_neg, hz4_star]
    have hstar_z6 : star (zeta 6) = zeta 6 ^ 5 := by
      rw [(isRootOfUnity_zeta (by norm_num : 0 < 6)).star_eq_inv]
      exact (eq_inv_of_mul_eq_one_right (by rw [← pow_succ', zeta_pow_self])).symm
    have hstar_z65 : star (zeta 6 ^ 5) = zeta 6 := by
      rw [star_pow, hstar_z6, ← pow_mul, zeta_pow_mod]; norm_num
    have hstar_z7 : ∀ k : ℕ, k ≤ 7 → star (zeta 7 ^ k) = zeta 7 ^ (7 - k) := fun k hk => by
      rw [star_pow, (isRootOfUnity_zeta (by norm_num : 0 < 7)).star_eq_inv, inv_pow]
      exact (eq_inv_of_mul_eq_one_right (by
        rw [← pow_add, Nat.add_sub_cancel' hk, zeta_pow_self])).symm
    have ha7 : a ≤ 7 := by rcases haby with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ <;> omega
    have hb7 : b ≤ 7 := by rcases haby with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> omega
    have hy7 : y ≤ 7 := by rcases haby with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> omega
    rw [hstar_ρ, hstar_z6, hstar_z65, hstar_z7 y hy7,
      hstar_z7 (7 - y) (Nat.sub_le _ _), Nat.sub_sub_self hy7]
    cases b0 <;> cases b1 <;>
      simp only [↓reduceIte, Bool.false_eq_true, Bool.not_false, Bool.not_true,
        hstar_z7 a ha7, hstar_z7 (7 - a) (Nat.sub_le _ _), Nat.sub_sub_self ha7,
        hstar_z7 b hb7, hstar_z7 (7 - b) (Nat.sub_le _ _), Nat.sub_sub_self hb7]
  have hstep : IsGaloisConjugate (star (∑ i : Fin 5, ξ i)) gamma8d ∨
      IsGaloisConjugate (star (∑ i : Fin 5, ξ i)) gamma8e := by
    rw [hstar_eq]
    rcases inv_eq_pm_zeta4 hc1 with h4 | h4
    · rw [h4, neg_mul]
      rcases tenTerm_sevenSplit_canon haby (!b0) (!b1) with h | h
      · exact Or.inl ((isGaloisConjugate_neg h).trans isGaloisConjugate_gamma8d_neg.symm)
      · exact Or.inr ((isGaloisConjugate_neg h).trans isGaloisConjugate_gamma8e_neg.symm)
    · rw [h4, neg_neg]; exact tenTerm_sevenSplit_canon haby (!b0) (!b1)
  rcases hstep with h | h
  · exact Or.inl ((hstar_conj _ halg_β).trans h)
  · exact Or.inr ((hstar_conj _ halg_β).trans h)

private lemma tenTerm_numRoots_le_four_of_eq (x : ℂ) {r0 r1 r2 r3 : ℂ}
    (h0 : IsRootOfUnity r0) (h1 : IsRootOfUnity r1) (h2 : IsRootOfUnity r2) (h3 : IsRootOfUnity r3)
    (heq : x = r0 + r1 + r2 + r3) : numRoots x ≤ 4 :=
  numRoots_le_of_sum ![r0, r1, r2, r3]
    (fun i => by
      fin_cases i
      · exact h0
      · exact h1
      · exact h2
      · exact h3)
    (by rw [Fin.sum_univ_four]; exact heq.symm)

private lemma tenTerm_zeta7_full_sum :
    1 + zeta 7 + zeta 7 ^ 2 + zeta 7 ^ 3 + zeta 7 ^ 4 + zeta 7 ^ 5 + zeta 7 ^ 6 = 0 := by
  have h1 : (zeta 7 - 1) * (1 + zeta 7 + zeta 7 ^ 2 + zeta 7 ^ 3 + zeta 7 ^ 4 +
      zeta 7 ^ 5 + zeta 7 ^ 6) = zeta 7 ^ 7 - 1 := by ring
  rw [zeta_pow_self, sub_self] at h1
  have hne : zeta 7 ≠ 1 := fun h => by
    have hdvd := (isPrimitiveRoot_zeta (by norm_num : 0 < 7)).dvd_of_pow_eq_one 1
      (by simpa using h)
    norm_num at hdvd
  exact (mul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr hne)

private lemma tenTerm_sevenSplit_handle {ξ : Fin 5 → ℂ} (hξ : ∀ i, IsRootOfUnity (ξ i))
    (hnum : numRoots (∑ i, ξ i) = 5) {ρ' : ℂ} (hρ' : IsRootOfUnity ρ') (hc1 : -(ρ' ^ 2) = 1)
    {a b y : ℕ}
    (haby : (a = 2 ∧ b = 3 ∧ y = 1) ∨ (a = 1 ∧ b = 3 ∧ y = 2) ∨ (a = 1 ∧ b = 2 ∧ y = 3))
    (hmS : (Finset.univ.val.map fun i => ρ' * ξ i) +
      (Finset.univ.val.map fun i => -(ρ' * (ξ i)⁻¹)) =
      ↑([zeta 7 ^ a, zeta 7 ^ (7 - a), zeta 7 ^ b, zeta 7 ^ (7 - b), zeta 6, zeta 6 ^ 5,
         zeta 7 ^ y * zeta 6, zeta 7 ^ (7 - y) * zeta 6 ^ 5,
         zeta 7 ^ (7 - y) * zeta 6, zeta 7 ^ y * zeta 6 ^ 5] : List ℂ))
    (hS_nodup : ((↑([zeta 7 ^ a, zeta 7 ^ (7 - a), zeta 7 ^ b, zeta 7 ^ (7 - b), zeta 6,
         zeta 6 ^ 5, zeta 7 ^ y * zeta 6, zeta 7 ^ (7 - y) * zeta 6 ^ 5,
         zeta 7 ^ (7 - y) * zeta 6, zeta 7 ^ y * zeta 6 ^ 5] : List ℂ)) : Multiset ℂ).Nodup) :
    IsGaloisConjugate (∑ i, ξ i) gamma8d ∨ IsGaloisConjugate (∑ i, ξ i) gamma8e := by
  let pairs : Fin 5 → ℂ × ℂ :=
    ![(zeta 7 ^ a, zeta 7 ^ (7 - a)), (zeta 7 ^ b, zeta 7 ^ (7 - b)), (zeta 6, zeta 6 ^ 5),
      (zeta 7 ^ y * zeta 6, zeta 7 ^ (7 - y) * zeta 6 ^ 5),
      (zeta 7 ^ (7 - y) * zeta 6, zeta 7 ^ y * zeta 6 ^ 5)]
  have hprod : ∀ j : Fin 5, (pairs j).fst * (pairs j).snd = 1 := fun j => by
    rcases haby with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> fin_cases j <;>
      simp only [pairs, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    all_goals first
      | (rw [← pow_add]; exact zeta_pow_self 7)
      | (rw [← pow_succ']; exact zeta_pow_self 6)
      | (calc _ = zeta 7 ^ 7 * zeta 6 ^ 6 := by ring
          _ = 1 := by rw [zeta_pow_self, zeta_pow_self, mul_one])
  have hP_eq : (Finset.univ.val.map fun j : Fin 5 => (pairs j).fst) +
      (Finset.univ.val.map fun j : Fin 5 => (pairs j).snd) =
      ↑([zeta 7 ^ a, zeta 7 ^ (7 - a), zeta 7 ^ b, zeta 7 ^ (7 - b), zeta 6, zeta 6 ^ 5,
         zeta 7 ^ y * zeta 6, zeta 7 ^ (7 - y) * zeta 6 ^ 5,
         zeta 7 ^ (7 - y) * zeta 6, zeta 7 ^ y * zeta 6 ^ 5] : List ℂ) := by
    have hfin5 : (Finset.univ : Finset (Fin 5)).val = ↑([0, 1, 2, 3, 4] : List (Fin 5)) := by decide
    rw [hfin5]; simp only [Multiset.map_coe, List.map_cons, List.map_nil, pairs,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ext z; simp only [Multiset.count_add, Multiset.coe_count, List.count_cons, List.count_nil]; ring
  obtain ⟨s, hs⟩ :=
    multiset_pairing_choice hξ hc1 hprod (hP_eq.symm ▸ hS_nodup) (hmS.trans hP_eq.symm)
  have hβ_eq : ∑ i : Fin 5, ξ i =
      ρ'⁻¹ * ∑ j : Fin 5, if s j then (pairs j).fst else (pairs j).snd := by
    rw [← hs, ← Finset.mul_sum, ← mul_assoc, inv_mul_cancel₀ hρ'.ne_zero, one_mul]
  have hz6_add : zeta 6 + zeta 6 ^ 5 = 1 := tenTerm_zeta6_add_pow_five
  have hz7_sum : 1 + zeta 7 ^ y + zeta 7 ^ (7 - y) + zeta 7 ^ a + zeta 7 ^ (7 - a) +
      zeta 7 ^ b + zeta 7 ^ (7 - b) = 0 := by
    rcases haby with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      linear_combination tenTerm_zeta7_full_sum
  conv_rhs at hβ_eq => rw [Fin.sum_univ_five]
  -- Evaluate `pairs` at indices `0..4`.
  change ∑ i : Fin 5, ξ i = ρ'⁻¹ * ((if s 0 then zeta 7 ^ a else zeta 7 ^ (7 - a)) +
    (if s 1 then zeta 7 ^ b else zeta 7 ^ (7 - b)) + (if s 2 then zeta 6 else zeta 6 ^ 5) +
    (if s 3 then zeta 7 ^ y * zeta 6 else zeta 7 ^ (7 - y) * zeta 6 ^ 5) +
    (if s 4 then zeta 7 ^ (7 - y) * zeta 6 else zeta 7 ^ y * zeta 6 ^ 5)) at hβ_eq
  have hρ'inv : IsRootOfUnity ρ'⁻¹ := hρ'.inv
  generalize s 0 = b0, s 1 = b1, s 2 = b2, s 3 = b3, s 4 = b4 at hβ_eq
  let u : ℂ := if b0 then zeta 7 ^ a else zeta 7 ^ (7 - a)
  let u' : ℂ := if b0 then zeta 7 ^ (7 - a) else zeta 7 ^ a
  let v : ℂ := if b1 then zeta 7 ^ b else zeta 7 ^ (7 - b)
  let v' : ℂ := if b1 then zeta 7 ^ (7 - b) else zeta 7 ^ b
  have h7r : ∀ k : ℕ, IsRootOfUnity (zeta 7 ^ k) := isRootOfUnity_zeta_pow 7 (by norm_num)
  have hu : IsRootOfUnity u := by dsimp only [u]; split_ifs <;> exact h7r _
  have hu' : IsRootOfUnity u' := by dsimp only [u']; split_ifs <;> exact h7r _
  have hv : IsRootOfUnity v := by dsimp only [v]; split_ifs <;> exact h7r _
  have hv' : IsRootOfUnity v' := by dsimp only [v']; split_ifs <;> exact h7r _
  have h6 : IsRootOfUnity (zeta 6) := isRootOfUnity_zeta (by norm_num)
  have h65 : IsRootOfUnity (zeta 6 ^ 5) := isRootOfUnity_zeta_pow 6 (by norm_num) 5
  have hb2r : IsRootOfUnity (if b2 then zeta 6 else zeta 6 ^ 5) := by
    cases b2 <;> [exact h65; exact h6]
  have huv_sum : 1 + zeta 7 ^ y + zeta 7 ^ (7 - y) = -(u + u' + v + v') := by
    dsimp only [u, u', v, v']; cases b0 <;> cases b1 <;>
      simp only [↓reduceIte, Bool.false_eq_true] <;> linear_combination hz7_sum
  cases b3 <;> cases b4
  · cases b2
    · exfalso
      have hle4 := tenTerm_numRoots_le_four_of_eq (∑ i, ξ i) (hρ'inv.mul (hu.mul h6))
        (hρ'inv.mul (hv.mul h6)) (hρ'inv.mul (hu'.mul h65)).neg (hρ'inv.mul (hv'.mul h65)).neg (by
          rw [hβ_eq]; simp only [Bool.false_eq_true, ↓reduceIte]
          -- Fold local abbreviations `u` and `v`.
          change ρ'⁻¹ * (u + v + zeta 6 ^ 5 + zeta 7 ^ (7 - y) * zeta 6 ^ 5 +
              zeta 7 ^ y * zeta 6 ^ 5) = _
          linear_combination ρ'⁻¹ * zeta 6 ^ 5 * huv_sum - ρ'⁻¹ * (u + v) * hz6_add)
      omega
    · exact tenTerm_sevenSplit_star_branch hξ hc1 haby (b0 := b0) (b1 := b1) (by
        rw [hβ_eq]; simp only [↓reduceIte, Bool.false_eq_true])
  · exfalso
    have hle4 := tenTerm_numRoots_le_four_of_eq (∑ i, ξ i) (hρ'inv.mul hu) (hρ'inv.mul hv)
      (hρ'inv.mul hb2r) (hρ'inv.mul (h7r (7 - y))) (by
        rw [hβ_eq]; simp only [↓reduceIte, Bool.false_eq_true]
        -- Fold local abbreviations `u` and `v`.
        change ρ'⁻¹ * (u + v + (if b2 then zeta 6 else zeta 6 ^ 5) +
            zeta 7 ^ (7 - y) * zeta 6 ^ 5 + zeta 7 ^ (7 - y) * zeta 6) = _
        linear_combination ρ'⁻¹ * zeta 7 ^ (7 - y) * hz6_add)
    omega
  · exfalso
    have hle4 := tenTerm_numRoots_le_four_of_eq (∑ i, ξ i) (hρ'inv.mul hu) (hρ'inv.mul hv)
      (hρ'inv.mul hb2r) (hρ'inv.mul (h7r y)) (by
        rw [hβ_eq]; simp only [↓reduceIte, Bool.false_eq_true]
        -- Fold local abbreviations `u` and `v`.
        change ρ'⁻¹ * (u + v + (if b2 then zeta 6 else zeta 6 ^ 5) +
            zeta 7 ^ y * zeta 6 + zeta 7 ^ y * zeta 6 ^ 5) = _
        linear_combination ρ'⁻¹ * zeta 7 ^ y * hz6_add)
    omega
  · cases b2
    · rw [hβ_eq]; simp only [↓reduceIte, Bool.false_eq_true]
      rcases inv_eq_pm_zeta4 hc1 with h4 | h4
      · rw [h4]; exact tenTerm_sevenSplit_canon haby b0 b1
      · rw [h4, neg_mul]
        rcases tenTerm_sevenSplit_canon haby b0 b1 with h | h
        · exact Or.inl ((isGaloisConjugate_neg h).trans isGaloisConjugate_gamma8d_neg.symm)
        · exact Or.inr ((isGaloisConjugate_neg h).trans isGaloisConjugate_gamma8e_neg.symm)
    · exfalso
      have hle4 := tenTerm_numRoots_le_four_of_eq (∑ i, ξ i) (hρ'inv.mul (hu.mul h65))
        (hρ'inv.mul (hv.mul h65)) (hρ'inv.mul (hu'.mul h6)).neg (hρ'inv.mul (hv'.mul h6)).neg (by
          rw [hβ_eq]; simp only [↓reduceIte]
          -- Fold local abbreviations `u` and `v`.
          change ρ'⁻¹ * (u + v + zeta 6 + zeta 7 ^ y * zeta 6 + zeta 7 ^ (7 - y) * zeta 6) = _
          linear_combination ρ'⁻¹ * zeta 6 * huv_sum - ρ'⁻¹ * (u + v) * hz6_add)
      omega

/-- The remaining 10-term case of Lemma 4.1.3. Let `ξ i`, `i : Fin 5`, be roots of unity with
`numRoots (∑ i, ξ i) = 5` such that, for some root of unity `ρ`, the ten numbers `ρ * ξ i` and
`-(ρ * (ξ i)⁻¹)` are the terms of a seven-coset split. Then `∑ i, ξ i` is Galois conjugate to
`gamma8d` or to `gamma8e`. -/
lemma real_case_sevenCosetSplit {ξ : Fin 5 → ℂ} (hξ : ∀ i, IsRootOfUnity (ξ i))
    (hnum : numRoots (∑ i, ξ i) = 5)
    {D : Finset (Fin 7)} {ρ : ℂ} (hρ : IsRootOfUnity ρ)
    (hm : (Finset.univ.val.map fun i => ρ * ξ i) +
          (Finset.univ.val.map fun i => -(ρ * (ξ i)⁻¹)) =
          (D.val.map fun a => zeta 7 ^ a.val * zeta 6) +
          (D.val.map fun a => zeta 7 ^ a.val * zeta 6 ^ 5) +
          ((Finset.univ \ D).val.map fun a => zeta 7 ^ a.val)) :
    IsGaloisConjugate (∑ i, ξ i) gamma8d ∨ IsGaloisConjugate (∑ i, ξ i) gamma8e := by
  obtain ⟨D', ρ', hρ', hD'3, hD'_sum, hm'⟩ := tenTerm_sevenSplit_shift hρ hm
  have hc1 : -(ρ' ^ 2) = 1 := tenTerm_sevenSplit_neg_rho_sq_eq_one hξ hρ' hD'3 hD'_sum hm'
  have hS_nodup := tenTerm_sevenSplit_nodup D'
  have h0_mem : (0 : Fin 7) ∈ D' := by
    by_contra h0
    have h1S : (1 : ℂ) ∈ (D'.val.map fun a => zeta 7 ^ a.val * zeta 6) +
        (D'.val.map fun a => zeta 7 ^ a.val * zeta 6 ^ 5) +
        ((Finset.univ \ D').val.map fun a => zeta 7 ^ a.val) := by
      apply Multiset.mem_add.mpr; right
      have hmem : (0 : Fin 7) ∈ (Finset.univ \ D').val :=
        Finset.mem_def.mp (Finset.mem_sdiff.mpr ⟨Finset.mem_univ 0, h0⟩)
      simpa using Multiset.mem_map_of_mem (fun a : Fin 7 => zeta 7 ^ a.val) hmem
    exact one_not_mem_of_pairing_nodup hξ hc1 hS_nodup hm' h1S
  have hD'_cases : D' = {0, 1, 6} ∨ D' = {0, 2, 5} ∨ D' = {0, 3, 4} := by
    obtain ⟨a, b, d, hab, had, hbd, hEq⟩ := Finset.card_eq_three.mp hD'3
    rw [hEq] at hD'_sum h0_mem ⊢
    rw [Finset.sum_insert (by simp [hab, had]), Finset.sum_insert (by simp [hbd]),
      Finset.sum_singleton] at hD'_sum
    have htri : ∀ x y z : Fin 7, x ≠ y → x ≠ z → y ≠ z →
        (0 : Fin 7) ∈ ({x, y, z} : Finset (Fin 7)) → x + (y + z) = 0 →
        ({x, y, z} : Finset (Fin 7)) = {0, 1, 6} ∨
        ({x, y, z} : Finset (Fin 7)) = {0, 2, 5} ∨
        ({x, y, z} : Finset (Fin 7)) = {0, 3, 4} := by decide
    exact htri a b d hab had hbd h0_mem hD'_sum
  rcases hD'_cases with hD1 | hD2 | hD3'
  · have hlist : (D'.val.map fun a => zeta 7 ^ a.val * zeta 6) +
        (D'.val.map fun a => zeta 7 ^ a.val * zeta 6 ^ 5) +
        ((Finset.univ \ D').val.map fun a => zeta 7 ^ a.val) =
        ↑([zeta 7 ^ 2, zeta 7 ^ (7 - 2), zeta 7 ^ 3, zeta 7 ^ (7 - 3), zeta 6, zeta 6 ^ 5,
           zeta 7 ^ 1 * zeta 6, zeta 7 ^ (7 - 1) * zeta 6 ^ 5,
           zeta 7 ^ (7 - 1) * zeta 6, zeta 7 ^ 1 * zeta 6 ^ 5] : List ℂ) := by
      rw [hD1]
      have h1 : ({0, 1, 6} : Finset (Fin 7)).val = ↑([0, 1, 6] : List (Fin 7)) := by decide
      have h2 : (Finset.univ \ ({0, 1, 6} : Finset (Fin 7))).val =
          ↑([2, 3, 4, 5] : List (Fin 7)) := by decide
      rw [h1, h2]; simp only [Multiset.map_coe, List.map_cons, List.map_nil, Fin.val_zero,
        pow_zero, one_mul, Fin.val_one, Fin.val_two]
      ext z; simp only [Multiset.count_add, Multiset.coe_count, List.count_cons, List.count_nil]
      norm_num; ring
    exact tenTerm_sevenSplit_handle hξ hnum hρ' hc1 (Or.inl ⟨rfl, rfl, rfl⟩)
      (hm'.trans hlist) (hlist ▸ hS_nodup)
  · have hlist : (D'.val.map fun a => zeta 7 ^ a.val * zeta 6) +
        (D'.val.map fun a => zeta 7 ^ a.val * zeta 6 ^ 5) +
        ((Finset.univ \ D').val.map fun a => zeta 7 ^ a.val) =
        ↑([zeta 7 ^ 1, zeta 7 ^ (7 - 1), zeta 7 ^ 3, zeta 7 ^ (7 - 3), zeta 6, zeta 6 ^ 5,
           zeta 7 ^ 2 * zeta 6, zeta 7 ^ (7 - 2) * zeta 6 ^ 5,
           zeta 7 ^ (7 - 2) * zeta 6, zeta 7 ^ 2 * zeta 6 ^ 5] : List ℂ) := by
      rw [hD2]
      have h1 : ({0, 2, 5} : Finset (Fin 7)).val = ↑([0, 2, 5] : List (Fin 7)) := by decide
      have h2 : (Finset.univ \ ({0, 2, 5} : Finset (Fin 7))).val =
          ↑([1, 3, 4, 6] : List (Fin 7)) := by decide
      rw [h1, h2]; simp only [Multiset.map_coe, List.map_cons, List.map_nil, Fin.val_zero,
        pow_zero, one_mul, Fin.val_one, Fin.val_two]
      ext z; simp only [Multiset.count_add, Multiset.coe_count, List.count_cons, List.count_nil]
      norm_num; ring
    exact tenTerm_sevenSplit_handle hξ hnum hρ' hc1 (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
      (hm'.trans hlist) (hlist ▸ hS_nodup)
  · have hlist : (D'.val.map fun a => zeta 7 ^ a.val * zeta 6) +
        (D'.val.map fun a => zeta 7 ^ a.val * zeta 6 ^ 5) +
        ((Finset.univ \ D').val.map fun a => zeta 7 ^ a.val) =
        ↑([zeta 7 ^ 1, zeta 7 ^ (7 - 1), zeta 7 ^ 2, zeta 7 ^ (7 - 2), zeta 6, zeta 6 ^ 5,
           zeta 7 ^ 3 * zeta 6, zeta 7 ^ (7 - 3) * zeta 6 ^ 5,
           zeta 7 ^ (7 - 3) * zeta 6, zeta 7 ^ 3 * zeta 6 ^ 5] : List ℂ) := by
      rw [hD3']
      have h1 : ({0, 3, 4} : Finset (Fin 7)).val = ↑([0, 3, 4] : List (Fin 7)) := by decide
      have h2 : (Finset.univ \ ({0, 3, 4} : Finset (Fin 7))).val =
          ↑([1, 2, 5, 6] : List (Fin 7)) := by decide
      rw [h1, h2]; simp only [Multiset.map_coe, List.map_cons, List.map_nil, Fin.val_zero,
        pow_zero, one_mul, Fin.val_one, Fin.val_two]
      ext z; simp only [Multiset.count_add, Multiset.coe_count, List.count_cons, List.count_nil]
      norm_num; ring
    exact tenTerm_sevenSplit_handle hξ hnum hρ' hc1 (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))
      (hm'.trans hlist) (hlist ▸ hS_nodup)

end Papers.arxiv_1004_0665
