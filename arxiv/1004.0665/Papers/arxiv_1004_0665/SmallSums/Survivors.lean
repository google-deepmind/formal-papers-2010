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

public import Papers.arxiv_1004_0665.SmallSums.FiniteCheck

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Tactic.NormNum

/-!
# Reduction of pairs of roots of unity and the survivors of the finite computation

This file supplies two ingredients of the proof of Theorem 4.2.10 of Calegari, Morrison, Snyder,
*Cyclotomic integers, fusion categories, and subfactors* (arXiv:1004.0665v2), for the sums
`ω₁ + ω₁⁻¹ + ω₂ + ω₂⁻¹` and `1 + ω₁ + ω₁⁻¹ + ω₂ + ω₂⁻¹` of items (4) and (5) of Lemma 4.1.3.
First, every such sum is Galois conjugate to one in a normal form indexed by a triple
`(N, d, b)`, which is the form enumerated by the finite computation in
`Papers.arxiv_1004_0665.SmallSums.FiniteCheck`. Second, each of the triples in `survivors4` and
`survivors5` that the computation leaves open is treated individually: its sum either has house
at least `4 cos(2π/7)` or is, up to sign, conjugate to one of the ten numbers of Theorem 4.2.10.

## Main results

* `exists_reduced_pair_of_two_roots`: for roots of unity `ω₁`, `ω₂` there are `N`, `d`, `b` with
  `d ∣ N`, `d² ≤ N`, `b ≤ N/2`, `d ≤ gcd(b, N)` and `gcd(d, gcd(b, N)) = 1` such that the four
  term and five term sums built from `(ω₁, ω₂)` are Galois conjugate to those built from
  `(ζ_N^d, ζ_N^b)`.
* `survivors4_classified`: for `(N, a, b) ∈ survivors4` with
  `β = ζ_N^a + ζ_N^{-a} + ζ_N^b + ζ_N^{-b}` and `numRoots β = 4`, either `4 cos(2π/7) ≤ house β`
  or `ConjTenExceptions β`.
* `survivors5_classified`: the same for `(N, a, b) ∈ survivors5` and
  `β = 1 + ζ_N^a + ζ_N^{-a} + ζ_N^b + ζ_N^{-b}` with `numRoots β = 5`.
-/

public section

open scoped BigOperators ComplexConjugate Real
open Complex

namespace Papers.arxiv_1004_0665

/-! ### Reduction of a pair of roots of unity to normal form -/

/-- Lift a unit residue modulo `M` to a unit modulo `d * M`. -/
private lemma exists_coprime_lift {d M r : ℕ} (hd : 0 < d) (hM : 0 < M)
    (hr : Nat.Coprime r M) : ∃ k : ℕ, Nat.Coprime k (d * M) ∧ k ≡ r [MOD M] := by
  classical
  let S : Finset ℕ := (d * M).primeFactors \ M.primeFactors
  let P : ℕ := ∏ p ∈ S, p
  have hP_cop : Nat.Coprime M P := by
    refine Nat.coprime_of_dvd fun p hp hpM hpP => ?_
    have hmem : ∀ s : Finset ℕ, p ∣ ∏ q ∈ s, q → ∃ q ∈ s, p ∣ q := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro h
        simp only [Finset.prod_empty] at h
        exact absurd h hp.not_dvd_one
      | @insert a s ha ih =>
        intro h
        rw [Finset.prod_insert ha] at h
        rcases hp.dvd_mul.mp h with hpa | hps
        · exact ⟨a, Finset.mem_insert_self a s, hpa⟩
        · rcases ih hps with ⟨q, hqs, hpq⟩
          exact ⟨q, Finset.mem_insert_of_mem hqs, hpq⟩
    rcases hmem S hpP with ⟨q, hqS, hpq⟩
    obtain ⟨hq_dm, hq_notM⟩ := Finset.mem_sdiff.mp hqS
    have hq_prime : q.Prime := (Nat.mem_primeFactors.mp hq_dm).left
    have hp_eq : p = q := ((hq_prime.dvd_iff_eq hp.ne_one).mp hpq).symm
    subst hp_eq
    exact hq_notM (Nat.mem_primeFactors.mpr ⟨hp, hpM, hM.ne'⟩)
  obtain ⟨k, hkM, hkP⟩ := Nat.chineseRemainder hP_cop r 1
  refine ⟨k, ?_, hkM⟩
  refine Nat.coprime_of_dvd fun p hp hpk hpdM => ?_
  by_cases hpM : p ∣ M
  · have hpr : p ∣ r := by
      have hmod : k % p = r % p := (hkM.of_dvd hpM)
      rw [Nat.dvd_iff_mod_eq_zero] at hpk ⊢
      omega
    exact hp.not_dvd_one (hr.gcd_eq_one ▸ Nat.dvd_gcd hpr hpM)
  · have hpS : p ∈ S :=
      Finset.mem_sdiff.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hpdM, (Nat.mul_pos hd hM).ne'⟩,
        fun h => hpM (Nat.mem_primeFactors.mp h).right.left⟩
    have hpP : p ∣ P := Finset.dvd_prod_of_mem id hpS
    have hmod : k % p = 1 % p := hkP.of_dvd hpP
    rw [Nat.dvd_iff_mod_eq_zero] at hpk
    have h1p : 1 % p = 1 := Nat.mod_eq_of_lt hp.one_lt
    omega

/-- For `k` coprime to `N`, the four term sum at exponents `(a, b)` is Galois conjugate to the
one at `(k * a % N, k * b % N)`. -/
private lemma isGaloisConjugate_four_mul {N a b k : ℕ} (hN : 0 < N) (hcop : Nat.Coprime k N) :
    IsGaloisConjugate
      (zeta N ^ a + (zeta N ^ a)⁻¹ + zeta N ^ b + (zeta N ^ b)⁻¹)
      (zeta N ^ (k * a % N) + (zeta N ^ (k * a % N))⁻¹ +
        zeta N ^ (k * b % N) + (zeta N ^ (k * b % N))⁻¹) := by
  have : NeZero N := ⟨hN.ne'⟩
  have halg : IsAlgebraic ℚ (zeta N ^ a + (zeta N ^ a)⁻¹ + zeta N ^ b + (zeta N ^ b)⁻¹) :=
    ((((isCyclotomicInt_zeta_pow N hN a).add
      (IsCyclotomicInt.of_isRootOfUnity (isRootOfUnity_zeta_pow N hN a).inv)).add
      (isCyclotomicInt_zeta_pow N hN b)).add
      (IsCyclotomicInt.of_isRootOfUnity (isRootOfUnity_zeta_pow N hN b).inv)).isAlgebraic
  refine isGaloisConjugate_of_unit (N := N) k hcop halg ?_
  have hu : ((ZMod.unitOfCoprime k hcop : ZMod N)).val = k % N := by
    simp [ZMod.unitOfCoprime, ZMod.val_natCast]
  rw [map_add, map_add, map_add, map_inv₀, map_inv₀,
    cyclotomicRingHom_zeta_pow, cyclotomicRingHom_zeta_pow, hu,
    Nat.mod_mul_mod, Nat.mod_mul_mod]

/-- For `k` coprime to `N`, the five term sum at exponents `(a, b)` is Galois conjugate to the
one at `(k * a % N, k * b % N)`. -/
private lemma isGaloisConjugate_five_mul {N a b k : ℕ} (hN : 0 < N) (hcop : Nat.Coprime k N) :
    IsGaloisConjugate
      (1 + zeta N ^ a + (zeta N ^ a)⁻¹ + zeta N ^ b + (zeta N ^ b)⁻¹)
      (1 + zeta N ^ (k * a % N) + (zeta N ^ (k * a % N))⁻¹ +
        zeta N ^ (k * b % N) + (zeta N ^ (k * b % N))⁻¹) := by
  have : NeZero N := ⟨hN.ne'⟩
  have halg : IsAlgebraic ℚ (1 + zeta N ^ a + (zeta N ^ a)⁻¹ + zeta N ^ b + (zeta N ^ b)⁻¹) :=
    (((((IsCyclotomicInt.one.add (isCyclotomicInt_zeta_pow N hN a)).add
      (IsCyclotomicInt.of_isRootOfUnity (isRootOfUnity_zeta_pow N hN a).inv)).add
      (isCyclotomicInt_zeta_pow N hN b)).add
      (IsCyclotomicInt.of_isRootOfUnity (isRootOfUnity_zeta_pow N hN b).inv))).isAlgebraic
  refine isGaloisConjugate_of_unit (N := N) k hcop halg ?_
  have hu : ((ZMod.unitOfCoprime k hcop : ZMod N)).val = k % N := by
    simp [ZMod.unitOfCoprime, ZMod.val_natCast]
  rw [map_add, map_add, map_add, map_add, map_one, map_inv₀, map_inv₀,
    cyclotomicRingHom_zeta_pow, cyclotomicRingHom_zeta_pow, hu,
    Nat.mod_mul_mod, Nat.mod_mul_mod]

/-- For `0 < N` and any `a` there is `k` coprime to `N` with `k * a % N = Nat.gcd a N % N`. -/
private lemma exists_coprime_mul_mod_eq_gcd {N a : ℕ} (hN_pos : 0 < N) :
    ∃ k : ℕ, Nat.Coprime k N ∧ k * a % N = Nat.gcd a N % N := by
  let d : ℕ := Nat.gcd a N
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right a hN_pos
  have hdvd : d ∣ N := Nat.gcd_dvd_right a N
  have hda : d ∣ a := Nat.gcd_dvd_left a N
  let M' : ℕ := N / d
  have hM'_pos : 0 < M' := Nat.div_pos (Nat.le_of_dvd hN_pos hdvd) hd_pos
  have hNd : d * M' = N := Nat.mul_div_cancel' hdvd
  let q : ℕ := a / d
  have hq_cop : Nat.Coprime q M' := by
    have h := Nat.gcd_div hda hdvd
    rw [Nat.div_self hd_pos] at h
    exact Nat.coprime_iff_gcd_eq_one.mpr h
  have : NeZero M' := ⟨hM'_pos.ne'⟩
  let uq : (ZMod M')ˣ := ZMod.unitOfCoprime q hq_cop
  let r : ℕ := ((uq⁻¹ : (ZMod M')ˣ) : ZMod M').val
  have hr_cop : Nat.Coprime r M' := by
    have hunit : IsUnit ((r : ZMod M')) := by
      dsimp only [r]; rw [ZMod.natCast_zmod_val]; exact (uq⁻¹).isUnit
    exact (ZMod.isUnit_iff_coprime r M').mp hunit
  have hrq : r * q ≡ 1 [MOD M'] := by
    rw [Nat.ModEq, ← ZMod.natCast_eq_natCast_iff']
    rw [Nat.cast_mul, Nat.cast_one]
    have h1 : (r : ZMod M') = (uq⁻¹ : (ZMod M')ˣ) := by dsimp only [r]; rw [ZMod.natCast_zmod_val]
    have h2 : (q : ZMod M') = (uq : (ZMod M')ˣ) := by simp [uq, ZMod.unitOfCoprime]
    rw [h1, h2, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  obtain ⟨k, hk_cop', hk_mod⟩ := exists_coprime_lift hd_pos hM'_pos hr_cop
  refine ⟨k, hNd ▸ hk_cop', ?_⟩
  have hkq : k * q ≡ 1 [MOD M'] := (hk_mod.mul_right q).trans hrq
  have hmul : d * (k * q) ≡ d * 1 [MOD d * M'] := hkq.mul_left' d
  rw [mul_one, show d * (k * q) = k * (d * q) by ring, Nat.mul_div_cancel' hda, hNd] at hmul
  exact hmul

/-- Fold a residue `b'' < N` into `[0, N / 2]` while preserving `gcd · N` and `ζ_N^b + ζ_N^{-b}`. -/
private lemma fold_residue_half {N b'' : ℕ} (hlt : b'' < N) :
    ∃ b : ℕ, b ≤ N / 2 ∧ Nat.gcd b N = Nat.gcd b'' N ∧
      zeta N ^ b'' + (zeta N ^ b'')⁻¹ = zeta N ^ b + (zeta N ^ b)⁻¹ := by
  by_cases hle : b'' ≤ N / 2
  · exact ⟨b'', hle, rfl, rfl⟩
  · refine ⟨N - b'', by omega, ?_, ?_⟩
    · have hleN : b'' ≤ N := le_of_lt hlt
      apply Nat.dvd_antisymm
      · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
        have hsub := Nat.dvd_sub (Nat.gcd_dvd_right (N - b'') N) (Nat.gcd_dvd_left (N - b'') N)
        rwa [Nat.sub_sub_self hleN] at hsub
      · refine Nat.dvd_gcd (Nat.dvd_sub (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))
          (Nat.gcd_dvd_right _ _)
    · have hleN : b'' ≤ N := le_of_lt hlt
      have hinv : (zeta N ^ b'')⁻¹ = zeta N ^ (N - b'') :=
        (eq_inv_of_mul_eq_one_right (by
          rw [← pow_add, Nat.add_sub_cancel' hleN, zeta_pow_self])).symm
      rw [← hinv, inv_inv, add_comm]

/-- Normal form for a pair of roots of unity `(ω₁, ω₂)`: there are `N`, `d`, `b` with `0 < N`,
`0 < d`, `d * d ≤ N`, `d ∣ N`, `b ≤ N / 2`, `d ≤ Nat.gcd b N` and `Nat.Coprime d (Nat.gcd b N)`
such that `ω₁ + ω₁⁻¹ + ω₂ + ω₂⁻¹` is Galois conjugate to `ζ_N^d + ζ_N^{-d} + ζ_N^b + ζ_N^{-b}`
and `1 + ω₁ + ω₁⁻¹ + ω₂ + ω₂⁻¹` is Galois conjugate to `1 + ζ_N^d + ζ_N^{-d} + ζ_N^b + ζ_N^{-b}`
(the exponent `d` is written `d % N`, which only differs when `N = 1`). -/
theorem exists_reduced_pair_of_two_roots {ω₁ ω₂ : ℂ}
    (hω₁ : IsRootOfUnity ω₁) (hω₂ : IsRootOfUnity ω₂) :
    ∃ N d b : ℕ, 0 < N ∧ 0 < d ∧ d * d ≤ N ∧ d ∣ N ∧ b ≤ N / 2 ∧
      d ≤ Nat.gcd b N ∧ Nat.Coprime d (Nat.gcd b N) ∧
      IsGaloisConjugate (ω₁ + ω₁⁻¹ + ω₂ + ω₂⁻¹)
        (zeta N ^ (d % N) + (zeta N ^ (d % N))⁻¹ + zeta N ^ b + (zeta N ^ b)⁻¹) ∧
      IsGaloisConjugate (1 + ω₁ + ω₁⁻¹ + ω₂ + ω₂⁻¹)
        (1 + zeta N ^ (d % N) + (zeta N ^ (d % N))⁻¹ + zeta N ^ b + (zeta N ^ b)⁻¹) := by
  rcases isRootOfUnity_iff.mp hω₁ with ⟨m₁, hm₁, h1⟩
  rcases isRootOfUnity_iff.mp hω₂ with ⟨m₂, hm₂, h2⟩
  let M : ℕ := m₁ * m₂
  have hM : 0 < M := Nat.mul_pos hm₁ hm₂
  have : NeZero M := ⟨hM.ne'⟩
  have h1M : ω₁ ^ M = 1 := by dsimp only [M]; rw [pow_mul, h1, one_pow]
  have h2M : ω₂ ^ M = 1 := by dsimp only [M]; rw [mul_comm, pow_mul, h2, one_pow]
  obtain ⟨a₀, _, ha₀⟩ := (isPrimitiveRoot_zeta hM).eq_pow_of_pow_eq_one h1M
  obtain ⟨b₀, _, hb₀⟩ := (isPrimitiveRoot_zeta hM).eq_pow_of_pow_eq_one h2M
  -- Divide out `g = gcd(a₀, gcd(b₀, M))` so `gcd(a, gcd(b, N)) = 1`:
  let g : ℕ := Nat.gcd a₀ (Nat.gcd b₀ M)
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right a₀ (Nat.gcd_pos_of_pos_right b₀ hM)
  have hgM : g ∣ M := (Nat.gcd_dvd_right a₀ _).trans (Nat.gcd_dvd_right b₀ M)
  have hga : g ∣ a₀ := Nat.gcd_dvd_left a₀ _
  have hgb : g ∣ b₀ := (Nat.gcd_dvd_right a₀ _).trans (Nat.gcd_dvd_left b₀ M)
  let N : ℕ := M / g
  have hN_pos : 0 < N := Nat.div_pos (Nat.le_of_dvd hM hgM) hg_pos
  have hMg : N * g = M := Nat.div_mul_cancel hgM
  let a₁ : ℕ := a₀ / g
  let b₁ : ℕ := b₀ / g
  have hζ_div : ∀ (x : ℕ), g ∣ x → zeta M ^ x = zeta N ^ (x / g) := fun x hgx => by
    have h1 := zeta_eq_zeta_mul_pow (d := N) (k := g) hN_pos hg_pos
    rw [hMg] at h1
    calc zeta M ^ x = zeta M ^ (g * (x / g)) := by rw [Nat.mul_div_cancel' hgx]
      _ = (zeta M ^ g) ^ (x / g) := by rw [pow_mul]
      _ = zeta N ^ (x / g) := by rw [← h1]
  have hω₁_eq : ω₁ = zeta N ^ a₁ := ha₀.symm.trans (hζ_div a₀ hga)
  have hω₂_eq : ω₂ = zeta N ^ b₁ := hb₀.symm.trans (hζ_div b₀ hgb)
  have hcop_all : Nat.gcd a₁ (Nat.gcd b₁ N) = 1 := by
    have hmul : g * Nat.gcd a₁ (Nat.gcd b₁ N) = g := by
      calc g * Nat.gcd a₁ (Nat.gcd b₁ N)
          = Nat.gcd (g * a₁) (g * Nat.gcd b₁ N) := (Nat.gcd_mul_left g a₁ _).symm
        _ = Nat.gcd (g * a₁) (Nat.gcd (g * b₁) (g * N)) := by rw [← Nat.gcd_mul_left]
        _ = Nat.gcd a₀ (Nat.gcd b₀ M) := by
            rw [Nat.mul_div_cancel' hga, Nat.mul_div_cancel' hgb, mul_comm g N, hMg]
        _ = g := rfl
    nlinarith
  -- Swap `(a₁, b₁)` if needed so `gcd(a, N) ≤ gcd(b, N)`:
  have hswap : ∃ a b : ℕ, Nat.gcd a N ≤ Nat.gcd b N ∧ Nat.gcd a (Nat.gcd b N) = 1 ∧
      ω₁ + ω₁⁻¹ + ω₂ + ω₂⁻¹ = zeta N ^ a + (zeta N ^ a)⁻¹ + zeta N ^ b + (zeta N ^ b)⁻¹ ∧
      1 + ω₁ + ω₁⁻¹ + ω₂ + ω₂⁻¹ =
        1 + zeta N ^ a + (zeta N ^ a)⁻¹ + zeta N ^ b + (zeta N ^ b)⁻¹ := by
    by_cases hle : Nat.gcd a₁ N ≤ Nat.gcd b₁ N
    · exact ⟨a₁, b₁, hle, hcop_all, by rw [hω₁_eq, hω₂_eq], by rw [hω₁_eq, hω₂_eq]⟩
    · refine ⟨b₁, a₁, le_of_not_ge hle, ?_, by rw [hω₁_eq, hω₂_eq]; ring,
        by rw [hω₁_eq, hω₂_eq]; ring⟩
      rw [← Nat.gcd_assoc, Nat.gcd_comm b₁ a₁, Nat.gcd_assoc]; exact hcop_all
  rcases hswap with ⟨a, b', hgle, hcop_ab, h4_eq, h5_eq⟩
  let d : ℕ := Nat.gcd a N
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right a hN_pos
  have hdvd : d ∣ N := Nat.gcd_dvd_right a N
  have hda : d ∣ a := Nat.gcd_dvd_left a N
  have hcop_dg : Nat.Coprime d (Nat.gcd b' N) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    apply Nat.dvd_one.mp
    have h1 : Nat.gcd d (Nat.gcd b' N) ∣ a := (Nat.gcd_dvd_left _ _).trans hda
    have h2 : Nat.gcd d (Nat.gcd b' N) ∣ Nat.gcd b' N := Nat.gcd_dvd_right _ _
    exact hcop_ab ▸ Nat.dvd_gcd h1 h2
  have hdsq : d * d ≤ N := by
    have hmul_dvd : d * Nat.gcd b' N ∣ N :=
      hcop_dg.mul_dvd_of_dvd_of_dvd hdvd (Nat.gcd_dvd_right b' N)
    have hleN : d * Nat.gcd b' N ≤ N := Nat.le_of_dvd hN_pos hmul_dvd
    exact (Nat.mul_le_mul_left d hgle).trans hleN
  -- Conjugate by `k` coprime to `N` sending `a ↦ d mod N`:
  obtain ⟨k, hk_cop, hka⟩ := exists_coprime_mul_mod_eq_gcd (a := a) hN_pos
  -- Now fold `b'' = k * b' % N` into `[0, N / 2]`:
  let b'' : ℕ := k * b' % N
  have hgcd_b'' : Nat.gcd b'' N = Nat.gcd b' N := by
    calc Nat.gcd (k * b' % N) N = Nat.gcd N (k * b') := (Nat.gcd_rec N (k * b')).symm
      _ = Nat.gcd (k * b') N := Nat.gcd_comm _ _
      _ = Nat.gcd b' N := hk_cop.gcd_mul_left_cancel b'
  obtain ⟨b, hb_le, hgcd_fold, hzb⟩ := fold_residue_half (Nat.mod_lt (k * b') hN_pos)
  have hgcd_b : Nat.gcd b N = Nat.gcd b' N := hgcd_fold.trans hgcd_b''
  refine ⟨N, d, b, hN_pos, hd_pos, hdsq, hdvd, hb_le, hgcd_b ▸ hgle, hgcd_b ▸ hcop_dg, ?_, ?_⟩
  · rw [h4_eq]
    have hconj := isGaloisConjugate_four_mul (a := a) (b := b') hN_pos hk_cop
    rw [hka] at hconj
    have heq : zeta N ^ (d % N) + (zeta N ^ (d % N))⁻¹ + zeta N ^ b'' + (zeta N ^ b'')⁻¹ =
        zeta N ^ (d % N) + (zeta N ^ (d % N))⁻¹ + zeta N ^ b + (zeta N ^ b)⁻¹ := by
      linear_combination hzb
    rwa [← heq]
  · rw [h5_eq]
    have hconj := isGaloisConjugate_five_mul (a := a) (b := b') hN_pos hk_cop
    rw [hka] at hconj
    have heq : 1 + zeta N ^ (d % N) + (zeta N ^ (d % N))⁻¹ + zeta N ^ b'' + (zeta N ^ b'')⁻¹ =
        1 + zeta N ^ (d % N) + (zeta N ^ (d % N))⁻¹ + zeta N ^ b + (zeta N ^ b)⁻¹ := by
      linear_combination hzb
    rwa [← heq]

/-! ### Conjugates, closed forms and numerical bounds for the survivors -/

/-- For `k` coprime to `N`, `|2 cos(2πka/N) + 2 cos(2πkb/N)|` is at most the house of the four
term sum at `(N, a, b)`. -/
private lemma cos_sum_four_le_house {N a b k : ℕ} (hN : 0 < N) (hcop : Nat.Coprime k N) :
    |2 * Real.cos (2 * Real.pi * ((k * a % N : ℕ) : ℝ) / N) +
      2 * Real.cos (2 * Real.pi * ((k * b % N : ℕ) : ℝ) / N)| ≤
      house (zeta N ^ a + (zeta N ^ a)⁻¹ + zeta N ^ b + (zeta N ^ b)⁻¹) := by
  have hconj := isGaloisConjugate_four_mul (a := a) (b := b) hN hcop
  rw [house_eq_of_isGaloisConjugate hconj]
  have heq : zeta N ^ (k * a % N) + (zeta N ^ (k * a % N))⁻¹ +
      zeta N ^ (k * b % N) + (zeta N ^ (k * b % N))⁻¹ =
      ((2 * Real.cos (2 * Real.pi * ((k * a % N : ℕ) : ℝ) / N) +
        2 * Real.cos (2 * Real.pi * ((k * b % N : ℕ) : ℝ) / N) : ℝ) : ℂ) := by
    rw [add_assoc (zeta N ^ (k * a % N) + (zeta N ^ (k * a % N))⁻¹),
      zeta_pow_add_inv hN (k * a % N), zeta_pow_add_inv hN (k * b % N)]
    push_cast; ring
  have hle := self_norm_le_house hconj.isAlgebraic_right
  rw [heq, Complex.norm_real, Real.norm_eq_abs] at hle
  rwa [← heq] at hle

/-- For `k` coprime to `N`, `|1 + 2 cos(2πka/N) + 2 cos(2πkb/N)|` is at most the house of the five
term sum at `(N, a, b)`. -/
private lemma cos_sum_five_le_house {N a b k : ℕ} (hN : 0 < N) (hcop : Nat.Coprime k N) :
    |1 + 2 * Real.cos (2 * Real.pi * ((k * a % N : ℕ) : ℝ) / N) +
      2 * Real.cos (2 * Real.pi * ((k * b % N : ℕ) : ℝ) / N)| ≤
      house (1 + zeta N ^ a + (zeta N ^ a)⁻¹ + zeta N ^ b + (zeta N ^ b)⁻¹) := by
  have hconj := isGaloisConjugate_five_mul (a := a) (b := b) hN hcop
  rw [house_eq_of_isGaloisConjugate hconj]
  have heq : 1 + zeta N ^ (k * a % N) + (zeta N ^ (k * a % N))⁻¹ +
      zeta N ^ (k * b % N) + (zeta N ^ (k * b % N))⁻¹ =
      ((1 + 2 * Real.cos (2 * Real.pi * ((k * a % N : ℕ) : ℝ) / N) +
        2 * Real.cos (2 * Real.pi * ((k * b % N : ℕ) : ℝ) / N) : ℝ) : ℂ) := by
    have hsplit : 1 + zeta N ^ (k * a % N) + (zeta N ^ (k * a % N))⁻¹ +
        zeta N ^ (k * b % N) + (zeta N ^ (k * b % N))⁻¹ =
        1 + (zeta N ^ (k * a % N) + (zeta N ^ (k * a % N))⁻¹) +
        (zeta N ^ (k * b % N) + (zeta N ^ (k * b % N))⁻¹) := by ring
    rw [hsplit, zeta_pow_add_inv hN (k * a % N), zeta_pow_add_inv hN (k * b % N)]
    push_cast; ring
  have hle := self_norm_le_house hconj.isAlgebraic_right
  rw [heq, Complex.norm_real, Real.norm_eq_abs] at hle
  rwa [← heq] at hle

private lemma zeta5_sum_eq_zero :
    1 + zeta 5 + zeta 5 ^ 2 + zeta 5 ^ 3 + zeta 5 ^ 4 = 0 := by
  have h1 : (zeta 5 - 1) * (1 + zeta 5 + zeta 5 ^ 2 + zeta 5 ^ 3 + zeta 5 ^ 4) =
      zeta 5 ^ 5 - 1 := by ring
  rw [zeta_pow_self, sub_self] at h1
  have hne : zeta 5 ≠ 1 := by
    intro h; have := (isPrimitiveRoot_zeta (by norm_num : 0 < 5)).dvd_of_pow_eq_one 1
      (by simpa using h); norm_num at this
  exact (mul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr hne)

private lemma zeta7_sum_eq_zero :
    1 + zeta 7 + zeta 7 ^ 2 + zeta 7 ^ 3 + zeta 7 ^ 4 + zeta 7 ^ 5 + zeta 7 ^ 6 = 0 := by
  have h1 : (zeta 7 - 1) * (1 + zeta 7 + zeta 7 ^ 2 + zeta 7 ^ 3 + zeta 7 ^ 4 +
      zeta 7 ^ 5 + zeta 7 ^ 6) = zeta 7 ^ 7 - 1 := by ring
  rw [zeta_pow_self, sub_self] at h1
  have hne : zeta 7 ≠ 1 := by
    intro h; have := (isPrimitiveRoot_zeta (by norm_num : 0 < 7)).dvd_of_pow_eq_one 1
      (by simpa using h); norm_num at this
  exact (mul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr hne)

private lemma sqrt5_eq_zeta5 :
    (exc2 : ℂ) = 1 + zeta 5 ^ 1 + (zeta 5 ^ 1)⁻¹ + zeta 5 ^ 1 + (zeta 5 ^ 1)⁻¹ := by
  rw [exc2_def]
  have hinv : (zeta 5)⁻¹ = zeta 5 ^ 4 :=
    (eq_inv_of_mul_eq_one_right (by rw [← pow_succ', zeta_pow_self])).symm
  have h1 : 1 + zeta 5 ^ 1 + (zeta 5 ^ 1)⁻¹ + zeta 5 ^ 1 + (zeta 5 ^ 1)⁻¹ =
      zeta 5 + zeta 5 ^ 4 - zeta 5 ^ 2 - zeta 5 ^ 3 := by
    rw [pow_one, hinv]; linear_combination zeta5_sum_eq_zero
  rw [h1]
  have hsq : (zeta 5 + zeta 5 ^ 4 - zeta 5 ^ 2 - zeta 5 ^ 3) ^ 2 = ((Real.sqrt 5 : ℝ) : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
    have h6 : zeta 5 ^ 6 = zeta 5 := by rw [zeta_pow_mod]; norm_num
    have h7 : zeta 5 ^ 7 = zeta 5 ^ 2 := by rw [zeta_pow_mod]
    have h8 : zeta 5 ^ 8 = zeta 5 ^ 3 := by rw [zeta_pow_mod]
    have h5 : zeta 5 ^ 5 = 1 := zeta_pow_self 5
    calc (zeta 5 + zeta 5 ^ 4 - zeta 5 ^ 2 - zeta 5 ^ 3) ^ 2
        = zeta 5 ^ 2 + zeta 5 ^ 8 + zeta 5 ^ 4 + zeta 5 ^ 6 + 4 * zeta 5 ^ 5 -
          2 * (zeta 5 ^ 3 + zeta 5 ^ 4 + zeta 5 ^ 6 + zeta 5 ^ 7) := by ring
      _ = 5 - (1 + zeta 5 + zeta 5 ^ 2 + zeta 5 ^ 3 + zeta 5 ^ 4) := by
          rw [h5, h6, h7, h8]; ring
      _ = 5 := by rw [zeta5_sum_eq_zero]; ring
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
  · exact h.symm
  · exfalso
    have hre := congr_arg Complex.re h
    have hre_lhs : (zeta 5 + zeta 5 ^ 4 - zeta 5 ^ 2 - zeta 5 ^ 3).re =
        2 * Real.cos (2 * Real.pi / 5) - 2 * Real.cos (4 * Real.pi / 5) := by
      simp only [Complex.sub_re, Complex.add_re]
      have h1' : (zeta 5).re = Real.cos (2 * Real.pi / 5) := by
        simpa using re_zeta_pow (by norm_num : 0 < 5) 1
      have h4' : (zeta 5 ^ 4).re = Real.cos (2 * Real.pi / 5) := by
        rw [re_zeta_pow (by norm_num : 0 < 5) 4]
        have : 2 * Real.pi * (4 : ℕ) / (5 : ℕ) = -(2 * Real.pi / 5) + 2 * Real.pi := by
          push_cast; ring
        rw [this, Real.cos_add_two_pi, Real.cos_neg]
      have h2' : (zeta 5 ^ 2).re = Real.cos (4 * Real.pi / 5) := by
        rw [re_zeta_pow (by norm_num : 0 < 5) 2]; congr 1; push_cast; ring
      have h3' : (zeta 5 ^ 3).re = Real.cos (4 * Real.pi / 5) := by
        rw [re_zeta_pow (by norm_num : 0 < 5) 3]
        have : 2 * Real.pi * (3 : ℕ) / (5 : ℕ) = -(4 * Real.pi / 5) + 2 * Real.pi := by
          push_cast; ring
        rw [this, Real.cos_add_two_pi, Real.cos_neg]
      rw [h1', h4', h2', h3']; ring
    rw [hre_lhs, Complex.neg_re, Complex.ofReal_re] at hre
    have hpi : 0 < Real.pi := Real.pi_pos
    have hc1 : 0 < Real.cos (2 * Real.pi / 5) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have hc2 : Real.cos (4 * Real.pi / 5) < 0 := by
      rw [show 4 * Real.pi / 5 = Real.pi - Real.pi / 5 by ring, Real.cos_pi_sub]
      linarith [Real.cos_pos_of_mem_Ioo (x := Real.pi / 5) ⟨by linarith, by linarith⟩]
    have hs5 : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
    linarith

private lemma sqrt5_eq_zeta10 :
    (exc2 : ℂ) = zeta 10 ^ 1 + (zeta 10 ^ 1)⁻¹ + zeta 10 ^ 2 + (zeta 10 ^ 2)⁻¹ := by
  rw [sqrt5_eq_zeta5]
  have hm1 : (-1 : ℂ) = zeta 10 ^ 5 := neg_one_eq_zeta_even 5 (by norm_num)
  have h5_10 : zeta 5 = zeta 10 ^ 2 :=
    zeta_eq_zeta_mul_pow (d := 5) (k := 2) (by norm_num) (by norm_num)
  have hinv1 : (zeta 10 ^ 1)⁻¹ = zeta 10 ^ 9 :=
    (eq_inv_of_mul_eq_one_right (by rw [← pow_add, zeta_pow_self])).symm
  have hinv2 : (zeta 10 ^ 2)⁻¹ = zeta 10 ^ 8 :=
    (eq_inv_of_mul_eq_one_right (by rw [← pow_add, zeta_pow_self])).symm
  have hinv5 : (zeta 5 ^ 1)⁻¹ = zeta 5 ^ 4 :=
    (eq_inv_of_mul_eq_one_right (by rw [pow_one, ← pow_succ', zeta_pow_self])).symm
  have h10_1 : zeta 10 ^ 1 = -(zeta 5 ^ 3) := by
    calc zeta 10 ^ 1 = zeta 10 ^ 11 := by conv_rhs => rw [zeta_pow_mod]
      _ = zeta 10 ^ 5 * zeta 10 ^ 6 := by ring
      _ = -(zeta 5 ^ 3) := by rw [← hm1, h5_10, ← pow_mul]; ring
  have h10_9 : zeta 10 ^ 9 = -(zeta 5 ^ 2) := by
    calc zeta 10 ^ 9 = zeta 10 ^ 5 * zeta 10 ^ 4 := by ring
      _ = -(zeta 5 ^ 2) := by rw [← hm1, h5_10, ← pow_mul]; ring
  rw [hinv1, hinv2, hinv5, pow_one, h10_1, h10_9, ← h5_10]
  have h8 : zeta 10 ^ 8 = zeta 5 ^ 4 := by rw [h5_10, ← pow_mul]
  rw [h8]; linear_combination zeta5_sum_eq_zero

private lemma exc4_eq_zeta40 :
    (exc4 : ℂ) = zeta 40 ^ 1 + (zeta 40 ^ 1)⁻¹ + zeta 40 ^ 9 + (zeta 40 ^ 9)⁻¹ := by
  rw [exc4_def, add_assoc (zeta 40 ^ 1 + (zeta 40 ^ 1)⁻¹),
    zeta_pow_add_inv (by norm_num : 0 < 40) 1, zeta_pow_add_inv (by norm_num : 0 < 40) 9]
  norm_cast
  have h1 : 2 * Real.pi * 1 / 40 = Real.pi / 20 := by ring
  have h9 : 2 * Real.pi * 9 / 40 = 9 * Real.pi / 20 := by ring
  rw [h1, h9]
  have hsum : Real.cos (Real.pi / 20) + Real.cos (9 * Real.pi / 20) =
      2 * Real.cos (Real.pi / 4) * Real.cos (Real.pi / 5) := by
    rw [Real.cos_add_cos]
    have ha : (Real.pi / 20 + 9 * Real.pi / 20) / 2 = Real.pi / 4 := by ring
    have hb : (Real.pi / 20 - 9 * Real.pi / 20) / 2 = -(Real.pi / 5) := by ring
    rw [ha, hb, Real.cos_neg]
  have hcos5 : 2 * Real.cos (Real.pi / 5) = (1 + Real.sqrt 5) / 2 := by
    have h10 := congr_arg Complex.re sqrt5_eq_zeta10
    rw [exc2_def, Complex.ofReal_re, add_assoc (zeta 10 ^ 1 + (zeta 10 ^ 1)⁻¹),
      zeta_pow_add_inv (by norm_num : 0 < 10) 1, zeta_pow_add_inv (by norm_num : 0 < 10) 2,
      ← Complex.ofReal_add, Complex.ofReal_re] at h10
    have ha1 : 2 * Real.pi * (1 : ℕ) / (10 : ℕ) = Real.pi / 5 := by push_cast; ring
    have ha2 : 2 * Real.pi * (2 : ℕ) / (10 : ℕ) = 2 * Real.pi / 5 := by push_cast; ring
    rw [ha1, ha2] at h10
    have hsum5 : 2 * Real.cos (Real.pi / 5) - 2 * Real.cos (2 * Real.pi / 5) = 1 := by
      have hz := congr_arg Complex.re zeta5_sum_eq_zero
      simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at hz
      have hr1 : (zeta 5).re = Real.cos (2 * Real.pi / 5) := by
        simpa using re_zeta_pow (by norm_num : 0 < 5) 1
      have hr4 : (zeta 5 ^ 4).re = Real.cos (2 * Real.pi / 5) := by
        rw [re_zeta_pow (by norm_num : 0 < 5) 4]
        have : 2 * Real.pi * (4 : ℕ) / (5 : ℕ) = -(2 * Real.pi / 5) + 2 * Real.pi := by
          push_cast; ring
        rw [this, Real.cos_add_two_pi, Real.cos_neg]
      have hr2 : (zeta 5 ^ 2).re = -Real.cos (Real.pi / 5) := by
        rw [re_zeta_pow (by norm_num : 0 < 5) 2]
        have : 2 * Real.pi * (2 : ℕ) / (5 : ℕ) = Real.pi - Real.pi / 5 := by push_cast; ring
        rw [this, Real.cos_pi_sub]
      have hr3 : (zeta 5 ^ 3).re = -Real.cos (Real.pi / 5) := by
        rw [re_zeta_pow (by norm_num : 0 < 5) 3]
        have : 2 * Real.pi * (3 : ℕ) / (5 : ℕ) = Real.pi / 5 + Real.pi := by push_cast; ring
        rw [this, Real.cos_add_pi]
      rw [hr1, hr2, hr3, hr4] at hz; linarith
    linarith
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hs2sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  calc (1 + Real.sqrt 5) / Real.sqrt 2
      = Real.sqrt 2 * ((1 + Real.sqrt 5) / 2) := by
          rw [div_eq_iff hs2]; linear_combination -((1 + Real.sqrt 5) / 2) * hs2sq
    _ = Real.sqrt 2 * (2 * Real.cos (Real.pi / 5)) := by rw [hcos5]
    _ = 2 * (2 * Real.cos (Real.pi / 4) * Real.cos (Real.pi / 5)) := by
          rw [Real.cos_pi_div_four]; ring
    _ = 2 * Real.cos (Real.pi / 20) + 2 * Real.cos (9 * Real.pi / 20) := by
          rw [← hsum]; ring

private lemma exc9_eq_zeta24 :
    (exc9 : ℂ) = zeta 24 ^ 1 + (zeta 24 ^ 1)⁻¹ + zeta 24 ^ 5 + (zeta 24 ^ 5)⁻¹ := by
  rw [exc9_def, add_assoc (zeta 24 ^ 1 + (zeta 24 ^ 1)⁻¹),
    zeta_pow_add_inv (by norm_num : 0 < 24) 1, zeta_pow_add_inv (by norm_num : 0 < 24) 5]
  norm_cast
  have h1 : 2 * Real.pi * 1 / 24 = Real.pi / 12 := by ring
  have h5 : 2 * Real.pi * 5 / 24 = 5 * Real.pi / 12 := by ring
  rw [h1, h5]
  have hsum : Real.cos (Real.pi / 12) + Real.cos (5 * Real.pi / 12) =
      2 * Real.cos (Real.pi / 4) * Real.cos (Real.pi / 6) := by
    rw [Real.cos_add_cos]
    have ha : (Real.pi / 12 + 5 * Real.pi / 12) / 2 = Real.pi / 4 := by ring
    have hb : (Real.pi / 12 - 5 * Real.pi / 12) / 2 = -(Real.pi / 6) := by ring
    rw [ha, hb, Real.cos_neg]
  have hsq6 : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  calc Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := hsq6
    _ = 2 * (2 * Real.cos (Real.pi / 4) * Real.cos (Real.pi / 6)) := by
          rw [Real.cos_pi_div_four, Real.cos_pi_div_six]; ring
    _ = 2 * Real.cos (Real.pi / 12) + 2 * Real.cos (5 * Real.pi / 12) := by
          rw [← hsum]; ring

private lemma neg_exc3_eq_zeta7_2_3 :
    (-(exc3 : ℂ)) = zeta 7 ^ 2 + (zeta 7 ^ 2)⁻¹ + zeta 7 ^ 3 + (zeta 7 ^ 3)⁻¹ := by
  rw [exc3_def]
  have h1 : zeta 7 ^ 1 + (zeta 7 ^ 1)⁻¹ = ((2 * Real.cos (2 * Real.pi / 7) : ℝ) : ℂ) := by
    rw [zeta_pow_add_inv (by norm_num : 0 < 7) 1]; congr 3; push_cast; ring
  have hi1 : (zeta 7 ^ 1)⁻¹ = zeta 7 ^ 6 :=
    (eq_inv_of_mul_eq_one_right (by rw [← pow_add, zeta_pow_self])).symm
  have hi2 : (zeta 7 ^ 2)⁻¹ = zeta 7 ^ 5 :=
    (eq_inv_of_mul_eq_one_right (by rw [← pow_add, zeta_pow_self])).symm
  have hi3 : (zeta 7 ^ 3)⁻¹ = zeta 7 ^ 4 :=
    (eq_inv_of_mul_eq_one_right (by rw [← pow_add, zeta_pow_self])).symm
  rw [Complex.ofReal_add, Complex.ofReal_one, ← h1, hi1, hi2, hi3, pow_one]
  linear_combination -zeta7_sum_eq_zero

private lemma exc3_eq_zeta14_1_3 :
    (exc3 : ℂ) = zeta 14 ^ 1 + (zeta 14 ^ 1)⁻¹ + zeta 14 ^ 3 + (zeta 14 ^ 3)⁻¹ := by
  have hneg := congr_arg Neg.neg neg_exc3_eq_zeta7_2_3
  rw [neg_neg] at hneg
  rw [hneg]
  have hm1 : (-1 : ℂ) = zeta 14 ^ 7 := neg_one_eq_zeta_even 7 (by norm_num)
  have h7_14 : zeta 7 = zeta 14 ^ 2 :=
    zeta_eq_zeta_mul_pow (d := 7) (k := 2) (by norm_num) (by norm_num)
  have hi1 : (zeta 14 ^ 1)⁻¹ = zeta 14 ^ 13 :=
    (eq_inv_of_mul_eq_one_right (by rw [← pow_add, zeta_pow_self])).symm
  have hi3 : (zeta 14 ^ 3)⁻¹ = zeta 14 ^ 11 :=
    (eq_inv_of_mul_eq_one_right (by rw [← pow_add, zeta_pow_self])).symm
  have hi2 : (zeta 7 ^ 2)⁻¹ = zeta 7 ^ 5 :=
    (eq_inv_of_mul_eq_one_right (by rw [← pow_add, zeta_pow_self])).symm
  have hi3' : (zeta 7 ^ 3)⁻¹ = zeta 7 ^ 4 :=
    (eq_inv_of_mul_eq_one_right (by rw [← pow_add, zeta_pow_self])).symm
  have e1 : -(zeta 7 ^ 4) = zeta 14 ^ 1 := by
    calc -(zeta 7 ^ 4) = zeta 14 ^ 7 * zeta 14 ^ 8 := by rw [← hm1, h7_14, ← pow_mul]; ring
      _ = zeta 14 ^ 1 := by rw [zeta_mul_zeta_pow]
  have e13 : -(zeta 7 ^ 3) = zeta 14 ^ 13 := by
    calc -(zeta 7 ^ 3) = zeta 14 ^ 7 * zeta 14 ^ 6 := by rw [← hm1, h7_14, ← pow_mul]; ring
      _ = zeta 14 ^ 13 := by rw [zeta_mul_zeta_pow]
  have e3 : -(zeta 7 ^ 5) = zeta 14 ^ 3 := by
    calc -(zeta 7 ^ 5) = zeta 14 ^ 7 * zeta 14 ^ 10 := by rw [← hm1, h7_14, ← pow_mul]; ring
      _ = zeta 14 ^ 3 := by rw [zeta_mul_zeta_pow]
  have e11 : -(zeta 7 ^ 2) = zeta 14 ^ 11 := by
    calc -(zeta 7 ^ 2) = zeta 14 ^ 7 * zeta 14 ^ 4 := by rw [← hm1, h7_14, ← pow_mul]; ring
      _ = zeta 14 ^ 11 := by rw [zeta_mul_zeta_pow]
  rw [hi1, hi3, hi2, hi3']
  linear_combination e1 + e13 + e3 + e11

private lemma cos_two_pi_div_11_add_four_gt :
    4 * Real.cos (2 * Real.pi / 7) <
      2 * Real.cos (2 * Real.pi / 11) + 2 * Real.cos (4 * Real.pi / 11) := by
  have hpi_lt : Real.pi < 3.1416 := Real.pi_lt_d4
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hcos_lb : ∀ x : ℝ, 1 - x ^ 2 / 2 ≤ Real.cos x := fun x => Real.one_sub_sq_div_two_le_cos
  -- Half-angle chain from `π/11` → `2π/11` → `4π/11`:
  have h1 : (0.9592 : ℝ) < Real.cos (Real.pi / 11) := by
    have hsq : (Real.pi / 11) ^ 2 < (0.2856 : ℝ) ^ 2 := by nlinarith
    linarith [hcos_lb (Real.pi / 11)]
  have h2 : (0.8401 : ℝ) < Real.cos (2 * Real.pi / 11) := by
    rw [show 2 * Real.pi / 11 = 2 * (Real.pi / 11) by ring, Real.cos_two_mul]
    nlinarith
  have h4 : (0.4115 : ℝ) < Real.cos (4 * Real.pi / 11) := by
    rw [show 4 * Real.pi / 11 = 2 * (2 * Real.pi / 11) by ring, Real.cos_two_mul]
    nlinarith
  linarith [four_cos_two_pi_div_seven_lt_five_halves]

/-! ### The 25 triples of `survivors4` -/

private lemma sin_gt_of_bounds {x lo hi c : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1)
    (hlo : lo < x) (hhi : x < hi) (hc : c ≤ lo - hi ^ 3 / 6 - hi ^ 5 / 100) :
    c < Real.sin x := by
  have hb := Real.sin_bound (x := x) (by rw [abs_of_nonneg h0]; exact h1)
  rw [abs_le, abs_of_nonneg h0] at hb
  have h3 : x ^ 3 < hi ^ 3 := pow_lt_pow_left₀ hhi h0 (by norm_num)
  have h5 : x ^ 5 < hi ^ 5 := pow_lt_pow_left₀ hhi h0 (by norm_num)
  linarith [hb.left]

private lemma cos_two_pi_div_five_gt : (0.28 : ℝ) < Real.cos (2 * Real.pi / 5) := by
  rw [show 2 * Real.pi / 5 = 2 * (Real.pi / 5) by ring, Real.cos_two_mul]
  have hpi_lt : Real.pi < 3.1416 := Real.pi_lt_d4
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have h5 : (0.802 : ℝ) < Real.cos (Real.pi / 5) := by
    have hsq : (Real.pi / 5) ^ 2 < (0.629 : ℝ) ^ 2 := by nlinarith
    linarith [Real.one_sub_sq_div_two_le_cos (x := Real.pi / 5)]
  nlinarith

private lemma survivors4_classified_part1a {N a b : ℕ}
    (hmem : (N, a, b) ∈ [(5, 1, 0), (5, 1, 2), (7, 1, 2), (7, 1, 3), (10, 1, 2), (10, 1, 3)])
    (hnum : numRoots (zeta N ^ a + (zeta N ^ a)⁻¹ + zeta N ^ b + (zeta N ^ b)⁻¹) = 4) :
    4 * Real.cos (2 * Real.pi / 7) ≤
      house (zeta N ^ a + (zeta N ^ a)⁻¹ + zeta N ^ b + (zeta N ^ b)⁻¹) ∨
      ConjTenExceptions (zeta N ^ a + (zeta N ^ a)⁻¹ + zeta N ^ b + (zeta N ^ b)⁻¹) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · -- `(5, 1, 0)`: `2 cos(2π/5) + 2 > 2.56 > 2.502`
    left
    have hle := cos_sum_four_le_house (N := 5) (a := 1) (b := 0) (k := 1) (by norm_num) (by decide)
    have h0 : 2 * Real.pi * ((1 * 0 % 5 : ℕ) : ℝ) / (5 : ℕ) = 0 := by norm_num
    have h1 : 2 * Real.pi * ((1 * 1 % 5 : ℕ) : ℝ) / (5 : ℕ) = 2 * Real.pi / 5 := by
      norm_num
    rw [h0, h1, Real.cos_zero] at hle
    have habs : 2 * Real.cos (2 * Real.pi / 5) + 2 * 1 ≤
        |2 * Real.cos (2 * Real.pi / 5) + 2 * 1| := le_abs_self _
    linarith [cos_two_pi_div_five_gt, four_cos_two_pi_div_seven_lt_five_halves]
  · -- `(5, 1, 2)`: `ζ_5 + ζ_5^4 + ζ_5^2 + ζ_5^3 = -1`, `numRoots ≤ 1 < 4`
    exfalso
    have hi1 : (zeta 5 ^ 1)⁻¹ = zeta 5 ^ 4 :=
      (eq_inv_of_mul_eq_one_right (by rw [← pow_add, zeta_pow_self])).symm
    have hi2 : (zeta 5 ^ 2)⁻¹ = zeta 5 ^ 3 :=
      (eq_inv_of_mul_eq_one_right (by rw [← pow_add, zeta_pow_self])).symm
    have heq : zeta 5 ^ 1 + (zeta 5 ^ 1)⁻¹ + zeta 5 ^ 2 + (zeta 5 ^ 2)⁻¹ = -1 := by
      rw [hi1, hi2, pow_one]; linear_combination zeta5_sum_eq_zero
    have hle1 : numRoots (zeta 5 ^ 1 + (zeta 5 ^ 1)⁻¹ + zeta 5 ^ 2 + (zeta 5 ^ 2)⁻¹) ≤ 1 := by
      rw [heq]; exact numRoots_le_of_sum ![-1]
        (fun i => by fin_cases i; exact isRootOfUnity_neg_one)
        (by simp)
    omega
  · -- `(7, 1, 2)`: conjugate at `k = 2` to `-exc3`
    right; rw [conjTenExceptions_iff]; right; right; left; right
    have hconj := isGaloisConjugate_four_mul (N := 7) (a := 1) (b := 2) (k := 2)
      (by norm_num) (by decide)
    have h4 : zeta 7 ^ 4 + (zeta 7 ^ 4)⁻¹ = zeta 7 ^ 3 + (zeta 7 ^ 3)⁻¹ := by
      have hi : (zeta 7 ^ 3)⁻¹ = zeta 7 ^ 4 :=
        (eq_inv_of_mul_eq_one_right (by rw [← pow_add, zeta_pow_self])).symm
      rw [← hi, inv_inv, add_comm]
    have heq : zeta 7 ^ (2 * 1 % 7) + (zeta 7 ^ (2 * 1 % 7))⁻¹ +
        zeta 7 ^ (2 * 2 % 7) + (zeta 7 ^ (2 * 2 % 7))⁻¹ = -(exc3 : ℂ) := by
      norm_num only
      rw [neg_exc3_eq_zeta7_2_3]; linear_combination h4
    rw [heq] at hconj
    simpa using isGaloisConjugate_neg hconj
  · -- `(7, 1, 3)`: conjugate at `k = 3` to `-exc3`
    right; rw [conjTenExceptions_iff]; right; right; left; right
    have hconj := isGaloisConjugate_four_mul (N := 7) (a := 1) (b := 3) (k := 3)
      (by norm_num) (by decide)
    have heq : zeta 7 ^ (3 * 1 % 7) + (zeta 7 ^ (3 * 1 % 7))⁻¹ +
        zeta 7 ^ (3 * 3 % 7) + (zeta 7 ^ (3 * 3 % 7))⁻¹ = -(exc3 : ℂ) := by
      norm_num only
      rw [neg_exc3_eq_zeta7_2_3]; ring
    rw [heq] at hconj
    simpa using isGaloisConjugate_neg hconj
  · -- `(10, 1, 2)`: literally `exc2`
    right; rw [conjTenExceptions_iff]; right; left; left
    rw [← sqrt5_eq_zeta10]
    exact IsGaloisConjugate.refl (by
      rw [sqrt5_eq_zeta10]
      exact ((((isCyclotomicInt_zeta_pow 10 (by norm_num) 1).add
        (IsCyclotomicInt.of_isRootOfUnity (isRootOfUnity_zeta_pow 10 (by norm_num) 1).inv)).add
        (isCyclotomicInt_zeta_pow 10 (by norm_num) 2)).add
        (IsCyclotomicInt.of_isRootOfUnity (isRootOfUnity_zeta_pow 10
          (by norm_num) 2).inv)).isAlgebraic)
  · -- `(10, 1, 3)`: equals `1` (`numRoots ≤ 1 < 4`)
    exfalso
    have hm1 : (-1 : ℂ) = zeta 10 ^ 5 := neg_one_eq_zeta_even 5 (by norm_num)
    have h5_10 : zeta 5 = zeta 10 ^ 2 :=
      zeta_eq_zeta_mul_pow (d := 5) (k := 2) (by norm_num) (by norm_num)
    have hi1 : (zeta 10 ^ 1)⁻¹ = zeta 10 ^ 9 :=
      (eq_inv_of_mul_eq_one_right (by rw [← pow_add, zeta_pow_self])).symm
    have hi3 : (zeta 10 ^ 3)⁻¹ = zeta 10 ^ 7 :=
      (eq_inv_of_mul_eq_one_right (by rw [← pow_add, zeta_pow_self])).symm
    have h1 : zeta 10 ^ 1 = -(zeta 5 ^ 3) := by
      calc zeta 10 ^ 1 = zeta 10 ^ 11 := by conv_rhs => rw [zeta_pow_mod]
        _ = zeta 10 ^ 5 * zeta 10 ^ 6 := by ring
        _ = -(zeta 5 ^ 3) := by rw [← hm1, h5_10, ← pow_mul]; ring
    have h9 : zeta 10 ^ 9 = -(zeta 5 ^ 2) := by
      calc zeta 10 ^ 9 = zeta 10 ^ 5 * zeta 10 ^ 4 := by ring
        _ = -(zeta 5 ^ 2) := by rw [← hm1, h5_10, ← pow_mul]; ring
    have h3 : zeta 10 ^ 3 = -(zeta 5 ^ 4) := by
      calc zeta 10 ^ 3 = zeta 10 ^ 13 := by conv_rhs => rw [zeta_pow_mod]
        _ = zeta 10 ^ 5 * zeta 10 ^ 8 := by ring
        _ = -(zeta 5 ^ 4) := by rw [← hm1, h5_10, ← pow_mul]; ring
    have h7 : zeta 10 ^ 7 = -(zeta 5) := by
      calc zeta 10 ^ 7 = zeta 10 ^ 5 * zeta 10 ^ 2 := by ring
        _ = -(zeta 5) := by rw [← hm1, ← h5_10]; ring
    have heq : zeta 10 ^ 1 + (zeta 10 ^ 1)⁻¹ + zeta 10 ^ 3 + (zeta 10 ^ 3)⁻¹ = 1 := by
      rw [hi1, hi3, h1, h9, h3, h7]; linear_combination -zeta5_sum_eq_zero
    have hle1 : numRoots (zeta 10 ^ 1 + (zeta 10 ^ 1)⁻¹ + zeta 10 ^ 3 + (zeta 10 ^ 3)⁻¹) ≤ 1 := by
      rw [heq]; exact numRoots_le_of_sum ![1] (fun i => by fin_cases i; exact isRootOfUnity_one)
        (by simp)
    omega

private lemma survivors4_classified_part1b {N a b : ℕ}
    (hmem : (N, a, b) ∈ [(10, 1, 5), (11, 1, 2), (11, 1, 5), (13, 1, 5), (14, 1, 3), (14, 1, 5)]) :
    4 * Real.cos (2 * Real.pi / 7) ≤
      house (zeta N ^ a + (zeta N ^ a)⁻¹ + zeta N ^ b + (zeta N ^ b)⁻¹) ∨
      ConjTenExceptions (zeta N ^ a + (zeta N ^ a)⁻¹ + zeta N ^ b + (zeta N ^ b)⁻¹) := by
  have hcos_lb : ∀ x : ℝ, 1 - x ^ 2 / 2 ≤ Real.cos x := fun x => Real.one_sub_sq_div_two_le_cos
  have hpi_lt : Real.pi < 3.1416 := Real.pi_lt_d4
  have hpi_gt : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · -- `(10, 1, 5)`: witness `k = 7` gives `-(2 cos(2π/5) + 2) < -2.6`
    left
    have hle := cos_sum_four_le_house (N := 10) (a := 1) (b := 5) (k := 7) (by norm_num) (by decide)
    have ha : Real.cos (2 * Real.pi * ((7 * 1 % 10 : ℕ) : ℝ) / (10 : ℕ)) =
      -Real.cos (2 * Real.pi / 5) := by
      have : 2 * Real.pi * ((7 * 1 % 10 : ℕ) : ℝ) / (10 : ℕ) = 2 * Real.pi / 5 + Real.pi := by
        norm_num; ring
      rw [this, Real.cos_add_pi]
    have hb : Real.cos (2 * Real.pi * ((7 * 5 % 10 : ℕ) : ℝ) / (10 : ℕ)) = -1 := by
      have : 2 * Real.pi * ((7 * 5 % 10 : ℕ) : ℝ) / (10 : ℕ) = Real.pi := by norm_num; ring
      rw [this, Real.cos_pi]
    rw [ha, hb] at hle
    have habs := neg_le_abs (2 * -Real.cos (2 * Real.pi / 5) + 2 * (-1))
    linarith [cos_two_pi_div_five_gt, four_cos_two_pi_div_seven_lt_five_halves]
  · -- `(11, 1, 2)`: witness `k = 1`
    left
    have hle := cos_sum_four_le_house (N := 11) (a := 1) (b := 2) (k := 1) (by norm_num) (by decide)
    have ha : 2 * Real.pi * ((1 * 1 % 11 : ℕ) : ℝ) / (11 : ℕ) = 2 * Real.pi / 11 := by norm_num
    have hb : 2 * Real.pi * ((1 * 2 % 11 : ℕ) : ℝ) / (11 : ℕ) = 4 * Real.pi / 11 := by
      norm_num; ring
    rw [ha, hb] at hle
    exact le_of_lt (cos_two_pi_div_11_add_four_gt.trans_le ((le_abs_self _).trans hle))
  · -- `(11, 1, 5)`: witness `k = 2`
    left
    have hle := cos_sum_four_le_house (N := 11) (a := 1) (b := 5) (k := 2) (by norm_num) (by decide)
    have ha : Real.cos (2 * Real.pi * ((2 * 1 % 11 : ℕ) : ℝ) / (11 : ℕ)) =
      Real.cos (4 * Real.pi / 11) := by
      congr 1; norm_num; ring
    have hb : Real.cos (2 * Real.pi * ((2 * 5 % 11 : ℕ) : ℝ) / (11 : ℕ)) =
      Real.cos (2 * Real.pi / 11) := by
      have : 2 * Real.pi * ((2 * 5 % 11 : ℕ) : ℝ) / (11 : ℕ) =
        -(2 * Real.pi / 11) + 2 * Real.pi := by
        norm_num; ring
      rw [this, Real.cos_add_two_pi, Real.cos_neg]
    rw [ha, hb] at hle
    have hcomm : 2 * Real.cos (2 * Real.pi / 11) + 2 * Real.cos (4 * Real.pi / 11) =
        2 * Real.cos (4 * Real.pi / 11) + 2 * Real.cos (2 * Real.pi / 11) := by ring
    exact le_of_lt (cos_two_pi_div_11_add_four_gt.trans_le (hcomm ▸ (le_abs_self _).trans hle))
  · -- `(13, 1, 5)`: witness `k = 9` gives `-2 cos(5π/13) - 2 cos(π/13) < -2.65`
    left
    have hle := cos_sum_four_le_house (N := 13) (a := 1) (b := 5) (k := 9) (by norm_num) (by decide)
    have ha : Real.cos (2 * Real.pi * ((9 * 1 % 13 : ℕ) : ℝ) / (13 : ℕ)) =
      -Real.cos (5 * Real.pi / 13) := by
      have : 2 * Real.pi * ((9 * 1 % 13 : ℕ) : ℝ) / (13 : ℕ) = 5 * Real.pi / 13 + Real.pi := by
        norm_num; ring
      rw [this, Real.cos_add_pi]
    have hb : Real.cos (2 * Real.pi * ((9 * 5 % 13 : ℕ) : ℝ) / (13 : ℕ)) =
      -Real.cos (Real.pi / 13) := by
      have : 2 * Real.pi * ((9 * 5 % 13 : ℕ) : ℝ) / (13 : ℕ) = Real.pi - Real.pi / 13 := by
        norm_num; ring
      rw [this, Real.cos_pi_sub]
    rw [ha, hb] at hle
    have hc1 : (0.97 : ℝ) < Real.cos (Real.pi / 13) := by nlinarith [hcos_lb (Real.pi / 13)]
    have hc5 : (0.34 : ℝ) < Real.cos (5 * Real.pi / 13) := by
      rw [show 5 * Real.pi / 13 = Real.pi / 2 - 3 * Real.pi / 26 by ring, Real.cos_pi_div_two_sub]
      exact sin_gt_of_bounds (lo := 0.362) (hi := 0.363) (by positivity) (by linarith)
        (by linarith) (by linarith) (by norm_num)
    have habs := neg_le_abs (2 * -Real.cos (5 * Real.pi / 13) + 2 * -Real.cos (Real.pi / 13))
    linarith [four_cos_two_pi_div_seven_lt_five_halves]
  · -- `(14, 1, 3)`: literally `exc3`
    right; rw [conjTenExceptions_iff]; right; right; left; left
    rw [← exc3_eq_zeta14_1_3]
    exact IsGaloisConjugate.refl (by
      rw [exc3_eq_zeta14_1_3]
      exact ((((isCyclotomicInt_zeta_pow 14 (by norm_num) 1).add
        (IsCyclotomicInt.of_isRootOfUnity (isRootOfUnity_zeta_pow 14 (by norm_num) 1).inv)).add
        (isCyclotomicInt_zeta_pow 14 (by norm_num) 3)).add
        (IsCyclotomicInt.of_isRootOfUnity (isRootOfUnity_zeta_pow 14
          (by norm_num) 3).inv)).isAlgebraic)
  · -- `(14, 1, 5)`: conjugate at `k = 3` to `(14, 3, 1) = exc3`
    right; rw [conjTenExceptions_iff]; right; right; left; left
    have hconj := isGaloisConjugate_four_mul (N := 14) (a := 1) (b := 5) (k := 3)
      (by norm_num) (by decide)
    have heq : zeta 14 ^ (3 * 1 % 14) + (zeta 14 ^ (3 * 1 % 14))⁻¹ +
        zeta 14 ^ (3 * 5 % 14) + (zeta 14 ^ (3 * 5 % 14))⁻¹ = (exc3 : ℂ) := by
      norm_num only
      rw [exc3_eq_zeta14_1_3]; ring
    rwa [heq] at hconj

private lemma survivors4_classified_part2a {N a b : ℕ}
    (hmem : (N, a, b) ∈ [(16, 1, 3), (16, 1, 5), (22, 1, 5), (22, 1, 9), (24, 1, 5)]) :
    4 * Real.cos (2 * Real.pi / 7) ≤
      house (zeta N ^ a + (zeta N ^ a)⁻¹ + zeta N ^ b + (zeta N ^ b)⁻¹) ∨
      ConjTenExceptions (zeta N ^ a + (zeta N ^ a)⁻¹ + zeta N ^ b + (zeta N ^ b)⁻¹) := by
  have hcos_lb : ∀ x : ℝ, 1 - x ^ 2 / 2 ≤ Real.cos x := fun x => Real.one_sub_sq_div_two_le_cos
  have hpi_lt : Real.pi < 3.1416 := Real.pi_lt_d4
  have hpi_gt : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩
  · -- `(16, 1, 3)`: witness `k = 9` gives `-2 cos(π/8) - 2 cos(3π/8) < -2.61`
    left
    have hle := cos_sum_four_le_house (N := 16) (a := 1) (b := 3) (k := 9) (by norm_num) (by decide)
    have ha : Real.cos (2 * Real.pi * ((9 * 1 % 16 : ℕ) : ℝ) / (16 : ℕ)) =
      -Real.cos (Real.pi / 8) := by
      have : 2 * Real.pi * ((9 * 1 % 16 : ℕ) : ℝ) / (16 : ℕ) =
        Real.pi / 8 + Real.pi := by norm_num; ring
      rw [this, Real.cos_add_pi]
    have hb : Real.cos (2 * Real.pi * ((9 * 3 % 16 : ℕ) : ℝ) / (16 : ℕ)) =
      -Real.cos (3 * Real.pi / 8) := by
      have : 2 * Real.pi * ((9 * 3 % 16 : ℕ) : ℝ) / (16 : ℕ) = 3 * Real.pi / 8 + Real.pi := by
        norm_num; ring
      rw [this, Real.cos_add_pi]
    rw [ha, hb] at hle
    have hc1 : (0.92 : ℝ) < Real.cos (Real.pi / 8) := by nlinarith [hcos_lb (Real.pi / 8)]
    have hc3 : (0.37 : ℝ) < Real.cos (3 * Real.pi / 8) := by
      rw [show 3 * Real.pi / 8 = Real.pi / 2 - Real.pi / 8 by ring, Real.cos_pi_div_two_sub]
      exact sin_gt_of_bounds (lo := 0.392) (hi := 0.393) (by positivity) (by linarith)
        (by linarith) (by linarith) (by norm_num)
    have habs := neg_le_abs (2 * -Real.cos (Real.pi / 8) + 2 * -Real.cos (3 * Real.pi / 8))
    linarith [four_cos_two_pi_div_seven_lt_five_halves]
  · -- `(16, 1, 5)`: witness `k = 11` gives `-2 cos(3π/8) - 2 cos(π/8) < -2.61`
    left
    have hle := cos_sum_four_le_house (N := 16) (a := 1) (b := 5) (k := 11)
      (by norm_num) (by decide)
    have ha : Real.cos (2 * Real.pi * ((11 * 1 % 16 : ℕ) : ℝ) / (16 : ℕ)) =
      -Real.cos (3 * Real.pi / 8) := by
      have : 2 * Real.pi * ((11 * 1 % 16 : ℕ) : ℝ) / (16 : ℕ) = 3 * Real.pi / 8 + Real.pi := by
        norm_num; ring
      rw [this, Real.cos_add_pi]
    have hb : Real.cos (2 * Real.pi * ((11 * 5 % 16 : ℕ) : ℝ) / (16 : ℕ)) =
      -Real.cos (Real.pi / 8) := by
      have : 2 * Real.pi * ((11 * 5 % 16 : ℕ) : ℝ) / (16 : ℕ) = Real.pi - Real.pi / 8 := by
        norm_num; ring
      rw [this, Real.cos_pi_sub]
    rw [ha, hb] at hle
    have hc1 : (0.92 : ℝ) < Real.cos (Real.pi / 8) := by nlinarith [hcos_lb (Real.pi / 8)]
    have hc3 : (0.37 : ℝ) < Real.cos (3 * Real.pi / 8) := by
      rw [show 3 * Real.pi / 8 = Real.pi / 2 - Real.pi / 8 by ring, Real.cos_pi_div_two_sub]
      exact sin_gt_of_bounds (lo := 0.392) (hi := 0.393) (by positivity) (by linarith)
        (by linarith) (by linarith) (by norm_num)
    have habs := neg_le_abs (2 * -Real.cos (3 * Real.pi / 8) + 2 * -Real.cos (Real.pi / 8))
    linarith [four_cos_two_pi_div_seven_lt_five_halves]
  · -- `(22, 1, 5)`: witness `k = 15` gives `-(2 cos(4π/11) + 2 cos(2π/11))`
    left
    have hle := cos_sum_four_le_house (N := 22) (a := 1) (b := 5) (k := 15)
      (by norm_num) (by decide)
    have ha : Real.cos (2 * Real.pi * ((15 * 1 % 22 : ℕ) : ℝ) / (22 : ℕ)) =
      -Real.cos (4 * Real.pi / 11) := by
      have : 2 * Real.pi * ((15 * 1 % 22 : ℕ) : ℝ) / (22 : ℕ) = 4 * Real.pi / 11 + Real.pi := by
        norm_num; ring
      rw [this, Real.cos_add_pi]
    have hb : Real.cos (2 * Real.pi * ((15 * 5 % 22 : ℕ) : ℝ) / (22 : ℕ)) =
      -Real.cos (2 * Real.pi / 11) := by
      have : 2 * Real.pi * ((15 * 5 % 22 : ℕ) : ℝ) / (22 : ℕ) = Real.pi - 2 * Real.pi / 11 := by
        norm_num; ring
      rw [this, Real.cos_pi_sub]
    rw [ha, hb] at hle
    have habs := neg_le_abs (2 * -Real.cos (4 * Real.pi / 11) + 2 * -Real.cos (2 * Real.pi / 11))
    linarith [cos_two_pi_div_11_add_four_gt]
  · -- `(22, 1, 9)`: witness `k = 9` gives `-(2 cos(2π/11) + 2 cos(4π/11))`
    left
    have hle := cos_sum_four_le_house (N := 22) (a := 1) (b := 9) (k := 9) (by norm_num) (by decide)
    have ha : Real.cos (2 * Real.pi * ((9 * 1 % 22 : ℕ) : ℝ) / (22 : ℕ)) =
      -Real.cos (2 * Real.pi / 11) := by
      have : 2 * Real.pi * ((9 * 1 % 22 : ℕ) : ℝ) / (22 : ℕ) = Real.pi - 2 * Real.pi / 11 := by
        norm_num; ring
      rw [this, Real.cos_pi_sub]
    have hb : Real.cos (2 * Real.pi * ((9 * 9 % 22 : ℕ) : ℝ) / (22 : ℕ)) =
      -Real.cos (4 * Real.pi / 11) := by
      have : 2 * Real.pi * ((9 * 9 % 22 : ℕ) : ℝ) / (22 : ℕ) = 4 * Real.pi / 11 + Real.pi := by
        norm_num; ring
      rw [this, Real.cos_add_pi]
    rw [ha, hb] at hle
    have habs := neg_le_abs (2 * -Real.cos (2 * Real.pi / 11) + 2 * -Real.cos (4 * Real.pi / 11))
    linarith [cos_two_pi_div_11_add_four_gt]
  · -- `(24, 1, 5)`: literally `exc9`
    right; rw [conjTenExceptions_iff];
    right; right; right; right; right; right; right; right; left; left
    rw [← exc9_eq_zeta24]
    exact IsGaloisConjugate.refl (by
      rw [exc9_eq_zeta24]
      exact ((((isCyclotomicInt_zeta_pow 24 (by norm_num) 1).add
        (IsCyclotomicInt.of_isRootOfUnity (isRootOfUnity_zeta_pow 24 (by norm_num) 1).inv)).add
        (isCyclotomicInt_zeta_pow 24 (by norm_num) 5)).add
        (IsCyclotomicInt.of_isRootOfUnity (isRootOfUnity_zeta_pow 24
          (by norm_num) 5).inv)).isAlgebraic)

private lemma survivors4_classified_part2b {N a b : ℕ}
    (hmem : (N, a, b) ∈ [(26, 1, 5), (40, 1, 9), (56, 1, 15), (60, 1, 13)]) :
    4 * Real.cos (2 * Real.pi / 7) ≤
      house (zeta N ^ a + (zeta N ^ a)⁻¹ + zeta N ^ b + (zeta N ^ b)⁻¹) ∨
      ConjTenExceptions (zeta N ^ a + (zeta N ^ a)⁻¹ + zeta N ^ b + (zeta N ^ b)⁻¹) := by
  have hcos_lb : ∀ x : ℝ, 1 - x ^ 2 / 2 ≤ Real.cos x := fun x => Real.one_sub_sq_div_two_le_cos
  have hpi_lt : Real.pi < 3.1416 := Real.pi_lt_d4
  have hpi_gt : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · -- `(26, 1, 5)`: witness `k = 25` gives `2 cos(π/13) + 2 cos(5π/13) > 2.65`
    left
    have hle := cos_sum_four_le_house (N := 26) (a := 1) (b := 5) (k := 25)
      (by norm_num) (by decide)
    have ha : Real.cos (2 * Real.pi * ((25 * 1 % 26 : ℕ) : ℝ) / (26 : ℕ)) =
      Real.cos (Real.pi / 13) := by
      have : 2 * Real.pi * ((25 * 1 % 26 : ℕ) : ℝ) / (26 : ℕ) = -(Real.pi / 13) + 2 * Real.pi := by
        norm_num; ring
      rw [this, Real.cos_add_two_pi, Real.cos_neg]
    have hb : Real.cos (2 * Real.pi * ((25 * 5 % 26 : ℕ) : ℝ) / (26 : ℕ)) =
      Real.cos (5 * Real.pi / 13) := by
      have : 2 * Real.pi * ((25 * 5 % 26 : ℕ) : ℝ) / (26 : ℕ) =
        -(5 * Real.pi / 13) + 2 * Real.pi := by
        norm_num; ring
      rw [this, Real.cos_add_two_pi, Real.cos_neg]
    rw [ha, hb] at hle
    have hc1 : (0.97 : ℝ) < Real.cos (Real.pi / 13) := by nlinarith [hcos_lb (Real.pi / 13)]
    have hc5 : (0.34 : ℝ) < Real.cos (5 * Real.pi / 13) := by
      rw [show 5 * Real.pi / 13 = Real.pi / 2 - 3 * Real.pi / 26 by ring, Real.cos_pi_div_two_sub]
      exact sin_gt_of_bounds (lo := 0.362) (hi := 0.363) (by positivity) (by linarith)
        (by linarith) (by linarith) (by norm_num)
    have habs := le_abs_self (2 * Real.cos (Real.pi / 13) + 2 * Real.cos (5 * Real.pi / 13))
    linarith [four_cos_two_pi_div_seven_lt_five_halves]
  · -- `(40, 1, 9)`: literally `exc4`
    right; rw [conjTenExceptions_iff]; right; right; right; left; left
    rw [← exc4_eq_zeta40]
    exact IsGaloisConjugate.refl (by
      rw [exc4_eq_zeta40]
      exact ((((isCyclotomicInt_zeta_pow 40 (by norm_num) 1).add
        (IsCyclotomicInt.of_isRootOfUnity (isRootOfUnity_zeta_pow 40 (by norm_num) 1).inv)).add
        (isCyclotomicInt_zeta_pow 40 (by norm_num) 9)).add
        (IsCyclotomicInt.of_isRootOfUnity (isRootOfUnity_zeta_pow 40
          (by norm_num) 9).inv)).isAlgebraic)
  · -- `(56, 1, 15)`: witness `k = 53` gives `2 cos(3π/28) + 2 cos(11π/28) > 2.54`
    left
    have hle := cos_sum_four_le_house (N := 56) (a := 1) (b := 15) (k := 53)
      (by norm_num) (by decide)
    have ha : Real.cos (2 * Real.pi * ((53 * 1 % 56 : ℕ) : ℝ) / (56 : ℕ)) =
      Real.cos (3 * Real.pi / 28) := by
      have : 2 * Real.pi * ((53 * 1 % 56 : ℕ) : ℝ) / (56 : ℕ) =
        -(3 * Real.pi / 28) + 2 * Real.pi := by
        norm_num; ring
      rw [this, Real.cos_add_two_pi, Real.cos_neg]
    have hb : Real.cos (2 * Real.pi * ((53 * 15 % 56 : ℕ) : ℝ) / (56 : ℕ)) =
        Real.cos (11 * Real.pi / 28) := by
      congr 1; norm_num; ring
    rw [ha, hb] at hle
    have hc1 : (0.94 : ℝ) < Real.cos (3 * Real.pi / 28) := by nlinarith [hcos_lb (3 * Real.pi / 28)]
    have hc2 : (0.32 : ℝ) < Real.cos (11 * Real.pi / 28) := by
      rw [show 11 * Real.pi / 28 = Real.pi / 2 - 3 * Real.pi / 28 by ring, Real.cos_pi_div_two_sub]
      exact sin_gt_of_bounds (lo := 0.336) (hi := 0.337) (by positivity) (by linarith)
        (by linarith) (by linarith) (by norm_num)
    have habs := le_abs_self (2 * Real.cos (3 * Real.pi / 28) + 2 * Real.cos (11 * Real.pi / 28))
    linarith [four_cos_two_pi_div_seven_lt_five_halves]
  · -- `(60, 1, 13)`: literally `exc7`
    right; rw [conjTenExceptions_iff]; right; right; right; right; right; right; left; left
    have heq : zeta 60 ^ 1 + (zeta 60 ^ 1)⁻¹ + zeta 60 ^ 13 + (zeta 60 ^ 13)⁻¹ = (exc7 : ℂ) := by
      rw [exc7_def, add_assoc (zeta 60 ^ 1 + (zeta 60 ^ 1)⁻¹),
        zeta_pow_add_inv (by norm_num : 0 < 60) 1, zeta_pow_add_inv (by norm_num : 0 < 60) 13]
      norm_cast
      have h1 : 2 * Real.pi * 1 / 60 = Real.pi / 30 := by ring
      have h13 : 2 * Real.pi * 13 / 60 = 13 * Real.pi / 30 := by ring
      rw [h1, h13]
    rw [heq]
    exact IsGaloisConjugate.refl (by
      rw [← heq]
      exact ((((isCyclotomicInt_zeta_pow 60 (by norm_num) 1).add
        (IsCyclotomicInt.of_isRootOfUnity (isRootOfUnity_zeta_pow 60 (by norm_num) 1).inv)).add
        (isCyclotomicInt_zeta_pow 60 (by norm_num) 13)).add
        (IsCyclotomicInt.of_isRootOfUnity (isRootOfUnity_zeta_pow 60
          (by norm_num) 13).inv)).isAlgebraic)

private lemma survivors4_classified_part2c {N a b : ℕ}
    (hmem : (N, a, b) ∈ [(60, 1, 23), (72, 1, 17), (84, 1, 25), (84, 1, 37)]) :
    4 * Real.cos (2 * Real.pi / 7) ≤
      house (zeta N ^ a + (zeta N ^ a)⁻¹ + zeta N ^ b + (zeta N ^ b)⁻¹) ∨
      ConjTenExceptions (zeta N ^ a + (zeta N ^ a)⁻¹ + zeta N ^ b + (zeta N ^ b)⁻¹) := by
  have hcos_lb : ∀ x : ℝ, 1 - x ^ 2 / 2 ≤ Real.cos x := fun x => Real.one_sub_sq_div_two_le_cos
  have hpi_lt : Real.pi < 3.1416 := Real.pi_lt_d4
  have hpi_gt : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · -- `(60, 1, 23)`: conjugate at `k = 13` to `(60, 13, 59) = exc7`
    right; rw [conjTenExceptions_iff]; right; right; right; right; right; right; left; left
    have hconj := isGaloisConjugate_four_mul (N := 60) (a := 1) (b := 23) (k := 13)
      (by norm_num) (by decide)
    have heq : zeta 60 ^ (13 * 1 % 60) + (zeta 60 ^ (13 * 1 % 60))⁻¹ +
        zeta 60 ^ (13 * 23 % 60) + (zeta 60 ^ (13 * 23 % 60))⁻¹ = (exc7 : ℂ) := by
      norm_num only
      rw [exc7_def, add_assoc (zeta 60 ^ 13 + (zeta 60 ^ 13)⁻¹),
        zeta_pow_add_inv (by norm_num : 0 < 60) 13, zeta_pow_add_inv (by norm_num : 0 < 60) 59]
      norm_cast
      have h13 : 2 * Real.pi * 13 / 60 = 13 * Real.pi / 30 := by ring
      have h59 : Real.cos (2 * Real.pi * 59 / 60) = Real.cos (Real.pi / 30) := by
        have : 2 * Real.pi * 59 / 60 = -(Real.pi / 30) + 2 * Real.pi := by ring
        rw [this, Real.cos_add_two_pi, Real.cos_neg]
      rw [h13, h59]; ring
    rwa [heq] at hconj
  · -- `(72, 1, 17)`: witness `k = 49` gives `-2 cos(13π/36) - 2 cos(5π/36) < -2.65`
    left
    have hle := cos_sum_four_le_house (N := 72) (a := 1) (b := 17) (k := 49)
      (by norm_num) (by decide)
    have ha : Real.cos (2 * Real.pi * ((49 * 1 % 72 : ℕ) : ℝ) / (72 : ℕ)) =
        -Real.cos (13 * Real.pi / 36) := by
      have : 2 * Real.pi * ((49 * 1 % 72 : ℕ) : ℝ) / (72 : ℕ) = 13 * Real.pi / 36 + Real.pi := by
        norm_num; ring
      rw [this, Real.cos_add_pi]
    have hb : Real.cos (2 * Real.pi * ((49 * 17 % 72 : ℕ) : ℝ) / (72 : ℕ)) =
        -Real.cos (5 * Real.pi / 36) := by
      have : 2 * Real.pi * ((49 * 17 % 72 : ℕ) : ℝ) / (72 : ℕ) = 5 * Real.pi / 36 + Real.pi := by
        norm_num; ring
      rw [this, Real.cos_add_pi]
    rw [ha, hb] at hle
    have hc1 : (0.90 : ℝ) < Real.cos (5 * Real.pi / 36) := by nlinarith [hcos_lb (5 * Real.pi / 36)]
    have hc2 : (0.41 : ℝ) < Real.cos (13 * Real.pi / 36) := by
      rw [show 13 * Real.pi / 36 = Real.pi / 2 - 5 * Real.pi / 36 by ring, Real.cos_pi_div_two_sub]
      exact sin_gt_of_bounds (lo := 0.436) (hi := 0.437) (by positivity) (by linarith)
        (by linarith) (by linarith) (by norm_num)
    have habs := neg_le_abs (2 * -Real.cos (13 * Real.pi / 36) + 2 * -Real.cos (5 * Real.pi / 36))
    linarith [four_cos_two_pi_div_seven_lt_five_halves]
  · -- `(84, 1, 25)`: conjugate at `k = 13` to `exc10`
    right; rw [conjTenExceptions_iff];
    right; right; right; right; right; right; right; right; right; left
    have hconj := isGaloisConjugate_four_mul (N := 84) (a := 1) (b := 25) (k := 13)
      (by norm_num) (by decide)
    have heq : zeta 84 ^ (13 * 1 % 84) + (zeta 84 ^ (13 * 1 % 84))⁻¹ +
        zeta 84 ^ (13 * 25 % 84) + (zeta 84 ^ (13 * 25 % 84))⁻¹ = (exc10 : ℂ) := by
      norm_num only
      rw [exc10_def, add_assoc (zeta 84 ^ 13 + (zeta 84 ^ 13)⁻¹),
        zeta_pow_add_inv (by norm_num : 0 < 84) 13, zeta_pow_add_inv (by norm_num : 0 < 84) 73]
      norm_cast
      have h13 : 2 * Real.pi * 13 / 84 = 13 * Real.pi / 42 := by ring
      have h73 : Real.cos (2 * Real.pi * 73 / 84) = Real.cos (11 * Real.pi / 42) := by
        have : 2 * Real.pi * 73 / 84 = -(11 * Real.pi / 42) + 2 * Real.pi := by ring
        rw [this, Real.cos_add_two_pi, Real.cos_neg]
      rw [h13, h73]; ring
    rwa [heq] at hconj
  · -- `(84, 1, 37)`: conjugate at `k = 11` to `exc10`
    right; rw [conjTenExceptions_iff];
    right; right; right; right; right; right; right; right; right; left
    have hconj := isGaloisConjugate_four_mul (N := 84) (a := 1) (b := 37) (k := 11)
      (by norm_num) (by decide)
    have heq : zeta 84 ^ (11 * 1 % 84) + (zeta 84 ^ (11 * 1 % 84))⁻¹ +
        zeta 84 ^ (11 * 37 % 84) + (zeta 84 ^ (11 * 37 % 84))⁻¹ = (exc10 : ℂ) := by
      norm_num only
      rw [exc10_def, add_assoc (zeta 84 ^ 11 + (zeta 84 ^ 11)⁻¹),
        zeta_pow_add_inv (by norm_num : 0 < 84) 11, zeta_pow_add_inv (by norm_num : 0 < 84) 71]
      norm_cast
      have h11 : 2 * Real.pi * 11 / 84 = 11 * Real.pi / 42 := by ring
      have h71 : Real.cos (2 * Real.pi * 71 / 84) = Real.cos (13 * Real.pi / 42) := by
        have : 2 * Real.pi * 71 / 84 = -(13 * Real.pi / 42) + 2 * Real.pi := by ring
        rw [this, Real.cos_add_two_pi, Real.cos_neg]
      rw [h11, h71]
    rwa [heq] at hconj

/-- The four term survivors in the proof of Theorem 4.2.10: if `(N, a, b) ∈ survivors4` and
`β = ζ_N^a + ζ_N^{-a} + ζ_N^b + ζ_N^{-b}` has `numRoots β = 4`, then `4 cos(2π/7) ≤ house β` or
`β` or `-β` is Galois conjugate to one of the ten numbers of Theorem 4.2.10. -/
theorem survivors4_classified {N a b : ℕ} (hmem : (N, a, b) ∈ survivors4)
    (hnum : numRoots (zeta N ^ a + (zeta N ^ a)⁻¹ + zeta N ^ b + (zeta N ^ b)⁻¹) = 4) :
    4 * Real.cos (2 * Real.pi / 7) ≤
      house (zeta N ^ a + (zeta N ^ a)⁻¹ + zeta N ^ b + (zeta N ^ b)⁻¹) ∨
      ConjTenExceptions (zeta N ^ a + (zeta N ^ a)⁻¹ + zeta N ^ b + (zeta N ^ b)⁻¹) := by
  rw [survivors4_def] at hmem
  have h12 : (N, a, b) ∈ [(5, 1, 0), (5, 1, 2), (7, 1, 2), (7, 1, 3), (10, 1, 2), (10, 1, 3)] ∨
      (N, a, b) ∈ [(10, 1, 5), (11, 1, 2), (11, 1, 5), (13, 1, 5), (14, 1, 3), (14, 1, 5)] ∨
      (N, a, b) ∈ [(16, 1, 3), (16, 1, 5), (22, 1, 5), (22, 1, 9), (24, 1, 5)] ∨
      (N, a, b) ∈ [(26, 1, 5), (40, 1, 9), (56, 1, 15), (60, 1, 13)] ∨
      (N, a, b) ∈ [(60, 1, 23), (72, 1, 17), (84, 1, 25), (84, 1, 37)] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem ⊢
    tauto
  rcases h12 with h1a | h1b | h2a | h2b | h2c
  · exact survivors4_classified_part1a h1a hnum
  · exact survivors4_classified_part1b h1b
  · exact survivors4_classified_part2a h2a
  · exact survivors4_classified_part2b h2b
  · exact survivors4_classified_part2c h2c

/-! ### The 13 triples of `survivors5` -/

private lemma survivors5_classified_part1 {N a b : ℕ}
    (hmem : (N, a, b) ∈ [(5, 1, 1), (5, 1, 2), (7, 1, 2), (7, 1, 3), (10, 1, 3)])
    (hnum : numRoots (1 + zeta N ^ a + (zeta N ^ a)⁻¹ + zeta N ^ b + (zeta N ^ b)⁻¹) = 5) :
    4 * Real.cos (2 * Real.pi / 7) ≤
      house (1 + zeta N ^ a + (zeta N ^ a)⁻¹ + zeta N ^ b + (zeta N ^ b)⁻¹) ∨
      ConjTenExceptions (1 + zeta N ^ a + (zeta N ^ a)⁻¹ + zeta N ^ b + (zeta N ^ b)⁻¹) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩
  · -- `(5, 1, 1)`: literally `exc2 = √5`
    right; rw [conjTenExceptions_iff]; right; left; left
    rw [← sqrt5_eq_zeta5]
    exact IsGaloisConjugate.refl (by
      rw [sqrt5_eq_zeta5]
      exact (((((IsCyclotomicInt.one.add (isCyclotomicInt_zeta_pow 5 (by norm_num) 1)).add
        (IsCyclotomicInt.of_isRootOfUnity (isRootOfUnity_zeta_pow 5 (by norm_num) 1).inv)).add
        (isCyclotomicInt_zeta_pow 5 (by norm_num) 1)).add
        (IsCyclotomicInt.of_isRootOfUnity (isRootOfUnity_zeta_pow 5
          (by norm_num) 1).inv))).isAlgebraic)
  · -- `(5, 1, 2)`: equals `0` (`numRoots = 0 < 5`)
    exfalso
    have hi1 : (zeta 5 ^ 1)⁻¹ = zeta 5 ^ 4 :=
      (eq_inv_of_mul_eq_one_right (by rw [← pow_add, zeta_pow_self])).symm
    have hi2 : (zeta 5 ^ 2)⁻¹ = zeta 5 ^ 3 :=
      (eq_inv_of_mul_eq_one_right (by rw [← pow_add, zeta_pow_self])).symm
    have h0 : 1 + zeta 5 ^ 1 + (zeta 5 ^ 1)⁻¹ + zeta 5 ^ 2 + (zeta 5 ^ 2)⁻¹ = 0 := by
      rw [hi1, hi2, pow_one]; linear_combination zeta5_sum_eq_zero
    rw [h0, numRoots_zero] at hnum; omega
  · -- `(7, 1, 2)`: equals `-(ζ_7^3 + ζ_7^4)` (`numRoots ≤ 2 < 5`)
    exfalso
    have hi1 : (zeta 7 ^ 1)⁻¹ = zeta 7 ^ 6 :=
      (eq_inv_of_mul_eq_one_right (by rw [← pow_add, zeta_pow_self])).symm
    have hi2 : (zeta 7 ^ 2)⁻¹ = zeta 7 ^ 5 :=
      (eq_inv_of_mul_eq_one_right (by rw [← pow_add, zeta_pow_self])).symm
    have heq : 1 + zeta 7 ^ 1 + (zeta 7 ^ 1)⁻¹ + zeta 7 ^ 2 + (zeta 7 ^ 2)⁻¹ =
        -(zeta 7 ^ 3) + -(zeta 7 ^ 4) := by
      rw [hi1, hi2, pow_one]; linear_combination zeta7_sum_eq_zero
    have hle2 : numRoots (1 + zeta 7 ^ 1 + (zeta 7 ^ 1)⁻¹ + zeta 7 ^ 2 + (zeta 7 ^ 2)⁻¹) ≤ 2 := by
      rw [heq]
      exact numRoots_le_of_sum ![-(zeta 7 ^ 3), -(zeta 7 ^ 4)]
        (fun i => by
          fin_cases i
          · exact (isRootOfUnity_zeta_pow 7 (by norm_num) 3).neg
          · exact (isRootOfUnity_zeta_pow 7 (by norm_num) 4).neg)
        (by rw [Fin.sum_univ_two]; rfl)
    omega
  · -- `(7, 1, 3)`: equals `-(ζ_7^2 + ζ_7^5)` (`numRoots ≤ 2 < 5`)
    exfalso
    have hi1 : (zeta 7 ^ 1)⁻¹ = zeta 7 ^ 6 :=
      (eq_inv_of_mul_eq_one_right (by rw [← pow_add, zeta_pow_self])).symm
    have hi3 : (zeta 7 ^ 3)⁻¹ = zeta 7 ^ 4 :=
      (eq_inv_of_mul_eq_one_right (by rw [← pow_add, zeta_pow_self])).symm
    have heq : 1 + zeta 7 ^ 1 + (zeta 7 ^ 1)⁻¹ + zeta 7 ^ 3 + (zeta 7 ^ 3)⁻¹ =
        -(zeta 7 ^ 2) + -(zeta 7 ^ 5) := by
      rw [hi1, hi3, pow_one]; linear_combination zeta7_sum_eq_zero
    have hle2 : numRoots (1 + zeta 7 ^ 1 + (zeta 7 ^ 1)⁻¹ + zeta 7 ^ 3 + (zeta 7 ^ 3)⁻¹) ≤ 2 := by
      rw [heq]
      exact numRoots_le_of_sum ![-(zeta 7 ^ 2), -(zeta 7 ^ 5)]
        (fun i => by
          fin_cases i
          · exact (isRootOfUnity_zeta_pow 7 (by norm_num) 2).neg
          · exact (isRootOfUnity_zeta_pow 7 (by norm_num) 5).neg)
        (by rw [Fin.sum_univ_two]; rfl)
    omega
  · -- `(10, 1, 3)`: equals `1 + 1` (`numRoots ≤ 2 < 5`)
    exfalso
    have hm1 : (-1 : ℂ) = zeta 10 ^ 5 := neg_one_eq_zeta_even 5 (by norm_num)
    have h5_10 : zeta 5 = zeta 10 ^ 2 :=
      zeta_eq_zeta_mul_pow (d := 5) (k := 2) (by norm_num) (by norm_num)
    have hi1 : (zeta 10 ^ 1)⁻¹ = zeta 10 ^ 9 :=
      (eq_inv_of_mul_eq_one_right (by rw [← pow_add, zeta_pow_self])).symm
    have hi3 : (zeta 10 ^ 3)⁻¹ = zeta 10 ^ 7 :=
      (eq_inv_of_mul_eq_one_right (by rw [← pow_add, zeta_pow_self])).symm
    have h1 : zeta 10 ^ 1 = -(zeta 5 ^ 3) := by
      calc zeta 10 ^ 1 = zeta 10 ^ 11 := by conv_rhs => rw [zeta_pow_mod]
        _ = zeta 10 ^ 5 * zeta 10 ^ 6 := by ring
        _ = -(zeta 5 ^ 3) := by rw [← hm1, h5_10, ← pow_mul]; ring
    have h9 : zeta 10 ^ 9 = -(zeta 5 ^ 2) := by
      calc zeta 10 ^ 9 = zeta 10 ^ 5 * zeta 10 ^ 4 := by ring
        _ = -(zeta 5 ^ 2) := by rw [← hm1, h5_10, ← pow_mul]; ring
    have h3 : zeta 10 ^ 3 = -(zeta 5 ^ 4) := by
      calc zeta 10 ^ 3 = zeta 10 ^ 13 := by conv_rhs => rw [zeta_pow_mod]
        _ = zeta 10 ^ 5 * zeta 10 ^ 8 := by ring
        _ = -(zeta 5 ^ 4) := by rw [← hm1, h5_10, ← pow_mul]; ring
    have h7 : zeta 10 ^ 7 = -(zeta 5) := by
      calc zeta 10 ^ 7 = zeta 10 ^ 5 * zeta 10 ^ 2 := by ring
        _ = -(zeta 5) := by rw [← hm1, ← h5_10]; ring
    have heq : 1 + zeta 10 ^ 1 + (zeta 10 ^ 1)⁻¹ + zeta 10 ^ 3 + (zeta 10 ^ 3)⁻¹ = 1 + 1 := by
      rw [hi1, hi3, h1, h9, h3, h7]; linear_combination -zeta5_sum_eq_zero
    have hle2 :
        numRoots (1 + zeta 10 ^ 1 + (zeta 10 ^ 1)⁻¹ + zeta 10 ^ 3 + (zeta 10 ^ 3)⁻¹) ≤ 2 := by
      rw [heq]; exact numRoots_le_of_sum ![1, 1]
        (fun i => by fin_cases i <;> exact isRootOfUnity_one)
        (by rw [Fin.sum_univ_two]; rfl)
    omega

private lemma survivors5_classified_part2 {N a b : ℕ}
    (hmem : (N, a, b) ∈ [(11, 1, 3), (11, 1, 4), (13, 1, 5), (14, 1, 4)]) :
    4 * Real.cos (2 * Real.pi / 7) ≤
      house (1 + zeta N ^ a + (zeta N ^ a)⁻¹ + zeta N ^ b + (zeta N ^ b)⁻¹) ∨
      ConjTenExceptions (1 + zeta N ^ a + (zeta N ^ a)⁻¹ + zeta N ^ b + (zeta N ^ b)⁻¹) := by
  have hcos_lb : ∀ x : ℝ, 1 - x ^ 2 / 2 ≤ Real.cos x := fun x => Real.one_sub_sq_div_two_le_cos
  have hpi_lt : Real.pi < 3.1416 := Real.pi_lt_d4
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · -- `(11, 1, 3)`: literally `exc6`
    right; rw [conjTenExceptions_iff]; right; right; right; right; right; left; left
    have heq : 1 + zeta 11 ^ 1 + (zeta 11 ^ 1)⁻¹ + zeta 11 ^ 3 + (zeta 11 ^ 3)⁻¹ = (exc6 : ℂ) := by
      have hsplit : 1 + zeta 11 ^ 1 + (zeta 11 ^ 1)⁻¹ + zeta 11 ^ 3 + (zeta 11 ^ 3)⁻¹ =
          1 + (zeta 11 ^ 1 + (zeta 11 ^ 1)⁻¹) + (zeta 11 ^ 3 + (zeta 11 ^ 3)⁻¹) := by ring
      rw [hsplit, exc6_def, zeta_pow_add_inv (by norm_num : 0 < 11) 1,
        zeta_pow_add_inv (by norm_num : 0 < 11) 3]
      norm_cast
      have h1 : 2 * Real.pi * 1 / 11 = 2 * Real.pi / 11 := by ring
      have h3 : 2 * Real.pi * 3 / 11 = 6 * Real.pi / 11 := by ring
      rw [h1, h3]
    rw [heq]
    exact IsGaloisConjugate.refl (by
      rw [← heq]
      exact (((((IsCyclotomicInt.one.add (isCyclotomicInt_zeta_pow 11 (by norm_num) 1)).add
        (IsCyclotomicInt.of_isRootOfUnity (isRootOfUnity_zeta_pow 11 (by norm_num) 1).inv)).add
        (isCyclotomicInt_zeta_pow 11 (by norm_num) 3)).add
        (IsCyclotomicInt.of_isRootOfUnity (isRootOfUnity_zeta_pow 11
          (by norm_num) 3).inv))).isAlgebraic)
  · -- `(11, 1, 4)`: conjugate at `k = 3` to `(11, 3, 1) = exc6`
    right; rw [conjTenExceptions_iff]; right; right; right; right; right; left; left
    have hconj := isGaloisConjugate_five_mul (N := 11) (a := 1) (b := 4) (k := 3)
      (by norm_num) (by decide)
    have heq : 1 + zeta 11 ^ (3 * 1 % 11) + (zeta 11 ^ (3 * 1 % 11))⁻¹ +
        zeta 11 ^ (3 * 4 % 11) + (zeta 11 ^ (3 * 4 % 11))⁻¹ = (exc6 : ℂ) := by
      norm_num only
      have hsplit : 1 + zeta 11 ^ 3 + (zeta 11 ^ 3)⁻¹ + zeta 11 ^ 1 + (zeta 11 ^ 1)⁻¹ =
          1 + (zeta 11 ^ 3 + (zeta 11 ^ 3)⁻¹) + (zeta 11 ^ 1 + (zeta 11 ^ 1)⁻¹) := by ring
      rw [hsplit, exc6_def, zeta_pow_add_inv (by norm_num : 0 < 11) 3,
        zeta_pow_add_inv (by norm_num : 0 < 11) 1]
      norm_cast
      have h1 : 2 * Real.pi * 1 / 11 = 2 * Real.pi / 11 := by ring
      have h3 : 2 * Real.pi * 3 / 11 = 6 * Real.pi / 11 := by ring
      rw [h1, h3]; ring
    rwa [heq] at hconj
  · -- `(13, 1, 5)`: conjugate at `k = 2` to `(13, 2, 10) = exc5`
    right; rw [conjTenExceptions_iff]; right; right; right; right; left; left
    have hconj := isGaloisConjugate_five_mul (N := 13) (a := 1) (b := 5) (k := 2)
      (by norm_num) (by decide)
    have heq : 1 + zeta 13 ^ (2 * 1 % 13) + (zeta 13 ^ (2 * 1 % 13))⁻¹ +
        zeta 13 ^ (2 * 5 % 13) + (zeta 13 ^ (2 * 5 % 13))⁻¹ = (exc5 : ℂ) := by
      norm_num only
      have hsplit : 1 + zeta 13 ^ 2 + (zeta 13 ^ 2)⁻¹ + zeta 13 ^ 10 + (zeta 13 ^ 10)⁻¹ =
          1 + (zeta 13 ^ 2 + (zeta 13 ^ 2)⁻¹) + (zeta 13 ^ 10 + (zeta 13 ^ 10)⁻¹) := by ring
      rw [hsplit, exc5_def, zeta_pow_add_inv (by norm_num : 0 < 13) 2,
        zeta_pow_add_inv (by norm_num : 0 < 13) 10]
      norm_cast
      have h2 : 2 * Real.pi * 2 / 13 = 4 * Real.pi / 13 := by ring
      have h10 : Real.cos (2 * Real.pi * 10 / 13) = Real.cos (6 * Real.pi / 13) := by
        have : 2 * Real.pi * 10 / 13 = -(6 * Real.pi / 13) + 2 * Real.pi := by ring
        rw [this, Real.cos_add_two_pi, Real.cos_neg]
      rw [h2, h10]
    rwa [heq] at hconj
  · -- `(14, 1, 4)`: witness `k = 3` gives `1 + 2 cos(3π/7) + 2 cos(2π/7) > 2.69`
    left
    have hle := cos_sum_five_le_house (N := 14) (a := 1) (b := 4) (k := 3) (by norm_num) (by decide)
    have ha : Real.cos (2 * Real.pi * ((3 * 1 % 14 : ℕ) : ℝ) / (14 : ℕ)) =
      Real.cos (3 * Real.pi / 7) := by
      congr 1; norm_num; ring
    have hb : Real.cos (2 * Real.pi * ((3 * 4 % 14 : ℕ) : ℝ) / (14 : ℕ)) =
      Real.cos (2 * Real.pi / 7) := by
      have : 2 * Real.pi * ((3 * 4 % 14 : ℕ) : ℝ) / (14 : ℕ) =
        -(2 * Real.pi / 7) + 2 * Real.pi := by
        norm_num; ring
      rw [this, Real.cos_add_two_pi, Real.cos_neg]
    rw [ha, hb] at hle
    have hc3 : (0.2 : ℝ) < Real.cos (3 * Real.pi / 7) := by
      rw [show 3 * Real.pi / 7 = Real.pi / 2 - Real.pi / 14 by ring, Real.cos_pi_div_two_sub]
      have hpi_gt : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
      exact sin_gt_of_bounds (lo := 0.224) (hi := 0.225) (by positivity) (by linarith)
        (by linarith) (by linarith) (by norm_num)
    have hc2 : (0.59 : ℝ) < Real.cos (2 * Real.pi / 7) := by nlinarith [hcos_lb (2 * Real.pi / 7)]
    have habs := le_abs_self (1 + 2 * Real.cos (3 * Real.pi / 7) + 2 * Real.cos (2 * Real.pi / 7))
    linarith [four_cos_two_pi_div_seven_lt_five_halves]

private lemma survivors5_classified_part3 {N a b : ℕ}
    (hmem : (N, a, b) ∈ [(30, 1, 12), (35, 5, 7), (35, 5, 14), (70, 1, 29)])
    (hnum : numRoots (1 + zeta N ^ a + (zeta N ^ a)⁻¹ + zeta N ^ b + (zeta N ^ b)⁻¹) = 5) :
    4 * Real.cos (2 * Real.pi / 7) ≤
      house (1 + zeta N ^ a + (zeta N ^ a)⁻¹ + zeta N ^ b + (zeta N ^ b)⁻¹) ∨
      ConjTenExceptions (1 + zeta N ^ a + (zeta N ^ a)⁻¹ + zeta N ^ b + (zeta N ^ b)⁻¹) := by
  have hcos_lb : ∀ x : ℝ, 1 - x ^ 2 / 2 ≤ Real.cos x := fun x => Real.one_sub_sq_div_two_le_cos
  have hpi_lt : Real.pi < 3.1416 := Real.pi_lt_d4
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · -- `(30, 1, 12)`: `1 + ζ_30^12 + ζ_30^18 = -(ζ_5 + ζ_5^4)`, so `numRoots ≤ 4 < 5`!
    exfalso
    have h5_30 : zeta 5 = zeta 30 ^ 6 :=
      zeta_eq_zeta_mul_pow (d := 5) (k := 6) (by norm_num) (by norm_num)
    have hi12 : (zeta 30 ^ 12)⁻¹ = zeta 30 ^ 18 :=
      (eq_inv_of_mul_eq_one_right (by rw [← pow_add, zeta_pow_self])).symm
    have h12 : zeta 30 ^ 12 = zeta 5 ^ 2 := by rw [h5_30, ← pow_mul]
    have h18 : zeta 30 ^ 18 = zeta 5 ^ 3 := by rw [h5_30, ← pow_mul]
    have heq : 1 + zeta 30 ^ 1 + (zeta 30 ^ 1)⁻¹ + zeta 30 ^ 12 + (zeta 30 ^ 12)⁻¹ =
        zeta 30 ^ 1 + (zeta 30 ^ 1)⁻¹ + -(zeta 5) + -(zeta 5 ^ 4) := by
      rw [hi12, h12, h18]; linear_combination zeta5_sum_eq_zero
    have hle4 : numRoots (1 + zeta 30 ^ 1 + (zeta 30 ^ 1)⁻¹ + zeta 30 ^ 12 + (zeta 30 ^ 12)⁻¹) ≤
        4 := by
      rw [heq]
      exact numRoots_le_of_sum ![zeta 30 ^ 1, (zeta 30 ^ 1)⁻¹, -(zeta 5), -(zeta 5 ^ 4)]
        (fun i => by
          fin_cases i
          · exact isRootOfUnity_zeta_pow 30 (by norm_num) 1
          · exact (isRootOfUnity_zeta_pow 30 (by norm_num) 1).inv
          · exact (isRootOfUnity_zeta (by norm_num)).neg
          · exact (isRootOfUnity_zeta_pow 5 (by norm_num) 4).neg)
        (by
          simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val])
    omega
  · -- `(35, 5, 7)`: witness `k = 1` gives `1 + 2 cos(2π/7) + 2 cos(2π/5) > 2.7`
    left
    have hle := cos_sum_five_le_house (N := 35) (a := 5) (b := 7) (k := 1) (by norm_num) (by decide)
    have ha : 2 * Real.pi * ((1 * 5 % 35 : ℕ) : ℝ) / (35 : ℕ) = 2 * Real.pi / 7 := by norm_num; ring
    have hb : 2 * Real.pi * ((1 * 7 % 35 : ℕ) : ℝ) / (35 : ℕ) = 2 * Real.pi / 5 := by norm_num; ring
    rw [ha, hb] at hle
    have hc7 : (0.59 : ℝ) < Real.cos (2 * Real.pi / 7) := by nlinarith [hcos_lb (2 * Real.pi / 7)]
    have habs := le_abs_self (1 + 2 * Real.cos (2 * Real.pi / 7) + 2 * Real.cos (2 * Real.pi / 5))
    linarith [cos_two_pi_div_five_gt, four_cos_two_pi_div_seven_lt_five_halves]
  · -- `(35, 5, 14)`: witness `k = 8` gives `1 + 2 cos(2π/7) + 2 cos(2π/5) > 2.7`
    left
    have hle := cos_sum_five_le_house (N := 35) (a := 5) (b := 14) (k := 8)
      (by norm_num) (by decide)
    have ha : 2 * Real.pi * ((8 * 5 % 35 : ℕ) : ℝ) / (35 : ℕ) = 2 * Real.pi / 7 := by norm_num; ring
    have hb : 2 * Real.pi * ((8 * 14 % 35 : ℕ) : ℝ) / (35 : ℕ) =
      2 * Real.pi / 5 := by norm_num; ring
    rw [ha, hb] at hle
    have hc7 : (0.59 : ℝ) < Real.cos (2 * Real.pi / 7) := by nlinarith [hcos_lb (2 * Real.pi / 7)]
    have habs := le_abs_self (1 + 2 * Real.cos (2 * Real.pi / 7) + 2 * Real.cos (2 * Real.pi / 5))
    linarith [cos_two_pi_div_five_gt, four_cos_two_pi_div_seven_lt_five_halves]
  · -- `(70, 1, 29)`: witness `k = 17` gives `1 + 2 cos(17π/35) + 2 cos(3π/35) > 2.9`
    left
    have hle := cos_sum_five_le_house (N := 70) (a := 1) (b := 29) (k := 17)
      (by norm_num) (by decide)
    have ha : 2 * Real.pi * ((17 * 1 % 70 : ℕ) : ℝ) / (70 : ℕ) =
      17 * Real.pi / 35 := by norm_num; ring
    have hb : 2 * Real.pi * ((17 * 29 % 70 : ℕ) : ℝ) / (70 : ℕ) =
      3 * Real.pi / 35 := by norm_num; ring
    rw [ha, hb] at hle
    have hc1 : (0 : ℝ) < Real.cos (17 * Real.pi / 35) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have hc2 : (0.95 : ℝ) < Real.cos (3 * Real.pi / 35) := by nlinarith [hcos_lb (3 * Real.pi / 35)]
    have habs :=
      le_abs_self (1 + 2 * Real.cos (17 * Real.pi / 35) + 2 * Real.cos (3 * Real.pi / 35))
    linarith [four_cos_two_pi_div_seven_lt_five_halves]

/-- The five term survivors in the proof of Theorem 4.2.10: if `(N, a, b) ∈ survivors5` and
`β = 1 + ζ_N^a + ζ_N^{-a} + ζ_N^b + ζ_N^{-b}` has `numRoots β = 5`, then `4 cos(2π/7) ≤ house β`
or `β` or `-β` is Galois conjugate to one of the ten numbers of Theorem 4.2.10. -/
theorem survivors5_classified {N a b : ℕ} (hmem : (N, a, b) ∈ survivors5)
    (hnum : numRoots (1 + zeta N ^ a + (zeta N ^ a)⁻¹ + zeta N ^ b + (zeta N ^ b)⁻¹) = 5) :
    4 * Real.cos (2 * Real.pi / 7) ≤
      house (1 + zeta N ^ a + (zeta N ^ a)⁻¹ + zeta N ^ b + (zeta N ^ b)⁻¹) ∨
      ConjTenExceptions (1 + zeta N ^ a + (zeta N ^ a)⁻¹ + zeta N ^ b + (zeta N ^ b)⁻¹) := by
  rw [survivors5_def] at hmem
  have hsplit : (N, a, b) ∈ [(5, 1, 1), (5, 1, 2), (7, 1, 2), (7, 1, 3), (10, 1, 3)] ∨
      (N, a, b) ∈ [(11, 1, 3), (11, 1, 4), (13, 1, 5), (14, 1, 4)] ∨
      (N, a, b) ∈ [(30, 1, 12), (35, 5, 7), (35, 5, 14), (70, 1, 29)] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem ⊢
    tauto
  rcases hsplit with h1 | h2 | h3
  · exact survivors5_classified_part1 h1 hnum
  · exact survivors5_classified_part2 h2
  · exact survivors5_classified_part3 h3 hnum

end Papers.arxiv_1004_0665
