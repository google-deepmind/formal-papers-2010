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
public import PaperLib.NumberTheory.Jacobsthal.Basic

import PaperLib.NumberTheory.Jacobsthal.HajduSaradha
import PaperLib.NumberTheory.Jacobsthal.UpperBound
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Int.GCD

/-!
# Jacobsthal function bounds and cosine estimates

This file collects the elementary estimates of Section 4.2 ("Estimates") of Calegari, Morrison,
Snyder, *Cyclotomic integers, fusion categories, and subfactors* (arXiv:1004.0665v2): the bounds
on the Jacobsthal function `j(N)` (Definition 4.2.1, Lemmas 4.2.2 and 4.2.3) and the cosine
inequality of Lemma 4.2.7. It also contains helper lemmas on integer gcds and on the Galois action
on powers of `zeta N`. The geometry of numbers argument that uses them (Lemma 4.2.5, Theorem 4.2.6,
Lemma 4.2.9) is in `Papers.arxiv_1004_0665.SmallSums.Lattice`.

## Main results

* `exists_ap_coprime_of_jacobsthal_le`: in an arithmetic progression containing a term coprime to
  `N`, any `m ≥ j(N)` consecutive terms contain a term coprime to `N` (the property that defines
  `j(N)` in Definition 4.2.1).
* `exists_ap_coprime_centered`: such a term can be found with index within `j(N) / 2` of any
  prescribed real number.
* `eleven_mul_jacobsthal_sq_le`, `jacobsthal_sq_le_div_eleven`: Lemma 4.2.2, `j(M)² ≤ N / 11` when
  `M ∣ N` has one fewer distinct prime factor than `N`, `N > 210` and `N ≠ 330, 390`.
* `five_mul_jacobsthal_succ_le`, `jacobsthal_le_two_fifths_sub_one`: Lemma 4.2.3,
  `j(M) ≤ 2M/5 - 1` for `M ∉ {1, 2, 3, 4, 5, 6, 7, 10, 12}`.
* `mul_jacobsthal_le_self`: `11 * j(M) ≤ M` for `M ≥ 116` and `7 * j(M) ≤ M` for `M ≥ 77`.
* `four_cos_lt_cos_add_cos_of_sq_add_sq_lt`: Lemma 4.2.7, if `x² + y² < 2/49` then
  `2 cos(2πx) + 2 cos(2πy) > 4 cos(2π/7)`; `four_cos_le_cos_add_cos_of_sq_add_sq_le` adds the
  non-strict version.
* `cyclotomicRingHom_zeta_zpow_of_dvd`: for `N ∣ L`, the automorphism of `ℚ(ζ_L)` attached to
  `u : (ZMod L)ˣ` sends `zeta N ^ a` to `zeta N ^ (u * a)`.

## Implementation notes

* `Nat.jacobsthal` (from `PaperLib`) is defined through blocks of consecutive integers, whereas
  Definition 4.2.1 of the paper quantifies over arithmetic progressions containing a term coprime
  to `N`. Only the implication proved in `exists_ap_coprime_of_jacobsthal_le` is needed.
* The printed proof of Lemma 4.2.2 treats `ω(N) ≥ 7` and `ω(N) ≤ 5` but not `ω(N) = 6`. In that
  case `ω(M) = 5`, so `j(M) ≤ 2 ^ 5` by Kanold's bound, and `N ≥ 30030`, which gives the claim;
  see the proof of `eleven_mul_jacobsthal_sq_le`.
-/

public section

open scoped BigOperators Real Polynomial ArithmeticFunction.omega
open Complex Polynomial ArithmeticFunction

namespace Papers.arxiv_1004_0665

attribute [local instance] Complex.isCyclotomicExtension_cyclotomicIntermediateField

/-! ### Coprimality in arithmetic progressions (Definition 4.2.1) -/

/-- An integer `x` is coprime to `N` if and only if no prime factor of `N` divides `x`. -/
lemma int_gcd_natCast_eq_one_iff {x : ℤ} {N : ℕ} :
    Int.gcd x N = 1 ↔ ∀ p : ℕ, p.Prime → p ∣ N → ¬ ((p : ℤ) ∣ x) := by
  rw [Int.gcd_eq_natAbs_gcd_natAbs, Int.natAbs_natCast]
  refine ⟨fun h p hp hpN hpx => hp.not_dvd_one (h ▸ Nat.dvd_gcd (Int.natCast_dvd.mp hpx) hpN),
    fun h => by
      by_contra hne; obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
      exact h p hp (hpd.trans (Nat.gcd_dvd_right _ _))
        (Int.natCast_dvd.mpr (hpd.trans (Nat.gcd_dvd_left _ _)))⟩

/-- If `a` is coprime to `m` and `m ∣ a * b`, then `m ∣ b`. -/
lemma natCast_dvd_of_gcd_eq_one_of_dvd_mul {m : ℕ} {a b : ℤ} (h : Int.gcd a m = 1)
    (hd : (m : ℤ) ∣ a * b) : (m : ℤ) ∣ b :=
  Int.natCast_dvd.mpr ((by
    simpa [Int.gcd_eq_natAbs_gcd_natAbs, Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm] using h :
      Nat.Coprime m a.natAbs).dvd_of_dvd_mul_left
    (by simpa [Int.natAbs_mul] using Int.natCast_dvd.mp hd))

/-- Coprimality to `N` only depends on the residue class modulo `N`. -/
lemma int_gcd_eq_one_of_modEq {a b : ℤ} {N : ℕ} (h : a ≡ b [ZMOD N]) (hb : Int.gcd b N = 1) :
    Int.gcd a N = 1 := int_gcd_natCast_eq_one_iff.mpr fun p hp hpN hpa => by
  obtain ⟨q, hq⟩ := Int.ModEq.dvd h
  exact int_gcd_natCast_eq_one_iff.mp hb p hp hpN ((show b = a + (N : ℤ) * q by linarith) ▸
    dvd_add hpa (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hpN) _))

/-- If `a` and `b` are coprime then the arithmetic progression `a + k * b` contains a term coprime
to any given `N ≥ 1`. -/
lemma exists_gcd_add_mul_eq_one {a b : ℤ} (hab : Int.gcd a b = 1) {N : ℕ} (hN : 1 ≤ N) :
    ∃ k : ℤ, Int.gcd (a + k * b) N = 1 := by
  let S : Finset ℕ := N.primeFactors.filter (fun p : ℕ => ¬ ((p : ℤ) ∣ b) ∧ ¬ ((p : ℤ) ∣ a))
  let P : ℕ := ∏ p ∈ S, p; refine ⟨(P : ℤ), int_gcd_natCast_eq_one_iff.mpr fun p hp hpN hdiv => ?_⟩
  by_cases hpb : (p : ℤ) ∣ b
  · have hpa : (p : ℤ) ∣ a := by simpa using dvd_sub hdiv (dvd_mul_of_dvd_right hpb (P : ℤ))
    exact hp.not_dvd_one (hab ▸ (Int.gcd_eq_natAbs_gcd_natAbs a b ▸
      Nat.dvd_gcd (Int.natCast_dvd.mp hpa) (Int.natCast_dvd.mp hpb)))
  · by_cases hpa : (p : ℤ) ∣ a
    · rcases (Int.prime_iff_natAbs_prime.mpr (by simpa using hp)).dvd_or_dvd
          (by simpa using dvd_sub hdiv hpa : (p : ℤ) ∣ (P : ℤ) * b) with h | h
      · obtain ⟨q, hqS, hpq⟩ := hp.prime.exists_mem_finset_dvd (Int.natCast_dvd_natCast.mp h)
        obtain ⟨hq1, _, hq2⟩ := Finset.mem_filter.mp hqS
        rw [(Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors hq1)).mp hpq] at hpa
        exact hq2 hpa
      · exact hpb h
    · have hpS : p ∈ S :=
        Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hpN, by omega⟩, hpb, hpa⟩
      have h1 : (p : ℤ) ∣ (P : ℤ) * b :=
        dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr (Finset.dvd_prod_of_mem _ hpS)) b
      exact hpa (by simpa using dvd_sub hdiv h1)

/-- **Definition 4.2.1** (the defining property of the Jacobsthal function `j(N)`). If the
arithmetic progression `a + k * d` contains a term coprime to `N ≥ 1`, then any
`m ≥ Nat.jacobsthal N` consecutive terms `a + i * d`, `0 ≤ i < m`, contain a term coprime to `N`.

The paper defines `j(N)` as the least `m` with this property; `Nat.jacobsthal N` is defined using
blocks of consecutive integers, and this theorem shows that it has the property. -/
theorem exists_ap_coprime_of_jacobsthal_le {N m : ℕ} (hN : 1 ≤ N)
    (a d : ℤ) (hcop : ∃ k : ℤ, Int.gcd (a + k * d) N = 1) (hm : Nat.jacobsthal N ≤ m) :
    ∃ i : ℕ, i < m ∧ Int.gcd (a + (i : ℤ) * d) N = 1 := by
  rcases hcop with ⟨k₀, hk₀⟩; let S := N.primeFactors.filter (fun p => ¬ p ∣ d.natAbs)
  let N₂ : ℕ := ∏ p ∈ S, p
  have hN₂_pos : 1 ≤ N₂ := Nat.one_le_iff_ne_zero.mpr (Finset.prod_pos fun p hp =>
    (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).left).pos).ne'
  have hN₂_dvd : N₂ ∣ N := (Finset.prod_dvd_prod_of_subset _ _ _
    (Finset.filter_subset _ _)).trans (Nat.prod_primeFactors_dvd N)
  have hdN₂ : Int.gcd d N₂ = 1 := int_gcd_natCast_eq_one_iff.mpr fun p hp hpN₂ hpd => by
    obtain ⟨q, hqS, hpq⟩ := hp.prime.exists_mem_finset_dvd hpN₂
    obtain ⟨hq1, hq2⟩ := Finset.mem_filter.mp hqS
    rw [(Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors hq1)).mp hpq] at hpd
    exact hq2 (Int.natCast_dvd.mp hpd)
  have hbez := Int.gcd_eq_gcd_ab d N₂; rw [hdN₂, Nat.cast_one] at hbez
  obtain ⟨i, hi, hcop_i⟩ := (Nat.jacobsthal_le_iff_forall_int hN₂_pos).mp
    ((Nat.jacobsthal_mono_dvd hN₂_pos hN hN₂_dvd).trans hm) (Int.gcdA d N₂ * a)
  refine ⟨i, hi, int_gcd_natCast_eq_one_iff.mpr fun p hp hpN hpdvd => ?_⟩; by_cases hpd : p ∣
      d.natAbs
  · have hdiff : (p : ℤ) ∣ (a + k₀ * d) - (a + (i : ℤ) * d) :=
      (show (a + k₀ * d) - (a + (i : ℤ) * d) = (k₀ - i) * d by ring) ▸
        dvd_mul_of_dvd_right (Int.natCast_dvd.mpr hpd) _
    exact int_gcd_natCast_eq_one_iff.mp hk₀ p hp hpN (by simpa using dvd_add hpdvd hdiff)
  · have hpN₂ : p ∣ N₂ := Finset.dvd_prod_of_mem _
      (Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hpN, by omega⟩, hpd⟩)
    have hmul : (p : ℤ) ∣ d * (Int.gcdA d N₂ * a + (i : ℤ)) :=
      (show d * (Int.gcdA d N₂ * a + (i : ℤ)) =
        (a + (i : ℤ) * d) - (N₂ : ℤ) * (Int.gcdB d N₂ * a) by linear_combination -a * hbez) ▸
        dvd_sub hpdvd (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hpN₂) _)
    exact ((Int.prime_iff_natAbs_prime.mpr (by simpa using hp)).dvd_or_dvd hmul).elim
      (fun h1 => hpd (Int.natCast_dvd.mp h1)) (int_gcd_natCast_eq_one_iff.mp hcop_i p hp hpN₂)

/-- Centred form of `exists_ap_coprime_of_jacobsthal_le`: if the arithmetic progression
`a + k * d` contains a term coprime to `M ≥ 1`, then for every real `x₀` there is an integer `k`
with `|k - x₀| ≤ j(M) / 2` and `a + k * d` coprime to `M`. -/
lemma exists_ap_coprime_centered {M : ℕ} (hM : 1 ≤ M) (a d : ℤ)
    (hcop : ∃ k : ℤ, Int.gcd (a + k * d) M = 1) (x₀ : ℝ) :
    ∃ k : ℤ, |(k : ℝ) - x₀| ≤ (Nat.jacobsthal M : ℝ) / 2 ∧ Int.gcd (a + k * d) M = 1 := by
  let L := Nat.jacobsthal M; let k₀ : ℤ := ⌊x₀ - (L : ℝ) / 2 + 1⌋; obtain ⟨k₁, hk₁⟩ := hcop
  obtain ⟨i, hi, hci⟩ := exists_ap_coprime_of_jacobsthal_le hM (a + k₀ * d) d
    ⟨k₁ - k₀, by rwa [show a + k₀ * d + (k₁ - k₀) * d = a + k₁ * d by ring]⟩ le_rfl
  refine ⟨k₀ + i, ?_, by rwa [show a + (k₀ + (i : ℤ)) * d = a + k₀ * d + (i : ℤ) * d by ring]⟩
  have := Int.sub_one_lt_floor (x₀ - (L : ℝ) / 2 + 1); have := Int.floor_le (x₀ - (L : ℝ) / 2 + 1)
  have hiR : (i : ℝ) ≤ (L : ℝ) - 1 := by exact_mod_cast (show (i : ℤ) ≤ (L : ℤ) - 1 by omega)
  push_cast; rw [abs_le]; constructor <;> linarith [Nat.cast_nonneg (α := ℝ) i]

/-! ### Bounds on the Jacobsthal function (Lemmas 4.2.2 and 4.2.3) -/

/-- For a prime `q ∣ N`, the prime-to-`q` part `M = N / q ^ v_q(N)` of `N` divides `N`, is not
divisible by `q`, has exactly one fewer distinct prime factor than `N`, and is divisible by every
other prime factor of `N`. -/
lemma ordCompl_dvd_and_cardDistinctFactors {N q : ℕ} (hN : 1 ≤ N) (hq : q.Prime) (hqN : q ∣ N) :
    let M := N / q ^ (N.factorization q)
    M ∣ N ∧ 1 ≤ M ∧ ¬ q ∣ M ∧ ω M + 1 = ω N ∧ ∀ p : ℕ, p.Prime → p ∣ N → p ≠ q → p ∣ M := by
  intro M; have hpow := Nat.ordProj_dvd N q; have hMdvd := Nat.div_dvd_of_dvd hpow
  have hMpos : 1 ≤ M := Nat.pos_of_ne_zero fun h0 => by
    have hmul : q ^ (N.factorization q) * M = N := Nat.mul_div_cancel' hpow
    rw [h0, mul_zero] at hmul; omega
  have hqM : ¬ q ∣ M := Nat.not_dvd_ordCompl hq (by omega)
  have hother : ∀ p : ℕ, p.Prime → p ∣ N → p ≠ q → p ∣ M := fun p hp hpN hpq => by
    rw [← Nat.mul_div_cancel' hpow] at hpN; exact (hp.dvd_mul.mp hpN).resolve_left fun h1 =>
      hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow h1))
  refine ⟨hMdvd, hMpos, hqM, ?_, hother⟩
  simp only [ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors]
  have hpf : N.primeFactors = insert q M.primeFactors := by
    ext pr; simp only [Nat.mem_primeFactors, Finset.mem_insert]
    exact ⟨fun ⟨hpr, hprN, _⟩ => if h : pr = q then Or.inl h else
        Or.inr ⟨hpr, hother pr hpr hprN h, by omega⟩,
      fun h => h.elim (fun he => he ▸ ⟨hq, hqN, by omega⟩)
        (fun ⟨hpr, hprM, _⟩ => ⟨hpr, hprM.trans hMdvd, by omega⟩)⟩
  rw [hpf, Finset.card_insert_of_notMem (fun h => hqM (Nat.dvd_of_mem_primeFactors h))]

private lemma omega_filter_len {n : ℕ} (hn : 1 ≤ n) (ps : List ℕ) (hnd : ps.Nodup)
    (hpr : ∀ p ∈ ps, p.Prime) (hle : ∀ p, p.Prime → p ∣ n → p ∈ ps) :
    ω n = (ps.filter (fun p => decide (p ∣ n))).length := by
  have hpf : n.primeFactors = (ps.filter (fun p => decide (p ∣ n))).toFinset := by
    ext p; simp only [Nat.mem_primeFactors, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun ⟨hp, hpn, _⟩ => ⟨hle p hp hpn, hpn⟩, fun ⟨hm, hpn⟩ => ⟨hpr p hm, hpn, by omega⟩⟩
  rw [ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors, hpf,
    List.toFinset_card_of_nodup (List.Nodup.filter _ hnd)]

/-- **Lemma 4.2.2** (integer form). If `M ∣ N` has one fewer distinct prime factor than `N`,
`N > 210` and `N ≠ 330, 390`, then `11 * j(M) ^ 2 ≤ N`.

The printed proof handles `ω N ≥ 7` (Kanold's bound `j(M) ≤ 2 ^ ω M`) and `ω N ≤ 5` (Jacobsthal's
table) but omits `ω N = 6`. That case is the last branch below: `ω M = 5` gives `j(M) ≤ 32` by
Kanold's bound, and `N ≥ 2 * 3 * 5 * 7 * 11 * 13 = 30030 ≥ 11 * 32 ^ 2`. -/
theorem eleven_mul_jacobsthal_sq_le {M N : ℕ} (hMN : M ∣ N) (hN : 0 < N)
    (hω : ω M + 1 = ω N) (h210 : 210 < N) (h330 : N ≠ 330) (h390 : N ≠ 390) :
    11 * Nat.jacobsthal M ^ 2 ≤ N := by
  have hM : 1 ≤ M := Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_dvd_iff] at hMN; omega
  have hprim := Nat.primorialProd_le_of_cardDistinctFactors_le hN le_rfl; by_cases hd7 : 7 ≤ ω N
  · have hsq : Nat.jacobsthal M ^ 2 ≤ 4 ^ (ω N - 1) :=
      (Nat.pow_le_pow_left (Nat.jacobsthal_le_two_pow_cardDistinctFactors hM) 2).trans_eq
        (by rw [← pow_mul, mul_comm, pow_mul, show ω M = ω N - 1 by omega]; norm_num)
    have hind : ∀ d : ℕ, 7 ≤ d → 11 * 4 ^ (d - 1) ≤ Nat.primorialProd d := fun d hd => by
      induction d, hd using Nat.le_induction with
      | base => rw [Nat.primorialProd_seven]; norm_num
      | succ k hk ih =>
        rw [Nat.primorialProd_succ, show k + 1 - 1 = (k - 1) + 1 by omega, pow_succ, ← mul_assoc]
        have hlt : Nat.nth Nat.Prime 2 < Nat.nth Nat.Prime k :=
          Nat.nth_strictMono Nat.infinite_setOfPred_prime (show 2 < k by omega)
        rw [Nat.nth_prime_two_eq_five] at hlt; exact Nat.mul_le_mul ih (by omega)
    exact (Nat.mul_le_mul_left 11 hsq).trans ((hind (ω N) hd7).trans hprim)
  · by_cases hd3 : ω N ≤ 3
    · nlinarith [show Nat.jacobsthal M ≤ 4 by
        simpa [Nat.primorialProd_two, Nat.jacobsthal_six] using
          Nat.jacobsthal_le_primorialProd_of_cardDistinctFactors_le hM (by omega : ω M ≤ 2)
            (by omega)]
    · have : ω N ≤ 6 := by omega
      interval_cases hd : ω N
      · have hj : Nat.jacobsthal M ≤ 6 := by
          simpa [show ω M = 3 by omega] using Nat.jacobsthal_le_jacobsthalMax hM
        have h396 : 396 ≤ N := by
          by_contra hlt
          have hlen := omega_filter_len (by omega : 1 ≤ N) [2, 3, 5, 7, 11, 13] (by decide)
            (by decide) fun p hp hpN => by
              have hple : p ≤ 13 := by
                by_contra hgt
                obtain ⟨_, hMpos, _, hωM, _⟩ := ordCompl_dvd_and_cardDistinctFactors
                    (by omega : 1 ≤ N) hp hpN
                have : 30 ≤ N / p ^ (N.factorization p) := by
                  simpa [Nat.primorialProd_three] using
                    Nat.primorialProd_le_of_cardDistinctFactors_le hMpos (by omega : 3 ≤ ω _)
                have := Nat.le_self_pow (Nat.Prime.factorization_pos_of_dvd hp (by omega) hpN).ne' p
                nlinarith [Nat.mul_div_cancel' (Nat.ordProj_dvd N p)]
              interval_cases p <;> first | decide | exact absurd hp (by decide)
          have hdec : (List.range 185).all (fun k => let n := 211 + k; n == 330 || n == 390 ||
              ([2, 3, 5, 7, 11, 13].filter (fun p => decide (p ∣ n))).length != 4) = true := by
            decide
          have hm := List.all_eq_true.mp hdec (N - 211) (List.mem_range.mpr (by omega))
          simp only [show 211 + (N - 211) = N by omega, Bool.or_eq_true, beq_iff_eq,
            bne_iff_ne] at hm; rcases hm with (h | h) | h <;> omega
        nlinarith
      · rw [Nat.primorialProd_five] at hprim; nlinarith [show Nat.jacobsthal M ≤ 10 by
          simpa [Nat.primorialProd_four, Nat.jacobsthal_two_hundred_ten] using
            Nat.jacobsthal_le_primorialProd_of_cardDistinctFactors_eq hM (by omega : ω M = 4)
              (by omega)]
      · rw [Nat.primorialProd_six] at hprim; nlinarith [show Nat.jacobsthal M ≤ 32 by
          simpa [show ω M = 5 by omega] using Nat.jacobsthal_le_two_pow_cardDistinctFactors hM]

/-- **Lemma 4.2.2.** If `M ∣ N` has one fewer distinct prime factor than `N`, `N > 210` and
`N ≠ 330, 390`, then `j(M) ^ 2 ≤ N / 11` (as real numbers). -/
theorem jacobsthal_sq_le_div_eleven {M N : ℕ} (hMN : M ∣ N) (hN : 0 < N)
    (hω : ω M + 1 = ω N) (h210 : 210 < N) (h330 : N ≠ 330) (h390 : N ≠ 390) :
    (Nat.jacobsthal M : ℝ) ^ 2 ≤ (N : ℝ) / 11 := by
  linarith [show (11 : ℝ) * (Nat.jacobsthal M : ℝ) ^ 2 ≤ (N : ℝ) by
    exact_mod_cast eleven_mul_jacobsthal_sq_le hMN hN hω h210 h330 h390]

/-- **Lemma 4.2.3** (integer form). For `M ≥ 1` with `M ∉ {1, 2, 3, 4, 5, 6, 7, 10, 12}` we have
`5 * (j(M) + 1) ≤ 2 * M`. -/
theorem five_mul_jacobsthal_succ_le {M : ℕ} (hM : 1 ≤ M)
    (hnot : M ∉ ({1, 2, 3, 4, 5, 6, 7, 10, 12} : Finset ℕ)) :
    5 * (Nat.jacobsthal M + 1) ≤ 2 * M := by
  by_cases hd3 : 3 ≤ ω M
  · have hkan := Nat.jacobsthal_le_two_pow_cardDistinctFactors hM
    have hprim := Nat.primorialProd_le_of_cardDistinctFactors_le hM le_rfl
    have hind : ∀ d : ℕ, 3 ≤ d → 5 * (2 ^ d + 1) ≤ 2 * Nat.primorialProd d := fun d hd => by
      induction d, hd using Nat.le_induction with
      | base => rw [Nat.primorialProd_three]; norm_num
      | succ k hk ih =>
        rw [Nat.primorialProd_succ]
        have hp := (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime k).two_le
        calc 5 * (2 ^ (k + 1) + 1) ≤ 5 * (2 ^ k + 1) * 2 := by rw [pow_succ]; omega
          _ ≤ (2 * Nat.primorialProd k) * Nat.nth Nat.Prime k := Nat.mul_le_mul ih hp
          _ = 2 * (Nat.primorialProd k * Nat.nth Nat.Prime k) := by ring
    have := hind (ω M) hd3; omega
  · have : ω M ≤ 2 := by omega
    interval_cases hd : ω M
    · have hM1 : M = 1 := by
        by_contra hne; obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
        have : 0 < M.primeFactors.card :=
          Finset.card_pos.mpr ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpd, by omega⟩⟩
        rw [cardDistinctFactors_eq_card_primeFactors] at hd; omega
      subst hM1; simp at hnot
    · have hj : Nat.jacobsthal M ≤ 2 := by simpa [hd] using Nat.jacobsthal_le_jacobsthalMax hM
      have : 8 ≤ M := by by_contra hlt; interval_cases M <;> simp at hnot
      omega
    · have hj : Nat.jacobsthal M ≤ 4 := by simpa [hd] using Nat.jacobsthal_le_jacobsthalMax hM
      have : 13 ≤ M := by
        by_contra hlt; interval_cases M <;> try (exact absurd (by decide) hnot)
        · rw [show (8 : ℕ) = 2 ^ 3 from rfl,
            cardDistinctFactors_apply_prime_pow Nat.prime_two (by norm_num)] at hd; omega
        · rw [show (9 : ℕ) = 3 ^ 2 from rfl,
            cardDistinctFactors_apply_prime_pow Nat.prime_three (by norm_num)] at hd; omega
        · rw [show (11 : ℕ) = 11 ^ 1 from rfl,
            cardDistinctFactors_apply_prime_pow (by decide) (by norm_num)] at hd; omega
      omega

/-- **Lemma 4.2.3.** For `M ≥ 1` with `M ∉ {1, 2, 3, 4, 5, 6, 7, 10, 12}` we have
`j(M) ≤ 2 * M / 5 - 1` (as real numbers). -/
theorem jacobsthal_le_two_fifths_sub_one {M : ℕ} (hM : 1 ≤ M)
    (hnot : M ∉ ({1, 2, 3, 4, 5, 6, 7, 10, 12} : Finset ℕ)) :
    (Nat.jacobsthal M : ℝ) ≤ 2 * (M : ℝ) / 5 - 1 := by
  linarith [show (5 : ℝ) * ((Nat.jacobsthal M : ℝ) + 1) ≤ 2 * (M : ℝ) by
    exact_mod_cast five_mul_jacobsthal_succ_le hM hnot]

/-- Linear bounds on the Jacobsthal function: `11 * j(M) ≤ M` for `M ≥ 116`, and `7 * j(M) ≤ M`
for `M ≥ 77`. -/
lemma mul_jacobsthal_le_self {c M : ℕ} (hc : (c = 11 ∧ 116 ≤ M) ∨ (c = 7 ∧ 77 ≤ M)) :
    c * Nat.jacobsthal M ≤ M := by
  have hM1 : 1 ≤ M := by rcases hc with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  have hprim := Nat.primorialProd_le_of_cardDistinctFactors_le hM1 le_rfl; by_cases hd5 : 5 ≤ ω M
  · have hind : ∀ d : ℕ, 5 ≤ d → 11 * 2 ^ d ≤ Nat.primorialProd d := fun d hd => by
      induction d, hd using Nat.le_induction with
      | base => rw [Nat.primorialProd_five]; norm_num
      | succ k hk ih =>
        rw [Nat.primorialProd_succ, pow_succ, ← mul_assoc]
        exact Nat.mul_le_mul ih (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime k).two_le
    have := (Nat.mul_le_mul_left 11 (Nat.jacobsthal_le_two_pow_cardDistinctFactors hM1)).trans
      ((hind (ω M) hd5).trans hprim); rcases hc with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
  · by_cases hd4 : ω M = 4
    · have : Nat.jacobsthal M ≤ 10 := by
        simpa [Nat.primorialProd_four, Nat.jacobsthal_two_hundred_ten] using
          Nat.jacobsthal_le_primorialProd_of_cardDistinctFactors_eq hM1 hd4 (by omega)
      rw [hd4, Nat.primorialProd_four] at hprim; rcases hc with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
    · have : Nat.jacobsthal M ≤ 6 := by
        simpa [Nat.primorialProd_three, Nat.jacobsthal_thirty] using
          Nat.jacobsthal_le_primorialProd_of_cardDistinctFactors_le hM1 (by omega : ω M ≤ 3)
            (by omega)
      rcases hc with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega

/-! ### Trigonometric estimates (Lemma 4.2.7) -/

private lemma nonneg_of_deriv {f f' : ℝ → ℝ} (h0 : f 0 = 0)
    (hd : ∀ s : ℝ, HasDerivAt f (f' s) s) (hpos : ∀ s : ℝ, 0 ≤ s → 0 ≤ f' s)
    {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
  have hmono := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (continuous_iff_continuousAt.mpr fun s => (hd s).continuousAt).continuousOn
    (fun s _ => (hd s).differentiableAt.differentiableWithinAt)
    (fun s hs => by rw [interior_Ici] at hs; rw [(hd s).deriv]; exact hpos s (le_of_lt hs))
  linarith [hmono (Set.mem_Ici.mpr le_rfl) hx hx]

/-- The Taylor lower bound `1 - x² / 2 ≤ cos x`, valid for all real `x`. -/
lemma cos_ge_one_sub_sq_div_two (x : ℝ) : 1 - x ^ 2 / 2 ≤ Real.cos x := by
  have h := nonneg_of_deriv (f := fun s => Real.cos s - (1 - s ^ 2 / 2))
    (f' := fun s => s - Real.sin s) (by simp) (fun s => by
      convert (Real.hasDerivAt_cos s).fun_sub
        ((hasDerivAt_const s (1 : ℝ)).fun_sub ((hasDerivAt_pow 2 s).div_const 2)) using 1; ring)
    (fun s hs => by linarith [Real.sin_le hs]) (abs_nonneg x)
  rw [Real.cos_abs, sq_abs] at h; linarith

/-- The Taylor lower bound `x - x³ / 6 ≤ sin x` for `x ≥ 0`. -/
lemma sin_ge_sub_cube_div_six {x : ℝ} (hx : 0 ≤ x) : x - x ^ 3 / 6 ≤ Real.sin x := by
  linarith [nonneg_of_deriv (f := fun s => Real.sin s - (s - s ^ 3 / 6))
    (f' := fun s => Real.cos s - (1 - s ^ 2 / 2)) (by simp) (fun s => by
      convert (Real.hasDerivAt_sin s).fun_sub
        ((hasDerivAt_id' s).fun_sub ((hasDerivAt_pow 3 s).div_const 6)) using 1; ring)
    (fun s _ => by linarith [cos_ge_one_sub_sq_div_two s]) hx]

private lemma cos_ub (x : ℝ) : Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have h := nonneg_of_deriv (f := fun s => (1 - s ^ 2 / 2 + s ^ 4 / 24) - Real.cos s)
    (f' := fun s => Real.sin s - (s - s ^ 3 / 6)) (by simp) (fun s => by
      convert (((hasDerivAt_const s (1 : ℝ)).fun_sub ((hasDerivAt_pow 2 s).div_const 2)).fun_add
        ((hasDerivAt_pow 4 s).div_const 24)).fun_sub (Real.hasDerivAt_cos s) using 1; ring)
    (fun s hs => by linarith [sin_ge_sub_cube_div_six hs]) (abs_nonneg x)
  rw [Real.cos_abs, show |x| ^ 4 = (|x| ^ 2) ^ 2 by ring, sq_abs] at h
  linarith [show (x ^ 2) ^ 2 = x ^ 4 by ring]

/-- The numerical bound `4 cos(2π/7) < 2.5`. -/
lemma four_cos_two_pi_div_seven_lt_five_halves : 4 * Real.cos (2 * π / 7) < (25 : ℝ) / 10 := by
  have hlo := Real.pi_gt_d4; have hhi := Real.pi_lt_d4; have := cos_ub (2 * π / 7)
  have : (0.8975 : ℝ) ^ 2 < (2 * π / 7) ^ 2 := by nlinarith
  have : (2 * π / 7) ^ 2 < (0.8977 : ℝ) ^ 2 := by nlinarith
  linarith [show (2 * π / 7) ^ 4 < (0.8977 : ℝ) ^ 4 by nlinarith [sq_nonneg (2 * π / 7)]]

/-- The numerical bound `0.617 < 2 cos(2π/5)`. -/
lemma lt_two_cos_two_pi_div_five : (617 : ℝ) / 1000 < 2 * Real.cos (2 * π / 5) := by
  rw [show 2 * π / 5 = π / 2 - π / 10 by ring, Real.cos_pi_div_two_sub]
  have hlo := Real.pi_gt_d4; have hhi := Real.pi_lt_d4; have := sin_ge_sub_cube_div_six
      (x := π / 10) (by positivity)
  linarith [show (π / 10) ^ 3 < (0.315 : ℝ) ^ 3 by nlinarith [sq_nonneg (π / 10), Real.pi_pos]]

/-- If `|x| ≤ y ≤ π` then `cos y ≤ cos x`. -/
lemma cos_le_cos_of_abs_le {x y : ℝ} (hy : y ≤ π) (hxy : |x| ≤ y) : Real.cos y ≤ Real.cos x := by
  rw [← Real.cos_abs x]; exact Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg x, hxy.trans hy⟩
    ⟨(abs_nonneg x).trans hxy, hy⟩ hxy

/-- Midpoint convexity of `t ↦ cos (√t)` on `[0, π²]`. -/
private lemma cos_sqrt_mid {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ π ^ 2) :
    2 * Real.cos (Real.sqrt ((a + b) / 2)) ≤ Real.cos (Real.sqrt a) + Real.cos (Real.sqrt b) := by
  have hsin_pos : ∀ t : ℝ, 0 < t → t ≤ π → 0 < Real.sin t - t * Real.cos t := fun t ht0 htpi => by
    have hd : ∀ s : ℝ, HasDerivAt (fun u => Real.sin u - u * Real.cos u) (s * Real.sin s) s :=
      fun s => by
        convert (Real.hasDerivAt_sin s).fun_sub
          ((hasDerivAt_id' s).fun_mul (Real.hasDerivAt_cos s)) using 1; ring
    simpa using strictMonoOn_of_deriv_pos (convex_Icc 0 π)
      (continuous_iff_continuousAt.mpr fun s => (hd s).continuousAt).continuousOn (fun s hs => by
        rw [interior_Icc] at hs; rw [(hd s).deriv]
        exact mul_pos hs.left (Real.sin_pos_of_pos_of_lt_pi hs.left hs.right))
      ⟨le_refl 0, Real.pi_nonneg⟩ ⟨ht0.le, htpi⟩ ht0
  have hφ_mono : StrictMonoOn (fun t : ℝ => -Real.sin t / (2 * t)) (Set.Ioc 0 π) := by
    have hd : ∀ t : ℝ, t ≠ 0 → HasDerivAt (fun s => -Real.sin s / (2 * s))
        ((Real.sin t - t * Real.cos t) / (2 * t ^ 2)) t := fun t ht => by
      convert (Real.hasDerivAt_sin t).fun_neg.fun_div
        (by simpa using (hasDerivAt_id t).const_mul 2) (mul_ne_zero two_ne_zero ht) using 1
      field_simp [ht]; ring
    exact strictMonoOn_of_deriv_pos (convex_Ioc 0 π)
      (fun t ht => (hd t ht.left.ne').continuousAt.continuousWithinAt) fun t ht => by
        rw [interior_Ioc] at ht; rw [(hd t ht.left.ne').deriv]
        exact div_pos (hsin_pos t ht.left ht.right.le) (mul_pos two_pos (sq_pos_of_pos ht.left))
  let f : ℝ → ℝ := Real.cos ∘ Real.sqrt
  let f' : ℝ → ℝ := fun u => -Real.sin (Real.sqrt u) / (2 * Real.sqrt u)
  have hfd : ∀ u : ℝ, 0 < u → HasDerivAt f (f' u) u := fun u hu => by
    convert (Real.hasDerivAt_cos (Real.sqrt u)).comp u (Real.hasDerivAt_sqrt hu.ne') using 1
    dsimp only [f']; ring
  rcases eq_or_lt_of_le hab with rfl | hlt
  · rw [add_self_div_two, two_mul]
  · set m := (a + b) / 2; have ham : a < m := by dsimp only [m]; linarith
    have hmb : m < b := by dsimp only [m]; linarith
    have hfc : Continuous f := Real.continuous_cos.comp Real.continuous_sqrt
    obtain ⟨ξ₁, hξ₁, heq₁⟩ := exists_hasDerivAt_eq_slope f f' ham hfc.continuousOn
      (fun u hu => hfd u (lt_of_le_of_lt ha hu.left))
    obtain ⟨ξ₂, hξ₂, heq₂⟩ := exists_hasDerivAt_eq_slope f f' hmb hfc.continuousOn
      (fun u hu => hfd u (lt_of_le_of_lt (by linarith) hu.left))
    have hξ₁_pos : 0 < ξ₁ := lt_of_le_of_lt ha hξ₁.left; have hf'_lt : f' ξ₁ < f' ξ₂ := hφ_mono
      ⟨Real.sqrt_pos.mpr hξ₁_pos,
        (Real.sqrt_le_sqrt (by linarith [hξ₁.right])).trans_eq (Real.sqrt_sq Real.pi_nonneg)⟩
      ⟨Real.sqrt_pos.mpr (lt_trans hξ₁_pos (lt_trans hξ₁.right hξ₂.left)),
        (Real.sqrt_le_sqrt (by linarith [hξ₂.right])).trans_eq (Real.sqrt_sq Real.pi_nonneg)⟩
      (Real.sqrt_lt_sqrt hξ₁_pos.le (lt_trans hξ₁.right hξ₂.left))
    have hne : m - a ≠ 0 := sub_ne_zero.mpr ham.ne'
    have h1 := mul_lt_mul_of_pos_right hf'_lt (sub_pos.mpr ham)
    rw [heq₁, heq₂, show b - m = m - a by dsimp only [m]; ring, div_mul_cancel₀ _ hne,
      div_mul_cancel₀ _ hne] at h1; change 2 * f m ≤ f a + f b; linarith

/-- **Lemma 4.2.7** (with the boundary case). If `x² + y² ≤ 2/49` then
`4 cos(2π/7) ≤ 2 cos(2πx) + 2 cos(2πy)`, and the inequality is strict when `x² + y² < 2/49`.
The paper states only the strict version; the non-strict one is what Lemma 4.2.9 uses. -/
theorem four_cos_le_cos_add_cos_of_sq_add_sq_le {x y : ℝ} (hxy : x ^ 2 + y ^ 2 ≤ 2 / 49) :
    4 * Real.cos (2 * π / 7) ≤ 2 * Real.cos (2 * π * x) + 2 * Real.cos (2 * π * y) ∧
    (x ^ 2 + y ^ 2 < 2 / 49 →
      4 * Real.cos (2 * π / 7) < 2 * Real.cos (2 * π * x) + 2 * Real.cos (2 * π * y)) := by
  let a := (2 * π * x) ^ 2; let b := (2 * π * y) ^ 2; let c := (2 * π / 7) ^ 2
  have hcs : ∀ t : ℝ, Real.cos (Real.sqrt ((2 * π * t) ^ 2)) = Real.cos (2 * π * t) := fun t => by
    rw [Real.sqrt_sq_eq_abs, Real.cos_abs]
  have hab_eq : a + b = 4 * π ^ 2 * (x ^ 2 + y ^ 2) := by simp only [a, b]; ring
  have hc_eq : 2 * c = 4 * π ^ 2 * (2 / 49) := by simp only [c]; ring
  have hsum_le : a + b ≤ 2 * c := by nlinarith [sq_nonneg π]
  have h2c_le : 2 * c ≤ π ^ 2 := by nlinarith [sq_nonneg π]
  have hmid :
      2 * Real.cos (Real.sqrt ((a + b) / 2)) ≤ Real.cos (2 * π * x) + Real.cos (2 * π * y) := by
    rcases le_total a b with hab | hba
    · simpa only [a, b, hcs] using
        cos_sqrt_mid (sq_nonneg _) hab (by linarith [sq_nonneg (2 * π * x)])
    · simpa only [a, b, hcs, add_comm ((2 * π * y) ^ 2), add_comm (Real.cos (2 * π * y))] using
        cos_sqrt_mid (sq_nonneg _) hba (by linarith [sq_nonneg (2 * π * y)])
  have h2pi7_le : 2 * π / 7 ≤ π := by linarith [Real.pi_pos]
  have hsqrt_le : Real.sqrt ((a + b) / 2) ≤ 2 * π / 7 :=
    (Real.sqrt_le_sqrt (by linarith : (a + b) / 2 ≤ c)).trans_eq (Real.sqrt_sq (by positivity))
  have hanti := Real.strictAntiOn_cos.antitoneOn
    ⟨Real.sqrt_nonneg _, hsqrt_le.trans h2pi7_le⟩ ⟨by positivity, h2pi7_le⟩ hsqrt_le
  refine ⟨by linarith, fun hlt => ?_⟩
  have hsqrt_lt : Real.sqrt ((a + b) / 2) < 2 * π / 7 :=
    (Real.sqrt_lt_sqrt (by positivity) (by nlinarith [sq_pos_of_pos Real.pi_pos])).trans_eq
      (Real.sqrt_sq (by positivity))
  linarith [Real.strictAntiOn_cos ⟨Real.sqrt_nonneg _, hsqrt_lt.le.trans h2pi7_le⟩
    ⟨by positivity, h2pi7_le⟩ hsqrt_lt]

/-- **Lemma 4.2.7.** If `x² + y² < 2/49` then `2 cos(2πx) + 2 cos(2πy) > 4 cos(2π/7)`. -/
theorem four_cos_lt_cos_add_cos_of_sq_add_sq_lt {x y : ℝ} (hxy : x ^ 2 + y ^ 2 < 2 / 49) :
    2 * Real.cos (2 * π * x) + 2 * Real.cos (2 * π * y) > 4 * Real.cos (2 * π / 7) :=
  (four_cos_le_cos_add_cos_of_sq_add_sq_le hxy.le).right hxy

/-! ### The Galois action on powers of `zeta N` -/

private noncomputable abbrev cycHom := Complex.cyclotomicRingHom

/-- The norm of a complex number with zero imaginary part is the absolute value of its real
part. -/
lemma norm_eq_abs_re_of_im_eq_zero {z : ℂ} (hz : z.im = 0) : ‖z‖ = |z.re| := by
  have hzR : z = (z.re : ℂ) := Complex.ext rfl (by simp [hz])
  conv_lhs => rw [hzR]; rw [Complex.norm_real, Real.norm_eq_abs]

/-- Every Galois conjugate of an element `β` of `ℚ(ζ_n)` is the image of `β` under
`cyclotomicRingHom n u` for some unit `u` of `ZMod n`. -/
lemma exists_cyclotomicRingHom_eq_of_mem_rootSet {n : ℕ} [NeZero n] {β z : ℂ}
    (hmem : β ∈ Complex.cyclotomicIntermediateField n) (hβ : IsAlgebraic ℚ β)
    (hz : z ∈ (minpoly ℚ β).rootSet ℂ) : ∃ u : (ZMod n)ˣ, cyclotomicRingHom n u β = z := by
  have := Finset.mem_image.mp (by
    rw [image_cyclotomicRingHom_eq_conjFinset hmem]; exact (mem_conjFinset_iff hβ).mpr hz)
  rcases this with ⟨u, -, hu⟩; exact ⟨u, hu⟩

/-- `zeta N ^ a` only depends on `a` modulo `N`. -/
lemma zeta_zpow_eq_of_modEq {N : ℕ} {a b : ℤ} (hab : a ≡ b [ZMOD N]) : zeta N ^ a = zeta N ^ b := by
  obtain ⟨q, hq⟩ := Int.ModEq.dvd hab.symm
  rw [show a = b + (N : ℤ) * q by linarith, zpow_add₀ (zeta_ne_zero N), zpow_mul, zpow_natCast,
    zeta_pow_self, one_zpow, mul_one]

/-- For `N > 0` and an integer `m`, `zeta N ^ m = 1` if and only if `N ∣ m`. -/
lemma zeta_zpow_eq_one_iff {N : ℕ} (hN : 0 < N) (m : ℤ) : zeta N ^ m = 1 ↔ (N : ℤ) ∣ m := by
  have hN' : (0 : ℤ) < (N : ℤ) := Int.natCast_pos.mpr hN; let r : ℕ := (m % (N : ℤ)).toNat
  have hr : (r : ℤ) = m % (N : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg m hN'.ne')
  have hzm : zeta N ^ m = zeta N ^ r := by
    rw [← zpow_natCast, hr]; exact zeta_zpow_eq_of_modEq (Int.mod_modEq m (N : ℤ)).symm
  rw [hzm, (isPrimitiveRoot_zeta hN).pow_eq_one_iff_dvd]
  exact ⟨fun ⟨k, hk⟩ => ⟨k + m / N, by
      have hrm : (r : ℤ) = (N : ℤ) * (k : ℤ) := by exact_mod_cast hk
      linear_combination -(Int.emod_add_mul_ediv m (N : ℤ)) + hr.symm + hrm⟩,
    fun h => by have := Int.emod_eq_zero_of_dvd h; rw [show r = 0 by omega]; exact dvd_zero N⟩

/-- If `N ∣ L` then `zeta N = zeta L ^ (L / N)`. -/
lemma zeta_eq_zeta_pow_div {N L : ℕ} (hN : 0 < N) (hL : 0 < L) (hdvd : N ∣ L) :
    zeta N = zeta L ^ (L / N) := by
  rw [zeta_def_of_ne_zero hN.ne', zeta_def_of_ne_zero hL.ne', ← Complex.exp_nat_mul]; congr 1
  have hcast : ((L / N : ℕ) : ℂ) * (N : ℂ) = (L : ℂ) := by exact_mod_cast Nat.div_mul_cancel hdvd
  rw [mul_div_assoc', div_eq_div_iff (Nat.cast_ne_zero.mpr hN.ne') (Nat.cast_ne_zero.mpr hL.ne')]
  linear_combination -(2 * π * Complex.I) * hcast

/-- For `N ∣ L`, the automorphism of `ℚ(ζ_L)` attached to the unit `u` of `ZMod L` sends
`zeta N ^ a` to `zeta N ^ (u * a)`. -/
lemma cyclotomicRingHom_zeta_zpow_of_dvd {N L : ℕ} [NeZero L] (hN : 0 < N) (hdvd : N ∣ L)
    (u : (ZMod L)ˣ) (a : ℤ) :
    cyclotomicRingHom L u (zeta N ^ a) = zeta N ^ (((u : ZMod L).val : ℤ) * a) := by
  have hζu : cycHom L u (zeta L) = zeta L ^ ((u : ZMod L).val) := by
    rw [cycHom, Complex.cyclotomicRingHom_apply,
      Complex.cyclotomicRingEquiv_coe L u ⟨zeta L, zeta_mem_cyclotomicIntermediateField⟩]
    simpa using congr_arg Subtype.val (Complex.cyclotomicSubfieldAut_apply_of_pow_eq_one u
      (x := ⟨zeta L, zeta_mem_cyclotomicIntermediateField⟩) (by ext; exact zeta_pow_self L))
  rw [map_zpow₀, show cycHom L u (zeta N) = zeta N ^ ((u : ZMod L).val) by
    rw [zeta_eq_zeta_pow_div hN (Nat.pos_of_ne_zero (NeZero.ne L)) hdvd, map_pow, hζu, ← pow_mul,
      mul_comm, pow_mul], ← zpow_natCast, ← zpow_mul]

/-- Every integer coprime to `L` is congruent modulo `L` to the value of a unit of `ZMod L`. -/
lemma exists_unit_val_modEq {L : ℕ} [NeZero L] {k : ℤ} (hk : Int.gcd k L = 1) :
    ∃ u : (ZMod L)ˣ, (((u : ZMod L).val : ℤ) ≡ k [ZMOD L]) := by
  have hL' : (0 : ℤ) < (L : ℤ) := Int.natCast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne L))
  let r : ℕ := (k % (L : ℤ)).toNat
  have hr_mod : (r : ℤ) = k % (L : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg k hL'.ne')
  have hr_lt : r < L := by have := Int.emod_lt_of_pos k hL'; omega
  have hr_cop : Nat.Coprime r L := by
    have h1 : Int.gcd (r : ℤ) L = 1 := int_gcd_eq_one_of_modEq (hr_mod ▸ Int.mod_modEq k (L : ℤ)) hk
    simpa [Int.gcd_natCast_natCast, Nat.coprime_iff_gcd_eq_one] using h1
  exact ⟨ZMod.unitOfCoprime r hr_cop, by
    rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast_of_lt hr_lt, hr_mod]
    exact Int.mod_modEq k (L : ℤ)⟩

/-- Chinese remainder theorem for units: residues `r₁`, `r₂` coprime to `N₁`, `N₂` that agree
modulo `gcd N₁ N₂` lift to a common `k` coprime to `lcm N₁ N₂`. -/
lemma exists_gcd_lcm_eq_one_modEq {N₁ N₂ : ℕ} {r₁ r₂ : ℤ}
    (hc₁ : Int.gcd r₁ N₁ = 1) (hc₂ : Int.gcd r₂ N₂ = 1) (hcompat : r₁ ≡ r₂ [ZMOD Nat.gcd N₁ N₂]) :
    ∃ k : ℤ, Int.gcd k (Nat.lcm N₁ N₂) = 1 ∧ k ≡ r₁ [ZMOD N₁] ∧ k ≡ r₂ [ZMOD N₂] := by
  obtain ⟨q, hq⟩ := Int.ModEq.dvd hcompat.symm; have hbez := Nat.gcd_eq_gcd_ab N₁ N₂
  let k : ℤ := r₂ + (N₂ : ℤ) * Nat.gcdB N₁ N₂ * q; have hk2 : k ≡ r₂ [ZMOD N₂] :=
    Int.modEq_iff_dvd.mpr ⟨-(Nat.gcdB N₁ N₂ * q), by simp only [k]; ring⟩
  have hk1 : k ≡ r₁ [ZMOD N₁] :=
    Int.modEq_iff_dvd.mpr ⟨Nat.gcdA N₁ N₂ * q, by simp only [k]; linear_combination hq + q * hbez⟩
  exact ⟨k, int_gcd_natCast_eq_one_iff.mpr fun p hp hpl hpk =>
    (hp.dvd_mul.mp (hpl.trans (Nat.lcm_dvd_mul N₁ N₂))).elim
      (fun hp1 => int_gcd_natCast_eq_one_iff.mp (int_gcd_eq_one_of_modEq hk1 hc₁) p hp hp1 hpk)
      (fun hp2 => int_gcd_natCast_eq_one_iff.mp (int_gcd_eq_one_of_modEq hk2 hc₂) p hp hp2 hpk),
          hk1, hk2⟩

/-- If `x` is coprime to `N / gcd a N`, then there is `k` coprime to `N` with
`k * a ≡ gcd a N * x` modulo `N`. -/
lemma exists_gcd_eq_one_mul_modEq {N : ℕ} (hN : 1 ≤ N) (a x : ℤ)
    (hx : Int.gcd x (N / Int.gcd a N) = 1) :
    ∃ k : ℤ, Int.gcd k N = 1 ∧ k * a ≡ (Int.gcd a N : ℤ) * x [ZMOD N] := by
  set g := Int.gcd a N with hg_def
  have hg_dvd_N : g ∣ N := Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right a N)
  have hg_pos : 0 < g := Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_dvd_iff] at hg_dvd_N; omega
  set M := N / g; have hN_eq : g * M = N := Nat.mul_div_cancel' hg_dvd_N
  obtain ⟨a', ha'⟩ := Int.gcd_dvd_left a N; rw [← hg_def] at ha'
  have ha'M : Int.gcd a' M = 1 := Nat.eq_of_mul_eq_mul_left hg_pos (by
    rw [mul_one, Int.gcd_eq_natAbs_gcd_natAbs, Int.natAbs_natCast, ← Nat.gcd_mul_left, hN_eq,
      ← (by rw [ha', Int.natAbs_mul, Int.natAbs_natCast] : a.natAbs = g * a'.natAbs),
      ← Int.natAbs_natCast N, ← Int.gcd_eq_natAbs_gcd_natAbs])
  have hbez := Int.gcd_eq_gcd_ab a' M; rw [ha'M, Nat.cast_one] at hbez
  let k₀ : ℤ := Int.gcdA a' M * x; have hk₀_a' : k₀ * a' ≡ x [ZMOD M] :=
    Int.modEq_iff_dvd.mpr ⟨Int.gcdB a' M * x, by simp only [k₀]; linear_combination x * hbez⟩
  have hk₀_cop : Int.gcd k₀ M = 1 := int_gcd_natCast_eq_one_iff.mpr fun p hp hpM hpk₀ => by
    obtain ⟨t, ht⟩ := Int.ModEq.dvd hk₀_a'
    exact int_gcd_natCast_eq_one_iff.mp hx p hp hpM
        ((show x = k₀ * a' + (M : ℤ) * t by linarith) ▸ dvd_add
      (dvd_mul_of_dvd_left hpk₀ _) (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hpM) _))
  obtain ⟨t, ht⟩ := exists_gcd_add_mul_eq_one hk₀_cop hN; obtain ⟨q, hq⟩ := Int.ModEq.dvd hk₀_a'
  have hN_cast : (N : ℤ) = (g : ℤ) * (M : ℤ) := by exact_mod_cast hN_eq.symm
  exact ⟨k₀ + t * (M : ℤ), ht, Int.modEq_iff_dvd.mpr ⟨q - t * a', by
    rw [ha', hN_cast]; linear_combination (g : ℤ) * hq⟩⟩

/-- `cos (2π x / N)` only depends on the integer `x` modulo `N`. -/
lemma cos_two_pi_mul_div_eq_of_modEq {N : ℕ} (hN : 0 < N) {x y : ℤ} (hxy : x ≡ y [ZMOD N]) :
    Real.cos (2 * π * (x : ℝ) / N) = Real.cos (2 * π * (y : ℝ) / N) := by
  obtain ⟨q, hq⟩ := Int.ModEq.dvd hxy
  have hy : (y : ℝ) = (x : ℝ) + N * q := by exact_mod_cast (by linarith : y = x + N * q)
  have hang : 2 * π * (y : ℝ) / N = 2 * π * (x : ℝ) / N + (q : ℤ) * (2 * π) := by
    rw [hy]; field_simp [Nat.cast_ne_zero.mpr hN.ne']
  rw [hang]; exact (Real.cos_add_int_mul_two_pi _ q).symm

/-- If `zeta N ^ c = -1` and `k` is coprime to `N`, then `zeta N ^ (k * c) = -1`. -/
lemma zeta_zpow_mul_eq_neg_one {N : ℕ} (hN : 0 < N) {c k : ℤ}
    (hc : zeta N ^ c = -1) (hk : Int.gcd k N = 1) : zeta N ^ (k * c) = -1 := by
  have h2N : 2 ∣ N := by
    have h2c := (zeta_zpow_eq_one_iff hN (2 * c)).mp
        (by rw [mul_comm, zpow_mul, zpow_two, hc]; norm_num)
    by_contra h2; have hnd := natCast_dvd_of_gcd_eq_one_of_dvd_mul
        ((Int.gcd_natCast_natCast 2 N).trans
      (Nat.prime_two.coprime_iff_not_dvd.mpr h2).gcd_eq_one) h2c
    have := (zeta_zpow_eq_one_iff hN c).mpr hnd; rw [hc] at this; norm_num at this
  have hodd : Odd k.natAbs := by
    by_contra hev; exact int_gcd_natCast_eq_one_iff.mp hk 2 Nat.prime_two h2N
      (Int.natCast_dvd.mpr (Nat.not_odd_iff_even.mp hev).two_dvd)
  rw [mul_comm, zpow_mul, hc]; rcases Int.natAbs_eq k with h | h
  · rw [h, zpow_natCast, hodd.neg_one_pow]
  · rw [h, zpow_neg, zpow_natCast, hodd.neg_one_pow, inv_neg, inv_one]

/-- A nontrivial cube root of unity `w` satisfies `w² + w + 1 = 0` and `w⁻¹ = w²`. -/
lemma sq_add_self_add_one_eq_zero_of_cube_eq_one {w : ℂ} (h3 : w ^ 3 = 1) (hne : w ≠ 1) :
    w ^ 2 + w + 1 = 0 ∧ w⁻¹ = w ^ 2 := by
  have hq := (mul_eq_zero.mp (show (w - 1) * (w ^ 2 + w + 1) = 0 by
    linear_combination h3)).resolve_left (sub_ne_zero.mpr hne)
  have hw0 : w ≠ 0 := fun h0 => by rw [h0] at h3; norm_num at h3
  exact ⟨hq, mul_left_cancel₀ hw0 (by rw [mul_inv_cancel₀ hw0, ← pow_succ', h3])⟩

/-- A sum of two roots of unity has `numRoots` at most `2`. -/
lemma numRoots_add_le_two {x y : ℂ} (hx : IsRootOfUnity x) (hy : IsRootOfUnity y) :
    numRoots (x + y) ≤ 2 :=
  numRoots_le_of_eq_sum ![x, y] (fun i => by fin_cases i <;> simp [hx, hy])
    (by simp [Fin.sum_univ_two])

end Papers.arxiv_1004_0665
