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

public import Papers.arxiv_1004_0665.Graph.Examples.Criteria

import Mathlib.NumberTheory.Real.Irrational
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots

/-!
# Computable polynomial certificates for spectral radii of extended graphs

This file contains the computable checkers, and their soundness proofs, behind the treatment of
the three graph families of Example 10.1.9 and Corollary 10.1.10 of Calegari, Morrison, Snyder
(arXiv:1004.0665v2). Polynomials in `ℤ[X]` are represented by coefficient lists `List ℤ`
(lowest degree first, see `listToPoly`), so that all checks can be evaluated by kernel `decide`.
None of the checkers appears in the paper, which says only that the polynomials for small `n`
were enumerated explicitly.

Throughout, `P_m = extendCharpoly Γ v m` is the characteristic polynomial of the paper's `Γ_n`
with `n = |V| + m`, and for bipartite `Γ` one writes `P_m(x) = x ^ (n % 2) * Q_m(x ^ 2)`.

## Main definitions

* `listToPoly`, `polyAddList`, `polySubList`, `polyMulList`, `polyTrimList`, `derivList`,
  `evalListInt`, `evalListMod`: list arithmetic, each with a lemma relating it to `ℤ[X]`.
* `checkOrderCert cs crev N p r`: certificate that no primitive `N`-th root of unity `u`
  satisfies `u ^ k * C(u) = C^rev(u)`; here `p ∣ Φ_N(r)`, and `p` need not be prime.
* `stripCyc6`: removes the factors `y`, `y - 1`, `y - 2`, `y - 3`, `y - 4`, `y ^ 2 - 4 * y + 2`
  (the minimal polynomials of `2 + ζ + ζ⁻¹` for `ζ` of order `2, 3, 4, 6, 1, 8`) from `Q_m`.
* `checkHenselS`, `checkHenselQStep`, `checkHenselQBatch`: check the hypotheses of
  `hensel_not_isCyclotomicInt_of_zmod_roots` for the stripped factor of `Q_m` at a prime `p`,
  for one `m` or for a list of pairs `(k, p)` with `m = m₀ + 2 * k`.

## Main results

* `not_isPrimitiveRoot_of_checkOrderCert`: soundness of `checkOrderCert`.
* `checkHenselQStep_sound`: if `checkHenselQStep qs p = true` for a prime `p`, where `qs`
  represents `Q_m`, and all eigenvalues `z` of `Γ_n` with `z ^ 2 = 2 + ζ + ζ⁻¹` have `ζ` of order
  `1, 2, 3, 4, 6` or `8`, then the largest eigenvalue `λ` of `Γ_n` is simple and `λ ^ 2` is not a
  cyclotomic integer.
* `checkHenselQBatch_sound`: a successful batch check gives `checkHenselQStep` for every entry.
* `exists_bipartite_charpoly_comp_sq`: the characteristic polynomial of a bipartite graph on
  `W` is `X ^ (|W| % 2) * Q(X ^ 2)` for a monic `Q` of degree `|W| / 2`.
* `bipartite_extend_large_m_not_isCyclotomicInt`: the same conclusion as
  `checkHenselQStep_sound`, for all `m` large enough in terms of `graphK Γ v` (the constant
  `K(Γ)` of Lemma 10.1.4) and a bound `Cmax` on the total degree of the cyclotomic factors of
  `P_m`. This is the inequality `n ≥ 4 * K(Γ) + 9 * |𝒮|` from the proof of Theorem 10.0.1.
-/

public section

open scoped BigOperators ComplexConjugate Matrix Polynomial Real
open Complex Matrix Polynomial SimpleGraph

namespace Papers.arxiv_1004_0665

/-! ### Certificates excluding roots of unity of a given order -/

/-- `(acc * base ^ exp) % p` by repeated squaring for `fuel` steps, then direct evaluation. -/
@[expose] def powModFuel (p : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, base, exp, acc => (acc * base ^ exp) % p
  | fuel + 1, base, exp, acc =>
    if exp = 0 then acc % p
    else if exp % 2 = 1 then
      powModFuel p fuel ((base * base) % p) (exp / 2) ((acc * base) % p)
    else
      powModFuel p fuel ((base * base) % p) (exp / 2) acc

/-- Fast binary modular exponentiation `a ^ e % p` (structurally recursive for kernel `decide`). -/
@[expose] def powMod (a e p : ℕ) : ℕ :=
  if p = 0 then 0
  else powModFuel p 20 (a % p) e 1

private lemma powModFuel_eq (p fuel base exp acc : ℕ) :
    powModFuel p fuel base exp acc = (acc * base ^ exp) % p := by
  induction fuel generalizing base exp acc with
  | zero => rfl
  | succ fuel ih =>
    unfold powModFuel
    by_cases h0 : exp = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      split_ifs with hodd
      · rw [ih]
        have hdiv : exp = 2 * (exp / 2) + 1 := by omega
        conv_rhs => rw [hdiv, pow_succ, pow_mul, sq]
        have h1 : (acc * base % p * (base * base % p) ^ (exp / 2)) % p =
            (acc * base * (base * base) ^ (exp / 2)) % p := by
          rw [Nat.mul_mod, Nat.mod_mod, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod]
        rw [h1]
        congr 1
        ring
      · rw [ih]
        have hdiv : exp = 2 * (exp / 2) := by omega
        conv_rhs => rw [hdiv, pow_mul, sq]
        simp [Nat.mul_mod, Nat.pow_mod]

/-- `powMod` computes `a ^ e % p`. -/
lemma powMod_eq (a e p : ℕ) (hp : p ≠ 0) : powMod a e p = (a ^ e) % p := by
  unfold powMod
  simp only [hp, ↓reduceIte]
  rw [powModFuel_eq, one_mul, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod]

/-- The polynomial in `ℤ[X]` with the given list of coefficients, lowest degree first. -/
noncomputable def listToPoly : List ℤ → ℤ[X]
  | [] => 0
  | a :: as => Polynomial.C a + Polynomial.X * listToPoly as

lemma eval_listToPoly_cons (a : ℤ) (as : List ℤ) (x : ℤ) :
    (listToPoly (a :: as)).eval x = a + x * (listToPoly as).eval x := by
  simp [listToPoly]

/-- Evaluate a `List ℤ` polynomial at `r : ℕ` modulo `p : ℕ`, with value in `0, ..., p - 1`. -/
@[expose] def evalListMod (cs : List ℤ) (r p : ℕ) : ℕ :=
  if p = 0 then 0
  else
    cs.foldr (fun c acc =>
      let cmod : ℕ := (c % (p : ℤ) + (p : ℤ)).toNat % p
      (cmod + r * acc) % p) 0

private lemma int_emod_add_toNat_mod (c : ℤ) (p : ℕ) (hp : p ≠ 0) :
    (((c % (p : ℤ) + (p : ℤ)).toNat % p : ℕ) : ℤ) ≡ c [ZMOD (p : ℤ)] := by
  have hp_pos : (0 : ℤ) < p := by positivity
  have hnn : 0 ≤ c % (p : ℤ) + (p : ℤ) := by
    have := Int.emod_nonneg c (ne_of_gt hp_pos)
    omega
  rw [Int.ModEq, Int.natCast_emod, Int.toNat_of_nonneg hnn]
  simp

/-- `evalListMod cs r p` is congruent modulo `p` to the value of `listToPoly cs` at `r`. -/
lemma evalListMod_modEq (cs : List ℤ) (r p : ℕ) (hp : p ≠ 0) :
    ((evalListMod cs r p : ℕ) : ℤ) ≡ (listToPoly cs).eval (r : ℤ) [ZMOD (p : ℤ)] := by
  unfold evalListMod
  simp only [hp, ↓reduceIte]
  induction cs with
  | nil => simp [listToPoly, Int.ModEq]
  | cons a as ih =>
    simp only [List.foldr_cons, eval_listToPoly_cons]
    have h1 : (((((a % (p : ℤ) + (p : ℤ)).toNat % p +
        r * as.foldr (fun c acc => ((c % (p : ℤ) + (p : ℤ)).toNat % p + r * acc) % p) 0) % p : ℕ) :
        ℤ)) ≡ (((a % (p : ℤ) + (p : ℤ)).toNat % p : ℕ) : ℤ) +
          (r : ℤ) * ((as.foldr (fun c acc =>
            ((c % (p : ℤ) + (p : ℤ)).toNat % p + r * acc) % p) 0 : ℕ) : ℤ) [ZMOD (p : ℤ)] := by
      rw [Int.ModEq, Int.natCast_emod]
      push_cast
      exact Int.emod_emod _ _
    exact h1.trans ((int_emod_add_toNat_mod a p hp).add (Int.ModEq.mul_left (r : ℤ) ih))

/-- Certificate checker for the claim that no primitive `N`-th root of unity `u` satisfies
`u ^ k * C(u) = C^rev(u)`, where `cs` and `crev` are the coefficient lists of `C` and `C^rev`.
It checks that `r ^ N ≡ 1 (mod p)`, that `r ^ (N / q) - 1` is coprime to `p` for each prime
`q ∈ {2, 3, 5, 7, 11, 13}` dividing `N`, and that `C(r) ^ N ≢ C^rev(r) ^ N (mod p)`. The modulus
`p` is not required to be prime. -/
@[expose] def checkOrderCert (cs crev : List ℤ) (N p r : ℕ) : Bool :=
  (1 < p) && (1 ≤ N) &&
  (powMod r N p == 1) &&
  ([2, 3, 5, 7, 11, 13].all fun q =>
    if N % q == 0 then Nat.gcd (powMod r (N / q) p + p - 1) p == 1 else true) &&
  (powMod (evalListMod cs r p) N p != powMod (evalListMod crev r p) N p)

private lemma dvd_eval_cyclotomic_of_coprime_proper {N p r : ℕ} (hp : 1 < p) (hN : 1 ≤ N)
    (hpf : ∀ q : ℕ, q.Prime → q ∣ N → q ∈ ([2, 3, 5, 7, 11, 13] : List ℕ))
    (hrN : powMod r N p = 1)
    (hcop : ∀ q ∈ ([2, 3, 5, 7, 11, 13] : List ℕ), q ∣ N →
      Nat.gcd (powMod r (N / q) p + p - 1) p = 1) :
    (p : ℤ) ∣ (Polynomial.cyclotomic N ℤ).eval (r : ℤ) := by
  have hp0 : p ≠ 0 := by omega
  have hprod : (Polynomial.X ^ N - 1 : ℤ[X]) =
      ∏ d ∈ N.divisors, Polynomial.cyclotomic d ℤ :=
    (Polynomial.prod_cyclotomic_eq_X_pow_sub_one (Nat.pos_of_ne_zero (by omega)) ℤ).symm
  have hmemN : N ∈ N.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩
  have hsplit : (Polynomial.X ^ N - 1 : ℤ[X]) =
      Polynomial.cyclotomic N ℤ *
        ∏ d ∈ N.divisors.erase N, Polynomial.cyclotomic d ℤ := by
    rw [hprod, ← Finset.mul_prod_erase N.divisors _ hmemN]
  have heval := congrArg (Polynomial.eval (r : ℤ)) hsplit
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
    Polynomial.eval_mul, Polynomial.eval_prod] at heval
  have hp_dvd_lhs : (p : ℤ) ∣ (r : ℤ) ^ N - 1 := by
    rw [powMod_eq r N p hp0] at hrN
    have hmod : ((r : ℤ) ^ N) % (p : ℤ) = 1 := by
      have h1 : ((r ^ N % p : ℕ) : ℤ) = (1 : ℤ) := by exact_mod_cast hrN
      simpa [Int.natCast_emod, Nat.cast_pow] using h1
    have hdvd : (p : ℤ) ∣ (r : ℤ) ^ N - ((r : ℤ) ^ N) % (p : ℤ) := by
      refine ⟨(r : ℤ) ^ N / (p : ℤ), ?_⟩
      linarith [Int.mul_ediv_add_emod ((r : ℤ) ^ N) (p : ℤ)]
    rwa [hmod] at hdvd
  rw [heval] at hp_dvd_lhs
  have hcop_prod : IsCoprime (p : ℤ)
      (∏ d ∈ N.divisors.erase N, (Polynomial.cyclotomic d ℤ).eval (r : ℤ)) := by
    refine IsCoprime.prod_right fun d hd => ?_
    rw [Finset.mem_erase, Nat.mem_divisors] at hd
    obtain ⟨hd_ne, hd_dvd, -⟩ := hd
    obtain ⟨k, hk⟩ := hd_dvd
    have hk_gt1 : 1 < k := by
      by_contra hle
      have hk0 : k ≠ 0 := by intro h; rw [h, mul_zero] at hk; omega
      have hk1 : k = 1 := by omega
      rw [hk1, mul_one] at hk
      exact hd_ne hk.symm
    obtain ⟨q, hq_prime, hq_dvd_k⟩ := Nat.exists_prime_and_dvd (by omega : k ≠ 1)
    have hq_dvd_N : q ∣ N := dvd_trans hq_dvd_k (by rw [hk]; exact dvd_mul_left k d)
    have hd_dvd_Nq : d ∣ N / q := by
      obtain ⟨m, hm⟩ := hq_dvd_k
      have hNq : N / q = d * m := by
        rw [hk, hm, ← mul_assoc, mul_comm d q, mul_assoc, Nat.mul_div_cancel_left _ hq_prime.pos]
      rw [hNq]
      exact dvd_mul_right d m
    have hq_mem : q ∈ ([2, 3, 5, 7, 11, 13] : List ℕ) := hpf q hq_prime hq_dvd_N
    have hg1 : Nat.gcd (powMod r (N / q) p + p - 1) p = 1 := hcop q hq_mem hq_dvd_N
    have hd_pos : 0 < d := Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_mul] at hk; omega
    have hdvd1 : (Polynomial.cyclotomic d ℤ).eval (r : ℤ) ∣ (r : ℤ) ^ d - 1 := by
      have h1 := Polynomial.prod_cyclotomic_eq_X_pow_sub_one hd_pos (R := ℤ)
      have hmemd : d ∈ d.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩
      have hdvd_poly : Polynomial.cyclotomic d ℤ ∣ (Polynomial.X ^ d - 1 : ℤ[X]) := by
        rw [← h1]
        exact Finset.dvd_prod_of_mem _ hmemd
      obtain ⟨g, hg⟩ := hdvd_poly
      refine ⟨g.eval (r : ℤ), ?_⟩
      have := congrArg (Polynomial.eval (r : ℤ)) hg
      simpa using this
    have hdvd2 : (r : ℤ) ^ d - 1 ∣ (r : ℤ) ^ (N / q) - 1 := by
      obtain ⟨t, ht⟩ := hd_dvd_Nq
      rw [ht, pow_mul]
      have hsub := sub_dvd_pow_sub_pow ((r : ℤ) ^ d) (1 : ℤ) t
      simpa using hsub
    have hdvd_tot : (Polynomial.cyclotomic d ℤ).eval (r : ℤ) ∣ (r : ℤ) ^ (N / q) - 1 :=
      dvd_trans hdvd1 hdvd2
    have hcop_Nq : IsCoprime (p : ℤ) ((r : ℤ) ^ (N / q) - 1) := by
      rw [powMod_eq r (N / q) p hp0] at hg1
      have hmod : (((r ^ (N / q) % p + p - 1 : ℕ) : ℤ)) ≡
          (r : ℤ) ^ (N / q) - 1 [ZMOD (p : ℤ)] := by
        have h1le : 1 ≤ r ^ (N / q) % p + p := by omega
        rw [Int.ModEq, Nat.cast_sub h1le, Nat.cast_add, Int.natCast_emod, Nat.cast_pow,
          Nat.cast_one]
        have hsub : ((r : ℤ) ^ (N / q) % (p : ℤ) + (p : ℤ) - 1) % (p : ℤ) =
            ((r : ℤ) ^ (N / q) % (p : ℤ) - 1) % (p : ℤ) := by
          have : (r : ℤ) ^ (N / q) % (p : ℤ) + (p : ℤ) - 1 =
              ((r : ℤ) ^ (N / q) % (p : ℤ) - 1) + (p : ℤ) := by ring
          rw [this, Int.add_emod_right]
        rw [hsub, Int.sub_emod, Int.emod_emod, ← Int.sub_emod]
      have hcop_nat : IsCoprime ((r ^ (N / q) % p + p - 1 : ℕ) : ℤ) (p : ℤ) :=
        Nat.isCoprime_iff_coprime.mpr hg1
      obtain ⟨u, v, huv⟩ := hcop_nat
      obtain ⟨k', hk'⟩ := Int.modEq_iff_dvd.mp hmod
      refine ⟨v - u * k', u, ?_⟩
      linear_combination huv + u * hk'
    obtain ⟨u, v, huv⟩ := hcop_Nq
    obtain ⟨w, hw⟩ := hdvd_tot
    exact ⟨u, v * w, by linear_combination huv - v * hw⟩
  exact hcop_prod.dvd_of_dvd_mul_right hp_dvd_lhs

private lemma cyclotomic_int_dvd_of_isPrimitiveRoot {N : ℕ} (hN : 0 < N)
    {u : ℂ} (hu : IsPrimitiveRoot u N) {f : ℤ[X]} (hf : Polynomial.aeval u f = 0) :
    Polynomial.cyclotomic N ℤ ∣ f := by
  have : NeZero (N : ℂ) := ⟨by exact_mod_cast (show N ≠ 0 by omega)⟩
  have hmon : (Polynomial.cyclotomic N ℤ).Monic := Polynomial.cyclotomic.monic N ℤ
  set q := f /ₘ Polynomial.cyclotomic N ℤ
  set r := f %ₘ Polynomial.cyclotomic N ℤ
  have hdiv : r + Polynomial.cyclotomic N ℤ * q = f :=
    Polynomial.modByMonic_add_div f (Polynomial.cyclotomic N ℤ)
  have hr_deg : r.degree < (Polynomial.cyclotomic N ℤ).degree :=
    Polynomial.degree_modByMonic_lt f hmon
  have hmin_Q : minpoly ℚ u = Polynomial.cyclotomic N ℚ := by
    have hirr : Irreducible (Polynomial.cyclotomic N ℚ) :=
      Polynomial.cyclotomic.irreducible_rat hN
    have hmonQ : (Polynomial.cyclotomic N ℚ).Monic := Polynomial.cyclotomic.monic N ℚ
    have hroot : Polynomial.aeval u (Polynomial.cyclotomic N ℚ) = 0 := by
      have h1 : (Polynomial.cyclotomic N ℂ).IsRoot u :=
        (Polynomial.isRoot_cyclotomic_iff (n := N) (R := ℂ) (μ := u)).mpr hu
      have hmap : (Polynomial.cyclotomic N ℚ).map (algebraMap ℚ ℂ) =
          Polynomial.cyclotomic N ℂ := Polynomial.map_cyclotomic N (algebraMap ℚ ℂ)
      rwa [Polynomial.aeval_def, ← Polynomial.eval_map, hmap]
    exact (minpoly.eq_of_irreducible_of_monic hirr hroot hmonQ).symm
  have hdvd_fQ : Polynomial.cyclotomic N ℚ ∣ f.map (Int.castRingHom ℚ) := by
    rw [← hmin_Q]
    apply minpoly.dvd
    have hcast_eq : Int.castRingHom ℚ = algebraMap ℤ ℚ := rfl
    rw [hcast_eq, Polynomial.aeval_map_algebraMap]
    exact hf
  have hmap_cyc : (Polynomial.cyclotomic N ℤ).map (Int.castRingHom ℚ) =
      Polynomial.cyclotomic N ℚ := Polynomial.map_cyclotomic N (Int.castRingHom ℚ)
  have hdvd_rQ : Polynomial.cyclotomic N ℚ ∣ r.map (Int.castRingHom ℚ) := by
    have hdivQ := congrArg (Polynomial.map (Int.castRingHom ℚ)) hdiv
    rw [Polynomial.map_add, Polynomial.map_mul, hmap_cyc] at hdivQ
    have hsub : r.map (Int.castRingHom ℚ) =
        f.map (Int.castRingHom ℚ) - Polynomial.cyclotomic N ℚ * q.map (Int.castRingHom ℚ) := by
      rw [← hdivQ]; ring
    rw [hsub]
    exact dvd_sub hdvd_fQ (dvd_mul_right _ _)
  have hr0 : r = 0 := by
    by_contra hrne
    have hrQ_ne : r.map (Int.castRingHom ℚ) ≠ 0 := by
      intro h0
      exact hrne (Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
        (by simpa using h0))
    have hdeg_le : (Polynomial.cyclotomic N ℚ).degree ≤ (r.map (Int.castRingHom ℚ)).degree :=
      Polynomial.degree_le_of_dvd hdvd_rQ hrQ_ne
    have hdeg_eq1 : (r.map (Int.castRingHom ℚ)).degree = r.degree :=
      Polynomial.degree_map_eq_of_injective Int.cast_injective r
    have hdeg_eq2 : (Polynomial.cyclotomic N ℚ).degree = (Polynomial.cyclotomic N ℤ).degree := by
      rw [← hmap_cyc]
      exact Polynomial.degree_map_eq_of_injective Int.cast_injective _
    rw [hdeg_eq1, hdeg_eq2] at hdeg_le
    exact not_lt_of_ge hdeg_le hr_deg
  rw [hr0, zero_add] at hdiv
  exact ⟨q, hdiv.symm⟩

/-- Soundness of `checkOrderCert`: if `checkOrderCert cs crev N p r = true`, every prime factor
of `N` is in `[2, 3, 5, 7, 11, 13]`, `C = listToPoly cs` and `polyRev D C = listToPoly crev`,
then no primitive `N`-th root of unity `u : ℂ` satisfies
`u ^ k * aeval u C = aeval u (polyRev D C)`, for any `k`. -/
theorem not_isPrimitiveRoot_of_checkOrderCert {D k N p r : ℕ} {C : ℤ[X]}
    {cs crev : List ℤ} (hC : C = listToPoly cs) (hCrev : polyRev D C = listToPoly crev)
    (hpf : ∀ q : ℕ, q.Prime → q ∣ N → q ∈ ([2, 3, 5, 7, 11, 13] : List ℕ))
    (hcert : checkOrderCert cs crev N p r = true)
    {u : ℂ} (hu : IsPrimitiveRoot u N)
    (hroot : u ^ k * Polynomial.aeval u C = Polynomial.aeval u (polyRev D C)) :
    False := by
  simp only [checkOrderCert, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq,
    List.all_eq_true] at hcert
  rcases hcert with ⟨⟨⟨⟨hp_gt, hN_ge⟩, hrN⟩, hcop_raw⟩, hne⟩
  have hp0 : p ≠ 0 := by omega
  have hcop : ∀ q ∈ ([2, 3, 5, 7, 11, 13] : List ℕ), q ∣ N →
      Nat.gcd (powMod r (N / q) p + p - 1) p = 1 := by
    intro q hq hdvd
    have h := hcop_raw q hq
    have hmod0 : N % q = 0 := Nat.mod_eq_zero_of_dvd hdvd
    simp only [hmod0, ↓reduceIte, beq_iff_eq] at h
    exact h
  have hp_dvd_cyc : (p : ℤ) ∣ (Polynomial.cyclotomic N ℤ).eval (r : ℤ) :=
    dvd_eval_cyclotomic_of_coprime_proper hp_gt hN_ge hpf hrN hcop
  have hpow_eq : Polynomial.aeval u (C ^ N - (polyRev D C) ^ N) = 0 := by
    rw [map_sub, map_pow, map_pow]
    have h1 : (Polynomial.aeval u (polyRev D C)) ^ N =
        (u ^ k * Polynomial.aeval u C) ^ N := by rw [hroot]
    rw [mul_pow, ← pow_mul, mul_comm k N, pow_mul, hu.pow_eq_one, one_pow, one_mul] at h1
    rw [h1, sub_self]
  have hdvd_poly : Polynomial.cyclotomic N ℤ ∣ C ^ N - (polyRev D C) ^ N :=
    cyclotomic_int_dvd_of_isPrimitiveRoot (by omega) hu hpow_eq
  obtain ⟨g, hg⟩ := hdvd_poly
  have hp_dvd_diff : (p : ℤ) ∣ (C.eval (r : ℤ)) ^ N - ((polyRev D C).eval (r : ℤ)) ^ N := by
    have hev := congrArg (Polynomial.eval (r : ℤ)) hg
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_mul] at hev
    rw [hev]
    exact dvd_mul_of_dvd_left hp_dvd_cyc _
  have h1 := (evalListMod_modEq cs r p hp0).pow N
  have h2 := (evalListMod_modEq crev r p hp0).pow N
  rw [← hC] at h1
  rw [← hCrev] at h2
  have hmod_C : (C.eval (r : ℤ)) ^ N ≡ ((polyRev D C).eval (r : ℤ)) ^ N [ZMOD (p : ℤ)] :=
    (Int.modEq_iff_dvd.mpr hp_dvd_diff).symm
  have hdiff : ((evalListMod cs r p : ℕ) : ℤ) ^ N ≡
      ((evalListMod crev r p : ℕ) : ℤ) ^ N [ZMOD (p : ℤ)] :=
    h1.trans (hmod_C.trans h2.symm)
  rw [powMod_eq _ N p hp0, powMod_eq _ N p hp0] at hne
  apply hne
  have hmod_int : (((evalListMod cs r p) ^ N % p : ℕ) : ℤ) =
      (((evalListMod crev r p) ^ N % p : ℕ) : ℤ) := by
    simpa [Int.ModEq, Int.natCast_emod, Nat.cast_pow] using hdiff
  exact_mod_cast hmod_int

/-! ### List arithmetic for integer polynomials -/

/-- Add two `List ℤ` polynomials (low-to-high). -/
@[expose] def polyAddList : List ℤ → List ℤ → List ℤ
  | [], bs => bs
  | as, [] => as
  | a :: as, b :: bs => (a + b) :: polyAddList as bs

/-- Subtract two `List ℤ` polynomials (low-to-high). -/
@[expose] def polySubList : List ℤ → List ℤ → List ℤ
  | [], bs => bs.map (- ·)
  | as, [] => as
  | a :: as, b :: bs => (a - b) :: polySubList as bs

/-- Trim trailing zeros from a `List ℤ` polynomial. -/
@[expose] def polyTrimList (cs : List ℤ) : List ℤ :=
  (cs.reverse.dropWhile (· == 0)).reverse

lemma listToPoly_polyAddList (as bs : List ℤ) :
    listToPoly (polyAddList as bs) = listToPoly as + listToPoly bs := by
  induction as generalizing bs with
  | nil => simp [polyAddList, listToPoly]
  | cons a as ih =>
    cases bs with
    | nil => simp [polyAddList, listToPoly]
    | cons b bs =>
      simp only [polyAddList, listToPoly, ih, map_add]
      ring

lemma listToPoly_map_neg (bs : List ℤ) :
    listToPoly (bs.map (- ·)) = -listToPoly bs := by
  induction bs with
  | nil => simp [listToPoly]
  | cons b bs ih =>
    simp only [List.map_cons, listToPoly, ih, map_neg]
    ring

lemma listToPoly_polySubList (as bs : List ℤ) :
    listToPoly (polySubList as bs) = listToPoly as - listToPoly bs := by
  induction as generalizing bs with
  | nil => simp [polySubList, listToPoly, listToPoly_map_neg, sub_eq_add_neg]
  | cons a as ih =>
    cases bs with
    | nil => simp [polySubList, listToPoly]
    | cons b bs =>
      simp only [polySubList, listToPoly, ih, map_sub]
      ring

private lemma listToPoly_append (as bs : List ℤ) :
    listToPoly (as ++ bs) = listToPoly as + Polynomial.X ^ as.length * listToPoly bs := by
  induction as with
  | nil => simp [listToPoly]
  | cons a as ih =>
    simp only [List.cons_append, listToPoly, ih, List.length_cons, pow_succ']
    ring

lemma listToPoly_polyTrimList (cs : List ℤ) :
    listToPoly (polyTrimList cs) = listToPoly cs := by
  unfold polyTrimList
  have hrev : ∀ l : List ℤ, listToPoly (l.dropWhile (· == 0)).reverse = listToPoly l.reverse := by
    intro l
    induction l with
    | nil => rfl
    | cons a as ih =>
      simp only [List.dropWhile_cons]
      by_cases ha : a = 0
      · subst ha
        simp only [beq_self_eq_true, ↓reduceIte, ih, List.reverse_cons, listToPoly_append,
          listToPoly, map_zero, mul_zero, add_zero]
      · have hne : (a == 0) = false := beq_false_of_ne ha
        simp [hne]
  simpa using hrev cs.reverse

/-- Synthetic division by `X - c` on a highest-degree-first list. -/
@[expose] def divByLinearGo (c : ℤ) : List ℤ → ℤ → List ℤ → Option (List ℤ)
  | [], carry, acc => if carry = 0 then some acc else none
  | [a], carry, acc => if a + c * carry = 0 then some acc else none
  | a :: b :: rest, carry, acc =>
    let val := a + c * carry
    divByLinearGo c (b :: rest) val (val :: acc)

/-- Candidate quotient of `cs` by `X - c`, or `none` if the remainder is nonzero. Its
correctness is not proved; `stripFactorFuel` multiplies back to check each quotient. -/
@[expose] def divByLinearList (cs : List ℤ) (c : ℤ) : Option (List ℤ) :=
  divByLinearGo c cs.reverse 0 []

/-- Synthetic division by `X ^ 2 - 4 * X + 2` on a highest-degree-first list. -/
@[expose] def divByQuad8Go : List ℤ → ℤ → ℤ → List ℤ → Option (List ℤ)
  | [], c1, c2, acc => if c1 = 0 && c2 = 0 then some acc else none
  | [a], c1, c2, acc => if a + 4 * c1 - 2 * c2 = 0 && c1 = 0 then some acc else none
  | [a, b], c1, c2, acc => if a + 4 * c1 - 2 * c2 = 0 && b - 2 * c1 = 0 then some acc else none
  | a :: b :: c :: rest, c1, c2, acc =>
    let q := a + 4 * c1 - 2 * c2
    divByQuad8Go (b :: c :: rest) q c1 (q :: acc)

/-- Candidate quotient of `cs` by `X ^ 2 - 4 * X + 2` (checked by `stripFactorFuel`). -/
@[expose] def divByQuad8List (cs : List ℤ) : Option (List ℤ) :=
  divByQuad8Go cs.reverse 0 0 []

/-- Multiply two `List ℤ` polynomials. -/
@[expose] def polyMulList : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: as, bs => polyAddList (bs.map (a * ·)) (0 :: polyMulList as bs)

lemma listToPoly_map_mul (a : ℤ) (bs : List ℤ) :
    listToPoly (bs.map (a * ·)) = Polynomial.C a * listToPoly bs := by
  induction bs with
  | nil => simp [listToPoly]
  | cons b bs ih =>
    simp only [List.map_cons, listToPoly, ih, map_mul]
    ring

lemma listToPoly_polyMulList (as bs : List ℤ) :
    listToPoly (polyMulList as bs) = listToPoly as * listToPoly bs := by
  induction as with
  | nil => simp [polyMulList, listToPoly]
  | cons a as ih =>
    simp only [polyMulList, listToPoly_polyAddList, listToPoly_map_mul, listToPoly, map_zero,
      zero_add, ih]
    ring

/-- Divide `cs` by `f` up to `fuel` times, using the candidate division `divFn` and checking
each quotient by multiplying back. Returns `(r, s)` with `cs = r * s` and `r` a power of `f`. -/
@[expose] def stripFactorFuel (fuel : ℕ) (cs : List ℤ) (f : List ℤ)
    (divFn : List ℤ → Option (List ℤ)) : List ℤ × List ℤ :=
  match fuel with
  | 0 => ([1], cs)
  | n + 1 =>
    match divFn cs with
    | some q =>
      let q' := polyTrimList q
      if polyTrimList (polyMulList f q') == polyTrimList cs then
        let (r, s) := stripFactorFuel n q' f divFn
        (polyTrimList (polyMulList f r), s)
      else ([1], cs)
    | none => ([1], cs)

/-- The output `(r, s)` of `stripFactorFuel` satisfies `cs = r * s`, for any `divFn`. -/
lemma stripFactorFuel_spec (fuel : ℕ) (cs f : List ℤ) (divFn : List ℤ → Option (List ℤ)) :
    let (r, s) := stripFactorFuel fuel cs f divFn
    listToPoly cs = listToPoly r * listToPoly s := by
  induction fuel generalizing cs with
  | zero =>
    simp [stripFactorFuel, listToPoly]
  | succ n ih =>
    simp only [stripFactorFuel]
    cases hdiv : divFn cs with
    | none =>
      simp [listToPoly]
    | some q =>
      simp only
      split_ifs with hcheck
      · have heq := beq_iff_eq.mp hcheck
        have hmul : listToPoly (polyMulList f (polyTrimList q)) = listToPoly cs := by
          rw [← listToPoly_polyTrimList, heq, listToPoly_polyTrimList]
        have hih := ih (polyTrimList q)
        cases hrec : stripFactorFuel n (polyTrimList q) f divFn with
        | mk r s =>
          rw [hrec] at hih
          simp only [listToPoly_polyTrimList, listToPoly_polyMulList] at hmul hih ⊢
          rw [← hmul, hih, mul_assoc]
      · simp [listToPoly]

/-- Evaluate a `List ℤ` polynomial at an integer `c : ℤ`. -/
@[expose] def evalListInt (cs : List ℤ) (c : ℤ) : ℤ :=
  cs.foldr (fun a acc => a + c * acc) 0

lemma evalListInt_eq (cs : List ℤ) (c : ℤ) :
    evalListInt cs c = (listToPoly cs).eval c := by
  unfold evalListInt
  induction cs with
  | nil => simp [listToPoly]
  | cons a as ih =>
    simp only [List.foldr_cons, eval_listToPoly_cons, ih]

/-- The remainder `r₀ + r₁ * X` of `cs` modulo `X ^ 2 - 4 * X + 2`, as the pair `(r₀, r₁)`. -/
@[expose] def remQuad8List (cs : List ℤ) : ℤ × ℤ :=
  cs.foldr (fun a (r0, r1) => (a - 2 * r1, r0 + 4 * r1)) (0, 0)

lemma remQuad8List_spec (cs : List ℤ) {z : ℂ} (hz : z ^ 2 - 4 * z + 2 = 0) :
    Polynomial.aeval z (listToPoly cs) =
      ((remQuad8List cs).fst : ℂ) + ((remQuad8List cs).snd : ℂ) * z := by
  induction cs with
  | nil => simp [remQuad8List, listToPoly]
  | cons a as ih =>
    have hstep : remQuad8List (a :: as) =
        (a - 2 * (remQuad8List as).snd, (remQuad8List as).fst + 4 * (remQuad8List as).snd) := by
      simp [remQuad8List]
    rw [hstep, listToPoly, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, eq_intCast, ih]
    push_cast
    linear_combination ((remQuad8List as).snd : ℂ) * hz

/-- Formal derivative of a `List ℤ` polynomial. -/
@[expose] def derivList (cs : List ℤ) : List ℤ :=
  match cs with
  | [] => []
  | _ :: rest => rest.zipIdx.map (fun (c, i) => ((i + 1 : ℕ) : ℤ) * c)

private lemma listToPoly_derivList_aux (cs : List ℤ) (k : ℕ) :
    listToPoly (cs.zipIdx.map (fun (c, i) => ((i + k : ℕ) : ℤ) * c)) =
      Polynomial.C (k : ℤ) * listToPoly cs + Polynomial.X * (listToPoly cs).derivative := by
  have hgen : ∀ (l : List ℤ) (n k : ℕ),
      listToPoly ((l.zipIdx n).map (fun (c, i) => ((i + k : ℕ) : ℤ) * c)) =
        Polynomial.C ((n + k : ℕ) : ℤ) * listToPoly l +
          Polynomial.X * (listToPoly l).derivative := by
    intro l
    induction l with
    | nil => intros; simp [listToPoly]
    | cons a as ih =>
      intro n k
      rw [List.zipIdx_cons, List.map_cons, listToPoly, ih (n + 1) k]
      simp only [listToPoly, Polynomial.derivative_C, zero_add,
        Polynomial.derivative_mul, Polynomial.derivative_X, one_mul, Nat.cast_add, Nat.cast_one,
        map_add, map_one, map_mul]
      ring
  simpa using hgen cs 0 k

lemma listToPoly_derivList (cs : List ℤ) :
    listToPoly (derivList cs) = (listToPoly cs).derivative := by
  cases cs with
  | nil => simp [derivList, listToPoly]
  | cons a rest =>
    simp only [derivList, listToPoly, Polynomial.derivative_add, Polynomial.derivative_C,
      zero_add, Polynomial.derivative_mul, Polynomial.derivative_X, one_mul]
    simpa [one_mul] using listToPoly_derivList_aux rest 1

/-- A list with last entry `1` gives a monic polynomial of degree `cs.length - 1`. -/
lemma listToPoly_monic_of_getLast_eq_one {cs : List ℤ} (hne : cs ≠ [])
    (hlast : cs.getLast hne = 1) :
    (listToPoly cs).Monic ∧ (listToPoly cs).natDegree = cs.length - 1 := by
  induction cs with
  | nil => exact absurd rfl hne
  | cons a as ih =>
    cases as with
    | nil =>
      simp only [List.getLast_singleton] at hlast
      subst hlast
      simp [listToPoly]
    | cons b bs =>
      have hne' : b :: bs ≠ [] := List.cons_ne_nil _ _
      have hlast' : (b :: bs).getLast hne' = 1 := by simpa using hlast
      obtain ⟨hmon', hdeg'⟩ := ih hne' hlast'
      have hXmul : (Polynomial.X * listToPoly (b :: bs)).Monic :=
        Polynomial.monic_X.mul hmon'
      have hXdeg : (Polynomial.X * listToPoly (b :: bs)).natDegree = (b :: bs).length := by
        rw [Polynomial.natDegree_X_mul hmon'.ne_zero, hdeg']
        simp
      have hCdeg : (Polynomial.C a).natDegree <
          (Polynomial.X * listToPoly (b :: bs)).natDegree := by
        rw [Polynomial.natDegree_C, hXdeg]
        simp
      have hmon : (Polynomial.C a + Polynomial.X * listToPoly (b :: bs)).Monic := by
        rw [add_comm]
        exact hXmul.add_of_left (Polynomial.degree_lt_degree hCdeg)
      have hdeg : (Polynomial.C a + Polynomial.X * listToPoly (b :: bs)).natDegree =
          (a :: b :: bs).length - 1 := by
        rw [add_comm, Polynomial.natDegree_add_eq_left_of_natDegree_lt hCdeg, hXdeg]
        simp
      exact ⟨hmon, hdeg⟩

/-! ### The Hensel checker for the polynomials `Q_m` -/

/-- Checks, for the polynomial `S` with coefficient list `s` and a number `p`, that `S` is monic
of positive degree `d`, does not vanish at `0, 1, 2, 3, 4` or at the roots of `y ^ 2 - 4 * y + 2`,
and that modulo `p` it has at least one root, fewer than `d` roots, and no multiple root. -/
@[expose] def checkHenselS (s : List ℤ) (p : ℕ) : Bool :=
  let s' := polyTrimList s
  let d := s'.length - 1
  let sd := derivList s'
  let roots := (List.range p).filter (fun c => evalListMod s' c p == 0)
  (1 ≤ d) &&
  (s'.getLast? == some 1) &&
  (evalListInt s' 0 != 0) &&
  (evalListInt s' 1 != 0) &&
  (evalListInt s' 2 != 0) &&
  (evalListInt s' 3 != 0) &&
  (evalListInt s' 4 != 0) &&
  (remQuad8List s' != (0, 0)) &&
  (0 < roots.length) &&
  (roots.length < d) &&
  (roots.all fun c => evalListMod sd c p != 0)

/-- Strip the six factors `y`, `y - 1`, `y - 2`, `y - 3`, `y - 4`, `y ^ 2 - 4 * y + 2` from `qs`,
each up to multiplicity `5`, returning `(r, s)` with `qs = r * s`. Whether any of these factors
remains in `s` is checked separately by `checkHenselS`. -/
@[expose] def stripCyc6 (qs : List ℤ) : List ℤ × List ℤ :=
  let fuel := 5
  let (r0, s0) := stripFactorFuel fuel qs [0, 1] (divByLinearList · 0)
  let (r1, s1) := stripFactorFuel fuel s0 [-1, 1] (divByLinearList · 1)
  let (r2, s2) := stripFactorFuel fuel s1 [-2, 1] (divByLinearList · 2)
  let (r3, s3) := stripFactorFuel fuel s2 [-3, 1] (divByLinearList · 3)
  let (r4, s4) := stripFactorFuel fuel s3 [-4, 1] (divByLinearList · 4)
  let (r8, s8) := stripFactorFuel fuel s4 [2, -4, 1] divByQuad8List
  let r := polyTrimList (polyMulList r0 (polyMulList r1 (polyMulList r2
    (polyMulList r3 (polyMulList r4 r8)))))
  (r, polyTrimList s8)

/-- The output `(r, s)` of `stripCyc6` satisfies `qs = r * s`. -/
lemma stripCyc6_spec (qs : List ℤ) :
    let (r, s) := stripCyc6 qs
    listToPoly qs = listToPoly r * listToPoly s := by
  unfold stripCyc6
  set fuel := 5
  have h0 := stripFactorFuel_spec fuel qs [0, 1] (divByLinearList · 0)
  set p0 := stripFactorFuel fuel qs [0, 1] (divByLinearList · 0)
  have h1 := stripFactorFuel_spec fuel p0.snd [-1, 1] (divByLinearList · 1)
  set p1 := stripFactorFuel fuel p0.snd [-1, 1] (divByLinearList · 1)
  have h2 := stripFactorFuel_spec fuel p1.snd [-2, 1] (divByLinearList · 2)
  set p2 := stripFactorFuel fuel p1.snd [-2, 1] (divByLinearList · 2)
  have h3 := stripFactorFuel_spec fuel p2.snd [-3, 1] (divByLinearList · 3)
  set p3 := stripFactorFuel fuel p2.snd [-3, 1] (divByLinearList · 3)
  have h4 := stripFactorFuel_spec fuel p3.snd [-4, 1] (divByLinearList · 4)
  set p4 := stripFactorFuel fuel p3.snd [-4, 1] (divByLinearList · 4)
  have h8 := stripFactorFuel_spec fuel p4.snd [2, -4, 1] divByQuad8List
  set p8 := stripFactorFuel fuel p4.snd [2, -4, 1] divByQuad8List
  dsimp only at h0 h1 h2 h3 h4 h8 ⊢
  simp only [listToPoly_polyTrimList, listToPoly_polyMulList]
  rw [h0, h1, h2, h3, h4, h8]
  ring

/-- One step of the recurrence `Q_{m+4}(y) = (y - 2) * Q_{m+2}(y) - Q_m(y)`, where `y = x ^ 2`. -/
@[expose] def qStep (prev curr : List ℤ) : List ℤ :=
  polySubList (polyAddList (0 :: curr) (curr.map (-2 * ·))) prev

lemma listToPoly_qStep (prev curr : List ℤ) :
    listToPoly (qStep prev curr) =
      (Polynomial.X - Polynomial.C 2) * listToPoly curr - listToPoly prev := by
  simp only [qStep, listToPoly_polySubList, listToPoly_polyAddList, listToPoly_map_mul, listToPoly,
    map_zero, zero_add, map_neg]
  ring

/-- Advance `(Q_m, Q_{m+2})` by `k` steps of `+2` in `m`. -/
@[expose] def qAdvance : ℕ → List ℤ → List ℤ → List ℤ × List ℤ
  | 0, prev, curr => (prev, curr)
  | k + 1, prev, curr => qAdvance k curr (qStep prev curr)

/-- Run `checkHenselS` at `p` on the factor of `Q_m` left after `stripCyc6`. -/
@[expose] def checkHenselQStep (qs : List ℤ) (p : ℕ) : Bool :=
  checkHenselS (stripCyc6 qs).snd p

/-- Worker for `checkHenselQBatch`: with `(prev, curr)` representing `(Q_{m₀+2k}, Q_{m₀+2k+2})`,
advance `k` to each `target` in turn with `qStep` and run `checkHenselQStep` there. The targets
must be nondecreasing; the first argument bounds the number of steps. -/
@[expose] def checkHenselQGo : ℕ → ℕ → List ℤ → List ℤ → List (ℕ × ℕ) → Bool
  | _, _, _, _, [] => true
  | 0, _, _, _, _ :: _ => false
  | steps + 1, k, prev, curr, (target, p) :: rest =>
    if k == target then
      checkHenselQStep prev p && checkHenselQGo steps k prev curr rest
    else if k < target then
      checkHenselQGo steps (k + 1) curr (qStep prev curr) ((target, p) :: rest)
    else false

/-- Given `q0`, `q2` representing `Q_{m₀}`, `Q_{m₀+2}`, check `checkHenselQStep` on `Q_{m₀+2k}` at
`p` for every pair `(k, p)` in `certs`. The indices `k` must be nondecreasing and at least `k0`. -/
@[expose] def checkHenselQBatch (q0 q2 : List ℤ) (k0 : ℕ) (certs : List (ℕ × ℕ)) : Bool :=
  let (prev, curr) := qAdvance k0 q0 q2
  checkHenselQGo (certs.length + 30) k0 prev curr certs

/-- The two-step recurrence `P_{m+4} = (X ^ 2 - 2) * P_{m+2} - P_m` for `extendCharpoly`. -/
lemma extendCharpoly_recurrence_two {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (v : V) (m : ℕ) :
    extendCharpoly Γ v (m + 4) =
      (Polynomial.X ^ 2 - 2) * extendCharpoly Γ v (m + 2) - extendCharpoly Γ v m := by
  have h1 := extendCharpoly_recurrence Γ v (m + 2)
  have h2 := extendCharpoly_recurrence Γ v (m + 1)
  have h3 := extendCharpoly_recurrence Γ v m
  linear_combination h1 + Polynomial.X * h2 + h3

/-- If `q0`, `q2` represent `Q_{m₀}`, `Q_{m₀+2}`, then `qAdvance k q0 q2` represents the pair
`(Q_{m₀+2k}, Q_{m₀+2k+2})`. -/
lemma qAdvance_sound {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (v : V) (m0 : ℕ) (q0 q2 : List ℤ)
    (hq0 : extendCharpoly Γ v m0 =
      Polynomial.X ^ ((Fintype.card V + m0) % 2) * (listToPoly q0).comp (Polynomial.X ^ 2))
    (hq2 : extendCharpoly Γ v (m0 + 2) =
      Polynomial.X ^ ((Fintype.card V + (m0 + 2)) % 2) * (listToPoly q2).comp (Polynomial.X ^ 2))
    (k : ℕ) :
    let (prev, curr) := qAdvance k q0 q2
    extendCharpoly Γ v (m0 + 2 * k) =
      Polynomial.X ^ ((Fintype.card V + (m0 + 2 * k)) % 2) *
        (listToPoly prev).comp (Polynomial.X ^ 2) ∧
    extendCharpoly Γ v (m0 + 2 * k + 2) =
      Polynomial.X ^ ((Fintype.card V + (m0 + 2 * k + 2)) % 2) *
        (listToPoly curr).comp (Polynomial.X ^ 2) := by
  induction k generalizing m0 q0 q2 with
  | zero =>
    simpa [qAdvance] using ⟨hq0, hq2⟩
  | succ k ih =>
    have hstep : extendCharpoly Γ v (m0 + 2 + 2) =
        Polynomial.X ^ ((Fintype.card V + (m0 + 2 + 2)) % 2) *
          (listToPoly (qStep q0 q2)).comp (Polynomial.X ^ 2) := by
      have hpar1 : (Fintype.card V + (m0 + 2)) % 2 = (Fintype.card V + m0) % 2 := by omega
      have hpar2 : (Fintype.card V + (m0 + 2 + 2)) % 2 = (Fintype.card V + m0) % 2 := by omega
      rw [hpar2, listToPoly_qStep, Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.sub_comp,
        Polynomial.X_comp, Polynomial.C_comp, show m0 + 2 + 2 = m0 + 4 by omega,
        extendCharpoly_recurrence_two, hq2, hq0, hpar1]
      have h2 : (Polynomial.C (2 : ℤ)) = 2 := rfl
      rw [h2]
      ring
    have hrec := ih (m0 + 2) q2 (qStep q0 q2) hq2 hstep
    have heq1 : m0 + 2 * (k + 1) = m0 + 2 + 2 * k := by omega
    have heq2 : m0 + 2 * (k + 1) + 2 = m0 + 2 + 2 * k + 2 := by omega
    simpa [qAdvance, heq1, heq2] using hrec

private lemma evalListMod_lt (cs : List ℤ) (c p : ℕ) (hp : 0 < p) :
    evalListMod cs c p < p := by
  unfold evalListMod
  have hp0 : p ≠ 0 := by omega
  simp only [hp0, ↓reduceIte]
  cases cs with
  | nil => simpa using hp
  | cons a as => simp [Nat.mod_lt _ hp]

/-- No root of `y^2 - 4y + 2 = 0` is rational, so `r0 + r1 * y = 0` (`r0, r1 ∈ ℤ`) forces
`r0 = 0 ∧ r1 = 0`. -/
private lemma quad8_int_linear_eq_zero {r0 r1 : ℤ} {y : ℂ}
    (hq8 : y ^ 2 - 4 * y + 2 = 0) (hlin : (r0 : ℂ) + (r1 : ℂ) * y = 0) :
    r0 = 0 ∧ r1 = 0 := by
  have hr1_0 : r1 = 0 := by
    by_contra hr1
    set a : ℤ := -r0
    set b : ℤ := r1
    have hb0 : (b : ℂ) ≠ 0 := by exact_mod_cast hr1
    have hy_rat : y = (a : ℂ) / (b : ℂ) := by
      field_simp [hb0]
      have ha : (a : ℂ) = -(r0 : ℂ) := by simp [a]
      rw [ha]
      linear_combination hlin
    have hq8' : (a : ℂ) ^ 2 - 4 * (a : ℂ) * (b : ℂ) + 2 * (b : ℂ) ^ 2 = 0 := by
      have h := congrArg (· * (b : ℂ) ^ 2) hq8
      rw [hy_rat] at h
      field_simp [hb0] at h
      linear_combination h
    have hint_eq : (a - 2 * b) ^ 2 = 2 * b ^ 2 := by
      have hC0 : ((a ^ 2 - 4 * a * b + 2 * b ^ 2 : ℤ) : ℂ) = 0 := by push_cast; exact hq8'
      have hZ : a ^ 2 - 4 * a * b + 2 * b ^ 2 = 0 := by exact_mod_cast hC0
      linarith
    have hsqrt2 : (↑((a - 2 * b).natAbs) : ℤ) ^ 2 = 2 * (↑(b.natAbs) : ℤ) ^ 2 := by
      simp [sq_abs, hint_eq]
    have hnat : (a - 2 * b).natAbs ^ 2 = 2 * b.natAbs ^ 2 := by exact_mod_cast hsqrt2
    have hb_pos : 0 < b.natAbs := Int.natAbs_pos.mpr hr1
    have hsq_real : (((a - 2 * b).natAbs : ℝ) / (b.natAbs : ℝ)) ^ 2 = 2 := by
      rw [div_pow]
      have hneR : (b.natAbs : ℝ) ^ 2 ≠ 0 := by positivity
      rw [div_eq_iff hneR]
      exact_mod_cast hnat
    have hsqrt_eq : Real.sqrt 2 = ((((a - 2 * b).natAbs : ℚ) / (b.natAbs : ℚ) : ℚ) : ℝ) := by
      have hnn : 0 ≤ ((a - 2 * b).natAbs : ℝ) / (b.natAbs : ℝ) := by positivity
      have h1 := (Real.sqrt_eq_iff_eq_sq (by positivity) hnn).mpr hsq_real.symm
      simpa using h1
    exact irrational_sqrt_two ⟨((a - 2 * b).natAbs : ℚ) / (b.natAbs : ℚ), hsqrt_eq.symm⟩
  have hr0_0 : r0 = 0 := by
    rw [hr1_0] at hlin
    simp only [Int.cast_zero, zero_mul, add_zero] at hlin
    exact_mod_cast hlin
  exact ⟨hr0_0, hr1_0⟩

private lemma extendCharpoly_eq_charpoly_adjMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (v : V) (m : ℕ) :
    extendCharpoly Γ v m = ((extendGraph Γ v m).adjMatrix ℤ).charpoly := by
  apply Polynomial.map_injective (Int.castRingHom ℝ) Int.cast_injective
  rw [extendCharpoly_map_real, ← Matrix.charpoly_map]
  congr 1; ext a b; simp [SimpleGraph.adjMatrix_apply]

private lemma intCast_eval_eq_map_eval {R : Type*} [CommRing R] (f : ℤ[X]) (c : ℤ) :
    ((f.eval c : ℤ) : R) = (f.map (Int.castRingHom R)).eval (c : R) := by
  refine Polynomial.induction_on' f (fun p q hp hq => ?_) (fun d a => ?_)
  · rw [Polynomial.eval_add, Polynomial.map_add, Polynomial.eval_add, Int.cast_add, hp, hq]
  · rw [Polynomial.eval_monomial, Polynomial.map_monomial, Polynomial.eval_monomial,
      Int.cast_mul, Int.cast_pow]; rfl

private lemma graphCerts_zmod_roots_of_filter (s' : List ℤ) {p : ℕ} [hp : Fact p.Prime]
    (hSdeg_eq : (listToPoly s').natDegree = s'.length - 1)
    (hne_r : 0 < ((List.range p).filter (fun c => evalListMod s' c p == 0)).length)
    (hlt_r : ((List.range p).filter (fun c => evalListMod s' c p == 0)).length < s'.length - 1)
    (hsimp_r : ∀ c ∈ (List.range p).filter (fun c => evalListMod s' c p == 0),
      evalListMod (derivList s') c p ≠ 0) :
    let S : ℤ[X] := listToPoly s'
    (∃ c : ZMod p, (S.map (Int.castRingHom (ZMod p))).eval c = 0) ∧
    (∀ c : ZMod p, (S.map (Int.castRingHom (ZMod p))).eval c = 0 →
      (S.derivative.map (Int.castRingHom (ZMod p))).eval c ≠ 0) ∧
    (Finset.univ.filter (fun c : ZMod p =>
      (S.map (Int.castRingHom (ZMod p))).eval c = 0)).card < S.natDegree := by
  set S : ℤ[X] := listToPoly s'
  have hp0 : p ≠ 0 := hp.out.ne_zero
  have hZMod_eval : ∀ c : ℕ, (S.map (Int.castRingHom (ZMod p))).eval (c : ZMod p) = 0 ↔
      evalListMod s' c p = 0 := fun c => by
    have hcast : ((evalListMod s' c p : ℕ) : ZMod p) =
        (S.map (Int.castRingHom (ZMod p))).eval (c : ZMod p) := by
      have heq := (ZMod.intCast_eq_intCast_iff _ _ p).mpr (evalListMod_modEq s' c p hp0)
      rw [Int.cast_natCast] at heq
      rw [heq, intCast_eval_eq_map_eval (R := ZMod p) S (c : ℤ), Int.cast_natCast]
    exact ⟨fun h0 => by
      rw [← hcast] at h0
      exact Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff _ p).mp h0)
        (evalListMod_lt s' c p hp.out.pos),
      fun h0 => by rw [← hcast, h0, Nat.cast_zero]⟩
  have hZMod_deriv : ∀ c : ℕ,
      (S.derivative.map (Int.castRingHom (ZMod p))).eval (c : ZMod p) ≠ 0 ↔
      evalListMod (derivList s') c p ≠ 0 := fun c => by
    have hmod := evalListMod_modEq (derivList s') c p hp0
    rw [listToPoly_derivList] at hmod
    have hcast : ((evalListMod (derivList s') c p : ℕ) : ZMod p) =
        (S.derivative.map (Int.castRingHom (ZMod p))).eval (c : ZMod p) := by
      have heq := (ZMod.intCast_eq_intCast_iff _ _ p).mpr hmod
      rw [Int.cast_natCast] at heq
      rw [heq, intCast_eval_eq_map_eval (R := ZMod p) S.derivative (c : ℤ), Int.cast_natCast]
    exact ⟨fun hne h0 => hne (by rw [← hcast, h0, Nat.cast_zero]), fun hne h0 => by
      apply hne; rw [← hcast] at h0
      exact Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff _ p).mp h0)
        (evalListMod_lt (derivList s') c p hp.out.pos)⟩
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨c, hc⟩ := List.exists_mem_of_length_pos hne_r
    rw [List.mem_filter] at hc
    exact ⟨(c : ZMod p), (hZMod_eval c).mpr (beq_iff_eq.mp hc.right)⟩
  · intro c hc
    have hc_eq : (c.val : ZMod p) = c := ZMod.natCast_zmod_val c
    rw [← hc_eq] at hc ⊢
    have hmem : c.val ∈ (List.range p).filter (fun k => evalListMod s' k p == 0) := by
      rw [List.mem_filter, List.mem_range, beq_iff_eq]
      exact ⟨ZMod.val_lt c, (hZMod_eval c.val).mp hc⟩
    exact (hZMod_deriv c.val).mpr (hsimp_r c.val hmem)
  · rw [hSdeg_eq]
    have hcard_eq : (Finset.univ.filter (fun c : ZMod p =>
        (S.map (Int.castRingHom (ZMod p))).eval c = 0)).card =
        ((List.range p).filter (fun k => evalListMod s' k p == 0)).length := by
      rw [← List.toFinset_card_of_nodup (List.Nodup.filter _ List.nodup_range)]
      refine Finset.card_bij (fun c _ => c.val) ?_ (fun a _ b _ hab => ZMod.val_injective p hab) ?_
      · intro c hc
        rw [Finset.mem_filter] at hc
        rw [List.mem_toFinset, List.mem_filter, List.mem_range, beq_iff_eq]
        exact ⟨ZMod.val_lt c,
          (hZMod_eval c.val).mp (by simpa [ZMod.natCast_zmod_val] using hc.right)⟩
      · intro k hk
        rw [List.mem_toFinset, List.mem_filter, List.mem_range, beq_iff_eq] at hk
        refine ⟨(k : ZMod p), ?_, ZMod.val_natCast_of_lt hk.left⟩
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, (hZMod_eval k).mpr hk.right⟩
    rw [hcard_eq]; exact hlt_r

/-- Soundness of `checkHenselQStep`. Let `Γ` be a finite connected bipartite graph with
`ρ(Γ \ {v}) ≤ 2`, let `qs` represent `Q_m` (so `P_m = X ^ ((|V| + m) % 2) * Q_m(X ^ 2)`), and
suppose every root `z` of `P_m` with `z ^ 2 = 2 + ζ + ζ⁻¹`, `ζ` a root of unity, has
`z ^ 2 ∈ {0, 1, 2, 3, 4}` or `z ^ 2 = 2 ± √2`. If `checkHenselQStep qs p = true` for a prime `p`,
then the spectral radius `ρ` of `extendGraph Γ v m` is a simple root of `P_m`, `ρ ^ 2` is not a
cyclotomic integer, and `ℚ(ρ ^ 2)/ℚ` is not abelian. -/
theorem checkHenselQStep_sound {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (hconn : Γ.Connected) (hbip : Γ.IsBipartite)
    (v : V) (hdel : (Γ.induce {u : V | u ≠ v}).adjSpectralRadius ≤ 2)
    (m : ℕ) (qs : List ℤ)
    (hqs : extendCharpoly Γ v m =
      Polynomial.X ^ ((Fintype.card V + m) % 2) * (listToPoly qs).comp (Polynomial.X ^ 2))
    (hcyc_ord : ∀ (z : ℂ), Polynomial.aeval z (extendCharpoly Γ v m) = 0 →
      (∃ ζ : ℂ, IsRootOfUnity ζ ∧ z ^ 2 = 2 + ζ + ζ⁻¹) →
      z ^ 2 = 0 ∨ z ^ 2 = 1 ∨ z ^ 2 = 2 ∨ z ^ 2 = 3 ∨ z ^ 2 = 4 ∨
        (z ^ 2) ^ 2 - 4 * (z ^ 2) + 2 = 0)
    {p : ℕ} [hp : Fact p.Prime]
    (hcheck : checkHenselQStep qs p = true) :
    (((extendCharpoly Γ v m).map (Int.castRingHom ℂ)).rootMultiplicity
      ((extendGraph Γ v m).adjSpectralRadius : ℂ) = 1) ∧
    ¬ IsCyclotomicInt (((extendGraph Γ v m).adjSpectralRadius : ℂ) ^ 2) ∧
    ¬ IsAbelianGalois ℚ
      (IntermediateField.adjoin ℚ
        ({(((extendGraph Γ v m).adjSpectralRadius : ℂ) ^ 2)} : Set ℂ)) := by
  unfold checkHenselQStep at hcheck
  have hcard : Fintype.card (V ⊕ Fin m) = Fintype.card V + m := by simp
  have hstrip := stripCyc6_spec qs
  cases hcs : stripCyc6 qs with
  | mk r s =>
    rw [hcs] at hcheck hstrip
    dsimp only at hcheck hstrip
    simp only [checkHenselS, Bool.and_eq_true, bne_iff_ne, beq_iff_eq, decide_eq_true_eq,
      List.all_eq_true] at hcheck
    rcases hcheck with
      ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hd1, hlast⟩, h0⟩, h1⟩, h2⟩, h3⟩, h4⟩, h8⟩, hne_r⟩, hlt_r⟩, hsimp_r⟩
    set s' := polyTrimList s
    have hs'_ne : s' ≠ [] := fun hnil => by simp [hnil] at hd1
    have hs'_last : s'.getLast hs'_ne = 1 := by
      rw [List.getLast?_eq_some_getLast hs'_ne] at hlast
      exact Option.some.inj hlast
    obtain ⟨hSmon, hSdeg_eq⟩ := listToPoly_monic_of_getLast_eq_one hs'_ne hs'_last
    set S : ℤ[X] := listToPoly s'
    set Q : ℤ[X] := listToPoly qs
    set R : ℤ[X] := listToPoly r
    have hPQ : ((extendGraph Γ v m).adjMatrix ℤ).charpoly =
        Polynomial.X ^ (Fintype.card (V ⊕ Fin m) % 2) * Q.comp (Polynomial.X ^ 2) := by
      rw [← extendCharpoly_eq_charpoly_adjMatrix, hcard]; exact hqs
    have hQRS : Q = R * S := by
      simpa [Q, R, S, s', listToPoly_polyTrimList] using hstrip
    have hSnocyc : ∀ y : ℂ, Polynomial.aeval y S = 0 →
        ¬ ∃ ζ : ℂ, IsRootOfUnity ζ ∧ y = 2 + ζ + ζ⁻¹ := by
      intro y hy ⟨ζ, hζ, hy_eq⟩
      obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq y (show 0 < 2 by omega)
      have hx_root : Polynomial.aeval x (extendCharpoly Γ v m) = 0 := by
        rw [extendCharpoly_eq_charpoly_adjMatrix, hPQ, map_mul, Polynomial.aeval_comp]
        simp only [map_pow, Polynomial.aeval_X, hx, hQRS, map_mul, hy, mul_zero]
      have hcases := hcyc_ord x hx_root ⟨ζ, hζ, by rw [hx]; exact hy_eq⟩
      rw [hx] at hcases
      have heval_int : ∀ c : ℤ, y = (c : ℂ) → evalListInt s' c = 0 := fun c hc => by
        rw [evalListInt_eq]
        have h0c : ((S.eval c : ℤ) : ℂ) = 0 := by
          rw [intCast_eval_eq_map_eval (R := ℂ) S c, Polynomial.eval_map]; rwa [hc] at hy
        exact_mod_cast h0c
      rcases hcases with rfl | rfl | rfl | rfl | rfl | hq8
      · exact h0 (heval_int 0 (by simp))
      · exact h1 (heval_int 1 (by simp))
      · exact h2 (heval_int 2 (by simp))
      · exact h3 (heval_int 3 (by simp))
      · exact h4 (heval_int 4 (by simp))
      · have hrem := remQuad8List_spec s' hq8
        -- `S` is `listToPoly s'` by `set`.
        change Polynomial.aeval y S = _ at hrem
        rw [hy] at hrem
        obtain ⟨hr0, hr1⟩ := quad8_int_linear_eq_zero hq8 hrem.symm
        exact h8 (Prod.ext hr0 hr1)
    have hconn_ext : (extendGraph Γ v m).Connected := connected_extendGraph hconn v m
    have hbip_ext : (extendGraph Γ v m).IsBipartite := extendGraph_isBipartite Γ hbip v m
    have hdel_ext := extendGraph_induce_ne_spectralRadius_le_two Γ v hdel m
    obtain ⟨-, hS_ρ, hirr_Q, hmult1⟩ :=
      bipartite_salem_factor_properties (extendGraph Γ v m) hconn_ext hbip_ext (Sum.inl v)
        hdel_ext hPQ hQRS hSmon (by omega) hSnocyc
    obtain ⟨hex_zmod, hsimp_zmod, hcard_zmod⟩ :=
      graphCerts_zmod_roots_of_filter s' hSdeg_eq hne_r hlt_r hsimp_r
    obtain ⟨hnc, hna⟩ := hensel_not_isCyclotomicInt_of_zmod_roots hSmon hirr_Q hex_zmod
      hsimp_zmod hcard_zmod hS_ρ
    rw [extendCharpoly_eq_charpoly_adjMatrix]
    exact ⟨hmult1, hnc, hna⟩

/-- Soundness of `checkHenselQBatch`: if `checkHenselQBatch q0 q2 k0 certs = true`, then for
every `(k, p) ∈ certs` there is a list `qk` representing `Q_{m₀ + 2 * k}` with
`checkHenselQStep qk p = true`. -/
theorem checkHenselQBatch_sound {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (v : V) (m0 : ℕ) (q0 q2 : List ℤ)
    (hq0 : extendCharpoly Γ v m0 =
      Polynomial.X ^ ((Fintype.card V + m0) % 2) * (listToPoly q0).comp (Polynomial.X ^ 2))
    (hq2 : extendCharpoly Γ v (m0 + 2) =
      Polynomial.X ^ ((Fintype.card V + (m0 + 2)) % 2) * (listToPoly q2).comp (Polynomial.X ^ 2))
    (k0 : ℕ) (certs : List (ℕ × ℕ))
    (hbatch : checkHenselQBatch q0 q2 k0 certs = true) :
    ∀ kp ∈ certs, ∃ qk : List ℤ,
      extendCharpoly Γ v (m0 + 2 * kp.fst) =
        Polynomial.X ^ ((Fintype.card V + (m0 + 2 * kp.fst)) % 2) *
          (listToPoly qk).comp (Polynomial.X ^ 2) ∧
      checkHenselQStep qk kp.snd = true := by
  have hgo : ∀ (steps k : ℕ) (prev curr : List ℤ) (rem : List (ℕ × ℕ)),
      extendCharpoly Γ v (m0 + 2 * k) =
        Polynomial.X ^ ((Fintype.card V + (m0 + 2 * k)) % 2) *
          (listToPoly prev).comp (Polynomial.X ^ 2) →
      extendCharpoly Γ v (m0 + 2 * k + 2) =
        Polynomial.X ^ ((Fintype.card V + (m0 + 2 * k + 2)) % 2) *
          (listToPoly curr).comp (Polynomial.X ^ 2) →
      checkHenselQGo steps k prev curr rem = true →
      ∀ kp ∈ rem, ∃ qk : List ℤ,
        extendCharpoly Γ v (m0 + 2 * kp.fst) =
          Polynomial.X ^ ((Fintype.card V + (m0 + 2 * kp.fst)) % 2) *
            (listToPoly qk).comp (Polynomial.X ^ 2) ∧
        checkHenselQStep qk kp.snd = true := by
    intro steps
    induction steps with
    | zero =>
      intro k prev curr rem _ _ hgo_eq kp hkp
      cases rem with
      | nil => cases hkp
      | cons hd rest => simp [checkHenselQGo] at hgo_eq
    | succ steps ih =>
      intro k prev curr rem hprev hcurr hgo_eq kp hkp
      cases rem with
      | nil => cases hkp
      | cons hd rest =>
        rcases hd with ⟨target, p⟩
        unfold checkHenselQGo at hgo_eq
        by_cases hk : k = target
        · subst hk
          simp only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true] at hgo_eq
          rcases List.mem_cons.mp hkp with rfl | hmem_rest
          · exact ⟨prev, hprev, hgo_eq.left⟩
          · exact ih k prev curr rest hprev hcurr hgo_eq.right kp hmem_rest
        · have hne : (k == target) = false := beq_false_of_ne hk
          simp only [hne] at hgo_eq
          by_cases hlt : k < target
          · simp only [hlt, ↓reduceIte] at hgo_eq
            have hstep : extendCharpoly Γ v (m0 + 2 * (k + 1) + 2) =
                Polynomial.X ^ ((Fintype.card V + (m0 + 2 * (k + 1) + 2)) % 2) *
                  (listToPoly (qStep prev curr)).comp (Polynomial.X ^ 2) := by
              have hpar1 : (Fintype.card V + (m0 + 2 * k + 2)) % 2 =
                  (Fintype.card V + (m0 + 2 * k)) % 2 := by omega
              have hpar2 : (Fintype.card V + (m0 + 2 * (k + 1) + 2)) % 2 =
                  (Fintype.card V + (m0 + 2 * k)) % 2 := by omega
              have hm4 : m0 + 2 * (k + 1) + 2 = (m0 + 2 * k) + 4 := by omega
              rw [hpar2, listToPoly_qStep, Polynomial.sub_comp, Polynomial.mul_comp,
                Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, hm4,
                extendCharpoly_recurrence_two, hcurr, hprev, hpar1]
              have h2 : (Polynomial.C (2 : ℤ)) = 2 := rfl
              rw [h2]; ring
            have hcurr' : extendCharpoly Γ v (m0 + 2 * (k + 1)) =
                Polynomial.X ^ ((Fintype.card V + (m0 + 2 * (k + 1))) % 2) *
                  (listToPoly curr).comp (Polynomial.X ^ 2) := by
              simpa [show m0 + 2 * (k + 1) = m0 + 2 * k + 2 by omega] using hcurr
            exact ih (k + 1) curr (qStep prev curr) ((target, p) :: rest) hcurr' hstep hgo_eq kp hkp
          · simp [hlt] at hgo_eq
  unfold checkHenselQBatch at hbatch
  have hadv := qAdvance_sound Γ v m0 q0 q2 hq0 hq2 k0
  cases hpair : qAdvance k0 q0 q2 with
  | mk prev curr =>
    rw [hpair] at hbatch hadv
    exact hgo (certs.length + 30) k0 prev curr certs hadv.left hadv.right hbatch

/-! ### The large-`m` criterion for extended bipartite graphs -/

private lemma graphCerts_bipartite_charpoly_coeff_zero {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (hbip : G.IsBipartite) :
    ∀ k : ℕ, k % 2 ≠ Fintype.card W % 2 → ((G.adjMatrix ℤ).charpoly).coeff k = 0 := by
  set P : ℤ[X] := (G.adjMatrix ℤ).charpoly
  set n : ℕ := Fintype.card W
  have hsym : P.comp (-Polynomial.X) = (-1 : ℤ[X]) ^ n * P := by
    apply Polynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective
    have hPmap : P.map (Int.castRingHom ℂ) =
        ∏ i : Fin n, (Polynomial.X - Polynomial.C (G.adjEigenvalues i : ℂ)) := by
      have h1 : P.map (Int.castRingHom ℝ) = (G.adjMatrix ℝ).charpoly := by
        rw [← Matrix.charpoly_map]; congr 1; ext a b; simp [SimpleGraph.adjMatrix_apply]
      have hcomp : Int.castRingHom ℂ = Complex.ofRealHom.comp (Int.castRingHom ℝ) :=
        RingHom.ext_int _ _
      rw [hcomp, ← Polynomial.map_map, h1, SimpleGraph.charpoly_adjMatrix_real_eq_prod G,
        Polynomial.map_prod]
      exact Finset.prod_congr rfl fun i _ => by simp
    rw [Polynomial.map_comp, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_mul,
      Polynomial.map_pow, Polynomial.map_neg, Polynomial.map_one, hPmap, Polynomial.prod_comp]
    have hrev : ∏ i : Fin n, ((Polynomial.X - Polynomial.C (G.adjEigenvalues i : ℂ)).comp
        (-Polynomial.X)) =
        ∏ i : Fin n,
          ((-1 : ℂ[X]) * (Polynomial.X - Polynomial.C (G.adjEigenvalues i.rev : ℂ))) :=
      Finset.prod_congr rfl fun i _ => by
        rw [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, hbip.adjEigenvalues_rev,
          Complex.ofReal_neg, map_neg]; ring
    rw [hrev, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    exact Fintype.prod_equiv (Equiv.ofBijective Fin.rev
      ⟨Fin.rev_injective, Fin.rev_surjective⟩) _ _ (fun _ => rfl)
  have hcoeff_neg : ∀ (p : ℤ[X]) (k : ℕ),
      (p.comp (-Polynomial.X)).coeff k = (-1) ^ k * p.coeff k := fun p =>
    Polynomial.induction_on' p
      (fun _ _ ih1 ih2 k => by
        rw [Polynomial.add_comp, Polynomial.coeff_add, Polynomial.coeff_add, ih1, ih2]; ring)
      (fun d a k => by
        rw [Polynomial.monomial_comp, Polynomial.coeff_C_mul]
        have hpow : (-Polynomial.X : ℤ[X]) ^ d =
            Polynomial.C ((-1 : ℤ) ^ d) * Polynomial.X ^ d := by
          rw [neg_eq_neg_one_mul, mul_pow]; simp
        rw [hpow, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_monomial]
        by_cases hkd : k = d
        · subst hkd; simp [mul_comm]
        · simp [hkd])
  intro k hk
  have hc := congrArg (fun p : ℤ[X] => p.coeff k) hsym
  rw [hcoeff_neg P k, show ((-1 : ℤ[X]) ^ n) = Polynomial.C ((-1 : ℤ) ^ n) by simp,
    Polynomial.coeff_C_mul] at hc
  have hpow_ne : (-1 : ℤ) ^ k = -((-1 : ℤ) ^ n) := by
    rcases Nat.even_or_odd n with ⟨a, ha⟩ | ⟨a, ha⟩
    · obtain ⟨b, hb⟩ : Odd k := Nat.odd_iff.mpr (by omega)
      rw [ha, hb, show a + a = 2 * a by omega, pow_mul, neg_one_sq, one_pow,
        pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul]
    · obtain ⟨b, hb⟩ : Even k := Nat.even_iff.mpr (by omega)
      rw [ha, hb, show b + b = 2 * b by omega, pow_mul, neg_one_sq, one_pow,
        pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul]; ring
  rw [hpow_ne] at hc
  have h1 : (-1 : ℤ) ^ n ≠ 0 := by
    rcases neg_one_pow_eq_or ℤ n with h | h <;> rw [h] <;> norm_num
  have h2 : (-1 : ℤ) ^ n * (2 * P.coeff k) = 0 := by linarith
  have h3 : 2 * P.coeff k = 0 := (mul_eq_zero.mp h2).resolve_left h1
  omega

/-- The integer characteristic polynomial of a finite bipartite graph `G` on `W` has the form
`X ^ (|W| % 2) * Q.comp (X ^ 2)` for a monic `Q : ℤ[X]` of degree `|W| / 2`. -/
lemma exists_bipartite_charpoly_comp_sq {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (hbip : G.IsBipartite) :
    ∃ Q : ℤ[X], Q.Monic ∧ Q.natDegree = Fintype.card W / 2 ∧
      (G.adjMatrix ℤ).charpoly =
        Polynomial.X ^ (Fintype.card W % 2) * Q.comp (Polynomial.X ^ 2) := by
  set P : ℤ[X] := (G.adjMatrix ℤ).charpoly
  set n : ℕ := Fintype.card W
  have hPmon : P.Monic := Matrix.charpoly_monic _
  have hPdeg : P.natDegree = n := Matrix.charpoly_natDegree_eq_dim _
  have hcoeff_zero := graphCerts_bipartite_charpoly_coeff_zero G hbip
  let Q : ℤ[X] := ∑ j ∈ Finset.range (n / 2 + 1),
    Polynomial.C (P.coeff (n % 2 + 2 * j)) * Polynomial.X ^ j
  have hQ_coeff : ∀ j : ℕ, Q.coeff j =
      if j ≤ n / 2 then P.coeff (n % 2 + 2 * j) else 0 := fun j => by
    have hsum : Q.coeff j = ∑ x ∈ Finset.range (n / 2 + 1),
        (Polynomial.C (P.coeff (n % 2 + 2 * x)) * Polynomial.X ^ x).coeff j := by simp [Q]
    rw [hsum]; simp_rw [Polynomial.coeff_C_mul_X_pow]; rw [Finset.sum_ite_eq]
    split_ifs with h1 h2
    · rfl
    · exfalso; rw [Finset.mem_range] at h1; omega
    · exfalso; apply h1; rw [Finset.mem_range]; omega
    · rfl
  have hQcomp : ∀ m : ℕ, (Q.comp (Polynomial.X ^ 2)).coeff m =
      if m % 2 = 0 then Q.coeff (m / 2) else 0 := fun m => by
    have hcomp_sum : Q.comp (Polynomial.X ^ 2) =
        ∑ j ∈ Finset.range (n / 2 + 1),
          Polynomial.C (P.coeff (n % 2 + 2 * j)) * Polynomial.X ^ (2 * j) := by
      simp only [Q, Polynomial.sum_comp, Polynomial.mul_comp, Polynomial.C_comp,
        Polynomial.pow_comp, Polynomial.X_comp, ← pow_mul]
    rw [hcomp_sum]
    have hsum : (∑ j ∈ Finset.range (n / 2 + 1),
        Polynomial.C (P.coeff (n % 2 + 2 * j)) * Polynomial.X ^ (2 * j)).coeff m =
        ∑ j ∈ Finset.range (n / 2 + 1),
          (Polynomial.C (P.coeff (n % 2 + 2 * j)) * Polynomial.X ^ (2 * j)).coeff m := by simp
    rw [hsum]; simp_rw [Polynomial.coeff_C_mul_X_pow]
    by_cases hm : m % 2 = 0
    · simp only [hm, ↓reduceIte, hQ_coeff (m / 2)]
      have heq : ∀ x, (m = 2 * x) ↔ (x = m / 2) := fun x => by omega
      simp_rw [heq]; rw [Finset.sum_ite_eq']
      split_ifs with h1 h2
      · rfl
      · exfalso; rw [Finset.mem_range] at h1; omega
      · exfalso; apply h1; rw [Finset.mem_range]; omega
      · rfl
    · simp only [hm, ↓reduceIte]
      exact Finset.sum_eq_zero fun x _ => by
        have hne : m ≠ 2 * x := by omega
        simp [hne]
  have hPQ : P = Polynomial.X ^ (n % 2) * Q.comp (Polynomial.X ^ 2) := by
    ext k
    rw [Polynomial.coeff_X_pow_mul']
    by_cases hle : n % 2 ≤ k
    · simp only [hle, ↓reduceIte, hQcomp (k - n % 2)]
      by_cases hpar : (k - n % 2) % 2 = 0
      · simp only [hpar, ↓reduceIte, hQ_coeff]
        split_ifs with hdeg
        · congr 1; omega
        · apply Polynomial.coeff_eq_zero_of_natDegree_lt; omega
      · simp only [hpar, ↓reduceIte]; exact hcoeff_zero k (by omega)
    · simp only [hle, ↓reduceIte]; exact hcoeff_zero k (by omega)
  have hQ_top : Q.coeff (n / 2) = 1 := by
    rw [hQ_coeff]; simp only [le_refl, ↓reduceIte]
    have hidx : n % 2 + 2 * (n / 2) = n := by omega
    rw [hidx, ← hPdeg, hPmon.coeff_natDegree]
  have hQ_deg_le : Q.natDegree ≤ n / 2 :=
    Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => by
      rw [hQ_coeff]
      have hnot : ¬ j ≤ n / 2 := by omega
      simp [hnot]
  have hQ_deg : Q.natDegree = n / 2 :=
    le_antisymm hQ_deg_le (Polynomial.le_natDegree_of_ne_zero (by rw [hQ_top]; norm_num))
  have hQ_mon : Q.Monic := by rw [Polynomial.Monic, Polynomial.leadingCoeff, hQ_deg, hQ_top]
  exact ⟨Q, hQ_mon, hQ_deg, hPQ⟩

/-- Maximally strip a monic polynomial `d` of positive degree from a monic polynomial `p`. -/
private lemma exists_strip_monic_factor {p d : ℤ[X]} (hp : p.Monic) (hd : d.Monic)
    (hd_pos : 0 < d.natDegree) :
    ∃ (k : ℕ) (s : ℤ[X]), s.Monic ∧ p = d ^ k * s ∧ ¬ d ∣ s := by
  induction hn : p.natDegree using Nat.strongRecOn generalizing p with
  | ind deg ih =>
    by_cases hdvd : d ∣ p
    · obtain ⟨q, hq⟩ := hdvd
      have hq_mon : q.Monic := by
        have hlc : d.leadingCoeff * q.leadingCoeff = p.leadingCoeff := by
          rw [← Polynomial.leadingCoeff_mul, ← hq]
        rw [hd.leadingCoeff, one_mul, hp.leadingCoeff] at hlc
        exact hlc
      have hq_deg : q.natDegree < deg := by
        have hsum : p.natDegree = d.natDegree + q.natDegree := by
          rw [hq, Polynomial.natDegree_mul hd.ne_zero hq_mon.ne_zero]
        omega
      obtain ⟨k, s, hs_mon, hq_eq, hndvd⟩ := ih q.natDegree hq_deg hq_mon rfl
      refine ⟨k + 1, s, hs_mon, ?_, hndvd⟩
      rw [hq, hq_eq, pow_succ']; ring
    · exact ⟨0, p, hp, by simp, hdvd⟩

private lemma d8_monic_and_natDegree :
    (Polynomial.X ^ 2 - Polynomial.C (4 : ℤ) * Polynomial.X + Polynomial.C (2 : ℤ)).Monic ∧
    (Polynomial.X ^ 2 - Polynomial.C (4 : ℤ) * Polynomial.X +
      Polynomial.C (2 : ℤ)).natDegree = 2 := by
  have h1 : (Polynomial.X ^ 2 - Polynomial.C (4 : ℤ) * Polynomial.X + Polynomial.C (2 : ℤ)) =
      Polynomial.X ^ 2 + (-(Polynomial.C 4 * Polynomial.X) + Polynomial.C 2) := by ring
  rw [h1]
  have hdeg_lt : (-(Polynomial.C (4 : ℤ) * Polynomial.X) + Polynomial.C (2 : ℤ)).natDegree <
      (Polynomial.X ^ 2 : ℤ[X]).natDegree := by
    refine lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (max_lt ?_ ?_)
    · rw [Polynomial.natDegree_neg]
      calc
        (Polynomial.C (4 : ℤ) * Polynomial.X).natDegree ≤
            (Polynomial.C (4 : ℤ)).natDegree + Polynomial.X.natDegree := Polynomial.natDegree_mul_le
        _ = 1 := by simp
        _ < (Polynomial.X ^ 2 : ℤ[X]).natDegree := by simp
    · simp
  refine ⟨(Polynomial.monic_X_pow 2).add_of_left (Polynomial.degree_lt_degree hdeg_lt), ?_⟩
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hdeg_lt]
  simp

/-- Helper: if `S : ℤ[X]` is monic and not divisible by `X - C c` (for `c ∈ {0, 1, 2, 3, 4}`) nor
by `X^2 - 4*X + 2`, then `S` does not vanish at `0, 1, 2, 3, 4` or any root of `y^2 - 4y + 2`. -/
private lemma no_six_roots_of_not_dvd {S : ℤ[X]}
    (h0 : ¬ (Polynomial.X - Polynomial.C 0 : ℤ[X]) ∣ S)
    (h1 : ¬ (Polynomial.X - Polynomial.C 1 : ℤ[X]) ∣ S)
    (h2 : ¬ (Polynomial.X - Polynomial.C 2 : ℤ[X]) ∣ S)
    (h3 : ¬ (Polynomial.X - Polynomial.C 3 : ℤ[X]) ∣ S)
    (h4 : ¬ (Polynomial.X - Polynomial.C 4 : ℤ[X]) ∣ S)
    (h8 : ¬ (Polynomial.X ^ 2 - Polynomial.C 4 * Polynomial.X + Polynomial.C 2 : ℤ[X]) ∣ S)
    {y : ℂ} (hy : Polynomial.aeval y S = 0) :
    ¬ (y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 ∨ y ^ 2 - 4 * y + 2 = 0) := by
  intro hcases
  have hlin : ∀ c : ℤ, y = (c : ℂ) → (Polynomial.X - Polynomial.C c : ℤ[X]) ∣ S := by
    intro c hc
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot]
    have hC0 : ((S.eval c : ℤ) : ℂ) = 0 := by
      rw [intCast_eval_eq_map_eval (R := ℂ) S c, Polynomial.eval_map]
      rw [hc] at hy
      exact hy
    exact_mod_cast hC0
  rcases hcases with rfl | rfl | rfl | rfl | rfl | hq8
  · exact h0 (hlin 0 (by simp))
  · exact h1 (hlin 1 (by simp))
  · exact h2 (hlin 2 (by simp))
  · exact h3 (hlin 3 (by simp))
  · exact h4 (hlin 4 (by simp))
  · set d : ℤ[X] := Polynomial.X ^ 2 - Polynomial.C 4 * Polynomial.X + Polynomial.C 2
    obtain ⟨hd_mon, hd_deg⟩ := d8_monic_and_natDegree
    set q := S /ₘ d
    set r := S %ₘ d
    have hdiv : r + d * q = S := Polynomial.modByMonic_add_div S d
    have hr_deg : r.degree < d.degree := Polynomial.degree_modByMonic_lt S hd_mon
    have hr_natDeg : r.natDegree < 2 := by
      by_cases hr0 : r = 0
      · simp [hr0]
      · have h1 : (r.natDegree : WithBot ℕ) < (2 : WithBot ℕ) := by
          have hd2 : d.degree = (2 : WithBot ℕ) := by
            rw [Polynomial.degree_eq_natDegree hd_mon.ne_zero, hd_deg]; rfl
          rw [← Polynomial.degree_eq_natDegree hr0, ← hd2]
          exact hr_deg
        exact_mod_cast h1
    have hr_eq : r = Polynomial.C (r.coeff 0) + Polynomial.C (r.coeff 1) * Polynomial.X := by
      ext k
      rcases k with _ | _ | k
      · simp
      · rw [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X]; simp
      · simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X,
          Nat.succ_ne_zero, ↓reduceIte, zero_add]
        have hge : r.natDegree < k + 2 := by omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hge]
        simp
    have hr_aev : Polynomial.aeval y r = 0 := by
      have hd_aev : Polynomial.aeval y d = 0 := by
        simp only [d, map_add, map_sub, map_mul, map_pow, Polynomial.aeval_X,
          map_ofNat]
        exact hq8
      have h0 := congrArg (Polynomial.aeval y) hdiv
      rw [map_add, map_mul, hd_aev, zero_mul, add_zero, hy] at h0
      exact h0
    rw [hr_eq, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_C, Polynomial.aeval_X,
      eq_intCast, eq_intCast] at hr_aev
    obtain ⟨hc0, hc1⟩ := quad8_int_linear_eq_zero hq8 hr_aev
    have hr0 : r = 0 := by rw [hr_eq, hc0, hc1]; simp
    rw [hr0, zero_add] at hdiv
    exact h8 ⟨q, hdiv.symm⟩

private lemma graphCerts_strip_six_cyclotomic_factors {Q : ℤ[X]} (hQmon : Q.Monic) :
    ∃ (k0 k1 k2 k3 k4 k8 : ℕ) (R S : ℤ[X]),
      S.Monic ∧ Q = R * S ∧ R.Monic ∧ R.natDegree = k0 + k1 + k2 + k3 + k4 + 2 * k8 ∧
      R.comp (Polynomial.X ^ 2) =
        Polynomial.X ^ (2 * k0) * (Polynomial.X ^ 2 - 1) ^ k1 * (Polynomial.X ^ 2 - 2) ^ k2 *
        (Polynomial.X ^ 2 - 3) ^ k3 * (Polynomial.X ^ 2 - 4) ^ k4 *
        (Polynomial.X ^ 4 - 4 * Polynomial.X ^ 2 + 2) ^ k8 ∧
      (∀ y : ℂ, Polynomial.aeval y S = 0 →
        ¬ (y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 ∨ y ^ 2 - 4 * y + 2 = 0)) := by
  have hlin_deg : ∀ c : ℤ, 0 < (Polynomial.X - Polynomial.C c : ℤ[X]).natDegree := fun c => by
    rw [Polynomial.natDegree_X_sub_C]; omega
  set d8 : ℤ[X] := Polynomial.X ^ 2 - Polynomial.C 4 * Polynomial.X + Polynomial.C 2
  obtain ⟨hd8_mon, hd8_deg⟩ := d8_monic_and_natDegree
  obtain ⟨k0, S0, hS0m, hQ0, hnd0⟩ :=
    exists_strip_monic_factor hQmon (Polynomial.monic_X_sub_C 0) (hlin_deg 0)
  obtain ⟨k1, S1, hS1m, hQ1, hnd1⟩ :=
    exists_strip_monic_factor hS0m (Polynomial.monic_X_sub_C 1) (hlin_deg 1)
  obtain ⟨k2, S2, hS2m, hQ2, hnd2⟩ :=
    exists_strip_monic_factor hS1m (Polynomial.monic_X_sub_C 2) (hlin_deg 2)
  obtain ⟨k3, S3, hS3m, hQ3, hnd3⟩ :=
    exists_strip_monic_factor hS2m (Polynomial.monic_X_sub_C 3) (hlin_deg 3)
  obtain ⟨k4, S4, hS4m, hQ4, hnd4⟩ :=
    exists_strip_monic_factor hS3m (Polynomial.monic_X_sub_C 4) (hlin_deg 4)
  obtain ⟨k8, S, hSm, hQ8, hnd8⟩ := exists_strip_monic_factor hS4m hd8_mon (by omega)
  set R : ℤ[X] :=
    (Polynomial.X - Polynomial.C 0) ^ k0 * (Polynomial.X - Polynomial.C 1) ^ k1 *
    (Polynomial.X - Polynomial.C 2) ^ k2 * (Polynomial.X - Polynomial.C 3) ^ k3 *
    (Polynomial.X - Polynomial.C 4) ^ k4 * d8 ^ k8
  have hm0 := (Polynomial.monic_X_sub_C (0 : ℤ)).pow k0
  have hm1 := (Polynomial.monic_X_sub_C (1 : ℤ)).pow k1
  have hm2 := (Polynomial.monic_X_sub_C (2 : ℤ)).pow k2
  have hm3 := (Polynomial.monic_X_sub_C (3 : ℤ)).pow k3
  have hm4 := (Polynomial.monic_X_sub_C (4 : ℤ)).pow k4
  have hm8 := hd8_mon.pow k8
  have hR_mon : R.Monic := ((((hm0.mul hm1).mul hm2).mul hm3).mul hm4).mul hm8
  have hR_deg : R.natDegree = k0 + k1 + k2 + k3 + k4 + 2 * k8 := by
    have hmul : ∀ a b : ℤ[X], a.Monic → b.Monic → (a * b).natDegree = a.natDegree + b.natDegree :=
      fun a b ha hb => Polynomial.natDegree_mul ha.ne_zero hb.ne_zero
    simp only [R]
    rw [hmul _ _ ((((hm0.mul hm1).mul hm2).mul hm3).mul hm4) hm8,
      hmul _ _ (((hm0.mul hm1).mul hm2).mul hm3) hm4,
      hmul _ _ ((hm0.mul hm1).mul hm2) hm3, hmul _ _ (hm0.mul hm1) hm2, hmul _ _ hm0 hm1,
      (Polynomial.monic_X_sub_C 0).natDegree_pow, (Polynomial.monic_X_sub_C 1).natDegree_pow,
      (Polynomial.monic_X_sub_C 2).natDegree_pow, (Polynomial.monic_X_sub_C 3).natDegree_pow,
      (Polynomial.monic_X_sub_C 4).natDegree_pow, hd8_mon.natDegree_pow,
      Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C,
      Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C, hd8_deg]
    omega
  have hS_nd0 : ¬ (Polynomial.X - Polynomial.C 0 : ℤ[X]) ∣ S := fun h =>
    hnd0 (dvd_trans h ⟨(Polynomial.X - Polynomial.C 1) ^ k1 * (Polynomial.X - Polynomial.C 2) ^ k2 *
      (Polynomial.X - Polynomial.C 3) ^ k3 * (Polynomial.X - Polynomial.C 4) ^ k4 * d8 ^ k8, by
      rw [hQ1, hQ2, hQ3, hQ4, hQ8]; ring⟩)
  have hS_nd1 : ¬ (Polynomial.X - Polynomial.C 1 : ℤ[X]) ∣ S := fun h =>
    hnd1 (dvd_trans h ⟨(Polynomial.X - Polynomial.C 2) ^ k2 * (Polynomial.X - Polynomial.C 3) ^ k3 *
      (Polynomial.X - Polynomial.C 4) ^ k4 * d8 ^ k8, by rw [hQ2, hQ3, hQ4, hQ8]; ring⟩)
  have hS_nd2 : ¬ (Polynomial.X - Polynomial.C 2 : ℤ[X]) ∣ S := fun h =>
    hnd2 (dvd_trans h ⟨(Polynomial.X - Polynomial.C 3) ^ k3 * (Polynomial.X - Polynomial.C 4) ^ k4 *
      d8 ^ k8, by rw [hQ3, hQ4, hQ8]; ring⟩)
  have hS_nd3 : ¬ (Polynomial.X - Polynomial.C 3 : ℤ[X]) ∣ S := fun h =>
    hnd3 (dvd_trans h ⟨(Polynomial.X - Polynomial.C 4) ^ k4 * d8 ^ k8, by rw [hQ4, hQ8]; ring⟩)
  have hS_nd4 : ¬ (Polynomial.X - Polynomial.C 4 : ℤ[X]) ∣ S := fun h =>
    hnd4 (dvd_trans h ⟨d8 ^ k8, by rw [hQ8]; ring⟩)
  have hRcomp : R.comp (Polynomial.X ^ 2) =
      Polynomial.X ^ (2 * k0) * (Polynomial.X ^ 2 - 1) ^ k1 * (Polynomial.X ^ 2 - 2) ^ k2 *
      (Polynomial.X ^ 2 - 3) ^ k3 * (Polynomial.X ^ 2 - 4) ^ k4 *
      (Polynomial.X ^ 4 - 4 * Polynomial.X ^ 2 + 2) ^ k8 := by
    simp only [R, d8, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.sub_comp,
      Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp, map_zero, sub_zero, ← pow_mul]
    have h4 : (Polynomial.C (4 : ℤ)) = 4 := rfl
    have h2 : (Polynomial.C (2 : ℤ)) = 2 := rfl
    have h3 : (Polynomial.C (3 : ℤ)) = 3 := rfl
    have h1 : (Polynomial.C (1 : ℤ)) = 1 := rfl
    rw [h1, h2, h3, h4]
  have hQRS : Q = R * S := by rw [hQ0, hQ1, hQ2, hQ3, hQ4, hQ8]; simp only [R]; ring
  exact ⟨k0, k1, k2, k3, k4, k8, R, S, hSm, hQRS, hR_mon, hR_deg, hRcomp,
    fun y hy => no_six_roots_of_not_dvd hS_nd0 hS_nd1 hS_nd2 hS_nd3 hS_nd4 hnd8 hy⟩

/-- **Large-`m` criterion** (the inequality `n ≥ 4 * K(Γ) + 9 * |𝒮|` in the proof of
Theorem 10.0.1, for bipartite `Γ`). Let `Γ` be a finite connected bipartite graph with
`ρ(Γ \ {v}) ≤ 2`, let `m ≥ 1`, `n = |V| + m` and `P_m = extendCharpoly Γ v m`. Suppose that
* every root `x` of `P_m` with `x ^ 2 = 2 + ζ + ζ⁻¹`, `ζ` a root of unity, has
  `x ^ 2 ∈ {0, 1, 2, 3, 4}` or `x ^ 2 = 2 ± √2`,
* every product of powers of `X`, `X ^ 2 - 1`, `X ^ 2 - 2`, `X ^ 2 - 3`, `X ^ 2 - 4` and
  `X ^ 4 - 4 * X ^ 2 + 2` dividing `P_m` (with the parity of the power of `X` fixed by `n`) has
  degree at most `Cmax`,
* `98 + Cmax ≤ n`, and
* `2 * n + K < (9 / 4) * (n - Cmax)`, where `K = graphK Γ v`.
Then the spectral radius `ρ` of `extendGraph Γ v m` is a simple root of `P_m`, `ρ ^ 2` is not a
cyclotomic integer, and `ℚ(ρ ^ 2)/ℚ` is not abelian. -/
theorem bipartite_extend_large_m_not_isCyclotomicInt {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (hconn : Γ.Connected) (hbip : Γ.IsBipartite)
    (v : V) (hdel : (Γ.induce {u : V | u ≠ v}).adjSpectralRadius ≤ 2)
    {m Cmax : ℕ} (hm : 1 ≤ m)
    (hcyc_ord : ∀ (z : ℂ), Polynomial.aeval z (extendCharpoly Γ v m) = 0 →
      (∃ ζ : ℂ, IsRootOfUnity ζ ∧ z ^ 2 = 2 + ζ + ζ⁻¹) →
      z ^ 2 = 0 ∨ z ^ 2 = 1 ∨ z ^ 2 = 2 ∨ z ^ 2 = 3 ∨ z ^ 2 = 4 ∨
        (z ^ 2) ^ 2 - 4 * (z ^ 2) + 2 = 0)
    (hmult_bound :
      ∀ (k0 k1 k2 k3 k4 k8 : ℕ),
        (Polynomial.X ^ (2 * k0 + (Fintype.card V + m) % 2) *
         (Polynomial.X ^ 2 - 1) ^ k1 * (Polynomial.X ^ 2 - 2) ^ k2 *
         (Polynomial.X ^ 2 - 3) ^ k3 * (Polynomial.X ^ 2 - 4) ^ k4 *
         (Polynomial.X ^ 4 - 4 * Polynomial.X ^ 2 + 2) ^ k8 : ℤ[X]) ∣
          extendCharpoly Γ v m →
        2 * k0 + (Fintype.card V + m) % 2 + 2 * k1 + 2 * k2 + 2 * k3 + 2 * k4 + 4 * k8 ≤ Cmax)
    (hdeg_gt : 98 + Cmax ≤ Fintype.card V + m)
    (hineq : 2 * ((Fintype.card V + m : ℕ) : ℝ) + (graphK Γ v : ℝ) <
      (9 / 4 : ℝ) * (((Fintype.card V + m - Cmax : ℕ) : ℝ))) :
    (((extendCharpoly Γ v m).map (Int.castRingHom ℂ)).rootMultiplicity
      ((extendGraph Γ v m).adjSpectralRadius : ℂ) = 1) ∧
    ¬ IsCyclotomicInt (((extendGraph Γ v m).adjSpectralRadius : ℂ) ^ 2) ∧
    ¬ IsAbelianGalois ℚ
      (IntermediateField.adjoin ℚ
        ({(((extendGraph Γ v m).adjSpectralRadius : ℂ) ^ 2)} : Set ℂ)) := by
  have hconn_ext : (extendGraph Γ v m).Connected := connected_extendGraph hconn v m
  have hbip_ext : (extendGraph Γ v m).IsBipartite := extendGraph_isBipartite Γ hbip v m
  have hdel_ext := extendGraph_induce_ne_spectralRadius_le_two Γ v hdel m
  have hcard : Fintype.card (V ⊕ Fin m) = Fintype.card V + m := by simp
  obtain ⟨Q, hQmon, hQdeg, hPQ⟩ := exists_bipartite_charpoly_comp_sq (extendGraph Γ v m) hbip_ext
  obtain ⟨k0, k1, k2, k3, k4, k8, R, S, hSm, hQRS, hR_mon, hR_deg, hRcomp, hSno6⟩ :=
    graphCerts_strip_six_cyclotomic_factors hQmon
  have hSnocyc : ∀ y : ℂ, Polynomial.aeval y S = 0 →
      ¬ ∃ ζ : ℂ, IsRootOfUnity ζ ∧ y = 2 + ζ + ζ⁻¹ := fun y hy ⟨ζ, hζ, hy_eq⟩ => by
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq y (show 0 < 2 by omega)
    have hx_root : Polynomial.aeval x (extendCharpoly Γ v m) = 0 := by
      rw [extendCharpoly_eq_charpoly_adjMatrix, hPQ, map_mul, Polynomial.aeval_comp]
      simp only [map_pow, Polynomial.aeval_X, hx, hQRS, map_mul, hy, mul_zero]
    have hcases := hcyc_ord x hx_root ⟨ζ, hζ, by rw [hx]; exact hy_eq⟩
    rw [hx] at hcases
    exact hSno6 y hy hcases
  have hdvd_P : (Polynomial.X ^ (2 * k0 + (Fintype.card V + m) % 2) *
      (Polynomial.X ^ 2 - 1) ^ k1 * (Polynomial.X ^ 2 - 2) ^ k2 *
      (Polynomial.X ^ 2 - 3) ^ k3 * (Polynomial.X ^ 2 - 4) ^ k4 *
      (Polynomial.X ^ 4 - 4 * Polynomial.X ^ 2 + 2) ^ k8 : ℤ[X]) ∣
        extendCharpoly Γ v m := by
    refine ⟨S.comp (Polynomial.X ^ 2), ?_⟩
    rw [extendCharpoly_eq_charpoly_adjMatrix, hPQ, hcard, hQRS, Polynomial.mul_comp, hRcomp,
      pow_add]
    ring
  have hCmax_le := hmult_bound k0 k1 k2 k3 k4 k8 hdvd_P
  have hQdeg_sum : Q.natDegree = R.natDegree + S.natDegree := by
    rw [hQRS, Polynomial.natDegree_mul hR_mon.ne_zero hSm.ne_zero]
  have h2S_ge : Fintype.card V + m - Cmax ≤ 2 * S.natDegree := by rw [hcard] at hQdeg; omega
  have hS_gt48 : 48 < S.natDegree := by omega
  have htrace : ∑ i : Fin (Fintype.card (V ⊕ Fin m)),
      ((extendGraph Γ v m).adjEigenvalues i ^ 2 - 2) ^ 2 =
      2 * (Fintype.card (V ⊕ Fin m) : ℝ) + (graphK Γ v : ℝ) := by
    simpa [hcard] using sum_extendGraph_eigenvalues_sq_sub_two_sq Γ v hm
  have hineq_S : 2 * (Fintype.card (V ⊕ Fin m) : ℝ) + (graphK Γ v : ℝ) <
      (9 / 4 : ℝ) * (2 * (S.natDegree : ℝ)) := by
    rw [hcard]
    have hleR : ((Fintype.card V + m - Cmax : ℕ) : ℝ) ≤ 2 * (S.natDegree : ℝ) := by
      exact_mod_cast h2S_ge
    linarith
  rw [extendCharpoly_eq_charpoly_adjMatrix]
  exact bipartite_salem_large_deg_not_isCyclotomicInt (extendGraph Γ v m) hconn_ext hbip_ext
    (Sum.inl v) hdel_ext hPQ hQRS hSm hS_gt48 hSnocyc htrace hineq_S

end Papers.arxiv_1004_0665
