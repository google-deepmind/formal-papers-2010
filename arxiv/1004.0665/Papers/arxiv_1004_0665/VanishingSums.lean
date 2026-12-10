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
public import PaperLib.NumberTheory.Cyclotomic.MinimalVanishingSum

import Mathlib.Data.Finset.Card
import Mathlib.NumberTheory.Primorial
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval

/-!
# Section 4.1: Vanishing Sums of Roots of Unity and Real Sums of at Most 5 Roots

This module formalizes Section 4.1 ("Vanishing Sums") of Calegari–Morrison–Snyder
(arXiv:1004.0665v2) completely under standard Lean axioms:
- **Theorem 4.1.1 (`conway_jones_finite`)**: Finiteness of primitive normalized vanishing sums of
  length $k$, proved directly from Mann's theorem
  (`PaperLib.NumberTheory.Cyclotomic.MinimalVanishingSum`).
- **Coset-fiber descent (`minimalVanishing_prime_coset_descent`)**: For a prime $p \nmid M$, any
  minimal vanishing sum of $(pM)$-th roots of unity either lies in a single $p$-coset or occupies
  every $p$-coset with all $p$ fiber sums equal.
- **Theorem 4.1.2 (`theorem_poo`, Conway–Jones / Poonen–Rubinstein)**: Complete classification of
  primitive vanishing sums of even length $|S| \le 10$ (up to rotation by a root of unity and
  permutation), including the nonexistence of primitive vanishing sums of length $4$.
- **Lemma 4.1.3 (`lemma_84`)**: Classification of nonzero real cyclotomic integers with
  $\mathscr{N}(\beta) \le 5$ (including the two real $5$-root Galois orbits from the
  $\zeta_7/\zeta_{10}$ 10-term vanishing sum computed in the proof of Lemma 4.1.3 at lines 566–570,
  together with an explicit witness that they are real with $\mathscr{N}(\beta) = 5$).
-/

public section

open scoped BigOperators ComplexConjugate Polynomial
open Complex

namespace Papers.arxiv_1004_0665

/-! ### 1. Theorem 4.1.1: Conway–A. J. Jones finiteness -/

/-- **Theorem 4.1.1** (Conway–A. J. Jones): For every $k \in \mathbb{N}$, there are only finitely
many primitive normalized vanishing sums $\xi : \mathrm{Fin}\,k \to \mathbb{C}$ (meaning
`rootsOfUnity.IsMinimalVanishingRootSum ξ` and `∃ i₀, ξ i₀ = 1`). -/
theorem conway_jones_finite (k : ℕ) :
    { ξ : Fin k → ℂ |
        rootsOfUnity.IsMinimalVanishingRootSum ξ ∧ ∃ i₀ : Fin k, ξ i₀ = 1 }.Finite := by
  have hprim_pos : 0 < primorial k := primorial_pos k
  have hroots_fin : { z : ℂ | z ^ primorial k = 1 }.Finite := by
    have hpne : (Polynomial.X ^ primorial k - 1 : ℂ[X]) ≠ 0 := by
      intro h0
      have h1 := congr_arg (Polynomial.eval 0) h0
      simp [zero_pow hprim_pos.ne'] at h1
    have hsub : { z : ℂ | z ^ primorial k = 1 } ⊆
        ((Polynomial.X ^ primorial k - 1 : ℂ[X]).roots.toFinset : Set ℂ) := by
      intro z hz
      simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hpne,
        Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_one]
      exact sub_eq_zero.mpr hz
    exact ((Polynomial.X ^ primorial k - 1 : ℂ[X]).roots.toFinset.finite_toSet).subset hsub
  have hpi_fin : (Set.pi Set.univ fun _ : Fin k => { z : ℂ | z ^ primorial k = 1 }).Finite :=
    Set.Finite.pi fun _ => hroots_fin
  refine hpi_fin.subset ?_
  rintro ξ ⟨hmin, hex⟩ i _
  exact hmin.pow_primorial_eq_one_of_exists_eq_one hex i

/-! ### 2. Prime-coset decomposition of vanishing sums -/

/-- Unique factorization of a $(pM)$-th root of unity into a $p$-th root of unity times an
$M$-th root of unity when $\gcd(p, M) = 1$. -/
lemma existsUnique_root_mul_of_coprime {p M : ℕ} (hp : 0 < p) (hM : 0 < M)
    (hcop : Nat.Coprime p M) {z : ℂ} (hz : z ^ (p * M) = 1) :
    ∃! r : Fin p, ∃ w : ℂ, w ^ M = 1 ∧ z = zeta p ^ r.val * w := by
  -- Bezout: find `a, b : ℤ` with `a * M + b * p = 1`.
  have hgcd : (Nat.gcd p M : ℤ) = 1 := by exact_mod_cast hcop.gcd_eq_one
  let u := Nat.gcdB p M -- `p * gcdA p M + M * gcdB p M = 1`
  let v := Nat.gcdA p M
  have hbez : (p : ℤ) * v + (M : ℤ) * u = 1 := by
    have := Nat.gcd_eq_gcd_ab p M
    linarith [hgcd]
  -- Let `z_p = z ^ (M * u)` and `z_M = z ^ (p * v)`.
  have hz_ne : z ≠ 0 := by
    intro h0; rw [h0, zero_pow (Nat.mul_pos hp hM).ne'] at hz; exact zero_ne_one hz
  let zp : ℂ := z ^ ((M : ℤ) * u)
  let zm : ℂ := z ^ ((p : ℤ) * v)
  have hzp_pow : zp ^ p = 1 := by
    change (z ^ ((M : ℤ) * u)) ^ (p : ℕ) = 1
    rw [← zpow_natCast, ← zpow_mul]
    have hexp : (M : ℤ) * u * (p : ℤ) = ((p * M : ℕ) : ℤ) * u := by push_cast; ring
    rw [hexp, zpow_mul, zpow_natCast, hz, one_zpow]
  have hzm_pow : zm ^ M = 1 := by
    change (z ^ ((p : ℤ) * v)) ^ (M : ℕ) = 1
    rw [← zpow_natCast, ← zpow_mul]
    have hexp : (p : ℤ) * v * (M : ℤ) = ((p * M : ℕ) : ℤ) * v := by push_cast; ring
    rw [hexp, zpow_mul, zpow_natCast, hz, one_zpow]
  have hmul_eq : zp * zm = z := by
    change z ^ ((M : ℤ) * u) * z ^ ((p : ℤ) * v) = z
    rw [← zpow_add₀ hz_ne]
    have h1 : (M : ℤ) * u + (p : ℤ) * v = 1 := by linarith
    rw [h1, zpow_one]
  have : NeZero p := ⟨hp.ne'⟩
  obtain ⟨k, hklt, hkeq⟩ := (isPrimitiveRoot_zeta hp).eq_pow_of_pow_eq_one hzp_pow
  refine ⟨⟨k, hklt⟩, ⟨zm, hzm_pow, by rw [hkeq, hmul_eq]⟩, ?_⟩
  rintro ⟨r, hrlt⟩ ⟨w, hw, hzw⟩
  ext
  dsimp only
  -- Show `(zeta p ^ r) ^ M = (zeta p ^ k) ^ M`, hence `r ≡ k [MOD p]`.
  have hpowM : (zeta p ^ r) ^ M = (zeta p ^ k) ^ M := by
    have h1 : z ^ M = (zeta p ^ r) ^ M := by rw [hzw, mul_pow, hw, mul_one]
    have h2 : z ^ M = (zeta p ^ k) ^ M := by rw [← hmul_eq, mul_pow, hzm_pow, mul_one, hkeq]
    exact h1.symm.trans h2
  rw [← pow_mul, ← pow_mul] at hpowM
  have hmod : r * M ≡ k * M [MOD p] := by
    have hprim := isPrimitiveRoot_zeta hp
    rcases le_or_gt (k * M) (r * M) with hle | hgt
    · have h1 : zeta p ^ (r * M - k * M) = 1 := by
        have : zeta p ^ (r * M - k * M) * zeta p ^ (k * M) = zeta p ^ (k * M) := by
          rw [← pow_add, Nat.sub_add_cancel hle, hpowM]
        exact mul_right_cancel₀ (pow_ne_zero _ (zeta_ne_zero p)) (by simpa using this)
      exact ((Nat.modEq_iff_dvd' hle).mpr (hprim.dvd_of_pow_eq_one _ h1)).symm
    · have h1 : zeta p ^ (k * M - r * M) = 1 := by
        have : zeta p ^ (k * M - r * M) * zeta p ^ (r * M) = zeta p ^ (r * M) := by
          rw [← pow_add, Nat.sub_add_cancel hgt.le, hpowM]
        exact mul_right_cancel₀ (pow_ne_zero _ (zeta_ne_zero p)) (by simpa using this)
      exact (Nat.modEq_iff_dvd' hgt.le).mpr (hprim.dvd_of_pow_eq_one _ h1)
  have hmod_rk : r ≡ k [MOD p] := Nat.ModEq.cancel_right_of_coprime hcop hmod
  rwa [Nat.ModEq, Nat.mod_eq_of_lt hrlt, Nat.mod_eq_of_lt hklt] at hmod_rk

/-- **Key linear-independence identity for prime cyclotomic steps**:
If $p$ is prime, $p \nmid M$ ($M > 0$), and $c : \mathrm{Fin}\,p \to \mathbb{C}$ have all entries
in $\mathbb{Q}(\zeta_M)$ with $\sum_{r : \mathrm{Fin}\,p} c_r \zeta_p^r = 0$, then all $c_r$ are
equal! -/
theorem eq_of_sum_mul_zeta_prime_eq_zero {p M : ℕ} (hp : p.Prime) (hM : 0 < M)
    (hcop : Nat.Coprime p M) {c : Fin p → ℂ}
    (hc : ∀ r, c r ∈ Complex.cyclotomicIntermediateField M)
    (hsum : ∑ r : Fin p, c r * zeta p ^ r.val = 0) :
    ∀ r s : Fin p, c r = c s := by
  have : NeZero (p * M) := ⟨(Nat.mul_pos hp.pos hM).ne'⟩
  have : NeZero M := ⟨hM.ne'⟩
  have : NeZero p := ⟨hp.pos.ne'⟩
  -- For any `a ∈ (ZMod p)ˣ`, lift `(a, 1)` via CRT to `u ∈ (ZMod (p * M))ˣ`.
  -- The Galois automorphism `σ_u` fixes `ℚ(ζ_M)` and sends `ζ_p ↦ ζ_p^a`.
  have hgal : ∀ a : (ZMod p)ˣ, ∑ r : Fin p, c r * zeta p ^ ((a : ZMod p).val * r.val) = 0 := by
    intro a
    let cr := Nat.chineseRemainder hcop (a : ZMod p).val 1
    have hcr_p : cr.val % p = (a : ZMod p).val := by
      have h1 : cr.val ≡ (a : ZMod p).val [MOD p] := cr.2.1
      rwa [Nat.ModEq, Nat.mod_eq_of_lt (ZMod.val_lt _)] at h1
    have hcr_M : cr.val % M = 1 % M := cr.2.2
    have : Fact (1 < p) := ⟨hp.one_lt⟩
    have hcr_cop_p : Nat.Coprime cr.val p := by
      have ha_ne : (a : ZMod p).val ≠ 0 := by
        intro h0
        have ha0 : (a : ZMod p) = 0 := by
          rw [← ZMod.natCast_zmod_val (a : ZMod p), h0, Nat.cast_zero]
        exact a.ne_zero ha0
      have ha_cop : Nat.Coprime (a : ZMod p).val p :=
        ((hp.coprime_iff_not_dvd).mpr
          (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero ha_ne) (ZMod.val_lt _))).symm
      rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, hcr_p]
      exact ha_cop
    have hcr_cop_M : Nat.Coprime cr.val M := by
      rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, hcr_M]
      by_cases hM1 : M = 1
      · subst hM1; simp
      · have h1M : 1 < M := by omega
        rw [Nat.mod_eq_of_lt h1M]
        simp
    let u : (ZMod (p * M))ˣ := ZMod.unitOfCoprime cr.val (hcr_cop_p.mul_right hcr_cop_M)
    have hu_val : (u : ZMod (p * M)).val = cr.val % (p * M) := by
      simp [u, ZMod.val_natCast]
    have hu_modp : (u : ZMod (p * M)).val % p = (a : ZMod p).val := by
      rw [hu_val, Nat.mod_mod_of_dvd _ (dvd_mul_right p M), hcr_p]
    have hu_modM : (u : ZMod (p * M)).val % M = 1 % M := by
      rw [hu_val, Nat.mod_mod_of_dvd _ (dvd_mul_left M p), hcr_M]
    have hfix_M : ∀ x ∈ Complex.cyclotomicIntermediateField M,
        Complex.cyclotomicRingHom (p * M) u x = x := by
      intro x hx
      let F : IntermediateField ℚ ℂ :=
        { carrier := { y : ℂ | Complex.cyclotomicRingHom (p * M) u y = y }
          add_mem' := fun {y z} hy hz => by
            change Complex.cyclotomicRingHom (p * M) u (y + z) = y + z
            rw [map_add, hy, hz]
          zero_mem' := by change Complex.cyclotomicRingHom (p * M) u 0 = 0; exact map_zero _
          mul_mem' := fun {y z} hy hz => by
            change Complex.cyclotomicRingHom (p * M) u (y * z) = y * z
            rw [map_mul, hy, hz]
          one_mem' := by change Complex.cyclotomicRingHom (p * M) u 1 = 1; exact map_one _
          inv_mem' := fun {y} hy => by
            change Complex.cyclotomicRingHom (p * M) u y⁻¹ = y⁻¹
            rw [map_inv₀, hy]
          algebraMap_mem' := fun q => by
            change Complex.cyclotomicRingHom (p * M) u (algebraMap ℚ ℂ q) = algebraMap ℚ ℂ q
            exact map_ratCast _ q }
      have hle : Complex.cyclotomicIntermediateField M ≤ F := by
        rw [Complex.cyclotomicIntermediateField_le_iff]
        intro z _ hzM
        change Complex.cyclotomicRingHom (p * M) u z = z
        have hz_pM : z ^ (p * M) = 1 := by rw [mul_comm, pow_mul, hzM, one_pow]
        have hmem_pM : z ∈ Complex.cyclotomicIntermediateField (p * M) :=
          Complex.mem_cyclotomicIntermediateField_of_pow_eq_one hz_pM
        have happ := Complex.cyclotomicSubfieldAut_apply_of_pow_eq_one u
          (x := ⟨z, hmem_pM⟩) (by ext; exact hz_pM)
        have hpow_u : Complex.cyclotomicRingHom (p * M) u z = z ^ (u : ZMod (p * M)).val := by
          rw [Complex.cyclotomicRingHom_apply, Complex.cyclotomicRingEquiv_coe _ u ⟨z, hmem_pM⟩]
          exact congr_arg Subtype.val happ
        rw [hpow_u]
        have hpow_mod : ∀ k : ℕ, z ^ k = z ^ (k % M) := by
          intro k
          conv_lhs => rw [← Nat.mod_add_div k M]
          rw [pow_add, pow_mul, hzM, one_pow, mul_one]
        rw [hpow_mod (u : ZMod (p * M)).val, hu_modM, ← hpow_mod 1, pow_one]
      exact hle hx
    have hmap_zp : Complex.cyclotomicRingHom (p * M) u (zeta p) = zeta p ^ (a : ZMod p).val := by
      have hzp_pM : zeta p ^ (p * M) = 1 := by rw [pow_mul, zeta_pow_self, one_pow]
      have hmem_pM : zeta p ∈ Complex.cyclotomicIntermediateField (p * M) :=
        Complex.mem_cyclotomicIntermediateField_of_pow_eq_one hzp_pM
      have happ := Complex.cyclotomicSubfieldAut_apply_of_pow_eq_one u
        (x := ⟨zeta p, hmem_pM⟩) (by ext; exact hzp_pM)
      have hpow_u : Complex.cyclotomicRingHom (p * M) u (zeta p) =
          zeta p ^ (u : ZMod (p * M)).val := by
        rw [Complex.cyclotomicRingHom_apply, Complex.cyclotomicRingEquiv_coe _ u ⟨zeta p, hmem_pM⟩]
        exact congr_arg Subtype.val happ
      rw [hpow_u]
      have hpow_mod : ∀ k : ℕ, zeta p ^ k = zeta p ^ (k % p) := by
        intro k
        conv_lhs => rw [← Nat.mod_add_div k p]
        rw [pow_add, pow_mul, zeta_pow_self, one_pow, mul_one]
      rw [hpow_mod (u : ZMod (p * M)).val, hu_modp]
    have h0 := congr_arg (Complex.cyclotomicRingHom (p * M) u) hsum
    rw [map_zero, map_sum] at h0
    convert h0 using 1
    apply Finset.sum_congr rfl
    intro r _
    rw [map_mul, map_pow, hfix_M (c r) (hc r), hmap_zp, ← pow_mul]
  -- Now average `∑_{a : (ZMod p)ˣ} (∑_r c_r ζ_p^(a r)) * ζ_p^(-a s) = 0` to isolate `c_s`!
  -- Specifically, for any `s : Fin p`, `∑_{t : Fin p} (∑_r c_r ζ_p^(t*(r - s))) = p * c_s`.
  -- Wait: for `t = 0`, the inner sum is `∑_r c_r`; for `t ≠ 0`, `t` is a unit in `(ZMod p)ˣ`, so
  -- `∑_r c_r ζ_p^(t*r) = 0`, hence multiplying by `ζ_p^(-t*s)` gives `0`!
  have hsum_all : ∀ s : Fin p, (p : ℂ) * c s = ∑ r : Fin p, c r := by
    intro s
    have hinner : ∀ t : Fin p,
        ∑ r : Fin p, c r * (zeta p ^ (t.val * r.val) * (zeta p ^ (t.val * s.val))⁻¹) =
          if t.val = 0 then ∑ r : Fin p, c r else 0 := by
      intro t
      split_ifs with ht0
      · simp [ht0]
      · simp_rw [← mul_assoc]
        rw [← Finset.sum_mul]
        have ht_cop : Nat.Coprime t.val p :=
          ((hp.coprime_iff_not_dvd).mpr
            (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero ht0) t.isLt)).symm
        let a : (ZMod p)ˣ := ZMod.unitOfCoprime t.val ht_cop
        have haval : (a : ZMod p).val = t.val := by
          simp [a, ZMod.val_natCast_of_lt t.isLt]
        have hga := hgal a
        rw [haval] at hga
        rw [hga, zero_mul]
    have hLHS : ∑ t : Fin p, ∑ r : Fin p,
        c r * (zeta p ^ (t.val * r.val) * (zeta p ^ (t.val * s.val))⁻¹) = ∑ r : Fin p, c r := by
      calc ∑ t : Fin p, ∑ r : Fin p,
            c r * (zeta p ^ (t.val * r.val) * (zeta p ^ (t.val * s.val))⁻¹)
          = ∑ t : Fin p, (if t.val = 0 then ∑ r : Fin p, c r else 0) :=
            Finset.sum_congr rfl fun t _ => hinner t
        _ = ∑ r : Fin p, c r := by
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
            have hfilt : (Finset.univ.filter fun t : Fin p => t.val = 0) = {⟨0, hp.pos⟩} := by
              ext t
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
                Fin.ext_iff]
            rw [hfilt, Finset.sum_singleton]
    rw [Finset.sum_comm] at hLHS
    have hortho : ∀ r : Fin p,
        ∑ t : Fin p, (zeta p ^ (t.val * r.val) * (zeta p ^ (t.val * s.val))⁻¹) =
          if r = s then (p : ℂ) else 0 := by
      intro r
      let ω : ℂ := zeta p ^ r.val * (zeta p ^ s.val)⁻¹
      have hterm : ∀ t : Fin p,
          zeta p ^ (t.val * r.val) * (zeta p ^ (t.val * s.val))⁻¹ = ω ^ t.val := by
        intro t
        simp only [ω, mul_pow, inv_pow, ← pow_mul, mul_comm]
      simp_rw [hterm]
      split_ifs with hrs
      · subst hrs
        have hω1 : ω = 1 := mul_inv_cancel₀ (pow_ne_zero _ (zeta_ne_zero p))
        simp [hω1]
      · have hω_ne : ω ≠ 1 := by
          intro h1
          have heq : zeta p ^ r.val = zeta p ^ s.val := by
            have := congr_arg (· * zeta p ^ s.val) h1
            simpa [ω, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ (zeta_ne_zero p))] using this
          exact hrs (Fin.ext ((isPrimitiveRoot_zeta hp.pos).pow_inj r.isLt s.isLt heq))
        have hωp : ω ^ p = 1 := by
          calc ω ^ p = (zeta p ^ r.val) ^ p * ((zeta p ^ s.val) ^ p)⁻¹ := by
                rw [mul_pow, inv_pow]
            _ = (zeta p ^ p) ^ r.val * ((zeta p ^ p) ^ s.val)⁻¹ := by
                rw [pow_right_comm (zeta p) r.val p, pow_right_comm (zeta p) s.val p]
            _ = 1 := by rw [zeta_pow_self, one_pow, one_pow, inv_one, mul_one]
        have hgeom : (ω - 1) * ∑ t : Fin p, ω ^ t.val = ω ^ p - 1 := by
          rw [Fin.sum_univ_eq_sum_range (fun k => ω ^ k), mul_comm]
          exact geom_sum_mul ω p
        rw [hωp, sub_self] at hgeom
        exact (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hω_ne)
    have hRHS : ∑ r : Fin p, ∑ t : Fin p,
        c r * (zeta p ^ (t.val * r.val) * (zeta p ^ (t.val * s.val))⁻¹) = (p : ℂ) * c s := by
      calc ∑ r : Fin p, ∑ t : Fin p,
            c r * (zeta p ^ (t.val * r.val) * (zeta p ^ (t.val * s.val))⁻¹)
          = ∑ r : Fin p, c r * ∑ t : Fin p,
            (zeta p ^ (t.val * r.val) * (zeta p ^ (t.val * s.val))⁻¹) := by
              apply Finset.sum_congr rfl; intro r _; rw [← Finset.mul_sum]
        _ = ∑ r : Fin p, c r * (if r = s then (p : ℂ) else 0) :=
              Finset.sum_congr rfl fun r _ => by rw [hortho r]
        _ = (p : ℂ) * c s := by simp [mul_comm]
    exact hRHS.symm.trans hLHS
  intro r s
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  exact mul_left_cancel₀ hp_ne ((hsum_all r).trans (hsum_all s).symm)

/-- **Prime-coset descent for minimal vanishing sums**:
Let $p$ be prime, $M > 0$ with $\gcd(p, M) = 1$, and let $\xi : \mathrm{Fin}\,n \to \mathbb{C}$
be a minimal vanishing sum with $\xi_i^{p M} = 1$ for all $i$.
Factor each $\xi_i = \zeta_p^{r(i)} w_i$ with $r(i) \in \mathrm{Fin}\,p$ and $w_i^M = 1$.
Then EITHER:
1. All $r(i)$ are equal (so rotating by $\zeta_p^{-r_0}$ lowers the exponent to $M$), OR
2. Every residue $r \in \mathrm{Fin}\,p$ occurs at least once, and all $p$ fiber sums
   $S_r = \sum_{i : r(i) = r} w_i$ are equal (and nonzero!). -/
theorem minimalVanishing_prime_coset_descent {p M n : ℕ} (hp : p.Prime) (hM : 0 < M)
    (hcop : Nat.Coprime p M) {ξ : Fin n → ℂ} (hmin : rootsOfUnity.IsMinimalVanishingRootSum ξ)
    (hpow : ∀ i : Fin n, ξ i ^ (p * M) = 1) :
    ∃ (r : Fin n → Fin p) (w : Fin n → ℂ),
      (∀ i, w i ^ M = 1 ∧ ξ i = zeta p ^ (r i).val * w i) ∧
      ((∀ i j, r i = r j) ∨
        ((∀ a : Fin p, (Finset.univ.filter fun i => r i = a).Nonempty) ∧
         (∀ a b : Fin p,
            ∑ i ∈ Finset.univ.filter (fun i => r i = a), w i =
            ∑ i ∈ Finset.univ.filter (fun i => r i = b), w i))) := by
  have : NeZero M := ⟨hM.ne'⟩
  have hfac := fun i => existsUnique_root_mul_of_coprime hp.pos hM hcop (hpow i)
  choose r hr_spec _ using hfac
  choose w hw_pow hw_eq using hr_spec
  refine ⟨r, w, fun i => ⟨hw_pow i, hw_eq i⟩, ?_⟩
  -- Define fiber sums `c a = ∑_{i : r i = a} w i ∈ ℚ(ζ_M)`.
  let c : Fin p → ℂ := fun a => ∑ i ∈ Finset.univ.filter (fun i => r i = a), w i
  have hc_mem : ∀ a, c a ∈ Complex.cyclotomicIntermediateField M := fun a =>
    sum_mem fun i _ => Complex.mem_cyclotomicIntermediateField_of_pow_eq_one (hw_pow i)
  have hsum_c : ∑ a : Fin p, c a * zeta p ^ a.val = 0 := by
    have hsplit : ∑ i : Fin n, ξ i = ∑ a : Fin p, c a * zeta p ^ a.val := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := r) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)]
      apply Finset.sum_congr rfl
      intro a _
      simp only [c, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      have hria : r i = a := (Finset.mem_filter.mp hi).2
      rw [hw_eq i, hria, mul_comm]
    exact hsplit.symm.trans hmin.isVanishingRootSum.sum_eq_zero
  have hall_eq : ∀ a b : Fin p, c a = c b :=
    eq_of_sum_mul_zeta_prime_eq_zero hp hM hcop hc_mem hsum_c
  by_cases hfull : ∀ a : Fin p, (Finset.univ.filter fun i => r i = a).Nonempty
  · exact Or.inr ⟨hfull, hall_eq⟩
  · left
    push Not at hfull
    rcases hfull with ⟨a₀, ha₀⟩
    have hca₀ : c a₀ = 0 := by simp [c, ha₀]
    have hczero : ∀ a : Fin p, c a = 0 := fun a => (hall_eq a a₀).trans hca₀
    -- Every fiber `F_a` has vanishing `ξ`-sum, so by minimality any nonempty fiber is `univ`!
    intro i j
    let Fa : Finset (Fin n) := Finset.univ.filter fun k => r k = r i
    have hFa_ne : Fa.Nonempty := ⟨i, by simp [Fa]⟩
    have hFa_sum : ∑ k ∈ Fa, ξ k = 0 := by
      have : ∑ k ∈ Fa, ξ k = zeta p ^ (r i).val * c (r i) := by
        simp only [Fa, c, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k hk
        rw [hw_eq k, (Finset.mem_filter.mp hk).2]
      rw [this, hczero (r i), mul_zero]
    have hFa_univ : Fa = Finset.univ := hmin.eq_univ_of_sum_eq_zero hFa_ne hFa_sum
    have hj_mem : j ∈ Fa := by rw [hFa_univ]; exact Finset.mem_univ j
    exact (Finset.mem_filter.mp hj_mem).2.symm

/-! ### 3. Classification of primitive vanishing sums for small conductors ($N \mid 2, 6, 30$) -/

/-- Two tuples represent the same multiset of complex numbers up to rotation by a root of unity
and permutation of indices. -/
def EqUpToRotPerm {n m : ℕ} (ξ : Fin n → ℂ) (η : Fin m → ℂ) : Prop :=
  ∃ (ρ : ℂ) (σ : Fin n ≃ Fin m), IsRootOfUnity ρ ∧ ∀ i, ρ * ξ i = η (σ i)

lemma eqUpToRotPerm_iff {n m : ℕ} {ξ : Fin n → ℂ} {η : Fin m → ℂ} :
    EqUpToRotPerm ξ η ↔
      ∃ (ρ : ℂ) (σ : Fin n ≃ Fin m), IsRootOfUnity ρ ∧ ∀ i, ρ * ξ i = η (σ i) := Iff.rfl

lemma eqUpToRotPerm_refl {n : ℕ} (ξ : Fin n → ℂ) : EqUpToRotPerm ξ ξ :=
  ⟨1, Equiv.refl _, isRootOfUnity_one, fun _ => one_mul _⟩

lemma eqUpToRotPerm_symm {n m : ℕ} {ξ : Fin n → ℂ} {η : Fin m → ℂ} (h : EqUpToRotPerm ξ η) :
    EqUpToRotPerm η ξ := by
  rcases h with ⟨ρ, σ, hρ, heq⟩
  refine ⟨ρ⁻¹, σ.symm, hρ.inv, fun i => ?_⟩
  have h1 := heq (σ.symm i)
  rw [Equiv.apply_symm_apply] at h1
  rw [← h1, ← mul_assoc, inv_mul_cancel₀ hρ.ne_zero, one_mul]

lemma eqUpToRotPerm_trans {n m k : ℕ} {ξ : Fin n → ℂ} {η : Fin m → ℂ} {θ : Fin k → ℂ}
    (h1 : EqUpToRotPerm ξ η) (h2 : EqUpToRotPerm η θ) : EqUpToRotPerm ξ θ := by
  rcases h1 with ⟨ρ₁, σ₁, hρ₁, heq₁⟩
  rcases h2 with ⟨ρ₂, σ₂, hρ₂, heq₂⟩
  refine ⟨ρ₂ * ρ₁, σ₁.trans σ₂, hρ₂.mul hρ₁, fun i => ?_⟩
  rw [mul_assoc, heq₁ i, heq₂ (σ₁ i)]
  rfl

lemma eqUpToRotPerm_of_multiset {n m : ℕ} {ξ : Fin n → ℂ} {η : Fin m → ℂ} {ρ : ℂ}
    (hρ : IsRootOfUnity ρ)
    (hm : (Finset.univ.val.map fun i => ρ * ξ i) = Finset.univ.val.map η) :
    EqUpToRotPerm ξ η := by
  classical
  have hcard : ∀ z : ℂ,
      (Finset.univ.filter fun i => ρ * ξ i = z).card =
      (Finset.univ.filter fun j => η j = z).card := by
    intro z
    have h1 := congr_arg (Multiset.count z) hm
    simp only [Multiset.count_map] at h1
    change Multiset.card (Multiset.filter (fun i => ρ * ξ i = z) Finset.univ.val) =
      Multiset.card (Multiset.filter (fun j => η j = z) Finset.univ.val)
    simpa [Multiset.countP_eq_card_filter, eq_comm] using h1
  have hbij : ∀ z : ℂ, Nonempty ({ i : Fin n // ρ * ξ i = z } ≃ { j : Fin m // η j = z }) := by
    intro z
    apply Fintype.card_eq.mp
    rw [Fintype.card_subtype, Fintype.card_subtype]
    exact hcard z
  let e : ∀ z : ℂ, { i : Fin n // ρ * ξ i = z } ≃ { j : Fin m // η j = z } :=
    fun z => Classical.choice (hbij z)
  have hsymm_cast : ∀ (x y : ℂ) (h : x = y) (b : { j : Fin m // η j = x }),
      ((e x).symm b).1 = ((e y).symm ⟨b.1, b.2.trans h⟩).1 := by
    rintro x _ rfl _; rfl
  have hfwd_cast : ∀ (x y : ℂ) (h : x = y) (a : { i : Fin n // ρ * ξ i = x }),
      (e x a).1 = (e y ⟨a.1, a.2.trans h⟩).1 := by
    rintro x _ rfl _; rfl
  let σ : Fin n ≃ Fin m :=
    { toFun := fun i => (e (ρ * ξ i) ⟨i, rfl⟩).1
      invFun := fun j => ((e (η j)).symm ⟨j, rfl⟩).1
      left_inv := fun i => by
        let j := (e (ρ * ξ i) ⟨i, rfl⟩).1
        have hz : η j = ρ * ξ i := (e (ρ * ξ i) ⟨i, rfl⟩).2
        have hstep := congr_arg Subtype.val ((e (ρ * ξ i)).symm_apply_apply ⟨i, rfl⟩)
        change ((e (η j)).symm ⟨j, rfl⟩).1 = i
        rw [hsymm_cast (η j) (ρ * ξ i) hz ⟨j, rfl⟩]
        exact hstep
      right_inv := fun j => by
        let i := ((e (η j)).symm ⟨j, rfl⟩).1
        have hz : ρ * ξ i = η j := ((e (η j)).symm ⟨j, rfl⟩).2
        have hstep := congr_arg Subtype.val ((e (η j)).apply_symm_apply ⟨j, rfl⟩)
        change (e (ρ * ξ i) ⟨i, rfl⟩).1 = j
        rw [hfwd_cast (ρ * ξ i) (η j) hz ⟨i, rfl⟩]
        exact hstep }
  exact ⟨ρ, σ, hρ, fun i => ((e (ρ * ξ i) ⟨i, rfl⟩).2).symm⟩

/-- In a minimal vanishing sum of 2nd roots of unity (`±1`), the length MUST be `2` (or `0`),
and when `n = 2` it is `{1, -1}` up to permutation. -/
lemma minimalVanishing_pow_two_cases {n : ℕ} {ξ : Fin n → ℂ}
    (hmin : rootsOfUnity.IsMinimalVanishingRootSum ξ) (hpow : ∀ i, ξ i ^ 2 = 1) (hn : 0 < n) :
    n = 2 ∧ EqUpToRotPerm ξ (![1, -1] : Fin 2 → ℂ) := by
  have h1m1 : ∀ i, ξ i = 1 ∨ ξ i = -1 := fun i => sq_eq_one_iff.mp (hpow i)
  have hex1 : ∃ i, ξ i = 1 := by
    by_contra hall
    push Not at hall
    have hm1 : ∀ i, ξ i = -1 := fun i => (h1m1 i).resolve_left (hall i)
    have hsum : ∑ i : Fin n, ξ i = -(n : ℂ) := by simp [hm1]
    rw [hmin.isVanishingRootSum.sum_eq_zero] at hsum
    have : (n : ℂ) = 0 := by linear_combination hsum
    exact hn.ne' (Nat.cast_eq_zero.mp this)
  have hexm1 : ∃ j, ξ j = -1 := by
    by_contra hall
    push Not at hall
    have h1 : ∀ i, ξ i = 1 := fun i => (h1m1 i).resolve_right (hall i)
    have hsum : ∑ i : Fin n, ξ i = (n : ℂ) := by simp [h1]
    rw [hmin.isVanishingRootSum.sum_eq_zero] at hsum
    exact hn.ne' (Nat.cast_eq_zero.mp hsum.symm)
  rcases hex1 with ⟨i, hi⟩
  rcases hexm1 with ⟨j, hj⟩
  have hij : i ≠ j := by intro h; rw [h, hj] at hi; norm_num at hi
  have hpair : ∑ k ∈ ({i, j} : Finset (Fin n)), ξ k = 0 := by
    rw [Finset.sum_pair hij, hi, hj]; ring
  have huniv : ({i, j} : Finset (Fin n)) = Finset.univ :=
    hmin.eq_univ_of_sum_eq_zero (Finset.insert_nonempty i {j}) hpair
  have hn2 : n = 2 := by
    have hcard := congr_arg Finset.card huniv
    rw [Finset.card_pair hij, Finset.card_univ, Fintype.card_fin] at hcard
    exact hcard.symm
  subst hn2
  refine ⟨rfl, ?_⟩
  let σ : Fin 2 ≃ Fin 2 := if i = 0 then Equiv.refl _ else Equiv.swap 0 1
  refine ⟨1, σ, isRootOfUnity_one, fun k => ?_⟩
  rw [one_mul]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [σ]

/-- No nonempty minimal vanishing sum of 1st roots of unity exists. -/
lemma not_minimalVanishing_pow_one {n : ℕ} {ξ : Fin n → ℂ}
    (hmin : rootsOfUnity.IsMinimalVanishingRootSum ξ) (hpow : ∀ i, ξ i ^ 1 = 1) (hn : 0 < n) :
    False := by
  have hsum : ∑ i : Fin n, ξ i = (n : ℂ) := by
    simp [show ∀ i, ξ i = 1 from fun i => by simpa using hpow i]
  rw [hmin.isVanishingRootSum.sum_eq_zero] at hsum
  exact hn.ne' (Nat.cast_eq_zero.mp hsum.symm)

/-- In a minimal vanishing sum of 6th roots of unity (`ξ i ^ 6 = 1`), the length is `2` or `3`! -/
lemma minimalVanishing_pow_six_cases {n : ℕ} {ξ : Fin n → ℂ}
    (hmin : rootsOfUnity.IsMinimalVanishingRootSum ξ) (hpow : ∀ i, ξ i ^ 6 = 1) (hn : 0 < n) :
    (n = 2 ∧ EqUpToRotPerm ξ (![1, -1] : Fin 2 → ℂ)) ∨
    (n = 3 ∧ EqUpToRotPerm ξ (![1, zeta 3, zeta 3 ^ 2] : Fin 3 → ℂ)) := by
  obtain ⟨r, w, hspec, hsingle | ⟨hfull, heq⟩⟩ :=
    minimalVanishing_prime_coset_descent (p := 3) (M := 2) (by decide) (by norm_num) (by decide)
      hmin (by simpa using hpow)
  · -- Single 3-coset: rotate by `(zeta 3 ^ (r ⟨0, hn⟩).val)⁻¹` to reduce to 2nd roots!
    let r₀ := r ⟨0, hn⟩
    let ρ : ℂ := (zeta 3 ^ r₀.val)⁻¹
    have hρ : IsRootOfUnity ρ := ((isRootOfUnity_zeta (by norm_num)).pow _).inv
    have hmin' : rootsOfUnity.IsMinimalVanishingRootSum (fun i => ρ * ξ i) :=
      hmin.mul_left (isRootOfUnity_iff_isOfFinOrder.mp hρ)
    have hpow2 : ∀ i, (ρ * ξ i) ^ 2 = 1 := by
      intro i
      have hr : r i = r₀ := hsingle i ⟨0, hn⟩
      have h1 : ρ * ξ i = w i := by
        rw [(hspec i).2, hr, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ (zeta_ne_zero 3)), one_mul]
      rw [h1]; exact (hspec i).1
    obtain ⟨hn2, hrot⟩ := minimalVanishing_pow_two_cases hmin' hpow2 hn
    left
    refine ⟨hn2, ?_⟩
    rcases hrot with ⟨ρ', σ, hρ', hσ⟩
    exact ⟨ρ' * ρ, σ, hρ'.mul hρ, fun i => by rw [mul_assoc]; exact hσ i⟩
  · -- All three 3-cosets nonempty with equal nonzero fiber sums in `ℤ` (sums of `±1`).
    -- Pick one `i_a` in each fiber with `w_{i_a} = ε`: those 3 elements sum to `0`!
    -- By minimality, those 3 elements are all of `Fin n`, so `n = 3`.
    let F : Fin 3 → Finset (Fin n) := fun a => Finset.univ.filter fun i => r i = a
    have hS_ne : ∑ i ∈ F 0, w i ≠ 0 := by
      intro h0
      have hsub : ∑ i ∈ F 0, ξ i = 0 := by
        have : ∑ i ∈ F 0, ξ i = zeta 3 ^ (0 : Fin 3).val * ∑ i ∈ F 0, w i := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i hi
          have hri : r i = 0 := (Finset.mem_filter.mp hi).2
          rw [(hspec i).2, hri]
        rw [this, h0, mul_zero]
      have huniv : F 0 = Finset.univ := hmin.eq_univ_of_sum_eq_zero (hfull 0) hsub
      obtain ⟨j, hj⟩ := hfull 1
      have hj0 : j ∈ F 0 := by rw [huniv]; exact Finset.mem_univ j
      have h01 : (0 : Fin 3) = 1 :=
        (Finset.mem_filter.mp hj0).2.symm.trans (Finset.mem_filter.mp hj).2
      exact absurd h01 (by decide)
    -- `∑_{i ∈ F 0} w i` is a nonzero integer (sum of `±1`s), so either `> 0` or `< 0`.
    have hw1m1 : ∀ i, w i = 1 ∨ w i = -1 := fun i => sq_eq_one_iff.mp (hspec i).1
    have hre_ne : (∑ i ∈ F 0, w i).re ≠ 0 := by
      intro hre
      apply hS_ne
      apply Complex.ext hre
      rw [Complex.im_sum]
      apply Finset.sum_eq_zero
      intro i _
      rcases hw1m1 i with h | h <;> simp [h]
    -- Choose sign `ε ∈ {1, -1}` matching the sign of `(∑_{i ∈ F 0} w i).re`.
    let ε : ℂ := if 0 < (∑ i ∈ F 0, w i).re then 1 else -1
    have hε_root : IsRootOfUnity ε := by
      dsimp only [ε]; split_ifs
      · exact isRootOfUnity_one
      · exact isRootOfUnity_neg_one
    have hex_in_fiber : ∀ a : Fin 3, ∃ i ∈ F a, w i = ε := by
      intro a
      by_contra hno
      push Not at hno
      have hall_opp : ∀ i ∈ F a, w i = -ε := by
        intro i hi
        have hni : w i ≠ ε := hno i hi
        dsimp only [ε] at hni ⊢
        by_cases hpos : 0 < (∑ i ∈ F 0, w i).re
        · simp only [hpos, ↓reduceIte] at hni ⊢
          exact (hw1m1 i).resolve_left hni
        · simp only [hpos, ↓reduceIte] at hni ⊢
          rw [neg_neg]
          exact (hw1m1 i).resolve_right hni
      have hsum_a : ∑ i ∈ F a, w i = -((F a).card : ℂ) * ε := by
        calc ∑ i ∈ F a, w i = ∑ _i ∈ F a, (-ε) := Finset.sum_congr rfl hall_opp
          _ = ((F a).card : ℂ) * (-ε) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ = -((F a).card : ℂ) * ε := by ring
      have hcard_pos : (0 : ℝ) < ((F a).card : ℝ) := by
        exact_mod_cast (hfull a).card_pos
      have heq0 : ∑ i ∈ F a, w i = ∑ i ∈ F 0, w i := heq a 0
      have hre := congr_arg Complex.re (heq0.symm.trans hsum_a)
      dsimp only [ε] at hre
      by_cases hpos : 0 < (∑ i ∈ F 0, w i).re
      · simp only [hpos, ↓reduceIte, mul_one, Complex.neg_re, Complex.natCast_re] at hre
        linarith
      · simp only [hpos, ↓reduceIte, mul_neg_one, neg_neg, Complex.natCast_re] at hre
        have hlt : (∑ i ∈ F 0, w i).re < 0 := lt_of_le_of_ne (not_lt.mp hpos) hre_ne
        linarith
    choose idx hidx_mem hidx_w using hex_in_fiber
    have hidx_r : ∀ a : Fin 3, r (idx a) = a := fun a => (Finset.mem_filter.mp (hidx_mem a)).2
    have hidx_inj : Function.Injective idx := by
      intro a b hab
      rw [← hidx_r a, ← hidx_r b, hab]
    have hsum3 : ∑ k ∈ (Finset.univ.image idx), ξ k = 0 := by
      rw [Finset.sum_image (fun a _ b _ h => hidx_inj h)]
      have hterm : ∀ a : Fin 3, ξ (idx a) = ε * zeta 3 ^ a.val := by
        intro a; rw [(hspec (idx a)).2, hidx_r a, hidx_w a, mul_comm]
      simp_rw [hterm, ← Finset.mul_sum]
      have hcyc3 : ∑ a : Fin 3, zeta 3 ^ a.val = 0 := by
        have hgeom : (zeta 3 - 1) * ∑ a : Fin 3, zeta 3 ^ a.val = zeta 3 ^ 3 - 1 := by
          rw [Fin.sum_univ_eq_sum_range (fun k => zeta 3 ^ k), mul_comm]
          exact geom_sum_mul (zeta 3) 3
        rw [zeta_pow_self, sub_self] at hgeom
        have hne1 : zeta 3 ≠ 1 := by
          intro h1
          have := (isPrimitiveRoot_zeta (by norm_num : 0 < 3)).pow_eq_one_iff_dvd 1 |>.mp
            (by simpa using h1)
          norm_num at this
        exact (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hne1)
      rw [hcyc3, mul_zero]
    have huniv : Finset.univ.image idx = Finset.univ :=
      hmin.eq_univ_of_sum_eq_zero ⟨idx 0, Finset.mem_image_of_mem idx (Finset.mem_univ 0)⟩ hsum3
    have hn3 : n = 3 := by
      have hcard := congr_arg Finset.card huniv
      rw [Finset.card_image_of_injective _ hidx_inj, Finset.card_univ, Finset.card_univ,
        Fintype.card_fin, Fintype.card_fin] at hcard
      exact hcard.symm
    subst hn3
    right
    refine ⟨rfl, ?_⟩
    let σ : Equiv.Perm (Fin 3) := (Equiv.ofBijective idx
      ((Fintype.bijective_iff_injective_and_card idx).mpr ⟨hidx_inj, rfl⟩)).symm
    refine ⟨ε⁻¹, σ, hε_root.inv, fun i => ?_⟩
    have hi_eq : idx (σ i) = i := (Equiv.ofBijective idx _).apply_symm_apply i
    have hξi : ξ i = ε * zeta 3 ^ (σ i).val := by
      calc ξ i = ξ (idx (σ i)) := by rw [hi_eq]
        _ = zeta 3 ^ (r (idx (σ i))).val * w (idx (σ i)) := (hspec (idx (σ i))).2
        _ = ε * zeta 3 ^ (σ i).val := by rw [hidx_r (σ i), hidx_w (σ i), mul_comm]
    rw [hξi, ← mul_assoc, inv_mul_cancel₀ hε_root.ne_zero, one_mul]
    generalize hx : σ i = x
    fin_cases x <;> simp

/-- **Immediate consequence**: There is NO primitive vanishing sum of length 4! -/
theorem not_minimalVanishing_four (ξ : Fin 4 → ℂ) :
    ¬ rootsOfUnity.IsMinimalVanishingRootSum ξ := by
  intro hmin
  obtain ⟨ρ, hρ_fin, hρ_ne, hpow⟩ := rootsOfUnity.exists_rotation_pow_primorial_eq_one hmin
  have hprim4 : primorial 4 = 6 := by decide
  rw [hprim4] at hpow
  have hmin' : rootsOfUnity.IsMinimalVanishingRootSum (fun i => ρ * ξ i) :=
    hmin.mul_left hρ_fin
  rcases minimalVanishing_pow_six_cases hmin' hpow (by norm_num) with ⟨h, _⟩ | ⟨h, _⟩ <;> omega

/-! ### 4. Helper lemmas for $6$-th and $30$-th root sums equal to $1$ -/

/-- A nonempty sum of $m$ 6th roots of unity that equals $1$ with no proper vanishing subsum
must be either $1$ ($m = 1$) or $\zeta_6 + \zeta_6^5 = -\zeta_3 - \zeta_3^2$ ($m = 2$). -/
lemma sum_pow_six_eq_one_cases {m : ℕ} {w : Fin m → ℂ} (hpow : ∀ i, w i ^ 6 = 1)
    (hsum : ∑ i, w i = 1)
    (hno_van : ∀ s : Finset (Fin m), s.Nonempty → ∑ i ∈ s, w i ≠ 0) :
    (m = 1 ∧ ∀ i, w i = 1) ∨
    (m = 2 ∧ ∃ σ : Fin m ≃ Fin 2, ∀ i, w i = ![zeta 6, zeta 6 ^ 5] (σ i)) := by
  let v : Fin (m + 1) → ℂ := Fin.cons (-1) w
  have hv_pow : ∀ j : Fin (m + 1), v j ^ 6 = 1 := by
    intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · change (-1 : ℂ) ^ 6 = 1; norm_num
    · exact hpow i
  have hv_min : rootsOfUnity.IsMinimalVanishingRootSum v := by
    rw [rootsOfUnity.isMinimalVanishingRootSum_iff, rootsOfUnity.isVanishingRootSum_iff]
    refine ⟨⟨fun j => isRootOfUnity_iff_isOfFinOrder.mp
      (isRootOfUnity_iff.mpr ⟨6, by norm_num, hv_pow j⟩), ?_⟩, ?_⟩
    · rw [Fin.sum_univ_succ]; change (-1 : ℂ) + ∑ i, w i = 0; rw [hsum]; ring
    · intro s hs hne hsum_s
      by_cases h0 : (0 : Fin (m + 1)) ∈ s
      · let s' : Finset (Fin m) := Finset.univ.filter fun i => i.succ ∉ s
        have hs'_ne : s'.Nonempty := by
          have hc : sᶜ.Nonempty := by
            rw [Finset.nonempty_iff_ne_empty, ne_eq, Finset.compl_eq_empty_iff]; exact hne
          rcases hc with ⟨j, hj⟩
          have hj_ne0 : j ≠ 0 := by intro h; exact (Finset.mem_compl.mp hj) (h ▸ h0)
          obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.mpr hj_ne0
          exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, Finset.mem_compl.mp hj⟩⟩
        have hs'_sum : ∑ i ∈ s', w i = 0 := by
          have hcomp_sum : ∑ j ∈ sᶜ, v j = 0 := by
            have htot := Finset.sum_add_sum_compl s v
            rw [hsum_s, zero_add] at htot
            have hv0 : ∑ j : Fin (m + 1), v j = 0 := by
              rw [Fin.sum_univ_succ]; change (-1 : ℂ) + ∑ i, w i = 0; rw [hsum]; ring
            exact htot.trans hv0
          rw [← hcomp_sum]
          refine Finset.sum_bij (fun i _ => i.succ) ?_ ?_ ?_ ?_
          · intro i hi; exact Finset.mem_compl.mpr (Finset.mem_filter.mp hi).2
          · intro _ _ _ _ h; exact Fin.succ_injective _ h
          · intro j hj
            have hj_ne0 : j ≠ 0 := by intro h; exact (Finset.mem_compl.mp hj) (h ▸ h0)
            obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.mpr hj_ne0
            exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, Finset.mem_compl.mp hj⟩, rfl⟩
          · intro i _; rfl
        exact hno_van s' hs'_ne hs'_sum
      · let s' : Finset (Fin m) := Finset.univ.filter fun i => i.succ ∈ s
        have hs'_ne : s'.Nonempty := by
          rcases hs with ⟨j, hj⟩
          have hj_ne0 : j ≠ 0 := by intro h; exact h0 (h ▸ hj)
          obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.mpr hj_ne0
          exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hj⟩⟩
        have hs'_sum : ∑ i ∈ s', w i = 0 := by
          rw [← hsum_s]
          refine Finset.sum_bij (fun i _ => i.succ) ?_ ?_ ?_ ?_
          · intro i hi; exact (Finset.mem_filter.mp hi).2
          · intro _ _ _ _ h; exact Fin.succ_injective _ h
          · intro j hj
            have hj_ne0 : j ≠ 0 := by intro h; exact h0 (h ▸ hj)
            obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.mpr hj_ne0
            exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hj⟩, rfl⟩
          · intro i _; rfl
        exact hno_van s' hs'_ne hs'_sum
  rcases minimalVanishing_pow_six_cases hv_min hv_pow (Nat.succ_pos m) with
    ⟨hm1, _⟩ | ⟨hm2, ⟨ρ, σ, hρ, hσ⟩⟩
  · left
    have hm : m = 1 := by omega
    subst hm
    refine ⟨rfl, fun i => ?_⟩
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    simpa using hsum
  · right
    have hm : m = 2 := by omega
    subst hm
    refine ⟨rfl, ?_⟩
    -- We have `ρ * (-1) = ![1, ζ_3, ζ_3^2] (σ 0)`, so `ρ = -![1, ζ_3, ζ_3^2] (σ 0)`.
    -- Thus the other two entries `w 0, w 1` are `-ρ⁻¹ * ![1, ζ_3, ζ_3^2] (σ 1), (σ 2)`,
    -- which are `{-ζ_3, -ζ_3^2} = {ζ_6, ζ_6^5}`!
    have hζ6_eq1 : -(zeta 3) = zeta 6 ^ 5 := by
      rw [zeta_def_of_ne_zero (by norm_num), zeta_def_of_ne_zero (by norm_num),
        ← Complex.exp_nat_mul]
      have hneg1 : (-1 : ℂ) = Complex.exp (Real.pi * Complex.I) := Complex.exp_pi_mul_I.symm
      calc -(Complex.exp (2 * Real.pi * Complex.I / (3 : ℕ)))
          = (-1 : ℂ) * Complex.exp (2 * Real.pi * Complex.I / (3 : ℕ)) := by ring
        _ = Complex.exp (Real.pi * Complex.I + 2 * Real.pi * Complex.I / (3 : ℕ)) := by
            rw [hneg1, ← Complex.exp_add]
        _ = Complex.exp ((5 : ℕ) * (2 * Real.pi * Complex.I / (6 : ℕ))) := by
            congr 1; push_cast; ring
    have hζ6_eq2 : -(zeta 3 ^ 2) = zeta 6 := by
      rw [zeta_def_of_ne_zero (by norm_num), zeta_def_of_ne_zero (by norm_num),
        ← Complex.exp_nat_mul]
      have hneg1 : (-1 : ℂ) = Complex.exp (Real.pi * Complex.I) := Complex.exp_pi_mul_I.symm
      calc -(Complex.exp ((2 : ℕ) * (2 * Real.pi * Complex.I / (3 : ℕ))))
          = (-1 : ℂ) * Complex.exp ((2 : ℕ) * (2 * Real.pi * Complex.I / (3 : ℕ))) := by ring
        _ = Complex.exp (Real.pi * Complex.I +
              (2 : ℕ) * (2 * Real.pi * Complex.I / (3 : ℕ))) := by
            rw [hneg1, ← Complex.exp_add]
        _ = Complex.exp (2 * Real.pi * Complex.I / (6 : ℕ) + 2 * Real.pi * Complex.I) := by
            congr 1; push_cast; ring
        _ = Complex.exp (2 * Real.pi * Complex.I / (6 : ℕ)) := by
            rw [Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    have h0 := hσ 0
    have h1 := hσ 1
    have h2 := hσ 2
    change ρ * (-1) = ![1, zeta 3, zeta 3 ^ 2] (σ 0) at h0
    change ρ * w 0 = ![1, zeta 3, zeta 3 ^ 2] (σ 1) at h1
    change ρ * w 1 = ![1, zeta 3, zeta 3 ^ 2] (σ 2) at h2
    have h01 : σ 0 ≠ σ 1 := fun h => absurd (σ.injective h) (by decide)
    have h02 : σ 0 ≠ σ 2 := fun h => absurd (σ.injective h) (by decide)
    have h12 : σ 1 ≠ σ 2 := fun h => absurd (σ.injective h) (by decide)
    have hζ3_cube : zeta 3 ^ 3 = 1 := zeta_pow_self 3
    have hζ3_ne : zeta 3 ≠ 0 := zeta_ne_zero 3
    -- Solve for `(w 0, w 1)` by cases on `(σ 0, σ 1, σ 2) : Fin 3 × Fin 3 × Fin 3`!
    have hcases : (w 0 = zeta 6 ∧ w 1 = zeta 6 ^ 5) ∨ (w 0 = zeta 6 ^ 5 ∧ w 1 = zeta 6) := by
      have hρ_eq : ρ = -![1, zeta 3, zeta 3 ^ 2] (σ 0) := by linear_combination -h0
      have hsolve : ∀ (i : Fin 2), w i = -((![1, zeta 3, zeta 3 ^ 2] (σ 0))⁻¹ *
          ![1, zeta 3, zeta 3 ^ 2] (σ i.succ)) := by
        intro i
        have hi := hσ i.succ
        change ρ * w i = ![1, zeta 3, zeta 3 ^ 2] (σ i.succ) at hi
        have hne : ![1, zeta 3, zeta 3 ^ 2] (σ 0) ≠ 0 := by
          generalize hx : σ 0 = x
          fin_cases x <;> simp [hζ3_ne]
        rw [hρ_eq] at hi
        apply mul_left_cancel₀ (neg_ne_zero.mpr hne)
        rw [hi]
        field_simp [hne]
      have hw0 : w 0 = -((![1, zeta 3, zeta 3 ^ 2] (σ 0))⁻¹ * ![1, zeta 3, zeta 3 ^ 2] (σ 1)) :=
        hsolve 0
      have hw1 : w 1 = -((![1, zeta 3, zeta 3 ^ 2] (σ 0))⁻¹ * ![1, zeta 3, zeta 3 ^ 2] (σ 2)) :=
        hsolve 1
      have hinv1 : (zeta 3)⁻¹ = zeta 3 ^ 2 :=
        (eq_inv_of_mul_eq_one_right (show zeta 3 * zeta 3 ^ 2 = 1 by
          calc zeta 3 * zeta 3 ^ 2 = zeta 3 ^ 3 := by ring
            _ = 1 := hζ3_cube)).symm
      have hinv2 : (zeta 3 ^ 2)⁻¹ = zeta 3 :=
        (eq_inv_of_mul_eq_one_right (show zeta 3 ^ 2 * zeta 3 = 1 by
          calc zeta 3 ^ 2 * zeta 3 = zeta 3 ^ 3 := by ring
            _ = 1 := hζ3_cube)).symm
      have hz4 : -(zeta 3 ^ 2) ^ 2 = zeta 6 ^ 5 := by
        calc -(zeta 3 ^ 2) ^ 2 = -(zeta 3 ^ 3 * zeta 3) := by ring
          _ = -(zeta 3) := by rw [hζ3_cube, one_mul]
          _ = zeta 6 ^ 5 := hζ6_eq1
      have hv0 : (![1, zeta 3, zeta 3 ^ 2] : Fin 3 → ℂ) 0 = 1 := rfl
      have hv1 : (![1, zeta 3, zeta 3 ^ 2] : Fin 3 → ℂ) 1 = zeta 3 := rfl
      have hv2 : (![1, zeta 3, zeta 3 ^ 2] : Fin 3 → ℂ) 2 = zeta 3 ^ 2 := rfl
      generalize ha : σ 0 = a at h01 h02 hw0 hw1
      generalize hb : σ 1 = b at h01 h12 hw0 hw1
      generalize hc : σ 2 = c at h02 h12 hw0 hw1
      fin_cases a <;> fin_cases b <;> fin_cases c
      all_goals try exact absurd rfl h01
      all_goals try exact absurd rfl h02
      all_goals try exact absurd rfl h12
      all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hv0, hv1, hv2,
        inv_one, one_mul, mul_one, ← sq, hinv1, hinv2] at hw0 hw1
      · right; exact ⟨by rw [hw0, hζ6_eq1], by rw [hw1, hζ6_eq2]⟩
      · left; exact ⟨by rw [hw0, hζ6_eq2], by rw [hw1, hζ6_eq1]⟩
      · left; exact ⟨by rw [hw0, hζ6_eq2], by rw [hw1, hz4]⟩
      · right; exact ⟨by rw [hw0, hz4], by rw [hw1, hζ6_eq2]⟩
      · right; exact ⟨by rw [hw0, hζ6_eq1], by rw [hw1, hζ6_eq2]⟩
      · left; exact ⟨by rw [hw0, hζ6_eq2], by rw [hw1, hζ6_eq1]⟩
    rcases hcases with ⟨h0', h1'⟩ | ⟨h0', h1'⟩
    · refine ⟨Equiv.refl _, fun i => ?_⟩
      fin_cases i <;> simp [h0', h1']
    · refine ⟨Equiv.swap 0 1, fun i => ?_⟩
      fin_cases i <;> simp [h0', h1']

/-- Helper: there are NO two distinct ways to write a sum of 2 6th roots (not cancelling and not
equal to a single 6th root) as a sum of 2 6th roots, i.e., if `u₁ + u₂ = v₁ + v₂` with 6th roots
and `u₁ + u₂ ≠ 0` and `¬ IsRootOfUnity (u₁ + u₂)`, then `{u₁, u₂} = {v₁, v₂}` as multisets! -/
lemma sum_two_pow_six_unique {u₁ u₂ v₁ v₂ : ℂ}
    (hu₁ : u₁ ^ 6 = 1) (hu₂ : u₂ ^ 6 = 1) (hv₁ : v₁ ^ 6 = 1) (hv₂ : v₂ ^ 6 = 1)
    (hne0 : u₁ + u₂ ≠ 0) (heq : u₁ + u₂ = v₁ + v₂) :
    (u₁ = v₁ ∧ u₂ = v₂) ∨ (u₁ = v₂ ∧ u₂ = v₁) := by
  -- `u₁ + u₂ + (-v₁) + (-v₂) = 0` is a vanishing sum of length 4!
  -- By `not_minimalVanishing_four` (and `isVanishingRootSum_iff_exists_partition`), it has a proper
  -- nonempty vanishing subsum! Since 1-term and 3-term sums can't leave a 1-term sum, it MUST
  -- split into TWO 2-term vanishing sums!
  let ξ : Fin 4 → ℂ := ![u₁, u₂, -v₁, -v₂]
  have hvan : rootsOfUnity.IsVanishingRootSum ξ := by
    rw [rootsOfUnity.isVanishingRootSum_iff]
    refine ⟨fun i => ?_, ?_⟩
    · fin_cases i
      · exact isRootOfUnity_iff_isOfFinOrder.mp (isRootOfUnity_iff.mpr ⟨6, by norm_num, hu₁⟩)
      · exact isRootOfUnity_iff_isOfFinOrder.mp (isRootOfUnity_iff.mpr ⟨6, by norm_num, hu₂⟩)
      · exact isRootOfUnity_iff_isOfFinOrder.mp
          (IsRootOfUnity.neg (isRootOfUnity_iff.mpr ⟨6, by norm_num, hv₁⟩))
      · exact isRootOfUnity_iff_isOfFinOrder.mp
          (IsRootOfUnity.neg (isRootOfUnity_iff.mpr ⟨6, by norm_num, hv₂⟩))
    · rw [Fin.sum_univ_four]; simp [ξ]; linear_combination heq
  have hnotmin : ¬ rootsOfUnity.IsMinimalVanishingRootSum ξ := not_minimalVanishing_four ξ
  rw [rootsOfUnity.isMinimalVanishingRootSum_iff] at hnotmin
  push Not at hnotmin
  obtain ⟨s, hs_ne, hs_notuniv, hs_sum⟩ := hnotmin hvan
  have hcard_ne1 : ∀ t : Finset (Fin 4), t.card = 1 → ∑ i ∈ t, ξ i ≠ 0 := by
    intro t ht
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp ht
    rw [Finset.sum_singleton]
    exact (isRootOfUnity_iff_isOfFinOrder.mpr (hvan.isOfFinOrder i)).ne_zero
  have hcard_ne3 : ∀ t : Finset (Fin 4), t.card = 3 → ∑ i ∈ t, ξ i ≠ 0 := by
    intro t ht htsum
    have hcsum : ∑ i ∈ tᶜ, ξ i = 0 := by
      have htot := Finset.sum_add_sum_compl t ξ
      rw [htsum, zero_add, hvan.sum_eq_zero] at htot
      exact htot
    have hccard : tᶜ.card = 1 := by
      have := Finset.card_compl t; rw [Fintype.card_fin, ht] at this; omega
    exact hcard_ne1 tᶜ hccard hcsum
  have hscard : s.card = 2 := by
    have h1 : 1 ≤ s.card := Finset.one_le_card.mpr hs_ne
    have h3 : s.card ≤ 3 := by
      have hlt : s.card < 4 := by
        calc s.card < (Finset.univ : Finset (Fin 4)).card :=
              Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hs_notuniv)
          _ = 4 := Fintype.card_fin 4
      omega
    have hne1 : s.card ≠ 1 := fun h => hcard_ne1 s h hs_sum
    have hne3 : s.card ≠ 3 := fun h => hcard_ne3 s h hs_sum
    omega
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hscard
  rw [Finset.sum_pair hab] at hs_sum
  have hξ0 : ξ 0 = u₁ := rfl
  have hξ1 : ξ 1 = u₂ := rfl
  have hξ2 : ξ 2 = -v₁ := rfl
  have hξ3 : ξ 3 = -v₂ := rfl
  fin_cases a <;> fin_cases b
  all_goals try exact absurd rfl hab
  all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hξ0, hξ1, hξ2, hξ3] at hs_sum
  · exact absurd hs_sum hne0
  · left; exact ⟨by linear_combination hs_sum, by linear_combination heq - hs_sum⟩
  · right; exact ⟨by linear_combination hs_sum, by linear_combination heq - hs_sum⟩
  · exact absurd (by linear_combination hs_sum) hne0
  · right; exact ⟨by linear_combination heq - hs_sum, by linear_combination hs_sum⟩
  · left; exact ⟨by linear_combination heq - hs_sum, by linear_combination hs_sum⟩
  · left; exact ⟨by linear_combination hs_sum, by linear_combination heq - hs_sum⟩
  · right; exact ⟨by linear_combination heq - hs_sum, by linear_combination hs_sum⟩
  · exact absurd (by linear_combination heq - hs_sum) hne0
  · right; exact ⟨by linear_combination hs_sum, by linear_combination heq - hs_sum⟩
  · left; exact ⟨by linear_combination heq - hs_sum, by linear_combination hs_sum⟩
  · exact absurd (by linear_combination heq - hs_sum) hne0

/-! ### 5. Parametric coset-split predicates and $N \mid 30$ classification -/

/-- Clean parametric representation of the $p = 5$ doubled-coset vanishing sums (`|S| = 5 + |D|`):
for `D : Finset (Fin 5)` with `D.card = k`, replace `ζ_5^a` by `ζ_5^a * (ζ_6 + ζ_6^5)` for `a ∈ D`
and keep `ζ_5^a` for `a ∉ D`. -/
def IsFiveCosetSplit {n : ℕ} (ξ : Fin n → ℂ) : Prop :=
  ∃ (D : Finset (Fin 5)) (ρ : ℂ), IsRootOfUnity ρ ∧
    (Finset.univ.val.map fun i => ρ * ξ i) =
      (D.val.map fun a => zeta 5 ^ a.val * zeta 6) +
      (D.val.map fun a => zeta 5 ^ a.val * zeta 6 ^ 5) +
      ((Finset.univ \ D).val.map fun a => zeta 5 ^ a.val)

lemma isFiveCosetSplit_iff {n : ℕ} {ξ : Fin n → ℂ} :
    IsFiveCosetSplit ξ ↔
      ∃ (D : Finset (Fin 5)) (ρ : ℂ), IsRootOfUnity ρ ∧
        (Finset.univ.val.map fun i => ρ * ξ i) =
          (D.val.map fun a => zeta 5 ^ a.val * zeta 6) +
          (D.val.map fun a => zeta 5 ^ a.val * zeta 6 ^ 5) +
          ((Finset.univ \ D).val.map fun a => zeta 5 ^ a.val) := Iff.rfl

/-- Clean parametric representation of the $p = 7$ doubled-coset vanishing sums (`|S| = 7 + |D|`):
for `D : Finset (Fin 7)`, replace `ζ_7^a` by `ζ_7^a * (ζ_6 + ζ_6^5)` for `a ∈ D`. -/
def IsSevenCosetSplit {n : ℕ} (ξ : Fin n → ℂ) : Prop :=
  ∃ (D : Finset (Fin 7)) (ρ : ℂ), IsRootOfUnity ρ ∧
    (Finset.univ.val.map fun i => ρ * ξ i) =
      (D.val.map fun a => zeta 7 ^ a.val * zeta 6) +
      (D.val.map fun a => zeta 7 ^ a.val * zeta 6 ^ 5) +
      ((Finset.univ \ D).val.map fun a => zeta 7 ^ a.val)

lemma isSevenCosetSplit_iff {n : ℕ} {ξ : Fin n → ℂ} :
    IsSevenCosetSplit ξ ↔
      ∃ (D : Finset (Fin 7)) (ρ : ℂ), IsRootOfUnity ρ ∧
        (Finset.univ.val.map fun i => ρ * ξ i) =
          (D.val.map fun a => zeta 7 ^ a.val * zeta 6) +
          (D.val.map fun a => zeta 7 ^ a.val * zeta 6 ^ 5) +
          ((Finset.univ \ D).val.map fun a => zeta 7 ^ a.val) := Iff.rfl

/-- Any minimal vanishing sum of 30th roots of unity of length $n \le 10$ ($n > 0$) is either:
- $n = 2$ (`{1, -1}`),
- $n = 3$ (`{1, ζ_3, ζ_3^2}`),
- or a `p = 5` split `IsFiveCosetSplit ξ` with `|D| = n - 5` and `0 ≤ |D| ≤ 4`! -/
lemma minimalVanishing_pow_thirty_cases {n : ℕ} {ξ : Fin n → ℂ}
    (hmin : rootsOfUnity.IsMinimalVanishingRootSum ξ) (hpow : ∀ i, ξ i ^ 30 = 1)
    (hn0 : 0 < n) (hn10 : n ≤ 10) :
    (n = 2 ∧ EqUpToRotPerm ξ (![1, -1] : Fin 2 → ℂ)) ∨
    (n = 3 ∧ EqUpToRotPerm ξ (![1, zeta 3, zeta 3 ^ 2] : Fin 3 → ℂ)) ∨
    (5 ≤ n ∧ n ≤ 9 ∧ IsFiveCosetSplit ξ) := by
  obtain ⟨r, w, hspec, hsingle | ⟨hfull, heq⟩⟩ :=
    minimalVanishing_prime_coset_descent (p := 5) (M := 6) (by decide) (by norm_num) (by decide)
      hmin (by simpa using hpow)
  · let r₀ := r ⟨0, hn0⟩
    let ρ : ℂ := (zeta 5 ^ r₀.val)⁻¹
    have hρ : IsRootOfUnity ρ := ((isRootOfUnity_zeta (by norm_num)).pow _).inv
    have hmin' : rootsOfUnity.IsMinimalVanishingRootSum (fun i => ρ * ξ i) :=
      hmin.mul_left (isRootOfUnity_iff_isOfFinOrder.mp hρ)
    have hpow6 : ∀ i, (ρ * ξ i) ^ 6 = 1 := by
      intro i
      have hr : r i = r₀ := hsingle i ⟨0, hn0⟩
      have h1 : ρ * ξ i = w i := by
        rw [(hspec i).2, hr, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ (zeta_ne_zero 5)), one_mul]
      rw [h1]; exact (hspec i).1
    rcases minimalVanishing_pow_six_cases hmin' hpow6 hn0 with
      ⟨hn2, ρ', σ, hρ', hσ⟩ | ⟨hn3, ρ', σ, hρ', hσ⟩
    · exact Or.inl ⟨hn2, ρ' * ρ, σ, hρ'.mul hρ, fun i => by rw [mul_assoc]; exact hσ i⟩
    · exact Or.inr (Or.inl ⟨hn3, ρ' * ρ, σ, hρ'.mul hρ, fun i => by rw [mul_assoc]; exact hσ i⟩)
  · -- All 5 fibers `F a = {i | r i = a}` are nonempty and have equal nonzero sum `α`!
    let F : Fin 5 → Finset (Fin n) := fun a => Finset.univ.filter fun i => r i = a
    have hcard_sum : ∑ a : Fin 5, (F a).card = n := by
      have h1 := Finset.card_eq_sum_card_fiberwise (f := r) (s := Finset.univ) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)
      simpa [F] using h1.symm
    have hcard_pos : ∀ a : Fin 5, 1 ≤ (F a).card := fun a => Finset.one_le_card.mpr (hfull a)
    have hn5 : 5 ≤ n := by
      calc 5 = ∑ _a : Fin 5, 1 := by simp
        _ ≤ ∑ a : Fin 5, (F a).card := Finset.sum_le_sum fun a _ => hcard_pos a
        _ = n := hcard_sum
    -- Every fiber `F a` has NO nonempty vanishing subsum (else that subsum is a proper vanishing
    -- subsum of `ξ`!).
    have hno_van : ∀ (a : Fin 5) (s : Finset (Fin n)), s ⊆ F a → s.Nonempty →
        ∑ i ∈ s, w i ≠ 0 := by
      intro a s hs hs_ne h0
      have hξ0 : ∑ i ∈ s, ξ i = 0 := by
        have : ∑ i ∈ s, ξ i = zeta 5 ^ a.val * ∑ i ∈ s, w i := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i hi
          rw [(hspec i).2, (Finset.mem_filter.mp (hs hi)).2]
        rw [this, h0, mul_zero]
      have huniv := hmin.eq_univ_of_sum_eq_zero hs_ne hξ0
      obtain ⟨b, hba⟩ : ∃ b : Fin 5, b ≠ a := by
        fin_cases a
        · exact ⟨1, by decide⟩
        · exact ⟨0, by decide⟩
        · exact ⟨0, by decide⟩
        · exact ⟨0, by decide⟩
        · exact ⟨0, by decide⟩
      obtain ⟨j, hj⟩ := hfull b
      have hjs : j ∈ s := by rw [huniv]; exact Finset.mem_univ j
      exact hba ((Finset.mem_filter.mp hj).2.symm.trans (Finset.mem_filter.mp (hs hjs)).2)
    -- Case split: either some fiber has card `1` (then rotating by `w i₀⁻¹` makes `α = 1`,
    -- and every fiber has card `1` or `2` with `w = {1}` or `{ζ_6, ζ_6^5}`!), OR all 5 fibers
    -- have card `2` (then by `sum_two_pow_six_unique`, every fiber is the SAME pair `{u₁, u₂}`,
    -- which splits into TWO 5-term vanishing sums, contradicting minimality!).
    by_cases hex1 : ∃ a : Fin 5, (F a).card = 1
    · rcases hex1 with ⟨a₀, ha₀⟩
      obtain ⟨i₀, hi₀_eq⟩ := Finset.card_eq_one.mp ha₀
      let α := w i₀
      have hα_pow : α ^ 6 = 1 := (hspec i₀).1
      have hα_root : IsRootOfUnity α := isRootOfUnity_iff.mpr ⟨6, by norm_num, hα_pow⟩
      have hα_sum : ∀ a : Fin 5, ∑ i ∈ F a, α⁻¹ * w i = 1 := by
        intro a
        have heq_a : ∑ i ∈ F a, w i = ∑ i ∈ F a₀, w i := heq a a₀
        rw [← Finset.mul_sum, heq_a, hi₀_eq, Finset.sum_singleton]
        exact inv_mul_cancel₀ hα_root.ne_zero
      -- Apply `sum_pow_six_eq_one_cases` to each fiber `F a`!
      have hfiber_cls : ∀ a : Fin 5,
          ((F a).card = 1 ∧ ∀ i ∈ F a, α⁻¹ * w i = 1) ∨
          ((F a).card = 2 ∧
            ((F a).val.map fun i => α⁻¹ * w i) = {zeta 6, zeta 6 ^ 5}) := by
        intro a
        let e : Fin (F a).card ≃ { i : Fin n // i ∈ F a } := (F a).equivFin.symm
        let wa : Fin (F a).card → ℂ := fun j => α⁻¹ * w (e j).1
        have hwa_pow : ∀ j, wa j ^ 6 = 1 := fun j => by
          rw [mul_pow, inv_pow, hα_pow, inv_one, one_mul]; exact (hspec (e j).1).1
        have hwa_sum : ∑ j, wa j = 1 := by
          rw [← hα_sum a]
          refine Finset.sum_bij (fun j _ => (e j).1) (fun j _ => (e j).2)
            (fun j₁ _ j₂ _ h => e.injective (Subtype.ext h))
            (fun i hi => ⟨e.symm ⟨i, hi⟩, Finset.mem_univ _, by simp⟩) (fun _ _ => rfl)
        have hwa_novan : ∀ s : Finset (Fin (F a).card), s.Nonempty → ∑ j ∈ s, wa j ≠ 0 := by
          intro s hs h0
          let s' : Finset (Fin n) := s.image (fun j => (e j).1)
          have hs'_sub : s' ⊆ F a := fun i hi => by
            rcases Finset.mem_image.mp hi with ⟨j, _, rfl⟩; exact (e j).2
          have hs'_ne : s'.Nonempty := hs.image _
          have hs'_sum : ∑ i ∈ s', w i = 0 := by
            have h1 : α⁻¹ * ∑ i ∈ s', w i = 0 := by
              rw [Finset.mul_sum, Finset.sum_image (fun j₁ _ j₂ _ h => e.injective (Subtype.ext h))]
              exact h0
            exact (mul_eq_zero.mp h1).resolve_left (inv_ne_zero hα_root.ne_zero)
          exact hno_van a s' hs'_sub hs'_ne hs'_sum
        rcases sum_pow_six_eq_one_cases hwa_pow hwa_sum hwa_novan with ⟨hc1, h1⟩ | ⟨hc2, σ, hσ⟩
        · left
          refine ⟨hc1, fun i hi => ?_⟩
          have := h1 (e.symm ⟨i, hi⟩)
          simpa [wa] using this
        · right
          refine ⟨hc2, ?_⟩
          have hval_eq : (F a).val.map (fun i => α⁻¹ * w i) =
              Finset.univ.val.map wa := by
            have hmap := Multiset.map_map (fun x : { i : Fin n // i ∈ F a } => α⁻¹ * w x.1) e
              (Finset.univ : Finset (Fin (F a).card)).val
            have he_val : Finset.univ.val.map (fun j => (e j).1) = (F a).val := by
              have h1 : Finset.univ.image (fun j => (e j).1) = F a := by
                ext i; simp only [Finset.mem_image, Finset.mem_univ, true_and]
                exact ⟨fun ⟨j, hj⟩ => hj ▸ (e j).2, fun hi => ⟨e.symm ⟨i, hi⟩, by simp⟩⟩
              conv_rhs => rw [← h1]
              exact (Finset.image_val_of_injOn (fun j₁ _ j₂ _ h =>
                e.injective (Subtype.ext h))).symm
            rw [← he_val, Multiset.map_map]; rfl
          rw [hval_eq]
          have hwa_eq : wa = fun j => ![zeta 6, zeta 6 ^ 5] (σ j) := funext hσ
          rw [hwa_eq]
          have hperm : Finset.univ.val.map (fun j => ![zeta 6, zeta 6 ^ 5] (σ j)) =
              Finset.univ.val.map (![zeta 6, zeta 6 ^ 5] : Fin 2 → ℂ) := by
            rw [show (fun j => (![zeta 6, zeta 6 ^ 5] : Fin 2 → ℂ) (σ j)) =
              (![zeta 6, zeta 6 ^ 5] : Fin 2 → ℂ) ∘ σ from rfl, ← Multiset.map_map]
            have hσ_univ : Finset.univ.val.map σ = (Finset.univ : Finset (Fin 2)).val := by
              have h1 : Finset.univ.image σ = Finset.univ :=
                Finset.image_univ_of_surjective σ.surjective
              conv_rhs => rw [← h1]
              exact (Finset.image_val_of_injOn (fun _ _ _ _ h => σ.injective h)).symm
            rw [hσ_univ]
          rw [hperm]
          have hfin2 : (Finset.univ : Finset (Fin 2)).val = {0, 1} := by decide
          rw [hfin2]; simp
      -- Let `D = { a : Fin 5 | (F a).card = 2 }`.
      let D : Finset (Fin 5) := Finset.univ.filter fun a => (F a).card = 2
      have hD_lt5 : D.card ≤ 4 := by
        have ha₀_not : a₀ ∉ D := by simp [D, ha₀]
        have hlt : D.card < 5 := by
          calc D.card < (Finset.univ : Finset (Fin 5)).card :=
                Finset.card_lt_card (Finset.ssubset_univ_iff.mpr fun h =>
                  ha₀_not (h ▸ Finset.mem_univ a₀))
            _ = 5 := Fintype.card_fin 5
        omega
      have hn_eq : n = 5 + D.card := by
        rw [← hcard_sum]
        have hsplit : ∑ a : Fin 5, (F a).card =
            ∑ a ∈ D, (F a).card + ∑ a ∈ Finset.univ \ D, (F a).card := by
          have := Finset.sum_sdiff (f := fun a => (F a).card) (Finset.subset_univ D)
          omega
        have hD2 : ∑ a ∈ D, (F a).card = 2 * D.card := by
          calc ∑ a ∈ D, (F a).card
              = ∑ _a ∈ D, 2 := Finset.sum_congr rfl fun a ha => (Finset.mem_filter.mp ha).2
            _ = 2 * D.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        have hDc1 : ∑ a ∈ Finset.univ \ D, (F a).card = 5 - D.card := by
          have hc1 : ∀ a ∈ Finset.univ \ D, (F a).card = 1 := fun a ha => by
            have hnot : (F a).card ≠ 2 := by simpa [D] using (Finset.mem_sdiff.mp ha).2
            exact (hfiber_cls a).resolve_right (fun h => hnot h.1) |>.1
          calc ∑ a ∈ Finset.univ \ D, (F a).card
              = ∑ _a ∈ Finset.univ \ D, 1 := Finset.sum_congr rfl hc1
            _ = (Finset.univ \ D).card := by simp
            _ = 5 - D.card := by
                rw [Finset.card_sdiff_of_subset (Finset.subset_univ D), Finset.card_univ,
                  Fintype.card_fin]
        omega
      right; right
      refine ⟨hn5, by omega, D, α⁻¹, hα_root.inv, ?_⟩
      -- Show the multiset equality fiber by fiber!
      have hpart : (Finset.univ : Finset (Fin n)).val =
          (Finset.univ : Finset (Fin 5)).val.bind (fun a => (F a).val) := by
        have hbi : (Finset.univ : Finset (Fin n)) = Finset.univ.disjiUnion F (fun a _ b _ hab => by
            change Disjoint (F a) (F b)
            rw [Finset.disjoint_left]
            intro i hia hib
            exact hab ((Finset.mem_filter.mp hia).2.symm.trans (Finset.mem_filter.mp hib).2)) := by
          ext i
          simp [F]
        rw [hbi]
        exact Finset.disjiUnion_val _ _ _
      rw [hpart, Multiset.map_bind]
      have hbind_eq : ∀ a : Fin 5,
          ((F a).val.map fun i => α⁻¹ * ξ i) =
            if a ∈ D then {zeta 5 ^ a.val * zeta 6, zeta 5 ^ a.val * zeta 6 ^ 5}
            else {zeta 5 ^ a.val} := by
        intro a
        have hstep : ((F a).val.map fun i => α⁻¹ * ξ i) =
            ((F a).val.map fun i => α⁻¹ * w i).map (fun z => zeta 5 ^ a.val * z) := by
          rw [Multiset.map_map]
          apply Multiset.map_congr rfl
          intro i hi
          have hria : r i = a := (Finset.mem_filter.mp (show i ∈ F a from hi)).2
          dsimp only [Function.comp_def]
          rw [(hspec i).2, hria]; ring
        rw [hstep]
        split_ifs with haD
        · have h2 : (F a).card = 2 := (Finset.mem_filter.mp haD).2
          have hcls := (hfiber_cls a).resolve_left (fun h => by omega)
          rw [hcls.2]; simp
        · have hnot2 : (F a).card ≠ 2 := by simpa [D] using haD
          have hcls := (hfiber_cls a).resolve_right (fun h => hnot2 h.1)
          obtain ⟨i, hi_eq⟩ := Finset.card_eq_one.mp hcls.1
          have hi_val : α⁻¹ * w i = 1 := hcls.2 i (hi_eq ▸ Finset.mem_singleton_self i)
          rw [hi_eq]; simp [hi_val]
      rw [Multiset.bind_congr (fun a _ => hbind_eq a)]
      -- Split `Finset.univ = D ∪ (Finset.univ \ D)`!
      have huniv_split : (Finset.univ : Finset (Fin 5)).val = D.val + (Finset.univ \ D).val := by
        have h1 : D.disjUnion (Finset.univ \ D) Finset.disjoint_sdiff = Finset.univ := by
          ext a; simp
        conv_lhs => rw [← h1]
        exact Finset.disjUnion_val _ _ _
      rw [huniv_split, Multiset.add_bind]
      have hb1 : D.val.bind (fun a => if a ∈ D then
              {zeta 5 ^ a.val * zeta 6, zeta 5 ^ a.val * zeta 6 ^ 5}
            else {zeta 5 ^ a.val}) =
          (D.val.map fun a => zeta 5 ^ a.val * zeta 6) +
          (D.val.map fun a => zeta 5 ^ a.val * zeta 6 ^ 5) := by
        have hcon : D.val.bind (fun a => if a ∈ D then
                {zeta 5 ^ a.val * zeta 6, zeta 5 ^ a.val * zeta 6 ^ 5}
              else {zeta 5 ^ a.val}) =
            D.val.bind (fun a => {zeta 5 ^ a.val * zeta 6} + {zeta 5 ^ a.val * zeta 6 ^ 5}) := by
          apply Multiset.bind_congr
          intro a ha
          simp only [Finset.mem_def.mpr ha, ↓reduceIte]
          rfl
        rw [hcon, Multiset.bind_add, Multiset.bind_singleton, Multiset.bind_singleton]
      have hb2 : (Finset.univ \ D).val.bind (fun a => if a ∈ D then
              {zeta 5 ^ a.val * zeta 6, zeta 5 ^ a.val * zeta 6 ^ 5}
            else {zeta 5 ^ a.val}) =
          (Finset.univ \ D).val.map fun a => zeta 5 ^ a.val := by
        have hcon : (Finset.univ \ D).val.bind (fun a => if a ∈ D then
                {zeta 5 ^ a.val * zeta 6, zeta 5 ^ a.val * zeta 6 ^ 5}
              else {zeta 5 ^ a.val}) =
            (Finset.univ \ D).val.bind (fun a => {zeta 5 ^ a.val}) := by
          apply Multiset.bind_congr
          intro a ha
          simp only [(Finset.mem_sdiff.mp (Finset.mem_def.mpr ha)).2, ↓reduceIte]
        rw [hcon, Multiset.bind_singleton]
      rw [hb1, hb2]
    · -- Every fiber has `card ≥ 2`, so since `∑ (F a).card = n ≤ 10`, all 5 fibers have `card = 2`.
      push Not at hex1
      have hge2 : ∀ a : Fin 5, 2 ≤ (F a).card := fun a => by
        have h1 := hcard_pos a; have hne := hex1 a; omega
      have hall2 : ∀ a : Fin 5, (F a).card = 2 := by
        intro a
        by_contra hne
        have hgt : 3 ≤ (F a).card := by have := hge2 a; omega
        have hsum_ge : 11 ≤ ∑ b : Fin 5, (F b).card := by
          have h1 : ∑ b ∈ Finset.univ.erase a, (F b).card ≥ 8 := by
            calc ∑ b ∈ Finset.univ.erase a, (F b).card
                ≥ ∑ _b ∈ Finset.univ.erase a, 2 := Finset.sum_le_sum fun b _ => hge2 b
              _ = 8 := by simp
          have htot := Finset.add_sum_erase Finset.univ (fun b => (F b).card) (Finset.mem_univ a)
          omega
        omega
      obtain ⟨i₀, j₀, hij₀, hF0⟩ := Finset.card_eq_two.mp (hall2 0)
      have hne0 : w i₀ + w j₀ ≠ 0 := by
        have h1 := hno_van 0 (F 0) (Finset.Subset.refl _) (hfull 0)
        rwa [hF0, Finset.sum_pair hij₀] at h1
      -- Case A: `(w i₀ + w j₀)^6 = 1`: every `F a` has `{ζ_6, ζ_6^5} * (w i₀ + w j₀)`.
      -- Case B: `¬ (w i₀ + w j₀)^6 = 1`: by `sum_two_pow_six_unique`, every `F a` contains `w i₀`.
      -- In both cases, there exist `u` and `k : Fin 5 → Fin n` with `k a ∈ F a` and `w (k a) = u`.
      have hex_const : ∃ (u : ℂ) (k : Fin 5 → Fin n), ∀ a : Fin 5, k a ∈ F a ∧ w (k a) = u := by
        by_cases hroot6 : (w i₀ + w j₀) ^ 6 = 1
        · let α := w i₀ + w j₀
          have hα_root : IsRootOfUnity α := isRootOfUnity_iff.mpr ⟨6, by norm_num, hroot6⟩
          have hex_a : ∀ a : Fin 5, ∃ k ∈ F a, w k = α * zeta 6 := by
            intro a
            obtain ⟨x, y, hxy, hFa⟩ := Finset.card_eq_two.mp (hall2 a)
            have hsum_a : α⁻¹ * w x + α⁻¹ * w y = 1 := by
              have h1 : w x + w y = α := by
                have heq_a : ∑ i ∈ F a, w i = ∑ i ∈ F 0, w i := heq a 0
                rwa [hFa, hF0, Finset.sum_pair hxy, Finset.sum_pair hij₀] at heq_a
              rw [← mul_add, h1, inv_mul_cancel₀ hα_root.ne_zero]
            let wa : Fin 2 → ℂ := ![α⁻¹ * w x, α⁻¹ * w y]
            have hwa_pow : ∀ t, wa t ^ 6 = 1 := fun t => by
              have hα6 : α ^ 6 = 1 := hroot6
              fin_cases t
              · simp [wa, mul_pow, inv_pow, hα6, (hspec x).1]
              · simp [wa, mul_pow, inv_pow, hα6, (hspec y).1]
            have hwa_sum : ∑ t : Fin 2, wa t = 1 := by rw [Fin.sum_univ_two]; exact hsum_a
            have hwa_novan : ∀ s : Finset (Fin 2), s.Nonempty → ∑ t ∈ s, wa t ≠ 0 := by
              intro s hs h0
              have hs_ne0 : s.card = 1 ∨ s.card = 2 := by
                have h1 := Finset.one_le_card.mpr hs
                have h2 : s.card ≤ 2 := by simpa using Finset.card_le_univ s
                omega
              rcases hs_ne0 with hc1 | hc2
              · obtain ⟨t, rfl⟩ := Finset.card_eq_one.mp hc1
                rw [Finset.sum_singleton] at h0
                exact (IsRootOfUnity.ne_zero (isRootOfUnity_iff.mpr ⟨6, by norm_num, hwa_pow t⟩)) h0
              · have : s = Finset.univ := Finset.eq_univ_of_card s (by simpa using hc2)
                rw [this, hwa_sum] at h0; exact one_ne_zero h0
            rcases sum_pow_six_eq_one_cases hwa_pow hwa_sum hwa_novan with ⟨hc, _⟩ | ⟨_, σ, hσ⟩
            · norm_num at hc
            · have hσ0 := hσ 0; have hσ1 := hσ 1
              have hne : σ 0 ≠ σ 1 := fun h => absurd (σ.injective h) (by decide)
              have hor : α⁻¹ * w x = zeta 6 ∨ α⁻¹ * w y = zeta 6 := by
                generalize hu : σ 0 = u at hσ0 hne
                generalize hv : σ 1 = v at hσ1 hne
                fin_cases u <;> fin_cases v <;> simp_all [wa]
              rcases hor with hx | hy
              · refine ⟨x, hFa ▸ Finset.mem_insert_self x {y}, ?_⟩
                rw [← hx, ← mul_assoc, mul_inv_cancel₀ hα_root.ne_zero, one_mul]
              · refine ⟨y, hFa ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y), ?_⟩
                rw [← hy, ← mul_assoc, mul_inv_cancel₀ hα_root.ne_zero, one_mul]
          choose k hk using hex_a
          exact ⟨α * zeta 6, k, hk⟩
        · have hex_a : ∀ a : Fin 5, ∃ k ∈ F a, w k = w i₀ := by
            intro a
            obtain ⟨x, y, hxy, hFa⟩ := Finset.card_eq_two.mp (hall2 a)
            have hsum_eq : w i₀ + w j₀ = w x + w y := by
              have heq_a : ∑ i ∈ F 0, w i = ∑ i ∈ F a, w i := heq 0 a
              rwa [hFa, hF0, Finset.sum_pair hxy, Finset.sum_pair hij₀] at heq_a
            rcases sum_two_pow_six_unique (hspec i₀).1 (hspec j₀).1 (hspec x).1 (hspec y).1
              hne0 hsum_eq with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact ⟨x, hFa ▸ Finset.mem_insert_self x {y}, h1.symm⟩
            · exact ⟨y, hFa ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y), h1.symm⟩
          choose k hk using hex_a
          exact ⟨w i₀, k, hk⟩
      rcases hex_const with ⟨u, k, hk⟩
      have hk_r : ∀ a : Fin 5, r (k a) = a := fun a => (Finset.mem_filter.mp (hk a).1).2
      have hk_inj : Function.Injective k := fun a b h => by rw [← hk_r a, ← hk_r b, h]
      have hsum5 : ∑ i ∈ Finset.univ.image k, ξ i = 0 := by
        rw [Finset.sum_image (fun a _ b _ h => hk_inj h)]
        have hterm : ∀ a : Fin 5, ξ (k a) = u * zeta 5 ^ a.val := by
          intro a; rw [(hspec (k a)).2, hk_r a, (hk a).2, mul_comm]
        simp_rw [hterm, ← Finset.mul_sum]
        have hcyc5 : ∑ a : Fin 5, zeta 5 ^ a.val = 0 := by
          have hgeom : (zeta 5 - 1) * ∑ a : Fin 5, zeta 5 ^ a.val = zeta 5 ^ 5 - 1 := by
            rw [Fin.sum_univ_eq_sum_range (fun j => zeta 5 ^ j), mul_comm]
            exact geom_sum_mul (zeta 5) 5
          rw [zeta_pow_self, sub_self] at hgeom
          have hne1 : zeta 5 ≠ 1 := by
            intro h1
            have := (isPrimitiveRoot_zeta (by norm_num : 0 < 5)).pow_eq_one_iff_dvd 1 |>.mp
              (by simpa using h1)
            norm_num at this
          exact (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hne1)
        rw [hcyc5, mul_zero]
      have huniv := hmin.eq_univ_of_sum_eq_zero
        ⟨k 0, Finset.mem_image_of_mem k (Finset.mem_univ 0)⟩ hsum5
      have hcard5 : n = 5 := by
        have h1 := congr_arg Finset.card huniv
        rw [Finset.card_image_of_injective _ hk_inj, Finset.card_univ, Finset.card_univ,
          Fintype.card_fin, Fintype.card_fin] at h1
        exact h1.symm
      have hn10' : n = 10 := by
        have : ∑ a : Fin 5, (F a).card = 10 := by simp [hall2]
        omega
      omega

/-- A nonempty sum of $m \le 4$ 30th roots of unity equal to $1$ with no proper vanishing subsum
is either $1$ ($m = 1$), $\{\zeta_6, \zeta_6^5\}$ ($m = 2$), or
$\{-\zeta_5, -\zeta_5^2, -\zeta_5^3, -\zeta_5^4\}$ ($m = 4$). -/
lemma sum_pow_thirty_eq_one_cases {m : ℕ} {w : Fin m → ℂ} (hm : m ≤ 4) (hpow : ∀ i, w i ^ 30 = 1)
    (hsum : ∑ i, w i = 1)
    (hno_van : ∀ s : Finset (Fin m), s.Nonempty → ∑ i ∈ s, w i ≠ 0) :
    (m = 1 ∧ ∀ i, w i = 1) ∨
    (m = 2 ∧ (Finset.univ.val.map w) = {zeta 6, zeta 6 ^ 5}) ∨
    (m = 4 ∧ (Finset.univ.val.map w) =
      {-(zeta 5), -(zeta 5 ^ 2), -(zeta 5 ^ 3), -(zeta 5 ^ 4)}) := by
  let v : Fin (m + 1) → ℂ := Fin.cons (-1) w
  have hv_pow : ∀ j : Fin (m + 1), v j ^ 30 = 1 := by
    intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · change (-1 : ℂ) ^ 30 = 1; norm_num
    · exact hpow i
  have hv_min : rootsOfUnity.IsMinimalVanishingRootSum v := by
    rw [rootsOfUnity.isMinimalVanishingRootSum_iff, rootsOfUnity.isVanishingRootSum_iff]
    refine ⟨⟨fun j => isRootOfUnity_iff_isOfFinOrder.mp
      (isRootOfUnity_iff.mpr ⟨30, by norm_num, hv_pow j⟩), ?_⟩, ?_⟩
    · rw [Fin.sum_univ_succ]; change (-1 : ℂ) + ∑ i, w i = 0; rw [hsum]; ring
    · intro s hs hne hsum_s
      by_cases h0 : (0 : Fin (m + 1)) ∈ s
      · let s' : Finset (Fin m) := Finset.univ.filter fun i => i.succ ∉ s
        have hs'_ne : s'.Nonempty := by
          have hc : sᶜ.Nonempty := by
            rw [Finset.nonempty_iff_ne_empty, ne_eq, Finset.compl_eq_empty_iff]; exact hne
          rcases hc with ⟨j, hj⟩
          have hj_ne0 : j ≠ 0 := by intro h; exact (Finset.mem_compl.mp hj) (h ▸ h0)
          obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.mpr hj_ne0
          exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, Finset.mem_compl.mp hj⟩⟩
        have hs'_sum : ∑ i ∈ s', w i = 0 := by
          have hcomp_sum : ∑ j ∈ sᶜ, v j = 0 := by
            have htot := Finset.sum_add_sum_compl s v
            rw [hsum_s, zero_add] at htot
            have hv0 : ∑ j : Fin (m + 1), v j = 0 := by
              rw [Fin.sum_univ_succ]; change (-1 : ℂ) + ∑ i, w i = 0; rw [hsum]; ring
            exact htot.trans hv0
          rw [← hcomp_sum]
          refine Finset.sum_bij (fun i _ => i.succ)
            (fun i hi => Finset.mem_compl.mpr (Finset.mem_filter.mp hi).2)
            (fun _ _ _ _ h => Fin.succ_injective _ h)
            (fun j hj => by
              have hj_ne0 : j ≠ 0 := by intro h; exact (Finset.mem_compl.mp hj) (h ▸ h0)
              obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.mpr hj_ne0
              exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, Finset.mem_compl.mp hj⟩, rfl⟩)
            (fun _ _ => rfl)
        exact hno_van s' hs'_ne hs'_sum
      · let s' : Finset (Fin m) := Finset.univ.filter fun i => i.succ ∈ s
        have hs'_ne : s'.Nonempty := by
          rcases hs with ⟨j, hj⟩
          have hj_ne0 : j ≠ 0 := by intro h; exact h0 (h ▸ hj)
          obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.mpr hj_ne0
          exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hj⟩⟩
        have hs'_sum : ∑ i ∈ s', w i = 0 := by
          rw [← hsum_s]
          refine Finset.sum_bij (fun i _ => i.succ)
            (fun i hi => (Finset.mem_filter.mp hi).2)
            (fun _ _ _ _ h => Fin.succ_injective _ h)
            (fun j hj => by
              have hj_ne0 : j ≠ 0 := by intro h; exact h0 (h ▸ hj)
              obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.mpr hj_ne0
              exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hj⟩, rfl⟩)
            (fun _ _ => rfl)
        exact hno_van s' hs'_ne hs'_sum
  rcases minimalVanishing_pow_thirty_cases hv_min hv_pow (Nat.succ_pos m) (by omega) with
    ⟨hm1, _⟩ | ⟨hm2, ⟨ρ, σ, hρ, hσ⟩⟩ | ⟨hm5, _, D, ρ, hρ, hD⟩
  · left
    have hm' : m = 1 := by omega
    subst hm'
    exact ⟨rfl, fun i => by rw [Subsingleton.elim i 0]; simpa using hsum⟩
  · right; left
    have hm' : m = 2 := by omega
    subst hm'
    refine ⟨rfl, ?_⟩
    -- All `w i` are 6th roots of unity (since `v 0 = -1` and `ρ * v j ∈ {1, ζ_3, ζ_3^2}`!).
    have hw6 : ∀ i : Fin 2, w i ^ 6 = 1 := by
      intro i
      have h0 := hσ 0
      have hi := hσ i.succ
      change ρ * (-1) = ![1, zeta 3, zeta 3 ^ 2] (σ 0) at h0
      change ρ * w i = ![1, zeta 3, zeta 3 ^ 2] (σ i.succ) at hi
      have hζ3_6 : zeta 3 ^ 6 = 1 := by
        rw [show 6 = 3 * 2 from rfl, pow_mul, zeta_pow_self, one_pow]
      have hζ3_2_6 : (zeta 3 ^ 2) ^ 6 = 1 := by
        rw [← pow_mul, show 2 * 6 = 3 * 4 from rfl, pow_mul, zeta_pow_self, one_pow]
      have hρ6 : ρ ^ 6 = 1 := by
        have h1 : (ρ * (-1)) ^ 6 = 1 := by
          rw [h0]
          generalize hx : σ 0 = x
          fin_cases x <;> simp [hζ3_6, hζ3_2_6]
        have h2 : (ρ * (-1)) ^ 6 = ρ ^ 6 := by rw [mul_pow]; norm_num
        exact h2.symm.trans h1
      have hhi6 : (ρ * w i) ^ 6 = 1 := by
        rw [hi]
        generalize hx : σ i.succ = x
        fin_cases x <;> simp [hζ3_6, hζ3_2_6]
      rw [mul_pow, hρ6, one_mul] at hhi6; exact hhi6
    rcases sum_pow_six_eq_one_cases hw6 hsum hno_van with ⟨hc, _⟩ | ⟨_, τ, hτ⟩
    · norm_num at hc
    · have hperm : Finset.univ.val.map w =
          Finset.univ.val.map (![zeta 6, zeta 6 ^ 5] : Fin 2 → ℂ) := by
        have hw_eq : w = (![zeta 6, zeta 6 ^ 5] : Fin 2 → ℂ) ∘ τ := funext hτ
        rw [hw_eq, ← Multiset.map_map]
        have hτu : Finset.univ.val.map τ = (Finset.univ : Finset (Fin 2)).val := by
          have h1 : Finset.univ.image τ = Finset.univ :=
            Finset.image_univ_of_surjective τ.surjective
          conv_rhs => rw [← h1]
          exact (Finset.image_val_of_injOn (fun _ _ _ _ h => τ.injective h)).symm
        rw [hτu]
      rw [hperm]
      have hfin2 : (Finset.univ : Finset (Fin 2)).val = {0, 1} := by decide
      rw [hfin2]; simp
  · right; right
    have hm' : m = 4 := by omega
    subst hm'
    refine ⟨rfl, ?_⟩
    -- Since `m + 1 = 5`, `D = ∅`! So `(ρ * v)` is the multiset `{1, ζ_5, ζ_5^2, ζ_5^3, ζ_5^4}`!
    have hD_empty : D = ∅ := by
      have hcard := congr_arg Multiset.card hD
      simp only [Multiset.card_map, Multiset.card_add, Finset.card_val, Finset.card_univ,
        Fintype.card_fin] at hcard
      have hsdiff : (Finset.univ \ D).card = 5 - D.card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ D), Finset.card_univ, Fintype.card_fin]
      rw [hsdiff] at hcard
      have hle : D.card ≤ 5 := by simpa using Finset.card_le_univ D
      exact Finset.card_eq_zero.mp (by omega)
    rw [hD_empty, Finset.sdiff_empty] at hD
    simp only [Finset.empty_val, Multiset.map_zero, zero_add] at hD
    -- `-ρ = ρ * v 0 ∈ {1, ζ_5, ..., ζ_5^4}`, so `-ρ = ζ_5^a` for some `a : Fin 5`!
    have hmem0 : ρ * (-1) ∈ (Finset.univ : Finset (Fin 5)).val.map (fun a => zeta 5 ^ a.val) := by
      rw [← hD]
      exact Multiset.mem_map_of_mem _ (Finset.mem_def.mp (Finset.mem_univ (0 : Fin 5)))
    rw [Multiset.mem_map] at hmem0
    rcases hmem0 with ⟨a₀, -, ha₀⟩
    have hρ_eq : ρ = -(zeta 5 ^ a₀.val) := by linear_combination ha₀
    -- Remove `0` from `Fin 5`: `Finset.univ.val.map (fun i : Fin 4 => ρ * w i)` =
    -- `(Finset.univ.erase a₀).val.map (fun a => zeta 5 ^ a.val)`!
    have hsplit_v : (Finset.univ : Finset (Fin 5)).val.map (fun j => ρ * v j) =
        (ρ * (-1)) ::ₘ (Finset.univ : Finset (Fin 4)).val.map (fun i => ρ * w i) := by
      have h1 : (Finset.univ : Finset (Fin 5)) = insert 0 (Finset.univ.image Fin.succ) := by
        ext j; refine Fin.cases (by simp) (fun i => by simp) j
      have hnot : (0 : Fin 5) ∉ Finset.univ.image Fin.succ := by simp
      rw [h1, Finset.insert_val_of_notMem hnot, Multiset.map_cons,
        Finset.image_val_of_injOn (fun _ _ _ _ h => Fin.succ_injective _ h), Multiset.map_map]
      rfl
    have hsplit_rhs : (Finset.univ : Finset (Fin 5)).val.map (fun a => zeta 5 ^ a.val) =
        (zeta 5 ^ a₀.val) ::ₘ (Finset.univ.erase a₀).val.map (fun a => zeta 5 ^ a.val) := by
      have h1 : (Finset.univ : Finset (Fin 5)) = insert a₀ (Finset.univ.erase a₀) :=
        (Finset.insert_erase (Finset.mem_univ a₀)).symm
      conv_lhs => rw [h1]
      rw [Finset.insert_val_of_notMem (Finset.notMem_erase a₀ _), Multiset.map_cons]
    rw [hsplit_v, hsplit_rhs, ha₀] at hD
    have hw_mult := (Multiset.cons_inj_right _).mp hD
    -- Multiply both sides by `ρ⁻¹ = -(zeta 5 ^ a₀.val)⁻¹`!
    have hmul_inv := congr_arg (Multiset.map (fun z : ℂ => ρ⁻¹ * z)) hw_mult
    simp only [Multiset.map_map, Function.comp_def, ← mul_assoc, inv_mul_cancel₀ hρ.ne_zero,
      one_mul] at hmul_inv
    rw [hmul_inv]
    -- Map `a ↦ a - a₀` sends `univ.erase a₀` bijectively to `univ.erase 0 = {1, 2, 3, 4}`!
    have hshift : ((Finset.univ.erase a₀).val.map fun a : Fin 5 => ρ⁻¹ * zeta 5 ^ a.val) =
        ((Finset.univ.erase (0 : Fin 5)).val.map fun b : Fin 5 => -(zeta 5 ^ b.val)) := by
      let e : Fin 5 ≃ Fin 5 := Equiv.subRight a₀
      have him : (Finset.univ.erase a₀).image e = Finset.univ.erase (0 : Fin 5) := by
        ext b; simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
        constructor
        · rintro ⟨a, ha, rfl⟩; simp [e, sub_ne_zero.mpr ha]
        · intro hb; refine ⟨b + a₀, ?_, by simp [e]⟩
          intro h; apply hb; have := congr_arg (· - a₀) h; simpa using this
      rw [← him, Finset.image_val_of_injOn (fun _ _ _ _ h => e.injective h), Multiset.map_map]
      apply Multiset.map_congr rfl
      intro a _
      dsimp only [Function.comp_def, e]
      rw [Equiv.subRight_apply, hρ_eq, inv_neg, neg_mul]
      congr 1
      have hpow_mod : ∀ k : ℕ, zeta 5 ^ k = zeta 5 ^ (k % 5) := by
        intro k
        conv_lhs => rw [← Nat.mod_add_div k 5]
        rw [pow_add, pow_mul, zeta_pow_self, one_pow, mul_one]
      have h1 : zeta 5 ^ a₀.val * zeta 5 ^ (a - a₀).val = zeta 5 ^ a.val := by
        rw [← pow_add, hpow_mod (a₀.val + (a - a₀).val), hpow_mod a.val]
        have hmod : (a₀.val + (a - a₀).val) % 5 = a.val % 5 := by
          have hfin : a₀ + (a - a₀) = a := add_sub_cancel a₀ a
          have hval := congr_arg Fin.val hfin
          rw [Fin.val_add] at hval
          rw [hval, Nat.mod_eq_of_lt a.isLt]
        rw [hmod]
      apply mul_left_cancel₀ (pow_ne_zero _ (zeta_ne_zero 5))
      rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ (zeta_ne_zero 5)), one_mul, h1]
    rw [hshift]
    have herase : (Finset.univ.erase (0 : Fin 5)).val = {1, 2, 3, 4} := by decide
    rw [herase]; simp

end Papers.arxiv_1004_0665
