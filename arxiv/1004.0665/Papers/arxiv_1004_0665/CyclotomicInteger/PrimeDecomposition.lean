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
public import Papers.arxiv_1004_0665.CyclotomicInteger.Kronecker

import Mathlib.Data.ZMod.QuotientRing
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# Decomposition of cyclotomic integers along a prime, and Cassels' bounds for `normTrace`

Let `N = p * M` with `p` prime. Following Cassels, an algebraic integer `β ∈ ℚ(ζ_N)` is expanded
as `β = ∑ r, α r * ζ ^ r` with coefficients `α r` that are algebraic integers in `ℚ(ζ_M)`, and
`normTrace β` is computed from the coefficients. Calegari, Morrison, Snyder (arXiv:1004.0665v2)
use these expansions throughout Sections 5 to 9: the case `p ∣ M` is the "second case" of
Section 5.2, and the case `p ∤ M` is the "first case" of Section 6. From them this file derives
Cassels' Lemma 2 (Lemma 5.1.3 of the paper) and two statements about cyclotomic integers with
`normTrace β < 9/4` that are used in Sections 9 and 10.

## Main results

* `exists_decomp_prime_dvd`: if `p ∣ M`, then `β = ∑ r : Fin p, α r * ζ_{pM} ^ r` and
  `normTrace β = ∑ r, normTrace (α r)` (Lemma 5.2.1, for one factor of `p`).
* `exists_decomp_prime_coprime`: if `p ∤ M`, then `β = ∑ r : Fin p, α r * ζ_p ^ r` and
  `2 * (p - 1) * normTrace β = ∑ r, ∑ s, normTrace (α r - α s)` (the first displayed formula of
  Section 6.4, which is Equation 3.9 of Cassels).
* `three_halves_le_normTrace_of_not_rootOfUnity`: a nonzero cyclotomic integer `α` that is not a
  root of unity has `3 / 2 ≤ normTrace α` (Lemma 5.1.3, Cassels' Lemma 2).
* `exists_rot_mem_cyclotomic_105_of_normTrace_lt`: a cyclotomic integer `β` with
  `numRoots β ≥ 3` and `normTrace β < 9 / 4` has a root-of-unity multiple in `ℚ(ζ_105)` (the
  conductor reduction in the proof of Theorem 9.0.1).
* `real_cyclotomic_normTrace_ge_nine_fourths_or_deg_le`: a real cyclotomic integer `β` is of the
  form `ζ + ζ⁻¹` with `ζ` a root of unity, or has `9 / 4 ≤ normTrace β`, or has at most `48`
  conjugates and `2 < house β`. This is a weaker replacement for Corollary 9.0.3 that suffices
  for the proof of Theorem 10.0.1.

## Implementation notes

* The coefficients are indexed by `r : Fin p`, that is by the exponents `0, …, p - 1`, instead
  of the symmetric sets of exponents used in the paper.
* Lemma 5.2.1 of the paper treats `p ^ m ∥ N` with `m ≥ 2` in one step, with `p ^ (m - 1)`
  coefficients. `exists_decomp_prime_dvd` removes a single factor `p`; iterating it gives the
  statement of the paper.
* For `p ∤ M` the expansion is not unique. The identity in `exists_decomp_prime_coprime` sums over
  all ordered pairs of the `p` coefficients, zero or not; separating the zero coefficients gives
  the paper's form `(p - 1) ℳ(β) = (p - X) ∑ ℳ(α_i) + ∑_{i < j} ℳ(α_i - α_j)`.
* The paper quotes Lemma 5.1.3 from Cassels. Here it is proved from the two decompositions,
  applied to a root-of-unity multiple of `α` lying in `ℚ(ζ_N)` with `N` minimal.

## References

* J. W. S. Cassels, *On a conjecture of R. M. Robinson about sums of roots of unity*,
  J. Reine Angew. Math. 238 (1969), 112-131.
-/

public section

open scoped BigOperators ComplexConjugate Real Polynomial
open Complex Polynomial

namespace Papers.arxiv_1004_0665

attribute [local instance] Complex.isCyclotomicExtension_cyclotomicIntermediateField

/-! ### Parseval identities for sums over `p`-th roots of unity -/

/-- Orthogonality of characters of `ℤ/p`: `∑ a : Fin p, ζ_p ^ (a * k)` is `p` if `p ∣ k` and `0`
otherwise. -/
private lemma sum_zeta_prime_pow {p : ℕ} (hp : p.Prime) {k : ℤ} :
    ∑ a : Fin p, zeta p ^ (a.val * k) = if (p : ℤ) ∣ k then (p : ℂ) else 0 := by
  have hp_pos : 0 < p := hp.pos
  have hprim : IsPrimitiveRoot (zeta p) p := isPrimitiveRoot_zeta hp_pos
  by_cases hdvd : (p : ℤ) ∣ k
  · rw [ite_eq_left hdvd]
    obtain ⟨m, rfl⟩ := hdvd
    have h1 : ∀ a : Fin p, zeta p ^ ((a.val : ℤ) * ((p : ℤ) * m)) = 1 := fun a => by
      have : (a.val : ℤ) * ((p : ℤ) * m) = (p : ℤ) * ((a.val : ℤ) * m) := by ring
      rw [this, zpow_mul, zpow_natCast, zeta_pow_self, one_zpow]
    simp_rw [h1]
    simp
  · rw [ite_eq_right hdvd]
    set ω : ℂ := zeta p ^ k
    have hω_ne1 : ω ≠ 1 := by
      intro h1
      have hord : (p : ℤ) ∣ k := by
        have hp0 : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp_pos
        set r : ℕ := (k % (p : ℤ)).toNat
        have hr_eq : (r : ℤ) = k % (p : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg k hp0.ne')
        have hr_lt : r < p := by
          have := Int.emod_lt_of_pos k hp0
          omega
        have hpow : zeta p ^ r = 1 := by
          have hdiv := Int.mul_ediv_add_emod k (p : ℤ)
          rw [← hr_eq] at hdiv
          have h1' : zeta p ^ ((p : ℤ) * (k / (p : ℤ)) + (r : ℤ)) = 1 := by
            rw [hdiv]; exact h1
          rw [zpow_add₀ (zeta_ne_zero p), zpow_mul, zpow_natCast, zeta_pow_self, one_zpow,
            one_mul, zpow_natCast] at h1'
          exact h1'
        have hr0 : r = 0 := Nat.eq_zero_of_dvd_of_lt (hprim.dvd_of_pow_eq_one r hpow) hr_lt
        exact Int.dvd_of_emod_eq_zero (by rw [← hr_eq, hr0]; rfl)
      exact hdvd hord
    have hωp : ω ^ p = 1 := by
      dsimp [ω]
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, zeta_pow_self, one_zpow]
    have hgeom : (ω - 1) * ∑ a : Fin p, ω ^ a.val = ω ^ p - 1 := by
      rw [Fin.sum_univ_eq_sum_range (fun a => ω ^ a), mul_comm, geom_sum_mul]
    have hsum0 : ∑ a : Fin p, ω ^ a.val = 0 :=
      (mul_eq_zero.mp (hgeom.trans (sub_eq_zero.mpr hωp))).resolve_left (sub_ne_zero.mpr hω_ne1)
    convert hsum0 using 1
    refine Finset.sum_congr rfl fun a _ => ?_
    dsimp [ω]
    rw [← zpow_natCast, ← zpow_mul, mul_comm]

/-- Parseval's identity on `ℤ/p`:
`∑ a : Fin p, ‖∑ r, z r * ζ_p ^ (a * r)‖ ^ 2 = p * ∑ r, ‖z r‖ ^ 2`. -/
private lemma parseval_fin_prime {p : ℕ} (hp : p.Prime) (z : Fin p → ℂ) :
    ∑ a : Fin p, ‖∑ r : Fin p, z r * zeta p ^ (a.val * r.val)‖ ^ 2 =
      (p : ℝ) * ∑ r : Fin p, ‖z r‖ ^ 2 := by
  have hcast : ∀ w : ℂ, (‖w‖ ^ 2 : ℝ) = (w * star w).re := fun w => by
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  simp_rw [hcast, ← Complex.re_sum]
  have hC : ∑ a : Fin p, (∑ r : Fin p, z r * zeta p ^ (a.val * r.val)) *
      star (∑ s : Fin p, z s * zeta p ^ (a.val * s.val)) =
      (p : ℂ) * ∑ r : Fin p, z r * star (z r) := by
    have hstar : ∀ (a s : Fin p),
        star (z s * zeta p ^ (a.val * s.val)) =
          star (z s) * zeta p ^ (-((a.val * s.val : ℕ) : ℤ)) := by
      intro a s
      rw [star_mul', star_pow, star_zeta p, zpow_neg, zpow_natCast, inv_pow]
    calc
      ∑ a : Fin p, (∑ r : Fin p, z r * zeta p ^ (a.val * r.val)) *
          star (∑ s : Fin p, z s * zeta p ^ (a.val * s.val))
          = ∑ a : Fin p, ∑ r : Fin p, ∑ s : Fin p,
              (z r * star (z s)) * zeta p ^ ((a.val : ℤ) * ((r.val : ℤ) - (s.val : ℤ))) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [star_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [hstar a s]
            have hexp : zeta p ^ (a.val * r.val) * zeta p ^ (-((a.val * s.val : ℕ) : ℤ)) =
                zeta p ^ ((a.val : ℤ) * ((r.val : ℤ) - (s.val : ℤ))) := by
              rw [← zpow_natCast (zeta p), ← zpow_add₀ (zeta_ne_zero p)]
              congr 1; push_cast; ring
            calc (z r * zeta p ^ (a.val * r.val)) *
                  (star (z s) * zeta p ^ (-((a.val * s.val : ℕ) : ℤ)))
                = (z r * star (z s)) *
                    (zeta p ^ (a.val * r.val) * zeta p ^ (-((a.val * s.val : ℕ) : ℤ))) := by ring
              _ = _ := by rw [hexp]
      _ = ∑ r : Fin p, ∑ s : Fin p,
            (z r * star (z s)) * ∑ a : Fin p,
              zeta p ^ ((a.val : ℤ) * ((r.val : ℤ) - (s.val : ℤ))) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [Finset.mul_sum]
      _ = ∑ r : Fin p, ∑ s : Fin p, (z r * star (z s)) * if r = s then (p : ℂ) else 0 := by
            refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
            rw [sum_zeta_prime_pow hp]
            have hiff : (p : ℤ) ∣ ((r.val : ℤ) - (s.val : ℤ)) ↔ r = s := by
              constructor
              · intro ⟨q, hq⟩
                have hr := r.isLt; have hs := s.isLt
                have hq0 : q = 0 := by nlinarith
                subst hq0; ext; omega
              · rintro rfl; simp
            by_cases hrs : r = s
            · rw [ite_eq_left (hiff.mpr hrs), ite_eq_left hrs]
            · rw [ite_eq_right (mt hiff.mp hrs), ite_eq_right hrs]
      _ = (p : ℂ) * ∑ r : Fin p, z r * star (z r) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [Finset.sum_eq_single r]
            · simp [mul_comm]
            · intro s _ hsr; simp [hsr.symm]
            · simp
  rw [hC, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero,
    Complex.re_sum]

/-- Parseval's identity with the trivial character removed:
`2 * ∑ a : (ℤ/p)ˣ, ‖∑ r, z r * ζ_p ^ (a * r)‖ ^ 2 = ∑ r, ∑ s, ‖z r - z s‖ ^ 2`. -/
private lemma parseval_units_prime {p : ℕ} [NeZero p] (hp : p.Prime) (z : Fin p → ℂ) :
    2 * ∑ a : (ZMod p)ˣ, ‖∑ r : Fin p, z r * zeta p ^ (a.val.val * r.val)‖ ^ 2 =
      ∑ r : Fin p, ∑ s : Fin p, ‖z r - z s‖ ^ 2 := by
  have : Fact p.Prime := ⟨hp⟩
  have hfull := parseval_fin_prime hp z
  -- Split ∑_{a : Fin p} into a = 0 and a ≠ 0 (bijective with (ZMod p)ˣ)
  have hsplit : ∑ a : Fin p, ‖∑ r : Fin p, z r * zeta p ^ (a.val * r.val)‖ ^ 2 =
      ‖∑ r : Fin p, z r‖ ^ 2 +
        ∑ a : (ZMod p)ˣ, ‖∑ r : Fin p, z r * zeta p ^ (a.val.val * r.val)‖ ^ 2 := by
    have h0 : (0 : Fin p) ∈ Finset.univ := Finset.mem_univ _
    rw [← Finset.add_sum_erase _ _ h0]
    congr 1
    · simp
    · refine (Finset.sum_bij (fun (a : (ZMod p)ˣ) _ => (⟨a.val.val, a.val.val_lt⟩ : Fin p))
        (fun a _ => Finset.mem_erase.mpr ⟨by
          intro h0
          have hv : a.val.val = 0 := congrArg Fin.val h0
          have hz : (a.val : ZMod p) = 0 := by
            rw [← ZMod.natCast_zmod_val a.val, hv, Nat.cast_zero]
          exact Units.ne_zero a hz, Finset.mem_univ _⟩)
        (fun a₁ _ a₂ _ h => by
          apply Units.ext
          have hv : a₁.val.val = a₂.val.val := congrArg Fin.val h
          rw [← ZMod.natCast_zmod_val a₁.val, ← ZMod.natCast_zmod_val a₂.val, hv])
        (fun b hb => by
          have hne : b.val ≠ 0 := fun h => (Finset.mem_erase.mp hb).left (Fin.ext h)
          have hneZ : (b.val : ZMod p) ≠ 0 := by
            intro h
            have hdvd : p ∣ b.val := (ZMod.natCast_eq_zero_iff b.val p).mp h
            have hlt := b.isLt
            exact hne (Nat.eq_zero_of_dvd_of_lt hdvd hlt)
          refine ⟨Units.mk0 (b.val : ZMod p) hneZ, Finset.mem_univ _, ?_⟩
          ext; dsimp only [Units.val_mk0]
          exact ZMod.val_natCast_of_lt b.isLt)
        (fun a _ => rfl)).symm
  -- Algebraic identity: 2 * (p * ∑ ‖z r‖^2 - ‖∑ z r‖^2) = ∑ r, ∑ s, ‖z r - z s‖^2
  have halg : ∑ r : Fin p, ∑ s : Fin p, ‖z r - z s‖ ^ 2 =
      2 * ((p : ℝ) * ∑ r : Fin p, ‖z r‖ ^ 2 - ‖∑ r : Fin p, z r‖ ^ 2) := by
    have hsq : ∀ w : ℂ, ‖w‖ ^ 2 = (w * star w).re := fun w => by
      rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    simp_rw [hsq]
    have hC : ∑ r : Fin p, ∑ s : Fin p, (z r - z s) * star (z r - z s) =
        ((2 : ℝ) : ℂ) * (((p : ℝ) : ℂ) * ∑ r : Fin p, z r * star (z r) -
          (∑ r : Fin p, z r) * star (∑ s : Fin p, z s)) := by
      have hterm : ∀ r s : Fin p,
          (z r - z s) * star (z r - z s) =
            z r * star (z r) + z s * star (z s) - z r * star (z s) - z s * star (z r) := by
        intro r s; rw [star_sub]; ring
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have h1 : ∑ r : Fin p, ∑ _s : Fin p, z r * star (z r) =
          (p : ℂ) * ∑ r : Fin p, z r * star (z r) := by
        simp [Finset.sum_const, Finset.mul_sum]
      have h2 : ∑ _r : Fin p, ∑ s : Fin p, z s * star (z s) =
          (p : ℂ) * ∑ s : Fin p, z s * star (z s) := by
        simp [Finset.sum_const]
      have h3 : ∑ r : Fin p, ∑ s : Fin p, z r * star (z s) =
          (∑ r : Fin p, z r) * star (∑ s : Fin p, z s) := by
        rw [star_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ => (Finset.mul_sum _ _ _).symm
      have h4 : ∑ r : Fin p, ∑ s : Fin p, z s * star (z r) =
          (∑ r : Fin p, z r) * star (∑ s : Fin p, z s) := by
        rw [Finset.sum_comm, h3]
      rw [h1, h2, h3, h4]
      push_cast; ring
    have hre := congrArg Complex.re hC
    simp only [Complex.re_sum, Complex.re_ofReal_mul, Complex.sub_re] at hre
    exact hre
  linarith

/-! ### Decomposition along a prime and the resulting formulas for `normTrace` -/

/-- An algebraic integer in `ℚ(ζ_N)` is an integer polynomial in `ζ_N`. -/
private lemma exists_intPoly_eq_of_isCyclotomicInt {N : ℕ} (hN : 0 < N) {β : ℂ}
    (hint : IsIntegral ℤ β) (hmem : β ∈ Complex.cyclotomicIntermediateField N) :
    ∃ f : ℤ[X], β = ∑ i ∈ f.support, (f.coeff i : ℂ) * zeta N ^ i := by
  have : NeZero N := ⟨hN.ne'⟩
  let K := Complex.cyclotomicIntermediateField N
  let βK : K := ⟨β, hmem⟩
  have hintK : IsIntegral ℤ βK := by
    rcases hint with ⟨p, hpm, hp0⟩
    refine ⟨p, hpm, ?_⟩
    apply K.val.injective
    rw [map_zero]
    have hcomp : K.val.toRingHom.comp (algebraMap ℤ K) = algebraMap ℤ ℂ := RingHom.ext_int _ _
    have hmap : K.val.toRingHom (Polynomial.eval₂ (algebraMap ℤ K) βK p) =
        Polynomial.eval₂ (algebraMap ℤ ℂ) β p := by
      rw [Polynomial.hom_eval₂, hcomp]; rfl
    simpa [Polynomial.aeval_def] using hmap.trans hp0
  let ζK : K := ⟨zeta N, zeta_mem_cyclotomicIntermediateField⟩
  have hprimK : IsPrimitiveRoot ζK N :=
    IsPrimitiveRoot.of_map_of_injective (isPrimitiveRoot_zeta hN) K.val.injective
  have hIC := IsCyclotomicExtension.Rat.isIntegralClosure_adjoin_singleton (n := N) (K := K) hprimK
  obtain ⟨y, hy⟩ := hIC.isIntegral_iff.mp hintK
  have hy_range : (y : K) ∈ (Polynomial.aeval ζK : ℤ[X] →ₐ[ℤ] K).range := by
    rw [← Algebra.adjoin_singleton_eq_range_aeval ℤ ζK]; exact y.property
  rcases hy_range with ⟨f, hf⟩
  refine ⟨f, ?_⟩
  have hval : K.val (Polynomial.aeval ζK f) = β := congrArg Subtype.val (hf.trans hy)
  rw [← hval, Polynomial.aeval_eq_sum_range, map_sum]
  symm
  have hsub : f.support ⊆ Finset.range (f.natDegree + 1) := fun i hi =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_mem_supp i hi))
  rw [Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp [ζK, zsmul_eq_mul]
  · intro i _ hi; rw [Polynomial.notMem_support_iff.mp hi]; simp

/-- `ζ_{ab} ^ a = ζ_b`. -/
private lemma zeta_mul_pow_left {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    zeta (a * b) ^ a = zeta b := by
  have hab : a * b ≠ 0 := (Nat.mul_pos ha hb).ne'
  rw [zeta_def_of_ne_zero hab, zeta_def_of_ne_zero hb.ne', ← Complex.exp_nat_mul]
  congr 1
  push_cast
  have haC : (a : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  field_simp

/-- `σ_u ζ_N = ζ_N ^ u` for `u : (ℤ/Nℤ)ˣ`. -/
private lemma cyclotomicRingHom_zeta {N : ℕ} [NeZero N] (u : (ZMod N)ˣ) :
    Complex.cyclotomicRingHom N u (zeta N) = zeta N ^ u.val.val := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hmem : zeta N ∈ Complex.cyclotomicIntermediateField N := zeta_mem_cyclotomicIntermediateField
  have hprim : IsPrimitiveRoot (zeta N) N := isPrimitiveRoot_zeta hN
  simpa [Complex.cyclotomicRingHom] using
    Complex.cyclotomicRingHom_apply_of_pow_eq_one (n := N) u (zeta_pow_self N)

/-- If `M ∣ N`, then on `ℚ(ζ_M)` the automorphism `σ_u` for `u : (ℤ/Nℤ)ˣ` agrees with `σ_v`,
where `v` is the reduction of `u` modulo `M`. -/
private lemma cyclotomicRingHom_agree_of_dvd {M N : ℕ} [NeZero M] [NeZero N] (hdvd : M ∣ N)
    (u : (ZMod N)ˣ) {x : ℂ} (hx : x ∈ Complex.cyclotomicIntermediateField M) :
    Complex.cyclotomicRingHom N u x =
      Complex.cyclotomicRingHom M (ZMod.unitsMap hdvd u) x := by
  let eqSub : IntermediateField ℚ ℂ :=
    { carrier := {z : ℂ | Complex.cyclotomicRingHom N u z =
        Complex.cyclotomicRingHom M (ZMod.unitsMap hdvd u) z}
      mul_mem' := fun ha hb => by
        -- Unfold `eqSub` carrier membership.
        change Complex.cyclotomicRingHom N u _ = _; rw [map_mul, map_mul, ha, hb]
      one_mem' := by
        -- Unfold `eqSub` carrier membership.
        change Complex.cyclotomicRingHom N u 1 = _; simp
      add_mem' := fun ha hb => by
        -- Unfold `eqSub` carrier membership.
        change Complex.cyclotomicRingHom N u _ = _; rw [map_add, map_add, ha, hb]
      zero_mem' := by
        -- Unfold `eqSub` carrier membership.
        change Complex.cyclotomicRingHom N u 0 = _; simp
      inv_mem' := fun _ ha => by
        -- Unfold `eqSub` carrier membership.
        change Complex.cyclotomicRingHom N u _ = _; rw [map_inv₀, map_inv₀, ha]
      algebraMap_mem' := fun q => by
        -- Unfold `eqSub` carrier membership.
        change Complex.cyclotomicRingHom N u (algebraMap ℚ ℂ q) = _
        rw [show algebraMap ℚ ℂ q = (q : ℂ) from rfl, map_ratCast, map_ratCast] }
  have hle : Complex.cyclotomicIntermediateField M ≤ eqSub := by
    rw [Complex.cyclotomicIntermediateField_le_iff]
    intro z _ hz
    obtain ⟨k, rfl⟩ := hdvd
    have hzN : z ^ (M * k) = 1 := by rw [pow_mul, hz, one_pow]
    -- Unfold `eqSub` membership to equality of ring homs.
    change Complex.cyclotomicRingHom (M * k) u z =
      Complex.cyclotomicRingHom M (ZMod.unitsMap ⟨k, rfl⟩ u) z
    rw [Complex.cyclotomicRingHom_apply_of_pow_eq_one u hzN,
      Complex.cyclotomicRingHom_apply_of_pow_eq_one _ hz]
    have hmod : (ZMod.unitsMap ⟨k, rfl⟩ u).val.val = u.val.val % M := by
      -- Unfold `ZMod.unitsMap` to `ZMod.castHom` on the underlying `ZMod` element.
      change (ZMod.castHom ⟨k, rfl⟩ (ZMod M) u.val).val = u.val.val % M
      conv_lhs => rw [← ZMod.natCast_zmod_val u.val]
      rw [map_natCast, ZMod.val_natCast]
    rw [hmod]
    have hdiv := Nat.div_add_mod u.val.val M
    conv_lhs => rw [← hdiv, pow_add, pow_mul, hz, one_pow, one_mul]
  exact hle hx

/-- The identity `normTrace β = ∑ r, normTrace (α r)` of Lemma 5.2.1 for a given expansion
`β = ∑ r : Fin p, α r * ζ_{pM} ^ r` with `α r ∈ ℚ(ζ_M)` and `p ∣ M`. -/
private lemma gcb_normTrace_eq_sum_of_dvd {p M : ℕ} (hp : p.Prime) (hM : 0 < M) (hdvd : p ∣ M)
    {β : ℂ} (hmem : β ∈ Complex.cyclotomicIntermediateField (p * M))
    {α : Fin p → ℂ} (hα_mem : ∀ r, α r ∈ Complex.cyclotomicIntermediateField M)
    (hβ_eq : β = ∑ r : Fin p, α r * zeta (p * M) ^ r.val) :
    normTrace β = ∑ r : Fin p, normTrace (α r) := by
  have : NeZero M := ⟨hM.ne'⟩
  have hN : 0 < p * M := Nat.mul_pos hp.pos hM
  have : NeZero (p * M) := ⟨hN.ne'⟩
  have hMp : M ∣ p * M := dvd_mul_left M p
  let φ : (ZMod (p * M))ˣ →* (ZMod M)ˣ := ZMod.unitsMap hMp
  have hcard_ratio : Fintype.card (ZMod (p * M))ˣ = p * Fintype.card (ZMod M)ˣ := by
    simp only [ZMod.card_units_eq_totient]; exact Nat.totient_mul_of_dvd hdvd
  choose sec hsec using ZMod.unitsMap_surjective hMp
  have hlift_unit : ∀ (u₀ : (ZMod M)ˣ) (a : Fin p),
      IsUnit (((sec u₀).val.val + a.val * M : ℕ) : ZMod (p * M)) := by
    intro u₀ a; rw [ZMod.isUnit_iff_coprime]
    have hcop_sec : Nat.Coprime (sec u₀).val.val (p * M) := (ZMod.isUnit_iff_coprime _ _).mp (by
      rw [ZMod.natCast_zmod_val]; exact (sec u₀).isUnit)
    rw [Nat.coprime_mul_iff_right]
    refine ⟨?_, ?_⟩
    · obtain ⟨k, hk⟩ := hdvd
      have hEq : (sec u₀).val.val + a.val * M = (sec u₀).val.val + (a.val * k) * p :=
        calc (sec u₀).val.val + a.val * M
            = (sec u₀).val.val + a.val * (p * k) := by congr 2
          _ = (sec u₀).val.val + (a.val * k) * p := by ring
      rw [hEq, Nat.coprime_add_mul_right_left]; exact (Nat.coprime_mul_iff_right.mp hcop_sec).left
    · rw [Nat.coprime_add_mul_right_left]; exact (Nat.coprime_mul_iff_right.mp hcop_sec).right
  let liftU : (ZMod M)ˣ → Fin p → (ZMod (p * M))ˣ := fun u₀ a => (hlift_unit u₀ a).unit
  have hlift_map : ∀ u₀ a, φ (liftU u₀ a) = u₀ := fun u₀ a => by
    trans φ (sec u₀)
    · apply Units.ext
      have hval : ((liftU u₀ a : (ZMod (p * M))ˣ) : ZMod (p * M)) =
          (((sec u₀).val.val + a.val * M : ℕ) : ZMod (p * M)) := rfl
      -- Unfold `ZMod.unitsMap` to `ZMod.castHom` on underlying `ZMod` values.
      change ZMod.castHom hMp (ZMod M) ((liftU u₀ a : (ZMod (p * M))ˣ) : ZMod (p * M)) =
        ZMod.castHom hMp (ZMod M) ((sec u₀ : (ZMod (p * M))ˣ) : ZMod (p * M))
      rw [hval, map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero,
        ← map_natCast (ZMod.castHom hMp (ZMod M)), ZMod.natCast_zmod_val]
    · exact hsec u₀
  have hlift_inj : Function.Injective (fun q : (ZMod M)ˣ × Fin p => liftU q.fst q.snd) := by
    intro ⟨u₁, a₁⟩ ⟨u₂, a₂⟩ h
    have hu : u₁ = u₂ := by have := congrArg φ h; rwa [hlift_map, hlift_map] at this
    subst hu
    have hval : (((sec u₁).val.val + a₁.val * M : ℕ) : ZMod (p * M)) =
        (((sec u₁).val.val + a₂.val * M : ℕ) : ZMod (p * M)) := congrArg Units.val h
    have hsub : ((a₁.val * M : ℕ) : ZMod (p * M)) = ((a₂.val * M : ℕ) : ZMod (p * M)) := by
      have := congrArg (fun x => x - ((sec u₁).val.val : ZMod (p * M))) hval; simpa using this
    have heq : a₁.val * M = a₂.val * M := by
      have := congrArg ZMod.val hsub
      rwa [ZMod.val_natCast_of_lt (Nat.mul_lt_mul_of_pos_right a₁.isLt hM),
        ZMod.val_natCast_of_lt (Nat.mul_lt_mul_of_pos_right a₂.isLt hM)] at this
    exact Prod.ext rfl (Fin.ext (Nat.eq_of_mul_eq_mul_right hM heq))
  let eProd : (ZMod M)ˣ × Fin p ≃ (ZMod (p * M))ˣ :=
    Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨hlift_inj, by rw [Fintype.card_prod, Fintype.card_fin, mul_comm, hcard_ratio]⟩)
  have hact : ∀ (u₀ : (ZMod M)ˣ) (a : Fin p),
      Complex.cyclotomicRingHom (p * M) (liftU u₀ a) β =
        ∑ r : Fin p,
          (Complex.cyclotomicRingHom M u₀ (α r) * zeta (p * M) ^ ((sec u₀).val.val * r.val)) *
            zeta p ^ (a.val * r.val) := fun u₀ a => by
    rw [hβ_eq, map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_mul, map_pow, cyclotomicRingHom_agree_of_dvd hMp _ (hα_mem r),
      show ZMod.unitsMap hMp (liftU u₀ a) = u₀ from hlift_map u₀ a, cyclotomicRingHom_zeta]
    have hpow1 : zeta (p * M) ^ (liftU u₀ a).val.val =
        zeta (p * M) ^ (sec u₀).val.val * zeta p ^ a.val := by
      have hdvd_diff : ((p * M : ℕ) : ℤ) ∣
          ((liftU u₀ a).val.val : ℤ) - (((sec u₀).val.val + a.val * M : ℕ) : ℤ) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; simp [liftU]
      obtain ⟨t, ht⟩ := hdvd_diff
      have heq : ((liftU u₀ a).val.val : ℤ) =
          (((sec u₀).val.val + a.val * M : ℕ) : ℤ) + ((p * M : ℕ) : ℤ) * t := by linarith
      have hzp : zeta (p * M) ^ M = zeta p := by rw [mul_comm, zeta_mul_pow_left hM hp.pos]
      rw [← zpow_natCast (zeta (p * M)) (liftU u₀ a).val.val, heq, zpow_add₀ (zeta_ne_zero _),
        zpow_mul, zpow_natCast, zpow_natCast, zeta_pow_self, one_zpow, mul_one, pow_add,
        mul_comm a.val M, pow_mul, hzp]
    rw [hpow1, mul_pow, ← pow_mul, ← pow_mul, mul_assoc]
  rw [normTrace_eq_avg_cyclotomic hmem]
  have hsum_eq : ∑ u : (ZMod (p * M))ˣ, ‖Complex.cyclotomicRingHom (p * M) u β‖ ^ 2 =
      (p : ℝ) * ∑ r : Fin p, ∑ u₀ : (ZMod M)ˣ, ‖Complex.cyclotomicRingHom M u₀ (α r)‖ ^ 2 := by
    rw [← Equiv.sum_comp eProd, Fintype.sum_prod_type]
    have hinner : ∀ u₀ : (ZMod M)ˣ,
        ∑ a : Fin p, ‖Complex.cyclotomicRingHom (p * M) (liftU u₀ a) β‖ ^ 2 =
          (p : ℝ) * ∑ r : Fin p, ‖Complex.cyclotomicRingHom M u₀ (α r)‖ ^ 2 := fun u₀ => by
      simp_rw [hact u₀]; rw [parseval_fin_prime hp]; congr 1
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [norm_mul, norm_pow, norm_zeta, one_pow, mul_one]
    simp_rw [show ∀ u₀ a, eProd (u₀, a) = liftU u₀ a from fun _ _ => rfl, hinner]
    rw [← Finset.mul_sum, Finset.sum_comm]
  rw [hsum_eq, hcard_ratio, Nat.cast_mul, mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr hp.ne_zero),
    Finset.sum_div]
  exact Finset.sum_congr rfl fun r _ => (normTrace_eq_avg_cyclotomic (hα_mem r)).symm

/-- **Lemma 5.2.1** (for one factor of `p`). Let `p` be a prime dividing `M`. Every algebraic
integer `β ∈ ℚ(ζ_{pM})` can be written as `β = ∑ r : Fin p, α r * ζ_{pM} ^ r` with each `α r` an
algebraic integer in `ℚ(ζ_M)`, and then `normTrace β = ∑ r : Fin p, normTrace (α r)`.

The paper writes `N = p ^ (m - 1) * M` with `p ∥ M` and uses `p ^ (m - 1)` coefficients at once;
that statement follows by iterating this one. -/
theorem exists_decomp_prime_dvd {p M : ℕ} (hp : p.Prime) (hM : 0 < M) (hdvd : p ∣ M)
    {β : ℂ} (hint : IsIntegral ℤ β) (hmem : β ∈ Complex.cyclotomicIntermediateField (p * M)) :
    ∃ α : Fin p → ℂ,
      (∀ r, IsIntegral ℤ (α r) ∧ α r ∈ Complex.cyclotomicIntermediateField M) ∧
      β = ∑ r : Fin p, α r * zeta (p * M) ^ r.val ∧
      normTrace β = ∑ r : Fin p, normTrace (α r) := by
  have : NeZero M := ⟨hM.ne'⟩
  have hN : 0 < p * M := Nat.mul_pos hp.pos hM
  obtain ⟨f, hf⟩ := exists_intPoly_eq_of_isCyclotomicInt hN hint hmem
  let α : Fin p → ℂ := fun r =>
    ∑ i ∈ f.support.filter (fun i => i % p = r.val), (f.coeff i : ℂ) * zeta M ^ (i / p)
  have hα_good : ∀ r : Fin p,
      IsIntegral ℤ (α r) ∧ α r ∈ Complex.cyclotomicIntermediateField M := fun r =>
    ⟨Subalgebra.sum_mem (integralClosure ℤ ℂ) fun i _ =>
      Subalgebra.mul_mem (integralClosure ℤ ℂ) (isIntegral_intCast (f.coeff i))
        ((isRootOfUnity_zeta hM).pow _).isIntegral,
      Subalgebra.sum_mem _ fun i _ => Subalgebra.mul_mem _ (by
        have : (f.coeff i : ℂ) = algebraMap ℚ ℂ (f.coeff i : ℚ) := by simp
        rw [this]; exact algebraMap_mem _ _)
        (Subalgebra.pow_mem _ zeta_mem_cyclotomicIntermediateField _)⟩
  have hβ_eq : β = ∑ r : Fin p, α r * zeta (p * M) ^ r.val := by
    rw [hf]
    have hpart : f.support = Finset.biUnion Finset.univ
        (fun r : Fin p => f.support.filter (fun i => i % p = r.val)) := by
      ext i; simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
      exact ⟨fun hi => ⟨⟨i % p, Nat.mod_lt i hp.pos⟩, hi, rfl⟩, fun ⟨_, hi, _⟩ => hi⟩
    have hdisj : Set.PairwiseDisjoint (Set.univ : Set (Fin p))
        (fun r : Fin p => f.support.filter (fun i => i % p = r.val)) := by
      intro r _ s _ hrs
      -- Unfold `PairwiseDisjoint` to `Disjoint` on remainder classes.
      change Disjoint _ _
      rw [Finset.disjoint_left]; intro i hr hs
      exact hrs (Fin.ext ((Finset.mem_filter.mp hr).right.symm.trans
        (Finset.mem_filter.mp hs).right))
    conv_lhs => rw [hpart]
    rw [Finset.sum_biUnion (fun r _ s _ hrs => hdisj (Set.mem_univ r) (Set.mem_univ s) hrs)]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hmod : i % p = r.val := (Finset.mem_filter.mp hi).right
    have hdiv : p * (i / p) + r.val = i := by rw [← hmod]; exact Nat.div_add_mod i p
    rw [← zeta_mul_pow_left hp.pos hM, mul_assoc, ← pow_mul, ← pow_add, hdiv]
  exact ⟨α, hα_good, hβ_eq,
    gcb_normTrace_eq_sum_of_dvd hp hM hdvd hmem (fun r => (hα_good r).right) hβ_eq⟩

/-- The identity `2 * (p - 1) * normTrace β = ∑ r, ∑ s, normTrace (α r - α s)` for a given
expansion `β = ∑ r : Fin p, α r * ζ_p ^ r` with `α r ∈ ℚ(ζ_M)` and `p ∤ M`. -/
private lemma gcb_normTrace_eq_double_sum_of_coprime {p M : ℕ} (hp : p.Prime) (hM : 0 < M)
    (hcop : Nat.Coprime p M) {β : ℂ} (hmem : β ∈ Complex.cyclotomicIntermediateField (p * M))
    {α : Fin p → ℂ} (hα_mem : ∀ r, α r ∈ Complex.cyclotomicIntermediateField M)
    (hβ_eq : β = ∑ r : Fin p, α r * zeta p ^ r.val) :
    2 * ((p : ℝ) - 1) * normTrace β = ∑ r : Fin p, ∑ s : Fin p, normTrace (α r - α s) := by
  have : NeZero M := ⟨hM.ne'⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero (p * M) := ⟨(Nat.mul_pos hp.pos hM).ne'⟩
  let eCRT : (ZMod (p * M))ˣ ≃* (ZMod p)ˣ × (ZMod M)ˣ :=
    (Units.mapEquiv (ZMod.chineseRemainder hcop).toMulEquiv).trans MulEquiv.prodUnits
  have hMp : M ∣ p * M := dvd_mul_left M p
  have hpM : p ∣ p * M := dvd_mul_right p M
  have hcard_ratio : Fintype.card (ZMod (p * M))ˣ = (p - 1) * Fintype.card (ZMod M)ˣ := by
    simp only [ZMod.card_units_eq_totient, Nat.totient_mul hcop, Nat.totient_prime hp]
  have hact : ∀ (a : (ZMod p)ˣ) (u₀ : (ZMod M)ˣ),
      Complex.cyclotomicRingHom (p * M) (eCRT.symm (a, u₀)) β =
        ∑ r : Fin p, Complex.cyclotomicRingHom M u₀ (α r) * zeta p ^ (a.val.val * r.val) := by
    intro a u₀
    have hmapM : ZMod.unitsMap hMp (eCRT.symm (a, u₀)) = u₀ := by
      have h1 := congrArg Prod.snd (eCRT.apply_symm_apply (a, u₀))
      have h2 : (eCRT (eCRT.symm (a, u₀))).snd = ZMod.unitsMap hMp (eCRT.symm (a, u₀)) := by
        apply Units.ext
        have hhom : (RingHom.snd (ZMod p) (ZMod M)).comp (ZMod.chineseRemainder hcop).toRingHom =
            ZMod.castHom hMp (ZMod M) := Subsingleton.elim _ _
        exact congrArg (fun f : ZMod (p * M) →+* ZMod M => f (eCRT.symm (a, u₀)).val) hhom
      rw [← h2, h1]
    have hmapp : ZMod.unitsMap hpM (eCRT.symm (a, u₀)) = a := by
      have h1 := congrArg Prod.fst (eCRT.apply_symm_apply (a, u₀))
      have h2 : (eCRT (eCRT.symm (a, u₀))).fst = ZMod.unitsMap hpM (eCRT.symm (a, u₀)) := by
        apply Units.ext
        have hhom : (RingHom.fst (ZMod p) (ZMod M)).comp (ZMod.chineseRemainder hcop).toRingHom =
            ZMod.castHom hpM (ZMod p) := Subsingleton.elim _ _
        exact congrArg (fun f : ZMod (p * M) →+* ZMod p => f (eCRT.symm (a, u₀)).val) hhom
      rw [← h2, h1]
    rw [hβ_eq, map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_mul, map_pow, cyclotomicRingHom_agree_of_dvd hMp _ (hα_mem r), hmapM,
      cyclotomicRingHom_agree_of_dvd hpM _ zeta_mem_cyclotomicIntermediateField, hmapp,
      cyclotomicRingHom_zeta, ← pow_mul]
  rw [normTrace_eq_avg_cyclotomic hmem]
  have hsum_eq : 2 * ∑ u : (ZMod (p * M))ˣ, ‖Complex.cyclotomicRingHom (p * M) u β‖ ^ 2 =
      ∑ r : Fin p, ∑ s : Fin p,
        ∑ u₀ : (ZMod M)ˣ, ‖Complex.cyclotomicRingHom M u₀ (α r - α s)‖ ^ 2 := by
    rw [← Equiv.sum_comp eCRT.symm.toEquiv, Fintype.sum_prod_type_right, Finset.mul_sum]
    have hinner : ∀ u₀ : (ZMod M)ˣ,
        2 * ∑ a : (ZMod p)ˣ, ‖Complex.cyclotomicRingHom (p * M) (eCRT.symm (a, u₀)) β‖ ^ 2 =
          ∑ r : Fin p, ∑ s : Fin p, ‖Complex.cyclotomicRingHom M u₀ (α r - α s)‖ ^ 2 := fun u₀ => by
      simp_rw [hact _ u₀, map_sub]
      exact parseval_units_prime hp (fun r => Complex.cyclotomicRingHom M u₀ (α r))
    simp_rw [MulEquiv.toEquiv_eq_coe, EquivLike.coe_coe, hinner]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_comm
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have : 2 ≤ p := hp.two_le; exact_mod_cast (by omega : 0 < (p : ℤ) - 1)
  have hMcard_pos : (0 : ℝ) < (Fintype.card (ZMod M)ˣ : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨1⟩
  have hcard_cast : (Fintype.card (ZMod (p * M))ˣ : ℝ) =
      ((p : ℝ) - 1) * (Fintype.card (ZMod M)ˣ : ℝ) := by
    rw [hcard_ratio, Nat.cast_mul, Nat.cast_sub hp.one_le, Nat.cast_one]
  rw [hcard_cast]
  have h1 : 2 * ((p : ℝ) - 1) *
      ((∑ u : (ZMod (p * M))ˣ, ‖Complex.cyclotomicRingHom (p * M) u β‖ ^ 2) /
        (((p : ℝ) - 1) * (Fintype.card (ZMod M)ˣ : ℝ))) =
      (2 * ∑ u : (ZMod (p * M))ˣ, ‖Complex.cyclotomicRingHom (p * M) u β‖ ^ 2) /
        (Fintype.card (ZMod M)ˣ : ℝ) := by field_simp
  rw [h1, hsum_eq, Finset.sum_div]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun s _ =>
    (normTrace_eq_avg_cyclotomic (Subalgebra.sub_mem _ (hα_mem r) (hα_mem s))).symm

/-- **The decomposition of Section 6 and the first formula of Section 6.4.** Let `p` be a prime
not dividing `M`. Every algebraic integer `β ∈ ℚ(ζ_{pM})` can be written as
`β = ∑ r : Fin p, α r * ζ_p ^ r` with each `α r` an algebraic integer in `ℚ(ζ_M)`, and for the
coefficients constructed here
`2 * (p - 1) * normTrace β = ∑ r : Fin p, ∑ s : Fin p, normTrace (α r - α s)`.

The right-hand side runs over all ordered pairs; this is Equation 3.9 of Cassels, which the paper
writes as `(p - 1) ℳ(β) = (p - X) ∑ ℳ(α_i) + ∑_{i < j} ℳ(α_i - α_j)` with `X` the number of
nonzero coefficients. -/
theorem exists_decomp_prime_coprime {p M : ℕ} (hp : p.Prime) (hM : 0 < M) (hcop : Nat.Coprime p M)
    {β : ℂ} (hint : IsIntegral ℤ β) (hmem : β ∈ Complex.cyclotomicIntermediateField (p * M)) :
    ∃ α : Fin p → ℂ,
      (∀ r, IsIntegral ℤ (α r) ∧ α r ∈ Complex.cyclotomicIntermediateField M) ∧
      β = ∑ r : Fin p, α r * zeta p ^ r.val ∧
      2 * ((p : ℝ) - 1) * normTrace β =
        ∑ r : Fin p, ∑ s : Fin p, normTrace (α r - α s) := by
  have : NeZero M := ⟨hM.ne'⟩
  have hN : 0 < p * M := Nat.mul_pos hp.pos hM
  obtain ⟨f, hf⟩ := exists_intPoly_eq_of_isCyclotomicInt hN hint hmem
  have hbez : (Nat.gcdA p M : ℤ) * (p : ℤ) + (Nat.gcdB p M : ℤ) * (M : ℤ) = 1 := by
    have := Nat.gcd_eq_gcd_ab p M; rw [hcop.gcd_eq_one] at this; push_cast at this; linarith
  set aZ : ℤ := Nat.gcdA p M
  set bZ : ℤ := Nat.gcdB p M
  have hzeta_split : zeta (p * M) = zeta M ^ aZ * zeta p ^ bZ := by
    have h1 : zeta (p * M) ^ ((p : ℤ) * aZ + (M : ℤ) * bZ) = zeta (p * M) := by
      have : (p : ℤ) * aZ + (M : ℤ) * bZ = 1 := by linarith
      rw [this, zpow_one]
    rw [← h1, zpow_add₀ (zeta_ne_zero _), zpow_mul, zpow_mul, zpow_natCast, zpow_natCast,
      zeta_mul_pow_left hp.pos hM, mul_comm p M, zeta_mul_pow_left hM hp.pos]
  let rem : ℕ → Fin p := fun i => ⟨((bZ * (i : ℤ)) % (p : ℤ)).toNat, by
    have hp0 : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
    have hnn : 0 ≤ (bZ * (i : ℤ)) % (p : ℤ) := Int.emod_nonneg _ hp0.ne'
    have hlt : (bZ * (i : ℤ)) % (p : ℤ) < (p : ℤ) := Int.emod_lt_of_pos _ hp0
    omega⟩
  let α : Fin p → ℂ := fun r =>
    ∑ i ∈ f.support.filter (fun i => rem i = r), (f.coeff i : ℂ) * zeta M ^ (aZ * (i : ℤ))
  have hα_good : ∀ r : Fin p,
      IsIntegral ℤ (α r) ∧ α r ∈ Complex.cyclotomicIntermediateField M := fun r =>
    ⟨Subalgebra.sum_mem (integralClosure ℤ ℂ) fun i _ =>
      Subalgebra.mul_mem (integralClosure ℤ ℂ) (isIntegral_intCast (f.coeff i))
        ((isRootOfUnity_zeta hM).zpow _).isIntegral,
      Subalgebra.sum_mem _ fun i _ => Subalgebra.mul_mem _ (by
        have : (f.coeff i : ℂ) = algebraMap ℚ ℂ (f.coeff i : ℚ) := by simp
        rw [this]; exact algebraMap_mem _ _)
        (zpow_mem zeta_mem_cyclotomicIntermediateField _)⟩
  have hβ_eq : β = ∑ r : Fin p, α r * zeta p ^ r.val := by
    rw [hf]
    have hpart : f.support = Finset.biUnion Finset.univ
        (fun r : Fin p => f.support.filter (fun i => rem i = r)) := by
      ext i; simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
      exact ⟨fun hi => ⟨rem i, hi, rfl⟩, fun ⟨_, hi, _⟩ => hi⟩
    have hdisj : Set.PairwiseDisjoint (Set.univ : Set (Fin p))
        (fun r : Fin p => f.support.filter (fun i => rem i = r)) := by
      intro r _ s _ hrs
      -- Unfold `PairwiseDisjoint` to `Disjoint` on `rem` fibers.
      change Disjoint _ _
      rw [Finset.disjoint_left]; intro i hr hs
      exact hrs ((Finset.mem_filter.mp hr).right.symm.trans (Finset.mem_filter.mp hs).right)
    conv_lhs => rw [hpart]
    rw [Finset.sum_biUnion (fun r _ s _ hrs => hdisj (Set.mem_univ r) (Set.mem_univ s) hrs)]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hri : rem i = r := (Finset.mem_filter.mp hi).right
    rw [hzeta_split, mul_pow, ← zpow_natCast (zeta M ^ aZ), ← zpow_mul,
      ← zpow_natCast (zeta p ^ bZ), ← zpow_mul, mul_assoc]
    congr 2
    have hmod_eq : ((r.val : ℤ)) = (bZ * (i : ℤ)) % (p : ℤ) := by
      rw [← hri]; dsimp only [rem]
      have hp0 : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
      exact Int.toNat_of_nonneg (Int.emod_nonneg _ hp0.ne')
    have hdiv := Int.mul_ediv_add_emod (bZ * (i : ℤ)) (p : ℤ)
    rw [← hmod_eq] at hdiv
    rw [← hdiv, zpow_add₀ (zeta_ne_zero p), zpow_mul, zpow_natCast, zeta_pow_self, one_zpow,
      one_mul, zpow_natCast]
  exact ⟨α, hα_good, hβ_eq,
    gcb_normTrace_eq_double_sum_of_coprime hp hM hcop hmem (fun r => (hα_good r).right) hβ_eq⟩

/-! ### Cassels' Lemma 2 and the conductor bound for `normTrace β < 9/4` -/

/-- Lower bounds for the double sum `∑ r, ∑ s, normTrace (α r - α s)` over a family
`α : Fin p → ℂ` of cyclotomic integers. There is a value `c` taken `m ≥ 1` times such that the
double sum is at least `p * (p - m)` and at least `2 * m * ∑ normTrace (α r - c)`, the last sum
over the `r` with `α r ≠ c`. (The proof takes `c` to be a most frequent value.) -/
private lemma double_sum_normTrace_ge_mul_sub_max_freq {p : ℕ} (hp : 0 < p) (α : Fin p → ℂ)
    (hcyc : ∀ r, IsCyclotomicInt (α r)) :
    ∃ c : ℂ,
      let m := (Finset.univ.filter (fun r : Fin p => α r = c)).card
      1 ≤ m ∧
      (p : ℝ) * ((p : ℝ) - (m : ℝ)) ≤ ∑ r : Fin p, ∑ s : Fin p, normTrace (α r - α s) ∧
      2 * ((m : ℝ) * ∑ r ∈ Finset.univ.filter (fun r : Fin p => α r ≠ c),
        normTrace (α r - c)) ≤ ∑ r : Fin p, ∑ s : Fin p, normTrace (α r - α s) := by
  classical
  have hint : ∀ r, IsIntegral ℤ (α r) := fun r => (hcyc r).isIntegral
  let freq : Fin p → ℕ := fun r => (Finset.univ.filter (fun s : Fin p => α s = α r)).card
  have hne : (Finset.univ : Finset (Fin p)).Nonempty := ⟨⟨0, hp⟩, Finset.mem_univ _⟩
  obtain ⟨r₀, _, hr₀_max⟩ := Finset.exists_max_image Finset.univ freq hne
  refine ⟨α r₀, ?_, ?_, ?_⟩
  · exact Finset.card_pos.mpr ⟨r₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  · -- For every r : Fin p, the number of s with α s ≠ α r is p - freq r ≥ p - freq r₀
    have hrow : ∀ r : Fin p,
        ((p : ℝ) - (freq r₀ : ℝ)) ≤ ∑ s : Fin p, normTrace (α r - α s) := by
      intro r
      have hge1 : ∀ s ∈ Finset.univ.filter (fun s : Fin p => α s ≠ α r),
          (1 : ℝ) ≤ normTrace (α r - α s) := fun s hs =>
        one_le_normTrace_of_ne_zero ((hint r).sub (hint s))
          (sub_ne_zero.mpr (Finset.mem_filter.mp hs).right.symm)
      have hsum_ge : ((Finset.univ.filter (fun s : Fin p => α s ≠ α r)).card : ℝ) ≤
          ∑ s : Fin p, normTrace (α r - α s) := by
        calc ((Finset.univ.filter (fun s : Fin p => α s ≠ α r)).card : ℝ)
            = ∑ _s ∈ Finset.univ.filter (fun s : Fin p => α s ≠ α r), (1 : ℝ) := by simp
          _ ≤ ∑ s ∈ Finset.univ.filter (fun s : Fin p => α s ≠ α r), normTrace (α r - α s) :=
              Finset.sum_le_sum hge1
          _ ≤ ∑ s : Fin p, normTrace (α r - α s) :=
              Finset.sum_le_univ_sum_of_nonneg (fun s => normTrace_nonneg _)
      have hcard_add : (Finset.univ.filter (fun s : Fin p => α s ≠ α r)).card + freq r = p := by
        have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin p)))
          (p := fun s : Fin p => α s = α r)
        simpa [freq, add_comm] using this
      have hle : freq r ≤ freq r₀ := hr₀_max r (Finset.mem_univ r)
      have hcast : (p : ℝ) - (freq r₀ : ℝ) ≤
          ((Finset.univ.filter (fun s : Fin p => α s ≠ α r)).card : ℝ) := by
        have : p - freq r₀ ≤ (Finset.univ.filter (fun s : Fin p => α s ≠ α r)).card := by omega
        have h1 : freq r₀ ≤ p := by
          simpa using Finset.card_le_univ (Finset.univ.filter (fun s : Fin p => α s = α r₀))
        have hcast1 : ((p - freq r₀ : ℕ) : ℝ) = (p : ℝ) - (freq r₀ : ℝ) := Nat.cast_sub h1
        rw [← hcast1]
        exact_mod_cast this
      exact hcast.trans hsum_ge
    calc (p : ℝ) * ((p : ℝ) - (freq r₀ : ℝ))
        = ∑ _r : Fin p, ((p : ℝ) - (freq r₀ : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ r : Fin p, ∑ s : Fin p, normTrace (α r - α s) := Finset.sum_le_sum fun r _ => hrow r
  · -- Split the double sum over r ∈ S, s ∉ S and r ∉ S, s ∈ S where S = {r | α r ≠ α r₀}
    set S := Finset.univ.filter (fun r : Fin p => α r ≠ α r₀)
    set T := Finset.univ.filter (fun r : Fin p => α r = α r₀)
    have hdisj : Disjoint S T := by
      rw [Finset.disjoint_left]; intro r hr ht
      exact (Finset.mem_filter.mp hr).right (Finset.mem_filter.mp ht).right
    have hunion : S ∪ T = Finset.univ := by
      ext r; simp only [S, T, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      exact ne_or_eq (α r) (α r₀)
    have hsplit : ∑ r : Fin p, ∑ s : Fin p, normTrace (α r - α s) =
        (∑ r ∈ S, ∑ s ∈ T, normTrace (α r - α s)) +
        (∑ r ∈ T, ∑ s ∈ S, normTrace (α r - α s)) +
        (∑ r ∈ S, ∑ s ∈ S, normTrace (α r - α s)) +
        (∑ r ∈ T, ∑ s ∈ T, normTrace (α r - α s)) := by
      have hinner : ∀ r : Fin p, ∑ s : Fin p, normTrace (α r - α s) =
          (∑ s ∈ S, normTrace (α r - α s)) + (∑ s ∈ T, normTrace (α r - α s)) := fun r => by
        rw [← hunion, Finset.sum_union hdisj]
      simp_rw [hinner]
      rw [← hunion, Finset.sum_union hdisj, Finset.sum_add_distrib, Finset.sum_add_distrib]
      ring
    have hST : ∑ r ∈ S, ∑ s ∈ T, normTrace (α r - α s) =
        (T.card : ℝ) * ∑ r ∈ S, normTrace (α r - α r₀) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      have : ∑ s ∈ T, normTrace (α r - α s) = ∑ _s ∈ T, normTrace (α r - α r₀) :=
        Finset.sum_congr rfl fun s hs => by rw [(Finset.mem_filter.mp hs).right]
      rw [this, Finset.sum_const, nsmul_eq_mul]
    have hTS : ∑ r ∈ T, ∑ s ∈ S, normTrace (α r - α s) =
        (T.card : ℝ) * ∑ s ∈ S, normTrace (α s - α r₀) := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      have hneg : ∀ r ∈ T, normTrace (α r - α s) = normTrace (α s - α r₀) := fun r hr => by
        rw [(Finset.mem_filter.mp hr).right]
        have hsub : α r₀ - α s = -(α s - α r₀) := by ring
        rw [hsub]
        exact normTrace_neg ((hcyc s).sub (hcyc r₀))
      rw [Finset.sum_congr rfl hneg, Finset.sum_const, nsmul_eq_mul]
    have hSS : 0 ≤ ∑ r ∈ S, ∑ s ∈ S, normTrace (α r - α s) :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => normTrace_nonneg _
    have hTT : 0 ≤ ∑ r ∈ T, ∑ s ∈ T, normTrace (α r - α s) :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => normTrace_nonneg _
    linarith

/-- For odd `M`, `ℚ(ζ_{2M}) = ℚ(ζ_M)`. -/
private lemma cyclotomicIntermediateField_two_mul_odd {M : ℕ} (hM : 0 < M) (hodd : Odd M) :
    Complex.cyclotomicIntermediateField (2 * M) = Complex.cyclotomicIntermediateField M := by
  have : NeZero M := ⟨hM.ne'⟩
  have h2M : 0 < 2 * M := by omega
  apply le_antisymm
  · rw [Complex.cyclotomicIntermediateField_le_iff]
    intro z _ hz
    have hzsq : (z ^ M) ^ 2 = 1 := by rw [← pow_mul, mul_comm]; exact hz
    rcases sq_eq_one_iff.mp hzsq with h1 | hm1
    · exact Complex.mem_cyclotomicIntermediateField_of_pow_eq_one h1
    · have hneg : (-z) ^ M = 1 := by rw [neg_pow, hodd.neg_one_pow, hm1]; ring
      simpa using neg_mem (Complex.mem_cyclotomicIntermediateField_of_pow_eq_one hneg)
  · exact Complex.cyclotomicIntermediateField_le_of_dvd h2M.ne' (dvd_mul_left M 2)

/-- The `p`-th roots of unity sum to zero: `∑ r : Fin p, ζ_p ^ r = 0`. -/
private lemma gcb_sum_zeta_prime_eq_zero {p : ℕ} (hp : p.Prime) :
    ∑ r : Fin p, zeta p ^ r.val = 0 := by
  have h := sum_zeta_prime_pow hp (k := 1)
  have hnd : ¬ ((p : ℤ) ∣ 1) := fun hd => by
    have : p ≤ 1 := by exact_mod_cast Int.le_of_dvd one_pos hd
    have := hp.two_le; omega
  rw [ite_eq_right hnd] at h; simpa using h

/-- If `N` is minimal such that some root-of-unity multiple of `α` lies in `ℚ(ζ_N)`, and
`4 ∤ N`, then `N` is odd. -/
private lemma gcb_not_two_dvd_min_conductor {N : ℕ} {α ξ : ℂ} (hξ : IsRootOfUnity ξ)
    (hmem : ξ * α ∈ Complex.cyclotomicIntermediateField N)
    (hNmin : ∀ N' < N, ¬ (0 < N' ∧ ∃ ξ' : ℂ, IsRootOfUnity ξ' ∧
      ξ' * α ∈ Complex.cyclotomicIntermediateField N'))
    (hsqfree2 : ¬ 2 * 2 ∣ N) : ¬ 2 ∣ N := by
  rintro ⟨M, hNM⟩
  have hM_pos : 0 < M := Nat.pos_of_ne_zero (fun h => by
    rw [h, mul_zero] at hNM
    have h0 : 0 < N := by by_contra hle; subst hNM; exact hsqfree2 ⟨0, by simp⟩
    omega)
  have hM_odd : Odd M := by
    rw [Nat.odd_iff]; by_contra hMeven
    obtain ⟨k, rfl⟩ := Nat.dvd_of_mod_eq_zero (by omega : M % 2 = 0)
    exact hsqfree2 ⟨k, by rw [hNM]; ring⟩
  have hM_lt : M < N := by omega
  have hmem2 : ξ * α ∈ Complex.cyclotomicIntermediateField (2 * M) := hNM ▸ hmem
  rw [cyclotomicIntermediateField_two_mul_odd hM_pos hM_odd] at hmem2
  exact hNmin M hM_lt ⟨hM_pos, ξ, hξ, hmem2⟩

open Classical in
/-- With `N` minimal as in `gcb_not_two_dvd_min_conductor` and `M < N`, an expansion
`ξ * α = ∑ r, γ r * ζ_{pM} ^ r` over `ℚ(ζ_M)` of a nonzero `ξ * α` has at least two nonzero
coefficients. -/
private lemma gcb_two_le_support_dvd {N p M : ℕ} (hp : p.Prime) (hM : 0 < M) (hM_lt : M < N)
    {α ξ : ℂ} (hξ : IsRootOfUnity ξ) (hβ_ne : ξ * α ≠ 0)
    (hNmin : ∀ N' < N, ¬ (0 < N' ∧ ∃ ξ' : ℂ, IsRootOfUnity ξ' ∧
      ξ' * α ∈ Complex.cyclotomicIntermediateField N'))
    {γ : Fin p → ℂ} (hγ_mem : ∀ r, γ r ∈ Complex.cyclotomicIntermediateField M)
    (hβ_sum : ξ * α = ∑ r : Fin p, γ r * zeta (p * M) ^ r.val) :
    2 ≤ (Finset.univ.filter (fun r : Fin p => γ r ≠ 0)).card := by
  set S := Finset.univ.filter (fun r : Fin p => γ r ≠ 0)
  by_contra hlt2
  have hsub := Finset.card_le_one.mp (by omega : S.card ≤ 1)
  by_cases hSne : S.Nonempty
  · obtain ⟨r₀, hr₀⟩ := hSne
    have hβ_single : ξ * α = γ r₀ * zeta (p * M) ^ r₀.val := by
      rw [hβ_sum, Finset.sum_eq_single r₀]
      · intro r _ hrr
        have h0 : γ r = 0 := by simpa [S] using fun hr => hrr (hsub r hr r₀ hr₀)
        rw [h0, zero_mul]
      · simp
    have hrot : (zeta (p * M) ^ r₀.val)⁻¹ * ξ * α ∈ Complex.cyclotomicIntermediateField M := by
      have h1 : (zeta (p * M) ^ r₀.val)⁻¹ * (ξ * α) = γ r₀ := by
        rw [hβ_single, mul_comm (γ r₀), inv_mul_cancel_left₀ (pow_ne_zero _ (zeta_ne_zero _))]
      rw [mul_assoc, h1]; exact hγ_mem r₀
    exact hNmin M hM_lt ⟨hM, (zeta (p * M) ^ r₀.val)⁻¹ * ξ,
      ((isRootOfUnity_zeta (Nat.mul_pos hp.pos hM)).pow _).inv.mul hξ, hrot⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hSne
    exact hβ_ne (by
      rw [hβ_sum]; refine Finset.sum_eq_zero fun r _ => ?_
      have h0 : γ r = 0 := by
        by_contra hne
        exact Finset.notMem_empty r (hSne ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
      rw [h0, zero_mul])

open Classical in
/-- With `N` minimal and `M < N`, in an expansion `ξ * α = ∑ r, γ r * ζ_p ^ r` over `ℚ(ζ_M)` one
may subtract any `c ∈ ℚ(ζ_M)` from all coefficients, and at least two `γ r` differ from `c`. -/
private lemma gcb_two_le_shift_support_coprime {N p M : ℕ} (hp : p.Prime) (hM : 0 < M)
    (hM_lt : M < N) {α ξ c : ℂ} (hξ : IsRootOfUnity ξ) (hβ_ne : ξ * α ≠ 0)
    (hNmin : ∀ N' < N, ¬ (0 < N' ∧ ∃ ξ' : ℂ, IsRootOfUnity ξ' ∧
      ξ' * α ∈ Complex.cyclotomicIntermediateField N'))
    {γ : Fin p → ℂ} (hγ_mem : ∀ r, γ r ∈ Complex.cyclotomicIntermediateField M)
    (hc_mem : c ∈ Complex.cyclotomicIntermediateField M)
    (hβ_sum : ξ * α = ∑ r : Fin p, γ r * zeta p ^ r.val) :
    ξ * α = ∑ r : Fin p, (γ r - c) * zeta p ^ r.val ∧
    2 ≤ (Finset.univ.filter (fun r : Fin p => γ r ≠ c)).card := by
  have hβ_shift : ξ * α = ∑ r : Fin p, (γ r - c) * zeta p ^ r.val := by
    rw [hβ_sum]
    have h1 : ∑ r : Fin p, (γ r - c) * zeta p ^ r.val =
        (∑ r : Fin p, γ r * zeta p ^ r.val) - c * ∑ r : Fin p, zeta p ^ r.val := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
    rw [h1, gcb_sum_zeta_prime_eq_zero hp, mul_zero, sub_zero]
  refine ⟨hβ_shift, ?_⟩
  set S := Finset.univ.filter (fun r : Fin p => γ r ≠ c)
  by_contra hlt2
  have hsub := Finset.card_le_one.mp (by omega : S.card ≤ 1)
  by_cases hSne : S.Nonempty
  · obtain ⟨r₀, hr₀⟩ := hSne
    have hβ_single : ξ * α = (γ r₀ - c) * zeta p ^ r₀.val := by
      rw [hβ_shift, Finset.sum_eq_single r₀]
      · intro r _ hrr
        have heq : γ r = c := by simpa [S] using fun hr => hrr (hsub r hr r₀ hr₀)
        rw [heq, sub_self, zero_mul]
      · simp
    have hrot : (zeta p ^ r₀.val)⁻¹ * ξ * α ∈ Complex.cyclotomicIntermediateField M := by
      have h1 : (zeta p ^ r₀.val)⁻¹ * (ξ * α) = γ r₀ - c := by
        rw [hβ_single, mul_comm (γ r₀ - c), inv_mul_cancel_left₀ (pow_ne_zero _ (zeta_ne_zero _))]
      rw [mul_assoc, h1]; exact Subalgebra.sub_mem _ (hγ_mem r₀) hc_mem
    exact hNmin M hM_lt ⟨hM, (zeta p ^ r₀.val)⁻¹ * ξ,
      ((isRootOfUnity_zeta hp.pos).pow _).inv.mul hξ, hrot⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hSne
    exact hβ_ne (by
      rw [hβ_shift]; refine Finset.sum_eq_zero fun r _ => ?_
      have heq : γ r = c := by
        by_contra hne
        exact Finset.notMem_empty r (hSne ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
      rw [heq, sub_self, zero_mul])

/-- Cassels' Lemma 2 for rational integers: an integer `β ∉ {0, 1, -1}` has `normTrace β ≥ 3/2`. -/
private lemma gcb_three_halves_of_conductor_one {β : ℂ} (hβ_int : IsIntegral ℤ β)
    (hβ_ne : β ≠ 0) (hβ_nr : ¬ IsRootOfUnity β)
    (hmemQ : β ∈ Complex.cyclotomicIntermediateField 1) : (3 / 2 : ℝ) ≤ normTrace β := by
  have : NeZero (1 : ℕ) := ⟨one_ne_zero⟩
  obtain ⟨f, hf⟩ := exists_intPoly_eq_of_isCyclotomicInt one_pos hβ_int hmemQ
  have hzeta1 : zeta 1 = 1 := by
    rw [zeta_def_of_ne_zero one_ne_zero]; simp [Complex.exp_two_pi_mul_I]
  obtain ⟨k, hk⟩ : ∃ k : ℤ, β = (k : ℂ) := ⟨∑ i ∈ f.support, f.coeff i, by rw [hf]; simp [hzeta1]⟩
  have hk0 : k ≠ 0 := fun h => hβ_ne (by simp [hk, h])
  have hk1 : k ≠ 1 := fun h => hβ_nr (by rw [hk, h]; simp [isRootOfUnity_one])
  have hkm1 : k ≠ -1 := fun h => hβ_nr (by rw [hk, h]; simp [isRootOfUnity_neg_one])
  have hk2 : (2 : ℝ) ≤ |(k : ℝ)| := by
    have : (2 : ℤ) ≤ |k| := by
      rcases le_or_gt 0 k with h | h
      · rw [abs_of_nonneg h]; omega
      · rw [abs_of_neg h]; omega
    exact_mod_cast this
  rw [normTrace_eq_avg_cyclotomic hmemQ]
  have hcard1 : Fintype.card (ZMod 1)ˣ = 1 := by rw [ZMod.card_units_eq_totient]; decide
  have hsum1 : ∑ u : (ZMod 1)ˣ, ‖Complex.cyclotomicRingHom 1 u β‖ ^ 2 = ‖β‖ ^ 2 := by
    rw [Finset.sum_eq_single (1 : (ZMod 1)ˣ)]
    · simp [hk]
    · intro u _ hu; exact absurd (Subsingleton.elim u 1) hu
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum1, hcard1, Nat.cast_one, div_one, hk, Complex.norm_intCast]; nlinarith

open Classical in
/-- The case `p = 3` of Cassels' Lemma 2 for an expansion `ξ * α = ∑ r, (γ r - c) * ζ_3 ^ r` over
`ℚ(ζ_M)`, `M < N`, in which some coefficient `γ r` equals `c` and at least two differ from `c`. -/
private lemma gcb_three_halves_prime_three {N p M : ℕ} (hp : p.Prime) (hp3 : p = 3)
    (hM_pos : 0 < M) (hM_lt : M < N) {α ξ c : ℂ} (hξ : IsRootOfUnity ξ)
    (hNmin : ∀ N' < N, ¬ (0 < N' ∧ ∃ ξ' : ℂ, IsRootOfUnity ξ' ∧
      ξ' * α ∈ Complex.cyclotomicIntermediateField N'))
    {γ : Fin p → ℂ}
    (hγ_good : ∀ r, IsIntegral ℤ (γ r) ∧ γ r ∈ Complex.cyclotomicIntermediateField M)
    (hβ_shift : ξ * α = ∑ r : Fin p, (γ r - c) * zeta p ^ r.val)
    (hM_sum : 2 * ((p : ℝ) - 1) * normTrace (ξ * α) =
      ∑ r : Fin p, ∑ s : Fin p, normTrace (γ r - γ s))
    (hm1 : 1 ≤ (Finset.univ.filter (fun r : Fin p => γ r = c)).card)
    (hS2 : 2 ≤ (Finset.univ.filter (fun r : Fin p => γ r ≠ c)).card) :
    (3 / 2 : ℝ) ≤ normTrace (ξ * α) := by
  set S := Finset.univ.filter (fun r : Fin p => γ r ≠ c)
  have hSm : S.card + (Finset.univ.filter (fun r : Fin p => γ r = c)).card = p := by
    simpa [S, add_comm] using Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin p))) (p := fun r : Fin p => γ r = c)
  have hm_eq : (Finset.univ.filter (fun r : Fin p => γ r = c)).card = 1 := by omega
  obtain ⟨r₁, r₂, hr₁₂, hS_pair⟩ := Finset.card_eq_two.mp (by omega : S.card = 2)
  have hr₁_ne : γ r₁ ≠ c := (Finset.mem_filter.mp (by rw [hS_pair]; simp : r₁ ∈ S)).right
  have hr₂_ne : γ r₂ ≠ c := (Finset.mem_filter.mp (by rw [hS_pair]; simp : r₂ ∈ S)).right
  obtain ⟨r₃, hr₃⟩ := Finset.card_pos.mp hm1
  have hr₃_eq : γ r₃ = c := (Finset.mem_filter.mp hr₃).right
  have hγ_ne : γ r₁ ≠ γ r₂ := by
    intro heq
    have hr₃_notS : r₃ ∉ S := by simp [S, hr₃_eq]
    have hr₃1 : r₃ ≠ r₁ := fun h => hr₃_notS (hS_pair.symm ▸ h ▸ Finset.mem_insert_self _ _)
    have hr₃2 : r₃ ≠ r₂ := fun h =>
      hr₃_notS (hS_pair.symm ▸ h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have h3sum : zeta p ^ r₁.val + zeta p ^ r₂.val + zeta p ^ r₃.val = 0 := by
      have huniv : Finset.univ = ({r₁, r₂, r₃} : Finset (Fin p)) := by
        symm; apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
        rw [Finset.card_univ, Fintype.card_fin,
          Finset.card_insert_of_notMem (by simp [hr₁₂, hr₃1.symm]),
          Finset.card_insert_of_notMem (by simp [hr₃2.symm]), Finset.card_singleton]; omega
      rw [← gcb_sum_zeta_prime_eq_zero hp, huniv,
        Finset.sum_insert (by simp [hr₁₂, hr₃1.symm]),
        Finset.sum_insert (by simp [hr₃2.symm]), Finset.sum_singleton]; ring
    have hβ_single : ξ * α = -(γ r₁ - c) * zeta p ^ r₃.val := by
      have hsub_s : ∑ r : Fin p, (γ r - c) * zeta p ^ r.val = ∑ r ∈ S, (γ r - c) * zeta p ^ r.val :=
        (Finset.sum_subset (Finset.subset_univ S) fun r _ hr => by
          have : γ r = c := by simpa [S] using hr
          rw [this, sub_self, zero_mul]).symm
      rw [hβ_shift, hsub_s, hS_pair, Finset.sum_pair hr₁₂, ← heq]
      linear_combination (γ r₁ - c) * h3sum
    have hrot : (-(zeta p ^ r₃.val))⁻¹ * ξ * α ∈ Complex.cyclotomicIntermediateField M := by
      have h1 : (-(zeta p ^ r₃.val))⁻¹ * (ξ * α) = γ r₁ - c := by
        rw [hβ_single, show -(γ r₁ - c) * zeta p ^ r₃.val = (-(zeta p ^ r₃.val)) * (γ r₁ - c)
          by ring, inv_mul_cancel_left₀ (neg_ne_zero.mpr (pow_ne_zero _ (zeta_ne_zero _)))]
      rw [mul_assoc, h1]
      exact Subalgebra.sub_mem _ (hγ_good r₁).right (hr₃_eq ▸ (hγ_good r₃).right)
    exact hNmin M hM_lt ⟨hM_pos, (-(zeta p ^ r₃.val))⁻¹ * ξ,
      (((isRootOfUnity_zeta hp.pos).pow _).neg).inv.mul hξ, hrot⟩
  have hdistinct : ∀ r s : Fin p, r ≠ s → γ r ≠ γ s := by
    have huniv : ∀ r : Fin p, r = r₁ ∨ r = r₂ ∨ r = r₃ := fun r => by
      by_cases hrS : r ∈ S
      · rw [hS_pair, Finset.mem_insert, Finset.mem_singleton] at hrS
        rcases hrS with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
      · have hrc : γ r = c := by simpa [S] using hrS
        exact Or.inr (Or.inr (Finset.card_le_one.mp hm_eq.le r
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrc⟩) r₃ hr₃))
    intro r s hrs
    rcases huniv r with rfl | rfl | rfl <;> rcases huniv s with rfl | rfl | rfl
    · exact absurd rfl hrs
    · exact hγ_ne
    · rw [hr₃_eq]; exact hr₁_ne
    · exact hγ_ne.symm
    · exact absurd rfl hrs
    · rw [hr₃_eq]; exact hr₂_ne
    · rw [hr₃_eq]; exact hr₁_ne.symm
    · rw [hr₃_eq]; exact hr₂_ne.symm
    · exact absurd rfl hrs
  have hrow : ∀ r : Fin p, (2 : ℝ) ≤ ∑ s : Fin p, normTrace (γ r - γ s) := fun r =>
    calc (2 : ℝ) = ((Finset.univ.erase r).card : ℝ) := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, Fintype.card_fin]
          exact_mod_cast (by omega : 2 = p - 1)
      _ = ∑ _s ∈ Finset.univ.erase r, (1 : ℝ) := by simp
      _ ≤ ∑ s ∈ Finset.univ.erase r, normTrace (γ r - γ s) :=
          Finset.sum_le_sum fun s hs => one_le_normTrace_of_ne_zero
            ((hγ_good r).left.sub (hγ_good s).left)
            (sub_ne_zero.mpr (hdistinct r s (Finset.mem_erase.mp hs).left.symm))
      _ ≤ ∑ s : Fin p, normTrace (γ r - γ s) :=
          Finset.sum_le_univ_sum_of_nonneg (fun s => normTrace_nonneg _)
  have hge6 : (6 : ℝ) ≤ ∑ r : Fin p, ∑ s : Fin p, normTrace (γ r - γ s) :=
    calc (6 : ℝ) = ∑ _r : Fin p, (2 : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hp3]; norm_num
      _ ≤ ∑ r : Fin p, ∑ s : Fin p, normTrace (γ r - γ s) := Finset.sum_le_sum fun r _ => hrow r
  have hp3R : (p : ℝ) = 3 := by exact_mod_cast hp3
  rw [hp3R] at hM_sum; linarith

/-- **Lemma 5.1.3** (Cassels' Lemma 2). Every nonzero cyclotomic integer `α` that is not a root
of unity satisfies `3 / 2 ≤ normTrace α`. The paper's hypothesis `numRoots α ≥ 2` is equivalent
to `α ≠ 0` and `α` not a root of unity, by `numRoots_eq_zero_iff` and `numRoots_eq_one_iff`. -/
theorem three_halves_le_normTrace_of_not_rootOfUnity {α : ℂ} (hα : IsCyclotomicInt α)
    (hne : α ≠ 0) (hnr : ¬ IsRootOfUnity α) : (3 / 2 : ℝ) ≤ normTrace α := by
  classical
  have hex : ∃ N : ℕ, 0 < N ∧ ∃ ξ : ℂ, IsRootOfUnity ξ ∧
      ξ * α ∈ Complex.cyclotomicIntermediateField N := by
    obtain ⟨N, hN, hmem⟩ := hα.exists_mem_cyclotomic
    exact ⟨N, hN, 1, isRootOfUnity_one, by simpa using hmem⟩
  let N := Nat.find hex
  obtain ⟨hNpos, ξ, hξ, hmem⟩ := Nat.find_spec hex
  have hNmin : ∀ N' < N, ¬ (0 < N' ∧ ∃ ξ' : ℂ, IsRootOfUnity ξ' ∧
      ξ' * α ∈ Complex.cyclotomicIntermediateField N') := fun N' hlt => Nat.find_min hex hlt
  set β := ξ * α
  have hβ_cyc : IsCyclotomicInt β := (IsCyclotomicInt.of_isRootOfUnity hξ).mul hα
  have hβ_ne : β ≠ 0 := mul_ne_zero hξ.ne_zero hne
  have hβ_nr : ¬ IsRootOfUnity β := fun h =>
    hnr (by simpa [β, inv_mul_cancel_left₀ hξ.ne_zero] using hξ.inv.mul h)
  rw [← normTrace_mul_rootOfUnity hα hξ]
  by_cases hN1 : N = 1
  · exact gcb_three_halves_of_conductor_one hβ_cyc.isIntegral hβ_ne hβ_nr (hN1 ▸ hmem)
  have hN2 : 2 ≤ N := by omega
  by_cases hsq : ∃ p : ℕ, p.Prime ∧ p * p ∣ N
  · obtain ⟨p, hp, k, hk⟩ := hsq
    set M := p * k
    have hN_eq : N = p * M := by dsimp [M]; rw [hk]; ring
    have hM_pos : 0 < M := Nat.pos_of_ne_zero (fun h => by rw [h, mul_zero] at hN_eq; omega)
    have hM_lt : M < N := by rw [hN_eq]; exact lt_mul_of_one_lt_left hM_pos hp.one_lt
    obtain ⟨γ, hγ_good, hβ_sum, hM_sum⟩ :=
      exists_decomp_prime_dvd hp hM_pos (dvd_mul_right p k) hβ_cyc.isIntegral (hN_eq ▸ hmem)
    set S := Finset.univ.filter (fun r : Fin p => γ r ≠ 0)
    have hS2 : 2 ≤ S.card := gcb_two_le_support_dvd hp hM_pos hM_lt hξ hβ_ne hNmin
      (fun r => (hγ_good r).right) hβ_sum
    rw [hM_sum]
    have hge2 : (2 : ℝ) ≤ ∑ r : Fin p, normTrace (γ r) :=
      calc (2 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hS2
        _ = ∑ _r ∈ S, (1 : ℝ) := by simp
        _ ≤ ∑ r ∈ S, normTrace (γ r) := Finset.sum_le_sum fun r hr =>
            one_le_normTrace_of_ne_zero (hγ_good r).left (Finset.mem_filter.mp hr).right
        _ ≤ ∑ r : Fin p, normTrace (γ r) :=
            Finset.sum_le_univ_sum_of_nonneg (fun r => normTrace_nonneg _)
    linarith
  · have h2ndvd : ¬ 2 ∣ N :=
      gcb_not_two_dvd_min_conductor hξ hmem hNmin (fun h => hsq ⟨2, Nat.prime_two, h⟩)
    obtain ⟨p, hp, M, hNM⟩ := Nat.exists_prime_and_dvd (by omega : N ≠ 1)
    have hM_pos : 0 < M := Nat.pos_of_ne_zero (fun h => by rw [h, mul_zero] at hNM; omega)
    have hM_lt : M < N := by rw [hNM]; exact lt_mul_of_one_lt_left hM_pos hp.one_lt
    have hcop : Nat.Coprime p M := hp.coprime_iff_not_dvd.mpr fun hd =>
      hsq ⟨p, hp, by rw [hNM]; exact mul_dvd_mul_left p hd⟩
    obtain ⟨γ, hγ_good, hβ_sum, hM_sum⟩ :=
      exists_decomp_prime_coprime hp hM_pos hcop hβ_cyc.isIntegral (hNM ▸ hmem)
    obtain ⟨c, hm1, hbound1, hbound2⟩ := double_sum_normTrace_ge_mul_sub_max_freq hp.pos γ
      (fun r => isCyclotomicInt_iff.mpr ⟨(hγ_good r).left, M, hM_pos, (hγ_good r).right⟩)
    set m := (Finset.univ.filter (fun r : Fin p => γ r = c)).card
    set S := Finset.univ.filter (fun r : Fin p => γ r ≠ c)
    have hSm : S.card + m = p := by
      simpa [S, m, add_comm] using Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin p))) (p := fun r : Fin p => γ r = c)
    have hc_good : IsIntegral ℤ c ∧ c ∈ Complex.cyclotomicIntermediateField M := by
      obtain ⟨r₁, hr₁⟩ := Finset.card_pos.mp hm1
      rw [← (Finset.mem_filter.mp hr₁).right]; exact hγ_good r₁
    obtain ⟨hβ_shift, hS2⟩ := gcb_two_le_shift_support_coprime hp hM_pos hM_lt hξ hβ_ne hNmin
      (fun r => (hγ_good r).right) hc_good.right hβ_sum
    by_cases hp3 : p = 3
    · exact gcb_three_halves_prime_three hp hp3 hM_pos hM_lt hξ hNmin hγ_good hβ_shift
        hM_sum hm1 hS2
    · have hp5 : 5 ≤ p := by
        have hp2 : p ≠ 2 := fun h => h2ndvd (h ▸ ⟨M, hNM⟩)
        have hp4 : p ≠ 4 := fun h => by subst h; exact absurd hp (by decide)
        have := hp.two_le; omega
      by_cases hmid : 2 * m ≤ p - 1
      · have hcast : (2 : ℝ) * (m : ℝ) ≤ (p : ℝ) - 1 := by
          have h1 : (2 * m + 1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 2 * m + 1 ≤ p)
          linarith
        have hp5R : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
        nlinarith
      · have hSsum : (S.card : ℝ) ≤ ∑ r ∈ S, normTrace (γ r - c) :=
          calc (S.card : ℝ) = ∑ _r ∈ S, (1 : ℝ) := by simp
            _ ≤ ∑ r ∈ S, normTrace (γ r - c) := Finset.sum_le_sum fun r hr =>
                one_le_normTrace_of_ne_zero ((hγ_good r).left.sub hc_good.left)
                  (sub_ne_zero.mpr (Finset.mem_filter.mp hr).right)
        have hprod : 2 * (p - 2) ≤ S.card * m := by
          have hS_le : S.card ≤ p - 2 := by omega
          rw [show m = p - S.card by omega]
          zify [show 2 ≤ p by omega, show S.card ≤ p by omega] at hS2 hS_le ⊢; nlinarith
        have hprodR : (2 : ℝ) * ((p : ℝ) - 2) ≤ (S.card : ℝ) * (m : ℝ) := by
          have h1 : ((2 * (p - 2) : ℕ) : ℝ) ≤ ((S.card * m : ℕ) : ℝ) := by exact_mod_cast hprod
          rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ p)] at h1; simpa using h1
        have hp5R : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
        have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        nlinarith

/-- If `numRoots (ξ * β) ≥ 3`, `normTrace (ξ * β) < 9 / 4` and `N` is minimal with
`ξ * β ∈ ℚ(ζ_N)` among root-of-unity multiples of `β`, then `N` is squarefree. -/
private lemma gcb_squarefree_of_normTrace_lt {N : ℕ} (hNpos : 0 < N) {β ξ : ℂ}
    (hξ : IsRootOfUnity ξ) (hγ_cyc : IsCyclotomicInt (ξ * β)) (hγ_num : 3 ≤ numRoots (ξ * β))
    (hγ_M : normTrace (ξ * β) < 9 / 4) (hmem : ξ * β ∈ Complex.cyclotomicIntermediateField N)
    (hNmin : ∀ N' < N, ¬ (0 < N' ∧ ∃ ξ' : ℂ, IsRootOfUnity ξ' ∧
      ξ' * β ∈ Complex.cyclotomicIntermediateField N')) :
    ∀ p : ℕ, p.Prime → ¬ p * p ∣ N := by
  classical
  intro p hp ⟨k, hk⟩
  have hγ_ne : ξ * β ≠ 0 := fun h0 => by rw [h0, numRoots_zero] at hγ_num; omega
  set M := p * k
  have hN_eq : N = p * M := by dsimp [M]; rw [hk]; ring
  have hM_pos : 0 < M := Nat.pos_of_ne_zero (fun h => by rw [h, mul_zero] at hN_eq; omega)
  have hM_lt : M < N := by rw [hN_eq]; exact lt_mul_of_one_lt_left hM_pos hp.one_lt
  obtain ⟨α, hα_good, hγ_sum, hM_sum⟩ :=
    exists_decomp_prime_dvd hp hM_pos (dvd_mul_right p k) hγ_cyc.isIntegral (hN_eq ▸ hmem)
  set S := Finset.univ.filter (fun r : Fin p => α r ≠ 0)
  have hS2 : 2 ≤ S.card := gcb_two_le_support_dvd hp hM_pos hM_lt hξ hγ_ne hNmin
    (fun r => (hα_good r).right) hγ_sum
  by_cases hS3 : 3 ≤ S.card
  · have hge3 : (3 : ℝ) ≤ ∑ r : Fin p, normTrace (α r) :=
      calc (3 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hS3
        _ = ∑ _r ∈ S, (1 : ℝ) := by simp
        _ ≤ ∑ r ∈ S, normTrace (α r) := Finset.sum_le_sum fun r hr =>
            one_le_normTrace_of_ne_zero (hα_good r).left (Finset.mem_filter.mp hr).right
        _ ≤ ∑ r : Fin p, normTrace (α r) :=
            Finset.sum_le_univ_sum_of_nonneg (fun r => normTrace_nonneg _)
    linarith
  · obtain ⟨r₁, r₂, hr₁₂, hSpair⟩ := Finset.card_eq_two.mp (by omega : S.card = 2)
    have hr₁_ne : α r₁ ≠ 0 := (Finset.mem_filter.mp (by rw [hSpair]; simp : r₁ ∈ S)).right
    have hr₂_ne : α r₂ ≠ 0 := (Finset.mem_filter.mp (by rw [hSpair]; simp : r₂ ∈ S)).right
    have hα₁_cyc : IsCyclotomicInt (α r₁) :=
      isCyclotomicInt_iff.mpr ⟨(hα_good r₁).left, M, hM_pos, (hα_good r₁).right⟩
    have hα₂_cyc : IsCyclotomicInt (α r₂) :=
      isCyclotomicInt_iff.mpr ⟨(hα_good r₂).left, M, hM_pos, (hα_good r₂).right⟩
    have hnotboth : ¬ IsRootOfUnity (α r₁) ∨ ¬ IsRootOfUnity (α r₂) := by
      by_contra hboth; push Not at hboth
      have hγ_pair : ξ * β = α r₁ * zeta (p * M) ^ r₁.val + α r₂ * zeta (p * M) ^ r₂.val := by
        rw [hγ_sum, ← Finset.sum_subset (Finset.subset_univ S) (fun r _ hr => by
          have : α r = 0 := by simpa [S] using hr
          rw [this, zero_mul]), hSpair, Finset.sum_pair hr₁₂]
      have hle2 : numRoots (ξ * β) ≤ 2 := numRoots_le_of_eq_sum (k := 2)
        (fun i => if i = 0 then α r₁ * zeta (p * M) ^ r₁.val else α r₂ * zeta (p * M) ^ r₂.val)
        (fun i => by
          fin_cases i
          · exact hboth.left.mul ((isRootOfUnity_zeta (Nat.mul_pos hp.pos hM_pos)).pow _)
          · exact hboth.right.mul ((isRootOfUnity_zeta (Nat.mul_pos hp.pos hM_pos)).pow _))
        (by rw [Fin.sum_univ_two]; exact hγ_pair)
      omega
    have hsum_pair : normTrace (α r₁) + normTrace (α r₂) ≤ ∑ r : Fin p, normTrace (α r) := by
      rw [show normTrace (α r₁) + normTrace (α r₂) = ∑ r ∈ S, normTrace (α r) by
        rw [hSpair, Finset.sum_pair hr₁₂]]
      exact Finset.sum_le_univ_sum_of_nonneg (fun r => normTrace_nonneg _)
    rcases hnotboth with hnr1 | hnr2
    · have h1 := three_halves_le_normTrace_of_not_rootOfUnity hα₁_cyc hr₁_ne hnr1
      have h2 := one_le_normTrace_of_ne_zero (hα_good r₂).left hr₂_ne; linarith
    · have h1 := one_le_normTrace_of_ne_zero (hα_good r₁).left hr₁_ne
      have h2 := three_halves_le_normTrace_of_not_rootOfUnity hα₂_cyc hr₂_ne hnr2; linarith

/-- Under the hypotheses of `gcb_squarefree_of_normTrace_lt`, no prime `p ≥ 11` divides `N`. -/
private lemma gcb_no_prime_ge_11_of_normTrace_lt {N : ℕ} (hNpos : 0 < N) {β ξ : ℂ}
    (hξ : IsRootOfUnity ξ) (hγ_cyc : IsCyclotomicInt (ξ * β)) (hγ_num : 3 ≤ numRoots (ξ * β))
    (hγ_M : normTrace (ξ * β) < 9 / 4) (hmem : ξ * β ∈ Complex.cyclotomicIntermediateField N)
    (hNmin : ∀ N' < N, ¬ (0 < N' ∧ ∃ ξ' : ℂ, IsRootOfUnity ξ' ∧
      ξ' * β ∈ Complex.cyclotomicIntermediateField N'))
    (hsqfree : ∀ p : ℕ, p.Prime → ¬ p * p ∣ N) :
    ∀ p : ℕ, p.Prime → 11 ≤ p → ¬ p ∣ N := by
  classical
  intro p hp hp11 ⟨M, hNM⟩
  have hγ_ne : ξ * β ≠ 0 := fun h0 => by rw [h0, numRoots_zero] at hγ_num; omega
  have hM_pos : 0 < M := Nat.pos_of_ne_zero (fun h => by rw [h, mul_zero] at hNM; omega)
  have hM_lt : M < N := by rw [hNM]; exact lt_mul_of_one_lt_left hM_pos hp.one_lt
  have hcop : Nat.Coprime p M := hp.coprime_iff_not_dvd.mpr fun hd =>
    hsqfree p hp (by rw [hNM]; exact mul_dvd_mul_left p hd)
  obtain ⟨α, hα_good, hγ_sum, hM_sum⟩ :=
    exists_decomp_prime_coprime hp hM_pos hcop hγ_cyc.isIntegral (hNM ▸ hmem)
  obtain ⟨c, hm1, hbound1, hbound2⟩ := double_sum_normTrace_ge_mul_sub_max_freq hp.pos α
    (fun r => isCyclotomicInt_iff.mpr ⟨(hα_good r).left, M, hM_pos, (hα_good r).right⟩)
  set m := (Finset.univ.filter (fun r : Fin p => α r = c)).card
  set S := Finset.univ.filter (fun r : Fin p => α r ≠ c)
  have hSm : S.card + m = p := by
    simpa [S, m, add_comm] using Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin p))) (p := fun r : Fin p => α r = c)
  have hc_good : IsIntegral ℤ c ∧ c ∈ Complex.cyclotomicIntermediateField M := by
    obtain ⟨r₁, hr₁⟩ := Finset.card_pos.mp hm1
    rw [← (Finset.mem_filter.mp hr₁).right]; exact hα_good r₁
  obtain ⟨hγ_shift, hS2⟩ := gcb_two_le_shift_support_coprime hp hM_pos hM_lt hξ hγ_ne hNmin
    (fun r => (hα_good r).right) hc_good.right hγ_sum
  have hp11R : (11 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp11
  by_cases hmid : 2 * m ≤ p - 1
  · have hcast : (2 : ℝ) * (m : ℝ) ≤ (p : ℝ) - 1 := by
      have h1 : (2 * m + 1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 2 * m + 1 ≤ p)
      linarith
    nlinarith
  · by_cases hS3 : 3 ≤ S.card
    · have hSsum : (S.card : ℝ) ≤ ∑ r ∈ S, normTrace (α r - c) :=
        calc (S.card : ℝ) = ∑ _r ∈ S, (1 : ℝ) := by simp
          _ ≤ ∑ r ∈ S, normTrace (α r - c) := Finset.sum_le_sum fun r hr =>
              one_le_normTrace_of_ne_zero ((hα_good r).left.sub hc_good.left)
                (sub_ne_zero.mpr (Finset.mem_filter.mp hr).right)
      have hprod : 3 * (p - 3) ≤ S.card * m := by
        have hS_le : S.card ≤ p - 3 := by omega
        rw [show m = p - S.card by omega]
        zify [show 3 ≤ p by omega, show S.card ≤ p by omega] at hS3 hS_le ⊢; nlinarith
      have hprodR : (3 : ℝ) * ((p : ℝ) - 3) ≤ (S.card : ℝ) * (m : ℝ) := by
        have h1 : ((3 * (p - 3) : ℕ) : ℝ) ≤ ((S.card * m : ℕ) : ℝ) := by exact_mod_cast hprod
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 3 ≤ p)] at h1; simpa using h1
      have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      nlinarith
    · have hS2' : 2 ≤ S.card := hS2
      have hS_eq2 : S.card = 2 := by omega
      have hm_eq : m = p - 2 := by omega
      obtain ⟨r₁, r₂, hr₁₂, hSpair⟩ := Finset.card_eq_two.mp hS_eq2
      have hr₁_ne : α r₁ - c ≠ 0 :=
        sub_ne_zero.mpr (Finset.mem_filter.mp (by rw [hSpair]; simp : r₁ ∈ S)).right
      have hr₂_ne : α r₂ - c ≠ 0 :=
        sub_ne_zero.mpr (Finset.mem_filter.mp (by rw [hSpair]; simp : r₂ ∈ S)).right
      have h1_cyc : IsCyclotomicInt (α r₁ - c) := isCyclotomicInt_iff.mpr
        ⟨(hα_good r₁).left.sub hc_good.left, M, hM_pos,
          Subalgebra.sub_mem _ (hα_good r₁).right hc_good.right⟩
      have h2_cyc : IsCyclotomicInt (α r₂ - c) := isCyclotomicInt_iff.mpr
        ⟨(hα_good r₂).left.sub hc_good.left, M, hM_pos,
          Subalgebra.sub_mem _ (hα_good r₂).right hc_good.right⟩
      have hnotboth : ¬ IsRootOfUnity (α r₁ - c) ∨ ¬ IsRootOfUnity (α r₂ - c) := by
        by_contra hboth; push Not at hboth
        have hγ_pair : ξ * β = (α r₁ - c) * zeta p ^ r₁.val + (α r₂ - c) * zeta p ^ r₂.val := by
          rw [hγ_shift, ← Finset.sum_subset (Finset.subset_univ S) (fun r _ hr => by
            have : α r = c := by simpa [S] using hr
            rw [this, sub_self, zero_mul]), hSpair, Finset.sum_pair hr₁₂]
        have hle2 : numRoots (ξ * β) ≤ 2 := numRoots_le_of_eq_sum (k := 2)
          (fun i => if i = 0 then (α r₁ - c) * zeta p ^ r₁.val else (α r₂ - c) * zeta p ^ r₂.val)
          (fun i => by
            fin_cases i
            · exact hboth.left.mul ((isRootOfUnity_zeta hp.pos).pow _)
            · exact hboth.right.mul ((isRootOfUnity_zeta hp.pos).pow _))
          (by rw [Fin.sum_univ_two]; exact hγ_pair)
        omega
      have hsum_ge : (5 / 2 : ℝ) ≤ ∑ r ∈ S, normTrace (α r - c) := by
        rw [hSpair, Finset.sum_pair hr₁₂]
        rcases hnotboth with hnr1 | hnr2
        · have h1 := three_halves_le_normTrace_of_not_rootOfUnity h1_cyc hr₁_ne hnr1
          have h2 := one_le_normTrace_of_ne_zero ((hα_good r₂).left.sub hc_good.left) hr₂_ne
          linarith
        · have h1 := one_le_normTrace_of_ne_zero ((hα_good r₁).left.sub hc_good.left) hr₁_ne
          have h2 := three_halves_le_normTrace_of_not_rootOfUnity h2_cyc hr₂_ne hnr2; linarith
      have hm_cast : (m : ℝ) = (p : ℝ) - 2 := by
        rw [hm_eq, Nat.cast_sub (by omega : 2 ≤ p)]; simp
      nlinarith

/-- Every cyclotomic integer `β` with `numRoots β ≥ 3` and `normTrace β < 9 / 4` has a
root-of-unity multiple lying in `ℚ(ζ_105)`. This is the conductor reduction in the proof of
Theorem 9.0.1: if `ξ * β ∈ ℚ(ζ_N)` with `N` minimal, then `N` is odd, squarefree, and has no
prime factor `p ≥ 11`. -/
theorem exists_rot_mem_cyclotomic_105_of_normTrace_lt {β : ℂ} (hβ : IsCyclotomicInt β)
    (hnum : 3 ≤ numRoots β) (hM : normTrace β < 9 / 4) :
    ∃ ξ : ℂ, IsRootOfUnity ξ ∧ ξ * β ∈ Complex.cyclotomicIntermediateField 105 := by
  classical
  have hex : ∃ N : ℕ, 0 < N ∧ ∃ ξ : ℂ, IsRootOfUnity ξ ∧
      ξ * β ∈ Complex.cyclotomicIntermediateField N := by
    obtain ⟨N, hN, hmem⟩ := hβ.exists_mem_cyclotomic
    exact ⟨N, hN, 1, isRootOfUnity_one, by simpa using hmem⟩
  let N := Nat.find hex
  obtain ⟨hNpos, ξ, hξ, hmem⟩ := Nat.find_spec hex
  have hNmin : ∀ N' < N, ¬ (0 < N' ∧ ∃ ξ' : ℂ, IsRootOfUnity ξ' ∧
      ξ' * β ∈ Complex.cyclotomicIntermediateField N') := fun N' hlt => Nat.find_min hex hlt
  have hγ_cyc : IsCyclotomicInt (ξ * β) := (IsCyclotomicInt.of_isRootOfUnity hξ).mul hβ
  have hγ_num : 3 ≤ numRoots (ξ * β) := by rwa [numRoots_mul_rootOfUnity hβ hξ]
  have hγ_M : normTrace (ξ * β) < 9 / 4 := by rwa [normTrace_mul_rootOfUnity hβ hξ]
  have hsqfree := gcb_squarefree_of_normTrace_lt hNpos hξ hγ_cyc hγ_num hγ_M hmem hNmin
  have h2ndvd : ¬ 2 ∣ N :=
    gcb_not_two_dvd_min_conductor hξ hmem hNmin (hsqfree 2 Nat.prime_two)
  have hno_big :=
    gcb_no_prime_ge_11_of_normTrace_lt hNpos hξ hγ_cyc hγ_num hγ_M hmem hNmin hsqfree
  have hN_dvd : N ∣ 105 := by
    have hpf : ∀ p ∈ N.primeFactors, p ∈ ({3, 5, 7} : Finset ℕ) := by
      intro p hp
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hpN : p ∣ N := Nat.dvd_of_mem_primeFactors hp
      have hplt : p < 11 := by by_contra hge; exact hno_big p hp_prime (by omega) hpN
      have hp2 : p ≠ 2 := fun h => h2ndvd (h ▸ hpN)
      interval_cases p <;>
        first | decide | exact absurd hp_prime (by decide) | exact absurd rfl hp2
    have hsqf : Squarefree N := Nat.squarefree_iff_prime_squarefree.mpr hsqfree
    have hprod_eq : N = ∏ p ∈ N.primeFactors, p := (Nat.prod_primeFactors_of_squarefree hsqf).symm
    have h105 : ∏ p ∈ ({3, 5, 7} : Finset ℕ), p = 105 := by decide
    rw [hprod_eq, ← h105]; exact Finset.prod_dvd_prod_of_subset _ _ _ hpf
  exact ⟨ξ, hξ, Complex.cyclotomicIntermediateField_le_of_dvd (by decide) hN_dvd hmem⟩

/-! ### Real cyclotomic integers with `normTrace β < 9/4` -/

/-- A real element of `ℚ(ζ_N)`, `N > 2`, has at most `φ(N) / 2` conjugates. -/
private lemma card_conjFinset_le_totient_div_two {N : ℕ} [NeZero N] (hN : 2 < N) {x : ℂ}
    (hx : x ∈ Complex.cyclotomicIntermediateField N) (hreal : x.im = 0) :
    2 * (conjFinset x).card ≤ Nat.totient N := by
  have : Fact (1 < N) := ⟨by omega⟩
  have hx_star : star x = x := by rw [Complex.star_def]; exact Complex.conj_eq_iff_im.mpr hreal
  have hneg_eq : ∀ u : (ZMod N)ˣ,
      Complex.cyclotomicRingHom N (-u) x = Complex.cyclotomicRingHom N u x := by
    intro u
    have hsub : Complex.cyclotomicSubfieldAut N (-u) ⟨x, hx⟩ =
        Complex.cyclotomicSubfieldAut N u ⟨x, hx⟩ := by
      have h1 : (-u : (ZMod N)ˣ) = u * (-1 : (ZMod N)ˣ) := by apply Units.ext; simp
      rw [h1, Complex.cyclotomicSubfieldAut_mul_apply]
      congr 1; apply Subtype.ext; rw [Complex.coe_cyclotomicSubfieldAut_neg_one]; exact hx_star
    rw [Complex.cyclotomicRingHom_apply, Complex.cyclotomicRingEquiv_coe N (-u) ⟨x, hx⟩,
      Complex.cyclotomicRingHom_apply, Complex.cyclotomicRingEquiv_coe N u ⟨x, hx⟩]
    exact congrArg Subtype.val hsub
  have hneg_val : ∀ u : (ZMod N)ˣ, ((-u).val : ZMod N).val = N - u.val.val := fun u => by
    -- Unfold `Units.val` of `-u`.
    change (-u.val : ZMod N).val = N - u.val.val
    rw [ZMod.neg_val]; simp [Units.ne_zero u]
  have htwo_ne : ∀ u : (ZMod N)ˣ, 2 * u.val.val ≠ N := by
    intro u h2
    have h0 : ((2 * u.val.val : ℕ) : ZMod N) = 0 := by rw [h2, ZMod.natCast_self]
    have h2u : (2 : ZMod N) * u.val = 0 := by simpa [ZMod.natCast_zmod_val] using h0
    have h20 : (2 : ZMod N) = 0 := by
      have := congrArg (· * (u⁻¹).val) h2u
      simpa [mul_assoc] using this
    have hdvd : N ∣ 2 := (ZMod.natCast_eq_zero_iff 2 N).mp (by simpa using h20)
    have := Nat.le_of_dvd (by decide) hdvd; omega
  let half : Finset (ZMod N)ˣ := Finset.univ.filter (fun u : (ZMod N)ˣ => 2 * u.val.val < N)
  let other : Finset (ZMod N)ˣ := Finset.univ.filter (fun u : (ZMod N)ˣ => ¬ 2 * u.val.val < N)
  have hadd : half.card + other.card = Nat.totient N := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, ZMod.card_units_eq_totient]
  have hbij : half.card = other.card := by
    refine Finset.card_bij (fun u _ => -u) ?_ (fun _ _ _ _ h => neg_inj.mp h) ?_
    · intro u hu
      have hlt := (Finset.mem_filter.mp hu).right
      have hne0 : u.val.val ≠ 0 := fun h0 => Units.ne_zero u (by
        rw [← ZMod.natCast_zmod_val u.val, h0, Nat.cast_zero])
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [hneg_val u]; omega
    · intro v hv
      have hge := (Finset.mem_filter.mp hv).right
      have hne := htwo_ne v; have hlt := v.val.val_lt
      refine ⟨-v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, neg_neg v⟩
      rw [hneg_val v]; omega
  have hcard_le : (conjFinset x).card ≤ half.card := by
    classical
    rw [← image_cyclotomicRingHom_eq_conjFinset hx]
    have hsub : Finset.univ.image (fun u : (ZMod N)ˣ => Complex.cyclotomicRingHom N u x) ⊆
        half.image (fun u : (ZMod N)ˣ => Complex.cyclotomicRingHom N u x) := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨u, _, rfl⟩
      by_cases hu : 2 * u.val.val < N
      · exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩)
      · refine Finset.mem_image.mpr ⟨-u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hneg_eq u⟩
        have hne := htwo_ne u; have hlt := u.val.val_lt
        rw [hneg_val u]; omega
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  omega

/-- Every real cyclotomic integer `β` satisfies one of:
1. `β = ζ + ζ⁻¹` for a root of unity `ζ` (this holds when `house β ≤ 2`), or
2. `9 / 4 ≤ normTrace β`, or
3. `β` has at most `48` conjugates and `2 < house β` (in this case `β ^ 2` is a real element of
   `ℚ(ζ_105)`, so has at most `φ(105) / 2 = 24` conjugates).

This is weaker than Corollary 9.0.3, which identifies the exceptions in case 3 up to sign and
conjugacy as `1 + 2 cos(2π/7)` and `ζ_12 + ζ_20 + ζ_20 ^ 17`; the degree bound is what the proof
of Theorem 10.0.1 uses. -/
theorem real_cyclotomic_normTrace_ge_nine_fourths_or_deg_le {β : ℂ}
    (hβ : IsCyclotomicInt β) (hreal : β.im = 0) :
    (∃ ζ : ℂ, IsRootOfUnity ζ ∧ β = ζ + ζ⁻¹) ∨
    (9 / 4 : ℝ) ≤ normTrace β ∨
    ((conjFinset β).card ≤ 48 ∧ 2 < house β) := by
  obtain ⟨N, hN, hmem⟩ := hβ.exists_mem_cyclotomic
  have : NeZero N := ⟨hN.ne'⟩
  have htr : IsTotallyReal β := isTotallyReal_of_mem_cyclotomic_of_im_zero hmem hreal
  by_cases hho : house β ≤ 2
  · exact Or.inl (exists_rootOfUnity_add_inv_of_house_le_two hβ.isIntegral htr hho)
  push Not at hho
  by_cases hM : (9 / 4 : ℝ) ≤ normTrace β
  · exact Or.inr (Or.inl hM)
  push Not at hM
  refine Or.inr (Or.inr ⟨?_, hho⟩)
  have hnum3 : 3 ≤ numRoots β := by
    by_contra hlt3
    have hle2 : numRoots β ≤ 2 := by omega
    have := (house_le_numRoots hβ).trans (by exact_mod_cast hle2 : (numRoots β : ℝ) ≤ 2)
    linarith
  obtain ⟨ξ, hξ, hmem105⟩ := exists_rot_mem_cyclotomic_105_of_normTrace_lt hβ hnum3 hM
  have hstar_β : star β = β := by rw [Complex.star_def]; exact Complex.conj_eq_iff_im.mpr hreal
  have hβ2_eq : β ^ 2 = (ξ * β) * star (ξ * β) := by
    rw [star_mul, hstar_β, hξ.star_eq_inv]
    rw [show β ^ 2 = (ξ * ξ⁻¹) * (β * β) by rw [mul_inv_cancel₀ hξ.ne_zero, one_mul, sq]]
    ring
  have hβ2_mem : β ^ 2 ∈ Complex.cyclotomicIntermediateField 105 := by
    rw [hβ2_eq]; exact mul_mem hmem105 (Complex.star_mem_cyclotomicIntermediateField hmem105)
  have hβ2_im : (β ^ 2).im = 0 := by rw [sq, Complex.mul_im, hreal]; ring
  have hβ2_card : (conjFinset (β ^ 2)).card ≤ 24 := by
    have h1 := card_conjFinset_le_totient_div_two (N := 105) (by decide) hβ2_mem hβ2_im
    have h2 : Nat.totient 105 = 48 := by decide
    omega
  have hsq_mem : ∀ z ∈ conjFinset β, z ^ 2 ∈ conjFinset (β ^ 2) := by
    intro z hz
    have hβ2_int : IsIntegral ℚ (β ^ 2) := (hβ.isIntegral.pow 2).tower_top
    rw [mem_conjFinset_iff hβ2_int.isAlgebraic]
    rw [mem_conjFinset_iff hβ.isAlgebraic] at hz
    let P := (minpoly ℚ (β ^ 2)).comp (Polynomial.X ^ 2)
    have hPβ : Polynomial.aeval β P = 0 := by simp [P, Polynomial.aeval_comp, minpoly.aeval]
    obtain ⟨Q, hQ⟩ := minpoly.dvd ℚ β hPβ
    have hPz : Polynomial.aeval z P = 0 := by
      rw [hQ, map_mul, (Polynomial.mem_rootSet.mp hz).right, zero_mul]
    exact Polynomial.mem_rootSet.mpr
      ⟨minpoly.ne_zero hβ2_int, by simpa [P, Polynomial.aeval_comp] using hPz⟩
  have hcard_le : (conjFinset β).card ≤ 2 * (conjFinset (β ^ 2)).card := by
    classical
    calc (conjFinset β).card
        = ∑ w ∈ conjFinset (β ^ 2), ((conjFinset β).filter (fun z => z ^ 2 = w)).card := by
          rw [← Finset.card_biUnion]
          · congr 1; ext z
            simp only [Finset.mem_biUnion, Finset.mem_filter]
            exact ⟨fun hz => ⟨z ^ 2, hsq_mem z hz, hz, rfl⟩, fun ⟨_, _, hz, _⟩ => hz⟩
          · intro w₁ _ w₂ _ hne
            -- Unfold `PairwiseDisjoint` into `Disjoint` on square fibers.
            change Disjoint _ _
            rw [Finset.disjoint_left]; intro z h1 h2
            exact hne ((Finset.mem_filter.mp h1).right.symm.trans (Finset.mem_filter.mp h2).right)
      _ ≤ ∑ _w ∈ conjFinset (β ^ 2), 2 := by
          refine Finset.sum_le_sum fun w _ => ?_
          by_cases hne : ((conjFinset β).filter (fun z => z ^ 2 = w)).Nonempty
          · obtain ⟨z₀, hz₀⟩ := hne
            have hsub : (conjFinset β).filter (fun z => z ^ 2 = w) ⊆ {z₀, -z₀} := fun z hz => by
              rw [Finset.mem_insert, Finset.mem_singleton]
              exact sq_eq_sq_iff_eq_or_eq_neg.mp
                ((Finset.mem_filter.mp hz).right.trans (Finset.mem_filter.mp hz₀).right.symm)
            exact (Finset.card_le_card hsub).trans Finset.card_le_two
          · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
      _ = 2 * (conjFinset (β ^ 2)).card := by simp [mul_comm]
  omega

end Papers.arxiv_1004_0665

