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

public import Papers.arxiv_1004_0665.NormalizedTrace.SquarefreeFiveSix

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.QuotientRing

/-!
# Theorem 5.0.13: small real cyclotomic integers lie in `ℚ(ζ_420)`

This file finishes the case analysis of Section 6 of Calegari, Morrison, Snyder, *Cyclotomic
integers, fusion categories, and subfactors* (arXiv:1004.0665v2), namely Section 6.8 (`X ≥ 7`)
and Section 6.9 (`X = 6`, `p = 11`, `λ ≠ 0`), assembles Sections 6.1 to 6.9 into the statement
that no prime `p ≥ 11` divides the minimal conductor except in the case of `(1 + √13) / 2`, and
deduces Theorem 5.0.13.

## Main results

* `squarefree_prime_ge_11`: **Section 6**. If `β` is a totally real cyclotomic integer with
  `6 ≤ numRoots β`, `house β < 76 / 33` and `normTrace β < 23 / 6`, `N` is the least `N` with
  `β ∈ ℚ(ζ_N)`, and a prime `p ≥ 11` exactly divides `N`, then `p = 13` and `β` or `-β` is
  Galois conjugate to `(1 + √13) / 2`.
* `conductor_dvd_420_of_six_le_numRoots`: Theorem 5.0.13 when `6 ≤ numRoots β`.
* `conductor_dvd_420_or_house_eq`: **Theorem 5.0.13**, in repaired form. If `β` is a real
  cyclotomic integer with `house β < 76 / 33` and `3 ≤ numRoots β`, then
  `house β = (1 + √13) / 2`, or `house β = (1 + √5) / √2`, or `β ∈ ℚ(ζ_420)`.
* `conductor_dvd_420_or_isGaloisConjugate`, `conductor_dvd_420_or_conjFourExceptions`: variants
  in which the exceptions are stated as Galois conjugacy of `±β` to `(1 + √13) / 2` or
  `(1 + √5) / √2`, respectively through the predicate `ConjFourExceptions`.

## Implementation notes

* Theorem 5.0.13 as printed has only the alternatives `house β = (1 + √13) / 2` and
  `β ∈ ℚ(ζ_420)`. This omits `(1 + √5) / √2 = ζ_40 + ζ_40⁻¹ + ζ_40 ^ 9 + ζ_40 ^ (-9)`, which
  satisfies the hypotheses but lies in `ℚ(ζ_40)` and not in `ℚ(ζ_420)`; see
  `exc4_counterexample_literal_firstbound` in `NormalizedTrace/PrimePower.lean`. The number does
  appear in Corollary 4.2.12, on which the paper's proof relies when `numRoots β ≤ 5`. The
  theorems here add it as a third alternative.
* The paper's hypothesis "`β` is real" is stated as `IsTotallyReal β`; for a cyclotomic integer
  the two are equivalent, since its conjugates lie in an abelian extension of `ℚ`.
* In Section 6.9 the paper reduces to `λ = ±I` and `α ∈ {ζ_12, ζ_12 ^ 5}` or
  `α = (1 + √5) / 2 * ξ` and then checks the `2 ^ 5` possible `β` by computation. Here, after the
  reduction to `λ = ±I`, no enumeration is needed: `β = α 0 - λ * S` with `S` a sum of five
  `11`-th roots of unity, one from each pair `{ζ ^ i, ζ ^ (-i)}`; every conjugate of `S` has real
  part `-1 / 2`, and some conjugate has imaginary part of absolute value at least `√11 / 2`.
-/

public section

open scoped BigOperators ComplexConjugate Real
open Complex Finset

namespace Papers.arxiv_1004_0665

attribute [local instance] Complex.isCyclotomicExtension_cyclotomicIntermediateField

/-! ### Sections 6.8 and 6.9: the cases `X ≥ 7`, and `X = 6` with `p = 11`, `λ ≠ 0` -/

private lemma card_units_zmod11 : Fintype.card (ZMod 11)ˣ = 10 := by
  rw [ZMod.card_units_eq_totient]; decide

/-- **Section 6.8** (`X ≥ 7`). Let `p ≥ 11` be a prime not dividing `M` and
`β = ∑ i : Fin p, α i * ζ_p ^ i` with `normTrace β < 23 / 6` and integral `α i ∈ ℚ(ζ_M)`. It is
impossible that at least seven `α i` are nonzero, provided that `X ≤ (p - 1) / 2` if `p ≥ 13`
(as Lemma 6.4.2 allows) and that, if `p = 11`, no value is taken by more than `11 - X` of the
nonzero `α i` (as Lemma 6.4.1 allows). No assumption on `λ` is made. -/
private lemma squarefree_conductor_X_ge7 {p M : ℕ} (hp : p.Prime) (hp11 : 11 ≤ p) (hM : 0 < M)
    (hndvd : ¬ p ∣ M) {β : ℂ} (hMlt : normTrace β < 23 / 6)
    {α : Fin p → ℂ} (hα : ∀ i, IsIntegral ℤ (α i) ∧ α i ∈ CF M)
    (hβsum : β = ∑ i : Fin p, α i * zeta p ^ (i : ℕ))
    (hX7 : 7 ≤ (nzFin α).card)
    (hmax : (13 ≤ p → (nzFin α).card ≤ (p - 1) / 2) ∧
            (p = 11 → ∀ v ∈ (nzFin α).image α,
              ((nzFin α).filter (fun i => α i = v)).card ≤ 11 - (nzFin α).card)) : False := by
  set X := (nzFin α).card
  have hXle : X ≤ p := by
    calc X ≤ (Finset.univ : Finset (Fin p)).card := Finset.card_le_univ _
      _ = p := Fintype.card_fin p
  have hSM : (X : ℝ) ≤ ∑ i ∈ nzFin α, normTrace (α i) := by
    calc (X : ℝ) = ∑ _i ∈ nzFin α, (1 : ℝ) := by simp [X]
      _ ≤ ∑ i ∈ nzFin α, normTrace (α i) := Finset.sum_le_sum fun i hi =>
          one_le_normTrace_of_ne_zero (hα i).left (Finset.mem_filter.mp hi).right
  by_cases hp13 : 13 ≤ p
  · have hXhalf : X ≤ (p - 1) / 2 := hmax.left hp13
    have hp15 : 15 ≤ p := by omega
    have hceq1 := cassels_eq_one hp hM hndvd (isPrimitiveRoot_zeta hp.pos) hα
    dsimp only at hceq1; rw [← hβsum] at hceq1
    have hdiff_nn : 0 ≤ ∑ i ∈ nzFin α, ∑ j ∈ (nzFin α).filter (i < ·), normTrace (α i - α j) :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => normTrace_nonneg _
    have hp1_cast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
    have hpX_cast : ((p - X : ℕ) : ℝ) = (p : ℝ) - (X : ℝ) := by rw [Nat.cast_sub hXle]
    have hp7_cast : ((p - 7 : ℕ) : ℝ) = (p : ℝ) - 7 := by rw [Nat.cast_sub (by omega)]; norm_num
    have hXR7 : (7 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX7
    have hXR_hi : (X : ℝ) ≤ (p : ℝ) - 7 := by rw [← hp7_cast]; exact_mod_cast (by omega : X ≤ p - 7)
    have hp15R : (15 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp15
    have hquad : 7 * ((p : ℝ) - 7) ≤ ((p : ℝ) - (X : ℝ)) * (X : ℝ) := by nlinarith
    -- Unfold `nzFin` and `X` in Cassels' first identity.
    change ((p - 1 : ℕ) : ℝ) * normTrace β =
      ((p - X : ℕ) : ℝ) * ∑ i ∈ nzFin α, normTrace (α i) +
      ∑ i ∈ nzFin α, ∑ j ∈ (nzFin α).filter (i < ·), normTrace (α i - α j) at hceq1
    rw [hp1_cast, hpX_cast] at hceq1; nlinarith
  · have hp11_eq : p = 11 := by
      have : p = 11 ∨ p = 12 := by omega
      rcases this with rfl | rfl
      · rfl
      · exact absurd hp (by decide)
    subst hp11_eq
    have hceq2 := cassels_eq_two hp hM hndvd (isPrimitiveRoot_zeta hp.pos) hα
    dsimp only at hceq2; rw [← hβsum] at hceq2
    set V := (nzFin α).image α
    let c : ℂ → ℕ := fun v => ((nzFin α).filter (fun i => α i = v)).card
    have hc_sum : ∑ v ∈ V, (c v : ℝ) = (X : ℝ) := by
      have hN : ∑ v ∈ V, c v = X := by
        rw [← Finset.card_biUnion (by
          intro u _ v _ huv
          exact Finset.disjoint_filter.mpr fun _ _ h1 h2 => huv (h1.symm.trans h2))]
        have : V.biUnion (fun v => (nzFin α).filter (fun i => α i = v)) = nzFin α := by
          ext i; simp only [Finset.mem_biUnion, Finset.mem_filter, V, Finset.mem_image]
          exact ⟨fun ⟨_, _, hi, _⟩ => hi, fun hi => ⟨α i, ⟨i, hi, rfl⟩, hi, rfl⟩⟩
        rw [this]
      exact_mod_cast hN
    have hc_sq_le : ∑ v ∈ V, (c v : ℝ) ^ 2 ≤ ((11 - X : ℕ) : ℝ) * (X : ℝ) := by
      calc ∑ v ∈ V, (c v : ℝ) ^ 2
          = ∑ v ∈ V, (c v : ℝ) * (c v : ℝ) := Finset.sum_congr rfl fun _ _ => sq _
        _ ≤ ∑ v ∈ V, ((11 - X : ℕ) : ℝ) * (c v : ℝ) := Finset.sum_le_sum fun v hv => by
            have hle : (c v : ℝ) ≤ ((11 - X : ℕ) : ℝ) := by exact_mod_cast hmax.right rfl v hv
            exact mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _)
        _ = ((11 - X : ℕ) : ℝ) * ∑ v ∈ V, (c v : ℝ) := (Finset.mul_sum _ _ _).symm
        _ = ((11 - X : ℕ) : ℝ) * (X : ℝ) := by rw [hc_sum]
    have h11X_cast : ((11 - X : ℕ) : ℝ) = 11 - (X : ℝ) := by rw [Nat.cast_sub hXle]; norm_num
    have hXR7 : (7 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX7
    have h11X_nn : (0 : ℝ) ≤ ((11 - X : ℕ) : ℝ) := by positivity
    -- Unfold `nzFin`, `V`, `c`, and `X` in Cassels' second identity.
    change ((11 - X : ℕ) : ℝ) * (∑ i ∈ nzFin α, normTrace (α i)) +
        ((X : ℝ) ^ 2 - ∑ v ∈ V, (c v : ℝ) ^ 2) / 2 ≤ ((11 - 1 : ℕ) : ℝ) * normTrace β at hceq2
    have h1 : ((11 - X : ℕ) : ℝ) * (X : ℝ) ≤
        ((11 - X : ℕ) : ℝ) * ∑ i ∈ nzFin α, normTrace (α i) :=
      mul_le_mul_of_nonneg_left hSM h11X_nn
    have h10 : ((11 - 1 : ℕ) : ℝ) = 10 := by norm_num
    rw [h10, h11X_cast] at hceq2; rw [h11X_cast] at hc_sq_le h1
    linarith

/-- Section 6.9: if `p = 11`, `star (α i) = α (-i) + λ` with `λ ≠ 0`, and `X = 6`, then
`α 0 ≠ 0` and the set `T` of nonzero indices `i ≠ 0` with `α i ≠ 0` has five elements, contains
exactly one of `i`, `-i` for each `i ≠ 0`, and `α i = -λ` for `i ∈ T`. -/
private lemma firstBound_p11_support_partition {α : Fin 11 → ℂ} {lam : ℂ} (hlam_ne : lam ≠ 0)
    (hbal : ∀ i : Fin 11, star (α i) = α (-i) + lam) (hX : (nzFin α).card = 6) :
    (0 : Fin 11) ∈ nzFin α ∧
    Disjoint ((nzFin α).erase 0) (((nzFin α).erase 0).image (-·)) ∧
    ((nzFin α).erase 0) ∪ (((nzFin α).erase 0).image (-·)) = Finset.univ.erase (0 : Fin 11) ∧
    ∀ i ∈ (nzFin α).erase 0, α i = -lam := by
  have h0in : (0 : Fin 11) ∈ nzFin α := by
    simp only [nzFin, Finset.mem_filter, Finset.mem_univ, true_and]
    intro h0; have := hbal 0
    simp only [h0, star_zero, neg_zero, zero_add] at this
    exact hlam_ne this.symm
  set T := (nzFin α).erase 0
  have hT_card : T.card = 5 := by rw [Finset.card_erase_of_mem h0in, hX]
  have hT_disj : Disjoint T (T.image (-·)) := by
    by_contra hnot
    rw [Finset.not_disjoint_iff] at hnot
    rcases hnot with ⟨x, hxT, hxneg⟩
    have hcard_lt : (T ∪ T.image (-·)).card < 10 := by
      have hinter : 0 < (T ∩ T.image (-·)).card :=
        Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨hxT, hxneg⟩⟩
      have h1 := Finset.card_union_add_card_inter T (T.image (-·))
      rw [hT_card, Finset.card_image_of_injective _ neg_injective, hT_card] at h1; omega
    have hsub_er : T ∪ T.image (-·) ⊆ Finset.univ.erase (0 : Fin 11) := by
      intro y hy; refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      rcases Finset.mem_union.mp hy with h | h
      · exact (Finset.mem_erase.mp h).left
      · rcases Finset.mem_image.mp h with ⟨z, hz, rfl⟩
        exact fun h0 => (Finset.mem_erase.mp hz).left (neg_eq_zero.mp h0)
    have hcard_er : (Finset.univ.erase (0 : Fin 11)).card = 10 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    have hne_sub : T ∪ T.image (-·) ≠ Finset.univ.erase 0 := fun h => by
      rw [h, hcard_er] at hcard_lt; omega
    obtain ⟨j, hj_er, hj_not⟩ :=
      Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨hsub_er, hne_sub⟩)
    have hj0 : j ≠ 0 := (Finset.mem_erase.mp hj_er).left
    have hj_zero : α j = 0 := by
      by_contra hne
      exact hj_not (Finset.mem_union_left _ (Finset.mem_erase.mpr
        ⟨hj0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩))
    have hnj_zero : α (-j) = 0 := by
      by_contra hne
      have hnj_T : -j ∈ T := Finset.mem_erase.mpr
        ⟨fun h => hj0 (neg_eq_zero.mp h), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩
      exact hj_not (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨-j, hnj_T, neg_neg j⟩))
    have := hbal j
    rw [hj_zero, hnj_zero, star_zero, zero_add] at this
    exact hlam_ne this.symm
  have hT_union : T ∪ T.image (-·) = Finset.univ.erase (0 : Fin 11) := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy; refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      rcases Finset.mem_union.mp hy with h | h
      · exact (Finset.mem_erase.mp h).left
      · rcases Finset.mem_image.mp h with ⟨z, hz, rfl⟩
        exact fun h0 => (Finset.mem_erase.mp hz).left (neg_eq_zero.mp h0)
    · rw [Finset.card_union_of_disjoint hT_disj, Finset.card_image_of_injective _ neg_injective,
        hT_card, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have hα_T : ∀ i ∈ T, α i = -lam := by
    intro i hi
    have hni_not_T : -i ∉ T := fun hni =>
      (Finset.disjoint_left.mp hT_disj) hi (Finset.mem_image.mpr ⟨-i, hni, neg_neg i⟩)
    have hni_zero : α (-i) = 0 := by
      by_contra hne
      have hni0 : -i ≠ 0 := fun h => (Finset.mem_erase.mp hi).left (neg_eq_zero.mp h)
      exact hni_not_T (Finset.mem_erase.mpr
        ⟨hni0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩)
    have hbi := hbal (-i)
    rw [hni_zero, star_zero, neg_neg] at hbi
    linear_combination -hbi
  exact ⟨h0in, hT_disj, hT_union, hα_T⟩

/-- Section 6.9: if `T` contains exactly one of `i`, `-i` for each nonzero `i : Fin 11`, then
every Galois conjugate of `S = ∑ i ∈ T, ζ_11 ^ i` has real part `-1 / 2`. -/
private lemma firstBound_p11_halfSum_re {T : Finset (Fin 11)}
    (hT_disj : Disjoint T (T.image (-·)))
    (hT_union : T ∪ T.image (-·) = Finset.univ.erase (0 : Fin 11))
    (k : (ZMod 11)ˣ) : (cHom 11 k (∑ i ∈ T, zeta 11 ^ (i : ℕ))).re = -(1 / 2 : ℝ) := by
  have : NeZero 11 := ⟨by norm_num⟩
  set S : ℂ := ∑ i ∈ T, zeta 11 ^ (i : ℕ)
  have hsum_star : cHom 11 k S + star (cHom 11 k S) = -1 := by
    have hζ11 : zeta 11 ^ 11 = 1 := zeta_pow_self 11
    have hS_map : cHom 11 k S = ∑ i ∈ T, zeta 11 ^ ((k : ZMod 11).val * (i : ℕ)) := by
      simp only [S, map_sum, map_pow, Complex.cyclotomicRingHom_apply_of_pow_eq_one k hζ11,
        ← pow_mul]
    have hS_star : star (cHom 11 k S) =
        ∑ i ∈ T.image (-·), zeta 11 ^ ((k : ZMod 11).val * (i : ℕ)) := by
      rw [hS_map, star_sum, Finset.sum_image (fun _ _ _ _ h => neg_injective h)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [star_pow, star_zeta, inv_pow]; symm
      apply eq_inv_of_mul_eq_one_right
      rw [← pow_add, ← mul_add]
      have hdvd : 11 ∣ (i : ℕ) + ((-i : Fin 11) : ℕ) := by
        have h0 : ((i + (-i) : Fin 11) : ℕ) = 0 := by simp
        rw [Fin.val_add] at h0; exact Nat.dvd_of_mod_eq_zero h0
      rcases hdvd with ⟨c, hc⟩
      rw [hc, ← mul_assoc, mul_comm _ 11, mul_assoc, pow_mul, hζ11, one_pow]
    rw [hS_star, hS_map, ← Finset.sum_union hT_disj, hT_union]
    have hbij : ∑ j ∈ Finset.univ.erase (0 : Fin 11),
        zeta 11 ^ ((k : ZMod 11).val * (j : ℕ)) =
        ∑ j ∈ Finset.univ.erase (0 : Fin 11), zeta 11 ^ (j : ℕ) := by
      have hterm : ∀ j : Fin 11,
          zeta 11 ^ ((k : ZMod 11).val * (j : ℕ)) =
            zeta 11 ^ ((((k : ZMod 11) * ((j : ℕ) : ZMod 11)).val : ℕ)) := fun j => by
        have hmod : (k : ZMod 11).val * (j : ℕ) % 11 =
            ((k : ZMod 11) * ((j : ℕ) : ZMod 11)).val := by
          rw [ZMod.val_mul, ZMod.val_natCast, Nat.mod_eq_of_lt j.isLt]
        rw [← Nat.div_add_mod ((k : ZMod 11).val * (j : ℕ)) 11, pow_add, pow_mul, hζ11,
          one_pow, one_mul, hmod]
      simp_rw [hterm]
      let e : Fin 11 ≃ Fin 11 :=
        { toFun := fun j => ⟨((k : ZMod 11) * ((j : ℕ) : ZMod 11)).val, ZMod.val_lt _⟩
          invFun := fun j =>
            ⟨(((k⁻¹ : (ZMod 11)ˣ) : ZMod 11) * ((j : ℕ) : ZMod 11)).val, ZMod.val_lt _⟩
          left_inv := fun j => Fin.ext (by
            simp only [ZMod.natCast_zmod_val, ← mul_assoc, Units.inv_mul, one_mul,
              ZMod.val_natCast, Nat.mod_eq_of_lt j.isLt])
          right_inv := fun j => Fin.ext (by
            simp only [ZMod.natCast_zmod_val, ← mul_assoc, Units.mul_inv, one_mul,
              ZMod.val_natCast, Nat.mod_eq_of_lt j.isLt]) }
      have he0 : e 0 = 0 := Fin.ext (by simp [e])
      refine Finset.sum_nbij e (fun j hj => ?_) (fun _ _ _ _ h => e.injective h)
        (fun j hj => ?_) (fun _ _ => rfl)
      · exact Finset.mem_erase.mpr
          ⟨fun h => (Finset.mem_erase.mp hj).left (e.injective (h.trans he0.symm)),
            Finset.mem_univ _⟩
      · refine ⟨e.symm j, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, e.apply_symm_apply j⟩
        intro h0; exact (Finset.mem_erase.mp hj).left (by rw [← e.apply_symm_apply j, h0, he0])
    rw [hbij]
    have hprim : IsPrimitiveRoot (zeta 11) 11 := isPrimitiveRoot_zeta (by norm_num)
    have hgeom : ∑ j : Fin 11, zeta 11 ^ (j : ℕ) = 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun m => zeta 11 ^ m) 11]
      exact hprim.geom_sum_eq_zero (by norm_num)
    have h0 := Finset.add_sum_erase Finset.univ (fun j : Fin 11 => zeta 11 ^ (j : ℕ))
      (Finset.mem_univ 0)
    simp only [Fin.val_zero, pow_zero] at h0
    linear_combination h0 + hgeom
  have hre := congrArg Complex.re hsum_star
  simp only [Complex.add_re, Complex.star_def, Complex.conj_re, Complex.neg_re,
    Complex.one_re] at hre
  linarith

/-- Section 6.9: for `T` as in `firstBound_p11_halfSum_re`, some Galois conjugate of
`S = ∑ i ∈ T, ζ_11 ^ i` has `(Im S) ^ 2 ≥ 11 / 4` (the average of `|σ S| ^ 2` over the ten
conjugates is `3`). -/
private lemma firstBound_p11_halfSum_exists_im_sq {T : Finset (Fin 11)}
    (hT_card : T.card = 5) (hT_disj : Disjoint T (T.image (-·)))
    (hT_union : T ∪ T.image (-·) = Finset.univ.erase (0 : Fin 11)) :
    ∃ k : (ZMod 11)ˣ, (11 / 4 : ℝ) ≤ (cHom 11 k (∑ i ∈ T, zeta 11 ^ (i : ℕ))).im ^ 2 := by
  have hp11 : Nat.Prime 11 := by decide
  have : NeZero 11 := ⟨by norm_num⟩
  set S : ℂ := ∑ i ∈ T, zeta 11 ^ (i : ℕ)
  have hS_mem : S ∈ CF 11 := sum_mem fun _ _ => pow_mem zeta_mem_cyclotomicIntermediateField _
  have hMS : normTrace S = 3 := by
    set g : Fin 11 → ℂ := fun i => if i ∈ T then 1 else 0
    have hg : ∀ i : Fin 11, IsIntegral ℤ (g i) ∧ g i ∈ CF 1 := fun i => by
      simp only [g]; split_ifs
      · exact ⟨isIntegral_one, one_mem _⟩
      · exact ⟨isIntegral_zero, zero_mem _⟩
    have hS_eq : S = ∑ i : Fin 11, g i * zeta 11 ^ (i : ℕ) := by
      simp only [S, g, ite_mul, one_mul, zero_mul, ← Finset.sum_filter,
        Finset.filter_mem_eq_inter, Finset.univ_inter]
    have hceq1 := cassels_eq_one hp11 (by norm_num : 0 < 1) (by norm_num : ¬ 11 ∣ 1)
      (isPrimitiveRoot_zeta (by norm_num : 0 < 11)) hg
    dsimp only at hceq1
    have hnz_g : Finset.univ.filter (fun i : Fin 11 => g i ≠ 0) = T := by ext i; simp [g]
    rw [← hS_eq, hnz_g, hT_card] at hceq1
    have hsum1 : ∑ i ∈ T, normTrace (g i) = 5 := by
      have : ∀ i ∈ T, normTrace (g i) = 1 := fun i hi => by
        simp only [g, hi, ↓reduceIte]; exact normTrace_rootOfUnity isRootOfUnity_one
      rw [Finset.sum_congr rfl this]; simp [hT_card]
    have hdiff0 : ∑ i ∈ T, ∑ j ∈ T.filter (i < ·), normTrace (g i - g j) = 0 := by
      refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => ?_
      have hjT : j ∈ T := (Finset.mem_filter.mp hj).left
      simp only [g, hi, hjT, ↓reduceIte, sub_self, normTrace_zero]
    rw [hsum1, hdiff0] at hceq1; norm_num at hceq1; linarith
  by_contra h; push Not at h
  have hcard : Fintype.card (ZMod 11)ˣ = 10 := card_units_zmod11
  have hsum_im : ∑ k : (ZMod 11)ˣ, (cHom 11 k S).im ^ 2 < 10 * (11 / 4 : ℝ) := by
    calc ∑ k : (ZMod 11)ˣ, (cHom 11 k S).im ^ 2
        < ∑ _k : (ZMod 11)ˣ, (11 / 4 : ℝ) :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun k _ => h k)
      _ = 10 * (11 / 4 : ℝ) := by simp [hcard]
  have hsum_norm : ∑ k : (ZMod 11)ˣ, ‖cHom 11 k S‖ ^ 2 = 30 := by
    have havg := normTrace_eq_avg_cyclotomic hS_mem
    rw [hMS, hcard] at havg
    have hmul : (3 : ℝ) * ((10 : ℕ) : ℝ) = ∑ u : (ZMod 11)ˣ, ‖cHom 11 u S‖ ^ 2 := by
      rw [havg, div_mul_cancel₀ _ (by norm_num)]
    norm_num at hmul; linarith
  have hpyth : ∑ k : (ZMod 11)ˣ, ‖cHom 11 k S‖ ^ 2 =
      ∑ k : (ZMod 11)ˣ, ((1 / 4 : ℝ) + (cHom 11 k S).im ^ 2) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      firstBound_p11_halfSum_re hT_disj hT_union k]; ring
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul] at hpyth
  linarith

/-- **Section 6.9** (`X = 6`, `p = 11`, `λ ≠ 0`). Let `11 ∤ M` and let
`β = ∑ i : Fin 11, α i * ζ_11 ^ i` be a cyclotomic integer with `house β < 76 / 33` and
`normTrace β < 23 / 6`, where the `α i` are algebraic integers in `ℚ(ζ_M)` and
`star (α i) = α (-i) + λ` with `0 ≠ λ ∈ ℚ(ζ_M)`. Then it is impossible that exactly six `α i`
are nonzero. Where the paper enumerates `2 ^ 5` cases, the proof here uses the half-sum
`S = ∑ i ∈ T, ζ_11 ^ i`, whose conjugates have real part `-1 / 2` and mean square modulus `3`. -/
private lemma squarefree_conductor_X6_p11_lam_ne {M : ℕ} (hM : 0 < M) (hndvd : ¬ 11 ∣ M)
    {β : ℂ} (hβ : IsCyclotomicInt β) (hhouse : house β < 76 / 33) (hMlt : normTrace β < 23 / 6)
    {α : Fin 11 → ℂ} (hα : ∀ i, IsIntegral ℤ (α i) ∧ α i ∈ CF M)
    (hβsum : β = ∑ i : Fin 11, α i * zeta 11 ^ (i : ℕ))
    {lam : ℂ} (hlam_mem : lam ∈ CF M) (hlam_ne : lam ≠ 0)
    (hbal : ∀ i : Fin 11, star (α i) = α (-i) + lam) (hX : (nzFin α).card = 6) : False := by
  have hp11 : Nat.Prime 11 := by decide
  have : NeZero 11 := ⟨by norm_num⟩
  have : NeZero M := ⟨hM.ne'⟩
  have : NeZero (11 * M) := ⟨(mul_pos (by norm_num) hM).ne'⟩
  have hbal_lem := shift_properties_of_star_eq_neg_add hp11 (by norm_num) hbal
  obtain ⟨h0in, hT_disj, hT_union, hα_T⟩ := firstBound_p11_support_partition hlam_ne hbal hX
  set T := (nzFin α).erase 0
  have hT_card : T.card = 5 := by rw [Finset.card_erase_of_mem h0in, hX]
  have h0_not_T : (0 : Fin 11) ∉ T := Finset.notMem_erase 0 _
  set μ := -lam
  have hμ_ne : μ ≠ 0 := neg_ne_zero.mpr hlam_ne
  have hμ_mem : μ ∈ CF M := neg_mem hlam_mem
  have hμ_int : IsIntegral ℤ μ := by
    obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
    rw [← hα_T i₀ hi₀]; exact (hα i₀).left
  have hμ_root : IsRootOfUnity μ := by
    by_contra hnot
    have hμ_ci : IsCyclotomicInt μ := isCyclotomicInt_iff.mpr ⟨hμ_int, M, hM, hμ_mem⟩
    have hnum2 : 2 ≤ numRoots μ := by
      have hpos := numRoots_pos_of_ne_zero hμ_ci hμ_ne
      have hne1 : numRoots μ ≠ 1 := fun h => hnot ((numRoots_eq_one_iff hμ_ci).mp h)
      omega
    have hceq1 := cassels_eq_one hp11 hM hndvd (isPrimitiveRoot_zeta (by norm_num : 0 < 11)) hα
    dsimp only at hceq1
    rw [← hβsum, show (Finset.univ.filter (fun i => α i ≠ 0)).card = 6 from hX] at hceq1
    have hSM : (17 / 2 : ℝ) ≤ ∑ i ∈ nzFin α, normTrace (α i) := by
      rw [← Finset.insert_erase h0in, Finset.sum_insert h0_not_T]
      have h0M : 1 ≤ normTrace (α 0) :=
        one_le_normTrace_of_ne_zero (hα 0).left (Finset.mem_filter.mp h0in).right
      have hTM : (15 / 2 : ℝ) ≤ ∑ i ∈ T, normTrace (α i) := by
        calc (15 / 2 : ℝ) = ∑ _i ∈ T, (3 / 2 : ℝ) := by
              rw [Finset.sum_const, hT_card, nsmul_eq_mul]; norm_num
          _ ≤ ∑ i ∈ T, normTrace (α i) := Finset.sum_le_sum fun i hi =>
              (hα_T i hi).symm ▸ three_halves_le_normTrace_of_two_le_numRoots hμ_ci hnum2
      linarith
    have hdiff_nn : 0 ≤ ∑ i ∈ nzFin α, ∑ j ∈ (nzFin α).filter (i < ·), normTrace (α i - α j) :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => normTrace_nonneg _
    norm_num at hceq1; linarith
  have hμ_pmI : μ = I ∨ μ = -I := by
    have hlam_r : IsRootOfUnity lam := (show lam = -μ by simp [μ]) ▸ hμ_root.neg
    rcases hbal_lem.right.right hlam_r with h | h <;> [right; left] <;> simp [μ, h]
  set S : ℂ := ∑ i ∈ T, zeta 11 ^ (i : ℕ)
  have hS_mem : S ∈ CF 11 := sum_mem fun _ _ => pow_mem zeta_mem_cyclotomicIntermediateField _
  obtain ⟨k, hk_im⟩ := firstBound_p11_halfSum_exists_im_sq hT_card hT_disj hT_union
  have ha0_M : 1 ≤ normTrace (α 0) :=
    one_le_normTrace_of_ne_zero (hα 0).left (Finset.mem_filter.mp h0in).right
  obtain ⟨v, hv⟩ := exists_cyclotomicRingHom_norm_sq_ge_normTrace (hα 0).right
  set a' := cHom M v (α 0)
  set ι := cHom M v μ
  have hι_pmI : ι = I ∨ ι = -I := by
    have hsq : ι ^ 2 = -1 := by
      have hμsq : μ ^ 2 = -1 := by rcases hμ_pmI with h | h <;> simp [h]
      rw [← map_pow, hμsq, map_neg, map_one]
    have hfac : (ι - I) * (ι + I) = 0 := by linear_combination hsq - Complex.I_sq
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
  have ha'_sub : a' - star a' = ι := by
    have h0sub : α 0 - star (α 0) = μ := by
      have := hbal 0; simp only [neg_zero] at this; linear_combination -this
    dsimp only [a', ι, cHom]
    rw [cyclotomicRingHom_comm_star v (hα 0).right, ← map_sub, h0sub]
  have ha'_im_sq : a'.im ^ 2 = 1 / 4 := by
    have him := congrArg Complex.im ha'_sub
    simp only [Complex.sub_im, Complex.star_def, Complex.conj_im, sub_neg_eq_add] at him
    rcases hι_pmI with h | h <;> rw [h] at him <;>
      simp only [Complex.I_im, Complex.neg_im] at him <;> nlinarith
  have ha'_re_ge : (865 / 1000 : ℝ) ≤ |a'.re| := by
    have h1 : 1 ≤ a'.re ^ 2 + a'.im ^ 2 := by
      have := le_trans ha0_M hv
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at this; linarith
    have hsq_abs : |a'.re| ^ 2 = a'.re ^ 2 := sq_abs _
    nlinarith [abs_nonneg a'.re]
  have hk_im_ge : (1655 / 1000 : ℝ) ≤ |(cHom 11 k S).im| := by
    have hsq_abs : |(cHom 11 k S).im| ^ 2 = (cHom 11 k S).im ^ 2 := sq_abs _
    nlinarith [abs_nonneg (cHom 11 k S).im]
  have hS_negk : cHom 11 (-k) S = star (cHom 11 k S) := by
    have hmul : (-k : (ZMod 11)ˣ) = (-1 : (ZMod 11)ˣ) * k := by simp
    rw [hmul, cyclotomicRingHom_mul_apply (-1) k hS_mem]
    exact Complex.cyclotomicRingHom_neg_one_eq_star (by
      rw [Complex.cyclotomicRingHom_apply]
      have hcoe := Complex.cyclotomicRingEquiv_coe 11 k ⟨S, hS_mem⟩
      rw [hcoe]; exact (Complex.cyclotomicSubfieldAut 11 k ⟨S, hS_mem⟩).property)
  have hre_ιS : ∀ k' : (ZMod 11)ˣ, |(ι * cHom 11 k' S).re| = |(cHom 11 k' S).im| := fun k' => by
    rcases hι_pmI with h | h <;> simp [h, Complex.mul_re]
  have hre_neg : (ι * cHom 11 (-k) S).re = -((ι * cHom 11 k S).re) := by
    rw [hS_negk]; rcases hι_pmI with h | h <;> simp [h, Complex.mul_re]
  have hchoose_k : ∃ k' : (ZMod 11)ˣ,
      |a'.re| + |(cHom 11 k S).im| ≤ |(a' + ι * cHom 11 k' S).re| := by
    by_cases hsign : 0 ≤ a'.re * (ι * cHom 11 k S).re
    · exact ⟨k, by rw [Complex.add_re, abs_add_eq_of_mul_nonneg hsign, hre_ιS k]⟩
    · refine ⟨-k, ?_⟩
      rw [Complex.add_re, hre_neg, abs_add_eq_of_mul_nonneg (by nlinarith), abs_neg, hre_ιS k]
  obtain ⟨k', hk'⟩ := hchoose_k
  have hβ_form : β = α 0 + μ * S := by
    rw [hβsum, sum_eq_sum_nzFin]
    -- Unfold `nzFin` in the finite sum index.
    change ∑ i ∈ nzFin α, α i * zeta 11 ^ (i : ℕ) = _
    rw [← Finset.insert_erase h0in, Finset.sum_insert h0_not_T]
    simp only [Fin.val_zero, pow_zero, mul_one, S, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun i hi => by rw [hα_T i hi]
  set u := (unitsCrtEquiv hp11 hndvd).symm (k', v)
  have hlr1 := crt_cyclotomicRingHom_apply_left_right hp11 hndvd k' v (hα 0).right hS_mem
  have hlr2 := crt_cyclotomicRingHom_apply_left_right hp11 hndvd k' v hμ_mem hS_mem
  have hconj : cHom (11 * M) u β = a' + ι * cHom 11 k' S := by
    rw [hβ_form, map_add, map_mul, hlr1.left, hlr2.left, hlr1.right]
  have hhouse_ge : |a'.re| + |(cHom 11 k S).im| ≤ house β := by
    calc |a'.re| + |(cHom 11 k S).im|
        ≤ |(cHom (11 * M) u β).re| := by rw [hconj]; exact hk'
      _ ≤ ‖cHom (11 * M) u β‖ := Complex.abs_re_le_norm _
      _ ≤ house β := norm_le_house hβ.isAlgebraic (cyclotomicRingHom_mem_rootSet u hβ.isAlgebraic)
  linarith

/-! ### The conclusion of Section 6, and Theorem 5.0.13 -/

/-- **Section 6.** Let `β` be a totally real cyclotomic integer with `6 ≤ numRoots β`,
`house β < 76 / 33` and `normTrace β < 23 / 6`, and let `N > 0` be minimal with `β ∈ ℚ(ζ_N)`. If
`p ≥ 11` is a prime with `p ∣ N` and `¬ p ^ 2 ∣ N`, then `p = 13` and `β` or `-β` is Galois
conjugate to `(1 + √13) / 2`.

The paper assumes `3 ≤ numRoots β` and uses Corollary 4.2.12 when `numRoots β ≤ 5`; here that
range is excluded by hypothesis and treated in `conductor_dvd_420_or_isGaloisConjugate`. -/
theorem squarefree_prime_ge_11 {β : ℂ} {N p : ℕ} (hβ : IsCyclotomicInt β)
    (hreal : IsTotallyReal β) (hnum : 6 ≤ numRoots β) (hhouse : house β < 76 / 33)
    (hMlt : normTrace β < 23 / 6) (hN_pos : 0 < N)
    (hN_mem : β ∈ Complex.cyclotomicIntermediateField N)
    (hN_min : ∀ N' : ℕ, 0 < N' → N' < N → β ∉ Complex.cyclotomicIntermediateField N')
    (hp : p.Prime) (hp11 : 11 ≤ p) (hpN : p ∣ N) (hp2N : ¬ p ^ 2 ∣ N) :
    p = 13 ∧ (IsGaloisConjugate β ((((1 + Real.sqrt 13) / 2 : ℝ) : ℂ)) ∨
      IsGaloisConjugate (-β) ((((1 + Real.sqrt 13) / 2 : ℝ) : ℂ))) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  set M := N / p
  have hpM_eq : p * M = N := Nat.mul_div_cancel' hpN
  have hM_pos : 0 < M := by
    by_contra h0; push Not at h0
    have : M = 0 := Nat.le_zero.mp h0
    rw [this, mul_zero] at hpM_eq; omega
  have hM_lt_N : M < N := by rw [← hpM_eq]; exact lt_mul_of_one_lt_left hM_pos hp.one_lt
  have hndvd : ¬ p ∣ M := by
    intro h; rcases h with ⟨c, hc⟩; apply hp2N; refine ⟨c, ?_⟩; rw [← hpM_eq, hc]; ring
  have hζprim : IsPrimitiveRoot (zeta p) p := isPrimitiveRoot_zeta hp.pos
  obtain ⟨α₀, hα₀, hβ₀⟩ := exists_cyclotomic_decomp_coprime hp hM_pos hndvd hζprim
    hβ.isIntegral (hpM_eq.symm ▸ hN_mem)
  have hnorm : ∃ (α : Fin p → ℂ) (lam : ℂ),
      (∀ i, IsIntegral ℤ (α i) ∧ α i ∈ CF M) ∧
      β = ∑ i : Fin p, α i * zeta p ^ (i : ℕ) ∧
      lam ∈ CF M ∧ (∀ i : Fin p, star (α i) = α (-i) + lam) ∧
      (13 ≤ p → (nzFin α).card ≤ (p - 1) / 2 ∧ lam = 0) ∧
      (p = 11 → ∀ v ∈ (nzFin α).image α,
        ((nzFin α).filter (fun i => α i = v)).card ≤ 11 - (nzFin α).card) := by
    by_cases hp13 : 13 ≤ p
    · have hreal_sum : (∑ i : Fin p, α₀ i * zeta p ^ (i : ℕ)).im = 0 := hβ₀ ▸ hreal.im_eq_zero
      have hM_sum : normTrace (∑ i : Fin p, α₀ i * zeta p ^ (i : ℕ)) < 23 / 6 := hβ₀ ▸ hMlt
      obtain ⟨α', hα', hsum', hcard', hstar'⟩ :=
        exists_decomp_card_support_le_of_thirteen_le hp hp13 hM_pos hndvd hζprim hα₀ hreal_sum
            hM_sum
      refine ⟨α', 0, hα', hβ₀.trans hsum'.symm, zero_mem _, fun i => by simpa using hstar' i,
        fun _ => ⟨hcard', rfl⟩, fun h11 => by omega⟩
    · have hne_univ : (Finset.univ : Finset (Fin p)).Nonempty :=
        Finset.univ_nonempty_iff.mpr ⟨⟨0, hp.pos⟩⟩
      obtain ⟨i_c, _, hmax_c⟩ :=
        Finset.exists_max_image Finset.univ (fun i => freqFin α₀ (α₀ i)) hne_univ
      set c := α₀ i_c
      set α : Fin p → ℂ := fun i => α₀ i - c
      have hα : ∀ i, IsIntegral ℤ (α i) ∧ α i ∈ CF M := fun i =>
        ⟨(hα₀ i).left.sub (hα₀ i_c).left, sub_mem (hα₀ i).right (hα₀ i_c).right⟩
      have hlem0 := sum_sub_const_mul_pow_primitiveRoot hp hζprim α₀ c
      have hβsum : β = ∑ i : Fin p, α i * zeta p ^ (i : ℕ) := hβ₀.trans hlem0.left.symm
      have hreal_sum : (∑ i : Fin p, α i * zeta p ^ (i : ℕ)).im = 0 := hβsum ▸ hreal.im_eq_zero
      obtain ⟨lam, hlam_mem, hbal⟩ :=
        cyclotomic_decomp_coprime_real hp hM_pos hndvd hζprim (fun i => (hα i).right) hreal_sum
      refine ⟨α, lam, hα, hβsum, hlam_mem, hbal, fun h => by omega, fun h11 v hv => ?_⟩
      rcases Finset.mem_image.mp hv with ⟨j, _, rfl⟩
      have hcard_eq : ((nzFin α).filter (fun i => α i = α j)).card ≤ freqFin α₀ (α₀ j) := by
        have hsub : (nzFin α).filter (fun i => α i = α j) ⊆
            Finset.univ.filter (fun i => α₀ i = α₀ j) := by
          intro i hi; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have heq := (Finset.mem_filter.mp hi).right
          simp only [α] at heq; linear_combination heq
        exact Finset.card_le_card hsub
      have hmax_j : freqFin α₀ (α₀ j) ≤ freqFin α₀ c := hmax_c j (Finset.mem_univ j)
      have hcard_nz : (nzFin α).card = p - freqFin α₀ c := hlem0.right
      have hfc_le : freqFin α₀ c ≤ p := by
        calc freqFin α₀ c ≤ (Finset.univ : Finset (Fin p)).card := Finset.card_le_univ _
          _ = p := Fintype.card_fin p
      omega
  obtain ⟨α, lam, hα, hβsum, hlam_mem, hbal, h13_prop, h11_prop⟩ := hnorm
  have hbal_lem := shift_properties_of_star_eq_neg_add hp (by omega) hbal
  set X := (nzFin α).card
  by_cases hX7 : 7 ≤ X
  · exact (squarefree_conductor_X_ge7 hp hp11 hM_pos hndvd hMlt hα hβsum hX7
      ⟨fun h13 => (h13_prop h13).left, h11_prop⟩).elim
  · by_cases hlam0 : lam = 0
    · have hstar : ∀ i : Fin p, star (α i) = α (-i) := fun i => by simpa [hlam0] using hbal i
      have hX_cases : X = 0 ∨ X = 1 ∨ X = 2 ∨ X = 3 ∨ X = 4 ∨ X = 5 ∨ X = 6 := by omega
      rcases hX_cases with h0 | h1 | h2 | h3 | h4 | h5 | h6
      · exfalso
        have hβ0 : β = 0 := by
          rw [hβsum, sum_eq_sum_nzFin]
          -- Unfold `nzFin` in the finite sum index.
          change ∑ i ∈ nzFin α, α i * zeta p ^ (i : ℕ) = 0
          rw [Finset.card_eq_zero.mp h0, Finset.sum_empty]
        rw [hβ0, numRoots_zero] at hnum; omega
      · exfalso
        obtain ⟨i₀, hi₀_eq⟩ := Finset.card_eq_one.mp h1
        have hi₀_mem : i₀ ∈ nzFin α := hi₀_eq ▸ Finset.mem_singleton_self i₀
        have hni₀_mem : -i₀ ∈ nzFin α := by
          simp only [nzFin, Finset.mem_filter, Finset.mem_univ, true_and] at hi₀_mem ⊢
          rw [← hstar i₀]; exact star_ne_zero.mpr hi₀_mem
        have hneg_eq : -i₀ = i₀ := Finset.mem_singleton.mp (hi₀_eq ▸ hni₀_mem)
        have hi₀0 : i₀ = 0 := by
          by_contra hne; exact neg_ne_self_of_odd_prime hp (by omega) hne hneg_eq.symm
        have hβM : β ∈ CF M := by
          rw [hβsum, sum_eq_sum_nzFin]
          -- Unfold `nzFin` in the finite sum index.
          change ∑ i ∈ nzFin α, α i * zeta p ^ (i : ℕ) ∈ CF M
          rw [hi₀_eq, Finset.sum_singleton, hi₀0]; simpa using (hα 0).right
        exact hN_min M hM_pos hM_lt_N hβM
      · exact (squarefree_conductor_X2 hp hp11 hM_pos hndvd hβ hnum hhouse hα hβsum hstar h2).elim
      · exact (squarefree_conductor_X3 hp hp11 hM_pos hndvd hβ hhouse hα hβsum hstar h3).elim
      · exact (squarefree_conductor_X4 hp hp11 hM_pos hndvd hnum hMlt hα hβsum hstar h4).elim
      · exact (squarefree_conductor_X5 hp hp11 hM_pos hndvd hβ hnum hhouse hMlt hα hβsum hstar
            h5).elim
      · exact squarefree_conductor_X6_lam0 hp hp11 hM_pos hndvd hβ hhouse hMlt hα hβsum hstar h6
    · exfalso
      have hle_half : (p + 1) / 2 ≤ X := hbal_lem.right.left hlam0
      have hp_eq11 : p = 11 := by
        have : p = 11 ∨ p = 12 := by omega
        rcases this with rfl | rfl
        · rfl
        · exact absurd hp (by decide)
      have hX6 : X = 6 := by omega
      subst hp_eq11
      exact squarefree_conductor_X6_p11_lam_ne hM_pos hndvd hβ hhouse hMlt hα hβsum hlam_mem hlam0
          hbal hX6

/-- **Theorem 5.0.13** in the range `6 ≤ numRoots β`. If `β` is a totally real cyclotomic integer
with `house β < 76 / 33` and `6 ≤ numRoots β`, then either `β` or `-β` is Galois conjugate to
`(1 + √13) / 2` (so `house β = (1 + √13) / 2`), or `β ∈ ℚ(ζ_420)`. -/
theorem conductor_dvd_420_of_six_le_numRoots {β : ℂ} (hβ : IsCyclotomicInt β)
    (hreal : IsTotallyReal β) (hhouse : house β < 76 / 33) (hnum : 6 ≤ numRoots β) :
    (IsGaloisConjugate β ((((1 + Real.sqrt 13) / 2 : ℝ) : ℂ)) ∨
      IsGaloisConjugate (-β) ((((1 + Real.sqrt 13) / 2 : ℝ) : ℂ))) ∨
    β ∈ Complex.cyclotomicIntermediateField 420 := by
  have hMlt : normTrace β < 23 / 6 := by
    rcases normTrace_lt_of_house_lt hβ.isIntegral hreal hhouse with h4 | h5 | hlt
    · exfalso
      have h2 : β = 2 ∨ β = -2 := by
        have : (β - 2) * (β + 2) = 0 := by linear_combination h4
        rcases mul_eq_zero.mp this with h | h
        · exact Or.inl (sub_eq_zero.mp h)
        · exact Or.inr (eq_neg_of_add_eq_zero_left h)
      have hci2 : IsCyclotomicInt (2 : ℂ) := by
        rw [show (2 : ℂ) = 1 + 1 by norm_num]; exact IsCyclotomicInt.one.add IsCyclotomicInt.one
      have hle2 : numRoots (2 : ℂ) ≤ 2 := by
        rw [show (2 : ℂ) = 1 + 1 by norm_num]
        calc numRoots ((1 : ℂ) + 1) ≤ numRoots 1 + numRoots 1 :=
              numRoots_add_le IsCyclotomicInt.one IsCyclotomicInt.one
          _ = 2 := by rw [(numRoots_eq_one_iff IsCyclotomicInt.one).mpr isRootOfUnity_one]
      rcases h2 with rfl | rfl
      · omega
      · rw [numRoots_neg hci2] at hnum; omega
    · exfalso
      have h5' : β = (exc2 : ℂ) ∨ β = -(exc2 : ℂ) := by
        have hsq : ((exc2 : ℂ)) ^ 2 = 5 := by
          rw [exc2_def]; exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
        have : (β - (exc2 : ℂ)) * (β + (exc2 : ℂ)) = 0 := by linear_combination h5 - hsq
        rcases mul_eq_zero.mp this with h | h
        · exact Or.inl (sub_eq_zero.mp h)
        · exact Or.inr (eq_neg_of_add_eq_zero_left h)
      have h5sum : (exc2 : ℂ) = 1 + zeta 5 + (zeta 5)⁻¹ + zeta 5 + (zeta 5)⁻¹ := by
        have hcos := zeta_pow_add_inv (by norm_num : 0 < 5) 1
        simp only [pow_one, Nat.cast_one, mul_one] at hcos
        have h2pi5 : Real.cos (2 * Real.pi / 5) = (Real.sqrt 5 - 1) / 4 := by
          have := Real.cos_pi_div_five
          rw [show 2 * Real.pi / 5 = 2 * (Real.pi / 5) by ring, Real.cos_two_mul, this]
          nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
        have hre : ((exc2 : ℂ)) = 1 + 2 * (zeta 5 + (zeta 5)⁻¹) := by
          rw [exc2_def, hcos]; norm_cast; rw [h2pi5]; ring
        linear_combination hre
      have hle5 : numRoots (exc2 : ℂ) ≤ 5 := by
        let f : Fin 5 → ℂ := ![1, zeta 5, (zeta 5)⁻¹, zeta 5, (zeta 5)⁻¹]
        have hf : ∀ i, IsRootOfUnity (f i) := fun i => by
          fin_cases i
          · exact isRootOfUnity_one
          · exact isRootOfUnity_zeta (by norm_num)
          · exact (isRootOfUnity_zeta (by norm_num)).inv
          · exact isRootOfUnity_zeta (by norm_num)
          · exact (isRootOfUnity_zeta (by norm_num)).inv
        exact numRoots_le_of_eq_sum f hf (by rw [h5sum, Fin.sum_univ_five]; simp [f])
      rcases h5' with rfl | rfl
      · omega
      · rw [numRoots_neg (by rw [h5sum]; exact
          ((((IsCyclotomicInt.one.add (.of_isRootOfUnity (isRootOfUnity_zeta (by norm_num)))).add
            (.of_isRootOfUnity (isRootOfUnity_zeta (by norm_num)).inv)).add
            (.of_isRootOfUnity (isRootOfUnity_zeta (by norm_num)))).add
            (.of_isRootOfUnity (isRootOfUnity_zeta (by norm_num)).inv)))] at hnum
        omega
    · exact hlt
  classical
  have hexN : ∃ N : ℕ, 0 < N ∧ β ∈ CF N := hβ.exists_mem_cyclotomic
  set N := Nat.find hexN
  have hN_spec : 0 < N ∧ β ∈ CF N := Nat.find_spec hexN
  have hN_pos : 0 < N := hN_spec.left
  have hN_mem : β ∈ CF N := hN_spec.right
  have hN_min : ∀ N' : ℕ, 0 < N' → N' < N → β ∉ CF N' := fun N' hpos hlt hmem =>
    Nat.find_min hexN hlt ⟨hpos, hmem⟩
  by_cases hbig : ∃ p : ℕ, p.Prime ∧ 11 ≤ p ∧ p ∣ N
  · left
    rcases hbig with ⟨p, hp, hp11, hpN⟩
    have hp2N : ¬ p ^ 2 ∣ N := fun h2 => by
      have := prime_pow_conductor_eq_four hβ hreal hnum hMlt hN_pos hN_mem hN_min hp (le_refl 2) h2
      omega
    exact (squarefree_prime_ge_11 hβ hreal hnum hhouse hMlt hN_pos hN_mem hN_min
      hp hp11 hpN hp2N).right
  · right
    push Not at hbig
    have hdvd420 : N ∣ 420 := by
      rw [Nat.dvd_iff_prime_pow_dvd_dvd]
      intro p k hp hpk
      by_cases hk0 : k = 0
      · simp [hk0]
      have hpN : p ∣ N := dvd_trans (dvd_pow_self p hk0) hpk
      have hplt11 : p < 11 := by
        by_contra hge; push Not at hge; exact hbig p hp hge hpN
      have hp_cases : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 := by
        have : p ≤ 10 := by omega
        interval_cases p
        · exact absurd hp (by decide)
        · exact absurd hp (by decide)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact absurd hp (by decide)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact absurd hp (by decide)
        · exact Or.inr (Or.inr (Or.inr rfl))
        · exact absurd hp (by decide)
        · exact absurd hp (by decide)
        · exact absurd hp (by decide)
      by_cases hk2 : 2 ≤ k
      · have h22 :=
          prime_pow_conductor_eq_four hβ hreal hnum hMlt hN_pos hN_mem hN_min hp hk2 hpk
        rw [h22.left, h22.right]; norm_num
      · have hk1 : k = 1 := by omega
        rw [hk1, pow_one]
        rcases hp_cases with rfl | rfl | rfl | rfl <;> norm_num
    exact Complex.cyclotomicIntermediateField_le_of_dvd (by norm_num) hdvd420 hN_mem

/-- **Theorem 5.0.13**, repaired, in terms of Galois conjugacy. If `β` is a totally real cyclotomic
integer with `house β < 76 / 33` and `3 ≤ numRoots β`, then one of the following holds:
1. `β` or `-β` is Galois conjugate to `(1 + √13) / 2`;
2. `β` or `-β` is Galois conjugate to `exc4 = (1 + √5) / √2`;
3. `β ∈ ℚ(ζ_420)`.

The theorem as printed omits alternative 2, which cannot be dropped: see
`exc4_counterexample_literal_firstbound`. -/
theorem conductor_dvd_420_or_isGaloisConjugate {β : ℂ} (hβ : IsCyclotomicInt β)
    (hreal : IsTotallyReal β)
    (hhouse : house β < 76 / 33) (hnum : 3 ≤ numRoots β) :
    (IsGaloisConjugate β ((((1 + Real.sqrt 13) / 2 : ℝ) : ℂ)) ∨
      IsGaloisConjugate (-β) ((((1 + Real.sqrt 13) / 2 : ℝ) : ℂ))) ∨
    (IsGaloisConjugate β (exc4 : ℂ) ∨ IsGaloisConjugate (-β) (exc4 : ℂ)) ∨
    β ∈ Complex.cyclotomicIntermediateField 420 := by
  by_cases h5 : numRoots β ≤ 5
  · rcases conjFourExceptions_or_le_house hβ hreal hnum h5 with hexc | hge
    · rcases mem_CF420_or_exc4_of_conjFourExceptions hexc with h4 | h420
      · exact Or.inr (Or.inl h4)
      · exact Or.inr (Or.inr h420)
    · linarith
  · rcases conductor_dvd_420_of_six_le_numRoots hβ hreal hhouse (by omega) with h13 | h420
    · exact Or.inl h13
    · exact Or.inr (Or.inr h420)

/-- **Theorem 5.0.13**, repaired. If `β` is a totally real cyclotomic integer with
`house β < 76 / 33` and `3 ≤ numRoots β`, then `house β = (1 + √13) / 2`, or
`house β = (1 + √5) / √2`, or `β ∈ ℚ(ζ_420)`.

The theorem as printed has only the first and third alternatives. The second cannot be dropped:
`(1 + √5) / √2` satisfies the hypotheses and lies in `ℚ(ζ_40)` but not in `ℚ(ζ_420)`; see
`exc4_counterexample_literal_firstbound`. -/
theorem conductor_dvd_420_or_house_eq {β : ℂ} (hβ : IsCyclotomicInt β) (hreal : IsTotallyReal β)
    (hhouse : house β < 76 / 33) (hnum : 3 ≤ numRoots β) :
    house β = (1 + Real.sqrt 13) / 2 ∨
    house β = (1 + Real.sqrt 5) / Real.sqrt 2 ∨
    β ∈ Complex.cyclotomicIntermediateField 420 := by
  rcases conductor_dvd_420_or_isGaloisConjugate hβ hreal hhouse hnum with h13 | h4 | h420
  · left
    rcases h13 with h | h
    · rw [house_eq_of_isGaloisConjugate h, house_alpha13]
    · rw [← house_neg hβ, house_eq_of_isGaloisConjugate h, house_alpha13]
  · right; left
    rcases h4 with h | h
    · rw [house_eq_of_isGaloisConjugate h, house_exc4, exc4_def]
    · rw [← house_neg hβ, house_eq_of_isGaloisConjugate h, house_exc4, exc4_def]
  · exact Or.inr (Or.inr h420)

/-- A weaker form of the repaired **Theorem 5.0.13**: if `β` is a totally real cyclotomic integer
with `house β < 76 / 33` and `3 ≤ numRoots β`, then `house β = (1 + √13) / 2`, or
`ConjFourExceptions β` (`β` or `-β` is Galois conjugate to one of the four exceptional numbers of
Corollary 4.2.12), or `β ∈ ℚ(ζ_420)`. -/
theorem conductor_dvd_420_or_conjFourExceptions {β : ℂ} (hβ : IsCyclotomicInt β)
    (hreal : IsTotallyReal β)
    (hhouse : house β < 76 / 33) (hnum : 3 ≤ numRoots β) :
    house β = (1 + Real.sqrt 13) / 2 ∨
    ConjFourExceptions β ∨
    β ∈ Complex.cyclotomicIntermediateField 420 := by
  rcases conductor_dvd_420_or_isGaloisConjugate hβ hreal hhouse hnum with h13 | h4 | h420
  · left
    rcases h13 with h | h
    · rw [house_eq_of_isGaloisConjugate h, house_alpha13]
    · rw [← house_neg hβ, house_eq_of_isGaloisConjugate h, house_alpha13]
  · right; left
    rw [conjFourExceptions_iff]; exact Or.inr (Or.inr (Or.inr h4))
  · exact Or.inr (Or.inr h420)

end Papers.arxiv_1004_0665
