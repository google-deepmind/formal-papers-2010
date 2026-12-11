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

public import Papers.arxiv_1004_0665.Cyclotomic84.Real

import Papers.arxiv_1004_0665.FinalReduction.XTwoThree
import Papers.arxiv_1004_0665.FinalReduction.XThreeLambdaZero
import Papers.arxiv_1004_0665.FinalReduction.Certificates
import Papers.arxiv_1004_0665.FinalReduction.CheckLambdaNeZero
import Papers.arxiv_1004_0665.FinalReduction.CheckLambdaZero
import Papers.arxiv_1004_0665.Cyclotomic84.Field84
import Papers.arxiv_1004_0665.NormalizedTrace.Cassels
import Mathlib.Data.ZMod.Units
import Mathlib.Tactic.NormNum

/-!
# The final reduction at `p = 5`: the case `X = 4`, and the classification in `ℚ(ζ₄₂₀)`

This file treats Sections 8.5 and 8.6 of the paper (`X = 4`), and assembles Sections 8.1 to 8.7
into the classification of real cyclotomic integers of small house in `ℚ(ζ₄₂₀)`.

## Main results

* `final_reduction_X4_lam_ne0`: Section 8.5 (`X = 4`, `λ ≠ 0`). No
  `β = α + λ ζ₅ + θ ζ₅² + γ ζ₅³` with `α, γ ∈ ℤ[ζ₈₄]`, `λ = α - ᾱ`, `θ = γ̄ + λ` and pairwise
  distinct coefficients has `normTrace β < 23 / 6` and `house β < 76 / 33`.
* `final_reduction_X4_lam0`: Section 8.6 (`X = 4`, `λ = 0`). The same for
  `β = α ζ₅ + ᾱ ζ₅⁻¹ + γ ζ₅² + γ̄ ζ₅⁻²`.
* `field420_real_classification_of_house_lt`: Theorem 8.0.1 combined with Corollary 7.0.10. A
  totally real cyclotomic integer `β ∈ ℚ(ζ₄₂₀)` with `house β < 76 / 33` has `numRoots β ≤ 2` or
  is one of the four exceptions of Corollary 4.2.12.

## Implementation notes

Section 8.5 departs from the paper in two places.

* The paper's formula for `4 * normTrace β` has `2 * normTrace λ` where the correct expression is
  `normTrace λ + normTrace (θ - γ)` (see `cassels_85_lam_ne_zero`). Lemma 8.5.2 is deduced in the
  paper from the incorrect formula and is not used here; the case analysis is redone from the
  correct identity.
* The paper invokes a symmetry exchanging `γ` and `θ`. That exchange replaces `β` by
  `α + λ ζ₅ + γ ζ₅² + θ ζ₅³`, and the paper does not show that this number has the same house.
  The symmetry used here is the automorphism `σ₃ : ζ₅ ↦ ζ₅³` fixing `ℚ(ζ₈₄)`, which sends `β` to
  the number of the same shape with `(α, γ)` replaced by `(α - γ, -θ̄)`, and so maps
  `(α, γ, α - γ, θ)` to `(α - γ, -θ̄, ᾱ, -γ)` (`sigma3_X4_lam_ne0`).

With these, Section 8.5 needs only the enumeration of Lemma 8.5.1 (`bigcomp1_house_gt`) and the
one at the end of the paper's case 5 (`case85_5b_house_gt`), each also applied after `σ₃`. The
remaining configurations contradict `normTrace β < 23 / 6` by Cassels' identity, except when `γ`
and `θ` are both roots of unity, which is excluded by a direct argument. The enumerations of the
paper's cases 5(a) and 8 are not needed.

Section 8.7 (`X = 5`) is the choice, in `field420_real_classification_of_house_lt`, of a most
frequent coefficient to subtract (Lemma 6.4.1), which gives `X ≤ 4` and, when `X = 4`, pairwise
distinct coefficients. Section 8.1 (`X = 1`) is Corollary 7.0.10 applied to `β ∈ ℚ(ζ₈₄)`.
-/

public section

open scoped BigOperators ComplexConjugate Real
open Complex Finset

namespace Papers.arxiv_1004_0665

attribute [local instance] Complex.isCyclotomicExtension_cyclotomicIntermediateField

/-! ### Auxiliary lemmas -/

private lemma isIntegral_star_local {z : ℂ} (hz : IsIntegral ℤ z) : IsIntegral ℤ (star z) :=
  hz.map (starRingEnd ℂ).toIntAlgHom

private lemma norm_one_of_isRootOfUnity {z : ℂ} (hz : IsRootOfUnity z) : ‖z‖ = 1 := by
  obtain ⟨n, hn, hpow⟩ := isRootOfUnity_iff.mp hz
  have h1 : ‖z‖ ^ n = 1 := by rw [← norm_pow, hpow, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg z) hn.ne').mp h1

private lemma eq_pm_I_of_star_neg_of_isRootOfUnity {z : ℂ} (hz : IsRootOfUnity z)
    (hst : star z = -z) : z = Complex.I ∨ z = -Complex.I := by
  have hre : z.re = 0 := by
    have := congr_arg Complex.re hst
    simp only [Complex.star_def, conj_re, neg_re] at this; linarith
  have hnorm : ‖z‖ = 1 := norm_one_of_isRootOfUnity hz
  have him_sq : z.im ^ 2 = 1 := by
    have h1 : Complex.normSq z = ‖z‖ ^ 2 := Complex.normSq_eq_norm_sq z
    rw [Complex.normSq_apply, hnorm, hre] at h1; nlinarith
  rcases sq_eq_one_iff.mp him_sq with hi | hi
  · left; exact Complex.ext (by rw [hre]; simp) (by rw [hi]; simp)
  · right; exact Complex.ext (by rw [hre]; simp) (by rw [hi]; simp)

/-- If `‖a‖ = ‖b‖ = 1` and `a - b = ±I`, then `a = star b`. -/
private lemma eq_star_of_norm_one_sub_eq_pm_I {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (h : a - b = Complex.I ∨ a - b = -Complex.I) : a = star b := by
  have hnsq : ∀ z : ℂ, ‖z‖ = 1 → z.re ^ 2 + z.im ^ 2 = 1 := fun z hz => by
    have h1 : Complex.normSq z = ‖z‖ ^ 2 := Complex.normSq_eq_norm_sq z
    rw [Complex.normSq_apply, hz] at h1; nlinarith
  have ha2 := hnsq a ha
  have hb2 := hnsq b hb
  rcases h with hI | hI
  · have ha_eq : a = b + Complex.I := by linear_combination hI
    have hare : a.re = b.re := by rw [ha_eq]; simp
    have haim : a.im = b.im + 1 := by rw [ha_eq]; simp
    have hbim : b.im = -1 / 2 := by rw [hare, haim] at ha2; linarith
    apply Complex.ext <;> simp [hare, haim, hbim]
    norm_num
  · have ha_eq : a = b - Complex.I := by linear_combination hI
    have hare : a.re = b.re := by rw [ha_eq]; simp
    have haim : a.im = b.im - 1 := by rw [ha_eq]; simp
    have hbim : b.im = 1 / 2 := by rw [hare, haim] at ha2; linarith
    apply Complex.ext <;> simp [hare, haim, hbim]
    norm_num

private lemma gcd_mul_unit_84 (v : (ZMod 84)ˣ) (k : ℕ) :
    Nat.gcd (((v : ZMod 84).val * k) % 84) 84 = Nat.gcd k 84 := by
  rw [← Nat.gcd_rec, Nat.gcd_comm]
  have hcop : Nat.Coprime (v : ZMod 84).val 84 := by
    have h1 : IsUnit ((v : ZMod 84).val : ZMod 84) := by
      rw [ZMod.natCast_zmod_val]; exact v.isUnit
    exact (ZMod.isUnit_iff_coprime _ _).mp h1
  exact hcop.gcd_mul_left_cancel k

private lemma cHom_inv_cancel_84 (v : (ZMod 84)ˣ) {x : ℂ}
    (hx : x ∈ Complex.cyclotomicIntermediateField 84) :
    Complex.cyclotomicRingHom 84 v⁻¹ (Complex.cyclotomicRingHom 84 v x) = x := by
  rw [← cyclotomicRingHom_mul_apply v⁻¹ v hx, inv_mul_cancel, cyclotomicRingHom_one_apply hx]

private lemma cHom_ne_of_ne_84 (v : (ZMod 84)ˣ) {x y : ℂ}
    (hx : x ∈ Complex.cyclotomicIntermediateField 84)
    (hy : y ∈ Complex.cyclotomicIntermediateField 84) (hne : x ≠ y) :
    Complex.cyclotomicRingHom 84 v x ≠ Complex.cyclotomicRingHom 84 v y := by
  intro heq; apply hne
  have := congr_arg (Complex.cyclotomicRingHom 84 v⁻¹) heq
  rwa [cHom_inv_cancel_84 v hx, cHom_inv_cancel_84 v hy] at this

private lemma cHom_ne_zero_84 (v : (ZMod 84)ˣ) {x : ℂ}
    (hx : x ∈ Complex.cyclotomicIntermediateField 84) (hne : x ≠ 0) :
    Complex.cyclotomicRingHom 84 v x ≠ 0 := by
  have h := cHom_ne_of_ne_84 v hx (zero_mem _) hne; rwa [map_zero] at h

private lemma cHom_ne_star_84 (v : (ZMod 84)ˣ) {x y : ℂ}
    (hx : x ∈ Complex.cyclotomicIntermediateField 84)
    (hy : y ∈ Complex.cyclotomicIntermediateField 84) (hne : x ≠ star y) :
    Complex.cyclotomicRingHom 84 v x ≠ star (Complex.cyclotomicRingHom 84 v y) := by
  have h := cHom_ne_of_ne_84 v hx (star_mem_cyclotomicIntermediateField hy) hne
  rwa [← cyclotomicRingHom_comm_star v hy] at h

private lemma exists_two_zeta84_gcd_ord {x : ℂ} (hxi : IsIntegral ℤ x)
    (hxm : x ∈ Complex.cyclotomicIntermediateField 84) (hx0 : x ≠ 0) (hx2 : numRoots x ≤ 2) :
    ∃ a b : Fin 84, Nat.gcd a.val 84 ≤ Nat.gcd b.val 84 ∧
      x = zeta 84 ^ a.val + zeta 84 ^ b.val := by
  obtain ⟨a, b, hab⟩ := exists_two_zeta84_of_numRoots_le_two_mem_84 hxi hxm hx0 hx2
  by_cases hle : Nat.gcd a.val 84 ≤ Nat.gcd b.val 84
  · exact ⟨a, b, hle, hab⟩
  · exact ⟨b, a, by omega, by rw [hab, add_comm]⟩

private lemma fin5_eq_or (x : Fin 5) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by
  fin_cases x <;> simp

private lemma mul_neg_fin5_mod5 (k : (ZMod 5)ˣ) (i : Fin 5)
    (h : (k : ZMod 5).val * i.val % 5 = 4) : (k : ZMod 5).val * (-i).val % 5 = 1 := by
  have hk : (k : ZMod 5).val < 5 := ZMod.val_lt _
  generalize (k : ZMod 5).val = kv at h hk ⊢
  fin_cases i <;> interval_cases kv <;> first | (exfalso; revert h; decide) | decide

private lemma isIntegral_beta_ne0 {α γ : ℂ} (hαi : IsIntegral ℤ α) (hγi : IsIntegral ℤ γ) :
    IsIntegral ℤ (α + (α - star α) * zeta 5 +
      (star γ + (α - star α)) * zeta 5 ^ 2 + γ * zeta 5 ^ 3) :=
  ((hαi.add ((hαi.sub (isIntegral_star_local hαi)).mul
    (isRootOfUnity_zeta (N := 5) (by norm_num)).isIntegral)).add
    (((isIntegral_star_local hγi).add (hαi.sub (isIntegral_star_local hαi))).mul
      (isRootOfUnity_zeta_pow 5 (by norm_num) 2).isIntegral)).add
    (hγi.mul (isRootOfUnity_zeta_pow 5 (by norm_num) 3).isIntegral)

private lemma cHom420_crt1_beta_ne0 (v : (ZMod 84)ˣ) {α γ : ℂ}
    (hαm : α ∈ Complex.cyclotomicIntermediateField 84)
    (hγm : γ ∈ Complex.cyclotomicIntermediateField 84) :
    let α' := Complex.cyclotomicRingHom 84 v α
    let γ' := Complex.cyclotomicRingHom 84 v γ
    Complex.cyclotomicRingHom 420 (crtUnit420 1 v)
      (α + (α - star α) * zeta 5 + (star γ + (α - star α)) * zeta 5 ^ 2 + γ * zeta 5 ^ 3) =
      α' + (α' - star α') * zeta 5 + (star γ' + (α' - star α')) * zeta 5 ^ 2 + γ' * zeta 5 ^ 3 := by
  have h1v : ((1 : (ZMod 5)ˣ) : ZMod 5).val = 1 := by decide
  have hαs := star_mem_cyclotomicIntermediateField hαm
  have hγs := star_mem_cyclotomicIntermediateField hγm
  simp only [map_add, map_sub, map_mul, cHom420_crt_apply_84 1 v hαm,
    cHom420_crt_apply_84 1 v hγm, cHom420_crt_apply_84 1 v hαs, cHom420_crt_apply_84 1 v hγs,
    cHom420_crt_zeta5, cHom420_crt_zeta5_pow, h1v, pow_one, one_mul,
    ← cyclotomicRingHom_comm_star v hαm, ← cyclotomicRingHom_comm_star v hγm]

private lemma isIntegral_beta_lam0 {α γ : ℂ} (hαi : IsIntegral ℤ α) (hγi : IsIntegral ℤ γ) :
    IsIntegral ℤ (α * zeta 5 + star α * zeta 5 ^ 4 + γ * zeta 5 ^ 2 + star γ * zeta 5 ^ 3) :=
  (((hαi.mul (isRootOfUnity_zeta (N := 5) (by norm_num)).isIntegral).add
    ((isIntegral_star_local hαi).mul (isRootOfUnity_zeta_pow 5 (by norm_num) 4).isIntegral)).add
    (hγi.mul (isRootOfUnity_zeta_pow 5 (by norm_num) 2).isIntegral)).add
    ((isIntegral_star_local hγi).mul (isRootOfUnity_zeta_pow 5 (by norm_num) 3).isIntegral)

private lemma cHom420_crt1_beta_lam0 (v : (ZMod 84)ˣ) {α γ : ℂ}
    (hαm : α ∈ Complex.cyclotomicIntermediateField 84)
    (hγm : γ ∈ Complex.cyclotomicIntermediateField 84) :
    let α' := Complex.cyclotomicRingHom 84 v α
    let γ' := Complex.cyclotomicRingHom 84 v γ
    Complex.cyclotomicRingHom 420 (crtUnit420 1 v)
      (α * zeta 5 + star α * zeta 5 ^ 4 + γ * zeta 5 ^ 2 + star γ * zeta 5 ^ 3) =
      α' * zeta 5 + star α' * zeta 5 ^ 4 + γ' * zeta 5 ^ 2 + star γ' * zeta 5 ^ 3 := by
  have h1v : ((1 : (ZMod 5)ˣ) : ZMod 5).val = 1 := by decide
  have hαs := star_mem_cyclotomicIntermediateField hαm
  have hγs := star_mem_cyclotomicIntermediateField hγm
  simp only [map_add, map_mul, cHom420_crt_apply_84 1 v hαm, cHom420_crt_apply_84 1 v hγm,
    cHom420_crt_apply_84 1 v hαs, cHom420_crt_apply_84 1 v hγs,
    cHom420_crt_zeta5, cHom420_crt_zeta5_pow, h1v, pow_one, one_mul,
    ← cyclotomicRingHom_comm_star v hαm, ← cyclotomicRingHom_comm_star v hγm]

/-! ### Section 8.5: the case `X = 4`, `p = 5`, `λ ≠ 0` -/

/-- **Lemma 8.5.1.** In the setting of `final_reduction_X4_lam_ne0`, `numRoots α ≤ 2` and
`numRoots γ ≤ 2` cannot both hold. -/
private lemma kill_bigcomp1 {α γ : ℂ} (hαi : IsIntegral ℤ α)
    (hαm : α ∈ Complex.cyclotomicIntermediateField 84) (hγi : IsIntegral ℤ γ)
    (hγm : γ ∈ Complex.cyclotomicIntermediateField 84)
    (hα0 : α ≠ 0) (hγ0 : γ ≠ 0) (hlam0 : α - star α ≠ 0)
    (hθ0 : star γ + (α - star α) ≠ 0) (hαγ : α ≠ γ)
    (hθγ : star γ + (α - star α) ≠ γ) (hlamγ : α - star α ≠ γ)
    (hα2 : numRoots α ≤ 2) (hγ2 : numRoots γ ≤ 2)
    (hM : normTrace (α + (α - star α) * zeta 5 +
      (star γ + (α - star α)) * zeta 5 ^ 2 + γ * zeta 5 ^ 3) < 23 / 6)
    (hho : house (α + (α - star α) * zeta 5 +
      (star γ + (α - star α)) * zeta 5 ^ 2 + γ * zeta 5 ^ 3) < 76 / 33) : False := by
  obtain ⟨a', b', hgcd_le, hα_eq⟩ := exists_two_zeta84_gcd_ord hαi hαm hα0 hα2
  obtain ⟨k0, l0, hγ_kl⟩ := exists_two_zeta84_of_numRoots_le_two_mem_84 hγi hγm hγ0 hγ2
  obtain ⟨v, hv⟩ := exists_unit_mul_eq_gcd_84 a'
  set d := Nat.gcd a'.val 84
  have hd_dvd : d ∣ 84 := Nat.gcd_dvd_right a'.val 84
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right _ (by norm_num)
  set j : Fin 84 := ⟨((v : ZMod 84).val * b'.val) % 84, Nat.mod_lt _ (by norm_num)⟩
  set k1 : Fin 84 := ⟨((v : ZMod 84).val * k0.val) % 84, Nat.mod_lt _ (by norm_num)⟩
  set l1 : Fin 84 := ⟨((v : ZMod 84).val * l0.val) % 84, Nat.mod_lt _ (by norm_num)⟩
  have hdj : d ≤ Nat.gcd j.val 84 := by
    dsimp only [j]; rw [gcd_mul_unit_84 v b'.val]; exact hgcd_le
  set β := α + (α - star α) * zeta 5 + (star γ + (α - star α)) * zeta 5 ^ 2 + γ * zeta 5 ^ 3
  have hβi : IsIntegral ℤ β := isIntegral_beta_ne0 hαi hγi
  set α' := Complex.cyclotomicRingHom 84 v α
  set γ' := Complex.cyclotomicRingHom 84 v γ
  have hα'_eq : α' = zeta 84 ^ (d % 84) + zeta 84 ^ j.val := by
    dsimp only [α']; rw [hα_eq, map_add, cyclotomicRingHom_zeta_pow, cyclotomicRingHom_zeta_pow, hv]
  have hγ'_eq : γ' = zeta 84 ^ k1.val + zeta 84 ^ l1.val := by
    dsimp only [γ']; rw [hγ_kl, map_add, cyclotomicRingHom_zeta_pow, cyclotomicRingHom_zeta_pow]
  have hβ'_eq := cHom420_crt1_beta_ne0 v hαm hγm
  have hM' : normTrace (α' + (α' - star α') * zeta 5 +
      (star γ' + (α' - star α')) * zeta 5 ^ 2 + γ' * zeta 5 ^ 3) < 23 / 6 := by
    rw [← hβ'_eq, normTrace_cyclotomicRingHom _ hβi.tower_top.isAlgebraic]; exact hM
  have hho' : house (α' + (α' - star α') * zeta 5 +
      (star γ' + (α' - star α')) * zeta 5 ^ 2 + γ' * zeta 5 ^ 3) < 76 / 33 := by
    rw [← hβ'_eq, house_cyclotomicRingHom _ hβi.tower_top.isAlgebraic]; exact hho
  have hlam_m := sub_mem hαm (star_mem_cyclotomicIntermediateField hαm)
  have hθ_m := add_mem (star_mem_cyclotomicIntermediateField hγm) hlam_m
  have hα'0 : α' ≠ 0 := cHom_ne_zero_84 v hαm hα0
  have hγ'0 : γ' ≠ 0 := cHom_ne_zero_84 v hγm hγ0
  have hlam'0 : α' - star α' ≠ 0 := by
    have h := cHom_ne_zero_84 v hlam_m hlam0
    rwa [map_sub, ← cyclotomicRingHom_comm_star v hαm] at h
  have hθ'0 : star γ' + (α' - star α') ≠ 0 := by
    have h := cHom_ne_zero_84 v hθ_m hθ0
    rwa [map_add, map_sub, ← cyclotomicRingHom_comm_star v hαm,
      ← cyclotomicRingHom_comm_star v hγm] at h
  have hα'γ' : α' ≠ γ' := cHom_ne_of_ne_84 v hαm hγm hαγ
  have hθ'γ' : star γ' + (α' - star α') ≠ γ' := by
    have h := cHom_ne_of_ne_84 v hθ_m hγm hθγ
    rwa [map_add, map_sub, ← cyclotomicRingHom_comm_star v hαm,
      ← cyclotomicRingHom_comm_star v hγm] at h
  have hlam'γ' : α' - star α' ≠ γ' := by
    have h := cHom_ne_of_ne_84 v hlam_m hγm hlamγ
    rwa [map_sub, ← cyclotomicRingHom_comm_star v hαm] at h
  by_cases hkl : k1.val ≤ l1.val
  · have hgt := bigcomp1_house_gt d j k1 l1 hd_dvd hd_pos hdj hkl
      (hα'_eq ▸ hα'0) (hγ'_eq ▸ hγ'0) (hα'_eq ▸ hlam'0) (hα'_eq ▸ hγ'_eq ▸ hθ'0)
      (hα'_eq ▸ hγ'_eq ▸ hα'γ') (hα'_eq ▸ hγ'_eq ▸ hθ'γ') (hα'_eq ▸ hγ'_eq ▸ hlam'γ')
      (hα'_eq ▸ hγ'_eq ▸ hM')
    rw [← hα'_eq, ← hγ'_eq] at hgt; linarith
  · have hlk : l1.val ≤ k1.val := by omega
    have hγ'_eq2 : γ' = zeta 84 ^ l1.val + zeta 84 ^ k1.val := by rw [hγ'_eq, add_comm]
    have hgt := bigcomp1_house_gt d j l1 k1 hd_dvd hd_pos hdj hlk
      (hα'_eq ▸ hα'0) (hγ'_eq2 ▸ hγ'0) (hα'_eq ▸ hlam'0) (hα'_eq ▸ hγ'_eq2 ▸ hθ'0)
      (hα'_eq ▸ hγ'_eq2 ▸ hα'γ') (hα'_eq ▸ hγ'_eq2 ▸ hθ'γ') (hα'_eq ▸ hγ'_eq2 ▸ hlam'γ')
      (hα'_eq ▸ hγ'_eq2 ▸ hM')
    rw [← hα'_eq, ← hγ'_eq2] at hgt; linarith

/-- Section 8.5, end of case 5: in the setting of `final_reduction_X4_lam_ne0`, `γ` cannot be a
root of unity with `numRoots (α - γ) ≤ 2`. -/
private lemma kill_case5b {α γ : ℂ} (hαi : IsIntegral ℤ α)
    (hαm : α ∈ Complex.cyclotomicIntermediateField 84) (hγi : IsIntegral ℤ γ)
    (hγm : γ ∈ Complex.cyclotomicIntermediateField 84)
    (hα0 : α ≠ 0) (hlam0 : α - star α ≠ 0)
    (hθ0 : star γ + (α - star α) ≠ 0) (hαγ : α ≠ γ)
    (hθγ : star γ + (α - star α) ≠ γ) (hlamγ : α - star α ≠ γ)
    (hγ1 : numRoots γ = 1) (hαγ2 : numRoots (α - γ) ≤ 2)
    (hM : normTrace (α + (α - star α) * zeta 5 +
      (star γ + (α - star α)) * zeta 5 ^ 2 + γ * zeta 5 ^ 3) < 23 / 6)
    (hho : house (α + (α - star α) * zeta 5 +
      (star γ + (α - star α)) * zeta 5 ^ 2 + γ * zeta 5 ^ 3) < 76 / 33) : False := by
  have hγci : IsCyclotomicInt γ := isCyclotomicInt_iff.mpr ⟨hγi, 84, by norm_num, hγm⟩
  obtain ⟨a0, hγ_a⟩ := exists_zeta84_of_isRootOfUnity_mem_84 ((numRoots_eq_one_iff hγci).mp hγ1) hγm
  obtain ⟨j0, k0, hαγ_jk⟩ := exists_two_zeta84_of_numRoots_le_two_mem_84 (hαi.sub hγi)
    (sub_mem hαm hγm) (sub_ne_zero.mpr hαγ) hαγ2
  obtain ⟨v, hv⟩ := exists_unit_mul_eq_gcd_84 a0
  set d := Nat.gcd a0.val 84
  have hd_dvd : d ∣ 84 := Nat.gcd_dvd_right a0.val 84
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right _ (by norm_num)
  set j1 : Fin 84 := ⟨((v : ZMod 84).val * j0.val) % 84, Nat.mod_lt _ (by norm_num)⟩
  set k1 : Fin 84 := ⟨((v : ZMod 84).val * k0.val) % 84, Nat.mod_lt _ (by norm_num)⟩
  set β := α + (α - star α) * zeta 5 + (star γ + (α - star α)) * zeta 5 ^ 2 + γ * zeta 5 ^ 3
  have hβi : IsIntegral ℤ β := isIntegral_beta_ne0 hαi hγi
  set α' := Complex.cyclotomicRingHom 84 v α
  set γ' := Complex.cyclotomicRingHom 84 v γ
  have hγ'_eq : γ' = zeta 84 ^ (d % 84) := by
    dsimp only [γ']; rw [hγ_a, cyclotomicRingHom_zeta_pow, zeta_pow_mod, hv, ← zeta_pow_mod]
  have hα'_eq : α' = zeta 84 ^ (d % 84) + zeta 84 ^ j1.val + zeta 84 ^ k1.val := by
    have hα_sum : α = γ + zeta 84 ^ j0.val + zeta 84 ^ k0.val := by linear_combination hαγ_jk
    dsimp only [α']; rw [hα_sum, map_add, map_add, ← hγ'_eq,
      cyclotomicRingHom_zeta_pow, cyclotomicRingHom_zeta_pow]
  have hβ'_eq := cHom420_crt1_beta_ne0 v hαm hγm
  have hM' : normTrace (α' + (α' - star α') * zeta 5 +
      (star γ' + (α' - star α')) * zeta 5 ^ 2 + γ' * zeta 5 ^ 3) < 23 / 6 := by
    rw [← hβ'_eq, normTrace_cyclotomicRingHom _ hβi.tower_top.isAlgebraic]; exact hM
  have hho' : house (α' + (α' - star α') * zeta 5 +
      (star γ' + (α' - star α')) * zeta 5 ^ 2 + γ' * zeta 5 ^ 3) < 76 / 33 := by
    rw [← hβ'_eq, house_cyclotomicRingHom _ hβi.tower_top.isAlgebraic]; exact hho
  have hlam_m := sub_mem hαm (star_mem_cyclotomicIntermediateField hαm)
  have hθ_m := add_mem (star_mem_cyclotomicIntermediateField hγm) hlam_m
  have hα'0 : α' ≠ 0 := cHom_ne_zero_84 v hαm hα0
  have hlam'0 : α' - star α' ≠ 0 := by
    have h := cHom_ne_zero_84 v hlam_m hlam0
    rwa [map_sub, ← cyclotomicRingHom_comm_star v hαm] at h
  have hθ'0 : star γ' + (α' - star α') ≠ 0 := by
    have h := cHom_ne_zero_84 v hθ_m hθ0
    rwa [map_add, map_sub, ← cyclotomicRingHom_comm_star v hαm,
      ← cyclotomicRingHom_comm_star v hγm] at h
  have hα'γ' : α' ≠ γ' := cHom_ne_of_ne_84 v hαm hγm hαγ
  have hθ'γ' : star γ' + (α' - star α') ≠ γ' := by
    have h := cHom_ne_of_ne_84 v hθ_m hγm hθγ
    rwa [map_add, map_sub, ← cyclotomicRingHom_comm_star v hαm,
      ← cyclotomicRingHom_comm_star v hγm] at h
  have hlam'γ' : α' - star α' ≠ γ' := by
    have h := cHom_ne_of_ne_84 v hlam_m hγm hlamγ
    rwa [map_sub, ← cyclotomicRingHom_comm_star v hαm] at h
  by_cases hjk : j1.val ≤ k1.val
  · have hgt := case85_5b_house_gt d j1 k1 hd_dvd hd_pos hjk
      (hα'_eq ▸ hα'0) (hα'_eq ▸ hlam'0) (hα'_eq ▸ hγ'_eq ▸ hθ'0)
      (hα'_eq ▸ hγ'_eq ▸ hα'γ') (hα'_eq ▸ hγ'_eq ▸ hθ'γ') (hα'_eq ▸ hγ'_eq ▸ hlam'γ')
      (hα'_eq ▸ hγ'_eq ▸ hM')
    rw [← hα'_eq, ← hγ'_eq] at hgt; linarith
  · have hkj : k1.val ≤ j1.val := by omega
    have hα'_eq2 : α' = zeta 84 ^ (d % 84) + zeta 84 ^ k1.val + zeta 84 ^ j1.val := by
      rw [hα'_eq]; ring
    have hgt := case85_5b_house_gt d k1 j1 hd_dvd hd_pos hkj
      (hα'_eq2 ▸ hα'0) (hα'_eq2 ▸ hlam'0) (hα'_eq2 ▸ hγ'_eq ▸ hθ'0)
      (hα'_eq2 ▸ hγ'_eq ▸ hα'γ') (hα'_eq2 ▸ hγ'_eq ▸ hθ'γ') (hα'_eq2 ▸ hγ'_eq ▸ hlam'γ')
      (hα'_eq2 ▸ hγ'_eq ▸ hM')
    rw [← hα'_eq2, ← hγ'_eq] at hgt; linarith

/-- The automorphism `σ₃ : ζ₅ ↦ ζ₅³` fixing `ℚ(ζ₈₄)` sends `β = α + λ ζ₅ + θ ζ₅² + γ ζ₅³` to the
number of the same shape built from `α' = α - γ` and `γ' = -θ̄`. It maps `(α, γ, α - γ, θ)` to
`(α - γ, -θ̄, ᾱ, -γ)`. This replaces the exchange of `γ` and `θ` used in the paper. -/
private lemma sigma3_X4_lam_ne0 {α γ : ℂ} (hαm : α ∈ Complex.cyclotomicIntermediateField 84)
    (hγm : γ ∈ Complex.cyclotomicIntermediateField 84) :
    let k3 : (ZMod 5)ˣ := ZMod.unitOfCoprime 3 (by norm_num)
    let lam := α - star α
    let θ := star γ + lam
    let α' := α - γ
    let γ' := -star θ
    Complex.cyclotomicRingHom 420 (crtUnit420 k3 1)
      (α + lam * zeta 5 + θ * zeta 5 ^ 2 + γ * zeta 5 ^ 3) =
      α' + (α' - star α') * zeta 5 + (star γ' + (α' - star α')) * zeta 5 ^ 2 + γ' * zeta 5 ^ 3 := by
  intro k3 lam θ α' γ'
  have hk3 : (k3 : ZMod 5).val = 3 := by
    rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast]
  have hαs := star_mem_cyclotomicIntermediateField hαm
  have hγs := star_mem_cyclotomicIntermediateField hγm
  have hlam_m : lam ∈ Complex.cyclotomicIntermediateField 84 := sub_mem hαm hαs
  have hθ_m : θ ∈ Complex.cyclotomicIntermediateField 84 := add_mem hγs hlam_m
  simp only [map_add, map_mul, cHom420_crt_apply_84 k3 1 hαm, cHom420_crt_apply_84 k3 1 hlam_m,
    cHom420_crt_apply_84 k3 1 hθ_m, cHom420_crt_apply_84 k3 1 hγm, cyclotomicRingHom_one_apply hαm,
    cyclotomicRingHom_one_apply hlam_m, cyclotomicRingHom_one_apply hθ_m,
    cyclotomicRingHom_one_apply hγm,
    cHom420_crt_zeta5, cHom420_crt_zeta5_pow, hk3]
  have h6 : zeta 5 ^ (3 * 2) = zeta 5 := by rw [zeta_pow_mod 5 6]; simp
  have h9 : zeta 5 ^ (3 * 3) = zeta 5 ^ 4 := by rw [zeta_pow_mod 5 9]
  rw [h6, h9]
  have hα'_st : α' - star α' = θ - γ := by
    dsimp only [α', θ, lam]; rw [star_sub]; ring
  have hθ'_eq : star γ' + (α' - star α') = -γ := by
    dsimp only [γ']; rw [hα'_st, star_neg, star_star]; ring
  have hγ'_eq : γ' = lam - γ := by
    dsimp only [γ', θ, lam]; rw [star_add, star_sub, star_star, star_star]; ring
  rw [hθ'_eq, hα'_st, hγ'_eq]
  dsimp only [α']
  linear_combination γ * zeta5_sum_zero

/-- Section 8.5 when `γ` and `θ` are roots of unity and `numRoots α, numRoots (α - γ) ≥ 3`.
Cassels' identity and `normTrace β < 23 / 6` force `λ` or `θ - γ` to be a root of unity, hence
`±I`, and two points of the unit circle differing by `±I` are complex conjugates, which gives
`θ = γ` or `λ = 0`. This replaces the enumeration in the paper's case 5(a). -/
private lemma finalReduction_X4_lam_ne0_kill_γθ {α γ : ℂ} (hαi : IsIntegral ℤ α)
    (hαm : α ∈ Complex.cyclotomicIntermediateField 84) (hγi : IsIntegral ℤ γ)
    (hγm : γ ∈ Complex.cyclotomicIntermediateField 84)
    (hlam0 : α - star α ≠ 0) (hθγ : star γ + (α - star α) ≠ γ)
    (hγ1 : numRoots γ = 1) (hθ1 : numRoots (star γ + (α - star α)) = 1)
    (hα3 : 3 ≤ numRoots α) (hαγ3 : 3 ≤ numRoots (α - γ))
    (hM : normTrace (α + (α - star α) * zeta 5 +
      (star γ + (α - star α)) * zeta 5 ^ 2 + γ * zeta 5 ^ 3) < 23 / 6) : False := by
  set lam := α - star α
  set θ := star γ + lam
  have hcas := cassels_85_lam_ne_zero hαi hαm hγi hγm
  have hγci : IsCyclotomicInt γ := isCyclotomicInt_iff.mpr ⟨hγi, 84, by norm_num, hγm⟩
  have hlam_i : IsIntegral ℤ lam := hαi.sub (isIntegral_star_local hαi)
  have hlam_m : lam ∈ Complex.cyclotomicIntermediateField 84 :=
    sub_mem hαm (star_mem_cyclotomicIntermediateField hαm)
  have hlam_ci : IsCyclotomicInt lam := isCyclotomicInt_iff.mpr ⟨hlam_i, 84, by norm_num, hlam_m⟩
  have hθ_i : IsIntegral ℤ θ := (isIntegral_star_local hγi).add hlam_i
  have hθ_m : θ ∈ Complex.cyclotomicIntermediateField 84 :=
    add_mem (star_mem_cyclotomicIntermediateField hγm) hlam_m
  have hθ_ci : IsCyclotomicInt θ := isCyclotomicInt_iff.mpr ⟨hθ_i, 84, by norm_num, hθ_m⟩
  have hθγ_ci : IsCyclotomicInt (θ - γ) :=
    isCyclotomicInt_iff.mpr ⟨hθ_i.sub hγi, 84, by norm_num, sub_mem hθ_m hγm⟩
  have hα2' := two_le_normTrace_of_three_le_numRoots_84 hαi hαm hα3
  have hαγ2' := two_le_normTrace_of_three_le_numRoots_84 (hαi.sub hγi) (sub_mem hαm hγm) hαγ3
  have hγn : ‖γ‖ = 1 := norm_one_of_isRootOfUnity ((numRoots_eq_one_iff hγci).mp hγ1)
  have hθn : ‖θ‖ = 1 := norm_one_of_isRootOfUnity ((numRoots_eq_one_iff hθ_ci).mp hθ1)
  have hMγ1 : 1 ≤ normTrace γ := by
    rw [normTrace_rootOfUnity ((numRoots_eq_one_iff hγci).mp hγ1)]
  have hMθ1 : 1 ≤ normTrace θ := by
    rw [normTrace_rootOfUnity ((numRoots_eq_one_iff hθ_ci).mp hθ1)]
  have hsmall : normTrace lam < 5 / 3 ∨ normTrace (θ - γ) < 5 / 3 := by
    by_contra hboth; push Not at hboth; linarith
  rcases hsmall with hlt | hlt
  · have hlam1 : numRoots lam = 1 := by
      have hpos := numRoots_pos_of_ne_zero hlam_ci hlam0
      by_contra hne1
      linarith [five_thirds_le_normTrace_of_two_le_numRoots_84 hlam_i hlam_m (by omega)]
    have hpm := eq_pm_I_of_star_neg_of_isRootOfUnity ((numRoots_eq_one_iff hlam_ci).mp hlam1)
      (by dsimp only [lam]; rw [star_sub, star_star]; ring)
    have hsub : θ - star γ = Complex.I ∨ θ - star γ = -Complex.I := by
      rwa [show θ - star γ = lam by dsimp only [θ]; ring]
    have heq := eq_star_of_norm_one_sub_eq_pm_I hθn (by rw [norm_star, hγn]) hsub
    rw [star_star] at heq; exact hθγ heq
  · have hθγ1 : numRoots (θ - γ) = 1 := by
      have hpos := numRoots_pos_of_ne_zero hθγ_ci (sub_ne_zero.mpr hθγ)
      by_contra hne1
      linarith [five_thirds_le_normTrace_of_two_le_numRoots_84 (hθ_i.sub hγi)
        (sub_mem hθ_m hγm) (by omega)]
    have hpm := eq_pm_I_of_star_neg_of_isRootOfUnity ((numRoots_eq_one_iff hθγ_ci).mp hθγ1)
      (by dsimp only [θ, lam]; rw [star_sub, star_add, star_sub, star_star, star_star]; ring)
    have heq := eq_star_of_norm_one_sub_eq_pm_I hθn hγn hpm
    apply hlam0; dsimp only [θ] at heq; linear_combination heq

/-- The hypotheses of `final_reduction_X4_lam_ne0` are preserved by `σ₃`: if they hold for
`(α, γ)`, then they hold for `(α - γ, -θ̄)`, so anything they imply for the latter pair may be
used. -/
private lemma finalReduction_X4_lam_ne0_sigma3 {α γ : ℂ} (hαi : IsIntegral ℤ α)
    (hαm : α ∈ Complex.cyclotomicIntermediateField 84) (hγi : IsIntegral ℤ γ)
    (hγm : γ ∈ Complex.cyclotomicIntermediateField 84)
    (hα0 : α ≠ 0) (hγ0 : γ ≠ 0) (hlam0 : α - star α ≠ 0)
    (hθ0 : star γ + (α - star α) ≠ 0) (hαγ : α ≠ γ)
    (hθγ : star γ + (α - star α) ≠ γ) (hlamθ : α - star α ≠ star γ + (α - star α))
    (hM : normTrace (α + (α - star α) * zeta 5 +
      (star γ + (α - star α)) * zeta 5 ^ 2 + γ * zeta 5 ^ 3) < 23 / 6)
    (hho : house (α + (α - star α) * zeta 5 +
      (star γ + (α - star α)) * zeta 5 ^ 2 + γ * zeta 5 ^ 3) < 76 / 33)
    {P : Prop}
    (hP : let α' := α - γ; let γ' := -star (star γ + (α - star α))
      IsIntegral ℤ α' → α' ∈ Complex.cyclotomicIntermediateField 84 →
      IsIntegral ℤ γ' → γ' ∈ Complex.cyclotomicIntermediateField 84 →
      α' ≠ 0 → γ' ≠ 0 → α' - star α' ≠ 0 → star γ' + (α' - star α') ≠ 0 →
      α' ≠ γ' → star γ' + (α' - star α') ≠ γ' → α' - star α' ≠ γ' →
      normTrace (α' + (α' - star α') * zeta 5 +
        (star γ' + (α' - star α')) * zeta 5 ^ 2 + γ' * zeta 5 ^ 3) < 23 / 6 →
      house (α' + (α' - star α') * zeta 5 +
        (star γ' + (α' - star α')) * zeta 5 ^ 2 + γ' * zeta 5 ^ 3) < 76 / 33 → P) : P := by
  set lam := α - star α
  set θ := star γ + lam
  set α' := α - γ
  set γ' := -star θ
  have hθ_i : IsIntegral ℤ θ :=
    (isIntegral_star_local hγi).add (hαi.sub (isIntegral_star_local hαi))
  have hθ_m : θ ∈ Complex.cyclotomicIntermediateField 84 :=
    add_mem (star_mem_cyclotomicIntermediateField hγm)
      (sub_mem hαm (star_mem_cyclotomicIntermediateField hαm))
  have hβi : IsIntegral ℤ (α + lam * zeta 5 + θ * zeta 5 ^ 2 + γ * zeta 5 ^ 3) :=
    isIntegral_beta_ne0 hαi hγi
  have hlam' : α' - star α' = θ - γ := by dsimp only [α', θ, lam]; rw [star_sub]; ring
  have hθ' : star γ' + (α' - star α') = -γ := by
    dsimp only [γ']; rw [hlam', star_neg, star_star]; ring
  have hγ'_sub : γ' = lam - γ := by
    dsimp only [γ', θ, lam]; rw [star_add, star_sub, star_star, star_star]; ring
  have hα'γ' : α' - γ' = star α := by dsimp only [α']; rw [hγ'_sub]; dsimp only [lam]; ring
  have hθ'γ' : (star γ' + (α' - star α')) - γ' = -lam := by rw [hθ', hγ'_sub]; ring
  have heq := sigma3_X4_lam_ne0 hαm hγm
  refine hP (hαi.sub hγi) (sub_mem hαm hγm) (isIntegral_star_local hθ_i).neg
    (neg_mem (star_mem_cyclotomicIntermediateField hθ_m)) (sub_ne_zero.mpr hαγ)
    (fun h0 => hθ0 (by simpa using congr_arg star (neg_eq_zero.mp h0)))
    (by rw [hlam']; exact sub_ne_zero.mpr hθγ) (by rw [hθ']; exact neg_ne_zero.mpr hγ0)
    (by rw [← sub_ne_zero, hα'γ']; exact fun h0 => hα0 (by simpa using congr_arg star h0))
    (by rw [← sub_ne_zero, hθ'γ']; exact neg_ne_zero.mpr hlam0)
    (by rw [hlam', hγ'_sub]; intro h0; apply hlamθ; dsimp only [θ, lam]; linear_combination -h0)
    (by rw [← heq, normTrace_cyclotomicRingHom _ hβi.tower_top.isAlgebraic]; exact hM)
    (by rw [← heq, house_cyclotomicRingHom _ hβi.tower_top.isAlgebraic]; exact hho)

/-- **Section 8.5 (`X = 4`, `p = 5`, `λ ≠ 0`).** Let `α, γ ∈ ℤ[ζ₈₄]`, `λ = α - ᾱ` and
`θ = γ̄ + λ`, and suppose the five coefficients `α, λ, θ, γ, 0` of
`β = α + λ ζ₅ + θ ζ₅² + γ ζ₅³` are pairwise distinct. Then `normTrace β < 23 / 6` and
`house β < 76 / 33` cannot both hold.

The proof uses the corrected form `cassels_85_lam_ne_zero` of the paper's formula for
`4 * normTrace β`, and the automorphism `σ₃ : ζ₅ ↦ ζ₅³` in place of the paper's exchange of `γ`
and `θ`; Lemma 8.5.2 is not used. -/
theorem final_reduction_X4_lam_ne0 {α γ : ℂ} (hαi : IsIntegral ℤ α)
    (hαm : α ∈ Complex.cyclotomicIntermediateField 84) (hγi : IsIntegral ℤ γ)
    (hγm : γ ∈ Complex.cyclotomicIntermediateField 84)
    (hα0 : α ≠ 0) (hγ0 : γ ≠ 0) (hlam0 : α - star α ≠ 0)
    (hθ0 : star γ + (α - star α) ≠ 0) (hαγ : α ≠ γ)
    (hθγ : star γ + (α - star α) ≠ γ) (hlamγ : α - star α ≠ γ)
    (hlamθ : α - star α ≠ star γ + (α - star α))
    (hM : normTrace (α + (α - star α) * zeta 5 +
      (star γ + (α - star α)) * zeta 5 ^ 2 + γ * zeta 5 ^ 3) < 23 / 6)
    (hho : house (α + (α - star α) * zeta 5 +
      (star γ + (α - star α)) * zeta 5 ^ 2 + γ * zeta 5 ^ 3) < 76 / 33) : False := by
  set lam := α - star α
  set θ := star γ + lam
  have hcas := cassels_85_lam_ne_zero hαi hαm hγi hγm
  have hαci : IsCyclotomicInt α := isCyclotomicInt_iff.mpr ⟨hαi, 84, by norm_num, hαm⟩
  have hγci : IsCyclotomicInt γ := isCyclotomicInt_iff.mpr ⟨hγi, 84, by norm_num, hγm⟩
  have hαγ_ci : IsCyclotomicInt (α - γ) :=
    isCyclotomicInt_iff.mpr ⟨hαi.sub hγi, 84, by norm_num, sub_mem hαm hγm⟩
  have hlam_i : IsIntegral ℤ lam := hαi.sub (isIntegral_star_local hαi)
  have hlam_m : lam ∈ Complex.cyclotomicIntermediateField 84 :=
    sub_mem hαm (star_mem_cyclotomicIntermediateField hαm)
  have hθ_i : IsIntegral ℤ θ := (isIntegral_star_local hγi).add hlam_i
  have hθ_m : θ ∈ Complex.cyclotomicIntermediateField 84 :=
    add_mem (star_mem_cyclotomicIntermediateField hγm) hlam_m
  have hθ_ci : IsCyclotomicInt θ := isCyclotomicInt_iff.mpr ⟨hθ_i, 84, by norm_num, hθ_m⟩
  by_cases hbc1 : numRoots α ≤ 2 ∧ numRoots γ ≤ 2
  · exact kill_bigcomp1 hαi hαm hγi hγm hα0 hγ0 hlam0 hθ0 hαγ hθγ hlamγ
      hbc1.left hbc1.right hM hho
  by_cases hbc1' : numRoots (α - γ) ≤ 2 ∧ numRoots θ ≤ 2
  · exact finalReduction_X4_lam_ne0_sigma3 hαi hαm hγi hγm hα0 hγ0 hlam0 hθ0 hαγ hθγ hlamθ hM hho
      fun h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 =>
        kill_bigcomp1 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 hbc1'.left
          (by rw [numRoots_neg hθ_ci.star, numRoots_star hθ_ci]; exact hbc1'.right) h12 h13
  by_cases hc5b : numRoots γ = 1 ∧ numRoots (α - γ) ≤ 2
  · exact kill_case5b hαi hαm hγi hγm hα0 hlam0 hθ0 hαγ hθγ hlamγ hc5b.left hc5b.right hM hho
  by_cases hc5b' : numRoots θ = 1 ∧ numRoots α ≤ 2
  · exact finalReduction_X4_lam_ne0_sigma3 hαi hαm hγi hγm hα0 hγ0 hlam0 hθ0 hαγ hθγ hlamθ hM hho
      fun h1 h2 h3 h4 h5 _ h7 h8 h9 h10 h11 h12 h13 =>
        kill_case5b h1 h2 h3 h4 h5 h7 h8 h9 h10 h11
          (by rw [numRoots_neg hθ_ci.star, numRoots_star hθ_ci]; exact hc5b'.left)
          (by
            have heq : (α - γ) - -star θ = star α := by
              dsimp only [θ, lam]; rw [star_add, star_sub, star_star, star_star]; ring
            rw [heq, numRoots_star hαci]; exact hc5b'.right)
          h12 h13
  have hMα1 := one_le_normTrace_of_ne_zero hαi hα0
  have hMγ1 := one_le_normTrace_of_ne_zero hγi hγ0
  have hMαγ1 := one_le_normTrace_of_ne_zero (hαi.sub hγi) (sub_ne_zero.mpr hαγ)
  have hMθ1 := one_le_normTrace_of_ne_zero hθ_i hθ0
  have hMlam1 := one_le_normTrace_of_ne_zero hlam_i hlam0
  have hMθγ1 := one_le_normTrace_of_ne_zero (hθ_i.sub hγi) (sub_ne_zero.mpr hθγ)
  have hnot_α_αγ : ¬ (numRoots α = 1 ∧ numRoots (α - γ) = 1) := by
    rintro ⟨h1, h2⟩; apply hbc1; refine ⟨by omega, ?_⟩
    rw [show γ = α + -(α - γ) by ring]
    have hadd := numRoots_add_le hαci hαγ_ci.neg
    rw [numRoots_neg hαγ_ci] at hadd; omega
  have hpos_α := numRoots_pos_of_ne_zero hαci hα0
  have hpos_γ := numRoots_pos_of_ne_zero hγci hγ0
  have hpos_αγ := numRoots_pos_of_ne_zero hαγ_ci (sub_ne_zero.mpr hαγ)
  have hpos_θ := numRoots_pos_of_ne_zero hθ_ci hθ0
  have hex1 : numRoots α = 1 ∨ numRoots γ = 1 ∨ numRoots (α - γ) = 1 ∨ numRoots θ = 1 := by
    by_contra hnone; push Not at hnone
    linarith [five_thirds_le_normTrace_of_two_le_numRoots_84 hαi hαm (by omega),
      five_thirds_le_normTrace_of_two_le_numRoots_84 hγi hγm (by omega),
      five_thirds_le_normTrace_of_two_le_numRoots_84 (hαi.sub hγi) (sub_mem hαm hγm) (by omega),
      five_thirds_le_normTrace_of_two_le_numRoots_84 hθ_i hθ_m (by omega)]
  rcases hex1 with hα1 | hγ1 | hαγ1 | hθ1
  · have hγ3 : 3 ≤ numRoots γ := by by_contra h; exact hbc1 ⟨by omega, by omega⟩
    have hαγ2 : 2 ≤ numRoots (α - γ) := by by_contra h; exact hnot_α_αγ ⟨hα1, by omega⟩
    have hθ2 : 2 ≤ numRoots θ := by by_contra h; exact hc5b' ⟨by omega, by omega⟩
    have hαγ_le2 : numRoots (α - γ) ≤ 2 := by
      by_contra h
      linarith [two_le_normTrace_of_three_le_numRoots_84 hγi hγm hγ3,
        two_le_normTrace_of_three_le_numRoots_84 (hαi.sub hγi) (sub_mem hαm hγm) (by omega),
        five_thirds_le_normTrace_of_two_le_numRoots_84 hθ_i hθ_m hθ2]
    have hθ_le2 : numRoots θ ≤ 2 := by
      by_contra h
      linarith [two_le_normTrace_of_three_le_numRoots_84 hγi hγm hγ3,
        five_thirds_le_normTrace_of_two_le_numRoots_84 (hαi.sub hγi) (sub_mem hαm hγm) hαγ2,
        two_le_normTrace_of_three_le_numRoots_84 hθ_i hθ_m (by omega)]
    exact hbc1' ⟨hαγ_le2, hθ_le2⟩
  · have hα3 : 3 ≤ numRoots α := by by_contra h; exact hbc1 ⟨by omega, by omega⟩
    have hαγ3 : 3 ≤ numRoots (α - γ) := by by_contra h; exact hc5b ⟨hγ1, by omega⟩
    by_cases hθ1' : numRoots θ = 1
    · exact finalReduction_X4_lam_ne0_kill_γθ hαi hαm hγi hγm hlam0 hθγ hγ1 hθ1' hα3 hαγ3 hM
    · linarith [two_le_normTrace_of_three_le_numRoots_84 hαi hαm hα3,
        two_le_normTrace_of_three_le_numRoots_84 (hαi.sub hγi) (sub_mem hαm hγm) hαγ3,
        five_thirds_le_normTrace_of_two_le_numRoots_84 hθ_i hθ_m (by omega)]
  · have hθ3 : 3 ≤ numRoots θ := by by_contra h; exact hbc1' ⟨by omega, by omega⟩
    have hγ2 : 2 ≤ numRoots γ := by by_contra h; exact hc5b ⟨by omega, by omega⟩
    have hα2 : 2 ≤ numRoots α := by by_contra h; exact hnot_α_αγ ⟨by omega, hαγ1⟩
    by_cases hα3 : 3 ≤ numRoots α
    · linarith [two_le_normTrace_of_three_le_numRoots_84 hαi hαm hα3,
        five_thirds_le_normTrace_of_two_le_numRoots_84 hγi hγm hγ2,
        two_le_normTrace_of_three_le_numRoots_84 hθ_i hθ_m hθ3]
    · by_cases hγ3 : 3 ≤ numRoots γ
      · linarith [five_thirds_le_normTrace_of_two_le_numRoots_84 hαi hαm hα2,
          two_le_normTrace_of_three_le_numRoots_84 hγi hγm hγ3,
          two_le_normTrace_of_three_le_numRoots_84 hθ_i hθ_m hθ3]
      · exact hbc1 ⟨by omega, by omega⟩
  · have hαγ3 : 3 ≤ numRoots (α - γ) := by by_contra h; exact hbc1' ⟨by omega, by omega⟩
    have hα3 : 3 ≤ numRoots α := by by_contra h; exact hc5b' ⟨hθ1, by omega⟩
    by_cases hγ1' : numRoots γ = 1
    · exact finalReduction_X4_lam_ne0_kill_γθ hαi hαm hγi hγm hlam0 hθγ hγ1' hθ1 hα3 hαγ3 hM
    · linarith [two_le_normTrace_of_three_le_numRoots_84 hαi hαm hα3,
        five_thirds_le_normTrace_of_two_le_numRoots_84 hγi hγm (by omega),
        two_le_normTrace_of_three_le_numRoots_84 (hαi.sub hγi) (sub_mem hαm hγm) hαγ3]

/-! ### Section 8.6: the case `X = 4`, `p = 5`, `λ = 0` -/

/-- **Lemma 8.6.1**, under the additional normalization
`2 * normTrace α + normTrace (α - ᾱ) ≤ 2 * normTrace γ + normTrace (γ - γ̄)`: in the setting of
`final_reduction_X4_lam0`, `numRoots α ≤ 2` and `numRoots γ ≤ 2` cannot both hold. -/
private lemma kill_bigcomp2 {α γ : ℂ} (hαi : IsIntegral ℤ α)
    (hαm : α ∈ Complex.cyclotomicIntermediateField 84) (hγi : IsIntegral ℤ γ)
    (hγm : γ ∈ Complex.cyclotomicIntermediateField 84)
    (hα0 : α ≠ 0) (hγ0 : γ ≠ 0) (hαs : α ≠ star α) (hγs : γ ≠ star γ)
    (hαγ : α ≠ γ) (hαγs : α ≠ star γ)
    (hα2 : numRoots α ≤ 2) (hγ2 : numRoots γ ≤ 2)
    (hsym : 2 * normTrace α + normTrace (α - star α) ≤ 2 * normTrace γ + normTrace (γ - star γ))
    (hM : normTrace (α * zeta 5 + star α * zeta 5 ^ 4 + γ * zeta 5 ^ 2 + star γ * zeta 5 ^ 3) <
      23 / 6)
    (hho : house (α * zeta 5 + star α * zeta 5 ^ 4 + γ * zeta 5 ^ 2 + star γ * zeta 5 ^ 3) <
      76 / 33) : False := by
  obtain ⟨a', b', hgcd_le, hα_eq⟩ := exists_two_zeta84_gcd_ord hαi hαm hα0 hα2
  obtain ⟨k0, l0, hγ_kl⟩ := exists_two_zeta84_of_numRoots_le_two_mem_84 hγi hγm hγ0 hγ2
  obtain ⟨v, hv⟩ := exists_unit_mul_eq_gcd_84 a'
  set d := Nat.gcd a'.val 84
  have hd_dvd : d ∣ 84 := Nat.gcd_dvd_right a'.val 84
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right _ (by norm_num)
  set j : Fin 84 := ⟨((v : ZMod 84).val * b'.val) % 84, Nat.mod_lt _ (by norm_num)⟩
  set k1 : Fin 84 := ⟨((v : ZMod 84).val * k0.val) % 84, Nat.mod_lt _ (by norm_num)⟩
  set l1 : Fin 84 := ⟨((v : ZMod 84).val * l0.val) % 84, Nat.mod_lt _ (by norm_num)⟩
  have hdj : d ≤ Nat.gcd j.val 84 := by
    dsimp only [j]; rw [gcd_mul_unit_84 v b'.val]; exact hgcd_le
  set β := α * zeta 5 + star α * zeta 5 ^ 4 + γ * zeta 5 ^ 2 + star γ * zeta 5 ^ 3
  have hβi : IsIntegral ℤ β := isIntegral_beta_lam0 hαi hγi
  set α' := Complex.cyclotomicRingHom 84 v α
  set γ' := Complex.cyclotomicRingHom 84 v γ
  have hα'_eq : α' = zeta 84 ^ (d % 84) + zeta 84 ^ j.val := by
    dsimp only [α']; rw [hα_eq, map_add, cyclotomicRingHom_zeta_pow, cyclotomicRingHom_zeta_pow, hv]
  have hγ'_eq : γ' = zeta 84 ^ k1.val + zeta 84 ^ l1.val := by
    dsimp only [γ']; rw [hγ_kl, map_add, cyclotomicRingHom_zeta_pow, cyclotomicRingHom_zeta_pow]
  have hβ'_eq := cHom420_crt1_beta_lam0 v hαm hγm
  have hM' : normTrace (α' * zeta 5 + star α' * zeta 5 ^ 4 + γ' * zeta 5 ^ 2 +
      star γ' * zeta 5 ^ 3) < 23 / 6 := by
    rw [← hβ'_eq, normTrace_cyclotomicRingHom _ hβi.tower_top.isAlgebraic]; exact hM
  have hho' : house (α' * zeta 5 + star α' * zeta 5 ^ 4 + γ' * zeta 5 ^ 2 +
      star γ' * zeta 5 ^ 3) < 76 / 33 := by
    rw [← hβ'_eq, house_cyclotomicRingHom _ hβi.tower_top.isAlgebraic]; exact hho
  have hsym' : 2 * normTrace α' + normTrace (α' - star α') ≤
      2 * normTrace γ' + normTrace (γ' - star γ') := by
    have h1 : normTrace α' = normTrace α := normTrace_cyclotomicRingHom v hαi.tower_top.isAlgebraic
    have h2 : normTrace γ' = normTrace γ := normTrace_cyclotomicRingHom v hγi.tower_top.isAlgebraic
    have h3 : normTrace (α' - star α') = normTrace (α - star α) := by
      have : α' - star α' = Complex.cyclotomicRingHom 84 v (α - star α) := by
        dsimp only [α']; rw [map_sub, cyclotomicRingHom_comm_star v hαm]
      rw [this]
      exact normTrace_cyclotomicRingHom v
          (hαi.sub (isIntegral_star_local hαi)).tower_top.isAlgebraic
    have h4 : normTrace (γ' - star γ') = normTrace (γ - star γ) := by
      have : γ' - star γ' = Complex.cyclotomicRingHom 84 v (γ - star γ) := by
        dsimp only [γ']; rw [map_sub, cyclotomicRingHom_comm_star v hγm]
      rw [this]
      exact normTrace_cyclotomicRingHom v
          (hγi.sub (isIntegral_star_local hγi)).tower_top.isAlgebraic
    linarith
  have hα'0 : α' ≠ 0 := cHom_ne_zero_84 v hαm hα0
  have hγ'0 : γ' ≠ 0 := cHom_ne_zero_84 v hγm hγ0
  have hα's : α' ≠ star α' := cHom_ne_star_84 v hαm hαm hαs
  have hγ's : γ' ≠ star γ' := cHom_ne_star_84 v hγm hγm hγs
  have hα'γ' : α' ≠ γ' := cHom_ne_of_ne_84 v hαm hγm hαγ
  have hα'γ's : α' ≠ star γ' := cHom_ne_star_84 v hαm hγm hαγs
  by_cases hkl : k1.val ≤ l1.val
  · have hgt := bigcomp2_house_gt d j k1 l1 hd_dvd hd_pos hdj hkl
      (hα'_eq ▸ hα'0) (hγ'_eq ▸ hγ'0) (hα'_eq ▸ hα's) (hγ'_eq ▸ hγ's)
      (hα'_eq ▸ hγ'_eq ▸ hα'γ') (hα'_eq ▸ hγ'_eq ▸ hα'γ's)
      (hα'_eq ▸ hγ'_eq ▸ hsym') (hα'_eq ▸ hγ'_eq ▸ hM')
    rw [← hα'_eq, ← hγ'_eq] at hgt; linarith
  · have hlk : l1.val ≤ k1.val := by omega
    have hγ'_eq2 : γ' = zeta 84 ^ l1.val + zeta 84 ^ k1.val := by rw [hγ'_eq, add_comm]
    have hgt := bigcomp2_house_gt d j l1 k1 hd_dvd hd_pos hdj hlk
      (hα'_eq ▸ hα'0) (hγ'_eq2 ▸ hγ'0) (hα'_eq ▸ hα's) (hγ'_eq2 ▸ hγ's)
      (hα'_eq ▸ hγ'_eq2 ▸ hα'γ') (hα'_eq ▸ hγ'_eq2 ▸ hα'γ's)
      (hα'_eq ▸ hγ'_eq2 ▸ hsym') (hα'_eq ▸ hγ'_eq2 ▸ hM')
    rw [← hα'_eq, ← hγ'_eq2] at hgt; linarith

/-- Section 8.6.4 with `γ` a root of unity: in the setting of `final_reduction_X4_lam0`,
`α - γ` (`flip = false`) or `α - γ̄` (`flip = true`) is not a sum of at most two roots of
unity. -/
private lemma kill_lam0_A (flip : Bool) {α γ : ℂ} (hαi : IsIntegral ℤ α)
    (hαm : α ∈ Complex.cyclotomicIntermediateField 84) (hγi : IsIntegral ℤ γ)
    (hγm : γ ∈ Complex.cyclotomicIntermediateField 84)
    (hα0 : α ≠ 0) (hαs : α ≠ star α) (hγs : γ ≠ star γ) (hαγ : α ≠ γ) (hαγs : α ≠ star γ)
    (hγ1 : numRoots γ = 1)
    (hdiff2 : numRoots (α - if flip then star γ else γ) ≤ 2)
    (hM : normTrace (α * zeta 5 + star α * zeta 5 ^ 4 + γ * zeta 5 ^ 2 + star γ * zeta 5 ^ 3) <
      23 / 6)
    (hho : house (α * zeta 5 + star α * zeta 5 ^ 4 + γ * zeta 5 ^ 2 + star γ * zeta 5 ^ 3) <
      76 / 33) : False := by
  have hγci : IsCyclotomicInt γ := isCyclotomicInt_iff.mpr ⟨hγi, 84, by norm_num, hγm⟩
  obtain ⟨a0, hγ_a⟩ := exists_zeta84_of_isRootOfUnity_mem_84 ((numRoots_eq_one_iff hγci).mp hγ1) hγm
  set g := if flip then star γ else γ
  have hgi : IsIntegral ℤ g := by
    cases flip <;> first | exact hγi | exact isIntegral_star_local hγi
  have hgm : g ∈ Complex.cyclotomicIntermediateField 84 := by
    cases flip <;> first | exact hγm | exact star_mem_cyclotomicIntermediateField hγm
  have hαg_ne : α - g ≠ 0 := by
    cases flip <;> first | exact sub_ne_zero.mpr hαγ | exact sub_ne_zero.mpr hαγs
  obtain ⟨j0, k0, hdiff_jk⟩ := exists_two_zeta84_of_numRoots_le_two_mem_84 (hαi.sub hgi)
    (sub_mem hαm hgm) hαg_ne hdiff2
  obtain ⟨v, hv⟩ := exists_unit_mul_eq_gcd_84 a0
  set d := Nat.gcd a0.val 84
  have hd_dvd : d ∣ 84 := Nat.gcd_dvd_right a0.val 84
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right _ (by norm_num)
  set j1 : Fin 84 := ⟨((v : ZMod 84).val * j0.val) % 84, Nat.mod_lt _ (by norm_num)⟩
  set k1 : Fin 84 := ⟨((v : ZMod 84).val * k0.val) % 84, Nat.mod_lt _ (by norm_num)⟩
  set β := α * zeta 5 + star α * zeta 5 ^ 4 + γ * zeta 5 ^ 2 + star γ * zeta 5 ^ 3
  have hβi : IsIntegral ℤ β := isIntegral_beta_lam0 hαi hγi
  set α' := Complex.cyclotomicRingHom 84 v α
  set γ' := Complex.cyclotomicRingHom 84 v γ
  have hγ'_eq : γ' = zeta 84 ^ (d % 84) := by
    dsimp only [γ']; rw [hγ_a, cyclotomicRingHom_zeta_pow, hv]
  have hα'_eq : α' = (if flip then star (zeta 84 ^ (d % 84)) else zeta 84 ^ (d % 84)) +
      zeta 84 ^ j1.val + zeta 84 ^ k1.val := by
    have hα_sum : α = g + zeta 84 ^ j0.val + zeta 84 ^ k0.val := by linear_combination hdiff_jk
    have hg'_eq : Complex.cyclotomicRingHom 84 v g =
        if flip then star (zeta 84 ^ (d % 84)) else zeta 84 ^ (d % 84) := by
      cases flip
      · exact hγ'_eq
      · simp only [g, ↓reduceIte]
        rw [← cyclotomicRingHom_comm_star v hγm]
        exact congr_arg star hγ'_eq
    dsimp only [α']; rw [hα_sum, map_add, map_add, hg'_eq,
      cyclotomicRingHom_zeta_pow, cyclotomicRingHom_zeta_pow]
  have hβ'_eq := cHom420_crt1_beta_lam0 v hαm hγm
  have hM' : normTrace (α' * zeta 5 + star α' * zeta 5 ^ 4 + γ' * zeta 5 ^ 2 +
      star γ' * zeta 5 ^ 3) < 23 / 6 := by
    rw [← hβ'_eq, normTrace_cyclotomicRingHom _ hβi.tower_top.isAlgebraic]; exact hM
  have hho' : house (α' * zeta 5 + star α' * zeta 5 ^ 4 + γ' * zeta 5 ^ 2 +
      star γ' * zeta 5 ^ 3) < 76 / 33 := by
    rw [← hβ'_eq, house_cyclotomicRingHom _ hβi.tower_top.isAlgebraic]; exact hho
  have hα'0 : α' ≠ 0 := cHom_ne_zero_84 v hαm hα0
  have hα's : α' ≠ star α' := cHom_ne_star_84 v hαm hαm hαs
  have hγ's : γ' ≠ star γ' := cHom_ne_star_84 v hγm hγm hγs
  have hα'γ' : α' ≠ γ' := cHom_ne_of_ne_84 v hαm hγm hαγ
  have hα'γ's : α' ≠ star γ' := cHom_ne_star_84 v hαm hγm hαγs
  by_cases hjk : j1.val ≤ k1.val
  · have hgt := case86_A_house_gt flip d j1 k1 hd_dvd hd_pos hjk
      (hγ'_eq ▸ hγ's) (hα'_eq ▸ hα'0) (hα'_eq ▸ hα's)
      (hα'_eq ▸ hγ'_eq ▸ hα'γ') (hα'_eq ▸ hγ'_eq ▸ hα'γ's) (hα'_eq ▸ hγ'_eq ▸ hM')
    rw [← hα'_eq, ← hγ'_eq] at hgt; linarith
  · have hkj : k1.val ≤ j1.val := by omega
    have hα'_eq2 : α' = (if flip then star (zeta 84 ^ (d % 84)) else zeta 84 ^ (d % 84)) +
        zeta 84 ^ k1.val + zeta 84 ^ j1.val := by rw [hα'_eq]; ring
    have hgt := case86_A_house_gt flip d k1 j1 hd_dvd hd_pos hkj
      (hγ'_eq ▸ hγ's) (hα'_eq2 ▸ hα'0) (hα'_eq2 ▸ hα's)
      (hα'_eq2 ▸ hγ'_eq ▸ hα'γ') (hα'_eq2 ▸ hγ'_eq ▸ hα'γ's) (hα'_eq2 ▸ hγ'_eq ▸ hM')
    rw [← hα'_eq2, ← hγ'_eq] at hgt; linarith

/-- Section 8.6.4 with `numRoots γ ≤ 2`: in the setting of `final_reduction_X4_lam0`,
`α - γ` (`flip = false`) or `α - γ̄` (`flip = true`) is not a root of unity. -/
private lemma kill_lam0_B (flip : Bool) {α γ : ℂ} (hαi : IsIntegral ℤ α)
    (hαm : α ∈ Complex.cyclotomicIntermediateField 84) (hγi : IsIntegral ℤ γ)
    (hγm : γ ∈ Complex.cyclotomicIntermediateField 84)
    (hα0 : α ≠ 0) (hγ0 : γ ≠ 0) (hαs : α ≠ star α) (hγs : γ ≠ star γ)
    (hαγ : α ≠ γ) (hαγs : α ≠ star γ)
    (hγ2 : numRoots γ ≤ 2)
    (hdiff1 : numRoots (α - if flip then star γ else γ) = 1)
    (hM : normTrace (α * zeta 5 + star α * zeta 5 ^ 4 + γ * zeta 5 ^ 2 + star γ * zeta 5 ^ 3) <
      23 / 6)
    (hho : house (α * zeta 5 + star α * zeta 5 ^ 4 + γ * zeta 5 ^ 2 + star γ * zeta 5 ^ 3) <
      76 / 33) : False := by
  obtain ⟨a', b', hgcd_le, hγ_eq⟩ := exists_two_zeta84_gcd_ord hγi hγm hγ0 hγ2
  set g := if flip then star γ else γ
  have hgi : IsIntegral ℤ g := by
    cases flip <;> first | exact hγi | exact isIntegral_star_local hγi
  have hgm : g ∈ Complex.cyclotomicIntermediateField 84 := by
    cases flip <;> first | exact hγm | exact star_mem_cyclotomicIntermediateField hγm
  have hdiff_ci : IsCyclotomicInt (α - g) :=
    isCyclotomicInt_iff.mpr ⟨hαi.sub hgi, 84, by norm_num, sub_mem hαm hgm⟩
  obtain ⟨k0, hdiff_k⟩ := exists_zeta84_of_isRootOfUnity_mem_84
    ((numRoots_eq_one_iff hdiff_ci).mp hdiff1) (sub_mem hαm hgm)
  obtain ⟨v, hv⟩ := exists_unit_mul_eq_gcd_84 a'
  set d := Nat.gcd a'.val 84
  have hd_dvd : d ∣ 84 := Nat.gcd_dvd_right a'.val 84
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right _ (by norm_num)
  set j1 : Fin 84 := ⟨((v : ZMod 84).val * b'.val) % 84, Nat.mod_lt _ (by norm_num)⟩
  set k1 : Fin 84 := ⟨((v : ZMod 84).val * k0.val) % 84, Nat.mod_lt _ (by norm_num)⟩
  have hdj : d ≤ Nat.gcd j1.val 84 := by
    dsimp only [j1]; rw [gcd_mul_unit_84 v b'.val]; exact hgcd_le
  set β := α * zeta 5 + star α * zeta 5 ^ 4 + γ * zeta 5 ^ 2 + star γ * zeta 5 ^ 3
  have hβi : IsIntegral ℤ β := isIntegral_beta_lam0 hαi hγi
  set α' := Complex.cyclotomicRingHom 84 v α
  set γ' := Complex.cyclotomicRingHom 84 v γ
  have hγ'_eq : γ' = zeta 84 ^ (d % 84) + zeta 84 ^ j1.val := by
    dsimp only [γ']; rw [hγ_eq, map_add, cyclotomicRingHom_zeta_pow, cyclotomicRingHom_zeta_pow, hv]
  have hα'_eq : α' = (if flip then star (zeta 84 ^ (d % 84) + zeta 84 ^ j1.val)
      else zeta 84 ^ (d % 84) + zeta 84 ^ j1.val) + zeta 84 ^ k1.val := by
    have hα_sum : α = g + zeta 84 ^ k0.val := by linear_combination hdiff_k
    have hg'_eq : Complex.cyclotomicRingHom 84 v g =
        if flip then star (zeta 84 ^ (d % 84) + zeta 84 ^ j1.val)
        else zeta 84 ^ (d % 84) + zeta 84 ^ j1.val := by
      cases flip
      · exact hγ'_eq
      · simp only [g, ↓reduceIte]
        rw [← cyclotomicRingHom_comm_star v hγm]
        exact congr_arg star hγ'_eq
    dsimp only [α']; rw [hα_sum, map_add, hg'_eq, cyclotomicRingHom_zeta_pow]
  have hβ'_eq := cHom420_crt1_beta_lam0 v hαm hγm
  have hM' : normTrace (α' * zeta 5 + star α' * zeta 5 ^ 4 + γ' * zeta 5 ^ 2 +
      star γ' * zeta 5 ^ 3) < 23 / 6 := by
    rw [← hβ'_eq, normTrace_cyclotomicRingHom _ hβi.tower_top.isAlgebraic]; exact hM
  have hho' : house (α' * zeta 5 + star α' * zeta 5 ^ 4 + γ' * zeta 5 ^ 2 +
      star γ' * zeta 5 ^ 3) < 76 / 33 := by
    rw [← hβ'_eq, house_cyclotomicRingHom _ hβi.tower_top.isAlgebraic]; exact hho
  have hα'0 : α' ≠ 0 := cHom_ne_zero_84 v hαm hα0
  have hγ'0 : γ' ≠ 0 := cHom_ne_zero_84 v hγm hγ0
  have hα's : α' ≠ star α' := cHom_ne_star_84 v hαm hαm hαs
  have hγ's : γ' ≠ star γ' := cHom_ne_star_84 v hγm hγm hγs
  have hα'γ' : α' ≠ γ' := cHom_ne_of_ne_84 v hαm hγm hαγ
  have hα'γ's : α' ≠ star γ' := cHom_ne_star_84 v hαm hγm hαγs
  have hgt := case86_B_house_gt flip d j1 k1 hd_dvd hd_pos hdj
    (hγ'_eq ▸ hγ'0) (hγ'_eq ▸ hγ's) (hα'_eq ▸ hα'0) (hα'_eq ▸ hα's)
    (hα'_eq ▸ hγ'_eq ▸ hα'γ') (hα'_eq ▸ hγ'_eq ▸ hα'γ's) (hα'_eq ▸ hγ'_eq ▸ hM')
  rw [← hα'_eq, ← hγ'_eq] at hgt; linarith

/-- Section 8.6 when `numRoots x ≥ 3`, covering Lemma 8.6.2 and Sections 8.6.3 and 8.6.4: no
`x * ζ₅ + x̄ * ζ₅⁴ + y * ζ₅² + ȳ * ζ₅³` with pairwise distinct coefficients has normalized trace
less than `23 / 6` and house less than `76 / 33`. -/
private lemma finalReduction_X4_lam0_ge3 {x y : ℂ} (hxi : IsIntegral ℤ x)
    (hxm : x ∈ Complex.cyclotomicIntermediateField 84) (hyi : IsIntegral ℤ y)
    (hym : y ∈ Complex.cyclotomicIntermediateField 84)
    (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hxs : x ≠ star x) (hys : y ≠ star y)
    (hxy : x ≠ y) (hxys : x ≠ star y) (hx3 : 3 ≤ numRoots x)
    (hMxy : normTrace (x * zeta 5 + star x * zeta 5 ^ 4 + y * zeta 5 ^ 2 + star y * zeta 5 ^ 3) <
      23 / 6)
    (hhoxy : house (x * zeta 5 + star x * zeta 5 ^ 4 + y * zeta 5 ^ 2 + star y * zeta 5 ^ 3) <
      76 / 33) : False := by
  have hcas := cassels_85_lam_zero hxi hxm hyi hym
  have hMx := two_le_normTrace_of_three_le_numRoots_84 hxi hxm hx3
  have hMxs := one_le_normTrace_of_ne_zero (hxi.sub (isIntegral_star_local hxi))
    (sub_ne_zero.mpr hxs)
  have hMys := one_le_normTrace_of_ne_zero (hyi.sub (isIntegral_star_local hyi))
    (sub_ne_zero.mpr hys)
  have hMxy_1 := one_le_normTrace_of_ne_zero (hxi.sub hyi) (sub_ne_zero.mpr hxy)
  have hMxys_1 := one_le_normTrace_of_ne_zero (hxi.sub (isIntegral_star_local hyi))
    (sub_ne_zero.mpr hxys)
  have hyci : IsCyclotomicInt y := isCyclotomicInt_iff.mpr ⟨hyi, 84, by norm_num, hym⟩
  have hy_pos : 1 ≤ numRoots y := numRoots_pos_of_ne_zero hyci hy0
  have hru_of_lt : ∀ {z : ℂ}, IsIntegral ℤ z → z ∈ Complex.cyclotomicIntermediateField 84 →
      z ≠ 0 → normTrace z < 5 / 3 → IsRootOfUnity z := fun {z} hzi hzm hz0 hlt => by
    have hzci : IsCyclotomicInt z := isCyclotomicInt_iff.mpr ⟨hzi, 84, by norm_num, hzm⟩
    have hpos := numRoots_pos_of_ne_zero hzci hz0
    refine (numRoots_eq_one_iff hzci).mp ?_
    by_contra hne1
    linarith [five_thirds_le_normTrace_of_two_le_numRoots_84 hzi hzm (by omega)]
  by_cases hy3 : 3 ≤ numRoots y
  · have hMy := two_le_normTrace_of_three_le_numRoots_84 hyi hym hy3
    have hun : ‖x - y‖ = 1 := norm_one_of_isRootOfUnity (hru_of_lt (hxi.sub hyi) (sub_mem hxm hym)
      (sub_ne_zero.mpr hxy) (by linarith))
    have hvn : ‖x - star y‖ = 1 := norm_one_of_isRootOfUnity (hru_of_lt
      (hxi.sub (isIntegral_star_local hyi))
      (sub_mem hxm (star_mem_cyclotomicIntermediateField hym))
      (sub_ne_zero.mpr hxys) (by linarith))
    have hsmall : normTrace (x - star x) < 5 / 3 ∨ normTrace (y - star y) < 5 / 3 := by
      by_contra hboth; push Not at hboth; linarith
    rcases hsmall with hlt | hlt
    · have hpm := eq_pm_I_of_star_neg_of_isRootOfUnity (hru_of_lt
        (hxi.sub (isIntegral_star_local hxi))
        (sub_mem hxm (star_mem_cyclotomicIntermediateField hxm)) (sub_ne_zero.mpr hxs) hlt)
        (by rw [star_sub, star_star]; ring)
      have hsub : (x - y) - star (x - star y) = x - star x := by rw [star_sub, star_star]; ring
      have heq := eq_star_of_norm_one_sub_eq_pm_I hun (by rw [norm_star, hvn]) (hsub.symm ▸ hpm)
      rw [star_star] at heq; apply hys; linear_combination -heq
    · have hpm := eq_pm_I_of_star_neg_of_isRootOfUnity (hru_of_lt
        (hyi.sub (isIntegral_star_local hyi))
        (sub_mem hym (star_mem_cyclotomicIntermediateField hym)) (sub_ne_zero.mpr hys) hlt)
        (by rw [star_sub, star_star]; ring)
      have hsub : (x - star y) - (x - y) = y - star y := by ring
      have heq := eq_star_of_norm_one_sub_eq_pm_I hvn hun (hsub.symm ▸ hpm)
      rw [star_sub] at heq; apply hxs; linear_combination heq
  · rcases (by omega : numRoots y = 1 ∨ numRoots y = 2) with hy1 | hy2
    · have hMy : normTrace y = 1 := normTrace_rootOfUnity ((numRoots_eq_one_iff hyci).mp hy1)
      by_cases h1 : numRoots (x - y) ≤ 2
      · exact kill_lam0_A false hxi hxm hyi hym hx0 hxs hys hxy hxys hy1 (by simpa using h1)
          hMxy hhoxy
      · by_cases h2 : numRoots (x - star y) ≤ 2
        · exact kill_lam0_A true hxi hxm hyi hym hx0 hxs hys hxy hxys hy1 (by simpa using h2)
            hMxy hhoxy
        · linarith [two_le_normTrace_of_three_le_numRoots_84 (hxi.sub hyi) (sub_mem hxm hym)
              (by omega),
            two_le_normTrace_of_three_le_numRoots_84 (hxi.sub (isIntegral_star_local hyi))
              (sub_mem hxm (star_mem_cyclotomicIntermediateField hym)) (by omega)]
    · have hMy := five_thirds_le_normTrace_of_two_le_numRoots_84 hyi hym (by omega)
      have hxy_ci : IsCyclotomicInt (x - y) :=
        isCyclotomicInt_iff.mpr ⟨hxi.sub hyi, 84, by norm_num, sub_mem hxm hym⟩
      have hxys_ci : IsCyclotomicInt (x - star y) :=
        isCyclotomicInt_iff.mpr ⟨hxi.sub (isIntegral_star_local hyi), 84, by norm_num,
          sub_mem hxm (star_mem_cyclotomicIntermediateField hym)⟩
      by_cases h1 : numRoots (x - y) = 1
      · exact kill_lam0_B false hxi hxm hyi hym hx0 hy0 hxs hys hxy hxys (by omega)
          (by simpa using h1) hMxy hhoxy
      · by_cases h2 : numRoots (x - star y) = 1
        · exact kill_lam0_B true hxi hxm hyi hym hx0 hy0 hxs hys hxy hxys (by omega)
            (by simpa using h2) hMxy hhoxy
        · have h1pos := numRoots_pos_of_ne_zero hxy_ci (sub_ne_zero.mpr hxy)
          have h2pos := numRoots_pos_of_ne_zero hxys_ci (sub_ne_zero.mpr hxys)
          linarith [five_thirds_le_normTrace_of_two_le_numRoots_84 (hxi.sub hyi) (sub_mem hxm hym)
              (by omega),
            five_thirds_le_normTrace_of_two_le_numRoots_84 (hxi.sub (isIntegral_star_local hyi))
              (sub_mem hxm (star_mem_cyclotomicIntermediateField hym)) (by omega)]

/-- **Section 8.6 (`X = 4`, `p = 5`, `λ = 0`).** Let `α, γ ∈ ℤ[ζ₈₄]` with `0, α, ᾱ, γ, γ̄`
pairwise distinct, and let `β = α ζ₅ + ᾱ ζ₅⁴ + γ ζ₅² + γ̄ ζ₅³`. Then `normTrace β < 23 / 6` and
`house β < 76 / 33` cannot both hold. -/
theorem final_reduction_X4_lam0 {α γ : ℂ} (hαi : IsIntegral ℤ α)
    (hαm : α ∈ Complex.cyclotomicIntermediateField 84) (hγi : IsIntegral ℤ γ)
    (hγm : γ ∈ Complex.cyclotomicIntermediateField 84)
    (hα0 : α ≠ 0) (hγ0 : γ ≠ 0) (hαs : α ≠ star α) (hγs : γ ≠ star γ)
    (hαγ : α ≠ γ) (hαγs : α ≠ star γ)
    (hM : normTrace (α * zeta 5 + star α * zeta 5 ^ 4 + γ * zeta 5 ^ 2 + star γ * zeta 5 ^ 3) <
      23 / 6)
    (hho : house (α * zeta 5 + star α * zeta 5 ^ 4 + γ * zeta 5 ^ 2 + star γ * zeta 5 ^ 3) <
      76 / 33) : False := by
  set β := α * zeta 5 + star α * zeta 5 ^ 4 + γ * zeta 5 ^ 2 + star γ * zeta 5 ^ 3
  have hβi : IsIntegral ℤ β := isIntegral_beta_lam0 hαi hγi
  have hswap_β :
      let k2 : (ZMod 5)ˣ := ZMod.unitOfCoprime 2 (by norm_num)
      Complex.cyclotomicRingHom 420 (crtUnit420 k2 1) β =
        star γ * zeta 5 + star (star γ) * zeta 5 ^ 4 + α * zeta 5 ^ 2 + star α * zeta 5 ^ 3 := by
    intro k2
    have hk2 : (k2 : ZMod 5).val = 2 := by rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast]
    have hαs_m := star_mem_cyclotomicIntermediateField hαm
    have hγs_m := star_mem_cyclotomicIntermediateField hγm
    dsimp only [β]
    simp only [map_add, map_mul, cHom420_crt_apply_84 k2 1 hαm, cHom420_crt_apply_84 k2 1 hγm,
      cHom420_crt_apply_84 k2 1 hαs_m, cHom420_crt_apply_84 k2 1 hγs_m,
      cyclotomicRingHom_one_apply hαm, cyclotomicRingHom_one_apply hγm, cyclotomicRingHom_one_apply
          hαs_m, cyclotomicRingHom_one_apply hγs_m,
      cHom420_crt_zeta5, cHom420_crt_zeta5_pow, hk2, star_star]
    have h8 : zeta 5 ^ (2 * 4) = zeta 5 ^ 3 := by rw [zeta_pow_mod 5 8]
    have h6 : zeta 5 ^ (2 * 3) = zeta 5 := by rw [zeta_pow_mod 5 6]; simp
    rw [h8, h6]; ring
  by_cases hα3 : 3 ≤ numRoots α
  · exact finalReduction_X4_lam0_ge3 hαi hαm hγi hγm hα0 hγ0 hαs hγs hαγ hαγs hα3 hM hho
  have hγci : IsCyclotomicInt γ := isCyclotomicInt_iff.mpr ⟨hγi, 84, by norm_num, hγm⟩
  have hM' : normTrace (star γ * zeta 5 + star (star γ) * zeta 5 ^ 4 +
      α * zeta 5 ^ 2 + star α * zeta 5 ^ 3) < 23 / 6 := by
    rw [← hswap_β, normTrace_cyclotomicRingHom _ hβi.tower_top.isAlgebraic]; exact hM
  have hho' : house (star γ * zeta 5 + star (star γ) * zeta 5 ^ 4 +
      α * zeta 5 ^ 2 + star α * zeta 5 ^ 3) < 76 / 33 := by
    rw [← hswap_β, house_cyclotomicRingHom _ hβi.tower_top.isAlgebraic]; exact hho
  have hγs0 : star γ ≠ 0 := fun h0 => hγ0 (by simpa using congr_arg star h0)
  have hγs_ne : star γ ≠ star (star γ) := by rw [star_star]; exact Ne.symm hγs
  have hγsαs : star γ ≠ star α := fun h0 =>
    hαγ (by have h := congr_arg star h0; rw [star_star, star_star] at h; exact h.symm)
  by_cases hγ3 : 3 ≤ numRoots γ
  · exact finalReduction_X4_lam0_ge3 (isIntegral_star_local hγi)
      (star_mem_cyclotomicIntermediateField hγm) hαi hαm hγs0 hα0 hγs_ne hαs (Ne.symm hαγs) hγsαs
      (by rw [numRoots_star hγci]; exact hγ3) hM' hho'
  by_cases hsym : 2 * normTrace α + normTrace (α - star α) ≤
      2 * normTrace γ + normTrace (γ - star γ)
  · exact kill_bigcomp2 hαi hαm hγi hγm hα0 hγ0 hαs hγs hαγ hαγs (by omega) (by omega) hsym hM hho
  · push Not at hsym
    have hsym' : 2 * normTrace (star γ) + normTrace (star γ - star (star γ)) ≤
        2 * normTrace α + normTrace (α - star α) := by
      have h1 : normTrace (star γ) = normTrace γ := normTrace_star hγci
      have h2 : normTrace (star γ - star (star γ)) = normTrace (γ - star γ) := by
        rw [star_star, show star γ - γ = -(γ - star γ) by ring,
          normTrace_neg (hγci.sub hγci.star)]
      linarith
    exact kill_bigcomp2 (isIntegral_star_local hγi) (star_mem_cyclotomicIntermediateField hγm)
      hαi hαm hγs0 hα0 hγs_ne hαs (Ne.symm hαγs) hγsαs
      (by rw [numRoots_star hγci]; omega) (by omega) hsym' hM' hho'

/-! ### Theorem 8.0.1: the classification in `ℚ(ζ₄₂₀)` -/

/-- The conclusion of `field420_real_classification_of_house_lt` for a Galois conjugate of `β`
implies it for `β`. -/
private lemma transfer_cHom420 {β : ℂ} (hβi : IsIntegral ℤ β)
    (hβm : β ∈ Complex.cyclotomicIntermediateField 420) (u : (ZMod 420)ˣ)
    (hres : numRoots (Complex.cyclotomicRingHom 420 u β) ≤ 2 ∨
      ConjFourExceptions (Complex.cyclotomicRingHom 420 u β)) :
    numRoots β ≤ 2 ∨ ConjFourExceptions β := by
  rcases hres with h2 | he
  · left; rwa [numRoots_cyclotomicRingHom (by norm_num : 0 < 420) u hβi hβm] at h2
  · right
    exact conjFourExceptions_of_isGaloisConjugate
      (isGaloisConjugate_cyclotomicRingHom u hβi.tower_top.isAlgebraic) he

private lemma finalReduction_card_nz (a : Fin 5 → ℂ) :
    (Finset.univ.filter (fun i : Fin 5 => a i ≠ 0)).card =
      (if a 0 ≠ 0 then 1 else 0) + (if a 1 ≠ 0 then 1 else 0) +
      (if a 2 ≠ 0 then 1 else 0) + (if a 3 ≠ 0 then 1 else 0) +
      (if a 4 ≠ 0 then 1 else 0) := by
  rw [Finset.card_filter, Fin.sum_univ_five]

private lemma finalReduction_cHom_k {β : ℂ} {a : Fin 5 → ℂ}
    (ha_m : ∀ i : Fin 5, a i ∈ Complex.cyclotomicIntermediateField 84)
    (hβ_exp : β = a 0 + a 1 * zeta 5 + a 2 * zeta 5 ^ 2 + a 3 * zeta 5 ^ 3 + a 4 * zeta 5 ^ 4)
    (k : (ZMod 5)ˣ) :
    Complex.cyclotomicRingHom 420 (crtUnit420 k 1) β =
      a 0 + a 1 * zeta 5 ^ (k : ZMod 5).val +
      a 2 * zeta 5 ^ ((k : ZMod 5).val * 2 % 5) +
      a 3 * zeta 5 ^ ((k : ZMod 5).val * 3 % 5) +
      a 4 * zeta 5 ^ ((k : ZMod 5).val * 4 % 5) := by
  rw [hβ_exp]
  simp only [map_add, map_mul, cHom420_crt_apply_84 k 1 (ha_m _), cyclotomicRingHom_one_apply
      (ha_m _),
    cHom420_crt_zeta5, cHom420_crt_zeta5_pow]
  rw [zeta_pow_mod 5 ((k : ZMod 5).val * 2), zeta_pow_mod 5 ((k : ZMod 5).val * 3),
    zeta_pow_mod 5 ((k : ZMod 5).val * 4)]

/-- Case `X = 2` (`λ = 0`) of `field420_real_classification_of_house_lt` (Section 8.2). -/
private lemma finalReduction_case_X2 {β : ℂ} {a : Fin 5 → ℂ}
    (hβ : IsCyclotomicInt β) (hmem : β ∈ Complex.cyclotomicIntermediateField 420)
    (hhouse : house β < 76 / 33)
    (ha_im : ∀ i : Fin 5, IsIntegral ℤ (a i) ∧ a i ∈ Complex.cyclotomicIntermediateField 84)
    (hβ_exp : β = a 0 + a 1 * zeta 5 + a 2 * zeta 5 ^ 2 + a 3 * zeta 5 ^ 3 + a 4 * zeta 5 ^ 4)
    (hX2 : (Finset.univ.filter (fun i : Fin 5 => a i ≠ 0)).card = 2)
    (hbal1 : star (a 1) = a 4) (hbal2 : star (a 2) = a 3)
    (hbal3 : star (a 3) = a 2) (hbal4 : star (a 4) = a 1) :
    numRoots β ≤ 2 ∨ ConjFourExceptions β := by
  have h14_iff : a 1 = 0 ↔ a 4 = 0 :=
    ⟨fun h => by rw [h, star_zero] at hbal1; exact hbal1.symm,
     fun h => by rw [h, star_zero] at hbal4; exact hbal4.symm⟩
  have h23_iff : a 2 = 0 ↔ a 3 = 0 :=
    ⟨fun h => by rw [h, star_zero] at hbal2; exact hbal2.symm,
     fun h => by rw [h, star_zero] at hbal3; exact hbal3.symm⟩
  have ha0 : a 0 = 0 := by
    by_contra h0
    have hcard := finalReduction_card_nz a
    rw [hX2] at hcard
    by_cases h1 : a 1 = 0 <;> by_cases h2 : a 2 = 0 <;>
      simp [h0, h1, h2, ← h14_iff, ← h23_iff] at hcard
  by_cases h1 : a 1 = 0
  · have h4 : a 4 = 0 := h14_iff.mp h1
    let k3 : (ZMod 5)ˣ := ZMod.unitOfCoprime 3 (by norm_num)
    have hk3 : (k3 : ZMod 5).val = 3 := by rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast]
    have hβ' : Complex.cyclotomicRingHom 420 (crtUnit420 k3 1) β =
        a 2 * zeta 5 + star (a 2) * zeta 5 ^ 4 := by
      rw [finalReduction_cHom_k (fun i => (ha_im i).right) hβ_exp k3, hk3, ha0, h1, h4, hbal2]
      norm_num
    have hho' : house (a 2 * zeta 5 + star (a 2) * zeta 5 ^ 4) < 76 / 33 := by
      rw [← hβ', house_cyclotomicRingHom _ hβ.isAlgebraic]; exact hhouse
    exact transfer_cHom420 hβ.isIntegral hmem (crtUnit420 k3 1)
      (hβ' ▸ final_reduction_X2 (ha_im 2).left (ha_im 2).right hho')
  · have h2 : a 2 = 0 := by
      by_contra h2
      have hcard := finalReduction_card_nz a
      rw [hX2] at hcard
      simp [ha0, h1, h2, mt h14_iff.mpr h1, mt h23_iff.mpr h2] at hcard
    have h3 : a 3 = 0 := h23_iff.mp h2
    have hβ_eq : β = a 1 * zeta 5 + star (a 1) * zeta 5 ^ 4 := by
      rw [hβ_exp, ha0, h2, h3, hbal1]; ring
    rw [hβ_eq] at hhouse ⊢
    exact final_reduction_X2 (ha_im 1).left (ha_im 1).right hhouse

/-- Case `X = 3, λ = 0` of `field420_real_classification_of_house_lt` (Section 8.3). -/
private lemma finalReduction_case_X3_lam0 {β : ℂ} {a : Fin 5 → ℂ}
    (hβ : IsCyclotomicInt β) (hmem : β ∈ Complex.cyclotomicIntermediateField 420)
    (hhouse : house β < 76 / 33)
    (ha_im : ∀ i : Fin 5, IsIntegral ℤ (a i) ∧ a i ∈ Complex.cyclotomicIntermediateField 84)
    (hβ_exp : β = a 0 + a 1 * zeta 5 + a 2 * zeta 5 ^ 2 + a 3 * zeta 5 ^ 3 + a 4 * zeta 5 ^ 4)
    (hX3 : (Finset.univ.filter (fun i : Fin 5 => a i ≠ 0)).card = 3)
    (hbal0 : star (a 0) = a 0) (hbal1 : star (a 1) = a 4) (hbal2 : star (a 2) = a 3)
    (hbal3 : star (a 3) = a 2) (hbal4 : star (a 4) = a 1) :
    numRoots β ≤ 2 ∨ ConjFourExceptions β := by
  have h14_iff : a 1 = 0 ↔ a 4 = 0 :=
    ⟨fun h => by rw [h, star_zero] at hbal1; exact hbal1.symm,
     fun h => by rw [h, star_zero] at hbal4; exact hbal4.symm⟩
  have h23_iff : a 2 = 0 ↔ a 3 = 0 :=
    ⟨fun h => by rw [h, star_zero] at hbal2; exact hbal2.symm,
     fun h => by rw [h, star_zero] at hbal3; exact hbal3.symm⟩
  have ha0 : a 0 ≠ 0 := by
    intro h0
    have hcard := finalReduction_card_nz a
    rw [hX3] at hcard
    by_cases h1 : a 1 = 0 <;> by_cases h2 : a 2 = 0 <;>
      simp [h0, h1, h2, ← h14_iff, ← h23_iff] at hcard
  by_cases h1 : a 1 = 0
  · have h4 : a 4 = 0 := h14_iff.mp h1
    have h2 : a 2 ≠ 0 := by
      intro h2
      have hcard := finalReduction_card_nz a
      rw [hX3] at hcard
      simp [ha0, h1, h2, h4, h23_iff.mp h2] at hcard
    let k3 : (ZMod 5)ˣ := ZMod.unitOfCoprime 3 (by norm_num)
    have hk3 : (k3 : ZMod 5).val = 3 := by rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast]
    have hβ' : Complex.cyclotomicRingHom 420 (crtUnit420 k3 1) β =
        a 0 + a 2 * zeta 5 + star (a 2) * zeta 5 ^ 4 := by
      rw [finalReduction_cHom_k (fun i => (ha_im i).right) hβ_exp k3, hk3, h1, h4, hbal2]; norm_num
    have hho' : house (a 0 + a 2 * zeta 5 + star (a 2) * zeta 5 ^ 4) < 76 / 33 := by
      rw [← hβ', house_cyclotomicRingHom _ hβ.isAlgebraic]; exact hhouse
    exact transfer_cHom420 hβ.isIntegral hmem (crtUnit420 k3 1)
      (hβ' ▸ final_reduction_X3_lam0 (ha_im 0).left (ha_im 0).right hbal0 ha0
        (ha_im 2).left (ha_im 2).right h2 hho')
  · have h2 : a 2 = 0 := by
      by_contra h2
      have hcard := finalReduction_card_nz a
      rw [hX3] at hcard
      simp [ha0, h1, h2, mt h14_iff.mpr h1, mt h23_iff.mpr h2] at hcard
    have h3 : a 3 = 0 := h23_iff.mp h2
    have hβ_eq : β = a 0 + a 1 * zeta 5 + star (a 1) * zeta 5 ^ 4 := by
      rw [hβ_exp, h2, h3, hbal1]; ring
    rw [hβ_eq] at hhouse ⊢
    exact final_reduction_X3_lam0 (ha_im 0).left (ha_im 0).right hbal0 ha0
      (ha_im 1).left (ha_im 1).right h1 hhouse

/-- Case `X = 3, λ ≠ 0` of `field420_real_classification_of_house_lt` (Section 8.4). -/
private lemma finalReduction_case_X3_lam_ne0 {β lam : ℂ} {a : Fin 5 → ℂ}
    (hβ : IsCyclotomicInt β) (hhouse : house β < 76 / 33)
    (ha_im : ∀ i : Fin 5, IsIntegral ℤ (a i) ∧ a i ∈ Complex.cyclotomicIntermediateField 84)
    (hβ_exp : β = a 0 + a 1 * zeta 5 + a 2 * zeta 5 ^ 2 + a 3 * zeta 5 ^ 3 + a 4 * zeta 5 ^ 4)
    (hX3 : (Finset.univ.filter (fun i : Fin 5 => a i ≠ 0)).card = 3)
    (hlam0 : lam ≠ 0) (hbal0 : star (a 0) = a 0 + lam) (hbal1 : star (a 1) = a 4 + lam)
    (hbal2 : star (a 2) = a 3 + lam) (hbal3 : star (a 3) = a 2 + lam)
    (hbal4 : star (a 4) = a 1 + lam) : False := by
  have ha0 : a 0 ≠ 0 := fun h0 => hlam0 (by rw [h0, star_zero, zero_add] at hbal0; exact hbal0.symm)
  have hlam_eq : lam = star (a 0) - a 0 := by linear_combination -hbal0
  have hαr : a 0 ≠ star (a 0) := fun heq => hlam0 (by rw [hlam_eq, ← heq, sub_self])
  have hnot14 : ¬ (a 1 = 0 ∧ a 4 = 0) := fun ⟨h1, h4⟩ =>
    hlam0 (by rw [h1, h4, star_zero, zero_add] at hbal1; exact hbal1.symm)
  have hnot23 : ¬ (a 2 = 0 ∧ a 3 = 0) := fun ⟨h2, h3⟩ =>
    hlam0 (by rw [h2, h3, star_zero, zero_add] at hbal2; exact hbal2.symm)
  have hcase4 : (a 3 = 0 ∧ a 4 = 0) ∨ (a 1 = 0 ∧ a 2 = 0) ∨
      (a 1 = 0 ∧ a 3 = 0) ∨ (a 2 = 0 ∧ a 4 = 0) := by
    have hcard := finalReduction_card_nz a
    rw [hX3] at hcard
    by_cases h1 : a 1 = 0 <;> by_cases h2 : a 2 = 0 <;>
    by_cases h3 : a 3 = 0 <;> by_cases h4 : a 4 = 0 <;>
      simp only [ha0, h1, h2, h3, h4, ne_eq, not_true_eq_false, not_false_eq_true,
        ↓reduceIte] at hcard
    all_goals
      first
      | exact Or.inl ⟨h3, h4⟩
      | exact Or.inr (Or.inl ⟨h1, h2⟩)
      | exact Or.inr (Or.inr (Or.inl ⟨h1, h3⟩))
      | exact Or.inr (Or.inr (Or.inr ⟨h2, h4⟩))
      | exact False.elim (hnot14 ⟨h1, h4⟩)
      | exact False.elim (hnot23 ⟨h2, h3⟩)
      | omega
  have hkill_k : ∀ k : (ZMod 5)ˣ,
      Complex.cyclotomicRingHom 420 (crtUnit420 k 1) β =
        a 0 + (a 0 - star (a 0)) * (zeta 5 + zeta 5 ^ 2) → False := fun k hβ' => by
    have hho' : house (a 0 + (a 0 - star (a 0)) * (zeta 5 + zeta 5 ^ 2)) < 76 / 33 := by
      rw [← hβ', house_cyclotomicRingHom _ hβ.isAlgebraic]; exact hhouse
    exact final_reduction_X3_lam_ne0 (ha_im 0).left (ha_im 0).right hαr hho'
  have hcHom := finalReduction_cHom_k (fun i => (ha_im i).right) hβ_exp
  rcases hcase4 with ⟨h3, h4⟩ | ⟨h1, h2⟩ | ⟨h1, h3⟩ | ⟨h2, h4⟩
  · have h1v : a 1 = a 0 - star (a 0) := by
      rw [h4, star_zero] at hbal4; linear_combination -hbal4 - hlam_eq
    have h2v : a 2 = a 0 - star (a 0) := by
      rw [h3, star_zero] at hbal3; linear_combination -hbal3 - hlam_eq
    have h1u : ((1 : (ZMod 5)ˣ) : ZMod 5).val = 1 := by decide
    exact hkill_k 1 (by rw [hcHom 1, h1u, h1v, h2v, h3, h4]; norm_num; ring)
  · have h3v : a 3 = a 0 - star (a 0) := by
      rw [h2, star_zero] at hbal2; linear_combination -hbal2 - hlam_eq
    have h4v : a 4 = a 0 - star (a 0) := by
      rw [h1, star_zero] at hbal1; linear_combination -hbal1 - hlam_eq
    let k4 : (ZMod 5)ˣ := ZMod.unitOfCoprime 4 (by norm_num)
    have hk4 : (k4 : ZMod 5).val = 4 := by rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast]
    exact hkill_k k4 (by rw [hcHom k4, hk4, h1, h2, h3v, h4v]; norm_num; ring)
  · have h2v : a 2 = a 0 - star (a 0) := by
      rw [h3, star_zero] at hbal3; linear_combination -hbal3 - hlam_eq
    have h4v : a 4 = a 0 - star (a 0) := by
      rw [h1, star_zero] at hbal1; linear_combination -hbal1 - hlam_eq
    let k3 : (ZMod 5)ˣ := ZMod.unitOfCoprime 3 (by norm_num)
    have hk3 : (k3 : ZMod 5).val = 3 := by rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast]
    exact hkill_k k3 (by rw [hcHom k3, hk3, h1, h3, h2v, h4v]; norm_num; ring)
  · have h1v : a 1 = a 0 - star (a 0) := by
      rw [h4, star_zero] at hbal4; linear_combination -hbal4 - hlam_eq
    have h3v : a 3 = a 0 - star (a 0) := by
      rw [h2, star_zero] at hbal2; linear_combination -hbal2 - hlam_eq
    let k2 : (ZMod 5)ˣ := ZMod.unitOfCoprime 2 (by norm_num)
    have hk2 : (k2 : ZMod 5).val = 2 := by rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast]
    exact hkill_k k2 (by rw [hcHom k2, hk2, h2, h4, h1v, h3v]; norm_num; ring)

/-- Case `X = 4, λ ≠ 0` of `field420_real_classification_of_house_lt` (Section 8.5). -/
private lemma finalReduction_case_X4_lam_ne0 {β lam : ℂ} {a : Fin 5 → ℂ} {i₀ : Fin 5}
    (hβ : IsCyclotomicInt β) (hM : normTrace β < 23 / 6) (hhouse : house β < 76 / 33)
    (ha_im : ∀ i : Fin 5, IsIntegral ℤ (a i) ∧ a i ∈ Complex.cyclotomicIntermediateField 84)
    (hβ_exp : β = a 0 + a 1 * zeta 5 + a 2 * zeta 5 ^ 2 + a 3 * zeta 5 ^ 3 + a 4 * zeta 5 ^ 4)
    (hai₀ : a i₀ = 0) (hinj : Function.Injective a) (hlam0 : lam ≠ 0)
    (hbal : ∀ i : Fin 5, star (a i) = a (-i) + lam)
    (hbal0 : star (a 0) = a 0 + lam) (hbal1 : star (a 1) = a 4 + lam)
    (hbal2 : star (a 2) = a 3 + lam) (hbal3 : star (a 3) = a 2 + lam)
    (hbal4 : star (a 4) = a 1 + lam) : False := by
  have hi₀_ne0 : i₀ ≠ 0 := by
    intro h0; subst h0; rw [hai₀, star_zero, zero_add] at hbal0; exact hlam0 hbal0.symm
  have hlam_eq : lam = star (a 0) - a 0 := by linear_combination -hbal0
  have hdispatch : ∀ (k : (ZMod 5)ˣ) (jγ jθ : Fin 5),
      (k : ZMod 5).val * i₀.val % 5 = 4 → (k : ZMod 5).val * jγ.val % 5 = 3 →
      (k : ZMod 5).val * jθ.val % 5 = 2 →
      Complex.cyclotomicRingHom 420 (crtUnit420 k 1) β =
        a 0 + (a 0 - star (a 0)) * zeta 5 +
        (star (a jγ) + (a 0 - star (a 0))) * zeta 5 ^ 2 + a jγ * zeta 5 ^ 3 →
      a jθ = star (a jγ) + (a 0 - star (a 0)) → False := by
    intro k jγ jθ hi4 hj3 hj2 hβ' hjθ_eq
    have hM' : normTrace (a 0 + (a 0 - star (a 0)) * zeta 5 +
        (star (a jγ) + (a 0 - star (a 0))) * zeta 5 ^ 2 + a jγ * zeta 5 ^ 3) < 23 / 6 := by
      rw [← hβ', normTrace_cyclotomicRingHom _ hβ.isAlgebraic]; exact hM
    have hho' : house (a 0 + (a 0 - star (a 0)) * zeta 5 +
        (star (a jγ) + (a 0 - star (a 0))) * zeta 5 ^ 2 + a jγ * zeta 5 ^ 3) < 76 / 33 := by
      rw [← hβ', house_cyclotomicRingHom _ hβ.isAlgebraic]; exact hhouse
    have hneg_i₀ : a (-i₀) = a 0 - star (a 0) := by
      have := hbal i₀; rw [hai₀, star_zero] at this; linear_combination -this - hlam_eq
    have hjγ_ne0 : jγ ≠ 0 := by intro h0; subst h0; simp at hj3
    have hjγ_nei0 : jγ ≠ i₀ := by intro h0; subst h0; omega
    have hjθ_nei0 : jθ ≠ i₀ := by intro h0; subst h0; omega
    have hjγ_nejθ : jγ ≠ jθ := by intro h0; subst h0; omega
    have hkv_neg := mul_neg_fin5_mod5 k i₀ hi4
    have hjγ_ne_ni0 : jγ ≠ -i₀ := by intro h0; subst h0; omega
    have hjθ_ne_ni0 : jθ ≠ -i₀ := by intro h0; subst h0; omega
    exact final_reduction_X4_lam_ne0 (ha_im 0).left (ha_im 0).right (ha_im jγ).left (ha_im jγ).right
      (fun h => hi₀_ne0.symm (hinj (h.trans hai₀.symm)))
      (fun h => hjγ_nei0 (hinj (h.trans hai₀.symm)))
      (fun h => hlam0 (by linear_combination hlam_eq - h))
      (fun h => hjθ_nei0 (hinj ((hjθ_eq.trans h).trans hai₀.symm)))
      (fun h => hjγ_ne0.symm (hinj h))
      (fun h => hjγ_nejθ.symm (hinj (hjθ_eq.trans h)))
      (fun h => hjγ_ne_ni0.symm (hinj (hneg_i₀.trans h)))
      (fun h => hjθ_ne_ni0.symm (hinj ((hneg_i₀.trans h).trans hjθ_eq.symm)))
      hM' hho'
  have hcHom := finalReduction_cHom_k (fun i => (ha_im i).right) hβ_exp
  rcases fin5_eq_or i₀ with h0 | h1 | h2 | h3 | h4
  · exact absurd h0 hi₀_ne0
  · have ha1 : a 1 = 0 := h1 ▸ hai₀
    let k4 : (ZMod 5)ˣ := ZMod.unitOfCoprime 4 (by norm_num)
    have hk4 : (k4 : ZMod 5).val = 4 := by rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast]
    have ha4 : a 4 = a 0 - star (a 0) := by
      rw [ha1, star_zero] at hbal1; linear_combination -hbal1 - hlam_eq
    have ha3 : a 3 = star (a 2) + (a 0 - star (a 0)) := by linear_combination -hbal2 - hlam_eq
    exact hdispatch k4 2 3 (by rw [h1]; simp [hk4]) (by simp [hk4]) (by simp [hk4])
      (by rw [hcHom k4, hk4, ha1, ha4, ha3]; norm_num; ring) ha3
  · have ha2 : a 2 = 0 := h2 ▸ hai₀
    let k2 : (ZMod 5)ˣ := ZMod.unitOfCoprime 2 (by norm_num)
    have hk2 : (k2 : ZMod 5).val = 2 := by rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast]
    have ha3 : a 3 = a 0 - star (a 0) := by
      rw [ha2, star_zero] at hbal2; linear_combination -hbal2 - hlam_eq
    have ha1 : a 1 = star (a 4) + (a 0 - star (a 0)) := by linear_combination -hbal4 - hlam_eq
    exact hdispatch k2 4 1 (by rw [h2]; simp [hk2]) (by simp [hk2]) (by simp [hk2])
      (by rw [hcHom k2, hk2, ha2, ha3, ha1]; norm_num; ring) ha1
  · have ha3 : a 3 = 0 := h3 ▸ hai₀
    let k3 : (ZMod 5)ˣ := ZMod.unitOfCoprime 3 (by norm_num)
    have hk3 : (k3 : ZMod 5).val = 3 := by rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast]
    have ha2 : a 2 = a 0 - star (a 0) := by
      rw [ha3, star_zero] at hbal3; linear_combination -hbal3 - hlam_eq
    have ha4 : a 4 = star (a 1) + (a 0 - star (a 0)) := by linear_combination -hbal1 - hlam_eq
    exact hdispatch k3 1 4 (by rw [h3]; simp [hk3]) (by simp [hk3]) (by simp [hk3])
      (by rw [hcHom k3, hk3, ha3, ha2, ha4]; norm_num; ring) ha4
  · have ha4 : a 4 = 0 := h4 ▸ hai₀
    have h1u : ((1 : (ZMod 5)ˣ) : ZMod 5).val = 1 := by decide
    have ha1 : a 1 = a 0 - star (a 0) := by
      rw [ha4, star_zero] at hbal4; linear_combination -hbal4 - hlam_eq
    have ha2 : a 2 = star (a 3) + (a 0 - star (a 0)) := by linear_combination -hbal3 - hlam_eq
    exact hdispatch 1 3 2 (by rw [h4]; decide) (by decide) (by decide)
      (by rw [hcHom 1, h1u, ha4, ha1, ha2]; norm_num) ha2

/-- Case `X = 1` (`λ = 0`) of `field420_real_classification_of_house_lt` (Section 8.1): here
`β = a 0 ∈ ℚ(ζ₈₄)`, and Corollary 7.0.10 (`field84_real_classification_of_house_lt`) applies. -/
private lemma finalReduction_case_X1 {β : ℂ} {a : Fin 5 → ℂ}
    (hβ : IsCyclotomicInt β) (hreal : IsTotallyReal β) (hhouse : house β < 76 / 33)
    (ha0_m : a 0 ∈ Complex.cyclotomicIntermediateField 84)
    (hβ_exp : β = a 0 + a 1 * zeta 5 + a 2 * zeta 5 ^ 2 + a 3 * zeta 5 ^ 3 + a 4 * zeta 5 ^ 4)
    (hX1 : (Finset.univ.filter (fun i : Fin 5 => a i ≠ 0)).card = 1)
    (hbal1 : star (a 1) = a 4) (hbal2 : star (a 2) = a 3)
    (hbal3 : star (a 3) = a 2) (hbal4 : star (a 4) = a 1) :
    numRoots β ≤ 2 ∨ ConjFourExceptions β := by
  have hcard := finalReduction_card_nz a
  rw [hX1] at hcard
  have h14_iff : a 1 = 0 ↔ a 4 = 0 :=
    ⟨fun h => by rw [h, star_zero] at hbal1; exact hbal1.symm,
     fun h => by rw [h, star_zero] at hbal4; exact hbal4.symm⟩
  have h23_iff : a 2 = 0 ↔ a 3 = 0 :=
    ⟨fun h => by rw [h, star_zero] at hbal2; exact hbal2.symm,
     fun h => by rw [h, star_zero] at hbal3; exact hbal3.symm⟩
  have h14_0 : a 1 = 0 ∧ a 4 = 0 := by
    by_cases h1 : a 1 = 0
    · exact ⟨h1, h14_iff.mp h1⟩
    · exfalso; have h4 : a 4 ≠ 0 := mt h14_iff.mpr h1
      simp only [h1, h4, ne_eq, not_false_eq_true, ↓reduceIte] at hcard; omega
  have h23_0 : a 2 = 0 ∧ a 3 = 0 := by
    by_cases h2 : a 2 = 0
    · exact ⟨h2, h23_iff.mp h2⟩
    · exfalso; have h3 : a 3 ≠ 0 := mt h23_iff.mpr h2
      simp only [h2, h3, ne_eq, not_false_eq_true, ↓reduceIte] at hcard; omega
  have hβ_84 : β ∈ Complex.cyclotomicIntermediateField 84 := by
    rw [show β = a 0 by rw [hβ_exp, h14_0.left, h14_0.right, h23_0.left, h23_0.right]; ring]
    exact ha0_m
  rcases field84_real_classification_of_house_lt hβ hreal hβ_84 hhouse with h2 | h1 | h3
  · exact Or.inl h2
  · exact Or.inr ((conjFourExceptions_iff β).mpr (Or.inl h1))
  · exact Or.inr ((conjFourExceptions_iff β).mpr (Or.inr (Or.inr (Or.inl h3))))

/-- **Theorem 8.0.1, combined with Corollary 7.0.10.** Let `β ∈ ℚ(ζ₄₂₀)` be a totally real
cyclotomic integer with `house β < 76 / 33`. Then `numRoots β ≤ 2`, or one of `β`, `-β` is Galois
conjugate to one of `(√3 + √7) / 2`, `√5`, `1 + 2 cos (2 π / 7)`, `(1 + √5) / √2`
(`ConjFourExceptions β`).

The paper's Theorem 8.0.1 assumes `numRoots β ≥ 3` and concludes that `β ∈ ℚ(ζ₈₄)` or
`house β ∈ {√5, (1 + √5) / √2}`. The statement here does not assert `β ∈ ℚ(ζ₈₄)`: it also applies
Corollary 7.0.10 to the elements of `ℚ(ζ₈₄)`, and so gives the classification of `β` itself. -/
theorem field420_real_classification_of_house_lt {β : ℂ} (hβ : IsCyclotomicInt β)
    (hreal : IsTotallyReal β)
    (hmem : β ∈ Complex.cyclotomicIntermediateField 420) (hhouse : house β < 76 / 33) :
    numRoots β ≤ 2 ∨ ConjFourExceptions β := by
  rcases normTrace_lt_of_house_lt hβ.isIntegral hreal hhouse with h4 | h5 | hM
  · left
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [h4]; norm_num : β ^ 2 = (2 : ℂ) ^ 2) with
      rfl | rfl
    · simpa [one_add_one_eq_two] using numRoots_le_two_of_add isRootOfUnity_one isRootOfUnity_one
    · rw [show (-2 : ℂ) = (-1 : ℂ) + (-1 : ℂ) by ring]
      exact numRoots_le_two_of_add isRootOfUnity_neg_one isRootOfUnity_neg_one
  · right
    rw [conjFourExceptions_iff]; right; left
    have he2 : (exc2 : ℂ) ^ 2 = 5 := by
      rw [exc2_def]; exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (h5.trans he2.symm) with h | h
    · left; rw [h]; exact IsGaloisConjugate.refl (h ▸ hβ.isAlgebraic)
    · right; rw [h, neg_neg]
      exact IsGaloisConjugate.refl (by have := hβ.isAlgebraic.neg; rwa [h, neg_neg] at this)
  have hmem' : β ∈ Complex.cyclotomicIntermediateField (5 * 84) := by simpa using hmem
  have hprim5 : IsPrimitiveRoot (zeta 5) 5 := isPrimitiveRoot_zeta (N := 5) (by norm_num)
  obtain ⟨c, hc, hsum_c⟩ := exists_cyclotomic_decomp_coprime (by decide : Nat.Prime 5)
    (by norm_num : 0 < 84) (by norm_num : ¬ 5 ∣ 84) hprim5 hβ.isIntegral hmem'
  obtain ⟨i₀, _, hi₀_max⟩ := Finset.exists_max_image Finset.univ
    (fun i : Fin 5 => (Finset.univ.filter (fun j : Fin 5 => c j = c i)).card) Finset.univ_nonempty
  set a : Fin 5 → ℂ := fun i => c i - c i₀
  have ha_im : ∀ i : Fin 5, IsIntegral ℤ (a i) ∧ a i ∈ Complex.cyclotomicIntermediateField 84 :=
    fun i => ⟨(hc i).left.sub (hc i₀).left, sub_mem (hc i).right (hc i₀).right⟩
  have hzero := sum_sub_const_mul_pow_primitiveRoot (by decide : Nat.Prime 5) hprim5 c (c i₀)
  have hβ_sum : β = ∑ i : Fin 5, a i * zeta 5 ^ i.val := by rw [hsum_c]; exact hzero.left.symm
  have hβ_exp :
      β = a 0 + a 1 * zeta 5 + a 2 * zeta 5 ^ 2 + a 3 * zeta 5 ^ 3 + a 4 * zeta 5 ^ 4 := by
    rw [hβ_sum, Fin.sum_univ_five]
    -- Evaluate `Fin 5` exponents in `Fin.sum_univ_five`
    change a 0 * zeta 5 ^ 0 + a 1 * zeta 5 ^ 1 + a 2 * zeta 5 ^ 2 +
      a 3 * zeta 5 ^ 3 + a 4 * zeta 5 ^ 4 = _
    ring
  set Snz := Finset.univ.filter (fun i : Fin 5 => a i ≠ 0)
  have hai₀ : a i₀ = 0 := sub_self (c i₀)
  have hX_le4 : Snz.card ≤ 4 := by
    have h1 : 1 ≤ (Finset.univ.filter (fun j : Fin 5 => c j = c i₀)).card :=
      Finset.card_pos.mpr ⟨i₀, by simp⟩
    have h2 : Snz.card = 5 - (Finset.univ.filter (fun j : Fin 5 => c j = c i₀)).card := hzero.right
    omega
  have hreal_im : (∑ i : Fin 5, a i * zeta 5 ^ i.val).im = 0 := hβ_sum ▸ hreal.im_eq_zero
  obtain ⟨lam, _, hbal⟩ := cyclotomic_decomp_coprime_real (by decide : Nat.Prime 5)
    (by norm_num : 0 < 84) (by norm_num : ¬ 5 ∣ 84) hprim5 (fun i => (ha_im i).right) hreal_im
  have hlam_ge3 : lam ≠ 0 → 3 ≤ Snz.card :=
    (shift_properties_of_star_eq_neg_add (by decide : Nat.Prime 5) (by norm_num) hbal).right.left
  have hbal0 : star (a 0) = a 0 + lam := by simpa using hbal 0
  have hbal1 : star (a 1) = a 4 + lam := by
    simpa [show -(1 : Fin 5) = 4 by decide] using hbal 1
  have hbal2 : star (a 2) = a 3 + lam := by
    simpa [show -(2 : Fin 5) = 3 by decide] using hbal 2
  have hbal3 : star (a 3) = a 2 + lam := by
    simpa [show -(3 : Fin 5) = 2 by decide] using hbal 3
  have hbal4 : star (a 4) = a 1 + lam := by
    simpa [show -(4 : Fin 5) = 1 by decide] using hbal 4
  rcases (by omega : Snz.card = 0 ∨ Snz.card = 1 ∨ Snz.card = 2 ∨ Snz.card = 3 ∨ Snz.card = 4) with
    hX0 | hX1 | hX2 | hX3 | hX4
  · left
    have hall0 : ∀ i : Fin 5, a i = 0 := fun i => by
      by_contra hne
      have hi : i ∈ Snz := by simp [Snz, hne]
      have := Finset.card_pos.mpr ⟨i, hi⟩; omega
    rw [show β = 0 by rw [hβ_exp, hall0 0, hall0 1, hall0 2, hall0 3, hall0 4]; ring, numRoots_zero]
    norm_num
  · have hlam0 : lam = 0 := by by_contra hne; have := hlam_ge3 hne; omega
    rw [hlam0, add_zero] at hbal1 hbal2 hbal3 hbal4
    exact finalReduction_case_X1 hβ hreal hhouse (ha_im 0).right hβ_exp hX1
      hbal1 hbal2 hbal3 hbal4
  · have hlam0 : lam = 0 := by by_contra hne; have := hlam_ge3 hne; omega
    rw [hlam0, add_zero] at hbal1 hbal2 hbal3 hbal4
    exact finalReduction_case_X2 hβ hmem hhouse ha_im hβ_exp hX2 hbal1 hbal2 hbal3 hbal4
  · by_cases hlam0 : lam = 0
    · rw [hlam0, add_zero] at hbal0 hbal1 hbal2 hbal3 hbal4
      exact finalReduction_case_X3_lam0 hβ hmem hhouse ha_im hβ_exp hX3
        hbal0 hbal1 hbal2 hbal3 hbal4
    · exact False.elim (finalReduction_case_X3_lam_ne0 hβ hhouse ha_im hβ_exp hX3
        hlam0 hbal0 hbal1 hbal2 hbal3 hbal4)
  · exfalso
    have hinj : Function.Injective a := fun i j hij => by
      have hle1 : (Finset.univ.filter (fun k : Fin 5 => c k = c i)).card ≤ 1 := by
        have hmax := hi₀_max i (Finset.mem_univ i); have h2 := hzero.right; omega
      by_contra hne
      have hsub : ({i, j} : Finset (Fin 5)) ⊆ Finset.univ.filter (fun k : Fin 5 => c k = c i) := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hx with rfl | rfl
        · rfl
        · exact (sub_left_inj.mp hij).symm
      have := Finset.card_le_card hsub; rw [Finset.card_pair hne] at this; omega
    by_cases hlam0 : lam = 0
    · rw [hlam0, add_zero] at hbal0 hbal1 hbal2 hbal3 hbal4
      have hi₀_eq : i₀ = 0 := by
        have hneg : a (-i₀) = 0 := by
          have := hbal i₀; rw [hai₀, star_zero, hlam0, add_zero] at this; exact this.symm
        have h1 : -i₀ = i₀ := hinj (hneg.trans hai₀.symm)
        rcases fin5_eq_or i₀ with rfl | rfl | rfl | rfl | rfl
        · rfl
        all_goals exact absurd h1 (by decide)
      have ha0 : a 0 = 0 := hi₀_eq ▸ hai₀
      have hβ_eq : β = a 1 * zeta 5 + star (a 1) * zeta 5 ^ 4 +
          a 2 * zeta 5 ^ 2 + star (a 2) * zeta 5 ^ 3 := by rw [hβ_exp, ha0, hbal1, hbal2]; ring
      rw [hβ_eq] at hM hhouse
      exact final_reduction_X4_lam0 (ha_im 1).left (ha_im 1).right (ha_im 2).left (ha_im 2).right
        (fun h => by have := hinj (h.trans ha0.symm); simp at this)
        (fun h => by have := hinj (h.trans ha0.symm); simp at this)
        (fun h => by rw [hbal1] at h; have := hinj h; simp at this)
        (fun h => by rw [hbal2] at h; have := hinj h; simp at this)
        (fun h => by have := hinj h; simp at this)
        (fun h => by rw [hbal2] at h; have := hinj h; simp at this)
        hM hhouse
    · exact finalReduction_case_X4_lam_ne0 hβ hM hhouse ha_im hβ_exp hai₀ hinj hlam0 hbal
        hbal0 hbal1 hbal2 hbal3 hbal4

end Papers.arxiv_1004_0665
