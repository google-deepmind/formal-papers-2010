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

public import Papers.arxiv_1004_0665.FinalReductionField84

import Papers.arxiv_1004_0665.FinalReductionCases
import Papers.arxiv_1004_0665.FinalReductionSec83
import Papers.arxiv_1004_0665.FinalReductionBase
import Papers.arxiv_1004_0665.FinalReductionCheckA
import Papers.arxiv_1004_0665.FinalReductionCheckB
import Papers.arxiv_1004_0665.Field84
import Papers.arxiv_1004_0665.CasselsCore
import Mathlib.Data.ZMod.Units
import Mathlib.Tactic.NormNum

/-!
# Section 8 ("The final reduction") of Calegari–Morrison–Snyder

This module completes Section 8 of Calegari–Morrison–Snyder (arXiv:1004.0665v2) under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), eliminating the prime $p = 5$ from
$\mathbb{Q}(\zeta_{420})$ down to $\mathbb{Q}(\zeta_{84})$:
- **Section 8.5 (`final_reduction_X4_lam_ne0`, `final_reduction_X4_lam0`)**: Elimination of
  $X = 4, p = 5$ (both $\lambda \ne 0$ using the repaired 6-term Cassels Equation (1) identity
  and $\lambda = 0$).
- **Section 8.6 & Main Theorem (`theorem_final_reduction`)**: Every totally real cyclotomic
  integer $\beta \in \mathbb{Q}(\zeta_{420})$ with $\ho{\beta} < 76/33$ satisfies either
  $\mathscr{N}(\beta) \le 2$ or `CorrUsefulExc β`.

Note: **Corollary 7.0.10 (`corr_cor84`)** is publicly re-exported via `FinalReductionField84`.
-/

public section

open scoped BigOperators ComplexConjugate Real
open Complex Finset

namespace Papers.arxiv_1004_0665

attribute [local instance] Complex.isCyclotomicExtension_cyclotomicIntermediateField

/-! ### 1. Pure-Algebra Unit-Circle Helpers for Section 8.5 -/

private lemma isIntegral_star_local {z : ℂ} (hz : IsIntegral ℤ z) : IsIntegral ℤ (star z) :=
  hz.map (starRingEnd ℂ).toIntAlgHom

private lemma norm_one_of_isRootOfUnity {z : ℂ} (hz : IsRootOfUnity z) : ‖z‖ = 1 := by
  obtain ⟨n, hn, hpow⟩ := isRootOfUnity_iff.mp hz
  have h1 : ‖z‖ ^ n = 1 := by rw [← norm_pow, hpow, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg z) hn.ne').mp h1

private lemma eq_pm_I_of_star_neg_of_isRootOfUnity {z : ℂ} (hz : IsRootOfUnity z)
    (hst : star z = -z) : z = Complex.I ∨ z = -Complex.I := by
  have hre : z.re = 0 := by
    have := congr_arg Complex.re hst; simp at this; linarith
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
  rw [← cyclotomicRingHom_mul_apply v⁻¹ v hx, inv_mul_cancel, cHom_one_apply hx]

private lemma cHom_ne_of_ne_84 (v : (ZMod 84)ˣ) {x y : ℂ}
    (hx : x ∈ Complex.cyclotomicIntermediateField 84)
    (hy : y ∈ Complex.cyclotomicIntermediateField 84) (hne : x ≠ y) :
    Complex.cyclotomicRingHom 84 v x ≠ Complex.cyclotomicRingHom 84 v y := by
  intro heq; apply hne
  have := congr_arg (Complex.cyclotomicRingHom 84 v⁻¹) heq
  rwa [cHom_inv_cancel_84 v hx, cHom_inv_cancel_84 v hy] at this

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

/-! ### 2. Section 8.5 Part 1 (`X = 4, p = 5, λ ≠ 0`) -/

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
  obtain ⟨a, b, hα_ab⟩ := exists_two_zeta84_of_numRoots_le_two_mem_84 hαi hαm hα0 hα2
  obtain ⟨k0, l0, hγ_kl⟩ := exists_two_zeta84_of_numRoots_le_two_mem_84 hγi hγm hγ0 hγ2
  have hab_ord : ∃ a' b' : Fin 84, Nat.gcd a'.val 84 ≤ Nat.gcd b'.val 84 ∧
      α = zeta 84 ^ a'.val + zeta 84 ^ b'.val := by
    by_cases hle : Nat.gcd a.val 84 ≤ Nat.gcd b.val 84
    · exact ⟨a, b, hle, hα_ab⟩
    · exact ⟨b, a, by omega, by rw [hα_ab, add_comm]⟩
  obtain ⟨a', b', hgcd_le, hα_eq⟩ := hab_ord
  obtain ⟨v, hv⟩ := exists_unit_mul_eq_gcd_84 a'
  set d := Nat.gcd a'.val 84
  have hd_dvd : d ∣ 84 := Nat.gcd_dvd_right a'.val 84
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right _ (by norm_num)
  set j : Fin 84 := ⟨((v : ZMod 84).val * b'.val) % 84, Nat.mod_lt _ (by norm_num)⟩
  set k1 : Fin 84 := ⟨((v : ZMod 84).val * k0.val) % 84, Nat.mod_lt _ (by norm_num)⟩
  set l1 : Fin 84 := ⟨((v : ZMod 84).val * l0.val) % 84, Nat.mod_lt _ (by norm_num)⟩
  have hdj : d ≤ Nat.gcd j.val 84 := by
    change d ≤ Nat.gcd (((v : ZMod 84).val * b'.val) % 84) 84
    rw [gcd_mul_unit_84 v b'.val]; exact hgcd_le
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
    rw [← hβ'_eq, cHom_preserves_normTrace _ hβi.tower_top.isAlgebraic]; exact hM
  have hho' : house (α' + (α' - star α') * zeta 5 +
      (star γ' + (α' - star α')) * zeta 5 ^ 2 + γ' * zeta 5 ^ 3) < 76 / 33 := by
    rw [← hβ'_eq, cHom_preserves_house _ hβi.tower_top.isAlgebraic]; exact hho
  have hαs := star_mem_cyclotomicIntermediateField hαm
  have hγs := star_mem_cyclotomicIntermediateField hγm
  have hlam_m := sub_mem hαm hαs
  have hθ_m := add_mem hγs hlam_m
  have hα'0 : α' ≠ 0 := by
    have h := cHom_ne_of_ne_84 v hαm (zero_mem _) hα0; rwa [map_zero] at h
  have hγ'0 : γ' ≠ 0 := by
    have h := cHom_ne_of_ne_84 v hγm (zero_mem _) hγ0; rwa [map_zero] at h
  have hlam'0 : α' - star α' ≠ 0 := by
    have h := cHom_ne_of_ne_84 v hlam_m (zero_mem _) hlam0
    rwa [map_sub, map_zero, ← cyclotomicRingHom_comm_star v hαm] at h
  have hθ'0 : star γ' + (α' - star α') ≠ 0 := by
    have h := cHom_ne_of_ne_84 v hθ_m (zero_mem _) hθ0
    rwa [map_add, map_sub, map_zero, ← cyclotomicRingHom_comm_star v hαm,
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
    rw [← hβ'_eq, cHom_preserves_normTrace _ hβi.tower_top.isAlgebraic]; exact hM
  have hho' : house (α' + (α' - star α') * zeta 5 +
      (star γ' + (α' - star α')) * zeta 5 ^ 2 + γ' * zeta 5 ^ 3) < 76 / 33 := by
    rw [← hβ'_eq, cHom_preserves_house _ hβi.tower_top.isAlgebraic]; exact hho
  have hαs := star_mem_cyclotomicIntermediateField hαm
  have hγs := star_mem_cyclotomicIntermediateField hγm
  have hlam_m := sub_mem hαm hαs
  have hθ_m := add_mem hγs hlam_m
  have hα'0 : α' ≠ 0 := by
    have h := cHom_ne_of_ne_84 v hαm (zero_mem _) hα0; rwa [map_zero] at h
  have hlam'0 : α' - star α' ≠ 0 := by
    have h := cHom_ne_of_ne_84 v hlam_m (zero_mem _) hlam0
    rwa [map_sub, map_zero, ← cyclotomicRingHom_comm_star v hαm] at h
  have hθ'0 : star γ' + (α' - star α') ≠ 0 := by
    have h := cHom_ne_of_ne_84 v hθ_m (zero_mem _) hθ0
    rwa [map_add, map_sub, map_zero, ← cyclotomicRingHom_comm_star v hαm,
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

/-- Galois symmetry `σ₃` (`ζ_5 ↦ ζ_5^3`, fixing `ℚ(ζ_84)`) for Section 8.5 (`X = 4, λ ≠ 0`):
maps `(α, γ, α - γ, θ)` to `(α - γ, -star θ, star α, -γ)`. -/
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
    cHom420_crt_apply_84 k3 1 hθ_m, cHom420_crt_apply_84 k3 1 hγm, cHom_one_apply hαm,
    cHom_one_apply hlam_m, cHom_one_apply hθ_m, cHom_one_apply hγm,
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

/-- **Section 8.5 (`X = 4, p = 5, λ ≠ 0`)**: there are no algebraic integers
$\alpha, \gamma \in \mathbb{Q}(\zeta_{84})$ with all 5 coefficients
$(\alpha, \alpha - \bar\alpha, \bar\gamma + \alpha - \bar\alpha, \gamma, 0)$ pairwise distinct
such that $\beta = \alpha + (\alpha - \bar\alpha)\zeta_5 + (\bar\gamma + \alpha - \bar\alpha)
\zeta_5^2 + \gamma \zeta_5^3$ has $\mathscr{M}(\beta) < 23/6$ and $\ho{\beta} < 76/33$. -/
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
  set β := α + lam * zeta 5 + θ * zeta 5 ^ 2 + γ * zeta 5 ^ 3
  have hcas := cassels_85_lam_ne_zero hαi hαm hγi hγm
  have hαci : IsCyclotomicInt α := isCyclotomicInt_iff.mpr ⟨hαi, 84, by norm_num, hαm⟩
  have hγci : IsCyclotomicInt γ := isCyclotomicInt_iff.mpr ⟨hγi, 84, by norm_num, hγm⟩
  have hαγ_i : IsIntegral ℤ (α - γ) := hαi.sub hγi
  have hαγ_m : α - γ ∈ Complex.cyclotomicIntermediateField 84 := sub_mem hαm hγm
  have hαγ_ci : IsCyclotomicInt (α - γ) := isCyclotomicInt_iff.mpr ⟨hαγ_i, 84, by norm_num, hαγ_m⟩
  have hlam_i : IsIntegral ℤ lam := hαi.sub (isIntegral_star_local hαi)
  have hlam_m : lam ∈ Complex.cyclotomicIntermediateField 84 :=
    sub_mem hαm (star_mem_cyclotomicIntermediateField hαm)
  have hlam_ci : IsCyclotomicInt lam := isCyclotomicInt_iff.mpr ⟨hlam_i, 84, by norm_num, hlam_m⟩
  have hθ_i : IsIntegral ℤ θ := (isIntegral_star_local hγi).add hlam_i
  have hθ_m : θ ∈ Complex.cyclotomicIntermediateField 84 :=
    add_mem (star_mem_cyclotomicIntermediateField hγm) hlam_m
  have hθ_ci : IsCyclotomicInt θ := isCyclotomicInt_iff.mpr ⟨hθ_i, 84, by norm_num, hθ_m⟩
  have hθγ_i : IsIntegral ℤ (θ - γ) := hθ_i.sub hγi
  have hθγ_m : θ - γ ∈ Complex.cyclotomicIntermediateField 84 := sub_mem hθ_m hγm
  have hθγ_ci : IsCyclotomicInt (θ - γ) := isCyclotomicInt_iff.mpr ⟨hθγ_i, 84, by norm_num, hθγ_m⟩
  have hβi : IsIntegral ℤ β :=
    ((hαi.add (hlam_i.mul (isRootOfUnity_zeta (N := 5) (by norm_num)).isIntegral)).add
      (hθ_i.mul (isRootOfUnity_zeta_pow 5 (by norm_num) 2).isIntegral)).add
      (hγi.mul (isRootOfUnity_zeta_pow 5 (by norm_num) 3).isIntegral)
  -- σ₃ transfer: reduces any conclusion on (α', γ') = (α - γ, -star θ)
  have hσ3 : ∀ (P : Prop),
      (let α' := α - γ; let γ' := -star θ
       IsIntegral ℤ α' → α' ∈ Complex.cyclotomicIntermediateField 84 →
       IsIntegral ℤ γ' → γ' ∈ Complex.cyclotomicIntermediateField 84 →
       α' ≠ 0 → γ' ≠ 0 → α' - star α' ≠ 0 → star γ' + (α' - star α') ≠ 0 →
       α' ≠ γ' → star γ' + (α' - star α') ≠ γ' → α' - star α' ≠ γ' →
       normTrace (α' + (α' - star α') * zeta 5 +
         (star γ' + (α' - star α')) * zeta 5 ^ 2 + γ' * zeta 5 ^ 3) < 23 / 6 →
       house (α' + (α' - star α') * zeta 5 +
         (star γ' + (α' - star α')) * zeta 5 ^ 2 + γ' * zeta 5 ^ 3) < 76 / 33 → P) → P := by
    intro P hP
    set α' := α - γ
    set γ' := -star θ
    have hlam' : α' - star α' = θ - γ := by dsimp only [α', θ, lam]; rw [star_sub]; ring
    have hθ' : star γ' + (α' - star α') = -γ := by
      dsimp only [γ']; rw [hlam', star_neg, star_star]; ring
    have hγ'_sub : γ' = lam - γ := by
      dsimp only [γ', θ, lam]; rw [star_add, star_sub, star_star, star_star]; ring
    have hα'γ' : α' - γ' = star α := by
      dsimp only [α']; rw [hγ'_sub]; dsimp only [lam]; ring
    have hθ'γ' : (star γ' + (α' - star α')) - γ' = -lam := by
      rw [hθ', hγ'_sub]; ring
    have heq := sigma3_X4_lam_ne0 hαm hγm
    refine hP hαγ_i hαγ_m (isIntegral_star_local hθ_i).neg
      (neg_mem (star_mem_cyclotomicIntermediateField hθ_m))
      (sub_ne_zero.mpr hαγ)
      (by intro h0; apply hθ0; have := congr_arg star (neg_eq_zero.mp h0); simpa using this)
      (by rw [hlam']; exact sub_ne_zero.mpr hθγ)
      (by rw [hθ']; exact neg_ne_zero.mpr hγ0)
      (by rw [← sub_ne_zero, hα'γ']; intro h0; apply hα0; simpa using congr_arg star h0)
      (by rw [← sub_ne_zero, hθ'γ']; exact neg_ne_zero.mpr hlam0)
      (by rw [hlam', hγ'_sub]; intro h0; apply hlamθ; dsimp only [θ, lam]; linear_combination -h0)
      ?_ ?_
    · rw [← heq, cHom_preserves_normTrace _ hβi.tower_top.isAlgebraic]; exact hM
    · rw [← heq, cHom_preserves_house _ hβi.tower_top.isAlgebraic]; exact hho
  -- Quick kills via bigcomp1 (directly or via σ₃) and case5b (directly or via σ₃)
  by_cases hbc1 : numRoots α ≤ 2 ∧ numRoots γ ≤ 2
  · exact kill_bigcomp1 hαi hαm hγi hγm hα0 hγ0 hlam0 hθ0 hαγ hθγ hlamγ hbc1.1 hbc1.2 hM hho
  by_cases hbc1' : numRoots (α - γ) ≤ 2 ∧ numRoots θ ≤ 2
  · exact hσ3 False (fun h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 =>
      kill_bigcomp1 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 hbc1'.1
        (by rw [numRoots_neg hθ_ci.star_conj, numRoots_star hθ_ci]; exact hbc1'.2) h12 h13)
  by_cases hc5b : numRoots γ = 1 ∧ numRoots (α - γ) ≤ 2
  · exact kill_case5b hαi hαm hγi hγm hα0 hlam0 hθ0 hαγ hθγ hlamγ hc5b.1 hc5b.2 hM hho
  by_cases hc5b' : numRoots θ = 1 ∧ numRoots α ≤ 2
  · exact hσ3 False (fun h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 =>
      kill_case5b h1 h2 h3 h4 h5 h7 h8 h9 h10 h11
        (by rw [numRoots_neg hθ_ci.star_conj, numRoots_star hθ_ci]; exact hc5b'.1)
        (by
          have heq : (α - γ) - -star θ = star α := by
            dsimp only [θ, lam]; rw [star_add, star_sub, star_star, star_star]; ring
          rw [heq, numRoots_star hαci]; exact hc5b'.2)
        h12 h13)
  -- Helper lower bounds on M from numRoots
  have hlb : ∀ (x : ℂ), IsIntegral ℤ x → x ∈ Complex.cyclotomicIntermediateField 84 → x ≠ 0 →
      (1 : ℝ) ≤ normTrace x ∧
      (2 ≤ numRoots x → (5 / 3 : ℝ) ≤ normTrace x) ∧
      (3 ≤ numRoots x → (2 : ℝ) ≤ normTrace x) := fun x hxi hxm hx0 =>
    ⟨one_le_normTrace_of_ne_zero hxi hx0,
     five_thirds_le_normTrace_of_two_le_numRoots_84 hxi hxm,
     two_le_normTrace_of_three_le_numRoots_84 hxi hxm⟩
  have hMα := hlb α hαi hαm hα0
  have hMγ := hlb γ hγi hγm hγ0
  have hMαγ := hlb (α - γ) hαγ_i hαγ_m (sub_ne_zero.mpr hαγ)
  have hMθ := hlb θ hθ_i hθ_m hθ0
  have hMlam := hlb lam hlam_i hlam_m hlam0
  have hMθγ := hlb (θ - γ) hθγ_i hθγ_m (sub_ne_zero.mpr hθγ)
  -- Check {α, α - γ} both ≤ 1: implies numRoots γ ≤ 2 and numRoots α ≤ 2, already killed by hbc1!
  have hnot_α_αγ : ¬ (numRoots α = 1 ∧ numRoots (α - γ) = 1) := by
    rintro ⟨h1, h2⟩
    apply hbc1
    refine ⟨by omega, ?_⟩
    have hγ_eq : γ = α + -(α - γ) := by ring
    rw [hγ_eq]
    have hadd := numRoots_add_le hαci hαγ_ci.neg
    rw [numRoots_neg hαγ_ci] at hadd; omega
  -- Check {γ, θ} both = 1 and both α, α - γ ≥ 3:
  have hkill_γθ : numRoots γ = 1 → numRoots θ = 1 →
      3 ≤ numRoots α → 3 ≤ numRoots (α - γ) → False := by
    intro hγ1 hθ1 hα3 hαγ3
    have hα2' := hMα.2.2 hα3
    have hαγ2' := hMαγ.2.2 hαγ3
    -- 2 M(α) + 2 M(γ) + 2 M(α-γ) + 2 M(θ) ≥ 12, so M(lam) + M(θ - γ) < 10/3
    have hsmall : normTrace lam < 5 / 3 ∨ normTrace (θ - γ) < 5 / 3 := by
      by_contra hboth; push Not at hboth; linarith
    have hγn : ‖γ‖ = 1 := norm_one_of_isRootOfUnity ((numRoots_eq_one_iff hγci).mp hγ1)
    have hθn : ‖θ‖ = 1 := norm_one_of_isRootOfUnity ((numRoots_eq_one_iff hθ_ci).mp hθ1)
    rcases hsmall with hlt | hlt
    · -- lam = ±I ⇒ θ - star γ = ±I with ‖θ‖ = ‖star γ‖ = 1 ⇒ θ = γ, contradicting hθγ!
      have hlam1 : numRoots lam = 1 := by
        have hpos := numRoots_pos_of_ne_zero hlam_ci hlam0
        by_contra hne1; have hge2 : 2 ≤ numRoots lam := by omega
        linarith [hMlam.2.1 hge2]
      have hpm := eq_pm_I_of_star_neg_of_isRootOfUnity ((numRoots_eq_one_iff hlam_ci).mp hlam1)
        (by dsimp only [lam]; rw [star_sub, star_star]; ring)
      have hsub : θ - star γ = Complex.I ∨ θ - star γ = -Complex.I := by
        have : θ - star γ = lam := by dsimp only [θ]; ring
        rwa [this]
      have heq := eq_star_of_norm_one_sub_eq_pm_I hθn (by rw [norm_star, hγn]) hsub
      rw [star_star] at heq; exact hθγ heq
    · -- θ - γ = ±I with ‖θ‖ = ‖γ‖ = 1 ⇒ θ = star γ ⇒ lam = 0, contradicting hlam0!
      have hθγ1 : numRoots (θ - γ) = 1 := by
        have hpos := numRoots_pos_of_ne_zero hθγ_ci (sub_ne_zero.mpr hθγ)
        by_contra hne1; have hge2 : 2 ≤ numRoots (θ - γ) := by omega
        linarith [hMθγ.2.1 hge2]
      have hpm := eq_pm_I_of_star_neg_of_isRootOfUnity ((numRoots_eq_one_iff hθγ_ci).mp hθγ1)
        (by dsimp only [θ, lam]; rw [star_sub, star_add, star_sub, star_star, star_star]; ring)
      have heq := eq_star_of_norm_one_sub_eq_pm_I hθn hγn hpm
      apply hlam0; dsimp only [θ] at heq; linear_combination heq
  -- Now dispatch on the numRoots of (α, γ, α - γ, θ) ∈ {1, 2, ≥3}
  have hpos_α : 1 ≤ numRoots α := numRoots_pos_of_ne_zero hαci hα0
  have hpos_γ : 1 ≤ numRoots γ := numRoots_pos_of_ne_zero hγci hγ0
  have hpos_αγ : 1 ≤ numRoots (α - γ) := numRoots_pos_of_ne_zero hαγ_ci (sub_ne_zero.mpr hαγ)
  have hpos_θ : 1 ≤ numRoots θ := numRoots_pos_of_ne_zero hθ_ci hθ0
  have hpos_lam : 1 ≤ numRoots lam := numRoots_pos_of_ne_zero hlam_ci hlam0
  have hpos_θγ : 1 ≤ numRoots (θ - γ) := numRoots_pos_of_ne_zero hθγ_ci (sub_ne_zero.mpr hθγ)
  -- At least one of {α, γ, α - γ, θ} must have numRoots = 1 (else 2*(4*5/3) + 1 + 1 = 46/3)
  have hex1 : numRoots α = 1 ∨ numRoots γ = 1 ∨ numRoots (α - γ) = 1 ∨ numRoots θ = 1 := by
    by_contra hnone; push Not at hnone
    have h1 := hMα.2.1 (by omega)
    have h2 := hMγ.2.1 (by omega)
    have h3 := hMαγ.2.1 (by omega)
    have h4 := hMθ.2.1 (by omega)
    linarith [hMlam.1, hMθγ.1]
  rcases hex1 with hα1 | hγ1 | hαγ1 | hθ1
  · -- numRoots α = 1: then numRoots γ ≥ 3 (else hbc1), numRoots θ ≥ 2 (else hc5b'),
    -- numRoots (α - γ) ≥ 2 (else hnot_α_αγ).
    have hγ3 : 3 ≤ numRoots γ := by
      by_contra h; push Not at h; exact hbc1 ⟨by omega, by omega⟩
    have hαγ2 : 2 ≤ numRoots (α - γ) := by
      by_contra h; push Not at h; exact hnot_α_αγ ⟨hα1, by omega⟩
    have hθ2 : 2 ≤ numRoots θ := by
      by_contra h; push Not at h; exact hc5b' ⟨by omega, by omega⟩
    -- If numRoots (α - γ) ≥ 3 or numRoots θ ≥ 3: 2(1 + 2 + 2 + 5/3) + 1 + 1 = 46/3, impossible!
    have hαγ_le2 : numRoots (α - γ) ≤ 2 := by
      by_contra h; push Not at h
      linarith [hMα.1, hMγ.2.2 hγ3, hMαγ.2.2 h, hMθ.2.1 hθ2, hMlam.1, hMθγ.1]
    have hθ_le2 : numRoots θ ≤ 2 := by
      by_contra h; push Not at h
      linarith [hMα.1, hMγ.2.2 hγ3, hMαγ.2.1 hαγ2, hMθ.2.2 h, hMlam.1, hMθγ.1]
    exact hbc1' ⟨hαγ_le2, hθ_le2⟩
  · -- numRoots γ = 1: then numRoots α ≥ 3 (else hbc1), numRoots (α - γ) ≥ 3 (else hc5b)
    have hα3 : 3 ≤ numRoots α := by
      by_contra h; push Not at h; exact hbc1 ⟨by omega, by omega⟩
    have hαγ3 : 3 ≤ numRoots (α - γ) := by
      by_contra h; push Not at h; exact hc5b ⟨hγ1, by omega⟩
    by_cases hθ1' : numRoots θ = 1
    · exact hkill_γθ hγ1 hθ1' hα3 hαγ3
    · have hθ2 : 2 ≤ numRoots θ := by omega
      linarith [hMα.2.2 hα3, hMγ.1, hMαγ.2.2 hαγ3, hMθ.2.1 hθ2, hMlam.1, hMθγ.1]
  · -- numRoots (α - γ) = 1: then numRoots θ ≥ 3 (else hbc1'), numRoots γ ≥ 2 (else hc5b),
    -- numRoots α ≥ 2 (else hnot_α_αγ).
    have hθ3 : 3 ≤ numRoots θ := by
      by_contra h; push Not at h; exact hbc1' ⟨by omega, by omega⟩
    have hγ2 : 2 ≤ numRoots γ := by
      by_contra h; push Not at h; exact hc5b ⟨by omega, by omega⟩
    have hα2 : 2 ≤ numRoots α := by
      by_contra h; push Not at h; exact hnot_α_αγ ⟨by omega, hαγ1⟩
    by_cases hα3 : 3 ≤ numRoots α
    · -- numRoots α ≥ 3 and numRoots θ ≥ 3 gives 2(2 + 5/3 + 1 + 2) + 1 + 1 = 46/3, impossible!
      linarith [hMα.2.2 hα3, hMγ.2.1 hγ2, hMαγ.1, hMθ.2.2 hθ3, hMlam.1, hMθγ.1]
    · by_cases hγ3 : 3 ≤ numRoots γ
      · linarith [hMα.2.1 hα2, hMγ.2.2 hγ3, hMαγ.1, hMθ.2.2 hθ3, hMlam.1, hMθγ.1]
      · exact hbc1 ⟨by omega, by omega⟩
  · -- numRoots θ = 1: then numRoots (α - γ) ≥ 3 (else hbc1'), numRoots α ≥ 3 (else hc5b')
    have hαγ3 : 3 ≤ numRoots (α - γ) := by
      by_contra h; push Not at h; exact hbc1' ⟨by omega, by omega⟩
    have hα3 : 3 ≤ numRoots α := by
      by_contra h; push Not at h; exact hc5b' ⟨hθ1, by omega⟩
    by_cases hγ1' : numRoots γ = 1
    · exact hkill_γθ hγ1' hθ1 hα3 hαγ3
    · have hγ2 : 2 ≤ numRoots γ := by omega
      linarith [hMα.2.2 hα3, hMγ.2.1 hγ2, hMαγ.2.2 hαγ3, hMθ.1, hMlam.1, hMθγ.1]

/-! ### 3. Section 8.5 Part 2 (`X = 4, p = 5, λ = 0`) -/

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
  obtain ⟨a, b, hα_ab⟩ := exists_two_zeta84_of_numRoots_le_two_mem_84 hαi hαm hα0 hα2
  obtain ⟨k0, l0, hγ_kl⟩ := exists_two_zeta84_of_numRoots_le_two_mem_84 hγi hγm hγ0 hγ2
  have hab_ord : ∃ a' b' : Fin 84, Nat.gcd a'.val 84 ≤ Nat.gcd b'.val 84 ∧
      α = zeta 84 ^ a'.val + zeta 84 ^ b'.val := by
    by_cases hle : Nat.gcd a.val 84 ≤ Nat.gcd b.val 84
    · exact ⟨a, b, hle, hα_ab⟩
    · exact ⟨b, a, by omega, by rw [hα_ab, add_comm]⟩
  obtain ⟨a', b', hgcd_le, hα_eq⟩ := hab_ord
  obtain ⟨v, hv⟩ := exists_unit_mul_eq_gcd_84 a'
  set d := Nat.gcd a'.val 84
  have hd_dvd : d ∣ 84 := Nat.gcd_dvd_right a'.val 84
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right _ (by norm_num)
  set j : Fin 84 := ⟨((v : ZMod 84).val * b'.val) % 84, Nat.mod_lt _ (by norm_num)⟩
  set k1 : Fin 84 := ⟨((v : ZMod 84).val * k0.val) % 84, Nat.mod_lt _ (by norm_num)⟩
  set l1 : Fin 84 := ⟨((v : ZMod 84).val * l0.val) % 84, Nat.mod_lt _ (by norm_num)⟩
  have hdj : d ≤ Nat.gcd j.val 84 := by
    change d ≤ Nat.gcd (((v : ZMod 84).val * b'.val) % 84) 84
    rw [gcd_mul_unit_84 v b'.val]; exact hgcd_le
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
    rw [← hβ'_eq, cHom_preserves_normTrace _ hβi.tower_top.isAlgebraic]; exact hM
  have hho' : house (α' * zeta 5 + star α' * zeta 5 ^ 4 + γ' * zeta 5 ^ 2 +
      star γ' * zeta 5 ^ 3) < 76 / 33 := by
    rw [← hβ'_eq, cHom_preserves_house _ hβi.tower_top.isAlgebraic]; exact hho
  have hsym' : 2 * normTrace α' + normTrace (α' - star α') ≤
      2 * normTrace γ' + normTrace (γ' - star γ') := by
    have h1 : normTrace α' = normTrace α := cHom_preserves_normTrace v hαi.tower_top.isAlgebraic
    have h2 : normTrace γ' = normTrace γ := cHom_preserves_normTrace v hγi.tower_top.isAlgebraic
    have h3 : normTrace (α' - star α') = normTrace (α - star α) := by
      have : α' - star α' = Complex.cyclotomicRingHom 84 v (α - star α) := by
        dsimp only [α']; rw [map_sub, cyclotomicRingHom_comm_star v hαm]
      rw [this]
      exact cHom_preserves_normTrace v (hαi.sub (isIntegral_star_local hαi)).tower_top.isAlgebraic
    have h4 : normTrace (γ' - star γ') = normTrace (γ - star γ) := by
      have : γ' - star γ' = Complex.cyclotomicRingHom 84 v (γ - star γ) := by
        dsimp only [γ']; rw [map_sub, cyclotomicRingHom_comm_star v hγm]
      rw [this]
      exact cHom_preserves_normTrace v (hγi.sub (isIntegral_star_local hγi)).tower_top.isAlgebraic
    linarith
  have hα'0 : α' ≠ 0 := by
    have h := cHom_ne_of_ne_84 v hαm (zero_mem _) hα0; rwa [map_zero] at h
  have hγ'0 : γ' ≠ 0 := by
    have h := cHom_ne_of_ne_84 v hγm (zero_mem _) hγ0; rwa [map_zero] at h
  have hα's : α' ≠ star α' := by
    have h := cHom_ne_of_ne_84 v hαm (star_mem_cyclotomicIntermediateField hαm) hαs
    rwa [← cyclotomicRingHom_comm_star v hαm] at h
  have hγ's : γ' ≠ star γ' := by
    have h := cHom_ne_of_ne_84 v hγm (star_mem_cyclotomicIntermediateField hγm) hγs
    rwa [← cyclotomicRingHom_comm_star v hγm] at h
  have hα'γ' : α' ≠ γ' := cHom_ne_of_ne_84 v hαm hγm hαγ
  have hα'γ's : α' ≠ star γ' := by
    have h := cHom_ne_of_ne_84 v hαm (star_mem_cyclotomicIntermediateField hγm) hαγs
    rwa [← cyclotomicRingHom_comm_star v hγm] at h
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
    rw [← hβ'_eq, cHom_preserves_normTrace _ hβi.tower_top.isAlgebraic]; exact hM
  have hho' : house (α' * zeta 5 + star α' * zeta 5 ^ 4 + γ' * zeta 5 ^ 2 +
      star γ' * zeta 5 ^ 3) < 76 / 33 := by
    rw [← hβ'_eq, cHom_preserves_house _ hβi.tower_top.isAlgebraic]; exact hho
  have hα'0 : α' ≠ 0 := by
    have h := cHom_ne_of_ne_84 v hαm (zero_mem _) hα0; rwa [map_zero] at h
  have hα's : α' ≠ star α' := by
    have h := cHom_ne_of_ne_84 v hαm (star_mem_cyclotomicIntermediateField hαm) hαs
    rwa [← cyclotomicRingHom_comm_star v hαm] at h
  have hγ's : γ' ≠ star γ' := by
    have h := cHom_ne_of_ne_84 v hγm (star_mem_cyclotomicIntermediateField hγm) hγs
    rwa [← cyclotomicRingHom_comm_star v hγm] at h
  have hα'γ' : α' ≠ γ' := cHom_ne_of_ne_84 v hαm hγm hαγ
  have hα'γ's : α' ≠ star γ' := by
    have h := cHom_ne_of_ne_84 v hαm (star_mem_cyclotomicIntermediateField hγm) hαγs
    rwa [← cyclotomicRingHom_comm_star v hγm] at h
  by_cases hjk : j1.val ≤ k1.val
  · have hgt := case85_lam0_A_house_gt flip d j1 k1 hd_dvd hd_pos hjk
      (hγ'_eq ▸ hγ's) (hα'_eq ▸ hα'0) (hα'_eq ▸ hα's)
      (hα'_eq ▸ hγ'_eq ▸ hα'γ') (hα'_eq ▸ hγ'_eq ▸ hα'γ's) (hα'_eq ▸ hγ'_eq ▸ hM')
    rw [← hα'_eq, ← hγ'_eq] at hgt; linarith
  · have hkj : k1.val ≤ j1.val := by omega
    have hα'_eq2 : α' = (if flip then star (zeta 84 ^ (d % 84)) else zeta 84 ^ (d % 84)) +
        zeta 84 ^ k1.val + zeta 84 ^ j1.val := by rw [hα'_eq]; ring
    have hgt := case85_lam0_A_house_gt flip d k1 j1 hd_dvd hd_pos hkj
      (hγ'_eq ▸ hγ's) (hα'_eq2 ▸ hα'0) (hα'_eq2 ▸ hα's)
      (hα'_eq2 ▸ hγ'_eq ▸ hα'γ') (hα'_eq2 ▸ hγ'_eq ▸ hα'γ's) (hα'_eq2 ▸ hγ'_eq ▸ hM')
    rw [← hα'_eq2, ← hγ'_eq] at hgt; linarith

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
  obtain ⟨a, b, hγ_ab⟩ := exists_two_zeta84_of_numRoots_le_two_mem_84 hγi hγm hγ0 hγ2
  have hab_ord : ∃ a' b' : Fin 84, Nat.gcd a'.val 84 ≤ Nat.gcd b'.val 84 ∧
      γ = zeta 84 ^ a'.val + zeta 84 ^ b'.val := by
    by_cases hle : Nat.gcd a.val 84 ≤ Nat.gcd b.val 84
    · exact ⟨a, b, hle, hγ_ab⟩
    · exact ⟨b, a, by omega, by rw [hγ_ab, add_comm]⟩
  obtain ⟨a', b', hgcd_le, hγ_eq⟩ := hab_ord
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
    change d ≤ Nat.gcd (((v : ZMod 84).val * b'.val) % 84) 84
    rw [gcd_mul_unit_84 v b'.val]; exact hgcd_le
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
    rw [← hβ'_eq, cHom_preserves_normTrace _ hβi.tower_top.isAlgebraic]; exact hM
  have hho' : house (α' * zeta 5 + star α' * zeta 5 ^ 4 + γ' * zeta 5 ^ 2 +
      star γ' * zeta 5 ^ 3) < 76 / 33 := by
    rw [← hβ'_eq, cHom_preserves_house _ hβi.tower_top.isAlgebraic]; exact hho
  have hα'0 : α' ≠ 0 := by
    have h := cHom_ne_of_ne_84 v hαm (zero_mem _) hα0; rwa [map_zero] at h
  have hγ'0 : γ' ≠ 0 := by
    have h := cHom_ne_of_ne_84 v hγm (zero_mem _) hγ0; rwa [map_zero] at h
  have hα's : α' ≠ star α' := by
    have h := cHom_ne_of_ne_84 v hαm (star_mem_cyclotomicIntermediateField hαm) hαs
    rwa [← cyclotomicRingHom_comm_star v hαm] at h
  have hγ's : γ' ≠ star γ' := by
    have h := cHom_ne_of_ne_84 v hγm (star_mem_cyclotomicIntermediateField hγm) hγs
    rwa [← cyclotomicRingHom_comm_star v hγm] at h
  have hα'γ' : α' ≠ γ' := cHom_ne_of_ne_84 v hαm hγm hαγ
  have hα'γ's : α' ≠ star γ' := by
    have h := cHom_ne_of_ne_84 v hαm (star_mem_cyclotomicIntermediateField hγm) hαγs
    rwa [← cyclotomicRingHom_comm_star v hγm] at h
  have hgt := case85_lam0_B_house_gt flip d j1 k1 hd_dvd hd_pos hdj
    (hγ'_eq ▸ hγ'0) (hγ'_eq ▸ hγ's) (hα'_eq ▸ hα'0) (hα'_eq ▸ hα's)
    (hα'_eq ▸ hγ'_eq ▸ hα'γ') (hα'_eq ▸ hγ'_eq ▸ hα'γ's) (hα'_eq ▸ hγ'_eq ▸ hM')
  rw [← hα'_eq, ← hγ'_eq] at hgt; linarith

/-- **Section 8.5 (`X = 4, p = 5, λ = 0`)**: there are no algebraic integers
$\alpha, \gamma \in \mathbb{Q}(\zeta_{84})$ with $\{0, \alpha, \bar\alpha, \gamma, \bar\gamma\}$
pairwise distinct such that $\beta = \alpha \zeta_5 + \bar\alpha \zeta_5^4 + \gamma \zeta_5^2 +
\bar\gamma \zeta_5^3$ has $\mathscr{M}(\beta) < 23/6$ and $\ho{\beta} < 76/33$. -/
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
  -- σ₂ swaps (α, γ) ↦ (star γ, α) via ζ_5 ↦ ζ_5^2
  have hswap_β :
      let k2 : (ZMod 5)ˣ := ZMod.unitOfCoprime 2 (by norm_num)
      Complex.cyclotomicRingHom 420 (crtUnit420 k2 1) β =
        star γ * zeta 5 + star (star γ) * zeta 5 ^ 4 + α * zeta 5 ^ 2 + star α * zeta 5 ^ 3 := by
    intro k2
    have hk2 : (k2 : ZMod 5).val = 2 := by
      rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast]
    have hαs_m := star_mem_cyclotomicIntermediateField hαm
    have hγs_m := star_mem_cyclotomicIntermediateField hγm
    dsimp only [β]
    simp only [map_add, map_mul, cHom420_crt_apply_84 k2 1 hαm, cHom420_crt_apply_84 k2 1 hγm,
      cHom420_crt_apply_84 k2 1 hαs_m, cHom420_crt_apply_84 k2 1 hγs_m,
      cHom_one_apply hαm, cHom_one_apply hγm, cHom_one_apply hαs_m, cHom_one_apply hγs_m,
      cHom420_crt_zeta5, cHom420_crt_zeta5_pow, hk2, star_star]
    have h8 : zeta 5 ^ (2 * 4) = zeta 5 ^ 3 := by rw [zeta_pow_mod 5 8]
    have h6 : zeta 5 ^ (2 * 3) = zeta 5 := by rw [zeta_pow_mod 5 6]; simp
    rw [h8, h6]; ring
  -- Helper for α having numRoots ≥ 3
  have hge3 : ∀ {x y : ℂ}, IsIntegral ℤ x → x ∈ Complex.cyclotomicIntermediateField 84 →
      IsIntegral ℤ y → y ∈ Complex.cyclotomicIntermediateField 84 →
      x ≠ 0 → y ≠ 0 → x ≠ star x → y ≠ star y → x ≠ y → x ≠ star y →
      3 ≤ numRoots x →
      normTrace (x * zeta 5 + star x * zeta 5 ^ 4 + y * zeta 5 ^ 2 + star y * zeta 5 ^ 3) < 23 / 6 →
      house (x * zeta 5 + star x * zeta 5 ^ 4 + y * zeta 5 ^ 2 + star y * zeta 5 ^ 3) < 76 / 33 →
      False := by
    intro x y hxi hxm hyi hym hx0 hy0 hxs hys hxy hxys hx3 hMxy hhoxy
    have hcas := cassels_85_lam_zero hxi hxm hyi hym
    have hMx : (2 : ℝ) ≤ normTrace x := two_le_normTrace_of_three_le_numRoots_84 hxi hxm hx3
    have hMxs : 1 ≤ normTrace (x - star x) :=
      one_le_normTrace_of_ne_zero (hxi.sub (isIntegral_star_local hxi)) (sub_ne_zero.mpr hxs)
    have hMys : 1 ≤ normTrace (y - star y) :=
      one_le_normTrace_of_ne_zero (hyi.sub (isIntegral_star_local hyi)) (sub_ne_zero.mpr hys)
    have hMxy_1 : 1 ≤ normTrace (x - y) :=
      one_le_normTrace_of_ne_zero (hxi.sub hyi) (sub_ne_zero.mpr hxy)
    have hMxys_1 : 1 ≤ normTrace (x - star y) :=
      one_le_normTrace_of_ne_zero (hxi.sub (isIntegral_star_local hyi)) (sub_ne_zero.mpr hxys)
    have hyci : IsCyclotomicInt y := isCyclotomicInt_iff.mpr ⟨hyi, 84, by norm_num, hym⟩
    have hy_pos : 1 ≤ numRoots y := numRoots_pos_of_ne_zero hyci hy0
    by_cases hy3 : 3 ≤ numRoots y
    · -- Both numRoots x ≥ 3 and numRoots y ≥ 3: pure algebra contradiction!
      have hMy := two_le_normTrace_of_three_le_numRoots_84 hyi hym hy3
      have hxy_ci : IsCyclotomicInt (x - y) :=
        isCyclotomicInt_iff.mpr ⟨hxi.sub hyi, 84, by norm_num, sub_mem hxm hym⟩
      have hxys_ci : IsCyclotomicInt (x - star y) :=
        isCyclotomicInt_iff.mpr ⟨hxi.sub (isIntegral_star_local hyi), 84, by norm_num,
          sub_mem hxm (star_mem_cyclotomicIntermediateField hym)⟩
      have hxy1 : numRoots (x - y) = 1 := by
        have hpos := numRoots_pos_of_ne_zero hxy_ci (sub_ne_zero.mpr hxy)
        by_contra hne1; have hge2 : 2 ≤ numRoots (x - y) := by omega
        have hge := five_thirds_le_normTrace_of_two_le_numRoots_84
          (hxi.sub hyi) (sub_mem hxm hym) hge2
        linarith
      have hxys1 : numRoots (x - star y) = 1 := by
        have hpos := numRoots_pos_of_ne_zero hxys_ci (sub_ne_zero.mpr hxys)
        by_contra hne1; have hge2 : 2 ≤ numRoots (x - star y) := by omega
        linarith [five_thirds_le_normTrace_of_two_le_numRoots_84
          (hxi.sub (isIntegral_star_local hyi))
          (sub_mem hxm (star_mem_cyclotomicIntermediateField hym)) hge2]
      have hun : ‖x - y‖ = 1 := norm_one_of_isRootOfUnity ((numRoots_eq_one_iff hxy_ci).mp hxy1)
      have hvn : ‖x - star y‖ = 1 :=
        norm_one_of_isRootOfUnity ((numRoots_eq_one_iff hxys_ci).mp hxys1)
      have hsmall : normTrace (x - star x) < 5 / 3 ∨ normTrace (y - star y) < 5 / 3 := by
        by_contra hboth; push Not at hboth; linarith
      rcases hsmall with hlt | hlt
      · have hxs_ci : IsCyclotomicInt (x - star x) :=
          isCyclotomicInt_iff.mpr ⟨hxi.sub (isIntegral_star_local hxi), 84, by norm_num,
            sub_mem hxm (star_mem_cyclotomicIntermediateField hxm)⟩
        have hxs1 : numRoots (x - star x) = 1 := by
          have hpos := numRoots_pos_of_ne_zero hxs_ci (sub_ne_zero.mpr hxs)
          by_contra hne1; have hge2 : 2 ≤ numRoots (x - star x) := by omega
          linarith [five_thirds_le_normTrace_of_two_le_numRoots_84
            (hxi.sub (isIntegral_star_local hxi))
            (sub_mem hxm (star_mem_cyclotomicIntermediateField hxm)) hge2]
        have hpm := eq_pm_I_of_star_neg_of_isRootOfUnity ((numRoots_eq_one_iff hxs_ci).mp hxs1)
          (by rw [star_sub, star_star]; ring)
        have hsub : (x - y) - star (x - star y) = x - star x := by
          rw [star_sub, star_star]; ring
        have heq := eq_star_of_norm_one_sub_eq_pm_I hun (by rw [norm_star, hvn]) (hsub.symm ▸ hpm)
        rw [star_star] at heq; apply hys; linear_combination -heq
      · have hys_ci : IsCyclotomicInt (y - star y) :=
          isCyclotomicInt_iff.mpr ⟨hyi.sub (isIntegral_star_local hyi), 84, by norm_num,
            sub_mem hym (star_mem_cyclotomicIntermediateField hym)⟩
        have hys1 : numRoots (y - star y) = 1 := by
          have hpos := numRoots_pos_of_ne_zero hys_ci (sub_ne_zero.mpr hys)
          by_contra hne1; have hge2 : 2 ≤ numRoots (y - star y) := by omega
          linarith [five_thirds_le_normTrace_of_two_le_numRoots_84
            (hyi.sub (isIntegral_star_local hyi))
            (sub_mem hym (star_mem_cyclotomicIntermediateField hym)) hge2]
        have hpm := eq_pm_I_of_star_neg_of_isRootOfUnity ((numRoots_eq_one_iff hys_ci).mp hys1)
          (by rw [star_sub, star_star]; ring)
        have hsub : (x - star y) - (x - y) = y - star y := by ring
        have heq := eq_star_of_norm_one_sub_eq_pm_I hvn hun (hsub.symm ▸ hpm)
        rw [star_sub] at heq; apply hxs; linear_combination heq
    · have hy12 : numRoots y = 1 ∨ numRoots y = 2 := by omega
      rcases hy12 with hy1 | hy2
      · -- Subcase Part A: numRoots y = 1
        have hMy : normTrace y = 1 := normTrace_rootOfUnity ((numRoots_eq_one_iff hyci).mp hy1)
        by_cases h1 : numRoots (x - y) ≤ 2
        · exact kill_lam0_A false hxi hxm hyi hym hx0 hxs hys hxy hxys hy1 (by simpa using h1)
            hMxy hhoxy
        · by_cases h2 : numRoots (x - star y) ≤ 2
          · exact kill_lam0_A true hxi hxm hyi hym hx0 hxs hys hxy hxys hy1 (by simpa using h2)
              hMxy hhoxy
          · have h1' := two_le_normTrace_of_three_le_numRoots_84 (hxi.sub hyi)
              (sub_mem hxm hym) (by omega)
            have h2' := two_le_normTrace_of_three_le_numRoots_84
              (hxi.sub (isIntegral_star_local hyi))
              (sub_mem hxm (star_mem_cyclotomicIntermediateField hym)) (by omega)
            linarith
      · -- Subcase Part B: numRoots y = 2
        have hMy := five_thirds_le_normTrace_of_two_le_numRoots_84 hyi hym (by omega)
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
            have h1' := five_thirds_le_normTrace_of_two_le_numRoots_84 (hxi.sub hyi)
              (sub_mem hxm hym) (by omega)
            have h2' := five_thirds_le_normTrace_of_two_le_numRoots_84
              (hxi.sub (isIntegral_star_local hyi))
              (sub_mem hxm (star_mem_cyclotomicIntermediateField hym)) (by omega)
            linarith
  by_cases hα3 : 3 ≤ numRoots α
  · exact hge3 hαi hαm hγi hγm hα0 hγ0 hαs hγs hαγ hαγs hα3 hM hho
  by_cases hγ3 : 3 ≤ numRoots γ
  · have hγci : IsCyclotomicInt γ := isCyclotomicInt_iff.mpr ⟨hγi, 84, by norm_num, hγm⟩
    have hM' : normTrace (star γ * zeta 5 + star (star γ) * zeta 5 ^ 4 +
        α * zeta 5 ^ 2 + star α * zeta 5 ^ 3) < 23 / 6 := by
      rw [← hswap_β, cHom_preserves_normTrace _ hβi.tower_top.isAlgebraic]; exact hM
    have hho' : house (star γ * zeta 5 + star (star γ) * zeta 5 ^ 4 +
        α * zeta 5 ^ 2 + star α * zeta 5 ^ 3) < 76 / 33 := by
      rw [← hswap_β, cHom_preserves_house _ hβi.tower_top.isAlgebraic]; exact hho
    exact hge3 (isIntegral_star_local hγi) (star_mem_cyclotomicIntermediateField hγm) hαi hαm
      (by intro h0; apply hγ0; simpa using congr_arg star h0) hα0
      (by rw [star_star]; exact Ne.symm hγs) hαs
      (Ne.symm hαγs) (fun h0 => by
        apply hαγ; have h := congr_arg star h0; rw [star_star, star_star] at h; exact h.symm)
      (by rw [numRoots_star hγci]; exact hγ3) hM' hho'
  -- Both numRoots α ≤ 2 and numRoots γ ≤ 2: Lemma bigcomp2
  by_cases hsym : 2 * normTrace α + normTrace (α - star α) ≤
      2 * normTrace γ + normTrace (γ - star γ)
  · exact kill_bigcomp2 hαi hαm hγi hγm hα0 hγ0 hαs hγs hαγ hαγs (by omega) (by omega) hsym hM hho
  · push Not at hsym
    have hγci : IsCyclotomicInt γ := isCyclotomicInt_iff.mpr ⟨hγi, 84, by norm_num, hγm⟩
    have hM' : normTrace (star γ * zeta 5 + star (star γ) * zeta 5 ^ 4 +
        α * zeta 5 ^ 2 + star α * zeta 5 ^ 3) < 23 / 6 := by
      rw [← hswap_β, cHom_preserves_normTrace _ hβi.tower_top.isAlgebraic]; exact hM
    have hho' : house (star γ * zeta 5 + star (star γ) * zeta 5 ^ 4 +
        α * zeta 5 ^ 2 + star α * zeta 5 ^ 3) < 76 / 33 := by
      rw [← hswap_β, cHom_preserves_house _ hβi.tower_top.isAlgebraic]; exact hho
    have hsym' : 2 * normTrace (star γ) + normTrace (star γ - star (star γ)) ≤
        2 * normTrace α + normTrace (α - star α) := by
      have h1 : normTrace (star γ) = normTrace γ := normTrace_star hγci
      have h2 : normTrace (star γ - star (star γ)) = normTrace (γ - star γ) := by
        rw [star_star, show star γ - γ = -(γ - star γ) by ring,
          normTrace_neg (hγci.sub hγci.star_conj)]
      linarith
    exact kill_bigcomp2 (isIntegral_star_local hγi) (star_mem_cyclotomicIntermediateField hγm)
      hαi hαm (by intro h0; apply hγ0; simpa using congr_arg star h0) hα0
      (by rw [star_star]; exact Ne.symm hγs) hαs
      (Ne.symm hαγs) (fun h0 => by
        apply hαγ; have h := congr_arg star h0; rw [star_star, star_star] at h; exact h.symm)
      (by rw [numRoots_star hγci]; omega) (by omega) hsym' hM' hho'

/-! ### 4. Section 8.6 and Main Theorem (`theorem_final_reduction`) -/

private lemma transfer_cHom420 {β : ℂ} (hβi : IsIntegral ℤ β)
    (hβm : β ∈ Complex.cyclotomicIntermediateField 420) (u : (ZMod 420)ˣ)
    (hres : numRoots (Complex.cyclotomicRingHom 420 u β) ≤ 2 ∨
      CorrUsefulExc (Complex.cyclotomicRingHom 420 u β)) :
    numRoots β ≤ 2 ∨ CorrUsefulExc β := by
  rcases hres with h2 | he
  · left; rwa [cHom_preserves_numRoots (by norm_num : 0 < 420) u hβi hβm] at h2
  · right
    exact corrUsefulExc_of_isGaloisConjugate
      (isGaloisConjugate_cyclotomicRingHom u hβi.tower_top.isAlgebraic) he

/-- **Section 8 Main Result (`theorem_final_reduction`)** of Calegari–Morrison–Snyder
(arXiv:1004.0665v2):
Every totally real cyclotomic integer $\beta \in \mathbb{Q}(\zeta_{420})$ with
$\ho{\beta} < 76/33$ satisfies either $\mathscr{N}(\beta) \le 2$ (hence $\ho{\beta} \le 2$) or
$\pm\beta$ is Galois conjugate to one of the four exceptional numbers
$(\sqrt{3} + \sqrt{7})/2$, $\sqrt{5}$, $1 + 2\cos(2\pi/7)$, or $(1 + \sqrt{5})/\sqrt{2}$
(`CorrUsefulExc β`). -/
theorem theorem_final_reduction {β : ℂ} (hβ : IsCyclotomicInt β) (hreal : IsTotallyReal β)
    (hmem : β ∈ Complex.cyclotomicIntermediateField 420) (hhouse : house β < 76 / 33) :
    numRoots β ≤ 2 ∨ CorrUsefulExc β := by
  -- Step 1: Lemma 5.1.1 (lemma_bound)
  rcases lemma_bound hβ.isIntegral hreal hhouse with h4 | h5 | hM
  · left
    have hpm : β = 2 ∨ β = -2 :=
      sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [h4]; norm_num : β ^ 2 = (2 : ℂ) ^ 2)
    rcases hpm with rfl | rfl
    · simpa [one_add_one_eq_two] using numRoots_le_two_of_add isRootOfUnity_one isRootOfUnity_one
    · have : (-2 : ℂ) = (-1 : ℂ) + (-1 : ℂ) := by ring
      rw [this]; exact numRoots_le_two_of_add isRootOfUnity_neg_one isRootOfUnity_neg_one
  · right
    rw [corrUsefulExc_iff]; right; left
    have he2 : (exc2 : ℂ) ^ 2 = 5 := by
      rw [exc2_def]; exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (h5.trans he2.symm) with h | h
    · left; rw [h]; exact IsGaloisConjugate.refl (h ▸ hβ.isAlgebraic)
    · right; rw [h, neg_neg]; exact IsGaloisConjugate.refl (by
        have := hβ.isAlgebraic.neg; rwa [h, neg_neg] at this)
  -- Step 2: Decompose β over ℚ(ζ_84) in powers of ζ_5 and maximize zero frequency (Lemma 6.4.1)
  have hmem' : β ∈ Complex.cyclotomicIntermediateField (5 * 84) := by simpa using hmem
  have hprim5 : IsPrimitiveRoot (zeta 5) 5 := isPrimitiveRoot_zeta (N := 5) (by norm_num)
  obtain ⟨c, hc, hsum_c⟩ := exists_cyclotomic_decomp_coprime (by decide : Nat.Prime 5)
    (by norm_num : 0 < 84) (by norm_num : ¬ 5 ∣ 84) hprim5 hβ.isIntegral hmem'
  obtain ⟨i₀, _, hi₀_max⟩ := Finset.exists_max_image Finset.univ
    (fun i : Fin 5 => (Finset.univ.filter (fun j : Fin 5 => c j = c i)).card) Finset.univ_nonempty
  set a : Fin 5 → ℂ := fun i => c i - c i₀
  have ha_im : ∀ i : Fin 5, IsIntegral ℤ (a i) ∧ a i ∈ Complex.cyclotomicIntermediateField 84 :=
    fun i => ⟨(hc i).1.sub (hc i₀).1, sub_mem (hc i).2 (hc i₀).2⟩
  have hzero := lemma_zero (by decide : Nat.Prime 5) hprim5 c (c i₀)
  have hβ_sum : β = ∑ i : Fin 5, a i * zeta 5 ^ i.val := by rw [hsum_c]; exact hzero.1.symm
  have hβ_exp :
      β = a 0 + a 1 * zeta 5 + a 2 * zeta 5 ^ 2 + a 3 * zeta 5 ^ 3 + a 4 * zeta 5 ^ 4 := by
    rw [hβ_sum, Fin.sum_univ_five]
    change a 0 * zeta 5 ^ 0 + a 1 * zeta 5 ^ 1 + a 2 * zeta 5 ^ 2 +
      a 3 * zeta 5 ^ 3 + a 4 * zeta 5 ^ 4 = _
    ring
  set Snz := Finset.univ.filter (fun i : Fin 5 => a i ≠ 0)
  have hai₀ : a i₀ = 0 := sub_self (c i₀)
  have hX_le4 : Snz.card ≤ 4 := by
    have h1 : 1 ≤ (Finset.univ.filter (fun j : Fin 5 => c j = c i₀)).card :=
      Finset.card_pos.mpr ⟨i₀, by simp⟩
    have h2 : Snz.card = 5 - (Finset.univ.filter (fun j : Fin 5 => c j = c i₀)).card := hzero.2
    omega
  -- If X = 4, then all 5 values of `a` are pairwise distinct!
  have hdistinct_of_4 : Snz.card = 4 → Function.Injective a := by
    intro hX4 i j hij
    have hfreq1 : (Finset.univ.filter (fun k : Fin 5 => c k = c i₀)).card = 1 := by
      have h2 := hzero.2; omega
    have hci_cj : c i = c j := sub_left_inj.mp hij
    have hle1 : (Finset.univ.filter (fun k : Fin 5 => c k = c i)).card ≤ 1 := by
      linarith [hi₀_max i (Finset.mem_univ i)]
    by_contra hne
    have hsub : ({i, j} : Finset (Fin 5)) ⊆ Finset.univ.filter (fun k : Fin 5 => c k = c i) := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hx with rfl | rfl
      · rfl
      · exact hci_cj.symm
    have hcard2 : ({i, j} : Finset (Fin 5)).card = 2 := Finset.card_pair hne
    have := Finset.card_le_card hsub
    omega
  -- Step 3: Reality condition & Lemma 6.0.1 (lemma_balanced)
  have hreal_im : (∑ i : Fin 5, a i * zeta 5 ^ i.val).im = 0 := hβ_sum ▸ hreal.im_eq_zero
  obtain ⟨lam, hlam_m, hbal⟩ := cyclotomic_decomp_coprime_real (by decide : Nat.Prime 5)
    (by norm_num : 0 < 84) (by norm_num : ¬ 5 ∣ 84) hprim5 (fun i => (ha_im i).2) hreal_im
  have hbal_prop := lemma_balanced (by decide : Nat.Prime 5) (by norm_num) hbal
  have hlam_ge3 : lam ≠ 0 → 3 ≤ Snz.card := hbal_prop.2.1
  -- Helper: conjugating β by crtUnit420 k 1 permutes a i * ζ_5^i
  have hcHom_k : ∀ k : (ZMod 5)ˣ,
      Complex.cyclotomicRingHom 420 (crtUnit420 k 1) β =
        a 0 + a 1 * zeta 5 ^ (k : ZMod 5).val +
        a 2 * zeta 5 ^ ((k : ZMod 5).val * 2 % 5) +
        a 3 * zeta 5 ^ ((k : ZMod 5).val * 3 % 5) +
        a 4 * zeta 5 ^ ((k : ZMod 5).val * 4 % 5) := by
    intro k
    rw [hβ_exp]
    simp only [map_add, map_mul, cHom420_crt_apply_84 k 1 (ha_im _).2, cHom_one_apply (ha_im _).2,
      cHom420_crt_zeta5, cHom420_crt_zeta5_pow]
    rw [zeta_pow_mod 5 ((k : ZMod 5).val * 2), zeta_pow_mod 5 ((k : ZMod 5).val * 3),
      zeta_pow_mod 5 ((k : ZMod 5).val * 4)]
  -- Helper for evaluating hbal on explicit Fin 5 indices
  have hbal0 : star (a 0) = a 0 + lam := by simpa using hbal 0
  have hbal1 : star (a 1) = a 4 + lam := by
    have h : -(1 : Fin 5) = 4 := by decide
    simpa [h] using hbal 1
  have hbal2 : star (a 2) = a 3 + lam := by
    have h : -(2 : Fin 5) = 3 := by decide
    simpa [h] using hbal 2
  have hbal3 : star (a 3) = a 2 + lam := by
    have h : -(3 : Fin 5) = 2 := by decide
    simpa [h] using hbal 3
  have hbal4 : star (a 4) = a 1 + lam := by
    have h : -(4 : Fin 5) = 1 := by decide
    simpa [h] using hbal 4
  -- Step 4: Dispatch on X = Snz.card ∈ {0, 1, 2, 3, 4}
  have hX_cases : Snz.card = 0 ∨ Snz.card = 1 ∨ Snz.card = 2 ∨ Snz.card = 3 ∨ Snz.card = 4 := by
    omega
  rcases hX_cases with hX0 | hX1 | hX2 | hX3 | hX4
  · -- X = 0: β = 0
    left
    have hall0 : ∀ i : Fin 5, a i = 0 := by
      intro i; by_contra hne
      have : i ∈ Snz := by simp [Snz, hne]
      have := Finset.card_pos.mpr ⟨i, this⟩; omega
    have hβ0 : β = 0 := by rw [hβ_exp, hall0 0, hall0 1, hall0 2, hall0 3, hall0 4]; ring
    rw [hβ0, numRoots_zero]; norm_num
  · -- X = 1: lam = 0, so a 1 = a 2 = a 3 = a 4 = 0 and β = a 0 ∈ ℚ(ζ_84)
    have hlam0 : lam = 0 := by by_contra hne; have := hlam_ge3 hne; omega
    rw [hlam0, add_zero] at hbal0 hbal1 hbal2 hbal3 hbal4
    have h14_0 : a 1 = 0 ∧ a 4 = 0 := by
      by_contra h
      have hboth : a 1 ≠ 0 ∧ a 4 ≠ 0 := by
        constructor
        · intro h1; apply h; refine ⟨h1, ?_⟩; rw [h1, star_zero] at hbal1; exact hbal1.symm
        · intro h4; apply h; refine ⟨?_, h4⟩; rw [h4, star_zero] at hbal4; exact hbal4.symm
      have hsub : ({1, 4} : Finset (Fin 5)) ⊆ Snz := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> simp [Snz, hboth]
      have := Finset.card_le_card hsub; simp at this; omega
    have h23_0 : a 2 = 0 ∧ a 3 = 0 := by
      by_contra h
      have hboth : a 2 ≠ 0 ∧ a 3 ≠ 0 := by
        constructor
        · intro h2; apply h; refine ⟨h2, ?_⟩; rw [h2, star_zero] at hbal2; exact hbal2.symm
        · intro h3; apply h; refine ⟨?_, h3⟩; rw [h3, star_zero] at hbal3; exact hbal3.symm
      have hsub : ({2, 3} : Finset (Fin 5)) ⊆ Snz := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> simp [Snz, hboth]
      have := Finset.card_le_card hsub; simp at this; omega
    have hβ_84 : β ∈ Complex.cyclotomicIntermediateField 84 := by
      have hβ0 : β = a 0 := by rw [hβ_exp, h14_0.1, h14_0.2, h23_0.1, h23_0.2]; ring
      rw [hβ0]; exact (ha_im 0).2
    rcases corr_cor84 hβ hreal hβ_84 hhouse with h2 | h1 | h3
    · exact Or.inl h2
    · exact Or.inr ((corrUsefulExc_iff β).mpr (Or.inl h1))
    · exact Or.inr ((corrUsefulExc_iff β).mpr (Or.inr (Or.inr (Or.inl h3))))
  · -- X = 2: lam = 0, so a 0 = 0 and either {1, 4} or {2, 3} is nonzero
    have hlam0 : lam = 0 := by by_contra hne; have := hlam_ge3 hne; omega
    rw [hlam0, add_zero] at hbal0 hbal1 hbal2 hbal3 hbal4
    have h14_iff : a 1 = 0 ↔ a 4 = 0 :=
      ⟨fun h => by rw [h, star_zero] at hbal1; exact hbal1.symm,
       fun h => by rw [h, star_zero] at hbal4; exact hbal4.symm⟩
    have h23_iff : a 2 = 0 ↔ a 3 = 0 :=
      ⟨fun h => by rw [h, star_zero] at hbal2; exact hbal2.symm,
       fun h => by rw [h, star_zero] at hbal3; exact hbal3.symm⟩
    have ha0 : a 0 = 0 := by
      by_contra h0
      have hcard_parity :
          Snz.card = 1 + (if a 1 = 0 then 0 else 2) + (if a 2 = 0 then 0 else 2) := by
        have huniv : Snz.card = ∑ i : Fin 5, if a i ≠ 0 then 1 else 0 := by
          simp [Snz, Finset.card_filter]
        rw [huniv, Fin.sum_univ_five]
        change (if a 0 ≠ 0 then 1 else 0) + (if a 1 ≠ 0 then 1 else 0) +
          (if a 2 ≠ 0 then 1 else 0) + (if a 3 ≠ 0 then 1 else 0) +
          (if a 4 ≠ 0 then 1 else 0) = _
        by_cases h1 : a 1 = 0 <;> by_cases h2 : a 2 = 0 <;>
          simp [h0, h1, h2, ← h14_iff, ← h23_iff]
      split_ifs at hcard_parity <;> omega
    by_cases h1 : a 1 = 0
    · have h4 : a 4 = 0 := h14_iff.mp h1
      let k3 : (ZMod 5)ˣ := ZMod.unitOfCoprime 3 (by norm_num)
      have hk3 : (k3 : ZMod 5).val = 3 := by
        rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast]
      have hβ' : Complex.cyclotomicRingHom 420 (crtUnit420 k3 1) β =
          a 2 * zeta 5 + star (a 2) * zeta 5 ^ 4 := by
        rw [hcHom_k k3, hk3, ha0, h1, h4, hbal2]; norm_num
      have hho' : house (a 2 * zeta 5 + star (a 2) * zeta 5 ^ 4) < 76 / 33 := by
        rw [← hβ', cHom_preserves_house _ hβ.isAlgebraic]; exact hhouse
      exact transfer_cHom420 hβ.isIntegral hmem (crtUnit420 k3 1)
        (hβ' ▸ final_reduction_X2 (ha_im 2).1 (ha_im 2).2 hho')
    · have h2 : a 2 = 0 := by
        by_contra h2
        have hsub : ({1, 2, 3, 4} : Finset (Fin 5)) ⊆ Snz := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl <;>
            simp [Snz, h1, h2, mt h14_iff.mpr h1, mt h23_iff.mpr h2]
        have := Finset.card_le_card hsub; simp at this; omega
      have h3 : a 3 = 0 := h23_iff.mp h2
      have hβ_eq : β = a 1 * zeta 5 + star (a 1) * zeta 5 ^ 4 := by
        rw [hβ_exp, ha0, h2, h3, hbal1]; ring
      rw [hβ_eq] at hhouse ⊢
      exact final_reduction_X2 (ha_im 1).1 (ha_im 1).2 hhouse
  · -- X = 3: either λ = 0 (Section 8.3) or λ ≠ 0 (Section 8.4)
    by_cases hlam0 : lam = 0
    · rw [hlam0, add_zero] at hbal0 hbal1 hbal2 hbal3 hbal4
      have h14_iff : a 1 = 0 ↔ a 4 = 0 :=
        ⟨fun h => by rw [h, star_zero] at hbal1; exact hbal1.symm,
         fun h => by rw [h, star_zero] at hbal4; exact hbal4.symm⟩
      have h23_iff : a 2 = 0 ↔ a 3 = 0 :=
        ⟨fun h => by rw [h, star_zero] at hbal2; exact hbal2.symm,
         fun h => by rw [h, star_zero] at hbal3; exact hbal3.symm⟩
      have ha0 : a 0 ≠ 0 := by
        intro h0
        have hcard_parity :
            Snz.card = (if a 1 = 0 then 0 else 2) + (if a 2 = 0 then 0 else 2) := by
          have huniv : Snz.card = ∑ i : Fin 5, if a i ≠ 0 then 1 else 0 := by
            simp [Snz, Finset.card_filter]
          rw [huniv, Fin.sum_univ_five]
          change (if a 0 ≠ 0 then 1 else 0) + (if a 1 ≠ 0 then 1 else 0) +
            (if a 2 ≠ 0 then 1 else 0) + (if a 3 ≠ 0 then 1 else 0) +
            (if a 4 ≠ 0 then 1 else 0) = _
          by_cases h1 : a 1 = 0 <;> by_cases h2 : a 2 = 0 <;>
            simp [h0, h1, h2, ← h14_iff, ← h23_iff]
        split_ifs at hcard_parity <;> omega
      by_cases h1 : a 1 = 0
      · have h4 : a 4 = 0 := h14_iff.mp h1
        have h2 : a 2 ≠ 0 := by
          intro h2; have h3 := h23_iff.mp h2
          have hsub : Snz ⊆ {0} := by
            intro x hx; simp only [Snz, Finset.mem_filter, Finset.mem_univ, true_and] at hx
            rcases x with ⟨n, hn⟩
            interval_cases n
            · exact Finset.mem_singleton_self 0
            · exact absurd h1 hx
            · exact absurd h2 hx
            · exact absurd h3 hx
            · exact absurd h4 hx
          have := Finset.card_le_card hsub; simp at this; omega
        let k3 : (ZMod 5)ˣ := ZMod.unitOfCoprime 3 (by norm_num)
        have hk3 : (k3 : ZMod 5).val = 3 := by
          rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast]
        have hβ' : Complex.cyclotomicRingHom 420 (crtUnit420 k3 1) β =
            a 0 + a 2 * zeta 5 + star (a 2) * zeta 5 ^ 4 := by
          rw [hcHom_k k3, hk3, h1, h4, hbal2]; norm_num
        have hho' : house (a 0 + a 2 * zeta 5 + star (a 2) * zeta 5 ^ 4) < 76 / 33 := by
          rw [← hβ', cHom_preserves_house _ hβ.isAlgebraic]; exact hhouse
        exact transfer_cHom420 hβ.isIntegral hmem (crtUnit420 k3 1)
          (hβ' ▸ final_reduction_X3_lam0 (ha_im 0).1 (ha_im 0).2 hbal0 ha0
            (ha_im 2).1 (ha_im 2).2 h2 hho')
      · have h2 : a 2 = 0 := by
          by_contra h2
          have hsub : ({0, 1, 2, 3, 4} : Finset (Fin 5)) ⊆ Snz := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl <;>
              simp [Snz, ha0, h1, h2, mt h14_iff.mpr h1, mt h23_iff.mpr h2]
          have := Finset.card_le_card hsub; simp at this; omega
        have h3 : a 3 = 0 := h23_iff.mp h2
        have hβ_eq : β = a 0 + a 1 * zeta 5 + star (a 1) * zeta 5 ^ 4 := by
          rw [hβ_exp, h2, h3, hbal1]; ring
        rw [hβ_eq] at hhouse ⊢
        exact final_reduction_X3_lam0 (ha_im 0).1 (ha_im 0).2 hbal0 ha0
          (ha_im 1).1 (ha_im 1).2 h1 hhouse
    · -- X = 3, λ ≠ 0 (Section 8.4): exact 2 zeros in {1,2,3,4}, not opposite
      exfalso
      have ha0 : a 0 ≠ 0 := by
        intro h0; rw [h0, star_zero, zero_add] at hbal0; exact hlam0 hbal0.symm
      have hlam_eq : lam = star (a 0) - a 0 := by linear_combination -hbal0
      have hαr : a 0 ≠ star (a 0) := by
        intro heq; apply hlam0; rw [hlam_eq, ← heq, sub_self]
      have hnot14 : ¬ (a 1 = 0 ∧ a 4 = 0) := by
        rintro ⟨h1, h4⟩; rw [h1, h4, star_zero, zero_add] at hbal1; exact hlam0 hbal1.symm
      have hnot23 : ¬ (a 2 = 0 ∧ a 3 = 0) := by
        rintro ⟨h2, h3⟩; rw [h2, h3, star_zero, zero_add] at hbal2; exact hlam0 hbal2.symm
      have hcard_sum : (if a 1 = 0 then 1 else 0) + (if a 2 = 0 then 1 else 0) +
          (if a 3 = 0 then 1 else 0) + (if a 4 = 0 then 1 else 0) = 2 := by
        have huniv : Snz.card = ∑ i : Fin 5, if a i ≠ 0 then 1 else 0 := by
          simp [Snz, Finset.card_filter]
        rw [huniv, Fin.sum_univ_five] at hX3
        change (if a 0 ≠ 0 then 1 else 0) + (if a 1 ≠ 0 then 1 else 0) +
          (if a 2 ≠ 0 then 1 else 0) + (if a 3 ≠ 0 then 1 else 0) +
          (if a 4 ≠ 0 then 1 else 0) = 3 at hX3
        by_cases h1 : a 1 = 0 <;> by_cases h2 : a 2 = 0 <;>
        by_cases h3 : a 3 = 0 <;> by_cases h4 : a 4 = 0 <;>
          simp only [ha0, h1, h2, h3, h4, ne_eq, not_true_eq_false, not_false_eq_true,
            ↓reduceIte] at hX3 ⊢ <;> omega
      have hcase4 : (a 3 = 0 ∧ a 4 = 0) ∨ (a 1 = 0 ∧ a 2 = 0) ∨
          (a 1 = 0 ∧ a 3 = 0) ∨ (a 2 = 0 ∧ a 4 = 0) := by
        by_cases h1 : a 1 = 0 <;> by_cases h2 : a 2 = 0 <;>
        by_cases h3 : a 3 = 0 <;> by_cases h4 : a 4 = 0 <;>
          simp only [h1, h2, h3, h4, ↓reduceIte] at hcard_sum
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
            a 0 + (a 0 - star (a 0)) * (zeta 5 + zeta 5 ^ 2) → False := by
        intro k hβ'
        have hho' : house (a 0 + (a 0 - star (a 0)) * (zeta 5 + zeta 5 ^ 2)) < 76 / 33 := by
          rw [← hβ', cHom_preserves_house _ hβ.isAlgebraic]; exact hhouse
        exact final_reduction_X3_lam_ne0 (ha_im 0).1 (ha_im 0).2 hαr hho'
      rcases hcase4 with ⟨h3, h4⟩ | ⟨h1, h2⟩ | ⟨h1, h3⟩ | ⟨h2, h4⟩
      · have h1v : a 1 = a 0 - star (a 0) := by
          rw [h4, star_zero] at hbal4; linear_combination -hbal4 - hlam_eq
        have h2v : a 2 = a 0 - star (a 0) := by
          rw [h3, star_zero] at hbal3; linear_combination -hbal3 - hlam_eq
        apply hkill_k 1
        have h1u : ((1 : (ZMod 5)ˣ) : ZMod 5).val = 1 := by decide
        rw [hcHom_k 1, h1u, h1v, h2v, h3, h4]; norm_num; ring
      · have h3v : a 3 = a 0 - star (a 0) := by
          rw [h2, star_zero] at hbal2; linear_combination -hbal2 - hlam_eq
        have h4v : a 4 = a 0 - star (a 0) := by
          rw [h1, star_zero] at hbal1; linear_combination -hbal1 - hlam_eq
        let k4 : (ZMod 5)ˣ := ZMod.unitOfCoprime 4 (by norm_num)
        have hk4 : (k4 : ZMod 5).val = 4 := by
          rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast]
        apply hkill_k k4
        rw [hcHom_k k4, hk4, h1, h2, h3v, h4v]; norm_num; ring
      · have h2v : a 2 = a 0 - star (a 0) := by
          rw [h3, star_zero] at hbal3; linear_combination -hbal3 - hlam_eq
        have h4v : a 4 = a 0 - star (a 0) := by
          rw [h1, star_zero] at hbal1; linear_combination -hbal1 - hlam_eq
        let k3 : (ZMod 5)ˣ := ZMod.unitOfCoprime 3 (by norm_num)
        have hk3 : (k3 : ZMod 5).val = 3 := by
          rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast]
        apply hkill_k k3
        rw [hcHom_k k3, hk3, h1, h3, h2v, h4v]; norm_num; ring
      · have h1v : a 1 = a 0 - star (a 0) := by
          rw [h4, star_zero] at hbal4; linear_combination -hbal4 - hlam_eq
        have h3v : a 3 = a 0 - star (a 0) := by
          rw [h2, star_zero] at hbal2; linear_combination -hbal2 - hlam_eq
        let k2 : (ZMod 5)ˣ := ZMod.unitOfCoprime 2 (by norm_num)
        have hk2 : (k2 : ZMod 5).val = 2 := by
          rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast]
        apply hkill_k k2
        rw [hcHom_k k2, hk2, h2, h4, h1v, h3v]; norm_num; ring
  · -- X = 4: all 5 coefficients are pairwise distinct!
    exfalso
    have hinj : Function.Injective a := hdistinct_of_4 hX4
    by_cases hlam0 : lam = 0
    · -- λ = 0: unique zero must be at index 0
      rw [hlam0, add_zero] at hbal0 hbal1 hbal2 hbal3 hbal4
      have hi₀_eq : i₀ = 0 := by
        have hneg : a (-i₀) = 0 := by
          have := hbal i₀; rw [hai₀, star_zero, hlam0, add_zero] at this; exact this.symm
        have h1 : -i₀ = i₀ := hinj (hneg.trans hai₀.symm)
        rcases fin5_eq_or i₀ with rfl | rfl | rfl | rfl | rfl
        · rfl
        · exact absurd h1 (by decide)
        · exact absurd h1 (by decide)
        · exact absurd h1 (by decide)
        · exact absurd h1 (by decide)
      have ha0 : a 0 = 0 := hi₀_eq ▸ hai₀
      have hβ_eq : β = a 1 * zeta 5 + star (a 1) * zeta 5 ^ 4 +
          a 2 * zeta 5 ^ 2 + star (a 2) * zeta 5 ^ 3 := by
        rw [hβ_exp, ha0, hbal1, hbal2]; ring
      rw [hβ_eq] at hM hhouse
      exact final_reduction_X4_lam0 (ha_im 1).1 (ha_im 1).2 (ha_im 2).1 (ha_im 2).2
        (fun h => by have := hinj (h.trans ha0.symm); simp at this)
        (fun h => by have := hinj (h.trans ha0.symm); simp at this)
        (fun h => by rw [hbal1] at h; have := hinj h; simp at this)
        (fun h => by rw [hbal2] at h; have := hinj h; simp at this)
        (fun h => by have := hinj h; simp at this)
        (fun h => by rw [hbal2] at h; have := hinj h; simp at this)
        hM hhouse
    · -- λ ≠ 0: unique zero i₀ ≠ 0, conjugate i₀ ↦ 4 via (ZMod 5)ˣ
      have hi₀_ne0 : i₀ ≠ 0 := by
        intro h0; subst h0; rw [hai₀, star_zero, zero_add] at hbal0; exact hlam0 hbal0.symm
      have hlam_eq : lam = star (a 0) - a 0 := by linear_combination -hbal0
      have hdispatch : ∀ (k : (ZMod 5)ˣ) (jγ jθ : Fin 5),
          (k : ZMod 5).val * i₀.val % 5 = 4 →
          (k : ZMod 5).val * jγ.val % 5 = 3 →
          (k : ZMod 5).val * jθ.val % 5 = 2 →
          jγ = -jθ →
          Complex.cyclotomicRingHom 420 (crtUnit420 k 1) β =
            a 0 + (a 0 - star (a 0)) * zeta 5 +
            (star (a jγ) + (a 0 - star (a 0))) * zeta 5 ^ 2 + a jγ * zeta 5 ^ 3 →
          a jθ = star (a jγ) + (a 0 - star (a 0)) →
          False := by
        intro k jγ jθ hi4 hj3 hj2 _ hβ' hjθ_eq
        have hM' : normTrace (a 0 + (a 0 - star (a 0)) * zeta 5 +
            (star (a jγ) + (a 0 - star (a 0))) * zeta 5 ^ 2 + a jγ * zeta 5 ^ 3) < 23 / 6 := by
          rw [← hβ', cHom_preserves_normTrace _ hβ.isAlgebraic]; exact hM
        have hho' : house (a 0 + (a 0 - star (a 0)) * zeta 5 +
            (star (a jγ) + (a 0 - star (a 0))) * zeta 5 ^ 2 + a jγ * zeta 5 ^ 3) < 76 / 33 := by
          rw [← hβ', cHom_preserves_house _ hβ.isAlgebraic]; exact hhouse
        have hneg_i₀ : a (-i₀) = a 0 - star (a 0) := by
          have := hbal i₀; rw [hai₀, star_zero] at this; linear_combination -this - hlam_eq
        have hjγ_ne0 : jγ ≠ 0 := by
          intro h0; subst h0; simp at hj3
        have hjγ_nei0 : jγ ≠ i₀ := by
          intro h0; subst h0; omega
        have hjθ_nei0 : jθ ≠ i₀ := by
          intro h0; subst h0; omega
        have hjγ_nejθ : jγ ≠ jθ := by
          intro h0; subst h0; omega
        have hkv_neg : (k : ZMod 5).val * ((-i₀ : Fin 5).val) % 5 = 1 :=
          mul_neg_fin5_mod5 k i₀ hi4
        have hjγ_ne_ni0 : jγ ≠ -i₀ := by
          intro h0; subst h0; omega
        have hjθ_ne_ni0 : jθ ≠ -i₀ := by
          intro h0; subst h0; omega
        exact final_reduction_X4_lam_ne0 (ha_im 0).1 (ha_im 0).2 (ha_im jγ).1 (ha_im jγ).2
          (fun h => hi₀_ne0.symm (hinj (h.trans hai₀.symm)))
          (fun h => hjγ_nei0 (hinj (h.trans hai₀.symm)))
          (fun h => by apply hlam0; linear_combination hlam_eq - h)
          (fun h => hjθ_nei0 (hinj ((hjθ_eq.trans h).trans hai₀.symm)))
          (fun h => hjγ_ne0.symm (hinj h))
          (fun h => hjγ_nejθ.symm (hinj (hjθ_eq.trans h)))
          (fun h => hjγ_ne_ni0.symm (hinj (hneg_i₀.trans h)))
          (fun h => hjθ_ne_ni0.symm (hinj ((hneg_i₀.trans h).trans hjθ_eq.symm)))
          hM' hho'
      have hi₀_cases : i₀ = 1 ∨ i₀ = 2 ∨ i₀ = 3 ∨ i₀ = 4 := by
        rcases fin5_eq_or i₀ with h0 | h1 | h2 | h3 | h4
        · exact absurd h0 hi₀_ne0
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr (Or.inl h3))
        · exact Or.inr (Or.inr (Or.inr h4))
      rcases hi₀_cases with h1 | h2 | h3 | h4
      · -- i₀ = 1: use k = 4 (4*1 = 4, 4*2 = 3, 4*3 = 2, 4*4 = 1)
        have ha1 : a 1 = 0 := h1 ▸ hai₀
        let k4 : (ZMod 5)ˣ := ZMod.unitOfCoprime 4 (by norm_num)
        have hk4 : (k4 : ZMod 5).val = 4 := by
          rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast]
        have ha4 : a 4 = a 0 - star (a 0) := by
          rw [ha1, star_zero] at hbal1; linear_combination -hbal1 - hlam_eq
        have ha3 : a 3 = star (a 2) + (a 0 - star (a 0)) := by
          linear_combination -hbal2 - hlam_eq
        refine hdispatch k4 2 3 (by rw [h1]; simp [hk4]) (by simp [hk4]) (by simp [hk4])
          (by decide) ?_ ha3
        rw [hcHom_k k4, hk4, ha1, ha4, ha3]; norm_num; ring
      · -- i₀ = 2: use k = 2 (2*2 = 4, 2*4 = 3, 2*1 = 2, 2*3 = 1)
        have ha2 : a 2 = 0 := h2 ▸ hai₀
        let k2 : (ZMod 5)ˣ := ZMod.unitOfCoprime 2 (by norm_num)
        have hk2 : (k2 : ZMod 5).val = 2 := by
          rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast]
        have ha3 : a 3 = a 0 - star (a 0) := by
          rw [ha2, star_zero] at hbal2; linear_combination -hbal2 - hlam_eq
        have ha1 : a 1 = star (a 4) + (a 0 - star (a 0)) := by
          linear_combination -hbal4 - hlam_eq
        refine hdispatch k2 4 1 (by rw [h2]; simp [hk2]) (by simp [hk2]) (by simp [hk2])
          (by decide) ?_ ha1
        rw [hcHom_k k2, hk2, ha2, ha3, ha1]; norm_num; ring
      · -- i₀ = 3: use k = 3 (3*3 = 4, 3*1 = 3, 3*4 = 2, 3*2 = 1)
        have ha3 : a 3 = 0 := h3 ▸ hai₀
        let k3 : (ZMod 5)ˣ := ZMod.unitOfCoprime 3 (by norm_num)
        have hk3 : (k3 : ZMod 5).val = 3 := by
          rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast]
        have ha2 : a 2 = a 0 - star (a 0) := by
          rw [ha3, star_zero] at hbal3; linear_combination -hbal3 - hlam_eq
        have ha4 : a 4 = star (a 1) + (a 0 - star (a 0)) := by
          linear_combination -hbal1 - hlam_eq
        refine hdispatch k3 1 4 (by rw [h3]; simp [hk3]) (by simp [hk3]) (by simp [hk3])
          (by decide) ?_ ha4
        rw [hcHom_k k3, hk3, ha3, ha2, ha4]; norm_num; ring
      · -- i₀ = 4: use k = 1 (1*4 = 4, 1*3 = 3, 1*2 = 2, 1*1 = 1)
        have ha4 : a 4 = 0 := h4 ▸ hai₀
        have h1u : ((1 : (ZMod 5)ˣ) : ZMod 5).val = 1 := by decide
        have ha1 : a 1 = a 0 - star (a 0) := by
          rw [ha4, star_zero] at hbal4; linear_combination -hbal4 - hlam_eq
        have ha2 : a 2 = star (a 3) + (a 0 - star (a 0)) := by
          linear_combination -hbal3 - hlam_eq
        refine hdispatch 1 3 2 (by rw [h4]; decide) (by decide) (by decide) (by decide) ?_ ha2
        rw [hcHom_k 1, h1u, ha4, ha1, ha2]; norm_num

end Papers.arxiv_1004_0665
