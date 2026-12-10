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
public import PaperLib.NumberTheory.MahlerMeasure.KroneckerCyclotomicUnit

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Totally real algebraic integers of house at most `2`

This file formalizes Example 2.0.4 of Calegari, Morrison, Snyder, *Cyclotomic integers, fusion
categories, and subfactors* (arXiv:1004.0665v2). If `β` is a totally real algebraic integer with
`house β ≤ 2` and `β = α + α⁻¹`, then all conjugates of `α` have absolute value `1`, so `α` is a
root of unity by Kronecker's theorem, and a computation with cosines determines `house β`.

## Main results

* `exists_rootOfUnity_add_inv_of_house_le_two`: a totally real algebraic integer `β` with
  `house β ≤ 2` is `α + α⁻¹` for a root of unity `α` (Example 2.0.4, first part).
* `house_le_two_cases`: for such `β`, either `house β = 2` or `house β = 2 cos(π/n)` for some
  integer `n ≥ 2` (Example 2.0.4, second part).
* `house_eq_two_or_two_cos_of_le_two`: the same conclusion for real cyclotomic integers, the
  form used for Lemma 3.0.8 and the first assertion of Theorem 1.0.5.
* `house_two_ne_two_cos_pi_div`: `house 2 = 2` is not `2 cos(π/n)` for any nonzero integer `n`.

## Implementation notes

The paper states the conclusion of Example 2.0.4 as "`house β = 2 cos(π/n)` for some integer
`n`". The value `house β = 2`, attained exactly for `β = ±2`, is not of this form
(`house_two_ne_two_cos_pi_div`), so the Lean statements list it as a separate alternative.

Kronecker's theorem is taken from `PaperLib.NumberTheory.MahlerMeasure.KroneckerCyclotomicUnit`
in the form: a nonzero algebraic integer all of whose conjugates have absolute value at most `1`
is a root of unity.
-/

public section

open scoped BigOperators Real Polynomial
open Complex Polynomial

namespace Papers.arxiv_1004_0665

/-- If `β = α + α⁻¹` is totally real with `house β ≤ 2` and `α` is an algebraic integer, then
every conjugate of `α` has absolute value at most `1`. -/
private lemma kronecker_conjugate_norm_le_one {β α : ℂ} (htr : IsTotallyReal β)
    (hho : house β ≤ 2) (hα_ne : α ≠ 0) (hβ_eq : β = α + α⁻¹) (hα_int : IsIntegral ℤ α) :
    ∀ w ∈ (minpoly ℚ α).rootSet ℂ, ‖w‖ ≤ 1 := by
  intro w hw
  have hα_alg : IsAlgebraic ℚ α := hα_int.tower_top.isAlgebraic
  have hQ : ∃ Q : ℚ[X], Polynomial.aeval α Q = 0 ∧
      ∀ z : ℂ, z ≠ 0 → Polynomial.aeval z Q = 0 →
        z + z⁻¹ ∈ (minpoly ℚ β).rootSet ℂ := by
    let P := minpoly ℚ β
    let d := P.natDegree
    let Q : ℚ[X] := ∑ k ∈ Finset.range (d + 1),
      Polynomial.C (P.coeff k) * Polynomial.X ^ (d - k) * (Polynomial.X ^ 2 + 1) ^ k
    have heval : ∀ z : ℂ, z ≠ 0 →
        Polynomial.aeval z Q = z ^ d * Polynomial.aeval (z + z⁻¹) P := by
      intro z hz
      simp only [Q, map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, map_add,
        map_one]
      rw [Polynomial.aeval_eq_sum_range, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have h1 : (z + z⁻¹) ^ k = (z ^ 2 + 1) ^ k / z ^ k := by
        rw [← div_pow]; congr 1; field_simp [hz]
      rw [h1, Algebra.smul_def]
      have hpow : z ^ d = z ^ (d - k) * z ^ k := by rw [← pow_add, Nat.sub_add_cancel hkd]
      rw [hpow]
      have hzk : z ^ k ≠ 0 := pow_ne_zero k hz
      field_simp [hzk]
    refine ⟨Q, ?_, fun z hz hQz => ?_⟩
    · rw [heval α hα_ne, ← hβ_eq, minpoly.aeval, mul_zero]
    · rw [heval z hz] at hQz
      have hPz : Polynomial.aeval (z + z⁻¹) P = 0 :=
        (mul_eq_zero.mp hQz).resolve_left (pow_ne_zero d hz)
      exact Polynomial.mem_rootSet.mpr ⟨minpoly.ne_zero htr.isAlgebraic.isIntegral, hPz⟩
  rcases hQ with ⟨Q, hQα, hQimp⟩
  have hw_ne : w ≠ 0 := by
    intro h0
    have h0root : Polynomial.aeval (0 : ℂ) (minpoly ℚ α) = 0 := by
      have hw0 := (Polynomial.mem_rootSet.mp hw).right
      rwa [h0] at hw0
    have hc0 : (minpoly ℚ α).coeff 0 = 0 := by
      have h1 : (algebraMap ℚ ℂ) ((minpoly ℚ α).coeff 0) = 0 := by
        simpa [Polynomial.aeval_def, Polynomial.eval₂_at_zero] using h0root
      exact (algebraMap ℚ ℂ).injective (by simpa using h1)
    have hX : Polynomial.X ∣ minpoly ℚ α := by
      simpa using Polynomial.dvd_iff_isRoot.mpr
        (show Polynomial.IsRoot (minpoly ℚ α) 0 by
          rw [Polynomial.IsRoot.def, ← Polynomial.coeff_zero_eq_eval_zero]; exact hc0)
    have hirr := minpoly.irreducible hα_alg.isIntegral
    rcases hirr.dvd_iff.mp hX with hunit | hassoc
    · exact Polynomial.not_isUnit_X hunit
    · have hXeq : minpoly ℚ α = Polynomial.X :=
        Polynomial.eq_of_monic_of_associated (minpoly.monic hα_alg.isIntegral)
          Polynomial.monic_X hassoc
      have := minpoly.aeval ℚ α
      rw [hXeq] at this
      exact hα_ne (by simpa using this)
  have hQw : Polynomial.aeval w Q = 0 := by
    have hdvd : minpoly ℚ α ∣ Q := minpoly.dvd ℚ α hQα
    rcases hdvd with ⟨R, hR⟩
    rw [hR, map_mul, (Polynomial.mem_rootSet.mp hw).right, zero_mul]
  have hmem_sum : w + w⁻¹ ∈ (minpoly ℚ β).rootSet ℂ := hQimp w hw_ne hQw
  have him : (w + w⁻¹).im = 0 := htr.conj_im_eq_zero hmem_sum
  have hle2 : ‖w + w⁻¹‖ ≤ 2 := le_trans (norm_le_house htr.isAlgebraic hmem_sum) hho
  have him_eq : w.im * (1 - (‖w‖ ^ 2)⁻¹) = 0 := by
    have hinv_im : (w⁻¹).im = -w.im / ‖w‖ ^ 2 := by
      rw [Complex.inv_im, Complex.normSq_eq_norm_sq]
    rw [Complex.add_im, hinv_im] at him
    linarith [show w.im * (1 - (‖w‖ ^ 2)⁻¹) = w.im + -w.im / ‖w‖ ^ 2 by ring]
  rcases mul_eq_zero.mp him_eq with hwim | hnorm1
  · have hwreal : w = (w.re : ℂ) := Complex.ext rfl (by simp [hwim])
    have hre_ne : w.re ≠ 0 := by intro h; exact hw_ne (by rw [hwreal, h]; simp)
    set r : ℝ := w.re
    have hsum_norm : ‖w + w⁻¹‖ = |r| + |r|⁻¹ := by
      rw [hwreal, ← Complex.ofReal_inv, ← Complex.ofReal_add, Complex.norm_real,
        Real.norm_eq_abs]
      rcases lt_or_gt_of_ne hre_ne with hlt | hgt
      · rw [abs_of_neg (by nlinarith [inv_neg''.mpr hlt]), abs_of_neg hlt, inv_neg]; ring
      · rw [abs_of_pos (by positivity), abs_of_pos hgt]
    rw [hsum_norm] at hle2
    have hsq : (|r| - 1) ^ 2 ≤ 0 := by
      have habs : 0 < |r| := abs_pos.mpr hre_ne
      have : |r| * (|r| + |r|⁻¹) ≤ |r| * 2 :=
        mul_le_mul_of_nonneg_left hle2 habs.le
      rw [mul_add, mul_inv_cancel₀ habs.ne'] at this
      nlinarith
    have habs1 : |r| = 1 := by nlinarith [sq_nonneg (|r| - 1)]
    rw [hwreal, Complex.norm_real, Real.norm_eq_abs, habs1]
  · have hsq1 : ‖w‖ ^ 2 = 1 := by
      have : (‖w‖ ^ 2)⁻¹ = 1 := by linarith
      exact inv_eq_one.mp this
    nlinarith [norm_nonneg w]

/-- **Example 2.0.4** (first part). If `β` is a totally real algebraic integer with
`house β ≤ 2`, then `β = α + α⁻¹` for some root of unity `α`. The proof applies Kronecker's
theorem to a root `α` of `X² - β X + 1`. -/
theorem exists_rootOfUnity_add_inv_of_house_le_two {β : ℂ} (hint : IsIntegral ℤ β)
    (htr : IsTotallyReal β) (hho : house β ≤ 2) :
    ∃ α : ℂ, IsRootOfUnity α ∧ β = α + α⁻¹ := by
  have hdisc : ∃ α : ℂ, α ^ 2 - β * α + 1 = 0 := by
    let p : ℂ[X] := Polynomial.X ^ 2 - Polynomial.C β * Polynomial.X + 1
    have hdeg : p.degree ≠ 0 := by
      have h2 : p.natDegree = 2 := by
        have : p = Polynomial.X ^ 2 + (-(Polynomial.C β * Polynomial.X) + 1) := by ring
        rw [this, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
        · simp
        · have hle1 : (-(Polynomial.C β * Polynomial.X) + 1).natDegree ≤ 1 := by
            apply le_trans (Polynomial.natDegree_add_le _ _)
            simp only [Polynomial.natDegree_neg, Polynomial.natDegree_one, max_le_iff,
              Nat.zero_le, and_true]
            exact le_trans Polynomial.natDegree_mul_le (by simp)
          have h2eq : (Polynomial.X ^ 2 : ℂ[X]).natDegree = 2 := by simp
          omega
      rw [Polynomial.degree_eq_natDegree (by intro h0; rw [h0] at h2; simp at h2), h2]
      simp
    obtain ⟨α, hα⟩ := IsAlgClosed.exists_root p hdeg
    exact ⟨α, by simpa [p, Polynomial.IsRoot] using hα⟩
  rcases hdisc with ⟨α, hαeq⟩
  have hα_ne : α ≠ 0 := by
    intro h0; rw [h0] at hαeq; norm_num at hαeq
  have hβ_eq : β = α + α⁻¹ := by
    have : α * (α + α⁻¹) = α * β := by
      rw [mul_add, mul_inv_cancel₀ hα_ne]
      linear_combination hαeq
    exact (mul_left_cancel₀ hα_ne this).symm
  have hα_int : IsIntegral ℤ α := by
    let A := Algebra.adjoin ℤ ({β} : Set ℂ)
    have hα_over : IsIntegral A α := by
      let b0 : A := ⟨β, Algebra.subset_adjoin rfl⟩
      refine ⟨Polynomial.X ^ 2 - Polynomial.C b0 * Polynomial.X + 1, ?_, ?_⟩
      · have hmon : (Polynomial.X ^ 2 + (-(Polynomial.C b0 * Polynomial.X) + 1) : A[X]).Monic := by
          apply Polynomial.monic_of_natDegree_le_of_coeff_eq_one 2
          · apply le_trans (Polynomial.natDegree_add_le _ _)
            simp only [Polynomial.natDegree_X_pow, max_le_iff, le_refl, true_and]
            apply le_trans (Polynomial.natDegree_add_le _ _)
            simp only [Polynomial.natDegree_neg, Polynomial.natDegree_one, max_le_iff,
              Nat.zero_le, and_true]
            exact le_trans Polynomial.natDegree_mul_le (by simp)
          · simp [Polynomial.coeff_one]
        convert hmon using 1; ring
      · simp [b0, hαeq]
    have hsub : Algebra.IsIntegral ℤ A :=
      Algebra.IsIntegral.adjoin (by rintro x (rfl : x = β); exact hint)
    exact isIntegral_trans (R := ℤ) (A := A) (B := ℂ) (x := α) hα_over
  have hnorm_le := kronecker_conjugate_norm_le_one htr hho hα_ne hβ_eq hα_int
  have hM1 : TauCeti.mahlerMeasure α = 1 :=
    (PaperLib.NumberField.kronecker_mahlerMeasure_eq_one_iff_forall_conjugate_norm_le_one
      hα_int hα_ne).mpr hnorm_le
  have hroot : IsRootOfUnity α :=
    isRootOfUnity_iff.mpr
      ((PaperLib.NumberField.kronecker_mahlerMeasure_eq_one_iff hα_int hα_ne).mp hM1)
  exact ⟨α, hroot, hβ_eq⟩

/-- If `x ∈ [0, 2π]` is at distance at least `θ` from `0`, `π` and `2π`, then
`|cos x| ≤ cos θ`. -/
private lemma abs_cos_le_of_gap {x θ : ℝ} (hθ0 : 0 ≤ θ) (hθpi : θ ≤ Real.pi / 2)
    (hrange : θ ≤ x ∧ x ≤ Real.pi - θ ∨ Real.pi + θ ≤ x ∧ x ≤ 2 * Real.pi - θ) :
    |Real.cos x| ≤ Real.cos θ := by
  rcases hrange with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [abs_le]
    constructor
    · have : Real.cos (Real.pi - θ) ≤ Real.cos x :=
        Real.strictAntiOn_cos.antitoneOn ⟨by linarith, by linarith⟩
          ⟨by linarith, by linarith⟩ h2
      rwa [Real.cos_pi_sub] at this
    · exact Real.strictAntiOn_cos.antitoneOn ⟨hθ0, by linarith⟩
        ⟨by linarith, by linarith⟩ h1
  · rw [abs_le]
    have hcos2 : Real.cos x = Real.cos (2 * Real.pi - x) := by rw [Real.cos_two_pi_sub]
    rw [hcos2]
    constructor
    · have : Real.cos (Real.pi - θ) ≤ Real.cos (2 * Real.pi - x) :=
        Real.strictAntiOn_cos.antitoneOn ⟨by linarith, by linarith⟩
          ⟨by linarith, by linarith⟩ (by linarith)
      rwa [Real.cos_pi_sub] at this
    · exact Real.strictAntiOn_cos.antitoneOn ⟨hθ0, by linarith⟩
        ⟨by linarith, by linarith⟩ (by linarith)

/-- For a primitive `d`-th root of unity `α`, the house of `α + α⁻¹` is the maximum of
`|2 cos(2πv/d)|` over the residues `v` coprime to `d`. -/
private lemma kronecker_house_eq_sup_cos {β α : ℂ} {d : ℕ} [NeZero d] (hd_pos : 0 < d)
    (hprim : IsPrimitiveRoot α d) (hβ_eq : β = α + α⁻¹)
    (hβ_mem : β ∈ Complex.cyclotomicIntermediateField d) :
    house β = Finset.univ.sup' Finset.univ_nonempty
      (fun v : (ZMod d)ˣ => |2 * Real.cos (2 * Real.pi * (v : ZMod d).val / d)|) := by
  have hprim_zeta : IsPrimitiveRoot (zeta d) d := isPrimitiveRoot_zeta hd_pos
  obtain ⟨r, -, hα_eq⟩ := hprim_zeta.eq_pow_of_pow_eq_one hprim.pow_eq_one
  have hr_cop : Nat.Coprime r d :=
    (hprim_zeta.pow_iff_coprime hd_pos r).mp (by rwa [hα_eq])
  have hσβ : ∀ u : (ZMod d)ˣ,
      ‖Complex.cyclotomicRingHom d u β‖ =
      |2 * Real.cos (2 * Real.pi *
        ((u * ZMod.unitOfCoprime r hr_cop : (ZMod d)ˣ) : ZMod d).val / d)| := by
    intro u
    have hζu : Complex.cyclotomicRingHom d u (zeta d) = zeta d ^ ((u : ZMod d).val) := by
      rw [Complex.cyclotomicRingHom_apply,
        Complex.cyclotomicRingEquiv_coe d u ⟨zeta d, zeta_mem_cyclotomicIntermediateField⟩]
      have := Complex.cyclotomicSubfieldAut_apply_of_pow_eq_one u
        (x := ⟨zeta d, zeta_mem_cyclotomicIntermediateField⟩)
        (by ext; exact zeta_pow_self d)
      simpa using congr_arg Subtype.val this
    have hαu : Complex.cyclotomicRingHom d u α =
        zeta d ^ (((u * ZMod.unitOfCoprime r hr_cop : (ZMod d)ˣ) : ZMod d).val) := by
      rw [← hα_eq, map_pow, hζu, ← pow_mul]
      have hmod : (u : ZMod d).val * r ≡
          ((u * ZMod.unitOfCoprime r hr_cop : (ZMod d)ˣ) : ZMod d).val [MOD d] := by
        rw [← ZMod.natCast_eq_natCast_iff]; simp
      have hpow_mod : ∀ k : ℕ, zeta d ^ k = zeta d ^ (k % d) := by
        intro k
        conv_lhs => rw [← Nat.mod_add_div k d]
        rw [pow_add, pow_mul, zeta_pow_self, one_pow, mul_one]
      rw [hpow_mod ((u : ZMod d).val * r),
        hpow_mod ((u * ZMod.unitOfCoprime r hr_cop : (ZMod d)ˣ) : ZMod d).val, hmod]
    have hinvu : Complex.cyclotomicRingHom d u α⁻¹ =
        (zeta d ^ (((u * ZMod.unitOfCoprime r hr_cop : (ZMod d)ˣ) : ZMod d).val))⁻¹ := by
      rw [map_inv₀, hαu]
    rw [hβ_eq, map_add, hαu, hinvu]
    have hadd := zeta_add_inv_eq_two_cos hd_pos
      (((u * ZMod.unitOfCoprime r hr_cop : (ZMod d)ˣ) : ZMod d).val : ℤ)
    rw [zpow_natCast, zpow_neg, zpow_natCast] at hadd
    rw [hadd]
    have hreal : (2 * Real.cos (2 * Real.pi *
        (((u * ZMod.unitOfCoprime r hr_cop : (ZMod d)ˣ) : ZMod d).val : ℤ) / d) : ℂ) =
        ((2 * Real.cos (2 * Real.pi *
          (((u * ZMod.unitOfCoprime r hr_cop : (ZMod d)ˣ) : ZMod d).val : ℝ) / d)
          : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hreal, Complex.norm_real, Real.norm_eq_abs]
  rw [house_eq_sup_cyclotomic hβ_mem]
  apply le_antisymm
  · rw [Finset.sup'_le_iff]
    intro u _
    rw [hσβ u]
    exact Finset.le_sup' (f := fun v : (ZMod d)ˣ =>
      |2 * Real.cos (2 * Real.pi * (v : ZMod d).val / d)|)
      (Finset.mem_univ (u * ZMod.unitOfCoprime r hr_cop))
  · rw [Finset.sup'_le_iff]
    intro v _
    let u := v * (ZMod.unitOfCoprime r hr_cop)⁻¹
    have h1 := hσβ u
    have hu_eq : u * ZMod.unitOfCoprime r hr_cop = v := by simp [u, mul_assoc]
    rw [hu_eq] at h1
    rw [← h1]
    exact Finset.le_sup' (f := fun w : (ZMod d)ˣ => ‖Complex.cyclotomicRingHom d w β‖)
      (Finset.mem_univ u)

/-- For odd `d ≥ 3`, the maximum of `|2 cos(2πv/d)|` over `v` coprime to `d` is `2 cos(π/d)`. -/
private lemma kronecker_sup_cos_odd {d : ℕ} [NeZero d] (hd3 : 3 ≤ d) (hodd : d % 2 = 1) :
    Finset.univ.sup' Finset.univ_nonempty
      (fun v : (ZMod d)ˣ => |2 * Real.cos (2 * Real.pi * (v : ZMod d).val / d)|) =
    2 * Real.cos (Real.pi / d) := by
  have hd_pos : 0 < d := by omega
  apply le_antisymm
  · rw [Finset.sup'_le_iff]
    intro v _
    have hvcop : Nat.Coprime (v : ZMod d).val d := ZMod.val_coe_unit_coprime v
    have hvpos : 1 ≤ (v : ZMod d).val := by
      by_contra h0
      have hv0 : (v : ZMod d).val = 0 := by omega
      rw [hv0, Nat.coprime_zero_left] at hvcop; omega
    have hvlt : (v : ZMod d).val + 1 ≤ d := (v : ZMod d).val_lt
    have hposd : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    gcongr
    apply abs_cos_le_of_gap (by positivity)
      (div_le_div_of_nonneg_left Real.pi_nonneg (by norm_num)
        (by exact_mod_cast (by omega : 2 ≤ d)))
    by_cases hhalf : 2 * (v : ZMod d).val < d
    · left
      have hle : 2 * (v : ZMod d).val + 1 ≤ d := by omega
      have hv1 : (1 : ℝ) ≤ (v : ZMod d).val := by exact_mod_cast hvpos
      have hleR : 2 * ((v : ZMod d).val : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast hle
      refine ⟨by rw [div_le_div_iff_of_pos_right hposd]; nlinarith [Real.pi_pos], ?_⟩
      rw [show Real.pi - Real.pi / d = Real.pi * ((d : ℝ) - 1) / d by field_simp [hposd.ne'],
        div_le_div_iff_of_pos_right hposd]
      nlinarith [Real.pi_pos]
    · right
      have hge : d + 1 ≤ 2 * (v : ZMod d).val := by omega
      have hgeR : (d : ℝ) + 1 ≤ 2 * ((v : ZMod d).val : ℝ) := by exact_mod_cast hge
      have hltR : ((v : ZMod d).val : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast hvlt
      constructor
      · rw [show Real.pi + Real.pi / d = Real.pi * ((d : ℝ) + 1) / d by
          field_simp [hposd.ne'], div_le_div_iff_of_pos_right hposd]
        nlinarith [Real.pi_pos]
      · rw [show 2 * Real.pi - Real.pi / d = Real.pi * (2 * (d : ℝ) - 1) / d by
          field_simp [hposd.ne'], div_le_div_iff_of_pos_right hposd]
        nlinarith [Real.pi_pos]
  · have hkcop : Nat.Coprime ((d - 1) / 2) d := by
      rw [Nat.coprime_iff_gcd_eq_one]
      have h1 : Nat.gcd ((d - 1) / 2) d ∣ 2 * ((d - 1) / 2) :=
        dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) 2
      have h3 : Nat.gcd ((d - 1) / 2) d ∣ 1 := by
        have := Nat.dvd_sub (Nat.gcd_dvd_right ((d - 1) / 2) d) h1
        rwa [show d - 2 * ((d - 1) / 2) = 1 by omega] at this
      exact Nat.dvd_one.mp h3
    let v₀ : (ZMod d)ˣ := ZMod.unitOfCoprime ((d - 1) / 2) hkcop
    have hv₀ : |2 * Real.cos (2 * Real.pi * (v₀ : ZMod d).val / d)| =
        2 * Real.cos (Real.pi / d) := by
      have hval : (v₀ : ZMod d).val = (d - 1) / 2 := by
        simp only [v₀, ZMod.coe_unitOfCoprime]; exact ZMod.val_natCast_of_lt (by omega)
      rw [hval]
      have hposd : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
      have hang : 2 * Real.pi * (((d - 1) / 2 : ℕ) : ℝ) / d = Real.pi - Real.pi / d := by
        have hcast : (2 : ℝ) * (((d - 1) / 2 : ℕ) : ℝ) + 1 = (d : ℝ) := by
          exact_mod_cast (by omega : 2 * ((d - 1) / 2) + 1 = d)
        field_simp [hposd.ne']; nlinarith
      rw [hang, Real.cos_pi_sub, mul_neg, abs_neg, abs_of_nonneg]
      have hcos_nonneg : 0 ≤ Real.cos (Real.pi / d) :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [div_pos Real.pi_pos hposd, Real.pi_pos],
          div_le_div_of_nonneg_left Real.pi_nonneg (by norm_num)
            (by exact_mod_cast (by omega : 2 ≤ d))⟩
      linarith
    rw [← hv₀]
    exact Finset.le_sup' (f := fun v : (ZMod d)ˣ =>
      |2 * Real.cos (2 * Real.pi * (v : ZMod d).val / d)|) (Finset.mem_univ v₀)

/-- For even `d ≥ 4`, the maximum of `|2 cos(2πv/d)|` over `v` coprime to `d` is
`2 cos(π/(d/2))`. -/
private lemma kronecker_sup_cos_even {d : ℕ} [NeZero d] (hd3 : 3 ≤ d) (heven : d % 2 ≠ 1) :
    Finset.univ.sup' Finset.univ_nonempty
      (fun v : (ZMod d)ˣ => |2 * Real.cos (2 * Real.pi * (v : ZMod d).val / d)|) =
    2 * Real.cos (Real.pi / (d / 2 : ℕ)) := by
  let m := d / 2
  have hd2m : d = 2 * m := by omega
  have hm2 : 2 ≤ m := by omega
  have hposm : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hdmR : (d : ℝ) = 2 * (m : ℝ) := by exact_mod_cast hd2m
  apply le_antisymm
  · rw [Finset.sup'_le_iff]
    intro v _
    have hvcop : Nat.Coprime (v : ZMod d).val d := ZMod.val_coe_unit_coprime v
    have hvpos : 1 ≤ (v : ZMod d).val := by
      by_contra h0
      have hv0 : (v : ZMod d).val = 0 := by omega
      rw [hv0, Nat.coprime_zero_left] at hvcop; omega
    have hvlt : (v : ZMod d).val + 1 ≤ d := (v : ZMod d).val_lt
    have hv_ne_m : (v : ZMod d).val ≠ m := by
      intro hvm
      rw [hvm, hd2m, Nat.coprime_mul_iff_right] at hvcop
      have hm1 : m = 1 := by have := hvcop.right.gcd_eq_one; rwa [Nat.gcd_self] at this
      omega
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    gcongr
    apply abs_cos_le_of_gap (by positivity)
      (div_le_div_of_nonneg_left Real.pi_nonneg (by norm_num) (by exact_mod_cast hm2))
    rw [hdmR, show 2 * Real.pi * ((v : ZMod d).val : ℝ) / (2 * (m : ℝ)) =
      Real.pi * ((v : ZMod d).val : ℝ) / (m : ℝ) by ring]
    by_cases hltm : (v : ZMod d).val < m
    · left
      have hv1 : (1 : ℝ) ≤ (v : ZMod d).val := by exact_mod_cast hvpos
      have hleR : ((v : ZMod d).val : ℝ) + 1 ≤ (m : ℝ) := by
        exact_mod_cast (by omega : (v : ZMod d).val + 1 ≤ m)
      refine ⟨by rw [div_le_div_iff_of_pos_right hposm]; nlinarith [Real.pi_pos], ?_⟩
      rw [show Real.pi - Real.pi / (m : ℝ) = Real.pi * ((m : ℝ) - 1) / (m : ℝ) by
        field_simp [hposm.ne'], div_le_div_iff_of_pos_right hposm]
      nlinarith [Real.pi_pos]
    · right
      have hgeR : (m : ℝ) + 1 ≤ ((v : ZMod d).val : ℝ) := by
        exact_mod_cast (by omega : m + 1 ≤ (v : ZMod d).val)
      have hleR : ((v : ZMod d).val : ℝ) + 1 ≤ 2 * (m : ℝ) := by
        exact_mod_cast (by omega : (v : ZMod d).val + 1 ≤ 2 * m)
      constructor
      · rw [show Real.pi + Real.pi / (m : ℝ) = Real.pi * ((m : ℝ) + 1) / (m : ℝ) by
          field_simp [hposm.ne'], div_le_div_iff_of_pos_right hposm]
        nlinarith [Real.pi_pos]
      · rw [show 2 * Real.pi - Real.pi / (m : ℝ) = Real.pi * (2 * (m : ℝ) - 1) / (m : ℝ) by
          field_simp [hposm.ne'], div_le_div_iff_of_pos_right hposm]
        nlinarith [Real.pi_pos]
  · have hv1 : |2 * Real.cos (2 * Real.pi * ((1 : (ZMod d)ˣ) : ZMod d).val / d)| =
        2 * Real.cos (Real.pi / m) := by
      have hval : ((1 : (ZMod d)ˣ) : ZMod d).val = 1 := by
        simp [ZMod.val_one'' (by omega : d ≠ 1)]
      rw [hval, hdmR]
      have hang : 2 * Real.pi * ((1 : ℕ) : ℝ) / (2 * (m : ℝ)) = Real.pi / (m : ℝ) := by
        push_cast; ring
      rw [hang, abs_of_nonneg]
      have hcos_nonneg : 0 ≤ Real.cos (Real.pi / m) :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [div_pos Real.pi_pos hposm, Real.pi_pos],
          div_le_div_of_nonneg_left Real.pi_nonneg (by norm_num) (by exact_mod_cast hm2)⟩
      linarith
    rw [← hv1]
    exact Finset.le_sup' (f := fun v : (ZMod d)ˣ =>
      |2 * Real.cos (2 * Real.pi * (v : ZMod d).val / d)|) (Finset.mem_univ 1)

/-- **Example 2.0.4** (second part). If `β` is a totally real algebraic integer with
`house β ≤ 2`, then either `house β = 2` or `house β = 2 cos(π/n)` for some integer `n ≥ 2`.
The paper states only the second alternative; the first is needed for `β = ±2`, see
`house_two_ne_two_cos_pi_div`. -/
theorem house_le_two_cases {β : ℂ} (hint : IsIntegral ℤ β) (htr : IsTotallyReal β)
    (hho : house β ≤ 2) :
    house β = 2 ∨ ∃ n : ℕ, 2 ≤ n ∧ house β = 2 * Real.cos (Real.pi / n) := by
  obtain ⟨α, hα, hβ_eq⟩ := exists_rootOfUnity_add_inv_of_house_le_two hint htr hho
  rcases isRootOfUnity_iff.mp hα with ⟨m, hm, hpow⟩
  have horder_pos : 0 < orderOf α := (isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm, hpow⟩).orderOf_pos
  let d := orderOf α
  have hprim : IsPrimitiveRoot α d := IsPrimitiveRoot.orderOf α
  have : NeZero d := ⟨horder_pos.ne'⟩
  have hα_mem : α ∈ Complex.cyclotomicIntermediateField d :=
    Complex.mem_cyclotomicIntermediateField_of_pow_eq_one hprim.pow_eq_one
  have hβ_mem : β ∈ Complex.cyclotomicIntermediateField d := by
    rw [hβ_eq]; exact add_mem hα_mem (inv_mem hα_mem)
  by_cases hd1 : d = 1
  · left
    have hα1 : α = 1 := by simpa [d, hd1] using hprim.pow_eq_one
    have hβ2 : β = 2 := by rw [hβ_eq, hα1]; norm_num
    rw [hβ2, house_two]
  · by_cases hd2 : d = 2
    · left
      have hαm1 : α = -1 := by
        have hsq : α ^ 2 = 1 := by simpa [d, hd2] using hprim.pow_eq_one
        have hne1 : α ≠ 1 := by
          intro h1
          have hd1' : d = 1 := by simp [d, h1]
          exact hd1 hd1'
        exact (sq_eq_one_iff.mp hsq).resolve_left hne1
      have hβm2 : β = -2 := by rw [hβ_eq, hαm1]; norm_num
      rw [hβm2, house_neg_two]
    · have hd3 : 3 ≤ d := by omega
      have hho_eq := kronecker_house_eq_sup_cos horder_pos hprim hβ_eq hβ_mem
      right
      by_cases hodd : d % 2 = 1
      · exact ⟨d, by omega, hho_eq.trans (kronecker_sup_cos_odd hd3 hodd)⟩
      · exact ⟨d / 2, by omega, hho_eq.trans (kronecker_sup_cos_even hd3 hodd)⟩

/-- The boundary case of Example 2.0.4 and of the first assertion of Theorem 1.0.5: the totally
real cyclotomic integer `β = 2` has `house β = 2 ≤ 2`, but `2 ≠ 2 cos(π/n)` for every nonzero
integer `n`. So the conclusion "`house β = 2 cos(π/n)` for some integer `n`" of the paper has
to be read as allowing the limiting value `2`. -/
theorem house_two_ne_two_cos_pi_div (n : ℤ) (hn : n ≠ 0) :
    house (2 : ℂ) ≠ 2 * Real.cos (Real.pi / (n : ℝ)) := by
  rw [house_two]
  intro heq
  have hcos1 : Real.cos (Real.pi / (n : ℝ)) = 1 := by linarith
  have habs_ge : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
  have hpi_abs : 0 < Real.pi / |(n : ℝ)| ∧ Real.pi / |(n : ℝ)| ≤ Real.pi := by
    refine ⟨div_pos Real.pi_pos (by linarith), ?_⟩
    exact div_le_self Real.pi_nonneg habs_ge
  have hcos_abs : Real.cos (Real.pi / |(n : ℝ)|) = 1 := by
    rcases lt_or_gt_of_ne (Int.cast_ne_zero.mpr hn : (n : ℝ) ≠ 0) with hlt | hgt
    · rw [abs_of_neg hlt, div_neg, Real.cos_neg]; exact hcos1
    · rw [abs_of_pos hgt]; exact hcos1
  have hlt1 : Real.cos (Real.pi / |(n : ℝ)|) < Real.cos 0 :=
    Real.strictAntiOn_cos ⟨le_refl 0, Real.pi_nonneg⟩ ⟨hpi_abs.left.le, hpi_abs.right⟩ hpi_abs.left
  rw [Real.cos_zero, hcos_abs] at hlt1
  exact lt_irrefl 1 hlt1

/-- **Example 2.0.4 for real cyclotomic integers** (the arithmetic content of Lemma 3.0.8 and
of the first assertion of Theorem 1.0.5): if `β` is a real cyclotomic integer with
`house β ≤ 2`, then `house β = 2` or `house β = 2 cos(π/n)` for some integer `n ≥ 2`. -/
theorem house_eq_two_or_two_cos_of_le_two {β : ℂ} (hcyc : IsCyclotomicInt β) (hreal : β.im = 0)
    (hho : house β ≤ 2) :
    house β = 2 ∨ ∃ n : ℕ, 2 ≤ n ∧ house β = 2 * Real.cos (Real.pi / n) := by
  obtain ⟨n, hn, hmem⟩ := hcyc.exists_mem_cyclotomic
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  exact house_le_two_cases hcyc.isIntegral
    (isTotallyReal_of_mem_cyclotomic_of_im_zero hmem hreal) hho

end Papers.arxiv_1004_0665
