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
public import Papers.arxiv_1004_0665.CyclotomicInteger.AbelianOverRat
public import Papers.arxiv_1004_0665.Graph.Extension
public import Papers.arxiv_1004_0665.Graph.SmithRepeat
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Papers.arxiv_1004_0665.Graph.TraceMann
import Papers.arxiv_1004_0665.Discreteness.Loxton
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.FieldTheory.Normal.Closure

/-!
# Scaled Chebyshev polynomials and the spectral gap above `2`

This file contains two preliminaries for the proof of Theorem 11.0.1 of Calegari, Morrison and
Snyder, *Cyclotomic integers, fusion categories, and subfactors* (arXiv:1004.0665v2): the scaled
Chebyshev polynomials `Φ_m` of Definition 11.0.3, characterised by
`Φ_m(t + t⁻¹) = t ^ m + t ^ (-m)`, and Lemma 10.1.2(4), which says that for large `m` the
eigenvalues of `extendGraph Γ v m` of absolute value greater than `2` are bounded away from `2`.

## Main definitions

* `scaledChebyshev m`: the polynomial `Φ_m ∈ ℤ[X]` of Definition 11.0.3, defined by `Φ_0 = 2`,
  `Φ_1 = X` and `Φ_{m+2} = X * Φ_{m+1} - Φ_m`.
* `realQuadRoot x`: the root `(x + √(x ^ 2 - 4)) / 2` of `t + t⁻¹ = x`, for real `x ≥ 2`.

## Main results

* `aeval_scaledChebyshev_add_inv`: `Φ_m(t + t⁻¹) = t ^ m + t ^ (-m)` for nonzero `t` in a field.
* `abs_aeval_scaledChebyshev_le_two`: `|Φ_m(x)| ≤ 2` for real `|x| ≤ 2`.
* `exists_comp_X_sq_scaledChebyshev_two_mul`: `Φ_{2k}` is a polynomial in `X ^ 2`
  (Remark 11.0.4).
* `aeval_scaledChebyshev_mono`, `abs_aeval_scaledChebyshev_le_of_abs_le`: `Φ_m` is monotone on
  `[2, ∞)`, and `|Φ_m(x)| ≤ Φ_m(B)` for `|x| ≤ B` with `B ≥ 2`.
* `tendsto_aeval_scaledChebyshev_two_mul`: `Φ_{2k}(α) → ∞` as `k → ∞`, for real `α > 2`.
* `exists_gap_gt_two`: there are `M₀` and `α > 2` such that for `m ≥ M₀` every eigenvalue `λ` of
  `extendGraph Γ v m` with `|λ| > 2` satisfies `|λ| ≥ α` (Lemma 10.1.2(4)).

## Implementation notes

* `scaledChebyshev m` satisfies the same recurrence and initial values as Mathlib's rescaled
  Chebyshev polynomial `Polynomial.Chebyshev.C ℤ m` (indexed there by `ℤ`), so the two agree for
  natural `m`. The results here are proved directly from the recurrence and do not use the
  Mathlib definition.
* `exists_gap_gt_two` is proved from interlacing (Lemma 10.1.2(1)) and the bound `2 * |V|` on
  the number of eigenvalues outside `[-2, 2]` (Lemma 10.1.2(2)): for each `k < 2 * |V|` the
  `k`-th largest eigenvalue and the negative of the `k`-th smallest are monotone in `m`, so once
  one of them exceeds `2` it stays above its value at that moment.

## References

* F. Calegari, S. Morrison, N. Snyder, *Cyclotomic integers, fusion categories, and subfactors*,
  Comm. Math. Phys. 303 (2011), Sections 10.1 and 11.
-/

public section

open scoped BigOperators ComplexConjugate Matrix Polynomial Real
open Complex Matrix Polynomial SimpleGraph

namespace Papers.arxiv_1004_0665

/-! ### The scaled Chebyshev polynomials `Φ_m` -/

/-- **Definition 11.0.3.** The scaled Chebyshev polynomial `Φ_m ∈ ℤ[X]`, defined by `Φ_0 = 2`,
`Φ_1 = X` and `Φ_{m+2} = X * Φ_{m+1} - Φ_m`. The paper defines it by the property
`Φ_m(t + t⁻¹) = t ^ m + t ^ (-m)`, which is `aeval_scaledChebyshev_add_inv`. It agrees with
Mathlib's `Polynomial.Chebyshev.C ℤ m`. -/
noncomputable def scaledChebyshev : ℕ → ℤ[X]
  | 0 => 2
  | 1 => Polynomial.X
  | m + 2 => Polynomial.X * scaledChebyshev (m + 1) - scaledChebyshev m

lemma scaledChebyshev_zero : scaledChebyshev 0 = 2 := by rfl

lemma scaledChebyshev_one : scaledChebyshev 1 = Polynomial.X := by rfl

lemma scaledChebyshev_add_two (m : ℕ) :
    scaledChebyshev (m + 2) = Polynomial.X * scaledChebyshev (m + 1) - scaledChebyshev m := by rfl

/-- The defining property of Definition 11.0.3: `Φ_m(t + t⁻¹) = t ^ m + t ^ (-m)` for every nonzero
`t` in a field. -/
theorem aeval_scaledChebyshev_add_inv {K : Type*} [Field K] [Algebra ℤ K] (m : ℕ) {t : K}
    (ht : t ≠ 0) :
    Polynomial.aeval (t + t⁻¹) (scaledChebyshev m) = t ^ m + (t⁻¹) ^ m := by
  induction m using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp only [scaledChebyshev_zero, map_ofNat, pow_zero]; ring
    | 1 => simp [scaledChebyshev_one]
    | m + 2 =>
      rw [scaledChebyshev_add_two, map_sub, map_mul, Polynomial.aeval_X,
        ih (m + 1) (by omega), ih m (by omega)]
      have h1 : t⁻¹ * t ^ (m + 1) = t ^ m := by
        rw [pow_succ', ← mul_assoc, inv_mul_cancel₀ ht, one_mul]
      have h2 : t * (t⁻¹) ^ (m + 1) = (t⁻¹) ^ m := by
        rw [pow_succ', ← mul_assoc, mul_inv_cancel₀ ht, one_mul]
      calc (t + t⁻¹) * (t ^ (m + 1) + (t⁻¹) ^ (m + 1)) - (t ^ m + (t⁻¹) ^ m)
          = t * t ^ (m + 1) + t * (t⁻¹) ^ (m + 1) + t⁻¹ * t ^ (m + 1) +
              t⁻¹ * (t⁻¹) ^ (m + 1) - t ^ m - (t⁻¹) ^ m := by ring
        _ = t ^ (m + 2) + (t⁻¹) ^ m + t ^ m + (t⁻¹) ^ (m + 2) - t ^ m - (t⁻¹) ^ m := by
              rw [h1, h2, ← pow_succ', ← pow_succ']
        _ = t ^ (m + 2) + (t⁻¹) ^ (m + 2) := by ring

/-- Parity of `scaledChebyshev`: `Φ_m(-x) = (-1) ^ m * Φ_m(x)`. -/
lemma aeval_scaledChebyshev_neg {R : Type*} [CommRing R] [Algebra ℤ R] (m : ℕ) (x : R) :
    Polynomial.aeval (-x) (scaledChebyshev m) =
      (-1 : R) ^ m * Polynomial.aeval x (scaledChebyshev m) := by
  induction m using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp [scaledChebyshev_zero, map_ofNat]
    | 1 => simp [scaledChebyshev_one]
    | m + 2 =>
      rw [scaledChebyshev_add_two, map_sub, map_mul, Polynomial.aeval_X,
        map_sub, map_mul, Polynomial.aeval_X, ih (m + 1) (by omega), ih m (by omega)]
      ring

/-- For real `x` with `|x| ≤ 2` we have `|Φ_m(x)| ≤ 2`, and hence `Φ_m(x) ^ 2 ≤ 4`. -/
theorem abs_aeval_scaledChebyshev_le_two (m : ℕ) {x : ℝ} (hx : |x| ≤ 2) :
    |Polynomial.aeval x (scaledChebyshev m)| ≤ 2 := by
  have hx' : -1 ≤ x / 2 ∧ x / 2 ≤ 1 := by
    have h1 := abs_le.mp hx; constructor <;> linarith
  set θ : ℝ := Real.arccos (x / 2)
  have hcos : Real.cos θ = x / 2 := Real.cos_arccos hx'.left hx'.right
  set t : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  have ht0 : t ≠ 0 := Complex.exp_ne_zero _
  have ht_norm : ‖t‖ = 1 := by simp [t]
  have ht_inv : t⁻¹ = Complex.exp (-(θ : ℂ) * Complex.I) := by
    rw [← Complex.exp_neg, neg_mul]
  have hsum : t + t⁻¹ = (x : ℂ) := by
    rw [ht_inv]
    have h2 : Complex.exp ((θ : ℂ) * Complex.I) + Complex.exp (-(θ : ℂ) * Complex.I) =
        2 * Complex.cos (θ : ℂ) := by
      rw [Complex.cos]; ring
    rw [show t = Complex.exp ((θ : ℂ) * Complex.I) from rfl, h2, ← Complex.ofReal_cos, hcos]
    push_cast; ring
  have heval_coe : (Polynomial.aeval x (scaledChebyshev m) : ℂ) =
      Polynomial.aeval (x : ℂ) (scaledChebyshev m) := by
    have h1 := Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom ℤ ℝ ℂ) x (scaledChebyshev m)
    simpa using h1.symm
  have hnorm : |Polynomial.aeval x (scaledChebyshev m)| =
      ‖Polynomial.aeval (x : ℂ) (scaledChebyshev m)‖ := by
    rw [← heval_coe, Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm, ← hsum, aeval_scaledChebyshev_add_inv m ht0]
  calc ‖t ^ m + (t⁻¹) ^ m‖
      ≤ ‖t ^ m‖ + ‖(t⁻¹) ^ m‖ := norm_add_le _ _
    _ = ‖t‖ ^ m + (‖t‖⁻¹) ^ m := by rw [norm_pow, norm_pow, norm_inv]
    _ = 2 := by rw [ht_norm]; norm_num

/-- `Φ_{2k}` is a polynomial in `X ^ 2`, and `Φ_{2k+1}` is `X` times a polynomial in `X ^ 2`. -/
private lemma exists_comp_X_sq_scaledChebyshev_both (k : ℕ) :
    (∃ Q : ℤ[X], scaledChebyshev (2 * k) = Q.comp (Polynomial.X ^ 2)) ∧
    (∃ R : ℤ[X], scaledChebyshev (2 * k + 1) = Polynomial.X * R.comp (Polynomial.X ^ 2)) := by
  induction k with
  | zero =>
    exact ⟨⟨Polynomial.C 2, by simp [scaledChebyshev_zero]⟩,
      ⟨1, by simp [scaledChebyshev_one]⟩⟩
  | succ k ih =>
    rcases ih with ⟨⟨Q, hQ⟩, ⟨R, hR⟩⟩
    have h2 : scaledChebyshev (2 * (k + 1)) = (Polynomial.X * R - Q).comp (Polynomial.X ^ 2) := by
      have hidx : 2 * (k + 1) = 2 * k + 2 := by omega
      rw [hidx, scaledChebyshev_add_two, hR, hQ]
      simp only [Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.X_comp]; ring
    have h3 : scaledChebyshev (2 * (k + 1) + 1) =
        Polynomial.X * ((Polynomial.X * R - Q) - R).comp (Polynomial.X ^ 2) := by
      have hidx1 : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
      have hidx2 : (2 * k + 1) + 1 = 2 * (k + 1) := by omega
      rw [hidx1, scaledChebyshev_add_two, hidx2, h2, hR]
      simp only [Polynomial.sub_comp]; ring
    exact ⟨⟨Polynomial.X * R - Q, h2⟩, ⟨(Polynomial.X * R - Q) - R, h3⟩⟩

/-- **Remark 11.0.4.** For even index, `Φ_{2k}` is an integer polynomial in `X ^ 2`. -/
theorem exists_comp_X_sq_scaledChebyshev_two_mul (k : ℕ) :
    ∃ Q : ℤ[X], scaledChebyshev (2 * k) = Q.comp (Polynomial.X ^ 2) :=
  (exists_comp_X_sq_scaledChebyshev_both k).left

/-- For real `x ≥ 2`, the root `r = (x + √(x ^ 2 - 4)) / 2 ≥ 1` of `r + r⁻¹ = x`. -/
noncomputable def realQuadRoot (x : ℝ) : ℝ :=
  (x + Real.sqrt (x ^ 2 - 4)) / 2

private lemma one_le_realQuadRoot {x : ℝ} (hx : 2 ≤ x) : 1 ≤ realQuadRoot x := by
  have hsq : 0 ≤ Real.sqrt (x ^ 2 - 4) := Real.sqrt_nonneg _
  unfold realQuadRoot; linarith

lemma one_lt_realQuadRoot {x : ℝ} (hx : 2 < x) : 1 < realQuadRoot x := by
  have hsq : 0 < Real.sqrt (x ^ 2 - 4) := Real.sqrt_pos.mpr (by nlinarith)
  unfold realQuadRoot; linarith

lemma realQuadRoot_add_inv {x : ℝ} (hx : 2 ≤ x) :
    realQuadRoot x + (realQuadRoot x)⁻¹ = x := by
  have hsq : Real.sqrt (x ^ 2 - 4) ^ 2 = x ^ 2 - 4 := Real.sq_sqrt (by nlinarith)
  have hprod : realQuadRoot x * ((x - Real.sqrt (x ^ 2 - 4)) / 2) = 1 := by
    unfold realQuadRoot; nlinarith
  rw [inv_eq_of_mul_eq_one_right hprod]; unfold realQuadRoot; ring

private lemma realQuadRoot_mono {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) :
    realQuadRoot x ≤ realQuadRoot y := by
  unfold realQuadRoot
  have h2 : Real.sqrt (x ^ 2 - 4) ≤ Real.sqrt (y ^ 2 - 4) := Real.sqrt_le_sqrt (by nlinarith)
  linarith

lemma realQuadRoot_strictMono {x y : ℝ} (hx : 2 ≤ x) (hxy : x < y) :
    realQuadRoot x < realQuadRoot y := by
  unfold realQuadRoot
  have h2 : Real.sqrt (x ^ 2 - 4) < Real.sqrt (y ^ 2 - 4) :=
    Real.sqrt_lt_sqrt (by nlinarith) (by nlinarith)
  linarith

private lemma add_inv_le_add_inv {r s : ℝ} (hr : 1 ≤ r) (hrs : r ≤ s) :
    r + r⁻¹ ≤ s + s⁻¹ := by
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hs0 : 0 < s := lt_of_lt_of_le hr0 hrs
  have hdiff : (s + s⁻¹) - (r + r⁻¹) = (s - r) * (r * s - 1) / (r * s) := by field_simp; ring
  have hnonneg : 0 ≤ (s - r) * (r * s - 1) / (r * s) :=
    div_nonneg (mul_nonneg (by linarith) (by nlinarith)) (mul_pos hr0 hs0).le
  linarith

/-- `Φ_m` is monotone on `[2, ∞)`. -/
theorem aeval_scaledChebyshev_mono (m : ℕ) {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) :
    Polynomial.aeval x (scaledChebyshev m) ≤ Polynomial.aeval y (scaledChebyshev m) := by
  have hr : 1 ≤ realQuadRoot x := one_le_realQuadRoot hx
  have hs : 1 ≤ realQuadRoot y := one_le_realQuadRoot (hx.trans hxy)
  rw [← realQuadRoot_add_inv hx, ← realQuadRoot_add_inv (hx.trans hxy),
    aeval_scaledChebyshev_add_inv m (lt_of_lt_of_le zero_lt_one hr).ne',
    aeval_scaledChebyshev_add_inv m (lt_of_lt_of_le zero_lt_one hs).ne', inv_pow, inv_pow]
  exact add_inv_le_add_inv (one_le_pow₀ hr)
    (pow_le_pow_left₀ (by linarith) (realQuadRoot_mono hx hxy) m)

/-- For real `x ≥ 2` we have `Φ_m(x) ≥ 2`. -/
lemma two_le_aeval_scaledChebyshev (m : ℕ) {x : ℝ} (hx : 2 ≤ x) :
    2 ≤ Polynomial.aeval x (scaledChebyshev m) := by
  have h2 : Polynomial.aeval (2 : ℝ) (scaledChebyshev m) = 2 := by
    have h1 := aeval_scaledChebyshev_add_inv (K := ℝ) m (t := 1) one_ne_zero
    norm_num at h1; exact h1
  rw [← h2]; exact aeval_scaledChebyshev_mono m le_rfl hx

/-- For `B ≥ 2` and `|x| ≤ B` we have `|Φ_m(x)| ≤ Φ_m(B)`. -/
lemma abs_aeval_scaledChebyshev_le_of_abs_le (m : ℕ) {x B : ℝ} (hB : 2 ≤ B) (hx : |x| ≤ B) :
    |Polynomial.aeval x (scaledChebyshev m)| ≤ Polynomial.aeval B (scaledChebyshev m) := by
  by_cases h2 : |x| ≤ 2
  · exact (abs_aeval_scaledChebyshev_le_two m h2).trans (two_le_aeval_scaledChebyshev m hB)
  · push Not at h2
    rcases le_or_gt 0 x with hx0 | hx0
    · have hge : 2 ≤ x := by rw [abs_of_nonneg hx0] at h2; exact h2.le
      rw [abs_of_nonneg (by linarith [two_le_aeval_scaledChebyshev m hge])]
      exact aeval_scaledChebyshev_mono m hge (by rwa [abs_of_nonneg hx0] at hx)
    · have hge : 2 ≤ -x := by rw [abs_of_neg hx0] at h2; exact h2.le
      have habs : |Polynomial.aeval x (scaledChebyshev m)| =
          |Polynomial.aeval (-x) (scaledChebyshev m)| := by
        rw [aeval_scaledChebyshev_neg, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      rw [habs, abs_of_nonneg (by linarith [two_le_aeval_scaledChebyshev m hge])]
      exact aeval_scaledChebyshev_mono m hge (by rwa [abs_of_neg hx0] at hx)

/-- For real `α > 2`, `Φ_{2k}(α)` tends to infinity as `k → ∞`. -/
theorem tendsto_aeval_scaledChebyshev_two_mul {α : ℝ} (hα : 2 < α) :
    Filter.Tendsto (fun k : ℕ => Polynomial.aeval α (scaledChebyshev (2 * k)))
      Filter.atTop Filter.atTop := by
  set r : ℝ := realQuadRoot α
  have hr : 1 < r := one_lt_realQuadRoot hα
  have hpow := tendsto_pow_atTop_atTop_of_one_lt (one_lt_pow₀ hr (by norm_num : 2 ≠ 0))
  refine Filter.tendsto_atTop_mono (fun k => ?_) hpow
  rw [← realQuadRoot_add_inv hα.le,
    aeval_scaledChebyshev_add_inv (2 * k) (zero_lt_one.trans hr).ne', pow_mul]
  linarith [pow_nonneg (inv_nonneg.mpr (zero_lt_one.trans hr).le) (2 * k)]

/-! ### Lemma 10.1.2(4): eigenvalues outside `[-2, 2]` are bounded away from `2` -/

/-- The `k`-th largest eigenvalue of `extendGraph Γ v m` is monotone in `m`. -/
private lemma extendGraph_topEig_mono {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (v : V) (k : ℕ) {m₁ m₂ : ℕ}
    (h12 : m₁ ≤ m₂) (hk₁ : k < Fintype.card (V ⊕ Fin m₁)) :
    (extendGraph Γ v m₁).adjEigenvalues ⟨k, hk₁⟩ ≤
      (extendGraph Γ v m₂).adjEigenvalues
        ⟨k, by simp only [Fintype.card_sum, Fintype.card_fin] at hk₁ ⊢; omega⟩ := by
  have hk₁' : k < Fintype.card V + m₁ := by simpa [Fintype.card_sum, Fintype.card_fin] using hk₁
  induction m₂, h12 using Nat.le_induction with
  | base => exact le_rfl
  | succ n hmn ih =>
    have hkn : k < Fintype.card (V ⊕ Fin n) := by
      simp only [Fintype.card_sum, Fintype.card_fin]; omega
    exact ih.trans (extendGraph_interlacing Γ v n ⟨k, hkn⟩).right

/-- The negative of the `k`-th smallest eigenvalue of `extendGraph Γ v m` is monotone in `m`. -/
private lemma extendGraph_botEig_mono {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (v : V) (k : ℕ) {m₁ m₂ : ℕ}
    (h12 : m₁ ≤ m₂) (hk₁ : k < Fintype.card (V ⊕ Fin m₁)) :
    -(extendGraph Γ v m₁).adjEigenvalues ⟨Fintype.card (V ⊕ Fin m₁) - 1 - k, by omega⟩ ≤
      -(extendGraph Γ v m₂).adjEigenvalues
        ⟨Fintype.card (V ⊕ Fin m₂) - 1 - k, by
          simp only [Fintype.card_sum, Fintype.card_fin] at hk₁ ⊢; omega⟩ := by
  have hk₁' : k < Fintype.card V + m₁ := by simpa [Fintype.card_sum, Fintype.card_fin] using hk₁
  induction m₂, h12 using Nat.le_induction with
  | base => exact le_rfl
  | succ n hmn ih =>
    have hkn : k < Fintype.card (V ⊕ Fin n) := by
      simp only [Fintype.card_sum, Fintype.card_fin]; omega
    have hstep := (extendGraph_interlacing Γ v n
      ⟨Fintype.card (V ⊕ Fin n) - 1 - k, by omega⟩).left
    have hidx : (⟨Fintype.card (V ⊕ Fin n) - 1 - k + 1, by
        simp only [Fintype.card_sum, Fintype.card_fin] at hkn ⊢; omega⟩ :
        Fin (Fintype.card (V ⊕ Fin (n + 1)))) =
      ⟨Fintype.card (V ⊕ Fin (n + 1)) - 1 - k, by
        simp only [Fintype.card_sum, Fintype.card_fin] at hkn ⊢; omega⟩ := by
      ext; simp only [Fintype.card_sum, Fintype.card_fin] at hkn ⊢; omega
    rw [hidx] at hstep; linarith

private lemma card_fin_le_filter (n : ℕ) (i : Fin n) :
    i.val + 1 ≤ (Finset.univ.filter (fun j : Fin n => j ≤ i)).card := by
  let f : Fin (i.val + 1) → Fin n := fun r => ⟨r.val, by omega⟩
  have hf : Function.Injective f := fun a b hab => Fin.ext (by simpa [f] using congrArg Fin.val hab)
  calc i.val + 1 = (Finset.univ.image f).card := by
        rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]
    _ ≤ _ := Finset.card_le_card fun j hj => by
        rcases Finset.mem_image.mp hj with ⟨r, -, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, f]; omega

private lemma card_fin_ge_filter (n : ℕ) (i : Fin n) :
    n - i.val ≤ (Finset.univ.filter (fun j : Fin n => i ≤ j)).card := by
  let f : Fin (n - i.val) → Fin n := fun r => ⟨i.val + r.val, by omega⟩
  have hf : Function.Injective f := fun a b hab =>
    Fin.ext (by have := congrArg Fin.val hab; simp only [f] at this; omega)
  calc n - i.val = (Finset.univ.image f).card := by
        rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]
    _ ≤ _ := Finset.card_le_card fun j hj => by
        rcases Finset.mem_image.mp hj with ⟨r, -, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, f]; omega

private lemma adjEigenvalues_cast_eq {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (v : V) {m₁ m₂ : ℕ} (hm : m₁ = m₂)
    (i₁ : Fin (Fintype.card (V ⊕ Fin m₁))) (i₂ : Fin (Fintype.card (V ⊕ Fin m₂)))
    (hi : i₁.val = i₂.val) :
    (extendGraph Γ v m₁).adjEigenvalues i₁ = (extendGraph Γ v m₂).adjEigenvalues i₂ := by
  subst hm; congr 1; exact Fin.ext hi

/-- **Lemma 10.1.2(4).** There exist `M₀ : ℕ` and `α > 2` such that for all `m ≥ M₀` and every
eigenvalue `λ` of `extendGraph Γ v m`, if `|λ| > 2` then `|λ| ≥ α`. -/
theorem exists_gap_gt_two {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (v : V) :
    ∃ (M₀ : ℕ) (α : ℝ), 2 < α ∧
      ∀ m ≥ M₀, ∀ i : Fin (Fintype.card (V ⊕ Fin m)),
        2 < |(extendGraph Γ v m).adjEigenvalues i| →
          α ≤ |(extendGraph Γ v m).adjEigenvalues i| := by
  classical
  set N : ℕ := Fintype.card V
  let topSeq : Fin (2 * N) → ℕ → ℝ := fun k t =>
    (extendGraph Γ v (t + 2 * N)).adjEigenvalues
      ⟨k.val, by simp only [Fintype.card_sum, Fintype.card_fin]; omega⟩
  let botSeq : Fin (2 * N) → ℕ → ℝ := fun k t =>
    -(extendGraph Γ v (t + 2 * N)).adjEigenvalues
      ⟨Fintype.card (V ⊕ Fin (t + 2 * N)) - 1 - k.val, by
        simp only [Fintype.card_sum, Fintype.card_fin]; omega⟩
  have htop_mono : ∀ k : Fin (2 * N), Monotone (topSeq k) := fun k t₁ t₂ h12 =>
    extendGraph_topEig_mono Γ v k.val (Nat.add_le_add_right h12 (2 * N))
      (by simp only [Fintype.card_sum, Fintype.card_fin]; omega)
  have hbot_mono : ∀ k : Fin (2 * N), Monotone (botSeq k) := fun k t₁ t₂ h12 =>
    extendGraph_botEig_mono Γ v k.val (Nat.add_le_add_right h12 (2 * N))
      (by simp only [Fintype.card_sum, Fintype.card_fin]; omega)
  let topWit : Fin (2 * N) → ℕ := fun k =>
    if h : ∃ t, 2 < topSeq k t then Classical.choose h else 0
  let botWit : Fin (2 * N) → ℕ := fun k =>
    if h : ∃ t, 2 < botSeq k t then Classical.choose h else 0
  let T₁ : ℕ := max (Finset.univ.sup topWit) (Finset.univ.sup botWit)
  let topVals : Finset ℝ :=
    (Finset.univ.filter (fun k : Fin (2 * N) => 2 < topSeq k T₁)).image (fun k => topSeq k T₁)
  let botVals : Finset ℝ :=
    (Finset.univ.filter (fun k : Fin (2 * N) => 2 < botSeq k T₁)).image (fun k => botSeq k T₁)
  let S : Finset ℝ := insert (3 : ℝ) (topVals ∪ botVals)
  have hS_ne : S.Nonempty := ⟨3, Finset.mem_insert_self _ _⟩
  let α : ℝ := S.min' hS_ne
  have hα_gt : 2 < α := by
    rw [Finset.lt_min'_iff]
    intro y hy
    simp only [S, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and, topVals, botVals] at hy
    rcases hy with rfl | ⟨_, hk, rfl⟩ | ⟨_, hk, rfl⟩
    · norm_num
    · exact hk
    · exact hk
  refine ⟨T₁ + 2 * N, α, hα_gt, fun m hm i hi => ?_⟩
  set t : ℕ := m - 2 * N
  have ht_eq : t + 2 * N = m := by omega
  have ht_ge : T₁ ≤ t := by omega
  have hcard := card_eigenvalues_abs_gt_two_le Γ v m
  have hanti := (extendGraph Γ v m).adjEigenvalues_antitone
  rcases lt_or_ge 0 ((extendGraph Γ v m).adjEigenvalues i) with hpos | hnonpos
  · have hi_gt : 2 < (extendGraph Γ v m).adjEigenvalues i := by rwa [abs_of_pos hpos] at hi
    have hsub : (Finset.univ.filter (fun j : Fin (Fintype.card (V ⊕ Fin m)) => j ≤ i)) ⊆
        Finset.univ.filter (fun j => 2 < |(extendGraph Γ v m).adjEigenvalues j|) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      have hjp := lt_of_lt_of_le hi_gt (hanti hj)
      rwa [abs_of_pos (by linarith)]
    have hik : i.val < 2 * N := by
      have := (card_fin_le_filter _ i).trans ((Finset.card_le_card hsub).trans hcard); omega
    let k : Fin (2 * N) := ⟨i.val, hik⟩
    have hval_eq : topSeq k t = (extendGraph Γ v m).adjEigenvalues i :=
      adjEigenvalues_cast_eq Γ v ht_eq _ i rfl
    have hex : ∃ s, 2 < topSeq k s := ⟨t, by rwa [hval_eq]⟩
    have hwit_le : topWit k ≤ T₁ :=
      (Finset.le_sup (f := topWit) (Finset.mem_univ k)).trans (le_max_left _ _)
    have hT1_gt : 2 < topSeq k T₁ := by
      have hw : 2 < topSeq k (topWit k) := by
        simp only [topWit, hex, ↓reduceDIte]; exact Classical.choose_spec hex
      exact lt_of_lt_of_le hw (htop_mono k hwit_le)
    have hmem : topSeq k T₁ ∈ S := Finset.mem_insert_of_mem <| Finset.mem_union_left _ <|
      Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hT1_gt⟩, rfl⟩
    rw [abs_of_pos hpos, ← hval_eq]
    exact (Finset.min'_le S _ hmem).trans (htop_mono k ht_ge)
  · have hi_lt : (extendGraph Γ v m).adjEigenvalues i < -2 := by
      rw [abs_of_nonpos hnonpos] at hi; linarith
    have hsub : (Finset.univ.filter (fun j : Fin (Fintype.card (V ⊕ Fin m)) => i ≤ j)) ⊆
        Finset.univ.filter (fun j => 2 < |(extendGraph Γ v m).adjEigenvalues j|) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      have hjneg := lt_of_le_of_lt (hanti hj) hi_lt
      rw [abs_of_neg (by linarith)]; linarith
    have hik : Fintype.card (V ⊕ Fin m) - 1 - i.val < 2 * N := by
      have := (card_fin_ge_filter _ i).trans ((Finset.card_le_card hsub).trans hcard)
      have := i.isLt; omega
    let k : Fin (2 * N) := ⟨Fintype.card (V ⊕ Fin m) - 1 - i.val, hik⟩
    have hval_eq : botSeq k t = -(extendGraph Γ v m).adjEigenvalues i := by
      dsimp only [botSeq]
      congr 1
      apply adjEigenvalues_cast_eq Γ v ht_eq
      dsimp [k]
      have hcard_eq : Fintype.card (V ⊕ Fin (t + 2 * N)) = Fintype.card (V ⊕ Fin m) := by
        simp [Fintype.card_sum, Fintype.card_fin, ht_eq]
      have := i.isLt; omega
    have hex : ∃ s, 2 < botSeq k s := ⟨t, by rw [hval_eq]; linarith⟩
    have hwit_le : botWit k ≤ T₁ :=
      (Finset.le_sup (f := botWit) (Finset.mem_univ k)).trans (le_max_right _ _)
    have hT1_gt : 2 < botSeq k T₁ := by
      have hw : 2 < botSeq k (botWit k) := by
        simp only [botWit, hex, ↓reduceDIte]; exact Classical.choose_spec hex
      exact lt_of_lt_of_le hw (hbot_mono k hwit_le)
    have hmem : botSeq k T₁ ∈ S := Finset.mem_insert_of_mem <| Finset.mem_union_right _ <|
      Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hT1_gt⟩, rfl⟩
    rw [abs_of_nonpos hnonpos, ← hval_eq]
    exact (Finset.min'_le S _ hmem).trans (hbot_mono k ht_ge)

end Papers.arxiv_1004_0665
