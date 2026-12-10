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

public import Papers.arxiv_1004_0665.Graph.Examples.Base

import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import PaperLib.Combinatorics.SpectralGraph.SpectralOperations

/-!
# The squared spectral radii of the three families `Γ_{i,n}` are not cyclotomic integers

This file proves the number-theoretic content of Corollary 10.1.10 of Calegari, Morrison, Snyder
(arXiv:1004.0665v2) for the three families `Γ_{1,n}`, `Γ_{2,n}`, `Γ_{3,n}` of Example 10.1.9.
Here `Γ_{i,n}` is `extendGraph gamma_i 0 m`, a graph with `n = |Γ_i| + m` vertices, where
`|Γ_1| = 7`, `|Γ_2| = 6`, `|Γ_3| = 8` and `m : ℕ` is arbitrary. Write `λ` for the largest
eigenvalue of `Γ_{i,n}`.

## Main results

* `sq_adjSpectralRadius_not_cyclotomic_gamma1`: for every `n ≥ 7` with `n ∉ {7, 8, 10, 14}`,
  `λ` is a simple eigenvalue of `Γ_{1,n}`, `λ ^ 2` is not a cyclotomic integer, and `ℚ(λ ^ 2)/ℚ`
  is not abelian.
* `sq_adjSpectralRadius_not_cyclotomic_gamma2`: the same for `Γ_{2,n}`, for every `n ≥ 6` with
  `n ∉ {6, 7, 8, 9, 11}`.
* `sq_adjSpectralRadius_not_cyclotomic_gamma3`: the same for `Γ_{3,n}`, for every `n ≥ 9`.
* `sq_adjSpectralRadius_not_cyclotomic_threeFamilies`: the conjunction of the three.

Together these cover every pair `(i, n)` for which `Γ_{i,n}` is defined, other than the ten
pairs `(1,7)`, `(1,8)`, `(1,10)`, `(1,14)`, `(2,6)`, `(2,7)`, `(2,8)`, `(2,9)`, `(2,11)`, `(3,8)`
excepted in Corollary 10.1.10.

## Comparison with the paper

* Corollary 10.1.10 concludes that `Γ_{i,n}` is not the principal graph of a subfactor. This
  file proves only the statement about `λ ^ 2` from which the paper deduces that; subfactors do
  not appear here. The deduction is made in `not_isGraph_gamma1`,
  `not_isGraph_gamma2` and `not_isGraph_gamma3`.
* The enumerated items (1) to (10) of Corollary 10.1.10 (the identification of the ten
  exceptional graphs and the values of `λ ^ 2` for them) and its closing remark on global
  dimensions are not treated in this file.
* Example 10.1.9 bounds the degree of the cyclotomic part of the characteristic polynomial by
  `9`, `6`, `8` and obtains the thresholds `N(Γ_i) = 89, 70, 104`. Here the general argument
  (`bipartite_extend_large_m_not_isCyclotomicInt`) is applied with the weaker degree bounds
  `12`, `9`, `13`, proved below for `m ≥ 30`, and is used only for `n ≥ 117`, `n ≥ 107`,
  `n ≥ 150` respectively. All smaller `n` are handled by the Hensel certificates
  `henselEven1A`, ..., `henselOdd3D`, in place of the paper's explicit enumeration. The numbers
  `89`, `70`, `104` therefore do not occur, and the final statements do not depend on them.
-/

public section

open scoped BigOperators ComplexConjugate Matrix Polynomial Real
open Complex Matrix Polynomial SimpleGraph

namespace Papers.arxiv_1004_0665

/-! ### Bounding the cyclotomic part of the characteristic polynomial for large `m` -/

/-- If `(X - C (t + t⁻¹))^k ∣ (extendCharpoly Γ v m).map ℂ` (`t ≠ 0`), then
`k ≤ ((extendRecipPoly Γ v m).map ℂ).rootMultiplicity t`. -/
private lemma rootMultiplicity_le_recip_of_charpoly_dvd {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (v : V) (m k : ℕ) {t : ℂ} (ht : t ≠ 0)
    (hdvd : (Polynomial.X - Polynomial.C (t + t⁻¹)) ^ k ∣
      (extendCharpoly Γ v m).map (Int.castRingHom ℂ)) :
    k ≤ ((extendRecipPoly Γ v m).map (Int.castRingHom ℂ)).rootMultiplicity t := by
  have hPne : (extendCharpoly Γ v m).map (Int.castRingHom ℂ) ≠ 0 :=
    ((extendCharpoly_monic Γ v m).map (Int.castRingHom ℂ)).ne_zero
  have hk_le : k ≤ ((extendCharpoly Γ v m).map (Int.castRingHom ℂ)).rootMultiplicity (t + t⁻¹) :=
    (Polynomial.le_rootMultiplicity_iff hPne).mpr hdvd
  rw [extendCharpoly_map_complex] at hk_le
  rw [extendRecipPoly_map_complex]
  classical
  have hmult_prod : ∀ {ι : Type} (s : Finset ι) (f : ι → ℂ[X]) (a : ℂ),
      (∀ i ∈ s, f i ≠ 0) → (∏ i ∈ s, f i).rootMultiplicity a =
        ∑ i ∈ s, (f i).rootMultiplicity a := by
    intro ι s f a hne
    induction s using Finset.induction_on with
    | empty => simp
    | @insert x s hx ih =>
      rw [Finset.prod_insert hx, Finset.sum_insert hx, Polynomial.rootMultiplicity_mul,
        ih (fun i hi => hne i (Finset.mem_insert_of_mem hi))]
      exact mul_ne_zero (hne x (Finset.mem_insert_self x s))
        (Finset.prod_ne_zero_iff.mpr fun i hi => hne i (Finset.mem_insert_of_mem hi))
  have h1 := hmult_prod (Finset.univ : Finset (Fin (Fintype.card (V ⊕ Fin m))))
    (fun i => Polynomial.X - Polynomial.C ((extendGraph Γ v m).adjEigenvalues i : ℂ)) (t + t⁻¹)
    (fun i _ => Polynomial.X_sub_C_ne_zero _)
  rw [h1] at hk_le
  have h2 := hmult_prod (Finset.univ : Finset (Fin (Fintype.card (V ⊕ Fin m))))
    (fun i => Polynomial.X ^ 2 -
      Polynomial.C ((extendGraph Γ v m).adjEigenvalues i : ℂ) * Polynomial.X + 1) t
    (fun i _ => by
      intro h0
      have hcoeff := congrArg (fun p : ℂ[X] => p.coeff 2) h0
      simp [Polynomial.coeff_X_pow, Polynomial.coeff_one] at hcoeff)
  rw [h2]
  refine hk_le.trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Polynomial.rootMultiplicity_X_sub_C]
  split_ifs with heq
  · have hquad : Polynomial.X ^ 2 -
        Polynomial.C ((extendGraph Γ v m).adjEigenvalues i : ℂ) * Polynomial.X + 1 =
        (Polynomial.X - Polynomial.C t) * (Polynomial.X - Polynomial.C t⁻¹) := by
      rw [← heq]
      have h1 : t * t⁻¹ = 1 := mul_inv_cancel₀ ht
      have hC1 : Polynomial.C (t + t⁻¹) = Polynomial.C t + Polynomial.C t⁻¹ := map_add _ _ _
      have hC2 : Polynomial.C t * Polynomial.C t⁻¹ = 1 := by
        rw [← map_mul, h1, map_one]
      rw [hC1]
      linear_combination -hC2
    rw [hquad, Polynomial.rootMultiplicity_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
      (Polynomial.X_sub_C_ne_zero _)), Polynomial.rootMultiplicity_X_sub_C]
    simp only [↓reduceIte]
    omega
  · exact Nat.zero_le _

/-- If `f : ℂ[X]` satisfies `f.eval a = 0 → f.derivative.eval a ≠ 0`, then
`f.rootMultiplicity a ≤ 1`. -/
private lemma rootMultiplicity_le_one_of_deriv_ne_zero {f : ℂ[X]} {a : ℂ}
    (h : f.eval a = 0 → f.derivative.eval a ≠ 0) : f.rootMultiplicity a ≤ 1 := by
  by_contra hgt
  have h2 : 2 ≤ f.rootMultiplicity a := by omega
  by_cases hf0 : f = 0
  · rw [hf0, Polynomial.rootMultiplicity_zero] at h2; omega
  have hdvd : (Polynomial.X - Polynomial.C a) ^ 2 ∣ f :=
    (Polynomial.le_rootMultiplicity_iff hf0).mp h2
  obtain ⟨g, rfl⟩ := hdvd
  have hroot : ((Polynomial.X - Polynomial.C a) ^ 2 * g).eval a = 0 := by simp
  have hderiv : ((Polynomial.X - Polynomial.C a) ^ 2 * g).derivative.eval a = 0 := by
    simp [Polynomial.derivative_mul, Polynomial.derivative_pow]
  exact h hroot hderiv

/-- If `‖u‖ = 1`, `1 ≤ ‖C(u)‖`, `‖C'(u)‖ + ‖(Crev)'(u)‖ < m + 2`, then
`G_m(X) = X^(m+2) * C - Crev` has `rootMultiplicity u ≤ 1` in `ℂ[X]`. -/
private lemma rootMultiplicity_Gm_le_one {C Crev : ℤ[X]} {m : ℕ} {u : ℂ}
    (hu : ‖u‖ = 1) (hC_ge : 1 ≤ ‖Polynomial.aeval u C‖)
    (hderiv_lt : ‖Polynomial.aeval u C.derivative‖ + ‖Polynomial.aeval u Crev.derivative‖ <
      (m + 2 : ℝ)) :
    ((Polynomial.X ^ (m + 2) * C - Crev).map (Int.castRingHom ℂ)).rootMultiplicity u ≤ 1 := by
  apply rootMultiplicity_le_one_of_deriv_ne_zero
  intro hroot hderiv
  have hr : u ^ (m + 2) * Polynomial.aeval u C = Polynomial.aeval u Crev := by
    have h1 : Polynomial.aeval u (Polynomial.X ^ (m + 2) * C - Crev) = 0 := by
      simpa [Polynomial.aeval_def, Polynomial.eval_map] using hroot
    simp only [map_sub, map_mul, map_pow, Polynomial.aeval_X] at h1
    linear_combination h1
  have hd : ((m + 2 : ℕ) : ℂ) * u ^ (m + 1) * Polynomial.aeval u C +
      u ^ (m + 2) * Polynomial.aeval u C.derivative - Polynomial.aeval u Crev.derivative = 0 := by
    have hmap : ((Polynomial.X ^ (m + 2) * C - Crev).map (Int.castRingHom ℂ)).derivative =
        ((Polynomial.X ^ (m + 2) * C - Crev).derivative).map (Int.castRingHom ℂ) :=
      Polynomial.derivative_map _ _
    rw [hmap] at hderiv
    have h1 : Polynomial.aeval u (Polynomial.X ^ (m + 2) * C - Crev).derivative = 0 := by
      simpa [Polynomial.aeval_def, Polynomial.eval_map] using hderiv
    simp only [Polynomial.derivative_mul, Polynomial.derivative_pow,
      Polynomial.derivative_X, mul_one, map_sub, map_add, map_mul, map_pow, map_natCast,
      Polynomial.aeval_X] at h1
    simpa [mul_assoc, mul_left_comm, mul_comm] using h1
  have heq : ((m + 2 : ℕ) : ℂ) * u ^ (m + 1) * Polynomial.aeval u C =
      Polynomial.aeval u Crev.derivative - u ^ (m + 2) * Polynomial.aeval u C.derivative := by
    linear_combination hd
  have hnorm_lhs : ‖((m + 2 : ℕ) : ℂ) * u ^ (m + 1) * Polynomial.aeval u C‖ =
      ((m + 2 : ℝ)) * ‖Polynomial.aeval u C‖ := by
    rw [norm_mul, norm_mul, norm_pow, hu, one_pow, mul_one, Complex.norm_natCast]
    push_cast; rfl
  have hnorm_rhs : ‖Polynomial.aeval u Crev.derivative -
      u ^ (m + 2) * Polynomial.aeval u C.derivative‖ ≤
      ‖Polynomial.aeval u Crev.derivative‖ + ‖Polynomial.aeval u C.derivative‖ := by
    calc
      ‖Polynomial.aeval u Crev.derivative - u ^ (m + 2) * Polynomial.aeval u C.derivative‖ ≤
          ‖Polynomial.aeval u Crev.derivative‖ + ‖u ^ (m + 2) * Polynomial.aeval u C.derivative‖ :=
        norm_sub_le _ _
      _ = ‖Polynomial.aeval u Crev.derivative‖ + ‖Polynomial.aeval u C.derivative‖ := by
        rw [norm_mul, norm_pow, hu, one_pow, one_mul]
  have hle : ((m + 2 : ℝ)) * ‖Polynomial.aeval u C‖ ≤
      ‖Polynomial.aeval u C.derivative‖ + ‖Polynomial.aeval u Crev.derivative‖ := by
    rw [← hnorm_lhs, heq]
    linarith [hnorm_rhs]
  nlinarith

/-- If `H(t^2)` has root multiplicity `≤ 1` at `t^2` and `t ≠ 0`, then `H.comp (X^2)` has root
multiplicity `≤ 1` at `t`. -/
private lemma rootMultiplicity_comp_sq_le_one' {H : ℤ[X]} {t : ℂ} (ht0 : t ≠ 0)
    (hH : (H.map (Int.castRingHom ℂ)).rootMultiplicity (t ^ 2) ≤ 1) :
    ((H.comp (Polynomial.X ^ 2)).map (Int.castRingHom ℂ)).rootMultiplicity t ≤ 1 := by
  by_cases hH0 : H.map (Int.castRingHom ℂ) = 0
  · have hcomp0 : (H.comp (Polynomial.X ^ 2)).map (Int.castRingHom ℂ) = 0 := by
      rw [Polynomial.map_comp, hH0, Polynomial.zero_comp]
    rw [hcomp0, Polynomial.rootMultiplicity_zero]
    exact Nat.zero_le 1
  apply rootMultiplicity_le_one_of_deriv_ne_zero
  intro hroot hderiv
  have hcomp_map : (H.comp (Polynomial.X ^ 2)).map (Int.castRingHom ℂ) =
      (H.map (Int.castRingHom ℂ)).comp (Polynomial.X ^ 2) := by
    simp [Polynomial.map_comp]
  rw [hcomp_map] at hroot hderiv
  have hHev : (H.map (Int.castRingHom ℂ)).eval (t ^ 2) = 0 := by
    simpa [Polynomial.eval_comp] using hroot
  have hHd0 : (H.map (Int.castRingHom ℂ)).derivative.eval (t ^ 2) = 0 := by
    rw [Polynomial.derivative_comp, Polynomial.eval_mul, Polynomial.eval_comp] at hderiv
    simp only [Polynomial.eval_pow, Polynomial.eval_X] at hderiv
    have h2t : (Polynomial.X ^ 2 : ℂ[X]).derivative.eval t = 2 * t := by
      simp [Polynomial.derivative_pow]
    rw [h2t] at hderiv
    exact (mul_eq_zero.mp hderiv).resolve_left (mul_ne_zero two_ne_zero ht0)
  have h2 : 2 ≤ (H.map (Int.castRingHom ℂ)).rootMultiplicity (t ^ 2) := by
    rw [Polynomial.le_rootMultiplicity_iff hH0]
    obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hHev
    have hq0 : q.eval (t ^ 2) = 0 := by
      have hd := congrArg (fun p => p.derivative.eval (t ^ 2)) hq
      simp only [hHd0, Polynomial.derivative_mul, Polynomial.derivative_sub,
        Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, one_mul,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C, sub_self, zero_mul, add_zero] at hd
      exact hd.symm
    obtain ⟨r, hr⟩ := Polynomial.dvd_iff_isRoot.mpr hq0
    exact ⟨r, by rw [hq, hr, sq]; ring⟩
  omega

/-- If `1 ≤ ‖z‖ ^ 2` then `1 ≤ ‖z‖`. -/
private lemma one_le_norm_of_one_le_norm_sq {z : ℂ} (h : 1 ≤ ‖z‖ ^ 2) : 1 ≤ ‖z‖ := by
  nlinarith [norm_nonneg z]

/-- For `‖u‖ = 1` and `P : ℤ[X]`, `‖P(u)‖ ^ 2 = Re (P(u) * P(u⁻¹))`. -/
private lemma norm_sq_eq_mul_inv_on_circle {u : ℂ} (hu : ‖u‖ = 1) (P : ℤ[X]) :
    ‖Polynomial.aeval u P‖ ^ 2 = (Polynomial.aeval u P * Polynomial.aeval u⁻¹ P).re := by
  have hu0 : u ≠ 0 := by intro h; rw [h, norm_zero] at hu; norm_num at hu
  have hconj : starRingEnd ℂ u = u⁻¹ := by
    have h1 : u * starRingEnd ℂ u = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]; norm_num
    exact mul_left_cancel₀ hu0 (by rw [h1, mul_inv_cancel₀ hu0])
  have hstar : starRingEnd ℂ (Polynomial.aeval u P) = Polynomial.aeval u⁻¹ P := by
    rw [← hconj]
    refine Polynomial.induction_on' P (fun p q hp hq => ?_) (fun d a => ?_)
    · simp [hp, hq]
    · simp [Polynomial.aeval_monomial]
  have hnsq : ((‖Polynomial.aeval u P‖ ^ 2 : ℝ) : ℂ) =
      Polynomial.aeval u P * Polynomial.aeval u⁻¹ P := by
    rw [← hstar, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hre := congrArg Complex.re hnsq
  rw [Complex.ofReal_re] at hre
  exact hre

private lemma re_four_add_two_mul_ge_one {u : ℂ} (hu : ‖u‖ = 1) (h8 : u ^ 4 + 1 = 0) :
    1 ≤ (4 + 2 * (u + u⁻¹)).re := by
  have hu0 : u ≠ 0 := by intro h; rw [h, norm_zero] at hu; norm_num at hu
  have hconj : starRingEnd ℂ u = u⁻¹ := by
    have h1 : u * starRingEnd ℂ u = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]; norm_num
    exact mul_left_cancel₀ hu0 (by rw [h1, mul_inv_cancel₀ hu0])
  have hre_inv : (u⁻¹).re = u.re := by rw [← hconj]; simp
  have hre : (4 + 2 * (u + u⁻¹)).re = 4 + 4 * u.re := by
    simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, hre_inv]; ring
  rw [hre]
  have hre_sq : u.re ^ 2 = 1 / 2 := by
    have hre_z2 : (u ^ 2).re = 0 := by
      have h2 : u ^ 2 = Complex.I ∨ u ^ 2 = -Complex.I := by
        have : (u ^ 2 - Complex.I) * (u ^ 2 + Complex.I) = 0 := by
          linear_combination h8 - Complex.I_sq
        rcases mul_eq_zero.mp this with h | h
        · left; linear_combination h
        · right; linear_combination h
      rcases h2 with h | h <;> simp [h]
    have hnorm : u.re ^ 2 + u.im ^ 2 = 1 := by
      have := Complex.normSq_eq_norm_sq u
      rw [hu, one_pow, Complex.normSq_apply] at this
      linarith
    have hsq_re : (u ^ 2).re = u.re ^ 2 - u.im ^ 2 := by simp [sq, Complex.mul_re]
    linarith
  nlinarith

/-- `1 ≤ ‖C_1(u)‖` at the primitive roots of unity `u` of order `2`, `3`, `4`, `8`. -/
private lemma c1_norm_ge_one {u : ℂ} (hu : ‖u‖ = 1)
    (hord : u = -1 ∨ u ^ 2 + u + 1 = 0 ∨ u ^ 2 + 1 = 0 ∨ u ^ 4 + 1 = 0) :
    1 ≤ ‖Polynomial.aeval u (listToPoly c1Coeffs)‖ := by
  have hC : listToPoly c1Coeffs = Polynomial.X ^ 3 - Polynomial.X ^ 2 - Polynomial.X - 1 := by
    simp only [c1Coeffs, listToPoly_nil, listToPoly_cons, map_neg, map_one]; ring
  have hu0 : u ≠ 0 := by intro h; rw [h, norm_zero] at hu; norm_num at hu
  apply one_le_norm_of_one_le_norm_sq
  rw [norm_sq_eq_mul_inv_on_circle hu, hC]
  simp only [map_sub, map_pow, Polynomial.aeval_X, map_one]
  rcases hord with rfl | h3 | h4 | h8
  · norm_num
  · have hprod : (u ^ 3 - u ^ 2 - u - 1) * ((u⁻¹) ^ 3 - (u⁻¹) ^ 2 - u⁻¹ - 1) = 1 := by
      field_simp [hu0]
      linear_combination (-1 + u + u ^ 2 + u ^ 3 - u ^ 4) * h3
    rw [hprod]; norm_num
  · have hprod : (u ^ 3 - u ^ 2 - u - 1) * ((u⁻¹) ^ 3 - (u⁻¹) ^ 2 - u⁻¹ - 1) = 4 := by
      field_simp [hu0]
      linear_combination (-1 + 2 * u ^ 2 - u ^ 4) * h4
    rw [hprod]; norm_num
  · have hprod : (u ^ 3 - u ^ 2 - u - 1) * ((u⁻¹) ^ 3 - (u⁻¹) ^ 2 - u⁻¹ - 1) =
        4 + 2 * (u + u⁻¹) := by
      field_simp [hu0]
      linear_combination (-1 - u ^ 2) * h8
    rw [hprod]
    exact re_four_add_two_mul_ge_one hu h8

/-- `1 ≤ ‖C_2(u)‖` at the primitive roots of unity `u` of order `2`, `3`, `4`, `6`. -/
private lemma c2_norm_ge_one {u : ℂ} (hu : ‖u‖ = 1)
    (hord : u = -1 ∨ u ^ 2 + u + 1 = 0 ∨ u ^ 2 + 1 = 0 ∨ u ^ 2 - u + 1 = 0) :
    1 ≤ ‖Polynomial.aeval u (listToPoly c2Coeffs)‖ := by
  have hC : listToPoly c2Coeffs = Polynomial.X ^ 3 - 2 * Polynomial.X ^ 2 - 1 := by
    simp only [c2Coeffs, listToPoly_nil, listToPoly_cons, map_neg, map_one, map_ofNat, map_zero]
    ring
  have hu0 : u ≠ 0 := by intro h; rw [h, norm_zero] at hu; norm_num at hu
  apply one_le_norm_of_one_le_norm_sq
  rw [norm_sq_eq_mul_inv_on_circle hu, hC]
  simp only [map_sub, map_mul, map_pow, Polynomial.aeval_X, map_one, map_ofNat]
  rcases hord with rfl | h3 | h4 | h6
  · norm_num
  · have hprod : (u ^ 3 - 2 * u ^ 2 - 1) * ((u⁻¹) ^ 3 - 2 * (u⁻¹) ^ 2 - 1) = 4 := by
      field_simp [hu0]
      linear_combination (-1 + 3 * u - 4 * u ^ 2 + 3 * u ^ 3 - u ^ 4) * h3
    rw [hprod]; norm_num
  · have hprod : (u ^ 3 - 2 * u ^ 2 - 1) * ((u⁻¹) ^ 3 - 2 * (u⁻¹) ^ 2 - 1) = 2 := by
      field_simp [hu0]
      linear_combination (-1 + 2 * u - u ^ 2 + 2 * u ^ 3 - u ^ 4) * h4
    rw [hprod]; norm_num
  · have hprod : (u ^ 3 - 2 * u ^ 2 - 1) * ((u⁻¹) ^ 3 - 2 * (u⁻¹) ^ 2 - 1) = 4 := by
      field_simp [hu0]
      linear_combination (-1 + u + u ^ 3 - u ^ 4) * h6
    rw [hprod]; norm_num

/-- `1 ≤ ‖C_3(u)‖` at the primitive roots of unity `u` of order `2`, `3`, `4`, `6`, `8`. -/
private lemma c3_norm_ge_one {u : ℂ} (hu : ‖u‖ = 1)
    (hord : u = -1 ∨ u ^ 2 + u + 1 = 0 ∨ u ^ 2 + 1 = 0 ∨ u ^ 2 - u + 1 = 0 ∨ u ^ 4 + 1 = 0) :
    1 ≤ ‖Polynomial.aeval u (listToPoly c3Coeffs)‖ := by
  have hC : listToPoly c3Coeffs = Polynomial.X ^ 5 - 2 * Polynomial.X ^ 4 - Polynomial.X ^ 3 -
      Polynomial.X ^ 2 - 1 := by
    simp only [c3Coeffs, listToPoly_nil, listToPoly_cons, map_neg, map_one, map_ofNat, map_zero]
    ring
  have hu0 : u ≠ 0 := by intro h; rw [h, norm_zero] at hu; norm_num at hu
  apply one_le_norm_of_one_le_norm_sq
  rw [norm_sq_eq_mul_inv_on_circle hu, hC]
  simp only [map_sub, map_mul, map_pow, Polynomial.aeval_X, map_one, map_ofNat]
  rcases hord with rfl | h3 | h4 | h6 | h8
  · norm_num
  · have hprod : (u ^ 5 - 2 * u ^ 4 - u ^ 3 - u ^ 2 - 1) *
        ((u⁻¹) ^ 5 - 2 * (u⁻¹) ^ 4 - (u⁻¹) ^ 3 - (u⁻¹) ^ 2 - 1) = 4 := by
      field_simp [hu0]
      linear_combination (-1 + 3 * u - 2 * u ^ 2 + u ^ 3 + 2 * u ^ 4 + u ^ 5 -
        2 * u ^ 6 + 3 * u ^ 7 - u ^ 8) * h3
    rw [hprod]; norm_num
  · have hprod : (u ^ 5 - 2 * u ^ 4 - u ^ 3 - u ^ 2 - 1) *
        ((u⁻¹) ^ 5 - 2 * (u⁻¹) ^ 4 - (u⁻¹) ^ 3 - (u⁻¹) ^ 2 - 1) = 8 := by
      field_simp [hu0]
      linear_combination (-1 + 2 * u + u ^ 2 + u ^ 6 + 2 * u ^ 7 - u ^ 8) * h4
    rw [hprod]; norm_num
  · have hprod : (u ^ 5 - 2 * u ^ 4 - u ^ 3 - u ^ 2 - 1) *
        ((u⁻¹) ^ 5 - 2 * (u⁻¹) ^ 4 - (u⁻¹) ^ 3 - (u⁻¹) ^ 2 - 1) = 4 := by
      field_simp [hu0]
      linear_combination (-1 + u + 2 * u ^ 2 + 3 * u ^ 3 + 2 * u ^ 4 + 3 * u ^ 5 +
        2 * u ^ 6 + u ^ 7 - u ^ 8) * h6
    rw [hprod]; norm_num
  · have hprod : (u ^ 5 - 2 * u ^ 4 - u ^ 3 - u ^ 2 - 1) *
        ((u⁻¹) ^ 5 - 2 * (u⁻¹) ^ 4 - (u⁻¹) ^ 3 - (u⁻¹) ^ 2 - 1) = 4 + 2 * (u + u⁻¹) := by
      field_simp [hu0]
      linear_combination (-1 + 2 * u + 2 * u ^ 3 + 2 * u ^ 5 - u ^ 6) * h8
    rw [hprod]
    exact re_four_add_two_mul_ge_one hu h8

/-- On the unit circle, `‖C_1'(u)‖ + ‖(C_1^rev)'(u)‖ < m + 2` as soon as `m ≥ 30`. -/
private lemma c1_deriv_sum_lt {u : ℂ} (hu : ‖u‖ = 1) {m : ℕ} (hm : 30 ≤ m) :
    ‖Polynomial.aeval u (listToPoly c1Coeffs).derivative‖ +
      ‖Polynomial.aeval u (listToPoly c1RevCoeffs).derivative‖ < (m + 2 : ℝ) := by
  have h1 : (listToPoly c1Coeffs).derivative = 3 * Polynomial.X ^ 2 - 2 * Polynomial.X - 1 := by
    have hC : listToPoly c1Coeffs = Polynomial.X ^ 3 - Polynomial.X ^ 2 - Polynomial.X - 1 := by
      simp only [c1Coeffs, listToPoly_nil, listToPoly_cons, map_neg, map_one]; ring
    rw [hC]
    simp only [Polynomial.derivative_sub, Polynomial.derivative_pow, Polynomial.derivative_X,
      Polynomial.derivative_one, mul_one, sub_zero, Nat.cast_ofNat, map_ofNat]
    ring
  have h2 : (listToPoly c1RevCoeffs).derivative = -3 * Polynomial.X ^ 2 - 2 * Polynomial.X - 1 := by
    have hC : listToPoly c1RevCoeffs = -Polynomial.X ^ 3 - Polynomial.X ^ 2 - Polynomial.X + 1 := by
      simp only [c1RevCoeffs, listToPoly_nil, listToPoly_cons, map_neg, map_one]; ring
    rw [hC]
    simp only [Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_neg,
      Polynomial.derivative_pow, Polynomial.derivative_X, Polynomial.derivative_one, mul_one,
      add_zero, Nat.cast_ofNat, map_ofNat]
    ring
  rw [h1, h2]
  simp only [map_sub, map_mul, map_pow, map_neg, Polynomial.aeval_X, map_one, map_ofNat]
  have hb1 : ‖(3 : ℂ) * u ^ 2 - 2 * u - 1‖ ≤ 6 := by
    calc ‖(3 : ℂ) * u ^ 2 - 2 * u - 1‖ ≤ ‖(3 : ℂ) * u ^ 2 - 2 * u‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ ≤ (‖(3 : ℂ) * u ^ 2‖ + ‖(2 : ℂ) * u‖) + ‖(1 : ℂ)‖ := by
        linarith [norm_sub_le ((3 : ℂ) * u ^ 2) (2 * u)]
      _ = 6 := by
        simp only [norm_mul, norm_pow, hu, one_pow, mul_one, Complex.norm_ofNat, norm_one]
        norm_num
  have hb2 : ‖-(3 : ℂ) * u ^ 2 - 2 * u - 1‖ ≤ 6 := by
    calc ‖-(3 : ℂ) * u ^ 2 - 2 * u - 1‖ ≤ ‖-(3 : ℂ) * u ^ 2 - 2 * u‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ ≤ (‖-(3 : ℂ) * u ^ 2‖ + ‖(2 : ℂ) * u‖) + ‖(1 : ℂ)‖ := by
        linarith [norm_sub_le (-(3 : ℂ) * u ^ 2) (2 * u)]
      _ = 6 := by
        simp only [norm_mul, norm_neg, norm_pow, hu, one_pow, mul_one, Complex.norm_ofNat, norm_one]
        norm_num
  have hmR : (30 : ℝ) ≤ m := by exact_mod_cast hm
  linarith

private lemma c2_deriv_sum_lt {u : ℂ} (hu : ‖u‖ = 1) {m : ℕ} (hm : 30 ≤ m) :
    ‖Polynomial.aeval u (listToPoly c2Coeffs).derivative‖ +
      ‖Polynomial.aeval u (listToPoly c2RevCoeffs).derivative‖ < (m + 2 : ℝ) := by
  have h1 : (listToPoly c2Coeffs).derivative = 3 * Polynomial.X ^ 2 - 4 * Polynomial.X := by
    have hC : listToPoly c2Coeffs = Polynomial.X ^ 3 - 2 * Polynomial.X ^ 2 - 1 := by
      simp only [c2Coeffs, listToPoly_nil, listToPoly_cons, map_neg, map_one, map_ofNat, map_zero]
      ring
    rw [hC]
    simp only [Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_pow,
      Polynomial.derivative_X, Polynomial.derivative_one, Polynomial.derivative_ofNat, zero_mul,
      zero_add, mul_one, sub_zero, Nat.cast_ofNat, map_ofNat]
    ring
  have h2 : (listToPoly c2RevCoeffs).derivative = -3 * Polynomial.X ^ 2 - 2 := by
    have hC : listToPoly c2RevCoeffs = -Polynomial.X ^ 3 - 2 * Polynomial.X + 1 := by
      simp only [c2RevCoeffs, listToPoly_nil, listToPoly_cons, map_neg, map_one, map_ofNat,
        map_zero]
      ring
    rw [hC]
    simp only [Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_neg,
      Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_X,
      Polynomial.derivative_one, Polynomial.derivative_ofNat, zero_mul, zero_add, mul_one,
      add_zero, Nat.cast_ofNat, map_ofNat]
    ring
  rw [h1, h2]
  simp only [map_sub, map_mul, map_pow, map_neg, Polynomial.aeval_X, map_ofNat]
  have hb1 : ‖(3 : ℂ) * u ^ 2 - 4 * u‖ ≤ 7 := by
    calc ‖(3 : ℂ) * u ^ 2 - 4 * u‖ ≤ ‖(3 : ℂ) * u ^ 2‖ + ‖(4 : ℂ) * u‖ := norm_sub_le _ _
      _ = 7 := by
        simp only [norm_mul, norm_pow, hu, one_pow, mul_one, Complex.norm_ofNat]
        norm_num
  have hb2 : ‖-(3 : ℂ) * u ^ 2 - 2‖ ≤ 5 := by
    calc ‖-(3 : ℂ) * u ^ 2 - 2‖ ≤ ‖-(3 : ℂ) * u ^ 2‖ + ‖(2 : ℂ)‖ := norm_sub_le _ _
      _ = 5 := by
        simp only [norm_mul, norm_neg, norm_pow, hu, one_pow, mul_one, Complex.norm_ofNat]
        norm_num
  have hmR : (30 : ℝ) ≤ m := by exact_mod_cast hm
  linarith

private lemma c3_deriv_sum_lt {u : ℂ} (hu : ‖u‖ = 1) {m : ℕ} (hm : 30 ≤ m) :
    ‖Polynomial.aeval u (listToPoly c3Coeffs).derivative‖ +
      ‖Polynomial.aeval u (listToPoly c3RevCoeffs).derivative‖ < (m + 2 : ℝ) := by
  have h1 : (listToPoly c3Coeffs).derivative =
      5 * Polynomial.X ^ 4 - 8 * Polynomial.X ^ 3 - 3 * Polynomial.X ^ 2 - 2 * Polynomial.X := by
    have hC : listToPoly c3Coeffs = Polynomial.X ^ 5 - 2 * Polynomial.X ^ 4 - Polynomial.X ^ 3 -
        Polynomial.X ^ 2 - 1 := by
      simp only [c3Coeffs, listToPoly_nil, listToPoly_cons, map_neg, map_one, map_ofNat, map_zero]
      ring
    rw [hC]
    simp only [Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_pow,
      Polynomial.derivative_X, Polynomial.derivative_one, Polynomial.derivative_ofNat, zero_mul,
      zero_add, mul_one, sub_zero, Nat.cast_ofNat, map_ofNat]
    ring
  have h2 : (listToPoly c3RevCoeffs).derivative =
      -5 * Polynomial.X ^ 4 - 3 * Polynomial.X ^ 2 - 2 * Polynomial.X - 2 := by
    have hC : listToPoly c3RevCoeffs = -Polynomial.X ^ 5 - Polynomial.X ^ 3 - Polynomial.X ^ 2 -
        2 * Polynomial.X + 1 := by
      simp only [c3RevCoeffs, listToPoly_nil, listToPoly_cons, map_neg, map_one, map_ofNat,
        map_zero]
      ring
    rw [hC]
    simp only [Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_neg,
      Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_X,
      Polynomial.derivative_one, Polynomial.derivative_ofNat, zero_mul, zero_add, mul_one,
      add_zero, Nat.cast_ofNat, map_ofNat]
    ring
  rw [h1, h2]
  simp only [map_sub, map_mul, map_pow, map_neg, Polynomial.aeval_X, map_ofNat]
  have hb1 : ‖(5 : ℂ) * u ^ 4 - 8 * u ^ 3 - 3 * u ^ 2 - 2 * u‖ ≤ 18 := by
    have t1 := norm_sub_le ((5 : ℂ) * u ^ 4 - 8 * u ^ 3 - 3 * u ^ 2) (2 * u)
    have t2 := norm_sub_le ((5 : ℂ) * u ^ 4 - 8 * u ^ 3) (3 * u ^ 2)
    have t3 := norm_sub_le ((5 : ℂ) * u ^ 4) (8 * u ^ 3)
    have s : ‖(5 : ℂ) * u ^ 4‖ + ‖(8 : ℂ) * u ^ 3‖ + ‖(3 : ℂ) * u ^ 2‖ + ‖(2 : ℂ) * u‖ = 18 := by
      simp only [norm_mul, norm_pow, hu, one_pow, mul_one, Complex.norm_ofNat]
      norm_num
    linarith
  have hb2 : ‖-(5 : ℂ) * u ^ 4 - 3 * u ^ 2 - 2 * u - 2‖ ≤ 12 := by
    have t1 := norm_sub_le (-(5 : ℂ) * u ^ 4 - 3 * u ^ 2 - 2 * u) 2
    have t2 := norm_sub_le (-(5 : ℂ) * u ^ 4 - 3 * u ^ 2) (2 * u)
    have t3 := norm_sub_le (-(5 : ℂ) * u ^ 4) (3 * u ^ 2)
    have s : ‖-(5 : ℂ) * u ^ 4‖ + ‖(3 : ℂ) * u ^ 2‖ + ‖(2 : ℂ) * u‖ + ‖(2 : ℂ)‖ = 12 := by
      simp only [norm_mul, norm_neg, norm_pow, hu, one_pow, mul_one, Complex.norm_ofNat]
      norm_num
    linarith
  have hmR : (30 : ℝ) ≤ m := by exact_mod_cast hm
  linarith

/-- The point `t = i` has `t + t⁻¹ = 0` and `t ^ 2 = -1`. The next four lemmas give similar points
with `(t + t⁻¹) ^ 2 = 1, 2, 3` and `2 ± √2`, where `t ^ 2` has order `3`, `4`, `6`, `8`. -/
private lemma exists_t_for_x_sq_0 : ∃ t : ℂ, t ≠ 0 ∧ ‖t ^ 2‖ = 1 ∧ t ^ 2 = -1 ∧ t + t⁻¹ = 0 := by
  refine ⟨Complex.I, Complex.I_ne_zero, by simp, Complex.I_sq, ?_⟩
  simp

private lemma exists_t_for_x_sq_1 :
    ∃ t : ℂ, t ≠ 0 ∧ ‖t ^ 2‖ = 1 ∧ (t ^ 2) ^ 2 + t ^ 2 + 1 = 0 ∧ (t + t⁻¹) ^ 2 = 1 := by
  refine ⟨zeta 6, zeta_ne_zero 6, by rw [norm_pow, norm_zeta, one_pow], ?_, ?_⟩
  · have h6 : IsPrimitiveRoot (zeta 6) 6 := isPrimitiveRoot_zeta (by omega)
    have h3 : (zeta 6 ^ 2) ^ 3 = 1 := by rw [← pow_mul]; exact h6.pow_eq_one
    have hne : zeta 6 ^ 2 ≠ 1 := h6.pow_ne_one_of_pos_of_lt (by omega) (by omega)
    have : (zeta 6 ^ 2 - 1) * ((zeta 6 ^ 2) ^ 2 + zeta 6 ^ 2 + 1) = 0 := by linear_combination h3
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hne)
  · have h6 : IsPrimitiveRoot (zeta 6) 6 := isPrimitiveRoot_zeta (by omega)
    have h3 : (zeta 6 ^ 2) ^ 3 = 1 := by rw [← pow_mul]; exact h6.pow_eq_one
    have hne : zeta 6 ^ 2 ≠ 1 := h6.pow_ne_one_of_pos_of_lt (by omega) (by omega)
    have hcyc : (zeta 6 ^ 2) ^ 2 + zeta 6 ^ 2 + 1 = 0 :=
      (mul_eq_zero.mp (by linear_combination h3 : (zeta 6 ^ 2 - 1) * _ = 0)).resolve_left
        (sub_ne_zero.mpr hne)
    field_simp [zeta_ne_zero 6]
    linear_combination hcyc

private lemma exists_t_for_x_sq_2 :
    ∃ t : ℂ, t ≠ 0 ∧ ‖t ^ 2‖ = 1 ∧ (t ^ 2) ^ 2 + 1 = 0 ∧ (t + t⁻¹) ^ 2 = 2 := by
  refine ⟨zeta 8, zeta_ne_zero 8, by rw [norm_pow, norm_zeta, one_pow], ?_, ?_⟩
  · have h8 : IsPrimitiveRoot (zeta 8) 8 := isPrimitiveRoot_zeta (by omega)
    have h4 : (zeta 8 ^ 2) ^ 2 = -1 := by
      have h8' : zeta 8 ^ 8 = 1 := h8.pow_eq_one
      have hne4 : zeta 8 ^ 4 ≠ 1 := h8.pow_ne_one_of_pos_of_lt (by omega) (by omega)
      have : (zeta 8 ^ 4 - 1) * (zeta 8 ^ 4 + 1) = 0 := by linear_combination h8'
      linear_combination (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hne4)
    linear_combination h4
  · have h8 : IsPrimitiveRoot (zeta 8) 8 := isPrimitiveRoot_zeta (by omega)
    have hne4 : zeta 8 ^ 4 ≠ 1 := h8.pow_ne_one_of_pos_of_lt (by omega) (by omega)
    have h4 : zeta 8 ^ 4 + 1 = 0 :=
      (mul_eq_zero.mp (by linear_combination h8.pow_eq_one : (zeta 8 ^ 4 - 1) * _ = 0)).resolve_left
        (sub_ne_zero.mpr hne4)
    field_simp [zeta_ne_zero 8]
    linear_combination h4

private lemma exists_t_for_x_sq_3 :
    ∃ t : ℂ, t ≠ 0 ∧ ‖t ^ 2‖ = 1 ∧ (t ^ 2) ^ 2 - t ^ 2 + 1 = 0 ∧ (t + t⁻¹) ^ 2 = 3 := by
  refine ⟨zeta 12, zeta_ne_zero 12, by rw [norm_pow, norm_zeta, one_pow], ?_, ?_⟩
  · have h12 : IsPrimitiveRoot (zeta 12) 12 := isPrimitiveRoot_zeta (by omega)
    have h6 : (zeta 12 ^ 2) ^ 3 = -1 := by
      have hne6 : zeta 12 ^ 6 ≠ 1 := h12.pow_ne_one_of_pos_of_lt (by omega) (by omega)
      have : (zeta 12 ^ 6 - 1) * (zeta 12 ^ 6 + 1) = 0 := by linear_combination h12.pow_eq_one
      linear_combination (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hne6)
    have hne2 : zeta 12 ^ 2 ≠ -1 := fun h => by
      have hne4 : zeta 12 ^ 4 ≠ 1 := h12.pow_ne_one_of_pos_of_lt (by omega) (by omega)
      exact hne4 (by calc zeta 12 ^ 4 = (zeta 12 ^ 2) ^ 2 := by ring
        _ = (-1) ^ 2 := by rw [h]
        _ = 1 := by norm_num)
    have : (zeta 12 ^ 2 + 1) * ((zeta 12 ^ 2) ^ 2 - zeta 12 ^ 2 + 1) = 0 := by linear_combination h6
    exact (mul_eq_zero.mp this).resolve_left (fun h => hne2 (by linear_combination h))
  · have h12 : IsPrimitiveRoot (zeta 12) 12 := isPrimitiveRoot_zeta (by omega)
    have hne6 : zeta 12 ^ 6 ≠ 1 := h12.pow_ne_one_of_pos_of_lt (by omega) (by omega)
    have h6 : zeta 12 ^ 6 + 1 = 0 :=
      (mul_eq_zero.mp (by linear_combination h12.pow_eq_one :
        (zeta 12 ^ 6 - 1) * _ = 0)).resolve_left (sub_ne_zero.mpr hne6)
    have hne2 : zeta 12 ^ 2 + 1 ≠ 0 := fun h => by
      have hne4 : zeta 12 ^ 4 ≠ 1 := h12.pow_ne_one_of_pos_of_lt (by omega) (by omega)
      exact hne4 (by linear_combination (zeta 12 ^ 2 - 1) * h)
    have hcyc : zeta 12 ^ 4 - zeta 12 ^ 2 + 1 = 0 :=
      (mul_eq_zero.mp (by linear_combination h6 : (zeta 12 ^ 2 + 1) * _ = 0)).resolve_left hne2
    field_simp [zeta_ne_zero 12]
    linear_combination hcyc

private lemma exists_t_for_quad8 :
    ∃ t : ℂ, t ≠ 0 ∧ ‖t ^ 2‖ = 1 ∧ (t ^ 2) ^ 4 + 1 = 0 ∧
      (t + t⁻¹) ^ 4 - 4 * (t + t⁻¹) ^ 2 + 2 = 0 := by
  refine ⟨zeta 16, zeta_ne_zero 16, by rw [norm_pow, norm_zeta, one_pow], ?_, ?_⟩
  · have h16 : IsPrimitiveRoot (zeta 16) 16 := isPrimitiveRoot_zeta (by omega)
    have hne8 : zeta 16 ^ 8 ≠ 1 := h16.pow_ne_one_of_pos_of_lt (by omega) (by omega)
    have h8 : zeta 16 ^ 8 + 1 = 0 :=
      (mul_eq_zero.mp (by linear_combination h16.pow_eq_one :
        (zeta 16 ^ 8 - 1) * _ = 0)).resolve_left (sub_ne_zero.mpr hne8)
    linear_combination h8
  · have h16 : IsPrimitiveRoot (zeta 16) 16 := isPrimitiveRoot_zeta (by omega)
    have hne8 : zeta 16 ^ 8 ≠ 1 := h16.pow_ne_one_of_pos_of_lt (by omega) (by omega)
    have h8 : zeta 16 ^ 8 + 1 = 0 :=
      (mul_eq_zero.mp (by linear_combination h16.pow_eq_one :
        (zeta 16 ^ 8 - 1) * _ = 0)).resolve_left (sub_ne_zero.mpr hne8)
    field_simp [zeta_ne_zero 16]
    linear_combination h8

/-- If `Q ^ k ∣ P` in `ℤ[X]` and `Q(x) = 0` for `x : ℂ`, then `(X - C x) ^ k ∣ P` over `ℂ`. -/
private lemma linear_pow_dvd_of_factor_pow_dvd {P Q : ℤ[X]} {k : ℕ} {x : ℂ}
    (hQ : Polynomial.aeval x Q = 0) (hdvd : Q ^ k ∣ P) :
    (Polynomial.X - Polynomial.C x) ^ k ∣ P.map (Int.castRingHom ℂ) := by
  have h1 : (Polynomial.X - Polynomial.C x) ∣ Q.map (Int.castRingHom ℂ) := by
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, Polynomial.eval_map]
    exact hQ
  exact dvd_trans (pow_dvd_pow_of_dvd h1 k) (by
    obtain ⟨g, hg⟩ := hdvd
    exact ⟨g.map (Int.castRingHom ℂ), by rw [hg, Polynomial.map_mul, Polynomial.map_pow]⟩)

/-- If `(X ^ 2 - 1) * F_m = (R * G).comp (X ^ 2)` and `t ^ 2 ≠ 1`, `t ≠ 0`, where `R` and `G` have
at most simple roots at `t ^ 2`, then the multiplicity of `t` as a root of
`F_m = extendRecipPoly Γ v m` is at most `2` if `R(t ^ 2) = 0` and at most `1` otherwise. -/
private lemma recip_mult_le_of_factored {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (v : V) (m : ℕ) {R G : ℤ[X]}
    (hform : (Polynomial.X ^ 2 - 1) * extendRecipPoly Γ v m = (R * G).comp (Polynomial.X ^ 2))
    {t : ℂ} (ht0 : t ≠ 0) (ht1 : t ^ 2 ≠ 1)
    (hG1 : (G.map (Int.castRingHom ℂ)).rootMultiplicity (t ^ 2) ≤ 1)
    (hR : (R.map (Int.castRingHom ℂ)).rootMultiplicity (t ^ 2) ≤ 1)
    {rBound : ℕ}
    (hr : ((R.map (Int.castRingHom ℂ)).eval (t ^ 2) = 0 → rBound = 2) ∧
          ((R.map (Int.castRingHom ℂ)).eval (t ^ 2) ≠ 0 → rBound = 1)) :
    ((extendRecipPoly Γ v m).map (Int.castRingHom ℂ)).rootMultiplicity t ≤ rBound := by
  have hFne : (extendRecipPoly Γ v m).map (Int.castRingHom ℂ) ≠ 0 := by
    rw [extendRecipPoly_map_complex]
    exact Finset.prod_ne_zero_iff.mpr fun i _ h0 => by
      have hc := congrArg (fun p : ℂ[X] => p.coeff 2) h0
      simp [Polynomial.coeff_X_pow, Polynomial.coeff_one] at hc
  have hX2ne : ((Polynomial.X ^ 2 - 1 : ℤ[X]).map (Int.castRingHom ℂ)) ≠ 0 := by
    intro h0
    have hc := congrArg (fun p : ℂ[X] => p.coeff 2) h0
    simp [Polynomial.coeff_X_pow, Polynomial.coeff_one] at hc
  have hmul := congrArg (fun p : ℤ[X] => (p.map (Int.castRingHom ℂ)).rootMultiplicity t) hform
  rw [Polynomial.map_mul, Polynomial.rootMultiplicity_mul (mul_ne_zero hX2ne hFne),
    Polynomial.mul_comp, Polynomial.map_mul] at hmul
  have hX2_0 : ((Polynomial.X ^ 2 - 1 : ℤ[X]).map (Int.castRingHom ℂ)).rootMultiplicity t = 0 := by
    apply Polynomial.rootMultiplicity_eq_zero
    simp only [Polynomial.IsRoot, Polynomial.eval_map, Polynomial.eval₂_sub, Polynomial.eval₂_pow,
      Polynomial.eval₂_X, Polynomial.eval₂_one]
    exact sub_ne_zero.mpr ht1
  rw [hX2_0, zero_add] at hmul
  have hRG_ne : ((R.comp (Polynomial.X ^ 2)).map (Int.castRingHom ℂ)) *
      ((G.comp (Polynomial.X ^ 2)).map (Int.castRingHom ℂ)) ≠ 0 := by
    intro h0
    have h1 := congrArg (Polynomial.map (Int.castRingHom ℂ)) hform
    rw [Polynomial.map_mul, Polynomial.mul_comp, Polynomial.map_mul, h0] at h1
    exact mul_ne_zero hX2ne hFne h1
  rw [Polynomial.rootMultiplicity_mul hRG_ne] at hmul
  have hG_le : ((G.comp (Polynomial.X ^ 2)).map (Int.castRingHom ℂ)).rootMultiplicity t ≤ 1 :=
    rootMultiplicity_comp_sq_le_one' ht0 hG1
  by_cases hRev : (R.map (Int.castRingHom ℂ)).eval (t ^ 2) = 0
  · have hR_le : ((R.comp (Polynomial.X ^ 2)).map (Int.castRingHom ℂ)).rootMultiplicity t ≤ 1 :=
      rootMultiplicity_comp_sq_le_one' ht0 hR
    rw [hr.left hRev, hmul]
    omega
  · have hR_0 : ((R.comp (Polynomial.X ^ 2)).map (Int.castRingHom ℂ)).rootMultiplicity t = 0 := by
      apply Polynomial.rootMultiplicity_eq_zero
      rw [Polynomial.IsRoot, Polynomial.map_comp, Polynomial.eval_comp]
      simpa using hRev
    rw [hr.right hRev, hmul, hR_0, zero_add]
    exact hG_le

/-- If `(X ^ 2 - 1) * F_m = (R * G).comp (X ^ 2)` with `R(1) ≠ 0`, `G(1) = 0` and `G'(1) ≠ 0`,
then `F_m(1) ≠ 0`, so `X ^ 2 - 4` does not divide the characteristic polynomial `P_m`. -/
private lemma k4_eq_zero_of_deriv_one_ne_zero {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (v : V) (m k4 : ℕ) {R G : ℤ[X]}
    (hform : (Polynomial.X ^ 2 - 1) * extendRecipPoly Γ v m = (R * G).comp (Polynomial.X ^ 2))
    (hR1 : R.eval 1 ≠ 0) (hG1 : G.eval 1 = 0) (hGd1 : G.derivative.eval 1 ≠ 0)
    (hdvd : (Polynomial.X ^ 2 - 4 : ℤ[X]) ^ k4 ∣ extendCharpoly Γ v m) : k4 = 0 := by
  by_contra hk4
  have h1 : (1 : ℕ) ≤ k4 := by omega
  have h2dvd : (Polynomial.X - Polynomial.C (1 + (1 : ℂ)⁻¹)) ^ 1 ∣
      (extendCharpoly Γ v m).map (Int.castRingHom ℂ) := by
    refine linear_pow_dvd_of_factor_pow_dvd (Q := Polynomial.X ^ 2 - 4) ?_
      (dvd_trans (pow_dvd_pow _ h1) hdvd)
    simp only [map_sub, map_pow, Polynomial.aeval_X, map_ofNat]
    norm_num
  have hF1_ge : 1 ≤ ((extendRecipPoly Γ v m).map (Int.castRingHom ℂ)).rootMultiplicity 1 :=
    rootMultiplicity_le_recip_of_charpoly_dvd Γ v m 1 one_ne_zero h2dvd
  have hFne : (extendRecipPoly Γ v m).map (Int.castRingHom ℂ) ≠ 0 := by
    rw [extendRecipPoly_map_complex]
    exact Finset.prod_ne_zero_iff.mpr fun i _ h0 => by
      have hc := congrArg (fun p : ℂ[X] => p.coeff 2) h0
      simp [Polynomial.coeff_X_pow, Polynomial.coeff_one] at hc
  have hF1_0 : (extendRecipPoly Γ v m).eval 1 = 0 := by
    have hpos : 0 < ((extendRecipPoly Γ v m).map (Int.castRingHom ℂ)).rootMultiplicity 1 := by
      omega
    have hroot := (Polynomial.rootMultiplicity_pos hFne).mp hpos
    have hC0 : (((extendRecipPoly Γ v m).eval 1 : ℤ) : ℂ) = 0 := by
      have hmap : ((extendRecipPoly Γ v m).map (Int.castRingHom ℂ)).eval 1 =
          (((extendRecipPoly Γ v m).eval 1 : ℤ) : ℂ) := by simp
      rw [← hmap]
      exact hroot
    exact_mod_cast hC0
  -- Differentiate `hform` at `1`: LHS' = `2 * F_m(1) + 0 = 0`, RHS' = `2 * R(1) * G'(1) ≠ 0`.
  have hd := congrArg (fun p : ℤ[X] => p.derivative.eval 1) hform
  rw [Polynomial.derivative_mul, Polynomial.derivative_comp, Polynomial.derivative_mul] at hd
  simp only [Polynomial.derivative_sub, Polynomial.derivative_pow, Polynomial.derivative_X,
    Polynomial.derivative_one, mul_one, sub_zero, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
    Polynomial.eval_C, Polynomial.eval_comp, one_pow, hF1_0, hG1] at hd
  norm_num at hd
  exact hd.elim hR1 hGd1

/-- Each factor of a six-fold product dividing `p` divides `p` (this and the next five lemmas). -/
private lemma dvd_of_mul6_1 {a b c d e f p : ℤ[X]} (h : a * b * c * d * e * f ∣ p) : a ∣ p :=
  dvd_trans (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_right a b) c) d) e) f) h

private lemma dvd_of_mul6_2 {a b c d e f p : ℤ[X]} (h : a * b * c * d * e * f ∣ p) : b ∣ p :=
  dvd_trans (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_left b a) c) d) e) f) h

private lemma dvd_of_mul6_3 {a b c d e f p : ℤ[X]} (h : a * b * c * d * e * f ∣ p) : c ∣ p :=
  dvd_trans (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_left c (a * b)) d) e) f) h

private lemma dvd_of_mul6_4 {a b c d e f p : ℤ[X]} (h : a * b * c * d * e * f ∣ p) : d ∣ p :=
  dvd_trans (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left d (a * b * c)) e) f) h

private lemma dvd_of_mul6_5 {a b c d e f p : ℤ[X]} (h : a * b * c * d * e * f ∣ p) : e ∣ p :=
  dvd_trans (dvd_mul_of_dvd_left (dvd_mul_left e (a * b * c * d)) f) h

private lemma dvd_of_mul6_6 {a b c d e f p : ℤ[X]} (h : a * b * c * d * e * f ∣ p) : f ∣ p :=
  dvd_trans (dvd_mul_left f (a * b * c * d * e)) h

private lemma gamma1_r1_mult_le_one (u : ℂ) :
    (((Polynomial.X + 1) * (Polynomial.X ^ 2 + 1) : ℤ[X]).map
      (Int.castRingHom ℂ)).rootMultiplicity u ≤ 1 := by
  apply rootMultiplicity_le_one_of_deriv_ne_zero
  intro h0 hd
  have hmap : ((Polynomial.X + 1) * (Polynomial.X ^ 2 + 1) : ℤ[X]).map (Int.castRingHom ℂ) =
      (Polynomial.X + 1) * (Polynomial.X ^ 2 + 1) := by simp
  rw [hmap] at h0 hd
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_one, mul_eq_zero, Polynomial.derivative_mul, Polynomial.derivative_add,
    Polynomial.derivative_pow, Polynomial.derivative_X, Polynomial.derivative_one,
    Polynomial.eval_C, add_zero, one_mul, mul_one] at h0 hd
  norm_num at hd
  rcases h0 with h1 | h2
  · have hu : u = -1 := by linear_combination h1
    rw [hu] at hd; norm_num at hd
  · have hu2 : u ^ 2 = -1 := by linear_combination h2
    have h1 : (u + 1) * (2 * u) = 0 := by linear_combination hd - h2
    rcases mul_eq_zero.mp h1 with ha | hb
    · have : u = -1 := by linear_combination ha
      rw [this] at hu2; norm_num at hu2
    · have : u = 0 := by linear_combination (1 / 2 : ℂ) * hb
      rw [this] at hu2; norm_num at hu2

/-- `X ^ 2 - 3` never divides the characteristic polynomial of `extendGraph gamma1 0 m`. -/
private lemma gamma1_k3_eq_zero {m k3 : ℕ}
    (hdvd : (Polynomial.X ^ 2 - 3 : ℤ[X]) ^ k3 ∣ extendCharpoly gamma1 0 m) : k3 = 0 := by
  set R1 : ℤ[X] := (Polynomial.X + 1) * (Polynomial.X ^ 2 + 1)
  set G1 : ℤ[X] := Polynomial.X ^ (m + 2) * listToPoly c1Coeffs - listToPoly c1RevCoeffs
  have hform : (Polynomial.X ^ 2 - 1) * extendRecipPoly gamma1 0 m =
      (R1 * G1).comp (Polynomial.X ^ 2) := by
    simpa [R1, G1, mul_assoc] using extendRecipPoly_formula_gamma1 m
  by_contra hne
  obtain ⟨t, ht0, _, ht6, htsq⟩ := exists_t_for_x_sq_3
  have hroot : Polynomial.aeval (t + t⁻¹) (extendCharpoly gamma1 0 m) = 0 := by
    have h1 : (Polynomial.X ^ 2 - 3 : ℤ[X]) ^ 1 ∣ extendCharpoly gamma1 0 m :=
      dvd_trans (pow_dvd_pow _ (by omega : 1 ≤ k3)) hdvd
    obtain ⟨g, hg⟩ := h1
    rw [hg, map_mul, pow_one, map_sub, map_pow, Polynomial.aeval_X, map_ofNat, htsq, sub_self,
      zero_mul]
  have hF0 : Polynomial.aeval t (extendRecipPoly gamma1 0 m) = 0 := by
    rw [extendRecipPoly_def, aeval_recipLift (by rw [extendCharpoly_natDegree]) ht0, hroot,
      mul_zero]
  have hform_t := congrArg (Polynomial.aeval t) hform
  rw [map_mul, hF0, mul_zero, Polynomial.aeval_comp] at hform_t
  simp only [map_pow, Polynomial.aeval_X] at hform_t
  have hRG := hform_t.symm
  rw [map_mul, mul_eq_zero] at hRG
  rcases hRG with hR0 | hG0
  · simp only [R1, map_mul, map_add, map_pow, Polynomial.aeval_X, map_one, mul_eq_zero] at hR0
    rcases hR0 with h1 | h2
    · have hu : t ^ 2 = -1 := by linear_combination h1
      rw [hu] at ht6; norm_num at ht6
    · have hu : (t ^ 2) ^ 2 = -1 := by linear_combination h2
      have : t ^ 2 = 0 := by linear_combination hu - ht6
      exact pow_ne_zero 2 ht0 this
  · have h3 : (t ^ 2) ^ 3 = -1 := by linear_combination (t ^ 2 + 1) * ht6
    have h6 : (t ^ 2) ^ 6 = 1 := by
      calc (t ^ 2) ^ 6 = ((t ^ 2) ^ 3) ^ 2 := by ring
        _ = (-1) ^ 2 := by rw [h3]
        _ = 1 := by norm_num
    have hu_rou : IsRootOfUnity (t ^ 2) := isRootOfUnity_iff.mpr ⟨6, by omega, h6⟩
    have hG_eq : (t ^ 2) ^ (m + 2) * Polynomial.aeval (t ^ 2) (listToPoly c1Coeffs) =
        Polynomial.aeval (t ^ 2) (listToPoly c1RevCoeffs) := by
      simp only [G1, map_sub, map_mul, map_pow, Polynomial.aeval_X] at hG0
      linear_combination hG0
    have hord := c1_allowed_orders hu_rou hG_eq
    have hprim : IsPrimitiveRoot (t ^ 2) 6 := by
      rw [IsPrimitiveRoot.iff_def]
      refine ⟨h6, fun l hl => ?_⟩
      by_contra hndvd
      have hmod : (t ^ 2) ^ (l % 6) = 1 := by
        have hdiv := Nat.div_add_mod l 6
        rw [← hdiv, pow_add, pow_mul, h6, one_pow, one_mul] at hl
        exact hl
      have hlt : l % 6 < 6 := Nat.mod_lt l (by omega)
      have hpos : 0 < l % 6 := Nat.pos_of_ne_zero (fun h => hndvd (Nat.dvd_of_mod_eq_zero h))
      interval_cases (l % 6)
      · rw [pow_one] at hmod; rw [hmod] at ht6; norm_num at ht6
      · have : t ^ 2 = 2 := by linear_combination hmod - ht6
        rw [this] at hmod; norm_num at hmod
      · rw [h3] at hmod; norm_num at hmod
      · have : (t ^ 2) ^ 4 = -(t ^ 2) := by linear_combination t ^ 2 * h3
        rw [this] at hmod
        have : t ^ 2 = -1 := by linear_combination -hmod
        rw [this] at ht6; norm_num at ht6
      · have : (t ^ 2) ^ 5 = -(t ^ 2) ^ 2 := by linear_combination (t ^ 2) ^ 2 * h3
        rw [this] at hmod
        have : t ^ 2 = 0 := by linear_combination -(ht6 + hmod)
        exact pow_ne_zero 2 ht0 this
    have hord6 : orderOf (t ^ 2) = 6 := hprim.eq_orderOf.symm
    rw [hord6] at hord
    simp at hord

/-- For `m ≥ 30`, any product of powers of `X`, `X ^ 2 - 1`, `X ^ 2 - 2`, `X ^ 2 - 3`,
`X ^ 2 - 4` and `X ^ 4 - 4 * X ^ 2 + 2` dividing the characteristic polynomial of
`extendGraph gamma1 0 m` has degree at most `12`. -/
private lemma gamma1_mult_bound {m : ℕ} (hm : 30 ≤ m) (k0 k1 k2 k3 k4 k8 : ℕ)
    (hdvd : (Polynomial.X ^ (2 * k0 + (Fintype.card (Fin 7) + m) % 2) *
      (Polynomial.X ^ 2 - 1) ^ k1 * (Polynomial.X ^ 2 - 2) ^ k2 *
      (Polynomial.X ^ 2 - 3) ^ k3 * (Polynomial.X ^ 2 - 4) ^ k4 *
      (Polynomial.X ^ 4 - 4 * Polynomial.X ^ 2 + 2) ^ k8 : ℤ[X]) ∣
        extendCharpoly gamma1 0 m) :
    2 * k0 + (Fintype.card (Fin 7) + m) % 2 + 2 * k1 + 2 * k2 + 2 * k3 + 2 * k4 + 4 * k8 ≤ 12 := by
  set R1 : ℤ[X] := (Polynomial.X + 1) * (Polynomial.X ^ 2 + 1)
  set G1 : ℤ[X] := Polynomial.X ^ (m + 2) * listToPoly c1Coeffs - listToPoly c1RevCoeffs
  have hform : (Polynomial.X ^ 2 - 1) * extendRecipPoly gamma1 0 m =
      (R1 * G1).comp (Polynomial.X ^ 2) := by
    simpa [R1, G1, mul_assoc] using extendRecipPoly_formula_gamma1 m
  have hR1_mult : ∀ u : ℂ, (R1.map (Int.castRingHom ℂ)).rootMultiplicity u ≤ 1 :=
    gamma1_r1_mult_le_one
  -- Bound `k4 = 0`:
  have hk4 : k4 = 0 := by
    apply k4_eq_zero_of_deriv_one_ne_zero gamma1 0 m k4 hform
    · simp [R1]
    · simp [G1, c1Coeffs, c1RevCoeffs, listToPoly_nil, listToPoly_cons]
    · simp only [G1, Polynomial.derivative_sub, Polynomial.derivative_mul,
        Polynomial.derivative_pow, Polynomial.derivative_X, mul_one, Polynomial.eval_sub,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_C, one_pow, mul_one]
      have hC1 : (listToPoly c1Coeffs).eval 1 = -2 := by
        simp [c1Coeffs, listToPoly_nil, listToPoly_cons]
      have hCd1 : (listToPoly c1Coeffs).derivative.eval 1 = 0 := by
        simp [c1Coeffs, listToPoly_nil, listToPoly_cons]
      have hCrd1 : (listToPoly c1RevCoeffs).derivative.eval 1 = -6 := by
        simp [c1RevCoeffs, listToPoly_nil, listToPoly_cons]
      rw [hC1, hCd1, hCrd1]; push_cast; omega
    · exact dvd_of_mul6_5 hdvd
  -- Bound `k3 = 0` (since `√3 = t + t⁻¹` has `orderOf (t^2) = 6 ∉ {1,2,3,4,8}`):
  have hk3 : k3 = 0 := gamma1_k3_eq_zero (dvd_of_mul6_4 hdvd)
  -- Bound `2*k0 + n%2 ≤ 2`, `k1 ≤ 1`, `k2 ≤ 2`, `k8 ≤ 1`.
  have hk0 : 2 * k0 + (Fintype.card (Fin 7) + m) % 2 ≤ 2 := by
    obtain ⟨t, ht0, ht_n, ht2, htsum⟩ := exists_t_for_x_sq_0
    have hd := linear_pow_dvd_of_factor_pow_dvd (Q := Polynomial.X) (x := t + t⁻¹)
      (by simp [htsum]) (dvd_of_mul6_1 hdvd)
    refine (rootMultiplicity_le_recip_of_charpoly_dvd gamma1 0 m _ ht0 hd).trans ?_
    exact recip_mult_le_of_factored gamma1 0 m hform ht0 (by rw [ht2]; norm_num)
      (rootMultiplicity_Gm_le_one ht_n (c1_norm_ge_one ht_n (Or.inl ht2)) (c1_deriv_sum_lt ht_n hm))
      (hR1_mult (t ^ 2))
      ⟨fun _ => rfl, fun hne => absurd (by simp [R1, ht2]) hne⟩
  have hk1 : k1 ≤ 1 := by
    obtain ⟨t, ht0, ht_n, ht3, htsq⟩ := exists_t_for_x_sq_1
    have hd := linear_pow_dvd_of_factor_pow_dvd (Q := Polynomial.X ^ 2 - 1) (x := t + t⁻¹)
      (by simp [htsq]) (dvd_of_mul6_2 hdvd)
    refine (rootMultiplicity_le_recip_of_charpoly_dvd gamma1 0 m _ ht0 hd).trans ?_
    have ht1 : t ^ 2 ≠ 1 := fun h => by rw [h] at ht3; norm_num at ht3
    have hRne : (R1.map (Int.castRingHom ℂ)).eval (t ^ 2) ≠ 0 := by
      simp only [R1, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_one, Polynomial.eval_mul, Polynomial.eval_add,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
      intro h0
      rcases mul_eq_zero.mp h0 with ha | hb
      · have : t ^ 2 = -1 := by linear_combination ha
        rw [this] at ht3; norm_num at ht3
      · have : t ^ 2 = 0 := by linear_combination ht3 - hb
        exact pow_ne_zero 2 ht0 this
    exact recip_mult_le_of_factored gamma1 0 m hform ht0 ht1
      (rootMultiplicity_Gm_le_one ht_n (c1_norm_ge_one ht_n (Or.inr (Or.inl ht3)))
        (c1_deriv_sum_lt ht_n hm))
      (hR1_mult (t ^ 2))
      ⟨fun h => absurd h hRne, fun _ => rfl⟩
  have hk2 : k2 ≤ 2 := by
    obtain ⟨t, ht0, ht_n, ht4, htsq⟩ := exists_t_for_x_sq_2
    have hd := linear_pow_dvd_of_factor_pow_dvd (Q := Polynomial.X ^ 2 - 2) (x := t + t⁻¹)
      (by simp [htsq, map_ofNat]) (dvd_of_mul6_3 hdvd)
    refine (rootMultiplicity_le_recip_of_charpoly_dvd gamma1 0 m _ ht0 hd).trans ?_
    have ht1 : t ^ 2 ≠ 1 := fun h => by rw [h] at ht4; norm_num at ht4
    exact recip_mult_le_of_factored gamma1 0 m hform ht0 ht1
      (rootMultiplicity_Gm_le_one ht_n (c1_norm_ge_one ht_n (Or.inr (Or.inr (Or.inl ht4))))
        (c1_deriv_sum_lt ht_n hm))
      (hR1_mult (t ^ 2))
      ⟨fun _ => rfl, fun hne => absurd (by
        simp [R1, ht4]) hne⟩
  have hk8 : k8 ≤ 1 := by
    obtain ⟨t, ht0, ht_n, ht8, htq⟩ := exists_t_for_quad8
    have hd := linear_pow_dvd_of_factor_pow_dvd
      (Q := Polynomial.X ^ 4 - 4 * Polynomial.X ^ 2 + 2) (x := t + t⁻¹)
      (by simp only [map_add, map_sub, map_mul, map_pow, Polynomial.aeval_X, map_ofNat]; exact htq)
      (dvd_of_mul6_6 hdvd)
    refine (rootMultiplicity_le_recip_of_charpoly_dvd gamma1 0 m _ ht0 hd).trans ?_
    have ht1 : t ^ 2 ≠ 1 := fun h => by rw [h] at ht8; norm_num at ht8
    have hRne : (R1.map (Int.castRingHom ℂ)).eval (t ^ 2) ≠ 0 := by
      simp only [R1, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_one, Polynomial.eval_mul, Polynomial.eval_add,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
      intro h0
      rcases mul_eq_zero.mp h0 with ha | hb
      · have : t ^ 2 = -1 := by linear_combination ha
        rw [this] at ht8; norm_num at ht8
      · have : (t ^ 2) ^ 2 = -1 := by linear_combination hb
        have : (-1 : ℂ) ^ 2 + 1 = 0 := by
          calc (-1 : ℂ) ^ 2 + 1 = ((t ^ 2) ^ 2) ^ 2 + 1 := by rw [this]
            _ = (t ^ 2) ^ 4 + 1 := by ring
            _ = 0 := ht8
        norm_num at this
    exact recip_mult_le_of_factored gamma1 0 m hform ht0 ht1
      (rootMultiplicity_Gm_le_one ht_n (c1_norm_ge_one ht_n (Or.inr (Or.inr (Or.inr ht8))))
        (c1_deriv_sum_lt ht_n hm))
      (hR1_mult (t ^ 2))
      ⟨fun h => absurd h hRne, fun _ => rfl⟩
  omega

private lemma r23_mult_le_one (u : ℂ) :
    ((Polynomial.X ^ 2 + Polynomial.X + 1 : ℤ[X]).map (Int.castRingHom ℂ)).rootMultiplicity u ≤
      1 := by
  apply rootMultiplicity_le_one_of_deriv_ne_zero
  intro h0 hd
  have hmap : (Polynomial.X ^ 2 + Polynomial.X + 1 : ℤ[X]).map (Int.castRingHom ℂ) =
      Polynomial.X ^ 2 + Polynomial.X + 1 := by simp
  rw [hmap] at h0 hd
  simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
    Polynomial.derivative_add, Polynomial.derivative_pow, Polynomial.derivative_X,
    Polynomial.derivative_one, add_zero, mul_one] at h0 hd
  norm_num at hd
  have hu : u = -(1 / 2 : ℂ) := by linear_combination (1 / 2 : ℂ) * hd
  rw [hu] at h0
  norm_num at h0

/-- `X ^ 4 - 4 * X ^ 2 + 2` never divides the characteristic polynomial of
`extendGraph gamma2 0 m`. -/
private lemma gamma2_k8_eq_zero {m k8 : ℕ}
    (hdvd : (Polynomial.X ^ 4 - 4 * Polynomial.X ^ 2 + 2 : ℤ[X]) ^ k8 ∣
      extendCharpoly gamma2 0 m) : k8 = 0 := by
  set R2 : ℤ[X] := Polynomial.X ^ 2 + Polynomial.X + 1
  set G2 : ℤ[X] := Polynomial.X ^ (m + 2) * listToPoly c2Coeffs - listToPoly c2RevCoeffs
  have hform : (Polynomial.X ^ 2 - 1) * extendRecipPoly gamma2 0 m =
      (R2 * G2).comp (Polynomial.X ^ 2) := by
    simpa [R2, G2] using extendRecipPoly_formula_gamma2 m
  by_contra hne
  obtain ⟨t, ht0, _, ht8, htq⟩ := exists_t_for_quad8
  have hroot : Polynomial.aeval (t + t⁻¹) (extendCharpoly gamma2 0 m) = 0 := by
    have h1 : (Polynomial.X ^ 4 - 4 * Polynomial.X ^ 2 + 2 : ℤ[X]) ^ 1 ∣
        extendCharpoly gamma2 0 m :=
      dvd_trans (pow_dvd_pow _ (by omega : 1 ≤ k8)) hdvd
    obtain ⟨g, hg⟩ := h1
    simp only [hg, map_mul, pow_one, map_add, map_sub, map_pow, Polynomial.aeval_X,
      map_ofNat, htq, zero_mul]
  have hF0 : Polynomial.aeval t (extendRecipPoly gamma2 0 m) = 0 := by
    rw [extendRecipPoly_def, aeval_recipLift (by rw [extendCharpoly_natDegree]) ht0, hroot,
      mul_zero]
  have hform_t := congrArg (Polynomial.aeval t) hform
  rw [map_mul, hF0, mul_zero, Polynomial.aeval_comp] at hform_t
  simp only [map_pow, Polynomial.aeval_X] at hform_t
  have hRG := hform_t.symm
  rw [map_mul, mul_eq_zero] at hRG
  rcases hRG with hR0 | hG0
  · have h3 : (t ^ 2) ^ 2 + t ^ 2 + 1 = 0 := by
      simpa [R2, map_add, map_pow, Polynomial.aeval_X, map_one] using hR0
    have hu3 : (t ^ 2) ^ 3 = 1 := by linear_combination (t ^ 2 - 1) * h3
    have hu : t ^ 2 = -1 := by linear_combination ht8 - (t ^ 2) * hu3
    rw [hu] at ht8; norm_num at ht8
  · have h4 : (t ^ 2) ^ 4 = -1 := by linear_combination ht8
    have h8 : (t ^ 2) ^ 8 = 1 := by
      calc (t ^ 2) ^ 8 = ((t ^ 2) ^ 4) ^ 2 := by ring
        _ = (-1) ^ 2 := by rw [h4]
        _ = 1 := by norm_num
    have hu_rou : IsRootOfUnity (t ^ 2) := isRootOfUnity_iff.mpr ⟨8, by omega, h8⟩
    have hG_eq : (t ^ 2) ^ (m + 2) * Polynomial.aeval (t ^ 2) (listToPoly c2Coeffs) =
        Polynomial.aeval (t ^ 2) (listToPoly c2RevCoeffs) := by
      simp only [G2, map_sub, map_mul, map_pow, Polynomial.aeval_X] at hG0
      linear_combination hG0
    have hord := c2_allowed_orders hu_rou hG_eq
    have hprim : IsPrimitiveRoot (t ^ 2) 8 := by
      rw [IsPrimitiveRoot.iff_def]
      refine ⟨h8, fun l hl => ?_⟩
      by_contra hndvd
      have hmod : (t ^ 2) ^ (l % 8) = 1 := by
        have hdiv := Nat.div_add_mod l 8
        rw [← hdiv, pow_add, pow_mul, h8, one_pow, one_mul] at hl; exact hl
      have hlt : l % 8 < 8 := Nat.mod_lt l (by omega)
      have hpos : 0 < l % 8 := Nat.pos_of_ne_zero (fun h => hndvd (Nat.dvd_of_mod_eq_zero h))
      have hg : Nat.gcd (l % 8) 8 ∣ 4 := by interval_cases (l % 8) <;> decide
      have hpow_g : (t ^ 2) ^ Nat.gcd (l % 8) 8 = 1 := pow_gcd_eq_one.mpr ⟨hmod, h8⟩
      obtain ⟨c, hc⟩ := hg
      have h4_1 : (t ^ 2) ^ 4 = 1 := by rw [hc, pow_mul, hpow_g, one_pow]
      rw [h4] at h4_1; norm_num at h4_1
    have hord8 : orderOf (t ^ 2) = 8 := hprim.eq_orderOf.symm
    rw [hord8] at hord
    simp at hord

/-- For `m ≥ 30`, any product of powers of `X`, `X ^ 2 - 1`, `X ^ 2 - 2`, `X ^ 2 - 3`,
`X ^ 2 - 4` and `X ^ 4 - 4 * X ^ 2 + 2` dividing the characteristic polynomial of
`extendGraph gamma2 0 m` has degree at most `9`. -/
private lemma gamma2_mult_bound {m : ℕ} (hm : 30 ≤ m) (k0 k1 k2 k3 k4 k8 : ℕ)
    (hdvd : (Polynomial.X ^ (2 * k0 + (Fintype.card (Fin 6) + m) % 2) *
      (Polynomial.X ^ 2 - 1) ^ k1 * (Polynomial.X ^ 2 - 2) ^ k2 *
      (Polynomial.X ^ 2 - 3) ^ k3 * (Polynomial.X ^ 2 - 4) ^ k4 *
      (Polynomial.X ^ 4 - 4 * Polynomial.X ^ 2 + 2) ^ k8 : ℤ[X]) ∣
        extendCharpoly gamma2 0 m) :
    2 * k0 + (Fintype.card (Fin 6) + m) % 2 + 2 * k1 + 2 * k2 + 2 * k3 + 2 * k4 + 4 * k8 ≤ 9 := by
  set R2 : ℤ[X] := Polynomial.X ^ 2 + Polynomial.X + 1
  set G2 : ℤ[X] := Polynomial.X ^ (m + 2) * listToPoly c2Coeffs - listToPoly c2RevCoeffs
  have hform : (Polynomial.X ^ 2 - 1) * extendRecipPoly gamma2 0 m =
      (R2 * G2).comp (Polynomial.X ^ 2) := by
    simpa [R2, G2] using extendRecipPoly_formula_gamma2 m
  have hk4 : k4 = 0 := by
    apply k4_eq_zero_of_deriv_one_ne_zero gamma2 0 m k4 hform
    · simp [R2]
    · simp [G2, c2Coeffs, c2RevCoeffs, listToPoly_nil, listToPoly_cons]
    · simp only [G2, Polynomial.derivative_sub, Polynomial.derivative_mul,
        Polynomial.derivative_pow, Polynomial.derivative_X, mul_one, Polynomial.eval_sub,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_C, one_pow, mul_one]
      have hC1 : (listToPoly c2Coeffs).eval 1 = -2 := by
        simp [c2Coeffs, listToPoly_nil, listToPoly_cons]
      have hCd1 : (listToPoly c2Coeffs).derivative.eval 1 = -1 := by
        simp [c2Coeffs, listToPoly_nil, listToPoly_cons]
      have hCrd1 : (listToPoly c2RevCoeffs).derivative.eval 1 = -5 := by
        simp [c2RevCoeffs, listToPoly_nil, listToPoly_cons]
      rw [hC1, hCd1, hCrd1]; push_cast; omega
    · exact dvd_of_mul6_5 hdvd
  -- Bound `k8 = 0` (since `ord(t^2) = 8 ∉ {1,2,3,4,6}`):
  have hk8 : k8 = 0 := gamma2_k8_eq_zero (dvd_of_mul6_6 hdvd)
  have hk0 : 2 * k0 + (Fintype.card (Fin 6) + m) % 2 ≤ 1 := by
    obtain ⟨t, ht0, ht_n, ht2, htsum⟩ := exists_t_for_x_sq_0
    have hd := linear_pow_dvd_of_factor_pow_dvd (Q := Polynomial.X) (x := t + t⁻¹)
      (by simp [htsum]) (dvd_of_mul6_1 hdvd)
    refine (rootMultiplicity_le_recip_of_charpoly_dvd gamma2 0 m _ ht0 hd).trans ?_
    exact recip_mult_le_of_factored gamma2 0 m hform ht0 (by rw [ht2]; norm_num)
      (rootMultiplicity_Gm_le_one ht_n (c2_norm_ge_one ht_n (Or.inl ht2)) (c2_deriv_sum_lt ht_n hm))
      (r23_mult_le_one (t ^ 2))
      ⟨fun h => by simp [R2, ht2] at h, fun _ => rfl⟩
  have hk1 : k1 ≤ 2 := by
    obtain ⟨t, ht0, ht_n, ht3, htsq⟩ := exists_t_for_x_sq_1
    have hd := linear_pow_dvd_of_factor_pow_dvd (Q := Polynomial.X ^ 2 - 1) (x := t + t⁻¹)
      (by simp [htsq]) (dvd_of_mul6_2 hdvd)
    refine (rootMultiplicity_le_recip_of_charpoly_dvd gamma2 0 m _ ht0 hd).trans ?_
    have ht1 : t ^ 2 ≠ 1 := fun h => by rw [h] at ht3; norm_num at ht3
    exact recip_mult_le_of_factored gamma2 0 m hform ht0 ht1
      (rootMultiplicity_Gm_le_one ht_n (c2_norm_ge_one ht_n (Or.inr (Or.inl ht3)))
        (c2_deriv_sum_lt ht_n hm))
      (r23_mult_le_one (t ^ 2))
      ⟨fun _ => rfl, fun hne => absurd (by simp [R2, ht3]) hne⟩
  have hk2 : k2 ≤ 1 := by
    obtain ⟨t, ht0, ht_n, ht4, htsq⟩ := exists_t_for_x_sq_2
    have hd := linear_pow_dvd_of_factor_pow_dvd (Q := Polynomial.X ^ 2 - 2) (x := t + t⁻¹)
      (by simp [htsq, map_ofNat]) (dvd_of_mul6_3 hdvd)
    refine (rootMultiplicity_le_recip_of_charpoly_dvd gamma2 0 m _ ht0 hd).trans ?_
    have ht1 : t ^ 2 ≠ 1 := fun h => by rw [h] at ht4; norm_num at ht4
    have hRne : (R2.map (Int.castRingHom ℂ)).eval (t ^ 2) ≠ 0 := by
      intro h0
      have h1 : (t ^ 2) ^ 2 + t ^ 2 + 1 = 0 := by simpa [R2] using h0
      have : t ^ 2 = 0 := by linear_combination h1 - ht4
      exact pow_ne_zero 2 ht0 this
    exact recip_mult_le_of_factored gamma2 0 m hform ht0 ht1
      (rootMultiplicity_Gm_le_one ht_n (c2_norm_ge_one ht_n (Or.inr (Or.inr (Or.inl ht4))))
        (c2_deriv_sum_lt ht_n hm))
      (r23_mult_le_one (t ^ 2))
      ⟨fun h => absurd h hRne, fun _ => rfl⟩
  have hk3 : k3 ≤ 1 := by
    obtain ⟨t, ht0, ht_n, ht6, htsq⟩ := exists_t_for_x_sq_3
    have hd := linear_pow_dvd_of_factor_pow_dvd (Q := Polynomial.X ^ 2 - 3) (x := t + t⁻¹)
      (by simp [htsq, map_ofNat]) (dvd_of_mul6_4 hdvd)
    refine (rootMultiplicity_le_recip_of_charpoly_dvd gamma2 0 m _ ht0 hd).trans ?_
    have ht1 : t ^ 2 ≠ 1 := fun h => by rw [h] at ht6; norm_num at ht6
    have hRne : (R2.map (Int.castRingHom ℂ)).eval (t ^ 2) ≠ 0 := by
      intro h0
      have h1 : (t ^ 2) ^ 2 + t ^ 2 + 1 = 0 := by simpa [R2] using h0
      have : t ^ 2 = 0 := by linear_combination (1 / 2 : ℂ) * (h1 - ht6)
      exact pow_ne_zero 2 ht0 this
    exact recip_mult_le_of_factored gamma2 0 m hform ht0 ht1
      (rootMultiplicity_Gm_le_one ht_n (c2_norm_ge_one ht_n (Or.inr (Or.inr (Or.inr ht6))))
        (c2_deriv_sum_lt ht_n hm))
      (r23_mult_le_one (t ^ 2))
      ⟨fun h => absurd h hRne, fun _ => rfl⟩
  omega

/-- For `m ≥ 30`, any product of powers of `X`, `X ^ 2 - 1`, `X ^ 2 - 2`, `X ^ 2 - 3`,
`X ^ 2 - 4` and `X ^ 4 - 4 * X ^ 2 + 2` dividing the characteristic polynomial of
`extendGraph gamma3 0 m` has degree at most `13`. -/
private lemma gamma3_mult_bound {m : ℕ} (hm : 30 ≤ m) (k0 k1 k2 k3 k4 k8 : ℕ)
    (hdvd : (Polynomial.X ^ (2 * k0 + (Fintype.card (Fin 8) + m) % 2) *
      (Polynomial.X ^ 2 - 1) ^ k1 * (Polynomial.X ^ 2 - 2) ^ k2 *
      (Polynomial.X ^ 2 - 3) ^ k3 * (Polynomial.X ^ 2 - 4) ^ k4 *
      (Polynomial.X ^ 4 - 4 * Polynomial.X ^ 2 + 2) ^ k8 : ℤ[X]) ∣
        extendCharpoly gamma3 0 m) :
    2 * k0 + (Fintype.card (Fin 8) + m) % 2 + 2 * k1 + 2 * k2 + 2 * k3 + 2 * k4 + 4 * k8 ≤ 13 := by
  set R3 : ℤ[X] := Polynomial.X ^ 2 + Polynomial.X + 1
  set G3 : ℤ[X] := Polynomial.X ^ (m + 2) * listToPoly c3Coeffs - listToPoly c3RevCoeffs
  have hform : (Polynomial.X ^ 2 - 1) * extendRecipPoly gamma3 0 m =
      (R3 * G3).comp (Polynomial.X ^ 2) := by
    simpa [R3, G3] using extendRecipPoly_formula_gamma3 m
  have hk4 : k4 = 0 := by
    apply k4_eq_zero_of_deriv_one_ne_zero gamma3 0 m k4 hform
    · simp [R3]
    · simp [G3, c3Coeffs, c3RevCoeffs, listToPoly_nil, listToPoly_cons]
    · simp only [G3, Polynomial.derivative_sub, Polynomial.derivative_mul,
        Polynomial.derivative_pow, Polynomial.derivative_X, mul_one, Polynomial.eval_sub,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_C, one_pow, mul_one]
      have hC1 : (listToPoly c3Coeffs).eval 1 = -4 := by
        simp [c3Coeffs, listToPoly_nil, listToPoly_cons]
      have hCd1 : (listToPoly c3Coeffs).derivative.eval 1 = -8 := by
        simp [c3Coeffs, listToPoly_nil, listToPoly_cons]
      have hCrd1 : (listToPoly c3RevCoeffs).derivative.eval 1 = -12 := by
        simp [c3RevCoeffs, listToPoly_nil, listToPoly_cons]
      rw [hC1, hCd1, hCrd1]; push_cast; omega
    · exact dvd_of_mul6_5 hdvd
  have hk0 : 2 * k0 + (Fintype.card (Fin 8) + m) % 2 ≤ 1 := by
    obtain ⟨t, ht0, ht_n, ht2, htsum⟩ := exists_t_for_x_sq_0
    have hd := linear_pow_dvd_of_factor_pow_dvd (Q := Polynomial.X) (x := t + t⁻¹)
      (by simp [htsum]) (dvd_of_mul6_1 hdvd)
    refine (rootMultiplicity_le_recip_of_charpoly_dvd gamma3 0 m _ ht0 hd).trans ?_
    exact recip_mult_le_of_factored gamma3 0 m hform ht0 (by rw [ht2]; norm_num)
      (rootMultiplicity_Gm_le_one ht_n (c3_norm_ge_one ht_n (Or.inl ht2)) (c3_deriv_sum_lt ht_n hm))
      (r23_mult_le_one (t ^ 2))
      ⟨fun h => by simp [R3, ht2] at h, fun _ => rfl⟩
  have hk1 : k1 ≤ 2 := by
    obtain ⟨t, ht0, ht_n, ht3, htsq⟩ := exists_t_for_x_sq_1
    have hd := linear_pow_dvd_of_factor_pow_dvd (Q := Polynomial.X ^ 2 - 1) (x := t + t⁻¹)
      (by simp [htsq]) (dvd_of_mul6_2 hdvd)
    refine (rootMultiplicity_le_recip_of_charpoly_dvd gamma3 0 m _ ht0 hd).trans ?_
    have ht1 : t ^ 2 ≠ 1 := fun h => by rw [h] at ht3; norm_num at ht3
    exact recip_mult_le_of_factored gamma3 0 m hform ht0 ht1
      (rootMultiplicity_Gm_le_one ht_n (c3_norm_ge_one ht_n (Or.inr (Or.inl ht3)))
        (c3_deriv_sum_lt ht_n hm))
      (r23_mult_le_one (t ^ 2))
      ⟨fun _ => rfl, fun hne => absurd (by simp [R3, ht3]) hne⟩
  have hk2 : k2 ≤ 1 := by
    obtain ⟨t, ht0, ht_n, ht4, htsq⟩ := exists_t_for_x_sq_2
    have hd := linear_pow_dvd_of_factor_pow_dvd (Q := Polynomial.X ^ 2 - 2) (x := t + t⁻¹)
      (by simp [htsq, map_ofNat]) (dvd_of_mul6_3 hdvd)
    refine (rootMultiplicity_le_recip_of_charpoly_dvd gamma3 0 m _ ht0 hd).trans ?_
    have ht1 : t ^ 2 ≠ 1 := fun h => by rw [h] at ht4; norm_num at ht4
    have hRne : (R3.map (Int.castRingHom ℂ)).eval (t ^ 2) ≠ 0 := by
      intro h0
      have h1 : (t ^ 2) ^ 2 + t ^ 2 + 1 = 0 := by simpa [R3] using h0
      have : t ^ 2 = 0 := by linear_combination h1 - ht4
      exact pow_ne_zero 2 ht0 this
    exact recip_mult_le_of_factored gamma3 0 m hform ht0 ht1
      (rootMultiplicity_Gm_le_one ht_n (c3_norm_ge_one ht_n (Or.inr (Or.inr (Or.inl ht4))))
        (c3_deriv_sum_lt ht_n hm))
      (r23_mult_le_one (t ^ 2))
      ⟨fun h => absurd h hRne, fun _ => rfl⟩
  have hk3 : k3 ≤ 1 := by
    obtain ⟨t, ht0, ht_n, ht6, htsq⟩ := exists_t_for_x_sq_3
    have hd := linear_pow_dvd_of_factor_pow_dvd (Q := Polynomial.X ^ 2 - 3) (x := t + t⁻¹)
      (by simp [htsq, map_ofNat]) (dvd_of_mul6_4 hdvd)
    refine (rootMultiplicity_le_recip_of_charpoly_dvd gamma3 0 m _ ht0 hd).trans ?_
    have ht1 : t ^ 2 ≠ 1 := fun h => by rw [h] at ht6; norm_num at ht6
    have hRne : (R3.map (Int.castRingHom ℂ)).eval (t ^ 2) ≠ 0 := by
      intro h0
      have h1 : (t ^ 2) ^ 2 + t ^ 2 + 1 = 0 := by simpa [R3] using h0
      have : t ^ 2 = 0 := by linear_combination (1 / 2 : ℂ) * (h1 - ht6)
      exact pow_ne_zero 2 ht0 this
    exact recip_mult_le_of_factored gamma3 0 m hform ht0 ht1
      (rootMultiplicity_Gm_le_one ht_n (c3_norm_ge_one ht_n (Or.inr (Or.inr (Or.inr (Or.inl ht6)))))
        (c3_deriv_sum_lt ht_n hm))
      (r23_mult_le_one (t ^ 2))
      ⟨fun h => absurd h hRne, fun _ => rfl⟩
  have hk8 : k8 ≤ 1 := by
    obtain ⟨t, ht0, ht_n, ht8, htq⟩ := exists_t_for_quad8
    have hd := linear_pow_dvd_of_factor_pow_dvd
      (Q := Polynomial.X ^ 4 - 4 * Polynomial.X ^ 2 + 2) (x := t + t⁻¹)
      (by simp only [map_add, map_sub, map_mul, map_pow, Polynomial.aeval_X, map_ofNat]; exact htq)
      (dvd_of_mul6_6 hdvd)
    refine (rootMultiplicity_le_recip_of_charpoly_dvd gamma3 0 m _ ht0 hd).trans ?_
    have ht1 : t ^ 2 ≠ 1 := fun h => by rw [h] at ht8; norm_num at ht8
    have hRne : (R3.map (Int.castRingHom ℂ)).eval (t ^ 2) ≠ 0 := by
      intro h0
      have h1 : (t ^ 2) ^ 2 + t ^ 2 + 1 = 0 := by simpa [R3] using h0
      have hu3 : (t ^ 2) ^ 3 = 1 := by linear_combination (t ^ 2 - 1) * h1
      have : t ^ 2 = -1 := by linear_combination ht8 - (t ^ 2) * hu3
      rw [this] at ht8; norm_num at ht8
    exact recip_mult_le_of_factored gamma3 0 m hform ht0 ht1
      (rootMultiplicity_Gm_le_one ht_n (c3_norm_ge_one ht_n (Or.inr (Or.inr (Or.inr (Or.inr ht8)))))
        (c3_deriv_sum_lt ht_n hm))
      (r23_mult_le_one (t ^ 2))
      ⟨fun h => absurd h hRne, fun _ => rfl⟩
  omega

/-! ### Corollary 10.1.10: the three families -/

private lemma fact_prime_of_batch {l : List (ℕ × ℕ)} {k p : ℕ}
    (hl : l.all (fun kp => isSmallPrime kp.snd) = true) (hmem : (k, p) ∈ l) : Fact p.Prime :=
  ⟨smallPrimes_prime p (List.contains_iff_mem.mp (List.all_eq_true.mp hl (k, p) hmem))⟩

/-- Combines `checkHenselQBatch_sound` and `checkHenselQStep_sound`: every entry `(k, p)` of a
batch that passes `checkHenselQBatch` gives the conclusion for `m = m0 + 2 * k`. -/
private lemma apply_batch_sound {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (v : V) (hconn : Γ.Connected) (hbip : Γ.IsBipartite)
    (hdel : (Γ.induce {u : V | u ≠ v}).adjSpectralRadius ≤ 2)
    (hcyc : ∀ m z, Polynomial.aeval z (extendCharpoly Γ v m) = 0 →
      (∃ ζ : ℂ, IsRootOfUnity ζ ∧ z ^ 2 = 2 + ζ + ζ⁻¹) →
      z ^ 2 = 0 ∨ z ^ 2 = 1 ∨ z ^ 2 = 2 ∨ z ^ 2 = 3 ∨ z ^ 2 = 4 ∨
        (z ^ 2) ^ 2 - 4 * (z ^ 2) + 2 = 0)
    (m0 : ℕ) (q0 q2 : List ℤ)
    (hq0 : extendCharpoly Γ v m0 =
      Polynomial.X ^ ((Fintype.card V + m0) % 2) * (listToPoly q0).comp (Polynomial.X ^ 2))
    (hq2 : extendCharpoly Γ v (m0 + 2) =
      Polynomial.X ^ ((Fintype.card V + (m0 + 2)) % 2) * (listToPoly q2).comp (Polynomial.X ^ 2))
    (k0 : ℕ) (l : List (ℕ × ℕ)) (hval : checkHenselQBatch q0 q2 k0 l = true)
    (hpr : l.all (fun kp => isSmallPrime kp.snd) = true)
    {k p : ℕ} (hmem : (k, p) ∈ l) :
    (((extendCharpoly Γ v (m0 + 2 * k)).map (Int.castRingHom ℂ)).rootMultiplicity
      ((extendGraph Γ v (m0 + 2 * k)).adjSpectralRadius : ℂ) = 1) ∧
    ¬ IsCyclotomicInt (((extendGraph Γ v (m0 + 2 * k)).adjSpectralRadius : ℂ) ^ 2) ∧
    ¬ IsAbelianGalois ℚ
      (IntermediateField.adjoin ℚ
        ({(((extendGraph Γ v (m0 + 2 * k)).adjSpectralRadius : ℂ) ^ 2)} : Set ℂ)) := by
  obtain ⟨qk, hqk, hstep⟩ := checkHenselQBatch_sound Γ v m0 q0 q2 hq0 hq2 k0 l hval (k, p) hmem
  have : Fact p.Prime := fact_prime_of_batch hpr hmem
  exact checkHenselQStep_sound Γ hconn hbip v hdel (m0 + 2 * k) qk hqk (hcyc _) hstep

/-- **Corollary 10.1.10 for `Γ_{1,n}`** (number-theoretic part). Let `n = 7 + m` with `m : ℕ`
arbitrary, and suppose `n ∉ {7, 8, 10, 14}`. Then the largest eigenvalue `λ` of
`Γ_{1,n} = extendGraph gamma1 0 m` is a simple root of the characteristic polynomial, `λ ^ 2` is
not a cyclotomic integer, and `ℚ(λ ^ 2)/ℚ` is not abelian. So the statement covers every
`n ≥ 7` other than `7`, `8`, `10`, `14`. The paper's conclusion that `Γ_{1,n}` is not the
principal graph of a subfactor is not part of this statement. -/
theorem sq_adjSpectralRadius_not_cyclotomic_gamma1 (m : ℕ)
    (hnot : 7 + m ∉ ({7, 8, 10, 14} : Finset ℕ)) :
    (((extendCharpoly gamma1 0 m).map (Int.castRingHom ℂ)).rootMultiplicity
      ((extendGraph gamma1 0 m).adjSpectralRadius : ℂ) = 1) ∧
    ¬ IsCyclotomicInt (((extendGraph gamma1 0 m).adjSpectralRadius : ℂ) ^ 2) ∧
    ¬ IsAbelianGalois ℚ
      (IntermediateField.adjoin ℚ
        ({(((extendGraph gamma1 0 m).adjSpectralRadius : ℂ) ^ 2)} : Set ℂ)) := by
  by_cases hlarge : 110 ≤ m
  · refine bipartite_extend_large_m_not_isCyclotomicInt gamma1 gamma1_connected gamma1_isBipartite
      0 gamma1_del_spectralRadius_le_two (Cmax := 12) (by omega) (gamma1_sq_root_eq m)
      (gamma1_mult_bound (by omega)) (by simp only [Fintype.card_fin]; omega) ?_
    rw [graphK_gamma1]
    have hcard : Fintype.card (Fin 7) = 7 := Fintype.card_fin 7
    rw [hcard]
    have hsub : ((7 + m - 12 : ℕ) : ℝ) = (m : ℝ) - 5 := by
      have : 7 + m - 12 + 5 = m := by omega
      have hcast : ((7 + m - 12 + 5 : ℕ) : ℝ) = (m : ℝ) := by exact_mod_cast this
      push_cast at hcast; linarith
    rw [hsub]
    have hmR : (110 : ℝ) ≤ m := by exact_mod_cast hlarge
    push_cast; linarith
  · have hm_lt : m < 110 := by omega
    have hpr_all := List.all_eq_true.mp allBatches_primes
    obtain ⟨hq0, hq1, hq2, hq3⟩ := gamma1_Q_inits
    have hm_ne : m ≠ 0 ∧ m ≠ 1 ∧ m ≠ 3 ∧ m ≠ 7 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hnot
      omega
    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have hk_eq : k + k = 0 + 2 * k := by omega
      rw [hk_eq]
      by_cases h1 : k < 21
      · obtain ⟨p, hp⟩ := mem_of_checkConsecK (k := k) cover_henselEven1A (by omega) h1
        exact apply_batch_sound gamma1 0 gamma1_connected gamma1_isBipartite
          gamma1_del_spectralRadius_le_two gamma1_sq_root_eq 0 q10Coeffs q12Coeffs hq0 hq2 1
          henselEven1A henselEven1A_valid (hpr_all _ (by decide)) hp
      · by_cases h2 : k < 41
        · obtain ⟨p, hp⟩ := mem_of_checkConsecK (k := k) cover_henselEven1B (by omega) h2
          exact apply_batch_sound gamma1 0 gamma1_connected gamma1_isBipartite
            gamma1_del_spectralRadius_le_two gamma1_sq_root_eq 0 q10Coeffs q12Coeffs hq0 hq2 21
            henselEven1B henselEven1B_valid (hpr_all _ (by decide)) hp
        · obtain ⟨p, hp⟩ := mem_of_checkConsecK (k := k) cover_henselEven1C (by omega) (by omega)
          exact apply_batch_sound gamma1 0 gamma1_connected gamma1_isBipartite
            gamma1_del_spectralRadius_le_two gamma1_sq_root_eq 0 q10Coeffs q12Coeffs hq0 hq2 41
            henselEven1C henselEven1C_valid (hpr_all _ (by decide)) hp
    · have hk_eq : 2 * k + 1 = 1 + 2 * k := by omega
      rw [hk_eq]
      by_cases h1 : k < 23
      · have hall := List.all_eq_true.mp cover_henselOdd1A k (List.mem_range.mpr h1)
        rw [Bool.or_eq_true] at hall
        have hex : (henselOdd1A.any fun kp => kp.fst == k) = true := hall.resolve_left (by
          simp only [List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false]; omega)
        rw [List.any_eq_true] at hex
        obtain ⟨⟨k', p⟩, hp, hk'⟩ := hex
        have : k' = k := beq_iff_eq.mp hk'; subst this
        exact apply_batch_sound gamma1 0 gamma1_connected gamma1_isBipartite
          gamma1_del_spectralRadius_le_two gamma1_sq_root_eq 1 q11Coeffs q13Coeffs hq1 hq3 2
          henselOdd1A henselOdd1A_valid (hpr_all _ (by decide)) hp
      · by_cases h2 : k < 43
        · obtain ⟨p, hp⟩ := mem_of_checkConsecK (k := k) cover_henselOdd1B (by omega) h2
          exact apply_batch_sound gamma1 0 gamma1_connected gamma1_isBipartite
            gamma1_del_spectralRadius_le_two gamma1_sq_root_eq 1 q11Coeffs q13Coeffs hq1 hq3 23
            henselOdd1B henselOdd1B_valid (hpr_all _ (by decide)) hp
        · obtain ⟨p, hp⟩ := mem_of_checkConsecK (k := k) cover_henselOdd1C (by omega) (by omega)
          exact apply_batch_sound gamma1 0 gamma1_connected gamma1_isBipartite
            gamma1_del_spectralRadius_le_two gamma1_sq_root_eq 1 q11Coeffs q13Coeffs hq1 hq3 43
            henselOdd1C henselOdd1C_valid (hpr_all _ (by decide)) hp

/-- **Corollary 10.1.10 for `Γ_{2,n}`** (number-theoretic part). Let `n = 6 + m` with `m : ℕ`
arbitrary, and suppose `n ∉ {6, 7, 8, 9, 11}`. Then the largest eigenvalue `λ` of
`Γ_{2,n} = extendGraph gamma2 0 m` is a simple root of the characteristic polynomial, `λ ^ 2` is
not a cyclotomic integer, and `ℚ(λ ^ 2)/ℚ` is not abelian. So the statement covers every
`n ≥ 6` other than `6`, `7`, `8`, `9`, `11`. The paper's conclusion that `Γ_{2,n}` is not the
principal graph of a subfactor is not part of this statement. -/
theorem sq_adjSpectralRadius_not_cyclotomic_gamma2 (m : ℕ)
    (hnot : 6 + m ∉ ({6, 7, 8, 9, 11} : Finset ℕ)) :
    (((extendCharpoly gamma2 0 m).map (Int.castRingHom ℂ)).rootMultiplicity
      ((extendGraph gamma2 0 m).adjSpectralRadius : ℂ) = 1) ∧
    ¬ IsCyclotomicInt (((extendGraph gamma2 0 m).adjSpectralRadius : ℂ) ^ 2) ∧
    ¬ IsAbelianGalois ℚ
      (IntermediateField.adjoin ℚ
        ({(((extendGraph gamma2 0 m).adjSpectralRadius : ℂ) ^ 2)} : Set ℂ)) := by
  by_cases hlarge : 101 ≤ m
  · refine bipartite_extend_large_m_not_isCyclotomicInt gamma2 gamma2_connected gamma2_isBipartite
      0 gamma2_del_spectralRadius_le_two (Cmax := 9) (by omega) (gamma2_sq_root_eq m)
      (gamma2_mult_bound (by omega)) (by simp only [Fintype.card_fin]; omega) ?_
    rw [graphK_gamma2]
    have hcard : Fintype.card (Fin 6) = 6 := Fintype.card_fin 6
    rw [hcard]
    have hsub : ((6 + m - 9 : ℕ) : ℝ) = (m : ℝ) - 3 := by
      have : 6 + m - 9 + 3 = m := by omega
      have hcast : ((6 + m - 9 + 3 : ℕ) : ℝ) = (m : ℝ) := by exact_mod_cast this
      push_cast at hcast; linarith
    rw [hsub]
    have hmR : (101 : ℝ) ≤ m := by exact_mod_cast hlarge
    push_cast; linarith
  · have hm_lt : m < 101 := by omega
    have hpr_all := List.all_eq_true.mp allBatches_primes
    obtain ⟨hq0, hq1, hq2, hq3⟩ := gamma2_Q_inits
    have hm_ne : m ≠ 0 ∧ m ≠ 1 ∧ m ≠ 2 ∧ m ≠ 3 ∧ m ≠ 5 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hnot
      omega
    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have hk_eq : k + k = 0 + 2 * k := by omega
      rw [hk_eq]
      by_cases h1 : k < 22
      · obtain ⟨p, hp⟩ := mem_of_checkConsecK (k := k) cover_henselEven2A (by omega) h1
        exact apply_batch_sound gamma2 0 gamma2_connected gamma2_isBipartite
          gamma2_del_spectralRadius_le_two gamma2_sq_root_eq 0 q20Coeffs q22Coeffs hq0 hq2 2
          henselEven2A henselEven2A_valid (hpr_all _ (by decide)) hp
      · by_cases h2 : k < 42
        · obtain ⟨p, hp⟩ := mem_of_checkConsecK (k := k) cover_henselEven2B (by omega) h2
          exact apply_batch_sound gamma2 0 gamma2_connected gamma2_isBipartite
            gamma2_del_spectralRadius_le_two gamma2_sq_root_eq 0 q20Coeffs q22Coeffs hq0 hq2 22
            henselEven2B henselEven2B_valid (hpr_all _ (by decide)) hp
        · obtain ⟨p, hp⟩ := mem_of_checkConsecK (k := k) cover_henselEven2C (by omega) (by omega)
          exact apply_batch_sound gamma2 0 gamma2_connected gamma2_isBipartite
            gamma2_del_spectralRadius_le_two gamma2_sq_root_eq 0 q20Coeffs q22Coeffs hq0 hq2 42
            henselEven2C henselEven2C_valid (hpr_all _ (by decide)) hp
    · have hk_eq : 2 * k + 1 = 1 + 2 * k := by omega
      rw [hk_eq]
      by_cases h1 : k < 23
      · obtain ⟨p, hp⟩ := mem_of_checkConsecK (k := k) cover_henselOdd2A (by omega) h1
        exact apply_batch_sound gamma2 0 gamma2_connected gamma2_isBipartite
          gamma2_del_spectralRadius_le_two gamma2_sq_root_eq 1 q21Coeffs q23Coeffs hq1 hq3 3
          henselOdd2A henselOdd2A_valid (hpr_all _ (by decide)) hp
      · by_cases h2 : k < 43
        · obtain ⟨p, hp⟩ := mem_of_checkConsecK (k := k) cover_henselOdd2B (by omega) h2
          exact apply_batch_sound gamma2 0 gamma2_connected gamma2_isBipartite
            gamma2_del_spectralRadius_le_two gamma2_sq_root_eq 1 q21Coeffs q23Coeffs hq1 hq3 23
            henselOdd2B henselOdd2B_valid (hpr_all _ (by decide)) hp
        · obtain ⟨p, hp⟩ := mem_of_checkConsecK (k := k) cover_henselOdd2C (by omega) (by omega)
          exact apply_batch_sound gamma2 0 gamma2_connected gamma2_isBipartite
            gamma2_del_spectralRadius_le_two gamma2_sq_root_eq 1 q21Coeffs q23Coeffs hq1 hq3 43
            henselOdd2C henselOdd2C_valid (hpr_all _ (by decide)) hp

/-- **Corollary 10.1.10 for `Γ_{3,n}`** (number-theoretic part). Let `n = 8 + m` with `m : ℕ`,
and suppose `n ≠ 8`. Then the largest eigenvalue `λ` of `Γ_{3,n} = extendGraph gamma3 0 m` is a
simple root of the characteristic polynomial, `λ ^ 2` is not a cyclotomic integer, and
`ℚ(λ ^ 2)/ℚ` is not abelian. So the statement covers every `n ≥ 9`. The paper's conclusion that
`Γ_{3,n}` is not the principal graph of a subfactor is not part of this statement. -/
theorem sq_adjSpectralRadius_not_cyclotomic_gamma3 (m : ℕ) (hnot : 8 + m ≠ 8) :
    (((extendCharpoly gamma3 0 m).map (Int.castRingHom ℂ)).rootMultiplicity
      ((extendGraph gamma3 0 m).adjSpectralRadius : ℂ) = 1) ∧
    ¬ IsCyclotomicInt (((extendGraph gamma3 0 m).adjSpectralRadius : ℂ) ^ 2) ∧
    ¬ IsAbelianGalois ℚ
      (IntermediateField.adjoin ℚ
        ({(((extendGraph gamma3 0 m).adjSpectralRadius : ℂ) ^ 2)} : Set ℂ)) := by
  by_cases hlarge : 142 ≤ m
  · refine bipartite_extend_large_m_not_isCyclotomicInt gamma3 gamma3_connected gamma3_isBipartite
      0 gamma3_del_spectralRadius_le_two (Cmax := 13) (by omega) (gamma3_sq_root_eq m)
      (gamma3_mult_bound (by omega)) (by simp only [Fintype.card_fin]; omega) ?_
    rw [graphK_gamma3]
    have hcard : Fintype.card (Fin 8) = 8 := Fintype.card_fin 8
    rw [hcard]
    have hsub : ((8 + m - 13 : ℕ) : ℝ) = (m : ℝ) - 5 := by
      have : 8 + m - 13 + 5 = m := by omega
      have hcast : ((8 + m - 13 + 5 : ℕ) : ℝ) = (m : ℝ) := by exact_mod_cast this
      push_cast at hcast; linarith
    rw [hsub]
    have hmR : (142 : ℝ) ≤ m := by exact_mod_cast hlarge
    push_cast; linarith
  · have hm_lt : m < 142 := by omega
    have hpr_all := List.all_eq_true.mp allBatches_primes
    obtain ⟨hq0, hq1, hq2, hq3⟩ := gamma3_Q_inits
    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have hk_eq : k + k = 0 + 2 * k := by omega
      rw [hk_eq]
      by_cases h1 : k < 21
      · obtain ⟨p, hp⟩ := mem_of_checkConsecK (k := k) cover_henselEven3A (by omega) h1
        exact apply_batch_sound gamma3 0 gamma3_connected gamma3_isBipartite
          gamma3_del_spectralRadius_le_two gamma3_sq_root_eq 0 q30Coeffs q32Coeffs hq0 hq2 1
          henselEven3A henselEven3A_valid (hpr_all _ (by decide)) hp
      · by_cases h2 : k < 41
        · obtain ⟨p, hp⟩ := mem_of_checkConsecK (k := k) cover_henselEven3B (by omega) h2
          exact apply_batch_sound gamma3 0 gamma3_connected gamma3_isBipartite
            gamma3_del_spectralRadius_le_two gamma3_sq_root_eq 0 q30Coeffs q32Coeffs hq0 hq2 21
            henselEven3B henselEven3B_valid (hpr_all _ (by decide)) hp
        · by_cases h3 : k < 61
          · obtain ⟨p, hp⟩ := mem_of_checkConsecK (k := k) cover_henselEven3C (by omega) h3
            exact apply_batch_sound gamma3 0 gamma3_connected gamma3_isBipartite
              gamma3_del_spectralRadius_le_two gamma3_sq_root_eq 0 q30Coeffs q32Coeffs hq0 hq2 41
              henselEven3C henselEven3C_valid (hpr_all _ (by decide)) hp
          · obtain ⟨p, hp⟩ := mem_of_checkConsecK (k := k) cover_henselEven3D (by omega) (by omega)
            exact apply_batch_sound gamma3 0 gamma3_connected gamma3_isBipartite
              gamma3_del_spectralRadius_le_two gamma3_sq_root_eq 0 q30Coeffs q32Coeffs hq0 hq2 61
              henselEven3D henselEven3D_valid (hpr_all _ (by decide)) hp
    · have hk_eq : 2 * k + 1 = 1 + 2 * k := by omega
      rw [hk_eq]
      by_cases h1 : k < 20
      · obtain ⟨p, hp⟩ := mem_of_checkConsecK (k := k) cover_henselOdd3A (by omega) h1
        exact apply_batch_sound gamma3 0 gamma3_connected gamma3_isBipartite
          gamma3_del_spectralRadius_le_two gamma3_sq_root_eq 1 q31Coeffs q33Coeffs hq1 hq3 0
          henselOdd3A henselOdd3A_valid (hpr_all _ (by decide)) hp
      · by_cases h2 : k < 40
        · obtain ⟨p, hp⟩ := mem_of_checkConsecK (k := k) cover_henselOdd3B (by omega) h2
          exact apply_batch_sound gamma3 0 gamma3_connected gamma3_isBipartite
            gamma3_del_spectralRadius_le_two gamma3_sq_root_eq 1 q31Coeffs q33Coeffs hq1 hq3 20
            henselOdd3B henselOdd3B_valid (hpr_all _ (by decide)) hp
        · by_cases h3 : k < 60
          · obtain ⟨p, hp⟩ := mem_of_checkConsecK (k := k) cover_henselOdd3C (by omega) h3
            exact apply_batch_sound gamma3 0 gamma3_connected gamma3_isBipartite
              gamma3_del_spectralRadius_le_two gamma3_sq_root_eq 1 q31Coeffs q33Coeffs hq1 hq3 40
              henselOdd3C henselOdd3C_valid (hpr_all _ (by decide)) hp
          · obtain ⟨p, hp⟩ := mem_of_checkConsecK (k := k) cover_henselOdd3D (by omega) (by omega)
            exact apply_batch_sound gamma3 0 gamma3_connected gamma3_isBipartite
              gamma3_del_spectralRadius_le_two gamma3_sq_root_eq 1 q31Coeffs q33Coeffs hq1 hq3 60
              henselOdd3D henselOdd3D_valid (hpr_all _ (by decide)) hp

/-- **Corollary 10.1.10** (number-theoretic part), for all three families at once. For every
pair `(i, n)` with `i ∈ {1, 2, 3}` and `n ≥ |Γ_i|` (`= 7, 6, 8`), other than the ten pairs
`(1,7)`, `(1,8)`, `(1,10)`, `(1,14)`, `(2,6)`, `(2,7)`, `(2,8)`, `(2,9)`, `(2,11)`, `(3,8)`, the
largest eigenvalue `λ` of `Γ_{i,n}` is a simple root of the characteristic polynomial, `λ ^ 2` is
not a cyclotomic integer, and `ℚ(λ ^ 2)/ℚ` is not abelian. The statement is the conjunction of
the three preceding theorems, with `n = |Γ_i| + m`. It does not include the paper's conclusion
about subfactors, nor the enumerated items (1) to (10) describing the ten exceptional pairs. -/
theorem sq_adjSpectralRadius_not_cyclotomic_threeFamilies :
    (∀ m : ℕ, 7 + m ∉ ({7, 8, 10, 14} : Finset ℕ) →
      (((extendCharpoly gamma1 0 m).map (Int.castRingHom ℂ)).rootMultiplicity
        ((extendGraph gamma1 0 m).adjSpectralRadius : ℂ) = 1) ∧
      ¬ IsCyclotomicInt (((extendGraph gamma1 0 m).adjSpectralRadius : ℂ) ^ 2) ∧
      ¬ IsAbelianGalois ℚ
        (IntermediateField.adjoin ℚ
          ({(((extendGraph gamma1 0 m).adjSpectralRadius : ℂ) ^ 2)} : Set ℂ))) ∧
    (∀ m : ℕ, 6 + m ∉ ({6, 7, 8, 9, 11} : Finset ℕ) →
      (((extendCharpoly gamma2 0 m).map (Int.castRingHom ℂ)).rootMultiplicity
        ((extendGraph gamma2 0 m).adjSpectralRadius : ℂ) = 1) ∧
      ¬ IsCyclotomicInt (((extendGraph gamma2 0 m).adjSpectralRadius : ℂ) ^ 2) ∧
      ¬ IsAbelianGalois ℚ
        (IntermediateField.adjoin ℚ
          ({(((extendGraph gamma2 0 m).adjSpectralRadius : ℂ) ^ 2)} : Set ℂ))) ∧
    (∀ m : ℕ, 8 + m ≠ 8 →
      (((extendCharpoly gamma3 0 m).map (Int.castRingHom ℂ)).rootMultiplicity
        ((extendGraph gamma3 0 m).adjSpectralRadius : ℂ) = 1) ∧
      ¬ IsCyclotomicInt (((extendGraph gamma3 0 m).adjSpectralRadius : ℂ) ^ 2) ∧
      ¬ IsAbelianGalois ℚ
        (IntermediateField.adjoin ℚ
          ({(((extendGraph gamma3 0 m).adjSpectralRadius : ℂ) ^ 2)} : Set ℂ))) :=
  ⟨sq_adjSpectralRadius_not_cyclotomic_gamma1, sq_adjSpectralRadius_not_cyclotomic_gamma2,
      sq_adjSpectralRadius_not_cyclotomic_gamma3⟩

end Papers.arxiv_1004_0665
