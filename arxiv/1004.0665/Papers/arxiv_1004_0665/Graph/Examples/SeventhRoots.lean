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

public import Papers.arxiv_1004_0665.Graph.Extension

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Section 10: Lemma 10.1.5 (bounded multiplicity of the two exceptional factors)

Lemma 10.1.5 of Calegari–Morrison–Snyder (arXiv:1004.0665v2) states that the polynomials
$\prod_{k = 1, 2, 4} (x^2 - 3 - 2\cos(2\pi k/7))$ and $\prod_{i=1}^{8} (x^2 - 2 - \sigma_i \eta)$,
where $\eta = 2\cos(\pi/30) + 2\cos(13\pi/30)$ and the $\sigma_i \eta$ are its eight Galois
conjugates, divide the characteristic polynomial $P_n(x)$ of $\Gamma_n$ a uniformly bounded and
effectively computable number of times. The paper's proof is that each polynomial has a real
root larger than $2$, and the number of roots of $P_n$ of absolute value larger than $2$ is
bounded (Lemma 10.1.2(2)). This module formalizes that argument with the explicit bound
$2 |V|$, where $V$ is the vertex set of the base graph $\Gamma$.

## Main definitions

* `seventhRootsFactor`: the real polynomial $\prod_{k = 1, 2, 4} (x^2 - 3 - 2\cos(2\pi k/7))$.
* `etaConjugatesFactor`: the real polynomial
  $\prod_a (x^2 - 2 - 2\cos(a\pi/30) - 2\cos(13 a\pi/30))$ over
  $a \in \{1, 7, 11, 13, 17, 19, 23, 29\}$.

## Main results

* `le_two_mul_card_of_pow_dvd_extendCharpoly`: the general principle behind Lemma 10.1.5. A real
  polynomial with a real root of absolute value larger than $2$ divides $P_n$ at most
  $2 |V|$ times.
* `le_two_mul_card_of_seventhRootsFactor_pow_dvd` and
  `le_two_mul_card_of_etaConjugatesFactor_pow_dvd`: Lemma 10.1.5 for the two polynomials.
* `seventhRootsFactor_eq_map`: the first polynomial is $x^6 - 8x^4 + 19x^2 - 13$.
* `le_two_mul_card_of_seventhRootsIntFactor_pow_dvd`: Lemma 10.1.5 for the first polynomial,
  as a divisibility statement in $\mathbb{Z}[x]$.
* `sum_range_cos_two_pi_mul_div_eq_zero`: $\sum_{k < n} \cos(2\pi k/n) = 0$ for $n \ge 2$.
-/

public section

open scoped BigOperators ComplexConjugate Matrix Polynomial Real
open Complex Matrix Polynomial SimpleGraph

namespace Papers.arxiv_1004_0665

/-! ### The general multiplicity bound -/

/-- **Lemma 10.1.5, general form.** If a real polynomial `q` has a real root `x` with
`2 < |x|`, and `q ^ k` divides the characteristic polynomial of `extendGraph Γ v m`, then
`k ≤ 2 * |V|`. The bound does not depend on `m`: `q ^ k` forces the eigenvalue `x` to have
multiplicity at least `k`, and by Lemma 10.1.2(2) at most `2 * |V|` eigenvalues have absolute
value larger than `2`. -/
theorem le_two_mul_card_of_pow_dvd_extendCharpoly {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (v : V) (m : ℕ) {q : ℝ[X]} {x : ℝ}
    (hx : 2 < |x|) (hq : q.IsRoot x) {k : ℕ}
    (hdvd : q ^ k ∣ (extendCharpoly Γ v m).map (Int.castRingHom ℝ)) :
    k ≤ 2 * Fintype.card V := by
  classical
  have hlin : (X - C x) ^ k ∣ (extendCharpoly Γ v m).map (Int.castRingHom ℝ) :=
    (pow_dvd_pow_of_dvd (Polynomial.dvd_iff_isRoot.mpr hq) k).trans hdvd
  have hcomp : (algebraMap ℝ ℂ).comp (Int.castRingHom ℝ) = Int.castRingHom ℂ :=
    RingHom.ext_int _ _
  have hmapC : (X - C (x : ℂ)) ^ k ∣
      ∏ i : Fin (Fintype.card (V ⊕ Fin m)),
        (X - C ((extendGraph Γ v m).adjEigenvalues i : ℂ)) := by
    rw [← extendCharpoly_map_complex]
    have h := Polynomial.map_dvd (algebraMap ℝ ℂ) hlin
    rw [Polynomial.map_map, hcomp, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X,
      Polynomial.map_C] at h
    exact h
  have hprod_ne : (∏ i : Fin (Fintype.card (V ⊕ Fin m)),
      (X - C ((extendGraph Γ v m).adjEigenvalues i : ℂ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => Polynomial.X_sub_C_ne_zero _
  have hk := (Polynomial.le_rootMultiplicity_iff hprod_ne).mpr hmapC
  have hroots : (∏ i : Fin (Fintype.card (V ⊕ Fin m)),
      (X - C ((extendGraph Γ v m).adjEigenvalues i : ℂ))).roots =
      Finset.univ.val.map fun i => ((extendGraph Γ v m).adjEigenvalues i : ℂ) := by
    have h := Polynomial.roots_multiset_prod_X_sub_C
      (Finset.univ.val.map fun i : Fin (Fintype.card (V ⊕ Fin m)) =>
        ((extendGraph Γ v m).adjEigenvalues i : ℂ))
    rwa [Multiset.map_map] at h
  rw [← Polynomial.count_roots, hroots, Multiset.count_map] at hk
  refine hk.trans (le_trans ?_ (card_eigenvalues_abs_gt_two_le Γ v m))
  -- Unfold `Multiset.count` over `Finset.univ.val` as the cardinality of a filter.
  change (Finset.univ.filter fun i : Fin (Fintype.card (V ⊕ Fin m)) =>
    (x : ℂ) = ((extendGraph Γ v m).adjEigenvalues i : ℂ)).card ≤ _
  refine Finset.card_le_card fun i hi => ?_
  rw [Finset.mem_filter] at hi ⊢
  have hxi : x = (extendGraph Γ v m).adjEigenvalues i := Complex.ofReal_injective hi.right
  exact ⟨hi.left, hxi ▸ hx⟩

/-! ### The two polynomials of Lemma 10.1.5 -/

/-- The first polynomial of Lemma 10.1.5: $\prod_{k = 1, 2, 4} (x^2 - 3 - 2\cos(2\pi k/7))$. -/
noncomputable def seventhRootsFactor : ℝ[X] :=
  ∏ k ∈ ({1, 2, 4} : Finset ℕ), (X ^ 2 - C (3 + 2 * Real.cos (2 * π * k / 7)))

/-- The second polynomial of Lemma 10.1.5: $\prod_{i=1}^{8} (x^2 - 2 - \sigma_i \eta)$ for
$\eta = 2\cos(\pi/30) + 2\cos(13\pi/30)$. Writing $\eta = \zeta + \zeta^{-1} + \zeta^{13} +
\zeta^{-13}$ with $\zeta = e^{2\pi i/60}$, the Galois conjugates of $\eta$ are the eight numbers
$2\cos(a\pi/30) + 2\cos(13a\pi/30)$ for $a$ ranging over the units of $\mathbb{Z}/60$ modulo
$\pm 1$, that is $a \in \{1, 7, 11, 13, 17, 19, 23, 29\}$; the product is taken over these. -/
noncomputable def etaConjugatesFactor : ℝ[X] :=
  ∏ a ∈ ({1, 7, 11, 13, 17, 19, 23, 29} : Finset ℕ),
    (X ^ 2 - C (2 + (2 * Real.cos (a * π / 30) + 2 * Real.cos (13 * a * π / 30))))

/-- `seventhRootsFactor` has the real root `√(3 + 2 cos(2π/7))`, which is larger than `2`. -/
private lemma seventhRootsFactor_root :
    2 < |√(3 + 2 * Real.cos (2 * π * (1 : ℕ) / 7))| ∧
      seventhRootsFactor.IsRoot (√(3 + 2 * Real.cos (2 * π * (1 : ℕ) / 7))) := by
  have hcos : 1 / 2 < Real.cos (2 * π * (1 : ℕ) / 7) := by
    rw [← Real.cos_pi_div_three]
    apply Real.cos_lt_cos_of_nonneg_of_le_pi_div_two
    · positivity
    · linarith [Real.pi_pos]
    · push_cast
      linarith [Real.pi_pos]
  refine ⟨?_, ?_⟩
  · rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.lt_sqrt (by norm_num)]
    linarith
  · rw [Polynomial.IsRoot.def, seventhRootsFactor, Polynomial.eval_prod]
    refine Finset.prod_eq_zero (i := 1) (by decide) ?_
    rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
      Real.sq_sqrt (by linarith)]
    ring

/-- `etaConjugatesFactor` has the real root `√(2 + η)`, which is larger than `2`. -/
private lemma etaConjugatesFactor_root :
    2 < |√(2 + (2 * Real.cos ((1 : ℕ) * π / 30) + 2 * Real.cos (13 * (1 : ℕ) * π / 30)))| ∧
      etaConjugatesFactor.IsRoot
        (√(2 + (2 * Real.cos ((1 : ℕ) * π / 30) + 2 * Real.cos (13 * (1 : ℕ) * π / 30)))) := by
  have hsum : 1 < Real.cos ((1 : ℕ) * π / 30) + Real.cos (13 * (1 : ℕ) * π / 30) := by
    have hprod := Real.cos_add_cos ((1 : ℕ) * π / 30) (13 * (1 : ℕ) * π / 30)
    have hquarter : ∀ y : ℝ, 0 ≤ y → y < π / 4 → √2 / 2 < Real.cos y := fun y hy0 hy => by
      rw [← Real.cos_pi_div_four]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi_div_two hy0 (by linarith [Real.pi_pos]) hy
    have h1 := hquarter (((1 : ℕ) * π / 30 + 13 * (1 : ℕ) * π / 30) / 2) (by positivity)
      (by push_cast; linarith [Real.pi_pos])
    have h2 : √2 / 2 < Real.cos (((1 : ℕ) * π / 30 - 13 * (1 : ℕ) * π / 30) / 2) := by
      rw [← Real.cos_neg]
      exact hquarter _ (by push_cast; linarith [Real.pi_pos])
        (by push_cast; linarith [Real.pi_pos])
    have hs2 : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hs0 : 0 < √2 := Real.sqrt_pos.mpr (by norm_num)
    rw [hprod]
    nlinarith [mul_lt_mul'' h1 h2 (by positivity) (by positivity)]
  refine ⟨?_, ?_⟩
  · rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.lt_sqrt (by norm_num)]
    linarith
  · rw [Polynomial.IsRoot.def, etaConjugatesFactor, Polynomial.eval_prod]
    refine Finset.prod_eq_zero (i := 1) (by decide) ?_
    rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
      Real.sq_sqrt (by linarith)]
    ring

/-- **Lemma 10.1.5, first polynomial.** If the `k`-th power of
$\prod_{j = 1, 2, 4} (x^2 - 3 - 2\cos(2\pi j/7))$ divides the characteristic polynomial $P_n(x)$
of `extendGraph Γ v m`, then `k ≤ 2 * |V|`, uniformly in `m`. -/
theorem le_two_mul_card_of_seventhRootsFactor_pow_dvd {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (v : V) (m : ℕ) {k : ℕ}
    (hdvd : seventhRootsFactor ^ k ∣ (extendCharpoly Γ v m).map (Int.castRingHom ℝ)) :
    k ≤ 2 * Fintype.card V :=
  le_two_mul_card_of_pow_dvd_extendCharpoly Γ v m seventhRootsFactor_root.left
    seventhRootsFactor_root.right hdvd

/-- **Lemma 10.1.5, second polynomial.** If the `k`-th power of
$\prod_{i=1}^{8} (x^2 - 2 - \sigma_i \eta)$, with $\eta = 2\cos(\pi/30) + 2\cos(13\pi/30)$,
divides the characteristic polynomial $P_n(x)$ of `extendGraph Γ v m`, then `k ≤ 2 * |V|`,
uniformly in `m`. -/
theorem le_two_mul_card_of_etaConjugatesFactor_pow_dvd {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (v : V) (m : ℕ) {k : ℕ}
    (hdvd : etaConjugatesFactor ^ k ∣ (extendCharpoly Γ v m).map (Int.castRingHom ℝ)) :
    k ≤ 2 * Fintype.card V :=
  le_two_mul_card_of_pow_dvd_extendCharpoly Γ v m etaConjugatesFactor_root.left
    etaConjugatesFactor_root.right hdvd

/-! ### The integer form of the first polynomial -/

/-- The cosines of the `n` equally spaced angles `2πk/n` sum to zero, for `n ≥ 2`. -/
theorem sum_range_cos_two_pi_mul_div_eq_zero (n : ℕ) (hn : 2 ≤ n) :
    ∑ k ∈ Finset.range n, Real.cos (2 * π * k / n) = 0 := by
  have h := (Complex.isPrimitiveRoot_exp n (by omega)).geom_sum_eq_zero (by omega)
  have h2 := congrArg Complex.re h
  rw [Complex.re_sum, Complex.zero_re] at h2
  rw [← h2]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Complex.exp_nat_mul,
    show (k : ℂ) * (2 * π * Complex.I / n) = ((2 * π * k / n : ℝ) : ℂ) * Complex.I from by
      push_cast; ring,
    Complex.exp_ofReal_mul_I_re]

/-- The product-to-sum formula `2 cos x cos y = cos (x + y) + cos (x - y)`. -/
theorem two_mul_cos_mul_cos (x y : ℝ) :
    2 * Real.cos x * Real.cos y = Real.cos (x + y) + Real.cos (x - y) := by
  rw [Real.cos_add, Real.cos_sub]
  ring

/-- The elementary symmetric functions of `3 + 2 cos(2πk/7)` for `k = 1, 2, 4`. -/
private lemma seventhRoots_symm :
    (3 + 2 * Real.cos (2 * π * 1 / 7)) + (3 + 2 * Real.cos (2 * π * 2 / 7)) +
      (3 + 2 * Real.cos (2 * π * 4 / 7)) = 8 ∧
    (3 + 2 * Real.cos (2 * π * 1 / 7)) * (3 + 2 * Real.cos (2 * π * 2 / 7)) +
      (3 + 2 * Real.cos (2 * π * 1 / 7)) * (3 + 2 * Real.cos (2 * π * 4 / 7)) +
      (3 + 2 * Real.cos (2 * π * 2 / 7)) * (3 + 2 * Real.cos (2 * π * 4 / 7)) = 19 ∧
    (3 + 2 * Real.cos (2 * π * 1 / 7)) * (3 + 2 * Real.cos (2 * π * 2 / 7)) *
      (3 + 2 * Real.cos (2 * π * 4 / 7)) = 13 := by
  have e3 : Real.cos (2 * π * 3 / 7) = Real.cos (2 * π * 4 / 7) := by
    rw [show (2 * π * 3 / 7 : ℝ) = 2 * π - 2 * π * 4 / 7 by ring, Real.cos_two_pi_sub]
  have e5 : Real.cos (2 * π * 5 / 7) = Real.cos (2 * π * 2 / 7) := by
    rw [show (2 * π * 5 / 7 : ℝ) = 2 * π - 2 * π * 2 / 7 by ring, Real.cos_two_pi_sub]
  have e6 : Real.cos (2 * π * 6 / 7) = Real.cos (2 * π * 1 / 7) := by
    rw [show (2 * π * 6 / 7 : ℝ) = 2 * π - 2 * π * 1 / 7 by ring, Real.cos_two_pi_sub]
  have hsum := sum_range_cos_two_pi_mul_div_eq_zero 7 (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_ofNat, Nat.cast_zero,
    Nat.cast_one, mul_zero, zero_div, Real.cos_zero, zero_add] at hsum
  rw [e3, e5, e6] at hsum
  have hab := two_mul_cos_mul_cos (2 * π * 2 / 7) (2 * π * 1 / 7)
  rw [show (2 * π * 2 / 7 + 2 * π * 1 / 7 : ℝ) = 2 * π * 3 / 7 by ring,
    show (2 * π * 2 / 7 - 2 * π * 1 / 7 : ℝ) = 2 * π * 1 / 7 from by ring, e3] at hab
  have hac := two_mul_cos_mul_cos (2 * π * 4 / 7) (2 * π * 1 / 7)
  rw [show (2 * π * 4 / 7 + 2 * π * 1 / 7 : ℝ) = 2 * π * 5 / 7 by ring,
    show (2 * π * 4 / 7 - 2 * π * 1 / 7 : ℝ) = 2 * π * 3 / 7 from by ring, e3, e5] at hac
  have hbc := two_mul_cos_mul_cos (2 * π * 4 / 7) (2 * π * 2 / 7)
  rw [show (2 * π * 4 / 7 + 2 * π * 2 / 7 : ℝ) = 2 * π * 6 / 7 by ring,
    show (2 * π * 4 / 7 - 2 * π * 2 / 7 : ℝ) = 2 * π * 2 / 7 from by ring, e6] at hbc
  have haa := two_mul_cos_mul_cos (2 * π * 1 / 7) (2 * π * 1 / 7)
  rw [show (2 * π * 1 / 7 + 2 * π * 1 / 7 : ℝ) = 2 * π * 2 / 7 by ring, sub_self,
    Real.cos_zero] at haa
  generalize Real.cos (2 * π * 1 / 7) = a at *
  generalize Real.cos (2 * π * 2 / 7) = b at *
  generalize Real.cos (2 * π * 4 / 7) = c at *
  refine ⟨by linarith, ?_, ?_⟩
  · linear_combination 8 * hsum + 2 * hab + 2 * hac + 2 * hbc
  · linear_combination (14 + 2 * c) * hsum + (6 + 4 * c) * hab + 6 * hac + 4 * hbc

/-- **Lemma 10.1.5, integrality of the first polynomial.** The polynomial
$\prod_{k = 1, 2, 4} (x^2 - 3 - 2\cos(2\pi k/7))$ has integer coefficients: it is
$x^6 - 8x^4 + 19x^2 - 13$. -/
theorem seventhRootsFactor_eq_map :
    seventhRootsFactor =
      (X ^ 6 - 8 * X ^ 4 + 19 * X ^ 2 - 13 : ℤ[X]).map (Int.castRingHom ℝ) := by
  obtain ⟨h1, h2, h3⟩ := seventhRoots_symm
  rw [seventhRootsFactor, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_singleton]
  simp only [Nat.cast_ofNat, Nat.cast_one, Polynomial.map_sub, Polynomial.map_add,
    Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_ofNat]
  generalize 3 + 2 * Real.cos (2 * π * 1 / 7) = a at h1 h2 h3 ⊢
  generalize 3 + 2 * Real.cos (2 * π * 2 / 7) = b at h1 h2 h3 ⊢
  generalize 3 + 2 * Real.cos (2 * π * 4 / 7) = c at h1 h2 h3 ⊢
  have hC1 := congrArg (C : ℝ → ℝ[X]) h1
  have hC2 := congrArg (C : ℝ → ℝ[X]) h2
  have hC3 := congrArg (C : ℝ → ℝ[X]) h3
  simp only [map_add, map_mul, map_ofNat] at hC1 hC2 hC3
  linear_combination (-X ^ 4) * hC1 + X ^ 2 * hC2 - hC3

/-- **Lemma 10.1.5, first polynomial, integer form.** If $(x^6 - 8x^4 + 19x^2 - 13)^k$ divides
the characteristic polynomial $P_n(x)$ of `extendGraph Γ v m` in $\mathbb{Z}[x]$, then
`k ≤ 2 * |V|`, uniformly in `m`. -/
theorem le_two_mul_card_of_seventhRootsIntFactor_pow_dvd {V : Type*} [Fintype V]
    [DecidableEq V] (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (v : V) (m : ℕ) {k : ℕ}
    (hdvd : (X ^ 6 - 8 * X ^ 4 + 19 * X ^ 2 - 13 : ℤ[X]) ^ k ∣ extendCharpoly Γ v m) :
    k ≤ 2 * Fintype.card V := by
  refine le_two_mul_card_of_seventhRootsFactor_pow_dvd Γ v m ?_
  rw [seventhRootsFactor_eq_map, ← Polynomial.map_pow]
  exact Polynomial.map_dvd _ hdvd

end Papers.arxiv_1004_0665
