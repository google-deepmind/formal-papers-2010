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

public import Papers.arxiv_1004_0665.Graph.Examples.ThreeFamilies
public import Mathlib.Combinatorics.SimpleGraph.Circulant

import Papers.arxiv_1004_0665.Graph.Examples.SeventhRoots
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Section 10: Corollary 10.1.10 in the paper's form, with its ten exceptional pairs

Corollary 10.1.10 of Calegari–Morrison–Snyder (arXiv:1004.0665v2) says that the graphs
$\Gamma_{i,n}$ of Example 10.1.9 are not principal graphs of subfactors for all $(i, n)$ outside
ten listed pairs, and then lists, as items (1) to (10), the value of $\lambda^2$ (the square of
the largest eigenvalue) for each of the ten pairs. Here $n$ is the number of vertices, so
$\Gamma_{1,n}$, $\Gamma_{2,n}$, $\Gamma_{3,n}$ are `extendGraph gamma1 0 (n - 7)`,
`extendGraph gamma2 0 (n - 6)`, `extendGraph gamma3 0 (n - 8)`.

## Main definitions

* `exceptionalPairs`: the ten pairs $(1,7)$, $(1,8)$, $(1,10)$, $(1,14)$, $(2,6)$, $(2,7)$,
  $(2,8)$, $(2,9)$, $(2,11)$, $(3,8)$.

## Main results

* `sq_adjSpectralRadius_not_cyclotomic_of_notMem_exceptionalPairs`: Corollary 10.1.10 indexed by
  pairs $(i, n)$ as in the paper: outside `exceptionalPairs`, the largest eigenvalue $\lambda$
  of $\Gamma_{i,n}$ is simple, $\lambda^2$ is not a cyclotomic integer and
  $\mathbb{Q}(\lambda^2)/\mathbb{Q}$ is not abelian.
* `sq_adjSpectralRadius_not_cyclotomic_of_threshold_le`: the thresholds $N(\Gamma_1) = 89$,
  $N(\Gamma_2) = 70$, $N(\Gamma_3) = 104$ of Example 10.1.9.
* Items (1) to (10) of Corollary 10.1.10:
  `sq_adjSpectralRadius_gamma1_seven` ($2 + \sqrt{2}$, with $\Gamma_{1,7} = A_7$),
  `sq_adjSpectralRadius_gamma1_eight` ($4$),
  `sq_adjSpectralRadius_gamma1_ten` ($(5 + \sqrt{13})/2$),
  `sq_adjSpectralRadius_gamma1_fourteen` (repaired, see below),
  `sq_adjSpectralRadius_gamma2_six` ($4$, with $\Gamma_{2,6}$ the hexagon $\widetilde{A_5}$),
  `sq_adjSpectralRadius_gamma2_seven` ($3 + \sqrt{2}$),
  `sq_adjSpectralRadius_gamma2_eight` ($(5 + \sqrt{17})/2$),
  `sq_adjSpectralRadius_gamma2_nine` ($(7 + \sqrt{5})/2$),
  `sq_adjSpectralRadius_gamma2_eleven`
  ($2 - \zeta^4 - \zeta^{-4} - \zeta^6 - \zeta^{-6}$, $\zeta = e^{2\pi i/13}$),
  `sq_adjSpectralRadius_gamma3_eight` and `nonempty_iso_gamma3_eight_gamma2_eight`
  ($\Gamma_{3,8} = \Gamma_{2,8}$).

## Source discrepancy in item (4)

Item (4) prints $\lambda^2 = 3 + \zeta + \zeta^{-1} + \zeta^3 + \zeta^{-3} + \zeta^4 + \zeta^{-4}$
with $\zeta^{13} = 1$ for $\Gamma_{1,14}$. The exponents $\pm 1, \pm 3, \pm 4$ are exactly the
nonzero squares modulo $13$, so for $\zeta \ne 1$ the printed expression is a root of
$y^2 - 5y + 3$ (it is $(5 \pm \sqrt{13})/2$, the value of item (3)), and for $\zeta = 1$ it is
$9$. The true value is the largest root of $y^3 - 8y^2 + 17y - 5$, approximately $4.3772$, and
the sharp fix is $\lambda^2 = 3 + \zeta^2 + \zeta^{-2} + \zeta^3 + \zeta^{-3}$ with
$\zeta = e^{2\pi i/13}$ (the exponents $\pm 2, \pm 3$ form a coset of the cubes modulo $13$).
`sq_adjSpectralRadius_gamma1_fourteen_eq_cyclotomic` proves the repaired formula and
`sq_adjSpectralRadius_gamma1_fourteen_ne_printed` proves that the printed formula fails for
every thirteenth root of unity.
-/

public section

open scoped BigOperators ComplexConjugate Matrix Polynomial Real
open Complex Matrix Polynomial SimpleGraph

namespace Papers.arxiv_1004_0665

/-! ### Corollary 10.1.10 indexed by pairs, and the thresholds of Example 10.1.9 -/

/-- The ten exceptional pairs $(i, n)$ of Corollary 10.1.10. -/
def exceptionalPairs : Finset (ℕ × ℕ) :=
  {(1, 7), (1, 8), (1, 10), (1, 14), (2, 6), (2, 7), (2, 8), (2, 9), (2, 11), (3, 8)}

/-- **Corollary 10.1.10**, indexed by pairs $(i, n)$ as printed. For every `m`, if the pair
$(1, 7 + m)$, respectively $(2, 6 + m)$, $(3, 8 + m)$, is not one of the ten exceptional pairs,
then the largest eigenvalue $\lambda$ of $\Gamma_{1, 7+m}$, respectively $\Gamma_{2, 6+m}$,
$\Gamma_{3, 8+m}$, is simple, $\lambda^2$ is not a cyclotomic integer, and
$\mathbb{Q}(\lambda^2)/\mathbb{Q}$ is not abelian. Every graph $\Gamma_{i,n}$ of Example 10.1.9
is of this form, since $\Gamma_i$ itself has $7$, $6$, $8$ vertices. -/
theorem sq_adjSpectralRadius_not_cyclotomic_of_notMem_exceptionalPairs (m : ℕ) :
    ((1, 7 + m) ∉ exceptionalPairs →
      (((extendCharpoly gamma1 0 m).map (Int.castRingHom ℂ)).rootMultiplicity
        ((extendGraph gamma1 0 m).adjSpectralRadius : ℂ) = 1) ∧
      ¬ IsCyclotomicInt (((extendGraph gamma1 0 m).adjSpectralRadius : ℂ) ^ 2) ∧
      ¬ IsAbelianGalois ℚ
        (IntermediateField.adjoin ℚ
          ({(((extendGraph gamma1 0 m).adjSpectralRadius : ℂ) ^ 2)} : Set ℂ))) ∧
    ((2, 6 + m) ∉ exceptionalPairs →
      (((extendCharpoly gamma2 0 m).map (Int.castRingHom ℂ)).rootMultiplicity
        ((extendGraph gamma2 0 m).adjSpectralRadius : ℂ) = 1) ∧
      ¬ IsCyclotomicInt (((extendGraph gamma2 0 m).adjSpectralRadius : ℂ) ^ 2) ∧
      ¬ IsAbelianGalois ℚ
        (IntermediateField.adjoin ℚ
          ({(((extendGraph gamma2 0 m).adjSpectralRadius : ℂ) ^ 2)} : Set ℂ))) ∧
    ((3, 8 + m) ∉ exceptionalPairs →
      (((extendCharpoly gamma3 0 m).map (Int.castRingHom ℂ)).rootMultiplicity
        ((extendGraph gamma3 0 m).adjSpectralRadius : ℂ) = 1) ∧
      ¬ IsCyclotomicInt (((extendGraph gamma3 0 m).adjSpectralRadius : ℂ) ^ 2) ∧
      ¬ IsAbelianGalois ℚ
        (IntermediateField.adjoin ℚ
          ({(((extendGraph gamma3 0 m).adjSpectralRadius : ℂ) ^ 2)} : Set ℂ))) := by
  refine ⟨fun h => sq_adjSpectralRadius_not_cyclotomic_gamma1 m fun hmem => h ?_,
    fun h => sq_adjSpectralRadius_not_cyclotomic_gamma2 m fun hmem => h ?_,
    fun h => sq_adjSpectralRadius_not_cyclotomic_gamma3 m fun hmem => h ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    simp only [exceptionalPairs, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
      true_and]
    omega
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    simp only [exceptionalPairs, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
      true_and]
    omega
  · simp only [exceptionalPairs, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
      true_and]
    omega

/-- **Example 10.1.9, thresholds.** The paper's general argument applies for
$n \ge N(\Gamma_1) = 89$, $n \ge N(\Gamma_2) = 70$ and $n \ge N(\Gamma_3) = 104$ vertices
respectively. In each of these ranges the largest eigenvalue $\lambda$ of $\Gamma_{i,n}$ is
simple, $\lambda^2$ is not a cyclotomic integer, and $\mathbb{Q}(\lambda^2)/\mathbb{Q}$ is not
abelian. (The same conclusion holds for all smaller $n$ outside `exceptionalPairs`; see
`sq_adjSpectralRadius_not_cyclotomic_of_notMem_exceptionalPairs`.) -/
theorem sq_adjSpectralRadius_not_cyclotomic_of_threshold_le (m : ℕ) :
    (89 ≤ 7 + m →
      (((extendCharpoly gamma1 0 m).map (Int.castRingHom ℂ)).rootMultiplicity
        ((extendGraph gamma1 0 m).adjSpectralRadius : ℂ) = 1) ∧
      ¬ IsCyclotomicInt (((extendGraph gamma1 0 m).adjSpectralRadius : ℂ) ^ 2) ∧
      ¬ IsAbelianGalois ℚ
        (IntermediateField.adjoin ℚ
          ({(((extendGraph gamma1 0 m).adjSpectralRadius : ℂ) ^ 2)} : Set ℂ))) ∧
    (70 ≤ 6 + m →
      (((extendCharpoly gamma2 0 m).map (Int.castRingHom ℂ)).rootMultiplicity
        ((extendGraph gamma2 0 m).adjSpectralRadius : ℂ) = 1) ∧
      ¬ IsCyclotomicInt (((extendGraph gamma2 0 m).adjSpectralRadius : ℂ) ^ 2) ∧
      ¬ IsAbelianGalois ℚ
        (IntermediateField.adjoin ℚ
          ({(((extendGraph gamma2 0 m).adjSpectralRadius : ℂ) ^ 2)} : Set ℂ))) ∧
    (104 ≤ 8 + m →
      (((extendCharpoly gamma3 0 m).map (Int.castRingHom ℂ)).rootMultiplicity
        ((extendGraph gamma3 0 m).adjSpectralRadius : ℂ) = 1) ∧
      ¬ IsCyclotomicInt (((extendGraph gamma3 0 m).adjSpectralRadius : ℂ) ^ 2) ∧
      ¬ IsAbelianGalois ℚ
        (IntermediateField.adjoin ℚ
          ({(((extendGraph gamma3 0 m).adjSpectralRadius : ℂ) ^ 2)} : Set ℂ))) := by
  refine ⟨fun h => sq_adjSpectralRadius_not_cyclotomic_gamma1 m fun hmem => ?_,
    fun h => sq_adjSpectralRadius_not_cyclotomic_gamma2 m fun hmem => ?_,
    fun h => sq_adjSpectralRadius_not_cyclotomic_gamma3 m (by omega)⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    omega
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    omega

/-! ### Computing the squared spectral radius from a factored characteristic polynomial -/

/-- If the characteristic polynomial of `extendGraph Γ v m` is `X ^ e * Q(X ^ 2)` and `y > 0`
is the largest real root of `Q`, then the squared spectral radius is `y`. -/
private lemma sq_adjSpectralRadius_extendGraph_eq {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (v : V) (m e : ℕ) (Q : ℤ[X])
    (hP : extendCharpoly Γ v m = X ^ e * Q.comp (X ^ 2)) {y : ℝ} (hy : 0 < y)
    (hQy : Polynomial.aeval y Q = 0)
    (huniq : ∀ z : ℝ, y ≤ z → Polynomial.aeval z Q = 0 → z = y) :
    (extendGraph Γ v m).adjSpectralRadius ^ 2 = y := by
  have : Nonempty (V ⊕ Fin m) := ⟨Sum.inl v⟩
  have hev : ∀ x : ℝ, Polynomial.aeval (x : ℂ) (extendCharpoly Γ v m) =
      ((x ^ e * Polynomial.aeval (x ^ 2) Q : ℝ) : ℂ) := by
    intro x
    have h := Polynomial.aeval_algebraMap_apply ℂ (x ^ 2) Q
    rw [Complex.coe_algebraMap] at h
    rw [hP, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_comp, map_pow,
      Polynomial.aeval_X, Complex.ofReal_mul, ← h]
    push_cast
    rfl
  -- `√y` is an eigenvalue, hence at most the spectral radius.
  have hx0 : 0 < √y := Real.sqrt_pos.mpr hy
  have hroot0 : Polynomial.aeval ((√y : ℝ) : ℂ) (extendCharpoly Γ v m) = 0 := by
    rw [hev, Real.sq_sqrt hy.le, hQy, mul_zero, Complex.ofReal_zero]
  obtain ⟨i, hi⟩ := isReal_of_aeval_extendCharpoly_eq_zero Γ v m hroot0
  have hle : √y ≤ (extendGraph Γ v m).adjSpectralRadius := by
    have h := SimpleGraph.abs_adjEigenvalues_le_adjSpectralRadius (extendGraph Γ v m) i
    rwa [← Complex.ofReal_injective hi, abs_of_pos hx0] at h
  -- The spectral radius is itself a root.
  have hrootρ : Polynomial.aeval (((extendGraph Γ v m).adjSpectralRadius : ℝ) : ℂ)
      (extendCharpoly Γ v m) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, algebraMap_int_eq,
      extendCharpoly_map_complex, Polynomial.eval_prod]
    refine Finset.prod_eq_zero (i := ⟨0, Fintype.card_pos⟩) (Finset.mem_univ _) ?_
    rw [← SimpleGraph.adjSpectralRadius_eq_adjEigenvalues_zero]
    simp
  rw [hev] at hrootρ
  have hρ := Complex.ofReal_eq_zero.mp hrootρ
  have hQρ : Polynomial.aeval ((extendGraph Γ v m).adjSpectralRadius ^ 2) Q = 0 :=
    (mul_eq_zero.mp hρ).resolve_left (pow_pos (hx0.trans_le hle) e).ne'
  refine huniq _ ?_ hQρ
  calc y = √y ^ 2 := (Real.sq_sqrt hy.le).symm
    _ ≤ _ := pow_le_pow_left₀ hx0.le hle 2

private lemma aeval_listToPoly_nil (z : ℝ) : Polynomial.aeval z (listToPoly []) = 0 := by
  rw [listToPoly_nil, map_zero]

private lemma aeval_listToPoly_cons (z : ℝ) (a : ℤ) (as : List ℤ) :
    Polynomial.aeval z (listToPoly (a :: as)) =
      (a : ℝ) + z * Polynomial.aeval z (listToPoly as) := by
  rw [listToPoly_cons, map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C]
  rfl

private lemma eq_of_mul_mul_sub_eq_zero {r f z y : ℝ} (h : r * f * (z - y) = 0) (hr : 0 < r)
    (hf : 0 < f) : z = y :=
  sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (mul_pos hr hf).ne')

/-! ### Thirteenth roots of unity -/

/-- `c13 k = 2 cos(2πk/13)`, that is `ζ ^ k + ζ ^ (-k)` for `ζ = exp(2πi/13)`. -/
private noncomputable def c13 (k : ℕ) : ℝ := 2 * Real.cos (2 * π * k / 13)

private lemma c13_mul (j k : ℕ) (h : k ≤ j) : c13 j * c13 k = c13 (j + k) + c13 (j - k) := by
  simp only [c13]
  push_cast [Nat.cast_sub h]
  rw [show (2 * π * ((j : ℝ) + k) / 13 : ℝ) = 2 * π * j / 13 + 2 * π * k / 13 by ring,
    show (2 * π * ((j : ℝ) - k) / 13 : ℝ) = 2 * π * j / 13 - 2 * π * k / 13 from by ring]
  linear_combination 2 * two_mul_cos_mul_cos (2 * π * j / 13) (2 * π * k / 13)

private lemma c13_reflect (k : ℕ) (hk : k ≤ 13) : c13 (13 - k) = c13 k := by
  simp only [c13]
  push_cast [Nat.cast_sub hk]
  rw [show (2 * π * (13 - (k : ℝ)) / 13 : ℝ) = 2 * π - 2 * π * k / 13 by ring,
    Real.cos_two_pi_sub]

private lemma c13_zero : c13 0 = 2 := by simp [c13]

private lemma c13_sum : c13 1 + c13 2 + c13 3 + c13 4 + c13 5 + c13 6 = -1 := by
  have h : ∑ k ∈ Finset.range 13, c13 k = 0 := by
    have h0 := sum_range_cos_two_pi_mul_div_eq_zero 13 (by norm_num)
    simp only [c13, ← Finset.mul_sum]
    rw [Nat.cast_ofNat] at h0
    rw [h0, mul_zero]
  have e7 : c13 7 = c13 6 := c13_reflect 6 (by norm_num)
  have e8 : c13 8 = c13 5 := c13_reflect 5 (by norm_num)
  have e9 : c13 9 = c13 4 := c13_reflect 4 (by norm_num)
  have e10 : c13 10 = c13 3 := c13_reflect 3 (by norm_num)
  have e11 : c13 11 = c13 2 := c13_reflect 2 (by norm_num)
  have e12 : c13 12 = c13 1 := c13_reflect 1 (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, c13_zero, e7, e8, e9, e10, e11,
    e12] at h
  linarith

/-- The cubic Gaussian periods `c13 2 + c13 3` and `c13 4 + c13 6` are roots of
`u ^ 3 + u ^ 2 - 4 u + 1`. -/
private lemma c13_period_cubic :
    (c13 2 + c13 3) ^ 3 + (c13 2 + c13 3) ^ 2 - 4 * (c13 2 + c13 3) + 1 = 0 ∧
    (c13 4 + c13 6) ^ 3 + (c13 4 + c13 6) ^ 2 - 4 * (c13 4 + c13 6) + 1 = 0 := by
  have e7 : c13 7 = c13 6 := c13_reflect 6 (by norm_num)
  have e8 : c13 8 = c13 5 := c13_reflect 5 (by norm_num)
  have e9 : c13 9 = c13 4 := c13_reflect 4 (by norm_num)
  have e10 : c13 10 = c13 3 := c13_reflect 3 (by norm_num)
  have e11 : c13 11 = c13 2 := c13_reflect 2 (by norm_num)
  have e12 : c13 12 = c13 1 := c13_reflect 1 (by norm_num)
  have h22 : c13 2 * c13 2 = c13 4 + c13 0 := c13_mul 2 2 (by norm_num)
  have h32 : c13 3 * c13 2 = c13 5 + c13 1 := c13_mul 3 2 (by norm_num)
  have h33 : c13 3 * c13 3 = c13 6 + c13 0 := c13_mul 3 3 (by norm_num)
  have h42 : c13 4 * c13 2 = c13 6 + c13 2 := c13_mul 4 2 (by norm_num)
  have h62 : c13 6 * c13 2 = c13 8 + c13 4 := c13_mul 6 2 (by norm_num)
  have h43 : c13 4 * c13 3 = c13 7 + c13 1 := c13_mul 4 3 (by norm_num)
  have h63 : c13 6 * c13 3 = c13 9 + c13 3 := c13_mul 6 3 (by norm_num)
  have h21 : c13 2 * c13 1 = c13 3 + c13 1 := c13_mul 2 1 (by norm_num)
  have h31 : c13 3 * c13 1 = c13 4 + c13 2 := c13_mul 3 1 (by norm_num)
  have h52 : c13 5 * c13 2 = c13 7 + c13 3 := c13_mul 5 2 (by norm_num)
  have h53 : c13 5 * c13 3 = c13 8 + c13 2 := c13_mul 5 3 (by norm_num)
  have h44 : c13 4 * c13 4 = c13 8 + c13 0 := c13_mul 4 4 (by norm_num)
  have h64 : c13 6 * c13 4 = c13 10 + c13 2 := c13_mul 6 4 (by norm_num)
  have h66 : c13 6 * c13 6 = c13 12 + c13 0 := c13_mul 6 6 (by norm_num)
  have h54 : c13 5 * c13 4 = c13 9 + c13 1 := c13_mul 5 4 (by norm_num)
  have h41 : c13 4 * c13 1 = c13 5 + c13 3 := c13_mul 4 1 (by norm_num)
  have h65 : c13 6 * c13 5 = c13 11 + c13 1 := c13_mul 6 5 (by norm_num)
  have h61 : c13 6 * c13 1 = c13 7 + c13 5 := c13_mul 6 1 (by norm_num)
  rw [c13_zero] at h22 h33 h44 h66
  rw [e7] at h43 h52 h61
  rw [e8] at h62 h53 h44
  rw [e9] at h63 h54
  rw [e10] at h64
  rw [e11] at h65
  rw [e12] at h66
  have hsum := c13_sum
  constructor
  · linear_combination (c13 2 + c13 3 + 1) * (h22 + 2 * h32 + h33) + h42 + h62 + h43 + h63 +
      2 * (h21 + h31 + h52 + h53) + 5 * hsum
  · linear_combination (c13 4 + c13 6 + 1) * (h44 + 2 * h64 + h66) + h54 + h41 + h65 + h61 +
      2 * (h42 + h62 + h43 + h63) + 5 * hsum

private lemma one_lt_c13_two : 1 < c13 2 := by
  have h : Real.cos (π / 3) < Real.cos (2 * π * (2 : ℕ) / 13) := by
    apply Real.cos_lt_cos_of_nonneg_of_le_pi_div_two
    · positivity
    · linarith [Real.pi_pos]
    · push_cast
      linarith [Real.pi_pos]
  rw [Real.cos_pi_div_three] at h
  simp only [c13]
  linarith

private lemma c13_three_pos : 0 < c13 3 := by
  have h : 0 < Real.cos (2 * π * (3 : ℕ) / 13) := by
    apply Real.cos_pos_of_mem_Ioo
    constructor <;> push_cast <;> linarith [Real.pi_pos]
  simp only [c13]
  linarith

private lemma c13_four_neg : c13 4 < 0 := by
  have h : Real.cos (2 * π * (4 : ℕ) / 13) < 0 := by
    apply Real.cos_neg_of_pi_div_two_lt_of_lt <;> push_cast <;> linarith [Real.pi_pos]
  simp only [c13]
  linarith

private lemma c13_six_lt : c13 6 < -19 / 10 := by
  have h : Real.cos (2 * π * (6 : ℕ) / 13) = -Real.cos (π / 13) := by
    rw [← Real.cos_pi_sub]
    congr 1
    push_cast
    ring
  have hb := Real.one_sub_sq_div_two_le_cos (x := π / 13)
  have hpi : π / 13 < 1 / 4 := by linarith [Real.pi_lt_d2]
  have hpos : 0 < π / 13 := by positivity
  have hsq : (π / 13) ^ 2 < 1 / 16 := by nlinarith
  simp only [c13]
  rw [h]
  linarith

/-- `ζ ^ k + ζ⁻¹ ^ k = 2 cos(2πk/13)` for `ζ = exp(2πi/13)`. -/
private lemma exp_pow_add_inv_pow_eq_c13 (k : ℕ) :
    Complex.exp (2 * π * Complex.I / 13) ^ k + (Complex.exp (2 * π * Complex.I / 13))⁻¹ ^ k =
      ((c13 k : ℝ) : ℂ) := by
  rw [← Complex.exp_neg, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
  simp only [c13]
  push_cast
  rw [Complex.two_cos]
  congr 2 <;> ring

/-! ### Items (1) to (4): the family $\Gamma_{1,n}$ -/

/-- **Corollary 10.1.10 (1), graph.** $\Gamma_{1,7}$ is the Dynkin diagram $A_7$. -/
theorem nonempty_iso_gamma1_seven_pathGraph :
    Nonempty (extendGraph gamma1 0 0 ≃g pathGraph 7) := by
  refine ⟨(extendGraphZeroIso gamma1 0).trans
    { toFun := ![3, 2, 1, 0, 4, 5, 6]
      invFun := ![3, 2, 1, 0, 4, 5, 6]
      left_inv := by decide
      right_inv := by decide
      map_rel_iff' := ?_ }⟩
  intro a b
  rw [pathGraph_adj]
  revert a b
  decide

/-- **Corollary 10.1.10 (1).** For $\Gamma_{1,7} = A_7$,
$\lambda^2 = (2\cos(\pi/8))^2 = 2 + \sqrt{2}$. -/
theorem sq_adjSpectralRadius_gamma1_seven :
    (extendGraph gamma1 0 0).adjSpectralRadius ^ 2 = 2 + √2 ∧
      (2 * Real.cos (π / 8)) ^ 2 = 2 + √2 := by
  have hs : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨sq_adjSpectralRadius_extendGraph_eq gamma1 0 0 _ _ gamma1_Q_inits.left (by positivity)
    ?_ ?_, ?_⟩
  · simp only [q10Coeffs, aeval_listToPoly_cons, aeval_listToPoly_nil]
    push_cast
    linear_combination √2 * hs
  · intro z hz hQ
    simp only [q10Coeffs, aeval_listToPoly_cons, aeval_listToPoly_nil] at hQ
    push_cast at hQ
    refine eq_of_mul_mul_sub_eq_zero (r := z - 2) (f := z - (2 - √2)) ?_ (by linarith)
      (by linarith)
    linear_combination hQ - (z - 2) * hs
  · rw [Real.cos_pi_div_eight, mul_div_cancel₀ _ (two_ne_zero), Real.sq_sqrt (by positivity)]

/-- **Corollary 10.1.10 (2).** For $\Gamma_{1,8}$, the extended Dynkin diagram
$\widetilde{E_7}$ (the tree with arms of lengths $3$, $3$, $1$), $\lambda^2 = 4$. -/
theorem sq_adjSpectralRadius_gamma1_eight :
    (extendGraph gamma1 0 1).adjSpectralRadius ^ 2 = 4 := by
  refine sq_adjSpectralRadius_extendGraph_eq gamma1 0 1 _ _ gamma1_Q_inits.right.left (by norm_num)
    ?_ ?_
  · simp only [q11Coeffs, aeval_listToPoly_cons, aeval_listToPoly_nil]
    norm_num
  · intro z hz hQ
    simp only [q11Coeffs, aeval_listToPoly_cons, aeval_listToPoly_nil] at hQ
    push_cast at hQ
    refine eq_of_mul_mul_sub_eq_zero (r := (z - 1) * (z - 2)) (f := z) ?_
      (mul_pos (by linarith) (by linarith)) (by linarith)
    linear_combination hQ

/-- **Corollary 10.1.10 (3).** For $\Gamma_{1,10}$ (the principal graph of the Haagerup
subfactor), $\lambda^2 = (5 + \sqrt{13})/2$. -/
theorem sq_adjSpectralRadius_gamma1_ten :
    (extendGraph gamma1 0 3).adjSpectralRadius ^ 2 = (5 + √13) / 2 := by
  have hs : (√13 : ℝ) ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  have hs0 : (0 : ℝ) < √13 := Real.sqrt_pos.mpr (by norm_num)
  refine sq_adjSpectralRadius_extendGraph_eq gamma1 0 3 _ _ gamma1_Q_inits.right.right.right
    (by positivity) ?_ ?_
  · simp only [q13Coeffs, aeval_listToPoly_cons, aeval_listToPoly_nil]
    push_cast
    linear_combination ((5 + √13) / 2 * ((5 + √13) / 2 - 2) ^ 2 / 4) * hs
  · intro z hz hQ
    simp only [q13Coeffs, aeval_listToPoly_cons, aeval_listToPoly_nil] at hQ
    push_cast at hQ
    have hz2 : 2 < z := by linarith
    refine eq_of_mul_mul_sub_eq_zero (r := z * (z - 2) ^ 2) (f := z - (5 - √13) / 2) ?_
      (mul_pos (by linarith) (pow_pos (by linarith) 2)) (by linarith)
    linear_combination hQ - (z * (z - 2) ^ 2 / 4) * hs

/-- The characteristic polynomial of $\Gamma_{1,14}$ is
$x^2 (x^2 - 1)(x^2 - 2)^2 (x^6 - 8x^4 + 17x^2 - 5)$, here in coefficient-list form. -/
private lemma gamma1_charpoly_seven :
    extendCharpoly gamma1 0 7 =
      X ^ 0 * (listToPoly [0, 20, -108, 193, -158, 65, -13, 1]).comp (X ^ 2) := by
  have h := qAdvance_sound gamma1 0 1 q11Coeffs q13Coeffs gamma1_Q_inits.right.left
    gamma1_Q_inits.right.right.right 3
  have h1 : (qAdvance 3 q11Coeffs q13Coeffs).fst = [0, 20, -108, 193, -158, 65, -13, 1] := by
    decide
  rcases hpc : qAdvance 3 q11Coeffs q13Coeffs with ⟨prev, curr⟩
  rw [hpc] at h h1
  subst h1
  exact h.left

/-- **Corollary 10.1.10 (4), repaired, real form.** For $\Gamma_{1,14}$ (the principal graph of
the extended Haagerup subfactor), $\lambda^2 = 3 + 2\cos(4\pi/13) + 2\cos(6\pi/13)$, the largest
root of $y^3 - 8y^2 + 17y - 5$. -/
theorem sq_adjSpectralRadius_gamma1_fourteen :
    (extendGraph gamma1 0 7).adjSpectralRadius ^ 2 =
        3 + 2 * Real.cos (4 * π / 13) + 2 * Real.cos (6 * π / 13) ∧
      (3 + 2 * Real.cos (4 * π / 13) + 2 * Real.cos (6 * π / 13)) ^ 3 -
        8 * (3 + 2 * Real.cos (4 * π / 13) + 2 * Real.cos (6 * π / 13)) ^ 2 +
        17 * (3 + 2 * Real.cos (4 * π / 13) + 2 * Real.cos (6 * π / 13)) - 5 = 0 ∧
      4 < 3 + 2 * Real.cos (4 * π / 13) + 2 * Real.cos (6 * π / 13) := by
  have e2 : 2 * Real.cos (4 * π / 13) = c13 2 := by
    simp only [c13]
    congr 2
    push_cast
    ring
  have e3 : 2 * Real.cos (6 * π / 13) = c13 3 := by
    simp only [c13]
    congr 2
    push_cast
    ring
  rw [e2, e3]
  have h2 := one_lt_c13_two
  have h3 := c13_three_pos
  have hK : (3 + c13 2 + c13 3) ^ 3 - 8 * (3 + c13 2 + c13 3) ^ 2 +
      17 * (3 + c13 2 + c13 3) - 5 = 0 := by
    linear_combination c13_period_cubic.left
  have hy4 : 4 < 3 + c13 2 + c13 3 := by linarith
  refine ⟨?_, hK, hy4⟩
  generalize 3 + c13 2 + c13 3 = y at hK hy4 ⊢
  refine sq_adjSpectralRadius_extendGraph_eq gamma1 0 7 _ _ gamma1_charpoly_seven
    (by linarith) ?_ ?_
  · simp only [aeval_listToPoly_cons, aeval_listToPoly_nil]
    push_cast
    linear_combination (y * (y - 1) * (y - 2) ^ 2) * hK
  · intro z hz hQ
    simp only [aeval_listToPoly_cons, aeval_listToPoly_nil] at hQ
    push_cast at hQ
    refine eq_of_mul_mul_sub_eq_zero (r := z * (z - 1) * (z - 2) ^ 2)
      (f := z ^ 2 + z * y + y ^ 2 - 8 * z - 8 * y + 17) ?_
      (mul_pos (mul_pos (by linarith) (by linarith)) (pow_pos (by linarith) 2)) ?_
    · linear_combination hQ - (z * (z - 1) * (z - 2) ^ 2) * hK
    · nlinarith [mul_nonneg (sub_nonneg.mpr hz) (sub_pos.mpr hy4).le,
        mul_pos (sub_pos.mpr hy4) (sub_pos.mpr hy4), sq_nonneg (z - y)]

/-- **Corollary 10.1.10 (4), repaired.** For $\Gamma_{1,14}$,
$\lambda^2 = 3 + \zeta^2 + \zeta^{-2} + \zeta^3 + \zeta^{-3}$ with $\zeta = e^{2\pi i/13}$.
The paper prints the exponents $\pm 1, \pm 3, \pm 4$, which give the value of item (3) instead;
see `sq_adjSpectralRadius_gamma1_fourteen_ne_printed`. -/
theorem sq_adjSpectralRadius_gamma1_fourteen_eq_cyclotomic (ζ : ℂ)
    (hζ : ζ = Complex.exp (2 * π * Complex.I / 13)) :
    ((extendGraph gamma1 0 7).adjSpectralRadius : ℂ) ^ 2 =
      3 + ζ ^ 2 + ζ⁻¹ ^ 2 + ζ ^ 3 + ζ⁻¹ ^ 3 := by
  have h2 := exp_pow_add_inv_pow_eq_c13 2
  have h3 := exp_pow_add_inv_pow_eq_c13 3
  rw [← hζ] at h2 h3
  have h := congrArg (Complex.ofReal) sq_adjSpectralRadius_gamma1_fourteen.left
  have e2 : 2 * Real.cos (4 * π / 13) = c13 2 := by
    simp only [c13]
    congr 2
    push_cast
    ring
  have e3 : 2 * Real.cos (6 * π / 13) = c13 3 := by
    simp only [c13]
    congr 2
    push_cast
    ring
  rw [e2, e3] at h
  push_cast at h
  rw [h]
  linear_combination -h2 - h3

/-- **Corollary 10.1.10 (4), source discrepancy.** The formula printed in the paper,
$\lambda^2 = 3 + \zeta + \zeta^{-1} + \zeta^3 + \zeta^{-3} + \zeta^4 + \zeta^{-4}$ with
$\zeta^{13} = 1$, does not hold for $\Gamma_{1,14}$ for any thirteenth root of unity $\zeta$:
the printed expression is $9$ or a root of $y^2 - 5y + 3$, while $\lambda^2 > 4$ is a root of
$y^3 - 8y^2 + 17y - 5$. -/
theorem sq_adjSpectralRadius_gamma1_fourteen_ne_printed (ζ : ℂ) (hζ : ζ ^ 13 = 1) :
    ((extendGraph gamma1 0 7).adjSpectralRadius : ℂ) ^ 2 ≠
      3 + ζ + ζ⁻¹ + ζ ^ 3 + ζ⁻¹ ^ 3 + ζ ^ 4 + ζ⁻¹ ^ 4 := by
  obtain ⟨hρ, hK, hy4⟩ := sq_adjSpectralRadius_gamma1_fourteen
  rw [← hρ] at hK hy4
  generalize (extendGraph gamma1 0 7).adjSpectralRadius = ρ at hK hy4 ⊢
  have hζ0 : ζ ≠ 0 := fun h0 => by simp [h0] at hζ
  have hinv : ζ⁻¹ = ζ ^ 12 := by
    field_simp
    linear_combination -hζ
  have h36 : (ζ ^ 12) ^ 3 = ζ ^ 10 := by
    linear_combination (ζ ^ 23 + ζ ^ 10) * hζ
  have h48 : (ζ ^ 12) ^ 4 = ζ ^ 9 := by
    linear_combination (ζ ^ 35 + ζ ^ 22 + ζ ^ 9) * hζ
  rw [hinv, h36, h48]
  intro heq
  -- The printed expression `v` satisfies `(ζ - 1) * (v ^ 2 - 5 * v + 3) = 0`.
  have hquad : (ζ - 1) * (((ρ : ℂ) ^ 2) ^ 2 - 5 * (ρ : ℂ) ^ 2 + 3) = 0 := by
    rw [heq]
    linear_combination (3 + (ζ - 1) * (6 + 2 * ζ + 2 * ζ ^ 2 + 2 * ζ ^ 3 + ζ ^ 5 + 2 * ζ ^ 6 +
      ζ ^ 7 + 2 * ζ ^ 8 + 2 * ζ ^ 9 + ζ ^ 11)) * hζ
  rcases mul_eq_zero.mp hquad with h1 | hq
  · have hone : ζ = 1 := sub_eq_zero.mp h1
    rw [hone] at heq
    have h9 : ρ ^ 2 = 9 := by
      apply Complex.ofReal_injective
      rw [Complex.ofReal_pow, heq]
      norm_num
    rw [h9] at hK
    norm_num at hK
  · have hq' : (ρ ^ 2) ^ 2 - 5 * ρ ^ 2 + 3 = 0 := by exact_mod_cast hq
    have h4 : ρ ^ 2 = 4 := by linear_combination (ρ ^ 2 - 3) * hq' - hK
    linarith

/-! ### Items (5) to (9): the family $\Gamma_{2,n}$ -/

/-- **Corollary 10.1.10 (5), graph.** $\Gamma_{2,6}$ is the hexagon, the extended Dynkin
diagram $\widetilde{A_5}$. -/
theorem nonempty_iso_gamma2_six_cycleGraph :
    Nonempty (extendGraph gamma2 0 0 ≃g cycleGraph 6) := by
  refine ⟨(extendGraphZeroIso gamma2 0).trans
    { toFun := ![0, 1, 2, 3, 5, 4]
      invFun := ![0, 1, 2, 3, 5, 4]
      left_inv := by decide
      right_inv := by decide
      map_rel_iff' := ?_ }⟩
  intro a b
  rw [cycleGraph_adj]
  revert a b
  decide

/-- **Corollary 10.1.10 (5).** For $\Gamma_{2,6} = \widetilde{A_5}$, $\lambda^2 = 4$. -/
theorem sq_adjSpectralRadius_gamma2_six :
    (extendGraph gamma2 0 0).adjSpectralRadius ^ 2 = 4 := by
  refine sq_adjSpectralRadius_extendGraph_eq gamma2 0 0 _ _ gamma2_Q_inits.left (by norm_num)
    ?_ ?_
  · simp only [q20Coeffs, aeval_listToPoly_cons, aeval_listToPoly_nil]
    norm_num
  · intro z hz hQ
    simp only [q20Coeffs, aeval_listToPoly_cons, aeval_listToPoly_nil] at hQ
    push_cast at hQ
    refine eq_of_mul_mul_sub_eq_zero (r := z - 1) (f := z - 1) ?_ (by linarith) (by linarith)
    linear_combination hQ

/-- **Corollary 10.1.10 (6).** For $\Gamma_{2,7}$, $\lambda^2 = 3 + \sqrt{2}$. -/
theorem sq_adjSpectralRadius_gamma2_seven :
    (extendGraph gamma2 0 1).adjSpectralRadius ^ 2 = 3 + √2 := by
  have hs : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
  refine sq_adjSpectralRadius_extendGraph_eq gamma2 0 1 _ _ gamma2_Q_inits.right.left
    (by positivity) ?_ ?_
  · simp only [q21Coeffs, aeval_listToPoly_cons, aeval_listToPoly_nil]
    push_cast
    linear_combination (2 + √2) * hs
  · intro z hz hQ
    simp only [q21Coeffs, aeval_listToPoly_cons, aeval_listToPoly_nil] at hQ
    push_cast at hQ
    refine eq_of_mul_mul_sub_eq_zero (r := z - 1) (f := z - (3 - √2)) ?_ (by linarith)
      (by linarith)
    linear_combination hQ - (z - 1) * hs

/-- The largest real root of `(z - 1) (z - 2) (z ^ 2 - 5 z + 2)` is `(5 + √17) / 2`. -/
private lemma q22_root :
    Polynomial.aeval ((5 + √17) / 2 : ℝ) (listToPoly q22Coeffs) = 0 ∧
      ∀ z : ℝ, (5 + √17) / 2 ≤ z → Polynomial.aeval z (listToPoly q22Coeffs) = 0 →
        z = (5 + √17) / 2 := by
  have hs : (√17 : ℝ) ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  have hs0 : (0 : ℝ) < √17 := Real.sqrt_pos.mpr (by norm_num)
  constructor
  · simp only [q22Coeffs, aeval_listToPoly_cons, aeval_listToPoly_nil]
    push_cast
    linear_combination (((5 + √17) / 2 - 1) * ((5 + √17) / 2 - 2) / 4) * hs
  · intro z hz hQ
    simp only [q22Coeffs, aeval_listToPoly_cons, aeval_listToPoly_nil] at hQ
    push_cast at hQ
    refine eq_of_mul_mul_sub_eq_zero (r := (z - 1) * (z - 2)) (f := z - (5 - √17) / 2) ?_
      (mul_pos (by linarith) (by linarith)) (by linarith)
    linear_combination hQ - ((z - 1) * (z - 2) / 4) * hs

/-- **Corollary 10.1.10 (7).** For $\Gamma_{2,8}$, $\lambda^2 = (5 + \sqrt{17})/2$. -/
theorem sq_adjSpectralRadius_gamma2_eight :
    (extendGraph gamma2 0 2).adjSpectralRadius ^ 2 = (5 + √17) / 2 :=
  sq_adjSpectralRadius_extendGraph_eq gamma2 0 2 _ _ gamma2_Q_inits.right.right.left
    (by positivity) q22_root.left q22_root.right

/-- **Corollary 10.1.10 (8).** For $\Gamma_{2,9}$, $\lambda^2 = (7 + \sqrt{5})/2$. -/
theorem sq_adjSpectralRadius_gamma2_nine :
    (extendGraph gamma2 0 3).adjSpectralRadius ^ 2 = (7 + √5) / 2 := by
  have hs : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs0 : (0 : ℝ) < √5 := Real.sqrt_pos.mpr (by norm_num)
  have hs3 : (√5 : ℝ) < 3 := by nlinarith
  refine sq_adjSpectralRadius_extendGraph_eq gamma2 0 3 _ _ gamma2_Q_inits.right.right.right
    (by positivity) ?_ ?_
  · simp only [q23Coeffs, aeval_listToPoly_cons, aeval_listToPoly_nil]
    push_cast
    linear_combination (((7 + √5) / 2 - 1) ^ 2 / 4) * hs
  · intro z hz hQ
    simp only [q23Coeffs, aeval_listToPoly_cons, aeval_listToPoly_nil] at hQ
    push_cast at hQ
    refine eq_of_mul_mul_sub_eq_zero (r := (z - 1) ^ 2) (f := z - (7 - √5) / 2) ?_
      (pow_pos (by linarith) 2) (by linarith)
    linear_combination hQ - ((z - 1) ^ 2 / 4) * hs

/-- The characteristic polynomial of $\Gamma_{2,11}$ is
$x (x^2 - 1)(x^2 - 3)(x^6 - 7x^4 + 12x^2 - 5)$, here in coefficient-list form. -/
private lemma gamma2_charpoly_five :
    extendCharpoly gamma2 0 5 = X ^ 1 * (listToPoly [-15, 56, -74, 43, -11, 1]).comp (X ^ 2) := by
  have h := qAdvance_sound gamma2 0 1 q21Coeffs q23Coeffs gamma2_Q_inits.right.left
    gamma2_Q_inits.right.right.right 2
  have h1 : (qAdvance 2 q21Coeffs q23Coeffs).fst = [-15, 56, -74, 43, -11, 1] := by decide
  rcases hpc : qAdvance 2 q21Coeffs q23Coeffs with ⟨prev, curr⟩
  rw [hpc] at h h1
  subst h1
  exact h.left

/-- **Corollary 10.1.10 (9), real form.** For $\Gamma_{2,11}$,
$\lambda^2 = 2 - 2\cos(8\pi/13) - 2\cos(12\pi/13)$, the largest root of
$y^3 - 7y^2 + 12y - 5$. -/
theorem sq_adjSpectralRadius_gamma2_eleven :
    (extendGraph gamma2 0 5).adjSpectralRadius ^ 2 =
      2 - 2 * Real.cos (8 * π / 13) - 2 * Real.cos (12 * π / 13) := by
  have e4 : 2 * Real.cos (8 * π / 13) = c13 4 := by
    simp only [c13]
    congr 2
    push_cast
    ring
  have e6 : 2 * Real.cos (12 * π / 13) = c13 6 := by
    simp only [c13]
    congr 2
    push_cast
    ring
  rw [e4, e6]
  have h4 := c13_four_neg
  have h6 := c13_six_lt
  have hK : (2 - c13 4 - c13 6) ^ 3 - 7 * (2 - c13 4 - c13 6) ^ 2 +
      12 * (2 - c13 4 - c13 6) - 5 = 0 := by
    linear_combination -c13_period_cubic.right
  have hy : 39 / 10 < 2 - c13 4 - c13 6 := by linarith
  generalize 2 - c13 4 - c13 6 = y at hK hy ⊢
  refine sq_adjSpectralRadius_extendGraph_eq gamma2 0 5 _ _ gamma2_charpoly_five
    (by linarith) ?_ ?_
  · simp only [aeval_listToPoly_cons, aeval_listToPoly_nil]
    push_cast
    linear_combination ((y - 1) * (y - 3)) * hK
  · intro z hz hQ
    simp only [aeval_listToPoly_cons, aeval_listToPoly_nil] at hQ
    push_cast at hQ
    refine eq_of_mul_mul_sub_eq_zero (r := (z - 1) * (z - 3))
      (f := z ^ 2 + z * y + y ^ 2 - 7 * z - 7 * y + 12) ?_
      (mul_pos (by linarith) (by linarith)) ?_
    · linear_combination hQ - ((z - 1) * (z - 3)) * hK
    · nlinarith [mul_nonneg (sub_nonneg.mpr hz) (sub_pos.mpr hy).le,
        mul_pos (sub_pos.mpr hy) (sub_pos.mpr hy), sq_nonneg (z - y)]

/-- **Corollary 10.1.10 (9).** For $\Gamma_{2,11}$,
$\lambda^2 = 2 - \zeta^4 - \zeta^{-4} - \zeta^6 - \zeta^{-6}$ with $\zeta = e^{2\pi i/13}$. -/
theorem sq_adjSpectralRadius_gamma2_eleven_eq_cyclotomic (ζ : ℂ)
    (hζ : ζ = Complex.exp (2 * π * Complex.I / 13)) :
    ((extendGraph gamma2 0 5).adjSpectralRadius : ℂ) ^ 2 =
      2 - ζ ^ 4 - ζ⁻¹ ^ 4 - ζ ^ 6 - ζ⁻¹ ^ 6 := by
  have h4 := exp_pow_add_inv_pow_eq_c13 4
  have h6 := exp_pow_add_inv_pow_eq_c13 6
  rw [← hζ] at h4 h6
  have h := congrArg (Complex.ofReal) sq_adjSpectralRadius_gamma2_eleven
  have e4 : 2 * Real.cos (8 * π / 13) = c13 4 := by
    simp only [c13]
    congr 2
    push_cast
    ring
  have e6 : 2 * Real.cos (12 * π / 13) = c13 6 := by
    simp only [c13]
    congr 2
    push_cast
    ring
  rw [e4, e6] at h
  push_cast at h
  rw [h]
  linear_combination h4 + h6

/-! ### Item (10): $\Gamma_{3,8} = \Gamma_{2,8}$ -/

/-- Boolean adjacency of $\Gamma_{2,8}$, used to decide the isomorphism below. -/
private def gamma2EightAdj : Fin 6 ⊕ Fin 2 → Fin 6 ⊕ Fin 2 → Bool
  | .inl u, .inl w => decide (gamma2.Adj u w)
  | .inl u, .inr i => decide (u = 0 ∧ i.val = 0)
  | .inr i, .inl u => decide (u = 0 ∧ i.val = 0)
  | .inr i, .inr j => decide (i.val + 1 = j.val ∨ j.val + 1 = i.val)

private lemma extendGraph_gamma2_two_adj (x y : Fin 6 ⊕ Fin 2) :
    (extendGraph gamma2 0 2).Adj x y ↔ gamma2EightAdj x y = true := by
  rw [extendGraph_adj]
  cases x <;> cases y <;> simp only [gamma2EightAdj, decide_eq_true_eq]

/-- **Corollary 10.1.10 (10), graph.** $\Gamma_{3,8}$ and $\Gamma_{2,8}$ are isomorphic: both are
the hexagon with a path of length two attached at one vertex. -/
theorem nonempty_iso_gamma3_eight_gamma2_eight :
    Nonempty (extendGraph gamma3 0 0 ≃g extendGraph gamma2 0 2) := by
  refine ⟨(extendGraphZeroIso gamma3 0).trans
    { toFun := ![.inl 3, .inl 2, .inl 1, .inl 0, .inl 5, .inl 4, .inr 0, .inr 1]
      invFun := Sum.elim ![3, 2, 1, 0, 5, 4] ![6, 7]
      left_inv := by decide
      right_inv := by decide
      map_rel_iff' := ?_ }⟩
  intro a b
  rw [extendGraph_gamma2_two_adj]
  revert a b
  decide

/-- **Corollary 10.1.10 (10).** For $\Gamma_{3,8} = \Gamma_{2,8}$,
$\lambda^2 = (5 + \sqrt{17})/2$. -/
theorem sq_adjSpectralRadius_gamma3_eight :
    (extendGraph gamma3 0 0).adjSpectralRadius ^ 2 = (5 + √17) / 2 :=
  sq_adjSpectralRadius_extendGraph_eq gamma3 0 0 _ _ gamma3_Q_inits.left
    (by positivity) q22_root.left q22_root.right

end Papers.arxiv_1004_0665
