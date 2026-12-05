module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filip Najman, "The Diophantine equation
   $x^4\pm y^4=iz^2$ in Gaussian integers", arXiv:1005.1528 (v1),
   https://arxiv.org/abs/1005.1528v1. Original paper copyright (c) 2010 the author(s), licensed
   under
   CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.RingTheory.Localization.FractionRing
public import Papers.arxiv_1005_1528.Definitions

import Papers.arxiv_1005_1528.CurvesRankAndTorsion

/-!
# Diophantine Equations $x^4 \pm y^4 = i z^2$ and $x^4 \pm y^4 = z^2$ over $\mathbb{Z}[i]$ and
$\mathbb{Q}(i)$

This module proves the main Diophantine results of Filip Najman's paper *The Diophantine equation
$x^4 \pm y^4 = i z^2$ in Gaussian integers* (`arXiv:1005.1528v1`, Sections 2–3), over both
`GaussianInt` ($\mathbb{Z}[i]$) and `Qi` ($\mathbb{Q}(i)$):

1. **Non-squareness of $\pm i$ in $\mathbb{Q}(i)$**: `not_isSquare_iQi` and
   `not_isSquare_neg_iQi`.
2. **Main Theorem 1(i) and its $\mathbb{Q}(i)$ extension**: `fermat_sub_eq_i_mul_sq_qi` and
   `fermat_sub_eq_i_mul_sq` show that $x^4 - y^4 = i z^2$ has only trivial solutions
   ($x y z = 0$) over $\mathbb{Q}(i)$ and $\mathbb{Z}[i]$.
3. **Main Theorem 1(ii) and its $\mathbb{Q}(i)$ extension**:
   * `fermat_add_eq_i_mul_sq_qi_iff` and `fermat_add_eq_i_mul_sq_qi_param_iff` classify all
     nontrivial solutions to $x^4 + y^4 = i z^2$ over $\mathbb{Q}(i)$ (`x / y ∈ {±1, ±i}` and
     `z / y^2 = ±i(1 + i)`).
   * `fermat_add_eq_i_mul_sq_iff` classifies all nontrivial solutions over $\mathbb{Z}[i]$.
   * `fermat_add_eq_i_mul_sq_coprime_iff` shows that the primitive nontrivial solutions in
     $\mathbb{Z}[i]$ are precisely `x, y ∈ {±1, ±i}` and `z = ±i(1 + i)`.
4. **Main Theorem 2 (Hilbert's theorem) and its $\mathbb{Q}(i)$ extension**:
   `fermat_add_eq_sq_qi`, `fermat_sub_eq_sq_qi`, `fermat_add_eq_sq`, and `fermat_sub_eq_sq` show
   that $x^4 \pm y^4 = z^2$ has only trivial solutions over $\mathbb{Q}(i)$ and $\mathbb{Z}[i]$.
5. **Proof-step sign verification**: `erratum_variable_change_neg_sign_minus`,
   `erratum_variable_change_repair_minus`, `erratum_variable_change_neg_sign_plus`,
   `erratum_variable_change_repair_plus`, and `erratum_line82_counterexample` record and repair
   the sign `b = -i * r` vs `b = i * r` appearing in the intermediate variable change of
   `main.tex` lines 72 and 82.

## Main declarations

* `Papers.arxiv_1005_1528.not_isSquare_iQi`, `Papers.arxiv_1005_1528.not_isSquare_neg_iQi`.
* `Papers.arxiv_1005_1528.fermat_sub_eq_i_mul_sq_qi`,
  `Papers.arxiv_1005_1528.fermat_sub_eq_i_mul_sq`.
* `Papers.arxiv_1005_1528.fermat_add_eq_i_mul_sq_qi_iff`,
  `Papers.arxiv_1005_1528.fermat_add_eq_i_mul_sq_qi_param_iff`,
  `Papers.arxiv_1005_1528.fermat_add_eq_i_mul_sq_iff`,
  `Papers.arxiv_1005_1528.fermat_add_eq_i_mul_sq_coprime_iff`.
* `Papers.arxiv_1005_1528.fermat_add_eq_sq_qi`,
  `Papers.arxiv_1005_1528.fermat_sub_eq_sq_qi`,
  `Papers.arxiv_1005_1528.fermat_add_eq_sq`,
  `Papers.arxiv_1005_1528.fermat_sub_eq_sq`.

## Source correspondence

* `main.tex` Section 2 (Theorem 1(i)): `fermat_sub_eq_i_mul_sq`.
* `main.tex` Section 2 (Theorem 1(ii)): `fermat_add_eq_i_mul_sq_coprime_iff`.
* `main.tex` Section 3 (Theorem 2): `fermat_add_eq_sq`, `fermat_sub_eq_sq`.
* `main.tex` Section 3 (Remark): `fermat_sub_eq_i_mul_sq_qi`, `fermat_add_eq_i_mul_sq_qi_iff`,
  `fermat_add_eq_i_mul_sq_qi_param_iff`, `fermat_add_eq_sq_qi`, `fermat_sub_eq_sq_qi`.

## Formalization notes

See `Papers/arxiv_1005_1528/README.md` (`## Formalization Notes`) for a minor sign discrepancy
(`b = -ir` instead of `b = ir`) in the intermediate variable change in the proofs of Theorem
1(i)–(ii) (`main.tex` lines 72 and 82). All theorem statements in `main.tex` hold without
modification.
-/

@[expose] public section

namespace Papers.arxiv_1005_1528

open WeierstrassCurve

private lemma not_rat_sq_eq_two {x : ℚ} : x ^ 2 ≠ 2 := by
  intro hsq
  have hxd : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_ne_zero
  have hmul : x.num ^ 2 = 2 * (x.den : ℤ) ^ 2 := by
    have hq : (x.num : ℚ) ^ 2 = 2 * (x.den : ℚ) ^ 2 := by
      have hx_nd : x = (x.num : ℚ) / (x.den : ℚ) := (Rat.num_div_den x).symm
      rw [hx_nd] at hsq
      field_simp [hxd] at hsq
      linear_combination hsq
    exact_mod_cast hq
  have h2_num : 2 ∣ x.num ^ 2 := ⟨(x.den : ℤ) ^ 2, hmul⟩
  have h2_n : 2 ∣ x.num := (Nat.prime_iff_prime_int.mp Nat.prime_two).dvd_of_dvd_pow h2_num
  obtain ⟨k, hk⟩ := h2_n
  have h2_den : 2 ∣ (x.den : ℤ) ^ 2 := by
    have : 2 * (x.den : ℤ) ^ 2 = 4 * k ^ 2 := by rw [← hmul, hk]; ring
    exact ⟨k ^ 2, by linarith⟩
  have h2_d : 2 ∣ (x.den : ℤ) := (Nat.prime_iff_prime_int.mp Nat.prime_two).dvd_of_dvd_pow h2_den
  have hdvd2 : 2 ∣ x.num.natAbs.gcd x.den :=
    Nat.dvd_gcd (Int.natAbs_dvd_natAbs.mpr ⟨k, hk⟩) (Int.natCast_dvd_natCast.mp h2_d)
  rw [x.reduced] at hdvd2
  exact Nat.prime_two.not_dvd_one hdvd2

private lemma not_sq_eq_pm_iQi (x : Qi) (s : ℚ) (hs : s = 1 ∨ s = -1) :
    x ^ 2 ≠ algebraMap ℚ Qi s * iQi := by
  intro hx
  obtain ⟨a, b, rfl⟩ := exists_rat_add_mul_iQi x
  have hexp : (algebraMap ℚ Qi a + algebraMap ℚ Qi b * iQi) ^ 2 =
      algebraMap ℚ Qi (a ^ 2 - b ^ 2) + algebraMap ℚ Qi (2 * a * b) * iQi := by
    simp only [map_sub, map_pow, map_mul, map_ofNat]
    linear_combination (algebraMap ℚ Qi b) ^ 2 * iQi_sq
  have hrhs : algebraMap ℚ Qi s * iQi = algebraMap ℚ Qi 0 + algebraMap ℚ Qi s * iQi := by simp
  rw [hexp, hrhs] at hx
  obtain ⟨hab_re, hab_im⟩ := rat_add_mul_iQi_inj hx
  have hab_sq : a ^ 2 = b ^ 2 := sub_eq_zero.mp hab_re
  have h2a_sq : (2 * a) ^ 2 = 2 * s ∨ (2 * a) ^ 2 = -2 * s := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hab_sq with rfl | rfl
    · left; linear_combination 2 * hab_im
    · right; linear_combination -2 * hab_im
  rcases hs with rfl | rfl <;> rcases h2a_sq with hpos | hneg
  · exact not_rat_sq_eq_two (x := 2 * a) (by linear_combination hpos)
  · nlinarith [sq_nonneg (2 * a)]
  · nlinarith [sq_nonneg (2 * a)]
  · exact not_rat_sq_eq_two (x := 2 * a) (by linear_combination hneg)

/-- `iQi` is not a square in $\mathbb{Q}(i)$. -/
theorem not_isSquare_iQi : ¬ IsSquare iQi :=
  fun ⟨x, hx⟩ ↦ not_sq_eq_pm_iQi x 1 (Or.inl rfl) (by rw [sq]; simpa using hx.symm)

/-- `-iQi` is not a square in $\mathbb{Q}(i)$. -/
theorem not_isSquare_neg_iQi : ¬ IsSquare (-iQi) :=
  fun ⟨x, hx⟩ ↦ not_sq_eq_pm_iQi x (-1) (Or.inr rfl) (by rw [sq]; simpa using hx.symm)

private lemma curvePlus_nonsingular_of_eq_qi {x y : Qi} (h : y ^ 2 = x ^ 3 + x) :
    (curvePlus Qi).toAffine.Nonsingular x y := by
  rw [Affine.nonsingular_iff', curvePlus_equation_iff]
  refine ⟨h, ?_⟩
  simp only [curvePlus_a₁, curvePlus_a₂, curvePlus_a₃, curvePlus_a₄,
    zero_mul, mul_zero, add_zero, zero_sub, neg_ne_zero]
  by_cases hy : 2 * y = 0
  · left
    have hy0 : y = 0 := (mul_eq_zero.mp hy).resolve_left (by norm_num)
    have hx3 : x ^ 3 + x = 0 := by rw [← h, hy0]; ring
    intro h3
    have h2x : (2 : Qi) * x = 0 := by linear_combination 3 * hx3 - x * h3
    have hx0 : x = 0 := (mul_eq_zero.mp h2x).resolve_left (by norm_num)
    rw [hx0] at h3
    norm_num at h3
  · exact Or.inr hy

private lemma curveMinus_nonsingular_of_eq_qi {x y : Qi} (h : y ^ 2 = x ^ 3 - x) :
    (curveMinus Qi).toAffine.Nonsingular x y := by
  rw [Affine.nonsingular_iff', curveMinus_equation_iff]
  refine ⟨h, ?_⟩
  simp only [curveMinus_a₁, curveMinus_a₂, curveMinus_a₃, curveMinus_a₄,
    zero_mul, mul_zero, add_zero, zero_sub, neg_ne_zero]
  by_cases hy : 2 * y = 0
  · left
    have hy0 : y = 0 := (mul_eq_zero.mp hy).resolve_left (by norm_num)
    have hx3 : x ^ 3 - x = 0 := by rw [← h, hy0]; ring
    intro h3
    have h2x : (2 : Qi) * x = 0 := by linear_combination -3 * hx3 + x * h3
    have hx0 : x = 0 := (mul_eq_zero.mp h2x).resolve_left (by norm_num)
    rw [hx0] at h3
    norm_num at h3
  · exact Or.inr hy

private lemma isTrivialSolution_of_algebraMap {x y z : GaussianInt}
    (h : IsTrivialSolution (algebraMap GaussianInt Qi x) (algebraMap GaussianInt Qi y)
      (algebraMap GaussianInt Qi z)) :
    IsTrivialSolution x y z := by
  rw [isTrivialSolution_iff] at h ⊢
  rw [← map_mul, ← map_mul] at h
  exact IsFractionRing.injective GaussianInt Qi (h.trans (map_zero _).symm)

private lemma not_isTrivialSolution_qi_unpack {x y z : Qi} (hnt : ¬ IsTrivialSolution x y z) :
    x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ (x / y) * (z / y ^ 2) ≠ 0 := by
  rw [isTrivialSolution_iff_or] at hnt
  push Not at hnt
  obtain ⟨hx0, hy0, hz0⟩ := hnt
  exact ⟨hx0, hy0, hz0,
    mul_ne_zero (div_ne_zero hx0 hy0) (div_ne_zero hz0 (pow_ne_zero 2 hy0))⟩

private lemma ratio_eq_of_quartic {x y z c ε : Qi} (hy0 : y ≠ 0)
    (h : x ^ 4 + ε * y ^ 4 = c * z ^ 2) :
    ((x / y) ^ 2) ^ 2 + ε = c * (z / y ^ 2) ^ 2 := by
  field_simp [hy0]
  linear_combination h

private lemma curve_eq_of_quartic_iQi {x y z ε : Qi} (hy0 : y ≠ 0)
    (h : x ^ 4 + ε * y ^ 4 = iQi * z ^ 2) :
    ((x / y) * (z / y ^ 2)) ^ 2 =
      (iQi * (x / y) ^ 2) ^ 3 - ε * (iQi * (x / y) ^ 2) := by
  have hi3 : iQi ^ 3 = -iQi := by rw [pow_succ, iQi_sq]; ring
  have hr2 := ratio_eq_of_quartic hy0 h
  calc ((x / y) * (z / y ^ 2)) ^ 2
      = -(iQi ^ 2) * (x / y) ^ 2 * (z / y ^ 2) ^ 2 := by rw [iQi_sq]; ring
    _ = -iQi * (x / y) ^ 2 * (iQi * (z / y ^ 2) ^ 2) := by ring
    _ = -iQi * (x / y) ^ 2 * (((x / y) ^ 2) ^ 2 + ε) := by rw [← hr2]
    _ = iQi ^ 3 * ((x / y) ^ 2) ^ 3 - ε * (iQi * (x / y) ^ 2) := by rw [hi3]; ring
    _ = (iQi * (x / y) ^ 2) ^ 3 - ε * (iQi * (x / y) ^ 2) := by rw [mul_pow]

private lemma curve_eq_of_quartic_one {x y z ε : Qi} (hy0 : y ≠ 0)
    (h : x ^ 4 + ε * y ^ 4 = z ^ 2) :
    ((x / y) * (z / y ^ 2)) ^ 2 =
      ((x / y) ^ 2) ^ 3 + ε * (x / y) ^ 2 := by
  have hr2 : ((x / y) ^ 2) ^ 2 + ε = (z / y ^ 2) ^ 2 := by
    simpa only [one_mul] using
      ratio_eq_of_quartic (x := x) (z := z) (c := 1) (ε := ε) hy0 (by linear_combination h)
  calc ((x / y) * (z / y ^ 2)) ^ 2
      = (x / y) ^ 2 * (z / y ^ 2) ^ 2 := by ring
    _ = (x / y) ^ 2 * (((x / y) ^ 2) ^ 2 + ε) := by rw [← hr2]
    _ = ((x / y) ^ 2) ^ 3 + ε * (x / y) ^ 2 := by ring

private lemma curvePlus_yCoord_ne_zero_false {x y : Qi}
    (hns : (curvePlus Qi).toAffine.Nonsingular x y) (hy0 : y ≠ 0) : False := by
  set P : (curvePlus Qi).toAffine.Point := Affine.Point.some x y hns
  have hy_eq : y = P.yCoord := (Affine.Point.yCoord_some hns).symm
  rcases curvePlus_point_eq_cases P with h0 | h0 | h0 | h0
  · exact Affine.Point.some_ne_zero hns h0
  · rw [h0, curvePlusPointZero_yCoord] at hy_eq
    exact hy0 hy_eq
  · rw [h0, curvePlusPointI_yCoord] at hy_eq
    exact hy0 hy_eq
  · rw [h0, curvePlusPointNegI_yCoord] at hy_eq
    exact hy0 hy_eq

/-! ### 1. Theorem 1(i): $x^4 - y^4 = i z^2$ Has Only Trivial Solutions -/

/-- Every solution `(x, y, z)` to `x ^ 4 - y ^ 4 = iQi * z ^ 2` in $\mathbb{Q}(i)$ is trivial
(`x * y * z = 0`). -/
theorem fermat_sub_eq_i_mul_sq_qi {x y z : Qi} (h : x ^ 4 - y ^ 4 = iQi * z ^ 2) :
    IsTrivialSolution x y z := by
  by_contra hnt
  obtain ⟨_, hy0, _, ha0⟩ := not_isTrivialSolution_qi_unpack hnt
  have ha2 : ((x / y) * (z / y ^ 2)) ^ 2 =
      (iQi * (x / y) ^ 2) ^ 3 + iQi * (x / y) ^ 2 := by
    simpa only [neg_one_mul, sub_neg_eq_add] using
      curve_eq_of_quartic_iQi (ε := -1) hy0 (by linear_combination h)
  exact curvePlus_yCoord_ne_zero_false (curvePlus_nonsingular_of_eq_qi ha2) ha0

/-- Every solution `(x, y, z)` to `x ^ 4 - y ^ 4 = iGauss * z ^ 2` in Gaussian integers
$\mathbb{Z}[i]$ is trivial (`x * y * z = 0`). -/
theorem fermat_sub_eq_i_mul_sq {x y z : GaussianInt} (h : x ^ 4 - y ^ 4 = iGauss * z ^ 2) :
    IsTrivialSolution x y z := by
  apply isTrivialSolution_of_algebraMap
  apply fermat_sub_eq_i_mul_sq_qi
  have hq := congrArg (algebraMap GaussianInt Qi) h
  simpa only [map_sub, map_pow, map_mul, ← iQi_def] using hq

/-! ### 2. Theorem 1(ii): Classification of Nontrivial Solutions to $x^4 + y^4 = i z^2$ -/

private lemma iQi_mul_one_add_iQi_sq : (iQi * (1 + iQi)) ^ 2 = -2 * iQi := by
  calc (iQi * (1 + iQi)) ^ 2 = iQi ^ 2 + 2 * (iQi * iQi ^ 2) + iQi ^ 4 := by ring
    _ = -2 * iQi := by rw [iQi_sq, iQi_pow_four]; ring

private lemma one_sub_iQi_eq_neg_iQi_mul : (1 - iQi : Qi) = -(iQi * (1 + iQi)) := by
  calc (1 - iQi : Qi) = -(iQi ^ 2) - iQi := by rw [iQi_sq]; ring
    _ = -(iQi * (1 + iQi)) := by ring

private lemma iGauss_mul_one_add_iGauss_ne_zero : iGauss * (1 + iGauss) ≠ 0 := by
  intro h
  have h1 : (1 + iGauss) ≠ 0 := by
    intro h0
    have := congrArg Zsqrtd.re h0
    simp [iGauss_def] at this
  exact (mul_eq_zero.mp h).elim iGauss_ne_zero h1

private lemma iQi_mul_one_add_iQi_ne_zero : iQi * (1 + iQi) ≠ 0 := by
  rw [iQi_def, ← map_one (algebraMap GaussianInt Qi), ← map_add, ← map_mul]
  exact (map_ne_zero_iff _ (IsFractionRing.injective GaussianInt Qi)).mpr
    iGauss_mul_one_add_iGauss_ne_zero

private lemma nontrivial_sol_add_ratios {x y z : Qi} (h : x ^ 4 + y ^ 4 = iQi * z ^ 2)
    (hnt : ¬ IsTrivialSolution x y z) :
    y ≠ 0 ∧ (x / y = 1 ∨ x / y = -1 ∨ x / y = iQi ∨ x / y = -iQi) ∧
      (z / y ^ 2 = iQi * (1 + iQi) ∨ z / y ^ 2 = -(iQi * (1 + iQi))) := by
  obtain ⟨_, hy0, _, ha0⟩ := not_isTrivialSolution_qi_unpack hnt
  have ha2 : ((x / y) * (z / y ^ 2)) ^ 2 =
      (iQi * (x / y) ^ 2) ^ 3 - iQi * (x / y) ^ 2 := by
    simpa only [one_mul] using
      curve_eq_of_quartic_iQi (ε := 1) hy0 (by linear_combination h)
  set s : Qi := x / y
  set t : Qi := z / y ^ 2
  set r : Qi := s ^ 2
  set a : Qi := s * t
  set b : Qi := iQi * r
  have hns : (curveMinus Qi).toAffine.Nonsingular b a := curveMinus_nonsingular_of_eq_qi ha2
  set P : (curveMinus Qi).toAffine.Point := Affine.Point.some b a hns
  have hb_eq : b = P.xCoord := (Affine.Point.xCoord_some hns).symm
  have ha_eq : a = P.yCoord := (Affine.Point.yCoord_some hns).symm
  refine ⟨hy0, ?_⟩
  rcases curveMinus_point_eq_cases P with
      h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0
  · exact absurd h0 (Affine.Point.some_ne_zero hns)
  · rw [h0, curveMinusPointZero_yCoord] at ha_eq
    exact absurd ha_eq ha0
  · rw [h0, curveMinusPointOne_yCoord] at ha_eq
    exact absurd ha_eq ha0
  · rw [h0, curveMinusPointNegOne_yCoord] at ha_eq
    exact absurd ha_eq ha0
  · rw [h0, curveMinusPointIOneSubI_xCoord] at hb_eq
    rw [h0, curveMinusPointIOneSubI_yCoord] at ha_eq
    have hr1 : r = 1 := mul_left_cancel₀ iQi_ne_zero (by simpa [b] using hb_eq)
    have hs_cases : s = 1 ∨ s = -1 := sq_eq_one_iff.mp hr1
    rcases hs_cases with hs1 | hsm1
    · refine ⟨Or.inl hs1, Or.inr ?_⟩
      have ht : t = 1 - iQi := by simpa [a, hs1] using ha_eq
      exact ht.trans one_sub_iQi_eq_neg_iQi_mul
    · refine ⟨Or.inr (Or.inl hsm1), Or.inl ?_⟩
      have ht : -t = 1 - iQi := by simpa [a, hsm1] using ha_eq
      rw [one_sub_iQi_eq_neg_iQi_mul] at ht
      exact neg_inj.mp ht
  · rw [h0, curveMinusPointINegOneSubI_xCoord] at hb_eq
    rw [h0, curveMinusPointINegOneSubI_yCoord] at ha_eq
    have hr1 : r = 1 := mul_left_cancel₀ iQi_ne_zero (by simpa [b] using hb_eq)
    have hs_cases : s = 1 ∨ s = -1 := sq_eq_one_iff.mp hr1
    rcases hs_cases with hs1 | hsm1
    · refine ⟨Or.inl hs1, Or.inl ?_⟩
      have ht : t = -(1 - iQi) := by simpa [a, hs1] using ha_eq
      rw [one_sub_iQi_eq_neg_iQi_mul, neg_neg] at ht
      exact ht
    · refine ⟨Or.inr (Or.inl hsm1), Or.inr ?_⟩
      have ht : -t = -(1 - iQi) := by simpa [a, hsm1] using ha_eq
      rw [one_sub_iQi_eq_neg_iQi_mul, neg_neg] at ht
      exact neg_eq_iff_eq_neg.mp ht
  · rw [h0, curveMinusPointNegIOneAddI_xCoord] at hb_eq
    rw [h0, curveMinusPointNegIOneAddI_yCoord] at ha_eq
    have hrm1 : r = -1 := mul_left_cancel₀ iQi_ne_zero (by
      calc iQi * r = b := rfl
        _ = -iQi := hb_eq
        _ = iQi * (-1) := by ring)
    have hs_cases : s = iQi ∨ s = -iQi := by
      have hsq : s ^ 2 = iQi ^ 2 := by simpa [r, iQi_sq] using hrm1
      exact sq_eq_sq_iff_eq_or_eq_neg.mp hsq
    rcases hs_cases with hsi | hsmi
    · refine ⟨Or.inr (Or.inr (Or.inl hsi)), Or.inr ?_⟩
      have hat : iQi * t = 1 + iQi := by simpa [a, hsi] using ha_eq
      have ht : t = -(iQi * (1 + iQi)) := by
        calc t = -iQi ^ 2 * t := by rw [iQi_sq]; ring
          _ = -iQi * (iQi * t) := by ring
          _ = -iQi * (1 + iQi) := by rw [hat]
          _ = -(iQi * (1 + iQi)) := by ring
      exact ht
    · refine ⟨Or.inr (Or.inr (Or.inr hsmi)), Or.inl ?_⟩
      have hat : -(iQi * t) = 1 + iQi := by simpa [a, hsmi] using ha_eq
      calc t = -iQi ^ 2 * t := by rw [iQi_sq]; ring
        _ = iQi * (-(iQi * t)) := by ring
        _ = iQi * (1 + iQi) := by rw [hat]
  · rw [h0, curveMinusPointNegINegOneAddI_xCoord] at hb_eq
    rw [h0, curveMinusPointNegINegOneAddI_yCoord] at ha_eq
    have hrm1 : r = -1 := mul_left_cancel₀ iQi_ne_zero (by
      calc iQi * r = b := rfl
        _ = -iQi := hb_eq
        _ = iQi * (-1) := by ring)
    have hs_cases : s = iQi ∨ s = -iQi := by
      have hsq : s ^ 2 = iQi ^ 2 := by simpa [r, iQi_sq] using hrm1
      exact sq_eq_sq_iff_eq_or_eq_neg.mp hsq
    rcases hs_cases with hsi | hsmi
    · refine ⟨Or.inr (Or.inr (Or.inl hsi)), Or.inl ?_⟩
      have hat : iQi * t = -(1 + iQi) := by simpa [a, hsi] using ha_eq
      calc t = -iQi ^ 2 * t := by rw [iQi_sq]; ring
        _ = -iQi * (iQi * t) := by ring
        _ = -iQi * (-(1 + iQi)) := by rw [hat]
        _ = iQi * (1 + iQi) := by ring
    · refine ⟨Or.inr (Or.inr (Or.inr hsmi)), Or.inr ?_⟩
      have hat : -(iQi * t) = -(1 + iQi) := by simpa [a, hsmi] using ha_eq
      calc t = -iQi ^ 2 * t := by rw [iQi_sq]; ring
        _ = iQi * (-(iQi * t)) := by ring
        _ = iQi * (-(1 + iQi)) := by rw [hat]
        _ = -(iQi * (1 + iQi)) := by ring

private lemma nontrivial_sol_add_of_ratios {x y z : Qi} (hy0 : y ≠ 0)
    (hs : x / y = 1 ∨ x / y = -1 ∨ x / y = iQi ∨ x / y = -iQi)
    (ht : z / y ^ 2 = iQi * (1 + iQi) ∨ z / y ^ 2 = -(iQi * (1 + iQi))) :
    x ^ 4 + y ^ 4 = iQi * z ^ 2 ∧ ¬ IsTrivialSolution x y z := by
  have hx_eq : x = (x / y) * y := (div_mul_cancel₀ x hy0).symm
  have hz_eq : z = (z / y ^ 2) * y ^ 2 := (div_mul_cancel₀ z (pow_ne_zero 2 hy0)).symm
  have hs4 : (x / y) ^ 4 = 1 := by
    rcases hs with h | h | h | h <;> rw [h]
    · norm_num
    · norm_num
    · exact iQi_pow_four
    · calc (-iQi) ^ 4 = iQi ^ 4 := by ring
        _ = 1 := iQi_pow_four
  have hs0 : x / y ≠ 0 := by
    intro h0; rw [h0, zero_pow (by norm_num)] at hs4; exact zero_ne_one hs4
  have ht2 : (z / y ^ 2) ^ 2 = -2 * iQi := by
    rcases ht with h | h <;> rw [h]
    · exact iQi_mul_one_add_iQi_sq
    · calc (-(iQi * (1 + iQi))) ^ 2 = (iQi * (1 + iQi)) ^ 2 := by ring
        _ = -2 * iQi := iQi_mul_one_add_iQi_sq
  have ht0 : z / y ^ 2 ≠ 0 := by
    rcases ht with h | h <;> rw [h]
    · exact iQi_mul_one_add_iQi_ne_zero
    · exact neg_ne_zero.mpr iQi_mul_one_add_iQi_ne_zero
  refine ⟨?_, ?_⟩
  · calc x ^ 4 + y ^ 4 = ((x / y) * y) ^ 4 + y ^ 4 := by conv_lhs => rw [hx_eq]
      _ = ((x / y) ^ 4 + 1) * y ^ 4 := by ring
      _ = 2 * y ^ 4 := by rw [hs4]; ring
      _ = -2 * iQi ^ 2 * y ^ 4 := by rw [iQi_sq]; ring
      _ = iQi * ((-2 * iQi) * y ^ 4) := by ring
      _ = iQi * (((z / y ^ 2) * y ^ 2) ^ 2) := by rw [← ht2]; ring
      _ = iQi * z ^ 2 := by rw [← hz_eq]
  · rw [isTrivialSolution_iff]
    rw [hx_eq, hz_eq]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hs0 hy0) hy0)
      (mul_ne_zero ht0 (pow_ne_zero 2 hy0))

/-- A triple `(x, y, z)` in $\mathbb{Q}(i)$ is a nontrivial solution to $x^4 + y^4 = i z^2$ if and
only if `y ≠ 0`, `x / y ∈ {1, -1, iQi, -iQi}`, and
`z / y ^ 2 ∈ {iQi * (1 + iQi), -(iQi * (1 + iQi))}`. -/
theorem fermat_add_eq_i_mul_sq_qi_iff (x y z : Qi) :
    (x ^ 4 + y ^ 4 = iQi * z ^ 2 ∧ ¬ IsTrivialSolution x y z) ↔
      y ≠ 0 ∧ (x / y = 1 ∨ x / y = -1 ∨ x / y = iQi ∨ x / y = -iQi) ∧
        (z / y ^ 2 = iQi * (1 + iQi) ∨ z / y ^ 2 = -(iQi * (1 + iQi))) :=
  ⟨fun ⟨h, hnt⟩ ↦ nontrivial_sol_add_ratios h hnt,
    fun ⟨hy0, hs, ht⟩ ↦ nontrivial_sol_add_of_ratios hy0 hs ht⟩

/-- A triple `(x, y, z)` in $\mathbb{Q}(i)$ is a nontrivial solution to $x^4 + y^4 = i z^2$ if and
only if there exists nonzero `k : Qi` such that `x, y ∈ {k, -k, iQi * k, -iQi * k}` and
`z ∈ {iQi * (1 + iQi) * k ^ 2, -(iQi * (1 + iQi)) * k ^ 2}`. -/
theorem fermat_add_eq_i_mul_sq_qi_param_iff (x y z : Qi) :
    (x ^ 4 + y ^ 4 = iQi * z ^ 2 ∧ ¬ IsTrivialSolution x y z) ↔
      ∃ k : Qi, k ≠ 0 ∧
        (x = k ∨ x = -k ∨ x = iQi * k ∨ x = -iQi * k) ∧
        (y = k ∨ y = -k ∨ y = iQi * k ∨ y = -iQi * k) ∧
        (z = iQi * (1 + iQi) * k ^ 2 ∨ z = -(iQi * (1 + iQi)) * k ^ 2) := by
  constructor
  · intro h
    obtain ⟨hy0, hs, ht⟩ := (fermat_add_eq_i_mul_sq_qi_iff x y z).mp h
    refine ⟨y, hy0, ?_, Or.inl rfl, ?_⟩
    · rcases hs with h1 | h1 | h1 | h1
      · left; exact (div_eq_iff hy0).mp h1 |>.trans (one_mul y)
      · right; left; exact (div_eq_iff hy0).mp h1 |>.trans (neg_one_mul y)
      · right; right; left; exact (div_eq_iff hy0).mp h1
      · right; right; right; exact (div_eq_iff hy0).mp h1
    · rcases ht with h1 | h1
      · left; exact (div_eq_iff (pow_ne_zero 2 hy0)).mp h1
      · right; exact (div_eq_iff (pow_ne_zero 2 hy0)).mp h1
  · rintro ⟨k, hk0, hx, hy, hz⟩
    have hy0 : y ≠ 0 := by
      rcases hy with rfl | rfl | rfl | rfl
      · exact hk0
      · exact neg_ne_zero.mpr hk0
      · exact mul_ne_zero iQi_ne_zero hk0
      · exact mul_ne_zero (neg_ne_zero.mpr iQi_ne_zero) hk0
    have hy4 : y ^ 4 = k ^ 4 := by
      rcases hy with rfl | rfl | rfl | rfl
      · rfl
      · ring
      · rw [mul_pow, iQi_pow_four, one_mul]
      · calc (-iQi * k) ^ 4 = iQi ^ 4 * k ^ 4 := by ring
          _ = k ^ 4 := by rw [iQi_pow_four, one_mul]
    have hx4 : x ^ 4 = k ^ 4 := by
      rcases hx with rfl | rfl | rfl | rfl
      · rfl
      · ring
      · rw [mul_pow, iQi_pow_four, one_mul]
      · calc (-iQi * k) ^ 4 = iQi ^ 4 * k ^ 4 := by ring
          _ = k ^ 4 := by rw [iQi_pow_four, one_mul]
    have hx0 : x ≠ 0 := by
      rcases hx with rfl | rfl | rfl | rfl
      · exact hk0
      · exact neg_ne_zero.mpr hk0
      · exact mul_ne_zero iQi_ne_zero hk0
      · exact mul_ne_zero (neg_ne_zero.mpr iQi_ne_zero) hk0
    have hz2 : z ^ 2 = -2 * iQi * k ^ 4 := by
      rcases hz with rfl | rfl
      · calc (iQi * (1 + iQi) * k ^ 2) ^ 2 = (iQi * (1 + iQi)) ^ 2 * k ^ 4 := by ring
          _ = -2 * iQi * k ^ 4 := by rw [iQi_mul_one_add_iQi_sq]
      · calc (-(iQi * (1 + iQi)) * k ^ 2) ^ 2 = (iQi * (1 + iQi)) ^ 2 * k ^ 4 := by ring
          _ = -2 * iQi * k ^ 4 := by rw [iQi_mul_one_add_iQi_sq]
    have hz0 : z ≠ 0 := by
      rcases hz with rfl | rfl
      · exact mul_ne_zero iQi_mul_one_add_iQi_ne_zero (pow_ne_zero 2 hk0)
      · exact mul_ne_zero (neg_ne_zero.mpr iQi_mul_one_add_iQi_ne_zero) (pow_ne_zero 2 hk0)
    refine ⟨?_, ?_⟩
    · calc x ^ 4 + y ^ 4 = 2 * k ^ 4 := by rw [hx4, hy4]; ring
        _ = -2 * iQi ^ 2 * k ^ 4 := by rw [iQi_sq]; ring
        _ = iQi * (-2 * iQi * k ^ 4) := by ring
        _ = iQi * z ^ 2 := by rw [hz2]
    · rw [isTrivialSolution_iff]
      exact mul_ne_zero (mul_ne_zero hx0 hy0) hz0

/-- A triple `(x, y, z)` in Gaussian integers $\mathbb{Z}[i]$ is a nontrivial solution to
$x^4 + y^4 = i z^2$ if and only if `y ≠ 0`, `x ∈ {y, -y, iGauss * y, -iGauss * y}`, and
`z ∈ {iGauss * (1 + iGauss) * y ^ 2, -(iGauss * (1 + iGauss)) * y ^ 2}`. -/
theorem fermat_add_eq_i_mul_sq_iff (x y z : GaussianInt) :
    (x ^ 4 + y ^ 4 = iGauss * z ^ 2 ∧ ¬ IsTrivialSolution x y z) ↔
      y ≠ 0 ∧ (x = y ∨ x = -y ∨ x = iGauss * y ∨ x = -iGauss * y) ∧
        (z = iGauss * (1 + iGauss) * y ^ 2 ∨ z = -(iGauss * (1 + iGauss)) * y ^ 2) := by
  let ι : GaussianInt →+* Qi := algebraMap GaussianInt Qi
  have hinj : Function.Injective ι := IsFractionRing.injective GaussianInt Qi
  constructor
  · rintro ⟨heq, hnt⟩
    have heqQ : ι x ^ 4 + ι y ^ 4 = iQi * ι z ^ 2 := by
      have := congrArg ι heq
      simpa only [ι, map_add, map_pow, map_mul, ← iQi_def] using this
    have hntQ : ¬ IsTrivialSolution (ι x) (ι y) (ι z) :=
      fun ht ↦ hnt (isTrivialSolution_of_algebraMap ht)
    obtain ⟨hy0Q, hs, ht⟩ := (fermat_add_eq_i_mul_sq_qi_iff (ι x) (ι y) (ι z)).mp ⟨heqQ, hntQ⟩
    refine ⟨fun hy0 ↦ hy0Q (by rw [hy0, map_zero]), ?_, ?_⟩
    · rcases hs with h | h | h | h
      · left; exact hinj ((div_eq_iff hy0Q).mp h |>.trans (one_mul _))
      · right; left
        have h' := (div_eq_iff hy0Q).mp h
        exact hinj (by simpa only [map_neg, neg_one_mul] using h')
      · right; right; left
        have h' := (div_eq_iff hy0Q).mp h
        exact hinj (by simpa only [ι, map_mul, ← iQi_def] using h')
      · right; right; right
        have h' := (div_eq_iff hy0Q).mp h
        exact hinj (by simpa only [ι, map_mul, map_neg, ← iQi_def] using h')
    · rcases ht with h | h
      · left
        have h' := (div_eq_iff (pow_ne_zero 2 hy0Q)).mp h
        exact hinj (by simpa only [ι, map_mul, map_add, map_one, map_pow, ← iQi_def] using h')
      · right
        have h' := (div_eq_iff (pow_ne_zero 2 hy0Q)).mp h
        exact hinj (by
          simpa only [ι, map_mul, map_neg, map_add, map_one, map_pow, ← iQi_def] using h')
  · rintro ⟨hy0, hx, hz⟩
    have hx4 : x ^ 4 = y ^ 4 := by
      rcases hx with rfl | rfl | rfl | rfl
      · rfl
      · ring
      · rw [mul_pow, iGauss_pow_four, one_mul]
      · calc (-iGauss * y) ^ 4 = iGauss ^ 4 * y ^ 4 := by ring
          _ = y ^ 4 := by rw [iGauss_pow_four, one_mul]
    have hx0 : x ≠ 0 := by
      rcases hx with rfl | rfl | rfl | rfl
      · exact hy0
      · exact neg_ne_zero.mpr hy0
      · exact mul_ne_zero iGauss_ne_zero hy0
      · exact mul_ne_zero (neg_ne_zero.mpr iGauss_ne_zero) hy0
    have hz2 : z ^ 2 = -2 * iGauss * y ^ 4 := by
      have hi2 : (iGauss * (1 + iGauss)) ^ 2 = -2 * iGauss := by
        calc (iGauss * (1 + iGauss)) ^ 2
            = iGauss ^ 2 + 2 * (iGauss * iGauss ^ 2) + iGauss ^ 4 := by ring
          _ = -2 * iGauss := by rw [iGauss_sq, iGauss_pow_four]; ring
      rcases hz with rfl | rfl
      · calc (iGauss * (1 + iGauss) * y ^ 2) ^ 2
            = (iGauss * (1 + iGauss)) ^ 2 * y ^ 4 := by ring
          _ = -2 * iGauss * y ^ 4 := by rw [hi2]
      · calc (-(iGauss * (1 + iGauss)) * y ^ 2) ^ 2
            = (iGauss * (1 + iGauss)) ^ 2 * y ^ 4 := by ring
          _ = -2 * iGauss * y ^ 4 := by rw [hi2]
    have hz0 : z ≠ 0 := by
      rcases hz with rfl | rfl
      · exact mul_ne_zero iGauss_mul_one_add_iGauss_ne_zero (pow_ne_zero 2 hy0)
      · exact mul_ne_zero (neg_ne_zero.mpr iGauss_mul_one_add_iGauss_ne_zero) (pow_ne_zero 2 hy0)
    refine ⟨?_, ?_⟩
    · calc x ^ 4 + y ^ 4 = 2 * y ^ 4 := by rw [hx4]; ring
        _ = -2 * iGauss ^ 2 * y ^ 4 := by rw [iGauss_sq]; ring
        _ = iGauss * (-2 * iGauss * y ^ 4) := by ring
        _ = iGauss * z ^ 2 := by rw [hz2]
    · rw [isTrivialSolution_iff]
      exact mul_ne_zero (mul_ne_zero hx0 hy0) hz0

/-- The primitive nontrivial solutions in Gaussian integers $\mathbb{Z}[i]$ to
$x^4 + y^4 = i z^2$ (meaning every common divisor of `x, y, z` is a unit) are precisely
`(x, y, z)` with `x, y ∈ {1, -1, iGauss, -iGauss}` and
`z ∈ {iGauss * (1 + iGauss), -(iGauss * (1 + iGauss))}`. -/
theorem fermat_add_eq_i_mul_sq_coprime_iff (x y z : GaussianInt) :
    (x ^ 4 + y ^ 4 = iGauss * z ^ 2 ∧ ¬ IsTrivialSolution x y z ∧
        (∀ d : GaussianInt, d ∣ x → d ∣ y → d ∣ z → IsUnit d)) ↔
      (x = 1 ∨ x = -1 ∨ x = iGauss ∨ x = -iGauss) ∧
        (y = 1 ∨ y = -1 ∨ y = iGauss ∨ y = -iGauss) ∧
        (z = iGauss * (1 + iGauss) ∨ z = -(iGauss * (1 + iGauss))) := by
  constructor
  · rintro ⟨heq, hnt, hcop⟩
    obtain ⟨hy0, hx_rel, hz_rel⟩ := (fermat_add_eq_i_mul_sq_iff x y z).mp ⟨heq, hnt⟩
    have hdyx : y ∣ x := by
      rcases hx_rel with rfl | rfl | rfl | rfl
      · exact dvd_refl _
      · exact ⟨-1, by ring⟩
      · exact ⟨iGauss, by ring⟩
      · exact ⟨-iGauss, by ring⟩
    have hdyz : y ∣ z := by
      rcases hz_rel with rfl | rfl
      · exact ⟨iGauss * (1 + iGauss) * y, by ring⟩
      · exact ⟨-(iGauss * (1 + iGauss)) * y, by ring⟩
    have huy : IsUnit y := hcop y hdyx (dvd_refl y) hdyz
    have hy_cases : y = 1 ∨ y = -1 ∨ y = iGauss ∨ y = -iGauss :=
      gaussianInt_isUnit_iff.mp huy
    have hx_unit : IsUnit x := by
      rcases hx_rel with rfl | rfl | rfl | rfl
      · exact huy
      · exact huy.neg
      · exact (gaussianInt_isUnit_iff.mpr (Or.inr (Or.inr (Or.inl rfl)))).mul huy
      · exact (gaussianInt_isUnit_iff.mpr (Or.inr (Or.inr (Or.inr rfl)))).mul huy
    have hy2_cases : y ^ 2 = 1 ∨ y ^ 2 = -1 := by
      rcases hy_cases with rfl | rfl | rfl | rfl
      · left; ring
      · left; ring
      · right; exact iGauss_sq
      · right; calc (-iGauss) ^ 2 = iGauss ^ 2 := by ring
          _ = -1 := iGauss_sq
    refine ⟨gaussianInt_isUnit_iff.mp hx_unit, hy_cases, ?_⟩
    rcases hz_rel with rfl | rfl <;> rcases hy2_cases with hy2 | hy2
    · left; rw [hy2, mul_one]
    · right; rw [hy2]; ring
    · right; rw [hy2, mul_one]
    · left; rw [hy2]; ring
  · rintro ⟨hx, hy, hz⟩
    have hx_unit : IsUnit x := gaussianInt_isUnit_iff.mpr hx
    have hy_unit : IsUnit y := gaussianInt_isUnit_iff.mpr hy
    have hx4 : x ^ 4 = 1 := gaussianInt_pow_four_eq_one_iff.mpr hx
    have hy4 : y ^ 4 = 1 := gaussianInt_pow_four_eq_one_iff.mpr hy
    have hz2 : z ^ 2 = -2 * iGauss := by
      have hi2 : (iGauss * (1 + iGauss)) ^ 2 = -2 * iGauss := by
        calc (iGauss * (1 + iGauss)) ^ 2
            = iGauss ^ 2 + 2 * (iGauss * iGauss ^ 2) + iGauss ^ 4 := by ring
          _ = -2 * iGauss := by rw [iGauss_sq, iGauss_pow_four]; ring
      rcases hz with rfl | rfl
      · exact hi2
      · calc (-(iGauss * (1 + iGauss))) ^ 2 = (iGauss * (1 + iGauss)) ^ 2 := by ring
          _ = -2 * iGauss := hi2
    have hz0 : z ≠ 0 := by
      rcases hz with rfl | rfl
      · exact iGauss_mul_one_add_iGauss_ne_zero
      · exact neg_ne_zero.mpr iGauss_mul_one_add_iGauss_ne_zero
    refine ⟨?_, ?_, fun d hdx _ _ ↦ isUnit_of_dvd_unit hdx hx_unit⟩
    · calc x ^ 4 + y ^ 4 = 2 := by rw [hx4, hy4]; ring
        _ = -2 * iGauss ^ 2 := by rw [iGauss_sq]; ring
        _ = iGauss * (-2 * iGauss) := by ring
        _ = iGauss * z ^ 2 := by rw [hz2]
    · rw [isTrivialSolution_iff]
      exact mul_ne_zero (mul_ne_zero hx_unit.ne_zero hy_unit.ne_zero) hz0

/-! ### 3. Theorem 2: Hilbert's Theorems for $x^4 \pm y^4 = z^2$ -/

/-- Every solution `(x, y, z)` to `x ^ 4 + y ^ 4 = z ^ 2` in $\mathbb{Q}(i)$ is trivial
(`x * y * z = 0`). -/
theorem fermat_add_eq_sq_qi {x y z : Qi} (h : x ^ 4 + y ^ 4 = z ^ 2) :
    IsTrivialSolution x y z := by
  by_contra hnt
  obtain ⟨_, hy0, _, ha0⟩ := not_isTrivialSolution_qi_unpack hnt
  have ha2 : ((x / y) * (z / y ^ 2)) ^ 2 = ((x / y) ^ 2) ^ 3 + (x / y) ^ 2 := by
    simpa only [one_mul] using
      curve_eq_of_quartic_one (ε := 1) hy0 (by linear_combination h)
  exact curvePlus_yCoord_ne_zero_false (curvePlus_nonsingular_of_eq_qi ha2) ha0

/-- Every solution `(x, y, z)` to `x ^ 4 - y ^ 4 = z ^ 2` in $\mathbb{Q}(i)$ is trivial
(`x * y * z = 0`). -/
theorem fermat_sub_eq_sq_qi {x y z : Qi} (h : x ^ 4 - y ^ 4 = z ^ 2) :
    IsTrivialSolution x y z := by
  by_contra hnt
  obtain ⟨_, hy0, _, ha0⟩ := not_isTrivialSolution_qi_unpack hnt
  have ha2 : ((x / y) * (z / y ^ 2)) ^ 2 = ((x / y) ^ 2) ^ 3 - (x / y) ^ 2 := by
    simpa only [neg_one_mul, ← sub_eq_add_neg] using
      curve_eq_of_quartic_one (ε := -1) hy0 (by linear_combination h)
  set s : Qi := x / y
  set t : Qi := z / y ^ 2
  set r : Qi := s ^ 2
  set a : Qi := s * t
  have hns : (curveMinus Qi).toAffine.Nonsingular r a := curveMinus_nonsingular_of_eq_qi ha2
  set P : (curveMinus Qi).toAffine.Point := Affine.Point.some r a hns
  have hr_eq : r = P.xCoord := (Affine.Point.xCoord_some hns).symm
  have ha_eq : a = P.yCoord := (Affine.Point.yCoord_some hns).symm
  rcases curveMinus_point_eq_cases P with
      h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0
  · exact Affine.Point.some_ne_zero hns h0
  · rw [h0, curveMinusPointZero_yCoord] at ha_eq
    exact ha0 ha_eq
  · rw [h0, curveMinusPointOne_yCoord] at ha_eq
    exact ha0 ha_eq
  · rw [h0, curveMinusPointNegOne_yCoord] at ha_eq
    exact ha0 ha_eq
  · rw [h0, curveMinusPointIOneSubI_xCoord] at hr_eq
    exact not_isSquare_iQi ⟨s, by rw [← sq]; exact hr_eq.symm⟩
  · rw [h0, curveMinusPointINegOneSubI_xCoord] at hr_eq
    exact not_isSquare_iQi ⟨s, by rw [← sq]; exact hr_eq.symm⟩
  · rw [h0, curveMinusPointNegIOneAddI_xCoord] at hr_eq
    exact not_isSquare_neg_iQi ⟨s, by rw [← sq]; exact hr_eq.symm⟩
  · rw [h0, curveMinusPointNegINegOneAddI_xCoord] at hr_eq
    exact not_isSquare_neg_iQi ⟨s, by rw [← sq]; exact hr_eq.symm⟩

/-- Every solution `(x, y, z)` to `x ^ 4 + y ^ 4 = z ^ 2` in Gaussian integers $\mathbb{Z}[i]$ is
trivial (`x * y * z = 0`). -/
theorem fermat_add_eq_sq {x y z : GaussianInt} (h : x ^ 4 + y ^ 4 = z ^ 2) :
    IsTrivialSolution x y z := by
  apply isTrivialSolution_of_algebraMap
  apply fermat_add_eq_sq_qi
  have hq := congrArg (algebraMap GaussianInt Qi) h
  simpa only [map_add, map_pow] using hq

/-- Every solution `(x, y, z)` to `x ^ 4 - y ^ 4 = z ^ 2` in Gaussian integers $\mathbb{Z}[i]$ is
trivial (`x * y * z = 0`). -/
theorem fermat_sub_eq_sq {x y z : GaussianInt} (h : x ^ 4 - y ^ 4 = z ^ 2) :
    IsTrivialSolution x y z := by
  apply isTrivialSolution_of_algebraMap
  apply fermat_sub_eq_sq_qi
  have hq := congrArg (algebraMap GaussianInt Qi) h
  simpa only [map_sub, map_pow] using hq

/-! ### 4. Proof-Step Sign Verification (`main.tex` Lines 72 and 82) -/

private lemma iQi_pow_three : iQi ^ 3 = -iQi := by
  rw [pow_succ, iQi_sq]
  ring

private lemma mul_iQi_eq_iff_eq_neg_mul (u v : Qi) : iQi * u = v ↔ u = -iQi * v := by
  constructor
  · intro h
    rw [← h]
    calc u = -(iQi ^ 2) * u := by rw [iQi_sq]; ring
      _ = -iQi * (iQi * u) := by ring
  · intro h
    rw [h]
    calc iQi * (-iQi * v) = -(iQi ^ 2) * v := by ring
      _ = v := by rw [iQi_sq]; ring

/-- Under the substitution `b = -iQi * r`, the identity `iQi * a ^ 2 = r ^ 3 - r` is equivalent to
`a ^ 2 = -(b ^ 3 + b)`. -/
theorem erratum_variable_change_neg_sign_plus (r a : Qi) :
    iQi * a ^ 2 = r ^ 3 - r ↔ let b := -iQi * r; a ^ 2 = -(b ^ 3 + b) := by
  have hrhs : -((-iQi * r) ^ 3 + -iQi * r) = -iQi * (r ^ 3 - r) := by
    calc -((-iQi * r) ^ 3 + -iQi * r) = iQi ^ 3 * r ^ 3 + iQi * r := by ring
      _ = (-iQi) * r ^ 3 + iQi * r := by rw [iQi_pow_three]
      _ = -iQi * (r ^ 3 - r) := by ring
  dsimp only
  rw [hrhs]
  exact mul_iQi_eq_iff_eq_neg_mul (a ^ 2) (r ^ 3 - r)

/-- Under the substitution `b = iQi * r`, the identity `iQi * a ^ 2 = r ^ 3 - r` is equivalent to
`a ^ 2 = b ^ 3 + b`. -/
theorem erratum_variable_change_repair_plus (r a : Qi) :
    iQi * a ^ 2 = r ^ 3 - r ↔ let b := iQi * r; a ^ 2 = b ^ 3 + b := by
  have hrhs : (iQi * r) ^ 3 + iQi * r = -iQi * (r ^ 3 - r) := by
    calc (iQi * r) ^ 3 + iQi * r = iQi ^ 3 * r ^ 3 + iQi * r := by ring
      _ = (-iQi) * r ^ 3 + iQi * r := by rw [iQi_pow_three]
      _ = -iQi * (r ^ 3 - r) := by ring
  dsimp only
  rw [hrhs]
  exact mul_iQi_eq_iff_eq_neg_mul (a ^ 2) (r ^ 3 - r)

/-- Under the substitution `b = -iQi * r`, the identity `iQi * a ^ 2 = r ^ 3 + r` is equivalent to
`a ^ 2 = -(b ^ 3 - b)`. -/
theorem erratum_variable_change_neg_sign_minus (r a : Qi) :
    iQi * a ^ 2 = r ^ 3 + r ↔ let b := -iQi * r; a ^ 2 = -(b ^ 3 - b) := by
  have hrhs : -((-iQi * r) ^ 3 - -iQi * r) = -iQi * (r ^ 3 + r) := by
    calc -((-iQi * r) ^ 3 - -iQi * r) = iQi ^ 3 * r ^ 3 - iQi * r := by ring
      _ = (-iQi) * r ^ 3 - iQi * r := by rw [iQi_pow_three]
      _ = -iQi * (r ^ 3 + r) := by ring
  dsimp only
  rw [hrhs]
  exact mul_iQi_eq_iff_eq_neg_mul (a ^ 2) (r ^ 3 + r)

/-- Under the substitution `b = iQi * r`, the identity `iQi * a ^ 2 = r ^ 3 + r` is equivalent to
`a ^ 2 = b ^ 3 - b`. -/
theorem erratum_variable_change_repair_minus (r a : Qi) :
    iQi * a ^ 2 = r ^ 3 + r ↔ let b := iQi * r; a ^ 2 = b ^ 3 - b := by
  have hrhs : (iQi * r) ^ 3 - iQi * r = -iQi * (r ^ 3 + r) := by
    calc (iQi * r) ^ 3 - iQi * r = iQi ^ 3 * r ^ 3 - iQi * r := by ring
      _ = (-iQi) * r ^ 3 - iQi * r := by rw [iQi_pow_three]
      _ = -iQi * (r ^ 3 + r) := by ring
  dsimp only
  rw [hrhs]
  exact mul_iQi_eq_iff_eq_neg_mul (a ^ 2) (r ^ 3 + r)

/-- For the primitive nontrivial Gaussian-integer solution `(1, 1, iGauss * (1 + iGauss))` to
`x ^ 4 + y ^ 4 = iGauss * z ^ 2`, setting `s = x / y`, `t = z / y ^ 2`, `r = s ^ 2`, `a = s * t`,
and `b = -iQi * r` yields `a ^ 2 = -(b ^ 3 - b)` and `a ^ 2 ≠ b ^ 3 - b`. -/
theorem erratum_line82_counterexample :
    let x : GaussianInt := 1
    let y : GaussianInt := 1
    let z : GaussianInt := iGauss * (1 + iGauss)
    let s : Qi := algebraMap GaussianInt Qi x / algebraMap GaussianInt Qi y
    let t : Qi := algebraMap GaussianInt Qi z / algebraMap GaussianInt Qi y ^ 2
    let r : Qi := s ^ 2
    let a : Qi := s * t
    let b : Qi := -iQi * r
    x ^ 4 + y ^ 4 = iGauss * z ^ 2 ∧
      ¬ IsTrivialSolution x y z ∧
      (∀ d : GaussianInt, d ∣ x → d ∣ y → d ∣ z → IsUnit d) ∧
      a ^ 2 ≠ b ^ 3 - b ∧
      a ^ 2 = -(b ^ 3 - b) := by
  dsimp only
  have hsol := (fermat_add_eq_i_mul_sq_coprime_iff 1 1 (iGauss * (1 + iGauss))).mpr
    ⟨Or.inl rfl, Or.inl rfl, Or.inl rfl⟩
  have hs : algebraMap GaussianInt Qi (1 : GaussianInt) /
      algebraMap GaussianInt Qi (1 : GaussianInt) = 1 := by simp
  have ht : algebraMap GaussianInt Qi (iGauss * (1 + iGauss)) /
      algebraMap GaussianInt Qi (1 : GaussianInt) ^ 2 = iQi * (1 + iQi) := by
    simp [iQi_def]
  have ha2 : (1 * (iQi * (1 + iQi))) ^ 2 = -2 * iQi := by
    calc (1 * (iQi * (1 + iQi))) ^ 2 = (iQi * (1 + iQi)) ^ 2 := by ring
      _ = -2 * iQi := iQi_mul_one_add_iQi_sq
  have hb3 : (-iQi * 1 ^ 2) ^ 3 - -iQi * 1 ^ 2 = 2 * iQi := by
    calc (-iQi * 1 ^ 2) ^ 3 - -iQi * 1 ^ 2 = -(iQi ^ 3) + iQi := by ring
      _ = 2 * iQi := by rw [iQi_pow_three]; ring
  refine ⟨hsol.1, hsol.2.1, hsol.2.2, ?_, ?_⟩
  · rw [hs, ht, ha2, hb3]
    intro hbad
    have h4i : (4 : Qi) * iQi = 0 := by linear_combination -hbad
    exact iQi_ne_zero ((mul_eq_zero.mp h4i).resolve_left (by norm_num))
  · rw [hs, ht, ha2, hb3]
    ring

end Papers.arxiv_1005_1528
