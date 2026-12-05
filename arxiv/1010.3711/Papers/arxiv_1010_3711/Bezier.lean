module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yilmaz Simsek, "Construction a new
   generating function of Bernstein type polynomials", arXiv:1010.3711 (v1),
   https://arxiv.org/abs/1010.3711, DOI: https://doi.org/10.1016/j.amc.2011.01.074. Original
   paper copyright (c) 2010 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Convex.Hull
public import Papers.arxiv_1010_3711.Defs

import Papers.arxiv_1010_3711.GeneratingFunction

/-!
# Bézier Curves and Unified Bernstein-Type Blending

This module formalizes Section 5 of Yilmaz Simsek, *Construction a new generating function of
Bernstein type polynomials* (`arXiv:1010.3711v1`), under standard Lean axioms. It develops:
- the center-of-mass reduction for four weighted control points via Mathlib's canonical
  `Finset.centerMass` when the weights sum to $1$,
- explicit formulas and partition-of-unity identity for the cubic Bézier blending weights
  $m_0(x), m_1(x), m_2(x), m_3(x)$, together with identification of the cubic center-of-mass
  curve with the degree-$3$ Bézier curve,
- equivalence between the unified Bézier curve $\mathbb{B}_n(x)$ built from the normalized
  Bernstein-type polynomials $\mathfrak{g}_n(k; x)$ and the classical degree-$n$ Bézier curve
  $B(x)$,
- endpoint interpolation at $x = 0$ and $x = 1$, and the convex-hull enclosure property on
  $[0, 1]$,
- a non-degenerate intended-domain sanity check evaluating $\mathfrak{S}_n$, $\mathfrak{g}_n$,
  $\mathbb{S}_n$, and $\mathbb{B}_n$ at concrete parameters.

## Main declarations

- `Papers.arxiv_1010_3711.centerMass_univ_fin4_eq_of_sum_eq_one`,
  `Papers.arxiv_1010_3711.cubicBezierWeight_zero`,
  `Papers.arxiv_1010_3711.cubicBezierWeight_one`,
  `Papers.arxiv_1010_3711.cubicBezierWeight_two`,
  `Papers.arxiv_1010_3711.cubicBezierWeight_three`,
  `Papers.arxiv_1010_3711.sum_cubicBezierWeight`,
  `Papers.arxiv_1010_3711.centerMass_cubicBezierWeight`:
  four-point center of mass (`Finset.centerMass`) and cubic Bézier curve weights
- `Papers.arxiv_1010_3711.unifiedBezierCurve_eq_bezierCurve`,
  `Papers.arxiv_1010_3711.cubicBezier_eq_unifiedBezierCurve`,
  `Papers.arxiv_1010_3711.unifiedBezierCurve_zero`,
  `Papers.arxiv_1010_3711.unifiedBezierCurve_one`,
  `Papers.arxiv_1010_3711.unifiedBezierCurve_mem_convexHull`:
  degree-$n$ and unified Bézier curve identities, endpoint interpolation, and convex-hull property
- `Papers.arxiv_1010_3711.intended_domain_nonvacuity_witness`:
  concrete non-degenerate numerical witness across the paper's core constructions

## Source correspondence

- `main.tex` (`arXiv:1010.3711v1`), Section 5:
  - `main.tex:465-495`: `centerMass_univ_fin4_eq_of_sum_eq_one`, `cubicBezierWeight_zero`,
    `cubicBezierWeight_one`, `cubicBezierWeight_two`, `cubicBezierWeight_three`,
    `sum_cubicBezierWeight`, `centerMass_cubicBezierWeight`
  - `main.tex:509-536` (Eq. (5.1)): `unifiedBezierCurve_eq_bezierCurve`,
    `cubicBezier_eq_unifiedBezierCurve`, `unifiedBezierCurve_zero`, `unifiedBezierCurve_one`,
    `unifiedBezierCurve_mem_convexHull`

## Formalization notes

In `main.tex:474`, the source prints $m_1 = 3t(1 - x)^2$ and $m_2 = 3t^2(1 - x)$ with a
typographical parameter slip $t$ for $x$ (immediately described as functions of $x$ summing
identically to $1$), and in `main.tex:534` writes $\mathbb{B}_n(x, y)$ with an unused $y$
argument on the left-hand side; both are normalized cleanly here.
-/

public section

namespace Papers.arxiv_1010_3711

open Finset

/-! ### 1. Four-point center of mass and cubic Bézier weights -/

/-- When four real masses sum to $1$, their canonical `Finset.centerMass` over `Fin 4` equals the
affine combination $\sum_{i=0}^{3} m_i P_i$. -/
theorem centerMass_univ_fin4_eq_of_sum_eq_one {E : Type*} [AddCommGroup E] [Module ℝ E]
    {m : Fin 4 → ℝ} (hm : ∑ i : Fin 4, m i = 1) (P : Fin 4 → E) :
    (Finset.univ : Finset (Fin 4)).centerMass m P = ∑ i : Fin 4, m i • P i :=
  Finset.centerMass_eq_of_sum_1 Finset.univ P hm

/-- Explicit formula for the $0$-th cubic Bézier blending weight: $m_0(x) = (1 - x)^3$. -/
theorem cubicBezierWeight_zero (x : ℝ) : cubicBezierWeight 0 x = (1 - x) ^ 3 := by
  rw [cubicBezierWeight_def, Fin.val_zero, bernsteinPolynomial, Polynomial.eval_mul,
    Polynomial.eval_mul, Polynomial.eval_natCast, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X]
  norm_num

/-- Explicit formula for the $1$-st cubic Bézier blending weight: $m_1(x) = 3 x (1 - x)^2$. -/
theorem cubicBezierWeight_one (x : ℝ) : cubicBezierWeight 1 x = 3 * x * (1 - x) ^ 2 := by
  rw [cubicBezierWeight_def, Fin.val_one, bernsteinPolynomial, Polynomial.eval_mul,
    Polynomial.eval_mul, Polynomial.eval_natCast, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X]
  norm_num

/-- Explicit formula for the $2$-nd cubic Bézier blending weight: $m_2(x) = 3 x^2 (1 - x)$. -/
theorem cubicBezierWeight_two (x : ℝ) : cubicBezierWeight 2 x = 3 * x ^ 2 * (1 - x) := by
  rw [cubicBezierWeight_def, Fin.val_two, bernsteinPolynomial, Polynomial.eval_mul,
    Polynomial.eval_mul, Polynomial.eval_natCast, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X]
  norm_num

/-- Explicit formula for the $3$-rd cubic Bézier blending weight: $m_3(x) = x^3$. -/
theorem cubicBezierWeight_three (x : ℝ) : cubicBezierWeight 3 x = x ^ 3 := by
  rw [cubicBezierWeight_def]
  have hval : ((3 : Fin 4) : ℕ) = 3 := rfl
  rw [hval, bernsteinPolynomial, Polynomial.eval_mul, Polynomial.eval_mul,
    Polynomial.eval_natCast, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_pow,
    Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X]
  norm_num

/-- The four cubic Bézier blending weights form a partition of unity:
$m_0(x) + m_1(x) + m_2(x) + m_3(x) = 1$. -/
theorem sum_cubicBezierWeight (x : ℝ) : ∑ i : Fin 4, cubicBezierWeight i x = 1 := by
  rw [Fin.sum_univ_four, cubicBezierWeight_zero, cubicBezierWeight_one, cubicBezierWeight_two,
    cubicBezierWeight_three]
  ring

/-- The canonical `Finset.centerMass` of four control points weighted by `cubicBezierWeight`
equals the classical degree-$3$ Bézier curve. -/
theorem centerMass_cubicBezierWeight {E : Type*} [AddCommGroup E] [Module ℝ E]
    (P : Fin 4 → E) (x : ℝ) :
    (Finset.univ : Finset (Fin 4)).centerMass (fun i ↦ cubicBezierWeight i x) P =
      bezierCurve 3 P x := by
  rw [centerMass_univ_fin4_eq_of_sum_eq_one (sum_cubicBezierWeight x), bezierCurve_def]
  simp_rw [cubicBezierWeight_def]

/-! ### 2. Degree-$n$ and unified Bézier curves -/

/-- The unified Bézier curve defined via the normalized Bernstein-type basis $\mathfrak{g}_n$
coincides with the classical degree-$n$ Bézier curve for every $x \in \mathbb{R}$. -/
theorem unifiedBezierCurve_eq_bezierCurve {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (n : ℕ) (P : Fin (n + 1) → E) (x : ℝ) :
    unifiedBezierCurve n P x = bezierCurve n P x := by
  rw [unifiedBezierCurve_def, bezierCurve_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [simsekNormalizedBasis_eq_bernsteinPolynomial]

/-- The cubic `Finset.centerMass` Bézier curve coincides with the unified degree-$3$ Bézier
curve. -/
theorem cubicBezier_eq_unifiedBezierCurve {E : Type*} [AddCommGroup E] [Module ℝ E]
    (P : Fin 4 → E) (x : ℝ) :
    (Finset.univ : Finset (Fin 4)).centerMass (fun i ↦ cubicBezierWeight i x) P =
      unifiedBezierCurve 3 P x := by
  rw [centerMass_cubicBezierWeight, unifiedBezierCurve_eq_bezierCurve]

/-- Endpoint interpolation at $x = 0$: the unified degree-$n$ Bézier curve starts at $P_0$. -/
theorem unifiedBezierCurve_zero {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (n : ℕ) (P : Fin (n + 1) → E) :
    unifiedBezierCurve n P 0 = P 0 := by
  rw [unifiedBezierCurve_eq_bezierCurve, bezierCurve_def,
    Finset.sum_eq_single (0 : Fin (n + 1))]
  · rw [Fin.val_zero, bernsteinPolynomial, Polynomial.eval_mul, Polynomial.eval_mul,
      Polynomial.eval_natCast, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_pow,
      Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X]
    simp
  · intro k _ hk
    have hk0 : (k : ℕ) ≠ 0 := by
      intro h
      exact hk (Fin.ext h)
    rw [bernsteinPolynomial, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_natCast,
      Polynomial.eval_pow, Polynomial.eval_X, zero_pow hk0, mul_zero, zero_mul, zero_smul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Endpoint interpolation at $x = 1$: the unified degree-$n$ Bézier curve ends at $P_n$. -/
theorem unifiedBezierCurve_one {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (n : ℕ) (P : Fin (n + 1) → E) :
    unifiedBezierCurve n P 1 = P (Fin.last n) := by
  rw [unifiedBezierCurve_eq_bezierCurve, bezierCurve_def,
    Finset.sum_eq_single (Fin.last n)]
  · rw [Fin.val_last, bernsteinPolynomial, Polynomial.eval_mul, Polynomial.eval_mul,
      Polynomial.eval_natCast, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_pow,
      Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X]
    simp
  · intro k _ hk
    have hkn : n - (k : ℕ) ≠ 0 := by
      have hlt : (k : ℕ) < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp k.isLt) fun h ↦
        hk (Fin.ext h)
      omega
    rw [bernsteinPolynomial, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_natCast,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_one, Polynomial.eval_X, sub_self, zero_pow hkn, mul_zero, zero_smul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Convex-hull property: for every $x \in [0, 1]$, the point $\mathbb{B}_n(x)$ on the unified
Bézier curve lies in the convex hull of its control points $\{P_0, \dots, P_n\}$. -/
theorem unifiedBezierCurve_mem_convexHull {E : Type*} [AddCommGroup E] [Module ℝ E]
    (n : ℕ) (P : Fin (n + 1) → E) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    unifiedBezierCurve n P x ∈ convexHull ℝ (Set.range P) := by
  rw [unifiedBezierCurve_eq_bezierCurve, bezierCurve_def]
  refine (convex_convexHull ℝ (Set.range P)).sum_mem ?_ ?_ ?_
  · intro k _
    exact Polynomial.bernsteinPolynomial_eval_nonneg hx0 hx1
  · rw [Fin.sum_univ_eq_sum_range (fun k ↦ (bernsteinPolynomial ℝ n k).eval x)]
    have hsum := sum_simsekNormalizedBasis n x
    simpa [simsekNormalizedBasis_eq_bernsteinPolynomial] using hsum
  · intro k _
    exact subset_convexHull ℝ (Set.range P) (Set.mem_range_self k)

/-! ### 3. Non-degenerate intended-domain sanity witness -/

/-- Concrete intended-domain witness verifying non-degeneracy across the Bernstein-type
polynomials $\mathfrak{S}_5(4, 1/3)$, the normalized basis $\mathfrak{g}_5(4, 1/3)$, the
operator $\mathbb{S}_5(\mathrm{id})(1/3)$, and the cubic unified Bézier curve at $x = 1/2$ on
control points $P_i = (i, i^2) \in \mathbb{R}^2$. -/
theorem intended_domain_nonvacuity_witness :
    simsekPoly 5 2 2 (1 / 3) = 5 / 486 ∧
      simsekPoly 5 2 2 (1 / 3) ≠ 0 ∧
      simsekNormalizedPoly 5 2 2 (1 / 3) = 10 / 243 ∧
      simsekBernsteinOperator 5 (fun t ↦ t) (1 / 3) = 1 / 3 ∧
      unifiedBezierCurve 3 (fun i : Fin 4 ↦ ((i : ℝ), ((i : ℝ) ^ 2))) (1 / 2) =
        ((3 / 2 : ℝ), (3 : ℝ)) := by
  have hS : simsekPoly 5 2 2 (1 / 3) = 5 / 486 := by
    rw [simsekPoly_explicit (by decide : 2 * 2 ≤ 5)]
    norm_num
  have hS_ne : simsekPoly 5 2 2 (1 / 3) ≠ 0 := by
    rw [hS]
    norm_num
  have hg : simsekNormalizedPoly 5 2 2 (1 / 3) = 10 / 243 := by
    rw [simsekNormalizedPoly_def, hS]
    norm_num
  have hop : simsekBernsteinOperator 5 (fun t ↦ t) (1 / 3) = 1 / 3 :=
    simsekBernsteinOperator_id (by decide : 1 ≤ 5) (1 / 3)
  have hbez : unifiedBezierCurve 3 (fun i : Fin 4 ↦ ((i : ℝ), ((i : ℝ) ^ 2))) (1 / 2) =
      ((3 / 2 : ℝ), (3 : ℝ)) := by
    rw [unifiedBezierCurve_eq_bezierCurve, bezierCurve_def]
    simp_rw [← cubicBezierWeight_def]
    rw [Fin.sum_univ_four, cubicBezierWeight_zero, cubicBezierWeight_one, cubicBezierWeight_two,
      cubicBezierWeight_three]
    ext <;> simp <;> norm_num
  exact ⟨hS, hS_ne, hg, hop, hbez⟩

end Papers.arxiv_1010_3711

end
