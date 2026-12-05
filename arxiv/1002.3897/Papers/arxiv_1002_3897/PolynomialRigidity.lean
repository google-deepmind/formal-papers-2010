module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keomkyo Seo, "Sphere-foliated minimal and
   constant mean curvature hypersurfaces in product spaces", arXiv:1002.3897,
   https://arxiv.org/abs/1002.3897. Original paper copyright (c) 2010 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1002_3897.Defs

import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Polynomial Rigidity and Global Constancy of Moving Hyperbolic Sphere Centers

This module establishes the algebraic extraction of horizontal center stationarity (`c' = 0`) and
hyperbolic center height stationarity (`r * r' - k * k' = 0`) from the squared mean-curvature
polynomial identity on a positive-radius Euclidean sphere in `UpperHalfSpace E`, together with
local-to-global constancy of the hyperbolic sphere centers along any preconnected horizontally
sphere-foliated hypersurface in `UpperHalfSpace E × ℝ`.

## Main declarations

* `Papers.«arxiv-1002.3897».eq_zero_of_meanCurvature_poly_on_sphere`: algebraic extraction of
  `r * r' - k * k' = 0 ∧ c' = 0` from the squared mean-curvature polynomial identity on a sphere of
  radius `r` with `0 < r < k`, for either `H ≠ 0` (`n ≥ 2`) or `H = 0` (`n ≥ 3`), and for both
  ambient signature signs `ε = 1` (Riemannian) and `ε = -1` (Lorentzian).
* `Papers.«arxiv-1002.3897».hasDerivAt_hyperbolicCenterHeight`: derivative formula
  `d/dt √(k(t)² - r(t)²) = (k(t) * k' - r(t) * r') / √(k(t)² - r(t)²)` and vanishing criterion.
* `Papers.«arxiv-1002.3897».isRotationallySymmetric_of_local_const_center`: local-to-global
  constancy of the hyperbolic center on a preconnected horizontally sphere-foliated hypersurface,
  yielding `IsRotationallySymmetric φ`.

## Source correspondence

* `arXiv:1002.3897v1`, Section 2: coefficient extraction from equation `(2.2)` and derivative of
  `K(t) = √(k(t)² - r(t)²)`.
* `arXiv:1002.3897v1`, Section 3: coefficient extraction from equation `(3.2)` and equations
  `(3.3)`–`(3.4)`.

## Formalization notes

No source discrepancies in the results of this module; see `## Formalization Notes` in
`Papers/arxiv-1002.3897/README.md` for package-wide notes.
-/

public section

namespace Papers.arxiv_1002_3897

open Metric Module Polynomial Set Topology
open TauCeti TauCeti.UpperHalfSpace
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology

noncomputable section

/-! ### 1. Algebraic Extraction from the Squared Mean-Curvature Polynomial Identity -/

section PolynomialExtraction

/-- Evaluating the cleared-denominator mean-curvature polynomials along a rational circle
parametrization `τ ↦ (y(τ), x_n(τ))` in direction `v` yields `r * r' - k * k' = 0` and
`⟪v, c'⟫ = 0`. -/
private theorem eq_zero_of_meanCurvature_poly_along_unit
    {n : ℕ} {k r k' r' k'' r'' s α β H ε : ℝ}
    (hr : 0 < r) (hrk : r < k)
    (hH : (H ≠ 0 ∧ 2 ≤ n) ∨ (H = 0 ∧ 3 ≤ n))
    (hpoly : ∀ τ : ℝ,
      let D := 1 + τ ^ 2
      let u := (2 * r * τ / D) * α
      let w := (2 * r * τ / D) * β
      let xn := k + r * (1 - τ ^ 2) / D
      let A := u + (xn - k) * k' + r * r'
      let S2 := ε * r ^ 2 * xn ^ 2 + A ^ 2
      let P :=
        ((n - 2 : ℝ) * k * k' ^ 2 + ε * (n - 1 : ℝ) * k * r ^ 2 +
            2 * k' * r * r' - r ^ 2 * k'') * xn ^ 3 +
          (-2 * (n - 2 : ℝ) * k ^ 2 * k' ^ 2 + 2 * (n - 3 : ℝ) * k * k' * r * r' +
            2 * (n - 2 : ℝ) * k * k' * u +
            (k * k'' + k' ^ 2 + r' ^ 2 + s - w) * r ^ 2 - r ^ 3 * r'' +
            2 * r * r' * u) * xn ^ 2 +
          k * (n - 2 : ℝ) * (u + r * r' - k * k') ^ 2 * xn
      (n : ℝ) ^ 2 * H ^ 2 * S2 ^ 3 = P ^ 2) :
    r * r' - k * k' = 0 ∧ α = 0 := by
  have hk_pos : 0 < k := hr.trans hrk
  have hkmr_pos : 0 < k - r := sub_pos.mpr hrk
  have hkpr_pos : 0 < k + r := by linarith
  let Dp : ℝ[X] := 1 + X ^ 2
  let Xp : ℝ[X] := C (k + r) + C (k - r) * X ^ 2
  let Up : ℝ[X] := C (2 * r * α) * X
  let Wp : ℝ[X] := C (2 * r * β) * X
  let Ap : ℝ[X] := Up + C (r * k') * (1 - X ^ 2) + C (r * r') * Dp
  let S2p : ℝ[X] := C (ε * r ^ 2) * Xp ^ 2 + Ap ^ 2
  let c3 : ℝ :=
    (n - 2 : ℝ) * k * k' ^ 2 + ε * (n - 1 : ℝ) * k * r ^ 2 + 2 * k' * r * r' - r ^ 2 * k''
  let c20 : ℝ :=
    -2 * (n - 2 : ℝ) * k ^ 2 * k' ^ 2 + 2 * (n - 3 : ℝ) * k * k' * r * r' +
      (k * k'' + k' ^ 2 + r' ^ 2 + s) * r ^ 2 - r ^ 3 * r''
  let c2u : ℝ := 2 * (n - 2 : ℝ) * k * k' + 2 * r * r'
  let C2p : ℝ[X] := C c20 * Dp + C c2u * Up - C (r ^ 2) * Wp
  let Lp : ℝ[X] := Up + C (r * r' - k * k') * Dp
  let Qp : ℝ[X] := C c3 * Xp ^ 2 + C2p * Xp + C (k * (n - 2 : ℝ)) * Lp ^ 2
  let Pp : ℝ[X] := Xp * Qp
  let Fp : ℝ[X] := C ((n : ℝ) ^ 2 * H ^ 2) * S2p ^ 3 - Pp ^ 2
  have hFp_eval : ∀ τ : ℝ, Fp.eval τ = 0 := by
    intro τ
    have hD_pos : 0 < 1 + τ ^ 2 := by positivity
    have hD_ne : (1 + τ ^ 2 : ℝ) ≠ 0 := hD_pos.ne'
    have hτ := hpoly τ
    dsimp only at hτ
    have hDp : Dp.eval τ = 1 + τ ^ 2 := by simp [Dp]
    have hXp : Xp.eval τ = (1 + τ ^ 2) * (k + r * (1 - τ ^ 2) / (1 + τ ^ 2)) := by
      simp only [Xp, eval_add, eval_mul, eval_C, eval_pow, eval_X]
      field_simp [hD_ne]
      ring
    have hUp : Up.eval τ = (1 + τ ^ 2) * ((2 * r * τ / (1 + τ ^ 2)) * α) := by
      simp only [Up, eval_mul, eval_C, eval_X]
      field_simp [hD_ne]
    have hWp : Wp.eval τ = (1 + τ ^ 2) * ((2 * r * τ / (1 + τ ^ 2)) * β) := by
      simp only [Wp, eval_mul, eval_C, eval_X]
      field_simp [hD_ne]
    have hAp : Ap.eval τ =
        (1 + τ ^ 2) * ((2 * r * τ / (1 + τ ^ 2)) * α +
          (k + r * (1 - τ ^ 2) / (1 + τ ^ 2) - k) * k' + r * r') := by
      simp only [Ap, eval_add, eval_mul, eval_sub, eval_one, eval_pow, eval_C, eval_X, hUp, hDp]
      field_simp [hD_ne]
      ring
    have hS2p : S2p.eval τ =
        (1 + τ ^ 2) ^ 2 * (ε * r ^ 2 * (k + r * (1 - τ ^ 2) / (1 + τ ^ 2)) ^ 2 +
          ((2 * r * τ / (1 + τ ^ 2)) * α +
            (k + r * (1 - τ ^ 2) / (1 + τ ^ 2) - k) * k' + r * r') ^ 2) := by
      simp only [S2p, eval_add, eval_mul, eval_C, eval_pow, hXp, hAp]
      ring
    have hPp : Pp.eval τ =
        (1 + τ ^ 2) ^ 3 *
          (((n - 2 : ℝ) * k * k' ^ 2 + ε * (n - 1 : ℝ) * k * r ^ 2 +
              2 * k' * r * r' - r ^ 2 * k'') * (k + r * (1 - τ ^ 2) / (1 + τ ^ 2)) ^ 3 +
            (-2 * (n - 2 : ℝ) * k ^ 2 * k' ^ 2 + 2 * (n - 3 : ℝ) * k * k' * r * r' +
              2 * (n - 2 : ℝ) * k * k' * ((2 * r * τ / (1 + τ ^ 2)) * α) +
              (k * k'' + k' ^ 2 + r' ^ 2 + s - (2 * r * τ / (1 + τ ^ 2)) * β) * r ^ 2 -
              r ^ 3 * r'' + 2 * r * r' * ((2 * r * τ / (1 + τ ^ 2)) * α)) *
              (k + r * (1 - τ ^ 2) / (1 + τ ^ 2)) ^ 2 +
            k * (n - 2 : ℝ) *
              ((2 * r * τ / (1 + τ ^ 2)) * α + r * r' - k * k') ^ 2 *
              (k + r * (1 - τ ^ 2) / (1 + τ ^ 2))) := by
      simp only [Pp, Qp, C2p, Lp, eval_add, eval_sub, eval_mul, eval_pow, eval_C,
        hXp, hUp, hWp, hDp, c3, c20, c2u]
      ring
    simp only [Fp, eval_sub, eval_mul, eval_C, eval_pow, hS2p, hPp]
    have hmul :
        (n : ℝ) ^ 2 * H ^ 2 *
            ((1 + τ ^ 2) ^ 2 *
              (ε * r ^ 2 * (k + r * (1 - τ ^ 2) / (1 + τ ^ 2)) ^ 2 +
                ((2 * r * τ / (1 + τ ^ 2)) * α +
                  (k + r * (1 - τ ^ 2) / (1 + τ ^ 2) - k) * k' + r * r') ^ 2)) ^ 3 =
          ((1 + τ ^ 2) ^ 3 *
            (((n - 2 : ℝ) * k * k' ^ 2 + ε * (n - 1 : ℝ) * k * r ^ 2 +
                2 * k' * r * r' - r ^ 2 * k'') * (k + r * (1 - τ ^ 2) / (1 + τ ^ 2)) ^ 3 +
              (-2 * (n - 2 : ℝ) * k ^ 2 * k' ^ 2 + 2 * (n - 3 : ℝ) * k * k' * r * r' +
                2 * (n - 2 : ℝ) * k * k' * ((2 * r * τ / (1 + τ ^ 2)) * α) +
                (k * k'' + k' ^ 2 + r' ^ 2 + s - (2 * r * τ / (1 + τ ^ 2)) * β) * r ^ 2 -
                r ^ 3 * r'' + 2 * r * r' * ((2 * r * τ / (1 + τ ^ 2)) * α)) *
                (k + r * (1 - τ ^ 2) / (1 + τ ^ 2)) ^ 2 +
              k * (n - 2 : ℝ) *
                ((2 * r * τ / (1 + τ ^ 2)) * α + r * r' - k * k') ^ 2 *
                (k + r * (1 - τ ^ 2) / (1 + τ ^ 2)))) ^ 2 := by
      have hpow : ∀ a b : ℝ, (n : ℝ) ^ 2 * H ^ 2 * ((1 + τ ^ 2) ^ 2 * a) ^ 3 =
          ((1 + τ ^ 2) ^ 3 * b) ^ 2 ↔
          (1 + τ ^ 2) ^ 6 * ((n : ℝ) ^ 2 * H ^ 2 * a ^ 3) = (1 + τ ^ 2) ^ 6 * b ^ 2 := by
        intro a b
        constructor <;> intro h <;> linarith
      rw [hpow, hτ]
    exact sub_eq_zero.mpr hmul
  have hFp_zero : Fp = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot Fp ?_
    have hset : {x : ℝ | Fp.IsRoot x} = Set.univ := by
      ext x
      simp [Polynomial.IsRoot, hFp_eval x]
    rw [hset]
    exact Set.infinite_univ
  let t0 : ℝ := Real.sqrt ((k + r) / (k - r))
  have ht0_sq : t0 ^ 2 = (k + r) / (k - r) :=
    Real.sq_sqrt (div_nonneg hkpr_pos.le hkmr_pos.le)
  let z0 : ℂ := Complex.I * (t0 : ℂ)
  have hz0_sq : z0 ^ 2 = -(((k + r) / (k - r) : ℝ) : ℂ) := by
    dsimp only [z0]
    rw [mul_pow, Complex.I_sq]
    have hsq : (t0 : ℂ) ^ 2 = (((k + r) / (k - r) : ℝ) : ℂ) := by
      exact_mod_cast ht0_sq
    rw [hsq]
    ring
  have hkmr_ne_C : ((k : ℂ) - (r : ℂ)) ≠ 0 := by
    have : ((k - r : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hkmr_pos.ne'
    simpa only [Complex.ofReal_sub] using this
  have halg : ∀ x : ℝ, (algebraMap ℝ ℂ) x = (x : ℂ) := fun x ↦ by
    rw [Complex.coe_algebraMap]
  have hXp_z0 : aeval z0 Xp = 0 := by
    simp only [Xp, map_add, map_mul, map_pow, aeval_C, aeval_X, halg, hz0_sq]
    push_cast
    field_simp [hkmr_ne_C]
    ring
  have hDp_z0 : aeval z0 Dp = (((-2 * r) / (k - r) : ℝ) : ℂ) := by
    simp only [Dp, map_add, map_one, map_pow, aeval_X, hz0_sq]
    push_cast
    field_simp [hkmr_ne_C]
    ring
  let K : ℝ := Real.sqrt (k ^ 2 - r ^ 2)
  have hK_pos : 0 < K := sqrt_sq_sub_sq_pos hr.le hrk
  have ht0_eq : t0 = K / (k - r) := by
    have h1 : k ^ 2 - r ^ 2 = (k + r) * (k - r) := by ring
    have h2 : (k + r) / (k - r) = (k ^ 2 - r ^ 2) / (k - r) ^ 2 := by
      rw [h1]
      field_simp [hkmr_pos.ne']
    dsimp only [t0, K]
    rw [h2, Real.sqrt_div (by nlinarith), Real.sqrt_sq hkmr_pos.le]
  have hfactor : ((-2 * r / (k - r) : ℝ) : ℂ) ≠ 0 := by
    have hne : (-2 * r / (k - r) : ℝ) ≠ 0 := by
      apply div_ne_zero
      · linarith
      · exact hkmr_pos.ne'
    exact_mod_cast hne
  have hAp_z0 : aeval z0 Ap =
      (((-2 * r) / (k - r) : ℝ) : ℂ) *
        (((r * r' - k * k' : ℝ) : ℂ) - Complex.I * ((K * α : ℝ) : ℂ)) := by
    simp only [Ap, Up, map_add, map_sub, map_one, map_mul, map_pow, aeval_C, aeval_X,
      halg, hDp_z0, hz0_sq]
    dsimp only [z0]
    rw [ht0_eq]
    push_cast
    field_simp [hkmr_ne_C]
    ring
  have hLp_z0 : aeval z0 Lp =
      (((-2 * r) / (k - r) : ℝ) : ℂ) *
        (((r * r' - k * k' : ℝ) : ℂ) - Complex.I * ((K * α : ℝ) : ℂ)) := by
    simp only [Lp, Up, map_add, map_mul, aeval_C, aeval_X, halg, hDp_z0]
    dsimp only [z0]
    rw [ht0_eq]
    push_cast
    field_simp [hkmr_ne_C]
    ring
  have htarget_zero :
      (((r * r' - k * k' : ℝ) : ℂ) - Complex.I * ((K * α : ℝ) : ℂ)) = 0 := by
    rcases hH with ⟨hH_ne, hn2⟩ | ⟨hH_zero, hn3⟩
    · have hF_z0 : aeval z0 Fp = 0 := by rw [hFp_zero, map_zero]
      have hPp_z0 : aeval z0 Pp = 0 := by
        simp [Pp, hXp_z0]
      have hS2p_z0 : aeval z0 S2p = (aeval z0 Ap) ^ 2 := by
        simp [S2p, hXp_z0]
      simp only [Fp, map_sub, map_mul, map_pow, aeval_C, halg, hS2p_z0, hPp_z0] at hF_z0
      have hpow_zero : (((n : ℝ) ^ 2 * H ^ 2 : ℝ) : ℂ) * (aeval z0 Ap) ^ 6 = 0 := by
        push_cast
        linear_combination hF_z0
      have hcoeff_ne : (((n : ℝ) ^ 2 * H ^ 2 : ℝ) : ℂ) ≠ 0 := by
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        have hmul_ne : (n : ℝ) ^ 2 * H ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 hn_pos.ne')
          (pow_ne_zero 2 hH_ne)
        exact_mod_cast hmul_ne
      have hAp_pow : (aeval z0 Ap) ^ 6 = 0 := (mul_eq_zero.mp hpow_zero).resolve_left hcoeff_ne
      have hAp_zero : aeval z0 Ap = 0 := eq_zero_of_pow_eq_zero hAp_pow
      rw [hAp_z0] at hAp_zero
      exact (mul_eq_zero.mp hAp_zero).resolve_left hfactor
    · have hPp_sq : Pp ^ 2 = 0 := by
        have hF0 : Fp = -Pp ^ 2 := by simp [Fp, hH_zero]
        rw [hF0] at hFp_zero
        exact neg_eq_zero.mp hFp_zero
      have hPp_zero : Pp = 0 := eq_zero_of_pow_eq_zero hPp_sq
      have hXp_ne : Xp ≠ 0 := by
        intro h0
        have hev := congrArg (fun p : ℝ[X] ↦ p.eval 0) h0
        simp [Xp] at hev
        linarith
      have hQp_zero : Qp = 0 := (mul_eq_zero.mp hPp_zero).resolve_left hXp_ne
      have hQ_z0 : aeval z0 Qp = 0 := by rw [hQp_zero, map_zero]
      simp only [Qp, map_add, map_mul, map_pow, aeval_C, halg, hXp_z0,
        zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_add] at hQ_z0
      have hQ_z0' : ((k * (n - 2 : ℝ) : ℝ) : ℂ) * (aeval z0 Lp) ^ 2 = 0 := by
        simpa only [Complex.ofReal_mul] using hQ_z0
      have hcoeff_ne : ((k * (n - 2 : ℝ) : ℝ) : ℂ) ≠ 0 := by
        have hn2_pos : (0 : ℝ) < (n - 2 : ℝ) := by
          have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
          linarith
        have hmul_ne : k * (n - 2 : ℝ) ≠ 0 := mul_ne_zero hk_pos.ne' hn2_pos.ne'
        exact_mod_cast hmul_ne
      have hLp_pow : (aeval z0 Lp) ^ 2 = 0 := (mul_eq_zero.mp hQ_z0').resolve_left hcoeff_ne
      have hLp_zero : aeval z0 Lp = 0 := eq_zero_of_pow_eq_zero hLp_pow
      rw [hLp_z0] at hLp_zero
      exact (mul_eq_zero.mp hLp_zero).resolve_left hfactor
  have hre : r * r' - k * k' = 0 := by
    have h1 := congrArg Complex.re htarget_zero
    rw [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re] at h1
    linarith
  have him : α = 0 := by
    have h1 := congrArg Complex.im htarget_zero
    rw [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.zero_im] at h1
    have hmul : K * α = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left hK_pos.ne'
  exact ⟨hre, him⟩

/-- **Master algebraic extraction on a positive-radius sphere.**
If the squared mean-curvature polynomial identity `(n H)^2 S^6 = P^2` holds at every point
`(y, x_n) : E × ℝ` on the Euclidean sphere `‖y‖² + (x_n - k)² = r²` (`0 < r < k`), for any ambient
signature sign `ε : ℝ` and either `H ≠ 0` (`n ≥ 2`) or `H = 0` (`n ≥ 3`), where
`n = Module.finrank ℝ E + 1`, then both `r * r' - k * k' = 0` and `c' = 0`. -/
theorem eq_zero_of_meanCurvature_poly_on_sphere
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (hE : 1 ≤ Module.finrank ℝ E)
    {c' c'' : E} {k r k' r' k'' r'' H ε : ℝ}
    (hr : 0 < r) (hrk : r < k)
    (hH : (H ≠ 0 ∧ 2 ≤ Module.finrank ℝ E + 1) ∨ (H = 0 ∧ 3 ≤ Module.finrank ℝ E + 1))
    (hpoly : ∀ (y : E) (xn : ℝ), ‖y‖ ^ 2 + (xn - k) ^ 2 = r ^ 2 →
      let n := Module.finrank ℝ E + 1
      let A := inner ℝ y c' + (xn - k) * k' + r * r'
      let S2 := ε * r ^ 2 * xn ^ 2 + A ^ 2
      let P :=
        ((n - 2 : ℝ) * k * k' ^ 2 + ε * (n - 1 : ℝ) * k * r ^ 2 +
            2 * k' * r * r' - r ^ 2 * k'') * xn ^ 3 +
          (-2 * (n - 2 : ℝ) * k ^ 2 * k' ^ 2 + 2 * (n - 3 : ℝ) * k * k' * r * r' +
            2 * (n - 2 : ℝ) * k * k' * inner ℝ y c' +
            (k * k'' + k' ^ 2 + r' ^ 2 + ‖c'‖ ^ 2 - inner ℝ y c'') * r ^ 2 -
            r ^ 3 * r'' + 2 * r * r' * inner ℝ y c') * xn ^ 2 +
          k * (n - 2 : ℝ) * (inner ℝ y c' + r * r' - k * k') ^ 2 * xn
      (n : ℝ) ^ 2 * H ^ 2 * S2 ^ 3 = P ^ 2) :
    r * r' - k * k' = 0 ∧ c' = 0 := by
  have halong : ∀ v : E, ‖v‖ = 1 → r * r' - k * k' = 0 ∧ inner ℝ v c' = 0 := by
    intro v hv
    refine eq_zero_of_meanCurvature_poly_along_unit (n := Module.finrank ℝ E + 1)
      (k := k) (r := r) (k' := k') (r' := r') (k'' := k'') (r'' := r'')
      (s := ‖c'‖ ^ 2) (α := inner ℝ v c') (β := inner ℝ v c'') (H := H) (ε := ε)
      hr hrk hH fun τ ↦ ?_
    let D : ℝ := 1 + τ ^ 2
    have hD_pos : 0 < D := by positivity
    have hD_ne : D ≠ 0 := hD_pos.ne'
    let y : E := (2 * r * τ / D) • v
    let xn : ℝ := k + r * (1 - τ ^ 2) / D
    have hsphere : ‖y‖ ^ 2 + (xn - k) ^ 2 = r ^ 2 := by
      have hy_norm : ‖y‖ ^ 2 = (2 * r * τ / D) ^ 2 := by
        rw [show ‖y‖ = |2 * r * τ / D| by
          rw [norm_smul, hv, mul_one, Real.norm_eq_abs], sq_abs]
      rw [hy_norm]
      have hxn : xn - k = r * (1 - τ ^ 2) / D := by ring
      rw [hxn]
      dsimp only [D]
      field_simp [hD_ne]
      ring
    have hu : inner ℝ y c' = (2 * r * τ / D) * inner ℝ v c' := by
      simp [y, real_inner_smul_left]
    have hw : inner ℝ y c'' = (2 * r * τ / D) * inner ℝ v c'' := by
      simp [y, real_inner_smul_left]
    have h := hpoly y xn hsphere
    dsimp only at h ⊢
    simpa only [hu, hw, D, xn] using h
  by_cases hc' : c' = 0
  · let v : E := stdOrthonormalBasis ℝ E ⟨0, by omega⟩
    have hv : ‖v‖ = 1 := (stdOrthonormalBasis ℝ E).orthonormal.1 ⟨0, by omega⟩
    exact ⟨(halong v hv).1, hc'⟩
  · let v : E := ‖c'‖⁻¹ • c'
    have hnorm_pos : 0 < ‖c'‖ := norm_pos_iff.mpr hc'
    have hv : ‖v‖ = 1 := by
      simp [v, norm_smul, inv_mul_cancel₀ hnorm_pos.ne']
    have hres := halong v hv
    have hinner : inner ℝ v c' = ‖c'‖ := by
      simp only [v, real_inner_smul_left, real_inner_self_eq_norm_sq]
      field_simp [hnorm_pos.ne']
    rw [hinner] at hres
    exact ⟨hres.1, norm_eq_zero.mp hres.2⟩

end PolynomialExtraction

/-! ### 2. Derivative of the Hyperbolic Center Height and Global Constancy -/

section CenterConstancy

/-- **Derivative of the hyperbolic center height** `K(t) = √(k(t)² - r(t)²)`.
If `k` and `r` have derivatives `k'` and `r'` at `t` with `0 ≤ r t < k t`, then
`t ↦ √(k t ^ 2 - r t ^ 2)` has derivative `(k t * k' - r t * r') / √(k t ^ 2 - r t ^ 2)` at `t`. -/
theorem hasDerivAt_hyperbolicCenterHeight {k r : ℝ → ℝ} {k' r' t : ℝ}
    (hk : HasDerivAt k k' t) (hr : HasDerivAt r r' t)
    (hr0 : 0 ≤ r t) (hrk : r t < k t) :
    HasDerivAt (fun s ↦ Real.sqrt (k s ^ 2 - r s ^ 2))
      ((k t * k' - r t * r') / Real.sqrt (k t ^ 2 - r t ^ 2)) t := by
  have hsub_pos : 0 < k t ^ 2 - r t ^ 2 := by nlinarith
  have hsqrt_pos : 0 < Real.sqrt (k t ^ 2 - r t ^ 2) := sqrt_sq_sub_sq_pos hr0 hrk
  have hsq : HasDerivAt (fun s ↦ k s ^ 2 - r s ^ 2)
      (2 * k t * k' - 2 * r t * r') t := by
    have hk2 : HasDerivAt (fun s ↦ k s ^ 2) (2 * k t * k') t := by
      have h1 := HasDerivAt.fun_pow' hk 2
      have h2 : ∑ i ∈ Finset.range 2, k t ^ ((2 : ℕ).pred - i) * k' * k t ^ i =
          2 * k t * k' := by
        simp [Finset.sum_range_succ]
        ring
      rwa [h2] at h1
    have hr2 : HasDerivAt (fun s ↦ r s ^ 2) (2 * r t * r') t := by
      have h1 := HasDerivAt.fun_pow' hr 2
      have h2 : ∑ i ∈ Finset.range 2, r t ^ ((2 : ℕ).pred - i) * r' * r t ^ i =
          2 * r t * r' := by
        simp [Finset.sum_range_succ]
        ring
      rwa [h2] at h1
    exact hk2.sub hr2
  have hcomp : HasDerivAt (fun s ↦ Real.sqrt (k s ^ 2 - r s ^ 2))
      ((1 / (2 * Real.sqrt (k t ^ 2 - r t ^ 2))) * (2 * k t * k' - 2 * r t * r')) t :=
    (Real.hasDerivAt_sqrt hsub_pos.ne').comp t hsq
  have heq : (1 / (2 * Real.sqrt (k t ^ 2 - r t ^ 2))) * (2 * k t * k' - 2 * r t * r') =
      (k t * k' - r t * r') / Real.sqrt (k t ^ 2 - r t ^ 2) := by
    field_simp [hsqrt_pos.ne']
  rwa [heq] at hcomp

/-- The derivative of `K(t) = √(k(t)² - r(t)²)` vanishes iff `r(t) * r' - k(t) * k' = 0`. -/
theorem deriv_hyperbolicCenterHeight_eq_zero_iff {k r : ℝ → ℝ} {k' r' t : ℝ}
    (hk : HasDerivAt k k' t) (hr : HasDerivAt r r' t)
    (hr0 : 0 ≤ r t) (hrk : r t < k t) :
    deriv (fun s ↦ Real.sqrt (k s ^ 2 - r s ^ 2)) t = 0 ↔ r t * r' - k t * k' = 0 := by
  have hsqrt_pos : 0 < Real.sqrt (k t ^ 2 - r t ^ 2) := sqrt_sq_sub_sq_pos hr0 hrk
  rw [(hasDerivAt_hyperbolicCenterHeight hk hr hr0 hrk).deriv, div_eq_zero_iff]
  constructor
  · rintro (h | h)
    · linarith
    · exact (hsqrt_pos.ne' h).elim
  · intro h
    left
    linarith

/-- On an open interval `Ioo a b`, if `c, k, r` are smooth with `0 < r t < k t`, `deriv c t = 0`,
and `r t * deriv r t - k t * deriv k t = 0` for all `t ∈ Ioo a b`, then both `c` and the
hyperbolic center height `t ↦ √(k t ^ 2 - r t ^ 2)` are constant on `Ioo a b`. -/
private theorem eq_const_sphereCenter_on_Ioo
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {c : ℝ → E} {k r : ℝ → ℝ} {a b : ℝ}
    (hc : ContDiffOn ℝ ∞ c (Ioo a b))
    (hk : ContDiffOn ℝ ∞ k (Ioo a b))
    (hr : ContDiffOn ℝ ∞ r (Ioo a b))
    (hkr : ∀ t ∈ Ioo a b, 0 < r t ∧ r t < k t)
    (hconst : ∀ t ∈ Ioo a b, deriv c t = 0 ∧ r t * deriv r t - k t * deriv k t = 0)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Ioo a b) (ht₂ : t₂ ∈ Ioo a b) :
    c t₁ = c t₂ ∧ Real.sqrt (k t₁ ^ 2 - r t₁ ^ 2) = Real.sqrt (k t₂ ^ 2 - r t₂ ^ 2) := by
  have hc_diff : DifferentiableOn ℝ c (Ioo a b) := hc.differentiableOn (by simp)
  have hk_diff : DifferentiableOn ℝ k (Ioo a b) := hk.differentiableOn (by simp)
  have hr_diff : DifferentiableOn ℝ r (Ioo a b) := hr.differentiableOn (by simp)
  have hc_eq : c t₁ = c t₂ :=
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo hc_diff
      (fun t ht ↦ (hconst t ht).1) ht₁ ht₂
  let K : ℝ → ℝ := fun s ↦ Real.sqrt (k s ^ 2 - r s ^ 2)
  have hK_hasDeriv : ∀ t ∈ Ioo a b, HasDerivAt K 0 t := by
    intro t ht
    have hkt : HasDerivAt k (deriv k t) t :=
      (hk_diff.differentiableAt (isOpen_Ioo.mem_nhds ht)).hasDerivAt
    have hrt : HasDerivAt r (deriv r t) t :=
      (hr_diff.differentiableAt (isOpen_Ioo.mem_nhds ht)).hasDerivAt
    have hd := hasDerivAt_hyperbolicCenterHeight hkt hrt (hkr t ht).1.le (hkr t ht).2
    have hzero : (k t * deriv k t - r t * deriv r t) / Real.sqrt (k t ^ 2 - r t ^ 2) = 0 := by
      have h0 := (hconst t ht).2
      have : k t * deriv k t - r t * deriv r t = 0 := by linarith
      rw [this, zero_div]
    rwa [hzero] at hd
  have hK_diff : DifferentiableOn ℝ K (Ioo a b) :=
    fun t ht ↦ (hK_hasDeriv t ht).differentiableAt.differentiableWithinAt
  have hK_deriv : (Ioo a b).EqOn (deriv K) 0 :=
    fun t ht ↦ (hK_hasDeriv t ht).deriv
  have hK_eq : K t₁ = K t₂ :=
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo hK_diff hK_deriv ht₁ ht₂
  exact ⟨hc_eq, hK_eq⟩

/-- **Local-to-global constancy of hyperbolic sphere centers along a preconnected foliation.**
Let `φ : M → UpperHalfSpace E × ℝ` be a horizontally sphere-foliated hypersurface on a preconnected
nonempty smooth manifold `M`. Suppose that for every point `p₀ : M` and every smooth local sphere
parametrization `(J, c, k, r)` on an open neighborhood `J` of `(φ p₀).2` with `0 < r t < k t` and
`horizontalSlice φ t = euclideanUpperSphere (c t) (k t) (r t)` on `J`, the first derivatives satisfy
`deriv c (φ p₀).2 = 0` and `r (φ p₀).2 * deriv r (φ p₀).2 - k (φ p₀).2 * deriv k (φ p₀).2 = 0`.
Then all horizontal slices share a common hyperbolic center, so `IsRotationallySymmetric φ`. -/
theorem isRotationallySymmetric_of_local_const_center
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {E_M : Type*} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M]
    {H_M : Type*} [TopologicalSpace H_M] {I_M : ModelWithCorners ℝ E_M H_M} [I_M.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H_M M] [IsManifold I_M ∞ M]
    [PreconnectedSpace M] [Nonempty M]
    {φ : M → UpperHalfSpace E × ℝ} (hfol : IsHorizontallySphereFoliated I_M φ)
    (hlocal : ∀ (p₀ : M) (J : Set ℝ) (c : ℝ → E) (k r : ℝ → ℝ),
      IsOpen J → (φ p₀).2 ∈ J →
      ContDiffOn ℝ ∞ c J → ContDiffOn ℝ ∞ k J → ContDiffOn ℝ ∞ r J →
      (∀ t ∈ J, 0 < r t ∧ r t < k t) →
      (∀ t ∈ J, horizontalSlice φ t = euclideanUpperSphere (c t) (k t) (r t)) →
      deriv c (φ p₀).2 = 0 ∧
        r (φ p₀).2 * deriv r (φ p₀).2 - k (φ p₀).2 * deriv k (φ p₀).2 = 0) :
    IsRotationallySymmetric φ := by
  classical
  have hslice_pt : ∀ p : M, ∃ (cH : UpperHalfSpace E) (R : ℝ),
      0 < R ∧ horizontalSlice φ (φ p).2 = hyperbolicSphere cH R := fun p ↦
    hfol.slice_is_sphere (φ p).2 ⟨(φ p).1, mem_horizontalSlice_iff.mpr ⟨p, rfl⟩⟩
  choose centerOfPt radiusOfPt hradius_pos hslice_eq using hslice_pt
  have hloc_const : IsLocallyConstant centerOfPt := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro p₀
    obtain ⟨J, c, k, r, hJ_open, ht₀_J, hc, hk, hr, hkr, hJ_slice⟩ :=
      exists_contDiffOn_sphere_params_of_foliated hfol p₀
    obtain ⟨δ, hδ_pos, hball_sub⟩ := Metric.isOpen_iff.mp hJ_open (φ p₀).2 ht₀_J
    set t₀ := (φ p₀).2
    let I : Set ℝ := Ioo (t₀ - δ) (t₀ + δ)
    have hI_sub : I ⊆ J := by
      intro t ht
      apply hball_sub
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have ht₀_I : t₀ ∈ I := ⟨by linarith, by linarith⟩
    have hderiv_I : ∀ t ∈ I, deriv c t = 0 ∧ r t * deriv r t - k t * deriv k t = 0 := by
      intro t ht
      have htJ : t ∈ J := hI_sub ht
      have hr_pos : 0 < r t := (hkr t htJ).1
      have hrk : r t < k t := (hkr t htJ).2
      have hnorth_pos : 0 < k t + r t := by linarith
      let north : UpperHalfSpace E :=
        UpperHalfSpace.mk (WithLp.toLp 2 (c t, k t + r t)) (by simpa using hnorth_pos)
      have hnorth_mem : north ∈ euclideanUpperSphere (c t) (k t) (r t) := by
        rw [mem_euclideanUpperSphere_iff, UpperHalfSpace.coe_mk, UpperHalfSpace.height_mk]
        simp
      rw [← hJ_slice t htJ, mem_horizontalSlice_iff] at hnorth_mem
      obtain ⟨pt, hpt⟩ := hnorth_mem
      have hpt_snd : (φ pt).2 = t := by simp [hpt]
      have hloc := hlocal pt J c k r hJ_open (hpt_snd ▸ htJ) hc hk hr hkr hJ_slice
      simpa only [hpt_snd] using hloc
    have hconst_I : ∀ t ∈ I, c t = c t₀ ∧
        Real.sqrt (k t ^ 2 - r t ^ 2) = Real.sqrt (k t₀ ^ 2 - r t₀ ^ 2) := fun t ht ↦
      eq_const_sphereCenter_on_Ioo (hc.mono hI_sub) (hk.mono hI_sub) (hr.mono hI_sub)
        (fun s hs ↦ hkr s (hI_sub hs)) hderiv_I ht ht₀_I
    have hcenter_eq : ∀ q : M, (φ q).2 ∈ I → centerOfPt q =
        UpperHalfSpace.mk (WithLp.toLp 2 (c t₀, Real.sqrt (k t₀ ^ 2 - r t₀ ^ 2)))
          (by simpa using sqrt_sq_sub_sq_pos (hkr t₀ ht₀_J).1.le (hkr t₀ ht₀_J).2) := by
      intro q hqI
      have hqJ : (φ q).2 ∈ J := hI_sub hqI
      have hq_kr := hkr (φ q).2 hqJ
      have hq_sphere : hyperbolicSphere (centerOfPt q) (radiusOfPt q) =
          hyperbolicSphere
            (UpperHalfSpace.mk
              (WithLp.toLp 2 (c (φ q).2, Real.sqrt (k (φ q).2 ^ 2 - r (φ q).2 ^ 2)))
              (by simpa using sqrt_sq_sub_sq_pos hq_kr.1.le hq_kr.2))
            ((1 / 2 : ℝ) * Real.log ((k (φ q).2 + r (φ q).2) / (k (φ q).2 - r (φ q).2))) := by
        rw [← hslice_eq q, hJ_slice (φ q).2 hqJ]
        exact euclideanUpperSphere_eq_hyperbolicSphere (c (φ q).2) hq_kr.1.le hq_kr.2
      have hR_pos :
          0 < (1 / 2 : ℝ) * Real.log ((k (φ q).2 + r (φ q).2) / (k (φ q).2 - r (φ q).2)) :=
        (half_log_add_div_sub_pos_iff hq_kr.1.le hq_kr.2).mpr hq_kr.1
      have hcq := ((hyperbolicSphere_eq_iff (hradius_pos q) hR_pos).mp hq_sphere).1
      rw [hcq]
      have hct := hconst_I (φ q).2 hqI
      apply UpperHalfSpace.ext
      rw [UpperHalfSpace.coe_mk, UpperHalfSpace.coe_mk, hct.1, hct.2]
    have hcont : Continuous (Prod.snd ∘ φ) :=
      continuous_snd.comp hfol.isImmersion.contMDiff.continuous
    have hU_nhds : (Prod.snd ∘ φ) ⁻¹' I ∈ 𝓝 p₀ :=
      (isOpen_Ioo.preimage hcont).mem_nhds ht₀_I
    filter_upwards [hU_nhds] with q hq
    rw [hcenter_eq q hq, hcenter_eq p₀ ht₀_I]
  obtain ⟨p_base⟩ := ‹Nonempty M›
  have hglobal : ∀ p : M, centerOfPt p = centerOfPt p_base := fun p ↦
    IsLocallyConstant.iff_is_const.mp hloc_const p p_base
  refine isRotationallySymmetric_of_const_hyperbolicCenter (centerOfPt p_base) fun t ht ↦ ?_
  obtain ⟨x, hx⟩ := ht
  obtain ⟨p, hp⟩ := mem_horizontalSlice_iff.mp hx
  have ht_eq : t = (φ p).2 := by simp [hp]
  refine ⟨radiusOfPt p, hradius_pos p, ?_⟩
  rw [ht_eq, hslice_eq p, hglobal p]

end CenterConstancy

end

end Papers.arxiv_1002_3897
