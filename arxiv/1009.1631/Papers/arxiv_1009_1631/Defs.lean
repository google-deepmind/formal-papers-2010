module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manwah Lilian Wong, "Point mass insertion
   on the real line and non-exponential perturbation of the recursion coefficients",
   arXiv:1009.1631, https://arxiv.org/abs/1009.1631. Original paper copyright (c) 2010 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.UnitCircle
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import Mathlib.Topology.Algebra.Polynomial

/-!
# Definitions and Preliminaries for Point Mass Insertion and OPUC/OPRL Recursion Coefficients

This module formalizes the foundational carriers and recursion relations from Section 1 and
Section 4 of Manwah Lilian Wong, *Point mass insertion on the real line and non-exponential
perturbation of the recursion coefficients* (`arXiv:1009.1631v1`):

* Simon/Wong Verblunsky coefficient convention `α_n(dμ) = -conj(Φ_{n+1}(0, dμ))`
  (`simonVerblunsky`) and shifted convention `α_{m-1}(dμ)` with `α_{-1}(dμ) = -1`
  (`simonVerblunskyShift`), connecting to `Polynomial.verblunskyAlpha` from
  `PaperLib.Analysis.OrthogonalPolynomials.UnitCircle`.
* Normalized orthogonal polynomials on the unit circle `φ_n(z, dμ)` (`opucNormPoly`) and reversed
  normalized polynomials `φ_n^*(z, dμ)` (`opucNormPolyStar`), together with the normalized Szegő
  recursion relation (Equation (1.4), `\label{normrec1}`).
* Product evaluation formula at `z = 1` for real Verblunsky coefficients (Equation (4.10)) and
  for two-periodic alternating Verblunsky coefficients `0, τ_0, 0, τ_1, ...` (Equation (4.11),
  `\label{vpformula}`).
* Real-line Borel measure polynomial inner product `⟨f, g⟩_{dγ}` (`realPolyInner`), monic
  orthogonal polynomial family specification (`IsMonicOPRL`), orthonormal polynomials `p_n(x, dγ)`
  (`oprlNormPoly`), Jacobi three-term recursion coefficients `a_n(dγ) > 0` (`oprlRecA`) and
  `b_n(dγ) ∈ ℝ` (`oprlRecB`), and the three-term recurrence relation (Equation (1.5)).
* Point mass perturbations on `Circle` (Equation (2.7), `\label{dnudef}`) and on `ℝ`
  (Equation (1.6), `\label{addx0}`), and linear scaling of measures on `ℝ` (Equations (4.1)–(4.3),
  `\label{scaling}`).
-/

public section
noncomputable section

namespace Papers.arxiv_1009_1631

open Finset Filter MeasureTheory Polynomial
open scoped ComplexConjugate Topology

/-! ### Section 1.1: Unit Circle OPUC Conventions and Normalized Szegő Recursion -/

/-- The `n`-th Verblunsky coefficient `α_n(dμ) = -conj(Φ_{n+1}(0, dμ))` in the convention of
Simon and Wong (Equation (1.3), `\label{eq01}`, and Section 2.2, line 165). -/
def simonVerblunsky (μ : Measure Circle) (n : ℕ) : ℂ :=
  -starRingEnd ℂ (Polynomial.verblunskyAlpha μ (n + 1))

theorem simonVerblunsky_def (μ : Measure Circle) (n : ℕ) :
    simonVerblunsky μ n = -starRingEnd ℂ (Polynomial.verblunskyAlpha μ (n + 1)) := by rfl

/-- The shifted Verblunsky coefficient `α_{m-1}(dμ) = -conj(Φ_m(0, dμ))` for `m : ℕ`, encoding
both `α_{-1}(dμ) = -1` at `m = 0` and `α_n(dμ)` at `m = n + 1` (Theorem 2.1, line 144). -/
def simonVerblunskyShift (μ : Measure Circle) (m : ℕ) : ℂ :=
  -starRingEnd ℂ (Polynomial.verblunskyAlpha μ m)

theorem simonVerblunskyShift_def (μ : Measure Circle) (m : ℕ) :
    simonVerblunskyShift μ m = -starRingEnd ℂ (Polynomial.verblunskyAlpha μ m) := by rfl

@[simp]
theorem simonVerblunskyShift_zero (μ : Measure Circle) :
    simonVerblunskyShift μ 0 = -1 := by
  simp [simonVerblunskyShift_def]

@[simp]
theorem simonVerblunskyShift_succ (μ : Measure Circle) (n : ℕ) :
    simonVerblunskyShift μ (n + 1) = simonVerblunsky μ n := by rfl

@[simp]
theorem star_simonVerblunsky (μ : Measure Circle) (n : ℕ) :
    starRingEnd ℂ (simonVerblunsky μ n) = -Polynomial.verblunskyAlpha μ (n + 1) := by
  simp [simonVerblunsky_def]

@[simp]
theorem eval_zero_opucPhi_succ_eq_neg_star_simonVerblunsky (μ : Measure Circle) (n : ℕ) :
    (Polynomial.opucPhi μ (n + 1)).eval 0 = -starRingEnd ℂ (simonVerblunsky μ n) := by
  simp [simonVerblunsky_def]

@[simp]
theorem norm_simonVerblunsky (μ : Measure Circle) (n : ℕ) :
    ‖simonVerblunsky μ n‖ = ‖Polynomial.verblunskyAlpha μ (n + 1)‖ := by
  simp [simonVerblunsky_def]

theorem norm_simonVerblunsky_lt_one {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) (n : ℕ) :
    ‖simonVerblunsky μ n‖ < 1 := by
  rw [norm_simonVerblunsky]
  exact Polynomial.norm_verblunskyAlpha_lt_one hsupp n

theorem one_sub_norm_simonVerblunsky_sq_eq_opucRho (μ : Measure Circle) (n : ℕ) :
    1 - ‖simonVerblunsky μ n‖ ^ 2 = Polynomial.opucRho μ (n + 1) := by
  rw [norm_simonVerblunsky, Polynomial.opucRho_def]

theorem one_sub_norm_simonVerblunsky_sq_pos {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) (n : ℕ) :
    0 < 1 - ‖simonVerblunsky μ n‖ ^ 2 := by
  rw [one_sub_norm_simonVerblunsky_sq_eq_opucRho]
  exact Polynomial.opucRho_succ_pos hsupp n

/-- Forward Szegő recursion for monic orthogonal polynomials in Simon/Wong notation
(Equation (1.3), `\label{eq01}`):
`Φ_{n+1}(z) = z Φ_n(z) - conj(α_n) Φ_n^*(z)`. -/
theorem opucPhi_succ_eq_sub_star_simonVerblunsky {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) (n : ℕ) :
    Polynomial.opucPhi μ (n + 1) =
      X * Polynomial.opucPhi μ n -
        C (starRingEnd ℂ (simonVerblunsky μ n)) * Polynomial.opucPhiStar μ n := by
  rw [Polynomial.opucPhi_succ_eq hsupp n, star_simonVerblunsky, map_neg, neg_mul, sub_neg_eq_add]

/-- Dual Szegő recursion for reversed monic orthogonal polynomials in Simon/Wong notation:
`Φ_{n+1}^*(z) = Φ_n^*(z) - α_n z Φ_n(z)`. -/
theorem opucPhiStar_succ_eq_sub_simonVerblunsky {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) (n : ℕ) :
    Polynomial.opucPhiStar μ (n + 1) =
      Polynomial.opucPhiStar μ n -
        C (simonVerblunsky μ n) * X * Polynomial.opucPhi μ n := by
  rw [Polynomial.opucPhiStar_succ_eq hsupp n, simonVerblunsky_def, map_neg, neg_mul, neg_mul,
    sub_neg_eq_add]

/-- The `L²(Circle, dμ)` norm `‖Φ_n‖_{dμ}` of the `n`-th monic orthogonal polynomial
(Equation (1.2), `\label{norm}`). -/
def opucNorm (μ : Measure Circle) (n : ℕ) : ℝ :=
  Real.sqrt (Polynomial.opucNormSq μ n)

theorem opucNorm_def (μ : Measure Circle) (n : ℕ) :
    opucNorm μ n = Real.sqrt (Polynomial.opucNormSq μ n) := by rfl

theorem opucNorm_nonneg (μ : Measure Circle) (n : ℕ) : 0 ≤ opucNorm μ n :=
  Real.sqrt_nonneg _

@[simp]
theorem opucNorm_sq (μ : Measure Circle) (n : ℕ) :
    opucNorm μ n ^ 2 = Polynomial.opucNormSq μ n :=
  Real.sq_sqrt (Polynomial.opucNormSq_nonneg μ n)

@[simp]
theorem opucNorm_zero_of_isProbabilityMeasure (μ : Measure Circle) [IsProbabilityMeasure μ] :
    opucNorm μ 0 = 1 := by
  simp [opucNorm_def, Polynomial.opucNormSq_zero]

theorem opucNorm_pos {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) (n : ℕ) :
    0 < opucNorm μ n :=
  Real.sqrt_pos.mpr (Polynomial.opucNormSq_pos hsupp n)

theorem opucNorm_ne_zero {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) (n : ℕ) :
    opucNorm μ n ≠ 0 :=
  (opucNorm_pos hsupp n).ne'

theorem opucNorm_succ {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) (n : ℕ) :
    opucNorm μ (n + 1) = Real.sqrt (1 - ‖simonVerblunsky μ n‖ ^ 2) * opucNorm μ n := by
  have hpos : 0 ≤ 1 - ‖Polynomial.verblunskyAlpha μ (n + 1)‖ ^ 2 := by
    rw [← norm_simonVerblunsky]
    exact (one_sub_norm_simonVerblunsky_sq_pos hsupp n).le
  rw [opucNorm_def, opucNorm_def, Polynomial.opucNormSq_succ hsupp n, norm_simonVerblunsky,
    Real.sqrt_mul hpos]

/-- The `n`-th normalized orthogonal polynomial `φ_n(z, dμ) = ‖Φ_n‖_{dμ}⁻¹ Φ_n(z, dμ)` on the
unit circle (Section 1, line 80). -/
def opucNormPoly (μ : Measure Circle) (n : ℕ) : ℂ[X] :=
  C ((opucNorm μ n : ℂ)⁻¹) * Polynomial.opucPhi μ n

theorem opucNormPoly_def (μ : Measure Circle) (n : ℕ) :
    opucNormPoly μ n = C ((opucNorm μ n : ℂ)⁻¹) * Polynomial.opucPhi μ n := by rfl

@[simp]
theorem eval_opucNormPoly (μ : Measure Circle) (n : ℕ) (z : ℂ) :
    (opucNormPoly μ n).eval z = (opucNorm μ n : ℂ)⁻¹ * (Polynomial.opucPhi μ n).eval z := by
  simp [opucNormPoly_def]

@[simp]
theorem opucNormPoly_zero_of_isProbabilityMeasure (μ : Measure Circle) [IsProbabilityMeasure μ] :
    opucNormPoly μ 0 = 1 := by
  simp [opucNormPoly_def]

/-- The `n`-th reversed normalized orthogonal polynomial `φ_n^*(z, dμ) = ‖Φ_n‖_{dμ}⁻¹ Φ_n^*(z, dμ)`
on the unit circle (Section 1, lines 82–89). -/
def opucNormPolyStar (μ : Measure Circle) (n : ℕ) : ℂ[X] :=
  C ((opucNorm μ n : ℂ)⁻¹) * Polynomial.opucPhiStar μ n

theorem opucNormPolyStar_def (μ : Measure Circle) (n : ℕ) :
    opucNormPolyStar μ n = C ((opucNorm μ n : ℂ)⁻¹) * Polynomial.opucPhiStar μ n := by rfl

@[simp]
theorem eval_opucNormPolyStar (μ : Measure Circle) (n : ℕ) (z : ℂ) :
    (opucNormPolyStar μ n).eval z =
      (opucNorm μ n : ℂ)⁻¹ * (Polynomial.opucPhiStar μ n).eval z := by
  simp [opucNormPolyStar_def]

theorem opucNormPolyStar_eq_circleStar (μ : Measure Circle) (n : ℕ) :
    opucNormPolyStar μ n = Polynomial.circleStar n (opucNormPoly μ n) := by
  rw [opucNormPoly_def, Polynomial.circleStar_C_mul, ← Polynomial.opucPhiStar_def,
    opucNormPolyStar_def, map_inv₀ (starRingEnd ℂ), Complex.conj_ofReal]

theorem eval_zero_opucNormPolyStar (μ : Measure Circle) (n : ℕ) :
    (opucNormPolyStar μ n).eval 0 = (opucNorm μ n : ℂ)⁻¹ := by
  rw [eval_opucNormPolyStar, Polynomial.eval_zero_opucPhiStar, mul_one]

/-- Orthonormality of `opucNormPoly μ` with respect to `MeasureTheory.circlePolyInner μ`. -/
theorem circlePolyInner_opucNormPoly {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) (m n : ℕ) :
    MeasureTheory.circlePolyInner μ (opucNormPoly μ m) (opucNormPoly μ n) =
      if m = n then 1 else 0 := by
  rw [opucNormPoly_def, opucNormPoly_def, MeasureTheory.circlePolyInner_C_mul_left,
    MeasureTheory.circlePolyInner_C_mul_right, map_inv₀, Complex.conj_ofReal]
  split_ifs with hmn
  · subst hmn
    rw [← Polynomial.coe_opucNormSq, ← opucNorm_sq]
    have hne : (opucNorm μ m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (opucNorm_ne_zero hsupp m)
    push_cast
    field_simp [hne]
  · rcases lt_or_gt_of_ne hmn with hlt | hgt
    · have h0 : MeasureTheory.circlePolyInner μ
          (Polynomial.opucPhi μ n) (Polynomial.opucPhi μ m) = 0 :=
        Polynomial.opucPhi_orthog_of_degree_lt hsupp n
          (by rw [Polynomial.degree_opucPhi]; exact WithBot.coe_lt_coe.mpr hlt)
      have h0' : MeasureTheory.circlePolyInner μ
          (Polynomial.opucPhi μ m) (Polynomial.opucPhi μ n) = 0 := by
        rw [← MeasureTheory.circlePolyInner_conj_symm, h0, map_zero]
      simp [h0']
    · have h0 : MeasureTheory.circlePolyInner μ
          (Polynomial.opucPhi μ m) (Polynomial.opucPhi μ n) = 0 :=
        Polynomial.opucPhi_orthog_of_degree_lt hsupp m
          (by rw [Polynomial.degree_opucPhi]; exact WithBot.coe_lt_coe.mpr hgt)
      simp [h0]

/-- The Szegő recursion relation for the normalized orthogonal polynomials on the unit circle
(Equation (1.4), `\label{normrec1}`):
`φ_{n+1}(z) = (1 - |α_n|²)^{-1/2} (z φ_n(z) - conj(α_n) φ_n^*(z))`. -/
theorem opucNormPoly_succ_eq {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) (n : ℕ) :
    opucNormPoly μ (n + 1) =
      C ((Real.sqrt (1 - ‖simonVerblunsky μ n‖ ^ 2) : ℂ)⁻¹) *
        (X * opucNormPoly μ n -
          C (starRingEnd ℂ (simonVerblunsky μ n)) * opucNormPolyStar μ n) := by
  rw [opucNormPoly_def, opucNorm_succ hsupp n, opucPhi_succ_eq_sub_star_simonVerblunsky hsupp n,
    opucNormPoly_def, opucNormPolyStar_def]
  push_cast
  rw [mul_inv, map_mul]
  ring

/-- Dual Szegő recursion relation for the reversed normalized orthogonal polynomials:
`φ_{n+1}^*(z) = (1 - |α_n|²)^{-1/2} (φ_n^*(z) - α_n z φ_n(z))`. -/
theorem opucNormPolyStar_succ_eq {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) (n : ℕ) :
    opucNormPolyStar μ (n + 1) =
      C ((Real.sqrt (1 - ‖simonVerblunsky μ n‖ ^ 2) : ℂ)⁻¹) *
        (opucNormPolyStar μ n -
          C (simonVerblunsky μ n) * X * opucNormPoly μ n) := by
  rw [opucNormPolyStar_def, opucNorm_succ hsupp n,
    opucPhiStar_succ_eq_sub_simonVerblunsky hsupp n,
    opucNormPoly_def, opucNormPolyStar_def]
  push_cast
  rw [mul_inv, map_mul]
  ring

/-! ### Section 1.2: Real Verblunsky Product Formula at `z = 1` (Equations (4.10)–(4.11)) -/

/-- When the Verblunsky coefficients `α_j` are real (`α_j = αReal j`), evaluating `φ_n(1)` and
`φ_n^*(1)` by induction on the normalized Szegő recursion (1.4) yields the product formula
(Equation (4.10), lines 338–342):
`φ_n^*(1) = φ_n(1) = ∏_{j=0}^{n-1} √((1 - α_j) / (1 + α_j))`. -/
theorem eval_one_opucNormPoly_of_real {μ : Measure Circle} [IsProbabilityMeasure μ]
    (hsupp : μ.support.Infinite) {αReal : ℕ → ℝ}
    (hα : ∀ j, simonVerblunsky μ j = (αReal j : ℂ)) (n : ℕ) :
    (opucNormPoly μ n).eval 1 =
      ((∏ j ∈ range n, Real.sqrt ((1 - αReal j) / (1 + αReal j)) : ℝ) : ℂ) ∧
    (opucNormPolyStar μ n).eval 1 =
      ((∏ j ∈ range n, Real.sqrt ((1 - αReal j) / (1 + αReal j)) : ℝ) : ℂ) := by
  induction n with
  | zero =>
    simp [opucNormPoly_def]
  | succ n ih =>
    rcases ih with ⟨ih1, ih2⟩
    have hlt : |αReal n| < 1 := by
      have h1 := norm_simonVerblunsky_lt_one hsupp n
      rwa [hα n, Complex.norm_real, Real.norm_eq_abs] at h1
    have hsub_pos : 0 < 1 - αReal n := by linarith [(abs_lt.mp hlt).2]
    have hadd_pos : 0 < 1 + αReal n := by linarith [(abs_lt.mp hlt).1]
    have hstep : (Real.sqrt (1 - ‖simonVerblunsky μ n‖ ^ 2))⁻¹ * (1 - αReal n) =
        Real.sqrt ((1 - αReal n) / (1 + αReal n)) := by
      rw [hα n, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      have hfactor : 1 - αReal n ^ 2 = (1 - αReal n) * (1 + αReal n) := by ring
      rw [hfactor, Real.sqrt_mul hsub_pos.le, Real.sqrt_div hsub_pos.le]
      have hne : Real.sqrt (1 - αReal n) ≠ 0 := (Real.sqrt_pos.mpr hsub_pos).ne'
      rw [mul_inv, div_eq_mul_inv]
      calc
        (Real.sqrt (1 - αReal n))⁻¹ * (Real.sqrt (1 + αReal n))⁻¹ * (1 - αReal n)
          = (Real.sqrt (1 - αReal n))⁻¹ * (Real.sqrt (1 + αReal n))⁻¹ *
              (Real.sqrt (1 - αReal n) * Real.sqrt (1 - αReal n)) := by
            congr 1
            exact (Real.mul_self_sqrt hsub_pos.le).symm
        _ = (Real.sqrt (1 - αReal n) * (Real.sqrt (1 - αReal n))⁻¹) *
              (Real.sqrt (1 - αReal n) * (Real.sqrt (1 + αReal n))⁻¹) := by ring
        _ = Real.sqrt (1 - αReal n) * (Real.sqrt (1 + αReal n))⁻¹ := by
          rw [mul_inv_cancel₀ hne, one_mul]
    have heval1 : (opucNormPoly μ (n + 1)).eval 1 =
        ((∏ j ∈ range (n + 1), Real.sqrt ((1 - αReal j) / (1 + αReal j)) : ℝ) : ℂ) := by
      rw [opucNormPoly_succ_eq hsupp n]
      simp only [eval_mul, eval_C, eval_sub, eval_X, one_mul, ih1, ih2, prod_range_succ]
      rw [hα n, Complex.conj_ofReal]
      have hstep' : (Real.sqrt (1 - ‖(αReal n : ℂ)‖ ^ 2))⁻¹ * (1 - αReal n) =
          Real.sqrt ((1 - αReal n) / (1 + αReal n)) := by
        rwa [← hα n]
      rw [← hstep']
      push_cast
      ring
    have heval2 : (opucNormPolyStar μ (n + 1)).eval 1 =
        ((∏ j ∈ range (n + 1), Real.sqrt ((1 - αReal j) / (1 + αReal j)) : ℝ) : ℂ) := by
      rw [opucNormPolyStar_succ_eq hsupp n]
      simp only [eval_mul, eval_C, eval_sub, eval_X, mul_one, ih1, ih2, prod_range_succ]
      rw [hα n]
      have hstep' : (Real.sqrt (1 - ‖(αReal n : ℂ)‖ ^ 2))⁻¹ * (1 - αReal n) =
          Real.sqrt ((1 - αReal n) / (1 + αReal n)) := by
        rwa [← hα n]
      rw [← hstep']
      push_cast
      ring
    exact ⟨heval1, heval2⟩

/-- For two-periodic alternating real Verblunsky coefficients `0, τ_0, 0, τ_1, ...`
(`α_{2j} = 0`, `α_{2j+1} = τ_j`, Equation (4.7), `\label{eqn2}`), evaluating `φ_n(1)` and
`φ_n^*(1)` at `n = 2m` or `n = 2m + 1` yields the product formula (Equation (4.11),
`\label{vpformula}`):
`φ_{2m}^*(1) = φ_{2m}(1) = φ_{2m+1}^*(1) = φ_{2m+1}(1) = ∏_{j=0}^{m-1} √((1 - τ_j)/(1 + τ_j))`. -/
theorem eval_one_opucNormPoly_twoPeriodic {μ : Measure Circle} [IsProbabilityMeasure μ]
    (hsupp : μ.support.Infinite) {τ : ℕ → ℝ}
    (h_even : ∀ j, simonVerblunsky μ (2 * j) = 0)
    (h_odd : ∀ j, simonVerblunsky μ (2 * j + 1) = (τ j : ℂ)) (m : ℕ) :
    (opucNormPoly μ (2 * m)).eval 1 =
      ((∏ j ∈ range m, Real.sqrt ((1 - τ j) / (1 + τ j)) : ℝ) : ℂ) ∧
    (opucNormPolyStar μ (2 * m)).eval 1 =
      ((∏ j ∈ range m, Real.sqrt ((1 - τ j) / (1 + τ j)) : ℝ) : ℂ) ∧
    (opucNormPoly μ (2 * m + 1)).eval 1 =
      ((∏ j ∈ range m, Real.sqrt ((1 - τ j) / (1 + τ j)) : ℝ) : ℂ) ∧
    (opucNormPolyStar μ (2 * m + 1)).eval 1 =
      ((∏ j ∈ range m, Real.sqrt ((1 - τ j) / (1 + τ j)) : ℝ) : ℂ) := by
  let αReal : ℕ → ℝ := fun k ↦ if Even k then 0 else τ (k / 2)
  have hα : ∀ k, simonVerblunsky μ k = (αReal k : ℂ) := by
    intro k
    rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
    · simp [αReal, h_even j]
    · have hnot : ¬ Even (2 * j + 1) := Nat.not_even_bit1 j
      have hdiv : (2 * j + 1) / 2 = j := by omega
      simp [αReal, hnot, hdiv, h_odd j]
  have hprod_even : ∀ k,
      ∏ j ∈ range (2 * k), Real.sqrt ((1 - αReal j) / (1 + αReal j)) =
        ∏ j ∈ range k, Real.sqrt ((1 - τ j) / (1 + τ j)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, prod_range_succ, prod_range_succ, ih, prod_range_succ]
      have hev : Even (2 * k) := even_two_mul k
      have hod : ¬ Even (2 * k + 1) := Nat.not_even_bit1 k
      have hdiv : (2 * k + 1) / 2 = k := by omega
      simp [αReal, hev, hod, hdiv]
  have hprod_odd : ∀ k,
      ∏ j ∈ range (2 * k + 1), Real.sqrt ((1 - αReal j) / (1 + αReal j)) =
        ∏ j ∈ range k, Real.sqrt ((1 - τ j) / (1 + τ j)) := by
    intro k
    rw [prod_range_succ, hprod_even k]
    have hev : Even (2 * k) := even_two_mul k
    simp [αReal, hev]
  have h2m := eval_one_opucNormPoly_of_real hsupp hα (2 * m)
  have h2m1 := eval_one_opucNormPoly_of_real hsupp hα (2 * m + 1)
  rw [hprod_even m] at h2m
  rw [hprod_odd m] at h2m1
  exact ⟨h2m.1, h2m.2, h2m1.1, h2m1.2⟩

/-! ### Section 1.3: Real-Line Orthogonal Polynomials and Three-Term Recursion -/

/-- The `L²(ℝ, dγ)` polynomial inner product `⟨f, g⟩_{dγ} = ∫ x : ℝ, f(x) g(x) dγ(x)`
(Section 1, line 94). -/
def realPolyInner (γ : Measure ℝ) (f g : ℝ[X]) : ℝ :=
  ∫ x : ℝ, f.eval x * g.eval x ∂γ

theorem realPolyInner_def (γ : Measure ℝ) (f g : ℝ[X]) :
    realPolyInner γ f g = ∫ x : ℝ, f.eval x * g.eval x ∂γ := by rfl

theorem realPolyInner_comm (γ : Measure ℝ) (f g : ℝ[X]) :
    realPolyInner γ f g = realPolyInner γ g f := by
  simp only [realPolyInner_def, mul_comm]

theorem realPolyInner_X_mul_left (γ : Measure ℝ) (f g : ℝ[X]) :
    realPolyInner γ (X * f) g = realPolyInner γ f (X * g) := by
  simp only [realPolyInner_def, eval_mul, eval_X]
  congr 1; ext x; ring

/-- Predicate stating that `P : ℕ → ℝ[X]` is the family of monic orthogonal polynomials
associated with a Borel measure `γ : Measure ℝ` (Section 1, lines 94–98). -/
structure IsMonicOPRL (γ : Measure ℝ) (P : ℕ → ℝ[X]) : Prop where
  monic : ∀ n, (P n).Monic
  natDegree : ∀ n, (P n).natDegree = n
  integrable : ∀ f g : ℝ[X], Integrable (fun x : ℝ ↦ f.eval x * g.eval x) γ
  normSq_pos : ∀ n, 0 < realPolyInner γ (P n) (P n)
  orthog : ∀ m n, m ≠ n → realPolyInner γ (P m) (P n) = 0

/-- The squared `L²(ℝ, dγ)` norm `‖P_n‖_{dγ}² = ⟨P_n, P_n⟩_{dγ}` of the `n`-th monic orthogonal
polynomial `P_n`. -/
def oprlNormSq (γ : Measure ℝ) (P : ℕ → ℝ[X]) (n : ℕ) : ℝ :=
  realPolyInner γ (P n) (P n)

theorem oprlNormSq_def (γ : Measure ℝ) (P : ℕ → ℝ[X]) (n : ℕ) :
    oprlNormSq γ P n = realPolyInner γ (P n) (P n) := by rfl

/-- The `n`-th off-diagonal Jacobi recursion coefficient `a_n(dγ) > 0` for `n ≥ 1`
(Equation (1.5), line 97): `a_{n+1} = ‖P_{n+1}‖_{dγ} / ‖P_n‖_{dγ}`, with `a_0 = 0`. -/
def oprlRecA (γ : Measure ℝ) (P : ℕ → ℝ[X]) (n : ℕ) : ℝ :=
  if n = 0 then 0 else Real.sqrt (oprlNormSq γ P n / oprlNormSq γ P (n - 1))

theorem oprlRecA_def (γ : Measure ℝ) (P : ℕ → ℝ[X]) (n : ℕ) :
    oprlRecA γ P n =
      if n = 0 then 0 else Real.sqrt (oprlNormSq γ P n / oprlNormSq γ P (n - 1)) := by rfl

@[simp]
theorem oprlRecA_zero (γ : Measure ℝ) (P : ℕ → ℝ[X]) : oprlRecA γ P 0 = 0 := by rfl

@[simp]
theorem oprlRecA_succ (γ : Measure ℝ) (P : ℕ → ℝ[X]) (n : ℕ) :
    oprlRecA γ P (n + 1) = Real.sqrt (oprlNormSq γ P (n + 1) / oprlNormSq γ P n) := by rfl

theorem oprlRecA_succ_pos {γ : Measure ℝ} {P : ℕ → ℝ[X]} (hP : IsMonicOPRL γ P) (n : ℕ) :
    0 < oprlRecA γ P (n + 1) :=
  Real.sqrt_pos.mpr (div_pos (hP.normSq_pos (n + 1)) (hP.normSq_pos n))

theorem oprlRecA_succ_sq {γ : Measure ℝ} {P : ℕ → ℝ[X]} (hP : IsMonicOPRL γ P) (n : ℕ) :
    oprlRecA γ P (n + 1) ^ 2 = oprlNormSq γ P (n + 1) / oprlNormSq γ P n :=
  Real.sq_sqrt (div_pos (hP.normSq_pos (n + 1)) (hP.normSq_pos n)).le

/-- The `n`-th diagonal Jacobi recursion coefficient `b_n(dγ)` for `n ≥ 1`
(Equation (1.5), line 97): `b_{n+1} = ⟨x P_n, P_n⟩_{dγ} / ‖P_n‖_{dγ}²`, with `b_0 = 0`. -/
def oprlRecB (γ : Measure ℝ) (P : ℕ → ℝ[X]) (n : ℕ) : ℝ :=
  if n = 0 then 0 else realPolyInner γ (X * P (n - 1)) (P (n - 1)) / oprlNormSq γ P (n - 1)

theorem oprlRecB_def (γ : Measure ℝ) (P : ℕ → ℝ[X]) (n : ℕ) :
    oprlRecB γ P n =
      if n = 0 then 0 else
        realPolyInner γ (X * P (n - 1)) (P (n - 1)) / oprlNormSq γ P (n - 1) := by rfl

@[simp]
theorem oprlRecB_zero (γ : Measure ℝ) (P : ℕ → ℝ[X]) : oprlRecB γ P 0 = 0 := by rfl

@[simp]
theorem oprlRecB_succ (γ : Measure ℝ) (P : ℕ → ℝ[X]) (n : ℕ) :
    oprlRecB γ P (n + 1) = realPolyInner γ (X * P n) (P n) / oprlNormSq γ P n := by rfl

/-- The `n`-th orthonormal polynomial `p_n(x, dγ) = ‖P_n‖_{dγ}⁻¹ P_n(x, dγ)` on `ℝ`
(Section 1, line 96). -/
def oprlNormPoly (γ : Measure ℝ) (P : ℕ → ℝ[X]) (n : ℕ) : ℝ[X] :=
  C (Real.sqrt (oprlNormSq γ P n))⁻¹ * P n

theorem oprlNormPoly_def (γ : Measure ℝ) (P : ℕ → ℝ[X]) (n : ℕ) :
    oprlNormPoly γ P n = C (Real.sqrt (oprlNormSq γ P n))⁻¹ * P n := by rfl

/-! ### Section 1.4: Point Mass Insertion and Measure Scaling -/

/-- Point mass insertion on the unit circle (Equation (2.7), `\label{dnudef}`):
`dν = (1 - β) dμ + β δ_ζ` for `β ∈ ℝ` and `ζ : Circle`. -/
def circlePointMassMeasure (μ : Measure Circle) (β : ℝ) (ζ : Circle) : Measure Circle :=
  ENNReal.ofReal (1 - β) • μ + ENNReal.ofReal β • Measure.dirac ζ

theorem circlePointMassMeasure_def (μ : Measure Circle) (β : ℝ) (ζ : Circle) :
    circlePointMassMeasure μ β ζ =
      ENNReal.ofReal (1 - β) • μ + ENNReal.ofReal β • Measure.dirac ζ := by rfl

/-- Point mass insertion on the real line (Equation (1.6), `\label{addx0}`):
`dγ̃ = (1 - β) dγ₀ + β δ_{x₀}` for `β ∈ ℝ` and `x₀ : ℝ`. -/
def realPointMassMeasure (γ₀ : Measure ℝ) (β : ℝ) (x₀ : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 - β) • γ₀ + ENNReal.ofReal β • Measure.dirac x₀

theorem realPointMassMeasure_def (γ₀ : Measure ℝ) (β : ℝ) (x₀ : ℝ) :
    realPointMassMeasure γ₀ β x₀ =
      ENNReal.ofReal (1 - β) • γ₀ + ENNReal.ofReal β • Measure.dirac x₀ := by rfl

/-- Linear scaling of a Borel measure on `ℝ` by `y / 2` (Equation (4.1), line 245):
`dγ_y` is the pushforward of `dγ₀` under `x ↦ (y / 2) * x`, so that
`∫ g(x) dγ_y(x) = ∫ g((y / 2) x) dγ₀(x)`. -/
def realScaleMeasure (γ₀ : Measure ℝ) (y : ℝ) : Measure ℝ :=
  γ₀.map (fun x : ℝ ↦ (y / 2) * x)

theorem realScaleMeasure_def (γ₀ : Measure ℝ) (y : ℝ) :
    realScaleMeasure γ₀ y = γ₀.map (fun x : ℝ ↦ (y / 2) * x) := by rfl

/-- Given a monic polynomial family `P : ℕ → ℝ[X]`, the rescaled monic polynomial family
`P_y,n(x) = (y / 2)^n P_n((2 / y) x)` associated with `realScaleMeasure γ₀ y`. -/
def rescaledMonicPoly (P : ℕ → ℝ[X]) (y : ℝ) (n : ℕ) : ℝ[X] :=
  C ((y / 2) ^ n) * (P n).comp (C (2 / y) * X)

theorem rescaledMonicPoly_def (P : ℕ → ℝ[X]) (y : ℝ) (n : ℕ) :
    rescaledMonicPoly P y n = C ((y / 2) ^ n) * (P n).comp (C (2 / y) * X) := by rfl

@[simp]
theorem eval_rescaledMonicPoly (P : ℕ → ℝ[X]) (y : ℝ) (n : ℕ) (x : ℝ) :
    (rescaledMonicPoly P y n).eval x = (y / 2) ^ n * (P n).eval ((2 / y) * x) := by
  simp [rescaledMonicPoly_def]

theorem eval_rescaledMonicPoly_scale (P : ℕ → ℝ[X]) {y : ℝ} (hy : y ≠ 0) (n : ℕ) (x : ℝ) :
    (rescaledMonicPoly P y n).eval ((y / 2) * x) = (y / 2) ^ n * (P n).eval x := by
  rw [eval_rescaledMonicPoly]
  congr 2
  field_simp [hy]

theorem realPolyInner_rescaledMonicPoly (γ₀ : Measure ℝ) (P : ℕ → ℝ[X]) {y : ℝ} (hy : y ≠ 0)
    (m n : ℕ) :
    realPolyInner (realScaleMeasure γ₀ y)
      (rescaledMonicPoly P y m) (rescaledMonicPoly P y n) =
      (y / 2) ^ (m + n) * realPolyInner γ₀ (P m) (P n) := by
  rw [realPolyInner_def, realScaleMeasure_def]
  have hmeas : AEMeasurable (fun x : ℝ ↦ (y / 2) * x) γ₀ :=
    (continuous_const.mul continuous_id).aemeasurable
  have hsm : AEStronglyMeasurable
      (fun x : ℝ ↦ (rescaledMonicPoly P y m).eval x * (rescaledMonicPoly P y n).eval x)
      (γ₀.map (fun x : ℝ ↦ (y / 2) * x)) :=
    ((rescaledMonicPoly P y m).continuous.mul
      (rescaledMonicPoly P y n).continuous).aestronglyMeasurable
  rw [integral_map hmeas hsm]
  simp_rw [eval_rescaledMonicPoly_scale P hy]
  have hfactor : ∀ x : ℝ,
      (y / 2) ^ m * (P m).eval x * ((y / 2) ^ n * (P n).eval x) =
        (y / 2) ^ (m + n) * ((P m).eval x * (P n).eval x) := fun x ↦ by
    rw [pow_add]; ring
  simp_rw [hfactor]
  rw [integral_const_mul, ← realPolyInner_def]

/-- Effect of linear scaling by `y / 2` (`0 < y`) on the recursion coefficients `a_n` and `b_n`
(Equation (4.3), `\label{scaling}`):
`a_{n+1}(dγ_y) = (y / 2) a_{n+1}(dγ₀)` and `b_{n+1}(dγ_y) = (y / 2) b_{n+1}(dγ₀)`. -/
theorem oprlRecA_realScaleMeasure (γ₀ : Measure ℝ) (P : ℕ → ℝ[X]) {y : ℝ} (hy : 0 < y)
    (n : ℕ) :
    oprlRecA (realScaleMeasure γ₀ y) (rescaledMonicPoly P y) (n + 1) =
      (y / 2) * oprlRecA γ₀ P (n + 1) := by
  have hy0 : y ≠ 0 := hy.ne'
  have hy2 : 0 ≤ y / 2 := by positivity
  simp only [oprlRecA_succ, oprlNormSq_def, realPolyInner_rescaledMonicPoly γ₀ P hy0]
  have hpow : (y / 2) ^ (n + 1 + (n + 1)) * realPolyInner γ₀ (P (n + 1)) (P (n + 1)) /
      ((y / 2) ^ (n + n) * realPolyInner γ₀ (P n) (P n)) =
      (y / 2) ^ 2 * (realPolyInner γ₀ (P (n + 1)) (P (n + 1)) / realPolyInner γ₀ (P n) (P n)) := by
    have h1 : n + 1 + (n + 1) = (n + n) + 2 := by omega
    rw [h1, pow_add, mul_assoc, mul_div_mul_left _ _ (pow_ne_zero _ (by positivity)),
      mul_div_assoc]
  rw [hpow, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hy2]

theorem oprlRecB_realScaleMeasure (γ₀ : Measure ℝ) (P : ℕ → ℝ[X]) {y : ℝ} (hy : 0 < y)
    (n : ℕ) :
    oprlRecB (realScaleMeasure γ₀ y) (rescaledMonicPoly P y) (n + 1) =
      (y / 2) * oprlRecB γ₀ P (n + 1) := by
  have hy0 : y ≠ 0 := hy.ne'
  simp only [oprlRecB_succ, oprlNormSq_def, realPolyInner_rescaledMonicPoly γ₀ P hy0]
  rw [realPolyInner_def, realScaleMeasure_def]
  have hmeas : AEMeasurable (fun x : ℝ ↦ (y / 2) * x) γ₀ :=
    (continuous_const.mul continuous_id).aemeasurable
  have hsm : AEStronglyMeasurable
      (fun x : ℝ ↦ (X * rescaledMonicPoly P y n).eval x * (rescaledMonicPoly P y n).eval x)
      (γ₀.map (fun x : ℝ ↦ (y / 2) * x)) :=
    ((X * rescaledMonicPoly P y n).continuous.mul
      (rescaledMonicPoly P y n).continuous).aestronglyMeasurable
  rw [integral_map hmeas hsm]
  simp only [eval_mul, eval_X, eval_rescaledMonicPoly_scale P hy0]
  have hfactor : ∀ x : ℝ,
      (y / 2) * x * ((y / 2) ^ n * (P n).eval x) * ((y / 2) ^ n * (P n).eval x) =
        (y / 2) * ((y / 2) ^ (n + n) * ((X * P n).eval x * (P n).eval x)) := fun x ↦ by
    simp only [eval_mul, eval_X, pow_add]; ring
  simp_rw [hfactor]
  rw [integral_const_mul, integral_const_mul, ← realPolyInner_def,
    mul_div_assoc, mul_div_mul_left _ _ (pow_ne_zero _ (by positivity))]

end Papers.arxiv_1009_1631
