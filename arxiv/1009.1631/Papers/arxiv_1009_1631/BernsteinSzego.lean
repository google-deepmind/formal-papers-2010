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

public import Papers.arxiv_1009_1631.Defs
public import Papers.arxiv_1009_1631.SzegoMapping
public import Mathlib.Analysis.Complex.MeanValue
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import TauCeti.MeasureTheory.Group.Circle

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Topology.Algebra.Polynomial

/-!
# Bernstein–Szegő Measures and Real Verblunsky Measure Existence

This module establishes the real-coefficient Bernstein–Szegő theorem and Verblunsky's existence
theorem on the unit circle (Simon, *Orthogonal Polynomials on the Unit Circle*, Part 1,
Theorems 1.7.8 and 1.7.11) under standard Lean axioms, retaining the weak-convergence cluster
filter so downstream modules can pass uniform density estimates from Bernstein–Szegő approximants
to the limit measure:

* **Algebraic Szegő recursion (`algPhi`, `algPhiStar`, `algNormSq`)**: recursion relations,
  monicity, degree, inverse Szegő identity, conjugate symmetry, even/odd parity when
  `α (2 * j) = 0`, and non-vanishing of `algPhiStar α n` on the closed unit disk `‖z‖ ≤ 1`.
* **Bernstein–Szegő measures (`bernsteinSzegoDensity`, `bernsteinSzegoMeasure`)**: continuity,
  strict positivity, finiteness, conjugate and antipodal invariance, orthogonality via
  `DiffContOnCl.circleAverage` and downward Szegő induction, probability normalization, infinite
  support, identification of `Polynomial.opucPhi` and `simonVerblunsky`, and moment stabilization.
* **Verblunsky existence with cluster filter (`exists_measure_of_real_verblunsky`)**: compactness
  of probability measures on `Circle` yields a weak-convergence cluster point along a non-trivial
  filter `l ≤ atTop` preserving conjugate/antipodal symmetry, all moments, infinite support, and
  all real Verblunsky coefficients.
-/

public section
noncomputable section

namespace Papers.arxiv_1009_1631

open Finset Filter MeasureTheory Polynomial
open scoped ComplexConjugate ENNReal NNReal Topology

/-! ### Section 1: Algebraic Szegő Recursion for Real Verblunsky Sequences -/

/-- The algebraic monic Szegő polynomials `Φ_n(z)` generated from a real sequence `α : ℕ → ℝ`
by `Φ_0 = 1` and `Φ_{n+1}(z) = z Φ_n(z) - α_n Φ_n^*(z)`. -/
def algPhi (α : ℕ → ℝ) : ℕ → ℂ[X]
  | 0 => 1
  | n + 1 => X * algPhi α n - C (α n : ℂ) * Polynomial.circleStar n (algPhi α n)

/-- The algebraic reversed Szegő polynomials `Φ_n^*(z) = circleStar n (Φ_n(z))`. -/
def algPhiStar (α : ℕ → ℝ) (n : ℕ) : ℂ[X] :=
  Polynomial.circleStar n (algPhi α n)

/-- The algebraic squared `L²` norm `∏_{j=0}^{n-1} (1 - α_j²)`. -/
def algNormSq (α : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∏ j ∈ Finset.range n, (1 - α j ^ 2)

@[simp]
theorem algPhi_zero (α : ℕ → ℝ) : algPhi α 0 = 1 := by rfl

theorem algPhiStar_def (α : ℕ → ℝ) (n : ℕ) :
    algPhiStar α n = Polynomial.circleStar n (algPhi α n) := by rfl

theorem algPhi_succ (α : ℕ → ℝ) (n : ℕ) :
    algPhi α (n + 1) = X * algPhi α n - C (α n : ℂ) * algPhiStar α n := by rfl

@[simp]
theorem algPhiStar_zero (α : ℕ → ℝ) : algPhiStar α 0 = 1 := by
  rw [algPhiStar_def, algPhi_zero, Polynomial.circleStar_zero_deg]
  simp

theorem algNormSq_def (α : ℕ → ℝ) (n : ℕ) :
    algNormSq α n = ∏ j ∈ Finset.range n, (1 - α j ^ 2) := by rfl

@[simp]
theorem algNormSq_zero (α : ℕ → ℝ) : algNormSq α 0 = 1 := by
  simp [algNormSq_def]

theorem algNormSq_succ (α : ℕ → ℝ) (n : ℕ) :
    algNormSq α (n + 1) = algNormSq α n * (1 - α n ^ 2) := by
  rw [algNormSq_def, algNormSq_def, Finset.prod_range_succ]

theorem algNormSq_pos {α : ℕ → ℝ} (hα : ∀ j, |α j| < 1) (n : ℕ) :
    0 < algNormSq α n := by
  rw [algNormSq_def]
  refine Finset.prod_pos fun j _ ↦ ?_
  have hlt := hα j
  nlinarith [(abs_lt.mp hlt).1, (abs_lt.mp hlt).2]

private lemma algPhi_monic_and_degree (α : ℕ → ℝ) (n : ℕ) :
    (algPhi α n).Monic ∧ (algPhi α n).degree = (n : WithBot ℕ) := by
  induction n with
  | zero => simp [algPhi_zero]
  | succ n ih =>
    rcases ih with ⟨hm, hd⟩
    have hX : (X * algPhi α n).Monic := Polynomial.monic_X.mul hm
    have hXd : (X * algPhi α n).degree = ((n + 1 : ℕ) : WithBot ℕ) := by
      rw [Polynomial.degree_mul, Polynomial.degree_X, hd]
      norm_cast
      omega
    have hstar : (C (α n : ℂ) * algPhiStar α n).degree < (X * algPhi α n).degree := by
      rw [hXd]
      calc
        (C (α n : ℂ) * algPhiStar α n).degree
          ≤ (C (α n : ℂ)).degree + (algPhiStar α n).degree := Polynomial.degree_mul_le _ _
        _ ≤ 0 + (n : WithBot ℕ) :=
          add_le_add Polynomial.degree_C_le (Polynomial.degree_circleStar_le n _)
        _ = (n : WithBot ℕ) := zero_add _
        _ < ((n + 1 : ℕ) : WithBot ℕ) := WithBot.coe_lt_coe.mpr (Nat.lt_succ_self n)
    rw [algPhi_succ]
    refine ⟨hX.sub_of_left hstar, ?_⟩
    rw [Polynomial.degree_sub_eq_left_of_degree_lt hstar, hXd]

theorem algPhi_monic (α : ℕ → ℝ) (n : ℕ) : (algPhi α n).Monic :=
  (algPhi_monic_and_degree α n).1

theorem degree_algPhi (α : ℕ → ℝ) (n : ℕ) : (algPhi α n).degree = (n : WithBot ℕ) :=
  (algPhi_monic_and_degree α n).2

theorem natDegree_algPhi (α : ℕ → ℝ) (n : ℕ) : (algPhi α n).natDegree = n :=
  Polynomial.natDegree_eq_of_degree_eq_some (degree_algPhi α n)

theorem degree_algPhiStar_le (α : ℕ → ℝ) (n : ℕ) :
    (algPhiStar α n).degree ≤ (n : WithBot ℕ) :=
  Polynomial.degree_circleStar_le n (algPhi α n)

theorem algPhiStar_succ (α : ℕ → ℝ) (n : ℕ) :
    algPhiStar α (n + 1) = algPhiStar α n - C (α n : ℂ) * X * algPhi α n := by
  rw [algPhiStar_def, algPhi_succ, Polynomial.circleStar_sub, Polynomial.circleStar_succ_X_mul,
    Polynomial.circleStar_C_mul, Complex.conj_ofReal,
    Polynomial.circleStar_succ_of_degree_le (degree_algPhiStar_le α n), algPhiStar_def,
    Polynomial.circleStar_circleStar (degree_algPhi α n).le]
  ring

@[simp]
theorem eval_zero_algPhiStar (α : ℕ → ℝ) (n : ℕ) : (algPhiStar α n).eval 0 = 1 := by
  rw [algPhiStar_def, Polynomial.eval_circleStar_zero]
  have hcoeff : (algPhi α n).coeff n = 1 := by
    simpa [Polynomial.leadingCoeff, natDegree_algPhi α n] using (algPhi_monic α n).leadingCoeff
  rw [hcoeff, map_one]

@[simp]
theorem eval_zero_algPhi_succ (α : ℕ → ℝ) (n : ℕ) : (algPhi α (n + 1)).eval 0 = -(α n : ℂ) := by
  rw [algPhi_succ]
  simp [eval_zero_algPhiStar]

/-- Exact inverse Szegő recursion identity:
`Φ_{n+1}^* + α_n Φ_{n+1} = (1 - α_n²) Φ_n^*`. -/
theorem algPhiStar_succ_add_mul_algPhi_succ (α : ℕ → ℝ) (n : ℕ) :
    algPhiStar α (n + 1) + C (α n : ℂ) * algPhi α (n + 1) =
      C ((1 - α n ^ 2 : ℝ) : ℂ) * algPhiStar α n := by
  rw [algPhiStar_succ, algPhi_succ]
  push_cast
  simp only [map_sub, map_one, map_pow]
  ring

private lemma map_conj_algPhi (α : ℕ → ℝ) (n : ℕ) :
    (algPhi α n).map (starRingEnd ℂ) = algPhi α n ∧
      (algPhiStar α n).map (starRingEnd ℂ) = algPhiStar α n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases ih with ⟨ih1, ih2⟩
    constructor
    · rw [algPhi_succ, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul,
        Polynomial.map_X, Polynomial.map_C, Complex.conj_ofReal, ih1, ih2]
    · rw [algPhiStar_succ, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul,
        Polynomial.map_X, Polynomial.map_C, Complex.conj_ofReal, ih1, ih2]

theorem eval_conj_algPhi (α : ℕ → ℝ) (n : ℕ) (z : ℂ) :
    (algPhi α n).eval (starRingEnd ℂ z) = starRingEnd ℂ ((algPhi α n).eval z) := by
  rw [← Polynomial.eval_map_apply (f := starRingEnd ℂ), (map_conj_algPhi α n).1]

theorem eval_conj_algPhiStar (α : ℕ → ℝ) (n : ℕ) (z : ℂ) :
    (algPhiStar α n).eval (starRingEnd ℂ z) = starRingEnd ℂ ((algPhiStar α n).eval z) := by
  rw [← Polynomial.eval_map_apply (f := starRingEnd ℂ), (map_conj_algPhi α n).2]

theorem norm_eval_algPhiStar_inv (α : ℕ → ℝ) (n : ℕ) (z : Circle) :
    ‖(algPhiStar α n).eval ((z⁻¹ : Circle) : ℂ)‖ = ‖(algPhiStar α n).eval (z : ℂ)‖ := by
  rw [Circle.coe_inv_eq_conj, eval_conj_algPhiStar, RCLike.norm_conj]

private lemma eval_neg_algPhi_two_mul_aux {α : ℕ → ℝ} (heven : ∀ j, α (2 * j) = 0)
    (m : ℕ) (z : ℂ) :
    (algPhi α (2 * m)).eval (-z) = (algPhi α (2 * m)).eval z ∧
      (algPhiStar α (2 * m)).eval (-z) = (algPhiStar α (2 * m)).eval z := by
  induction m with
  | zero => simp
  | succ m ih =>
    rcases ih with ⟨ih1, ih2⟩
    have h2m1 : algPhi α (2 * m + 1) = X * algPhi α (2 * m) := by
      rw [algPhi_succ, heven m]; simp
    have h2m1s : algPhiStar α (2 * m + 1) = algPhiStar α (2 * m) := by
      rw [algPhiStar_succ, heven m]; simp
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega]
    constructor
    · rw [algPhi_succ, h2m1, h2m1s]
      simp only [eval_sub, eval_mul, eval_X, eval_C, ih1, ih2]
      ring
    · rw [algPhiStar_succ, h2m1, h2m1s]
      simp only [eval_sub, eval_mul, eval_X, eval_C, ih1, ih2]
      ring

theorem eval_neg_algPhi_two_mul {α : ℕ → ℝ} (heven : ∀ j, α (2 * j) = 0) (m : ℕ) (z : ℂ) :
    (algPhi α (2 * m)).eval (-z) = (algPhi α (2 * m)).eval z :=
  (eval_neg_algPhi_two_mul_aux heven m z).1

theorem eval_neg_algPhiStar_two_mul {α : ℕ → ℝ} (heven : ∀ j, α (2 * j) = 0) (m : ℕ) (z : ℂ) :
    (algPhiStar α (2 * m)).eval (-z) = (algPhiStar α (2 * m)).eval z :=
  (eval_neg_algPhi_two_mul_aux heven m z).2

private lemma norm_sq_algPhiStar_sub_algPhi_succ (α : ℕ → ℝ) (n : ℕ) (z : ℂ) :
    ‖(algPhiStar α (n + 1)).eval z‖ ^ 2 - ‖(algPhi α (n + 1)).eval z‖ ^ 2 =
      (1 - α n ^ 2) *
        (‖(algPhiStar α n).eval z‖ ^ 2 - ‖z‖ ^ 2 * ‖(algPhi α n).eval z‖ ^ 2) := by
  have h1 : (algPhiStar α (n + 1)).eval z =
      (algPhiStar α n).eval z - (α n : ℂ) * (z * (algPhi α n).eval z) := by
    rw [algPhiStar_succ]; simp only [eval_sub, eval_mul, eval_C, eval_X]; ring
  have h2 : (algPhi α (n + 1)).eval z =
      z * (algPhi α n).eval z - (α n : ℂ) * (algPhiStar α n).eval z := by
    rw [algPhi_succ]; simp only [eval_sub, eval_mul, eval_C, eval_X]
  have hnorm : ∀ w : ℂ, ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := fun w ↦ by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  rw [h1, h2]
  set u : ℂ := (algPhiStar α n).eval z
  set v : ℂ := z * (algPhi α n).eval z
  have hv : ‖v‖ ^ 2 = ‖z‖ ^ 2 * ‖(algPhi α n).eval z‖ ^ 2 := by rw [norm_mul, mul_pow]
  rw [← hv, hnorm, hnorm, hnorm, hnorm]
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  ring

private lemma norm_eval_algPhi_le_and_algPhiStar_pos_of_norm_lt_one {α : ℕ → ℝ}
    (hα : ∀ j, |α j| < 1) (n : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    ‖(algPhi α n).eval z‖ ≤ ‖(algPhiStar α n).eval z‖ ∧ 0 < ‖(algPhiStar α n).eval z‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases ih with ⟨hle, hpos⟩
    have hα_pos : 0 < 1 - α n ^ 2 := by
      have hlt := hα n; nlinarith [(abs_lt.mp hlt).1, (abs_lt.mp hlt).2]
    have hz_sq : ‖z‖ ^ 2 < 1 := by nlinarith [norm_nonneg z]
    have hdiff_pos :
        0 < ‖(algPhiStar α n).eval z‖ ^ 2 - ‖z‖ ^ 2 * ‖(algPhi α n).eval z‖ ^ 2 := by
      have hsq : ‖(algPhi α n).eval z‖ ^ 2 ≤ ‖(algPhiStar α n).eval z‖ ^ 2 := by
        nlinarith [norm_nonneg ((algPhi α n).eval z)]
      have hmul := mul_le_mul_of_nonneg_left hsq (sq_nonneg ‖z‖)
      have hstrict : ‖z‖ ^ 2 * ‖(algPhiStar α n).eval z‖ ^ 2 < ‖(algPhiStar α n).eval z‖ ^ 2 := by
        nlinarith [sq_pos_of_pos hpos]
      linarith
    have hsucc_pos :
        0 < ‖(algPhiStar α (n + 1)).eval z‖ ^ 2 - ‖(algPhi α (n + 1)).eval z‖ ^ 2 := by
      rw [norm_sq_algPhiStar_sub_algPhi_succ]
      exact mul_pos hα_pos hdiff_pos
    have hlt : ‖(algPhi α (n + 1)).eval z‖ < ‖(algPhiStar α (n + 1)).eval z‖ := by
      nlinarith [norm_nonneg ((algPhi α (n + 1)).eval z),
        norm_nonneg ((algPhiStar α (n + 1)).eval z)]
    exact ⟨hlt.le, lt_of_le_of_lt (norm_nonneg _) hlt⟩

private lemma eval_algPhiStar_ne_zero_of_norm_eq_one {α : ℕ → ℝ} (hα : ∀ j, |α j| < 1)
    (n : ℕ) {z : ℂ} (hz : ‖z‖ = 1) :
    (algPhiStar α n).eval z ≠ 0 := by
  let zc : Circle := ⟨z, mem_sphere_zero_iff_norm.mpr hz⟩
  have hzc : (zc : ℂ) = z := rfl
  induction n with
  | zero => simp
  | succ n ih =>
    intro h0
    have heq : (algPhiStar α n).eval z = (α n : ℂ) * z * (algPhi α n).eval z := by
      have hs := congrArg (fun p : ℂ[X] ↦ p.eval z) (algPhiStar_succ α n)
      simp only [eval_sub, eval_mul, eval_C, eval_X] at hs
      exact sub_eq_zero.mp (h0.symm.trans hs).symm
    have hnorm_eq : ‖(algPhiStar α n).eval z‖ = ‖(algPhi α n).eval z‖ := by
      rw [← hzc, algPhiStar_def, Polynomial.eval_circleStar_circle n (degree_algPhi α n).le zc,
        norm_mul, norm_pow, zc.norm_coe, one_pow, one_mul, RCLike.norm_conj]
    have hnorm_rec : ‖(algPhiStar α n).eval z‖ = |α n| * ‖(algPhiStar α n).eval z‖ := by
      calc
        ‖(algPhiStar α n).eval z‖ = ‖(α n : ℂ) * z * (algPhi α n).eval z‖ := by rw [heq]
        _ = ‖(α n : ℂ)‖ * ‖z‖ * ‖(algPhi α n).eval z‖ := by rw [norm_mul, norm_mul]
        _ = |α n| * ‖(algPhiStar α n).eval z‖ := by
          rw [Complex.norm_real, Real.norm_eq_abs, hz, mul_one, hnorm_eq]
    have hpos : 0 < ‖(algPhiStar α n).eval z‖ := norm_pos_iff.mpr ih
    have hlt := hα n
    nlinarith

/-- Non-vanishing of `algPhiStar α n` on the closed unit disk `‖z‖ ≤ 1` whenever `∀ j, |α j| < 1`.
-/
theorem eval_algPhiStar_ne_zero_of_norm_le_one {α : ℕ → ℝ} (hα : ∀ j, |α j| < 1)
    (n : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    (algPhiStar α n).eval z ≠ 0 := by
  rcases lt_or_eq_of_le hz with hlt | heq
  · exact norm_pos_iff.mp (norm_eval_algPhi_le_and_algPhiStar_pos_of_norm_lt_one hα n hlt).2
  · exact eval_algPhiStar_ne_zero_of_norm_eq_one hα n heq

/-! ### Section 2: Bernstein–Szegő Measures and Downward Szegő Induction -/

/-- The `N`-th Bernstein–Szegő density `∏_{j=0}^{N-1} (1 - α_j²) / |Φ_N^*(z)|²`. -/
def bernsteinSzegoDensity (α : ℕ → ℝ) (N : ℕ) (z : ℂ) : ℝ :=
  algNormSq α N / ‖(algPhiStar α N).eval z‖ ^ 2

theorem bernsteinSzegoDensity_def (α : ℕ → ℝ) (N : ℕ) (z : ℂ) :
    bernsteinSzegoDensity α N z = algNormSq α N / ‖(algPhiStar α N).eval z‖ ^ 2 := by rfl

/-- The `N`-th Bernstein–Szegő measure on `Circle` with density `bernsteinSzegoDensity α N`
relative to normalized arc length. -/
def bernsteinSzegoMeasure (α : ℕ → ℝ) (N : ℕ) : Measure Circle :=
  TauCeti.circleDensityMeasure (bernsteinSzegoDensity α N)

theorem bernsteinSzegoMeasure_def (α : ℕ → ℝ) (N : ℕ) :
    bernsteinSzegoMeasure α N = TauCeti.circleDensityMeasure (bernsteinSzegoDensity α N) := by rfl

theorem continuous_bernsteinSzegoDensity_circle {α : ℕ → ℝ} (hα : ∀ j, |α j| < 1) (N : ℕ) :
    Continuous (fun z : Circle ↦ bernsteinSzegoDensity α N (z : ℂ)) := by
  refine continuous_const.div ?_ fun z ↦ ?_
  · exact (((algPhiStar α N).continuous.comp continuous_subtype_val).norm).pow 2
  · exact pow_ne_zero 2 (norm_ne_zero_iff.mpr
      (eval_algPhiStar_ne_zero_of_norm_le_one hα N (by simp)))

theorem bernsteinSzegoDensity_pos {α : ℕ → ℝ} (hα : ∀ j, |α j| < 1) (N : ℕ) (z : Circle) :
    0 < bernsteinSzegoDensity α N (z : ℂ) := by
  rw [bernsteinSzegoDensity_def]
  exact div_pos (algNormSq_pos hα N)
    (sq_pos_of_pos (norm_pos_iff.mpr (eval_algPhiStar_ne_zero_of_norm_le_one hα N (by simp))))

private lemma continuous_bernsteinSzegoDensity_circleMap {α : ℕ → ℝ} (hα : ∀ j, |α j| < 1)
    (N : ℕ) :
    Continuous (fun θ : ℝ ↦ bernsteinSzegoDensity α N (circleMap 0 1 θ)) := by
  have heq : (fun θ : ℝ ↦ bernsteinSzegoDensity α N (circleMap 0 1 θ)) =
      (fun z : Circle ↦ bernsteinSzegoDensity α N (z : ℂ)) ∘ Circle.exp := by
    ext θ; simp [Function.comp_apply, Circle.coe_exp, circleMap]
  rw [heq]
  exact (continuous_bernsteinSzegoDensity_circle hα N).comp Circle.exp.continuous

theorem isFiniteMeasure_bernsteinSzegoMeasure {α : ℕ → ℝ} (hα : ∀ j, |α j| < 1) (N : ℕ) :
    IsFiniteMeasure (bernsteinSzegoMeasure α N) := by
  rw [bernsteinSzegoMeasure_def]
  exact TauCeti.isFiniteMeasure_circleDensityMeasure
    ((continuous_bernsteinSzegoDensity_circleMap hα N).intervalIntegrable 0 (2 * Real.pi))

private def extendCircle (g : Circle → ℝ) : ℂ → ℝ :=
  Function.extend ((↑) : Circle → ℂ) g 0

private lemma extendCircle_coe (g : Circle → ℝ) (z : Circle) :
    extendCircle g (z : ℂ) = g z :=
  Subtype.val_injective.extend_apply g 0 z

private lemma measure_eq_of_forall_integral_bcf {μ ν : Measure Circle}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ g : BoundedContinuousFunction Circle ℝ, ∫ z, g z ∂μ = ∫ z, g z ∂ν) :
    μ = ν := by
  refine Measure.ext_of_integral_eq_on_compactlySupported fun f ↦ ?_
  simpa using h (BoundedContinuousFunction.mkOfCompact f.toContinuousMap)

private lemma integral_bernsteinSzegoMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : ℕ → ℝ} (hα : ∀ j, |α j| < 1) (N : ℕ) (g : ℂ → E) :
    ∫ z : Circle, g (z : ℂ) ∂bernsteinSzegoMeasure α N =
      Real.circleAverage (fun ζ ↦ bernsteinSzegoDensity α N ζ • g ζ) 0 1 := by
  rw [bernsteinSzegoMeasure_def]
  refine TauCeti.integral_circleDensityMeasure
    (continuous_bernsteinSzegoDensity_circleMap hα N).aestronglyMeasurable ?_ g
  intro z hz
  exact (bernsteinSzegoDensity_pos hα N ⟨z, hz⟩).le

theorem isConjInvariant_bernsteinSzegoMeasure {α : ℕ → ℝ} (hα : ∀ j, |α j| < 1) (N : ℕ) :
    IsConjInvariant (bernsteinSzegoMeasure α N) := by
  have : IsFiniteMeasure (bernsteinSzegoMeasure α N) :=
    isFiniteMeasure_bernsteinSzegoMeasure hα N
  have : IsFiniteMeasure ((bernsteinSzegoMeasure α N).map Inv.inv) :=
    Measure.isFiniteMeasure_map _ _
  rw [isConjInvariant_def]
  refine measure_eq_of_forall_integral_bcf fun g ↦ ?_
  rw [integral_map continuous_inv.aemeasurable g.continuous.aestronglyMeasurable]
  have hg : (fun z : Circle ↦ g z) = fun z : Circle ↦ extendCircle g (z : ℂ) := by
    ext z; exact (extendCircle_coe g z).symm
  have hginv :
      (fun z : Circle ↦ g z⁻¹) = fun z : Circle ↦ extendCircle g (starRingEnd ℂ (z : ℂ)) := by
    ext z; rw [← extendCircle_coe g z⁻¹, Circle.coe_inv_eq_conj]
  rw [hginv, hg, integral_bernsteinSzegoMeasure hα N (fun w ↦ extendCircle g (starRingEnd ℂ w)),
    integral_bernsteinSzegoMeasure hα N (extendCircle g),
    Real.circleAverage_def, Real.circleAverage_def]
  congr 1
  let F : ℝ → ℝ := fun θ ↦
    bernsteinSzegoDensity α N (circleMap 0 1 θ) * extendCircle g (circleMap 0 1 θ)
  have hF_per : Function.Periodic F (2 * Real.pi) := fun θ ↦ by
    have hcm : circleMap 0 1 (θ + 2 * Real.pi) = circleMap 0 1 θ := by
      simp [circleMap, add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I]
    simp only [F, hcm]
  have hF_neg : ∀ θ : ℝ,
      bernsteinSzegoDensity α N (circleMap 0 1 θ) *
          extendCircle g (starRingEnd ℂ (circleMap 0 1 θ)) = F (-θ) := fun θ ↦ by
    have hmap : starRingEnd ℂ (circleMap 0 1 θ) = circleMap 0 1 (-θ) := by
      simp only [circleMap, zero_add, Complex.ofReal_one, one_mul, ← Complex.exp_conj, map_mul,
        Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg, mul_neg, neg_mul]
    have hdens : bernsteinSzegoDensity α N (circleMap 0 1 (-θ)) =
        bernsteinSzegoDensity α N (circleMap 0 1 θ) := by
      have h1 := norm_eval_algPhiStar_inv α N (Circle.exp θ)
      rw [(Circle.exp_neg θ).symm, Circle.coe_exp, Circle.coe_exp] at h1
      simp only [bernsteinSzegoDensity_def, circleMap, zero_add, one_mul, Complex.ofReal_one]
      rw [h1]
    simp only [F, hmap, hdens]
  simp only [smul_eq_mul]
  simp_rw [hF_neg]
  rw [intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 2 * Real.pi) F, neg_zero]
  simpa using hF_per.intervalIntegral_add_eq (-2 * Real.pi) 0

theorem map_neg_bernsteinSzegoMeasure_two_mul {α : ℕ → ℝ} (hα : ∀ j, |α j| < 1)
    (heven : ∀ j, α (2 * j) = 0) (m : ℕ) :
    (bernsteinSzegoMeasure α (2 * m)).map (fun z : Circle ↦ -z) =
      bernsteinSzegoMeasure α (2 * m) := by
  have : IsFiniteMeasure (bernsteinSzegoMeasure α (2 * m)) :=
    isFiniteMeasure_bernsteinSzegoMeasure hα (2 * m)
  have : IsFiniteMeasure ((bernsteinSzegoMeasure α (2 * m)).map (fun z : Circle ↦ -z)) :=
    Measure.isFiniteMeasure_map _ _
  refine measure_eq_of_forall_integral_bcf fun g ↦ ?_
  rw [integral_map continuous_neg.aemeasurable g.continuous.aestronglyMeasurable]
  have hg : (fun z : Circle ↦ g z) = fun z : Circle ↦ extendCircle g (z : ℂ) := by
    ext z; exact (extendCircle_coe g z).symm
  have hgneg : (fun z : Circle ↦ g (-z)) = fun z : Circle ↦ extendCircle g (-(z : ℂ)) := by
    ext z; rw [← extendCircle_coe g (-z), Circle.coe_neg]
  rw [hgneg, hg, integral_bernsteinSzegoMeasure hα (2 * m) (fun w ↦ extendCircle g (-w)),
    integral_bernsteinSzegoMeasure hα (2 * m) (extendCircle g),
    Real.circleAverage_def, Real.circleAverage_eq_integral_add Real.pi]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  have hshift : circleMap 0 1 (θ + Real.pi) = -circleMap 0 1 θ := by
    simp [circleMap, add_mul, Complex.exp_add, Complex.exp_pi_mul_I]
  have hdens : bernsteinSzegoDensity α (2 * m) (-circleMap 0 1 θ) =
      bernsteinSzegoDensity α (2 * m) (circleMap 0 1 θ) := by
    rw [bernsteinSzegoDensity_def, bernsteinSzegoDensity_def, eval_neg_algPhiStar_two_mul heven m]
  simp only [smul_eq_mul, hshift, hdens]

/-- Key orthogonality relation via `DiffContOnCl.circleAverage`:
`⟨X^k, Φ_N^*⟩_{μ_N} = ∏_{j<N}(1 - α_j²)` for `k = 0` and `0` for `k ≥ 1`. -/
theorem circlePolyInner_X_pow_algPhiStar_bernsteinSzegoMeasure {α : ℕ → ℝ}
    (hα : ∀ j, |α j| < 1) (N k : ℕ) :
    MeasureTheory.circlePolyInner (bernsteinSzegoMeasure α N) (X ^ k) (algPhiStar α N) =
      if k = 0 then (algNormSq α N : ℂ) else 0 := by
  rw [MeasureTheory.circlePolyInner_def]
  have heval :
      (fun z : Circle ↦ (X ^ k).eval (z : ℂ) * starRingEnd ℂ ((algPhiStar α N).eval (z : ℂ))) =
        fun z : Circle ↦ (z : ℂ) ^ k * starRingEnd ℂ ((algPhiStar α N).eval (z : ℂ)) := by
    ext z; simp
  rw [heval, integral_bernsteinSzegoMeasure hα N
    (fun ζ : ℂ ↦ ζ ^ k * starRingEnd ℂ ((algPhiStar α N).eval ζ))]
  let f : ℂ → ℂ := fun ζ ↦ ζ ^ k * ((algPhiStar α N).eval ζ)⁻¹
  have hcongr : Real.circleAverage
      (fun ζ : ℂ ↦ bernsteinSzegoDensity α N ζ • (ζ ^ k * starRingEnd ℂ ((algPhiStar α N).eval ζ)))
      0 1 = Real.circleAverage (fun ζ : ℂ ↦ (algNormSq α N : ℂ) * f ζ) 0 1 := by
    refine Real.circleAverage_congr_sphere fun ζ hζ ↦ ?_
    have hnorm : ‖ζ‖ ≤ 1 := by rw [mem_sphere_zero_iff_norm.mp (by simpa using hζ)]
    have hne : (algPhiStar α N).eval ζ ≠ 0 := eval_algPhiStar_ne_zero_of_norm_le_one hα N hnorm
    have hconj_ne : starRingEnd ℂ ((algPhiStar α N).eval ζ) ≠ 0 :=
      (_root_.map_ne_zero _).mpr hne
    rw [Complex.real_smul, bernsteinSzegoDensity_def]
    push_cast
    rw [← Complex.mul_conj' ((algPhiStar α N).eval ζ)]
    dsimp only [f]
    field_simp [hne, hconj_ne]
  rw [hcongr]
  have hsmul : Real.circleAverage (fun ζ : ℂ ↦ (algNormSq α N : ℂ) * f ζ) 0 1 =
      (algNormSq α N : ℂ) * Real.circleAverage f 0 1 := by
    rw [Real.circleAverage_def, Real.circleAverage_def]
    simp_rw [← smul_eq_mul (a := (algNormSq α N : ℂ))]
    rw [intervalIntegral.integral_smul, smul_comm]
  rw [hsmul]
  have hdiff : DiffContOnCl ℂ f (Metric.ball 0 |1|) := by
    have hne_cl : ∀ z ∈ closure (Metric.ball (0 : ℂ) |1|), (algPhiStar α N).eval z ≠ 0 := by
      intro z hz
      have hmem : z ∈ Metric.closedBall (0 : ℂ) 1 := by
        simpa using Metric.closure_ball_subset_closedBall hz
      exact eval_algPhiStar_ne_zero_of_norm_le_one hα N (by simpa using hmem)
    refine ⟨?_, ?_⟩
    · refine DifferentiableOn.mul (differentiable_pow k).differentiableOn ?_
      exact (algPhiStar α N).differentiable.differentiableOn.inv fun z hz ↦
        hne_cl z (subset_closure hz)
    · refine ContinuousOn.mul (continuous_pow k).continuousOn ?_
      exact (algPhiStar α N).continuous.continuousOn.inv₀ hne_cl
  rw [hdiff.circleAverage]
  dsimp only [f]
  rw [eval_zero_algPhiStar, inv_one, mul_one]
  cases k <;> simp

/-- Downward Szegő induction from `N` down to `k ≤ N` for `bernsteinSzegoMeasure α N`. -/
theorem circlePolyInner_algPhiStar_bernsteinSzegoMeasure {α : ℕ → ℝ} (hα : ∀ j, |α j| < 1)
    (N : ℕ) :
    ∀ k ≤ N,
      (∀ j, 1 ≤ j → j ≤ k →
        MeasureTheory.circlePolyInner (bernsteinSzegoMeasure α N) (algPhiStar α k) (X ^ j) = 0) ∧
      MeasureTheory.circlePolyInner (bernsteinSzegoMeasure α N) (algPhiStar α k) 1 =
        (algNormSq α k : ℂ) := by
  have : IsFiniteMeasure (bernsteinSzegoMeasure α N) :=
    isFiniteMeasure_bernsteinSzegoMeasure hα N
  intro k hk
  obtain ⟨d, hd⟩ : ∃ d, k + d = N := ⟨N - k, Nat.add_sub_of_le hk⟩
  induction d generalizing k with
  | zero =>
    have hEq : k = N := by omega
    subst hEq
    refine ⟨fun j hj1 _ ↦ ?_, ?_⟩
    · rw [← MeasureTheory.circlePolyInner_conj_symm,
        circlePolyInner_X_pow_algPhiStar_bernsteinSzegoMeasure hα k j]
      have hj0 : j ≠ 0 := by omega
      simp [hj0]
    · have h0 := circlePolyInner_X_pow_algPhiStar_bernsteinSzegoMeasure hα k 0
      simp only [pow_zero, ↓reduceIte] at h0
      rw [← MeasureTheory.circlePolyInner_conj_symm, h0, Complex.conj_ofReal]
  | succ d ih =>
    obtain ⟨h_orth, h_norm⟩ := ih (k + 1) (by omega) (by omega)
    have hphi_orth : ∀ j ≤ k,
        MeasureTheory.circlePolyInner (bernsteinSzegoMeasure α N) (algPhi α (k + 1)) (X ^ j) =
          0 := by
      intro j hjk
      have hstar := Polynomial.circlePolyInner_circleStar_X_pow (bernsteinSzegoMeasure α N)
        (degree_algPhi α (k + 1)).le (k := k + 1 - j) (by omega)
      rw [← algPhiStar_def, h_orth (k + 1 - j) (by omega) (by omega),
        show k + 1 - (k + 1 - j) = j by omega] at hstar
      exact (map_eq_zero (starRingEnd ℂ)).mp hstar.symm
    have hα_ne : ((1 - α k ^ 2 : ℝ) : ℂ) ≠ 0 := by
      have hlt := hα k
      exact Complex.ofReal_ne_zero.mpr (by nlinarith [(abs_lt.mp hlt).1, (abs_lt.mp hlt).2])
    have hrec : ∀ j ≤ k,
        ((1 - α k ^ 2 : ℝ) : ℂ) *
            MeasureTheory.circlePolyInner (bernsteinSzegoMeasure α N) (algPhiStar α k) (X ^ j) =
          MeasureTheory.circlePolyInner (bernsteinSzegoMeasure α N)
            (algPhiStar α (k + 1)) (X ^ j) := by
      intro j hjk
      have hinner := congrArg
        (fun p ↦ MeasureTheory.circlePolyInner (bernsteinSzegoMeasure α N) p (X ^ j))
        (algPhiStar_succ_add_mul_algPhi_succ α k)
      rw [MeasureTheory.circlePolyInner_add_left, MeasureTheory.circlePolyInner_C_mul_left,
        MeasureTheory.circlePolyInner_C_mul_left, hphi_orth j hjk, mul_zero, add_zero] at hinner
      exact hinner.symm
    refine ⟨fun j hj1 hjk ↦ ?_, ?_⟩
    · have hmul := hrec j hjk
      rw [h_orth j hj1 (by omega)] at hmul
      exact (mul_eq_zero.mp hmul).resolve_left hα_ne
    · have hmul := hrec 0 (Nat.zero_le k)
      simp only [pow_zero] at hmul
      rw [h_norm, algNormSq_succ, Complex.ofReal_mul] at hmul
      exact mul_left_cancel₀ hα_ne (by rw [hmul, mul_comm])

theorem isProbabilityMeasure_bernsteinSzegoMeasure {α : ℕ → ℝ} (hα : ∀ j, |α j| < 1) (N : ℕ) :
    IsProbabilityMeasure (bernsteinSzegoMeasure α N) := by
  have : IsFiniteMeasure (bernsteinSzegoMeasure α N) :=
    isFiniteMeasure_bernsteinSzegoMeasure hα N
  have h0 := (circlePolyInner_algPhiStar_bernsteinSzegoMeasure hα N 0 (Nat.zero_le N)).2
  simp only [algPhiStar_zero, algNormSq_zero, Complex.ofReal_one] at h0
  rw [MeasureTheory.circlePolyInner_def] at h0
  simp only [eval_one, map_one, mul_one, integral_const, Measure.real,
    Complex.real_smul, mul_one] at h0
  have hreal : (bernsteinSzegoMeasure α N Set.univ).toReal = 1 := Complex.ofReal_injective h0
  refine ⟨?_⟩
  rw [← ENNReal.ofReal_toReal (measure_ne_top (bernsteinSzegoMeasure α N) Set.univ), hreal,
    ENNReal.ofReal_one]

theorem infinite_support_bernsteinSzegoMeasure {α : ℕ → ℝ} (hα : ∀ j, |α j| < 1) (N : ℕ) :
    (bernsteinSzegoMeasure α N).support.Infinite := by
  have hcont_den : Continuous (fun z : Circle ↦ ‖(algPhiStar α N).eval (z : ℂ)‖ ^ 2) :=
    (((algPhiStar α N).continuous.comp continuous_subtype_val).norm).pow 2
  obtain ⟨z₀, _, hz₀_min⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hcont_den.continuousOn
  set δ : ℝ := ‖(algPhiStar α N).eval (z₀ : ℂ)‖ ^ 2
  have hδ_pos : 0 < δ := sq_pos_of_pos (norm_pos_iff.mpr
    (eval_algPhiStar_ne_zero_of_norm_le_one hα N (by simp)))
  let φ : ℂ → ℝ := fun z ↦ algNormSq α N / max (‖(algPhiStar α N).eval z‖ ^ 2) δ
  have hφ_cont : Continuous φ := by
    refine continuous_const.div ?_ fun z ↦ ne_of_gt (lt_of_lt_of_le hδ_pos (le_max_right _ _))
    exact (((algPhiStar α N).continuous.norm).pow 2).max continuous_const
  have hφ_eq : ∀ z ∈ Metric.sphere (0 : ℂ) 1, φ z = bernsteinSzegoDensity α N z := by
    intro z hz
    have hmin : δ ≤ ‖(algPhiStar α N).eval z‖ ^ 2 := hz₀_min (Set.mem_univ ⟨z, hz⟩)
    simp only [φ, bernsteinSzegoDensity_def, max_eq_left hmin]
  have hφ_pos : ∀ z ∈ Metric.sphere (0 : ℂ) 1, 0 < φ z := fun z hz ↦ by
    rw [hφ_eq z hz]; exact bernsteinSzegoDensity_pos hα N ⟨z, hz⟩
  have hmeas_eq : bernsteinSzegoMeasure α N = TauCeti.circleDensityMeasure φ := by
    have : IsFiniteMeasure (bernsteinSzegoMeasure α N) :=
      isFiniteMeasure_bernsteinSzegoMeasure hα N
    have : IsFiniteMeasure (TauCeti.circleDensityMeasure φ) :=
      TauCeti.isFiniteMeasure_circleDensityMeasure
        ((hφ_cont.comp (continuous_circleMap 0 1)).intervalIntegrable 0 (2 * Real.pi))
    refine measure_eq_of_forall_integral_bcf fun g ↦ ?_
    have hg : (fun z : Circle ↦ g z) = fun z : Circle ↦ extendCircle g (z : ℂ) := by
      ext z; exact (extendCircle_coe g z).symm
    rw [hg, integral_bernsteinSzegoMeasure hα N (extendCircle g),
      TauCeti.integral_circleDensityMeasure
        (hφ_cont.comp (continuous_circleMap 0 1)).aestronglyMeasurable
        (fun z hz ↦ (hφ_pos z hz).le) (extendCircle g)]
    refine Real.circleAverage_congr_sphere fun ζ hζ ↦ ?_
    rw [hφ_eq ζ (by simpa using hζ)]
  rw [hmeas_eq]
  exact MeasureTheory.infinite_support_circleDensityMeasure hφ_cont hφ_pos

/-- Identification of the first `N + 1` monic orthogonal polynomials of `bernsteinSzegoMeasure α N`.
-/
theorem opucPhi_bernsteinSzegoMeasure {α : ℕ → ℝ} (hα : ∀ j, |α j| < 1) {N k : ℕ} (hk : k ≤ N) :
    Polynomial.opucPhi (bernsteinSzegoMeasure α N) k = algPhi α k := by
  have : IsFiniteMeasure (bernsteinSzegoMeasure α N) :=
    isFiniteMeasure_bernsteinSzegoMeasure hα N
  have hsupp := infinite_support_bernsteinSzegoMeasure hα N
  obtain ⟨h_orth, _⟩ := circlePolyInner_algPhiStar_bernsteinSzegoMeasure hα N k hk
  symm
  refine Polynomial.opucPhi_unique hsupp (algPhi_monic α k) (degree_algPhi α k) fun j hj ↦ ?_
  have hstar := Polynomial.circlePolyInner_circleStar_X_pow (bernsteinSzegoMeasure α N)
    (degree_algPhi α k).le (k := k - j) (by omega)
  rw [← algPhiStar_def, h_orth (k - j) (by omega) (by omega),
    show k - (k - j) = j by omega] at hstar
  exact (map_eq_zero (starRingEnd ℂ)).mp hstar.symm

/-- Identification of the first `N` Verblunsky coefficients of `bernsteinSzegoMeasure α N`. -/
theorem simonVerblunsky_bernsteinSzegoMeasure {α : ℕ → ℝ} (hα : ∀ j, |α j| < 1) {N k : ℕ}
    (hk : k < N) :
    simonVerblunsky (bernsteinSzegoMeasure α N) k = (α k : ℂ) := by
  rw [simonVerblunsky_def, Polynomial.verblunskyAlpha_def,
    opucPhi_bernsteinSzegoMeasure hα hk, eval_zero_algPhi_succ, map_neg, neg_neg,
    Complex.conj_ofReal]

/-- Moment stabilization: for `N ≥ j`, the `j`-th moment of `bernsteinSzegoMeasure α N` is
independent of `N`. -/
theorem circlePolyInner_X_pow_one_bernsteinSzegoMeasure_eq {α : ℕ → ℝ} (hα : ∀ j, |α j| < 1)
    {j N : ℕ} (hjN : j ≤ N) :
    MeasureTheory.circlePolyInner (bernsteinSzegoMeasure α N) (X ^ j) 1 =
      MeasureTheory.circlePolyInner (bernsteinSzegoMeasure α j) (X ^ j) 1 := by
  induction j using Nat.strongRecOn generalizing N with
  | ind j ih =>
    rcases j with _ | m
    · have := isProbabilityMeasure_bernsteinSzegoMeasure hα N
      have := isProbabilityMeasure_bernsteinSzegoMeasure hα 0
      simp only [pow_zero, MeasureTheory.circlePolyInner_def, eval_one, map_one, mul_one,
        integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
    · have : IsFiniteMeasure (bernsteinSzegoMeasure α N) :=
        isFiniteMeasure_bernsteinSzegoMeasure hα N
      have : IsFiniteMeasure (bernsteinSzegoMeasure α (m + 1)) :=
        isFiniteMeasure_bernsteinSzegoMeasure hα (m + 1)
      let r : ℂ[X] := algPhi α (m + 1) - X ^ (m + 1)
      have hr_deg : r.degree < ((m + 1 : ℕ) : WithBot ℕ) := by
        refine lt_of_lt_of_le (Polynomial.degree_sub_lt_left ?_ ?_ ?_)
          (le_of_eq (degree_algPhi α (m + 1)))
        · rw [degree_algPhi, Polynomial.degree_X_pow]
        · exact (algPhi_monic α (m + 1)).ne_zero
        · rw [(algPhi_monic α (m + 1)).leadingCoeff, (Polynomial.monic_X_pow (m + 1)).leadingCoeff]
      have hr_sum : r = ∑ i ∈ Finset.range (m + 1), C (r.coeff i) * X ^ i := by
        by_cases hr0 : r = 0
        · simp [hr0]
        · rw [Polynomial.degree_eq_natDegree hr0] at hr_deg
          exact Polynomial.as_sum_range_C_mul_X_pow' r (WithBot.coe_lt_coe.mp hr_deg)
      have hX_eq : ∀ M, m + 1 ≤ M →
          MeasureTheory.circlePolyInner (bernsteinSzegoMeasure α M) (X ^ (m + 1)) 1 =
            -∑ i ∈ Finset.range (m + 1),
              r.coeff i *
                MeasureTheory.circlePolyInner (bernsteinSzegoMeasure α M) (X ^ i) 1 := by
        intro M hM
        have : IsFiniteMeasure (bernsteinSzegoMeasure α M) :=
          isFiniteMeasure_bernsteinSzegoMeasure hα M
        have hsuppM := infinite_support_bernsteinSzegoMeasure hα M
        have horth : MeasureTheory.circlePolyInner (bernsteinSzegoMeasure α M)
            (algPhi α (m + 1)) 1 = 0 := by
          rw [← opucPhi_bernsteinSzegoMeasure hα hM]
          simpa using Polynomial.opucPhi_orthog_X_pow hsuppM (m + 1) (Nat.zero_lt_succ m)
        have hsplit : algPhi α (m + 1) = X ^ (m + 1) + r := by dsimp only [r]; ring
        rw [hsplit, MeasureTheory.circlePolyInner_add_left] at horth
        have hneg : MeasureTheory.circlePolyInner (bernsteinSzegoMeasure α M) (X ^ (m + 1)) 1 =
            -MeasureTheory.circlePolyInner (bernsteinSzegoMeasure α M) r 1 :=
          eq_neg_of_add_eq_zero_left horth
        rw [hneg]
        congr 1
        conv_lhs => rw [hr_sum]
        rw [MeasureTheory.circlePolyInner_sum_left]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [MeasureTheory.circlePolyInner_C_mul_left]
      rw [hX_eq N hjN, hX_eq (m + 1) le_rfl]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_lt : i < m + 1 := Finset.mem_range.mp hi
      rw [ih i hi_lt (hi_lt.le.trans hjN), ih i hi_lt hi_lt.le]

/-! ### Section 3: Verblunsky Existence Theorem with Weak-Convergence Cluster Filter -/

private lemma circlePolyInner_eq_of_moments_eq {μ ν : Measure Circle}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {N : ℕ}
    (hmom : ∀ j ≤ N,
      MeasureTheory.circlePolyInner μ (X ^ j) 1 = MeasureTheory.circlePolyInner ν (X ^ j) 1)
    {p q : ℂ[X]} (hp : p.natDegree ≤ N) (hq : q.natDegree ≤ N) :
    MeasureTheory.circlePolyInner μ p q = MeasureTheory.circlePolyInner ν p q := by
  have hmono : ∀ a ≤ N, ∀ b ≤ N,
      MeasureTheory.circlePolyInner μ (X ^ a) (X ^ b) =
        MeasureTheory.circlePolyInner ν (X ^ a) (X ^ b) := by
    intro a ha b hb
    rcases le_total b a with hba | hab
    · have hstep : ∀ (ν : Measure Circle),
          MeasureTheory.circlePolyInner ν (X ^ a) (X ^ b) =
            MeasureTheory.circlePolyInner ν (X ^ (a - b)) 1 := fun ν ↦ by
        simpa [← pow_add, Nat.add_sub_of_le hba] using
          MeasureTheory.circlePolyInner_X_pow_mul ν b (X ^ (a - b)) 1
      rw [hstep μ, hstep ν]
      exact hmom (a - b) (by omega)
    · rw [← MeasureTheory.circlePolyInner_conj_symm μ,
        ← MeasureTheory.circlePolyInner_conj_symm ν]
      congr 1
      have hstep : ∀ (ν : Measure Circle),
          MeasureTheory.circlePolyInner ν (X ^ b) (X ^ a) =
            MeasureTheory.circlePolyInner ν (X ^ (b - a)) 1 := fun ν ↦ by
        simpa [← pow_add, Nat.add_sub_of_le hab] using
          MeasureTheory.circlePolyInner_X_pow_mul ν a (X ^ (b - a)) 1
      rw [hstep μ, hstep ν]
      exact hmom (b - a) (by omega)
  rw [Polynomial.as_sum_range_C_mul_X_pow' p (Nat.lt_succ_of_le hp),
    Polynomial.as_sum_range_C_mul_X_pow' q (Nat.lt_succ_of_le hq),
    MeasureTheory.circlePolyInner_sum_left, MeasureTheory.circlePolyInner_sum_left]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [MeasureTheory.circlePolyInner_sum_right, MeasureTheory.circlePolyInner_sum_right]
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  rw [MeasureTheory.circlePolyInner_C_mul_left, MeasureTheory.circlePolyInner_C_mul_right,
    MeasureTheory.circlePolyInner_C_mul_left, MeasureTheory.circlePolyInner_C_mul_right,
    hmono a (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha))
      b (Nat.lt_succ_iff.mp (Finset.mem_range.mp hb))]

/-- Any measure `μ` with real Verblunsky coefficients `simonVerblunsky μ k = (α k : ℂ)` has
monic orthogonal polynomials `Polynomial.opucPhi μ k = algPhi α k`. -/
theorem opucPhi_eq_algPhi_of_real_verblunsky {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) {α : ℕ → ℝ}
    (hα : ∀ k, simonVerblunsky μ k = (α k : ℂ)) (k : ℕ) :
    Polynomial.opucPhi μ k = algPhi α k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [opucPhi_succ_eq_sub_star_simonVerblunsky hsupp k, hα k, Complex.conj_ofReal,
      Polynomial.opucPhiStar_def, ih, algPhi_succ, algPhiStar_def]

/-- Verblunsky's existence theorem for real sequences `α : ℕ → ℝ` with `∀ j, |α j| < 1`
(Simon, *OPUC* Part 1, Theorem 1.7.11), retaining a weak-convergence cluster filter `l ≤ atTop`
along the even Bernstein–Szegő approximants `m ↦ bernsteinSzegoMeasure α (2 * m)`. -/
theorem exists_measure_of_real_verblunsky {α : ℕ → ℝ} (hα : ∀ j, |α j| < 1) :
    ∃ (μ : Measure Circle) (l : Filter ℕ),
      l.NeBot ∧ l ≤ atTop ∧
      IsProbabilityMeasure μ ∧
      μ.support.Infinite ∧
      IsConjInvariant μ ∧
      ((∀ j, α (2 * j) = 0) → μ.map (fun z : Circle ↦ -z) = μ) ∧
      (∀ k, simonVerblunsky μ k = (α k : ℂ)) ∧
      (∀ g : BoundedContinuousFunction Circle ℝ,
        Tendsto (fun m ↦ ∫ z, g z ∂bernsteinSzegoMeasure α (2 * m)) l (𝓝 (∫ z, g z ∂μ))) := by
  let μs : ℕ → FiniteMeasure Circle := fun m ↦
    ⟨bernsteinSzegoMeasure α (2 * m), isFiniteMeasure_bernsteinSzegoMeasure hα (2 * m)⟩
  let K : Set (FiniteMeasure Circle) := {ν : FiniteMeasure Circle | ν.mass = 1}
  have hK : IsCompact K := isCompact_setOfPred_finiteMeasure_eq_of_compactSpace Circle 1
  have hmem : ∀ m, μs m ∈ K := fun m ↦ by
    have := isProbabilityMeasure_bernsteinSzegoMeasure hα (2 * m)
    change ((bernsteinSzegoMeasure α (2 * m) Set.univ).toNNReal : ℝ≥0) = 1
    rw [measure_univ, ENNReal.toNNReal_one]
  obtain ⟨ν₀, hν₀_mem, hclust⟩ :=
    hK.exists_mapClusterPt_of_frequently (l := atTop) (Filter.Frequently.of_forall hmem)
  let l : Filter ℕ := atTop ⊓ comap μs (𝓝 ν₀)
  have hl_neBot : l.NeBot := by
    have hmap : (Filter.map μs l).NeBot := by
      rw [Filter.push_pull]
      simpa [MapClusterPt, ClusterPt, inf_comm] using hclust
    exact (Filter.map_neBot_iff μs).mp hmap
  have hl_le : l ≤ atTop := inf_le_left
  have htend : Tendsto μs l (𝓝 ν₀) := Filter.tendsto_iff_comap.mpr inf_le_right
  let μ : Measure Circle := (ν₀ : Measure Circle)
  have : IsFiniteMeasure μ := ν₀.property
  have hprob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    have hmass : (μ Set.univ).toNNReal = 1 := hν₀_mem
    rw [← ENNReal.coe_toNNReal (measure_ne_top μ Set.univ), hmass, ENNReal.coe_one]
  have hweak : ∀ g : BoundedContinuousFunction Circle ℝ,
      Tendsto (fun m ↦ ∫ z, g z ∂bernsteinSzegoMeasure α (2 * m)) l (𝓝 (∫ z, g z ∂μ)) :=
    (FiniteMeasure.tendsto_iff_forall_integral_tendsto).mp htend
  have hconj : IsConjInvariant μ := by
    have : IsFiniteMeasure (μ.map Inv.inv) := Measure.isFiniteMeasure_map _ _
    rw [isConjInvariant_def]
    refine measure_eq_of_forall_integral_bcf fun g ↦ ?_
    rw [integral_map continuous_inv.aemeasurable g.continuous.aestronglyMeasurable]
    let g' : BoundedContinuousFunction Circle ℝ :=
      BoundedContinuousFunction.mkOfCompact (g.toContinuousMap.comp ⟨Inv.inv, continuous_inv⟩)
    have h1 := hweak g'
    have h2 := hweak g
    have heq_m : ∀ m, ∫ z, g' z ∂bernsteinSzegoMeasure α (2 * m) =
        ∫ z, g z ∂bernsteinSzegoMeasure α (2 * m) := fun m ↦ by
      have := isFiniteMeasure_bernsteinSzegoMeasure hα (2 * m)
      have hinv := isConjInvariant_bernsteinSzegoMeasure hα (2 * m)
      rw [isConjInvariant_def] at hinv
      calc
        ∫ z, g' z ∂bernsteinSzegoMeasure α (2 * m)
          = ∫ z, g z⁻¹ ∂bernsteinSzegoMeasure α (2 * m) := rfl
        _ = ∫ z, g z ∂(bernsteinSzegoMeasure α (2 * m)).map Inv.inv :=
          (integral_map continuous_inv.aemeasurable g.continuous.aestronglyMeasurable).symm
        _ = ∫ z, g z ∂bernsteinSzegoMeasure α (2 * m) := by rw [hinv]
    simp_rw [heq_m] at h1
    exact tendsto_nhds_unique h1 h2
  have hneg : (∀ j, α (2 * j) = 0) → μ.map (fun z : Circle ↦ -z) = μ := by
    intro heven
    have : IsFiniteMeasure (μ.map (fun z : Circle ↦ -z)) := Measure.isFiniteMeasure_map _ _
    refine measure_eq_of_forall_integral_bcf fun g ↦ ?_
    rw [integral_map continuous_neg.aemeasurable g.continuous.aestronglyMeasurable]
    let g' : BoundedContinuousFunction Circle ℝ :=
      BoundedContinuousFunction.mkOfCompact
        (g.toContinuousMap.comp ⟨fun z : Circle ↦ -z, continuous_neg⟩)
    have h1 := hweak g'
    have h2 := hweak g
    have heq_m : ∀ m, ∫ z, g' z ∂bernsteinSzegoMeasure α (2 * m) =
        ∫ z, g z ∂bernsteinSzegoMeasure α (2 * m) := fun m ↦ by
      have := isFiniteMeasure_bernsteinSzegoMeasure hα (2 * m)
      have hinv := map_neg_bernsteinSzegoMeasure_two_mul hα heven m
      calc
        ∫ z, g' z ∂bernsteinSzegoMeasure α (2 * m)
          = ∫ z, g (-z) ∂bernsteinSzegoMeasure α (2 * m) := rfl
        _ = ∫ z, g z ∂(bernsteinSzegoMeasure α (2 * m)).map (fun z : Circle ↦ -z) :=
          (integral_map continuous_neg.aemeasurable g.continuous.aestronglyMeasurable).symm
        _ = ∫ z, g z ∂bernsteinSzegoMeasure α (2 * m) := by rw [hinv]
    simp_rw [heq_m] at h1
    exact tendsto_nhds_unique h1 h2
  have hmom : ∀ j : ℕ,
      MeasureTheory.circlePolyInner μ (X ^ j) 1 =
        MeasureTheory.circlePolyInner (bernsteinSzegoMeasure α j) (X ^ j) 1 := by
    intro j
    let gRe : BoundedContinuousFunction Circle ℝ :=
      BoundedContinuousFunction.mkOfCompact
        ⟨fun z : Circle ↦ ((z : ℂ) ^ j).re,
          Complex.continuous_re.comp ((continuous_subtype_val).pow j)⟩
    let gIm : BoundedContinuousFunction Circle ℝ :=
      BoundedContinuousFunction.mkOfCompact
        ⟨fun z : Circle ↦ ((z : ℂ) ^ j).im,
          Complex.continuous_im.comp ((continuous_subtype_val).pow j)⟩
    have hint_re : ∀ (ν : Measure Circle) [IsFiniteMeasure ν],
        (MeasureTheory.circlePolyInner ν (X ^ j) 1).re = ∫ z, gRe z ∂ν := fun ν _ ↦ by
      rw [MeasureTheory.circlePolyInner_def]
      have h := Complex.reCLM.integral_comp_comm
        (MeasureTheory.integrable_mul_star_eval_circle ν (X ^ j) 1)
      simpa [gRe] using h.symm
    have hint_im : ∀ (ν : Measure Circle) [IsFiniteMeasure ν],
        (MeasureTheory.circlePolyInner ν (X ^ j) 1).im = ∫ z, gIm z ∂ν := fun ν _ ↦ by
      rw [MeasureTheory.circlePolyInner_def]
      have h := Complex.imCLM.integral_comp_comm
        (MeasureTheory.integrable_mul_star_eval_circle ν (X ^ j) 1)
      simpa [gIm] using h.symm
    have hev : ∀ᶠ m in l, j ≤ 2 * m := hl_le (Filter.eventually_atTop.mpr ⟨j, fun m hm ↦ by omega⟩)
    have hre_ev : (fun m ↦ ∫ z, gRe z ∂bernsteinSzegoMeasure α (2 * m)) =ᶠ[l]
        fun _ ↦ (MeasureTheory.circlePolyInner (bernsteinSzegoMeasure α j) (X ^ j) 1).re := by
      filter_upwards [hev] with m hm
      have := isFiniteMeasure_bernsteinSzegoMeasure hα (2 * m)
      rw [← hint_re, circlePolyInner_X_pow_one_bernsteinSzegoMeasure_eq hα hm]
    have him_ev : (fun m ↦ ∫ z, gIm z ∂bernsteinSzegoMeasure α (2 * m)) =ᶠ[l]
        fun _ ↦ (MeasureTheory.circlePolyInner (bernsteinSzegoMeasure α j) (X ^ j) 1).im := by
      filter_upwards [hev] with m hm
      have := isFiniteMeasure_bernsteinSzegoMeasure hα (2 * m)
      rw [← hint_im, circlePolyInner_X_pow_one_bernsteinSzegoMeasure_eq hα hm]
    apply Complex.ext
    · rw [hint_re μ]
      exact tendsto_nhds_unique (hweak gRe) (tendsto_const_nhds.congr' hre_ev.symm)
    · rw [hint_im μ]
      exact tendsto_nhds_unique (hweak gIm) (tendsto_const_nhds.congr' him_ev.symm)
  have hinner_eq : ∀ (N : ℕ) {p q : ℂ[X]}, p.natDegree ≤ N → q.natDegree ≤ N →
      MeasureTheory.circlePolyInner μ p q =
        MeasureTheory.circlePolyInner (bernsteinSzegoMeasure α N) p q := by
    intro N p q hp hq
    have := isFiniteMeasure_bernsteinSzegoMeasure hα N
    refine circlePolyInner_eq_of_moments_eq (N := N) (fun j hj ↦ ?_) hp hq
    rw [hmom j, circlePolyInner_X_pow_one_bernsteinSzegoMeasure_eq hα hj]
  have hsupp : μ.support.Infinite := by
    intro hfin
    let s : Finset Circle := hfin.toFinset
    let p : ℂ[X] := ∏ a ∈ s, (X - C (a : ℂ))
    have hp_monic : p.Monic :=
      Polynomial.monic_prod_of_monic _ _ fun a _ ↦ Polynomial.monic_X_sub_C _
    have hp_ne : p ≠ 0 := hp_monic.ne_zero
    have hp_zero_ae : ∀ᵐ z : Circle ∂μ, p.eval (z : ℂ) * starRingEnd ℂ (p.eval (z : ℂ)) = 0 := by
      have hcompl : μ μ.supportᶜ = 0 := Measure.measure_compl_support
      filter_upwards [ae_iff.mpr hcompl] with z hz
      have hzs : z ∈ s := hfin.mem_toFinset.mpr (by simpa using hz)
      have heval0 : p.eval (z : ℂ) = 0 := by
        dsimp only [p]
        rw [Polynomial.eval_prod]
        exact Finset.prod_eq_zero hzs (by simp)
      simp [heval0]
    have hinner0 : MeasureTheory.circlePolyInner μ p p = 0 := by
      rw [MeasureTheory.circlePolyInner_def, integral_eq_zero_of_ae hp_zero_ae]
    have hpos : MeasureTheory.circlePolyInner (bernsteinSzegoMeasure α p.natDegree) p p ≠ 0 := by
      have := isFiniteMeasure_bernsteinSzegoMeasure hα p.natDegree
      exact (MeasureTheory.circlePolyInner_self_eq_zero_iff
        (infinite_support_bernsteinSzegoMeasure hα p.natDegree) p).not.mpr hp_ne
    exact hpos ((hinner_eq p.natDegree le_rfl le_rfl).symm.trans hinner0)
  have hverb : ∀ k, simonVerblunsky μ k = (α k : ℂ) := by
    intro k
    have hopuc : Polynomial.opucPhi μ (k + 1) = algPhi α (k + 1) := by
      symm
      refine Polynomial.opucPhi_unique hsupp (algPhi_monic α (k + 1)) (degree_algPhi α (k + 1))
        fun j hj ↦ ?_
      have := isFiniteMeasure_bernsteinSzegoMeasure hα (k + 1)
      rw [hinner_eq (k + 1) (by rw [natDegree_algPhi]) (by rw [Polynomial.natDegree_X_pow]; omega),
        ← opucPhi_bernsteinSzegoMeasure hα le_rfl]
      exact Polynomial.opucPhi_orthog_X_pow (infinite_support_bernsteinSzegoMeasure hα (k + 1))
        (k + 1) hj
    rw [simonVerblunsky_def, Polynomial.verblunskyAlpha_def, hopuc, eval_zero_algPhi_succ,
      map_neg, neg_neg, Complex.conj_ofReal]
  exact ⟨μ, l, hl_neBot, hl_le, hprob, hsupp, hconj, hneg, hverb, hweak⟩

end Papers.arxiv_1009_1631
