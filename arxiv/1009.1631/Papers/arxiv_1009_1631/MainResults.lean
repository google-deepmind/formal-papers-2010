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

public import Papers.arxiv_1009_1631.SzegoMapping
public import Papers.arxiv_1009_1631.PointMassFormula
public import Papers.arxiv_1009_1631.AsymptoticLemma

import Mathlib.Analysis.PSeries

/-!
# Section 1, Section 3, and Section 4 Finale: Main Theorem and Recursion Coefficient Perturbation

This module formalizes the remaining claims of Section 1, Section 3 ("Outline of the Proof"), and
Section 4 ("The Proof") of Manwah Lilian Wong, *Point mass insertion on the real line and
non-exponential perturbation of the recursion coefficients* (`arXiv:1009.1631v1`):

* **Section 1.3 Three-Term Recurrence Relation (Equation (1.5), line 97)**:
  - `oprlNormPoly_three_term_recursion` deriving the normalized Jacobi three-term recurrence
    `x p_n(x) = a_{n+1} p_{n+1}(x) + b_{n+1} p_n(x) + a_n p_{n-1}(x)` from the monic recurrence.
* **Section 3 & Section 4 Parameter Choice and Unperturbed Asymptotics (Equations (3.1)–(3.3),
  (4.10)–(4.11), `\label{eqn1a}`, `\label{eqn2a}`, `\label{ychoice}`, `\label{e10}`)**:
  - Scaling parameter `scalingParam x₀ = 4 / |x₀|` (`y / 2 = 2 / |x₀|`, Equation (3.3),
    `\label{ychoice}`), limiting Verblunsky parameter `tauInfty y = -√(1 - (y / 2)²)`
    (Equation (4.10), `\label{e10}`), model sequence `modelTau τInf k₀`
    (`τ_k = τ_∞ - 1 / √k` for `k ≥ k₀`, Equation (4.11)), and two-periodic Verblunsky sequence
    `twoPeriodicVerblunsky τ` (`0, τ_0, 0, τ_1, ...`, Equation (4.7), `\label{eqn2}`).
  - Proof that the unperturbed recursion coefficients `a_{n+1}(dγ₀)` and `b_{n+1}(dγ₀)` satisfy
    `a_n(dγ₀) ↗ 1`, `b_n(dγ₀) = 0`, and `∑_n |a_n(dγ₀) - 1|² = ∞` (Equations (3.1)–(3.2),
    `\label{eqn1a}`, `\label{eqn2a}`).
* **Section 3 & Section 4 Measure Diagram (Equations (1.6), (3.7), (4.56), `\label{addx0}`)**:
  - `szegoMap_circlePointMassMeasure_one` (`Sz((1 - β) dμ_y + β δ_1) = (1 - β) Sz(dμ_y) + β δ_2`,
    Equation (4.56)) and `szegoMap_circlePointMassMeasure_neg_one` (Case 2, `z = -1`).
  - Section 3.2 rotation by `π` (`z ↦ -z`) symmetry `map_neg_circlePointMassMeasure_one`.
  - Scaling composition `realScaleMeasure_realPointMassMeasure_two` (`x₀ > 2`, Case 1) and
    `realScaleMeasure_realPointMassMeasure_neg_two` (`x₀ < -2`, Case 2) recovering
    `dγ̃ = (1 - β) dγ₀ + β δ_{x₀}` (Equation (1.6), `\label{addx0}`, and Diagram (3.7)).
* **Measure-Level Lemma 4.1 (TeX label `lemma1`) and Section 4 Finale (Equations (3.4)–(3.5) and
  (4.70), (4.73), (4.74), lines 217–218 and 631–653)**:
  - Bridge connecting `pointMassDelta μ_y β 1 n` and
    `simonVerblunsky (circlePointMassMeasure μ_y β 1) n`
    to `deltaOne τ β n` and `perturbedVerblunsky τ β n`.
  - Asymptotic expansions of `b_{n+1}(dγ̃_y)` (Equation (4.70)), `a_{n+1}(dγ̃_y)² - a_{n+1}(dγ_y)²`
    (Equation (4.73)), `a_{n+1}(dγ̃)² - a_{n+1}(dγ₀)²` (Equation (4.74)), and
    `a_{n+1}(dγ̃) - a_{n+1}(dγ₀) = C_{x₀} / n^{3/2} + o(1 / n^{3/2})`,
    `b_{n+1}(dγ̃) - b_{n+1}(dγ₀) = D_{x₀} / n^{3/2} + o(1 / n^{3/2})` (Equations (3.4)–(3.5))
    with explicit nonzero constants `C_{x₀} = -2 / y² = -x₀² / 8 ≠ 0` and
    `D_{x₀} = -2 / y = -|x₀| / 2 ≠ 0`.
* **Theorem 1.1 (`\label{addx0}`, lines 102–107)**:
  - `not_exponential_decay_of_tendsto_rpow_three_halves` and headline theorems
    `main_theorem_non_exponential_perturbation` and
    `main_theorem_measure_non_exponential_perturbation`.
-/

public section
noncomputable section

namespace Papers.arxiv_1009_1631

open Finset Filter MeasureTheory Polynomial
open scoped ComplexConjugate Topology

/-! ### Section 1.3: Normalized Three-Term Recurrence Relation (Equation (1.5)) -/

/-- Normalized Jacobi three-term recurrence relation on `ℝ` (Equation (1.5), line 97):
if the monic orthogonal polynomials `P : ℕ → ℝ[X]` satisfy the monic three-term recurrence
`X * P n = P (n + 1) + C (b_{n+1}) * P n + C (a_n²) * P_{n-1}`, then the normalized orthogonal
polynomials `p_n = oprlNormPoly γ P n` satisfy
`X * p_n = C (a_{n+1}) * p_{n+1} + C (b_{n+1}) * p_n + C (a_n) * p_{n-1}`. -/
theorem oprlNormPoly_three_term_recursion {γ : Measure ℝ} {P : ℕ → ℝ[X]}
    (hP : IsMonicOPRL γ P) (n : ℕ)
    (hmonic_rec :
      X * P n =
        P (n + 1) + C (oprlRecB γ P (n + 1)) * P n +
          C (oprlRecA γ P n ^ 2) * (if n = 0 then 0 else P (n - 1))) :
    X * oprlNormPoly γ P n =
      C (oprlRecA γ P (n + 1)) * oprlNormPoly γ P (n + 1) +
        C (oprlRecB γ P (n + 1)) * oprlNormPoly γ P n +
        C (oprlRecA γ P n) * (if n = 0 then 0 else oprlNormPoly γ P (n - 1)) := by
  have hn_pos : 0 < oprlNormSq γ P n := by rw [oprlNormSq_def]; exact hP.normSq_pos n
  have hn1_pos : 0 < oprlNormSq γ P (n + 1) := by rw [oprlNormSq_def]; exact hP.normSq_pos (n + 1)
  have hsn_ne : Real.sqrt (oprlNormSq γ P n) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
  have hsn1_ne : Real.sqrt (oprlNormSq γ P (n + 1)) ≠ 0 := (Real.sqrt_pos.mpr hn1_pos).ne'
  have hA_succ :
      oprlRecA γ P (n + 1) * (Real.sqrt (oprlNormSq γ P (n + 1)))⁻¹ =
        (Real.sqrt (oprlNormSq γ P n))⁻¹ := by
    rw [oprlRecA_succ, Real.sqrt_div hn1_pos.le, div_eq_mul_inv,
      mul_right_comm, mul_inv_cancel₀ hsn1_ne, one_mul]
  have hlhs :
      X * oprlNormPoly γ P n =
        C (Real.sqrt (oprlNormSq γ P n))⁻¹ * (X * P n) := by
    rw [oprlNormPoly_def]; ring
  rw [hlhs, hmonic_rec, mul_add, mul_add]
  congr 1
  · congr 1
    · rw [oprlNormPoly_def, ← mul_assoc, ← C_mul, hA_succ]
    · rw [oprlNormPoly_def, ← mul_assoc, ← C_mul,
        mul_comm (Real.sqrt (oprlNormSq γ P n))⁻¹ (oprlRecB γ P (n + 1)), C_mul, mul_assoc]
  · rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp only [hn, ↓reduceIte]
      have hn_sub : n = (n - 1) + 1 := by omega
      have hprev_pos : 0 < oprlNormSq γ P (n - 1) := by
        rw [oprlNormSq_def]; exact hP.normSq_pos (n - 1)
      have hsprev_ne : Real.sqrt (oprlNormSq γ P (n - 1)) ≠ 0 :=
        (Real.sqrt_pos.mpr hprev_pos).ne'
      have hA_curr :
          (Real.sqrt (oprlNormSq γ P n))⁻¹ * oprlRecA γ P n ^ 2 =
            oprlRecA γ P n * (Real.sqrt (oprlNormSq γ P (n - 1)))⁻¹ := by
        have hA_def :
            oprlRecA γ P n = Real.sqrt (oprlNormSq γ P n) / Real.sqrt (oprlNormSq γ P (n - 1)) := by
          have h1 : oprlRecA γ P n = Real.sqrt (oprlNormSq γ P n / oprlNormSq γ P (n - 1)) := by
            conv_lhs => rw [hn_sub, oprlRecA_succ]
            rw [← hn_sub]
          rw [h1, Real.sqrt_div hn_pos.le]
        rw [sq, hA_def]
        field_simp [hsn_ne, hsprev_ne]
      rw [oprlNormPoly_def, ← mul_assoc, ← C_mul, ← mul_assoc, ← C_mul, hA_curr]

/-! ### Section 3 & Section 4: Measure Diagram (Szegő Map, Point Mass, and Scaling) -/

/-- Measure-level bridge for `opucCDKernelDiag` at `z = 1` when `μ_y` has two-periodic real
Verblunsky coefficients `0, τ_0, 0, τ_1, ...` (Equation (4.7), `\label{eqn2}`):
`K_n(1, 1) = knOne τ n`. -/
theorem opucCDKernelDiag_one_eq_knOne {μ : Measure Circle} [IsProbabilityMeasure μ]
    (hsupp : μ.support.Infinite) {τ : ℕ → ℝ}
    (h_even : ∀ j, simonVerblunsky μ (2 * j) = 0)
    (h_odd : ∀ j, simonVerblunsky μ (2 * j + 1) = (τ j : ℂ)) (n : ℕ) :
    opucCDKernelDiag μ n 1 = knOne τ n := by
  rw [opucCDKernelDiag_def, knOne_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [(eval_one_opucNormPoly_eq_vpOne hsupp h_even h_odd j).1, Complex.norm_real,
    Real.norm_eq_abs, sq_abs]

/-- Measure-level bridge for `pointMassDelta` at `z = 1` when `μ_y` has two-periodic real
Verblunsky coefficients `0, τ_0, 0, τ_1, ...` (Equation (4.7), `\label{eqn2}`):
`pointMassDelta μ_y β 1 n = (deltaOne τ β n : ℂ)`. -/
theorem pointMassDelta_one_eq_coe_deltaOne {μ : Measure Circle} [IsProbabilityMeasure μ]
    (hsupp : μ.support.Infinite) {τ : ℕ → ℝ}
    (h_even : ∀ j, simonVerblunsky μ (2 * j) = 0)
    (h_odd : ∀ j, simonVerblunsky μ (2 * j + 1) = (τ j : ℂ)) (β : ℝ) (n : ℕ) :
    pointMassDelta μ β 1 n = (deltaOne τ β n : ℂ) := by
  rw [pointMassDelta_def, deltaOne_def, lemma1A_def, lemma1B_def,
    opucCDKernelDiag_one_eq_knOne hsupp h_even h_odd n,
    (eval_one_opucNormPoly_eq_vpOne hsupp h_even h_odd (n + 1)).1,
    (eval_one_opucNormPoly_eq_vpOne hsupp h_even h_odd n).2,
    Complex.conj_ofReal]
  have hnorm :
      Real.sqrt (1 - ‖simonVerblunsky μ n‖ ^ 2) =
        if Even n then 1 else Real.sqrt (1 - τ (n / 2) ^ 2) := by
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · have hev : Even (2 * m) := even_two_mul m
      simp [hev, h_even m]
    · have hod : ¬ Even (2 * m + 1) := Nat.not_even_bit1 m
      have hdiv : (2 * m + 1) / 2 = m := by omega
      simp [hod, hdiv, h_odd m, Complex.norm_real, sq_abs]
  rw [hnorm]
  push_cast
  ring

/-- Two-periodic Verblunsky sequence `0, τ_0, 0, τ_1, 0, τ_2, ...` from Equation (4.7)
(`\label{eqn2}`, line 289). -/
def twoPeriodicVerblunsky (τ : ℕ → ℝ) (n : ℕ) : ℝ :=
  if Even n then 0 else τ (n / 2)

theorem twoPeriodicVerblunsky_def (τ : ℕ → ℝ) (n : ℕ) :
    twoPeriodicVerblunsky τ n = if Even n then 0 else τ (n / 2) := by rfl

@[simp]
theorem twoPeriodicVerblunsky_even (τ : ℕ → ℝ) (m : ℕ) :
    twoPeriodicVerblunsky τ (2 * m) = 0 := by
  simp [twoPeriodicVerblunsky_def]

@[simp]
theorem twoPeriodicVerblunsky_odd (τ : ℕ → ℝ) (m : ℕ) :
    twoPeriodicVerblunsky τ (2 * m + 1) = τ m := by
  have hod : ¬ Even (2 * m + 1) := Nat.not_even_bit1 m
  have hdiv : (2 * m + 1) / 2 = m := by omega
  simp [twoPeriodicVerblunsky_def, hod, hdiv]

/-- The point-mass-perturbed Verblunsky coefficient sequence `α_n(dμ̃_y) = α_n(dμ_y) + Δ_n(1)`
from Lemma 4.1 (Equations (2.11) and (4.15), lines 175 and 326). -/
def perturbedVerblunsky (τ : ℕ → ℝ) (β : ℝ) (n : ℕ) : ℝ :=
  twoPeriodicVerblunsky τ n + deltaOne τ β n

theorem perturbedVerblunsky_def (τ : ℕ → ℝ) (β : ℝ) (n : ℕ) :
    perturbedVerblunsky τ β n = twoPeriodicVerblunsky τ n + deltaOne τ β n := by rfl

@[simp]
theorem perturbedVerblunsky_even (τ : ℕ → ℝ) (β : ℝ) (m : ℕ) :
    perturbedVerblunsky τ β (2 * m) = deltaOne τ β (2 * m) := by
  simp [perturbedVerblunsky_def]

@[simp]
theorem perturbedVerblunsky_odd (τ : ℕ → ℝ) (β : ℝ) (m : ℕ) :
    perturbedVerblunsky τ β (2 * m + 1) = τ m + deltaOne τ β (2 * m + 1) := by
  simp [perturbedVerblunsky_def]

/-- **Lemma 4.1 Measure-Level Verblunsky Formula (`\label{lemma1}`, Equation (4.15),
lines 326–330)**:
For `dμ̃_y = circlePointMassMeasure μ_y β 1` (`0 < β < 1`), the `n`-th Verblunsky coefficient is
`simonVerblunsky (circlePointMassMeasure μ_y β 1) n = (perturbedVerblunsky τ β n : ℂ)`. -/
theorem simonVerblunsky_circlePointMassMeasure_one_twoPeriodic {μ : Measure Circle}
    [IsProbabilityMeasure μ] (hsupp : μ.support.Infinite) {τ : ℕ → ℝ}
    (h_even : ∀ j, simonVerblunsky μ (2 * j) = 0)
    (h_odd : ∀ j, simonVerblunsky μ (2 * j + 1) = (τ j : ℂ))
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (n : ℕ) :
    simonVerblunsky (circlePointMassMeasure μ β 1) n =
      (perturbedVerblunsky τ β n : ℂ) := by
  rw [simonVerblunsky_circlePointMassMeasure hsupp hβ0 hβ1 1 n,
    Circle.coe_one, pointMassDelta_one_eq_coe_deltaOne hsupp h_even h_odd β n,
    perturbedVerblunsky_def, Complex.ofReal_add]
  congr 1
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · simp [h_even m]
  · simp [h_odd m]

private lemma map_smul_add_smul_dirac {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (c₁ c₂ : ENNReal) (a : α) {f : α → β} (hf : Measurable f) :
    (c₁ • μ + c₂ • Measure.dirac a).map f = c₁ • μ.map f + c₂ • Measure.dirac (f a) := by
  rw [Measure.map_add _ _ hf, Measure.map_smul, Measure.map_smul, Measure.map_dirac' hf a]
  · exact hf.aemeasurable
  · exact hf.aemeasurable

/-- **Section 4, Equation (4.56) (line 618)**:
Applying the Szegő map `szegoMap` to the point-mass-perturbed circle measure
`dμ̃_y = (1 - β) dμ_y + β δ_1` yields the point-mass-perturbed real measure
`dγ̃_y = (1 - β) Sz(dμ_y) + β δ_2`. -/
theorem szegoMap_circlePointMassMeasure_one (μ : Measure Circle) (β : ℝ) :
    szegoMap (circlePointMassMeasure μ β 1) =
      realPointMassMeasure (szegoMap μ) β 2 := by
  rw [szegoMap_def, circlePointMassMeasure_def, realPointMassMeasure_def,
    map_smul_add_smul_dirac _ _ _ _ continuous_szegoProj.measurable,
    ← szegoMap_def, szegoProj_one]

/-- Case 2 counterpart of Equation (4.56) (Section 3.2, line 221):
Applying `szegoMap` to `(1 - β) dμ_y + β δ_{-1}` yields `(1 - β) Sz(dμ_y) + β δ_{-2}`. -/
theorem szegoMap_circlePointMassMeasure_neg_one (μ : Measure Circle) (β : ℝ) :
    szegoMap (circlePointMassMeasure μ β (-1)) =
      realPointMassMeasure (szegoMap μ) β (-2) := by
  rw [szegoMap_def, circlePointMassMeasure_def, realPointMassMeasure_def,
    map_smul_add_smul_dirac _ _ _ _ continuous_szegoProj.measurable,
    ← szegoMap_def, szegoProj_neg_one]

/-- **Section 3.2 Rotation Symmetry (lines 221–225)**:
If `μ` is invariant under rotation by `π` (`z ↦ -z`), then rotating the point-mass-perturbed
measure `circlePointMassMeasure μ β 1` by `π` yields `circlePointMassMeasure μ β (-1)`. -/
theorem map_neg_circlePointMassMeasure_one {μ : Measure Circle}
    (hrot : μ.map (fun z : Circle ↦ -z) = μ) (β : ℝ) :
    (circlePointMassMeasure μ β 1).map (fun z : Circle ↦ -z) =
      circlePointMassMeasure μ β (-1) := by
  rw [circlePointMassMeasure_def, circlePointMassMeasure_def,
    map_smul_add_smul_dirac _ _ _ _ continuous_neg.measurable, hrot]

/-- Conjugate invariance is preserved under point mass insertion at `z = 1` (`1⁻¹ = 1`). -/
theorem isConjInvariant_circlePointMassMeasure_one {μ : Measure Circle}
    (hconj : IsConjInvariant μ) (β : ℝ) :
    IsConjInvariant (circlePointMassMeasure μ β 1) := by
  rw [isConjInvariant_def] at hconj ⊢
  rw [circlePointMassMeasure_def,
    map_smul_add_smul_dirac _ _ _ _ continuous_inv.measurable, hconj, inv_one]

/-- Conjugate invariance is preserved under point mass insertion at `z = -1` (`(-1)⁻¹ = -1`). -/
theorem isConjInvariant_circlePointMassMeasure_neg_one {μ : Measure Circle}
    (hconj : IsConjInvariant μ) (β : ℝ) :
    IsConjInvariant (circlePointMassMeasure μ β (-1)) := by
  have hinv_neg_one : (-1 : Circle)⁻¹ = -1 := by ext; simp
  rw [isConjInvariant_def] at hconj ⊢
  rw [circlePointMassMeasure_def,
    map_smul_add_smul_dirac _ _ _ _ continuous_inv.measurable, hconj, hinv_neg_one]

/-- Composition of linear scalings on `ℝ`: scaling by `y / 2` followed by `(4 / y) / 2 = 2 / y`
recovers the original measure `γ₀` (Diagram (3.7), lines 228–230). -/
theorem realScaleMeasure_inv (γ₀ : Measure ℝ) {y : ℝ} (hy : y ≠ 0) :
    realScaleMeasure (realScaleMeasure γ₀ y) (4 / y) = γ₀ := by
  have hm1 : Measurable (fun x : ℝ ↦ (y / 2) * x) :=
    (continuous_const.mul continuous_id).measurable
  have hm2 : Measurable (fun x : ℝ ↦ ((4 / y) / 2) * x) :=
    (continuous_const.mul continuous_id).measurable
  rw [realScaleMeasure_def, realScaleMeasure_def, Measure.map_map hm2 hm1]
  have hcomp : ((fun x : ℝ ↦ ((4 / y) / 2) * x) ∘ fun x : ℝ ↦ (y / 2) * x) = id := by
    ext x
    dsimp
    field_simp [hy]
    ring
  rw [hcomp, Measure.map_id]

/-- The scaling parameter `y = 4 / |x₀|` from Equation (3.3) (`\label{ychoice}`, line 211):
`y / 2 = 2 / |x₀|`. -/
def scalingParam (x₀ : ℝ) : ℝ :=
  4 / |x₀|

theorem scalingParam_def (x₀ : ℝ) : scalingParam x₀ = 4 / |x₀| := by rfl

/-- Equation (3.3) (`\label{ychoice}`, line 211): `scalingParam x₀ / 2 = 2 / |x₀|`. -/
theorem scalingParam_div_two (x₀ : ℝ) : scalingParam x₀ / 2 = 2 / |x₀| := by
  rw [scalingParam_def]; ring

/-- For `x₀ ∈ ℝ \ [-2, 2]` (`2 < |x₀|`), `0 < scalingParam x₀` and `scalingParam x₀ < 2`. -/
theorem scalingParam_mem_Ioo {x₀ : ℝ} (hx₀ : 2 < |x₀|) :
    0 < scalingParam x₀ ∧ scalingParam x₀ < 2 := by
  have habs_pos : 0 < |x₀| := by linarith
  rw [scalingParam_def]
  refine ⟨by positivity, ?_⟩
  rw [div_lt_iff₀ habs_pos]
  linarith

/-- **Diagram (3.7) & Equation (1.6) (`\label{addx0}`, Case 1: `x₀ > 2`, lines 207–213 & 228)**:
When `x₀ > 2` and `y = scalingParam x₀ = 4 / x₀`, scaling the perturbed measure
`dγ̃_y = (1 - β) dγ_y + β δ_2` (where `dγ_y = realScaleMeasure γ₀ y`) by `4 / y` yields
`dγ̃ = (1 - β) dγ₀ + β δ_{x₀}`. -/
theorem realScaleMeasure_realPointMassMeasure_two (γ₀ : Measure ℝ) {x₀ : ℝ} (hx₀ : 2 < x₀)
    (β : ℝ) :
    let y := scalingParam x₀
    realScaleMeasure (realPointMassMeasure (realScaleMeasure γ₀ y) β 2) (4 / y) =
      realPointMassMeasure γ₀ β x₀ := by
  intro y
  have hx₀_pos : 0 < x₀ := by linarith
  have hy_eq : y = 4 / x₀ := by
    dsimp [y]
    rw [scalingParam_def, abs_of_pos hx₀_pos]
  have hy_ne : y ≠ 0 := by rw [hy_eq]; positivity
  have hm : Measurable (fun x : ℝ ↦ ((4 / y) / 2) * x) :=
    (continuous_const.mul continuous_id).measurable
  rw [realPointMassMeasure_def, realPointMassMeasure_def, realScaleMeasure_def,
    map_smul_add_smul_dirac _ _ _ _ hm,
    ← realScaleMeasure_def, realScaleMeasure_inv γ₀ hy_ne]
  congr 2
  rw [hy_eq]
  field_simp [hx₀_pos.ne']

/-- **Diagram (3.7) & Equation (1.6) (`\label{addx0}`, Case 2: `x₀ < -2`, lines 221–231)**:
When `x₀ < -2` and `y = scalingParam x₀ = -4 / x₀`, scaling the perturbed measure
`dγ̃_y = (1 - β) dγ_y + β δ_{-2}` (where `dγ_y = realScaleMeasure γ₀ y`) by `4 / y` yields
`dγ̃ = (1 - β) dγ₀ + β δ_{x₀}`. -/
theorem realScaleMeasure_realPointMassMeasure_neg_two (γ₀ : Measure ℝ) {x₀ : ℝ} (hx₀ : x₀ < -2)
    (β : ℝ) :
    let y := scalingParam x₀
    realScaleMeasure (realPointMassMeasure (realScaleMeasure γ₀ y) β (-2)) (4 / y) =
      realPointMassMeasure γ₀ β x₀ := by
  intro y
  have hx₀_neg : x₀ < 0 := by linarith
  have hy_eq : y = -4 / x₀ := by
    dsimp [y]
    rw [scalingParam_def, abs_of_neg hx₀_neg]
    ring
  have hy_ne : y ≠ 0 := by
    rw [hy_eq]
    exact div_ne_zero (by norm_num) hx₀_neg.ne
  have hm : Measurable (fun x : ℝ ↦ ((4 / y) / 2) * x) :=
    (continuous_const.mul continuous_id).measurable
  rw [realPointMassMeasure_def, realPointMassMeasure_def, realScaleMeasure_def,
    map_smul_add_smul_dirac _ _ _ _ hm,
    ← realScaleMeasure_def, realScaleMeasure_inv γ₀ hy_ne]
  congr 2
  rw [hy_eq]
  field_simp [hx₀_neg.ne]

/-! ### Section 3.1 & Section 4: Choice of `τ_∞` and `τ_k`, and Unperturbed Properties -/

/-- The limiting odd Verblunsky coefficient `τ_∞ = -√(1 - (y / 2)²)` from Equation (4.10)
(`\label{e10}`, line 306). -/
def tauInfty (y : ℝ) : ℝ :=
  -Real.sqrt (1 - (y / 2) ^ 2)

theorem tauInfty_def (y : ℝ) : tauInfty y = -Real.sqrt (1 - (y / 2) ^ 2) := by rfl

/-- For `0 < y < 2`, `-1 < tauInfty y < 0` and `1 - tauInfty y ^ 2 = (y / 2) ^ 2`
(Equation (4.10), `\label{e10}`, line 306). -/
theorem tauInfty_bounds_and_sq {y : ℝ} (hy0 : 0 < y) (hy2 : y < 2) :
    (-1 < tauInfty y ∧ tauInfty y < 0) ∧ 1 - tauInfty y ^ 2 = (y / 2) ^ 2 := by
  have hy_sq_pos : 0 < (y / 2) ^ 2 := by positivity
  have hy_sq_lt : (y / 2) ^ 2 < 1 := by nlinarith
  have hsub_pos : 0 < 1 - (y / 2) ^ 2 := by linarith
  have hsq : 1 - tauInfty y ^ 2 = (y / 2) ^ 2 := by
    rw [tauInfty_def, neg_sq, Real.sq_sqrt hsub_pos.le]
    ring
  have hsqrt_pos : 0 < Real.sqrt (1 - (y / 2) ^ 2) := Real.sqrt_pos.mpr hsub_pos
  have hsqrt_lt : Real.sqrt (1 - (y / 2) ^ 2) < 1 := by
    conv_rhs => rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt hsub_pos.le (by linarith)
  refine ⟨?_, hsq⟩
  rw [tauInfty_def]
  exact ⟨by linarith, by linarith⟩

/-- Concrete model sequence `τ_k = τ_∞ - 1 / √(max k₀ k)` from Equation (4.11) (lines 313 and 320):
agrees with `τ_∞ - 1 / √k` for all `k ≥ k₀`, and satisfies `-1 < τ_k < 0` for all `k` whenever
`1 < (1 + τ_∞) √k₀`. -/
def modelTau (τInf : ℝ) (k₀ : ℕ) (k : ℕ) : ℝ :=
  τInf - 1 / Real.sqrt ((max k₀ k : ℕ) : ℝ)

theorem modelTau_def (τInf : ℝ) (k₀ : ℕ) (k : ℕ) :
    modelTau τInf k₀ k = τInf - 1 / Real.sqrt ((max k₀ k : ℕ) : ℝ) := by rfl

theorem modelTau_of_ge (τInf : ℝ) {k₀ k : ℕ} (hk : k₀ ≤ k) :
    modelTau τInf k₀ k = τInf - 1 / Real.sqrt (k : ℝ) := by
  rw [modelTau_def, max_eq_right hk]

theorem abs_modelTau_lt_one {τInf : ℝ} (hτInf : -1 < τInf ∧ τInf < 0) {k₀ : ℕ}
    (hk₀ : 1 / (1 + τInf) < Real.sqrt (k₀ : ℝ)) (k : ℕ) :
    |modelTau τInf k₀ k| < 1 ∧ modelTau τInf k₀ k < 0 := by
  have h1_pos : 0 < 1 + τInf := by linarith [hτInf.1]
  have hsqrt_pos : 0 < Real.sqrt (k₀ : ℝ) := lt_trans (by positivity) hk₀
  have hmax_ge : Real.sqrt (k₀ : ℝ) ≤ Real.sqrt ((max k₀ k : ℕ) : ℝ) :=
    Real.sqrt_le_sqrt (Nat.cast_le.mpr (le_max_left k₀ k))
  have hinv_le : 1 / Real.sqrt ((max k₀ k : ℕ) : ℝ) ≤ 1 / Real.sqrt (k₀ : ℝ) :=
    one_div_le_one_div_of_le hsqrt_pos hmax_ge
  have hinv_lt : 1 / Real.sqrt (k₀ : ℝ) < 1 + τInf :=
    (div_lt_iff₀ hsqrt_pos).mpr ((div_lt_iff₀ h1_pos).mp hk₀ |> fun h ↦ by linarith)
  have hinv_pos : 0 < 1 / Real.sqrt ((max k₀ k : ℕ) : ℝ) :=
    one_div_pos.mpr (lt_of_lt_of_le hsqrt_pos hmax_ge)
  rw [modelTau_def, abs_lt]
  refine ⟨⟨by linarith, by linarith⟩, by linarith⟩

/-- Auxiliary limit: `n^{3/2} (1 / √n - 1 / √(n - 1)) → -1 / 2` as `n → ∞`
(Section 4, Equation (4.70), line 633). -/
theorem tendsto_rpow_three_halves_mul_inv_sqrt_sub_pred :
    Tendsto (fun n : ℕ ↦
        (n : ℝ) ^ (3 / 2 : ℝ) *
          (1 / Real.sqrt (n : ℝ) - 1 / Real.sqrt ((n - 1 : ℕ) : ℝ)))
      atTop (𝓝 (-1 / 2)) := by
  let r : ℕ → ℝ := fun n ↦ Real.sqrt (1 - (n : ℝ)⁻¹)
  have hr : Tendsto r atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ 1 - (n : ℝ)⁻¹) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    rw [sub_zero] at h1
    have h2 := (Real.continuous_sqrt.tendsto 1).comp h1
    rwa [Real.sqrt_one] at h2
  have hcomb : Tendsto (fun n ↦ -1 / (r n * (1 + r n))) atTop (𝓝 (-1 / 2)) := by
    have hden : Tendsto (fun n ↦ r n * (1 + r n)) atTop (𝓝 (1 * (1 + 1))) :=
      hr.mul (tendsto_const_nhds.add hr)
    have hq : Tendsto (fun n ↦ (-1 : ℝ) / (r n * (1 + r n)))
        atTop (𝓝 ((-1 : ℝ) / (1 * (1 + 1)))) :=
      tendsto_const_nhds.div hden (by norm_num)
    have htarget : (-1 : ℝ) / (1 * (1 + 1)) = -1 / 2 := by norm_num
    rwa [htarget] at hq
  refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn1 : 1 ≤ n := by omega
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnm1_pos : 0 < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hsnm1_pos : 0 < Real.sqrt ((n - 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hnm1_pos
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub hn1, Nat.cast_one]
  have hr_eq : r n = Real.sqrt ((n - 1 : ℕ) : ℝ) / Real.sqrt (n : ℝ) := by
    dsimp [r]
    rw [← Real.sqrt_div hnm1_pos.le, hcast]
    congr 1
    field_simp [hn_pos.ne']
  have hrpow : (n : ℝ) ^ (3 / 2 : ℝ) = Real.sqrt (n : ℝ) ^ 3 := by
    rw [show (3 / 2 : ℝ) = (1 / 2 : ℝ) * (3 : ℕ) by norm_num, Real.rpow_mul hn_pos.le,
      Real.rpow_natCast, Real.sqrt_eq_rpow]
  have hsq_n : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
  have hsq_nm1 : Real.sqrt ((n - 1 : ℕ) : ℝ) ^ 2 = (n : ℝ) - 1 := by
    rw [Real.sq_sqrt hnm1_pos.le, hcast]
  have hrat :
      Real.sqrt (n : ℝ) - Real.sqrt ((n - 1 : ℕ) : ℝ) =
        1 / (Real.sqrt (n : ℝ) + Real.sqrt ((n - 1 : ℕ) : ℝ)) := by
    have hsum_ne : Real.sqrt (n : ℝ) + Real.sqrt ((n - 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [eq_div_iff hsum_ne]
    calc
      (Real.sqrt (n : ℝ) - Real.sqrt ((n - 1 : ℕ) : ℝ)) *
          (Real.sqrt (n : ℝ) + Real.sqrt ((n - 1 : ℕ) : ℝ))
        = Real.sqrt (n : ℝ) ^ 2 - Real.sqrt ((n - 1 : ℕ) : ℝ) ^ 2 := by ring
      _ = 1 := by rw [hsq_n, hsq_nm1]; ring
  have hdiff :
      1 / Real.sqrt (n : ℝ) - 1 / Real.sqrt ((n - 1 : ℕ) : ℝ) =
        -1 / (Real.sqrt (n : ℝ) * Real.sqrt ((n - 1 : ℕ) : ℝ) *
          (Real.sqrt (n : ℝ) + Real.sqrt ((n - 1 : ℕ) : ℝ))) := by
    have hsum_ne : Real.sqrt (n : ℝ) + Real.sqrt ((n - 1 : ℕ) : ℝ) ≠ 0 := by positivity
    calc
      1 / Real.sqrt (n : ℝ) - 1 / Real.sqrt ((n - 1 : ℕ) : ℝ)
        = -(Real.sqrt (n : ℝ) - Real.sqrt ((n - 1 : ℕ) : ℝ)) /
            (Real.sqrt (n : ℝ) * Real.sqrt ((n - 1 : ℕ) : ℝ)) := by
          field_simp [hsn_pos.ne', hsnm1_pos.ne']; ring
      _ = -1 / (Real.sqrt (n : ℝ) * Real.sqrt ((n - 1 : ℕ) : ℝ) *
            (Real.sqrt (n : ℝ) + Real.sqrt ((n - 1 : ℕ) : ℝ))) := by
          rw [hrat]
          field_simp [hsn_pos.ne', hsnm1_pos.ne', hsum_ne]
  have hsum_ne : Real.sqrt (n : ℝ) + Real.sqrt ((n - 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hsum_ne' : 1 + Real.sqrt ((n - 1 : ℕ) : ℝ) / Real.sqrt (n : ℝ) ≠ 0 := by positivity
  rw [hrpow, hdiff, hr_eq]
  field_simp [hsn_pos.ne', hsnm1_pos.ne', hsum_ne, hsum_ne']

/-- Auxiliary limit: `n^{3/2} (1 / √n - 1 / √(n + 1)) → 1 / 2` as `n → ∞`. -/
private theorem tendsto_rpow_three_halves_mul_inv_sqrt_sub_succ :
    Tendsto (fun n : ℕ ↦
        (n : ℝ) ^ (3 / 2 : ℝ) *
          (1 / Real.sqrt (n : ℝ) - 1 / Real.sqrt ((n + 1 : ℕ) : ℝ)))
      atTop (𝓝 (1 / 2)) := by
  have hpred := (tendsto_add_atTop_iff_nat 1).mpr tendsto_rpow_three_halves_mul_inv_sqrt_sub_pred
  have hratio : Tendsto (fun n : ℕ ↦ ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ (3 / 2 : ℝ))
      atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ (1 + (n : ℝ)⁻¹)⁻¹) atTop (𝓝 ((1 + (0 : ℝ))⁻¹)) :=
      (tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)).inv₀
        (by norm_num)
    simp only [add_zero, inv_one] at h1
    have h2 : Tendsto (fun n : ℕ ↦ ((1 + (n : ℝ)⁻¹)⁻¹) ^ (3 / 2 : ℝ))
        atTop (𝓝 ((1 : ℝ) ^ (3 / 2 : ℝ))) :=
      (ContinuousAt.tendsto (Real.continuousAt_rpow_const 1 (3 / 2) (Or.inl one_ne_zero))).comp h1
    rw [Real.one_rpow] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    congr 1
    push_cast
    field_simp [hn0]
  have hprod := (hratio.mul hpred).neg
  have htarget : -(1 * (-1 / 2 : ℝ)) = 1 / 2 := by norm_num
  rw [htarget] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn1_pos : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
  rw [Nat.add_sub_cancel, Real.div_rpow hn_pos.le hn1_pos.le]
  have hrne : ((n + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) ≠ 0 := by positivity
  field_simp [hrne]
  ring

/-- Shifted index helper: if `m^{3/2} u_m → L`, then `n^{3/2} u_{n-1} → L` as `n → ∞`. -/
private theorem tendsto_rpow_three_halves_pred_mul {u : ℕ → ℝ} {L : ℝ}
    (hu : Tendsto (fun m : ℕ ↦ (m : ℝ) ^ (3 / 2 : ℝ) * u m) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (3 / 2 : ℝ) * u (n - 1)) atTop (𝓝 L) := by
  have hratio : Tendsto (fun m : ℕ ↦ (((m + 1 : ℕ) : ℝ) / (m : ℝ)) ^ (3 / 2 : ℝ))
      atTop (𝓝 1) := by
    have h1 : Tendsto (fun m : ℕ ↦ 1 + (m : ℝ)⁻¹) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    rw [add_zero] at h1
    have h2 : Tendsto (fun m : ℕ ↦ (1 + (m : ℝ)⁻¹) ^ (3 / 2 : ℝ))
        atTop (𝓝 ((1 : ℝ) ^ (3 / 2 : ℝ))) :=
      (ContinuousAt.tendsto (Real.continuousAt_rpow_const 1 (3 / 2) (Or.inl one_ne_zero))).comp h1
    rw [Real.one_rpow] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with m hm
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    congr 1
    push_cast
    field_simp [hm0]
  have hshift : Tendsto (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) * u m) atTop (𝓝 L) := by
    have hprod := hratio.mul hu
    rw [one_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with m hm
    have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
    have hm1_pos : 0 < ((m + 1 : ℕ) : ℝ) := by positivity
    rw [Real.div_rpow hm1_pos.le hm_pos.le]
    have hrne : (m : ℝ) ^ (3 / 2 : ℝ) ≠ 0 := by positivity
    field_simp [hrne]
  exact (tendsto_add_atTop_iff_nat 1).mp (by simpa using hshift)

/-- **Section 3.1 & Section 4 Unperturbed Recursion Coefficient Properties
(Equations (3.1)–(3.2) and (4.8)–(4.11), `\label{eqn1a}`, `\label{eqn2a}`, `\label{eqn100}`,
`\label{e10}`, lines 193–196 and 292–315)**:
When `α` is the two-periodic Verblunsky sequence `0, τ_0, 0, τ_1, ...` (`twoPeriodicVerblunsky τ`)
with `τ_m = τInf - 1 / √m` for `m ≥ m₀` and `τInf = tauInfty y` (`0 < y < 2`), the rescaled
unperturbed recursion coefficients `a_{n+1}(dγ₀) = (2 / y) √(geronimusRecASq α n)` and
`b_{n+1}(dγ₀) = (2 / y) geronimusRecB α n` satisfy:
1. `b_{n+1}(dγ₀) = 0` for all `n`.
2. `a_{n+1}(dγ₀)` is eventually strictly increasing (`a_n ↗ 1`) and converges to `1`.
3. `∑_n |a_{n+1}(dγ₀) - 1|² = ∞` (`¬ Summable (fun n ↦ |a_{n+1}(dγ₀) - 1| ^ 2)`). -/
theorem unperturbed_recursion_properties {τ : ℕ → ℝ} (hτ : ∀ j, |τ j| < 1)
    {y : ℝ} (hy0 : 0 < y) (hy2 : y < 2) {m₀ : ℕ}
    (hτ_eq : ∀ m ≥ m₀, τ m = tauInfty y - 1 / Real.sqrt (m : ℝ)) :
    let α := twoPeriodicVerblunsky τ
    let a₀ : ℕ → ℝ := fun n ↦ (2 / y) * Real.sqrt (geronimusRecASq α n)
    let b₀ : ℕ → ℝ := fun n ↦ (2 / y) * geronimusRecB α n
    (∀ n, b₀ n = 0) ∧
    Tendsto a₀ atTop (𝓝 1) ∧
    (∃ N, ∀ n ≥ N, a₀ n < a₀ (n + 1)) ∧
    ¬ Summable (fun n ↦ |a₀ n - 1| ^ 2) := by
  intro α a₀ b₀
  obtain ⟨hτInf, hτInf_sq⟩ := tauInfty_bounds_and_sq hy0 hy2
  have hτ_lim : Tendsto τ atTop (𝓝 (tauInfty y)) := tendsto_tau_of_eventually_eq hτ_eq
  have hτ_pred_lim : Tendsto (fun n : ℕ ↦ τ (n - 1)) atTop (𝓝 (tauInfty y)) :=
    (tendsto_add_atTop_iff_nat 1).mp (by simpa using hτ_lim)
  have heven : ∀ k, α (2 * k) = 0 := twoPeriodicVerblunsky_even τ
  have hodd : ∀ k, α (2 * k + 1) = τ k := twoPeriodicVerblunsky_odd τ
  -- 1. `b₀ n = 0`
  have hb0 : ∀ n, b₀ n = 0 := fun n ↦ by
    dsimp [b₀]
    rw [geronimusRecB_eq_zero_of_even_zero heven n, mul_zero]
  -- 2. `a₀ n → 1`
  have hASq_lim : Tendsto (fun n ↦ geronimusRecASq α n) atTop (𝓝 ((y / 2) ^ 2)) := by
    have hprod : Tendsto (fun n : ℕ ↦ (1 - τ (n - 1)) * (1 + τ n))
        atTop (𝓝 ((1 - tauInfty y) * (1 + tauInfty y))) :=
      (tendsto_const_nhds.sub hτ_pred_lim).mul (tendsto_const_nhds.add hτ_lim)
    have hsq : (1 - tauInfty y) * (1 + tauInfty y) = (y / 2) ^ 2 := by
      calc
        (1 - tauInfty y) * (1 + tauInfty y) = 1 - tauInfty y ^ 2 := by ring
        _ = (y / 2) ^ 2 := hτInf_sq
    rw [hsq] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_eq : n = (n - 1) + 1 := by omega
    conv_rhs => rw [hn_eq, geronimusRecASq_succ_of_twoPeriodic heven hodd (n - 1), ← hn_eq]
  have ha0_lim : Tendsto a₀ atTop (𝓝 1) := by
    have hsqrt := (Real.continuous_sqrt.tendsto ((y / 2) ^ 2)).comp hASq_lim
    rw [Real.sqrt_sq (by positivity : 0 ≤ y / 2)] at hsqrt
    have hmul := hsqrt.const_mul (2 / y)
    rwa [div_mul_div_cancel₀ hy0.ne', div_self two_ne_zero] at hmul
  -- 3. `a₀` is eventually strictly increasing (`a_n ↗ 1`)
  have hdiff_ASq :
      Tendsto (fun n : ℕ ↦
          (n : ℝ) ^ (3 / 2 : ℝ) * (geronimusRecASq α (n + 1) - geronimusRecASq α n))
        atTop (𝓝 (-tauInfty y)) := by
    have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).sub hτ_lim).mul
      tendsto_rpow_three_halves_mul_inv_sqrt_sub_succ
    have h2 := ((tendsto_const_nhds (x := (1 : ℝ))).add hτ_lim).mul
      tendsto_rpow_three_halves_mul_inv_sqrt_sub_pred
    have hcomb := h1.add h2
    have htarget :
        (1 - tauInfty y) * (1 / 2) + (1 + tauInfty y) * (-1 / 2) = -tauInfty y := by ring
    rw [htarget] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [eventually_ge_atTop (m₀ + 1)] with n hn
    have hn_eq : n = (n - 1) + 1 := by omega
    have hsub := geronimusRecASq_sub_of_twoPeriodic heven hodd (n - 1)
    have hn1 : (n - 1) + 2 = n + 1 := by omega
    rw [hn1, ← hn_eq] at hsub
    have hτ_n : τ n = tauInfty y - 1 / Real.sqrt (n : ℝ) := hτ_eq n (by omega)
    have hτ_n1 : τ (n + 1) = tauInfty y - 1 / Real.sqrt ((n + 1 : ℕ) : ℝ) :=
      hτ_eq (n + 1) (by omega)
    have hτ_nm1 : τ (n - 1) = tauInfty y - 1 / Real.sqrt ((n - 1 : ℕ) : ℝ) :=
      hτ_eq (n - 1) (by omega)
    rw [hsub, hτ_n1, hτ_nm1]
    conv_rhs =>
      arg 2
      rw [show (1 - τ n) * (tauInfty y - 1 / Real.sqrt ((n + 1 : ℕ) : ℝ) - τ n) -
            (1 + τ n) * (τ n - (tauInfty y - 1 / Real.sqrt ((n - 1 : ℕ) : ℝ))) =
          (1 - τ n) * (1 / Real.sqrt (n : ℝ) - 1 / Real.sqrt ((n + 1 : ℕ) : ℝ)) +
            (1 + τ n) * (1 / Real.sqrt (n : ℝ) - 1 / Real.sqrt ((n - 1 : ℕ) : ℝ)) by
        rw [hτ_n]; ring]
    ring
  have ha0_mono : ∃ N, ∀ n ≥ N, a₀ n < a₀ (n + 1) := by
    have hpos_lim : 0 < -tauInfty y := by linarith [hτInf.2]
    have hev_pos := (tendsto_order.mp hdiff_ASq).1 0 hpos_lim
    rw [eventually_atTop] at hev_pos
    rcases hev_pos with ⟨N, hN⟩
    refine ⟨max N 1, fun n hn ↦ ?_⟩
    have hnN : N ≤ n := le_of_max_le_left hn
    have hn1 : 1 ≤ n := le_of_max_le_right hn
    have hprod_pos := hN n hnN
    have hrpow_pos : 0 < (n : ℝ) ^ (3 / 2 : ℝ) := by
      have : 0 < (n : ℝ) := Nat.cast_pos.mpr hn1
      positivity
    have hASq_lt : geronimusRecASq α n < geronimusRecASq α (n + 1) := by
      have hsub_pos : 0 < geronimusRecASq α (n + 1) - geronimusRecASq α n :=
        pos_of_mul_pos_right hprod_pos hrpow_pos.le
      linarith
    have hASq_nonneg : 0 ≤ geronimusRecASq α n := by
      have hn_eq : n = (n - 1) + 1 := by omega
      rw [hn_eq, geronimusRecASq_succ_of_twoPeriodic heven hodd (n - 1)]
      have h1 : 0 < 1 - τ (n - 1) := by linarith [(abs_lt.mp (hτ (n - 1))).2]
      have h2 : 0 < 1 + τ n := by linarith [(abs_lt.mp (hτ n)).1]
      exact mul_nonneg h1.le (by rw [← hn_eq]; exact h2.le)
    dsimp [a₀]
    exact mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt hASq_nonneg hASq_lt) (by positivity)
  -- 4. `∑_n |a₀ n - 1|² = ∞`
  have hnot_summable : ¬ Summable (fun n ↦ |a₀ n - 1| ^ 2) := by
    have hsqrt_diff :
        Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ) * (1 - a₀ n ^ 2))
          atTop (𝓝 (-2 * tauInfty y / (y / 2) ^ 2)) := by
      have hratio_sqrt :
          Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ) / Real.sqrt ((n - 1 : ℕ) : ℝ))
            atTop (𝓝 1) := by
        have hsub : Tendsto (fun n : ℕ ↦ 1 - (n : ℝ)⁻¹) atTop (𝓝 (1 - 0)) :=
          tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
        rw [sub_zero] at hsub
        have hr_lim : Tendsto (fun n : ℕ ↦ Real.sqrt (1 - (n : ℝ)⁻¹)) atTop (𝓝 1) := by
          have h := (Real.continuous_sqrt.tendsto 1).comp hsub
          rwa [Real.sqrt_one] at h
        have hinv_r : Tendsto (fun n : ℕ ↦ (Real.sqrt (1 - (n : ℝ)⁻¹))⁻¹) atTop (𝓝 1⁻¹) :=
          hr_lim.inv₀ one_ne_zero
        rw [inv_one] at hinv_r
        refine hinv_r.congr' ?_
        filter_upwards [eventually_ge_atTop 2] with n hn
        have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        have hnm1_pos : 0 < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
        have heq : 1 - (n : ℝ)⁻¹ = ((n - 1 : ℕ) : ℝ) / (n : ℝ) := by
          rw [hcast]; field_simp [hn_pos.ne']
        rw [heq, Real.sqrt_div hnm1_pos.le, inv_div]
      have hinv0 : Tendsto (fun m : ℕ ↦ 1 / Real.sqrt (m : ℝ)) atTop (𝓝 0) := by
        have h0 : Tendsto (fun m : ℕ ↦ (Real.sqrt (m : ℝ))⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
        exact h0.congr fun m ↦ (one_div _).symm
      have hinv_sqrt : Tendsto (fun n : ℕ ↦ 1 / Real.sqrt ((n - 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
        have hmul := hinv0.mul hratio_sqrt
        rw [zero_mul] at hmul
        refine hmul.congr' ?_
        filter_upwards [eventually_ge_atTop 2] with n hn
        have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        have hsn_ne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
        field_simp [hsn_ne]
      have hnum_lim :
          Tendsto (fun n : ℕ ↦
              ((1 - tauInfty y) -
                (1 + tauInfty y) * (Real.sqrt (n : ℝ) / Real.sqrt ((n - 1 : ℕ) : ℝ)) +
                1 / Real.sqrt ((n - 1 : ℕ) : ℝ)) / (y / 2) ^ 2)
            atTop (𝓝 (-2 * tauInfty y / (y / 2) ^ 2)) := by
        have h1 := ((tendsto_const_nhds (x := 1 - tauInfty y)).sub
          ((tendsto_const_nhds (x := 1 + tauInfty y)).mul hratio_sqrt)).add hinv_sqrt
        have h2 := h1.div_const ((y / 2) ^ 2)
        have htarget :
            ((1 - tauInfty y) - (1 + tauInfty y) * 1 + 0) / (y / 2) ^ 2 =
              -2 * tauInfty y / (y / 2) ^ 2 := by ring
        rwa [htarget] at h2
      refine hnum_lim.congr' ?_
      filter_upwards [eventually_ge_atTop (max (m₀ + 1) 2)] with n hn
      have hnm₀ : m₀ + 1 ≤ n := le_of_max_le_left hn
      have hn2 : 2 ≤ n := le_of_max_le_right hn
      have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hsn_ne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
      have hn_eq : n = (n - 1) + 1 := by omega
      have ha0_sq : a₀ n ^ 2 = (1 - τ (n - 1)) * (1 + τ n) / (y / 2) ^ 2 := by
        dsimp [a₀]
        have hASq_eq : geronimusRecASq α n = (1 - τ (n - 1)) * (1 + τ n) := by
          conv_lhs => rw [hn_eq, geronimusRecASq_succ_of_twoPeriodic heven hodd (n - 1), ← hn_eq]
        have h1 : 0 < 1 - τ (n - 1) := by linarith [(abs_lt.mp (hτ (n - 1))).2]
        have h2 : 0 < 1 + τ n := by linarith [(abs_lt.mp (hτ n)).1]
        rw [mul_pow, hASq_eq, Real.sq_sqrt (mul_nonneg h1.le h2.le)]
        field_simp [hy0.ne']
      have hτ_n : τ n = tauInfty y - 1 / Real.sqrt (n : ℝ) := hτ_eq n (by omega)
      have hτ_nm1 : τ (n - 1) = tauInfty y - 1 / Real.sqrt ((n - 1 : ℕ) : ℝ) :=
        hτ_eq (n - 1) (by omega)
      have hy_ne : (y / 2) ^ 2 ≠ 0 := by positivity
      have h1_sub :
          1 - a₀ n ^ 2 =
            ((1 - tauInfty y ^ 2) - (1 - τ (n - 1)) * (1 + τ n)) / (y / 2) ^ 2 := by
        have h1_eq : (1 : ℝ) = (1 - tauInfty y ^ 2) / (y / 2) ^ 2 := by
          rw [hτInf_sq, div_self hy_ne]
        conv_lhs => rw [h1_eq, ha0_sq, ← sub_div]
      rw [h1_sub, hτ_n, hτ_nm1]
      field_simp [hy_ne, hsn_ne]
      ring
    have hlin_diff :
        Tendsto (fun n : ℕ ↦ (n : ℝ) * |a₀ n - 1| ^ 2)
          atTop (𝓝 ((-tauInfty y / (y / 2) ^ 2) ^ 2)) := by
      have hsum_lim : Tendsto (fun n ↦ 1 + a₀ n) atTop (𝓝 2) := by
        have h1 : Tendsto (fun n ↦ (1 : ℝ) + a₀ n) atTop (𝓝 (1 + 1)) :=
          tendsto_const_nhds.add ha0_lim
        rwa [show (1 : ℝ) + 1 = 2 by norm_num] at h1
      have hq := hsqrt_diff.div hsum_lim two_ne_zero
      have htarget : (-2 * tauInfty y / (y / 2) ^ 2) / 2 = -tauInfty y / (y / 2) ^ 2 := by ring
      rw [htarget] at hq
      have hsq := hq.pow 2
      refine hsq.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
      have h1_add_pos : 0 < 1 + a₀ n := by
        dsimp [a₀]
        have : 0 ≤ (2 / y) * Real.sqrt (geronimusRecASq α n) := by positivity
        linarith
      rw [sq_abs]
      calc
        ((Real.sqrt (n : ℝ) * (1 - a₀ n ^ 2)) / (1 + a₀ n)) ^ 2
          = Real.sqrt (n : ℝ) ^ 2 * ((1 - a₀ n) * (1 + a₀ n) / (1 + a₀ n)) ^ 2 := by ring
        _ = (n : ℝ) * (a₀ n - 1) ^ 2 := by
            rw [Real.sq_sqrt hn_pos.le, mul_div_cancel_right₀ _ h1_add_pos.ne']
            ring
    intro hsum
    have hL_pos : 0 < (-tauInfty y / (y / 2) ^ 2) ^ 2 := by
      have : -tauInfty y / (y / 2) ^ 2 ≠ 0 :=
        div_ne_zero (by linarith [hτInf.2]) (by positivity)
      positivity
    have hev := (tendsto_order.mp hlin_diff).1 ((-tauInfty y / (y / 2) ^ 2) ^ 2 / 2) (by linarith)
    rw [eventually_atTop] at hev
    rcases hev with ⟨N, hN⟩
    let c : ℝ := (-tauInfty y / (y / 2) ^ 2) ^ 2 / 2
    have hc_pos : 0 < c := by dsimp [c]; linarith
    have hcomp_harm : Summable (fun k : ℕ ↦ c * ((k + max N 1 : ℕ) : ℝ)⁻¹) := by
      have hshift_sum : Summable (fun k : ℕ ↦ |a₀ (k + max N 1) - 1| ^ 2) :=
        (summable_nat_add_iff (max N 1)).mpr hsum
      refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_) hshift_sum
      have hkN : N ≤ k + max N 1 := le_trans (le_max_left N 1) (Nat.le_add_left _ k)
      have hk1 : 1 ≤ k + max N 1 := le_trans (le_max_right N 1) (Nat.le_add_left _ k)
      have hk_pos : 0 < ((k + max N 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hk1
      have hlt : c ≤ ((k + max N 1 : ℕ) : ℝ) * |a₀ (k + max N 1) - 1| ^ 2 :=
        (hN (k + max N 1) hkN).le
      calc
        c * ((k + max N 1 : ℕ) : ℝ)⁻¹
          ≤ (((k + max N 1 : ℕ) : ℝ) * |a₀ (k + max N 1) - 1| ^ 2) *
              ((k + max N 1 : ℕ) : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_right hlt (by positivity)
        _ = |a₀ (k + max N 1) - 1| ^ 2 := by
            rw [mul_right_comm, mul_inv_cancel₀ hk_pos.ne', one_mul]
    have hharm_shift : Summable (fun k : ℕ ↦ ((k + max N 1 : ℕ) : ℝ)⁻¹) := by
      have h1 := hcomp_harm.mul_left c⁻¹
      simpa [← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul] using h1
    exact Real.not_summable_natCast_inv ((summable_nat_add_iff (max N 1)).mp hharm_shift)
  exact ⟨hb0, ha0_lim, ha0_mono, hnot_summable⟩

/-! ### Section 4 Finale: Asymptotics of Perturbed Recursion Coefficients (lines 631–653) -/

/-- **Section 4, Equation (4.70), First-Term Difference (line 633)**:
For the perturbed even Verblunsky coefficients `α̃_{2n} = Δ_{2n}(1)`,
`n^{3/2} (α̃_{2n} - α̃_{2n-2}) → -1 / 2` as `n → ∞`, matching
`1 / √n - 1 / √(n - 1) + o(1 / n^{3/2}) = -1 / (2 n^{3/2}) + o(1 / n^{3/2})`. -/
theorem tendsto_rpow_three_halves_mul_perturbedVerblunsky_even_sub {τ : ℕ → ℝ}
    (hτ : ∀ j, |τ j| < 1) {β : ℝ} (hβ : 0 < β ∧ β < 1)
    {τInf : ℝ} (hτInf : -1 < τInf ∧ τInf < 0) {m₀ : ℕ}
    (hτ_eq : ∀ m ≥ m₀, τ m = τInf - 1 / Real.sqrt (m : ℝ)) :
    Tendsto (fun n : ℕ ↦
        (n : ℝ) ^ (3 / 2 : ℝ) *
          (perturbedVerblunsky τ β (2 * n) - perturbedVerblunsky τ β (2 * n - 2)))
      atTop (𝓝 (-1 / 2)) := by
  let e : ℕ → ℝ := fun m ↦ deltaOne τ β (2 * m) + τInf - 1 / Real.sqrt (m : ℝ)
  have he : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (3 / 2 : ℝ) * e n)
      atTop (𝓝 ((τInf - 1) / (4 * τInf))) :=
    tendsto_rpow_mul_deltaOne_even_third_order hτ hβ hτInf hτ_eq
  have he_pred : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (3 / 2 : ℝ) * e (n - 1))
      atTop (𝓝 ((τInf - 1) / (4 * τInf))) :=
    tendsto_rpow_three_halves_pred_mul he
  have hcomb := tendsto_rpow_three_halves_mul_inv_sqrt_sub_pred.add (he.sub he_pred)
  rw [sub_self, add_zero] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h2n : 2 * n - 2 = 2 * (n - 1) := by omega
  rw [perturbedVerblunsky_even, h2n, perturbedVerblunsky_even]
  dsimp [e]
  ring

/-- **Section 4, Equation (4.70), Full Geronimus Limit for `b_{n+1}(dγ̃_y)` (line 633)**:
For the perturbed Verblunsky coefficients `α̃ = perturbedVerblunsky τ β`,
`n^{3/2} * geronimusRecB α̃ n → -1` as `n → ∞` (combining `-1 / 2` from `α̃_{2n} - α̃_{2n-2}` and
`-1 / 2` from `-α̃_{2n-1} (α̃_{2n} + α̃_{2n-2})`). -/
theorem tendsto_rpow_three_halves_mul_geronimusRecB_perturbed {τ : ℕ → ℝ}
    (hτ : ∀ j, |τ j| < 1) {β : ℝ} (hβ : 0 < β ∧ β < 1)
    {τInf : ℝ} (hτInf : -1 < τInf ∧ τInf < 0) {m₀ : ℕ}
    (hτ_eq : ∀ m ≥ m₀, τ m = τInf - 1 / Real.sqrt (m : ℝ)) :
    Tendsto (fun n : ℕ ↦
        (n : ℝ) ^ (3 / 2 : ℝ) * geronimusRecB (perturbedVerblunsky τ β) n)
      atTop (𝓝 (-1)) := by
  have hdiff := tendsto_rpow_three_halves_mul_perturbedVerblunsky_even_sub hτ hβ hτInf hτ_eq
  let o : ℕ → ℝ := fun m ↦ deltaOne τ β (2 * m + 1) + τInf - 1 / Real.sqrt (m : ℝ)
  have ho : Tendsto (fun m : ℕ ↦ (m : ℝ) ^ (3 / 2 : ℝ) * o m)
      atTop (𝓝 (-1 / (4 * τInf))) :=
    tendsto_rpow_mul_deltaOne_odd_third_order hτ hβ hτInf hτ_eq
  have ho_pred : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (3 / 2 : ℝ) * o (n - 1))
      atTop (𝓝 (-1 / (4 * τInf))) :=
    tendsto_rpow_three_halves_pred_mul ho
  have hΔ_even := tendsto_deltaOne_even (β := β) hτ hτInf hτ_eq
  have hΔ_even_pred : Tendsto (fun n : ℕ ↦ deltaOne τ β (2 * (n - 1))) atTop (𝓝 (-τInf)) :=
    (tendsto_add_atTop_iff_nat 1).mp (by simpa using hΔ_even)
  have hcross := ho_pred.mul (hΔ_even.add hΔ_even_pred)
  have hcomb := hdiff.sub hcross
  have htarget : (-1 / 2 : ℝ) - (-1 / (4 * τInf)) * (-τInf + -τInf) = -1 := by
    field_simp [hτInf.2.ne]; ring
  rw [htarget] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop (m₀ + 1)] with n hn
  have hn0 : n ≠ 0 := by omega
  have h2n_1 : 2 * n - 1 = 2 * (n - 1) + 1 := by omega
  have h2n_2 : 2 * n - 2 = 2 * (n - 1) := by omega
  have hτ_nm1 : τ (n - 1) = τInf - 1 / Real.sqrt ((n - 1 : ℕ) : ℝ) :=
    hτ_eq (n - 1) (by omega)
  rw [geronimusRecB_def]
  simp only [hn0, ↓reduceIte, h2n_1, h2n_2, perturbedVerblunsky_even, perturbedVerblunsky_odd]
  have ho_eq : τ (n - 1) + deltaOne τ β (2 * (n - 1) + 1) = o (n - 1) := by
    dsimp [o]; rw [hτ_nm1]; ring
  rw [ho_eq]
  ring

/-- **Section 4, Equation (4.73), Full Geronimus Limit for `a_{n+1}(dγ̃_y)² - a_{n+1}(dγ_y)²`
(line 647)**:
For `α = twoPeriodicVerblunsky τ` and `α̃ = perturbedVerblunsky τ β`,
`n^{3/2} * (geronimusRecASq α̃ n - geronimusRecASq α n) → -1` as `n → ∞`. -/
theorem tendsto_rpow_three_halves_mul_geronimusRecASq_perturbed_sub {τ : ℕ → ℝ}
    (hτ : ∀ j, |τ j| < 1) {β : ℝ} (hβ : 0 < β ∧ β < 1)
    {τInf : ℝ} (hτInf : -1 < τInf ∧ τInf < 0) {m₀ : ℕ}
    (hτ_eq : ∀ m ≥ m₀, τ m = τInf - 1 / Real.sqrt (m : ℝ)) :
    Tendsto (fun n : ℕ ↦
        (n : ℝ) ^ (3 / 2 : ℝ) *
          (geronimusRecASq (perturbedVerblunsky τ β) n -
            geronimusRecASq (twoPeriodicVerblunsky τ) n))
      atTop (𝓝 (-1)) := by
  have hτ_lim : Tendsto τ atTop (𝓝 τInf) := tendsto_tau_of_eventually_eq hτ_eq
  have hΔ_even := tendsto_deltaOne_even (β := β) hτ hτInf hτ_eq
  let e : ℕ → ℝ := fun m ↦ deltaOne τ β (2 * m) + τ m
  have he : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (3 / 2 : ℝ) * e n)
      atTop (𝓝 ((τInf - 1) / (4 * τInf))) := by
    refine (tendsto_rpow_mul_deltaOne_even_third_order hτ hβ hτInf hτ_eq).congr' ?_
    filter_upwards [eventually_ge_atTop m₀] with n hn
    dsimp [e]
    rw [hτ_eq n hn]
    ring
  let o : ℕ → ℝ := fun m ↦ deltaOne τ β (2 * m + 1) + τ m
  have ho : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (3 / 2 : ℝ) * o n)
      atTop (𝓝 (-1 / (4 * τInf))) := by
    refine (tendsto_rpow_mul_deltaOne_odd_third_order hτ hβ hτInf hτ_eq).congr' ?_
    filter_upwards [eventually_ge_atTop m₀] with n hn
    dsimp [o]
    rw [hτ_eq n hn]
    ring
  have ho_pred : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (3 / 2 : ℝ) * o (n - 1))
      atTop (𝓝 (-1 / (4 * τInf))) :=
    tendsto_rpow_three_halves_pred_mul ho
  have ho_zero : Tendsto o atTop (𝓝 0) := by
    have h1 := (tendsto_deltaOne_odd hτ hβ hτInf hτ_eq).add hτ_lim
    rwa [neg_add_cancel] at h1
  -- Term 1: `n^{3/2} (τ_{n-1} - τ_n) * (1 + τ_n) → (-1 / 2) * (1 + τInf)`
  have hterm1 :
      Tendsto (fun n : ℕ ↦
          ((n : ℝ) ^ (3 / 2 : ℝ) *
            (1 / Real.sqrt (n : ℝ) - 1 / Real.sqrt ((n - 1 : ℕ) : ℝ))) * (1 + τ n))
        atTop (𝓝 ((-1 / 2) * (1 + τInf))) :=
    tendsto_rpow_three_halves_mul_inv_sqrt_sub_pred.mul (tendsto_const_nhds.add hτ_lim)
  -- Term 2: `(n^{3/2} e_n) * (τ_n - Δ_{2n}(1)) → ((τInf - 1) / (4 τInf)) * (2 τInf)`
  have hterm2 :
      Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ (3 / 2 : ℝ) * e n) * (τ n - deltaOne τ β (2 * n)))
        atTop (𝓝 (((τInf - 1) / (4 * τInf)) * (τInf - -τInf))) :=
    he.mul (hτ_lim.sub hΔ_even)
  -- Term 3: `(1 - Δ_{2n}(1)²) * ((n^{3/2} o_n - n^{3/2} o_{n-1}) - (n^{3/2} o_{n-1}) * o_n) → 0`
  have hterm3 :
      Tendsto (fun n : ℕ ↦
          (1 - deltaOne τ β (2 * n) ^ 2) *
            (((n : ℝ) ^ (3 / 2 : ℝ) * o n - (n : ℝ) ^ (3 / 2 : ℝ) * o (n - 1)) -
              ((n : ℝ) ^ (3 / 2 : ℝ) * o (n - 1)) * o n))
        atTop (𝓝 0) := by
    have hsub0 :
        Tendsto (fun n : ℕ ↦
            ((n : ℝ) ^ (3 / 2 : ℝ) * o n - (n : ℝ) ^ (3 / 2 : ℝ) * o (n - 1)) -
              ((n : ℝ) ^ (3 / 2 : ℝ) * o (n - 1)) * o n)
          atTop (𝓝 0) := by
      simpa using (ho.sub ho_pred).sub (ho_pred.mul ho_zero)
    simpa using (tendsto_const_nhds.sub (hΔ_even.pow 2)).mul hsub0
  have hcomb := (hterm1.add hterm2).add hterm3
  have htarget :
      (-1 / 2) * (1 + τInf) + ((τInf - 1) / (4 * τInf)) * (τInf - -τInf) + 0 = -1 := by
    field_simp [hτInf.2.ne]; ring
  rw [htarget] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop (m₀ + 1)] with n hn
  have hn0 : n ≠ 0 := by omega
  have h2n_1 : 2 * n - 1 = 2 * (n - 1) + 1 := by omega
  have hτ_n : τ n = τInf - 1 / Real.sqrt (n : ℝ) := hτ_eq n (by omega)
  have hτ_nm1 : τ (n - 1) = τInf - 1 / Real.sqrt ((n - 1 : ℕ) : ℝ) :=
    hτ_eq (n - 1) (by omega)
  have hsub_tau :
      1 / Real.sqrt (n : ℝ) - 1 / Real.sqrt ((n - 1 : ℕ) : ℝ) = τ (n - 1) - τ n := by
    rw [hτ_n, hτ_nm1]; ring
  rw [hsub_tau]
  rw [geronimusRecASq_def, geronimusRecASq_def]
  simp only [hn0, ↓reduceIte, h2n_1, perturbedVerblunsky_even, perturbedVerblunsky_odd,
    twoPeriodicVerblunsky_even, twoPeriodicVerblunsky_odd]
  dsimp [e, o]
  ring

/-- **Concrete Counterexample to the Literal Downstream Constants in Section 4
(Equations (4.70) and (4.73), lines 633 and 647)**:
At `τInf = -1 / 2` (`y = √3`), `β = 1 / 2`, and `τ_m = -1 / 2 - 1 / max 3 √m`,
`n^{3/2} * geronimusRecB (perturbedVerblunsky τ β) n` converges to `-1 ≠ -1 / 2` and
`n^{3/2} * (geronimusRecASq (perturbedVerblunsky τ β) n - geronimusRecASq α n)`
converges to `-1 ≠ 1 / (2 * (1 + τInf)) = 1`. -/
theorem exists_counterexample_section4_constants :
    ∃ (τ : ℕ → ℝ) (τInf β : ℝ) (m₀ : ℕ),
      (-1 < τInf ∧ τInf < 0) ∧
      (0 < β ∧ β < 1) ∧
      (∀ j, |τ j| < 1) ∧
      (1 ≤ m₀ ∧ ∀ m ≥ m₀, τ m = τInf - 1 / Real.sqrt (m : ℝ)) ∧
      Tendsto (fun n : ℕ ↦
        (n : ℝ) ^ (3 / 2 : ℝ) * geronimusRecB (perturbedVerblunsky τ β) n)
          atTop (𝓝 (-1)) ∧
      ¬ Tendsto (fun n : ℕ ↦
        (n : ℝ) ^ (3 / 2 : ℝ) * geronimusRecB (perturbedVerblunsky τ β) n)
          atTop (𝓝 (-1 / 2)) ∧
      Tendsto (fun n : ℕ ↦
        (n : ℝ) ^ (3 / 2 : ℝ) *
          (geronimusRecASq (perturbedVerblunsky τ β) n -
            geronimusRecASq (twoPeriodicVerblunsky τ) n))
          atTop (𝓝 (-1)) ∧
      ¬ Tendsto (fun n : ℕ ↦
        (n : ℝ) ^ (3 / 2 : ℝ) *
          (geronimusRecASq (perturbedVerblunsky τ β) n -
            geronimusRecASq (twoPeriodicVerblunsky τ) n))
          atTop (𝓝 (1 / (2 * (1 + τInf)))) := by
  let τ : ℕ → ℝ := fun m ↦ -1 / 2 - 1 / max 3 (Real.sqrt (m : ℝ))
  have hτ : ∀ j, |τ j| < 1 := by
    intro j
    have hmax_ge : (3 : ℝ) ≤ max 3 (Real.sqrt (j : ℝ)) := le_max_left 3 _
    have hinv_pos : 0 < 1 / max 3 (Real.sqrt (j : ℝ)) := by positivity
    have hinv_le : 1 / max 3 (Real.sqrt (j : ℝ)) ≤ 1 / 3 :=
      one_div_le_one_div_of_le (by norm_num) hmax_ge
    rw [abs_lt]; dsimp [τ]; constructor <;> linarith
  have hτ_eq : ∀ m ≥ 9, τ m = -1 / 2 - 1 / Real.sqrt (m : ℝ) := fun m hm ↦ by
    have hsqrt3 : (3 : ℝ) ≤ Real.sqrt (m : ℝ) := by
      have h9 : (3 : ℝ) = Real.sqrt 9 := by
        rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [h9]
      exact Real.sqrt_le_sqrt (Nat.cast_le.mpr hm)
    dsimp [τ]; rw [max_eq_right hsqrt3]
  have hβ : (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 := by norm_num
  have hτInf : (-1 : ℝ) < -1 / 2 ∧ (-1 / 2 : ℝ) < 0 := by norm_num
  have hB := tendsto_rpow_three_halves_mul_geronimusRecB_perturbed hτ hβ hτInf hτ_eq
  have hA := tendsto_rpow_three_halves_mul_geronimusRecASq_perturbed_sub hτ hβ hτInf hτ_eq
  refine ⟨τ, -1 / 2, 1 / 2, 9, hτInf, hβ, hτ, ⟨by decide, hτ_eq⟩, hB, ?_, hA, ?_⟩
  · intro hbad
    have heq := tendsto_nhds_unique hB hbad
    norm_num at heq
  · intro hbad
    have heq := tendsto_nhds_unique hA hbad
    norm_num at heq

/-- **Section 4, Equation (4.74) (line 652) & Section 3, Equations (3.4)–(3.5) (lines 217–218)**:
Upon scaling by `2 / y`, the unperturbed recursion coefficients
`a_{n+1}(dγ₀) = (2 / y) √(geronimusRecASq α n)`, `b_{n+1}(dγ₀) = (2 / y) geronimusRecB α n`
and the point-mass-perturbed recursion coefficients
`a_{n+1}(dγ̃) = (2 / y) √(geronimusRecASq α̃ n)`, `b_{n+1}(dγ̃) = (2 / y) geronimusRecB α̃ n`
satisfy:
1. `n^{3/2} (a_{n+1}(dγ̃)² - a_{n+1}(dγ₀)²) → -4 / y²` (Equation (4.74), line 652).
2. `n^{3/2} (a_{n+1}(dγ̃) - a_{n+1}(dγ₀)) → -2 / y² ≠ 0` (Equation (3.4), line 217,
   with `C_{x₀} = -2 / y²`).
3. `n^{3/2} (b_{n+1}(dγ̃) - b_{n+1}(dγ₀)) → -2 / y ≠ 0` (Equation (3.5), line 218,
   with `D_{x₀} = -2 / y`). -/
theorem tendsto_scaled_recursion_perturbation {τ : ℕ → ℝ} (hτ : ∀ j, |τ j| < 1)
    {β : ℝ} (hβ : 0 < β ∧ β < 1) {y : ℝ} (hy0 : 0 < y) (hy2 : y < 2) {m₀ : ℕ}
    (hτ_eq : ∀ m ≥ m₀, τ m = tauInfty y - 1 / Real.sqrt (m : ℝ)) :
    let α := twoPeriodicVerblunsky τ
    let αPert := perturbedVerblunsky τ β
    let a₀ : ℕ → ℝ := fun n ↦ (2 / y) * Real.sqrt (geronimusRecASq α n)
    let aPert : ℕ → ℝ := fun n ↦ (2 / y) * Real.sqrt (geronimusRecASq αPert n)
    let b₀ : ℕ → ℝ := fun n ↦ (2 / y) * geronimusRecB α n
    let bPert : ℕ → ℝ := fun n ↦ (2 / y) * geronimusRecB αPert n
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (3 / 2 : ℝ) * (aPert n ^ 2 - a₀ n ^ 2))
      atTop (𝓝 (-4 / y ^ 2)) ∧
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (3 / 2 : ℝ) * (aPert n - a₀ n))
      atTop (𝓝 (-2 / y ^ 2)) ∧
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (3 / 2 : ℝ) * (bPert n - b₀ n))
      atTop (𝓝 (-2 / y)) := by
  intro α αPert a₀ aPert b₀ bPert
  obtain ⟨hτInf, hτInf_sq⟩ := tauInfty_bounds_and_sq hy0 hy2
  obtain ⟨hb0, ha0_lim, -, -⟩ := unperturbed_recursion_properties hτ hy0 hy2 hτ_eq
  have hASq_diff :=
    tendsto_rpow_three_halves_mul_geronimusRecASq_perturbed_sub hτ hβ hτInf hτ_eq
  have hB_pert :=
    tendsto_rpow_three_halves_mul_geronimusRecB_perturbed hτ hβ hτInf hτ_eq
  -- First show `geronimusRecASq α n` and `geronimusRecASq αPert n` both converge to `(y / 2) ^ 2`
  have hτ_lim : Tendsto τ atTop (𝓝 (tauInfty y)) := tendsto_tau_of_eventually_eq hτ_eq
  have hτ_pred_lim : Tendsto (fun n : ℕ ↦ τ (n - 1)) atTop (𝓝 (tauInfty y)) :=
    (tendsto_add_atTop_iff_nat 1).mp (by simpa using hτ_lim)
  have hASq_lim : Tendsto (fun n ↦ geronimusRecASq α n) atTop (𝓝 ((y / 2) ^ 2)) := by
    have hprod : Tendsto (fun n : ℕ ↦ (1 - τ (n - 1)) * (1 + τ n))
        atTop (𝓝 ((1 - tauInfty y) * (1 + tauInfty y))) :=
      (tendsto_const_nhds.sub hτ_pred_lim).mul (tendsto_const_nhds.add hτ_lim)
    have hsq : (1 - tauInfty y) * (1 + tauInfty y) = (y / 2) ^ 2 := by
      calc
        (1 - tauInfty y) * (1 + tauInfty y) = 1 - tauInfty y ^ 2 := by ring
        _ = (y / 2) ^ 2 := hτInf_sq
    rw [hsq] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_eq : n = (n - 1) + 1 := by omega
    conv_rhs =>
      rw [hn_eq, geronimusRecASq_succ_of_twoPeriodic
        (twoPeriodicVerblunsky_even τ) (twoPeriodicVerblunsky_odd τ) (n - 1), ← hn_eq]
  have hASq_pert_lim : Tendsto (fun n ↦ geronimusRecASq αPert n) atTop (𝓝 ((y / 2) ^ 2)) := by
    have hrpow_inv : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        ((tendsto_rpow_atTop (by positivity : (0 : ℝ) < 3 / 2)).comp tendsto_natCast_atTop_atTop)
    have hdiff_zero := hrpow_inv.mul hASq_diff
    rw [zero_mul] at hdiff_zero
    have hsum := hASq_lim.add hdiff_zero
    rw [add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hrne : (n : ℝ) ^ (3 / 2 : ℝ) ≠ 0 := by
      have : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
      positivity
    rw [← mul_assoc, inv_mul_cancel₀ hrne, one_mul, add_sub_cancel]
  have haPert_lim : Tendsto aPert atTop (𝓝 1) := by
    have hsqrt := (Real.continuous_sqrt.tendsto ((y / 2) ^ 2)).comp hASq_pert_lim
    rw [Real.sqrt_sq (by positivity : 0 ≤ y / 2)] at hsqrt
    have hmul := hsqrt.const_mul (2 / y)
    rwa [div_mul_div_cancel₀ hy0.ne', div_self two_ne_zero] at hmul
  -- 1. `n^{3/2} (aPert n ^ 2 - a₀ n ^ 2) → -4 / y ^ 2`
  have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (3 / 2 : ℝ) * (aPert n ^ 2 - a₀ n ^ 2))
      atTop (𝓝 (-4 / y ^ 2)) := by
    have hmul := hASq_diff.const_mul ((2 / y) ^ 2)
    have htarget : (2 / y) ^ 2 * (-1) = -4 / y ^ 2 := by ring
    rw [htarget] at hmul
    have hy_pos : 0 < (y / 2) ^ 2 := by positivity
    have hev1 := (tendsto_order.mp hASq_lim).1 0 hy_pos
    have hev2 := (tendsto_order.mp hASq_pert_lim).1 0 hy_pos
    refine hmul.congr' ?_
    filter_upwards [hev1, hev2] with n hn1 hn2
    dsimp [aPert, a₀]
    rw [mul_pow, mul_pow, Real.sq_sqrt hn2.le, Real.sq_sqrt hn1.le]
    ring
  -- 2. `n^{3/2} (aPert n - a₀ n) → -2 / y ^ 2`
  have h2 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (3 / 2 : ℝ) * (aPert n - a₀ n))
      atTop (𝓝 (-2 / y ^ 2)) := by
    have hsum_lim : Tendsto (fun n ↦ aPert n + a₀ n) atTop (𝓝 2) := by
      simpa [show (1 : ℝ) + 1 = 2 by norm_num] using haPert_lim.add ha0_lim
    have hq := h1.div hsum_lim two_ne_zero
    have htarget : (-4 / y ^ 2) / 2 = -2 / y ^ 2 := by ring
    rw [htarget] at hq
    have hev_pos := (tendsto_order.mp hsum_lim).1 0 two_pos
    refine hq.congr' ?_
    filter_upwards [hev_pos] with n hn_pos
    have hne : aPert n + a₀ n ≠ 0 := hn_pos.ne'
    have hfac : aPert n ^ 2 - a₀ n ^ 2 = (aPert n - a₀ n) * (aPert n + a₀ n) := by ring
    rw [Pi.div_apply, hfac, ← mul_assoc, mul_div_cancel_right₀ _ hne]
  -- 3. `n^{3/2} (bPert n - b₀ n) → -2 / y`
  have h3 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (3 / 2 : ℝ) * (bPert n - b₀ n))
      atTop (𝓝 (-2 / y)) := by
    have hmul := hB_pert.const_mul (2 / y)
    have htarget : (2 / y) * (-1) = -2 / y := by ring
    rw [htarget] at hmul
    refine hmul.congr fun n ↦ ?_
    have hb0_n : b₀ n = 0 := hb0 n
    rw [hb0_n, sub_zero]
    dsimp [bPert]
    ring
  exact ⟨h1, h2, h3⟩

/-! ### Theorem 1.1: Non-Exponential Perturbation of the Recursion Coefficients (`\label{addx0}`) -/

/-- If `n^{3/2} d_n → C` with `C ≠ 0`, then `d_n` cannot decay exponentially `O(r^n)` for any
`r ∈ (0, 1)`: for every `r ∈ (0, 1)` and `M : ℝ`, it is false that `|d_n| ≤ M * r^n` eventually
(proved via Theorem 4.1, Stolz–Cesàro). -/
theorem not_exponential_decay_of_tendsto_rpow_three_halves {d : ℕ → ℝ} {C : ℝ} (hC : C ≠ 0)
    (hd : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (3 / 2 : ℝ) * d n) atTop (𝓝 C)) :
    ∀ {r : ℝ}, 0 < r → r < 1 → ∀ M : ℝ, ¬ (∀ᶠ n in atTop, |d n| ≤ M * r ^ n) := by
  intro r hr0 hr1 M hbound
  let s : ℝ := (Real.sqrt r)⁻¹
  have hsqrt_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr0
  have hsqrt_lt : Real.sqrt r < 1 := by
    conv_rhs => rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt hr0.le hr1
  have hs_gt_one : 1 < s := by
    dsimp [s]
    exact (one_lt_inv₀ hsqrt_pos).mpr hsqrt_lt
  have hs_mono : StrictMono (fun n : ℕ ↦ s ^ n) :=
    strictMono_nat_of_lt_succ fun n ↦ by
      rw [pow_succ]
      exact lt_mul_of_one_lt_right (by positivity) hs_gt_one
  have hs_top : Tendsto (fun n : ℕ ↦ s ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hs_gt_one
  -- Apply Theorem 4.1 (Stolz-Cesàro) to show `n / s^n → 0`
  have hsc_n : Tendsto (fun n : ℕ ↦ (n : ℝ) / s ^ n) atTop (𝓝 0) := by
    refine tendsto_stolz_cesaro_div hs_mono hs_top ?_
    have h1 : Tendsto (fun n : ℕ ↦ ((s - 1) * s ^ n)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (hs_top.const_mul_atTop (by linarith))
    refine h1.congr fun n ↦ ?_
    push_cast
    rw [pow_succ']
    have hnum : (n : ℝ) + 1 - (n : ℝ) = 1 := by ring
    have hden : s * s ^ n - s ^ n = (s - 1) * s ^ n := by ring
    rw [hnum, hden, one_div]
  -- Square to obtain `n^2 * r^n → 0`
  have hn2_rn : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * r ^ n) atTop (𝓝 0) := by
    have hsq := hsc_n.pow 2
    rw [zero_pow two_ne_zero] at hsq
    refine hsq.congr fun n ↦ ?_
    have hs_sq : (s ^ n) ^ 2 = (r ^ n)⁻¹ := by
      dsimp [s]
      rw [inv_pow, inv_pow, ← pow_mul, mul_comm n 2, pow_mul, Real.sq_sqrt hr0.le]
    rw [div_pow, hs_sq, div_inv_eq_mul]
  have hd_abs : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (3 / 2 : ℝ) * |d n|) atTop (𝓝 |C|) := by
    refine (continuous_abs.tendsto C |>.comp hd).congr' ?_
    filter_upwards [eventually_ge_atTop 0] with n _
    dsimp
    have hrpow_nonneg : 0 ≤ (n : ℝ) ^ (3 / 2 : ℝ) := by positivity
    rw [abs_mul, abs_of_nonneg hrpow_nonneg]
  have hd_zero : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (3 / 2 : ℝ) * |d n|) atTop (𝓝 0) := by
    have hupper : Tendsto (fun n : ℕ ↦ max M 0 * ((n : ℝ) ^ 2 * r ^ n)) atTop (𝓝 0) := by
      simpa using hn2_rn.const_mul (max M 0)
    refine squeeze_zero' ?_ ?_ hupper
    · filter_upwards [eventually_ge_atTop 0] with n _
      positivity
    · filter_upwards [hbound, eventually_ge_atTop 1] with n hn hn1
      have hrpow_le : (n : ℝ) ^ (3 / 2 : ℝ) ≤ (n : ℝ) ^ 2 := by
        rw [← Real.rpow_natCast (n : ℝ) 2]
        exact Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn1) (by norm_num)
      have hM_le : M * r ^ n ≤ max M 0 * r ^ n :=
        mul_le_mul_of_nonneg_right (le_max_left M 0) (by positivity)
      calc
        (n : ℝ) ^ (3 / 2 : ℝ) * |d n|
          ≤ (n : ℝ) ^ 2 * (max M 0 * r ^ n) :=
            mul_le_mul hrpow_le (hn.trans hM_le) (abs_nonneg _) (by positivity)
        _ = max M 0 * ((n : ℝ) ^ 2 * r ^ n) := by ring
  have hC_zero : |C| = 0 := tendsto_nhds_unique hd_abs hd_zero
  exact hC (abs_eq_zero.mp hC_zero)

/-- **Theorem 1.1 (`\label{addx0}`, lines 102–107) and Section 3 Equations (3.1)–(3.5)
(lines 193–219)**:
For any point `x₀ ∈ ℝ \ [-2, 2]` (`2 < |x₀|`) and any point mass weight `0 < β < 1`, let
`y = scalingParam x₀ = 4 / |x₀| ∈ (0, 2)` and `τ_∞ = tauInfty y = -√(1 - (y / 2)²) ∈ (-1, 0)`.
There exists a cutoff `k₀ ≥ 1` such that for `τ = modelTau τ_∞ k₀` (`τ_k = τ_∞ - 1 / √k` for
`k ≥ k₀`), the unperturbed recursion coefficients `a_{n+1}(dγ₀)`, `b_{n+1}(dγ₀)` and the
point-mass-perturbed recursion coefficients `a_{n+1}(dγ̃)`, `b_{n+1}(dγ̃)` satisfy:
1. `|τ_k| < 1` and `τ_k < 0` for all `k`, with `τ_k = τ_∞ - 1 / √k` for `k ≥ k₀`.
2. `a_n(dγ₀) ↗ 1`, `b_n(dγ₀) = 0`, and `∑_n |a_n(dγ₀) - 1|² = ∞` (Equations (3.1)–(3.2)).
3. `a_{n+1}(dγ̃) - a_{n+1}(dγ₀) = C_{x₀} / n^{3/2} + o(1 / n^{3/2})` with
   `C_{x₀} = -2 / y² = -x₀² / 8 ≠ 0` (Equation (3.4)).
4. `b_{n+1}(dγ̃) - b_{n+1}(dγ₀) = D_{x₀} / n^{3/2} + o(1 / n^{3/2})` with
   `D_{x₀} = -2 / y = -|x₀| / 2 ≠ 0` (Equation (3.5)).
5. **Non-exponential perturbation**: for every `0 < r < 1` and `M : ℝ`, neither
   `|a_{n+1}(dγ̃) - a_{n+1}(dγ₀)| ≤ M r^n` nor `|b_{n+1}(dγ̃) - b_{n+1}(dγ₀)| ≤ M r^n`
   holds eventually. -/
theorem main_theorem_non_exponential_perturbation {x₀ : ℝ} (hx₀ : 2 < |x₀|)
    {β : ℝ} (hβ : 0 < β ∧ β < 1) :
    let y := scalingParam x₀
    let τInf := tauInfty y
    ∃ (k₀ : ℕ) (C_x0 D_x0 : ℝ),
      1 ≤ k₀ ∧ C_x0 ≠ 0 ∧ D_x0 ≠ 0 ∧
      let τ := modelTau τInf k₀
      let α := twoPeriodicVerblunsky τ
      let αPert := perturbedVerblunsky τ β
      let a₀ : ℕ → ℝ := fun n ↦ (2 / y) * Real.sqrt (geronimusRecASq α n)
      let aPert : ℕ → ℝ := fun n ↦ (2 / y) * Real.sqrt (geronimusRecASq αPert n)
      let b₀ : ℕ → ℝ := fun n ↦ (2 / y) * geronimusRecB α n
      let bPert : ℕ → ℝ := fun n ↦ (2 / y) * geronimusRecB αPert n
      (∀ k, |τ k| < 1 ∧ τ k < 0) ∧
      (∀ k ≥ k₀, τ k = τInf - 1 / Real.sqrt (k : ℝ)) ∧
      (∀ n, b₀ n = 0) ∧
      Tendsto a₀ atTop (𝓝 1) ∧
      (∃ N, ∀ n ≥ N, a₀ n < a₀ (n + 1)) ∧
      ¬ Summable (fun n ↦ |a₀ n - 1| ^ 2) ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (3 / 2 : ℝ) * (aPert n - a₀ n)) atTop (𝓝 C_x0) ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (3 / 2 : ℝ) * (bPert n - b₀ n)) atTop (𝓝 D_x0) ∧
      (∀ {r : ℝ}, 0 < r → r < 1 → ∀ M : ℝ,
        ¬ (∀ᶠ n in atTop, |aPert n - a₀ n| ≤ M * r ^ n)) ∧
      (∀ {r : ℝ}, 0 < r → r < 1 → ∀ M : ℝ,
        ¬ (∀ᶠ n in atTop, |bPert n - b₀ n| ≤ M * r ^ n)) := by
  intro y τInf
  obtain ⟨hy0, hy2⟩ := scalingParam_mem_Ioo hx₀
  obtain ⟨hτInf, -⟩ := tauInfty_bounds_and_sq hy0 hy2
  obtain ⟨k₁, hk₁⟩ := exists_nat_gt ((1 / (1 + τInf)) ^ 2)
  let k₀ : ℕ := max k₁ 1
  have hk₀_ge1 : 1 ≤ k₀ := le_max_right k₁ 1
  have hk₀_sqrt : 1 / (1 + τInf) < Real.sqrt (k₀ : ℝ) := by
    have h1_pos : 0 < 1 / (1 + τInf) := one_div_pos.mpr (by linarith [hτInf.1])
    have hk₀_gt : (1 / (1 + τInf)) ^ 2 < (k₀ : ℝ) :=
      lt_of_lt_of_le hk₁ (Nat.cast_le.mpr (le_max_left k₁ 1))
    rw [← Real.sqrt_sq h1_pos.le]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hk₀_gt
  let τ := modelTau τInf k₀
  have hτ_all : ∀ k, |τ k| < 1 ∧ τ k < 0 := abs_modelTau_lt_one hτInf hk₀_sqrt
  have hτ : ∀ k, |τ k| < 1 := fun k ↦ (hτ_all k).1
  have hτ_eq : ∀ k ≥ k₀, τ k = τInf - 1 / Real.sqrt (k : ℝ) :=
    fun k hk ↦ modelTau_of_ge τInf hk
  obtain ⟨hb0, ha0_lim, ha0_mono, hnot_sum⟩ :=
    unperturbed_recursion_properties hτ hy0 hy2 hτ_eq
  obtain ⟨-, ha_diff, hb_diff⟩ :=
    tendsto_scaled_recursion_perturbation hτ hβ hy0 hy2 hτ_eq
  have hC_ne : -2 / y ^ 2 ≠ 0 := div_ne_zero (by norm_num) (pow_ne_zero 2 hy0.ne')
  have hD_ne : -2 / y ≠ 0 := div_ne_zero (by norm_num) hy0.ne'
  refine ⟨k₀, -2 / y ^ 2, -2 / y, hk₀_ge1, hC_ne, hD_ne,
    hτ_all, hτ_eq, hb0, ha0_lim, ha0_mono, hnot_sum, ha_diff, hb_diff,
    not_exponential_decay_of_tendsto_rpow_three_halves hC_ne ha_diff,
    not_exponential_decay_of_tendsto_rpow_three_halves hD_ne hb_diff⟩

/-- **Measure-Level Form of Theorem 1.1 (`\label{addx0}`, lines 102–107 and 616–653)**:
For any `x₀ > 2`, `0 < β < 1`, and any conjugate-invariant probability measure
`μ_y : Measure Circle` with infinite support whose Verblunsky coefficients are `0, τ_0, 0, τ_1, ...`
with `τ_m = tauInfty (scalingParam x₀) - 1 / √m` for `m ≥ m₀`:
let `y = scalingParam x₀ = 4 / x₀`, `γ_y = szegoMap μ_y`, `γ₀ = realScaleMeasure γ_y (4 / y)`,
`μ̃_y = circlePointMassMeasure μ_y β 1`, `γ̃_y = szegoMap μ̃_y`, and
`γ̃ = realScaleMeasure γ̃_y (4 / y)`. Then:
1. `γ̃ = realPointMassMeasure γ₀ β x₀ = (1 - β) dγ₀ + β δ_{x₀}` (Equation (1.6), `\label{addx0}`).
2. The measure-level recursion coefficients
   `a_{n+1}(dγ₀) = oprlRecA γ₀ (rescaledMonicPoly (szegoOPRL μ_y) (4 / y)) (n + 1)`,
   `b_{n+1}(dγ₀) = oprlRecB γ₀ (rescaledMonicPoly (szegoOPRL μ_y) (4 / y)) (n + 1)`,
   `a_{n+1}(dγ̃) = oprlRecA γ̃ (rescaledMonicPoly (szegoOPRL μ̃_y) (4 / y)) (n + 1)`,
   `b_{n+1}(dγ̃) = oprlRecB γ̃ (rescaledMonicPoly (szegoOPRL μ̃_y) (4 / y)) (n + 1)`
   satisfy `b_{n+1}(dγ₀) = 0`, `a_{n+1}(dγ₀) ↗ 1`, `∑_n |a_{n+1}(dγ₀) - 1|² = ∞`,
   `n^{3/2} (a_{n+1}(dγ̃) - a_{n+1}(dγ₀)) → -2 / y² ≠ 0`,
   `n^{3/2} (b_{n+1}(dγ̃) - b_{n+1}(dγ₀)) → -2 / y ≠ 0`, and non-exponential decay. -/
theorem main_theorem_measure_non_exponential_perturbation {x₀ : ℝ} (hx₀ : 2 < x₀)
    {β : ℝ} (hβ : 0 < β ∧ β < 1) {μ : Measure Circle} [IsProbabilityMeasure μ]
    (hsupp : μ.support.Infinite) (hconj : IsConjInvariant μ)
    {τ : ℕ → ℝ} (h_even : ∀ j, simonVerblunsky μ (2 * j) = 0)
    (h_odd : ∀ j, simonVerblunsky μ (2 * j + 1) = (τ j : ℂ))
    {m₀ : ℕ} (hτ_eq : ∀ m ≥ m₀, τ m = tauInfty (scalingParam x₀) - 1 / Real.sqrt (m : ℝ)) :
    let y := scalingParam x₀
    let γ_y := szegoMap μ
    let γ₀ := realScaleMeasure γ_y (4 / y)
    let μPert := circlePointMassMeasure μ β 1
    let γPert_y := szegoMap μPert
    let γPert := realScaleMeasure γPert_y (4 / y)
    let P₀ := rescaledMonicPoly (szegoOPRL μ) (4 / y)
    let PPert := rescaledMonicPoly (szegoOPRL μPert) (4 / y)
    γPert = realPointMassMeasure γ₀ β x₀ ∧
    (∀ n, oprlRecB γ₀ P₀ (n + 1) = 0) ∧
    Tendsto (fun n ↦ oprlRecA γ₀ P₀ (n + 1)) atTop (𝓝 1) ∧
    (∃ N, ∀ n ≥ N, oprlRecA γ₀ P₀ (n + 1) < oprlRecA γ₀ P₀ (n + 2)) ∧
    ¬ Summable (fun n ↦ |oprlRecA γ₀ P₀ (n + 1) - 1| ^ 2) ∧
    Tendsto (fun n : ℕ ↦
      (n : ℝ) ^ (3 / 2 : ℝ) * (oprlRecA γPert PPert (n + 1) - oprlRecA γ₀ P₀ (n + 1)))
        atTop (𝓝 (-2 / y ^ 2)) ∧
    Tendsto (fun n : ℕ ↦
      (n : ℝ) ^ (3 / 2 : ℝ) * (oprlRecB γPert PPert (n + 1) - oprlRecB γ₀ P₀ (n + 1)))
        atTop (𝓝 (-2 / y)) ∧
    (∀ {r : ℝ}, 0 < r → r < 1 → ∀ M : ℝ,
      ¬ (∀ᶠ n in atTop, |oprlRecA γPert PPert (n + 1) - oprlRecA γ₀ P₀ (n + 1)| ≤ M * r ^ n)) ∧
    (∀ {r : ℝ}, 0 < r → r < 1 → ∀ M : ℝ,
      ¬ (∀ᶠ n in atTop, |oprlRecB γPert PPert (n + 1) - oprlRecB γ₀ P₀ (n + 1)| ≤ M * r ^ n)) := by
  intro y γ_y γ₀ μPert γPert_y γPert P₀ PPert
  have hx₀_abs : 2 < |x₀| := by rwa [abs_of_pos (by linarith)]
  obtain ⟨hy0, hy2⟩ := scalingParam_mem_Ioo hx₀_abs
  have h4y_pos : 0 < 4 / y := div_pos (by norm_num) hy0
  have hτ : ∀ j, |τ j| < 1 := fun j ↦ by
    have hlt := norm_simonVerblunsky_lt_one hsupp (2 * j + 1)
    rwa [h_odd j, Complex.norm_real, Real.norm_eq_abs] at hlt
  have hα : ∀ k, simonVerblunsky μ k = (twoPeriodicVerblunsky τ k : ℂ) := fun k ↦ by
    rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
    · simp [h_even j]
    · simp [h_odd j]
  have hαPert : ∀ k, simonVerblunsky μPert k = (perturbedVerblunsky τ β k : ℂ) :=
    simonVerblunsky_circlePointMassMeasure_one_twoPeriodic hsupp h_even h_odd hβ.1 hβ.2
  have hsupp_pert : μPert.support.Infinite :=
    support_circlePointMassMeasure_infinite hsupp hβ.2 1
  have hconj_pert : IsConjInvariant μPert :=
    isConjInvariant_circlePointMassMeasure_one hconj β
  have hP_szego : IsSzegoOPRL μ (szegoOPRL μ) := isSzegoOPRL_szegoOPRL hsupp hα
  have hPPert_szego : IsSzegoOPRL μPert (szegoOPRL μPert) :=
    isSzegoOPRL_szegoOPRL hsupp_pert hαPert
  -- Connect measure-level `oprlRecA` and `oprlRecB` to `(2 / y) * ...`
  have h4y_div2 : (4 / y) / 2 = 2 / y := by ring
  have hRecA₀ : ∀ n,
      oprlRecA γ₀ P₀ (n + 1) =
        (2 / y) * Real.sqrt (geronimusRecASq (twoPeriodicVerblunsky τ) n) := fun n ↦ by
    dsimp [γ₀, P₀, γ_y]
    have hnn : 0 ≤ oprlRecA (szegoMap μ) (szegoOPRL μ) (n + 1) := by
      rw [oprlRecA_succ]; exact Real.sqrt_nonneg _
    rw [oprlRecA_realScaleMeasure (szegoMap μ) (szegoOPRL μ) h4y_pos n, h4y_div2,
      ← Real.sqrt_sq hnn,
      oprlRecA_sq_szegoMap_eq_geronimusRecASq hsupp hα hP_szego n]
  have hRecAPert : ∀ n,
      oprlRecA γPert PPert (n + 1) =
        (2 / y) * Real.sqrt (geronimusRecASq (perturbedVerblunsky τ β) n) := fun n ↦ by
    dsimp [γPert, PPert, γPert_y]
    have hnn : 0 ≤ oprlRecA (szegoMap μPert) (szegoOPRL μPert) (n + 1) := by
      rw [oprlRecA_succ]; exact Real.sqrt_nonneg _
    rw [oprlRecA_realScaleMeasure (szegoMap μPert) (szegoOPRL μPert) h4y_pos n, h4y_div2,
      ← Real.sqrt_sq hnn,
      oprlRecA_sq_szegoMap_eq_geronimusRecASq hsupp_pert hαPert hPPert_szego n]
  have hRecB₀ : ∀ n,
      oprlRecB γ₀ P₀ (n + 1) =
        (2 / y) * geronimusRecB (twoPeriodicVerblunsky τ) n := fun n ↦ by
    dsimp [γ₀, P₀, γ_y]
    rw [oprlRecB_realScaleMeasure (szegoMap μ) (szegoOPRL μ) h4y_pos n, h4y_div2,
      oprlRecB_szegoMap_eq_geronimusRecB hsupp hconj hα hP_szego n]
  have hRecBPert : ∀ n,
      oprlRecB γPert PPert (n + 1) =
        (2 / y) * geronimusRecB (perturbedVerblunsky τ β) n := fun n ↦ by
    dsimp [γPert, PPert, γPert_y]
    rw [oprlRecB_realScaleMeasure (szegoMap μPert) (szegoOPRL μPert) h4y_pos n, h4y_div2,
      oprlRecB_szegoMap_eq_geronimusRecB hsupp_pert hconj_pert hαPert hPPert_szego n]
  -- Measure diagram identity `γPert = realPointMassMeasure γ₀ β x₀`
  have hγPert_eq : γPert = realPointMassMeasure γ₀ β x₀ := by
    dsimp [γPert, γPert_y, μPert]
    rw [szegoMap_circlePointMassMeasure_one μ β]
    have hscale : realScaleMeasure γ₀ y = szegoMap μ := by
      dsimp [γ₀, γ_y]
      have h4y_ne : 4 / y ≠ 0 := h4y_pos.ne'
      have hinv := realScaleMeasure_inv (szegoMap μ) h4y_ne
      rwa [show 4 / (4 / y) = y by field_simp [hy0.ne']] at hinv
    rw [← hscale]
    exact realScaleMeasure_realPointMassMeasure_two γ₀ hx₀ β
  simp_rw [hRecA₀, hRecAPert, hRecB₀, hRecBPert]
  obtain ⟨hb0, ha0_lim, ha0_mono, hnot_sum⟩ :=
    unperturbed_recursion_properties hτ hy0 hy2 hτ_eq
  obtain ⟨-, ha_diff, hb_diff⟩ :=
    tendsto_scaled_recursion_perturbation hτ hβ hy0 hy2 hτ_eq
  have hC_ne : -2 / y ^ 2 ≠ 0 := div_ne_zero (by norm_num) (pow_ne_zero 2 hy0.ne')
  have hD_ne : -2 / y ≠ 0 := div_ne_zero (by norm_num) hy0.ne'
  exact ⟨hγPert_eq, hb0, ha0_lim, ha0_mono, hnot_sum, ha_diff, hb_diff,
    not_exponential_decay_of_tendsto_rpow_three_halves hC_ne ha_diff,
    not_exponential_decay_of_tendsto_rpow_three_halves hD_ne hb_diff⟩

/-- **Concrete Measure-Level Non-Vacuity Witness**:
The normalized Haar measure `μ = TauCeti.circleDensityMeasure (fun _ ↦ 1)` on `Circle` is a
probability measure with infinite support, real Verblunsky coefficients `simonVerblunsky μ n = 0`,
and Szegő-mapped orthogonal polynomials `szegoOPRL μ` satisfying `IsSzegoOPRL μ (szegoOPRL μ)` and
`oprlRecA (szegoMap μ) (szegoOPRL μ) (n + 1) ^ 2 = geronimusRecASq (fun _ ↦ 0) n`. -/
theorem exists_measure_carrier_nonvacuity_witness :
    ∃ (μ : Measure Circle),
      IsProbabilityMeasure μ ∧
      μ.support.Infinite ∧
      (∀ n, simonVerblunsky μ n = ((0 : ℝ) : ℂ)) ∧
      IsSzegoOPRL μ (szegoOPRL μ) ∧
      (∀ n, oprlRecA (szegoMap μ) (szegoOPRL μ) (n + 1) ^ 2 =
        geronimusRecASq (fun _ ↦ 0) n) := by
  let μ := TauCeti.circleDensityMeasure (fun _ ↦ 1)
  have hprob : IsProbabilityMeasure μ := by
    constructor
    have h1 := Polynomial.opucNormSq_zero μ
    have hinner : MeasureTheory.circlePolyInner μ 1 1 = 1 := by
      simpa using MeasureTheory.circlePolyInner_circleDensityMeasure_one_X_pow 0 0
    have hnorm0 : Polynomial.opucNormSq μ 0 = 1 := by
      rw [Polynomial.opucNormSq_def, Polynomial.opucPhi_zero, hinner, Complex.one_re]
    rw [hnorm0] at h1
    have : IsFiniteMeasure μ :=
      TauCeti.isFiniteMeasure_circleDensityMeasure (circleIntegrable_const 1 0 1)
    have hne_top : μ Set.univ ≠ ⊤ := measure_ne_top μ Set.univ
    exact (ENNReal.toReal_eq_one_iff (μ Set.univ)).mp h1.symm
  have : IsProbabilityMeasure μ := hprob
  have hsupp : μ.support.Infinite :=
    MeasureTheory.infinite_support_circleDensityMeasure continuous_const (fun _ _ ↦ zero_lt_one)
  have hα : ∀ n, simonVerblunsky μ n = ((0 : ℝ) : ℂ) := fun n ↦ by
    have hphi : Polynomial.opucPhi μ (n + 1) = X ^ (n + 1) :=
      (Polynomial.opucPhi_circleDensityMeasure_one (n + 1)).1
    rw [simonVerblunsky_def, Polynomial.verblunskyAlpha_def, hphi, eval_pow, eval_X,
      zero_pow (Nat.succ_ne_zero n), map_zero, neg_zero, Complex.ofReal_zero]
  exact ⟨μ, hprob, hsupp, hα, isSzegoOPRL_szegoOPRL hsupp hα,
    oprlRecA_sq_szegoMap_eq_geronimusRecASq hsupp hα (isSzegoOPRL_szegoOPRL hsupp hα)⟩

end Papers.arxiv_1009_1631
