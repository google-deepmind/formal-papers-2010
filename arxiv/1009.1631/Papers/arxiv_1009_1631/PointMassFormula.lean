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
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

import Mathlib.Topology.Algebra.Polynomial

/-!
# Section 2.2: The Point Mass Formula on the Unit Circle

This module formalizes Section 2.2 ("The Point Mass Formula") of Manwah Lilian Wong, *Point mass
insertion on the real line and non-exponential perturbation of the recursion coefficients*
(`arXiv:1009.1631v1`, lines 151–185):

* **Christoffel–Darboux Kernel (Equation (2.9), `\label{kndef}`)**:
  - `opucCDKernel`, `opucCDKernelDiag`, `opucCDKernelPoly`, the reproducing property
    `circlePolyInner_opucCDKernelPoly_right` on polynomials of degree `≤ n`, the
    Christoffel–Darboux identity `one_sub_mul_opucCDKernel`, and the evaluation at `z = 0`
    `opucCDKernel_zero_left`.
* **Theorem 2.2 (Geronimus Point Mass Formula, `\label{geronimus}`, Equation (2.8))**:
  - `opucPhi_circlePointMassMeasure_eq` and `eval_opucPhi_circlePointMassMeasure` for the perturbed
    monic orthogonal polynomials `Φ_n(z, dν)` under `dν = (1 - β) dμ + β δ_ζ`
    (Equation (2.7), `\label{dnudef}`).
* **Wong's and Simon's Point Mass Formulas (Equations (2.10)–(2.12), `\label{simonformula}`,
  `\label{addpoint}`, `\label{deltandef}`)**:
  - `pointMassDelta`, `simonVerblunsky_circlePointMassMeasure`,
    `sum_simonVerblunskyShift_mul_opucNormPoly`, and
    `simonVerblunsky_circlePointMassMeasure_simonFormula`.
-/

public section
noncomputable section

namespace Papers.arxiv_1009_1631

open Finset Filter MeasureTheory Polynomial
open scoped ComplexConjugate Topology

/-! ### The Christoffel–Darboux Kernel on the Unit Circle (Equation (2.9), `\label{kndef}`) -/

/-- The Christoffel–Darboux kernel `K_n(z, ζ) = ∑_{j=0}^n conj(φ_j(ζ)) φ_j(z)` on the unit circle
(Equation (2.9), `\label{kndef}`, line 162). -/
def opucCDKernel (μ : Measure Circle) (n : ℕ) (z ζ : ℂ) : ℂ :=
  ∑ j ∈ Finset.range (n + 1),
    starRingEnd ℂ ((opucNormPoly μ j).eval ζ) * (opucNormPoly μ j).eval z

theorem opucCDKernel_def (μ : Measure Circle) (n : ℕ) (z ζ : ℂ) :
    opucCDKernel μ n z ζ =
      ∑ j ∈ Finset.range (n + 1),
        starRingEnd ℂ ((opucNormPoly μ j).eval ζ) * (opucNormPoly μ j).eval z := by rfl

/-- The diagonal Christoffel–Darboux kernel `K_n(ζ) = K_n(ζ, ζ) = ∑_{j=0}^n |φ_j(ζ)|²`
(Equations (2.8) and (2.12), lines 160 and 179). -/
def opucCDKernelDiag (μ : Measure Circle) (n : ℕ) (ζ : ℂ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1), ‖(opucNormPoly μ j).eval ζ‖ ^ 2

theorem opucCDKernelDiag_def (μ : Measure Circle) (n : ℕ) (ζ : ℂ) :
    opucCDKernelDiag μ n ζ =
      ∑ j ∈ Finset.range (n + 1), ‖(opucNormPoly μ j).eval ζ‖ ^ 2 := by rfl

theorem opucCDKernelDiag_nonneg (μ : Measure Circle) (n : ℕ) (ζ : ℂ) :
    0 ≤ opucCDKernelDiag μ n ζ :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem one_le_opucCDKernelDiag (μ : Measure Circle) [IsProbabilityMeasure μ] (n : ℕ) (ζ : ℂ) :
    1 ≤ opucCDKernelDiag μ n ζ := by
  induction n with
  | zero => simp [opucCDKernelDiag_def]
  | succ n ih =>
    rw [opucCDKernelDiag_def, Finset.sum_range_succ, ← opucCDKernelDiag_def]
    linarith [sq_nonneg ‖(opucNormPoly μ (n + 1)).eval ζ‖]

@[simp]
theorem opucCDKernel_self_eq_coe_opucCDKernelDiag (μ : Measure Circle) (n : ℕ) (ζ : ℂ) :
    opucCDKernel μ n ζ ζ = (opucCDKernelDiag μ n ζ : ℂ) := by
  rw [opucCDKernel_def, opucCDKernelDiag_def, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Complex.conj_mul']
  push_cast
  rfl

/-- The Christoffel–Darboux kernel as a polynomial in `z`:
`K_n(·, ζ) = ∑_{j=0}^n C (conj(φ_j(ζ))) * φ_j`. -/
def opucCDKernelPoly (μ : Measure Circle) (n : ℕ) (ζ : ℂ) : ℂ[X] :=
  ∑ j ∈ Finset.range (n + 1), C (starRingEnd ℂ ((opucNormPoly μ j).eval ζ)) * opucNormPoly μ j

theorem opucCDKernelPoly_def (μ : Measure Circle) (n : ℕ) (ζ : ℂ) :
    opucCDKernelPoly μ n ζ =
      ∑ j ∈ Finset.range (n + 1),
        C (starRingEnd ℂ ((opucNormPoly μ j).eval ζ)) * opucNormPoly μ j := by rfl

@[simp]
theorem eval_opucCDKernelPoly (μ : Measure Circle) (n : ℕ) (z ζ : ℂ) :
    (opucCDKernelPoly μ n ζ).eval z = opucCDKernel μ n z ζ := by
  simp [opucCDKernelPoly_def, opucCDKernel_def, eval_finsetSum]

theorem degree_opucCDKernelPoly_le (μ : Measure Circle) (n : ℕ) (ζ : ℂ) :
    (opucCDKernelPoly μ n ζ).degree ≤ (n : WithBot ℕ) := by
  rw [opucCDKernelPoly_def]
  refine (Polynomial.degree_sum_le _ _).trans (Finset.sup_le fun j hj ↦ ?_)
  have hj_le : (j : WithBot ℕ) ≤ (n : WithBot ℕ) :=
    WithBot.coe_le_coe.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
  calc
    (C (starRingEnd ℂ ((opucNormPoly μ j).eval ζ)) * opucNormPoly μ j).degree
      ≤ (C (starRingEnd ℂ ((opucNormPoly μ j).eval ζ))).degree +
          (opucNormPoly μ j).degree := Polynomial.degree_mul_le _ _
    _ ≤ 0 + ((C ((opucNorm μ j : ℂ)⁻¹)).degree + (Polynomial.opucPhi μ j).degree) := by
        rw [opucNormPoly_def]
        exact add_le_add Polynomial.degree_C_le (Polynomial.degree_mul_le _ _)
    _ ≤ 0 + (0 + (n : WithBot ℕ)) := by
        rw [Polynomial.degree_opucPhi]
        exact add_le_add le_rfl (add_le_add Polynomial.degree_C_le hj_le)
    _ = (n : WithBot ℕ) := by simp

/-- Reproducing property of `opucCDKernelPoly μ n ζ` on `opucNormPoly μ k` for `k ≤ n`. -/
theorem circlePolyInner_opucNormPoly_opucCDKernelPoly {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) {n k : ℕ} (hk : k ≤ n) (ζ : ℂ) :
    MeasureTheory.circlePolyInner μ (opucNormPoly μ k) (opucCDKernelPoly μ n ζ) =
      (opucNormPoly μ k).eval ζ := by
  rw [opucCDKernelPoly_def, MeasureTheory.circlePolyInner_sum_right]
  simp_rw [MeasureTheory.circlePolyInner_C_mul_right, RingHomCompTriple.comp_apply,
    RingHom.id_apply, circlePolyInner_opucNormPoly hsupp, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq (Finset.range (n + 1)) k (fun x ↦ (opucNormPoly μ x).eval ζ)]
  simp [Nat.lt_succ_of_le hk]

private lemma circlePolyInner_opucPhi_opucCDKernelPoly {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) {n k : ℕ} (hk : k ≤ n) (ζ : ℂ) :
    MeasureTheory.circlePolyInner μ (Polynomial.opucPhi μ k) (opucCDKernelPoly μ n ζ) =
      (Polynomial.opucPhi μ k).eval ζ := by
  have hne : (opucNorm μ k : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (opucNorm_ne_zero hsupp k)
  have hphi : Polynomial.opucPhi μ k = C (opucNorm μ k : ℂ) * opucNormPoly μ k := by
    rw [opucNormPoly_def, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hne, C_1, one_mul]
  rw [hphi, MeasureTheory.circlePolyInner_C_mul_left,
    circlePolyInner_opucNormPoly_opucCDKernelPoly hsupp hk ζ, eval_mul, eval_C]

/-- Reproducing property of `opucCDKernelPoly μ n ζ` on any polynomial `p : ℂ[X]` of degree `≤ n`:
`⟨p, K_n(·, ζ)⟩_{dμ} = p(ζ)`. -/
theorem circlePolyInner_opucCDKernelPoly_right {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) (n : ℕ) (ζ : ℂ) :
    ∀ {m : ℕ}, m ≤ n → ∀ {p : ℂ[X]}, p.degree ≤ (m : WithBot ℕ) →
      MeasureTheory.circlePolyInner μ p (opucCDKernelPoly μ n ζ) = p.eval ζ := by
  intro m
  induction m with
  | zero =>
    intro hm p hp
    have hp_eq : p = C (p.coeff 0) * Polynomial.opucPhi μ 0 := by
      rw [Polynomial.opucPhi_zero, mul_one]
      exact Polynomial.eq_C_of_degree_le_zero hp
    rw [hp_eq, MeasureTheory.circlePolyInner_C_mul_left,
      circlePolyInner_opucPhi_opucCDKernelPoly hsupp (Nat.zero_le n) ζ, eval_mul, eval_C]
  | succ m ih =>
    intro hm p hp
    let c : ℂ := p.coeff (m + 1)
    let q : ℂ[X] := p - C c * Polynomial.opucPhi μ (m + 1)
    have hq_deg : q.degree ≤ (m : WithBot ℕ) := by
      rw [Polynomial.degree_le_iff_coeff_zero]
      intro k hk
      have hk' : m < k := WithBot.coe_lt_coe.mp hk
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk') with rfl | hgt
      · dsimp [q, c]
        have hlc : (Polynomial.opucPhi μ (m + 1)).coeff (m + 1) = 1 := by
          have h1 := (Polynomial.opucPhi_monic μ (m + 1)).coeff_natDegree
          rwa [Polynomial.natDegree_eq_of_degree_eq_some
            (Polynomial.degree_opucPhi μ (m + 1))] at h1
        rw [coeff_C_mul, hlc, mul_one, sub_self]
      · have hdeg_q : q.degree ≤ ((m + 1 : ℕ) : WithBot ℕ) := by
          refine (Polynomial.degree_sub_le _ _).trans (max_le hp ?_)
          refine (Polynomial.degree_mul_le _ _).trans ?_
          rw [Polynomial.degree_opucPhi]
          exact (add_le_add Polynomial.degree_C_le le_rfl).trans (by simp)
        exact Polynomial.coeff_eq_zero_of_degree_lt
          (lt_of_le_of_lt hdeg_q (WithBot.coe_lt_coe.mpr hgt))
    have hp_eq : p = q + C c * Polynomial.opucPhi μ (m + 1) := by
      dsimp [q]; ring
    rw [hp_eq, MeasureTheory.circlePolyInner_add_left, MeasureTheory.circlePolyInner_C_mul_left,
      ih (Nat.le_of_succ_le hm) hq_deg,
      circlePolyInner_opucPhi_opucCDKernelPoly hsupp hm ζ,
      eval_add, eval_mul, eval_C]

theorem circlePolyInner_X_pow_opucCDKernelPoly {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) {n k : ℕ} (hk : k ≤ n) (ζ : ℂ) :
    MeasureTheory.circlePolyInner μ (X ^ k) (opucCDKernelPoly μ n ζ) = ζ ^ k := by
  rw [circlePolyInner_opucCDKernelPoly_right hsupp n ζ hk (by rw [Polynomial.degree_X_pow]),
    eval_pow, eval_X]

theorem circlePolyInner_opucCDKernelPoly_X_pow {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) {n k : ℕ} (hk : k ≤ n) (ζ : ℂ) :
    MeasureTheory.circlePolyInner μ (opucCDKernelPoly μ n ζ) (X ^ k) =
      starRingEnd ℂ (ζ ^ k) := by
  rw [← MeasureTheory.circlePolyInner_conj_symm,
    circlePolyInner_X_pow_opucCDKernelPoly hsupp hk ζ]

/-- The Christoffel–Darboux identity for `opucCDKernel`:
`(1 - conj(ζ) z) K_n(z, ζ) = conj(φ_n^*(ζ)) φ_n^*(z) - conj(ζ) z conj(φ_n(ζ)) φ_n(z)`. -/
theorem one_sub_mul_opucCDKernel {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) (n : ℕ) (z ζ : ℂ) :
    (1 - starRingEnd ℂ ζ * z) * opucCDKernel μ n z ζ =
      starRingEnd ℂ ((opucNormPolyStar μ n).eval ζ) * (opucNormPolyStar μ n).eval z -
        starRingEnd ℂ ζ * z *
          starRingEnd ℂ ((opucNormPoly μ n).eval ζ) * (opucNormPoly μ n).eval z := by
  induction n with
  | zero =>
    rw [opucCDKernel_def, Finset.range_one, Finset.sum_singleton, opucNormPoly_def,
      opucNormPolyStar_def, Polynomial.opucPhi_zero, Polynomial.opucPhiStar_zero, mul_one]
    ring
  | succ n ih =>
    rw [opucCDKernel_def, Finset.sum_range_succ, ← opucCDKernel_def, mul_add, ih]
    have hpos : 0 < 1 - ‖simonVerblunsky μ n‖ ^ 2 :=
      one_sub_norm_simonVerblunsky_sq_pos hsupp n
    let ρ : ℂ := (Real.sqrt (1 - ‖simonVerblunsky μ n‖ ^ 2) : ℂ)
    have hρ_ne : ρ ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hpos).ne'
    have hρ_sq : ρ * ρ = 1 - simonVerblunsky μ n * starRingEnd ℂ (simonVerblunsky μ n) := by
      dsimp [ρ]
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hpos.le, Complex.mul_conj,
        Complex.normSq_eq_norm_sq, Complex.ofReal_sub, Complex.ofReal_one]
    have hstep :
        starRingEnd ℂ ((opucNormPolyStar μ (n + 1)).eval ζ) *
            (opucNormPolyStar μ (n + 1)).eval z -
          starRingEnd ℂ ((opucNormPoly μ (n + 1)).eval ζ) *
            (opucNormPoly μ (n + 1)).eval z =
        starRingEnd ℂ ((opucNormPolyStar μ n).eval ζ) * (opucNormPolyStar μ n).eval z -
          starRingEnd ℂ ζ * z *
            starRingEnd ℂ ((opucNormPoly μ n).eval ζ) * (opucNormPoly μ n).eval z := by
      rw [opucNormPoly_succ_eq hsupp n, opucNormPolyStar_succ_eq hsupp n]
      simp only [eval_mul, eval_sub, eval_C, eval_X, map_mul, map_sub, map_inv₀,
        Complex.conj_ofReal, RingHomCompTriple.comp_apply, RingHom.id_apply]
      change (ρ⁻¹ * (starRingEnd ℂ ((opucNormPolyStar μ n).eval ζ) -
              starRingEnd ℂ (simonVerblunsky μ n) * starRingEnd ℂ ζ *
                starRingEnd ℂ ((opucNormPoly μ n).eval ζ))) *
            (ρ⁻¹ * ((opucNormPolyStar μ n).eval z -
              simonVerblunsky μ n * z * (opucNormPoly μ n).eval z)) -
          (ρ⁻¹ * (starRingEnd ℂ ζ * starRingEnd ℂ ((opucNormPoly μ n).eval ζ) -
              simonVerblunsky μ n * starRingEnd ℂ ((opucNormPolyStar μ n).eval ζ))) *
            (ρ⁻¹ * (z * (opucNormPoly μ n).eval z -
              starRingEnd ℂ (simonVerblunsky μ n) * (opucNormPolyStar μ n).eval z)) =
        starRingEnd ℂ ((opucNormPolyStar μ n).eval ζ) * (opucNormPolyStar μ n).eval z -
          starRingEnd ℂ ζ * z *
            starRingEnd ℂ ((opucNormPoly μ n).eval ζ) * (opucNormPoly μ n).eval z
      have hfactor :
          (ρ⁻¹ * (starRingEnd ℂ ((opucNormPolyStar μ n).eval ζ) -
                starRingEnd ℂ (simonVerblunsky μ n) * starRingEnd ℂ ζ *
                  starRingEnd ℂ ((opucNormPoly μ n).eval ζ))) *
              (ρ⁻¹ * ((opucNormPolyStar μ n).eval z -
                simonVerblunsky μ n * z * (opucNormPoly μ n).eval z)) -
            (ρ⁻¹ * (starRingEnd ℂ ζ * starRingEnd ℂ ((opucNormPoly μ n).eval ζ) -
                simonVerblunsky μ n * starRingEnd ℂ ((opucNormPolyStar μ n).eval ζ))) *
              (ρ⁻¹ * (z * (opucNormPoly μ n).eval z -
                starRingEnd ℂ (simonVerblunsky μ n) * (opucNormPolyStar μ n).eval z)) =
          (ρ⁻¹ * ρ⁻¹) *
            ((1 - simonVerblunsky μ n * starRingEnd ℂ (simonVerblunsky μ n)) *
              (starRingEnd ℂ ((opucNormPolyStar μ n).eval ζ) * (opucNormPolyStar μ n).eval z -
                starRingEnd ℂ ζ * z *
                  starRingEnd ℂ ((opucNormPoly μ n).eval ζ) * (opucNormPoly μ n).eval z)) := by
        ring
      have hρ_inv : (ρ⁻¹ * ρ⁻¹) * (ρ * ρ) = 1 := by
        rw [← mul_inv, inv_mul_cancel₀ (mul_ne_zero hρ_ne hρ_ne)]
      rw [hfactor, ← hρ_sq, ← mul_assoc, hρ_inv, one_mul]
    linear_combination -hstep

/-- Evaluating the Christoffel–Darboux kernel at `z = 0` yields
`K_n(0, ζ) = ‖Φ_n‖_{dμ}⁻¹ conj(φ_n^*(ζ))`. -/
theorem opucCDKernel_zero_left {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) (n : ℕ) (ζ : ℂ) :
    opucCDKernel μ n 0 ζ =
      (opucNorm μ n : ℂ)⁻¹ * starRingEnd ℂ ((opucNormPolyStar μ n).eval ζ) := by
  have h := one_sub_mul_opucCDKernel hsupp n 0 ζ
  rw [eval_zero_opucNormPolyStar] at h
  linear_combination h

/-! ### Theorem 2.2, Simon's Formula, and Wong's Formula -/

instance isFiniteMeasure_circlePointMassMeasure (μ : Measure Circle) [IsFiniteMeasure μ]
    (β : ℝ) (ζ : Circle) :
    IsFiniteMeasure (circlePointMassMeasure μ β ζ) := by
  constructor
  rw [circlePointMassMeasure_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
  exact WithTop.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ Set.univ),
     ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top (Measure.dirac ζ) Set.univ)⟩

/-- If `μ` has infinite support and `β < 1`, then the point-mass perturbed measure
`circlePointMassMeasure μ β ζ = (1 - β) μ + β δ_ζ` also has infinite support. -/
theorem support_circlePointMassMeasure_infinite {μ : Measure Circle}
    (hsupp : μ.support.Infinite) {β : ℝ} (hβ1 : β < 1) (ζ : Circle) :
    (circlePointMassMeasure μ β ζ).support.Infinite := by
  refine hsupp.mono fun z hz ↦ ?_
  rw [Measure.mem_support_iff_forall] at hz ⊢
  intro U hU
  rw [circlePointMassMeasure_def, add_apply, smul_apply, smul_eq_mul]
  have hc : 0 < ENNReal.ofReal (1 - β) := ENNReal.ofReal_pos.mpr (by linarith)
  exact lt_of_lt_of_le (ENNReal.mul_pos hc.ne' (hz U hU).ne') le_self_add

/-- Polynomial inner product with respect to `circlePointMassMeasure μ β ζ` when `0 ≤ β ≤ 1`:
`⟨f, g⟩_{dν} = (1 - β) ⟨f, g⟩_{dμ} + β f(ζ) conj(g(ζ))`. -/
theorem circlePolyInner_circlePointMassMeasure (μ : Measure Circle) [IsFiniteMeasure μ]
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (ζ : Circle) (f g : ℂ[X]) :
    MeasureTheory.circlePolyInner (circlePointMassMeasure μ β ζ) f g =
      ((1 - β : ℝ) : ℂ) * MeasureTheory.circlePolyInner μ f g +
        (β : ℂ) * (f.eval (ζ : ℂ) * starRingEnd ℂ (g.eval (ζ : ℂ))) := by
  let F : Circle → ℂ := fun z ↦ f.eval (z : ℂ) * starRingEnd ℂ (g.eval (z : ℂ))
  have hF_μ : Integrable F μ := MeasureTheory.integrable_mul_star_eval_circle μ f g
  have hF_dirac : Integrable F (Measure.dirac ζ) :=
    MeasureTheory.integrable_mul_star_eval_circle (Measure.dirac ζ) f g
  rw [MeasureTheory.circlePolyInner_def, circlePointMassMeasure_def]
  change ∫ z : Circle, F z ∂(ENNReal.ofReal (1 - β) • μ + ENNReal.ofReal β • Measure.dirac ζ) = _
  rw [integral_add_measure (hF_μ.smul_measure ENNReal.ofReal_ne_top)
      (hF_dirac.smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal hβ0,
    integral_dirac]
  simp only [F, Complex.real_smul, ← MeasureTheory.circlePolyInner_def]

/-- **Theorem 2.2 (Geronimus point mass formula, `\label{geronimus}`, Equation (2.8), line 160)**:
For `dν = (1 - β) dμ + β δ_ζ` with `0 < β < 1` and `n ≥ 1`,
`Φ_n(z, dν) = Φ_n(z, dμ) - Φ_n(ζ, dμ) K_{n-1}(z, ζ) / ((1 - β) β⁻¹ + K_{n-1}(ζ, ζ))`. -/
theorem opucPhi_circlePointMassMeasure_eq {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (ζ : Circle)
    {n : ℕ} (hn : 1 ≤ n) :
    Polynomial.opucPhi (circlePointMassMeasure μ β ζ) n =
      Polynomial.opucPhi μ n -
        C ((Polynomial.opucPhi μ n).eval (ζ : ℂ) /
            (((1 - β) * β⁻¹ + opucCDKernelDiag μ (n - 1) (ζ : ℂ) : ℝ) : ℂ)) *
          opucCDKernelPoly μ (n - 1) (ζ : ℂ) := by
  let ν := circlePointMassMeasure μ β ζ
  have hsupp_ν : ν.support.Infinite :=
    support_circlePointMassMeasure_infinite hsupp hβ1 ζ
  let d : ℝ := (1 - β) * β⁻¹ + opucCDKernelDiag μ (n - 1) (ζ : ℂ)
  have hd_pos : 0 < d :=
    add_pos_of_pos_of_nonneg (mul_pos (by linarith) (inv_pos.mpr hβ0))
      (opucCDKernelDiag_nonneg μ (n - 1) (ζ : ℂ))
  have hd_ne : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd_pos.ne'
  let c : ℂ := (Polynomial.opucPhi μ n).eval (ζ : ℂ) / (d : ℂ)
  let Q : ℂ[X] := Polynomial.opucPhi μ n - C c * opucCDKernelPoly μ (n - 1) (ζ : ℂ)
  have hdeg_lt :
      (C c * opucCDKernelPoly μ (n - 1) (ζ : ℂ)).degree <
        (Polynomial.opucPhi μ n).degree := by
    rw [Polynomial.degree_opucPhi]
    refine lt_of_le_of_lt (Polynomial.degree_mul_le _ _) ?_
    refine lt_of_le_of_lt
      (add_le_add Polynomial.degree_C_le (degree_opucCDKernelPoly_le μ (n - 1) (ζ : ℂ))) ?_
    rw [zero_add]
    exact WithBot.coe_lt_coe.mpr (Nat.sub_lt hn zero_lt_one)
  have hQ_monic : Q.Monic := (Polynomial.opucPhi_monic μ n).sub_of_left hdeg_lt
  have hQ_deg : Q.degree = (n : WithBot ℕ) := by
    dsimp [Q]
    rw [Polynomial.degree_sub_eq_left_of_degree_lt hdeg_lt, Polynomial.degree_opucPhi]
  refine (Polynomial.opucPhi_unique hsupp_ν hQ_monic hQ_deg fun k hk ↦ ?_).symm
  have hk_le : k ≤ n - 1 := by omega
  dsimp [Q]
  rw [MeasureTheory.circlePolyInner_sub_left, MeasureTheory.circlePolyInner_C_mul_left,
    circlePolyInner_circlePointMassMeasure μ hβ0.le hβ1.le ζ,
    circlePolyInner_circlePointMassMeasure μ hβ0.le hβ1.le ζ,
    Polynomial.opucPhi_orthog_X_pow hsupp n hk,
    circlePolyInner_opucCDKernelPoly_X_pow hsupp hk_le (ζ : ℂ),
    eval_opucCDKernelPoly, opucCDKernel_self_eq_coe_opucCDKernelDiag,
    eval_pow, eval_X]
  have hβ_ne : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ0.ne'
  have hd_eq :
      ((1 - β : ℝ) : ℂ) + (β : ℂ) * (opucCDKernelDiag μ (n - 1) (ζ : ℂ) : ℂ) =
        (β : ℂ) * (d : ℂ) := by
    dsimp [d]
    push_cast
    field_simp [hβ_ne]
  dsimp [c]
  calc
    ((1 - β : ℝ) : ℂ) * 0 +
        (β : ℂ) * ((Polynomial.opucPhi μ n).eval (ζ : ℂ) * starRingEnd ℂ ((ζ : ℂ) ^ k)) -
      ((Polynomial.opucPhi μ n).eval (ζ : ℂ) / (d : ℂ)) *
        (((1 - β : ℝ) : ℂ) * starRingEnd ℂ ((ζ : ℂ) ^ k) +
          (β : ℂ) * ((opucCDKernelDiag μ (n - 1) (ζ : ℂ) : ℂ) * starRingEnd ℂ ((ζ : ℂ) ^ k)))
      = (β : ℂ) * (Polynomial.opucPhi μ n).eval (ζ : ℂ) * starRingEnd ℂ ((ζ : ℂ) ^ k) -
          ((Polynomial.opucPhi μ n).eval (ζ : ℂ) / (d : ℂ)) *
            ((((1 - β : ℝ) : ℂ) + (β : ℂ) * (opucCDKernelDiag μ (n - 1) (ζ : ℂ) : ℂ)) *
              starRingEnd ℂ ((ζ : ℂ) ^ k)) := by ring
    _ = (β : ℂ) * (Polynomial.opucPhi μ n).eval (ζ : ℂ) * starRingEnd ℂ ((ζ : ℂ) ^ k) -
          ((Polynomial.opucPhi μ n).eval (ζ : ℂ) / (d : ℂ)) *
            ((β : ℂ) * (d : ℂ) * starRingEnd ℂ ((ζ : ℂ) ^ k)) := by rw [hd_eq]
    _ = 0 := by field_simp [hd_ne]; ring

/-- Pointwise evaluation form of **Theorem 2.2 (Geronimus point mass formula, `\label{geronimus}`,
Equation (2.8), line 160)**. -/
theorem eval_opucPhi_circlePointMassMeasure {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (ζ : Circle)
    {n : ℕ} (hn : 1 ≤ n) (z : ℂ) :
    (Polynomial.opucPhi (circlePointMassMeasure μ β ζ) n).eval z =
      (Polynomial.opucPhi μ n).eval z -
        ((Polynomial.opucPhi μ n).eval (ζ : ℂ) * opucCDKernel μ (n - 1) z (ζ : ℂ)) /
          (((1 - β) * β⁻¹ + opucCDKernelDiag μ (n - 1) (ζ : ℂ) : ℝ) : ℂ) := by
  rw [opucPhi_circlePointMassMeasure_eq hsupp hβ0 hβ1 ζ hn,
    eval_sub, eval_mul, eval_C, eval_opucCDKernelPoly, div_mul_eq_mul_div]

/-- Wong's point mass perturbation term `Δ_n(ζ)` for the `n`-th Verblunsky coefficient
(Equation (2.12), `\label{deltandef}`, line 179):
`Δ_n(ζ) = (1 - |α_n|²)^{1/2} conj(φ_{n+1}(ζ)) φ_n^*(ζ) / ((1 - β) β⁻¹ + K_n(ζ))`. -/
def pointMassDelta (μ : Measure Circle) (β : ℝ) (ζ : ℂ) (n : ℕ) : ℂ :=
  ((Real.sqrt (1 - ‖simonVerblunsky μ n‖ ^ 2) : ℂ) *
    starRingEnd ℂ ((opucNormPoly μ (n + 1)).eval ζ) *
      (opucNormPolyStar μ n).eval ζ) /
    (((1 - β) * β⁻¹ + opucCDKernelDiag μ n ζ : ℝ) : ℂ)

theorem pointMassDelta_def (μ : Measure Circle) (β : ℝ) (ζ : ℂ) (n : ℕ) :
    pointMassDelta μ β ζ n =
      ((Real.sqrt (1 - ‖simonVerblunsky μ n‖ ^ 2) : ℂ) *
        starRingEnd ℂ ((opucNormPoly μ (n + 1)).eval ζ) *
          (opucNormPolyStar μ n).eval ζ) /
        (((1 - β) * β⁻¹ + opucCDKernelDiag μ n ζ : ℝ) : ℂ) := by rfl

/-- **Wong's point mass formula (Equations (2.11)–(2.12), `\label{addpoint}`, `\label{deltandef}`,
lines 175–180)**:
`α_n(dν) = α_n(dμ) + Δ_n(ζ)` where `dν = (1 - β) dμ + β δ_ζ` (`0 < β < 1`). -/
theorem simonVerblunsky_circlePointMassMeasure {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (ζ : Circle)
    (n : ℕ) :
    simonVerblunsky (circlePointMassMeasure μ β ζ) n =
      simonVerblunsky μ n + pointMassDelta μ β (ζ : ℂ) n := by
  have halpha_nu :
      simonVerblunsky (circlePointMassMeasure μ β ζ) n =
        -starRingEnd ℂ
          ((Polynomial.opucPhi (circlePointMassMeasure μ β ζ) (n + 1)).eval 0) := by
    rw [simonVerblunsky_def, Polynomial.verblunskyAlpha_def]
  have halpha_mu :
      -starRingEnd ℂ ((Polynomial.opucPhi μ (n + 1)).eval 0) = simonVerblunsky μ n := by
    rw [simonVerblunsky_def, Polynomial.verblunskyAlpha_def]
  rw [halpha_nu,
    eval_opucPhi_circlePointMassMeasure hsupp hβ0 hβ1 ζ (Nat.le_add_left 1 n) 0,
    Nat.add_sub_cancel, opucCDKernel_zero_left hsupp n (ζ : ℂ)]
  have hpos : 0 < 1 - ‖simonVerblunsky μ n‖ ^ 2 :=
    one_sub_norm_simonVerblunsky_sq_pos hsupp n
  have hsqrt_ne : (Real.sqrt (1 - ‖simonVerblunsky μ n‖ ^ 2) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hpos).ne'
  have hphi_norm :
      (Polynomial.opucPhi μ (n + 1)).eval (ζ : ℂ) * (opucNorm μ n : ℂ)⁻¹ =
        (Real.sqrt (1 - ‖simonVerblunsky μ n‖ ^ 2) : ℂ) *
          (opucNormPoly μ (n + 1)).eval (ζ : ℂ) := by
    rw [eval_opucNormPoly, opucNorm_succ hsupp n]
    push_cast
    rw [mul_inv, ← mul_assoc, mul_inv_cancel_left₀ hsqrt_ne, mul_comm]
  have hnum :
      (Polynomial.opucPhi μ (n + 1)).eval (ζ : ℂ) *
          ((opucNorm μ n : ℂ)⁻¹ * starRingEnd ℂ ((opucNormPolyStar μ n).eval (ζ : ℂ))) =
        (Real.sqrt (1 - ‖simonVerblunsky μ n‖ ^ 2) : ℂ) *
          (opucNormPoly μ (n + 1)).eval (ζ : ℂ) *
          starRingEnd ℂ ((opucNormPolyStar μ n).eval (ζ : ℂ)) := by
    rw [← mul_assoc, hphi_norm]
  rw [hnum, map_sub, neg_sub, sub_eq_add_neg, add_comm, halpha_mu,
    pointMassDelta_def, map_div₀, map_mul, map_mul,
    Complex.conj_ofReal, Complex.conj_ofReal, RingHomCompTriple.comp_apply, RingHom.id_apply]

/-- Christoffel–Darboux reduction of the sum in Simon's formula (lines 169–179):
`∑_{j=0}^n α_{j-1} (‖Φ_{n+1}‖ / ‖Φ_j‖) φ_j(ζ) = -(1 - |α_n|²)^{1/2} φ_n^*(ζ)`. -/
theorem sum_simonVerblunskyShift_mul_opucNormPoly {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) (n : ℕ) (ζ : ℂ) :
    ∑ j ∈ Finset.range (n + 1),
        simonVerblunskyShift μ j * ((opucNorm μ (n + 1) / opucNorm μ j : ℝ) : ℂ) *
          (opucNormPoly μ j).eval ζ =
      -(Real.sqrt (1 - ‖simonVerblunsky μ n‖ ^ 2) : ℂ) * (opucNormPolyStar μ n).eval ζ := by
  have hcd := congrArg (fun w : ℂ ↦ -(opucNorm μ (n + 1) : ℂ) * starRingEnd ℂ w)
    (opucCDKernel_zero_left hsupp n ζ)
  rw [opucCDKernel_def, map_sum, Finset.mul_sum] at hcd
  have hterm : ∀ j ∈ Finset.range (n + 1),
      -(opucNorm μ (n + 1) : ℂ) *
          starRingEnd ℂ (starRingEnd ℂ ((opucNormPoly μ j).eval ζ) * (opucNormPoly μ j).eval 0) =
        simonVerblunskyShift μ j * ((opucNorm μ (n + 1) / opucNorm μ j : ℝ) : ℂ) *
          (opucNormPoly μ j).eval ζ := by
    intro j _
    nth_rw 2 [eval_opucNormPoly]
    rw [Polynomial.eval_zero_opucPhi, map_mul, map_mul,
      RingHomCompTriple.comp_apply, RingHom.id_apply, map_inv₀, Complex.conj_ofReal]
    simp only [simonVerblunskyShift_def, Complex.ofReal_div]
    ring
  have hrhs :
      -(opucNorm μ (n + 1) : ℂ) *
          starRingEnd ℂ ((opucNorm μ n : ℂ)⁻¹ * starRingEnd ℂ ((opucNormPolyStar μ n).eval ζ)) =
        -(Real.sqrt (1 - ‖simonVerblunsky μ n‖ ^ 2) : ℂ) * (opucNormPolyStar μ n).eval ζ := by
    have hne : (opucNorm μ n : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (opucNorm_ne_zero hsupp n)
    rw [opucNorm_succ hsupp n, map_mul, map_inv₀, Complex.conj_ofReal,
      RingHomCompTriple.comp_apply, RingHom.id_apply]
    push_cast
    field_simp [hne]
  rw [← hrhs, ← hcd]
  refine Finset.sum_congr rfl fun j hj ↦ (hterm j hj).symm

/-- **Simon's point mass formula (Equation (2.10), `\label{simonformula}`, line 169)**:
`α_n(dν) = α_n(dμ) - q_n⁻¹ β conj(φ_{n+1}(ζ)) ∑_{j=0}^n α_{j-1} (‖Φ_{n+1}‖ / ‖Φ_j‖) φ_j(ζ)`
where `q_n = (1 - β) + β K_n(ζ)` and `α_{-1} = -1`. -/
theorem simonVerblunsky_circlePointMassMeasure_simonFormula {μ : Measure Circle}
    [IsFiniteMeasure μ] (hsupp : μ.support.Infinite) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (ζ : Circle) (n : ℕ) :
    simonVerblunsky (circlePointMassMeasure μ β ζ) n =
      simonVerblunsky μ n -
        (((1 - β) + β * opucCDKernelDiag μ n (ζ : ℂ) : ℝ) : ℂ)⁻¹ * (β : ℂ) *
          starRingEnd ℂ ((opucNormPoly μ (n + 1)).eval (ζ : ℂ)) *
          (∑ j ∈ Finset.range (n + 1),
            simonVerblunskyShift μ j * ((opucNorm μ (n + 1) / opucNorm μ j : ℝ) : ℂ) *
              (opucNormPoly μ j).eval (ζ : ℂ)) := by
  rw [simonVerblunsky_circlePointMassMeasure hsupp hβ0 hβ1 ζ n,
    sum_simonVerblunskyShift_mul_opucNormPoly hsupp n (ζ : ℂ), pointMassDelta_def]
  have hβ_ne : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ0.ne'
  have hd_pos : 0 < (1 - β) * β⁻¹ + opucCDKernelDiag μ n (ζ : ℂ) :=
    add_pos_of_pos_of_nonneg (mul_pos (by linarith) (inv_pos.mpr hβ0))
      (opucCDKernelDiag_nonneg μ n (ζ : ℂ))
  have hd_ne : (((1 - β) * β⁻¹ + opucCDKernelDiag μ n (ζ : ℂ) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hd_pos.ne'
  have hq :
      (((1 - β) + β * opucCDKernelDiag μ n (ζ : ℂ) : ℝ) : ℂ) =
        (β : ℂ) * (((1 - β) * β⁻¹ + opucCDKernelDiag μ n (ζ : ℂ) : ℝ) : ℂ) := by
    push_cast
    field_simp [hβ_ne]
  rw [hq, mul_inv]
  field_simp [hβ_ne, hd_ne]
  ring

end Papers.arxiv_1009_1631
