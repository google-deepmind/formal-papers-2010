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
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

import Mathlib.Topology.Algebra.Polynomial

/-!
# Section 2.1: The Szegő Mapping and Geronimus Direct Relations

This module formalizes Section 2.1 ("The Szegő Mapping", `\label{szego}`) and the two-periodic
Geronimus relations from Section 4 of Manwah Lilian Wong, *Point mass insertion on the real line
and non-exponential perturbation of the recursion coefficients* (`arXiv:1009.1631v1`,
lines 120–147 and 275–315):

* **Szegő Mapping and Inverse Szegő Mapping (`\label{szego}`)**:
  - `szegoProj (z : Circle) : ℝ := 2 * (z : ℂ).re` (`θ ↦ 2 cos θ`), forward measure pushforward
    `szegoMap` (Equation (2.1)), and integration identity `integral_szegoMap` (Equation (2.2)).
  - Upper and lower inverse Szegő arcs `invSzegoArcUpper` and `invSzegoArcLower`, inverse Szegő
    mapping `invSzegoMap` (Equation (2.3)), conjugate invariance `IsConjInvariant`, and inverse
    Szegő integration identity `integral_invSzegoMap` (Equation (2.4)).
  - Section 4 density and support arc definitions `scaledSupportDensity` (Equation (4.2)),
    `szegoCriticalAngle` (`θ_y = arccos(y / 2) ∈ (0, π / 2)`, Equation (4.6)), and
    `invSzegoArcDensityUpper` / `invSzegoArcDensity` (Equations (4.4)–(4.5), `\label{eqn101}`,
    `\label{eqn110}`).
* **Theorem 2.1 (Geronimus Direct Relations, `\label{directgeronimus}`, Equations (2.5)–(2.6),
  `\label{an}`, `\label{bn}`, and Section 4 Equations (4.7)–(4.9), `\label{eqn2}`,
  `\label{eqn100}`)**:
  - Rescaled Chebyshev polynomials `chebyshevC`, Szegő-mapped monic orthogonal polynomial family
    `szegoOPRL`, the Laurent relation `IsSzegoOPRL`, squared norm identity `oprlNormSq_szegoMap`,
    Geronimus recursion formulas `geronimusRecASq` and `geronimusRecB`, Theorem 2.1
    (`oprlRecA_sq_szegoMap_eq_geronimusRecASq` and `oprlRecB_szegoMap_eq_geronimusRecB`), and
    the two-periodic specialization (`geronimusRecB_eq_zero_of_even_zero`,
    `geronimusRecASq_zero_of_twoPeriodic`, `geronimusRecASq_succ_of_twoPeriodic`, and
    `geronimusRecASq_sub_of_twoPeriodic`).
-/

public section
noncomputable section

namespace Papers.arxiv_1009_1631

open Finset Filter MeasureTheory Polynomial
open scoped ComplexConjugate Topology

/-! ### Section 2.1: The Szegő Mapping and Conjugate Invariance -/

/-- The Szegő projection `z ↦ 2 * Re(z)` from `Circle` to `[-2, 2]`, corresponding to
`θ ↦ 2 cos θ` (`z + z⁻¹ = 2 cos θ` on `Circle`, Section 2.1, line 122). -/
def szegoProj (z : Circle) : ℝ :=
  2 * (z : ℂ).re

theorem szegoProj_def (z : Circle) : szegoProj z = 2 * (z : ℂ).re := by rfl

theorem coe_szegoProj_eq_add_conj (z : Circle) :
    (szegoProj z : ℂ) = (z : ℂ) + starRingEnd ℂ (z : ℂ) := by
  rw [szegoProj_def, Complex.add_conj]

@[simp]
theorem szegoProj_exp (θ : ℝ) : szegoProj (Circle.exp θ) = 2 * Real.cos θ := by
  simp [szegoProj_def, Circle.coe_exp]

@[simp]
theorem szegoProj_one : szegoProj 1 = 2 := by
  simp [szegoProj_def]

@[simp]
theorem szegoProj_neg_one : szegoProj (-1) = -2 := by
  simp [szegoProj_def]

@[simp]
theorem szegoProj_inv (z : Circle) : szegoProj z⁻¹ = szegoProj z := by
  rw [szegoProj_def, szegoProj_def, Circle.coe_inv_eq_conj, Complex.conj_re]

theorem szegoProj_mem_Icc (z : Circle) : szegoProj z ∈ Set.Icc (-2 : ℝ) 2 := by
  have h1 : |(z : ℂ).re| ≤ 1 := by
    simpa [z.norm_coe] using Complex.abs_re_le_norm (z : ℂ)
  rw [abs_le] at h1
  rw [szegoProj_def, Set.mem_Icc]
  exact ⟨by linarith, by linarith⟩

theorem continuous_szegoProj : Continuous szegoProj :=
  continuous_const.mul (Complex.continuous_re.comp continuous_subtype_val)

/-- The Szegő mapping `dγ = Sz(dξ)` pushing a measure `ξ` on `Circle` forward to `ℝ` under
`szegoProj` (Equation (2.1), line 123). -/
def szegoMap (ξ : Measure Circle) : Measure ℝ :=
  ξ.map szegoProj

theorem szegoMap_def (ξ : Measure Circle) : szegoMap ξ = ξ.map szegoProj := by rfl

instance isFiniteMeasure_szegoMap (ξ : Measure Circle) [IsFiniteMeasure ξ] :
    IsFiniteMeasure (szegoMap ξ) :=
  Measure.isFiniteMeasure_map ξ szegoProj

instance isProbabilityMeasure_szegoMap (ξ : Measure Circle) [IsProbabilityMeasure ξ] :
    IsProbabilityMeasure (szegoMap ξ) :=
  ⟨by rw [szegoMap_def, Measure.map_apply continuous_szegoProj.measurable MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

/-- The Szegő mapping integration identity (Equation (2.2), line 126):
`∫ z : Circle, g (szegoProj z) ∂ξ = ∫ x : ℝ, g x ∂(szegoMap ξ)`. -/
theorem integral_szegoMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ξ : Measure Circle) {g : ℝ → E} (hg : AEStronglyMeasurable g (szegoMap ξ)) :
    ∫ x : ℝ, g x ∂szegoMap ξ = ∫ z : Circle, g (szegoProj z) ∂ξ :=
  integral_map continuous_szegoProj.aemeasurable hg

/-- Upper-semicircle branch `x ↦ exp(i arccos(x / 2))` of the inverse Szegő map on `[-2, 2]`
(Equations (2.3)–(2.4), lines 131–135). -/
def invSzegoArcUpper (x : ℝ) : Circle :=
  Circle.exp (Real.arccos (x / 2))

theorem invSzegoArcUpper_def (x : ℝ) :
    invSzegoArcUpper x = Circle.exp (Real.arccos (x / 2)) := by rfl

/-- Lower-semicircle branch `x ↦ exp(-i arccos(x / 2))` of the inverse Szegő map on `[-2, 2]`
(Equations (2.3)–(2.4), lines 131–135). -/
def invSzegoArcLower (x : ℝ) : Circle :=
  Circle.exp (-Real.arccos (x / 2))

theorem invSzegoArcLower_def (x : ℝ) :
    invSzegoArcLower x = Circle.exp (-Real.arccos (x / 2)) := by rfl

@[simp]
theorem inv_invSzegoArcUpper (x : ℝ) :
    (invSzegoArcUpper x)⁻¹ = invSzegoArcLower x := by
  rw [invSzegoArcUpper_def, invSzegoArcLower_def, ← Circle.exp_neg]

@[simp]
theorem inv_invSzegoArcLower (x : ℝ) :
    (invSzegoArcLower x)⁻¹ = invSzegoArcUpper x := by
  rw [← inv_invSzegoArcUpper, inv_inv]

theorem continuous_invSzegoArcUpper : Continuous invSzegoArcUpper :=
  Circle.exp.continuous.comp (Real.continuous_arccos.comp (continuous_id.div_const 2))

theorem continuous_invSzegoArcLower : Continuous invSzegoArcLower :=
  Circle.exp.continuous.comp (Real.continuous_arccos.comp (continuous_id.div_const 2)).neg

theorem szegoProj_invSzegoArcUpper {x : ℝ} (hx : x ∈ Set.Icc (-2 : ℝ) 2) :
    szegoProj (invSzegoArcUpper x) = x := by
  rw [Set.mem_Icc] at hx
  rw [invSzegoArcUpper_def, szegoProj_exp,
    Real.cos_arccos (by linarith) (by linarith)]
  ring

theorem szegoProj_invSzegoArcLower {x : ℝ} (hx : x ∈ Set.Icc (-2 : ℝ) 2) :
    szegoProj (invSzegoArcLower x) = x := by
  rw [← inv_invSzegoArcUpper, szegoProj_inv, szegoProj_invSzegoArcUpper hx]

/-- The inverse Szegő mapping `ν = Sz⁻¹(dγ)` on `Circle`, formed by averaging the upper and lower
semicircle pushforwards of `γ` so as to be invariant under `θ ↦ -θ` (Equation (2.3), line 131). -/
def invSzegoMap (γ : Measure ℝ) : Measure Circle :=
  ENNReal.ofReal (1 / 2) • γ.map invSzegoArcUpper +
    ENNReal.ofReal (1 / 2) • γ.map invSzegoArcLower

theorem invSzegoMap_def (γ : Measure ℝ) :
    invSzegoMap γ =
      ENNReal.ofReal (1 / 2) • γ.map invSzegoArcUpper +
        ENNReal.ofReal (1 / 2) • γ.map invSzegoArcLower := by rfl

/-- Conjugate invariance (`θ ↦ -θ` invariance, i.e. `z ↦ z⁻¹` invariance) of a measure `ξ` on
`Circle` (Section 2.1, line 122, and Theorem 2.1, line 139). -/
def IsConjInvariant (ξ : Measure Circle) : Prop :=
  ξ.map Inv.inv = ξ

theorem isConjInvariant_def (ξ : Measure Circle) :
    IsConjInvariant ξ ↔ ξ.map Inv.inv = ξ := Iff.rfl

theorem isConjInvariant_invSzegoMap (γ : Measure ℝ) :
    IsConjInvariant (invSzegoMap γ) := by
  rw [isConjInvariant_def, invSzegoMap_def, Measure.map_add _ _ continuous_inv.measurable,
    Measure.map_smul, Measure.map_smul,
    Measure.map_map continuous_inv.measurable continuous_invSzegoArcUpper.measurable,
    Measure.map_map continuous_inv.measurable continuous_invSzegoArcLower.measurable]
  · have h1 : Inv.inv ∘ invSzegoArcUpper = invSzegoArcLower := funext inv_invSzegoArcUpper
    have h2 : Inv.inv ∘ invSzegoArcLower = invSzegoArcUpper := funext inv_invSzegoArcLower
    rw [h1, h2, add_comm]
  · exact continuous_inv.aemeasurable
  · exact continuous_inv.aemeasurable

/-- Inverse Szegő mapping integration identity for conjugate-invariant continuous functions
(Equation (2.4), line 134):
`∫ z : Circle, h z ∂(invSzegoMap γ) = ∫ x : ℝ, h (invSzegoArcUpper x) ∂γ`. -/
theorem integral_invSzegoMap (γ : Measure ℝ) [IsFiniteMeasure γ] {h : Circle → ℝ}
    (hh : Continuous h) (hinv : ∀ z : Circle, h z⁻¹ = h z) :
    ∫ z : Circle, h z ∂invSzegoMap γ = ∫ x : ℝ, h (invSzegoArcUpper x) ∂γ := by
  have : IsFiniteMeasure (γ.map invSzegoArcUpper) :=
    Measure.isFiniteMeasure_map γ invSzegoArcUpper
  have : IsFiniteMeasure (γ.map invSzegoArcLower) :=
    Measure.isFiniteMeasure_map γ invSzegoArcLower
  have hint_u : Integrable h (γ.map invSzegoArcUpper) := by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hh.continuousOn
    exact Integrable.of_bound hh.aestronglyMeasurable C
      (Filter.Eventually.of_forall fun z ↦ hC z trivial)
  have hint_l : Integrable h (γ.map invSzegoArcLower) := by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hh.continuousOn
    exact Integrable.of_bound hh.aestronglyMeasurable C
      (Filter.Eventually.of_forall fun z ↦ hC z trivial)
  rw [invSzegoMap_def,
    integral_add_measure (hint_u.smul_measure ENNReal.ofReal_ne_top)
      (hint_l.smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure,
    integral_map continuous_invSzegoArcUpper.aemeasurable hh.aestronglyMeasurable,
    integral_map continuous_invSzegoArcLower.aemeasurable hh.aestronglyMeasurable,
    ENNReal.toReal_ofReal (by positivity)]
  have heq : (fun x : ℝ ↦ h (invSzegoArcLower x)) = fun x : ℝ ↦ h (invSzegoArcUpper x) := by
    ext x
    rw [← inv_invSzegoArcUpper, hinv]
  rw [heq]
  simp only [smul_eq_mul]
  ring

/-! ### Section 4 Density and Support Arc Definitions (Equations (4.2) and (4.4)–(4.6)) -/

/-- The rescaled absolutely continuous density `f_y(x) = f(2 x y⁻¹) χ_{[-y, y]}(x)` from
Equation (4.2) (Section 4, line 250). -/
def scaledSupportDensity (f : ℝ → ℝ) (y x : ℝ) : ℝ :=
  if x ∈ Set.Icc (-y) y then f (2 * x * y⁻¹) else 0

theorem scaledSupportDensity_def (f : ℝ → ℝ) (y x : ℝ) :
    scaledSupportDensity f y x = if x ∈ Set.Icc (-y) y then f (2 * x * y⁻¹) else 0 := by rfl

/-- Symmetry of `scaledSupportDensity f y`: if `f(-u) = f(u)` for all `u`, then
`f_y(-x) = f_y(x)` for all `x` (Section 4, line 251). -/
theorem scaledSupportDensity_neg {f : ℝ → ℝ} (hf : ∀ u, f (-u) = f u) (y x : ℝ) :
    scaledSupportDensity f y (-x) = scaledSupportDensity f y x := by
  simp only [scaledSupportDensity_def, Set.mem_Icc]
  have hmem : (-y ≤ -x ∧ -x ≤ y) ↔ (-y ≤ x ∧ x ≤ y) := by constructor <;> intro ⟨h1, h2⟩ <;>
    exact ⟨by linarith, by linarith⟩
  simp only [hmem]
  split_ifs with hx
  · rw [show 2 * -x * y⁻¹ = -(2 * x * y⁻¹) by ring, hf]
  · rfl

/-- The critical arc angle `θ_y = arccos(y / 2)` for `0 < y < 2` (Equation (4.6), line 283). -/
def szegoCriticalAngle (y : ℝ) : ℝ :=
  Real.arccos (y / 2)

theorem szegoCriticalAngle_def (y : ℝ) :
    szegoCriticalAngle y = Real.arccos (y / 2) := by rfl

/-- For `0 < y < 2`, `θ_y = arccos(y / 2) ∈ (0, π / 2)` (Equation (4.6), line 283). -/
theorem szegoCriticalAngle_mem_Ioo {y : ℝ} (hy0 : 0 < y) (hy2 : y < 2) :
    szegoCriticalAngle y ∈ Set.Ioo 0 (Real.pi / 2) := by
  rw [szegoCriticalAngle_def, Set.mem_Ioo]
  refine ⟨?_, ?_⟩
  · rw [Real.arccos_pos]
    linarith
  · rw [Real.arccos_lt_pi_div_two]
    linarith

/-- The upper-arc inverse Szegő density on `[θ_y, π - θ_y]` (Equation (4.5), `\label{eqn110}`,
line 281): `w_y(θ)|_{[θ_y, π - θ_y]} = 2 π |sin θ| f_y(2 cos θ) χ_{[θ_y, π - θ_y]}(θ)`. -/
def invSzegoArcDensityUpper (f : ℝ → ℝ) (y θ : ℝ) : ℝ :=
  if θ ∈ Set.Icc (szegoCriticalAngle y) (Real.pi - szegoCriticalAngle y) then
    2 * Real.pi * |Real.sin θ| * scaledSupportDensity f y (2 * Real.cos θ)
  else 0

/-- The two-band inverse Szegő density on `[θ_y, π - θ_y] ∪ [π + θ_y, 2π - θ_y]`
(Equations (4.4)–(4.5), `\label{eqn101}`, `\label{eqn110}`, lines 277–284). -/
def invSzegoArcDensity (f : ℝ → ℝ) (y θ : ℝ) : ℝ :=
  invSzegoArcDensityUpper f y θ +
    if θ ∈ Set.Icc (Real.pi + szegoCriticalAngle y) (2 * Real.pi - szegoCriticalAngle y) then
      2 * Real.pi * |Real.sin θ| * scaledSupportDensity f y (2 * Real.cos θ)
    else 0

/-! ### Section 2.1 (continued): Theorem 2.1 (Geronimus Direct Relations) -/

/-- Rescaled Chebyshev polynomials `C_m(x)` on `[-2, 2]` satisfying
`C_m(2 cos θ) = 2 cos(m θ) = z^m + z⁻ᵐ` on `Circle`. -/
def chebyshevC : ℕ → ℝ[X]
  | 0 => C 2
  | 1 => X
  | m + 2 => X * chebyshevC (m + 1) - chebyshevC m

@[simp]
theorem chebyshevC_zero : chebyshevC 0 = C 2 := by rfl

@[simp]
theorem chebyshevC_one : chebyshevC 1 = X := by rfl

@[simp]
theorem chebyshevC_add_two (m : ℕ) :
    chebyshevC (m + 2) = X * chebyshevC (m + 1) - chebyshevC m := by rfl

theorem coe_eval_chebyshevC_szegoProj (m : ℕ) (z : Circle) :
    (((chebyshevC m).eval (szegoProj z) : ℝ) : ℂ) =
      (z : ℂ) ^ m + starRingEnd ℂ ((z : ℂ) ^ m) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rcases m with _ | _ | m
    · simp
      norm_num
    · simp [coe_szegoProj_eq_add_conj]
    · have ih1 := ih (m + 1) (Nat.lt_succ_self (m + 1))
      have ih0 := ih m (Nat.lt_succ_of_le (Nat.le_succ m))
      rw [chebyshevC_add_two, eval_sub, eval_mul, eval_X, Complex.ofReal_sub, Complex.ofReal_mul,
        ih1, ih0, coe_szegoProj_eq_add_conj]
      have hz : (z : ℂ) * starRingEnd ℂ (z : ℂ) = 1 := by
        rw [← Circle.coe_inv_eq_conj, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one]
      calc
        ((z : ℂ) + (starRingEnd ℂ) (z : ℂ)) *
            ((z : ℂ) ^ (m + 1) + (starRingEnd ℂ) ((z : ℂ) ^ (m + 1))) -
            ((z : ℂ) ^ m + (starRingEnd ℂ) ((z : ℂ) ^ m))
          = (z : ℂ) ^ (m + 2) + (starRingEnd ℂ) ((z : ℂ) ^ (m + 2)) +
              ((z : ℂ) * (starRingEnd ℂ) (z : ℂ) - 1) *
                ((z : ℂ) ^ m + (starRingEnd ℂ) ((z : ℂ) ^ m)) := by
            simp only [pow_succ, map_mul]
            ring
        _ = (z : ℂ) ^ (m + 2) + (starRingEnd ℂ) ((z : ℂ) ^ (m + 2)) := by
            rw [hz, sub_self, zero_mul, add_zero]

/-- The Szegő-mapped monic orthogonal polynomial family `P_n(x)` on `γ = szegoMap ξ` constructed
from `opucPhi ξ (2 * n)` via `chebyshevC` (Simon, Theorem 13.1.5 / Equation (13.1.6)):
`(1 - α_{2n-1}) P_n(z + z⁻¹) = z⁻ⁿ Φ_{2n}(z) + z⁻ⁿ Φ_{2n}^*(z)`. -/
def szegoOPRL (ξ : Measure Circle) (n : ℕ) : ℝ[X] :=
  C (1 - (simonVerblunskyShift ξ (2 * n)).re)⁻¹ *
    ∑ k ∈ Finset.range (2 * n + 1),
      C ((Polynomial.opucPhi ξ (2 * n)).coeff k).re * chebyshevC (max k n - min k n)

theorem szegoOPRL_def (ξ : Measure Circle) (n : ℕ) :
    szegoOPRL ξ n =
      C (1 - (simonVerblunskyShift ξ (2 * n)).re)⁻¹ *
        ∑ k ∈ Finset.range (2 * n + 1),
          C ((Polynomial.opucPhi ξ (2 * n)).coeff k).re * chebyshevC (max k n - min k n) := by
  rfl

@[simp]
theorem szegoOPRL_zero (ξ : Measure Circle) : szegoOPRL ξ 0 = 1 := by
  rw [szegoOPRL_def, Nat.mul_zero, simonVerblunskyShift_zero, Finset.range_one,
    Finset.sum_singleton, max_self, min_self, Nat.sub_self,
    Polynomial.opucPhi_zero, Polynomial.coeff_zero_eq_eval_zero, eval_one,
    chebyshevC_zero, ← mul_assoc, ← C_mul, ← C_mul]
  have h1 : (1 - (-1 : ℂ).re)⁻¹ * (1 : ℂ).re * 2 = 1 := by norm_num
  rw [h1, C_1]

/-- Predicate stating that `P : ℕ → ℝ[X]` satisfies the Szegő–Geronimus Laurent relation with
`Polynomial.opucPhi ξ (2 * n)` and `Polynomial.opucPhiStar ξ (2 * n)` on `Circle`:
`(1 - Re(α_{2n-1})) P_n(2 Re z) = Re(z⁻ⁿ Φ_{2n}(z) + zⁿ conj(Φ_{2n}(z)))`
`= Re(z⁻ⁿ (Φ_{2n}(z) + Φ_{2n}^*(z)))`. -/
def IsSzegoOPRL (ξ : Measure Circle) (P : ℕ → ℝ[X]) : Prop :=
  ∀ (n : ℕ) (z : Circle),
    (P n).eval (szegoProj z) * (1 - (simonVerblunskyShift ξ (2 * n)).re) =
      (starRingEnd ℂ ((z : ℂ) ^ n) *
        ((Polynomial.opucPhi ξ (2 * n)).eval (z : ℂ) +
          (Polynomial.opucPhiStar ξ (2 * n)).eval (z : ℂ))).re

theorem isSzegoOPRL_def (ξ : Measure Circle) (P : ℕ → ℝ[X]) :
    IsSzegoOPRL ξ P ↔
      ∀ (n : ℕ) (z : Circle),
        (P n).eval (szegoProj z) * (1 - (simonVerblunskyShift ξ (2 * n)).re) =
          (starRingEnd ℂ ((z : ℂ) ^ n) *
            ((Polynomial.opucPhi ξ (2 * n)).eval (z : ℂ) +
              (Polynomial.opucPhiStar ξ (2 * n)).eval (z : ℂ))).re := Iff.rfl

private lemma star_pow_mul_opucPhi_add_opucPhiStar_im_eq_zero (ξ : Measure Circle) (n : ℕ)
    (z : Circle) :
    (starRingEnd ℂ ((z : ℂ) ^ n) *
      ((Polynomial.opucPhi ξ (2 * n)).eval (z : ℂ) +
        (Polynomial.opucPhiStar ξ (2 * n)).eval (z : ℂ))).im = 0 := by
  rw [Polynomial.opucPhiStar_def,
    Polynomial.eval_circleStar_circle (2 * n) (Polynomial.degree_opucPhi ξ (2 * n)).le z]
  have hz_one : (z : ℂ) * starRingEnd ℂ (z : ℂ) = 1 := by
    rw [← Circle.coe_inv_eq_conj, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one]
  have hz : (z : ℂ) ^ n * starRingEnd ℂ ((z : ℂ) ^ n) = 1 := by
    rw [map_pow, ← mul_pow, hz_one, one_pow]
  have hpow : starRingEnd ℂ ((z : ℂ) ^ n) * (z : ℂ) ^ (2 * n) = (z : ℂ) ^ n := by
    rw [show 2 * n = n + n by omega, pow_add]
    calc
      starRingEnd ℂ ((z : ℂ) ^ n) * ((z : ℂ) ^ n * (z : ℂ) ^ n)
        = ((z : ℂ) ^ n * starRingEnd ℂ ((z : ℂ) ^ n)) * (z : ℂ) ^ n := by ring
      _ = (z : ℂ) ^ n := by rw [hz, one_mul]
  have heq :
      starRingEnd ℂ ((z : ℂ) ^ n) *
        ((Polynomial.opucPhi ξ (2 * n)).eval (z : ℂ) +
          (z : ℂ) ^ (2 * n) * starRingEnd ℂ ((Polynomial.opucPhi ξ (2 * n)).eval (z : ℂ))) =
      starRingEnd ℂ ((z : ℂ) ^ n) * (Polynomial.opucPhi ξ (2 * n)).eval (z : ℂ) +
        starRingEnd ℂ (starRingEnd ℂ ((z : ℂ) ^ n) *
          (Polynomial.opucPhi ξ (2 * n)).eval (z : ℂ)) := by
    rw [mul_add, ← mul_assoc, hpow, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
  rw [heq, Complex.add_conj, Complex.ofReal_im]

private lemma coe_eval_eq_of_isSzegoOPRL {ξ : Measure Circle} {P : ℕ → ℝ[X]}
    (hP : IsSzegoOPRL ξ P) (n : ℕ) (z : Circle) :
    (((P n).eval (szegoProj z) * (1 - (simonVerblunskyShift ξ (2 * n)).re) : ℝ) : ℂ) =
      starRingEnd ℂ ((z : ℂ) ^ n) *
        ((Polynomial.opucPhi ξ (2 * n)).eval (z : ℂ) +
          (Polynomial.opucPhiStar ξ (2 * n)).eval (z : ℂ)) := by
  apply Complex.ext
  · rw [Complex.ofReal_re, hP n z]
  · rw [Complex.ofReal_im, star_pow_mul_opucPhi_add_opucPhiStar_im_eq_zero]

private lemma map_conj_opucPhi_of_real {ξ : Measure Circle} [IsFiniteMeasure ξ]
    (hsupp : ξ.support.Infinite) {α : ℕ → ℝ}
    (hα : ∀ k, simonVerblunsky ξ k = (α k : ℂ)) (m : ℕ) :
    (Polynomial.opucPhi ξ m).map (starRingEnd ℂ) = Polynomial.opucPhi ξ m ∧
      (Polynomial.opucPhiStar ξ m).map (starRingEnd ℂ) = Polynomial.opucPhiStar ξ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rcases ih with ⟨ih1, ih2⟩
    constructor
    · rw [opucPhi_succ_eq_sub_star_simonVerblunsky hsupp m, hα m, Complex.conj_ofReal,
        Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_X,
        Polynomial.map_C, Complex.conj_ofReal, ih1, ih2]
    · rw [opucPhiStar_succ_eq_sub_simonVerblunsky hsupp m, hα m,
        Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_X,
        Polynomial.map_C, Complex.conj_ofReal, ih1, ih2]

private lemma coe_re_coeff_opucPhi_of_real {ξ : Measure Circle} [IsFiniteMeasure ξ]
    (hsupp : ξ.support.Infinite) {α : ℕ → ℝ}
    (hα : ∀ k, simonVerblunsky ξ k = (α k : ℂ)) (m k : ℕ) :
    (((Polynomial.opucPhi ξ m).coeff k).re : ℂ) = (Polynomial.opucPhi ξ m).coeff k := by
  have hmap := (map_conj_opucPhi_of_real hsupp hα m).1
  have hcoeff := congrArg (fun p : ℂ[X] ↦ p.coeff k) hmap
  simp only [Polynomial.coeff_map] at hcoeff
  exact Complex.conj_eq_iff_re.mp hcoeff

/-- When all Verblunsky coefficients of `ξ` are real (`simonVerblunsky ξ k = (α k : ℂ)`), the
explicit polynomial family `szegoOPRL ξ` satisfies `IsSzegoOPRL ξ (szegoOPRL ξ)`. -/
theorem isSzegoOPRL_szegoOPRL {ξ : Measure Circle} [IsFiniteMeasure ξ]
    (hsupp : ξ.support.Infinite) {α : ℕ → ℝ}
    (hα : ∀ k, simonVerblunsky ξ k = (α k : ℂ)) :
    IsSzegoOPRL ξ (szegoOPRL ξ) := by
  intro n z
  have hpos : 0 < 1 - (simonVerblunskyShift ξ (2 * n)).re := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · have h2n : 2 * n = (2 * n - 1) + 1 := by omega
      rw [h2n, simonVerblunskyShift_succ, hα (2 * n - 1), Complex.ofReal_re]
      have hlt := norm_simonVerblunsky_lt_one hsupp (2 * n - 1)
      rw [hα (2 * n - 1), Complex.norm_real, Real.norm_eq_abs] at hlt
      linarith [(abs_lt.mp hlt).2]
  rw [szegoOPRL_def, eval_mul, eval_C, eval_finsetSum]
  have hcancel :
      (1 - (simonVerblunskyShift ξ (2 * n)).re)⁻¹ *
        (∑ x ∈ range (2 * n + 1),
          (C ((Polynomial.opucPhi ξ (2 * n)).coeff x).re *
            chebyshevC (max x n - min x n)).eval (szegoProj z)) *
        (1 - (simonVerblunskyShift ξ (2 * n)).re) =
      ∑ x ∈ range (2 * n + 1),
        ((Polynomial.opucPhi ξ (2 * n)).coeff x).re *
          (chebyshevC (max x n - min x n)).eval (szegoProj z) := by
    simp only [eval_mul, eval_C]
    rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
  rw [hcancel]
  have hz_unit : (z : ℂ) * starRingEnd ℂ (z : ℂ) = 1 := by
    rw [← Circle.coe_inv_eq_conj, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one]
  have hz_pow : ∀ m : ℕ, starRingEnd ℂ ((z : ℂ) ^ m) * (z : ℂ) ^ m = 1 := fun m ↦ by
    rw [map_pow, ← mul_pow, mul_comm, hz_unit, one_pow]
  have hterm : ∀ k ∈ range (2 * n + 1),
      ((((Polynomial.opucPhi ξ (2 * n)).coeff k).re *
        (chebyshevC (max k n - min k n)).eval (szegoProj z) : ℝ) : ℂ) =
      starRingEnd ℂ ((z : ℂ) ^ n) *
        ((Polynomial.opucPhi ξ (2 * n)).coeff k * (z : ℂ) ^ k +
          starRingEnd ℂ ((Polynomial.opucPhi ξ (2 * n)).coeff k) *
            (z : ℂ) ^ (2 * n - k)) := by
    intro k hk
    have hk_le : k ≤ 2 * n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hcoeff := coe_re_coeff_opucPhi_of_real hsupp hα (2 * n) k
    rw [Complex.ofReal_mul, hcoeff, coe_eval_chebyshevC_szegoProj]
    have hconj_coeff :
        starRingEnd ℂ ((Polynomial.opucPhi ξ (2 * n)).coeff k) =
          (Polynomial.opucPhi ξ (2 * n)).coeff k := by
      rw [← hcoeff, Complex.conj_ofReal]
    rw [hconj_coeff, ← mul_add, mul_left_comm]
    congr 1
    rcases le_total k n with hkn | hnk
    · rw [max_eq_right hkn, min_eq_left hkn]
      have h2 : starRingEnd ℂ ((z : ℂ) ^ n) * (z : ℂ) ^ (2 * n - k) =
          (z : ℂ) ^ (n - k) := by
        have hsplit : (z : ℂ) ^ (2 * n - k) = (z : ℂ) ^ n * (z : ℂ) ^ (n - k) := by
          rw [← pow_add, show n + (n - k) = 2 * n - k by omega]
        rw [hsplit, ← mul_assoc, hz_pow n, one_mul]
      have h3 : starRingEnd ℂ ((z : ℂ) ^ n) * (z : ℂ) ^ k =
          starRingEnd ℂ ((z : ℂ) ^ (n - k)) := by
        have hsplit : starRingEnd ℂ ((z : ℂ) ^ n) =
            starRingEnd ℂ ((z : ℂ) ^ (n - k)) * starRingEnd ℂ ((z : ℂ) ^ k) := by
          rw [← map_mul, ← pow_add, show n - k + k = n by omega]
        rw [hsplit, mul_assoc, hz_pow k, mul_one]
      rw [mul_add, h3, h2, add_comm]
    · rw [max_eq_left hnk, min_eq_right hnk]
      have h1 : starRingEnd ℂ ((z : ℂ) ^ n) * (z : ℂ) ^ k = (z : ℂ) ^ (k - n) := by
        have hsplit : (z : ℂ) ^ k = (z : ℂ) ^ n * (z : ℂ) ^ (k - n) := by
          rw [← pow_add, show n + (k - n) = k by omega]
        rw [hsplit, ← mul_assoc, hz_pow n, one_mul]
      have h2 : starRingEnd ℂ ((z : ℂ) ^ n) * (z : ℂ) ^ (2 * n - k) =
          starRingEnd ℂ ((z : ℂ) ^ (k - n)) := by
        have hsplit : starRingEnd ℂ ((z : ℂ) ^ n) =
            starRingEnd ℂ ((z : ℂ) ^ (k - n)) * starRingEnd ℂ ((z : ℂ) ^ (2 * n - k)) := by
          rw [← map_mul, ← pow_add, show k - n + (2 * n - k) = n by omega]
        rw [hsplit, mul_assoc, hz_pow (2 * n - k), mul_one]
      rw [mul_add, h1, h2]
  have hsum_coe :
      (((∑ x ∈ range (2 * n + 1),
        ((Polynomial.opucPhi ξ (2 * n)).coeff x).re *
          (chebyshevC (max x n - min x n)).eval (szegoProj z) : ℝ)) : ℂ) =
      starRingEnd ℂ ((z : ℂ) ^ n) *
        ((Polynomial.opucPhi ξ (2 * n)).eval (z : ℂ) +
          (Polynomial.opucPhiStar ξ (2 * n)).eval (z : ℂ)) := by
    rw [Complex.ofReal_sum, Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_add_distrib]
    congr 1
    have hphi : (Polynomial.opucPhi ξ (2 * n)).eval (z : ℂ) =
        ∑ k ∈ range (2 * n + 1), (Polynomial.opucPhi ξ (2 * n)).coeff k * (z : ℂ) ^ k := by
      rw [Polynomial.eval_eq_sum_range'
        (Nat.lt_succ_of_le (Polynomial.natDegree_le_of_degree_le
          (Polynomial.degree_opucPhi ξ (2 * n)).le))]
    have hstar : (Polynomial.opucPhiStar ξ (2 * n)).eval (z : ℂ) =
        ∑ k ∈ range (2 * n + 1),
          starRingEnd ℂ ((Polynomial.opucPhi ξ (2 * n)).coeff k) * (z : ℂ) ^ (2 * n - k) := by
      rw [Polynomial.opucPhiStar_def, Polynomial.circleStar_def, Polynomial.eval_finsetSum]
      simp_rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      rw [← Finset.sum_range_reflect
        (fun k ↦ starRingEnd ℂ ((Polynomial.opucPhi ξ (2 * n)).coeff (2 * n - k)) * (z : ℂ) ^ k)
        (2 * n + 1)]
      simp only [Nat.add_sub_cancel]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_le : k ≤ 2 * n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [Nat.sub_sub_self hk_le]
    rw [hphi, hstar]
  exact congrArg Complex.re hsum_coe

/-- Inner product of `Φ_m` with `Φ_m^*`:
`⟨Φ_m, Φ_m^*⟩_{dξ} = -conj(α_{m-1}(dξ)) ‖Φ_m‖_{dξ}²`. -/
theorem circlePolyInner_opucPhi_opucPhiStar {ξ : Measure Circle} [IsFiniteMeasure ξ]
    (hsupp : ξ.support.Infinite) (m : ℕ) :
    MeasureTheory.circlePolyInner ξ (Polynomial.opucPhi ξ m) (Polynomial.opucPhiStar ξ m) =
      -starRingEnd ℂ (simonVerblunskyShift ξ m) * (Polynomial.opucNormSq ξ m : ℂ) := by
  rw [Polynomial.opucPhiStar_def, Polynomial.circleStar_def, Finset.sum_range_succ,
    MeasureTheory.circlePolyInner_add_right, MeasureTheory.circlePolyInner_sum_right]
  have hsum0 :
      ∑ i ∈ range m,
        MeasureTheory.circlePolyInner ξ (Polynomial.opucPhi ξ m)
          (C (starRingEnd ℂ ((Polynomial.opucPhi ξ m).coeff (m - i))) * X ^ i) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [MeasureTheory.circlePolyInner_C_mul_right,
      Polynomial.opucPhi_orthog_X_pow hsupp m (Finset.mem_range.mp hi), mul_zero]
  rw [hsum0, zero_add, Nat.sub_self, MeasureTheory.circlePolyInner_C_mul_right,
    RingHomCompTriple.comp_apply, RingHom.id_apply, Polynomial.coeff_zero_eq_eval_zero,
    Polynomial.eval_zero_opucPhi,
    ← MeasureTheory.circlePolyInner_conj_symm ξ (X ^ m),
    ← Polynomial.opucPhi_inner_self_eq_X_pow hsupp m,
    ← Polynomial.coe_opucNormSq, Complex.conj_ofReal, simonVerblunskyShift_def, map_neg,
    RingHomCompTriple.comp_apply, RingHom.id_apply, neg_neg]

theorem circlePolyInner_opucPhiStar_opucPhi {ξ : Measure Circle} [IsFiniteMeasure ξ]
    (hsupp : ξ.support.Infinite) (m : ℕ) :
    MeasureTheory.circlePolyInner ξ (Polynomial.opucPhiStar ξ m) (Polynomial.opucPhi ξ m) =
      -simonVerblunskyShift ξ m * (Polynomial.opucNormSq ξ m : ℂ) := by
  rw [← MeasureTheory.circlePolyInner_conj_symm, circlePolyInner_opucPhi_opucPhiStar hsupp m,
    map_mul, map_neg, RingHomCompTriple.comp_apply, RingHom.id_apply, Complex.conj_ofReal]

private lemma circlePolyInner_X_mul_opucPhiStar_opucPhi_succ {ξ : Measure Circle}
    [IsFiniteMeasure ξ] (hsupp : ξ.support.Infinite) (k : ℕ) :
    MeasureTheory.circlePolyInner ξ
        (X * Polynomial.opucPhiStar ξ k) (Polynomial.opucPhi ξ (k + 1)) =
      -simonVerblunskyShift ξ k * (Polynomial.opucNormSq ξ (k + 1) : ℂ) := by
  have hconj :
      MeasureTheory.circlePolyInner ξ
          (Polynomial.opucPhi ξ (k + 1)) (X * Polynomial.opucPhiStar ξ k) =
        -starRingEnd ℂ (simonVerblunskyShift ξ k) * (Polynomial.opucNormSq ξ (k + 1) : ℂ) := by
    rw [Polynomial.opucPhiStar_def, Polynomial.circleStar_def, Finset.sum_range_succ,
      mul_add, Finset.mul_sum, MeasureTheory.circlePolyInner_add_right,
      MeasureTheory.circlePolyInner_sum_right]
    have hsum0 :
        ∑ i ∈ range k,
          MeasureTheory.circlePolyInner ξ (Polynomial.opucPhi ξ (k + 1))
            (X * (C (starRingEnd ℂ ((Polynomial.opucPhi ξ k).coeff (k - i))) * X ^ i)) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hrw :
          X * (C (starRingEnd ℂ ((Polynomial.opucPhi ξ k).coeff (k - i))) * X ^ i) =
            C (starRingEnd ℂ ((Polynomial.opucPhi ξ k).coeff (k - i))) * X ^ (i + 1) := by
        rw [pow_succ']; ring
      rw [hrw, MeasureTheory.circlePolyInner_C_mul_right,
        Polynomial.opucPhi_orthog_X_pow hsupp (k + 1)
          (Nat.succ_lt_succ (Finset.mem_range.mp hi)),
        mul_zero]
    have htop :
        X * (C (starRingEnd ℂ ((Polynomial.opucPhi ξ k).coeff (k - k))) * X ^ k) =
          C (starRingEnd ℂ ((Polynomial.opucPhi ξ k).coeff 0)) * X ^ (k + 1) := by
      rw [Nat.sub_self, pow_succ']; ring
    rw [hsum0, zero_add, htop, MeasureTheory.circlePolyInner_C_mul_right,
      RingHomCompTriple.comp_apply, RingHom.id_apply, Polynomial.coeff_zero_eq_eval_zero,
      Polynomial.eval_zero_opucPhi,
      ← MeasureTheory.circlePolyInner_conj_symm ξ (X ^ (k + 1)),
      ← Polynomial.opucPhi_inner_self_eq_X_pow hsupp (k + 1),
      ← Polynomial.coe_opucNormSq, Complex.conj_ofReal, simonVerblunskyShift_def, map_neg,
      RingHomCompTriple.comp_apply, RingHom.id_apply, neg_neg]
  rw [← MeasureTheory.circlePolyInner_conj_symm, hconj, map_mul, map_neg,
    RingHomCompTriple.comp_apply, RingHom.id_apply, Complex.conj_ofReal]

private lemma circlePolyInner_X_mul_opucPhi_self {ξ : Measure Circle} [IsFiniteMeasure ξ]
    (hsupp : ξ.support.Infinite) (m : ℕ) :
    MeasureTheory.circlePolyInner ξ (X * Polynomial.opucPhi ξ m) (Polynomial.opucPhi ξ m) =
      -starRingEnd ℂ (simonVerblunsky ξ m) * simonVerblunskyShift ξ m *
        (Polynomial.opucNormSq ξ m : ℂ) := by
  have hX :
      X * Polynomial.opucPhi ξ m =
        Polynomial.opucPhi ξ (m + 1) +
          C (starRingEnd ℂ (simonVerblunsky ξ m)) * Polynomial.opucPhiStar ξ m :=
    eq_add_of_sub_eq (opucPhi_succ_eq_sub_star_simonVerblunsky hsupp m).symm
  have horth :
      MeasureTheory.circlePolyInner ξ (Polynomial.opucPhi ξ (m + 1)) (Polynomial.opucPhi ξ m) = 0 :=
    Polynomial.opucPhi_orthog_of_degree_lt hsupp (m + 1)
      (by rw [Polynomial.degree_opucPhi]; exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_self m))
  rw [hX, MeasureTheory.circlePolyInner_add_left, horth, zero_add,
    MeasureTheory.circlePolyInner_C_mul_left, circlePolyInner_opucPhiStar_opucPhi hsupp m]
  ring

private lemma circlePolyInner_X_mul_opucPhi_opucPhiStar {ξ : Measure Circle} [IsFiniteMeasure ξ]
    (hsupp : ξ.support.Infinite) (m : ℕ) :
    MeasureTheory.circlePolyInner ξ (X * Polynomial.opucPhi ξ m) (Polynomial.opucPhiStar ξ m) =
      starRingEnd ℂ (simonVerblunsky ξ m) * (Polynomial.opucNormSq ξ m : ℂ) := by
  have hX :
      X * Polynomial.opucPhi ξ m =
        Polynomial.opucPhi ξ (m + 1) +
          C (starRingEnd ℂ (simonVerblunsky ξ m)) * Polynomial.opucPhiStar ξ m :=
    eq_add_of_sub_eq (opucPhi_succ_eq_sub_star_simonVerblunsky hsupp m).symm
  have horth :
      MeasureTheory.circlePolyInner ξ
          (Polynomial.opucPhi ξ (m + 1)) (Polynomial.opucPhiStar ξ m) = 0 :=
    Polynomial.opucPhi_orthog_of_degree_lt hsupp (m + 1)
      (lt_of_le_of_lt (Polynomial.degree_opucPhiStar_le ξ m)
        (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self m)))
  rw [hX, MeasureTheory.circlePolyInner_add_left, horth, zero_add,
    MeasureTheory.circlePolyInner_C_mul_left, Polynomial.circlePolyInner_opucPhiStar_self,
    ← Polynomial.coe_opucNormSq]

private lemma circlePolyInner_X_mul_opucPhiStar_self {ξ : Measure Circle} [IsFiniteMeasure ξ]
    (hsupp : ξ.support.Infinite) (m : ℕ) :
    MeasureTheory.circlePolyInner ξ
        (X * Polynomial.opucPhiStar ξ m) (Polynomial.opucPhiStar ξ m) =
      -starRingEnd ℂ (simonVerblunsky ξ m) * simonVerblunskyShift ξ m *
        (Polynomial.opucNormSq ξ m : ℂ) := by
  have hdeg1 : (Polynomial.opucPhiStar ξ m).degree ≤ ((m + 1 : ℕ) : WithBot ℕ) :=
    (Polynomial.degree_opucPhiStar_le ξ m).trans
      (WithBot.coe_le_coe.mpr (Nat.le_succ m))
  have hdeg2 : (X * Polynomial.opucPhiStar ξ m).degree ≤ ((m + 1 : ℕ) : WithBot ℕ) := by
    calc
      (X * Polynomial.opucPhiStar ξ m).degree
        ≤ (X : ℂ[X]).degree + (Polynomial.opucPhiStar ξ m).degree := Polynomial.degree_mul_le _ _
      _ ≤ 1 + (m : WithBot ℕ) :=
        add_le_add Polynomial.degree_X_le (Polynomial.degree_opucPhiStar_le ξ m)
      _ = ((m + 1 : ℕ) : WithBot ℕ) := by rw [add_comm]; norm_cast
  have hstar1 :
      Polynomial.circleStar (m + 1) (Polynomial.opucPhiStar ξ m) =
        X * Polynomial.opucPhi ξ m := by
    rw [Polynomial.circleStar_succ_of_degree_le (Polynomial.degree_opucPhiStar_le ξ m),
      Polynomial.opucPhiStar_def,
      Polynomial.circleStar_circleStar (Polynomial.degree_opucPhi ξ m).le]
  have hstar2 :
      Polynomial.circleStar (m + 1) (X * Polynomial.opucPhiStar ξ m) =
        Polynomial.opucPhi ξ m := by
    rw [Polynomial.circleStar_succ_X_mul, Polynomial.opucPhiStar_def,
      Polynomial.circleStar_circleStar (Polynomial.degree_opucPhi ξ m).le]
  rw [← Polynomial.circlePolyInner_circleStar_circleStar ξ hdeg1 hdeg2, hstar1, hstar2,
    circlePolyInner_X_mul_opucPhi_self hsupp m]

private lemma circlePolyInner_X_mul_opucPhiStar_opucPhi {ξ : Measure Circle} [IsFiniteMeasure ξ]
    (hsupp : ξ.support.Infinite) (m : ℕ) :
    MeasureTheory.circlePolyInner ξ (X * Polynomial.opucPhiStar ξ m) (Polynomial.opucPhi ξ m) =
      if m = 0 then starRingEnd ℂ (simonVerblunsky ξ 0) * (Polynomial.opucNormSq ξ 0 : ℂ)
      else
        (simonVerblunsky ξ (m - 1) * starRingEnd ℂ (simonVerblunsky ξ m) *
            simonVerblunsky ξ (m - 1) -
          ((1 - ‖simonVerblunsky ξ (m - 1)‖ ^ 2 : ℝ) : ℂ) *
            simonVerblunskyShift ξ (m - 1)) *
          (Polynomial.opucNormSq ξ m : ℂ) := by
  rcases m with _ | k
  · have h0 := circlePolyInner_X_mul_opucPhi_opucPhiStar hsupp 0
    simpa only [↓reduceIte, Polynomial.opucPhiStar_zero, Polynomial.opucPhi_zero] using h0
  · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have hinv := Polynomial.opucPhiStar_succ_eq_inverse hsupp k
    have hva : starRingEnd ℂ (Polynomial.verblunskyAlpha ξ (k + 1)) = -simonVerblunsky ξ k := by
      simp [simonVerblunsky_def]
    rw [hva, ← one_sub_norm_simonVerblunsky_sq_eq_opucRho] at hinv
    have hX :
        X * Polynomial.opucPhiStar ξ (k + 1) =
          C (-simonVerblunsky ξ k) * (X * Polynomial.opucPhi ξ (k + 1)) +
            C ((1 - ‖simonVerblunsky ξ k‖ ^ 2 : ℝ) : ℂ) * (X * Polynomial.opucPhiStar ξ k) := by
      rw [hinv]
      ring
    rw [hX, MeasureTheory.circlePolyInner_add_left, MeasureTheory.circlePolyInner_C_mul_left,
      MeasureTheory.circlePolyInner_C_mul_left,
      circlePolyInner_X_mul_opucPhi_self hsupp (k + 1),
      circlePolyInner_X_mul_opucPhiStar_opucPhi_succ hsupp k, simonVerblunskyShift_succ]
    ring

private lemma simonVerblunskyShift_two_mul_of_real {ξ : Measure Circle} [IsFiniteMeasure ξ]
    (hsupp : ξ.support.Infinite) {α : ℕ → ℝ}
    (hα : ∀ k, simonVerblunsky ξ k = (α k : ℂ)) (n : ℕ) :
    simonVerblunskyShift ξ (2 * n) = ((if n = 0 then -1 else α (2 * n - 1) : ℝ) : ℂ) ∧
      (simonVerblunskyShift ξ (2 * n)).re = (if n = 0 then -1 else α (2 * n - 1)) ∧
      0 < 1 - (if n = 0 then -1 else α (2 * n - 1)) := by
  have h1 : simonVerblunskyShift ξ (2 * n) = ((if n = 0 then -1 else α (2 * n - 1) : ℝ) : ℂ) := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · have h2n : 2 * n = (2 * n - 1) + 1 := by omega
      simp only [hn, ↓reduceIte]
      conv_lhs => rw [h2n, simonVerblunskyShift_succ, hα (2 * n - 1)]
  refine ⟨h1, by rw [h1, Complex.ofReal_re], ?_⟩
  rcases eq_or_ne n 0 with rfl | hn
  · norm_num
  · simp only [hn, ↓reduceIte]
    have hlt := norm_simonVerblunsky_lt_one hsupp (2 * n - 1)
    rw [hα (2 * n - 1), Complex.norm_real, Real.norm_eq_abs] at hlt
    linarith [(abs_lt.mp hlt).2]

/-- Squared norm formula for any Szegő-mapped orthogonal polynomial family `P` satisfying
`IsSzegoOPRL ξ P` when `ξ` has real Verblunsky coefficients `simonVerblunsky ξ k = (α k : ℂ)`:
`(1 - α_{2n-1}) ‖P_n‖_{dγ}² = 2 ‖Φ_{2n}‖_{dξ}²`, i.e.,
`‖P_0‖_{dγ}² = ‖Φ_0‖_{dξ}²` and `‖P_n‖_{dγ}² = (2 / (1 - α_{2n-1})) ‖Φ_{2n}‖_{dξ}²` for `n ≥ 1`. -/
theorem oprlNormSq_szegoMap {ξ : Measure Circle} [IsFiniteMeasure ξ]
    (hsupp : ξ.support.Infinite) {α : ℕ → ℝ}
    (hα : ∀ k, simonVerblunsky ξ k = (α k : ℂ)) {P : ℕ → ℝ[X]}
    (hP : IsSzegoOPRL ξ P) (n : ℕ) :
    oprlNormSq (szegoMap ξ) P n =
      (2 / (1 - (if n = 0 then -1 else α (2 * n - 1)))) *
        Polynomial.opucNormSq ξ (2 * n) := by
  let α2n_1 : ℝ := if n = 0 then -1 else α (2 * n - 1)
  obtain ⟨hshift_eq, hshift_re, hpos⟩ := simonVerblunskyShift_two_mul_of_real hsupp hα n
  let Ψ : ℂ[X] := Polynomial.opucPhi ξ (2 * n) + Polynomial.opucPhiStar ξ (2 * n)
  have hpoint : ∀ z : Circle,
      ((P n).eval (szegoProj z) * (P n).eval (szegoProj z)) * (1 - α2n_1) ^ 2 =
        (Ψ.eval (z : ℂ) * starRingEnd ℂ (Ψ.eval (z : ℂ))).re := by
    intro z
    have hcoe := coe_eval_eq_of_isSzegoOPRL hP n z
    rw [hshift_re] at hcoe
    have hmul := congrArg (fun w : ℂ ↦ (w * starRingEnd ℂ w).re) hcoe
    simp only [← Complex.ofReal_mul, Complex.conj_ofReal, Complex.ofReal_re] at hmul
    have hunit :
        (starRingEnd ℂ ((z : ℂ) ^ n) * Ψ.eval (z : ℂ)) *
          starRingEnd ℂ (starRingEnd ℂ ((z : ℂ) ^ n) * Ψ.eval (z : ℂ)) =
        Ψ.eval (z : ℂ) * starRingEnd ℂ (Ψ.eval (z : ℂ)) := by
      have hz_one : (z : ℂ) * starRingEnd ℂ (z : ℂ) = 1 := by
        rw [← Circle.coe_inv_eq_conj, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one]
      have hz : (z : ℂ) ^ n * starRingEnd ℂ ((z : ℂ) ^ n) = 1 := by
        rw [map_pow, ← mul_pow, hz_one, one_pow]
      rw [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
      calc
        (starRingEnd ℂ ((z : ℂ) ^ n) * Ψ.eval (z : ℂ)) *
            ((z : ℂ) ^ n * starRingEnd ℂ (Ψ.eval (z : ℂ)))
          = ((z : ℂ) ^ n * starRingEnd ℂ ((z : ℂ) ^ n)) *
              (Ψ.eval (z : ℂ) * starRingEnd ℂ (Ψ.eval (z : ℂ))) := by ring
        _ = Ψ.eval (z : ℂ) * starRingEnd ℂ (Ψ.eval (z : ℂ)) := by rw [hz, one_mul]
    dsimp [Ψ] at hunit ⊢
    rw [eval_add] at hunit
    rw [hunit] at hmul
    calc
      (P n).eval (szegoProj z) * (P n).eval (szegoProj z) * (1 - α2n_1) ^ 2
        = (P n).eval (szegoProj z) * (1 - α2n_1) *
            ((P n).eval (szegoProj z) * (1 - α2n_1)) := by ring
      _ = ((Polynomial.opucPhi ξ (2 * n) + Polynomial.opucPhiStar ξ (2 * n)).eval (z : ℂ) *
            starRingEnd ℂ
              ((Polynomial.opucPhi ξ (2 * n) +
                Polynomial.opucPhiStar ξ (2 * n)).eval (z : ℂ))).re := by
          simpa only [eval_add] using hmul
  have hint_inner :
      (MeasureTheory.circlePolyInner ξ Ψ Ψ).re =
        2 * (1 - α2n_1) * Polynomial.opucNormSq ξ (2 * n) := by
    dsimp [Ψ]
    rw [MeasureTheory.circlePolyInner_add_left, MeasureTheory.circlePolyInner_add_right,
      MeasureTheory.circlePolyInner_add_right,
      Polynomial.circlePolyInner_opucPhiStar_self, ← Polynomial.coe_opucNormSq,
      circlePolyInner_opucPhi_opucPhiStar hsupp (2 * n),
      circlePolyInner_opucPhiStar_opucPhi hsupp (2 * n),
      hshift_eq, Complex.conj_ofReal]
    simp only [Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero]
    ring
  have hint_eq :
      oprlNormSq (szegoMap ξ) P n * (1 - α2n_1) ^ 2 =
        (MeasureTheory.circlePolyInner ξ Ψ Ψ).re := by
    have hsm : AEStronglyMeasurable (fun x : ℝ ↦ (P n).eval x * (P n).eval x) (szegoMap ξ) :=
      ((P n).continuous.mul (P n).continuous).aestronglyMeasurable
    rw [oprlNormSq_def, realPolyInner_def, integral_szegoMap ξ hsm, ← integral_mul_const]
    simp_rw [hpoint]
    rw [MeasureTheory.circlePolyInner_def]
    exact Complex.reCLM.integral_comp_comm
      (MeasureTheory.integrable_mul_star_eval_circle ξ Ψ Ψ)
  rw [hint_inner] at hint_eq
  have hne : 1 - α2n_1 ≠ 0 := hpos.ne'
  calc
    oprlNormSq (szegoMap ξ) P n
      = (oprlNormSq (szegoMap ξ) P n * (1 - α2n_1) ^ 2) / (1 - α2n_1) ^ 2 := by
        rw [mul_div_cancel_right₀ _ (pow_ne_zero 2 hne)]
    _ = (2 * (1 - α2n_1) * Polynomial.opucNormSq ξ (2 * n)) / (1 - α2n_1) ^ 2 := by
        rw [hint_eq]
    _ = (2 / (1 - α2n_1)) * Polynomial.opucNormSq ξ (2 * n) := by
        field_simp [hne]

@[simp]
theorem oprlNormSq_szegoMap_zero {ξ : Measure Circle} [IsProbabilityMeasure ξ]
    (hsupp : ξ.support.Infinite) {α : ℕ → ℝ}
    (hα : ∀ k, simonVerblunsky ξ k = (α k : ℂ)) {P : ℕ → ℝ[X]}
    (hP : IsSzegoOPRL ξ P) :
    oprlNormSq (szegoMap ξ) P 0 = 1 := by
  rw [oprlNormSq_szegoMap hsupp hα hP 0, Polynomial.opucNormSq_zero]
  simp
  norm_num

theorem oprlNormSq_szegoMap_succ {ξ : Measure Circle} [IsFiniteMeasure ξ]
    (hsupp : ξ.support.Infinite) {α : ℕ → ℝ}
    (hα : ∀ k, simonVerblunsky ξ k = (α k : ℂ)) {P : ℕ → ℝ[X]}
    (hP : IsSzegoOPRL ξ P) (n : ℕ) :
    oprlNormSq (szegoMap ξ) P (n + 1) =
      (2 / (1 - α (2 * n + 1))) * Polynomial.opucNormSq ξ (2 * (n + 1)) := by
  rw [oprlNormSq_szegoMap hsupp hα hP (n + 1)]
  simp [show 2 * (n + 1) - 1 = 2 * n + 1 by omega]

/-- Geronimus direct relation formula for `a_{n+1}(dγ)²` (Theorem 2.1, Equation (2.5), `\label{an}`,
and Section 4, Equation (4.8), `\label{eqn100}`, lines 293 and 639):
`a_{n+1}² = (1 - α_{2n-1})(1 - α_{2n}²)(1 + α_{2n+1})` with `α_{-1} = -1`. -/
def geronimusRecASq (α : ℕ → ℝ) (n : ℕ) : ℝ :=
  (1 - (if n = 0 then -1 else α (2 * n - 1))) * (1 - α (2 * n) ^ 2) * (1 + α (2 * n + 1))

theorem geronimusRecASq_def (α : ℕ → ℝ) (n : ℕ) :
    geronimusRecASq α n =
      (1 - (if n = 0 then -1 else α (2 * n - 1))) *
        (1 - α (2 * n) ^ 2) * (1 + α (2 * n + 1)) := by rfl

/-- Geronimus direct relation formula for `b_{n+1}(dγ)` (Theorem 2.1, Equation (2.6), `\label{bn}`):
`b_{n+1} = (1 - α_{2n-1}) α_{2n} - (1 + α_{2n-1}) α_{2n-2}` with `α_{-1} = -1`. -/
def geronimusRecB (α : ℕ → ℝ) (n : ℕ) : ℝ :=
  (1 - (if n = 0 then -1 else α (2 * n - 1))) * α (2 * n) -
    (1 + (if n = 0 then -1 else α (2 * n - 1))) * (if n = 0 then 0 else α (2 * n - 2))

theorem geronimusRecB_def (α : ℕ → ℝ) (n : ℕ) :
    geronimusRecB α n =
      (1 - (if n = 0 then -1 else α (2 * n - 1))) * α (2 * n) -
        (1 + (if n = 0 then -1 else α (2 * n - 1))) *
          (if n = 0 then 0 else α (2 * n - 2)) := by rfl

/-- **Theorem 2.1, Part 1 (Geronimus direct relation for `a_{n+1}²`, `\label{directgeronimus}`,
Equation (2.5), `\label{an}`, and Section 4 Equation (4.8), `\label{eqn100}`)**:
For any measure `ξ : Measure Circle` with infinite support and real Verblunsky coefficients
`simonVerblunsky ξ k = (α k : ℂ)`, and any polynomial family `P` satisfying `IsSzegoOPRL ξ P`
(such as `P = szegoOPRL ξ`), the recursion coefficients on `γ = szegoMap ξ` satisfy
`oprlRecA (szegoMap ξ) P (n + 1) ^ 2 = geronimusRecASq α n`. -/
theorem oprlRecA_sq_szegoMap_eq_geronimusRecASq {ξ : Measure Circle} [IsFiniteMeasure ξ]
    (hsupp : ξ.support.Infinite) {α : ℕ → ℝ}
    (hα : ∀ k, simonVerblunsky ξ k = (α k : ℂ)) {P : ℕ → ℝ[X]}
    (hP : IsSzegoOPRL ξ P) (n : ℕ) :
    oprlRecA (szegoMap ξ) P (n + 1) ^ 2 = geronimusRecASq α n := by
  let α2n_1 : ℝ := if n = 0 then -1 else α (2 * n - 1)
  obtain ⟨-, -, h1_sub_prev⟩ := simonVerblunskyShift_two_mul_of_real hsupp hα n
  have hlt_even : |α (2 * n)| < 1 := by
    have hlt := norm_simonVerblunsky_lt_one hsupp (2 * n)
    rwa [hα (2 * n), Complex.norm_real, Real.norm_eq_abs] at hlt
  have hlt_odd : |α (2 * n + 1)| < 1 := by
    have hlt := norm_simonVerblunsky_lt_one hsupp (2 * n + 1)
    rwa [hα (2 * n + 1), Complex.norm_real, Real.norm_eq_abs] at hlt
  have h1_sub_odd : 0 < 1 - α (2 * n + 1) := by linarith [(abs_lt.mp hlt_odd).2]
  have h1_add_odd : 0 < 1 + α (2 * n + 1) := by linarith [(abs_lt.mp hlt_odd).1]
  have h1_sub_even_sq : 0 < 1 - α (2 * n) ^ 2 := by
    have h1 : α (2 * n) ^ 2 < 1 ^ 2 :=
      sq_lt_sq.mpr (by simpa using hlt_even)
    linarith
  have hnorm_step :
      Polynomial.opucNormSq ξ (2 * (n + 1)) =
        (1 - α (2 * n + 1) ^ 2) * (1 - α (2 * n) ^ 2) *
          Polynomial.opucNormSq ξ (2 * n) := by
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega,
      Polynomial.opucNormSq_succ hsupp (2 * n + 1),
      Polynomial.opucNormSq_succ hsupp (2 * n),
      ← norm_simonVerblunsky, ← norm_simonVerblunsky,
      hα (2 * n + 1), hα (2 * n), Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, mul_assoc]
  have hratio :
      oprlNormSq (szegoMap ξ) P (n + 1) / oprlNormSq (szegoMap ξ) P n =
        geronimusRecASq α n := by
    rw [oprlNormSq_szegoMap_succ hsupp hα hP n, oprlNormSq_szegoMap hsupp hα hP n,
      hnorm_step, geronimusRecASq_def]
    change (2 / (1 - α (2 * n + 1)) *
        ((1 - α (2 * n + 1) ^ 2) * (1 - α (2 * n) ^ 2) * Polynomial.opucNormSq ξ (2 * n))) /
      (2 / (1 - α2n_1) * Polynomial.opucNormSq ξ (2 * n)) =
      (1 - α2n_1) * (1 - α (2 * n) ^ 2) * (1 + α (2 * n + 1))
    have hnorm_ne : Polynomial.opucNormSq ξ (2 * n) ≠ 0 :=
      (Polynomial.opucNormSq_pos hsupp (2 * n)).ne'
    have hodd_ne : 1 - α (2 * n + 1) ≠ 0 := h1_sub_odd.ne'
    have hprev_ne : 1 - α2n_1 ≠ 0 := h1_sub_prev.ne'
    field_simp [hnorm_ne, hodd_ne, hprev_ne]
    ring
  have hnonneg : 0 ≤ geronimusRecASq α n := by
    rw [geronimusRecASq_def]
    exact mul_nonneg (mul_nonneg h1_sub_prev.le h1_sub_even_sq.le) h1_add_odd.le
  rw [oprlRecA_succ, hratio, Real.sq_sqrt hnonneg]

/-- **Theorem 2.1, Part 2 (Geronimus direct relation for `b_{n+1}`, `\label{directgeronimus}`,
Equation (2.6), `\label{bn}`)**:
For any conjugate-invariant measure `ξ : Measure Circle` with infinite support and real Verblunsky
coefficients `simonVerblunsky ξ k = (α k : ℂ)`, and any polynomial family `P` satisfying
`IsSzegoOPRL ξ P` (such as `P = szegoOPRL ξ`), the recursion coefficients on `γ = szegoMap ξ`
satisfy `oprlRecB (szegoMap ξ) P (n + 1) = geronimusRecB α n`. -/
theorem oprlRecB_szegoMap_eq_geronimusRecB {ξ : Measure Circle} [IsFiniteMeasure ξ]
    (hsupp : ξ.support.Infinite) (hconj : IsConjInvariant ξ) {α : ℕ → ℝ}
    (hα : ∀ k, simonVerblunsky ξ k = (α k : ℂ)) {P : ℕ → ℝ[X]}
    (hP : IsSzegoOPRL ξ P) (n : ℕ) :
    oprlRecB (szegoMap ξ) P (n + 1) = geronimusRecB α n := by
  let α2n_1 : ℝ := if n = 0 then -1 else α (2 * n - 1)
  obtain ⟨hshift_eq, hshift_re, h1_sub_prev⟩ :=
    simonVerblunskyShift_two_mul_of_real hsupp hα n
  let Ψ : ℂ[X] := Polynomial.opucPhi ξ (2 * n) + Polynomial.opucPhiStar ξ (2 * n)
  have hΨ_map : Ψ.map (starRingEnd ℂ) = Ψ := by
    dsimp [Ψ]
    rw [Polynomial.map_add, (map_conj_opucPhi_of_real hsupp hα (2 * n)).1,
      (map_conj_opucPhi_of_real hsupp hα (2 * n)).2]
  have hΨ_inv : ∀ z : Circle,
      Ψ.eval ((z⁻¹ : Circle) : ℂ) = starRingEnd ℂ (Ψ.eval (z : ℂ)) := by
    intro z
    conv_lhs => rw [← hΨ_map]
    rw [Circle.coe_inv_eq_conj, Polynomial.eval_map, Polynomial.eval₂_at_apply]
  have hpoint : ∀ z : Circle,
      ((X * P n).eval (szegoProj z) * (P n).eval (szegoProj z)) * (1 - α2n_1) ^ 2 =
        ((X * Ψ).eval (z : ℂ) * starRingEnd ℂ (Ψ.eval (z : ℂ))).re +
          ((X * Ψ).eval ((z⁻¹ : Circle) : ℂ) *
            starRingEnd ℂ (Ψ.eval ((z⁻¹ : Circle) : ℂ))).re := by
    intro z
    have hcoe := coe_eval_eq_of_isSzegoOPRL hP n z
    rw [hshift_re] at hcoe
    have hmul := congrArg (fun w : ℂ ↦ (w * starRingEnd ℂ w).re) hcoe
    simp only [← Complex.ofReal_mul, Complex.conj_ofReal, Complex.ofReal_re] at hmul
    have hunit :
        (starRingEnd ℂ ((z : ℂ) ^ n) * Ψ.eval (z : ℂ)) *
          starRingEnd ℂ (starRingEnd ℂ ((z : ℂ) ^ n) * Ψ.eval (z : ℂ)) =
        Ψ.eval (z : ℂ) * starRingEnd ℂ (Ψ.eval (z : ℂ)) := by
      have hz_one : (z : ℂ) * starRingEnd ℂ (z : ℂ) = 1 := by
        rw [← Circle.coe_inv_eq_conj, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one]
      have hz : (z : ℂ) ^ n * starRingEnd ℂ ((z : ℂ) ^ n) = 1 := by
        rw [map_pow, ← mul_pow, hz_one, one_pow]
      rw [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
      calc
        (starRingEnd ℂ ((z : ℂ) ^ n) * Ψ.eval (z : ℂ)) *
            ((z : ℂ) ^ n * starRingEnd ℂ (Ψ.eval (z : ℂ)))
          = ((z : ℂ) ^ n * starRingEnd ℂ ((z : ℂ) ^ n)) *
              (Ψ.eval (z : ℂ) * starRingEnd ℂ (Ψ.eval (z : ℂ))) := by ring
        _ = Ψ.eval (z : ℂ) * starRingEnd ℂ (Ψ.eval (z : ℂ)) := by rw [hz, one_mul]
    dsimp [Ψ] at hunit
    rw [eval_add] at hunit
    rw [hunit] at hmul
    have hsq :
        (P n).eval (szegoProj z) * (P n).eval (szegoProj z) * (1 - α2n_1) ^ 2 =
          (Ψ.eval (z : ℂ) * starRingEnd ℂ (Ψ.eval (z : ℂ))).re := by
      calc
        (P n).eval (szegoProj z) * (P n).eval (szegoProj z) * (1 - α2n_1) ^ 2
          = (P n).eval (szegoProj z) * (1 - α2n_1) *
              ((P n).eval (szegoProj z) * (1 - α2n_1)) := by ring
        _ = (Ψ.eval (z : ℂ) * starRingEnd ℂ (Ψ.eval (z : ℂ))).re := by
            simpa only [Ψ, eval_add] using hmul
    have him0 : (Ψ.eval (z : ℂ) * starRingEnd ℂ (Ψ.eval (z : ℂ))).im = 0 := by
      rw [Complex.mul_conj, Complex.ofReal_im]
    have him0' : (starRingEnd ℂ (Ψ.eval (z : ℂ)) * Ψ.eval (z : ℂ)).im = 0 := by
      rw [mul_comm, him0]
    simp only [eval_mul, eval_X]
    rw [hΨ_inv z, Circle.coe_inv_eq_conj, RingHomCompTriple.comp_apply]
    calc
      szegoProj z * (P n).eval (szegoProj z) * (P n).eval (szegoProj z) * (1 - α2n_1) ^ 2
        = szegoProj z *
            ((P n).eval (szegoProj z) * (P n).eval (szegoProj z) * (1 - α2n_1) ^ 2) := by ring
      _ = 2 * (z : ℂ).re * (Ψ.eval (z : ℂ) * starRingEnd ℂ (Ψ.eval (z : ℂ))).re := by
          rw [hsq, szegoProj_def]
      _ = ((z : ℂ) * Ψ.eval (z : ℂ) * starRingEnd ℂ (Ψ.eval (z : ℂ))).re +
            (starRingEnd ℂ (z : ℂ) * starRingEnd ℂ (Ψ.eval (z : ℂ)) * Ψ.eval (z : ℂ)).re := by
          simp only [mul_assoc, Complex.mul_re, Complex.conj_re, Complex.conj_im, him0, him0']
          ring
  let f : Circle → ℝ := fun z ↦ ((X * Ψ).eval (z : ℂ) * starRingEnd ℂ (Ψ.eval (z : ℂ))).re
  have hf_int : Integrable f ξ :=
    Complex.reCLM.integrable_comp (MeasureTheory.integrable_mul_star_eval_circle ξ (X * Ψ) Ψ)
  have hf_inv_int : Integrable (fun z : Circle ↦ f z⁻¹) ξ := by
    have hsm : AEStronglyMeasurable f (ξ.map Inv.inv) := by
      rw [hconj]
      exact hf_int.aestronglyMeasurable
    exact (integrable_map_measure hsm continuous_inv.aemeasurable).mp (by rwa [hconj])
  have hint_inv : ∫ z : Circle, f z⁻¹ ∂ξ = ∫ z : Circle, f z ∂ξ := by
    calc
      ∫ z : Circle, f z⁻¹ ∂ξ
        = ∫ z : Circle, f z ∂(ξ.map Inv.inv) :=
          (integral_map continuous_inv.aemeasurable
            (by rw [hconj]; exact hf_int.aestronglyMeasurable)).symm
      _ = ∫ z : Circle, f z ∂ξ := by rw [hconj]
  have hint_eq :
      realPolyInner (szegoMap ξ) (X * P n) (P n) * (1 - α2n_1) ^ 2 =
        2 * (MeasureTheory.circlePolyInner ξ (X * Ψ) Ψ).re := by
    have hsm : AEStronglyMeasurable
        (fun x : ℝ ↦ (X * P n).eval x * (P n).eval x) (szegoMap ξ) :=
      ((X * P n).continuous.mul (P n).continuous).aestronglyMeasurable
    rw [realPolyInner_def, integral_szegoMap ξ hsm, ← integral_mul_const]
    simp_rw [hpoint]
    change ∫ z : Circle, (f z + f z⁻¹) ∂ξ =
      2 * (MeasureTheory.circlePolyInner ξ (X * Ψ) Ψ).re
    have hre : ∫ z : Circle, f z ∂ξ = (MeasureTheory.circlePolyInner ξ (X * Ψ) Ψ).re := by
      dsimp [f]
      rw [MeasureTheory.circlePolyInner_def]
      exact Complex.reCLM.integral_comp_comm
        (MeasureTheory.integrable_mul_star_eval_circle ξ (X * Ψ) Ψ)
    rw [integral_add hf_int hf_inv_int, hint_inv, ← two_mul, hre]
  have hinner_XΨ :
      (MeasureTheory.circlePolyInner ξ (X * Ψ) Ψ).re =
        (1 - α2n_1) * geronimusRecB α n * Polynomial.opucNormSq ξ (2 * n) := by
    dsimp [Ψ]
    rw [mul_add, MeasureTheory.circlePolyInner_add_left,
      MeasureTheory.circlePolyInner_add_right, MeasureTheory.circlePolyInner_add_right,
      circlePolyInner_X_mul_opucPhi_self hsupp (2 * n),
      circlePolyInner_X_mul_opucPhi_opucPhiStar hsupp (2 * n),
      circlePolyInner_X_mul_opucPhiStar_opucPhi hsupp (2 * n),
      circlePolyInner_X_mul_opucPhiStar_self hsupp (2 * n),
      hshift_eq, hα (2 * n), Complex.conj_ofReal, geronimusRecB_def]
    rcases eq_or_ne n 0 with rfl | hn
    · simp only [Nat.mul_zero, ↓reduceIte, α2n_1, hα 0, Complex.conj_ofReal]
      push_cast
      simp only [Complex.add_re, Complex.mul_re, Complex.neg_re,
        Complex.neg_im, Complex.one_re, Complex.one_im, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero]
      ring
    · have h2n_ne : 2 * n ≠ 0 := by omega
      have hshift_prev : simonVerblunskyShift ξ (2 * n - 1) = (α (2 * n - 2) : ℂ) := by
        rw [show 2 * n - 1 = (2 * n - 2) + 1 by omega, simonVerblunskyShift_succ, hα (2 * n - 2)]
      simp only [h2n_ne, hn, ↓reduceIte, α2n_1, hshift_prev, hα (2 * n - 1),
        Complex.norm_real, Real.norm_eq_abs, sq_abs]
      push_cast
      simp only [← Complex.ofReal_pow, Complex.add_re, Complex.sub_re, Complex.mul_re,
        Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero]
      ring
  rw [hinner_XΨ] at hint_eq
  rw [oprlRecB_succ, oprlNormSq_szegoMap hsupp hα hP n]
  change realPolyInner (szegoMap ξ) (X * P n) (P n) /
      (2 / (1 - α2n_1) * Polynomial.opucNormSq ξ (2 * n)) =
    geronimusRecB α n
  have hnorm_ne : Polynomial.opucNormSq ξ (2 * n) ≠ 0 :=
    (Polynomial.opucNormSq_pos hsupp (2 * n)).ne'
  have hprev_ne : 1 - α2n_1 ≠ 0 := h1_sub_prev.ne'
  calc
    realPolyInner (szegoMap ξ) (X * P n) (P n) /
        (2 / (1 - α2n_1) * Polynomial.opucNormSq ξ (2 * n))
      = (realPolyInner (szegoMap ξ) (X * P n) (P n) * (1 - α2n_1) ^ 2) /
          (2 * (1 - α2n_1) * Polynomial.opucNormSq ξ (2 * n)) := by
        field_simp [hnorm_ne, hprev_ne]
    _ = (2 * ((1 - α2n_1) * geronimusRecB α n * Polynomial.opucNormSq ξ (2 * n))) /
          (2 * (1 - α2n_1) * Polynomial.opucNormSq ξ (2 * n)) := by
        rw [hint_eq]
    _ = geronimusRecB α n := by
        field_simp [hnorm_ne, hprev_ne]

/-- Two-periodic specialization of `geronimusRecB` (Corollary 13.1.8 of Simon, Section 4,
lines 287–291, Equation (4.7), `\label{eqn2}`): when `α (2 * n) = 0` for all `n`,
`geronimusRecB α n = 0` for all `n`. -/
theorem geronimusRecB_eq_zero_of_even_zero {α : ℕ → ℝ} (heven : ∀ n, α (2 * n) = 0) (n : ℕ) :
    geronimusRecB α n = 0 := by
  rw [geronimusRecB_def, heven n]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hprev : α (2 * n - 2) = 0 := by
      rw [show 2 * n - 2 = 2 * (n - 1) by omega]
      exact heven (n - 1)
    simp [hn, hprev]

/-- Converse of Corollary 13.1.8 of Simon (Section 4, line 287): if `|α k| < 1` for all `k`
and `geronimusRecB α n = 0` for all `n`, then `α (2 * n) = 0` for all `n`. -/
theorem even_eq_zero_of_geronimusRecB_eq_zero {α : ℕ → ℝ} (hα : ∀ k, |α k| < 1)
    (hB : ∀ n, geronimusRecB α n = 0) :
    ∀ n, α (2 * n) = 0 := by
  intro n
  induction n with
  | zero =>
    have h0 := hB 0
    simp only [geronimusRecB_def, ↓reduceIte, Nat.mul_zero] at h0
    linarith
  | succ n ih =>
    have hn := hB (n + 1)
    rw [geronimusRecB_def] at hn
    simp only [Nat.succ_ne_zero, ↓reduceIte,
      show 2 * (n + 1) - 1 = 2 * n + 1 by omega,
      show 2 * (n + 1) - 2 = 2 * n by omega, ih, mul_zero, sub_zero] at hn
    have hpos : 0 < 1 - α (2 * n + 1) := by linarith [(abs_lt.mp (hα (2 * n + 1))).2]
    exact (mul_eq_zero.mp hn).resolve_left hpos.ne'

/-- Two-periodic specialization of `geronimusRecASq` at `n = 0` (Equation (4.8), `\label{eqn100}`):
when `α 0 = 0` and `α 1 = τ 0`, `geronimusRecASq α 0 = 2 * (1 + τ 0)`. -/
theorem geronimusRecASq_zero_of_twoPeriodic {α τ : ℕ → ℝ}
    (heven : ∀ n, α (2 * n) = 0) (hodd : ∀ n, α (2 * n + 1) = τ n) :
    geronimusRecASq α 0 = 2 * (1 + τ 0) := by
  have h0 := heven 0
  have h1 := hodd 0
  simp only [Nat.mul_zero, zero_add] at h0 h1
  rw [geronimusRecASq_def]
  simp only [↓reduceIte, Nat.mul_zero, zero_add, h0, h1]
  ring

/-- Two-periodic specialization of `geronimusRecASq` for `n + 1` (Section 4, lines 292–296,
Equation (4.8), `\label{eqn100}`):
when `α (2 * k) = 0` and `α (2 * k + 1) = τ k`,
`geronimusRecASq α (n + 1) = (1 - τ n) * (1 + τ (n + 1))`. -/
theorem geronimusRecASq_succ_of_twoPeriodic {α τ : ℕ → ℝ}
    (heven : ∀ n, α (2 * n) = 0) (hodd : ∀ n, α (2 * n + 1) = τ n) (n : ℕ) :
    geronimusRecASq α (n + 1) = (1 - τ n) * (1 + τ (n + 1)) := by
  rw [geronimusRecASq_def]
  simp only [Nat.succ_ne_zero, ↓reduceIte,
    show 2 * (n + 1) - 1 = 2 * n + 1 by omega,
    heven (n + 1), hodd n, hodd (n + 1)]
  ring

/-- Successive difference identity for `geronimusRecASq` in the two-periodic case
(Section 4, line 303, Equation (4.9)):
`a_{n+2}² - a_{n+1}² = (1 - τ_{n+1})(τ_{n+2} - τ_{n+1}) - (1 + τ_{n+1})(τ_{n+1} - τ_n)`. -/
theorem geronimusRecASq_sub_of_twoPeriodic {α τ : ℕ → ℝ}
    (heven : ∀ k, α (2 * k) = 0) (hodd : ∀ k, α (2 * k + 1) = τ k) (n : ℕ) :
    geronimusRecASq α (n + 2) - geronimusRecASq α (n + 1) =
      (1 - τ (n + 1)) * (τ (n + 2) - τ (n + 1)) -
        (1 + τ (n + 1)) * (τ (n + 1) - τ n) := by
  rw [geronimusRecASq_succ_of_twoPeriodic heven hodd (n + 1),
    geronimusRecASq_succ_of_twoPeriodic heven hodd n]
  ring

end Papers.arxiv_1009_1631
