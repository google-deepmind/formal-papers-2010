module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vladimir V. Kisil, "Covariant Transform", arXiv:1011.3947v2, https://arxiv.org/abs/1011.3947v2
(published in J. Phys.: Conf. Ser. 284 (2011), 012038, DOI: 10.1088/1742-6596/284/1/012038).
Original paper copyright (c) 2010 Vladimir V. Kisil, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties
(see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Papers.arxiv_1011_3947.AffineOperators

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp

/-!
# Affine Hardy Transforms and Poisson Jump Limits

This module formalizes the Cauchy fiducial transforms and Poisson boundary jump limits from
Example 7 (`covariant-transfrom.tex:254-285`, eqs. (6)–(7)) of Vladimir V. Kisil,
*Covariant Transform* (`arXiv:1011.3947v2`):

* The Cauchy fiducial functionals `F_±(f) = (2π i)⁻¹ ∫_ℝ f(t) / (t ∓ i) dt` on `Lᵖ(ℝ)`
  (`1 ≤ p < ∞`), and their covariant transforms giving upper/lower half-plane Cauchy integrals.
* The Poisson integral (`F_+ - F_-`) and conjugate Poisson integral (`F_+ + F_-`), together with
  the boundary jump limit `f_+ - f_- → f` as `a → 0⁺` both pointwise (for bounded continuous `f`)
  and in `L²(ℝ)` (`poissonOp`).

The Hardy subspace splitting `L²(ℝ) = H²₊ ⊕ H²₋` and irreducibility live in
`Papers/arxiv-1011.3947/AffineHardySplitting.lean`.

## Main declarations

* `Papers.«arxiv-1011.3947».cauchyKernel`,
  `Papers.«arxiv-1011.3947».memLp_cauchyKernel`: Cauchy kernel `(x - z)⁻¹ ∈ L^q`
  for `z.im ≠ 0` and `q > 1`.
* `Papers.«arxiv-1011.3947».cauchyPlusFunctional`,
  `Papers.«arxiv-1011.3947».cauchyMinusFunctional`: `F_±` on `Lᵖ(ℝ)` (`1 ≤ p < ∞`).
* `Papers.«arxiv-1011.3947».covariantTransformRep_cauchyPlus`,
  `Papers.«arxiv-1011.3947».covariantTransformRep_cauchyMinus`,
  `Papers.«arxiv-1011.3947».covariantTransformRep_cauchySub_eq_poisson`,
  `Papers.«arxiv-1011.3947».covariantTransformRep_cauchyAdd_eq_conjugatePoisson`:
  exact Cauchy, Poisson, and conjugate Poisson covariant transform identities.
* `Papers.«arxiv-1011.3947».tendsto_poissonIntegral_of_continuous_bounded`,
  `Papers.«arxiv-1011.3947».poissonOp`,
  `Papers.«arxiv-1011.3947».tendsto_poissonOp_nhdsGT`,
  `Papers.«arxiv-1011.3947».poissonOp_coeFn`,
  `Papers.«arxiv-1011.3947».cauchyJumpSliceFn`,
  `Papers.«arxiv-1011.3947».tendsto_cauchyJumpSliceFn_nhdsGT`: pointwise and `L²` boundary jump
  convergence `f_+ - f_- → f` directly from `covariantTransformRep`.

## Formalization notes

* In `arXiv:1011.3947v2`, line 258 (Eq. (6)), the integrand denominator is printed as `x ∓ i`
  inside `∫ f(t) dt / (x ∓ i)`; the formalization uses the intended variable of integration `t`.
* In line 275, the prose writes `F_+ f + F_- f` for the Poisson integral; with the symmetric sign
  convention `F_±(f) = (2π i)⁻¹ ∫ f(t) / (t ∓ i) dt` matching the jump decomposition
  `f = f_+ - f_-` in Eq. (7) (line 283), the Poisson integral `a / (π((y - b)² + a²))` arises
  from `F_+ - F_-`, whereas `F_+ + F_-` gives the conjugate Poisson integral. Both exact formulas
  are formalized below.
-/

public section

namespace Papers.arxiv_1011_3947

open MeasureTheory Complex Filter Topology
open scoped ENNReal ComplexConjugate InnerProductSpace FourierTransform SchwartzMap

/-! ### Cauchy Kernels and Hardy Functionals `F_±` -/

section CauchyFunctionals

/-- The Cauchy kernel `x ↦ (x - z)⁻¹` on `ℝ` for a complex parameter `z`. -/
noncomputable def cauchyKernel (z : ℂ) (x : ℝ) : ℂ := ((x : ℂ) - z)⁻¹

theorem cauchyKernel_def (z : ℂ) (x : ℝ) : cauchyKernel z x = ((x : ℂ) - z)⁻¹ := by rfl

@[simp, grind =]
theorem cauchyKernel_apply (z : ℂ) (x : ℝ) : cauchyKernel z x = ((x : ℂ) - z)⁻¹ := by rfl

theorem cauchyKernel_ne_zero {z : ℂ} (hz : z.im ≠ 0) (x : ℝ) : (x : ℂ) - z ≠ 0 := by
  intro h
  have him : ((x : ℂ) - z).im = -z.im := by simp
  have h0 : ((x : ℂ) - z).im = 0 := by rw [h]; simp
  exact hz (neg_eq_zero.mp (him.symm.trans h0))

theorem norm_cauchyKernel_sq (z : ℂ) (x : ℝ) :
    ‖cauchyKernel z x‖ ^ 2 = ((x - z.re) ^ 2 + z.im ^ 2)⁻¹ := by
  rw [cauchyKernel_apply, norm_inv, inv_pow, Complex.norm_def,
    Real.sq_sqrt (Complex.normSq_nonneg _), Complex.normSq_apply]
  simp [Complex.sub_re, Complex.sub_im, sq]

theorem norm_cauchyKernel_le {z : ℂ} (hz : z.im ≠ 0) (x : ℝ) :
    ‖cauchyKernel z x‖ ≤ |z.im|⁻¹ := by
  rw [cauchyKernel_apply, norm_inv]
  have h1 : |z.im| ≤ ‖(x : ℂ) - z‖ := by
    have him : ((x : ℂ) - z).im = -z.im := by simp
    calc |z.im| = |-z.im| := (abs_neg _).symm
      _ = |((x : ℂ) - z).im| := by rw [him]
      _ ≤ ‖(x : ℂ) - z‖ := Complex.abs_im_le_norm _
  exact inv_anti₀ (abs_pos.mpr hz) h1

/-- For `z.im ≠ 0` and any `q > 1` (`q ∈ (1, ∞]`), `cauchyKernel z` lies in `L^q(ℝ)`. -/
theorem memLp_cauchyKernel {q : ℝ≥0∞} (hq : 1 < q) {z : ℂ} (hz : z.im ≠ 0) :
    MemLp (cauchyKernel z) q (volume : Measure ℝ) := by
  have hcont : Continuous (cauchyKernel z) :=
    (continuous_ofReal.sub continuous_const).inv₀ (cauchyKernel_ne_zero hz)
  rcases eq_or_ne q ∞ with rfl | hqTop
  · exact memLp_top_of_bound hcont.aestronglyMeasurable |z.im|⁻¹
      (Eventually.of_forall (norm_cauchyKernel_le hz))
  have hq0 : q ≠ 0 := (zero_lt_one.trans hq).ne'
  have hqReal : 1 < q.toReal := by
    rw [← ENNReal.toReal_one]
    exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hqTop).mpr hq
  have hqPos : 0 < q.toReal := zero_lt_one.trans hqReal
  have hint_std : Integrable (fun u : ℝ ↦ (1 + ‖u‖ ^ 2) ^ (-q.toReal / 2)) (volume : Measure ℝ) :=
    integrable_rpow_neg_one_add_norm_sq (by simpa using hqReal)
  have hint_scaled : Integrable
      (fun x : ℝ ↦ |z.im| ^ (-q.toReal) * (1 + ((x - z.re) / z.im) ^ 2) ^ (-q.toReal / 2))
      (volume : Measure ℝ) := by
    have hcomp : Integrable (fun x : ℝ ↦ (1 + ((x - z.re) / z.im) ^ 2) ^ (-q.toReal / 2))
        volume := by
      have hdiv : Integrable (fun x : ℝ ↦ (1 + ‖x / z.im‖ ^ 2) ^ (-q.toReal / 2)) volume :=
        hint_std.comp_div hz
      refine (hdiv.comp_sub_right z.re).congr (Eventually.of_forall fun x ↦ ?_)
      simp [sub_div]
    exact hcomp.const_mul (|z.im| ^ (-q.toReal))
  have hnorm_eq : (fun x : ℝ ↦ ‖cauchyKernel z x‖ ^ q.toReal) =
      fun x : ℝ ↦ |z.im| ^ (-q.toReal) * (1 + ((x - z.re) / z.im) ^ 2) ^ (-q.toReal / 2) := by
    ext x
    have hpos_sq : 0 < (x - z.re) ^ 2 + z.im ^ 2 := by positivity
    have hpos_u : 0 < 1 + ((x - z.re) / z.im) ^ 2 := by positivity
    have hsq : ((x - z.re) ^ 2 + z.im ^ 2) = z.im ^ 2 * (1 + ((x - z.re) / z.im) ^ 2) := by
      field_simp [hz]; ring
    have hn : ‖cauchyKernel z x‖ = ((x - z.re) ^ 2 + z.im ^ 2) ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.sqrt_sq (norm_nonneg _), norm_cauchyKernel_sq, Real.sqrt_eq_rpow,
        ← Real.rpow_neg_one, ← Real.rpow_mul hpos_sq.le]
      norm_num
    rw [hn, ← Real.rpow_mul hpos_sq.le, hsq, Real.mul_rpow (sq_nonneg _) hpos_u.le]
    have hzim : (z.im ^ 2) ^ (-(1 / 2 : ℝ) * q.toReal) = |z.im| ^ (-q.toReal) := by
      rw [← sq_abs z.im, ← Real.rpow_natCast |z.im| 2, ← Real.rpow_mul (abs_nonneg _)]
      congr 1; ring
    rw [hzim]
    congr 2; ring
  have hint_norm : Integrable (fun x : ℝ ↦ ‖cauchyKernel z x‖ ^ q.toReal) (volume : Measure ℝ) :=
    hnorm_eq ▸ hint_scaled
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hqTop hcont.aestronglyMeasurable]
  refine ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hqPos.le) ?_
  have hlt : ∫⁻ x : ℝ, ‖cauchyKernel z x‖ₑ ^ q.toReal < ∞ := by
    have heq : (fun x : ℝ ↦ ‖cauchyKernel z x‖ₑ ^ q.toReal) =
        fun x : ℝ ↦ ENNReal.ofReal (‖cauchyKernel z x‖ ^ q.toReal) := by
      ext x
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hqPos.le]
    rw [heq, ← ofReal_integral_eq_lintegral_ofReal hint_norm
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
    exact ENNReal.ofReal_lt_top
  exact hlt.ne

theorem one_lt_conjExp {p : ℝ≥0∞} (hpTop : p ≠ ∞) : 1 < (1 - p⁻¹)⁻¹ := by
  have hinv_pos : 0 < p⁻¹ := ENNReal.inv_pos.mpr hpTop
  have hsub_lt : 1 - p⁻¹ < 1 := ENNReal.sub_lt_self (by norm_num) (by norm_num) hinv_pos.ne'
  rw [← inv_one]
  exact ENNReal.inv_lt_inv.mpr (by simpa using hsub_lt)

/-- Helper constructing the Cauchy dual pairing functional on `Lp ℂ p volume` for `z.im ≠ 0`. -/
noncomputable def cauchyFunctionalAux {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [ENNReal.HolderConjugate q p] (hq : 1 < q) (z : ℂ) (hz : z.im ≠ 0) :
    StrongDual ℂ (Lp ℂ p (volume : Measure ℝ)) :=
  ((2 * Real.pi * I)⁻¹) •
    ((ContinuousLinearMap.mul ℂ ℂ).lpPairing volume q p
      ((memLp_cauchyKernel hq hz).toLp (cauchyKernel z)))

theorem cauchyFunctionalAux_apply {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [ENNReal.HolderConjugate q p] (hq : 1 < q) {z : ℂ} (hz : z.im ≠ 0)
    (f : Lp ℂ p (volume : Measure ℝ)) :
    cauchyFunctionalAux hq z hz f =
      (2 * Real.pi * I)⁻¹ * ∫ x : ℝ, ((x : ℂ) - z)⁻¹ * (f : ℝ → ℂ) x := by
  rw [cauchyFunctionalAux, smul_apply, smul_eq_mul, ContinuousLinearMap.lpPairing_eq_integral]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [(memLp_cauchyKernel hq hz).coeFn_toLp] with x hx
  simp [hx]

/-- The upper Cauchy fiducial functional `F_+(f) = (2π i)⁻¹ ∫ f(t) / (t - i) dt` on `Lᵖ(ℝ)`
for `1 ≤ p < ∞`. -/
noncomputable def cauchyPlusFunctional (p : ℝ≥0∞) [hp1 : Fact (1 ≤ p)] (hp : p ≠ ∞) :
    StrongDual ℂ (Lp ℂ p (volume : Measure ℝ)) :=
  @cauchyFunctionalAux p (1 - p⁻¹)⁻¹ hp1 ⟨(one_lt_conjExp hp).le⟩
    (ENNReal.HolderConjugate.inv_one_sub_inv' hp1.out).symm (one_lt_conjExp hp) I (by simp)

/-- The lower Cauchy fiducial functional `F_-(f) = (2π i)⁻¹ ∫ f(t) / (t + i) dt` on `Lᵖ(ℝ)`
for `1 ≤ p < ∞`. -/
noncomputable def cauchyMinusFunctional (p : ℝ≥0∞) [hp1 : Fact (1 ≤ p)] (hp : p ≠ ∞) :
    StrongDual ℂ (Lp ℂ p (volume : Measure ℝ)) :=
  @cauchyFunctionalAux p (1 - p⁻¹)⁻¹ hp1 ⟨(one_lt_conjExp hp).le⟩
    (ENNReal.HolderConjugate.inv_one_sub_inv' hp1.out).symm (one_lt_conjExp hp) (-I) (by simp)

theorem cauchyPlusFunctional_def (p : ℝ≥0∞) [hp1 : Fact (1 ≤ p)] (hp : p ≠ ∞) :
    cauchyPlusFunctional p hp = @cauchyFunctionalAux p (1 - p⁻¹)⁻¹ hp1
      ⟨(one_lt_conjExp hp).le⟩ (ENNReal.HolderConjugate.inv_one_sub_inv' hp1.out).symm
      (one_lt_conjExp hp) I (by simp) := by rfl

theorem cauchyMinusFunctional_def (p : ℝ≥0∞) [hp1 : Fact (1 ≤ p)] (hp : p ≠ ∞) :
    cauchyMinusFunctional p hp = @cauchyFunctionalAux p (1 - p⁻¹)⁻¹ hp1
      ⟨(one_lt_conjExp hp).le⟩ (ENNReal.HolderConjugate.inv_one_sub_inv' hp1.out).symm
      (one_lt_conjExp hp) (-I) (by simp) := by rfl

@[simp, grind =]
theorem cauchyPlusFunctional_apply {p : ℝ≥0∞} [hp1 : Fact (1 ≤ p)] (hp : p ≠ ∞)
    (f : Lp ℂ p (volume : Measure ℝ)) :
    cauchyPlusFunctional p hp f =
      (2 * Real.pi * I)⁻¹ * ∫ x : ℝ, ((x : ℂ) - I)⁻¹ * (f : ℝ → ℂ) x :=
  @cauchyFunctionalAux_apply p (1 - p⁻¹)⁻¹ hp1 ⟨(one_lt_conjExp hp).le⟩
    (ENNReal.HolderConjugate.inv_one_sub_inv' hp1.out).symm (one_lt_conjExp hp) I (by simp) f

@[simp, grind =]
theorem cauchyMinusFunctional_apply {p : ℝ≥0∞} [hp1 : Fact (1 ≤ p)] (hp : p ≠ ∞)
    (f : Lp ℂ p (volume : Measure ℝ)) :
    cauchyMinusFunctional p hp f =
      (2 * Real.pi * I)⁻¹ * ∫ x : ℝ, ((x : ℂ) + I)⁻¹ * (f : ℝ → ℂ) x := by
  rw [cauchyMinusFunctional_def]
  have heq := @cauchyFunctionalAux_apply p (1 - p⁻¹)⁻¹ hp1 ⟨(one_lt_conjExp hp).le⟩
    (ENNReal.HolderConjugate.inv_one_sub_inv' hp1.out).symm (one_lt_conjExp hp) (-I) (by simp) f
  rw [heq]
  simp [sub_neg_eq_add]

/-- Classical Cauchy integral `(2π i)⁻¹ ∫_ℝ f(y) / (y - z) dy` on `ℂ \ ℝ`. -/
noncomputable def cauchyIntegral (z : ℂ) (f : ℝ → ℂ) : ℂ :=
  (2 * Real.pi * I)⁻¹ * ∫ y : ℝ, ((y : ℂ) - z)⁻¹ * f y

theorem cauchyIntegral_def (z : ℂ) (f : ℝ → ℂ) :
    cauchyIntegral z f = (2 * Real.pi * I)⁻¹ * ∫ y : ℝ, ((y : ℂ) - z)⁻¹ * f y := by rfl

/-- The Poisson kernel `P_a(y - b) = π⁻¹ * a / ((y - b)² + a²)` on `ℝ`. -/
noncomputable def poissonKernel (a b y : ℝ) : ℝ :=
  Real.pi⁻¹ * (a / ((y - b) ^ 2 + a ^ 2))

theorem poissonKernel_def (a b y : ℝ) :
    poissonKernel a b y = Real.pi⁻¹ * (a / ((y - b) ^ 2 + a ^ 2)) := by rfl

theorem poissonKernel_nonneg {a : ℝ} (ha : 0 ≤ a) (b y : ℝ) : 0 ≤ poissonKernel a b y := by
  rw [poissonKernel_def]
  positivity

/-- The Poisson integral `∫_ℝ P_a(y - b) f(y) dy`. -/
noncomputable def poissonIntegral (f : ℝ → ℂ) (a b : ℝ) : ℂ :=
  ∫ y : ℝ, (poissonKernel a b y : ℂ) * f y

theorem poissonIntegral_def (f : ℝ → ℂ) (a b : ℝ) :
    poissonIntegral f a b = ∫ y : ℝ, (poissonKernel a b y : ℂ) * f y := by rfl

/-- The conjugate Poisson integral `(π i)⁻¹ ∫_ℝ (y - b) / ((y - b)² + a²) f(y) dy`. -/
noncomputable def conjugatePoissonIntegral (f : ℝ → ℂ) (a b : ℝ) : ℂ :=
  (Real.pi * I)⁻¹ * ∫ y : ℝ, (((y - b : ℝ) : ℂ) / (((y - b) ^ 2 + a ^ 2 : ℝ) : ℂ)) * f y

theorem conjugatePoissonIntegral_def (f : ℝ → ℂ) (a b : ℝ) :
    conjugatePoissonIntegral f a b =
      (Real.pi * I)⁻¹ * ∫ y : ℝ, (((y - b : ℝ) : ℂ) / (((y - b) ^ 2 + a ^ 2 : ℝ) : ℂ)) * f y :=
  by rfl

private lemma integral_cauchyKernel_affineActionFn {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f : Lp ℂ p (volume : Measure ℝ)) (g : Aff) (ε : ℝ) :
    ∫ x : ℝ, ((x : ℂ) - ε * I)⁻¹ * (affineLpRep p g⁻¹ f : ℝ → ℂ) x =
      ((g.a ^ (1 / p.toReal) : ℝ) : ℂ) *
        ∫ y : ℝ, ((y : ℂ) - (g.b + (ε * g.a) * I))⁻¹ * (f : ℝ → ℂ) y := by
  have hcongr : ∫ x : ℝ, ((x : ℂ) - ε * I)⁻¹ * (affineLpRep p g⁻¹ f : ℝ → ℂ) x =
      ∫ x : ℝ, (((g.a ^ (1 / p.toReal) : ℝ) : ℂ) *
        (((x : ℂ) - ε * I)⁻¹ * (f : ℝ → ℂ) (g.a * x + g.b))) := by
    refine integral_congr_ae ?_
    filter_upwards [affineLpRep_coeFn p g⁻¹ f] with x hx
    rw [hx, affineActionFn_apply, inv_inv, one_div]
    ring
  rw [hcongr, integral_const_mul]
  congr 1
  have hsub : ∫ x : ℝ, ((x : ℂ) - ε * I)⁻¹ * (f : ℝ → ℂ) (g.a * x + g.b) =
      ∫ x : ℝ, (g.a : ℂ) *
        ((((g.a * x + g.b : ℝ) : ℂ) - (g.b + (ε * g.a) * I))⁻¹ *
          (f : ℝ → ℂ) (g.a * x + g.b)) := by
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    have h2 : (((g.a * x + g.b : ℝ) : ℂ) - (g.b + (ε * g.a) * I)) =
        (g.a : ℂ) * ((x : ℂ) - ε * I) := by
      push_cast; ring
    have hinv : ((g.a : ℂ) * ((x : ℂ) - ε * I))⁻¹ = (g.a : ℂ)⁻¹ * ((x : ℂ) - ε * I)⁻¹ := by
      rw [mul_inv_rev, mul_comm]
    rw [h2, hinv]
    field_simp [ofReal_ne_zero.mpr g.a_ne_zero]
  rw [hsub, integral_const_mul]
  let φ : ℝ → ℂ := fun y ↦ ((y : ℂ) - (g.b + (ε * g.a) * I))⁻¹ * (f : ℝ → ℂ) y
  have hadd : ∫ x : ℝ, φ (g.a * x + g.b) = ∫ x : ℝ, φ (g.a * x) := by
    have h1 := Measure.integral_comp_mul_left (fun t ↦ φ (t + g.b)) g.a
    have h2 := Measure.integral_comp_mul_left φ g.a
    have h3 : ∫ t : ℝ, φ (t + g.b) = ∫ t : ℝ, φ t := integral_add_right_eq_self φ g.b
    rw [h3] at h1
    exact h1.trans h2.symm
  have hmul : (g.a : ℂ) * ∫ x : ℝ, φ (g.a * x) = ∫ y : ℝ, φ y := by
    have hcomp := Measure.integral_comp_mul_left φ g.a
    rw [abs_of_pos (inv_pos.mpr g.a_pos), real_smul, ofReal_inv] at hcomp
    rw [hcomp, ← mul_assoc, mul_inv_cancel₀ (ofReal_ne_zero.mpr g.a_ne_zero), one_mul]
  exact hmul ▸ congrArg ((g.a : ℂ) * ·) hadd

/-- **Example 7 (Eq. (6), `covariant-transfrom.tex:256-259`), upper half-plane**: the covariant
transform of `cauchyPlusFunctional` under `affineLpRep p` is `a^{1/p}` times the upper half-plane
Cauchy integral at `z = b + i a = g • i`. -/
theorem covariantTransformRep_cauchyPlus {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (f : Lp ℂ p (volume : Measure ℝ)) (g : Aff) :
    covariantTransformRep (affineLpRep p) (cauchyPlusFunctional p hp) f g =
      ((g.a ^ (1 / p.toReal) : ℝ) : ℂ) *
        cauchyIntegral ((g • UpperHalfPlane.I : UpperHalfPlane) : ℂ) (f : ℝ → ℂ) := by
  rw [covariantTransformRep_apply, cauchyPlusFunctional_apply, cauchyIntegral_def,
    Aff.smul_upperHalfPlane_I]
  have heq := integral_cauchyKernel_affineActionFn f g 1
  simp only [one_mul, ofReal_one] at heq ⊢
  rw [heq]
  ring

/-- **Example 7 (Eq. (6), `covariant-transfrom.tex:256-259`), lower half-plane**: the covariant
transform of `cauchyMinusFunctional` under `affineLpRep p` is `a^{1/p}` times the lower half-plane
Cauchy integral at `z̄ = b - i a = star (g • i)`. -/
theorem covariantTransformRep_cauchyMinus {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (f : Lp ℂ p (volume : Measure ℝ)) (g : Aff) :
    covariantTransformRep (affineLpRep p) (cauchyMinusFunctional p hp) f g =
      ((g.a ^ (1 / p.toReal) : ℝ) : ℂ) *
        cauchyIntegral (star ((g • UpperHalfPlane.I : UpperHalfPlane) : ℂ)) (f : ℝ → ℂ) := by
  rw [covariantTransformRep_apply, cauchyMinusFunctional_apply, cauchyIntegral_def,
    Aff.smul_upperHalfPlane_I, star_def]
  simp only [map_add, map_mul, conj_ofReal, conj_I]
  have h0 : ∫ x : ℝ, ((x : ℂ) + I)⁻¹ * (affineLpRep p g⁻¹ f : ℝ → ℂ) x =
      ∫ x : ℝ, ((x : ℂ) - ((-1 : ℝ) : ℂ) * I)⁻¹ * (affineLpRep p g⁻¹ f : ℝ → ℂ) x := by
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp [sub_neg_eq_add]
  have heq := integral_cauchyKernel_affineActionFn f g (-1)
  have hinner :
      (∫ y : ℝ, ((y : ℂ) - (↑g.b + ↑(-1 : ℝ) * ↑g.a * I))⁻¹ * (f : ℝ → ℂ) y) =
        ∫ y : ℝ, ((y : ℂ) - (↑g.b + ↑g.a * -I))⁻¹ * (f : ℝ → ℂ) y := by
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    push_cast; ring
  rw [h0, heq]
  push_cast at hinner ⊢
  rw [hinner]
  ring

private lemma integrable_mul_of_holder {q p : ℝ≥0∞} [ENNReal.HolderConjugate q p]
    {g₁ g₂ : ℝ → ℂ} (h₁ : MemLp g₁ q volume) (h₂ : MemLp g₂ p volume) :
    Integrable (g₁ * g₂) volume :=
  h₁.integrable_mul h₂

/-- Product of the Cauchy kernel `(y - z)⁻¹` (`z.im ≠ 0`) with any `f ∈ Lᵖ(ℝ)` (`1 ≤ p < ∞`)
is integrable on `ℝ`. -/
theorem cauchyKernel_integrable_mul_lp {p : ℝ≥0∞} [hp1 : Fact (1 ≤ p)] (hp : p ≠ ∞)
    (f : Lp ℂ p (volume : Measure ℝ)) {z : ℂ} (hz : z.im ≠ 0) :
    Integrable (fun y : ℝ ↦ ((y : ℂ) - z)⁻¹ * (f : ℝ → ℂ) y) (volume : Measure ℝ) := by
  let q : ℝ≥0∞ := (1 - p⁻¹)⁻¹
  have hq : 1 < q := one_lt_conjExp hp
  have hc : ENNReal.HolderConjugate q p := (ENNReal.HolderConjugate.inv_one_sub_inv' hp1.out).symm
  exact (@integrable_mul_of_holder q p hc _ _ (memLp_cauchyKernel hq hz) (Lp.memLp f)).congr
    (Eventually.of_forall fun _ ↦ rfl)

/-- **Example 7 (Poisson integral)**: for `1 ≤ p < ∞`, the covariant transform of `F_+ - F_-` is
`a^{1/p}` times the Poisson integral `(P_a * f)(b)`. -/
theorem covariantTransformRep_cauchySub_eq_poisson {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (f : Lp ℂ p (volume : Measure ℝ)) (g : Aff) :
    covariantTransformRep (affineLpRep p) (cauchyPlusFunctional p hp - cauchyMinusFunctional p hp)
        f g =
      ((g.a ^ (1 / p.toReal) : ℝ) : ℂ) * poissonIntegral (f : ℝ → ℂ) g.a g.b := by
  have hsub : covariantTransformRep (affineLpRep p)
      (cauchyPlusFunctional p hp - cauchyMinusFunctional p hp) f g =
      covariantTransformRep (affineLpRep p) (cauchyPlusFunctional p hp) f g -
        covariantTransformRep (affineLpRep p) (cauchyMinusFunctional p hp) f g := by
    simp [covariantTransformRep_apply]
  rw [hsub, covariantTransformRep_cauchyPlus, covariantTransformRep_cauchyMinus, ← mul_sub]
  congr 1
  rw [cauchyIntegral_def, cauchyIntegral_def, poissonIntegral_def, ← mul_sub,
    Aff.smul_upperHalfPlane_I, star_def]
  simp only [map_add, map_mul, conj_ofReal, conj_I, mul_neg, ← sub_eq_add_neg]
  have hint1 := cauchyKernel_integrable_mul_lp hp f (z := (g.b : ℂ) + g.a * I)
    (by simpa using g.a_ne_zero)
  have hint2 := cauchyKernel_integrable_mul_lp hp f (z := (g.b : ℂ) - g.a * I)
    (by simpa using g.a_ne_zero)
  rw [← integral_sub hint1 hint2, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only
  have h1 : (y : ℂ) - ((g.b : ℂ) + g.a * I) ≠ 0 :=
    cauchyKernel_ne_zero (z := (g.b : ℂ) + g.a * I) (by simpa using g.a_ne_zero) y
  have h2 : (y : ℂ) - ((g.b : ℂ) - g.a * I) ≠ 0 :=
    cauchyKernel_ne_zero (z := (g.b : ℂ) - g.a * I) (by simpa using g.a_ne_zero) y
  have hden : ((y : ℂ) - (g.b + g.a * I)) * ((y : ℂ) - (g.b - g.a * I)) =
      (y - g.b : ℂ) ^ 2 + (g.a : ℂ) ^ 2 := by
    calc _ = (y - g.b : ℂ) ^ 2 - (g.a * I) ^ 2 := by ring
      _ = _ := by rw [mul_pow, Complex.I_sq]; ring
  have hc : ((y : ℂ) - (g.b + g.a * I))⁻¹ - ((y : ℂ) - (g.b - g.a * I))⁻¹ =
      (2 * Real.pi * I) * (Real.pi⁻¹ * (g.a / ((y - g.b : ℂ) ^ 2 + (g.a : ℂ) ^ 2))) := by
    rw [inv_sub_inv h1 h2, hden, show ((y : ℂ) - (g.b - g.a * I)) - ((y : ℂ) - (g.b + g.a * I)) =
      2 * (g.a : ℂ) * I by ring]
    push_cast
    field_simp [ofReal_ne_zero.mpr Real.pi_ne_zero]
  rw [poissonKernel_def, ← sub_mul, ← mul_assoc, hc, ← mul_assoc, ← mul_assoc,
    inv_mul_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero))
      I_ne_zero), one_mul]
  push_cast; ring

/-- **Example 7 (Conjugate Poisson integral)**: the covariant transform of `F_+ + F_-` is `a^{1/p}`
times the conjugate Poisson integral. -/
theorem covariantTransformRep_cauchyAdd_eq_conjugatePoisson {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (f : Lp ℂ p (volume : Measure ℝ)) (g : Aff) :
    covariantTransformRep (affineLpRep p) (cauchyPlusFunctional p hp + cauchyMinusFunctional p hp)
        f g =
      ((g.a ^ (1 / p.toReal) : ℝ) : ℂ) * conjugatePoissonIntegral (f : ℝ → ℂ) g.a g.b := by
  have hadd : covariantTransformRep (affineLpRep p)
      (cauchyPlusFunctional p hp + cauchyMinusFunctional p hp) f g =
      covariantTransformRep (affineLpRep p) (cauchyPlusFunctional p hp) f g +
        covariantTransformRep (affineLpRep p) (cauchyMinusFunctional p hp) f g := by
    simp [covariantTransformRep_apply]
  rw [hadd, covariantTransformRep_cauchyPlus, covariantTransformRep_cauchyMinus, ← mul_add]
  congr 1
  rw [cauchyIntegral_def, cauchyIntegral_def, conjugatePoissonIntegral_def, ← mul_add,
    Aff.smul_upperHalfPlane_I, star_def]
  simp only [map_add, map_mul, conj_ofReal, conj_I, mul_neg, ← sub_eq_add_neg]
  have hint1 := cauchyKernel_integrable_mul_lp hp f (z := (g.b : ℂ) + g.a * I)
    (by simpa using g.a_ne_zero)
  have hint2 := cauchyKernel_integrable_mul_lp hp f (z := (g.b : ℂ) - g.a * I)
    (by simpa using g.a_ne_zero)
  rw [← integral_add hint1 hint2]
  have hhalf : (2 * (Real.pi : ℂ) * I)⁻¹ = (Real.pi * I)⁻¹ * (2 : ℂ)⁻¹ := by
    field_simp [ofReal_ne_zero.mpr Real.pi_ne_zero, I_ne_zero]
  rw [hhalf, mul_assoc]
  congr 1
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only
  have h1 : (y : ℂ) - ((g.b : ℂ) + g.a * I) ≠ 0 :=
    cauchyKernel_ne_zero (z := (g.b : ℂ) + g.a * I) (by simpa using g.a_ne_zero) y
  have h2 : (y : ℂ) - ((g.b : ℂ) - g.a * I) ≠ 0 :=
    cauchyKernel_ne_zero (z := (g.b : ℂ) - g.a * I) (by simpa using g.a_ne_zero) y
  have hden : ((y : ℂ) - (g.b + g.a * I)) * ((y : ℂ) - (g.b - g.a * I)) =
      (y - g.b : ℂ) ^ 2 + (g.a : ℂ) ^ 2 := by
    calc _ = (y - g.b : ℂ) ^ 2 - (g.a * I) ^ 2 := by ring
      _ = _ := by rw [mul_pow, Complex.I_sq]; ring
  have hc : ((y : ℂ) - (g.b + g.a * I))⁻¹ + ((y : ℂ) - (g.b - g.a * I))⁻¹ =
      2 * (((y : ℂ) - g.b) / ((y - g.b : ℂ) ^ 2 + (g.a : ℂ) ^ 2)) := by
    rw [inv_add_inv h1 h2, hden]
    have hnum : ((y : ℂ) - (g.b - g.a * I)) + ((y : ℂ) - (g.b + g.a * I)) =
        2 * ((y : ℂ) - g.b) := by ring
    rw [add_comm ((y : ℂ) - (g.b + g.a * I)), hnum, mul_div_assoc]
  rw [← add_mul, ← mul_assoc, hc, ← mul_assoc, inv_mul_cancel₀ two_ne_zero, one_mul]
  push_cast; rfl

end CauchyFunctionals

/-! ### Poisson Boundary Limits and `L²` Jump Convergence -/

section PoissonJump

/-- The Poisson kernel has unit mass `∫_ℝ P_a(y - b) dy = 1` for every `a > 0` and `b ∈ ℝ`. -/
theorem integral_poissonKernel {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∫ y : ℝ, poissonKernel a b y = 1 := by
  have h1 : poissonKernel a b =
      fun y : ℝ ↦ (Real.pi⁻¹ * a⁻¹) * (1 + ((y - b) / a) ^ 2)⁻¹ := by
    ext y; rw [poissonKernel_def]; field_simp [ha.ne']; ring
  rw [h1, integral_const_mul]
  have h2 : ∫ y : ℝ, (1 + ((y - b) / a) ^ 2)⁻¹ = |a| * Real.pi := by
    have hcomp : ∫ y : ℝ, (1 + (y / a) ^ 2)⁻¹ = ∫ y : ℝ, (1 + ((y - b) / a) ^ 2)⁻¹ := by
      simpa [sub_div] using (integral_sub_right_eq_self (fun y : ℝ ↦ (1 + (y / a) ^ 2)⁻¹) b).symm
    have hdiv := Measure.integral_comp_div (fun u : ℝ ↦ (1 + u ^ 2)⁻¹) a
    rw [integral_univ_inv_one_add_sq, smul_eq_mul] at hdiv
    exact hcomp.symm.trans hdiv
  rw [h2, abs_of_pos ha]
  field_simp [Real.pi_ne_zero, ha.ne']

theorem integrable_poissonKernel {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Integrable (poissonKernel a b) (volume : Measure ℝ) := by
  have h1 : poissonKernel a b =
      fun y : ℝ ↦ (Real.pi⁻¹ * a⁻¹) * (1 + ((y - b) / a) ^ 2)⁻¹ := by
    ext y; rw [poissonKernel_def]; field_simp [ha.ne']; ring
  rw [h1]
  exact ((integrable_inv_one_add_sq.comp_div ha.ne').comp_sub_right b).const_mul _

theorem memLp_poissonKernel {a : ℝ} (ha : 0 < a) (b : ℝ) :
    MemLp (poissonKernel a b) 2 (volume : Measure ℝ) := by
  have hcont : Continuous (poissonKernel a b) := by
    have h1 : poissonKernel a b =
        fun y : ℝ ↦ Real.pi⁻¹ * (a / ((y - b) ^ 2 + a ^ 2)) := by rfl
    rw [h1]
    exact continuous_const.mul (continuous_const.div (by fun_prop) fun y ↦ by positivity)
  have hint2 : Integrable (fun y : ℝ ↦ ‖poissonKernel a b y‖ ^ (2 : ℝ)) (volume : Measure ℝ) := by
    have heq : (fun y : ℝ ↦ ‖poissonKernel a b y‖ ^ (2 : ℝ)) =
        fun y : ℝ ↦ (Real.pi⁻¹ * a⁻¹) ^ 2 * ((1 + ((y - b) / a) ^ 2) ^ 2)⁻¹ := by
      ext y
      have hpos : 0 ≤ poissonKernel a b y := poissonKernel_nonneg ha.le b y
      rw [Real.norm_of_nonneg hpos, Real.rpow_two, poissonKernel_def]
      field_simp [ha.ne', Real.pi_ne_zero]
      ring
    have hint1 : Integrable (fun y : ℝ ↦ (1 + ((y - b) / a) ^ 2)⁻¹) volume :=
      (integrable_inv_one_add_sq.comp_div ha.ne').comp_sub_right b
    rw [heq]
    refine Integrable.const_mul ?_ _
    refine hint1.mono' (Continuous.aestronglyMeasurable (by
      refine ((continuous_const.add ((continuous_sub_right b |>.div_const a).pow 2)).pow 2).inv₀
        fun y ↦ ?_
      have hpos : 0 < 1 + ((y - b) / a) ^ 2 := by positivity
      exact pow_ne_zero 2 hpos.ne'))
      (Eventually.of_forall fun y ↦ ?_)
    have hge : 1 ≤ 1 + ((y - b) / a) ^ 2 := by linarith [sq_nonneg ((y - b) / a)]
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg _))]
    exact inv_anti₀ (by positivity) (by nlinarith)
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
    hcont.aestronglyMeasurable]
  refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) ?_
  have hlt : ∫⁻ y : ℝ, ‖poissonKernel a b y‖ₑ ^ (2 : ℝ) < ∞ := by
    have heq : (fun y : ℝ ↦ ‖poissonKernel a b y‖ₑ ^ (2 : ℝ)) =
        fun y : ℝ ↦ ENNReal.ofReal (‖poissonKernel a b y‖ ^ (2 : ℝ)) := by
      ext y; rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
    rw [heq, ← ofReal_integral_eq_lintegral_ofReal hint2
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
    exact ENNReal.ofReal_lt_top
  exact hlt.ne

/-- **Example 7 (Pointwise boundary jump `f_+ - f_- → f`)**: for any bounded continuous `φ : ℝ → ℂ`,
the Poisson integral `poissonIntegral φ a b` converges to `φ b` as `a → 0⁺`. -/
theorem tendsto_poissonIntegral_of_continuous_bounded {φ : ℝ → ℂ} (hφc : Continuous φ)
    {C : ℝ} (hC : ∀ x : ℝ, ‖φ x‖ ≤ C) (b : ℝ) :
    Tendsto (fun a : ℝ ↦ poissonIntegral φ a b) (𝓝[>] 0) (𝓝 (φ b)) := by
  have hcov : ∀ a : ℝ, 0 < a →
      poissonIntegral φ a b - φ b =
        ∫ u : ℝ, ((Real.pi⁻¹ * (1 + u ^ 2)⁻¹ : ℝ) : ℂ) * (φ (b + a * u) - φ b) := by
    intro a ha
    have hintK : Integrable (fun y : ℝ ↦ (poissonKernel a b y : ℂ) * φ b) volume :=
      ((integrable_poissonKernel ha b).ofReal).mul_const _
    have hintφ : Integrable (fun y : ℝ ↦ (poissonKernel a b y : ℂ) * φ y) volume := by
      refine ((integrable_poissonKernel ha b).const_mul C).mono' ?_ ?_
      · exact Continuous.aestronglyMeasurable (by
          refine (continuous_ofReal.comp ?_).mul hφc
          have h1 : poissonKernel a b =
              fun y : ℝ ↦ Real.pi⁻¹ * (a / ((y - b) ^ 2 + a ^ 2)) := by rfl
          rw [h1]
          exact continuous_const.mul (continuous_const.div (by fun_prop) fun y ↦ by positivity))
      · refine Eventually.of_forall fun y ↦ ?_
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (poissonKernel_nonneg ha.le b y),
          mul_comm C]
        exact mul_le_mul_of_nonneg_left (hC y) (poissonKernel_nonneg ha.le b y)
    have hK1 : ∫ y : ℝ, (poissonKernel a b y : ℂ) = 1 := by
      rw [integral_complex_ofReal, integral_poissonKernel ha b, ofReal_one]
    have hconst : φ b = ∫ y : ℝ, (poissonKernel a b y : ℂ) * φ b := by
      rw [integral_mul_const, hK1, one_mul]
    rw [poissonIntegral_def]
    conv_lhs => rhs; rw [hconst]
    rw [← integral_sub hintφ hintK]
    have hsub_eq : (fun y : ℝ ↦ (poissonKernel a b y : ℂ) * φ y -
        (poissonKernel a b y : ℂ) * φ b) =
        fun y : ℝ ↦ ((Real.pi⁻¹ * a⁻¹ * (1 + ((y - b) / a) ^ 2)⁻¹ : ℝ) : ℂ) *
          (φ y - φ b) := by
      ext y; rw [poissonKernel_def]; push_cast; field_simp [ha.ne']; ring
    rw [hsub_eq]
    let g₁ : ℝ → ℂ := fun t ↦
      ((Real.pi⁻¹ * a⁻¹ * (1 + (t / a) ^ 2)⁻¹ : ℝ) : ℂ) * (φ (t + b) - φ b)
    have hadd : ∫ y : ℝ, ((Real.pi⁻¹ * a⁻¹ * (1 + ((y - b) / a) ^ 2)⁻¹ : ℝ) : ℂ) *
        (φ y - φ b) = ∫ t : ℝ, g₁ t := by
      have hs := integral_sub_right_eq_self (μ := volume) g₁ b
      refine (integral_congr_ae (Eventually.of_forall fun y ↦ ?_)).trans hs
      dsimp only [g₁]; ring_nf
    rw [hadd]
    have hcomp := Measure.integral_comp_mul_left g₁ a
    rw [abs_of_pos (inv_pos.mpr ha), real_smul] at hcomp
    have hm := congrArg ((a : ℂ) * ·) hcomp
    rw [← mul_assoc, ← ofReal_mul, mul_inv_cancel₀ ha.ne', ofReal_one, one_mul] at hm
    rw [← hm, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    dsimp only [g₁]
    rw [mul_div_cancel_left₀ u ha.ne', add_comm (a * u) b]
    push_cast; field_simp [ha.ne']
  let F : ℝ → ℝ → ℂ := fun a u ↦ ((Real.pi⁻¹ * (1 + u ^ 2)⁻¹ : ℝ) : ℂ) * (φ (b + a * u) - φ b)
  let bound : ℝ → ℝ := fun u ↦ (Real.pi⁻¹ * (1 + u ^ 2)⁻¹) * (2 * C)
  have hF_meas : ∀ᶠ a in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (F a) volume :=
    Eventually.of_forall fun a ↦ Continuous.aestronglyMeasurable (by
      refine (continuous_ofReal.comp ?_).mul ((hφc.comp (by fun_prop)).sub continuous_const)
      exact continuous_const.mul ((continuous_const.add (continuous_pow 2)).inv₀
        (f := fun u : ℝ ↦ 1 + u ^ 2) fun u ↦ by positivity))
  have hF_bound : ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ᵐ u ∂volume, ‖F a u‖ ≤ bound u := by
    refine Eventually.of_forall fun a ↦ Eventually.of_forall fun u ↦ ?_
    dsimp only [F, bound]
    rw [norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr Real.pi_pos.le)
        (inv_nonneg.mpr (by positivity)))]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (inv_nonneg.mpr Real.pi_pos.le)
      (inv_nonneg.mpr (by positivity)))
    calc ‖φ (b + a * u) - φ b‖ ≤ ‖φ (b + a * u)‖ + ‖φ b‖ := norm_sub_le _ _
      _ ≤ C + C := add_le_add (hC _) (hC _)
      _ = 2 * C := by ring
  have hbound_int : Integrable bound volume :=
    (integrable_inv_one_add_sq.const_mul Real.pi⁻¹).mul_const (2 * C)
  have hF_lim : ∀ᵐ u ∂volume, Tendsto (fun a : ℝ ↦ F a u) (𝓝[>] 0) (𝓝 0) := by
    refine Eventually.of_forall fun u ↦ ?_
    have harg : Tendsto (fun a : ℝ ↦ b + a * u) (𝓝[>] 0) (𝓝 b) := by
      have hc : Continuous (fun a : ℝ ↦ b + a * u) :=
        continuous_const.add (continuous_id.mul continuous_const)
      have h0 : b + (0 : ℝ) * u = b := by simp
      have ht := (hc.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      rwa [h0] at ht
    have hdiff : Tendsto (fun a : ℝ ↦ φ (b + a * u) - φ b) (𝓝[>] 0) (𝓝 0) := by
      simpa using (hφc.continuousAt.tendsto.comp harg).sub_const (φ b)
    simpa [F] using tendsto_const_nhds.mul hdiff
  have htend : Tendsto (fun a : ℝ ↦ ∫ u : ℝ, F a u) (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_integral_filter_of_dominated_convergence bound hF_meas hF_bound hbound_int
      hF_lim
  have hcongr : ∀ᶠ a in 𝓝[>] (0 : ℝ), poissonIntegral φ a b = φ b + ∫ u : ℝ, F a u :=
    (eventually_nhdsWithin_of_forall fun a ha ↦ hcov a ha).mono fun a ha ↦ by
      dsimp only [F] at ha ⊢; rw [← ha]; ring
  have hsum : Tendsto (fun a : ℝ ↦ φ b + ∫ u : ℝ, F a u) (𝓝[>] 0) (𝓝 (φ b)) := by
    simpa using (tendsto_const_nhds (x := φ b)).add htend
  exact hsum.congr' (hcongr.mono fun a ha ↦ ha.symm)

/-- The `L²`-valued Poisson operator `f ↦ ∫ u, π⁻¹ (1 + u²)⁻¹ • ρ₂(1, a u) f du` for `a > 0`. -/
noncomputable def poissonOp (a : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    Lp ℂ 2 (volume : Measure ℝ) :=
  ∫ u : ℝ, (Real.pi⁻¹ * (1 + u ^ 2)⁻¹) • affineLpRep 2 (Aff.mkPair 1 (a * u) one_pos) f

theorem poissonOp_def (a : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    poissonOp a f =
      ∫ u : ℝ, (Real.pi⁻¹ * (1 + u ^ 2)⁻¹) • affineLpRep 2 (Aff.mkPair 1 (a * u) one_pos) f :=
  by rfl

private lemma integrable_poissonOp_integrand (a : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    Integrable
      (fun u : ℝ ↦ (Real.pi⁻¹ * (1 + u ^ 2)⁻¹) • affineLpRep 2 (Aff.mkPair 1 (a * u) one_pos) f)
      (volume : Measure ℝ) := by
  have hcont_g : Continuous (fun u : ℝ ↦ Aff.mkPair 1 (a * u) one_pos) := by
    rw [Aff.isEmbedding_val.continuous_iff]
    exact Continuous.prodMk continuous_const (continuous_const.mul continuous_id)
  have hcont_c : Continuous (fun u : ℝ ↦ Real.pi⁻¹ * (1 + u ^ 2)⁻¹) :=
    continuous_const.mul ((continuous_const.add (continuous_pow 2)).inv₀
      (f := fun u : ℝ ↦ 1 + u ^ 2) fun u ↦ by positivity)
  have hcont : Continuous (fun u : ℝ ↦
      (Real.pi⁻¹ * (1 + u ^ 2)⁻¹) • affineLpRep 2 (Aff.mkPair 1 (a * u) one_pos) f) :=
    hcont_c.smul ((continuous_affineLpRep_apply ENNReal.ofNat_ne_top f).comp hcont_g)
  refine ((integrable_inv_one_add_sq.const_mul Real.pi⁻¹).mul_const ‖f‖).mono'
    hcont.aestronglyMeasurable (Eventually.of_forall fun u ↦ ?_)
  rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr Real.pi_pos.le)
    (inv_nonneg.mpr (by positivity))), affineLpRep_norm]

private lemma memLp_poissonKernel_complex {a : ℝ} (ha : 0 < a) (b : ℝ) :
    MemLp (fun y : ℝ ↦ (poissonKernel a b y : ℂ)) 2 (volume : Measure ℝ) :=
  (memLp_poissonKernel ha b).ofReal

/-- Strong `L²` convergence of the Poisson operator `poissonOp a f → f` as `a → 0⁺`. -/
theorem tendsto_poissonOp_nhdsGT (f : Lp ℂ 2 (volume : Measure ℝ)) :
    Tendsto (fun a : ℝ ↦ poissonOp a f) (𝓝[>] 0) (𝓝 f) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hnorm_le : ∀ a : ℝ,
      ‖poissonOp a f - f‖ ≤
        ∫ u : ℝ, (Real.pi⁻¹ * (1 + u ^ 2)⁻¹) *
          ‖affineLpRep 2 (Aff.mkPair 1 (a * u) one_pos) f - f‖ := by
    intro a
    have hconst : f = ∫ u : ℝ, (Real.pi⁻¹ * (1 + u ^ 2)⁻¹) • f := by
      have h1 : ∫ u : ℝ, Real.pi⁻¹ * (1 + u ^ 2)⁻¹ = 1 := by
        rw [integral_const_mul, integral_univ_inv_one_add_sq, inv_mul_cancel₀ Real.pi_ne_zero]
      rw [integral_smul_const, h1, one_smul]
    have hsub : poissonOp a f - f =
        ∫ u : ℝ, (Real.pi⁻¹ * (1 + u ^ 2)⁻¹) •
          (affineLpRep 2 (Aff.mkPair 1 (a * u) one_pos) f - f) := by
      conv_lhs => rhs; rw [hconst]
      rw [poissonOp_def, ← integral_sub (integrable_poissonOp_integrand a f)
        ((integrable_inv_one_add_sq.const_mul Real.pi⁻¹).smul_const f)]
      refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
      dsimp only; rw [← smul_sub]
    rw [hsub]
    refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae
      (Eventually.of_forall fun u ↦ ?_))
    dsimp only
    rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr Real.pi_pos.le)
      (inv_nonneg.mpr (by positivity)))]
  let G : ℝ → ℝ → ℝ := fun a u ↦
    (Real.pi⁻¹ * (1 + u ^ 2)⁻¹) * ‖affineLpRep 2 (Aff.mkPair 1 (a * u) one_pos) f - f‖
  let bound : ℝ → ℝ := fun u ↦ (Real.pi⁻¹ * (1 + u ^ 2)⁻¹) * (2 * ‖f‖)
  have hG_meas : ∀ᶠ a in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (G a) volume := by
    refine Eventually.of_forall fun a ↦ Continuous.aestronglyMeasurable ?_
    have hcont_g : Continuous (fun u : ℝ ↦ Aff.mkPair 1 (a * u) one_pos) := by
      rw [Aff.isEmbedding_val.continuous_iff]
      exact Continuous.prodMk continuous_const (continuous_const.mul continuous_id)
    have hcont_c : Continuous (fun u : ℝ ↦ Real.pi⁻¹ * (1 + u ^ 2)⁻¹) :=
      continuous_const.mul ((continuous_const.add (continuous_pow 2)).inv₀
        (f := fun u : ℝ ↦ 1 + u ^ 2) fun u ↦ by positivity)
    exact hcont_c.mul
      (((continuous_affineLpRep_apply ENNReal.ofNat_ne_top f).comp hcont_g).sub
        continuous_const).norm
  have hG_bound : ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ᵐ u ∂volume, ‖G a u‖ ≤ bound u := by
    refine Eventually.of_forall fun a ↦ Eventually.of_forall fun u ↦ ?_
    dsimp only [G, bound]
    have hnonneg : 0 ≤ Real.pi⁻¹ * (1 + u ^ 2)⁻¹ :=
      mul_nonneg (inv_nonneg.mpr Real.pi_pos.le) (inv_nonneg.mpr (by positivity))
    rw [Real.norm_of_nonneg (mul_nonneg hnonneg (norm_nonneg _))]
    refine mul_le_mul_of_nonneg_left ?_ hnonneg
    calc ‖affineLpRep 2 (Aff.mkPair 1 (a * u) one_pos) f - f‖
        ≤ ‖affineLpRep 2 (Aff.mkPair 1 (a * u) one_pos) f‖ + ‖f‖ := norm_sub_le _ _
      _ = ‖f‖ + ‖f‖ := by rw [affineLpRep_norm]
      _ = 2 * ‖f‖ := by ring
  have hbound_int : Integrable bound volume :=
    (integrable_inv_one_add_sq.const_mul Real.pi⁻¹).mul_const (2 * ‖f‖)
  have hG_lim : ∀ᵐ u ∂volume, Tendsto (fun a : ℝ ↦ G a u) (𝓝[>] 0) (𝓝 0) := by
    refine Eventually.of_forall fun u ↦ ?_
    have hcont_g : Continuous (fun a : ℝ ↦ Aff.mkPair 1 (a * u) one_pos) := by
      rw [Aff.isEmbedding_val.continuous_iff]
      exact Continuous.prodMk continuous_const (continuous_id.mul continuous_const)
    have h1 : Aff.mkPair 1 (0 * u) one_pos = 1 := Aff.ext_ab rfl (by simp)
    have ht : Tendsto (fun a : ℝ ↦ affineLpRep 2 (Aff.mkPair 1 (a * u) one_pos) f - f)
        (𝓝[>] 0) (𝓝 0) := by
      have h0 : affineLpRep 2 (Aff.mkPair 1 (0 * u) one_pos) f - f = 0 := by
        rw [h1, map_one, one_apply_eq_self, sub_self]
      have hc : Continuous (fun a : ℝ ↦
          affineLpRep 2 (Aff.mkPair 1 (a * u) one_pos) f - f) :=
        ((continuous_affineLpRep_apply ENNReal.ofNat_ne_top f).comp hcont_g).sub continuous_const
      exact h0 ▸ hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa [G] using tendsto_const_nhds.mul ht.norm
  have htend_int : Tendsto (fun a : ℝ ↦ ∫ u : ℝ, G a u) (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_integral_filter_of_dominated_convergence bound hG_meas hG_bound hbound_int
      hG_lim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_int
    (Eventually.of_forall fun a ↦ norm_nonneg _) (Eventually.of_forall hnorm_le)

/-- The continuous linear operator on `L²(ℝ)` implementing `poissonOp a`. -/
noncomputable def poissonOpCLM (a : ℝ) :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  LinearMap.mkContinuous
    { toFun := poissonOp a
      map_add' := fun f₁ f₂ ↦ by
        simp only [poissonOp_def]
        have heq : (fun u : ℝ ↦ (Real.pi⁻¹ * (1 + u ^ 2)⁻¹) •
            affineLpRep 2 (Aff.mkPair 1 (a * u) one_pos) (f₁ + f₂)) =
            fun u : ℝ ↦
              (Real.pi⁻¹ * (1 + u ^ 2)⁻¹) • affineLpRep 2 (Aff.mkPair 1 (a * u) one_pos) f₁ +
              (Real.pi⁻¹ * (1 + u ^ 2)⁻¹) • affineLpRep 2 (Aff.mkPair 1 (a * u) one_pos) f₂ := by
          ext1 u; rw [map_add, smul_add]
        rw [heq, integral_add (integrable_poissonOp_integrand a f₁)
          (integrable_poissonOp_integrand a f₂)]
      map_smul' := fun c f ↦ by
        simp only [poissonOp_def, RingHom.id_apply]
        have heq : (fun u : ℝ ↦ (Real.pi⁻¹ * (1 + u ^ 2)⁻¹) •
            affineLpRep 2 (Aff.mkPair 1 (a * u) one_pos) (c • f)) =
            fun u : ℝ ↦ c • ((Real.pi⁻¹ * (1 + u ^ 2)⁻¹) •
              affineLpRep 2 (Aff.mkPair 1 (a * u) one_pos) f) := by
          ext1 u; rw [map_smul, smul_comm]
        rw [heq, integral_smul] }
    1 fun f ↦ by
      rw [one_mul]
      change ‖poissonOp a f‖ ≤ ‖f‖
      rw [poissonOp_def]
      refine (norm_integral_le_integral_norm _).trans ?_
      have heq : (fun u : ℝ ↦ ‖(Real.pi⁻¹ * (1 + u ^ 2)⁻¹) •
          affineLpRep 2 (Aff.mkPair 1 (a * u) one_pos) f‖) =
          fun u : ℝ ↦ (Real.pi⁻¹ * (1 + u ^ 2)⁻¹) * ‖f‖ := by
        ext u
        rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr Real.pi_pos.le)
          (inv_nonneg.mpr (by positivity))), affineLpRep_norm]
      rw [heq, integral_mul_const, integral_const_mul, integral_univ_inv_one_add_sq,
        inv_mul_cancel₀ Real.pi_ne_zero, one_mul]

@[simp, grind =]
theorem poissonOpCLM_apply (a : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    poissonOpCLM a f = poissonOp a f := by rfl

private lemma poissonKernel_translate_toLp {a : ℝ} (ha : 0 < a) (b : ℝ) :
    affineLpRep 2 (Aff.mkPair 1 b one_pos)
        ((memLp_poissonKernel_complex ha 0).toLp (fun y : ℝ ↦ (poissonKernel a 0 y : ℂ))) =
      (memLp_poissonKernel_complex ha b).toLp (fun y : ℝ ↦ (poissonKernel a b y : ℂ)) := by
  apply Lp.ext
  have hqmp : QuasiMeasurePreserving (fun y : ℝ ↦ (Aff.mkPair 1 b one_pos)⁻¹.a * y +
      (Aff.mkPair 1 b one_pos)⁻¹.b) (volume : Measure ℝ) (volume : Measure ℝ) :=
    QuasiMeasurePreserving.of_map_le_smul
      ((measurable_const_mul _).add measurable_const)
      (map_affine_real_volume (Aff.mkPair 1 b one_pos)).le
  filter_upwards [affineLpRep_coeFn 2 (Aff.mkPair 1 b one_pos)
      ((memLp_poissonKernel_complex ha 0).toLp (fun y : ℝ ↦ (poissonKernel a 0 y : ℂ))),
    (memLp_poissonKernel_complex ha b).coeFn_toLp,
    hqmp.ae_eq_comp (memLp_poissonKernel_complex ha 0).coeFn_toLp] with y h1 h2 h3
  dsimp only [Function.comp_def] at h3
  rw [h1, affineActionFn_apply]
  have ha1 : (Aff.mkPair 1 b one_pos)⁻¹.a = 1 := by simp
  have hb1 : (Aff.mkPair 1 b one_pos)⁻¹.b = -b := by simp
  rw [ha1, hb1] at h3 ⊢
  rw [one_mul, ← sub_eq_add_neg] at h3 ⊢
  simp only [ENNReal.toReal_ofNat, one_div, Real.one_rpow, ofReal_one, one_mul]
  rw [h3, h2]
  simp [poissonKernel_def]

private lemma poissonIntegral_eq_lpPairing {a : ℝ} (ha : 0 < a)
    (g : Lp ℂ 2 (volume : Measure ℝ)) (b : ℝ) :
    poissonIntegral (g : ℝ → ℂ) a b =
      (ContinuousLinearMap.mul ℂ ℂ).lpPairing volume 2 2
        (affineLpRep 2 (Aff.mkPair 1 b one_pos)
          ((memLp_poissonKernel_complex ha 0).toLp (fun y : ℝ ↦ (poissonKernel a 0 y : ℂ)))) g := by
  rw [poissonKernel_translate_toLp ha b, ContinuousLinearMap.lpPairing_eq_integral,
    poissonIntegral_def]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_poissonKernel_complex ha b).coeFn_toLp] with y hy
  simp [hy]

private lemma continuous_poissonIntegral_lp {a : ℝ} (ha : 0 < a)
    (g : Lp ℂ 2 (volume : Measure ℝ)) :
    Continuous (fun b : ℝ ↦ poissonIntegral (g : ℝ → ℂ) a b) := by
  have hcont_g : Continuous (fun b : ℝ ↦ Aff.mkPair 1 b one_pos) := by
    rw [Aff.isEmbedding_val.continuous_iff]
    exact Continuous.prodMk continuous_const continuous_id
  have hc : Continuous (fun b : ℝ ↦
      (ContinuousLinearMap.mul ℂ ℂ).lpPairing volume 2 2
        (affineLpRep 2 (Aff.mkPair 1 b one_pos)
          ((memLp_poissonKernel_complex ha 0).toLp (fun y : ℝ ↦ (poissonKernel a 0 y : ℂ)))) g) :=
    (((ContinuousLinearMap.mul ℂ ℂ).lpPairing volume 2 2).flip g).continuous.comp
      ((continuous_affineLpRep_apply (p := 2) ENNReal.ofNat_ne_top _).comp hcont_g)
  simpa only [← poissonIntegral_eq_lpPairing ha g] using hc

private lemma poissonIntegral_schwartz_fubini {a : ℝ} (ha : 0 < a) (φ ψ : 𝓢(ℝ, ℂ)) :
    ∫ u : ℝ, ((Real.pi⁻¹ * (1 + u ^ 2)⁻¹ : ℝ) : ℂ) * ∫ y : ℝ, φ (y + a * u) * ψ y =
      ∫ b : ℝ, φ b * ∫ y : ℝ, (poissonKernel a b y : ℂ) * ψ y := by
  let Cφ : ℝ := (SchwartzMap.seminorm ℝ 0 0) φ
  have hCφ' : ∀ x : ℝ, ‖φ x‖ ≤ Cφ := fun x ↦ SchwartzMap.norm_le_seminorm ℝ φ x
  let F₁ : ℝ → ℝ → ℂ := fun u y ↦
    ((Real.pi⁻¹ * (1 + u ^ 2)⁻¹ : ℝ) : ℂ) * (φ (y + a * u) * ψ y)
  let F₂ : ℝ → ℝ → ℂ := fun b y ↦ φ b * ((poissonKernel a b y : ℂ) * ψ y)
  have hH₁_int : Integrable (Function.uncurry F₁) (volume.prod volume) := by
    have hdom : Integrable (fun p : ℝ × ℝ ↦
        (Real.pi⁻¹ * (1 + p.1 ^ 2)⁻¹) * (Cφ * ‖ψ p.2‖)) (volume.prod volume) :=
      (integrable_inv_one_add_sq.const_mul Real.pi⁻¹).mul_prod
        ((ψ.integrable (μ := volume)).norm.const_mul Cφ)
    refine hdom.mono' (Continuous.aestronglyMeasurable ?_) (Eventually.of_forall fun p ↦ ?_)
    · refine (continuous_ofReal.comp (continuous_const.mul ((continuous_const.add
        (continuous_fst.pow 2)).inv₀ (f := fun p : ℝ × ℝ ↦ 1 + p.1 ^ 2)
        fun _ ↦ by positivity))).mul
        ((φ.continuous.comp (continuous_snd.add (continuous_const.mul continuous_fst))).mul
          (ψ.continuous.comp continuous_snd))
    · dsimp only [Function.uncurry, F₁]
      rw [norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr Real.pi_pos.le)
          (inv_nonneg.mpr (by positivity)))]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hCφ' _) (norm_nonneg _))
        (mul_nonneg (inv_nonneg.mpr Real.pi_pos.le) (inv_nonneg.mpr (by positivity)))
  have hH₂_int : Integrable (Function.uncurry F₂) (volume.prod volume) := by
    have hdom : Integrable (fun p : ℝ × ℝ ↦
        ‖φ p.1‖ * ((Real.pi⁻¹ * a⁻¹) * ‖ψ p.2‖)) (volume.prod volume) :=
      (φ.integrable (μ := volume)).norm.mul_prod
        ((ψ.integrable (μ := volume)).norm.const_mul (Real.pi⁻¹ * a⁻¹))
    refine hdom.mono' (Continuous.aestronglyMeasurable ?_) (Eventually.of_forall fun p ↦ ?_)
    · refine (φ.continuous.comp continuous_fst).mul ((continuous_ofReal.comp ?_).mul
        (ψ.continuous.comp continuous_snd))
      exact continuous_const.mul (continuous_const.div (by fun_prop) fun _ ↦ by positivity)
    · dsimp only [Function.uncurry, F₂]
      rw [norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (poissonKernel_nonneg ha.le p.1 p.2)]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
        (norm_nonneg _)
      rw [poissonKernel_def]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr Real.pi_pos.le)
      rw [div_le_iff₀ (by positivity)]
      calc a = a⁻¹ * a ^ 2 := by field_simp [ha.ne']
        _ ≤ a⁻¹ * ((p.2 - p.1) ^ 2 + a ^ 2) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _))
              (inv_nonneg.mpr ha.le)
  have hS₁ := integral_integral_swap hH₁_int
  have hS₂ := integral_integral_swap hH₂_int
  have hL : ∫ u : ℝ, ((Real.pi⁻¹ * (1 + u ^ 2)⁻¹ : ℝ) : ℂ) * ∫ y : ℝ, φ (y + a * u) * ψ y =
      ∫ u : ℝ, ∫ y : ℝ, F₁ u y :=
    integral_congr_ae (Eventually.of_forall fun u ↦ (integral_const_mul _ _).symm)
  have hR : ∫ b : ℝ, φ b * ∫ y : ℝ, (poissonKernel a b y : ℂ) * ψ y =
      ∫ b : ℝ, ∫ y : ℝ, F₂ b y :=
    integral_congr_ae (Eventually.of_forall fun b ↦ (integral_const_mul _ _).symm)
  rw [hL, hR, hS₁, hS₂]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  have hswap_y₁ :
      (∫ u : ℝ, F₁ u y) =
        (∫ u : ℝ, ((Real.pi⁻¹ * (1 + u ^ 2)⁻¹ : ℝ) : ℂ) * φ (y + a * u)) * ψ y := by
    rw [← integral_mul_const]; exact integral_congr_ae (Eventually.of_forall fun _ ↦ by
      dsimp only [F₁]; ring)
  have hswap_y₂ : (∫ b : ℝ, F₂ b y) =
      (∫ b : ℝ, φ b * (poissonKernel a b y : ℂ)) * ψ y := by
    rw [← integral_mul_const]; exact integral_congr_ae (Eventually.of_forall fun _ ↦ by
      dsimp only [F₂]; ring)
  dsimp only
  rw [hswap_y₁, hswap_y₂]
  congr 1
  have hsub : ∫ b : ℝ, φ b * (poissonKernel a b y : ℂ) =
      ∫ t : ℝ, φ (y + t) * (poissonKernel a (y + t) y : ℂ) := by
    simpa [add_comm] using (integral_add_right_eq_self
      (fun b : ℝ ↦ φ b * (poissonKernel a b y : ℂ)) y).symm
  rw [hsub]
  have hcomp := Measure.integral_comp_mul_left
    (fun t : ℝ ↦ φ (y + t) * (poissonKernel a (y + t) y : ℂ)) a
  rw [abs_of_pos (inv_pos.mpr ha), real_smul] at hcomp
  have hscal : (a : ℂ) * ∫ u : ℝ, φ (y + a * u) * (poissonKernel a (y + a * u) y : ℂ) =
      ∫ t : ℝ, φ (y + t) * (poissonKernel a (y + t) y : ℂ) := by
    have := congrArg ((a : ℂ) * ·) hcomp
    simpa [← mul_assoc, mul_inv_cancel₀ (ofReal_ne_zero.mpr ha.ne')] using this
  rw [← hscal, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  dsimp only
  have hk : (a : ℂ) * (poissonKernel a (y + a * u) y : ℂ) =
      ((Real.pi⁻¹ * (1 + u ^ 2)⁻¹ : ℝ) : ℂ) := by
    rw [poissonKernel_def]
    push_cast
    have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    have hac : (a : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha.ne'
    have hden : (1 + (u : ℂ) ^ 2) ≠ 0 := by
      have : (1 + (u : ℂ) ^ 2) = ((1 + u ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [this, ofReal_ne_zero]
      positivity
    have hden2 : (↑y - (↑y + ↑a * ↑u)) ^ 2 + ↑a ^ 2 = (a : ℂ) ^ 2 * (1 + (u : ℂ) ^ 2) := by ring
    rw [hden2]
    field_simp [hpi, hac, hden]
  calc ((Real.pi⁻¹ * (1 + u ^ 2)⁻¹ : ℝ) : ℂ) * φ (y + a * u)
      = ((a : ℂ) * (poissonKernel a (y + a * u) y : ℂ)) * φ (y + a * u) := by rw [hk]
    _ = (a : ℂ) * (φ (y + a * u) * (poissonKernel a (y + a * u) y : ℂ)) := by ring

private lemma lp_two_norm_eq_rpow_integral (h : Lp ℂ 2 (volume : Measure ℝ)) :
    (∫ y : ℝ, ‖(h : ℝ → ℂ) y‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) = ‖h‖ := by
  have hsq : ‖h‖ ^ 2 = ∫ y : ℝ, ‖(h : ℝ → ℂ) y‖ ^ (2 : ℝ) := by
    have h1 : ‖h‖ ^ 2 = RCLike.re ⟪h, h⟫_ℂ := (inner_self_eq_norm_sq h).symm
    rw [h1, L2.inner_def]
    have hint : (∫ y : ℝ, ⟪(h : ℝ → ℂ) y, (h : ℝ → ℂ) y⟫_ℂ) =
        ∫ y : ℝ, ((‖(h : ℝ → ℂ) y‖ ^ (2 : ℝ) : ℝ) : ℂ) := by
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      dsimp only
      rw [inner_self_eq_norm_sq_to_K, Real.rpow_two, Complex.ofReal_pow]
      rfl
    rw [hint, integral_complex_ofReal]
    rfl
  rw [← hsq, ← Real.rpow_natCast ‖h‖ 2, ← Real.rpow_mul (norm_nonneg h)]
  norm_num

private lemma poissonIntegral_lp_le_aux {a : ℝ} (ha : 0 < a)
    (g : Lp ℂ 2 (volume : Measure ℝ)) (b : ℝ) :
    ‖poissonIntegral (g : ℝ → ℂ) a b‖ ≤
      ‖(memLp_poissonKernel_complex ha 0).toLp (fun y : ℝ ↦ (poissonKernel a 0 y : ℂ))‖ * ‖g‖ := by
  let K₀ : Lp ℂ 2 (volume : Measure ℝ) :=
    (memLp_poissonKernel_complex ha 0).toLp (fun y : ℝ ↦ (poissonKernel a 0 y : ℂ))
  have h1 : poissonIntegral (g : ℝ → ℂ) a b =
      (ContinuousLinearMap.mul ℂ ℂ).lpPairing volume 2 2
        (affineLpRep 2 (Aff.mkPair 1 b one_pos) K₀) g :=
    poissonIntegral_eq_lpPairing ha g b
  rw [h1, ContinuousLinearMap.lpPairing_eq_integral]
  have hhol := MeasureTheory.integral_mul_norm_le_Lp_mul_Lq (p := 2) (q := 2)
    Real.HolderConjugate.two_two
    (by simpa using Lp.memLp (affineLpRep 2 (Aff.mkPair 1 b one_pos) K₀))
    (by simpa using Lp.memLp g)
  calc ‖∫ y : ℝ, (affineLpRep 2 (Aff.mkPair 1 b one_pos) K₀ : ℝ → ℂ) y * (g : ℝ → ℂ) y‖
      ≤ ∫ y : ℝ, ‖(affineLpRep 2 (Aff.mkPair 1 b one_pos) K₀ : ℝ → ℂ) y‖ * ‖(g : ℝ → ℂ) y‖ := by
        refine (norm_integral_le_integral_norm _).trans_eq
          (integral_congr_ae (Eventually.of_forall fun y ↦ norm_mul _ _))
    _ ≤ ‖affineLpRep 2 (Aff.mkPair 1 b one_pos) K₀‖ * ‖g‖ := by
        rw [← affineLpRep_apply 2 (Aff.mkPair 1 b one_pos) K₀] at hhol
        rw [lp_two_norm_eq_rpow_integral (affineLpRep 2 (Aff.mkPair 1 b one_pos) K₀),
          lp_two_norm_eq_rpow_integral g] at hhol
        exact hhol
    _ = ‖K₀‖ * ‖g‖ := by rw [affineLpRep_norm]

/-- `poissonOp a f` agrees almost everywhere with `poissonIntegral (f : ℝ → ℂ) a` for every
`a > 0` and `f : Lp ℂ 2 volume`. -/
theorem poissonOp_coeFn {a : ℝ} (ha : 0 < a) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    (poissonOp a f : ℝ → ℂ) =ᵐ[volume] fun b : ℝ ↦ poissonIntegral (f : ℝ → ℂ) a b := by
  refine Lp.ae_eq_of_toTemperedDistribution_apply_eq (poissonOp a f)
    (continuous_poissonIntegral_lp ha f).locallyIntegrable fun φ ↦ ?_
  let K₀ : Lp ℂ 2 (volume : Measure ℝ) :=
    (memLp_poissonKernel_complex ha 0).toLp (fun y : ℝ ↦ (poissonKernel a 0 y : ℂ))
  let ev : 𝓢'(ℝ, ℂ) →L[ℂ] ℂ := PointwiseConvergenceCLM.evalCLM (RingHom.id ℂ) ℂ φ
  let Λ : Lp ℂ 2 volume →L[ℂ] ℂ := ev.comp (Lp.toTemperedDistributionCLM ℂ (volume : Measure ℝ) 2)
  let L₁ : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] ℂ := Λ.comp (poissonOpCLM a)
  let L₂ : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] ℂ :=
    LinearMap.mkContinuous
      { toFun := fun g ↦ ∫ b : ℝ, φ b • poissonIntegral (g : ℝ → ℂ) a b
        map_add' := fun g₁ g₂ ↦ by
          have hint : ∀ g : Lp ℂ 2 volume,
              Integrable (fun b : ℝ ↦ φ b • poissonIntegral (g : ℝ → ℂ) a b) volume := fun g ↦
            ((φ.integrable (μ := volume)).norm.mul_const (‖K₀‖ * ‖g‖)).mono'
              ((φ.continuous.smul (continuous_poissonIntegral_lp ha g)).aestronglyMeasurable)
              (Eventually.of_forall fun b ↦ by
                rw [norm_smul]
                exact mul_le_mul_of_nonneg_left (poissonIntegral_lp_le_aux ha g b) (norm_nonneg _))
          have heq : (fun b : ℝ ↦ φ b • poissonIntegral (⇑(g₁ + g₂)) a b) =
              fun b : ℝ ↦ φ b • poissonIntegral (g₁ : ℝ → ℂ) a b +
                φ b • poissonIntegral (g₂ : ℝ → ℂ) a b := by
            ext b
            rw [poissonIntegral_eq_lpPairing ha (g₁ + g₂) b, poissonIntegral_eq_lpPairing ha g₁ b,
              poissonIntegral_eq_lpPairing ha g₂ b, map_add, smul_add]
          rw [heq, integral_add (hint g₁) (hint g₂)]
        map_smul' := fun c g ↦ by
          have heq : (fun b : ℝ ↦ φ b • poissonIntegral (⇑(c • g)) a b) =
              fun b : ℝ ↦ c • (φ b • poissonIntegral (g : ℝ → ℂ) a b) := by
            ext b
            rw [poissonIntegral_eq_lpPairing ha (c • g) b, poissonIntegral_eq_lpPairing ha g b,
              map_smul, smul_comm]
          rw [heq, RingHom.id_apply, integral_smul] }
      ((∫ b : ℝ, ‖φ b‖) * ‖K₀‖) fun g ↦ by
        refine (norm_integral_le_integral_norm _).trans ?_
        refine (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
          ((φ.integrable (μ := volume)).norm.mul_const _)
          (Eventually.of_forall fun b ↦ ?_)).trans_eq (by rw [integral_mul_const, mul_assoc])
        dsimp only; rw [norm_smul]
        exact mul_le_mul_of_nonneg_left (poissonIntegral_lp_le_aux ha g b) (norm_nonneg _)
  have hL : L₁ = L₂ := by
    refine ContinuousLinearMap.ext fun g ↦ ?_
    refine DenseRange.induction_on
      (SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℂ) (p := 2) (μ := volume)
        ENNReal.ofNat_ne_top) g (isClosed_eq L₁.continuous L₂.continuous) fun ψ ↦ ?_
    let ψL : Lp ℂ 2 volume := SchwartzMap.toLpCLM ℝ ℂ 2 volume ψ
    have hψ_ae : (ψL : ℝ → ℂ) =ᵐ[volume] ⇑ψ := ψ.coeFn_toLp 2 volume
    have hL₁_eq : L₁ ψL =
        ∫ u : ℝ, ((Real.pi⁻¹ * (1 + u ^ 2)⁻¹ : ℝ) : ℂ) * ∫ y : ℝ, φ (y + a * u) * ψ y := by
      have hcomm : L₁ ψL =
          ∫ u : ℝ, ((Real.pi⁻¹ * (1 + u ^ 2)⁻¹ : ℝ) : ℂ) *
            (Lp.toTemperedDistribution (affineLpRep 2 (Aff.mkPair 1 (a * u) one_pos) ψL)) φ := by
        change Λ (poissonOp a ψL) = _
        rw [poissonOp_def, ← ContinuousLinearMap.integral_comp_comm Λ
          (integrable_poissonOp_integrand a ψL)]
        refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
        dsimp only
        rw [← smul_one_smul ℂ (Real.pi⁻¹ * (1 + u ^ 2)⁻¹), Λ.map_smul, real_smul, mul_one,
          smul_eq_mul]
        rfl
      rw [hcomm]
      refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
      dsimp only
      rw [Lp.toTemperedDistribution_apply]
      congr 1
      have h1 : ∫ x : ℝ, φ x • (affineLpRep 2 (Aff.mkPair 1 (a * u) one_pos) ψL : ℝ → ℂ) x =
          ∫ x : ℝ, φ x * ψ (x + -(a * u)) := by
        refine integral_congr_ae ?_
        have hqmp : QuasiMeasurePreserving (fun x : ℝ ↦ x - a * u) volume volume :=
          (measurePreserving_sub_right (volume : Measure ℝ) (a * u)).quasiMeasurePreserving
        filter_upwards [affineLpRep_coeFn 2 (Aff.mkPair 1 (a * u) one_pos) ψL,
          hqmp.ae_eq_comp hψ_ae] with x hx₁ hx₂
        dsimp only [Function.comp_def] at hx₂
        rw [hx₁, affineActionFn_apply, Aff.a_inv, Aff.b_inv, Aff.a_mkPair, Aff.b_mkPair, inv_one,
          Real.one_rpow, ofReal_one, one_mul, one_mul, neg_mul, mul_one, ← sub_eq_add_neg, hx₂,
          smul_eq_mul]
      rw [h1]
      have hs := integral_add_right_eq_self (μ := (volume : Measure ℝ))
        (fun y : ℝ ↦ φ (y + a * u) * ψ y) (-(a * u))
      have hs' : ∫ x : ℝ, φ x * ψ (x + -(a * u)) = ∫ y : ℝ, φ (y + a * u) * ψ y := by
        calc ∫ x : ℝ, φ x * ψ (x + -(a * u))
            = ∫ y : ℝ, φ (y + -(a * u) + a * u) * ψ (y + -(a * u)) := by
              refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
              dsimp only
              rw [neg_add_cancel_right]
          _ = ∫ y : ℝ, φ (y + a * u) * ψ y := hs
      exact hs'
    have hL₂_eq : L₂ ψL =
        ∫ b : ℝ, φ b * ∫ y : ℝ, (poissonKernel a b y : ℂ) * ψ y := by
      change ∫ b : ℝ, φ b • poissonIntegral (ψL : ℝ → ℂ) a b = _
      refine integral_congr_ae (Eventually.of_forall fun b ↦ ?_)
      dsimp only
      rw [smul_eq_mul, poissonIntegral_def]
      congr 1
      exact integral_congr_ae (hψ_ae.mono fun y hy ↦ by dsimp only; rw [hy])
    rw [hL₁_eq, hL₂_eq]
    exact poissonIntegral_schwartz_fubini ha φ ψ
  exact congrArg (fun T : Lp ℂ 2 volume →L[ℂ] ℂ ↦ T f) hL

/-- Normalized Cauchy jump slice
`b ↦ a^{-1/2} (𝒲₂(F_+) f (a, b) - 𝒲₂(F_-) f (a, b))` for `a > 0` and `f ∈ L²(ℝ)`. -/
noncomputable def cauchyJumpSliceFn (f : Lp ℂ 2 (volume : Measure ℝ)) {a : ℝ} (ha : 0 < a)
    (b : ℝ) : ℂ :=
  ((a ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
    (covariantTransformRep (affineLpRep 2)
        (cauchyPlusFunctional 2 ENNReal.ofNat_ne_top) f (Aff.mkPair a b ha) -
      covariantTransformRep (affineLpRep 2)
        (cauchyMinusFunctional 2 ENNReal.ofNat_ne_top) f (Aff.mkPair a b ha))

theorem cauchyJumpSliceFn_def (f : Lp ℂ 2 (volume : Measure ℝ)) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    cauchyJumpSliceFn f ha b =
      ((a ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        (covariantTransformRep (affineLpRep 2)
            (cauchyPlusFunctional 2 ENNReal.ofNat_ne_top) f (Aff.mkPair a b ha) -
          covariantTransformRep (affineLpRep 2)
            (cauchyMinusFunctional 2 ENNReal.ofNat_ne_top) f (Aff.mkPair a b ha)) := by rfl

/-- Pointwise identification `cauchyJumpSliceFn f ha b = poissonIntegral f a b`. -/
theorem cauchyJumpSliceFn_eq_poissonIntegral (f : Lp ℂ 2 (volume : Measure ℝ)) {a : ℝ}
    (ha : 0 < a) (b : ℝ) :
    cauchyJumpSliceFn f ha b = poissonIntegral (f : ℝ → ℂ) a b := by
  rw [cauchyJumpSliceFn_def]
  have hsub : covariantTransformRep (affineLpRep 2)
      (cauchyPlusFunctional 2 ENNReal.ofNat_ne_top -
        cauchyMinusFunctional 2 ENNReal.ofNat_ne_top) f (Aff.mkPair a b ha) =
      covariantTransformRep (affineLpRep 2)
          (cauchyPlusFunctional 2 ENNReal.ofNat_ne_top) f (Aff.mkPair a b ha) -
        covariantTransformRep (affineLpRep 2)
          (cauchyMinusFunctional 2 ENNReal.ofNat_ne_top) f (Aff.mkPair a b ha) := by
    simp [covariantTransformRep_apply]
  rw [← hsub, covariantTransformRep_cauchySub_eq_poisson, ENNReal.toReal_ofNat, Aff.a_mkPair,
    Aff.b_mkPair, ← mul_assoc, ← ofReal_mul, ← Real.rpow_add ha]
  norm_num

theorem cauchyJumpSliceFn_ae_eq_poissonOp (f : Lp ℂ 2 (volume : Measure ℝ)) {a : ℝ}
    (ha : 0 < a) :
    cauchyJumpSliceFn f ha =ᵐ[volume] (poissonOp a f : ℝ → ℂ) := by
  filter_upwards [poissonOp_coeFn ha f] with b hb
  rw [cauchyJumpSliceFn_eq_poissonIntegral, hb]

theorem memLp_cauchyJumpSliceFn (f : Lp ℂ 2 (volume : Measure ℝ)) {a : ℝ} (ha : 0 < a) :
    MemLp (cauchyJumpSliceFn f ha) 2 (volume : Measure ℝ) :=
  (Lp.memLp (poissonOp a f)).ae_eq (cauchyJumpSliceFn_ae_eq_poissonOp f ha).symm

/-- For every `a > 0` and `f ∈ L²(ℝ)`, the normalized covariant jump slice lies in `L²(ℝ)` and
equals `poissonOp a f`. -/
theorem toLp_cauchyJumpSliceFn_eq_poissonOp (f : Lp ℂ 2 (volume : Measure ℝ)) {a : ℝ}
    (ha : 0 < a) :
    (memLp_cauchyJumpSliceFn f ha).toLp (cauchyJumpSliceFn f ha) = poissonOp a f := by
  apply Lp.ext
  exact (memLp_cauchyJumpSliceFn f ha).coeFn_toLp.trans (cauchyJumpSliceFn_ae_eq_poissonOp f ha)

/-- **Example 7 (Eq. (7), `covariant-transfrom.tex:281-285`, strong `L²(ℝ)` covariant jump
convergence)**: as `a → 0⁺`, `a^{-1/2} (𝒲₂(F_+) f (a, ·) - 𝒲₂(F_-) f (a, ·))` converges to `f`
in `L²(ℝ)`. -/
theorem tendsto_cauchyJumpSliceFn_nhdsGT (f : Lp ℂ 2 (volume : Measure ℝ)) :
    Tendsto
      (fun a : ℝ ↦
        if ha : 0 < a then (memLp_cauchyJumpSliceFn f ha).toLp (cauchyJumpSliceFn f ha) else 0)
      (𝓝[>] 0) (𝓝 f) := by
  refine (tendsto_poissonOp_nhdsGT f).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
  simp [ha, toLp_cauchyJumpSliceFn_eq_poissonOp]

end PoissonJump

end Papers.arxiv_1011_3947
