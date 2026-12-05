module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gelio Alves, Yi-Kuo Yu, "Combining
   independent, arbitrarily weighted P-values: a new solution to an old problem using a novel
   expansion with controllable accuracy", arXiv:1011.6627, https://arxiv.org/abs/1011.6627.
   Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Probability.HasLaw
public import TauCeti.Probability.Distributions.Exponential.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic

import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Gamma.Cdf

/-!
# Exponential Pushforward of Uniform P-Values and Erlang Survival Kernel

This module establishes the foundational negative-logarithm transformation mapping `(0, 1]`-uniform
P-values to exponential random variables, together with the Erlang survival sum `erlangSurvivalH`
entering exact combined P-value formulas.

## Main declarations

* `map_neg_log_uniformMeasure_zero_one`, `hasLaw_neg_log_of_uniformMeasure_zero_one`,
  `hasLaw_neg_mul_log_of_uniformMeasure_zero_one`: pushforward of `uniformMeasure 0 1` under
  `x ↦ -log x` and `x ↦ -w * log x` to `expMeasure 1` and `expMeasure w⁻¹`.
* `erlangSurvivalH`, `erlangSurvivalH_def`, `erlangSurvivalH_zero`, `erlangSurvivalH_zero_left`,
  `erlangSurvivalH_succ`, `erlangSurvivalH_pos`, `erlangSurvivalH_nonneg`,
  `erlangSurvivalH_le_one`: the Erlang survival function
  `H(x, n) = exp (-x) * ∑ k ∈ range (n + 1), x ^ k / k!` and its basic bounds.
* `hasDerivAt_erlangSurvivalH`, `deriv_erlangSurvivalH`,
  `integrableOn_pow_div_factorial_mul_exp_Ici`, `setIntegral_pow_div_factorial_mul_exp_Ici`,
  `one_sub_cdf_gammaMeasure_natCast`: derivative, improper upper-tail integral identity, and
  gamma-CDF bridge for `erlangSurvivalH`.

## Source correspondence

Formalizes the negative-logarithm exponential transformation and the Erlang survival kernel
Eq. (17) from Section 4 of Gelio Alves and Yi-Kuo Yu, "Combining independent, arbitrarily
weighted P-values: a new solution to an old problem using a novel expansion with controllable
accuracy" (`arXiv:1011.6627v1`, `Stat_corr_arXiv.tex`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal

namespace Papers.arxiv_1011_6627

/-! ### Section 1: Uniform `(0, 1]` to Exponential Bridge -/

section UniformExponentialBridge

/-- Pushing the standard uniform law on `(0, 1]` forward along `x ↦ -log x` yields the unit-rate
exponential distribution. -/
theorem map_neg_log_uniformMeasure_zero_one :
    (TauCeti.Probability.uniformMeasure 0 1).map (fun x : ℝ ↦ -Real.log x) = expMeasure 1 := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have hmeas : Measurable (fun x : ℝ ↦ -Real.log x) := by fun_prop
  let _ : IsProbabilityMeasure ((TauCeti.Probability.uniformMeasure 0 1).map
      (fun x : ℝ ↦ -Real.log x)) :=
    (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).2 inferInstance
  apply Measure.eq_of_cdf
  ext t
  rw [Measure.cdf_map _ _ hmeas.aemeasurable, cdf_expMeasure_eq zero_lt_one t]
  rw [Measure.real, TauCeti.Probability.uniformMeasure_apply]
  have hlen : (ENNReal.ofReal (1 - 0))⁻¹ = 1 := by norm_num
  rw [hlen, one_mul]
  by_cases ht : 0 ≤ t
  · have hexp_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 ht)
    have hset : (fun x : ℝ ↦ -Real.log x) ⁻¹' Iic t ∩ Ioc 0 1 = Icc (Real.exp (-t)) 1 := by
      ext x
      simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioc, mem_Icc]
      constructor
      · rintro ⟨hlog, hx0, hx1⟩
        refine ⟨(Real.le_log_iff_exp_le hx0).1 (by linarith), hx1⟩
      · rintro ⟨hexp, hx1⟩
        have hx0 : 0 < x := (Real.exp_pos (-t)).trans_le hexp
        refine ⟨?_, hx0, hx1⟩
        have hlog : -t ≤ Real.log x := (Real.le_log_iff_exp_le hx0).2 hexp
        linarith
    rw [hset, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.2 hexp_le), ite_eq_left ht,
      one_mul]
  · have hset : (fun x : ℝ ↦ -Real.log x) ⁻¹' Iic t ∩ Ioc 0 1 = ∅ := by
      ext x
      simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioc, mem_empty_iff_false, iff_false]
      rintro ⟨hlog, hx0, hx1⟩
      have hnonpos : Real.log x ≤ 0 := Real.log_nonpos hx0.le hx1
      linarith
    rw [hset, measure_empty, ENNReal.toReal_zero, ite_eq_right ht]

/-- If `X` is uniformly distributed on `(0, 1]`, then `-log X` follows the unit-rate exponential
distribution. -/
theorem hasLaw_neg_log_of_uniformMeasure_zero_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : HasLaw X (TauCeti.Probability.uniformMeasure 0 1) P) :
    HasLaw (fun ω ↦ -Real.log (X ω)) (expMeasure 1) P := by
  have h := (hasLaw_map (by fun_prop : Measurable fun x : ℝ ↦ -Real.log x).aemeasurable).fun_comp hX
  rwa [map_neg_log_uniformMeasure_zero_one] at h

/-- If `X` is uniformly distributed on `(0, 1]` and `0 < w`, then `-w * log X` follows the
exponential distribution of rate `w⁻¹`. -/
theorem hasLaw_neg_mul_log_of_uniformMeasure_zero_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {w : ℝ}
    (hX : HasLaw X (TauCeti.Probability.uniformMeasure 0 1) P) (hw : 0 < w) :
    HasLaw (fun ω ↦ -w * Real.log (X ω)) (expMeasure w⁻¹) P := by
  have h1 := hasLaw_neg_log_of_uniformMeasure_zero_one hX
  have h2 := (hasLaw_map (by fun_prop : Measurable (w * ·)).aemeasurable).fun_comp h1
  rw [TauCeti.Probability.expMeasure_map_const_mul hw, one_div] at h2
  exact h2.congr (ae_of_all _ fun ω ↦ by ring)

end UniformExponentialBridge

/-! ### Section 2: Erlang Survival Sum -/

section ErlangSurvival

/-- The Erlang survival sum `H(x, n) = exp (-x) * ∑ k ∈ range (n + 1), x ^ k / k!`, equal for
`0 ≤ x` to the upper-tail probability of an Erlang distribution with shape `n + 1` and unit
rate. -/
def erlangSurvivalH (x : ℝ) (n : ℕ) : ℝ :=
  Real.exp (-x) * ∑ k ∈ Finset.range (n + 1), x ^ k / (k.factorial : ℝ)

/-- Defining formula for `erlangSurvivalH`. -/
theorem erlangSurvivalH_def (x : ℝ) (n : ℕ) :
    erlangSurvivalH x n =
      Real.exp (-x) * ∑ k ∈ Finset.range (n + 1), x ^ k / (k.factorial : ℝ) := by
  rw [erlangSurvivalH]

@[simp, grind =]
theorem erlangSurvivalH_zero (x : ℝ) : erlangSurvivalH x 0 = Real.exp (-x) := by
  simp [erlangSurvivalH]

@[simp, grind =]
theorem erlangSurvivalH_zero_left (n : ℕ) : erlangSurvivalH 0 n = 1 := by
  rw [erlangSurvivalH, neg_zero, Real.exp_zero, one_mul]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    simp

/-- Recurrence in the truncation order `n` for `erlangSurvivalH`. -/
theorem erlangSurvivalH_succ (x : ℝ) (n : ℕ) :
    erlangSurvivalH x (n + 1) =
      erlangSurvivalH x n + Real.exp (-x) * (x ^ (n + 1) / ((n + 1).factorial : ℝ)) := by
  rw [erlangSurvivalH, Finset.sum_range_succ, mul_add, ← erlangSurvivalH]

/-- For nonnegative `x`, the Erlang survival sum `erlangSurvivalH x n` is strictly positive. -/
theorem erlangSurvivalH_pos {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : 0 < erlangSurvivalH x n := by
  rw [erlangSurvivalH]
  refine mul_pos (Real.exp_pos (-x)) ?_
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    exact add_pos_of_pos_of_nonneg ih (by positivity)

/-- For nonnegative `x`, `erlangSurvivalH x n` is nonnegative. -/
theorem erlangSurvivalH_nonneg {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : 0 ≤ erlangSurvivalH x n :=
  (erlangSurvivalH_pos hx n).le

/-- For nonnegative `x`, the Erlang survival sum `erlangSurvivalH x n` is at most `1`. -/
theorem erlangSurvivalH_le_one {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : erlangSurvivalH x n ≤ 1 := by
  have h := TauCeti.regularizedGamma_natCast (Nat.succ_ne_zero n) hx
  have hnn : 0 ≤ TauCeti.regularizedGamma ((n + 1 : ℕ) : ℝ) x :=
    TauCeti.regularizedGamma_nonneg _ _
  rw [h, ← erlangSurvivalH] at hnn
  linarith

/-- Differentiating `erlangSurvivalH x n` with respect to `x` telescopes the truncated exponential
series to the single boundary term `-((x ^ n / n!) * exp (-x))`. -/
theorem hasDerivAt_erlangSurvivalH (x : ℝ) (n : ℕ) :
    HasDerivAt (fun y ↦ erlangSurvivalH y n) (-(x ^ n / (n.factorial : ℝ) * Real.exp (-x))) x := by
  have hexp : HasDerivAt (fun y ↦ Real.exp (-y)) (-Real.exp (-x)) x :=
    ((hasDerivAt_neg x).exp).congr_deriv (by ring)
  induction n with
  | zero =>
    have hfun : (fun y ↦ erlangSurvivalH y 0) = fun y ↦ Real.exp (-y) :=
      funext erlangSurvivalH_zero
    rw [hfun]
    exact hexp.congr_deriv (by simp)
  | succ n ih =>
    have hfun : (fun y ↦ erlangSurvivalH y (n + 1)) =
        fun y ↦ erlangSurvivalH y n + Real.exp (-y) * (y ^ (n + 1) / ((n + 1).factorial : ℝ)) :=
      funext fun y ↦ erlangSurvivalH_succ y n
    rw [hfun]
    have hpow : HasDerivAt (fun y : ℝ ↦ y ^ (n + 1) / ((n + 1).factorial : ℝ))
        (((n + 1 : ℕ) : ℝ) * x ^ n / ((n + 1).factorial : ℝ)) x := by
      simpa using (hasDerivAt_pow (n + 1) x).div_const ((n + 1).factorial : ℝ)
    have hprod := hexp.mul hpow
    have hsum := ih.add hprod
    refine hsum.congr_deriv ?_
    have hfac : ((n + 1).factorial : ℝ) = ((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero n)
    rw [hfac, mul_div_mul_left _ _ hn1, ← hfac]
    ring

/-- Closed form for `deriv (fun y ↦ erlangSurvivalH y n) x`. -/
theorem deriv_erlangSurvivalH (x : ℝ) (n : ℕ) :
    deriv (fun y ↦ erlangSurvivalH y n) x = -(x ^ n / (n.factorial : ℝ) * Real.exp (-x)) :=
  (hasDerivAt_erlangSurvivalH x n).deriv

private lemma tendsto_erlangSurvivalH_atTop (n : ℕ) :
    Tendsto (fun x ↦ erlangSurvivalH x n) atTop (𝓝 0) := by
  induction n with
  | zero =>
    have hfun : (fun x ↦ erlangSurvivalH x 0) = fun x ↦ Real.exp (-x) :=
      funext erlangSurvivalH_zero
    rw [hfun]
    exact Real.tendsto_exp_neg_atTop_nhds_zero
  | succ n ih =>
    have hfun : (fun x ↦ erlangSurvivalH x (n + 1)) =
        fun x ↦ erlangSurvivalH x n +
          (1 / ((n + 1).factorial : ℝ)) * (x ^ (n + 1) * Real.exp (-x)) := by
      ext x
      rw [erlangSurvivalH_succ]
      ring
    rw [hfun]
    simpa using ih.add ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (n + 1)).const_mul
      (1 / ((n + 1).factorial : ℝ)))

private lemma hasDerivAt_neg_erlangSurvivalH_div {r : ℝ} (hr : 0 < r) (g : ℕ) (u : ℝ) :
    HasDerivAt (fun y ↦ -erlangSurvivalH (r * y) g / r ^ (g + 1))
      (u ^ g / (g.factorial : ℝ) * Real.exp (-(r * u))) u := by
  have hchain : HasDerivAt (fun y ↦ erlangSurvivalH (r * y) g)
      (-((r * u) ^ g / (g.factorial : ℝ) * Real.exp (-(r * u))) * r) u := by
    have hin : HasDerivAt (fun y ↦ r * y) r u := by
      simpa using (hasDerivAt_id u).const_mul r
    exact (hasDerivAt_erlangSurvivalH (r * u) g).comp u hin
  refine (hchain.neg.div_const (r ^ (g + 1))).congr_deriv ?_
  rw [mul_pow, pow_succ]
  field_simp [hr.ne']

/-- For positive rate `r`, the Erlang integrand `(u ^ g / g!) * exp (-(r * u))` is Lebesgue
integrable on every upper ray `[t, ∞)`. -/
theorem integrableOn_pow_div_factorial_mul_exp_Ici {r : ℝ} (hr : 0 < r) (g : ℕ) (t : ℝ) :
    IntegrableOn (fun u ↦ u ^ g / (g.factorial : ℝ) * Real.exp (-(r * u))) (Ici t) := by
  let f : ℝ → ℝ := fun u ↦ u ^ g / (g.factorial : ℝ) * Real.exp (-(r * u))
  let F : ℝ → ℝ := fun y ↦ -erlangSurvivalH (r * y) g / r ^ (g + 1)
  have hlim : Tendsto F atTop (𝓝 0) := by
    have hmul : Tendsto (fun y ↦ r * y) atTop atTop :=
      Filter.Tendsto.const_mul_atTop hr tendsto_id
    simpa [F] using ((tendsto_erlangSurvivalH_atTop g).comp hmul).neg.div_const (r ^ (g + 1))
  let a := max t 0
  have ha0 : 0 ≤ a := le_max_right t 0
  have hta : t ≤ a := le_max_left t 0
  have hint_Ioi : IntegrableOn f (Ioi a) := by
    refine integrableOn_Ioi_deriv_of_nonneg' (g := F) (l := 0)
      (fun u _ ↦ hasDerivAt_neg_erlangSurvivalH_div hr g u) (fun u hu ↦ ?_) hlim
    have hu0 : 0 ≤ u := ha0.trans hu.out.le
    exact mul_nonneg (div_nonneg (pow_nonneg hu0 g) (Nat.cast_nonneg _)) (Real.exp_nonneg _)
  have hint_Ici : IntegrableOn f (Ici a) :=
    (integrableOn_Ici_iff_integrableOn_Ioi).2 hint_Ioi
  have hcont_Icc : ContinuousOn f (Icc t a) := by fun_prop
  have hint_union : IntegrableOn f (Icc t a ∪ Ici a) :=
    hcont_Icc.integrableOn_Icc.union hint_Ici
  have hunion : Icc t a ∪ Ici a = Ici t := Icc_union_Ici_eq_Ici hta
  rwa [hunion] at hint_union

/-- Improper tail integral identity for the scaled Erlang kernel on `[t, ∞)`:
`∫ u in Ici t, (u ^ g / g!) * exp (-(r * u)) = erlangSurvivalH (r * t) g / r ^ (g + 1)`. -/
theorem setIntegral_pow_div_factorial_mul_exp_Ici {r : ℝ} (hr : 0 < r) (g : ℕ) (t : ℝ) :
    ∫ u in Ici t, u ^ g / (g.factorial : ℝ) * Real.exp (-(r * u)) =
      erlangSurvivalH (r * t) g / r ^ (g + 1) := by
  rw [integral_Ici_eq_integral_Ioi]
  let F : ℝ → ℝ := fun y ↦ -erlangSurvivalH (r * y) g / r ^ (g + 1)
  have hlim : Tendsto F atTop (𝓝 0) := by
    have hmul : Tendsto (fun y ↦ r * y) atTop atTop :=
      Filter.Tendsto.const_mul_atTop hr tendsto_id
    simpa [F] using ((tendsto_erlangSurvivalH_atTop g).comp hmul).neg.div_const (r ^ (g + 1))
  have hint : IntegrableOn (fun u ↦ u ^ g / (g.factorial : ℝ) * Real.exp (-(r * u))) (Ioi t) :=
    (integrableOn_Ici_iff_integrableOn_Ioi).1 (integrableOn_pow_div_factorial_mul_exp_Ici hr g t)
  rw [integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun u _ ↦ hasDerivAt_neg_erlangSurvivalH_div hr g u) hint hlim]
  simp [neg_div]

/-- For positive integer shape `n`, positive rate `r`, and `0 ≤ t`, the survival probability
`1 - cdf (gammaMeasure n r) t` of the Erlang distribution equals
`erlangSurvivalH (r * t) (n - 1)`. -/
theorem one_sub_cdf_gammaMeasure_natCast {r : ℝ} {n : ℕ} {t : ℝ} (hr : 0 < r) (hn : 0 < n)
    (ht : 0 ≤ t) :
    1 - cdf (gammaMeasure n r) t = erlangSurvivalH (r * t) (n - 1) := by
  rw [TauCeti.Probability.cdf_gammaMeasure_eq (Nat.cast_pos.2 hn) hr t,
    TauCeti.regularizedGamma_natCast hn.ne' (mul_nonneg hr.le ht), erlangSurvivalH,
    Nat.sub_add_cancel hn]
  ring

end ErlangSurvival

end Papers.arxiv_1011_6627

end
