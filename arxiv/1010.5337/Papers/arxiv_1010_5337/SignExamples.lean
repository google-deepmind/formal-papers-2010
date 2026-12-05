module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Árpád Baricz, Jetro Vesti, Matti Vuorinen,
   "On Kaluza's sign criterion for reciprocal power series", arXiv:1010.5337,
   https://arxiv.org/abs/1010.5337, DOI: https://doi.org/10.2478/v10062-011-0009-2. Original
   paper copyright (c) 2010 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1010_5337.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.PowerSeries.Derivative

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Kaluza Sign Property Examples and Counterexamples (Section 2)

This module formalizes the benchmark power series $f_1, f_2, f_3, f_4, f_5$ and the examples and
counterexamples in Section 2 of Baricz–Vesti–Vuorinen (`arXiv:1010.5337`): monotonicity types of
log-convex sequences, preservation under termwise integration versus failure under differentiation,
products, quotients, powers $\alpha > 1$, fractional powers $\alpha \in (0, 1)$ on valley
sequences, and failure when log-convexity holds only from index $n \ge 2$.

## Main declarations

- `Papers.arxiv_1010_5337.seqF1`, `seriesF1`, `seqF2`, `seriesF2`, `seriesF3`, `seqF4`,
  `seriesF4`, `seqF5`, `seriesF5`: the five benchmark sequences and formal power series.
- `Papers.arxiv_1010_5337.example_f1_logConvex_strictMono`,
  `Papers.arxiv_1010_5337.example_f2_logConvex_strictAnti`,
  `Papers.arxiv_1010_5337.example_f3_logConvex_strictAnti`,
  `Papers.arxiv_1010_5337.example_f4_logConvex_valley`: log-convexity, monotonicity types, and
  Kaluza sign property for $f_1, f_2, f_3, f_4$.
- `Papers.arxiv_1010_5337.hasKaluzaSignProperty_termwise_integral`,
  `Papers.arxiv_1010_5337.example_f2_deriv_not_kaluza`,
  `Papers.arxiv_1010_5337.example_f2_integral_kaluza`: termwise integration preserves
  log-convexity and the Kaluza sign property, whereas differentiation fails on $f_2$.
- `Papers.arxiv_1010_5337.example_f1_mul_f2_not_kaluza`,
  `Papers.arxiv_1010_5337.example_f2_div_f1_not_kaluza`: failure of the Kaluza sign property
  for $f_1 f_2$ and $f_2 / f_1$.
- `Papers.arxiv_1010_5337.example_f1_cube_not_kaluza`,
  `Papers.arxiv_1010_5337.example_f2_rpow_not_kaluza`: failure for $f_1^3$ and $f_2^{9/5}$.
- `Papers.arxiv_1010_5337.example_f4_sqrt_not_logConvex`,
  `Papers.arxiv_1010_5337.example_f4_inv_sqrt_erratum_witness`,
  `Papers.arxiv_1010_5337.isLogConvexSeq_rpow_termwise`: failure of log-convexity for
  $f_4^{1/2}$ together with witnesses certifying the source display erratum.
- `Papers.arxiv_1010_5337.example_f5_tail_logConvex_not_kaluza`: $f_5$ is log-convex for all
  $n \ge 2$ yet fails the Kaluza sign property.

## Source correspondence

- `main.tex` (`arXiv:1010.5337`), Section 2:
  - Example 2.4 (L384–390): `seqF1`, `seriesF1`, `example_f1_logConvex_strictMono`.
  - Example 2.5 (L392–400): `seqF2`, `seriesF2`, `seriesF2_eq_hypergeomSeries`,
    `tsum_seriesF2_eq_neg_log_div`, `example_f2_logConvex_strictAnti`, `seriesF3`,
    `example_f3_logConvex_strictAnti`.
  - Example 2.6 (L402–408): `seqF4`, `seriesF4`, `example_f4_logConvex_valley`.
  - Termwise integration remark (L412–419) and Example 2.7 (L427–437):
    `hasKaluzaSignProperty_termwise_integral`, `example_f2_deriv_not_kaluza`,
    `example_f2_integral_kaluza`.
  - Example 2.8 (L447–453): `example_f1_mul_f2_not_kaluza`, `example_f2_div_f1_not_kaluza`.
  - Example 2.9 (L455–462): `example_f1_cube_not_kaluza`, `example_f2_rpow_not_kaluza`.
  - Example 2.10 (L464–489): `example_f4_sqrt_not_logConvex`,
    `example_f4_inv_sqrt_erratum_witness`, `isLogConvexSeq_rpow_termwise`.
  - Series $f_5$ remark (L491–498): `seqF5`, `seriesF5`,
    `example_f5_tail_logConvex_not_kaluza`.

## Formalization notes

- In Example 2.10 (`main.tex` L483–485), the displayed expansion prints
  `1 / [f_4(x)]^{1/2}` on the left-hand side of
  `1 + (77/160) x + (18391/51200) x^2 + (4727893/8192000) x^3 + (190367203/209715200) x^4 + ...`,
  which is in fact the expansion of `[f_4(x)]^{1/2}` (`example_f4_sqrt_not_logConvex`), whereas
  the degree-1 coefficient of `1 / [f_4(x)]^{1/2}` is `-77/160`
  (`example_f4_inv_sqrt_erratum_witness`).
- In Example 2.10 (`main.tex` L467, L471), the notation `{a_n^\alpha}` refers to the Maclaurin
  coefficients of `[f(x)]^\alpha` rather than termwise powers `(a_n)^\alpha`, since termwise
  positive powers preserve log-convexity unconditionally (`isLogConvexSeq_rpow_termwise`).
-/

public section

namespace Papers.arxiv_1010_5337

/-! ### Low-Degree Formal Power Series Coefficient Helpers -/

private lemma coeff_mul_zero (f g : PowerSeries ℝ) :
    PowerSeries.coeff 0 (f * g) = PowerSeries.coeff 0 f * PowerSeries.coeff 0 g := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ PowerSeries.coeff i f * PowerSeries.coeff j g)]
  simp

private lemma coeff_mul_one (f g : PowerSeries ℝ) :
    PowerSeries.coeff 1 (f * g) =
      PowerSeries.coeff 0 f * PowerSeries.coeff 1 g +
        PowerSeries.coeff 1 f * PowerSeries.coeff 0 g := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ PowerSeries.coeff i f * PowerSeries.coeff j g)]
  simp [Finset.sum_range_succ]

private lemma coeff_mul_two (f g : PowerSeries ℝ) :
    PowerSeries.coeff 2 (f * g) =
      PowerSeries.coeff 0 f * PowerSeries.coeff 2 g +
        PowerSeries.coeff 1 f * PowerSeries.coeff 1 g +
        PowerSeries.coeff 2 f * PowerSeries.coeff 0 g := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ PowerSeries.coeff i f * PowerSeries.coeff j g)]
  simp [Finset.sum_range_succ]

private lemma coeff_mul_three (f g : PowerSeries ℝ) :
    PowerSeries.coeff 3 (f * g) =
      PowerSeries.coeff 0 f * PowerSeries.coeff 3 g +
        PowerSeries.coeff 1 f * PowerSeries.coeff 2 g +
        PowerSeries.coeff 2 f * PowerSeries.coeff 1 g +
        PowerSeries.coeff 3 f * PowerSeries.coeff 0 g := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ PowerSeries.coeff i f * PowerSeries.coeff j g)]
  simp [Finset.sum_range_succ]

private lemma coeff_mul_four (f g : PowerSeries ℝ) :
    PowerSeries.coeff 4 (f * g) =
      PowerSeries.coeff 0 f * PowerSeries.coeff 4 g +
        PowerSeries.coeff 1 f * PowerSeries.coeff 3 g +
        PowerSeries.coeff 2 f * PowerSeries.coeff 2 g +
        PowerSeries.coeff 3 f * PowerSeries.coeff 1 g +
        PowerSeries.coeff 4 f * PowerSeries.coeff 0 g := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ PowerSeries.coeff i f * PowerSeries.coeff j g)]
  simp [Finset.sum_range_succ]

private lemma coeff_inv_three_of_constantCoeff_eq_one {g : PowerSeries ℝ}
    (hg : PowerSeries.constantCoeff g = 1) :
    PowerSeries.coeff 3 g⁻¹ =
      -(PowerSeries.coeff 1 g) ^ 3 +
        2 * PowerSeries.coeff 1 g * PowerSeries.coeff 2 g -
        PowerSeries.coeff 3 g := by
  have hg0 : PowerSeries.constantCoeff g ≠ 0 := by rw [hg]; exact one_ne_zero
  rw [coeff_inv_recurrence g hg0 (by omega)]
  have hIcc : Finset.Icc 1 3 = {1, 2, 3} := by decide
  rw [hIcc]
  simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
    Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3} : Finset ℕ)),
    Finset.sum_singleton, Nat.reduceSub,
    coeff_inv_zero_eq, coeff_inv_one g hg0, coeff_inv_two g hg0, hg]
  ring

private lemma ring_choose_two (α : ℝ) : Ring.choose α 2 = α * (α - 1) / 2 := by
  have h := Ring.choose_smul_choose α (by decide : 1 ≤ 2)
  have hchoose : Nat.choose 2 1 = 2 := by decide
  rw [hchoose, Ring.choose_one_right, Ring.choose_one_right, nsmul_eq_mul] at h
  norm_num at h
  linarith

private lemma ring_choose_three (α : ℝ) :
    Ring.choose α 3 = α * (α - 1) * (α - 2) / 6 := by
  have h := Ring.choose_smul_choose α (by decide : 2 ≤ 3)
  have hchoose : Nat.choose 3 2 = 3 := by decide
  rw [hchoose, ring_choose_two, Ring.choose_one_right, nsmul_eq_mul] at h
  norm_num at h
  linarith

private lemma coeff_sub_one_zero {f : PowerSeries ℝ} (hf : PowerSeries.constantCoeff f = 1) :
    PowerSeries.coeff 0 (f - 1) = 0 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_sub, map_one, hf, sub_self]

private lemma coeff_sub_one_of_pos (f : PowerSeries ℝ) {n : ℕ} (hn : 1 ≤ n) :
    PowerSeries.coeff n (f - 1) = PowerSeries.coeff n f := by
  rw [map_sub, PowerSeries.coeff_one, ite_eq_right (fun h0 ↦ by omega), sub_zero]

private lemma coeff_rpowSeries_one {f : PowerSeries ℝ} (hf : PowerSeries.constantCoeff f = 1)
    (α : ℝ) :
    PowerSeries.coeff 1 (rpowSeries f α) = α * PowerSeries.coeff 1 f := by
  rw [coeff_rpowSeries_eq_sum hf α 1]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Ring.choose_zero_right, Ring.choose_one_right, pow_zero, pow_one,
    PowerSeries.coeff_one, coeff_sub_one_of_pos f (by omega : 1 ≤ 1)]
  norm_num

private lemma coeff_rpowSeries_two {f : PowerSeries ℝ} (hf : PowerSeries.constantCoeff f = 1)
    (α : ℝ) :
    PowerSeries.coeff 2 (rpowSeries f α) =
      α * PowerSeries.coeff 2 f + α * (α - 1) / 2 * (PowerSeries.coeff 1 f) ^ 2 := by
  rw [coeff_rpowSeries_eq_sum hf α 2]
  have hsq : PowerSeries.coeff 2 ((f - 1) ^ 2) = (PowerSeries.coeff 1 f) ^ 2 := by
    rw [sq, coeff_mul_two, coeff_sub_one_zero hf, coeff_sub_one_of_pos f (by omega : 1 ≤ 1)]
    ring
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Ring.choose_zero_right, Ring.choose_one_right, ring_choose_two, pow_zero, pow_one,
    PowerSeries.coeff_one, OfNat.ofNat_ne_zero, ite_false, mul_zero,
    coeff_sub_one_of_pos f (by omega : 1 ≤ 2), hsq]

private lemma coeff_rpowSeries_three {f : PowerSeries ℝ} (hf : PowerSeries.constantCoeff f = 1)
    (α : ℝ) :
    PowerSeries.coeff 3 (rpowSeries f α) =
      α * PowerSeries.coeff 3 f +
        α * (α - 1) * PowerSeries.coeff 1 f * PowerSeries.coeff 2 f +
        α * (α - 1) * (α - 2) / 6 * (PowerSeries.coeff 1 f) ^ 3 := by
  rw [coeff_rpowSeries_eq_sum hf α 3]
  have h0 : PowerSeries.coeff 0 (f - 1) = 0 := coeff_sub_one_zero hf
  have h1 : PowerSeries.coeff 1 (f - 1) = PowerSeries.coeff 1 f :=
    coeff_sub_one_of_pos f (by omega)
  have h2 : PowerSeries.coeff 2 (f - 1) = PowerSeries.coeff 2 f :=
    coeff_sub_one_of_pos f (by omega)
  have h3 : PowerSeries.coeff 3 (f - 1) = PowerSeries.coeff 3 f :=
    coeff_sub_one_of_pos f (by omega)
  have hsq0 : PowerSeries.coeff 0 ((f - 1) ^ 2) = 0 := by
    rw [sq, coeff_mul_zero, h0, mul_zero]
  have hsq1 : PowerSeries.coeff 1 ((f - 1) ^ 2) = 0 := by
    rw [sq, coeff_mul_one, h0]
    ring
  have hsq2 : PowerSeries.coeff 2 ((f - 1) ^ 2) = (PowerSeries.coeff 1 f) ^ 2 := by
    rw [sq, coeff_mul_two, h0, h1]
    ring
  have hsq3 : PowerSeries.coeff 3 ((f - 1) ^ 2) =
      2 * PowerSeries.coeff 1 f * PowerSeries.coeff 2 f := by
    rw [sq, coeff_mul_three, h0, h1, h2]
    ring
  have hcube3 : PowerSeries.coeff 3 ((f - 1) ^ 3) = (PowerSeries.coeff 1 f) ^ 3 := by
    rw [pow_succ, coeff_mul_three, hsq0, hsq1, hsq2, h0, h1]
    ring
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Ring.choose_zero_right, Ring.choose_one_right, ring_choose_two, ring_choose_three,
    pow_zero, pow_one, PowerSeries.coeff_one, OfNat.ofNat_ne_zero, ite_false, mul_zero,
    h3, hsq3, hcube3]
  ring

/-! ### Benchmark Sequences and Formal Power Series (`f₁`–`f₅`) -/

/-- The strictly increasing log-convex benchmark sequence $a_n = (2^n + 1)/2$. -/
noncomputable def seqF1 (n : ℕ) : ℝ :=
  ((2 : ℝ) ^ n + 1) / 2

/-- Definitional equation for `seqF1`. -/
lemma seqF1_def : seqF1 = fun n : ℕ ↦ ((2 : ℝ) ^ n + 1) / 2 := by
  rfl

@[simp]
lemma seqF1_apply (n : ℕ) : seqF1 n = ((2 : ℝ) ^ n + 1) / 2 := by
  rfl

/-- The formal power series $f_1(x) = \sum_{n \ge 0} \frac{2^n + 1}{2} x^n$. -/
noncomputable def seriesF1 : PowerSeries ℝ :=
  PowerSeries.mk seqF1

/-- Definitional equation for `seriesF1`. -/
lemma seriesF1_def : seriesF1 = PowerSeries.mk seqF1 := by
  rfl

@[simp]
lemma coeff_seriesF1 (n : ℕ) : PowerSeries.coeff n seriesF1 = ((2 : ℝ) ^ n + 1) / 2 := by
  rw [seriesF1_def, PowerSeries.coeff_mk, seqF1_apply]

@[simp]
lemma constantCoeff_seriesF1 : PowerSeries.constantCoeff seriesF1 = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_seriesF1]
  norm_num

/-- The strictly decreasing harmonic-type benchmark sequence $a_n = 1 / (n + 1)$. -/
noncomputable def seqF2 (n : ℕ) : ℝ :=
  1 / ((n : ℝ) + 1)

/-- Definitional equation for `seqF2`. -/
lemma seqF2_def : seqF2 = fun n : ℕ ↦ 1 / ((n : ℝ) + 1) := by
  rfl

@[simp]
lemma seqF2_apply (n : ℕ) : seqF2 n = 1 / ((n : ℝ) + 1) := by
  rfl

/-- The formal power series $f_2(x) = \sum_{n \ge 0} \frac{1}{n + 1} x^n$. -/
noncomputable def seriesF2 : PowerSeries ℝ :=
  PowerSeries.mk seqF2

/-- Definitional equation for `seriesF2`. -/
lemma seriesF2_def : seriesF2 = PowerSeries.mk seqF2 := by
  rfl

@[simp]
lemma coeff_seriesF2 (n : ℕ) : PowerSeries.coeff n seriesF2 = 1 / ((n : ℝ) + 1) := by
  rw [seriesF2_def, PowerSeries.coeff_mk, seqF2_apply]

@[simp]
lemma constantCoeff_seriesF2 : PowerSeries.constantCoeff seriesF2 = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_seriesF2]
  norm_num

/-- The hypergeometric formal power series $f_3(x) = {}_2F_1(1/2, 1/2; 1; x)$. -/
noncomputable def seriesF3 : PowerSeries ℝ :=
  hypergeomSeries (1 / 2) (1 / 2) 1

/-- Definitional equation for `seriesF3`. -/
lemma seriesF3_def : seriesF3 = hypergeomSeries (1 / 2) (1 / 2) 1 := by
  rfl

@[simp]
lemma coeff_seriesF3 (n : ℕ) :
    PowerSeries.coeff n seriesF3 = ordinaryHypergeometricCoefficient (1 / 2) (1 / 2) 1 n := by
  rw [seriesF3_def, coeff_hypergeomSeries]

@[simp]
lemma constantCoeff_seriesF3 : PowerSeries.constantCoeff seriesF3 = 1 := by
  rw [seriesF3_def, constantCoeff_hypergeomSeries]

/-- The non-monotone valley log-convex sequence with initial values $1, 77/80, 19/20$ and tail
$(2^{n-2} + 1)/2$ for $n \ge 3$. -/
noncomputable def seqF4 (n : ℕ) : ℝ :=
  match n with
  | 0 => 1
  | 1 => 77 / 80
  | 2 => 19 / 20
  | k + 3 => ((2 : ℝ) ^ (k + 1) + 1) / 2

/-- Definitional equation for `seqF4`. -/
lemma seqF4_def :
    seqF4 = fun n : ℕ ↦ match n with
      | 0 => 1
      | 1 => 77 / 80
      | 2 => 19 / 20
      | k + 3 => ((2 : ℝ) ^ (k + 1) + 1) / 2 := by
  rfl

@[simp]
lemma seqF4_zero : seqF4 0 = 1 := by
  rfl

@[simp]
lemma seqF4_one : seqF4 1 = 77 / 80 := by
  rfl

@[simp]
lemma seqF4_two : seqF4 2 = 19 / 20 := by
  rfl

@[simp]
lemma seqF4_add_three (k : ℕ) : seqF4 (k + 3) = ((2 : ℝ) ^ (k + 1) + 1) / 2 := by
  rfl

/-- The formal power series $f_4(x) = \sum_{n \ge 0} \mathrm{seqF4}(n)\, x^n$. -/
noncomputable def seriesF4 : PowerSeries ℝ :=
  PowerSeries.mk seqF4

/-- Definitional equation for `seriesF4`. -/
lemma seriesF4_def : seriesF4 = PowerSeries.mk seqF4 := by
  rfl

@[simp]
lemma coeff_seriesF4 (n : ℕ) : PowerSeries.coeff n seriesF4 = seqF4 n := by
  rw [seriesF4_def, PowerSeries.coeff_mk]

@[simp]
lemma constantCoeff_seriesF4 : PowerSeries.constantCoeff seriesF4 = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_seriesF4, seqF4_zero]

/-- The tail log-convex sequence $a_0 = 1$, $a_n = 1/n$ ($n \ge 1$). -/
noncomputable def seqF5 (n : ℕ) : ℝ :=
  if n = 0 then 1 else 1 / (n : ℝ)

/-- Definitional equation for `seqF5`. -/
lemma seqF5_def : seqF5 = fun n : ℕ ↦ if n = 0 then 1 else 1 / (n : ℝ) := by
  rfl

@[simp]
lemma seqF5_zero : seqF5 0 = 1 := by
  simp [seqF5]

@[simp]
lemma seqF5_succ (n : ℕ) : seqF5 (n + 1) = 1 / ((n : ℝ) + 1) := by
  simp [seqF5]

/-- The formal power series $f_5(x) = 1 + \sum_{n \ge 1} \frac{1}{n} x^n$. -/
noncomputable def seriesF5 : PowerSeries ℝ :=
  PowerSeries.mk seqF5

/-- Definitional equation for `seriesF5`. -/
lemma seriesF5_def : seriesF5 = PowerSeries.mk seqF5 := by
  rfl

@[simp]
lemma coeff_seriesF5 (n : ℕ) : PowerSeries.coeff n seriesF5 = seqF5 n := by
  rw [seriesF5_def, PowerSeries.coeff_mk]

@[simp]
lemma constantCoeff_seriesF5 : PowerSeries.constantCoeff seriesF5 = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_seriesF5, seqF5_zero]

/-! ### Monotonicity Types and Kaluza Sign Property for `f₁`–`f₄` -/

section

open PaperLib

/-- The sequence `seqF1` is positive, log-convex, and strictly increasing, its power series
`seriesF1` has the Kaluza sign property, and its first four coefficients are `1, 3/2, 5/2, 9/2`. -/
theorem example_f1_logConvex_strictMono :
    (∀ n : ℕ, 0 < seqF1 n) ∧
      Combinatorics.IsLogConvexSeq seqF1 ∧
      StrictMono seqF1 ∧
      HasKaluzaSignProperty seriesF1 ∧
      seqF1 0 = 1 ∧ seqF1 1 = 3 / 2 ∧ seqF1 2 = 5 / 2 ∧ seqF1 3 = 9 / 2 := by
  have hpos : ∀ n : ℕ, 0 < seqF1 n := fun n ↦ by
    rw [seqF1_apply]
    positivity
  have hlog : Combinatorics.IsLogConvexSeq seqF1 := by
    rw [Combinatorics.isLogConvexSeq_iff_succ]
    intro k
    simp only [seqF1_apply, pow_succ]
    have h2 : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    nlinarith
  have hmono : StrictMono seqF1 := by
    refine strictMono_nat_of_lt_succ fun n ↦ ?_
    simp only [seqF1_apply, pow_succ]
    have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    linarith
  have hkal : HasKaluzaSignProperty seriesF1 := by
    rw [seriesF1_def]
    exact (kaluza_sign_criterion hpos hlog).2.2.2
  refine ⟨hpos, hlog, hmono, hkal, ?_, ?_, ?_, ?_⟩ <;> norm_num [seqF1_apply]

end

/-- Identification of `seriesF2` with the Gaussian hypergeometric series
${}_2F_1(1, 1; 2; x)$. -/
theorem seriesF2_eq_hypergeomSeries : seriesF2 = hypergeomSeries 1 1 2 := by
  ext n
  rw [coeff_seriesF2, coeff_hypergeomSeries]
  induction n with
  | zero =>
    rw [← coeff_hypergeomSeries, coeff_hypergeomSeries_zero]
    norm_num
  | succ k ih =>
    rw [ordinaryHypergeometricCoefficient_succ, ← ih]
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
    push_cast
    field_simp [hk1, hk2]
    ring

/-- Analytic identity $\sum_{n \ge 0} \frac{x^n}{n + 1} = -\frac{\log(1 - x)}{x}$ for
$0 < |x| < 1$. -/
theorem tsum_seriesF2_eq_neg_log_div {x : ℝ} (hx0 : x ≠ 0) (hx : |x| < 1) :
    ∑' n : ℕ, seqF2 n * x ^ n = -Real.log (1 - x) / x := by
  have hsum : HasSum (fun n : ℕ ↦ x ^ (n + 1) / ((n : ℝ) + 1)) (-Real.log (1 - x)) :=
    Real.hasSum_pow_div_log_of_abs_lt_one hx
  have hdiv : HasSum (fun n : ℕ ↦ (x ^ (n + 1) / ((n : ℝ) + 1)) / x) (-Real.log (1 - x) / x) :=
    hsum.div_const x
  have hcongr : (fun n : ℕ ↦ (x ^ (n + 1) / ((n : ℝ) + 1)) / x) =
      (fun n : ℕ ↦ seqF2 n * x ^ n) := by
    funext n
    rw [seqF2_apply, pow_succ]
    field_simp [hx0]
  rw [hcongr] at hdiv
  exact hdiv.tsum_eq

open PaperLib

/-- The series `seriesF2` coincides with ${}_2F_1(1, 1; 2; x)$, its coefficients `seqF2` are
positive, log-convex, and strictly decreasing, and `seriesF2` has the Kaluza sign property. -/
theorem example_f2_logConvex_strictAnti :
    seriesF2 = hypergeomSeries 1 1 2 ∧
      (∀ n : ℕ, 0 < seqF2 n) ∧
      Combinatorics.IsLogConvexSeq seqF2 ∧
      StrictAnti seqF2 ∧
      HasKaluzaSignProperty seriesF2 := by
  have hpos : ∀ n : ℕ, 0 < seqF2 n := fun n ↦ by
    rw [seqF2_apply]
    positivity
  have hlog : Combinatorics.IsLogConvexSeq seqF2 := by
    rw [Combinatorics.isLogConvexSeq_iff_succ]
    intro k
    simp only [seqF2_apply]
    push_cast
    have h1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have h2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have h3 : (0 : ℝ) < (k : ℝ) + 3 := by positivity
    have hsq : (1 / ((k : ℝ) + 1 + 1)) ^ 2 = 1 / ((k : ℝ) + 2) ^ 2 := by
      have h2' : (k : ℝ) + 1 + 1 = (k : ℝ) + 2 := by ring
      rw [h2', one_div_pow]
    have hmul : (1 / ((k : ℝ) + 1)) * (1 / ((k : ℝ) + 2 + 1)) =
        1 / (((k : ℝ) + 1) * ((k : ℝ) + 3)) := by
      have h3' : (k : ℝ) + 2 + 1 = (k : ℝ) + 3 := by ring
      rw [h3', one_div_mul_one_div]
    rw [hsq, hmul, one_div_le_one_div (by positivity) (by positivity)]
    nlinarith
  have hanti : StrictAnti seqF2 := by
    refine strictAnti_nat_of_succ_lt fun n ↦ ?_
    simp only [seqF2_apply]
    push_cast
    exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
  have hkal : HasKaluzaSignProperty seriesF2 := by
    rw [seriesF2_def]
    exact (kaluza_sign_criterion hpos hlog).2.2.2
  exact ⟨seriesF2_eq_hypergeomSeries, hpos, hlog, hanti, hkal⟩

/-- The hypergeometric coefficients of `seriesF3` (${}_2F_1(1/2, 1/2; 1; x)$) are positive,
log-convex, and strictly decreasing, `seriesF3` has the Kaluza sign property, and its first four
coefficients are `1, 1/4, 9/64, 25/256`. -/
theorem example_f3_logConvex_strictAnti :
    (∀ n : ℕ, 0 < ordinaryHypergeometricCoefficient (1 / 2 : ℝ) (1 / 2) 1 n) ∧
      Combinatorics.IsLogConvexSeq (ordinaryHypergeometricCoefficient (1 / 2 : ℝ) (1 / 2) 1) ∧
      StrictAnti (ordinaryHypergeometricCoefficient (1 / 2 : ℝ) (1 / 2) 1) ∧
      HasKaluzaSignProperty seriesF3 ∧
      PowerSeries.coeff 0 seriesF3 = 1 ∧
      PowerSeries.coeff 1 seriesF3 = 1 / 4 ∧
      PowerSeries.coeff 2 seriesF3 = 9 / 64 ∧
      PowerSeries.coeff 3 seriesF3 = 25 / 256 := by
  let α : ℕ → ℝ := ordinaryHypergeometricCoefficient (1 / 2) (1 / 2) 1
  have hpos : ∀ n : ℕ, 0 < α n :=
    ordinaryHypergeometricCoefficient_pos (by norm_num) (by norm_num) (by norm_num)
  have hstep : ∀ n : ℕ,
      α (n + 1) = α n * (((n : ℝ) + 1 / 2) ^ 2 / ((n : ℝ) + 1) ^ 2) := fun n ↦ by
    dsimp only [α]
    rw [ordinaryHypergeometricCoefficient_succ]
    ring
  have hlog : Combinatorics.IsLogConvexSeq α := by
    rw [Combinatorics.isLogConvexSeq_iff_succ]
    intro k
    have hk1 := hstep k
    have hk2 := hstep (k + 1)
    push_cast at hk2
    have hrat :
        ((k : ℝ) + 1 / 2) ^ 2 / ((k : ℝ) + 1) ^ 2 ≤
          ((k : ℝ) + 1 + 1 / 2) ^ 2 / ((k : ℝ) + 1 + 1) ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      nlinarith
    have hmul := mul_le_mul_of_nonneg_left hrat (mul_pos (hpos k) (hpos (k + 1))).le
    have hlhs : α (k + 1) ^ 2 = α k * α (k + 1) * (((k : ℝ) + 1 / 2) ^ 2 / ((k : ℝ) + 1) ^ 2) := by
      rw [sq, hk1]
      ring
    have hrhs : α k * α (k + 2) =
        α k * α (k + 1) * (((k : ℝ) + 1 + 1 / 2) ^ 2 / ((k : ℝ) + 1 + 1) ^ 2) := by
      rw [hk2]
      ring
    linarith
  have hanti : StrictAnti α := by
    refine strictAnti_nat_of_succ_lt fun n ↦ ?_
    rw [hstep n]
    have hlt1 : ((n : ℝ) + 1 / 2) ^ 2 / ((n : ℝ) + 1) ^ 2 < 1 := by
      rw [div_lt_one (by positivity)]
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      nlinarith
    nlinarith [hpos n]
  have hkal : HasKaluzaSignProperty seriesF3 := by
    rw [seriesF3_def, hypergeomSeries_def]
    exact (kaluza_sign_criterion hpos hlog).2.2.2
  have hc0 : PowerSeries.coeff 0 seriesF3 = 1 := by
    rw [seriesF3_def, coeff_hypergeomSeries_zero]
  have hc1 : PowerSeries.coeff 1 seriesF3 = 1 / 4 := by
    rw [seriesF3_def, coeff_hypergeomSeries_one]
    norm_num
  have hc2 : PowerSeries.coeff 2 seriesF3 = 9 / 64 := by
    rw [seriesF3_def, coeff_hypergeomSeries_two]
    norm_num
  have hc3 : PowerSeries.coeff 3 seriesF3 = 25 / 256 := by
    have h2 : α 2 = 9 / 64 := by simpa [α] using hc2
    have h3 : α 3 = α 2 * (((2 : ℝ) + 1 / 2) ^ 2 / ((2 : ℝ) + 1) ^ 2) := by
      simpa using hstep 2
    rw [coeff_seriesF3]
    change α 3 = 25 / 256
    rw [h3, h2]
    norm_num
  exact ⟨hpos, hlog, hanti, hkal, hc0, hc1, hc2, hc3⟩

/-- The sequence `seqF4` is positive, log-convex, strictly decreasing on `{0, 1, 2}`, strictly
increasing on `[2, ∞)`, and `seriesF4` has the Kaluza sign property. -/
theorem example_f4_logConvex_valley :
    (∀ n : ℕ, 0 < seqF4 n) ∧
      Combinatorics.IsLogConvexSeq seqF4 ∧
      StrictAntiOn seqF4 (Set.Iic 2) ∧
      StrictMonoOn seqF4 (Set.Ici 2) ∧
      HasKaluzaSignProperty seriesF4 := by
  have hpos : ∀ n : ℕ, 0 < seqF4 n := fun n ↦ by
    match n with
    | 0 => norm_num [seqF4_zero]
    | 1 => norm_num [seqF4_one]
    | 2 => norm_num [seqF4_two]
    | k + 3 =>
      rw [seqF4_add_three]
      positivity
  have hlog : Combinatorics.IsLogConvexSeq seqF4 := by
    rw [Combinatorics.isLogConvexSeq_iff_succ]
    intro k
    match k with
    | 0 => norm_num [seqF4_zero, seqF4_one, seqF4_two]
    | 1 => norm_num [seqF4_one, seqF4_two, seqF4_add_three]
    | 2 => norm_num [seqF4_two, seqF4_add_three]
    | m + 3 =>
      have h1 := Combinatorics.isLogConvexSeq_iff_succ.mp example_f1_logConvex_strictMono.2.1
        (m + 1)
      simpa only [seqF4_add_three, seqF1_apply] using h1
  have hanti : StrictAntiOn seqF4 (Set.Iic 2) := by
    intro m hm n hn hmn
    simp only [Set.mem_Iic] at hm hn
    match m, n with
    | 0, 1 => norm_num [seqF4_zero, seqF4_one]
    | 0, 2 => norm_num [seqF4_zero, seqF4_two]
    | 1, 2 => norm_num [seqF4_one, seqF4_two]
    | 0, 0 | 1, 0 | 1, 1 | 2, 0 | 2, 1 | 2, 2 | _ + 3, _ | _, _ + 3 => omega
  have hmono_shift : StrictMono (fun k : ℕ ↦ seqF4 (k + 2)) := by
    refine strictMono_nat_of_lt_succ fun k ↦ ?_
    match k with
    | 0 => norm_num [seqF4_two, seqF4_add_three]
    | j + 1 =>
      have h1 := example_f1_logConvex_strictMono.2.2.1 (Nat.lt_succ_self (j + 1))
      simpa only [seqF4_add_three, seqF1_apply] using h1
  have hmono : StrictMonoOn seqF4 (Set.Ici 2) := by
    intro m hm n hn hmn
    simp only [Set.mem_Ici] at hm hn
    have hlt : m - 2 < n - 2 := by omega
    have hstep := hmono_shift hlt
    dsimp only at hstep
    rwa [Nat.sub_add_cancel hm, Nat.sub_add_cancel hn] at hstep
  have hkal : HasKaluzaSignProperty seriesF4 := by
    rw [seriesF4_def]
    exact (kaluza_sign_criterion hpos hlog).2.2.2
  exact ⟨hpos, hlog, hanti, hmono, hkal⟩

/-! ### Differentiation vs. Termwise Integration -/

/-- Termwise integration $a_n \mapsto a_n / (n + 1)$ preserves positivity, log-convexity, and the
Kaluza sign property. -/
theorem hasKaluzaSignProperty_termwise_integral {a : ℕ → ℝ} (hpos : ∀ n : ℕ, 0 < a n)
    (hlog : Combinatorics.IsLogConvexSeq a) :
    (∀ n : ℕ, 0 < a n / ((n : ℝ) + 1)) ∧
      Combinatorics.IsLogConvexSeq (fun n : ℕ ↦ a n / ((n : ℝ) + 1)) ∧
      HasKaluzaSignProperty (PowerSeries.mk (fun n : ℕ ↦ a n / ((n : ℝ) + 1))) := by
  have hpos' : ∀ n : ℕ, 0 < a n / ((n : ℝ) + 1) := fun n ↦ div_pos (hpos n) (by positivity)
  have hlog' : Combinatorics.IsLogConvexSeq (fun n : ℕ ↦ a n / ((n : ℝ) + 1)) := by
    rw [Combinatorics.isLogConvexSeq_iff_succ]
    intro k
    have ha := Combinatorics.isLogConvexSeq_iff_succ.mp hlog k
    have hseq := Combinatorics.isLogConvexSeq_iff_succ.mp example_f2_logConvex_strictAnti.2.2.1 k
    simp only [seqF2_apply] at hseq
    have hmul := mul_le_mul ha hseq (by positivity) (mul_pos (hpos k) (hpos (k + 2))).le
    have hlhs : (a (k + 1) / (((k + 1 : ℕ) : ℝ) + 1)) ^ 2 =
        a (k + 1) ^ 2 * (1 / (((k + 1 : ℕ) : ℝ) + 1)) ^ 2 := by
      ring
    have hrhs : (a k / ((k : ℝ) + 1)) * (a (k + 2) / (((k + 2 : ℕ) : ℝ) + 1)) =
        (a k * a (k + 2)) * ((1 / ((k : ℝ) + 1)) * (1 / (((k + 2 : ℕ) : ℝ) + 1))) := by
      ring
    linarith
  exact ⟨hpos', hlog', (kaluza_sign_criterion hpos' hlog').2.2.2⟩

/-- Differentiation of `seriesF2` destroys both log-convexity and the Kaluza sign property:
the reciprocal of `f₂'` starts `2 - (8/3)x + (5/9)x² + ...`. -/
theorem example_f2_deriv_not_kaluza :
    PowerSeries.coeff 0 (PowerSeries.derivative seriesF2)⁻¹ = 2 ∧
      PowerSeries.coeff 1 (PowerSeries.derivative seriesF2)⁻¹ = -8 / 3 ∧
      PowerSeries.coeff 2 (PowerSeries.derivative seriesF2)⁻¹ = 5 / 9 ∧
      ¬ HasKaluzaSignProperty (PowerSeries.derivative seriesF2) ∧
      ¬ Combinatorics.IsLogConvexSeq
        (fun n ↦ PowerSeries.coeff n (PowerSeries.derivative seriesF2)) := by
  have hd0 : PowerSeries.coeff 0 (PowerSeries.derivative seriesF2) = 1 / 2 := by
    rw [PowerSeries.coeff_derivative, coeff_seriesF2]
    norm_num
  have hd1 : PowerSeries.coeff 1 (PowerSeries.derivative seriesF2) = 2 / 3 := by
    rw [PowerSeries.coeff_derivative, coeff_seriesF2]
    norm_num
  have hd2 : PowerSeries.coeff 2 (PowerSeries.derivative seriesF2) = 3 / 4 := by
    rw [PowerSeries.coeff_derivative, coeff_seriesF2]
    norm_num
  have hconst : PowerSeries.constantCoeff (PowerSeries.derivative seriesF2) = 1 / 2 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hd0]
  have hconst_ne : PowerSeries.constantCoeff (PowerSeries.derivative seriesF2) ≠ 0 := by
    rw [hconst]
    norm_num
  have hq0 : PowerSeries.coeff 0 (PowerSeries.derivative seriesF2)⁻¹ = 2 := by
    rw [coeff_inv_zero_eq, hconst]
    norm_num
  have hq1 : PowerSeries.coeff 1 (PowerSeries.derivative seriesF2)⁻¹ = -8 / 3 := by
    rw [coeff_inv_one _ hconst_ne, hconst, hd1]
    norm_num
  have hq2 : PowerSeries.coeff 2 (PowerSeries.derivative seriesF2)⁻¹ = 5 / 9 := by
    rw [coeff_inv_two _ hconst_ne, hconst, hd1, hd2]
    norm_num
  have hnot_kal : ¬ HasKaluzaSignProperty (PowerSeries.derivative seriesF2) :=
    not_hasKaluzaSignProperty_of_pos (by omega : 1 ≤ 2) (by rw [hq2]; norm_num)
  have hnot_log :
      ¬ Combinatorics.IsLogConvexSeq
        (fun n ↦ PowerSeries.coeff n (PowerSeries.derivative seriesF2)) := by
    intro hlog
    have h0 := Combinatorics.isLogConvexSeq_iff_succ.mp hlog 0
    simp only [Nat.zero_add, hd0, hd1, hd2] at h0
    norm_num at h0
  exact ⟨hq0, hq1, hq2, hnot_kal, hnot_log⟩

/-- Termwise integration of `seriesF2`, namely $\sum_{n \ge 0} \frac{x^n}{(n + 1)^2}$, has
positive log-convex coefficients and satisfies the Kaluza sign property. -/
theorem example_f2_integral_kaluza :
    (∀ n : ℕ, 0 < (1 : ℝ) / ((n : ℝ) + 1) ^ 2) ∧
      Combinatorics.IsLogConvexSeq (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1) ^ 2) ∧
      HasKaluzaSignProperty (PowerSeries.mk (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1) ^ 2)) := by
  have heq : ∀ n : ℕ, seqF2 n / ((n : ℝ) + 1) = (1 : ℝ) / ((n : ℝ) + 1) ^ 2 := fun n ↦ by
    rw [seqF2_apply, div_div, sq]
  have h := hasKaluzaSignProperty_termwise_integral
    example_f2_logConvex_strictAnti.2.1 example_f2_logConvex_strictAnti.2.2.1
  simpa only [heq] using h

/-! ### Products, Quotients, and Powers `α > 1` -/

/-- The product `seriesF1 * seriesF2` fails the Kaluza sign property: its reciprocal starts
`1 - 2x + (5/12)x² - (1/6)x³ + ...`. -/
theorem example_f1_mul_f2_not_kaluza :
    PowerSeries.coeff 0 (seriesF1 * seriesF2)⁻¹ = 1 ∧
      PowerSeries.coeff 1 (seriesF1 * seriesF2)⁻¹ = -2 ∧
      PowerSeries.coeff 2 (seriesF1 * seriesF2)⁻¹ = 5 / 12 ∧
      PowerSeries.coeff 3 (seriesF1 * seriesF2)⁻¹ = -1 / 6 ∧
      ¬ HasKaluzaSignProperty (seriesF1 * seriesF2) := by
  have hconst : PowerSeries.constantCoeff (seriesF1 * seriesF2) = 1 := by
    rw [map_mul, constantCoeff_seriesF1, constantCoeff_seriesF2, mul_one]
  have hconst_ne : PowerSeries.constantCoeff (seriesF1 * seriesF2) ≠ 0 := by
    rw [hconst]
    exact one_ne_zero
  have hc1 : PowerSeries.coeff 1 (seriesF1 * seriesF2) = 2 := by
    rw [coeff_mul_one, coeff_seriesF1, coeff_seriesF1, coeff_seriesF2, coeff_seriesF2]
    norm_num
  have hc2 : PowerSeries.coeff 2 (seriesF1 * seriesF2) = 43 / 12 := by
    rw [coeff_mul_two]
    simp only [coeff_seriesF1, coeff_seriesF2]
    norm_num
  have hc3 : PowerSeries.coeff 3 (seriesF1 * seriesF2) = 13 / 2 := by
    rw [coeff_mul_three]
    simp only [coeff_seriesF1, coeff_seriesF2]
    norm_num
  have hq0 : PowerSeries.coeff 0 (seriesF1 * seriesF2)⁻¹ = 1 := by
    rw [coeff_inv_zero_eq, hconst, inv_one]
  have hq1 : PowerSeries.coeff 1 (seriesF1 * seriesF2)⁻¹ = -2 := by
    rw [coeff_inv_one _ hconst_ne, hconst, hc1]
    norm_num
  have hq2 : PowerSeries.coeff 2 (seriesF1 * seriesF2)⁻¹ = 5 / 12 := by
    rw [coeff_inv_two _ hconst_ne, hconst, hc1, hc2]
    norm_num
  have hq3 : PowerSeries.coeff 3 (seriesF1 * seriesF2)⁻¹ = -1 / 6 := by
    rw [coeff_inv_three_of_constantCoeff_eq_one hconst, hc1, hc2, hc3]
    norm_num
  have hnot : ¬ HasKaluzaSignProperty (seriesF1 * seriesF2) :=
    not_hasKaluzaSignProperty_of_pos (by omega : 1 ≤ 2) (by rw [hq2]; norm_num)
  exact ⟨hq0, hq1, hq2, hq3, hnot⟩

/-- The quotient `seriesF2 * seriesF1⁻¹` fails the Kaluza sign property: its reciprocal starts
`1 + x + (5/3)x² + (37/12)x³ + ...`. -/
theorem example_f2_div_f1_not_kaluza :
    PowerSeries.coeff 0 (seriesF2 * seriesF1⁻¹)⁻¹ = 1 ∧
      PowerSeries.coeff 1 (seriesF2 * seriesF1⁻¹)⁻¹ = 1 ∧
      PowerSeries.coeff 2 (seriesF2 * seriesF1⁻¹)⁻¹ = 5 / 3 ∧
      PowerSeries.coeff 3 (seriesF2 * seriesF1⁻¹)⁻¹ = 37 / 12 ∧
      ¬ HasKaluzaSignProperty (seriesF2 * seriesF1⁻¹) := by
  have hf1_ne : PowerSeries.constantCoeff seriesF1 ≠ 0 := by
    rw [constantCoeff_seriesF1]
    exact one_ne_zero
  have hf2_ne : PowerSeries.constantCoeff seriesF2 ≠ 0 := by
    rw [constantCoeff_seriesF2]
    exact one_ne_zero
  have hconst_q : PowerSeries.constantCoeff (seriesF2 * seriesF1⁻¹) ≠ 0 := by
    rw [map_mul, PowerSeries.constantCoeff_inv, constantCoeff_seriesF2, constantCoeff_seriesF1]
    norm_num
  have hinv : (seriesF2 * seriesF1⁻¹)⁻¹ = seriesF1 * seriesF2⁻¹ := by
    rw [PowerSeries.inv_eq_iff_mul_eq_one hconst_q]
    calc
      (seriesF1 * seriesF2⁻¹) * (seriesF2 * seriesF1⁻¹)
          = (seriesF1 * seriesF1⁻¹) * (seriesF2⁻¹ * seriesF2) := by ring
      _ = 1 * 1 := by
        rw [PowerSeries.mul_inv_cancel seriesF1 hf1_ne, PowerSeries.inv_mul_cancel seriesF2 hf2_ne]
      _ = 1 := mul_one 1
  have hr0 : PowerSeries.coeff 0 seriesF2⁻¹ = 1 := by
    rw [coeff_inv_zero_eq, constantCoeff_seriesF2, inv_one]
  have hr1 : PowerSeries.coeff 1 seriesF2⁻¹ = -1 / 2 := by
    rw [coeff_inv_one seriesF2 hf2_ne, constantCoeff_seriesF2, coeff_seriesF2]
    norm_num
  have hr2 : PowerSeries.coeff 2 seriesF2⁻¹ = -1 / 12 := by
    rw [coeff_inv_two seriesF2 hf2_ne, constantCoeff_seriesF2, coeff_seriesF2, coeff_seriesF2]
    norm_num
  have hr3 : PowerSeries.coeff 3 seriesF2⁻¹ = -1 / 24 := by
    rw [coeff_inv_three_of_constantCoeff_eq_one constantCoeff_seriesF2,
      coeff_seriesF2, coeff_seriesF2, coeff_seriesF2]
    norm_num
  have hq0 : PowerSeries.coeff 0 (seriesF2 * seriesF1⁻¹)⁻¹ = 1 := by
    rw [hinv, coeff_mul_zero, coeff_seriesF1, hr0]
    norm_num
  have hq1 : PowerSeries.coeff 1 (seriesF2 * seriesF1⁻¹)⁻¹ = 1 := by
    rw [hinv, coeff_mul_one, coeff_seriesF1, coeff_seriesF1, hr0, hr1]
    norm_num
  have hq2 : PowerSeries.coeff 2 (seriesF2 * seriesF1⁻¹)⁻¹ = 5 / 3 := by
    rw [hinv, coeff_mul_two, coeff_seriesF1, coeff_seriesF1, coeff_seriesF1, hr0, hr1, hr2]
    norm_num
  have hq3 : PowerSeries.coeff 3 (seriesF2 * seriesF1⁻¹)⁻¹ = 37 / 12 := by
    rw [hinv, coeff_mul_three, coeff_seriesF1, coeff_seriesF1, coeff_seriesF1, coeff_seriesF1,
      hr0, hr1, hr2, hr3]
    norm_num
  have hnot : ¬ HasKaluzaSignProperty (seriesF2 * seriesF1⁻¹) :=
    not_hasKaluzaSignProperty_of_pos (by omega : 1 ≤ 1) (by rw [hq1]; norm_num)
  exact ⟨hq0, hq1, hq2, hq3, hnot⟩

/-- The cube `seriesF1 ^ 3` fails the Kaluza sign property: its reciprocal starts
`1 - (9/2)x + 6x² - (9/4)x³ + ...`. -/
theorem example_f1_cube_not_kaluza :
    PowerSeries.coeff 0 (seriesF1 ^ 3)⁻¹ = 1 ∧
      PowerSeries.coeff 1 (seriesF1 ^ 3)⁻¹ = -9 / 2 ∧
      PowerSeries.coeff 2 (seriesF1 ^ 3)⁻¹ = 6 ∧
      PowerSeries.coeff 3 (seriesF1 ^ 3)⁻¹ = -9 / 4 ∧
      ¬ HasKaluzaSignProperty (seriesF1 ^ 3) := by
  have hf1_ne : PowerSeries.constantCoeff seriesF1 ≠ 0 := by
    rw [constantCoeff_seriesF1]
    exact one_ne_zero
  have hconst_c : PowerSeries.constantCoeff (seriesF1 ^ 3) ≠ 0 := by
    rw [map_pow, constantCoeff_seriesF1]
    norm_num
  have hinv : (seriesF1 ^ 3)⁻¹ = (seriesF1⁻¹) ^ 3 := by
    rw [PowerSeries.inv_eq_iff_mul_eq_one hconst_c, ← mul_pow,
      PowerSeries.inv_mul_cancel seriesF1 hf1_ne, one_pow]
  have hr0 : PowerSeries.coeff 0 seriesF1⁻¹ = 1 := by
    rw [coeff_inv_zero_eq, constantCoeff_seriesF1, inv_one]
  have hr1 : PowerSeries.coeff 1 seriesF1⁻¹ = -3 / 2 := by
    rw [coeff_inv_one seriesF1 hf1_ne, constantCoeff_seriesF1, coeff_seriesF1]
    norm_num
  have hr2 : PowerSeries.coeff 2 seriesF1⁻¹ = -1 / 4 := by
    rw [coeff_inv_two seriesF1 hf1_ne, constantCoeff_seriesF1, coeff_seriesF1, coeff_seriesF1]
    norm_num
  have hr3 : PowerSeries.coeff 3 seriesF1⁻¹ = -3 / 8 := by
    rw [coeff_inv_three_of_constantCoeff_eq_one constantCoeff_seriesF1,
      coeff_seriesF1, coeff_seriesF1, coeff_seriesF1]
    norm_num
  have hs0 : PowerSeries.coeff 0 ((seriesF1⁻¹) ^ 2) = 1 := by
    rw [sq, coeff_mul_zero, hr0, mul_one]
  have hs1 : PowerSeries.coeff 1 ((seriesF1⁻¹) ^ 2) = -3 := by
    rw [sq, coeff_mul_one, hr0, hr1]
    norm_num
  have hs2 : PowerSeries.coeff 2 ((seriesF1⁻¹) ^ 2) = 7 / 4 := by
    rw [sq, coeff_mul_two, hr0, hr1, hr2]
    norm_num
  have hs3 : PowerSeries.coeff 3 ((seriesF1⁻¹) ^ 2) = 0 := by
    rw [sq, coeff_mul_three, hr0, hr1, hr2, hr3]
    norm_num
  have hq0 : PowerSeries.coeff 0 (seriesF1 ^ 3)⁻¹ = 1 := by
    rw [hinv, pow_succ, coeff_mul_zero, hs0, hr0, mul_one]
  have hq1 : PowerSeries.coeff 1 (seriesF1 ^ 3)⁻¹ = -9 / 2 := by
    rw [hinv, pow_succ, coeff_mul_one, hs0, hs1, hr0, hr1]
    norm_num
  have hq2 : PowerSeries.coeff 2 (seriesF1 ^ 3)⁻¹ = 6 := by
    rw [hinv, pow_succ, coeff_mul_two, hs0, hs1, hs2, hr0, hr1, hr2]
    norm_num
  have hq3 : PowerSeries.coeff 3 (seriesF1 ^ 3)⁻¹ = -9 / 4 := by
    rw [hinv, pow_succ, coeff_mul_three, hs0, hs1, hs2, hs3, hr0, hr1, hr2, hr3]
    norm_num
  have hnot : ¬ HasKaluzaSignProperty (seriesF1 ^ 3) :=
    not_hasKaluzaSignProperty_of_pos (by omega : 1 ≤ 2) (by rw [hq2]; norm_num)
  exact ⟨hq0, hq1, hq2, hq3, hnot⟩

/-- The formal power `rpowSeries seriesF2 (9 / 5)` ($[f_2(x)]^{1.8}$) fails the Kaluza sign
property: its reciprocal starts `1 - (9/10)x + (3/100)x² - (9/1000)x³ + ...`. -/
theorem example_f2_rpow_not_kaluza :
    PowerSeries.coeff 0 (rpowSeries seriesF2 (9 / 5))⁻¹ = 1 ∧
      PowerSeries.coeff 1 (rpowSeries seriesF2 (9 / 5))⁻¹ = -9 / 10 ∧
      PowerSeries.coeff 2 (rpowSeries seriesF2 (9 / 5))⁻¹ = 3 / 100 ∧
      PowerSeries.coeff 3 (rpowSeries seriesF2 (9 / 5))⁻¹ = -9 / 1000 ∧
      ¬ HasKaluzaSignProperty (rpowSeries seriesF2 (9 / 5)) := by
  have hinv : (rpowSeries seriesF2 (9 / 5))⁻¹ = rpowSeries seriesF2 (-(9 / 5)) :=
    rpowSeries_inv constantCoeff_seriesF2 (9 / 5)
  have hq0 : PowerSeries.coeff 0 (rpowSeries seriesF2 (9 / 5))⁻¹ = 1 := by
    rw [hinv, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      constantCoeff_rpowSeries constantCoeff_seriesF2]
  have hq1 : PowerSeries.coeff 1 (rpowSeries seriesF2 (9 / 5))⁻¹ = -9 / 10 := by
    rw [hinv, coeff_rpowSeries_one constantCoeff_seriesF2, coeff_seriesF2]
    norm_num
  have hq2 : PowerSeries.coeff 2 (rpowSeries seriesF2 (9 / 5))⁻¹ = 3 / 100 := by
    rw [hinv, coeff_rpowSeries_two constantCoeff_seriesF2, coeff_seriesF2, coeff_seriesF2]
    norm_num
  have hq3 : PowerSeries.coeff 3 (rpowSeries seriesF2 (9 / 5))⁻¹ = -9 / 1000 := by
    rw [hinv, coeff_rpowSeries_three constantCoeff_seriesF2,
      coeff_seriesF2, coeff_seriesF2, coeff_seriesF2]
    norm_num
  have hnot : ¬ HasKaluzaSignProperty (rpowSeries seriesF2 (9 / 5)) :=
    not_hasKaluzaSignProperty_of_pos (by omega : 1 ≤ 2) (by rw [hq2]; norm_num)
  exact ⟨hq0, hq1, hq2, hq3, hnot⟩

/-! ### Square Root of `f₄` and Source Erratum Witnesses -/

/-- The square root `rpowSeries seriesF4 (1 / 2)` of the valley log-convex series `seriesF4` does
not have log-convex coefficients: its first five coefficients are `1`, `77/160`, `18391/51200`,
`4727893/8192000`, `190367203/209715200`, violating $a_3^2 \le a_2 a_4$. -/
theorem example_f4_sqrt_not_logConvex :
    rpowSeries seriesF4 (1 / 2) ^ 2 = seriesF4 ∧
      PowerSeries.coeff 0 (rpowSeries seriesF4 (1 / 2)) = 1 ∧
      PowerSeries.coeff 1 (rpowSeries seriesF4 (1 / 2)) = 77 / 160 ∧
      PowerSeries.coeff 2 (rpowSeries seriesF4 (1 / 2)) = 18391 / 51200 ∧
      PowerSeries.coeff 3 (rpowSeries seriesF4 (1 / 2)) = 4727893 / 8192000 ∧
      PowerSeries.coeff 4 (rpowSeries seriesF4 (1 / 2)) = 190367203 / 209715200 ∧
      PowerSeries.coeff 2 (rpowSeries seriesF4 (1 / 2)) *
        PowerSeries.coeff 4 (rpowSeries seriesF4 (1 / 2)) <
        PowerSeries.coeff 3 (rpowSeries seriesF4 (1 / 2)) ^ 2 ∧
      ¬ Combinatorics.IsLogConvexSeq
        (fun n ↦ PowerSeries.coeff n (rpowSeries seriesF4 (1 / 2))) := by
  set s := rpowSeries seriesF4 (1 / 2)
  have hsq : s ^ 2 = seriesF4 := rpowSeries_sq_half constantCoeff_seriesF4
  have hs0 : PowerSeries.coeff 0 s = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,
      constantCoeff_rpowSeries constantCoeff_seriesF4]
  have hs1 : PowerSeries.coeff 1 s = 77 / 160 := by
    have h := congrArg (PowerSeries.coeff 1) hsq
    rw [sq, coeff_mul_one, hs0, coeff_seriesF4, seqF4_one] at h
    linarith
  have hs2 : PowerSeries.coeff 2 s = 18391 / 51200 := by
    have h := congrArg (PowerSeries.coeff 2) hsq
    rw [sq, coeff_mul_two, hs0, hs1, coeff_seriesF4, seqF4_two] at h
    linarith
  have hs3 : PowerSeries.coeff 3 s = 4727893 / 8192000 := by
    have h := congrArg (PowerSeries.coeff 3) hsq
    rw [sq, coeff_mul_three, hs0, hs1, hs2, coeff_seriesF4] at h
    have hf3 : seqF4 3 = 3 / 2 := by norm_num [seqF4_add_three]
    rw [hf3] at h
    linarith
  have hs4 : PowerSeries.coeff 4 s = 190367203 / 209715200 := by
    have h := congrArg (PowerSeries.coeff 4) hsq
    rw [sq, coeff_mul_four, hs0, hs1, hs2, hs3, coeff_seriesF4] at h
    have hf4 : seqF4 4 = 5 / 2 := by norm_num [seqF4_add_three]
    rw [hf4] at h
    linarith
  have hgt : PowerSeries.coeff 2 s * PowerSeries.coeff 4 s < PowerSeries.coeff 3 s ^ 2 := by
    rw [hs2, hs3, hs4]
    norm_num
  have hnot_log : ¬ Combinatorics.IsLogConvexSeq (fun n ↦ PowerSeries.coeff n s) := by
    intro hlog
    have h2 := Combinatorics.isLogConvexSeq_iff_succ.mp hlog 2
    linarith
  exact ⟨hsq, hs0, hs1, hs2, hs3, hs4, hgt, hnot_log⟩

/-- Witness for the display typo in the source's square-root example for `f₄`: the degree-1
coefficient of `(rpowSeries seriesF4 (1 / 2))⁻¹` is `-77/160`, not `77/160`. -/
theorem example_f4_inv_sqrt_erratum_witness :
    PowerSeries.coeff 1 (rpowSeries seriesF4 (1 / 2))⁻¹ = -77 / 160 ∧
      PowerSeries.coeff 1 (rpowSeries seriesF4 (1 / 2))⁻¹ ≠ 77 / 160 := by
  have h1 : PowerSeries.coeff 1 (rpowSeries seriesF4 (1 / 2))⁻¹ = -77 / 160 := by
    rw [rpowSeries_inv constantCoeff_seriesF4,
      coeff_rpowSeries_one constantCoeff_seriesF4, coeff_seriesF4, seqF4_one]
    norm_num
  exact ⟨h1, by rw [h1]; norm_num⟩

/-- Termwise positive real powers preserve log-convexity of positive real sequences. -/
theorem isLogConvexSeq_rpow_termwise {a : ℕ → ℝ} (hpos : ∀ n : ℕ, 0 < a n)
    (hlog : Combinatorics.IsLogConvexSeq a) {α : ℝ} (hα : 0 < α) :
    Combinatorics.IsLogConvexSeq (fun n : ℕ ↦ (a n) ^ α) := by
  rw [Combinatorics.isLogConvexSeq_iff_succ]
  intro k
  have hk := Combinatorics.isLogConvexSeq_iff_succ.mp hlog k
  have hlhs : ((a (k + 1)) ^ α) ^ 2 = (a (k + 1) ^ 2) ^ α := by
    rw [sq, sq, _root_.Real.mul_rpow (hpos (k + 1)).le (hpos (k + 1)).le]
  have hrhs : (a k) ^ α * (a (k + 2)) ^ α = (a k * a (k + 2)) ^ α := by
    rw [_root_.Real.mul_rpow (hpos k).le (hpos (k + 2)).le]
  rw [hlhs, hrhs]
  exact _root_.Real.rpow_le_rpow (sq_nonneg _) hk hα.le

/-! ### Tail Log-Convexity Is Insufficient (`f₅`) -/

/-- The series `seriesF5` ($1 + \sum_{n \ge 1} x^n / n$) has positive coefficients satisfying the
log-convexity inequality for every $n \ge 2$, yet its reciprocal starts
`1 - x + (1/2)x² - (1/3)x³ + ...`, so `seriesF5` does not have the Kaluza sign property. -/
theorem example_f5_tail_logConvex_not_kaluza :
    (∀ n : ℕ, 0 < seqF5 n) ∧
      (∀ n : ℕ, 2 ≤ n → seqF5 n ^ 2 ≤ seqF5 (n - 1) * seqF5 (n + 1)) ∧
      PowerSeries.coeff 0 seriesF5⁻¹ = 1 ∧
      PowerSeries.coeff 1 seriesF5⁻¹ = -1 ∧
      PowerSeries.coeff 2 seriesF5⁻¹ = 1 / 2 ∧
      PowerSeries.coeff 3 seriesF5⁻¹ = -1 / 3 ∧
      ¬ HasKaluzaSignProperty seriesF5 := by
  have hpos : ∀ n : ℕ, 0 < seqF5 n := fun n ↦ by
    cases n with
    | zero => norm_num [seqF5_zero]
    | succ k =>
      rw [seqF5_succ]
      positivity
  have htail : ∀ n : ℕ, 2 ≤ n → seqF5 n ^ 2 ≤ seqF5 (n - 1) * seqF5 (n + 1) := by
    intro n hn
    have hn0 : n ≠ 0 := by omega
    have hnm1 : n - 1 ≠ 0 := by omega
    have hnp1 : n + 1 ≠ 0 := by omega
    simp only [seqF5, hn0, hnm1, hnp1, ite_false]
    have hcast1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      simpa using Nat.cast_sub (R := ℝ) (show 1 ≤ n by omega)
    have hcast2 : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
    rw [hcast1, hcast2]
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hsq : (1 / (n : ℝ)) ^ 2 = 1 / ((n : ℝ) ^ 2) := by rw [one_div_pow]
    rw [hsq, one_div_mul_one_div, one_div_le_one_div (by nlinarith) (by nlinarith)]
    nlinarith
  have hconst_ne : PowerSeries.constantCoeff seriesF5 ≠ 0 := by
    rw [constantCoeff_seriesF5]
    exact one_ne_zero
  have hq0 : PowerSeries.coeff 0 seriesF5⁻¹ = 1 := by
    rw [coeff_inv_zero_eq, constantCoeff_seriesF5, inv_one]
  have hq1 : PowerSeries.coeff 1 seriesF5⁻¹ = -1 := by
    rw [coeff_inv_one seriesF5 hconst_ne, constantCoeff_seriesF5, coeff_seriesF5]
    norm_num
  have hq2 : PowerSeries.coeff 2 seriesF5⁻¹ = 1 / 2 := by
    rw [coeff_inv_two seriesF5 hconst_ne, constantCoeff_seriesF5, coeff_seriesF5, coeff_seriesF5]
    norm_num
  have hq3 : PowerSeries.coeff 3 seriesF5⁻¹ = -1 / 3 := by
    rw [coeff_inv_three_of_constantCoeff_eq_one constantCoeff_seriesF5,
      coeff_seriesF5, coeff_seriesF5, coeff_seriesF5]
    norm_num
  have hnot : ¬ HasKaluzaSignProperty seriesF5 :=
    not_hasKaluzaSignProperty_of_pos (by omega : 1 ≤ 2) (by rw [hq2]; norm_num)
  exact ⟨hpos, htail, hq0, hq1, hq2, hq3, hnot⟩

end Papers.arxiv_1010_5337
