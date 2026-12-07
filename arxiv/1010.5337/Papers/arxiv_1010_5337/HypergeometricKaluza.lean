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

/-!
# Kaluza's Criterion and the Gaussian Hypergeometric Series

This module formalizes Section 3 of Baricz–Vesti–Vuorinen (`arXiv:1010.5337`), establishing
sufficient and necessary conditions for the Gaussian hypergeometric series ${}_2F_1(a, b; c; x)$
to have the Kaluza sign property, together with Jurkat's quotient-sign theorems and a counterpart
criterion yielding exclusively non-negative reciprocal coefficients.

## Main declarations

- `Papers.arxiv_1010_5337.hypergeom_logConvex_and_kaluza`: positivity, log-convexity, and the
  Kaluza sign property of ${}_2F_1(a, b; c; x)$ under $2ab(c + 1) \le (a + 1)(b + 1)c$ and
  $a + b - 1 \le c$.
- `Papers.arxiv_1010_5337.hypergeom_coeff_inv_two`,
  `Papers.arxiv_1010_5337.hypergeom_not_kaluza`, and
  `Papers.arxiv_1010_5337.example_hypergeom_3_3_6`: quadratic reciprocal coefficient, necessity
  of $2ab(c + 1) \le (a + 1)(b + 1)c$, and the counterexample ${}_2F_1(3, 3; 6; x)$.
- `Papers.arxiv_1010_5337.backwardDiff`, `Papers.arxiv_1010_5337.coeff_div_backwardDiff_eq`,
  `Papers.arxiv_1010_5337.jurkat_quotient_nonneg`,
  `Papers.arxiv_1010_5337.jurkat_quotient_nonpos`, and
  `Papers.arxiv_1010_5337.jurkat_quotient_nonpos_not_strictAnti_witness`: backward differences,
  the quotient recurrence, both parts of Jurkat's theorem, and a witness without `StrictAnti q`.
- `Papers.arxiv_1010_5337.inv_coeff_nonneg_of_pos_zero_antitone`,
  `Papers.arxiv_1010_5337.hypergeom_inv_coeff_nonneg`, and
  `Papers.arxiv_1010_5337.hypergeom_inv_coeff_nonneg_witness`: non-negative reciprocal
  coefficients from $a_0 > 0 \ge a_1 \ge \cdots$ and its hypergeometric application with witness.

## Source correspondence

- `main.tex` (`arXiv:1010.5337`), Section 3:
  - Theorem 3.1 (L562–590): `hypergeom_logConvex_and_kaluza`.
  - Theorem 3.3 (L596–611): `hypergeom_coeff_inv_two`, `hypergeom_not_kaluza`.
  - Example 3.4 (L615–621): `example_hypergeom_3_3_6`.
  - Theorem 3.5 (L627–638) and remark (L682–706): `backwardDiff`, `coeff_div_backwardDiff_eq`,
    `jurkat_quotient_nonneg`, `jurkat_quotient_nonpos`,
    `jurkat_quotient_nonpos_not_strictAnti_witness`.
  - Proposition 3.7 (L650–656): `inv_coeff_nonneg_of_pos_zero_antitone`.
  - Theorem 3.8 (L661–680): `hypergeom_inv_coeff_nonneg`, `hypergeom_inv_coeff_nonneg_witness`.

## Formalization notes

- In the proof of Theorem 3.1 (L575), the strict inequality `<` is a minor typo for `≤`, as
  confirmed by the surrounding non-strict inequalities at L573 and L577.
- In the prose remark (L682–706), the authors state that the second part of Theorem 3.5 requires
  `{q_n}` to be strictly decreasing. Theorem 3.5 holds as stated without `StrictAnti q`, as shown
  by `jurkat_quotient_nonpos` and the explicit witness
  `jurkat_quotient_nonpos_not_strictAnti_witness` (`p = (2, 1, 1, ...)`, `q = (1, 0, 0, ...)`).
-/

public section

namespace Papers.arxiv_1010_5337

open PaperLib

/-! ### Sufficient Condition for Log-Convexity and Kaluza Sign Property (Theorem 3.1) -/

private lemma hypergeom_logConvex_poly_nonneg {a b c : ℝ} (hc : 0 < c)
    (h1 : 2 * a * b * (c + 1) ≤ (a + 1) * (b + 1) * c) (h2 : a + b - 1 ≤ c) (k : ℕ) :
    (a + k) * (b + k) * (c + ((k : ℝ) + 1)) * ((k : ℝ) + 2) ≤
      (a + ((k : ℝ) + 1)) * (b + ((k : ℝ) + 1)) * (c + k) * ((k : ℝ) + 1) := by
  let n : ℝ := (k : ℝ) + 1
  let w₁ : ℝ := c + 1 - a - b
  let w₂ : ℝ := a + b + c - 2 * a * b - 1
  let w₃ : ℝ := a * c + b * c - a * b * c - c
  have hdiff :
      (a + ((k : ℝ) + 1)) * (b + ((k : ℝ) + 1)) * (c + k) * ((k : ℝ) + 1) -
        (a + k) * (b + k) * (c + ((k : ℝ) + 1)) * ((k : ℝ) + 2) =
      w₁ * n ^ 2 + w₂ * n + w₃ := by
    dsimp only [n, w₁, w₂, w₃]; ring
  have hquad :
      w₁ * n ^ 2 + w₂ * n + w₃ =
        w₁ * (n - 1) ^ 2 + (3 * c - a - b - 2 * a * b + 1) * (n - 1) +
          ((a + 1) * (b + 1) * c - 2 * a * b * (c + 1)) := by
    dsimp only [w₁, w₂, w₃]; ring
  have hw₁ : 0 ≤ w₁ := by dsimp only [w₁]; linarith
  have hlin : 0 ≤ 3 * c - a - b - 2 * a * b + 1 := by
    by_cases hcase : 0 < a + b - 1 - a * b
    · linarith
    · push Not at hcase
      have hprod_le : 2 * a * b ≤ c * (a + b + 1 - a * b) := by linarith
      have hfactor_le : a + b + 1 - a * b ≤ 2 := by linarith
      have hab_le_c : a * b ≤ c := by nlinarith
      linarith
  have hk_nonneg : 0 ≤ n - 1 := by dsimp only [n]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have ht1 : 0 ≤ w₁ * (n - 1) ^ 2 := mul_nonneg hw₁ (sq_nonneg _)
  have ht2 : 0 ≤ (3 * c - a - b - 2 * a * b + 1) * (n - 1) := mul_nonneg hlin hk_nonneg
  linarith

/-- **Theorem 3.1** (label: `hyper1`, Eq. (3.2), label: `eqwn`, `main.tex:562-590`): sufficient
criterion for positivity, log-convexity, and the Kaluza sign property of the Gaussian hypergeometric
series ${}_2F_1(a, b; c; x)$: if $a, b, c > 0$, $2ab(c + 1) \le (a + 1)(b + 1)c$, and
$a + b - 1 \le c$, then the coefficients $\alpha_n = \frac{(a)_n (b)_n}{(c)_n n!}$ are positive
and log-convex, and ${}_2F_1(a, b; c; x)$ has the Kaluza sign property. -/
theorem hypergeom_logConvex_and_kaluza {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h1 : 2 * a * b * (c + 1) ≤ (a + 1) * (b + 1) * c) (h2 : a + b - 1 ≤ c) :
    (∀ n : ℕ, 0 < ordinaryHypergeometricCoefficient a b c n) ∧
      Combinatorics.IsLogConvexSeq (ordinaryHypergeometricCoefficient a b c) ∧
      HasKaluzaSignProperty (hypergeomSeries a b c) := by
  have hpos : ∀ n : ℕ, 0 < ordinaryHypergeometricCoefficient a b c n :=
    ordinaryHypergeometricCoefficient_pos ha hb hc
  have hlog : Combinatorics.IsLogConvexSeq (ordinaryHypergeometricCoefficient a b c) := by
    rw [Combinatorics.isLogConvexSeq_iff_succ]
    intro k
    let α := ordinaryHypergeometricCoefficient a b c
    have hstep1 : α (k + 1) = α k * ((a + k) * (b + k)) / ((c + k) * ((k : ℝ) + 1)) :=
      ordinaryHypergeometricCoefficient_succ a b c k
    have hstep2 :
        α (k + 2) =
          α (k + 1) * ((a + ((k : ℝ) + 1)) * (b + ((k : ℝ) + 1))) /
            ((c + ((k : ℝ) + 1)) * ((k : ℝ) + 2)) := by
      have hs := ordinaryHypergeometricCoefficient_succ a b c (k + 1)
      push_cast at hs
      simpa only [show ((k : ℝ) + 1) + 1 = (k : ℝ) + 2 by ring] using hs
    have hratio :
        ((a + k) * (b + k)) / ((c + k) * ((k : ℝ) + 1)) ≤
          ((a + ((k : ℝ) + 1)) * (b + ((k : ℝ) + 1))) /
            ((c + ((k : ℝ) + 1)) * ((k : ℝ) + 2)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith [hypergeom_logConvex_poly_nonneg hc h1 h2 k]
    have hmul := mul_le_mul_of_nonneg_left hratio (mul_pos (hpos k) (hpos (k + 1))).le
    have hlhs :
        α k * α (k + 1) * (((a + k) * (b + k)) / ((c + k) * ((k : ℝ) + 1))) = α (k + 1) ^ 2 := by
      rw [sq, hstep1]; ring
    have hrhs :
        α k * α (k + 1) *
            (((a + ((k : ℝ) + 1)) * (b + ((k : ℝ) + 1))) /
              ((c + ((k : ℝ) + 1)) * ((k : ℝ) + 2))) = α k * α (k + 2) := by
      rw [hstep2]; ring
    rwa [hlhs, hrhs] at hmul
  have hkaluza : HasKaluzaSignProperty (hypergeomSeries a b c) := by
    rw [hypergeomSeries_def]
    exact (kaluza_sign_criterion hpos hlog).2.2.2
  exact ⟨hpos, hlog, hkaluza⟩

/-! ### Necessary Condition and Counterexample -/

/-- Explicit quadratic coefficient of the reciprocal Gaussian hypergeometric series
$1 / {}_2F_1(a, b; c; x)$ when $c \ne 0$ and $c + 1 \ne 0$. -/
theorem hypergeom_coeff_inv_two {a b c : ℝ} (hc0 : c ≠ 0) (hc1 : c + 1 ≠ 0) :
    PowerSeries.coeff 2 (hypergeomSeries a b c)⁻¹ =
      a * b / c * (a * b / c - (a + 1) * (b + 1) / (2 * (c + 1))) := by
  have hconst : PowerSeries.constantCoeff (hypergeomSeries a b c) ≠ 0 := by
    rw [constantCoeff_hypergeomSeries]; exact one_ne_zero
  rw [coeff_inv_two (hypergeomSeries a b c) hconst, constantCoeff_hypergeomSeries,
    coeff_hypergeomSeries_one, coeff_hypergeomSeries_two]
  field_simp [hc0, hc1]

/-- **Theorem 3.3** (label: `hyper2`, `main.tex:596-599`): necessary condition for the Kaluza
sign property of ${}_2F_1(a, b; c; x)$: if $a, b, c > 0$ and $(a + 1)(b + 1)c < 2ab(c + 1)$,
then the degree-2 reciprocal coefficient is strictly positive and ${}_2F_1(a, b; c; x)$ fails the
Kaluza sign property. -/
theorem hypergeom_not_kaluza {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : (a + 1) * (b + 1) * c < 2 * a * b * (c + 1)) :
    0 < PowerSeries.coeff 2 (hypergeomSeries a b c)⁻¹ ∧
      ¬ HasKaluzaSignProperty (hypergeomSeries a b c) := by
  have hc1 : 0 < c + 1 := by linarith
  have hlt : (a + 1) * (b + 1) / (2 * (c + 1)) < a * b / c := by
    rw [div_lt_div_iff₀ (by positivity) hc]; linarith
  have hpos : 0 < PowerSeries.coeff 2 (hypergeomSeries a b c)⁻¹ := by
    rw [hypergeom_coeff_inv_two hc.ne' hc1.ne']
    exact mul_pos (by positivity) (sub_pos.mpr hlt)
  exact ⟨hpos, not_hasKaluzaSignProperty_of_pos (by omega) hpos⟩

/-- Explicit hypergeometric counterexample ${}_2F_1(3, 3; 6; x)$ illustrating the failure of the
Kaluza sign property: its initial coefficients are $1, \frac{3}{2}, \frac{12}{7}, \frac{25}{14},
\frac{25}{14}$, and its reciprocal begins $1 - \frac{3}{2}x + \frac{15}{28}x^2 -
\frac{1}{56}x^3 + \cdots$. -/
theorem example_hypergeom_3_3_6 :
    PowerSeries.coeff 0 (hypergeomSeries 3 3 6) = 1 ∧
      PowerSeries.coeff 1 (hypergeomSeries 3 3 6) = 3 / 2 ∧
      PowerSeries.coeff 2 (hypergeomSeries 3 3 6) = 12 / 7 ∧
      PowerSeries.coeff 3 (hypergeomSeries 3 3 6) = 25 / 14 ∧
      PowerSeries.coeff 4 (hypergeomSeries 3 3 6) = 25 / 14 ∧
      PowerSeries.coeff 0 (hypergeomSeries 3 3 6)⁻¹ = 1 ∧
      PowerSeries.coeff 1 (hypergeomSeries 3 3 6)⁻¹ = -3 / 2 ∧
      PowerSeries.coeff 2 (hypergeomSeries 3 3 6)⁻¹ = 15 / 28 ∧
      PowerSeries.coeff 3 (hypergeomSeries 3 3 6)⁻¹ = -1 / 56 ∧
      ¬ HasKaluzaSignProperty (hypergeomSeries 3 3 6) := by
  have hc0 : PowerSeries.coeff 0 (hypergeomSeries 3 3 6) = 1 :=
    coeff_hypergeomSeries_zero 3 3 6
  have hc1 : PowerSeries.coeff 1 (hypergeomSeries 3 3 6) = 3 / 2 := by
    rw [coeff_hypergeomSeries_one]; norm_num
  have hc2 : PowerSeries.coeff 2 (hypergeomSeries 3 3 6) = 12 / 7 := by
    rw [coeff_hypergeomSeries_two]; norm_num
  have hc3 : PowerSeries.coeff 3 (hypergeomSeries 3 3 6) = 25 / 14 := by
    rw [coeff_hypergeomSeries, ordinaryHypergeometricCoefficient_succ 3 3 6 2,
      ← coeff_hypergeomSeries, hc2]; norm_num
  have hc4 : PowerSeries.coeff 4 (hypergeomSeries 3 3 6) = 25 / 14 := by
    rw [coeff_hypergeomSeries, ordinaryHypergeometricCoefficient_succ 3 3 6 3,
      ← coeff_hypergeomSeries, hc3]; norm_num
  have hconst : PowerSeries.constantCoeff (hypergeomSeries 3 3 6) ≠ 0 := by
    rw [constantCoeff_hypergeomSeries]; exact one_ne_zero
  have hi0 : PowerSeries.coeff 0 (hypergeomSeries 3 3 6)⁻¹ = 1 := by
    rw [coeff_inv_zero_eq, constantCoeff_hypergeomSeries, inv_one]
  have hi1 : PowerSeries.coeff 1 (hypergeomSeries 3 3 6)⁻¹ = -3 / 2 := by
    rw [coeff_inv_one _ hconst, constantCoeff_hypergeomSeries, hc1]; norm_num
  have hi2 : PowerSeries.coeff 2 (hypergeomSeries 3 3 6)⁻¹ = 15 / 28 := by
    rw [hypergeom_coeff_inv_two (by norm_num) (by norm_num)]; norm_num
  have hi3 : PowerSeries.coeff 3 (hypergeomSeries 3 3 6)⁻¹ = -1 / 56 := by
    rw [coeff_inv_recurrence _ hconst (by omega), constantCoeff_hypergeomSeries,
      show Finset.Icc 1 3 = {1, 2, 3} by decide]
    simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
      Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3} : Finset ℕ)), Finset.sum_singleton,
      Nat.reduceSub, hc1, hc2, hc3, hi0, hi1, hi2]
    norm_num
  exact ⟨hc0, hc1, hc2, hc3, hc4, hi0, hi1, hi2, hi3,
    (hypergeom_not_kaluza (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2⟩

/-! ### Backward Differences and Jurkat's Quotient Theorems -/

/-- Backward difference operator $\overline{\Delta} a_n$ of a real sequence:
$\overline{\Delta} a_0 = a_0$ and $\overline{\Delta} a_n = a_n - a_{n-1}$ for $n \ge 1$. -/
def backwardDiff (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  if n = 0 then a 0 else a n - a (n - 1)

/-- Definitional equation for `backwardDiff`. -/
lemma backwardDiff_def (a : ℕ → ℝ) (n : ℕ) :
    backwardDiff a n = if n = 0 then a 0 else a n - a (n - 1) := by
  rfl

/-- At index zero, `backwardDiff a 0 = a 0`. -/
@[simp]
lemma backwardDiff_zero (a : ℕ → ℝ) : backwardDiff a 0 = a 0 := by
  rfl

/-- At a successor index, `backwardDiff a (n + 1) = a (n + 1) - a n`. -/
@[simp]
lemma backwardDiff_succ (a : ℕ → ℝ) (n : ℕ) : backwardDiff a (n + 1) = a (n + 1) - a n := by
  rfl

/-- Backward-difference identity for quotient power series $k = q / p$ with $p_0 \ne 0$: for all
$n \ge 1$,
$k_n p_0 = \overline{\Delta} q_n - \frac{q_0}{p_0}\overline{\Delta} p_n -
\sum_{i=1}^{n-1} k_i (p_{n-i} - p_{n-i-1})$. -/
theorem coeff_div_backwardDiff_eq (p q : PowerSeries ℝ)
    (hp : PowerSeries.constantCoeff p ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    PowerSeries.coeff n (q * p⁻¹) * PowerSeries.constantCoeff p =
      backwardDiff (fun m ↦ PowerSeries.coeff m q) n -
        (PowerSeries.constantCoeff q / PowerSeries.constantCoeff p) *
          backwardDiff (fun m ↦ PowerSeries.coeff m p) n -
        ∑ i ∈ Finset.Ico 1 n,
          PowerSeries.coeff i (q * p⁻¹) *
            (PowerSeries.coeff (n - i) p - PowerSeries.coeff (n - i - 1) p) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  set k : PowerSeries ℝ := q * p⁻¹
  have hmul : k * p = q := by rw [mul_assoc, PowerSeries.inv_mul_cancel p hp, mul_one]
  have hk0 : PowerSeries.coeff 0 k = PowerSeries.constantCoeff q / PowerSeries.constantCoeff p := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
    dsimp only [k]
    rw [map_mul, PowerSeries.constantCoeff_inv, div_eq_mul_inv]
  have hcoeff_eq : ∀ r : ℕ,
      PowerSeries.coeff r q =
        ∑ i ∈ Finset.range (r + 1), PowerSeries.coeff i k * PowerSeries.coeff (r - i) p := by
    intro r
    have h := congrArg (PowerSeries.coeff r) hmul
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ PowerSeries.coeff i k * PowerSeries.coeff j p)] at h
    exact h.symm
  have hrange_Ico : ∀ (r : ℕ) (f : ℕ → ℝ),
      ∑ i ∈ Finset.range (r + 1), f i = f 0 + ∑ i ∈ Finset.Ico 1 (r + 1), f i := fun r f ↦ by
    rw [← Nat.Ico_zero_eq_range, ← Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos r) f]
  have hqm1 :
      PowerSeries.coeff (m + 1) q =
        PowerSeries.coeff 0 k * PowerSeries.coeff (m + 1) p +
          (∑ i ∈ Finset.Ico 1 (m + 1),
            PowerSeries.coeff i k * PowerSeries.coeff (m + 1 - i) p) +
          PowerSeries.coeff (m + 1) k * PowerSeries.constantCoeff p := by
    rw [hcoeff_eq (m + 1), Finset.sum_range_succ, Nat.sub_self,
      PowerSeries.coeff_zero_eq_constantCoeff_apply,
      hrange_Ico m (fun i ↦ PowerSeries.coeff i k * PowerSeries.coeff (m + 1 - i) p),
      Nat.sub_zero]
  have hqm :
      PowerSeries.coeff m q =
        PowerSeries.coeff 0 k * PowerSeries.coeff m p +
          ∑ i ∈ Finset.Ico 1 (m + 1), PowerSeries.coeff i k * PowerSeries.coeff (m - i) p := by
    rw [hcoeff_eq m, hrange_Ico m (fun i ↦ PowerSeries.coeff i k * PowerSeries.coeff (m - i) p),
      Nat.sub_zero]
  have hsum_sub :
      (∑ i ∈ Finset.Ico 1 (m + 1), PowerSeries.coeff i k * PowerSeries.coeff (m + 1 - i) p) -
        (∑ i ∈ Finset.Ico 1 (m + 1), PowerSeries.coeff i k * PowerSeries.coeff (m - i) p) =
      ∑ i ∈ Finset.Ico 1 (m + 1),
        PowerSeries.coeff i k *
          (PowerSeries.coeff (m + 1 - i) p - PowerSeries.coeff (m + 1 - i - 1) p) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_Ico] at hi
    rw [show m + 1 - i - 1 = m - i by omega]; ring
  simp only [backwardDiff_succ]
  rw [← hk0]
  linarith [hqm1, hqm, hsum_sub]

/-- **Theorem 3.5: Jurkat's backward-difference quotient-sign criterion** (first part,
label: `thjurk`, Eq. (3.6), label: `jurkateq`, `main.tex:627-638`): if $p_0 > 0$, $\{p_n\}$ is
antitone, and $\frac{q_0}{p_0}\overline{\Delta} p_n \le \overline{\Delta} q_n$ for all $n \ge 1$,
then every degree $n \ge 1$ coefficient of $q / p$ is non-negative. -/
theorem jurkat_quotient_nonneg {p q : ℕ → ℝ} (hp0 : 0 < p 0) (hp : Antitone p)
    (hΔ : ∀ n : ℕ, 1 ≤ n → (q 0 / p 0) * backwardDiff p n ≤ backwardDiff q n) :
    ∀ n : ℕ, 1 ≤ n →
      0 ≤ PowerSeries.coeff n (PowerSeries.mk q * (PowerSeries.mk p)⁻¹) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    have hp_const : PowerSeries.constantCoeff (PowerSeries.mk p) ≠ 0 := by
      rw [PowerSeries.constantCoeff_mk]; exact hp0.ne'
    have hid := coeff_div_backwardDiff_eq (PowerSeries.mk p) (PowerSeries.mk q) hp_const hn
    simp only [PowerSeries.constantCoeff_mk, PowerSeries.coeff_mk] at hid
    have hsum_nonpos :
        ∑ i ∈ Finset.Ico 1 n,
          PowerSeries.coeff i (PowerSeries.mk q * (PowerSeries.mk p)⁻¹) *
            (p (n - i) - p (n - i - 1)) ≤ 0 := by
      refine Finset.sum_nonpos fun i hi ↦ ?_
      rw [Finset.mem_Ico] at hi
      exact mul_nonpos_of_nonneg_of_nonpos (ih i hi.2 hi.1)
        (sub_nonpos.mpr (hp (Nat.sub_le (n - i) 1)))
    have hdiff : 0 ≤ backwardDiff q n - (q 0 / p 0) * backwardDiff p n :=
      sub_nonneg.mpr (hΔ n hn)
    exact nonneg_of_mul_nonneg_left (by linarith) hp0

/-- **Theorem 3.5: Jurkat's backward-difference quotient-sign criterion** (second part,
label: `thjurk`, Eq. (3.6), label: `jurkateq`, `main.tex:627-638`): if $p_0 > 0$, $\{p_n\}$ is
antitone, and $\overline{\Delta} q_n \le \frac{q_0}{p_0}\overline{\Delta} p_n$ for all $n \ge 1$,
then every degree $n \ge 1$ coefficient of $q / p$ is non-positive. This holds as stated without
requiring $q$ to be strictly antitone. -/
theorem jurkat_quotient_nonpos {p q : ℕ → ℝ} (hp0 : 0 < p 0) (hp : Antitone p)
    (hΔ : ∀ n : ℕ, 1 ≤ n → backwardDiff q n ≤ (q 0 / p 0) * backwardDiff p n) :
    ∀ n : ℕ, 1 ≤ n →
      PowerSeries.coeff n (PowerSeries.mk q * (PowerSeries.mk p)⁻¹) ≤ 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    have hp_const : PowerSeries.constantCoeff (PowerSeries.mk p) ≠ 0 := by
      rw [PowerSeries.constantCoeff_mk]; exact hp0.ne'
    have hid := coeff_div_backwardDiff_eq (PowerSeries.mk p) (PowerSeries.mk q) hp_const hn
    simp only [PowerSeries.constantCoeff_mk, PowerSeries.coeff_mk] at hid
    have hsum_nonneg :
        0 ≤ ∑ i ∈ Finset.Ico 1 n,
          PowerSeries.coeff i (PowerSeries.mk q * (PowerSeries.mk p)⁻¹) *
            (p (n - i) - p (n - i - 1)) := by
      refine Finset.sum_nonneg fun i hi ↦ ?_
      rw [Finset.mem_Ico] at hi
      exact mul_nonneg_of_nonpos_of_nonpos (ih i hi.2 hi.1)
        (sub_nonpos.mpr (hp (Nat.sub_le (n - i) 1)))
    have hdiff : backwardDiff q n - (q 0 / p 0) * backwardDiff p n ≤ 0 :=
      sub_nonpos.mpr (hΔ n hn)
    exact nonpos_of_mul_nonpos_left (by linarith) hp0

/-- Intended-domain witness showing that the second part of Jurkat's quotient-sign theorem is
genuinely inhabited without `StrictAnti q`: taking `p = (2, 1, 1, ...)` and `q = (1, 0, 0, ...)`,
all hypotheses hold, `¬ StrictAnti q`, the degree-1 quotient coefficient is `-1 / 4`, and every
degree `n ≥ 1` quotient coefficient is non-positive. -/
theorem jurkat_quotient_nonpos_not_strictAnti_witness :
    let p : ℕ → ℝ := fun n ↦ if n = 0 then 2 else 1
    let q : ℕ → ℝ := fun n ↦ if n = 0 then 1 else 0
    0 < p 0 ∧ Antitone p ∧
      (∀ n : ℕ, 1 ≤ n → backwardDiff q n ≤ (q 0 / p 0) * backwardDiff p n) ∧
      ¬ StrictAnti q ∧
      PowerSeries.coeff 1 (PowerSeries.mk q * (PowerSeries.mk p)⁻¹) = -1 / 4 ∧
      ∀ n : ℕ, 1 ≤ n →
        PowerSeries.coeff n (PowerSeries.mk q * (PowerSeries.mk p)⁻¹) ≤ 0 := by
  intro p q
  have hp0 : 0 < p 0 := by dsimp only [p]; norm_num
  have hp : Antitone p := by
    refine antitone_nat_of_succ_le fun n ↦ ?_
    cases n with
    | zero => dsimp only [p]; norm_num
    | succ m => dsimp only [p]; simp
  have hΔ : ∀ n : ℕ, 1 ≤ n → backwardDiff q n ≤ (q 0 / p 0) * backwardDiff p n := by
    intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    cases m with
    | zero => simp only [backwardDiff_succ]; dsimp only [p, q]; norm_num
    | succ k => simp only [backwardDiff_succ]; dsimp only [p, q]; simp
  have hnot_strict : ¬ StrictAnti q := by
    intro hstrict
    have hlt : q 2 < q 1 := hstrict (by omega : (1 : ℕ) < 2)
    dsimp only [q] at hlt
    norm_num at hlt
  have hq_one : PowerSeries.mk q = 1 := by
    ext n; rw [PowerSeries.coeff_mk, PowerSeries.coeff_one]
  have hc1 : PowerSeries.coeff 1 (PowerSeries.mk q * (PowerSeries.mk p)⁻¹) = -1 / 4 := by
    have hp_const : PowerSeries.constantCoeff (PowerSeries.mk p) ≠ 0 := by
      rw [PowerSeries.constantCoeff_mk]; exact hp0.ne'
    rw [hq_one, one_mul, coeff_inv_one _ hp_const, PowerSeries.constantCoeff_mk,
      PowerSeries.coeff_mk]
    dsimp only [p]; norm_num
  exact ⟨hp0, hp, hΔ, hnot_strict, hc1, jurkat_quotient_nonpos hp0 hp hΔ⟩

/-! ### Non-Negative Reciprocal Coefficients -/

/-- **Proposition 3.7: Reciprocal non-negativity criterion** (label: `propo`,
`main.tex:650-656`): if $a_0 > 0 \ge a_1 \ge a_2 \ge \cdots$, then every coefficient of the
reciprocal power series $(\sum_{n \ge 0} a_n x^n)^{-1}$ is non-negative. -/
theorem inv_coeff_nonneg_of_pos_zero_antitone {a : ℕ → ℝ} (ha0 : 0 < a 0) (ha1 : a 1 ≤ 0)
    (hanti : ∀ n : ℕ, 1 ≤ n → a (n + 1) ≤ a n) :
    ∀ n : ℕ, 0 ≤ PowerSeries.coeff n (PowerSeries.mk a)⁻¹ := by
  have ha_anti : Antitone a := by
    refine antitone_nat_of_succ_le fun n ↦ ?_
    cases n with
    | zero => linarith
    | succ m => exact hanti (m + 1) (by omega)
  let q : ℕ → ℝ := fun n ↦ if n = 0 then 1 else 0
  have hq_one : PowerSeries.mk q = 1 := by
    ext n; rw [PowerSeries.coeff_mk, PowerSeries.coeff_one]
  have hΔ : ∀ n : ℕ, 1 ≤ n → (q 0 / a 0) * backwardDiff a n ≤ backwardDiff q n := by
    intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    cases m with
    | zero =>
      simp only [backwardDiff_succ, zero_add]
      have hq0 : q 0 = 1 := rfl
      have hq1 : q 1 = 0 := by simp [q]
      rw [hq0, hq1, zero_sub]
      have hdiv : a 1 / a 0 ≤ 0 := div_nonpos_of_nonpos_of_nonneg ha1 ha0.le
      have heq : 1 / a 0 * (a 1 - a 0) = a 1 / a 0 - 1 := by field_simp [ha0.ne']
      linarith
    | succ k =>
      simp only [backwardDiff_succ]
      have hqk1 : q (k + 1) = 0 := ite_eq_right (fun h ↦ by omega)
      have hqk2 : q (k + 2) = 0 := ite_eq_right (fun h ↦ by omega)
      rw [show q 0 = 1 from rfl, hqk1, hqk2, sub_self]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (by linarith [hanti (k + 1) (by omega)])
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [coeff_inv_zero_eq, PowerSeries.constantCoeff_mk]
    exact inv_nonneg.mpr ha0.le
  · have h := jurkat_quotient_nonneg ha0 ha_anti hΔ n hn
    rwa [hq_one, one_mul] at h

private lemma ascPochhammer_eval_eq_mul_pos {x : ℝ} (hx : -1 < x) {n : ℕ} (hn : 1 ≤ n) :
    ∃ P : ℝ, 0 < P ∧ (ascPochhammer ℝ n).eval x = x * P := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  induction k with
  | zero => exact ⟨1, one_pos, by simp⟩
  | succ k ih =>
    obtain ⟨P, hP, heq⟩ := ih (by omega)
    have hfactor : 0 < x + ((k + 1 : ℕ) : ℝ) := by
      push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
    refine ⟨P * (x + ((k + 1 : ℕ) : ℝ)), mul_pos hP hfactor, ?_⟩
    rw [ascPochhammer_succ_eval, heq]; ring

/-- **Theorem 3.8** (`main.tex:661-667`): sufficient condition for non-negative reciprocal
coefficients of the Gaussian hypergeometric series: if $a, b, c > -1$, $c \ne 0$, $ab / c \le 0$,
and $c \le \min\{a + b - 1, ab\}$, then the reciprocal of ${}_2F_1(a, b; c; x)$ has constant term
$1$ and all remaining coefficients non-negative. -/
theorem hypergeom_inv_coeff_nonneg {a b c : ℝ} (ha : -1 < a) (hb : -1 < b) (hc : -1 < c)
    (hc0 : c ≠ 0) (habc : a * b / c ≤ 0) (hmin : c ≤ min (a + b - 1) (a * b)) :
    PowerSeries.coeff 0 (hypergeomSeries a b c)⁻¹ = 1 ∧
      ∀ n : ℕ, 1 ≤ n → 0 ≤ PowerSeries.coeff n (hypergeomSeries a b c)⁻¹ := by
  let α := ordinaryHypergeometricCoefficient a b c
  have hα0 : 0 < α 0 := by
    have h := coeff_hypergeomSeries_zero a b c
    rw [coeff_hypergeomSeries] at h
    dsimp only [α]; linarith
  have hα1 : α 1 ≤ 0 := by
    have h := coeff_hypergeomSeries_one a b c
    rw [coeff_hypergeomSeries] at h
    dsimp only [α]; linarith
  have hanti : ∀ n : ℕ, 1 ≤ n → α (n + 1) ≤ α n := by
    intro n hn
    obtain ⟨Pa, hPa, hEa⟩ := ascPochhammer_eval_eq_mul_pos ha hn
    obtain ⟨Pb, hPb, hEb⟩ := ascPochhammer_eval_eq_mul_pos hb hn
    obtain ⟨Pc, hPc, hEc⟩ := ascPochhammer_eval_eq_mul_pos hc hn
    have hfac_pos : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos n)
    have hαn_eq : α n = (a * b / c) * (Pa * Pb / (Pc * (n.factorial : ℝ))) := by
      dsimp only [α, ordinaryHypergeometricCoefficient]
      rw [hEa, hEb, hEc]
      field_simp [hc0, hPc.ne', hfac_pos.ne']
    have hαn_nonpos : α n ≤ 0 := by
      rw [hαn_eq]
      exact mul_nonpos_of_nonpos_of_nonneg habc (by positivity)
    have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    have hcn1 : 0 < c + n := by linarith
    have hcn2 : 0 < (n : ℝ) + 1 := by linarith
    have hpoly_nonpos : (c + n) * ((n : ℝ) + 1) - (a + n) * (b + n) ≤ 0 := by
      have hmin1 : c ≤ a + b - 1 := le_trans hmin (min_le_left _ _)
      have hmin2 : c ≤ a * b := le_trans hmin (min_le_right _ _)
      have hrewrite :
          (c + n) * ((n : ℝ) + 1) - (a + n) * (b + n) =
            -((a + b - c - 1) * n + (a * b - c)) := by ring
      rw [hrewrite]
      have h1 : 0 ≤ (a + b - c - 1) * n := mul_nonneg (by linarith) (Nat.cast_nonneg n)
      linarith
    have hstep : α (n + 1) = α n * ((a + n) * (b + n)) / ((c + n) * ((n : ℝ) + 1)) :=
      ordinaryHypergeometricCoefficient_succ a b c n
    have hdiff :
        α n - α (n + 1) =
          α n * (((c + n) * ((n : ℝ) + 1) - (a + n) * (b + n)) /
            ((c + n) * ((n : ℝ) + 1))) := by
      rw [hstep]; field_simp [hcn1.ne', hcn2.ne']
    have hquot_nonpos :
        ((c + n) * ((n : ℝ) + 1) - (a + n) * (b + n)) / ((c + n) * ((n : ℝ) + 1)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hpoly_nonpos (mul_pos hcn1 hcn2).le
    have hdiff_nonneg : 0 ≤ α n - α (n + 1) := by
      rw [hdiff]; exact mul_nonneg_of_nonpos_of_nonpos hαn_nonpos hquot_nonpos
    linarith
  have hall := inv_coeff_nonneg_of_pos_zero_antitone hα0 hα1 hanti
  refine ⟨by rw [coeff_inv_zero_eq, constantCoeff_hypergeomSeries, inv_one], fun n _ ↦ ?_⟩
  rw [hypergeomSeries_def]
  exact hall n

/-- Joint non-vacuity intended-domain witness for `hypergeom_inv_coeff_nonneg`: the parameter
triple `(a, b, c) = (1, 1, -1/2)` satisfies all hypotheses, yields reciprocal coefficients
`coeff 0 = 1`, `coeff 1 = 2`, `coeff 2 = 12`, and has non-negative reciprocal coefficients for
every `n ≥ 1`. -/
theorem hypergeom_inv_coeff_nonneg_witness :
    (-1 : ℝ) < 1 ∧ (-1 : ℝ) < 1 ∧ (-1 : ℝ) < (-1 / 2 : ℝ) ∧ (-1 / 2 : ℝ) ≠ 0 ∧
      (1 : ℝ) * 1 / (-1 / 2) ≤ 0 ∧ (-1 / 2 : ℝ) ≤ min (1 + 1 - 1) (1 * 1) ∧
      PowerSeries.coeff 0 (hypergeomSeries 1 1 (-1 / 2))⁻¹ = 1 ∧
      PowerSeries.coeff 1 (hypergeomSeries 1 1 (-1 / 2))⁻¹ = 2 ∧
      PowerSeries.coeff 2 (hypergeomSeries 1 1 (-1 / 2))⁻¹ = 12 ∧
      ∀ n : ℕ, 1 ≤ n → 0 ≤ PowerSeries.coeff n (hypergeomSeries 1 1 (-1 / 2))⁻¹ := by
  have ha : (-1 : ℝ) < 1 := by norm_num
  have hb : (-1 : ℝ) < 1 := by norm_num
  have hc : (-1 : ℝ) < (-1 / 2 : ℝ) := by norm_num
  have hc0 : (-1 / 2 : ℝ) ≠ 0 := by norm_num
  have habc : (1 : ℝ) * 1 / (-1 / 2) ≤ 0 := by norm_num
  have hmin : (-1 / 2 : ℝ) ≤ min (1 + 1 - 1) (1 * 1) := by norm_num
  have hthm := hypergeom_inv_coeff_nonneg ha hb hc hc0 habc hmin
  have hconst : PowerSeries.constantCoeff (hypergeomSeries 1 1 (-1 / 2)) ≠ 0 := by
    rw [constantCoeff_hypergeomSeries]; exact one_ne_zero
  have hi1 : PowerSeries.coeff 1 (hypergeomSeries 1 1 (-1 / 2))⁻¹ = 2 := by
    rw [coeff_inv_one _ hconst, constantCoeff_hypergeomSeries, coeff_hypergeomSeries_one]
    norm_num
  have hi2 : PowerSeries.coeff 2 (hypergeomSeries 1 1 (-1 / 2))⁻¹ = 12 := by
    rw [hypergeom_coeff_inv_two hc0 (by norm_num)]; norm_num
  exact ⟨ha, hb, hc, hc0, habc, hmin, hthm.1, hi1, hi2, hthm.2⟩

end Papers.arxiv_1010_5337
