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

public import PaperLib.Analysis.Calculus.MonotoneRatio.BiernackiKrzyz
public import Papers.arxiv_1010_5337.HypergeometricKaluza

/-!
# Monotonicity and Coefficient Signs of Quotients of Hypergeometric Series

This module formalizes the monotonicity and quotient-coefficient theorems for Gaussian
hypergeometric series from Baricz–Vesti–Vuorinen (`arXiv:1010.5337`), covering the Biernacki–Krzyż
monotone power-series quotient criterion, monotonicity of quotients of two ${}_2F_1$ series on
$(0, 1)$, Jurkat's log-convex quotient-sign generalization of Kaluza's theorem, and its
hypergeometric application.

## Main declarations

- `Papers.arxiv_1010_5337.biernacki_krzyz_monotoneOn` and
  `Papers.arxiv_1010_5337.biernacki_krzyz_antitoneOn`: increasing and decreasing forms of the
  Biernacki–Krzyż power-series quotient theorem on $(0, r)$.
- `Papers.arxiv_1010_5337.hypergeom_ratio_monotone`,
  `Papers.arxiv_1010_5337.hypergeom_ratio_antitone`,
  `Papers.arxiv_1010_5337.hypergeom_quot_monotoneOn`,
  `Papers.arxiv_1010_5337.hypergeom_quot_antitoneOn`, and
  `Papers.arxiv_1010_5337.hypergeom_quot_antitoneOn_cond2_erratum_counterexample`: coefficient
  ratio monotonicity and analytic quotient monotonicity for
  ${}_2F_1(a_1, b_1; c_1; x) / {}_2F_1(a_2, b_2; c_2; x)$ on $(0, 1)$, together with a
  counterexample to the literal reversal of condition (2).
- `Papers.arxiv_1010_5337.jurkat_logConvex_quotient_nonneg` and
  `Papers.arxiv_1010_5337.jurkat_logConvex_quotient_nonpos`: Jurkat's generalization of Kaluza's
  theorem to formal power-series quotients $f / g$ with positive log-convex denominator $g$.
- `Papers.arxiv_1010_5337.hypergeom_quot_coeff_nonneg`,
  `Papers.arxiv_1010_5337.hypergeom_quot_coeff_nonpos`,
  `Papers.arxiv_1010_5337.hypergeom_quot_coeff_nonpos_cond2_erratum_counterexample`, and
  `Papers.arxiv_1010_5337.hypergeom_quot_coeff_witness`: coefficient signs of formal quotients
  of two Gaussian hypergeometric series, counterexample to the literal reversal of condition (2),
  and joint non-vacuity witnesses.

## Source correspondence

- `main.tex` (`arXiv:1010.5337`), Section 4:
  - Theorem 4.1 (L721–727): `biernacki_krzyz_monotoneOn`, `biernacki_krzyz_antitoneOn`.
  - Theorem 4.2 (L736–779): `hypergeom_ratio_monotone`, `hypergeom_ratio_antitone`,
    `hypergeom_quot_monotoneOn`, `hypergeom_quot_antitoneOn`,
    `hypergeom_quot_antitoneOn_cond2_erratum_counterexample`.
  - Theorem 4.4 (L793–801): `jurkat_logConvex_quotient_nonneg`,
    `jurkat_logConvex_quotient_nonpos`.
  - Theorem 4.5 (L811–822): `hypergeom_quot_coeff_nonneg`, `hypergeom_quot_coeff_nonpos`,
    `hypergeom_quot_coeff_nonpos_cond2_erratum_counterexample`, `hypergeom_quot_coeff_witness`.

## Formalization notes

- In Theorem 4.2 (L743–748) and Theorem 4.5 (L818–820), reversing all inequality signs literally
  in condition (2) ($a_1 + b_1 \ge a_2 + b_2$, $c_2 \ge c_1$, $a_2 \le a_1 \le b_1 \le b_2$)
  yields $a_1 + b_1 \le a_2 + b_2$, $c_2 \le c_1$, and $b_2 \le b_1 \le a_1 \le a_2$, which still
  places $(a_1, b_1)$ inside the interval $[b_2, a_2]$ and fails both decreasingness on $(0, 1)$
  and non-positivity of quotient coefficients. At $(a_1, b_1, c_1) = (3, 2, 6)$ and
  $(a_2, b_2, c_2) = (4, 1, 6)$, the quotient is strictly increasing on $(0, 1)$ with degree-1
  coefficient $q_1 = 1/3 > 0$, as proved in
  `hypergeom_quot_antitoneOn_cond2_erratum_counterexample` and
  `hypergeom_quot_coeff_nonpos_cond2_erratum_counterexample`. The sharp repair swaps indices
  $1 \leftrightarrow 2$, requiring $a_1 \le a_2 \le b_2 \le b_1$.
-/

public section

namespace Papers.arxiv_1010_5337

open PaperLib

/-! ### Biernacki–Krzyż Monotone Quotient Theorem (Theorem 4.1) -/

/-- **Theorem 4.1: Biernacki–Krzyż monotone quotient theorem** (increasing case, label: `hyper3`,
`main.tex:721-727`): if $\sum_{n \ge 0} a_n x^n$ and $\sum_{n \ge 0} b_n x^n$ converge for
$|x| < r$, $b_n > 0$ for all $n$, and $\{a_n / b_n\}$ is increasing, then
$x \mapsto (\sum_{n \ge 0} a_n x^n) / (\sum_{n \ge 0} b_n x^n)$ is increasing on $(0, r)$. -/
theorem biernacki_krzyz_monotoneOn {a b : ℕ → ℝ} {r : ℝ}
    (ha : ∀ x : ℝ, |x| < r → Summable (fun n : ℕ ↦ a n * x ^ n))
    (hb : ∀ x : ℝ, |x| < r → Summable (fun n : ℕ ↦ b n * x ^ n))
    (hb_pos : ∀ n : ℕ, 0 < b n) (hmono : Monotone (fun n : ℕ ↦ a n / b n)) :
    MonotoneOn (fun x : ℝ ↦ (∑' n : ℕ, a n * x ^ n) / (∑' n : ℕ, b n * x ^ n)) (Set.Ioo 0 r) :=
  Real.monotoneOn_tsum_pow_div_of_monotone ha hb hb_pos hmono

/-- **Theorem 4.1: Biernacki–Krzyż monotone quotient theorem** (decreasing case, label: `hyper3`,
`main.tex:721-727`): if $\sum_{n \ge 0} a_n x^n$ and $\sum_{n \ge 0} b_n x^n$ converge for
$|x| < r$, $b_n > 0$ for all $n$, and $\{a_n / b_n\}$ is decreasing, then
$x \mapsto (\sum_{n \ge 0} a_n x^n) / (\sum_{n \ge 0} b_n x^n)$ is decreasing on $(0, r)$. -/
theorem biernacki_krzyz_antitoneOn {a b : ℕ → ℝ} {r : ℝ}
    (ha : ∀ x : ℝ, |x| < r → Summable (fun n : ℕ ↦ a n * x ^ n))
    (hb : ∀ x : ℝ, |x| < r → Summable (fun n : ℕ ↦ b n * x ^ n))
    (hb_pos : ∀ n : ℕ, 0 < b n) (hanti : Antitone (fun n : ℕ ↦ a n / b n)) :
    AntitoneOn (fun x : ℝ ↦ (∑' n : ℕ, a n * x ^ n) / (∑' n : ℕ, b n * x ^ n)) (Set.Ioo 0 r) :=
  Real.antitoneOn_tsum_pow_div_of_antitone ha hb hb_pos hanti

/-! ### Monotonicity of Quotients of Two Hypergeometric Series (Theorem 4.2) -/

private lemma hypergeom_ratio_step_eq {a₁ a₂ b₁ b₂ c₁ c₂ : ℝ}
    (ha₂ : 0 < a₂) (hb₂ : 0 < b₂) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (n : ℕ) :
    ordinaryHypergeometricCoefficient a₁ b₁ c₁ (n + 1) /
        ordinaryHypergeometricCoefficient a₂ b₂ c₂ (n + 1) =
      (ordinaryHypergeometricCoefficient a₁ b₁ c₁ n /
          ordinaryHypergeometricCoefficient a₂ b₂ c₂ n) *
        (((a₁ + n) * (b₁ + n) * (c₂ + n)) / ((a₂ + n) * (b₂ + n) * (c₁ + n))) := by
  rw [ordinaryHypergeometricCoefficient_succ a₁ b₁ c₁ n,
    ordinaryHypergeometricCoefficient_succ a₂ b₂ c₂ n]
  have ha₂n : (a₂ + n) ≠ 0 := by positivity
  have hb₂n : (b₂ + n) ≠ 0 := by positivity
  have hc₁n : (c₁ + n) ≠ 0 := by positivity
  have hc₂n : (c₂ + n) ≠ 0 := by positivity
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hs : ordinaryHypergeometricCoefficient a₂ b₂ c₂ n ≠ 0 :=
    (ordinaryHypergeometricCoefficient_pos ha₂ hb₂ hc₂ n).ne'
  field_simp [ha₂n, hb₂n, hc₁n, hc₂n, hn1, hs]

private lemma hypergeom_ratio_monotone_of_poly {a₁ a₂ b₁ b₂ c₁ c₂ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hpoly : ∀ n : ℕ, (a₂ + n) * (b₂ + n) * (c₁ + n) ≤ (a₁ + n) * (b₁ + n) * (c₂ + n)) :
    Monotone (fun n : ℕ ↦
      ordinaryHypergeometricCoefficient a₁ b₁ c₁ n /
        ordinaryHypergeometricCoefficient a₂ b₂ c₂ n) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  rw [hypergeom_ratio_step_eq ha₂ hb₂ hc₁ hc₂ n]
  have hrat_pos :
      0 < ordinaryHypergeometricCoefficient a₁ b₁ c₁ n /
        ordinaryHypergeometricCoefficient a₂ b₂ c₂ n :=
    div_pos (ordinaryHypergeometricCoefficient_pos ha₁ hb₁ hc₁ n)
      (ordinaryHypergeometricCoefficient_pos ha₂ hb₂ hc₂ n)
  have hden_pos : 0 < (a₂ + n) * (b₂ + n) * (c₁ + n) := by positivity
  have hfactor :
      1 ≤ ((a₁ + n) * (b₁ + n) * (c₂ + n)) / ((a₂ + n) * (b₂ + n) * (c₁ + n)) :=
    (one_le_div hden_pos).mpr (hpoly n)
  exact le_mul_of_one_le_right hrat_pos.le hfactor

private lemma hypergeom_ratio_strictMono_of_poly {a₁ a₂ b₁ b₂ c₁ c₂ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hpoly : ∀ n : ℕ, (a₂ + n) * (b₂ + n) * (c₁ + n) < (a₁ + n) * (b₁ + n) * (c₂ + n)) :
    StrictMono (fun n : ℕ ↦
      ordinaryHypergeometricCoefficient a₁ b₁ c₁ n /
        ordinaryHypergeometricCoefficient a₂ b₂ c₂ n) := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  rw [hypergeom_ratio_step_eq ha₂ hb₂ hc₁ hc₂ n]
  have hrat_pos :
      0 < ordinaryHypergeometricCoefficient a₁ b₁ c₁ n /
        ordinaryHypergeometricCoefficient a₂ b₂ c₂ n :=
    div_pos (ordinaryHypergeometricCoefficient_pos ha₁ hb₁ hc₁ n)
      (ordinaryHypergeometricCoefficient_pos ha₂ hb₂ hc₂ n)
  have hden_pos : 0 < (a₂ + n) * (b₂ + n) * (c₁ + n) := by positivity
  have hfactor :
      1 < ((a₁ + n) * (b₁ + n) * (c₂ + n)) / ((a₂ + n) * (b₂ + n) * (c₁ + n)) :=
    (one_lt_div hden_pos).mpr (hpoly n)
  exact lt_mul_of_one_lt_right hrat_pos hfactor

private lemma hypergeom_tsum_quot_eq (a₁ a₂ b₁ b₂ c₁ c₂ : ℝ) :
    (fun x : ℝ ↦ ₂F₁ a₁ b₁ c₁ x / ₂F₁ a₂ b₂ c₂ x) =
      fun x : ℝ ↦
        (∑' n : ℕ, ordinaryHypergeometricCoefficient a₁ b₁ c₁ n * x ^ n) /
          (∑' n : ℕ, ordinaryHypergeometricCoefficient a₂ b₂ c₂ n * x ^ n) := by
  funext x
  rw [ordinaryHypergeometric_eq_tsum_coeff, ordinaryHypergeometric_eq_tsum_coeff]
  simp only [coeff_hypergeomSeries]

/-- Monotonicity of the coefficient ratio of two Gaussian hypergeometric series (Eq. (4.3),
label: `quo`, label: `hyper4`, `main.tex:736-779`): for positive parameters $a_1, a_2, b_1, b_2,
c_1, c_2$, if $a_2 \le a_1, b_2 \le b_1, c_1 \le c_2$, or
$a_2 + b_2 \le a_1 + b_1, c_1 \le c_2, a_2 \le a_1 \le b_1 \le b_2$, or
$a_2 + b_2 \le a_1 + b_1, c_1 \le c_2, a_2 b_2 \le a_1 b_1$, then the coefficient ratio
$n \mapsto r_n / s_n$ of ${}_2F_1(a_1, b_1; c_1; x)$ to ${}_2F_1(a_2, b_2; c_2; x)$ is
monotone increasing. -/
theorem hypergeom_ratio_monotone {a₁ a₂ b₁ b₂ c₁ c₂ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hcond : (a₂ ≤ a₁ ∧ b₂ ≤ b₁ ∧ c₁ ≤ c₂) ∨
      (a₂ + b₂ ≤ a₁ + b₁ ∧ c₁ ≤ c₂ ∧ a₂ ≤ a₁ ∧ a₁ ≤ b₁ ∧ b₁ ≤ b₂) ∨
      (a₂ + b₂ ≤ a₁ + b₁ ∧ c₁ ≤ c₂ ∧ a₂ * b₂ ≤ a₁ * b₁)) :
    Monotone (fun n : ℕ ↦
      ordinaryHypergeometricCoefficient a₁ b₁ c₁ n /
        ordinaryHypergeometricCoefficient a₂ b₂ c₂ n) := by
  have hcond3 : a₂ + b₂ ≤ a₁ + b₁ ∧ c₁ ≤ c₂ ∧ a₂ * b₂ ≤ a₁ * b₁ := by
    rcases hcond with ⟨ha, hb, hc⟩ | ⟨hsum, hc, ha, hab, hb⟩ | h3
    · exact ⟨by linarith, hc, mul_le_mul ha hb hb₂.le ha₁.le⟩
    · refine ⟨hsum, hc, ?_⟩
      have hid : a₁ * b₁ - a₂ * b₂ =
          (a₁ - a₂) * (b₁ - a₂) + a₂ * ((a₁ + b₁) - (a₂ + b₂)) := by ring
      have h1 : 0 ≤ (a₁ - a₂) * (b₁ - a₂) := mul_nonneg (by linarith) (by linarith)
      have h2 : 0 ≤ a₂ * ((a₁ + b₁) - (a₂ + b₂)) := mul_nonneg ha₂.le (by linarith)
      linarith
    · exact h3
  obtain ⟨hsum, hc, hprod⟩ := hcond3
  refine hypergeom_ratio_monotone_of_poly ha₁ ha₂ hb₁ hb₂ hc₁ hc₂ fun n ↦ ?_
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hab_le : (a₂ + n) * (b₂ + n) ≤ (a₁ + n) * (b₁ + n) := by nlinarith
  have hab_nonneg : 0 ≤ (a₂ + n) * (b₂ + n) := by positivity
  exact mul_le_mul hab_le (by linarith) (by positivity) (le_trans hab_nonneg hab_le)

/-- Antitonicity of the coefficient ratio of two Gaussian hypergeometric series under the
index-swapped parameter bounds: for positive parameters $a_1, a_2, b_1, b_2, c_1, c_2$, if
$a_1 \le a_2, b_1 \le b_2, c_2 \le c_1$, or
$a_1 + b_1 \le a_2 + b_2, c_2 \le c_1, a_1 \le a_2 \le b_2 \le b_1$, or
$a_1 + b_1 \le a_2 + b_2, c_2 \le c_1, a_1 b_1 \le a_2 b_2$, then the coefficient ratio
$n \mapsto r_n / s_n$ is monotone decreasing. -/
theorem hypergeom_ratio_antitone {a₁ a₂ b₁ b₂ c₁ c₂ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hcond : (a₁ ≤ a₂ ∧ b₁ ≤ b₂ ∧ c₂ ≤ c₁) ∨
      (a₁ + b₁ ≤ a₂ + b₂ ∧ c₂ ≤ c₁ ∧ a₁ ≤ a₂ ∧ a₂ ≤ b₂ ∧ b₂ ≤ b₁) ∨
      (a₁ + b₁ ≤ a₂ + b₂ ∧ c₂ ≤ c₁ ∧ a₁ * b₁ ≤ a₂ * b₂)) :
    Antitone (fun n : ℕ ↦
      ordinaryHypergeometricCoefficient a₁ b₁ c₁ n /
        ordinaryHypergeometricCoefficient a₂ b₂ c₂ n) := by
  have hmono := hypergeom_ratio_monotone ha₂ ha₁ hb₂ hb₁ hc₂ hc₁ hcond
  intro m n hmn
  have hpos_m :
      0 < ordinaryHypergeometricCoefficient a₂ b₂ c₂ m /
        ordinaryHypergeometricCoefficient a₁ b₁ c₁ m :=
    div_pos (ordinaryHypergeometricCoefficient_pos ha₂ hb₂ hc₂ m)
      (ordinaryHypergeometricCoefficient_pos ha₁ hb₁ hc₁ m)
  have hinv := inv_anti₀ hpos_m (hmono hmn)
  simpa only [inv_div] using hinv

/-- **Theorem 4.2** (label: `hyper4`, `main.tex:736-749`): monotonicity of the quotient of two
Gaussian hypergeometric functions (increasing case): for positive parameters
$a_1, a_2, b_1, b_2, c_1, c_2$ satisfying one of the three parameter bounds, the quotient
$x \mapsto {}_2F_1(a_1, b_1; c_1; x) / {}_2F_1(a_2, b_2; c_2; x)$ is increasing on $(0, 1)$. -/
theorem hypergeom_quot_monotoneOn {a₁ a₂ b₁ b₂ c₁ c₂ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hcond : (a₂ ≤ a₁ ∧ b₂ ≤ b₁ ∧ c₁ ≤ c₂) ∨
      (a₂ + b₂ ≤ a₁ + b₁ ∧ c₁ ≤ c₂ ∧ a₂ ≤ a₁ ∧ a₁ ≤ b₁ ∧ b₁ ≤ b₂) ∨
      (a₂ + b₂ ≤ a₁ + b₁ ∧ c₁ ≤ c₂ ∧ a₂ * b₂ ≤ a₁ * b₁)) :
    MonotoneOn (fun x : ℝ ↦ ₂F₁ a₁ b₁ c₁ x / ₂F₁ a₂ b₂ c₂ x) (Set.Ioo 0 1) := by
  rw [hypergeom_tsum_quot_eq]
  exact biernacki_krzyz_monotoneOn
    (fun _ hx ↦ summable_hypergeomSeries_mul_pow ha₁ hb₁ hc₁ hx)
    (fun _ hx ↦ summable_hypergeomSeries_mul_pow ha₂ hb₂ hc₂ hx)
    (ordinaryHypergeometricCoefficient_pos ha₂ hb₂ hc₂)
    (hypergeom_ratio_monotone ha₁ ha₂ hb₁ hb₂ hc₁ hc₂ hcond)

/-- **Theorem 4.2** (label: `hyper4`, `main.tex:736-749`): monotonicity of the quotient of two
Gaussian hypergeometric functions (repaired decreasing case): for positive parameters
$a_1, a_2, b_1, b_2, c_1, c_2$ satisfying one of the index-swapped parameter bounds, the quotient
$x \mapsto {}_2F_1(a_1, b_1; c_1; x) / {}_2F_1(a_2, b_2; c_2; x)$ is decreasing on $(0, 1)$. -/
theorem hypergeom_quot_antitoneOn {a₁ a₂ b₁ b₂ c₁ c₂ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hcond : (a₁ ≤ a₂ ∧ b₁ ≤ b₂ ∧ c₂ ≤ c₁) ∨
      (a₁ + b₁ ≤ a₂ + b₂ ∧ c₂ ≤ c₁ ∧ a₁ ≤ a₂ ∧ a₂ ≤ b₂ ∧ b₂ ≤ b₁) ∨
      (a₁ + b₁ ≤ a₂ + b₂ ∧ c₂ ≤ c₁ ∧ a₁ * b₁ ≤ a₂ * b₂)) :
    AntitoneOn (fun x : ℝ ↦ ₂F₁ a₁ b₁ c₁ x / ₂F₁ a₂ b₂ c₂ x) (Set.Ioo 0 1) := by
  rw [hypergeom_tsum_quot_eq]
  exact biernacki_krzyz_antitoneOn
    (fun _ hx ↦ summable_hypergeomSeries_mul_pow ha₁ hb₁ hc₁ hx)
    (fun _ hx ↦ summable_hypergeomSeries_mul_pow ha₂ hb₂ hc₂ hx)
    (ordinaryHypergeometricCoefficient_pos ha₂ hb₂ hc₂)
    (hypergeom_ratio_antitone ha₁ ha₂ hb₁ hb₂ hc₁ hc₂ hcond)

/-- Counterexample refuting the literal inequality reversal of the second parameter condition in
the decreasing hypergeometric quotient claim: at $(a_1, b_1, c_1) = (3, 2, 6)$ and
$(a_2, b_2, c_2) = (4, 1, 6)$, all positivity bounds and literally reversed inequalities
$a_1 + b_1 \le a_2 + b_2$, $c_2 \le c_1$, $b_2 \le b_1 \le a_1 \le a_2$ hold, yet the quotient
$x \mapsto {}_2F_1(3, 2; 6; x) / {}_2F_1(4, 1; 6; x)$ is strictly increasing on $(0, 1)$ and hence
not antitone. -/
theorem hypergeom_quot_antitoneOn_cond2_erratum_counterexample :
    (0 : ℝ) < 3 ∧ (0 : ℝ) < 4 ∧ (0 : ℝ) < 2 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 6 ∧
      (3 : ℝ) + 2 ≤ 4 + 1 ∧ (6 : ℝ) ≤ 6 ∧ (1 : ℝ) ≤ 2 ∧ (2 : ℝ) ≤ 3 ∧ (3 : ℝ) ≤ 4 ∧
      StrictMonoOn (fun x : ℝ ↦ ₂F₁ (3 : ℝ) 2 6 x / ₂F₁ (4 : ℝ) 1 6 x) (Set.Ioo 0 1) ∧
      ¬ AntitoneOn (fun x : ℝ ↦ ₂F₁ (3 : ℝ) 2 6 x / ₂F₁ (4 : ℝ) 1 6 x) (Set.Ioo 0 1) := by
  have hstrict_ratio :
      StrictMono (fun n : ℕ ↦
        ordinaryHypergeometricCoefficient (3 : ℝ) 2 6 n /
          ordinaryHypergeometricCoefficient (4 : ℝ) 1 6 n) := by
    refine hypergeom_ratio_strictMono_of_poly (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) fun n ↦ ?_
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  have hstrict :
      StrictMonoOn (fun x : ℝ ↦ ₂F₁ (3 : ℝ) 2 6 x / ₂F₁ (4 : ℝ) 1 6 x) (Set.Ioo 0 1) := by
    rw [hypergeom_tsum_quot_eq]
    exact Real.strictMonoOn_tsum_pow_div_of_strictMono
      (fun _ hx ↦ summable_hypergeomSeries_mul_pow (by norm_num) (by norm_num) (by norm_num) hx)
      (fun _ hx ↦ summable_hypergeomSeries_mul_pow (by norm_num) (by norm_num) (by norm_num) hx)
      (ordinaryHypergeometricCoefficient_pos (by norm_num) (by norm_num) (by norm_num))
      hstrict_ratio
  have hnot_anti :
      ¬ AntitoneOn (fun x : ℝ ↦ ₂F₁ (3 : ℝ) 2 6 x / ₂F₁ (4 : ℝ) 1 6 x) (Set.Ioo 0 1) := by
    intro hanti
    have hx : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by constructor <;> norm_num
    have hy : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by constructor <;> norm_num
    have hlt := hstrict hx hy (by norm_num)
    have hle := hanti hx hy (by norm_num)
    exact not_le_of_gt hlt hle
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, hstrict, hnot_anti⟩

/-! ### Jurkat's Log-Convex Quotient-Sign Theorem (Theorem 4.4) -/

private lemma coeff_mul_nonneg {f g : PowerSeries ℝ}
    (hf : ∀ m : ℕ, 0 ≤ PowerSeries.coeff m f) (hg : ∀ m : ℕ, 0 ≤ PowerSeries.coeff m g)
    (n : ℕ) : 0 ≤ PowerSeries.coeff n (f * g) := by
  rw [PowerSeries.coeff_mul]
  exact Finset.sum_nonneg fun p _ ↦ mul_nonneg (hf p.1) (hg p.2)

private lemma coeff_prod_nonneg {ι : Type*} (s : Finset ι) (f : ι → PowerSeries ℝ)
    (hf : ∀ i ∈ s, ∀ m : ℕ, 0 ≤ PowerSeries.coeff m (f i)) :
    ∀ m : ℕ, 0 ≤ PowerSeries.coeff m (∏ i ∈ s, f i) := by
  refine Finset.prod_induction f (fun p : PowerSeries ℝ ↦ ∀ m : ℕ, 0 ≤ PowerSeries.coeff m p)
    (fun _ _ hp hq m ↦ coeff_mul_nonneg hp hq m) ?_ hf
  intro m
  rw [PowerSeries.coeff_one]
  split_ifs <;> norm_num

private lemma coeff_mul_eq_of_eq_le {f₁ f₂ h : PowerSeries ℝ} {n : ℕ}
    (heq : ∀ m ≤ n, PowerSeries.coeff m f₁ = PowerSeries.coeff m f₂) :
    PowerSeries.coeff n (f₁ * h) = PowerSeries.coeff n (f₂ * h) := by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [Finset.mem_antidiagonal] at hp
  rw [heq p.1 (by omega)]

private lemma sum_Icc_sub_pred (c : ℕ → ℝ) (m : ℕ) :
    c 0 + ∑ j ∈ Finset.Icc 1 m, (c j - c (j - 1)) = c m := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
    simp only [Nat.add_sub_cancel]
    linarith

/-- **Theorem 4.4: Jurkat's log-convex quotient-sign theorem** (increasing ratio,
label: `thjurkat`, `main.tex:793-801`): if $b_n > 0$ for all $n$, $\{b_n\}$ is log-convex, and
$\{a_n / b_n\}$ is increasing, then the formal power series quotient
$(\sum_{n \ge 0} a_n X^n) / (\sum_{n \ge 0} b_n X^n)$ has non-negative coefficients for all
$n \ge 1$. -/
theorem jurkat_logConvex_quotient_nonneg {a b : ℕ → ℝ} (hb_pos : ∀ n : ℕ, 0 < b n)
    (hb_log : Combinatorics.IsLogConvexSeq b) (hmono : Monotone (fun n : ℕ ↦ a n / b n)) :
    ∀ n : ℕ, 1 ≤ n → 0 ≤ PowerSeries.coeff n (PowerSeries.mk a * (PowerSeries.mk b)⁻¹) := by
  let g : ℕ → PowerSeries ℝ := fun k ↦ PowerSeries.mk (fun m ↦ b (m + k))
  let h : ℕ → PowerSeries ℝ := fun k ↦ 1 - PowerSeries.C (b k) * (g k)⁻¹
  have hg_const : ∀ k : ℕ, PowerSeries.constantCoeff (g k) ≠ 0 := fun k ↦ by
    dsimp only [g]
    rw [PowerSeries.constantCoeff_mk, zero_add]
    exact (hb_pos k).ne'
  have hg_mul_inv : ∀ k : ℕ, g k * (g k)⁻¹ = 1 := fun k ↦ by
    rw [mul_comm]
    exact PowerSeries.inv_mul_cancel (g k) (hg_const k)
  have hg_shift : ∀ k : ℕ, g k = PowerSeries.C (b k) + PowerSeries.X * g (k + 1) := by
    intro k
    ext m
    rw [map_add, PowerSeries.coeff_C]
    cases m with
    | zero =>
      simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
        PowerSeries.constantCoeff_X, zero_mul, g, PowerSeries.constantCoeff_mk, zero_add,
        ite_true, add_zero]
    | succ r =>
      rw [PowerSeries.coeff_succ_X_mul]
      simp only [g, PowerSeries.coeff_mk, Nat.succ_ne_zero, ite_false, zero_add,
        show r + 1 + k = r + (k + 1) by omega]
  have hh_eq : ∀ k : ℕ, PowerSeries.X * g (k + 1) * (g k)⁻¹ = h k := by
    intro k
    have hmul := congrArg (fun p : PowerSeries ℝ ↦ p * (g k)⁻¹) (hg_shift k)
    rw [hg_mul_inv k, add_mul] at hmul
    dsimp only [h]
    exact eq_sub_of_add_eq' hmul.symm
  have hh_nonneg : ∀ k m : ℕ, 0 ≤ PowerSeries.coeff m (h k) := by
    intro k m
    dsimp only [h]
    rw [map_sub, PowerSeries.coeff_one, PowerSeries.coeff_C_mul]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp only [ite_true, coeff_inv_zero_eq, g, PowerSeries.constantCoeff_mk, zero_add,
        mul_inv_cancel₀ (hb_pos k).ne', sub_self, le_refl]
    · have hm0 : m ≠ 0 := by omega
      simp only [hm0, ite_false, zero_sub]
      have hkaluza := (kaluza_sign_criterion (fun r ↦ hb_pos (r + k)) (hb_log.shift k)).2.2.1 m hm
      exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (hb_pos k).le hkaluza)
  have hprod_eq : ∀ j : ℕ, PowerSeries.X ^ j * g j * (g 0)⁻¹ = ∏ k ∈ Finset.range j, h k := by
    intro j
    induction j with
    | zero =>
      simp only [pow_zero, one_mul, Finset.range_zero, Finset.prod_empty, hg_mul_inv 0]
    | succ j ih =>
      rw [Finset.prod_range_succ, ← ih, ← hh_eq j]
      calc
        PowerSeries.X ^ (j + 1) * g (j + 1) * (g 0)⁻¹
            = PowerSeries.X ^ j * PowerSeries.X * (1 * g (j + 1)) * (g 0)⁻¹ := by
              rw [pow_succ, one_mul]
        _ = PowerSeries.X ^ j * PowerSeries.X * ((g j * (g j)⁻¹) * g (j + 1)) * (g 0)⁻¹ := by
              rw [hg_mul_inv j]
        _ = PowerSeries.X ^ j * g j * (g 0)⁻¹ * (PowerSeries.X * g (j + 1) * (g j)⁻¹) := by
              ring
  have hP_nonneg : ∀ j m : ℕ, 0 ≤ PowerSeries.coeff m (PowerSeries.X ^ j * g j * (g 0)⁻¹) := by
    intro j
    rw [hprod_eq j]
    exact coeff_prod_nonneg (Finset.range j) h fun k _ m ↦ hh_nonneg k m
  intro n hn
  let c : ℕ → ℝ := fun k ↦ a k / b k
  let d : ℕ → ℝ := fun j ↦ c j - c (j - 1)
  have hd_nonneg : ∀ j : ℕ, 0 ≤ d j := fun j ↦
    sub_nonneg.mpr (hmono (Nat.sub_le j 1))
  let F : PowerSeries ℝ :=
    PowerSeries.C (c 0) * g 0 +
      ∑ j ∈ Finset.Icc 1 n, PowerSeries.C (d j) * (PowerSeries.X ^ j * g j)
  have hF_coeff : ∀ m ≤ n, PowerSeries.coeff m (PowerSeries.mk a) = PowerSeries.coeff m F := by
    intro m hm
    dsimp only [F]
    rw [map_add, PowerSeries.coeff_C_mul, map_sum, PowerSeries.coeff_mk]
    have hg0m : PowerSeries.coeff m (g 0) = b m := by
      simp only [g, PowerSeries.coeff_mk, add_zero]
    rw [hg0m]
    have hterm :
        ∀ j ∈ Finset.Icc 1 n,
          PowerSeries.coeff m (PowerSeries.C (d j) * (PowerSeries.X ^ j * g j)) =
            if j ≤ m then d j * b m else 0 := by
      intro j _
      rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
      split_ifs with hjm
      · simp only [g, PowerSeries.coeff_mk, Nat.sub_add_cancel hjm]
      · rw [mul_zero]
    rw [Finset.sum_congr rfl hterm]
    have hsub : Finset.Icc 1 m ⊆ Finset.Icc 1 n := Finset.Icc_subset_Icc_right hm
    have hsum_eq :
        ∑ j ∈ Finset.Icc 1 n, (if j ≤ m then d j * b m else 0) =
          ∑ j ∈ Finset.Icc 1 m, (if j ≤ m then d j * b m else 0) := by
      symm
      refine Finset.sum_subset hsub ?_
      intro j hj hnot
      rw [Finset.mem_Icc] at hj hnot
      have hgt : ¬ j ≤ m := by omega
      exact ite_eq_right_iff.mpr (fun hle ↦ (hgt hle).elim)
    have hsum_Icc :
        ∑ j ∈ Finset.Icc 1 m, (if j ≤ m then d j * b m else 0) =
          ∑ j ∈ Finset.Icc 1 m, d j * b m := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_Icc] at hj
      exact ite_eq_left_iff.mpr (fun hnot ↦ (hnot hj.2).elim)
    rw [hsum_eq, hsum_Icc, ← Finset.sum_mul, ← add_mul, sum_Icc_sub_pred c m]
    dsimp only [c]
    exact (div_mul_cancel₀ (a m) (hb_pos m).ne').symm
  have hmul_eq :
      PowerSeries.coeff n (PowerSeries.mk a * (PowerSeries.mk b)⁻¹) =
        PowerSeries.coeff n (F * (g 0)⁻¹) :=
    coeff_mul_eq_of_eq_le hF_coeff
  rw [hmul_eq]
  have hF_inv :
      F * (g 0)⁻¹ =
        PowerSeries.C (c 0) +
          ∑ j ∈ Finset.Icc 1 n, PowerSeries.C (d j) * (PowerSeries.X ^ j * g j * (g 0)⁻¹) := by
    dsimp only [F]
    rw [add_mul, mul_assoc, hg_mul_inv 0, mul_one, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hF_inv, map_add, PowerSeries.coeff_C, ite_eq_right_iff.mpr (fun h0 ↦ by omega), zero_add,
    map_sum]
  refine Finset.sum_nonneg fun j _ ↦ ?_
  rw [PowerSeries.coeff_C_mul]
  exact mul_nonneg (hd_nonneg j) (hP_nonneg j n)

/-- **Theorem 4.4: Jurkat's log-convex quotient-sign theorem** (decreasing ratio,
label: `thjurkat`, `main.tex:793-801`): if $b_n > 0$ for all $n$, $\{b_n\}$ is log-convex, and
$\{a_n / b_n\}$ is decreasing, then the formal power series quotient
$(\sum_{n \ge 0} a_n X^n) / (\sum_{n \ge 0} b_n X^n)$ has non-positive coefficients for all
$n \ge 1$. -/
theorem jurkat_logConvex_quotient_nonpos {a b : ℕ → ℝ} (hb_pos : ∀ n : ℕ, 0 < b n)
    (hb_log : Combinatorics.IsLogConvexSeq b) (hanti : Antitone (fun n : ℕ ↦ a n / b n)) :
    ∀ n : ℕ, 1 ≤ n → PowerSeries.coeff n (PowerSeries.mk a * (PowerSeries.mk b)⁻¹) ≤ 0 := by
  have hmono : Monotone (fun n : ℕ ↦ (-a n) / b n) := by
    intro m n hmn
    simp only [neg_div, neg_le_neg_iff]
    exact hanti hmn
  have hmk_neg : PowerSeries.mk (fun n ↦ -a n) = -PowerSeries.mk a := by
    ext m
    rw [PowerSeries.coeff_mk, map_neg, PowerSeries.coeff_mk]
  intro n hn
  have hnonneg := jurkat_logConvex_quotient_nonneg hb_pos hb_log hmono n hn
  rw [hmk_neg, neg_mul, map_neg, neg_nonneg] at hnonneg
  exact hnonneg

/-! ### Coefficient Signs of Hypergeometric Quotients -/

private lemma coeff_hypergeomSeries_quot_one (a₁ a₂ b₁ b₂ c₁ c₂ : ℝ) :
    PowerSeries.coeff 1 (hypergeomSeries a₁ b₁ c₁ * (hypergeomSeries a₂ b₂ c₂)⁻¹) =
      a₁ * b₁ / c₁ - a₂ * b₂ / c₂ := by
  have hconst : PowerSeries.constantCoeff (hypergeomSeries a₂ b₂ c₂) ≠ 0 := by
    rw [constantCoeff_hypergeomSeries]
    exact one_ne_zero
  rw [coeff_div_recurrence _ _ hconst 1, Finset.range_one, Finset.sum_singleton, Nat.sub_zero,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, PowerSeries.constantCoeff_inv,
    constantCoeff_hypergeomSeries, constantCoeff_hypergeomSeries, inv_one, mul_one, one_mul,
    div_one, coeff_hypergeomSeries_one, coeff_hypergeomSeries_one]

/-- **Theorem 4.5** (`main.tex:811-822`): non-negativity of quotient coefficients of two Gaussian
hypergeometric series: under positive parameters $a_1, a_2, b_1, b_2, c_1, c_2$, one of the three
increasing-ratio parameter bounds, together with
$2 a_2 b_2 (c_2 + 1) \le (a_2 + 1)(b_2 + 1) c_2$ and $a_2 + b_2 - 1 \le c_2$, every degree
$n \ge 1$ coefficient of ${}_2F_1(a_1, b_1; c_1; X) / {}_2F_1(a_2, b_2; c_2; X)$ is non-negative. -/
theorem hypergeom_quot_coeff_nonneg {a₁ a₂ b₁ b₂ c₁ c₂ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hcond : (a₂ ≤ a₁ ∧ b₂ ≤ b₁ ∧ c₁ ≤ c₂) ∨
      (a₂ + b₂ ≤ a₁ + b₁ ∧ c₁ ≤ c₂ ∧ a₂ ≤ a₁ ∧ a₁ ≤ b₁ ∧ b₁ ≤ b₂) ∨
      (a₂ + b₂ ≤ a₁ + b₁ ∧ c₁ ≤ c₂ ∧ a₂ * b₂ ≤ a₁ * b₁))
    (h1 : 2 * a₂ * b₂ * (c₂ + 1) ≤ (a₂ + 1) * (b₂ + 1) * c₂) (h2 : a₂ + b₂ - 1 ≤ c₂) :
    ∀ n : ℕ, 1 ≤ n →
      0 ≤ PowerSeries.coeff n (hypergeomSeries a₁ b₁ c₁ * (hypergeomSeries a₂ b₂ c₂)⁻¹) := by
  have hlog := hypergeom_logConvex_and_kaluza ha₂ hb₂ hc₂ h1 h2
  have hmono := hypergeom_ratio_monotone ha₁ ha₂ hb₁ hb₂ hc₁ hc₂ hcond
  rw [hypergeomSeries_def, hypergeomSeries_def]
  exact jurkat_logConvex_quotient_nonneg hlog.1 hlog.2.1 hmono

/-- **Theorem 4.5** (`main.tex:811-822`): non-positivity of quotient coefficients of two Gaussian
hypergeometric series (repaired index-swapped conditions): under positive parameters
$a_1, a_2, b_1, b_2, c_1, c_2$, one of the three index-swapped parameter bounds, together with
$2 a_2 b_2 (c_2 + 1) \le (a_2 + 1)(b_2 + 1) c_2$ and $a_2 + b_2 - 1 \le c_2$, every degree
$n \ge 1$ coefficient of ${}_2F_1(a_1, b_1; c_1; X) / {}_2F_1(a_2, b_2; c_2; X)$ is non-positive. -/
theorem hypergeom_quot_coeff_nonpos {a₁ a₂ b₁ b₂ c₁ c₂ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hcond : (a₁ ≤ a₂ ∧ b₁ ≤ b₂ ∧ c₂ ≤ c₁) ∨
      (a₁ + b₁ ≤ a₂ + b₂ ∧ c₂ ≤ c₁ ∧ a₁ ≤ a₂ ∧ a₂ ≤ b₂ ∧ b₂ ≤ b₁) ∨
      (a₁ + b₁ ≤ a₂ + b₂ ∧ c₂ ≤ c₁ ∧ a₁ * b₁ ≤ a₂ * b₂))
    (h1 : 2 * a₂ * b₂ * (c₂ + 1) ≤ (a₂ + 1) * (b₂ + 1) * c₂) (h2 : a₂ + b₂ - 1 ≤ c₂) :
    ∀ n : ℕ, 1 ≤ n →
      PowerSeries.coeff n (hypergeomSeries a₁ b₁ c₁ * (hypergeomSeries a₂ b₂ c₂)⁻¹) ≤ 0 := by
  have hlog := hypergeom_logConvex_and_kaluza ha₂ hb₂ hc₂ h1 h2
  have hanti := hypergeom_ratio_antitone ha₁ ha₂ hb₁ hb₂ hc₁ hc₂ hcond
  rw [hypergeomSeries_def, hypergeomSeries_def]
  exact jurkat_logConvex_quotient_nonpos hlog.1 hlog.2.1 hanti

/-- Counterexample refuting the literal inequality reversal of the second parameter condition in
the non-positive hypergeometric quotient-coefficient claim: at $(a_1, b_1, c_1) = (3, 2, 6)$ and
$(a_2, b_2, c_2) = (4, 1, 6)$, all positivity bounds, literal reversed inequalities
$a_1 + b_1 \le a_2 + b_2$, $c_2 \le c_1$, $b_2 \le b_1 \le a_1 \le a_2$, and the denominator
log-convexity conditions hold, yet the degree-1 quotient coefficient equals $1 / 3 > 0$. -/
theorem hypergeom_quot_coeff_nonpos_cond2_erratum_counterexample :
    (0 : ℝ) < 3 ∧ (0 : ℝ) < 4 ∧ (0 : ℝ) < 2 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 6 ∧
      (3 : ℝ) + 2 ≤ 4 + 1 ∧ (6 : ℝ) ≤ 6 ∧ (1 : ℝ) ≤ 2 ∧ (2 : ℝ) ≤ 3 ∧ (3 : ℝ) ≤ 4 ∧
      2 * (4 : ℝ) * 1 * (6 + 1) ≤ (4 + 1) * (1 + 1) * 6 ∧ (4 : ℝ) + 1 - 1 ≤ 6 ∧
      PowerSeries.coeff 1 (hypergeomSeries 3 2 6 * (hypergeomSeries 4 1 6)⁻¹) = 1 / 3 ∧
      ¬ (∀ n : ℕ, 1 ≤ n →
        PowerSeries.coeff n (hypergeomSeries 3 2 6 * (hypergeomSeries 4 1 6)⁻¹) ≤ 0) := by
  have hq1 :
      PowerSeries.coeff 1 (hypergeomSeries 3 2 6 * (hypergeomSeries 4 1 6)⁻¹) = 1 / 3 := by
    rw [coeff_hypergeomSeries_quot_one]
    norm_num
  have hnot :
      ¬ (∀ n : ℕ, 1 ≤ n →
        PowerSeries.coeff n (hypergeomSeries 3 2 6 * (hypergeomSeries 4 1 6)⁻¹) ≤ 0) := by
    intro hall
    have hle := hall 1 le_rfl
    rw [hq1] at hle
    norm_num at hle
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, hq1, hnot⟩

/-- Joint non-vacuity intended-domain witnesses for both signs of hypergeometric quotient
coefficients: `(2, 3, 6) / (1, 4, 6)` satisfies the second increasing-ratio parameter condition and
the denominator log-convexity bounds with degree-1 quotient coefficient `1 / 3`, and
`(1/2, 5/2, 3) / (1, 2, 3)` satisfies the index-swapped second parameter condition and the
denominator log-convexity bounds with degree-1 quotient coefficient `-1 / 4`. -/
theorem hypergeom_quot_coeff_witness :
    ((0 : ℝ) < 2 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 3 ∧ (0 : ℝ) < 4 ∧ (0 : ℝ) < 6 ∧
      (1 : ℝ) + 4 ≤ 2 + 3 ∧ (6 : ℝ) ≤ 6 ∧ (1 : ℝ) ≤ 2 ∧ (2 : ℝ) ≤ 3 ∧ (3 : ℝ) ≤ 4 ∧
      2 * (1 : ℝ) * 4 * (6 + 1) ≤ (1 + 1) * (4 + 1) * 6 ∧ (1 : ℝ) + 4 - 1 ≤ 6 ∧
      PowerSeries.coeff 1 (hypergeomSeries 2 3 6 * (hypergeomSeries 1 4 6)⁻¹) = 1 / 3 ∧
      ∀ n : ℕ, 1 ≤ n →
        0 ≤ PowerSeries.coeff n (hypergeomSeries 2 3 6 * (hypergeomSeries 1 4 6)⁻¹)) ∧
    ((0 : ℝ) < (1 / 2 : ℝ) ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < (5 / 2 : ℝ) ∧ (0 : ℝ) < 2 ∧ (0 : ℝ) < 3 ∧
      (1 / 2 : ℝ) + 5 / 2 ≤ 1 + 2 ∧ (3 : ℝ) ≤ 3 ∧
      (1 / 2 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 2 ∧ (2 : ℝ) ≤ 5 / 2 ∧
      2 * (1 : ℝ) * 2 * (3 + 1) ≤ (1 + 1) * (2 + 1) * 3 ∧ (1 : ℝ) + 2 - 1 ≤ 3 ∧
      PowerSeries.coeff 1
        (hypergeomSeries (1 / 2) (5 / 2) 3 * (hypergeomSeries 1 2 3)⁻¹) = -1 / 4 ∧
      ∀ n : ℕ, 1 ≤ n →
        PowerSeries.coeff n
          (hypergeomSeries (1 / 2) (5 / 2) 3 * (hypergeomSeries 1 2 3)⁻¹) ≤ 0) := by
  have hpos_q1 :
      PowerSeries.coeff 1 (hypergeomSeries 2 3 6 * (hypergeomSeries 1 4 6)⁻¹) = 1 / 3 := by
    rw [coeff_hypergeomSeries_quot_one]
    norm_num
  have hpos_all :=
    hypergeom_quot_coeff_nonneg (a₁ := 2) (a₂ := 1) (b₁ := 3) (b₂ := 4) (c₁ := 6) (c₂ := 6)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (Or.inr (Or.inl ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩))
      (by norm_num) (by norm_num)
  have hneg_q1 :
      PowerSeries.coeff 1
        (hypergeomSeries (1 / 2) (5 / 2) 3 * (hypergeomSeries 1 2 3)⁻¹) = -1 / 4 := by
    rw [coeff_hypergeomSeries_quot_one]
    norm_num
  have hneg_all :=
    hypergeom_quot_coeff_nonpos (a₁ := 1 / 2) (a₂ := 1) (b₁ := 5 / 2) (b₂ := 2) (c₁ := 3) (c₂ := 3)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (Or.inr (Or.inl ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩))
      (by norm_num) (by norm_num)
  exact ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, hpos_q1, hpos_all⟩,
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, hneg_q1, hneg_all⟩⟩

end Papers.arxiv_1010_5337
