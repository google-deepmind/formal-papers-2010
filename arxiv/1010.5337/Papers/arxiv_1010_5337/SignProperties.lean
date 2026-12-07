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

public import PaperLib.Combinatorics.Analytic.GeneratingSeries
public import Papers.arxiv_1010_5337.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Sign Properties of Reciprocal Power Series and Log-Convex Convolutions (Section 2)

This module formalizes Section 2 of Baricz–Vesti–Vuorinen (`arXiv:1010.5337`), including:

- **Proposition 2.2**: sign alternation between the reciprocals of even power series
  $\sum_{n \ge 0} a_n x^{2n}$ and alternating even power series
  $\sum_{n \ge 0} (-1)^n a_n x^{2n}$ (`evenPowerSeries`, `altEvenPowerSeries`,
  `evenSeries_inv_alt_sign`).
- **Example 2.1**: explicit initial coefficients through degree $10$ for the reciprocals of
  $\cosh x$, $\cos x$, $\sinh(x)/x$, and $\sin(x)/x$ (`coshSeries`, `cosSeries`,
  `sinhDivXSeries`, `sinDivXSeries`).
- **Proposition 2.3** and unimodality remark: monotonicity/V-shape classification of positive
  log-convex sequences (`logConvex_classification`) and unimodality of positive log-concave
  sequences (`logConcave_unimodal`, `logConcave_unimodal_edge_cases`).
- **Log-convexity closure and term-by-term integration**: positive scalar multiples, sums,
  products, and term-by-term integration $a_n / (n + 1)$ (`isLogConvexSeq_smul`,
  `isLogConvexSeq_add`, `isLogConvexSeq_mul`, `isLogConvexSeq_termwiseIntegral`).
- **Davenport–Pólya (1949) convolutions and Theorem 2.11**: log-convexity of binomial and
  Davenport–Pólya convolutions (`binomialConvSeq`, `davenportPolyaSeq`,
  `isLogConvexSeq_binomialConvSeq`, `isLogConvexSeq_davenportPolyaSeq`) and closure of Kaluza's
  sign property under six operations (`kaluza_closure_operations`).

## Source correspondence

- `main.tex` (`arXiv:1010.5337`), Section 2:
  - Example 2.1 (L258–295): `coshSeries`, `cosSeries`, `sinhDivXSeries`, `sinDivXSeries`,
    `coeff_coshSeries_inv_le_ten`, `coeff_cosSeries_inv_le_ten`,
    `coeff_sinhDivXSeries_inv_le_ten`, `coeff_sinDivXSeries_inv_le_ten`.
  - Proposition 2.2 (L300–329): `evenPowerSeries`, `altEvenPowerSeries`,
    `evenSeries_inv_alt_sign`.
  - Proposition 2.3 (L336–371) and unimodality remark (L373–380): `logConvex_classification`,
    `logConcave_unimodal`, `logConcave_unimodal_edge_cases`.
  - Closure properties and term-by-term integration (L410–419): `isLogConvexSeq_smul`,
    `isLogConvexSeq_add`, `isLogConvexSeq_mul`, `isLogConvexSeq_termwiseIntegral`.
  - Davenport–Pólya convolutions and Theorem 2.11 (L507–537): `binomialConvSeq`,
    `davenportPolyaSeq`, `isLogConvexSeq_binomialConvSeq`, `isLogConvexSeq_davenportPolyaSeq`,
    `kaluza_closure_operations`.

## Formalization notes

- In the prose unimodality remark after Proposition 2.3 (`main.tex` L373–380), the paper omits
  positivity and defines unimodality via a finite index $k > 0$ with
  $a_0 \le \dots \le a_k \ge a_{k+1} \ge \dots$. `logConcave_unimodal` adds the necessary
  positivity hypothesis `∀ n, 0 < a n`, includes the monotone non-decreasing branch `Monotone a`
  (needed for e.g. $2^n$), and allows `k = 0` (needed for strictly decreasing sequences such as
  $2^{-n}$), as witnessed by `logConcave_unimodal_edge_cases`.
-/

public section

namespace Papers.arxiv_1010_5337

open PaperLib

/-! ### Even and Alternating Even Power Series (Proposition 2.2) -/

/-- The even formal power series $\sum_{n \ge 0} a_n X^{2n}$ associated with `a : ℕ → ℝ`. -/
noncomputable def evenPowerSeries (a : ℕ → ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun m ↦ if Even m then a (m / 2) else 0

/-- Definitional equation for `evenPowerSeries`. -/
lemma evenPowerSeries_def (a : ℕ → ℝ) :
    evenPowerSeries a = PowerSeries.mk fun m ↦ if Even m then a (m / 2) else 0 := by
  rfl

@[simp]
lemma coeff_evenPowerSeries (a : ℕ → ℝ) (m : ℕ) :
    PowerSeries.coeff m (evenPowerSeries a) = if Even m then a (m / 2) else 0 := by
  rw [evenPowerSeries_def, PowerSeries.coeff_mk]

/-- Even-degree coefficient of `evenPowerSeries a`. -/
lemma coeff_evenPowerSeries_two_mul (a : ℕ → ℝ) (n : ℕ) :
    PowerSeries.coeff (2 * n) (evenPowerSeries a) = a n := by
  simp

/-- Odd-degree coefficient of `evenPowerSeries a` vanishes. -/
lemma coeff_evenPowerSeries_two_mul_add_one (a : ℕ → ℝ) (n : ℕ) :
    PowerSeries.coeff (2 * n + 1) (evenPowerSeries a) = 0 := by
  simp

@[simp]
lemma constantCoeff_evenPowerSeries (a : ℕ → ℝ) :
    PowerSeries.constantCoeff (evenPowerSeries a) = a 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp

/-- The alternating even formal power series $\sum_{n \ge 0} (-1)^n a_n X^{2n}$ associated with
`a : ℕ → ℝ`. -/
noncomputable def altEvenPowerSeries (a : ℕ → ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun m ↦ if Even m then (-1 : ℝ) ^ (m / 2) * a (m / 2) else 0

/-- Definitional equation for `altEvenPowerSeries`. -/
lemma altEvenPowerSeries_def (a : ℕ → ℝ) :
    altEvenPowerSeries a =
      PowerSeries.mk fun m ↦ if Even m then (-1 : ℝ) ^ (m / 2) * a (m / 2) else 0 := by
  rfl

@[simp]
lemma coeff_altEvenPowerSeries (a : ℕ → ℝ) (m : ℕ) :
    PowerSeries.coeff m (altEvenPowerSeries a) =
      if Even m then (-1 : ℝ) ^ (m / 2) * a (m / 2) else 0 := by
  rw [altEvenPowerSeries_def, PowerSeries.coeff_mk]

/-- Even-degree coefficient of `altEvenPowerSeries a`. -/
lemma coeff_altEvenPowerSeries_two_mul (a : ℕ → ℝ) (n : ℕ) :
    PowerSeries.coeff (2 * n) (altEvenPowerSeries a) = (-1 : ℝ) ^ n * a n := by
  simp

/-- Odd-degree coefficient of `altEvenPowerSeries a` vanishes. -/
lemma coeff_altEvenPowerSeries_two_mul_add_one (a : ℕ → ℝ) (n : ℕ) :
    PowerSeries.coeff (2 * n + 1) (altEvenPowerSeries a) = 0 := by
  simp

@[simp]
lemma constantCoeff_altEvenPowerSeries (a : ℕ → ℝ) :
    PowerSeries.constantCoeff (altEvenPowerSeries a) = a 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp

private lemma coeff_evenPowerSeries_inv_odd (a : ℕ → ℝ) (ha0 : a 0 ≠ 0) :
    ∀ n : ℕ, PowerSeries.coeff (2 * n + 1) (evenPowerSeries a)⁻¹ = 0 := by
  have hconst : PowerSeries.constantCoeff (evenPowerSeries a) ≠ 0 := by
    rw [constantCoeff_evenPowerSeries]
    exact ha0
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [coeff_inv_recurrence (evenPowerSeries a) hconst (by omega), constantCoeff_evenPowerSeries]
    have hsum :
        ∑ k ∈ Finset.Icc 1 (2 * n + 1),
          PowerSeries.coeff k (evenPowerSeries a) *
            PowerSeries.coeff (2 * n + 1 - k) (evenPowerSeries a)⁻¹ = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [Finset.mem_Icc] at hk
      rw [coeff_evenPowerSeries]
      split_ifs with hev
      · obtain ⟨j, rfl⟩ := hev
        have hj_lt : n - j < n := by omega
        have hsub : 2 * n + 1 - (j + j) = 2 * (n - j) + 1 := by omega
        rw [hsub, ih (n - j) hj_lt, mul_zero]
      · rw [zero_mul]
    rw [hsum, neg_zero, zero_div]

/-- **Proposition 2.2** (label: `parillisetpotenssit`, `main.tex:300-308`): for
$f(x) = \sum_{n \ge 0} a_n x^{2n}$ and $g(x) = \sum_{n \ge 0} (-1)^n a_n x^{2n}$ with $a_0 \neq 0$,
both reciprocals $1/f(x)$ and $1/g(x)$ have vanishing odd-degree coefficients, and their even-degree
coefficients satisfy $[x^{2n}] f(x)^{-1} = (-1)^n [x^{2n}] g(x)^{-1}$. -/
theorem evenSeries_inv_alt_sign {a : ℕ → ℝ} (ha0 : a 0 ≠ 0) :
    (∀ n : ℕ, PowerSeries.coeff (2 * n + 1) (evenPowerSeries a)⁻¹ = 0) ∧
      (∀ n : ℕ, PowerSeries.coeff (2 * n + 1) (altEvenPowerSeries a)⁻¹ = 0) ∧
      (∀ n : ℕ, PowerSeries.coeff (2 * n) (evenPowerSeries a)⁻¹ =
        (-1 : ℝ) ^ n * PowerSeries.coeff (2 * n) (altEvenPowerSeries a)⁻¹) := by
  have hodd_even := coeff_evenPowerSeries_inv_odd a ha0
  have hconst_even : PowerSeries.constantCoeff (evenPowerSeries a) ≠ 0 := by
    rw [constantCoeff_evenPowerSeries]
    exact ha0
  have hconst_alt : PowerSeries.constantCoeff (altEvenPowerSeries a) ≠ 0 := by
    rw [constantCoeff_altEvenPowerSeries]
    exact ha0
  let b : ℕ → ℝ := fun m ↦
    if Even m then (-1 : ℝ) ^ (m / 2) * PowerSeries.coeff m (evenPowerSeries a)⁻¹ else 0
  have hmul : PowerSeries.mk b * altEvenPowerSeries a = 1 := by
    ext m
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_one]
    rcases Nat.even_or_odd m with ⟨n, rfl⟩ | ⟨n, rfl⟩
    · have hm_eq : n + n = 2 * n := by omega
      rw [hm_eq]
      have hprod : PowerSeries.coeff (2 * n) ((evenPowerSeries a)⁻¹ * evenPowerSeries a) =
          PowerSeries.coeff (2 * n) (1 : PowerSeries ℝ) := by
        rw [PowerSeries.inv_mul_cancel (evenPowerSeries a) hconst_even]
      rw [PowerSeries.coeff_mul, PowerSeries.coeff_one] at hprod
      have hterm :
          ∑ ij ∈ Finset.antidiagonal (2 * n),
            PowerSeries.coeff ij.1 (PowerSeries.mk b) *
              PowerSeries.coeff ij.2 (altEvenPowerSeries a) =
          (-1 : ℝ) ^ n *
            ∑ ij ∈ Finset.antidiagonal (2 * n),
              PowerSeries.coeff ij.1 (evenPowerSeries a)⁻¹ *
                PowerSeries.coeff ij.2 (evenPowerSeries a) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ij hij ↦ ?_
        rw [Finset.mem_antidiagonal] at hij
        rw [PowerSeries.coeff_mk, coeff_altEvenPowerSeries]
        by_cases hev1 : Even ij.1
        · have hev2 : Even ij.2 := by
            obtain ⟨r, hr⟩ := hev1
            exact ⟨n - r, by omega⟩
          have hdiv : ij.1 / 2 + ij.2 / 2 = n := by
            obtain ⟨r, hr⟩ := hev1
            obtain ⟨s, hs⟩ := hev2
            omega
          simp only [b, hev1, hev2, ↓reduceIte, coeff_evenPowerSeries]
          have hpow : (-1 : ℝ) ^ (ij.1 / 2) * (-1 : ℝ) ^ (ij.2 / 2) = (-1 : ℝ) ^ n := by
            rw [← pow_add, hdiv]
          calc ((-1 : ℝ) ^ (ij.1 / 2) * PowerSeries.coeff ij.1 (evenPowerSeries a)⁻¹) *
                ((-1 : ℝ) ^ (ij.2 / 2) * a (ij.2 / 2))
              = ((-1 : ℝ) ^ (ij.1 / 2) * (-1 : ℝ) ^ (ij.2 / 2)) *
                  (PowerSeries.coeff ij.1 (evenPowerSeries a)⁻¹ * a (ij.2 / 2)) := by ring
            _ = (-1 : ℝ) ^ n *
                  (PowerSeries.coeff ij.1 (evenPowerSeries a)⁻¹ * a (ij.2 / 2)) := by
                rw [hpow]
        · have hev2 : ¬ Even ij.2 := by
            intro ⟨s, hs⟩
            exact hev1 ⟨n - s, by omega⟩
          simp only [b, hev1, hev2, ↓reduceIte, mul_zero, coeff_evenPowerSeries]
      rw [hterm, hprod]
      rcases eq_or_ne n 0 with rfl | hn0
      · simp
      · rw [ite_eq_right (fun h0 ↦ by omega), mul_zero]
    · rw [ite_eq_right (fun h0 ↦ by omega)]
      refine Finset.sum_eq_zero fun ij hij ↦ ?_
      rw [Finset.mem_antidiagonal] at hij
      rw [PowerSeries.coeff_mk, coeff_altEvenPowerSeries]
      by_cases hev1 : Even ij.1
      · have hev2 : ¬ Even ij.2 := by
          obtain ⟨r, hr⟩ := hev1
          intro ⟨s, hs⟩
          omega
        simp [b, hev1, hev2]
      · simp [b, hev1]
  have hinv_alt : (altEvenPowerSeries a)⁻¹ = PowerSeries.mk b :=
    (PowerSeries.inv_eq_iff_mul_eq_one hconst_alt).mpr hmul
  refine ⟨hodd_even, ?_, ?_⟩
  · intro n
    rw [hinv_alt, PowerSeries.coeff_mk]
    simp [b]
  · intro n
    rw [hinv_alt, PowerSeries.coeff_mk]
    simp only [b, even_two, Even.mul_right, ↓reduceIte, Nat.mul_div_right n (by decide : 0 < 2)]
    rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]

/-! ### Reciprocals of Hyperbolic and Trigonometric Series -/

/-- Formal Maclaurin series of $\cosh x = \sum_{n \ge 0} x^{2n} / (2n)!$. -/
noncomputable def coshSeries : PowerSeries ℝ :=
  evenPowerSeries fun n ↦ 1 / ((2 * n).factorial : ℝ)

/-- Definitional equation for `coshSeries`. -/
lemma coshSeries_def :
    coshSeries = evenPowerSeries fun n ↦ 1 / ((2 * n).factorial : ℝ) := by
  rfl

/-- Formal Maclaurin series of $\cos x = \sum_{n \ge 0} (-1)^n x^{2n} / (2n)!$. -/
noncomputable def cosSeries : PowerSeries ℝ :=
  altEvenPowerSeries fun n ↦ 1 / ((2 * n).factorial : ℝ)

/-- Definitional equation for `cosSeries`. -/
lemma cosSeries_def :
    cosSeries = altEvenPowerSeries fun n ↦ 1 / ((2 * n).factorial : ℝ) := by
  rfl

/-- Formal Maclaurin series of $\sinh(x)/x = \sum_{n \ge 0} x^{2n} / (2n + 1)!$. -/
noncomputable def sinhDivXSeries : PowerSeries ℝ :=
  evenPowerSeries fun n ↦ 1 / ((2 * n + 1).factorial : ℝ)

/-- Definitional equation for `sinhDivXSeries`. -/
lemma sinhDivXSeries_def :
    sinhDivXSeries = evenPowerSeries fun n ↦ 1 / ((2 * n + 1).factorial : ℝ) := by
  rfl

/-- Formal Maclaurin series of $\sin(x)/x = \sum_{n \ge 0} (-1)^n x^{2n} / (2n + 1)!$. -/
noncomputable def sinDivXSeries : PowerSeries ℝ :=
  altEvenPowerSeries fun n ↦ 1 / ((2 * n + 1).factorial : ℝ)

/-- Definitional equation for `sinDivXSeries`. -/
lemma sinDivXSeries_def :
    sinDivXSeries = altEvenPowerSeries fun n ↦ 1 / ((2 * n + 1).factorial : ℝ) := by
  rfl

private lemma coeff_evenPowerSeries_inv_even (a : ℕ → ℝ) (ha0 : a 0 ≠ 0) (k : ℕ) :
    PowerSeries.coeff (2 * k) (evenPowerSeries a)⁻¹ =
      ((if k = 0 then (1 : ℝ) else 0) -
        ∑ m ∈ Finset.range k,
          PowerSeries.coeff (2 * m) (evenPowerSeries a)⁻¹ * a (k - m)) / a 0 := by
  have hconst : PowerSeries.constantCoeff (evenPowerSeries a) ≠ 0 := by
    rw [constantCoeff_evenPowerSeries]
    exact ha0
  have hprod := congrArg (PowerSeries.coeff (2 * k))
    (PowerSeries.inv_mul_cancel (evenPowerSeries a) hconst)
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_one,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ PowerSeries.coeff i (evenPowerSeries a)⁻¹ *
        PowerSeries.coeff j (evenPowerSeries a))] at hprod
  have hsum :
      ∑ i ∈ Finset.range (2 * k + 1),
        PowerSeries.coeff i (evenPowerSeries a)⁻¹ *
          PowerSeries.coeff (2 * k - i) (evenPowerSeries a) =
      ∑ m ∈ Finset.range (k + 1),
        PowerSeries.coeff (2 * m) (evenPowerSeries a)⁻¹ * a (k - m) := by
    have hsplit : Finset.range (2 * k + 1) =
        (Finset.range (k + 1)).image (fun m ↦ 2 * m) ∪
          (Finset.range k).image (fun m ↦ 2 * m + 1) := by
      ext x
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_image]
      constructor
      · intro hx
        rcases Nat.even_or_odd x with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · exact Or.inl ⟨m, by omega, by omega⟩
        · exact Or.inr ⟨m, by omega, rfl⟩
      · rintro (⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩) <;> omega
    have hdisj : Disjoint ((Finset.range (k + 1)).image (fun m ↦ 2 * m))
        ((Finset.range k).image (fun m ↦ 2 * m + 1)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨m₁, _, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨m₂, _, hm2⟩
      omega
    rw [hsplit, Finset.sum_union hdisj,
      Finset.sum_image (fun m₁ _ m₂ _ h ↦ by omega),
      Finset.sum_image (fun m₁ _ m₂ _ h ↦ by omega)]
    have hodd_sum :
        ∑ m ∈ Finset.range k,
          PowerSeries.coeff (2 * m + 1) (evenPowerSeries a)⁻¹ *
            PowerSeries.coeff (2 * k - (2 * m + 1)) (evenPowerSeries a) = 0 := by
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      rw [coeff_evenPowerSeries_inv_odd a ha0 m, zero_mul]
    rw [hodd_sum, add_zero]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_range] at hm
    have hsub : 2 * k - 2 * m = 2 * (k - m) := by omega
    rw [hsub, coeff_evenPowerSeries_two_mul]
  rw [hsum, Finset.sum_range_succ, Nat.sub_self] at hprod
  have hite : (if 2 * k = 0 then (1 : ℝ) else 0) = if k = 0 then 1 else 0 := by
    by_cases hk : k = 0 <;> simp [hk]
  rw [hite] at hprod
  rw [eq_div_iff ha0]
  linarith

/-- Initial coefficients of $(\cosh x)^{-1}$ through degree $10$, together with vanishing of all
odd-degree coefficients. -/
theorem coeff_coshSeries_inv_le_ten :
    (∀ n : ℕ, PowerSeries.coeff (2 * n + 1) coshSeries⁻¹ = 0) ∧
      PowerSeries.coeff 0 coshSeries⁻¹ = 1 ∧
      PowerSeries.coeff 2 coshSeries⁻¹ = -1 / 2 ∧
      PowerSeries.coeff 4 coshSeries⁻¹ = 5 / 24 ∧
      PowerSeries.coeff 6 coshSeries⁻¹ = -61 / 720 ∧
      PowerSeries.coeff 8 coshSeries⁻¹ = 277 / 8064 ∧
      PowerSeries.coeff 10 coshSeries⁻¹ = -50521 / 3628800 := by
  let a : ℕ → ℝ := fun n ↦ 1 / ((2 * n).factorial : ℝ)
  have ha0 : a 0 ≠ 0 := by simp [a]
  have hb0 : PowerSeries.coeff 0 (evenPowerSeries a)⁻¹ = 1 := by
    rw [coeff_evenPowerSeries_inv_even a ha0 0]
    simp [a]
  have hb2 : PowerSeries.coeff 2 (evenPowerSeries a)⁻¹ = -1 / 2 := by
    have h := coeff_evenPowerSeries_inv_even a ha0 1
    rw [Finset.sum_range_one] at h
    rw [h, hb0]
    norm_num [a, Nat.factorial]
  have hb4 : PowerSeries.coeff 4 (evenPowerSeries a)⁻¹ = 5 / 24 := by
    have h := coeff_evenPowerSeries_inv_even a ha0 2
    rw [Finset.sum_range_succ, Finset.sum_range_one] at h
    rw [h, hb0, hb2]
    norm_num [a, Nat.factorial]
  have hb6 : PowerSeries.coeff 6 (evenPowerSeries a)⁻¹ = -61 / 720 := by
    have h := coeff_evenPowerSeries_inv_even a ha0 3
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h
    rw [h, hb0, hb2, hb4]
    norm_num [a, Nat.factorial]
  have hb8 : PowerSeries.coeff 8 (evenPowerSeries a)⁻¹ = 277 / 8064 := by
    have h := coeff_evenPowerSeries_inv_even a ha0 4
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one] at h
    rw [h, hb0, hb2, hb4, hb6]
    norm_num [a, Nat.factorial]
  have hb10 : PowerSeries.coeff 10 (evenPowerSeries a)⁻¹ = -50521 / 3628800 := by
    have h := coeff_evenPowerSeries_inv_even a ha0 5
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one] at h
    rw [h, hb0, hb2, hb4, hb6, hb8]
    norm_num [a, Nat.factorial]
  rw [coshSeries_def]
  exact ⟨coeff_evenPowerSeries_inv_odd a ha0, hb0, hb2, hb4, hb6, hb8, hb10⟩

/-- Initial coefficients of $(\cos x)^{-1}$ through degree $10$, derived from
`coeff_coshSeries_inv_le_ten` and `evenSeries_inv_alt_sign`. -/
theorem coeff_cosSeries_inv_le_ten :
    (∀ n : ℕ, PowerSeries.coeff (2 * n + 1) cosSeries⁻¹ = 0) ∧
      PowerSeries.coeff 0 cosSeries⁻¹ = 1 ∧
      PowerSeries.coeff 2 cosSeries⁻¹ = 1 / 2 ∧
      PowerSeries.coeff 4 cosSeries⁻¹ = 5 / 24 ∧
      PowerSeries.coeff 6 cosSeries⁻¹ = 61 / 720 ∧
      PowerSeries.coeff 8 cosSeries⁻¹ = 277 / 8064 ∧
      PowerSeries.coeff 10 cosSeries⁻¹ = 50521 / 3628800 := by
  let a : ℕ → ℝ := fun n ↦ 1 / ((2 * n).factorial : ℝ)
  have ha0 : a 0 ≠ 0 := by simp [a]
  obtain ⟨_, hodd, halt⟩ := evenSeries_inv_alt_sign ha0
  obtain ⟨_, hb0, hb2, hb4, hb6, hb8, hb10⟩ := coeff_coshSeries_inv_le_ten
  rw [coshSeries_def] at hb0 hb2 hb4 hb6 hb8 hb10
  have h0' : PowerSeries.coeff 0 (evenPowerSeries a)⁻¹ =
      PowerSeries.coeff 0 (altEvenPowerSeries a)⁻¹ := by rw [halt 0]; ring
  have h2' : PowerSeries.coeff 2 (evenPowerSeries a)⁻¹ =
      -PowerSeries.coeff 2 (altEvenPowerSeries a)⁻¹ := by rw [halt 1]; ring
  have h4' : PowerSeries.coeff 4 (evenPowerSeries a)⁻¹ =
      PowerSeries.coeff 4 (altEvenPowerSeries a)⁻¹ := by rw [halt 2]; ring
  have h6' : PowerSeries.coeff 6 (evenPowerSeries a)⁻¹ =
      -PowerSeries.coeff 6 (altEvenPowerSeries a)⁻¹ := by rw [halt 3]; ring
  have h8' : PowerSeries.coeff 8 (evenPowerSeries a)⁻¹ =
      PowerSeries.coeff 8 (altEvenPowerSeries a)⁻¹ := by rw [halt 4]; ring
  have h10' : PowerSeries.coeff 10 (evenPowerSeries a)⁻¹ =
      -PowerSeries.coeff 10 (altEvenPowerSeries a)⁻¹ := by rw [halt 5]; ring
  rw [cosSeries_def]
  refine ⟨hodd, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- Initial coefficients of $(\sinh(x)/x)^{-1}$ through degree $10$, together with vanishing of all
odd-degree coefficients. -/
theorem coeff_sinhDivXSeries_inv_le_ten :
    (∀ n : ℕ, PowerSeries.coeff (2 * n + 1) sinhDivXSeries⁻¹ = 0) ∧
      PowerSeries.coeff 0 sinhDivXSeries⁻¹ = 1 ∧
      PowerSeries.coeff 2 sinhDivXSeries⁻¹ = -1 / 6 ∧
      PowerSeries.coeff 4 sinhDivXSeries⁻¹ = 7 / 360 ∧
      PowerSeries.coeff 6 sinhDivXSeries⁻¹ = -31 / 15120 ∧
      PowerSeries.coeff 8 sinhDivXSeries⁻¹ = 127 / 604800 ∧
      PowerSeries.coeff 10 sinhDivXSeries⁻¹ = -73 / 3421440 := by
  let a : ℕ → ℝ := fun n ↦ 1 / ((2 * n + 1).factorial : ℝ)
  have ha0 : a 0 ≠ 0 := by simp [a]
  have hb0 : PowerSeries.coeff 0 (evenPowerSeries a)⁻¹ = 1 := by
    rw [coeff_evenPowerSeries_inv_even a ha0 0]
    simp [a]
  have hb2 : PowerSeries.coeff 2 (evenPowerSeries a)⁻¹ = -1 / 6 := by
    have h := coeff_evenPowerSeries_inv_even a ha0 1
    rw [Finset.sum_range_one] at h
    rw [h, hb0]
    norm_num [a, Nat.factorial]
  have hb4 : PowerSeries.coeff 4 (evenPowerSeries a)⁻¹ = 7 / 360 := by
    have h := coeff_evenPowerSeries_inv_even a ha0 2
    rw [Finset.sum_range_succ, Finset.sum_range_one] at h
    rw [h, hb0, hb2]
    norm_num [a, Nat.factorial]
  have hb6 : PowerSeries.coeff 6 (evenPowerSeries a)⁻¹ = -31 / 15120 := by
    have h := coeff_evenPowerSeries_inv_even a ha0 3
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h
    rw [h, hb0, hb2, hb4]
    norm_num [a, Nat.factorial]
  have hb8 : PowerSeries.coeff 8 (evenPowerSeries a)⁻¹ = 127 / 604800 := by
    have h := coeff_evenPowerSeries_inv_even a ha0 4
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one] at h
    rw [h, hb0, hb2, hb4, hb6]
    norm_num [a, Nat.factorial]
  have hb10 : PowerSeries.coeff 10 (evenPowerSeries a)⁻¹ = -73 / 3421440 := by
    have h := coeff_evenPowerSeries_inv_even a ha0 5
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one] at h
    rw [h, hb0, hb2, hb4, hb6, hb8]
    norm_num [a, Nat.factorial]
  rw [sinhDivXSeries_def]
  exact ⟨coeff_evenPowerSeries_inv_odd a ha0, hb0, hb2, hb4, hb6, hb8, hb10⟩

/-- Initial coefficients of $(\sin(x)/x)^{-1}$ through degree $10$, derived from
`coeff_sinhDivXSeries_inv_le_ten` and `evenSeries_inv_alt_sign`. -/
theorem coeff_sinDivXSeries_inv_le_ten :
    (∀ n : ℕ, PowerSeries.coeff (2 * n + 1) sinDivXSeries⁻¹ = 0) ∧
      PowerSeries.coeff 0 sinDivXSeries⁻¹ = 1 ∧
      PowerSeries.coeff 2 sinDivXSeries⁻¹ = 1 / 6 ∧
      PowerSeries.coeff 4 sinDivXSeries⁻¹ = 7 / 360 ∧
      PowerSeries.coeff 6 sinDivXSeries⁻¹ = 31 / 15120 ∧
      PowerSeries.coeff 8 sinDivXSeries⁻¹ = 127 / 604800 ∧
      PowerSeries.coeff 10 sinDivXSeries⁻¹ = 73 / 3421440 := by
  let a : ℕ → ℝ := fun n ↦ 1 / ((2 * n + 1).factorial : ℝ)
  have ha0 : a 0 ≠ 0 := by simp [a]
  obtain ⟨_, hodd, halt⟩ := evenSeries_inv_alt_sign ha0
  obtain ⟨_, hb0, hb2, hb4, hb6, hb8, hb10⟩ := coeff_sinhDivXSeries_inv_le_ten
  rw [sinhDivXSeries_def] at hb0 hb2 hb4 hb6 hb8 hb10
  have h0' : PowerSeries.coeff 0 (evenPowerSeries a)⁻¹ =
      PowerSeries.coeff 0 (altEvenPowerSeries a)⁻¹ := by rw [halt 0]; ring
  have h2' : PowerSeries.coeff 2 (evenPowerSeries a)⁻¹ =
      -PowerSeries.coeff 2 (altEvenPowerSeries a)⁻¹ := by rw [halt 1]; ring
  have h4' : PowerSeries.coeff 4 (evenPowerSeries a)⁻¹ =
      PowerSeries.coeff 4 (altEvenPowerSeries a)⁻¹ := by rw [halt 2]; ring
  have h6' : PowerSeries.coeff 6 (evenPowerSeries a)⁻¹ =
      -PowerSeries.coeff 6 (altEvenPowerSeries a)⁻¹ := by rw [halt 3]; ring
  have h8' : PowerSeries.coeff 8 (evenPowerSeries a)⁻¹ =
      PowerSeries.coeff 8 (altEvenPowerSeries a)⁻¹ := by rw [halt 4]; ring
  have h10' : PowerSeries.coeff 10 (evenPowerSeries a)⁻¹ =
      -PowerSeries.coeff 10 (altEvenPowerSeries a)⁻¹ := by rw [halt 5]; ring
  rw [sinDivXSeries_def]
  refine ⟨hodd, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-! ### Classification of Log-Convex and Log-Concave Sequences -/

private lemma logConvex_step_le {a : ℕ → ℝ} (hpos : ∀ n : ℕ, 0 < a n)
    (hlog : Combinatorics.IsLogConvexSeq a) {k : ℕ} (hk : a k ≤ a (k + 1)) :
    a (k + 1) ≤ a (k + 2) := by
  have hsq := (Combinatorics.isLogConvexSeq_iff_succ.mp hlog) k
  have hmul : a k * a (k + 2) ≤ a (k + 1) * a (k + 2) :=
    mul_le_mul_of_nonneg_right hk (hpos (k + 2)).le
  have hle : a (k + 1) * a (k + 1) ≤ a (k + 1) * a (k + 2) := by
    calc a (k + 1) * a (k + 1) = a (k + 1) ^ 2 := (sq _).symm
      _ ≤ a k * a (k + 2) := hsq
      _ ≤ a (k + 1) * a (k + 2) := hmul
  exact (mul_le_mul_iff_right₀ (hpos (k + 1))).mp hle

private lemma logConvex_monotoneOn_Ici {a : ℕ → ℝ} (hpos : ∀ n : ℕ, 0 < a n)
    (hlog : Combinatorics.IsLogConvexSeq a) {k : ℕ} (hk : a k ≤ a (k + 1)) :
    MonotoneOn a (Set.Ici k) := by
  have hstep : ∀ d : ℕ, a (k + d) ≤ a (k + d + 1) := by
    intro d
    induction d with
    | zero => simpa using hk
    | succ d ih =>
      simpa only [Nat.add_assoc] using logConvex_step_le hpos hlog ih
  intro x hx y hy hxy
  rw [Set.mem_Ici] at hx hy
  obtain ⟨d₁, rfl⟩ := Nat.exists_eq_add_of_le hx
  obtain ⟨d₂, rfl⟩ := Nat.exists_eq_add_of_le hxy
  clear hx hy hxy
  induction d₂ with
  | zero => simp
  | succ d₂ ih =>
    refine le_trans ih ?_
    simpa only [Nat.add_assoc] using hstep (d₁ + d₂)

/-- **Proposition 2.3** (label: `kasvulasku`, `main.tex:336-345`): monotonicity classification of
positive log-convex sequences: every positive log-convex sequence $\{a_n\}_{n \ge 0}$ is either
monotone non-decreasing ($a_0 \le a_1 \le a_2 \le \cdots$), monotone non-increasing
($a_0 \ge a_1 \ge a_2 \ge \cdots$), or V-shaped (monotone non-increasing up to some index $k > 0$
and monotone non-decreasing from $k$ onward). -/
theorem logConvex_classification {a : ℕ → ℝ} (hpos : ∀ n : ℕ, 0 < a n)
    (hlog : Combinatorics.IsLogConvexSeq a) :
    (a 0 ≤ a 1 → Monotone a) ∧
      (a 1 ≤ a 0 →
        Antitone a ∨ ∃ k : ℕ, 0 < k ∧ AntitoneOn a (Set.Iic k) ∧ MonotoneOn a (Set.Ici k)) := by
  refine ⟨?_, ?_⟩
  · intro h01
    have hmonoOn := logConvex_monotoneOn_Ici hpos hlog h01
    intro x y hxy
    exact hmonoOn (Nat.zero_le x) (Nat.zero_le y) hxy
  · intro h10
    classical
    by_cases hex : ∃ k : ℕ, 0 < k ∧ a k ≤ a (k + 1)
    · let k := Nat.find hex
      have hk_spec := Nat.find_spec hex
      have hk_pos : 0 < k := hk_spec.1
      have hmonoOn := logConvex_monotoneOn_Ici hpos hlog hk_spec.2
      have hsucc_ge : ∀ m : ℕ, m < k → a (m + 1) ≤ a m := by
        intro m hm
        rcases Nat.eq_zero_or_pos m with rfl | hm_pos
        · exact h10
        · have hnot : ¬ (0 < m ∧ a m ≤ a (m + 1)) := Nat.find_min hex hm
          have hlt : a (m + 1) < a m := not_le.mp fun hle ↦ hnot ⟨hm_pos, hle⟩
          exact hlt.le
      have hantiOn : AntitoneOn a (Set.Iic k) := by
        intro x hx y hy hxy
        rw [Set.mem_Iic] at hx hy
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hxy
        induction d with
        | zero => simp
        | succ d ih =>
          refine le_trans ?_ (ih (by omega) (by omega))
          simpa only [Nat.add_assoc] using hsucc_ge (x + d) (by omega)
      exact Or.inr ⟨k, hk_pos, hantiOn, hmonoOn⟩
    · have hsucc_ge : ∀ m : ℕ, a (m + 1) ≤ a m := by
        intro m
        rcases Nat.eq_zero_or_pos m with rfl | hm_pos
        · exact h10
        · have hlt : a (m + 1) < a m := not_le.mp fun hle ↦ hex ⟨m, hm_pos, hle⟩
          exact hlt.le
      exact Or.inl (antitone_nat_of_succ_le hsucc_ge)

section

/-- Unimodality of positive log-concave sequences: every positive log-concave sequence
$\{a_n\}_{n \ge 0}$ is either monotone non-decreasing or rises to a peak $a_k$ and is then
non-increasing. -/
theorem logConcave_unimodal {a : ℕ → ℝ} (hpos : ∀ n : ℕ, 0 < a n)
    (hlog : IsLogConcaveSeq a) :
    Monotone a ∨ ∃ k : ℕ, MonotoneOn a (Set.Iic k) ∧ AntitoneOn a (Set.Ici k) := by
  have hstep_ge : ∀ {k : ℕ}, a (k + 1) ≤ a k → a (k + 2) ≤ a (k + 1) := by
    intro k hk
    have hsq := (isLogConcaveSeq_iff_succ.mp hlog) k
    have hmul : a (k + 1) * a (k + 2) ≤ a k * a (k + 2) :=
      mul_le_mul_of_nonneg_right hk (hpos (k + 2)).le
    have hle : a (k + 1) * a (k + 2) ≤ a (k + 1) * a (k + 1) := by
      calc a (k + 1) * a (k + 2) ≤ a k * a (k + 2) := hmul
        _ ≤ a (k + 1) ^ 2 := hsq
        _ = a (k + 1) * a (k + 1) := sq _
    exact (mul_le_mul_iff_right₀ (hpos (k + 1))).mp hle
  classical
  by_cases hex : ∃ k : ℕ, a (k + 1) ≤ a k
  · let k := Nat.find hex
    have hk_le : a (k + 1) ≤ a k := Nat.find_spec hex
    have hantiOn : AntitoneOn a (Set.Ici k) := by
      have hstep : ∀ d : ℕ, a (k + d + 1) ≤ a (k + d) := by
        intro d
        induction d with
        | zero => simpa using hk_le
        | succ d ih => simpa only [Nat.add_assoc] using hstep_ge ih
      intro x hx y hy hxy
      rw [Set.mem_Ici] at hx hy
      obtain ⟨d₁, rfl⟩ := Nat.exists_eq_add_of_le hx
      obtain ⟨d₂, rfl⟩ := Nat.exists_eq_add_of_le hxy
      clear hx hy hxy
      induction d₂ with
      | zero => simp
      | succ d₂ ih =>
        refine le_trans ?_ ih
        simpa only [Nat.add_assoc] using hstep (d₁ + d₂)
    have hmonoOn : MonotoneOn a (Set.Iic k) := by
      intro x hx y hy hxy
      rw [Set.mem_Iic] at hx hy
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hxy
      clear hx hxy
      induction d with
      | zero => simp
      | succ d ih =>
        refine le_trans (ih (by omega)) ?_
        have hlt : a (x + d) < a (x + d + 1) := not_le.mp (Nat.find_min hex (by omega))
        simpa only [Nat.add_assoc] using hlt.le
    exact Or.inr ⟨k, hmonoOn, hantiOn⟩
  · refine Or.inl (monotone_nat_of_le_succ fun m ↦ ?_)
    exact (not_le.mp fun hle ↦ hex ⟨m, hle⟩).le

/-- Edge-case witnesses for the prose unimodality remark (`main.tex` L373–380):
1. Without positivity, the non-negative log-concave sequence `(1, 0, 0, 1, 1, ...)` is neither
   monotone nor unimodal (`a 0 = 1 > a 1 = 0 < a 3 = 1`).
2. The positive log-concave sequence `n ↦ (2 : ℝ) ^ n` is monotone increasing with no finite peak
   `k` satisfying `AntitoneOn _ (Set.Ici k)`.
3. The positive log-concave sequence `n ↦ (1 / 2 : ℝ) ^ n` is strictly decreasing, so no positive
   index `k > 0` satisfies `MonotoneOn _ (Set.Iic k)` (requiring `k = 0`). -/
theorem logConcave_unimodal_edge_cases :
    (let a₀ : ℕ → ℝ := fun n ↦ if n = 1 ∨ n = 2 then 0 else 1;
      (∀ n : ℕ, 0 ≤ a₀ n) ∧ IsLogConcaveSeq a₀ ∧
        ¬ (Monotone a₀ ∨ ∃ k : ℕ, MonotoneOn a₀ (Set.Iic k) ∧ AntitoneOn a₀ (Set.Ici k))) ∧
    (let a₁ : ℕ → ℝ := fun n ↦ (2 : ℝ) ^ n;
      (∀ n : ℕ, 0 < a₁ n) ∧ IsLogConcaveSeq a₁ ∧ Monotone a₁ ∧
        ¬ ∃ k : ℕ, AntitoneOn a₁ (Set.Ici k)) ∧
    (let a₂ : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) ^ n;
      (∀ n : ℕ, 0 < a₂ n) ∧ IsLogConcaveSeq a₂ ∧ ¬ Monotone a₂ ∧
        ¬ ∃ k : ℕ, 0 < k ∧ MonotoneOn a₂ (Set.Iic k) ∧ AntitoneOn a₂ (Set.Ici k)) := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp only
    refine ⟨fun n ↦ by split_ifs <;> norm_num, ?_, ?_⟩
    · rw [isLogConcaveSeq_iff_succ]
      intro k
      rcases k with _ | _ | _ | k <;> simp
    · rintro (hm | ⟨k, hm, ha⟩)
      · have hle := hm (Nat.zero_le 1)
        norm_num at hle
      · by_cases hk : k ≤ 1
        · have hle : (if (3 : ℕ) = 1 ∨ (3 : ℕ) = 2 then (0 : ℝ) else 1) ≤
              if (1 : ℕ) = 1 ∨ (1 : ℕ) = 2 then 0 else 1 :=
            ha (Set.mem_Ici.mpr (by omega)) (Set.mem_Ici.mpr (by omega)) (by omega)
          norm_num at hle
        · have hle : (if (0 : ℕ) = 1 ∨ (0 : ℕ) = 2 then (0 : ℝ) else 1) ≤
              if (1 : ℕ) = 1 ∨ (1 : ℕ) = 2 then 0 else 1 :=
            hm (Set.mem_Iic.mpr (Nat.zero_le k)) (Set.mem_Iic.mpr (by omega)) (Nat.zero_le 1)
          norm_num at hle
  · dsimp only
    refine ⟨fun n ↦ by positivity, ?_, fun m n hmn ↦ pow_le_pow_right₀ (by norm_num) hmn, ?_⟩
    · rw [isLogConcaveSeq_iff_succ]
      intro k
      simp only [pow_add, pow_one]
      exact le_of_eq (by ring)
    · rintro ⟨k, hk⟩
      have hle : (2 : ℝ) ^ (k + 1) ≤ (2 : ℝ) ^ k :=
        hk (Set.mem_Ici.mpr (le_refl k)) (Set.mem_Ici.mpr (Nat.le_succ k)) (Nat.le_succ k)
      have hpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      rw [pow_succ] at hle
      linarith
  · dsimp only
    refine ⟨fun n ↦ by positivity, ?_, ?_, ?_⟩
    · rw [isLogConcaveSeq_iff_succ]
      intro k
      simp only [pow_add, pow_one]
      exact le_of_eq (by ring)
    · intro hm
      have hle := hm (Nat.zero_le 1)
      norm_num at hle
    · rintro ⟨k, hk0, hm, _⟩
      have hle : (1 / 2 : ℝ) ^ 0 ≤ (1 / 2 : ℝ) ^ 1 :=
        hm (Set.mem_Iic.mpr (Nat.zero_le k)) (Set.mem_Iic.mpr hk0) (Nat.zero_le 1)
      norm_num at hle

end

/-! ### Log-Convexity Closure Operations and Term-by-Term Integration -/

/-- Positive scalar multiplication preserves `Combinatorics.IsLogConvexSeq`. -/
theorem isLogConvexSeq_smul {a : ℕ → ℝ} {α : ℝ} (hα : 0 < α)
    (ha : Combinatorics.IsLogConvexSeq a) :
    Combinatorics.IsLogConvexSeq (fun n ↦ α * a n) := by
  rw [Combinatorics.isLogConvexSeq_iff_succ] at ha ⊢
  intro k
  have hα2 : 0 ≤ α ^ 2 := by positivity
  calc (α * a (k + 1)) ^ 2 = α ^ 2 * a (k + 1) ^ 2 := by ring
    _ ≤ α ^ 2 * (a k * a (k + 2)) := mul_le_mul_of_nonneg_left (ha k) hα2
    _ = (α * a k) * (α * a (k + 2)) := by ring

/-- Pointwise addition of positive log-convex sequences is log-convex. -/
theorem isLogConvexSeq_add {a b : ℕ → ℝ} (ha_pos : ∀ n : ℕ, 0 < a n)
    (hb_pos : ∀ n : ℕ, 0 < b n) (ha : Combinatorics.IsLogConvexSeq a)
    (hb : Combinatorics.IsLogConvexSeq b) :
    Combinatorics.IsLogConvexSeq (fun n ↦ a n + b n) := by
  rw [Combinatorics.isLogConvexSeq_iff_succ] at ha hb ⊢
  intro k
  have ha_k := ha k
  have hb_k := hb k
  have hab_pos : 0 < a k * b k := mul_pos (ha_pos k) (hb_pos k)
  have hcross_mul :
      0 ≤ (a k * b k) * (a k * b (k + 2) + b k * a (k + 2) - 2 * a (k + 1) * b (k + 1)) := by
    have h1 : 0 ≤ a k ^ 2 * (b k * b (k + 2) - b (k + 1) ^ 2) :=
      mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hb_k)
    have h2 : 0 ≤ b k ^ 2 * (a k * a (k + 2) - a (k + 1) ^ 2) :=
      mul_nonneg (sq_nonneg _) (sub_nonneg.mpr ha_k)
    have h3 : 0 ≤ (a k * b (k + 1) - b k * a (k + 1)) ^ 2 := sq_nonneg _
    linarith [show (a k * b k) *
        (a k * b (k + 2) + b k * a (k + 2) - 2 * a (k + 1) * b (k + 1)) =
      a k ^ 2 * (b k * b (k + 2) - b (k + 1) ^ 2) +
        b k ^ 2 * (a k * a (k + 2) - a (k + 1) ^ 2) +
        (a k * b (k + 1) - b k * a (k + 1)) ^ 2 by ring]
  have hcross : 2 * a (k + 1) * b (k + 1) ≤ a k * b (k + 2) + b k * a (k + 2) := by
    have hnonneg : 0 ≤ a k * b (k + 2) + b k * a (k + 2) - 2 * a (k + 1) * b (k + 1) :=
      nonneg_of_mul_nonneg_right hcross_mul hab_pos
    linarith
  linarith [show (a (k + 1) + b (k + 1)) ^ 2 =
      a (k + 1) ^ 2 + 2 * a (k + 1) * b (k + 1) + b (k + 1) ^ 2 by ring,
    show (a k + b k) * (a (k + 2) + b (k + 2)) =
      a k * a (k + 2) + (a k * b (k + 2) + b k * a (k + 2)) + b k * b (k + 2) by ring]

/-- Pointwise multiplication of non-negative log-convex sequences is log-convex. -/
theorem isLogConvexSeq_mul {a b : ℕ → ℝ} (ha_nonneg : ∀ n : ℕ, 0 ≤ a n)
    (hb_nonneg : ∀ n : ℕ, 0 ≤ b n) (ha : Combinatorics.IsLogConvexSeq a)
    (hb : Combinatorics.IsLogConvexSeq b) :
    Combinatorics.IsLogConvexSeq (fun n ↦ a n * b n) := by
  rw [Combinatorics.isLogConvexSeq_iff_succ] at ha hb ⊢
  intro k
  have ha_prod : 0 ≤ a k * a (k + 2) := mul_nonneg (ha_nonneg k) (ha_nonneg (k + 2))
  have hb_prod : 0 ≤ b k * b (k + 2) := mul_nonneg (hb_nonneg k) (hb_nonneg (k + 2))
  nlinarith [ha k, hb k, sq_nonneg (a (k + 1)), sq_nonneg (b (k + 1)), ha_prod, hb_prod,
    show (a (k + 1) * b (k + 1)) ^ 2 = a (k + 1) ^ 2 * b (k + 1) ^ 2 by ring,
    show (a k * b k) * (a (k + 2) * b (k + 2)) = (a k * a (k + 2)) * (b k * b (k + 2)) by ring]

/-- Term-by-term integration $a_n \mapsto a_n / (n + 1)$ preserves positive log-convexity and
hence the Kaluza sign property for $\frac{1}{x} \int_0^x f(t)\,dt$. -/
theorem isLogConvexSeq_termwiseIntegral {a : ℕ → ℝ} (ha_pos : ∀ n : ℕ, 0 < a n)
    (ha : Combinatorics.IsLogConvexSeq a) :
    Combinatorics.IsLogConvexSeq (fun n : ℕ ↦ a n / ((n : ℝ) + 1)) ∧
      HasKaluzaSignProperty (PowerSeries.mk fun n : ℕ ↦ a n / ((n : ℝ) + 1)) := by
  let invSeq : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hinv_nonneg : ∀ n : ℕ, 0 ≤ invSeq n := fun n ↦ by positivity
  have hinv_log : Combinatorics.IsLogConvexSeq invSeq := by
    rw [Combinatorics.isLogConvexSeq_iff_succ]
    intro k
    simp only [invSeq]
    rw [div_pow, one_pow, div_mul_div_comm, one_mul, div_le_div_iff₀ (pow_pos (by positivity) 2)
      (mul_pos (by positivity) (by positivity)), one_mul, one_mul]
    push_cast
    nlinarith
  have hmul_log : Combinatorics.IsLogConvexSeq (fun n : ℕ ↦ a n / ((n : ℝ) + 1)) := by
    have heq : (fun n : ℕ ↦ a n / ((n : ℝ) + 1)) = fun n ↦ a n * invSeq n := by
      ext n
      simp [invSeq, div_eq_mul_inv]
    rw [heq]
    exact isLogConvexSeq_mul (fun n ↦ (ha_pos n).le) hinv_nonneg ha hinv_log
  have hmul_pos : ∀ n : ℕ, 0 < a n / ((n : ℝ) + 1) := fun n ↦ by
    have := ha_pos n
    positivity
  exact ⟨hmul_log, (kaluza_sign_criterion hmul_pos hmul_log).2.2.2⟩

/-! ### Davenport–Pólya Convolutions and Theorem 2.11 -/

/-- Binomial convolution $u_n = \sum_{k=0}^n \binom{n}{k} a_k b_{n-k}$ of two real sequences. -/
def binomialConvSeq (a b : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * a k * b (n - k)

/-- Definitional equation for `binomialConvSeq`. -/
lemma binomialConvSeq_def (a b : ℕ → ℝ) :
    binomialConvSeq a b =
      fun n ↦ ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * a k * b (n - k) := by
  rfl

@[simp]
lemma binomialConvSeq_apply (a b : ℕ → ℝ) (n : ℕ) :
    binomialConvSeq a b n =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * a k * b (n - k) := by
  rfl

private lemma sum_choose_succ_eq (f : ℕ → ℕ → ℝ) (m : ℕ) :
    ∑ k ∈ Finset.range (m + 2), ((m + 1).choose k : ℝ) * f k (m + 1 - k) =
      ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * (f (k + 1) (m - k) + f k (m - k + 1)) := by
  rw [Finset.sum_range_succ']
  have hsplit :
      ∑ k ∈ Finset.range (m + 1), ((m + 1).choose (k + 1) : ℝ) * f (k + 1) (m + 1 - (k + 1)) =
        (∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * f (k + 1) (m - k)) +
          ∑ k ∈ Finset.range (m + 1), (m.choose (k + 1) : ℝ) * f (k + 1) (m - k) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    rw [Nat.choose_succ_succ, Nat.cast_add, Nat.add_sub_add_right]
    ring
  rw [hsplit]
  have htail :
      (∑ k ∈ Finset.range (m + 1), (m.choose (k + 1) : ℝ) * f (k + 1) (m - k)) +
        ((m + 1).choose 0 : ℝ) * f 0 (m + 1 - 0) =
      ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * f k (m - k + 1) := by
    rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self m), Nat.cast_zero,
      zero_mul, add_zero]
    have hshift :
        ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * f k (m - k + 1) =
          (∑ k ∈ Finset.range m, (m.choose (k + 1) : ℝ) * f (k + 1) (m - k)) +
            (m.choose 0 : ℝ) * f 0 (m + 1) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.sub_zero]
      refine congrArg (· + (m.choose 0 : ℝ) * f 0 (m + 1)) ?_
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      rw [show m - (k + 1) + 1 = m - k by omega]
    rw [hshift]
    simp
  rw [add_assoc, htail, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- **Davenport–Pólya (1949), binomial case**: the binomial convolution of two positive
log-convex sequences is log-convex. -/
theorem isLogConvexSeq_binomialConvSeq {a b : ℕ → ℝ} (ha_pos : ∀ n : ℕ, 0 < a n)
    (hb_pos : ∀ n : ℕ, 0 < b n) (ha : Combinatorics.IsLogConvexSeq a)
    (hb : Combinatorics.IsLogConvexSeq b) :
    Combinatorics.IsLogConvexSeq (binomialConvSeq a b) := by
  rw [Combinatorics.isLogConvexSeq_iff_succ] at ha hb ⊢
  intro m
  let A : ℕ → ℝ := fun k ↦ a (k + 1) / a k
  let B : ℕ → ℝ := fun j ↦ b (j + 1) / b j
  let w : ℕ → ℝ := fun k ↦ (m.choose k : ℝ) * a k * b (m - k)
  have hw_nonneg : ∀ k : ℕ, 0 ≤ w k := fun k ↦ by
    have := (ha_pos k).le
    have := (hb_pos (m - k)).le
    positivity
  have hu1 :
      binomialConvSeq a b (m + 1) =
        ∑ k ∈ Finset.range (m + 1), w k * (A k + B (m - k)) := by
    simp only [binomialConvSeq_apply, Nat.add_assoc, mul_assoc]
    rw [sum_choose_succ_eq (fun i j ↦ a i * b j) m]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [w, A, B]
    field_simp [(ha_pos k).ne', (hb_pos (m - k)).ne']
  have hu2_expand :
      binomialConvSeq a b (m + 2) =
        ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) *
          (a (k + 2) * b (m - k) + 2 * a (k + 1) * b (m - k + 1) + a k * b (m - k + 2)) := by
    simp only [binomialConvSeq_apply, Nat.add_assoc, mul_assoc]
    rw [sum_choose_succ_eq (fun i j ↦ a i * b j) (m + 1),
      sum_choose_succ_eq (fun i j ↦ a (i + 1) * b j + a i * b (j + 1)) m]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hu2_bound :
      ∑ k ∈ Finset.range (m + 1), w k * (A k + B (m - k)) ^ 2 ≤
        binomialConvSeq a b (m + 2) := by
    rw [hu2_expand]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have ha_step : a k * A k ^ 2 ≤ a (k + 2) := by
      have h1 : A k ^ 2 * a k ^ 2 = a (k + 1) ^ 2 := by
        simp only [A]
        field_simp [(ha_pos k).ne']
      have h2 : a k * (a k * A k ^ 2) ≤ a k * a (k + 2) := by linarith [ha k]
      exact (mul_le_mul_iff_right₀ (ha_pos k)).mp h2
    have hb_step : b (m - k) * B (m - k) ^ 2 ≤ b (m - k + 2) := by
      have h1 : B (m - k) ^ 2 * b (m - k) ^ 2 = b (m - k + 1) ^ 2 := by
        simp only [B]
        field_simp [(hb_pos (m - k)).ne']
      have h2 : b (m - k) * (b (m - k) * B (m - k) ^ 2) ≤ b (m - k) * b (m - k + 2) := by
        linarith [hb (m - k)]
      exact (mul_le_mul_iff_right₀ (hb_pos (m - k))).mp h2
    have hmid : a k * b (m - k) * (2 * A k * B (m - k)) = 2 * a (k + 1) * b (m - k + 1) := by
      simp only [A, B]
      field_simp [(ha_pos k).ne', (hb_pos (m - k)).ne']
    have hinner :
        a k * b (m - k) * (A k + B (m - k)) ^ 2 ≤
          a (k + 2) * b (m - k) + 2 * a (k + 1) * b (m - k + 1) + a k * b (m - k + 2) := by
      have hA_mul : a k * b (m - k) * A k ^ 2 ≤ a (k + 2) * b (m - k) := by
        calc a k * b (m - k) * A k ^ 2 = (a k * A k ^ 2) * b (m - k) := by ring
          _ ≤ a (k + 2) * b (m - k) :=
              mul_le_mul_of_nonneg_right ha_step (hb_pos (m - k)).le
      have hB_mul : a k * b (m - k) * B (m - k) ^ 2 ≤ a k * b (m - k + 2) := by
        calc a k * b (m - k) * B (m - k) ^ 2 = a k * (b (m - k) * B (m - k) ^ 2) := by ring
          _ ≤ a k * b (m - k + 2) :=
              mul_le_mul_of_nonneg_left hb_step (ha_pos k).le
      linarith [show a k * b (m - k) * (A k + B (m - k)) ^ 2 =
        a k * b (m - k) * A k ^ 2 + a k * b (m - k) * (2 * A k * B (m - k)) +
          a k * b (m - k) * B (m - k) ^ 2 by ring]
    calc w k * (A k + B (m - k)) ^ 2 =
          (m.choose k : ℝ) * (a k * b (m - k) * (A k + B (m - k)) ^ 2) := by simp only [w]; ring
      _ ≤ (m.choose k : ℝ) *
            (a (k + 2) * b (m - k) + 2 * a (k + 1) * b (m - k + 1) + a k * b (m - k + 2)) :=
          mul_le_mul_of_nonneg_left hinner (Nat.cast_nonneg _)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (m + 1))
    (fun k ↦ _root_.Real.sqrt (w k)) (fun k ↦ _root_.Real.sqrt (w k) * (A k + B (m - k)))
  have hcs_lhs :
      ∑ k ∈ Finset.range (m + 1),
        _root_.Real.sqrt (w k) * (_root_.Real.sqrt (w k) * (A k + B (m - k))) =
      binomialConvSeq a b (m + 1) := by
    rw [hu1]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← mul_assoc, _root_.Real.mul_self_sqrt (hw_nonneg k)]
  have hcs_r1 :
      ∑ k ∈ Finset.range (m + 1), _root_.Real.sqrt (w k) ^ 2 = binomialConvSeq a b m := by
    rw [binomialConvSeq_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [_root_.Real.sq_sqrt (hw_nonneg k)]
  have hcs_r2 :
      ∑ k ∈ Finset.range (m + 1), (_root_.Real.sqrt (w k) * (A k + B (m - k))) ^ 2 =
        ∑ k ∈ Finset.range (m + 1), w k * (A k + B (m - k)) ^ 2 := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_pow, _root_.Real.sq_sqrt (hw_nonneg k)]
  rw [hcs_lhs, hcs_r1, hcs_r2] at hcs
  exact le_trans hcs (mul_le_mul_of_nonneg_left hu2_bound
    (Finset.sum_nonneg fun k _ ↦ hw_nonneg k))

/-- Davenport–Pólya generalized convolution
$v_n = \sum_{k=0}^n \frac{(\alpha, k)(\beta, n-k)}{k!(n-k)!} a_k b_{n-k}$ of two real sequences. -/
noncomputable def davenportPolyaSeq (α β : ℝ) (a b : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1),
    ((ascPochhammer ℝ k).eval α * (ascPochhammer ℝ (n - k)).eval β /
      ((k.factorial : ℝ) * ((n - k).factorial : ℝ))) * a k * b (n - k)

/-- Definitional equation for `davenportPolyaSeq`. -/
lemma davenportPolyaSeq_def (α β : ℝ) (a b : ℕ → ℝ) :
    davenportPolyaSeq α β a b = fun n ↦
      ∑ k ∈ Finset.range (n + 1),
        ((ascPochhammer ℝ k).eval α * (ascPochhammer ℝ (n - k)).eval β /
          ((k.factorial : ℝ) * ((n - k).factorial : ℝ))) * a k * b (n - k) := by
  rfl

@[simp]
lemma davenportPolyaSeq_apply (α β : ℝ) (a b : ℕ → ℝ) (n : ℕ) :
    davenportPolyaSeq α β a b n =
      ∑ k ∈ Finset.range (n + 1),
        ((ascPochhammer ℝ k).eval α * (ascPochhammer ℝ (n - k)).eval β /
          ((k.factorial : ℝ) * ((n - k).factorial : ℝ))) * a k * b (n - k) := by
  rfl

private noncomputable def dpWeight (α β : ℝ) (n k : ℕ) : ℝ :=
  (ascPochhammer ℝ k).eval α * (ascPochhammer ℝ (n - k)).eval β /
    ((k.factorial : ℝ) * ((n - k).factorial : ℝ))

private lemma dpWeight_pos {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (n k : ℕ) :
    0 < dpWeight α β n k := by
  simp only [dpWeight]
  have h1 : 0 < (ascPochhammer ℝ k).eval α := ascPochhammer_pos k α hα
  have h2 : 0 < (ascPochhammer ℝ (n - k)).eval β := ascPochhammer_pos (n - k) β hβ
  have h3 : (0 : ℝ) < (k.factorial : ℝ) * ((n - k).factorial : ℝ) := by positivity
  exact div_pos (mul_pos h1 h2) h3

private lemma dpWeight_succ_left (α β : ℝ) (n k : ℕ) :
    ((k : ℝ) + 1) * dpWeight α β (n + 1) (k + 1) = (α + k) * dpWeight α β n k := by
  simp only [dpWeight, Nat.add_sub_add_right, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one, ascPochhammer_succ_eval]
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hnkf : ((n - k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
  field_simp

private lemma dpWeight_succ_right (α β : ℝ) {n k : ℕ} (hk : k ≤ n) :
    (((n - k : ℕ) : ℝ) + 1) * dpWeight α β (n + 1) k =
      (β + ((n - k : ℕ) : ℝ)) * dpWeight α β n k := by
  have hsub : n + 1 - k = (n - k) + 1 := by omega
  simp only [dpWeight, hsub, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    ascPochhammer_succ_eval]
  have hnk1 : ((n - k : ℕ) : ℝ) + 1 ≠ 0 := by positivity
  have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hnkf : ((n - k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
  field_simp

private lemma sum_dpWeight_succ_eq (α β : ℝ) (f : ℕ → ℕ → ℝ) (m : ℕ) :
    ((m : ℝ) + 1) * ∑ k ∈ Finset.range (m + 2), dpWeight α β (m + 1) k * f k (m + 1 - k) =
      ∑ k ∈ Finset.range (m + 1), dpWeight α β m k *
        ((α + k) * f (k + 1) (m - k) + (β + ((m - k : ℕ) : ℝ)) * f k (m - k + 1)) := by
  rw [Finset.mul_sum]
  have hsplit :
      ∑ k ∈ Finset.range (m + 2),
        ((m : ℝ) + 1) * (dpWeight α β (m + 1) k * f k (m + 1 - k)) =
      (∑ k ∈ Finset.range (m + 2),
          (k : ℝ) * dpWeight α β (m + 1) k * f k (m + 1 - k)) +
        ∑ k ∈ Finset.range (m + 2),
          ((m + 1 - k : ℕ) : ℝ) * dpWeight α β (m + 1) k * f k (m + 1 - k) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    have hm1 : (m : ℝ) + 1 = (k : ℝ) + ((m + 1 - k : ℕ) : ℝ) := by
      have : m + 1 = k + (m + 1 - k) := by omega
      exact_mod_cast this
    rw [hm1]
    ring
  rw [hsplit]
  have hleft :
      ∑ k ∈ Finset.range (m + 2), (k : ℝ) * dpWeight α β (m + 1) k * f k (m + 1 - k) =
        ∑ k ∈ Finset.range (m + 1), dpWeight α β m k * ((α + k) * f (k + 1) (m - k)) := by
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Nat.cast_add, Nat.cast_one, Nat.add_sub_add_right, dpWeight_succ_left α β m k]
    ring
  have hright :
      ∑ k ∈ Finset.range (m + 2),
        ((m + 1 - k : ℕ) : ℝ) * dpWeight α β (m + 1) k * f k (m + 1 - k) =
      ∑ k ∈ Finset.range (m + 1),
        dpWeight α β m k * ((β + ((m - k : ℕ) : ℝ)) * f k (m - k + 1)) := by
    rw [Finset.sum_range_succ]
    simp only [Nat.sub_self, Nat.cast_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    have hsub : m + 1 - k = (m - k) + 1 := by omega
    rw [hsub, Nat.cast_add, Nat.cast_one, dpWeight_succ_right α β (by omega)]
    ring
  rw [hleft, hright, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- **Davenport–Pólya (1949), general case**: when $\alpha, \beta > 0$ and $\alpha + \beta = 1$,
the generalized convolution
$v_n = \sum_{k=0}^n \frac{(\alpha, k)(\beta, n-k)}{k!(n-k)!} a_k b_{n-k}$
of two positive log-convex sequences is log-convex. -/
theorem isLogConvexSeq_davenportPolyaSeq {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hab : α + β = 1)
    {a b : ℕ → ℝ} (ha_pos : ∀ n : ℕ, 0 < a n) (hb_pos : ∀ n : ℕ, 0 < b n)
    (ha : Combinatorics.IsLogConvexSeq a) (hb : Combinatorics.IsLogConvexSeq b) :
    Combinatorics.IsLogConvexSeq (davenportPolyaSeq α β a b) := by
  rw [Combinatorics.isLogConvexSeq_iff_succ] at ha hb ⊢
  intro m
  let A : ℕ → ℝ := fun k ↦ a (k + 1) / a k
  let B : ℕ → ℝ := fun j ↦ b (j + 1) / b j
  let P : ℕ → ℝ := fun k ↦ α + k
  let Q : ℕ → ℝ := fun k ↦ β + ((m - k : ℕ) : ℝ)
  let w : ℕ → ℝ := fun k ↦ dpWeight α β m k * a k * b (m - k)
  have hw_nonneg : ∀ k : ℕ, 0 ≤ w k := fun k ↦
    mul_nonneg (mul_nonneg (dpWeight_pos hα hβ m k).le (ha_pos k).le) (hb_pos (m - k)).le
  have hv_eq : ∀ n : ℕ, davenportPolyaSeq α β a b n =
      ∑ k ∈ Finset.range (n + 1), dpWeight α β n k * (a k * b (n - k)) := by
    intro n
    rw [davenportPolyaSeq_apply]
    refine Finset.sum_congr rfl fun k _ ↦ by simp only [dpWeight]; ring
  have hv1 :
      ((m : ℝ) + 1) * davenportPolyaSeq α β a b (m + 1) =
        ∑ k ∈ Finset.range (m + 1), w k * (P k * A k + Q k * B (m - k)) := by
    rw [hv_eq (m + 1), sum_dpWeight_succ_eq α β (fun i j ↦ a i * b j) m]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [w, A, B, P, Q]
    field_simp [(ha_pos k).ne', (hb_pos (m - k)).ne']
  have hv2_expand :
      ((m : ℝ) + 1) * (((m : ℝ) + 2) * davenportPolyaSeq α β a b (m + 2)) =
        ∑ k ∈ Finset.range (m + 1), dpWeight α β m k *
          (P k * (P k + 1) * a (k + 2) * b (m - k) +
            2 * P k * Q k * a (k + 1) * b (m - k + 1) +
            Q k * (Q k + 1) * a k * b (m - k + 2)) := by
    have hm2 : ((m + 1 : ℕ) : ℝ) + 1 = (m : ℝ) + 2 := by push_cast; ring
    rw [hv_eq (m + 2), ← hm2, sum_dpWeight_succ_eq α β (fun i j ↦ a i * b j) (m + 1),
      sum_dpWeight_succ_eq α β
        (fun i j ↦ (α + i) * (a (i + 1) * b j) + (β + j) * (a i * b (j + 1))) m]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [P, Q, Nat.cast_add, Nat.cast_one]
    ring
  have hv2_bound :
      ∑ k ∈ Finset.range (m + 1), w k * (P k * A k + Q k * B (m - k)) ^ 2 ≤
        ((m : ℝ) + 1) ^ 2 * davenportPolyaSeq α β a b (m + 2) := by
    have hm2_pos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    rw [← mul_le_mul_iff_right₀ hm2_pos, Finset.mul_sum]
    have hrhs :
        ((m : ℝ) + 2) * (((m : ℝ) + 1) ^ 2 * davenportPolyaSeq α β a b (m + 2)) =
          ((m : ℝ) + 1) *
            (((m : ℝ) + 1) * (((m : ℝ) + 2) * davenportPolyaSeq α β a b (m + 2))) := by ring
    rw [hrhs, hv2_expand, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    have hP_pos : 0 < P k := by simp only [P]; positivity
    have hQ_pos : 0 < Q k := by simp only [Q]; positivity
    have hPQ : P k + Q k = (m : ℝ) + 1 := by
      have hk_sum : (k : ℝ) + ((m - k : ℕ) : ℝ) = (m : ℝ) := by
        exact_mod_cast Nat.add_sub_of_le (by omega)
      simp only [P, Q]
      linarith
    have ha_step : a k * A k ^ 2 ≤ a (k + 2) := by
      have h1 : A k ^ 2 * a k ^ 2 = a (k + 1) ^ 2 := by
        simp only [A]
        field_simp [(ha_pos k).ne']
      have h2 : a k * (a k * A k ^ 2) ≤ a k * a (k + 2) := by linarith [ha k]
      exact (mul_le_mul_iff_right₀ (ha_pos k)).mp h2
    have hb_step : b (m - k) * B (m - k) ^ 2 ≤ b (m - k + 2) := by
      have h1 : B (m - k) ^ 2 * b (m - k) ^ 2 = b (m - k + 1) ^ 2 := by
        simp only [B]
        field_simp [(hb_pos (m - k)).ne']
      have h2 : b (m - k) * (b (m - k) * B (m - k) ^ 2) ≤ b (m - k) * b (m - k + 2) := by
        linarith [hb (m - k)]
      exact (mul_le_mul_iff_right₀ (hb_pos (m - k))).mp h2
    have hmid : a k * b (m - k) * (2 * P k * Q k * A k * B (m - k)) =
        2 * P k * Q k * a (k + 1) * b (m - k + 1) := by
      simp only [A, B]
      field_simp [(ha_pos k).ne', (hb_pos (m - k)).ne']
    have hquad :
        a k * b (m - k) *
          (P k * (P k + 1) * A k ^ 2 + 2 * P k * Q k * A k * B (m - k) +
            Q k * (Q k + 1) * B (m - k) ^ 2) ≤
        P k * (P k + 1) * a (k + 2) * b (m - k) +
          2 * P k * Q k * a (k + 1) * b (m - k + 1) +
          Q k * (Q k + 1) * a k * b (m - k + 2) := by
      have hA_mul :
          a k * b (m - k) * (P k * (P k + 1) * A k ^ 2) ≤
            P k * (P k + 1) * a (k + 2) * b (m - k) := by
        have hcoeff_nonneg : 0 ≤ P k * (P k + 1) * b (m - k) :=
          mul_nonneg (mul_nonneg hP_pos.le (by linarith)) (hb_pos (m - k)).le
        calc a k * b (m - k) * (P k * (P k + 1) * A k ^ 2)
              = (P k * (P k + 1) * b (m - k)) * (a k * A k ^ 2) := by ring
          _ ≤ (P k * (P k + 1) * b (m - k)) * a (k + 2) :=
              mul_le_mul_of_nonneg_left ha_step hcoeff_nonneg
          _ = P k * (P k + 1) * a (k + 2) * b (m - k) := by ring
      have hB_mul :
          a k * b (m - k) * (Q k * (Q k + 1) * B (m - k) ^ 2) ≤
            Q k * (Q k + 1) * a k * b (m - k + 2) := by
        have hcoeff_nonneg : 0 ≤ Q k * (Q k + 1) * a k :=
          mul_nonneg (mul_nonneg hQ_pos.le (by linarith)) (ha_pos k).le
        calc a k * b (m - k) * (Q k * (Q k + 1) * B (m - k) ^ 2)
              = (Q k * (Q k + 1) * a k) * (b (m - k) * B (m - k) ^ 2) := by ring
          _ ≤ (Q k * (Q k + 1) * a k) * b (m - k + 2) :=
              mul_le_mul_of_nonneg_left hb_step hcoeff_nonneg
          _ = Q k * (Q k + 1) * a k * b (m - k + 2) := by ring
      linarith [show a k * b (m - k) *
          (P k * (P k + 1) * A k ^ 2 + 2 * P k * Q k * A k * B (m - k) +
            Q k * (Q k + 1) * B (m - k) ^ 2) =
        a k * b (m - k) * (P k * (P k + 1) * A k ^ 2) +
          a k * b (m - k) * (2 * P k * Q k * A k * B (m - k)) +
          a k * b (m - k) * (Q k * (Q k + 1) * B (m - k) ^ 2) by ring]
    have hpoly :
        (P k + Q k + 1) * (P k * A k + Q k * B (m - k)) ^ 2 ≤
          (P k + Q k) *
            (P k * (P k + 1) * A k ^ 2 + 2 * P k * Q k * A k * B (m - k) +
              Q k * (Q k + 1) * B (m - k) ^ 2) := by
      have hsq : 0 ≤ P k * Q k * (A k - B (m - k)) ^ 2 := by positivity
      linarith [show (P k + Q k) *
          (P k * (P k + 1) * A k ^ 2 + 2 * P k * Q k * A k * B (m - k) +
            Q k * (Q k + 1) * B (m - k) ^ 2) -
        (P k + Q k + 1) * (P k * A k + Q k * B (m - k)) ^ 2 =
        P k * Q k * (A k - B (m - k)) ^ 2 by ring]
    have hm1_nonneg : (0 : ℝ) ≤ (m : ℝ) + 1 := by positivity
    have hfull :
        ((m : ℝ) + 2) * (w k * (P k * A k + Q k * B (m - k)) ^ 2) ≤
          ((m : ℝ) + 1) *
            (dpWeight α β m k *
              (P k * (P k + 1) * a (k + 2) * b (m - k) +
                2 * P k * Q k * a (k + 1) * b (m - k + 1) +
                Q k * (Q k + 1) * a k * b (m - k + 2))) := by
      have hm2_eq : (m : ℝ) + 2 = P k + Q k + 1 := by linarith
      calc ((m : ℝ) + 2) * (w k * (P k * A k + Q k * B (m - k)) ^ 2)
            = (dpWeight α β m k * (a k * b (m - k))) *
                ((P k + Q k + 1) * (P k * A k + Q k * B (m - k)) ^ 2) := by
              rw [hm2_eq]
              simp only [w]
              ring
        _ ≤ (dpWeight α β m k * (a k * b (m - k))) *
              ((P k + Q k) *
                (P k * (P k + 1) * A k ^ 2 + 2 * P k * Q k * A k * B (m - k) +
                  Q k * (Q k + 1) * B (m - k) ^ 2)) :=
            mul_le_mul_of_nonneg_left hpoly
              (mul_nonneg (dpWeight_pos hα hβ m k).le
                (mul_nonneg (ha_pos k).le (hb_pos (m - k)).le))
        _ = ((m : ℝ) + 1) * dpWeight α β m k *
              (a k * b (m - k) *
                (P k * (P k + 1) * A k ^ 2 + 2 * P k * Q k * A k * B (m - k) +
                  Q k * (Q k + 1) * B (m - k) ^ 2)) := by
              rw [hPQ]
              ring
        _ ≤ ((m : ℝ) + 1) * dpWeight α β m k *
              (P k * (P k + 1) * a (k + 2) * b (m - k) +
                2 * P k * Q k * a (k + 1) * b (m - k + 1) +
                Q k * (Q k + 1) * a k * b (m - k + 2)) :=
            mul_le_mul_of_nonneg_left hquad
              (mul_nonneg hm1_nonneg (dpWeight_pos hα hβ m k).le)
        _ = ((m : ℝ) + 1) *
              (dpWeight α β m k *
                (P k * (P k + 1) * a (k + 2) * b (m - k) +
                  2 * P k * Q k * a (k + 1) * b (m - k + 1) +
                  Q k * (Q k + 1) * a k * b (m - k + 2))) := by ring
    exact hfull
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (m + 1))
    (fun k ↦ _root_.Real.sqrt (w k))
    (fun k ↦ _root_.Real.sqrt (w k) * (P k * A k + Q k * B (m - k)))
  have hcs_lhs :
      ∑ k ∈ Finset.range (m + 1),
        _root_.Real.sqrt (w k) * (_root_.Real.sqrt (w k) * (P k * A k + Q k * B (m - k))) =
      ((m : ℝ) + 1) * davenportPolyaSeq α β a b (m + 1) := by
    rw [hv1]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← mul_assoc, _root_.Real.mul_self_sqrt (hw_nonneg k)]
  have hcs_r1 :
      ∑ k ∈ Finset.range (m + 1), _root_.Real.sqrt (w k) ^ 2 = davenportPolyaSeq α β a b m := by
    rw [hv_eq m]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [_root_.Real.sq_sqrt (hw_nonneg k)]
    simp only [w]
    ring
  have hcs_r2 :
      ∑ k ∈ Finset.range (m + 1), (_root_.Real.sqrt (w k) * (P k * A k + Q k * B (m - k))) ^ 2 =
        ∑ k ∈ Finset.range (m + 1), w k * (P k * A k + Q k * B (m - k)) ^ 2 := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_pow, _root_.Real.sq_sqrt (hw_nonneg k)]
  rw [hcs_lhs, hcs_r1, hcs_r2] at hcs
  have hv_m_nonneg : 0 ≤ davenportPolyaSeq α β a b m := by
    rw [hv_eq m]
    exact Finset.sum_nonneg fun k _ ↦
      mul_nonneg (dpWeight_pos hα hβ m k).le (mul_nonneg (ha_pos k).le (hb_pos (m - k)).le)
  have hsq_le :
      ((m : ℝ) + 1) ^ 2 * davenportPolyaSeq α β a b (m + 1) ^ 2 ≤
        ((m : ℝ) + 1) ^ 2 * (davenportPolyaSeq α β a b m * davenportPolyaSeq α β a b (m + 2)) := by
    calc ((m : ℝ) + 1) ^ 2 * davenportPolyaSeq α β a b (m + 1) ^ 2
          = (((m : ℝ) + 1) * davenportPolyaSeq α β a b (m + 1)) ^ 2 := by ring
      _ ≤ davenportPolyaSeq α β a b m *
            ∑ k ∈ Finset.range (m + 1), w k * (P k * A k + Q k * B (m - k)) ^ 2 := hcs
      _ ≤ davenportPolyaSeq α β a b m *
            (((m : ℝ) + 1) ^ 2 * davenportPolyaSeq α β a b (m + 2)) :=
          mul_le_mul_of_nonneg_left hv2_bound hv_m_nonneg
      _ = ((m : ℝ) + 1) ^ 2 *
            (davenportPolyaSeq α β a b m * davenportPolyaSeq α β a b (m + 2)) := by ring
  have hpos_m1 : (0 : ℝ) < ((m : ℝ) + 1) ^ 2 := by positivity
  exact (mul_le_mul_iff_right₀ hpos_m1).mp hsq_le

section

open Combinatorics

/-- **Theorem 2.11** (label: `lamp`, `main.tex:507-525`): closure of the Kaluza sign property for
positive log-convex sequences: if $\{a_n\}_{n \ge 0}$ and $\{b_n\}_{n \ge 0}$ are positive and
log-convex, then the Kaluza sign property holds for:
1. positive scalar multiples $\alpha f(x)$ ($\alpha > 0$),
2. sums $f(x) + g(x)$,
3. positive linear combinations $\alpha f(x) + \beta g(x)$ ($\alpha, \beta > 0$),
4. Hadamard products $\sum_{n \ge 0} a_n b_n x^n$,
5. binomial convolutions $\sum_{n \ge 0} \bigl(\sum_{k=0}^n \binom{n}{k} a_k b_{n-k}\bigr) x^n$,
6. Davenport–Pólya convolutions
   $\sum_{n \ge 0} \bigl(\sum_{k=0}^n \frac{(\alpha, k)(\beta, n-k)}{k!(n-k)!} a_k b_{n-k}\bigr)
   x^n$
   for $\alpha, \beta > 0$ with $\alpha + \beta = 1$. -/
theorem kaluza_closure_operations {a b : ℕ → ℝ} (ha_pos : ∀ n : ℕ, 0 < a n)
    (hb_pos : ∀ n : ℕ, 0 < b n) (ha_log : Combinatorics.IsLogConvexSeq a)
    (hb_log : Combinatorics.IsLogConvexSeq b) :
    (∀ {α : ℝ}, 0 < α → HasKaluzaSignProperty (α • PowerSeries.mk a)) ∧
      HasKaluzaSignProperty (PowerSeries.mk a + PowerSeries.mk b) ∧
      (∀ {α β : ℝ}, 0 < α → 0 < β →
        HasKaluzaSignProperty (α • PowerSeries.mk a + β • PowerSeries.mk b)) ∧
      HasKaluzaSignProperty
        (PowerSeries.hadamardMul (PowerSeries.mk a) (PowerSeries.mk b)) ∧
      HasKaluzaSignProperty (PowerSeries.mk (binomialConvSeq a b)) ∧
      (∀ {α β : ℝ}, 0 < α → 0 < β → α + β = 1 →
        HasKaluzaSignProperty (PowerSeries.mk (davenportPolyaSeq α β a b))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro α hα
    have heq : α • PowerSeries.mk a = PowerSeries.mk fun n ↦ α * a n := by
      ext n
      simp
    rw [heq]
    exact (kaluza_sign_criterion (fun n ↦ mul_pos hα (ha_pos n))
      (isLogConvexSeq_smul hα ha_log)).2.2.2
  · have heq : PowerSeries.mk a + PowerSeries.mk b = PowerSeries.mk fun n ↦ a n + b n := by
      ext n
      simp
    rw [heq]
    exact (kaluza_sign_criterion (fun n ↦ add_pos (ha_pos n) (hb_pos n))
      (isLogConvexSeq_add ha_pos hb_pos ha_log hb_log)).2.2.2
  · intro α β hα hβ
    have heq : α • PowerSeries.mk a + β • PowerSeries.mk b =
        PowerSeries.mk fun n ↦ α * a n + β * b n := by
      ext n
      simp
    rw [heq]
    exact (kaluza_sign_criterion
      (fun n ↦ add_pos (mul_pos hα (ha_pos n)) (mul_pos hβ (hb_pos n)))
      (isLogConvexSeq_add (fun n ↦ mul_pos hα (ha_pos n)) (fun n ↦ mul_pos hβ (hb_pos n))
        (isLogConvexSeq_smul hα ha_log) (isLogConvexSeq_smul hβ hb_log))).2.2.2
  · have heq : PowerSeries.hadamardMul (PowerSeries.mk a) (PowerSeries.mk b) =
        PowerSeries.mk fun n ↦ a n * b n := by
      ext n
      simp
    rw [heq]
    exact (kaluza_sign_criterion (fun n ↦ mul_pos (ha_pos n) (hb_pos n))
      (isLogConvexSeq_mul (fun n ↦ (ha_pos n).le) (fun n ↦ (hb_pos n).le)
        ha_log hb_log)).2.2.2
  · have hpos : ∀ n : ℕ, 0 < binomialConvSeq a b n := by
      intro n
      rw [binomialConvSeq_apply]
      refine Finset.sum_pos' (fun k _ ↦ ?_) ⟨0, Finset.mem_range.mpr (Nat.succ_pos n), ?_⟩
      · have := (ha_pos k).le
        have := (hb_pos (n - k)).le
        positivity
      · simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]
        exact mul_pos (ha_pos 0) (hb_pos n)
    exact (kaluza_sign_criterion hpos
      (isLogConvexSeq_binomialConvSeq ha_pos hb_pos ha_log hb_log)).2.2.2
  · intro α β hα hβ hab
    have hpos : ∀ n : ℕ, 0 < davenportPolyaSeq α β a b n := by
      intro n
      rw [davenportPolyaSeq_apply]
      refine Finset.sum_pos' (fun k _ ↦ ?_) ⟨0, Finset.mem_range.mpr (Nat.succ_pos n), ?_⟩
      · exact mul_nonneg (mul_nonneg (dpWeight_pos hα hβ n k).le (ha_pos k).le)
          (hb_pos (n - k)).le
      · simp only [Nat.sub_zero]
        exact mul_pos (mul_pos (dpWeight_pos hα hβ n 0) (ha_pos 0)) (hb_pos n)
    exact (kaluza_sign_criterion hpos
      (isLogConvexSeq_davenportPolyaSeq hα hβ hab ha_pos hb_pos ha_log hb_log)).2.2.2

end

end Papers.arxiv_1010_5337
