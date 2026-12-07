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

public import PaperLib.Analysis.SequenceSpace.KaluzaSequence.Basic
public import PaperLib.Combinatorics.Enumerative.LogMonotonic.Basic
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.RingTheory.PowerSeries.Binomial
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Substitution

import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Kaluza's Sign Criterion for Reciprocal Power Series: Core Definitions and Section 1

This module introduces the shared definitions for the formalization of
Baricz–Vesti–Vuorinen (`arXiv:1010.5337`) and proves Proposition 1.2 and Theorem 1.3 from
Section 1.

## Main declarations

- `Papers.arxiv_1010_5337.HasKaluzaSignProperty`: the Kaluza sign property for a real formal
  power series (nonzero constant term and non-positive reciprocal coefficients for $n \ge 1$).
- `Papers.arxiv_1010_5337.coeff_div_recurrence`, `Papers.arxiv_1010_5337.coeff_inv_recurrence`,
  and `Papers.arxiv_1010_5337.coeff_inv_eq_of_eq_le`: quotient/reciprocal recurrences and
  Proposition 1.2.
- `Papers.arxiv_1010_5337.kaluza_sign_criterion` and
  `Papers.arxiv_1010_5337.kaluza_inv_tsum_and_antitoneOn`: Theorem 1.3 and its analytic
  reciprocal-series consequence.
- `Papers.arxiv_1010_5337.hypergeomSeries`: the formal Gaussian hypergeometric power series
  ${}_2F_1(a, b; c; x)$ on Mathlib's `ordinaryHypergeometricCoefficient`.
- `Papers.arxiv_1010_5337.rpowSeries`: the formal real power $[f(x)]^\alpha$ via
  `PowerSeries.binomialSeries` and `PowerSeries.subst`.

## Source correspondence

- `main.tex` (`arXiv:1010.5337`), Section 1:
  - Quotient recurrence (L116): `coeff_div_recurrence`.
  - Proposition 1.2 (L121–125): `coeff_inv_zero_eq`, `coeff_inv_recurrence`,
    `coeff_inv_eq_of_eq_le`.
  - Theorem 1.3 (L150–161) and Kaluza sign property (L164–166):
    `HasKaluzaSignProperty`, `kaluza_sign_criterion`, `kaluza_inv_tsum_and_antitoneOn`.
  - Hypergeometric series definition (L248–251): `hypergeomSeries`,
    `ordinaryHypergeometric_eq_tsum_coeff`, `summable_hypergeomSeries_mul_pow`.
-/

public section

namespace Papers.arxiv_1010_5337

open Filter Topology PaperLib

/-! ### Kaluza Sign Property -/

/-- A formal real power series `f` has the *Kaluza sign property* if its constant term is nonzero
and every coefficient of its reciprocal `f⁻¹` of degree `n ≥ 1` is non-positive. -/
def HasKaluzaSignProperty (f : PowerSeries ℝ) : Prop :=
  PowerSeries.constantCoeff f ≠ 0 ∧ ∀ n : ℕ, 1 ≤ n → PowerSeries.coeff n f⁻¹ ≤ 0

/-- Definitional equation for `HasKaluzaSignProperty`. -/
lemma hasKaluzaSignProperty_def (f : PowerSeries ℝ) :
    HasKaluzaSignProperty f =
      (PowerSeries.constantCoeff f ≠ 0 ∧ ∀ n : ℕ, 1 ≤ n → PowerSeries.coeff n f⁻¹ ≤ 0) := by
  rfl

@[simp]
lemma hasKaluzaSignProperty_iff {f : PowerSeries ℝ} :
    HasKaluzaSignProperty f ↔
      PowerSeries.constantCoeff f ≠ 0 ∧ ∀ n : ℕ, 1 ≤ n → PowerSeries.coeff n f⁻¹ ≤ 0 := by
  rfl

/-- A power series with the Kaluza sign property has nonzero constant term. -/
lemma HasKaluzaSignProperty.constantCoeff_ne_zero {f : PowerSeries ℝ}
    (hf : HasKaluzaSignProperty f) : PowerSeries.constantCoeff f ≠ 0 :=
  hf.1

/-- Every degree `n ≥ 1` coefficient of the reciprocal of a Kaluza-sign series is non-positive. -/
lemma HasKaluzaSignProperty.coeff_inv_nonpos {f : PowerSeries ℝ}
    (hf : HasKaluzaSignProperty f) {n : ℕ} (hn : 1 ≤ n) : PowerSeries.coeff n f⁻¹ ≤ 0 :=
  hf.2 n hn

/-- If some degree `n ≥ 1` coefficient of `f⁻¹` is strictly positive, then `f` does not have the
Kaluza sign property. -/
theorem not_hasKaluzaSignProperty_of_pos {f : PowerSeries ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hpos : 0 < PowerSeries.coeff n f⁻¹) : ¬ HasKaluzaSignProperty f :=
  fun hf ↦ not_le_of_gt hpos (hf.2 n hn)

/-! ### Reciprocal and Quotient Coefficient Recurrences (Proposition 1.2) -/

/-- The quotient recurrence $q_n = (a_n - \sum_{k=0}^{n-1} q_k b_{n-k}) / b_0$ for formal power
series $q = f / g$ with $b_0 = \mathrm{constantCoeff}(g) \neq 0$ (Eq. (1.1), label: `Cauchy`,
`main.tex:108-116`). -/
theorem coeff_div_recurrence (f g : PowerSeries ℝ) (hg : PowerSeries.constantCoeff g ≠ 0)
    (n : ℕ) :
    PowerSeries.coeff n (f * g⁻¹) =
      (PowerSeries.coeff n f -
        ∑ k ∈ Finset.range n, PowerSeries.coeff k (f * g⁻¹) * PowerSeries.coeff (n - k) g) /
        PowerSeries.constantCoeff g := by
  have hmul : (f * g⁻¹) * g = f := by
    rw [mul_assoc, PowerSeries.inv_mul_cancel g hg, mul_one]
  have hcoeff := congrArg (PowerSeries.coeff n) hmul
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ PowerSeries.coeff i (f * g⁻¹) * PowerSeries.coeff j g),
    Finset.sum_range_succ, Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply] at hcoeff
  rw [eq_div_iff hg]
  linarith

/-- Explicit constant coefficient of a formal power series inverse. -/
theorem coeff_inv_zero_eq (g : PowerSeries ℝ) :
    PowerSeries.coeff 0 g⁻¹ = (PowerSeries.constantCoeff g)⁻¹ := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_inv]

/-- Explicit linear recurrence $q_n = (-\sum_{k=1}^n b_k q_{n-k}) / b_0$ for the reciprocal
coefficients of a formal power series $g$ with $b_0 \neq 0$. -/
theorem coeff_inv_recurrence (g : PowerSeries ℝ) (hg : PowerSeries.constantCoeff g ≠ 0)
    {n : ℕ} (hn : 1 ≤ n) :
    PowerSeries.coeff n g⁻¹ =
      -(∑ k ∈ Finset.Icc 1 n, PowerSeries.coeff k g * PowerSeries.coeff (n - k) g⁻¹) /
        PowerSeries.constantCoeff g := by
  have h := coeff_div_recurrence 1 g hg n
  rw [one_mul] at h
  have h1 : PowerSeries.coeff n (1 : PowerSeries ℝ) = 0 := by
    rw [PowerSeries.coeff_one]
    exact ite_eq_right (fun h0 ↦ by omega)
  rw [h1, zero_sub] at h
  rw [h]
  congr 2
  refine Finset.sum_bij (fun k _ ↦ n - k) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_range] at hk
    rw [Finset.mem_Icc]
    omega
  · intro k₁ hk₁ k₂ hk₂ heq
    rw [Finset.mem_range] at hk₁ hk₂
    omega
  · intro j hj
    rw [Finset.mem_Icc] at hj
    exact ⟨n - j, Finset.mem_range.mpr (by omega), by omega⟩
  · intro k hk
    rw [Finset.mem_range] at hk
    rw [mul_comm, Nat.sub_sub_self (by omega)]

/-- Explicit degree-1 reciprocal coefficient formula: $q_1 = -b_1 / b_0^2$. -/
theorem coeff_inv_one (g : PowerSeries ℝ) (hg : PowerSeries.constantCoeff g ≠ 0) :
    PowerSeries.coeff 1 g⁻¹ =
      -PowerSeries.coeff 1 g / (PowerSeries.constantCoeff g) ^ 2 := by
  rw [coeff_inv_recurrence g hg le_rfl]
  simp only [Finset.Icc_self, Finset.sum_singleton, Nat.sub_self, coeff_inv_zero_eq]
  field_simp

/-- Explicit degree-2 reciprocal coefficient formula:
$q_2 = (b_1^2 - b_0 b_2) / b_0^3$. -/
theorem coeff_inv_two (g : PowerSeries ℝ) (hg : PowerSeries.constantCoeff g ≠ 0) :
    PowerSeries.coeff 2 g⁻¹ =
      (PowerSeries.coeff 1 g ^ 2 -
        PowerSeries.constantCoeff g * PowerSeries.coeff 2 g) /
        (PowerSeries.constantCoeff g) ^ 3 := by
  rw [coeff_inv_recurrence g hg (by omega)]
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  rw [hIcc, Finset.sum_pair (by decide)]
  simp only [Nat.reduceSub, coeff_inv_zero_eq, coeff_inv_one g hg]
  field_simp
  ring

/-- **Proposition 1.2** (label: `ratkaiseminen`, `main.tex:121-125`): the `n`-th coefficient of
`g⁻¹` is uniquely determined by the coefficients `b₀, b₁, ..., bₙ` of `g` (when `b₀ ≠ 0`). -/
theorem coeff_inv_eq_of_eq_le {g₁ g₂ : PowerSeries ℝ}
    (hg₁ : PowerSeries.constantCoeff g₁ ≠ 0) :
    ∀ n : ℕ, (∀ k ≤ n, PowerSeries.coeff k g₁ = PowerSeries.coeff k g₂) →
      PowerSeries.coeff n g₁⁻¹ = PowerSeries.coeff n g₂⁻¹ := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro heq
    have h0 : PowerSeries.constantCoeff g₁ = PowerSeries.constantCoeff g₂ := by
      simpa only [PowerSeries.coeff_zero_eq_constantCoeff_apply] using heq 0 (Nat.zero_le n)
    have hg₂ : PowerSeries.constantCoeff g₂ ≠ 0 := h0 ▸ hg₁
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [coeff_inv_zero_eq, h0]
    · rw [coeff_inv_recurrence g₁ hg₁ hn, coeff_inv_recurrence g₂ hg₂ hn, h0]
      congr 2
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_Icc] at hk
      rw [heq k hk.2, ih (n - k) (by omega) (fun j hj ↦ heq j (by omega))]

/-! ### Kaluza's Sign Criterion -/

private lemma coeff_inv_eq_kaluzaRenewalCoeff {a : ℕ → ℝ} (ha0 : a 0 ≠ 0) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.mk a)⁻¹ =
      if n = 0 then (a 0)⁻¹ else -(a 0)⁻¹ * Real.kaluzaRenewalCoeff (fun k ↦ a k / a 0) n := by
  let c : ℕ → ℝ := fun k ↦ a k / a 0
  have hc0 : c 0 = 1 := div_self ha0
  let b : ℕ → ℝ := fun k ↦ if k = 0 then (a 0)⁻¹ else -(a 0)⁻¹ * Real.kaluzaRenewalCoeff c k
  have hmul : PowerSeries.mk b * PowerSeries.mk a = 1 := by
    ext m
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_one]
    simp_rw [PowerSeries.coeff_mk]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ b i * a j)]
    have hren := Real.kaluzaRenewalCoeff_renewal_eq hc0 m
    have h0_mem : (0 : ℕ) ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.succ_pos m)
    have hsum_eq :
        ∑ k ∈ Finset.range (m + 1), b k * a (m - k) =
          c m - ∑ k ∈ Finset.range (m + 1), c (m - k) * Real.kaluzaRenewalCoeff c k := by
      rw [← Finset.add_sum_erase _ _ h0_mem, ← Finset.add_sum_erase _ _ h0_mem]
      simp only [b, c, ite_true, Nat.sub_zero, Real.kaluzaRenewalCoeff_zero, mul_zero, zero_add]
      have hterm :
          ∑ x ∈ (Finset.range (m + 1)).erase 0,
              (if x = 0 then (a 0)⁻¹ else -(a 0)⁻¹ * Real.kaluzaRenewalCoeff c x) * a (m - x) =
            -(∑ x ∈ (Finset.range (m + 1)).erase 0,
              a (m - x) / a 0 * Real.kaluzaRenewalCoeff c x) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
        simp only [hx0, ite_false]
        ring
      rw [hterm]
      ring
    rw [hsum_eq, hren]
    ring
  have hconst : PowerSeries.constantCoeff (PowerSeries.mk a) ≠ 0 := by
    rw [PowerSeries.constantCoeff_mk]
    exact ha0
  have hinv_eq : (PowerSeries.mk a)⁻¹ = PowerSeries.mk b :=
    (PowerSeries.inv_eq_iff_mul_eq_one hconst).mpr hmul
  rw [hinv_eq, PowerSeries.coeff_mk]

/-- **Theorem 1.3: Kaluza's Sign Criterion** (label: `Kaluza1`, Eq. (1.4), label: `Kaluza2`,
`main.tex:150-161`): if `a : ℕ → ℝ` is positive and log-convex, then the reciprocal of
`PowerSeries.mk a` has positive constant term `(a 0)⁻¹` and non-positive coefficients for all
`n ≥ 1`, hence satisfies `HasKaluzaSignProperty`. -/
theorem kaluza_sign_criterion {a : ℕ → ℝ} (hpos : ∀ n : ℕ, 0 < a n)
    (hlog : Combinatorics.IsLogConvexSeq a) :
    0 < PowerSeries.coeff 0 (PowerSeries.mk a)⁻¹ ∧
      PowerSeries.coeff 0 (PowerSeries.mk a)⁻¹ = (a 0)⁻¹ ∧
      (∀ n : ℕ, 1 ≤ n → PowerSeries.coeff n (PowerSeries.mk a)⁻¹ ≤ 0) ∧
      HasKaluzaSignProperty (PowerSeries.mk a) := by
  let c : ℕ → ℝ := fun n ↦ a n / a 0
  have ha0 : 0 < a 0 := hpos 0
  have hc0 : c 0 = 1 := div_self ha0.ne'
  have hcpos : ∀ n : ℕ, 0 < c n := fun n ↦ div_pos (hpos n) ha0
  have hlog' := Combinatorics.isLogConvexSeq_iff_succ.mp hlog
  have hmono : Monotone (fun n : ℕ ↦ c (n + 1) / c n) := by
    refine monotone_nat_of_le_succ fun n ↦ ?_
    have hdiv : ∀ k, c (k + 1) / c k = a (k + 1) / a k := fun k ↦ by
      simp only [c]
      field_simp [ha0.ne', (hpos k).ne']
    rw [hdiv n, hdiv (n + 1), div_le_div_iff₀ (hpos n) (hpos (n + 1))]
    simpa [sq, mul_comm] using hlog' n
  have hq_nonneg : ∀ n : ℕ, 0 ≤ Real.kaluzaRenewalCoeff c n :=
    Real.kaluzaRenewalCoeff_nonneg hc0 hcpos hmono
  have hconst : PowerSeries.constantCoeff (PowerSeries.mk a) ≠ 0 := by
    rw [PowerSeries.constantCoeff_mk]
    exact ha0.ne'
  have h0_eq : PowerSeries.coeff 0 (PowerSeries.mk a)⁻¹ = (a 0)⁻¹ := by
    simp [coeff_inv_eq_kaluzaRenewalCoeff ha0.ne']
  have hnonpos : ∀ n : ℕ, 1 ≤ n → PowerSeries.coeff n (PowerSeries.mk a)⁻¹ ≤ 0 := by
    intro n hn
    rw [coeff_inv_eq_kaluzaRenewalCoeff ha0.ne' n]
    have hn0 : n ≠ 0 := by omega
    simp only [hn0, ite_false]
    nlinarith [inv_pos.mpr ha0, hq_nonneg n]
  exact ⟨h0_eq ▸ inv_pos.mpr ha0, h0_eq, hnonpos, ⟨hconst, hnonpos⟩⟩

/-- Analytic reciprocal-series consequence of Kaluza's sign criterion: if a positive log-convex
Maclaurin series $\sum_{n \ge 0} a_n x^n$ converges for $|x| < r$ ($r > 0$), then its reciprocal
power series also converges for $|x| < r$ to $(\sum_{n \ge 0} a_n x^n)^{-1}$, and the function
$x \mapsto (\sum_{n \ge 0} a_n x^n)^{-1}$ is antitone on $(0, r)$. -/
theorem kaluza_inv_tsum_and_antitoneOn {a : ℕ → ℝ} {r : ℝ} (hr : 0 < r)
    (hpos : ∀ n : ℕ, 0 < a n) (hlog : Combinatorics.IsLogConvexSeq a)
    (hconv : ∀ x : ℝ, |x| < r → Summable (fun n : ℕ ↦ a n * x ^ n)) :
    (∀ x : ℝ, |x| < r →
      Summable (fun n : ℕ ↦ PowerSeries.coeff n (PowerSeries.mk a)⁻¹ * x ^ n) ∧
        (∑' n : ℕ, a n * x ^ n)⁻¹ =
          ∑' n : ℕ, PowerSeries.coeff n (PowerSeries.mk a)⁻¹ * x ^ n) ∧
      AntitoneOn (fun x : ℝ ↦ (∑' n : ℕ, a n * x ^ n)⁻¹) (Set.Ioo 0 r) := by
  let c : ℕ → ℝ := fun n ↦ a n / a 0
  have ha0 : 0 < a 0 := hpos 0
  have hc0 : c 0 = 1 := div_self ha0.ne'
  have hcpos : ∀ n : ℕ, 0 < c n := fun n ↦ div_pos (hpos n) ha0
  have hlog' := Combinatorics.isLogConvexSeq_iff_succ.mp hlog
  have hratio_eq : ∀ n : ℕ, c (n + 1) / c n = a (n + 1) / a n := fun n ↦ by
    simp only [c]
    field_simp [ha0.ne', (hpos n).ne']
  have hmono : Monotone (fun n : ℕ ↦ c (n + 1) / c n) := by
    refine monotone_nat_of_le_succ fun n ↦ ?_
    rw [hratio_eq, hratio_eq, div_le_div_iff₀ (hpos n) (hpos (n + 1))]
    simpa [sq, mul_comm] using hlog' n
  have hbound : ∀ n : ℕ, c (n + 1) / c n ≤ 1 / r := by
    intro n
    by_contra hlt
    push Not at hlt
    rw [hratio_eq] at hlt
    have hinv_lt : a n / a (n + 1) < r := by
      rw [div_lt_iff₀ (hpos (n + 1))]
      have := (div_lt_div_iff₀ hr (hpos n)).mp hlt
      linarith
    obtain ⟨x, hx1, hx2⟩ := exists_between hinv_lt
    have hx_pos : 0 < x := lt_trans (div_pos (hpos n) (hpos (n + 1))) hx1
    have hxsumm : Summable (fun m : ℕ ↦ a m * x ^ m) :=
      hconv x (by rw [abs_of_pos hx_pos]; exact hx2)
    have hlim := hxsumm.tendsto_atTop_zero
    have hge : ∀ k : ℕ, a n * x ^ n ≤ a (n + k) * x ^ (n + k) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        refine le_trans ih ?_
        have hstep : a (n + k) / a (n + k + 1) ≤ a n / a (n + 1) := by
          have hm := hmono (Nat.le_add_right n k)
          dsimp only at hm
          rw [hratio_eq, hratio_eq] at hm
          have h1 := (div_le_div_iff₀ (hpos n) (hpos (n + k))).mp hm
          rw [div_le_div_iff₀ (hpos (n + k + 1)) (hpos (n + 1))]
          linarith
        have hrat : 1 ≤ a (n + k + 1) / a (n + k) * x := by
          have h1 : a (n + k) / a (n + k + 1) < x := lt_of_le_of_lt hstep hx1
          rw [div_lt_iff₀ (hpos (n + k + 1))] at h1
          rw [div_mul_eq_mul_div, one_le_div (hpos (n + k))]
          linarith
        have hmul : a (n + k) * x ^ (n + k) * 1 ≤
            a (n + k) * x ^ (n + k) * (a (n + k + 1) / a (n + k) * x) :=
          mul_le_mul_of_nonneg_left hrat (mul_nonneg (hpos _).le (pow_nonneg hx_pos.le _))
        have hrew : a (n + k) * x ^ (n + k) * (a (n + k + 1) / a (n + k) * x) =
            a (n + (k + 1)) * x ^ (n + (k + 1)) := by
          rw [show n + (k + 1) = (n + k) + 1 by omega, pow_succ]
          field_simp [(hpos (n + k)).ne']
        linarith
    have hpos_term : 0 < a n * x ^ n := mul_pos (hpos n) (pow_pos hx_pos n)
    have hev : ∀ᶠ m in atTop, a m * x ^ m < a n * x ^ n :=
      (tendsto_order.mp hlim).2 (a n * x ^ n) hpos_term
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev
    exact not_le_of_gt (hN (n + N) (Nat.le_add_left N n)) (hge N)
  have hk : Real.IsKaluzaSeq (1 / r) c :=
    Real.isKaluzaSeq_iff.mpr ⟨div_pos one_pos hr, hc0, hcpos, hmono, hbound⟩
  let b : ℕ → ℝ := fun n ↦
    if n = 0 then (a 0)⁻¹ else -(a 0)⁻¹ * Real.kaluzaRenewalCoeff c n
  have hinv_eq : ∀ n, PowerSeries.coeff n (PowerSeries.mk a)⁻¹ = b n :=
    coeff_inv_eq_kaluzaRenewalCoeff ha0.ne'
  have hseries :
      ∀ x : ℝ, |x| < r →
        Summable (fun n : ℕ ↦ PowerSeries.coeff n (PowerSeries.mk a)⁻¹ * x ^ n) ∧
          (∑' n : ℕ, a n * x ^ n)⁻¹ =
            ∑' n : ℕ, PowerSeries.coeff n (PowerSeries.mk a)⁻¹ * x ^ n := by
    intro x hx
    have hnorm : ‖(x : ℂ)‖ < 1 / (1 / r) := by
      rw [one_div_one_div, Complex.norm_real, _root_.Real.norm_eq_abs]
      exact hx
    have hq_norm := Real.summable_kaluzaRenewalCoeff_powerSeries_norm hk hnorm
    have hq_real : Summable (fun n : ℕ ↦ Real.kaluzaRenewalCoeff c n * x ^ n) := by
      refine Summable.of_norm ?_
      refine hq_norm.congr fun n ↦ ?_
      rw [_root_.Real.norm_eq_abs, abs_mul, abs_pow, Complex.norm_real, _root_.Real.norm_eq_abs,
        abs_of_nonneg (Real.kaluzaRenewalCoeff_nonneg hc0 hcpos hmono n)]
    have hb_summ : Summable (fun n : ℕ ↦ b n * x ^ n) := by
      have hscale : Summable (fun n : ℕ ↦ -(a 0)⁻¹ * (Real.kaluzaRenewalCoeff c n * x ^ n)) :=
        hq_real.mul_left (-(a 0)⁻¹)
      have hdiff : (fun n : ℕ ↦ b n * x ^ n) =ᶠ[cofinite]
          (fun n : ℕ ↦ -(a 0)⁻¹ * (Real.kaluzaRenewalCoeff c n * x ^ n)) := by
        change ∀ᶠ n : ℕ in cofinite,
          b n * x ^ n = -(a 0)⁻¹ * (Real.kaluzaRenewalCoeff c n * x ^ n)
        rw [Filter.eventually_cofinite]
        refine (Set.finite_singleton (0 : ℕ)).subset fun n hn ↦ ?_
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff] at hn ⊢
        by_contra hn0
        apply hn
        simp only [b, hn0, ite_false]
        ring
      exact (summable_congr_cofinite hdiff).mpr hscale
    have htsum_b :
        ∑' n : ℕ, b n * x ^ n = (a 0)⁻¹ * (1 - ∑' n : ℕ, Real.kaluzaRenewalCoeff c n * x ^ n) := by
      rw [hb_summ.tsum_eq_zero_add, hq_real.tsum_eq_zero_add]
      simp only [b, ite_true, pow_zero, mul_one, Real.kaluzaRenewalCoeff_zero, zero_add]
      have hshift :
          ∑' n : ℕ, b (n + 1) * x ^ (n + 1) =
            -(a 0)⁻¹ * ∑' n : ℕ, Real.kaluzaRenewalCoeff c (n + 1) * x ^ (n + 1) := by
        rw [← tsum_mul_left]
        refine tsum_congr fun n ↦ ?_
        simp only [b, Nat.succ_ne_zero, ite_false]
        ring
      rw [hshift]
      ring
    have hC := Real.tsum_kaluza_eq_inv_range hk hnorm
    have hC_lhs :
        ∑' n : ℕ, (c n : ℂ) * (x : ℂ) ^ n = ((∑' n : ℕ, c n * x ^ n : ℝ) : ℂ) := by
      rw [Complex.ofReal_tsum]
      exact tsum_congr fun n ↦ by push_cast; rfl
    have hC_rhs :
        ∑' n : ℕ, (Real.kaluzaRenewalCoeff c n : ℂ) * (x : ℂ) ^ n =
          ((∑' n : ℕ, Real.kaluzaRenewalCoeff c n * x ^ n : ℝ) : ℂ) := by
      rw [Complex.ofReal_tsum]
      exact tsum_congr fun n ↦ by push_cast; rfl
    rw [hC_lhs, hC_rhs] at hC
    have hreal_eq :
        ∑' n : ℕ, c n * x ^ n = (1 - ∑' n : ℕ, Real.kaluzaRenewalCoeff c n * x ^ n)⁻¹ := by
      exact_mod_cast hC
    have ha_tsum : ∑' n : ℕ, a n * x ^ n = a 0 * ∑' n : ℕ, c n * x ^ n := by
      rw [← tsum_mul_left]
      exact tsum_congr fun n ↦ by simp only [c]; field_simp [ha0.ne']
    have hinv_tsum : (∑' n : ℕ, a n * x ^ n)⁻¹ = ∑' n : ℕ, b n * x ^ n := by
      rw [ha_tsum, hreal_eq, mul_inv, inv_inv, htsum_b]
    refine ⟨hb_summ.congr fun n ↦ by rw [hinv_eq n], ?_⟩
    rw [hinv_tsum]
    exact tsum_congr fun n ↦ by rw [hinv_eq n]
  refine ⟨hseries, ?_⟩
  intro x hx y hy hxy
  have hx_abs : |x| < r := by rw [abs_of_pos hx.1]; exact hx.2
  have hy_abs : |y| < r := by rw [abs_of_pos hy.1]; exact hy.2
  have hsx := hconv x hx_abs
  have hsy := hconv y hy_abs
  have hfx_pos : 0 < ∑' n : ℕ, a n * x ^ n := by
    have hle : a 0 * x ^ 0 ≤ ∑' n : ℕ, a n * x ^ n :=
      hsx.le_tsum 0 fun n _ ↦ mul_nonneg (hpos n).le (pow_nonneg hx.1.le n)
    have hle' : a 0 ≤ ∑' n : ℕ, a n * x ^ n := by simpa only [pow_zero, mul_one] using hle
    exact lt_of_lt_of_le ha0 hle'
  have hfle : ∑' n : ℕ, a n * x ^ n ≤ ∑' n : ℕ, a n * y ^ n :=
    hsx.tsum_le_tsum (fun n ↦
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1.le hxy n) (hpos n).le) hsy
  exact inv_anti₀ hfx_pos hfle

/-! ### Gaussian Hypergeometric Formal Power Series Bridge -/

/-- The formal Gaussian hypergeometric power series ${}_2F_1(a, b; c; x)$ with coefficients
`ordinaryHypergeometricCoefficient a b c`. -/
noncomputable def hypergeomSeries (a b c : ℝ) : PowerSeries ℝ :=
  PowerSeries.mk (ordinaryHypergeometricCoefficient a b c)

/-- Definitional equation for `hypergeomSeries`. -/
lemma hypergeomSeries_def (a b c : ℝ) :
    hypergeomSeries a b c = PowerSeries.mk (ordinaryHypergeometricCoefficient a b c) := by
  rfl

@[simp]
lemma coeff_hypergeomSeries (a b c : ℝ) (n : ℕ) :
    PowerSeries.coeff n (hypergeomSeries a b c) = ordinaryHypergeometricCoefficient a b c n := by
  rw [hypergeomSeries_def, PowerSeries.coeff_mk]

@[simp]
lemma constantCoeff_hypergeomSeries (a b c : ℝ) :
    PowerSeries.constantCoeff (hypergeomSeries a b c) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_hypergeomSeries,
    ordinaryHypergeometricCoefficient]
  simp

/-- Degree-0 coefficient of `hypergeomSeries a b c` equals `1`. -/
lemma coeff_hypergeomSeries_zero (a b c : ℝ) :
    PowerSeries.coeff 0 (hypergeomSeries a b c) = 1 := by
  rw [coeff_hypergeomSeries]
  simp [ordinaryHypergeometricCoefficient]

/-- Degree-1 coefficient of `hypergeomSeries a b c` equals `a * b / c`. -/
lemma coeff_hypergeomSeries_one (a b c : ℝ) :
    PowerSeries.coeff 1 (hypergeomSeries a b c) = a * b / c := by
  rw [coeff_hypergeomSeries]
  simp [ordinaryHypergeometricCoefficient, div_eq_mul_inv]

/-- Degree-2 coefficient of `hypergeomSeries a b c` equals
`a * (a + 1) * b * (b + 1) / (2 * (c * (c + 1)))`. -/
lemma coeff_hypergeomSeries_two (a b c : ℝ) :
    PowerSeries.coeff 2 (hypergeomSeries a b c) =
      a * (a + 1) * b * (b + 1) / (2 * (c * (c + 1))) := by
  rw [coeff_hypergeomSeries]
  simp only [ordinaryHypergeometricCoefficient, Nat.factorial_two, Nat.cast_ofNat,
    ascPochhammer_succ_eval, ascPochhammer_one, Polynomial.eval_X, Nat.cast_one,
    div_eq_mul_inv, mul_inv]
  ring

/-- Step recurrence for `ordinaryHypergeometricCoefficient`:
`α (n + 1) = α n * ((a + n) * (b + n)) / ((c + n) * (n + 1))`. -/
theorem ordinaryHypergeometricCoefficient_succ (a b c : ℝ) (n : ℕ) :
    ordinaryHypergeometricCoefficient a b c (n + 1) =
      ordinaryHypergeometricCoefficient a b c n * ((a + n) * (b + n)) /
        ((c + n) * ((n : ℝ) + 1)) := by
  simp only [ordinaryHypergeometricCoefficient, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_add, Nat.cast_one, ascPochhammer_succ_eval, div_eq_mul_inv, mul_inv]
  ring

/-- Positivity of `ordinaryHypergeometricCoefficient a b c n` when `a, b, c > 0`. -/
theorem ordinaryHypergeometricCoefficient_pos {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (n : ℕ) : 0 < ordinaryHypergeometricCoefficient a b c n := by
  simp only [ordinaryHypergeometricCoefficient]
  have h1 : (0 : ℝ) < (n.factorial : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos n))
  have h2 : 0 < (ascPochhammer ℝ n).eval a := ascPochhammer_pos n a ha
  have h3 : 0 < (ascPochhammer ℝ n).eval b := ascPochhammer_pos n b hb
  have h4 : 0 < ((ascPochhammer ℝ n).eval c)⁻¹ := inv_pos.mpr (ascPochhammer_pos n c hc)
  positivity

/-- Agreement of Mathlib's `₂F₁ a b c x` with the infinite sum of `hypergeomSeries` terms. -/
theorem ordinaryHypergeometric_eq_tsum_coeff (a b c x : ℝ) :
    ₂F₁ a b c x = ∑' n : ℕ, PowerSeries.coeff n (hypergeomSeries a b c) * x ^ n := by
  rw [ordinaryHypergeometric_eq_tsum]
  refine tsum_congr fun n ↦ ?_
  rw [coeff_hypergeomSeries, ordinaryHypergeometricCoefficient, smul_eq_mul]

/-- Summability of the Gaussian hypergeometric series on `|x| < 1` for positive parameters
`a, b, c > 0`. -/
theorem summable_hypergeomSeries_mul_pow {a b c x : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hx : |x| < 1) :
    Summable (fun n : ℕ ↦ ordinaryHypergeometricCoefficient a b c n * x ^ n) := by
  have habc : ∀ kn : ℕ, (kn : ℝ) ≠ -a ∧ (kn : ℝ) ≠ -b ∧ (kn : ℝ) ≠ -c := fun kn ↦
    ⟨by linarith [Nat.cast_nonneg (α := ℝ) kn], by linarith [Nat.cast_nonneg (α := ℝ) kn],
      by linarith [Nat.cast_nonneg (α := ℝ) kn]⟩
  have hrad : (ordinaryHypergeometricSeries ℝ a b c).radius = 1 :=
    ordinaryHypergeometricSeries_radius_eq_one ℝ a b c habc
  have hx_mem : x ∈ Metric.eball (0 : ℝ) (ordinaryHypergeometricSeries ℝ a b c).radius := by
    rw [Metric.mem_eball, edist_zero_right, hrad, eNorm_eq_nnNorm]
    have hnn : ‖x‖₊ < (1 : NNReal) := by
      rw [← NNReal.coe_lt_coe]
      simpa [_root_.Real.norm_eq_abs] using hx
    exact_mod_cast hnn
  have hs := (ordinaryHypergeometricSeries ℝ a b c).summable hx_mem
  refine hs.congr fun n ↦ ?_
  rw [ordinaryHypergeometricSeries_apply_eq, smul_eq_mul, ordinaryHypergeometricCoefficient]

/-! ### Formal Real Powers of Normalized Power Series -/

/-- The formal real power $[f(x)]^\alpha = (1 + (f(x) - 1))^\alpha$ of a formal power series
$f \in \mathbb{R}\llbracket X \rrbracket$, defined via substitution into Mathlib's
`PowerSeries.binomialSeries`. -/
noncomputable def rpowSeries (f : PowerSeries ℝ) (α : ℝ) : PowerSeries ℝ :=
  (PowerSeries.binomialSeries ℝ α).subst (f - 1)

/-- Definitional equation for `rpowSeries`. -/
lemma rpowSeries_def (f : PowerSeries ℝ) (α : ℝ) :
    rpowSeries f α = (PowerSeries.binomialSeries ℝ α).subst (f - 1) := by
  rfl

private lemma hasSubst_sub_one {f : PowerSeries ℝ} (hf : PowerSeries.constantCoeff f = 1) :
    PowerSeries.HasSubst (f - 1) :=
  PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [hf])

/-- Constant coefficient of `rpowSeries f α` is `1` when `constantCoeff f = 1`. -/
@[simp]
lemma constantCoeff_rpowSeries {f : PowerSeries ℝ} (hf : PowerSeries.constantCoeff f = 1)
    (α : ℝ) : PowerSeries.constantCoeff (rpowSeries f α) = 1 := by
  have h0 : PowerSeries.constantCoeff (f - 1) = 0 := by simp [hf]
  rw [rpowSeries_def, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    PowerSeries.coeff_subst' (hasSubst_sub_one hf)]
  have hsupp : ∀ d : ℕ, d ≠ 0 →
      PowerSeries.coeff d (PowerSeries.binomialSeries ℝ α) • PowerSeries.coeff 0 ((f - 1) ^ d) =
        0 := by
    intro d hd
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow, h0, zero_pow hd, smul_zero]
  rw [finsum_eq_single _ 0 hsupp]
  simp

/-- Exponent addition law: `rpowSeries f (α + β) = rpowSeries f α * rpowSeries f β`. -/
theorem rpowSeries_add {f : PowerSeries ℝ} (hf : PowerSeries.constantCoeff f = 1) (α β : ℝ) :
    rpowSeries f (α + β) = rpowSeries f α * rpowSeries f β := by
  rw [rpowSeries_def, rpowSeries_def, rpowSeries_def, PowerSeries.binomialSeries_add,
    ← PowerSeries.coe_substAlgHom (R := ℝ) (hasSubst_sub_one hf), map_mul]

/-- Zeroth formal power equals `1`. -/
@[simp]
theorem rpowSeries_zero {f : PowerSeries ℝ} (hf : PowerSeries.constantCoeff f = 1) :
    rpowSeries f 0 = 1 := by
  rw [rpowSeries_def, PowerSeries.binomialSeries_zero,
    ← PowerSeries.coe_substAlgHom (R := ℝ) (hasSubst_sub_one hf), map_one]

/-- First formal power equals `f`. -/
@[simp]
theorem rpowSeries_one {f : PowerSeries ℝ} (hf : PowerSeries.constantCoeff f = 1) :
    rpowSeries f 1 = f := by
  have h1 : PowerSeries.binomialSeries ℝ (1 : ℝ) = 1 + PowerSeries.X := by
    simpa using PowerSeries.binomialSeries_nat (R := ℝ) (A := ℝ) 1
  rw [rpowSeries_def, h1, ← PowerSeries.coe_substAlgHom (R := ℝ) (hasSubst_sub_one hf),
    map_add, map_one, PowerSeries.coe_substAlgHom (R := ℝ) (hasSubst_sub_one hf),
    PowerSeries.subst_X (hasSubst_sub_one hf)]
  ring

/-- The reciprocal of `rpowSeries f α` is `rpowSeries f (-α)`. -/
theorem rpowSeries_inv {f : PowerSeries ℝ} (hf : PowerSeries.constantCoeff f = 1) (α : ℝ) :
    (rpowSeries f α)⁻¹ = rpowSeries f (-α) := by
  have hconst : PowerSeries.constantCoeff (rpowSeries f α) ≠ 0 := by
    rw [constantCoeff_rpowSeries hf α]
    exact one_ne_zero
  rw [PowerSeries.inv_eq_iff_mul_eq_one hconst, ← rpowSeries_add hf, neg_add_cancel,
    rpowSeries_zero hf]

/-- The square of `rpowSeries f (1 / 2)` recovers `f`. -/
theorem rpowSeries_sq_half {f : PowerSeries ℝ} (hf : PowerSeries.constantCoeff f = 1) :
    rpowSeries f (1 / 2) ^ 2 = f := by
  rw [sq, ← rpowSeries_add hf]
  norm_num [rpowSeries_one hf]

/-- Finite-sum formula for the `n`-th coefficient of `rpowSeries f α` when `constantCoeff f = 1`. -/
theorem coeff_rpowSeries_eq_sum {f : PowerSeries ℝ} (hf : PowerSeries.constantCoeff f = 1)
    (α : ℝ) (n : ℕ) :
    PowerSeries.coeff n (rpowSeries f α) =
      ∑ d ∈ Finset.range (n + 1), Ring.choose α d * PowerSeries.coeff n ((f - 1) ^ d) := by
  rw [rpowSeries_def, PowerSeries.coeff_subst' (hasSubst_sub_one hf)]
  have hzero : ∀ d : ℕ, d ∉ Finset.range (n + 1) →
      PowerSeries.coeff d (PowerSeries.binomialSeries ℝ α) • PowerSeries.coeff n ((f - 1) ^ d) =
        0 := by
    intro d hd
    rw [Finset.mem_range, not_lt] at hd
    have hcoeff0 : PowerSeries.coeff n ((f - 1) ^ d) = 0 := by
      have h0 : PowerSeries.constantCoeff (f - 1) = 0 := by simp [hf]
      have hdvd : PowerSeries.X ^ d ∣ (f - 1) ^ d := by
        refine pow_dvd_pow_of_dvd ?_ d
        rw [PowerSeries.X_dvd_iff]
        exact h0
      obtain ⟨q, hq⟩ := hdvd
      rw [hq, PowerSeries.coeff_X_pow_mul']
      exact ite_eq_right (fun hle ↦ by omega)
    rw [hcoeff0, smul_zero]
  rw [finsum_eq_sum_of_support_subset _ (fun d hd ↦ by
    by_contra hnot
    exact hd (hzero d hnot))]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  simp [PowerSeries.binomialSeries_coeff]

end Papers.arxiv_1010_5337
