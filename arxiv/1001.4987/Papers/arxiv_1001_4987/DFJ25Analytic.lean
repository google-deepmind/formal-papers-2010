module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin E. Dyer, Leslie Ann Goldberg, Markus
   Jalsenius, David Richerby, "The Complexity of Approximating Bounded-Degree Boolean #CSP
   (Extended Abstract)", arXiv:1001.4987, https://arxiv.org/abs/1001.4987. Original paper
   copyright (c) 2010 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1001_4987.ExpanderMatchings
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Analytic entropy inequalities and maximal matching for the DFJ02 blowup

This module proves the three piecewise elementary bounds on
`dfjF a = 10 * binEnt a + 9 * Real.log (1 + (1 - a) ^ 20)` used in the Dyer–Frieze–Jerrum
degree-25 blowup analysis, together with a greedy maximal matching decomposition on induced
subgraphs.

## Main definitions

* `Papers.arxiv_1001_4987.dfjF`

## Main results

* `Papers.arxiv_1001_4987.dfjF_unmatched_le`
* `Papers.arxiv_1001_4987.dfjF_indep_le`
* `Papers.arxiv_1001_4987.dfjF_matched_le`
* `Papers.arxiv_1001_4987.exists_maximal_matching`
-/

public section

namespace Papers.arxiv_1001_4987

/-! ### Derivative-free DFJ02 analytic bounds for `f(a) = 10 H(a) + 9 log(1 + (1 - a)^20)` -/

/-- The single-vertex DFJ02 entropy-plus-right-block exponent `10 H(a) + 9 log(1 + (1 - a)^20)`. -/
noncomputable def dfjF (a : ℝ) : ℝ :=
  10 * binEnt a + 9 * Real.log (1 + (1 - a) ^ 20)

theorem dfjF_eq (a : ℝ) : dfjF a = 10 * binEnt a + 9 * Real.log (1 + (1 - a) ^ 20) := by rfl

private theorem binEnt_mono_Icc_left {x y : ℝ} (hx0 : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1 / 2) :
    binEnt x ≤ binEnt y := by
  have hmono : MonotoneOn binEnt (Set.Icc 0 (1 / 2)) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2)) continuous_binEnt.continuousOn
      (fun p hp => by
        rw [interior_Icc] at hp
        exact (hasDerivAt_binEnt hp.1 (by linarith [hp.2])).differentiableAt.differentiableWithinAt)
      (fun p hp => by
        rw [interior_Icc] at hp
        rw [(hasDerivAt_binEnt hp.1 (by linarith [hp.2])).deriv]
        have h1 : (1 : ℝ) ≤ (1 - p) / p := (one_le_div hp.1).mpr (by linarith [hp.2])
        exact Real.log_nonneg h1)
  exact hmono ⟨hx0, by linarith⟩ ⟨by linarith, hy⟩ hxy

private theorem binEnt_le_log_two (a : ℝ) : binEnt a ≤ Real.log 2 := by
  by_cases ha : a ∈ Set.Ioo (0 : ℝ) 1
  · by_cases hhalf : a ≤ 1 / 2
    · calc binEnt a ≤ binEnt (1 / 2) := binEnt_mono_Icc_left ha.1.le hhalf le_rfl
        _ = Real.log 2 := by
            rw [binEnt_of_mem_Ioo (by norm_num) (by norm_num)]
            have h1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
            rw [h1, one_div, Real.log_inv]; ring
    · calc binEnt a = binEnt (1 - a) := (binEnt_symm a).symm
        _ ≤ binEnt (1 / 2) := binEnt_mono_Icc_left (by linarith [ha.2]) (by linarith) le_rfl
        _ = Real.log 2 := by
            rw [binEnt_of_mem_Ioo (by norm_num) (by norm_num)]
            have h1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
            rw [h1, one_div, Real.log_inv]; ring
  · have ha' : a ≤ 0 ∨ 1 ≤ a := by
      simp only [Set.mem_Ioo, not_and_or, not_lt] at ha; exact ha
    rw [binEnt_eq_zero_of_not_mem_Ioo ha']
    exact Real.log_nonneg (by norm_num)

private theorem binEnt_le_mul_one_sub_log {a : ℝ} (h0 : 0 < a) (h1 : a < 1) :
    binEnt a ≤ a * (1 - Real.log a) := by
  rw [binEnt_of_mem_Ioo h0 h1]
  have h1a : 0 < 1 - a := by linarith
  have hlog : -(1 - a) * Real.log (1 - a) ≤ a := by
    have hle := Real.log_le_sub_one_of_pos (inv_pos.mpr h1a)
    rw [Real.log_inv] at hle
    have hmul := mul_le_mul_of_nonneg_left hle h1a.le
    have hsimp : (1 - a) * ((1 - a)⁻¹ - 1) = a := by field_simp [h1a.ne']; ring
    linarith
  linarith

private theorem mul_log_div_le_div_exp {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    a * Real.log (c / a) ≤ c / Real.exp 1 := by
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have hle := Real.log_le_sub_one_of_pos (div_pos hc (mul_pos he ha))
  rw [Real.log_div hc.ne' (mul_pos he ha).ne', Real.log_mul he.ne' ha.ne', Real.log_exp] at hle
  have h1 : Real.log (c / a) ≤ c / (Real.exp 1 * a) := by
    rw [Real.log_div hc.ne' ha.ne']; linarith
  have h2 := mul_le_mul_of_nonneg_left h1 ha.le
  have hsimp : a * (c / (Real.exp 1 * a)) = c / Real.exp 1 := by field_simp [ha.ne', he.ne']
  linarith

private theorem binEnt_le_rat_mul_log_two {p q a b : ℕ} (hp : 0 < p) (hpq : p < q) (hb : 0 < b)
    (hpow : (q : ℝ) ^ (b * q) ≤ (p : ℝ) ^ (b * p) * ((q - p : ℕ) : ℝ) ^ (b * (q - p)) *
      (2 : ℝ) ^ (a * q)) :
    binEnt ((p : ℝ) / q) ≤ ((a : ℝ) / b) * Real.log 2 := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hqR : (0 : ℝ) < q := by exact_mod_cast (lt_trans hp hpq)
  have hqpR : (0 : ℝ) < (q - p : ℕ) := by exact_mod_cast Nat.sub_pos_of_lt hpq
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have h01 : (p : ℝ) / q < 1 := (div_lt_one hqR).mpr (by exact_mod_cast hpq)
  have hsub : 1 - (p : ℝ) / q = ((q - p : ℕ) : ℝ) / q := by
    rw [Nat.cast_sub hpq.le]; field_simp [hqR.ne']
  rw [binEnt_of_mem_Ioo (div_pos hpR hqR) h01, hsub]
  have hden_pos : (0 : ℝ) < (p : ℝ) ^ (b * p) * ((q - p : ℕ) : ℝ) ^ (b * (q - p)) := by positivity
  have hdiv : (q : ℝ) ^ (b * q) / ((p : ℝ) ^ (b * p) * ((q - p : ℕ) : ℝ) ^ (b * (q - p))) ≤
      (2 : ℝ) ^ (a * q) := (div_le_iff₀ hden_pos).mpr (by linarith)
  have hlog := Real.log_le_log (div_pos (by positivity) hden_pos) hdiv
  rw [Real.log_div (by positivity) hden_pos.ne', Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow] at hlog
  have hbq : (b * q : ℕ) = b * p + b * (q - p) := by
    rw [← Nat.mul_add, Nat.add_sub_of_le hpq.le]
  have hbqR : ((b * q : ℕ) : ℝ) = ((b * p : ℕ) : ℝ) + ((b * (q - p) : ℕ) : ℝ) := by
    exact_mod_cast hbq
  have hL : (b : ℝ) * q * (-((p : ℝ) / q) * Real.log ((p : ℝ) / q) -
      ((q - p : ℕ) : ℝ) / q * Real.log (((q - p : ℕ) : ℝ) / q)) =
      ((b * q : ℕ) : ℝ) * Real.log q - (((b * p : ℕ) : ℝ) * Real.log p +
        ((b * (q - p) : ℕ) : ℝ) * Real.log ((q - p : ℕ) : ℝ)) := by
    rw [Real.log_div hpR.ne' hqR.ne', Real.log_div hqpR.ne' hqR.ne', hbqR]
    push_cast; field_simp [hqR.ne']; ring
  have hR : (b : ℝ) * q * (((a : ℝ) / b) * Real.log 2) = ((a * q : ℕ) : ℝ) * Real.log 2 := by
    push_cast; field_simp [hbR.ne']
  have hmul : (b : ℝ) * q * (-((p : ℝ) / q) * Real.log ((p : ℝ) / q) -
      ((q - p : ℕ) : ℝ) / q * Real.log (((q - p : ℕ) : ℝ) / q)) ≤
      (b : ℝ) * q * (((a : ℝ) / b) * Real.log 2) := by linarith
  exact le_of_mul_le_mul_left hmul (mul_pos hbR hqR)

private theorem one_sub_pow20_secant {a c : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hpoly : 1 ≤ (1 + 20 * a + 200 * a ^ 2) * (1 - c * a)) :
    (1 - a) ^ 20 ≤ 1 - c * a := by
  have h1 : 1 - a ≤ Real.exp (-a) := by linarith [Real.add_one_le_exp (-a)]
  have h20 : (1 - a) ^ 20 ≤ Real.exp (-20 * a) := by
    calc (1 - a) ^ 20 ≤ (Real.exp (-a)) ^ 20 := pow_le_pow_left₀ (by linarith) h1 20
      _ = Real.exp (-20 * a) := by rw [← Real.exp_nat_mul]; congr 1; ring
  have hexp_ge : 1 + 20 * a + 200 * a ^ 2 ≤ Real.exp (20 * a) := by
    have hsum := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 20 * a by linarith) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum
    linarith
  have hpos : 0 < 1 + 20 * a + 200 * a ^ 2 := by nlinarith
  have hinv : Real.exp (-20 * a) ≤ (1 + 20 * a + 200 * a ^ 2)⁻¹ := by
    rw [show (-20 : ℝ) * a = -(20 * a) by ring, Real.exp_neg]
    exact inv_anti₀ hpos hexp_ge
  have hsec : (1 + 20 * a + 200 * a ^ 2)⁻¹ ≤ 1 - c * a := by
    rw [inv_le_iff_one_le_mul₀ hpos]; linarith
  exact h20.trans (hinv.trans hsec)

private theorem nine_log_one_add_secant {a c : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hca : c * a ≤ 1) (hpoly : 1 ≤ (1 + 20 * a + 200 * a ^ 2) * (1 - c * a)) :
    9 * Real.log (1 + (1 - a) ^ 20) ≤ 9 * Real.log 2 - (9 * c / 2) * a := by
  have h20 := one_sub_pow20_secant ha0 ha1 hpoly
  have hpos : 0 < 1 + (1 - a) ^ 20 := by positivity
  have hle : 1 + (1 - a) ^ 20 ≤ 2 * (1 - c * a / 2) := by linarith
  have hpos2 : 0 < 1 - c * a / 2 := by linarith
  have hlog : Real.log (1 + (1 - a) ^ 20) ≤ Real.log 2 + Real.log (1 - c * a / 2) := by
    rw [← Real.log_mul (by norm_num) hpos2.ne']
    exact Real.log_le_log hpos hle
  have hlog2 := Real.log_le_sub_one_of_pos hpos2
  linarith

private theorem exp_ge_cubic {x : ℝ} (hx : 0 ≤ x) :
    1 + x + x ^ 2 / 2 + x ^ 3 / 6 ≤ Real.exp x := by
  have hsum := Real.sum_le_exp_of_nonneg hx 4
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum
  linarith

private theorem binEnt_one_tenth_le : binEnt (1 / 10 : ℝ) ≤ (1 / 2 : ℝ) * Real.log 2 := by
  have h := binEnt_le_rat_mul_log_two (p := 1) (q := 10) (a := 1) (b := 2)
    (by omega) (by omega) (by omega) (by norm_num)
  simpa using h

private theorem binEnt_one_fifth_le : binEnt (1 / 5 : ℝ) ≤ (3 / 4 : ℝ) * Real.log 2 := by
  have h := binEnt_le_rat_mul_log_two (p := 1) (q := 5) (a := 3) (b := 4)
    (by omega) (by omega) (by omega) (by norm_num)
  simpa using h

private theorem binEnt_one_fourth_le : binEnt (1 / 4 : ℝ) ≤ (7 / 8 : ℝ) * Real.log 2 := by
  have h := binEnt_le_rat_mul_log_two (p := 1) (q := 4) (a := 7) (b := 8)
    (by omega) (by omega) (by omega) (by norm_num)
  simpa using h

private theorem binEnt_three_tenths_le : binEnt (3 / 10 : ℝ) ≤ (8 / 9 : ℝ) * Real.log 2 := by
  have h := binEnt_le_rat_mul_log_two (p := 3) (q := 10) (a := 8) (b := 9)
    (by omega) (by omega) (by omega) (by norm_num)
  simpa using h

theorem dfjF_unmatched_le {a : ℝ} (ha0 : 0 ≤ a) (ha3 : a ≤ 3 / 10) :
    dfjF a ≤ (9 + 1 / 400) * Real.log 2 := by
  have hlog2 : (69 / 100 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  rcases eq_or_lt_of_le ha0 with rfl | ha_pos
  · simp [dfjF, binEnt_zero]; linarith
  by_cases h1 : a ≤ 1 / 1000
  · have hsec := nine_log_one_add_secant ha0 (by linarith) (c := 198 / 10)
      (by linarith) (by nlinarith)
    have hH := binEnt_le_mul_one_sub_log ha_pos (by linarith)
    have hdiff : dfjF a - 9 * Real.log 2 ≤ 10 * (a * Real.log (Real.exp (-791 / 100) / a)) := by
      have hrew : Real.log (Real.exp (-791 / 100) / a) = -791 / 100 - Real.log a := by
        rw [Real.log_div (Real.exp_pos _).ne' ha_pos.ne', Real.log_exp]
      rw [hrew]; dsimp only [dfjF]; linarith
    have hpeak := mul_log_div_le_div_exp ha_pos (Real.exp_pos (-791 / 100))
    have hpeak' : Real.exp (-791 / 100) / Real.exp 1 = (Real.exp (891 / 100))⁻¹ := by
      rw [← Real.exp_sub, ← Real.exp_neg]; congr 1; norm_num
    have hexp_ge : (6000 : ℝ) ≤ Real.exp (891 / 100) := by
      have h99 : (264 / 100 : ℝ) ≤ Real.exp (99 / 100) := by
        have := exp_ge_cubic (show (0 : ℝ) ≤ 99 / 100 by norm_num); norm_num at this ⊢; linarith
      calc (6000 : ℝ) ≤ (264 / 100 : ℝ) ^ 9 := by norm_num
        _ ≤ (Real.exp (99 / 100)) ^ 9 := pow_le_pow_left₀ (by norm_num) h99 9
        _ = Real.exp (891 / 100) := by rw [← Real.exp_nat_mul]; congr 1; norm_num
    have hinv : (Real.exp (891 / 100))⁻¹ ≤ 1 / 6000 := by
      rw [one_div]; exact inv_anti₀ (by norm_num) hexp_ge
    linarith
  · by_cases h2 : a ≤ 1 / 100
    · have hsec := nine_log_one_add_secant ha0 (by linarith) (c := 18)
        (by linarith) (by nlinarith)
      have hH := binEnt_le_mul_one_sub_log ha_pos (by linarith)
      have hlog1000 : Real.log 1000 ≤ 7 := by
        rw [Real.log_le_iff_le_exp (by norm_num)]
        have h1e : (65 / 24 : ℝ) ≤ Real.exp 1 := by
          have hsum := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 1 by norm_num) 5
          simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
            Nat.factorial] at hsum
          norm_num at hsum ⊢; linarith
        calc (1000 : ℝ) ≤ (65 / 24 : ℝ) ^ 7 := by norm_num
          _ ≤ (Real.exp 1) ^ 7 := pow_le_pow_left₀ (by norm_num) h1e 7
          _ = Real.exp 7 := by rw [← Real.exp_nat_mul]; norm_num
      have hloga : -7 ≤ Real.log a := by
        have hle := Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 1000)
          (show (1 / 1000 : ℝ) ≤ a by linarith)
        rw [one_div, Real.log_inv] at hle; linarith
      have : dfjF a ≤ 9 * Real.log 2 := by dsimp only [dfjF]; nlinarith
      linarith
    · by_cases h3 : a ≤ 1 / 50
      · have hsec := nine_log_one_add_secant ha0 (by linarith) (c := 16)
          (by linarith) (by nlinarith)
        have hH := binEnt_le_mul_one_sub_log ha_pos (by linarith)
        have hlog100 : Real.log 100 ≤ 5 := by
          rw [Real.log_le_iff_le_exp (by norm_num)]
          have h1e : (8 / 3 : ℝ) ≤ Real.exp 1 := by
            have := exp_ge_cubic (show (0 : ℝ) ≤ 1 by norm_num); norm_num at this ⊢; linarith
          calc (100 : ℝ) ≤ (8 / 3 : ℝ) ^ 5 := by norm_num
            _ ≤ (Real.exp 1) ^ 5 := pow_le_pow_left₀ (by norm_num) h1e 5
            _ = Real.exp 5 := by rw [← Real.exp_nat_mul]; norm_num
        have hloga : -5 ≤ Real.log a := by
          have hle := Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 100)
            (show (1 / 100 : ℝ) ≤ a by linarith)
          rw [one_div, Real.log_inv] at hle; linarith
        have : dfjF a ≤ 9 * Real.log 2 := by dsimp only [dfjF]; nlinarith
        linarith
      · by_cases h4 : a ≤ 1 / 20
        · have hsec := nine_log_one_add_secant ha0 (by linarith) (c := 12)
            (by linarith) (by nlinarith)
          have hH := binEnt_le_mul_one_sub_log ha_pos (by linarith)
          have hlog50 : Real.log 50 ≤ 4 := by
            rw [Real.log_le_iff_le_exp (by norm_num)]
            have h1e : (8 / 3 : ℝ) ≤ Real.exp 1 := by
              have := exp_ge_cubic (show (0 : ℝ) ≤ 1 by norm_num); norm_num at this ⊢; linarith
            calc (50 : ℝ) ≤ (8 / 3 : ℝ) ^ 4 := by norm_num
              _ ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) h1e 4
              _ = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
          have hloga : -4 ≤ Real.log a := by
            have hle := Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 50)
              (show (1 / 50 : ℝ) ≤ a by linarith)
            rw [one_div, Real.log_inv] at hle; linarith
          have : dfjF a ≤ 9 * Real.log 2 := by dsimp only [dfjF]; nlinarith
          linarith
        · by_cases h5 : a ≤ 1 / 10
          · have hH : binEnt a ≤ (1 / 2 : ℝ) * Real.log 2 :=
              (binEnt_mono_Icc_left ha0 h5 (by norm_num)).trans binEnt_one_tenth_le
            have hg : 9 * Real.log (1 + (1 - a) ^ 20) ≤ 4 * Real.log 2 := by
              have hp20 : (1 - a) ^ 20 ≤ (19 / 20 : ℝ) ^ 20 :=
                pow_le_pow_left₀ (by linarith) (by linarith) 20
              have hnum : (1 + (1 - a) ^ 20) ^ 9 ≤ (2 : ℝ) ^ 4 := by
                have h1 : 1 + (1 - a) ^ 20 ≤ 1359 / 1000 := by
                  have : (19 / 20 : ℝ) ^ 20 ≤ 359 / 1000 := by norm_num
                  linarith
                calc (1 + (1 - a) ^ 20) ^ 9 ≤ (1359 / 1000 : ℝ) ^ 9 :=
                      pow_le_pow_left₀ (by positivity) h1 9
                  _ ≤ (2 : ℝ) ^ 4 := by norm_num
              have hl := Real.log_le_log (by positivity) hnum
              rw [Real.log_pow, Real.log_pow] at hl; push_cast at hl; exact hl
            dsimp only [dfjF]; linarith
          · by_cases h6 : a ≤ 1 / 5
            · have hH : binEnt a ≤ (3 / 4 : ℝ) * Real.log 2 :=
                (binEnt_mono_Icc_left ha0 h6 (by norm_num)).trans binEnt_one_fifth_le
              have hg : 9 * Real.log (1 + (1 - a) ^ 20) ≤ (3 / 2 : ℝ) * Real.log 2 := by
                have hp20 : (1 - a) ^ 20 ≤ (9 / 10 : ℝ) ^ 20 :=
                  pow_le_pow_left₀ (by linarith) (by linarith) 20
                have hnum : (1 + (1 - a) ^ 20) ^ 18 ≤ (2 : ℝ) ^ 3 := by
                  have h1 : 1 + (1 - a) ^ 20 ≤ 1122 / 1000 := by
                    have : (9 / 10 : ℝ) ^ 20 ≤ 122 / 1000 := by norm_num
                    linarith
                  calc (1 + (1 - a) ^ 20) ^ 18 ≤ (1122 / 1000 : ℝ) ^ 18 :=
                        pow_le_pow_left₀ (by positivity) h1 18
                    _ ≤ (2 : ℝ) ^ 3 := by norm_num
                have hl := Real.log_le_log (by positivity) hnum
                rw [Real.log_pow, Real.log_pow] at hl; push_cast at hl; linarith
              dsimp only [dfjF]; linarith
            · by_cases h7 : a ≤ 1 / 4
              · have hH : binEnt a ≤ (7 / 8 : ℝ) * Real.log 2 :=
                  (binEnt_mono_Icc_left ha0 h7 (by norm_num)).trans binEnt_one_fourth_le
                have hg : 9 * Real.log (1 + (1 - a) ^ 20) ≤ (1 / 4 : ℝ) * Real.log 2 := by
                  have hlog := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 +
                    (1 - a) ^ 20 by positivity)
                  have hp20 : (1 - a) ^ 20 ≤ (4 / 5 : ℝ) ^ 20 :=
                    pow_le_pow_left₀ (by linarith) (by linarith) 20
                  have hnum : (4 / 5 : ℝ) ^ 20 ≤ 12 / 1000 := by norm_num
                  linarith
                dsimp only [dfjF]; linarith
              · have hH : binEnt a ≤ (8 / 9 : ℝ) * Real.log 2 :=
                  (binEnt_mono_Icc_left ha0 ha3 (by norm_num)).trans binEnt_three_tenths_le
                have hg : 9 * Real.log (1 + (1 - a) ^ 20) ≤ (1 / 9 : ℝ) * Real.log 2 := by
                  have hlog := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 +
                    (1 - a) ^ 20 by positivity)
                  have hp20 : (1 - a) ^ 20 ≤ (3 / 4 : ℝ) ^ 20 :=
                    pow_le_pow_left₀ (by linarith) (by linarith) 20
                  have hnum : (3 / 4 : ℝ) ^ 20 ≤ 4 / 1000 := by norm_num
                  linarith
                dsimp only [dfjF]; linarith

private theorem binEnt_three_eighths_le : binEnt (3 / 8 : ℝ) ≤ (24 / 25 : ℝ) * Real.log 2 := by
  have h := binEnt_le_rat_mul_log_two (p := 3) (q := 8) (a := 24) (b := 25)
    (by omega) (by omega) (by omega) (by norm_num)
  simpa using h

theorem dfjF_indep_le {a : ℝ} (ha3 : 3 / 10 ≤ a) (ha1 : a ≤ 1) :
    dfjF a ≤ (10 + 1 / 400) * Real.log 2 := by
  have hlog2 : (69 / 100 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog_add := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + (1 - a) ^ 20 by positivity)
  by_cases h38 : a ≤ 3 / 8
  · have hH : binEnt a ≤ (24 / 25 : ℝ) * Real.log 2 :=
      (binEnt_mono_Icc_left (by linarith) h38 (by norm_num)).trans binEnt_three_eighths_le
    have hp20 : (1 - a) ^ 20 ≤ (7 / 10 : ℝ) ^ 20 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 20
    have hnum : (7 / 10 : ℝ) ^ 20 ≤ 1 / 1000 := by norm_num
    dsimp only [dfjF]; linarith
  · have hH : binEnt a ≤ Real.log 2 := binEnt_le_log_two a
    have hp20 : (1 - a) ^ 20 ≤ (5 / 8 : ℝ) ^ 20 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 20
    have hnum : (5 / 8 : ℝ) ^ 20 ≤ 1 / 10000 := by norm_num
    dsimp only [dfjF]; linarith

theorem dfjF_matched_le {a : ℝ} (ha3 : 3 / 10 ≤ a) (ha1 : a < 1) :
    dfjF a + (3 / 2 : ℝ) * Real.log (1 - a) ≤ 9 * Real.log 2 := by
  have hlog2 : (69 / 100 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog_add := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + (1 - a) ^ 20 by positivity)
  by_cases h38 : a ≤ 3 / 8
  · have hH : binEnt a ≤ (24 / 25 : ℝ) * Real.log 2 :=
      (binEnt_mono_Icc_left (by linarith) h38 (by norm_num)).trans binEnt_three_eighths_le
    have hp20 : (1 - a) ^ 20 ≤ (7 / 10 : ℝ) ^ 20 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 20
    have hnum : (7 / 10 : ℝ) ^ 20 ≤ 1 / 1000 := by norm_num
    have hlog710 : Real.log (1 - a) ≤ -(1 / 2 : ℝ) * Real.log 2 := by
      have hsq : (1 - a) ^ 2 ≤ (2 : ℝ)⁻¹ := by
        calc (1 - a) ^ 2 ≤ (7 / 10 : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
          _ ≤ (2 : ℝ)⁻¹ := by norm_num
      have hl := Real.log_le_log (by positivity) hsq
      rw [Real.log_pow, Real.log_inv] at hl; push_cast at hl; linarith
    dsimp only [dfjF]; linarith
  · have hH : binEnt a ≤ Real.log 2 := binEnt_le_log_two a
    have hp20 : (1 - a) ^ 20 ≤ (5 / 8 : ℝ) ^ 20 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 20
    have hnum : (5 / 8 : ℝ) ^ 20 ≤ 1 / 10000 := by norm_num
    have hlog58 : Real.log (1 - a) ≤ -(27 / 40 : ℝ) * Real.log 2 := by
      have hp40 : (1 - a) ^ 40 ≤ ((2 : ℝ) ^ 27)⁻¹ := by
        calc (1 - a) ^ 40 ≤ (5 / 8 : ℝ) ^ 40 := pow_le_pow_left₀ (by linarith) (by linarith) 40
          _ ≤ ((2 : ℝ) ^ 27)⁻¹ := by norm_num
      have hl := Real.log_le_log (by positivity) hp40
      rw [Real.log_pow, Real.log_inv, Real.log_pow] at hl; push_cast at hl; linarith
    dsimp only [dfjF]; linarith

/-! ### Greedy maximal matching on an induced subgraph of `G₀` -/

theorem exists_maximal_matching {N0 : ℕ} (E0 : List (ℕ × ℕ))
    (hE_lt : ∀ e ∈ E0, e.1 < N0 ∧ e.2 < N0 ∧ e.1 < e.2)
    (A : Finset (Fin N0)) :
    ∃ (M : Finset (Fin E0.length)) (U : Finset (Fin N0)),
      U ⊆ A ∧
      (∀ e ∈ M, (⟨E0[e.val].1, (hE_lt _ (List.getElem_mem e.2)).1⟩ : Fin N0) ∈ A ∧
        (⟨E0[e.val].2, (hE_lt _ (List.getElem_mem e.2)).2.1⟩ : Fin N0) ∈ A) ∧
      (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ →
        Disjoint ({E0[e₁.val].1, E0[e₁.val].2} : Finset ℕ) {E0[e₂.val].1, E0[e₂.val].2}) ∧
      (∀ e ∈ M, ∀ u ∈ U, u.val ≠ E0[e.val].1 ∧ u.val ≠ E0[e.val].2) ∧
      (∀ u ∈ A, u ∈ U ∨ ∃ e ∈ M, u.val = E0[e.val].1 ∨ u.val = E0[e.val].2) ∧
      (∀ e : Fin E0.length,
        ¬ ((⟨E0[e.val].1, (hE_lt _ (List.getElem_mem e.2)).1⟩ : Fin N0) ∈ U ∧
           (⟨E0[e.val].2, (hE_lt _ (List.getElem_mem e.2)).2.1⟩ : Fin N0) ∈ U)) := by
  classical
  induction hcard : A.card using Nat.strong_induction_on generalizing A with
  | ind n ih =>
    by_cases hex : ∃ e : Fin E0.length,
        (⟨E0[e.val].1, (hE_lt _ (List.getElem_mem e.2)).1⟩ : Fin N0) ∈ A ∧
        (⟨E0[e.val].2, (hE_lt _ (List.getElem_mem e.2)).2.1⟩ : Fin N0) ∈ A
    · obtain ⟨e0, he1, he2⟩ := hex
      let u1 : Fin N0 := ⟨E0[e0.val].1, (hE_lt _ (List.getElem_mem e0.2)).1⟩
      let u2 : Fin N0 := ⟨E0[e0.val].2, (hE_lt _ (List.getElem_mem e0.2)).2.1⟩
      let A' : Finset (Fin N0) := (A.erase u1).erase u2
      have hsub : A' ⊆ A := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
      have hlt_card : A'.card < n := by
        have hlt1 : (A.erase u1).card < A.card := Finset.card_erase_lt_of_mem he1
        have hle2 : A'.card ≤ (A.erase u1).card := Finset.card_erase_le
        omega
      obtain ⟨M', U, hUA', hM'A', hM'disj, hM'U, hcov', hUind⟩ := ih A'.card hlt_card A' rfl
      have he0_not : e0 ∉ M' := fun hm => by
        have h1 := (hM'A' e0 hm).1
        have : u1 ∉ A' := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl
        exact this h1
      refine ⟨insert e0 M', U, hUA'.trans hsub, ?_, ?_, ?_, ?_, hUind⟩
      · intro e he
        rcases Finset.mem_insert.mp he with rfl | hm
        · exact ⟨he1, he2⟩
        · exact ⟨hsub (hM'A' e hm).1, hsub (hM'A' e hm).2⟩
      · intro e₁ h1 e₂ h2 hne
        have hdisj_e0 : ∀ e ∈ M',
            Disjoint ({E0[e0.val].1, E0[e0.val].2} : Finset ℕ) {E0[e.val].1, E0[e.val].2} := by
          intro e hm
          obtain ⟨ha1, ha2⟩ := hM'A' e hm
          have hne11 : E0[e.val].1 ≠ u1.val := fun h =>
            (Finset.mem_erase.mp (Finset.mem_erase.mp ha1).2).1 (Fin.ext h)
          have hne12 : E0[e.val].1 ≠ u2.val := fun h => (Finset.mem_erase.mp ha1).1 (Fin.ext h)
          have hne21 : E0[e.val].2 ≠ u1.val := fun h =>
            (Finset.mem_erase.mp (Finset.mem_erase.mp ha2).2).1 (Fin.ext h)
          have hne22 : E0[e.val].2 ≠ u2.val := fun h => (Finset.mem_erase.mp ha2).1 (Fin.ext h)
          rw [Finset.disjoint_left]; intro z hz1 hz2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
          rcases hz1 with rfl | rfl <;> rcases hz2 with h | h <;>
            exact absurd h.symm (by assumption)
        rcases Finset.mem_insert.mp h1 with rfl | hm1 <;>
          rcases Finset.mem_insert.mp h2 with rfl | hm2
        · exact absurd rfl hne
        · exact hdisj_e0 e₂ hm2
        · exact (hdisj_e0 e₁ hm1).symm
        · exact hM'disj e₁ hm1 e₂ hm2 hne
      · intro e he u hu
        rcases Finset.mem_insert.mp he with rfl | hm
        · have huA' := hUA' hu
          exact ⟨fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp huA').2).1 (Fin.ext h),
            fun h => (Finset.mem_erase.mp huA').1 (Fin.ext h)⟩
        · exact hM'U e hm u hu
      · intro u hu
        by_cases hu1 : u = u1
        · exact Or.inr ⟨e0, Finset.mem_insert_self _ _, Or.inl (congrArg Fin.val hu1)⟩
        · by_cases hu2 : u = u2
          · exact Or.inr ⟨e0, Finset.mem_insert_self _ _, Or.inr (congrArg Fin.val hu2)⟩
          · have huA' : u ∈ A' := Finset.mem_erase.mpr ⟨hu2, Finset.mem_erase.mpr ⟨hu1, hu⟩⟩
            rcases hcov' u huA' with hU | ⟨e, hm, he⟩
            · exact Or.inl hU
            · exact Or.inr ⟨e, Finset.mem_insert_of_mem hm, he⟩
    · push Not at hex
      exact ⟨∅, A, Finset.Subset.rfl, fun _ h => absurd h (Finset.notMem_empty _),
        fun _ h => absurd h (Finset.notMem_empty _), fun _ h => absurd h (Finset.notMem_empty _),
        fun _ hu => Or.inl hu, fun e ⟨h1, h2⟩ => hex e h1 h2⟩


end Papers.arxiv_1001_4987
