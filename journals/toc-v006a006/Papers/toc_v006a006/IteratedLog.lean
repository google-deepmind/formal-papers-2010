module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Navin Goyal and Michael Saks, "Rounds vs.
   Queries Tradeoff in Noisy Computation", toc-v006a006, DOI:
   https://doi.org/10.4086/toc.2010.v006a006. Original paper copyright (c) the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Real-Base Tower Functions and Iterated Logarithms

This module formalizes Section 2.2 of Goyal and Saks (*Rounds vs. Queries Tradeoff in Noisy
Computation*, Theory of Computing 6(6), 2010, doi:10.4086/toc.2010.v006a006): the real-base
tower function `tower b k s`, the iterated logarithm `iteratedLog b k x`, and the star logarithm
`logStar b x`.

It also documents and repairs two subtle edge cases in Proposition 2.2:
1. For `1 < a ≤ exp (1 / exp 1)` (such as `a = √2`), `tower a r 1` stays bounded above by `e`,
   so `{r | x ≤ tower a r 1}` is empty for `x > e` (`proposition_2_2_counterexample_small_base`).
2. For `k = 2` and any `1 < a < b` (e.g. `a = 2, b = 4`), `log_a^(2)(x) = log_a(log_a b) +
   (log_a b) log_b^(2)(x) > (log_a b) log_b^(2)(x)` for all sufficiently large `x`
   (`proposition_2_2_counterexample_factor`).

The sharp repaired version (`proposition_2_2_repaired`) establishes
`iteratedLog a k x ≤ 2 * Real.logb a b * iteratedLog b k x` and
`iteratedLog a k (x ^ 2) ≤ 2 * iteratedLog a k x` for all `1 < a < b` with `exp (1 / exp 1) < b`
and `1 ≤ k ≤ logStar b x - T`.

## Main definitions

* `Papers.toc_v006a006.tower`: real-base exponential tower `Tower_b^(k)(s)`.
* `Papers.toc_v006a006.iteratedLog`: `k`-fold base-`b` logarithm `log_b^(k)(x)`.
* `Papers.toc_v006a006.logStar`: least `r : ℕ` with `x ≤ tower b r 1`.

## Main results

* `Papers.toc_v006a006.proposition_2_2_counterexample_small_base`: boundedness of `tower √2 r 1`.
* `Papers.toc_v006a006.proposition_2_2_counterexample_factor`: failure of the constant `log_a b`
  at `k = 2`.
* `Papers.toc_v006a006.proposition_2_2_repaired`: repaired base-change and squaring bounds.
* `Papers.toc_v006a006.logStar_sq_ge`: `logStar b x ≤ logStar (b ^ 2) x + 1` for `4 ≤ b`.
-/

public section

namespace Papers.toc_v006a006

/-- Real-base exponential tower `Tower_b^(k)(s)`: `tower b 0 s = s` and
`tower b (k + 1) s = b ^ tower b k s`. -/
noncomputable def tower (b : ℝ) : ℕ → ℝ → ℝ
  | 0, s => s
  | k + 1, s => b ^ tower b k s

/-- `k`-fold iterated base-`b` logarithm `log_b^(k)(x)`. -/
noncomputable def iteratedLog (b : ℝ) : ℕ → ℝ → ℝ
  | 0, x => x
  | k + 1, x => Real.logb b (iteratedLog b k x)

/-- Star logarithm `log_b^*(x)`: the least natural number `r` with `x ≤ tower b r 1`. -/
noncomputable def logStar (b : ℝ) (x : ℝ) : ℕ :=
  sInf {r : ℕ | x ≤ tower b r 1}

@[simp]
theorem tower_zero (b s : ℝ) : tower b 0 s = s := by rfl

@[simp]
theorem tower_succ (b : ℝ) (k : ℕ) (s : ℝ) : tower b (k + 1) s = b ^ tower b k s := by rfl

theorem tower_add (b : ℝ) (j k : ℕ) (s : ℝ) :
    tower b (j + k) s = tower b j (tower b k s) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.succ_add, tower_succ, tower_succ, ih]

@[simp]
theorem iteratedLog_zero (b x : ℝ) : iteratedLog b 0 x = x := by rfl

@[simp]
theorem iteratedLog_succ (b : ℝ) (k : ℕ) (x : ℝ) :
    iteratedLog b (k + 1) x = Real.logb b (iteratedLog b k x) := by rfl

theorem iteratedLog_add (b : ℝ) (j k : ℕ) (x : ℝ) :
    iteratedLog b (j + k) x = iteratedLog b j (iteratedLog b k x) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.succ_add, iteratedLog_succ, iteratedLog_succ, ih]

theorem tower_pos {b s : ℝ} (hb : 0 < b) (hs : 0 < s) (k : ℕ) : 0 < tower b k s := by
  induction k with
  | zero => exact hs
  | succ k _ => exact Real.rpow_pos_of_pos hb _

theorem one_le_tower {b s : ℝ} (hb : 1 ≤ b) (hs : 1 ≤ s) (k : ℕ) : 1 ≤ tower b k s := by
  induction k with
  | zero => exact hs
  | succ k ih =>
    rw [tower_succ]
    exact Real.one_le_rpow hb (by linarith)

theorem tower_mono_arg {b : ℝ} (hb : 1 ≤ b) (k : ℕ) {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) :
    tower b k s₁ ≤ tower b k s₂ := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [tower_succ, tower_succ]
    exact Real.rpow_le_rpow_of_exponent_le hb ih

theorem tower_strictMono_arg {b : ℝ} (hb : 1 < b) (k : ℕ) {s₁ s₂ : ℝ} (h : s₁ < s₂) :
    tower b k s₁ < tower b k s₂ := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [tower_succ, tower_succ]
    exact Real.rpow_lt_rpow_of_exponent_lt hb ih

theorem tower_mono_base {a b s : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) (hs : 0 ≤ s) (k : ℕ) :
    tower a k s ≤ tower b k s := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [tower_succ, tower_succ]
    have ha_nn : 0 ≤ tower a k s := by
      cases k with
      | zero => exact hs
      | succ k' => exact (Real.rpow_pos_of_pos (by linarith) _).le
    calc a ^ tower a k s ≤ b ^ tower a k s :=
          Real.rpow_le_rpow (by linarith) hab ha_nn
      _ ≤ b ^ tower b k s :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) ih

/-- Sharp linear lower bound on `b ^ t`: for every `b > 0` and `t : ℝ`,
`(exp 1 * log b) * t ≤ b ^ t`. -/
theorem exp_one_mul_log_mul_le_rpow {b : ℝ} (hb : 0 < b) (t : ℝ) :
    Real.exp 1 * Real.log b * t ≤ b ^ t := by
  rw [Real.rpow_def_of_pos hb]
  have h1 : Real.log b * t ≤ Real.exp (Real.log b * t - 1) := by
    have := Real.add_one_le_exp (Real.log b * t - 1)
    linarith
  have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos 1).le
  rw [← Real.exp_add] at h2
  have h3 : 1 + (Real.log b * t - 1) = Real.log b * t := by ring
  rw [h3] at h2
  linarith

/-- For `b > exp (1 / exp 1)`, the growth factor `exp 1 * log b` strictly exceeds `1`. -/
theorem one_lt_exp_one_mul_log {b : ℝ} (hb : Real.exp (1 / Real.exp 1) < b) :
    1 < Real.exp 1 * Real.log b := by
  have hb_pos : 0 < b := lt_trans (Real.exp_pos _) hb
  have hlog : 1 / Real.exp 1 < Real.log b := by
    rw [← Real.log_exp (1 / Real.exp 1)]
    exact Real.log_lt_log (Real.exp_pos _) hb
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have := mul_lt_mul_of_pos_left hlog he
  rwa [mul_one_div_cancel he.ne'] at this

/-- Two exceeds the tetration divergence threshold `exp (1 / exp 1)`. -/
theorem exp_inv_exp_lt_two : Real.exp (1 / Real.exp 1) < 2 := by
  have he : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have hinv : 1 / Real.exp 1 < 1 / 2 := by
    rw [div_lt_div_iff₀ (Real.exp_pos 1) two_pos]
    linarith
  have hexp_half : Real.exp (1 / 2 : ℝ) < 2 := by
    have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
      rw [sq, ← Real.exp_add]
      norm_num
    have hlt : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  exact lt_trans (Real.exp_lt_exp.mpr hinv) hexp_half

theorem one_lt_of_exp_inv_exp_lt {b : ℝ} (hb : Real.exp (1 / Real.exp 1) < b) : 1 < b := by
  have hpos : (0 : ℝ) < 1 / Real.exp 1 := div_pos one_pos (Real.exp_pos 1)
  exact lt_trans (Real.one_lt_exp_iff.mpr hpos) hb

/-- Geometric lower bound `(exp 1 * log b) ^ k ≤ tower b k 1` for `b > exp (1 / exp 1)`. -/
theorem growth_pow_le_tower {b : ℝ} (hb : Real.exp (1 / Real.exp 1) < b) (k : ℕ) :
    (Real.exp 1 * Real.log b) ^ k ≤ tower b k 1 := by
  have hb1 : 1 < b := one_lt_of_exp_inv_exp_lt hb
  have hρ : 1 < Real.exp 1 * Real.log b := one_lt_exp_one_mul_log hb
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', tower_succ]
    calc (Real.exp 1 * Real.log b) * (Real.exp 1 * Real.log b) ^ k
        ≤ (Real.exp 1 * Real.log b) * tower b k 1 :=
          mul_le_mul_of_nonneg_left ih (by linarith)
      _ ≤ b ^ tower b k 1 := exp_one_mul_log_mul_le_rpow (by linarith) _

/-- For `b > exp (1 / exp 1)`, `tower b · 1` is strictly increasing in the height `k`. -/
theorem tower_strictMono_step {b : ℝ} (hb : Real.exp (1 / Real.exp 1) < b) :
    StrictMono (fun k => tower b k 1) := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  have hb1 : 1 < b := one_lt_of_exp_inv_exp_lt hb
  have hρ : 1 < Real.exp 1 * Real.log b := one_lt_exp_one_mul_log hb
  have hk_pos : 0 < tower b k 1 := tower_pos (by linarith) one_pos k
  rw [tower_succ]
  calc tower b k 1 < (Real.exp 1 * Real.log b) * tower b k 1 :=
        lt_mul_of_one_lt_left hk_pos hρ
    _ ≤ b ^ tower b k 1 := exp_one_mul_log_mul_le_rpow (by linarith) _

/-- For `b > exp (1 / exp 1)`, `tower b r 1` grows without bound. -/
theorem exists_le_tower {b : ℝ} (hb : Real.exp (1 / Real.exp 1) < b) (x : ℝ) :
    ∃ r : ℕ, x ≤ tower b r 1 := by
  have hρ : 1 < Real.exp 1 * Real.log b := one_lt_exp_one_mul_log hb
  have hd : 0 < Real.exp 1 * Real.log b - 1 := by linarith
  obtain ⟨r, hr⟩ := exists_nat_gt ((x - 1) / (Real.exp 1 * Real.log b - 1))
  have hbern : 1 + (r : ℝ) * (Real.exp 1 * Real.log b - 1) ≤ (Real.exp 1 * Real.log b) ^ r := by
    have h := one_add_mul_le_pow (a := Real.exp 1 * Real.log b - 1) (by linarith) r
    have heq : 1 + (Real.exp 1 * Real.log b - 1) = Real.exp 1 * Real.log b := by ring
    rw [heq] at h
    linarith
  have hxr : x ≤ 1 + (r : ℝ) * (Real.exp 1 * Real.log b - 1) := by
    rw [div_lt_iff₀ hd] at hr
    linarith
  exact ⟨r, le_trans (le_trans hxr hbern) (growth_pow_le_tower hb r)⟩

/-- `x ≤ tower b (logStar b x) 1` whenever `b > exp (1 / exp 1)`. -/
theorem le_tower_logStar {b : ℝ} (hb : Real.exp (1 / Real.exp 1) < b) (x : ℝ) :
    x ≤ tower b (logStar b x) 1 := by
  have hne : {r : ℕ | x ≤ tower b r 1}.Nonempty := exists_le_tower hb x
  exact Nat.sInf_mem hne

/-- Galois connection between `logStar b` and `tower b · 1` for `b > exp (1 / exp 1)`. -/
theorem logStar_le_iff {b : ℝ} (hb : Real.exp (1 / Real.exp 1) < b) {x : ℝ} {r : ℕ} :
    logStar b x ≤ r ↔ x ≤ tower b r 1 := by
  constructor
  · intro h
    exact le_trans (le_tower_logStar hb x) ((tower_strictMono_step hb).monotone h)
  · intro h
    exact Nat.sInf_le h

/-- Minimality of `logStar b x`: if `1 < x`, then `tower b (logStar b x - 1) 1 < x`. -/
theorem tower_logStar_pred_lt {b : ℝ} (hb : Real.exp (1 / Real.exp 1) < b) {x : ℝ} (hx : 1 < x) :
    tower b (logStar b x - 1) 1 < x := by
  have hpos : 0 < logStar b x := by
    by_contra h0
    have h0' : logStar b x = 0 := Nat.eq_zero_of_not_pos h0
    have := le_tower_logStar hb x
    rw [h0', tower_zero] at this
    linarith
  have hnot : ¬ (x ≤ tower b (logStar b x - 1) 1) := by
    intro hle
    have := (logStar_le_iff hb).mpr hle
    omega
  exact lt_of_not_ge hnot

/-- Monotonicity of `logStar b` in its real argument. -/
theorem logStar_mono {b : ℝ} (hb : Real.exp (1 / Real.exp 1) < b) {x y : ℝ} (hxy : x ≤ y) :
    logStar b x ≤ logStar b y :=
  (logStar_le_iff hb).mpr (le_trans hxy (le_tower_logStar hb y))

/-- Exact value of `logStar b` on `tower b k 1`. -/
theorem logStar_tower {b : ℝ} (hb : Real.exp (1 / Real.exp 1) < b) (k : ℕ) :
    logStar b (tower b k 1) = k := by
  apply le_antisymm
  · exact (logStar_le_iff hb).mpr le_rfl
  · by_contra hlt
    have hlt' : logStar b (tower b k 1) < k := lt_of_not_ge hlt
    have := (tower_strictMono_step hb) hlt'
    linarith [le_tower_logStar hb (tower b k 1)]

/-- `iteratedLog b k` is a left inverse to `tower b k` when `b > 1`. -/
theorem iteratedLog_tower {b s : ℝ} (hb : 1 < b) (k : ℕ) :
    iteratedLog b k (tower b k s) = s := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show k + 1 = k + 1 from rfl, iteratedLog_add b k 1, iteratedLog_succ, iteratedLog_zero,
      tower_succ, Real.logb_rpow (by linarith) hb.ne']
    exact ih

/-- `iteratedLog b k` maps `[tower b k s, ∞)` into `[s, ∞)` and is inverted by `tower b k`. -/
theorem le_iteratedLog_and_tower_eq {b s x : ℝ} (hb : 1 < b) :
    ∀ k : ℕ, tower b k s ≤ x →
      s ≤ iteratedLog b k x ∧ tower b k (iteratedLog b k x) = x
  | 0, h => ⟨h, rfl⟩
  | k + 1, h => by
    have hpow : tower b k (b ^ s) = tower b (k + 1) s := by
      rw [tower_add b k 1 s, tower_succ, tower_zero]
    have hbs : 0 < b ^ s := Real.rpow_pos_of_pos (by linarith) s
    have hstep : tower b k (b ^ s) ≤ x := by rwa [hpow]
    obtain ⟨h1, h2⟩ := le_iteratedLog_and_tower_eq hb k hstep
    have hlog_ge : s ≤ Real.logb b (iteratedLog b k x) := by
      rw [Real.le_logb_iff_rpow_le hb (lt_of_lt_of_le hbs h1)]
      exact h1
    refine ⟨hlog_ge, ?_⟩
    rw [tower_add b k 1, tower_succ, tower_zero, iteratedLog_succ,
      Real.rpow_logb (by linarith) hb.ne' (lt_of_lt_of_le hbs h1)]
    exact h2

/-- `s ≤ iteratedLog b k x` whenever `tower b k s ≤ x` (for `b > 1`). -/
theorem le_iteratedLog_of_tower_le {b s x : ℝ} (hb : 1 < b) (k : ℕ)
    (h : tower b k s ≤ x) : s ≤ iteratedLog b k x :=
  (le_iteratedLog_and_tower_eq hb k h).1

/-- `tower b k (iteratedLog b k x) = x` whenever `tower b k 1 ≤ x` (for `b > 1`). -/
theorem tower_iteratedLog {b x : ℝ} (hb : 1 < b) (k : ℕ) (h : tower b k 1 ≤ x) :
    tower b k (iteratedLog b k x) = x :=
  (le_iteratedLog_and_tower_eq hb k h).2

/-- Strict inequality: `tower b k s < x → s < iteratedLog b k x` (for `b > 1`). -/
theorem lt_iteratedLog_of_tower_lt {b s x : ℝ} (hb : 1 < b) (k : ℕ)
    (h : tower b k s < x) : s < iteratedLog b k x := by
  obtain ⟨h1, h2⟩ := le_iteratedLog_and_tower_eq hb k h.le
  rcases eq_or_lt_of_le h1 with heq | hlt
  · exfalso
    rw [← heq] at h2
    linarith
  · exact hlt

/-- Equivalence `s ≤ iteratedLog b k x ↔ tower b k s ≤ x` on the domain `tower b k 1 ≤ x`. -/
theorem le_iteratedLog_iff {b s x : ℝ} (hb : 1 < b) (k : ℕ)
    (hx : tower b k 1 ≤ x) :
    s ≤ iteratedLog b k x ↔ tower b k s ≤ x := by
  constructor
  · intro h
    calc tower b k s ≤ tower b k (iteratedLog b k x) := tower_mono_arg hb.le k h
      _ = x := tower_iteratedLog hb k hx
  · exact le_iteratedLog_of_tower_le hb k

/-- Upper bound equivalence `iteratedLog b k x ≤ s ↔ x ≤ tower b k s` on `tower b k 1 ≤ x`. -/
theorem iteratedLog_le_iff {b s x : ℝ} (hb : 1 < b) (k : ℕ) (hx : tower b k 1 ≤ x) :
    iteratedLog b k x ≤ s ↔ x ≤ tower b k s := by
  constructor
  · intro h
    calc x = tower b k (iteratedLog b k x) := (tower_iteratedLog hb k hx).symm
      _ ≤ tower b k s := tower_mono_arg hb.le k h
  · intro h
    by_contra hlt
    have hgt : s < iteratedLog b k x := lt_of_not_ge hlt
    have := tower_strictMono_arg hb k hgt
    rw [tower_iteratedLog hb k hx] at this
    linarith

/-- Monotonicity of `iteratedLog b k` on `[tower b k 1, ∞)`. -/
theorem iteratedLog_mono {b x y : ℝ} (hb : 1 < b) (k : ℕ) (hx : tower b k 1 ≤ x) (hxy : x ≤ y) :
    iteratedLog b k x ≤ iteratedLog b k y := by
  have hy : tower b k 1 ≤ y := le_trans hx hxy
  rw [iteratedLog_le_iff hb k hx, tower_iteratedLog hb k hy]
  exact hxy

/-- If `k + c ≤ logStar b x` with `1 ≤ c` and `b > exp (1 / exp 1)`, then
`tower b (c - 1) 1 < iteratedLog b k x`. -/
theorem tower_lt_iteratedLog_of_add_le_logStar {b x : ℝ} (hb : Real.exp (1 / Real.exp 1) < b)
    {k c : ℕ} (hc : 1 ≤ c) (h : k + c ≤ logStar b x) :
    tower b (c - 1) 1 < iteratedLog b k x := by
  have hb1 : 1 < b := one_lt_of_exp_inv_exp_lt hb
  have hx1 : 1 < x := by
    have hpos : 1 ≤ logStar b x := by omega
    by_contra hle
    have hle' : x ≤ tower b 0 1 := by simpa using not_lt.mp hle
    have := (logStar_le_iff hb).mpr hle'
    omega
  have hpred : tower b (logStar b x - 1) 1 < x := tower_logStar_pred_lt hb hx1
  have hle_idx : k + (c - 1) ≤ logStar b x - 1 := by omega
  have hlt : tower b k (tower b (c - 1) 1) < x := by
    rw [← tower_add]
    exact lt_of_le_of_lt ((tower_strictMono_step hb).monotone hle_idx) hpred
  exact lt_iteratedLog_of_tower_lt hb1 k hlt

/-- If `k + c ≤ logStar b x` and `1 ≤ c`, then `tower b k 1 ≤ x`. -/
theorem tower_le_of_add_le_logStar {b x : ℝ} (hb : Real.exp (1 / Real.exp 1) < b)
    {k c : ℕ} (hc : 1 ≤ c) (h : k + c ≤ logStar b x) :
    tower b k 1 ≤ x := by
  have hb1 : 1 < b := one_lt_of_exp_inv_exp_lt hb
  have hx1 : 1 < x := by
    have hpos : 1 ≤ logStar b x := by omega
    by_contra hle
    have hle' : x ≤ tower b 0 1 := by simpa using not_lt.mp hle
    have := (logStar_le_iff hb).mpr hle'
    omega
  have hpred : tower b (logStar b x - 1) 1 < x := tower_logStar_pred_lt hb hx1
  have hle_idx : k ≤ logStar b x - 1 := by omega
  exact le_trans ((tower_strictMono_step hb).monotone hle_idx) hpred.le

/-- If `logStar b x ≤ k + c` and `tower b k 1 ≤ x`, then `iteratedLog b k x ≤ tower b c 1`. -/
theorem iteratedLog_le_tower_of_logStar_le {b x : ℝ} (hb : Real.exp (1 / Real.exp 1) < b)
    {k c : ℕ} (hx : tower b k 1 ≤ x) (h : logStar b x ≤ k + c) :
    iteratedLog b k x ≤ tower b c 1 := by
  have hb1 : 1 < b := one_lt_of_exp_inv_exp_lt hb
  rw [iteratedLog_le_iff hb1 k hx, ← tower_add]
  exact (logStar_le_iff hb).mp h

/-- Smaller base yields larger iterated logarithm: if `1 < a ≤ b` and `tower b k 1 ≤ x`, then
`iteratedLog b k x ≤ iteratedLog a k x`. -/
theorem iteratedLog_antitone_base {a b x : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    ∀ k : ℕ, tower b k 1 ≤ x → iteratedLog b k x ≤ iteratedLog a k x
  | 0, _ => le_rfl
  | k + 1, hx => by
    have hb : 1 < b := lt_of_lt_of_le ha hab
    have hkx : tower b k 1 ≤ x := by
      have h1 : 1 ≤ tower b 1 1 := one_le_tower hb.le le_rfl 1
      calc tower b k 1 ≤ tower b k (tower b 1 1) := tower_mono_arg hb.le k h1
        _ = tower b (k + 1) 1 := by rw [← tower_add]
        _ ≤ x := hx
    have ih := iteratedLog_antitone_base ha hab k hkx
    have h_pos_b : 1 ≤ iteratedLog b k x := le_iteratedLog_of_tower_le hb k hkx
    have h_b_ge : b ≤ iteratedLog b k x := by
      have hpow : tower b k b = tower b (k + 1) 1 := by
        rw [tower_add b k 1 1, tower_succ, tower_zero, Real.rpow_one]
      exact le_iteratedLog_of_tower_le hb k (by rwa [hpow])
    rw [iteratedLog_succ, iteratedLog_succ]
    have hlog_a_pos : 0 < Real.log a := Real.log_pos ha
    have hlog_b_pos : 0 < Real.log b := Real.log_pos hb
    have hlog_le : Real.log a ≤ Real.log b := Real.log_le_log (by linarith) hab
    have hlogx_nonneg : 0 ≤ Real.log (iteratedLog b k x) :=
      Real.log_nonneg h_pos_b
    calc Real.logb b (iteratedLog b k x)
        = Real.log (iteratedLog b k x) / Real.log b := rfl
      _ ≤ Real.log (iteratedLog b k x) / Real.log a :=
          div_le_div_of_nonneg_left hlogx_nonneg hlog_a_pos hlog_le
      _ = Real.logb a (iteratedLog b k x) := rfl
      _ ≤ Real.logb a (iteratedLog a k x) :=
          Real.logb_le_logb_of_le ha (by linarith) ih

/-- Comparing `tower (b ^ 2) k 1` and `tower b (k + 1) 1` for `b ≥ 4`:
`2 * tower (b ^ 2) k 1 + 1 ≤ tower b (k + 1) 1`. -/
theorem two_mul_tower_sq_add_one_le {b : ℝ} (hb : 4 ≤ b) (k : ℕ) :
    2 * tower (b ^ 2) k 1 + 1 ≤ tower b (k + 1) 1 := by
  induction k with
  | zero =>
    simp only [tower_zero, tower_succ, Real.rpow_one]
    linarith
  | succ k ih =>
    have hb_pos : 0 < b := by linarith
    have hb2_pos : 0 < b ^ 2 := by positivity
    rw [tower_succ, tower_succ (k := k + 1)]
    have hpow_eq : (b ^ 2) ^ tower (b ^ 2) k 1 = b ^ (2 * tower (b ^ 2) k 1) := by
      rw [← Real.rpow_natCast b 2, ← Real.rpow_mul hb_pos.le]
      ring_nf
    rw [hpow_eq]
    have hA_nonneg : 0 ≤ 2 * tower (b ^ 2) k 1 := by
      have := tower_pos hb2_pos one_pos k
      linarith
    have h1_le : (1 : ℝ) ≤ b ^ (2 * tower (b ^ 2) k 1) :=
      Real.one_le_rpow (by linarith) hA_nonneg
    calc 2 * b ^ (2 * tower (b ^ 2) k 1) + 1
        ≤ 4 * b ^ (2 * tower (b ^ 2) k 1) := by linarith
      _ ≤ b * b ^ (2 * tower (b ^ 2) k 1) :=
          mul_le_mul_of_nonneg_right hb (by positivity)
      _ = b ^ (2 * tower (b ^ 2) k 1 + 1) := by
          rw [Real.rpow_add hb_pos, Real.rpow_one, mul_comm]
      _ ≤ b ^ tower b (k + 1) 1 :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) ih

/-- For `b ≥ 4`, `logStar b x` and `logStar (b ^ 2) x` differ by at most `1`. -/
theorem logStar_sq_ge {b : ℝ} (hb : 4 ≤ b) (x : ℝ) :
    logStar b x ≤ logStar (b ^ 2) x + 1 ∧ logStar (b ^ 2) x ≤ logStar b x := by
  have hb_thr : Real.exp (1 / Real.exp 1) < b := lt_trans exp_inv_exp_lt_two (by linarith)
  have hb2_thr : Real.exp (1 / Real.exp 1) < b ^ 2 := lt_trans hb_thr (by nlinarith)
  constructor
  · rw [logStar_le_iff hb_thr]
    have h1 := le_tower_logStar hb2_thr x
    have h2 := two_mul_tower_sq_add_one_le hb (logStar (b ^ 2) x)
    have hpos := tower_pos (b := b ^ 2) (by positivity) one_pos (logStar (b ^ 2) x)
    linarith
  · rw [logStar_le_iff hb2_thr]
    have h1 := le_tower_logStar hb_thr x
    have h2 : tower b (logStar b x) 1 ≤ tower (b ^ 2) (logStar b x) 1 :=
      tower_mono_base (by linarith) (by nlinarith) zero_le_one (logStar b x)
    exact le_trans h1 h2

/-! ### Formalization Note #2: Counterexamples and Repaired Proposition 2.2 -/

/-- Counterexample (part 1) to the literal statement of Proposition 2.2:
for `a = √2 > 1`, `tower a r 1 ≤ 2` for every `r : ℕ`, so the defining set of `log_a^*(3)` is
empty. -/
theorem proposition_2_2_counterexample_small_base :
    1 < Real.sqrt 2 ∧ (∀ r : ℕ, tower (Real.sqrt 2) r 1 ≤ 2) ∧
      {r : ℕ | (3 : ℝ) ≤ tower (Real.sqrt 2) r 1} = ∅ := by
  have hsq : Real.sqrt 2 ^ (2 : ℝ) = 2 := by
    rw [Real.rpow_two, Real.sq_sqrt (by norm_num)]
  have h1 : 1 < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hbound : ∀ r : ℕ, tower (Real.sqrt 2) r 1 ≤ 2 := by
    intro r
    induction r with
    | zero =>
      simp only [tower_zero]
      norm_num
    | succ r ih =>
      rw [tower_succ]
      calc Real.sqrt 2 ^ tower (Real.sqrt 2) r 1
          ≤ Real.sqrt 2 ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1.le ih
        _ = 2 := hsq
  refine ⟨h1, hbound, ?_⟩
  ext r
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
  linarith [hbound r]

/-- Counterexample (part 2) to the literal constant `log_a b` in Proposition 2.2(1):
for `a = 2, b = 4` (with `log_a b = 2`), for every `T : ℕ` there exists `x ≥ 1` with
`2 + T ≤ logStar 2 x` such that `iteratedLog 2 2 x > Real.logb 2 4 * iteratedLog 4 2 x`. -/
theorem proposition_2_2_counterexample_factor :
    ∀ T : ℕ, ∃ x : ℝ, 1 ≤ x ∧ 2 + T ≤ logStar 2 x ∧
      Real.logb 2 4 * iteratedLog 4 2 x < iteratedLog 2 2 x := by
  intro T
  let x := tower 2 (T + 3) 1
  have h2 : Real.exp (1 / Real.exp 1) < 2 := exp_inv_exp_lt_two
  have hx1 : 1 ≤ x := one_le_tower (by norm_num) le_rfl (T + 3)
  have hls : 2 + T ≤ logStar 2 x := by
    rw [logStar_tower h2]
    omega
  have hx_ge : (16 : ℝ) ≤ x := by
    have h3 : (16 : ℝ) = tower 2 3 1 := by
      simp only [tower_succ, tower_zero]
      norm_num
    rw [h3]
    exact (tower_strictMono_step h2).monotone (by omega)
  have hlog24 : Real.logb 2 4 = 2 := by
    have h4 : (4 : ℝ) = 2 ^ (2 : ℝ) := by norm_num
    rw [h4, Real.logb_rpow (by norm_num) (by norm_num)]
  have hlog2x_pos : 0 < Real.logb 2 x := by
    rw [Real.logb_pos_iff (by norm_num) (by linarith)]
    linarith
  have hlog4x : Real.logb 4 x = Real.logb 2 x / 2 := by
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      have : (4 : ℝ) = 2 ^ (2 : ℕ) := by norm_num
      rw [this, Real.log_pow]
      ring
    simp only [Real.logb, h4]
    ring
  have hlog4x_pos : 0 < Real.logb 4 x := by linarith
  have hiter4 : iteratedLog 4 2 x = Real.logb 4 (Real.logb 2 x / 2) := by
    simp only [iteratedLog_succ, iteratedLog_zero, hlog4x]
  have hiter2 : iteratedLog 2 2 x = Real.logb 2 (Real.logb 2 x) := by
    simp only [iteratedLog_succ, iteratedLog_zero]
  have hrel : Real.logb 2 4 * iteratedLog 4 2 x = Real.logb 2 (Real.logb 2 x / 2) := by
    rw [hlog24, hiter4]
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      have : (4 : ℝ) = 2 ^ (2 : ℕ) := by norm_num
      rw [this, Real.log_pow]
      ring
    simp only [Real.logb, h4]
    field_simp
  have hdiv_lt : Real.logb 2 x / 2 < Real.logb 2 x := by linarith
  refine ⟨x, hx1, hls, ?_⟩
  rw [hrel, hiter2]
  exact Real.logb_lt_logb (by norm_num) (by linarith) hdiv_lt

/-- Repaired Proposition 2.2: for any `1 < a < b` with `exp (1 / exp 1) < b`, there exists
`T : ℕ` such that for all `x ≥ 1` and all `k ≥ 1` with `k + T ≤ logStar b x`:
1. `iteratedLog a k x ≤ 2 * Real.logb a b * iteratedLog b k x`;
2. `iteratedLog a k (x ^ 2) ≤ 2 * iteratedLog a k x`. -/
theorem proposition_2_2_repaired {a b : ℝ} (ha : 1 < a) (hab : a < b)
    (hb : Real.exp (1 / Real.exp 1) < b) :
    ∃ T : ℕ, ∀ x : ℝ, 1 ≤ x → ∀ k : ℕ, 1 ≤ k → k + T ≤ logStar b x →
      iteratedLog a k x ≤ 2 * Real.logb a b * iteratedLog b k x ∧
      iteratedLog a k (x ^ 2) ≤ 2 * iteratedLog a k x := by
  have hb1 : 1 < b := one_lt_of_exp_inv_exp_lt hb
  set c := Real.logb a b
  have hc_gt : 1 < c := by
    rw [Real.lt_logb_iff_rpow_lt ha (by linarith), Real.rpow_one]
    exact hab
  let M := max (max (Real.logb b (2 * c)) (Real.logb a 2)) 2
  obtain ⟨r0, hr0⟩ := exists_le_tower hb M
  refine ⟨r0 + 1, fun x _hx k hk hkr => ?_⟩
  have hlogb_ge : ∀ j, 1 ≤ j → j ≤ k → M ≤ iteratedLog b j x := by
    intro j _ hjk
    have hjr : j + (r0 + 1) ≤ logStar b x := by omega
    have hlt := tower_lt_iteratedLog_of_add_le_logStar hb (by omega) hjr
    simp only [Nat.add_sub_cancel] at hlt
    exact le_trans hr0 hlt.le
  have htower_le : ∀ j, j ≤ k → tower b j 1 ≤ x := by
    intro j hjk
    exact tower_le_of_add_le_logStar hb (c := r0 + 1) (by omega) (by omega)
  have hpart1 : ∀ j, 1 ≤ j → j ≤ k →
      iteratedLog a j x ≤ 2 * c * iteratedLog b j x := by
    intro j hj
    induction j with
    | zero => omega
    | succ j ih =>
      intro hjk
      rcases Nat.eq_zero_or_pos j with rfl | hjpos
      · simp only [iteratedLog_succ, iteratedLog_zero]
        have hch : Real.logb a x = c * Real.logb b x := by
          simp only [c, Real.logb]
          have hlb : Real.log b ≠ 0 := (Real.log_pos hb1).ne'
          field_simp
        have hpos : 0 ≤ Real.logb b x := by
          have := hlogb_ge 1 le_rfl hjk
          simp only [iteratedLog_succ, iteratedLog_zero] at this
          have h2le : (2 : ℝ) ≤ M := le_max_right _ _
          linarith
        rw [hch]
        nlinarith
      · have ih' := ih hjpos (by omega)
        have hbj_ge : M ≤ iteratedLog b j x := hlogb_ge j hjpos (by omega)
        have hbj_pos : 0 < iteratedLog b j x := by
          have h2le : (2 : ℝ) ≤ M := le_max_right _ _
          linarith
        have hbj1_ge : M ≤ iteratedLog b (j + 1) x := hlogb_ge (j + 1) (by omega) hjk
        have h_logb_2c : Real.logb b (2 * c) ≤ iteratedLog b (j + 1) x := by
          have h1 : Real.logb b (2 * c) ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
          exact le_trans h1 hbj1_ge
        have haj_pos : 0 < iteratedLog a j x := by
          have := iteratedLog_antitone_base ha hab.le j (htower_le j (by omega))
          linarith
        rw [iteratedLog_succ, iteratedLog_succ]
        have h2c_pos : 0 < 2 * c := by linarith
        have hlog_mono : Real.logb a (iteratedLog a j x) ≤
            Real.logb a (2 * c * iteratedLog b j x) :=
          Real.logb_le_logb_of_le ha haj_pos ih'
        rw [Real.logb_mul h2c_pos.ne' hbj_pos.ne'] at hlog_mono
        have hch1 : Real.logb a (2 * c) = c * Real.logb b (2 * c) := by
          simp only [c, Real.logb]
          have hlb : Real.log b ≠ 0 := (Real.log_pos hb1).ne'
          field_simp
        have hch2 : Real.logb a (iteratedLog b j x) = c * Real.logb b (iteratedLog b j x) := by
          simp only [c, Real.logb]
          have hlb : Real.log b ≠ 0 := (Real.log_pos hb1).ne'
          field_simp
        rw [hch1, hch2] at hlog_mono
        rw [iteratedLog_succ] at h_logb_2c
        nlinarith
  have hpart2 : ∀ j, 1 ≤ j → j ≤ k →
      iteratedLog a j (x ^ 2) ≤ 2 * iteratedLog a j x := by
    intro j hj
    induction j with
    | zero => omega
    | succ j ih =>
      intro hjk
      rcases Nat.eq_zero_or_pos j with rfl | hjpos
      · simp only [iteratedLog_succ, iteratedLog_zero]
        have hx_pos : 0 < x := lt_of_lt_of_le one_pos (by linarith)
        rw [Real.logb_pow]
        norm_num
      · have ih' := ih hjpos (by omega)
        have hbj_ge : M ≤ iteratedLog b j x := hlogb_ge j hjpos (by omega)
        have hbj1_ge : M ≤ iteratedLog b (j + 1) x := hlogb_ge (j + 1) (by omega) hjk
        have haj_ge : iteratedLog b j x ≤ iteratedLog a j x :=
          iteratedLog_antitone_base ha hab.le j (htower_le j (by omega))
        have haj1_ge : iteratedLog b (j + 1) x ≤ iteratedLog a (j + 1) x :=
          iteratedLog_antitone_base ha hab.le (j + 1) (htower_le (j + 1) hjk)
        have h_log_a2 : Real.logb a 2 ≤ iteratedLog a (j + 1) x := by
          have h1 : Real.logb a 2 ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
          exact le_trans h1 (le_trans hbj1_ge haj1_ge)
        have haj_pos : 0 < iteratedLog a j x := by
          have h2le : (2 : ℝ) ≤ M := le_max_right _ _
          linarith
        have hx_le_sq : x ≤ x ^ 2 := by nlinarith
        have hta_le : tower a j 1 ≤ x :=
          le_trans (tower_mono_base ha.le hab.le zero_le_one j) (htower_le j (by omega))
        have haj_sq_pos : 0 < iteratedLog a j (x ^ 2) :=
          lt_of_lt_of_le haj_pos (iteratedLog_mono ha j hta_le hx_le_sq)
        rw [iteratedLog_succ]
        calc Real.logb a (iteratedLog a j (x ^ 2))
            ≤ Real.logb a (2 * iteratedLog a j x) :=
              Real.logb_le_logb_of_le ha haj_sq_pos ih'
          _ = Real.logb a 2 + Real.logb a (iteratedLog a j x) :=
              Real.logb_mul two_ne_zero haj_pos.ne'
          _ ≤ 2 * iteratedLog a (j + 1) x := by
              rw [iteratedLog_succ] at h_log_a2 ⊢
              linarith
  exact ⟨hpart1 k hk le_rfl, hpart2 k hk le_rfl⟩

end Papers.toc_v006a006
