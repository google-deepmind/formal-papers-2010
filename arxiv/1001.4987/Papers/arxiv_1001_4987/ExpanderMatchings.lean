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

public import Papers.arxiv_1001_4987.SeededPerm
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Data.Finset.Powerset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Binary entropy, random-permutation avoidance, and 5-matching bipartite expansion

This module provides the shared analytic and probabilistic machinery used in the inapproximability
proof for `#IS_25` (Dyer–Frieze–Jerrum 2002):

1. Elementary binomial-entropy bounds (`binEnt`, `choose_le_exp_binEnt`,
   `exp_binEnt_le_mul_choose`, `choose_le_e_pow`, `choose_div_choose_le_pow`).
2. Exact permutation-avoidance counting (`card_perm_mapsTo_mul_choose` and
   `perm_disjoint_prob_le_pow`).
3. Marginal distribution of contiguous sub-slices of uniform bit strings
   (`sum_bits_slice_div_two_pow`).
4. Asymptotic `O(1 / n^2)` failure-probability bound for 5 independent random matchings on
   `Fin n` to satisfy the `3 / 2` bipartite expansion property (`exists_N0_bad_matchings_le`).

## Main definitions

* `Papers.arxiv_1001_4987.binEnt`
* `Papers.arxiv_1001_4987.OneSidedGood`
* `Papers.arxiv_1001_4987.GoodMatchings`

## Main results

* `Papers.arxiv_1001_4987.choose_le_exp_binEnt`
* `Papers.arxiv_1001_4987.exp_binEnt_le_mul_choose`
* `Papers.arxiv_1001_4987.card_perm_mapsTo_mul_choose`
* `Papers.arxiv_1001_4987.perm_disjoint_prob_le_pow`
* `Papers.arxiv_1001_4987.sum_bits_slice_div_two_pow`
* `Papers.arxiv_1001_4987.exists_N0_bad_matchings_le`
-/

public section

namespace Papers.arxiv_1001_4987

/-! ### Elementary binary entropy and binomial coefficient bounds -/

/-- Natural-logarithm binary entropy `H(p) = -p log p - (1 - p) log (1 - p)` on `(0, 1)`,
extended by `0` outside `(0, 1)`. -/
@[expose] noncomputable def binEnt (p : ℝ) : ℝ :=
  if p ≤ 0 ∨ 1 ≤ p then 0 else -p * Real.log p - (1 - p) * Real.log (1 - p)

theorem binEnt_of_mem_Ioo {p : ℝ} (h0 : 0 < p) (h1 : p < 1) :
    binEnt p = -p * Real.log p - (1 - p) * Real.log (1 - p) := by
  unfold binEnt
  rw [ite_eq_right_iff]
  intro h; exfalso; rcases h with h | h <;> linarith

theorem binEnt_eq_zero_of_not_mem_Ioo {p : ℝ} (h : p ≤ 0 ∨ 1 ≤ p) :
    binEnt p = 0 := by
  unfold binEnt
  simp [h]

theorem binEnt_zero : binEnt 0 = 0 := by simp [binEnt]

theorem binEnt_one : binEnt 1 = 0 := by simp [binEnt]

theorem binEnt_eq_negMulLog (p : ℝ) :
    binEnt p = Real.negMulLog (max 0 (min 1 p)) + Real.negMulLog (1 - max 0 (min 1 p)) := by
  unfold binEnt
  split_ifs with h
  · rcases h with hp0 | hp1
    · have : max 0 (min 1 p) = 0 := by simp [min_eq_right (by linarith : p ≤ 1), hp0]
      simp [this]
    · have : max 0 (min 1 p) = 1 := by simp [min_eq_left hp1]
      simp [this]
  · push Not at h
    have : max 0 (min 1 p) = p := by
      rw [min_eq_right h.2.le, max_eq_right h.1.le]
    rw [this, Real.negMulLog_def]
    dsimp only
    ring

theorem continuous_binEnt : Continuous binEnt := by
  have heq : binEnt = fun p : ℝ =>
      Real.negMulLog (max 0 (min 1 p)) + Real.negMulLog (1 - max 0 (min 1 p)) :=
    funext binEnt_eq_negMulLog
  rw [heq]
  have hclamp : Continuous fun p : ℝ => max (0 : ℝ) (min 1 p) :=
    continuous_const.max (continuous_const.min continuous_id)
  exact (Real.continuous_negMulLog.comp hclamp).add
    (Real.continuous_negMulLog.comp (continuous_const.sub hclamp))

theorem binEnt_nonneg (p : ℝ) : 0 ≤ binEnt p := by
  unfold binEnt
  split_ifs with h
  · exact le_rfl
  · push Not at h
    have hlp : Real.log p ≤ 0 := Real.log_nonpos h.1.le h.2.le
    have hlq : Real.log (1 - p) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
    nlinarith

theorem binEnt_symm (p : ℝ) : binEnt (1 - p) = binEnt p := by
  unfold binEnt
  by_cases h : p ≤ 0 ∨ 1 ≤ p
  · have h' : 1 - p ≤ 0 ∨ 1 ≤ 1 - p := by rcases h with h | h <;> [right; left] <;> linarith
    simp only [h, h', ↓reduceIte]
  · have h' : ¬ (1 - p ≤ 0 ∨ 1 ≤ 1 - p) := by
      push Not at h ⊢; exact ⟨by linarith, by linarith⟩
    simp only [h, h', ↓reduceIte, sub_sub_cancel]
    ring

/-- Upper bound `C(n, k) ≤ exp(n * H(k / n))` from the binomial theorem. -/
theorem choose_le_exp_binEnt {n k : ℕ} (hk : k ≤ n) :
    (n.choose k : ℝ) ≤ Real.exp ((n : ℝ) * binEnt ((k : ℝ) / n)) := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp [binEnt_zero]
  by_cases hkn : k = n
  · subst hkn
    have hn0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk0
    simp [div_self hn0, binEnt_one]
  have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
  have hkltn : k < n := lt_of_le_of_ne hk hkn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (lt_trans hkpos hkltn)
  set p : ℝ := (k : ℝ) / n
  have hp0 : 0 < p := div_pos (by exact_mod_cast hkpos) hnpos
  have hp1 : p < 1 := (div_lt_one hnpos).mpr (by exact_mod_cast hkltn)
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hterm : (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) ≤ 1 := by
    have hsum := add_pow p (1 - p) n
    rw [add_sub_cancel, one_pow] at hsum
    have hmem : k ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
    calc (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)
        = p ^ k * (1 - p) ^ (n - k) * (n.choose k : ℝ) := by ring
      _ ≤ ∑ j ∈ Finset.range (n + 1), p ^ j * (1 - p) ^ (n - j) * (n.choose j : ℝ) :=
          Finset.single_le_sum
            (f := fun j => p ^ j * (1 - p) ^ (n - j) * (n.choose j : ℝ))
            (fun j _ => by positivity) hmem
      _ = 1 := hsum.symm
  have hexp : p ^ k * (1 - p) ^ (n - k) = Real.exp (-((n : ℝ) * binEnt p)) := by
    rw [binEnt_of_mem_Ioo hp0 hp1]
    have hnk : ((n - k : ℕ) : ℝ) = (n : ℝ) * (1 - p) := by
      rw [Nat.cast_sub hk]; dsimp only [p]; field_simp
    have hk_eq : (k : ℝ) = (n : ℝ) * p := by dsimp only [p]; field_simp
    rw [← Real.exp_log (pow_pos hp0 k), ← Real.exp_log (pow_pos h1p (n - k)), ← Real.exp_add,
      Real.log_pow, Real.log_pow, hk_eq, hnk]
    congr 1; ring
  have h1 : (n.choose k : ℝ) * Real.exp (-((n : ℝ) * binEnt p)) ≤ 1 := by
    rw [← hexp, ← mul_assoc]; exact hterm
  have hpos : 0 < Real.exp ((n : ℝ) * binEnt p) := Real.exp_pos _
  have h2 := mul_le_mul_of_nonneg_right h1 hpos.le
  rwa [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one, one_mul] at h2

/-- Lower bound `exp(n * H(k / n)) ≤ (n + 1) * C(n, k)` by unimodality of `Binomial(n, k / n)`. -/
theorem exp_binEnt_le_mul_choose {n k : ℕ} (hk : k ≤ n) :
    Real.exp ((n : ℝ) * binEnt ((k : ℝ) / n)) ≤ ((n : ℝ) + 1) * (n.choose k : ℝ) := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp [binEnt_zero]
  by_cases hkn : k = n
  · subst hkn
    have hn0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk0
    simp [div_self hn0, binEnt_one]
  have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
  have hkltn : k < n := lt_of_le_of_ne hk hkn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (lt_trans hkpos hkltn)
  set p : ℝ := (k : ℝ) / n
  have hp0 : 0 < p := div_pos (by exact_mod_cast hkpos) hnpos
  have hp1 : p < 1 := (div_lt_one hnpos).mpr (by exact_mod_cast hkltn)
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  let f (j : ℕ) : ℝ := p ^ j * (1 - p) ^ (n - j) * (n.choose j : ℝ)
  have hstep : ∀ j < n,
      (j + 1 ≤ k → f j ≤ f (j + 1)) ∧ (k ≤ j → f (j + 1) ≤ f j) := by
    intro j hj
    have hch : ((j + 1 : ℕ) : ℝ) * (n.choose (j + 1) : ℝ) =
        ((n - j : ℕ) : ℝ) * (n.choose j : ℝ) := by
      have hnat : (j + 1) * n.choose (j + 1) = (n - j) * n.choose j := by
        have h := Nat.choose_succ_right_eq n j
        linarith [mul_comm (n.choose (j + 1)) (j + 1), mul_comm (n.choose j) (n - j)]
      exact_mod_cast hnat
    have hpow1 : p ^ (j + 1) = p ^ j * p := pow_succ p j
    have hpow2 : (1 - p) ^ (n - j) = (1 - p) ^ (n - (j + 1)) * (1 - p) := by
      have : n - j = (n - (j + 1)) + 1 := by omega
      rw [this, pow_succ]
    have h1p_eq : 1 - p = ((n - k : ℕ) : ℝ) / n := by
      dsimp only [p]; rw [Nat.cast_sub hk]; field_simp
    have hrel : ((j + 1 : ℕ) : ℝ) * (n : ℝ) * f (j + 1) =
        ((n - j : ℕ) : ℝ) * (k : ℝ) * (p ^ j * (1 - p) ^ (n - (j + 1)) * (n.choose j : ℝ)) ∧
        ((j + 1 : ℕ) : ℝ) * (n : ℝ) * f j =
        ((j + 1 : ℕ) : ℝ) * ((n - k : ℕ) : ℝ) *
          (p ^ j * (1 - p) ^ (n - (j + 1)) * (n.choose j : ℝ)) := by
      constructor
      · dsimp only [f]
        rw [hpow1]
        have : ((j + 1 : ℕ) : ℝ) * (n : ℝ) * (p ^ j * p * (1 - p) ^ (n - (j + 1)) *
              (n.choose (j + 1) : ℝ)) =
            (p ^ j * (1 - p) ^ (n - (j + 1))) * ((n : ℝ) * p) *
              (((j + 1 : ℕ) : ℝ) * (n.choose (j + 1) : ℝ)) := by ring
        rw [this, hch, show (n : ℝ) * p = k from by dsimp only [p]; field_simp]
        ring
      · dsimp only [f]
        rw [hpow2, h1p_eq]
        field_simp
    have hfac_nn : 0 ≤ p ^ j * (1 - p) ^ (n - (j + 1)) * (n.choose j : ℝ) := by positivity
    have hjn_pos : 0 < ((j + 1 : ℕ) : ℝ) * (n : ℝ) := by positivity
    constructor
    · intro hjk
      have hcmp : ((j + 1 : ℕ) : ℝ) * ((n - k : ℕ) : ℝ) ≤ ((n - j : ℕ) : ℝ) * (k : ℝ) := by
        have hnat : (j + 1) * (n - k) ≤ (n - j) * k := by
          zify [hk, le_of_lt hj]
          nlinarith
        exact_mod_cast hnat
      have hmul := mul_le_mul_of_nonneg_right hcmp hfac_nn
      rw [← hrel.1, ← hrel.2] at hmul
      exact le_of_mul_le_mul_left hmul hjn_pos
    · intro hkj
      have hcmp : ((n - j : ℕ) : ℝ) * (k : ℝ) ≤ ((j + 1 : ℕ) : ℝ) * ((n - k : ℕ) : ℝ) := by
        have hnat : (n - j) * k ≤ (j + 1) * (n - k) := by
          zify [hk, le_of_lt hj]
          nlinarith
        exact_mod_cast hnat
      have hmul := mul_le_mul_of_nonneg_right hcmp hfac_nn
      rw [← hrel.1, ← hrel.2] at hmul
      exact le_of_mul_le_mul_left hmul hjn_pos
  have hmax : ∀ j ≤ n, f j ≤ f k := by
    have hinc : ∀ a b, a ≤ b → b ≤ k → f a ≤ f b := by
      intro a b hab
      induction b, hab using Nat.le_induction with
      | base => intro _; exact le_rfl
      | succ m ham ih =>
        intro hmk
        exact (ih (by omega)).trans ((hstep m (by omega)).1 hmk)
    have hdec : ∀ a b, k ≤ a → a ≤ b → b ≤ n → f b ≤ f a := by
      intro a b hka hab
      induction b, hab using Nat.le_induction with
      | base => intro _; exact le_rfl
      | succ m ham ih =>
        intro hmn
        exact ((hstep m (by omega)).2 (by omega)).trans (ih (by omega))
    intro j hj
    by_cases hjk : j ≤ k
    · exact hinc j k hjk le_rfl
    · exact hdec k j le_rfl (by omega) hj
  have hsum_le : (1 : ℝ) ≤ ((n : ℝ) + 1) * f k := by
    have hsum := add_pow p (1 - p) n
    rw [add_sub_cancel, one_pow] at hsum
    calc (1 : ℝ) = ∑ j ∈ Finset.range (n + 1), f j := hsum
      _ ≤ ∑ _ ∈ Finset.range (n + 1), f k :=
          Finset.sum_le_sum fun j hj => hmax j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
      _ = ((n : ℝ) + 1) * f k := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  have hexp : p ^ k * (1 - p) ^ (n - k) = Real.exp (-((n : ℝ) * binEnt p)) := by
    rw [binEnt_of_mem_Ioo hp0 hp1]
    have hnk : ((n - k : ℕ) : ℝ) = (n : ℝ) * (1 - p) := by
      rw [Nat.cast_sub hk]; dsimp only [p]; field_simp
    have hk_eq : (k : ℝ) = (n : ℝ) * p := by dsimp only [p]; field_simp
    rw [← Real.exp_log (pow_pos hp0 k), ← Real.exp_log (pow_pos h1p (n - k)), ← Real.exp_add,
      Real.log_pow, Real.log_pow, hk_eq, hnk]
    congr 1; ring
  have h1 : (1 : ℝ) ≤ ((n : ℝ) + 1) * (n.choose k : ℝ) * Real.exp (-((n : ℝ) * binEnt p)) := by
    calc (1 : ℝ) ≤ ((n : ℝ) + 1) * f k := hsum_le
      _ = ((n : ℝ) + 1) * (n.choose k : ℝ) * (p ^ k * (1 - p) ^ (n - k)) := by dsimp only [f]; ring
      _ = _ := by rw [hexp]
  have hpos : 0 < Real.exp ((n : ℝ) * binEnt p) := Real.exp_pos _
  have h2 := mul_le_mul_of_nonneg_right h1 hpos.le
  rwa [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one, one_mul] at h2

/-- Elementary Stirling-free upper bound `C(n, k) ≤ (e * n / k) ^ k` for `1 ≤ k`. -/
theorem choose_le_e_pow (n k : ℕ) (hk : 1 ≤ k) :
    (n.choose k : ℝ) ≤ (Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ k := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hfact_pos : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hdesc : (n.choose k : ℝ) * (k.factorial : ℝ) ≤ (n : ℝ) ^ k := by
    have h1 : k.factorial * n.choose k = n.descFactorial k :=
      Nat.descFactorial_eq_factorial_mul_choose n k |>.symm
    have h2 : n.descFactorial k ≤ n ^ k := Nat.descFactorial_le_pow n k
    have h3 : (n.choose k * k.factorial : ℕ) ≤ n ^ k := by rw [mul_comm, h1]; exact h2
    exact_mod_cast h3
  have hexp_k : (k : ℝ) ^ k / (k.factorial : ℝ) ≤ Real.exp (k : ℝ) := by
    have hsum := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ k by positivity) (k + 1)
    have hmem : k ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_self k)
    exact (Finset.single_le_sum (fun j _ => by positivity) hmem).trans hsum
  have hexp_pow : Real.exp (k : ℝ) = (Real.exp 1) ^ k := by
    rw [← Real.exp_nat_mul, mul_one]
  calc (n.choose k : ℝ)
      ≤ (n : ℝ) ^ k / (k.factorial : ℝ) := (le_div_iff₀ hfact_pos).mpr hdesc
    _ = ((n : ℝ) / (k : ℝ)) ^ k * ((k : ℝ) ^ k / (k.factorial : ℝ)) := by
        rw [div_pow]; field_simp
    _ ≤ ((n : ℝ) / (k : ℝ)) ^ k * (Real.exp 1) ^ k := by
        gcongr; rwa [← hexp_pow]
    _ = (Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ k := by
        rw [← mul_pow]; congr 1; ring

/-- Falling-factorial ratio bound `C(s, b) / C(n, b) ≤ (s / n) ^ b` for `b ≤ s ≤ n`. -/
theorem choose_div_choose_le_pow {n s b : ℕ} (hs : s ≤ n) (hb : b ≤ s) :
    (s.choose b : ℝ) / (n.choose b : ℝ) ≤ ((s : ℝ) / (n : ℝ)) ^ b := by
  rcases eq_or_ne n 0 with rfl | hn0
  · have hb0 : b = 0 := by omega
    subst hb0; simp
  have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
  have hch_pos : (0 : ℝ) < (n.choose b : ℝ) := by
    exact_mod_cast Nat.choose_pos (hb.trans hs)
  have hfact_pos : (0 : ℝ) < (b.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos b
  have hdesc_eq : (s.choose b : ℝ) / (n.choose b : ℝ) =
      (s.descFactorial b : ℝ) / (n.descFactorial b : ℝ) := by
    have h1 : (s.descFactorial b : ℝ) = (b.factorial : ℝ) * (s.choose b : ℝ) := by
      exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose s b
    have h2 : (n.descFactorial b : ℝ) = (b.factorial : ℝ) * (n.choose b : ℝ) := by
      exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose n b
    rw [h1, h2, mul_div_mul_left _ _ hfact_pos.ne']
  rw [hdesc_eq]
  have hprod : ∀ m k : ℕ, k ≤ m →
      (m.descFactorial k : ℝ) = ∏ i ∈ Finset.range k, ((m : ℝ) - (i : ℝ)) := by
    intro m k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hkm
      rw [Nat.descFactorial_succ, Finset.prod_range_succ, Nat.cast_mul, ih (by omega),
        Nat.cast_sub (by omega), mul_comm]
  rw [hprod s b hb, hprod n b (hb.trans hs), ← Finset.prod_div_distrib]
  have hprod_le : ∀ m : ℕ, m ≤ b →
      ∏ i ∈ Finset.range m, (((s : ℝ) - (i : ℝ)) / ((n : ℝ) - (i : ℝ))) ≤
        ((s : ℝ) / (n : ℝ)) ^ m := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hmb
      rw [Finset.prod_range_succ, pow_succ]
      have hterm_le : ((s : ℝ) - (m : ℝ)) / ((n : ℝ) - (m : ℝ)) ≤ (s : ℝ) / (n : ℝ) := by
        have hnm : (0 : ℝ) < (n : ℝ) - (m : ℝ) := by
          have : (m : ℝ) < (n : ℝ) := by exact_mod_cast (show m < n by omega)
          linarith
        rw [div_le_div_iff₀ hnm hnpos]
        have hsn : (s : ℝ) ≤ (n : ℝ) := by exact_mod_cast hs
        have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        nlinarith
      have hterm_nn : 0 ≤ ((s : ℝ) - (m : ℝ)) / ((n : ℝ) - (m : ℝ)) := by
        have hsm : (m : ℝ) ≤ (s : ℝ) := by exact_mod_cast (show m ≤ s by omega)
        have hnm : (m : ℝ) < (n : ℝ) := by exact_mod_cast (show m < n by omega)
        exact div_nonneg (by linarith) (by linarith)
      exact mul_le_mul (ih (by omega)) hterm_le hterm_nn (by positivity)
  exact hprod_le b le_rfl

/-! ### Exact permutation-avoidance counting and bit-slice marginals -/

/-- Exact orbit-stabilizer identity: for `X, T ⊆ Fin n` with `|X| = b`, `|T| = s`, the number of
permutations `σ : Equiv.Perm (Fin n)` mapping `X` into `T` satisfies
`#{σ | ∀ x ∈ X, σ x ∈ T} * C(n, b) = C(s, b) * n!`. -/
theorem card_perm_mapsTo_mul_choose {n : ℕ} (X T : Finset (Fin n)) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => ∀ x ∈ X, σ x ∈ T).card *
        n.choose X.card =
      T.card.choose X.card * n.factorial := by
  classical
  set b := X.card
  -- For any two `b`-element subsets `Y₁, Y₂ ⊆ Fin n`, their fibers have the same size.
  have hfiber_eq : ∀ Y₁ Y₂ : Finset (Fin n), Y₁.card = b → Y₂.card = b →
      (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => X.image σ = Y₁).card =
      (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => X.image σ = Y₂).card := by
    intro Y₁ Y₂ h1 h2
    have hY12 : Fintype.card Y₁ = Fintype.card Y₂ := by simp [h1, h2]
    have hC12 : Fintype.card (Y₁ᶜ : Finset (Fin n)) = Fintype.card (Y₂ᶜ : Finset (Fin n)) := by
      simp [h1, h2]
    let eY : {x // x ∈ Y₁} ≃ {x // x ∈ Y₂} := Fintype.equivOfCardEq hY12
    let eC : {x // x ∉ Y₁} ≃ {x // x ∉ Y₂} :=
      (Equiv.subtypeEquivRight fun _ => Finset.mem_compl.symm).trans
        ((Fintype.equivOfCardEq hC12).trans
          (Equiv.subtypeEquivRight fun _ => Finset.mem_compl))
    let τ : Equiv.Perm (Fin n) :=
      (Equiv.sumCompl (· ∈ Y₁)).symm.trans ((Equiv.sumCongr eY eC).trans (Equiv.sumCompl (· ∈ Y₂)))
    have hτ : ∀ y : Fin n, τ y ∈ Y₂ ↔ y ∈ Y₁ := by
      intro y
      by_cases hy : y ∈ Y₁
      · have : τ y = (eY ⟨y, hy⟩).1 := by simp [τ, Equiv.sumCompl, hy]
        rw [this]; exact ⟨fun _ => hy, fun _ => (eY ⟨y, hy⟩).2⟩
      · have : τ y = (eC ⟨y, hy⟩).1 := by simp [τ, Equiv.sumCompl, hy]
        rw [this]; exact ⟨fun h => absurd h (eC ⟨y, hy⟩).2, fun h => absurd h hy⟩
    refine Finset.card_bij (fun σ _ => τ * σ) (fun σ hσ => ?_) (fun σ₁ _ σ₂ _ h => ?_)
      (fun σ hσ => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      ext z
      simp only [Finset.mem_image, Equiv.Perm.coe_mul, Function.comp_apply]
      constructor
      · rintro ⟨x, hx, rfl⟩; exact (hτ (σ x)).mpr (hσ ▸ Finset.mem_image_of_mem σ hx)
      · intro hz
        have hmem : τ.symm z ∈ Y₁ := (hτ (τ.symm z)).mp (by simpa using hz)
        rw [← hσ] at hmem
        obtain ⟨x, hx, hxe⟩ := Finset.mem_image.mp hmem
        exact ⟨x, hx, by rw [hxe]; simp⟩
    · exact mul_left_cancel h
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      refine ⟨τ⁻¹ * σ, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      ext z
      simp only [Finset.mem_image, Equiv.Perm.coe_mul, Function.comp_apply]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact (hτ (τ⁻¹ (σ x))).mp (by simpa using (hσ ▸ Finset.mem_image_of_mem σ hx))
      · intro hz
        have hmem : τ z ∈ Y₂ := (hτ z).mpr hz
        rw [← hσ] at hmem
        obtain ⟨x, hx, hxe⟩ := Finset.mem_image.mp hmem
        exact ⟨x, hx, by rw [hxe]; simp⟩
  set c0 := (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => X.image σ = X).card
  have hsum_all : n.factorial = n.choose b * c0 := by
    have hcard : (Finset.univ : Finset (Equiv.Perm (Fin n))).card =
        ∑ Y ∈ Finset.univ.powersetCard b,
          (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => X.image σ = Y).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext σ
        simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_powersetCard,
          Finset.subset_univ, true_and, Finset.mem_filter, true_iff]
        exact ⟨X.image σ, Finset.card_image_of_injective X σ.injective, rfl⟩
      · intro Y₁ _ Y₂ _ hne
        exact Finset.disjoint_left.mpr fun σ h1 h2 => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          exact hne (h1.symm.trans h2)
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at hcard
    rw [hcard]
    calc ∑ Y ∈ Finset.univ.powersetCard b,
          (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => X.image σ = Y).card
        = ∑ _ ∈ Finset.univ.powersetCard b, c0 :=
          Finset.sum_congr rfl fun Y hY => hfiber_eq Y X (Finset.mem_powersetCard.mp hY).2 rfl
      _ = n.choose b * c0 := by
          rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul]
  have hsum_T : (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => ∀ x ∈ X, σ x ∈ T).card =
      T.card.choose b * c0 := by
    have hcard : (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => ∀ x ∈ X, σ x ∈ T).card =
        ∑ Y ∈ T.powersetCard b,
          (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => X.image σ = Y).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext σ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_powersetCard]
        constructor
        · intro h
          refine ⟨X.image σ, ⟨?_, Finset.card_image_of_injective X σ.injective⟩, rfl⟩
          intro z hz; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz; exact h x hx
        · rintro ⟨Y, ⟨hYT, _⟩, hEq⟩ x hx
          exact hYT (hEq ▸ Finset.mem_image_of_mem σ hx)
      · intro Y₁ _ Y₂ _ hne
        exact Finset.disjoint_left.mpr fun σ h1 h2 => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          exact hne (h1.symm.trans h2)
    rw [hcard]
    calc ∑ Y ∈ T.powersetCard b,
          (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => X.image σ = Y).card
        = ∑ _ ∈ T.powersetCard b, c0 :=
          Finset.sum_congr rfl fun Y hY => hfiber_eq Y X (Finset.mem_powersetCard.mp hY).2 rfl
      _ = T.card.choose b * c0 := by
          rw [Finset.sum_const, Finset.card_powersetCard, smul_eq_mul]
  rw [hsum_T, hsum_all]; ring

/-- Probability that a uniform random permutation `σ : Equiv.Perm (Fin n)` maps `X` into `Yᶜ`
(equivalently has no edge between `X` and `Y`) is at most `(1 - |Y| / n) ^ |X|`. -/
theorem perm_disjoint_prob_le_pow {n : ℕ} (hn : 0 < n) (X Y : Finset (Fin n)) :
    ((Finset.univ.filter fun σ : Equiv.Perm (Fin n) => ∀ x ∈ X, σ x ∉ Y).card : ℝ) /
        (n.factorial : ℝ) ≤
      (1 - (Y.card : ℝ) / (n : ℝ)) ^ X.card := by
  classical
  have hfact_pos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hYle : Y.card ≤ n := by simpa using Finset.card_le_univ Y
  have h1sub : 1 - (Y.card : ℝ) / (n : ℝ) = ((Yᶜ.card : ℕ) : ℝ) / (n : ℝ) := by
    rw [Finset.card_compl, Fintype.card_fin, Nat.cast_sub hYle]
    field_simp
  rw [h1sub]
  have hfilter : (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => ∀ x ∈ X, σ x ∉ Y) =
      (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => ∀ x ∈ X, σ x ∈ Yᶜ) := by
    ext σ; simp
  rw [hfilter]
  by_cases hle : X.card ≤ Yᶜ.card
  · have hch_pos : (0 : ℝ) < (n.choose X.card : ℝ) :=
      by exact_mod_cast Nat.choose_pos (by simpa using Finset.card_le_univ X)
    have hmul : ((Finset.univ.filter fun σ : Equiv.Perm (Fin n) =>
          ∀ x ∈ X, σ x ∈ Yᶜ).card : ℝ) * (n.choose X.card : ℝ) =
        (Yᶜ.card.choose X.card : ℝ) * (n.factorial : ℝ) := by
      exact_mod_cast card_perm_mapsTo_mul_choose X Yᶜ
    have hdiv : ((Finset.univ.filter fun σ : Equiv.Perm (Fin n) =>
          ∀ x ∈ X, σ x ∈ Yᶜ).card : ℝ) / (n.factorial : ℝ) =
        (Yᶜ.card.choose X.card : ℝ) / (n.choose X.card : ℝ) := by
      rw [div_eq_div_iff hfact_pos.ne' hch_pos.ne']; exact hmul
    rw [hdiv]
    exact choose_div_choose_le_pow (by simpa using Finset.card_le_univ Yᶜ) hle
  · have hzero : (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => ∀ x ∈ X, σ x ∈ Yᶜ).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro σ _ hmaps
      have hsub : X.image σ ⊆ Yᶜ := fun z hz => by
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz; exact hmaps x hx
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective X σ.injective] at hcard
      exact hle hcard
    rw [hzero, Nat.cast_zero, zero_div]
    positivity

/-- Marginal distribution of a contiguous `L`-bit slice `(List.ofFn w).drop off |>.take L` of a
uniform `W`-bit string (`off + L ≤ W`) is exact uniform on `Fin L → Bool`. -/
theorem sum_bits_slice_div_two_pow {W off L : ℕ} (h : off + L ≤ W)
    (F : List Bool → ℝ) :
    (∑ w : Fin W → Bool, F (((List.ofFn w).drop off).take L)) / (2 : ℝ) ^ W =
      (∑ u : Fin L → Bool, F (List.ofFn u)) / (2 : ℝ) ^ L := by
  let e : Fin W ≃ Fin L ⊕ Fin (W - L) :=
    { toFun := fun i =>
        if h1 : off ≤ i.val ∧ i.val < off + L then Sum.inl ⟨i.val - off, by omega⟩
        else if h2 : i.val < off then Sum.inr ⟨i.val, by omega⟩
        else Sum.inr ⟨i.val - L, by omega⟩
      invFun := fun
        | Sum.inl j => ⟨off + j.val, by omega⟩
        | Sum.inr k => if hk : k.val < off then ⟨k.val, by omega⟩ else ⟨k.val + L, by omega⟩
      left_inv := fun i => by
        apply Fin.ext
        by_cases h1 : off ≤ i.val ∧ i.val < off + L
        · simp [h1]
        · by_cases h2 : i.val < off
          · simp [h1, h2]
          · have hge : ¬ (i.val - L < off) := by omega
            simp [h1, h2, hge]; omega
      right_inv := fun
        | Sum.inl j => by
          have h1 : off ≤ off + j.val ∧ off + j.val < off + L := ⟨by omega, by omega⟩
          simp [h1]
        | Sum.inr k => by
          by_cases hk : k.val < off
          · have h1 : ¬ (off ≤ k.val ∧ k.val < off + L) := by omega
            simp [hk, h1]
          · have h2 : ¬ (k.val + L < off) := by omega
            simp [hk, h2] }
  let eFn : (Fin W → Bool) ≃ (Fin L → Bool) × (Fin (W - L) → Bool) :=
    (Equiv.arrowCongr e (Equiv.refl Bool)).trans (Equiv.sumArrowEquivProdArrow _ _ _)
  have hslice : ∀ w : Fin W → Bool,
      ((List.ofFn w).drop off).take L = List.ofFn (eFn w).1 := by
    intro w
    refine List.ext_getElem (by simp; omega) fun j hj1 hj2 => ?_
    have hj : j < L := by simpa using hj2
    simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn, eFn, Equiv.trans_apply,
      Equiv.sumArrowEquivProdArrow_apply_fst, Equiv.arrowCongr_apply, Equiv.refl_apply,
      Function.comp_apply]
    change w ⟨off + j, by omega⟩ = w (e.symm (Sum.inl ⟨j, hj⟩))
    rfl
  have hsum : (∑ w : Fin W → Bool, F (((List.ofFn w).drop off).take L)) =
      ∑ p : (Fin L → Bool) × (Fin (W - L) → Bool), F (List.ofFn p.1) := by
    refine Fintype.sum_equiv eFn _ _ fun w => ?_
    rw [hslice w]
  rw [hsum, Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul]
  rw [← Finset.mul_sum]
  have hpow : (2 : ℝ) ^ W = (2 : ℝ) ^ (W - L) * (2 : ℝ) ^ L := by
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
  rw [Nat.cast_pow, Nat.cast_ofNat, hpow, mul_div_mul_left _ _ (by positivity)]

/-! ### 5-matching bipartite expansion bound -/

/-- One-sided `3 / 2` bipartite expansion for `5` matchings on `Fin n`: for every nonempty
`X, Y ⊆ Fin n` with `|X| ≤ |Y|` and no matching edge from `X` to `Y`, we have
`3 * |X| ≤ 2 * (n - |Y|)`. -/
@[expose] def OneSidedGood (n : ℕ) (π : Fin 5 → Equiv.Perm (Fin n)) : Prop :=
  ∀ X Y : Finset (Fin n), 1 ≤ X.card → X.card ≤ Y.card →
    (∀ r : Fin 5, ∀ x ∈ X, π r x ∉ Y) →
    3 * X.card ≤ 2 * (n - Y.card)

instance instDecidableOneSidedGood (n : ℕ) (π : Fin 5 → Equiv.Perm (Fin n)) :
    Decidable (OneSidedGood n π) := by
  unfold OneSidedGood
  infer_instance

/-- Two-sided `3 / 2` bipartite expansion for `5` matchings on `Fin n`. -/
@[expose] def GoodMatchings (n : ℕ) (π : Fin 5 → Equiv.Perm (Fin n)) : Prop :=
  OneSidedGood n π ∧ OneSidedGood n (fun r => (π r)⁻¹)

instance instDecidableGoodMatchings (n : ℕ) (π : Fin 5 → Equiv.Perm (Fin n)) :
    Decidable (GoodMatchings n π) := by
  unfold GoodMatchings
  infer_instance

private theorem binEnt_two_thirds_sub_two_fifths :
    3 * binEnt (2 / 3 : ℝ) - 3 * binEnt (2 / 5 : ℝ) < -1 / 10 := by
  rw [binEnt_of_mem_Ioo (by norm_num) (by norm_num),
    binEnt_of_mem_Ioo (by norm_num) (by norm_num)]
  have h1 : (1 - (2 / 3 : ℝ)) = 1 / 3 := by norm_num
  have h2 : (1 - (2 / 5 : ℝ)) = 3 / 5 := by norm_num
  rw [h1, h2]
  have hlog_eq :
      3 * (-(2 / 3 : ℝ) * Real.log (2 / 3) - (1 / 3 : ℝ) * Real.log (1 / 3)) -
      3 * (-(2 / 5 : ℝ) * Real.log (2 / 5) - (3 / 5 : ℝ) * Real.log (3 / 5)) =
      (1 / 5 : ℝ) * Real.log ((3 : ℝ) ^ 24 / ((2 : ℝ) ^ 4 * (5 : ℝ) ^ 15)) := by
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
      Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
      Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow, Real.log_one]
    push_cast
    ring
  rw [hlog_eq]
  have hratio : ((3 : ℝ) ^ 24 / ((2 : ℝ) ^ 4 * (5 : ℝ) ^ 15)) ^ 2 * Real.exp 1 < 1 := by
    have he := Real.exp_one_lt_d9
    have hnum : ((3 : ℝ) ^ 24 / ((2 : ℝ) ^ 4 * (5 : ℝ) ^ 15)) ^ 2 * 2.7182818286 < 1 := by norm_num
    nlinarith [sq_nonneg ((3 : ℝ) ^ 24 / ((2 : ℝ) ^ 4 * (5 : ℝ) ^ 15))]
  have hlog_lt : Real.log ((3 : ℝ) ^ 24 / ((2 : ℝ) ^ 4 * (5 : ℝ) ^ 15)) < -1 / 2 := by
    have hpos : (0 : ℝ) < ((3 : ℝ) ^ 24 / ((2 : ℝ) ^ 4 * (5 : ℝ) ^ 15)) ^ 2 * Real.exp 1 := by
      positivity
    have h := Real.log_lt_log hpos hratio
    rw [Real.log_mul (by positivity) (Real.exp_pos 1).ne', Real.log_pow, Real.log_exp,
      Real.log_one] at h
    push_cast at h
    linarith
  linarith

theorem hasDerivAt_binEnt {p : ℝ} (h0 : 0 < p) (h1 : p < 1) :
    HasDerivAt binEnt (Real.log ((1 - p) / p)) p := by
  have hev : binEnt =ᶠ[nhds p] fun x => Real.negMulLog x + Real.negMulLog (1 - x) := by
    filter_upwards [Ioo_mem_nhds h0 h1] with x hx
    rw [binEnt_of_mem_Ioo hx.1 hx.2, Real.negMulLog_def]
    dsimp only; ring
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  have hd1 := Real.hasDerivAt_negMulLog h0.ne'
  have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) p := by
    have h : HasDerivAt (fun x : ℝ => (1 : ℝ) - x) (0 - 1) p :=
      (hasDerivAt_const p (1 : ℝ)).sub (hasDerivAt_id p)
    rwa [zero_sub] at h
  have hd2 : HasDerivAt (fun x : ℝ => Real.negMulLog (1 - x))
      ((-Real.log (1 - p) - 1) * (-1)) p :=
    (Real.hasDerivAt_negMulLog (sub_pos.mpr h1).ne').comp p hsub
  have h : HasDerivAt (fun x : ℝ => Real.negMulLog x + Real.negMulLog (1 - x))
      ((-Real.log p - 1) + (-Real.log (1 - p) - 1) * (-1)) p := hd1.add hd2
  have hval : (-Real.log p - 1) + (-Real.log (1 - p) - 1) * (-1) = Real.log ((1 - p) / p) := by
    rw [Real.log_div (sub_pos.mpr h1).ne' h0.ne']; ring
  rwa [hval] at h

private theorem binEnt_mono_Icc_left {x y : ℝ} (hx0 : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1 / 2) :
    binEnt x ≤ binEnt y := by
  rcases eq_or_lt_of_le hx0 with rfl | hxpos
  · rw [binEnt_zero]; exact binEnt_nonneg y
  have hcont : ContinuousOn binEnt (Set.Icc x y) := by
    intro t ht
    have h0 : 0 < t := lt_of_lt_of_le hxpos ht.1
    have h1 : t < 1 := lt_of_le_of_lt (ht.2.trans hy) (by norm_num)
    exact (hasDerivAt_binEnt h0 h1).continuousAt.continuousWithinAt
  refine monotoneOn_of_deriv_nonneg (convex_Icc x y) hcont ?_ ?_ (Set.left_mem_Icc.mpr hxy)
    (Set.right_mem_Icc.mpr hxy) hxy
  · intro t ht
    rw [interior_Icc] at ht
    have h0 : 0 < t := lt_trans hxpos ht.1
    have h1 : t < 1 := lt_trans (lt_of_lt_of_le ht.2 hy) (by norm_num)
    exact (hasDerivAt_binEnt h0 h1).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    have h0 : 0 < t := lt_trans hxpos ht.1
    have h1 : t < 1 := lt_trans (lt_of_lt_of_le ht.2 hy) (by norm_num)
    rw [(hasDerivAt_binEnt h0 h1).deriv]
    exact Real.log_nonneg ((one_le_div h0).mpr (by linarith [ht.2]))

private theorem binEnt_anti_Icc_right {x y : ℝ} (hx : 1 / 2 ≤ x) (hxy : x ≤ y) (hy1 : y ≤ 1) :
    binEnt y ≤ binEnt x := by
  rw [← binEnt_symm x, ← binEnt_symm y]
  exact binEnt_mono_Icc_left (by linarith) (by linarith) (by linarith)

private theorem entropy_case2a {x y : ℝ} (hxlo : 1 / 1000 < x) (hxhi : x ≤ 2 / 5)
    (hylo : x ≤ y) (hyhi : y ≤ 3 / 2 * x) :
    binEnt y + 5 * y * binEnt (x / y) - 4 * binEnt x ≤ -1 / 4000 := by
  -- Step 1: monotonicity in `y` on `[x, 3/2 * x]`.
  have hx0 : 0 < x := by linarith
  have hy_bound : binEnt y + 5 * y * binEnt (x / y) - 4 * binEnt x ≤
      binEnt (3 / 2 * x) + 5 * (3 / 2 * x) * binEnt (2 / 3) - 4 * binEnt x := by
    let g (t : ℝ) : ℝ := binEnt t + 5 * t * binEnt (x / t)
    suffices hg : g y ≤ g (3 / 2 * x) by
      dsimp only [g] at hg
      have hdiv : x / (3 / 2 * x) = 2 / 3 := by field_simp
      rw [hdiv] at hg; linarith
    have hg_cont : ContinuousOn g (Set.Icc x (3 / 2 * x)) := fun t ht => by
      have ht0 : 0 < t := lt_of_lt_of_le hx0 ht.1
      have h1 : ContinuousAt binEnt t := continuous_binEnt.continuousAt
      have h2 : ContinuousAt (fun u : ℝ => 5 * u * binEnt (x / u)) t :=
        (continuousAt_const.mul continuousAt_id).mul
          (continuous_binEnt.continuousAt.comp (continuousAt_const.div continuousAt_id ht0.ne'))
      exact (h1.add h2).continuousWithinAt
    have hg_deriv : ∀ t ∈ interior (Set.Icc x (3 / 2 * x)),
        HasDerivAt g (Real.log ((1 - t) / t) + 5 * Real.log (t / (t - x))) t := by
      intro t ht
      rw [interior_Icc] at ht
      have ht0 : 0 < t := lt_trans hx0 ht.1
      have ht1 : t < 1 := lt_trans ht.2 (by linarith)
      have htx : 0 < t - x := sub_pos.mpr ht.1
      have hd1 := hasDerivAt_binEnt ht0 ht1
      have hd2 : HasDerivAt (fun u : ℝ => u * binEnt (x / u)) (Real.log (t / (t - x))) t := by
        have hev : (fun u : ℝ => u * binEnt (x / u)) =ᶠ[nhds t]
            fun u => -x * Real.log x + Real.negMulLog (u - x) - Real.negMulLog u := by
          filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
          have hu0 : 0 < u := lt_trans hx0 hu.1
          have hux : 0 < u - x := sub_pos.mpr hu.1
          have hq0 : 0 < x / u := div_pos hx0 hu0
          have hq1 : x / u < 1 := (div_lt_one hu0).mpr hu.1
          rw [binEnt_of_mem_Ioo hq0 hq1, Real.log_div hx0.ne' hu0.ne',
            show 1 - x / u = (u - x) / u from by field_simp, Real.log_div hux.ne' hu0.ne',
            Real.negMulLog_def]
          dsimp only; field_simp; ring
        refine HasDerivAt.congr_of_eventuallyEq ?_ hev
        have ha : HasDerivAt (fun _ : ℝ => -x * Real.log x) 0 t := hasDerivAt_const t _
        have hs : HasDerivAt (fun u : ℝ => u - x) 1 t := by
          have h : HasDerivAt (fun u : ℝ => u - x) (1 - 0) t :=
            (hasDerivAt_id t).sub (hasDerivAt_const t x)
          rwa [sub_zero] at h
        have hb : HasDerivAt (fun u : ℝ => Real.negMulLog (u - x)) (-Real.log (t - x) - 1) t := by
          have h := (Real.hasDerivAt_negMulLog htx.ne').comp t hs
          rw [mul_one] at h
          exact h
        have hc : HasDerivAt Real.negMulLog (-Real.log t - 1) t :=
          Real.hasDerivAt_negMulLog ht0.ne'
        have hall : HasDerivAt (fun u : ℝ => -x * Real.log x + Real.negMulLog (u - x) -
            Real.negMulLog u) (0 + (-Real.log (t - x) - 1) - (-Real.log t - 1)) t :=
          (ha.add hb).sub hc
        have hval : 0 + (-Real.log (t - x) - 1) - (-Real.log t - 1) = Real.log (t / (t - x)) := by
          rw [Real.log_div ht0.ne' htx.ne']; ring
        rwa [hval] at hall
      have hg_eq : g = fun u => binEnt u + 5 * (u * binEnt (x / u)) := by
        funext u; dsimp only [g]; ring
      rw [hg_eq]
      exact hd1.add (hd2.const_mul 5)
    refine monotoneOn_of_deriv_nonneg (convex_Icc x (3 / 2 * x)) hg_cont
      (fun t ht => (hg_deriv t ht).differentiableAt.differentiableWithinAt) (fun t ht => ?_)
      ⟨hylo, hyhi⟩ ⟨by linarith, le_rfl⟩ hyhi
    rw [(hg_deriv t ht).deriv]
    rw [interior_Icc] at ht
    have ht0 : 0 < t := lt_trans hx0 ht.1
    have ht1 : t < 1 := lt_trans ht.2 (by linarith)
    have htx : 0 < t - x := sub_pos.mpr ht.1
    have hcomb : Real.log ((1 - t) / t) + 5 * Real.log (t / (t - x)) =
        Real.log (((1 - t) / t) * (t / (t - x)) ^ 5) := by
      rw [Real.log_mul (div_pos (sub_pos.mpr ht1) ht0).ne' (pow_pos (div_pos ht0 htx) 5).ne',
        Real.log_pow]
      push_cast; rfl
    rw [hcomb]
    refine Real.log_nonneg ?_
    have h1 : (2 / 3 : ℝ) ≤ (1 - t) / t := by
      rw [le_div_iff₀ ht0]; linarith [ht.2]
    have h2 : (3 : ℝ) ≤ t / (t - x) := by
      rw [le_div_iff₀ htx]; linarith [ht.2]
    have h3 : (3 : ℝ) ^ 5 ≤ (t / (t - x)) ^ 5 := by gcongr
    nlinarith
  -- Step 2: convexity of `h(t) = binEnt (3/2 * t) + (15/2) * t * binEnt (2/3) - 4 * binEnt t`
  -- on `[0, 2/5]` gives `h(x) ≤ (x / (2/5)) * h(2/5) ≤ -x / 4 ≤ -1 / 4000`.
  let h (t : ℝ) : ℝ := binEnt (3 / 2 * t) + 5 * (3 / 2 * t) * binEnt (2 / 3) - 4 * binEnt t
  have hh_conv : ConvexOn ℝ (Set.Icc (0 : ℝ) (2 / 5)) h := by
    have hh_cont : ContinuousOn h (Set.Icc (0 : ℝ) (2 / 5)) :=
      (((continuous_binEnt.comp (continuous_const.mul continuous_id)).add
        ((continuous_const.mul (continuous_const.mul continuous_id)).mul continuous_const)).sub
        (continuous_const.mul continuous_binEnt)).continuousOn
    have hd1 : ∀ t ∈ interior (Set.Icc (0 : ℝ) (2 / 5)),
        HasDerivAt h ((3 / 2) * Real.log ((1 - 3 / 2 * t) / (3 / 2 * t)) +
          (15 / 2) * binEnt (2 / 3) - 4 * Real.log ((1 - t) / t)) t := by
      intro t ht
      rw [interior_Icc] at ht
      have ha : HasDerivAt (fun u : ℝ => binEnt (3 / 2 * u))
          ((3 / 2) * Real.log ((1 - 3 / 2 * t) / (3 / 2 * t))) t := by
        have hlin : HasDerivAt (fun u : ℝ => (3 / 2 : ℝ) * u) (3 / 2) t := by
          have h : HasDerivAt (fun u : ℝ => (3 / 2 : ℝ) * u) ((3 / 2 : ℝ) * 1) t :=
            (hasDerivAt_id t).const_mul (3 / 2 : ℝ)
          rwa [mul_one] at h
        have hcomp : HasDerivAt (fun u : ℝ => binEnt (3 / 2 * u))
            (Real.log ((1 - 3 / 2 * t) / (3 / 2 * t)) * (3 / 2)) t :=
          (hasDerivAt_binEnt (by linarith [ht.1]) (by linarith [ht.2])).comp t hlin
        rwa [mul_comm] at hcomp
      have hb : HasDerivAt (fun u : ℝ => 5 * (3 / 2 * u) * binEnt (2 / 3))
          ((15 / 2) * binEnt (2 / 3)) t := by
        have : (fun u : ℝ => 5 * (3 / 2 * u) * binEnt (2 / 3)) =
            fun u => ((15 / 2) * binEnt (2 / 3)) * u := by funext u; ring
        rw [this]
        have h : HasDerivAt (fun u : ℝ => ((15 / 2) * binEnt (2 / 3)) * u)
            (((15 / 2) * binEnt (2 / 3)) * 1) t :=
          (hasDerivAt_id t).const_mul ((15 / 2) * binEnt (2 / 3))
        rwa [mul_one] at h
      have hc : HasDerivAt (fun u : ℝ => 4 * binEnt u) (4 * Real.log ((1 - t) / t)) t :=
        (hasDerivAt_binEnt ht.1 (by linarith [ht.2])).const_mul 4
      exact (ha.add hb).sub hc
    have hd2 : ∀ t ∈ interior (Set.Icc (0 : ℝ) (2 / 5)),
        HasDerivAt (deriv h) (4 / (t * (1 - t)) - 3 / (2 * t * (1 - 3 / 2 * t))) t := by
      intro t ht
      rw [interior_Icc] at ht
      have hev : deriv h =ᶠ[nhds t] fun u => (3 / 2) * Real.log ((1 - 3 / 2 * u) / (3 / 2 * u)) +
          (15 / 2) * binEnt (2 / 3) - 4 * Real.log ((1 - u) / u) := by
        filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
        exact (hd1 u (by rw [interior_Icc]; exact hu)).deriv
      refine HasDerivAt.congr_of_eventuallyEq ?_ hev
      have hdlog : ∀ c : ℝ, 0 < c → c * t < 1 →
          HasDerivAt (fun u : ℝ => Real.log ((1 - c * u) / (c * u)))
            (-1 / (t * (1 - c * t))) t := by
        intro c hc hct
        have h1 : HasDerivAt (fun u : ℝ => Real.log (1 - c * u)) (-c / (1 - c * t)) t := by
          have hs : HasDerivAt (fun u : ℝ => 1 - c * u) (-c) t := by
            have h : HasDerivAt (fun u : ℝ => (1 : ℝ) - c * u) (0 - c * 1) t :=
              (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).const_mul c)
            rwa [mul_one, zero_sub] at h
          have hl := (Real.hasDerivAt_log (sub_pos.mpr hct).ne').comp t hs
          rw [show (1 - c * t)⁻¹ * (-c) = -c / (1 - c * t) by ring] at hl
          exact hl
        have h2 : HasDerivAt (fun u : ℝ => Real.log (c * u)) (1 / t) t := by
          have hs : HasDerivAt (fun u : ℝ => c * u) c t := by
            have h : HasDerivAt (fun u : ℝ => c * u) (c * 1) t := (hasDerivAt_id t).const_mul c
            rwa [mul_one] at h
          have hl : HasDerivAt (fun u : ℝ => Real.log (c * u)) ((c * t)⁻¹ * c) t :=
            (Real.hasDerivAt_log (mul_pos hc ht.1).ne').comp t hs
          have hval : (c * t)⁻¹ * c = 1 / t := by
            have htne : t ≠ 0 := ht.1.ne'
            have hcne : c ≠ 0 := hc.ne'
            field_simp
          rwa [hval] at hl
        have hev'' : (fun u : ℝ => Real.log ((1 - c * u) / (c * u))) =ᶠ[nhds t]
            fun u => Real.log (1 - c * u) - Real.log (c * u) := by
          have hopen : IsOpen {u : ℝ | 0 < c * u ∧ c * u < 1} :=
            (isOpen_lt continuous_const (continuous_const.mul continuous_id)).inter
              (isOpen_lt (continuous_const.mul continuous_id) continuous_const)
          filter_upwards [hopen.mem_nhds ⟨mul_pos hc ht.1, hct⟩] with u hu
          exact Real.log_div (sub_pos.mpr hu.2).ne' hu.1.ne'
        refine HasDerivAt.congr_of_eventuallyEq ?_ hev''
        have hdiff : HasDerivAt (fun u : ℝ => Real.log (1 - c * u) - Real.log (c * u))
            (-c / (1 - c * t) - 1 / t) t := h1.sub h2
        have hval : -c / (1 - c * t) - 1 / t = -1 / (t * (1 - c * t)) := by
          have hpos1 : 1 - c * t ≠ 0 := (sub_pos.mpr hct).ne'
          have htne : t ≠ 0 := ht.1.ne'
          field_simp; ring
        rwa [hval] at hdiff
      have ha := (hdlog (3 / 2) (by norm_num) (by linarith [ht.2])).const_mul (3 / 2 : ℝ)
      have hb := hasDerivAt_const t ((15 / 2) * binEnt (2 / 3))
      have hc : HasDerivAt (fun u : ℝ => 4 * Real.log ((1 - u) / u))
          (4 * (-1 / (t * (1 - 1 * t)))) t := by
        have h1 := (hdlog 1 (by norm_num) (by linarith [ht.2])).const_mul (4 : ℝ)
        have hfn : (fun u : ℝ => 4 * Real.log ((1 - 1 * u) / (1 * u))) =
            fun u => 4 * Real.log ((1 - u) / u) := by funext u; simp [one_mul]
        rwa [hfn] at h1
      have hcomb := (ha.add hb).sub hc
      have hval : (3 / 2 : ℝ) * (-1 / (t * (1 - 3 / 2 * t))) + 0 -
          4 * (-1 / (t * (1 - 1 * t))) = 4 / (t * (1 - t)) - 3 / (2 * t * (1 - 3 / 2 * t)) := by
        have h1 : t ≠ 0 := ht.1.ne'
        have h2 : 1 - t ≠ 0 := by linarith [ht.2]
        have h3 : 1 - 3 / 2 * t ≠ 0 := by linarith [ht.2]
        field_simp; ring
      rwa [hval] at hcomb
    refine convexOn_of_deriv2_nonneg (convex_Icc (0 : ℝ) (2 / 5)) hh_cont
      (fun t ht => (hd1 t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => (hd2 t ht).differentiableAt.differentiableWithinAt) fun t ht => ?_
    rw [Function.iterate_succ_apply', Function.iterate_one, (hd2 t ht).deriv]
    rw [interior_Icc] at ht
    have ht0 : 0 < t := ht.1
    have h1t : 0 < 1 - t := by linarith [ht.2]
    have h3t : 0 < 1 - 3 / 2 * t := by linarith [ht.2]
    rw [sub_nonneg, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [ht.1, ht.2]
  have hh0 : h 0 = 0 := by simp [h, binEnt_zero]
  have hh4 : h (2 / 5) < -1 / 10 := by
    dsimp only [h]
    have h1 : (3 / 2 : ℝ) * (2 / 5) = 1 - 2 / 5 := by norm_num
    rw [h1, binEnt_symm]
    linarith [binEnt_two_thirds_sub_two_fifths]
  have hcomb : h x ≤ (5 / 2 * x) * h (2 / 5) := by
    have ha : (0 : ℝ) ≤ 1 - 5 / 2 * x := by linarith
    have hb : (0 : ℝ) ≤ 5 / 2 * x := by linarith
    have hab : (1 - 5 / 2 * x) + 5 / 2 * x = 1 := by ring
    have hx_eq : (1 - 5 / 2 * x) • (0 : ℝ) + (5 / 2 * x) • (2 / 5 : ℝ) = x := by
      simp only [smul_eq_mul]; ring
    have hc := hh_conv.2 ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ ha hb hab
    rw [hx_eq, smul_eq_mul, smul_eq_mul, hh0, mul_zero, zero_add] at hc
    exact hc
  have hhx_le : h x ≤ -1 / 4000 := by nlinarith [hcomb, hh4, hxlo]
  exact hy_bound.trans hhx_le

private theorem entropy_case2b {x : ℝ} (hxlo : 2 / 5 < x) (hxhi : x ≤ 1 / 2) :
    binEnt (1 - x) + 5 * (1 - x) * binEnt (x / (1 - x)) - 4 * binEnt x ≤ -1 / 10 := by
  rw [binEnt_symm]
  have h1x : 0 < 1 - x := by linarith
  have hqlo : 2 / 3 ≤ x / (1 - x) := by rw [le_div_iff₀ h1x]; linarith
  have hqhi : x / (1 - x) ≤ 1 := (div_le_one h1x).mpr (by linarith)
  have hHq : binEnt (x / (1 - x)) ≤ binEnt (2 / 3) :=
    binEnt_anti_Icc_right (by norm_num) hqlo hqhi
  have hHx : binEnt (2 / 5) ≤ binEnt x :=
    binEnt_mono_Icc_left (by norm_num) hxlo.le hxhi
  have h5 : 5 * (1 - x) ≤ 3 := by linarith
  have hmul : 5 * (1 - x) * binEnt (x / (1 - x)) ≤ 3 * binEnt (2 / 3) := by
    calc 5 * (1 - x) * binEnt (x / (1 - x))
        ≤ 5 * (1 - x) * binEnt (2 / 3) :=
          mul_le_mul_of_nonneg_left hHq (by linarith)
      _ ≤ 3 * binEnt (2 / 3) := mul_le_mul_of_nonneg_right h5 (binEnt_nonneg _)
  linarith [binEnt_two_thirds_sub_two_fifths]

private def expSOf (n b : ℕ) : ℕ :=
  min (n - b) ((3 * b - 1) / 2)

private noncomputable def expTerm (n b : ℕ) : ℝ :=
  (n.choose b : ℝ) * (n.choose (expSOf n b) : ℝ) *
    (((expSOf n b).choose b : ℝ) / (n.choose b : ℝ)) ^ 5

private theorem le_of_sq_le_sq_nonneg {a b : ℝ} (h : a ^ 2 ≤ b ^ 2) (hb : 0 ≤ b) : a ≤ b := by
  by_contra hlt; push Not at hlt; nlinarith

private theorem oneSidedGood_union_bound {n : ℕ} (hn : 1000 ≤ n) :
    ((Finset.univ.filter fun π : Fin 5 → Equiv.Perm (Fin n) =>
        ¬ OneSidedGood n π).card : ℝ) / ((n.factorial : ℝ) ^ 5) ≤
      ∑ b ∈ Finset.Icc 1 (n / 2), expTerm n b := by
  classical
  have hcov : (Finset.univ.filter fun π : Fin 5 → Equiv.Perm (Fin n) =>
        ¬ OneSidedGood n π) ⊆
      (Finset.Icc 1 (n / 2)).biUnion fun b =>
        (Finset.univ.powersetCard b).biUnion fun X =>
          (Finset.univ.powersetCard (expSOf n b)).biUnion fun T =>
            Finset.univ.filter fun π : Fin 5 → Equiv.Perm (Fin n) =>
              ∀ r : Fin 5, ∀ x ∈ X, π r x ∈ T := by
    intro π hπ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, OneSidedGood, not_forall,
      not_le] at hπ
    obtain ⟨X, Y, hX1, hXY, hno, hbad⟩ := hπ
    have hYle : Y.card ≤ n := by simpa using Finset.card_le_univ Y
    have hsub_case : ∃ b ∈ Finset.Icc 1 (n / 2), ∃ X' : Finset (Fin n),
        X'.card = b ∧ Yᶜ.card ≤ expSOf n b ∧ ∀ r : Fin 5, ∀ x ∈ X', π r x ∈ Yᶜ := by
      by_cases hXh : X.card ≤ n / 2
      · refine ⟨X.card, Finset.mem_Icc.mpr ⟨hX1, hXh⟩, X, rfl, ?_,
          fun r x hx => Finset.mem_compl.mpr (hno r x hx)⟩
        rw [Finset.card_compl, Fintype.card_fin]
        dsimp only [expSOf]; omega
      · obtain ⟨X', hX'sub, hX'card⟩ :=
          Finset.exists_subset_card_eq (show n / 2 ≤ X.card by omega)
        refine ⟨n / 2, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, X', hX'card, ?_,
          fun r x hx => Finset.mem_compl.mpr (hno r x (hX'sub hx))⟩
        rw [Finset.card_compl, Fintype.card_fin]
        dsimp only [expSOf]; omega
    obtain ⟨b, hb, X', hX'c, hYc, hmaps⟩ := hsub_case
    have hsle : expSOf n b ≤ n := by dsimp only [expSOf]; omega
    obtain ⟨T, hYT, hTc⟩ := Finset.exists_superset_card_eq (s := Yᶜ) (n := expSOf n b) hYc
      (by simpa using hsle)
    simp only [Finset.mem_biUnion, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Finset.mem_filter, Finset.mem_univ]
    exact ⟨b, hb, X', hX'c, T, hTc, fun r x hx => hYT (hmaps r x hx)⟩
  have hle1 : (Finset.univ.filter fun π : Fin 5 → Equiv.Perm (Fin n) =>
        ¬ OneSidedGood n π).card ≤
      ∑ b ∈ Finset.Icc 1 (n / 2),
        ∑ X ∈ (Finset.univ : Finset (Fin n)).powersetCard b,
          ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard (expSOf n b),
            (Finset.univ.filter fun π : Fin 5 → Equiv.Perm (Fin n) =>
              ∀ r : Fin 5, ∀ x ∈ X, π r x ∈ T).card := by
    calc _ ≤ _ := Finset.card_le_card hcov
      _ ≤ _ := Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ =>
          Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le))
  have hcast : ((Finset.univ.filter fun π : Fin 5 → Equiv.Perm (Fin n) =>
        ¬ OneSidedGood n π).card : ℝ) / ((n.factorial : ℝ) ^ 5) ≤
      ∑ b ∈ Finset.Icc 1 (n / 2),
        ∑ X ∈ (Finset.univ : Finset (Fin n)).powersetCard b,
          ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard (expSOf n b),
            ((Finset.univ.filter fun π : Fin 5 → Equiv.Perm (Fin n) =>
              ∀ r : Fin 5, ∀ x ∈ X, π r x ∈ T).card : ℝ) / ((n.factorial : ℝ) ^ 5) := by
    simp only [← Finset.sum_div]
    gcongr; exact_mod_cast hle1
  refine hcast.trans (le_of_eq (Finset.sum_congr rfl fun b hb => ?_))
  have hble : b ≤ n := by have := (Finset.mem_Icc.mp hb).2; omega
  have hinner : ∀ X ∈ (Finset.univ : Finset (Fin n)).powersetCard b,
      ∀ T ∈ (Finset.univ : Finset (Fin n)).powersetCard (expSOf n b),
      ((Finset.univ.filter fun π : Fin 5 → Equiv.Perm (Fin n) =>
          ∀ r : Fin 5, ∀ x ∈ X, π r x ∈ T).card : ℝ) / ((n.factorial : ℝ) ^ 5) =
        (((expSOf n b).choose b : ℝ) / (n.choose b : ℝ)) ^ 5 := by
    intro X hX T hT
    have hXc : X.card = b := (Finset.mem_powersetCard.mp hX).2
    have hTc : T.card = expSOf n b := (Finset.mem_powersetCard.mp hT).2
    have hpi : (Finset.univ.filter fun π : Fin 5 → Equiv.Perm (Fin n) =>
          ∀ r : Fin 5, ∀ x ∈ X, π r x ∈ T) =
        Fintype.piFinset fun _ : Fin 5 =>
          Finset.univ.filter fun σ : Equiv.Perm (Fin n) => ∀ x ∈ X, σ x ∈ T := by
      ext π; simp [Fintype.mem_piFinset]
    rw [hpi, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Nat.cast_pow, ← div_pow]
    congr 1
    have hmul := card_perm_mapsTo_mul_choose X T
    rw [hXc, hTc] at hmul
    have hfact_pos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
    have hch_pos : (0 : ℝ) < (n.choose b : ℝ) := by exact_mod_cast Nat.choose_pos hble
    rw [div_eq_div_iff hfact_pos.ne' hch_pos.ne']
    exact_mod_cast hmul
  calc ∑ X ∈ (Finset.univ : Finset (Fin n)).powersetCard b,
        ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard (expSOf n b),
          ((Finset.univ.filter fun π : Fin 5 → Equiv.Perm (Fin n) =>
            ∀ r : Fin 5, ∀ x ∈ X, π r x ∈ T).card : ℝ) / ((n.factorial : ℝ) ^ 5)
      = ∑ X ∈ (Finset.univ : Finset (Fin n)).powersetCard b,
          ∑ _ ∈ (Finset.univ : Finset (Fin n)).powersetCard (expSOf n b),
            (((expSOf n b).choose b : ℝ) / (n.choose b : ℝ)) ^ 5 :=
        Finset.sum_congr rfl fun X hX =>
          Finset.sum_congr rfl fun T hT => hinner X hX T hT
    _ = expTerm n b := by
        simp [expTerm, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul, mul_assoc]

private theorem oneSidedGood_case1_le {n : ℕ} (hn1000 : 1000 ≤ n) :
    (∑ b ∈ (Finset.Icc 1 (n / 2)).filter (· ≤ n / 1000), expTerm n b) ≤ 1 / (n : ℝ) ^ 2 := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hterm_small : ∀ b ∈ (Finset.Icc 1 (n / 2)).filter (· ≤ n / 1000),
      expTerm n b ≤ if b = 1 then 1 / (n : ℝ) ^ 3
        else if b = 2 then 1024 / (n : ℝ) ^ 6
        else if b = 3 then 27 / (n : ℝ) ^ 3
        else 200 / (n : ℝ) ^ 4 := by
    intro b hb
    simp only [Finset.mem_filter, Finset.mem_Icc] at hb
    obtain ⟨⟨hb1, _⟩, hb1000⟩ := hb
    have hs_eq : expSOf n b = (3 * b - 1) / 2 := by dsimp only [expSOf]; omega
    have hbs : b ≤ expSOf n b := by rw [hs_eq]; omega
    have hsn : expSOf n b ≤ n := by rw [hs_eq]; omega
    have hs1 : 1 ≤ expSOf n b := by omega
    have hbase : expTerm n b ≤ (n.choose b : ℝ) * (n.choose (expSOf n b) : ℝ) *
        ((expSOf n b : ℝ) / (n : ℝ)) ^ (5 * b) := by
      dsimp only [expTerm]
      rw [mul_comm 5 b, pow_mul]
      gcongr
      exact choose_div_choose_le_pow hsn hbs
    by_cases h1 : b = 1
    · subst h1
      have hs' : expSOf n 1 = 1 := by rw [hs_eq]
      simp only [↓reduceIte]
      calc expTerm n 1 ≤ (n.choose 1 : ℝ) * (n.choose 1 : ℝ) * ((1 : ℝ) / n) ^ 5 := by
            simpa [hs'] using hbase
        _ = 1 / (n : ℝ) ^ 3 := by simp [Nat.choose_one_right]; field_simp
    · by_cases h2 : b = 2
      · subst h2
        have hs' : expSOf n 2 = 2 := by rw [hs_eq]
        simp only [h1, ↓reduceIte]
        have hc2 : (n.choose 2 : ℝ) ≤ (n : ℝ) ^ 2 := by
          have : n.choose 2 ≤ n.descFactorial 2 := by
            rw [Nat.descFactorial_eq_factorial_mul_choose]
            exact Nat.le_mul_of_pos_left _ (by decide)
          exact_mod_cast this.trans (Nat.descFactorial_le_pow n 2)
        calc expTerm n 2 ≤ (n.choose 2 : ℝ) * (n.choose 2 : ℝ) * ((2 : ℝ) / n) ^ 10 := by
              simpa [hs'] using hbase
          _ ≤ (n : ℝ) ^ 2 * (n : ℝ) ^ 2 * ((2 : ℝ) / n) ^ 10 := by gcongr
          _ = 1024 / (n : ℝ) ^ 6 := by field_simp; ring
      · have hstep_sq : (expTerm n b) ^ 2 ≤ ((4096 : ℝ) * ((b : ℝ) / n) ^ 5) ^ b := by
          have hc1 := choose_le_e_pow n b hb1
          have hc2 := choose_le_e_pow n (expSOf n b) hs1
          have hprod : expTerm n b ≤ (Real.exp 1 * (n : ℝ) / b) ^ b *
              (Real.exp 1 * (n : ℝ) / (expSOf n b : ℝ)) ^ (expSOf n b) *
              ((expSOf n b : ℝ) / n) ^ (5 * b) :=
            hbase.trans (mul_le_mul_of_nonneg_right (mul_le_mul hc1 hc2 (by positivity)
              (by positivity)) (by positivity))
          have hs_pos : (0 : ℝ) < expSOf n b := by exact_mod_cast hs1
          have hb_pos : (0 : ℝ) < b := by exact_mod_cast hb1
          have hsn_lt1 : (expSOf n b : ℝ) / n ≤ 1 := (div_le_one hnpos).mpr (by exact_mod_cast hsn)
          have h2s_le : 2 * expSOf n b ≤ 3 * b := by rw [hs_eq]; omega
          have hs_le_32 : (expSOf n b : ℝ) ≤ (3 / 2 : ℝ) * b := by
            have : (2 * expSOf n b : ℝ) ≤ 3 * b := by exact_mod_cast h2s_le
            linarith
          have hsim : (Real.exp 1 * (n : ℝ) / b) ^ b *
                (Real.exp 1 * (n : ℝ) / (expSOf n b : ℝ)) ^ (expSOf n b) *
                ((expSOf n b : ℝ) / n) ^ (5 * b) =
              Real.exp (b + expSOf n b) * ((expSOf n b : ℝ) / b) ^ b *
                ((expSOf n b : ℝ) / n) ^ (4 * b - expSOf n b) := by
            have h4b : expSOf n b ≤ 4 * b := by omega
            have hsplit5 : 5 * b = (4 * b - expSOf n b) + (b + expSOf n b) := by omega
            rw [hsplit5, pow_add, pow_add, Real.exp_add,
              show (b : ℝ) = (b : ℕ) * (1 : ℝ) by ring,
              show (expSOf n b : ℝ) = (expSOf n b : ℕ) * (1 : ℝ) by ring,
              Real.exp_nat_mul, Real.exp_nat_mul]
            simp only [mul_pow, div_pow]
            have h1' : (expSOf n b : ℝ) ^ b ≠ 0 := (pow_pos hs_pos _).ne'
            have h2' : (expSOf n b : ℝ) ^ expSOf n b ≠ 0 := (pow_pos hs_pos _).ne'
            have h3' : (n : ℝ) ^ b ≠ 0 := (pow_pos hnpos _).ne'
            have h4' : (n : ℝ) ^ expSOf n b ≠ 0 := (pow_pos hnpos _).ne'
            have h5' : (b : ℝ) ^ b ≠ 0 := (pow_pos hb_pos _).ne'
            field_simp
          have hsq : (expTerm n b) ^ 2 ≤
              (Real.exp (2 * b + 2 * expSOf n b)) * (((expSOf n b : ℝ) / b) ^ 2) ^ b *
                ((expSOf n b : ℝ) / n) ^ (8 * b - 2 * expSOf n b) := by
            have h1' : expTerm n b ≤ Real.exp (b + expSOf n b) * ((expSOf n b : ℝ) / b) ^ b *
                ((expSOf n b : ℝ) / n) ^ (4 * b - expSOf n b) := hsim ▸ hprod
            have hterm_nn : 0 ≤ expTerm n b := by dsimp only [expTerm]; positivity
            calc (expTerm n b) ^ 2
                ≤ (Real.exp (b + expSOf n b) * ((expSOf n b : ℝ) / b) ^ b *
                    ((expSOf n b : ℝ) / n) ^ (4 * b - expSOf n b)) ^ 2 := by gcongr
              _ = Real.exp (2 * b + 2 * expSOf n b) * (((expSOf n b : ℝ) / b) ^ 2) ^ b *
                    ((expSOf n b : ℝ) / n) ^ (8 * b - 2 * expSOf n b) := by
                  rw [mul_pow, mul_pow, ← Real.exp_nat_mul, ← pow_mul, ← pow_mul, ← pow_mul]
                  have h8 : (4 * b - expSOf n b) * 2 = 8 * b - 2 * expSOf n b := by omega
                  rw [h8, mul_comm b 2,
                    show ((2 : ℕ) : ℝ) * ((b : ℝ) + (expSOf n b : ℝ)) =
                      2 * (b : ℝ) + 2 * (expSOf n b : ℝ) by push_cast; ring]
          have h2e : Real.exp (2 * b + 2 * expSOf n b) ≤ (Real.exp 5) ^ b := by
            rw [← Real.exp_nat_mul]
            apply Real.exp_le_exp.mpr
            have : (2 * expSOf n b : ℝ) ≤ 3 * b := by exact_mod_cast h2s_le
            linarith
          have hsb2 : ((expSOf n b : ℝ) / b) ^ 2 ≤ (9 / 4 : ℝ) := by
            have : (expSOf n b : ℝ) / b ≤ 3 / 2 := (div_le_iff₀ hb_pos).mpr hs_le_32
            nlinarith [div_nonneg hs_pos.le hb_pos.le]
          have hpow5 : ((expSOf n b : ℝ) / n) ^ (8 * b - 2 * expSOf n b) ≤
              (((3 / 2 : ℝ) * b / n) ^ 5) ^ b := by
            have hge : 5 * b ≤ 8 * b - 2 * expSOf n b := by omega
            calc ((expSOf n b : ℝ) / n) ^ (8 * b - 2 * expSOf n b)
                ≤ ((expSOf n b : ℝ) / n) ^ (5 * b) :=
                  pow_le_pow_of_le_one (by positivity) hsn_lt1 hge
              _ = (((expSOf n b : ℝ) / n) ^ 5) ^ b := by rw [← pow_mul, mul_comm]
              _ ≤ (((3 / 2 : ℝ) * b / n) ^ 5) ^ b := by gcongr
          have hconst : Real.exp 5 * (9 / 4 : ℝ) * (3 / 2 : ℝ) ^ 5 ≤ 4096 := by
            have he : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
            have he5 : Real.exp 5 = (Real.exp 1) ^ 5 := by
              rw [← Real.exp_nat_mul]; norm_num
            rw [he5]
            have : (Real.exp 1) ^ 5 ≤ (2.72 : ℝ) ^ 5 := by gcongr
            norm_num at this ⊢; linarith
          calc (expTerm n b) ^ 2
              ≤ (Real.exp 5) ^ b * (9 / 4 : ℝ) ^ b * (((3 / 2 : ℝ) * b / n) ^ 5) ^ b :=
                hsq.trans (by gcongr)
            _ = (Real.exp 5 * (9 / 4 : ℝ) * (3 / 2 : ℝ) ^ 5 * ((b : ℝ) / n) ^ 5) ^ b := by
                rw [← mul_pow, ← mul_pow]; congr 1; ring
            _ ≤ (4096 * ((b : ℝ) / n) ^ 5) ^ b := by gcongr
        have hb_le_1000 : (b : ℝ) / n ≤ 1 / 1000 := by
          rw [div_le_iff₀ hnpos]
          have : (1000 * b : ℕ) ≤ n := by omega
          have : (1000 * b : ℝ) ≤ n := by exact_mod_cast this
          linarith
        by_cases h3 : b = 3
        · subst h3
          simp only [h1, h2, ↓reduceIte]
          have hsq' : (expTerm n 3) ^ 2 ≤ (27 / (n : ℝ) ^ 3) ^ 2 := by
            have hsub : (4096 : ℝ) * ((3 : ℝ) / n) ^ 5 ≤ (9 / (n : ℝ) ^ 2) := by
              have h3p : ((3 : ℝ) / n) ^ 3 ≤ (1 / 1000 : ℝ) ^ 3 :=
                pow_le_pow_left₀ (by positivity) hb_le_1000 3
              have hrew : (4096 : ℝ) * ((3 : ℝ) / n) ^ 5 =
                  (4096 * 9 * ((3 : ℝ) / n) ^ 3) / (n : ℝ) ^ 2 := by field_simp; ring
              rw [hrew]
              gcongr
              nlinarith
            calc (expTerm n 3) ^ 2 ≤ ((4096 : ℝ) * ((3 : ℝ) / n) ^ 5) ^ 3 := hstep_sq
              _ ≤ (9 / (n : ℝ) ^ 2) ^ 3 := by gcongr
              _ = (27 / (n : ℝ) ^ 3) ^ 2 := by field_simp; ring
          exact le_of_sq_le_sq_nonneg hsq' (by positivity)
        · simp only [h1, h2, h3, ↓reduceIte]
          have hb4 : 4 ≤ b := by omega
          by_cases hbsq : b * b ≤ n
          · have hbn2 : ((b : ℝ) / n) ^ 2 ≤ 1 / (n : ℝ) := by
              rw [div_pow, div_le_div_iff₀ (pow_pos hnpos 2) hnpos]
              have : (b * b : ℝ) ≤ n := by exact_mod_cast hbsq
              nlinarith
            have hbase_le : (4096 : ℝ) * ((b : ℝ) / n) ^ 5 ≤ (3 / (n : ℝ)) ^ 2 := by
              have hrew : ((b : ℝ) / n) ^ 5 = ((b : ℝ) / n) * (((b : ℝ) / n) ^ 2) ^ 2 := by ring
              rw [hrew]
              calc (4096 : ℝ) * (((b : ℝ) / n) * (((b : ℝ) / n) ^ 2) ^ 2)
                  ≤ 4096 * ((1 / 1000 : ℝ) * (1 / (n : ℝ)) ^ 2) := by gcongr
                _ = (4096 / 1000 : ℝ) / (n : ℝ) ^ 2 := by ring
                _ ≤ (9 : ℝ) / (n : ℝ) ^ 2 := by gcongr; norm_num
                _ = (3 / (n : ℝ)) ^ 2 := by rw [div_pow]; norm_num
            have hsq' : (expTerm n b) ^ 2 ≤ (200 / (n : ℝ) ^ 4) ^ 2 := by
              have h3le : (3 : ℝ) / n ≤ 1 :=
                (div_le_one hnpos).mpr (by exact_mod_cast (show 3 ≤ n by omega))
              have h3sq : ((3 : ℝ) / n) ^ 2 ≤ 1 := by
                nlinarith [show (0 : ℝ) ≤ 3 / (n : ℝ) by positivity]
              calc (expTerm n b) ^ 2 ≤ ((3 / (n : ℝ)) ^ 2) ^ b :=
                    hstep_sq.trans (pow_le_pow_left₀ (by positivity) hbase_le b)
                _ ≤ ((3 / (n : ℝ)) ^ 2) ^ 4 := pow_le_pow_of_le_one (by positivity) h3sq hb4
                _ = (81 / (n : ℝ) ^ 4) ^ 2 := by field_simp; ring
                _ ≤ (200 / (n : ℝ) ^ 4) ^ 2 := by gcongr; norm_num
            exact le_of_sq_le_sq_nonneg hsq' (by positivity)
          · have hngt : n < b * b := by omega
            have hbase_le : (4096 : ℝ) * ((b : ℝ) / n) ^ 5 ≤ (1 / 100 : ℝ) := by
              calc (4096 : ℝ) * ((b : ℝ) / n) ^ 5
                  ≤ 4096 * (1 / 1000 : ℝ) ^ 5 := by gcongr
                _ ≤ 1 / 100 := by norm_num
            have hsq' : (expTerm n b) ^ 2 ≤ (200 / (n : ℝ) ^ 4) ^ 2 := by
              have h1' : (expTerm n b) ^ 2 ≤ (1 / 100 : ℝ) ^ b :=
                hstep_sq.trans (pow_le_pow_left₀ (by positivity) hbase_le b)
              have h10_ge : (n : ℝ) ^ 4 / 200 ≤ (10 : ℝ) ^ b := by
                have he2 : Real.exp 2 ≤ 10 := by
                  have he : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
                  rw [show (2 : ℝ) = (2 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
                  have : (Real.exp 1) ^ 2 ≤ (2.72 : ℝ) ^ 2 := by gcongr
                  norm_num at this ⊢; linarith
                have h1'' : Real.exp (2 * (b : ℝ)) ≤ (10 : ℝ) ^ b := by
                  rw [show 2 * (b : ℝ) = (b : ℕ) * (2 : ℝ) by ring, Real.exp_nat_mul]
                  gcongr
                have h2'' : (2 * (b : ℝ)) ^ 8 / (Nat.factorial 8 : ℝ) ≤
                    Real.exp (2 * (b : ℝ)) := by
                  have hsum := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤
                    2 * (b : ℝ) by positivity) 9
                  exact (Finset.single_le_sum (fun j _ => by positivity)
                    (Finset.mem_range.mpr (by omega : 8 < 9))).trans hsum
                have h3'' : (n : ℝ) ^ 4 ≤ (b : ℝ) ^ 8 := by
                  have hnb : (n : ℝ) ≤ (b : ℝ) ^ 2 := by
                    have : (n : ℝ) ≤ (b * b : ℕ) := by exact_mod_cast le_of_lt hngt
                    push_cast at this; linarith
                  calc (n : ℝ) ^ 4 ≤ ((b : ℝ) ^ 2) ^ 4 := by gcongr
                    _ = (b : ℝ) ^ 8 := by ring
                have h4'' : (n : ℝ) ^ 4 / 200 ≤ (2 * (b : ℝ)) ^ 8 / (Nat.factorial 8 : ℝ) := by
                  have hf8 : (Nat.factorial 8 : ℝ) = 40320 := by norm_num [Nat.factorial]
                  rw [hf8, mul_pow, show (2 : ℝ) ^ 8 = 256 by norm_num]
                  have hb8_nn : (0 : ℝ) ≤ (b : ℝ) ^ 8 := by positivity
                  linarith
                exact h4''.trans (h2''.trans h1'')
              have h10_inv : (1 / 10 : ℝ) ^ b ≤ 200 / (n : ℝ) ^ 4 := by
                rw [one_div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
                linarith
              have hpow100 : (1 / 100 : ℝ) ^ b = ((1 / 10 : ℝ) ^ b) ^ 2 := by
                rw [← pow_mul, mul_comm, pow_mul]; norm_num
              rw [hpow100] at h1'
              exact h1'.trans (pow_le_pow_left₀ (by positivity) h10_inv 2)
            exact le_of_sq_le_sq_nonneg hsq' (by positivity)
  let S := (Finset.Icc 1 (n / 2)).filter (· ≤ n / 1000)
  have hScard : (S.card : ℝ) ≤ n := by
    have : S.card ≤ n := by
      calc S.card ≤ (Finset.Icc 1 (n / 2)).card := Finset.card_filter_le _ _
        _ ≤ n := by simp; omega
    exact_mod_cast this
  have hterm_all : ∀ b ∈ S,
      expTerm n b ≤ (if b = 1 then 1 / (n : ℝ) ^ 3 else 0) +
        (if b = 2 then 1024 / (n : ℝ) ^ 6 else 0) +
        (if b = 3 then 27 / (n : ℝ) ^ 3 else 0) + 200 / (n : ℝ) ^ 4 := by
    intro b hb
    have h := hterm_small b hb
    have h200 : (0 : ℝ) ≤ 200 / (n : ℝ) ^ 4 := by positivity
    by_cases h1 : b = 1
    · subst h1; norm_num at h ⊢; linarith
    · by_cases h2 : b = 2
      · subst h2; norm_num at h ⊢; linarith
      · by_cases h3 : b = 3
        · subst h3; norm_num at h ⊢; linarith
        · simp only [h1, h2, h3, ↓reduceIte, zero_add] at h ⊢; exact h
  have hsum_single : ∀ (k : ℕ) (v : ℝ), 0 ≤ v →
      (∑ b ∈ S, if b = k then v else 0) ≤ v := by
    intro k v hv
    rw [Finset.sum_ite_eq']
    split_ifs <;> linarith
  calc ∑ b ∈ S, expTerm n b
      ≤ ∑ b ∈ S, ((if b = 1 then 1 / (n : ℝ) ^ 3 else 0) +
          (if b = 2 then 1024 / (n : ℝ) ^ 6 else 0) +
          (if b = 3 then 27 / (n : ℝ) ^ 3 else 0) + 200 / (n : ℝ) ^ 4) :=
        Finset.sum_le_sum hterm_all
    _ = (∑ b ∈ S, if b = 1 then 1 / (n : ℝ) ^ 3 else 0) +
        (∑ b ∈ S, if b = 2 then 1024 / (n : ℝ) ^ 6 else 0) +
        (∑ b ∈ S, if b = 3 then 27 / (n : ℝ) ^ 3 else 0) +
        (S.card : ℝ) * (200 / (n : ℝ) ^ 4) := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    _ ≤ 1 / (n : ℝ) ^ 3 + 1024 / (n : ℝ) ^ 6 + 27 / (n : ℝ) ^ 3 +
        (n : ℝ) * (200 / (n : ℝ) ^ 4) := by
        gcongr
        · exact hsum_single 1 _ (by positivity)
        · exact hsum_single 2 _ (by positivity)
        · exact hsum_single 3 _ (by positivity)
    _ ≤ 1 / (n : ℝ) ^ 2 := by
        have hnR : (1000 : ℝ) ≤ n := by exact_mod_cast hn1000
        have h1 : 1024 / (n : ℝ) ^ 6 ≤ 1 / (n : ℝ) ^ 3 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1000) hnR 3]
        have h2 : (n : ℝ) * (200 / (n : ℝ) ^ 4) = 200 / (n : ℝ) ^ 3 := by field_simp
        have h3 : (229 : ℝ) / (n : ℝ) ^ 3 ≤ 1 / (n : ℝ) ^ 2 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        have hsum : 1 / (n : ℝ) ^ 3 + 1 / (n : ℝ) ^ 3 + 27 / (n : ℝ) ^ 3 + 200 / (n : ℝ) ^ 3 =
            229 / (n : ℝ) ^ 3 := by ring
        linarith

private theorem oneSidedGood_case2_le {n : ℕ} (hn1000 : 1000 ≤ n)
    (hsmall : (n : ℝ) ^ 7 * Real.exp (-(1 / 4000 : ℝ) * (n : ℝ)) < 1 / 16) :
    (∑ b ∈ (Finset.Icc 1 (n / 2)).filter (fun b => ¬ b ≤ n / 1000), expTerm n b) ≤
      1 / (n : ℝ) ^ 2 := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hterm2 : ∀ b ∈ (Finset.Icc 1 (n / 2)).filter (fun b => ¬ b ≤ n / 1000),
      expTerm n b ≤ ((n : ℝ) + 1) ^ 4 * Real.exp (-(1 / 4000 : ℝ) * (n : ℝ)) := by
    intro b hb
    simp only [Finset.mem_filter, Finset.mem_Icc] at hb
    obtain ⟨⟨hb1, hbh⟩, hbig⟩ := hb
    have hbs : b ≤ expSOf n b := by dsimp only [expSOf]; omega
    have hsn : expSOf n b ≤ n := by dsimp only [expSOf]; omega
    have hbn : b ≤ n := by omega
    have hch_pos : (0 : ℝ) < (n.choose b : ℝ) := by exact_mod_cast Nat.choose_pos hbn
    have hrew : expTerm n b =
        ((n.choose (expSOf n b) : ℝ) * ((expSOf n b).choose b : ℝ) ^ 5) /
          (n.choose b : ℝ) ^ 4 := by
      dsimp only [expTerm]; field_simp
    rw [hrew]
    have hu1 := choose_le_exp_binEnt hsn
    have hu2 := choose_le_exp_binEnt hbs
    have hl := exp_binEnt_le_mul_choose hbn
    have hexp_pos : 0 < Real.exp ((n : ℝ) * binEnt ((b : ℝ) / n)) := Real.exp_pos _
    have hinv : 1 / (n.choose b : ℝ) ≤
        ((n : ℝ) + 1) / Real.exp ((n : ℝ) * binEnt ((b : ℝ) / n)) := by
      rw [div_le_div_iff₀ hch_pos hexp_pos]; linarith
    have hterm_exp :
        ((n.choose (expSOf n b) : ℝ) * ((expSOf n b).choose b : ℝ) ^ 5) /
          (n.choose b : ℝ) ^ 4 ≤
        ((n : ℝ) + 1) ^ 4 *
          Real.exp ((n : ℝ) * (binEnt ((expSOf n b : ℝ) / n) +
            5 * ((expSOf n b : ℝ) / n) * binEnt ((b : ℝ) / (expSOf n b : ℝ)) -
            4 * binEnt ((b : ℝ) / n))) := by
      have h5 : ((expSOf n b).choose b : ℝ) ^ 5 ≤
          Real.exp (5 * (expSOf n b : ℝ) * binEnt ((b : ℝ) / (expSOf n b : ℝ))) := by
        calc ((expSOf n b).choose b : ℝ) ^ 5
            ≤ (Real.exp ((expSOf n b : ℝ) * binEnt ((b : ℝ) / (expSOf n b : ℝ)))) ^ 5 := by gcongr
          _ = Real.exp (5 * (expSOf n b : ℝ) * binEnt ((b : ℝ) / (expSOf n b : ℝ))) := by
              rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      have h4 : 1 / (n.choose b : ℝ) ^ 4 ≤
          ((n : ℝ) + 1) ^ 4 / Real.exp (4 * (n : ℝ) * binEnt ((b : ℝ) / n)) := by
        calc 1 / (n.choose b : ℝ) ^ 4
            = (1 / (n.choose b : ℝ)) ^ 4 := by rw [one_div_pow]
          _ ≤ (((n : ℝ) + 1) / Real.exp ((n : ℝ) * binEnt ((b : ℝ) / n))) ^ 4 := by gcongr
          _ = ((n : ℝ) + 1) ^ 4 / Real.exp (4 * (n : ℝ) * binEnt ((b : ℝ) / n)) := by
              rw [div_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
      calc ((n.choose (expSOf n b) : ℝ) * ((expSOf n b).choose b : ℝ) ^ 5) / (n.choose b : ℝ) ^ 4
          = ((n.choose (expSOf n b) : ℝ) * ((expSOf n b).choose b : ℝ) ^ 5) *
              (1 / (n.choose b : ℝ) ^ 4) := by ring
        _ ≤ (Real.exp ((n : ℝ) * binEnt ((expSOf n b : ℝ) / n)) *
              Real.exp (5 * (expSOf n b : ℝ) * binEnt ((b : ℝ) / (expSOf n b : ℝ)))) *
            (((n : ℝ) + 1) ^ 4 / Real.exp (4 * (n : ℝ) * binEnt ((b : ℝ) / n))) := by gcongr
        _ = ((n : ℝ) + 1) ^ 4 *
              Real.exp ((n : ℝ) * (binEnt ((expSOf n b : ℝ) / n) +
                5 * ((expSOf n b : ℝ) / n) * binEnt ((b : ℝ) / (expSOf n b : ℝ)) -
                4 * binEnt ((b : ℝ) / n))) := by
            rw [← Real.exp_add, mul_div_assoc', mul_comm (Real.exp _), mul_div_assoc,
              ← Real.exp_sub]
            congr 2; field_simp
    refine hterm_exp.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
    have hxlo : (1 / 1000 : ℝ) < (b : ℝ) / n := by
      rw [div_lt_div_iff₀ (by norm_num) hnpos]
      have : n < 1000 * b := by omega
      have : (n : ℝ) < 1000 * b := by exact_mod_cast this
      linarith
    have hxhi : (b : ℝ) / n ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hnpos (by norm_num)]
      have : 2 * b ≤ n := by omega
      have : (2 * b : ℝ) ≤ n := by exact_mod_cast this
      linarith
    have hmul_le : ∀ c : ℝ, c ≤ -1 / 4000 → (n : ℝ) * c ≤ -(1 / 4000 : ℝ) * (n : ℝ) := by
      intro c hc; nlinarith
    refine hmul_le _ ?_
    by_cases h25 : 5 * b ≤ 2 * n
    · have hx25 : (b : ℝ) / n ≤ 2 / 5 := by
        rw [div_le_div_iff₀ hnpos (by norm_num)]
        exact_mod_cast (by omega : b * 5 ≤ 2 * n)
      have hy_lo : (b : ℝ) / n ≤ (expSOf n b : ℝ) / n := by gcongr
      have hy_hi : (expSOf n b : ℝ) / n ≤ 3 / 2 * ((b : ℝ) / n) := by
        have h2s : 2 * expSOf n b ≤ 3 * b := by dsimp only [expSOf]; omega
        have h2sR : (2 * expSOf n b : ℝ) ≤ 3 * b := by exact_mod_cast h2s
        rw [show 3 / 2 * ((b : ℝ) / n) = (3 * b) / (2 * n) by ring,
          div_le_div_iff₀ hnpos (by positivity)]
        nlinarith
      have hdiv_eq : (b : ℝ) / (expSOf n b : ℝ) = ((b : ℝ) / n) / ((expSOf n b : ℝ) / n) := by
        field_simp
      rw [hdiv_eq]
      exact entropy_case2a hxlo hx25 hy_lo hy_hi
    · have hx25 : 2 / 5 < (b : ℝ) / n := by
        rw [div_lt_div_iff₀ (by norm_num) hnpos]
        exact_mod_cast (by omega : 2 * n < b * 5)
      have hs_eq : expSOf n b = n - b := by dsimp only [expSOf]; omega
      have hy_eq : (expSOf n b : ℝ) / n = 1 - (b : ℝ) / n := by
        rw [hs_eq, Nat.cast_sub hbn]; field_simp
      have hdiv_eq : (b : ℝ) / (expSOf n b : ℝ) = ((b : ℝ) / n) / (1 - (b : ℝ) / n) := by
        rw [← hy_eq]; field_simp
      rw [hy_eq, hdiv_eq]
      exact (entropy_case2b hx25 hxhi).trans (by norm_num)
  have hcard2 : (((Finset.Icc 1 (n / 2)).filter (fun b => ¬ b ≤ n / 1000)).card : ℝ) ≤ n := by
    have : ((Finset.Icc 1 (n / 2)).filter (fun b => ¬ b ≤ n / 1000)).card ≤ n := by
      calc _ ≤ (Finset.Icc 1 (n / 2)).card := Finset.card_filter_le _ _
        _ ≤ n := by simp; omega
    exact_mod_cast this
  have hn1_le : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by
    have h1n : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    linarith
  calc ∑ b ∈ (Finset.Icc 1 (n / 2)).filter (fun b => ¬ b ≤ n / 1000), expTerm n b
      ≤ ∑ _ ∈ (Finset.Icc 1 (n / 2)).filter (fun b => ¬ b ≤ n / 1000),
          (((n : ℝ) + 1) ^ 4 * Real.exp (-(1 / 4000 : ℝ) * (n : ℝ))) :=
        Finset.sum_le_sum hterm2
    _ = (((Finset.Icc 1 (n / 2)).filter (fun b => ¬ b ≤ n / 1000)).card : ℝ) *
          (((n : ℝ) + 1) ^ 4 * Real.exp (-(1 / 4000 : ℝ) * (n : ℝ))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (n : ℝ) * ((2 * (n : ℝ)) ^ 4 * Real.exp (-(1 / 4000 : ℝ) * (n : ℝ))) := by gcongr
    _ = (16 * ((n : ℝ) ^ 7 * Real.exp (-(1 / 4000 : ℝ) * (n : ℝ)))) / (n : ℝ) ^ 2 := by
        field_simp; ring
    _ ≤ 1 / (n : ℝ) ^ 2 := by gcongr; linarith

/-- **5-matching expansion failure bound**: there exists an explicit threshold `N₀ ≥ 1000` such
that for every `n ≥ N₀`, the exact uniform probability that 5 random permutations fail
`GoodMatchings n` is at most `4 / n ^ 2`. -/
theorem exists_N0_bad_matchings_le :
    ∃ N₀ : ℕ, 1000 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n →
      ((Finset.univ.filter fun π : Fin 5 → Equiv.Perm (Fin n) =>
          ¬ GoodMatchings n π).card : ℝ) / ((n.factorial : ℝ) ^ 5) ≤ 4 / (n : ℝ) ^ 2 := by
  have htend : Filter.Tendsto (fun n : ℕ => ((n : ℝ) ^ 7) * Real.exp (-(1 / 4000 : ℝ) * (n : ℝ)))
      Filter.atTop (nhds 0) := by
    have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 7
    have h2 : Filter.Tendsto (fun n : ℕ => (1 / 4000 : ℝ) * (n : ℝ)) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop
    have h3 := (h1.comp h2).const_mul ((4000 : ℝ) ^ 7)
    rw [mul_zero] at h3
    refine h3.congr fun n => ?_
    simp only [Function.comp_apply, mul_pow]
    have harg : -((1 / 4000 : ℝ) * (n : ℝ)) = -(1 / 4000 : ℝ) * (n : ℝ) := by ring
    rw [harg]; ring
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp htend) (1 / 16 : ℝ) (by norm_num)
  refine ⟨max 1000 N₂, le_max_left _ _, fun n hn => ?_⟩
  have hn1000 : 1000 ≤ n := le_trans (le_max_left _ _) hn
  have hnN₂ : N₂ ≤ n := le_trans (le_max_right _ _) hn
  have htend_n := hN₂ n hnN₂
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at htend_n
  have hone : ((Finset.univ.filter fun π : Fin 5 → Equiv.Perm (Fin n) =>
        ¬ OneSidedGood n π).card : ℝ) / ((n.factorial : ℝ) ^ 5) ≤ 2 / (n : ℝ) ^ 2 := by
    calc ((Finset.univ.filter fun π : Fin 5 → Equiv.Perm (Fin n) =>
            ¬ OneSidedGood n π).card : ℝ) / ((n.factorial : ℝ) ^ 5)
        ≤ ∑ b ∈ Finset.Icc 1 (n / 2), expTerm n b := oneSidedGood_union_bound hn1000
      _ = (∑ b ∈ (Finset.Icc 1 (n / 2)).filter (· ≤ n / 1000), expTerm n b) +
          (∑ b ∈ (Finset.Icc 1 (n / 2)).filter (fun b => ¬ b ≤ n / 1000), expTerm n b) :=
          (Finset.sum_filter_add_sum_filter_not _ _ _).symm
      _ ≤ 1 / (n : ℝ) ^ 2 + 1 / (n : ℝ) ^ 2 :=
          add_le_add (oneSidedGood_case1_le hn1000) (oneSidedGood_case2_le hn1000 htend_n)
      _ = 2 / (n : ℝ) ^ 2 := by ring
  let invPerm : (Fin 5 → Equiv.Perm (Fin n)) ≃ (Fin 5 → Equiv.Perm (Fin n)) :=
    Equiv.piCongrRight fun _ => Equiv.inv (Equiv.Perm (Fin n))
  have hsymm : (Finset.univ.filter fun π : Fin 5 → Equiv.Perm (Fin n) =>
        ¬ OneSidedGood n (fun r => (π r)⁻¹)).card =
      (Finset.univ.filter fun π : Fin 5 → Equiv.Perm (Fin n) => ¬ OneSidedGood n π).card := by
    refine Finset.card_equiv invPerm fun π => ?_
    have hinv : invPerm π = fun r => (π r)⁻¹ := funext fun _ => rfl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hinv]
  have hunion : (Finset.univ.filter fun π : Fin 5 → Equiv.Perm (Fin n) =>
        ¬ GoodMatchings n π).card ≤
      (Finset.univ.filter fun π : Fin 5 → Equiv.Perm (Fin n) => ¬ OneSidedGood n π).card +
      (Finset.univ.filter fun π : Fin 5 → Equiv.Perm (Fin n) =>
        ¬ OneSidedGood n (fun r => (π r)⁻¹)).card := by
    calc (Finset.univ.filter fun π : Fin 5 → Equiv.Perm (Fin n) => ¬ GoodMatchings n π).card
        ≤ ((Finset.univ.filter fun π : Fin 5 → Equiv.Perm (Fin n) => ¬ OneSidedGood n π) ∪
           (Finset.univ.filter fun π : Fin 5 → Equiv.Perm (Fin n) =>
             ¬ OneSidedGood n (fun r => (π r)⁻¹))).card := by
          refine Finset.card_le_card fun π hπ => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, GoodMatchings, not_and_or,
            Finset.mem_union] at hπ ⊢
          exact hπ
      _ ≤ _ := Finset.card_union_le _ _
  have hunionR : ((Finset.univ.filter fun π : Fin 5 → Equiv.Perm (Fin n) =>
        ¬ GoodMatchings n π).card : ℝ) / ((n.factorial : ℝ) ^ 5) ≤
      2 * (((Finset.univ.filter fun π : Fin 5 → Equiv.Perm (Fin n) =>
        ¬ OneSidedGood n π).card : ℝ) / ((n.factorial : ℝ) ^ 5)) := by
    have h1 : ((Finset.univ.filter fun π : Fin 5 → Equiv.Perm (Fin n) =>
        ¬ GoodMatchings n π).card : ℝ) ≤
        2 * ((Finset.univ.filter fun π : Fin 5 → Equiv.Perm (Fin n) =>
          ¬ OneSidedGood n π).card : ℝ) := by
      have : (Finset.univ.filter fun π : Fin 5 → Equiv.Perm (Fin n) =>
          ¬ GoodMatchings n π).card ≤
          2 * (Finset.univ.filter fun π : Fin 5 →
            Equiv.Perm (Fin n) => ¬ OneSidedGood n π).card := by
        omega
      exact_mod_cast this
    calc _ ≤ (2 * ((Finset.univ.filter fun π : Fin 5 → Equiv.Perm (Fin n) =>
            ¬ OneSidedGood n π).card : ℝ)) / ((n.factorial : ℝ) ^ 5) := by gcongr
      _ = _ := by ring
  have h4 : 2 * (2 / (n : ℝ) ^ 2) = 4 / (n : ℝ) ^ 2 := by ring
  linarith [hunionR, hone, h4]

end Papers.arxiv_1001_4987
