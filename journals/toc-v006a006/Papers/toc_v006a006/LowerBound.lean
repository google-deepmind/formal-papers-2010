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

public import Papers.toc_v006a006.RoundElimination
public import Papers.toc_v006a006.IteratedLog
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Round Elimination and Tradeoff Lower Bounds (Section 4.2 & Theorem 1.1)

This module formalizes Section 4.2 and Theorem 1.1 of Goyal and Saks (*Rounds vs. Queries Tradeoff
in Noisy Computation*, Theory of Computing 6(6), 2010, doi:10.4086/toc.2010.v006a006):

* **Lemma 4.5** (`lemma_4_5_multi_round_elimination`) and **Corollary 4.6** (`corollary_4_6`):
  multi-round elimination induction.
* **Theorem 4.3** (`theorem_4_3_whp_lower_bound`) and **Theorem 1.1**
  (`theorem_1_1_or_lower_bound`): exact `(1 / 100) * n * log_{1/ε}^(r)(n)` query lower bound for
  `WHP_n^U` and `OR_n`.
* Special cases (`theorem_1_1_one_round`, `theorem_1_1_linear_queries`): `Ω(n log n)` queries for
  1-round PNDTs and `log_{1/ε}^*(n) - C` rounds for linear-query PNDTs.

## Main definitions

* `Papers.toc_v006a006.elimSeq`, `elimCond`: multi-round elimination sequence `n_j` and `I(i)`.

## Main results

* `Papers.toc_v006a006.lemma_4_5_multi_round_elimination`: Lemma 4.5.
* `Papers.toc_v006a006.corollary_4_6`: Corollary 4.6.
* `Papers.toc_v006a006.theorem_4_3_whp_lower_bound`: Theorem 4.3.
* `Papers.toc_v006a006.theorem_1_1_or_lower_bound`: Theorem 1.1.
* `Papers.toc_v006a006.theorem_1_1_one_round`, `theorem_1_1_linear_queries`: special cases.
-/

public section

namespace Papers.toc_v006a006

/-! ### Lemma 4.5 and Corollary 4.6: Multi-Round Elimination -/

/-- The round-elimination sequence `n_j` of Lemma 4.5: `n_0 = n` and
`n_{j+1} = ⌊n_j * ε ^ (2^(j+1) * θ * Q / n_j)⌋`. -/
noncomputable def elimSeq (ε θ : ℝ) (Q n : ℕ) : ℕ → ℕ
  | 0 => n
  | j + 1 =>
    let prev := elimSeq ε θ Q n j
    Nat.floor ((prev : ℝ) * ε ^ ((2 : ℝ) ^ (j + 1) * θ * (Q : ℝ) / (prev : ℝ)))

/-- The elimination invariant `I(i)` of Lemma 4.5: `1 ≤ n_i * ε ^ (2^(i+2) * θ * Q / n_i)`. -/
@[expose] def elimCond (ε θ : ℝ) (Q n i : ℕ) : Prop :=
  1 ≤ (elimSeq ε θ Q n i : ℝ) * ε ^ ((2 : ℝ) ^ (i + 2) * θ * (Q : ℝ) / (elimSeq ε θ Q n i : ℝ))

private theorem elimSeq_succ_le {ε θ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hθ : 0 ≤ θ)
    (Q n j : ℕ) : elimSeq ε θ Q n (j + 1) ≤ elimSeq ε θ Q n j := by
  simp only [elimSeq]
  have hexp_nn : 0 ≤ (2 : ℝ) ^ (j + 1) * θ * (Q : ℝ) / (elimSeq ε θ Q n j : ℝ) := by positivity
  have hpow_le : ε ^ ((2 : ℝ) ^ (j + 1) * θ * (Q : ℝ) / (elimSeq ε θ Q n j : ℝ)) ≤ 1 :=
    Real.rpow_le_one hε0.le hε1.le hexp_nn
  have hmul : (elimSeq ε θ Q n j : ℝ) *
      ε ^ ((2 : ℝ) ^ (j + 1) * θ * (Q : ℝ) / (elimSeq ε θ Q n j : ℝ)) ≤
      (elimSeq ε θ Q n j : ℝ) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) (elimSeq ε θ Q n j)]
  exact Nat.floor_le_of_le hmul

private theorem elimSeq_antitone {ε θ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hθ : 0 ≤ θ)
    (Q n : ℕ) : Antitone (elimSeq ε θ Q n) :=
  antitone_nat_of_succ_le fun j => elimSeq_succ_le hε0 hε1 hθ Q n j

private theorem elimSeq_pos_of_elimCond {ε θ : ℝ} {Q n i : ℕ}
    (hI : elimCond ε θ Q n i) : 0 < elimSeq ε θ Q n i := by
  by_contra h0
  have h0' : elimSeq ε θ Q n i = 0 := Nat.eq_zero_of_not_pos h0
  unfold elimCond at hI
  rw [h0', Nat.cast_zero, zero_mul] at hI
  linarith

private theorem elimCond_pred {ε θ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hθ : 0 ≤ θ)
    {Q n i : ℕ} (hI : elimCond ε θ Q n (i + 1)) : elimCond ε θ Q n i := by
  have hpos1 : 0 < elimSeq ε θ Q n (i + 1) := elimSeq_pos_of_elimCond hI
  have hle : elimSeq ε θ Q n (i + 1) ≤ elimSeq ε θ Q n i := elimSeq_succ_le hε0 hε1 hθ Q n i
  have hpos0 : 0 < elimSeq ε θ Q n i := lt_of_lt_of_le hpos1 hle
  have hle_r : (elimSeq ε θ Q n (i + 1) : ℝ) ≤ (elimSeq ε θ Q n i : ℝ) := by exact_mod_cast hle
  have hpos1_r : (0 : ℝ) < (elimSeq ε θ Q n (i + 1) : ℝ) := by exact_mod_cast hpos1
  have hpos0_r : (0 : ℝ) < (elimSeq ε θ Q n i : ℝ) := by exact_mod_cast hpos0
  have hexp_le : (2 : ℝ) ^ (i + 2) * θ * (Q : ℝ) / (elimSeq ε θ Q n i : ℝ) ≤
      (2 : ℝ) ^ (i + 1 + 2) * θ * (Q : ℝ) / (elimSeq ε θ Q n (i + 1) : ℝ) := by
    calc (2 : ℝ) ^ (i + 2) * θ * (Q : ℝ) / (elimSeq ε θ Q n i : ℝ)
        ≤ (2 : ℝ) ^ (i + 2) * θ * (Q : ℝ) / (elimSeq ε θ Q n (i + 1) : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) hpos1_r hle_r
      _ ≤ (2 : ℝ) ^ (i + 1 + 2) * θ * (Q : ℝ) / (elimSeq ε θ Q n (i + 1) : ℝ) := by
          refine div_le_div_of_nonneg_right ?_ hpos1_r.le
          have hpow : (2 : ℝ) ^ (i + 2) ≤ (2 : ℝ) ^ (i + 1 + 2) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          gcongr
  have hpow_ge :
      ε ^ ((2 : ℝ) ^ (i + 1 + 2) * θ * (Q : ℝ) / (elimSeq ε θ Q n (i + 1) : ℝ)) ≤
        ε ^ ((2 : ℝ) ^ (i + 2) * θ * (Q : ℝ) / (elimSeq ε θ Q n i : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_ge hε0 hε1.le hexp_le
  unfold elimCond at hI ⊢
  calc (1 : ℝ) ≤ (elimSeq ε θ Q n (i + 1) : ℝ) *
        ε ^ ((2 : ℝ) ^ (i + 1 + 2) * θ * (Q : ℝ) / (elimSeq ε θ Q n (i + 1) : ℝ)) := hI
    _ ≤ (elimSeq ε θ Q n i : ℝ) *
        ε ^ ((2 : ℝ) ^ (i + 2) * θ * (Q : ℝ) / (elimSeq ε θ Q n i : ℝ)) :=
        mul_le_mul hle_r hpow_ge (Real.rpow_pos_of_pos hε0 _).le hpos0_r.le

/-- **Lemma 4.5** (Multiple-round elimination). -/
theorem lemma_4_5_multi_round_elimination {ε θ : ℝ} (hε0 : 0 < ε) (hε_half : ε < 1 / 2)
    (hθ : 10 ≤ θ) {n Q r : ℕ} (hn : 0 < n) (hQn : n ≤ Q) :
    ∀ j : ℕ, 1 ≤ j → j ≤ r → elimCond ε θ Q n (j - 1) →
      whpErr ε (elimSeq ε θ Q n j) (r - j) Q * (1 - 10 / θ * (1 - (2 : ℝ)⁻¹ ^ j)) ≤
        whpErr ε n r Q
  | 0, hj, _, _ => by omega
  | 1, _, hr, hI0 => by
    have hI0' : elimCond ε θ Q n 0 := hI0
    have hdom : (1 / ε) ^ (4 * θ * (Q : ℝ) / (n : ℝ)) ≤ (n : ℝ) := by
      unfold elimCond at hI0'
      simp only [elimSeq, zero_add] at hI0'
      have hexp : (2 : ℝ) ^ (2 : ℕ) * θ * (Q : ℝ) / (n : ℝ) = 4 * θ * (Q : ℝ) / (n : ℝ) := by
        norm_num
      rw [hexp] at hI0'
      rw [one_div, Real.inv_rpow hε0.le, ← one_div, div_le_iff₀ (Real.rpow_pos_of_pos hε0 _)]
      linarith
    have hn1_ge1 : 1 ≤ elimSeq ε θ Q n 1 := by
      have hge1 : (1 : ℝ) ≤ (n : ℝ) * ε ^ ((2 : ℝ) ^ 1 * θ * (Q : ℝ) / (n : ℝ)) := by
        unfold elimCond at hI0'
        simp only [elimSeq, zero_add] at hI0'
        refine le_trans hI0' (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n))
        refine Real.rpow_le_rpow_of_exponent_ge hε0 (by linarith) ?_
        have h24 : (2 : ℝ) ^ (1 : ℕ) ≤ (2 : ℝ) ^ (2 : ℕ) := by norm_num
        gcongr
      exact Nat.le_floor (by simpa [elimSeq] using hge1)
    have hn1_le : (elimSeq ε θ Q n 1 : ℝ) ≤ (n : ℝ) * ε ^ (2 * θ * (Q : ℝ) / (n : ℝ)) := by
      have hfl := Nat.floor_le (a := (n : ℝ) * ε ^ ((2 : ℝ) ^ 1 * θ * (Q : ℝ) / (n : ℝ)))
        (by positivity)
      simpa [elimSeq] using hfl
    have h44 := lemma_4_4_round_elimination_ge hε0 hε_half hθ hn hn1_ge1 (r := r) (by omega)
      hQn hdom hn1_le
    have hfac : 1 - 10 / θ * (1 - (2 : ℝ)⁻¹ ^ 1) = 1 - 5 / θ := by ring
    rwa [hfac]
  | j + 2, _, hr, hI => by
    have hI_prev : elimCond ε θ Q n j :=
      elimCond_pred hε0 (by linarith) (by linarith) hI
    have ih := lemma_4_5_multi_round_elimination (r := r) hε0 hε_half hθ hn hQn (j + 1)
      (by omega) (by omega) hI_prev
    let θ' : ℝ := (2 : ℝ) ^ (j + 1) * θ
    have hθ' : 10 ≤ θ' := by
      have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ (j + 1) := one_le_pow₀ (by norm_num)
      nlinarith
    have hn1_pos : 0 < elimSeq ε θ Q n (j + 1) := elimSeq_pos_of_elimCond hI
    have hQn1 : elimSeq ε θ Q n (j + 1) ≤ Q :=
      le_trans (elimSeq_antitone hε0 (by linarith) (by linarith) Q n (Nat.zero_le _)) hQn
    have hdom' :
        (1 / ε) ^ (4 * θ' * (Q : ℝ) / (elimSeq ε θ Q n (j + 1) : ℝ)) ≤
          (elimSeq ε θ Q n (j + 1) : ℝ) := by
      have hI' : 1 ≤ (elimSeq ε θ Q n (j + 1) : ℝ) *
          ε ^ ((2 : ℝ) ^ (j + 1 + 2) * θ * (Q : ℝ) / (elimSeq ε θ Q n (j + 1) : ℝ)) := hI
      have hexp : (2 : ℝ) ^ (j + 1 + 2) * θ * (Q : ℝ) / (elimSeq ε θ Q n (j + 1) : ℝ) =
          4 * θ' * (Q : ℝ) / (elimSeq ε θ Q n (j + 1) : ℝ) := by
        simp only [θ', pow_succ]; ring
      rw [hexp] at hI'
      rw [one_div, Real.inv_rpow hε0.le, ← one_div, div_le_iff₀ (Real.rpow_pos_of_pos hε0 _)]
      linarith
    have hn2_ge1 : 1 ≤ elimSeq ε θ Q n (j + 2) := by
      have hge1 : (1 : ℝ) ≤ (elimSeq ε θ Q n (j + 1) : ℝ) *
          ε ^ ((2 : ℝ) ^ (j + 2) * θ * (Q : ℝ) / (elimSeq ε θ Q n (j + 1) : ℝ)) := by
        have hI' : 1 ≤ (elimSeq ε θ Q n (j + 1) : ℝ) *
            ε ^ ((2 : ℝ) ^ (j + 1 + 2) * θ * (Q : ℝ) / (elimSeq ε θ Q n (j + 1) : ℝ)) := hI
        refine le_trans hI' (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
        refine Real.rpow_le_rpow_of_exponent_ge hε0 (by linarith) ?_
        have hpow : (2 : ℝ) ^ (j + 2) ≤ (2 : ℝ) ^ (j + 1 + 2) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        gcongr
      exact Nat.le_floor (by simpa [elimSeq] using hge1)
    have hn2_le : (elimSeq ε θ Q n (j + 2) : ℝ) ≤
        (elimSeq ε θ Q n (j + 1) : ℝ) *
          ε ^ (2 * θ' * (Q : ℝ) / (elimSeq ε θ Q n (j + 1) : ℝ)) := by
      have hfl := Nat.floor_le
        (a := (elimSeq ε θ Q n (j + 1) : ℝ) *
          ε ^ ((2 : ℝ) ^ (j + 2) * θ * (Q : ℝ) / (elimSeq ε θ Q n (j + 1) : ℝ)))
        (by positivity)
      have hexp : (2 : ℝ) ^ (j + 2) * θ * (Q : ℝ) / (elimSeq ε θ Q n (j + 1) : ℝ) =
          2 * θ' * (Q : ℝ) / (elimSeq ε θ Q n (j + 1) : ℝ) := by
        simp only [θ', pow_succ]; ring
      rw [← hexp]
      simpa [elimSeq] using hfl
    have h44 := lemma_4_4_round_elimination_ge hε0 hε_half hθ' hn1_pos hn2_ge1 (r := r - (j + 1))
      (by omega) hQn1 hdom' hn2_le
    have hr_sub : r - (j + 1) - 1 = r - (j + 2) := by omega
    rw [hr_sub] at h44
    have h10θ_nn : 0 ≤ 10 / θ := by positivity
    have h10θ_le1 : 10 / θ ≤ 1 := by rw [div_le_one (by linarith)]; exact hθ
    have hpow_le1 : (2 : ℝ)⁻¹ ^ (j + 1) ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
    have hpow_nn : 0 ≤ (2 : ℝ)⁻¹ ^ (j + 1) := by positivity
    have hfac1_nn : 0 ≤ 1 - 10 / θ * (1 - (2 : ℝ)⁻¹ ^ (j + 1)) := by nlinarith
    have hprod_ge :
        1 - 10 / θ * (1 - (2 : ℝ)⁻¹ ^ (j + 2)) ≤
          (1 - 5 / θ') * (1 - 10 / θ * (1 - (2 : ℝ)⁻¹ ^ (j + 1))) := by
      have h5eq : 5 / θ' = 10 / θ * (2 : ℝ)⁻¹ ^ (j + 2) := by
        simp only [θ', inv_pow, pow_succ]
        field_simp [(by linarith : θ ≠ 0)]; ring
      rw [h5eq]
      have hA : 0 ≤ 10 / θ * (2 : ℝ)⁻¹ ^ (j + 2) := by positivity
      have hB : 0 ≤ 10 / θ * (1 - (2 : ℝ)⁻¹ ^ (j + 1)) := mul_nonneg h10θ_nn (by linarith)
      have hAB : 0 ≤ (10 / θ * (2 : ℝ)⁻¹ ^ (j + 2)) * (10 / θ * (1 - (2 : ℝ)⁻¹ ^ (j + 1))) :=
        mul_nonneg hA hB
      have hdiff : (2 : ℝ)⁻¹ ^ (j + 1) - (2 : ℝ)⁻¹ ^ (j + 2) = (2 : ℝ)⁻¹ ^ (j + 2) := by
        rw [pow_succ]; ring
      have hexp_alg :
          (1 - 10 / θ * (2 : ℝ)⁻¹ ^ (j + 2)) * (1 - 10 / θ * (1 - (2 : ℝ)⁻¹ ^ (j + 1))) -
            (1 - 10 / θ * (1 - (2 : ℝ)⁻¹ ^ (j + 2))) =
          (10 / θ * (2 : ℝ)⁻¹ ^ (j + 2)) * (10 / θ * (1 - (2 : ℝ)⁻¹ ^ (j + 1))) +
            10 / θ * ((2 : ℝ)⁻¹ ^ (j + 1) - (2 : ℝ)⁻¹ ^ (j + 2) - (2 : ℝ)⁻¹ ^ (j + 2)) := by
        ring
      rw [hdiff, sub_self, mul_zero, add_zero] at hexp_alg
      linarith
    have hwhp_nn := whpErr_nonneg ε (elimSeq ε θ Q n (j + 2)) (r - (j + 2)) Q
    calc whpErr ε (elimSeq ε θ Q n (j + 2)) (r - (j + 2)) Q *
            (1 - 10 / θ * (1 - (2 : ℝ)⁻¹ ^ (j + 2)))
        ≤ whpErr ε (elimSeq ε θ Q n (j + 2)) (r - (j + 2)) Q *
            ((1 - 5 / θ') * (1 - 10 / θ * (1 - (2 : ℝ)⁻¹ ^ (j + 1)))) :=
          mul_le_mul_of_nonneg_left hprod_ge hwhp_nn
      _ = (whpErr ε (elimSeq ε θ Q n (j + 2)) (r - (j + 2)) Q * (1 - 5 / θ')) *
            (1 - 10 / θ * (1 - (2 : ℝ)⁻¹ ^ (j + 1))) := by ring
      _ ≤ whpErr ε (elimSeq ε θ Q n (j + 1)) (r - (j + 1)) Q *
            (1 - 10 / θ * (1 - (2 : ℝ)⁻¹ ^ (j + 1))) :=
          mul_le_mul_of_nonneg_right h44 hfac1_nn
      _ ≤ whpErr ε n r Q := ih

/-- **Corollary 4.6**: setting `j = r` and `θ = 20` in Lemma 4.5 yields `whpErr ε n r Q ≥ 1 / 4`
whenever `elimCond ε 20 Q n (r - 1)` holds. -/
theorem corollary_4_6 {ε : ℝ} (hε0 : 0 < ε) (hε_half : ε < 1 / 2)
    {n Q r : ℕ} (hn : 0 < n) (hr : 0 < r) (hQn : n ≤ Q)
    (hI : elimCond ε 20 Q n (r - 1)) :
    1 / 4 ≤ whpErr ε n r Q := by
  have h45 := lemma_4_5_multi_round_elimination (θ := 20) (r := r) hε0 hε_half (by norm_num)
    hn hQn r hr le_rfl hI
  rw [Nat.sub_self] at h45
  have hnr_pos : 0 < elimSeq ε 20 Q n r := by
    rcases r with _ | r'
    · omega
    · simp only [Nat.add_sub_cancel] at hI
      have hge1 : (1 : ℝ) ≤ (elimSeq ε 20 Q n r' : ℝ) *
          ε ^ ((2 : ℝ) ^ (r' + 1) * 20 * (Q : ℝ) / (elimSeq ε 20 Q n r' : ℝ)) := by
        refine le_trans hI (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
        refine Real.rpow_le_rpow_of_exponent_ge hε0 (by linarith) ?_
        have hpow : (2 : ℝ) ^ (r' + 1) ≤ (2 : ℝ) ^ (r' + 2) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        gcongr
      exact Nat.le_floor (by simpa [elimSeq] using hge1)
  rw [whpErr_zero_rounds ε hnr_pos Q] at h45
  have hpow_nn : 0 ≤ (2 : ℝ)⁻¹ ^ r := by positivity
  have h4 : (1 / 4 : ℝ) ≤ (1 / 2 : ℝ) * (1 - 10 / 20 * (1 - (2 : ℝ)⁻¹ ^ r)) := by linarith
  exact le_trans h4 h45

/-! ### Theorem 4.3 and Theorem 1.1 (Exact `1 / 100` Constant) -/

private theorem half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  have he : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hlog : (1 : ℝ) < Real.log 4 := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) he
  have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    have : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [this, Real.log_pow]; norm_num
  linarith

private theorem four_mul_le_rpow_half {b u : ℝ} (hb : 2 < b) (hu : 80 ≤ u) :
    4 * u ≤ b ^ (u / 2) := by
  have hlogb : 1 / 2 < Real.log b := lt_trans half_lt_log_two (Real.log_lt_log two_pos hb)
  have hexp_ge : Real.exp (u / 4) ≤ b ^ (u / 2) := by
    rw [Real.rpow_def_of_pos (by linarith)]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have htaylor : (u / 4) ^ 3 / (Nat.factorial 3 : ℝ) ≤ Real.exp (u / 4) :=
    Real.pow_div_factorial_le_exp (u / 4) (by linarith) 3
  have hfact : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial]
  rw [hfact] at htaylor
  have hu2 : 6400 ≤ u ^ 2 := by nlinarith
  have hpoly : 4 * u ≤ (u / 4) ^ 3 / 6 := by
    have hcube : (u / 4) ^ 3 / 6 = (u ^ 2 / 384) * u := by ring
    rw [hcube]
    nlinarith
  linarith

private theorem iteratedLog_le_self {b x : ℝ} (hb : 2 < b) :
    ∀ k : ℕ, tower b k 1 ≤ x → iteratedLog b k x ≤ x
  | 0, _ => by rw [iteratedLog_zero]
  | k + 1, hx => by
    have hkx : tower b k 1 ≤ x := by
      have h1 : 1 ≤ tower b 1 1 := one_le_tower (by linarith) le_rfl 1
      calc tower b k 1 ≤ tower b k (tower b 1 1) := tower_mono_arg (by linarith) k h1
        _ = tower b (k + 1) 1 := by rw [← tower_add]
        _ ≤ x := hx
    have ih := iteratedLog_le_self hb k hkx
    have hge1 : 1 ≤ iteratedLog b k x := le_iteratedLog_of_tower_le (by linarith) k hkx
    rw [iteratedLog_succ]
    have hpow_ge : iteratedLog b k x ≤ b ^ (iteratedLog b k x) := by
      have h1 := exp_one_mul_log_mul_le_rpow (b := b) (by linarith) (iteratedLog b k x)
      have hρ : 1 < Real.exp 1 * Real.log b :=
        one_lt_exp_one_mul_log (lt_trans exp_inv_exp_lt_two hb)
      nlinarith
    have hstep : Real.logb b (iteratedLog b k x) ≤ iteratedLog b k x := by
      rw [Real.logb_le_iff_le_rpow (by linarith) (by linarith)]
      exact hpow_ge
    exact le_trans hstep ih

private theorem rpow_four_fifths_le {M : ℝ} (hM : 4 ≤ M) :
    M ^ (4 / 5 : ℝ) ≤ (4 / 5 : ℝ) * M := by
  have hMpos : 0 < M := by linarith
  have hsplit : M = M ^ (4 / 5 : ℝ) * M ^ (1 / 5 : ℝ) := by
    rw [← Real.rpow_add hMpos]; norm_num
  have h5 : (5 / 4 : ℝ) ≤ M ^ (1 / 5 : ℝ) := by
    have hpow : (5 / 4 : ℝ) ^ (5 : ℕ) ≤ M := by norm_num at *; linarith
    have h1 : ((5 / 4 : ℝ) ^ (5 : ℕ)) ^ (1 / 5 : ℝ) ≤ M ^ (1 / 5 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hpow (by norm_num)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h1
    norm_num at h1
    exact h1
  have hnn : 0 ≤ M ^ (4 / 5 : ℝ) := (Real.rpow_pos_of_pos hMpos _).le
  calc M ^ (4 / 5 : ℝ)
      = (4 / 5 : ℝ) * (M ^ (4 / 5 : ℝ) * (5 / 4 : ℝ)) := by ring
    _ ≤ (4 / 5 : ℝ) * (M ^ (4 / 5 : ℝ) * M ^ (1 / 5 : ℝ)) := by
        have := mul_le_mul_of_nonneg_left h5 hnn; linarith
    _ = (4 / 5 : ℝ) * M := by rw [← hsplit]

/-- Inductive step for the `u_j = 2^(j+2) * 20 * Q / n_j` recurrence in Theorem 4.3. -/
private theorem theorem_4_3_inv_step {ε : ℝ} (hε0 : 0 < ε) (hε_half : ε < 1 / 2)
    {n r Q j : ℕ} (hn : 0 < n) (hQn : n ≤ Q) (hj : j + 1 ≤ r - 1)
    (hrc : r + (logStar (1 / ε) 100 + 2) ≤ logStar (1 / ε) (n : ℝ))
    (hnj_pos : 0 < elimSeq ε 20 Q n j)
    (huj_80 : 80 ≤ (2 : ℝ) ^ (j + 2) * 20 * (Q : ℝ) / (elimSeq ε 20 Q n j : ℝ))
    (huj_hi : (2 : ℝ) ^ (j + 2) * 20 * (Q : ℝ) / (elimSeq ε 20 Q n j : ℝ) ≤
      (4 / 5 : ℝ) * iteratedLog (1 / ε) (r - j) (n : ℝ)) :
    0 < elimSeq ε 20 Q n (j + 1) ∧
    80 ≤ (2 : ℝ) ^ (j + 1 + 2) * 20 * (Q : ℝ) / (elimSeq ε 20 Q n (j + 1) : ℝ) ∧
    (2 : ℝ) ^ (j + 1 + 2) * 20 * (Q : ℝ) / (elimSeq ε 20 Q n (j + 1) : ℝ) ≤
      (4 / 5 : ℝ) * iteratedLog (1 / ε) (r - (j + 1)) (n : ℝ) := by
  let b : ℝ := 1 / ε
  have hb2 : 2 < b := by simp only [b]; rw [lt_div_iff₀ hε0]; linarith
  have hb_thr : Real.exp (1 / Real.exp 1) < b := lt_trans exp_inv_exp_lt_two hb2
  let C : ℕ := logStar b 100 + 2
  have hrc' : r + C ≤ logStar b (n : ℝ) := hrc
  let uj : ℝ := (2 : ℝ) ^ (j + 2) * 20 * (Q : ℝ) / (elimSeq ε 20 Q n j : ℝ)
  have hnj_r : (0 : ℝ) < (elimSeq ε 20 Q n j : ℝ) := by exact_mod_cast hnj_pos
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (lt_of_lt_of_le hn hQn)
  have h4u : 4 * uj ≤ b ^ (uj / 2) := four_mul_le_rpow_half hb2 huj_80
  let M : ℝ := iteratedLog b (r - j - 1) (n : ℝ)
  have hM_gt100 : (100 : ℝ) < M := by
    have h1 := tower_lt_iteratedLog_of_add_le_logStar hb_thr (x := (n : ℝ))
      (k := r - j - 1) (c := C) (by omega) (by omega)
    have h2 : (100 : ℝ) ≤ tower b (C - 1) 1 := by
      have hge : logStar b 100 ≤ C - 1 := by omega
      exact le_trans (le_tower_logStar hb_thr 100) ((tower_strictMono_step hb_thr).monotone hge)
    linarith
  have hlog_step : iteratedLog b (r - j) (n : ℝ) = Real.logb b M := by
    have hsub : r - j = (r - j - 1) + 1 := by omega
    rw [hsub, iteratedLog_succ]
  have hbu_le : b ^ uj ≤ (4 / 5 : ℝ) * M := by
    have h1 : b ^ uj ≤ b ^ ((4 / 5 : ℝ) * Real.logb b M) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by rwa [← hlog_step])
    have h2 : b ^ ((4 / 5 : ℝ) * Real.logb b M) = M ^ (4 / 5 : ℝ) := by
      rw [mul_comm, Real.rpow_mul (by linarith),
        Real.rpow_logb (by linarith) (by linarith) (by linarith)]
    rw [h2] at h1
    exact le_trans h1 (rpow_four_fifths_le (by linarith))
  have hM_le_n : M ≤ (n : ℝ) := by
    have htw := tower_le_of_add_le_logStar hb_thr (x := (n : ℝ)) (k := r - j - 1) (c := C)
      (by omega) (by omega)
    exact iteratedLog_le_self hb2 (r - j - 1) htw
  let y : ℝ := (elimSeq ε 20 Q n j : ℝ) *
    ε ^ ((2 : ℝ) ^ (j + 1) * 20 * (Q : ℝ) / (elimSeq ε 20 Q n j : ℝ))
  have hy_eq : y = (elimSeq ε 20 Q n j : ℝ) / b ^ (uj / 2) := by
    simp only [y, b, uj]
    have hexp : (2 : ℝ) ^ (j + 1) * 20 * (Q : ℝ) / (elimSeq ε 20 Q n j : ℝ) =
        (2 : ℝ) ^ (j + 2) * 20 * (Q : ℝ) / (elimSeq ε 20 Q n j : ℝ) / 2 := by
      rw [pow_succ]; ring
    rw [hexp, one_div, Real.inv_rpow hε0.le, div_inv_eq_mul]
  have hy_ge2 : 2 ≤ y := by
    rw [hy_eq, le_div_iff₀ (Real.rpow_pos_of_pos (by linarith) _)]
    have hnj_eq : (elimSeq ε 20 Q n j : ℝ) = (2 : ℝ) ^ (j + 2) * 20 * (Q : ℝ) / uj := by
      have huj_ne : uj ≠ 0 := by linarith
      dsimp only [uj]
      field_simp [hnj_r.ne', hQ_pos.ne']
    have h80n : 80 * (n : ℝ) ≤ (2 : ℝ) ^ (j + 2) * 20 * (Q : ℝ) := by
      have hpow : (4 : ℝ) ≤ (2 : ℝ) ^ (j + 2) := by
        calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
          _ ≤ (2 : ℝ) ^ (j + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
      have hQn_r : (n : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQn
      nlinarith
    have hub : uj * b ^ (uj / 2) ≤ b ^ uj := by
      have hsq : b ^ (uj / 2) * b ^ (uj / 2) = b ^ uj := by
        rw [← Real.rpow_add (by linarith)]; congr 1; ring
      nlinarith [Real.rpow_pos_of_pos (by linarith : 0 < b) (uj / 2)]
    have hprod : 2 * b ^ (uj / 2) * uj ≤ (2 : ℝ) ^ (j + 2) * 20 * (Q : ℝ) := by linarith
    rw [hnj_eq, le_div_iff₀ (by linarith)]
    linarith
  have hnj1_pos : 0 < elimSeq ε 20 Q n (j + 1) := by
    have hge2 : 2 ≤ elimSeq ε 20 Q n (j + 1) := Nat.le_floor hy_ge2
    omega
  have hnj1_half : y / 2 ≤ (elimSeq ε 20 Q n (j + 1) : ℝ) := by
    have hlt : y - 1 < (elimSeq ε 20 Q n (j + 1) : ℝ) := Nat.sub_one_lt_floor y
    linarith
  have hnj1_r : (0 : ℝ) < (elimSeq ε 20 Q n (j + 1) : ℝ) := by exact_mod_cast hnj1_pos
  have huj1_ge80 : 80 ≤ (2 : ℝ) ^ (j + 1 + 2) * 20 * (Q : ℝ) / (elimSeq ε 20 Q n (j + 1) : ℝ) := by
    have hanti : (elimSeq ε 20 Q n (j + 1) : ℝ) ≤ (elimSeq ε 20 Q n j : ℝ) := by
      exact_mod_cast elimSeq_succ_le hε0 (by linarith) (by norm_num) Q n j
    have hge : uj ≤ (2 : ℝ) ^ (j + 1 + 2) * 20 * (Q : ℝ) / (elimSeq ε 20 Q n (j + 1) : ℝ) := by
      dsimp only [uj]
      calc (2 : ℝ) ^ (j + 2) * 20 * (Q : ℝ) / (elimSeq ε 20 Q n j : ℝ)
          ≤ (2 : ℝ) ^ (j + 2) * 20 * (Q : ℝ) / (elimSeq ε 20 Q n (j + 1) : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) hnj1_r hanti
        _ ≤ (2 : ℝ) ^ (j + 1 + 2) * 20 * (Q : ℝ) / (elimSeq ε 20 Q n (j + 1) : ℝ) := by
            refine div_le_div_of_nonneg_right ?_ hnj1_r.le
            have hpow : (2 : ℝ) ^ (j + 2) ≤ (2 : ℝ) ^ (j + 1 + 2) :=
              pow_le_pow_right₀ (by norm_num) (by omega)
            gcongr
    linarith
  have huj1_le_bu :
      (2 : ℝ) ^ (j + 1 + 2) * 20 * (Q : ℝ) / (elimSeq ε 20 Q n (j + 1) : ℝ) ≤ b ^ uj := by
    have hstep_u :
        (2 : ℝ) ^ (j + 1 + 2) * 20 * (Q : ℝ) / (elimSeq ε 20 Q n (j + 1) : ℝ) ≤
          4 * uj * b ^ (uj / 2) := by
      rw [div_le_iff₀ hnj1_r]
      have h1 : (2 : ℝ) ^ (j + 1 + 2) * 20 * (Q : ℝ) =
          4 * uj * b ^ (uj / 2) * (y / 2) := by
        rw [hy_eq]
        dsimp only [uj]
        rw [pow_succ (2 : ℝ) (j + 2)]
        field_simp [hnj_r.ne', (Real.rpow_pos_of_pos (by linarith : 0 < b) (uj / 2)).ne']
        ring
      have h2 : 0 ≤ 4 * uj * b ^ (uj / 2) := by positivity
      have h3 := mul_le_mul_of_nonneg_left hnj1_half h2
      linarith
    have hsq : b ^ (uj / 2) * b ^ (uj / 2) = b ^ uj := by
      rw [← Real.rpow_add (by linarith)]; congr 1; ring
    have h4u_mul : 4 * uj * b ^ (uj / 2) ≤ b ^ uj := by
      nlinarith [Real.rpow_pos_of_pos (by linarith : 0 < b) (uj / 2)]
    exact le_trans hstep_u h4u_mul
  have hsub_eq : r - (j + 1) = r - j - 1 := by omega
  refine ⟨hnj1_pos, huj1_ge80, ?_⟩
  rw [hsub_eq]
  exact le_trans huj1_le_bu hbu_le

/-- **Theorem 4.3**: for every `ε ∈ (0, 1/2)`, there is a positive integer `C = C(ε)` such that
for all positive integers `n, r` with `r + C ≤ log_{1/ε}^*(n)`, any randomized PNDT solving
`WHP_n^U` in `r` rounds with average-case error strictly less than `1 / 4` requires at least
`(1 / 100) * n * log_{1/ε}^(r)(n)` queries. -/
theorem theorem_4_3_whp_lower_bound {ε : ℝ} (hε0 : 0 < ε) (hε_half : ε < 1 / 2) :
    ∃ C : ℕ, 0 < C ∧ ∀ (n r Q_T : ℕ), 0 < n → 0 < r →
      r + C ≤ logStar (1 / ε) n →
      ∀ (T : RandomizedPDT (Fin (2 * n)) Bool),
        T.RoundsLe r → T.QueriesLe Q_T → randWhpErr ε n T < 1 / 4 →
        (1 / 100 : ℝ) * (n : ℝ) * iteratedLog (1 / ε) r n ≤ (Q_T : ℝ) := by
  let b : ℝ := 1 / ε
  have hb2 : 2 < b := by simp only [b]; rw [lt_div_iff₀ hε0]; linarith
  have hb_thr : Real.exp (1 / Real.exp 1) < b := lt_trans exp_inv_exp_lt_two hb2
  let C : ℕ := logStar b 100 + 2
  refine ⟨C, by omega, fun n r Q_T hn hr hrc T hR hQ herr => ?_⟩
  by_contra hlt
  push Not at hlt
  have hrc' : r + C ≤ logStar b (n : ℝ) := hrc
  have hlog_gt100 : (100 : ℝ) < iteratedLog b r (n : ℝ) := by
    have h1 := tower_lt_iteratedLog_of_add_le_logStar hb_thr (x := (n : ℝ)) (k := r) (c := C)
      (by omega) hrc'
    have h2 : (100 : ℝ) ≤ tower b (C - 1) 1 := by
      have hge : logStar b 100 ≤ C - 1 := by omega
      exact le_trans (le_tower_logStar hb_thr 100) ((tower_strictMono_step hb_thr).monotone hge)
    linarith
  let Q : ℕ := Nat.floor ((1 / 100 : ℝ) * (n : ℝ) * iteratedLog b r (n : ℝ))
  have hQ_le_r : (Q : ℝ) ≤ (1 / 100 : ℝ) * (n : ℝ) * iteratedLog b r (n : ℝ) :=
    Nat.floor_le (by positivity)
  have hQT_le_Q : Q_T ≤ Q := Nat.le_floor hlt.le
  have hQn : n ≤ Q := by
    refine Nat.le_floor ?_
    have hn_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    nlinarith
  have hinv : ∀ j : ℕ, j ≤ r - 1 →
      0 < elimSeq ε 20 Q n j ∧
      80 ≤ (2 : ℝ) ^ (j + 2) * 20 * (Q : ℝ) / (elimSeq ε 20 Q n j : ℝ) ∧
      (2 : ℝ) ^ (j + 2) * 20 * (Q : ℝ) / (elimSeq ε 20 Q n j : ℝ) ≤
        (4 / 5 : ℝ) * iteratedLog b (r - j) (n : ℝ) := by
    intro j
    induction j with
    | zero =>
      intro _
      simp only [Nat.sub_zero, elimSeq, zero_add]
      refine ⟨hn, ?_, ?_⟩
      · have hn_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
        have hQn_r : (n : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQn
        rw [le_div_iff₀ hn_r]; nlinarith
      · have hn_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
        rw [div_le_iff₀ hn_r]
        have h80 : (2 : ℝ) ^ (2 : ℕ) * 20 = 80 := by norm_num
        rw [h80]; nlinarith
    | succ j ih =>
      intro hj_le
      obtain ⟨h1, h2, h3⟩ := ih (by omega)
      exact theorem_4_3_inv_step hε0 hε_half hn hQn hj_le hrc h1 h2 h3
  obtain ⟨hnr1_pos, hur1_80, hur1_hi⟩ := hinv (r - 1) le_rfl
  have hr_sub : r - (r - 1) = 1 := by omega
  rw [hr_sub, iteratedLog_succ, iteratedLog_zero] at hur1_hi
  let ur : ℝ := (2 : ℝ) ^ (r - 1 + 2) * 20 * (Q : ℝ) / (elimSeq ε 20 Q n (r - 1) : ℝ)
  have hcond : elimCond ε 20 Q n (r - 1) := by
    unfold elimCond
    have hn_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hlogb_gt : 1 / 2 < Real.log b := lt_trans half_lt_log_two (Real.log_lt_log two_pos hb2)
    have hlog_n_le : Real.log (n : ℝ) ≤ 5 * (n : ℝ) ^ (1 / 5 : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_r (1 / 5 : ℝ))
      rw [Real.log_rpow hn_r] at h1
      linarith
    have hu_le_8 : ur ≤ 8 * (n : ℝ) ^ (1 / 5 : ℝ) := by
      have hlogb_le : Real.logb b (n : ℝ) ≤ 2 * Real.log (n : ℝ) := by
        rw [Real.logb, div_le_iff₀ (by linarith)]
        have hnn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
        nlinarith
      linarith
    have hbu_le : b ^ ur ≤ (n : ℝ) ^ (4 / 5 : ℝ) := by
      calc b ^ ur
          ≤ b ^ ((4 / 5 : ℝ) * Real.logb b (n : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) hur1_hi
        _ = (b ^ Real.logb b (n : ℝ)) ^ (4 / 5 : ℝ) := by rw [mul_comm, Real.rpow_mul (by linarith)]
        _ = (n : ℝ) ^ (4 / 5 : ℝ) := by rw [Real.rpow_logb (by linarith) (by linarith) hn_r]
    have hprod_le : ur * b ^ ur ≤ (2 : ℝ) ^ (r - 1 + 2) * 20 * (Q : ℝ) := by
      have hsplit : (n : ℝ) ^ (1 / 5 : ℝ) * (n : ℝ) ^ (4 / 5 : ℝ) = (n : ℝ) := by
        rw [← Real.rpow_add hn_r]; norm_num
      have h8n : ur * b ^ ur ≤ 8 * (n : ℝ) := by
        calc ur * b ^ ur
            ≤ (8 * (n : ℝ) ^ (1 / 5 : ℝ)) * (n : ℝ) ^ (4 / 5 : ℝ) :=
              mul_le_mul hu_le_8 hbu_le (Real.rpow_pos_of_pos (by linarith) _).le (by positivity)
          _ = 8 * ((n : ℝ) ^ (1 / 5 : ℝ) * (n : ℝ) ^ (4 / 5 : ℝ)) := by ring
          _ = 8 * (n : ℝ) := by rw [hsplit]
      have hQn_r : (n : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQn
      have hpow : (4 : ℝ) ≤ (2 : ℝ) ^ (r - 1 + 2) := by
        calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
          _ ≤ (2 : ℝ) ^ (r - 1 + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
      nlinarith
    have hnr1_r : (0 : ℝ) < (elimSeq ε 20 Q n (r - 1) : ℝ) := by exact_mod_cast hnr1_pos
    have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (lt_of_lt_of_le hn hQn)
    have hexp_eq :
        ε ^ ((2 : ℝ) ^ (r - 1 + 2) * 20 * (Q : ℝ) / (elimSeq ε 20 Q n (r - 1) : ℝ)) =
          1 / b ^ ur := by
      simp only [ur, b, one_div, Real.inv_rpow hε0.le, inv_inv]
    rw [hexp_eq, mul_one_div, one_le_div (Real.rpow_pos_of_pos (by linarith) _)]
    have hnr1_eq : (elimSeq ε 20 Q n (r - 1) : ℝ) =
        (2 : ℝ) ^ (r - 1 + 2) * 20 * (Q : ℝ) / ur := by
      dsimp only [ur]
      field_simp [hnr1_r.ne', hQ_pos.ne']
    rw [hnr1_eq, le_div_iff₀ (by linarith)]
    linarith
  have h46 := corollary_4_6 hε0 hε_half hn hr hQn hcond
  obtain ⟨t₀, ht₀R, ht₀Q, ht₀err⟩ := exists_det_whpErr_le ε hn T hR hQ
  have hle : 1 / 4 ≤ randWhpErr ε n T :=
    le_trans h46 (le_trans (whpErr_le_detWhpErr ε ht₀R (le_trans ht₀Q hQT_le_Q)) ht₀err)
  linarith

/-- **Theorem 1.1** (Rounds-vs-queries tradeoff lower bound for `OR_n`): for every `ε ∈ (0, 1/2)`,
there is a positive integer `C = C(ε)` such that for all positive integers `n, r` with
`r + C ≤ log_{1/ε}^*(n)`, any randomized PNDT computing `OR_n` in `r` rounds with error strictly
less than `1 / 4` under the random noise model requires at least
`(1 / 100) * n * log_{1/ε}^(r)(n)` queries. -/
theorem theorem_1_1_or_lower_bound {ε : ℝ} (hε0 : 0 < ε) (hε_half : ε < 1 / 2) :
    ∃ C : ℕ, 0 < C ∧ ∀ (n r Q : ℕ), 0 < n → 0 < r →
      r + C ≤ logStar (1 / ε) n →
      ∀ (T : RandomizedPDT (Fin n) Bool),
        T.RoundsLe r → T.QueriesLe Q → T.ComputesRandomLt ε (1 / 4) (orFn n) →
        (1 / 100 : ℝ) * (n : ℝ) * iteratedLog (1 / ε) r n ≤ (Q : ℝ) := by
  obtain ⟨C, hCpos, h43⟩ := theorem_4_3_whp_lower_bound hε0 hε_half
  refine ⟨C, hCpos, fun n r Q hn hr hrc T hR hQ hcomp => ?_⟩
  let emb : Fin n → Fin (2 * n) := fun i => ⟨n + i.val, by omega⟩
  let T' : RandomizedPDT (Fin (2 * n)) Bool := T.map (fun t => t.mapQueries emb)
  have h42 := lemma_4_2_or_to_whp (ε := ε) (δ := 1 / 4) T hR hQ
  have hR' : T'.RoundsLe r := h42.1
  have hQ' : T'.QueriesLe Q := h42.2.1
  have herr_k : ∀ k : Fin (2 * n), T'.errorProbRandom ε (whpInput n k) (whpTarget n k) < 1 / 4 :=
    h42.2.2.2.2 hcomp
  have herr_avg : randWhpErr ε n T' < 1 / 4 :=
    randWhpErr_lt_of_forall_lt hn herr_k
  exact h43 n r Q hn hr hrc T' hR' hQ' herr_avg

/-- Special case (1) of Theorem 1.1: a 1-round PNDT computing `OR_n` with error `< 1 / 4` requires
at least `(1 / 100) * n * log_{1/ε}(n)` queries for all sufficiently large `n`. -/
theorem theorem_1_1_one_round {ε : ℝ} (hε0 : 0 < ε) (hε_half : ε < 1 / 2) :
    ∃ N : ℕ, ∀ (n Q : ℕ), N ≤ n →
      ∀ (T : RandomizedPDT (Fin n) Bool),
        T.RoundsLe 1 → T.QueriesLe Q → T.ComputesRandomLt ε (1 / 4) (orFn n) →
        (1 / 100 : ℝ) * (n : ℝ) * Real.logb (1 / ε) n ≤ (Q : ℝ) := by
  obtain ⟨C, _, h11⟩ := theorem_1_1_or_lower_bound hε0 hε_half
  have hb_thr : Real.exp (1 / Real.exp 1) < 1 / ε :=
    lt_trans exp_inv_exp_lt_two (by rw [lt_div_iff₀ hε0]; linarith)
  refine ⟨Nat.ceil (tower (1 / ε) (1 + C) 1) + 1, fun n Q hn T hR hQ hcomp => ?_⟩
  have hlog : 1 + C ≤ logStar (1 / ε) (n : ℝ) := by
    have hle : tower (1 / ε) (1 + C) 1 ≤ (n : ℝ) := by
      have h1 : (Nat.ceil (tower (1 / ε) (1 + C) 1) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (by omega : Nat.ceil (tower (1 / ε) (1 + C) 1) ≤ n)
      exact le_trans (Nat.le_ceil _) h1
    by_contra hlt
    have hle' : logStar (1 / ε) (n : ℝ) ≤ C := by omega
    have htw := (logStar_le_iff hb_thr).mp hle'
    have hstrict := tower_strictMono_step hb_thr (show C < 1 + C by omega)
    linarith
  have hres := h11 n 1 Q (by omega) one_pos hlog T hR hQ hcomp
  rw [iteratedLog_succ, iteratedLog_zero] at hres
  exact hres

/-- Special case (2) of Theorem 1.1: any PNDT computing `OR_n` with error `< 1 / 4` using at most
`K * n` queries requires at least `log_{1/ε}^*(n) - C(ε, K)` rounds. -/
theorem theorem_1_1_linear_queries {ε K : ℝ} (hε0 : 0 < ε) (hε_half : ε < 1 / 2) :
    ∃ C' : ℕ, ∀ (n r Q : ℕ), 0 < n → 0 < r →
      (Q : ℝ) ≤ K * (n : ℝ) →
      ∀ (T : RandomizedPDT (Fin n) Bool),
        T.RoundsLe r → T.QueriesLe Q → T.ComputesRandomLt ε (1 / 4) (orFn n) →
        logStar (1 / ε) n ≤ r + C' := by
  obtain ⟨C, _, h11⟩ := theorem_1_1_or_lower_bound hε0 hε_half
  have hb_thr : Real.exp (1 / Real.exp 1) < 1 / ε :=
    lt_trans exp_inv_exp_lt_two (by rw [lt_div_iff₀ hε0]; linarith)
  let C' : ℕ := max C (logStar (1 / ε) (max 1 (100 * K)) + 2)
  refine ⟨C', fun n r Q hn hr hQK T hR hQ hcomp => ?_⟩
  by_contra hlt
  have hrc' : r + C' ≤ logStar (1 / ε) (n : ℝ) := by omega
  have hrc : r + C ≤ logStar (1 / ε) (n : ℝ) := by omega
  have hlb := h11 n r Q hn hr hrc T hR hQ hcomp
  have hlog_gt : max 1 (100 * K) < iteratedLog (1 / ε) r (n : ℝ) := by
    have h1 := tower_lt_iteratedLog_of_add_le_logStar hb_thr (x := (n : ℝ)) (k := r) (c := C')
      (by omega) hrc'
    have h2 : max 1 (100 * K) ≤ tower (1 / ε) (C' - 1) 1 := by
      have hge : logStar (1 / ε) (max 1 (100 * K)) ≤ C' - 1 := by omega
      exact le_trans (le_tower_logStar hb_thr _) ((tower_strictMono_step hb_thr).monotone hge)
    linarith
  have hn_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have h100K : 100 * K < iteratedLog (1 / ε) r (n : ℝ) := lt_of_le_of_lt (le_max_right _ _) hlog_gt
  nlinarith

end Papers.toc_v006a006
