module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Pritchard, "An LP with Integrality
   Gap 1+epsilon for Multidimensional Knapsack", arXiv:1005.3324,
   https://arxiv.org/abs/1005.3324. Original paper copyright (c) 2010 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Elementary Chebyshev Hitting-Set Lemma on Finite Powersets

This helper module provides a self-contained finite-sum probabilistic-method lemma used in
`Papers.arxiv_1005_3324.CostIndependent` to prove Theorem 2 (`theorem:maintwo`,
`arXiv:1005.3324`, `main.tex:84-87, 170-174`) with the sharp $k n^{O(k^2 / \epsilon)}$ LP size
bound stated in `main.tex:87`.

Given a finite ground set `E` with nonnegative costs `cost` and `k > 0` subsets `sets r ⊆ E` each
of cardinality `γ ≥ 12 k / ε` (`0 < ε ≤ 1`), sampling each element of `E` independently with
probability `p = ε / 3` satisfies:
- by Markov's inequality, `Pr[cost(U) > ε · cost(E)] ≤ 1 / 3`;
- by Chebyshev's inequality on `|U ∩ sets r| ~ Bin(γ, p)` (mean `μ = γ p ≥ 4 k`, variance
  `γ p (1 - p) ≤ μ`), `Pr[|U ∩ sets r| < k] ≤ 4 / (9 k)`;
- by a union bound over `r : Fin k`, the total failure probability is at most `1/3 + 4/9 = 7/9 < 1`.

Hence there exists `U ⊆ E` hitting every `sets r` in at least `k` elements with cost at most
`ε · cost(E)` (`exists_chebyshev_hitting_subset`).
-/

public section

namespace Papers.arxiv_1005_3324

section ChebyshevPowerset

/-- Bernoulli product weight `p^|U| * (1 - p)^(|E| - |U|)` on `U ∈ E.powerset`. -/
private def bernWeight {α : Type*} (E : Finset α) (p : ℝ) (U : Finset α) : ℝ :=
  p ^ U.card * (1 - p) ^ (E.card - U.card)

private theorem bernWeight_nonneg {α : Type*} (E : Finset α) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (U : Finset α) :
    0 ≤ bernWeight E p U :=
  mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (sub_nonneg.2 hp1) _)

private theorem sum_bernWeight_powerset {α : Type*} (E : Finset α) (p : ℝ) :
    ∑ U ∈ E.powerset, bernWeight E p U = 1 := by
  classical
  induction E using Finset.induction_on with
  | empty => simp [bernWeight]
  | insert a s ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · have hcard : (insert a s).card = s.card + 1 := Finset.card_insert_of_notMem ha
      have h1 : ∑ U ∈ s.powerset, bernWeight (insert a s) p U =
          (1 - p) * ∑ U ∈ s.powerset, bernWeight s p U := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun U hU ↦ ?_
        have hle : U.card ≤ s.card := Finset.card_le_card (Finset.mem_powerset.1 hU)
        have hsub : s.card + 1 - U.card = (s.card - U.card) + 1 := by omega
        simp only [bernWeight, hcard, hsub, pow_succ]
        ring
      have h2 : ∑ U ∈ s.powerset.image (insert a), bernWeight (insert a s) p U =
          p * ∑ U ∈ s.powerset, bernWeight s p U := by
        rw [Finset.sum_image, Finset.mul_sum]
        · refine Finset.sum_congr rfl fun U hU ↦ ?_
          have haU : a ∉ U := fun h ↦ ha (Finset.mem_powerset.1 hU h)
          have hUcard : (insert a U).card = U.card + 1 := Finset.card_insert_of_notMem haU
          have hsub : s.card + 1 - (U.card + 1) = s.card - U.card := by omega
          simp only [bernWeight, hcard, hUcard, hsub, pow_succ]
          ring
        · intro U hU V hV heq
          have haU : a ∉ U := fun h ↦ ha (Finset.mem_powerset.1 hU h)
          have haV : a ∉ V := fun h ↦ ha (Finset.mem_powerset.1 hV h)
          have := congr_arg (fun t ↦ t.erase a) heq
          simpa [Finset.erase_insert haU, Finset.erase_insert haV] using this
      rw [h1, h2, ih]
      ring
    · rw [Finset.disjoint_left]
      intro U hU1 hU2
      obtain ⟨V, _, rfl⟩ := Finset.mem_image.1 hU2
      exact ha (Finset.mem_powerset.1 hU1 (Finset.mem_insert_self a V))

private theorem sum_bernWeight_mem {α : Type*} [DecidableEq α] (E : Finset α) (p : ℝ)
    {a : α} (ha : a ∈ E) :
    ∑ U ∈ E.powerset, (if a ∈ U then bernWeight E p U else 0) = p := by
  let s := E.erase a
  have hE : insert a s = E := Finset.insert_erase ha
  have has : a ∉ s := Finset.notMem_erase a E
  rw [← hE, Finset.powerset_insert, Finset.sum_union]
  · have hcard : (insert a s).card = s.card + 1 := Finset.card_insert_of_notMem has
    have h1 : ∑ U ∈ s.powerset, (if a ∈ U then bernWeight (insert a s) p U else 0) = 0 := by
      refine Finset.sum_eq_zero fun U hU ↦ ?_
      have haU : a ∉ U := fun h ↦ has (Finset.mem_powerset.1 hU h)
      simp [haU]
    have h2 : ∑ U ∈ s.powerset.image (insert a),
        (if a ∈ U then bernWeight (insert a s) p U else 0) =
        p * ∑ U ∈ s.powerset, bernWeight s p U := by
      rw [Finset.sum_image, Finset.mul_sum]
      · refine Finset.sum_congr rfl fun U hU ↦ ?_
        have haU : a ∉ U := fun h ↦ has (Finset.mem_powerset.1 hU h)
        have hUcard : (insert a U).card = U.card + 1 := Finset.card_insert_of_notMem haU
        have hsub : s.card + 1 - (U.card + 1) = s.card - U.card := by omega
        simp only [Finset.mem_insert_self, ↓reduceIte, bernWeight, hcard, hUcard, hsub, pow_succ]
        ring
      · intro U hU V hV heq
        have haU : a ∉ U := fun h ↦ has (Finset.mem_powerset.1 hU h)
        have haV : a ∉ V := fun h ↦ has (Finset.mem_powerset.1 hV h)
        have := congr_arg (fun t ↦ t.erase a) heq
        simpa [Finset.erase_insert haU, Finset.erase_insert haV] using this
    rw [h1, zero_add, h2, sum_bernWeight_powerset, mul_one]
  · rw [Finset.disjoint_left]
    intro U hU1 hU2
    obtain ⟨V, _, rfl⟩ := Finset.mem_image.1 hU2
    exact has (Finset.mem_powerset.1 hU1 (Finset.mem_insert_self a V))

private theorem sum_bernWeight_mem_pair {α : Type*} [DecidableEq α] (E : Finset α) (p : ℝ)
    {a b : α} (ha : a ∈ E) (hb : b ∈ E) (hab : a ≠ b) :
    ∑ U ∈ E.powerset, (if a ∈ U ∧ b ∈ U then bernWeight E p U else 0) = p ^ 2 := by
  let s := E.erase a
  have hE : insert a s = E := Finset.insert_erase ha
  have has : a ∉ s := Finset.notMem_erase a E
  have hbs : b ∈ s := Finset.mem_erase.2 ⟨hab.symm, hb⟩
  rw [← hE, Finset.powerset_insert, Finset.sum_union]
  · have hcard : (insert a s).card = s.card + 1 := Finset.card_insert_of_notMem has
    have h1 :
        ∑ U ∈ s.powerset, (if a ∈ U ∧ b ∈ U then bernWeight (insert a s) p U else 0) = 0 := by
      refine Finset.sum_eq_zero fun U hU ↦ ?_
      have haU : a ∉ U := fun h ↦ has (Finset.mem_powerset.1 hU h)
      simp [haU]
    have h2 : ∑ U ∈ s.powerset.image (insert a),
        (if a ∈ U ∧ b ∈ U then bernWeight (insert a s) p U else 0) =
        p * ∑ U ∈ s.powerset, (if b ∈ U then bernWeight s p U else 0) := by
      rw [Finset.sum_image, Finset.mul_sum]
      · refine Finset.sum_congr rfl fun U hU ↦ ?_
        have haU : a ∉ U := fun h ↦ has (Finset.mem_powerset.1 hU h)
        have hUcard : (insert a U).card = U.card + 1 := Finset.card_insert_of_notMem haU
        have hsub : s.card + 1 - (U.card + 1) = s.card - U.card := by omega
        have hbiff : b ∈ insert a U ↔ b ∈ U := by simp [hab.symm]
        by_cases hbU : b ∈ U
        · simp only [Finset.mem_insert_self, hbiff, hbU, and_self, ↓reduceIte, bernWeight,
            hcard, hUcard, hsub, pow_succ]
          ring
        · simp [hbiff, hbU]
      · intro U hU V hV heq
        have haU : a ∉ U := fun h ↦ has (Finset.mem_powerset.1 hU h)
        have haV : a ∉ V := fun h ↦ has (Finset.mem_powerset.1 hV h)
        have := congr_arg (fun t ↦ t.erase a) heq
        simpa [Finset.erase_insert haU, Finset.erase_insert haV] using this
    rw [h1, zero_add, h2, sum_bernWeight_mem s p hbs]
    ring
  · rw [Finset.disjoint_left]
    intro U hU1 hU2
    obtain ⟨V, _, rfl⟩ := Finset.mem_image.1 hU2
    exact has (Finset.mem_powerset.1 hU1 (Finset.mem_insert_self a V))

private theorem sum_bernWeight_cost {α : Type*} (E : Finset α) (p : ℝ)
    (cost : α → ℝ) :
    ∑ U ∈ E.powerset, bernWeight E p U * (∑ e ∈ U, cost e) = p * ∑ e ∈ E, cost e := by
  classical
  have hrewrite : ∀ U ∈ E.powerset,
      bernWeight E p U * (∑ e ∈ U, cost e) =
        ∑ e ∈ E, (if e ∈ U then bernWeight E p U else 0) * cost e := by
    intro U hU
    have hsub : U ⊆ E := Finset.mem_powerset.1 hU
    rw [Finset.mul_sum, ← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun e he ↦ by simp [he]
    · intro e _ heU; simp [heU]
  rw [Finset.sum_congr rfl hrewrite, Finset.sum_comm]
  calc ∑ e ∈ E, ∑ U ∈ E.powerset, (if e ∈ U then bernWeight E p U else 0) * cost e
      = ∑ e ∈ E, (∑ U ∈ E.powerset, if e ∈ U then bernWeight E p U else 0) * cost e := by
        refine Finset.sum_congr rfl fun e _ ↦ (Finset.sum_mul _ _ _).symm
    _ = ∑ e ∈ E, p * cost e := by
        refine Finset.sum_congr rfl fun e he ↦ by rw [sum_bernWeight_mem E p he]
    _ = p * ∑ e ∈ E, cost e := (Finset.mul_sum _ _ _).symm

private theorem sum_bernWeight_inter_variance {α : Type*} [DecidableEq α] (E S : Finset α)
    (hSE : S ⊆ E) (p : ℝ) :
    ∑ U ∈ E.powerset, bernWeight E p U * (((U ∩ S).card : ℝ) - p * (S.card : ℝ)) ^ 2 =
      p * (1 - p) * (S.card : ℝ) := by
  have hmean : ∑ U ∈ E.powerset, bernWeight E p U * ((U ∩ S).card : ℝ) = p * (S.card : ℝ) := by
    have h1 : ∀ U ∈ E.powerset,
        bernWeight E p U * ((U ∩ S).card : ℝ) =
          ∑ a ∈ S, if a ∈ U then bernWeight E p U else 0 := by
      intro U _
      have hcard : ((U ∩ S).card : ℝ) = ∑ a ∈ S, if a ∈ U then (1 : ℝ) else 0 := by
        rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.inter_comm]
      rw [hcard, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ by by_cases ha : a ∈ U <;> simp [ha]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    calc ∑ a ∈ S, ∑ U ∈ E.powerset, (if a ∈ U then bernWeight E p U else 0)
        = ∑ _a ∈ S, p := Finset.sum_congr rfl fun a ha ↦ sum_bernWeight_mem E p (hSE ha)
      _ = p * (S.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hsq : ∑ U ∈ E.powerset, bernWeight E p U * ((U ∩ S).card : ℝ) ^ 2 =
      p * (S.card : ℝ) + p ^ 2 * ((S.card : ℝ) ^ 2 - (S.card : ℝ)) := by
    have h1 : ∀ U ∈ E.powerset,
        bernWeight E p U * ((U ∩ S).card : ℝ) ^ 2 =
          ∑ a ∈ S, ∑ b ∈ S, if a ∈ U ∧ b ∈ U then bernWeight E p U else 0 := by
      intro U _
      have hcard : ((U ∩ S).card : ℝ) = ∑ a ∈ S, if a ∈ U then (1 : ℝ) else 0 := by
        rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.inter_comm]
      rw [sq, hcard, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ by
        by_cases ha : a ∈ U <;> by_cases hb : b ∈ U <;> simp [ha, hb]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    have hswap : ∀ a ∈ S,
        ∑ U ∈ E.powerset, ∑ b ∈ S, (if a ∈ U ∧ b ∈ U then bernWeight E p U else 0) =
          p + p ^ 2 * ((S.card : ℝ) - 1) := by
      intro a ha
      rw [Finset.sum_comm, ← Finset.add_sum_erase _ _ ha]
      have hdiag : ∑ U ∈ E.powerset, (if a ∈ U ∧ a ∈ U then bernWeight E p U else 0) = p := by
        have := sum_bernWeight_mem E p (hSE ha)
        simpa using this
      have hoff : ∑ b ∈ S.erase a,
          ∑ U ∈ E.powerset, (if a ∈ U ∧ b ∈ U then bernWeight E p U else 0) =
          p ^ 2 * ((S.card : ℝ) - 1) := by
        have hconst : ∑ b ∈ S.erase a,
            ∑ U ∈ E.powerset, (if a ∈ U ∧ b ∈ U then bernWeight E p U else 0) =
            ∑ _b ∈ S.erase a, p ^ 2 := by
          refine Finset.sum_congr rfl fun b hb ↦ ?_
          have hne : a ≠ b := (Finset.ne_of_mem_erase hb).symm
          exact sum_bernWeight_mem_pair E p (hSE ha) (hSE (Finset.mem_of_mem_erase hb)) hne
        rw [hconst, Finset.sum_const, Finset.card_erase_of_mem ha, nsmul_eq_mul]
        have hpos : 1 ≤ S.card := Finset.card_pos.2 ⟨a, ha⟩
        rw [Nat.cast_sub hpos, Nat.cast_one, mul_comm]
      rw [hdiag, hoff]
    rw [Finset.sum_congr rfl hswap, Finset.sum_const, nsmul_eq_mul]
    ring
  have hexpand :
      ∑ U ∈ E.powerset, bernWeight E p U * (((U ∩ S).card : ℝ) - p * (S.card : ℝ)) ^ 2 =
      (∑ U ∈ E.powerset, bernWeight E p U * ((U ∩ S).card : ℝ) ^ 2) -
      2 * (p * (S.card : ℝ)) * (∑ U ∈ E.powerset, bernWeight E p U * ((U ∩ S).card : ℝ)) +
      (p * (S.card : ℝ)) ^ 2 * (∑ U ∈ E.powerset, bernWeight E p U) := by
    simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun U _ ↦ by ring
  rw [hexpand, hsq, hmean, sum_bernWeight_powerset]
  ring

/-- **Elementary Chebyshev hitting-set lemma**: given `k > 0`, `0 < ε ≤ 1`, a finite ground set
`E` with nonnegative costs `cost`, and `k` subsets `sets r ⊆ E` each of cardinality `γ ≥ 12 k / ε`,
there exists `U ⊆ E` hitting every `sets r` in at least `k` elements with total cost at most
`ε * ∑ e ∈ E, cost e`. -/
theorem exists_chebyshev_hitting_subset {α : Type*} [DecidableEq α]
    {k γ : ℕ} {ε : ℝ} (hk : 0 < k) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hγ : 12 * (k : ℝ) / ε ≤ (γ : ℝ))
    (E : Finset α) (sets : Fin k → Finset α)
    (hsets : ∀ r : Fin k, sets r ⊆ E ∧ (sets r).card = γ)
    (cost : α → ℝ) (hcost : ∀ e ∈ E, 0 ≤ cost e) :
    ∃ U ⊆ E, (∀ r : Fin k, k ≤ (U ∩ sets r).card) ∧
      ∑ e ∈ U, cost e ≤ ε * ∑ e ∈ E, cost e := by
  let p : ℝ := ε / 3
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by simp only [p]; linarith
  have hμ_ge : 4 * (k : ℝ) ≤ p * (γ : ℝ) := by
    have h1 := (div_le_iff₀ hε0).1 hγ
    simp only [p]
    linarith
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 hk
  have hμ_pos : 0 < p * (γ : ℝ) := lt_of_lt_of_le (by linarith) hμ_ge
  let B0 : Finset (Finset α) :=
    E.powerset.filter fun U ↦ ε * (∑ e ∈ E, cost e) < ∑ e ∈ U, cost e
  let Br : Fin k → Finset (Finset α) :=
    fun r ↦ E.powerset.filter fun U ↦ (U ∩ sets r).card < k
  have hB0 : ∑ U ∈ B0, bernWeight E p U ≤ 1 / 3 := by
    set C := ∑ e ∈ E, cost e
    have hC0 : 0 ≤ C := Finset.sum_nonneg hcost
    by_cases hCzero : C = 0
    · have hB0empty : B0 = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro U hU
        have hUmem := Finset.mem_filter.1 hU
        have hUsub : U ⊆ E := Finset.mem_powerset.1 hUmem.1
        have hle : ∑ e ∈ U, cost e ≤ C :=
          Finset.sum_le_sum_of_subset_of_nonneg hUsub (fun e he _ ↦ hcost e he)
        have hlt : ε * C < ∑ e ∈ U, cost e := hUmem.2
        rw [hCzero, mul_zero] at hlt
        linarith
      rw [hB0empty, Finset.sum_empty]
      norm_num
    · have hCpos : 0 < C := lt_of_le_of_ne hC0 (Ne.symm hCzero)
      have hεCpos : 0 < ε * C := mul_pos hε0 hCpos
      have hmarkov : (ε * C) * ∑ U ∈ B0, bernWeight E p U ≤ p * C := by
        calc (ε * C) * ∑ U ∈ B0, bernWeight E p U
            = ∑ U ∈ B0, bernWeight E p U * (ε * C) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
          _ ≤ ∑ U ∈ B0, bernWeight E p U * (∑ e ∈ U, cost e) := by
              refine Finset.sum_le_sum fun U hU ↦
                mul_le_mul_of_nonneg_left (le_of_lt (Finset.mem_filter.1 hU).2)
                  (bernWeight_nonneg E hp0 hp1 U)
          _ ≤ ∑ U ∈ E.powerset, bernWeight E p U * (∑ e ∈ U, cost e) := by
              refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun U hU _ ↦
                mul_nonneg (bernWeight_nonneg E hp0 hp1 U)
                  (Finset.sum_nonneg fun e he ↦ hcost e (Finset.mem_powerset.1 hU he))
          _ = p * C := sum_bernWeight_cost E p cost
      have hpeq : p * C = (1 / 3 : ℝ) * (ε * C) := by simp only [p]; ring
      nlinarith
  have hBr : ∀ r : Fin k, ∑ U ∈ Br r, bernWeight E p U ≤ 4 / (9 * (k : ℝ)) := by
    intro r
    set μ := p * (γ : ℝ)
    have hvar : ∑ U ∈ E.powerset, bernWeight E p U * (((U ∩ sets r).card : ℝ) - μ) ^ 2 =
        p * (1 - p) * (γ : ℝ) := by
      have := sum_bernWeight_inter_variance E (sets r) (hsets r).1 p
      rwa [(hsets r).2] at this
    have hcheb : ((3 / 4 : ℝ) * μ) ^ 2 * ∑ U ∈ Br r, bernWeight E p U ≤ μ := by
      calc ((3 / 4 : ℝ) * μ) ^ 2 * ∑ U ∈ Br r, bernWeight E p U
          = ∑ U ∈ Br r, bernWeight E p U * ((3 / 4 : ℝ) * μ) ^ 2 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
        _ ≤ ∑ U ∈ Br r, bernWeight E p U * (((U ∩ sets r).card : ℝ) - μ) ^ 2 := by
            refine Finset.sum_le_sum fun U hU ↦ ?_
            have hlt : ((U ∩ sets r).card : ℝ) < (k : ℝ) :=
              Nat.cast_lt.2 (Finset.mem_filter.1 hU).2
            have hdiff : (3 / 4 : ℝ) * μ ≤ μ - ((U ∩ sets r).card : ℝ) := by linarith
            have hsq : ((3 / 4 : ℝ) * μ) ^ 2 ≤ (((U ∩ sets r).card : ℝ) - μ) ^ 2 := by
              nlinarith
            exact mul_le_mul_of_nonneg_left hsq (bernWeight_nonneg E hp0 hp1 U)
        _ ≤ ∑ U ∈ E.powerset, bernWeight E p U * (((U ∩ sets r).card : ℝ) - μ) ^ 2 := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun U _ _ ↦
              mul_nonneg (bernWeight_nonneg E hp0 hp1 U) (sq_nonneg _)
        _ = p * (1 - p) * (γ : ℝ) := hvar
        _ ≤ μ := by
            have hγnn : (0 : ℝ) ≤ (γ : ℝ) := Nat.cast_nonneg γ
            nlinarith
    have hsum_nn : 0 ≤ ∑ U ∈ Br r, bernWeight E p U :=
      Finset.sum_nonneg fun U _ ↦ bernWeight_nonneg E hp0 hp1 U
    have h916 : (9 / 16 : ℝ) * μ * ∑ U ∈ Br r, bernWeight E p U ≤ 1 := by
      have : (9 / 16 : ℝ) * μ ^ 2 * ∑ U ∈ Br r, bernWeight E p U ≤ μ := by linarith
      nlinarith
    have h49 : (9 * (k : ℝ)) * ∑ U ∈ Br r, bernWeight E p U ≤ 4 := by
      nlinarith
    rw [le_div_iff₀ (by positivity)]
    linarith
  let Bad : Finset (Finset α) := B0 ∪ Finset.univ.biUnion Br
  have hBad_sub : Bad ⊆ E.powerset := by
    refine Finset.union_subset (Finset.filter_subset _ _) ?_
    refine Finset.biUnion_subset.2 fun r _ ↦ Finset.filter_subset _ _
  have hsum_union_le : ∀ s t : Finset (Finset α),
      ∑ U ∈ s ∪ t, bernWeight E p U ≤
        (∑ U ∈ s, bernWeight E p U) + ∑ U ∈ t, bernWeight E p U := by
    intro s t
    have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := bernWeight E p)
    have hnn : 0 ≤ ∑ U ∈ s ∩ t, bernWeight E p U :=
      Finset.sum_nonneg fun U _ ↦ bernWeight_nonneg E hp0 hp1 U
    linarith
  have hsum_biUnion_le : ∀ (idx : Finset (Fin k)),
      ∑ U ∈ idx.biUnion Br, bernWeight E p U ≤ ∑ r ∈ idx, ∑ U ∈ Br r, bernWeight E p U := by
    intro idx
    induction idx using Finset.induction_on with
    | empty => simp
    | insert r s hrs ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert hrs]
      exact le_trans (hsum_union_le (Br r) (s.biUnion Br)) (add_le_add le_rfl ih)
  have hBad_lt : ∑ U ∈ Bad, bernWeight E p U < 1 := by
    have h1 := hsum_union_le B0 (Finset.univ.biUnion Br)
    have h2 := hsum_biUnion_le Finset.univ
    have h3 : ∑ r : Fin k, ∑ U ∈ Br r, bernWeight E p U ≤ 4 / 9 := by
      calc ∑ r : Fin k, ∑ U ∈ Br r, bernWeight E p U
          ≤ ∑ _r : Fin k, (4 / (9 * (k : ℝ))) := Finset.sum_le_sum fun r _ ↦ hBr r
        _ = (k : ℝ) * (4 / (9 * (k : ℝ))) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = 4 / 9 := by field_simp [hkpos.ne']
    linarith
  have hgood_ne : (E.powerset \ Bad).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
    have heq : Bad = E.powerset := Finset.Subset.antisymm hBad_sub hempty
    rw [heq, sum_bernWeight_powerset] at hBad_lt
    exact lt_irrefl 1 hBad_lt
  obtain ⟨U, hU⟩ := hgood_ne
  rw [Finset.mem_sdiff] at hU
  have hUsub : U ⊆ E := Finset.mem_powerset.1 hU.1
  refine ⟨U, hUsub, fun r ↦ ?_, ?_⟩
  · by_contra hlt
    push Not at hlt
    have hUr : U ∈ Br r := Finset.mem_filter.2 ⟨hU.1, hlt⟩
    exact hU.2 (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨r, Finset.mem_univ r, hUr⟩))
  · by_contra hgt
    push Not at hgt
    exact hU.2 (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hU.1, hgt⟩))

end ChebyshevPowerset

end Papers.arxiv_1005_3324
