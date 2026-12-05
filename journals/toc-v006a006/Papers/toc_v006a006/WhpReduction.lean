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

public import Papers.toc_v006a006.Models
public import CslibFrontier.Probability.Product
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Which Half Problem, Yao's Lemma, and Subtree Restriction (Section 4.1)

This module formalizes the foundational definitions and reductions of Section 4.1 of Goyal and Saks
(*Rounds vs. Queries Tradeoff in Noisy Computation*, Theory of Computing 6(6), 2010,
doi:10.4086/toc.2010.v006a006):

* `detWhpErr`, `randWhpErr`, `whpErr`: average-case error on `WHP_n^U` and optimal deterministic
  error `err_n(r, Q)`.
* **Yao's lemma** (`exists_det_whpErr_le`): average-case error of any randomized PNDT on `WHP_n^U`
  is achieved by a deterministic PNDT in its support.
* **Lemma 4.2** (`lemma_4_2_or_to_whp`): reduction from `WHP_n` to `OR_n`.
* Product-distribution marginalization (`pi_map_comp_emb`), independent variance decomposition
  (`sum_pi_sq_sum_sub`), top-`k` subset extraction (`exists_top_subset`), and cyclic-shift subtree
  restriction (`sum_err_ge_min_whpErr`) used by Lemma 4.4 (`RoundElimination.lean`).

## Main definitions

* `Papers.toc_v006a006.detWhpErr`, `randWhpErr`: average-case error on `WHP_n^U`.
* `Papers.toc_v006a006.whpErr`: optimal deterministic error `err_n(r, Q)` on `WHP_n^U`.
* `Papers.toc_v006a006.bitPMF`: noisy-bit PMF for a fixed true Boolean bit.

## Main results

* `Papers.toc_v006a006.exists_det_whpErr_le`: Yao's lemma for `WHP_n^U`.
* `Papers.toc_v006a006.lemma_4_2_or_to_whp`: Lemma 4.2.
* `Papers.toc_v006a006.sum_err_ge_min_whpErr`: cyclic-shift averaging lower bound.
-/

public section

namespace Papers.toc_v006a006

open Cslib.Probability.PMF
open scoped ENNReal

/-! ### `WHP_n^U` Average-Case Error and Yao's Lemma -/

/-- Average-case error probability of a deterministic PNDT on `WHP_n^U` under random noise `ε`. -/
@[expose] noncomputable def detWhpErr (ε : ℝ) (n : ℕ)
    (t : ParallelDecisionTree (Fin (2 * n)) Bool) : ℝ :=
  (∑ k : Fin (2 * n),
    ((t.evalRandom ε (whpInput n k)).toOuterMeasure {b | b ≠ whpTarget n k}).toReal) /
    (2 * n : ℝ)

/-- Average-case error probability of a randomized PNDT on `WHP_n^U` under random noise `ε`. -/
@[expose] noncomputable def randWhpErr (ε : ℝ) (n : ℕ)
    (T : RandomizedPDT (Fin (2 * n)) Bool) : ℝ :=
  (∑ k : Fin (2 * n), T.errorProbRandom ε (whpInput n k) (whpTarget n k)) / (2 * n : ℝ)

/-- Optimal error probability `err_n(r, Q)` of an `r`-round, `Q`-query deterministic PNDT for
`WHP_n^U` under random noise `ε`. -/
noncomputable def whpErr (ε : ℝ) (n r Q : ℕ) : ℝ :=
  sInf {p : ℝ | ∃ t : ParallelDecisionTree (Fin (2 * n)) Bool,
    t.rounds ≤ r ∧ t.queries ≤ Q ∧ detWhpErr ε n t = p}

theorem detWhpErr_nonneg (ε : ℝ) (n : ℕ)
    (t : ParallelDecisionTree (Fin (2 * n)) Bool) :
    0 ≤ detWhpErr ε n t := by
  unfold detWhpErr
  exact div_nonneg (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg) (by positivity)

/-- Lower bound on `detWhpErr` from a lower bound on the total error sum across `Fin (2 * n)`. -/
theorem detWhpErr_ge_of_sum_ge {ε c : ℝ} {n : ℕ}
    {t : ParallelDecisionTree (Fin (2 * n)) Bool}
    (h : c ≤ ∑ k : Fin (2 * n),
      ((t.evalRandom ε (whpInput n k)).toOuterMeasure {b | b ≠ whpTarget n k}).toReal) :
    c / (2 * n : ℝ) ≤ detWhpErr ε n t := by
  unfold detWhpErr
  exact div_le_div_of_nonneg_right h (by positivity)

/-- If a randomized PNDT has per-input error strictly below `δ` on every `WHP_n` instance, then its
average error `randWhpErr` is strictly below `δ`. -/
theorem randWhpErr_lt_of_forall_lt {ε δ : ℝ} {n : ℕ} (hn : 0 < n)
    {T : RandomizedPDT (Fin (2 * n)) Bool}
    (h : ∀ k : Fin (2 * n), T.errorProbRandom ε (whpInput n k) (whpTarget n k) < δ) :
    randWhpErr ε n T < δ := by
  unfold randWhpErr
  have h2n_pos : (0 : ℝ) < (2 * n : ℝ) := by positivity
  rw [div_lt_iff₀ h2n_pos]
  have hne : (Finset.univ : Finset (Fin (2 * n))).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (by omega))
  calc (∑ k : Fin (2 * n), T.errorProbRandom ε (whpInput n k) (whpTarget n k))
      < ∑ _k : Fin (2 * n), δ :=
        Finset.sum_lt_sum_of_nonempty hne fun k _ => h k
    _ = δ * (2 * (n : ℝ)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring

theorem detWhpErr_leaf (ε : ℝ) {n : ℕ} (hn : 0 < n) (b : Bool) :
    detWhpErr ε n (.leaf b) = 1 / 2 := by
  classical
  unfold detWhpErr
  have hterm : ∀ k : Fin (2 * n),
      (((ParallelDecisionTree.leaf b : ParallelDecisionTree (Fin (2 * n)) Bool).evalRandom ε
        (whpInput n k)).toOuterMeasure {c | c ≠ whpTarget n k}).toReal =
      if b ≠ whpTarget n k then (1 : ℝ) else 0 := by
    intro k
    rw [ParallelDecisionTree.evalRandom_leaf, PMF.toOuterMeasure_pure_apply]
    simp only [Set.mem_ofPred_eq]
    split_ifs <;> simp
  simp_rw [hterm, Finset.sum_boole]
  have hcard : (Finset.univ.filter fun k : Fin (2 * n) => b ≠ whpTarget n k).card = n := by
    cases b
    · have hset : (Finset.univ.filter fun k : Fin (2 * n) => false ≠ whpTarget n k) =
          Finset.univ.filter fun k : Fin (2 * n) => n ≤ k.val := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq,
          Bool.false_eq, Bool.not_eq_false, whpTarget_eq_true_iff]
      rw [hset]
      have hbij : (Finset.univ.filter fun k : Fin (2 * n) => n ≤ k.val).card =
          (Finset.univ : Finset (Fin n)).card := by
        refine Finset.card_bij (fun k hk => ⟨k.val - n, by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk; omega⟩)
          (fun _ _ => Finset.mem_univ _) ?_ ?_
        · intro k₁ hk₁ k₂ hk₂ heq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
          have hval := congrArg (Fin.val (n := n)) heq
          dsimp only at hval
          exact Fin.ext (by omega)
        · intro j _
          refine ⟨⟨n + j.val, by omega⟩, by simp, ?_⟩
          apply Fin.ext
          dsimp only
          omega
      simpa using hbij
    · have hset : (Finset.univ.filter fun k : Fin (2 * n) => true ≠ whpTarget n k) =
          Finset.univ.filter fun k : Fin (2 * n) => k.val < n := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq,
          Bool.true_eq, Bool.not_eq_true, whpTarget_eq_false_iff]
      rw [hset]
      have hbij : (Finset.univ.filter fun k : Fin (2 * n) => k.val < n).card =
          (Finset.univ : Finset (Fin n)).card := by
        refine Finset.card_bij (fun k hk => ⟨k.val, by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk; exact hk⟩)
          (fun _ _ => Finset.mem_univ _) ?_ ?_
        · intro k₁ _ k₂ _ heq
          have hval := congrArg (Fin.val (n := n)) heq
          exact Fin.ext hval
        · intro j _
          refine ⟨⟨j.val, by omega⟩, by simp, Fin.ext rfl⟩
      simpa using hbij
  rw [hcard]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  field_simp

theorem whpErr_le_detWhpErr (ε : ℝ) {n r Q : ℕ}
    {t : ParallelDecisionTree (Fin (2 * n)) Bool} (hr : t.rounds ≤ r) (hq : t.queries ≤ Q) :
    whpErr ε n r Q ≤ detWhpErr ε n t := by
  unfold whpErr
  refine csInf_le ⟨0, fun p hp => ?_⟩ ⟨t, hr, hq, rfl⟩
  rcases hp with ⟨t', _, _, rfl⟩
  exact detWhpErr_nonneg ε n t'

theorem le_whpErr_iff (ε : ℝ) (n r Q : ℕ) (c : ℝ) :
    c ≤ whpErr ε n r Q ↔
      ∀ t : ParallelDecisionTree (Fin (2 * n)) Bool,
        t.rounds ≤ r → t.queries ≤ Q → c ≤ detWhpErr ε n t := by
  constructor
  · intro h t hr hq
    exact le_trans h (whpErr_le_detWhpErr ε hr hq)
  · intro h
    unfold whpErr
    refine le_csInf ⟨detWhpErr ε n (.leaf false), .leaf false, by simp, by simp, rfl⟩ ?_
    rintro p ⟨t, hr, hq, rfl⟩
    exact h t hr hq

theorem whpErr_nonneg (ε : ℝ) (n r Q : ℕ) : 0 ≤ whpErr ε n r Q :=
  (le_whpErr_iff ε n r Q 0).mpr fun t _ _ => detWhpErr_nonneg ε n t

theorem whpErr_le_half (ε : ℝ) {n : ℕ} (hn : 0 < n) (r Q : ℕ) :
    whpErr ε n r Q ≤ 1 / 2 := by
  calc whpErr ε n r Q ≤ detWhpErr ε n (.leaf false) :=
        whpErr_le_detWhpErr ε (by simp) (by simp)
    _ = 1 / 2 := detWhpErr_leaf ε hn false

theorem whpErr_zero_rounds (ε : ℝ) {n : ℕ} (hn : 0 < n) (Q : ℕ) :
    whpErr ε n 0 Q = 1 / 2 := by
  apply le_antisymm (whpErr_le_half ε hn 0 Q)
  rw [le_whpErr_iff]
  intro t hr _
  cases t with
  | leaf b => exact (detWhpErr_leaf ε hn b).ge
  | node m qs ch =>
    rw [ParallelDecisionTree.rounds_node] at hr
    omega

theorem whpErr_anti_queries (ε : ℝ) (n r : ℕ) {Q₁ Q₂ : ℕ} (hQ : Q₁ ≤ Q₂) :
    whpErr ε n r Q₂ ≤ whpErr ε n r Q₁ := by
  rw [le_whpErr_iff]
  intro t hr hq
  exact whpErr_le_detWhpErr ε hr (le_trans hq hQ)

/-- Disintegration of `PMF.toOuterMeasure` through `PMF.bind`. -/
theorem toOuterMeasure_bind_eq_tsum {α β : Type*} (p : PMF α) (f : α → PMF β)
    (s : Set β) :
    (p.bind f).toOuterMeasure s = ∑' a, p a * (f a).toOuterMeasure s := by
  rw [toOuterMeasure_eq_tsum_mul_indicator, tsum_bind_mul]
  refine tsum_congr fun a => ?_
  rw [toOuterMeasure_eq_tsum_mul_indicator]

private theorem tsum_finset_sum_ennreal {ι α : Type*} (s : Finset ι)
    (f : ι → α → ℝ≥0∞) :
    (∑ i ∈ s, ∑' a, f i a) = ∑' a, ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, ih, ← tsum_add]
    refine tsum_congr fun a => (Finset.sum_insert (f := fun j => f j a) hi).symm

/-- Easy direction of Yao's lemma: for any randomized PNDT `T` on `WHP_n^U` with rounds `≤ r` and
queries `≤ Q`, there exists a deterministic PNDT `t` with `t.rounds ≤ r`, `t.queries ≤ Q`, and
`detWhpErr ε n t ≤ randWhpErr ε n T`. -/
theorem exists_det_whpErr_le (ε : ℝ) {n r Q : ℕ} (hn : 0 < n)
    (T : RandomizedPDT (Fin (2 * n)) Bool) (hR : T.RoundsLe r) (hQ : T.QueriesLe Q) :
    ∃ t : ParallelDecisionTree (Fin (2 * n)) Bool,
      t.rounds ≤ r ∧ t.queries ≤ Q ∧ detWhpErr ε n t ≤ randWhpErr ε n T := by
  classical
  by_contra hnone
  push Not at hnone
  let e : ParallelDecisionTree (Fin (2 * n)) Bool → Fin (2 * n) → ℝ≥0∞ :=
    fun t k => (t.evalRandom ε (whpInput n k)).toOuterMeasure {b | b ≠ whpTarget n k}
  let S : ParallelDecisionTree (Fin (2 * n)) Bool → ℝ≥0∞ :=
    fun t => ∑ k : Fin (2 * n), e t k
  let M : ℝ≥0∞ :=
    ∑ k : Fin (2 * n), (T.evalRandom ε (whpInput n k)).toOuterMeasure {b | b ≠ whpTarget n k}
  have hS_ne_top : ∀ t, S t ≠ ⊤ := fun t =>
    ENNReal.sum_ne_top.mpr fun k _ => toOuterMeasure_ne_top _ _
  have hM_ne_top : M ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun k _ => toOuterMeasure_ne_top _ _
  have hM_eq : M = ∑' t, T t * S t := by
    have h1 : ∀ k : Fin (2 * n),
        (T.evalRandom ε (whpInput n k)).toOuterMeasure {b | b ≠ whpTarget n k} =
          ∑' t, T t * e t k := fun k =>
      toOuterMeasure_bind_eq_tsum T (fun t => t.evalRandom ε (whpInput n k)) _
    simp only [M, S]
    simp_rw [h1, Finset.mul_sum]
    exact tsum_finset_sum_ennreal Finset.univ (fun k t => T t * e t k)
  have hlt_supp : ∀ t ∈ T.support, M < S t := by
    intro t ht
    have hgt : randWhpErr ε n T < detWhpErr ε n t := hnone t (hR t ht) (hQ t ht)
    have h2n : (0 : ℝ) < (2 * n : ℝ) := by positivity
    unfold randWhpErr detWhpErr at hgt
    simp_rw [RandomizedPDT.errorProbRandom_eq_of_evalRandom rfl] at hgt
    rw [div_lt_div_iff_of_pos_right h2n] at hgt
    have hM_toReal : M.toReal =
        ∑ k : Fin (2 * n),
          ((T.evalRandom ε (whpInput n k)).toOuterMeasure {b | b ≠ whpTarget n k}).toReal :=
      ENNReal.toReal_sum fun k _ => toOuterMeasure_ne_top _ _
    have hS_toReal : (S t).toReal = ∑ k : Fin (2 * n), (e t k).toReal :=
      ENNReal.toReal_sum fun k _ => toOuterMeasure_ne_top _ _
    rw [← hM_toReal, ← hS_toReal] at hgt
    exact (ENNReal.toReal_lt_toReal hM_ne_top (hS_ne_top t)).mp hgt
  obtain ⟨t₀, ht₀⟩ := T.support_nonempty
  have hTt₀_ne0 : T t₀ ≠ 0 := by simpa [PMF.support] using ht₀
  have hTt₀_ntop : T t₀ ≠ ⊤ := PMF.apply_ne_top T t₀
  have hM_mul : M = ∑' t, T t * M := by
    rw [ENNReal.tsum_mul_right, T.tsum_coe, one_mul]
  have hsplit_M : ∑' t, T t * M =
      T t₀ * M + ∑' t, if t = t₀ then 0 else T t * M :=
    tsum_eq_add_tsum_ite t₀
  have hsplit_S : ∑' t, T t * S t =
      T t₀ * S t₀ + ∑' t, if t = t₀ then 0 else T t * S t :=
    tsum_eq_add_tsum_ite t₀
  have hlt_head : T t₀ * M < T t₀ * S t₀ := by
    rw [mul_comm (T t₀) M, mul_comm (T t₀) (S t₀)]
    exact ENNReal.mul_lt_mul_left hTt₀_ne0 hTt₀_ntop (hlt_supp t₀ ht₀)
  have hle_tail :
      (∑' t, if t = t₀ then 0 else T t * M) ≤ ∑' t, if t = t₀ then 0 else T t * S t := by
    refine CompleteLattice.summable.tsum_le_tsum (fun t => ?_) CompleteLattice.summable
    split_ifs with h
    · exact le_rfl
    · by_cases ht : t ∈ T.support
      · exact mul_le_mul_of_nonneg_left (hlt_supp t ht).le zero_le
      · have h0 : T t = 0 := by
          by_contra hne
          exact ht (by simpa [PMF.support] using hne)
        simp [h0]
  have htail_ne_top : (∑' t, if t = t₀ then 0 else T t * M) ≠ ⊤ := by
    have hle : (∑' t, if t = t₀ then 0 else T t * M) ≤ M := by
      have hMeq : M = T t₀ * M + ∑' t, if t = t₀ then 0 else T t * M := hM_mul.trans hsplit_M
      exact le_add_self.trans_eq hMeq.symm
    exact ne_top_of_le_ne_top hM_ne_top hle
  have hstrict : M < M := by
    calc M = T t₀ * M + ∑' t, if t = t₀ then 0 else T t * M := hM_mul.trans hsplit_M
      _ < T t₀ * S t₀ + ∑' t, if t = t₀ then 0 else T t * S t :=
          ENNReal.add_lt_add_of_lt_of_le htail_ne_top hlt_head hle_tail
      _ = M := (hM_eq.trans hsplit_S).symm
  exact lt_irrefl M hstrict

/-! ### Lemma 4.2: Reduction from `WHP_n` to `OR_n` -/

/-- **Lemma 4.2**: any `Q`-query, `r`-round randomized PNDT computing `OR_n` with error at most `δ`
yields a `Q`-query, `r`-round randomized PNDT solving `WHP_n` with worst-case error at most `δ`
(and strictly `< δ` if the `OR_n` tree has error `< δ`). -/
theorem lemma_4_2_or_to_whp {ε δ : ℝ} {n r Q : ℕ}
    (T : RandomizedPDT (Fin n) Bool) (hR : T.RoundsLe r) (hQ : T.QueriesLe Q) :
    let emb : Fin n → Fin (2 * n) := fun i => ⟨n + i.val, by omega⟩
    let T' : RandomizedPDT (Fin (2 * n)) Bool := T.map (fun t => t.mapQueries emb)
    T'.RoundsLe r ∧ T'.QueriesLe Q ∧
      (∀ k : Fin (2 * n),
        T'.errorProbRandom ε (whpInput n k) (whpTarget n k) =
          T.errorProbRandom ε (whpInput n k ∘ emb) (orFn n (whpInput n k ∘ emb))) ∧
      (T.ComputesRandomLe ε δ (orFn n) →
        ∀ k : Fin (2 * n), T'.errorProbRandom ε (whpInput n k) (whpTarget n k) ≤ δ) ∧
      (T.ComputesRandomLt ε δ (orFn n) →
        ∀ k : Fin (2 * n), T'.errorProbRandom ε (whpInput n k) (whpTarget n k) < δ) := by
  intro emb T'
  have hR' : T'.RoundsLe r := by
    intro t' ht'
    rcases (PMF.mem_support_map_iff _ _ _).mp ht' with ⟨t, ht, rfl⟩
    simpa [ParallelDecisionTree.rounds_mapQueries] using hR t ht
  have hQ' : T'.QueriesLe Q := by
    intro t' ht'
    rcases (PMF.mem_support_map_iff _ _ _).mp ht' with ⟨t, ht, rfl⟩
    simpa [ParallelDecisionTree.queries_mapQueries] using hQ t ht
  have herr : ∀ k : Fin (2 * n),
      T'.errorProbRandom ε (whpInput n k) (whpTarget n k) =
        T.errorProbRandom ε (whpInput n k ∘ emb) (orFn n (whpInput n k ∘ emb)) := by
    intro k
    have hor : orFn n (whpInput n k ∘ emb) = whpTarget n k := orFn_comp_whpInput n k
    have hdist : T'.evalRandom ε (whpInput n k) = T.evalRandom ε (whpInput n k ∘ emb) :=
      RandomizedPDT.evalRandom_mapQueries ε T emb (whpInput n k)
    exact RandomizedPDT.errorProbRandom_congr hdist hor.symm
  refine ⟨hR', hQ', herr, ?_, ?_⟩
  · intro hle k
    rw [herr k]
    exact hle (whpInput n k ∘ emb)
  · intro hlt k
    rw [herr k]
    exact hlt (whpInput n k ∘ emb)

/-! ### Product Distribution Marginals and Variance Helpers -/

/-- Noisy bit PMF for a fixed true bit `b` with flip probability `ε`. -/
@[expose] noncomputable def bitPMF (b : Bool) (ε : ℝ) : PMF Bool :=
  (bernoulliPMF ε).map (xor b)

theorem bitPMF_false (ε : ℝ) : bitPMF false ε = bernoulliPMF ε := by
  simp only [bitPMF]
  have h : (xor false : Bool → Bool) = id := by funext c; simp
  rw [h, PMF.map_id]

theorem bitPMF_true_apply_toReal {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (c : Bool) :
    (bitPMF true ε c).toReal = if c then 1 - ε else ε := by
  rw [bitPMF, PMF.map_apply, tsum_fintype]
  cases c
  · simp [bernoulliPMF_apply_true hε0 hε1]
  · simp [bernoulliPMF_apply_false hε0 hε1]

/-- Complement-filter cardinality partition over a finite type. -/
theorem card_filter_add_card_filter_not {α : Type*} [Fintype α]
    (p : α → Prop) [DecidablePred p] :
    (Finset.univ.filter p).card + (Finset.univ.filter fun a => ¬ p a).card = Fintype.card α := by
  classical
  have hdisj : Disjoint (Finset.univ.filter p) (Finset.univ.filter fun a => ¬ p a) := by
    rw [Finset.disjoint_filter]
    intro _ _ h1 h2
    exact h2 h1
  have hunion : (Finset.univ.filter p) ∪ (Finset.univ.filter fun a => ¬ p a) = Finset.univ := by
    ext a
    simp [em]
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]

/-- Marginalizing a product `PMF` along an injective embedding `e : ι₁ ↪ ι₂` yields the product
of the corresponding coordinate `PMF`s. -/
theorem pi_map_comp_emb {ι₁ ι₂ β : Type*} [Fintype ι₁] [Fintype ι₂] [Finite β]
    (p : ι₂ → PMF β) (e : ι₁ ↪ ι₂) :
    (pi p).map (fun f i₁ => f (e i₁)) = pi (fun i₁ => p (e i₁)) := by
  classical
  let _ := Fintype.ofFinite β
  let R : Finset ι₂ := Finset.univ.image e
  let eSplit : (ι₂ → β) ≃ (ι₁ → β) × ({j : ι₂ // j ∉ R} → β) :=
    { toFun := fun f => (fun i₁ => f (e i₁), fun j => f j.1)
      invFun := fun q j =>
        if h : j ∈ R then q.1 (Classical.choose (Finset.mem_image.mp h))
        else q.2 ⟨j, h⟩
      left_inv := fun f => by
        funext j
        by_cases h : j ∈ R
        · simp only [dite_true, h]
          have hspec := (Classical.choose_spec (Finset.mem_image.mp h)).2
          rw [hspec]
        · simp [h]
      right_inv := fun ⟨g, h⟩ => by
        ext i
        · have him : e i ∈ R := Finset.mem_image_of_mem e (Finset.mem_univ i)
          simp only [him, dite_true]
          have hspec := (Classical.choose_spec (Finset.mem_image.mp him)).2
          rw [e.injective hspec]
        · simp [i.2] }
  ext g
  rw [PMF.map_apply, tsum_fintype, pi_apply]
  have hsum :
      (∑ f : ι₂ → β, if g = (fun i₁ => f (e i₁)) then pi p f else 0) =
        ∑ h : {j : ι₂ // j ∉ R} → β, pi p (eSplit.symm (g, h)) := by
    rw [← Equiv.sum_comp eSplit.symm, Fintype.sum_prod_type]
    have hinner : ∀ g' : ι₁ → β,
        (∑ h : {j : ι₂ // j ∉ R} → β,
          if g = (fun i₁ => eSplit.symm (g', h) (e i₁)) then pi p (eSplit.symm (g', h)) else 0) =
        if g = g' then ∑ h : {j : ι₂ // j ∉ R} → β, pi p (eSplit.symm (g', h)) else 0 := by
      intro g'
      have harg : ∀ h : {j : ι₂ // j ∉ R} → β,
          (fun i₁ => eSplit.symm (g', h) (e i₁)) = g' := fun h =>
        congrArg Prod.fst (eSplit.right_inv (g', h))
      simp_rw [harg]
      split_ifs <;> simp
    simp_rw [hinner]
    simp
  trans (∑ h : {j : ι₂ // j ∉ R} → β, pi p (eSplit.symm (g, h)))
  · exact (Finset.sum_congr rfl fun b _ => by
      by_cases h : g = fun i₁ => b (e i₁) <;> simp [h]).trans hsum
  have hprod : ∀ h : {j : ι₂ // j ∉ R} → β,
      pi p (eSplit.symm (g, h)) =
        (∏ i₁ : ι₁, p (e i₁) (g i₁)) *
          ∏ j : {j : ι₂ // j ∉ R}, p j.1 (h j) := by
    intro h
    rw [pi_apply, ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : ι₂ => j ∈ R)]
    congr 1
    · have hfilt : Finset.univ.filter (fun j : ι₂ => j ∈ R) = R := by
        ext j; simp
      rw [hfilt, Finset.prod_image (fun a _ b _ hab => e.injective hab)]
      refine Finset.prod_congr rfl fun i₁ _ => ?_
      have hi₁ : eSplit.symm (g, h) (e i₁) = g i₁ :=
        congrFun (congrArg Prod.fst (eSplit.right_inv (g, h))) i₁
      rw [hi₁]
    · refine Finset.prod_bij (fun j hj => ⟨j, (Finset.mem_filter.mp hj).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ heq => congrArg Subtype.val heq)
        (fun j _ => ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, Subtype.ext rfl⟩)
        (fun j hj => by
          have hj' : j ∉ R := (Finset.mem_filter.mp hj).2
          have hval : eSplit.symm (g, h) j = h ⟨j, hj'⟩ :=
            congrFun (congrArg Prod.snd (eSplit.right_inv (g, h))) ⟨j, hj'⟩
          rw [hval])
  simp_rw [hprod, ← Finset.mul_sum]
  have hone : (∑ h : {j : ι₂ // j ∉ R} → β, ∏ j : {j : ι₂ // j ∉ R}, p j.1 (h j)) = 1 := by
    rw [← Fintype.prod_sum]
    refine Finset.prod_eq_one fun j _ => ?_
    have hts := (p j.1).tsum_coe
    rwa [tsum_fintype] at hts
  rw [hone, mul_one]

/-- Expectation of a product of two distinct-coordinate functions under a product `PMF` factors. -/
theorem sum_pi_mul_two_eval {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] (p : ∀ i, PMF (α i))
    {i j : ι} (hij : i ≠ j) (f : α i → ℝ) (g : α j → ℝ) :
    (∑ x : ∀ k, α k, (pi p x).toReal * (f (x i) * g (x j))) =
      (∑ a : α i, (p i a).toReal * f a) * (∑ b : α j, (p j b).toReal * g b) := by
  have hbind := pi_bind_update p i
  conv_lhs => rw [← hbind]
  rw [sum_bind_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [mul_assoc]
  congr 1
  have hinner :
      (∑ x : ∀ k, α k,
          (pi (Function.update p i (PMF.pure v)) x).toReal * (f (x i) * g (x j))) =
        f v * ∑ x : ∀ k, α k,
          (pi (Function.update p i (PMF.pure v)) x).toReal * g (x j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hxi : x i = v
    · rw [hxi]; ring
    · have hzero : pi (Function.update p i (PMF.pure v)) x = 0 := by
        rw [pi_apply]
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        simp [Function.update_self, PMF.pure_apply, hxi]
      simp [hzero]
  rw [hinner, sum_pi_mul_eval, Function.update_of_ne hij.symm]

/-- Variance identity for a sum of independent coordinate functions under a product `PMF`. -/
theorem sum_pi_sq_sum_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] (p : ∀ i, PMF (α i))
    (S : Finset ι) (f : ∀ i, α i → ℝ) (m : ι → ℝ)
    (hm : ∀ i ∈ S, ∑ a : α i, (p i a).toReal * f i a = m i) :
    (∑ x : ∀ k, α k, (pi p x).toReal * (∑ i ∈ S, (f i (x i) - m i)) ^ 2) =
      ∑ i ∈ S, ∑ a : α i, (p i a).toReal * (f i a - m i) ^ 2 := by
  have hzero : ∀ i ∈ S, ∑ a : α i, (p i a).toReal * (f i a - m i) = 0 := by
    intro i hi
    have h1 : (∑ a : α i, (p i a).toReal * (f i a - m i)) =
        (∑ a : α i, (p i a).toReal * f i a) - m i * (∑ a : α i, (p i a).toReal) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun a _ => mul_comm _ _
    have hsum1 : ∑ a : α i, (p i a).toReal = 1 := by
      have hts := (p i).tsum_coe
      rw [tsum_fintype] at hts
      rw [← ENNReal.toReal_sum (fun a _ => PMF.apply_ne_top (p i) a), hts, ENNReal.toReal_one]
    rw [h1, hm i hi, hsum1, mul_one, sub_self]
  have hsq : ∀ x : ∀ k, α k,
      (pi p x).toReal * (∑ i ∈ S, (f i (x i) - m i)) ^ 2 =
        ∑ i ∈ S, ∑ j ∈ S, (pi p x).toReal * ((f i (x i) - m i) * (f j (x j) - m j)) := by
    intro x
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
  simp_rw [hsq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_single i]
  · simp_rw [← sq]
    exact sum_pi_mul_eval p i (fun a => (f i a - m i) ^ 2)
  · intro j hj hji
    rw [sum_pi_mul_two_eval p hji.symm (fun a => f i a - m i) (fun b => f j b - m j),
      hzero i hi, zero_mul]
  · intro hni; exact absurd hi hni

/-! ### Top-`k` Subset Extraction and Deterministic Subtree Restriction -/

/-- Any finite set `S` admits a subset `B ⊆ S` of cardinality `k ≤ S.card` consisting of `k`
elements with largest `f`-values. -/
theorem exists_top_subset {α : Type*} [DecidableEq α] (S : Finset α) (f : α → ℕ) :
    ∀ k ≤ S.card, ∃ B ⊆ S, B.card = k ∧ ∀ i ∈ S \ B, ∀ h ∈ B, f i ≤ f h
  | 0, _ =>
    ⟨∅, Finset.empty_subset S, Finset.card_empty, fun _ _ _ h => absurd h (Finset.notMem_empty _)⟩
  | k + 1, hk => by
    obtain ⟨B, hBS, hBcard, hBtop⟩ := exists_top_subset S f k (by omega)
    have hdiff_ne : (S \ B).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset hBS]
      omega
    obtain ⟨x, hx_mem, hx_max⟩ := Finset.exists_max_image (S \ B) f hdiff_ne
    have hxS : x ∈ S := (Finset.mem_sdiff.mp hx_mem).1
    have hxB : x ∉ B := (Finset.mem_sdiff.mp hx_mem).2
    refine ⟨insert x B, Finset.insert_subset_iff.mpr ⟨hxS, hBS⟩, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hxB, hBcard]
    · intro i hi h hh
      have hiS : i ∈ S := (Finset.mem_sdiff.mp hi).1
      have hiB' : i ∉ insert x B := (Finset.mem_sdiff.mp hi).2
      have hiB : i ∉ B := fun h' => hiB' (Finset.mem_insert_of_mem h')
      rcases Finset.mem_insert.mp hh with rfl | hhB
      · exact hx_max i (Finset.mem_sdiff.mpr ⟨hiS, hiB⟩)
      · exact hBtop i (Finset.mem_sdiff.mpr ⟨hiS, hiB⟩) h hhB

/-- Embed `Fin (2 * n')` into `Fin (2 * n)` using `f₁` on the first half and `f₂` on the second. -/
private def combineEmb {n n' : ℕ} (f₁ f₂ : Fin n' ↪ Fin (2 * n))
    (j : Fin (2 * n')) : Fin (2 * n) :=
  if h : j.val < n' then f₁ ⟨j.val, h⟩ else f₂ ⟨j.val - n', by omega⟩

/-- Deterministic restriction of a tree `t` on `Fin (2 * n)` to `Fin (2 * n')`, substituting
fixed noise values `ξ` for all queries outside `range f₁ ∪ range f₂`. -/
private noncomputable def restrictDetTree {n n' : ℕ} (f₁ f₂ : Fin n' ↪ Fin (2 * n)) :
    (t : ParallelDecisionTree (Fin (2 * n)) Bool) → (t.Site → Bool) →
      ParallelDecisionTree (Fin (2 * n')) Bool
  | .leaf b, _ => .leaf b
  | .node m qs ch, ξ => by
    classical
    let inSet : Finset (Fin m) :=
      Finset.univ.filter fun u => qs u ∈ Set.range f₁ ∨ qs u ∈ Set.range f₂
    let eIn : Fin inSet.card ≃o inSet := inSet.orderIsoOfFin rfl
    let qsIn : Fin inSet.card → Fin (2 * n') := fun v =>
      let q := qs (eIn v).1
      if h₁ : q ∈ Set.range f₁ then
        ⟨(Classical.choose h₁).val, by omega⟩
      else if h₂ : q ∈ Set.range f₂ then
        ⟨n' + (Classical.choose h₂).val, by omega⟩
      else
        ⟨0, by
          have hv := (Finset.mem_filter.mp (eIn v).2).2
          rcases hv with h1 | h2
          · exact absurd h1 h₁
          · exact absurd h2 h₂⟩
    exact .node inSet.card qsIn fun ans_in =>
      let ans : Fin m → Bool := fun u =>
        if hu : u ∈ inSet then ans_in (eIn.symm ⟨u, hu⟩) else ξ (.inl u)
      restrictDetTree f₁ f₂ (ch ans) (fun s => ξ (.inr ⟨ans, s⟩))

private theorem restrictDetTree_rounds_queries {n n' : ℕ} (f₁ f₂ : Fin n' ↪ Fin (2 * n)) :
    ∀ (t : ParallelDecisionTree (Fin (2 * n)) Bool) (ξ : t.Site → Bool),
      (restrictDetTree f₁ f₂ t ξ).rounds ≤ t.rounds ∧
      (restrictDetTree f₁ f₂ t ξ).queries ≤ t.queries
  | .leaf _, _ => ⟨by simp [restrictDetTree], by simp [restrictDetTree]⟩
  | .node m qs ch, ξ => by
    classical
    let inSet : Finset (Fin m) :=
      Finset.univ.filter fun u => qs u ∈ Set.range f₁ ∨ qs u ∈ Set.range f₂
    let eIn : Fin inSet.card ≃o inSet := inSet.orderIsoOfFin rfl
    let ansOf : (Fin inSet.card → Bool) → (Fin m → Bool) := fun ans_in u =>
      if hu : u ∈ inSet then ans_in (eIn.symm ⟨u, hu⟩) else ξ (.inl u)
    have hcard : inSet.card ≤ m := by
      calc inSet.card ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_filter_le _ _
        _ = m := by simp
    refine ⟨?_, ?_⟩
    · dsimp only [restrictDetTree]
      have hsub : ∀ ans_in : Fin inSet.card → Bool,
          (restrictDetTree f₁ f₂ (ch (ansOf ans_in)) (fun s => ξ (.inr ⟨ansOf ans_in, s⟩))).rounds ≤
            Finset.univ.sup (fun ans => (ch ans).rounds) := fun ans_in =>
        le_trans (restrictDetTree_rounds_queries f₁ f₂ (ch (ansOf ans_in)) _).1
          (Finset.le_sup (f := fun ans => (ch ans).rounds) (Finset.mem_univ (ansOf ans_in)))
      conv_rhs => rw [ParallelDecisionTree.rounds_node]
      exact le_trans (ParallelDecisionTree.rounds_node_le hsub) (by omega)
    · dsimp only [restrictDetTree]
      have hsub : ∀ ans_in : Fin inSet.card → Bool,
          (restrictDetTree f₁ f₂ (ch (ansOf ans_in))
            (fun s => ξ (.inr ⟨ansOf ans_in, s⟩))).queries ≤
            Finset.univ.sup (fun ans => (ch ans).queries) := fun ans_in =>
        le_trans (restrictDetTree_rounds_queries f₁ f₂ (ch (ansOf ans_in)) _).2
          (Finset.le_sup (f := fun ans => (ch ans).queries) (Finset.mem_univ (ansOf ans_in)))
      conv_rhs => rw [ParallelDecisionTree.queries_node]
      exact le_trans (ParallelDecisionTree.queries_node_le hsub) (Nat.add_le_add_right hcard _)

/-- Randomized restriction obtained by sampling `ξ ~ randomDist t.Site ε` and applying
`restrictDetTree`. -/
private noncomputable def restrictRandTree {n n' : ℕ} (ε : ℝ) (f₁ f₂ : Fin n' ↪ Fin (2 * n))
    (t : ParallelDecisionTree (Fin (2 * n)) Bool) : RandomizedPDT (Fin (2 * n')) Bool :=
  (randomDist t.Site ε).map (restrictDetTree f₁ f₂ t)

private theorem restrictRandTree_rounds_queries {n n' : ℕ} (ε : ℝ)
    (f₁ f₂ : Fin n' ↪ Fin (2 * n)) (t : ParallelDecisionTree (Fin (2 * n)) Bool) :
    (restrictRandTree ε f₁ f₂ t).RoundsLe t.rounds ∧
      (restrictRandTree ε f₁ f₂ t).QueriesLe t.queries := by
  refine ⟨?_, ?_⟩ <;> intro t' ht' <;>
    rcases (PMF.mem_support_map_iff _ _ _).mp ht' with ⟨ξ, _, rfl⟩
  · exact (restrictDetTree_rounds_queries f₁ f₂ t ξ).1
  · exact (restrictDetTree_rounds_queries f₁ f₂ t ξ).2

private theorem restrictRandTree_evalRandom {n n' : ℕ} (ε : ℝ)
    {f₁ f₂ : Fin n' ↪ Fin (2 * n)} (hdisj : Disjoint (Set.range f₁) (Set.range f₂))
    (t : ParallelDecisionTree (Fin (2 * n)) Bool) (j : Fin (2 * n')) :
    (restrictRandTree ε f₁ f₂ t).evalRandom ε (whpInput n' j) =
      t.evalRandom ε (whpInput n (combineEmb f₁ f₂ j)) := by
  induction t with
  | leaf b =>
    rw [restrictRandTree, RandomizedPDT.evalRandom_map]
    simp [restrictDetTree, ParallelDecisionTree.evalRandom_leaf, PMF.bind_const]
  | node m qs ch ih =>
    classical
    let inSet : Finset (Fin m) :=
      Finset.univ.filter fun u => qs u ∈ Set.range f₁ ∨ qs u ∈ Set.range f₂
    let outSet : Finset (Fin m) :=
      Finset.univ.filter fun u => ¬ (qs u ∈ Set.range f₁ ∨ qs u ∈ Set.range f₂)
    let eIn : Fin inSet.card ≃o inSet := inSet.orderIsoOfFin rfl
    let qsIn : Fin inSet.card → Fin (2 * n') := fun v =>
      let q := qs (eIn v).1
      if h₁ : q ∈ Set.range f₁ then
        ⟨(Classical.choose h₁).val, by omega⟩
      else if h₂ : q ∈ Set.range f₂ then
        ⟨n' + (Classical.choose h₂).val, by omega⟩
      else
        ⟨0, by
          have hv := (Finset.mem_filter.mp (eIn v).2).2
          rcases hv with h1 | h2
          · exact absurd h1 h₁
          · exact absurd h2 h₂⟩
    have hbit_in : ∀ v : Fin inSet.card,
        whpInput n' j (qsIn v) = whpInput n (combineEmb f₁ f₂ j) (qs (eIn v).1) := by
      intro v
      have hv := (Finset.mem_filter.mp (eIn v).2).2
      rw [whpInput_eq_iff_eq]
      simp only [qsIn, combineEmb]
      by_cases h₁ : qs (eIn v).1 ∈ Set.range f₁
      · simp only [h₁, dite_true]
        have hspec := Classical.choose_spec h₁
        split_ifs with hj
        · constructor
          · intro heq
            have hv1 : (Classical.choose h₁).val = j.val :=
              congrArg (Fin.val (n := 2 * n')) heq
            have hce : Classical.choose h₁ = ⟨j.val, hj⟩ := Fin.ext hv1
            rw [← hspec, hce]
          · intro heq
            rw [← hspec] at heq
            have hv1 : (Classical.choose h₁).val = j.val :=
              congrArg (Fin.val (n := n')) (f₁.injective heq)
            exact Fin.ext hv1
        · constructor
          · intro heq
            have hv1 := congrArg (Fin.val (n := 2 * n')) heq
            dsimp only at hv1
            omega
          · intro heq
            exact absurd h₁ (Set.disjoint_right.mp hdisj ⟨⟨j.val - n', by omega⟩, heq.symm⟩)
      · have h₂ : qs (eIn v).1 ∈ Set.range f₂ := hv.resolve_left h₁
        simp only [h₁, h₂, dite_false, dite_true]
        have hspec := Classical.choose_spec h₂
        split_ifs with hj
        · constructor
          · intro heq
            have hv2 := congrArg (Fin.val (n := 2 * n')) heq
            dsimp only at hv2
            omega
          · intro heq
            exact absurd h₂ (Set.disjoint_left.mp hdisj ⟨⟨j.val, hj⟩, heq.symm⟩)
        · constructor
          · intro heq
            have hv2 : n' + (Classical.choose h₂).val = j.val :=
              congrArg (Fin.val (n := 2 * n')) heq
            have hce : Classical.choose h₂ = ⟨j.val - n', by omega⟩ :=
              Fin.ext (by dsimp only; omega)
            rw [← hspec, hce]
          · intro heq
            rw [← hspec] at heq
            have hce : (Classical.choose h₂).val = j.val - n' :=
              congrArg (Fin.val (n := n')) (f₂.injective heq)
            exact Fin.ext (by dsimp only; omega)
    have hbit_out : ∀ u : Fin m, u ∉ inSet →
        whpInput n (combineEmb f₁ f₂ j) (qs u) = false := by
      intro u hu
      simp only [inSet, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      rw [whpInput_eq_false_iff]
      intro heq
      apply hu
      rw [heq]
      unfold combineEmb
      split_ifs with hj
      · left; exact ⟨⟨j.val, hj⟩, rfl⟩
      · right; exact ⟨⟨j.val - n', by omega⟩, rfl⟩
    let eSum : ((ParallelDecisionTree.node m qs ch).Site → Bool) ≃
        (Fin m → Bool) × ((ans : Fin m → Bool) → (ch ans).Site → Bool) :=
      { toFun := fun ξ => (fun u => ξ (.inl u), fun ans s => ξ (.inr ⟨ans, s⟩))
        invFun := fun p => fun
          | .inl u => p.1 u
          | .inr ⟨ans, s⟩ => p.2 ans s
        left_inv := fun ξ => by funext s; cases s <;> rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    have hsplitSite :
        randomDist (ParallelDecisionTree.node m qs ch).Site ε =
          (randomDist (Fin m) ε).bind fun ξ₀ =>
            (pi fun ans : Fin m → Bool => randomDist (ch ans).Site ε).map
              fun ξ₁ => eSum.symm (ξ₀, ξ₁) := by
      ext ξ
      rw [PMF.bind_apply, tsum_fintype, Finset.sum_eq_single (fun u => ξ (.inl u))]
      · rw [PMF.map_apply, tsum_fintype,
          Finset.sum_eq_single (fun ans s => ξ (.inr ⟨ans, s⟩))]
        · have heq : ξ = eSum.symm (fun u => ξ (.inl u), fun ans s => ξ (.inr ⟨ans, s⟩)) :=
            (eSum.left_inv ξ).symm
          rw [ite_eq_left heq, randomDist_apply, randomDist_apply, pi_apply]
          simp_rw [randomDist_apply]
          have hprod :
              (∏ s : (ParallelDecisionTree.node m qs ch).Site, bernoulliPMF ε (ξ s)) =
              (∏ u : Fin m, bernoulliPMF ε (ξ (.inl u))) *
              (∏ ans : Fin m → Bool, ∏ s : (ch ans).Site,
                bernoulliPMF ε (ξ (.inr ⟨ans, s⟩))) := by
            let eT : (ParallelDecisionTree.node m qs ch).Site ≃
                Fin m ⊕ (Σ ans : Fin m → Bool, (ch ans).Site) := Equiv.refl _
            rw [Fintype.prod_equiv eT (fun s => bernoulliPMF ε (ξ s))
              (fun s => bernoulliPMF ε (ξ (eT.symm s))) (fun _ => rfl),
              Fintype.prod_sum_type, Fintype.prod_sigma]
            rfl
          exact hprod
        · intro ξ₁ _ hne
          have hne' : ξ ≠ eSum.symm (fun u => ξ (.inl u), ξ₁) := by
            intro heq
            apply hne
            have := congrArg (Prod.snd ∘ eSum) heq
            simpa [eSum] using this.symm
          exact ite_eq_right hne'
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro ξ₀ _ hne
        rw [PMF.map_apply, tsum_fintype]
        refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun ξ₁ _ => ?_)
        have hne' : ξ ≠ eSum.symm (ξ₀, ξ₁) := by
          intro heq
          apply hne
          have := congrArg (Prod.fst ∘ eSum) heq
          simpa [eSum] using this.symm
        exact ite_eq_right hne'
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [restrictRandTree, RandomizedPDT.evalRandom_map, hsplitSite, PMF.bind_bind]
    have hstep : ∀ ξ₀ : Fin m → Bool,
        (((pi fun ans : Fin m → Bool => randomDist (ch ans).Site ε).map
            fun ξ₁ => eSum.symm (ξ₀, ξ₁)).bind
          fun ξ => (restrictDetTree f₁ f₂ (.node m qs ch) ξ).evalRandom ε (whpInput n' j)) =
        (randomDist (Fin inSet.card) ε).bind fun η_in =>
          let ans : Fin m → Bool := fun u =>
            if hu : u ∈ inSet then
              xor (whpInput n' j (qsIn (eIn.symm ⟨u, hu⟩))) (η_in (eIn.symm ⟨u, hu⟩))
            else ξ₀ u
          (ch ans).evalRandom ε (whpInput n (combineEmb f₁ f₂ j)) := by
      intro ξ₀
      rw [PMF.bind_map]
      dsimp only [Function.comp_def]
      have hcomm :
          ((pi fun ans : Fin m → Bool => randomDist (ch ans).Site ε).bind fun ξ₁ =>
            (restrictDetTree f₁ f₂ (.node m qs ch) (eSum.symm (ξ₀, ξ₁))).evalRandom ε
              (whpInput n' j)) =
          ((randomDist (Fin inSet.card) ε).bind fun η_in =>
            let ans : Fin m → Bool := fun u =>
              if hu : u ∈ inSet then
                xor (whpInput n' j (qsIn (eIn.symm ⟨u, hu⟩))) (η_in (eIn.symm ⟨u, hu⟩))
              else ξ₀ u
            (pi fun a : Fin m → Bool => randomDist (ch a).Site ε).bind fun ξ₁ =>
              (restrictDetTree f₁ f₂ (ch ans) (ξ₁ ans)).evalRandom ε (whpInput n' j)) := by
        have hrew : ∀ ξ₁ : (a : Fin m → Bool) → (ch a).Site → Bool,
            (restrictDetTree f₁ f₂ (.node m qs ch) (eSum.symm (ξ₀, ξ₁))).evalRandom ε
              (whpInput n' j) =
            (randomDist (Fin inSet.card) ε).bind fun η_in =>
              let ans : Fin m → Bool := fun u =>
                if hu : u ∈ inSet then
                  xor (whpInput n' j (qsIn (eIn.symm ⟨u, hu⟩))) (η_in (eIn.symm ⟨u, hu⟩))
                else ξ₀ u
              (restrictDetTree f₁ f₂ (ch ans) (ξ₁ ans)).evalRandom ε (whpInput n' j) := by
          intro ξ₁
          dsimp only [restrictDetTree, eSum]
          rw [ParallelDecisionTree.evalRandom_node]
          rfl
        simp_rw [hrew]
        exact PMF.bind_comm _ _ _
      rw [hcomm]
      congr 1
      funext η_in
      set ans : Fin m → Bool := fun u =>
        if hu : u ∈ inSet then
          xor (whpInput n' j (qsIn (eIn.symm ⟨u, hu⟩))) (η_in (eIn.symm ⟨u, hu⟩))
        else ξ₀ u
      have hpi :
          ((pi fun a : Fin m → Bool => randomDist (ch a).Site ε).bind fun ξ₁ =>
            (restrictDetTree f₁ f₂ (ch ans) (ξ₁ ans)).evalRandom ε (whpInput n' j)) =
          (((pi fun a : Fin m → Bool => randomDist (ch a).Site ε).map fun ξ₁ => ξ₁ ans).bind
            fun ξ_ch => (restrictDetTree f₁ f₂ (ch ans) ξ_ch).evalRandom ε (whpInput n' j)) := by
        rw [PMF.bind_map]; rfl
      rw [hpi, pi_map_eval]
      have hih := ih ans
      rwa [restrictRandTree, RandomizedPDT.evalRandom_map] at hih
    simp_rw [hstep]
    have hmerge :
        ((randomDist (Fin m) ε).bind fun ξ₀ =>
          (randomDist (Fin inSet.card) ε).map fun η_in =>
            fun u : Fin m => if hu : u ∈ inSet then η_in (eIn.symm ⟨u, hu⟩) else ξ₀ u) =
        randomDist (Fin m) ε := by
      let embOut : outSet ↪ Fin m := ⟨Subtype.val, Subtype.val_injective⟩
      have hmarg_out : (randomDist (Fin m) ε).map (fun ξ₀ (u : outSet) => ξ₀ u.1) =
          randomDist outSet ε := by
        have h1 : randomDist (Fin m) ε = pi (fun _ : Fin m => bernoulliPMF ε) := by
          ext v; rw [randomDist_apply, pi_apply]
        have h2 : randomDist outSet ε = pi (fun _ : outSet => bernoulliPMF ε) := by
          ext v; rw [randomDist_apply, pi_apply]
        rw [h1, h2]
        exact pi_map_comp_emb (fun _ : Fin m => bernoulliPMF ε) embOut
      let combine : (outSet → Bool) → (Fin inSet.card → Bool) → (Fin m → Bool) :=
        fun ξ_out η_in u =>
          if hu : u ∈ inSet then η_in (eIn.symm ⟨u, hu⟩)
          else ξ_out ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, by
            simp only [inSet, Finset.mem_filter, Finset.mem_univ, true_and] at hu; exact hu⟩⟩
      have hrew :
          ((randomDist (Fin m) ε).bind fun ξ₀ =>
            (randomDist (Fin inSet.card) ε).map fun η_in =>
              fun u : Fin m => if hu : u ∈ inSet then η_in (eIn.symm ⟨u, hu⟩) else ξ₀ u) =
          (((randomDist (Fin m) ε).map (fun ξ₀ (u : outSet) => ξ₀ u.1)).bind fun ξ_out =>
            (randomDist (Fin inSet.card) ε).map fun η_in => combine ξ_out η_in) := by
        rw [PMF.bind_map]
        rfl
      rw [hrew, hmarg_out]
      ext η
      rw [PMF.bind_apply, tsum_fintype,
        Finset.sum_eq_single (fun u : outSet => η u.1)]
      · rw [PMF.map_apply, tsum_fintype,
          Finset.sum_eq_single (fun v : Fin inSet.card => η (eIn v).1)]
        · have heq : η = combine (fun u : outSet => η u.1) (fun v => η (eIn v).1) := by
            funext u; simp only [combine]; split_ifs with hu <;> simp
          rw [ite_eq_left heq, randomDist_apply, randomDist_apply, randomDist_apply]
          symm
          rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
            (fun u : Fin m => ¬ (qs u ∈ Set.range f₁ ∨ qs u ∈ Set.range f₂))]
          congr 1
          · exact (Finset.prod_coe_sort outSet (fun u => bernoulliPMF ε (η u))).symm
          · have hcomp : Finset.univ.filter (fun u : Fin m =>
                ¬ ¬ (qs u ∈ Set.range f₁ ∨ qs u ∈ Set.range f₂)) = inSet := by
              ext u
              simp only [inSet, Finset.mem_filter, Finset.mem_univ, true_and, not_not]
            rw [hcomp]
            symm
            refine Finset.prod_bij (fun v _ => (eIn v).1) (fun v _ => (eIn v).2)
              (fun a _ b _ h => eIn.injective (Subtype.ext h))
              (fun u hu => ⟨eIn.symm ⟨u, hu⟩, Finset.mem_univ _, by simp⟩)
              (fun _ _ => rfl)
        · intro η_in _ hne
          have hne' : η ≠ combine (fun u : outSet => η u.1) η_in := by
            intro heq
            apply hne
            funext v
            have := congrFun heq (eIn v).1
            simp only [combine, (eIn v).2, dite_true, eIn.symm_apply_apply] at this
            exact this.symm
          exact ite_eq_right hne'
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro ξ_out _ hne
        rw [PMF.map_apply, tsum_fintype]
        refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun η_in _ => ?_)
        have hne' : η ≠ combine ξ_out η_in := by
          intro heq
          apply hne
          funext u
          have := congrFun heq u.1
          have hnot : u.1 ∉ inSet := by
            simp only [inSet, Finset.mem_filter, Finset.mem_univ, true_and]
            exact (Finset.mem_filter.mp u.2).2
          simp only [combine, hnot, dite_false] at this
          exact this.symm
        exact ite_eq_right hne'
      · intro h; exact absurd (Finset.mem_univ _) h
    conv_rhs => rw [ParallelDecisionTree.evalRandom_node, ← hmerge, PMF.bind_bind]
    congr 1
    funext ξ₀
    rw [PMF.bind_map]
    congr 1
    funext η_in
    have hans_eq :
        (fun u : Fin m =>
          if hu : u ∈ inSet then
            xor (whpInput n' j (qsIn (eIn.symm ⟨u, hu⟩))) (η_in (eIn.symm ⟨u, hu⟩))
          else ξ₀ u) =
        (fun u : Fin m =>
          xor (whpInput n (combineEmb f₁ f₂ j) (qs u))
            (if hu : u ∈ inSet then η_in (eIn.symm ⟨u, hu⟩) else ξ₀ u)) := by
      funext u
      by_cases hu : u ∈ inSet
      · simp only [hu, dite_true, hbit_in, eIn.apply_symm_apply]
      · simp only [hu, dite_false, hbit_out u hu, Bool.false_xor]
    rw [hans_eq]
    rfl

/-- Cyclic-shift reindexing of a sum over `Fin s`. -/
private theorem sum_cyclic_shift {s : ℕ} (hs : 0 < s) (u : ℕ) (hu : u < s) (f : Fin s → ℝ) :
    (∑ a : Fin s, f ⟨(a.val + u) % s, Nat.mod_lt _ hs⟩) = ∑ k : Fin s, f k := by
  refine Fintype.sum_equiv
    { toFun := fun a => ⟨(a.val + u) % s, Nat.mod_lt _ hs⟩
      invFun := fun k => ⟨(k.val + s - u) % s, Nat.mod_lt _ hs⟩
      left_inv := fun a => by
        apply Fin.ext
        dsimp only
        have ha := a.isLt
        by_cases hsum : a.val + u < s
        · rw [Nat.mod_eq_of_lt hsum]
          have h1 : a.val + u + s - u = a.val + s := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt ha]
        · have hsub : (a.val + u) % s = a.val + u - s := by
            have := Nat.mod_eq_sub_mod (by omega : s ≤ a.val + u)
            rw [this, Nat.mod_eq_of_lt (by omega)]
          rw [hsub]
          have h1 : a.val + u - s + s - u = a.val := by omega
          rw [h1, Nat.mod_eq_of_lt ha]
      right_inv := fun k => by
        apply Fin.ext
        dsimp only
        have hk := k.isLt
        by_cases hku : u ≤ k.val
        · have hsub : (k.val + s - u) % s = k.val - u := by
            have h1 : k.val + s - u = (k.val - u) + s := by omega
            rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hsub]
          have h1 : k.val - u + u = k.val := by omega
          rw [h1, Nat.mod_eq_of_lt hk]
        · rw [Nat.mod_eq_of_lt (by omega : k.val + s - u < s)]
          have h1 : k.val + s - u + u = k.val + s := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hk] }
    _ _ (fun _ => rfl)

/-- Cyclic-shift embedding `u ↦ (a + u) % s` is injective on `Fin n'` whenever `n' ≤ s`. -/
private theorem cyclic_shift_inj {s n' : ℕ} (hn' : n' ≤ s) (a : Fin s)
    {u₁ u₂ : Fin n'} (hmod : (a.val + u₁.val) % s = (a.val + u₂.val) % s) : u₁ = u₂ := by
  have hu₁ : u₁.val < s := lt_of_lt_of_le u₁.isLt hn'
  have hu₂ : u₂.val < s := lt_of_lt_of_le u₂.isLt hn'
  apply Fin.ext
  rcases le_total u₁.val u₂.val with hle | hle
  · have hd : s ∣ (a.val + u₂.val) - (a.val + u₁.val) :=
      (Nat.modEq_iff_dvd' (by omega)).mp hmod
    have hdiff : (a.val + u₂.val) - (a.val + u₁.val) = u₂.val - u₁.val := by omega
    rw [hdiff] at hd
    rcases eq_or_ne (u₂.val - u₁.val) 0 with h0 | hne
    · omega
    · have := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hd; omega
  · have hd : s ∣ (a.val + u₁.val) - (a.val + u₂.val) :=
      (Nat.modEq_iff_dvd' (by omega)).mp hmod.symm
    have hdiff : (a.val + u₁.val) - (a.val + u₂.val) = u₁.val - u₂.val := by omega
    rw [hdiff] at hd
    rcases eq_or_ne (u₁.val - u₂.val) 0 with h0 | hne
    · omega
    · have := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hd; omega

/-- Cyclic-shift averaging bound: for any tree `T'` with `rounds ≤ r'` and `queries ≤ Q` and any
subsets `U₁` of the first half and `U₂` of the second half of sizes `s₁, s₂ ≥ n' > 0`, the total
error of `T'` over `U₁ ∪ U₂` is at least `2 * min(s₁, s₂) * whpErr ε n' r' Q`. -/
theorem sum_err_ge_min_whpErr {ε : ℝ} {n n' r' Q : ℕ} (hn' : 0 < n')
    (T' : ParallelDecisionTree (Fin (2 * n)) Bool) (hR : T'.rounds ≤ r') (hQ : T'.queries ≤ Q)
    (U₁ U₂ : Finset (Fin (2 * n)))
    (hU₁ : ∀ i ∈ U₁, i.val < n) (hU₂ : ∀ i ∈ U₂, n ≤ i.val)
    (hs₁ : n' ≤ U₁.card) (hs₂ : n' ≤ U₂.card) :
    2 * (min U₁.card U₂.card : ℝ) * whpErr ε n' r' Q ≤
      (∑ i ∈ U₁, ((T'.evalRandom ε (whpInput n i)).toOuterMeasure
        {b | b ≠ whpTarget n i}).toReal) +
      (∑ i ∈ U₂, ((T'.evalRandom ε (whpInput n i)).toOuterMeasure
        {b | b ≠ whpTarget n i}).toReal) := by
  let s₁ := U₁.card
  let s₂ := U₂.card
  have hs₁_pos : 0 < s₁ := lt_of_lt_of_le hn' hs₁
  have hs₂_pos : 0 < s₂ := lt_of_lt_of_le hn' hs₂
  let e₁ : Fin s₁ ≃o U₁ := U₁.orderIsoOfFin rfl
  let e₂ : Fin s₂ ≃o U₂ := U₂.orderIsoOfFin rfl
  let err : Fin (2 * n) → ℝ := fun i =>
    ((T'.evalRandom ε (whpInput n i)).toOuterMeasure {b | b ≠ whpTarget n i}).toReal
  let f₁ : Fin s₁ → (Fin n' ↪ Fin (2 * n)) := fun a =>
    { toFun := fun u => (e₁ ⟨(a.val + u.val) % s₁, Nat.mod_lt _ hs₁_pos⟩).1
      inj' := fun u₁ u₂ heq =>
        cyclic_shift_inj hs₁ a (congrArg Fin.val (e₁.injective (Subtype.ext heq))) }
  let f₂ : Fin s₂ → (Fin n' ↪ Fin (2 * n)) := fun b =>
    { toFun := fun u => (e₂ ⟨(b.val + u.val) % s₂, Nat.mod_lt _ hs₂_pos⟩).1
      inj' := fun u₁ u₂ heq =>
        cyclic_shift_inj hs₂ b (congrArg Fin.val (e₂.injective (Subtype.ext heq))) }
  have hpair : ∀ (a : Fin s₁) (b : Fin s₂),
      2 * (n' : ℝ) * whpErr ε n' r' Q ≤
        (∑ u : Fin n', err (f₁ a u)) + (∑ u : Fin n', err (f₂ b u)) := by
    intro a b
    have hdisj : Disjoint (Set.range (f₁ a)) (Set.range (f₂ b)) := by
      rw [Set.disjoint_iff]
      rintro x ⟨⟨u₁, hu₁⟩, ⟨u₂, hu₂⟩⟩
      have h1 : x.val < n := hU₁ x (hu₁ ▸ (e₁ _).2)
      have h2 : n ≤ x.val := hU₂ x (hu₂ ▸ (e₂ _).2)
      omega
    let R := restrictRandTree ε (f₁ a) (f₂ b) T'
    have hRR := restrictRandTree_rounds_queries ε (f₁ a) (f₂ b) T'
    have hRle : R.RoundsLe r' := fun t ht => le_trans (hRR.1 t ht) hR
    have hQle : R.QueriesLe Q := fun t ht => le_trans (hRR.2 t ht) hQ
    obtain ⟨t₀, ht₀R, ht₀Q, ht₀err⟩ := exists_det_whpErr_le ε hn' R hRle hQle
    have hle_whp : whpErr ε n' r' Q ≤ randWhpErr ε n' R :=
      le_trans (whpErr_le_detWhpErr ε ht₀R ht₀Q) ht₀err
    have h2n' : (0 : ℝ) < (2 * n' : ℝ) := by positivity
    have hmul : 2 * (n' : ℝ) * whpErr ε n' r' Q ≤
        ∑ j : Fin (2 * n'), R.errorProbRandom ε (whpInput n' j) (whpTarget n' j) := by
      unfold randWhpErr at hle_whp
      rw [le_div_iff₀ h2n'] at hle_whp
      linarith
    have hsum_eq :
        (∑ j : Fin (2 * n'), R.errorProbRandom ε (whpInput n' j) (whpTarget n' j)) =
          (∑ u : Fin n', err (f₁ a u)) + (∑ u : Fin n', err (f₂ b u)) := by
      have hterm : ∀ j : Fin (2 * n'),
          R.errorProbRandom ε (whpInput n' j) (whpTarget n' j) =
            err (combineEmb (f₁ a) (f₂ b) j) := by
        intro j
        dsimp only [err]
        rw [RandomizedPDT.errorProbRandom_eq_of_evalRandom
          (restrictRandTree_evalRandom ε hdisj T' j)]
        have htgt : whpTarget n' j = whpTarget n (combineEmb (f₁ a) (f₂ b) j) := by
          unfold combineEmb
          split_ifs with hj
          · have h1 : (f₁ a ⟨j.val, hj⟩).val < n := hU₁ _ (e₁ _).2
            rw [whpTarget_of_lt hj, whpTarget_of_lt h1]
          · have h2 : n ≤ (f₂ b ⟨j.val - n', by omega⟩).val := hU₂ _ (e₂ _).2
            have hj' : n' ≤ j.val := Nat.le_of_not_lt hj
            rw [whpTarget_of_le hj', whpTarget_of_le h2]
        rw [htgt]
      simp_rw [hterm]
      have hsplit : (∑ j : Fin (2 * n'), err (combineEmb (f₁ a) (f₂ b) j)) =
          (∑ j : Fin (n' + n'), err (combineEmb (f₁ a) (f₂ b) (Fin.cast (by omega) j))) := by
        refine Fintype.sum_equiv (finCongr (by omega)) _ _ fun j => ?_
        simp
      rw [hsplit, Fin.sum_univ_add]
      congr 1
      · refine Finset.sum_congr rfl fun u _ => ?_
        simp only [combineEmb, Fin.val_cast, Fin.val_castAdd, u.isLt, dite_true]
      · refine Finset.sum_congr rfl fun u _ => ?_
        have hnot : ¬ (n' + u.val < n') := by omega
        simp only [combineEmb, Fin.val_cast, Fin.val_natAdd, hnot, dite_false]
        congr 2
        apply Fin.ext
        dsimp only
        omega
    linarith
  have hshift₁ : ∀ u : Fin n', (∑ a : Fin s₁, err (f₁ a u)) = ∑ i ∈ U₁, err i := by
    intro u
    rw [show (∑ a : Fin s₁, err (f₁ a u)) = ∑ k : Fin s₁, err (e₁ k).1 from
      sum_cyclic_shift hs₁_pos u.val (lt_of_lt_of_le u.isLt hs₁) (fun k => err (e₁ k).1)]
    refine Finset.sum_bij (fun k _ => (e₁ k).1) (fun k _ => (e₁ k).2)
      (fun a _ b _ h => e₁.injective (Subtype.ext h))
      (fun i hi => ⟨e₁.symm ⟨i, hi⟩, Finset.mem_univ _, by simp⟩) (fun _ _ => rfl)
  have hshift₂ : ∀ u : Fin n', (∑ b : Fin s₂, err (f₂ b u)) = ∑ i ∈ U₂, err i := by
    intro u
    rw [show (∑ b : Fin s₂, err (f₂ b u)) = ∑ k : Fin s₂, err (e₂ k).1 from
      sum_cyclic_shift hs₂_pos u.val (lt_of_lt_of_le u.isLt hs₂) (fun k => err (e₂ k).1)]
    refine Finset.sum_bij (fun k _ => (e₂ k).1) (fun k _ => (e₂ k).2)
      (fun a _ b _ h => e₂.injective (Subtype.ext h))
      (fun i hi => ⟨e₂.symm ⟨i, hi⟩, Finset.mem_univ _, by simp⟩) (fun _ _ => rfl)
  have htot :
      (s₁ : ℝ) * (s₂ : ℝ) * (2 * (n' : ℝ) * whpErr ε n' r' Q) ≤
        (s₂ : ℝ) * ((n' : ℝ) * ∑ i ∈ U₁, err i) +
        (s₁ : ℝ) * ((n' : ℝ) * ∑ i ∈ U₂, err i) := by
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin s₁ × Fin s₂)))
      fun p _ => hpair p.1 p.2
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_mul, Finset.sum_add_distrib, Fintype.sum_prod_type,
      Fintype.sum_prod_type] at hsum
    have hL1 : (∑ a : Fin s₁, ∑ _b : Fin s₂, ∑ u : Fin n', err (f₁ a u)) =
        (s₂ : ℝ) * ((n' : ℝ) * ∑ i ∈ U₁, err i) := by
      simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      simp_rw [hshift₁]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hL2 : (∑ _a : Fin s₁, ∑ b : Fin s₂, ∑ u : Fin n', err (f₂ b u)) =
        (s₁ : ℝ) * ((n' : ℝ) * ∑ i ∈ U₂, err i) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      congr 1
      rw [Finset.sum_comm]
      simp_rw [hshift₂]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith
  have hs₁_r : (0 : ℝ) < (s₁ : ℝ) := by exact_mod_cast hs₁_pos
  have hs₂_r : (0 : ℝ) < (s₂ : ℝ) := by exact_mod_cast hs₂_pos
  have hn'_r : (0 : ℝ) < (n' : ℝ) := by exact_mod_cast hn'
  have hmin_le₁ : (min s₁ s₂ : ℝ) ≤ (s₁ : ℝ) := by exact_mod_cast min_le_left s₁ s₂
  have hmin_le₂ : (min s₁ s₂ : ℝ) ≤ (s₂ : ℝ) := by exact_mod_cast min_le_right s₁ s₂
  have herr_nn₁ : 0 ≤ ∑ i ∈ U₁, err i := Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have herr_nn₂ : 0 ≤ ∑ i ∈ U₂, err i := Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have h1 : (min s₁ s₂ : ℝ) * ((s₁ : ℝ) * (s₂ : ℝ) * (2 * (n' : ℝ) * whpErr ε n' r' Q)) ≤
      (s₁ : ℝ) * (s₂ : ℝ) * (n' : ℝ) * ((∑ i ∈ U₁, err i) + (∑ i ∈ U₂, err i)) := by
    have hmul_min := mul_le_mul_of_nonneg_left htot (by positivity : (0 : ℝ) ≤ (min s₁ s₂ : ℝ))
    have hA : (min s₁ s₂ : ℝ) * ((s₂ : ℝ) * ((n' : ℝ) * ∑ i ∈ U₁, err i)) ≤
        (s₁ : ℝ) * ((s₂ : ℝ) * ((n' : ℝ) * ∑ i ∈ U₁, err i)) :=
      mul_le_mul_of_nonneg_right hmin_le₁ (by positivity)
    have hB : (min s₁ s₂ : ℝ) * ((s₁ : ℝ) * ((n' : ℝ) * ∑ i ∈ U₂, err i)) ≤
        (s₂ : ℝ) * ((s₁ : ℝ) * ((n' : ℝ) * ∑ i ∈ U₂, err i)) :=
      mul_le_mul_of_nonneg_right hmin_le₂ (by positivity)
    nlinarith
  have hpos_fac : 0 < (s₁ : ℝ) * (s₂ : ℝ) * (n' : ℝ) := by positivity
  nlinarith

end Papers.toc_v006a006
