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

public import Papers.toc_v006a006.IteratedLog
public import Papers.toc_v006a006.Models
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Union
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# FAST_OR Algorithm and Tradeoff Upper Bounds for OR (Section 3)

This module formalizes Section 3 of Goyal and Saks (*Rounds vs. Queries Tradeoff in Noisy
Computation*, Theory of Computing 6(6), 2010, doi:10.4086/toc.2010.v006a006): the `FAST_OR`
parallel noisy decision tree and **Theorem 3.1**.

For `ε ∈ (0, 1/16)` and `r ≤ log_{1/ε}^*(n) - C(ε)`, `q = ⌈80 * log_{1/ε}^(r)(n)⌉ ≤ n`,
`fastOrTree n r q ε` is a deterministic parallel decision tree outputting a subset `S_R ⊆ Fin n`
that uses at most `r` rounds and at most `q * n` queries, and against every clairvoyant adversary
(hence in all three noise models of Section 2.1):
1. For every `i` with `x i = true`, `Pr[i ∉ S_R] ≤ 1 / 40000`.
2. `Pr[|S_R ∆ A(x)| ≤ |A(x)| / 100] ≥ 99 / 100`, where `A(x) = {i | x i = true}`.

Post-processing `S_R` by nonemptiness (`fastOrBoolTree`) computes `OR_n` with error probability at
most `1 / 100` (in particular `< 1 / 4`) against every clairvoyant adversary.

## Main definitions

* `Papers.toc_v006a006.majorityFilterRound`: one parallel round of majority-vote filtering.
* `Papers.toc_v006a006.fastOrTree`: the `FAST_OR` parallel decision tree outputting `S_R`.
* `Papers.toc_v006a006.fastOrBoolTree`: `FAST_OR` post-processed to compute `OR_n`.

## Main results

* `Papers.toc_v006a006.theorem_3_1_fast_or`: Theorem 3.1 for all three noise models.
* `Papers.toc_v006a006.fastOrBoolTree_computes_or`: `FAST_OR` computes `OR_n` with error
  at most `1 / 100` against any clairvoyant adversary.
-/

public section

namespace Papers.toc_v006a006

open Cslib.Probability.PMF

/-! ### Parameters of `FAST_OR` -/

/-- Base `β = (1 / ε) ^ (1 / 8)` for `FAST_OR`. -/
noncomputable def fastOrBeta (ε : ℝ) : ℝ :=
  (1 / ε) ^ ((1 : ℝ) / 8)

/-- Real-valued tower query count at 0-indexed round `j`: `Tower_β^(j)(⌊q / 2⌋)`. -/
noncomputable def fastOrQReal (ε : ℝ) (q j : ℕ) : ℝ :=
  tower (fastOrBeta ε) j ((q / 2 : ℕ) : ℝ)

/-- Integer number of queries per active variable at 0-indexed round `j`: `⌈fastOrQReal ε q j⌉`. -/
noncomputable def fastOrQNat (ε : ℝ) (q j : ℕ) : ℕ :=
  Nat.ceil (fastOrQReal ε q j)

/-- Shrinking threshold `λ_j = q / (qNat(j + 1) * 2 ^ (j + 2))` after 0-indexed round `j`. -/
noncomputable def fastOrLam (ε : ℝ) (q j : ℕ) : ℝ :=
  (q : ℝ) / ((fastOrQNat ε q (j + 1) : ℝ) * (2 : ℝ) ^ (j + 2))

/-- Upper bound `p_j = (2 * √(ε * (1 - ε))) ^ qNat(j)` on per-variable majority error in round
`j`. -/
noncomputable def fastOrPBound (ε : ℝ) (q j : ℕ) : ℝ :=
  (2 * Real.sqrt (ε * (1 - ε))) ^ (fastOrQNat ε q j)

/-- Majority-vote filter for a single parallel round: queries each element of `S` exactly `m`
times in parallel and retains elements whose strict majority of responses is `true`. -/
@[expose] def majorityFilterRound {n : ℕ} (S : Finset (Fin n)) (m : ℕ) :
    ParallelDecisionTree (Fin n) (Finset (Fin n)) :=
  let e : Fin S.card ≃o S := S.orderIsoOfFin rfl
  let qs : Fin (S.card * m) → Fin n := fun idx => (e (finProdFinEquiv.symm idx).1).1
  .node (S.card * m) qs fun ans =>
    .leaf <| S.filter fun i =>
      if hi : i ∈ S then
        m < 2 * (Finset.univ.filter fun t : Fin m =>
          ans (finProdFinEquiv (e.symm ⟨i, hi⟩, t)) = true).card
      else false

theorem rounds_majorityFilterRound {n : ℕ} (S : Finset (Fin n)) (m : ℕ) :
    (majorityFilterRound S m).rounds = 1 := by
  simp [majorityFilterRound, ParallelDecisionTree.rounds_node]

theorem queries_majorityFilterRound {n : ℕ} (S : Finset (Fin n)) (m : ℕ) :
    (majorityFilterRound S m).queries = S.card * m := by
  simp [majorityFilterRound, ParallelDecisionTree.queries_node]

theorem majorityFilterRound_subset {n : ℕ} (S : Finset (Fin n)) (m : ℕ)
    (x : Fin n → Bool) (η : (majorityFilterRound S m).Site → Bool) :
    (majorityFilterRound S m).evalWithNoise x η ⊆ S := by
  revert η
  dsimp only [majorityFilterRound]
  intro η
  rw [ParallelDecisionTree.evalWithNoise_node, ParallelDecisionTree.evalWithNoise_leaf]
  exact Finset.filter_subset _ S

private theorem mem_majorityFilterRound_evalWithNoise {n : ℕ} (S : Finset (Fin n)) (m : ℕ)
    (x : Fin n → Bool) (η : (majorityFilterRound S m).Site → Bool) {i : Fin n} (hi : i ∈ S) :
    i ∈ (majorityFilterRound S m).evalWithNoise x η ↔
      m < 2 * (Finset.univ.filter fun t : Fin m =>
        xor (x i) (η (Sum.inl (finProdFinEquiv
          ((S.orderIsoOfFin rfl).symm ⟨i, hi⟩, t)))) = true).card := by
  revert η
  dsimp only [majorityFilterRound]
  intro η
  rw [ParallelDecisionTree.evalWithNoise_node, ParallelDecisionTree.evalWithNoise_leaf,
    Finset.mem_filter]
  simp only [hi, true_and, dite_true]
  have hq : ∀ t : Fin m,
      ((S.orderIsoOfFin rfl) (finProdFinEquiv.symm
        (finProdFinEquiv ((S.orderIsoOfFin rfl).symm ⟨i, hi⟩, t))).1).1 = i := fun t => by
    simp
  simp_rw [hq]

/-- Per-element error bound for `majorityFilterRound` under ANY clairvoyant adversary:
if `i ∈ S` and `x i = true`, `Pr[i ∉ S'] ≤ (2 √(ε(1-ε))) ^ m`;
if `i ∈ S` and `x i = false`, `Pr[i ∈ S'] ≤ (2 √(ε(1-ε))) ^ m`. -/
theorem majorityFilterRound_elem_error_le {n : ℕ} (S : Finset (Fin n)) (m : ℕ)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε_half : ε < 1 / 2)
    (x : Fin n → Bool) {μ : PMF ((majorityFilterRound S m).Site → Bool)}
    (hμ : IsClairvoyantDist ε μ) {i : Fin n} (hi : i ∈ S) :
    ((ParallelDecisionTree.evalDist (majorityFilterRound S m) x μ).toOuterMeasure
      {S' | (i ∈ S') ≠ (x i = true)}).toReal ≤ (2 * Real.sqrt (ε * (1 - ε))) ^ m := by
  classical
  let e : Fin S.card ≃o S := S.orderIsoOfFin rfl
  let emb : Fin m ↪ (majorityFilterRound S m).Site :=
    { toFun := fun t => Sum.inl (finProdFinEquiv (e.symm ⟨i, hi⟩, t))
      inj' := fun t₁ t₂ h => by
        have h1 := finProdFinEquiv.injective (Sum.inl.inj h)
        exact (Prod.mk.inj h1).2 }
  let μ_i : PMF (Fin m → Bool) := μ.map (fun η t => η (emb t))
  have hμ_i : IsClairvoyantDist ε μ_i := hμ.map_restrict emb
  have hmaj := clairvoyant_majority_error_le hε0 hε_half hμ_i
  refine le_trans ?_ hmaj
  rw [ParallelDecisionTree.evalDist_eq_map, PMF.toOuterMeasure_map_apply,
    PMF.toOuterMeasure_map_apply]
  refine (ENNReal.toReal_le_toReal (toOuterMeasure_ne_top _ _) (toOuterMeasure_ne_top _ _)).mpr ?_
  refine μ.toOuterMeasure.mono fun η hη => ?_
  simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hη ⊢
  have heval_mem :
      i ∈ (majorityFilterRound S m).evalWithNoise x η ↔
        m < 2 * (Finset.univ.filter fun t : Fin m =>
          xor (x i) (η (emb t)) = true).card :=
    mem_majorityFilterRound_evalWithNoise S m x η hi
  rw [heval_mem] at hη
  cases hxi : x i
  · have hfilt : (Finset.univ.filter fun t : Fin m => xor (x i) (η (emb t)) = true) =
        Finset.univ.filter fun t : Fin m => η (emb t) = true := by
      ext t; simp [hxi]
    rw [hfilt, hxi] at hη
    simp only [Bool.false_eq_true, ne_eq, eq_iff_iff, iff_false, not_not] at hη
    omega
  · have hfilt : (Finset.univ.filter fun t : Fin m => xor (x i) (η (emb t)) = true) =
        Finset.univ.filter fun t : Fin m => (!η (emb t)) = true := by
      ext t; simp [hxi]
    rw [hfilt, hxi] at hη
    simp only [ne_eq, eq_iff_iff, iff_true, not_lt] at hη
    have hcompl :
        (Finset.univ.filter fun t : Fin m => (!η (emb t)) = true).card +
        (Finset.univ.filter fun t : Fin m => η (emb t) = true).card = m := by
      have hdisj : Disjoint
          (Finset.univ.filter fun t : Fin m => (!η (emb t)) = true)
          (Finset.univ.filter fun t : Fin m => η (emb t) = true) := by
        rw [Finset.disjoint_filter]
        intro t _ h1 h2
        rw [h2] at h1
        exact absurd h1 (by decide)
      have hunion :
          (Finset.univ.filter fun t : Fin m => (!η (emb t)) = true) ∪
          (Finset.univ.filter fun t : Fin m => η (emb t) = true) = Finset.univ := by
        ext t
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        cases η (emb t) <;> simp
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    omega

/-- Recursive construction of `FAST_OR` starting at 0-indexed round `j` with `rem` rounds left and
active candidate set `S`. -/
noncomputable def fastOrFrom (n : ℕ) (ε : ℝ) (q : ℕ) :
    ℕ → ℕ → Finset (Fin n) → ParallelDecisionTree (Fin n) (Finset (Fin n))
  | _, 0, S => .leaf S
  | j, rem + 1, S =>
    if S = ∅ then .leaf ∅
    else
      ParallelDecisionTree.bindTree (majorityFilterRound S (fastOrQNat ε q j)) fun S' =>
        if S' = ∅ ∨ fastOrLam ε q j * (S.card : ℝ) ≤ (S'.card : ℝ) then .leaf S'
        else fastOrFrom n ε q (j + 1) rem S'

/-- The `FAST_OR` parallel decision tree for `(n, r, q, ε)`, outputting a subset `S_R ⊆ Fin n`. -/
noncomputable def fastOrTree (n r q : ℕ) (ε : ℝ) :
    ParallelDecisionTree (Fin n) (Finset (Fin n)) :=
  fastOrFrom n ε q 0 r Finset.univ

/-- `FAST_OR` post-processed to compute `OR_n`: outputs `true` iff `S_R` is nonempty. -/
@[expose] noncomputable def fastOrBoolTree (n r q : ℕ) (ε : ℝ) :
    ParallelDecisionTree (Fin n) Bool :=
  (fastOrTree n r q ε).mapOutput (fun S => decide S.Nonempty)

/-! ### Round and Query Bounds for `FAST_OR` -/

theorem rounds_fastOrFrom_le (n : ℕ) (ε : ℝ) (q : ℕ) :
    ∀ (rem j : ℕ) (S : Finset (Fin n)), (fastOrFrom n ε q j rem S).rounds ≤ rem
  | 0, _, _ => by simp [fastOrFrom]
  | rem + 1, j, S => by
    simp only [fastOrFrom]
    split_ifs
    · simp
    · refine le_trans (ParallelDecisionTree.rounds_bindTree_le _ _ (r := rem) fun S' => ?_) ?_
      · split_ifs
        · simp
        · exact rounds_fastOrFrom_le n ε q rem (j + 1) S'
      · rw [rounds_majorityFilterRound]; omega

theorem rounds_fastOrTree_le (n r q : ℕ) (ε : ℝ) :
    (fastOrTree n r q ε).rounds ≤ r :=
  rounds_fastOrFrom_le n ε q r 0 Finset.univ

private theorem fastOrQNat_zero (ε : ℝ) (q : ℕ) : fastOrQNat ε q 0 = q / 2 := by
  simp [fastOrQNat, fastOrQReal]

theorem queries_fastOrFrom_le (n : ℕ) (ε : ℝ) (q : ℕ) (hε_pos : 0 < ε) (hε1 : ε < 1) :
    ∀ (rem j : ℕ) (S : Finset (Fin n)),
      (j = 0 → S.card ≤ n) →
      (1 ≤ j → (S.card : ℝ) < fastOrLam ε q (j - 1) * (n : ℝ)) →
      ((fastOrFrom n ε q j rem S).queries : ℝ) ≤ (q : ℝ) * (n : ℝ) / (2 : ℝ) ^ j
  | 0, j, _, _, _ => by
    simp only [fastOrFrom, ParallelDecisionTree.queries_leaf, Nat.cast_zero]
    positivity
  | rem + 1, j, S, h0, h1 => by
    simp only [fastOrFrom]
    split_ifs with hE
    · simp only [ParallelDecisionTree.queries_leaf, Nat.cast_zero]
      positivity
    · have hbeta1 : 1 < fastOrBeta ε := by
        rw [fastOrBeta]
        exact Real.one_lt_rpow (by rw [one_lt_div hε_pos]; linarith) (by norm_num)
      have hround_q :
          ((majorityFilterRound S (fastOrQNat ε q j)).queries : ℝ) ≤
            (q : ℝ) * (n : ℝ) / (2 : ℝ) ^ (j + 1) := by
        rw [queries_majorityFilterRound, Nat.cast_mul]
        rcases Nat.eq_zero_or_pos j with rfl | hjpos
        · rw [fastOrQNat_zero]
          have hSn : (S.card : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (h0 rfl)
          have hq2 : ((q / 2 : ℕ) : ℝ) ≤ (q : ℝ) / 2 := by
            have := Nat.div_mul_le_self q 2
            have : ((q / 2 : ℕ) : ℝ) * 2 ≤ (q : ℝ) := by exact_mod_cast this
            linarith
          simp only [zero_add, pow_one]
          nlinarith
        · have hSlt := h1 hjpos
          rw [fastOrLam, Nat.sub_add_cancel hjpos] at hSlt
          have hj_exp : j - 1 + 2 = j + 1 := by omega
          rw [hj_exp] at hSlt
          have hqn_pos : 0 < (fastOrQNat ε q j : ℝ) := by
            cases j with
            | zero => omega
            | succ j' =>
              have hpos : 0 < fastOrQReal ε q (j' + 1) := by
                rw [fastOrQReal, tower_succ]
                exact Real.rpow_pos_of_pos (by linarith) _
              exact_mod_cast Nat.ceil_pos.mpr hpos
          have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (j + 1) := by positivity
          have hmul := mul_lt_mul_of_pos_right hSlt hqn_pos
          have heq :
              (q : ℝ) / ((fastOrQNat ε q j : ℝ) * (2 : ℝ) ^ (j + 1)) * (n : ℝ) *
                (fastOrQNat ε q j : ℝ) = (q : ℝ) * (n : ℝ) / (2 : ℝ) ^ (j + 1) := by
            field_simp
          linarith
      have hcont_q :
          ∀ S' : Finset (Fin n),
            ((if S' = ∅ ∨ fastOrLam ε q j * (S.card : ℝ) ≤ (S'.card : ℝ) then .leaf S'
              else fastOrFrom n ε q (j + 1) rem S').queries : ℝ) ≤
            (q : ℝ) * (n : ℝ) / (2 : ℝ) ^ (j + 1) := by
        intro S'
        split_ifs with hstop
        · simp only [ParallelDecisionTree.queries_leaf, Nat.cast_zero]
          positivity
        · push Not at hstop
          have hSn : (S.card : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (by
            simpa only [Finset.card_univ, Fintype.card_fin] using Finset.card_le_univ S)
          have hlam_nn : 0 ≤ fastOrLam ε q j := by
            rw [fastOrLam]
            positivity
          have hS'lt : (S'.card : ℝ) < fastOrLam ε q j * (n : ℝ) :=
            lt_of_lt_of_le hstop.2 (mul_le_mul_of_nonneg_left hSn hlam_nn)
          exact queries_fastOrFrom_le n ε q hε_pos hε1 rem (j + 1) S'
            (fun h => absurd h (Nat.succ_ne_zero j))
            (fun _ => by simpa only [Nat.add_sub_cancel] using hS'lt)
      let qCont : Finset (Fin n) → ℕ := fun S' =>
        (if S' = ∅ ∨ fastOrLam ε q j * (S.card : ℝ) ≤ (S'.card : ℝ) then .leaf S'
          else fastOrFrom n ε q (j + 1) rem S').queries
      have hbound_nat :
          ∃ B : ℕ, (B : ℝ) ≤ (q : ℝ) * (n : ℝ) / (2 : ℝ) ^ (j + 1) ∧
            ∀ S' : Finset (Fin n), qCont S' ≤ B := by
        refine ⟨Finset.univ.sup qCont, ?_,
          fun S' => Finset.le_sup (f := qCont) (Finset.mem_univ S')⟩
        have hle : Finset.univ.sup qCont ≤
            Nat.floor ((q : ℝ) * (n : ℝ) / (2 : ℝ) ^ (j + 1)) := by
          refine Finset.sup_le fun S' _ => ?_
          exact Nat.le_floor (hcont_q S')
        exact le_trans (Nat.cast_le.mpr hle) (Nat.floor_le (by positivity))
      rcases hbound_nat with ⟨B, hB_real, hB_le⟩
      have hbind := ParallelDecisionTree.queries_bindTree_le
        (majorityFilterRound S (fastOrQNat ε q j)) _ hB_le
      have hcast : ((ParallelDecisionTree.bindTree (majorityFilterRound S (fastOrQNat ε q j))
          fun S' => if S' = ∅ ∨ fastOrLam ε q j * (S.card : ℝ) ≤ (S'.card : ℝ) then .leaf S'
            else fastOrFrom n ε q (j + 1) rem S').queries : ℝ) ≤
          ((majorityFilterRound S (fastOrQNat ε q j)).queries : ℝ) + (B : ℝ) := by
        exact_mod_cast hbind
      have hhalf :
          (q : ℝ) * (n : ℝ) / (2 : ℝ) ^ (j + 1) + (q : ℝ) * (n : ℝ) / (2 : ℝ) ^ (j + 1) =
            (q : ℝ) * (n : ℝ) / (2 : ℝ) ^ j := by
        rw [pow_succ]
        ring
      linarith

theorem queries_fastOrTree_le (n r q : ℕ) {ε : ℝ} (hε_pos : 0 < ε) (hε1 : ε < 1) :
    (fastOrTree n r q ε).queries ≤ q * n := by
  have h := queries_fastOrFrom_le n ε q hε_pos hε1 r 0 Finset.univ
    (fun _ => by simp) (fun h => absurd h (by omega))
  simp only [pow_zero, div_one] at h
  exact_mod_cast h

/-! ### Quantitative Inequalities on `fastOrQReal`, `fastOrPBound`, and `fastOrLam` -/

private theorem fastOrBeta_gt_sqrt_two {ε : ℝ} (hε0 : 0 < ε) (hε16 : ε < 1 / 16) :
    Real.sqrt 2 < fastOrBeta ε := by
  rw [fastOrBeta, Real.sqrt_eq_rpow]
  have h16 : (16 : ℝ) < 1 / ε := by
    rw [lt_div_iff₀ hε0]
    linarith
  have hsq : (2 : ℝ) ^ ((1 : ℝ) / 2) = (16 : ℝ) ^ ((1 : ℝ) / 8) := by
    have h16_eq : (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) := by norm_num
    rw [h16_eq, ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [hsq]
  exact Real.rpow_lt_rpow (by norm_num) h16 (by norm_num)

private theorem fastOrQReal_ge_40 {ε : ℝ} {q : ℕ} (hε0 : 0 < ε) (hε16 : ε < 1 / 16)
    (hq : 80 ≤ q) (j : ℕ) :
    40 ≤ fastOrQReal ε q j := by
  have hb : Real.sqrt 2 < fastOrBeta ε := fastOrBeta_gt_sqrt_two hε0 hε16
  have hsq2_gt : (1 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  induction j with
  | zero =>
    simp only [fastOrQReal, tower_zero]
    have : 40 ≤ q / 2 := by omega
    exact_mod_cast this
  | succ j ih =>
    simp only [fastOrQReal, tower_succ]
    have h2_20 : (2 : ℝ) ^ (20 : ℝ) ≤ (fastOrBeta ε) ^ (40 : ℝ) := by
      have h1 : (2 : ℝ) ^ (20 : ℝ) = (Real.sqrt 2) ^ (40 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num)]
        norm_num
      rw [h1]
      exact Real.rpow_le_rpow (by positivity) hb.le (by norm_num)
    have h2_20_val : (40 : ℝ) ≤ (2 : ℝ) ^ (20 : ℝ) := by norm_num
    calc (40 : ℝ) ≤ (2 : ℝ) ^ (20 : ℝ) := h2_20_val
      _ ≤ (fastOrBeta ε) ^ (40 : ℝ) := h2_20
      _ ≤ (fastOrBeta ε) ^ (fastOrQReal ε q j) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) ih

private theorem fastOrQReal_succ_ge {ε : ℝ} {q : ℕ} (hε0 : 0 < ε) (hε16 : ε < 1 / 16)
    (hq : 80 ≤ q) (j : ℕ) :
    4 * fastOrQReal ε q j ≤ fastOrQReal ε q (j + 1) ∧
    (1000000 : ℝ) ≤ fastOrQReal ε q (j + 1) := by
  have hb : Real.sqrt 2 < fastOrBeta ε := fastOrBeta_gt_sqrt_two hε0 hε16
  have hsq2_gt : (1 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h40 : 40 ≤ fastOrQReal ε q j := fastOrQReal_ge_40 hε0 hε16 hq j
  have h2pow : (2 : ℝ) ^ (fastOrQReal ε q j / 2) ≤ fastOrQReal ε q (j + 1) := by
    simp only [fastOrQReal, tower_succ]
    have h40' : 40 ≤ tower (fastOrBeta ε) j (q / 2 : ℕ) := h40
    have h1 : (2 : ℝ) ^ (tower (fastOrBeta ε) j (q / 2 : ℕ) / 2) =
        (Real.sqrt 2) ^ (tower (fastOrBeta ε) j (q / 2 : ℕ)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num)]
      ring_nf
    rw [h1]
    exact Real.rpow_le_rpow (by positivity) hb.le (by linarith)
  have hbig : (1000000 : ℝ) ≤ (2 : ℝ) ^ (fastOrQReal ε q j / 2) := by
    have h1 : (1000000 : ℝ) ≤ (2 : ℝ) ^ (20 : ℝ) := by norm_num
    exact le_trans h1 (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
  have hlin : 4 * fastOrQReal ε q j ≤ (2 : ℝ) ^ (fastOrQReal ε q j / 2) := by
    let u : ℝ := fastOrQReal ε q j / 2
    have hu : 20 ≤ u := by simp only [u]; linarith
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
      have hexp : Real.exp (1 / 2 : ℝ) < 2 := by
        have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
          rw [sq, ← Real.exp_add]; norm_num
        have hlt : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      rw [← Real.log_exp (1 / 2 : ℝ)]
      exact Real.log_lt_log (Real.exp_pos _) hexp
    have hpos : 0 ≤ u * Real.log 2 := by nlinarith
    have hcube := Real.pow_div_factorial_le_exp (u * Real.log 2) hpos 3
    have h3 : (u / 2) ^ 3 ≤ (u * Real.log 2) ^ 3 :=
      pow_le_pow_left₀ (by linarith) (by nlinarith) 3
    have hfact3 : ((Nat.factorial 3 : ℕ) : ℝ) = 6 := by norm_num
    rw [hfact3] at hcube
    have hrpow : (2 : ℝ) ^ u = Real.exp (u * Real.log 2) := by
      rw [Real.rpow_def_of_pos two_pos, mul_comm]
    change 4 * fastOrQReal ε q j ≤ (2 : ℝ) ^ u
    rw [hrpow]
    have hu2 : 400 ≤ u ^ 2 := by nlinarith
    have hu3 : 400 * u ≤ u ^ 3 := by nlinarith
    have h8u : 8 * u ≤ (u / 2) ^ 3 / 6 := by
      have : (u / 2) ^ 3 / 6 = u ^ 3 / 48 := by ring
      linarith
    have h4q : 4 * fastOrQReal ε q j = 8 * u := by simp only [u]; ring
    linarith
  exact ⟨le_trans hlin h2pow, le_trans hbig h2pow⟩

/-- Bound `fastOrPBound ε q j ≤ 1 / (fastOrQReal ε q (j + 1)) ^ 2` (Eq. (3.3)). -/
private theorem fastOrPBound_le_inv_sq {ε : ℝ} {q : ℕ} (hε0 : 0 < ε) (hε16 : ε < 1 / 16)
    (j : ℕ) :
    fastOrPBound ε q j ≤ 1 / (fastOrQReal ε q (j + 1)) ^ 2 := by
  rw [fastOrPBound, fastOrQReal, tower_succ]
  have h1 : 2 * Real.sqrt (ε * (1 - ε)) ≤ ε ^ ((1 : ℝ) / 4) := by
    have h4 : 4 * (ε * (1 - ε)) ≤ ε ^ ((1 : ℝ) / 2) := by
      have hsq : (4 * ε) ^ 2 ≤ ε := by nlinarith
      have hle : 4 * ε ≤ Real.sqrt ε := by
        rw [Real.le_sqrt (by linarith) hε0.le]
        exact hsq
      rw [← Real.sqrt_eq_rpow]
      nlinarith
    have hsqrt_le : Real.sqrt (ε * (1 - ε)) ≤ Real.sqrt (ε ^ ((1 : ℝ) / 2) / 4) := by
      refine Real.sqrt_le_sqrt ?_
      linarith
    have h4_eq : Real.sqrt (ε ^ ((1 : ℝ) / 2) / 4) = ε ^ ((1 : ℝ) / 4) / 2 := by
      rw [Real.sqrt_div (Real.rpow_nonneg hε0.le _), Real.sqrt_eq_rpow,
        ← Real.rpow_mul hε0.le]
      have hsqrt4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [hsqrt4]
      norm_num
    linarith
  have hnn : 0 ≤ 2 * Real.sqrt (ε * (1 - ε)) := by positivity
  have hq_le : fastOrQReal ε q j ≤ (fastOrQNat ε q j : ℝ) := Nat.le_ceil _
  have hε_le1 : ε ^ ((1 : ℝ) / 4) ≤ 1 := Real.rpow_le_one hε0.le (by linarith) (by norm_num)
  calc (2 * Real.sqrt (ε * (1 - ε))) ^ (fastOrQNat ε q j)
      ≤ (ε ^ ((1 : ℝ) / 4)) ^ (fastOrQNat ε q j) := pow_le_pow_left₀ hnn h1 _
    _ = (ε ^ ((1 : ℝ) / 4)) ^ ((fastOrQNat ε q j : ℝ)) := (Real.rpow_natCast _ _).symm
    _ ≤ (ε ^ ((1 : ℝ) / 4)) ^ (fastOrQReal ε q j) :=
        Real.rpow_le_rpow_of_exponent_ge (Real.rpow_pos_of_pos hε0 _) hε_le1 hq_le
    _ = 1 / ((fastOrBeta ε) ^ (fastOrQReal ε q j)) ^ 2 := by
        rw [fastOrBeta, ← Real.rpow_mul hε0.le, ← Real.rpow_mul (by positivity),
          ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
        simp only [one_div]
        rw [Real.inv_rpow hε0.le, inv_inv]
        congr 1
        ring

/-- Geometric sum bound `∑_{k < m} fastOrPBound ε q k ≤ 1 / 40000`. -/
private theorem sum_fastOrPBound_le {ε : ℝ} {q : ℕ} (hε0 : 0 < ε) (hε16 : ε < 1 / 16)
    (hq : 80 ≤ q) (m : ℕ) :
    ∑ k ∈ Finset.range m, fastOrPBound ε q k ≤ 1 / 40000 := by
  have hterm : ∀ k : ℕ, fastOrPBound ε q k ≤ (1 / 1000000 : ℝ) ^ 2 / (2 : ℝ) ^ k := by
    intro k
    have hq_ge : (1000000 : ℝ) * (2 : ℝ) ^ k ≤ fastOrQReal ε q (k + 1) := by
      induction k with
      | zero =>
        simp only [pow_zero, mul_one]
        exact (fastOrQReal_succ_ge hε0 hε16 hq 0).2
      | succ k ih =>
        have hstep := (fastOrQReal_succ_ge hε0 hε16 hq (k + 1)).1
        have hpow : (1000000 : ℝ) * (2 : ℝ) ^ (k + 1) = 2 * ((1000000 : ℝ) * (2 : ℝ) ^ k) := by
          rw [pow_succ]; ring
        have hnn : (0 : ℝ) ≤ (1000000 : ℝ) * (2 : ℝ) ^ k := by positivity
        linarith
    have hp := fastOrPBound_le_inv_sq (q := q) hε0 hε16 k
    have hpos1 : 0 < (1000000 : ℝ) * (2 : ℝ) ^ k := by positivity
    have hsq_le : ((1000000 : ℝ) * (2 : ℝ) ^ k) ^ 2 ≤ (fastOrQReal ε q (k + 1)) ^ 2 :=
      pow_le_pow_left₀ hpos1.le hq_ge 2
    have hinv : 1 / (fastOrQReal ε q (k + 1)) ^ 2 ≤ 1 / ((1000000 : ℝ) * (2 : ℝ) ^ k) ^ 2 :=
      one_div_le_one_div_of_le (pow_pos hpos1 2) hsq_le
    have h2k : (2 : ℝ) ^ k ≤ ((2 : ℝ) ^ k) ^ 2 := by
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      nlinarith
    have hfin : 1 / ((1000000 : ℝ) * (2 : ℝ) ^ k) ^ 2 ≤ (1 / 1000000 : ℝ) ^ 2 / (2 : ℝ) ^ k := by
      rw [mul_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      have hlhs : (1 : ℝ) * (2 : ℝ) ^ k = (2 : ℝ) ^ k := one_mul _
      have hrhs : (1 / 1000000 : ℝ) ^ 2 * ((1000000 : ℝ) ^ 2 * ((2 : ℝ) ^ k) ^ 2) =
          ((2 : ℝ) ^ k) ^ 2 := by ring
      linarith
    exact le_trans (le_trans hp hinv) hfin
  have hsum_geom : ∑ k ∈ Finset.range m, (1 / 2 : ℝ) ^ k ≤ 2 := by
    rw [geom_sum_eq (by norm_num)]
    have hnn : 0 ≤ (1 / 2 : ℝ) ^ m := by positivity
    have heq : ((1 / 2 : ℝ) ^ m - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ m := by ring
    linarith
  calc ∑ k ∈ Finset.range m, fastOrPBound ε q k
      ≤ ∑ k ∈ Finset.range m, ((1 / 1000000 : ℝ) ^ 2 * (1 / 2 : ℝ) ^ k) := by
        refine Finset.sum_le_sum fun k _ => ?_
        simpa [one_div, inv_pow, div_eq_mul_inv] using hterm k
    _ = (1 / 1000000 : ℝ) ^ 2 * ∑ k ∈ Finset.range m, (1 / 2 : ℝ) ^ k := by
        rw [Finset.mul_sum]
    _ ≤ (1 / 1000000 : ℝ) ^ 2 * 2 := by nlinarith
    _ ≤ 1 / 40000 := by norm_num

/-- Key comparison between `fastOrPBound` and `fastOrLam` for every round `j`:
`201 * (200 * 2 ^ (j + 1) * fastOrPBound ε q j) ≤ fastOrLam ε q j`. -/
private theorem fastOr_ratio_ge_201 {ε : ℝ} {q : ℕ} (hε0 : 0 < ε) (hε16 : ε < 1 / 16)
    (hq : 80 ≤ q) (j : ℕ) :
    201 * (200 * (2 : ℝ) ^ (j + 1) * fastOrPBound ε q j) ≤ fastOrLam ε q j := by
  have hq_big : (1000000 : ℝ) * (4 : ℝ) ^ j ≤ fastOrQReal ε q (j + 1) := by
    induction j with
    | zero =>
      simp only [pow_zero, mul_one]
      exact (fastOrQReal_succ_ge hε0 hε16 hq 0).2
    | succ j ih =>
      have hstep := (fastOrQReal_succ_ge hε0 hε16 hq (j + 1)).1
      have hpow : (1000000 : ℝ) * (4 : ℝ) ^ (j + 1) = 4 * ((1000000 : ℝ) * (4 : ℝ) ^ j) := by
        rw [pow_succ]; ring
      linarith
  have hp := fastOrPBound_le_inv_sq (q := q) hε0 hε16 j
  have hq_pos : 0 < fastOrQReal ε q (j + 1) := lt_of_lt_of_le (by positivity) hq_big
  have hceil_le : (fastOrQNat ε q (j + 1) : ℝ) ≤ 2 * fastOrQReal ε q (j + 1) := by
    have hlt : (fastOrQNat ε q (j + 1) : ℝ) < fastOrQReal ε q (j + 1) + 1 :=
      Nat.ceil_lt_add_one hq_pos.le
    have hge1 : 1 ≤ fastOrQReal ε q (j + 1) :=
      le_trans (by norm_num) (fastOrQReal_succ_ge hε0 hε16 hq j).2
    linarith
  have hqnat_pos : 0 < (fastOrQNat ε q (j + 1) : ℝ) := by
    exact_mod_cast Nat.ceil_pos.mpr hq_pos
  have hq_cast : (80 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  rw [fastOrLam]
  calc 201 * (200 * (2 : ℝ) ^ (j + 1) * fastOrPBound ε q j)
      ≤ 201 * (200 * (2 : ℝ) ^ (j + 1) * (1 / (fastOrQReal ε q (j + 1)) ^ 2)) := by
        gcongr
    _ ≤ (q : ℝ) / ((fastOrQNat ε q (j + 1) : ℝ) * (2 : ℝ) ^ (j + 2)) := by
        rw [mul_one_div, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
        have h4j : (2 : ℝ) ^ (j + 1) * (2 : ℝ) ^ (j + 2) = 8 * (4 : ℝ) ^ j := by
          have : (4 : ℝ) ^ j = (2 : ℝ) ^ j * (2 : ℝ) ^ j := by
            rw [← mul_pow]; norm_num
          rw [this, pow_succ, pow_succ, pow_succ]
          ring
        have h1 :
            201 * (200 * (2 : ℝ) ^ (j + 1)) *
                ((fastOrQNat ε q (j + 1) : ℝ) * (2 : ℝ) ^ (j + 2)) ≤
              201 * (200 * (2 : ℝ) ^ (j + 1)) *
                (2 * fastOrQReal ε q (j + 1) * (2 : ℝ) ^ (j + 2)) := by
          gcongr
        have h2 :
            201 * (200 * (2 : ℝ) ^ (j + 1)) *
                (2 * fastOrQReal ε q (j + 1) * (2 : ℝ) ^ (j + 2)) =
              643200 * (4 : ℝ) ^ j * fastOrQReal ε q (j + 1) := by
          have h := h4j
          calc 201 * (200 * (2 : ℝ) ^ (j + 1)) *
                (2 * fastOrQReal ε q (j + 1) * (2 : ℝ) ^ (j + 2))
              = 80400 * ((2 : ℝ) ^ (j + 1) * (2 : ℝ) ^ (j + 2)) *
                  fastOrQReal ε q (j + 1) := by ring
            _ = 80400 * (8 * (4 : ℝ) ^ j) * fastOrQReal ε q (j + 1) := by rw [h]
            _ = 643200 * (4 : ℝ) ^ j * fastOrQReal ε q (j + 1) := by ring
        have h3 : 643200 * (4 : ℝ) ^ j * fastOrQReal ε q (j + 1)
            ≤ 80 * (fastOrQReal ε q (j + 1)) ^ 2 := by
          have : 643200 * (4 : ℝ) ^ j ≤ 80 * fastOrQReal ε q (j + 1) := by linarith
          nlinarith
        have h4 : 80 * (fastOrQReal ε q (j + 1)) ^ 2 ≤ (q : ℝ) * (fastOrQReal ε q (j + 1)) ^ 2 :=
          mul_le_mul_of_nonneg_right hq_cast (sq_nonneg _)
        linarith

/-! ### Clairvoyant Error Bounds for `FAST_OR` -/

/-- Assertion (1) induction: for `i ∈ S` with `x i = true`, the probability that `i ∉ S_R` under
any clairvoyant adversary is at most `∑_{k < rem} fastOrPBound ε q (j + k)`. -/
private theorem fastOrFrom_miss_true_le (n : ℕ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε_half : ε < 1 / 2)
    (q : ℕ) (x : Fin n → Bool) {i : Fin n} (hxi : x i = true) :
    ∀ (rem j : ℕ) (S : Finset (Fin n)), i ∈ S →
      ∀ μ : PMF ((fastOrFrom n ε q j rem S).Site → Bool), IsClairvoyantDist ε μ →
        ((ParallelDecisionTree.evalDist (fastOrFrom n ε q j rem S) x μ).toOuterMeasure
          {R | i ∉ R}).toReal ≤ ∑ k ∈ Finset.range rem, fastOrPBound ε q (j + k)
  | 0, j, S, hi, μ, _ => by
    have htree : fastOrFrom n ε q j 0 S = .leaf S := by rfl
    revert μ
    rw [htree]
    intro μ _
    rw [ParallelDecisionTree.evalDist_leaf, Finset.range_zero, Finset.sum_empty,
      PMF.toOuterMeasure_pure_apply]
    simp [hi]
  | rem + 1, j, S, hi, μ, hμ => by
    have hSne : S ≠ ∅ := Finset.ne_empty_of_mem hi
    have htree :
        fastOrFrom n ε q j (rem + 1) S =
          ParallelDecisionTree.bindTree (majorityFilterRound S (fastOrQNat ε q j)) fun S' =>
            if S' = ∅ ∨ fastOrLam ε q j * (S.card : ℝ) ≤ (S'.card : ℝ) then .leaf S'
            else fastOrFrom n ε q (j + 1) rem S' := by
      simp [fastOrFrom, hSne]
    set f : Finset (Fin n) → ParallelDecisionTree (Fin n) (Finset (Fin n)) :=
      fun S' => if S' = ∅ ∨ fastOrLam ε q j * (S.card : ℝ) ≤ (S'.card : ℝ) then .leaf S'
        else fastOrFrom n ε q (j + 1) rem S'
    have hδ₂ : 0 ≤ ∑ k ∈ Finset.range rem, fastOrPBound ε q (j + 1 + k) :=
      Finset.sum_nonneg fun _ _ => pow_nonneg (by positivity) _
    have hstep : ∀ S' : Finset (Fin n), i ∈ S' →
        ∀ μ₂ : PMF ((f S').Site → Bool), IsClairvoyantDist ε μ₂ →
          ((ParallelDecisionTree.evalDist (f S') x μ₂).toOuterMeasure {R | i ∉ R}).toReal ≤
            ∑ k ∈ Finset.range rem, fastOrPBound ε q (j + 1 + k) := by
      intro S' hi' μ₂ hμ₂
      by_cases hstop : S' = ∅ ∨ fastOrLam ε q j * (S.card : ℝ) ≤ (S'.card : ℝ)
      · have hf_eq : f S' = .leaf S' := ite_eq_left hstop
        revert μ₂ hμ₂
        rw [hf_eq]
        intro μ₂ _
        rw [ParallelDecisionTree.evalDist_leaf, PMF.toOuterMeasure_pure_apply]
        simpa [hi'] using hδ₂
      · have hf_eq : f S' = fastOrFrom n ε q (j + 1) rem S' := ite_eq_right hstop
        revert μ₂ hμ₂
        rw [hf_eq]
        intro μ₂ hμ₂
        exact fastOrFrom_miss_true_le n hε0 hε_half q x hxi rem (j + 1) S' hi' μ₂ hμ₂
    revert μ hμ
    rw [htree]
    intro μ hμ
    obtain ⟨μ₁, hμ₁, hle⟩ := ParallelDecisionTree.clairvoyant_bindTree_le hδ₂
      (majorityFilterRound S (fastOrQNat ε q j)) f x (fun S' => i ∈ S') (fun R => i ∉ R) hμ hstep
    have hround1 :
        ((ParallelDecisionTree.evalDist (majorityFilterRound S (fastOrQNat ε q j)) x μ₁)
          |>.toOuterMeasure {S' | ¬ i ∈ S'}).toReal ≤ fastOrPBound ε q j := by
      have hset : {S' : Finset (Fin n) | ¬ i ∈ S'} = {S' | (i ∈ S') ≠ (x i = true)} := by
        ext S'; simp [hxi]
      rw [hset]
      exact majorityFilterRound_elem_error_le S (fastOrQNat ε q j) hε0 hε_half x hμ₁ hi
    rw [Finset.sum_range_succ']
    have hshift :
        ∑ k ∈ Finset.range rem, fastOrPBound ε q (j + (k + 1)) =
          ∑ k ∈ Finset.range rem, fastOrPBound ε q (j + 1 + k) := by
      refine Finset.sum_congr rfl fun k _ => by ring_nf
    rw [hshift, add_zero, add_comm]
    linarith

/-- Markov's inequality for one round of `majorityFilterRound` on `B(x) = {i | x i = false}`
against ANY clairvoyant adversary. -/
private theorem majorityFilterRound_bad_false_le {n : ℕ} (S : Finset (Fin n)) (m : ℕ)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε_half : ε < 1 / 2)
    (x : Fin n → Bool) {μ : PMF ((majorityFilterRound S m).Site → Bool)}
    (hμ : IsClairvoyantDist ε μ) {c : ℝ} (hc : 0 < c) :
    ((ParallelDecisionTree.evalDist (majorityFilterRound S m) x μ).toOuterMeasure
      {S' | c * ((2 * Real.sqrt (ε * (1 - ε))) ^ m) *
          ((S.filter (fun i => x i = false)).card : ℝ) <
          ((S'.filter (fun i => x i = false)).card : ℝ)}).toReal ≤ 1 / c := by
  classical
  set SB := S.filter (fun i => x i = false)
  set p := (2 * Real.sqrt (ε * (1 - ε))) ^ m
  have hp_nn : 0 ≤ p := pow_nonneg (by positivity) m
  by_cases hp0 : p = 0
  · -- If `p = 0`, every `i ∈ SB` enters `S'` with probability `0`
    have hprob0 : ∀ i ∈ SB,
        ((ParallelDecisionTree.evalDist (majorityFilterRound S m) x μ).toOuterMeasure
          {S' | i ∈ S'}).toReal = 0 := by
      intro i hi
      have hiS : i ∈ S := (Finset.mem_filter.mp hi).1
      have hxi : x i = false := (Finset.mem_filter.mp hi).2
      have hle := majorityFilterRound_elem_error_le S m hε0 hε_half x hμ hiS
      have hset : {S' : Finset (Fin n) | i ∈ S'} = {S' | (i ∈ S') ≠ (x i = true)} := by
        ext S'; simp [hxi]
      rw [hset]
      have hle' : ((ParallelDecisionTree.evalDist (majorityFilterRound S m) x μ).toOuterMeasure
          {S' | (i ∈ S') ≠ (x i = true)}).toReal ≤ 0 := by
        simpa only [p, hp0] using hle
      exact le_antisymm hle' ENNReal.toReal_nonneg
    have hsub :
        {S' : Finset (Fin n) |
          c * p * (SB.card : ℝ) < ((S'.filter (fun i => x i = false)).card : ℝ)} ⊆
        (⋃ i ∈ SB, {S' : Finset (Fin n) | i ∈ S'}) ∪ {S' | ¬ S' ⊆ S} := by
      intro S' hS'
      simp only [Set.mem_ofPred_eq, hp0, mul_zero, zero_mul] at hS'
      by_cases hsubS : S' ⊆ S
      · left
        have hpos : 0 < (S'.filter (fun i => x i = false)).card := by exact_mod_cast hS'
        obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
        rw [Finset.mem_filter] at hi
        exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨hsubS hi.1, hi.2⟩) hi.1
      · right; exact hsubS
    have hzero_ns :
        ((ParallelDecisionTree.evalDist (majorityFilterRound S m) x μ).toOuterMeasure
          {S' | ¬ S' ⊆ S}).toReal = 0 := by
      rw [ParallelDecisionTree.evalDist_eq_map, PMF.toOuterMeasure_map_apply,
        toOuterMeasure_apply_toReal]
      refine Finset.sum_eq_zero fun η _ => ?_
      have hnot : η ∉ (majorityFilterRound S m).evalWithNoise x ⁻¹' {S' | ¬ S' ⊆ S} := by
        simp [majorityFilterRound_subset]
      exact ite_eq_right hnot
    let P := ParallelDecisionTree.evalDist (majorityFilterRound S m) x μ
    let U₁ : Set (Finset (Fin n)) := ⋃ i ∈ SB, {S' : Finset (Fin n) | i ∈ S'}
    let U₂ : Set (Finset (Fin n)) := {S' | ¬ S' ⊆ S}
    have hle1 : (P.toOuterMeasure
        {S' | c * p * (SB.card : ℝ) < ((S'.filter (fun i => x i = false)).card : ℝ)}).toReal ≤
        (P.toOuterMeasure (U₁ ∪ U₂)).toReal :=
      (ENNReal.toReal_le_toReal (toOuterMeasure_ne_top _ _)
        (toOuterMeasure_ne_top _ _)).mpr (P.toOuterMeasure.mono hsub)
    have hle2 : (P.toOuterMeasure (U₁ ∪ U₂)).toReal ≤
        (P.toOuterMeasure U₁).toReal + (P.toOuterMeasure U₂).toReal := by
      rw [← ENNReal.toReal_add (toOuterMeasure_ne_top _ _) (toOuterMeasure_ne_top _ _)]
      exact (ENNReal.toReal_le_toReal (toOuterMeasure_ne_top _ _)
        (ENNReal.add_ne_top.mpr ⟨toOuterMeasure_ne_top _ _, toOuterMeasure_ne_top _ _⟩)).mpr
        (MeasureTheory.measure_union_le U₁ U₂)
    have hle3 : (P.toOuterMeasure U₁).toReal ≤ ∑ i ∈ SB, (P.toOuterMeasure {S' | i ∈ S'}).toReal :=
      toOuterMeasure_toReal_biUnion_finset_le P SB (fun i => {S' | i ∈ S'})
    rw [Finset.sum_eq_zero fun i hi => hprob0 i hi] at hle3
    have : (0 : ℝ) ≤ 1 / c := by positivity
    change (P.toOuterMeasure _).toReal ≤ 1 / c
    have hz2 : (P.toOuterMeasure U₂).toReal = 0 := hzero_ns
    linarith
  · have hp_pos : 0 < p := lt_of_le_of_ne hp_nn (Ne.symm hp0)
    by_cases hSB0 : SB.card = 0
    · have hzero :
          ((ParallelDecisionTree.evalDist (majorityFilterRound S m) x μ).toOuterMeasure
            {S' | c * p * (SB.card : ℝ) <
              ((S'.filter (fun i => x i = false)).card : ℝ)}).toReal = 0 := by
        rw [ParallelDecisionTree.evalDist_eq_map, PMF.toOuterMeasure_map_apply,
          toOuterMeasure_apply_toReal]
        refine Finset.sum_eq_zero fun η _ => ?_
        have hsub : ((majorityFilterRound S m).evalWithNoise x η).filter (fun i => x i = false) ⊆
            SB := Finset.filter_subset_filter _ (majorityFilterRound_subset S m x η)
        have hcard0 : (((majorityFilterRound S m).evalWithNoise x η).filter
            (fun i => x i = false)).card = 0 :=
          Nat.eq_zero_of_le_zero (hSB0 ▸ Finset.card_le_card hsub)
        have hnot : η ∉ (majorityFilterRound S m).evalWithNoise x ⁻¹'
            {S' | c * p * (SB.card : ℝ) <
              ((S'.filter (fun i => x i = false)).card : ℝ)} := by
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, not_lt]
          rw [hSB0, hcard0]
          simp
        exact ite_eq_right hnot
      rw [hzero]
      positivity
    · have hSB_pos : (0 : ℝ) < (SB.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hSB0
      set thresh := c * p * (SB.card : ℝ)
      have hthresh_pos : 0 < thresh := by positivity
      -- Markov's inequality by direct finite sum over `η`
      rw [ParallelDecisionTree.evalDist_eq_map, PMF.toOuterMeasure_map_apply,
        toOuterMeasure_apply_toReal]
      have hmarkov :
          thresh * (∑ η : (majorityFilterRound S m).Site → Bool,
              if η ∈ (majorityFilterRound S m).evalWithNoise x ⁻¹'
                  {S' | thresh < ((S'.filter (fun i => x i = false)).card : ℝ)}
              then (μ η).toReal else 0) ≤
          ∑ η : (majorityFilterRound S m).Site → Bool,
            (μ η).toReal *
              ((((majorityFilterRound S m).evalWithNoise x η).filter
                (fun i => x i = false)).card : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun η _ => ?_
        split_ifs with hmem
        · simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hmem
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left hmem.le ENNReal.toReal_nonneg
        · rw [mul_zero]
          exact mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)
      have hexp :
          ∑ η : (majorityFilterRound S m).Site → Bool,
            (μ η).toReal *
              ((((majorityFilterRound S m).evalWithNoise x η).filter
                (fun i => x i = false)).card : ℝ) ≤
          p * (SB.card : ℝ) := by
        have hcard_eq : ∀ η : (majorityFilterRound S m).Site → Bool,
            ((((majorityFilterRound S m).evalWithNoise x η).filter
              (fun i => x i = false)).card : ℝ) =
            ∑ i ∈ SB, if i ∈ (majorityFilterRound S m).evalWithNoise x η then (1 : ℝ) else 0 := by
          intro η
          rw [Finset.sum_boole]
          congr 1
          congr 1
          ext i
          simp only [Finset.mem_filter, SB]
          constructor
          · intro ⟨hi1, hi2⟩
            exact ⟨⟨majorityFilterRound_subset S m x η hi1, hi2⟩, hi1⟩
          · intro ⟨⟨_, hi2⟩, hi1⟩
            exact ⟨hi1, hi2⟩
        simp_rw [hcard_eq, Finset.mul_sum]
        rw [Finset.sum_comm]
        calc ∑ i ∈ SB, ∑ η : (majorityFilterRound S m).Site → Bool,
                (μ η).toReal * (if i ∈ (majorityFilterRound S m).evalWithNoise x η then 1 else 0)
            ≤ ∑ _i ∈ SB, p := by
              refine Finset.sum_le_sum fun i hi => ?_
              have hiS : i ∈ S := (Finset.mem_filter.mp hi).1
              have hxi : x i = false := (Finset.mem_filter.mp hi).2
              have hle := majorityFilterRound_elem_error_le S m hε0 hε_half x hμ hiS
              rw [ParallelDecisionTree.evalDist_eq_map, PMF.toOuterMeasure_map_apply,
                toOuterMeasure_apply_toReal] at hle
              refine le_trans (le_of_eq ?_) hle
              refine Finset.sum_congr rfl fun η _ => ?_
              by_cases hmem : i ∈ (majorityFilterRound S m).evalWithNoise x η
              · have hmem' : η ∈ (majorityFilterRound S m).evalWithNoise x ⁻¹'
                    {S' | (i ∈ S') ≠ (x i = true)} := by
                  simp [hxi, hmem]
                rw [ite_eq_left hmem, ite_eq_left hmem', mul_one]
              · have hmem' : η ∉ (majorityFilterRound S m).evalWithNoise x ⁻¹'
                    {S' | (i ∈ S') ≠ (x i = true)} := by
                  simp [hxi, hmem]
                rw [ite_eq_right hmem, ite_eq_right hmem', mul_zero]
          _ = p * (SB.card : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      have hdiv : p * (SB.card : ℝ) / thresh = 1 / c := by
        simp only [thresh]
        field_simp
      rw [← hdiv, le_div_iff₀ hthresh_pos, mul_comm]
      exact le_trans hmarkov hexp

/-- Assertion (2) `Bad_j` induction: assuming the stopping threshold at the final round is `< 1`,
the probability that `200 * |S_R ∩ B(x)| > |S_R ∩ A(x)|` under ANY clairvoyant adversary is at most
`∑_{k < rem} 1 / (200 * 2 ^ (j + k + 1))`. -/
private theorem fastOrFrom_bad_false_le (n : ℕ) {ε : ℝ} (hε0 : 0 < ε) (hε16 : ε < 1 / 16)
    {q : ℕ} (hq : 80 ≤ q) (x : Fin n → Bool) :
    ∀ (rem j : ℕ) (S : Finset (Fin n)),
      (rem = 0 → S = ∅) →
      (1 ≤ rem → fastOrLam ε q (j + rem - 1) * (n : ℝ) < 1) →
      ∀ μ : PMF ((fastOrFrom n ε q j rem S).Site → Bool), IsClairvoyantDist ε μ →
        ((ParallelDecisionTree.evalDist (fastOrFrom n ε q j rem S) x μ).toOuterMeasure
          {R | (R.filter (fun i => x i = true)).card <
            200 * (R.filter (fun i => x i = false)).card}).toReal ≤
          ∑ k ∈ Finset.range rem, 1 / (200 * (2 : ℝ) ^ (j + k + 1))
  | 0, j, S, h0, _, μ, _ => by
    have hE := h0 rfl
    subst hE
    have htree : fastOrFrom n ε q j 0 ∅ = .leaf ∅ := by rfl
    revert μ
    rw [htree]
    intro μ _
    rw [ParallelDecisionTree.evalDist_leaf, PMF.toOuterMeasure_pure_apply,
      Finset.range_zero, Finset.sum_empty]
    simp
  | rem + 1, j, S, _, hlast, μ, hμ => by
    by_cases hSne : S = ∅
    · subst hSne
      have htree : fastOrFrom n ε q j (rem + 1) ∅ = .leaf ∅ := by simp [fastOrFrom]
      revert μ hμ
      rw [htree]
      intro μ _
      rw [ParallelDecisionTree.evalDist_leaf, PMF.toOuterMeasure_pure_apply]
      simp only [Set.mem_ofPred_eq, Finset.filter_empty, Finset.card_empty, mul_zero,
        lt_self_iff_false, ↓reduceIte, ENNReal.toReal_zero]
      exact Finset.sum_nonneg fun _ _ => by positivity
    · have htree :
          fastOrFrom n ε q j (rem + 1) S =
            ParallelDecisionTree.bindTree (majorityFilterRound S (fastOrQNat ε q j)) fun S' =>
              if S' = ∅ ∨ fastOrLam ε q j * (S.card : ℝ) ≤ (S'.card : ℝ) then .leaf S'
              else fastOrFrom n ε q (j + 1) rem S' := by
        simp [fastOrFrom, hSne]
      set f : Finset (Fin n) → ParallelDecisionTree (Fin n) (Finset (Fin n)) :=
        fun S' => if S' = ∅ ∨ fastOrLam ε q j * (S.card : ℝ) ≤ (S'.card : ℝ) then .leaf S'
          else fastOrFrom n ε q (j + 1) rem S'
      set G : Finset (Fin n) → Prop := fun S' =>
        ((S'.filter (fun i => x i = false)).card : ℝ) ≤
          200 * (2 : ℝ) ^ (j + 1) * fastOrPBound ε q j *
            ((S.filter (fun i => x i = false)).card : ℝ)
      set Bad : Finset (Fin n) → Prop := fun R =>
        (R.filter (fun i => x i = true)).card < 200 * (R.filter (fun i => x i = false)).card
      have hδ₂ : 0 ≤ ∑ k ∈ Finset.range rem, 1 / (200 * (2 : ℝ) ^ (j + 1 + k + 1)) :=
        Finset.sum_nonneg fun _ _ => by positivity
      have hstep : ∀ S' : Finset (Fin n), G S' →
          ∀ μ₂ : PMF ((f S').Site → Bool), IsClairvoyantDist ε μ₂ →
            ((ParallelDecisionTree.evalDist (f S') x μ₂).toOuterMeasure {R | Bad R}).toReal ≤
              ∑ k ∈ Finset.range rem, 1 / (200 * (2 : ℝ) ^ (j + 1 + k + 1)) := by
        intro S' hG' μ₂ hμ₂
        by_cases hstop : S' = ∅ ∨ fastOrLam ε q j * (S.card : ℝ) ≤ (S'.card : ℝ)
        · have hf_eq : f S' = .leaf S' := ite_eq_left hstop
          have hnotBad : ¬ Bad S' := by
            rcases hstop with rfl | hlam
            · simp [Bad]
            · have hpart :
                  (S'.filter (fun i => x i = true)).card +
                  (S'.filter (fun i => x i = false)).card = S'.card := by
                have hdisj : Disjoint (S'.filter (fun i => x i = true))
                    (S'.filter (fun i => x i = false)) := by
                  rw [Finset.disjoint_filter]
                  intro i _ h1 h2; rw [h1] at h2; exact absurd h2 (by decide)
                have hunion :
                    S'.filter (fun i => x i = true) ∪ S'.filter (fun i => x i = false) = S' := by
                  ext i; simp only [Finset.mem_union, Finset.mem_filter]
                  constructor
                  · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
                  · intro h; cases x i <;> simp [h]
                rw [← Finset.card_union_of_disjoint hdisj, hunion]
              have hSB_le : ((S.filter (fun i => x i = false)).card : ℝ) ≤ (S.card : ℝ) :=
                Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ S))
              have hlam_nn : 0 ≤ fastOrLam ε q j := by rw [fastOrLam]; positivity
              have hratio := fastOr_ratio_ge_201 hε0 hε16 hq j
              have hpart_real :
                  ((S'.filter (fun i => x i = true)).card : ℝ) +
                  ((S'.filter (fun i => x i = false)).card : ℝ) = (S'.card : ℝ) := by
                exact_mod_cast hpart
              have h201 : 201 * ((S'.filter (fun i => x i = false)).card : ℝ) ≤
                  fastOrLam ε q j * ((S.filter (fun i => x i = false)).card : ℝ) := by
                have h1 : 201 * ((S'.filter (fun i => x i = false)).card : ℝ) ≤
                    201 * (200 * (2 : ℝ) ^ (j + 1) * fastOrPBound ε q j) *
                      ((S.filter (fun i => x i = false)).card : ℝ) := by
                  have hG'' : ((S'.filter (fun i => x i = false)).card : ℝ) ≤
                      200 * (2 : ℝ) ^ (j + 1) * fastOrPBound ε q j *
                        ((S.filter (fun i => x i = false)).card : ℝ) := hG'
                  nlinarith
                have h2 : 201 * (200 * (2 : ℝ) ^ (j + 1) * fastOrPBound ε q j) *
                      ((S.filter (fun i => x i = false)).card : ℝ) ≤
                    fastOrLam ε q j * ((S.filter (fun i => x i = false)).card : ℝ) :=
                  mul_le_mul_of_nonneg_right hratio (Nat.cast_nonneg _)
                exact le_trans h1 h2
              have hineq :
                  200 * ((S'.filter (fun i => x i = false)).card : ℝ) ≤
                    ((S'.filter (fun i => x i = true)).card : ℝ) := by
                have := mul_le_mul_of_nonneg_left hSB_le hlam_nn
                linarith
              intro hbad
              have hbad' : ((S'.filter (fun i => x i = true)).card : ℝ) <
                  200 * ((S'.filter (fun i => x i = false)).card : ℝ) := by
                exact_mod_cast hbad
              linarith
          revert μ₂ hμ₂
          rw [hf_eq]
          intro μ₂ _
          rw [ParallelDecisionTree.evalDist_leaf, PMF.toOuterMeasure_pure_apply]
          simpa [hnotBad] using hδ₂
        · have hf_eq : f S' = fastOrFrom n ε q (j + 1) rem S' := ite_eq_right hstop
          revert μ₂ hμ₂
          rw [hf_eq]
          intro μ₂ hμ₂
          push Not at hstop
          refine fastOrFrom_bad_false_le n hε0 hε16 hq x rem (j + 1) S' ?_ ?_ μ₂ hμ₂
          · intro hrem0
            exfalso
            subst hrem0
            have hlt1 := hlast (by omega)
            simp only [Nat.add_sub_cancel] at hlt1
            have hSn : (S.card : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (by
              simpa only [Finset.card_univ, Fintype.card_fin] using Finset.card_le_univ S)
            have hlam_nn : 0 ≤ fastOrLam ε q j := by rw [fastOrLam]; positivity
            have hS'1 : (1 : ℝ) ≤ (S'.card : ℝ) := by
              exact_mod_cast Finset.one_le_card.mpr hstop.1
            have := mul_le_mul_of_nonneg_left hSn hlam_nn
            linarith
          · intro hrem1
            have heq : j + 1 + rem - 1 = j + (rem + 1) - 1 := by omega
            rw [heq]
            exact hlast (by omega)
      revert μ hμ
      rw [htree]
      intro μ hμ
      obtain ⟨μ₁, hμ₁, hle⟩ := ParallelDecisionTree.clairvoyant_bindTree_le hδ₂
        (majorityFilterRound S (fastOrQNat ε q j)) f x G Bad hμ hstep
      have hround1 :
          ((ParallelDecisionTree.evalDist (majorityFilterRound S (fastOrQNat ε q j)) x μ₁)
            |>.toOuterMeasure {S' | ¬ G S'}).toReal ≤ 1 / (200 * (2 : ℝ) ^ (j + 1)) := by
        have hset : {S' : Finset (Fin n) | ¬ G S'} =
            {S' | (200 * (2 : ℝ) ^ (j + 1)) * ((2 * Real.sqrt (ε * (1 - ε))) ^ (fastOrQNat ε q j)) *
              ((S.filter (fun i => x i = false)).card : ℝ) <
              ((S'.filter (fun i => x i = false)).card : ℝ)} := by
          ext S'
          simp only [Set.mem_ofPred_eq, G, fastOrPBound, not_le]
        rw [hset]
        exact majorityFilterRound_bad_false_le S (fastOrQNat ε q j) hε0.le (by linarith) x hμ₁
          (by positivity)
      rw [Finset.sum_range_succ']
      have hshift :
          ∑ k ∈ Finset.range rem, 1 / (200 * (2 : ℝ) ^ (j + (k + 1) + 1)) =
            ∑ k ∈ Finset.range rem, 1 / (200 * (2 : ℝ) ^ (j + 1 + k + 1)) := by
        refine Finset.sum_congr rfl fun k _ => by ring_nf
      rw [hshift, add_zero, add_comm]
      linarith

/-- Helper: for `ε ∈ (0, 1/16)` and large enough constant `C(ε)`, `r ≤ logStar (1/ε) n - C` and
`q = ⌈80 * iteratedLog (1/ε) r n⌉ ≤ n` implies `fastOrLam ε q (r - 1) * n < 1` and `80 ≤ q`. -/
private theorem exists_fastOr_const {ε : ℝ} (hε0 : 0 < ε) (hε16 : ε < 1 / 16) :
    ∃ C : ℕ, 0 < C ∧ ∀ (n r q : ℕ), 0 < n → 0 < r →
      r + C ≤ logStar (1 / ε) n →
      q = Nat.ceil (80 * iteratedLog (1 / ε) r n) →
      q ≤ n →
      80 ≤ q ∧ fastOrLam ε q (r - 1) * (n : ℝ) < 1 := by
  have hb_inv : 16 < 1 / ε := by rw [lt_div_iff₀ hε0]; linarith
  have hb_thr : Real.exp (1 / Real.exp 1) < 1 / ε := lt_trans exp_inv_exp_lt_two (by linarith)
  have hbeta1 : 1 < fastOrBeta ε := by
    have h := fastOrBeta_gt_sqrt_two hε0 hε16
    have h1 : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith
  have hbeta_lt : fastOrBeta ε < 1 / ε := by
    rw [fastOrBeta]
    conv_rhs => rw [← Real.rpow_one (1 / ε)]
    exact Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by norm_num)
  obtain ⟨T, hT⟩ := proposition_2_2_repaired hbeta1 hbeta_lt hb_thr
  refine ⟨max T 2, by omega, fun n r q hn hr hrc hq hqn => ?_⟩
  have hlog_ge_1 : 1 < iteratedLog (1 / ε) r n := by
    have h1 := tower_lt_iteratedLog_of_add_le_logStar hb_thr (c := max T 2) (by omega) hrc
    have h2 : (1 : ℝ) ≤ tower (1 / ε) (max T 2 - 1) 1 :=
      one_le_tower (by linarith) le_rfl _
    linarith
  have hq80 : 80 ≤ q := by
    rw [hq]
    have : (80 : ℝ) < 80 * iteratedLog (1 / ε) r n := by linarith
    exact_mod_cast le_trans this.le (Nat.le_ceil _)
  refine ⟨hq80, ?_⟩
  -- Prove `q * n < fastOrQReal ε q r` by contradiction using repaired Proposition 2.2
  have hqn_lt : (q : ℝ) * (n : ℝ) < fastOrQReal ε q r := by
    by_contra hge
    have hle : fastOrQReal ε q r ≤ (q : ℝ) * (n : ℝ) := not_lt.mp hge
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hlogb_eq : Real.logb (fastOrBeta ε) (1 / ε) = 8 := by
      rw [fastOrBeta, Real.logb, Real.log_rpow (by linarith)]
      have hlog_ne : Real.log (1 / ε) ≠ 0 := (Real.log_pos (by linarith)).ne'
      field_simp
    have hprop := hT (n : ℝ) hn1 r hr (by omega)
    have h1 : iteratedLog (fastOrBeta ε) r (n : ℝ) ≤ 16 * iteratedLog (1 / ε) r (n : ℝ) := by
      have := hprop.1
      rw [hlogb_eq] at this
      linarith
    have h2 : iteratedLog (fastOrBeta ε) r ((n : ℝ) ^ 2) ≤
        2 * iteratedLog (fastOrBeta ε) r (n : ℝ) := hprop.2
    have hqn_le_sq : (q : ℝ) * (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      have : (q : ℝ) ≤ (n : ℝ) := by exact_mod_cast hqn
      nlinarith
    have htower_le : tower (fastOrBeta ε) r 1 ≤ (q : ℝ) * (n : ℝ) := by
      have hq2 : (1 : ℝ) ≤ ((q / 2 : ℕ) : ℝ) := by
        have : 1 ≤ q / 2 := by omega
        exact_mod_cast this
      exact le_trans (tower_mono_arg hbeta1.le r hq2) hle
    have hlow : ((q / 2 : ℕ) : ℝ) ≤ iteratedLog (fastOrBeta ε) r ((q : ℝ) * (n : ℝ)) :=
      le_iteratedLog_of_tower_le hbeta1 r hle
    have hhigh : iteratedLog (fastOrBeta ε) r ((q : ℝ) * (n : ℝ)) ≤
        32 * iteratedLog (1 / ε) r (n : ℝ) := by
      have hm := iteratedLog_mono hbeta1 r htower_le hqn_le_sq
      linarith
    have hq2_ge : 39 * iteratedLog (1 / ε) r (n : ℝ) ≤ ((q / 2 : ℕ) : ℝ) := by
      have hdiv : (q : ℝ) - 1 ≤ 2 * ((q / 2 : ℕ) : ℝ) := by
        have : q ≤ 2 * (q / 2) + 1 := by omega
        have : (q : ℝ) ≤ 2 * ((q / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast this
        linarith
      have hq_ge : 80 * iteratedLog (1 / ε) r (n : ℝ) ≤ (q : ℝ) := by
        rw [hq]; exact Nat.le_ceil _
      linarith
    linarith
  rw [fastOrLam, Nat.sub_add_cancel hr]
  have hr_exp : r - 1 + 2 = r + 1 := by omega
  rw [hr_exp]
  have hqnat_ge : fastOrQReal ε q r ≤ (fastOrQNat ε q r : ℝ) := Nat.le_ceil _
  have hpos_den : 0 < (fastOrQNat ε q r : ℝ) * (2 : ℝ) ^ (r + 1) := by
    have h40 := fastOrQReal_ge_40 hε0 hε16 hq80 r
    have : 0 < (fastOrQNat ε q r : ℝ) := by linarith
    positivity
  have h2r : (1 : ℝ) ≤ (2 : ℝ) ^ (r + 1) := one_le_pow₀ (by norm_num)
  rw [div_mul_eq_mul_div, div_lt_one hpos_den]
  have h40 := fastOrQReal_ge_40 hε0 hε16 hq80 r
  nlinarith

/-! ### Theorem 3.1 and `OR_n` Corollary -/

/-- **Theorem 3.1** (Goyal–Saks): for every `ε ∈ (0, 1/16)`, there exists a positive constant
`C = C(ε)` such that for all positive integers `n, r, q` with `r + C ≤ log_{1/ε}^*(n)` and
`q = ⌈80 * log_{1/ε}^(r)(n)⌉ ≤ n`, `fastOrTree n r q ε` uses at most `r` rounds and at most `q * n`
queries, and for every input `x : Fin n → Bool` and every clairvoyant adversary `μ` (hence in all
three noise models of Section 2.1):
1. For every `i` with `x i = true`, `Pr[i ∉ S_R] ≤ 1 / 40000`.
2. `Pr[|S_R ∆ A(x)| ≤ |A(x)| / 100] ≥ 99 / 100`, where `A(x) = {i | x i = true}`. -/
theorem theorem_3_1_fast_or {ε : ℝ} (hε0 : 0 < ε) (hε16 : ε < 1 / 16) :
    ∃ C : ℕ, 0 < C ∧ ∀ (n r q : ℕ), 0 < n → 0 < r →
      r + C ≤ logStar (1 / ε) n →
      q = Nat.ceil (80 * iteratedLog (1 / ε) r n) →
      q ≤ n →
      (fastOrTree n r q ε).rounds ≤ r ∧
      (fastOrTree n r q ε).queries ≤ q * n ∧
      ∀ (x : Fin n → Bool) (μ : PMF ((fastOrTree n r q ε).Site → Bool)),
        IsClairvoyantDist ε μ →
        (∀ i : Fin n, x i = true →
          ((ParallelDecisionTree.evalDist (fastOrTree n r q ε) x μ).toOuterMeasure
            {R | i ∉ R}).toReal ≤ 1 / 40000) ∧
        99 / 100 ≤
          ((ParallelDecisionTree.evalDist (fastOrTree n r q ε) x μ).toOuterMeasure
            {R | ((symmDiff R (Finset.univ.filter fun i => x i = true)).card : ℝ) ≤
              ((Finset.univ.filter fun i => x i = true).card : ℝ) / 100}).toReal := by
  classical
  obtain ⟨C, hCpos, hC⟩ := exists_fastOr_const hε0 hε16
  refine ⟨C, hCpos, fun n r q hn hr hrc hq hqn => ?_⟩
  obtain ⟨hq80, hlast⟩ := hC n r q hn hr hrc hq hqn
  refine ⟨rounds_fastOrTree_le n r q ε, queries_fastOrTree_le n r q hε0 (by linarith), ?_⟩
  intro x μ hμ
  have h1 : ∀ i : Fin n, x i = true →
      ((ParallelDecisionTree.evalDist (fastOrTree n r q ε) x μ).toOuterMeasure
        {R | i ∉ R}).toReal ≤ 1 / 40000 := by
    intro i hxi
    have hle := fastOrFrom_miss_true_le n hε0.le (by linarith) q x hxi r 0 Finset.univ
      (Finset.mem_univ i) μ hμ
    simp only [zero_add] at hle
    exact le_trans hle (sum_fastOrPBound_le hε0 hε16 hq80 r)
  refine ⟨h1, ?_⟩
  -- Prove Assertion (2) from `h1` (Markov on `A \ R`) + `fastOrFrom_bad_false_le` (on `R ∩ B`)
  set A : Finset (Fin n) := Finset.univ.filter fun i => x i = true
  set P := ParallelDecisionTree.evalDist (fastOrTree n r q ε) x μ
  have hbadB : (P.toOuterMeasure {R | (R.filter (fun i => x i = true)).card <
      200 * (R.filter (fun i => x i = false)).card}).toReal ≤ 1 / 200 := by
    have hle := fastOrFrom_bad_false_le n hε0 hε16 hq80 x r 0 Finset.univ
      (fun h => absurd h (Nat.ne_of_gt hr))
      (fun _ => by simpa only [zero_add] using hlast) μ hμ
    have hsum : ∑ k ∈ Finset.range r, 1 / (200 * (2 : ℝ) ^ (0 + k + 1)) ≤ 1 / 200 := by
      have hgeom : ∑ k ∈ Finset.range r, (1 / 2 : ℝ) ^ (k + 1) ≤ 1 := by
        have h1 : ∑ k ∈ Finset.range r, (1 / 2 : ℝ) ^ (k + 1) =
            (1 / 2 : ℝ) * ∑ k ∈ Finset.range r, (1 / 2 : ℝ) ^ k := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by rw [pow_succ']
        rw [h1, geom_sum_eq (by norm_num)]
        have hnn : 0 ≤ (1 / 2 : ℝ) ^ r := by positivity
        have heq : (1 / 2 : ℝ) * (((1 / 2 : ℝ) ^ r - 1) / (1 / 2 - 1)) = 1 - (1 / 2 : ℝ) ^ r := by
          ring
        linarith
      calc ∑ k ∈ Finset.range r, 1 / (200 * (2 : ℝ) ^ (0 + k + 1))
          = (1 / 200 : ℝ) * ∑ k ∈ Finset.range r, (1 / 2 : ℝ) ^ (k + 1) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => by
              simp only [zero_add, one_div, inv_pow]
              ring
        _ ≤ (1 / 200 : ℝ) * 1 := by linarith
        _ = 1 / 200 := mul_one _
    exact le_trans hle hsum
  have hbadA : (P.toOuterMeasure {R | A.card < 200 * (A \ R).card}).toReal ≤ 1 / 200 := by
    by_cases hA0 : A.card = 0
    · have hzero : (P.toOuterMeasure {R | A.card < 200 * (A \ R).card}).toReal = 0 := by
        rw [toOuterMeasure_apply_toReal]
        refine Finset.sum_eq_zero fun R _ => ?_
        have hAempty : A = ∅ := Finset.card_eq_zero.mp hA0
        have hnot : R ∉ {R | A.card < 200 * (A \ R).card} := by simp [hAempty]
        exact ite_eq_right hnot
      rw [hzero]; norm_num
    · have hApos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hA0
      have hdiv : ((A.card : ℝ) / 40000) / ((A.card : ℝ) / 200) = 1 / 200 := by
        field_simp
        norm_num
      rw [toOuterMeasure_apply_toReal, ← hdiv, le_div_iff₀ (by positivity), mul_comm]
      have hmarkov :
          ((A.card : ℝ) / 200) *
            (∑ R : Finset (Fin n),
              if R ∈ {R | A.card < 200 * (A \ R).card} then (P R).toReal else 0) ≤
          ∑ R : Finset (Fin n), (P R).toReal * ((A \ R).card : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun R _ => ?_
        split_ifs with hmem
        · simp only [Set.mem_ofPred_eq] at hmem
          have hle_r : (A.card : ℝ) / 200 ≤ ((A \ R).card : ℝ) := by
            have : (A.card : ℝ) < 200 * ((A \ R).card : ℝ) := by exact_mod_cast hmem
            linarith
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left hle_r ENNReal.toReal_nonneg
        · rw [mul_zero]
          exact mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)
      have hexp :
          ∑ R : Finset (Fin n), (P R).toReal * ((A \ R).card : ℝ) ≤ (A.card : ℝ) / 40000 := by
        have hcard_eq : ∀ R : Finset (Fin n),
            ((A \ R).card : ℝ) = ∑ i ∈ A, if i ∉ R then (1 : ℝ) else 0 := by
          intro R
          rw [Finset.sum_boole]
          congr 1
          congr 1
          ext i
          simp [Finset.mem_sdiff, Finset.mem_filter]
        simp_rw [hcard_eq, Finset.mul_sum]
        rw [Finset.sum_comm]
        calc ∑ i ∈ A, ∑ R : Finset (Fin n), (P R).toReal * (if i ∉ R then 1 else 0)
            ≤ ∑ _i ∈ A, (1 / 40000 : ℝ) := by
              refine Finset.sum_le_sum fun i hi => ?_
              have hxi : x i = true := (Finset.mem_filter.mp hi).2
              have hi1 := h1 i hxi
              rw [toOuterMeasure_apply_toReal] at hi1
              refine le_trans (le_of_eq ?_) hi1
              refine Finset.sum_congr rfl fun R _ => ?_
              by_cases hmem : i ∉ R
              · have hmem' : R ∈ {R | i ∉ R} := hmem
                rw [ite_eq_left hmem, ite_eq_left hmem', mul_one]
              · have hmem' : R ∉ {R | i ∉ R} := hmem
                rw [ite_eq_right hmem, ite_eq_right hmem', mul_zero]
          _ = (A.card : ℝ) / 40000 := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
      refine le_trans (le_trans (le_of_eq ?_) hmarkov) hexp
      congr 1
      refine Finset.sum_congr rfl fun R _ => ?_
      by_cases h : R ∈ {R | A.card < 200 * (A \ R).card}
      · rw [ite_eq_left h, ite_eq_left h]
      · rw [ite_eq_right h, ite_eq_right h]
  -- Union bound + complement
  set Good : Set (Finset (Fin n)) :=
    {R | ((symmDiff R A).card : ℝ) ≤ (A.card : ℝ) / 100}
  have hcompl_sub :
      Goodᶜ ⊆ {R | A.card < 200 * (A \ R).card} ∪
        {R | (R.filter (fun i => x i = true)).card <
          200 * (R.filter (fun i => x i = false)).card} := by
    intro R hR
    simp only [Set.mem_compl_iff, Good, Set.mem_ofPred_eq, not_le] at hR
    by_contra hunion
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hunion
    have hsd : (symmDiff R A).card = (R \ A).card + (A \ R).card := by
      rw [symmDiff_def, Finset.card_union_of_disjoint disjoint_sdiff_sdiff]
    have hRminusA : R \ A = R.filter (fun i => x i = false) := by
      ext i
      simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, A]
      cases x i <;> simp
    have hRA_le : (R.filter (fun i => x i = true)).card ≤ A.card := by
      refine Finset.card_le_card fun i hi => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, A] at hi ⊢
      exact hi.2
    have h1 : 200 * (A \ R).card ≤ A.card := hunion.1
    have h2 : 200 * (R \ A).card ≤ A.card := by
      rw [hRminusA]
      exact le_trans hunion.2 hRA_le
    have htot : 100 * (symmDiff R A).card ≤ A.card := by omega
    have htot_r : ((symmDiff R A).card : ℝ) ≤ (A.card : ℝ) / 100 := by
      have : 100 * ((symmDiff R A).card : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast htot
      linarith
    linarith
  have hcompl_le : (P.toOuterMeasure Goodᶜ).toReal ≤ 1 / 100 := by
    set S₁ : Set (Finset (Fin n)) := {R | A.card < 200 * (A \ R).card}
    set S₂ : Set (Finset (Fin n)) :=
      {R | (R.filter (fun i => x i = true)).card <
        200 * (R.filter (fun i => x i = false)).card}
    have hle1 := (ENNReal.toReal_le_toReal (toOuterMeasure_ne_top P Goodᶜ)
      (toOuterMeasure_ne_top P (S₁ ∪ S₂))).mpr (P.toOuterMeasure.mono hcompl_sub)
    have hle2 := (ENNReal.toReal_le_toReal (toOuterMeasure_ne_top P (S₁ ∪ S₂))
      (ENNReal.add_ne_top.mpr ⟨toOuterMeasure_ne_top P S₁, toOuterMeasure_ne_top P S₂⟩)).mpr
      (MeasureTheory.measure_union_le (μ := P.toOuterMeasure) S₁ S₂)
    rw [ENNReal.toReal_add (toOuterMeasure_ne_top P S₁) (toOuterMeasure_ne_top P S₂)] at hle2
    linarith
  have hadd := toOuterMeasure_toReal_add_compl P Good
  linarith

/-- Corollary of Theorem 3.1: `fastOrBoolTree` computes `OR_n` with error at most `1 / 100`
(hence `< 1 / 4`) in at most `r` rounds and `q * n` queries against every clairvoyant adversary. -/
theorem fastOrBoolTree_computes_or {ε : ℝ} (hε0 : 0 < ε) (hε16 : ε < 1 / 16) :
    ∃ C : ℕ, 0 < C ∧ ∀ (n r q : ℕ), 0 < n → 0 < r →
      r + C ≤ logStar (1 / ε) n →
      q = Nat.ceil (80 * iteratedLog (1 / ε) r n) →
      q ≤ n →
      (fastOrBoolTree n r q ε).rounds ≤ r ∧
      (fastOrBoolTree n r q ε).queries ≤ q * n ∧
      ∀ (x : Fin n → Bool) (μ : PMF ((fastOrBoolTree n r q ε).Site → Bool)),
        IsClairvoyantDist ε μ →
        ((ParallelDecisionTree.evalDist (fastOrBoolTree n r q ε) x μ).toOuterMeasure
          {b | b ≠ orFn n x}).toReal ≤ 1 / 100 := by
  classical
  obtain ⟨C, hCpos, hT⟩ := theorem_3_1_fast_or hε0 hε16
  refine ⟨C, hCpos, fun n r q hn hr hrc hq hqn => ?_⟩
  obtain ⟨hr_le, hq_le, herr⟩ := hT n r q hn hr hrc hq hqn
  refine ⟨by simpa [fastOrBoolTree] using hr_le, by simpa [fastOrBoolTree] using hq_le, ?_⟩
  intro x μ hμ
  let eSite := ParallelDecisionTree.siteMapOutputEquiv (fun S : Finset (Fin n) => decide S.Nonempty)
    (fastOrTree n r q ε)
  let μ₀ : PMF ((fastOrTree n r q ε).Site → Bool) := μ.map (fun η s => η (eSite s))
  have hμ₀ : IsClairvoyantDist ε μ₀ := hμ.map_restrict eSite.toEmbedding
  obtain ⟨h1, h2⟩ := herr x μ₀ hμ₀
  have hdist_eq :
      ParallelDecisionTree.evalDist (fastOrBoolTree n r q ε) x μ =
        (ParallelDecisionTree.evalDist (fastOrTree n r q ε) x μ₀).map
          (fun S => decide S.Nonempty) :=
    ParallelDecisionTree.evalDist_mapOutput (fun S : Finset (Fin n) => decide S.Nonempty)
      (fastOrTree n r q ε) x μ
  rw [hdist_eq, PMF.toOuterMeasure_map_apply]
  by_cases hor : orFn n x = true
  · obtain ⟨i, hxi⟩ := orFn_eq_true_iff.mp hor
    have hsub : (fun S : Finset (Fin n) => decide S.Nonempty) ⁻¹' {b | b ≠ orFn n x} ⊆
        {R | i ∉ R} := by
      intro R hR
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, hor] at hR
      intro hi
      exact hR (decide_eq_true ⟨i, hi⟩)
    have hle := (ENNReal.toReal_le_toReal (toOuterMeasure_ne_top _ _)
      (toOuterMeasure_ne_top _ _)).mpr
      ((ParallelDecisionTree.evalDist _ x μ₀).toOuterMeasure.mono hsub)
    linarith [h1 i hxi]
  · have horf : orFn n x = false := Bool.eq_false_iff.mpr hor
    have hallf : ∀ i : Fin n, x i = false := orFn_eq_false_iff.mp horf
    have hAempty : (Finset.univ.filter fun i : Fin n => x i = true) = ∅ := by
      ext i; simp [hallf i]
    have hsub :
        (fun S : Finset (Fin n) => decide S.Nonempty) ⁻¹' {b | b ≠ orFn n x} ⊆
        {R : Finset (Fin n) | ((symmDiff R (Finset.univ.filter fun i => x i = true)).card : ℝ) ≤
          ((Finset.univ.filter fun i => x i = true).card : ℝ) / 100}ᶜ := by
      intro R hR
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, horf, ne_eq, decide_eq_false_iff_not,
        not_not] at hR
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, hAempty, Finset.card_empty,
        Nat.cast_zero, zero_div, not_le]
      have hsd : symmDiff R ∅ = R := by
        rw [symmDiff_def]
        simp
      rw [hsd]
      exact_mod_cast Finset.card_pos.mpr hR
    have hle := (ENNReal.toReal_le_toReal (toOuterMeasure_ne_top _ _)
      (toOuterMeasure_ne_top _ _)).mpr
      ((ParallelDecisionTree.evalDist _ x μ₀).toOuterMeasure.mono hsub)
    have hadd := toOuterMeasure_toReal_add_compl
      (ParallelDecisionTree.evalDist (fastOrTree n r q ε) x μ₀)
      {R : Finset (Fin n) | ((symmDiff R (Finset.univ.filter fun i => x i = true)).card : ℝ) ≤
        ((Finset.univ.filter fun i => x i = true).card : ℝ) / 100}
    linarith

end Papers.toc_v006a006
